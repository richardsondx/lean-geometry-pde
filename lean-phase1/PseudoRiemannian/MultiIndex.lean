/-
Copyright (c) 2026 Richardson Dackam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richardson Dackam
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.Basic

/-!
Multi-index type for the parameterized Sobolev carrier.

A multi-index `α : Fin n → Fin (k + 1)` with `∑ i, (α i : ℕ) ≤ k` names one
partial derivative `D^α`. At `k = 1` the type has exactly `n + 1` elements: the
zero multi-index and the `n` coordinate increments, matching the old
`Fin (n + 1)` product of the slice. No analysis, no measure, no derivative
lives in this file.
-/

/-- The multi-index type: tuples of `n` naturals below `k + 1` whose sum is at
most `k`. -/
abbrev MultiIndex (n k : ℕ) : Type :=
  {α : Fin n → Fin (k + 1) // ∑ i, (α i : ℕ) ≤ k}

namespace MultiIndex

variable {n k : ℕ}

/-- The order of a multi-index: the sum of its coordinates. -/
def order (α : MultiIndex n k) : ℕ :=
  ∑ i, (α.1 i : ℕ)

/-- The zero multi-index. -/
def zero : MultiIndex n k :=
  ⟨fun _ => 0, by simp⟩

instance : Nonempty (MultiIndex n k) :=
  ⟨zero⟩

instance : Fintype (MultiIndex n k) :=
  Subtype.fintype _

instance : DecidableEq (MultiIndex n k) :=
  fun a b => decidable_of_iff (a.1 = b.1) Subtype.ext_iff.symm

/-- The order of the zero multi-index is zero. -/
theorem order_zero : (zero : MultiIndex n k).order = 0 := by
  simp [order, zero]

/-- Every coordinate of the zero multi-index is zero. -/
theorem zero_apply (i : Fin n) : ((zero : MultiIndex n k).1 i : ℕ) = 0 :=
  rfl

/-- Each coordinate of a multi-index is at most its order. -/
theorem coord_le_order (α : MultiIndex n k) (i : Fin n) :
    (α.1 i : ℕ) ≤ α.order := by
  apply Finset.single_le_sum (f := fun j => (α.1 j : ℕ))
  · intro j _
    exact Nat.zero_le _
  · exact Finset.mem_univ i

/-- The underlying function of a step in direction `i`. -/
def stepFn (α : MultiIndex n k) (i : Fin n) (h : α.order < k) :
    Fin n → Fin (k + 1) :=
  fun j => if j = i then ⟨(α.1 i : ℕ) + 1, by
    have hi : (α.1 i : ℕ) ≤ α.order := coord_le_order α i
    omega⟩ else α.1 j

/-- The value of a step function at each coordinate. -/
theorem stepFn_val (α : MultiIndex n k) (i t : Fin n) (h : α.order < k) :
    ((stepFn α i h t : Fin (k + 1)) : ℕ) =
      if t = i then (α.1 i : ℕ) + 1 else (α.1 t : ℕ) := by
  by_cases ht : t = i
  · subst ht
    simp [stepFn]
  · simp [stepFn, ht]

/-- The sum of the coordinates increases by one along a step. -/
theorem stepFn_sum (α : MultiIndex n k) (i : Fin n) (h : α.order < k) :
    ∑ j, ((stepFn α i h j : Fin (k + 1)) : ℕ) = (∑ j, (α.1 j : ℕ)) + 1 := by
  rw [Finset.sum_congr rfl (fun j _ => stepFn_val α i j h)]
  rw [← Finset.sum_erase_add Finset.univ
    (fun j => if j = i then (α.1 i : ℕ) + 1 else (α.1 j : ℕ)) (Finset.mem_univ i)]
  rw [← Finset.sum_erase_add Finset.univ (fun j => (α.1 j : ℕ)) (Finset.mem_univ i)]
  have hcongr : ∑ j ∈ Finset.univ.erase i,
      (if j = i then (α.1 i : ℕ) + 1 else (α.1 j : ℕ)) =
      ∑ j ∈ Finset.univ.erase i, (α.1 j : ℕ) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hji : j ≠ i := by
      simpa using (Finset.mem_erase.mp hj).1
    simp [hji]
  rw [hcongr, ite_eq_left rfl]
  omega

/-- One step in direction `i`: add a unit vector to a multi-index of order
below `k`. The increment stays inside `Fin (k + 1)` because each coordinate
is below `k` there. -/
def step (α : MultiIndex n k) (i : Fin n) (h : α.order < k) : MultiIndex n k :=
  ⟨stepFn α i h, by
    rw [stepFn_sum]
    have hord : α.order = ∑ j, (α.1 j : ℕ) := rfl
    omega⟩

/-- The value of a step at each coordinate. -/
theorem step_val (α : MultiIndex n k) (i t : Fin n) (h : α.order < k) :
    ((α.step i h).1 t : ℕ) = if t = i then (α.1 i : ℕ) + 1 else (α.1 t : ℕ) :=
  stepFn_val α i t h

/-- The order increases by one along a step. -/
theorem order_step (α : MultiIndex n k) (i : Fin n) (h : α.order < k) :
    (α.step i h).order = α.order + 1 := by
  have hsum := stepFn_sum α i h
  have hord : α.order = ∑ j, (α.1 j : ℕ) := rfl
  have hord2 : (α.step i h).order = ∑ j, ((α.step i h).1 j : ℕ) := rfl
  rw [hord2]
  exact hsum.trans (by rw [← hord])

/-- The `i`-th coordinate of a step in direction `i` is one more than before. -/
theorem step_apply_self (α : MultiIndex n k) (i : Fin n) (h : α.order < k) :
    ((α.step i h).1 i : ℕ) = (α.1 i : ℕ) + 1 := by
  rw [step_val]
  simp

/-- The `j`-th coordinate of a step in direction `i ≠ j` is unchanged. -/
theorem step_apply_of_ne (α : MultiIndex n k) {i j : Fin n} (h : α.order < k)
    (hji : j ≠ i) : ((α.step i h).1 j : ℕ) = (α.1 j : ℕ) := by
  rw [step_val]
  simp [hji]

/-- Steps in two directions commute. -/
theorem step_comm (α : MultiIndex n k) (i j : Fin n) (hi : α.order < k)
    (hj : α.order < k) (hij : (α.step i hi).order < k) (hji : (α.step j hj).order < k) :
    (α.step i hi).step j hij = (α.step j hj).step i hji := by
  apply Subtype.ext
  funext t
  apply Fin.eq_of_val_eq
  simp only [step_val]
  by_cases hti : t = i <;> by_cases htj : t = j
  · have hij : i = j := hti.symm.trans htj
    subst hij
    simp [hti]
  · have hne : i ≠ j := fun h => htj (hti.trans h)
    simp [hti, hne]
  · have hne : j ≠ i := fun h => hti (htj.trans h)
    simp [htj, hne]
  · simp [hti, htj]

/-- At order `k = 1`, every multi-index is either zero or a single coordinate
increment of zero. -/
theorem eq_zero_or_step_zero {n : ℕ} (α : MultiIndex n 1) :
    α = zero ∨ ∃ i : Fin n, α = (zero : MultiIndex n 1).step i
      (by rw [order_zero]; exact Nat.zero_lt_one) := by
  by_cases hα : α.order = 0
  · left
    apply Subtype.ext
    funext i
    have h0 : (α.1 i : ℕ) = 0 := by
      have hle := coord_le_order α i
      omega
    apply Fin.eq_of_val_eq
    simpa [zero] using h0
  · right
    have hord : α.order = 1 := by
      have hle := α.2
      have hsum : α.order = ∑ i, (α.1 i : ℕ) := rfl
      omega
    have hex : ∃ i₀ : Fin n, (α.1 i₀ : ℕ) = 1 := by
      by_contra hcon
      rw [not_exists] at hcon
      have hall : ∀ i : Fin n, (α.1 i : ℕ) = 0 := by
        intro i
        have hi := hcon i
        have hlt : (α.1 i : ℕ) < 2 := (α.1 i).2
        omega
      have hzero : α.order = 0 := by
        show ∑ i, (α.1 i : ℕ) = 0
        simp [hall]
      omega
    obtain ⟨i₀, hi₀⟩ := hex
    refine ⟨i₀, ?_⟩
    apply Subtype.ext
    funext j
    by_cases hji : j = i₀
    · subst hji
      apply Fin.eq_of_val_eq
      rw [step_apply_self]
      simp [zero, hi₀]
    · have hj0 : (α.1 j : ℕ) = 0 := by
        have h2 : (α.1 i₀ : ℕ) + (α.1 j : ℕ) ≤ ∑ k, (α.1 k : ℕ) := by
          have hsub := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.subset_univ ({i₀, j} : Finset (Fin n)))
            (f := fun k => (α.1 k : ℕ)) (fun k _ _ => Nat.zero_le _)
          have hsum2 : ∑ k ∈ ({i₀, j} : Finset (Fin n)), (α.1 k : ℕ) =
              (α.1 i₀ : ℕ) + (α.1 j : ℕ) := by
            rw [Finset.sum_insert (by simpa using (Ne.symm hji)), Finset.sum_singleton]
          rw [hsum2] at hsub
          exact hsub
        omega
      apply Fin.eq_of_val_eq
      rw [step_apply_of_ne _ _ hji]
      simp [zero, hj0]

/-- The sum over `MultiIndex n 1` splits into the zero term plus the sum over
the `n` coordinate increments. -/
theorem sum_eq_zero_add_sum_step {n : ℕ} {M : Type*} [AddCommMonoid M]
    (f : MultiIndex n 1 → M) :
    ∑ α, f α = f zero + ∑ i : Fin n,
      f ((zero : MultiIndex n 1).step i (by rw [order_zero]; exact Nat.zero_lt_one)) := by
  have hstep : ∀ i : Fin n,
      (zero : MultiIndex n 1).step i (by rw [order_zero]; exact Nat.zero_lt_one) ≠ zero := by
    intro i hcon
    have h1 := congrArg (fun α : MultiIndex n 1 => (α.1 i : ℕ)) hcon
    rw [step_apply_self, zero_apply] at h1
    simp at h1
  have hsplit : ∑ α, f α = f zero + ∑ α ∈ Finset.univ \ {zero}, f α := by
    rw [Finset.sdiff_singleton_eq_erase,
      ← Finset.sum_erase_add Finset.univ f (Finset.mem_univ zero)]
    exact add_comm _ _
  rw [hsplit]
  congr 1
  symm
  apply Finset.sum_bij (i := fun i _ =>
    (zero : MultiIndex n 1).step i (by rw [order_zero]; exact Nat.zero_lt_one))
  · intro i _
    simp [hstep i]
  · intro a _ b _ hab
    by_contra hne
    have ha1 := congrArg (fun α : MultiIndex n 1 => (α.1 a : ℕ)) hab
    rw [step_apply_self, step_apply_of_ne _ _ hne, zero_apply] at ha1
    simp at ha1
  · intro α hα
    have hα0 : α ≠ zero := by
      simpa using (Finset.mem_sdiff.mp hα).2
    rcases eq_zero_or_step_zero α with h | ⟨i, rfl⟩
    · exact absurd h hα0
    · exact ⟨i, Finset.mem_univ i, rfl⟩
  · intro i _
    rfl

end MultiIndex
