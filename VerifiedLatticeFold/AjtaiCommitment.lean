import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith

/-!
# Ajtai commitments

Matrix–vector Ajtai commitment over a commutative ring, together with linearity
(used when folding many short witnesses) and the integer binding reduction to a
short SIS solution.
-/

namespace VerifiedLatticeFold

variable {R : Type*} [CommRing R]

open Finset BigOperators

private theorem mul_sum_aux {ι : Type*} (s : Finset ι) (a : R) (f : ι → R) :
    a * ∑ i ∈ s, f i = ∑ i ∈ s, a * f i := by
  induction s using Finset.cons_induction with
  | empty => simp [Finset.sum_empty]
  | cons x t hx ih =>
    rw [Finset.sum_cons hx, Finset.sum_cons hx, mul_add, ih]

/-- Ajtai commitment `Com(A, w) = A · w`, written pointwise. -/
def ajtaiCommit {m n : ℕ} (A : Fin m → Fin n → R) (w : Fin n → R) : Fin m → R :=
  fun i => ∑ j : Fin n, A i j * w j

theorem ajtaiCommit_zero {m n : ℕ} (A : Fin m → Fin n → R) :
    ajtaiCommit A (0 : Fin n → R) = 0 := by
  funext i
  simp [ajtaiCommit]

theorem ajtaiCommit_add {m n : ℕ} (A : Fin m → Fin n → R) (w1 w2 : Fin n → R) :
    ajtaiCommit A (fun j => w1 j + w2 j) =
      fun i => ajtaiCommit A w1 i + ajtaiCommit A w2 i := by
  funext i
  simp [ajtaiCommit, mul_add, Finset.sum_add_distrib]

theorem ajtaiCommit_smul {m n : ℕ} (A : Fin m → Fin n → R) (c : R) (w : Fin n → R) :
    ajtaiCommit A (fun j => c * w j) = fun i => c * ajtaiCommit A w i := by
  funext i
  unfold ajtaiCommit
  refine Eq.trans (Finset.sum_congr rfl ?_) (mul_sum_aux _ c _).symm
  intro j _
  exact mul_left_comm (A i j) c (w j)

/-- Linearity in a linear combination of witness columns. -/
theorem ajtaiCommit_linear_fold {m n k : ℕ} (A : Fin m → Fin n → R)
    (W : Fin k → Fin n → R) (c : Fin k → R) :
    ajtaiCommit A (fun j => ∑ t : Fin k, c t * W t j) =
      fun i => ∑ t : Fin k, c t * ajtaiCommit A (W t) i := by
  funext i
  unfold ajtaiCommit
  have hL : (∑ j, A i j * ∑ t, c t * W t j) = ∑ j, ∑ t, c t * (A i j * W t j) := by
    simp_rw [mul_sum_aux, mul_left_comm]
  have hR : (∑ t, c t * ∑ j, A i j * W t j) = ∑ t, ∑ j, c t * (A i j * W t j) := by
    simp_rw [mul_sum_aux]
  rw [hL, hR, Finset.sum_comm]

/-- Equal short openings yield a nonzero SIS solution of ℓ∞-norm at most `2B`. -/
theorem ajtai_binding_sis_witness {m n : ℕ} (A : Fin m → Fin n → ℤ)
    (w1 w2 : Fin n → ℤ) (B : ℤ)
    (hcommit : ajtaiCommit A w1 = ajtaiCommit A w2) (hne : w1 ≠ w2)
    (hb1 : ∀ j, -B ≤ w1 j ∧ w1 j ≤ B) (hb2 : ∀ j, -B ≤ w2 j ∧ w2 j ≤ B) :
    let s := fun j => w1 j - w2 j
    s ≠ 0 ∧ ajtaiCommit A s = 0 ∧ ∀ j, -(2 * B) ≤ s j ∧ s j ≤ 2 * B := by
  let s : Fin n → ℤ := fun j => w1 j - w2 j
  have hs_ne : s ≠ 0 := by
    intro h
    apply hne
    funext j
    exact sub_eq_zero.mp (congrFun h j)
  have hsum : ajtaiCommit A (fun j => w2 j + s j) =
      fun i => ajtaiCommit A w2 i + ajtaiCommit A s i :=
    ajtaiCommit_add A w2 s
  have hw : (fun j => w2 j + s j) = w1 := by
    funext j
    simp [s, add_sub_cancel]
  have hcomm : ajtaiCommit A w1 = fun i => ajtaiCommit A w2 i + ajtaiCommit A s i := by
    simpa [hw] using hsum
  have hs_ker : ajtaiCommit A s = 0 := by
    funext i
    have hi := congrFun (hcommit.symm.trans hcomm) i
    simp only [Pi.zero_apply]
    linarith
  have hs_bd : ∀ j, -(2 * B) ≤ s j ∧ s j ≤ 2 * B := by
    intro j
    have h1 := hb1 j
    have h2 := hb2 j
    constructor <;> linarith
  exact ⟨hs_ne, hs_ker, hs_bd⟩

end VerifiedLatticeFold
