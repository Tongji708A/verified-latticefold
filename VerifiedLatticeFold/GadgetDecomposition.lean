import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith

/-!
# Gadget decomposition

Radix-`b` reconstruction of an integer from digits, exact division by a positive
radix, the ℓ∞ expansion of two balanced digits, and a concrete LatticeFold
contraction (`b = 16`, four digits, witness bound `32767` down to digit `15`).

Evaluation is linear in the digit vector. A positive radix splits `z` into a
residue in `[0, b)` and a quotient, and two balanced digits of size `B` stay
inside `B (1 + b)`.
-/

namespace VerifiedLatticeFold

open Finset BigOperators

private theorem mul_sum_aux {ι : Type*} (s : Finset ι) (a : ℤ) (f : ι → ℤ) :
    a * ∑ i ∈ s, f i = ∑ i ∈ s, a * f i := by
  induction s using Finset.cons_induction with
  | empty => simp [Finset.sum_empty]
  | cons x t hx ih =>
    rw [Finset.sum_cons hx, Finset.sum_cons hx, mul_add, ih]

/-- Reconstruct an integer from radix-`b` digits: `∑ dᵢ bⁱ`. -/
def gadgetEval (b : ℤ) (k : ℕ) (d : Fin k → ℤ) : ℤ :=
  ∑ i : Fin k, d i * b ^ (i : ℕ)

theorem gadgetEval_add (b : ℤ) (k : ℕ) (d1 d2 : Fin k → ℤ) :
    gadgetEval b k (fun i => d1 i + d2 i) = gadgetEval b k d1 + gadgetEval b k d2 := by
  unfold gadgetEval
  simp_rw [add_mul, Finset.sum_add_distrib]

theorem gadgetEval_smul (b c : ℤ) (k : ℕ) (d : Fin k → ℤ) :
    gadgetEval b k (fun i => c * d i) = c * gadgetEval b k d := by
  unfold gadgetEval
  have hmul : ∀ i : Fin k, (c * d i) * b ^ (i : ℕ) = c * (d i * b ^ (i : ℕ)) :=
    fun i => mul_assoc c (d i) (b ^ (i : ℕ))
  simp_rw [hmul]
  exact (mul_sum_aux (Finset.univ : Finset (Fin k)) c (fun i => d i * b ^ (i : ℕ))).symm

theorem gadgetEval_zero (b : ℤ) (k : ℕ) :
    gadgetEval b k (fun _ : Fin k => (0 : ℤ)) = 0 := by
  unfold gadgetEval
  simp

theorem gadgetEval_congr (b : ℤ) (k : ℕ) (d1 d2 : Fin k → ℤ)
    (h : ∀ i, d1 i = d2 i) :
    gadgetEval b k d1 = gadgetEval b k d2 := by
  unfold gadgetEval
  refine Finset.sum_congr rfl ?_
  intro i _
  exact congrArg (fun z => z * b ^ (i : ℕ)) (h i)

/-- One step of division: `z = (z % b) + b * (z / b)` with residue in `[0, b)`. -/
theorem two_digit_decomp_exact {b : ℤ} (hb : 0 < b) (z : ℤ) :
    let d0 := z % b
    let d1 := z / b
    d0 + b * d1 = z ∧ 0 ≤ d0 ∧ d0 < b := by
  refine ⟨?_, Int.emod_nonneg z (ne_of_gt hb), Int.emod_lt_of_pos z hb⟩
  have h := Int.mul_ediv_add_emod z b
  linarith

/-- Two balanced digits of size `B` reconstruct inside `B (1 + b)` when `b ≥ 0`. -/
theorem balanced_digit_range_two {B b d0 d1 : ℤ}
    (h0 : -B ≤ d0 ∧ d0 ≤ B) (h1 : -B ≤ d1 ∧ d1 ≤ B) (hb : 0 ≤ b) :
    -(B * (1 + b)) ≤ d0 + b * d1 ∧ d0 + b * d1 ≤ B * (1 + b) := by
  have hupper : b * d1 ≤ b * B := Int.mul_le_mul_of_nonneg_left h1.2 hb
  have hlower : b * (-B) ≤ b * d1 := Int.mul_le_mul_of_nonneg_left h1.1 hb
  have hlower' : -(b * B) ≤ b * d1 := by
    simpa [mul_neg] using hlower
  constructor <;> linarith

/-- Base `16`, width `4`: the witness bound `32767 < 16^4` has digits in `0…15`. -/
theorem norm_contraction_after_decomp :
    let b : ℤ := 16
    let k : ℕ := 4
    let Bwit : ℤ := 32767
    let d : Fin 4 → ℤ := fun i =>
      if i.val = 0 then 15 else if i.val = 1 then 15 else if i.val = 2 then 15 else 7
    Bwit < b ^ k ∧ gadgetEval b k d = Bwit ∧ (∀ i, 0 ≤ d i ∧ d i ≤ 15) ∧ 15 < Bwit := by
  decide

end VerifiedLatticeFold
