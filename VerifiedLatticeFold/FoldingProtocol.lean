import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Ring

/-!
# Relaxed R1CS folding

Cross-term identity for relaxed rank-1 constraints (the algebraic step of
LatticeFold / Nova-style folding), the ℓ∞ bound on a folded digit vector, and a
witness that folding can increase the norm past the digit bound, so
re-decomposition is required.
-/

namespace VerifiedLatticeFold

open Finset BigOperators

variable {R : Type*} [CommRing R]

/-- Componentwise (Hadamard) product of vectors. -/
def hadamard {m : ℕ} (u v : Fin m → R) : Fin m → R :=
  fun i => u i * v i

theorem relaxed_r1cs_fold_identity {m : ℕ}
    (A1 B1 C1 E1 A2 B2 C2 E2 T : Fin m → R) (u1 u2 r : R)
    (h1 : ∀ i, A1 i * B1 i = u1 * C1 i + E1 i)
    (h2 : ∀ i, A2 i * B2 i = u2 * C2 i + E2 i)
    (hT : ∀ i, T i = hadamard A1 B2 i + hadamard A2 B1 i - u1 * C2 i - u2 * C1 i)
    (i : Fin m) :
    (A1 i + r * A2 i) * (B1 i + r * B2 i) =
      (u1 + r * u2) * (C1 i + r * C2 i) + (E1 i + r * T i + r ^ 2 * E2 i) := by
  have h1i := h1 i
  have h2i := h2 i
  have hTi := hT i
  calc
    (A1 i + r * A2 i) * (B1 i + r * B2 i)
        = A1 i * B1 i + r * (A1 i * B2 i + A2 i * B1 i) + r ^ 2 * (A2 i * B2 i) := by ring
    _ = (u1 * C1 i + E1 i) + r * (A1 i * B2 i + A2 i * B1 i) +
          r ^ 2 * (u2 * C2 i + E2 i) := by rw [h1i, h2i]
    _ = (u1 + r * u2) * (C1 i + r * C2 i) +
          (E1 i + r * (A1 i * B2 i + A2 i * B1 i - u1 * C2 i - u2 * C1 i) +
            r ^ 2 * E2 i) := by ring
    _ = (u1 + r * u2) * (C1 i + r * C2 i) + (E1 i + r * T i + r ^ 2 * E2 i) := by
          rw [show A1 i * B2 i + A2 i * B1 i - u1 * C2 i - u2 * C1 i = T i from
            by simpa [hadamard] using hTi.symm]

/-- Unrelaxed constraints (`E1 = E2 = 0`) fold to a pure cross-term error `r · T`. -/
theorem unrelaxed_r1cs_cross_term {m : ℕ}
    (A1 B1 C1 A2 B2 C2 T : Fin m → R) (u1 u2 r : R)
    (h1 : ∀ i, A1 i * B1 i = u1 * C1 i)
    (h2 : ∀ i, A2 i * B2 i = u2 * C2 i)
    (hT : ∀ i, T i = hadamard A1 B2 i + hadamard A2 B1 i - u1 * C2 i - u2 * C1 i)
    (i : Fin m) :
    (A1 i + r * A2 i) * (B1 i + r * B2 i) =
      (u1 + r * u2) * (C1 i + r * C2 i) + r * T i := by
  have h := relaxed_r1cs_fold_identity A1 B1 C1 (fun _ => 0) A2 B2 C2 (fun _ => 0) T u1 u2 r
    (fun j => by simp [h1 j]) (fun j => by simp [h2 j]) hT i
  simpa using h

/-- Folding `k` digits of size `B` by challenges of size `W` grows the ℓ∞ bound by `k`. -/
theorem folded_linf_bound_finset (k : ℕ) (d c : Fin k → ℤ) (B W : ℤ)
    (hB : 0 ≤ B) (hW : 0 ≤ W) (hd : ∀ i, |d i| ≤ B) (hc : ∀ i, |c i| ≤ W) :
    |∑ i : Fin k, c i * d i| ≤ (k : ℤ) * (W * B) := by
  have habs : ∀ i, |c i * d i| = |c i| * |d i| := by
    intro i
    rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs, Int.abs_eq_natAbs, Int.natAbs_mul, Nat.cast_mul]
  have hterm : ∀ i, |c i * d i| ≤ W * B := by
    intro i
    have hcd : |c i| * |d i| ≤ W * B :=
      Int.mul_le_mul (hc i) (hd i) (abs_nonneg (d i)) hW
    have hdc : |d i| * |c i| ≤ B * W :=
      Int.mul_le_mul (hd i) (hc i) (abs_nonneg (c i)) hB
    have hboth := And.intro hcd hdc
    rw [habs i]
    exact hboth.1
  calc
    |∑ i : Fin k, c i * d i| ≤ ∑ i : Fin k, |c i * d i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin k, W * B := Finset.sum_le_sum (fun i _ => hterm i)
    _ = (k : ℤ) * (W * B) := by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]

/-- Challenges `1` and `-1` on digits `±15` (bound for base `16`) produce `30 > 15`. -/
theorem mandatory_redecomposition_witness :
    let b : ℤ := 16
    let B : ℤ := 15
    let c0 : ℤ := 1
    let c1 : ℤ := -1
    let d0 : ℤ := 15
    let d1 : ℤ := -15
    b = B + 1 ∧ |d0| ≤ B ∧ |d1| ≤ B ∧ |c0| ≤ 1 ∧ |c1| ≤ 1 ∧
      d0 * c0 + d1 * c1 = 30 ∧ B < d0 * c0 + d1 * c1 := by
  decide

end VerifiedLatticeFold
