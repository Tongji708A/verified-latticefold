import Mathlib.Algebra.Ring.Prod
import Mathlib.Tactic.Ring

/-!
# Knowledge extraction

Linear extraction from two accepting challenges, quadratic extraction of the
relaxed error from three challenges, and the Chinese-Remainder obstruction:
a difference that is a unit in each component is a unit in the product, while a
zero divisor blocks division even when both openings differ.
-/

namespace VerifiedLatticeFold

/-- Two accepting transcripts with an invertible challenge gap yield the witness gap. -/
theorem two_challenge_linear_extractor {R : Type*} [CommRing R]
    (c1 c2 z1 z2 y1 y2 inv : R)
    (h : (c1 - c2) * (z1 - z2) = y1 - y2) (hinv : inv * (c1 - c2) = 1) :
    z1 - z2 = inv * (y1 - y2) := by
  calc
    z1 - z2 = 1 * (z1 - z2) := by rw [one_mul]
    _ = (inv * (c1 - c2)) * (z1 - z2) := by rw [← hinv]
    _ = inv * ((c1 - c2) * (z1 - z2)) := by rw [mul_assoc]
    _ = inv * (y1 - y2) := by rw [h]

/-- Three challenges recover the quadratic coefficient once every gap is a unit. -/
theorem three_challenge_quadratic_extractor {R : Type*} [CommRing R]
    (r0 r1 r2 E1 T E2 V0 V1 V2 u01 u02 u12 : R)
    (h0 : E1 + r0 * T + r0 ^ 2 * E2 = V0)
    (h1 : E1 + r1 * T + r1 ^ 2 * E2 = V1)
    (h2 : E1 + r2 * T + r2 ^ 2 * E2 = V2)
    (hu01 : u01 * (r1 - r0) = 1)
    (hu02 : u02 * (r2 - r0) = 1)
    (hu12 : u12 * (r2 - r1) = 1) :
    E2 = u12 * (u02 * (V2 - V0) - u01 * (V1 - V0)) := by
  have h10 : V1 - V0 = (r1 - r0) * (T + (r1 + r0) * E2) := by
    rw [← h1, ← h0]
    ring
  have h20 : V2 - V0 = (r2 - r0) * (T + (r2 + r0) * E2) := by
    rw [← h2, ← h0]
    ring
  have hd01 : u01 * (V1 - V0) = T + (r1 + r0) * E2 := by
    rw [h10, ← mul_assoc, hu01, one_mul]
  have hd02 : u02 * (V2 - V0) = T + (r2 + r0) * E2 := by
    rw [h20, ← mul_assoc, hu02, one_mul]
  have hdiff : u02 * (V2 - V0) - u01 * (V1 - V0) = (r2 - r1) * E2 := by
    rw [hd02, hd01]
    ring
  calc
    E2 = 1 * E2 := by rw [one_mul]
    _ = (u12 * (r2 - r1)) * E2 := by rw [← hu12]
    _ = u12 * ((r2 - r1) * E2) := by rw [mul_assoc]
    _ = u12 * (u02 * (V2 - V0) - u01 * (V1 - V0)) := by rw [← hdiff]

/-- The same three transcripts recover the linear coefficient from the extracted error. -/
theorem three_challenge_linear_term {R : Type*} [CommRing R]
    (r0 r1 r2 E1 T E2 V0 V1 V2 u01 u02 u12 : R)
    (h0 : E1 + r0 * T + r0 ^ 2 * E2 = V0)
    (h1 : E1 + r1 * T + r1 ^ 2 * E2 = V1)
    (h2 : E1 + r2 * T + r2 ^ 2 * E2 = V2)
    (hu01 : u01 * (r1 - r0) = 1)
    (hu02 : u02 * (r2 - r0) = 1)
    (hu12 : u12 * (r2 - r1) = 1) :
    T = u01 * (V1 - V0) -
      (r1 + r0) * (u12 * (u02 * (V2 - V0) - u01 * (V1 - V0))) := by
  have hE2 :=
    three_challenge_quadratic_extractor r0 r1 r2 E1 T E2 V0 V1 V2 u01 u02 u12
      h0 h1 h2 hu01 hu02 hu12
  have h10 : V1 - V0 = (r1 - r0) * (T + (r1 + r0) * E2) := by
    rw [← h1, ← h0]
    ring
  have hd01 : u01 * (V1 - V0) = T + (r1 + r0) * E2 := by
    rw [h10, ← mul_assoc, hu01, one_mul]
  rw [← hE2, hd01]
  ring

/-- A product element is a unit iff each component is a unit. -/
theorem crt_two_slot_unit_iff {R1 R2 : Type*} [CommRing R1] [CommRing R2] (p : R1 × R2) :
    (∃ u : R1 × R2, u * p = 1) ↔
      (∃ u1 : R1, u1 * p.1 = 1) ∧ (∃ u2 : R2, u2 * p.2 = 1) := by
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨⟨u.1, ?_⟩, ⟨u.2, ?_⟩⟩
    · have hfst := congrArg Prod.fst hu
      simpa [Prod.fst_mul, Prod.fst_one] using hfst
    · have hsnd := congrArg Prod.snd hu
      simpa [Prod.snd_mul, Prod.snd_one] using hsnd
  · rintro ⟨⟨u1, hu1⟩, ⟨u2, hu2⟩⟩
    refine ⟨(u1, u2), ?_⟩
    ext <;> simp [hu1, hu2]

/-- Distinct challenges and openings whose difference is a zero divisor. -/
theorem crt_zero_slot_blocks_extraction :
    ∃ c1 c2 z1 z2 : ℤ × ℤ,
      c1 ≠ c2 ∧ z1 ≠ z2 ∧ (c1 - c2) * (z1 - z2) = (0, 0) := by
  refine ⟨(1, 0), (0, 0), (0, 1), (0, 0), ?_, ?_, ?_⟩
  · decide
  · decide
  · decide

end VerifiedLatticeFold
