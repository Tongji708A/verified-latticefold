# Verified LatticeFold in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-latticefold/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-latticefold/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *LatticeFold: A Lattice-based Folding Scheme and its Applications to Succinct Proof Systems* by Dan Boneh and Binyi Chen (ASIACRYPT 2025, [IACR ePrint 2024/257](https://eprint.iacr.org/2024/257)), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the algebraic core of **LatticeFold** (21 machine-checked declarations across 4 modules, kernel trust level 0):

- **Module Ajtai Commitments (`AjtaiCommitment.lean`)**: Multi-instance linear folding homomorphism over arbitrary commutative rings and the exact `2B` norm-bounded Module-SIS collision reduction.
- **Radix-`b` Gadget Decomposition (`GadgetDecomposition.lean`)**: Exact reconstruction, linearity, balanced digit-range bounds, and witness norm contraction (`32767 -> 15` at `b = 16, k = 4`).
- **Relaxed R1CS Cross-Term Folding (`FoldingProtocol.lean`)**: Componentwise Hadamard cross-term identity across arbitrary folding challenges and general `k`-way `ℓ_∞` norm-growth bounds.
- **Multi-Challenge Knowledge Extractors (`ExtractorSoundness.lean`)**: 2-challenge linear witness extraction, 3-challenge quadratic error/cross-term extraction, and CRT product-ring unit characterization.

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| Ajtai commitment linearity & Module-SIS binding collision reduction | `ajtaiCommit_zero`, `ajtaiCommit_add`, `ajtaiCommit_smul`, `ajtaiCommit_linear_fold`, `ajtai_binding_sis_witness` | [`AjtaiCommitment.lean`](VerifiedLatticeFold/AjtaiCommitment.lean) |
| Radix-`b` gadget decomposition, range bounds, and norm contraction | `gadgetEval_add`, `gadgetEval_smul`, `gadgetEval_zero`, `gadgetEval_congr`, `two_digit_decomp_exact`, `balanced_digit_range_two`, `norm_contraction_after_decomp` | [`GadgetDecomposition.lean`](VerifiedLatticeFold/GadgetDecomposition.lean) |
| Relaxed R1CS cross-term folding identity & `ℓ_∞` norm inflation bounds | `relaxed_r1cs_fold_identity`, `unrelaxed_r1cs_cross_term`, `folded_linf_bound_finset`, `mandatory_redecomposition_witness` | [`FoldingProtocol.lean`](VerifiedLatticeFold/FoldingProtocol.lean) |
| 2-challenge linear & 3-challenge quadratic extractors and CRT slot invertibility | `two_challenge_linear_extractor`, `three_challenge_quadratic_extractor`, `three_challenge_linear_term`, `crt_two_slot_unit_iff`, `crt_zero_slot_blocks_extraction` | [`ExtractorSoundness.lean`](VerifiedLatticeFold/ExtractorSoundness.lean) |

Total machine-checked declarations audited: **21** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization of LatticeFold, two implicit pen-and-paper assumptions surfaced as concrete verification obstacles and were resolved with machine-checked proofs:

1. **Field-Style Challenge Division vs. Zero-Divisor Cyclotomic Rings ([`ExtractorSoundness.lean`](VerifiedLatticeFold/ExtractorSoundness.lean))**:
   - **Open Problem During Verification**: Paper-level special-soundness proofs divide directly by challenge differences `(r_i - r_j)` as if operating in an integral domain, leaving implicit what happens when `X^d + 1` splits into low-degree CRT slots over NTT-friendly small primes where distinct challenges can still collide on a single CRT slot and become zero divisors (formalized as our obstruction theorem `crt_zero_slot_blocks_extraction`).
   - **Our Solution**: We eliminate field division entirely, reformulate linear and quadratic special-soundness over an arbitrary `[CommRing R]` using explicit left-inverse witnesses (`two_challenge_linear_extractor`, `three_challenge_quadratic_extractor`, `three_challenge_linear_term`), and prove the exact slot-wise unit characterization (`crt_two_slot_unit_iff`).
2. **Inter-Round Norm Blow-Up Without Mandatory Re-Decomposition ([`FoldingProtocol.lean`](VerifiedLatticeFold/FoldingProtocol.lean), [`GadgetDecomposition.lean`](VerifiedLatticeFold/GadgetDecomposition.lean))**:
   - **Open Problem During Verification**: Informal overviews often present `b`-ary gadget decomposition merely as an optimization, whereas even a single ternary fold over balanced digits in `[-15, 15]` (`b = 16`) immediately reaches `30 > 15` (`mandatory_redecomposition_witness`), violating the input norm precondition of the next folding round.
   - **Our Solution**: We pair the sharpness counterexample with the exact `k · W · B` `ℓ_∞` growth bound (`folded_linf_bound_finset`) and prove strict norm contraction back into `[-b/2, b/2]` after balanced `b`-ary re-decomposition (`norm_contraction_after_decomp`), locking inter-round re-decomposition as a structural soundness invariant.

## Scope

This repository mechanizes the algebraic commitment, decomposition, R1CS cross-term folding, norm accounting, and special-soundness witness extraction core of LatticeFold. Computational hardness of Module-SIS, Fiat-Shamir random-oracle reductions, and concrete sumcheck polynomial IOP transcripts over specific cyclotomic extension fields remain external to this formalization.

## Axiom Audit

[`VerifiedLatticeFold/Audit/Axioms.lean`](VerifiedLatticeFold/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedLatticeFold/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_latticefold,
  author       = {Xu, Hao},
  title        = {{Verified LatticeFold}: A {Lean~4} Formalization of the Algebraic and Extraction Core of {LatticeFold}},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-latticefold}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *LatticeFold: A Lattice-based Folding Scheme and its Applications to Succinct Proof Systems* by Dan Boneh and Binyi Chen (ASIACRYPT 2025, [IACR ePrint 2024/257](https://eprint.iacr.org/2024/257)). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
