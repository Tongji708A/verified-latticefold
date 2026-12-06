# Verified LatticeFold in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-latticefold/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-latticefold/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *LatticeFold: A Lattice-based Folding Scheme and its Applications to Succinct Proof Systems* by Dan Boneh and Binyi Chen (CRYPTO 2024, [IACR ePrint 2024/257](https://eprint.iacr.org/2024/257)), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

## What is formalized

- Linear homomorphism of module Ajtai commitments across multi-instance folding combinations and the binding reduction from commitment collisions to short Module-SIS solutions.
- Exact radix-`b` gadget reconstruction, linearity, digit-range bounds, and witness norm contraction prior to folding.
- The algebraic cross-term identity for relaxed R1CS folding, norm-growth bounds across folded witnesses, and tightness witnesses necessitating re-decomposition between rounds.
- 2-special-soundness linear extraction, 3-challenge quadratic error/cross-term extraction, and the slot-wise unit criterion over CRT-split cyclotomic rings.

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| Ajtai commitment linearity & Module-SIS binding collision reduction | `ajtaiCommit_zero`, `ajtaiCommit_add`, `ajtaiCommit_smul`, `ajtaiCommit_linear_fold`, `ajtai_binding_sis_witness` | [`AjtaiCommitment.lean`](VerifiedLatticeFold/AjtaiCommitment.lean) |
| Radix-`b` gadget decomposition, range bounds, and norm contraction | `gadgetEval_add`, `gadgetEval_smul`, `gadgetEval_zero`, `gadgetEval_congr`, `two_digit_decomp_exact`, `balanced_digit_range_two`, `norm_contraction_after_decomp` | [`GadgetDecomposition.lean`](VerifiedLatticeFold/GadgetDecomposition.lean) |
| Relaxed R1CS cross-term folding identity & `ℓ_∞` norm inflation bounds | `relaxed_r1cs_fold_identity`, `unrelaxed_r1cs_cross_term`, `folded_linf_bound_finset`, `mandatory_redecomposition_witness` | [`FoldingProtocol.lean`](VerifiedLatticeFold/FoldingProtocol.lean) |
| 2-challenge linear & 3-challenge quadratic extractors and CRT slot invertibility | `two_challenge_linear_extractor`, `three_challenge_quadratic_extractor`, `three_challenge_linear_term`, `crt_two_slot_unit_iff`, `crt_zero_slot_blocks_extraction` | [`ExtractorSoundness.lean`](VerifiedLatticeFold/ExtractorSoundness.lean) |

Total machine-checked declarations audited: **21** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Scope

This repository mechanizes the algebraic commitment, decomposition, R1CS cross-term folding, norm accounting, and special-soundness witness extraction core of LatticeFold. Computational hardness of Module-SIS, Fiat-Shamir random-oracle reductions, and Concrete sumcheck polynomial IOP transcripts over specific cyclotomic extension fields are outside the scope of this formalization.

## Axiom audit

[`VerifiedLatticeFold/Audit/Axioms.lean`](VerifiedLatticeFold/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedLatticeFold/Audit/Axioms.lean
```

## Attribution & License

- **Lean 4 Formalization**: Hao Xu (Tongji University, 708A Lab), released under the [MIT License](LICENSE).
- **Original Protocol & Paper**: *LatticeFold: A Lattice-based Folding Scheme and its Applications to Succinct Proof Systems* by Dan Boneh and Binyi Chen (CRYPTO 2024, [IACR ePrint 2024/257](https://eprint.iacr.org/2024/257)) (all credit for the cryptographic design belongs to the original paper authors; this repository is an independent mechanized verification artifact).
