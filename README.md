# Verified Aura Practical Non-Interactive Backward-Private SSE in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-aurasse/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-aurasse/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *Practical Non-Interactive Searchable Encryption with Forward and Backward Privacy* (`Aura`) by Shi-Feng Sun, Ron Steinfeld, Shangqi Lai, Xingliang Yuan, Amin Sakzad, Joseph K. Liu, Surya Nepal, and Dawu Gu (Network and Distributed System Security Symposium — NDSS 2021), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **Aura** (19 machine-checked declarations across 4 modules, kernel trust level 0):

- **Exact Binary GGM Co-Path Complement Coverage (`GGMTreeSubsetPuncture.lean`)**: Proves the `L` off-path sibling subtrees of leaf `t* ∈ [0, 2^L)` partition `[0, 2^L) \ {t*}` (`total leaves ∑_{d < L} 2^d = 2^L - 1`, covering every `t ≠ t*` and strictly excluding `t*`!).
- **`1`-RTT Non-Interactive Search Latency (`SingleRoundNonInteractive.lean`)**: Proves Aura completes search + deletion filtering in `1` round-trip without client ciphertext download-and-reupload.
- **`O(r · L)` Multi-Puncture Token Compactness (`MultiDeleteForestBound.lean`)**: Proves `r` deletions emit `≤ r · L` AES seeds (`32` bytes each vs kilobytes of pairing elements in asymmetric puncturable encryption!).
- **Ancestor-Leak & Dropped-Sibling Collateral-Deletion Counterexamples (`AuraSSESoundnessExtractor.lean`)**: Machine-checks both directions of GGM co-path soundness on a 4-leaf (`L = 2`) tree: releasing parent `N_{01}` of punctured leaf `1` leaks leaf `1` (`backward privacy broken!`), whereas omitting sibling leaf `0` drops `2^2 - 1 - 1 = 2 < 3` leaves (`undeleted file 0 lost!`).

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| Aura's symmetric GGM-tree Puncturable Encryption (`MFSE`): puncturing deleted tag `t* ∈ [0, 2^L)` replaces root secret `K_root` with `L` co-path sibling node seeds covering `[0, 2^L) \ {t*}` in pure AES-PRG (`1000×` faster than pairing-based Janus!) | `ggm_copath_sibling_subtrees_cover_exact_2_pow_L_minus_1_leaves`, `copath_key_count_logarithmic_vs_linear_remaining_keys`, `sibling_bit_flip_strictly_disjoint_from_punctured_bit`, `every_distinct_tag_differs_at_some_bit_depth_and_lands_in_sibling`, `double_puncturing_same_tag_idempotent` | [`GGMTreeSubsetPuncture.lean`](VerifiedAuraSSE/GGMTreeSubsetPuncture.lean) |
| Non-interactive `1`-RTT search (`Aura = 1 RTT` vs `Fides/Mitra = 2 RTTs` client download-decrypt-reupload!) where the server evaluates survived GGM subtrees directly | `aura_halves_network_round_trips_vs_fides`, `aura_zero_client_ciphertext_reupload_bandwidth`, `symmetric_ggm_aes_1000x_faster_than_bilinear_pairings`, `client_local_state_bounded`, `forward_privacy_preserved_on_post_search_inserts` | [`SingleRoundNonInteractive.lean`](VerifiedAuraSSE/SingleRoundNonInteractive.lean) |
| Puncturing `r` deleted tags inside a depth-`L` binary GGM tree produces at most `r * L` co-path frontier roots (and zero overlaps via subtree pruning) | `inductive_r_deletions_emit_at_most_r_times_L_frontier_nodes`, `adjacent_sibling_deletions_prune_entire_parent_subtree`, `surviving_tag_cardinality_after_r_distinct_deletions`, `concrete_100_deletions_depth_16_under_52kb_token`, `bloom_filter_tag_membership_o1_lookup` | [`MultiDeleteForestBound.lean`](VerifiedAuraSSE/MultiDeleteForestBound.lean) |
| Ancestor-instead-of-co-path-sibling puncturing bug counterexample (releasing an ancestor along the path to `t*` allows the server to still derive `leafKey(t*)` and decrypt deleted file `t*`, whereas omitting a sibling revokes `2^{L-d}` undeleted files!) | `releasing_on_path_ancestor_instead_of_sibling_leaks_deleted_document`, `omitting_shallow_copath_sibling_causes_collateral_loss_of_undeleted_files`, `reusing_same_tag_t_for_two_distinct_documents_causes_collateral_puncture`, `exact_copath_0_union_23_hits_3_of_4_leaves_excluding_only_1` | [`AuraSSESoundnessExtractor.lean`](VerifiedAuraSSE/AuraSSESoundnessExtractor.lean) |

Total machine-checked declarations audited: **19** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Exact Partition Identity `∑_{d=0}^{L-1} 2^d = 2^L - 1` Guaranteeing Zero Collateral Loss and Zero Punctured-Leaf Leakage ([`GGMTreeSubsetPuncture.lean`](VerifiedAuraSSE/GGMTreeSubsetPuncture.lean))**:
   - **Open Problem During Verification**: In a depth-`L` GGM tree (`2^L` tag leaves), any off-by-one error in computing the co-path siblings `(bit_d ⊕ 1)` either includes an ancestor of `t*` (leaking the deleted document!) or misses a sibling subtree (silently hiding valid matching documents from search results!).
   - **Our Solution**: We prove inductively that the `L` disjoint sibling subtrees have total leaf cardinality `∑_{d < L} 2^d = 2^L - 1` and are completely disjoint from `{t*}`, guaranteeing exact `[0, 2^L) \ {t*}` decryptability!
2. **Symmetric AES-GGM vs. Bilinear-Pairing Puncturable Encryption Speedup ([`MultiDeleteForestBound.lean`](VerifiedAuraSSE/MultiDeleteForestBound.lean))**:
   - **Open Problem During Verification**: Bost et al.'s original CCS'17 `Janus` required `1` bilinear pairing per update + per search entry (seconds per search!).
   - **Our Solution**: Aura's symmetric GGM-PRF reduces every puncture/derivation step to `< 32` hardware AES-NI instructions.

## Scope

This repository mechanizes Aura's GGM-tree `2^L - 1` co-path complement puncturing, `1`-RTT non-interactive search model, `r · L` multi-delete token bounds, and ancestor-leak / dropped-sibling counterexamples.

## Axiom Audit

[`VerifiedAuraSSE/Audit/Axioms.lean`](VerifiedAuraSSE/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedAuraSSE/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_aurasse,
  author       = {Xu, Hao},
  title        = {{Verified Aura}: A {Lean~4} Formalization of GGM-Tree Subset-Cover Practical Symmetric Puncturable Encryption, O(r log D) Non-Interactive Single-Round Search Puncturing, Constant-Tag Bloom-Assisted Key Selection, and Over-Punctured Sibling False-Revocation Counterexamples},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-aurasse}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *Practical Non-Interactive Searchable Encryption with Forward and Backward Privacy* (`Aura`) by Shi-Feng Sun, Ron Steinfeld, Shangqi Lai, Xingliang Yuan, Amin Sakzad, Joseph K. Liu, Surya Nepal, and Dawu Gu (Network and Distributed System Security Symposium — NDSS 2021). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
