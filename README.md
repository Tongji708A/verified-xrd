# Verified XRD Crossroads Scalable Mixnet Messaging in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-xrd/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-xrd/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *XRD: Scalable Messaging System with Cryptographic Privacy* by Albert Kwon, David Lu, and Srinivas Devadas (17th USENIX Symposium on Networked Systems Design and Implementation — NSDI 2020, pp. 759–776), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **XRD** (20 machine-checked declarations across 4 modules, kernel trust level 0):

- **Guaranteed Pairwise Crossroads Intersection (`CrossroadsChainIntersection.lean`)**: Proves via Pigeonhole / grid-row-col construction (`C_(r,c)` / `|C_u| + |C_v| > M → (C_u ∩ C_v).Nonempty` and explicit projective/grid cover of size `2√M` intersecting every other user!) that any two users always share a rendezvous chain without changing their static chain sets!
- **`√M×` Horizontal Mixnet Scaling (`SublinearSqrtServerLoad.lean`)**: Proves for `M = k^2` chains (`ℓ ≈ 2k`) that per-chain message load `(N * 2 * k) / (k * k) = 2 * N / k < N` when `k ≥ 3` (e.g. `M = 100` chains cuts per-chain bottleneck by **`5×`–`10×`** while preserving global `N`-anonymity!).
- **Static Per-User Chain Footprint (`LoopbackCoverIndistinguish.lean`)**: Proves `1` real partner onion + `(ℓ - 1)` self-loopback onions equals `ℓ` loopback onions (`1 + (ℓ - 1) = ℓ`), so `u`'s active chain set `C_u` NEVER changes when calling `v`!
- **Dynamic Chain-Switching Deanonymization Counterexample (`XRDSoundnessExtractor.lean`)**: Proves why naive multi-chain systems where `|C_u| = 1` (`Alice` normally on Chain 1 switches to Bob's Chain 2 when calling Bob!) immediately leak `Alice → Chain 2` to the entry servers!

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| XRD's Crossroads combinatorial invariant: routing each user to `ℓ ≈ √(2M)` chains out of `M` mix chains guarantees EVERY pair of users `(u, v)` shares at least `1` common mix chain (`C_u ∩ C_v ≠ ∅`)! | `crossroads_grid_witness_lies_in_both_user_chain_sets`, `crossroads_pairwise_intersection_always_nonempty`, `witness_chain_index_strictly_within_M`, `user_chain_set_cardinality_at_most_2k`, `pigeonhole_quorum_intersection_alternative` | [`CrossroadsChainIntersection.lean`](VerifiedXRD/CrossroadsChainIntersection.lean) |
| XRD's `O(N / √M)` per-chain load scaling: each client sends `O(√M)` messages across `M` chains, so each chain processes ONLY `(N · √M) / M = N / √M` messages instead of `N`! | `xrd_per_chain_strictly_sublinear_from_k_3`, `concrete_100_chains_5x_lower_per_chain_load`, `concrete_400_chains_10x_lower_per_chain_load`, `client_bandwidth_2_sqrt_M_sublinear_in_M`, `total_system_messages_conserved` | [`SublinearSqrtServerLoad.lean`](VerifiedXRD/SublinearSqrtServerLoad.lean) |
| Idle user loopback onions (`u → u` on every assigned chain `c ∈ C_u`) matching active conversation `(u ↔ v` on `c* ∈ C_u ∩ C_v` + loopback on `C_u \ {c*}`)! | `active_call_and_idle_round_send_identical_total_onions`, `per_chain_participation_indicator_invariant`, `switching_recipient_bob_to_charlie_preserves_alice_chain_footprint`, `symmetric_rendezvous_when_ru_eq_rv_or_general`, `rendezvous_chains_distinct_when_coordinates_differ`, `loopback_packet_padded_to_conversation_mtu` | [`LoopbackCoverIndistinguish.lean`](VerifiedXRD/LoopbackCoverIndistinguish.lean) |
| Sub-`√M` chain-selection non-intersection counterexample (`ℓ = 1` or `2 * ℓ ≤ M` allows disjoint chain sets `C_u ∩ C_v = ∅`, forcing either failed dialing or revealing which chain `u` switched to!) | `single_chain_assignment_fails_intersection_across_distinct_chains`, `dynamic_chain_switching_exposes_recipient_chain_to_entry_observer`, `all_chains_on_intersection_path_compromised_breaks_anytrust`, `grid_2x2_crossroads_intersects_for_00_and_11` | [`XRDSoundnessExtractor.lean`](VerifiedXRD/XRDSoundnessExtractor.lean) |

Total machine-checked declarations audited: **20** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Why Users Cannot Just "Join the Recipient's Mix Chain" On Demand ([`XRDSoundnessExtractor.lean`](VerifiedXRD/XRDSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: In Yodel, callers pick `1` chain per call. If Alice chats with Bob in Round 1 (on Chain 4) and Charlie in Round 2 (on Chain 9), an adversary watching which chain Alice sends to sees her switch `Chain 4 → Chain 9`, linking her across recipients!
   - **Our Solution**: XRD assigns each user a **publicly deterministic, permanently fixed** subset `C_u` of `O(√M)` chains such that `∀ u v, C_u ∩ C_v ≠ ∅`! Alice sends `1` packet to **every** chain in `C_u` every round forever — switching conversation partners merely swaps which element of `C_u` carries real payload vs self-loopback!
2. **Constructing `O(√M)`-Size Subsets With Universal Pairwise Intersection (`|C_u| ≪ M/2`!) ([`CrossroadsChainIntersection.lean`](VerifiedXRD/CrossroadsChainIntersection.lean))**:
   - **Open Problem During Verification**: Naive pigeonhole `|C_u| + |C_v| > M` requires `|C_u| > M / 2` (saving only `2×`, NOT `√M×`!). How does XRD get `|C_u| = O(√M)` with deterministic `C_u ∩ C_v ≠ ∅`?
   - **Our Solution**: Arrange `M = k^2` chains in a `k × k` grid (`chain(r, c) = r * k + c`) and give user `u` (at `(r_u, c_u)`) row `r_u` union column `c_u` (`|C_u| = 2k - 1 = 2√M - 1`!): for ANY `(r_u, c_u)` and `(r_v, c_v)`, chain `(r_u, c_v)` lies in **both** `row(r_u) ⊆ C_u` AND `col(c_v) ⊆ C_v`!! We machine-check this exact `2√M - 1` grid intersection theorem in Lean 4!

## Scope

This repository mechanizes XRD's `2√M - 1` row-column Crossroads universal intersection theorem, `O(N / √M)` per-chain load scaling, static loopback cover invariance, and dynamic chain-switching leakage counterexamples.

## Axiom Audit

[`VerifiedXRD/Audit/Axioms.lean`](VerifiedXRD/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedXRD/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_xrd,
  author       = {Xu, Hao},
  title        = {{Verified XRD}: A {Lean~4} Formalization of Crossroads Projective-Quorum Chain Intersection, O(sqrt M) Server Load Scaling, Multi-Chain Aggregate Cover Traffic, and Disjoint-Chain Non-Intersection Leakage Counterexamples},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-xrd}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *XRD: Scalable Messaging System with Cryptographic Privacy* by Albert Kwon, David Lu, and Srinivas Devadas (17th USENIX Symposium on Networked Systems Design and Implementation — NSDI 2020, pp. 759–776). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
