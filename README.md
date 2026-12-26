# 4-Agent Additive EFX and Pareto-Monotone Completion (Lean 4)

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

## Overview

Pure-kernel Lean 4 (`v4.35.0` + Mathlib) formalization settling the Pareto-monotone EFX0
completion dichotomy for 4 restricted additive agents and proving core structural
EFX0 reductions.

`Solution.lean` and the audited library modules under `EFXFourAgents/` prove all `10` compared
theorems with `0 sorry`, `0 native_decide`, and only the three standard Lean 4 axioms
`{propext, Quot.sound, Classical.choice}`. Independent Palomar Comparator verification of
`Solution.lean` against `Challenge.lean` runs in the Palomar submission pipeline after
submission; `Challenge.lean` holds the standalone theorem specifications with `sorry`
placeholders by design of the Comparator interface.

## Main Results (`5` Main Theorems + `5` Supporting Reductions = `10/10` Compared Targets)

1. **Pareto-Monotone Completion Refutation for Every `m ≥ 7` (`B7Counterexample.lean`):**
   - `b7_refutes_conjecture_e`: Explicit 4-agent, 7-item restricted additive instance `B7` with
     itemwise-unenvied pool `{4}` (`IsUnenviedPool`) admitting no Pareto-monotone EFX0 completion.
   - `b7_has_complete_efx0_and_efxplus_extension`: Existence theorem (proved via concrete
     allocations in `B7Counterexample.lean`) showing `B7` admits a complete EFX0 allocation and a
     Pareto-monotone EFX+ completion of `b7Start`.
   - `b7_strictly_positive_refutes_pareto_completion`: Separate 7-item strictly positive scaling of
     `B7` with two values per good (outside the restricted additive class; strict positivity makes
     EFX0 and EFX+ coincide) that refutes Pareto-monotone completion from `b7Start`.
   - `conjecture_e_fails_all_m_ge_7`: Zero-valued unwanted-item padding of `B7` refutes
     Pareto-monotone EFX0 completion for 4 restricted additive agents at every `m = 7 + k ≥ 7`.
2. **Positive Bound for `m ≤ n + 2` (`ParetoCompletion.lean`):**
   - `envied_pool_reduction` (supporting): Envy-cycle rotation and source-to-envier path shifts
     reduce any partial EFX0 split (nobody worse off) to either a complete EFX0 split or an
     itemwise-unenvied pool (`IsUnenviedPool`: no single leftover item beats any agent's bundle).
   - `conjecture_e_holds_m_le_n_add_2` (main): Every partial EFX0 split for `n ≥ 2` additive
     agents (`v ≥ 0`, ties/zeros and envied pools included) with `m ≤ n + 2` items extends to a
     complete EFX0 allocation leaving nobody worse off. (Together with
     `conjecture_e_fails_all_m_ge_7`, `m = 7` is sharp for `n = 4`.)
3. **Supporting Structural EFX0 Reductions (`StructuralLemmas.lean`):**
   - `distinct_favourites_efx0_reduction` (supporting, generalizing Alkassar et al. Lemma 5),
   - `hall_favourites_implies_efx0_from_smaller` (supporting, via Hall's marriage theorem),
   - `single_wanter_unenvied_extension` (supporting),
   - `nondegenerate_perturbation_preserves_efx0_and_unenvied` (supporting, extending Chaudhury et
     al. Lemma 1 and Mahara Lemma 18 to itemwise pool non-envy).

## Verification

- `lake build EFXFourAgents Challenge Solution`
- `lake env lean EFXFourAgents/Verify.lean` (issues `113` explicitly listed `#print axioms` queries in `EFXFourAgents/`)
- `formalization.yaml` maps all 10 informal statements to their Lean declarations.
- `sources/references-checked.md` records related prior-work literature and scope limits.

## Prior Work and Antecedents

- **Hannaneh Akrami, Simon Mackenzie, Alexander Mayorov, Kurt Mehlhorn, Shreyas Srinivas, Mashbat Suzuki, and Christoph Weidenbach**, *"EFX Need Not Exist"* (`https://arxiv.org/abs/2604.18216`, arXiv:2604.18216v4) — Theorem 1.3 constructs weighted-coverage (monotone submodular) counterexamples admitting no EFX allocation for every `n >= 3` and `m >= n + 5`. Read in part (2026-12-17): arXiv:2604.18216v4 PDF, abstract, Section 1, and Theorem 1.3.
- **Guanyu Cui, Zihe Wang, and Zhewei Wei**, *"The Exact Threshold for EFX with Monotone Valuations"* (`https://arxiv.org/abs/2612.20620`, arXiv:2612.20620v1) — Theorem 1 and Corollary 2 prove complete EFX existence for arbitrary monotone valuations when `m <= n + 4`. Read in part (2026-12-17): arXiv:2612.20620v1 PDF, abstract, Section 1, Theorem 1, and Corollary 2.
- **Bhaskar Ray Chaudhury, Telikepalli Kavitha, Kurt Mehlhorn, and Alkmini Sgouritsa**, *"A Little Charity Guarantees Almost Envy-Freeness"* (`https://arxiv.org/abs/1907.04596`, arXiv:1907.04596v3) — Section 2 introduces minimal envied subsets (Definition 3), charity update rules `U0`, `U1`, `U2`, and welfare/pool-size progress (Lemmas 4–7). Read in part (2026-12-17, 2026-12-18): arXiv:1907.04596v3 PDF, page 1 author header (spelled Telikepalli Kavitha; arXiv API metadata records Tellikepalli Kavitha), abstract, Section 1, and Section 2 Definition 3 and Lemmas 4–7.
- **Bhaskar Ray Chaudhury, Jugal Garg, Kurt Mehlhorn, Ruta Mehta, and Pranabendu Misra**, *"Improving EFX Guarantees through Rainbow Cycle Number"* (`https://arxiv.org/abs/2103.01628`, arXiv:2103.01628v1) — Theorem 25 exhibits a four-agent, nine-good unrestricted additive instance with a partial `(1 - eps)`-EFX allocation on eight goods (one unallocated good `g9`) where every complete `(1 - eps)`-EFX allocation leaves agent `a` strictly worse off. Read in part (2026-12-18): arXiv:2103.01628v1 PDF, abstract, Theorem 25, and construction setup.
- **Franklin Camacho, Rigoberto Fonseca-Delgado, Ramón Pino Pérez, and Guido Tapia**, *"Generalized binary utility functions and fair allocations"* (`https://arxiv.org/abs/2109.08461`, arXiv:2109.08461v2, 2026; v1, 2021) — Definitions 1–2 define generalized binary (g-binary) goods (requiring at least one wanter per good) and EFX removing positively valued goods only (EFX+); Theorem 8 gives an `O(m log m + mn)`-time welfare-maximizing EFX+ and PO allocation. Read in part (2026-12-18): arXiv:2109.08461v2 PDF, abstract, Section 1, Definitions 1–2, and Theorem 8.
- **Richard J. Lipton, Evangelos Markakis, Elchanan Mossel, and Amin Saberi**, *"On approximately fair allocations of indivisible goods"* (`https://doi.org/10.1145/988772.988792`, Proc. 5th ACM Conf. Electronic Commerce (EC '04), 2004, pp. 125–131) — Introduces the envy-cycle elimination procedure for indivisible goods, adapted to EFX by Plaut and Roughgarden (Section 6, Lemma 6.1) and formalized as `envy_cycle_rotation` in `ParetoCompletion.lean`. Bibliographic metadata verified via Crossref DOI `10.1145/988772.988792` and Semantic Scholar (2026-12-20; paywalled ACM EC 2004 proceedings text not read, OA status CLOSED); envy-cycle attribution verified in Plaut and Roughgarden (`arXiv:1707.04769v3`, Section 1, Section 6 Lemma 6.1, ref. [20]).
- **Benjamin Plaut and Tim Roughgarden**, *"Almost envy-freeness with general valuations"* (`https://doi.org/10.1137/19M124397X`, SIAM J. Discrete Math. 34 (2020) 1039–1068; arXiv:1707.04769v3) — Theorem 4.3 establishes EFX existence for two players with general valuations; Section 6 Lemma 6.1 adapts envy-cycle elimination from Lipton et al. (EC 2004) to EFX. Read in part (2026-12-14, 2026-12-18): arXiv:1707.04769v3 PDF, abstract, Section 1 opening, Sections 4.2–4.3, and Section 6 Lemma 6.1; journal volume and pages checked against Crossref record DOI 10.1137/19M124397X; journal text not read.
- **Bhaskar Ray Chaudhury, Jugal Garg, and Kurt Mehlhorn**, *"EFX exists for three agents"* (`https://doi.org/10.1145/3616009`, J. ACM 71 (2024); arXiv:2002.05119v3) — Establishes EFX existence for three additive agents, introduces binary `2^g` perturbation (Lemma 1) and unique-source champion improvement (Observation 6, Corollary 7), and documents a three-agent non-restricted additive barrier at seven goods (Section 5, Theorem 21 and Table 3, where good `g1` has values 8 and 5 for two agents). Read in part (2026-12-14, 2026-12-17): arXiv:2002.05119v3 PDF, abstract, Section 1, Lemma 1, Observation 6, Corollary 7, and Section 5; journal volume checked against Crossref record DOI 10.1145/3616009.
- **Ben Berger, Avi Cohen, Michal Feldman, and Amos Fiat**, *"(Almost full) EFX exists for four agents (and beyond)"* (`https://arxiv.org/abs/2102.10654`, arXiv:2102.10654v2) — Theorem 1 proves every four-agent additive instance admits an EFX allocation with at most one unallocated good, which is not envied by any agent; non-degeneracy is introduced via the Section 2 reduction to nice cancelable valuations. Read in part (2026-12-14, 2026-12-18): arXiv:2102.10654v2 PDF, abstract, Section 1 Theorem 1 with Table 1, and Section 2 definitions.
- **Ryoga Mahara**, *"Extension of additive valuations to general valuations on the existence of EFX"* (`https://arxiv.org/abs/2107.09901`, arXiv:2107.09901v2) — Proves a non-degenerate `m <= n + 2` Pareto-improvable cycle result (Lemma 16, where the absence of such a cycle forces `m = n + 3`), complete EFX existence for `m <= n + 3` (Theorem 3), a three-agent seven-good general-valuation barrier against lexicographic improvement (Theorem 17), and binary `2^g` tie-breaking perturbation with backward EFX transfer (Appendix A, Lemma 18). Read in full (2026-12-14, 2026-12-17, 2026-12-18): arXiv:2107.09901v2 PDF, all sections and Appendix A.
- **Siddharth Barman, Debajyoti Kar, and Shraddha Pathak**, *"Parameterized guarantees for almost envy-free allocations"* (`https://arxiv.org/abs/2312.13791`, arXiv:2312.13791v1) — Establishes EFX+ for restricted additive valuations (the paper's EFx removes positively valued goods only, and its Theorem 1 factor equals 1 at range parameter 1, the restricted additive case; the paper does not use the name EFX+). Read in part (2026-12-14): arXiv:2312.13791v1 PDF, Sections 1–7 in full; Appendices A–C not read.
- **Eyad Alkassar, Mahmoud Fouz, and Kurt Mehlhorn**, *"Complete EFX allocations exist for four additive agents and up to nine goods"* (`https://arxiv.org/abs/2608.08590`, arXiv:2608.08590v1) — Computer-assisted proof that complete EFX allocations exist for four additive agents and up to nine goods; Lemma 5 gives the four-agent distinct-favourites hand layer. Read in full (2026-12-14, 2026-12-17): arXiv:2608.08590v1 PDF, Sections 1–9 and Appendix A.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
- **Yaqiao Li**, *"EFX exists for four agents along a cycle or at most ten goods"* (`https://arxiv.org/abs/2612.36871`, arXiv:2612.36871v1) — Theorem 2 states that complete EFX allocations, with the deletion test over every good including zero-valued ones, exist for four agents with nonnegative additive valuations and at most ten goods, by a partially computer-assisted proof; an unrefereed preprint. Read in part (2026-12-25): arXiv:2612.36871v1 PDF, abstract, Sections 1 and 1.1, the openings of Sections 2 and 7, and the proof of Theorem 2 in Section 9.1.
