# Formalization Barriers, Scope, and Primary Antecedents (`EFXFourAgents`)

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

## Formalization Scope and Barriers

- **Compared theorem coverage:** `10/10` (`100%`) pure-kernel Lean 4 (`5` main theorems and `5`
  supporting structural reductions; `0 sorry` in `Solution.lean` and the `EFXFourAgents` library,
  `0 native_decide`, standard axioms `{propext, Quot.sound, Classical.choice}` only;
  `Challenge.lean` intentionally holds 10 Palomar Comparator `sorry` placeholders) for the
  Pareto-monotone EFX0 completion dichotomy (`m ≤ n + 2` vs `m ≥ 7`) and supporting EFX0
  reductions.
- **Explicitly outside this Lean formalization:**
  1. General existence of complete EFX0 allocations for 4 additive agents with `m ≥ 10` goods
     remains open.
  2. Pareto-monotone EFX+ completion for restricted additive valuations remains open (and `B7`
     does not refute it, as shown by `b7_has_complete_efx0_and_efxplus_extension`).
  3. Separate finite computational searches over listed restricted instance families are not
     Lean-checked and lie outside the 10 compared theorems in this package.

## Primary Antecedents

- **H. Akrami, S. Mackenzie, A. Mayorov, K. Mehlhorn, S. Srinivas, M. Suzuki, and C. Weidenbach**,
  *"EFX Need Not Exist"* (`arXiv:2604.18216v4`, Theorem 1.3): weighted-coverage (monotone
  submodular) counterexamples admitting no EFX allocation for every `n ≥ 3` and `m ≥ n + 5`.
- **G. Cui, Z. Wang, and Z. Wei**, *"The Exact Threshold for EFX with Monotone Valuations"*
  (`arXiv:2612.20620v1`, Theorem 1 and Corollary 2): complete EFX existence for arbitrary monotone
  valuations when `m ≤ n + 4`.
- **B. R. Chaudhury, T. Kavitha, K. Mehlhorn, and A. Sgouritsa**, *"A Little Charity Guarantees
  Almost Envy-Freeness"* (`arXiv:1907.04596v3`, Section 2, Definition 3 and Lemmas 4–7):
  minimal envied subsets, charity update rules `U0`, `U1`, `U2`, and welfare/pool-size progress.
- **B. R. Chaudhury, J. Garg, K. Mehlhorn, R. Mehta, and P. Misra**, *"Improving EFX Guarantees
  through Rainbow Cycle Number"* (`arXiv:2103.01628v1`, Theorem 25): four-agent, nine-good
  unrestricted additive barrier against lexicographic `(1 - ε)`-EFX improvement from an
  eight-good partial allocation.
- **F. Camacho, R. Fonseca-Delgado, R. Pino Pérez, and G. Tapia**, *"Generalized binary utility
  functions and fair allocations"* (`arXiv:2109.08461v2`, 2026; v1, 2021; Definitions 1–2 and
  Theorem 8): welfare-maximizing EFX+ and PO allocations in `O(m log m + mn)` time for
  generalized binary goods (requiring at least one wanter per good).
- **R. J. Lipton, E. Markakis, E. Mossel, and A. Saberi**, *"On approximately fair allocations of
  indivisible goods"* (`Proc. 5th ACM Conf. Electronic Commerce (EC '04)`, 2004, pp. 125–131;
  DOI `10.1145/988772.988792`): introduces the envy-cycle elimination procedure for indivisible
  goods, adapted to EFX by Plaut and Roughgarden (Section 6, Lemma 6.1) and formalized as
  `envy_cycle_rotation` in `ParetoCompletion.lean` (Crossref metadata verified 2026-12-20;
  paywalled ACM EC 2004 text not read; attribution verified in `arXiv:1707.04769v3` Section 6
  Lemma 6.1).
- **B. Plaut and T. Roughgarden**, *"Almost envy-freeness with general valuations"*
  (`SIAM J. Discrete Math. 34 (2020) 1039–1068`, `arXiv:1707.04769v3`, Theorem 4.3 and Section 6
  Lemma 6.1): two-agent EFX existence (Theorem 4.3) and adaptation of envy-cycle elimination from
  Lipton et al. (EC 2004) to EFX (Section 6, Lemma 6.1).
- **B. R. Chaudhury, J. Garg, and K. Mehlhorn**, *"EFX exists for three agents"*
  (`J. ACM 71 (2024)`, `arXiv:2002.05119v3`): three-agent additive EFX existence, binary `2^g`
  tie-breaking perturbation (Lemma 1), unique-source champion improvement (Observation 6 and
  Corollary 7), and a three-agent non-restricted barrier at seven goods (Section 5, Theorem 21 and
  Table 3).
- **B. Berger, A. Cohen, M. Feldman, and A. Fiat**, *"(Almost full) EFX exists for four agents
  (and beyond)"* (`arXiv:2102.10654v2`, Theorem 1 and Section 2): every four-agent additive
  instance admits an EFX allocation with at most one unallocated good (which is unenvied);
  non-degeneracy is introduced via the Section 2 reduction.
- **R. Mahara**, *"Extension of additive valuations to general valuations on the existence of EFX"*
  (`arXiv:2107.09901v2`): non-degenerate `m ≤ n + 2` cycle progress (Lemma 16), complete EFX for
  `m ≤ n + 3` (Theorem 3), three-agent seven-good general-valuation barrier against lexicographic
  improvement (Theorem 17), and binary `2^g` tie-breaking perturbation with backward EFX transfer
  (Appendix A, Lemma 18).
- **S. Barman, D. Kar, and S. Pathak**, *"Parameterized guarantees for almost envy-free
  allocations"* (`arXiv:2312.13791v1`, Theorem 1 at range parameter 1): complete EFX+ allocations
  for restricted additive valuations.
- **E. Alkassar, M. Fouz, and K. Mehlhorn**, *"Complete EFX allocations exist for four additive
  agents and up to nine goods"* (`arXiv:2608.08590v1`): four-agent additive EFX up to nine goods,
  including the four-agent distinct-favourites hand layer (Lemma 5).
