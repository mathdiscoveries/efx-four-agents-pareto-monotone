# `EFXFourAgents` Module Index

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

- `Defs.lean`: Valuation profiles, partial/complete allocations, EFX0, EFX+, itemwise-unenvied pools (`IsUnenviedPool`),
  Pareto-monotone completion, favourite sets, and `B7` / strictly positive / padded definitions.
- `B7Counterexample.lean`: Pure algebraic 5-step proof of `B7` refutation, complete EFX0 and
  Pareto-monotone EFX+ separation existence proofs, strictly positive 2-level scaling refutation,
  and `m = 7 + k ≥ 7` padding.
- `ParetoCompletion.lean`: Envy-graph cycle/source-path dichotomy, envy-cycle rotation, unified
  path-shift move, envied-pool reduction, placement and champion moves, and `m ≤ n + 2` theorem.
- `StructuralLemmas.lean`: Distinct-favourites reduction, Hall-sufficiency theorem, single-wanter
  unenvied extension, and exponential `2^g` non-degenerate tie-breaking perturbation.
- `Sanity.lean`: Positive/negative calibration tests for all 21 definitions and canonical
  `*_nonvacuous` witnesses for all 7 binder-bearing compared theorems.
- `Verify.lean`: `113` explicitly listed `#print axioms` queries across `Defs.lean`,
  `B7Counterexample.lean`, `ParetoCompletion.lean`, `StructuralLemmas.lean`, and `Sanity.lean`.
