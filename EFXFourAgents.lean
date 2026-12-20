/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EFXFourAgents.Defs
public import EFXFourAgents.B7Counterexample
public import EFXFourAgents.ParetoCompletion
public import EFXFourAgents.StructuralLemmas
public import EFXFourAgents.Sanity

/-!
# 4-Agent Additive EFX and Pareto-Monotone Completion (`EFXFourAgents`)

Generated and checked by AI systems.

Root module aggregating the pure-kernel Lean 4 formalization of the Conjecture E dichotomy
(`m ≤ n + 2` holds unconditionally for all additive nonnegative valuations including envied
pools; `m ≥ 7` fails for 4 restricted additive agents via the explicit 7-item counterexample `B7`
and its zero-valued `k`-item padding), together with a separate strictly positive 2-level scaling
of `B7` on 7 items (outside the restricted additive class, where strict positivity makes `EFX0`
and `EFX+` coincide), `EFX0`/`EFX+` separation on `B7`, itemwise-unenvied pool reduction,
distinct-favourites reduction, Hall-sufficiency reduction (minimal-counterexample Hall deficiency
as contrapositive), single-wanter unenvied extension, and non-degenerate tie-breaking perturbation.
-/
