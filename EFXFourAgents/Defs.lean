/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Card
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic

/-!
# Core Definitions for 4-Agent Additive EFX and Pareto-Monotone Completion

Generated and checked by AI systems.

Defines additive nonnegative valuations, restricted additive valuations, partial and complete
allocations, EFX0 (removing any single item, including zero-valued items), EFX+ (removing any
positively valued item), unenvied pools, Pareto-monotone completion, and the explicit 4-agent
7-item counterexample `B7` (together with its strictly positive 2-level scaling and `m ≥ 7`
padded family).
-/

@[expose] public section

namespace EFXFourAgents

open scoped BigOperators

/-! ## Valuation and Allocation Definitions -/

/-- A profile of `n` additive valuation functions over `m` indivisible items is nonnegative
if every agent values every item at `≥ 0`. -/
def IsNonnegVal {n m : ℕ} (v : Fin n → Fin m → ℝ) : Prop :=
  ∀ (i : Fin n) (g : Fin m), 0 ≤ v i g

/-- A valuation profile is restricted additive with item prices `p` and wanted sets `W` if
every item has positive price `p g > 0` and each agent `i` values item `g` at `p g` when
`g ∈ W i` and `0` otherwise. -/
def IsRestrictedVal {n m : ℕ} (v : Fin n → Fin m → ℝ)
    (p : Fin m → ℝ) (W : Fin n → Finset (Fin m)) : Prop :=
  (∀ g : Fin m, 0 < p g) ∧ ∀ (i : Fin n) (g : Fin m), v i g = if g ∈ W i then p g else 0

/-- Additive value `V_i(S) = ∑_{g ∈ S} v_i(g)` of bundle `S` to agent `i`. -/
def bundleVal {n m : ℕ} (v : Fin n → Fin m → ℝ) (i : Fin n) (S : Finset (Fin m)) : ℝ :=
  ∑ g ∈ S, v i g

/-- A partial allocation assigns pairwise disjoint bundles to the `n` agents. -/
def IsPartialAlloc {n m : ℕ} (X : Fin n → Finset (Fin m)) : Prop :=
  ∀ i j : Fin n, i ≠ j → Disjoint (X i) (X j)

/-- The unallocated pool of items not assigned to any agent under `X`. -/
def pool {n m : ℕ} (X : Fin n → Finset (Fin m)) : Finset (Fin m) :=
  Finset.univ \ (Finset.univ.biUnion X)

/-- A complete allocation is a partial allocation with an empty unallocated pool. -/
def IsCompleteAlloc {n m : ℕ} (X : Fin n → Finset (Fin m)) : Prop :=
  IsPartialAlloc X ∧ pool X = ∅

/-- EFX0 ("envy-free up to any item", zero-valued items included): for every `i ≠ j` and every
item `g ∈ X j`, agent `i` values `X i` at least as much as `X j \ {g}`. -/
def IsEFX0 {n m : ℕ} (v : Fin n → Fin m → ℝ) (X : Fin n → Finset (Fin m)) : Prop :=
  ∀ i j : Fin n, i ≠ j → ∀ g ∈ X j, bundleVal v i (X j \ {g}) ≤ bundleVal v i (X i)

/-- EFX+ ("envy-free up to any positively valued item"): for every `i ≠ j` and every item
`g ∈ X j` with `v_i(g) > 0`, agent `i` values `X i` at least as much as `X j \ {g}`. -/
def IsEFXPlus {n m : ℕ} (v : Fin n → Fin m → ℝ) (X : Fin n → Finset (Fin m)) : Prop :=
  ∀ i j : Fin n, i ≠ j → ∀ g ∈ X j, 0 < v i g → bundleVal v i (X j \ {g}) ≤ bundleVal v i (X i)

/-- A partial allocation `X` has an unenvied pool if no agent strictly prefers any single
item in `pool X` to their own bundle. -/
def IsUnenviedPool {n m : ℕ} (v : Fin n → Fin m → ℝ) (X : Fin n → Finset (Fin m)) : Prop :=
  ∀ i : Fin n, ∀ g ∈ pool X, v i g ≤ bundleVal v i (X i)

/-- Complete allocation `Y` Pareto-monotonely extends partial allocation `X` under EFX0 if `Y` is
complete, EFX0, and leaves no agent worse off (`V_i(Y_i) ≥ V_i(X_i)` for every `i`). -/
def ParetoExtends {n m : ℕ} (v : Fin n → Fin m → ℝ)
    (X Y : Fin n → Finset (Fin m)) : Prop :=
  IsCompleteAlloc Y ∧ IsEFX0 v Y ∧ ∀ i : Fin n, bundleVal v i (X i) ≤ bundleVal v i (Y i)

/-- Complete allocation `Y` Pareto-monotonely extends partial allocation `X` under EFX+. -/
def ParetoExtendsPlus {n m : ℕ} (v : Fin n → Fin m → ℝ)
    (X Y : Fin n → Finset (Fin m)) : Prop :=
  IsCompleteAlloc Y ∧ IsEFXPlus v Y ∧ ∀ i : Fin n, bundleVal v i (X i) ≤ bundleVal v i (Y i)

/-- Favourite item set of agent `i`: items achieving agent `i`'s maximum single-item value. -/
noncomputable def favSet {n m : ℕ} (v : Fin n → Fin m → ℝ) (i : Fin n) : Finset (Fin m) :=
  Finset.univ.filter fun g => ∀ h : Fin m, v i h ≤ v i g

/-! ## Explicit 4-Agent 7-Item Counterexample `B7` and Padded Family (`m ≥ 7`) -/

/-- Item prices of `B7`: `a=3, b=10, c=5, d=5, e=9, f=12, g=1`. -/
def b7Price : Fin 7 → ℝ :=
  ![3, 10, 5, 5, 9, 12, 1]

/-- Wanted item sets of the 4 agents in `B7`:
agent 0 `{b,d,e}`, agent 1 `{c,e,f}`, agent 2 `{a,b,c,g}`, agent 3 `{a,d,f}`. -/
def b7Wanted : Fin 4 → Finset (Fin 7)
  | ⟨0, _⟩ => {1, 3, 4}
  | ⟨1, _⟩ => {2, 4, 5}
  | ⟨2, _⟩ => {0, 1, 2, 6}
  | ⟨3, _⟩ => {0, 3, 5}

/-- Restricted additive valuation profile of `B7`. -/
def b7Val (i : Fin 4) (g : Fin 7) : ℝ :=
  if g ∈ b7Wanted i then b7Price g else 0

/-- Strictly positive 2-level additive scaling of `B7`: `100 * p_g` if wanted, `1` if unwanted. -/
def b7PosVal (i : Fin 4) (g : Fin 7) : ℝ :=
  if g ∈ b7Wanted i then 100 * b7Price g else 1

/-- Partial EFX0 starting allocation of `B7`:
`X_0 = {b}`, `X_1 = {f}`, `X_2 = {c, g}`, `X_3 = {a, d}`, leftover pool `{e}`. -/
def b7Start : Fin 4 → Finset (Fin 7)
  | ⟨0, _⟩ => {1}
  | ⟨1, _⟩ => {5}
  | ⟨2, _⟩ => {2, 6}
  | ⟨3, _⟩ => {0, 3}

/-- Prices for the `m = 7 + k` padded family extending `B7` (padding items carry price `1`). -/
def b7PaddedPrice (k : ℕ) (g : Fin (7 + k)) : ℝ :=
  if h : g.1 < 7 then b7Price ⟨g.1, h⟩ else 1

/-- Wanted item sets for the `m = 7 + k` padded family (no agent wants any padding item `g ≥ 7`). -/
def b7PaddedWanted (k : ℕ) (i : Fin 4) : Finset (Fin (7 + k)) :=
  (b7Wanted i).map ⟨fun g => ⟨g.1, Nat.lt_add_right k g.2⟩, fun a b h => Fin.ext (congrArg Fin.val h :)⟩

/-- Restricted additive valuation profile for the `m = 7 + k` padded family. -/
def b7PaddedVal (k : ℕ) (i : Fin 4) (g : Fin (7 + k)) : ℝ :=
  if g ∈ b7PaddedWanted k i then b7PaddedPrice k g else 0

/-- Starting partial allocation for the `m = 7 + k` padded family:
places all `k` unwanted padding items into `X_2`, keeping `pool = {4}`. -/
def b7PaddedStart (k : ℕ) : Fin 4 → Finset (Fin (7 + k))
  | ⟨0, _⟩ => {⟨1, Nat.lt_add_right k (of_decide_eq_true rfl : 1 < 7)⟩}
  | ⟨1, _⟩ => {⟨5, Nat.lt_add_right k (of_decide_eq_true rfl : 5 < 7)⟩}
  | ⟨2, _⟩ =>
      insert ⟨2, Nat.lt_add_right k (of_decide_eq_true rfl : 2 < 7)⟩ (insert ⟨6, Nat.lt_add_right k (of_decide_eq_true rfl : 6 < 7)⟩ (Finset.univ.filter fun g : Fin (7 + k) => 7 ≤ g.1))
  | ⟨3, _⟩ => {⟨0, Nat.lt_add_right k (of_decide_eq_true rfl : 0 < 7)⟩, ⟨3, Nat.lt_add_right k (of_decide_eq_true rfl : 3 < 7)⟩}

end EFXFourAgents
