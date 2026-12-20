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
# Palomar Challenge Specification (`Challenge.lean`)

Generated and checked by AI systems.

Standalone public theorem specification for the 4-Agent Additive EFX and Pareto-Monotone
Completion formalization (`10` compared theorems). All definitions match `EFXFourAgents/Defs.lean`
verbatim so Palomar Comparator verifies byte-identical types.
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

/-! ## Compared Theorems (10 Theorems) -/

/-- `B7` refutes Pareto-monotone EFX0 completion (Conjecture E) for 4 restricted additive agents
at `m = 7` items, even from a partial EFX0 start with an unenvied pool of size 1. -/
theorem b7_refutes_conjecture_e :
    IsRestrictedVal b7Val b7Price b7Wanted ∧
    IsPartialAlloc b7Start ∧
    pool b7Start = {4} ∧
    IsEFX0 b7Val b7Start ∧
    IsUnenviedPool b7Val b7Start ∧
    ¬ ∃ Y : Fin 4 → Finset (Fin 7), ParetoExtends b7Val b7Start Y := by
  sorry

/-- `B7` nevertheless admits a complete EFX0 allocation and a Pareto-monotone EFX+ completion of
`b7Start`. -/
theorem b7_has_complete_efx0_and_efxplus_extension :
    (∃ Y : Fin 4 → Finset (Fin 7), IsCompleteAlloc Y ∧ IsEFX0 b7Val Y) ∧
    (∃ Y : Fin 4 → Finset (Fin 7), ParetoExtendsPlus b7Val b7Start Y) := by
  sorry

/-- Strictly positive 2-level scaling of `B7` (where EFX0 and EFX+ coincide) still refutes
Pareto-monotone completion from `b7Start`. -/
theorem b7_strictly_positive_refutes_pareto_completion :
    (∀ i g, 0 < b7PosVal i g) ∧
    IsPartialAlloc b7Start ∧
    pool b7Start = {4} ∧
    IsEFX0 b7PosVal b7Start ∧
    IsUnenviedPool b7PosVal b7Start ∧
    ¬ ∃ Y : Fin 4 → Finset (Fin 7), ParetoExtends b7PosVal b7Start Y := by
  sorry

/-- Padding `B7` with `k` unwanted items refutes Conjecture E for every `m = 7 + k ≥ 7` with 4
restricted additive agents and an unenvied pool of size 1. -/
theorem conjecture_e_fails_all_m_ge_7 (k : ℕ) :
    IsRestrictedVal (b7PaddedVal k) (b7PaddedPrice k) (b7PaddedWanted k) ∧
    IsPartialAlloc (b7PaddedStart k) ∧
    pool (b7PaddedStart k) = {⟨4, Nat.lt_add_right k (of_decide_eq_true rfl : 4 < 7)⟩} ∧
    IsEFX0 (b7PaddedVal k) (b7PaddedStart k) ∧
    IsUnenviedPool (b7PaddedVal k) (b7PaddedStart k) ∧
    ¬ ∃ Y : Fin 4 → Finset (Fin (7 + k)), ParetoExtends (b7PaddedVal k) (b7PaddedStart k) Y := by
  sorry

/-- Every partial EFX0 split under nonnegative additive valuations can be replaced, with every
agent's own value weakly increasing, by either a complete EFX0 allocation or a partial EFX0 split
with a nonempty unenvied pool. -/
theorem envied_pool_reduction {n m : ℕ} (v : Fin n → Fin m → ℝ) (hv : IsNonnegVal v)
    (X : Fin n → Finset (Fin m)) (hpart : IsPartialAlloc X) (hefx : IsEFX0 v X) :
    ∃ Y : Fin n → Finset (Fin m),
      IsPartialAlloc Y ∧ IsEFX0 v Y ∧
      (∀ i, bundleVal v i (X i) ≤ bundleVal v i (Y i)) ∧
      (IsCompleteAlloc Y ∨ ((pool Y).Nonempty ∧ IsUnenviedPool v Y)) := by
  sorry

/-- Conjecture E holds unconditionally for `n ≥ 2` agents, `m ≤ n + 2` items, and any
nonnegative additive valuations (with ties, zeros, and envied pools allowed). -/
theorem conjecture_e_holds_m_le_n_add_2 {n m : ℕ} (hn : 2 ≤ n) (hm : m ≤ n + 2)
    (v : Fin n → Fin m → ℝ) (hv : IsNonnegVal v)
    (X : Fin n → Finset (Fin m)) (hpart : IsPartialAlloc X) (hefx : IsEFX0 v X) :
    ∃ Y : Fin n → Finset (Fin m), ParetoExtends v X Y := by
  sorry

/-- Distinct favourites reduction (Lemma 1): adding pairwise distinct favourite items `f i` to any
EFX0 partition of the remaining `m - n` items yields a complete EFX0 allocation of all `m` items. -/
theorem distinct_favourites_efx0_reduction {n m : ℕ}
    (v : Fin n → Fin m → ℝ) (hv : IsNonnegVal v)
    (f : Fin n → Fin m) (hf_inj : Function.Injective f)
    (hf_fav : ∀ i : Fin n, f i ∈ favSet v i)
    (B : Fin n → Finset (Fin m)) (hB_part : IsPartialAlloc B) (hB_efx : IsEFX0 v B)
    (hB_cover : pool B = Finset.univ.image f) :
    IsCompleteAlloc (fun i => insert (f i) (B i)) ∧
    IsEFX0 v (fun i => insert (f i) (B i)) := by
  sorry

/-- Hall-sufficiency reduction (Corollary 1c): if every smaller item count `m' < m` admits a
complete EFX0 allocation for all nonnegative additive `n`-agent profiles (`n ≥ 1`), and the
favourite sets `favSet v i` satisfy Hall's marriage condition `∀ S, S.card ≤ (S.biUnion (favSet v)).card`,
then `v` admits a complete EFX0 allocation. Equivalently, any minimum-item additive EFX0
counterexample must fail Hall's condition on its favourite sets. -/
theorem hall_favourites_implies_efx0_from_smaller {n m : ℕ} (hn : 1 ≤ n)
    (v : Fin n → Fin m → ℝ) (hv : IsNonnegVal v)
    (hhall : ∀ S : Finset (Fin n), S.card ≤ (S.biUnion (favSet v)).card)
    (hsmaller : ∀ m' < m, ∀ v' : Fin n → Fin m' → ℝ, IsNonnegVal v' →
      ∃ X' : Fin n → Finset (Fin m'), IsCompleteAlloc X' ∧ IsEFX0 v' X') :
    ∃ X : Fin n → Finset (Fin m), IsCompleteAlloc X ∧ IsEFX0 v X := by
  sorry

/-- Under restricted additive valuations, if a partial EFX0 split leaves exactly one item `g`
unallocated, no agent other than `i` wants `g`, and no other agent values `i`'s bundle above its
own, then giving `g` to `i` yields a complete EFX0 allocation leaving nobody worse off. -/
theorem single_wanter_unenvied_extension {n m : ℕ}
    (v : Fin n → Fin m → ℝ) (p : Fin m → ℝ) (W : Fin n → Finset (Fin m))
    (hrest : IsRestrictedVal v p W)
    (X : Fin n → Finset (Fin m)) (hpart : IsPartialAlloc X) (hefx : IsEFX0 v X)
    (g : Fin m) (hpool : pool X = {g})
    (i : Fin n) (honly : ∀ j : Fin n, j ≠ i → g ∉ W j)
    (hunenv : ∀ j : Fin n, j ≠ i → bundleVal v j (X i) ≤ bundleVal v j (X j)) :
    ParetoExtends v X (fun a => if a = i then insert g (X i) else X a) := by
  sorry

/-- Tie-breaking perturbation reduction: every nonnegative additive profile `v` admits `ε > 0`
making `v'(i, g) = v(i, g) + ε · 2^g` strictly positive and non-degenerate while transferring
partial EFX0 and unenvied-pool properties back to `v`. -/
theorem nondegenerate_perturbation_preserves_efx0_and_unenvied {n m : ℕ}
    (v : Fin n → Fin m → ℝ) (hv : IsNonnegVal v) :
    ∃ ε : ℝ, 0 < ε ∧
      let v' : Fin n → Fin m → ℝ := fun i g => v i g + ε * (2 : ℝ) ^ (g : ℕ)
      (∀ i g, 0 < v' i g) ∧
      (∀ i : Fin n, ∀ S T : Finset (Fin m), S ≠ T → bundleVal v' i S ≠ bundleVal v' i T) ∧
      (∀ X : Fin n → Finset (Fin m), IsEFX0 v' X → IsEFX0 v X) ∧
      (∀ X : Fin n → Finset (Fin m), IsUnenviedPool v' X → IsUnenviedPool v X) := by
  sorry

end EFXFourAgents
