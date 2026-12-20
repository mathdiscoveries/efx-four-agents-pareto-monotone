/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EFXFourAgents.Defs

import Mathlib.Tactic

/-!
# Counterexample `B7`, Strictly Positive Scaling, `EFX0`/`EFX+` Separation, and `m ≥ 7` Padding

Generated and checked by AI systems.

Proves in pure-kernel Lean 4 (`0 sorry`, `0 native_decide`, standard axioms only):
1. `b7_refutes_conjecture_e`: `B7` is a 4-agent, 7-item restricted additive instance whose
   partial EFX0 start (`pool = {4}`, unenvied) admits no Pareto-monotone EFX0 completion.
2. `b7_has_complete_efx0_and_efxplus_extension`: `B7` nevertheless admits a complete EFX0
   allocation AND admits a Pareto-monotone EFX+ completion of `b7Start`.
3. `b7_strictly_positive_refutes_pareto_completion`: the strictly positive 2-level scaling
   `b7PosVal` (where EFX0 and EFX+ coincide) also admits no Pareto-monotone completion from
   `b7Start`.
4. `conjecture_e_fails_all_m_ge_7`: padding `B7` with `k` unwanted items refutes Conjecture E
   for every `m = 7 + k ≥ 7` with 4 restricted additive agents and an unenvied pool.
-/

@[expose] public section

namespace EFXFourAgents

open scoped BigOperators

/-! ## General Helper Lemmas for Finite Sums and Allocations -/

lemma bundleVal_mono {n m : ℕ} {v : Fin n → Fin m → ℝ} (hv : IsNonnegVal v)
    (i : Fin n) {S T : Finset (Fin m)} (hST : S ⊆ T) :
    bundleVal v i S ≤ bundleVal v i T :=
  Finset.sum_le_sum_of_subset_of_nonneg hST (fun g _ _ => hv i g)

lemma completeAlloc_exists_owner {n m : ℕ} {Y : Fin n → Finset (Fin m)}
    (hcomp : IsCompleteAlloc Y) (g : Fin m) : ∃ i : Fin n, g ∈ Y i := by
  have hnot : g ∉ pool Y := by rw [hcomp.2]; simp
  unfold pool at hnot
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not, Finset.mem_biUnion] at hnot
  rcases hnot with ⟨i, hi⟩
  exact ⟨i, hi⟩

lemma partialAlloc_not_mem_of_mem {n m : ℕ} {Y : Fin n → Finset (Fin m)}
    (hpart : IsPartialAlloc Y) {i j : Fin n} (hij : i ≠ j) {g : Fin m} (hg : g ∈ Y i) :
    g ∉ Y j :=
  Finset.disjoint_left.mp (hpart i j hij) hg

lemma b7Val_nonneg : IsNonnegVal b7Val := by
  intro i g
  unfold b7Val
  split_ifs
  · fin_cases g <;> (unfold b7Price; norm_num)
  · exact le_rfl

lemma b7PosVal_pos (i : Fin 4) (g : Fin 7) : 0 < b7PosVal i g := by
  unfold b7PosVal
  split_ifs
  · fin_cases g <;> (unfold b7Price; norm_num)
  · norm_num

lemma b7PosVal_nonneg : IsNonnegVal b7PosVal :=
  fun i g => le_of_lt (b7PosVal_pos i g)

lemma b7Val_bundleVal_le_filter (i : Fin 4) (S : Finset (Fin 7)) :
    bundleVal b7Val i S = ∑ g ∈ S ∩ b7Wanted i, b7Price g := by
  unfold bundleVal b7Val
  rw [← Finset.sum_filter]
  have hfilt : S.filter (fun g => g ∈ b7Wanted i) = S ∩ b7Wanted i := by
    ext g; simp
  rw [hfilt]

lemma b7Val_start_vals :
    bundleVal b7Val 0 (b7Start 0) = 10 ∧
    bundleVal b7Val 1 (b7Start 1) = 12 ∧
    bundleVal b7Val 2 (b7Start 2) = 6 ∧
    bundleVal b7Val 3 (b7Start 3) = 8 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp [bundleVal, b7Val, b7Wanted, b7Start, b7Price]; try norm_num)

lemma b7PosVal_start_vals :
    bundleVal b7PosVal 0 (b7Start 0) = 1000 ∧
    bundleVal b7PosVal 1 (b7Start 1) = 1200 ∧
    bundleVal b7PosVal 2 (b7Start 2) = 600 ∧
    bundleVal b7PosVal 3 (b7Start 3) = 800 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp [bundleVal, b7PosVal, b7Wanted, b7Start, b7Price]; try norm_num)

lemma b7Start_isPartial_and_pool :
    IsPartialAlloc b7Start ∧ pool b7Start = {4} := by
  constructor
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [b7Start]
  · ext g
    fin_cases g <;> simp [pool, b7Start, Fin.exists_fin_succ]

lemma b7Start_isEFX0_and_unenvied :
    IsEFX0 b7Val b7Start ∧ IsUnenviedPool b7Val b7Start := by
  constructor
  · intro i j hij g hg
    fin_cases i <;> fin_cases j <;> fin_cases g <;>
      simp_all [b7Start, bundleVal, b7Val, b7Wanted, b7Price] <;> norm_num
  · intro i g hg
    rw [b7Start_isPartial_and_pool.2] at hg
    simp only [Finset.mem_singleton] at hg
    subst hg
    fin_cases i <;> simp [b7Start, bundleVal, b7Val, b7Wanted, b7Price] <;> norm_num

lemma b7PosVal_start_isEFX0_and_unenvied :
    IsEFX0 b7PosVal b7Start ∧ IsUnenviedPool b7PosVal b7Start := by
  constructor
  · intro i j hij g hg
    fin_cases i <;> fin_cases j <;> fin_cases g <;>
      simp_all [b7Start, bundleVal, b7PosVal, b7Wanted, b7Price] <;> norm_num
  · intro i g hg
    rw [b7Start_isPartial_and_pool.2] at hg
    simp only [Finset.mem_singleton] at hg
    subst hg
    fin_cases i <;> simp [b7Start, bundleVal, b7PosVal, b7Wanted, b7Price] <;> norm_num

/-! ## Theorem 1: `B7` Refutes Conjecture E at `m = 7` -/

/-- `B7` is a 4-agent, 7-item restricted additive instance with an EFX0 partial starting
allocation whose leftover pool `{4}` is unenvied, yet no complete EFX0 allocation leaves
every agent at least as well off. -/
theorem b7_refutes_conjecture_e :
    IsRestrictedVal b7Val b7Price b7Wanted ∧
    IsPartialAlloc b7Start ∧
    pool b7Start = {4} ∧
    IsEFX0 b7Val b7Start ∧
    IsUnenviedPool b7Val b7Start ∧
    ¬ ∃ Y : Fin 4 → Finset (Fin 7), ParetoExtends b7Val b7Start Y := by
  refine ⟨⟨fun g => by fin_cases g <;> (unfold b7Price; norm_num), fun i g => rfl⟩,
    b7Start_isPartial_and_pool.1, b7Start_isPartial_and_pool.2,
    b7Start_isEFX0_and_unenvied.1, b7Start_isEFX0_and_unenvied.2, ?_⟩
  rintro ⟨Y, hcomp, hefx, hpar⟩
  have hpart := hcomp.1
  have hv0 : 10 ≤ bundleVal b7Val 0 (Y 0) := by linarith [hpar 0, b7Val_start_vals.1]
  have hv1 : 12 ≤ bundleVal b7Val 1 (Y 1) := by linarith [hpar 1, b7Val_start_vals.2.1]
  have hv2 : 6 ≤ bundleVal b7Val 2 (Y 2) := by linarith [hpar 2, b7Val_start_vals.2.2.1]
  have hv3 : 8 ≤ bundleVal b7Val 3 (Y 3) := by linarith [hpar 3, b7Val_start_vals.2.2.2]
  -- Helper: bounding bundleVal b7Val i S by a superset T of S ∩ b7Wanted i
  have bound_le : ∀ (i : Fin 4) (S T : Finset (Fin 7)),
      (∀ g ∈ S, g ∈ b7Wanted i → g ∈ T) → bundleVal b7Val i S ≤ ∑ g ∈ T, b7Price g := by
    intro i S T hsub
    rw [b7Val_bundleVal_le_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun g hg => ?_) (fun g _ _ => ?_)
    · exact hsub g (Finset.mem_inter.mp hg).1 (Finset.mem_inter.mp hg).2
    · fin_cases g <;> (unfold b7Price; norm_num)
  -- Step 1: 5 ∈ Y 1
  have h5_in_Y1 : (5 : Fin 7) ∈ Y 1 := by
    by_contra h5
    have h2_in_Y1 : (2 : Fin 7) ∈ Y 1 := by
      by_contra h2
      have hle := bound_le 1 (Y 1) {4} (fun g hg hw => by
        simp only [b7Wanted, Finset.mem_insert, Finset.mem_singleton] at hw ⊢
        rcases hw with rfl | rfl | rfl
        · exact absurd hg h2
        · rfl
        · exact absurd hg h5)
      simp [b7Price] at hle; linarith
    have h4_in_Y1 : (4 : Fin 7) ∈ Y 1 := by
      by_contra h4
      have hle := bound_le 1 (Y 1) {2} (fun g hg hw => by
        simp only [b7Wanted, Finset.mem_insert, Finset.mem_singleton] at hw ⊢
        rcases hw with rfl | rfl | rfl
        · rfl
        · exact absurd hg h4
        · exact absurd hg h5)
      simp [b7Price] at hle; linarith
    have h4_not_Y0 : (4 : Fin 7) ∉ Y 0 := partialAlloc_not_mem_of_mem hpart (by decide) h4_in_Y1
    have h2_not_Y2 : (2 : Fin 7) ∉ Y 2 := partialAlloc_not_mem_of_mem hpart (by decide) h2_in_Y1
    have h1_in_Y0 : (1 : Fin 7) ∈ Y 0 := by
      by_contra h1
      have hle := bound_le 0 (Y 0) {3} (fun g hg hw => by
        simp only [b7Wanted, Finset.mem_insert, Finset.mem_singleton] at hw ⊢
        rcases hw with rfl | rfl | rfl
        · exact absurd hg h1
        · rfl
        · exact absurd hg h4_not_Y0)
      simp [b7Price] at hle; linarith
    have h1_not_Y2 : (1 : Fin 7) ∉ Y 2 := partialAlloc_not_mem_of_mem hpart (by decide) h1_in_Y0
    have hle2 := bound_le 2 (Y 2) {0, 6} (fun g hg hw => by
      simp only [b7Wanted, Finset.mem_insert, Finset.mem_singleton] at hw ⊢
      rcases hw with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd hg h1_not_Y2
      · exact absurd hg h2_not_Y2
      · exact Or.inr rfl)
    simp [b7Price] at hle2; linarith
  -- Step 2: 0 ∈ Y 3, 3 ∈ Y 3, val 3 (Y 3) = 8, and Y 1 = {5}
  have h5_not_Y3 : (5 : Fin 7) ∉ Y 3 := partialAlloc_not_mem_of_mem hpart (by decide) h5_in_Y1
  have h0_in_Y3 : (0 : Fin 7) ∈ Y 3 := by
    by_contra h0
    have hle := bound_le 3 (Y 3) {3} (fun g hg hw => by
      simp only [b7Wanted, Finset.mem_insert, Finset.mem_singleton] at hw ⊢
      rcases hw with rfl | rfl | rfl
      · exact absurd hg h0
      · rfl
      · exact absurd hg h5_not_Y3)
    simp [b7Price] at hle; linarith
  have h3_in_Y3 : (3 : Fin 7) ∈ Y 3 := by
    by_contra h3
    have hle := bound_le 3 (Y 3) {0} (fun g hg hw => by
      simp only [b7Wanted, Finset.mem_insert, Finset.mem_singleton] at hw ⊢
      rcases hw with rfl | rfl | rfl
      · rfl
      · exact absurd hg h3
      · exact absurd hg h5_not_Y3)
    simp [b7Price] at hle; linarith
  have hval3_le : bundleVal b7Val 3 (Y 3) ≤ 8 := by
    have hle := bound_le 3 (Y 3) {0, 3} (fun g hg hw => by
      simp only [b7Wanted, Finset.mem_insert, Finset.mem_singleton] at hw ⊢
      rcases hw with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hg h5_not_Y3)
    simp [b7Price] at hle; linarith
  have hY1_eq : Y 1 = {5} := by
    ext x
    constructor
    · intro hx
      simp only [Finset.mem_singleton]
      by_contra hne
      have h5_mem : (5 : Fin 7) ∈ Y 1 \ {x} := Finset.mem_sdiff.mpr ⟨h5_in_Y1, by simp [Ne.symm hne]⟩
      have hge : 12 ≤ bundleVal b7Val 3 (Y 1 \ {x}) := by
        have hmono := bundleVal_mono b7Val_nonneg 3 (Finset.singleton_subset_iff.mpr h5_mem)
        have hval : bundleVal b7Val 3 {5} = 12 := by simp [bundleVal, b7Val, b7Wanted, b7Price]
        linarith
      have hefx31 := hefx 3 1 (by decide) x hx
      linarith
    · intro hx; simp only [Finset.mem_singleton] at hx; subst hx; exact h5_in_Y1
  have hval1_eq : bundleVal b7Val 1 (Y 1) = 12 := by
    rw [hY1_eq]; simp [bundleVal, b7Val, b7Wanted, b7Price]
  -- Step 3: 1 ∈ Y 0
  have h3_not_Y0 : (3 : Fin 7) ∉ Y 0 := partialAlloc_not_mem_of_mem hpart (by decide) h3_in_Y3
  have h1_in_Y0 : (1 : Fin 7) ∈ Y 0 := by
    by_contra h1
    have hle := bound_le 0 (Y 0) {4} (fun g hg hw => by
      simp only [b7Wanted, Finset.mem_insert, Finset.mem_singleton] at hw ⊢
      rcases hw with rfl | rfl | rfl
      · exact absurd hg h1
      · exact absurd hg h3_not_Y0
      · rfl)
    simp [b7Price] at hle; linarith
  -- Step 4: 2 ∈ Y 2, 6 ∈ Y 2, val 2 (Y 2) = 6, and Y 0 = {1}
  have h0_not_Y2 : (0 : Fin 7) ∉ Y 2 := partialAlloc_not_mem_of_mem hpart (by decide) h0_in_Y3
  have h1_not_Y2 : (1 : Fin 7) ∉ Y 2 := partialAlloc_not_mem_of_mem hpart (by decide) h1_in_Y0
  have h2_in_Y2 : (2 : Fin 7) ∈ Y 2 := by
    by_contra h2
    have hle := bound_le 2 (Y 2) {6} (fun g hg hw => by
      simp only [b7Wanted, Finset.mem_insert, Finset.mem_singleton] at hw ⊢
      rcases hw with rfl | rfl | rfl | rfl
      · exact absurd hg h0_not_Y2
      · exact absurd hg h1_not_Y2
      · exact absurd hg h2
      · rfl)
    simp [b7Price] at hle; linarith
  have h6_in_Y2 : (6 : Fin 7) ∈ Y 2 := by
    by_contra h6
    have hle := bound_le 2 (Y 2) {2} (fun g hg hw => by
      simp only [b7Wanted, Finset.mem_insert, Finset.mem_singleton] at hw ⊢
      rcases hw with rfl | rfl | rfl | rfl
      · exact absurd hg h0_not_Y2
      · exact absurd hg h1_not_Y2
      · rfl
      · exact absurd hg h6)
    simp [b7Price] at hle; linarith
  have hval2_le : bundleVal b7Val 2 (Y 2) ≤ 6 := by
    have hle := bound_le 2 (Y 2) {2, 6} (fun g hg hw => by
      simp only [b7Wanted, Finset.mem_insert, Finset.mem_singleton] at hw ⊢
      rcases hw with rfl | rfl | rfl | rfl
      · exact absurd hg h0_not_Y2
      · exact absurd hg h1_not_Y2
      · exact Or.inl rfl
      · exact Or.inr rfl)
    simp [b7Price] at hle; linarith
  have hY0_eq : Y 0 = {1} := by
    ext x
    constructor
    · intro hx
      simp only [Finset.mem_singleton]
      by_contra hne
      have h1_mem : (1 : Fin 7) ∈ Y 0 \ {x} := Finset.mem_sdiff.mpr ⟨h1_in_Y0, by simp [Ne.symm hne]⟩
      have hge : 10 ≤ bundleVal b7Val 2 (Y 0 \ {x}) := by
        have hmono := bundleVal_mono b7Val_nonneg 2 (Finset.singleton_subset_iff.mpr h1_mem)
        have hval : bundleVal b7Val 2 {1} = 10 := by simp [bundleVal, b7Val, b7Wanted, b7Price]
        linarith
      have hefx20 := hefx 2 0 (by decide) x hx
      linarith
    · intro hx; simp only [Finset.mem_singleton] at hx; subst hx; exact h1_in_Y0
  have hval0_eq : bundleVal b7Val 0 (Y 0) = 10 := by
    rw [hY0_eq]; simp [bundleVal, b7Val, b7Wanted, b7Price]
  -- Step 5: Item 4 has no valid owner
  rcases completeAlloc_exists_owner hcomp 4 with ⟨owner, h4_mem⟩
  fin_cases owner <;> dsimp only at h4_mem
  · change (4 : Fin 7) ∈ Y 0 at h4_mem; rw [hY0_eq] at h4_mem; simp at h4_mem
  · change (4 : Fin 7) ∈ Y 1 at h4_mem; rw [hY1_eq] at h4_mem; simp at h4_mem
  · have hsub : ({2, 4} : Finset (Fin 7)) ⊆ Y 2 \ {6} := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_sdiff.mpr ⟨h2_in_Y2, by decide⟩
      · exact Finset.mem_sdiff.mpr ⟨h4_mem, by decide⟩
    have hge : 14 ≤ bundleVal b7Val 1 (Y 2 \ {6}) := by
      have hmono := bundleVal_mono b7Val_nonneg 1 hsub
      have hval : bundleVal b7Val 1 {2, 4} = 14 := by simp [bundleVal, b7Val, b7Wanted, b7Price]; norm_num
      linarith
    have hefx12 := hefx 1 2 (by decide) 6 h6_in_Y2
    linarith
  · have hsub : ({3, 4} : Finset (Fin 7)) ⊆ Y 3 \ {0} := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_sdiff.mpr ⟨h3_in_Y3, by decide⟩
      · exact Finset.mem_sdiff.mpr ⟨h4_mem, by decide⟩
    have hge : 14 ≤ bundleVal b7Val 0 (Y 3 \ {0}) := by
      have hmono := bundleVal_mono b7Val_nonneg 0 hsub
      have hval : bundleVal b7Val 0 {3, 4} = 14 := by simp [bundleVal, b7Val, b7Wanted, b7Price]; norm_num
      linarith
    have hefx03 := hefx 0 3 (by decide) 0 h0_in_Y3
    linarith

/-! ## Theorem 2: `B7` Has Complete EFX0 Allocation and EFX+ Pareto Extension -/

/-- `B7` does not refute 4-agent EFX0 existence and does not refute Pareto-monotone EFX+
completion: it admits both a complete EFX0 allocation (`{0,4,6}, {5}, {1}, {2,3}`) and a
Pareto-monotone EFX+ completion of `b7Start` (`{1,4}, {5}, {2,6}, {0,3}`). -/
theorem b7_has_complete_efx0_and_efxplus_extension :
    (∃ Y : Fin 4 → Finset (Fin 7), IsCompleteAlloc Y ∧ IsEFX0 b7Val Y) ∧
    (∃ Y : Fin 4 → Finset (Fin 7), ParetoExtendsPlus b7Val b7Start Y) := by
  constructor
  · let Y : Fin 4 → Finset (Fin 7)
      | ⟨0, _⟩ => {0, 4, 6}
      | ⟨1, _⟩ => {5}
      | ⟨2, _⟩ => {1}
      | ⟨3, _⟩ => {2, 3}
    refine ⟨Y, ⟨?_, ?_⟩, ?_⟩
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [Y]
    · ext g; fin_cases g <;> simp [pool, Y, Fin.exists_fin_succ]
    · intro i j hij g hg
      fin_cases i <;> fin_cases j <;> fin_cases g <;>
        simp_all [Y, bundleVal, b7Val, b7Wanted, b7Price] <;> norm_num
  · let Y : Fin 4 → Finset (Fin 7)
      | ⟨0, _⟩ => {1, 4}
      | ⟨1, _⟩ => {5}
      | ⟨2, _⟩ => {2, 6}
      | ⟨3, _⟩ => {0, 3}
    refine ⟨Y, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [Y]
    · ext g; fin_cases g <;> simp [pool, Y, Fin.exists_fin_succ]
    · intro i j hij g hg hpos
      fin_cases i <;> fin_cases j <;> fin_cases g <;>
        simp_all [Y, bundleVal, b7Val, b7Wanted, b7Price] <;> norm_num
    · intro i
      fin_cases i <;> simp [Y, b7Start, bundleVal, b7Val, b7Wanted, b7Price]

/-! ## Theorem 3: Strictly Positive 2-Level Scaling of `B7` Refutes Pareto Completion -/

/-- Under the strictly positive 2-level additive valuation `b7PosVal` (where EFX0 and EFX+
coincide), `b7Start` is still a partial EFX0 split with unenvied pool `{4}` that admits no
Pareto-monotone EFX0 (equivalently EFX+) completion. -/
theorem b7_strictly_positive_refutes_pareto_completion :
    (∀ i g, 0 < b7PosVal i g) ∧
    IsPartialAlloc b7Start ∧
    pool b7Start = {4} ∧
    IsEFX0 b7PosVal b7Start ∧
    IsUnenviedPool b7PosVal b7Start ∧
    ¬ ∃ Y : Fin 4 → Finset (Fin 7), ParetoExtends b7PosVal b7Start Y := by
  refine ⟨b7PosVal_pos, b7Start_isPartial_and_pool.1, b7Start_isPartial_and_pool.2,
    b7PosVal_start_isEFX0_and_unenvied.1, b7PosVal_start_isEFX0_and_unenvied.2, ?_⟩
  rintro ⟨Y, hcomp, hefx, hpar⟩
  have hpart := hcomp.1
  have hv0 : 1000 ≤ bundleVal b7PosVal 0 (Y 0) := by linarith [hpar 0, b7PosVal_start_vals.1]
  have hv1 : 1200 ≤ bundleVal b7PosVal 1 (Y 1) := by linarith [hpar 1, b7PosVal_start_vals.2.1]
  have hv2 : 600 ≤ bundleVal b7PosVal 2 (Y 2) := by linarith [hpar 2, b7PosVal_start_vals.2.2.1]
  have hv3 : 800 ≤ bundleVal b7PosVal 3 (Y 3) := by linarith [hpar 3, b7PosVal_start_vals.2.2.2]
  have bound_pos : ∀ (i : Fin 4) (S T : Finset (Fin 7)),
      (∀ g ∈ S, g ∈ b7Wanted i → g ∈ T) →
      bundleVal b7PosVal i S ≤ (∑ g ∈ T, 100 * b7Price g) + 7 := by
    intro i S T hsub
    have hsplit : bundleVal b7PosVal i S ≤
        (∑ g ∈ S ∩ b7Wanted i, 100 * b7Price g) + (S.card : ℝ) := by
      unfold bundleVal
      have hterm : ∀ g ∈ S, b7PosVal i g ≤ (if g ∈ b7Wanted i then 100 * b7Price g else 0) + 1 := by
        intro g _
        unfold b7PosVal
        split_ifs
        · linarith
        · linarith
      calc
        ∑ g ∈ S, b7PosVal i g
          ≤ ∑ g ∈ S, ((if g ∈ b7Wanted i then 100 * b7Price g else 0) + 1) :=
            Finset.sum_le_sum hterm
        _ = (∑ g ∈ S, if g ∈ b7Wanted i then 100 * b7Price g else 0) + ∑ _g ∈ S, (1 : ℝ) :=
            Finset.sum_add_distrib
        _ = (∑ g ∈ S ∩ b7Wanted i, 100 * b7Price g) + (S.card : ℝ) := by
            have hfilt : S.filter (fun g => g ∈ b7Wanted i) = S ∩ b7Wanted i := by ext g; simp
            rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : (S.card : ℝ) ≤ 7 := by
      have : S.card ≤ 7 := by simpa using Finset.card_le_univ S
      exact_mod_cast this
    have hsum_le : ∑ g ∈ S ∩ b7Wanted i, 100 * b7Price g ≤ ∑ g ∈ T, 100 * b7Price g :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun g hg => hsub g (Finset.mem_inter.mp hg).1 (Finset.mem_inter.mp hg).2)
        (fun g _ _ => by fin_cases g <;> (unfold b7Price; norm_num))
    linarith
  -- Step 1: 5 ∈ Y 1
  have h5_in_Y1 : (5 : Fin 7) ∈ Y 1 := by
    by_contra h5
    have h2_in_Y1 : (2 : Fin 7) ∈ Y 1 := by
      by_contra h2
      have hle := bound_pos 1 (Y 1) {4} (fun g hg hw => by
        simp only [b7Wanted, Finset.mem_insert, Finset.mem_singleton] at hw ⊢
        rcases hw with rfl | rfl | rfl
        · exact absurd hg h2
        · rfl
        · exact absurd hg h5)
      simp [b7Price] at hle; linarith
    have h4_in_Y1 : (4 : Fin 7) ∈ Y 1 := by
      by_contra h4
      have hle := bound_pos 1 (Y 1) {2} (fun g hg hw => by
        simp only [b7Wanted, Finset.mem_insert, Finset.mem_singleton] at hw ⊢
        rcases hw with rfl | rfl | rfl
        · rfl
        · exact absurd hg h4
        · exact absurd hg h5)
      simp [b7Price] at hle; linarith
    have h4_not_Y0 : (4 : Fin 7) ∉ Y 0 := partialAlloc_not_mem_of_mem hpart (by decide) h4_in_Y1
    have h2_not_Y2 : (2 : Fin 7) ∉ Y 2 := partialAlloc_not_mem_of_mem hpart (by decide) h2_in_Y1
    have h1_in_Y0 : (1 : Fin 7) ∈ Y 0 := by
      by_contra h1
      have hle := bound_pos 0 (Y 0) {3} (fun g hg hw => by
        simp only [b7Wanted, Finset.mem_insert, Finset.mem_singleton] at hw ⊢
        rcases hw with rfl | rfl | rfl
        · exact absurd hg h1
        · rfl
        · exact absurd hg h4_not_Y0)
      simp [b7Price] at hle; linarith
    have h1_not_Y2 : (1 : Fin 7) ∉ Y 2 := partialAlloc_not_mem_of_mem hpart (by decide) h1_in_Y0
    have hle2 := bound_pos 2 (Y 2) {0, 6} (fun g hg hw => by
      simp only [b7Wanted, Finset.mem_insert, Finset.mem_singleton] at hw ⊢
      rcases hw with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd hg h1_not_Y2
      · exact absurd hg h2_not_Y2
      · exact Or.inr rfl)
    simp [b7Price] at hle2; linarith
  -- Step 2: 0 ∈ Y 3, 3 ∈ Y 3, val 3 (Y 3) ≤ 807, Y 1 = {5}
  have h5_not_Y3 : (5 : Fin 7) ∉ Y 3 := partialAlloc_not_mem_of_mem hpart (by decide) h5_in_Y1
  have h0_in_Y3 : (0 : Fin 7) ∈ Y 3 := by
    by_contra h0
    have hle := bound_pos 3 (Y 3) {3} (fun g hg hw => by
      simp only [b7Wanted, Finset.mem_insert, Finset.mem_singleton] at hw ⊢
      rcases hw with rfl | rfl | rfl
      · exact absurd hg h0
      · rfl
      · exact absurd hg h5_not_Y3)
    simp [b7Price] at hle; linarith
  have h3_in_Y3 : (3 : Fin 7) ∈ Y 3 := by
    by_contra h3
    have hle := bound_pos 3 (Y 3) {0} (fun g hg hw => by
      simp only [b7Wanted, Finset.mem_insert, Finset.mem_singleton] at hw ⊢
      rcases hw with rfl | rfl | rfl
      · rfl
      · exact absurd hg h3
      · exact absurd hg h5_not_Y3)
    simp [b7Price] at hle; linarith
  have hval3_le : bundleVal b7PosVal 3 (Y 3) ≤ 807 := by
    have hle := bound_pos 3 (Y 3) {0, 3} (fun g hg hw => by
      simp only [b7Wanted, Finset.mem_insert, Finset.mem_singleton] at hw ⊢
      rcases hw with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hg h5_not_Y3)
    simp [b7Price] at hle; linarith
  have hY1_eq : Y 1 = {5} := by
    ext x
    constructor
    · intro hx
      simp only [Finset.mem_singleton]
      by_contra hne
      have h5_mem : (5 : Fin 7) ∈ Y 1 \ {x} := Finset.mem_sdiff.mpr ⟨h5_in_Y1, by simp [Ne.symm hne]⟩
      have hge : 1200 ≤ bundleVal b7PosVal 3 (Y 1 \ {x}) := by
        have hmono := bundleVal_mono b7PosVal_nonneg 3 (Finset.singleton_subset_iff.mpr h5_mem)
        have hval : bundleVal b7PosVal 3 {5} = 1200 := by simp [bundleVal, b7PosVal, b7Wanted, b7Price]; norm_num
        linarith
      have hefx31 := hefx 3 1 (by decide) x hx
      linarith
    · intro hx; simp only [Finset.mem_singleton] at hx; subst hx; exact h5_in_Y1
  have hval1_eq : bundleVal b7PosVal 1 (Y 1) = 1200 := by
    rw [hY1_eq]; simp [bundleVal, b7PosVal, b7Wanted, b7Price]; norm_num
  -- Step 3: 1 ∈ Y 0
  have h3_not_Y0 : (3 : Fin 7) ∉ Y 0 := partialAlloc_not_mem_of_mem hpart (by decide) h3_in_Y3
  have h1_in_Y0 : (1 : Fin 7) ∈ Y 0 := by
    by_contra h1
    have hle := bound_pos 0 (Y 0) {4} (fun g hg hw => by
      simp only [b7Wanted, Finset.mem_insert, Finset.mem_singleton] at hw ⊢
      rcases hw with rfl | rfl | rfl
      · exact absurd hg h1
      · exact absurd hg h3_not_Y0
      · rfl)
    simp [b7Price] at hle; linarith
  -- Step 4: 2 ∈ Y 2, 6 ∈ Y 2, val 2 (Y 2) ≤ 607, Y 0 = {1}
  have h0_not_Y2 : (0 : Fin 7) ∉ Y 2 := partialAlloc_not_mem_of_mem hpart (by decide) h0_in_Y3
  have h1_not_Y2 : (1 : Fin 7) ∉ Y 2 := partialAlloc_not_mem_of_mem hpart (by decide) h1_in_Y0
  have h2_in_Y2 : (2 : Fin 7) ∈ Y 2 := by
    by_contra h2
    have hle := bound_pos 2 (Y 2) {6} (fun g hg hw => by
      simp only [b7Wanted, Finset.mem_insert, Finset.mem_singleton] at hw ⊢
      rcases hw with rfl | rfl | rfl | rfl
      · exact absurd hg h0_not_Y2
      · exact absurd hg h1_not_Y2
      · exact absurd hg h2
      · rfl)
    simp [b7Price] at hle; linarith
  have h6_in_Y2 : (6 : Fin 7) ∈ Y 2 := by
    by_contra h6
    have hle := bound_pos 2 (Y 2) {2} (fun g hg hw => by
      simp only [b7Wanted, Finset.mem_insert, Finset.mem_singleton] at hw ⊢
      rcases hw with rfl | rfl | rfl | rfl
      · exact absurd hg h0_not_Y2
      · exact absurd hg h1_not_Y2
      · rfl
      · exact absurd hg h6)
    simp [b7Price] at hle; linarith
  have hval2_le : bundleVal b7PosVal 2 (Y 2) ≤ 607 := by
    have hle := bound_pos 2 (Y 2) {2, 6} (fun g hg hw => by
      simp only [b7Wanted, Finset.mem_insert, Finset.mem_singleton] at hw ⊢
      rcases hw with rfl | rfl | rfl | rfl
      · exact absurd hg h0_not_Y2
      · exact absurd hg h1_not_Y2
      · exact Or.inl rfl
      · exact Or.inr rfl)
    simp [b7Price] at hle; linarith
  have hY0_eq : Y 0 = {1} := by
    ext x
    constructor
    · intro hx
      simp only [Finset.mem_singleton]
      by_contra hne
      have h1_mem : (1 : Fin 7) ∈ Y 0 \ {x} := Finset.mem_sdiff.mpr ⟨h1_in_Y0, by simp [Ne.symm hne]⟩
      have hge : 1000 ≤ bundleVal b7PosVal 2 (Y 0 \ {x}) := by
        have hmono := bundleVal_mono b7PosVal_nonneg 2 (Finset.singleton_subset_iff.mpr h1_mem)
        have hval : bundleVal b7PosVal 2 {1} = 1000 := by simp [bundleVal, b7PosVal, b7Wanted, b7Price]; norm_num
        linarith
      have hefx20 := hefx 2 0 (by decide) x hx
      linarith
    · intro hx; simp only [Finset.mem_singleton] at hx; subst hx; exact h1_in_Y0
  have hval0_eq : bundleVal b7PosVal 0 (Y 0) = 1000 := by
    rw [hY0_eq]; simp [bundleVal, b7PosVal, b7Wanted, b7Price]; norm_num
  -- Step 5: Item 4 has no valid owner
  rcases completeAlloc_exists_owner hcomp 4 with ⟨owner, h4_mem⟩
  fin_cases owner <;> dsimp only at h4_mem
  · change (4 : Fin 7) ∈ Y 0 at h4_mem; rw [hY0_eq] at h4_mem; simp at h4_mem
  · change (4 : Fin 7) ∈ Y 1 at h4_mem; rw [hY1_eq] at h4_mem; simp at h4_mem
  · have hsub : ({2, 4} : Finset (Fin 7)) ⊆ Y 2 \ {6} := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_sdiff.mpr ⟨h2_in_Y2, by decide⟩
      · exact Finset.mem_sdiff.mpr ⟨h4_mem, by decide⟩
    have hge : 1400 ≤ bundleVal b7PosVal 1 (Y 2 \ {6}) := by
      have hmono := bundleVal_mono b7PosVal_nonneg 1 hsub
      have hval : bundleVal b7PosVal 1 {2, 4} = 1400 := by simp [bundleVal, b7PosVal, b7Wanted, b7Price]; norm_num
      linarith
    have hefx12 := hefx 1 2 (by decide) 6 h6_in_Y2
    linarith
  · have hsub : ({3, 4} : Finset (Fin 7)) ⊆ Y 3 \ {0} := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_sdiff.mpr ⟨h3_in_Y3, by decide⟩
      · exact Finset.mem_sdiff.mpr ⟨h4_mem, by decide⟩
    have hge : 1400 ≤ bundleVal b7PosVal 0 (Y 3 \ {0}) := by
      have hmono := bundleVal_mono b7PosVal_nonneg 0 hsub
      have hval : bundleVal b7PosVal 0 {3, 4} = 1400 := by simp [bundleVal, b7PosVal, b7Wanted, b7Price]; norm_num
      linarith
    have hefx03 := hefx 0 3 (by decide) 0 h0_in_Y3
    linarith

/-! ## Theorem 4: Conjecture E Fails for Every `m = 7 + k ≥ 7` -/

lemma mem_b7PaddedWanted_emb (k : ℕ) (i : Fin 4) (g : Fin 7) :
    (⟨g.1, by omega⟩ : Fin (7 + k)) ∈ b7PaddedWanted k i ↔ g ∈ b7Wanted i := by
  unfold b7PaddedWanted
  simp only [Finset.mem_map]
  constructor
  · rintro ⟨a, ha, hEq⟩
    have hval : a.1 = g.1 := congrArg (Fin.val : Fin (7 + k) → ℕ) hEq
    have : a = g := Fin.ext hval
    rwa [← this]
  · intro hgw
    exact ⟨g, hgw, rfl⟩

lemma b7PaddedVal_emb (k : ℕ) (i : Fin 4) (g : Fin 7) :
    b7PaddedVal k i ⟨g.1, by omega⟩ = b7Val i g := by
  unfold b7PaddedVal b7PaddedPrice b7Val
  simp only [mem_b7PaddedWanted_emb, g.2, ↓reduceDIte]

lemma b7PaddedVal_ge7 (k : ℕ) (i : Fin 4) (g : Fin (7 + k)) (hg : 7 ≤ g.1) :
    b7PaddedVal k i g = 0 := by
  unfold b7PaddedVal
  have hnot : g ∉ b7PaddedWanted k i := by
    unfold b7PaddedWanted
    simp only [Finset.mem_map]
    rintro ⟨x, _, hx⟩
    have : x.1 = g.1 := congrArg Fin.val hx
    omega
  simp [hnot]

lemma b7Padded_bundleVal_restrict (k : ℕ) (i : Fin 4) (S : Finset (Fin (7 + k))) :
    bundleVal (b7PaddedVal k) i S =
      bundleVal b7Val i (Finset.univ.filter fun g : Fin 7 => (⟨g.1, by omega⟩ : Fin (7 + k)) ∈ S) := by
  unfold bundleVal
  let emb : Fin 7 ↪ Fin (7 + k) :=
    ⟨fun g => ⟨g.1, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  let S_low := S.filter (fun g : Fin (7 + k) => g.1 < 7)
  have hsum_low : ∑ g ∈ S, b7PaddedVal k i g = ∑ g ∈ S_low, b7PaddedVal k i g := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ S)
    intro g hg hnot
    simp only [Finset.mem_filter, not_and, not_lt] at hnot
    exact b7PaddedVal_ge7 k i g (hnot hg)
  rw [hsum_low]
  have hmap : S_low = (Finset.univ.filter fun g : Fin 7 => emb g ∈ S).map emb := by
    ext x
    simp only [S_low, Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and, emb]
    constructor
    · rintro ⟨hxS, hx7⟩
      exact ⟨⟨x.1, hx7⟩, hxS, rfl⟩
    · rintro ⟨g, hgS, rfl⟩
      exact ⟨hgS, g.2⟩
  rw [hmap, Finset.sum_map]
  refine Finset.sum_congr rfl (fun g _ => ?_)
  exact b7PaddedVal_emb k i g

/-- Padding `B7` with `k` unwanted items refutes Conjecture E for every `m = 7 + k ≥ 7`
with 4 restricted additive agents and an unenvied leftover pool of size 1. -/
theorem conjecture_e_fails_all_m_ge_7 (k : ℕ) :
    IsRestrictedVal (b7PaddedVal k) (b7PaddedPrice k) (b7PaddedWanted k) ∧
    IsPartialAlloc (b7PaddedStart k) ∧
    pool (b7PaddedStart k) = {⟨4, Nat.lt_add_right k (of_decide_eq_true rfl : 4 < 7)⟩} ∧
    IsEFX0 (b7PaddedVal k) (b7PaddedStart k) ∧
    IsUnenviedPool (b7PaddedVal k) (b7PaddedStart k) ∧
    ¬ ∃ Y : Fin 4 → Finset (Fin (7 + k)), ParetoExtends (b7PaddedVal k) (b7PaddedStart k) Y := by
  have hrest : IsRestrictedVal (b7PaddedVal k) (b7PaddedPrice k) (b7PaddedWanted k) := by
    refine ⟨fun g => ?_, fun i g => rfl⟩
    unfold b7PaddedPrice
    split_ifs with h
    · have hpos7 : ∀ y : Fin 7, 0 < b7Price y := fun y => by
        fin_cases y <;> (unfold b7Price; norm_num)
      exact hpos7 ⟨g.1, h⟩
    · norm_num
  have hpart : IsPartialAlloc (b7PaddedStart k) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    fin_cases i <;> fin_cases j <;> simp_all [b7PaddedStart] <;>
      rcases hxi with rfl | rfl | hxi <;>
      (try rcases hxj with rfl | rfl | hxj) <;>
      simp_all
  have hpool : pool (b7PaddedStart k) = {⟨4, by omega⟩} := by
    ext x
    simp only [pool, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_singleton]
    constructor
    · intro hnot
      have hlt7 : x.1 < 7 := by
        by_contra hge
        push Not at hge
        exact hnot ⟨2, by simp [b7PaddedStart, hge]⟩
      have hx0 : x ≠ ⟨0, by omega⟩ := fun heq => hnot ⟨3, by simp [b7PaddedStart, heq]⟩
      have hx1 : x ≠ ⟨1, by omega⟩ := fun heq => hnot ⟨0, by simp [b7PaddedStart, heq]⟩
      have hx2 : x ≠ ⟨2, by omega⟩ := fun heq => hnot ⟨2, by simp [b7PaddedStart, heq]⟩
      have hx3 : x ≠ ⟨3, by omega⟩ := fun heq => hnot ⟨3, by simp [b7PaddedStart, heq]⟩
      have hx5 : x ≠ ⟨5, by omega⟩ := fun heq => hnot ⟨1, by simp [b7PaddedStart, heq]⟩
      have hx6 : x ≠ ⟨6, by omega⟩ := fun heq => hnot ⟨2, by simp [b7PaddedStart, heq]⟩
      apply Fin.ext
      dsimp only
      have h0 : x.1 ≠ 0 := fun h => hx0 (Fin.ext h)
      have h1 : x.1 ≠ 1 := fun h => hx1 (Fin.ext h)
      have h2 : x.1 ≠ 2 := fun h => hx2 (Fin.ext h)
      have h3 : x.1 ≠ 3 := fun h => hx3 (Fin.ext h)
      have h5 : x.1 ≠ 5 := fun h => hx5 (Fin.ext h)
      have h6 : x.1 ≠ 6 := fun h => hx6 (Fin.ext h)
      omega
    · rintro rfl ⟨i, hi⟩
      fin_cases i <;> simp [b7PaddedStart, Fin.ext_iff] at hi
  have hrestrict_start : ∀ i : Fin 4,
      (Finset.univ.filter fun g : Fin 7 => (⟨g.1, by omega⟩ : Fin (7 + k)) ∈ b7PaddedStart k i) =
        b7Start i := by
    intro i
    ext g
    fin_cases i <;> fin_cases g <;> simp [b7PaddedStart, b7Start]
  have hstart_val : ∀ i : Fin 4,
      bundleVal (b7PaddedVal k) i (b7PaddedStart k i) = bundleVal b7Val i (b7Start i) := by
    intro i
    rw [b7Padded_bundleVal_restrict, hrestrict_start i]
  have hefx_start : IsEFX0 (b7PaddedVal k) (b7PaddedStart k) := by
    intro i j hij g hg
    rw [hstart_val i, b7Padded_bundleVal_restrict]
    by_cases hg7 : g.1 < 7
    · set g7 : Fin 7 := ⟨g.1, hg7⟩
      have hg7_mem : g7 ∈ b7Start j := by
        rw [← hrestrict_start j]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hg
      have hfilt : (Finset.univ.filter fun x : Fin 7 =>
          (⟨x.1, by omega⟩ : Fin (7 + k)) ∈ b7PaddedStart k j \ {g}) = b7Start j \ {g7} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
          Finset.mem_singleton]
        rw [← hrestrict_start j]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, g7]
      rw [hfilt]
      exact b7Start_isEFX0_and_unenvied.1 i j hij g7 hg7_mem
    · -- g is a padding item (g.1 ≥ 7), so j = 2 and removing g leaves b7Start 2 = {2, 6}
      have hj2 : j = 2 := by
        fin_cases j <;> simp only [b7PaddedStart, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff] at hg
        · omega
        · omega
        · rfl
        · rcases hg with h | h <;> omega
      subst hj2
      have hfilt : (Finset.univ.filter fun x : Fin 7 =>
          (⟨x.1, by omega⟩ : Fin (7 + k)) ∈ b7PaddedStart k 2 \ {g}) = b7Start 2 := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
          Finset.mem_singleton]
        rw [← hrestrict_start 2]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun h => h.1, fun h => ⟨h, fun heq => hg7 (by rw [← congrArg Fin.val heq]; exact x.2)⟩⟩
      rw [hfilt]
      fin_cases i
      · simp [bundleVal, b7Val, b7Wanted, b7Start, b7Price]
      · simp [bundleVal, b7Val, b7Wanted, b7Start, b7Price]; norm_num
      · exact absurd rfl hij
      · simp [bundleVal, b7Val, b7Wanted, b7Start, b7Price]; norm_num
  have hunenv : IsUnenviedPool (b7PaddedVal k) (b7PaddedStart k) := by
    intro i g hg
    rw [hpool, Finset.mem_singleton] at hg
    subst hg
    have h4 : b7PaddedVal k i ⟨4, by omega⟩ = b7Val i 4 := b7PaddedVal_emb k i 4
    rw [h4, hstart_val i]
    exact b7Start_isEFX0_and_unenvied.2 i 4 (by rw [b7Start_isPartial_and_pool.2]; simp)
  refine ⟨hrest, hpart, hpool, hefx_start, hunenv, ?_⟩
  rintro ⟨Y, hcompY, hefxY, hparY⟩
  -- Restrict Y to the 7 items of B7
  let Y' : Fin 4 → Finset (Fin 7) :=
    fun i => Finset.univ.filter fun g : Fin 7 => (⟨g.1, by omega⟩ : Fin (7 + k)) ∈ Y i
  have hY'_part : IsPartialAlloc Y' := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro g hgi hgj
    simp only [Y', Finset.mem_filter, Finset.mem_univ, true_and] at hgi hgj
    exact Finset.disjoint_left.mp (hcompY.1 i j hij) hgi hgj
  have hY'_pool : pool Y' = ∅ := by
    ext g
    simp only [pool, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.notMem_empty, iff_false, not_not]
    rcases completeAlloc_exists_owner hcompY ⟨g.1, by omega⟩ with ⟨i, hi⟩
    exact ⟨i, by simp [Y', hi]⟩
  have hY'_val : ∀ i : Fin 4, bundleVal b7Val i (Y' i) = bundleVal (b7PaddedVal k) i (Y i) := by
    intro i
    exact (b7Padded_bundleVal_restrict k i (Y i)).symm
  have hY'_efx : IsEFX0 b7Val Y' := by
    intro i j hij g hg
    simp only [Y', Finset.mem_filter, Finset.mem_univ, true_and] at hg
    have hfilt : (Finset.univ.filter fun x : Fin 7 =>
        (⟨x.1, by omega⟩ : Fin (7 + k)) ∈ Y j \ {⟨g.1, by omega⟩}) = Y' j \ {g} := by
      ext x
      simp [Y', Fin.ext_iff]
    rw [← hfilt, ← b7Padded_bundleVal_restrict k i (Y j \ {⟨g.1, by omega⟩}), hY'_val i]
    exact hefxY i j hij ⟨g.1, by omega⟩ hg
  have hY'_par : ∀ i : Fin 4, bundleVal b7Val i (b7Start i) ≤ bundleVal b7Val i (Y' i) := by
    intro i
    rw [hY'_val i, ← hstart_val i]
    exact hparY i
  exact b7_refutes_conjecture_e.2.2.2.2.2 ⟨Y', ⟨hY'_part, hY'_pool⟩, hY'_efx, hY'_par⟩

end EFXFourAgents
