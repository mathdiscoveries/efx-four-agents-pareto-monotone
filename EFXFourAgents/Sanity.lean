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

import Mathlib.Tactic

/-!
# Sanity Checks and Hypothesis-Satisfiability Witnesses (`Sanity.lean`)

Generated and checked by AI systems.

Provides:
1. Positive and negative calibration tests for every definition in `EFXFourAgents.Defs`,
2. Canonical `*_nonvacuous` hypothesis-satisfiability witnesses for all 7 binder-bearing
   compared theorems in `Challenge.lean`.
-/

@[expose] public section

namespace EFXFourAgents

/-! ## Positive and Negative Definition Calibrations (21 × 2 = 42) -/

theorem sanity_IsNonnegVal_pos : IsNonnegVal b7Val := b7Val_nonneg

theorem sanity_IsNonnegVal_neg : ¬ IsNonnegVal (fun (_ : Fin 1) (_ : Fin 1) => (-1 : ℝ)) := by
  intro h; have := h 0 0; norm_num at this

theorem sanity_IsRestrictedVal_pos : IsRestrictedVal b7Val b7Price b7Wanted :=
  b7_refutes_conjecture_e.1

theorem sanity_IsRestrictedVal_neg :
    ¬ IsRestrictedVal b7PosVal b7Price b7Wanted := by
  rintro ⟨_, h⟩
  have := h 0 0
  simp [b7PosVal, b7Wanted] at this

theorem sanity_bundleVal_pos : bundleVal b7Val 0 (b7Start 0) = 10 := b7Val_start_vals.1

theorem sanity_bundleVal_neg : bundleVal b7Val 0 (b7Start 0) ≠ 0 := by
  rw [b7Val_start_vals.1]; norm_num

theorem sanity_IsPartialAlloc_pos : IsPartialAlloc b7Start := b7Start_isPartial_and_pool.1

theorem sanity_IsPartialAlloc_neg :
    ¬ IsPartialAlloc (fun (_ : Fin 2) => ({0} : Finset (Fin 1))) := by
  intro h
  have hd := h 0 1 (by decide)
  exact Finset.disjoint_left.mp hd (Finset.mem_singleton_self 0) (Finset.mem_singleton_self 0)

theorem sanity_pool_pos : pool b7Start = {4} := b7Start_isPartial_and_pool.2

theorem sanity_pool_neg : pool b7Start ≠ ∅ := by
  rw [b7Start_isPartial_and_pool.2]; simp

theorem sanity_IsCompleteAlloc_pos :
    IsCompleteAlloc (fun (i : Fin 2) => ({i} : Finset (Fin 2))) := by
  refine ⟨fun i j => ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> decide
  · ext g; fin_cases g <;> simp [pool, Fin.exists_fin_succ]

theorem sanity_IsCompleteAlloc_neg : ¬ IsCompleteAlloc b7Start := by
  intro h; exact sanity_pool_neg h.2

theorem sanity_IsEFX0_pos : IsEFX0 b7Val b7Start := b7Start_isEFX0_and_unenvied.1

theorem sanity_IsEFX0_neg :
    ¬ IsEFX0 b7Val (fun i : Fin 4 =>
      match i with
      | ⟨0, _⟩ => {1, 4}
      | ⟨1, _⟩ => {5}
      | ⟨2, _⟩ => {2, 6}
      | ⟨3, _⟩ => {0, 3}) := by
  intro h
  have h20 := h 2 0 (by decide) 4 (by simp)
  simp [bundleVal, b7Val, b7Wanted, b7Price] at h20
  norm_num at h20

theorem sanity_IsEFXPlus_pos :
    IsEFXPlus b7Val (fun i : Fin 4 =>
      match i with
      | ⟨0, _⟩ => {1, 4}
      | ⟨1, _⟩ => {5}
      | ⟨2, _⟩ => {2, 6}
      | ⟨3, _⟩ => {0, 3}) := by
  intro i j hij g hg hpos
  fin_cases j
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl <;> fin_cases i <;>
      (try exact absurd rfl hij) <;>
      (simp [bundleVal, b7Val, b7Wanted, b7Price] at hpos ⊢; try norm_num at hpos ⊢)
  · simp only [Finset.mem_singleton] at hg; subst hg
    fin_cases i <;> (try exact absurd rfl hij) <;>
      (simp [bundleVal, b7Val, b7Wanted, b7Price] at hpos ⊢; try norm_num at hpos ⊢)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl <;> fin_cases i <;>
      (try exact absurd rfl hij) <;>
      (simp [bundleVal, b7Val, b7Wanted, b7Price] at hpos ⊢; try norm_num at hpos ⊢)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl <;> fin_cases i <;>
      (try exact absurd rfl hij) <;>
      (simp [bundleVal, b7Val, b7Wanted, b7Price] at hpos ⊢; try norm_num at hpos ⊢)

theorem sanity_IsEFXPlus_neg :
    ¬ IsEFXPlus (fun (_ : Fin 2) (_ : Fin 2) => (1 : ℝ))
      (fun i : Fin 2 => if i = 0 then ({0, 1} : Finset (Fin 2)) else ∅) := by
  intro h
  have h10 := h 1 0 (by decide) 0 (by simp) (by norm_num)
  simp [bundleVal] at h10 <;> exact absurd h10 (by decide)

theorem sanity_IsUnenviedPool_pos : IsUnenviedPool b7Val b7Start := b7Start_isEFX0_and_unenvied.2

theorem sanity_IsUnenviedPool_neg :
    ¬ IsUnenviedPool (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ))
      (fun _ : Fin 1 => (∅ : Finset (Fin 1))) := by
  intro h
  have := h 0 0 (by simp [pool])
  simp [bundleVal] at this <;> norm_num at this

theorem sanity_ParetoExtends_pos :
    ParetoExtends (fun (_ : Fin 2) (_ : Fin 2) => (1 : ℝ))
      (fun i : Fin 2 => if i = 0 then ({0} : Finset (Fin 2)) else ∅)
      (fun i : Fin 2 => ({i} : Finset (Fin 2))) := by
  refine ⟨sanity_IsCompleteAlloc_pos, ?_, ?_⟩
  · intro i j hij g hg; fin_cases i <;> fin_cases j <;> fin_cases g <;> simp_all [bundleVal]
  · intro i; fin_cases i <;> simp [bundleVal]

theorem sanity_ParetoExtends_neg :
    ¬ ParetoExtends b7Val b7Start (fun i : Fin 4 =>
      match i with
      | ⟨0, _⟩ => {0, 4, 6}
      | ⟨1, _⟩ => {5}
      | ⟨2, _⟩ => {1}
      | ⟨3, _⟩ => {2, 3}) :=
  fun h => b7_refutes_conjecture_e.2.2.2.2.2 ⟨_, h⟩

theorem sanity_ParetoExtendsPlus_pos :
    ParetoExtendsPlus b7Val b7Start (fun i : Fin 4 =>
      match i with
      | ⟨0, _⟩ => {1, 4}
      | ⟨1, _⟩ => {5}
      | ⟨2, _⟩ => {2, 6}
      | ⟨3, _⟩ => {0, 3}) := by
  refine ⟨⟨?_, ?_⟩, sanity_IsEFXPlus_pos, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> decide
  · ext g; fin_cases g <;> simp [pool, Fin.exists_fin_succ]
  · intro i; fin_cases i <;> (simp [b7Start, bundleVal, b7Val, b7Wanted, b7Price]; try norm_num)

theorem sanity_ParetoExtendsPlus_neg :
    ¬ ParetoExtendsPlus b7Val b7Start b7Start := by
  intro h; exact sanity_IsCompleteAlloc_neg h.1

theorem sanity_favSet_pos : (1 : Fin 7) ∈ favSet b7Val 0 := by
  simp only [favSet, Finset.mem_filter, Finset.mem_univ, true_and]
  intro h; fin_cases h <;> (simp [b7Val, b7Wanted, b7Price]; try norm_num)

theorem sanity_favSet_neg : (0 : Fin 7) ∉ favSet b7Val 0 := by
  simp only [favSet, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_le]
  refine ⟨1, ?_⟩
  simp [b7Val, b7Wanted, b7Price]

theorem sanity_b7Price_pos : b7Price 5 = 12 := by simp [b7Price]

theorem sanity_b7Price_neg : b7Price 5 ≠ 10 := by simp [b7Price]

theorem sanity_b7Wanted_pos : (5 : Fin 7) ∈ b7Wanted 1 := by simp [b7Wanted]

theorem sanity_b7Wanted_neg : (5 : Fin 7) ∉ b7Wanted 0 := by simp [b7Wanted]

theorem sanity_b7Val_pos : b7Val 1 5 = 12 := by simp [b7Val, b7Wanted, b7Price]

theorem sanity_b7Val_neg : b7Val 0 5 ≠ 12 := by simp [b7Val, b7Wanted]

theorem sanity_b7PosVal_pos : b7PosVal 0 5 = 1 := by simp [b7PosVal, b7Wanted]

theorem sanity_b7PosVal_neg : b7PosVal 0 5 ≠ 0 := by simp [b7PosVal, b7Wanted]

theorem sanity_b7Start_pos : b7Start 0 = {1} := rfl

theorem sanity_b7Start_neg : (4 : Fin 7) ∉ b7Start 0 := by simp [b7Start]

theorem sanity_b7PaddedPrice_pos : b7PaddedPrice 1 ⟨7, by omega⟩ = 1 := by
  simp [b7PaddedPrice]

theorem sanity_b7PaddedPrice_neg : b7PaddedPrice 1 ⟨5, by omega⟩ ≠ 1 := by
  simp [b7PaddedPrice, b7Price]

theorem sanity_b7PaddedWanted_pos : (⟨5, by omega⟩ : Fin 8) ∈ b7PaddedWanted 1 1 :=
  (mem_b7PaddedWanted_emb 1 1 5).mpr sanity_b7Wanted_pos

theorem sanity_b7PaddedWanted_neg : (⟨7, by omega⟩ : Fin 8) ∉ b7PaddedWanted 1 1 := by
  unfold b7PaddedWanted
  simp only [Finset.mem_map]
  rintro ⟨x, _, hx⟩
  have : x.1 = 7 := congrArg (Fin.val : Fin 8 → ℕ) hx
  omega

theorem sanity_b7PaddedVal_pos : b7PaddedVal 1 1 ⟨5, by omega⟩ = 12 :=
  (b7PaddedVal_emb 1 1 5).trans sanity_b7Val_pos

theorem sanity_b7PaddedVal_neg : b7PaddedVal 1 1 ⟨7, by omega⟩ ≠ 1 := by
  rw [b7PaddedVal_ge7 1 1 ⟨7, by omega⟩ (by simp)]; norm_num

theorem sanity_b7PaddedStart_pos : (⟨7, by omega⟩ : Fin 8) ∈ b7PaddedStart 1 2 := by
  simp [b7PaddedStart]

theorem sanity_b7PaddedStart_neg : (⟨4, by omega⟩ : Fin 8) ∉ b7PaddedStart 1 2 := by
  simp [b7PaddedStart, Fin.ext_iff]

/-! ## Canonical Hypothesis-Satisfiability Witnesses for Binder-Bearing Compared Theorems (7) -/

/-- `conjecture_e_fails_all_m_ge_7` has no hypotheses on `k`; this instance at `k = 0`
shows its padded restricted valuation and Pareto non-extension are genuine at `m = 7`. -/
theorem conjecture_e_fails_all_m_ge_7_nonvacuous :
    IsRestrictedVal (b7PaddedVal 0) (b7PaddedPrice 0) (b7PaddedWanted 0) ∧
    ¬ ∃ Y : Fin 4 → Finset (Fin (7 + 0)),
      ParetoExtends (b7PaddedVal 0) (b7PaddedStart 0) Y :=
  ⟨(conjecture_e_fails_all_m_ge_7 0).1, (conjecture_e_fails_all_m_ge_7 0).2.2.2.2.2⟩

theorem envied_pool_reduction_nonvacuous :
    ∃ (n m : ℕ) (v : Fin n → Fin m → ℝ) (_ : IsNonnegVal v)
      (X : Fin n → Finset (Fin m)) (_ : IsPartialAlloc X) (_ : IsEFX0 v X), True :=
  ⟨4, 7, b7Val, b7Val_nonneg, b7Start, b7Start_isPartial_and_pool.1, b7Start_isEFX0_and_unenvied.1, trivial⟩

theorem conjecture_e_holds_m_le_n_add_2_nonvacuous :
    ∃ (n m : ℕ) (_ : 2 ≤ n) (_ : m ≤ n + 2) (v : Fin n → Fin m → ℝ) (_ : IsNonnegVal v)
      (X : Fin n → Finset (Fin m)) (_ : IsPartialAlloc X) (_ : IsEFX0 v X), True :=
  ⟨2, 2, le_rfl, by omega, fun _ _ => 1, fun _ _ => by norm_num,
    fun i => if i = 0 then {0} else ∅,
    fun i j => by fin_cases i <;> fin_cases j <;> decide,
    fun i j hij g hg => by fin_cases i <;> fin_cases j <;> fin_cases g <;> simp_all [bundleVal],
    trivial⟩

theorem distinct_favourites_efx0_reduction_nonvacuous :
    ∃ (n m : ℕ) (v : Fin n → Fin m → ℝ) (_ : IsNonnegVal v)
      (f : Fin n → Fin m) (_ : Function.Injective f) (_ : ∀ i, f i ∈ favSet v i)
      (B : Fin n → Finset (Fin m)) (_ : IsPartialAlloc B) (_ : IsEFX0 v B)
      (_ : pool B = Finset.univ.image f), True := by
  refine ⟨2, 2, fun i g => if i = g then 1 else 0,
    fun i g => by dsimp only; split_ifs <;> norm_num,
    id, Function.injective_id, ?_,
    fun _ => ∅, fun _ _ _ => Finset.disjoint_empty_left _,
    fun _ _ _ _ hg => absurd hg (Finset.notMem_empty _), ?_, trivial⟩
  · intro i
    simp only [favSet, Finset.mem_filter, Finset.mem_univ, true_and, id_eq]
    intro h; split_ifs <;> norm_num
  · ext g; simp [pool]

theorem hall_favourites_implies_efx0_from_smaller_nonvacuous :
    ∃ (n m : ℕ) (_ : 1 ≤ n) (v : Fin n → Fin m → ℝ) (_ : IsNonnegVal v)
      (_ : ∀ S : Finset (Fin n), S.card ≤ (S.biUnion (favSet v)).card)
      (_ : ∀ m' < m, ∀ v' : Fin n → Fin m' → ℝ, IsNonnegVal v' →
        ∃ X' : Fin n → Finset (Fin m'), IsCompleteAlloc X' ∧ IsEFX0 v' X'), True := by
  refine ⟨2, 2, by omega, fun i g => if i = g then 1 else 0,
    fun i g => by dsimp only; split_ifs <;> norm_num, ?_, ?_, trivial⟩
  · intro S
    have hsub : S ⊆ S.biUnion (favSet fun i g : Fin 2 => if i = g then (1 : ℝ) else 0) := by
      intro i hi
      refine Finset.mem_biUnion.mpr ⟨i, hi, ?_⟩
      simp only [favSet, Finset.mem_filter, Finset.mem_univ, true_and]
      intro h; split_ifs <;> norm_num
    exact Finset.card_le_card hsub
  · intro m' hm' v' hv'
    rcases conjecture_e_holds_m_le_n_add_2 (n := 2) (m := m') le_rfl (by omega) v' hv'
      (fun _ => ∅) (fun _ _ _ => Finset.disjoint_empty_left _)
      (fun _ _ _ _ hg => absurd hg (Finset.notMem_empty _)) with ⟨Y, hcomp, hefx, _⟩
    exact ⟨Y, hcomp, hefx⟩

theorem single_wanter_unenvied_extension_nonvacuous :
    ∃ (n m : ℕ) (v : Fin n → Fin m → ℝ) (p : Fin m → ℝ) (W : Fin n → Finset (Fin m))
      (_ : IsRestrictedVal v p W)
      (X : Fin n → Finset (Fin m)) (_ : IsPartialAlloc X) (_ : IsEFX0 v X)
      (g : Fin m) (_ : pool X = {g})
      (i : Fin n) (_ : ∀ j : Fin n, j ≠ i → g ∉ W j)
      (_ : ∀ j : Fin n, j ≠ i → bundleVal v j (X i) ≤ bundleVal v j (X j)), True := by
  refine ⟨2, 1, fun i _ => if i = 0 then 1 else 0, fun _ => 1,
    fun i => if i = 0 then {0} else ∅,
    ⟨fun _ => by norm_num, fun i g => by fin_cases i <;> fin_cases g <;> simp⟩,
    fun _ => ∅, fun _ _ _ => Finset.disjoint_empty_left _,
    fun _ _ _ _ hg => absurd hg (Finset.notMem_empty _),
    0, ?_, 0, ?_, ?_, trivial⟩
  · ext x; fin_cases x; simp [pool]
  · intro j hj; fin_cases j <;> simp_all
  · intro j _; simp [bundleVal]

theorem nondegenerate_perturbation_preserves_efx0_and_unenvied_nonvacuous :
    ∃ (n m : ℕ) (v : Fin n → Fin m → ℝ) (_ : IsNonnegVal v), True :=
  ⟨4, 7, b7Val, b7Val_nonneg, trivial⟩

end EFXFourAgents
