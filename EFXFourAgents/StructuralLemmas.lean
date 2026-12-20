/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EFXFourAgents.Defs

import Mathlib.Tactic

/-!
# Structural EFX0 Reductions: Distinct Favourites, Hall Deficiency, Single-Wanter, and Tie-Breaking

Generated and checked by AI systems.

Proves in pure-kernel Lean 4 (`0 sorry`, `0 native_decide`, standard axioms only):
1. `distinct_favourites_efx0_reduction` (Lemma 1): if agents have pairwise distinct favourite items
   `f : Fin n → Fin m`, adding `{f i}` to any EFX0 partition of the remaining `m - n` items yields
   a complete EFX0 allocation of all `m` items.
2. `hall_favourites_implies_efx0_from_smaller` (Corollary 1c): if `1 ≤ n`, the favourite-item sets
   satisfy Hall's marriage condition, and every smaller item count `m' < m` admits a complete EFX0
   allocation for all nonnegative additive `n`-agent profiles (the proof instantiates this
   quantified hypothesis at `m' = m - n`), then the `m`-item instance admits a complete EFX0
   allocation. As its contrapositive, a minimum-item additive EFX0 counterexample for `n` agents
   cannot admit an injective favourite assignment and therefore has a subset `S` of agents with
   `|⋃_{i ∈ S} favSet v i| < |S|`.
3. `single_wanter_unenvied_extension` (Lemma E2): under restricted additive valuations, if a
   partial EFX0 split leaves exactly one item `g` unallocated, no agent other than `i` wants `g`,
   and no other agent values `i`'s bundle above its own, then giving `g` to `i` yields a complete
   EFX0 allocation leaving nobody worse off.
4. `nondegenerate_perturbation_preserves_efx0_and_unenvied`: for any nonnegative additive profile
   `v`, there exists `ε > 0` such that `v'(i, g) = v(i, g) + ε · 2^g` is strictly positive,
   non-degenerate (distinct bundles have distinct values for every agent), and transfers any
   EFX0 partial allocation or unenvied pool under `v'` back to `v` (the proof establishes
   strict bundle-inequality preservation as an intermediate step `hstrict_pres`, which is not
   exported in the theorem conclusion).
-/

@[expose] public section

namespace EFXFourAgents

open scoped BigOperators

/-! ## Theorem 7: Distinct Favourites Reduction (Lemma 1) -/

/-- If `f : Fin n → Fin m` assigns pairwise distinct favourite items (`f i ∈ favSet v i`) and
`B` is an EFX0 partial allocation partitioning `Finset.univ \ Finset.univ.image f`, then
`X i = insert (f i) (B i)` is a complete EFX0 allocation of all `m` items. -/
theorem distinct_favourites_efx0_reduction {n m : ℕ}
    (v : Fin n → Fin m → ℝ) (hv : IsNonnegVal v)
    (f : Fin n → Fin m) (hf_inj : Function.Injective f)
    (hf_fav : ∀ i : Fin n, f i ∈ favSet v i)
    (B : Fin n → Finset (Fin m)) (hB_part : IsPartialAlloc B) (hB_efx : IsEFX0 v B)
    (hB_cover : pool B = Finset.univ.image f) :
    IsCompleteAlloc (fun i => insert (f i) (B i)) ∧
    IsEFX0 v (fun i => insert (f i) (B i)) := by
  have hfav_max : ∀ i h, v i h ≤ v i (f i) := by
    intro i h
    have := (Finset.mem_filter.mp (hf_fav i)).2 h
    exact this
  have hdisj_img : ∀ i j, f i ∉ B j := by
    intro i j hmem
    have h1 : f i ∈ pool B := by rw [hB_cover]; exact Finset.mem_image_of_mem f (Finset.mem_univ i)
    unfold pool at h1
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion] at h1
    exact h1 ⟨j, hmem⟩
  have hpartX : IsPartialAlloc (fun i => insert (f i) (B i)) := by
    intro i j hij
    rw [Finset.disjoint_insert_left, Finset.disjoint_insert_right]
    refine ⟨?_, hdisj_img j i, hB_part i j hij⟩
    simp only [Finset.mem_insert, not_or]
    exact ⟨fun h => hij (hf_inj h), hdisj_img i j⟩
  have hpoolX : pool (fun i => insert (f i) (B i)) = ∅ := by
    ext g
    simp only [pool, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.notMem_empty, iff_false, not_not]
    by_cases hg : g ∈ pool B
    · rw [hB_cover, Finset.mem_image] at hg
      rcases hg with ⟨i, _, rfl⟩
      exact ⟨i, Finset.mem_insert_self _ _⟩
    · unfold pool at hg
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not, Finset.mem_biUnion] at hg
      rcases hg with ⟨i, hi⟩
      exact ⟨i, Finset.mem_insert_of_mem hi⟩
  have hefxX : IsEFX0 v (fun i => insert (f i) (B i)) := by
    intro i j hij x hx
    have hval_Xi : bundleVal v i (insert (f i) (B i)) = v i (f i) + bundleVal v i (B i) := by
      unfold bundleVal
      exact Finset.sum_insert (hdisj_img i i)
    rw [hval_Xi]
    rcases Finset.mem_insert.mp hx with rfl | hxB
    · -- Case 2 & 3: removing f j leaves B j
      have hdiff : insert (f j) (B j) \ {f j} = B j := by
        ext y
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | hyB, hne⟩
          · exact absurd rfl hne
          · exact hyB
        · intro hyB
          exact ⟨Or.inr hyB, fun heq => hdisj_img j j (heq ▸ hyB)⟩
      rw [hdiff]
      by_cases hBj : B j = ∅
      · rw [hBj]
        simp only [bundleVal, Finset.sum_empty]
        have h1 : 0 ≤ v i (f i) := hv i (f i)
        have h2 : 0 ≤ ∑ y ∈ B i, v i y := Finset.sum_nonneg (fun y _ => hv i y)
        linarith
      · rcases Finset.nonempty_iff_ne_empty.mpr hBj with ⟨y, hy⟩
        have hefx_y := hB_efx i j hij y hy
        have hsplit : bundleVal v i (B j) = v i y + bundleVal v i (B j \ {y}) := by
          unfold bundleVal
          have h1 : insert y (B j \ {y}) = B j := by
            ext z; by_cases hz : z = y <;> simp [hz, hy]
          have h2 : y ∉ B j \ {y} := by simp
          conv_lhs => rw [← h1]
          exact Finset.sum_insert h2
        have hfav_y : v i y ≤ v i (f i) := hfav_max i y
        linarith
    · -- Case 1: x ∈ B j, so removing x leaves insert (f j) (B j \ {x})
      have hxne : x ≠ f j := fun heq => hdisj_img j j (heq ▸ hxB)
      have hdiff : insert (f j) (B j) \ {x} = insert (f j) (B j \ {x}) := by
        ext y
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | hyB, hne⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hyB, hne⟩
        · rintro (rfl | ⟨hyB, hne⟩)
          · exact ⟨Or.inl rfl, hxne.symm⟩
          · exact ⟨Or.inr hyB, hne⟩
      rw [hdiff]
      have hnot : f j ∉ B j \ {x} := fun h => hdisj_img j j (Finset.mem_sdiff.mp h).1
      have hval_rhs : bundleVal v i (insert (f j) (B j \ {x})) =
          v i (f j) + bundleVal v i (B j \ {x}) := by
        unfold bundleVal; exact Finset.sum_insert hnot
      rw [hval_rhs]
      have hfav_fj : v i (f j) ≤ v i (f i) := hfav_max i (f j)
      have hefx_x := hB_efx i j hij x hxB
      linarith
  exact ⟨⟨hpartX, hpoolX⟩, hefxX⟩

/-! ## Theorem 8: Hall-Sufficiency / Minimal Counterexample Hall Deficiency (Corollary 1c) -/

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
  classical
  -- By Hall's marriage theorem, there is an injective selection f : Fin n → Fin m with f i ∈ favSet v i
  obtain ⟨f, hf_inj, hf_fav⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective (favSet v)).mp hhall
  -- Set L = Finset.univ \ image f, which has cardinality m' = m - n < m
  let L : Finset (Fin m) := Finset.univ \ Finset.univ.image f
  have himg_card : (Finset.univ.image f).card = n := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  have hn_le_m : n ≤ m := by
    have := Finset.card_le_univ (Finset.univ.image f)
    simpa [himg_card] using this
  have hL_card : L.card = m - n := by
    simp [L, Finset.card_sdiff, himg_card]
  have hm'_lt : L.card < m := by omega
  -- Identify L with Fin L.card via an equivalence e : Fin L.card ≃ L
  let e : Fin L.card ≃ {g : Fin m // g ∈ L} := (Fintype.equivFinOfCardEq (by simp)).symm
  let v' : Fin n → Fin L.card → ℝ := fun i a => v i (e a).1
  have hv' : IsNonnegVal v' := fun i a => hv i (e a).1
  rcases hsmaller L.card hm'_lt v' hv' with ⟨X', hcomp', hefx'⟩
  -- Transport X' back into Finset (Fin m) via emb : Fin L.card ↪ Fin m
  let emb : Fin L.card ↪ Fin m :=
    ⟨fun a => (e a).1, fun a b h => e.injective (Subtype.ext h)⟩
  let B : Fin n → Finset (Fin m) := fun i => (X' i).map emb
  have hB_part : IsPartialAlloc B := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro g hgi hgj
    rcases Finset.mem_map.mp hgi with ⟨a, ha, rfl⟩
    rcases Finset.mem_map.mp hgj with ⟨b, hb, hab⟩
    have hEq : a = b := emb.injective hab.symm
    subst hEq
    exact Finset.disjoint_left.mp (hcomp'.1 i j hij) ha hb
  have hB_val : ∀ i (S : Finset (Fin L.card)), bundleVal v i (S.map emb) = bundleVal v' i S := by
    intro i S
    unfold bundleVal v'
    rw [Finset.sum_map]
    rfl
  have hB_efx : IsEFX0 v B := by
    intro i j hij g hg
    rcases Finset.mem_map.mp hg with ⟨a, ha, rfl⟩
    have hsdiff : (X' j).map emb \ {emb a} = (X' j \ {a}).map emb := by
      ext y
      simp only [Finset.mem_sdiff, Finset.mem_map, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨b, hb, rfl⟩, hne⟩
        exact ⟨b, ⟨hb, fun heq => hne (congrArg emb heq)⟩, rfl⟩
      · rintro ⟨b, ⟨hb, hne⟩, rfl⟩
        exact ⟨⟨b, hb, rfl⟩, fun heq => hne (emb.injective heq)⟩
    change bundleVal v i ((X' j).map emb \ {emb a}) ≤ bundleVal v i ((X' i).map emb)
    rw [hsdiff, hB_val, hB_val]
    exact hefx' i j hij a ha
  have hB_cover : pool B = Finset.univ.image f := by
    ext g
    simp only [pool, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · intro hnot
      by_contra hnot_img
      have hgL : g ∈ L := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot_img⟩
      set a := e.symm ⟨g, hgL⟩
      have ha_emb : emb a = g := by change (e (e.symm ⟨g, hgL⟩)).1 = g; simp
      have ha_not_pool : a ∉ pool X' := by rw [hcomp'.2]; simp
      unfold pool at ha_not_pool
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not, Finset.mem_biUnion] at ha_not_pool
      rcases ha_not_pool with ⟨i, hi⟩
      exact hnot ⟨i, Finset.mem_map.mpr ⟨a, hi, ha_emb⟩⟩
    · intro hg_img ⟨i, hi⟩
      rcases Finset.mem_map.mp hi with ⟨a, _, rfl⟩
      have haL : (e a).1 ∈ L := (e a).2
      exact (Finset.mem_sdiff.mp haL).2 hg_img
  exact ⟨fun i => insert (f i) (B i),
    distinct_favourites_efx0_reduction v hv f hf_inj hf_fav B hB_part hB_efx hB_cover⟩

/-! ## Theorem 9: Unenvied Single-Wanter Leftover Extension (Lemma E2) -/

/-- Under restricted additive valuations, if `X` is a partial EFX0 split with `pool X = {g}`,
only agent `i` wants `g`, and agent `i` is unenvied in `X`, then giving `g` to `i` yields a
complete EFX0 allocation leaving nobody worse off. -/
theorem single_wanter_unenvied_extension {n m : ℕ}
    (v : Fin n → Fin m → ℝ) (p : Fin m → ℝ) (W : Fin n → Finset (Fin m))
    (hrest : IsRestrictedVal v p W)
    (X : Fin n → Finset (Fin m)) (hpart : IsPartialAlloc X) (hefx : IsEFX0 v X)
    (g : Fin m) (hpool : pool X = {g})
    (i : Fin n) (honly : ∀ j : Fin n, j ≠ i → g ∉ W j)
    (hunenv : ∀ j : Fin n, j ≠ i → bundleVal v j (X i) ≤ bundleVal v j (X j)) :
    ParetoExtends v X (fun a => if a = i then insert g (X i) else X a) := by
  classical
  let Y : Fin n → Finset (Fin m) := fun a => if a = i then insert g (X i) else X a
  have hv : IsNonnegVal v := by
    intro a x
    rw [hrest.2 a x]
    split_ifs
    · exact le_of_lt (hrest.1 x)
    · exact le_rfl
  have hg_not_X : ∀ a, g ∉ X a := by
    intro a hga
    have hg_mem : g ∈ pool X := by rw [hpool]; simp
    unfold pool at hg_mem
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion] at hg_mem
    exact hg_mem ⟨a, hga⟩
  have hpartY : IsPartialAlloc Y := by
    intro a b hab
    by_cases hai : a = i
    · subst hai; simp only [Y, ↓reduceIte, hab.symm]
      rw [Finset.disjoint_insert_left]
      exact ⟨hg_not_X b, hpart a b hab⟩
    · by_cases hbi : b = i
      · subst hbi; simp only [Y, ↓reduceIte, hai]
        rw [Finset.disjoint_insert_right]
        exact ⟨hg_not_X a, hpart a b hab⟩
      · simp only [Y, hai, hbi, ↓reduceIte]; exact hpart a b hab
  have hpoolY : pool Y = ∅ := by
    ext x
    simp only [pool, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.notMem_empty, iff_false, not_not]
    by_cases hxg : x = g
    · subst hxg; exact ⟨i, by simp [Y]⟩
    · have hx_not : x ∉ pool X := by rw [hpool]; simp [hxg]
      unfold pool at hx_not
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not, Finset.mem_biUnion] at hx_not
      rcases hx_not with ⟨a, ha⟩
      refine ⟨a, ?_⟩
      by_cases hai : a = i
      · subst hai; simp [Y, ha]
      · simp [Y, hai, ha]
  have hleY : ∀ a, bundleVal v a (X a) ≤ bundleVal v a (Y a) := by
    intro a
    by_cases hai : a = i
    · subst hai; simp only [Y, ↓reduceIte]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_insert g (X a))
        (fun x _ _ => hv a x)
    · simp [Y, hai]
  have hefxY : IsEFX0 v Y := by
    intro a b hab h hh
    by_cases hbi : b = i
    · subst hbi
      simp only [Y, ↓reduceIte] at hh ⊢
      have hvag : v a g = 0 := by rw [hrest.2 a g]; simp [honly a hab]
      have hval_ins : bundleVal v a (insert g (X b)) = bundleVal v a (X b) := by
        unfold bundleVal
        rw [Finset.sum_insert (hg_not_X b), hvag, zero_add]
      have hsub : bundleVal v a (insert g (X b) \ {h}) ≤ bundleVal v a (insert g (X b)) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun x _ _ => hv a x)
      rw [hval_ins] at hsub
      exact le_trans (le_trans hsub (hunenv a hab)) (hleY a)
    · simp only [Y, hbi, ↓reduceIte] at hh ⊢
      exact le_trans (hefx a b hab h hh) (hleY a)
  exact ⟨⟨hpartY, hpoolY⟩, hefxY, hleY⟩

/-! ## Theorem 10: Non-Degenerate Tie-Breaking Perturbation Reduction -/

lemma sum_two_pow_lt : ∀ k : ℕ, ∑ j ∈ Finset.range k, (2 : ℕ) ^ j < 2 ^ k
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ, pow_succ]
    have := sum_two_pow_lt k
    omega

lemma finset_two_pow_sum_inj {m : ℕ} {S T : Finset (Fin m)}
    (h : ∑ g ∈ S, (2 : ℕ) ^ (g : ℕ) = ∑ g ∈ T, (2 : ℕ) ^ (g : ℕ)) : S = T := by
  classical
  by_contra hne
  have hsd_ne : (symmDiff S T).Nonempty := by
    rwa [Finset.nonempty_iff_ne_empty, ← Finset.bot_eq_empty, ne_eq, symmDiff_eq_bot]
  let k : Fin m := (symmDiff S T).max' hsd_ne
  have hk_mem : k ∈ symmDiff S T := Finset.max'_mem _ hsd_ne
  have hk_max : ∀ g ∈ symmDiff S T, g ≤ k := fun g hg => Finset.le_max' _ g hg
  have hagree_gt : ∀ g : Fin m, k < g → (g ∈ S ↔ g ∈ T) := by
    intro g hgt
    by_contra hiff
    have hg_sd : g ∈ symmDiff S T := by
      rw [Finset.mem_symmDiff]
      tauto
    exact not_le_of_gt hgt (hk_max g hg_sd)
  have hlt_of_in_not : ∀ (A B : Finset (Fin m)),
      (∀ g : Fin m, k < g → (g ∈ A ↔ g ∈ B)) → k ∈ A → k ∉ B →
      ∑ g ∈ B, (2 : ℕ) ^ (g : ℕ) < ∑ g ∈ A, (2 : ℕ) ^ (g : ℕ) := by
    intro A B hgt hkA hkB
    have hsplit : ∀ U : Finset (Fin m),
        ∑ g ∈ U, (2 : ℕ) ^ (g : ℕ) =
          (∑ g ∈ U.filter (fun g => k < g), (2 : ℕ) ^ (g : ℕ)) +
          (∑ g ∈ U.filter (fun g => ¬ k < g), (2 : ℕ) ^ (g : ℕ)) := fun U =>
      (Finset.sum_filter_add_sum_filter_not U (fun g => k < g) _).symm
    rw [hsplit A, hsplit B]
    have hfilt_eq : A.filter (fun g => k < g) = B.filter (fun g => k < g) := by
      ext g; simp only [Finset.mem_filter]
      exact ⟨fun ⟨hgA, hg⟩ => ⟨(hgt g hg).mp hgA, hg⟩, fun ⟨hgB, hg⟩ => ⟨(hgt g hg).mpr hgB, hg⟩⟩
    rw [hfilt_eq]
    have hA_ge : 2 ^ (k : ℕ) ≤ ∑ g ∈ A.filter (fun g => ¬ k < g), (2 : ℕ) ^ (g : ℕ) :=
      Finset.single_le_sum (f := fun g : Fin m => (2 : ℕ) ^ (g : ℕ)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_filter.mpr ⟨hkA, lt_irrefl k⟩)
    have hB_lt : ∑ g ∈ B.filter (fun g => ¬ k < g), (2 : ℕ) ^ (g : ℕ) < 2 ^ (k : ℕ) := by
      have hsub_lt : ∀ g ∈ B.filter (fun g => ¬ k < g), (g : ℕ) < (k : ℕ) := by
        intro g hg
        have hgB := (Finset.mem_filter.mp hg).1
        have hle : g ≤ k := not_lt.mp (Finset.mem_filter.mp hg).2
        have hne_k : g ≠ k := fun heq => hkB (heq ▸ hgB)
        exact lt_of_le_of_ne hle (Fin.val_ne_of_ne hne_k)
      have hmap : ∑ g ∈ B.filter (fun g => ¬ k < g), (2 : ℕ) ^ (g : ℕ) =
          ∑ j ∈ (B.filter (fun g => ¬ k < g)).image Fin.val, (2 : ℕ) ^ j := by
        symm
        exact Finset.sum_image (fun a _ b _ hab => Fin.ext hab)
      rw [hmap]
      have himg_sub : (B.filter (fun g => ¬ k < g)).image Fin.val ⊆ Finset.range (k : ℕ) := by
        intro j hj
        rcases Finset.mem_image.mp hj with ⟨g, hg, rfl⟩
        exact Finset.mem_range.mpr (hsub_lt g hg)
      exact lt_of_le_of_lt (Finset.sum_le_sum_of_subset himg_sub) (sum_two_pow_lt (k : ℕ))
    omega
  rw [Finset.mem_symmDiff] at hk_mem
  rcases hk_mem with ⟨hkS, hkT⟩ | ⟨hkT, hkS⟩
  · have := hlt_of_in_not S T hagree_gt hkS hkT
    omega
  · have := hlt_of_in_not T S (fun g hg => (hagree_gt g hg).symm) hkT hkS
    omega

/-- For every nonnegative additive valuation profile `v : Fin n → Fin m → ℝ`, there exists
`ε > 0` such that the perturbed valuation `v' i g = v i g + ε * 2 ^ g` is strictly positive,
non-degenerate (no two distinct bundles have equal value to any agent), and transfers any
partial EFX0 allocation or unenvied pool under `v'` back to `v`. (The proof establishes
preservation of strict bundle inequalities as an internal intermediate step `hstrict_pres`,
which is not exported in the theorem conclusion.) -/
theorem nondegenerate_perturbation_preserves_efx0_and_unenvied {n m : ℕ}
    (v : Fin n → Fin m → ℝ) (hv : IsNonnegVal v) :
    ∃ ε : ℝ, 0 < ε ∧
      let v' : Fin n → Fin m → ℝ := fun i g => v i g + ε * (2 : ℝ) ^ (g : ℕ)
      (∀ i g, 0 < v' i g) ∧
      (∀ i : Fin n, ∀ S T : Finset (Fin m), S ≠ T → bundleVal v' i S ≠ bundleVal v' i T) ∧
      (∀ X : Fin n → Finset (Fin m), IsEFX0 v' X → IsEFX0 v X) ∧
      (∀ X : Fin n → Finset (Fin m), IsUnenviedPool v' X → IsUnenviedPool v X) := by
  classical
  -- Collect all positive bundle value differences |V_i(S) - V_i(T)|
  let triples := (Finset.univ : Finset (Fin n)) ×ˢ
    ((Finset.univ : Finset (Finset (Fin m))) ×ˢ (Finset.univ : Finset (Finset (Fin m))))
  let posGaps : Finset ℝ :=
    (triples.filter fun q => bundleVal v q.1 q.2.1 < bundleVal v q.1 q.2.2).image
      fun q => bundleVal v q.1 q.2.2 - bundleVal v q.1 q.2.1
  let δ : ℝ := if h : posGaps.Nonempty then posGaps.min' h else 1
  have hδ_pos : 0 < δ := by
    by_cases h : posGaps.Nonempty
    · simp only [δ, h, ↓reduceDIte]
      have hmem := Finset.min'_mem posGaps h
      rcases Finset.mem_image.mp hmem with ⟨q, hq, heq⟩
      have hlt := (Finset.mem_filter.mp hq).2
      linarith
    · simp [δ, h]
  have hδ_le : ∀ i S T, bundleVal v i S < bundleVal v i T → δ ≤ bundleVal v i T - bundleVal v i S := by
    intro i S T hlt
    have hmem : bundleVal v i T - bundleVal v i S ∈ posGaps := by
      refine Finset.mem_image.mpr ⟨(i, (S, T)), ?_, rfl⟩
      simp [triples, hlt]
    have hne : posGaps.Nonempty := ⟨_, hmem⟩
    simp only [δ, hne, ↓reduceDIte]
    exact Finset.min'_le posGaps _ hmem
  let ε : ℝ := δ / ((2 : ℝ) ^ m + 1)
  have hε_pos : 0 < ε := div_pos hδ_pos (by positivity)
  let v' : Fin n → Fin m → ℝ := fun i g => v i g + ε * (2 : ℝ) ^ (g : ℕ)
  have hweight_lt : ∀ S : Finset (Fin m), ∑ g ∈ S, (2 : ℝ) ^ (g : ℕ) < (2 : ℝ) ^ m := by
    intro S
    have hnat : ∑ g ∈ S, (2 : ℕ) ^ (g : ℕ) < 2 ^ m := by
      have hmap : ∑ g ∈ S, (2 : ℕ) ^ (g : ℕ) = ∑ j ∈ S.image Fin.val, (2 : ℕ) ^ j := by
        symm; exact Finset.sum_image (fun a _ b _ hab => Fin.ext hab)
      rw [hmap]
      have hsub : S.image Fin.val ⊆ Finset.range m := by
        intro j hj; rcases Finset.mem_image.mp hj with ⟨g, _, rfl⟩; exact Finset.mem_range.mpr g.2
      exact lt_of_le_of_lt (Finset.sum_le_sum_of_subset hsub) (sum_two_pow_lt m)
    exact_mod_cast hnat
  have hbundle_v' : ∀ i S, bundleVal v' i S =
      bundleVal v i S + ε * ∑ g ∈ S, (2 : ℝ) ^ (g : ℕ) := by
    intro i S
    unfold bundleVal v'
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hstrict_pres : ∀ i S T, bundleVal v i S < bundleVal v i T →
      bundleVal v' i S < bundleVal v' i T := by
    intro i S T hlt
    rw [hbundle_v', hbundle_v']
    have hgap := hδ_le i S T hlt
    have hwS := hweight_lt S
    have hwT_nn : 0 ≤ ∑ g ∈ T, (2 : ℝ) ^ (g : ℕ) := Finset.sum_nonneg (fun g _ => by positivity)
    have hεw : ε * ∑ g ∈ S, (2 : ℝ) ^ (g : ℕ) < δ := by
      have h1 : ε * ∑ g ∈ S, (2 : ℝ) ^ (g : ℕ) < ε * (2 : ℝ) ^ m :=
        mul_lt_mul_of_pos_left hwS hε_pos
      have h2 : ε * (2 : ℝ) ^ m < δ := by
        unfold ε
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [hδ_pos]
      linarith
    nlinarith
  refine ⟨ε, hε_pos, ?_, ?_, ?_, ?_⟩
  · intro i g
    have h1 := hv i g
    have h2 : 0 < ε * (2 : ℝ) ^ (g : ℕ) := mul_pos hε_pos (by positivity)
    linarith
  · intro i S T hne heq
    rcases lt_trichotomy (bundleVal v i S) (bundleVal v i T) with hlt | hveq | hgt
    · exact ne_of_lt (hstrict_pres i S T hlt) heq
    · rw [hbundle_v', hbundle_v', hveq] at heq
      have hsum_eq : ∑ g ∈ S, (2 : ℝ) ^ (g : ℕ) = ∑ g ∈ T, (2 : ℝ) ^ (g : ℕ) := by
        have hmul : ε * ∑ g ∈ S, (2 : ℝ) ^ (g : ℕ) = ε * ∑ g ∈ T, (2 : ℝ) ^ (g : ℕ) := by linarith
        exact mul_left_cancel₀ (ne_of_gt hε_pos) hmul
      have hsum_nat : ∑ g ∈ S, (2 : ℕ) ^ (g : ℕ) = ∑ g ∈ T, (2 : ℕ) ^ (g : ℕ) := by
        exact_mod_cast hsum_eq
      exact hne (finset_two_pow_sum_inj hsum_nat)
    · exact ne_of_gt (hstrict_pres i T S hgt) heq
  · intro X hefx' i j hij g hg
    by_contra hlt
    push Not at hlt
    exact not_lt_of_ge (hefx' i j hij g hg) (hstrict_pres i (X i) (X j \ {g}) hlt)
  · intro X hunenv' i g hg
    by_contra hlt
    push Not at hlt
    have h1 : bundleVal v i (X i) < bundleVal v i {g} := by simpa [bundleVal] using hlt
    have h2 : bundleVal v' i (X i) < bundleVal v' i {g} := hstrict_pres i (X i) {g} h1
    have h3 : v' i g ≤ bundleVal v' i (X i) := hunenv' i g hg
    simp only [bundleVal, Finset.sum_singleton] at h2 h3
    linarith

end EFXFourAgents
