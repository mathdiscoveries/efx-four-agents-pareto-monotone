/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import EFXFourAgents.Defs

import Mathlib.Tactic

/-!
# Envied-Pool Reduction and Pareto-Monotone Completion for `m ≤ n + 2`

Generated and checked by AI systems.

Proves in pure-kernel Lean 4 (`0 sorry`, `0 native_decide`, standard axioms only):
1. Envy-graph cycle rotation (`E4.1`), acyclic source-path extraction, and unified path-shift
   move (covering both the envied-pool reduction step and the champion-in-reach move `E4.3`).
2. `envied_pool_reduction`: for any `n, m`, any nonnegative additive valuations, and any partial
   EFX0 split `X`, rotations and source-path shifts reach (with nobody worse off) either a
   complete EFX0 allocation or a partial EFX0 split with a nonempty unenvied pool.
3. `conjecture_e_holds_m_le_n_add_2`: for any `n ≥ 2` agents, `m ≤ n + 2` items, any nonnegative
   additive valuations (ties and zeros allowed), and any partial EFX0 split `X` (envied or
   unenvied pool), there exists a complete EFX0 allocation `Y` leaving nobody worse off.
-/

@[expose] public section

namespace EFXFourAgents

open scoped BigOperators

/-! ## Envy Graph and Finite Progress Order -/

/-- Agent `i` envies agent `j` under allocation `X` if `V_i(X_i) < V_i(X_j)`. -/
def Envies {n m : ℕ} (v : Fin n → Fin m → ℝ) (X : Fin n → Finset (Fin m)) (i j : Fin n) : Prop :=
  bundleVal v i (X i) < bundleVal v i (X j)

/-- Agent `s` is a source in the envy graph of `X` if no agent envies `s`. -/
def IsEnvySource {n m : ℕ} (v : Fin n → Fin m → ℝ) (X : Fin n → Finset (Fin m)) (s : Fin n) : Prop :=
  ∀ i : Fin n, ¬ Envies v X i s

/-- Strict Pareto-progress order on partial allocations: either total own value strictly
increases, or total own value stays equal while the unallocated pool strictly shrinks. -/
def ProgressLt {n m : ℕ} (v : Fin n → Fin m → ℝ) (X' X : Fin n → Finset (Fin m)) : Prop :=
  (∑ i : Fin n, bundleVal v i (X i) < ∑ i : Fin n, bundleVal v i (X' i)) ∨
  (∑ i : Fin n, bundleVal v i (X i) = ∑ i : Fin n, bundleVal v i (X' i) ∧
    (pool X').card < (pool X).card)

lemma progressLt_irrefl {n m : ℕ} (v : Fin n → Fin m → ℝ) (X : Fin n → Finset (Fin m)) :
    ¬ ProgressLt v X X := by
  rintro (h | ⟨_, h⟩) <;> linarith

lemma progressLt_trans {n m : ℕ} (v : Fin n → Fin m → ℝ) {A B C : Fin n → Finset (Fin m)}
    (hAB : ProgressLt v A B) (hBC : ProgressLt v B C) : ProgressLt v A C := by
  rcases hAB with h1 | ⟨heq1, hcard1⟩ <;> rcases hBC with h2 | ⟨heq2, hcard2⟩
  · exact Or.inl (lt_trans h2 h1)
  · exact Or.inl (by linarith)
  · exact Or.inl (by linarith)
  · exact Or.inr ⟨heq2.trans heq1, lt_trans hcard1 hcard2⟩

/-- Finite rank: number of allocations strictly better than `X` in `ProgressLt`. -/
noncomputable def progressRank {n m : ℕ} (v : Fin n → Fin m → ℝ)
    (X : Fin n → Finset (Fin m)) : ℕ := by
  classical
  exact (Finset.univ.filter fun Y : Fin n → Finset (Fin m) => ProgressLt v Y X).card

lemma progressRank_lt_of_progressLt {n m : ℕ} (v : Fin n → Fin m → ℝ)
    {X' X : Fin n → Finset (Fin m)} (h : ProgressLt v X' X) :
    progressRank v X' < progressRank v X := by
  classical
  unfold progressRank
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨X', ?_, ?_⟩
    · simp [h]
    · simp [progressLt_irrefl]
  · intro Z hZ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hZ ⊢
    exact progressLt_trans v hZ h

lemma sum_own_strict_of_pareto {n m : ℕ} (v : Fin n → Fin m → ℝ)
    {X X' : Fin n → Finset (Fin m)}
    (hle : ∀ i, bundleVal v i (X i) ≤ bundleVal v i (X' i))
    {c : Fin n} (hlt : bundleVal v c (X c) < bundleVal v c (X' c)) :
    ∑ i : Fin n, bundleVal v i (X i) < ∑ i : Fin n, bundleVal v i (X' i) :=
  Finset.sum_lt_sum (fun i _ => hle i) ⟨c, Finset.mem_univ c, hlt⟩

/-! ## Finite Directed-Graph Cycle vs Source-Path Extraction -/

/-- A directed walk `p : List (Fin n)` in the envy graph of `X`: consecutive elements are
connected by `Envies v X`. -/
def IsEnvyWalk {n m : ℕ} (v : Fin n → Fin m → ℝ) (X : Fin n → Finset (Fin m)) :
    List (Fin n) → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => Envies v X a b ∧ IsEnvyWalk v X (b :: rest)

lemma envyWalk_adj {n m : ℕ} {v : Fin n → Fin m → ℝ} {X : Fin n → Finset (Fin m)} :
    ∀ (L : List (Fin n)), IsEnvyWalk v X L →
      ∀ (j : ℕ) (hj : j + 1 < L.length), Envies v X (L[j]'(by omega)) (L[j + 1]'hj)
  | [], _, _, hj => by simp at hj
  | [_], _, _, hj => by simp at hj
  | a :: b :: rest, hL, 0, _ => hL.1
  | a :: b :: rest, hL, j + 1, hj => envyWalk_adj (b :: rest) hL.2 j (by simpa using hj)

/-- Every finite directed graph either has a simple directed cycle (`Nodup`, length `≥ 2`, each
vertex envying the cyclically next vertex) or from any target `c` has a simple directed path
starting at a source and ending at `c`. -/
lemma envy_cycle_or_source_path {n m : ℕ} (v : Fin n → Fin m → ℝ)
    (X : Fin n → Finset (Fin m)) (c : Fin n) :
    (∃ cyc : List (Fin n), 2 ≤ cyc.length ∧ cyc.Nodup ∧
      ∀ (i : Fin cyc.length),
        Envies v X (cyc[i.1]'i.2)
          (cyc[(i.1 + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)))) ∨
    (∃ p : List (Fin n), ∃ hne : p ≠ [],
      p.Nodup ∧ IsEnvyWalk v X p ∧ IsEnvySource v X (p.head hne) ∧ p.getLast hne = c) := by
  have extract_cycle : ∀ (p : List (Fin n)) (hne : p ≠ []),
      p.Nodup → IsEnvyWalk v X p →
      ∀ u ∈ p, Envies v X u (p.head hne) →
      ∃ cyc : List (Fin n), 2 ≤ cyc.length ∧ cyc.Nodup ∧
        ∀ (i : Fin cyc.length),
          Envies v X (cyc[i.1]'i.2)
            (cyc[(i.1 + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.2))) := by
    intro p hne hnd hwalk u hu_mem hu
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hu_mem
    have hidx_pos : 0 < idx := by
      by_contra h0
      have hi0 : idx = 0 := by omega
      subst hi0
      have heq : u = p.head hne := by rw [← hidx_eq, List.head_eq_getElem]
      rw [heq] at hu
      exact lt_irrefl _ hu
    let cyc := p.take (idx + 1)
    have hcyc_len : cyc.length = idx + 1 := by
      simp [cyc, Nat.min_eq_left (by omega : idx + 1 ≤ p.length)]
    have hcyc_nd : cyc.Nodup := hnd.sublist (List.take_sublist _ _)
    refine ⟨cyc, by omega, hcyc_nd, fun i => ?_⟩
    by_cases hlast_i : i.1 = idx
    · have hmod : (i.1 + 1) % cyc.length = 0 := by
        have heq : i.1 + 1 = cyc.length := by omega
        rw [heq, Nat.mod_self]
      have hcur : cyc[i.1]'i.2 = u := by
        simp only [cyc, List.getElem_take]
        rw [← hidx_eq]
        congr 1
      have hnxt : cyc[(i.1 + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)) = p.head hne := by
        have h0 : cyc[(i.1 + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)) =
            cyc[0]'(Nat.zero_lt_of_lt i.2) := by congr 1
        rw [h0]
        simp only [cyc, List.getElem_take, List.head_eq_getElem]
      rw [hcur, hnxt]; exact hu
    · have hi_lt : i.1 < idx := by omega
      have hmod : (i.1 + 1) % cyc.length = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
      have hcur : cyc[i.1]'i.2 = p[i.1]'(by omega) := by simp [cyc]
      have hnxt : cyc[(i.1 + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)) = p[i.1 + 1]'(by omega) := by
        have h1 : cyc[(i.1 + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)) =
            cyc[i.1 + 1]'(by omega) := by congr 1
        rw [h1]
        simp only [cyc, List.getElem_take]
      rw [hcur, hnxt]
      exact envyWalk_adj p hwalk i.1 (by omega)
  have aux : ∀ (k : ℕ) (p : List (Fin n)) (hne : p ≠ []),
      p.Nodup → IsEnvyWalk v X p → p.getLast hne = c → n - p.length ≤ k →
      (∃ cyc : List (Fin n), 2 ≤ cyc.length ∧ cyc.Nodup ∧
        ∀ (i : Fin cyc.length),
          Envies v X (cyc[i.1]'i.2)
            (cyc[(i.1 + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)))) ∨
      (∃ q : List (Fin n), ∃ hqne : q ≠ [],
        q.Nodup ∧ IsEnvyWalk v X q ∧ IsEnvySource v X (q.head hqne) ∧ q.getLast hqne = c) := by
    intro k
    induction k with
    | zero =>
      intro p hne hnd hwalk hlast hlen
      by_cases hsrc : IsEnvySource v X (p.head hne)
      · exact Or.inr ⟨p, hne, hnd, hwalk, hsrc, hlast⟩
      · unfold IsEnvySource at hsrc; push Not at hsrc
        rcases hsrc with ⟨u, hu⟩
        have hlen_le : p.length ≤ n := by simpa using hnd.length_le_card
        have hlen_eq : p.length = n := by omega
        have hu_mem : u ∈ p := by
          have hfin : p.toFinset = Finset.univ := by
            apply Finset.eq_univ_of_card
            rw [List.toFinset_card_of_nodup hnd, hlen_eq, Fintype.card_fin]
          exact List.mem_toFinset.mp (hfin ▸ Finset.mem_univ u)
        exact Or.inl (extract_cycle p hne hnd hwalk u hu_mem hu)
    | succ k ih =>
      intro p hne hnd hwalk hlast hlen
      by_cases hsrc : IsEnvySource v X (p.head hne)
      · exact Or.inr ⟨p, hne, hnd, hwalk, hsrc, hlast⟩
      · unfold IsEnvySource at hsrc; push Not at hsrc
        rcases hsrc with ⟨u, hu⟩
        by_cases hu_mem : u ∈ p
        · exact Or.inl (extract_cycle p hne hnd hwalk u hu_mem hu)
        · have hnd' : (u :: p).Nodup := List.nodup_cons.mpr ⟨hu_mem, hnd⟩
          have hwalk' : IsEnvyWalk v X (u :: p) := by
            cases p with
            | nil => exact absurd rfl hne
            | cons a r => exact ⟨hu, hwalk⟩
          have hlast' : (u :: p).getLast (List.cons_ne_nil u p) = c := by
            simpa [List.getLast_cons hne] using hlast
          have hlen_le : (u :: p).length ≤ n := by simpa using hnd'.length_le_card
          exact ih (u :: p) (List.cons_ne_nil u p) hnd' hwalk' hlast' (by simp at hlen_le ⊢; omega)
  exact aux n [c] (List.cons_ne_nil c []) (List.nodup_singleton c) trivial rfl (by simp)

/-! ## Move 1 (`E4.1`): Envy-Cycle Rotation -/

/-- Rotate bundles along a simple envy cycle `cyc`: preserves partial allocation, EFX0,
pool, and unenvied-pool status while strictly raising total own value. -/
lemma envy_cycle_rotation {n m : ℕ} {v : Fin n → Fin m → ℝ} (hv : IsNonnegVal v)
    {X : Fin n → Finset (Fin m)} (hpart : IsPartialAlloc X) (hefx : IsEFX0 v X)
    {cyc : List (Fin n)} (hcyc_len : 2 ≤ cyc.length) (hcyc_nd : cyc.Nodup)
    (hcyc_envy : ∀ i : Fin cyc.length,
      Envies v X (cyc[i.1]'i.2)
        (cyc[(i.1 + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)))) :
    ∃ X' : Fin n → Finset (Fin m),
      IsPartialAlloc X' ∧ IsEFX0 v X' ∧ pool X' = pool X ∧
      (∀ i, bundleVal v i (X i) ≤ bundleVal v i (X' i)) ∧
      (∑ i : Fin n, bundleVal v i (X i) < ∑ i : Fin n, bundleVal v i (X' i)) ∧
      (IsUnenviedPool v X → IsUnenviedPool v X') := by
  classical
  let σ : Fin n → Fin n := fun a =>
    if h : a ∈ cyc then
      let idx := cyc.idxOf a
      have hidx : idx < cyc.length := List.idxOf_lt_length_iff.mpr h
      cyc[(idx + 1) % cyc.length]'(Nat.mod_lt _ (by omega))
    else a
  have hσ_inj : Function.Injective σ := by
    intro a b hab
    by_cases ha : a ∈ cyc <;> by_cases hb : b ∈ cyc
    · simp only [σ, ha, hb, ↓reduceDIte] at hab
      have hia : cyc.idxOf a < cyc.length := List.idxOf_lt_length_iff.mpr ha
      have hib : cyc.idxOf b < cyc.length := List.idxOf_lt_length_iff.mpr hb
      have hmod_eq : (cyc.idxOf a + 1) % cyc.length = (cyc.idxOf b + 1) % cyc.length :=
        (List.Nodup.getElem_inj_iff hcyc_nd).mp hab
      have hidx_eq : cyc.idxOf a = cyc.idxOf b := by
        by_cases ha1 : cyc.idxOf a + 1 = cyc.length <;> by_cases hb1 : cyc.idxOf b + 1 = cyc.length
        · omega
        · rw [ha1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod_eq; omega
        · rw [hb1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod_eq; omega
        · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod_eq; omega
      have hga : cyc[cyc.idxOf a]'hia = a := List.getElem_idxOf hia
      have hgb : cyc[cyc.idxOf b]'hib = b := List.getElem_idxOf hib
      rw [← hga, ← hgb]
      congr 1
    · simp only [σ, ha, hb, ↓reduceDIte] at hab
      exact absurd (hab ▸ List.getElem_mem _) hb
    · simp only [σ, ha, hb, ↓reduceDIte] at hab
      exact absurd (hab.symm ▸ List.getElem_mem _) ha
    · simpa [σ, ha, hb] using hab
  have hσ_bij : Function.Bijective σ := Finite.injective_iff_bijective.mp hσ_inj
  let X' : Fin n → Finset (Fin m) := fun a => X (σ a)
  have hpart' : IsPartialAlloc X' := fun i j hij => hpart (σ i) (σ j) (fun h => hij (hσ_inj h))
  have hpool' : pool X' = pool X := by
    unfold pool
    congr 1
    ext g
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, X']
    constructor
    · rintro ⟨i, hi⟩; exact ⟨σ i, hi⟩
    · rintro ⟨j, hj⟩
      rcases hσ_bij.2 j with ⟨i, rfl⟩
      exact ⟨i, hj⟩
  have hval_le : ∀ i, bundleVal v i (X i) ≤ bundleVal v i (X' i) := by
    intro i
    by_cases hi : i ∈ cyc
    · have hidx : cyc.idxOf i < cyc.length := List.idxOf_lt_length_iff.mpr hi
      have hget : cyc[cyc.idxOf i]'hidx = i := List.getElem_idxOf hidx
      have hstep := hcyc_envy ⟨cyc.idxOf i, hidx⟩
      rw [hget] at hstep
      have hσi : σ i = cyc[(cyc.idxOf i + 1) % cyc.length]'(Nat.mod_lt _ (by omega)) := by
        simp [σ, hi]
      rw [← hσi] at hstep
      exact le_of_lt hstep
    · simp [X', σ, hi]
  have h0_lt : bundleVal v (cyc[0]'(by omega)) (X (cyc[0]'(by omega))) <
      bundleVal v (cyc[0]'(by omega)) (X' (cyc[0]'(by omega))) := by
    set c0 := cyc[0]'(by omega)
    have hc0 : c0 ∈ cyc := List.getElem_mem _
    have hidx0 : cyc.idxOf c0 = 0 := List.Nodup.idxOf_getElem hcyc_nd 0 (by omega)
    have hσ0 : σ c0 = cyc[(0 + 1) % cyc.length]'(Nat.mod_lt _ (by omega)) := by
      simp [σ, hc0, hidx0]
    simpa [X', hσ0, c0, Envies] using hcyc_envy ⟨0, by omega⟩
  have hefx' : IsEFX0 v X' := by
    intro i j hij g hg
    by_cases hsame : σ j = i
    · change bundleVal v i (X (σ j) \ {g}) ≤ bundleVal v i (X' i)
      rw [hsame]
      have hsub : bundleVal v i (X i \ {g}) ≤ bundleVal v i (X i) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun x _ _ => hv i x)
      exact le_trans hsub (hval_le i)
    · exact le_trans (hefx i (σ j) (Ne.symm hsame) g hg) (hval_le i)
  refine ⟨X', hpart', hefx', hpool', hval_le, sum_own_strict_of_pareto v hval_le h0_lt, ?_⟩
  intro hunenv i g hg
  rw [hpool'] at hg
  exact le_trans (hunenv i g hg) (hval_le i)

/-! ## Unified Path-Shift Move (Envied-Pool Step & Champion Move `E4.3`) -/

/-- Given a simple envy path `p` from source `s = p.head` to `c = p.getLast`, a pool item
`g ∈ pool X`, and a bundle `Z ⊆ insert g (X s)` such that `c` strictly prefers `Z` to `X c`
and no agent strongly envies `Z`, shift bundles backward along `p`, give `c` bundle `Z`,
and release `(insert g (X s)) \ Z` to the pool. -/
lemma path_shift_move {n m : ℕ} {v : Fin n → Fin m → ℝ} (hv : IsNonnegVal v)
    {X : Fin n → Finset (Fin m)} (hpart : IsPartialAlloc X) (hefx : IsEFX0 v X)
    {p : List (Fin n)} (hne : p ≠ []) (hnd : p.Nodup) (hwalk : IsEnvyWalk v X p)
    {g : Fin m} (hg_pool : g ∈ pool X)
    {Z : Finset (Fin m)} (hZ_sub : Z ⊆ insert g (X (p.head hne)))
    (hc_imp : bundleVal v (p.getLast hne) (X (p.getLast hne)) < bundleVal v (p.getLast hne) Z)
    (hZ_efx : ∀ j : Fin n, ∀ h ∈ Z, bundleVal v j (Z \ {h}) ≤ bundleVal v j (X j)) :
    ∃ X' : Fin n → Finset (Fin m),
      IsPartialAlloc X' ∧ IsEFX0 v X' ∧
      pool X' = (pool X \ {g}) ∪ (insert g (X (p.head hne)) \ Z) ∧
      (∀ i, bundleVal v i (X i) ≤ bundleVal v i (X' i)) ∧
      (∑ i : Fin n, bundleVal v i (X i) < ∑ i : Fin n, bundleVal v i (X' i)) ∧
      ((∀ i, ∀ x ∈ insert g (X (p.head hne)) \ Z, v i x ≤ bundleVal v i (X' i)) →
        IsUnenviedPool v X → IsUnenviedPool v X') := by
  classical
  set s := p.head hne
  set c := p.getLast hne
  have hlen_pos : 0 < p.length := List.length_pos_of_ne_nil hne
  have hc_mem : c ∈ p := List.getLast_mem hne
  have hc_idx : p.idxOf c = p.length - 1 := by
    have hget : p[p.length - 1]'(by omega) = c := (List.getLast_eq_getElem hne).symm
    have := List.Nodup.idxOf_getElem hnd (p.length - 1) (by omega)
    simpa [hget] using this
  have hs_idx : p.idxOf s = 0 := by
    have hget : p[0]'hlen_pos = s := (List.head_eq_getElem hne).symm
    have := List.Nodup.idxOf_getElem hnd 0 hlen_pos
    simpa [hget] using this
  let X' : Fin n → Finset (Fin m) := fun a =>
    if h : a ∈ p then
      if hne_c : a = c then Z
      else
        have hlt : p.idxOf a + 1 < p.length := by
          have h1 := List.idxOf_lt_length_iff.mpr h
          have hne_last : p.idxOf a ≠ p.length - 1 := by
            intro heq
            have hga : p[p.idxOf a]'h1 = a := List.getElem_idxOf h1
            have hgl : p[p.length - 1]'(by omega) = c := (List.getLast_eq_getElem hne).symm
            exact hne_c (by rw [← hga, ← hgl]; congr 1)
          omega
        X (p[p.idxOf a + 1]'hlt)
    else X a
  -- Identify the source index of every non-Z bundle in X'
  let srcOf : Fin n → Fin n := fun a =>
    if h : a ∈ p then
      if hne_c : a = c then s
      else
        have hlt : p.idxOf a + 1 < p.length := by
          have h1 := List.idxOf_lt_length_iff.mpr h
          have hne_last : p.idxOf a ≠ p.length - 1 := by
            intro heq
            have hga : p[p.idxOf a]'h1 = a := List.getElem_idxOf h1
            have hgl : p[p.length - 1]'(by omega) = c := (List.getLast_eq_getElem hne).symm
            exact hne_c (by rw [← hga, ← hgl]; congr 1)
          omega
        p[p.idxOf a + 1]'hlt
    else a
  have hX'_eq : ∀ a, a ≠ c → X' a = X (srcOf a) := by
    intro a hac
    by_cases ha : a ∈ p
    · simp [X', srcOf, ha, hac]
    · simp [X', srcOf, ha]
  have hX'_c : X' c = Z := by simp [X', hc_mem]
  have hsrc_ne_s : ∀ a, a ≠ c → srcOf a ≠ s := by
    intro a hac heq
    by_cases ha : a ∈ p
    · simp only [srcOf, ha, hac, ↓reduceDIte] at heq
      have h0 : p[0]'hlen_pos = s := (List.head_eq_getElem hne).symm
      rw [← h0] at heq
      have hidx := (List.Nodup.getElem_inj_iff hnd).mp heq
      omega
    · simp only [srcOf, ha, ↓reduceDIte] at heq
      exact ha (heq ▸ List.head_mem hne)
  have hsrc_inj : ∀ a b, a ≠ c → b ≠ c → srcOf a = srcOf b → a = b := by
    intro a b hac hbc hab
    by_cases ha : a ∈ p <;> by_cases hb : b ∈ p
    · simp only [srcOf, ha, hb, hac, hbc, ↓reduceDIte] at hab
      have hidx := (List.Nodup.getElem_inj_iff hnd).mp hab
      have hia : p.idxOf a < p.length := List.idxOf_lt_length_iff.mpr ha
      have hib : p.idxOf b < p.length := List.idxOf_lt_length_iff.mpr hb
      have hga : p[p.idxOf a]'hia = a := List.getElem_idxOf hia
      have hgb : p[p.idxOf b]'hib = b := List.getElem_idxOf hib
      rw [← hga, ← hgb]
      congr 1; omega
    · simp only [srcOf, ha, hb, hac, ↓reduceDIte] at hab
      exact absurd (hab ▸ List.getElem_mem _) hb
    · simp only [srcOf, ha, hb, hbc, ↓reduceDIte] at hab
      exact absurd (hab.symm ▸ List.getElem_mem _) ha
    · simpa [srcOf, ha, hb] using hab
  have hg_not_X : ∀ a, g ∉ X a := by
    intro a hga
    unfold pool at hg_pool
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion] at hg_pool
    exact hg_pool ⟨a, hga⟩
  have hpart' : IsPartialAlloc X' := by
    intro i j hij
    by_cases hic : i = c
    · subst hic
      rw [hX'_c, hX'_eq j hij.symm, Finset.disjoint_left]
      intro x hxZ hxj
      have hxs := hZ_sub hxZ
      simp only [Finset.mem_insert] at hxs
      rcases hxs with rfl | hxs
      · exact hg_not_X (srcOf j) hxj
      · exact Finset.disjoint_left.mp (hpart s (srcOf j) (hsrc_ne_s j hij.symm).symm) hxs hxj
    · by_cases hjc : j = c
      · subst hjc
        rw [hX'_c, hX'_eq i hij, Finset.disjoint_left]
        intro x hxi hxZ
        have hxs := hZ_sub hxZ
        simp only [Finset.mem_insert] at hxs
        rcases hxs with rfl | hxs
        · exact hg_not_X (srcOf i) hxi
        · exact Finset.disjoint_left.mp (hpart (srcOf i) s (hsrc_ne_s i hic)) hxi hxs
      · rw [hX'_eq i hic, hX'_eq j hjc]
        exact hpart (srcOf i) (srcOf j) (fun h => hij (hsrc_inj i j hic hjc h))
  -- Exact image of srcOf on {a | a ≠ c} is {b | b ≠ s}
  have hsrc_surj : ∀ b, b ≠ s → ∃ a, a ≠ c ∧ srcOf a = b := by
    intro b hbs
    by_cases hb : b ∈ p
    · have hib : p.idxOf b < p.length := List.idxOf_lt_length_iff.mpr hb
      have hib_pos : 0 < p.idxOf b := by
        by_contra h0
        have heq0 : p.idxOf b = 0 := by omega
        have hgb : p[p.idxOf b]'hib = b := List.getElem_idxOf hib
        have hgs : p[0]'hlen_pos = s := (List.head_eq_getElem hne).symm
        exact hbs (by rw [← hgb, ← hgs]; congr 1)
      let a := p[p.idxOf b - 1]'(by omega)
      have ha_mem : a ∈ p := List.getElem_mem _
      have ha_idx : p.idxOf a = p.idxOf b - 1 :=
        List.Nodup.idxOf_getElem hnd (p.idxOf b - 1) (by omega)
      have hac : a ≠ c := by
        intro heq
        have : p.idxOf a = p.idxOf c := congrArg p.idxOf heq
        omega
      refine ⟨a, hac, ?_⟩
      simp only [srcOf, ha_mem, hac, ↓reduceDIte]
      have hgb : p[p.idxOf b]'hib = b := List.getElem_idxOf hib
      rw [← hgb]
      congr 1; omega
    · refine ⟨b, fun heq => hb (heq ▸ hc_mem), ?_⟩
      simp [srcOf, hb]
  have hpool' : pool X' = (pool X \ {g}) ∪ (insert g (X s) \ Z) := by
    ext x
    simp only [pool, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
    constructor
    · intro hx_not
      by_cases hxs : x = g ∨ x ∈ X s
      · right
        refine ⟨hxs, fun hxZ => hx_not ⟨c, by rw [hX'_c]; exact hxZ⟩⟩
      · push Not at hxs
        left
        refine ⟨?_, hxs.1⟩
        rintro ⟨b, hxb⟩
        have hbs : b ≠ s := fun heq => hxs.2 (heq ▸ hxb)
        rcases hsrc_surj b hbs with ⟨a, hac, rfl⟩
        exact hx_not ⟨a, by rw [hX'_eq a hac]; exact hxb⟩
    · rintro (⟨hx_pool, hxg⟩ | ⟨hxs, hxZ⟩) ⟨a, hxa⟩
      · by_cases hac : a = c
        · subst hac
          rw [hX'_c] at hxa
          rcases Finset.mem_insert.mp (hZ_sub hxa) with rfl | hxs
          · exact hxg rfl
          · exact hx_pool ⟨s, hxs⟩
        · rw [hX'_eq a hac] at hxa
          exact hx_pool ⟨srcOf a, hxa⟩
      · by_cases hac : a = c
        · subst hac; rw [hX'_c] at hxa; exact hxZ hxa
        · rw [hX'_eq a hac] at hxa
          rcases hxs with rfl | hxs
          · exact hg_not_X (srcOf a) hxa
          · exact Finset.disjoint_left.mp (hpart s (srcOf a) (hsrc_ne_s a hac).symm) hxs hxa
  have hval_le : ∀ i, bundleVal v i (X i) ≤ bundleVal v i (X' i) := by
    intro i
    by_cases hic : i = c
    · subst hic; rw [hX'_c]; exact le_of_lt hc_imp
    · rw [hX'_eq i hic]
      by_cases hi : i ∈ p
      · simp only [srcOf, hi, hic, ↓reduceDIte]
        have hia : p.idxOf i < p.length := List.idxOf_lt_length_iff.mpr hi
        have hne_last : p.idxOf i ≠ p.length - 1 := by
          intro heq
          have hgi : p[p.idxOf i]'hia = i := List.getElem_idxOf hia
          have hgl : p[p.length - 1]'(by omega) = c := (List.getLast_eq_getElem hne).symm
          exact hic (by rw [← hgi, ← hgl]; congr 1)
        have hadj := envyWalk_adj p hwalk (p.idxOf i) (by omega)
        have hgi : p[p.idxOf i]'hia = i := List.getElem_idxOf hia
        rw [hgi] at hadj
        exact le_of_lt hadj
      · simp [srcOf, hi]
  have hc_lt : bundleVal v c (X c) < bundleVal v c (X' c) := by
    rw [hX'_c]; exact hc_imp
  have hefx' : IsEFX0 v X' := by
    intro i j hij h hh
    by_cases hjc : j = c
    · subst hjc
      rw [hX'_c] at hh ⊢
      exact le_trans (hZ_efx i h hh) (hval_le i)
    · rw [hX'_eq j hjc] at hh ⊢
      by_cases hsame : srcOf j = i
      · rw [hsame]
        have hsub : bundleVal v i (X i \ {h}) ≤ bundleVal v i (X i) :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun x _ _ => hv i x)
        exact le_trans hsub (hval_le i)
      · exact le_trans (hefx i (srcOf j) (Ne.symm hsame) h hh) (hval_le i)
  refine ⟨X', hpart', hefx', hpool', hval_le, sum_own_strict_of_pareto v hval_le hc_lt, ?_⟩
  intro hnew hunenv i x hx
  rw [hpool', Finset.mem_union] at hx
  rcases hx with hxold | hxnew
  · exact le_trans (hunenv i x (Finset.mem_sdiff.mp hxold).1) (hval_le i)
  · exact hnew i x hxnew

/-! ## Theorem 5: Envied-Pool Reduction -/

/-- Every partial EFX0 split under nonnegative additive valuations can be replaced, with every
agent's own value weakly increasing, by either a complete EFX0 allocation or a partial EFX0 split
with a nonempty unenvied pool. -/
theorem envied_pool_reduction {n m : ℕ} (v : Fin n → Fin m → ℝ) (hv : IsNonnegVal v)
    (X : Fin n → Finset (Fin m)) (hpart : IsPartialAlloc X) (hefx : IsEFX0 v X) :
    ∃ Y : Fin n → Finset (Fin m),
      IsPartialAlloc Y ∧ IsEFX0 v Y ∧
      (∀ i, bundleVal v i (X i) ≤ bundleVal v i (Y i)) ∧
      (IsCompleteAlloc Y ∨ ((pool Y).Nonempty ∧ IsUnenviedPool v Y)) := by
  have aux : ∀ (r : ℕ) (A : Fin n → Finset (Fin m)),
      progressRank v A ≤ r → IsPartialAlloc A → IsEFX0 v A →
      ∃ Y : Fin n → Finset (Fin m),
        IsPartialAlloc Y ∧ IsEFX0 v Y ∧
        (∀ i, bundleVal v i (A i) ≤ bundleVal v i (Y i)) ∧
        (IsCompleteAlloc Y ∨ ((pool Y).Nonempty ∧ IsUnenviedPool v Y)) := by
    intro r
    induction r with
    | zero =>
      intro A hr hpartA hefxA
      by_cases hcomp : pool A = ∅
      · exact ⟨A, hpartA, hefxA, fun _ => le_rfl, Or.inl ⟨hpartA, hcomp⟩⟩
      · have hne : (pool A).Nonempty := Finset.nonempty_iff_ne_empty.mpr hcomp
        by_cases hunenv : IsUnenviedPool v A
        · exact ⟨A, hpartA, hefxA, fun _ => le_rfl, Or.inr ⟨hne, hunenv⟩⟩
        · exfalso
          unfold IsUnenviedPool at hunenv; push Not at hunenv
          rcases hunenv with ⟨c, g, hg_pool, hcg⟩
          rcases envy_cycle_or_source_path v A c with
              ⟨cyc, hclen, hcnd, hcenv⟩ | ⟨p, hpne, hpnd, hpwalk, _, hplast⟩
          · rcases envy_cycle_rotation hv hpartA hefxA hclen hcnd hcenv with
              ⟨A', _, _, _, _, hsum_lt, _⟩
            have hlt := progressRank_lt_of_progressLt v (Or.inl hsum_lt)
            omega
          · have hZ_sub : ({g} : Finset (Fin m)) ⊆ insert g (A (p.head hpne)) :=
              Finset.singleton_subset_iff.mpr (Finset.mem_insert_self g _)
            have hc_imp : bundleVal v (p.getLast hpne) (A (p.getLast hpne)) <
                bundleVal v (p.getLast hpne) {g} := by
              rw [hplast]; simpa [bundleVal] using hcg
            have hZ_efx : ∀ j h, h ∈ ({g} : Finset (Fin m)) →
                bundleVal v j ({g} \ {h}) ≤ bundleVal v j (A j) := by
              intro j h hh
              rw [Finset.mem_singleton.mp hh, Finset.sdiff_self]
              simp only [bundleVal, Finset.sum_empty]
              exact Finset.sum_nonneg (fun x _ => hv j x)
            rcases path_shift_move hv hpartA hefxA hpne hpnd hpwalk hg_pool hZ_sub hc_imp hZ_efx with
              ⟨A', _, _, _, _, hsum_lt, _⟩
            have hlt := progressRank_lt_of_progressLt v (Or.inl hsum_lt)
            omega
    | succ r ih =>
      intro A hr hpartA hefxA
      by_cases hcomp : pool A = ∅
      · exact ⟨A, hpartA, hefxA, fun _ => le_rfl, Or.inl ⟨hpartA, hcomp⟩⟩
      · have hne : (pool A).Nonempty := Finset.nonempty_iff_ne_empty.mpr hcomp
        by_cases hunenv : IsUnenviedPool v A
        · exact ⟨A, hpartA, hefxA, fun _ => le_rfl, Or.inr ⟨hne, hunenv⟩⟩
        · unfold IsUnenviedPool at hunenv; push Not at hunenv
          rcases hunenv with ⟨c, g, hg_pool, hcg⟩
          rcases envy_cycle_or_source_path v A c with
              ⟨cyc, hclen, hcnd, hcenv⟩ | ⟨p, hpne, hpnd, hpwalk, _, hplast⟩
          · rcases envy_cycle_rotation hv hpartA hefxA hclen hcnd hcenv with
              ⟨A', hpart', hefx', _, hle', hsum_lt, _⟩
            have hlt := progressRank_lt_of_progressLt v (Or.inl hsum_lt)
            rcases ih A' (by omega) hpart' hefx' with ⟨Y, hpY, heY, hleY, hfin⟩
            exact ⟨Y, hpY, heY, fun i => le_trans (hle' i) (hleY i), hfin⟩
          · have hZ_sub : ({g} : Finset (Fin m)) ⊆ insert g (A (p.head hpne)) :=
              Finset.singleton_subset_iff.mpr (Finset.mem_insert_self g _)
            have hc_imp : bundleVal v (p.getLast hpne) (A (p.getLast hpne)) <
                bundleVal v (p.getLast hpne) {g} := by
              rw [hplast]; simpa [bundleVal] using hcg
            have hZ_efx : ∀ j h, h ∈ ({g} : Finset (Fin m)) →
                bundleVal v j ({g} \ {h}) ≤ bundleVal v j (A j) := by
              intro j h hh
              rw [Finset.mem_singleton.mp hh, Finset.sdiff_self]
              simp only [bundleVal, Finset.sum_empty]
              exact Finset.sum_nonneg (fun x _ => hv j x)
            rcases path_shift_move hv hpartA hefxA hpne hpnd hpwalk hg_pool hZ_sub hc_imp hZ_efx with
              ⟨A', hpart', hefx', _, hle', hsum_lt, _⟩
            have hlt := progressRank_lt_of_progressLt v (Or.inl hsum_lt)
            rcases ih A' (by omega) hpart' hefx' with ⟨Y, hpY, heY, hleY, hfin⟩
            exact ⟨Y, hpY, heY, fun i => le_trans (hle' i) (hleY i), hfin⟩
  exact aux (progressRank v X) X le_rfl hpart hefx

/-! ## Move 2 (`E4.2`): Placement into a Bundle Nobody Strongly Envies -/

lemma placement_move {n m : ℕ} {v : Fin n → Fin m → ℝ} (hv : IsNonnegVal v)
    {X : Fin n → Finset (Fin m)} (hpart : IsPartialAlloc X) (hefx : IsEFX0 v X)
    {s : Fin n} {g : Fin m} (hg_pool : g ∈ pool X)
    (hno_envy : ∀ j : Fin n, j ≠ s → ∀ h ∈ insert g (X s),
      bundleVal v j (insert g (X s) \ {h}) ≤ bundleVal v j (X j)) :
    ∃ X' : Fin n → Finset (Fin m),
      IsPartialAlloc X' ∧ IsEFX0 v X' ∧
      (∀ i, bundleVal v i (X i) ≤ bundleVal v i (X' i)) ∧
      ProgressLt v X' X ∧
      (IsUnenviedPool v X → IsUnenviedPool v X') := by
  classical
  let X' : Fin n → Finset (Fin m) := fun a => if a = s then insert g (X s) else X a
  have hg_not_X : ∀ a, g ∉ X a := by
    intro a hga
    unfold pool at hg_pool
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion] at hg_pool
    exact hg_pool ⟨a, hga⟩
  have hpart' : IsPartialAlloc X' := by
    intro i j hij
    by_cases his : i = s
    · subst his
      simp only [X', ↓reduceIte, hij.symm]
      rw [Finset.disjoint_insert_left]
      exact ⟨hg_not_X j, hpart i j hij⟩
    · by_cases hjs : j = s
      · subst hjs
        simp only [X', ↓reduceIte, his]
        rw [Finset.disjoint_insert_right]
        exact ⟨hg_not_X i, hpart i j hij⟩
      · simp only [X', his, hjs, ↓reduceIte]
        exact hpart i j hij
  have hval_le : ∀ i, bundleVal v i (X i) ≤ bundleVal v i (X' i) := by
    intro i
    by_cases his : i = s
    · subst his; simp only [X', ↓reduceIte]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_insert g (X i))
        (fun x _ _ => hv i x)
    · simp [X', his]
  have hefx' : IsEFX0 v X' := by
    intro i j hij h hh
    by_cases hjs : j = s
    · subst hjs
      simp only [X', ↓reduceIte] at hh ⊢
      exact le_trans (hno_envy i hij h hh) (hval_le i)
    · simp only [X', hjs, ↓reduceIte] at hh ⊢
      exact le_trans (hefx i j hij h hh) (hval_le i)
  have hpool' : pool X' = pool X \ {g} := by
    ext x
    simp only [pool, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_singleton]
    constructor
    · intro hnot
      refine ⟨fun ⟨a, hxa⟩ => hnot ⟨a, ?_⟩,
              fun hgx => hnot ⟨s, by simp [X', hgx]⟩⟩
      by_cases has : a = s
      · subst has; simp [X', hxa]
      · simp [X', has, hxa]
    · rintro ⟨hnot, hxg⟩ ⟨a, hxa⟩
      by_cases has : a = s
      · subst has
        simp only [X', ↓reduceIte, Finset.mem_insert] at hxa
        rcases hxa with rfl | hxs
        · exact hxg rfl
        · exact hnot ⟨a, hxs⟩
      · simp only [X', has, ↓reduceIte] at hxa
        exact hnot ⟨a, hxa⟩
  have hpool_card : (pool X').card < (pool X).card := by
    rw [hpool']
    exact Finset.card_lt_card (Finset.sdiff_ssubset (Finset.singleton_subset_iff.mpr hg_pool)
      (Finset.singleton_nonempty g))
  have hprog : ProgressLt v X' X := by
    have hsum_le : ∑ i : Fin n, bundleVal v i (X i) ≤ ∑ i : Fin n, bundleVal v i (X' i) :=
      Finset.sum_le_sum (fun i _ => hval_le i)
    rcases lt_or_eq_of_le hsum_le with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, hpool_card⟩
  refine ⟨X', hpart', hefx', hval_le, hprog, ?_⟩
  intro hunenv i x hx
  rw [hpool'] at hx
  exact le_trans (hunenv i x (Finset.mem_sdiff.mp hx).1) (hval_le i)

/-! ## Theorem 6: Conjecture E Holds for All `n ≥ 2` and `m ≤ n + 2` -/

lemma few_items_unenvied_step {n m : ℕ} (hn : 2 ≤ n) (hm : m ≤ n + 2)
    {v : Fin n → Fin m → ℝ} (hv : IsNonnegVal v)
    {X : Fin n → Finset (Fin m)} (hpart : IsPartialAlloc X) (hefx : IsEFX0 v X)
    (hne : (pool X).Nonempty) (hunenv : IsUnenviedPool v X) :
    ∃ X' : Fin n → Finset (Fin m),
      IsPartialAlloc X' ∧ IsEFX0 v X' ∧ IsUnenviedPool v X' ∧
      (∀ i, bundleVal v i (X i) ≤ bundleVal v i (X' i)) ∧
      ProgressLt v X' X := by
  classical
  -- Check whether the envy graph has any directed cycle
  by_cases hcyc : ∃ cyc : List (Fin n), 2 ≤ cyc.length ∧ cyc.Nodup ∧
      ∀ (i : Fin cyc.length),
        Envies v X (cyc[i.1]'i.2)
          (cyc[(i.1 + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)))
  · rcases hcyc with ⟨cyc, hclen, hcnd, hcenv⟩
    rcases envy_cycle_rotation hv hpart hefx hclen hcnd hcenv with
      ⟨X', hpart', hefx', _, hle, hsum_lt, hunenv'⟩
    exact ⟨X', hpart', hefx', hunenv' hunenv, hle, Or.inl hsum_lt⟩
  · -- Acyclic: every agent has a simple envy path from some source
    have hreach : ∀ c : Fin n, ∃ p : List (Fin n), ∃ hpne : p ≠ [],
        p.Nodup ∧ IsEnvyWalk v X p ∧ IsEnvySource v X (p.head hpne) ∧ p.getLast hpne = c := by
      intro c
      rcases envy_cycle_or_source_path v X c with h | h
      · exact absurd h hcyc
      · exact h
    rcases hne with ⟨g, hg_pool⟩
    -- Case 1: Some bundle is empty
    by_cases hempty : ∃ z : Fin n, X z = ∅
    · rcases hempty with ⟨z, hz⟩
      have hno : ∀ j ≠ z, ∀ h ∈ insert g (X z),
          bundleVal v j (insert g (X z) \ {h}) ≤ bundleVal v j (X j) := by
        intro j _ h hh
        rw [hz] at hh ⊢
        simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hh
        rw [hh]
        have hsdiff : (insert g ∅ : Finset (Fin m)) \ {g} = ∅ := by ext y; simp
        rw [hsdiff]
        simp only [bundleVal, Finset.sum_empty]
        exact Finset.sum_nonneg (fun x _ => hv j x)
      rcases placement_move hv hpart hefx hg_pool hno with
        ⟨X', hp', he', hle', hprog', hun'⟩
      exact ⟨X', hp', he', hun' hunenv, hle', hprog'⟩
    · -- Case 2: Some source holds exactly 1 item
      by_cases hsrc1 : ∃ s : Fin n, IsEnvySource v X s ∧ (X s).card = 1
      · rcases hsrc1 with ⟨s, hsrc, hcard1⟩
        rcases Finset.card_eq_one.mp hcard1 with ⟨x, hXs⟩
        have hno : ∀ j ≠ s, ∀ h ∈ insert g (X s),
            bundleVal v j (insert g (X s) \ {h}) ≤ bundleVal v j (X j) := by
          intro j hjs h hh
          rw [hXs] at hh ⊢
          simp only [Finset.mem_insert, Finset.mem_singleton] at hh
          rcases hh with hhg | hhx
          · rw [hhg]
            have hsub : insert g ({x} : Finset (Fin m)) \ {g} ⊆ {x} := by
              intro y hy; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hy ⊢
              exact hy.1.resolve_left hy.2
            have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun y _ _ => hv j y)
            have hsrc_le : bundleVal v j (X s) ≤ bundleVal v j (X j) := not_lt.mp (hsrc j)
            rw [hXs] at hsrc_le
            exact le_trans h1 hsrc_le
          · rw [hhx]
            have hsub : insert g ({x} : Finset (Fin m)) \ {x} ⊆ {g} := by
              intro y hy; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hy ⊢
              exact hy.1.resolve_right hy.2
            have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun y _ _ => hv j y)
            have hg_le : bundleVal v j {g} ≤ bundleVal v j (X j) := by
              simpa [bundleVal] using hunenv j g hg_pool
            exact le_trans h1 hg_le
        rcases placement_move hv hpart hefx hg_pool hno with
          ⟨X', hp', he', hle', hprog', hun'⟩
        exact ⟨X', hp', he', hun' hunenv, hle', hprog'⟩
      · -- Case 3: Every bundle is nonempty and every source has ≥ 2 items.
        -- Since total held items ≤ n + 1, there is a unique source s0!
        have hcard_ge1 : ∀ i : Fin n, 1 ≤ (X i).card := fun i =>
          Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (fun h => hempty ⟨i, h⟩))
        have hsrc_ge2 : ∀ s : Fin n, IsEnvySource v X s → 2 ≤ (X s).card := by
          intro s hs
          have h1 := hcard_ge1 s
          have hne1 : (X s).card ≠ 1 := fun hc1 => hsrc1 ⟨s, hs, hc1⟩
          omega
        -- Sum of held bundle sizes ≤ n + 1
        have hsum_held : ∑ i : Fin n, (X i).card ≤ n + 1 := by
          have hbiU_card : (Finset.univ.biUnion X).card = ∑ i : Fin n, (X i).card :=
            Finset.card_biUnion (fun i _ j _ hij => hpart i j hij)
          have hpool_pos : 1 ≤ (pool X).card := Finset.card_pos.mpr ⟨g, hg_pool⟩
          have hadd : (Finset.univ.biUnion X).card + (pool X).card = m := by
            unfold pool
            rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
            have hle : (Finset.univ.biUnion X).card ≤ m := by
              simpa using Finset.card_le_univ (Finset.univ.biUnion X)
            omega
          omega
        -- Uniqueness of sources
        have huniq_src : ∀ s₁ s₂ : Fin n, IsEnvySource v X s₁ → IsEnvySource v X s₂ → s₁ = s₂ := by
          intro s₁ s₂ hs₁ hs₂
          by_contra hne_s
          have h1 := hsrc_ge2 s₁ hs₁
          have h2 := hsrc_ge2 s₂ hs₂
          have hlb : n + 2 ≤ ∑ i : Fin n, (X i).card := by
            have hsplit : ∑ i : Fin n, (X i).card =
                (X s₁).card + (X s₂).card +
                  ∑ i ∈ (Finset.univ.erase s₁).erase s₂, (X i).card := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s₁)]
              have hs2_mem : s₂ ∈ Finset.univ.erase s₁ := Finset.mem_erase.mpr ⟨Ne.symm hne_s, Finset.mem_univ _⟩
              rw [← Finset.add_sum_erase _ _ hs2_mem]
              ring
            have hrest_ge : n - 2 ≤ ∑ i ∈ (Finset.univ.erase s₁).erase s₂, (X i).card := by
              calc
                n - 2 = ((Finset.univ.erase s₁).erase s₂).card := by
                  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hne_s, Finset.mem_univ _⟩),
                      Finset.card_erase_of_mem (Finset.mem_univ s₁), Finset.card_univ, Fintype.card_fin]
                  omega
                _ = ∑ _i ∈ (Finset.univ.erase s₁).erase s₂, 1 := by simp
                _ ≤ ∑ i ∈ (Finset.univ.erase s₁).erase s₂, (X i).card :=
                  Finset.sum_le_sum (fun i _ => hcard_ge1 i)
            omega
          omega
        -- Pick the unique source s0 via an envy path to ⟨0, _⟩
        rcases hreach ⟨0, by omega⟩ with ⟨p0, hp0ne, _, _, hs0, _⟩
        set s0 := p0.head hp0ne
        set S : Finset (Fin m) := insert g (X s0)
        by_cases hno_envy : ∀ j : Fin n, j ≠ s0 → ∀ h ∈ S,
            bundleVal v j (S \ {h}) ≤ bundleVal v j (X j)
        · rcases placement_move hv hpart hefx hg_pool hno_envy with
            ⟨X', hp', he', hle', hprog', hun'⟩
          exact ⟨X', hp', he', hun' hunenv, hle', hprog'⟩
        · push Not at hno_envy
          rcases hno_envy with ⟨j0, _, h0, hh0, hj0_lt⟩
          -- Define the nonempty finite set of all (agent, subset of S) pairs where agent prefers subset to own bundle
          let Cands : Finset (Fin n × Finset (Fin m)) :=
            (Finset.univ ×ˢ S.powerset).filter fun q => bundleVal v q.1 (X q.1) < bundleVal v q.1 q.2
          have hCands_ne : Cands.Nonempty := by
            refine ⟨(j0, S \ {h0}), ?_⟩
            simp only [Cands, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
              Finset.mem_powerset]
            exact ⟨Finset.sdiff_subset, hj0_lt⟩
          obtain ⟨⟨c, Z⟩, hcZ_mem, hcZ_min⟩ := Finset.exists_min_image Cands (fun q => q.2.card) hCands_ne
          simp only [Cands, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
            Finset.mem_powerset] at hcZ_mem
          rcases hcZ_mem with ⟨hZ_sub, hc_imp⟩
          have hZ_efx : ∀ j : Fin n, ∀ h ∈ Z, bundleVal v j (Z \ {h}) ≤ bundleVal v j (X j) := by
            intro j h hh
            by_contra hlt
            push Not at hlt
            have hq_mem : (j, Z \ {h}) ∈ Cands := by
              simp only [Cands, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
                Finset.mem_powerset]
              exact ⟨Finset.sdiff_subset.trans hZ_sub, hlt⟩
            have hle_card := hcZ_min (j, Z \ {h}) hq_mem
            dsimp only at hle_card
            have hlt_card : (Z \ {h}).card < Z.card :=
              Finset.card_lt_card (Finset.sdiff_ssubset (Finset.singleton_subset_iff.mpr hh)
                (Finset.singleton_nonempty h))
            omega
          -- Take the simple envy path from the unique source s0 to champion c
          rcases hreach c with ⟨p, hpne, hpnd, hpwalk, hpsrc, hplast⟩
          have hhead_eq : p.head hpne = s0 := huniq_src (p.head hpne) s0 hpsrc hs0
          have hZ_sub' : Z ⊆ insert g (X (p.head hpne)) := hhead_eq.symm ▸ hZ_sub
          have hc_imp' : bundleVal v (p.getLast hpne) (X (p.getLast hpne)) <
              bundleVal v (p.getLast hpne) Z := hplast.symm ▸ hc_imp
          rcases path_shift_move hv hpart hefx hpne hpnd hpwalk hg_pool hZ_sub' hc_imp' hZ_efx with
            ⟨X', hpart', hefx', _, hle', hsum_lt, hun'⟩
          -- Show every item of insert g (X s0) \ Z is unenvied in X' (Lemma E8.2)
          have hnew_unenv : ∀ i, ∀ x ∈ insert g (X (p.head hpne)) \ Z,
              v i x ≤ bundleVal v i (X' i) := by
            intro i x hx
            have hxS := (Finset.mem_sdiff.mp hx).1
            rw [hhead_eq] at hxS
            have hx_le_old : v i x ≤ bundleVal v i (X i) := by
              rcases Finset.mem_insert.mp hxS with hxg | hxs0
              · rw [hxg]; exact hunenv i g hg_pool
              · have hx_le_Xs0 : v i x ≤ bundleVal v i (X s0) := by
                  have := Finset.sum_le_sum_of_subset_of_nonneg
                    (Finset.singleton_subset_iff.mpr hxs0) (fun y _ _ => hv i y)
                  simpa [bundleVal] using this
                exact le_trans hx_le_Xs0 (not_lt.mp (hs0 i))
            exact le_trans hx_le_old (hle' i)
          exact ⟨X', hpart', hefx', hun' hnew_unenv hunenv, hle', Or.inl hsum_lt⟩

/-- Conjecture E holds unconditionally for `n ≥ 2` agents, `m ≤ n + 2` items, and any
nonnegative additive valuations (with ties, zeros, and envied pools allowed): every partial
EFX0 split extends to a complete EFX0 allocation leaving nobody worse off. -/
theorem conjecture_e_holds_m_le_n_add_2 {n m : ℕ} (hn : 2 ≤ n) (hm : m ≤ n + 2)
    (v : Fin n → Fin m → ℝ) (hv : IsNonnegVal v)
    (X : Fin n → Finset (Fin m)) (hpart : IsPartialAlloc X) (hefx : IsEFX0 v X) :
    ∃ Y : Fin n → Finset (Fin m), ParetoExtends v X Y := by
  -- First reduce any envied pool to an unenvied pool (or complete allocation)
  rcases envied_pool_reduction v hv X hpart hefx with
    ⟨X1, hpart1, hefx1, hle1, hcomp1 | ⟨hne1, hunenv1⟩⟩
  · exact ⟨X1, hcomp1, hefx1, hle1⟩
  · -- Now induct on progressRank v A for unenvied-pool partial EFX0 splits
    have aux : ∀ (r : ℕ) (A : Fin n → Finset (Fin m)),
        progressRank v A ≤ r → IsPartialAlloc A → IsEFX0 v A → IsUnenviedPool v A →
        ∃ Y : Fin n → Finset (Fin m), ParetoExtends v A Y := by
      intro r
      induction r with
      | zero =>
        intro A hr hpA heA huA
        by_cases hpool0 : pool A = ∅
        · exact ⟨A, ⟨hpA, hpool0⟩, heA, fun _ => le_rfl⟩
        · exfalso
          rcases few_items_unenvied_step hn hm hv hpA heA
            (Finset.nonempty_iff_ne_empty.mpr hpool0) huA with ⟨A', _, _, _, _, hprog⟩
          have hlt := progressRank_lt_of_progressLt v hprog
          omega
      | succ r ih =>
        intro A hr hpA heA huA
        by_cases hpool0 : pool A = ∅
        · exact ⟨A, ⟨hpA, hpool0⟩, heA, fun _ => le_rfl⟩
        · rcases few_items_unenvied_step hn hm hv hpA heA
            (Finset.nonempty_iff_ne_empty.mpr hpool0) huA with
            ⟨A', hp', he', hu', hle', hprog⟩
          have hlt := progressRank_lt_of_progressLt v hprog
          rcases ih A' (by omega) hp' he' hu' with ⟨Y, hcY, heY, hleY⟩
          exact ⟨Y, hcY, heY, fun i => le_trans (hle' i) (hleY i)⟩
    rcases aux (progressRank v X1) X1 le_rfl hpart1 hefx1 hunenv1 with ⟨Y, hcY, heY, hleY⟩
    exact ⟨Y, hcY, heY, fun i => le_trans (hle1 i) (hleY i)⟩

end EFXFourAgents
