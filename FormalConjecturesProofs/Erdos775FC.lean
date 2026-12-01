module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace SimpleGraph

def cliqueSizes {V : Type} (G : SimpleGraph V) : Set ℕ :=
  { k | ∃ S : Finset V, Maximal (fun T : Finset V => G.IsClique (T : Set V)) S ∧ S.card = k }

end SimpleGraph

namespace Erdos775

private lemma maximal_clique_subset_of_sdiff_eq {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {K M₁ M₂ : Finset V} (hK : G.IsClique (K : Set V))
    (hM₁ : G.IsClique (M₁ : Set V))
    (hM₂ : Maximal (fun T : Finset V => G.IsClique (T : Set V)) M₂)
    (hsdiff : M₁ \ K = M₂ \ K) :
    M₁ ⊆ M₂ := by
  intro v hv₁
  by_cases hvK : v ∈ K
  · have hins : G.IsClique ((insert v M₂ : Finset V) : Set V) := by
      have : Std.Symm G.Adj := G.symm
      rw [Finset.coe_insert, SimpleGraph.isClique_iff, Set.pairwise_insert_of_symm]
      refine ⟨hM₂.1, fun w hw₂ hvw => ?_⟩
      by_cases hwK : w ∈ K
      · exact hK hvK hwK hvw
      · have hw₁ : w ∈ M₁ := (Finset.mem_sdiff.mp (hsdiff ▸ Finset.mem_sdiff.mpr ⟨hw₂, hwK⟩)).1
        exact hM₁ hv₁ hw₁ hvw
    exact (hM₂.2 hins (Finset.subset_insert v M₂)) (Finset.mem_insert_self v M₂)
  · exact (Finset.mem_sdiff.mp (hsdiff ▸ Finset.mem_sdiff.mpr ⟨hv₁, hvK⟩)).1

private lemma maximal_clique_eq_of_sdiff_eq {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {K M₁ M₂ : Finset V} (hK : G.IsClique (K : Set V))
    (hM₁ : Maximal (fun T : Finset V => G.IsClique (T : Set V)) M₁)
    (hM₂ : Maximal (fun T : Finset V => G.IsClique (T : Set V)) M₂)
    (hsdiff : M₁ \ K = M₂ \ K) :
    M₁ = M₂ :=
  Finset.Subset.antisymm
    (maximal_clique_subset_of_sdiff_eq hK hM₁.1 hM₂ hsdiff)
    (maximal_clique_subset_of_sdiff_eq hK hM₂.1 hM₁ hsdiff.symm)

private lemma nat_sq_le_two_pow_add_two (n : ℕ) : n ^ 2 ≤ 2 ^ (n + 2) := by
  induction n with
  | zero => decide
  | succ n ih =>
    by_cases hn : n < 3
    · interval_cases n <;> decide
    · have h1 : (n + 1) ^ 2 ≤ 2 * n ^ 2 := by nlinarith
      calc (n + 1) ^ 2 ≤ 2 * n ^ 2 := h1
        _ ≤ 2 * 2 ^ (n + 2) := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (n + 1 + 2) := by
          rw [show n + 1 + 2 = (n + 2) + 1 by omega]
          exact (pow_succ' 2 (n + 2)).symm

theorem erdos_775.variants.moon_moser :
    ∃ C : ℝ, ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),
      ((SimpleGraph.cliqueSizes G).ncard : ℝ) ≤ (n : ℝ) - Real.logb 2 (n : ℝ) + C := by
  classical
  refine ⟨2, fun n G => ?_⟩
  set s := (SimpleGraph.cliqueSizes G).ncard
  have hsub_range : SimpleGraph.cliqueSizes G ⊆ (Finset.range (n + 1) : Set ℕ) := by
    rintro k ⟨S, -, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_range]
    have hle : S.card ≤ n := by simpa using S.card_le_univ
    omega
  have hfin : (SimpleGraph.cliqueSizes G).Finite :=
    (Finset.range (n + 1)).finite_toSet.subset hsub_range
  by_cases hn : n < 2
  · have hs_le : s ≤ n + 1 := by
      calc s ≤ ((Finset.range (n + 1) : Finset ℕ) : Set ℕ).ncard :=
            Set.ncard_le_ncard hsub_range (Finset.range (n + 1)).finite_toSet
        _ = (Finset.range (n + 1)).card := Set.ncard_coe_finset _
        _ = n + 1 := Finset.card_range (n + 1)
    by_cases hn0 : n = 0
    · rw [hn0] at hs_le ⊢
      simp only [Nat.cast_zero, Real.logb_zero, sub_zero, zero_add]
      have : (s : ℝ) ≤ 1 := by exact_mod_cast hs_le
      linarith
    · have hn1 : n = 1 := by omega
      rw [hn1] at hs_le ⊢
      simp only [Nat.cast_one, Real.logb_one, sub_zero]
      have : (s : ℝ) ≤ 2 := by exact_mod_cast hs_le
      linarith
  · have h0_not_mem : (0 : ℕ) ∉ SimpleGraph.cliqueSizes G := by
      rintro ⟨S, hS, hcard⟩
      have hS_empty : S = ∅ := Finset.card_eq_zero.mp hcard
      let v : Fin n := ⟨0, by omega⟩
      have hsing : G.IsClique (({v} : Finset (Fin n)) : Set (Fin n)) := by
        simp [SimpleGraph.isClique_iff]
      have hsub : ({v} : Finset (Fin n)) ⊆ S := hS.2 hsing (by simp [hS_empty])
      have hvS : v ∈ S := hsub (Finset.mem_singleton_self v)
      simp [hS_empty] at hvS
    let cliques : Finset (Finset (Fin n)) :=
      Finset.univ.filter (fun T : Finset (Fin n) => G.IsClique (T : Set (Fin n)))
    have hcliques_ne : cliques.Nonempty := by
      refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      simp [SimpleGraph.isClique_iff]
    obtain ⟨K, hK_mem, hK_max⟩ := Finset.exists_max_image cliques Finset.card hcliques_ne
    have hK_clique : G.IsClique (K : Set (Fin n)) := (Finset.mem_filter.mp hK_mem).2
    have hs_le_K : s ≤ K.card := by
      have hsub_Icc : SimpleGraph.cliqueSizes G ⊆ (Finset.Icc 1 K.card : Set ℕ) := by
        rintro k hk
        obtain ⟨S, hS, rfl⟩ := hk
        simp only [Finset.mem_coe, Finset.mem_Icc]
        refine ⟨?_, hK_max S (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS.1⟩)⟩
        by_contra hlt
        exact h0_not_mem ⟨S, hS, by omega⟩
      calc s ≤ ((Finset.Icc 1 K.card : Finset ℕ) : Set ℕ).ncard :=
            Set.ncard_le_ncard hsub_Icc (Finset.Icc 1 K.card).finite_toSet
        _ = (Finset.Icc 1 K.card).card := Set.ncard_coe_finset _
        _ = K.card := by simp
    have hK_le_n : K.card ≤ n := by simpa using K.card_le_univ
    have hs_le_n : s ≤ n := le_trans hs_le_K hK_le_n
    let f : ℕ → Finset (Fin n) := fun k =>
      if hk : k ∈ SimpleGraph.cliqueSizes G then hk.choose \ K else ∅
    have hs_le_pow : s ≤ 2 ^ (n - s) := by
      have hcard_le : hfin.toFinset.card ≤ (Finset.univ \ K).powerset.card := by
        refine Finset.card_le_card_of_injOn f ?_ ?_
        · intro k hk
          have hk' : k ∈ SimpleGraph.cliqueSizes G := hfin.mem_toFinset.mp hk
          simp only [f, dite_eq_left hk', Finset.mem_coe, Finset.mem_powerset]
          exact Finset.sdiff_subset_sdiff (Finset.subset_univ _) (Finset.Subset.refl _)
        · intro k₁ hk₁ k₂ hk₂ heq
          have hk₁' : k₁ ∈ SimpleGraph.cliqueSizes G := hfin.mem_toFinset.mp hk₁
          have hk₂' : k₂ ∈ SimpleGraph.cliqueSizes G := hfin.mem_toFinset.mp hk₂
          simp only [f, dite_eq_left hk₁', dite_eq_left hk₂'] at heq
          have hMeq : hk₁'.choose = hk₂'.choose :=
            maximal_clique_eq_of_sdiff_eq hK_clique hk₁'.choose_spec.1 hk₂'.choose_spec.1 heq
          rw [← hk₁'.choose_spec.2, ← hk₂'.choose_spec.2, hMeq]
      have hs_eq : s = hfin.toFinset.card := Set.ncard_eq_toFinset_card _ hfin
      have hpow_card : (Finset.univ \ K).powerset.card = 2 ^ (n - K.card) := by
        rw [Finset.card_powerset, Finset.card_sdiff]
        simp
      calc s = hfin.toFinset.card := hs_eq
        _ ≤ (Finset.univ \ K).powerset.card := hcard_le
        _ = 2 ^ (n - K.card) := hpow_card
        _ ≤ 2 ^ (n - s) := Nat.pow_le_pow_right (by omega) (by omega)
    have hlog2 : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    by_cases h2s : 2 * s ≤ n
    · have hsq : ((n : ℝ) ^ 2) ≤ (2 : ℝ) ^ (n + 2) := by
        exact_mod_cast nat_sq_le_two_pow_add_two n
      have hlog_le : Real.logb 2 ((n : ℝ) ^ 2) ≤ Real.logb 2 ((2 : ℝ) ^ (n + 2)) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) hsq
      rw [Real.logb_pow, Real.logb_pow, hlog2, mul_one] at hlog_le
      push_cast at hlog_le
      have hs_half : (2 : ℝ) * (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2s
      linarith
    · have hnat : n ≤ 2 ^ (n - s + 1) := by
        calc n ≤ 2 * s := by omega
          _ ≤ 2 * 2 ^ (n - s) := Nat.mul_le_mul_left 2 hs_le_pow
          _ = 2 ^ (n - s + 1) := by rw [pow_succ']
      have hreal : (n : ℝ) ≤ (2 : ℝ) ^ (n - s + 1) := by exact_mod_cast hnat
      have hlog_le : Real.logb 2 (n : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ (n - s + 1)) :=
        Real.logb_le_logb_of_le (by norm_num) hn_pos hreal
      rw [Real.logb_pow, hlog2, mul_one] at hlog_le
      have hcast : ((n - s + 1 : ℕ) : ℝ) = (n : ℝ) - (s : ℝ) + 1 := by
        rw [Nat.cast_add, Nat.cast_sub hs_le_n, Nat.cast_one]
      linarith

end Erdos775
