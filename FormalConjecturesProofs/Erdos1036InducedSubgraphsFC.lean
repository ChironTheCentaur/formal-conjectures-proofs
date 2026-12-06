/-
Copyright 2026 Skyler Niedzielski.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib
public import FormalConjecturesProofs.Erdos1037FC

/-!
# Erdős Problem 1036 — Alon–Hajnal and Erdős–Hajnal Variants

Clean-room proofs of:
- `Erdos1036.erdos_1036.variants.alon_hajnal` (Alon–Hajnal 1991)
- `Erdos1036.erdos_1036.variants.erdos_hajnal` (Erdős–Hajnal 1989b)
-/

@[expose] public section

set_option autoImplicit false

namespace SimpleGraph

/-- A finite graph is `C`-Ramsey if every homogeneous vertex set has at most
`C * log (Fintype.card V)` vertices. The logarithm is natural. -/
def IsCRamsey {V : Type*} [Fintype V] (G : SimpleGraph V) (C : ℝ) : Prop :=
  ∀ s : Finset V, G.IsHomogeneous s →
    (s.card : ℝ) ≤ C * Real.log (Fintype.card V)

end SimpleGraph

open Filter

namespace Erdos1036

/--
`G` contains at least `k` many induced subgraphs which are not pairwise isomorphic, that is,
there is a family of at least `k` many sets of vertices whose induced subgraphs are pairwise
non-isomorphic.
-/
def HasManyNonIsomorphicInducedSubgraphs {V : Type*} (G : SimpleGraph V) (k : ℝ) : Prop :=
  ∃ 𝒮 : Set (Set V), (𝒮.Pairwise fun s t => IsEmpty (G.induce s ≃g G.induce t)) ∧
    k ≤ (𝒮.ncard : ℝ)

/--
Neither `G` nor its complement contains a balanced complete bipartite graph $K_{k,k}$ on more
than `m` vertices as a (not necessarily induced) subgraph. That is, there are no two disjoint
sets of `k` vertices with $2k > m$ such that every pair of vertices from different sets is
adjacent in `G`, or every such pair is non-adjacent in `G`.
-/
def NoLargeBiclique {V : Type*} (G : SimpleGraph V) (m : ℝ) : Prop :=
  ∀ k : ℕ, ((completeBipartiteGraph (Fin k) (Fin k)).IsContained G ∨
    (completeBipartiteGraph (Fin k) (Fin k)).IsContained Gᶜ) → (2 * k : ℝ) ≤ m

/-! ### Section 1: Elementary Analytic Bounds -/

private lemma hasMany_mono {V : Type*} {G : SimpleGraph V} {k₁ k₂ : ℝ}
    (h : HasManyNonIsomorphicInducedSubgraphs G k₂) (hle : k₁ ≤ k₂) :
    HasManyNonIsomorphicInducedSubgraphs G k₁ := by
  rcases h with ⟨𝒮, hpair, hcard⟩
  exact ⟨𝒮, hpair, hle.trans hcard⟩

private lemma quadratic_le_exp {x : ℝ} (hx : 0 ≤ x) : x ^ 2 / 2 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 3
  simp [Finset.sum_range_succ, Nat.factorial] at h
  linarith

private lemma cubic_le_exp {x : ℝ} (hx : 0 ≤ x) : x ^ 3 / 6 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 4
  simp [Finset.sum_range_succ, Nat.factorial] at h
  have hx2 : 0 ≤ x ^ 2 / 2 := by positivity
  linarith

private lemma log_le_div_of_ge {y M : ℝ} (hM : 0 < M) (hy : 2 * M ^ 2 ≤ y) :
    Real.log y ≤ y / M := by
  have hy_pos : 0 < y := by nlinarith
  have hxm : 0 ≤ y / M := by positivity
  have hexp : y ≤ Real.exp (y / M) := by
    have hq := quadratic_le_exp hxm
    have h1 : y ≤ (y / M) ^ 2 / 2 := by
      rw [div_pow, div_div, le_div_iff₀ (by positivity : (0 : ℝ) < M ^ 2 * 2)]
      nlinarith
    exact h1.trans hq
  calc Real.log y ≤ Real.log (Real.exp (y / M)) := Real.log_le_log hy_pos hexp
    _ = y / M := Real.log_exp (y / M)

private lemma log_six_lt_two : Real.log 6 < 2 := by
  have he : (2.7 : ℝ) < Real.exp 1 := by
    have h := Real.exp_one_gt_d9
    linarith
  have h6 : (6 : ℝ) < Real.exp 2 := by
    have hsq : (2.7 : ℝ) ^ 2 < (Real.exp 1) ^ 2 := by nlinarith
    have he2 : (Real.exp 1) ^ 2 = Real.exp 2 := by
      rw [sq, ← Real.exp_add]
      norm_num
    linarith
  calc Real.log 6 < Real.log (Real.exp 2) := Real.log_lt_log (by norm_num) h6
    _ = 2 := Real.log_exp 2

private lemma log_two_ge_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_two_gt_d9
  linarith

private lemma log_two_le_one : Real.log 2 ≤ 1 := by
  have h := Real.log_two_lt_d9
  linarith

private lemma exp_two_gt_five : (5 : ℝ) < Real.exp 2 := by
  have he : (2.7 : ℝ) < Real.exp 1 := by
    have h := Real.exp_one_gt_d9
    linarith
  have he2 : (Real.exp 1) ^ 2 = Real.exp 2 := by
    rw [sq, ← Real.exp_add]
    norm_num
  nlinarith

private lemma eventually_log_ge (B : ℝ) : ∀ᶠ n : ℕ in atTop, B ≤ Real.log (n : ℝ) := by
  filter_upwards [eventually_ge_atTop (Nat.ceil (Real.exp (max B 0)) + 1)] with n hn
  have hle : Real.exp (max B 0) ≤ (n : ℝ) := by
    have h1 : Real.exp (max B 0) ≤ (Nat.ceil (Real.exp (max B 0)) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (Real.exp (max B 0)) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (show Nat.ceil (Real.exp (max B 0)) ≤ n by omega)
    linarith
  calc B ≤ max B 0 := le_max_left _ _
    _ = Real.log (Real.exp (max B 0)) := (Real.log_exp _).symm
    _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos _) hle

/-! ### Section 2: Difference Sets and the Locating-Set Counting Lemma -/

private noncomputable def diffSet {V : Type*} [Fintype V] (G : SimpleGraph V) (u v : V) :
    Finset V :=
  open scoped Classical in
  Finset.univ.filter fun w => ¬ (G.Adj u w ↔ G.Adj v w)

private lemma mem_diffSet {V : Type*} [Fintype V] {G : SimpleGraph V} {u v w : V} :
    w ∈ diffSet G u v ↔ ¬ (G.Adj u w ↔ G.Adj v w) := by
  classical
  simp [diffSet]

private lemma diffSet_self {V : Type*} [Fintype V] (G : SimpleGraph V) (u : V) :
    diffSet G u u = ∅ := by
  ext w
  simp [mem_diffSet]

private lemma diffSet_symm {V : Type*} [Fintype V] (G : SimpleGraph V) (u v : V) :
    diffSet G u v = diffSet G v u := by
  ext w
  simp only [mem_diffSet]
  tauto

private lemma diffSet_triangle {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (x y u : V) :
    diffSet G x y ⊆ diffSet G x u ∪ diffSet G u y := by
  intro w hw
  simp only [Finset.mem_union, mem_diffSet] at hw ⊢
  tauto

private lemma card_diffSet_triangle {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (x y u : V) :
    (diffSet G x y).card ≤ (diffSet G x u).card + (diffSet G u y).card :=
  (Finset.card_le_card (diffSet_triangle G x y u)).trans (Finset.card_union_le _ _)

/--
If `A` and `U'` are disjoint subsets of `Fin n` such that every two distinct vertices in `U'`
have distinct neighborhoods in `A`, then any family `C` of subsets `T₂ ⊆ U'` satisfying
`G[A ∪ T₁] ≃g G[A ∪ T₂]` has cardinality at most `n ^ A.card`.
-/
private lemma card_iso_class_le_of_locating {n : ℕ} (G : SimpleGraph (Fin n))
    (A U' : Finset (Fin n)) (hdisj : Disjoint A U')
    (hloc : ∀ u ∈ U', ∀ v ∈ U', u ≠ v → ∃ a ∈ A, ¬ (G.Adj u a ↔ G.Adj v a))
    (T₁ : Finset (Fin n)) (C : Finset (Finset (Fin n)))
    (hC : ∀ T₂ ∈ C, T₂ ⊆ U' ∧
      Nonempty (G.induce ((A ∪ T₁ : Finset (Fin n)) : Set (Fin n)) ≃g
        G.induce ((A ∪ T₂ : Finset (Fin n)) : Set (Fin n)))) :
    C.card ≤ n ^ A.card := by
  let φ : (T₂ : C) →
      (G.induce ((A ∪ T₁ : Finset (Fin n)) : Set (Fin n)) ≃g
        G.induce ((A ∪ T₂.1 : Finset (Fin n)) : Set (Fin n))) :=
    fun T₂ => Classical.choice (hC T₂.1 T₂.2).2
  let g : C → (A → Fin n) := fun T₂ a =>
    ((φ T₂).symm ⟨a.1, by simp⟩).1
  have hg_inj : Function.Injective g := by
    intro T₂ T₃ hEq
    apply Subtype.ext
    have hT₂U : T₂.1 ⊆ U' := (hC T₂.1 T₂.2).1
    have hT₃U : T₃.1 ⊆ U' := (hC T₃.1 T₃.2).1
    let θ : G.induce ((A ∪ T₂.1 : Finset (Fin n)) : Set (Fin n)) ≃g
        G.induce ((A ∪ T₃.1 : Finset (Fin n)) : Set (Fin n)) :=
      (φ T₂).symm.trans (φ T₃)
    have hfix : ∀ (a : Fin n) (ha : a ∈ A),
        θ ⟨a, by simp [ha]⟩ = ⟨a, by simp [ha]⟩ := by
      intro a ha
      have hga : g T₂ ⟨a, ha⟩ = g T₃ ⟨a, ha⟩ := congrFun hEq ⟨a, ha⟩
      have hsub : (φ T₂).symm ⟨a, by simp [ha]⟩ = (φ T₃).symm ⟨a, by simp [ha]⟩ :=
        Subtype.ext hga
      change (φ T₃) ((φ T₂).symm ⟨a, by simp [ha]⟩) = ⟨a, by simp [ha]⟩
      rw [hsub]
      exact (φ T₃).apply_symm_apply _
    have hfix_symm : ∀ (a : Fin n) (ha : a ∈ A),
        θ.symm ⟨a, by simp [ha]⟩ = ⟨a, by simp [ha]⟩ := by
      intro a ha
      have h1 := hfix a ha
      have h2 := congrArg θ.symm h1
      simpa using h2.symm
    have hsub_aux : ∀ (S₂ S₃ : Finset (Fin n))
        (hS₂ : S₂ ⊆ U') (hS₃ : S₃ ⊆ U')
        (ψ : G.induce ((A ∪ S₂ : Finset (Fin n)) : Set (Fin n)) ≃g
          G.induce ((A ∪ S₃ : Finset (Fin n)) : Set (Fin n)))
        (hψ : ∀ (a : Fin n) (ha : a ∈ A), ψ ⟨a, by simp [ha]⟩ = ⟨a, by simp [ha]⟩),
        S₂ ⊆ S₃ := by
      intro S₂ S₃ hS₂ hS₃ ψ hψ w hw
      let y := ψ ⟨w, by simp [hw]⟩
      have hw_notA : w ∉ A := Finset.disjoint_right.mp hdisj (hS₂ hw)
      have hy_notA : y.1 ∉ A := by
        intro hyA
        have h1 : ψ ⟨y.1, by simp [hyA]⟩ = y := by
          apply Subtype.ext
          exact congrArg Subtype.val (hψ y.1 hyA)
        have h2 : (⟨y.1, by simp [hyA]⟩ : ((A ∪ S₂ : Finset (Fin n)) : Set (Fin n))) =
            ⟨w, by simp [hw]⟩ := ψ.injective h1
        have h3 : y.1 = w := congrArg Subtype.val h2
        exact hw_notA (h3 ▸ hyA)
      have hy_mem : y.1 ∈ S₃ := by
        have hy_union : y.1 ∈ A ∪ S₃ := by simp [y]
        rcases Finset.mem_union.mp hy_union with hyA | hyS₃
        · exact (hy_notA hyA).elim
        · exact hyS₃
      by_cases heq : w = y.1
      · exact heq ▸ hy_mem
      · exfalso
        obtain ⟨a, ha, hadj⟩ := hloc w (hS₂ hw) y.1 (hS₃ hy_mem) heq
        have hiso : (G.induce ((A ∪ S₃ : Finset (Fin n)) : Set (Fin n))).Adj
            (ψ ⟨w, by simp [hw]⟩) (ψ ⟨a, by simp [ha]⟩) ↔
            (G.induce ((A ∪ S₂ : Finset (Fin n)) : Set (Fin n))).Adj
            ⟨w, by simp [hw]⟩ ⟨a, by simp [ha]⟩ := ψ.map_rel_iff
        rw [hψ a ha] at hiso
        change G.Adj y.1 a ↔ G.Adj w a at hiso
        exact hadj hiso.symm
    exact Finset.Subset.antisymm
      (hsub_aux T₂.1 T₃.1 hT₂U hT₃U θ hfix)
      (hsub_aux T₃.1 T₂.1 hT₃U hT₂U θ.symm hfix_symm)
  calc C.card = Fintype.card C := (Fintype.card_coe C).symm
    _ ≤ Fintype.card (A → Fin n) := Fintype.card_le_of_injective g hg_inj
    _ = n ^ A.card := by simp

/--
Locating-Set Counting Lemma: if `A` and `U'` are disjoint and `A` locates all vertices of `U'`,
then `G` has at least `2 ^ U'.card / n ^ A.card` pairwise non-isomorphic induced subgraphs.
-/
private lemma hasMany_of_locating_set {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n))
    (A U' : Finset (Fin n)) (hdisj : Disjoint A U')
    (hloc : ∀ u ∈ U', ∀ v ∈ U', u ≠ v → ∃ a ∈ A, ¬ (G.Adj u a ↔ G.Adj v a)) :
    HasManyNonIsomorphicInducedSubgraphs G (((2 : ℝ) ^ U'.card) / ((n : ℝ) ^ A.card)) := by
  classical
  let P : Finset (Finset (Fin n)) → Prop := fun ℱ =>
    ℱ ⊆ U'.powerset ∧
    ∀ s ∈ ℱ, ∀ t ∈ ℱ, s ≠ t →
      IsEmpty (G.induce ((A ∪ s : Finset (Fin n)) : Set (Fin n)) ≃g
        G.induce ((A ∪ t : Finset (Fin n)) : Set (Fin n)))
  let fam := U'.powerset.powerset.filter P
  have hfam_ne : fam.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
    exact ⟨Finset.empty_subset _, by simp⟩
  obtain ⟨ℱ, hℱ_mem, hℱ_max⟩ := Finset.exists_max_image fam Finset.card hfam_ne
  obtain ⟨hℱ_sub, hℱ_pair⟩ := (Finset.mem_filter.mp hℱ_mem).2
  have hcover : U'.powerset ⊆ ℱ.biUnion (fun S =>
      U'.powerset.filter fun T =>
        Nonempty (G.induce ((A ∪ S : Finset (Fin n)) : Set (Fin n)) ≃g
          G.induce ((A ∪ T : Finset (Fin n)) : Set (Fin n)))) := by
    intro T hT
    by_contra hnot
    have hT_not_mem : T ∉ ℱ := by
      intro hTF
      apply hnot
      exact Finset.mem_biUnion.mpr ⟨T, hTF, Finset.mem_filter.mpr ⟨hT, ⟨SimpleGraph.Iso.refl⟩⟩⟩
    have hT_disj_iso : ∀ S ∈ ℱ,
        IsEmpty (G.induce ((A ∪ S : Finset (Fin n)) : Set (Fin n)) ≃g
          G.induce ((A ∪ T : Finset (Fin n)) : Set (Fin n))) := by
      intro S hSF
      by_contra hne
      rw [not_isEmpty_iff] at hne
      apply hnot
      exact Finset.mem_biUnion.mpr ⟨S, hSF, Finset.mem_filter.mpr ⟨hT, hne⟩⟩
    have hins_mem : insert T ℱ ∈ fam := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_, ?_⟩
      · exact Finset.insert_subset hT hℱ_sub
      · exact Finset.insert_subset hT hℱ_sub
      · intro s hs t ht hst
        rcases Finset.mem_insert.mp hs with rfl | hsF <;>
        rcases Finset.mem_insert.mp ht with rfl | htF
        · exact (hst rfl).elim
        · exact ⟨fun e => (hT_disj_iso t htF).false e.symm⟩
        · exact hT_disj_iso s hsF
        · exact hℱ_pair s hsF t htF hst
    have hle := hℱ_max (insert T ℱ) hins_mem
    rw [Finset.card_insert_of_notMem hT_not_mem] at hle
    omega
  have hcard_pow : 2 ^ U'.card ≤ ℱ.card * n ^ A.card := by
    calc 2 ^ U'.card = U'.powerset.card := (Finset.card_powerset U').symm
      _ ≤ (ℱ.biUnion (fun S =>
          U'.powerset.filter fun T =>
            Nonempty (G.induce ((A ∪ S : Finset (Fin n)) : Set (Fin n)) ≃g
              G.induce ((A ∪ T : Finset (Fin n)) : Set (Fin n))))).card :=
        Finset.card_le_card hcover
      _ ≤ ∑ S ∈ ℱ, (U'.powerset.filter fun T =>
            Nonempty (G.induce ((A ∪ S : Finset (Fin n)) : Set (Fin n)) ≃g
              G.induce ((A ∪ T : Finset (Fin n)) : Set (Fin n)))).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _S ∈ ℱ, n ^ A.card := by
        apply Finset.sum_le_sum
        intro S _
        refine card_iso_class_le_of_locating G A U' hdisj hloc S _ ?_
        intro T₂ hT₂
        have hf := Finset.mem_filter.mp hT₂
        exact ⟨Finset.mem_powerset.mp hf.1, hf.2⟩
      _ = ℱ.card * n ^ A.card := by simp
  let f : Finset (Fin n) → Set (Fin n) := fun S => ((A ∪ S : Finset (Fin n)) : Set (Fin n))
  have hf_inj : Set.InjOn f (ℱ : Set (Finset (Fin n))) := by
    intro s hs t ht hst
    have hsU : s ⊆ U' := Finset.mem_powerset.mp (hℱ_sub hs)
    have htU : t ⊆ U' := Finset.mem_powerset.mp (hℱ_sub ht)
    have hfin : A ∪ s = A ∪ t := Finset.coe_injective hst
    ext x
    constructor
    · intro hxs
      have hx_notA : x ∉ A := Finset.disjoint_right.mp hdisj (hsU hxs)
      have hx_mem : x ∈ A ∪ t := hfin ▸ Finset.mem_union_right A hxs
      exact (Finset.mem_union.mp hx_mem).resolve_left hx_notA
    · intro hxt
      have hx_notA : x ∉ A := Finset.disjoint_right.mp hdisj (htU hxt)
      have hx_mem : x ∈ A ∪ s := hfin.symm ▸ Finset.mem_union_right A hxt
      exact (Finset.mem_union.mp hx_mem).resolve_left hx_notA
  refine ⟨f '' (ℱ : Set (Finset (Fin n))), ?_, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ hne
    have hst : s ≠ t := fun h => hne (congrArg f h)
    exact hℱ_pair s hs t ht hst
  · have hncard : (f '' (ℱ : Set (Finset (Fin n)))).ncard = ℱ.card := by
      rw [hf_inj.ncard_image, Set.ncard_coe_finset]
    rw [hncard]
    have hden_pos : (0 : ℝ) < (n : ℝ) ^ A.card := by
      have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      positivity
    rw [div_le_iff₀ hden_pos]
    exact_mod_cast hcard_pow

/-! ### Section 3: Greedy Hitting Set Lemma -/

private lemma exists_greedy_hitting_step {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n))
    (ε : ℝ) (P : Finset (Fin n × Fin n))
    (hsep : ∀ p ∈ P, ε * (n : ℝ) ≤ ((diffSet G p.1 p.2).card : ℝ)) :
    ∃ w : Fin n,
      ((P.filter fun p => w ∉ diffSet G p.1 p.2).card : ℝ) ≤ Real.exp (-ε) * (P.card : ℝ) := by
  classical
  have hsum : (P.card : ℝ) * (ε * (n : ℝ)) ≤
      ∑ w : Fin n, ((P.filter fun p => w ∈ diffSet G p.1 p.2).card : ℝ) := by
    have h1 : (P.card : ℝ) * (ε * (n : ℝ)) ≤ ∑ p ∈ P, ((diffSet G p.1 p.2).card : ℝ) := by
      calc (P.card : ℝ) * (ε * (n : ℝ)) = ∑ _p ∈ P, (ε * (n : ℝ)) := by simp
        _ ≤ ∑ p ∈ P, ((diffSet G p.1 p.2).card : ℝ) := Finset.sum_le_sum hsep
    have hswap : ∑ p ∈ P, (diffSet G p.1 p.2).card =
        ∑ w : Fin n, (P.filter fun p => w ∈ diffSet G p.1 p.2).card := by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      simp [Finset.sum_ite_mem, Finset.univ_inter]
    have hswapR : (∑ p ∈ P, ((diffSet G p.1 p.2).card : ℝ)) =
        ∑ w : Fin n, ((P.filter fun p => w ∈ diffSet G p.1 p.2).card : ℝ) := by
      exact_mod_cast hswap
    linarith
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨w, _, hw_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n))
    (fun w => (P.filter fun p => w ∈ diffSet G p.1 p.2).card) hne
  have hhit : ε * (P.card : ℝ) ≤ ((P.filter fun p => w ∈ diffSet G p.1 p.2).card : ℝ) := by
    have hle : ∑ x : Fin n, ((P.filter fun p => x ∈ diffSet G p.1 p.2).card : ℝ) ≤
        (n : ℝ) * ((P.filter fun p => w ∈ diffSet G p.1 p.2).card : ℝ) := by
      calc ∑ x : Fin n, ((P.filter fun p => x ∈ diffSet G p.1 p.2).card : ℝ)
          ≤ ∑ _x : Fin n, ((P.filter fun p => w ∈ diffSet G p.1 p.2).card : ℝ) := by
            apply Finset.sum_le_sum
            intro x _
            exact_mod_cast hw_max x (Finset.mem_univ x)
        _ = (n : ℝ) * ((P.filter fun p => w ∈ diffSet G p.1 p.2).card : ℝ) := by simp
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hpart : (P.filter fun p => w ∈ diffSet G p.1 p.2).card +
      (P.filter fun p => w ∉ diffSet G p.1 p.2).card = P.card :=
    Finset.card_filter_add_card_filter_not _
  have hpartR : ((P.filter fun p => w ∈ diffSet G p.1 p.2).card : ℝ) +
      ((P.filter fun p => w ∉ diffSet G p.1 p.2).card : ℝ) = (P.card : ℝ) := by
    exact_mod_cast hpart
  have h1m : 1 - ε ≤ Real.exp (-ε) := by
    have h := Real.add_one_le_exp (-ε)
    linarith
  have hP0 : (0 : ℝ) ≤ (P.card : ℝ) := Nat.cast_nonneg _
  refine ⟨w, ?_⟩
  calc ((P.filter fun p => w ∉ diffSet G p.1 p.2).card : ℝ)
      = (P.card : ℝ) - ((P.filter fun p => w ∈ diffSet G p.1 p.2).card : ℝ) := by linarith
    _ ≤ (1 - ε) * (P.card : ℝ) := by nlinarith
    _ ≤ Real.exp (-ε) * (P.card : ℝ) := mul_le_mul_of_nonneg_right h1m hP0

private lemma exists_greedy_hitting_iter {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n))
    (ε : ℝ) (P₀ : Finset (Fin n × Fin n))
    (hsep : ∀ p ∈ P₀, ε * (n : ℝ) ≤ ((diffSet G p.1 p.2).card : ℝ)) :
    ∀ k : ℕ, ∃ A : Finset (Fin n), A.card ≤ k ∧
      ((P₀.filter fun p => ∀ a ∈ A, a ∉ diffSet G p.1 p.2).card : ℝ) ≤
        Real.exp (-(k : ℝ) * ε) * (P₀.card : ℝ) := by
  classical
  intro k
  induction k with
  | zero =>
    refine ⟨∅, le_rfl, ?_⟩
    simp
  | succ k ih =>
    obtain ⟨A, hA_card, hA_rem⟩ := ih
    set P := P₀.filter fun p => ∀ a ∈ A, a ∉ diffSet G p.1 p.2
    have hP_sep : ∀ p ∈ P, ε * (n : ℝ) ≤ ((diffSet G p.1 p.2).card : ℝ) :=
      fun p hp => hsep p (Finset.mem_filter.mp hp).1
    obtain ⟨w, hw⟩ := exists_greedy_hitting_step hn G ε P hP_sep
    refine ⟨insert w A, ?_, ?_⟩
    · exact (Finset.card_insert_le w A).trans (Nat.succ_le_succ hA_card)
    · have hfilt : (P₀.filter fun p => ∀ a ∈ insert w A, a ∉ diffSet G p.1 p.2) =
          P.filter fun p => w ∉ diffSet G p.1 p.2 := by
        ext p
        simp only [P, Finset.mem_filter, Finset.mem_insert, forall_eq_or_imp]
        tauto
      rw [hfilt]
      calc ((P.filter fun p => w ∉ diffSet G p.1 p.2).card : ℝ)
          ≤ Real.exp (-ε) * (P.card : ℝ) := hw
        _ ≤ Real.exp (-ε) * (Real.exp (-(k : ℝ) * ε) * (P₀.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hA_rem (Real.exp_pos _).le
        _ = Real.exp (-((k + 1 : ℕ) : ℝ) * ε) * (P₀.card : ℝ) := by
          rw [← mul_assoc, ← Real.exp_add]
          congr 2
          push_cast
          ring

private lemma exists_locating_set {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n))
    (U : Finset (Fin n)) (ε : ℝ) (hε : 0 < ε)
    (hsep : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → ε * (n : ℝ) ≤ ((diffSet G u v).card : ℝ)) :
    ∃ A : Finset (Fin n),
      (A.card : ℝ) ≤ 2 * Real.log (n : ℝ) / ε + 1 ∧
      ∀ u ∈ U, ∀ v ∈ U, u ≠ v → ∃ a ∈ A, ¬ (G.Adj u a ↔ G.Adj v a) := by
  classical
  set P₀ : Finset (Fin n × Fin n) := (U ×ˢ U).filter fun p => p.1 ≠ p.2
  have hP₀_sep : ∀ p ∈ P₀, ε * (n : ℝ) ≤ ((diffSet G p.1 p.2).card : ℝ) := by
    intro p hp
    simp only [P₀, Finset.mem_filter, Finset.mem_product] at hp
    exact hsep p.1 hp.1.1 p.2 hp.1.2 hp.2
  have hP₀_card : (P₀.card : ℝ) ≤ (n : ℝ) ^ 2 := by
    have h1 : P₀.card ≤ (U ×ˢ U).card := Finset.card_filter_le _ _
    have hUle : U.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ U
    have h2 : (U ×ˢ U).card ≤ n * n := by
      rw [Finset.card_product]
      exact Nat.mul_le_mul hUle hUle
    have h3 : P₀.card ≤ n ^ 2 := by simpa [sq] using h1.trans h2
    exact_mod_cast h3
  set k : ℕ := Nat.floor (2 * Real.log (n : ℝ) / ε) + 1
  obtain ⟨A, hA_card, hA_rem⟩ := exists_greedy_hitting_iter hn G ε P₀ hP₀_sep k
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hk_le : (k : ℝ) ≤ 2 * Real.log (n : ℝ) / ε + 1 := by
    have hfl : (Nat.floor (2 * Real.log (n : ℝ) / ε) : ℝ) ≤ 2 * Real.log (n : ℝ) / ε :=
      Nat.floor_le (by positivity)
    push_cast [k]
    linarith
  have hk_gt : 2 * Real.log (n : ℝ) / ε < (k : ℝ) := by
    simpa [k] using Nat.lt_floor_add_one (2 * Real.log (n : ℝ) / ε)
  have hrem_lt_one : ((P₀.filter fun p => ∀ a ∈ A, a ∉ diffSet G p.1 p.2).card : ℝ) < 1 := by
    have hexp_lt : Real.exp (-(k : ℝ) * ε) * (n : ℝ) ^ 2 < 1 := by
      have hmul : 2 * Real.log (n : ℝ) < (k : ℝ) * ε := (div_lt_iff₀ hε).mp hk_gt
      have h1 : Real.exp (-(k : ℝ) * ε) < Real.exp (-(2 * Real.log (n : ℝ))) :=
        Real.exp_lt_exp.mpr (by linarith)
      have h2 : Real.exp (-(2 * Real.log (n : ℝ))) * (n : ℝ) ^ 2 = 1 := by
        have hsq : (n : ℝ) ^ 2 = Real.exp (2 * Real.log (n : ℝ)) := by
          rw [show (2 : ℝ) * Real.log (n : ℝ) = ((2 : ℕ) : ℝ) * Real.log (n : ℝ) by norm_num,
            Real.exp_nat_mul, Real.exp_log hn_pos]
        rw [hsq, ← Real.exp_add]
        simp
      have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
      calc Real.exp (-(k : ℝ) * ε) * (n : ℝ) ^ 2
          < Real.exp (-(2 * Real.log (n : ℝ))) * (n : ℝ) ^ 2 :=
            mul_lt_mul_of_pos_right h1 hn2_pos
        _ = 1 := h2
    calc ((P₀.filter fun p => ∀ a ∈ A, a ∉ diffSet G p.1 p.2).card : ℝ)
        ≤ Real.exp (-(k : ℝ) * ε) * (P₀.card : ℝ) := hA_rem
      _ ≤ Real.exp (-(k : ℝ) * ε) * (n : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hP₀_card (Real.exp_pos _).le
      _ < 1 := hexp_lt
  have hrem_zero : (P₀.filter fun p => ∀ a ∈ A, a ∉ diffSet G p.1 p.2).card = 0 := by
    have : (P₀.filter fun p => ∀ a ∈ A, a ∉ diffSet G p.1 p.2).card < 1 := by
      exact_mod_cast hrem_lt_one
    omega
  refine ⟨A, (Nat.cast_le.mpr hA_card).trans hk_le, ?_⟩
  intro u hu v hv huv
  have hmem : (u, v) ∈ P₀ := by simp [P₀, hu, hv, huv]
  have hnot : (u, v) ∉ P₀.filter fun p => ∀ a ∈ A, a ∉ diffSet G p.1 p.2 := by
    rw [Finset.card_eq_zero.mp hrem_zero]
    simp
  simp only [Finset.mem_filter, hmem, true_and, not_forall, not_not] at hnot
  rcases hnot with ⟨a, ha, hdiff⟩
  exact ⟨a, ha, mem_diffSet.mp hdiff⟩

/-! ### Section 4: Separated Set or Disjoint Blocks, and Dirty-Pair Counting -/

private lemma exists_disjoint_blocks_of_finset {α : Type*} [DecidableEq α]
    (d : ℕ) (hd : 1 ≤ d) :
    ∀ (S : Finset α),
      ∃ ℬ : Finset (Finset α),
        ℬ.card = S.card / d ∧
        (∀ B ∈ ℬ, B ⊆ S ∧ B.card = d) ∧
        (ℬ : Set (Finset α)).PairwiseDisjoint id := by
  intro S
  induction hN : S.card using Nat.strong_induction_on generalizing S with
  | h N ih =>
    by_cases hlt : N < d
    · refine ⟨∅, ?_, by simp, by simp⟩
      rw [Finset.card_empty, Nat.div_eq_of_lt hlt]
    · push Not at hlt
      have hdS : d ≤ S.card := hN ▸ hlt
      obtain ⟨B, hBS, hBcard⟩ := Finset.exists_subset_card_eq hdS
      have hcard_sdiff : (S \ B).card = N - d := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hBS, hN, hBcard]
      have hlt_sub : N - d < N := by omega
      obtain ⟨ℬ', hℬ'_card, hℬ'_prop, hℬ'_disj⟩ := ih (N - d) hlt_sub (S \ B) hcard_sdiff
      have hB_not_mem : B ∉ ℬ' := by
        intro hBm
        have hBsub := (hℬ'_prop B hBm).1
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
        exact (Finset.mem_sdiff.mp (hBsub hx)).2 hx
      refine ⟨insert B ℬ', ?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hB_not_mem, hℬ'_card]
        rw [Nat.div_eq_sub_div (by omega : 0 < d) hlt]
      · intro C hC
        rcases Finset.mem_insert.mp hC with rfl | hC'
        · exact ⟨hBS, hBcard⟩
        · exact ⟨(hℬ'_prop C hC').1.trans Finset.sdiff_subset, (hℬ'_prop C hC').2⟩
      · rw [Finset.coe_insert]
        refine Set.PairwiseDisjoint.insert hℬ'_disj ?_
        intro C hC _
        exact Finset.disjoint_of_subset_right (hℬ'_prop C hC).1 Finset.sdiff_disjoint.symm

private lemma exists_separated_or_blocks {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n))
    (d : ℕ) (hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    (∃ U : Finset (Fin n),
      (n : ℝ) ≤ 2 * (d : ℝ) * (U.card : ℝ) ∧
      ∀ u ∈ U, ∀ v ∈ U, u ≠ v → ε * (n : ℝ) ≤ ((diffSet G u v).card : ℝ)) ∨
    (∃ (m : ℕ) (B : Fin m → Finset (Fin n)),
      (n : ℝ) ≤ 2 * (d : ℝ) * (m : ℝ) ∧
      (∀ i, (B i).card = d) ∧
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
      (∀ i, ∀ x ∈ B i, ∀ y ∈ B i, ((diffSet G x y).card : ℝ) < 2 * ε * (n : ℝ))) := by
  classical
  let IsSep : Finset (Fin n) → Prop := fun U =>
    ∀ u ∈ U, ∀ v ∈ U, u ≠ v → ε * (n : ℝ) ≤ ((diffSet G u v).card : ℝ)
  let fam := (Finset.univ : Finset (Fin n)).powerset.filter IsSep
  have hfam_ne : fam.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨by simp, by simp [IsSep]⟩⟩
  obtain ⟨U, hU_mem, hU_max⟩ := Finset.exists_max_image fam Finset.card hfam_ne
  have hU_sep : IsSep U := (Finset.mem_filter.mp hU_mem).2
  by_cases hbig : (n : ℝ) ≤ 2 * (d : ℝ) * (U.card : ℝ)
  · exact Or.inl ⟨U, hbig, hU_sep⟩
  · right
    push Not at hbig
    have hclose : ∀ v : Fin n, ∃ u ∈ U, ((diffSet G u v).card : ℝ) < ε * (n : ℝ) := by
      intro v
      by_cases hv : v ∈ U
      · refine ⟨v, hv, ?_⟩
        rw [diffSet_self, Finset.card_empty, Nat.cast_zero]
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        positivity
      · by_contra hfar
        push Not at hfar
        have hins_sep : IsSep (insert v U) := by
          intro x hx y hy hxy
          rcases Finset.mem_insert.mp hx with rfl | hxU <;>
          rcases Finset.mem_insert.mp hy with rfl | hyU
          · exact (hxy rfl).elim
          · rw [diffSet_symm]
            exact hfar y hyU
          · exact hfar x hxU
          · exact hU_sep x hxU y hyU hxy
        have hins_mem : insert v U ∈ fam :=
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hins_sep⟩
        have hle := hU_max (insert v U) hins_mem
        rw [Finset.card_insert_of_notMem hv] at hle
        omega
    let f : Fin n → Fin n := fun v => Classical.choose (hclose v)
    have hf_mem : ∀ v, f v ∈ U := fun v => (Classical.choose_spec (hclose v)).1
    have hf_dist : ∀ v, ((diffSet G (f v) v).card : ℝ) < ε * (n : ℝ) :=
      fun v => (Classical.choose_spec (hclose v)).2
    let C : Fin n → Finset (Fin n) := fun u => Finset.univ.filter fun v => f v = u
    have hC_disj : ∀ u₁ u₂, u₁ ≠ u₂ → Disjoint (C u₁) (C u₂) := by
      intro u₁ u₂ hne
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      exact hne ((Finset.mem_filter.mp hv₁).2.symm.trans (Finset.mem_filter.mp hv₂).2)
    have hC_sum : ∑ u ∈ U, (C u).card = n := by
      have hbi : U.biUnion C = Finset.univ := by
        ext v
        simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true, C, Finset.mem_filter, true_and]
        exact ⟨f v, hf_mem v, rfl⟩
      rw [← Finset.card_biUnion (fun u₁ _ u₂ _ h => hC_disj u₁ u₂ h), hbi, Finset.card_univ,
        Fintype.card_fin]
    let ℬ : Fin n → Finset (Finset (Fin n)) :=
      fun u => Classical.choose (exists_disjoint_blocks_of_finset d hd (C u))
    have hℬ_spec : ∀ u, (ℬ u).card = (C u).card / d ∧
        (∀ B ∈ ℬ u, B ⊆ C u ∧ B.card = d) ∧
        ((ℬ u : Set (Finset (Fin n))).PairwiseDisjoint id) :=
      fun u => Classical.choose_spec (exists_disjoint_blocks_of_finset d hd (C u))
    let allB : Finset (Finset (Fin n)) := U.biUnion ℬ
    have hℬ_disj : (U : Set (Fin n)).PairwiseDisjoint ℬ := by
      intro u₁ _ u₂ _ hne
      change Disjoint (ℬ u₁) (ℬ u₂)
      rw [Finset.disjoint_left]
      intro B hB₁ hB₂
      have hB_card : B.card = d := (hℬ_spec u₁).2.1 B hB₁ |>.2
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
      have hx₁ : x ∈ C u₁ := (hℬ_spec u₁).2.1 B hB₁ |>.1 hx
      have hx₂ : x ∈ C u₂ := (hℬ_spec u₂).2.1 B hB₂ |>.1 hx
      exact Finset.disjoint_left.mp (hC_disj u₁ u₂ hne) hx₁ hx₂
    have hallB_card : allB.card = ∑ u ∈ U, (C u).card / d := by
      rw [Finset.card_biUnion hℬ_disj]
      apply Finset.sum_congr rfl
      intro u _
      exact (hℬ_spec u).1
    have hm_bound : (n : ℝ) ≤ 2 * (d : ℝ) * (allB.card : ℝ) := by
      have hdiv_sum : n ≤ d * allB.card + d * U.card := by
        calc n = ∑ u ∈ U, (C u).card := hC_sum.symm
          _ ≤ ∑ u ∈ U, (d * ((C u).card / d) + d) := by
            apply Finset.sum_le_sum
            intro u _
            have hdm := Nat.div_add_mod (C u).card d
            have hmod : (C u).card % d < d := Nat.mod_lt _ (by omega)
            omega
          _ = ∑ u ∈ U, d * ((C u).card / d) + ∑ _u ∈ U, d := Finset.sum_add_distrib
          _ = d * allB.card + d * U.card := by
            rw [hallB_card, Finset.mul_sum, Finset.sum_const, smul_eq_mul, mul_comm U.card d]
      have hdivR : (n : ℝ) ≤ (d : ℝ) * (allB.card : ℝ) + (d : ℝ) * (U.card : ℝ) := by
        exact_mod_cast hdiv_sum
      linarith
    let e : Fin allB.card ≃ allB := (Fintype.equivFinOfCardEq (Fintype.card_coe allB)).symm
    refine ⟨allB.card, fun i => (e i).1, hm_bound, ?_, ?_, ?_⟩
    · intro i
      obtain ⟨u, _, hBi⟩ := Finset.mem_biUnion.mp (e i).2
      exact (hℬ_spec u).2.1 (e i).1 hBi |>.2
    · intro i j hij
      have hneB : (e i).1 ≠ (e j).1 := fun h => hij (e.injective (Subtype.ext h))
      obtain ⟨u₁, _, hBi⟩ := Finset.mem_biUnion.mp (e i).2
      obtain ⟨u₂, _, hBj⟩ := Finset.mem_biUnion.mp (e j).2
      by_cases hu : u₁ = u₂
      · subst hu
        exact (hℬ_spec u₁).2.2 hBi hBj hneB
      · exact (hC_disj u₁ u₂ hu).mono ((hℬ_spec u₁).2.1 _ hBi).1 ((hℬ_spec u₂).2.1 _ hBj).1
    · intro i x hx y hy
      obtain ⟨u, _, hBi⟩ := Finset.mem_biUnion.mp (e i).2
      have hsub : (e i).1 ⊆ C u := ((hℬ_spec u).2.1 _ hBi).1
      have hfx : f x = u := (Finset.mem_filter.mp (hsub hx)).2
      have hfy : f y = u := (Finset.mem_filter.mp (hsub hy)).2
      have htri : ((diffSet G x y).card : ℝ) ≤
          ((diffSet G x u).card : ℝ) + ((diffSet G u y).card : ℝ) := by
        exact_mod_cast card_diffSet_triangle G x y u
      have hx_d : ((diffSet G x u).card : ℝ) < ε * (n : ℝ) := by
        rw [diffSet_symm, ← hfx]
        exact hf_dist x
      have hy_d : ((diffSet G u y).card : ℝ) < ε * (n : ℝ) := by
        rw [← hfy]
        exact hf_dist y
      linarith

/--
Dirty-Pair Counting Lemma: given `m` pairwise disjoint blocks `B i` of size `r`, each with a
center `x i ∈ B i` such that `|diffSet G a (x i)| < 2 * ε * n` for all `a ∈ B i`, any set `D`
of ordered pairs `(i, j)` with `i ≠ j` where `(B i, B j)` is not homogeneous with adjacency
matching `G.Adj (x i) (x j)` has cardinality at most `4 * m * r * ε * n`.
-/
private lemma dirty_pairs_bound {n m r : ℕ} (G : SimpleGraph (Fin n))
    (B : Fin m → Finset (Fin n)) (x : Fin m → Fin n) (ε : ℝ)
    (hcard : ∀ i, (B i).card = r)
    (hx : ∀ i, x i ∈ B i)
    (hdisj : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (hdiam : ∀ i, ∀ a ∈ B i, ((diffSet G a (x i)).card : ℝ) < 2 * ε * (n : ℝ))
    (D : Finset (Fin m × Fin m))
    (hD : ∀ p ∈ D, p.1 ≠ p.2 ∧
      ¬ (∀ a ∈ B p.1, ∀ b ∈ B p.2, G.Adj a b ↔ G.Adj (x p.1) (x p.2))) :
    (D.card : ℝ) ≤ 4 * (m : ℝ) * (r : ℝ) * ε * (n : ℝ) := by
  classical
  set D₁ := Finset.univ.filter fun p : Fin m × Fin m =>
    ∃ a ∈ B p.1, ∃ b ∈ B p.2, b ∈ diffSet G a (x p.1)
  set D₂ := Finset.univ.filter fun p : Fin m × Fin m =>
    ∃ b ∈ B p.2, x p.1 ∈ diffSet G b (x p.2)
  have hD_sub : D ⊆ D₁ ∪ D₂ := by
    intro p hp
    have hnot := (hD p hp).2
    push Not at hnot
    rcases hnot with ⟨a, ha, b, hb, hneq⟩
    simp only [Finset.mem_union, D₁, D₂, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h1 : b ∈ diffSet G a (x p.1)
    · exact Or.inl ⟨a, ha, b, hb, h1⟩
    · right
      refine ⟨b, hb, ?_⟩
      rw [mem_diffSet] at h1 ⊢
      push Not at h1
      intro h2
      have hsym1 : G.Adj (x p.1) b ↔ G.Adj b (x p.1) := G.adj_comm _ _
      have hsym2 : G.Adj (x p.2) (x p.1) ↔ G.Adj (x p.1) (x p.2) := G.adj_comm _ _
      tauto
  let T : Finset (Σ i : Fin m, Fin n × Fin n) :=
    Finset.univ.biUnion fun i =>
      ((B i).biUnion fun a => (diffSet G a (x i)).image fun b => (a, b)).map
        ⟨fun ab => ⟨i, ab⟩, fun _ _ h => by cases h; rfl⟩
  have hT_card : (T.card : ℝ) ≤ (m : ℝ) * (r : ℝ) * (2 * ε * (n : ℝ)) := by
    have h1 : T.card ≤ ∑ i : Fin m, ∑ a ∈ B i, (diffSet G a (x i)).card := by
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => ?_)
      rw [Finset.card_map]
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun a _ => ?_)
      exact Finset.card_image_le
    have h1R : (T.card : ℝ) ≤ ∑ i : Fin m, ∑ a ∈ B i, ((diffSet G a (x i)).card : ℝ) := by
      exact_mod_cast h1
    calc (T.card : ℝ)
        ≤ ∑ i : Fin m, ∑ a ∈ B i, ((diffSet G a (x i)).card : ℝ) := h1R
      _ ≤ ∑ i : Fin m, ∑ _a ∈ B i, (2 * ε * (n : ℝ)) := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro a ha
        exact (hdiam i a ha).le
      _ = (m : ℝ) * (r : ℝ) * (2 * ε * (n : ℝ)) := by
        simp [hcard, mul_assoc]
  have hD₁_le : D₁.card ≤ T.card := by
    have hD₁_ex : ∀ p ∈ D₁, ∃ a ∈ B p.1, ∃ b ∈ B p.2, b ∈ diffSet G a (x p.1) :=
      fun p hp => (Finset.mem_filter.mp hp).2
    let f₁ : D₁ → T := fun p =>
      let ha := Classical.choose_spec (hD₁_ex p.1 p.2)
      let a := Classical.choose (hD₁_ex p.1 p.2)
      let hb := Classical.choose_spec ha.2
      let b := Classical.choose ha.2
      ⟨⟨p.1.1, (a, b)⟩, by
        simp only [T, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_image]
        exact ⟨p.1.1, (a, b), ⟨a, ha.1, b, hb.2, rfl⟩, rfl⟩⟩
    have hf₁_inj : Function.Injective f₁ := by
      intro p q hEq
      have hval := congrArg Subtype.val hEq
      have h1 : p.1.1 = q.1.1 := congrArg Sigma.fst hval
      have hpair : (Classical.choose (hD₁_ex p.1 p.2),
          Classical.choose (Classical.choose_spec (hD₁_ex p.1 p.2)).2) =
          (Classical.choose (hD₁_ex q.1 q.2),
          Classical.choose (Classical.choose_spec (hD₁_ex q.1 q.2)).2) := by
        have := congrArg Sigma.snd hval
        exact eq_of_heq (by simpa [f₁] using this)
      have hb_eq : Classical.choose (Classical.choose_spec (hD₁_ex p.1 p.2)).2 =
          Classical.choose (Classical.choose_spec (hD₁_ex q.1 q.2)).2 :=
        congrArg Prod.snd hpair
      have hbp : Classical.choose (Classical.choose_spec (hD₁_ex p.1 p.2)).2 ∈ B p.1.2 :=
        (Classical.choose_spec (Classical.choose_spec (hD₁_ex p.1 p.2)).2).1
      have hbq : Classical.choose (Classical.choose_spec (hD₁_ex q.1 q.2)).2 ∈ B q.1.2 :=
        (Classical.choose_spec (Classical.choose_spec (hD₁_ex q.1 q.2)).2).1
      have h2 : p.1.2 = q.1.2 := by
        by_contra hne
        exact Finset.disjoint_left.mp (hdisj p.1.2 q.1.2 hne) hbp (hb_eq ▸ hbq)
      exact Subtype.ext (Prod.ext h1 h2)
    calc D₁.card = Fintype.card D₁ := (Fintype.card_coe D₁).symm
      _ ≤ Fintype.card T := Fintype.card_le_of_injective f₁ hf₁_inj
      _ = T.card := Fintype.card_coe T
  have hD₂_le : D₂.card ≤ T.card := by
    have hD₂_ex : ∀ p ∈ D₂, ∃ b ∈ B p.2, x p.1 ∈ diffSet G b (x p.2) :=
      fun p hp => (Finset.mem_filter.mp hp).2
    let f₂ : D₂ → T := fun p =>
      let hb := Classical.choose_spec (hD₂_ex p.1 p.2)
      let b := Classical.choose (hD₂_ex p.1 p.2)
      ⟨⟨p.1.2, (b, x p.1.1)⟩, by
        simp only [T, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_image]
        exact ⟨p.1.2, (b, x p.1.1), ⟨b, hb.1, x p.1.1, hb.2, rfl⟩, rfl⟩⟩
    have hf₂_inj : Function.Injective f₂ := by
      intro p q hEq
      have hval := congrArg Subtype.val hEq
      have h2 : p.1.2 = q.1.2 := congrArg Sigma.fst hval
      have hpair : (Classical.choose (hD₂_ex p.1 p.2), x p.1.1) =
          (Classical.choose (hD₂_ex q.1 q.2), x q.1.1) := by
        have := congrArg Sigma.snd hval
        exact eq_of_heq (by simpa [f₂] using this)
      have hx_eq : x p.1.1 = x q.1.1 := congrArg Prod.snd hpair
      have h1 : p.1.1 = q.1.1 := by
        by_contra hne
        exact Finset.disjoint_left.mp (hdisj p.1.1 q.1.1 hne) (hx p.1.1) (hx_eq ▸ hx q.1.1)
      exact Subtype.ext (Prod.ext h1 h2)
    calc D₂.card = Fintype.card D₂ := (Fintype.card_coe D₂).symm
      _ ≤ Fintype.card T := Fintype.card_le_of_injective f₂ hf₂_inj
      _ = T.card := Fintype.card_coe T
  have hD_card : D.card ≤ 2 * T.card := by
    have h1 := (Finset.card_le_card hD_sub).trans (Finset.card_union_le D₁ D₂)
    omega
  have hDR : (D.card : ℝ) ≤ 2 * (T.card : ℝ) := by exact_mod_cast hD_card
  linarith

private lemma sum_degree_eq_card_adj_pairs {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj] :
    ∑ i : Fin m, H.degree i =
      ((Finset.univ : Finset (Fin m × Fin m)).filter fun p => H.Adj p.1 p.2).card := by
  have h1 : ∀ i : Fin m, H.degree i =
      ((Finset.univ : Finset (Fin m)).filter fun j => H.Adj i j).card := by
    intro i
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext j
    simp [H.mem_neighborFinset]
  simp_rw [h1, Finset.card_filter]
  rw [← Finset.sum_product']
  rfl

/-! ### Section 5: Kővári–Sós–Turán and Erdős–Hajnal (1989b) -/

private lemma choose_ratio_lower_bound {m a s : ℕ} (_ha : a ≤ m) (hs : s ≤ a) :
    ((a - s : ℕ) : ℝ) ^ s * (Nat.choose m s : ℝ) ≤ (m : ℝ) ^ s * (Nat.choose a s : ℝ) := by
  have hnat : (a - s) ^ s * Nat.choose m s ≤ m ^ s * Nat.choose a s := by
    have hdesc : ∀ k : ℕ, k ≤ s →
        (a - s) ^ k * Nat.descFactorial m k ≤ m ^ k * Nat.descFactorial a k := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have hk' : k ≤ s := Nat.le_of_succ_le hk
        have hstep := ih hk'
        rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
        have hmul_step : (a - s) * (m - k) ≤ (a - k) * m := by
          have h1 : a - s ≤ a - k := by omega
          have h2 : m - k ≤ m := Nat.sub_le m k
          exact Nat.mul_le_mul h1 h2
        calc (a - s) ^ k * (a - s) * ((m - k) * Nat.descFactorial m k)
            = ((a - s) ^ k * Nat.descFactorial m k) * ((a - s) * (m - k)) := by ring
          _ ≤ (m ^ k * Nat.descFactorial a k) * ((a - k) * m) :=
            Nat.mul_le_mul hstep hmul_step
          _ = m ^ k * m * ((a - k) * Nat.descFactorial a k) := by ring
    have hdesc_s := hdesc s le_rfl
    have hfact_pos : 0 < Nat.factorial s := Nat.factorial_pos s
    have hmul_fact : Nat.factorial s * ((a - s) ^ s * Nat.choose m s) ≤
        Nat.factorial s * (m ^ s * Nat.choose a s) := by
      have hm_eq := Nat.descFactorial_eq_factorial_mul_choose m s
      have ha_eq := Nat.descFactorial_eq_factorial_mul_choose a s
      calc Nat.factorial s * ((a - s) ^ s * Nat.choose m s)
          = (a - s) ^ s * (Nat.factorial s * Nat.choose m s) := by ring
        _ = (a - s) ^ s * Nat.descFactorial m s := by rw [← hm_eq]
        _ ≤ m ^ s * Nat.descFactorial a s := hdesc_s
        _ = m ^ s * (Nat.factorial s * Nat.choose a s) := by rw [ha_eq]
        _ = Nat.factorial s * (m ^ s * Nat.choose a s) := by ring
    exact Nat.le_of_mul_le_mul_left hmul_fact hfact_pos
  exact_mod_cast hnat

/--
Kővári–Sós–Turán (Markov version): any graph `H` on `Fin m` (`m ≥ 100`) with
`∑ i, deg(i) ≥ (2 / 5) * m ^ 2` contains a `K_{s, s}` whenever `s ≥ 1`, `40 * s ≤ m`,
and `5 * s * 6 ^ s ≤ m`.
-/
private lemma exists_biclique_of_sum_deg {m s : ℕ} (hm100 : 100 ≤ m) (hs1 : 1 ≤ s)
    (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]
    (hdeg : (2 / 5 : ℝ) * (m : ℝ) ^ 2 ≤ ∑ i : Fin m, (H.degree i : ℝ))
    (hsm : 40 * s ≤ m)
    (hs6 : 5 * (s : ℝ) * (6 : ℝ) ^ s ≤ (m : ℝ)) :
    ∃ I J : Finset (Fin m), I.card = s ∧ J.card = s ∧ Disjoint I J ∧
      ∀ i ∈ I, ∀ j ∈ J, H.Adj i j := by
  classical
  have hm_pos : 0 < m := by omega
  set a : ℕ := m / 5
  have ha_le_m : a ≤ m := Nat.div_le_self m 5
  have hs_le_a : s ≤ a := by omega
  have ha_sub_s : (m : ℝ) / 6 ≤ ((a - s : ℕ) : ℝ) := by
    have h1 : m ≤ 6 * (a - s) := by omega
    have h1R : (m : ℝ) ≤ 6 * ((a - s : ℕ) : ℝ) := by exact_mod_cast h1
    linarith
  set L : Finset (Fin m) := Finset.univ.filter fun i => a ≤ H.degree i
  have hL_card : (m : ℝ) / 5 ≤ (L.card : ℝ) := by
    have hsplit : ∑ i : Fin m, (H.degree i : ℝ) =
        ∑ i ∈ L, (H.degree i : ℝ) + ∑ i ∈ Finset.univ \ L, (H.degree i : ℝ) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff]
      congr 1
      ext i
      simp
    have hL_ub : ∑ i ∈ L, (H.degree i : ℝ) ≤ (L.card : ℝ) * (m : ℝ) := by
      calc ∑ i ∈ L, (H.degree i : ℝ)
          ≤ ∑ _i ∈ L, (m : ℝ) := by
            apply Finset.sum_le_sum
            intro i _
            have hle : H.degree i ≤ m := by
              calc H.degree i = (H.neighborFinset i).card := rfl
                _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ _
                _ = m := Fintype.card_fin m
            exact_mod_cast hle
        _ = (L.card : ℝ) * (m : ℝ) := by simp
    have hLc_ub : ∑ i ∈ Finset.univ \ L, (H.degree i : ℝ) ≤ (m : ℝ) * ((m : ℝ) / 5) := by
      have ha_le : (a : ℝ) ≤ (m : ℝ) / 5 := by
        have : 5 * a ≤ m := Nat.mul_div_le m 5
        have hR : (5 : ℝ) * (a : ℝ) ≤ (m : ℝ) := by exact_mod_cast this
        linarith
      calc ∑ i ∈ Finset.univ \ L, (H.degree i : ℝ)
          ≤ ∑ _i ∈ Finset.univ \ L, ((m : ℝ) / 5) := by
            apply Finset.sum_le_sum
            intro i hi
            have hlt : H.degree i < a := by
              have hnot : i ∉ L := (Finset.mem_sdiff.mp hi).2
              simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
              exact hnot
            have hltR : (H.degree i : ℝ) < (a : ℝ) := by exact_mod_cast hlt
            linarith
        _ = ((Finset.univ \ L).card : ℝ) * ((m : ℝ) / 5) := by simp
        _ ≤ (m : ℝ) * ((m : ℝ) / 5) := by
          have hle : (Finset.univ \ L).card ≤ m := by
            simpa [Fintype.card_fin] using Finset.card_le_univ (Finset.univ \ L)
          have hleR : ((Finset.univ \ L).card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hle
          nlinarith
    have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
    nlinarith
  set 𝒮 : Finset (Finset (Fin m)) := Finset.powersetCard s (Finset.univ : Finset (Fin m))
  have h𝒮_ne : 𝒮.Nonempty := by
    obtain ⟨S, _, hS⟩ := Finset.exists_subset_card_eq (show s ≤ (Finset.univ : Finset (Fin m)).card by
      simp; omega)
    exact ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS⟩⟩
  have hdouble : ∑ v ∈ L, Nat.choose (H.degree v) s =
      ∑ S ∈ 𝒮, (L.filter fun v => S ⊆ H.neighborFinset v).card := by
    have h1 : ∀ v ∈ L, Nat.choose (H.degree v) s =
        (𝒮.filter fun S => S ⊆ H.neighborFinset v).card := by
      intro v _
      have hfilt : (𝒮.filter fun S => S ⊆ H.neighborFinset v) =
          Finset.powersetCard s (H.neighborFinset v) := by
        ext S
        simp only [𝒮, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
        tauto
      rw [hfilt, Finset.card_powersetCard, SimpleGraph.card_neighborFinset_eq_degree]
    rw [Finset.sum_congr rfl h1]
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_comm
  obtain ⟨I, hI_mem, hI_max⟩ := Finset.exists_max_image 𝒮
    (fun S => (L.filter fun v => S ⊆ H.neighborFinset v).card) h𝒮_ne
  set J₀ : Finset (Fin m) := L.filter fun v => I ⊆ H.neighborFinset v
  have hJ₀_card : s ≤ J₀.card := by
    have hsum_lb : L.card * Nat.choose a s ≤ 𝒮.card * J₀.card := by
      calc L.card * Nat.choose a s
          = ∑ _v ∈ L, Nat.choose a s := by simp
        _ ≤ ∑ v ∈ L, Nat.choose (H.degree v) s := by
          apply Finset.sum_le_sum
          intro v hv
          exact Nat.choose_le_choose s (Finset.mem_filter.mp hv).2
        _ = ∑ S ∈ 𝒮, (L.filter fun v => S ⊆ H.neighborFinset v).card := hdouble
        _ ≤ ∑ _S ∈ 𝒮, J₀.card := Finset.sum_le_sum fun S hS => hI_max S hS
        _ = 𝒮.card * J₀.card := by simp
    have h𝒮_card : 𝒮.card = Nat.choose m s := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [h𝒮_card] at hsum_lb
    have hsum_lbR : (L.card : ℝ) * (Nat.choose a s : ℝ) ≤
        (Nat.choose m s : ℝ) * (J₀.card : ℝ) := by exact_mod_cast hsum_lb
    have hch := choose_ratio_lower_bound ha_le_m hs_le_a
    have hm_posR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
    have h6_lb : ((m : ℝ) / 6) ^ s ≤ ((a - s : ℕ) : ℝ) ^ s :=
      pow_le_pow_left₀ (by positivity) ha_sub_s s
    have hch_pos : (0 : ℝ) < (Nat.choose m s : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : s ≤ m)
    have hms_pos : (0 : ℝ) < (m : ℝ) ^ s := by positivity
    have hbound1 : (m : ℝ) / 5 * (((m : ℝ) / 6) ^ s * (Nat.choose m s : ℝ)) ≤
        (m : ℝ) ^ s * ((Nat.choose m s : ℝ) * (J₀.card : ℝ)) := by
      calc (m : ℝ) / 5 * (((m : ℝ) / 6) ^ s * (Nat.choose m s : ℝ))
          ≤ (L.card : ℝ) * (((a - s : ℕ) : ℝ) ^ s * (Nat.choose m s : ℝ)) := by
            apply mul_le_mul hL_card (mul_le_mul_of_nonneg_right h6_lb hch_pos.le)
              (by positivity) (by positivity)
        _ ≤ (L.card : ℝ) * ((m : ℝ) ^ s * (Nat.choose a s : ℝ)) :=
            mul_le_mul_of_nonneg_left hch (Nat.cast_nonneg _)
        _ = (m : ℝ) ^ s * ((L.card : ℝ) * (Nat.choose a s : ℝ)) := by ring
        _ ≤ (m : ℝ) ^ s * ((Nat.choose m s : ℝ) * (J₀.card : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum_lbR hms_pos.le
    have hbound2 : (s : ℝ) * ((m : ℝ) ^ s * (Nat.choose m s : ℝ)) ≤
        (m : ℝ) / 5 * (((m : ℝ) / 6) ^ s * (Nat.choose m s : ℝ)) := by
      have hdiv : (m : ℝ) / 5 * ((m : ℝ) / 6) ^ s = ((m : ℝ) / (5 * (6 : ℝ) ^ s)) * (m : ℝ) ^ s := by
        rw [div_pow]
        ring
      have hs_div : (s : ℝ) ≤ (m : ℝ) / (5 * (6 : ℝ) ^ s) := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < 5 * (6 : ℝ) ^ s)]
        linarith
      calc (s : ℝ) * ((m : ℝ) ^ s * (Nat.choose m s : ℝ))
          ≤ ((m : ℝ) / (5 * (6 : ℝ) ^ s)) * ((m : ℝ) ^ s * (Nat.choose m s : ℝ)) :=
            mul_le_mul_of_nonneg_right hs_div (by positivity)
        _ = (m : ℝ) / 5 * (((m : ℝ) / 6) ^ s * (Nat.choose m s : ℝ)) := by
            rw [← mul_assoc, ← hdiv]; ring
    have hfinal : (s : ℝ) ≤ (J₀.card : ℝ) := by
      have hprod_pos : (0 : ℝ) < (m : ℝ) ^ s * (Nat.choose m s : ℝ) := mul_pos hms_pos hch_pos
      nlinarith
    exact_mod_cast hfinal
  obtain ⟨J, hJ_sub, hJ_card⟩ := Finset.exists_subset_card_eq hJ₀_card
  have hI_card : I.card = s := (Finset.mem_powersetCard.mp hI_mem).2
  have hadj : ∀ i ∈ I, ∀ j ∈ J, H.Adj i j := by
    intro i hi j hj
    have hsub := (Finset.mem_filter.mp (hJ_sub hj)).2
    exact ((H.mem_neighborFinset j i).mp (hsub hi)).symm
  have hdisj : Disjoint I J := by
    rw [Finset.disjoint_left]
    intro v hvI hvJ
    exact H.irrefl (hadj v hvI v hvJ)
  exact ⟨I, J, hI_card, hJ_card, hdisj, hadj⟩

private lemma isContained_completeBipartiteGraph_of_sets {n k : ℕ} (G : SimpleGraph (Fin n))
    (X Y : Finset (Fin n)) (hX : X.card = k) (hY : Y.card = k) (hdisj : Disjoint X Y)
    (hadj : ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y) :
    (completeBipartiteGraph (Fin k) (Fin k)).IsContained G := by
  let eX : Fin k ≃ X := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hX])).symm
  let eY : Fin k ≃ Y := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hY])).symm
  let f : Fin k ⊕ Fin k → Fin n := Sum.elim (fun i => (eX i).1) (fun j => (eY j).1)
  have hf_inj : Function.Injective f := by
    intro a b hab
    cases a with
    | inl i =>
      cases b with
      | inl i' =>
        simp only [f, Sum.elim_inl] at hab
        exact congrArg Sum.inl (eX.injective (Subtype.ext hab))
      | inr j' =>
        exfalso
        simp only [f, Sum.elim_inl, Sum.elim_inr] at hab
        exact Finset.disjoint_left.mp hdisj (eX i).2 (hab ▸ (eY j').2)
    | inr j =>
      cases b with
      | inl i' =>
        exfalso
        simp only [f, Sum.elim_inl, Sum.elim_inr] at hab
        exact Finset.disjoint_right.mp hdisj (eY j).2 (hab ▸ (eX i').2)
      | inr j' =>
        simp only [f, Sum.elim_inr] at hab
        exact congrArg Sum.inr (eY.injective (Subtype.ext hab))
  refine ⟨⟨⟨f, ?_⟩, hf_inj⟩⟩
  intro a b hrel
  cases a with
  | inl i =>
    cases b with
    | inl i' => simp at hrel
    | inr j' => exact hadj (eX i).1 (eX i).2 (eY j').1 (eY j').2
  | inr j =>
    cases b with
    | inl i' => exact (hadj (eX i').1 (eX i').2 (eY j).1 (eY j).2).symm
    | inr j' => simp at hrel

private lemma erdos_hajnal_blocks_contradiction {n d m s : ℕ} {c ε : ℝ}
    (G : SimpleGraph (Fin n)) (Bblk : Fin m → Finset (Fin n))
    (hd1 : 1 ≤ d) (hm200 : 200 ≤ m) (hs1 : 1 ≤ s)
    (hno : NoLargeBiclique G (c * Real.log (n : ℝ)))
    (hB_card : ∀ i, (Bblk i).card = d)
    (hB_disj : ∀ i j, i ≠ j → Disjoint (Bblk i) (Bblk j))
    (hB_diam : ∀ i, ∀ x ∈ Bblk i, ∀ y ∈ Bblk i, ((diffSet G x y).card : ℝ) < 2 * ε * (n : ℝ))
    (hdirty_ub : 4 * (m : ℝ) * (d : ℝ) * ε * (n : ℝ) ≤ (8 / 100 : ℝ) * (m : ℝ) ^ 2)
    (hsm : 40 * s ≤ m)
    (hs6 : 5 * (s : ℝ) * (6 : ℝ) ^ s ≤ (m : ℝ))
    (hds_big : c * Real.log (n : ℝ) < 2 * ((d * s : ℕ) : ℝ)) : False := by
  classical
  have hx_ex : ∀ i : Fin m, (Bblk i).Nonempty :=
    fun i => Finset.card_pos.mp (by rw [hB_card i]; omega)
  let x : Fin m → Fin n := fun i => Classical.choose (hx_ex i)
  have hx_mem : ∀ i, x i ∈ Bblk i := fun i => Classical.choose_spec (hx_ex i)
  set Dirty : Finset (Fin m × Fin m) := Finset.univ.filter fun p : Fin m × Fin m =>
    p.1 ≠ p.2 ∧ ¬ (∀ a ∈ Bblk p.1, ∀ b ∈ Bblk p.2, G.Adj a b ↔ G.Adj (x p.1) (x p.2))
  have hdirty_m2 : (Dirty.card : ℝ) ≤ (8 / 100 : ℝ) * (m : ℝ) ^ 2 := by
    have h1 := dirty_pairs_bound G Bblk x ε hB_card hx_mem hB_disj
      (fun i a ha => hB_diam i a ha (x i) (hx_mem i)) Dirty (fun p hp => (Finset.mem_filter.mp hp).2)
    exact h1.trans hdirty_ub
  let Hred : SimpleGraph (Fin m) := {
    Adj := fun i j => i ≠ j ∧ ∀ a ∈ Bblk i, ∀ b ∈ Bblk j, G.Adj a b
    symm := ⟨fun i j ⟨hne, h⟩ => ⟨hne.symm, fun b hb a ha => (h a ha b hb).symm⟩⟩
    loopless := ⟨fun i ⟨hne, _⟩ => hne rfl⟩
  }
  let Hblue : SimpleGraph (Fin m) := {
    Adj := fun i j => i ≠ j ∧ ∀ a ∈ Bblk i, ∀ b ∈ Bblk j, Gᶜ.Adj a b
    symm := ⟨fun i j ⟨hne, h⟩ => ⟨hne.symm, fun b hb a ha => (h a ha b hb).symm⟩⟩
    loopless := ⟨fun i ⟨hne, _⟩ => hne rfl⟩
  }
  set OffDiag := (Finset.univ : Finset (Fin m × Fin m)).filter fun p => p.1 ≠ p.2
  set RedPairs := (Finset.univ : Finset (Fin m × Fin m)).filter fun p => Hred.Adj p.1 p.2
  set BluePairs := (Finset.univ : Finset (Fin m × Fin m)).filter fun p => Hblue.Adj p.1 p.2
  have hcover_off : OffDiag ⊆ Dirty ∪ RedPairs ∪ BluePairs := by
    intro p hp
    have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    simp only [Finset.mem_union, Dirty, RedPairs, BluePairs, Finset.mem_filter,
      Finset.mem_univ, true_and]
    by_cases hclean : ∀ a ∈ Bblk p.1, ∀ b ∈ Bblk p.2, G.Adj a b ↔ G.Adj (x p.1) (x p.2)
    · by_cases hadj : G.Adj (x p.1) (x p.2)
      · exact Or.inl (Or.inr ⟨hne, fun a ha b hb => (hclean a ha b hb).mpr hadj⟩)
      · refine Or.inr ⟨hne, fun a ha b hb => ?_⟩
        have hna : ¬ G.Adj a b := fun h => hadj ((hclean a ha b hb).mp h)
        have hab : a ≠ b := fun h => Finset.disjoint_left.mp (hB_disj p.1 p.2 hne) ha (h ▸ hb)
        exact ⟨hab, hna⟩
    · exact Or.inl (Or.inl ⟨hne, hclean⟩)
  have hoff_card : OffDiag.card = m * m - m := by
    have hdiag : ((Finset.univ : Finset (Fin m × Fin m)).filter fun p => p.1 = p.2).card = m := by
      have hbij : ((Finset.univ : Finset (Fin m × Fin m)).filter fun p => p.1 = p.2) =
          (Finset.univ : Finset (Fin m)).image fun i => (i, i) := by
        ext ⟨i, j⟩
        simp [eq_comm]
      rw [hbij, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),
        Finset.card_univ, Fintype.card_fin]
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin m × Fin m))) (p := fun p => p.1 = p.2)
    have huniv : (Finset.univ : Finset (Fin m × Fin m)).card = m * m := by
      simp [Fintype.card_prod]
    have : OffDiag = (Finset.univ : Finset (Fin m × Fin m)).filter fun p => ¬ (p.1 = p.2) := rfl
    rw [← this, hdiag, huniv] at hpart
    omega
  have hred_blue_sum : (4 / 5 : ℝ) * (m : ℝ) ^ 2 ≤
      (RedPairs.card : ℝ) + (BluePairs.card : ℝ) := by
    have h1 : OffDiag.card ≤ Dirty.card + RedPairs.card + BluePairs.card :=
      ((Finset.card_le_card hcover_off).trans (Finset.card_union_le _ _)).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have h1R : (OffDiag.card : ℝ) ≤ (Dirty.card : ℝ) + (RedPairs.card : ℝ) + (BluePairs.card : ℝ) := by
      exact_mod_cast h1
    have hoffR : (OffDiag.card : ℝ) = (m : ℝ) ^ 2 - (m : ℝ) := by
      have hmle : m ≤ m * m := Nat.le_mul_self m
      rw [hoff_card, Nat.cast_sub hmle]
      push_cast
      ring
    have hm200R : (200 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm200
    nlinarith
  have hchoose_color : (2 / 5 : ℝ) * (m : ℝ) ^ 2 ≤ ∑ i : Fin m, (Hred.degree i : ℝ) ∨
      (2 / 5 : ℝ) * (m : ℝ) ^ 2 ≤ ∑ i : Fin m, (Hblue.degree i : ℝ) := by
    have hR : (∑ i : Fin m, (Hred.degree i : ℝ)) = (RedPairs.card : ℝ) := by
      exact_mod_cast sum_degree_eq_card_adj_pairs Hred
    have hB : (∑ i : Fin m, (Hblue.degree i : ℝ)) = (BluePairs.card : ℝ) := by
      exact_mod_cast sum_degree_eq_card_adj_pairs Hblue
    rw [hR, hB]
    by_contra hboth
    push Not at hboth
    linarith
  have lift_biclique : ∀ (G' : SimpleGraph (Fin n)) (I J : Finset (Fin m)),
      I.card = s → J.card = s → Disjoint I J →
      (∀ i ∈ I, ∀ j ∈ J, ∀ a ∈ Bblk i, ∀ b ∈ Bblk j, G'.Adj a b) →
      (completeBipartiteGraph (Fin (d * s)) (Fin (d * s))).IsContained G' := by
    intro G' I J hI hJ hIJ hadj
    set X : Finset (Fin n) := I.biUnion Bblk
    set Y : Finset (Fin n) := J.biUnion Bblk
    have hX_card : X.card = d * s := by
      rw [Finset.card_biUnion (fun i _ j _ hij => hB_disj i j hij)]
      simp [hB_card, hI, mul_comm]
    have hY_card : Y.card = d * s := by
      rw [Finset.card_biUnion (fun i _ j _ hij => hB_disj i j hij)]
      simp [hB_card, hJ, mul_comm]
    have hXY_disj : Disjoint X Y := by
      rw [Finset.disjoint_left]
      intro v hvX hvY
      obtain ⟨i, hiI, hvi⟩ := Finset.mem_biUnion.mp hvX
      obtain ⟨j, hjJ, hvj⟩ := Finset.mem_biUnion.mp hvY
      have hij : i ≠ j := fun h => Finset.disjoint_left.mp hIJ hiI (h ▸ hjJ)
      exact Finset.disjoint_left.mp (hB_disj i j hij) hvi hvj
    have hXY_adj : ∀ a ∈ X, ∀ b ∈ Y, G'.Adj a b := by
      intro a ha b hb
      obtain ⟨i, hiI, hai⟩ := Finset.mem_biUnion.mp ha
      obtain ⟨j, hjJ, hbj⟩ := Finset.mem_biUnion.mp hb
      exact hadj i hiI j hjJ a hai b hbj
    exact isContained_completeBipartiteGraph_of_sets G' X Y hX_card hY_card hXY_disj hXY_adj
  rcases hchoose_color with hR | hB
  · obtain ⟨I, J, hI, hJ, hIJ, hadj⟩ := exists_biclique_of_sum_deg (by omega) hs1 Hred hR hsm hs6
    have hcont := lift_biclique G I J hI hJ hIJ (fun i hi j hj => (hadj i hi j hj).2)
    have hle := hno (d * s) (Or.inl hcont)
    linarith
  · obtain ⟨I, J, hI, hJ, hIJ, hadj⟩ := exists_biclique_of_sum_deg (by omega) hs1 Hblue hB hsm hs6
    have hcont := lift_biclique Gᶜ I J hI hJ hIJ (fun i hi j hj => (hadj i hi j hj).2)
    have hle := hno (d * s) (Or.inr hcont)
    linarith

/--
Erdős and Hajnal [ErHa89b] proved that if neither `G` nor its complement contains a balanced
complete bipartite graph $K_{k,k}$ on more than $c\log n$ vertices (as a not necessarily induced
subgraph) then $G$ contains at least $2^{\Omega_c(n)}$ many non-isomorphic induced subgraphs.
-/
theorem erdos_1036.variants.erdos_hajnal :
    ∀ c : ℝ, 0 < c → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
      NoLargeBiclique G (c * Real.log (n : ℝ)) →
        HasManyNonIsomorphicInducedSubgraphs G ((2 : ℝ) ^ (δ * (n : ℝ))) := by
  classical
  intro c hc
  let d : ℕ := Nat.ceil (5 * c) + 1
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hdc : 5 * c < (d : ℝ) := by
    have h1 : 5 * c ≤ (Nat.ceil (5 * c) : ℝ) := Nat.le_ceil _
    push_cast [d]
    linarith
  let ε : ℝ := 1 / (100 * (d : ℝ) ^ 2)
  have hε_pos : 0 < ε := by positivity
  let δ : ℝ := 1 / (4 * (d : ℝ))
  refine ⟨δ, by positivity, ?_⟩
  let B : ℝ := max (2 * (Real.log (2 * (d : ℝ)) + 5))
    (max 20 (max (Real.log (2 * (d : ℝ)) + 15)
      (100 * (d : ℝ) * (2 / ε + 2) + 10)))
  filter_upwards [eventually_log_ge B, eventually_ge_atTop (400 * d)] with n hlogB hn_ge G hno
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hlog20 : 20 ≤ Real.log (n : ℝ) := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hlogB
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  rcases exists_separated_or_blocks hn1 G d hd1 ε hε_pos with
    ⟨U, hU_card, hU_sep⟩ | ⟨m, Bblk, hm_card, hB_card, hB_disj, hB_diam⟩
  · obtain ⟨A, hA_card, hA_loc⟩ := exists_locating_set hn1 G U ε hε_pos hU_sep
    set U' : Finset (Fin n) := U \ A
    have hdisj : Disjoint A U' := Finset.disjoint_sdiff
    have hloc' : ∀ u ∈ U', ∀ v ∈ U', u ≠ v → ∃ a ∈ A, ¬ (G.Adj u a ↔ G.Adj v a) :=
      fun u hu v hv huv => hA_loc u (Finset.mem_sdiff.mp hu).1 v (Finset.mem_sdiff.mp hv).1 huv
    refine hasMany_mono (hasMany_of_locating_set hn1 G A U' hdisj hloc') ?_
    have hU'_card : (n : ℝ) / (2 * (d : ℝ)) - (A.card : ℝ) ≤ (U'.card : ℝ) := by
      have h1 : U.card ≤ U'.card + A.card := by
        calc U.card ≤ (U' ∪ A).card := Finset.card_le_card (by
              intro x hx
              by_cases hxA : x ∈ A
              · exact Finset.mem_union_right _ hxA
              · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxA⟩))
          _ ≤ U'.card + A.card := Finset.card_union_le _ _
      have h1R : (U.card : ℝ) ≤ (U'.card : ℝ) + (A.card : ℝ) := by exact_mod_cast h1
      have hU_lb : (n : ℝ) / (2 * (d : ℝ)) ≤ (U.card : ℝ) := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (d : ℝ))]
        linarith
      linarith
    have hexp_ineq : Real.log 2 * (δ * (n : ℝ)) ≤
        (U'.card : ℝ) * Real.log 2 - (A.card : ℝ) * Real.log (n : ℝ) := by
      have hlog_cub : (Real.log (n : ℝ)) ^ 3 / 6 ≤ (n : ℝ) := by
        have h1 := cubic_le_exp hlog_pos.le
        rwa [Real.exp_log hn_pos] at h1
      have hlog_big : 100 * (d : ℝ) * (2 / ε + 2) ≤ Real.log (n : ℝ) := by
        have h1 : 100 * (d : ℝ) * (2 / ε + 2) + 10 ≤ B :=
          le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
        linarith
      have hA_term : (A.card : ℝ) * (Real.log (n : ℝ) + Real.log 2) ≤
          (n : ℝ) / (8 * (d : ℝ)) := by
        have hA_le : (A.card : ℝ) ≤ (2 / ε + 1) * Real.log (n : ℝ) := by
          calc (A.card : ℝ) ≤ 2 * Real.log (n : ℝ) / ε + 1 := hA_card
            _ ≤ 2 * Real.log (n : ℝ) / ε + Real.log (n : ℝ) := by linarith
            _ = (2 / ε + 1) * Real.log (n : ℝ) := by ring
        have hsum_le : Real.log (n : ℝ) + Real.log 2 ≤ 2 * Real.log (n : ℝ) := by
          have := log_two_le_one
          linarith
        have hA_prod : (A.card : ℝ) * (Real.log (n : ℝ) + Real.log 2) ≤
            2 * (2 / ε + 2) * (Real.log (n : ℝ)) ^ 2 := by
          have h1 := mul_le_mul hA_le hsum_le (by positivity) (by positivity)
          nlinarith [sq_nonneg (Real.log (n : ℝ))]
        have hcub_step : 2 * (2 / ε + 2) * (Real.log (n : ℝ)) ^ 2 * (8 * (d : ℝ)) ≤
            (Real.log (n : ℝ)) ^ 3 / 6 := by
          have h96 : 96 * (d : ℝ) * (2 / ε + 2) ≤ Real.log (n : ℝ) := by
            have : (0 : ℝ) ≤ (d : ℝ) * (2 / ε + 2) := by positivity
            linarith
          have hmul := mul_le_mul_of_nonneg_right h96 (sq_nonneg (Real.log (n : ℝ)))
          nlinarith
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < 8 * (d : ℝ))]
        nlinarith
      have hlog2 := log_two_ge_half
      have hhalf_eq : (n : ℝ) / (8 * (d : ℝ)) = (n : ℝ) / (4 * (d : ℝ)) * (1 / 2) := by ring
      have h1 : (n : ℝ) / (8 * (d : ℝ)) ≤ (n : ℝ) / (4 * (d : ℝ)) * Real.log 2 := by
        rw [hhalf_eq]
        exact mul_le_mul_of_nonneg_left hlog2 (by positivity)
      have h2 : (n : ℝ) / (2 * (d : ℝ)) * Real.log 2 - Real.log 2 * (δ * (n : ℝ)) =
          (n : ℝ) / (4 * (d : ℝ)) * Real.log 2 := by
        simp only [δ]; ring
      nlinarith
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hrhs : ((2 : ℝ) ^ U'.card) / ((n : ℝ) ^ A.card) =
        Real.exp ((U'.card : ℝ) * Real.log 2 - (A.card : ℝ) * Real.log (n : ℝ)) := by
      rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul,
        Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_log hn_pos]
    rw [hrhs]
    exact Real.exp_le_exp.mpr hexp_ineq
  · exfalso
    have hm_ge200 : 200 ≤ m := by
      have h1 : (400 * d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
      have h2 : (400 : ℝ) * (d : ℝ) ≤ 2 * (d : ℝ) * (m : ℝ) := h1.trans hm_card
      have h3 : (200 : ℝ) ≤ (m : ℝ) := by nlinarith
      exact_mod_cast h3
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hlogm_lb : Real.log (n : ℝ) - Real.log (2 * (d : ℝ)) ≤ Real.log (m : ℝ) := by
      have hdiv : (n : ℝ) / (2 * (d : ℝ)) ≤ (m : ℝ) := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (d : ℝ))]
        linarith
      have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (n : ℝ) / (2 * (d : ℝ))) hdiv
      rwa [Real.log_div hn_pos.ne' (by positivity : (2 * (d : ℝ)) ≠ 0)] at h1
    have hlogm_ge15 : 15 ≤ Real.log (m : ℝ) := by
      have h1 : Real.log (2 * (d : ℝ)) + 15 ≤ B :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      linarith
    set s : ℕ := Nat.floor (Real.log (m : ℝ) / 5)
    have hs1 : 1 ≤ s := Nat.le_floor (by norm_num; linarith)
    have hs_le_log : (s : ℝ) ≤ Real.log (m : ℝ) / 5 := Nat.floor_le (by linarith)
    have hsm : 40 * s ≤ m := by
      have hlogm_div : Real.log (m : ℝ) ≤ (m : ℝ) / 8 :=
        log_le_div_of_ge (by norm_num : (0 : ℝ) < 8) (by
          have : (200 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge200
          linarith)
      have : (40 * s : ℝ) ≤ (m : ℝ) := by linarith
      exact_mod_cast this
    have hs6 : 5 * (s : ℝ) * (6 : ℝ) ^ s ≤ (m : ℝ) := by
      have h6e : (6 : ℝ) ^ s ≤ Real.exp (2 * (s : ℝ)) := by
        have h1 : (6 : ℝ) ^ s = Real.exp ((s : ℝ) * Real.log 6) := by
          rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 6)]
        rw [h1]
        apply Real.exp_le_exp.mpr
        have hlt := log_six_lt_two
        have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
        nlinarith
      have hse : (s : ℝ) ≤ Real.exp (s : ℝ) := by
        have := Real.add_one_le_exp (s : ℝ)
        linarith
      calc 5 * (s : ℝ) * (6 : ℝ) ^ s
          ≤ Real.exp 2 * Real.exp (s : ℝ) * Real.exp (2 * (s : ℝ)) := by
            have h1 := mul_le_mul exp_two_gt_five.le hse (Nat.cast_nonneg s) (Real.exp_pos _).le
            exact mul_le_mul h1 h6e (by positivity) (by positivity)
        _ = Real.exp (3 * (s : ℝ) + 2) := by
            rw [← Real.exp_add, ← Real.exp_add]
            congr 1; ring
        _ ≤ Real.exp (Real.log (m : ℝ)) := Real.exp_le_exp.mpr (by linarith)
        _ = (m : ℝ) := Real.exp_log hm_pos
    have hds_big : c * Real.log (n : ℝ) < 2 * ((d * s : ℕ) : ℝ) := by
      have hs_gt : Real.log (m : ℝ) / 5 - 1 < (s : ℝ) := by
        have := Nat.lt_floor_add_one (Real.log (m : ℝ) / 5)
        linarith
      have hlogn_big : 2 * (Real.log (2 * (d : ℝ)) + 5) ≤ Real.log (n : ℝ) :=
        (le_max_left _ _).trans hlogB
      have hs_lb : Real.log (n : ℝ) / 10 < (s : ℝ) := by linarith
      push_cast
      nlinarith
    have hdirty_ub : 4 * (m : ℝ) * (d : ℝ) * ε * (n : ℝ) ≤ (8 / 100 : ℝ) * (m : ℝ) ^ 2 := by
      have h1 : 4 * (m : ℝ) * (d : ℝ) * ε * (n : ℝ) ≤
          4 * (m : ℝ) * (d : ℝ) * ε * (2 * (d : ℝ) * (m : ℝ)) := by
        exact mul_le_mul_of_nonneg_left hm_card (by positivity)
      have h2 : 4 * (m : ℝ) * (d : ℝ) * ε * (2 * (d : ℝ) * (m : ℝ)) =
          (8 / 100 : ℝ) * (m : ℝ) ^ 2 := by
        simp only [ε]
        field_simp
        ring
      linarith
    exact erdos_hajnal_blocks_contradiction G Bblk hd1 hm_ge200 hs1 hno hB_card hB_disj hB_diam
      hdirty_ub hsm hs6 hds_big

/-! ### Section 6: Asymmetric Ramsey, Markov–Greedy Independent Set, and Alon–Hajnal (1991) -/

/--
Erdős–Szekeres asymmetric Ramsey bound: any graph on a finite set `S` with
`|S| ≥ choose (s + t) s` (for `s, t ≥ 1`) contains a clique of size `s` or an independent set
of size `t`.
-/
private lemma ramsey_asymm {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    ∀ N : ℕ, ∀ s t : ℕ, s + t = N → 1 ≤ s → 1 ≤ t →
      ∀ S : Finset V, Nat.choose (s + t) s ≤ S.card →
        (∃ K : Finset V, K ⊆ S ∧ K.card = s ∧ G.IsClique (K : Set V)) ∨
        (∃ I : Finset V, I ⊆ S ∧ I.card = t ∧ G.IsIndepSet (I : Set V)) := by
  classical
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro s t hst hs ht S hS
    cases s with
    | zero => omega
    | succ s' =>
      cases t with
      | zero => omega
      | succ t' =>
        by_cases hs'0 : s' = 0
        · subst hs'0
          have hne : S.Nonempty := Finset.card_pos.mp (by
            have : 1 ≤ Nat.choose ((0 + 1) + (t' + 1)) (0 + 1) := by simp
            omega)
          obtain ⟨v, hv⟩ := hne
          exact Or.inl ⟨{v}, Finset.singleton_subset_iff.mpr hv, Finset.card_singleton v, by simp⟩
        by_cases ht'0 : t' = 0
        · subst ht'0
          have hne : S.Nonempty := Finset.card_pos.mp (by
            have : 1 ≤ Nat.choose ((s' + 1) + (0 + 1)) (s' + 1) := by simp
            omega)
          obtain ⟨v, hv⟩ := hne
          exact Or.inr ⟨{v}, Finset.singleton_subset_iff.mpr hv, Finset.card_singleton v, by simp⟩
        have hch_pos : 1 ≤ Nat.choose ((s' + 1) + (t' + 1)) (s' + 1) := Nat.choose_pos (by omega)
        obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
        set S' := S.erase v
        set S₁ := S'.filter fun u => G.Adj v u
        set S₂ := S'.filter fun u => ¬ G.Adj v u
        have hsplit : S₁.card + S₂.card = S.card - 1 := by
          have h1 : S₁.card + S₂.card = S'.card :=
            Finset.card_filter_add_card_filter_not (s := S') (p := fun u => G.Adj v u)
          have h2 : S'.card = S.card - 1 := Finset.card_erase_of_mem hv
          omega
        have hpascal : Nat.choose ((s' + 1) + (t' + 1)) (s' + 1) =
            Nat.choose (s' + (t' + 1)) s' + Nat.choose ((s' + 1) + t') (s' + 1) := by
          rw [show (s' + 1) + (t' + 1) = (s' + (t' + 1)) + 1 by omega,
            Nat.choose_succ_succ, show s' + (t' + 1) = (s' + 1) + t' by omega]
        by_cases hcase : Nat.choose (s' + (t' + 1)) s' ≤ S₁.card
        · rcases ih (N - 1) (by omega) s' (t' + 1) (by omega) (by omega) (by omega) S₁ hcase with
            ⟨K, hKsub, hKcard, hKclq⟩ | ⟨I, hIsub, hIcard, hIind⟩
          · left
            have hvK : v ∉ K := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp (hKsub h)).1).1 rfl
            refine ⟨insert v K,
              Finset.insert_subset hv (hKsub.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset v S))),
              ?_, ?_⟩
            · rw [Finset.card_insert_of_notMem hvK, hKcard]
            · intro x hx y hy hxy
              simp only [Finset.coe_insert, Set.mem_insert_iff] at hx hy
              rcases hx with rfl | hxK <;> rcases hy with rfl | hyK
              · exact (hxy rfl).elim
              · exact (Finset.mem_filter.mp (hKsub hyK)).2
              · exact ((Finset.mem_filter.mp (hKsub hxK)).2).symm
              · exact hKclq hxK hyK hxy
          · exact Or.inr ⟨I, hIsub.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset v S)),
              hIcard, hIind⟩
        · have hcase2 : Nat.choose ((s' + 1) + t') (s' + 1) ≤ S₂.card := by omega
          rcases ih (N - 1) (by omega) (s' + 1) t' (by omega) (by omega) (by omega) S₂ hcase2 with
            ⟨K, hKsub, hKcard, hKclq⟩ | ⟨I, hIsub, hIcard, hIind⟩
          · exact Or.inl ⟨K, hKsub.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset v S)),
              hKcard, hKclq⟩
          · right
            have hvI : v ∉ I := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp (hIsub h)).1).1 rfl
            refine ⟨insert v I,
              Finset.insert_subset hv (hIsub.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset v S))),
              ?_, ?_⟩
            · rw [Finset.card_insert_of_notMem hvI, hIcard]
            · intro x hx y hy hxy
              simp only [Finset.coe_insert, Set.mem_insert_iff] at hx hy
              rcases hx with rfl | hxI <;> rcases hy with rfl | hyI
              · exact (hxy rfl).elim
              · exact (Finset.mem_filter.mp (hIsub hyI)).2
              · intro hadj
                exact (Finset.mem_filter.mp (hIsub hxI)).2 hadj.symm
              · exact hIind hxI hyI hxy

private lemma ramsey_symm {V : Type*} [DecidableEq V] (G : SimpleGraph V) (r : ℕ) (hr : 1 ≤ r)
    (S : Finset V) (hS : 4 ^ r ≤ S.card) :
    ∃ B : Finset V, B ⊆ S ∧ B.card = r ∧ G.IsHomogeneous (B : Set V) := by
  have hch : Nat.choose (r + r) r ≤ 4 ^ r := by
    have hsum : Nat.choose (r + r) r ≤ ∑ k ∈ Finset.range (r + r + 1), Nat.choose (r + r) k :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
    rw [Nat.sum_range_choose] at hsum
    have h4 : 2 ^ (r + r) = 4 ^ r := by
      rw [show r + r = 2 * r by omega, pow_mul]
      norm_num
    omega
  rcases ramsey_asymm G (r + r) r r rfl hr hr S (hch.trans hS) with
    ⟨K, hKsub, hKcard, hKclq⟩ | ⟨I, hIsub, hIcard, hIind⟩
  · exact ⟨K, hKsub, hKcard, Or.inl hKclq⟩
  · exact ⟨I, hIsub, hIcard, Or.inr hIind⟩

/--
Greedy independent set on a vertex subset `T` where every vertex has degree at most `Δ`.
-/
private lemma greedy_indepSet_of_max_deg {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]
    (Δ : ℝ) (_hΔ : 0 ≤ Δ) :
    ∀ T : Finset (Fin m), (∀ v ∈ T, (H.degree v : ℝ) ≤ Δ) →
      ∃ I : Finset (Fin m), I ⊆ T ∧ H.IsIndepSet (I : Set (Fin m)) ∧
        (T.card : ℝ) ≤ (Δ + 1) * (I.card : ℝ) := by
  classical
  intro T
  induction hN : T.card using Nat.strong_induction_on generalizing T with
  | h N ih =>
    intro hdeg
    by_cases hT : T = ∅
    · subst hT
      rw [Finset.card_empty] at hN
      subst hN
      refine ⟨∅, Finset.empty_subset _, by simp, by simp⟩
    · obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hT
      set T' : Finset (Fin m) := (T.erase v) \ H.neighborFinset v
      have hT'_sub : T' ⊆ T := Finset.sdiff_subset.trans (Finset.erase_subset v T)
      have hv_not : v ∉ T' := fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl
      have hT'_lt : T'.card < N := by
        rw [← hN]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hT'_sub, fun h => hv_not (h ▸ hv)⟩)
      have hT'_card : (T.card : ℝ) ≤ (T'.card : ℝ) + (Δ + 1) := by
        have hsub : T ⊆ T' ∪ insert v (H.neighborFinset v) := by
          intro x hx
          by_cases hxv : x = v
          · subst hxv
            exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
          · by_cases hxN : x ∈ H.neighborFinset v
            · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem hxN)
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hxv, hx⟩, hxN⟩)
        have h1 : T.card ≤ T'.card + (H.degree v + 1) := by
          calc T.card ≤ (T' ∪ insert v (H.neighborFinset v)).card := Finset.card_le_card hsub
            _ ≤ T'.card + (insert v (H.neighborFinset v)).card := Finset.card_union_le _ _
            _ ≤ T'.card + ((H.neighborFinset v).card + 1) := by
              have := Finset.card_insert_le v (H.neighborFinset v); omega
            _ = T'.card + (H.degree v + 1) := by rfl
        have h1R : (T.card : ℝ) ≤ (T'.card : ℝ) + ((H.degree v : ℝ) + 1) := by exact_mod_cast h1
        have hdv := hdeg v hv
        linarith
      obtain ⟨I', hI'_sub, hI'_ind, hI'_card⟩ :=
        ih T'.card hT'_lt T' rfl (fun u hu => hdeg u (hT'_sub hu))
      have hv_notI' : v ∉ I' := fun h => hv_not (hI'_sub h)
      refine ⟨insert v I', Finset.insert_subset hv (hI'_sub.trans hT'_sub), ?_, ?_⟩
      · intro x hx y hy hxy
        simp only [Finset.coe_insert, Set.mem_insert_iff] at hx hy
        rcases hx with rfl | hxI <;> rcases hy with rfl | hyI
        · exact (hxy rfl).elim
        · intro hadj
          exact (Finset.mem_sdiff.mp (hI'_sub hyI)).2 ((H.mem_neighborFinset x y).mpr hadj)
        · intro hadj
          exact (Finset.mem_sdiff.mp (hI'_sub hxI)).2 ((H.mem_neighborFinset y x).mpr hadj.symm)
        · exact hI'_ind hxI hyI hxy
      · rw [Finset.card_insert_of_notMem hv_notI', ← hN]
        push_cast
        linarith

/--
Markov + Greedy Independent Set: any graph `H` on `Fin m` with `∑ i, deg(i) ≤ D * m` (`D > 0`)
has an independent set `I` with `m ≤ 2 * (2 * D + 1) * I.card`.
-/
private lemma exists_indepSet_of_sum_deg_le {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]
    (D : ℝ) (hD : 0 < D)
    (hsum : ∑ i : Fin m, (H.degree i : ℝ) ≤ D * (m : ℝ)) :
    ∃ I : Finset (Fin m), H.IsIndepSet (I : Set (Fin m)) ∧
      (m : ℝ) ≤ 2 * (2 * D + 1) * (I.card : ℝ) := by
  classical
  set S : Finset (Fin m) := Finset.univ.filter fun i => (H.degree i : ℝ) ≤ 2 * D
  have hS_card : (m : ℝ) / 2 ≤ (S.card : ℝ) := by
    have hcomp : ((Finset.univ \ S).card : ℝ) * (2 * D) ≤ ∑ i : Fin m, (H.degree i : ℝ) := by
      calc ((Finset.univ \ S).card : ℝ) * (2 * D)
          = ∑ _i ∈ Finset.univ \ S, (2 * D) := by simp
        _ ≤ ∑ i ∈ Finset.univ \ S, (H.degree i : ℝ) := by
          apply Finset.sum_le_sum
          intro i hi
          have hnot : i ∉ S := (Finset.mem_sdiff.mp hi).2
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
          exact hnot.le
        _ ≤ ∑ i : Fin m, (H.degree i : ℝ) :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.cast_nonneg _)
    have hpart : (S.card : ℝ) + ((Finset.univ \ S).card : ℝ) = (m : ℝ) := by
      have h1 : S.card + (Finset.univ \ S).card = m := by
        rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff]
        have : S ∪ Finset.univ \ S = Finset.univ := by ext i; simp
        rw [this, Finset.card_univ, Fintype.card_fin]
      exact_mod_cast h1
    nlinarith
  obtain ⟨I, _, hI_ind, hI_card⟩ :=
    greedy_indepSet_of_max_deg H (2 * D) (by positivity) S (fun v hv => (Finset.mem_filter.mp hv).2)
  exact ⟨I, hI_ind, by linarith⟩

/--
Given pairwise disjoint small-diameter blocks `B' : Fin m → Finset (Fin n)` of size `r` and a
subfamily `M ⊆ Fin m`, extract a pairwise-clean subfamily `I ⊆ M` of cardinality at least `Nram`
whenever `2 * (2 * (4 * r * ε * n) + 1) * Nram ≤ M.card`.
-/
private lemma find_clean_subfamily {n m r Nram : ℕ} {ε : ℝ}
    (hn1 : 1 ≤ n) (hr1 : 1 ≤ r) (hε : 0 < ε)
    (G : SimpleGraph (Fin n)) (B' : Fin m → Finset (Fin n)) (M : Finset (Fin m))
    (hB'_card : ∀ i, (B' i).card = r)
    (hB'_disj : ∀ i j, i ≠ j → Disjoint (B' i) (B' j))
    (hB'_diam : ∀ i, ∀ a ∈ B' i, ∀ b ∈ B' i, ((diffSet G a b).card : ℝ) < 2 * ε * (n : ℝ))
    (hM_big : 2 * (2 * (4 * (r : ℝ) * ε * (n : ℝ)) + 1) * (Nram : ℝ) ≤ (M.card : ℝ)) :
    ∃ (x : Fin m → Fin n) (I : Finset (Fin m)),
      I ⊆ M ∧ Nram ≤ I.card ∧ (∀ i ∈ I, x i ∈ B' i) ∧
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ a ∈ B' i, ∀ b ∈ B' j, G.Adj a b ↔ G.Adj (x i) (x j)) := by
  classical
  let eM : Fin M.card ≃ M := (Fintype.equivFinOfCardEq (Fintype.card_coe M)).symm
  let BM : Fin M.card → Finset (Fin n) := fun i => B' (eM i).1
  have hBM_card : ∀ i, (BM i).card = r := fun i => hB'_card (eM i).1
  have hBM_ne : ∀ i, (BM i).Nonempty := fun i => Finset.card_pos.mp (by rw [hBM_card i]; omega)
  let xM : Fin M.card → Fin n := fun i => Classical.choose (hBM_ne i)
  have hxM_mem : ∀ i, xM i ∈ BM i := fun i => Classical.choose_spec (hBM_ne i)
  have hBM_disj : ∀ i j, i ≠ j → Disjoint (BM i) (BM j) := by
    intro i j hij
    have hne : (eM i).1 ≠ (eM j).1 := fun h => hij (eM.injective (Subtype.ext h))
    exact hB'_disj _ _ hne
  let Hdirty : SimpleGraph (Fin M.card) := {
    Adj := fun i j => i ≠ j ∧
      ¬ (∀ a ∈ BM i, ∀ b ∈ BM j, G.Adj a b ↔ G.Adj (xM i) (xM j))
    symm := ⟨by
      intro i j ⟨hne, hnot⟩
      refine ⟨hne.symm, fun h => hnot fun a ha b hb => ?_⟩
      have := h b hb a ha
      rw [G.adj_comm b a, G.adj_comm (xM j) (xM i)] at this
      exact this⟩
    loopless := ⟨fun i ⟨hne, _⟩ => hne rfl⟩
  }
  let D : ℝ := 4 * (r : ℝ) * ε * (n : ℝ)
  have hD_pos : 0 < D := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
    positivity
  have hdeg_sum : ∑ i : Fin M.card, (Hdirty.degree i : ℝ) ≤ D * (M.card : ℝ) := by
    have hEqR : (∑ i : Fin M.card, (Hdirty.degree i : ℝ)) =
        (((Finset.univ : Finset (Fin M.card × Fin M.card)).filter fun p =>
          Hdirty.Adj p.1 p.2).card : ℝ) := by
      exact_mod_cast sum_degree_eq_card_adj_pairs Hdirty
    rw [hEqR]
    have hbd := dirty_pairs_bound G BM xM ε hBM_card hxM_mem hBM_disj
      (fun i a ha => hB'_diam (eM i).1 a ha (xM i) (hxM_mem i))
      ((Finset.univ : Finset (Fin M.card × Fin M.card)).filter fun p => Hdirty.Adj p.1 p.2)
      (fun p hp => (Finset.mem_filter.mp hp).2)
    have hrw : 4 * (M.card : ℝ) * (r : ℝ) * ε * (n : ℝ) = D * (M.card : ℝ) := by
      simp only [D]; ring
    linarith
  obtain ⟨I₀, hI₀_ind, hI₀_card⟩ := exists_indepSet_of_sum_deg_le Hdirty D hD_pos hdeg_sum
  have hI₀_ge : Nram ≤ I₀.card := by
    have hpos : (0 : ℝ) < 2 * (2 * D + 1) := by positivity
    have hN_le : (Nram : ℝ) ≤ (I₀.card : ℝ) := by nlinarith
    exact_mod_cast hN_le
  let x : Fin m → Fin n := fun j =>
    if h : j ∈ M then xM (eM.symm ⟨j, h⟩) else ⟨0, hn1⟩
  set I : Finset (Fin m) := I₀.image fun i => (eM i).1
  refine ⟨x, I, ?_, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
    exact (eM i).2
  · rw [Finset.card_image_of_injective _ (fun i₁ i₂ h => eM.injective (Subtype.ext h))]
    exact hI₀_ge
  · intro j hj
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
    simp only [x, (eM i).2, dite_true, Subtype.coe_eta, Equiv.symm_apply_apply]
    exact hxM_mem i
  · intro j₁ hj₁ j₂ hj₂ hjne a ha b hb
    obtain ⟨i₁, hi₁, rfl⟩ := Finset.mem_image.mp hj₁
    obtain ⟨i₂, hi₂, rfl⟩ := Finset.mem_image.mp hj₂
    have hi_ne : i₁ ≠ i₂ := fun h => hjne (by rw [h])
    have hnot : ¬ (i₁ ≠ i₂ ∧ ¬ (∀ a ∈ BM i₁, ∀ b ∈ BM i₂, G.Adj a b ↔ G.Adj (xM i₁) (xM i₂))) :=
      hI₀_ind hi₁ hi₂ hi_ne
    push Not at hnot
    have hclean := hnot hi_ne a ha b hb
    simp only [x, (eM i₁).2, (eM i₂).2, dite_true, Subtype.coe_eta, Equiv.symm_apply_apply]
    exact hclean

/--
Case 2 contradiction for `alon_hajnal`: disjoint small-diameter blocks of size `4^r` inside a
`c`-Ramsey graph yield a clique or independent set of size `> c * log n`.
-/
private lemma alon_hajnal_blocks_contradiction {n d r s t Nram m : ℕ} {c ε : ℝ}
    (hn1 : 1 ≤ n) (hr1 : 1 ≤ r) (hs1 : 1 ≤ s) (ht1 : 1 ≤ t) (hε : 0 < ε)
    (G : SimpleGraph (Fin n)) (hram : G.IsCRamsey c)
    (Bblk : Fin m → Finset (Fin n))
    (hd_ge : 4 ^ r ≤ d)
    (hNram_eq : Nram = Nat.choose (s + t) s)
    (hrs_ge_t : t ≤ r * s)
    (ht_gt : c * Real.log (n : ℝ) < (t : ℝ))
    (hB_card : ∀ i, (Bblk i).card = d)
    (hB_disj : ∀ i j, i ≠ j → Disjoint (Bblk i) (Bblk j))
    (hB_diam : ∀ i, ∀ a ∈ Bblk i, ∀ b ∈ Bblk i, ((diffSet G a b).card : ℝ) < 2 * ε * (n : ℝ))
    (hm_big : 4 * (2 * (4 * (r : ℝ) * ε * (n : ℝ)) + 1) * (Nram : ℝ) ≤ (m : ℝ)) : False := by
  classical
  have hhom_ex : ∀ i : Fin m, ∃ B' : Finset (Fin n),
      B' ⊆ Bblk i ∧ B'.card = r ∧ G.IsHomogeneous (B' : Set (Fin n)) :=
    fun i => ramsey_symm G r hr1 (Bblk i) (by rw [hB_card i]; exact hd_ge)
  let B' : Fin m → Finset (Fin n) := fun i => Classical.choose (hhom_ex i)
  have hB'_sub : ∀ i, B' i ⊆ Bblk i := fun i => (Classical.choose_spec (hhom_ex i)).1
  have hB'_card : ∀ i, (B' i).card = r := fun i => (Classical.choose_spec (hhom_ex i)).2.1
  have hB'_hom : ∀ i, G.IsHomogeneous (B' i : Set (Fin n)) :=
    fun i => (Classical.choose_spec (hhom_ex i)).2.2
  have hB'_disj : ∀ i j, i ≠ j → Disjoint (B' i) (B' j) :=
    fun i j hij => (hB_disj i j hij).mono (hB'_sub i) (hB'_sub j)
  have hB'_diam : ∀ i, ∀ a ∈ B' i, ∀ b ∈ B' i, ((diffSet G a b).card : ℝ) < 2 * ε * (n : ℝ) :=
    fun i a ha b hb => hB_diam i a (hB'_sub i ha) b (hB'_sub i hb)
  set Mclq : Finset (Fin m) := Finset.univ.filter fun i => G.IsClique (B' i : Set (Fin n))
  set Mind : Finset (Fin m) := Finset.univ.filter fun i => G.IsIndepSet (B' i : Set (Fin n))
  have hM_cov : m ≤ Mclq.card + Mind.card := by
    have hsub : (Finset.univ : Finset (Fin m)) ⊆ Mclq ∪ Mind := by
      intro i _
      rcases hB'_hom i with hclq | hind
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hclq⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hind⟩)
    calc m = (Finset.univ : Finset (Fin m)).card := (Fintype.card_fin m).symm
      _ ≤ (Mclq ∪ Mind).card := Finset.card_le_card hsub
      _ ≤ Mclq.card + Mind.card := Finset.card_union_le _ _
  by_cases hM_clq : m ≤ 2 * Mclq.card
  · have hM_big : 2 * (2 * (4 * (r : ℝ) * ε * (n : ℝ)) + 1) * (Nram : ℝ) ≤ (Mclq.card : ℝ) := by
      have h1 : (m : ℝ) ≤ 2 * (Mclq.card : ℝ) := by exact_mod_cast hM_clq
      linarith
    obtain ⟨x, I, hIM, hI_card, hx_mem, hclean⟩ :=
      find_clean_subfamily hn1 hr1 hε G B' Mclq hB'_card hB'_disj hB'_diam hM_big
    have hx_inj : ∀ i ∈ I, ∀ j ∈ I, x i = x j → i = j := by
      intro i hi j hj hEq
      by_contra hij
      exact Finset.disjoint_left.mp (hB'_disj i j hij) (hx_mem i hi) (hEq ▸ hx_mem j hj)
    let Hx : SimpleGraph (Fin m) := {
      Adj := fun i j => i ≠ j ∧ G.Adj (x i) (x j)
      symm := ⟨fun i j ⟨hne, h⟩ => ⟨hne.symm, h.symm⟩⟩
      loopless := ⟨fun i ⟨hne, _⟩ => hne rfl⟩
    }
    rcases ramsey_asymm Hx (s + t) s t rfl hs1 ht1 I (hNram_eq ▸ hI_card) with
      ⟨K, hKI, hK_card, hK_clq⟩ | ⟨J, hJI, hJ_card, hJ_ind⟩
    · set Clq : Finset (Fin n) := K.biUnion B'
      have hClq_card : Clq.card = r * s := by
        rw [Finset.card_biUnion (fun i _ j _ hij => hB'_disj i j hij)]
        simp [hB'_card, hK_card, mul_comm]
      have hClq_is : G.IsClique (Clq : Set (Fin n)) := by
        intro u hu v hv huv
        obtain ⟨i, hiK, hui⟩ := Finset.mem_biUnion.mp hu
        obtain ⟨j, hjK, hvj⟩ := Finset.mem_biUnion.mp hv
        by_cases hij : i = j
        · subst hij
          exact (Finset.mem_filter.mp (hIM (hKI hiK))).2 hui hvj huv
        · exact (hclean i (hKI hiK) j (hKI hjK) hij u hui v hvj).mpr (hK_clq hiK hjK hij).2
      have hle := hram Clq (Or.inl hClq_is)
      rw [Fintype.card_fin, hClq_card] at hle
      have hrs_real : (t : ℝ) ≤ ((r * s : ℕ) : ℝ) := by exact_mod_cast hrs_ge_t
      linarith
    · set Ind : Finset (Fin n) := J.image x
      have hInd_card : Ind.card = t := by
        rw [Finset.card_image_of_injOn (fun i hi j hj h => hx_inj i (hJI hi) j (hJI hj) h)]
        exact hJ_card
      have hInd_is : G.IsIndepSet (Ind : Set (Fin n)) := by
        intro u hu v hv huv
        obtain ⟨i, hiJ, rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨j, hjJ, rfl⟩ := Finset.mem_image.mp hv
        have hij : i ≠ j := fun h => huv (by rw [h])
        have hnot := hJ_ind hiJ hjJ hij
        intro hadj
        exact hnot ⟨hij, hadj⟩
      have hle := hram Ind (Or.inr hInd_is)
      rw [Fintype.card_fin, hInd_card] at hle
      linarith
  · have hM_ind : m ≤ 2 * Mind.card := by omega
    have hM_big : 2 * (2 * (4 * (r : ℝ) * ε * (n : ℝ)) + 1) * (Nram : ℝ) ≤ (Mind.card : ℝ) := by
      have h1 : (m : ℝ) ≤ 2 * (Mind.card : ℝ) := by exact_mod_cast hM_ind
      linarith
    obtain ⟨x, I, hIM, hI_card, hx_mem, hclean⟩ :=
      find_clean_subfamily hn1 hr1 hε G B' Mind hB'_card hB'_disj hB'_diam hM_big
    have hx_inj : ∀ i ∈ I, ∀ j ∈ I, x i = x j → i = j := by
      intro i hi j hj hEq
      by_contra hij
      exact Finset.disjoint_left.mp (hB'_disj i j hij) (hx_mem i hi) (hEq ▸ hx_mem j hj)
    let Hx : SimpleGraph (Fin m) := {
      Adj := fun i j => i ≠ j ∧ G.Adj (x i) (x j)
      symm := ⟨fun i j ⟨hne, h⟩ => ⟨hne.symm, h.symm⟩⟩
      loopless := ⟨fun i ⟨hne, _⟩ => hne rfl⟩
    }
    have hNram_sym : Nat.choose (t + s) t = Nram := by
      rw [hNram_eq, add_comm, Nat.choose_symm_add]
    rcases ramsey_asymm Hx (t + s) t s rfl ht1 hs1 I (hNram_sym.symm ▸ hI_card) with
      ⟨J, hJI, hJ_card, hJ_clq⟩ | ⟨K, hKI, hK_card, hK_ind⟩
    · set Clq : Finset (Fin n) := J.image x
      have hClq_card : Clq.card = t := by
        rw [Finset.card_image_of_injOn (fun i hi j hj h => hx_inj i (hJI hi) j (hJI hj) h)]
        exact hJ_card
      have hClq_is : G.IsClique (Clq : Set (Fin n)) := by
        intro u hu v hv huv
        obtain ⟨i, hiJ, rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨j, hjJ, rfl⟩ := Finset.mem_image.mp hv
        have hij : i ≠ j := fun h => huv (by rw [h])
        exact (hJ_clq hiJ hjJ hij).2
      have hle := hram Clq (Or.inl hClq_is)
      rw [Fintype.card_fin, hClq_card] at hle
      linarith
    · set Ind : Finset (Fin n) := K.biUnion B'
      have hInd_card : Ind.card = r * s := by
        rw [Finset.card_biUnion (fun i _ j _ hij => hB'_disj i j hij)]
        simp [hB'_card, hK_card, mul_comm]
      have hInd_is : G.IsIndepSet (Ind : Set (Fin n)) := by
        intro u hu v hv huv
        obtain ⟨i, hiK, hui⟩ := Finset.mem_biUnion.mp hu
        obtain ⟨j, hjK, hvj⟩ := Finset.mem_biUnion.mp hv
        by_cases hij : i = j
        · subst hij
          exact (Finset.mem_filter.mp (hIM (hKI hiK))).2 hui hvj huv
        · intro hadj
          have hxadj := (hclean i (hKI hiK) j (hKI hjK) hij u hui v hvj).mp hadj
          exact hK_ind hiK hjK hij ⟨hij, hxadj⟩
      have hle := hram Ind (Or.inr hInd_is)
      rw [Fintype.card_fin, hInd_card] at hle
      have hrs_real : (t : ℝ) ≤ ((r * s : ℕ) : ℝ) := by exact_mod_cast hrs_ge_t
      linarith

/--
Case 1 bound for `alon_hajnal`: from a large `ε`-separated set `U` with abstract parameter bounds,
obtain `exp (n * (log n) ^ (-(1 * log (log n))))` pairwise non-isomorphic induced subgraphs.
-/
private lemma alon_hajnal_case1_bound {n d K : ℕ} {ε : ℝ}
    (hn1 : 1 ≤ n) (hd1 : 1 ≤ d) (hε : 0 < ε)
    (G : SimpleGraph (Fin n)) (U : Finset (Fin n))
    (hL_200 : 200 ≤ Real.log (n : ℝ))
    (hLL_K10 : (K : ℝ) + 10 ≤ Real.log (Real.log (n : ℝ)))
    (h2LL : 2 * Real.log (Real.log (n : ℝ)) ≤ (1 / 20 : ℝ) * Real.log (n : ℝ))
    (hd_ub : (d : ℝ) ≤ 16 * (Real.log (n : ℝ)) ^ K)
    (h2d_ub : 2 * (d : ℝ) ≤ Real.exp (0.1 * Real.log (n : ℝ)))
    (h1_eps : 1 / ε ≤ Real.exp (0.45 * Real.log (n : ℝ)))
    (hU_card : (n : ℝ) ≤ 2 * (d : ℝ) * (U.card : ℝ))
    (hU_sep : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → ε * (n : ℝ) ≤ ((diffSet G u v).card : ℝ)) :
    HasManyNonIsomorphicInducedSubgraphs G
      (Real.exp ((n : ℝ) * Real.log (n : ℝ) ^ (-(1 * Real.log (Real.log (n : ℝ)))))) := by
  classical
  set L : ℝ := Real.log (n : ℝ)
  set LL : ℝ := Real.log L
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hL_pos : 0 < L := by linarith
  have hLL_pos : 0 < LL := by
    have : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
    linarith
  obtain ⟨A, hA_card, hA_loc⟩ := exists_locating_set hn1 G U ε hε hU_sep
  set U' : Finset (Fin n) := U \ A
  have hdisj : Disjoint A U' := Finset.disjoint_sdiff
  have hloc' : ∀ u ∈ U', ∀ v ∈ U', u ≠ v → ∃ a ∈ A, ¬ (G.Adj u a ↔ G.Adj v a) :=
    fun u hu v hv huv => hA_loc u (Finset.mem_sdiff.mp hu).1 v (Finset.mem_sdiff.mp hv).1 huv
  refine hasMany_mono (hasMany_of_locating_set hn1 G A U' hdisj hloc') ?_
  have hrhs : ((2 : ℝ) ^ U'.card) / ((n : ℝ) ^ A.card) =
      Real.exp ((U'.card : ℝ) * Real.log 2 - (A.card : ℝ) * L) := by
    rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul,
      Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_log hn_pos]
  rw [hrhs]
  apply Real.exp_le_exp.mpr
  have hU'_card : (n : ℝ) / (2 * (d : ℝ)) - (A.card : ℝ) ≤ (U'.card : ℝ) := by
    have h1 : U.card ≤ U'.card + A.card := by
      calc U.card ≤ (U' ∪ A).card := Finset.card_le_card (by
            intro x hx
            by_cases hxA : x ∈ A
            · exact Finset.mem_union_right _ hxA
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxA⟩))
        _ ≤ U'.card + A.card := Finset.card_union_le _ _
    have h1R : (U.card : ℝ) ≤ (U'.card : ℝ) + (A.card : ℝ) := by exact_mod_cast h1
    have hU_lb : (n : ℝ) / (2 * (d : ℝ)) ≤ (U.card : ℝ) := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (d : ℝ))]
      linarith
    linarith
  have hA_term : (A.card : ℝ) * (L + Real.log 2) ≤ Real.exp (0.6 * L) := by
    have hA_le : (A.card : ℝ) ≤ 3 * L * Real.exp (0.45 * L) := by
      have h1 : 2 * L / ε = 2 * L * (1 / ε) := by ring
      have h2 : (1 : ℝ) ≤ L * Real.exp (0.45 * L) := by
        have : 1 ≤ Real.exp (0.45 * L) := Real.one_le_exp (by positivity)
        nlinarith
      calc (A.card : ℝ) ≤ 2 * L / ε + 1 := hA_card
        _ = 2 * L * (1 / ε) + 1 := by rw [h1]
        _ ≤ 2 * L * Real.exp (0.45 * L) + L * Real.exp (0.45 * L) := by
          have := mul_le_mul_of_nonneg_left h1_eps (by positivity : (0 : ℝ) ≤ 2 * L)
          linarith
        _ = 3 * L * Real.exp (0.45 * L) := by ring
    have hL2 : L + Real.log 2 ≤ 2 * L := by have := log_two_le_one; linarith
    have hprod : (A.card : ℝ) * (L + Real.log 2) ≤ 6 * L ^ 2 * Real.exp (0.45 * L) := by
      have h1 := mul_le_mul hA_le hL2 (by positivity) (by positivity)
      linarith
    have h6L2 : 6 * L ^ 2 ≤ Real.exp (0.15 * L) := by
      have h1 : 6 * L ^ 2 = Real.exp (Real.log 6 + 2 * LL) := by
        rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 6),
          show (2 : ℝ) * LL = ((2 : ℕ) : ℝ) * LL by norm_num,
          Real.exp_nat_mul, Real.exp_log hL_pos]
      rw [h1]
      apply Real.exp_le_exp.mpr
      have h6 := log_six_lt_two
      linarith
    calc (A.card : ℝ) * (L + Real.log 2) ≤ 6 * L ^ 2 * Real.exp (0.45 * L) := hprod
      _ ≤ Real.exp (0.15 * L) * Real.exp (0.45 * L) :=
        mul_le_mul_of_nonneg_right h6L2 (Real.exp_pos _).le
      _ = Real.exp (0.6 * L) := by rw [← Real.exp_add]; congr 1; ring
  have hmain_lb : (n : ℝ) / (8 * (d : ℝ)) ≤
      (U'.card : ℝ) * Real.log 2 - (A.card : ℝ) * L := by
    have hnd_big : Real.exp (0.6 * L) ≤ (n : ℝ) / (8 * (d : ℝ)) := by
      have hn_eq : (n : ℝ) = Real.exp L := (Real.exp_log hn_pos).symm
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 8 * (d : ℝ))]
      have h8d : 8 * (d : ℝ) ≤ 4 * Real.exp (0.1 * L) := by linarith
      have h4 : (4 : ℝ) ≤ Real.exp (0.3 * L) := by
        have h1 : (4 : ℝ) ≤ 0.3 * L + 1 := by linarith
        exact h1.trans (by linarith [Real.add_one_le_exp (0.3 * L)])
      calc Real.exp (0.6 * L) * (8 * (d : ℝ))
          ≤ Real.exp (0.6 * L) * (4 * Real.exp (0.1 * L)) :=
            mul_le_mul_of_nonneg_left h8d (Real.exp_pos _).le
        _ ≤ Real.exp (0.6 * L) * (Real.exp (0.3 * L) * Real.exp (0.1 * L)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le)
              (Real.exp_pos _).le
        _ = Real.exp L := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        _ = (n : ℝ) := hn_eq.symm
    have hlog2 := log_two_ge_half
    have hhalf_eq : (n : ℝ) / (4 * (d : ℝ)) = (n : ℝ) / (2 * (d : ℝ)) * (1 / 2) := by ring
    have h1 : (n : ℝ) / (4 * (d : ℝ)) ≤ (n : ℝ) / (2 * (d : ℝ)) * Real.log 2 := by
      rw [hhalf_eq]
      exact mul_le_mul_of_nonneg_left hlog2 (by positivity)
    have h2 : (n : ℝ) / (4 * (d : ℝ)) = (n : ℝ) / (8 * (d : ℝ)) + (n : ℝ) / (8 * (d : ℝ)) := by ring
    nlinarith
  have htarget_le : (n : ℝ) * L ^ (-(1 * LL)) ≤ (n : ℝ) / (8 * (d : ℝ)) := by
    rw [one_mul, Real.rpow_def_of_pos hL_pos, div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ hn_pos.le
    rw [le_inv_comm₀ (Real.exp_pos _) (by positivity : (0 : ℝ) < 8 * (d : ℝ))]
    have h8d_ub : 8 * (d : ℝ) ≤ 128 * L ^ K := by linarith
    have h128 : (128 : ℝ) * L ^ K = Real.exp (Real.log 128 + (K : ℝ) * LL) := by
      rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 128),
        Real.exp_nat_mul, Real.exp_log hL_pos]
    have hinv : (Real.exp (LL * -LL))⁻¹ = Real.exp (LL * LL) := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [hinv]
    refine h8d_ub.trans ?_
    rw [h128]
    apply Real.exp_le_exp.mpr
    have hlog128 : Real.log 128 ≤ 5 := by
      have h1 : (128 : ℝ) ≤ Real.exp 5 := by
        have he : (2.7 : ℝ) < Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
        have h2 : (2.7 : ℝ) ^ 5 < (Real.exp 1) ^ 5 := pow_lt_pow_left₀ he (by norm_num) (by norm_num)
        have h3 : (Real.exp 1) ^ 5 = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
        norm_num at h2
        linarith
      calc Real.log 128 ≤ Real.log (Real.exp 5) := Real.log_le_log (by norm_num) h1
        _ = 5 := Real.log_exp 5
    have hK_mul : (K : ℝ) * LL + 10 * LL ≤ LL * LL := by
      have := mul_le_mul_of_nonneg_right hLL_K10 hLL_pos.le
      linarith
    have hLL_ge1 : (1 : ℝ) ≤ LL := by
      have : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
      linarith
    linarith
  exact htarget_le.trans hmain_lb

/--
Alon and Hajnal [AlHa91] proved that $G$ must contain at least
$$\exp\left(n(\log n)^{-O(\log\log n)}\right)$$
many non-isomorphic induced subgraphs.
-/
theorem erdos_1036.variants.alon_hajnal :
    ∀ c : ℝ, 0 < c → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
      G.IsCRamsey c →
        HasManyNonIsomorphicInducedSubgraphs G
          (Real.exp ((n : ℝ) * Real.log (n : ℝ) ^ (-(C * Real.log (Real.log (n : ℝ)))))) := by
  classical
  intro c hc
  refine ⟨1, by norm_num, ?_⟩
  let K : ℕ := Nat.ceil (4 * c * Real.log 4) + 1
  let M_LL : ℝ := max (10 * (|Real.log (c + 2)| + 1)) (max ((K : ℝ) + 10) 20)
  let M_L : ℝ := max (Real.exp M_LL)
    (max (2 * (40 * ((K : ℝ) + 4)) ^ 2)
      (max (200 * (|Real.log (4 * c + 2)| + 10)) (max (12 / c + 100) 200)))
  filter_upwards [eventually_log_ge M_L, eventually_ge_atTop 10] with n hL_ge hn10 G hram
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  set L : ℝ := Real.log (n : ℝ)
  set LL : ℝ := Real.log L
  have hL_200 : 200 ≤ L :=
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _)))).trans hL_ge
  have hL_pos : 0 < L := by linarith
  have hLL_ge : M_LL ≤ LL := by
    have h1 : Real.exp M_LL ≤ L := (le_max_left _ _).trans hL_ge
    calc M_LL = Real.log (Real.exp M_LL) := (Real.log_exp _).symm
      _ ≤ Real.log L := Real.log_le_log (Real.exp_pos _) h1
  have hLL_20 : 20 ≤ LL := (le_trans (le_max_right _ _) (le_max_right _ _)).trans hLL_ge
  have hLL_pos : 0 < LL := by linarith
  have hLL_K10 : (K : ℝ) + 10 ≤ LL := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hLL_ge
  have hLL_K : ((K : ℝ) + 4) * LL ≤ (1 / 40 : ℝ) * L := by
    have hMpos : (0 : ℝ) < 40 * ((K : ℝ) + 4) := by positivity
    have hL_big : 2 * (40 * ((K : ℝ) + 4)) ^ 2 ≤ L :=
      (le_trans (le_max_left _ _) (le_max_right _ _)).trans hL_ge
    have h1 := (le_div_iff₀ hMpos).mp (log_le_div_of_ge hMpos hL_big)
    linarith
  have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
  have h2LL : 2 * LL ≤ (1 / 20 : ℝ) * L := by
    have h1 : 2 * LL ≤ ((K : ℝ) + 4) * LL :=
      mul_le_mul_of_nonneg_right (by linarith) hLL_pos.le
    linarith
  -- Construct integer parameters t, r, s, d, Nram and real parameter ε.
  set t : ℕ := Nat.floor (c * L) + 1 with ht_def
  have ht1 : 1 ≤ t := by omega
  have ht_gt : c * L < (t : ℝ) := by simpa [ht_def] using Nat.lt_floor_add_one (c * L)
  have ht_le : (t : ℝ) ≤ c * L + 1 := by
    have hfl : (Nat.floor (c * L) : ℝ) ≤ c * L := Nat.floor_le (by positivity)
    rw [ht_def]; push_cast; linarith
  set r : ℕ := Nat.ceil (4 * c * LL) + 1 with hr_def
  have hr1 : 1 ≤ r := by omega
  have hr_gt : 4 * c * LL < (r : ℝ) := by
    have h1 : 4 * c * LL ≤ (Nat.ceil (4 * c * LL) : ℝ) := Nat.le_ceil _
    rw [hr_def]; push_cast; linarith
  have hr_le : (r : ℝ) ≤ 4 * c * LL + 2 := by
    have h1 : (Nat.ceil (4 * c * LL) : ℝ) < 4 * c * LL + 1 := Nat.ceil_lt_add_one (by positivity)
    rw [hr_def]; push_cast; linarith
  set s : ℕ := (t + r - 1) / r with hs_def
  have hs1 : 1 ≤ s := Nat.div_pos (by omega : r ≤ t + r - 1) (by omega)
  have hrs_ge_t : t ≤ r * s := by
    have hdm := Nat.div_add_mod (t + r - 1) r
    have hmod : (t + r - 1) % r < r := Nat.mod_lt _ (by omega)
    rw [← hs_def] at hdm
    omega
  have hs_le : (s : ℝ) ≤ L / (3 * LL) := by
    have hs_nat : s * r ≤ t + r - 1 := by
      rw [hs_def, mul_comm]
      exact Nat.mul_div_le (t + r - 1) r
    have hs_real : (s : ℝ) * (r : ℝ) ≤ (t : ℝ) + (r : ℝ) := by
      have : s * r ≤ t + r := by omega
      exact_mod_cast this
    have hs_div : (s : ℝ) ≤ (t : ℝ) / (r : ℝ) + 1 := by
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
      rw [div_add_one hr_pos.ne', le_div_iff₀ hr_pos]
      linarith
    have htr : (t : ℝ) / (r : ℝ) ≤ (c * L + 1) / (4 * c * LL) := by
      have h1 : (t : ℝ) / (r : ℝ) ≤ (c * L + 1) / (r : ℝ) :=
        div_le_div_of_nonneg_right ht_le (Nat.cast_nonneg r)
      have h2 : (c * L + 1) / (r : ℝ) ≤ (c * L + 1) / (4 * c * LL) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hr_gt.le
      exact h1.trans h2
    have hL_c : 12 / c + 100 ≤ L :=
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _)))).trans hL_ge
    have h1c : 1 / (4 * c * LL) ≤ L / (24 * LL) := by
      have hcL : 12 ≤ c * L := by
        have h1 : 12 / c ≤ L := by linarith
        have h2 := (div_le_iff₀ hc).mp h1
        linarith
      rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 4 * c * LL) (by positivity : (0 : ℝ) < 24 * LL)]
      have hmul := mul_le_mul_of_nonneg_right hcL (by positivity : (0 : ℝ) ≤ 4 * LL)
      linarith
    have h1_le : (1 : ℝ) ≤ L / (24 * LL) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 24 * LL)]
      have h1 : 4 * LL ≤ ((K : ℝ) + 4) * LL :=
        mul_le_mul_of_nonneg_right (by linarith) hLL_pos.le
      linarith
    have hsplit : (c * L + 1) / (4 * c * LL) = L / (4 * LL) + 1 / (4 * c * LL) := by
      field_simp
    calc (s : ℝ) ≤ (t : ℝ) / (r : ℝ) + 1 := hs_div
      _ ≤ L / (4 * LL) + 1 / (4 * c * LL) + 1 := by linarith
      _ ≤ L / (4 * LL) + L / (24 * LL) + L / (24 * LL) := by linarith
      _ = L / (3 * LL) := by field_simp; ring
  set d : ℕ := 4 ^ r with hd_def
  have hd1 : 1 ≤ d := Nat.one_le_pow r 4 (by norm_num)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hd_ub : (d : ℝ) ≤ 16 * L ^ K := by
    have h1 : (d : ℝ) = Real.exp ((r : ℝ) * Real.log 4) := by
      rw [hd_def]; push_cast
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
    have h2 : 16 * L ^ K = Real.exp (2 * Real.log 4 + (K : ℝ) * LL) := by
      rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log hL_pos]
      have h16 : Real.exp (2 * Real.log 4) = 16 := by
        rw [show (2 : ℝ) * Real.log 4 = ((2 : ℕ) : ℝ) * Real.log 4 by norm_num,
          Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
        norm_num
      rw [h16]
    rw [h1, h2]
    apply Real.exp_le_exp.mpr
    have hK_ge : 4 * c * Real.log 4 ≤ (K : ℝ) := by
      have h := Nat.le_ceil (4 * c * Real.log 4)
      push_cast [K]; linarith
    have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have hmul1 : (r : ℝ) * Real.log 4 ≤ (4 * c * LL + 2) * Real.log 4 :=
      mul_le_mul_of_nonneg_right hr_le hlog4_pos.le
    have hmul2 : (4 * c * Real.log 4) * LL ≤ (K : ℝ) * LL :=
      mul_le_mul_of_nonneg_right hK_ge hLL_pos.le
    linarith
  set Nram : ℕ := Nat.choose (s + t) s with hNram_def
  have hNram1 : 1 ≤ Nram := Nat.choose_pos (by omega)
  have hNram_pos : (0 : ℝ) < (Nram : ℝ) := by exact_mod_cast hNram1
  have hNram_ub : (Nram : ℝ) ≤ Real.exp (0.4 * L) := by
    have hch_pow : Nram ≤ (s + t) ^ s := Nat.choose_le_pow (s + t) s
    have hst_le : ((s + t : ℕ) : ℝ) ≤ (c + 2) * L := by
      push_cast
      have h1 : L / (3 * LL) ≤ L := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < 3 * LL)]
        have : (1 : ℝ) ≤ 3 * LL := by linarith
        exact le_mul_of_one_le_right hL_pos.le this
      linarith
    have hpow_le : (Nram : ℝ) ≤ ((c + 2) * L) ^ s := by
      have h1 : (Nram : ℝ) ≤ ((s + t : ℕ) : ℝ) ^ s := by exact_mod_cast hch_pow
      exact h1.trans (pow_le_pow_left₀ (by positivity) hst_le s)
    have hpow_exp : ((c + 2) * L) ^ s = Real.exp ((s : ℝ) * (Real.log (c + 2) + LL)) := by
      rw [Real.exp_nat_mul, ← Real.log_mul (by positivity : c + 2 ≠ 0) hL_pos.ne',
        Real.exp_log (by positivity)]
    rw [hpow_exp] at hpow_le
    refine hpow_le.trans (Real.exp_le_exp.mpr ?_)
    have habs : 10 * (|Real.log (c + 2)| + 1) ≤ LL := (le_max_left _ _).trans hLL_ge
    have hlog_c2 : Real.log (c + 2) ≤ (1 / 5 : ℝ) * LL := by
      have := le_abs_self (Real.log (c + 2)); linarith
    have hlog_c2_lb : 0 ≤ Real.log (c + 2) + LL := by
      have := neg_abs_le (Real.log (c + 2)); linarith
    calc (s : ℝ) * (Real.log (c + 2) + LL)
        ≤ (L / (3 * LL)) * ((6 / 5 : ℝ) * LL) :=
          mul_le_mul hs_le (by linarith) hlog_c2_lb (by positivity)
      _ = 0.4 * L := by field_simp; ring
  set ε : ℝ := 1 / (128 * (d : ℝ) * (r : ℝ) * (Nram : ℝ)) with hε_def
  have hε_pos : 0 < ε := by positivity
  have hdr_ub : 128 * (d : ℝ) * (r : ℝ) ≤ Real.exp (0.05 * L) := by
    have hr_L : (r : ℝ) ≤ (4 * c + 2) * L := by
      have hLL_L : LL ≤ L := by have := Real.log_le_sub_one_of_pos hL_pos; linarith
      have h1 : 4 * c * LL ≤ 4 * c * L := mul_le_mul_of_nonneg_left hLL_L (by positivity)
      linarith
    have hprod : 128 * (d : ℝ) * (r : ℝ) ≤ 2048 * (4 * c + 2) * L ^ (K + 1) := by
      have h1 : 128 * (d : ℝ) * (r : ℝ) ≤ 128 * (16 * L ^ K) * ((4 * c + 2) * L) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hd_ub (by norm_num)) hr_L (by positivity) (by positivity)
      calc 128 * (d : ℝ) * (r : ℝ) ≤ 128 * (16 * L ^ K) * ((4 * c + 2) * L) := h1
        _ = 2048 * (4 * c + 2) * L ^ (K + 1) := by rw [pow_succ]; ring
    have hexp_eq : 2048 * (4 * c + 2) * L ^ (K + 1) =
        Real.exp (Real.log 2048 + Real.log (4 * c + 2) + ((K + 1 : ℕ) : ℝ) * LL) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul,
        Real.exp_log (by norm_num : (0 : ℝ) < 2048),
        Real.exp_log (by positivity : (0 : ℝ) < 4 * c + 2),
        Real.exp_log hL_pos]
    rw [hexp_eq] at hprod
    refine hprod.trans (Real.exp_le_exp.mpr ?_)
    have hlog2048 : Real.log 2048 ≤ 8 := by
      have h8 : (2048 : ℝ) ≤ Real.exp 8 := by
        have he : (2.7 : ℝ) < Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
        have h1 : (2.7 : ℝ) ^ 8 < (Real.exp 1) ^ 8 := pow_lt_pow_left₀ he (by norm_num) (by norm_num)
        have h2 : (Real.exp 1) ^ 8 = Real.exp 8 := by rw [← Real.exp_nat_mul]; norm_num
        norm_num at h1; linarith
      calc Real.log 2048 ≤ Real.log (Real.exp 8) := Real.log_le_log (by norm_num) h8
        _ = 8 := Real.log_exp 8
    have hLc4 : 200 * (|Real.log (4 * c + 2)| + 10) ≤ L :=
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans hL_ge
    have hlogc4 : Real.log (4 * c + 2) + 8 ≤ (1 / 200 : ℝ) * L := by
      have := le_abs_self (Real.log (4 * c + 2)); linarith
    have hK1_LL : ((K + 1 : ℕ) : ℝ) * LL ≤ (1 / 40 : ℝ) * L := by
      have heq : ((K + 1 : ℕ) : ℝ) * LL = ((K : ℝ) + 4) * LL - 3 * LL := by push_cast; ring
      linarith
    linarith
  have h1_eps : 1 / ε ≤ Real.exp (0.45 * L) := by
    have h1 : 1 / ε = 128 * (d : ℝ) * (r : ℝ) * (Nram : ℝ) := by
      rw [hε_def]; field_simp
    rw [h1]
    calc 128 * (d : ℝ) * (r : ℝ) * (Nram : ℝ)
        ≤ Real.exp (0.05 * L) * Real.exp (0.4 * L) :=
          mul_le_mul hdr_ub hNram_ub (by positivity) (by positivity)
      _ = Real.exp (0.45 * L) := by rw [← Real.exp_add]; congr 1; ring
  have h2d_ub : 2 * (d : ℝ) ≤ Real.exp (0.1 * L) := by
    have hr1R : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
    have h1 : 2 * (d : ℝ) ≤ 128 * (d : ℝ) * (r : ℝ) := by
      have : 2 * (d : ℝ) ≤ 128 * (d : ℝ) := by linarith
      exact this.trans (le_mul_of_one_le_right (by positivity) hr1R)
    exact h1.trans (hdr_ub.trans (Real.exp_le_exp.mpr (by linarith)))
  rcases exists_separated_or_blocks hn1 G d hd1 ε hε_pos with
    ⟨U, hU_card, hU_sep⟩ | ⟨m, Bblk, hm_card, hB_card, hB_disj, hB_diam⟩
  · exact alon_hajnal_case1_bound hn1 hd1 hε_pos G U hL_200 hLL_K10 h2LL hd_ub h2d_ub h1_eps
      hU_card hU_sep
  · exfalso
    have hD_eq : 4 * (r : ℝ) * ε * (n : ℝ) = (n : ℝ) / (32 * (d : ℝ) * (Nram : ℝ)) := by
      rw [hε_def]
      have hr_ne : (r : ℝ) ≠ 0 := by positivity
      field_simp; ring
    have h1_le_2D : 1 ≤ 2 * (4 * (r : ℝ) * ε * (n : ℝ)) := by
      rw [hD_eq]
      have h1 : 16 * (d : ℝ) * (Nram : ℝ) ≤ (n : ℝ) := by
        have hr1R : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
        have hdn : 16 * (d : ℝ) * (Nram : ℝ) ≤ 1 / ε := by
          have h1eq : 1 / ε = 128 * (d : ℝ) * (r : ℝ) * (Nram : ℝ) := by
            rw [hε_def]; field_simp
          rw [h1eq]
          have hmul : 16 * (d : ℝ) * (Nram : ℝ) ≤ 128 * (d : ℝ) * (Nram : ℝ) := by
            have : (0 : ℝ) ≤ (d : ℝ) * (Nram : ℝ) := by positivity
            linarith
          have hmul2 : 128 * (d : ℝ) * (Nram : ℝ) * 1 ≤ 128 * (d : ℝ) * (Nram : ℝ) * (r : ℝ) :=
            mul_le_mul_of_nonneg_left hr1R (by positivity)
          linarith
        have h3 : Real.exp (0.45 * L) ≤ (n : ℝ) := by
          rw [← Real.exp_log hn_pos]
          exact Real.exp_le_exp.mpr (by linarith)
        linarith
      have hrew : 2 * ((n : ℝ) / (32 * (d : ℝ) * (Nram : ℝ))) =
          (n : ℝ) / (16 * (d : ℝ) * (Nram : ℝ)) := by ring
      rw [hrew, one_le_div (by positivity : (0 : ℝ) < 16 * (d : ℝ) * (Nram : ℝ))]
      exact h1
    have hm_big : 4 * (2 * (4 * (r : ℝ) * ε * (n : ℝ)) + 1) * (Nram : ℝ) ≤ (m : ℝ) := by
      have h1 : 4 * (2 * (4 * (r : ℝ) * ε * (n : ℝ)) + 1) ≤
          16 * (4 * (r : ℝ) * ε * (n : ℝ)) := by linarith
      have h2 : 16 * (4 * (r : ℝ) * ε * (n : ℝ)) * (Nram : ℝ) = (n : ℝ) / (2 * (d : ℝ)) := by
        rw [hD_eq]; field_simp; ring
      have hm_lb : (n : ℝ) / (2 * (d : ℝ)) ≤ (m : ℝ) := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (d : ℝ))]
        linarith
      calc 4 * (2 * (4 * (r : ℝ) * ε * (n : ℝ)) + 1) * (Nram : ℝ)
          ≤ 16 * (4 * (r : ℝ) * ε * (n : ℝ)) * (Nram : ℝ) :=
            mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg Nram)
        _ = (n : ℝ) / (2 * (d : ℝ)) := h2
        _ ≤ (m : ℝ) := hm_lb
    exact alon_hajnal_blocks_contradiction hn1 hr1 hs1 ht1 hε_pos G hram Bblk
      (by rw [hd_def]) hNram_def hrs_ge_t ht_gt hB_card hB_disj hB_diam hm_big

end Erdos1036
