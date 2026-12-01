module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

open SimpleGraph

namespace Erdos1010

section RademacherHelpers

open scoped Classical

/-- Mantel's theorem: any graph on `n` vertices with at least `n ^ 2 / 4 + 1` edges
contains a triangle. -/
private lemma exists_triangle_of_card_edgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hE : Fintype.card V ^ 2 / 4 + 1 ≤ G.edgeFinset.card) :
    (G.cliqueFinset 3).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty, SimpleGraph.cliqueFinset_eq_empty_iff] at h
  have hle : G.edgeFinset.card ≤ SimpleGraph.turanNumber (Fintype.card V) 2 :=
    h.card_edgeFinset_le
  rw [SimpleGraph.turanNumber_two] at hle
  omega

/-- Any graph with at least `m` edges has a spanning subgraph with exactly `m` edges. -/
private lemma exists_subgraph_card_edgeFinset_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    {m : ℕ} (hm : m ≤ G.edgeFinset.card) :
    ∃ G' : SimpleGraph V, G' ≤ G ∧ G'.edgeFinset.card = m := by
  obtain ⟨s, hs, hscard⟩ := Finset.exists_subset_card_eq hm
  refine ⟨SimpleGraph.fromEdgeSet (s : Set (Sym2 V)), ?_, ?_⟩
  · rw [← SimpleGraph.edgeFinset_subset_edgeFinset]
    intro e he
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet] at he
    exact hs (Finset.mem_coe.mp he.1)
  · have hEq : (SimpleGraph.fromEdgeSet (s : Set (Sym2 V))).edgeFinset = s := by
      ext e
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff,
        Finset.mem_coe]
      exact ⟨fun h => h.1, fun h => ⟨h, G.not_isDiag_of_mem_edgeFinset (hs h)⟩⟩
    exact (congrArg Finset.card
      (congrArg (@SimpleGraph.edgeFinset V (SimpleGraph.fromEdgeSet (s : Set (Sym2 V))))
        (Subsingleton.elim _ _))).trans ((congrArg Finset.card hEq).trans hscard)

/-- Deleting an edge belonging to a triangle reduces the edge count by `1` and strictly reduces
the triangle count. -/
private lemma exists_deleteEdge_of_triangle {V : Type*} [Fintype V] (G : SimpleGraph V)
    {T : Finset V} (hT : T ∈ G.cliqueFinset 3) :
    ∃ G' : SimpleGraph V,
      G'.edgeFinset.card + 1 = G.edgeFinset.card ∧
      (G'.cliqueFinset 3).card + 1 ≤ (G.cliqueFinset 3).card := by
  have hTclique : G.IsNClique 3 T := (SimpleGraph.mem_cliqueFinset_iff).mp hT
  have hcard : 1 < T.card := by rw [hTclique.card_eq]; omega
  obtain ⟨u, hu, w, hw, huw⟩ := Finset.one_lt_card.mp hcard
  have hadj : G.Adj u w := hTclique.isClique hu hw huw
  let e : Sym2 V := s(u, w)
  have he : e ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hadj
  refine ⟨G.deleteEdges ({e} : Set (Sym2 V)), ?_, ?_⟩
  · rw [← Finset.card_erase_add_one he]
    congr 2
    ext x
    simp [SimpleGraph.edgeSet_deleteEdges, and_comm]
  · let G' : SimpleGraph V := G.deleteEdges ({e} : Set (Sym2 V))
    have htri : (G'.cliqueFinset 3).card + 1 ≤ (G.cliqueFinset 3).card := by
      calc (G'.cliqueFinset 3).card + 1
          ≤ ((G.cliqueFinset 3).erase T).card + 1 := by
            refine Nat.add_le_add_right (Finset.card_le_card ?_) 1
            intro S hS
            rw [SimpleGraph.mem_cliqueFinset_iff] at hS
            refine Finset.mem_erase.mpr ⟨?_, SimpleGraph.mem_cliqueFinset_iff.mpr
              (hS.mono (G.deleteEdges_le _))⟩
            rintro rfl
            have hG'adj : G'.Adj u w := hS.isClique hu hw huw
            rw [SimpleGraph.deleteEdges_adj] at hG'adj
            exact hG'adj.2 (Set.mem_singleton e)
        _ = (G.cliqueFinset 3).card := Finset.card_erase_add_one hT
    exact (congrArg (fun (d : DecidableRel G'.Adj) =>
      (@SimpleGraph.cliqueFinset V G' _ _ d 3).card + 1 ≤ (G.cliqueFinset 3).card)
      (Subsingleton.elim _ _)).mp htri

/-- Cardinality of `{w : V | w ≠ v}` is `Fintype.card V - 1`. -/
private lemma card_subtype_ne {V : Type*} [Fintype V] (v : V) :
    Fintype.card {w : V | w ≠ v} = Fintype.card V - 1 := by
  have h1 : Fintype.card {w : V | w ≠ v} = (Finset.univ.erase v).card := by
    rw [Fintype.card_subtype]
    congr 1
    ext w
    simp
  rw [h1, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]

/-- Deleting a vertex `v` removes `G.degree v` edges from the induced subgraph on `{w | w ≠ v}`. -/
private lemma card_edgeFinset_induce_ne {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V)
    (H : SimpleGraph {w : V | w ≠ v}) (hH : H = G.induce {w : V | w ≠ v}) :
    H.edgeFinset.card + G.degree v = G.edgeFinset.card := by
  have hinj : Function.Injective (Sym2.map (Subtype.val : {w : V | w ≠ v} → V)) :=
    Sym2.map.injective Subtype.val_injective
  have himg :
      H.edgeFinset.image (Sym2.map (Subtype.val : {w : V | w ≠ v} → V)) =
      G.edgeFinset \ G.incidenceFinset v := by
    ext e
    induction e using Sym2.inductionOn with
    | hf a b =>
      simp only [Finset.mem_image, Finset.mem_sdiff, SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_incidenceFinset, SimpleGraph.mem_edgeSet]
      constructor
      · rintro ⟨x, hx, hxe⟩
        induction x using Sym2.inductionOn with
        | hf x₁ x₂ =>
          simp only [Sym2.map_mk] at hxe
          have hHadj : G.Adj x₁.val x₂.val := by
            rw [hH] at hx
            exact hx
          have hne1 : x₁.val ≠ v := x₁.property
          have hne2 : x₂.val ≠ v := x₂.property
          rw [Sym2.eq_iff] at hxe
          rcases hxe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · refine ⟨hHadj, fun h => ?_⟩
            rcases Sym2.mem_iff.mp h.2 with h1 | h2
            · exact hne1 h1.symm
            · exact hne2 h2.symm
          · refine ⟨hHadj.symm, fun h => ?_⟩
            rcases Sym2.mem_iff.mp h.2 with h1 | h2
            · exact hne2 h1.symm
            · exact hne1 h2.symm
      · rintro ⟨hab, hni⟩
        have ha : a ≠ v := fun h => hni ⟨hab, Sym2.mem_iff.mpr (Or.inl h.symm)⟩
        have hb : b ≠ v := fun h => hni ⟨hab, Sym2.mem_iff.mpr (Or.inr h.symm)⟩
        refine ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ?_, rfl⟩
        rw [hH]
        exact hab
  have h1 : H.edgeFinset.card = (G.edgeFinset \ G.incidenceFinset v).card := by
    rw [← himg, Finset.card_image_of_injective _ hinj]
  have hsub : G.incidenceFinset v ⊆ G.edgeFinset := G.incidenceFinset_subset v
  rw [h1, ← G.card_incidenceFinset_eq_degree v, Finset.card_sdiff_add_card_eq_card hsub]

/-- Every triangle in `G.induce {w | w ≠ v}` maps injectively to a triangle in `G`. -/
private lemma card_cliqueFinset_induce_ne_le {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V)
    (H : SimpleGraph {w : V | w ≠ v}) (hH : H = G.induce {w : V | w ≠ v}) :
    (H.cliqueFinset 3).card ≤ (G.cliqueFinset 3).card := by
  let emb : {w : V | w ≠ v} ↪ V := Function.Embedding.subtype _
  have hinj : Function.Injective (Finset.map emb) := Finset.map_injective emb
  rw [← Finset.card_image_of_injective _ hinj]
  refine Finset.card_le_card ?_
  intro S hS
  obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hS
  rw [SimpleGraph.mem_cliqueFinset_iff] at hT ⊢
  rw [hH] at hT
  exact (SimpleGraph.isNClique_induce_iff {w : V | w ≠ v} T 3).mp hT

/-- If `v` belongs to a triangle `T` of `G`, then deleting `v` strictly decreases the number
of triangles. -/
private lemma card_cliqueFinset_induce_ne_add_one_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    (v : V) (H : SimpleGraph {w : V | w ≠ v}) (hH : H = G.induce {w : V | w ≠ v})
    {T : Finset V} (hT : T ∈ G.cliqueFinset 3) (hv : v ∈ T) :
    (H.cliqueFinset 3).card + 1 ≤ (G.cliqueFinset 3).card := by
  let emb : {w : V | w ≠ v} ↪ V := Function.Embedding.subtype _
  have hinj : Function.Injective (Finset.map emb) := Finset.map_injective emb
  have hsub :
      (H.cliqueFinset 3).image (Finset.map emb) ⊆ (G.cliqueFinset 3).erase T := by
    intro S hS
    obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hS
    refine Finset.mem_erase.mpr ⟨?_, ?_⟩
    · intro hEq
      have hv' : v ∈ U.map emb := hEq ▸ hv
      obtain ⟨x, -, hx⟩ := Finset.mem_map.mp hv'
      exact x.property hx
    · rw [SimpleGraph.mem_cliqueFinset_iff] at hU ⊢
      rw [hH] at hU
      exact (SimpleGraph.isNClique_induce_iff {w : V | w ≠ v} U 3).mp hU
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_erase_of_mem hT] at hle
  have hpos : 0 < (G.cliqueFinset 3).card := Finset.card_pos.mpr ⟨T, hT⟩
  omega

/-- Arithmetic identity: `(n - 1)^2 / 4 + n / 2 = n^2 / 4` for `n ≥ 1`. -/
private lemma sq_div_four_sub_one (n : ℕ) (hn : 1 ≤ n) :
    (n - 1) ^ 2 / 4 + n / 2 = n ^ 2 / 4 := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have h1 : (2 * (m + 1) - 1) ^ 2 = 4 * (m * m + m) + 1 := by
      have : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      rw [this]
      ring
    have h2 : (2 * (m + 1)) ^ 2 = 4 * (m * m + 2 * m + 1) := by ring
    omega
  · have h1 : (2 * k + 1 - 1) ^ 2 = 4 * (k * k) := by
      have : 2 * k + 1 - 1 = 2 * k := by omega
      rw [this]
      ring
    have h2 : (2 * k + 1) ^ 2 = 4 * (k * k + k) + 1 := by ring
    omega

/-- Rademacher's theorem (1941) for arbitrary finite vertex types `V`:
any graph on `n` vertices with at least `⌊n^2 / 4⌋ + 1` edges contains at least `⌊n / 2⌋`
triangles. -/
private lemma rademacher_gen (n : ℕ) :
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
      Fintype.card V = n →
      n ^ 2 / 4 + 1 ≤ G.edgeFinset.card →
      n / 2 ≤ (G.cliqueFinset 3).card := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ G hcard hE
    -- Reduce to exact edge count `G₀.edgeFinset.card = n ^ 2 / 4 + 1`
    obtain ⟨G₀, hG₀le, hG₀card⟩ := exists_subgraph_card_edgeFinset_eq G hE
    suffices hG₀ : n / 2 ≤ (G₀.cliqueFinset 3).card by
      refine hG₀.trans (Finset.card_le_card ?_)
      intro S hS
      rw [SimpleGraph.mem_cliqueFinset_iff] at hS ⊢
      exact hS.mono hG₀le
    -- Base cases `n ≤ 3`: Mantel's theorem gives at least `1 ≥ n / 2` triangle
    by_cases hn3 : n ≤ 3
    · have htri := exists_triangle_of_card_edgeFinset G₀ (by rw [hcard]; omega)
      have hpos : 1 ≤ (G₀.cliqueFinset 3).card := Finset.card_pos.mpr htri
      omega
    have hn4 : 4 ≤ n := by omega
    have hne : (Finset.univ : Finset V).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have := Finset.card_univ (α := V)
      rw [hempty, Finset.card_empty] at this
      omega
    -- Choose a vertex `v₀` of minimum degree in `G₀`
    obtain ⟨v₀, -, hv₀⟩ := Finset.exists_min_image Finset.univ (fun w : V => G₀.degree w) hne
    have hmin : ∀ w : V, G₀.degree v₀ ≤ G₀.degree w := fun w => hv₀ w (Finset.mem_univ w)
    -- Case 1: minimum degree is strictly less than `n / 2`
    by_cases hδ : G₀.degree v₀ < n / 2
    · obtain ⟨H, hH⟩ : ∃ H : SimpleGraph {w : V | w ≠ v₀}, H = G₀.induce {w : V | w ≠ v₀} :=
        ⟨_, rfl⟩
      have hHcard : Fintype.card {w : V | w ≠ v₀} = n - 1 := by
        rw [card_subtype_ne v₀, hcard]
      have hHedges : H.edgeFinset.card + G₀.degree v₀ = n ^ 2 / 4 + 1 := by
        rw [card_edgeFinset_induce_ne G₀ v₀ H hH, hG₀card]
      have hsq := sq_div_four_sub_one n (by omega)
      have hHge2 : (n - 1) ^ 2 / 4 + 2 ≤ H.edgeFinset.card := by omega
      obtain ⟨T, hT⟩ := exists_triangle_of_card_edgeFinset H (by rw [hHcard]; omega)
      obtain ⟨H', hH'edges, hH'tri⟩ := exists_deleteEdge_of_triangle H hT
      have hIH := ih (n - 1) (by omega) H' hHcard (by omega)
      have hHtri : (n - 1) / 2 + 1 ≤ (H.cliqueFinset 3).card := by
        convert (Nat.add_le_add_right hIH 1).trans hH'tri
      have hHleG := card_cliqueFinset_induce_ne_le G₀ v₀ H hH
      omega
    -- Now `n / 2 ≤ G₀.degree v₀`; split by parity of `n`
    have hδ' : n / 2 ≤ G₀.degree v₀ := Nat.le_of_not_lt hδ
    have hsum : ∑ w : V, G₀.degree w = 2 * G₀.edgeFinset.card :=
      SimpleGraph.sum_degrees_eq_twice_card_edges G₀
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · -- Case 3: `n = 2 * k` (even), `k ≥ 2`
      have hk2 : 2 ≤ k := by omega
      have hsq : (2 * k) ^ 2 / 4 = k ^ 2 := by
        have : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
        omega
      have hdeg_ge : ∀ w : V, k ≤ G₀.degree w := fun w => by
        have := hmin w
        omega
      -- At most 2 vertices have degree strictly greater than `k`
      let S : Finset V := Finset.univ.filter (fun w : V => k < G₀.degree w)
      have hScard : S.card ≤ 2 := by
        have hstep : ∀ w : V, k + (if w ∈ S then 1 else 0) ≤ G₀.degree w := fun w => by
          have := hdeg_ge w
          by_cases hw : w ∈ S
          · have hlt : k < G₀.degree w := (Finset.mem_filter.mp hw).2
            simp [hw]
            omega
          · simp [hw]
            exact this
        have hsum_le :
            ∑ w : V, (k + if w ∈ S then 1 else 0) ≤ ∑ w : V, G₀.degree w :=
          Finset.sum_le_sum fun w _ => hstep w
        have hboole : (∑ w : V, if w ∈ S then 1 else 0) = S.card := by
          rw [← Finset.sum_filter]
          have hfilt : Finset.univ.filter (fun w : V => w ∈ S) = S := by
            ext w
            simp
          rw [hfilt, Finset.sum_const, smul_eq_mul, mul_one]
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul,
          hboole, hsum, hG₀card, hsq] at hsum_le
        nlinarith
      -- Mantel gives a triangle `T`, which must contain a vertex `v` of degree `k`
      obtain ⟨T, hT⟩ := exists_triangle_of_card_edgeFinset G₀ (by rw [hcard]; omega)
      have hTcard : T.card = 3 := ((SimpleGraph.mem_cliqueFinset_iff).mp hT).card_eq
      have hex_v : ∃ v ∈ T, G₀.degree v = k := by
        by_contra hno
        simp only [not_exists, not_and] at hno
        have hTS : T ⊆ S := by
          intro w hw
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩
          have hge := hdeg_ge w
          have hne := hno w hw
          omega
        have := Finset.card_le_card hTS
        omega
      obtain ⟨v, hvT, hvdeg⟩ := hex_v
      obtain ⟨H, hH⟩ : ∃ H : SimpleGraph {w : V | w ≠ v}, H = G₀.induce {w : V | w ≠ v} :=
        ⟨_, rfl⟩
      have hHcard : Fintype.card {w : V | w ≠ v} = 2 * k - 1 := by
        rw [card_subtype_ne v, hcard]
      have hHedges : H.edgeFinset.card + k = k ^ 2 + 1 := by
        have := card_edgeFinset_induce_ne G₀ v H hH
        rw [hvdeg, hG₀card, hsq] at this
        exact this
      have hsq_prev : (2 * k - 1) ^ 2 / 4 + k = k ^ 2 := by
        have := sq_div_four_sub_one (2 * k) (by omega)
        have hdiv : 2 * k / 2 = k := by omega
        rw [hdiv, hsq] at this
        exact this
      have hIH : (2 * k - 1) / 2 ≤ (H.cliqueFinset 3).card := by
        convert ih (2 * k - 1) (by omega) H hHcard (by omega)
      have htri_drop := card_cliqueFinset_induce_ne_add_one_le G₀ v H hH hT hvT
      omega
    · -- Case 2: `n = 2 * k + 1` (odd), `k ≥ 2`
      have hk2 : 2 ≤ k := by omega
      have hsq : (2 * k + 1) ^ 2 / 4 = k ^ 2 + k := by
        have : (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 := by ring
        omega
      have hdeg_le : G₀.degree v₀ ≤ k := by
        have hsum_ge : (2 * k + 1) * G₀.degree v₀ ≤ ∑ w : V, G₀.degree w := by
          calc (2 * k + 1) * G₀.degree v₀
              = ∑ _w : V, G₀.degree v₀ := by
                  rw [Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul]
            _ ≤ ∑ w : V, G₀.degree w := Finset.sum_le_sum fun w _ => hmin w
        rw [hsum, hG₀card, hsq] at hsum_ge
        nlinarith
      have hv₀deg : G₀.degree v₀ = k := by omega
      obtain ⟨H, hH⟩ : ∃ H : SimpleGraph {w : V | w ≠ v₀}, H = G₀.induce {w : V | w ≠ v₀} :=
        ⟨_, rfl⟩
      have hHcard : Fintype.card {w : V | w ≠ v₀} = 2 * k := by
        rw [card_subtype_ne v₀, hcard]
        omega
      have hHedges : H.edgeFinset.card + k = k ^ 2 + k + 1 := by
        have := card_edgeFinset_induce_ne G₀ v₀ H hH
        rw [hv₀deg, hG₀card, hsq] at this
        exact this
      have hsq_even : (2 * k) ^ 2 / 4 = k ^ 2 := by
        have : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
        omega
      have hIH : (2 * k) / 2 ≤ (H.cliqueFinset 3).card := by
        convert ih (2 * k) (by omega) H hHcard (by omega)
      have hHleG := card_cliqueFinset_induce_ne_le G₀ v₀ H hH
      omega

end RademacherHelpers

open scoped Classical in
theorem erdos_1010.variants.rademacher : ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),
    G.edgeFinset.card = n ^ 2 / 4 + 1 → n / 2 ≤ (G.cliqueFinset 3).card := by
  intro n G hE
  have h := rademacher_gen n G (Fintype.card_fin n) (by convert hE.ge)
  convert h

end Erdos1010
