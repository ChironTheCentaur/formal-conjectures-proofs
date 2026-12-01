module

public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

@[expose] public section

open SimpleGraph

namespace Erdos742

variable {V : Type*} [Fintype V] [DecidableEq V]

def IsDiameter2Critical (G : SimpleGraph V) : Prop :=
  G.diam = 2 ∧ ∀ e ∈ G.edgeSet, (G.deleteEdges {e}).diam ≠ 2

omit [Fintype V] [DecidableEq V] in
/-- Distance at most two, expressed through adjacency. -/
lemma edist_le_two_iff' (G : SimpleGraph V) (x y : V) :
    G.edist x y ≤ 2 ↔ x = y ∨ G.Adj x y ∨ ∃ w, G.Adj x w ∧ G.Adj w y := by
  rw [← not_lt, two_lt_edist_iff, Set.eq_empty_iff_forall_notMem]
  simp only [mem_commonNeighbors]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    exact h ⟨hc.1, hc.2.1, fun w hw => hc.2.2 w hw.1 hw.2.symm⟩
  · rintro h ⟨h1, h2, h3⟩
    rcases h with h | h | ⟨w, hw1, hw2⟩
    · exact h1 h
    · exact h2 h
    · exact h3 w ⟨hw1, hw2.symm⟩

omit [Fintype V] [DecidableEq V] in
lemma ediam_le_two_iff' (G : SimpleGraph V) :
    G.ediam ≤ 2 ↔ ∀ x y, x = y ∨ G.Adj x y ∨ ∃ w, G.Adj x w ∧ G.Adj w y := by
  rw [ediam_le_iff]
  simp only [edist_le_two_iff']

omit [Fintype V] [DecidableEq V] in
lemma ediam_eq_two_of_diam (G : SimpleGraph V) (h : G.diam = 2) : G.ediam = 2 := by
  have hne : G.ediam ≠ ⊤ := ediam_ne_top_of_diam_ne_zero (by rw [h]; norm_num)
  rw [← natCast_diam_eq_ediam_iff.mpr hne, h]
  rfl

omit [Fintype V] in
/-- Deleting any edge of a diameter-2-critical graph destroys the distance-two property. -/
lemma not_d2_delete (G : SimpleGraph V) (hG : IsDiameter2Critical G) (e : Sym2 V)
    (he : e ∈ G.edgeSet) :
    ∃ x y, x ≠ y ∧ ¬ (G.deleteEdges {e}).Adj x y ∧
      ∀ w, ¬ ((G.deleteEdges {e}).Adj x w ∧ (G.deleteEdges {e}).Adj w y) := by
  have h2 := ediam_eq_two_of_diam G hG.1
  have hle : G.ediam ≤ (G.deleteEdges {e}).ediam :=
    ediam_anti (fun _ _ h => (deleteEdges_adj.mp h).1)
  by_contra hc
  apply hG.2 e he
  have : (G.deleteEdges {e}).ediam = 2 := by
    apply le_antisymm
    · rw [ediam_le_two_iff']
      intro x y
      by_cases hxy : x = y
      · exact Or.inl hxy
      by_cases ha : (G.deleteEdges {e}).Adj x y
      · exact Or.inr (Or.inl ha)
      by_contra hc'
      exact hc ⟨x, y, hxy, ha, fun w hw => hc' (Or.inr (Or.inr ⟨w, hw⟩))⟩
    · rw [← h2]; exact hle
  rw [SimpleGraph.diam, this]
  rfl

omit [Fintype V] [DecidableEq V] in
lemma core_aux (G : SimpleGraph V) (e : Sym2 V) (x y w : V) (hxy : x ≠ y) (hwy : G.Adj w y)
    (hxw : s(x, w) = e)
    (H : ∀ w', G.Adj x w' → G.Adj w' y → s(x, w') = e ∨ s(w', y) = e) :
    ∀ w', G.Adj x w' → G.Adj w' y → w' = w := by
  intro w' h1 h2
  rcases H w' h1 h2 with h | h
  · rw [← hxw] at h
    exact Sym2.congr_right.mp h
  · exfalso
    have hy : y ∈ s(x, w) := by rw [hxw, ← h]; exact Sym2.mem_mk_right _ _
    rcases Sym2.mem_iff.mp hy with h' | h'
    · exact hxy h'.symm
    · exact G.ne_of_adj hwy h'.symm

omit [Fintype V] in
/-- Combinatorial core: a critical edge `uv` whose endpoints share a neighbour yields a
non-adjacent pair `(a, b)` with `a` an endpoint of `uv` and the other endpoint `c` as the
unique common neighbour of `a` and `b`. -/
lemma core (G : SimpleGraph V) (hD2 : ∀ x y, x = y ∨ G.Adj x y ∨ ∃ w, G.Adj x w ∧ G.Adj w y)
    (u v z : V) (huz : G.Adj u z) (hvz : G.Adj v z)
    (x y : V) (hxy : x ≠ y) (h1 : ¬ (G.Adj x y ∧ ¬ s(x, y) = s(u, v)))
    (h2 : ∀ w, ¬ ((G.Adj x w ∧ ¬ s(x, w) = s(u, v)) ∧ (G.Adj w y ∧ ¬ s(w, y) = s(u, v)))) :
    ∃ a c b, s(a, c) = s(u, v) ∧ a ≠ b ∧ ¬ G.Adj a b ∧
      ∀ w, G.Adj a w → G.Adj w b → w = c := by
  have H : ∀ w, G.Adj x w → G.Adj w y → s(x, w) = s(u, v) ∨ s(w, y) = s(u, v) := by
    intro w ha hb
    by_contra hc
    push Not at hc
    exact h2 w ⟨⟨ha, hc.1⟩, hb, hc.2⟩
  by_cases hadj : G.Adj x y
  · exfalso
    have he : s(x, y) = s(u, v) := by
      by_contra hc
      exact h1 ⟨hadj, hc⟩
    have hzu : z ≠ u := (G.ne_of_adj huz).symm
    have hzv : z ≠ v := (G.ne_of_adj hvz).symm
    have hx : x = u ∨ x = v := Sym2.mem_iff.mp (by rw [← he]; exact Sym2.mem_mk_left x y)
    have hy : y = u ∨ y = v := Sym2.mem_iff.mp (by rw [← he]; exact Sym2.mem_mk_right x y)
    have hxz : G.Adj x z := by
      rcases hx with h | h
      · rw [h]; exact huz
      · rw [h]; exact hvz
    have hzy : G.Adj z y := by
      rcases hy with h | h
      · rw [h]; exact huz.symm
      · rw [h]; exact hvz.symm
    rcases H z hxz hzy with h | h
    · have : z ∈ s(u, v) := by rw [← h]; exact Sym2.mem_mk_right x z
      rcases Sym2.mem_iff.mp this with h' | h'
      · exact hzu h'
      · exact hzv h'
    · have : z ∈ s(u, v) := by rw [← h]; exact Sym2.mem_mk_left z y
      rcases Sym2.mem_iff.mp this with h' | h'
      · exact hzu h'
      · exact hzv h'
  · rcases hD2 x y with h | h | ⟨w, hxw, hwy⟩
    · exact absurd h hxy
    · exact absurd h hadj
    · rcases H w hxw hwy with h | h
      · exact ⟨x, w, y, h, hxy, hadj, core_aux G _ x y w hxy hwy h H⟩
      · refine ⟨y, w, x, Sym2.eq_swap.trans h, hxy.symm, fun h' => hadj h'.symm, ?_⟩
        refine core_aux G s(u, v) y x w hxy.symm hxw.symm (Sym2.eq_swap.trans h) ?_
        intro w' ha hb
        rcases H w' hb.symm ha.symm with h'' | h''
        · exact Or.inr (Sym2.eq_swap.trans h'')
        · exact Or.inl (Sym2.eq_swap.trans h'')

/-- Two non-adjacent distinct vertices with at most one common neighbour. -/
lemma deg_sum_le (G : SimpleGraph V) [DecidableRel G.Adj] (a b c : V) (hab : a ≠ b)
    (hn : ¬ G.Adj a b) (hc : ∀ w, G.Adj a w → G.Adj w b → w = c) :
    G.degree a + G.degree b + 1 ≤ Fintype.card V := by
  have hinter : (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro w1 h1 w2 h2
    simp only [Finset.mem_inter, mem_neighborFinset] at h1 h2
    rw [hc w1 h1.1 h1.2.symm, hc w2 h2.1 h2.2.symm]
  have hunion : (G.neighborFinset a ∪ G.neighborFinset b) ⊆ (Finset.univ.erase a).erase b := by
    intro w hw
    simp only [Finset.mem_union, mem_neighborFinset] at hw
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    rcases hw with hw | hw
    · exact ⟨fun h => hn (by rw [← h]; exact hw), (G.ne_of_adj hw).symm⟩
    · exact ⟨(G.ne_of_adj hw).symm, fun h => hn (by rw [← h]; exact hw.symm)⟩
  have h1 := Finset.card_le_card hunion
  rw [Finset.card_erase_of_mem (by simp [hab.symm]), Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ] at h1
  have h2 := Finset.card_union_add_card_inter (G.neighborFinset a) (G.neighborFinset b)
  rw [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at h2
  have h3 : 2 ≤ Fintype.card V := by
    have := Finset.card_le_univ ({a, b} : Finset V)
    rwa [Finset.card_pair hab] at this
  omega

/-- The final arithmetic. -/
lemma final_alg (m s t n k SS A TT NA : ℕ) (hst : s + t = n) (hk : k = n / 2) (hn3 : 3 ≤ n)
    (h2m : 2 * m = SS + A + (A + TT)) (hkey : SS ≤ 2 * NA) (hNA : NA + A = s * t)
    (hSdeg : s * (k + 1) ≤ SS + A) (hSS : SS + s ≤ s * s) (hTdeg : A + TT ≤ t * k) :
    8 * m < 3 * n * (n - 1) := by
  have h : 2 * m + s * (k + 1) + s ≤ 2 * s * t + t * k + s * s := by nlinarith
  zify [show 1 ≤ n by omega] at h ⊢
  rcases Nat.even_or_odd' n with ⟨j, hj | hj⟩
  · have hkj : k = j := by omega
    subst hkj
    have hT : (t : ℤ) = 2 * k - s := by omega
    have hN : (n : ℤ) = 2 * k := by omega
    rw [hN]
    rw [hT] at h
    have hE : 0 ≤ ((2 * (k : ℤ) - s) - s - 2) ^ 2 := sq_nonneg _
    by_cases h6 : 6 ≤ n
    · have : (6 : ℤ) ≤ 2 * k := by omega
      nlinarith
    · have hk2 : (k : ℤ) = 2 := by omega
      have h8 : 8 * (m : ℤ) ≤ 36 := by rw [hk2] at h hE; nlinarith
      rw [hk2]
      omega
  · have hkj : k = j := by omega
    subst hkj
    have hT : (t : ℤ) = 2 * k + 1 - s := by omega
    have hN : (n : ℤ) = 2 * k + 1 := by omega
    rw [hN]
    rw [hT] at h
    have hk1 : (1 : ℤ) ≤ k := by omega
    have hd : 0 ≤ ((2 * (k : ℤ) + 1 - s) - s) * ((2 * (k : ℤ) + 1 - s) - s - 1) := by
      rcases le_or_gt ((2 * (k : ℤ) + 1 - s) - s) 0 with hd | hd
      · exact mul_nonneg_of_nonpos_of_nonpos hd (by linarith)
      · exact mul_nonneg hd.le (by omega)
    by_cases hs : s = 0
    · subst hs
      push_cast at h hd ⊢
      nlinarith
    · have : (1 : ℤ) ≤ s := by omega
      nlinarith

namespace variants

theorem plesnik_bound (G : SimpleGraph V) [DecidableRel G.Adj] (hG : IsDiameter2Critical G) :
    (G.edgeFinset.card : ℝ) < 3 * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) / 8 := by
  have hD2 : ∀ x y, x = y ∨ G.Adj x y ∨ ∃ w, G.Adj x w ∧ G.Adj w y :=
    (ediam_le_two_iff' G).mp (ediam_eq_two_of_diam G hG.1).le
  -- `G` is not complete, so there is a non-adjacent pair with a common neighbour
  have hnt : ∃ x y, x ≠ y ∧ ¬ G.Adj x y := by
    by_contra hc
    push Not at hc
    have hnontriv : Nontrivial V := nontrivial_of_diam_ne_zero (by rw [hG.1]; norm_num)
    have htop : G = ⊤ := by
      ext x y
      simp only [top_adj]
      exact ⟨G.ne_of_adj, hc x y⟩
    have := hG.1
    rw [htop, diam_top] at this
    norm_num at this
  obtain ⟨x0, y0, hxy0, hnadj0⟩ := hnt
  have hn3 : 3 ≤ Fintype.card V := by
    rcases hD2 x0 y0 with h | h | ⟨w, hw1, hw2⟩
    · exact absurd h hxy0
    · exact absurd h hnadj0
    · have h1 : w ≠ x0 := (G.ne_of_adj hw1).symm
      have h2 : w ≠ y0 := G.ne_of_adj hw2
      have hc : ({x0, y0, w} : Finset V).card = 3 :=
        Finset.card_eq_three.mpr ⟨x0, y0, w, hxy0, h1.symm, h2.symm, rfl⟩
      calc 3 = _ := hc.symm
        _ ≤ Fintype.card V := Finset.card_le_univ _
  obtain ⟨k, hk⟩ : ∃ k, k = Fintype.card V / 2 := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : Finset V, S = Finset.univ.filter (fun v => k < G.degree v) :=
    ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : Finset V, T = Finset.univ.filter (fun v => ¬ k < G.degree v) :=
    ⟨_, rfl⟩
  have hmemS : ∀ v, v ∈ S ↔ k < G.degree v := fun v => by simp [hS]
  have hmemT : ∀ v, v ∈ T ↔ ¬ k < G.degree v := fun v => by simp [hT]
  have hST : S.card + T.card = Fintype.card V := by
    rw [hS, hT, Finset.card_filter_add_card_filter_not, Finset.card_univ]
  have hsplit : ∑ v, G.degree v = ∑ v ∈ S, G.degree v + ∑ v ∈ T, G.degree v := by
    rw [hS, hT, Finset.sum_filter_add_sum_filter_not]
  have hdeg : ∀ v, G.degree v = (S.filter (G.Adj v)).card + (T.filter (G.Adj v)).card := by
    intro v
    rw [← card_neighborFinset_eq_degree,
      ← Finset.card_filter_add_card_filter_not (s := G.neighborFinset v)
        (fun w => k < G.degree w)]
    have e1 : (G.neighborFinset v).filter (fun w => k < G.degree w) = S.filter (G.Adj v) := by
      ext w; simp [hS, and_comm]
    have e2 : (G.neighborFinset v).filter (fun w => ¬ k < G.degree w) = T.filter (G.Adj v) := by
      ext w; simp [hT, and_comm]
    rw [e1, e2]
  have hsumS : ∑ v ∈ S, G.degree v =
      ∑ u ∈ S, (S.filter (G.Adj u)).card + ∑ u ∈ S, (T.filter (G.Adj u)).card := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun v _ => hdeg v)
  have hsumT : ∑ v ∈ T, G.degree v =
      ∑ u ∈ T, (S.filter (G.Adj u)).card + ∑ u ∈ T, (T.filter (G.Adj u)).card := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun v _ => hdeg v)
  have hswap : ∑ u ∈ S, (T.filter (G.Adj u)).card = ∑ w ∈ T, (S.filter (G.Adj w)).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun w _ => Finset.sum_congr rfl (fun u _ => ?_))
    simp [G.adj_comm]
  have hSS : (∑ u ∈ S, (S.filter (G.Adj u)).card) + S.card ≤ S.card * S.card := by
    have h1 : ∀ u ∈ S, (S.filter (G.Adj u)).card + 1 ≤ S.card := by
      intro u hu
      have hsub : S.filter (G.Adj u) ⊆ S.erase u := by
        intro w hw
        simp only [Finset.mem_filter] at hw
        exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hw.2).symm, hw.1⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hu] at this
      have : 0 < S.card := Finset.card_pos.mpr ⟨u, hu⟩
      omega
    have h2 := Finset.sum_le_card_nsmul S (fun u => (S.filter (G.Adj u)).card + 1) S.card h1
    rw [Finset.sum_add_distrib, smul_eq_mul] at h2
    simpa using h2
  have hSdeg : S.card * (k + 1) ≤ ∑ v ∈ S, G.degree v := by
    have := Finset.card_nsmul_le_sum S (fun v => G.degree v) (k + 1)
      (fun v hv => (hmemS v).mp hv)
    simpa [smul_eq_mul] using this
  have hTdeg : ∑ v ∈ T, G.degree v ≤ T.card * k := by
    have := Finset.sum_le_card_nsmul T (fun v => G.degree v) k
      (fun v hv => not_lt.mp ((hmemT v).mp hv))
    simpa [smul_eq_mul] using this
  have hcommon : ∀ u v, k < G.degree u → k < G.degree v → ∃ z, G.Adj u z ∧ G.Adj v z := by
    intro u v hu hv
    have h2 := Finset.card_union_add_card_inter (G.neighborFinset u) (G.neighborFinset v)
    rw [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at h2
    have h1 := Finset.card_le_univ (G.neighborFinset u ∪ G.neighborFinset v)
    have hpos : 0 < (G.neighborFinset u ∩ G.neighborFinset v).card := by omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
    simp only [Finset.mem_inter, mem_neighborFinset] at hz
    exact ⟨z, hz⟩
  have hNA : ((S ×ˢ T).filter (fun q => ¬ G.Adj q.1 q.2)).card
      + ∑ u ∈ S, (T.filter (G.Adj u)).card = S.card * T.card := by
    have hA : ((S ×ˢ T).filter (fun q => G.Adj q.1 q.2)).card
        = ∑ u ∈ S, (T.filter (G.Adj u)).card := by
      rw [Finset.card_filter, Finset.sum_product]
      simp only [Finset.card_filter]
    rw [← hA, add_comm, Finset.card_filter_add_card_filter_not, Finset.card_product]
  have hkey : (∑ u ∈ S, (S.filter (G.Adj u)).card)
      ≤ 2 * ((S ×ˢ T).filter (fun q => ¬ G.Adj q.1 q.2)).card := by
    have hP : ((S ×ˢ S).filter (fun p => G.Adj p.1 p.2)).card
        = ∑ u ∈ S, (S.filter (G.Adj u)).card := by
      rw [Finset.card_filter, Finset.sum_product]
      simp only [Finset.card_filter]
    rw [← hP]
    classical
    have hmain := Finset.card_mul_le_card_mul (s := (S ×ˢ S).filter (fun p => G.Adj p.1 p.2))
      (t := (S ×ˢ T).filter (fun q => ¬ G.Adj q.1 q.2))
      (fun p q => ∃ c, s(q.1, c) = s(p.1, p.2) ∧ ∀ w, G.Adj q.1 w → G.Adj w q.2 → w = c)
      (m := 1) (n := 2) ?_ ?_
    · linarith
    · rintro ⟨u, v⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp
      obtain ⟨⟨hu, hv⟩, huv⟩ := hp
      have hu' := (hmemS u).mp hu
      have hv' := (hmemS v).mp hv
      obtain ⟨z, huz, hvz⟩ := hcommon u v hu' hv'
      obtain ⟨x, y, hxy, h1, h2⟩ := not_d2_delete G hG s(u, v) (by simpa using huv)
      simp only [deleteEdges_adj, Set.mem_singleton_iff] at h1 h2
      obtain ⟨a, c, b, hac, hab, hnab, hc⟩ := core G hD2 u v z huz hvz x y hxy h1 h2
      have ha : a = u ∨ a = v := Sym2.mem_iff.mp (by rw [← hac]; exact Sym2.mem_mk_left a c)
      have haS : k < G.degree a := by
        rcases ha with h | h
        · rw [h]; exact hu'
        · rw [h]; exact hv'
      have hdb := deg_sum_le G a b c hab hnab hc
      have hbT : ¬ k < G.degree b := by omega
      apply Finset.card_pos.mpr
      refine ⟨(a, b), ?_⟩
      rw [Finset.mem_bipartiteAbove]
      refine ⟨?_, c, hac, hc⟩
      simp only [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨(hmemS a).mpr haS, (hmemT b).mpr hbT⟩, hnab⟩
    · rintro ⟨a, b⟩ hq
      simp only [Finset.mem_filter, Finset.mem_product] at hq
      obtain ⟨⟨ha, hb⟩, hnab⟩ := hq
      have ha' := (hmemS a).mp ha
      have hb' := (hmemT b).mp hb
      have hab : a ≠ b := by
        rintro rfl
        exact hb' ha'
      obtain ⟨w0, hw0a, hw0b⟩ : ∃ w, G.Adj a w ∧ G.Adj w b := by
        rcases hD2 a b with h | h | h
        · exact absurd h hab
        · exact absurd h hnab
        · exact h
      have hsub : ((S ×ˢ S).filter (fun p => G.Adj p.1 p.2)).bipartiteBelow
          (fun p q => ∃ c, s(q.1, c) = s(p.1, p.2) ∧ ∀ w, G.Adj q.1 w → G.Adj w q.2 → w = c)
          (a, b) ⊆ {(a, w0), (w0, a)} := by
        rintro ⟨p1, p2⟩ hp
        rw [Finset.mem_bipartiteBelow] at hp
        obtain ⟨_, c, hc1, hc2⟩ := hp
        have hwc : w0 = c := hc2 w0 hw0a hw0b
        rw [← hwc] at hc1
        rcases Sym2.eq_iff.mp hc1 with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · subst e1 e2
          simp
        · subst e1 e2
          simp
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have hsum := G.sum_degrees_eq_twice_card_edges
  have hfin : 8 * G.edgeFinset.card < 3 * Fintype.card V * (Fintype.card V - 1) :=
    final_alg G.edgeFinset.card S.card T.card (Fintype.card V) k
      (∑ u ∈ S, (S.filter (G.Adj u)).card) (∑ u ∈ S, (T.filter (G.Adj u)).card)
      (∑ u ∈ T, (T.filter (G.Adj u)).card)
      ((S ×ˢ T).filter (fun q => ¬ G.Adj q.1 q.2)).card
      hST hk hn3 (by rw [← hsum, hsplit, hsumS, hsumT, hswap]) hkey hNA
      (hsumS ▸ hSdeg) hSS (by rw [hswap]; exact hsumT ▸ hTdeg)
  have hR : ((8 * G.edgeFinset.card : ℕ) : ℝ)
      < ((3 * Fintype.card V * (Fintype.card V - 1) : ℕ) : ℝ) := by
    exact_mod_cast hfin
  push_cast [Nat.cast_sub (show 1 ≤ Fintype.card V by omega)] at hR
  rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 8)]
  linarith

end variants

end Erdos742
