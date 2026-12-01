module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Set.Card
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Combinatorics.SimpleGraph.Operations
public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.Combinatorics.Enumerative.DoubleCounting

@[expose] public section

namespace LinearArboricityConjecture

variable {V : Type*}

def IsLinearForest (F : SimpleGraph V) : Prop :=
  F.IsAcyclic ∧ ∀ v, (F.neighborSet v).ncard ≤ 2

def HasLinearForestDecomposition (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ D : Fin k → SimpleGraph V, (∀ i, IsLinearForest (D i) ∧ D i ≤ G) ∧
    ∀ u v, G.Adj u v ↔ ∃! i, (D i).Adj u v

noncomputable def linearArboricity (G : SimpleGraph V) : ℕ :=
  sInf {k | HasLinearForestDecomposition G k}

open SimpleGraph

section Aux

variable {W : Type} [Fintype W]

/-- `v` lies on a cycle of `H`. -/
def OnCycle (H : SimpleGraph W) (v : W) : Prop := ∃ c : H.Walk v v, c.IsCycle

/-- Both colour classes have maximum degree at most two. -/
def Good (G R : SimpleGraph W) : Prop :=
  R ≤ G ∧ ∀ v, (R.neighborSet v).ncard ≤ 2 ∧ ((G \ R).neighborSet v).ncard ≤ 2

/-- Number of vertices on a cycle of either colour class. -/
noncomputable def Psi (G R : SimpleGraph W) : ℕ :=
  {v | OnCycle R v}.ncard + {v | OnCycle (G \ R) v}.ncard

lemma ncard_add (G R : SimpleGraph W) (hR : R ≤ G) (v : W) :
    (R.neighborSet v).ncard + ((G \ R).neighborSet v).ncard = (G.neighborSet v).ncard := by
  rw [← Set.ncard_union_eq _ (Set.toFinite _) (Set.toFinite _)]
  · congr 1
    ext w
    simp only [Set.mem_union, mem_neighborSet, sdiff_adj]
    constructor
    · rintro (h | h)
      · exact hR h
      · exact h.1
    · intro h
      by_cases hr : R.Adj v w
      · exact Or.inl hr
      · exact Or.inr ⟨h, hr⟩
  · exact Set.disjoint_left.2 fun w h1 h2 => h2.2 h1

lemma two_le_of_mem_cycle {H : SimpleGraph W} {u w : W} {c : H.Walk u u} (hc : c.IsCycle)
    (hw : w ∈ c.support) : 2 ≤ (H.neighborSet w).ncard := by
  rw [← hc.ncard_neighborSet_toSubgraph_eq_two hw]
  exact Set.ncard_le_ncard (fun a ha => Subgraph.Adj.adj_sub ha) (Set.toFinite _)

lemma two_le_of_onCycle {H : SimpleGraph W} {v : W} (h : OnCycle H v) :
    2 ≤ (H.neighborSet v).ncard := by
  obtain ⟨c, hc⟩ := h
  exact two_le_of_mem_cycle hc c.start_mem_support

lemma two_le_of_interior {H : SimpleGraph W} {u v w : W} {p : H.Walk u v} (hp : p.IsPath)
    (hw : w ∈ p.support) (hwu : w ≠ u) (hwv : w ≠ v) : 2 ≤ (H.neighborSet w).ncard := by
  obtain ⟨n, rfl, hn⟩ := Walk.mem_support_iff_exists_getVert.1 hw
  have hn0 : n ≠ 0 := by rintro rfl; exact hwu (Walk.getVert_zero p)
  have hnl : n < p.length := by
    rcases lt_or_eq_of_le hn with h | h
    · exact h
    · subst h; exact absurd (Walk.getVert_length p) hwv
  rw [← hp.ncard_neighborSet_toSubgraph_internal_eq_two hn0 hnl]
  exact Set.ncard_le_ncard (fun a ha => Subgraph.Adj.adj_sub ha) (Set.toFinite _)

lemma nbr_eq_of_le_two {B : SimpleGraph W} {a w n1 n2 : W} (hd : (B.neighborSet a).ncard ≤ 2)
    (hw : B.Adj a w) (h1 : B.Adj a n1) (h2 : B.Adj a n2) (h1w : n1 ≠ w) (h2w : n2 ≠ w) :
    n1 = n2 := by
  by_contra hne
  have hsub : ({w, n1, n2} : Set W) ⊆ B.neighborSet a := by
    intro u hu
    rcases hu with rfl | rfl | rfl
    · exact hw
    · exact h1
    · exact h2
  have h3 : ({w, n1, n2} : Set W).ncard = 3 :=
    Set.ncard_eq_three.2 ⟨w, n1, n2, Ne.symm h1w, Ne.symm h2w, hne, rfl⟩
  have := Set.ncard_le_ncard hsub (Set.toFinite _)
  omega

lemma nbr_eq_of_le_one {B : SimpleGraph W} {a n1 n2 : W} (hd : (B.neighborSet a).ncard ≤ 1)
    (h1 : B.Adj a n1) (h2 : B.Adj a n2) : n1 = n2 := by
  by_contra hne
  have hsub : ({n1, n2} : Set W) ⊆ B.neighborSet a := by
    intro u hu
    rcases hu with rfl | rfl
    · exact h1
    · exact h2
  have h3 : ({n1, n2} : Set W).ncard = 2 := Set.ncard_pair hne
  have := Set.ncard_le_ncard hsub (Set.toFinite _)
  omega

lemma key {B : SimpleGraph W} (hdeg : ∀ v, (B.neighborSet v).ncard ≤ 2) {c : W} :
    ∀ {a b : W} (p : B.Walk a b) (q : B.Walk a c), p.IsPath → q.IsPath →
      (∀ n1 n2, B.Adj a n1 → B.Adj a n2 → n1 ∈ p.support → n2 ∈ q.support → n1 = n2) →
      b ∈ q.support ∨ c ∈ p.support := by
  intro a b p
  induction p with
  | nil => intro q _ _ _; exact Or.inl q.start_mem_support
  | @cons a p1 b h p ih =>
    intro q hp hq hcond
    cases q with
    | nil => exact Or.inr (Walk.start_mem_support _)
    | @cons _ q1 _ h' q =>
      have he : p1 = q1 := hcond _ _ h h' (by simp) (by simp)
      subst he
      rw [Walk.cons_isPath_iff] at hp hq
      have := ih q hp.1 hq.1 (fun n1 n2 hn1 hn2 hm1 hm2 =>
        nbr_eq_of_le_two (hdeg p1) h.symm hn1 hn2 (fun e => hp.2 (e ▸ hm1))
          (fun e => hq.2 (e ▸ hm2)))
      rcases this with h1 | h1
      · exact Or.inl (by simp [h1])
      · exact Or.inr (by simp [h1])

lemma not_reach_both {B : SimpleGraph W} (hdeg : ∀ v, (B.neighborSet v).ncard ≤ 2)
    {x y z : W} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : (B.neighborSet x).ncard ≤ 1) (hy : (B.neighborSet y).ncard ≤ 1)
    (hz : (B.neighborSet z).ncard ≤ 1)
    (ry : B.Reachable x y) (rz : B.Reachable x z) : False := by
  classical
  obtain ⟨p0⟩ := ry
  obtain ⟨q0⟩ := rz
  have hp := p0.toPath.2
  have hq := q0.toPath.2
  rcases key hdeg p0.toPath.1 q0.toPath.1 hp hq
      (fun n1 n2 h1 h2 _ _ => nbr_eq_of_le_one hx h1 h2) with h | h
  · have := two_le_of_interior hq h hxy.symm hyz
    omega
  · have := two_le_of_interior hp h hxz.symm hyz.symm
    omega

lemma do_flip (G R : SimpleGraph W) (h3 : ∀ v, (G.neighborSet v).ncard = 3) (hR : Good G R)
    {x t : W} (hxt : R.Adj x t) (hx : OnCycle R x) (hRx : (R.neighborSet x).ncard = 2)
    (hRt : (R.neighborSet t).ncard = 2) (hnr : ¬ (G \ R).Reachable x t) :
    ∃ R', Good G R' ∧ Psi G R' < Psi G R := by
  set R' := R.deleteEdges {s(x, t)} with hR'def
  have hR'le : R' ≤ R := deleteEdges_le _
  have hR'adj : ∀ a b, R'.Adj a b ↔ R.Adj a b ∧ ¬((a = x ∧ b = t) ∨ (a = t ∧ b = x)) := by
    intro a b
    simp [R', deleteEdges_adj]
  have hBeq : G \ R' = (G \ R) ⊔ edge x t := by
    ext a b
    simp only [sdiff_adj, sup_adj, edge_adj, hR'adj]
    constructor
    · rintro ⟨hg, hn⟩
      by_cases hr : R.Adj a b
      · right
        refine ⟨?_, hg.ne⟩
        by_contra hc
        exact hn ⟨hr, hc⟩
      · exact Or.inl ⟨hg, hr⟩
    · rintro (⟨hg, hr⟩ | ⟨h, _⟩)
      · exact ⟨hg, fun h' => hr h'.1⟩
      · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hR.1 hxt, fun h' => h'.2 (Or.inl ⟨rfl, rfl⟩)⟩
        · exact ⟨(hR.1 hxt).symm, fun h' => h'.2 (Or.inr ⟨rfl, rfl⟩)⟩
  have hxt' : x ≠ t := hxt.ne
  have hnx : R'.neighborSet x = R.neighborSet x \ {t} := by
    ext u
    simp only [mem_neighborSet, hR'adj, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun h => h2 (Or.inl ⟨by trivial, h⟩)⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rintro (⟨_, h⟩ | ⟨h, _⟩)
      · exact h2 h
      · exact hxt' h
  have hnt : R'.neighborSet t = R.neighborSet t \ {x} := by
    ext u
    simp only [mem_neighborSet, hR'adj, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun h => h2 (Or.inr ⟨by trivial, h⟩)⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rintro (⟨h, _⟩ | ⟨_, h⟩)
      · exact hxt' h.symm
      · exact h2 h
  have hnw : ∀ w, w ≠ x → w ≠ t → R'.neighborSet w = R.neighborSet w := by
    intro w hwx hwt
    ext u
    simp only [mem_neighborSet, hR'adj]
    constructor
    · exact fun h => h.1
    · intro h
      refine ⟨h, ?_⟩
      rintro (⟨h1, _⟩ | ⟨h1, _⟩)
      · exact hwx h1
      · exact hwt h1
  have hcx : (R'.neighborSet x).ncard = 1 := by
    have := Set.ncard_sdiff_singleton_add_one (s := R.neighborSet x) hxt
    rw [hnx]
    omega
  have hct : (R'.neighborSet t).ncard = 1 := by
    have := Set.ncard_sdiff_singleton_add_one (s := R.neighborSet t) hxt.symm
    rw [hnt]
    omega
  have hgood : Good G R' := by
    refine ⟨hR'le.trans hR.1, fun w => ⟨?_, ?_⟩⟩
    · exact (Set.ncard_le_ncard (fun u hu => hR'le hu) (Set.toFinite _)).trans (hR.2 w).1
    · have hsum := ncard_add G R' (hR'le.trans hR.1) w
      have hsum0 := ncard_add G R hR.1 w
      have h3w := h3 w
      by_cases hwx : w = x
      · subst hwx
        omega
      by_cases hwt : w = t
      · subst hwt
        omega
      rw [hnw w hwx hwt] at hsum
      have := (hR.2 w).2
      omega
  refine ⟨R', hgood, ?_⟩
  unfold Psi
  have h1 : {v | OnCycle R' v}.ncard < {v | OnCycle R v}.ncard := by
    apply Set.ncard_lt_ncard _ (Set.toFinite _)
    refine Set.ssubset_iff_subset_ne.2 ⟨?_, ?_⟩
    · rintro v ⟨c', hc'⟩
      exact ⟨c'.mapLe hR'le, Walk.IsCycle.mapLe hR'le hc'⟩
    · intro heq
      have hmem : x ∈ {v | OnCycle R' v} := heq ▸ hx
      have := two_le_of_onCycle hmem
      omega
  have h2 : {v | OnCycle (G \ R') v}.ncard ≤ {v | OnCycle (G \ R) v}.ncard := by
    apply Set.ncard_le_ncard _ (Set.toFinite _)
    rw [hBeq]
    rintro v ⟨d, hd⟩
    have hbr : ((G \ R) ⊔ edge x t).IsBridge s(x, t) :=
      isBridge_sup_edge.2 (IsBridge.of_not_reachable hnr)
    have hne := hbr.notMem_edges_of_isCycle hd
    have hsub : ∀ e ∈ d.edges, e ∈ (G \ R).edgeSet := by
      intro e he
      have h' := d.edges_subset_edgeSet he
      induction e using Sym2.ind with
      | h a b =>
        rw [mem_edgeSet, sup_adj, edge_adj] at h'
        rcases h' with h' | ⟨h'', _⟩
        · exact h'
        · exfalso
          apply hne
          rcases h'' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact he
          · rw [Sym2.eq_swap]
            exact he
    exact ⟨d.transfer _ hsub, (Walk.isCycle_transfer hsub).2 hd⟩
  omega

lemma flip_step (G R : SimpleGraph W) (h3 : ∀ v, (G.neighborSet v).ncard = 3) (hR : Good G R)
    {x : W} (c : R.Walk x x) (hc : c.IsCycle) : ∃ R', Good G R' ∧ Psi G R' < Psi G R := by
  have hsupp : ∀ w ∈ c.support,
      (R.neighborSet w).ncard = 2 ∧ ((G \ R).neighborSet w).ncard ≤ 1 := by
    intro w hw
    have h2 := two_le_of_mem_cycle hc hw
    have := (hR.2 w).1
    have := ncard_add G R hR.1 w
    have := h3 w
    omega
  have hnn := hc.not_nil
  have hy : R.Adj x c.snd := c.adj_snd hnn
  have hz : R.Adj x c.penultimate := (c.adj_penultimate hnn).symm
  have hyz : c.snd ≠ c.penultimate := hc.snd_ne_penultimate
  have hys : c.snd ∈ c.support := c.getVert_mem_support 1
  have hzs : c.penultimate ∈ c.support := c.getVert_mem_support _
  have hxs : x ∈ c.support := c.start_mem_support
  have hon : OnCycle R x := ⟨c, hc⟩
  by_cases hry : (G \ R).Reachable x c.snd
  · by_cases hrz : (G \ R).Reachable x c.penultimate
    · exact (not_reach_both (fun v => (hR.2 v).2) hy.ne hz.ne hyz (hsupp x hxs).2
        (hsupp _ hys).2 (hsupp _ hzs).2 hry hrz).elim
    · exact do_flip G R h3 hR hz hon (hsupp x hxs).1 (hsupp _ hzs).1 hrz
  · exact do_flip G R h3 hR hy hon (hsupp x hxs).1 (hsupp _ hys).1 hry

omit [Fintype W] in
lemma sdiff_sdiff_self (G R : SimpleGraph W) (hR : R ≤ G) : G \ (G \ R) = R := by
  rw [sdiff_sdiff_right_self, inf_eq_right.2 hR]

lemma stageB (G : SimpleGraph W) (h3 : ∀ v, (G.neighborSet v).ncard = 3) :
    ∀ n, ∀ R, Good G R → Psi G R = n →
      ∃ R', Good G R' ∧ R'.IsAcyclic ∧ (G \ R').IsAcyclic := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro R hR hn
  by_cases hA : R.IsAcyclic
  · by_cases hB : (G \ R).IsAcyclic
    · exact ⟨R, hR, hA, hB⟩
    · simp only [IsAcyclic, not_forall, not_not] at hB
      obtain ⟨x, c, hc⟩ := hB
      have hR2 : Good G (G \ R) := by
        refine ⟨sdiff_le, fun v => ⟨(hR.2 v).2, ?_⟩⟩
        rw [sdiff_sdiff_self G R hR.1]
        exact (hR.2 v).1
      obtain ⟨R', hR', hlt⟩ := flip_step G (G \ R) h3 hR2 c hc
      have hps : Psi G (G \ R) = Psi G R := by
        unfold Psi
        rw [sdiff_sdiff_self G R hR.1, add_comm]
      exact ih _ (by omega) R' hR' rfl
  · simp only [IsAcyclic, not_forall, not_not] at hA
    obtain ⟨x, c, hc⟩ := hA
    obtain ⟨R', hR', hlt⟩ := flip_step G R h3 hR c hc
    exact ih _ (by omega) R' hR' rfl

lemma stageA (G : SimpleGraph W) [DecidableRel G.Adj] (hreg : ∀ v, G.degree v = 3) :
    ∃ f : W → W, Function.Injective f ∧ ∀ v, G.Adj v (f v) := by
  classical
  obtain ⟨f, hf, hf2⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective
    (fun v => G.neighborFinset v)).1 (by
      intro s
      have := Finset.card_mul_le_card_mul (r := G.Adj) (s := s)
        (t := s.biUnion (fun v => G.neighborFinset v)) (m := 3) (n := 3) ?_ ?_
      · omega
      · intro a ha
        rw [← hreg a, ← card_neighborFinset_eq_degree]
        apply Finset.card_le_card
        intro b hb
        rw [mem_neighborFinset] at hb
        simp only [Finset.bipartiteAbove, Finset.mem_filter, Finset.mem_biUnion,
          mem_neighborFinset]
        exact ⟨⟨a, ha, hb⟩, hb⟩
      · intro b _
        calc _ ≤ (G.neighborFinset b).card := by
              apply Finset.card_le_card
              intro a ha
              simp only [Finset.bipartiteBelow, Finset.mem_filter] at ha
              rw [mem_neighborFinset]
              exact ha.2.symm
          _ = 3 := by rw [card_neighborFinset_eq_degree, hreg])
  exact ⟨f, hf, fun v => by simpa using hf2 v⟩

end Aux

theorem linear_arboricity_conjecture.variants.cubic {V : Type} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : ∀ v, G.degree v = 3) :
    linearArboricity G = 2 := by
  have h3 : ∀ v, (G.neighborSet v).ncard = 3 := fun v => by rw [ncard_neighborSet, hreg]
  obtain ⟨f, hf, hfadj⟩ := stageA G hreg
  -- the 2-partition from the permutation `f`
  let R0 : SimpleGraph V := SimpleGraph.fromRel (fun u v => f u = v)
  have hR0le : R0 ≤ G := by
    rintro u v ⟨_, h | h⟩
    · subst h; exact hfadj u
    · subst h; exact (hfadj v).symm
  have hR0good : Good G R0 := by
    refine ⟨hR0le, fun v => ?_⟩
    obtain ⟨g, hg⟩ := (Finite.injective_iff_surjective.1 hf) v
    have hsub : R0.neighborSet v ⊆ {f v, g} := by
      rintro w ⟨_, h | h⟩
      · exact Or.inl h.symm
      · exact Or.inr (hf (h.trans hg.symm))
    have hle : (R0.neighborSet v).ncard ≤ 2 :=
      (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
        ((Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton]))
    have hmem : f v ∈ R0.neighborSet v := ⟨(hfadj v).ne, Or.inl rfl⟩
    have hpos : 0 < (R0.neighborSet v).ncard := (Set.ncard_pos (Set.toFinite _)).2 ⟨_, hmem⟩
    have := ncard_add G R0 hR0le v
    have := h3 v
    exact ⟨hle, by omega⟩
  obtain ⟨R, hR, hRa, hBa⟩ := stageB G h3 _ R0 hR0good rfl
  have hup : HasLinearForestDecomposition G 2 := by
    refine ⟨![R, G \ R], ?_, ?_⟩
    · intro i
      fin_cases i
      · exact ⟨⟨hRa, fun v => (hR.2 v).1⟩, hR.1⟩
      · exact ⟨⟨hBa, fun v => (hR.2 v).2⟩, sdiff_le⟩
    · intro u v
      constructor
      · intro h
        by_cases hr : R.Adj u v
        · refine ⟨0, by simpa using hr, ?_⟩
          intro j hj
          fin_cases j
          · rfl
          · exact absurd hr hj.2
        · refine ⟨1, by simp [h, hr], ?_⟩
          intro j hj
          fin_cases j
          · exact absurd hj hr
          · rfl
      · rintro ⟨i, hi, _⟩
        fin_cases i
        · exact hR.1 (by simpa using hi)
        · exact hi.1
  have hlow : ∀ k, HasLinearForestDecomposition G k → 2 ≤ k := by
    rintro k ⟨D, hD, hadj⟩
    obtain ⟨v⟩ := ‹Nonempty V›
    by_contra hk
    have hne : (G.neighborSet v).Nonempty := by
      rw [← Set.ncard_pos (Set.toFinite _), h3]
      omega
    obtain ⟨w, hw⟩ := hne
    have hk' : k = 0 ∨ k = 1 := by omega
    rcases hk' with rfl | rfl
    · obtain ⟨i, _⟩ := (hadj v w).1 hw
      exact i.elim0
    · have hsub : G.neighborSet v ⊆ (D 0).neighborSet v := by
        intro u hu
        obtain ⟨i, hi, _⟩ := (hadj v u).1 hu
        rwa [Subsingleton.elim i 0] at hi
      have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
      have h2 := (hD 0).1.2 v
      have h4 := h3 v
      omega
  unfold linearArboricity
  exact le_antisymm (Nat.sInf_le hup) (le_csInf ⟨2, hup⟩ fun k hk => hlow k hk)

end LinearArboricityConjecture
