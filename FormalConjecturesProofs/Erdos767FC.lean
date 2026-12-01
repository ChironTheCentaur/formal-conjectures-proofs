module

public import Mathlib.Combinatorics.SimpleGraph.Walk.Chord
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Order.Lattice.Nat

@[expose] public section

set_option autoImplicit false

open SimpleGraph

namespace Erdos767

def HasCycleWithIncidentChords {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧
    ∃ f : Fin k → V, Function.Injective f ∧ ∀ i, c.IsChord s(v, f i)

open scoped Classical in
noncomputable def g (k n : ℕ) : ℕ :=
  sSup {m | ∃ G : SimpleGraph (Fin n),
    ¬ HasCycleWithIncidentChords G k ∧ G.edgeFinset.card = m}

/-! ### Helper lemmas on chords, cycles, paths, and vertex deletion -/

private lemma HasCycleWithIncidentChords.map {V W : Type*} {H : SimpleGraph W}
    {G : SimpleGraph V} {k : ℕ} (φ : H →g G) (hφ : Function.Injective φ)
    (h : HasCycleWithIncidentChords H k) : HasCycleWithIncidentChords G k := by
  rcases h with ⟨v, c, hc, f, hf, hch⟩
  refine ⟨φ v, c.map φ, (Walk.isCycle_map_iff_of_injective hφ).mpr hc,
    φ ∘ f, hφ.comp hf, fun i => ?_⟩
  have hi := hch i
  rw [Walk.isChord_sym2Mk] at hi ⊢
  refine ⟨φ.map_adj hi.1, ?_, ?_, ?_⟩
  · rw [Walk.edges_map, List.mem_map]
    rintro ⟨e, he, hmap⟩
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Sym2.map_mk, Sym2.eq_iff] at hmap
      rcases hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have ha := hφ h1
        have hb := hφ h2
        subst ha hb
        exact hi.2.1 he
      · have ha := hφ h1
        have hb := hφ h2
        subst ha hb
        rw [Sym2.eq_swap] at he
        exact hi.2.1 he
  · rw [Walk.support_map]
    exact List.mem_map_of_mem hi.2.2.1
  · rw [Walk.support_map]
    exact List.mem_map_of_mem hi.2.2.2

private lemma isPath_getVert_injOn {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) {i j : ℕ}
    (hi : i ≤ p.length) (hj : j ≤ p.length)
    (heq : p.getVert i = p.getVert j) : i = j := by
  have hi' : i < p.support.length := by rw [Walk.length_support]; omega
  have hj' : j < p.support.length := by rw [Walk.length_support]; omega
  rw [p.getVert_eq_support_getElem hi, p.getVert_eq_support_getElem hj] at heq
  exact (hp.support_nodup.getElem_inj_iff (hi := hi') (hj := hj')).mp heq

private lemma isPath_eq_getVert_one_of_mem_edges {V : Type*} {G : SimpleGraph V} {u v x : V}
    {p : G.Walk u v} (hp : p.IsPath) (he : s(u, x) ∈ p.edges) : x = p.getVert 1 := by
  rw [Walk.mk_mem_edges_iff_exists] at he
  rcases he with ⟨j, hj, heq⟩
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hj0 : j = 0 :=
      isPath_getVert_injOn hp (by omega) (Nat.zero_le _) (h1.trans p.getVert_zero.symm)
    subst hj0
    exact h2.symm
  · have hj1 : j + 1 = 0 :=
      isPath_getVert_injOn hp (by omega) (Nat.zero_le _) (h2.trans p.getVert_zero.symm)
    omega

/-- Core structural lemma (Dirac/Pósa longest-path argument):
Every finite nonempty graph of minimum degree `≥ d` (with `d ≥ 2`) contains a cycle `c`
at some vertex `v` with at least `d - 2` chords incident to `v`. -/
private lemma exists_cycle_with_chords_of_minDegree {W : Type*} [Fintype W] [Nonempty W]
    [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj] {d : ℕ} (hd : 2 ≤ d)
    (hmin : ∀ u : W, d ≤ H.degree u) :
    HasCycleWithIncidentChords H (d - 2) := by
  obtain ⟨v, w, p, hp, hmax⟩ := Walk.exists_isPath_forall_isPath_length_le_length H
  have hnbr_mem : ∀ x, H.Adj v x → x ∈ p.support := by
    intro x hx
    by_contra hxn
    have hp' : (Walk.cons hx.symm p).IsPath := (Walk.cons_isPath_iff hx.symm p).mpr ⟨hp, hxn⟩
    have hle := hmax x w (Walk.cons hx.symm p) hp'
    simp at hle
  let I : Finset ℕ := (Finset.Icc 1 p.length).filter (fun i => H.Adj v (p.getVert i))
  have hI_image : I.image p.getVert = H.neighborFinset v := by
    ext x
    simp only [I, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc, mem_neighborFinset]
    constructor
    · rintro ⟨i, ⟨_, hadj⟩, rfl⟩
      exact hadj
    · intro hadj
      obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp (hnbr_mem x hadj)
      refine ⟨i, ⟨⟨?_, hi⟩, hadj⟩, rfl⟩
      by_contra h0
      have hi0 : i = 0 := by omega
      subst hi0
      rw [Walk.getVert_zero] at hadj
      exact H.loopless.irrefl v hadj
  have hI_inj : Set.InjOn p.getVert (I : Set ℕ) := by
    intro i hi j hj heq
    simp only [I, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_Icc] at hi hj
    exact isPath_getVert_injOn hp hi.1.2 hj.1.2 heq
  have hI_card : I.card = H.degree v := by
    rw [← card_neighborFinset_eq_degree, ← hI_image, Finset.card_image_of_injOn hI_inj]
  have hd_le_I : d ≤ I.card := hI_card ▸ hmin v
  have hI_ne : I.Nonempty := Finset.card_pos.mp (by omega)
  let m : ℕ := I.max' hI_ne
  have hm_mem : m ∈ I := Finset.max'_mem I hI_ne
  have hm_lo : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm_mem).1).1
  have hm_hi : m ≤ p.length := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm_mem).1).2
  have hadj_m : H.Adj v (p.getVert m) := (Finset.mem_filter.mp hm_mem).2
  have hI_sub : I ⊆ Finset.Icc 1 m := by
    intro i hi
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).1,
      Finset.le_max' I i hi⟩
  have hm_ge_2 : 2 ≤ m := by
    have h1 := Finset.card_le_card hI_sub
    rw [Nat.card_Icc] at h1
    omega
  have h1_mem : 1 ∈ I := by
    simp only [I, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨le_rfl, by omega⟩, ?_⟩
    have h01 := p.adj_getVert_succ (by omega : 0 < p.length)
    rwa [Walk.getVert_zero] at h01
  let q : H.Walk v (p.getVert m) := p.take m
  have hq_path : q.IsPath := hp.take m
  have hq_not_m : s(v, p.getVert m) ∉ q.edges := by
    intro he
    have h1 := isPath_eq_getVert_one_of_mem_edges hq_path he
    have hq1 : q.getVert 1 = p.getVert 1 := by
      simp only [q, Walk.take_getVert]
      congr 1
      omega
    rw [hq1] at h1
    have hm1 : m = 1 := isPath_getVert_injOn hp hm_hi (by omega) h1
    omega
  let c : H.Walk v v := Walk.cons hadj_m q.reverse
  have hc : c.IsCycle := by
    rw [Walk.cons_isCycle_iff]
    exact ⟨hq_path.reverse, by simpa [Walk.edges_reverse] using hq_not_m⟩
  let J : Finset ℕ := (I.erase 1).erase m
  have hJ_card : d - 2 ≤ J.card := by
    have hm_er : m ∈ I.erase 1 := Finset.mem_erase.mpr ⟨by omega, hm_mem⟩
    have h1 : J.card = (I.erase 1).card - 1 := Finset.card_erase_of_mem hm_er
    have h2 : (I.erase 1).card = I.card - 1 := Finset.card_erase_of_mem h1_mem
    omega
  obtain ⟨J', hJ'_sub, hJ'_card⟩ := Finset.exists_subset_card_eq hJ_card
  let e : Fin (d - 2) ≃ J' := (J'.equivFinOfCardEq hJ'_card).symm
  refine ⟨v, c, hc, fun a => p.getVert (e a).1, ?_, ?_⟩
  · intro a b hab
    have haI : (e a).1 ∈ I :=
      Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hJ'_sub (e a).2))
    have hbI : (e b).1 ∈ I :=
      Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hJ'_sub (e b).2))
    have hval : (e a).1 = (e b).1 := hI_inj haI hbI hab
    exact e.injective (Subtype.ext hval)
  · intro a
    set i : ℕ := (e a).1
    have hiJ : i ∈ J := hJ'_sub (e a).2
    have hi_ne_m : i ≠ m := (Finset.mem_erase.mp hiJ).1
    have hi_er1 : i ∈ I.erase 1 := (Finset.mem_erase.mp hiJ).2
    have hi_ne_1 : i ≠ 1 := (Finset.mem_erase.mp hi_er1).1
    have hiI : i ∈ I := (Finset.mem_erase.mp hi_er1).2
    have hi_le_m : i ≤ m := Finset.le_max' I i hiI
    have hi_le_len : i ≤ p.length := (Finset.mem_Icc.mp (Finset.mem_filter.mp hiI).1).2
    have hadj_i : H.Adj v (p.getVert i) := (Finset.mem_filter.mp hiI).2
    rw [Walk.isChord_sym2Mk]
    refine ⟨hadj_i, ?_, c.start_mem_support, ?_⟩
    · simp only [c, Walk.edges_cons, List.mem_cons, Walk.edges_reverse, List.mem_reverse, not_or]
      constructor
      · intro heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hi_ne_m (isPath_getVert_injOn hp hi_le_len hm_hi h2)
        · exact H.ne_of_adj hadj_m h1
      · intro he
        have h1 := isPath_eq_getVert_one_of_mem_edges hq_path he
        have hq1 : q.getVert 1 = p.getVert 1 := by
          simp only [q, Walk.take_getVert]
          congr 1
          omega
        rw [hq1] at h1
        exact hi_ne_1 (isPath_getVert_injOn hp hi_le_len (by omega) h1)
    · simp only [c, Walk.support_cons, List.mem_cons, Walk.support_reverse, List.mem_reverse]
      right
      have hqi : q.getVert i = p.getVert i := by
        simp only [q, Walk.take_getVert]
        congr 1
        omega
      rw [← hqi]
      exact q.getVert_mem_support i

private lemma card_subtype_ne {V : Type*} [Fintype V] [DecidableEq V] (v : V) :
    Fintype.card {x : V | x ≠ v} = Fintype.card V - 1 := by
  rw [Fintype.card_subtype]
  have h : Finset.univ.filter (fun x : V => x ∈ {x : V | x ≠ v}) = Finset.univ.erase v := by
    ext x
    simp
  rw [h, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]

private lemma card_edgeFinset_eq_induce_add_degree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.edgeFinset.card = (G.induce {x : V | x ≠ v}).edgeFinset.card + G.degree v := by
  let S : Set V := {x : V | x ≠ v}
  have h1 : (G.induce S).edgeFinset.card =
      (G.edgeFinset.filter (fun e => ¬ v ∈ e)).card := by
    rw [← Finset.card_map (Function.Embedding.subtype (· ∈ S)).sym2Map,
      SimpleGraph.map_edgeFinset_induce]
    congr 1
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [S, Finset.mem_inter, mem_edgeFinset, mem_edgeSet, Finset.mem_sym2_iff,
        Set.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_filter, Sym2.mem_iff, not_or]
      constructor
      · rintro ⟨hadj, hxy⟩
        exact ⟨hadj, fun hvx => hxy x (Or.inl rfl) hvx.symm,
          fun hvy => hxy y (Or.inr rfl) hvy.symm⟩
      · rintro ⟨hadj, hxv, hyv⟩
        refine ⟨hadj, fun z hz => ?_⟩
        rcases hz with rfl | rfl
        · exact Ne.symm hxv
        · exact Ne.symm hyv
  have h2 : G.degree v = (G.edgeFinset.filter (fun e => v ∈ e)).card := by
    rw [← G.card_incidenceFinset_eq_degree, G.incidenceFinset_eq_filter]
  rw [h1, h2, add_comm]
  exact (Finset.card_filter_add_card_filter_not (s := G.edgeFinset) (fun e => v ∈ e)).symm

private lemma not_hasCycleWithIncidentChords_bot {V : Type*} (k : ℕ) :
    ¬ HasCycleWithIncidentChords (⊥ : SimpleGraph V) k := by
  rintro ⟨v, c, hc, -⟩
  exact hc.isCircuit.ne_bot rfl

open scoped Classical in
private lemma g_set_nonempty (k n : ℕ) :
    {m | ∃ G : SimpleGraph (Fin n),
      ¬ HasCycleWithIncidentChords G k ∧ G.edgeFinset.card = m}.Nonempty :=
  ⟨0, ⊥, not_hasCycleWithIncidentChords_bot k, by simp⟩

open scoped Classical in
private lemma g_set_bddAbove (k n : ℕ) :
    BddAbove {m | ∃ G : SimpleGraph (Fin n),
      ¬ HasCycleWithIncidentChords G k ∧ G.edgeFinset.card = m} := by
  refine ⟨n.choose 2, ?_⟩
  rintro m ⟨G, -, rfl⟩
  simpa using G.card_edgeFinset_le_card_choose_two

/-! ### Theorem 1: Czipszer's Theorem -/

private lemma hasCycleWithIncidentChords_of_card_edgeFinset_gt (k : ℕ) :
    ∀ (n : ℕ) {V : Type} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n →
      (k + 1) * n < G.edgeFinset.card →
      HasCycleWithIncidentChords G k := by
  intro n
  induction n with
  | zero =>
    intro V _ _ G _ hcard hgt
    have hle := G.card_edgeFinset_le_card_choose_two
    rw [hcard] at hle
    have h0 : Nat.choose 0 2 = 0 := rfl
    omega
  | succ n ih =>
    intro V _ _ G _ hcard hgt
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    by_cases hmin : ∀ v : V, k + 2 ≤ G.degree v
    · have h := exists_cycle_with_chords_of_minDegree G (by omega : 2 ≤ k + 2) hmin
      simpa using h
    · have hex : ∃ v : V, G.degree v ≤ k + 1 := by
        by_contra hall
        apply hmin
        intro v
        by_contra hlt
        exact hall ⟨v, by omega⟩
      rcases hex with ⟨v, hv⟩
      let S : Set V := {x : V | x ≠ v}
      let G' : SimpleGraph S := G.induce S
      have hcard' : Fintype.card S = n := by
        have h : Fintype.card S = Fintype.card V - 1 := card_subtype_ne v
        omega
      have hedge : G.edgeFinset.card = G'.edgeFinset.card + G.degree v :=
        card_edgeFinset_eq_induce_add_degree G v
      have hgt' : (k + 1) * n < G'.edgeFinset.card := by
        rw [Nat.mul_succ] at hgt
        omega
      have hG' := ih G' hcard' hgt'
      exact hG'.map (Embedding.induce S).toHom Subtype.val_injective

theorem erdos_767.variants.czipszer (k n : ℕ) : g k n ≤ (k + 1) * n := by
  classical
  unfold g
  apply csSup_le (g_set_nonempty k n)
  rintro m ⟨G, hno, rfl⟩
  by_contra hlt
  exact hno (hasCycleWithIncidentChords_of_card_edgeFinset_gt k n G
    (Fintype.card_fin n) (by omega))

/-! ### Theorem 2: Pósa's Theorem -/

private lemma hasCycleWithChord_card_four {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : Fintype.card V = 4) (hedge : 5 ≤ G.edgeFinset.card) :
    HasCycleWithIncidentChords G 1 := by
  have hsum : ∑ x : V, G.degree x = 2 * G.edgeFinset.card :=
    G.sum_degrees_eq_twice_card_edges
  have hdeg_le : ∀ x : V, G.degree x ≤ 3 := fun x => by
    have := G.degree_lt_card_verts x
    omega
  let H3 : Finset V := Finset.univ.filter (fun x => G.degree x = 3)
  have hH3_card : 2 ≤ H3.card := by
    by_contra hlt
    have hle1 : H3.card ≤ 1 := by omega
    have hsplit : ∑ x : V, G.degree x =
        (∑ x ∈ H3, G.degree x) + (∑ x ∈ Finset.univ \ H3, G.degree x) := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff)]
      congr 1
      ext x
      simp [Finset.mem_union]
    have hsum1 : ∑ x ∈ H3, G.degree x ≤ 3 * H3.card := by
      calc ∑ x ∈ H3, G.degree x ≤ ∑ _x ∈ H3, 3 := Finset.sum_le_sum fun x _ => hdeg_le x
        _ = 3 * H3.card := by simp [mul_comm]
    have hsum2 : ∑ x ∈ Finset.univ \ H3, G.degree x ≤ 2 * (Finset.univ \ H3).card := by
      calc ∑ x ∈ Finset.univ \ H3, G.degree x
          ≤ ∑ _x ∈ Finset.univ \ H3, 2 := Finset.sum_le_sum fun x hx => by
            have hxnot : x ∉ H3 := (Finset.mem_sdiff.mp hx).2
            have hne3 : G.degree x ≠ 3 := by simpa [H3] using hxnot
            have := hdeg_le x
            omega
        _ = 2 * (Finset.univ \ H3).card := by simp [mul_comm]
    have hcard_sdiff : (Finset.univ \ H3).card = 4 - H3.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcard]
    omega
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < H3.card)
  have hu_deg : G.degree u = 3 := (Finset.mem_filter.mp hu).2
  have hv_deg : G.degree v = 3 := (Finset.mem_filter.mp hv).2
  have hu_univ : G.IsUniversal u := (G.degree_eq_card_sub_one u).mp (by omega)
  have hv_univ : G.IsUniversal v := (G.degree_eq_card_sub_one v).mp (by omega)
  let R : Finset V := Finset.univ \ {u, v}
  have hR_card : R.card = 2 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcard, Finset.card_pair huv]
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < R.card)
  have ha_ne_u : a ≠ u := by
    have := (Finset.mem_sdiff.mp ha).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this
    exact this.1
  have ha_ne_v : a ≠ v := by
    have := (Finset.mem_sdiff.mp ha).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this
    exact this.2
  have hb_ne_u : b ≠ u := by
    have := (Finset.mem_sdiff.mp hb).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this
    exact this.1
  have hb_ne_v : b ≠ v := by
    have := (Finset.mem_sdiff.mp hb).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this
    exact this.2
  have hua : G.Adj u a := hu_univ ha_ne_u.symm
  have hav : G.Adj a v := (hv_univ ha_ne_v.symm).symm
  have hvb : G.Adj v b := hv_univ hb_ne_v.symm
  have hbu : G.Adj b u := (hu_univ hb_ne_u.symm).symm
  have huv_adj : G.Adj u v := hu_univ huv
  let c : G.Walk u u := Walk.cons hua (Walk.cons hav (Walk.cons hvb (Walk.cons hbu Walk.nil)))
  have hc : c.IsCycle := by
    rw [Walk.isCycle_def, Walk.isTrail_def]
    refine ⟨?_, ?_, ?_⟩
    · simp [c, huv, huv.symm, hab, ha_ne_u, ha_ne_u.symm,
        ha_ne_v, hb_ne_u, hb_ne_u.symm, hb_ne_v.symm]
    · simp [c]
    · simp [c, huv.symm, hab, ha_ne_u, ha_ne_v, hb_ne_u, hb_ne_v.symm]
  refine ⟨u, c, hc, fun _ => v, Function.injective_of_subsingleton _, fun _ => ?_⟩
  rw [Walk.isChord_sym2Mk]
  refine ⟨huv_adj, ?_, ?_, ?_⟩
  · simp [c, huv, huv.symm, ha_ne_u.symm, ha_ne_v.symm, hb_ne_u.symm, hb_ne_v.symm]
  · simp [c]
  · simp [c]

private lemma hasCycleWithChord_of_card_edgeFinset_ge :
    ∀ (n : ℕ), 4 ≤ n →
    ∀ {V : Type} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n →
      2 * n - 3 ≤ G.edgeFinset.card →
      HasCycleWithIncidentChords G 1 := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro V _ _ G _ hcard hedge
    exact hasCycleWithChord_card_four G hcard hedge
  | succ n hn ih =>
    intro V _ _ G _ hcard hedge
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    by_cases hmin : ∀ v : V, 3 ≤ G.degree v
    · exact exists_cycle_with_chords_of_minDegree G (by omega : 2 ≤ 3) hmin
    · have hex : ∃ v : V, G.degree v ≤ 2 := by
        by_contra hall
        apply hmin
        intro v
        by_contra hlt
        exact hall ⟨v, by omega⟩
      rcases hex with ⟨v, hv⟩
      let S : Set V := {x : V | x ≠ v}
      let G' : SimpleGraph S := G.induce S
      have hcard' : Fintype.card S = n := by
        have h : Fintype.card S = Fintype.card V - 1 := card_subtype_ne v
        omega
      have hedge_eq : G.edgeFinset.card = G'.edgeFinset.card + G.degree v :=
        card_edgeFinset_eq_induce_add_degree G v
      have hedge' : 2 * n - 3 ≤ G'.edgeFinset.card := by omega
      have hG' := ih G' hcard' hedge'
      exact hG'.map (Embedding.induce S).toHom Subtype.val_injective

/-- The extremal bipartite graph `K_{2, n - 2}` on `Fin n`. -/
private def posaGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := (u.val < 2 ∧ 2 ≤ v.val) ∨ (2 ≤ u.val ∧ v.val < 2)
  symm := ⟨fun _ _ h => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩⟩
  loopless := ⟨fun _ h => by omega⟩

open scoped Classical in
private lemma card_edgeFinset_posaGraph (n : ℕ) (hn : 2 ≤ n) :
    (posaGraph n).edgeFinset.card = 2 * n - 4 := by
  let A : Finset (Fin n) := Finset.univ.filter (fun u => u.val < 2)
  let B : Finset (Fin n) := Finset.univ.filter (fun u => 2 ≤ u.val)
  have hA_eq : A = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
    ext u
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff]
    omega
  have hA_card : A.card = 2 := by
    rw [hA_eq, Finset.card_pair]
    intro h
    have := congrArg Fin.val h
    simp at this
  have hAB_sum : A.card + B.card = n := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (fun u : Fin n => u.val < 2)
    have hB : B = Finset.univ.filter (fun u : Fin n => ¬ u.val < 2) := by
      ext u
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    rw [← hB, Finset.card_univ, Fintype.card_fin] at h
    exact h
  have hB_card : B.card = n - 2 := by omega
  let f : Fin n × Fin n → Sym2 (Fin n) := fun p => s(p.1, p.2)
  have himg : (A ×ˢ B).image f = (posaGraph n).edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_edgeFinset, mem_edgeSet]
      simp only [Finset.mem_image, Finset.mem_product, posaGraph, A, B, Finset.mem_filter,
        Finset.mem_univ, true_and, f, Sym2.eq_iff]
      constructor
      · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact Or.inl ⟨ha, hb⟩
        · exact Or.inr ⟨hb, ha⟩
      · rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
        · exact ⟨(u, v), ⟨hu, hv⟩, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨(v, u), ⟨hv, hu⟩, Or.inr ⟨rfl, rfl⟩⟩
  have hinj : Set.InjOn f ((A ×ˢ B : Finset (Fin n × Fin n)) : Set (Fin n × Fin n)) := by
    rintro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq
    simp only [Finset.mem_coe, Finset.mem_product, A, B, Finset.mem_filter, Finset.mem_univ,
      true_and] at h1 h2
    simp only [f, Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨h12, h21⟩
    · rfl
    · exfalso; omega
  rw [← himg, Finset.card_image_of_injOn hinj, Finset.card_product, hA_card, hB_card]
  omega

private lemma three_neighbors_of_isCycle_isChord {V : Type*} {G : SimpleGraph V} {u y : V}
    {c : G.Walk u u} (hc : c.IsCycle) (hch : c.IsChord s(u, y)) :
    ∃ a b : V, a ≠ b ∧ a ≠ y ∧ b ≠ y ∧ G.Adj u a ∧ G.Adj u b ∧ G.Adj u y := by
  rw [Walk.isChord_sym2Mk] at hch
  have hlen : 3 ≤ c.length := hc.isCircuit.three_le_length
  refine ⟨c.getVert 1, c.getVert (c.length - 1), ?_, ?_, ?_, ?_, ?_, hch.1⟩
  · intro heq
    have hdp : c.dropLast.IsPath := hc.isPath_dropLast
    have hdl_len : c.dropLast.length = c.length - 1 := by
      simp [Walk.dropLast, Walk.take_length]
    have h1 : c.dropLast.getVert 1 = c.getVert 1 := by
      simp only [Walk.dropLast, Walk.take_getVert]
      congr 1
      omega
    have h2 : c.dropLast.getVert (c.length - 1) = c.getVert (c.length - 1) := by
      simp only [Walk.dropLast, Walk.take_getVert, min_self]
    have hinj := isPath_getVert_injOn hdp (by omega : 1 ≤ c.dropLast.length)
      (by omega : c.length - 1 ≤ c.dropLast.length) (h1.trans (heq.trans h2.symm))
    omega
  · intro heq
    apply hch.2.1
    rw [← heq, Walk.mk_mem_edges_iff_exists]
    exact ⟨0, by omega, by simp [Walk.getVert_zero]⟩
  · intro heq
    apply hch.2.1
    rw [← heq, Walk.mk_mem_edges_iff_exists]
    refine ⟨c.length - 1, by omega, ?_⟩
    have hlast : c.getVert (c.length - 1 + 1) = u := by
      rw [show c.length - 1 + 1 = c.length by omega, Walk.getVert_length]
    rw [hlast, Sym2.eq_swap]
  · have h := c.adj_getVert_succ (by omega : 0 < c.length)
    rwa [Walk.getVert_zero] at h
  · have h := c.adj_getVert_succ (by omega : c.length - 1 < c.length)
    have hlast : c.getVert (c.length - 1 + 1) = u := by
      rw [show c.length - 1 + 1 = c.length by omega, Walk.getVert_length]
    rw [hlast] at h
    exact h.symm

private lemma not_posaGraph_chord_at_ge_two {n : ℕ} {u y : Fin n} (hu : 2 ≤ u.val)
    {c : (posaGraph n).Walk u u} (hc : c.IsCycle) (hch : c.IsChord s(u, y)) : False := by
  obtain ⟨a, b, hab, hay, hby, hua, hub, huy⟩ := three_neighbors_of_isCycle_isChord hc hch
  have ha : a.val < 2 := by
    rcases hua with ⟨h1, _⟩ | ⟨_, h2⟩ <;> omega
  have hb : b.val < 2 := by
    rcases hub with ⟨h1, _⟩ | ⟨_, h2⟩ <;> omega
  have hy : y.val < 2 := by
    rcases huy with ⟨h1, _⟩ | ⟨_, h2⟩ <;> omega
  have hab' : a.val ≠ b.val := Fin.val_ne_of_ne hab
  have hay' : a.val ≠ y.val := Fin.val_ne_of_ne hay
  have hby' : b.val ≠ y.val := Fin.val_ne_of_ne hby
  omega

private lemma not_hasCycleWithIncidentChords_posaGraph (n : ℕ) :
    ¬ HasCycleWithIncidentChords (posaGraph n) 1 := by
  rintro ⟨v, c, hc, f, -, hch⟩
  have h0 := hch 0
  set x : Fin n := f 0
  by_cases hv : 2 ≤ v.val
  · exact not_posaGraph_chord_at_ge_two hv hc h0
  · rw [Walk.isChord_sym2Mk] at h0
    have hx_ge : 2 ≤ x.val := by
      rcases h0.1 with ⟨_, h2⟩ | ⟨h1, _⟩ <;> omega
    have hx_mem : x ∈ c.support := h0.2.2.2
    let c' : (posaGraph n).Walk x x := c.rotate x hx_mem
    have hc' : c'.IsCycle := hc.rotate hx_mem
    have hch' : c'.IsChord s(x, v) := by
      rw [Walk.isChord_sym2Mk]
      refine ⟨h0.1.symm, ?_, c'.start_mem_support, ?_⟩
      · intro he
        have he' : s(v, x) ∈ c.edges := by
          rw [Sym2.eq_swap]
          exact (c.rotate_edges x hx_mem).perm.mem_iff.mp he
        exact h0.2.1 he'
      · exact (Walk.mem_support_rotate_iff c x hx_mem).mpr h0.2.2.1
    exact not_posaGraph_chord_at_ge_two hx_ge hc' hch'

theorem erdos_767.variants.posa (n : ℕ) (hn : 4 ≤ n) : g 1 n = 2 * n - 4 := by
  classical
  apply le_antisymm
  · unfold g
    apply csSup_le (g_set_nonempty 1 n)
    rintro m ⟨G, hno, rfl⟩
    by_contra hlt
    exact hno (hasCycleWithChord_of_card_edgeFinset_ge n hn G (Fintype.card_fin n) (by omega))
  · unfold g
    apply le_csSup (g_set_bddAbove 1 n)
    exact ⟨posaGraph n, not_hasCycleWithIncidentChords_posaGraph n,
      card_edgeFinset_posaGraph n (by omega)⟩

end Erdos767

