module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section
open scoped Classical

namespace Finset

def HasPropertyB {α : Type*} (F : Finset (Finset α)) : Prop :=
  ∃ f : α → Fin 2, ∀ A ∈ F, ∃ x ∈ A, ∃ y ∈ A, f x ≠ f y

def hypergraphInduce {V : Type*} (H : Finset (Finset V)) (S : Finset V) : Finset (Finset V) :=
  H.filter (· ⊆ S)

end Finset

end

namespace Erdos1022

def SparseImpliesPropertyB (t : ℕ) (c : ℝ) : Prop :=
  ∀ F : Finset (Finset ℕ), (∀ A ∈ F, t ≤ A.card) →
    (∀ X : Finset ℕ, X.Nonempty → ((F.hypergraphInduce X).card : ℝ) < c * (X.card : ℝ)) →
    F.HasPropertyB

private lemma sparseImpliesPropertyB_le_one {c : ℝ} (hc : SparseImpliesPropertyB 2 c) : c ≤ 1 := by
  by_contra hlt
  push Not at hlt
  let F : Finset (Finset ℕ) := {{0, 1}, {1, 2}, {0, 2}}
  have hcard : ∀ A ∈ F, 2 ≤ A.card := by decide
  have hFcard : F.card = 3 := by decide
  have hsparse : ∀ X : Finset ℕ, X.Nonempty → ((F.hypergraphInduce X).card : ℝ) < c * (X.card : ℝ) := by
    intro X hX
    have hXpos : 1 ≤ X.card := hX.card_pos
    by_cases h1 : X.card = 1
    · have hempty : F.hypergraphInduce X = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro A hA
        simp only [Finset.hypergraphInduce, Finset.mem_filter] at hA
        have h2 := hcard A hA.1
        have hle := Finset.card_le_card hA.2
        omega
      rw [hempty, Finset.card_empty, h1]
      norm_num
      linarith
    · by_cases h2 : X.card = 2
      · have hsub : F.hypergraphInduce X ⊆ {X} := by
          intro A hA
          simp only [Finset.hypergraphInduce, Finset.mem_filter] at hA
          rw [Finset.mem_singleton]
          exact Finset.eq_of_subset_of_card_le hA.2 (by have := hcard A hA.1; omega)
        have hcle : (F.hypergraphInduce X).card ≤ 1 := by
          simpa using Finset.card_le_card hsub
        have hcleR : ((F.hypergraphInduce X).card : ℝ) ≤ 1 := by exact_mod_cast hcle
        rw [h2]
        norm_num
        linarith
      · have h3 : 3 ≤ X.card := by omega
        have hcle : (F.hypergraphInduce X).card ≤ 3 := by
          calc
            (F.hypergraphInduce X).card ≤ F.card := Finset.card_le_card (fun A hA => by
              simp only [Finset.hypergraphInduce, Finset.mem_filter] at hA
              exact hA.1)
            _ = 3 := hFcard
        have hcleR : ((F.hypergraphInduce X).card : ℝ) ≤ 3 := by exact_mod_cast hcle
        have h3R : (3 : ℝ) ≤ (X.card : ℝ) := by exact_mod_cast h3
        nlinarith
  obtain ⟨f, hf⟩ := hc F hcard hsparse
  have h01 : f 0 ≠ f 1 := by
    obtain ⟨x, hx, y, hy, hxy⟩ := hf {0, 1} (by decide)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hxy rfl).elim
    · exact hxy
    · exact hxy.symm
    · exact (hxy rfl).elim
  have h12 : f 1 ≠ f 2 := by
    obtain ⟨x, hx, y, hy, hxy⟩ := hf {1, 2} (by decide)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hxy rfl).elim
    · exact hxy
    · exact hxy.symm
    · exact (hxy rfl).elim
  have h02 : f 0 ≠ f 2 := by
    obtain ⟨x, hx, y, hy, hxy⟩ := hf {0, 2} (by decide)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hxy rfl).elim
    · exact hxy
    · exact hxy.symm
    · exact (hxy rfl).elim
  have h0 : (f 0).val < 2 := (f 0).isLt
  have h1 : (f 1).val < 2 := (f 1).isLt
  have h2 : (f 2).val < 2 := (f 2).isLt
  have hv01 : (f 0).val ≠ (f 1).val := fun h => h01 (Fin.ext h)
  have hv12 : (f 1).val ≠ (f 2).val := fun h => h12 (Fin.ext h)
  have hv02 : (f 0).val ≠ (f 2).val := fun h => h02 (Fin.ext h)
  omega

private def HasForestSDR (V I : Finset ℕ) (A : ℕ → Finset ℕ) : Prop :=
  ∃ (T : SimpleGraph ℕ) (e : ℕ → Sym2 ℕ),
    T.IsAcyclic ∧
    (∀ u v, T.Adj u v → u ∈ V ∧ v ∈ V) ∧
    Set.InjOn e I ∧
    (∀ i ∈ I, e i ∈ T.edgeSet ∧ ∀ u ∈ e i, u ∈ A i)

private lemma isAcyclic_single_edge (u v : ℕ) :
    (SimpleGraph.fromEdgeSet ({s(u, v)} : Set (Sym2 ℕ))).IsAcyclic := by
  rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
  intro a b hab
  rw [SimpleGraph.fromEdgeSet_adj] at hab
  rcases hab with ⟨heq, hne⟩
  rw [SimpleGraph.isBridge_iff]
  rintro ⟨p⟩
  have hbot : (SimpleGraph.fromEdgeSet ({s(u, v)} : Set (Sym2 ℕ))).deleteEdges {s(a, b)} = ⊥ := by
    rw [Set.mem_singleton_iff] at heq
    rw [heq, SimpleGraph.deleteEdges_fromEdgeSet, Set.sdiff_self, SimpleGraph.fromEdgeSet_empty]
  rw [hbot] at p
  cases p with
  | nil => exact hne rfl
  | cons hadj _ => exact hadj

private lemma contract_edge_cond {V X : Finset ℕ} {xstar : ℕ}
    (hxstar : xstar ∉ V) {S : Finset ℕ} (hSV : S ⊆ V) (hcard : 2 ≤ S.card) (hnot : ¬ S ⊆ X) :
    S.image (fun v => if v ∈ X then xstar else v) ⊆ (V \ X) ∪ {xstar} ∧
    2 ≤ (S.image (fun v => if v ∈ X then xstar else v)).card := by
  let φ : ℕ → ℕ := fun v => if v ∈ X then xstar else v
  constructor
  · intro z hz
    rw [Finset.mem_image] at hz
    rcases hz with ⟨w, hwS, rfl⟩
    by_cases hwX : w ∈ X
    · simp [hwX]
    · simp only [hwX, ↓reduceIte]
      exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hSV hwS, hwX⟩)
  · by_cases hinter : (S ∩ X).Nonempty
    · obtain ⟨a, ha⟩ := hinter
      rw [Finset.mem_inter] at ha
      obtain ⟨b, hbS, hbX⟩ := Finset.not_subset.mp hnot
      have hxa : xstar ∈ S.image φ := Finset.mem_image.mpr ⟨a, ha.1, by simp [φ, ha.2]⟩
      have hxb : b ∈ S.image φ := Finset.mem_image.mpr ⟨b, hbS, by simp [φ, hbX]⟩
      have hne : xstar ≠ b := fun h => hxstar (h ▸ hSV hbS)
      have hpair : ({xstar, b} : Finset ℕ) ⊆ S.image φ := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      calc
        2 = ({xstar, b} : Finset ℕ).card := (Finset.card_pair hne).symm
        _ ≤ (S.image φ).card := Finset.card_le_card hpair
    · rw [Finset.not_nonempty_iff_eq_empty] at hinter
      have heq : S.image φ = S := by
        ext z
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨w, hwS, rfl⟩
          have hwX : w ∉ X := fun h => by
            have : w ∈ S ∩ X := Finset.mem_inter.mpr ⟨hwS, h⟩
            rw [hinter] at this
            exact Finset.notMem_empty w this
          simpa [φ, hwX] using hwS
        · intro hzS
          have hzX : z ∉ X := fun h => by
            have : z ∈ S ∩ X := Finset.mem_inter.mpr ⟨hzS, h⟩
            rw [hinter] at this
            exact Finset.notMem_empty z this
          exact ⟨z, hzS, by simp [φ, hzX]⟩
      rw [heq]
      exact hcard

private lemma forest_sdr_contract
    {V I X I₁ : Finset ℕ} {A : ℕ → Finset ℕ}
    (hXV : X ⊆ V)
    (hAV : ∀ i ∈ I, A i ⊆ V)
    (hT₁ : HasForestSDR X I₁ A)
    {xstar : ℕ} (hxstar : xstar ∉ V)
    (hT₂ : HasForestSDR ((V \ X) ∪ {xstar}) (I \ I₁)
      (fun i => (A i).image (fun v => if v ∈ X then xstar else v))) :
    HasForestSDR V I A := by
  classical
  rcases hT₁ with ⟨T₁, e₁, hT₁_acyc, hT₁_vert, hT₁_inj, hT₁_mem⟩
  rcases hT₂ with ⟨T₂, e₂, hT₂_acyc, hT₂_vert, hT₂_inj, hT₂_mem⟩
  let I₂ : Finset ℕ := I \ I₁
  let φ : ℕ → ℕ := fun v => if v ∈ X then xstar else v
  let A' : ℕ → Finset ℕ := fun i => (A i).image φ
  let lift : ℕ → ℕ → ℕ := fun i z =>
    if h : z = xstar ∧ (A i ∩ X).Nonempty then h.2.choose else z
  have hlift_spec : ∀ i ∈ I₂, ∀ z ∈ A' i, lift i z ∈ A i ∧ φ (lift i z) = z := by
    intro i hi z hz
    have hiI : i ∈ I := (Finset.mem_sdiff.mp hi).1
    rw [Finset.mem_image] at hz
    rcases hz with ⟨w, hwA, rfl⟩
    by_cases hwX : w ∈ X
    · have hne : (A i ∩ X).Nonempty := ⟨w, Finset.mem_inter.mpr ⟨hwA, hwX⟩⟩
      have hcond : φ w = xstar ∧ (A i ∩ X).Nonempty := ⟨by simp [φ, hwX], hne⟩
      have hch : hne.choose ∈ A i ∩ X := hne.choose_spec
      rw [Finset.mem_inter] at hch
      simp only [lift, hcond]
      exact ⟨hch.1, by simp [φ, hch.2]⟩
    · have hne_x : w ≠ xstar := fun h => hxstar (h ▸ hAV i hiI hwA)
      have hcond : ¬ (w = xstar ∧ (A i ∩ X).Nonempty) := fun h => hne_x h.1
      simp only [lift, φ, hwX, ↓reduceIte, hcond, ↓reduceDIte]
      exact ⟨hwA, trivial⟩
  let e_lifted : ℕ → Sym2 ℕ := fun i => (e₂ i).map (lift i)
  have h_map_phi : ∀ i ∈ I₂, (e_lifted i).map φ = e₂ i := by
    intro i hi
    have hsub : ∀ z ∈ e₂ i, z ∈ A' i := (hT₂_mem i hi).2
    induction h : e₂ i using Sym2.ind with
    | _ a b =>
      have ha : a ∈ A' i := hsub a (by rw [h]; simp)
      have hb : b ∈ A' i := hsub b (by rw [h]; simp)
      have hpa := (hlift_spec i hi a ha).2
      have hpb := (hlift_spec i hi b hb).2
      simp [e_lifted, h, hpa, hpb]
  have h_lifted_mem_A : ∀ i ∈ I₂, ∀ u ∈ e_lifted i, u ∈ A i := by
    intro i hi u hu
    rw [Sym2.mem_map] at hu
    rcases hu with ⟨z, hz, rfl⟩
    exact (hlift_spec i hi z ((hT₂_mem i hi).2 z hz)).1
  have h_lifted_not_diag : ∀ i ∈ I₂, ¬ (e_lifted i).IsDiag := by
    intro i hi hdiag
    have h2diag : (e₂ i).IsDiag := by
      rw [← h_map_phi i hi]
      exact hdiag.map
    exact SimpleGraph.not_isDiag_of_mem_edgeSet T₂ (hT₂_mem i hi).1 h2diag
  have h_lifted_not_T₁ : ∀ i ∈ I₂, e_lifted i ∉ T₁.edgeSet := by
    intro i hi hmem
    induction h : e_lifted i using Sym2.ind with
    | _ a b =>
      rw [h, SimpleGraph.mem_edgeSet] at hmem
      have habX := hT₁_vert a b hmem
      have h2eq : e₂ i = s(xstar, xstar) := by
        rw [← h_map_phi i hi, h]
        simp [φ, habX.1, habX.2]
      have h2diag : (e₂ i).IsDiag := by rw [h2eq]; simp
      exact SimpleGraph.not_isDiag_of_mem_edgeSet T₂ (hT₂_mem i hi).1 h2diag
  have h_lifted_inj : Set.InjOn e_lifted I₂ := by
    intro i hi j hj hij
    apply hT₂_inj hi hj
    rw [← h_map_phi i hi, ← h_map_phi j hj, hij]
  let T : SimpleGraph ℕ := T₁ ⊔ SimpleGraph.fromEdgeSet (e_lifted '' (I₂ : Set ℕ))
  let e : ℕ → Sym2 ℕ := fun i => if i ∈ I₁ then e₁ i else e_lifted i
  have hT_adj_iff : ∀ a b, T.Adj a b ↔ T₁.Adj a b ∨ ∃ i ∈ I₂, e_lifted i = s(a, b) := by
    intro a b
    simp only [T, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_image, Finset.mem_coe]
    constructor
    · rintro (h | ⟨⟨i, hi, heq⟩, _⟩)
      · exact Or.inl h
      · exact Or.inr ⟨i, hi, heq⟩
    · rintro (h | ⟨i, hi, heq⟩)
      · exact Or.inl h
      · refine Or.inr ⟨⟨i, hi, heq⟩, ?_⟩
        intro hab
        subst hab
        exact h_lifted_not_diag i hi (by rw [heq]; simp)
  have map_walk_phi : ∀ {i₀ : ℕ}, i₀ ∈ I₂ → ∀ {a b : ℕ} (w : T.Walk a b),
      e_lifted i₀ ∉ w.edges → (T₂.deleteEdges {e₂ i₀}).Reachable (φ a) (φ b) := by
    intro i₀ hi₀ a b w
    induction w with
    | nil =>
      intro _
      exact SimpleGraph.Reachable.refl _
    | @cons a c b hadj w' ih =>
      intro hnotmem
      rw [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at hnotmem
      refine SimpleGraph.Reachable.trans ?_ (ih hnotmem.2)
      rcases (hT_adj_iff a c).mp hadj with h1 | ⟨j, hj, heq⟩
      · have hacX := hT₁_vert a c h1
        have hphi : φ a = φ c := by simp [φ, hacX.1, hacX.2]
        rw [hphi]
      · have hsym : s(φ a, φ c) = e₂ j := by
          rw [← h_map_phi j hj, heq]
          rfl
        have hadj2 : T₂.Adj (φ a) (φ c) := by
          rw [← SimpleGraph.mem_edgeSet, hsym]
          exact (hT₂_mem j hj).1
        have hne2 : s(φ a, φ c) ≠ e₂ i₀ := by
          rw [hsym]
          intro h2eq
          have hji : j = i₀ := hT₂_inj hj hi₀ h2eq
          exact hnotmem.1 (by rw [← heq, hji])
        exact (SimpleGraph.deleteEdges_adj.mpr ⟨hadj2, hne2⟩).reachable
  have walk_between_X_all_T1 : ∀ {a b : ℕ} (w : T.Walk a b),
      w.edges.Nodup → a ∈ X → b ∈ X → ∀ ed ∈ w.edges, ed ∈ T₁.edgeSet := by
    intro a b w
    induction w with
    | nil =>
      intro _ _ _ ed hed
      simp at hed
    | @cons a c b hadj w' ih =>
      intro hnodup ha hb ed hed
      rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnodup
      rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hed
      rcases (hT_adj_iff a c).mp hadj with h1 | ⟨i₀, hi₀, heq⟩
      · have hcX : c ∈ X := (hT₁_vert a c h1).2
        rcases hed with rfl | hed'
        · exact h1
        · exact ih hnodup.2 hcX hb ed hed'
      · exfalso
        have hnotmem : e_lifted i₀ ∉ w'.edges := by
          rw [heq]
          exact hnodup.1
        have hreach : (T₂.deleteEdges {e₂ i₀}).Reachable (φ c) (φ b) :=
          map_walk_phi hi₀ w' hnotmem
        have hphib : φ b = φ a := by simp [φ, ha, hb]
        rw [hphib] at hreach
        have hsym : s(φ a, φ c) = e₂ i₀ := by
          rw [← h_map_phi i₀ hi₀, heq]
          rfl
        have hadj2 : T₂.Adj (φ a) (φ c) := by
          rw [← SimpleGraph.mem_edgeSet, hsym]
          exact (hT₂_mem i₀ hi₀).1
        have hbr : T₂.IsBridge s(φ a, φ c) :=
          SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT₂_acyc hadj2
        rw [SimpleGraph.isBridge_iff, hsym] at hbr
        exact hbr hreach.symm
  have walk_T1_delete : ∀ {e₀ : Sym2 ℕ} {a b : ℕ} (w : T.Walk a b),
      (∀ ed ∈ w.edges, ed ∈ T₁.edgeSet ∧ ed ≠ e₀) → (T₁.deleteEdges {e₀}).Reachable a b := by
    intro e₀ a b w
    induction w with
    | nil =>
      intro _
      exact SimpleGraph.Reachable.refl _
    | @cons a c b _ w' ih =>
      intro hall
      have hhead := hall s(a, c) (by simp)
      refine SimpleGraph.Reachable.trans ?_ (ih fun ed hed => hall ed (by simp [hed]))
      exact (SimpleGraph.deleteEdges_adj.mpr ⟨hhead.1, hhead.2⟩).reachable
  refine ⟨T, e, ?_, ?_, ?_, ?_⟩
  · rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
    intro u v huv
    rw [SimpleGraph.isBridge_iff]
    rintro ⟨p⟩
    let p' := p.toPath
    let q : T.Walk u v := p'.1.mapLe (T.deleteEdges_le {s(u, v)})
    have hq_edges : q.edges = p'.1.edges := by simp [q]
    have hq_nodup : q.edges.Nodup := by
      rw [hq_edges]
      exact p'.2.edges_nodup
    have hq_notmem : s(u, v) ∉ q.edges := by
      rw [hq_edges]
      intro hmem
      have hed := p'.1.edges_subset_edgeSet hmem
      rw [SimpleGraph.edgeSet_deleteEdges] at hed
      exact hed.2 rfl
    rcases (hT_adj_iff u v).mp huv with h1 | ⟨i₀, hi₀, heq⟩
    · have huvX := hT₁_vert u v h1
      have hall : ∀ ed ∈ q.edges, ed ∈ T₁.edgeSet ∧ ed ≠ s(u, v) := by
        intro ed hed
        exact ⟨walk_between_X_all_T1 q hq_nodup huvX.1 huvX.2 ed hed, fun he => hq_notmem (he ▸ hed)⟩
      have hreach1 : (T₁.deleteEdges {s(u, v)}).Reachable u v := walk_T1_delete q hall
      have hbr1 : T₁.IsBridge s(u, v) :=
        SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT₁_acyc h1
      exact SimpleGraph.isBridge_iff.mp hbr1 hreach1
    · have hnotmem : e_lifted i₀ ∉ q.edges := by rw [heq]; exact hq_notmem
      have hreach2 : (T₂.deleteEdges {e₂ i₀}).Reachable (φ u) (φ v) := map_walk_phi hi₀ q hnotmem
      have hsym : s(φ u, φ v) = e₂ i₀ := by
        rw [← h_map_phi i₀ hi₀, heq]
        rfl
      have hadj2 : T₂.Adj (φ u) (φ v) := by
        rw [← SimpleGraph.mem_edgeSet, hsym]
        exact (hT₂_mem i₀ hi₀).1
      have hbr2 : T₂.IsBridge s(φ u, φ v) :=
        SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT₂_acyc hadj2
      rw [SimpleGraph.isBridge_iff, hsym] at hbr2
      exact hbr2 hreach2
  · intro u v huv
    rcases (hT_adj_iff u v).mp huv with h1 | ⟨i, hi, heq⟩
    · have huvX := hT₁_vert u v h1
      exact ⟨hXV huvX.1, hXV huvX.2⟩
    · have hiI : i ∈ I := (Finset.mem_sdiff.mp hi).1
      have huA : u ∈ A i := h_lifted_mem_A i hi u (by rw [heq]; simp)
      have hvA : v ∈ A i := h_lifted_mem_A i hi v (by rw [heq]; simp)
      exact ⟨hAV i hiI huA, hAV i hiI hvA⟩
  · intro i hi j hj hij
    have hi' : i ∈ I := hi
    have hj' : j ∈ I := hj
    by_cases hi1 : i ∈ I₁ <;> by_cases hj1 : j ∈ I₁
    · simp only [e, hi1, hj1, ↓reduceIte] at hij
      exact hT₁_inj hi1 hj1 hij
    · simp only [e, hi1, hj1, ↓reduceIte] at hij
      have hj2 : j ∈ I₂ := Finset.mem_sdiff.mpr ⟨hj', hj1⟩
      exact (h_lifted_not_T₁ j hj2 (hij ▸ (hT₁_mem i hi1).1)).elim
    · simp only [e, hi1, hj1, ↓reduceIte] at hij
      have hi2 : i ∈ I₂ := Finset.mem_sdiff.mpr ⟨hi', hi1⟩
      exact (h_lifted_not_T₁ i hi2 (hij.symm ▸ (hT₁_mem j hj1).1)).elim
    · simp only [e, hi1, hj1, ↓reduceIte] at hij
      have hi2 : i ∈ I₂ := Finset.mem_sdiff.mpr ⟨hi', hi1⟩
      have hj2 : j ∈ I₂ := Finset.mem_sdiff.mpr ⟨hj', hj1⟩
      exact h_lifted_inj hi2 hj2 hij
  · intro i hi
    by_cases hi1 : i ∈ I₁
    · simp only [e, hi1, ↓reduceIte]
      have h1 := hT₁_mem i hi1
      exact ⟨SimpleGraph.edgeSet_mono le_sup_left h1.1, h1.2⟩
    · simp only [e, hi1, ↓reduceIte]
      have hi2 : i ∈ I₂ := Finset.mem_sdiff.mpr ⟨hi, hi1⟩
      refine ⟨?_, h_lifted_mem_A i hi2⟩
      induction h : e_lifted i using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeSet]
        exact (hT_adj_iff a b).mpr (Or.inr ⟨i, hi2, h⟩)

private lemma exists_forest_sdr (n : ℕ) :
    ∀ (V I : Finset ℕ) (A : ℕ → Finset ℕ),
      V.card = n →
      (∀ i ∈ I, A i ⊆ V ∧ 2 ≤ (A i).card) →
      (∀ X : Finset ℕ, X.Nonempty → (I.filter (fun i => A i ⊆ X)).card < X.card) →
      HasForestSDR V I A := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V I A hVn hA hsparse
    by_cases hI : I = ∅
    · subst hI
      exact ⟨⊥, fun _ => s(0, 0), SimpleGraph.isAcyclic_bot, fun _ _ h => h.elim,
        by simp, fun _ h => (Finset.notMem_empty _ h).elim⟩
    · have hIne : I.Nonempty := Finset.nonempty_iff_ne_empty.mpr hI
      let xstar : ℕ := V.sup id + 1
      have hxstar : xstar ∉ V := by
        intro hmem
        have hle : xstar ≤ V.sup id := Finset.le_sup (f := id) hmem
        omega
      by_cases htight : ∃ X : Finset ℕ, X ⊂ V ∧ 2 ≤ X.card ∧
          (I.filter (fun i => A i ⊆ X)).card = X.card - 1
      · rcases htight with ⟨X, hXss, hX2, hXeq⟩
        have hXV : X ⊆ V := hXss.subset
        have hXlt : X.card < n := hVn ▸ Finset.card_lt_card hXss
        let I₁ : Finset ℕ := I.filter (fun i => A i ⊆ X)
        let I₂ : Finset ℕ := I \ I₁
        have hI₁card : I₁.card = X.card - 1 := hXeq
        have hT₁ : HasForestSDR X I₁ A := by
          refine ih X.card hXlt X I₁ A rfl ?_ ?_
          · intro i hi
            rw [Finset.mem_filter] at hi
            exact ⟨hi.2, (hA i hi.1).2⟩
          · intro Y hY
            calc
              (I₁.filter (fun i => A i ⊆ Y)).card ≤ (I.filter (fun i => A i ⊆ Y)).card :=
                Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
              _ < Y.card := hsparse Y hY
        let V' : Finset ℕ := (V \ X) ∪ {xstar}
        let φ : ℕ → ℕ := fun v => if v ∈ X then xstar else v
        let A' : ℕ → Finset ℕ := fun i => (A i).image φ
        have hV'card : V'.card = V.card - X.card + 1 := by
          have hdisj : Disjoint (V \ X) {xstar} := by
            rw [Finset.disjoint_singleton_right]
            intro hmem
            exact hxstar (Finset.mem_sdiff.mp hmem).1
          rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton, Finset.card_sdiff_of_subset hXV]
        have hV'lt : V'.card < n := by
          have hle : X.card ≤ V.card := Finset.card_le_card hXV
          omega
        have hA' : ∀ i ∈ I₂, A' i ⊆ V' ∧ 2 ≤ (A' i).card := by
          intro i hi
          rw [Finset.mem_sdiff, Finset.mem_filter] at hi
          have hnot : ¬ A i ⊆ X := fun hsub => hi.2 ⟨hi.1, hsub⟩
          exact contract_edge_cond hxstar (hA i hi.1).1 (hA i hi.1).2 hnot
        have hT₂ : HasForestSDR V' I₂ A' := by
          refine ih V'.card hV'lt V' I₂ A' rfl hA' ?_
          intro Y hY
          by_cases hxY : xstar ∈ Y
          · let Y₁ : Finset ℕ := Y ∩ V'
            have hxY₁ : xstar ∈ Y₁ := Finset.mem_inter.mpr ⟨hxY, Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩
            have hY₁le : Y₁.card ≤ Y.card := Finset.card_le_card Finset.inter_subset_left
            have hY₁pos : 1 ≤ Y₁.card := Finset.one_le_card.mpr ⟨xstar, hxY₁⟩
            let Y₀ : Finset ℕ := Y₁.erase xstar ∪ X
            have hdisj : Disjoint (Y₁.erase xstar) X := by
              rw [Finset.disjoint_left]
              intro w hw1 hwX
              rw [Finset.mem_erase, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff,
                Finset.mem_singleton] at hw1
              rcases hw1.2.2 with ⟨_, hnotX⟩ | hxeq
              · exact hnotX hwX
              · exact hw1.1 hxeq
            have hY₀card : Y₀.card = Y₁.card - 1 + X.card := by
              rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hxY₁]
            have hY₀ne : Y₀.Nonempty := by
              obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
              exact ⟨x, Finset.mem_union_right _ hx⟩
            have hdisjI : Disjoint (I₂.filter (fun i => A' i ⊆ Y)) I₁ := by
              rw [Finset.disjoint_left]
              intro i hi2 hi1
              exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi2).1).2 hi1
            have hsubI : I₂.filter (fun i => A' i ⊆ Y) ∪ I₁ ⊆ I.filter (fun i => A i ⊆ Y₀) := by
              intro i hi
              rw [Finset.mem_union] at hi
              rcases hi with hi2 | hi1
              · rw [Finset.mem_filter] at hi2
                have hiI : i ∈ I := (Finset.mem_sdiff.mp hi2.1).1
                rw [Finset.mem_filter]
                refine ⟨hiI, fun w hwA => ?_⟩
                by_cases hwX : w ∈ X
                · exact Finset.mem_union_right _ hwX
                · apply Finset.mem_union_left
                  rw [Finset.mem_erase]
                  refine ⟨fun h => hxstar (h ▸ (hA i hiI).1 hwA), Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
                  · exact hi2.2 (Finset.mem_image.mpr ⟨w, hwA, by simp [φ, hwX]⟩)
                  · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨(hA i hiI).1 hwA, hwX⟩)
              · rw [Finset.mem_filter] at hi1 ⊢
                exact ⟨hi1.1, hi1.2.trans Finset.subset_union_right⟩
            have hlt0 := hsparse Y₀ hY₀ne
            have hcle := Finset.card_le_card hsubI
            rw [Finset.card_union_of_disjoint hdisjI] at hcle
            omega
          · have hsubI : I₂.filter (fun i => A' i ⊆ Y) ⊆ I.filter (fun i => A i ⊆ Y) := by
              intro i hi
              rw [Finset.mem_filter] at hi ⊢
              refine ⟨(Finset.mem_sdiff.mp hi.1).1, fun w hwA => ?_⟩
              by_cases hwX : w ∈ X
              · exfalso
                exact hxY (hi.2 (Finset.mem_image.mpr ⟨w, hwA, by simp [φ, hwX]⟩))
              · exact hi.2 (Finset.mem_image.mpr ⟨w, hwA, by simp [φ, hwX]⟩)
            calc
              (I₂.filter (fun i => A' i ⊆ Y)).card ≤ (I.filter (fun i => A i ⊆ Y)).card :=
                Finset.card_le_card hsubI
              _ < Y.card := hsparse Y hY
        exact forest_sdr_contract hXV (fun i hi => (hA i hi).1) hT₁ hxstar hT₂
      · push Not at htight
        obtain ⟨i₀, hi₀⟩ := hIne
        have h2i₀ : 1 < (A i₀).card := by have := (hA i₀ hi₀).2; omega
        obtain ⟨u, huA, v, hvA, huv⟩ := Finset.one_lt_card.mp h2i₀
        let X : Finset ℕ := {u, v}
        have hXV : X ⊆ V := by
          intro w hw
          simp only [X, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact (hA i₀ hi₀).1 huA
          · exact (hA i₀ hi₀).1 hvA
        have hXcard : X.card = 2 := Finset.card_pair huv
        have hT₁ : HasForestSDR X {i₀} A := by
          refine ⟨SimpleGraph.fromEdgeSet ({s(u, v)} : Set (Sym2 ℕ)), fun _ => s(u, v),
            isAcyclic_single_edge u v, ?_, ?_, ?_⟩
          · intro a b hab
            rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hab
            rcases hab.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [X]
          · intro a ha b hb _
            simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
            rw [ha, hb]
          · intro i hi
            rw [Finset.mem_singleton] at hi
            subst hi
            refine ⟨?_, ?_⟩
            · rw [SimpleGraph.mem_edgeSet, SimpleGraph.fromEdgeSet_adj]
              exact ⟨rfl, huv⟩
            · intro w hw
              rw [Sym2.mem_iff] at hw
              rcases hw with rfl | rfl <;> assumption
        by_cases hXeqV : X = V
        · have hIcard : I.card < 2 := by
            have hlt := hsparse V ⟨u, hXV (by simp [X])⟩
            have hfilt : I.filter (fun i => A i ⊆ V) = I :=
              Finset.filter_true_of_mem (fun i hi => (hA i hi).1)
            rw [hfilt, ← hXeqV, hXcard] at hlt
            exact hlt
          have hIeq : I = {i₀} := by
            apply Finset.eq_of_subset_of_card_le
            · intro i hi
              rw [Finset.mem_singleton]
              by_contra hne
              have hpair : ({i₀, i} : Finset ℕ) ⊆ I := by
                intro j hj
                simp only [Finset.mem_insert, Finset.mem_singleton] at hj
                rcases hj with rfl | rfl <;> assumption
              have h2le : 2 ≤ I.card := by
                calc
                  2 = ({i₀, i} : Finset ℕ).card := (Finset.card_pair (Ne.symm hne)).symm
                  _ ≤ I.card := Finset.card_le_card hpair
              omega
            · rw [Finset.card_singleton]
              exact Finset.one_le_card.mpr ⟨i₀, hi₀⟩
          rw [← hXeqV, hIeq]
          exact hT₁
        · have hXss : X ⊂ V := Finset.ssubset_iff_subset_ne.mpr ⟨hXV, hXeqV⟩
          let I₁ : Finset ℕ := {i₀}
          let I₂ : Finset ℕ := I \ I₁
          let V' : Finset ℕ := (V \ X) ∪ {xstar}
          let φ : ℕ → ℕ := fun w => if w ∈ X then xstar else w
          let A' : ℕ → Finset ℕ := fun i => (A i).image φ
          have hV'card : V'.card = V.card - X.card + 1 := by
            have hdisj : Disjoint (V \ X) {xstar} := by
              rw [Finset.disjoint_singleton_right]
              intro hmem
              exact hxstar (Finset.mem_sdiff.mp hmem).1
            rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton, Finset.card_sdiff_of_subset hXV]
          have hV'lt : V'.card < n := by
            have hle : X.card ≤ V.card := Finset.card_le_card hXV
            omega
          have hnoX : ∀ i ∈ I, ¬ A i ⊆ X := by
            have hne1 := htight X hXss (by omega)
            have hlt2 := hsparse X ⟨u, by simp [X]⟩
            have hzero : (I.filter (fun i => A i ⊆ X)).card = 0 := by omega
            intro i hi hsub
            have hmem : i ∈ I.filter (fun i => A i ⊆ X) := Finset.mem_filter.mpr ⟨hi, hsub⟩
            have hpos := Finset.card_pos.mpr ⟨i, hmem⟩
            omega
          have hA' : ∀ i ∈ I₂, A' i ⊆ V' ∧ 2 ≤ (A' i).card := by
            intro i hi
            have hiI : i ∈ I := (Finset.mem_sdiff.mp hi).1
            exact contract_edge_cond hxstar (hA i hiI).1 (hA i hiI).2 (hnoX i hiI)
          have hT₂ : HasForestSDR V' I₂ A' := by
            refine ih V'.card hV'lt V' I₂ A' rfl hA' ?_
            intro Y hY
            by_cases hxY : xstar ∈ Y
            · let Y₁ : Finset ℕ := Y ∩ V'
              have hxY₁ : xstar ∈ Y₁ :=
                Finset.mem_inter.mpr ⟨hxY, Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩
              have hY₁le : Y₁.card ≤ Y.card := Finset.card_le_card Finset.inter_subset_left
              have hY₁pos : 1 ≤ Y₁.card := Finset.one_le_card.mpr ⟨xstar, hxY₁⟩
              let Y₀ : Finset ℕ := Y₁.erase xstar ∪ X
              have hY₀V : Y₀ ⊆ V := by
                intro w hw
                rw [Finset.mem_union] at hw
                rcases hw with hw1 | hwX
                · rw [Finset.mem_erase, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff,
                    Finset.mem_singleton] at hw1
                  rcases hw1.2.2 with ⟨hwV, _⟩ | hxeq
                  · exact hwV
                  · exact (hw1.1 hxeq).elim
                · exact hXV hwX
              have hdisj : Disjoint (Y₁.erase xstar) X := by
                rw [Finset.disjoint_left]
                intro w hw1 hwX
                rw [Finset.mem_erase, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff,
                  Finset.mem_singleton] at hw1
                rcases hw1.2.2 with ⟨_, hnotX⟩ | hxeq
                · exact hnotX hwX
                · exact hw1.1 hxeq
              have hY₀card : Y₀.card = Y₁.card + 1 := by
                rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hxY₁, hXcard]
                omega
              by_cases hY₀eqV : Y₀ = V
              · have hIltV : I.card < V.card := by
                  have hlt := hsparse V ⟨u, hXV (by simp [X])⟩
                  have hfilt : I.filter (fun i => A i ⊆ V) = I :=
                    Finset.filter_true_of_mem (fun i hi => (hA i hi).1)
                  rwa [hfilt] at hlt
                have hI₂card : I₂.card = I.card - 1 := by
                  have hsub1 : I₁ ⊆ I := Finset.singleton_subset_iff.mpr hi₀
                  rw [Finset.card_sdiff_of_subset hsub1, Finset.card_singleton]
                have hIpos : 1 ≤ I.card := Finset.one_le_card.mpr ⟨i₀, hi₀⟩
                have hcle : (I₂.filter (fun i => A' i ⊆ Y)).card ≤ I₂.card :=
                  Finset.card_filter_le _ _
                have hVeq : V.card = Y₁.card + 1 := by rw [← hY₀eqV, hY₀card]
                omega
              · have hY₀ss : Y₀ ⊂ V := Finset.ssubset_iff_subset_ne.mpr ⟨hY₀V, hY₀eqV⟩
                have hne := htight Y₀ hY₀ss (by omega)
                have hlt := hsparse Y₀ ⟨u, Finset.mem_union_right _ (by simp [X])⟩
                have hsubI : I₂.filter (fun i => A' i ⊆ Y) ⊆ I.filter (fun i => A i ⊆ Y₀) := by
                  intro i hi
                  rw [Finset.mem_filter] at hi ⊢
                  have hiI : i ∈ I := (Finset.mem_sdiff.mp hi.1).1
                  refine ⟨hiI, fun w hwA => ?_⟩
                  by_cases hwX : w ∈ X
                  · exact Finset.mem_union_right _ hwX
                  · apply Finset.mem_union_left
                    rw [Finset.mem_erase]
                    refine ⟨fun h => hxstar (h ▸ (hA i hiI).1 hwA), Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
                    · exact hi.2 (Finset.mem_image.mpr ⟨w, hwA, by simp [φ, hwX]⟩)
                    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨(hA i hiI).1 hwA, hwX⟩)
                have hcle := Finset.card_le_card hsubI
                omega
            · have hsubI : I₂.filter (fun i => A' i ⊆ Y) ⊆ I.filter (fun i => A i ⊆ Y) := by
                intro i hi
                rw [Finset.mem_filter] at hi ⊢
                refine ⟨(Finset.mem_sdiff.mp hi.1).1, fun w hwA => ?_⟩
                by_cases hwX : w ∈ X
                · exfalso
                  exact hxY (hi.2 (Finset.mem_image.mpr ⟨w, hwA, by simp [φ, hwX]⟩))
                · exact hi.2 (Finset.mem_image.mpr ⟨w, hwA, by simp [φ, hwX]⟩)
              calc
                (I₂.filter (fun i => A' i ⊆ Y)).card ≤ (I.filter (fun i => A i ⊆ Y)).card :=
                  Finset.card_le_card hsubI
                _ < Y.card := hsparse Y hY
          exact forest_sdr_contract hXV (fun i hi => (hA i hi).1) hT₁ hxstar hT₂

private lemma sparseImpliesPropertyB_two_one : SparseImpliesPropertyB 2 1 := by
  intro F hcard hsparse
  classical
  let eF : Fin F.card ≃ F := F.equivFin.symm
  let I : Finset ℕ := Finset.range F.card
  let A : ℕ → Finset ℕ := fun i => if h : i < F.card then (eF ⟨i, h⟩ : Finset ℕ) else ∅
  let V : Finset ℕ := F.biUnion id
  have hA : ∀ i ∈ I, A i ⊆ V ∧ 2 ≤ (A i).card := by
    intro i hi
    have hlt : i < F.card := Finset.mem_range.mp hi
    have hmem : A i ∈ F := by
      simp only [A, hlt, ↓reduceDIte]
      exact (eF ⟨i, hlt⟩).2
    exact ⟨Finset.subset_biUnion_of_mem id hmem, hcard (A i) hmem⟩
  have hsp : ∀ X : Finset ℕ, X.Nonempty → (I.filter (fun i => A i ⊆ X)).card < X.card := by
    intro X hX
    have hltR := hsparse X hX
    rw [one_mul] at hltR
    have hltN : (F.hypergraphInduce X).card < X.card := by exact_mod_cast hltR
    have hle : (I.filter (fun i => A i ⊆ X)).card ≤ (F.hypergraphInduce X).card := by
      refine Finset.card_le_card_of_injOn A ?_ ?_
      · intro i hi
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.hypergraphInduce] at hi ⊢
        have hlt : i < F.card := Finset.mem_range.mp hi.1
        have hmem : A i ∈ F := by
          simp only [A, hlt, ↓reduceDIte]
          exact (eF ⟨i, hlt⟩).2
        exact ⟨hmem, hi.2⟩
      · intro i hi j hj hij
        simp only [Finset.mem_coe, Finset.mem_filter] at hi hj
        have hilt : i < F.card := Finset.mem_range.mp hi.1
        have hjlt : j < F.card := Finset.mem_range.mp hj.1
        simp only [A, hilt, hjlt, ↓reduceDIte] at hij
        have heq : eF ⟨i, hilt⟩ = eF ⟨j, hjlt⟩ := Subtype.ext hij
        have hfin := eF.injective heq
        exact congrArg Fin.val hfin
    omega
  obtain ⟨T, e, hT_acyc, _, _, he_mem⟩ := exists_forest_sdr V.card V I A rfl hA hsp
  let col : T.Coloring (Fin 2) := hT_acyc.coloringTwo
  refine ⟨col, fun B hB => ?_⟩
  let k : Fin F.card := F.equivFin ⟨B, hB⟩
  have hkI : k.val ∈ I := Finset.mem_range.mpr k.isLt
  have hAk : A k.val = B := by
    simp only [A, k.isLt, ↓reduceDIte, eF, k, Fin.eta, Equiv.symm_apply_apply]
  obtain ⟨hedge, hsub⟩ := he_mem k.val hkI
  rw [hAk] at hsub
  induction h : e k.val using Sym2.ind with
  | _ x y =>
    rw [h, SimpleGraph.mem_edgeSet] at hedge
    exact ⟨x, hsub x (by rw [h]; simp), y, hsub y (by rw [h]; simp), col.valid hedge⟩

theorem erdos_1022.variants.lovasz :
    IsGreatest {c : ℝ | SparseImpliesPropertyB 2 c} 1 :=
  ⟨sparseImpliesPropertyB_two_one, fun _ hc => sparseImpliesPropertyB_le_one hc⟩

end Erdos1022
