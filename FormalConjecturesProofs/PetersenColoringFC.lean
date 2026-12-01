module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

namespace SimpleGraph

abbrev PetersenVertex : Type := {s : Finset (Fin 5) // s.card = 2}

def petersenGraph : SimpleGraph PetersenVertex where
  Adj s t := Disjoint s.1 t.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun s h => by
    have hc := s.2
    rw [disjoint_self.mp h] at hc
    simp at hc⟩

instance : DecidableRel petersenGraph.Adj := fun s t =>
  inferInstanceAs (Decidable (Disjoint s.1 t.1))

end SimpleGraph

open SimpleGraph Finset

namespace PetersenColoringConjecture

variable {V : Type*} [Fintype V] [DecidableEq V]

def IsPetersenColoring (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : Sym2 V → Sym2 PetersenVertex) : Prop :=
  ∀ v : V, ∃ w : PetersenVertex,
    (G.incidenceFinset v).image φ = petersenGraph.incidenceFinset w ∧
      Set.InjOn φ (G.incidenceFinset v : Set (Sym2 V))

private def missingColor (s : Finset (Fin 5)) : Fin 5 :=
  if h : (Finset.univ \ s).Nonempty then (Finset.univ \ s).min' h else 0

private lemma missingColor_eq_of_sdiff_eq_singleton {s : Finset (Fin 5)} {x : Fin 5}
    (h : Finset.univ \ s = {x}) : missingColor s = x := by
  unfold missingColor
  split_ifs with hne
  · exact Finset.mem_singleton.mp (h ▸ Finset.min'_mem _ hne)
  · exact (hne ⟨x, by rw [h]; simp⟩).elim

private def petersenColor : Sym2 PetersenVertex → Fin 5 :=
  Sym2.lift ⟨fun A B => missingColor (A.1 ∪ B.1), fun A B => by dsimp only; rw [Finset.union_comm]⟩

private lemma card_univ_sdiff_fin5 (s : Finset (Fin 5)) :
    (Finset.univ \ s).card = 5 - s.card := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ, Fintype.card_fin]

private lemma sdiff_union_eq_singleton {A B : PetersenVertex} (h : Disjoint A.1 B.1) :
    Finset.univ \ (A.1 ∪ B.1) = {petersenColor s(A, B)} := by
  have hcard_union : (A.1 ∪ B.1).card = 4 := by
    rw [Finset.card_union_of_disjoint h, A.2, B.2]
  have hcard_sdiff : (Finset.univ \ (A.1 ∪ B.1)).card = 1 := by
    rw [card_univ_sdiff_fin5, hcard_union]
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard_sdiff
  have hcol : petersenColor s(A, B) = x := missingColor_eq_of_sdiff_eq_singleton hx
  rw [hcol, hx]

private lemma partner_eq_sdiff_erase {A B : PetersenVertex} (h : Disjoint A.1 B.1) :
    B.1 = (Finset.univ \ A.1).erase (petersenColor s(A, B)) := by
  have hs := sdiff_union_eq_singleton h
  ext y
  simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, true_and]
  constructor
  · intro hyB
    refine ⟨?_, Finset.disjoint_right.mp h hyB⟩
    intro hyeq
    have hmem : y ∈ Finset.univ \ (A.1 ∪ B.1) := by
      rw [hs, Finset.mem_singleton]
      exact hyeq
    rw [Finset.mem_sdiff] at hmem
    exact hmem.2 (Finset.mem_union_right _ hyB)
  · rintro ⟨hne, hyA⟩
    have hnotmem : y ∉ Finset.univ \ (A.1 ∪ B.1) := by
      rw [hs, Finset.mem_singleton]
      exact hne
    rw [Finset.mem_sdiff] at hnotmem
    have hyU : y ∈ A.1 ∪ B.1 := by
      by_contra hnu
      exact hnotmem ⟨Finset.mem_univ y, hnu⟩
    rcases Finset.mem_union.mp hyU with hyA' | hyB
    · exact (hyA hyA').elim
    · exact hyB

private lemma exists_adj_of_mem_incidenceFinset {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] {v : α} {e : Sym2 α}
    (he : e ∈ G.incidenceFinset v) : ∃ u, G.Adj v u ∧ e = s(v, u) := by
  revert he
  refine Sym2.ind (fun a b he => ?_) e
  rw [SimpleGraph.mem_incidenceFinset] at he
  obtain ⟨hadj, hv⟩ := he
  rw [SimpleGraph.mem_edgeSet] at hadj
  rw [Sym2.mem_iff] at hv
  rcases hv with rfl | rfl
  · exact ⟨b, hadj, rfl⟩
  · exact ⟨a, hadj.symm, Sym2.eq_swap⟩

private lemma petersenColor_injOn (w : PetersenVertex) :
    Set.InjOn petersenColor (petersenGraph.incidenceFinset w : Set (Sym2 PetersenVertex)) := by
  intro e₁ he₁ e₂ he₂ hcol
  rw [Finset.mem_coe] at he₁ he₂
  obtain ⟨B₁, h₁, rfl⟩ := exists_adj_of_mem_incidenceFinset he₁
  obtain ⟨B₂, h₂, rfl⟩ := exists_adj_of_mem_incidenceFinset he₂
  have hB : B₁ = B₂ := by
    apply Subtype.ext
    rw [partner_eq_sdiff_erase h₁, partner_eq_sdiff_erase h₂, hcol]
  rw [hB]

private lemma petersenColor_image_incidenceFinset (w : PetersenVertex) :
    (petersenGraph.incidenceFinset w).image petersenColor = Finset.univ \ w.1 := by
  ext x
  simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨e, he, rfl⟩
    obtain ⟨B, hdisj, rfl⟩ := exists_adj_of_mem_incidenceFinset he
    have hmem : petersenColor s(w, B) ∈ Finset.univ \ (w.1 ∪ B.1) := by
      rw [sdiff_union_eq_singleton hdisj, Finset.mem_singleton]
    rw [Finset.mem_sdiff] at hmem
    exact fun hxw => hmem.2 (Finset.mem_union_left _ hxw)
  · intro hxw
    have hxmem : x ∈ Finset.univ \ w.1 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxw⟩
    let B : PetersenVertex := ⟨(Finset.univ \ w.1).erase x, by
      rw [Finset.card_erase_of_mem hxmem, card_univ_sdiff_fin5, w.2]⟩
    have hdisj : Disjoint w.1 B.1 := by
      refine Finset.disjoint_left.mpr fun y hyw hyB => ?_
      have hyS : y ∈ Finset.univ \ w.1 := Finset.mem_of_mem_erase hyB
      exact (Finset.mem_sdiff.mp hyS).2 hyw
    have he : s(w, B) ∈ petersenGraph.incidenceFinset w := by
      rw [SimpleGraph.mem_incidenceFinset, SimpleGraph.mem_incidenceSet]
      exact hdisj
    have hsdiff : Finset.univ \ (w.1 ∪ B.1) = {x} := by
      ext y
      simp only [B, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_erase, Finset.mem_singleton, not_or, not_and]
      constructor
      · rintro ⟨hyw, hyB⟩
        by_contra hne
        exact hyB hne hyw
      · rintro rfl
        exact ⟨hxw, fun h _ => h rfl⟩
    exact ⟨s(w, B), he, missingColor_eq_of_sdiff_eq_singleton hsdiff⟩

private lemma card_petersenGraph_incidenceFinset (w : PetersenVertex) :
    (petersenGraph.incidenceFinset w).card = 3 := by
  rw [← Finset.card_image_of_injOn (petersenColor_injOn w),
    petersenColor_image_incidenceFinset w, card_univ_sdiff_fin5, w.2]

private lemma edgeFinset_filter_eq_union_incidenceFinset
    {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
    {u v : α} :
    G.edgeFinset.filter (fun f => ∃ x, x ∈ s(u, v) ∧ x ∈ f) =
      G.incidenceFinset u ∪ G.incidenceFinset v := by
  ext f
  simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Finset.mem_union,
    SimpleGraph.mem_incidenceFinset, Sym2.mem_iff]
  constructor
  · rintro ⟨hf, x, rfl | rfl, hxf⟩
    · exact Or.inl ⟨hf, hxf⟩
    · exact Or.inr ⟨hf, hxf⟩
  · rintro (⟨hf, huf⟩ | ⟨hf, hvf⟩)
    · exact ⟨hf, u, Or.inl rfl, huf⟩
    · exact ⟨hf, v, Or.inr rfl, hvf⟩

private lemma sym2_eq_of_mem_of_mem_of_ne {α : Type*} {e : Sym2 α} {a b : α}
    (ha : a ∈ e) (hb : b ∈ e) (hne : a ≠ b) : e = s(a, b) := by
  revert ha hb
  refine Sym2.ind (fun x y ha hb => ?_) e
  rw [Sym2.mem_iff] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact (hne rfl).elim
  · rfl
  · exact Sym2.eq_swap
  · exact (hne rfl).elim

private lemma sym2_right_eq_of_eq {α : Type*} {a b c : α} (h : s(a, b) = s(a, c)) : b = c := by
  rw [Sym2.eq_iff] at h
  rcases h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

theorem petersen_coloring_conjecture.variants.normal_five_edge_coloring
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcubic : ∀ v, G.degree v = 3) :
    (∃ φ : Sym2 V → Sym2 PetersenVertex, IsPetersenColoring G φ) ↔
    ∃ c : Sym2 V → Fin 5,
      (∀ e ∈ G.edgeFinset, ∀ f ∈ G.edgeFinset, e ≠ f → (∃ v, v ∈ e ∧ v ∈ f) → c e ≠ c f) ∧
      ∀ e ∈ G.edgeFinset,
        ((G.edgeFinset.filter fun f => ∃ v, v ∈ e ∧ v ∈ f).image c).card = 3 ∨
        ((G.edgeFinset.filter fun f => ∃ v, v ∈ e ∧ v ∈ f).image c).card = 5 := by
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨petersenColor ∘ φ, ?_, ?_⟩
    · intro e he f hf hne ⟨v, hve, hvf⟩
      rw [SimpleGraph.mem_edgeFinset] at he hf
      have hev : e ∈ G.incidenceFinset v := by
        rw [SimpleGraph.mem_incidenceFinset]
        exact ⟨he, hve⟩
      have hfv : f ∈ G.incidenceFinset v := by
        rw [SimpleGraph.mem_incidenceFinset]
        exact ⟨hf, hvf⟩
      obtain ⟨w, hw_img, hw_inj⟩ := hφ v
      have hφ_ne : φ e ≠ φ f := fun heq => hne (hw_inj hev hfv heq)
      have hφe : φ e ∈ petersenGraph.incidenceFinset w := by
        rw [← hw_img]
        exact Finset.mem_image_of_mem φ hev
      have hφf : φ f ∈ petersenGraph.incidenceFinset w := by
        rw [← hw_img]
        exact Finset.mem_image_of_mem φ hfv
      intro hceq
      exact hφ_ne (petersenColor_injOn w hφe hφf hceq)
    · intro e he
      revert he
      refine Sym2.ind (fun u v he => ?_) e
      rw [edgeFinset_filter_eq_union_incidenceFinset]
      rw [SimpleGraph.mem_edgeFinset] at he
      have heu : s(u, v) ∈ G.incidenceFinset u := by
        rw [SimpleGraph.mem_incidenceFinset]
        exact ⟨he, Sym2.mem_mk_left u v⟩
      have hev : s(u, v) ∈ G.incidenceFinset v := by
        rw [SimpleGraph.mem_incidenceFinset]
        exact ⟨he, Sym2.mem_mk_right u v⟩
      obtain ⟨wu, hwu_img, _⟩ := hφ u
      obtain ⟨wv, hwv_img, _⟩ := hφ v
      have himg : ((G.incidenceFinset u ∪ G.incidenceFinset v).image (petersenColor ∘ φ)) =
          (Finset.univ \ wu.1) ∪ (Finset.univ \ wv.1) := by
        rw [Finset.image_union, ← Finset.image_image, ← Finset.image_image,
          hwu_img, hwv_img,
          petersenColor_image_incidenceFinset wu, petersenColor_image_incidenceFinset wv]
      rw [himg]
      have hφu : φ s(u, v) ∈ petersenGraph.incidenceFinset wu := by
        rw [← hwu_img]
        exact Finset.mem_image_of_mem φ heu
      have hφv : φ s(u, v) ∈ petersenGraph.incidenceFinset wv := by
        rw [← hwv_img]
        exact Finset.mem_image_of_mem φ hev
      rw [SimpleGraph.mem_incidenceFinset] at hφu hφv
      by_cases hweq : wu = wv
      · left
        rw [hweq, Finset.union_idempotent, card_univ_sdiff_fin5, wv.2]
      · right
        have hφ_eq : φ s(u, v) = s(wu, wv) := sym2_eq_of_mem_of_mem_of_ne hφu.2 hφv.2 hweq
        have hdisj : Disjoint wu.1 wv.1 := by
          have hadj : s(wu, wv) ∈ petersenGraph.edgeSet := hφ_eq ▸ hφu.1
          exact hadj
        have hunion : (Finset.univ \ wu.1) ∪ (Finset.univ \ wv.1) = Finset.univ := by
          ext x
          simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]
          by_cases hxu : x ∈ wu.1
          · exact Or.inr (Finset.disjoint_left.mp hdisj hxu)
          · exact Or.inl hxu
        rw [hunion, Finset.card_univ, Fintype.card_fin]
  · rintro ⟨c, hproper, hnormal⟩
    have hc_inj : ∀ v : V, Set.InjOn c (G.incidenceFinset v : Set (Sym2 V)) := by
      intro v e he f hf hceq
      rw [Finset.mem_coe, SimpleGraph.mem_incidenceFinset] at he hf
      by_contra hne
      exact hproper e (SimpleGraph.mem_edgeFinset.mpr he.1)
        f (SimpleGraph.mem_edgeFinset.mpr hf.1) hne ⟨v, he.2, hf.2⟩ hceq
    let C : V → Finset (Fin 5) := fun v => (G.incidenceFinset v).image c
    have hC_card : ∀ v : V, (C v).card = 3 := by
      intro v
      dsimp only [C]
      rw [Finset.card_image_of_injOn (hc_inj v), SimpleGraph.card_incidenceFinset_eq_degree,
        hcubic v]
    let A : V → PetersenVertex := fun v => ⟨Finset.univ \ C v, by
      rw [card_univ_sdiff_fin5, hC_card v]⟩
    let partner : ∀ (v : V) (e : Sym2 V), e ∈ G.incidenceFinset v → PetersenVertex :=
      fun v e he => ⟨(C v).erase (c e), by
        rw [Finset.card_erase_of_mem (Finset.mem_image_of_mem c he), hC_card v]⟩
    have hsymm : ∀ (u v : V) (h : G.Adj u v),
        s(A u, partner u s(u, v) (by
          rw [SimpleGraph.mem_incidenceFinset, SimpleGraph.mem_incidenceSet]
          exact h)) =
        s(A v, partner v s(v, u) (by
          rw [SimpleGraph.mem_incidenceFinset, SimpleGraph.mem_incidenceSet]
          exact h.symm)) := by
      intro u v h
      have he_edge : s(u, v) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr h
      have he_u : s(u, v) ∈ G.incidenceFinset u := by
        rw [SimpleGraph.mem_incidenceFinset, SimpleGraph.mem_incidenceSet]
        exact h
      have he_v : s(v, u) ∈ G.incidenceFinset v := by
        rw [SimpleGraph.mem_incidenceFinset, SimpleGraph.mem_incidenceSet]
        exact h.symm
      have he_v' : s(u, v) ∈ G.incidenceFinset v := by
        rw [Sym2.eq_swap]; exact he_v
      have hCu_mem : c s(u, v) ∈ C u := Finset.mem_image_of_mem c he_u
      have hCv_mem : c s(u, v) ∈ C v := Finset.mem_image_of_mem c he_v'
      have hunion_card : (C u ∪ C v).card = 3 ∨ (C u ∪ C v).card = 5 := by
        have hn := hnormal s(u, v) he_edge
        rw [edgeFinset_filter_eq_union_incidenceFinset, Finset.image_union] at hn
        exact hn
      rcases hunion_card with h3 | h5
      · have hCu_eq : C u = C u ∪ C v :=
          Finset.eq_of_subset_of_card_le Finset.subset_union_left (by rw [h3, hC_card u])
        have hCv_eq : C v = C u ∪ C v :=
          Finset.eq_of_subset_of_card_le Finset.subset_union_right (by rw [h3, hC_card v])
        have hCeq : C u = C v := hCu_eq.trans hCv_eq.symm
        have hAeq : A u = A v := by
          apply Subtype.ext
          change Finset.univ \ C u = Finset.univ \ C v
          rw [hCeq]
        have hPeq : partner u s(u, v) he_u = partner v s(v, u) he_v := by
          apply Subtype.ext
          change (C u).erase (c s(u, v)) = (C v).erase (c s(v, u))
          rw [hCeq, Sym2.eq_swap]
        rw [hAeq, hPeq]
      · have huniv : C u ∪ C v = Finset.univ :=
          Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
            (by rw [Finset.card_univ, Fintype.card_fin, h5])
        have hinter_card : (C u ∩ C v).card = 1 := by
          have hci := Finset.card_union_add_card_inter (C u) (C v)
          rw [h5, hC_card u, hC_card v] at hci
          omega
        have hinter_eq : C u ∩ C v = {c s(u, v)} := by
          refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
          · intro x hx
            rw [Finset.mem_singleton] at hx
            subst hx
            exact Finset.mem_inter.mpr ⟨hCu_mem, hCv_mem⟩
          · rw [Finset.card_singleton, hinter_card]
        have hPu_eq_Av : partner u s(u, v) he_u = A v := by
          apply Subtype.ext
          change (C u).erase (c s(u, v)) = Finset.univ \ C v
          ext x
          simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hne, hxu⟩ hxv
            have hxi : x ∈ C u ∩ C v := Finset.mem_inter.mpr ⟨hxu, hxv⟩
            rw [hinter_eq, Finset.mem_singleton] at hxi
            exact hne hxi
          · intro hxv
            have hxu : x ∈ C u := by
              have hxU : x ∈ C u ∪ C v := by rw [huniv]; exact Finset.mem_univ x
              rcases Finset.mem_union.mp hxU with hxu | hxv'
              · exact hxu
              · exact (hxv hxv').elim
            refine ⟨?_, hxu⟩
            rintro rfl
            exact hxv hCv_mem
        have hPv_eq_Au : partner v s(v, u) he_v = A u := by
          apply Subtype.ext
          change (C v).erase (c s(v, u)) = Finset.univ \ C u
          rw [Sym2.eq_swap]
          ext x
          simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hne, hxv⟩ hxu
            have hxi : x ∈ C u ∩ C v := Finset.mem_inter.mpr ⟨hxu, hxv⟩
            rw [hinter_eq, Finset.mem_singleton] at hxi
            exact hne hxi
          · intro hxu
            have hxv : x ∈ C v := by
              have hxU : x ∈ C u ∪ C v := by rw [huniv]; exact Finset.mem_univ x
              rcases Finset.mem_union.mp hxU with hxu' | hxv
              · exact (hxu hxu').elim
              · exact hxv
            refine ⟨?_, hxv⟩
            rintro rfl
            exact hxu hCu_mem
        rw [hPu_eq_Av, hPv_eq_Au, Sym2.eq_swap]
    let φ : Sym2 V → Sym2 PetersenVertex :=
      Sym2.lift ⟨fun u v =>
        if h : G.Adj u v then
          s(A u, partner u s(u, v) (by
            rw [SimpleGraph.mem_incidenceFinset, SimpleGraph.mem_incidenceSet]
            exact h))
        else
          s(A u, A v),
        fun u v => by
          dsimp only
          by_cases h : G.Adj u v
          · have h' : G.Adj v u := h.symm
            simp only [h, h', ↓reduceDIte]
            exact hsymm u v h
          · have h' : ¬ G.Adj v u := fun hvu => h hvu.symm
            simp only [h, h', ↓reduceDIte]
            exact Sym2.eq_swap⟩
    have hφ_eq : ∀ (v : V) (e : Sym2 V) (he : e ∈ G.incidenceFinset v),
        φ e = s(A v, partner v e he) := by
      intro v e he
      obtain ⟨u, hadj, rfl⟩ := exists_adj_of_mem_incidenceFinset he
      change (if h : G.Adj v u then s(A v, partner v s(v, u) he) else s(A v, A u)) = _
      simp only [hadj, ↓reduceDIte]
    have hinj : ∀ v : V, Set.InjOn φ (G.incidenceFinset v : Set (Sym2 V)) := by
      intro v e₁ he₁ e₂ he₂ heq
      rw [Finset.mem_coe] at he₁ he₂
      rw [hφ_eq v e₁ he₁, hφ_eq v e₂ he₂] at heq
      have hP : partner v e₁ he₁ = partner v e₂ he₂ := sym2_right_eq_of_eq heq
      have hP1 : (C v).erase (c e₁) = (C v).erase (c e₂) := congrArg Subtype.val hP
      have hceq : c e₁ = c e₂ := by
        by_contra hne
        have hmem : c e₁ ∈ (C v).erase (c e₂) :=
          Finset.mem_erase.mpr ⟨hne, Finset.mem_image_of_mem c he₁⟩
        rw [← hP1] at hmem
        exact Finset.notMem_erase (c e₁) (C v) hmem
      exact hc_inj v he₁ he₂ hceq
    refine ⟨φ, fun v => ⟨A v, ?_, hinj v⟩⟩
    have hsub : (G.incidenceFinset v).image φ ⊆ petersenGraph.incidenceFinset (A v) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨e, he, rfl⟩
      rw [hφ_eq v e he, SimpleGraph.mem_incidenceFinset, SimpleGraph.mem_incidenceSet]
      change Disjoint (Finset.univ \ C v) ((C v).erase (c e))
      refine Finset.disjoint_left.mpr fun y hy1 hy2 => ?_
      exact (Finset.mem_sdiff.mp hy1).2 (Finset.mem_of_mem_erase hy2)
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [card_petersenGraph_incidenceFinset, Finset.card_image_of_injOn (hinj v),
      SimpleGraph.card_incidenceFinset_eq_degree, hcubic v]

end PetersenColoringConjecture
