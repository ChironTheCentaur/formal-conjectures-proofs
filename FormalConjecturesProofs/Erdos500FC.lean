module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Defs.Basic

@[expose] public section

namespace Finset
def ContainsCompleteHypergraph {V : Type*} [DecidableEq V] (H : Finset (Finset V)) (r k : ℕ) : Prop :=
  ∃ S : Finset V, S.card = k ∧ S.powersetCard r ⊆ H
end Finset

namespace Hypergraph
open scoped Classical in
noncomputable def extremalNumber (n r : ℕ) (P : Finset (Finset (Fin n)) → Prop) : ℕ :=
  (((Finset.univ : Finset (Fin n)).powersetCard r).powerset.filter P).sup Finset.card

noncomputable def cliqueExtremalNumber (n r k : ℕ) : ℕ :=
  extremalNumber n r fun H ↦ ¬ H.ContainsCompleteHypergraph r k
end Hypergraph

namespace Erdos500

open Filter Asymptotics
open scoped Topology

section TuranConstruction

private def part (n : ℕ) (v : Fin n) : Fin 3 :=
  ⟨v.val % 3, Nat.mod_lt _ (by omega)⟩

private def X (n : ℕ) (c : Fin 3) : Finset (Fin n) :=
  Finset.univ.filter fun v ↦ part n v = c

private lemma disjoint_X (n : ℕ) {c₁ c₂ : Fin 3} (h : c₁ ≠ c₂) :
    Disjoint (X n c₁) (X n c₂) := by
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  simp only [X, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
  exact h (hv₁.symm.trans hv₂)

private lemma part_cases (n : ℕ) (v : Fin n) :
    part n v = 0 ∨ part n v = 1 ∨ part n v = 2 := by
  have hlt := (part n v).isLt
  rcases eq_or_ne (part n v).val 0 with h0 | h0
  · exact Or.inl (Fin.ext h0)
  · rcases eq_or_ne (part n v).val 1 with h1 | h1
    · exact Or.inr (Or.inl (Fin.ext h1))
    · exact Or.inr (Or.inr (Fin.ext (by omega)))

private lemma card_inter_X_sum (n : ℕ) (S : Finset (Fin n)) :
    (S ∩ X n 0).card + (S ∩ X n 1).card + (S ∩ X n 2).card = S.card := by
  have h01 : Disjoint (S ∩ X n 0) (S ∩ X n 1) :=
    (disjoint_X n (by decide)).mono Finset.inter_subset_right Finset.inter_subset_right
  have h012 : Disjoint (S ∩ X n 0 ∪ S ∩ X n 1) (S ∩ X n 2) := by
    rw [Finset.disjoint_union_left]
    exact ⟨(disjoint_X n (by decide)).mono Finset.inter_subset_right Finset.inter_subset_right,
      (disjoint_X n (by decide)).mono Finset.inter_subset_right Finset.inter_subset_right⟩
  have hunion : S ∩ X n 0 ∪ S ∩ X n 1 ∪ S ∩ X n 2 = S := by
    ext v
    simp only [Finset.mem_union, Finset.mem_inter, X, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ((⟨hv, _⟩ | ⟨hv, _⟩) | ⟨hv, _⟩) <;> exact hv
    · intro hv
      rcases part_cases n v with h | h | h
      · exact Or.inl (Or.inl ⟨hv, h⟩)
      · exact Or.inl (Or.inr ⟨hv, h⟩)
      · exact Or.inr ⟨hv, h⟩
  rw [← Finset.card_union_of_disjoint h01, ← Finset.card_union_of_disjoint h012, hunion]

private lemma div_three_le_card_X (n : ℕ) (c : Fin 3) : n / 3 ≤ (X n c).card := by
  let f : Fin (n / 3) → Fin n := fun i ↦ ⟨3 * i.val + c.val, by omega⟩
  have hsub : Finset.univ.image f ⊆ X n c := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨i, -, rfl⟩
    rw [X, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    apply Fin.ext
    dsimp only [part, f]
    omega
  have hinj : Set.InjOn f (Finset.univ : Finset (Fin (n / 3))) := by
    intro i _ j _ hij
    have hval : 3 * i.val + c.val = 3 * j.val + c.val := congrArg Fin.val hij
    exact Fin.ext (by omega)
  calc
    n / 3 = (Finset.univ : Finset (Fin (n / 3))).card := by simp
    _ = (Finset.univ.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (X n c).card := Finset.card_le_card hsub

private def turanHypergraph (n : ℕ) : Finset (Finset (Fin n)) :=
  ((Finset.univ : Finset (Fin n)).powersetCard 3).filter fun e ↦
    ((e ∩ X n 0).card = 1 ∧ (e ∩ X n 1).card = 1 ∧ (e ∩ X n 2).card = 1) ∨
    ((e ∩ X n 0).card = 2 ∧ (e ∩ X n 1).card = 1) ∨
    ((e ∩ X n 1).card = 2 ∧ (e ∩ X n 2).card = 1) ∨
    ((e ∩ X n 2).card = 2 ∧ (e ∩ X n 0).card = 1)

private lemma exists_edge_with_counts (n : ℕ) (S : Finset (Fin n))
    {i j k : ℕ} (hi : i ≤ (S ∩ X n 0).card) (hj : j ≤ (S ∩ X n 1).card)
    (hk : k ≤ (S ∩ X n 2).card) (hsum : i + j + k = 3) :
    ∃ e ∈ S.powersetCard 3,
      (e ∩ X n 0).card = i ∧ (e ∩ X n 1).card = j ∧ (e ∩ X n 2).card = k := by
  obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq hi
  obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hj
  obtain ⟨C, hCsub, hCcard⟩ := Finset.exists_subset_card_eq hk
  have hAX : A ⊆ X n 0 := hAsub.trans Finset.inter_subset_right
  have hBX : B ⊆ X n 1 := hBsub.trans Finset.inter_subset_right
  have hCX : C ⊆ X n 2 := hCsub.trans Finset.inter_subset_right
  have hAB : Disjoint A B := (disjoint_X n (by decide)).mono hAX hBX
  have hAC : Disjoint A C := (disjoint_X n (by decide)).mono hAX hCX
  have hBC : Disjoint B C := (disjoint_X n (by decide)).mono hBX hCX
  have hABC : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩
  refine ⟨A ∪ B ∪ C, ?_, ?_, ?_, ?_⟩
  · rw [Finset.mem_powersetCard]
    refine ⟨?_, ?_⟩
    · exact Finset.union_subset
        (Finset.union_subset (hAsub.trans Finset.inter_subset_left)
          (hBsub.trans Finset.inter_subset_left))
        (hCsub.trans Finset.inter_subset_left)
    · rw [Finset.card_union_of_disjoint hABC, Finset.card_union_of_disjoint hAB,
        hAcard, hBcard, hCcard, hsum]
  · have h0 : (A ∪ B ∪ C) ∩ X n 0 = A := by
      rw [Finset.union_inter_distrib_right, Finset.union_inter_distrib_right,
        Finset.inter_eq_left.mpr hAX,
        Finset.disjoint_iff_inter_eq_empty.mp ((disjoint_X n (by decide)).mono_left hBX),
        Finset.disjoint_iff_inter_eq_empty.mp ((disjoint_X n (by decide)).mono_left hCX)]
      simp
    rw [h0, hAcard]
  · have h1 : (A ∪ B ∪ C) ∩ X n 1 = B := by
      rw [Finset.union_inter_distrib_right, Finset.union_inter_distrib_right,
        Finset.disjoint_iff_inter_eq_empty.mp ((disjoint_X n (by decide)).mono_left hAX),
        Finset.inter_eq_left.mpr hBX,
        Finset.disjoint_iff_inter_eq_empty.mp ((disjoint_X n (by decide)).mono_left hCX)]
      simp
    rw [h1, hBcard]
  · have h2 : (A ∪ B ∪ C) ∩ X n 2 = C := by
      rw [Finset.union_inter_distrib_right, Finset.union_inter_distrib_right,
        Finset.disjoint_iff_inter_eq_empty.mp ((disjoint_X n (by decide)).mono_left hAX),
        Finset.disjoint_iff_inter_eq_empty.mp ((disjoint_X n (by decide)).mono_left hBX),
        Finset.inter_eq_left.mpr hCX]
      simp
    rw [h2, hCcard]

private lemma turanHypergraph_k4_free (n : ℕ) :
    ¬ (turanHypergraph n).ContainsCompleteHypergraph 3 4 := by
  rintro ⟨S, hScard, hSsub⟩
  set a := (S ∩ X n 0).card
  set b := (S ∩ X n 1).card
  set c := (S ∩ X n 2).card
  have hsum : a + b + c = 4 := by
    rw [card_inter_X_sum, hScard]
  have no_counts : ∀ {i j k : ℕ}, i ≤ a → j ≤ b → k ≤ c → i + j + k = 3 →
      ¬ ((i = 1 ∧ j = 1 ∧ k = 1) ∨ (i = 2 ∧ j = 1) ∨ (j = 2 ∧ k = 1) ∨ (k = 2 ∧ i = 1)) →
      False := by
    intro i j k hi hj hk hijk hbad
    obtain ⟨e, heS, h0, h1, h2⟩ := exists_edge_with_counts n S hi hj hk hijk
    have heT : e ∈ turanHypergraph n := hSsub heS
    simp only [turanHypergraph, Finset.mem_filter, h0, h1, h2] at heT
    exact hbad heT.2
  have hcases :
      3 ≤ a ∨ 3 ≤ b ∨ 3 ≤ c ∨ (1 ≤ a ∧ 2 ≤ b) ∨ (1 ≤ b ∧ 2 ≤ c) ∨ (2 ≤ a ∧ 1 ≤ c) := by
    omega
  rcases hcases with h | h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact no_counts (i := 3) (j := 0) (k := 0) h (Nat.zero_le _) (Nat.zero_le _) rfl (by omega)
  · exact no_counts (i := 0) (j := 3) (k := 0) (Nat.zero_le _) h (Nat.zero_le _) rfl (by omega)
  · exact no_counts (i := 0) (j := 0) (k := 3) (Nat.zero_le _) (Nat.zero_le _) h rfl (by omega)
  · exact no_counts (i := 1) (j := 2) (k := 0) h1 h2 (Nat.zero_le _) rfl (by omega)
  · exact no_counts (i := 0) (j := 1) (k := 2) (Nat.zero_le _) h1 h2 rfl (by omega)
  · exact no_counts (i := 2) (j := 0) (k := 1) h1 (Nat.zero_le _) h2 rfl (by omega)

private def edges111 (n : ℕ) : Finset (Finset (Fin n)) :=
  (X n 0 ×ˢ X n 1 ×ˢ X n 2).image fun p ↦ {p.1, p.2.1, p.2.2}

private def edges21 (n : ℕ) (c₁ c₂ : Fin 3) : Finset (Finset (Fin n)) :=
  ((X n c₁).powersetCard 2 ×ˢ X n c₂).image fun p ↦ insert p.2 p.1

private lemma inter_triple_eq {n : ℕ} {a b c : Fin n}
    (ha : a ∈ X n 0) (hb : b ∈ X n 1) (hc : c ∈ X n 2) :
    ({a, b, c} ∩ X n 0 = {a}) ∧ ({a, b, c} ∩ X n 1 = {b}) ∧ ({a, b, c} ∩ X n 2 = {c}) := by
  have hb0 : b ∉ X n 0 := Finset.disjoint_right.mp (disjoint_X n (by decide)) hb
  have hc0 : c ∉ X n 0 := Finset.disjoint_right.mp (disjoint_X n (by decide)) hc
  have ha1 : a ∉ X n 1 := Finset.disjoint_left.mp (disjoint_X n (by decide)) ha
  have hc1 : c ∉ X n 1 := Finset.disjoint_right.mp (disjoint_X n (by decide)) hc
  have ha2 : a ∉ X n 2 := Finset.disjoint_left.mp (disjoint_X n (by decide)) ha
  have hb2 : b ∉ X n 2 := Finset.disjoint_left.mp (disjoint_X n (by decide)) hb
  refine ⟨?_, ?_, ?_⟩ <;> ext v <;> simp only [Finset.mem_inter, Finset.mem_insert,
    Finset.mem_singleton]
  · constructor
    · rintro ⟨rfl | rfl | rfl, hv⟩
      · rfl
      · exact absurd hv hb0
      · exact absurd hv hc0
    · rintro rfl; exact ⟨Or.inl rfl, ha⟩
  · constructor
    · rintro ⟨rfl | rfl | rfl, hv⟩
      · exact absurd hv ha1
      · rfl
      · exact absurd hv hc1
    · rintro rfl; exact ⟨Or.inr (Or.inl rfl), hb⟩
  · constructor
    · rintro ⟨rfl | rfl | rfl, hv⟩
      · exact absurd hv ha2
      · exact absurd hv hb2
      · rfl
    · rintro rfl; exact ⟨Or.inr (Or.inr rfl), hc⟩

private lemma card_edges111 (n : ℕ) :
    (edges111 n).card = (X n 0).card * (X n 1).card * (X n 2).card := by
  rw [edges111, Finset.card_image_of_injOn]
  · rw [Finset.card_product, Finset.card_product, mul_assoc]
  · rintro ⟨a₁, b₁, c₁⟩ h₁ ⟨a₂, b₂, c₂⟩ h₂ heq
    dsimp only at heq
    simp only [Finset.mem_coe, Finset.mem_product] at h₁ h₂
    have hi₁ := inter_triple_eq h₁.1 h₁.2.1 h₁.2.2
    have hi₂ := inter_triple_eq h₂.1 h₂.2.1 h₂.2.2
    have ha : ({a₁} : Finset (Fin n)) = {a₂} := by
      rw [← hi₁.1, ← hi₂.1, heq]
    have hb : ({b₁} : Finset (Fin n)) = {b₂} := by
      rw [← hi₁.2.1, ← hi₂.2.1, heq]
    have hc : ({c₁} : Finset (Fin n)) = {c₂} := by
      rw [← hi₁.2.2, ← hi₂.2.2, heq]
    rw [Finset.singleton_inj] at ha hb hc
    subst ha; subst hb; subst hc; rfl

private lemma inter_edges21_eq {n : ℕ} {c₁ c₂ : Fin 3} (hne : c₁ ≠ c₂)
    {p : Finset (Fin n)} {b : Fin n} (hp : p ⊆ X n c₁) (hb : b ∈ X n c₂) :
    (insert b p ∩ X n c₁ = p) ∧ (insert b p ∩ X n c₂ = {b}) := by
  have hb1 : b ∉ X n c₁ := Finset.disjoint_right.mp (disjoint_X n hne) hb
  have hp2 : Disjoint p (X n c₂) := (disjoint_X n hne).mono_left hp
  refine ⟨?_, ?_⟩
  · ext v
    simp only [Finset.mem_inter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hv, hv1⟩
      · exact absurd hv1 hb1
      · exact hv
    · intro hv; exact ⟨Or.inr hv, hp hv⟩
  · ext v
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | hv, hv2⟩
      · rfl
      · exact absurd hv2 (Finset.disjoint_left.mp hp2 hv)
    · rintro rfl; exact ⟨Or.inl rfl, hb⟩

private lemma card_edges21 (n : ℕ) {c₁ c₂ : Fin 3} (hne : c₁ ≠ c₂) :
    (edges21 n c₁ c₂).card = (X n c₁).card.choose 2 * (X n c₂).card := by
  rw [edges21, Finset.card_image_of_injOn]
  · rw [Finset.card_product, Finset.card_powersetCard]
  · rintro ⟨p₁, b₁⟩ h₁ ⟨p₂, b₂⟩ h₂ heq
    dsimp only at heq
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_powersetCard] at h₁ h₂
    have hi₁ := inter_edges21_eq hne h₁.1.1 h₁.2
    have hi₂ := inter_edges21_eq hne h₂.1.1 h₂.2
    have hp : p₁ = p₂ := by rw [← hi₁.1, ← hi₂.1, heq]
    have hb : ({b₁} : Finset (Fin n)) = {b₂} := by rw [← hi₁.2, ← hi₂.2, heq]
    rw [Finset.singleton_inj] at hb
    subst hp; subst hb; rfl

private lemma mem_edges111_counts {n : ℕ} {e : Finset (Fin n)} (he : e ∈ edges111 n) :
    e.card = 3 ∧ (e ∩ X n 0).card = 1 ∧ (e ∩ X n 1).card = 1 ∧ (e ∩ X n 2).card = 1 := by
  rcases Finset.mem_image.mp he with ⟨⟨a, b, c⟩, hmem, rfl⟩
  simp only [Finset.mem_product] at hmem
  have hi := inter_triple_eq hmem.1 hmem.2.1 hmem.2.2
  have h0 : ({a, b, c} ∩ X n 0).card = 1 := by rw [hi.1, Finset.card_singleton]
  have h1 : ({a, b, c} ∩ X n 1).card = 1 := by rw [hi.2.1, Finset.card_singleton]
  have h2 : ({a, b, c} ∩ X n 2).card = 1 := by rw [hi.2.2, Finset.card_singleton]
  have hcard : ({a, b, c} : Finset (Fin n)).card = 3 := by
    rw [← card_inter_X_sum, h0, h1, h2]
  exact ⟨hcard, h0, h1, h2⟩

private lemma mem_edges21_counts {n : ℕ} {c₁ c₂ : Fin 3} (hne : c₁ ≠ c₂)
    {e : Finset (Fin n)} (he : e ∈ edges21 n c₁ c₂) :
    e.card = 3 ∧ (e ∩ X n c₁).card = 2 ∧ (e ∩ X n c₂).card = 1 := by
  rcases Finset.mem_image.mp he with ⟨⟨p, b⟩, hmem, rfl⟩
  simp only [Finset.mem_product, Finset.mem_powersetCard] at hmem
  have hi := inter_edges21_eq hne hmem.1.1 hmem.2
  have hb_not_p : b ∉ p := fun hbp ↦
    Finset.disjoint_left.mp (disjoint_X n hne) (hmem.1.1 hbp) hmem.2
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hb_not_p, hmem.1.2]
  · rw [hi.1, hmem.1.2]
  · rw [hi.2, Finset.card_singleton]

private lemma card_turanHypergraph_ge (n : ℕ) :
    (X n 0).card * (X n 1).card * (X n 2).card +
      (X n 0).card.choose 2 * (X n 1).card +
      (X n 1).card.choose 2 * (X n 2).card +
      (X n 2).card.choose 2 * (X n 0).card ≤ (turanHypergraph n).card := by
  set E0 := edges111 n
  set E1 := edges21 n 0 1
  set E2 := edges21 n 1 2
  set E3 := edges21 n 2 0
  have hsub0 : E0 ⊆ turanHypergraph n := by
    intro e he
    obtain ⟨hcard, h0, h1, h2⟩ := mem_edges111_counts he
    simp only [turanHypergraph, Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨⟨Finset.subset_univ _, hcard⟩, Or.inl ⟨h0, h1, h2⟩⟩
  have hsub1 : E1 ⊆ turanHypergraph n := by
    intro e he
    obtain ⟨hcard, h0, h1⟩ := mem_edges21_counts (by decide) he
    simp only [turanHypergraph, Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨⟨Finset.subset_univ _, hcard⟩, Or.inr (Or.inl ⟨h0, h1⟩)⟩
  have hsub2 : E2 ⊆ turanHypergraph n := by
    intro e he
    obtain ⟨hcard, h1, h2⟩ := mem_edges21_counts (by decide) he
    simp only [turanHypergraph, Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨⟨Finset.subset_univ _, hcard⟩, Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))⟩
  have hsub3 : E3 ⊆ turanHypergraph n := by
    intro e he
    obtain ⟨hcard, h2, h0⟩ := mem_edges21_counts (by decide) he
    simp only [turanHypergraph, Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨⟨Finset.subset_univ _, hcard⟩, Or.inr (Or.inr (Or.inr ⟨h2, h0⟩))⟩
  have hd01 : Disjoint E0 E1 := by
    rw [Finset.disjoint_left]
    intro e h0 h1
    have := (mem_edges111_counts h0).2.1
    have := (mem_edges21_counts (by decide) h1).2.1
    omega
  have hd02 : Disjoint E0 E2 := by
    rw [Finset.disjoint_left]
    intro e h0 h2
    have := (mem_edges111_counts h0).2.2.1
    have := (mem_edges21_counts (by decide) h2).2.1
    omega
  have hd03 : Disjoint E0 E3 := by
    rw [Finset.disjoint_left]
    intro e h0 h3
    have := (mem_edges111_counts h0).2.2.2
    have := (mem_edges21_counts (by decide) h3).2.1
    omega
  have hd12 : Disjoint E1 E2 := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    have := (mem_edges21_counts (by decide) h1).2.2
    have := (mem_edges21_counts (by decide) h2).2.1
    omega
  have hd13 : Disjoint E1 E3 := by
    rw [Finset.disjoint_left]
    intro e h1 h3
    have := (mem_edges21_counts (by decide) h1).2.1
    have := (mem_edges21_counts (by decide) h3).2.2
    omega
  have hd23 : Disjoint E2 E3 := by
    rw [Finset.disjoint_left]
    intro e h2 h3
    have := (mem_edges21_counts (by decide) h2).2.2
    have := (mem_edges21_counts (by decide) h3).2.1
    omega
  have hunion_sub : E0 ∪ E1 ∪ E2 ∪ E3 ⊆ turanHypergraph n :=
    Finset.union_subset (Finset.union_subset (Finset.union_subset hsub0 hsub1) hsub2) hsub3
  have hd01_2 : Disjoint (E0 ∪ E1) E2 := Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩
  have hd012_3 : Disjoint (E0 ∪ E1 ∪ E2) E3 :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hd03, hd13⟩, hd23⟩
  have hcard_union : (E0 ∪ E1 ∪ E2 ∪ E3).card = E0.card + E1.card + E2.card + E3.card := by
    rw [Finset.card_union_of_disjoint hd012_3, Finset.card_union_of_disjoint hd01_2,
      Finset.card_union_of_disjoint hd01]
  rw [← card_edges111 n, ← card_edges21 n (c₁ := 0) (c₂ := 1) (by decide),
    ← card_edges21 n (c₁ := 1) (c₂ := 2) (by decide),
    ← card_edges21 n (c₁ := 2) (c₂ := 0) (by decide), ← hcard_union]
  exact Finset.card_le_card hunion_sub

private lemma card_le_extremalNumber (n r : ℕ) (P : Finset (Finset (Fin n)) → Prop)
    {H : Finset (Finset (Fin n))} (hHsub : H ⊆ (Finset.univ : Finset (Fin n)).powersetCard r)
    (hP : P H) : H.card ≤ Hypergraph.extremalNumber n r P := by
  classical
  unfold Hypergraph.extremalNumber
  apply Finset.le_sup (f := Finset.card)
  rw [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨hHsub, hP⟩

private lemma card_turanHypergraph_le_cliqueExtremalNumber (n : ℕ) :
    (turanHypergraph n).card ≤ Hypergraph.cliqueExtremalNumber n 3 4 :=
  card_le_extremalNumber n 3 _ (Finset.filter_subset _ _) (turanHypergraph_k4_free n)

private lemma two_mul_choose_two (q : ℕ) : 2 * q.choose 2 = q * (q - 1) := by
  induction q with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.mul_add, ih]
    cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      ring

private lemma six_mul_choose_three (n : ℕ) : 6 * n.choose 3 = n * (n - 1) * (n - 2) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.mul_add, ih]
    have h2 := two_mul_choose_two k
    cases k with
    | zero => simp
    | succ m =>
      cases m with
      | zero => simp
      | succ r =>
        simp only [Nat.add_sub_cancel] at h2 ⊢
        calc
          6 * (r + 2).choose 2 + (r + 2) * (r + 1) * r
              = 3 * (2 * (r + 2).choose 2) + (r + 2) * (r + 1) * r := by ring
          _ = 3 * ((r + 2) * (r + 1)) + (r + 2) * (r + 1) * r := by rw [h2]
          _ = (r + 3) * (r + 2) * (r + 1) := by ring

end TuranConstruction

theorem erdos_500.variants.lower_bound (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (5 / 9 - ε) * (n.choose 3 : ℝ) ≤ Hypergraph.cliqueExtremalNumber n 3 4 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (11 / ε)
  rw [Filter.eventually_atTop]
  refine ⟨3 * max N 1, fun n hn ↦ ?_⟩
  set q := n / 3
  have hq_ge_max : max N 1 ≤ q := by omega
  have hq_ge_one : 1 ≤ q := le_trans (le_max_right _ _) hq_ge_max
  have hq_ge_N : N ≤ q := le_trans (le_max_left _ _) hq_ge_max
  have hX0 : q ≤ (X n 0).card := div_three_le_card_X n 0
  have hX1 : q ≤ (X n 1).card := div_three_le_card_X n 1
  have hX2 : q ≤ (X n 2).card := div_three_le_card_X n 2
  have hchoose_mono : ∀ {a b : ℕ}, a ≤ b → a.choose 2 ≤ b.choose 2 := by
    intro a b hab
    have h1 := two_mul_choose_two a
    have h2 := two_mul_choose_two b
    have hmul : a * (a - 1) ≤ b * (b - 1) :=
      Nat.mul_le_mul hab (Nat.sub_le_sub_right hab 1)
    omega
  have hT_nat : q ^ 3 + 3 * (q.choose 2 * q) ≤ (turanHypergraph n).card := by
    have h0 : q ^ 3 ≤ (X n 0).card * (X n 1).card * (X n 2).card := by
      calc
        q ^ 3 = q * q * q := by ring
        _ ≤ (X n 0).card * (X n 1).card * (X n 2).card :=
          Nat.mul_le_mul (Nat.mul_le_mul hX0 hX1) hX2
    have h1 : q.choose 2 * q ≤ (X n 0).card.choose 2 * (X n 1).card :=
      Nat.mul_le_mul (hchoose_mono hX0) hX1
    have h2 : q.choose 2 * q ≤ (X n 1).card.choose 2 * (X n 2).card :=
      Nat.mul_le_mul (hchoose_mono hX1) hX2
    have h3 : q.choose 2 * q ≤ (X n 2).card.choose 2 * (X n 0).card :=
      Nat.mul_le_mul (hchoose_mono hX2) hX0
    have hT := card_turanHypergraph_ge n
    omega
  have h2T_nat : 2 * q ^ 3 + 3 * (q * (q - 1)) * q ≤ 2 * (turanHypergraph n).card := by
    have h2c := two_mul_choose_two q
    calc
      2 * q ^ 3 + 3 * (q * (q - 1)) * q
          = 2 * q ^ 3 + 3 * (2 * q.choose 2) * q := by rw [h2c]
      _ = 2 * (q ^ 3 + 3 * (q.choose 2 * q)) := by ring
      _ ≤ 2 * (turanHypergraph n).card := Nat.mul_le_mul_left 2 hT_nat
  have h6T_real :
      15 * (q : ℝ) ^ 3 - 9 * (q : ℝ) ^ 2 ≤ 6 * ((turanHypergraph n).card : ℝ) := by
    have hcast :
        ((2 * q ^ 3 + 3 * (q * (q - 1)) * q : ℕ) : ℝ) ≤ ((2 * (turanHypergraph n).card : ℕ) : ℝ) :=
      Nat.cast_le.mpr h2T_nat
    push_cast [hq_ge_one] at hcast
    linarith
  have h6c_upper_nat : 6 * n.choose 3 ≤ (3 * q + 2) ^ 3 := by
    rw [six_mul_choose_three]
    have hn_ub : n ≤ 3 * q + 2 := by omega
    calc
      n * (n - 1) * (n - 2) ≤ n * n * n :=
        Nat.mul_le_mul (Nat.mul_le_mul_left n (Nat.sub_le n 1)) (Nat.sub_le n 2)
      _ ≤ (3 * q + 2) * (3 * q + 2) * (3 * q + 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul hn_ub hn_ub) hn_ub
      _ = (3 * q + 2) ^ 3 := by ring
  have h6c_upper_real :
      6 * (n.choose 3 : ℝ) ≤
        27 * (q : ℝ) ^ 3 + 54 * (q : ℝ) ^ 2 + 36 * (q : ℝ) + 8 := by
    have hcast : ((6 * n.choose 3 : ℕ) : ℝ) ≤ (((3 * q + 2) ^ 3 : ℕ) : ℝ) :=
      Nat.cast_le.mpr h6c_upper_nat
    push_cast at hcast
    linarith
  have h6c_lower_nat : 6 * q ^ 3 ≤ 6 * n.choose 3 := by
    rw [six_mul_choose_three]
    have ha : 3 * q ≤ n := by omega
    have hb : 2 * q ≤ n - 1 := by omega
    have hc : q ≤ n - 2 := by omega
    calc
      6 * q ^ 3 = (3 * q) * (2 * q) * q := by ring
      _ ≤ n * (n - 1) * (n - 2) := Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc
  have h6c_lower_real : 6 * (q : ℝ) ^ 3 ≤ 6 * (n.choose 3 : ℝ) := by
    have hcast : ((6 * q ^ 3 : ℕ) : ℝ) ≤ ((6 * n.choose 3 : ℕ) : ℝ) :=
      Nat.cast_le.mpr h6c_lower_nat
    push_cast at hcast
    exact hcast
  have hq_real_ge_one : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_ge_one
  have hq_le_sq : (q : ℝ) ≤ (q : ℝ) ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hq_real_ge_one (by linarith : (0 : ℝ) ≤ (q : ℝ))
    linarith
  have hone_le_sq : (1 : ℝ) ≤ (q : ℝ) ^ 2 := le_trans hq_real_ge_one hq_le_sq
  have hq_gt : 11 / ε < (q : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hq_ge_N)
  have h_eps_q : 64 ≤ 6 * ε * (q : ℝ) := by
    have h1 : 11 < ε * (q : ℝ) := by
      have hmul := mul_lt_mul_of_pos_left hq_gt hε
      rwa [mul_div_cancel₀ _ (ne_of_gt hε)] at hmul
    linarith
  have h_eps_q3 : 64 * (q : ℝ) ^ 2 ≤ 6 * ε * (q : ℝ) ^ 3 := by
    have hmul := mul_le_mul_of_nonneg_right h_eps_q (sq_nonneg (q : ℝ))
    linarith
  have h_eps_choose : 6 * ε * (q : ℝ) ^ 3 ≤ ε * (6 * (n.choose 3 : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left h6c_lower_real (le_of_lt hε)
    linarith
  have hT_real : (5 / 9 - ε) * (n.choose 3 : ℝ) ≤ ((turanHypergraph n).card : ℝ) := by
    linarith
  exact le_trans hT_real (Nat.cast_le.mpr (card_turanHypergraph_le_cliqueExtremalNumber n))

end Erdos500
