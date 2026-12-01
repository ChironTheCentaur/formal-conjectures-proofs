module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic

@[expose] public section

open SimpleGraph

namespace Erdos1079

private lemma sq_div_four_le_extremalNumber (r n : ℕ) (hr : 4 ≤ r) :
    n ^ 2 / 4 ≤ extremalNumber n (completeGraph (Fin r)) := by
  have hcf : (turanGraph n 2).CliqueFree r :=
    (turanGraph_cliqueFree (n := n) (r := 2) (by omega)).mono (by omega)
  have hfree : (completeGraph (Fin r)).Free (turanGraph n 2) := by
    rw [completeGraph_eq_top, ← cliqueFree_card_iff_free_top, Fintype.card_fin]
    exact hcf
  have hle := card_edgeFinset_le_extremalNumber hfree
  rw [Fintype.card_fin] at hle
  simpa [turanNumber_two] using hle

private lemma le_two_mul_of_two_mul_sq_div_four_le {n Δ : ℕ} (hn : 2 ≤ n)
    (h : 2 * (n ^ 2 / 4) ≤ n * Δ) : n ≤ 2 * Δ := by
  set q := n / 2
  have hq_pos : 1 ≤ q := by omega
  rcases (by omega : n = 2 * q ∨ n = 2 * q + 1) with hn_eq | hn_eq
  · have hsq : n ^ 2 = 4 * (q * q) := by rw [hn_eq]; ring
    have hdiv : n ^ 2 / 4 = q * q := by
      rw [hsq]
      exact Nat.mul_div_right (q * q) (by norm_num)
    rw [hdiv, hn_eq] at h
    have hq_le : q ≤ Δ := by
      have h' : (2 * q) * q ≤ (2 * q) * Δ := by
        calc
          (2 * q) * q = 2 * (q * q) := by ring
          _ ≤ (2 * q) * Δ := h
      exact Nat.le_of_mul_le_mul_left h' (by omega)
    omega
  · have hsq : n ^ 2 = 4 * (q * q + q) + 1 := by rw [hn_eq]; ring
    have hdiv : n ^ 2 / 4 = q * q + q := by
      rw [hsq]
      omega
    rw [hdiv, hn_eq] at h
    by_contra hlt
    have hΔ : Δ ≤ q := by omega
    have hmul : (2 * q + 1) * Δ ≤ (2 * q + 1) * q := Nat.mul_le_mul_left _ hΔ
    have hmul_eq : (2 * q + 1) * q = 2 * (q * q) + q := by ring
    omega

private lemma join_extremal_bound {n r : ℕ} (hr : 4 ≤ r) (A : Finset (Fin n)) :
    extremalNumber A.card (completeGraph (Fin (r - 1))) + A.card * (n - A.card) ≤
      extremalNumber n (completeGraph (Fin r)) := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  have hk_ge : 3 ≤ k := by omega
  have hsub : k + 1 - 1 = k := by omega
  rw [hsub]
  have hk_ne_bot : completeGraph (Fin k) ≠ ⊥ := by
    intro hbot
    have hadj : (completeGraph (Fin k)).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
      simp [completeGraph]
    rw [hbot] at hadj
    exact hadj
  obtain ⟨H₀, hdec, hH₀_ext⟩ :=
    exists_isExtremal_free (V := {x : Fin n // x ∈ A}) hk_ne_bot
  let : DecidableRel H₀.Adj := hdec
  obtain ⟨hH₀_free, hH₀_card⟩ := isExtremal_free_iff.mp hH₀_ext
  rw [Fintype.card_coe] at hH₀_card
  let H : SimpleGraph (Fin n) := {
    Adj := fun x y =>
      (∃ (hx : x ∈ A) (hy : y ∈ A), H₀.Adj ⟨x, hx⟩ ⟨y, hy⟩) ∨
      (x ∈ A ∧ y ∉ A) ∨ (x ∉ A ∧ y ∈ A)
    symm := ⟨fun x y hxy => by
      rcases hxy with ⟨hx, hy, hadj⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact Or.inl ⟨hy, hx, (H₀.adj_comm _ _).mp hadj⟩
      · exact Or.inr (Or.inr ⟨hy, hx⟩)
      · exact Or.inr (Or.inl ⟨hy, hx⟩)⟩
    loopless := ⟨fun x hx => by
      rcases hx with ⟨hxA, _, hadj⟩ | ⟨hxA, hxnA⟩ | ⟨hxnA, hxA⟩
      · exact H₀.ne_of_adj hadj rfl
      · exact hxnA hxA
      · exact hxnA hxA⟩
  }
  have hH_free : (completeGraph (Fin (k + 1))).Free H := by
    intro hcont
    obtain ⟨f⟩ := hcont
    let i₀ : Fin (k + 1) := if h : ∃ i, f i ∉ A then h.choose else 0
    have hmem : ∀ j : Fin k, f (i₀.succAbove j) ∈ A := by
      intro j
      by_cases h : ∃ i, f i ∉ A
      · have hi₀_not : f i₀ ∉ A := by
          simp only [i₀, h, ↓reduceDIte]
          exact h.choose_spec
        have hadj : H.Adj (f (i₀.succAbove j)) (f i₀) :=
          f.toHom.map_adj (by simp [completeGraph])
        rcases hadj with ⟨hxA, _, _⟩ | ⟨hxA, _⟩ | ⟨_, hyA⟩
        · exact hxA
        · exact hxA
        · exact (hi₀_not hyA).elim
      · push Not at h
        exact h (i₀.succAbove j)
    let gHom : completeGraph (Fin k) →g H₀ := {
      toFun := fun j => ⟨f (i₀.succAbove j), hmem j⟩
      map_rel' := by
        intro j₁ j₂ hne
        have hne' : i₀.succAbove j₁ ≠ i₀.succAbove j₂ :=
          Fin.succAbove_right_injective.ne (by simpa [completeGraph] using hne)
        have hadj : H.Adj (f (i₀.succAbove j₁)) (f (i₀.succAbove j₂)) :=
          f.toHom.map_adj (by simpa [completeGraph] using hne')
        rcases hadj with ⟨hxA, hyA, h0⟩ | ⟨_, hyNot⟩ | ⟨hxNot, _⟩
        · exact h0
        · exact (hyNot (hmem j₂)).elim
        · exact (hxNot (hmem j₁)).elim
    }
    have hg_inj : Function.Injective gHom := by
      intro j₁ j₂ heq
      have hfeq : f (i₀.succAbove j₁) = f (i₀.succAbove j₂) := congrArg Subtype.val heq
      exact Fin.succAbove_right_injective (f.injective hfeq)
    exact hH₀_free ⟨gHom.toCopy hg_inj⟩
  let emb : Sym2 {x : Fin n // x ∈ A} ↪ Sym2 (Fin n) :=
    ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  let E₁ : Finset (Sym2 (Fin n)) := H₀.edgeFinset.map emb
  let E₂ : Finset (Sym2 (Fin n)) := (A ×ˢ Aᶜ).image (fun p => s(p.1, p.2))
  have hE₁_sub : E₁ ⊆ H.edgeFinset := by
    intro e he
    rw [Finset.mem_map] at he
    obtain ⟨e₀, he₀, rfl⟩ := he
    induction e₀ using Sym2.ind with
    | _ x y =>
      rw [mem_edgeFinset] at he₀ ⊢
      exact Or.inl ⟨x.2, y.2, he₀⟩
  have hE₂_sub : E₂ ⊆ H.edgeFinset := by
    intro e he
    rw [Finset.mem_image] at he
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := he
    rw [Finset.mem_product, Finset.mem_compl] at hab
    rw [mem_edgeFinset]
    exact Or.inr (Or.inl hab)
  have hdisj : Disjoint E₁ E₂ := by
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    rw [Finset.mem_map] at he₁
    obtain ⟨e₀, _, rfl⟩ := he₁
    rw [Finset.mem_image] at he₂
    obtain ⟨⟨a, b⟩, hab, hEq⟩ := he₂
    rw [Finset.mem_product, Finset.mem_compl] at hab
    have hb_mem : b ∈ Sym2.map Subtype.val e₀ := by
      change b ∈ emb e₀
      rw [← hEq]
      simp
    obtain ⟨x, _, rfl⟩ := Sym2.mem_map.mp hb_mem
    exact hab.2 x.2
  have hE₂_inj :
      Set.InjOn (fun p : Fin n × Fin n => s(p.1, p.2)) ((A ×ˢ Aᶜ : Finset (Fin n × Fin n)) : Set (Fin n × Fin n)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_compl] at hp₁ hp₂
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exact (hp₂.2 (h1 ▸ hp₁.1)).elim
  have hE₁_card : E₁.card = H₀.edgeFinset.card := Finset.card_map emb
  have hE₂_card : E₂.card = A.card * (n - A.card) := by
    rw [Finset.card_image_of_injOn hE₂_inj, Finset.card_product, Finset.card_compl,
      Fintype.card_fin]
  have hcard_le : H₀.edgeFinset.card + A.card * (n - A.card) ≤ H.edgeFinset.card := by
    rw [← hE₁_card, ← hE₂_card, ← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset hE₁_sub hE₂_sub)
  have hH_le : H.edgeFinset.card ≤ extremalNumber n (completeGraph (Fin (k + 1))) := by
    have := card_edgeFinset_le_extremalNumber hH_free
    rwa [Fintype.card_fin] at this
  rw [← hH₀_card]
  exact hcard_le.trans hH_le

open scoped Classical in
theorem erdos_1079 : ∀ r : ℕ, 4 ≤ r → ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n →
    ∀ G : SimpleGraph (Fin n), extremalNumber n (completeGraph (Fin r)) ≤ G.edgeSet.ncard →
      ∃ v : Fin n, c * n ≤ G.degree v ∧
        extremalNumber (G.degree v) (completeGraph (Fin (r - 1))) ≤
          {e ∈ G.edgeSet | ∀ x ∈ e, G.Adj v x}.ncard := by
  intro r hr
  refine ⟨1 / 2, by norm_num, ?_⟩
  intro n hn G hG
  have hG_ncard : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← Set.ncard_coe_finset, coe_edgeFinset]
  rw [hG_ncard] at hG
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨v, _, hv_max⟩ := Finset.exists_max_image Finset.univ (fun u => G.degree u) hne
  refine ⟨v, ?_, ?_⟩
  · have h_ex : n ^ 2 / 4 ≤ G.edgeFinset.card :=
      (sq_div_four_le_extremalNumber r n hr).trans hG
    have h_sum : 2 * G.edgeFinset.card ≤ n * G.degree v := by
      rw [← G.sum_degrees_eq_twice_card_edges]
      calc
        ∑ u : Fin n, G.degree u ≤ ∑ _u : Fin n, G.degree v :=
          Finset.sum_le_sum fun u _ => hv_max u (Finset.mem_univ u)
        _ = n * G.degree v := by simp
    have h_nat : n ≤ 2 * G.degree v :=
      le_two_mul_of_two_mul_sq_div_four_le hn (by omega)
    have h_real : (n : ℝ) ≤ 2 * (G.degree v : ℝ) := by exact_mod_cast h_nat
    linarith
  · let A : Finset (Fin n) := G.neighborFinset v
    have hA_card : A.card = G.degree v := G.card_neighborFinset_eq_degree v
    let E_A : Finset (Sym2 (Fin n)) := G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ A)
    have hset : {e ∈ G.edgeSet | ∀ x ∈ e, G.Adj v x} = (E_A : Set (Sym2 (Fin n))) := by
      ext e
      simp [E_A, A]
    rw [hset, Set.ncard_coe_finset]
    have hsub : G.edgeFinset \ E_A ⊆ Aᶜ.biUnion (fun w => G.incidenceFinset w) := by
      intro e he
      rw [Finset.mem_sdiff] at he
      have he_mem : e ∈ G.edgeFinset := he.1
      have hnot : ¬ ∀ x ∈ e, x ∈ A := by
        intro hall
        exact he.2 (Finset.mem_filter.mpr ⟨he_mem, hall⟩)
      push Not at hnot
      obtain ⟨w, hw_e, hw_notA⟩ := hnot
      rw [Finset.mem_biUnion]
      refine ⟨w, Finset.mem_compl.mpr hw_notA, ?_⟩
      rw [mem_incidenceFinset]
      exact ⟨G.mem_edgeFinset.mp he_mem, hw_e⟩
    have hdiff_le : (G.edgeFinset \ E_A).card ≤ (n - G.degree v) * G.degree v := by
      calc
        (G.edgeFinset \ E_A).card
            ≤ (Aᶜ.biUnion (fun w => G.incidenceFinset w)).card := Finset.card_le_card hsub
        _ ≤ ∑ w ∈ Aᶜ, (G.incidenceFinset w).card := Finset.card_biUnion_le
        _ = ∑ w ∈ Aᶜ, G.degree w := by
            refine Finset.sum_congr rfl fun w _ => G.card_incidenceFinset_eq_degree w
        _ ≤ ∑ _w ∈ Aᶜ, G.degree v :=
            Finset.sum_le_sum fun w _ => hv_max w (Finset.mem_univ w)
        _ = Aᶜ.card * G.degree v := by simp
        _ = (n - G.degree v) * G.degree v := by
            rw [Finset.card_compl, Fintype.card_fin, hA_card]
    have hG_le : G.edgeFinset.card ≤ E_A.card + (n - G.degree v) * G.degree v := by
      have hpart : (G.edgeFinset \ E_A).card + E_A.card = G.edgeFinset.card :=
        Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ G.edgeFinset)
      omega
    have hjoin := join_extremal_bound hr A
    rw [hA_card] at hjoin
    have hmul_comm : G.degree v * (n - G.degree v) = (n - G.degree v) * G.degree v :=
      Nat.mul_comm _ _
    omega

end Erdos1079
