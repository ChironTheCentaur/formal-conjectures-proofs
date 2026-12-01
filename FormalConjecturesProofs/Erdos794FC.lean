module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Tactic

@[expose] public section

namespace Finset

variable {V : Type*} [DecidableEq V]

def IsUniform (H : Finset (Finset V)) (r : ℕ) : Prop := ∀ e ∈ H, e.card = r

def ContainsSubgraph (H : Finset (Finset V)) (m k : ℕ) : Prop :=
  ∃ S : Finset V, S.card = m ∧ k ≤ #{e ∈ H | e ⊆ S}

end Finset

open Filter

namespace Erdos794

/-- The 10 sorted triples of the Frankl–Füredi 6-vertex `K_4^-`-free 3-graph `F_6`. -/
private def F6Triples : Finset (Fin 6 × Fin 6 × Fin 6) :=
  {(0, 1, 5), (1, 2, 5), (2, 3, 5), (3, 4, 5), (0, 4, 5),
   (0, 1, 3), (1, 2, 4), (0, 2, 3), (1, 3, 4), (0, 2, 4)}

/-- The 6-vertex 10-edge `K_4^-`-free 3-uniform hypergraph `F_6`. -/
private def F6 : Finset (Finset (Fin 6)) :=
  {{5, 0, 1}, {5, 1, 2}, {5, 2, 3}, {5, 3, 4}, {5, 4, 0},
   {0, 1, 3}, {1, 2, 4}, {2, 3, 0}, {3, 4, 1}, {4, 0, 2}}

private lemma F6Triples_card : F6Triples.card = 10 := by decide

private lemma F6Triples_distinct :
    ∀ t ∈ F6Triples, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2 := by decide +kernel

private lemma F6Triples_mem_F6 :
    ∀ t ∈ F6Triples, ({t.1, t.2.1, t.2.2} : Finset (Fin 6)) ∈ F6 := by decide +kernel

private lemma F6Triples_inj :
    ∀ t₁ ∈ F6Triples, ∀ t₂ ∈ F6Triples,
      ({t₁.1, t₁.2.1, t₁.2.2} : Finset (Fin 6)) = {t₂.1, t₂.2.1, t₂.2.2} → t₁ = t₂ := by
  decide +kernel

private lemma F6_isUniform : F6.IsUniform 3 := by
  unfold Finset.IsUniform
  decide +kernel

private lemma F6_card_filter_le_two :
    ∀ S : Finset (Fin 6), S.card = 4 → (F6.filter (· ⊆ S)).card ≤ 2 := by
  decide +kernel

/-- Partition of `Fin n` into 6 balanced classes modulo 6. -/
private def part (n : ℕ) (v : Fin n) : Fin 6 :=
  ⟨v.val % 6, Nat.mod_lt _ (by omega)⟩

private def partSet (n : ℕ) (c : Fin 6) : Finset (Fin n) :=
  Finset.univ.filter (fun v => part n v = c)

private lemma mem_partSet {n : ℕ} {c : Fin 6} {v : Fin n} :
    v ∈ partSet n c ↔ part n v = c := by
  simp [partSet]

private lemma div_le_card_partSet (n : ℕ) (c : Fin 6) : n / 6 ≤ (partSet n c).card := by
  have hle :
      (Finset.univ : Finset (Fin (n / 6))).card ≤ (partSet n c).card := by
    refine Finset.card_le_card_of_injOn
      (fun k : Fin (n / 6) => (⟨6 * k.val + c.val, by omega⟩ : Fin n)) ?_ ?_
    · intro k _
      simp only [Finset.mem_coe, mem_partSet, part]
      ext
      dsimp
      omega
    · intro k₁ _ k₂ _ h
      have hv : 6 * k₁.val + c.val = 6 * k₂.val + c.val := congrArg Fin.val h
      exact Fin.ext (by omega)
  simpa using hle

private lemma card_partSet_le_div_add_one (n : ℕ) (c : Fin 6) :
    (partSet n c).card ≤ n / 6 + 1 := by
  have hle :
      (partSet n c).card ≤ (Finset.univ : Finset (Fin (n / 6 + 1))).card := by
    refine Finset.card_le_card_of_injOn
      (fun v : Fin n => (⟨v.val / 6, by omega⟩ : Fin (n / 6 + 1))) ?_ ?_
    · intro v _
      exact Finset.mem_coe.2 (Finset.mem_univ _)
    · intro v₁ hv₁ v₂ hv₂ h
      have h1 : v₁.val % 6 = c.val := congrArg Fin.val (mem_partSet.1 (Finset.mem_coe.1 hv₁))
      have h2 : v₂.val % 6 = c.val := congrArg Fin.val (mem_partSet.1 (Finset.mem_coe.1 hv₂))
      have hd : v₁.val / 6 = v₂.val / 6 := congrArg Fin.val h
      exact Fin.ext (by omega)
  simpa using hle

/-- Transversal edges between the 6 parts following `F6`. -/
private def Htrans (n : ℕ) : Finset (Finset (Fin n)) :=
  ((Finset.univ : Finset (Fin n)).powersetCard 3).filter (fun e => e.image (part n) ∈ F6)

private lemma Htrans_isUniform (n : ℕ) : (Htrans n).IsUniform 3 := by
  intro e he
  exact (Finset.mem_powersetCard.1 (Finset.mem_filter.1 he).1).2

private lemma card_Htrans_ge (n : ℕ) : 10 * (n / 6) ^ 3 ≤ (Htrans n).card := by
  let q := n / 6
  let D : Finset ((Fin 6 × Fin 6 × Fin 6) × (Fin q × Fin q × Fin q)) :=
    F6Triples ×ˢ Finset.univ
  let mkV : Fin 6 → Fin q → Fin n := fun a i => ⟨6 * i.val + a.val, by omega⟩
  have hpart : ∀ (a : Fin 6) (i : Fin q), part n (mkV a i) = a := by
    intro a i
    ext
    simp [part, mkV]
  let f : (Fin 6 × Fin 6 × Fin 6) × (Fin q × Fin q × Fin q) → Finset (Fin n) :=
    fun x => {mkV x.1.1 x.2.1, mkV x.1.2.1 x.2.2.1, mkV x.1.2.2 x.2.2.2}
  have hf_img : ∀ x, (f x).image (part n) = {x.1.1, x.1.2.1, x.1.2.2} := by
    intro x
    simp [f, hpart]
  have hle : D.card ≤ (Htrans n).card := by
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro x hx
      obtain ⟨ht, _⟩ := Finset.mem_product.1 (Finset.mem_coe.1 hx)
      obtain ⟨hab, hbc, hac⟩ := F6Triples_distinct x.1 ht
      have h12 : mkV x.1.1 x.2.1 ≠ mkV x.1.2.1 x.2.2.1 := fun h =>
        hab (by simpa [hpart] using congrArg (part n) h)
      have h23 : mkV x.1.2.1 x.2.2.1 ≠ mkV x.1.2.2 x.2.2.2 := fun h =>
        hbc (by simpa [hpart] using congrArg (part n) h)
      have h13 : mkV x.1.1 x.2.1 ≠ mkV x.1.2.2 x.2.2.2 := fun h =>
        hac (by simpa [hpart] using congrArg (part n) h)
      have hcard : (f x).card = 3 := by
        simp [f, h12, h23, h13]
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨?_, ?_⟩)
      · exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hcard⟩
      · rw [hf_img]
        exact F6Triples_mem_F6 x.1 ht
    · intro x hx y hy hxy
      obtain ⟨htx, _⟩ := Finset.mem_product.1 (Finset.mem_coe.1 hx)
      obtain ⟨hty, _⟩ := Finset.mem_product.1 (Finset.mem_coe.1 hy)
      have himg : ({x.1.1, x.1.2.1, x.1.2.2} : Finset (Fin 6)) = {y.1.1, y.1.2.1, y.1.2.2} := by
        rw [← hf_img x, ← hf_img y, hxy]
      have ht_eq : x.1 = y.1 := F6Triples_inj x.1 htx y.1 hty himg
      obtain ⟨hab, hbc, hac⟩ := F6Triples_distinct x.1 htx
      have hv1_mem : mkV x.1.1 x.2.1 ∈ f y := by
        rw [← hxy]
        simp [f]
      have hv2_mem : mkV x.1.2.1 x.2.2.1 ∈ f y := by
        rw [← hxy]
        simp [f]
      have hv3_mem : mkV x.1.2.2 x.2.2.2 ∈ f y := by
        rw [← hxy]
        simp [f]
      have h_inj_mkV : ∀ (a : Fin 6) (i j : Fin q), mkV a i = mkV a j → i = j := by
        intro a i j h
        have hv : 6 * i.val + a.val = 6 * j.val + a.val := congrArg Fin.val h
        exact Fin.ext (by omega)
      have hi : x.2.1 = y.2.1 := by
        simp only [f, Finset.mem_insert, Finset.mem_singleton] at hv1_mem
        rcases hv1_mem with h | h | h
        · rw [← ht_eq] at h; exact h_inj_mkV _ _ _ h
        · exfalso; have hp := congrArg (part n) h; simp [hpart, ← ht_eq] at hp; exact hab hp
        · exfalso; have hp := congrArg (part n) h; simp [hpart, ← ht_eq] at hp; exact hac hp
      have hj : x.2.2.1 = y.2.2.1 := by
        simp only [f, Finset.mem_insert, Finset.mem_singleton] at hv2_mem
        rcases hv2_mem with h | h | h
        · exfalso; have hp := congrArg (part n) h; simp [hpart, ← ht_eq] at hp; exact hab hp.symm
        · rw [← ht_eq] at h; exact h_inj_mkV _ _ _ h
        · exfalso; have hp := congrArg (part n) h; simp [hpart, ← ht_eq] at hp; exact hbc hp
      have hk : x.2.2.2 = y.2.2.2 := by
        simp only [f, Finset.mem_insert, Finset.mem_singleton] at hv3_mem
        rcases hv3_mem with h | h | h
        · exfalso; have hp := congrArg (part n) h; simp [hpart, ← ht_eq] at hp; exact hac hp.symm
        · exfalso; have hp := congrArg (part n) h; simp [hpart, ← ht_eq] at hp; exact hbc hp.symm
        · rw [← ht_eq] at h; exact h_inj_mkV _ _ _ h
      rcases x with ⟨t₁, i₁, j₁, k₁⟩
      rcases y with ⟨t₂, i₂, j₂, k₂⟩
      dsimp at ht_eq hi hj hk
      subst ht_eq hi hj hk
      rfl
  have hD : D.card = 10 * (n / 6) ^ 3 := by
    simp [D, q, Finset.card_product, F6Triples_card, pow_three]
  exact hD ▸ hle

/-- Iterated Frankl–Füredi blow-up of `F_6` on `Fin n`. -/
private lemma exists_ff_hypergraph (n : ℕ) :
    ∃ H : Finset (Finset (Fin n)), H.IsUniform 3 ∧ ¬ H.ContainsSubgraph 4 3 ∧
      (n : ℝ) ^ 3 / 21 - 10 * (n : ℝ) ^ 2 ≤ (H.card : ℝ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 6
    · refine ⟨∅, by simp [Finset.IsUniform], ?_, ?_⟩
      · rintro ⟨S, _, hle⟩
        simp at hle
      · simp only [Finset.card_empty, Nat.cast_zero]
        interval_cases n <;> norm_num
    · push Not at hn
      have hlt : ∀ c : Fin 6, (partSet n c).card < n := fun c =>
        lt_of_le_of_lt (card_partSet_le_div_add_one n c) (by omega)
      choose Hc hHc_unif hHc_free hHc_card using fun c : Fin 6 => ih (partSet n c).card (hlt c)
      let eqv : ∀ c : Fin 6, Fin (partSet n c).card ≃ ↥(partSet n c) :=
        fun c => (partSet n c).equivFin.symm
      let emb : ∀ c : Fin 6, Fin (partSet n c).card ↪ Fin n :=
        fun c => (eqv c).toEmbedding.trans (Function.Embedding.subtype _)
      let Hin : Fin 6 → Finset (Finset (Fin n)) :=
        fun c => (Hc c).map (Finset.mapEmbedding (emb c)).toEmbedding
      let H : Finset (Finset (Fin n)) := Htrans n ∪ Finset.univ.biUnion Hin
      have hemb_mem : ∀ (c : Fin 6) (i : Fin (partSet n c).card), emb c i ∈ partSet n c :=
        fun c i => (eqv c i).2
      have hHin_sub : ∀ (c : Fin 6) (e : Finset (Fin n)), e ∈ Hin c → e ⊆ partSet n c := by
        intro c e he
        rcases Finset.mem_map.1 he with ⟨f, _, rfl⟩
        intro v hv
        rcases Finset.mem_map.1 hv with ⟨i, _, rfl⟩
        exact hemb_mem c i
      have hHin_unif : ∀ c : Fin 6, (Hin c).IsUniform 3 := by
        intro c e he
        rcases Finset.mem_map.1 he with ⟨f, hf, rfl⟩
        simpa [Finset.mapEmbedding_apply] using hHc_unif c f hf
      have hHin_card : ∀ c : Fin 6, (Hin c).card = (Hc c).card := fun c =>
        Finset.card_map _
      have hH_unif : H.IsUniform 3 := by
        intro e he
        rcases Finset.mem_union.1 he with heT | heB
        · exact Htrans_isUniform n e heT
        · rcases Finset.mem_biUnion.1 heB with ⟨c, _, hec⟩
          exact hHin_unif c e hec
      -- Disjointness between `Hin c₁` and `Hin c₂` for `c₁ ≠ c₂`
      have hHin_disj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin 6)) : Set (Fin 6)) Hin := by
        intro c₁ _ c₂ _ hne
        dsimp [Function.onFun]
        rw [Finset.disjoint_left]
        intro e he₁ he₂
        have hcard : e.card = 3 := hHin_unif c₁ e he₁
        have hne_e : e.Nonempty := Finset.card_pos.1 (by omega)
        rcases hne_e with ⟨v, hv⟩
        have h1 : part n v = c₁ := mem_partSet.1 (hHin_sub c₁ e he₁ hv)
        have h2 : part n v = c₂ := mem_partSet.1 (hHin_sub c₂ e he₂ hv)
        exact hne (h1.symm.trans h2)
      -- Disjointness between `Htrans n` and `biUnion Hin`
      have hHtrans_disj : Disjoint (Htrans n) (Finset.univ.biUnion Hin) := by
        rw [Finset.disjoint_left]
        intro e heT heB
        rcases Finset.mem_biUnion.1 heB with ⟨c, _, hec⟩
        have hf6 : e.image (part n) ∈ F6 := (Finset.mem_filter.1 heT).2
        have hcard3 : (e.image (part n)).card = 3 := F6_isUniform _ hf6
        have hsub1 : e.image (part n) ⊆ {c} := by
          intro d hd
          rcases Finset.mem_image.1 hd with ⟨v, hv, rfl⟩
          exact Finset.mem_singleton.2 (mem_partSet.1 (hHin_sub c e hec hv))
        have hle1 : (e.image (part n)).card ≤ 1 := by
          simpa using Finset.card_le_card hsub1
        omega
      -- `K_4^-`-freeness of `H`
      have hH_free : ¬ H.ContainsSubgraph 4 3 := by
        rintro ⟨S, hS, hge3⟩
        set I : Finset (Fin 6) := S.image (part n)
        have hI_pos : 1 ≤ I.card := by
          have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
          exact Finset.card_pos.2 (hSne.image _)
        have hI_le4 : I.card ≤ 4 := (Finset.card_image_le).trans hS.le
        -- Helper: no transversal edge fits inside `S` if `I.card < 3`
        have no_trans : I.card < 3 → ∀ e ∈ Htrans n, ¬ e ⊆ S := by
          intro hlt3 e heT heS
          have hcard3 : (e.image (part n)).card = 3 :=
            F6_isUniform _ (Finset.mem_filter.1 heT).2
          have hsub : e.image (part n) ⊆ I := Finset.image_subset_image heS
          have : 3 ≤ I.card := hcard3 ▸ Finset.card_le_card hsub
          omega
        have hcard_le2 : (H.filter (· ⊆ S)).card ≤ 2 := by
          have hcases : I.card = 1 ∨ I.card = 2 ∨ I.card = 3 ∨ I.card = 4 := by omega
          rcases hcases with hI1 | hI2 | hI3 | hI4
          · -- Case `I.card = 1`: `S ⊆ partSet n c`, reduces to `hHc_free c`
            rcases Finset.card_eq_one.1 hI1 with ⟨c, hcI⟩
            have hSc : S ⊆ partSet n c := by
              intro v hv
              have hvI : part n v ∈ I := Finset.mem_image_of_mem _ hv
              rw [hcI, Finset.mem_singleton] at hvI
              exact mem_partSet.2 hvI
            have hfilt_eq : H.filter (· ⊆ S) = (Hin c).filter (· ⊆ S) := by
              ext e
              simp only [Finset.mem_filter, H, Finset.mem_union, Finset.mem_biUnion,
                Finset.mem_univ, true_and]
              constructor
              · rintro ⟨heT | ⟨c', hec'⟩, heS⟩
                · exact absurd heS (no_trans (by omega) e heT)
                · have hcard3 : e.card = 3 := hHin_unif c' e hec'
                  rcases Finset.card_pos.1 (by omega : 0 < e.card) with ⟨v, hv⟩
                  have hc1 : part n v = c' := mem_partSet.1 (hHin_sub c' e hec' hv)
                  have hc2 : part n v = c := mem_partSet.1 (hSc (heS hv))
                  have hcc : c' = c := hc1.symm.trans hc2
                  subst hcc
                  exact ⟨hec', heS⟩
              · rintro ⟨hec, heS⟩
                exact ⟨Or.inr ⟨c, hec⟩, heS⟩
            let S' : Finset (Fin (partSet n c).card) :=
              S.preimage (emb c) (emb c).injective.injOn
            have hS'_map : S'.map (emb c) = S := by
              ext v
              simp only [S', Finset.mem_map, Finset.mem_preimage]
              constructor
              · rintro ⟨i, hi, rfl⟩
                exact hi
              · intro hv
                refine ⟨(eqv c).symm ⟨v, hSc hv⟩, ?_, ?_⟩
                · have hv_eq : emb c ((eqv c).symm ⟨v, hSc hv⟩) = v := by
                    simp [emb]
                  simpa [hv_eq] using hv
                · simp [emb]
            have hS'_card : S'.card = 4 := by
              rw [← Finset.card_map (emb c), hS'_map, hS]
            have hcount_le : ((Hin c).filter (· ⊆ S)).card ≤ ((Hc c).filter (· ⊆ S')).card := by
              refine Finset.card_le_card_of_injOn
                (fun e => e.preimage (emb c) (emb c).injective.injOn) ?_ ?_
              · intro e he
                rcases Finset.mem_filter.1 (Finset.mem_coe.1 he) with ⟨hec, heS⟩
                rcases Finset.mem_map.1 hec with ⟨f, hf, rfl⟩
                dsimp only
                have hpre :
                    ((Finset.mapEmbedding (emb c)).toEmbedding f).preimage (emb c)
                      (emb c).injective.injOn = f := by
                  ext i
                  simp [Finset.mapEmbedding_apply]
                rw [hpre]
                refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hf, ?_⟩)
                intro i hi
                have hmemS : emb c i ∈ S := heS (by simp [Finset.mapEmbedding_apply, hi])
                exact Finset.mem_preimage.2 hmemS
              · intro e₁ he₁ e₂ he₂ heq
                rcases Finset.mem_filter.1 (Finset.mem_coe.1 he₁) with ⟨he₁c, _⟩
                rcases Finset.mem_filter.1 (Finset.mem_coe.1 he₂) with ⟨he₂c, _⟩
                rcases Finset.mem_map.1 he₁c with ⟨f₁, _, rfl⟩
                rcases Finset.mem_map.1 he₂c with ⟨f₂, _, rfl⟩
                dsimp only at heq
                have hpre : ∀ f : Finset (Fin (partSet n c).card),
                    ((Finset.mapEmbedding (emb c)).toEmbedding f).preimage (emb c)
                      (emb c).injective.injOn = f := by
                  intro f; ext i; simp [Finset.mapEmbedding_apply]
                rw [hpre, hpre] at heq
                rw [heq]
            have hfree_c : ((Hc c).filter (· ⊆ S')).card < 3 := by
              by_contra hcon
              push Not at hcon
              exact hHc_free c ⟨S', hS'_card, hcon⟩
            rw [hfilt_eq]
            omega
          · -- Case `I.card = 2`: at most 1 edge in `H` lies inside `S`
            by_cases hne : (H.filter (· ⊆ S)).Nonempty
            · rcases hne with ⟨e₀, he₀⟩
              rcases Finset.mem_filter.1 he₀ with ⟨he₀H, he₀S⟩
              have he₀B : e₀ ∈ Finset.univ.biUnion Hin := by
                rcases Finset.mem_union.1 he₀H with heT | heB
                · exact absurd he₀S (no_trans (by omega) e₀ heT)
                · exact heB
              rcases Finset.mem_biUnion.1 he₀B with ⟨c₀, _, he₀c⟩
              have hsub0 : e₀ ⊆ S ∩ partSet n c₀ :=
                Finset.subset_inter he₀S (hHin_sub c₀ e₀ he₀c)
              have hcard0_ge : 3 ≤ (S ∩ partSet n c₀).card :=
                (hHin_unif c₀ e₀ he₀c) ▸ Finset.card_le_card hsub0
              have hcard0_lt4 : (S ∩ partSet n c₀).card < 4 := by
                by_contra hge4
                push Not at hge4
                have heqS : S ∩ partSet n c₀ = S :=
                  Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
                have hSc : S ⊆ partSet n c₀ := by
                  rw [← heqS]; exact Finset.inter_subset_right
                have hIsub : I ⊆ {c₀} := by
                  intro d hd
                  rcases Finset.mem_image.1 hd with ⟨v, hv, rfl⟩
                  exact Finset.mem_singleton.2 (mem_partSet.1 (hSc hv))
                have : I.card ≤ 1 := by simpa using Finset.card_le_card hIsub
                omega
              have hcard0_eq : (S ∩ partSet n c₀).card = 3 := by omega
              have hsub_sing : H.filter (· ⊆ S) ⊆ {S ∩ partSet n c₀} := by
                intro e he
                rcases Finset.mem_filter.1 he with ⟨heH, heS⟩
                have heB : e ∈ Finset.univ.biUnion Hin := by
                  rcases Finset.mem_union.1 heH with heT | heB
                  · exact absurd heS (no_trans (by omega) e heT)
                  · exact heB
                rcases Finset.mem_biUnion.1 heB with ⟨c, _, hec⟩
                have hsub : e ⊆ S ∩ partSet n c :=
                  Finset.subset_inter heS (hHin_sub c e hec)
                have hcard_ge : 3 ≤ (S ∩ partSet n c).card :=
                  (hHin_unif c e hec) ▸ Finset.card_le_card hsub
                have hcc : c = c₀ := by
                  by_contra hne_c
                  have hdisj : Disjoint (S ∩ partSet n c) (S ∩ partSet n c₀) := by
                    rw [Finset.disjoint_left]
                    intro v hv1 hv2
                    have hc1 : part n v = c :=
                      mem_partSet.1 (Finset.mem_inter.1 hv1).2
                    have hc2 : part n v = c₀ :=
                      mem_partSet.1 (Finset.mem_inter.1 hv2).2
                    exact hne_c (hc1.symm.trans hc2)
                  have hunion_sub : (S ∩ partSet n c) ∪ (S ∩ partSet n c₀) ⊆ S :=
                    Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
                  have hunion_card :
                      ((S ∩ partSet n c) ∪ (S ∩ partSet n c₀)).card ≤ 4 :=
                    hS ▸ Finset.card_le_card hunion_sub
                  rw [Finset.card_union_of_disjoint hdisj] at hunion_card
                  omega
                subst hcc
                have he_eq : e = S ∩ partSet n c :=
                  Finset.eq_of_subset_of_card_le hsub (by rw [hHin_unif c e hec, hcard0_eq])
                exact Finset.mem_singleton.2 he_eq
              have : (H.filter (· ⊆ S)).card ≤ 1 := by
                simpa using Finset.card_le_card hsub_sing
              omega
            · rw [Finset.not_nonempty_iff_eq_empty.1 hne]
              simp
          · -- Case `I.card = 3`: no `Hin` edges fit; `part n` collides on two vertices `x, y ∈ S`
            have hnot_inj : ¬ Set.InjOn (part n) (S : Set (Fin n)) := by
              intro hinj
              have : I.card = S.card := Finset.card_image_of_injOn hinj
              omega
            unfold Set.InjOn at hnot_inj
            push Not at hnot_inj
            rcases hnot_inj with ⟨x, hxS, y, hyS, hpxy, hxy⟩
            have hxS' : x ∈ S := Finset.mem_coe.1 hxS
            have hyS' : y ∈ S := Finset.mem_coe.1 hyS
            have hsub_pair : H.filter (· ⊆ S) ⊆ {S.erase x, S.erase y} := by
              intro e he
              rcases Finset.mem_filter.1 he with ⟨heH, heS⟩
              have heT : e ∈ Htrans n := by
                rcases Finset.mem_union.1 heH with heT | heB
                · exact heT
                · exfalso
                  rcases Finset.mem_biUnion.1 heB with ⟨c, _, hec⟩
                  have hsubc : e ⊆ S ∩ partSet n c :=
                    Finset.subset_inter heS (hHin_sub c e hec)
                  have hcardc : 3 ≤ (S ∩ partSet n c).card :=
                    (hHin_unif c e hec) ▸ Finset.card_le_card hsubc
                  have hTcard : (S \ (S ∩ partSet n c)).card ≤ 1 := by
                    rw [Finset.card_sdiff_of_subset Finset.inter_subset_left, hS]
                    omega
                  have hcI : c ∈ I := by
                    rcases Finset.card_pos.1 (by omega : 0 < (S ∩ partSet n c).card) with ⟨v, hv⟩
                    exact Finset.mem_image.2
                      ⟨v, (Finset.mem_inter.1 hv).1, mem_partSet.1 (Finset.mem_inter.1 hv).2⟩
                  have hIer_sub : I.erase c ⊆ (S \ (S ∩ partSet n c)).image (part n) := by
                    intro d hd
                    rcases Finset.mem_erase.1 hd with ⟨hdc, hdI⟩
                    rcases Finset.mem_image.1 hdI with ⟨v, hvS, rfl⟩
                    refine Finset.mem_image_of_mem _ (Finset.mem_sdiff.2 ⟨hvS, ?_⟩)
                    intro hvint
                    exact hdc (mem_partSet.1 (Finset.mem_inter.1 hvint).2)
                  have hle1 : (I.erase c).card ≤ 1 :=
                    (Finset.card_le_card hIer_sub).trans (Finset.card_image_le.trans hTcard)
                  rw [Finset.card_erase_of_mem hcI, hI3] at hle1
                  omega
              have he_card : e.card = 3 := Htrans_isUniform n e heT
              have he_img_card : (e.image (part n)).card = 3 :=
                F6_isUniform _ (Finset.mem_filter.1 heT).2
              have he_inj : Set.InjOn (part n) (e : Set (Fin n)) :=
                Finset.injOn_of_card_image_eq (he_img_card.trans he_card.symm)
              have hnotboth : ¬ (x ∈ e ∧ y ∈ e) := by
                rintro ⟨hxe, hye⟩
                exact hxy (he_inj hxe hye hpxy)
              by_cases hxe : x ∈ e
              · have hye : y ∉ e := fun hye => hnotboth ⟨hxe, hye⟩
                have hsub : e ⊆ S.erase y := Finset.subset_erase.2 ⟨heS, hye⟩
                have heq : e = S.erase y :=
                  Finset.eq_of_subset_of_card_le hsub
                    (by rw [Finset.card_erase_of_mem hyS', hS, he_card])
                simp [heq]
              · have hsub : e ⊆ S.erase x := Finset.subset_erase.2 ⟨heS, hxe⟩
                have heq : e = S.erase x :=
                  Finset.eq_of_subset_of_card_le hsub
                    (by rw [Finset.card_erase_of_mem hxS', hS, he_card])
                simp [heq]
            exact (Finset.card_le_card hsub_pair).trans Finset.card_le_two
          · -- Case `I.card = 4`: `part n` is injective on `S`, inject into `F6`
            have hS_inj : Set.InjOn (part n) (S : Set (Fin n)) :=
              Finset.injOn_of_card_image_eq (hI4.trans hS.symm)
            have hle_F6 : (H.filter (· ⊆ S)).card ≤ (F6.filter (· ⊆ I)).card := by
              refine Finset.card_le_card_of_injOn (fun e => e.image (part n)) ?_ ?_
              · intro e he
                rcases Finset.mem_filter.1 (Finset.mem_coe.1 he) with ⟨heH, heS⟩
                have heT : e ∈ Htrans n := by
                  rcases Finset.mem_union.1 heH with heT | heB
                  · exact heT
                  · exfalso
                    rcases Finset.mem_biUnion.1 heB with ⟨c, _, hec⟩
                    have hcard3 : e.card = 3 := hHin_unif c e hec
                    rcases Finset.one_lt_card.1 (by omega : 1 < e.card) with ⟨x, hxe, y, hye, hxy⟩
                    have hx : part n x = c := mem_partSet.1 (hHin_sub c e hec hxe)
                    have hy : part n y = c := mem_partSet.1 (hHin_sub c e hec hye)
                    exact hxy (hS_inj (heS hxe) (heS hye) (hx.trans hy.symm))
                exact Finset.mem_coe.2 (Finset.mem_filter.2
                  ⟨(Finset.mem_filter.1 heT).2, Finset.image_subset_image heS⟩)
              · intro e₁ he₁ e₂ he₂ himg
                dsimp only at himg
                have he₁S : e₁ ⊆ S := (Finset.mem_filter.1 (Finset.mem_coe.1 he₁)).2
                have he₂S : e₂ ⊆ S := (Finset.mem_filter.1 (Finset.mem_coe.1 he₂)).2
                ext v
                constructor
                · intro hv1
                  have hmem : part n v ∈ e₂.image (part n) := by
                    rw [← himg]
                    exact Finset.mem_image_of_mem _ hv1
                  rcases Finset.mem_image.1 hmem with ⟨w, hw2, hpw⟩
                  have hvw : w = v := hS_inj (he₂S hw2) (he₁S hv1) hpw
                  exact hvw ▸ hw2
                · intro hv2
                  have hmem : part n v ∈ e₁.image (part n) := by
                    rw [himg]
                    exact Finset.mem_image_of_mem _ hv2
                  rcases Finset.mem_image.1 hmem with ⟨w, hw1, hpw⟩
                  have hvw : w = v := hS_inj (he₁S hw1) (he₂S hv2) hpw
                  exact hvw ▸ hw1
            exact hle_F6.trans (F6_card_filter_le_two I hI4)
        omega
      -- Cardinality lower bound for `H`
      have hH_card_eq : H.card = (Htrans n).card + ∑ c : Fin 6, (Hc c).card := by
        rw [Finset.card_union_of_disjoint hHtrans_disj,
          Finset.card_biUnion (fun c₁ hc₁ c₂ hc₂ hne => hHin_disj hc₁ hc₂ hne)]
        congr 1
        refine Finset.sum_congr rfl fun c _ => hHin_card c
      set q : ℕ := n / 6
      have htrans_lb : (10 : ℝ) * (q : ℝ) ^ 3 ≤ ((Htrans n).card : ℝ) := by
        exact_mod_cast card_Htrans_ge n
      have hsum_lb :
          (6 : ℝ) * ((q : ℝ) ^ 3 / 21 - 10 * ((q : ℝ) + 1) ^ 2) ≤
            ∑ c : Fin 6, ((Hc c).card : ℝ) := by
        have hterm : ∀ c : Fin 6,
            (q : ℝ) ^ 3 / 21 - 10 * ((q : ℝ) + 1) ^ 2 ≤ ((Hc c).card : ℝ) := by
          intro c
          have hlo : (q : ℝ) ≤ ((partSet n c).card : ℝ) := by
            exact_mod_cast div_le_card_partSet n c
          have hhi : ((partSet n c).card : ℝ) ≤ (q : ℝ) + 1 := by
            exact_mod_cast card_partSet_le_div_add_one n c
          have hpow3 : (q : ℝ) ^ 3 ≤ ((partSet n c).card : ℝ) ^ 3 := by gcongr
          have hpow2 : ((partSet n c).card : ℝ) ^ 2 ≤ ((q : ℝ) + 1) ^ 2 := by gcongr
          linarith [hHc_card c]
        calc (6 : ℝ) * ((q : ℝ) ^ 3 / 21 - 10 * ((q : ℝ) + 1) ^ 2)
            = ∑ _c : Fin 6, ((q : ℝ) ^ 3 / 21 - 10 * ((q : ℝ) + 1) ^ 2) := by
              simp; ring
          _ ≤ ∑ c : Fin 6, ((Hc c).card : ℝ) := Finset.sum_le_sum fun c _ => hterm c
      have hH_card_real : (H.card : ℝ) = ((Htrans n).card : ℝ) + ∑ c : Fin 6, ((Hc c).card : ℝ) := by
        exact_mod_cast hH_card_eq
      have hn_le : (n : ℝ) ≤ 6 * (q : ℝ) + 5 := by
        have : n ≤ 6 * q + 5 := by omega
        exact_mod_cast this
      have hn_ge : 6 * (q : ℝ) ≤ (n : ℝ) := by
        have : 6 * q ≤ n := by omega
        exact_mod_cast this
      have hn3 : (n : ℝ) ^ 3 ≤ (6 * (q : ℝ) + 5) ^ 3 := by gcongr
      have hn2 : (6 * (q : ℝ)) ^ 2 ≤ (n : ℝ) ^ 2 := by gcongr
      have hq1 : (0 : ℝ) ≤ (q : ℝ) - 1 := by
        have : 1 ≤ q := by omega
        have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast this
        linarith
      have hdiff :
          ((10 : ℝ) * (q : ℝ) ^ 3 + 6 * ((q : ℝ) ^ 3 / 21 - 10 * ((q : ℝ) + 1) ^ 2)) -
            ((6 * (q : ℝ) + 5) ^ 3 / 21 - 10 * (6 * (q : ℝ)) ^ 2) =
            (5760 * ((q : ℝ) - 1) ^ 2 + 8550 * ((q : ℝ) - 1) + 1405) / 21 := by
        ring
      have hpos : (0 : ℝ) ≤ (5760 * ((q : ℝ) - 1) ^ 2 + 8550 * ((q : ℝ) - 1) + 1405) / 21 := by
        positivity
      refine ⟨H, hH_unif, hH_free, ?_⟩
      linarith

private lemma six_mul_choose_three (n : ℕ) :
    6 * n.choose 3 = n * (n - 1) * (n - 2) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose n 3
  simp [Nat.descFactorial_succ, Nat.factorial] at h
  linarith

theorem erdos_794.variants.frankl_furedi (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ H : Finset (Finset (Fin n)), H.IsUniform 3 ∧
      ¬ H.ContainsSubgraph 4 3 ∧ (2 / 7 - ε) * (n.choose 3 : ℝ) ≤ (H.card : ℝ) := by
  rw [Filter.eventually_atTop]
  refine ⟨max 6 ⌈120 / ε⌉₊, fun n hn => ?_⟩
  have hn6 : 6 ≤ n := le_of_max_le_left hn
  have hnceil : ⌈120 / ε⌉₊ ≤ n := le_of_max_le_right hn
  obtain ⟨H, hH_unif, hH_free, hH_card⟩ := exists_ff_hypergraph n
  refine ⟨H, hH_unif, hH_free, ?_⟩
  have hn_cast : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn6
  have hchoose_eq : (6 : ℝ) * (n.choose 3 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
    have hnat : (6 * n.choose 3 : ℕ) = n * (n - 1) * (n - 2) := six_mul_choose_three n
    have hreal : ((6 * n.choose 3 : ℕ) : ℝ) = ((n * (n - 1) * (n - 2) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n)] at hreal
    exact hreal
  have hchoose_ub : (n.choose 3 : ℝ) ≤ (n : ℝ) ^ 3 / 6 := by
    have hprod : (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) ≤ (n : ℝ) ^ 3 := by
      have h1 : (n : ℝ) - 1 ≤ (n : ℝ) := by linarith
      have h2 : (n : ℝ) - 2 ≤ (n : ℝ) := by linarith
      have h3 : (0 : ℝ) ≤ (n : ℝ) - 1 := by linarith
      have h4 : (0 : ℝ) ≤ (n : ℝ) - 2 := by linarith
      calc (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)
          ≤ (n : ℝ) * (n : ℝ) * (n : ℝ) := by gcongr
        _ = (n : ℝ) ^ 3 := by ring
    linarith
  have hchoose_lb : (n : ℝ) ^ 3 / 12 ≤ (n.choose 3 : ℝ) := by
    have hquad : (n : ℝ) ^ 2 / 2 ≤ ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
      have hdiff : ((n : ℝ) - 1) * ((n : ℝ) - 2) - (n : ℝ) ^ 2 / 2 =
          ((n : ℝ) * ((n : ℝ) - 6) + 4) / 2 := by ring
      have hnn : (0 : ℝ) ≤ ((n : ℝ) * ((n : ℝ) - 6) + 4) / 2 := by
        have : (0 : ℝ) ≤ (n : ℝ) - 6 := by linarith
        positivity
      linarith
    have hmul : (n : ℝ) ^ 3 / 2 ≤ (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
      calc (n : ℝ) ^ 3 / 2 = (n : ℝ) * ((n : ℝ) ^ 2 / 2) := by ring
        _ ≤ (n : ℝ) * (((n : ℝ) - 1) * ((n : ℝ) - 2)) := by gcongr
        _ = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by ring
    linarith
  have h120 : 120 / ε ≤ (n : ℝ) :=
    (Nat.le_ceil (120 / ε)).trans (by exact_mod_cast hnceil)
  have heps_n : (120 : ℝ) ≤ ε * (n : ℝ) := by
    have := (div_le_iff₀ hε).1 h120
    linarith
  have heps_choose : 10 * (n : ℝ) ^ 2 ≤ ε * (n.choose 3 : ℝ) := by
    calc 10 * (n : ℝ) ^ 2 = 120 * ((n : ℝ) ^ 2 / 12) := by ring
      _ ≤ (ε * (n : ℝ)) * ((n : ℝ) ^ 2 / 12) := by gcongr
      _ = ε * ((n : ℝ) ^ 3 / 12) := by ring
      _ ≤ ε * (n.choose 3 : ℝ) := by gcongr
  linarith

end Erdos794
