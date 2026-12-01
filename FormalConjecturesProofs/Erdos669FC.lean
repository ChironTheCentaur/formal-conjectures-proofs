module

public import Mathlib
public import FormalConjecturesProofs.Geometry2dDefs


@[expose] public section

open scoped EuclideanGeometry

namespace EuclideanGeometry

noncomputable def linesWithPointsFor (k : ℕ) (S : Set ℝ²) : Set (AffineSubspace ℝ ℝ²) :=
  let determined_lines := { affineSpan ℝ {p, q} | (p ∈ S) (q ∈ S) (_ : p ≠ q) }
  { L ∈ determined_lines | (↑L ∩ S).ncard = k }

end EuclideanGeometry

open Filter
open scoped Topology EuclideanGeometry

namespace Erdos669

noncomputable def linesWithAtLeastPointsFor (k : ℕ) (S : Set ℝ²) : Set (AffineSubspace ℝ ℝ²) :=
  let determined_lines := { affineSpan ℝ {p, q} | (p ∈ S) (q ∈ S) (_ : p ≠ q) }
  { L ∈ determined_lines | k ≤ (↑L ∩ S).ncard }

noncomputable def lineCountsAtLeast (k n : ℕ) : Set ℕ :=
  {m | ∃ S : Finset ℝ², S.card = n ∧ (linesWithAtLeastPointsFor k (S : Set ℝ²)).ncard = m}

noncomputable def lineCountsExactly (k n : ℕ) : Set ℕ :=
  {m | ∃ S : Finset ℝ², S.card = n ∧
    (EuclideanGeometry.linesWithPointsFor k (S : Set ℝ²)).ncard = m}

noncomputable def maxLinesAtLeast (k n : ℕ) : ℕ :=
  sSup (lineCountsAtLeast k n)

noncomputable def maxLinesExactly (k n : ℕ) : ℕ :=
  sSup (lineCountsExactly k n)

private lemma mem_affineSpan_pair_iff (a b x : ℝ²) :
    x ∈ affineSpan ℝ ({a, b} : Set ℝ²) ↔ ∃ r : ℝ, r • (a - b) = x - a := by
  have ha : a ∈ affineSpan ℝ ({a, b} : Set ℝ²) := subset_affineSpan ℝ _ (by simp)
  rw [← AffineSubspace.vsub_right_mem_direction_iff_mem ha, direction_affineSpan,
    vectorSpan_pair ℝ a b, Submodule.mem_span_singleton, vsub_eq_sub, vsub_eq_sub]

private lemma affineSpan_pair_eq_of_mem {a b p q : ℝ²} (hpq : p ≠ q)
    (hp : p ∈ affineSpan ℝ ({a, b} : Set ℝ²)) (hq : q ∈ affineSpan ℝ ({a, b} : Set ℝ²)) :
    affineSpan ℝ ({p, q} : Set ℝ²) = affineSpan ℝ ({a, b} : Set ℝ²) := by
  apply le_antisymm
  · rw [affineSpan_le]
    intro x hx
    rcases hx with rfl | rfl
    · exact hp
    · exact hq
  · rw [affineSpan_le]
    rcases (mem_affineSpan_pair_iff a b p).mp hp with ⟨s, hs⟩
    rcases (mem_affineSpan_pair_iff a b q).mp hq with ⟨t, ht⟩
    have hpq_eq : p - q = (s - t) • (a - b) := by
      rw [sub_smul, hs, ht]
      abel
    have hst : s - t ≠ 0 := by
      intro h0
      apply hpq
      have hsub : p - q = 0 := by rw [hpq_eq, h0, zero_smul]
      exact sub_eq_zero.mp hsub
    intro x hx
    rcases hx with rfl | rfl
    · rw [SetLike.mem_coe, mem_affineSpan_pair_iff]
      refine ⟨-s / (s - t), ?_⟩
      rw [hpq_eq, smul_smul, div_mul_cancel₀ _ hst, neg_smul, hs]
      abel
    · rw [SetLike.mem_coe, mem_affineSpan_pair_iff]
      refine ⟨-(1 + s) / (s - t), ?_⟩
      rw [hpq_eq, smul_smul, div_mul_cancel₀ _ hst, neg_smul, add_smul, one_smul, hs]
      abel

private lemma determined_lines_finite (S : Finset ℝ²) :
    ({ affineSpan ℝ ({p, q} : Set ℝ²) |
      (p ∈ (S : Set ℝ²)) (q ∈ (S : Set ℝ²)) (_ : p ≠ q) }).Finite := by
  have hsub :
      { affineSpan ℝ ({p, q} : Set ℝ²) |
        (p ∈ (S : Set ℝ²)) (q ∈ (S : Set ℝ²)) (_ : p ≠ q) } ⊆
      (fun pq : ℝ² × ℝ² => affineSpan ℝ ({pq.1, pq.2} : Set ℝ²)) ''
        ((S : Set ℝ²) ×ˢ (S : Set ℝ²)) := by
    rintro _ ⟨p, hp, q, hq, -, rfl⟩
    exact ⟨(p, q), ⟨hp, hq⟩, rfl⟩
  exact ((S.finite_toSet.prod S.finite_toSet).image _).subset hsub

private lemma linesWithAtLeastPointsFor_finite (k : ℕ) (S : Finset ℝ²) :
    (linesWithAtLeastPointsFor k (S : Set ℝ²)).Finite :=
  (determined_lines_finite S).subset (fun _ hL => hL.1)

private lemma linesWithPointsFor_finite (k : ℕ) (S : Finset ℝ²) :
    (EuclideanGeometry.linesWithPointsFor k (S : Set ℝ²)).Finite :=
  (determined_lines_finite S).subset (fun _ hL => hL.1)

private lemma card_linesWithAtLeastPointsFor_mul_le (k : ℕ) (S : Finset ℝ²) :
    (linesWithAtLeastPointsFor k (S : Set ℝ²)).ncard * k.choose 2 ≤ S.card.choose 2 := by
  classical
  have hfin := linesWithAtLeastPointsFor_finite k S
  set ℒ := hfin.toFinset
  have hncard : (linesWithAtLeastPointsFor k (S : Set ℝ²)).ncard = ℒ.card := by
    rw [← hfin.coe_toFinset, Set.ncard_coe_finset]
  rw [hncard]
  let P : AffineSubspace ℝ ℝ² → Finset (Finset ℝ²) :=
    fun L => (S.filter (fun x => x ∈ (L : Set ℝ²))).powersetCard 2
  have hcard_ge : ∀ L ∈ ℒ, k.choose 2 ≤ (P L).card := by
    intro L hL
    have hL' : L ∈ linesWithAtLeastPointsFor k (S : Set ℝ²) := hfin.mem_toFinset.mp hL
    have hkL : k ≤ ((L : Set ℝ²) ∩ (S : Set ℝ²)).ncard := hL'.2
    have hset : (↑(S.filter (fun x => x ∈ (L : Set ℝ²))) : Set ℝ²) =
        (L : Set ℝ²) ∩ (S : Set ℝ²) := by
      ext x
      simp [and_comm]
    have hcard_eq : (S.filter (fun x => x ∈ (L : Set ℝ²))).card =
        ((L : Set ℝ²) ∩ (S : Set ℝ²)).ncard := by
      rw [← hset, Set.ncard_coe_finset]
    rw [Finset.card_powersetCard, hcard_eq]
    exact Nat.choose_le_choose 2 hkL
  have hdisj : (ℒ : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint P := by
    intro L₁ hL₁ L₂ hL₂ hne
    change Disjoint (P L₁) (P L₂)
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    have he_card : e.card = 2 := (Finset.mem_powersetCard.mp he₁).2
    rcases Finset.card_eq_two.mp he_card with ⟨p, q, hpq, rfl⟩
    have hp₁ : p ∈ (L₁ : Set ℝ²) :=
      (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp he₁).1 (by simp))).2
    have hq₁ : q ∈ (L₁ : Set ℝ²) :=
      (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp he₁).1 (by simp))).2
    have hp₂ : p ∈ (L₂ : Set ℝ²) :=
      (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp he₂).1 (by simp))).2
    have hq₂ : q ∈ (L₂ : Set ℝ²) :=
      (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp he₂).1 (by simp))).2
    rcases (hfin.mem_toFinset.mp hL₁).1 with ⟨a₁, -, b₁, -, -, rfl⟩
    rcases (hfin.mem_toFinset.mp hL₂).1 with ⟨a₂, -, b₂, -, -, rfl⟩
    have h1 := affineSpan_pair_eq_of_mem hpq hp₁ hq₁
    have h2 := affineSpan_pair_eq_of_mem hpq hp₂ hq₂
    exact hne (h1.symm.trans h2)
  have hsub : ℒ.biUnion P ⊆ S.powersetCard 2 := by
    intro e he
    rcases Finset.mem_biUnion.mp he with ⟨L, -, heL⟩
    exact Finset.powersetCard_mono (Finset.filter_subset _ _) heL
  calc
    ℒ.card * k.choose 2 = ∑ _L ∈ ℒ, k.choose 2 := by simp
    _ ≤ ∑ L ∈ ℒ, (P L).card := Finset.sum_le_sum hcard_ge
    _ = (ℒ.biUnion P).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (S.powersetCard 2).card := Finset.card_le_card hsub
    _ = S.card.choose 2 := Finset.card_powersetCard 2 S

private noncomputable def parabolaPt (i : ℕ) : ℝ² :=
  WithLp.toLp 2 ![(i : ℝ), (i : ℝ) ^ 2]

private lemma parabolaPt_injective : Function.Injective parabolaPt := by
  intro i j h
  have h0 : parabolaPt i 0 = parabolaPt j 0 := congrArg (fun v : ℝ² => v 0) h
  have h0' : (i : ℝ) = (j : ℝ) := by simpa [parabolaPt] using h0
  exact Nat.cast_injective h0'

private lemma parabolaPt_not_collinear (a b c : ℕ)
    (hc : parabolaPt c ∈ affineSpan ℝ ({parabolaPt a, parabolaPt b} : Set ℝ²)) :
    c = a ∨ c = b := by
  rcases (mem_affineSpan_pair_iff _ _ _).mp hc with ⟨r, hr⟩
  have h0 : r * ((a : ℝ) - (b : ℝ)) = (c : ℝ) - (a : ℝ) := by
    have := congrArg (fun v : ℝ² => v 0) hr
    simpa [parabolaPt] using this
  have h1 : r * ((a : ℝ) ^ 2 - (b : ℝ) ^ 2) = (c : ℝ) ^ 2 - (a : ℝ) ^ 2 := by
    have := congrArg (fun v : ℝ² => v 1) hr
    simpa [parabolaPt] using this
  have hmul : ((c : ℝ) - (a : ℝ)) * ((c : ℝ) - (b : ℝ)) = 0 := by
    linear_combination -h1 + ((a : ℝ) + (b : ℝ)) * h0
  rcases mul_eq_zero.mp hmul with hca | hcb
  · left; exact Nat.cast_injective (sub_eq_zero.mp hca)
  · right; exact Nat.cast_injective (sub_eq_zero.mp hcb)

private lemma maxLinesAtLeast_le_div (k n : ℕ) (hk : 2 ≤ k) :
    maxLinesAtLeast k n ≤ n.choose 2 / k.choose 2 := by
  have hkpos : 0 < k.choose 2 := by
    have : 1 ≤ k.choose 2 := by simpa using Nat.choose_le_choose 2 hk
    omega
  have hne : (lineCountsAtLeast k n).Nonempty := by
    let S : Finset ℝ² := (Finset.range n).image parabolaPt
    refine ⟨(linesWithAtLeastPointsFor k (S : Set ℝ²)).ncard, S, ?_, rfl⟩
    rw [Finset.card_image_of_injective _ parabolaPt_injective, Finset.card_range]
  unfold maxLinesAtLeast
  refine csSup_le hne ?_
  rintro m ⟨S, hS, rfl⟩
  rw [Nat.le_div_iff_mul_le hkpos]
  simpa [hS] using card_linesWithAtLeastPointsFor_mul_le k S

theorem erdos_669.variants.upper_bound (k n : ℕ) (hk : 2 ≤ k) :
    (maxLinesAtLeast k n : ℝ) ≤ (n.choose 2 : ℝ) / (k.choose 2 : ℝ) := by
  have hkpos_nat : 0 < k.choose 2 := by
    have : 1 ≤ k.choose 2 := by simpa using Nat.choose_le_choose 2 hk
    omega
  have hkpos : (0 : ℝ) < (k.choose 2 : ℝ) := by exact_mod_cast hkpos_nat
  rw [le_div_iff₀ hkpos]
  have hnat : maxLinesAtLeast k n * k.choose 2 ≤ n.choose 2 :=
    (Nat.le_div_iff_mul_le hkpos_nat).mp (maxLinesAtLeast_le_div k n hk)
  exact_mod_cast hnat

theorem erdos_669.variants.k_two (n : ℕ) :
    maxLinesExactly 2 n = n.choose 2 ∧ maxLinesAtLeast 2 n = n.choose 2 := by
  classical
  have h_le_atLeast : maxLinesAtLeast 2 n ≤ n.choose 2 := by
    simpa using maxLinesAtLeast_le_div 2 n le_rfl
  have h_bdd_atLeast : BddAbove (lineCountsAtLeast 2 n) := by
    refine ⟨n.choose 2, ?_⟩
    rintro m ⟨S, hS, rfl⟩
    simpa [hS] using card_linesWithAtLeastPointsFor_mul_le 2 S
  have h_bdd_exactly : BddAbove (lineCountsExactly 2 n) := by
    refine ⟨n.choose 2, ?_⟩
    rintro m ⟨S, hS, rfl⟩
    have hsub : EuclideanGeometry.linesWithPointsFor 2 (S : Set ℝ²) ⊆
        linesWithAtLeastPointsFor 2 (S : Set ℝ²) := fun L hL => ⟨hL.1, hL.2.ge⟩
    calc
      (EuclideanGeometry.linesWithPointsFor 2 (S : Set ℝ²)).ncard
          ≤ (linesWithAtLeastPointsFor 2 (S : Set ℝ²)).ncard :=
        Set.ncard_le_ncard hsub (linesWithAtLeastPointsFor_finite 2 S)
      _ ≤ n.choose 2 := by simpa [hS] using card_linesWithAtLeastPointsFor_mul_le 2 S
  have h_le_exactly : maxLinesExactly 2 n ≤ n.choose 2 := by
    have hne : (lineCountsExactly 2 n).Nonempty := by
      let S₀ : Finset ℝ² := (Finset.range n).image parabolaPt
      refine ⟨(EuclideanGeometry.linesWithPointsFor 2 (S₀ : Set ℝ²)).ncard, S₀, ?_, rfl⟩
      rw [Finset.card_image_of_injective _ parabolaPt_injective, Finset.card_range]
    unfold maxLinesExactly
    refine csSup_le hne ?_
    rintro m ⟨S, hS, rfl⟩
    have hsub : EuclideanGeometry.linesWithPointsFor 2 (S : Set ℝ²) ⊆
        linesWithAtLeastPointsFor 2 (S : Set ℝ²) := fun L hL => ⟨hL.1, hL.2.ge⟩
    calc
      (EuclideanGeometry.linesWithPointsFor 2 (S : Set ℝ²)).ncard
          ≤ (linesWithAtLeastPointsFor 2 (S : Set ℝ²)).ncard :=
        Set.ncard_le_ncard hsub (linesWithAtLeastPointsFor_finite 2 S)
      _ ≤ n.choose 2 := by simpa [hS] using card_linesWithAtLeastPointsFor_mul_le 2 S
  -- Construct n points on the parabola in general position
  let S : Finset ℝ² := (Finset.range n).image parabolaPt
  have hS_card : S.card = n := by
    rw [Finset.card_image_of_injective _ parabolaPt_injective, Finset.card_range]
  let f : Finset ℝ² → AffineSubspace ℝ ℝ² := fun e => affineSpan ℝ (e : Set ℝ²)
  have hf_inter : ∀ e ∈ S.powersetCard 2, ((f e : Set ℝ²) ∩ (S : Set ℝ²)) = (e : Set ℝ²) := by
    intro e he
    rcases Finset.mem_powersetCard.mp he with ⟨heS, he_card⟩
    rcases Finset.card_eq_two.mp he_card with ⟨p, q, hpq, rfl⟩
    have hpS : p ∈ S := heS (by simp)
    have hqS : q ∈ S := heS (by simp)
    rcases Finset.mem_image.mp hpS with ⟨a, -, rfl⟩
    rcases Finset.mem_image.mp hqS with ⟨b, -, rfl⟩
    ext x
    constructor
    · rintro ⟨hxL, hxS⟩
      rcases Finset.mem_image.mp hxS with ⟨c, -, rfl⟩
      have hcab : c = a ∨ c = b := by
        apply parabolaPt_not_collinear a b c
        simpa [f] using hxL
      rcases hcab with rfl | rfl <;> simp
    · intro hxe
      have hxe' : x ∈ ({parabolaPt a, parabolaPt b} : Set ℝ²) := by simpa using hxe
      exact ⟨subset_affineSpan ℝ _ (by simpa [f] using hxe'), heS (by simpa using hxe)⟩
  have hf_mem_ex : ∀ e ∈ S.powersetCard 2,
      f e ∈ EuclideanGeometry.linesWithPointsFor 2 (S : Set ℝ²) := by
    intro e he
    rcases Finset.mem_powersetCard.mp he with ⟨heS, he_card⟩
    rcases Finset.card_eq_two.mp he_card with ⟨p, q, hpq, rfl⟩
    refine ⟨⟨p, heS (by simp), q, heS (by simp), hpq, ?_⟩, ?_⟩
    · simp [f]
    · rw [hf_inter _ he, Set.ncard_coe_finset, he_card]
  have hf_inj : Set.InjOn f (S.powersetCard 2 : Set (Finset ℝ²)) := by
    intro e₁ he₁ e₂ he₂ hfeq
    have hcoe : (e₁ : Set ℝ²) = (e₂ : Set ℝ²) := by
      rw [← hf_inter e₁ he₁, ← hf_inter e₂ he₂, hfeq]
    exact Finset.coe_injective hcoe
  have hfin_ex := linesWithPointsFor_finite 2 S
  have hfin_ge := linesWithAtLeastPointsFor_finite 2 S
  have h_sub_ex : (S.powersetCard 2).image f ⊆ hfin_ex.toFinset := by
    intro L hL
    rcases Finset.mem_image.mp hL with ⟨e, he, rfl⟩
    exact hfin_ex.mem_toFinset.mpr (hf_mem_ex e he)
  have h_ge_ex : n.choose 2 ≤ (EuclideanGeometry.linesWithPointsFor 2 (S : Set ℝ²)).ncard := by
    calc
      n.choose 2 = S.card.choose 2 := by rw [hS_card]
      _ = (S.powersetCard 2).card := (Finset.card_powersetCard 2 S).symm
      _ = ((S.powersetCard 2).image f).card := (Finset.card_image_of_injOn hf_inj).symm
      _ ≤ hfin_ex.toFinset.card := Finset.card_le_card h_sub_ex
      _ = (EuclideanGeometry.linesWithPointsFor 2 (S : Set ℝ²)).ncard := by
        rw [← Set.ncard_coe_finset hfin_ex.toFinset, hfin_ex.coe_toFinset]
  have h_sub_ex_ge : EuclideanGeometry.linesWithPointsFor 2 (S : Set ℝ²) ⊆
      linesWithAtLeastPointsFor 2 (S : Set ℝ²) := fun L hL => ⟨hL.1, hL.2.ge⟩
  have h_ge_atLeast : n.choose 2 ≤ (linesWithAtLeastPointsFor 2 (S : Set ℝ²)).ncard :=
    h_ge_ex.trans (Set.ncard_le_ncard h_sub_ex_ge hfin_ge)
  have h_le_atLeast_S : (linesWithAtLeastPointsFor 2 (S : Set ℝ²)).ncard ≤ n.choose 2 := by
    simpa [hS_card] using card_linesWithAtLeastPointsFor_mul_le 2 S
  have h_le_ex_S : (EuclideanGeometry.linesWithPointsFor 2 (S : Set ℝ²)).ncard ≤ n.choose 2 :=
    (Set.ncard_le_ncard h_sub_ex_ge hfin_ge).trans h_le_atLeast_S
  have h_eq_ex_S : (EuclideanGeometry.linesWithPointsFor 2 (S : Set ℝ²)).ncard = n.choose 2 :=
    le_antisymm h_le_ex_S h_ge_ex
  have h_eq_atLeast_S : (linesWithAtLeastPointsFor 2 (S : Set ℝ²)).ncard = n.choose 2 :=
    le_antisymm h_le_atLeast_S h_ge_atLeast
  have h_mem_ex : n.choose 2 ∈ lineCountsExactly 2 n := ⟨S, hS_card, h_eq_ex_S⟩
  have h_mem_atLeast : n.choose 2 ∈ lineCountsAtLeast 2 n := ⟨S, hS_card, h_eq_atLeast_S⟩
  constructor
  · exact le_antisymm h_le_exactly (le_csSup h_bdd_exactly h_mem_ex)
  · exact le_antisymm h_le_atLeast (le_csSup h_bdd_atLeast h_mem_atLeast)

private lemma cast_choose_two (m : ℕ) : (m.choose 2 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
  rcases m with _ | m
  · simp
  · have hnat : 2 * (m + 1).choose 2 = (m + 1) * m := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel]
      have heven : Even ((m + 1) * m) := by
        rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
        · exact ⟨(m + 1) * r, by rw [hr]; ring⟩
        · exact ⟨(r + 1) * m, by rw [hr]; ring⟩
      rcases heven with ⟨t, ht⟩
      omega
    have hreal : (2 : ℝ) * ((m + 1).choose 2 : ℝ) = ((m + 1 : ℕ) : ℝ) * (m : ℝ) := by
      exact_mod_cast hnat
    push_cast at hreal ⊢
    linarith

theorem erdos_669.variants.limit_le (k : ℕ) (hk : 2 ≤ k) (L : ℝ)
    (hL : Tendsto (fun n : ℕ => (maxLinesAtLeast k n : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 L)) :
    L ≤ 1 / ((k : ℝ) * ((k : ℝ) - 1)) := by
  let g : ℕ → ℝ := fun n => (1 - 1 / (n : ℝ)) / ((k : ℝ) * ((k : ℝ) - 1))
  have hg : Tendsto g atTop (𝓝 (1 / ((k : ℝ) * ((k : ℝ) - 1)))) := by
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / (n : ℝ)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub h1
    simpa [g] using h2.div_const ((k : ℝ) * ((k : ℝ) - 1))
  have hle : ∀ᶠ n : ℕ in atTop, (maxLinesAtLeast k n : ℝ) / (n : ℝ) ^ 2 ≤ g n := by
    refine eventually_atTop.mpr ⟨1, fun n hn => ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_pos hn_pos
    have hk_ge : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk_ne : (k : ℝ) ≠ 0 := by linarith
    have hk1_ne : (k : ℝ) - 1 ≠ 0 := by linarith
    have hub := erdos_669.variants.upper_bound k n hk
    have hdiv : (maxLinesAtLeast k n : ℝ) / (n : ℝ) ^ 2 ≤
        ((n.choose 2 : ℝ) / (k.choose 2 : ℝ)) / (n : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right hub hn2_pos.le
    have h_eq : ((n.choose 2 : ℝ) / (k.choose 2 : ℝ)) / (n : ℝ) ^ 2 = g n := by
      simp only [g, cast_choose_two]
      have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
      field_simp
    rwa [h_eq] at hdiv
  exact le_of_tendsto_of_tendsto hL hg hle

end Erdos669
