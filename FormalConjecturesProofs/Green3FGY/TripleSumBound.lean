module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Franchi, W. T. Gowers, Fredy Yip,
   "Product-free subsets of $(0,1)$", arXiv:2607.06073v1, https://arxiv.org/abs/2607.06073v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import FormalConjecturesProofs.Green3FGY.RangeReduction

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Order.Compact
import FormalConjecturesProofs.Green3FGY.BrunnMinkowskiReal

/-!
# Gap Around `2`, Double Boost, Triple Cumulative-Measure Bound, and Product-Free `< 1 / 3` Bound

Establishes the gap around `2` and explicit endpoint bounds for `lastBefore A 2` and
`firstAfter A 2`, proves the five-interval double-boost difference-set lower bound to force
`lastBefore A (x - a) < 2`, completes the three-case final contradiction for finite unions of
closed intervals, and deduces the general measurable triple cumulative-measure inequality (together
with its positive-minimum rescaling) and the strict `< 1 / 3` Lebesgue measure bound for open
product-free subsets of `(0, 1)`, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_06073.cumMeasure_b_sub_two_sub_a_sub_two_gt`,
  `Papers.arxiv_2607_06073.lastBefore_two_and_firstAfter_two_bounds`.
* `Papers.arxiv_2607_06073.two_mul_cumMeasure_add_two_inter_le_diff`,
  `Papers.arxiv_2607_06073.leftEndDiscrepancy_add_leftEndDiscrepancy_two_le`,
  `Papers.arxiv_2607_06073.double_boost_diff_inter_bounds`,
  `Papers.arxiv_2607_06073.lastBefore_lt_two_and_eq`.
* `Papers.arxiv_2607_06073.cumMeasure_triple_prep_le`,
  `Papers.arxiv_2607_06073.false_of_max_intervalDiscrepancy_triple_gt`,
  `Papers.arxiv_2607_06073.cumMeasure_triple_sum_le_of_isFiniteClosedIntervalUnion`.
* `Papers.arxiv_2607_06073.cumMeasure_triple_sum_le`,
  `Papers.arxiv_2607_06073.cumMeasure_triple_sum_le_of_isLeast`,
  `Papers.arxiv_2607_06073.cumMeasure_triple_sum_le_of_nullMeasurableSet`,
  `Papers.arxiv_2607_06073.cumMeasure_triple_sum_le_of_nullMeasurableSet_of_isLeast`.
* `Papers.arxiv_2607_06073.volume_real_lt_one_third_of_isOpen_isMulFree`,
  `Papers.arxiv_2607_06073.volume_lt_one_third_of_isOpen_isMulFree`.

## Source correspondence

`product_set_arxiv.tex` (`arXiv:2607.06073`):
* Subsection 4.9, mass lower bound on `[a - 2, b - 2]` and gap around `2` (`lines 2333–2459`):
  `cumMeasure_b_sub_two_sub_a_sub_two_gt`, `lastBefore_two_mem`, `one_le_lastBefore_two`,
  `lastBefore_two_lt`, `firstAfter_two_mem`, `two_lt_firstAfter_two`,
  `firstAfter_two_le_add_one`, `disjoint_Ioo_lastBefore_firstAfter_two`,
  `cumMeasure_eq_lastBefore_two_of_mem_Icc`, `cumMeasure_two_eq_lastBefore_two`,
  `cumMeasure_firstAfter_two_eq_lastBefore_two`, `lastBefore_two_and_firstAfter_two_bounds`.
* Subsection 4.10, Lemma `\label{double boost lem}` and forcing `u < 2` (`lines 2460–2720`):
  `two_mul_cumMeasure_add_two_inter_le_diff`,
  `two_mul_cumMeasure_add_sub_two_leftEndDiscrepancy_le`,
  `leftEndDiscrepancy_add_leftEndDiscrepancy_two_le`,
  `two_mul_cumMeasure_add_sub_cumMeasure_le_diff`, `double_boost_diff_inter_bounds`,
  `lastBefore_lt_two_and_eq`.
* Subsection 4.11, Equation `\eqref{eq:prep-u-small}` and closing contradiction
  (`lines 2723–3042`): `cumMeasure_triple_prep_le`,
  `false_of_max_intervalDiscrepancy_triple_gt`,
  `cumMeasure_triple_sum_le_of_isFiniteClosedIntervalUnion`.
* Lemma `\label{key lemma}` and rescaled `δ = min A` form (`lines 382–385`):
  `cumMeasure_triple_sum_le`, `cumMeasure_triple_sum_le_of_isLeast`.
* Theorem `\label{main1}` (`lines 221–222`):
  `volume_real_lt_one_third_of_isOpen_isMulFree`, `volume_lt_one_third_of_isOpen_isMulFree`.
-/

public section

open MeasureTheory Set
open scoped ENNReal Pointwise

namespace Papers.arxiv_2607_06073

private lemma volume_neg_eq_self (S : Set ℝ) : volume (-S) = volume S := by
  have h : -S = (-1 : ℝ) • S := by ext y; simp
  rw [h, Measure.addHaar_smul]
  simp

private lemma volume_real_neg_eq_self (S : Set ℝ) : volume.real (-S) = volume.real S := by
  rw [measureReal_def, volume_neg_eq_self, ← measureReal_def]

private lemma volume_real_inter_Icc_eq_zero_of_disjoint_Ioo {A : Set ℝ} {p q : ℝ}
    (hdj : Disjoint A (Ioo p q)) : volume.real (A ∩ Icc p q) = 0 := by
  rcases lt_or_ge q p with hqp | hpq
  · simp [Icc_eq_empty_of_lt hqp]
  · have hsub : A ∩ Icc p q ⊆ ({p} : Set ℝ) ∪ {q} := by
      intro w ⟨hwA, hpw, hwq⟩
      rcases eq_or_lt_of_le hpw with rfl | hp_lt
      · exact Or.inl rfl
      · rcases eq_or_lt_of_le hwq with rfl | hlt_q
        · exact Or.inr rfl
        · exact False.elim (Set.disjoint_left.mp hdj hwA ⟨hp_lt, hlt_q⟩)
    have hnull : volume (A ∩ Icc p q) = 0 :=
      measure_mono_null hsub (measure_union_null (measure_singleton p) (measure_singleton q))
    simp [measureReal_def, hnull]

private lemma two_notMem_of_isSumFree {A : Set ℝ} (hAsf : Set.IsSumFree A) (h1 : (1 : ℝ) ∈ A) :
    (2 : ℝ) ∉ A := by
  intro h2
  exact hAsf h1 h1 (by norm_num; exact h2)

private lemma volume_real_diff_bm_pack {A : Set ℝ} (hAc : IsCompact A) (hAsf : Set.IsSumFree A)
    {p₁ q₁ p₂ q₂ L R : ℝ} (hne₁ : (A ∩ Icc p₁ q₁).Nonempty) (hne₂ : (A ∩ Icc p₂ q₂).Nonempty)
    (hL : L ≤ p₁ - q₂) (hR : q₁ - p₂ ≤ R) :
    volume.real (A ∩ Icc p₁ q₁) + volume.real (A ∩ Icc p₂ q₂) + volume.real (A ∩ Icc L R) ≤
      R - L := by
  let S₁ : Set ℝ := A ∩ Icc p₁ q₁
  let S₂ : Set ℝ := A ∩ Icc p₂ q₂
  have hS₁ne : S₁.Nonempty := hne₁
  have hS₂ne : (-S₂).Nonempty := hne₂.neg
  obtain ⟨w₁, _, hp₁, hq₁⟩ := hne₁
  obtain ⟨w₂, _, hp₂, hq₂⟩ := hne₂
  have hLR : L ≤ R := by linarith
  have hdiff_sub : S₁ + (-S₂) ⊆ (A - A) ∩ Icc L R := by
    rintro z ⟨r₁, hr₁, r₂, hr₂, rfl⟩
    have hr₂' : -r₂ ∈ S₂ := Set.mem_neg.mp hr₂
    exact ⟨⟨r₁, hr₁.1, -r₂, hr₂'.1, by ring⟩,
      by linarith [hr₁.2.1, hr₂'.2.2], by linarith [hr₁.2.2, hr₂'.2.1]⟩
  have hfin_rhs : volume ((A - A) ∩ Icc L R) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp : volume (Icc L R) ≠ ⊤) (measure_mono inter_subset_right)
  have hfin_add : volume (S₁ + (-S₂)) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin_rhs (measure_mono hdiff_sub)
  have hm_neg : NullMeasurableSet (-S₂) volume :=
    (hAc.isClosed.measurableSet.inter measurableSet_Icc).neg.nullMeasurableSet
  have hbm := (TauCeti.Real.volume_real_add_volume_real_le hS₁ne hS₂ne hm_neg hfin_add).trans
    (measureReal_mono hdiff_sub hfin_rhs)
  rw [volume_real_neg_eq_self] at hbm
  have hsf := volume_real_diff_inter_add_inter_le hAc hAsf hLR
  dsimp only [S₁, S₂] at hbm
  linarith

section

variable {A : Set ℝ} {x ε a b : ℝ}

/-! ### Gap around `2` -/

/-- Strict lower bound `g + (b - a) - t < f(b - 2) - f(a - 2)` on the mass of `A` in
`[a - 2, b - 2]`. -/
theorem cumMeasure_b_sub_two_sub_a_sub_two_gt (hA : IsFiniteClosedIntervalUnion A)
    (hAsf : Set.IsSumFree A) (hmin : IsLeast A 1) (hx1 : 1 ≤ x) (hε : 0 < ε)
    (hH : ∀ w ∈ Icc (x - ε) (x + ε),
      w < cumMeasure A (w - 1) + cumMeasure A w + cumMeasure A (w + 1))
    (hsub : Icc (x - 1 - ε) (x - 1 + ε) ∪ Icc (x + 1 - ε) (x + 1 + ε) ⊆ A)
    (haA : a ∈ A) (hbA : b ∈ A) (hab : a ≤ b) (hIsub : Icc a b ⊆ Icc 0 (x + 1))
    (hmax : intervalDiscrepancy A a b = posDiscrepancy (A ∩ Icc 0 (x + 1))) :
    sumsetGapSlack A x a + (b - a) - posDiscrepancy (A ∩ Icc 0 (x + 1)) <
      cumMeasure A (b - 2) - cumMeasure A (a - 2) := by
  have ha2 := two_lt_left_endpoint hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub hmax
  have hs1 := sub_lt_one hA hAsf hmin hIsub hmax
  have hvadd1 := volume_real_inter_Icc_le_sdiff_add_of_isSumFree hAsf hmin.1 (a - 1) (b - 1)
  rw [show 1 + (a - 1) = a by ring, show 1 + (b - 1) = b by ring,
    volume_real_Icc_sdiff_eq_half_sub hA.measurableSet hab hmax,
    ← cumMeasure_sub_eq_volume_real_inter_Icc A (by linarith : 0 ≤ a - 1)
      (by linarith : a - 1 ≤ b - 1)] at hvadd1
  have hvadd2 := volume_real_inter_Icc_le_sdiff_add_of_isSumFree hAsf hmin.1 (b - 2) (a - 1)
  rw [show 1 + (b - 2) = b - 1 by ring, show 1 + (a - 1) = a by ring,
    ← cumMeasure_sub_eq_volume_real_inter_Icc A (by linarith : 0 ≤ b - 2)
      (by linarith : b - 2 ≤ a - 1)] at hvadd2
  have hsp := measureReal_inter_add_sdiff (μ := volume) (s := Icc (b - 1) a) (t := A)
    hA.measurableSet (by simp)
  rw [inter_comm, Real.volume_real_Icc_of_le (by linarith : b - 1 ≤ a),
    ← cumMeasure_sub_eq_volume_real_inter_Icc A (by linarith : 0 ≤ b - 1)
      (by linarith : b - 1 ≤ a)] at hsp
  have hgt := one_sub_add_slack_lt_cumMeasure_a_sub hA hAsf hmin hx1 hε hH hsub haA hbA hab
    hIsub hmax
  linarith

/-- `lastBefore A 2` belongs to `A`. -/
lemma lastBefore_two_mem (hA : IsFiniteClosedIntervalUnion A) (hmin : IsLeast A 1) :
    lastBefore A 2 ∈ A :=
  (lastBefore_mem_and_le (z := 2) hA.isClosed ⟨1, hmin.1, mem_Iic.mpr (by norm_num)⟩).1

/-- Lower bound `1 ≤ lastBefore A 2`. -/
lemma one_le_lastBefore_two (hmin : IsLeast A 1) : 1 ≤ lastBefore A 2 :=
  le_lastBefore hmin.1 (by norm_num)

/-- Strict upper bound `lastBefore A 2 < 2`. -/
lemma lastBefore_two_lt (hA : IsFiniteClosedIntervalUnion A) (hAsf : Set.IsSumFree A)
    (hmin : IsLeast A 1) : lastBefore A 2 < 2 := by
  have hmem_le := lastBefore_mem_and_le (z := 2) hA.isClosed
    ⟨1, hmin.1, mem_Iic.mpr (by norm_num)⟩
  exact lt_of_le_of_ne hmem_le.2 fun heq ↦
    two_notMem_of_isSumFree hAsf hmin.1 (heq ▸ hmem_le.1)

/-- `firstAfter A 2` belongs to `A`. -/
lemma firstAfter_two_mem (hA : IsFiniteClosedIntervalUnion A) (hx1 : 1 ≤ x) (hε : 0 < ε)
    (hsub : Icc (x - 1 - ε) (x - 1 + ε) ∪ Icc (x + 1 - ε) (x + 1 + ε) ⊆ A) :
    firstAfter A 2 ∈ A :=
  (firstAfter_mem_and_ge (z := 2) hA.isClosed
    ⟨x + 1, add_one_mem hε hsub, mem_Ici.mpr (by linarith)⟩).1

/-- Strict lower bound `2 < firstAfter A 2`. -/
lemma two_lt_firstAfter_two (hA : IsFiniteClosedIntervalUnion A) (hAsf : Set.IsSumFree A)
    (hmin : IsLeast A 1) (hx1 : 1 ≤ x) (hε : 0 < ε)
    (hsub : Icc (x - 1 - ε) (x - 1 + ε) ∪ Icc (x + 1 - ε) (x + 1 + ε) ⊆ A) :
    2 < firstAfter A 2 := by
  have hmem_ge := firstAfter_mem_and_ge (z := 2) hA.isClosed
    ⟨x + 1, add_one_mem hε hsub, mem_Ici.mpr (by linarith)⟩
  exact lt_of_le_of_ne hmem_ge.2 fun heq ↦
    two_notMem_of_isSumFree hAsf hmin.1 (heq.symm ▸ hmem_ge.1)

/-- Upper bound `firstAfter A 2 ≤ x + 1`. -/
lemma firstAfter_two_le_add_one (hx1 : 1 ≤ x) (hε : 0 < ε)
    (hsub : Icc (x - 1 - ε) (x - 1 + ε) ∪ Icc (x + 1 - ε) (x + 1 + ε) ⊆ A) :
    firstAfter A 2 ≤ x + 1 :=
  firstAfter_le (add_one_mem hε hsub) (by linarith)

/-- The open gap `(lastBefore A 2, firstAfter A 2)` around `2` is disjoint from `A`. -/
lemma disjoint_Ioo_lastBefore_firstAfter_two :
    Disjoint A (Ioo (lastBefore A 2) (firstAfter A 2)) := by
  rw [Set.disjoint_left]
  exact fun _ hwA hwI ↦ notMem_of_mem_Ioo_lastBefore_firstAfter hwI hwA

/-- Constant cumulative measure across `[lastBefore A 2, firstAfter A 2]`. -/
lemma cumMeasure_eq_lastBefore_two_of_mem_Icc (hmin : IsLeast A 1) {w : ℝ}
    (hw : w ∈ Icc (lastBefore A 2) (firstAfter A 2)) :
    cumMeasure A w = cumMeasure A (lastBefore A 2) := by
  have hu''1 := one_le_lastBefore_two hmin
  have hdj : Disjoint A (Ioo (lastBefore A 2) w) :=
    (disjoint_Ioo_lastBefore_firstAfter_two (A := A)).mono_right (Ioo_subset_Ioo_right hw.2)
  have hsub_eq := cumMeasure_sub_eq_volume_real_inter_Icc A (by linarith) hw.1
  rw [volume_real_inter_Icc_eq_zero_of_disjoint_Ioo hdj] at hsub_eq
  linarith

/-- Equality `f(2) = f(lastBefore A 2)`. -/
lemma cumMeasure_two_eq_lastBefore_two (hA : IsFiniteClosedIntervalUnion A)
    (hAsf : Set.IsSumFree A) (hmin : IsLeast A 1) (hx1 : 1 ≤ x) (hε : 0 < ε)
    (hsub : Icc (x - 1 - ε) (x - 1 + ε) ∪ Icc (x + 1 - ε) (x + 1 + ε) ⊆ A) :
    cumMeasure A 2 = cumMeasure A (lastBefore A 2) := by
  have hu'' := lastBefore_two_lt hA hAsf hmin
  have hv'' := two_lt_firstAfter_two hA hAsf hmin hx1 hε hsub
  exact cumMeasure_eq_lastBefore_two_of_mem_Icc hmin ⟨hu''.le, hv''.le⟩

/-- Equality `f(firstAfter A 2) = f(lastBefore A 2)`. -/
lemma cumMeasure_firstAfter_two_eq_lastBefore_two (hA : IsFiniteClosedIntervalUnion A)
    (hAsf : Set.IsSumFree A) (hmin : IsLeast A 1) (hx1 : 1 ≤ x) (hε : 0 < ε)
    (hsub : Icc (x - 1 - ε) (x - 1 + ε) ∪ Icc (x + 1 - ε) (x + 1 + ε) ⊆ A) :
    cumMeasure A (firstAfter A 2) = cumMeasure A (lastBefore A 2) := by
  have hu'' := lastBefore_two_lt hA hAsf hmin
  have hv'' := two_lt_firstAfter_two hA hAsf hmin hx1 hε hsub
  exact cumMeasure_eq_lastBefore_two_of_mem_Icc hmin ⟨(hu''.trans hv'').le, le_rfl⟩

/-- Explicit bounds on the gap endpoints `lastBefore A 2` and `firstAfter A 2` around `2` and on
their difference `firstAfter A 2 - lastBefore A 2`. -/
theorem lastBefore_two_and_firstAfter_two_bounds (hA : IsFiniteClosedIntervalUnion A)
    (hAsf : Set.IsSumFree A) (hmin : IsLeast A 1) (hx1 : 1 ≤ x) (hε : 0 < ε)
    (hH : ∀ w ∈ Icc (x - ε) (x + ε),
      w < cumMeasure A (w - 1) + cumMeasure A w + cumMeasure A (w + 1))
    (hsub : Icc (x - 1 - ε) (x - 1 + ε) ∪ Icc (x + 1 - ε) (x + 1 + ε) ⊆ A)
    (haA : a ∈ A) (hbA : b ∈ A) (hab : a ≤ b) (hIsub : Icc a b ⊆ Icc 0 (x + 1))
    (hmax : intervalDiscrepancy A a b = posDiscrepancy (A ∩ Icc 0 (x + 1))) :
    lastBefore A 2 <
        2 - sumsetGapSlack A x a - (b - a - posDiscrepancy (A ∩ Icc 0 (x + 1))) / 2 ∧
      2 + sumsetGapSlack A x a + (b - a - posDiscrepancy (A ∩ Icc 0 (x + 1))) / 2 <
        firstAfter A 2 ∧
      (b - a) + sumsetGapSlack A x a ≤ firstAfter A 2 - lastBefore A 2 := by
  let u'' : ℝ := lastBefore A 2
  let v'' : ℝ := firstAfter A 2
  let s : ℝ := b - a
  let t : ℝ := posDiscrepancy (A ∩ Icc 0 (x + 1))
  let g : ℝ := sumsetGapSlack A x a
  have ha2 := two_lt_left_endpoint hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub hmax
  have hg0 : 0 ≤ g := sumsetGapSlack_nonneg hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub hmax
  have ht_le : t ≤ s := posDiscrepancy_inter_le_sub hab hmax
  have hu''A : u'' ∈ A := lastBefore_two_mem hA hmin
  have hu''2 : u'' < 2 := lastBefore_two_lt hA hAsf hmin
  have hv''A : v'' ∈ A := firstAfter_two_mem hA hx1 hε hsub
  have hv''2 : 2 < v'' := two_lt_firstAfter_two hA hAsf hmin hx1 hε hsub
  have hgt := cumMeasure_b_sub_two_sub_a_sub_two_gt hA hAsf hmin hx1 hε hH hsub haA hbA hab
    hIsub hmax
  refine ⟨?_, ?_, ?_⟩
  · by_contra hge
    rw [not_lt] at hge
    let J : Set ℝ := Icc (a - 2) (b - 2 + g + (s - t) / 2)
    let S₁ : Set ℝ := (-u'') +ᵥ (A ∩ Icc a b)
    let S₂ : Set ℝ := A ∩ Icc (a - 2) (b - 2)
    have hS₁_sub : S₁ ⊆ J := by
      rintro w ⟨r, ⟨_, har, hrb⟩, rfl⟩
      simp only [vadd_eq_add]
      exact ⟨by dsimp only [u''] at hu''2; linarith,
        by dsimp only [u'', s, t, g] at hge ⊢; linarith⟩
    have hS₂_sub : S₂ ⊆ J :=
      inter_subset_right.trans (Icc_subset_Icc_right (by dsimp only [s, t, g] at *; linarith))
    have hdj : Disjoint S₁ S₂ := by
      rw [Set.disjoint_left]
      rintro w ⟨r, ⟨hrA, _⟩, rfl⟩ ⟨hwA, _⟩
      simp only [vadd_eq_add] at hwA
      exact hAsf hwA hu''A (by ring_nf; exact hrA)
    have hS₂m : MeasurableSet S₂ := hA.measurableSet.inter measurableSet_Icc
    have hfin1 : volume S₁ ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp [J] : volume J ≠ ⊤) (measure_mono hS₁_sub)
    have hfin2 : volume S₂ ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp [J] : volume J ≠ ⊤) (measure_mono hS₂_sub)
    have hm := measureReal_mono (union_subset hS₁_sub hS₂_sub) (by simp [J] : volume J ≠ ⊤)
    rw [measureReal_union hdj hS₂m hfin1 hfin2,
      Real.volume_real_Icc_of_le (by dsimp only [s, t, g] at *; linarith),
      measureReal_def (s := S₁), measure_vadd, ← measureReal_def,
      volume_real_inter_Icc_eq_half_add hmax,
      ← cumMeasure_sub_eq_volume_real_inter_Icc A (by linarith : 0 ≤ a - 2)
        (by linarith : a - 2 ≤ b - 2)] at hm
    dsimp only [s, t, g] at hm hgt
    linarith
  · by_contra hle
    rw [not_lt] at hle
    let J : Set ℝ := Icc (a - 2 - g - (s - t) / 2) (b - 2)
    let S₁ : Set ℝ := (-v'') +ᵥ (A ∩ Icc a b)
    let S₂ : Set ℝ := A ∩ Icc (a - 2) (b - 2)
    have hS₁_sub : S₁ ⊆ J := by
      rintro w ⟨r, ⟨_, har, hrb⟩, rfl⟩
      simp only [vadd_eq_add]
      exact ⟨by dsimp only [v'', s, t, g] at hle ⊢; linarith,
        by dsimp only [v''] at hv''2; linarith⟩
    have hS₂_sub : S₂ ⊆ J :=
      inter_subset_right.trans (Icc_subset_Icc_left (by dsimp only [s, t, g] at *; linarith))
    have hdj : Disjoint S₁ S₂ := by
      rw [Set.disjoint_left]
      rintro w ⟨r, ⟨hrA, _⟩, rfl⟩ ⟨hwA, _⟩
      simp only [vadd_eq_add] at hwA
      exact hAsf hwA hv''A (by ring_nf; exact hrA)
    have hS₂m : MeasurableSet S₂ := hA.measurableSet.inter measurableSet_Icc
    have hfin1 : volume S₁ ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp [J] : volume J ≠ ⊤) (measure_mono hS₁_sub)
    have hfin2 : volume S₂ ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp [J] : volume J ≠ ⊤) (measure_mono hS₂_sub)
    have hm := measureReal_mono (union_subset hS₁_sub hS₂_sub) (by simp [J] : volume J ≠ ⊤)
    rw [measureReal_union hdj hS₂m hfin1 hfin2,
      Real.volume_real_Icc_of_le (by dsimp only [s, t, g] at *; linarith),
      measureReal_def (s := S₁), measure_vadd, ← measureReal_def,
      volume_real_inter_Icc_eq_half_add hmax,
      ← cumMeasure_sub_eq_volume_real_inter_Icc A (by linarith : 0 ≤ a - 2)
        (by linarith : a - 2 ≤ b - 2)] at hm
    dsimp only [s, t, g] at hm hgt
    linarith
  · by_contra hlt
    rw [not_le] at hlt
    let U : Set ℝ := Icc (a - 2) (b - 2) \ (Icc (a - u'') (b - u'') ∪ Icc (a - v'') (b - v''))
    let K₁ : Set ℝ := A ∩ Icc (a - u'') (b - u'')
    let K₂ : Set ℝ := A ∩ Icc (a - v'') (b - v'')
    have hcov : A ∩ Icc (a - 2) (b - 2) ⊆ U ∪ (K₁ ∪ K₂) := by
      intro w ⟨hwA, hw1, hw2⟩
      by_cases h₁ : w ∈ Icc (a - u'') (b - u'')
      · exact Or.inr (Or.inl ⟨hwA, h₁⟩)
      · by_cases h₂ : w ∈ Icc (a - v'') (b - v'')
        · exact Or.inr (Or.inr ⟨hwA, h₂⟩)
        · exact Or.inl ⟨⟨hw1, hw2⟩, fun h ↦ h.elim h₁ h₂⟩
    have hUfin : volume U ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp : volume (Icc (a - 2) (b - 2)) ≠ ⊤) (measure_mono sdiff_subset)
    have hK₁fin : volume K₁ ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp : volume (Icc (a - u'') (b - u'')) ≠ ⊤)
        (measure_mono inter_subset_right)
    have hK₂fin : volume K₂ ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp : volume (Icc (a - v'') (b - v'')) ≠ ⊤)
        (measure_mono inter_subset_right)
    have hKKfin : volume (K₁ ∪ K₂) ≠ ⊤ :=
      ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨hK₁fin.lt_top, hK₂fin.lt_top⟩)).ne
    have hall_fin : volume (U ∪ (K₁ ∪ K₂)) ≠ ⊤ :=
      ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨hUfin.lt_top, hKKfin.lt_top⟩)).ne
    have hm1 := (measureReal_mono hcov hall_fin).trans (measureReal_union_le U _)
    have hm2 := measureReal_union_le (μ := volume) K₁ K₂
    rw [← cumMeasure_sub_eq_volume_real_inter_Icc A (by linarith : 0 ≤ a - 2)
      (by linarith : a - 2 ≤ b - 2)] at hm1
    have hK₁_le : volume.real K₁ ≤ (s - t) / 2 := by
      have hv := volume_real_inter_Icc_le_sdiff_add_of_isSumFree hAsf hu''A (a - u'') (b - u'')
      rwa [show u'' + (a - u'') = a by ring, show u'' + (b - u'') = b by ring,
        volume_real_Icc_sdiff_eq_half_sub hA.measurableSet hab hmax] at hv
    have hK₂_le : volume.real K₂ ≤ (s - t) / 2 := by
      have hv := volume_real_inter_Icc_le_sdiff_add_of_isSumFree hAsf hv''A (a - v'') (b - v'')
      rwa [show v'' + (a - v'') = a by ring, show v'' + (b - v'') = b by ring,
        volume_real_Icc_sdiff_eq_half_sub hA.measurableSet hab hmax] at hv
    have hU_sub : U ⊆ Icc (b - v'') (a - u'') := by
      intro w ⟨⟨hw1, hw2⟩, hnot⟩
      have hnot1 : w ∉ Icc (a - u'') (b - u'') := fun h ↦ hnot (Or.inl h)
      have hnot2 : w ∉ Icc (a - v'') (b - v'') := fun h ↦ hnot (Or.inr h)
      refine ⟨?_, ?_⟩
      · by_contra hle2
        exact hnot2 ⟨by dsimp only [v''] at hv''2; linarith, (not_le.mp hle2).le⟩
      · by_contra hle1
        exact hnot1 ⟨(not_le.mp hle1).le, by dsimp only [u''] at hu''2; linarith⟩
    have hU_le := measureReal_mono hU_sub (by simp : volume (Icc (b - v'') (a - u'')) ≠ ⊤)
    rcases lt_or_ge (a - u'') (b - v'') with hemp | hnonemp
    · rw [Icc_eq_empty_of_lt hemp, measureReal_empty] at hU_le
      dsimp only [K₁, K₂, s, t, g] at hK₁_le hK₂_le hm2 hgt hg0
      linarith
    · rw [Real.volume_real_Icc_of_le hnonemp] at hU_le
      dsimp only [u'', v'', K₁, K₂, s, t, g] at hK₁_le hK₂_le hm2 hgt hlt hU_le
      linarith

/-! ### Double-boost difference-set lower bound and forcing `lastBefore A (x - a) < 2` -/

/-- First inequality of the double-boost chain: when `2 < lastBefore A (x - a)`, combining the
gaps at `lastBefore A (x - a)` and `lastBefore A 2` yields a five-interval lower bound on
`|(A - A) ∩ [1, b - 1]|`. -/
theorem two_mul_cumMeasure_add_two_inter_le_diff (hA : IsFiniteClosedIntervalUnion A)
    (hAsf : Set.IsSumFree A) (hmin : IsLeast A 1) (hx1 : 1 ≤ x) (hε : 0 < ε)
    (hH : ∀ w ∈ Icc (x - ε) (x + ε),
      w < cumMeasure A (w - 1) + cumMeasure A w + cumMeasure A (w + 1))
    (hsub : Icc (x - 1 - ε) (x - 1 + ε) ∪ Icc (x + 1 - ε) (x + 1 + ε) ⊆ A)
    (haA : a ∈ A) (hbA : b ∈ A) (hab : a ≤ b) (hIsub : Icc a b ⊆ Icc 0 (x + 1))
    (hmax : intervalDiscrepancy A a b = posDiscrepancy (A ∩ Icc 0 (x + 1)))
    (h2u : 2 < lastBefore A (x - a)) :
    2 * cumMeasure A (b - 1) +
        volume.real (A ∩ Icc a (b - leftEndDiscrepancy A (lastBefore A (x - a)))) +
        volume.real (A ∩ Icc a (b - leftEndDiscrepancy A (lastBefore A 2))) ≤
      volume.real ((A - A) ∩ Icc 1 (b - 1)) := by
  let u : ℝ := lastBefore A (x - a)
  let v : ℝ := firstAfter A (x - a)
  let u'' : ℝ := lastBefore A 2
  let v'' : ℝ := firstAfter A 2
  let s : ℝ := b - a
  let m₁ : ℝ := leftEndDiscrepancy A u
  let m₂ : ℝ := leftEndDiscrepancy A u''
  have hy_lt := sub_lt_three_add_length hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub hmax
  have hva : v ≤ a :=
    firstAfter_le_left_endpoint_of_lt hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub hmax hy_lt
  have hv_sub_u := one_le_firstAfter_sub_lastBefore hA hAsf hmin hx1 hε hH hsub haA hab hIsub hmax
  have hs0 : 0 ≤ s := sub_nonneg.mpr hab
  have hs1 : s < 1 := sub_lt_one hA hAsf hmin hIsub hmax
  have hb_le : b ≤ x + 1 := (hIsub ⟨hab, le_rfl⟩).2
  have huA : u ∈ A := lastBefore_sub_mem hA hAsf hmin hx1 hε hH hab hIsub hmax
  have hu''A : u'' ∈ A := lastBefore_two_mem hA hmin
  have hu''1 : 1 ≤ u'' := one_le_lastBefore_two hmin
  have hv''_u : v'' ≤ u := firstAfter_le huA h2u.le
  have hg0 := sumsetGapSlack_nonneg hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub hmax
  have hgap2 := (lastBefore_two_and_firstAfter_two_bounds
    hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub hmax).2.2
  have hu''s_u : u'' + s ≤ u := by dsimp only [u, u'', v'', s] at *; linarith
  have hus_b1 : u + s ≤ b - 1 := by dsimp only [u, v, s] at *; linarith
  have hm₁_nn : 0 ≤ m₁ := leftEndDiscrepancy_nonneg hA.volume_ne_top u
  have hm₂_nn : 0 ≤ m₂ := leftEndDiscrepancy_nonneg hA.volume_ne_top u''
  have hm₁_s : m₁ ≤ s :=
    (leftEndDiscrepancy_le_posDiscrepancy_inter hA.measurableSet hAsf
      (by dsimp only [u] at *; linarith) (by dsimp only [u] at *; linarith)).trans
      (posDiscrepancy_inter_le_sub hab hmax)
  have hm₂_s : m₂ ≤ s :=
    (leftEndDiscrepancy_le_posDiscrepancy_inter hA.measurableSet hAsf
      (by dsimp only [u''] at *; linarith) (by dsimp only [u''] at *; linarith)).trans
      (posDiscrepancy_inter_le_sub hab hmax)
  have hfu_s : cumMeasure A (u + s) = cumMeasure A u :=
    cumMeasure_eq_lastBefore_of_mem_Icc hA hAsf hmin hx1 hε hH hab hIsub hmax
      ⟨by dsimp only [u]; linarith, by dsimp only [u, v, s] at *; linarith⟩
  have hfu''_s : cumMeasure A (u'' + s) = cumMeasure A u'' :=
    cumMeasure_eq_lastBefore_two_of_mem_Icc hmin
      ⟨by dsimp only [u'']; linarith, by dsimp only [u'', v'', s] at *; linarith⟩
  have hb1_0 : leftEndDiscrepancy A (b - 1) = 0 :=
    leftEndDiscrepancy_eq_zero_of_mem hA hAsf (by linarith) (by linarith) hab hIsub hmax
      (Or.inr (by ring_nf; exact hmin.1))
  have h1 : 2 * (cumMeasure A (b - 1) - cumMeasure A (u + s)) ≤
      volume.real ((A - A) ∩ Icc 1 (b - u - s)) := by
    have h := two_mul_cumMeasure_sub_le_diff_inter_of_eq_zero hA hab hIsub hmax
      (by linarith : 0 ≤ u + s) hus_b1 (by linarith : b - 1 ≤ x + 1) hb1_0
    rwa [show b - (b - 1) = 1 by ring, show b - (u + s) = b - u - s by ring] at h
  have h2 : volume.real (A ∩ Icc a (b - m₁)) ≤
      volume.real ((A - A) ∩ Icc (b - u - s) (b - u - m₁)) := by
    have hsub_u : (-u) +ᵥ (A ∩ Icc a (b - m₁)) ⊆
        (A - A) ∩ Icc (b - u - s) (b - u - m₁) := by
      rintro y ⟨w, ⟨hwA, hwa, hwbm⟩, rfl⟩
      simp only [vadd_eq_add, mem_inter_iff, mem_Icc]
      exact ⟨⟨w, hwA, u, huA, by ring⟩, by dsimp only [s]; linarith, by linarith⟩
    have hfin : volume ((A - A) ∩ Icc (b - u - s) (b - u - m₁)) ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp : volume (Icc _ _) ≠ ⊤) (measure_mono inter_subset_right)
    have hm := measureReal_mono hsub_u hfin
    rwa [measureReal_def, measure_vadd, ← measureReal_def] at hm
  have h3 : 2 * (cumMeasure A u - cumMeasure A (u'' + s)) ≤
      volume.real ((A - A) ∩ Icc (b - u - m₁) (b - u'' - s)) := by
    have h := two_mul_cumMeasure_sub_le_diff_inter hA hab hIsub hmax
      (by linarith : 0 ≤ u'' + s) hu''s_u (by linarith : u ≤ x + 1)
    rwa [show b - (u'' + s) = b - u'' - s by ring] at h
  have h4 : volume.real (A ∩ Icc a (b - m₂)) ≤
      volume.real ((A - A) ∩ Icc (b - u'' - s) (b - u'' - m₂)) := by
    have hsub_u'' : (-u'') +ᵥ (A ∩ Icc a (b - m₂)) ⊆
        (A - A) ∩ Icc (b - u'' - s) (b - u'' - m₂) := by
      rintro y ⟨w, ⟨hwA, hwa, hwbm⟩, rfl⟩
      simp only [vadd_eq_add, mem_inter_iff, mem_Icc]
      exact ⟨⟨w, hwA, u'', hu''A, by ring⟩, by dsimp only [s]; linarith, by linarith⟩
    have hfin : volume ((A - A) ∩ Icc (b - u'' - s) (b - u'' - m₂)) ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp : volume (Icc _ _) ≠ ⊤) (measure_mono inter_subset_right)
    have hm := measureReal_mono hsub_u'' hfin
    rwa [measureReal_def, measure_vadd, ← measureReal_def] at hm
  have h5 : 2 * cumMeasure A u'' ≤
      volume.real ((A - A) ∩ Icc (b - u'' - m₂) (b - 1)) := by
    have h := two_mul_volume_real_inter_le_diff_inter hA hab hIsub hmax zero_le_one
      (by linarith : u'' ≤ x + 1)
    rwa [← cumMeasure_eq_volume_real_inter_Icc_of_forall_ge zero_le_one (fun w hw ↦ hmin.2 hw)
      hu''1] at h
  have hsp1 := volume_real_inter_Icc_add (A - A) (a := 1) (c := b - u - s) (b := b - 1)
    (by linarith) (by linarith)
  have hsp2 := volume_real_inter_Icc_add (A - A) (a := b - u - s) (c := b - u - m₁) (b := b - 1)
    (by linarith) (by linarith)
  have hsp3 := volume_real_inter_Icc_add (A - A) (a := b - u - m₁) (c := b - u'' - s)
    (b := b - 1) (by linarith) (by linarith)
  have hsp4 := volume_real_inter_Icc_add (A - A) (a := b - u'' - s) (c := b - u'' - m₂)
    (b := b - 1) (by linarith) (by linarith)
  dsimp only [u, u'', s, m₁, m₂] at hfu_s hfu''_s h1 h2 h3 h4 h5 hsp1 hsp2 hsp3 hsp4
  linarith

/-- Second inequality of the double-boost chain: right-trimming `[a, b]` by `m_A^-(u)` and
`m_A^-(u'')` leaves total mass at least `(b - a) + t - m_A^-(u) - m_A^-(u'')`. -/
theorem two_mul_cumMeasure_add_sub_two_leftEndDiscrepancy_le
    (hA : IsFiniteClosedIntervalUnion A)
    (hmax : intervalDiscrepancy A a b = posDiscrepancy (A ∩ Icc 0 (x + 1))) :
    2 * cumMeasure A (b - 1) + (b - a) + posDiscrepancy (A ∩ Icc 0 (x + 1)) -
        leftEndDiscrepancy A (lastBefore A (x - a)) -
        leftEndDiscrepancy A (lastBefore A 2) ≤
      2 * cumMeasure A (b - 1) +
        volume.real (A ∩ Icc a (b - leftEndDiscrepancy A (lastBefore A (x - a)))) +
        volume.real (A ∩ Icc a (b - leftEndDiscrepancy A (lastBefore A 2))) := by
  have h1 := half_add_sub_le_volume_real_inter_sub_right hmax
    (leftEndDiscrepancy_nonneg hA.volume_ne_top (lastBefore A (x - a)))
  have h2 := half_add_sub_le_volume_real_inter_sub_right hmax
    (leftEndDiscrepancy_nonneg hA.volume_ne_top (lastBefore A 2))
  linarith

/-- Endpoint-discrepancy sum bound `m_A^-(u) + m_A^-(u'') ≤ f(u)` when `2 < u`, using the empty
gap `(u'', v'')` of length at least `b - a ≥ m_A^-(u'')`. -/
theorem leftEndDiscrepancy_add_leftEndDiscrepancy_two_le (hA : IsFiniteClosedIntervalUnion A)
    (hAsf : Set.IsSumFree A) (hmin : IsLeast A 1) (hx1 : 1 ≤ x) (hε : 0 < ε)
    (hH : ∀ w ∈ Icc (x - ε) (x + ε),
      w < cumMeasure A (w - 1) + cumMeasure A w + cumMeasure A (w + 1))
    (hsub : Icc (x - 1 - ε) (x - 1 + ε) ∪ Icc (x + 1 - ε) (x + 1 + ε) ⊆ A)
    (haA : a ∈ A) (hbA : b ∈ A) (hab : a ≤ b) (hIsub : Icc a b ⊆ Icc 0 (x + 1))
    (hmax : intervalDiscrepancy A a b = posDiscrepancy (A ∩ Icc 0 (x + 1)))
    (h2u : 2 < lastBefore A (x - a)) :
    leftEndDiscrepancy A (lastBefore A (x - a)) + leftEndDiscrepancy A (lastBefore A 2) ≤
      cumMeasure A (lastBefore A (x - a)) := by
  let u : ℝ := lastBefore A (x - a)
  let u'' : ℝ := lastBefore A 2
  let v'' : ℝ := firstAfter A 2
  have huA : u ∈ A := lastBefore_sub_mem hA hAsf hmin hx1 hε hH hab hIsub hmax
  have hu''1 : 1 ≤ u'' := one_le_lastBefore_two hmin
  have hu''2 : u'' < 2 := lastBefore_two_lt hA hAsf hmin
  have hv''2 : 2 < v'' := two_lt_firstAfter_two hA hAsf hmin hx1 hε hsub
  have hv''_u : v'' ≤ u := firstAfter_le huA h2u.le
  have hb_le : b ≤ x + 1 := (hIsub ⟨hab, le_rfl⟩).2
  have hg0 := sumsetGapSlack_nonneg hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub hmax
  have hgap2 := (lastBefore_two_and_firstAfter_two_bounds
    hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub hmax).2.2
  have hm_u''_le_gap : leftEndDiscrepancy A u'' ≤ v'' - u'' := by
    have hm_t := leftEndDiscrepancy_le_posDiscrepancy_inter hA.measurableSet hAsf
      (by dsimp only [u''] at *; linarith : 0 ≤ u'')
      (by dsimp only [u''] at *; linarith : u'' ≤ x + 1)
    have ht_s := posDiscrepancy_inter_le_sub hab hmax
    dsimp only [u'', v''] at hgap2 ⊢
    linarith
  have hm_u'' : leftEndDiscrepancy A u'' ≤ cumMeasure A u'' :=
    leftEndDiscrepancy_le_cumMeasure hA.measurableSet hAsf (by dsimp only [u''] at *; linarith)
  have hm_u : leftEndDiscrepancy A u ≤ cumMeasure A u - cumMeasure A u'' := by
    rw [leftEndDiscrepancy_le_iff hA.volume_ne_top u]
    intro r hru
    rcases le_or_gt u'' r with hu''r | hru''
    · have h1 := intervalDiscrepancy_le_volume_real A hru
      have hsp := volume_real_inter_Icc_add A hu''r hru
      have hnn : 0 ≤ volume.real (A ∩ Icc u'' r) := measureReal_nonneg
      have hcum := cumMeasure_sub_eq_volume_real_inter_Icc A
        (by dsimp only [u''] at *; linarith : 0 ≤ u'') (hu''r.trans hru)
      linarith
    · have hadd1 := intervalDiscrepancy_add A hru''.le (hu''2.trans hv''2).le
      have hadd2 := intervalDiscrepancy_add A (hru''.trans (hu''2.trans hv''2)).le hv''_u
      have hd1 : intervalDiscrepancy A r u'' ≤ leftEndDiscrepancy A u'' :=
        intervalDiscrepancy_le_leftEndDiscrepancy hA.volume_ne_top hru''.le
      have hd2 : intervalDiscrepancy A u'' v'' = -(v'' - u'') := by
        rw [intervalDiscrepancy_def,
          volume_real_inter_Icc_eq_zero_of_disjoint_Ioo disjoint_Ioo_lastBefore_firstAfter_two]
        ring
      have hd3 : intervalDiscrepancy A v'' u ≤ cumMeasure A u - cumMeasure A u'' := by
        have hle := intervalDiscrepancy_le_volume_real A hv''_u
        have hcum := cumMeasure_sub_eq_volume_real_inter_Icc A
          (by linarith : 0 ≤ v'') hv''_u
        have hfv'' := cumMeasure_firstAfter_two_eq_lastBefore_two hA hAsf hmin hx1 hε hsub
        dsimp only [u'', v''] at hcum ⊢
        linarith
      linarith
  linarith

/-- Third inequality of the double-boost chain: when `2 < lastBefore A (x - a)`,
`2 f(b - 1) + (b - a) + t - f(lastBefore A (x - a)) ≤ |(A - A) ∩ [1, b - 1]|`. -/
theorem two_mul_cumMeasure_add_sub_cumMeasure_le_diff (hA : IsFiniteClosedIntervalUnion A)
    (hAsf : Set.IsSumFree A) (hmin : IsLeast A 1) (hx1 : 1 ≤ x) (hε : 0 < ε)
    (hH : ∀ w ∈ Icc (x - ε) (x + ε),
      w < cumMeasure A (w - 1) + cumMeasure A w + cumMeasure A (w + 1))
    (hsub : Icc (x - 1 - ε) (x - 1 + ε) ∪ Icc (x + 1 - ε) (x + 1 + ε) ⊆ A)
    (haA : a ∈ A) (hbA : b ∈ A) (hab : a ≤ b) (hIsub : Icc a b ⊆ Icc 0 (x + 1))
    (hmax : intervalDiscrepancy A a b = posDiscrepancy (A ∩ Icc 0 (x + 1)))
    (h2u : 2 < lastBefore A (x - a)) :
    2 * cumMeasure A (b - 1) + (b - a) + posDiscrepancy (A ∩ Icc 0 (x + 1)) -
        cumMeasure A (lastBefore A (x - a)) ≤
      volume.real ((A - A) ∩ Icc 1 (b - 1)) := by
  have h1 := two_mul_cumMeasure_add_two_inter_le_diff hA hAsf hmin hx1 hε hH hsub haA hbA hab
    hIsub hmax h2u
  have h2 := two_mul_cumMeasure_add_sub_two_leftEndDiscrepancy_le hA hmax
  have h3 := leftEndDiscrepancy_add_leftEndDiscrepancy_two_le hA hAsf hmin hx1 hε hH hsub haA hbA
    hab hIsub hmax h2u
  linarith

/-- Combined three-inequality chain of the double-boost difference-set lower bound under
`2 < lastBefore A (x - a)`. -/
theorem double_boost_diff_inter_bounds (hA : IsFiniteClosedIntervalUnion A)
    (hAsf : Set.IsSumFree A) (hmin : IsLeast A 1) (hx1 : 1 ≤ x) (hε : 0 < ε)
    (hH : ∀ w ∈ Icc (x - ε) (x + ε),
      w < cumMeasure A (w - 1) + cumMeasure A w + cumMeasure A (w + 1))
    (hsub : Icc (x - 1 - ε) (x - 1 + ε) ∪ Icc (x + 1 - ε) (x + 1 + ε) ⊆ A)
    (haA : a ∈ A) (hbA : b ∈ A) (hab : a ≤ b) (hIsub : Icc a b ⊆ Icc 0 (x + 1))
    (hmax : intervalDiscrepancy A a b = posDiscrepancy (A ∩ Icc 0 (x + 1)))
    (h2u : 2 < lastBefore A (x - a)) :
    let m₁ := leftEndDiscrepancy A (lastBefore A (x - a))
    let m₂ := leftEndDiscrepancy A (lastBefore A 2)
    2 * cumMeasure A (b - 1) + volume.real (A ∩ Icc a (b - m₁)) +
        volume.real (A ∩ Icc a (b - m₂)) ≤
      volume.real ((A - A) ∩ Icc 1 (b - 1)) ∧
    2 * cumMeasure A (b - 1) + (b - a) + posDiscrepancy (A ∩ Icc 0 (x + 1)) - m₁ - m₂ ≤
      2 * cumMeasure A (b - 1) + volume.real (A ∩ Icc a (b - m₁)) +
        volume.real (A ∩ Icc a (b - m₂)) ∧
    2 * cumMeasure A (b - 1) + (b - a) + posDiscrepancy (A ∩ Icc 0 (x + 1)) -
        cumMeasure A (lastBefore A (x - a)) ≤
      2 * cumMeasure A (b - 1) + (b - a) + posDiscrepancy (A ∩ Icc 0 (x + 1)) - m₁ - m₂ := by
  have h1 := two_mul_cumMeasure_add_two_inter_le_diff hA hAsf hmin hx1 hε hH hsub haA hbA hab
    hIsub hmax h2u
  have h2 := two_mul_cumMeasure_add_sub_two_leftEndDiscrepancy_le hA hmax
  have h3 := leftEndDiscrepancy_add_leftEndDiscrepancy_two_le hA hAsf hmin hx1 hε hH hsub haA hbA
    hab hIsub hmax h2u
  exact ⟨h1, h2, by linarith⟩

/-- The gap endpoint `lastBefore A (x - a)` satisfies `lastBefore A (x - a) < 2`, and hence
coincides with `lastBefore A 2` while `firstAfter A (x - a)` coincides with `firstAfter A 2`. -/
theorem lastBefore_lt_two_and_eq (hA : IsFiniteClosedIntervalUnion A) (hAsf : Set.IsSumFree A)
    (hmin : IsLeast A 1) (hx1 : 1 ≤ x) (hε : 0 < ε)
    (hH : ∀ w ∈ Icc (x - ε) (x + ε),
      w < cumMeasure A (w - 1) + cumMeasure A w + cumMeasure A (w + 1))
    (hsub : Icc (x - 1 - ε) (x - 1 + ε) ∪ Icc (x + 1 - ε) (x + 1 + ε) ⊆ A)
    (haA : a ∈ A) (hbA : b ∈ A) (hab : a ≤ b) (hIsub : Icc a b ⊆ Icc 0 (x + 1))
    (hmax : intervalDiscrepancy A a b = posDiscrepancy (A ∩ Icc 0 (x + 1))) :
    lastBefore A (x - a) < 2 ∧
      lastBefore A (x - a) = lastBefore A 2 ∧
      firstAfter A (x - a) = firstAfter A 2 := by
  let u : ℝ := lastBefore A (x - a)
  let v : ℝ := firstAfter A (x - a)
  let u'' : ℝ := lastBefore A 2
  let v'' : ℝ := firstAfter A 2
  let s : ℝ := b - a
  let t : ℝ := posDiscrepancy (A ∩ Icc 0 (x + 1))
  let g : ℝ := sumsetGapSlack A x a
  have huA : u ∈ A := lastBefore_sub_mem hA hAsf hmin hx1 hε hH hab hIsub hmax
  have hy3 := three_lt_add_one_sub hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub hmax
  have hu_lt2 : u < 2 := by
    by_contra h2u_le
    rw [not_lt] at h2u_le
    have h2u : 2 < u := lt_of_le_of_ne h2u_le fun heq ↦
      two_notMem_of_isSumFree hAsf hmin.1 (heq ▸ huA)
    have ha2 := two_lt_left_endpoint hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub hmax
    have hb_xm1 := right_endpoint_lt_sub_one hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub hmax
    have hy_lt := sub_lt_three_add_length hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub hmax
    have ht_half := one_half_lt_posDiscrepancy_inter hA hAsf hmin hx1 hε hH hsub haA hbA hab
      hIsub hmax
    have ht_s : t ≤ s := posDiscrepancy_inter_le_sub hab hmax
    have hg0 : 0 ≤ g := sumsetGapSlack_nonneg hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub hmax
    have htrip := lt_triple_cumMeasure hε hH
    have hdb := two_mul_cumMeasure_add_sub_cumMeasure_le_diff hA hAsf hmin hx1 hε hH hsub haA hbA
      hab hIsub hmax h2u
    have hsf := volume_real_diff_inter_add_inter_le hA.isCompact hAsf (by linarith : 1 ≤ b - 1)
    rw [← cumMeasure_eq_volume_real_inter_Icc_of_forall_ge zero_le_one (fun w hw ↦ hmin.2 hw)
      (by linarith : 1 ≤ b - 1)] at hsf
    have hlen2 := volume_real_inter_Icc_le_one_of_isSumFree hA.measurableSet hAsf hmin.1
      (a := b - 1) (b := b + 1) (by linarith)
    rw [← cumMeasure_sub_eq_volume_real_inter_Icc A (by linarith : 0 ≤ b - 1)
      (by linarith : b - 1 ≤ b + 1)] at hlen2
    have h3fb1 : 3 * cumMeasure A (b + 1) ≤ a + 1 - t + cumMeasure A u := by
      dsimp only [u, s, t] at hdb ⊢
      linarith
    have hne : (A ∩ Icc (b + 1) x).Nonempty := by
      by_contra hem
      have hfx_eq : cumMeasure A x = cumMeasure A (b + 1) := by
        have h := cumMeasure_sub_eq_volume_real_inter_Icc A (by linarith : 0 ≤ b + 1)
          (by linarith : b + 1 ≤ x)
        rw [Set.not_nonempty_iff_eq_empty.mp hem, measureReal_empty] at h
        linarith
      have hfxm1_le : cumMeasure A (x - 1) ≤ cumMeasure A (b + 1) :=
        cumMeasure_mono A (by linarith)
      have hfxp1_le : cumMeasure A (x + 1) - cumMeasure A x ≤ 1 := by
        simpa using cumMeasure_sub_le A (by linarith : x ≤ x + 1)
      have hv''_u : v'' ≤ u := firstAfter_le huA h2u.le
      have hu''1 : 1 ≤ u'' := one_le_lastBefore_two hmin
      have hu''_v'' : u'' ≤ v'' :=
        (lastBefore_two_lt hA hAsf hmin).le.trans
          (two_lt_firstAfter_two hA hAsf hmin hx1 hε hsub).le
      have hsp1 := volume_real_inter_Icc_add A hu''1 (hu''_v''.trans hv''_u)
      have hsp2 := volume_real_inter_Icc_add A hu''_v'' hv''_u
      have hz_gap : volume.real (A ∩ Icc u'' v'') = 0 :=
        volume_real_inter_Icc_eq_zero_of_disjoint_Ioo disjoint_Ioo_lastBefore_firstAfter_two
      have hle1 : volume.real (A ∩ Icc 1 u'') ≤ u'' - 1 := volume_real_inter_Icc_le A hu''1
      have hle2 : volume.real (A ∩ Icc v'' u) ≤ u - v'' := volume_real_inter_Icc_le A hv''_u
      have hfu_eq : cumMeasure A u = volume.real (A ∩ Icc 1 u) :=
        cumMeasure_eq_volume_real_inter_Icc_of_forall_ge zero_le_one (fun w hw ↦ hmin.2 hw)
          (hu''1.trans (hu''_v''.trans hv''_u))
      have hgap2 := (lastBefore_two_and_firstAfter_two_bounds
        hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub hmax).2.2
      have hu_lt := lastBefore_sub_lt hA hAsf hmin hx1 hε hH hab hIsub hmax
      dsimp only [u, u'', v'', s, t, g] at *
      linarith
    have hbm := volume_real_diff_bm_pack hA.isCompact hAsf hne ⟨a, haA, le_rfl, hab⟩
      (L := 1) (R := x - a) (by linarith) le_rfl
    rw [← cumMeasure_sub_eq_volume_real_inter_Icc A (by linarith : 0 ≤ b + 1)
        (by linarith : b + 1 ≤ x),
      volume_real_inter_Icc_eq_half_add hmax,
      ← cumMeasure_eq_volume_real_inter_Icc_of_forall_ge zero_le_one (fun w hw ↦ hmin.2 hw)
        (by linarith : 1 ≤ x - a)] at hbm
    have hu_le_xa : cumMeasure A u ≤ cumMeasure A (x - a) :=
      cumMeasure_mono A (lastBefore_sub_lt hA hAsf hmin hx1 hε hH hab hIsub hmax).le
    have hfxm1_le : cumMeasure A (x - 1) ≤ cumMeasure A (b + 1) :=
      cumMeasure_mono A (by linarith)
    have hxp1_b1 := volume_real_inter_Icc_le_one_of_isSumFree hA.measurableSet hAsf hmin.1
      (a := b + 1) (b := x + 1) (by linarith)
    rw [← cumMeasure_sub_eq_volume_real_inter_Icc A (by linarith : 0 ≤ b + 1)
      (by linarith : b + 1 ≤ x + 1)] at hxp1_b1
    dsimp only [u, s, t] at *
    linarith
  have hu_eq : u = u'' := by
    refine le_antisymm (le_lastBefore huA hu_lt2.le) ?_
    exact le_lastBefore (lastBefore_two_mem hA hmin)
      ((lastBefore_two_lt hA hAsf hmin).le.trans (by linarith))
  have hv_eq : v = v'' := by
    have hvA : v ∈ A := firstAfter_sub_mem hA hmin hε hsub haA
    have hv_gt := sub_lt_firstAfter_sub hA hAsf hmin hx1 hε hH hsub haA hab hmax
    have hs1 := sub_lt_one hA hAsf hmin hIsub hmax
    refine le_antisymm ?_ (firstAfter_le hvA (by linarith))
    have hv''A : v'' ∈ A := firstAfter_two_mem hA hx1 hε hsub
    have hv''2 : 2 < v'' := two_lt_firstAfter_two hA hAsf hmin hx1 hε hsub
    have hxa_lt_v'' : x - a < v'' := by
      by_contra hle
      have hv''_le_u : v'' ≤ u := le_lastBefore hv''A (not_lt.mp hle)
      dsimp only [u, v''] at hu_lt2 hv''2 hv''_le_u
      linarith
    exact firstAfter_le hv''A hxa_lt_v''.le
  exact ⟨hu_lt2, hu_eq, hv_eq⟩

/-! ### Final three-case inequality and Section 4 contradiction -/

/-- Preparatory triple bound `f(x - 1) + f(a - 2) + f(x + 1) ≤ x + t + f(2) - 3` proved across
the three cases `y < v`, `v ≤ y ∧ v' ≤ v + a`, and `v ≤ y ∧ v + a < v'`. -/
theorem cumMeasure_triple_prep_le (hA : IsFiniteClosedIntervalUnion A) (hAsf : Set.IsSumFree A)
    (hmin : IsLeast A 1) (hx1 : 1 ≤ x) (hε : 0 < ε)
    (hH : ∀ w ∈ Icc (x - ε) (x + ε),
      w < cumMeasure A (w - 1) + cumMeasure A w + cumMeasure A (w + 1))
    (hsub : Icc (x - 1 - ε) (x - 1 + ε) ∪ Icc (x + 1 - ε) (x + 1 + ε) ⊆ A)
    (haA : a ∈ A) (hbA : b ∈ A) (hab : a ≤ b) (hIsub : Icc a b ⊆ Icc 0 (x + 1))
    (hmax : intervalDiscrepancy A a b = posDiscrepancy (A ∩ Icc 0 (x + 1))) :
    cumMeasure A (x - 1) + cumMeasure A (a - 2) + cumMeasure A (x + 1) ≤
      x + posDiscrepancy (A ∩ Icc 0 (x + 1)) + cumMeasure A 2 - 3 := by
  let y : ℝ := x + 1 - a
  let u : ℝ := lastBefore A (x - a)
  let v : ℝ := firstAfter A (x - a)
  let u' : ℝ := lastBefore A x
  let v' : ℝ := firstAfter A x
  let s : ℝ := b - a
  let t : ℝ := posDiscrepancy (A ∩ Icc 0 (x + 1))
  have ha1 := one_le_left_endpoint hmin haA
  have hy3 : 3 < y := three_lt_add_one_sub hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub hmax
  have hs1 : s < 1 := sub_lt_one hA hAsf hmin hIsub hmax
  have ht_s : t ≤ s := posDiscrepancy_inter_le_sub hab hmax
  obtain ⟨hu_lt2, _, _⟩ :=
    lastBefore_lt_two_and_eq hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub hmax
  have hv_gt := sub_lt_firstAfter_sub hA hAsf hmin hx1 hε hH hsub haA hab hmax
  have hv_sub_u := one_le_firstAfter_sub_lastBefore hA hAsf hmin hx1 hε hH hsub haA hab hIsub hmax
  have hxa_lt_v : x - a < v := by dsimp only [v, s] at hv_gt hs1 ⊢; linarith
  have hf2_u : cumMeasure A 2 = cumMeasure A u :=
    cumMeasure_eq_lastBefore_of_mem_Icc hA hAsf hmin hx1 hε hH hab hIsub hmax
      ⟨hu_lt2.le, by dsimp only [y] at hy3; linarith⟩
  have hfv_u : cumMeasure A v = cumMeasure A u :=
    cumMeasure_firstAfter_eq_lastBefore hA hAsf hmin hx1 hε hH hsub haA hab hIsub hmax
  have hfv'_u' : cumMeasure A v' = cumMeasure A u' :=
    cumMeasure_firstAfter_x_eq_lastBefore_x hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub hmax
  have hgap_x : 1 ≤ v' - u' :=
    one_le_firstAfter_x_sub_lastBefore_x hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub hmax
  have hxm1_u' : x - 1 ≤ u' := sub_one_le_lastBefore_x hε hsub
  have hv'_xp1 : v' ≤ x + 1 := firstAfter_x_le_add_one hε hsub
  have hdiff := diff_eq_sub_one hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub hmax
  rcases lt_or_ge y v with hyv | hvy
  · have hfy_u : cumMeasure A y = cumMeasure A u :=
      cumMeasure_eq_lastBefore_of_mem_Icc hA hAsf hmin hx1 hε hH hab hIsub hmax
        ⟨by dsimp only [y] at hy3; linarith, hyv.le⟩
    have hbm := volume_real_diff_bm_pack hA.isCompact hAsf
      ⟨x + 1, add_one_mem hε hsub, hv'_xp1, le_rfl⟩
      ⟨x - 1, sub_one_mem hε hsub, le_rfl, hxm1_u'⟩
      (L := 1) (R := 2) (by linarith) (by linarith)
    rw [← cumMeasure_sub_eq_volume_real_inter_Icc A (by linarith : 0 ≤ v') hv'_xp1,
      ← cumMeasure_sub_eq_volume_real_inter_Icc A (by linarith : 0 ≤ x - 1) hxm1_u',
      ← cumMeasure_eq_volume_real_inter_Icc_of_forall_ge zero_le_one (fun w hw ↦ hmin.2 hw)
        (by norm_num : (1 : ℝ) ≤ 2)] at hbm
    dsimp only [y, u, u', v', t] at hdiff hf2_u hfy_u hfv'_u' hbm hy3 ⊢
    linarith
  · have hva_ineq :
        cumMeasure A (v + a) - cumMeasure A (x - 1) + cumMeasure A (v - y + 2) ≤ v + a - x := by
      rcases le_or_gt v' (v + a) with hv'_va | hva_v'
      · have hbm := volume_real_diff_bm_pack hA.isCompact hAsf
          ⟨v', firstAfter_x_mem hA hε hsub, le_rfl, hv'_va⟩
          ⟨x - 1, sub_one_mem hε hsub, le_rfl, hxm1_u'⟩
          (L := 1) (R := v - y + 2) (by linarith) (by dsimp only [y]; linarith)
        rw [← cumMeasure_sub_eq_volume_real_inter_Icc A (by linarith : 0 ≤ v') hv'_va,
          ← cumMeasure_sub_eq_volume_real_inter_Icc A (by linarith : 0 ≤ x - 1) hxm1_u',
          ← cumMeasure_eq_volume_real_inter_Icc_of_forall_ge zero_le_one (fun w hw ↦ hmin.2 hw)
            (by dsimp only [y]; linarith : 1 ≤ v - y + 2)] at hbm
        dsimp only [y, u', v'] at hfv'_u' hbm ⊢
        linarith
      · have hu'_x : u' < x :=
          lastBefore_x_lt hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub hmax
        have hfva_x : cumMeasure A (v + a) = cumMeasure A x := by
          rw [cumMeasure_eq_lastBefore_x_of_mem_Icc hx1 hε hsub
              ⟨by dsimp only [y] at hvy; linarith, hva_v'.le⟩,
            cumMeasure_eq_lastBefore_x hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub hmax]
        have hs_le_yv : s ≤ y - v := by
          by_contra hyv_lt
          rw [not_le] at hyv_lt
          have hvA : v ∈ A := firstAfter_sub_mem hA hmin hε hsub haA
          have hvadd := volume_real_inter_Icc_le_sdiff_add_of_isSumFree hAsf hvA a (a + y - v)
          rw [show v + (a + y - v) = x + 1 by dsimp only [y]; ring] at hvadd
          have hsp_va := measureReal_inter_add_sdiff (μ := volume) (s := Icc (v + a) (x + 1))
            (t := A) hA.measurableSet (by simp)
          rw [inter_comm, Real.volume_real_Icc_of_le (by dsimp only [y] at hvy; linarith),
            ← cumMeasure_sub_eq_volume_real_inter_Icc A (by linarith : 0 ≤ v + a)
              (by dsimp only [y] at hvy; linarith)] at hsp_va
          have hfxp1 := one_sub_posDiscrepancy_lt_cumMeasure_sub hA hAsf hmin hx1 hε hH
          have hsp_ab := volume_real_inter_Icc_add A (a := a) (c := a + y - v) (b := b)
            (by dsimp only [y] at hvy; linarith) (by dsimp only [s] at hyv_lt; linarith)
          rw [volume_real_inter_Icc_eq_half_add hmax] at hsp_ab
          have hlen_rem := volume_real_inter_Icc_le A (a := a + y - v) (b := b)
            (by dsimp only [s] at hyv_lt; linarith)
          dsimp only [y, s, t] at hvadd hsp_va hfxp1 hsp_ab hlen_rem hs1 ht_s hfva_x
          linarith
        have hu'_lt_ub1 := lastBefore_x_lt_lastBefore_add_right_sub_one
          hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub hmax
        have hu'_eq_xm1 : u' = x - 1 := by
          dsimp only [y, u, v, u', s] at hxm1_u' hu'_lt_ub1 hv_sub_u hs_le_yv ⊢
          linarith
        have hfx_xm1 : cumMeasure A x = cumMeasure A (x - 1) := by
          rw [cumMeasure_eq_lastBefore_x hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub hmax]
          exact congrArg (cumMeasure A) hu'_eq_xm1
        have hfv2 : cumMeasure A (v - y + 2) ≤ 1 - (y - v) := by
          rw [cumMeasure_eq_volume_real_inter_Icc_of_forall_ge zero_le_one (fun w hw ↦ hmin.2 hw)
            (by dsimp only [y]; linarith : 1 ≤ v - y + 2)]
          exact (volume_real_inter_Icc_le A (by dsimp only [y]; linarith)).trans_eq (by ring)
        dsimp only [y] at hfva_x hfx_xm1 hfv2 ⊢
        linarith
    have hy0 : leftEndDiscrepancy A y = 0 := by
      refine leftEndDiscrepancy_eq_zero_of_mem hA hAsf (by dsimp only [y] at hy3; linarith)
        (by dsimp only [y]; linarith) hab hIsub hmax ?_
      left
      rw [show a + y = x + 1 by dsimp only [y]; ring]
      exact add_one_mem hε hsub
    have hsum := two_mul_cumMeasure_sub_le_sum_inter_of_eq_zero hA hab hIsub hmax
      (by linarith : 0 ≤ v) hvy (by dsimp only [y]; linarith : y ≤ x + 1) hy0
    rw [show a + v = v + a by ring, show a + y = x + 1 by dsimp only [y]; ring] at hsum
    have hsf_sum := volume_real_sum_inter_add_inter_le hA.isCompact hAsf
      (by dsimp only [y] at hvy; linarith : v + a ≤ x + 1)
    rw [← cumMeasure_sub_eq_volume_real_inter_Icc A (by linarith : 0 ≤ v + a)
      (by dsimp only [y] at hvy; linarith : v + a ≤ x + 1)] at hsf_sum
    have hf_mono : cumMeasure A (u - (y - 3)) ≤ cumMeasure A (v - y + 2) :=
      cumMeasure_mono A (by linarith)
    have hf_sub : cumMeasure A u - cumMeasure A (u - (y - 3)) ≤ y - 3 := by
      simpa using cumMeasure_sub_le A (by linarith : u - (y - 3) ≤ u)
    dsimp only [y, u, v, t] at hdiff hf2_u hfv_u hva_ineq hsum hsf_sum hf_mono hf_sub ⊢
    linarith

/-- Under the standing discrepancy-maximizing interval hypotheses for a local triple-sum
violation on a sum-free finite union of closed intervals with minimum `1`, a contradiction
ensues. -/
theorem false_of_max_intervalDiscrepancy_triple_gt (hA : IsFiniteClosedIntervalUnion A)
    (hAsf : Set.IsSumFree A) (hmin : IsLeast A 1) (hx1 : 1 ≤ x) (hε : 0 < ε)
    (hH : ∀ w ∈ Icc (x - ε) (x + ε),
      w < cumMeasure A (w - 1) + cumMeasure A w + cumMeasure A (w + 1))
    (hsub : Icc (x - 1 - ε) (x - 1 + ε) ∪ Icc (x + 1 - ε) (x + 1 + ε) ⊆ A)
    (haA : a ∈ A) (hbA : b ∈ A) (hab : a ≤ b) (hIsub : Icc a b ⊆ Icc 0 (x + 1))
    (hmax : intervalDiscrepancy A a b = posDiscrepancy (A ∩ Icc 0 (x + 1))) :
    False := by
  let w : ℝ := prevBlockReach A a
  let u : ℝ := lastBefore A (x - a)
  let s : ℝ := b - a
  let t : ℝ := posDiscrepancy (A ∩ Icc 0 (x + 1))
  have ha2 := two_lt_left_endpoint hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub hmax
  have hb_xm1 := right_endpoint_lt_sub_one hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub hmax
  have hs1 : s < 1 := sub_lt_one hA hAsf hmin hIsub hmax
  have ht_s : t ≤ s := posDiscrepancy_inter_le_sub hab hmax
  have hw0 : 0 ≤ w := prevBlockReach_nonneg hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub hmax
  have hw1 : w ≤ 1 := prevBlockReach_le_one hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub hmax
  have hwA : a - 2 + w ∈ A :=
    sub_two_add_prevBlockReach_mem hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub hmax
  have hprep := cumMeasure_triple_prep_le hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub hmax
  have hwineq := cumMeasure_a_sub_le_one_sub hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub hmax
  have hvadd_w := volume_real_inter_Icc_le_sdiff_add_of_isSumFree hAsf hwA (2 - w) 2
  have hsdiff_sub : Icc ((a - 2 + w) + (2 - w)) ((a - 2 + w) + 2) \ A ⊆ Icc a (a + 1) \ A :=
    sdiff_subset_sdiff_left (Icc_subset_Icc (by linarith) (by linarith))
  have hfin_a1 : volume (Icc a (a + 1) \ A) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp : volume (Icc a (a + 1)) ≠ ⊤) (measure_mono sdiff_subset)
  have hm_w := hvadd_w.trans (measureReal_mono hsdiff_sub hfin_a1)
  rw [← cumMeasure_sub_eq_volume_real_inter_Icc A (by linarith : 0 ≤ 2 - w)
    (by linarith : 2 - w ≤ 2)] at hm_w
  have hsp_a1 := measureReal_inter_add_sdiff (μ := volume) (s := Icc a (a + 1)) (t := A)
    hA.measurableSet (by simp)
  rw [inter_comm, Real.volume_real_Icc_of_le (by linarith : a ≤ a + 1),
    volume_real_inter_Icc_add A hab (by dsimp only [s] at hs1; linarith : b ≤ a + 1),
    volume_real_inter_Icc_eq_half_add hmax,
    ← cumMeasure_sub_eq_volume_real_inter_Icc A (by linarith : 0 ≤ b)
      (by dsimp only [s] at hs1; linarith : b ≤ a + 1)] at hsp_a1
  have hfb_fa := volume_real_inter_Icc_eq_half_add hmax
  rw [← cumMeasure_sub_eq_volume_real_inter_Icc A (by linarith : 0 ≤ a) hab] at hfb_fa
  have hvadd_1 := volume_real_inter_Icc_le_sdiff_add_of_isSumFree hAsf hmin.1 a b
  rw [show 1 + a = a + 1 by ring, show 1 + b = b + 1 by ring,
    volume_real_inter_Icc_eq_half_add hmax] at hvadd_1
  have hsp_ab1 := measureReal_inter_add_sdiff (μ := volume) (s := Icc (a + 1) (b + 1)) (t := A)
    hA.measurableSet (by simp)
  rw [inter_comm, Real.volume_real_Icc_of_le (by linarith : a + 1 ≤ b + 1),
    ← cumMeasure_sub_eq_volume_real_inter_Icc A (by linarith : 0 ≤ a + 1)
      (by linarith : a + 1 ≤ b + 1)] at hsp_ab1
  have hu_lt2 := (lastBefore_lt_two_and_eq
    hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub hmax).1
  have hdj_ub1 := (Icc_subset_and_disjoint_lastBefore_add_right_sub_one
    hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub hmax).2
  have hdj_b1x : Disjoint A (Ioo (b + 1) x) :=
    hdj_ub1.mono_right (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left (by linarith)))
  have hfx_b1 : cumMeasure A x = cumMeasure A (b + 1) := by
    have h := cumMeasure_sub_eq_volume_real_inter_Icc A (by linarith : 0 ≤ b + 1)
      (by linarith : b + 1 ≤ x)
    rw [volume_real_inter_Icc_eq_zero_of_disjoint_Ioo hdj_b1x] at h
    linarith
  have htrip := lt_triple_cumMeasure hε hH
  dsimp only [w, s, t] at hprep hwineq hm_w hsp_a1 hfb_fa hvadd_1 hsp_ab1 hs1 ht_s
  linarith

end

/-! ### Triple cumulative-measure inequality and open product-free `< 1 / 3` theorem -/

/-- Triple cumulative-measure inequality for a sum-free finite union of closed intervals `A` with
minimum `1`: for every `u ≥ 0`, `f(u - 1) + f(u) + f(u + 1) ≤ u`. -/
theorem cumMeasure_triple_sum_le_of_isFiniteClosedIntervalUnion {A : Set ℝ}
    (hA : IsFiniteClosedIntervalUnion A) (hAsf : Set.IsSumFree A) (hmin : IsLeast A 1)
    {u : ℝ} (hu : 0 ≤ u) :
    cumMeasure A (u - 1) + cumMeasure A u + cumMeasure A (u + 1) ≤ u := by
  rcases lt_or_ge u 1 with hu1 | hu1
  · have h1 : cumMeasure A (u - 1) = 0 := cumMeasure_of_nonpos A (by linarith)
    have h2 : cumMeasure A u = 0 :=
      cumMeasure_eq_zero_of_forall_ge zero_le_one (fun w hw ↦ hmin.2 hw) hu1.le
    have h3 : cumMeasure A (u + 1) ≤ u := by
      rw [cumMeasure_eq_volume_real_inter_Icc_of_forall_ge zero_le_one (fun w hw ↦ hmin.2 hw)
        (by linarith : 1 ≤ u + 1)]
      exact (volume_real_inter_Icc_le A (by linarith)).trans_eq (by ring)
    linarith
  · by_contra hgt
    rw [not_le] at hgt
    obtain ⟨x, ε, hx1, hε, hH, hsub⟩ :=
      exists_interval_neighborhood_of_triple_gt hA hAsf hmin hu1 hgt
    obtain ⟨a, haA, b, hbA, hab, hIsub, hmax⟩ :=
      exists_isMax_intervalDiscrepancy_on_Icc hA hmin hx1
    exact false_of_max_intervalDiscrepancy_triple_gt
      hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub hmax

/-- Triple cumulative-measure inequality for any measurable sum-free subset `A ⊆ ℝ` with least
element `1`: for every `u ≥ 0`, `f(u - 1) + f(u) + f(u + 1) ≤ u`. -/
theorem cumMeasure_triple_sum_le {A : Set ℝ} (hAm : MeasurableSet A) (hAsf : Set.IsSumFree A)
    (hmin : IsLeast A 1) {u : ℝ} (hu : 0 ≤ u) :
    cumMeasure A (u - 1) + cumMeasure A u + cumMeasure A (u + 1) ≤ u := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨K, _, hKc, hKsf, hKmin, hK_approx⟩ :=
    exists_isCompact_isSumFree_subset hAm hAsf hmin (u + 1) (by positivity : 0 < ε / 3)
  obtain ⟨F, hKF, hFu, hFsf, hFmin, _⟩ :=
    exists_isFiniteClosedIntervalUnion_isSumFree_superset hKc hKsf hKmin hε
  have hstep : ∀ w : ℝ, w ≤ u + 1 → cumMeasure A w - ε / 3 ≤ cumMeasure F w := by
    intro w hw
    rcases lt_or_ge w 0 with hw0 | hw0
    · rw [cumMeasure_of_nonpos A hw0.le]
      linarith [cumMeasure_nonneg F w]
    · exact (hK_approx w ⟨hw0, hw⟩).trans (cumMeasure_mono_set hKF w)
  have h1 := hstep (u - 1) (by linarith)
  have h2 := hstep u (by linarith)
  have h3 := hstep (u + 1) le_rfl
  have hF := cumMeasure_triple_sum_le_of_isFiniteClosedIntervalUnion hFu hFsf hFmin hu
  linarith

/-- Rescaled triple cumulative-measure inequality for any measurable sum-free subset `A ⊆ ℝ` with
positive least element `δ > 0`: for every `u ≥ 0`, `f(u - δ) + f(u) + f(u + δ) ≤ u`. -/
theorem cumMeasure_triple_sum_le_of_isLeast {A : Set ℝ} (hAm : MeasurableSet A)
    (hAsf : Set.IsSumFree A) {δ : ℝ} (hδ : 0 < δ) (hmin : IsLeast A δ) {u : ℝ} (hu : 0 ≤ u) :
    cumMeasure A (u - δ) + cumMeasure A u + cumMeasure A (u + δ) ≤ u := by
  let A₁ : Set ℝ := δ⁻¹ • A
  have hA₁_pre : A₁ = (fun y : ℝ ↦ δ * y) ⁻¹' A := by
    ext y
    simp only [A₁, mem_smul_set, smul_eq_mul, mem_preimage]
    exact ⟨fun ⟨w, hwA, hwy⟩ ↦ by
        have h : δ * y = w := by
          rw [← hwy, ← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul]
        exact h ▸ hwA,
      fun hδy ↦ ⟨δ * y, hδy, by rw [← mul_assoc, inv_mul_cancel₀ hδ.ne', one_mul]⟩⟩
  have hA₁m : MeasurableSet A₁ := by
    rw [hA₁_pre]
    exact hAm.preimage (continuous_const.mul continuous_id).measurable
  obtain ⟨hA₁sf, hA₁min⟩ := isSumFree_and_isLeast_one_inv_smul hδ hAsf hmin
  have htrip := cumMeasure_triple_sum_le hA₁m hA₁sf hA₁min (div_nonneg hu hδ.le)
  rw [cumMeasure_inv_smul hδ, cumMeasure_inv_smul hδ, cumMeasure_inv_smul hδ,
    show δ * (u / δ - 1) = u - δ by field_simp,
    show δ * (u / δ) = u by field_simp,
    show δ * (u / δ + 1) = u + δ by field_simp] at htrip
  have hmul := mul_le_mul_of_nonneg_left htrip hδ.le
  rw [show δ * (δ⁻¹ * cumMeasure A (u - δ) + δ⁻¹ * cumMeasure A u + δ⁻¹ * cumMeasure A (u + δ)) =
      cumMeasure A (u - δ) + cumMeasure A u + cumMeasure A (u + δ) by field_simp,
    mul_div_cancel₀ _ hδ.ne'] at hmul
  exact hmul

/-- Lebesgue-measurable extension of `cumMeasure_triple_sum_le`: for any Lebesgue measurable
(`NullMeasurableSet A volume`) sum-free subset `A ⊆ ℝ` with least element `1` and any `u ≥ 0`,
`cumMeasure A (u - 1) + cumMeasure A u + cumMeasure A (u + 1) ≤ u`. -/
theorem cumMeasure_triple_sum_le_of_nullMeasurableSet {A : Set ℝ}
    (hAm : NullMeasurableSet A volume) (hAsf : Set.IsSumFree A) (hmin : IsLeast A 1)
    {u : ℝ} (hu : 0 ≤ u) :
    cumMeasure A (u - 1) + cumMeasure A u + cumMeasure A (u + 1) ≤ u := by
  obtain ⟨B₀, hB₀A, hB₀m, hB₀ae⟩ := hAm.exists_measurable_subset_ae_eq
  let B : Set ℝ := B₀ ∪ {1}
  have hBA : B ⊆ A := union_subset hB₀A (singleton_subset_iff.mpr hmin.1)
  have hBm : MeasurableSet B := hB₀m.union (measurableSet_singleton 1)
  have hBsf : Set.IsSumFree B := fun _ hx _ hy hxy ↦ hAsf (hBA hx) (hBA hy) (hBA hxy)
  have hBmin : IsLeast B 1 := ⟨Or.inr rfl, fun x hx ↦ hmin.2 (hBA hx)⟩
  have hB₀_null : volume (A \ B₀) = 0 := (MeasureTheory.ae_eq_set.mp hB₀ae).2
  have hcum_eq : ∀ w : ℝ, cumMeasure B w = cumMeasure A w := fun w ↦ by
    refine le_antisymm (cumMeasure_mono_set hBA w) ?_
    rw [cumMeasure_def, cumMeasure_def, measureReal_def, measureReal_def]
    refine ENNReal.toReal_mono (ne_top_of_le_ne_top (by simp : volume (Icc (0 : ℝ) w) ≠ ⊤)
      (measure_mono inter_subset_right)) ?_
    calc
      volume (A ∩ Icc 0 w) ≤ volume ((B ∩ Icc 0 w) ∪ (A \ B₀)) :=
        measure_mono fun y ⟨hyA, hyI⟩ ↦ by
          by_cases hyB₀ : y ∈ B₀
          · exact Or.inl ⟨Or.inl hyB₀, hyI⟩
          · exact Or.inr ⟨hyA, hyB₀⟩
      _ ≤ volume (B ∩ Icc 0 w) + volume (A \ B₀) := measure_union_le _ _
      _ = volume (B ∩ Icc 0 w) := by rw [hB₀_null, add_zero]
  rw [← hcum_eq (u - 1), ← hcum_eq u, ← hcum_eq (u + 1)]
  exact cumMeasure_triple_sum_le hBm hBsf hBmin hu

/-- Lebesgue-measurable rescaled triple cumulative-measure inequality for any Lebesgue measurable
(`NullMeasurableSet A volume`) sum-free subset `A ⊆ ℝ` with positive least element `δ > 0`: for
every `u ≥ 0`, `f(u - δ) + f(u) + f(u + δ) ≤ u`. -/
theorem cumMeasure_triple_sum_le_of_nullMeasurableSet_of_isLeast {A : Set ℝ}
    (hAm : NullMeasurableSet A volume) (hAsf : Set.IsSumFree A) {δ : ℝ} (hδ : 0 < δ)
    (hmin : IsLeast A δ) {u : ℝ} (hu : 0 ≤ u) :
    cumMeasure A (u - δ) + cumMeasure A u + cumMeasure A (u + δ) ≤ u := by
  obtain ⟨B₀, hB₀A, hB₀m, hB₀ae⟩ := hAm.exists_measurable_subset_ae_eq
  let B : Set ℝ := B₀ ∪ {δ}
  have hBA : B ⊆ A := union_subset hB₀A (singleton_subset_iff.mpr hmin.1)
  have hBm : MeasurableSet B := hB₀m.union (measurableSet_singleton δ)
  have hBsf : Set.IsSumFree B := fun _ hx _ hy hxy ↦ hAsf (hBA hx) (hBA hy) (hBA hxy)
  have hBmin : IsLeast B δ := ⟨Or.inr rfl, fun x hx ↦ hmin.2 (hBA hx)⟩
  have hB₀_null : volume (A \ B₀) = 0 := (MeasureTheory.ae_eq_set.mp hB₀ae).2
  have hcum_eq : ∀ w : ℝ, cumMeasure B w = cumMeasure A w := fun w ↦ by
    refine le_antisymm (cumMeasure_mono_set hBA w) ?_
    rw [cumMeasure_def, cumMeasure_def, measureReal_def, measureReal_def]
    refine ENNReal.toReal_mono (ne_top_of_le_ne_top (by simp : volume (Icc (0 : ℝ) w) ≠ ⊤)
      (measure_mono inter_subset_right)) ?_
    calc
      volume (A ∩ Icc 0 w) ≤ volume ((B ∩ Icc 0 w) ∪ (A \ B₀)) :=
        measure_mono fun y ⟨hyA, hyI⟩ ↦ by
          by_cases hyB₀ : y ∈ B₀
          · exact Or.inl ⟨Or.inl hyB₀, hyI⟩
          · exact Or.inr ⟨hyA, hyB₀⟩
      _ ≤ volume (B ∩ Icc 0 w) + volume (A \ B₀) := measure_union_le _ _
      _ = volume (B ∩ Icc 0 w) := by rw [hB₀_null, add_zero]
  rw [← hcum_eq (u - δ), ← hcum_eq u, ← hcum_eq (u + δ)]
  exact cumMeasure_triple_sum_le_of_isLeast hBm hBsf hδ hBmin hu

/-- Every open product-free subset `A ⊆ (0, 1)` has real Lebesgue measure strictly less than
`1 / 3`. -/
theorem volume_real_lt_one_third_of_isOpen_isMulFree {A : Set ℝ} (hAo : IsOpen A)
    (hA : A ⊆ Ioo (0 : ℝ) 1) (hAmf : Set.IsMulFree A) :
    volume.real A < 1 / 3 := by
  by_cases hAne : A.Nonempty
  · let B : Set ℝ := negLogImage A
    have hBpos : B ⊆ Ioi (0 : ℝ) := negLogImage_subset_Ioi hA
    have hBne : B.Nonempty := by
      obtain ⟨x₀, hx₀⟩ := hAne
      exact ⟨-Real.log x₀, mem_negLogImage_iff.mpr ⟨x₀, hx₀, rfl⟩⟩
    have hBo : IsOpen B := isOpen_negLogImage hA hAo
    have hBsf : Set.IsSumFree B := (isMulFree_iff_isSumFree_negLogImage hA).mp hAmf
    obtain ⟨hδ, hB'm, hB'min, hB'sf, hcum⟩ :=
      isSumFree_union_sInf_of_isOpen hBpos hBne hBo hBsf
    rw [volume_real_eq_integral_exp_neg_indicator hAo.measurableSet hA,
      integral_exp_neg_indicator_eq_integral_cumMeasure hBo.measurableSet]
    have hint_eq : ∫ u in Ioi (0 : ℝ), Real.exp (-u) * cumMeasure B u =
        ∫ u in Ioi (0 : ℝ), Real.exp (-u) * cumMeasure (B ∪ {sInf B}) u := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      rw [hcum u]
    rw [hint_eq]
    exact integral_exp_neg_cumMeasure_lt_of_triple_le hδ (fun y hy ↦ hB'min.2 hy)
      fun u hu ↦ cumMeasure_triple_sum_le_of_isLeast hB'm hB'sf hδ hB'min hu
  · rw [Set.not_nonempty_iff_eq_empty.mp hAne, measureReal_empty]
    norm_num

/-- Every open product-free subset `A ⊆ (0, 1)` has `ℝ≥0∞`-valued Lebesgue measure strictly less
than `1 / 3`. -/
theorem volume_lt_one_third_of_isOpen_isMulFree {A : Set ℝ} (hAo : IsOpen A)
    (hA : A ⊆ Ioo (0 : ℝ) 1) (hAmf : Set.IsMulFree A) :
    volume A < 1 / 3 := by
  have hAfin : volume A ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp : volume (Ioo (0 : ℝ) 1) ≠ ⊤) (measure_mono hA)
  have hlt := volume_real_lt_one_third_of_isOpen_isMulFree hAo hA hAmf
  have hofReal : ENNReal.ofReal (volume.real A) < ENNReal.ofReal (1 / 3 : ℝ) :=
    (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hlt
  rw [measureReal_def, ENNReal.ofReal_toReal hAfin,
    ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 3), ENNReal.ofReal_one,
    ENNReal.ofReal_ofNat] at hofReal
  exact hofReal

end Papers.arxiv_2607_06073
