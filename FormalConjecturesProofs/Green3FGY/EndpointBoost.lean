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

public import Mathlib.MeasureTheory.Measure.Real
public import FormalConjecturesProofs.Green3FGY.BalancedIntervals

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Order.Compact

/-!
# Endpoint Discrepancy Vanishing, Sumset/Difference-Set Estimates, and Interval Boost

Sum-free disjointness, translation, and reflection measure estimates, discrepancy-maximizing
interval mass and trimmed-interval bounds, vanishing of left-endpoint discrepancy when shifted
endpoints meet a sum-free set, lower bounds for sumset and difference-set intersections with
intervals determined by a discrepancy-maximizing interval, and the three-interval difference-set
boost inequality, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_06073.volume_real_sum_inter_add_inter_le`,
  `Papers.arxiv_2607_06073.volume_real_diff_inter_add_inter_le`,
  `Papers.arxiv_2607_06073.volume_real_inter_Icc_le_sdiff_add_of_isSumFree`,
  `Papers.arxiv_2607_06073.volume_real_inter_Icc_le_sdiff_sub_of_isSumFree`.
* `Papers.arxiv_2607_06073.volume_real_inter_Icc_eq_half_add`,
  `Papers.arxiv_2607_06073.volume_real_Icc_sdiff_eq_half_sub`,
  `Papers.arxiv_2607_06073.posDiscrepancy_inter_le_sub`,
  `Papers.arxiv_2607_06073.leftEndDiscrepancy_le_posDiscrepancy_inter`,
  `Papers.arxiv_2607_06073.leftEndDiscrepancy_le_cumMeasure`,
  `Papers.arxiv_2607_06073.volume_real_inter_Icc_sub_le_sub_right`,
  `Papers.arxiv_2607_06073.volume_real_inter_Icc_sub_le_add_left`.
* `Papers.arxiv_2607_06073.leftEndDiscrepancy_eq_zero_of_mem`.
* `Papers.arxiv_2607_06073.two_mul_volume_real_inter_le_sum_inter`,
  `Papers.arxiv_2607_06073.two_mul_cumMeasure_sub_le_sum_inter`,
  `Papers.arxiv_2607_06073.two_mul_volume_real_inter_le_diff_inter`,
  `Papers.arxiv_2607_06073.two_mul_cumMeasure_sub_le_diff_inter`,
  `Papers.arxiv_2607_06073.two_mul_volume_real_inter_le_sum_inter_of_eq_zero`,
  `Papers.arxiv_2607_06073.two_mul_volume_real_inter_le_diff_inter_of_eq_zero`.
* `Papers.arxiv_2607_06073.two_mul_cumMeasure_add_inter_sub_le_diff`.

## Source correspondence

`product_set_arxiv.tex` (`arXiv:2607.06073`):
* Lemma `\label{mzero}` (`lines 854–879`): `leftEndDiscrepancy_eq_zero_of_mem`.
* Lemma `\label{minterv}` (`lines 881–913`):
  `two_mul_volume_real_inter_le_diff_inter`, `two_mul_cumMeasure_sub_le_diff_inter`,
  `two_mul_volume_real_inter_le_sum_inter`, `two_mul_cumMeasure_sub_le_sum_inter`,
  `two_mul_volume_real_inter_le_diff_inter_of_eq_zero`,
  `two_mul_volume_real_inter_le_sum_inter_of_eq_zero`.
* Lemma `\label{another boost lem}` (`lines 1100–1146`):
  `two_mul_cumMeasure_add_inter_sub_le_diff`.
* Maximizing-interval mass, trimmed-interval, and sum-free reflection/disjointness bounds
  (`lines 989, 1004–1007, 1024–1028, 1218–1231, 1380–1392, 1612–1626, 1780–1784, 2222–2230,
  2281–2286`): `volume_real_inter_Icc_eq_half_add`, `volume_real_Icc_sdiff_eq_half_sub`,
  `posDiscrepancy_inter_le_sub`, `leftEndDiscrepancy_le_posDiscrepancy_inter`,
  `leftEndDiscrepancy_le_cumMeasure`, `volume_real_inter_Icc_sub_le_sub_right`,
  `volume_real_inter_Icc_sub_le_add_left`, `volume_real_sum_inter_add_inter_le`,
  `volume_real_diff_inter_add_inter_le`, `volume_real_inter_Icc_le_sdiff_add_of_isSumFree`,
  `volume_real_inter_Icc_le_sdiff_sub_of_isSumFree`.
-/

public section

open MeasureTheory Set
open scoped ENNReal Pointwise

namespace Papers.arxiv_2607_06073

private lemma volume_neg_eq_self (S : Set ℝ) : volume (-S) = volume S := by
  have h : -S = (-1 : ℝ) • S := by ext y; simp
  rw [h, Measure.addHaar_smul]
  simp

/-! ### Sum-free disjointness, translation, and reflection measure bounds -/

/-- For a sum-free set `A ⊆ ℝ`, `A + A` is disjoint from `A`. -/
lemma disjoint_add_self_of_isSumFree {A : Set ℝ} (hAsf : Set.IsSumFree A) :
    Disjoint (A + A) A := by
  rw [Set.disjoint_left]
  rintro z ⟨x, hxA, y, hyA, rfl⟩ hzA
  exact hAsf hxA hyA hzA

/-- For a sum-free set `A ⊆ ℝ`, `A - A` is disjoint from `A`. -/
lemma disjoint_sub_self_of_isSumFree {A : Set ℝ} (hAsf : Set.IsSumFree A) :
    Disjoint (A - A) A := by
  rw [Set.disjoint_left]
  rintro z ⟨x, hxA, y, hyA, rfl⟩ hzA
  exact hAsf hzA hyA (by simpa [sub_add_cancel] using hxA)

/-- For a compact sum-free set `A` and `p ≤ q`, `|(A + A) ∩ [p, q]| + |A ∩ [p, q]| ≤ q - p`. -/
theorem volume_real_sum_inter_add_inter_le {A : Set ℝ} (hAc : IsCompact A)
    (hAsf : Set.IsSumFree A) {p q : ℝ} (hpq : p ≤ q) :
    volume.real ((A + A) ∩ Icc p q) + volume.real (A ∩ Icc p q) ≤ q - p := by
  let S₁ := (A + A) ∩ Icc p q
  let S₂ := A ∩ Icc p q
  have hdj : Disjoint S₁ S₂ :=
    (disjoint_add_self_of_isSumFree hAsf).mono inter_subset_left inter_subset_left
  have hS₂m : MeasurableSet S₂ := hAc.isClosed.measurableSet.inter measurableSet_Icc
  have hfin₁ : volume S₁ ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp : volume (Icc p q) ≠ ⊤) (measure_mono inter_subset_right)
  have hfin₂ : volume S₂ ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp : volume (Icc p q) ≠ ⊤) (measure_mono inter_subset_right)
  have hsub : S₁ ∪ S₂ ⊆ Icc p q := union_subset inter_subset_right inter_subset_right
  have hm := measureReal_mono hsub (by simp : volume (Icc p q) ≠ ⊤)
  rw [measureReal_union hdj hS₂m hfin₁ hfin₂, Real.volume_real_Icc_of_le hpq] at hm
  exact hm

/-- For a compact sum-free set `A` and `p ≤ q`, `|(A - A) ∩ [p, q]| + |A ∩ [p, q]| ≤ q - p`. -/
theorem volume_real_diff_inter_add_inter_le {A : Set ℝ} (hAc : IsCompact A)
    (hAsf : Set.IsSumFree A) {p q : ℝ} (hpq : p ≤ q) :
    volume.real ((A - A) ∩ Icc p q) + volume.real (A ∩ Icc p q) ≤ q - p := by
  let S₁ := (A - A) ∩ Icc p q
  let S₂ := A ∩ Icc p q
  have hdj : Disjoint S₁ S₂ :=
    (disjoint_sub_self_of_isSumFree hAsf).mono inter_subset_left inter_subset_left
  have hS₂m : MeasurableSet S₂ := hAc.isClosed.measurableSet.inter measurableSet_Icc
  have hfin₁ : volume S₁ ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp : volume (Icc p q) ≠ ⊤) (measure_mono inter_subset_right)
  have hfin₂ : volume S₂ ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp : volume (Icc p q) ≠ ⊤) (measure_mono inter_subset_right)
  have hsub : S₁ ∪ S₂ ⊆ Icc p q := union_subset inter_subset_right inter_subset_right
  have hm := measureReal_mono hsub (by simp : volume (Icc p q) ≠ ⊤)
  rw [measureReal_union hdj hS₂m hfin₁ hfin₂, Real.volume_real_Icc_of_le hpq] at hm
  exact hm

/-- Translating `A ∩ [p, q]` by `z₀ ∈ A` lands inside `[z₀ + p, z₀ + q] \ A` when `A` is
sum-free. -/
lemma vadd_inter_Icc_subset_Icc_sdiff_of_isSumFree {A : Set ℝ} (hAsf : Set.IsSumFree A)
    {z₀ : ℝ} (hz₀ : z₀ ∈ A) (p q : ℝ) :
    z₀ +ᵥ (A ∩ Icc p q) ⊆ Icc (z₀ + p) (z₀ + q) \ A := by
  rintro y ⟨r, ⟨hrA, hpr, hrq⟩, rfl⟩
  simp only [vadd_eq_add, mem_sdiff, mem_Icc]
  exact ⟨⟨by linarith, by linarith⟩, hAsf hz₀ hrA⟩

/-- Measure bound from translating `A ∩ [p, q]` by `z₀ ∈ A` into `[z₀ + p, z₀ + q] \ A`. -/
theorem volume_real_inter_Icc_le_sdiff_add_of_isSumFree {A : Set ℝ} (hAsf : Set.IsSumFree A)
    {z₀ : ℝ} (hz₀ : z₀ ∈ A) (p q : ℝ) :
    volume.real (A ∩ Icc p q) ≤ volume.real (Icc (z₀ + p) (z₀ + q) \ A) := by
  have hfin : volume (Icc (z₀ + p) (z₀ + q) \ A) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp : volume (Icc (z₀ + p) (z₀ + q)) ≠ ⊤) (measure_mono sdiff_subset)
  have hm := measureReal_mono (vadd_inter_Icc_subset_Icc_sdiff_of_isSumFree hAsf hz₀ p q) hfin
  rwa [measureReal_def, measure_vadd, ← measureReal_def] at hm

/-- Reflecting `A ∩ [p, q]` through `z₀ ∈ A` via `r ↦ z₀ - r` lands inside
`[z₀ - q, z₀ - p] \ A` when `A` is sum-free. -/
lemma image_sub_subset_Icc_sdiff_of_isSumFree {A : Set ℝ} (hAsf : Set.IsSumFree A)
    {z₀ : ℝ} (hz₀ : z₀ ∈ A) (p q : ℝ) :
    (fun r ↦ z₀ - r) '' (A ∩ Icc p q) ⊆ Icc (z₀ - q) (z₀ - p) \ A := by
  rintro y ⟨r, ⟨hrA, hpr, hrq⟩, rfl⟩
  refine ⟨⟨by linarith, by linarith⟩, fun hyA ↦ ?_⟩
  exact hAsf hrA hyA (by simpa [add_sub_cancel] using hz₀)

/-- Measure bound from reflecting `A ∩ [p, q]` through `z₀ ∈ A` into `[z₀ - q, z₀ - p] \ A`. -/
theorem volume_real_inter_Icc_le_sdiff_sub_of_isSumFree {A : Set ℝ} (hAsf : Set.IsSumFree A)
    {z₀ : ℝ} (hz₀ : z₀ ∈ A) (p q : ℝ) :
    volume.real (A ∩ Icc p q) ≤ volume.real (Icc (z₀ - q) (z₀ - p) \ A) := by
  have hrefl_eq : (fun r ↦ z₀ - r) '' (A ∩ Icc p q) = z₀ +ᵥ (-(A ∩ Icc p q)) := by
    ext y
    simp only [mem_image, mem_vadd_set, mem_neg, mem_inter_iff, mem_Icc, vadd_eq_add]
    exact ⟨fun ⟨r, hr, hry⟩ ↦ ⟨-r, ⟨by simpa using hr.1, by linarith [hr.2.2],
        by linarith [hr.2.1]⟩, by linarith⟩,
      fun ⟨u, hu, huy⟩ ↦ ⟨-u, ⟨by simpa using hu.1, by linarith [hu.2.2],
        by linarith [hu.2.1]⟩, by linarith⟩⟩
  have hfin : volume (Icc (z₀ - q) (z₀ - p) \ A) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp : volume (Icc (z₀ - q) (z₀ - p)) ≠ ⊤) (measure_mono sdiff_subset)
  have hm := measureReal_mono (image_sub_subset_Icc_sdiff_of_isSumFree hAsf hz₀ p q) hfin
  rwa [measureReal_def, hrefl_eq, measure_vadd, volume_neg_eq_self, ← measureReal_def] at hm

/-! ### Maximizing-interval mass, trimmed-interval, and endpoint-discrepancy bounds -/

/-- Mass identity `|A ∩ [a, b]| = (b - a + t) / 2` for an interval attaining
`t = posDiscrepancy (A ∩ [0, x + 1])`. -/
lemma volume_real_inter_Icc_eq_half_add {A : Set ℝ} {a b x : ℝ}
    (hmax : intervalDiscrepancy A a b = posDiscrepancy (A ∩ Icc 0 (x + 1))) :
    volume.real (A ∩ Icc a b) = (b - a + posDiscrepancy (A ∩ Icc 0 (x + 1))) / 2 := by
  rw [← hmax, intervalDiscrepancy_def]
  ring

/-- Complement mass identity `|[a, b] \ A| = (b - a - t) / 2` for a measurable set `A` and an
interval `[a, b]` (`a ≤ b`) attaining `t = posDiscrepancy (A ∩ [0, x + 1])`. -/
lemma volume_real_Icc_sdiff_eq_half_sub {A : Set ℝ} (hAm : MeasurableSet A) {a b x : ℝ}
    (hab : a ≤ b) (hmax : intervalDiscrepancy A a b = posDiscrepancy (A ∩ Icc 0 (x + 1))) :
    volume.real (Icc a b \ A) = (b - a - posDiscrepancy (A ∩ Icc 0 (x + 1))) / 2 := by
  have hsplit := measureReal_inter_add_sdiff (μ := volume) (s := Icc a b) (t := A) hAm (by simp)
  rw [inter_comm, Real.volume_real_Icc_of_le hab,
    volume_real_inter_Icc_eq_half_add hmax] at hsplit
  linarith

/-- Any interval `[a, b]` (`a ≤ b`) attaining `posDiscrepancy (A ∩ [0, x + 1])` has length at
least `posDiscrepancy (A ∩ [0, x + 1])`. -/
lemma posDiscrepancy_inter_le_sub {A : Set ℝ} {a b x : ℝ} (hab : a ≤ b)
    (hmax : intervalDiscrepancy A a b = posDiscrepancy (A ∩ Icc 0 (x + 1))) :
    posDiscrepancy (A ∩ Icc 0 (x + 1)) ≤ b - a :=
  hmax ▸ intervalDiscrepancy_le_sub A hab

/-- Any subinterval `[p, q] ⊆ [0, R]` (`p ≤ q`) has interval discrepancy with respect to `A` at
most `posDiscrepancy (A ∩ [0, R])`. -/
lemma intervalDiscrepancy_le_posDiscrepancy_inter {A : Set ℝ} {p q R : ℝ} (hp0 : 0 ≤ p)
    (hpq : p ≤ q) (hqR : q ≤ R) :
    intervalDiscrepancy A p q ≤ posDiscrepancy (A ∩ Icc 0 R) := by
  have hinter : A ∩ Icc p q = (A ∩ Icc 0 R) ∩ Icc p q := by
    ext w
    exact ⟨fun ⟨hwA, hpw, hwq⟩ ↦ ⟨⟨hwA, hp0.trans hpw, hwq.trans hqR⟩, hpw, hwq⟩,
      fun ⟨⟨hwA, _⟩, hpw, hwq⟩ ↦ ⟨hwA, hpw, hwq⟩⟩
  have heq : intervalDiscrepancy A p q = intervalDiscrepancy (A ∩ Icc 0 R) p q := by
    simp only [intervalDiscrepancy_def, hinter]
  have hfin : volume (A ∩ Icc 0 R) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp : volume (Icc 0 R) ≠ ⊤) (measure_mono inter_subset_right)
  exact heq.trans_le (intervalDiscrepancy_le_posDiscrepancy hfin hpq)

/-- Upper bound `|A ∩ [p, q]| ≤ (q - p + d(A ∩ [0, R])) / 2` for any `[p, q] ⊆ [0, R]`. -/
lemma volume_real_inter_Icc_le_half_add_posDiscrepancy_inter {A : Set ℝ} {p q R : ℝ}
    (hp0 : 0 ≤ p) (hpq : p ≤ q) (hqR : q ≤ R) :
    volume.real (A ∩ Icc p q) ≤ (q - p + posDiscrepancy (A ∩ Icc 0 R)) / 2 := by
  have h := intervalDiscrepancy_le_posDiscrepancy_inter (A := A) hp0 hpq hqR
  rw [intervalDiscrepancy_def] at h
  linarith

/-- One-sided Lipschitz variation bound `m_A^-(y) ≤ m_A^-(z) + (z - y)` for `y ≤ z`. -/
lemma leftEndDiscrepancy_le_add_sub {A : Set ℝ} (hAfin : volume A ≠ ⊤) {y z : ℝ} (hyz : y ≤ z) :
    leftEndDiscrepancy A y ≤ leftEndDiscrepancy A z + (z - y) := by
  rw [leftEndDiscrepancy_le_iff hAfin y]
  intro x hxy
  have hadd := intervalDiscrepancy_add A hxy hyz
  have hle := intervalDiscrepancy_le_leftEndDiscrepancy hAfin (hxy.trans hyz)
  have hnonneg : -(z - y) ≤ intervalDiscrepancy A y z := by
    rw [intervalDiscrepancy_def]
    have : 0 ≤ volume.real (A ∩ Icc y z) := measureReal_nonneg
    linarith
  linarith

/-- For a measurable sum-free set `A` and `0 ≤ z ≤ R`, `m_A^-(z) ≤ d(A ∩ [0, R])`. -/
theorem leftEndDiscrepancy_le_posDiscrepancy_inter {A : Set ℝ} (hAm : MeasurableSet A)
    (hAsf : Set.IsSumFree A) {z R : ℝ} (hz0 : 0 ≤ z) (hzR : z ≤ R) :
    leftEndDiscrepancy A z ≤ posDiscrepancy (A ∩ Icc 0 R) := by
  have hARfin : volume (A ∩ Icc 0 R) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp : volume (Icc 0 R) ≠ ⊤) (measure_mono inter_subset_right)
  refine ( ?_ : leftEndDiscrepancy A z ≤ leftEndDiscrepancy (A ∩ Icc 0 R) z).trans
    (leftEndDiscrepancy_le_posDiscrepancy hARfin z)
  rw [leftEndDiscrepancy_def]
  refine csSup_le ⟨0, z, le_rfl, by simp⟩ fun _ ⟨r, hrz, hr_eq⟩ ↦ hr_eq ▸ ?_
  rcases le_or_gt 0 r with hr0 | hr0
  · have hinter : A ∩ Icc r z = (A ∩ Icc 0 R) ∩ Icc r z := by
      ext y
      exact ⟨fun ⟨hyA, hyr, hyz⟩ ↦ ⟨⟨hyA, hr0.trans hyr, hyz.trans hzR⟩, hyr, hyz⟩,
        fun ⟨⟨hyA, _⟩, hyr, hyz⟩ ↦ ⟨hyA, hyr, hyz⟩⟩
    have heq : intervalDiscrepancy A r z = intervalDiscrepancy (A ∩ Icc 0 R) r z := by
      simp only [intervalDiscrepancy_def, hinter]
    exact heq.trans_le (intervalDiscrepancy_le_leftEndDiscrepancy hARfin hrz)
  · have hneg_sf : Set.IsSumFree (-A) := fun x hx y hy hxy ↦
      hAsf (mem_neg.mp hy) (mem_neg.mp hx) (by simpa [neg_add] using mem_neg.mp hxy)
    have hvol_neg := volume_real_inter_Icc_zero_le_half_of_isSumFree hAm.neg hneg_sf
      (neg_nonneg.mpr hr0.le)
    have hdisc_neg : intervalDiscrepancy A r 0 ≤ 0 := by
      have h := intervalDiscrepancy_neg A 0 (-r)
      rw [neg_neg, neg_zero] at h
      rw [← h, intervalDiscrepancy_def]
      linarith
    have hinter : A ∩ Icc 0 z = (A ∩ Icc 0 R) ∩ Icc 0 z := by
      ext y
      exact ⟨fun ⟨hyA, hy0, hyz⟩ ↦ ⟨⟨hyA, hy0, hyz.trans hzR⟩, hy0, hyz⟩,
        fun ⟨⟨hyA, _⟩, hy0, hyz⟩ ↦ ⟨hyA, hy0, hyz⟩⟩
    have heq0 : intervalDiscrepancy A 0 z = intervalDiscrepancy (A ∩ Icc 0 R) 0 z := by
      simp only [intervalDiscrepancy_def, hinter]
    rw [intervalDiscrepancy_add A hr0.le hz0, heq0]
    linarith [intervalDiscrepancy_le_leftEndDiscrepancy hARfin hz0]

/-- For a measurable sum-free set `A` and `0 ≤ z`, `m_A^-(z) ≤ f_A(z)`. -/
theorem leftEndDiscrepancy_le_cumMeasure {A : Set ℝ} (hAm : MeasurableSet A)
    (hAsf : Set.IsSumFree A) {z : ℝ} (hz0 : 0 ≤ z) :
    leftEndDiscrepancy A z ≤ cumMeasure A z := by
  have hfin : volume (A ∩ Icc 0 z) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp : volume (Icc 0 z) ≠ ⊤) (measure_mono inter_subset_right)
  calc
    leftEndDiscrepancy A z ≤ posDiscrepancy (A ∩ Icc 0 z) :=
      leftEndDiscrepancy_le_posDiscrepancy_inter hAm hAsf hz0 le_rfl
    _ ≤ volume.real (A ∩ Icc 0 z) := posDiscrepancy_le_volume_real hfin
    _ = cumMeasure A z := (cumMeasure_def A z).symm

/-- Trimming `m ≥ 0` from the right endpoint of `[a, b]` reduces `|A ∩ [a, b]|` by at most `m`. -/
lemma volume_real_inter_Icc_sub_le_sub_right (A : Set ℝ) (a b : ℝ) {m : ℝ} (hm : 0 ≤ m) :
    volume.real (A ∩ Icc a b) - m ≤ volume.real (A ∩ Icc a (b - m)) := by
  rcases lt_or_ge b a with hba | hab
  · rw [Icc_eq_empty_of_lt hba]
    simp only [inter_empty, measureReal_empty]
    linarith [measureReal_nonneg (μ := volume) (s := A ∩ Icc a (b - m))]
  · rcases lt_or_ge (b - a) m with hlt | hle
    · have h1 := volume_real_inter_Icc_le A hab
      linarith [measureReal_nonneg (μ := volume) (s := A ∩ Icc a (b - m))]
    · have hadd := volume_real_inter_Icc_add A (a := a) (c := b - m) (b := b)
        (by linarith) (by linarith)
      have h2 := volume_real_inter_Icc_le A (a := b - m) (b := b) (by linarith)
      linarith

/-- Trimming `m ≥ 0` from the left endpoint of `[a, b]` reduces `|A ∩ [a, b]|` by at most `m`. -/
lemma volume_real_inter_Icc_sub_le_add_left (A : Set ℝ) (a b : ℝ) {m : ℝ} (hm : 0 ≤ m) :
    volume.real (A ∩ Icc a b) - m ≤ volume.real (A ∩ Icc (a + m) b) := by
  rcases lt_or_ge b a with hba | hab
  · rw [Icc_eq_empty_of_lt hba]
    simp only [inter_empty, measureReal_empty]
    linarith [measureReal_nonneg (μ := volume) (s := A ∩ Icc (a + m) b)]
  · rcases lt_or_ge (b - a) m with hlt | hle
    · have h1 := volume_real_inter_Icc_le A hab
      linarith [measureReal_nonneg (μ := volume) (s := A ∩ Icc (a + m) b)]
    · have hadd := volume_real_inter_Icc_add A (a := a) (c := a + m) (b := b)
        (by linarith) (by linarith)
      have h2 := volume_real_inter_Icc_le A (a := a) (b := a + m) (by linarith)
      linarith

/-- Right-trimmed mass lower bound `(b - a + t) / 2 - m ≤ |A ∩ [a, b - m]|` for a maximizing
interval `[a, b]`. -/
lemma half_add_sub_le_volume_real_inter_sub_right {A : Set ℝ} {a b x m : ℝ}
    (hmax : intervalDiscrepancy A a b = posDiscrepancy (A ∩ Icc 0 (x + 1))) (hm : 0 ≤ m) :
    (b - a + posDiscrepancy (A ∩ Icc 0 (x + 1))) / 2 - m ≤ volume.real (A ∩ Icc a (b - m)) := by
  rw [← volume_real_inter_Icc_eq_half_add hmax]
  exact volume_real_inter_Icc_sub_le_sub_right A a b hm

/-- Left-trimmed mass lower bound `(b - a + t) / 2 - m ≤ |A ∩ [a + m, b]|` for a maximizing
interval `[a, b]`. -/
lemma half_add_sub_le_volume_real_inter_add_left {A : Set ℝ} {a b x m : ℝ}
    (hmax : intervalDiscrepancy A a b = posDiscrepancy (A ∩ Icc 0 (x + 1))) (hm : 0 ≤ m) :
    (b - a + posDiscrepancy (A ∩ Icc 0 (x + 1))) / 2 - m ≤ volume.real (A ∩ Icc (a + m) b) := by
  rw [← volume_real_inter_Icc_eq_half_add hmax]
  exact volume_real_inter_Icc_sub_le_add_left A a b hm

/-! ### Vanishing of left-endpoint discrepancy -/

/-- If `A` is a sum-free finite union of closed intervals, `0 ≤ z ≤ x + 1`, and
`[a, b] ⊆ [0, x + 1]` attains `posDiscrepancy (A ∩ [0, x + 1])`, then `m_A^-(z) = 0` whenever
`a + z ∈ A` or `b - z ∈ A`. -/
theorem leftEndDiscrepancy_eq_zero_of_mem {A : Set ℝ} (hA : IsFiniteClosedIntervalUnion A)
    (hAsf : Set.IsSumFree A) {z x a b : ℝ} (hz0 : 0 ≤ z) (hzx : z ≤ x + 1) (hab : a ≤ b)
    (hIsub : Icc a b ⊆ Icc 0 (x + 1))
    (hmax : intervalDiscrepancy A a b = posDiscrepancy (A ∩ Icc 0 (x + 1)))
    (hmem : a + z ∈ A ∨ b - z ∈ A) :
    leftEndDiscrepancy A z = 0 := by
  have hnn : 0 ≤ leftEndDiscrepancy A z := leftEndDiscrepancy_nonneg hA.volume_ne_top z
  by_contra hne
  have hpos : 0 < leftEndDiscrepancy A z := lt_of_le_of_ne hnn (Ne.symm hne)
  let A₀ := A ∩ Icc 0 (x + 1)
  have hA₀ : IsFiniteClosedIntervalUnion A₀ := hA.inter_Icc 0 (x + 1)
  have hm_eq : leftEndDiscrepancy A₀ z = leftEndDiscrepancy A z :=
    (leftEndDiscrepancy_eq_inter_Icc_zero_of_isSumFree hA.measurableSet hA.volume_ne_top hAsf
      hz0 hzx).symm
  have hm₀_pos : 0 < leftEndDiscrepancy A₀ z := hm_eq.symm ▸ hpos
  have ht_pos : 0 < posDiscrepancy A₀ :=
    hm₀_pos.trans_le (leftEndDiscrepancy_le_posDiscrepancy hA₀.volume_ne_top z)
  have hab_lt : a < b := lt_of_le_of_ne hab fun h_eq ↦ by
    subst h_eq
    linarith [intervalDiscrepancy_self A a, hmax]
  obtain ⟨_, _, hIbal⟩ := mem_and_isBalanced_of_isClosed_max_on_Icc hA.isClosed hab_lt hIsub hmax
  obtain ⟨r₀, hr₀z, hr₀_eq⟩ := exists_isMax_leftEndDiscrepancy_of_bddBelow
    hA₀.isCompact.bddBelow hA₀.volume_ne_top z
  have hr₀_pos : 0 < intervalDiscrepancy A₀ r₀ z := hr₀_eq.symm ▸ hm₀_pos
  have hvol_pos : 0 < volume.real (A₀ ∩ Icc r₀ z) :=
    hr₀_pos.trans_le (intervalDiscrepancy_le_volume_real A₀ hr₀z)
  have hKne : (A₀ ∩ Icc r₀ z).Nonempty := by
    by_contra hem
    rw [not_nonempty_iff_eq_empty.mp hem] at hvol_pos
    simp at hvol_pos
  let K := A₀ ∩ Icc r₀ z
  have hKc : IsCompact K := hA₀.isCompact.inter_right isClosed_Icc
  let r := sInf K
  have hr_mem : r ∈ K := hKc.sInf_mem hKne
  have hrA : r ∈ A := hr_mem.1.1
  have hr0 : 0 ≤ r := hr_mem.1.2.1
  have hr₀r : r₀ ≤ r := hr_mem.2.1
  have hrz : r ≤ z := hr_mem.2.2
  have hK_eq : A₀ ∩ Icc r₀ z = A₀ ∩ Icc r z := by
    ext w
    exact ⟨fun hw ↦ ⟨hw.1, csInf_le hKc.bddBelow hw, hw.2.2⟩,
      fun ⟨hwA₀, hwr, hwz⟩ ↦ ⟨hwA₀, hr₀r.trans hwr, hwz⟩⟩
  have hr_eq : intervalDiscrepancy A₀ r z = leftEndDiscrepancy A₀ z := by
    refine le_antisymm (intervalDiscrepancy_le_leftEndDiscrepancy hA₀.volume_ne_top hrz) ?_
    rw [← hr₀_eq, intervalDiscrepancy_def, intervalDiscrepancy_def, hK_eq]
    linarith
  let B := A ∩ Icc r z
  have hB : IsFiniteClosedIntervalUnion B := hA.inter_Icc r z
  have hBA₀ : B = A₀ ∩ Icc r z := by
    ext w
    exact ⟨fun ⟨hwA, hwr, hwz⟩ ↦ ⟨⟨hwA, hr0.trans hwr, hwz.trans hzx⟩, hwr, hwz⟩,
      fun ⟨⟨hwA, _⟩, hwr, hwz⟩ ↦ ⟨hwA, hwr, hwz⟩⟩
  have hBsub : B ⊆ A₀ := fun w ⟨hwA, hwr, hwz⟩ ↦ ⟨hwA, hr0.trans hwr, hwz.trans hzx⟩
  have hJB : IsLeftBalanced B r z := by
    refine isLeftBalanced_iff.mpr ⟨hrz, ⟨hrA, le_rfl, hrz⟩, fun c ⟨hrc, hcz⟩ ↦ ?_⟩
    have hBc : B ∩ Icc r c = A₀ ∩ Icc r c := by
      ext w
      exact ⟨fun ⟨⟨hwA, _⟩, hwrc⟩ ↦ ⟨⟨hwA, hr0.trans hwrc.1, hwrc.2.trans (hcz.trans hzx)⟩, hwrc⟩,
        fun ⟨⟨hwA, _⟩, hwrc⟩ ↦ ⟨⟨hwA, hwrc.1, hwrc.2.trans hcz⟩, hwrc⟩⟩
    have hdisc_rc : intervalDiscrepancy B r c = intervalDiscrepancy A₀ r c := by
      simp only [intervalDiscrepancy_def, hBc]
    have hadd := intervalDiscrepancy_add A₀ hrc hcz
    have hle_cz := intervalDiscrepancy_le_leftEndDiscrepancy hA₀.volume_ne_top hcz
    linarith [hr_eq]
  have hdB : posDiscrepancy B ≤ intervalDiscrepancy A a b :=
    (posDiscrepancy_mono hBsub hA₀.volume_ne_top).trans_eq hmax.symm
  have hB_inter : B ∩ Icc r z = A₀ ∩ Icc r z := by
    rw [inter_eq_left.mpr inter_subset_right]
    exact hBA₀
  have htwo_gt : z - r < 2 * volume.real (B ∩ Icc r z) := by
    have hr_pos : 0 < intervalDiscrepancy A₀ r z := hr_eq.symm ▸ hm₀_pos
    rw [intervalDiscrepancy_def, ← hB_inter] at hr_pos
    linarith
  rcases hmem with haz | hbz
  · have hsub_add := Icc_subset_add_of_isLeftBalanced hA.isClosed hB.isClosed hB.volume_ne_top
      (isBalanced_iff.mp hIbal).1 hJB hdB
    have h_in : a + z ∈ Icc (a + r) (a + r + 2 * volume.real (B ∩ Icc r z)) :=
      ⟨by linarith, by linarith⟩
    obtain ⟨u, ⟨huA, _⟩, v, ⟨⟨hvA, _⟩, _⟩, huv⟩ := Set.mem_add.mp (hsub_add h_in)
    exact hAsf huA hvA (huv.symm ▸ haz)
  · have hsub_diff := Icc_subset_sub_of_isRightBalanced_isLeftBalanced hA.isClosed hB.isClosed
      hB.volume_ne_top (isBalanced_iff.mp hIbal).2 hJB hdB
    have h_in : z - b ∈ Icc (r - b) (r - b + 2 * volume.real (B ∩ Icc r z)) :=
      ⟨by linarith, by linarith⟩
    obtain ⟨v, ⟨⟨hvA, _⟩, _⟩, u, ⟨huA, _⟩, hvu⟩ := Set.mem_sub.mp (hsub_diff h_in)
    have hsum_eq : v + (b - z) = u := by linarith
    exact hAsf hvA hbz (hsum_eq.symm ▸ huA)

/-! ### Sumset and difference-set lower bounds from a maximizing interval -/

/-- Sumset lower bound `|(A + A) ∩ [a + α, a + β + m_A^-(β)]| ≥ 2 |A ∩ [α, β]|` for a
discrepancy-maximizing interval `[a, b] ⊆ [0, x + 1]` and `0 ≤ α`, `β ≤ x + 1`. -/
theorem two_mul_volume_real_inter_le_sum_inter {A : Set ℝ} (hA : IsFiniteClosedIntervalUnion A)
    {x a b α β : ℝ} (hab : a ≤ b) (hIsub : Icc a b ⊆ Icc 0 (x + 1))
    (hmax : intervalDiscrepancy A a b = posDiscrepancy (A ∩ Icc 0 (x + 1)))
    (hα0 : 0 ≤ α) (hβx : β ≤ x + 1) :
    2 * volume.real (A ∩ Icc α β) ≤
      volume.real ((A + A) ∩ Icc (a + α) (a + β + leftEndDiscrepancy A β)) := by
  let B := A ∩ Icc α β
  rcases eq_or_lt_of_le (measureReal_nonneg : 0 ≤ volume.real B) with h0 | hpos
  · rw [← h0, mul_zero]
    exact measureReal_nonneg
  · have hB : IsFiniteClosedIntervalUnion B := hA.inter_Icc α β
    have hA₀fin : volume (A ∩ Icc 0 (x + 1)) ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp : volume (Icc 0 (x + 1)) ≠ ⊤) (measure_mono inter_subset_right)
    have hBne : B.Nonempty := by
      by_contra hem
      rw [not_nonempty_iff_eq_empty.mp hem] at hpos
      simp at hpos
    have hdB_pos : 0 < posDiscrepancy B := by
      refine lt_of_le_of_ne (posDiscrepancy_nonneg hB.volume_ne_top) fun h_eq ↦ ?_
      exact hpos.ne' (volume_eq_zero_of_posDiscrepancy_eq_zero hB h_eq.symm)
    have hBsubA₀ : B ⊆ A ∩ Icc 0 (x + 1) :=
      fun w ⟨hwA, hwα, hwβ⟩ ↦ ⟨hwA, hα0.trans hwα, hwβ.trans hβx⟩
    have hdB_le : posDiscrepancy B ≤ intervalDiscrepancy A a b :=
      (posDiscrepancy_mono hBsubA₀ hA₀fin).trans_eq hmax.symm
    have hab_lt : a < b := lt_of_le_of_ne hab fun h_eq ↦ by
      subst h_eq
      linarith [intervalDiscrepancy_self A a]
    obtain ⟨_, _, hIbal⟩ :=
      mem_and_isBalanced_of_isClosed_max_on_Icc hA.isClosed hab_lt hIsub hmax
    have hIleft : IsLeftBalanced A a b := (isBalanced_iff.mp hIbal).1
    have hkey := two_mul_volume_real_le_add_inter_of_isLeftBalanced hA.isClosed hB hIleft hdB_le
    rw [hIleft.sInf_inter_Icc_eq] at hkey
    have hα_le : α ≤ sInf B := le_csInf hBne fun w hw ↦ hw.2.1
    have hsup_le : sSup B ≤ β := csSup_le hBne fun w hw ↦ hw.2.2
    have hdR_le : rightDiscrepancy B ≤ leftEndDiscrepancy A β + (β - sSup B) := by
      rw [rightDiscrepancy_def]
      exact (leftEndDiscrepancy_mono inter_subset_left hA.volume_ne_top (sSup B)).trans
        (leftEndDiscrepancy_le_add_sub hA.volume_ne_top hsup_le)
    have hsub_rhs : (B + (A ∩ Icc a b)) ∩ Icc (a + sInf B) (a + sSup B + rightDiscrepancy B) ⊆
        (A + A) ∩ Icc (a + α) (a + β + leftEndDiscrepancy A β) :=
      inter_subset_inter (add_subset_add inter_subset_left inter_subset_left)
        (Icc_subset_Icc (by linarith) (by linarith))
    have hfin_rhs : volume ((A + A) ∩ Icc (a + α) (a + β + leftEndDiscrepancy A β)) ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp : volume (Icc _ _) ≠ ⊤) (measure_mono inter_subset_right)
    exact hkey.trans (measureReal_mono hsub_rhs hfin_rhs)

/-- Cumulative-measure form of the sumset lower bound on `[a + α, a + β + m_A^-(β)]`. -/
theorem two_mul_cumMeasure_sub_le_sum_inter {A : Set ℝ} (hA : IsFiniteClosedIntervalUnion A)
    {x a b α β : ℝ} (hab : a ≤ b) (hIsub : Icc a b ⊆ Icc 0 (x + 1))
    (hmax : intervalDiscrepancy A a b = posDiscrepancy (A ∩ Icc 0 (x + 1)))
    (hα0 : 0 ≤ α) (hαβ : α ≤ β) (hβx : β ≤ x + 1) :
    2 * (cumMeasure A β - cumMeasure A α) ≤
      volume.real ((A + A) ∩ Icc (a + α) (a + β + leftEndDiscrepancy A β)) := by
  rw [cumMeasure_sub_eq_volume_real_inter_Icc A hα0 hαβ]
  exact two_mul_volume_real_inter_le_sum_inter hA hab hIsub hmax hα0 hβx

/-- Difference-set lower bound `|(A - A) ∩ [b - β - m_A^-(β), b - α]| ≥ 2 |A ∩ [α, β]|` for a
discrepancy-maximizing interval `[a, b] ⊆ [0, x + 1]` and `0 ≤ α`, `β ≤ x + 1`. -/
theorem two_mul_volume_real_inter_le_diff_inter {A : Set ℝ} (hA : IsFiniteClosedIntervalUnion A)
    {x a b α β : ℝ} (hab : a ≤ b) (hIsub : Icc a b ⊆ Icc 0 (x + 1))
    (hmax : intervalDiscrepancy A a b = posDiscrepancy (A ∩ Icc 0 (x + 1)))
    (hα0 : 0 ≤ α) (hβx : β ≤ x + 1) :
    2 * volume.real (A ∩ Icc α β) ≤
      volume.real ((A - A) ∩ Icc (b - β - leftEndDiscrepancy A β) (b - α)) := by
  let B := A ∩ Icc α β
  rcases eq_or_lt_of_le (measureReal_nonneg : 0 ≤ volume.real B) with h0 | hpos
  · rw [← h0, mul_zero]
    exact measureReal_nonneg
  · have hB : IsFiniteClosedIntervalUnion B := hA.inter_Icc α β
    have hA₀fin : volume (A ∩ Icc 0 (x + 1)) ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp : volume (Icc 0 (x + 1)) ≠ ⊤) (measure_mono inter_subset_right)
    have hBne : B.Nonempty := by
      by_contra hem
      rw [not_nonempty_iff_eq_empty.mp hem] at hpos
      simp at hpos
    have hdB_pos : 0 < posDiscrepancy B := by
      refine lt_of_le_of_ne (posDiscrepancy_nonneg hB.volume_ne_top) fun h_eq ↦ ?_
      exact hpos.ne' (volume_eq_zero_of_posDiscrepancy_eq_zero hB h_eq.symm)
    have hBsubA₀ : B ⊆ A ∩ Icc 0 (x + 1) :=
      fun w ⟨hwA, hwα, hwβ⟩ ↦ ⟨hwA, hα0.trans hwα, hwβ.trans hβx⟩
    have hdB_le : posDiscrepancy (-B) ≤ intervalDiscrepancy A a b := by
      rw [posDiscrepancy_neg]
      exact (posDiscrepancy_mono hBsubA₀ hA₀fin).trans_eq hmax.symm
    have hab_lt : a < b := lt_of_le_of_ne hab fun h_eq ↦ by
      subst h_eq
      linarith [intervalDiscrepancy_self A a, posDiscrepancy_neg B]
    obtain ⟨_, _, hIbal⟩ :=
      mem_and_isBalanced_of_isClosed_max_on_Icc hA.isClosed hab_lt hIsub hmax
    have hIright : IsRightBalanced A a b := (isBalanced_iff.mp hIbal).2
    have hkey := two_mul_volume_real_le_add_inter_of_isRightBalanced hA.isClosed hB.neg hIright
      hdB_le
    have hBvol : volume.real (-B) = volume.real B := by
      rw [measureReal_def, volume_neg_eq_self, ← measureReal_def]
    rw [hBvol, hIright.sSup_inter_Icc_eq, Real.sInf_neg, Real.sSup_neg,
      leftDiscrepancy_neg] at hkey
    have hα_le : α ≤ sInf B := le_csInf hBne fun w hw ↦ hw.2.1
    have hsup_le : sSup B ≤ β := csSup_le hBne fun w hw ↦ hw.2.2
    have hdR_le : rightDiscrepancy B ≤ leftEndDiscrepancy A β + (β - sSup B) := by
      rw [rightDiscrepancy_def]
      exact (leftEndDiscrepancy_mono inter_subset_left hA.volume_ne_top (sSup B)).trans
        (leftEndDiscrepancy_le_add_sub hA.volume_ne_top hsup_le)
    have hsub_set : (-B) + (A ∩ Icc a b) ⊆ A - A := by
      rintro y ⟨u, hu, v, ⟨hvA, _⟩, rfl⟩
      exact ⟨v, hvA, -u, (mem_neg.mp hu).1, by ring⟩
    have hsub_rhs : ((-B) + (A ∩ Icc a b)) ∩
        Icc (b + -sSup B - rightDiscrepancy B) (b + -sInf B) ⊆
          (A - A) ∩ Icc (b - β - leftEndDiscrepancy A β) (b - α) :=
      inter_subset_inter hsub_set (Icc_subset_Icc (by linarith) (by linarith))
    have hfin_rhs : volume ((A - A) ∩ Icc (b - β - leftEndDiscrepancy A β) (b - α)) ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp : volume (Icc _ _) ≠ ⊤) (measure_mono inter_subset_right)
    exact hkey.trans (measureReal_mono hsub_rhs hfin_rhs)

/-- Cumulative-measure form of the difference-set lower bound on
`[b - β - m_A^-(β), b - α]`. -/
theorem two_mul_cumMeasure_sub_le_diff_inter {A : Set ℝ} (hA : IsFiniteClosedIntervalUnion A)
    {x a b α β : ℝ} (hab : a ≤ b) (hIsub : Icc a b ⊆ Icc 0 (x + 1))
    (hmax : intervalDiscrepancy A a b = posDiscrepancy (A ∩ Icc 0 (x + 1)))
    (hα0 : 0 ≤ α) (hαβ : α ≤ β) (hβx : β ≤ x + 1) :
    2 * (cumMeasure A β - cumMeasure A α) ≤
      volume.real ((A - A) ∩ Icc (b - β - leftEndDiscrepancy A β) (b - α)) := by
  rw [cumMeasure_sub_eq_volume_real_inter_Icc A hα0 hαβ]
  exact two_mul_volume_real_inter_le_diff_inter hA hab hIsub hmax hα0 hβx

/-- Specialization of the sumset lower bound when `m_A^-(β) = 0`. -/
theorem two_mul_volume_real_inter_le_sum_inter_of_eq_zero {A : Set ℝ}
    (hA : IsFiniteClosedIntervalUnion A) {x a b α β : ℝ} (hab : a ≤ b)
    (hIsub : Icc a b ⊆ Icc 0 (x + 1))
    (hmax : intervalDiscrepancy A a b = posDiscrepancy (A ∩ Icc 0 (x + 1)))
    (hα0 : 0 ≤ α) (hβx : β ≤ x + 1) (hβ0 : leftEndDiscrepancy A β = 0) :
    2 * volume.real (A ∩ Icc α β) ≤ volume.real ((A + A) ∩ Icc (a + α) (a + β)) := by
  have h := two_mul_volume_real_inter_le_sum_inter hA hab hIsub hmax hα0 hβx
  rwa [hβ0, add_zero] at h

/-- Cumulative-measure specialization of the sumset lower bound when `m_A^-(β) = 0`. -/
theorem two_mul_cumMeasure_sub_le_sum_inter_of_eq_zero {A : Set ℝ}
    (hA : IsFiniteClosedIntervalUnion A) {x a b α β : ℝ} (hab : a ≤ b)
    (hIsub : Icc a b ⊆ Icc 0 (x + 1))
    (hmax : intervalDiscrepancy A a b = posDiscrepancy (A ∩ Icc 0 (x + 1)))
    (hα0 : 0 ≤ α) (hαβ : α ≤ β) (hβx : β ≤ x + 1) (hβ0 : leftEndDiscrepancy A β = 0) :
    2 * (cumMeasure A β - cumMeasure A α) ≤ volume.real ((A + A) ∩ Icc (a + α) (a + β)) := by
  rw [cumMeasure_sub_eq_volume_real_inter_Icc A hα0 hαβ]
  exact two_mul_volume_real_inter_le_sum_inter_of_eq_zero hA hab hIsub hmax hα0 hβx hβ0

/-- Specialization of the difference-set lower bound when `m_A^-(β) = 0`. -/
theorem two_mul_volume_real_inter_le_diff_inter_of_eq_zero {A : Set ℝ}
    (hA : IsFiniteClosedIntervalUnion A) {x a b α β : ℝ} (hab : a ≤ b)
    (hIsub : Icc a b ⊆ Icc 0 (x + 1))
    (hmax : intervalDiscrepancy A a b = posDiscrepancy (A ∩ Icc 0 (x + 1)))
    (hα0 : 0 ≤ α) (hβx : β ≤ x + 1) (hβ0 : leftEndDiscrepancy A β = 0) :
    2 * volume.real (A ∩ Icc α β) ≤ volume.real ((A - A) ∩ Icc (b - β) (b - α)) := by
  have h := two_mul_volume_real_inter_le_diff_inter hA hab hIsub hmax hα0 hβx
  rwa [hβ0, sub_zero] at h

/-- Cumulative-measure specialization of the difference-set lower bound when `m_A^-(β) = 0`. -/
theorem two_mul_cumMeasure_sub_le_diff_inter_of_eq_zero {A : Set ℝ}
    (hA : IsFiniteClosedIntervalUnion A) {x a b α β : ℝ} (hab : a ≤ b)
    (hIsub : Icc a b ⊆ Icc 0 (x + 1))
    (hmax : intervalDiscrepancy A a b = posDiscrepancy (A ∩ Icc 0 (x + 1)))
    (hα0 : 0 ≤ α) (hαβ : α ≤ β) (hβx : β ≤ x + 1) (hβ0 : leftEndDiscrepancy A β = 0) :
    2 * (cumMeasure A β - cumMeasure A α) ≤ volume.real ((A - A) ∩ Icc (b - β) (b - α)) := by
  rw [cumMeasure_sub_eq_volume_real_inter_Icc A hα0 hαβ]
  exact two_mul_volume_real_inter_le_diff_inter_of_eq_zero hA hab hIsub hmax hα0 hβx hβ0

/-! ### Three-interval difference-set boost inequality -/

/-- Three-interval difference-set boost bound: when `m_A^-(d) = 0`, `d ≤ x + 1`, `c ∈ A`, and
`c ≤ d - (b - a)` for a sum-free finite union `A` of closed intervals with minimum at least `1`
and maximizing interval `[a, b] ⊆ [0, x + 1]`,
`|(A - A) ∩ [b - d, b - 1]| ≥ 2 f_A(d) + |A ∩ [a, b - m_A^-(c)]| - 2 |A ∩ [c, c + (b - a)]|`. -/
theorem two_mul_cumMeasure_add_inter_sub_le_diff {A : Set ℝ} (hA : IsFiniteClosedIntervalUnion A)
    (hAsf : Set.IsSumFree A) (hmin : ∀ w ∈ A, 1 ≤ w) {x a b d c : ℝ} (hab : a ≤ b)
    (hIsub : Icc a b ⊆ Icc 0 (x + 1))
    (hmax : intervalDiscrepancy A a b = posDiscrepancy (A ∩ Icc 0 (x + 1)))
    (hd0 : leftEndDiscrepancy A d = 0) (hdx : d ≤ x + 1) (hcA : c ∈ A)
    (hcd : c ≤ d - (b - a)) :
    2 * cumMeasure A d + volume.real (A ∩ Icc a (b - leftEndDiscrepancy A c)) -
      2 * volume.real (A ∩ Icc c (c + (b - a))) ≤
      volume.real ((A - A) ∩ Icc (b - d) (b - 1)) := by
  let s := b - a
  let m := leftEndDiscrepancy A c
  have hs_nn : 0 ≤ s := sub_nonneg.mpr hab
  have hc1 : 1 ≤ c := hmin c hcA
  have hc0 : 0 ≤ c := by linarith
  have hcs_le_d : c + s ≤ d := by dsimp only [s]; linarith
  have hcx : c ≤ x + 1 := by linarith
  have hm_nn : 0 ≤ m := leftEndDiscrepancy_nonneg hA.volume_ne_top c
  have hm_le_s : m ≤ s :=
    (leftEndDiscrepancy_le_posDiscrepancy_inter hA.measurableSet hAsf hc0 hcx).trans
      (posDiscrepancy_inter_le_sub hab hmax)
  have h1 : 2 * (cumMeasure A d - cumMeasure A (c + s)) ≤
      volume.real ((A - A) ∩ Icc (b - d) (b - c - s)) := by
    have h := two_mul_cumMeasure_sub_le_diff_inter hA hab hIsub hmax
      (by linarith : 0 ≤ c + s) hcs_le_d hdx
    rwa [hd0, sub_zero, show b - (c + s) = b - c - s by ring] at h
  have h2 : volume.real (A ∩ Icc a (b - m)) ≤
      volume.real ((A - A) ∩ Icc (b - c - s) (b - c - m)) := by
    have hsub : (-c) +ᵥ (A ∩ Icc a (b - m)) ⊆ (A - A) ∩ Icc (b - c - s) (b - c - m) := by
      rintro y ⟨w, ⟨hwA, hwa, hwbm⟩, rfl⟩
      simp only [vadd_eq_add, mem_inter_iff, mem_Icc]
      exact ⟨⟨w, hwA, c, hcA, by ring⟩, by dsimp only [s]; linarith, by linarith⟩
    have hfin : volume ((A - A) ∩ Icc (b - c - s) (b - c - m)) ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp : volume (Icc _ _) ≠ ⊤) (measure_mono inter_subset_right)
    have hm_sub := measureReal_mono hsub hfin
    rwa [measureReal_def, measure_vadd, ← measureReal_def] at hm_sub
  have h3 : 2 * cumMeasure A c ≤ volume.real ((A - A) ∩ Icc (b - c - m) (b - 1)) := by
    have h := two_mul_volume_real_inter_le_diff_inter hA hab hIsub hmax zero_le_one hcx
    rwa [← cumMeasure_eq_volume_real_inter_Icc_of_forall_ge zero_le_one hmin hc1] at h
  have hsplit1 := volume_real_inter_Icc_add (A - A) (a := b - d) (c := b - c - s) (b := b - 1)
    (by linarith) (by linarith)
  have hsplit2 := volume_real_inter_Icc_add (A - A) (a := b - c - s) (c := b - c - m)
    (b := b - 1) (by linarith) (by linarith)
  have hcum_cs := cumMeasure_sub_eq_volume_real_inter_Icc A hc0 (by linarith : c ≤ c + s)
  dsimp only [s, m] at h1 h2 h3 hsplit1 hsplit2 hcum_cs
  linarith

end Papers.arxiv_2607_06073
