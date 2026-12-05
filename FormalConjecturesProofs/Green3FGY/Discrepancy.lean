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

public import FormalConjecturesProofs.Green3FGY.SumFree
public import FormalConjecturesProofs.Green3FGY.Defs

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.Bornology
import Mathlib.Topology.Order.Compact

/-!
# Discrepancy Attainment, Connected Intersection, and Sum-Free Discrepancy Bounds

Lipschitz continuity and compact attainment of interval and endpoint discrepancies,
arbitrary-interval characterization of `posDiscrepancy`, the connected closed-subset
intersection criterion on `[u, v]`, discrepancy bounds under shift-disjointness and bounded
subinterval density, maximizing-interval length `< 1` under `A ∩ (A - 1) = ∅`, and sum-free
interval measure bounds, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_06073.abs_intervalDiscrepancy_sub_le`,
  `Papers.arxiv_2607_06073.continuous_intervalDiscrepancy`,
  `Papers.arxiv_2607_06073.exists_isMax_leftEndDiscrepancy_of_bddBelow`,
  `Papers.arxiv_2607_06073.exists_isMax_rightEndDiscrepancy_of_bddAbove`,
  `Papers.arxiv_2607_06073.exists_isMax_intervalDiscrepancy_of_isCompact`.
* `Papers.arxiv_2607_06073.posDiscrepancy_eq_sSup_ordConnected`,
  `Papers.arxiv_2607_06073.exists_mem_inter_of_isClosed_subset_Icc`.
* `Papers.arxiv_2607_06073.posDiscrepancy_le_of_disjoint_sub`,
  `Papers.arxiv_2607_06073.posDiscrepancy_le_of_nullMeasurableSet_disjoint_sub`,
  `Papers.arxiv_2607_06073.posDiscrepancy_lt_of_isClosed_disjoint_sub`,
  `Papers.arxiv_2607_06073.posDiscrepancy_le_of_forall_length_le`,
  `Papers.arxiv_2607_06073.forall_interval_le_iff_forall_Icc_le`,
  `Papers.arxiv_2607_06073.posDiscrepancy_le_of_forall_interval_le`,
  `Papers.arxiv_2607_06073.sub_lt_one_of_isMax_intervalDiscrepancy`.
* `Papers.arxiv_2607_06073.volume_real_inter_Icc_le_one_of_isSumFree`,
  `Papers.arxiv_2607_06073.volume_real_inter_Icc_zero_le_half_of_isSumFree`,
  `Papers.arxiv_2607_06073.leftEndDiscrepancy_eq_inter_Icc_zero_of_isSumFree`.

## Source correspondence

`product_set_arxiv.tex` (`arXiv:2607.06073`):
* Arbitrary-interval discrepancy supremum (`line 225`): `posDiscrepancy_eq_sSup_ordConnected`.
* Compact attainment of positive discrepancy (`lines 226–227, 975`):
  `exists_isMax_intervalDiscrepancy_of_isCompact`.
* Lemma `\label{discrepancy observation}` and strict closed remark (`lines 300–307`):
  `posDiscrepancy_le_of_disjoint_sub`,
  `posDiscrepancy_le_of_nullMeasurableSet_disjoint_sub`,
  `posDiscrepancy_lt_of_isClosed_disjoint_sub`.
* Lemma `\label{discrepancy observation2}` (`lines 309–318`):
  `posDiscrepancy_le_of_forall_length_le`, `forall_interval_le_iff_forall_Icc_le`,
  `posDiscrepancy_le_of_forall_interval_le`.
* Sum-free half-density bound on `[0, u]` (`line 373`):
  `volume_real_inter_Icc_zero_le_half_of_isSumFree`.
* Endpoint discrepancy attainment (`lines 847–851`):
  `exists_isMax_leftEndDiscrepancy_of_bddBelow`,
  `exists_isMax_rightEndDiscrepancy_of_bddAbove`.
* Lemma `\label{s<1}` (`lines 833–843`): `sub_lt_one_of_isMax_intervalDiscrepancy`.
* Length-`2` sum-free bound (`lines 916–919`):
  `volume_real_inter_Icc_le_one_of_isSumFree`.
-/

public section

open MeasureTheory Set
open scoped ENNReal Pointwise

namespace Papers.arxiv_2607_06073

private lemma volume_neg_eq (S : Set ℝ) : volume (-S) = volume S := by
  have h : -S = (-1 : ℝ) • S := by ext y; simp
  rw [h, Measure.addHaar_smul]
  simp

private lemma volume_real_inter_singleton (A : Set ℝ) (a : ℝ) :
    volume.real (A ∩ {a}) = 0 := by
  have h0 : volume (A ∩ {a}) = 0 := measure_mono_null inter_subset_right (measure_singleton a)
  simp [measureReal_def, h0]

/-! ### Lipschitz continuity and attainment of discrepancies -/

private lemma abs_volume_real_inter_Icc_sub_le (A : Set ℝ) {a₁ b₁ a₂ b₂ : ℝ} :
    |volume.real (A ∩ Icc a₁ b₁) - volume.real (A ∩ Icc a₂ b₂)| ≤ |a₁ - a₂| + |b₁ - b₂| := by
  have hsub : ∀ {x₁ y₁ x₂ y₂ : ℝ},
      volume.real (A ∩ Icc x₁ y₁) - volume.real (A ∩ Icc x₂ y₂) ≤ |x₁ - x₂| + |y₁ - y₂| := by
    intro x₁ y₁ x₂ y₂
    have hcov : A ∩ Icc x₁ y₁ ⊆ (A ∩ Icc x₂ y₂) ∪ (Icc (min x₁ x₂) (max x₁ x₂) ∪
        Icc (min y₁ y₂) (max y₁ y₂)) := by
      intro z ⟨hzA, hz1, hz2⟩
      by_cases h₂ : z ∈ Icc x₂ y₂
      · exact Or.inl ⟨hzA, h₂⟩
      · right
        simp only [mem_Icc, not_and_or, not_le] at h₂
        rcases h₂ with hlt | hgt
        · left; exact ⟨(min_le_left x₁ x₂).trans hz1, hlt.le.trans (le_max_right x₁ x₂)⟩
        · right; exact ⟨(min_le_right y₁ y₂).trans hgt.le, hz2.trans (le_max_left y₁ y₂)⟩
    have hfin1 : volume (A ∩ Icc x₂ y₂) ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp : volume (Icc x₂ y₂) ≠ ⊤) (measure_mono inter_subset_right)
    have hfin2 : volume (Icc (min x₁ x₂) (max x₁ x₂) ∪ Icc (min y₁ y₂) (max y₁ y₂)) ≠ ⊤ :=
      ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨by simp, by simp⟩)).ne
    have hm := measureReal_mono hcov
      ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨hfin1.lt_top, hfin2.lt_top⟩)).ne
    have hm2 := hm.trans (measureReal_union_le _ _)
    have hm3 := measureReal_union_le (μ := volume) (Icc (min x₁ x₂) (max x₁ x₂))
      (Icc (min y₁ y₂) (max y₁ y₂))
    rw [Real.volume_real_Icc_of_le min_le_max, Real.volume_real_Icc_of_le min_le_max,
      max_sub_min_eq_abs, max_sub_min_eq_abs, abs_sub_comm x₂ x₁, abs_sub_comm y₂ y₁] at hm3
    linarith
  have hrev := hsub (x₁ := a₂) (y₁ := b₂) (x₂ := a₁) (y₂ := b₁)
  rw [abs_sub_comm a₂ a₁, abs_sub_comm b₂ b₁] at hrev
  exact abs_le.mpr ⟨by linarith, hsub⟩

/-- Lipschitz bound for `intervalDiscrepancy` with respect to its interval endpoints. -/
lemma abs_intervalDiscrepancy_sub_le (A : Set ℝ) (a₁ b₁ a₂ b₂ : ℝ) :
    |intervalDiscrepancy A a₁ b₁ - intervalDiscrepancy A a₂ b₂| ≤
      3 * (|a₁ - a₂| + |b₁ - b₂|) := by
  rw [intervalDiscrepancy_def, intervalDiscrepancy_def]
  have h1 := abs_volume_real_inter_Icc_sub_le A (a₁ := a₁) (b₁ := b₁) (a₂ := a₂) (b₂ := b₂)
  have h2 : |-(b₁ - a₁) - -(b₂ - a₂)| ≤ |a₁ - a₂| + |b₁ - b₂| := by
    calc
      |-(b₁ - a₁) - -(b₂ - a₂)| = |(a₁ - a₂) - (b₁ - b₂)| := by ring_nf
      _ ≤ |a₁ - a₂| + |b₁ - b₂| := abs_sub _ _
  calc
    |2 * volume.real (A ∩ Icc a₁ b₁) - (b₁ - a₁) - (2 * volume.real (A ∩ Icc a₂ b₂) -
        (b₂ - a₂))| =
        |2 * (volume.real (A ∩ Icc a₁ b₁) - volume.real (A ∩ Icc a₂ b₂)) +
          (-(b₁ - a₁) - -(b₂ - a₂))| := by ring_nf
    _ ≤ |2 * (volume.real (A ∩ Icc a₁ b₁) - volume.real (A ∩ Icc a₂ b₂))| +
        |-(b₁ - a₁) - -(b₂ - a₂)| := abs_add_le _ _
    _ = 2 * |volume.real (A ∩ Icc a₁ b₁) - volume.real (A ∩ Icc a₂ b₂)| +
        |-(b₁ - a₁) - -(b₂ - a₂)| := by rw [abs_mul, abs_of_pos two_pos]
    _ ≤ 2 * (|a₁ - a₂| + |b₁ - b₂|) + (|a₁ - a₂| + |b₁ - b₂|) := by linarith
    _ = 3 * (|a₁ - a₂| + |b₁ - b₂|) := by ring

/-- Continuity of `(a, b) ↦ intervalDiscrepancy A a b`. -/
lemma continuous_intervalDiscrepancy (A : Set ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ intervalDiscrepancy A p.1 p.2) := by
  rw [Metric.continuous_iff]
  intro p ε hε
  refine ⟨ε / 6, by linarith, fun q hq ↦ ?_⟩
  have h1 : |q.1 - p.1| < ε / 6 := lt_of_le_of_lt (le_max_left _ _) hq
  have h2 : |q.2 - p.2| < ε / 6 := lt_of_le_of_lt (le_max_right _ _) hq
  calc
    dist (intervalDiscrepancy A q.1 q.2) (intervalDiscrepancy A p.1 p.2) =
        |intervalDiscrepancy A q.1 q.2 - intervalDiscrepancy A p.1 p.2| := Real.dist_eq _ _
    _ ≤ 3 * (|q.1 - p.1| + |q.2 - p.2|) := abs_intervalDiscrepancy_sub_le A q.1 q.2 p.1 p.2
    _ < 3 * (ε / 6 + ε / 6) := by linarith
    _ = ε := by ring

/-- For a bounded-below set of finite measure, `leftEndDiscrepancy A z` is attained at some
`r ≤ z`. -/
theorem exists_isMax_leftEndDiscrepancy_of_bddBelow {A : Set ℝ} (hAb : BddBelow A)
    (hAfin : volume A ≠ ⊤) (z : ℝ) :
    ∃ r : ℝ, r ≤ z ∧ intervalDiscrepancy A r z = leftEndDiscrepancy A z := by
  by_cases hAn : A.Nonempty
  · let L := min (sInf A) z
    have hLz : L ≤ z := min_le_right _ _
    have hK : IsCompact (Icc L z) := isCompact_Icc
    have hne : (Icc L z).Nonempty := ⟨z, hLz, le_rfl⟩
    have hcont : Continuous (fun r ↦ intervalDiscrepancy A r z) :=
      (continuous_intervalDiscrepancy A).comp (continuous_id.prodMk continuous_const)
    obtain ⟨r, hrK, hrmax⟩ := hK.exists_isMaxOn hne hcont.continuousOn
    refine ⟨r, hrK.2, le_antisymm (intervalDiscrepancy_le_leftEndDiscrepancy hAfin hrK.2) ?_⟩
    rw [leftEndDiscrepancy_le_iff hAfin z]
    intro x hxz
    rcases le_or_gt L x with hLx | hxL
    · exact hrmax ⟨hLx, hxz⟩
    · have hinter : A ∩ Icc x z = A ∩ Icc L z := by
        ext y; refine ⟨fun ⟨hyA, _, hyz⟩ ↦ ⟨hyA, min_le_of_left_le (csInf_le hAb hyA), hyz⟩,
          fun ⟨hyA, hyL, hyz⟩ ↦ ⟨hyA, hxL.le.trans hyL, hyz⟩⟩
      have hle : intervalDiscrepancy A x z ≤ intervalDiscrepancy A L z := by
        simp only [intervalDiscrepancy_def, hinter]; linarith
      exact hle.trans (hrmax ⟨le_rfl, hLz⟩)
  · rw [not_nonempty_iff_eq_empty.mp hAn]
    refine ⟨z, le_rfl, le_antisymm (intervalDiscrepancy_le_leftEndDiscrepancy (by simp) le_rfl) ?_⟩
    rw [leftEndDiscrepancy_le_iff (by simp) z]
    intro x hxz
    rw [intervalDiscrepancy_empty, intervalDiscrepancy_self]
    linarith

/-- For a bounded-above set of finite measure, `rightEndDiscrepancy A z` is attained at some
`r ≥ z`. -/
theorem exists_isMax_rightEndDiscrepancy_of_bddAbove {A : Set ℝ} (hAb : BddAbove A)
    (hAfin : volume A ≠ ⊤) (z : ℝ) :
    ∃ r : ℝ, z ≤ r ∧ intervalDiscrepancy A z r = rightEndDiscrepancy A z := by
  have hAb_neg : BddBelow (-A) := by
    obtain ⟨M, hM⟩ := hAb
    exact ⟨-M, fun x hx ↦ neg_le.mpr (hM hx)⟩
  have hAfin_neg : volume (-A) ≠ ⊤ := by rwa [volume_neg_eq]
  obtain ⟨s, hsz, hsmax⟩ := exists_isMax_leftEndDiscrepancy_of_bddBelow hAb_neg hAfin_neg (-z)
  refine ⟨-s, by linarith, ?_⟩
  have hneg := intervalDiscrepancy_neg A s (-z)
  rw [neg_neg] at hneg
  rw [← hneg, hsmax, leftEndDiscrepancy_neg]

/-- For a compact nonempty set `A : Set ℝ`, the positive discrepancy `posDiscrepancy A` is
attained on an interval `[a, b]` whose endpoints both belong to `A` (`a ≤ b`). -/
theorem exists_isMax_intervalDiscrepancy_of_isCompact {A : Set ℝ} (hAc : IsCompact A)
    (hAn : A.Nonempty) :
    ∃ a ∈ A, ∃ b ∈ A, a ≤ b ∧ intervalDiscrepancy A a b = posDiscrepancy A := by
  have hAfin : volume A ≠ ⊤ := hAc.measure_lt_top.ne
  by_cases hpos : 0 < posDiscrepancy A
  · let m := sInf A
    let M := sSup A
    let S : Set (ℝ × ℝ) := (Icc m M ×ˢ Icc m M) ∩ {p | p.1 ≤ p.2}
    have hSc : IsCompact S :=
      (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le continuous_fst continuous_snd)
    obtain ⟨x₀, hx₀⟩ := hAn
    have hx₀I : x₀ ∈ Icc m M := ⟨csInf_le hAc.bddBelow hx₀, le_csSup hAc.bddAbove hx₀⟩
    have hx₀S : (x₀, x₀) ∈ S := ⟨⟨hx₀I, hx₀I⟩, show x₀ ≤ x₀ from le_rfl⟩
    obtain ⟨⟨a₀, b₀⟩, ha₀S, hmax⟩ := hSc.exists_isMaxOn ⟨(x₀, x₀), hx₀S⟩
      (continuous_intervalDiscrepancy A).continuousOn
    have ha₀b₀ : a₀ ≤ b₀ := ha₀S.2
    have h0le : 0 ≤ intervalDiscrepancy A a₀ b₀ := by
      simpa using hmax hx₀S
    have hdisc_eq : intervalDiscrepancy A a₀ b₀ = posDiscrepancy A := by
      refine le_antisymm (intervalDiscrepancy_le_posDiscrepancy hAfin ha₀b₀) ?_
      rw [posDiscrepancy_le_iff hAfin]
      intro a b hab
      by_cases hle : max a m ≤ min b M
      · have hinter : A ∩ Icc a b = A ∩ Icc (max a m) (min b M) := by
          ext x
          refine ⟨fun ⟨hxA, hxa, hxb⟩ ↦ ⟨hxA, max_le hxa (csInf_le hAc.bddBelow hxA),
            le_min hxb (le_csSup hAc.bddAbove hxA)⟩, fun ⟨hxA, hx1, hx2⟩ ↦
            ⟨hxA, (le_max_left a m).trans hx1, hx2.trans (min_le_left b M)⟩⟩
        have hdiscle : intervalDiscrepancy A a b ≤
            intervalDiscrepancy A (max a m) (min b M) := by
          simp only [intervalDiscrepancy_def, hinter]
          linarith [le_max_left a m, min_le_left b M]
        have hmemS : (max a m, min b M) ∈ S :=
          ⟨⟨⟨le_max_right _ _, hle.trans (min_le_right _ _)⟩,
            ⟨(le_max_right _ _).trans hle, min_le_right _ _⟩⟩, hle⟩
        exact hdiscle.trans (hmax hmemS)
      · have hinter : A ∩ Icc a b = ∅ := by
          ext x; simp only [mem_inter_iff, mem_Icc, mem_empty_iff_false, iff_false, not_and]
          intro hxA hxa hxb
          have hxm : m ≤ x := csInf_le hAc.bddBelow hxA
          have hxM : x ≤ M := le_csSup hAc.bddAbove hxA
          exact hle (le_min (max_le (hxa.trans hxb) (hxm.trans hxb))
            (max_le (hxa.trans hxM) (hxm.trans hxM)))
        have hnonpos : intervalDiscrepancy A a b ≤ 0 := by
          rw [intervalDiscrepancy_def, hinter]; simp; linarith
        exact hnonpos.trans h0le
    have hvolpos : 0 < volume.real (A ∩ Icc a₀ b₀) := by
      have : 0 < intervalDiscrepancy A a₀ b₀ := hdisc_eq.symm ▸ hpos
      linarith [intervalDiscrepancy_le_volume_real A ha₀b₀]
    have hAne : (A ∩ Icc a₀ b₀).Nonempty := by
      by_contra hem
      rw [not_nonempty_iff_eq_empty.mp hem] at hvolpos
      simp at hvolpos
    let a := sInf (A ∩ Icc a₀ b₀)
    let b := sSup (A ∩ Icc a₀ b₀)
    have hcomp : IsCompact (A ∩ Icc a₀ b₀) := hAc.inter_right isClosed_Icc
    have ha_mem := hcomp.sInf_mem hAne
    have hb_mem := hcomp.sSup_mem hAne
    have hab : a ≤ b := (csInf_le hcomp.bddBelow hAne.some_mem).trans
      (le_csSup hcomp.bddAbove hAne.some_mem)
    have hinter : A ∩ Icc a₀ b₀ = A ∩ Icc a b := by
      ext x
      exact ⟨fun hx ↦ ⟨hx.1, csInf_le hcomp.bddBelow hx, le_csSup hcomp.bddAbove hx⟩,
        fun ⟨hxA, hxa, hxb⟩ ↦ ⟨hxA, ha_mem.2.1.trans hxa, hxb.trans hb_mem.2.2⟩⟩
    have hge : intervalDiscrepancy A a₀ b₀ ≤ intervalDiscrepancy A a b := by
      simp only [intervalDiscrepancy_def, hinter]; linarith [ha_mem.2.1, hb_mem.2.2]
    exact ⟨a, ha_mem.1, b, hb_mem.1, hab,
      le_antisymm (intervalDiscrepancy_le_posDiscrepancy hAfin hab) (hdisc_eq ▸ hge)⟩
  · have hzero : posDiscrepancy A = 0 :=
      le_antisymm (not_lt.mp hpos) (posDiscrepancy_nonneg hAfin)
    obtain ⟨x₀, hx₀⟩ := hAn
    exact ⟨x₀, hx₀, x₀, hx₀, le_rfl, by simp [hzero]⟩

/-! ### Connected closed-intersection lemma and discrepancy observations -/

/-- If `S₁, S₂ ⊆ [u, v]` are nonempty closed sets with `|S₁| + |S₂| ≥ v - u`, then `S₁` and `S₂`
intersect. -/
theorem exists_mem_inter_of_isClosed_subset_Icc {u v : ℝ} (huv : u ≤ v) {S₁ S₂ : Set ℝ}
    (hS₁c : IsClosed S₁) (hS₂c : IsClosed S₂) (hS₁sub : S₁ ⊆ Icc u v)
    (hS₂sub : S₂ ⊆ Icc u v) (hS₁ne : S₁.Nonempty) (hS₂ne : S₂.Nonempty)
    (hvol : v - u ≤ volume.real S₁ + volume.real S₂) :
    (S₁ ∩ S₂).Nonempty := by
  rcases eq_or_lt_of_le huv with rfl | hlt
  · obtain ⟨x, hx⟩ := hS₁ne
    obtain ⟨y, hy⟩ := hS₂ne
    have hxu : x = u := le_antisymm (hS₁sub hx).2 (hS₁sub hx).1
    have hyu : y = u := le_antisymm (hS₂sub hy).2 (hS₂sub hy).1
    exact ⟨u, hxu ▸ hx, hyu ▸ hy⟩
  · by_contra hdisj
    have hdj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hdisj ⟨x, hx₁, hx₂⟩
    have hS₁fin : volume S₁ ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp : volume (Icc u v) ≠ ⊤) (measure_mono hS₁sub)
    have hS₂fin : volume S₂ ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp : volume (Icc u v) ≠ ⊤) (measure_mono hS₂sub)
    have huni_vol : volume.real (S₁ ∪ S₂) = volume.real S₁ + volume.real S₂ :=
      measureReal_union hdj hS₂c.measurableSet hS₁fin hS₂fin
    have huni_le : volume.real (S₁ ∪ S₂) ≤ v - u :=
      (measureReal_mono (union_subset hS₁sub hS₂sub) (by simp)).trans_eq
        (Real.volume_real_Icc_of_le huv)
    have heq_vol : volume.real (S₁ ∪ S₂) = v - u := le_antisymm huni_le (huni_vol ▸ hvol)
    have hopen : IsOpen (Ioo u v \ (S₁ ∪ S₂)) :=
      isOpen_Ioo.sdiff (hS₁c.union hS₂c)
    have hnull : volume (Ioo u v \ (S₁ ∪ S₂)) = 0 := by
      have hsub : Ioo u v \ (S₁ ∪ S₂) ⊆ Icc u v \ (S₁ ∪ S₂) :=
        sdiff_subset_sdiff_left Ioo_subset_Icc_self
      have h1 := measureReal_inter_add_sdiff (μ := volume) (s := Icc u v) (t := S₁ ∪ S₂)
        (hS₁c.union hS₂c).measurableSet (by simp)
      rw [inter_eq_right.mpr (union_subset hS₁sub hS₂sub), Real.volume_real_Icc_of_le huv,
        heq_vol] at h1
      have hzero : volume.real (Icc u v \ (S₁ ∪ S₂)) = 0 := by linarith
      have hfin : volume (Icc u v \ (S₁ ∪ S₂)) ≠ ⊤ :=
        ne_top_of_le_ne_top (by simp : volume (Icc u v) ≠ ⊤) (measure_mono sdiff_subset)
      rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hzero
      exact le_zero_iff.mp ((measure_mono hsub).trans_eq (hzero.resolve_right hfin))
    have hem : Ioo u v \ (S₁ ∪ S₂) = ∅ := hopen.measure_zero_iff_eq_empty.mp hnull
    have hIoo_sub : Ioo u v ⊆ S₁ ∪ S₂ := sdiff_eq_empty.mp hem
    have hIcc_sub : Icc u v ⊆ S₁ ∪ S₂ := by
      rw [← closure_Ioo hlt.ne]
      exact (hS₁c.union hS₂c).closure_subset_iff.mpr hIoo_sub
    have hne_inter := isPreconnected_closed_iff.mp (isPreconnected_Icc (a := u) (b := v))
      S₁ S₂ hS₁c hS₂c hIcc_sub (hS₁ne.mono (subset_inter hS₁sub le_rfl))
      (hS₂ne.mono (subset_inter hS₂sub le_rfl))
    obtain ⟨z, _, hz1, hz2⟩ := hne_inter
    exact hdisj ⟨z, hz1, hz2⟩

/-- If `A` is measurable with finite measure, `δ > 0`, and `A` is disjoint from `A - δ`, then
`d(A) ≤ δ`. -/
theorem posDiscrepancy_le_of_disjoint_sub {A : Set ℝ} (hAm : MeasurableSet A)
    (hAfin : volume A ≠ ⊤) {δ : ℝ} (hδ : 0 < δ) (hdisj : Disjoint A ((· - δ) '' A)) :
    posDiscrepancy A ≤ δ := by
  rw [posDiscrepancy_le_iff hAfin]
  intro a b hab
  let A' := A ∩ Icc a b
  have hA'm : MeasurableSet A' := hAm.inter measurableSet_Icc
  have hA'sh_m : MeasurableSet ((-δ) +ᵥ A') := hA'm.const_vadd (-δ)
  have hA'sh_eq : (-δ) +ᵥ A' = (· - δ) '' A' := by
    ext x
    simp only [mem_vadd_set, vadd_eq_add, mem_image]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ ⟨y, hy, by linarith⟩,
      fun ⟨y, hy, hyx⟩ ↦ ⟨y, hy, by linarith⟩⟩
  have hdisj' : Disjoint A' ((-δ) +ᵥ A') := by
    rw [hA'sh_eq]
    exact hdisj.mono inter_subset_left (image_mono inter_subset_left)
  have hsub : A' ∪ ((-δ) +ᵥ A') ⊆ Icc (a - δ) b := by
    rintro x (⟨_, hx1, hx2⟩ | ⟨y, ⟨_, hy1, hy2⟩, rfl⟩)
    · exact ⟨by linarith, hx2⟩
    · simp only [vadd_eq_add]; exact ⟨by linarith, by linarith⟩
  have hfin1 : volume A' ≠ ⊤ := ne_top_of_le_ne_top hAfin (measure_mono inter_subset_left)
  have hfin2 : volume ((-δ) +ᵥ A') ≠ ⊤ := by rwa [measure_vadd]
  have hvol := measureReal_mono hsub (by simp : volume (Icc (a - δ) b) ≠ ⊤)
  rw [measureReal_union hdisj' hA'sh_m hfin1 hfin2, Real.volume_real_Icc_of_le (by linarith),
    measureReal_def (s := (-δ) +ᵥ A'), measure_vadd, ← measureReal_def] at hvol
  rw [intervalDiscrepancy_def]
  linarith

private lemma volume_inter_eq_of_Ioo_subset_of_subset_Icc (A I : Set ℝ) {a b : ℝ}
    (h1 : Ioo a b ⊆ I) (h2 : I ⊆ Icc a b) :
    volume (A ∩ I) = volume (A ∩ Icc a b) := by
  refine le_antisymm (measure_mono (inter_subset_inter_right A h2)) ?_
  have hcov : A ∩ Icc a b ⊆ (A ∩ I) ∪ ({a} ∪ {b}) := by
    rintro x ⟨hxA, hax, hxb⟩
    rcases eq_or_lt_of_le hax with rfl | hax'
    · exact Or.inr (Or.inl rfl)
    · rcases eq_or_lt_of_le hxb with rfl | hxb'
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl ⟨hxA, h1 ⟨hax', hxb'⟩⟩
  have hnull : volume ({a} ∪ {b} : Set ℝ) = 0 :=
    measure_union_null (measure_singleton a) (measure_singleton b)
  calc
    volume (A ∩ Icc a b) ≤ volume ((A ∩ I) ∪ ({a} ∪ {b})) := measure_mono hcov
    _ ≤ volume (A ∩ I) + volume ({a} ∪ {b} : Set ℝ) := measure_union_le _ _
    _ = volume (A ∩ I) := by rw [hnull, add_zero]

private lemma exists_Icc_of_ordConnected {I : Set ℝ} (hI : I.OrdConnected)
    (hIb : Bornology.IsBounded I) (hIne : I.Nonempty) :
    ∃ a b : ℝ, a ≤ b ∧ Ioo a b ⊆ I ∧ I ⊆ Icc a b := by
  refine ⟨sInf I, sSup I,
    (csInf_le hIb.bddBelow hIne.some_mem).trans (le_csSup hIb.bddAbove hIne.some_mem),
    fun x ⟨hax, hxb⟩ ↦ ?_,
    fun x hx ↦ ⟨csInf_le hIb.bddBelow hx, le_csSup hIb.bddAbove hx⟩⟩
  obtain ⟨y, hy, hyx⟩ := exists_lt_of_csInf_lt hIne hax
  obtain ⟨z, hz, hxz⟩ := exists_lt_of_lt_csSup hIne hxb
  exact hI.out hy hz ⟨hyx.le, hxz.le⟩

/-- Positive discrepancy `d(A)` equals the supremum of `2 |A ∩ I| - |I|` over all bounded
intervals `I : Set ℝ` (`I.OrdConnected ∧ Bornology.IsBounded I`). -/
theorem posDiscrepancy_eq_sSup_ordConnected (A : Set ℝ) :
    posDiscrepancy A =
      sSup {r : ℝ | ∃ I : Set ℝ, I.OrdConnected ∧ Bornology.IsBounded I ∧
        r = 2 * volume.real (A ∩ I) - volume.real I} := by
  rw [posDiscrepancy_def]
  congr 1; ext r
  constructor
  · rintro ⟨a, b, hab, rfl⟩
    refine ⟨Icc a b, ordConnected_Icc, Metric.isBounded_Icc a b, ?_⟩
    rw [intervalDiscrepancy_def, Real.volume_real_Icc_of_le hab]
  · rintro ⟨I, hI, hIb, rfl⟩
    rcases I.eq_empty_or_nonempty with rfl | hIne
    · refine ⟨0, 0, le_rfl, ?_⟩
      simp
    · obtain ⟨a, b, hab, hIoo, hIcc⟩ := exists_Icc_of_ordConnected hI hIb hIne
      have hAI : volume.real (A ∩ I) = volume.real (A ∩ Icc a b) := by
        simp only [measureReal_def, volume_inter_eq_of_Ioo_subset_of_subset_Icc A I hIoo hIcc]
      have hIvol : volume.real I = volume.real (Icc a b) := by
        have h := volume_inter_eq_of_Ioo_subset_of_subset_Icc univ I hIoo hIcc
        rw [univ_inter, univ_inter] at h
        simp only [measureReal_def, h]
      refine ⟨a, b, hab, ?_⟩
      rw [hAI, hIvol, intervalDiscrepancy_def, Real.volume_real_Icc_of_le hab]

/-- Lebesgue-measurable extension of Lemma `discrepancy observation`: if `A` is Lebesgue
measurable (`NullMeasurableSet A volume`) with finite measure, `δ > 0`, and `A` is disjoint
from `A - δ`, then `d(A) ≤ δ`. -/
theorem posDiscrepancy_le_of_nullMeasurableSet_disjoint_sub {A : Set ℝ}
    (hAm : NullMeasurableSet A volume) (hAfin : volume A ≠ ⊤) {δ : ℝ} (hδ : 0 < δ)
    (hdisj : Disjoint A ((· - δ) '' A)) :
    posDiscrepancy A ≤ δ := by
  obtain ⟨B, hBA, hBm, hBae⟩ := hAm.exists_measurable_subset_ae_eq
  have hBfin : volume B ≠ ⊤ := ne_top_of_le_ne_top hAfin (measure_mono hBA)
  have hBdisj : Disjoint B ((· - δ) '' B) := hdisj.mono hBA (image_mono hBA)
  have hBle : posDiscrepancy B ≤ δ :=
    posDiscrepancy_le_of_disjoint_sub hBm hBfin hδ hBdisj
  have hdisc_eq : posDiscrepancy A = posDiscrepancy B := by
    rw [posDiscrepancy_def, posDiscrepancy_def]
    congr 1; ext r
    have hvol : ∀ a b : ℝ, volume.real (A ∩ Icc a b) = volume.real (B ∩ Icc a b) := fun a b ↦ by
      have h : B ∩ Icc a b =ᵐ[volume] A ∩ Icc a b := hBae.inter (by rfl)
      simp only [measureReal_def, measure_congr h]
    simp only [intervalDiscrepancy_def, hvol]
  exact hdisc_eq ▸ hBle

/-- If `A` is closed with finite measure, `δ > 0`, and `A` is disjoint from `A - δ`, then
`d(A) < δ` strictly. -/
theorem posDiscrepancy_lt_of_isClosed_disjoint_sub {A : Set ℝ} (hAc : IsClosed A)
    (hAfin : volume A ≠ ⊤) {δ : ℝ} (hδ : 0 < δ) (hdisj : Disjoint A ((· - δ) '' A)) :
    posDiscrepancy A < δ := by
  by_contra hge
  have hle : posDiscrepancy A ≤ δ :=
    posDiscrepancy_le_of_disjoint_sub hAc.measurableSet hAfin hδ hdisj
  have heq : posDiscrepancy A = δ := le_antisymm hle (not_lt.mp hge)
  have hhalf : ∃ a b : ℝ, a ≤ b ∧ δ / 2 < intervalDiscrepancy A a b := by
    by_contra hno
    push Not at hno
    have : posDiscrepancy A ≤ δ / 2 := (posDiscrepancy_le_iff hAfin).mpr hno
    linarith
  have hbdd : ∃ R : ℝ, 0 < R ∧ volume.real (A \ Icc (-R) R) < δ / 4 := by
    have htend := tendsto_measure_iUnion_atTop (μ := volume)
      (s := fun n : ℕ ↦ A ∩ Icc (-(n : ℝ)) n) (fun m n hmn ↦ inter_subset_inter_right A
        (Icc_subset_Icc (neg_le_neg (by exact_mod_cast hmn)) (by exact_mod_cast hmn)))
    have huni : (⋃ n : ℕ, A ∩ Icc (-(n : ℝ)) n) = A := by
      ext x; constructor
      · rintro ⟨_, ⟨n, rfl⟩, hx⟩; exact hx.1
      · intro hx
        obtain ⟨n, hn⟩ := exists_nat_ge |x|
        exact mem_iUnion.mpr ⟨n, hx, neg_le_of_abs_le hn, (le_abs_self x).trans hn⟩
    rw [huni] at htend
    have htendR : Filter.Tendsto (fun n : ℕ ↦ volume.real (A ∩ Icc (-(n : ℝ)) n))
        Filter.atTop (nhds (volume.real A)) :=
      (ENNReal.tendsto_toReal hAfin).comp htend
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htendR (δ / 4) (by linarith)
    let R : ℝ := max (N : ℝ) 1
    refine ⟨R, by positivity, ?_⟩
    have hsub : A ∩ Icc (-(N : ℝ)) N ⊆ A ∩ Icc (-R) R :=
      inter_subset_inter_right A (Icc_subset_Icc (neg_le_neg (le_max_left _ _)) (le_max_left _ _))
    have hfinR : volume (A ∩ Icc (-R) R) ≠ ⊤ :=
      ne_top_of_le_ne_top hAfin (measure_mono inter_subset_left)
    have h1 := abs_sub_lt_iff.mp (hN N le_rfl)
    have hle1 : volume.real (A ∩ Icc (-(N : ℝ)) N) ≤ volume.real (A ∩ Icc (-R) R) :=
      measureReal_mono hsub hfinR
    have hsplit := measureReal_inter_add_sdiff (s := A) (t := Icc (-R) R) measurableSet_Icc hAfin
    linarith
  obtain ⟨R, hRpos, hRtail⟩ := hbdd
  have hcomp : IsCompact (A ∩ Icc (-R) R) := isCompact_Icc.inter_left hAc
  obtain ⟨a₀, b₀, ha₀b₀, hgt₀⟩ := hhalf
  let K : Set ℝ := A ∩ Icc (-R) R
  have hKne : K.Nonempty := by
    by_contra hem
    rw [not_nonempty_iff_eq_empty] at hem
    have hsub : A ∩ Icc a₀ b₀ ⊆ A \ Icc (-R) R := fun x ⟨hxA, hxab⟩ ↦
      ⟨hxA, fun hxR ↦ notMem_empty x (hem ▸ ⟨hxA, hxR⟩)⟩
    have hfin : volume (A \ Icc (-R) R) ≠ ⊤ :=
      ne_top_of_le_ne_top hAfin (measure_mono sdiff_subset)
    have hle1 : volume.real (A ∩ Icc a₀ b₀) ≤ volume.real (A \ Icc (-R) R) :=
      measureReal_mono hsub hfin
    have hle2 := intervalDiscrepancy_le_volume_real A ha₀b₀
    linarith
  let R2 : ℝ := R + δ / 2
  have hR2 : R2 = R + δ / 2 := rfl
  let K2 : Set ℝ := A ∩ Icc (-R2) R2
  have hK2c : IsCompact K2 := isCompact_Icc.inter_left hAc
  have hK2ne : K2.Nonempty := hKne.mono (inter_subset_inter_right A
    (Icc_subset_Icc (by linarith) (by linarith)))
  have hK2disj : Disjoint K2 ((· - δ) '' K2) :=
    hdisj.mono inter_subset_left (image_mono inter_subset_left)
  have hK2lt : posDiscrepancy K2 < δ := by
    have hle2 := posDiscrepancy_le_of_disjoint_sub hK2c.measurableSet hK2c.measure_lt_top.ne hδ
      hK2disj
    by_contra hge2
    have heq2 : posDiscrepancy K2 = δ := le_antisymm hle2 (not_lt.mp hge2)
    obtain ⟨a2, ha2, b2, -, hab2, hmaxK2⟩ :=
      exists_isMax_intervalDiscrepancy_of_isCompact hK2c hK2ne
    have hvolsum : (b2 - (a2 - δ)) ≤ volume.real (K2 ∩ Icc a2 b2) +
        volume.real ((-δ) +ᵥ (K2 ∩ Icc a2 b2)) := by
      have hdisc2 : intervalDiscrepancy K2 a2 b2 = δ := hmaxK2.trans heq2
      rw [intervalDiscrepancy_def] at hdisc2
      rw [measureReal_def (s := (-δ) +ᵥ (K2 ∩ Icc a2 b2)), measure_vadd, ← measureReal_def]
      linarith
    have hK2sub1 : K2 ∩ Icc a2 b2 ⊆ Icc (a2 - δ) b2 := fun x ⟨_, hx1, hx2⟩ ↦ ⟨by linarith, hx2⟩
    have hK2sub2 : (-δ) +ᵥ (K2 ∩ Icc a2 b2) ⊆ Icc (a2 - δ) b2 := by
      rintro x ⟨y, ⟨_, hy1, hy2⟩, rfl⟩
      simp only [vadd_eq_add]; exact ⟨by linarith, by linarith⟩
    have hK2c1 : IsClosed (K2 ∩ Icc a2 b2) := hK2c.isClosed.inter isClosed_Icc
    have hK2c2 : IsClosed ((-δ) +ᵥ (K2 ∩ Icc a2 b2)) := hK2c1.vadd (-δ)
    obtain ⟨z, hz1, hz2⟩ := exists_mem_inter_of_isClosed_subset_Icc (by linarith) hK2c1 hK2c2
      hK2sub1 hK2sub2 ⟨a2, ha2, le_rfl, hab2⟩ ⟨-δ + a2, a2, ⟨ha2, le_rfl, hab2⟩, rfl⟩ hvolsum
    rcases hz2 with ⟨w, hw, hzw⟩
    simp only [vadd_eq_add] at hzw
    exact Set.disjoint_left.mp hK2disj hz1.1 ⟨w, hw.1, by linarith⟩
  have hbound : ∀ c d : ℝ, c ≤ d → intervalDiscrepancy A c d ≤ max (δ / 2) (posDiscrepancy K2) := by
    intro c d hcd
    by_cases hbig : intervalDiscrepancy A c d ≤ δ / 2
    · exact hbig.trans (le_max_left _ _)
    · rw [not_le] at hbig
      have hfin_tail : volume (A \ Icc (-R) R) ≠ ⊤ :=
        ne_top_of_le_ne_top hAfin (measure_mono sdiff_subset)
      have hcR : c ≤ R := by
        by_contra hc_gt
        rw [not_le] at hc_gt
        have hsub : A ∩ Icc c d ⊆ A \ Icc (-R) R := fun x ⟨hxA, hxc, _⟩ ↦
          ⟨hxA, fun hxR ↦ absurd (hc_gt.trans_le hxc) (not_lt.mpr hxR.2)⟩
        linarith [measureReal_mono hsub hfin_tail, intervalDiscrepancy_le_volume_real A hcd]
      have hdR : -R ≤ d := by
        by_contra hd_lt
        rw [not_le] at hd_lt
        have hsub : A ∩ Icc c d ⊆ A \ Icc (-R) R := fun x ⟨hxA, _, hxd⟩ ↦
          ⟨hxA, fun hxR ↦ absurd (hxd.trans_lt hd_lt) (not_lt.mpr hxR.1)⟩
        linarith [measureReal_mono hsub hfin_tail, intervalDiscrepancy_le_volume_real A hcd]
      let c' : ℝ := if c < -R2 then -R else c
      let d' : ℝ := if R2 < d then R else d
      have hc'lo : -R2 ≤ c' := by dsimp only [c']; split_ifs with hc <;> linarith
      have hd'hi : d' ≤ R2 := by dsimp only [d']; split_ifs with hd <;> linarith
      have hc'R : c' ≤ R := by dsimp only [c']; split_ifs <;> linarith
      have hc'd' : c' ≤ d' := by dsimp only [c', d']; split_ifs <;> linarith
      have hc'le : intervalDiscrepancy A c d ≤ intervalDiscrepancy A c' d := by
        dsimp only [c']; split_ifs with hc
        · have hsub : A ∩ Ico c (-R) ⊆ A \ Icc (-R) R := fun x ⟨hxA, _, hxR⟩ ↦
            ⟨hxA, fun h ↦ absurd h.1 (not_le.mpr hxR)⟩
          have hvol : volume.real (A ∩ Icc c (-R)) ≤ volume.real (A \ Icc (-R) R) := by
            rw [measureReal_def, ← volume_inter_Ico_eq_Icc, ← measureReal_def]
            exact measureReal_mono hsub hfin_tail
          have hneg : intervalDiscrepancy A c (-R) ≤ 0 := by
            rw [intervalDiscrepancy_def]; linarith
          rw [intervalDiscrepancy_add A (by linarith : c ≤ -R) hdR]
          linarith
        · exact le_rfl
      have hd'le : intervalDiscrepancy A c' d ≤ intervalDiscrepancy A c' d' := by
        dsimp only [d']; split_ifs with hd
        · have hsub : A ∩ Ioc R d ⊆ A \ Icc (-R) R := fun x ⟨hxA, hxR, _⟩ ↦
            ⟨hxA, fun h ↦ absurd h.2 (not_le.mpr hxR)⟩
          have hvol : volume.real (A ∩ Icc R d) ≤ volume.real (A \ Icc (-R) R) := by
            rw [measureReal_def, ← volume_inter_Ioc_eq_Icc, ← measureReal_def]
            exact measureReal_mono hsub hfin_tail
          have hneg : intervalDiscrepancy A R d ≤ 0 := by
            rw [intervalDiscrepancy_def]; linarith
          rw [intervalDiscrepancy_add A hc'R (by linarith : R ≤ d)]
          linarith
        · exact le_rfl
      have hinter : A ∩ Icc c' d' = K2 ∩ Icc c' d' := by
        ext x; refine ⟨fun ⟨hxA, h1, h2⟩ ↦ ⟨⟨hxA, hc'lo.trans h1, h2.trans hd'hi⟩, h1, h2⟩,
          fun ⟨⟨hxA, _⟩, h1, h2⟩ ↦ ⟨hxA, h1, h2⟩⟩
      have hdisc_K2 : intervalDiscrepancy A c' d' = intervalDiscrepancy K2 c' d' := by
        simp only [intervalDiscrepancy_def, hinter]
      exact (hc'le.trans hd'le).trans (le_max_of_le_right
        (hdisc_K2 ▸ intervalDiscrepancy_le_posDiscrepancy hK2c.measure_lt_top.ne hc'd'))
  have hle_max : posDiscrepancy A ≤ max (δ / 2) (posDiscrepancy K2) :=
    (posDiscrepancy_le_iff hAfin).mpr hbound
  have hlt_max : max (δ / 2) (posDiscrepancy K2) < δ := max_lt (by linarith) hK2lt
  linarith

/-- If `δ > 0` and `|A ∩ [x, x + δ]| ≤ δ / 2` for every `x : ℝ`, then `d(A) ≤ δ`. -/
theorem posDiscrepancy_le_of_forall_length_le {A : Set ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hbound : ∀ x : ℝ, volume.real (A ∩ Icc x (x + δ)) ≤ δ / 2) :
    posDiscrepancy A ≤ δ := by
  rw [posDiscrepancy_def]
  refine csSup_le ⟨0, 0, 0, le_rfl, by simp⟩ fun r ⟨a, b, hab, hr⟩ ↦ hr ▸ ?_
  let k : ℕ := Nat.floor ((b - a) / δ)
  have hk_le : (k : ℝ) ≤ (b - a) / δ := Nat.floor_le (div_nonneg (sub_nonneg.mpr hab) hδ.le)
  have hlt_k1 : (b - a) / δ < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  let b' : ℝ := a + (k : ℝ) * δ
  have hab' : a ≤ b' := by
    have : 0 ≤ (k : ℝ) * δ := mul_nonneg (Nat.cast_nonneg k) hδ.le
    linarith
  have hb'b : b' ≤ b := by
    have := (le_div_iff₀ hδ).mp hk_le
    linarith
  have hbb' : b - b' < δ := by
    have := (div_lt_iff₀ hδ).mp hlt_k1
    linarith
  have hchunk : ∀ m : ℕ, volume.real (A ∩ Icc a (a + (m : ℝ) * δ)) ≤ (m : ℝ) * (δ / 2) := by
    intro m
    induction m with
    | zero => simp [volume_real_inter_singleton]
    | succ m ih =>
      have h1 : a ≤ a + (m : ℝ) * δ := by
        have : 0 ≤ (m : ℝ) * δ := mul_nonneg (Nat.cast_nonneg m) hδ.le
        linarith
      have h2 : a + (m : ℝ) * δ ≤ a + ((m + 1 : ℕ) : ℝ) * δ := by
        push_cast; linarith
      have hdisc_add := intervalDiscrepancy_add A h1 h2
      have hb_m : intervalDiscrepancy A (a + (m : ℝ) * δ) (a + ((m + 1 : ℕ) : ℝ) * δ) ≤ 0 := by
        rw [intervalDiscrepancy_def]
        have heq : a + ((m + 1 : ℕ) : ℝ) * δ = (a + (m : ℝ) * δ) + δ := by
          push_cast; ring
        rw [heq]
        linarith [hbound (a + (m : ℝ) * δ)]
      simp only [intervalDiscrepancy_def] at hdisc_add hb_m
      push_cast at hdisc_add hb_m ih ⊢
      linarith
  have hdisc_ab' : intervalDiscrepancy A a b' ≤ 0 := by
    rw [intervalDiscrepancy_def]
    have hm := hchunk k
    dsimp only [b']
    linarith
  have hdisc_b'b : intervalDiscrepancy A b' b ≤ δ :=
    (intervalDiscrepancy_le_sub A hb'b).trans hbb'.le
  rw [intervalDiscrepancy_add A hab' hb'b]
  linarith

/-- For `0 < δ`, bounded subinterval density `|A ∩ I| ≤ δ / 2` over all bounded intervals `I` of
length `δ` is equivalent to `|A ∩ [x, x + δ]| ≤ δ / 2` for all `x : ℝ`. -/
theorem forall_interval_le_iff_forall_Icc_le {A : Set ℝ} {δ : ℝ} (hδ : 0 < δ) :
    (∀ I : Set ℝ, I.OrdConnected → Bornology.IsBounded I → volume.real I = δ →
      volume.real (A ∩ I) ≤ δ / 2) ↔
    (∀ x : ℝ, volume.real (A ∩ Icc x (x + δ)) ≤ δ / 2) := by
  constructor
  · intro h x
    refine h (Icc x (x + δ)) ordConnected_Icc (Metric.isBounded_Icc x (x + δ)) ?_
    rw [Real.volume_real_Icc_of_le (by linarith)]
    ring
  · intro h I hI hIb hIlen
    have hIne : I.Nonempty := by
      by_contra hem
      rw [not_nonempty_iff_eq_empty.mp hem, measureReal_empty] at hIlen
      linarith
    obtain ⟨a, b, hab, hIoo, hIcc⟩ := exists_Icc_of_ordConnected hI hIb hIne
    have hAI : volume.real (A ∩ I) = volume.real (A ∩ Icc a b) := by
      simp only [measureReal_def, volume_inter_eq_of_Ioo_subset_of_subset_Icc A I hIoo hIcc]
    have hIvol : volume.real I = b - a := by
      have hm := volume_inter_eq_of_Ioo_subset_of_subset_Icc univ I hIoo hIcc
      rw [univ_inter, univ_inter] at hm
      rw [measureReal_def, hm, ← measureReal_def, Real.volume_real_Icc_of_le hab]
    have hb : b = a + δ := by linarith
    rw [hAI, hb]
    exact h a

/-- If `δ > 0` and `|A ∩ I| ≤ δ / 2` for every bounded interval `I` of length `δ`, then
`d(A) ≤ δ`. -/
theorem posDiscrepancy_le_of_forall_interval_le {A : Set ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hbound : ∀ I : Set ℝ, I.OrdConnected → Bornology.IsBounded I → volume.real I = δ →
      volume.real (A ∩ I) ≤ δ / 2) :
    posDiscrepancy A ≤ δ :=
  posDiscrepancy_le_of_forall_length_le hδ ((forall_interval_le_iff_forall_Icc_le hδ).mp hbound)

/-- If `A` is compact with `A ∩ (A - 1) = ∅` and `intervalDiscrepancy A a b = posDiscrepancy A`,
then `b - a < 1`. -/
theorem sub_lt_one_of_isMax_intervalDiscrepancy {A : Set ℝ} (hAc : IsCompact A)
    (hdisj : Disjoint A ((· - 1) '' A)) {a b : ℝ}
    (hmax : intervalDiscrepancy A a b = posDiscrepancy A) :
    b - a < 1 := by
  have hAfin : volume A ≠ ⊤ := hAc.measure_lt_top.ne
  have hbal : ∀ c ∈ Icc a b, 0 ≤ intervalDiscrepancy A a c ∧ 0 ≤ intervalDiscrepancy A c b := by
    intro c ⟨hac, hcb⟩
    have h1 := intervalDiscrepancy_le_posDiscrepancy hAfin hac
    have h2 := intervalDiscrepancy_le_posDiscrepancy hAfin hcb
    have hadd := intervalDiscrepancy_add A hac hcb
    constructor <;> linarith
  by_contra hge
  rw [not_lt] at hge
  rcases lt_or_eq_of_le hge with hgt | heq
  · rcases le_or_gt 2 (b - a) with h2 | hlt2
    · let A₁ := A ∩ Icc a (a + 1)
      let A₂ := A ∩ Icc (a + 1) (a + 2)
      have hA₁c : IsClosed A₁ := hAc.isClosed.inter isClosed_Icc
      have hA₂c : IsClosed A₂ := hAc.isClosed.inter isClosed_Icc
      have hA₂sh : IsClosed ((-1 : ℝ) +ᵥ A₂) := hA₂c.vadd (-1)
      have hsub1 : A₁ ⊆ Icc a (a + 1) := inter_subset_right
      have hsub2 : (-1 : ℝ) +ᵥ A₂ ⊆ Icc a (a + 1) := by
        rintro x ⟨y, ⟨_, hy1, hy2⟩, rfl⟩
        simp only [vadd_eq_add]; exact ⟨by linarith, by linarith⟩
      have hdj : Disjoint A₁ ((-1 : ℝ) +ᵥ A₂) := by
        rw [disjoint_left]
        rintro x hx1 ⟨y, hy2, hxy⟩
        simp only [vadd_eq_add] at hxy
        exact Set.disjoint_left.mp hdisj hx1.1 ⟨y, hy2.1, by linarith⟩
      have h1_bal : 0 ≤ intervalDiscrepancy A a (a + 1) :=
        (hbal (a + 1) ⟨by linarith, by linarith⟩).1
      have h1ne : A₁.Nonempty := by
        by_contra hem
        rw [intervalDiscrepancy_def] at h1_bal
        change 0 ≤ 2 * volume.real A₁ - (a + 1 - a) at h1_bal
        rw [not_nonempty_iff_eq_empty.mp hem] at h1_bal
        simp at h1_bal; linarith
      have hlt_vol : volume.real A₁ + volume.real ((-1 : ℝ) +ᵥ A₂) < 1 := by
        by_cases h2ne : ((-1 : ℝ) +ᵥ A₂).Nonempty
        · by_contra hge1
          rw [not_lt] at hge1
          obtain ⟨z, hz1, hz2⟩ := exists_mem_inter_of_isClosed_subset_Icc (by linarith)
            hA₁c hA₂sh hsub1 hsub2 h1ne h2ne (by linarith)
          exact Set.disjoint_left.mp hdj hz1 hz2
        · rw [not_nonempty_iff_eq_empty.mp h2ne]
          have h1le := volume_real_inter_Icc_le A (a := a) (b := a + 1) (by linarith)
          by_cases hfull : volume.real A₁ = 1
          · have hmiss : ¬ Icc a (a + 1) ⊆ A₁ := by
              intro hsub
              have ha1 : a + 1 ∈ A := (hsub ⟨by linarith, le_rfl⟩).1
              exact h2ne ⟨-1 + (a + 1), a + 1, ⟨ha1, le_rfl, by linarith⟩, rfl⟩
            have hopen : IsOpen (Ioo a (a + 1) \ A₁) := isOpen_Ioo.sdiff hA₁c
            have hne_op : (Ioo a (a + 1) \ A₁).Nonempty := by
              by_contra hem
              have hsub_oo : Ioo a (a + 1) ⊆ A₁ :=
                sdiff_eq_empty.mp (not_nonempty_iff_eq_empty.mp hem)
              have hsub_cc : Icc a (a + 1) ⊆ A₁ := by
                rw [← closure_Ioo (by linarith : a ≠ a + 1)]
                exact hA₁c.closure_subset_iff.mpr hsub_oo
              exact hmiss hsub_cc
            have hpos_op : 0 < volume.real (Ioo a (a + 1) \ A₁) := by
              have hpos := hopen.measure_pos volume hne_op
              have hfin : volume (Ioo a (a + 1) \ A₁) ≠ ⊤ :=
                ne_top_of_le_ne_top (by simp : volume (Ioo a (a + 1)) ≠ ⊤)
                  (measure_mono sdiff_subset)
              exact ENNReal.toReal_pos hpos.ne' hfin
            have hle_diff := measureReal_mono (sdiff_subset_sdiff_left Ioo_subset_Icc_self :
              Ioo a (a + 1) \ A₁ ⊆ Icc a (a + 1) \ A₁)
              (ne_top_of_le_ne_top (by simp : volume (Icc a (a + 1)) ≠ ⊤)
                (measure_mono sdiff_subset))
            have hsplit := measureReal_inter_add_sdiff (μ := volume) (s := Icc a (a + 1)) (t := A₁)
              hA₁c.measurableSet (by simp)
            rw [inter_eq_right.mpr hsub1, Real.volume_real_Icc_of_le (by linarith)] at hsplit
            linarith
          · have : volume.real A₁ < 1 := lt_of_le_of_ne (by linarith) hfull
            simp only [measureReal_empty, add_zero]; linarith
      have hsum_neg :
          intervalDiscrepancy A a (a + 1) + intervalDiscrepancy A (a + 1) (a + 2) < 0 := by
        rw [intervalDiscrepancy_def, intervalDiscrepancy_def]
        rw [measureReal_def (s := (-1 : ℝ) +ᵥ A₂), measure_vadd, ← measureReal_def] at hlt_vol
        dsimp only [A₁, A₂] at hlt_vol
        linarith
      have h1 := (hbal (a + 1) ⟨by linarith, by linarith⟩).1
      have h2' := (hbal (a + 2) ⟨by linarith, by linarith⟩).1
      have hadd := intervalDiscrepancy_add A (a := a) (c := a + 1) (b := a + 2) (by linarith)
        (by linarith)
      linarith
    · let A₁ := A ∩ Icc a (b - 1)
      let A₃ := A ∩ Icc (a + 1) b
      have hA₁c : IsClosed A₁ := hAc.isClosed.inter isClosed_Icc
      have hA₃c : IsClosed A₃ := hAc.isClosed.inter isClosed_Icc
      have hA₃sh : IsClosed ((-1 : ℝ) +ᵥ A₃) := hA₃c.vadd (-1)
      have hsub1 : A₁ ⊆ Icc a (b - 1) := inter_subset_right
      have hsub3 : (-1 : ℝ) +ᵥ A₃ ⊆ Icc a (b - 1) := by
        rintro x ⟨y, ⟨_, hy1, hy2⟩, rfl⟩
        simp only [vadd_eq_add]; exact ⟨by linarith, by linarith⟩
      have hdj : Disjoint A₁ ((-1 : ℝ) +ᵥ A₃) := by
        rw [disjoint_left]
        rintro x hx1 ⟨y, hy3, hxy⟩
        simp only [vadd_eq_add] at hxy
        exact Set.disjoint_left.mp hdisj hx1.1 ⟨y, hy3.1, by linarith⟩
      have h1_bal : 0 ≤ intervalDiscrepancy A a (b - 1) :=
        (hbal (b - 1) ⟨by linarith, by linarith⟩).1
      have h3_bal : 0 ≤ intervalDiscrepancy A (a + 1) b :=
        (hbal (a + 1) ⟨by linarith, by linarith⟩).2
      have h1ne : A₁.Nonempty := by
        by_contra hem
        have hvol0 : volume.real A₁ = 0 := by rw [not_nonempty_iff_eq_empty.mp hem]; simp
        rw [intervalDiscrepancy_def] at h1_bal
        change 2 * volume.real A₁ - (b - 1 - a) ≥ 0 at h1_bal
        linarith
      have h3ne : ((-1 : ℝ) +ᵥ A₃).Nonempty := by
        by_contra hem
        have hA3em : A₃ = ∅ := by
          ext y; refine ⟨fun hy ↦ ?_, False.elim⟩
          exact notMem_empty (-1 + y) ((not_nonempty_iff_eq_empty.mp hem) ▸ ⟨y, hy, rfl⟩)
        rw [intervalDiscrepancy_def] at h3_bal
        change 2 * volume.real A₃ - (b - (a + 1)) ≥ 0 at h3_bal
        rw [hA3em] at h3_bal; simp at h3_bal; linarith
      have hlt_vol : volume.real A₁ + volume.real ((-1 : ℝ) +ᵥ A₃) < b - a - 1 := by
        by_contra hge1
        rw [not_lt] at hge1
        obtain ⟨z, hz1, hz3⟩ := exists_mem_inter_of_isClosed_subset_Icc (by linarith)
          hA₁c hA₃sh hsub1 hsub3 h1ne h3ne (by linarith)
        exact Set.disjoint_left.mp hdj hz1 hz3
      rw [measureReal_def (s := (-1 : ℝ) +ᵥ A₃), measure_vadd, ← measureReal_def] at hlt_vol
      rw [intervalDiscrepancy_def] at h1_bal h3_bal
      change 2 * volume.real A₁ - (b - 1 - a) ≥ 0 at h1_bal
      change 2 * volume.real A₃ - (b - (a + 1)) ≥ 0 at h3_bal
      linarith
  · have hab_lt : a < b := by linarith
    have ha_mem : a ∈ A := by
      by_contra ha_not
      have hopen : IsOpen (Aᶜ ∩ Iio b) := hAc.isClosed.isOpen_compl.inter isOpen_Iio
      obtain ⟨δ', hδ', hsub⟩ := Metric.isOpen_iff.mp hopen a ⟨ha_not, hab_lt⟩
      let ε := min (δ' / 2) ((b - a) / 2)
      have hε : 0 < ε := by positivity
      have hinter : A ∩ Icc a (a + ε) = ∅ := by
        ext x; simp only [mem_inter_iff, mem_Icc, mem_empty_iff_false, iff_false, not_and]
        intro hxA hax hxa
        have hdist : dist x a < δ' := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hax)]
          linarith [min_le_left (δ' / 2) ((b - a) / 2)]
        exact (hsub hdist).1 hxA
      have hneg : intervalDiscrepancy A a (a + ε) < 0 := by
        rw [intervalDiscrepancy_def, hinter]; simp; linarith
      exact absurd (hbal (a + ε) ⟨by linarith, by linarith [min_le_right (δ' / 2) ((b - a) / 2)]⟩).1
        (not_le.mpr hneg)
    have hb_mem : b ∈ A := by
      by_contra hb_not
      have hopen : IsOpen (Aᶜ ∩ Ioi a) := hAc.isClosed.isOpen_compl.inter isOpen_Ioi
      obtain ⟨δ', hδ', hsub⟩ := Metric.isOpen_iff.mp hopen b ⟨hb_not, hab_lt⟩
      let ε := min (δ' / 2) ((b - a) / 2)
      have hε : 0 < ε := by positivity
      have hinter : A ∩ Icc (b - ε) b = ∅ := by
        ext x; simp only [mem_inter_iff, mem_Icc, mem_empty_iff_false, iff_false, not_and]
        intro hxA hbx hxb
        have hdist : dist x b < δ' := by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxb), neg_sub]
          linarith [min_le_left (δ' / 2) ((b - a) / 2)]
        exact (hsub hdist).1 hxA
      have hneg : intervalDiscrepancy A (b - ε) b < 0 := by
        rw [intervalDiscrepancy_def, hinter]; simp; linarith
      exact absurd (hbal (b - ε) ⟨by linarith [min_le_right (δ' / 2) ((b - a) / 2)], by linarith⟩).2
        (not_le.mpr hneg)
    exact Set.disjoint_left.mp hdisj ha_mem ⟨b, hb_mem, by linarith⟩

/-! ### Sum-free interval bounds -/

/-- If `A` is measurable and sum-free with `1 ∈ A`, then `|A ∩ [a, b]| ≤ 1` whenever
`b - a ≤ 2`. -/
theorem volume_real_inter_Icc_le_one_of_isSumFree {A : Set ℝ} (hAm : MeasurableSet A)
    (hAsf : Set.IsSumFree A) (h1 : (1 : ℝ) ∈ A) {a b : ℝ} (hab : b - a ≤ 2) :
    volume.real (A ∩ Icc a b) ≤ 1 := by
  rcases le_or_gt b a with hba | hab'
  · rcases eq_or_lt_of_le hba with rfl | hlt
    · simp [volume_real_inter_singleton]
    · simp [Icc_eq_empty_of_lt hlt]
  · let S₁ := A ∩ Icc a (a + 1)
    let S₂ := (-1 : ℝ) +ᵥ (A ∩ Icc (a + 1) (a + 2))
    have hS₂m : MeasurableSet S₂ := (hAm.inter measurableSet_Icc).const_vadd (-1)
    have hdj : Disjoint S₁ S₂ := by
      rw [disjoint_left]
      rintro x hx1 ⟨y, hy2, hxy⟩
      simp only [vadd_eq_add] at hxy
      have hy_eq : (1 : ℝ) + x = y := by linarith
      exact hAsf h1 hx1.1 (hy_eq ▸ hy2.1)
    have hsub : S₁ ∪ S₂ ⊆ Icc a (a + 1) := by
      rintro x (⟨_, hx1, hx2⟩ | ⟨y, ⟨_, hy1, hy2⟩, rfl⟩)
      · exact ⟨hx1, hx2⟩
      · simp only [vadd_eq_add]; exact ⟨by linarith, by linarith⟩
    have hfin1 : volume S₁ ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp : volume (Icc a (a + 1)) ≠ ⊤) (measure_mono inter_subset_right)
    have hfin2 : volume S₂ ≠ ⊤ := by
      rw [measure_vadd]
      exact ne_top_of_le_ne_top (by simp : volume (Icc (a + 1) (a + 2)) ≠ ⊤)
        (measure_mono inter_subset_right)
    have hvol := measureReal_mono hsub (by simp : volume (Icc a (a + 1)) ≠ ⊤)
    rw [measureReal_union hdj hS₂m hfin1 hfin2, Real.volume_real_Icc_of_le (by linarith),
      measureReal_def (s := S₂), measure_vadd, ← measureReal_def] at hvol
    have hcov : A ∩ Icc a b ⊆ S₁ ∪ (A ∩ Icc (a + 1) (a + 2)) := by
      intro x ⟨hxA, hax, hxb⟩
      rcases le_or_gt x (a + 1) with hx1 | hx1
      · exact Or.inl ⟨hxA, hax, hx1⟩
      · exact Or.inr ⟨hxA, hx1.le, hxb.trans (by linarith)⟩
    have hfinA2 : volume (A ∩ Icc (a + 1) (a + 2)) ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp : volume (Icc (a + 1) (a + 2)) ≠ ⊤)
        (measure_mono inter_subset_right)
    have hm := (measureReal_mono hcov ((measure_union_le _ _).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hfin1.lt_top, hfinA2.lt_top⟩)).ne).trans
      (measureReal_union_le _ _)
    linarith

/-- If `A` is measurable and sum-free, then `|A ∩ [0, u]| ≤ u / 2` for every `u ≥ 0`. -/
theorem volume_real_inter_Icc_zero_le_half_of_isSumFree {A : Set ℝ} (hAm : MeasurableSet A)
    (hAsf : Set.IsSumFree A) {u : ℝ} (hu : 0 ≤ u) :
    volume.real (A ∩ Icc 0 u) ≤ u / 2 := by
  by_contra hgt
  rw [not_le] at hgt
  have hAne : (A ∩ Icc 0 u).Nonempty := by
    by_contra hem
    rw [not_nonempty_iff_eq_empty.mp hem] at hgt
    simp at hgt; linarith
  have hbdd : BddAbove (A ∩ Icc 0 u) := ⟨u, fun _ hx ↦ hx.2.2⟩
  let M := sSup (A ∩ Icc 0 u)
  have hMu : M ≤ u := csSup_le hAne fun _ hx ↦ hx.2.2
  have hle_M : volume.real (A ∩ Icc 0 M) ≤ M / 2 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨m, hm, hmm⟩ := exists_lt_of_lt_csSup hAne (by linarith : M - ε / 2 < M)
    have hm0 : 0 ≤ m := hm.2.1
    have hAm_m : MeasurableSet (A ∩ Icc 0 m) := hAm.inter measurableSet_Icc
    have hrefl_eq : (fun x ↦ m - x) '' (A ∩ Icc 0 m) = m +ᵥ (-(A ∩ Icc 0 m)) := by
      ext y
      simp only [mem_image, mem_vadd_set, mem_neg, mem_inter_iff, mem_Icc, vadd_eq_add]
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨-x, ⟨by simpa using hx.1, by linarith [hx.2.2],
        by linarith [hx.2.1]⟩, by linarith⟩,
        fun ⟨z, hz, hzy⟩ ↦ ⟨-z, ⟨by simpa using hz.1, by linarith [hz.2.2],
          by linarith [hz.2.1]⟩, by linarith⟩⟩
    have hrefl_m : MeasurableSet ((fun x ↦ m - x) '' (A ∩ Icc 0 m)) := by
      rw [hrefl_eq]; exact hAm_m.neg.const_vadd m
    have hdj : Disjoint (A ∩ Icc 0 m) ((fun x ↦ m - x) '' (A ∩ Icc 0 m)) := by
      rw [disjoint_left]
      rintro x hx1 ⟨y, hy2, hy_eq⟩
      have hsum : x + y = m := by linarith
      exact hAsf hx1.1 hy2.1 (hsum ▸ hm.1)
    have hsub : (A ∩ Icc 0 m) ∪ ((fun x ↦ m - x) '' (A ∩ Icc 0 m)) ⊆ Icc 0 m := by
      rintro x (⟨_, hx1, hx2⟩ | ⟨y, ⟨_, hy1, hy2⟩, rfl⟩)
      · exact ⟨hx1, hx2⟩
      · exact ⟨by linarith, by linarith⟩
    have hvol_refl : volume ((fun x ↦ m - x) '' (A ∩ Icc 0 m)) = volume (A ∩ Icc 0 m) := by
      rw [hrefl_eq, measure_vadd, volume_neg_eq]
    have hfin1 : volume (A ∩ Icc 0 m) ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp : volume (Icc 0 m) ≠ ⊤) (measure_mono inter_subset_right)
    have hfin2 : volume ((fun x ↦ m - x) '' (A ∩ Icc 0 m)) ≠ ⊤ := by rwa [hvol_refl]
    have hvol := measureReal_mono hsub (by simp : volume (Icc 0 m) ≠ ⊤)
    rw [measureReal_union hdj hrefl_m hfin1 hfin2, Real.volume_real_Icc_of_le hm0,
      measureReal_def (s := (fun x ↦ m - x) '' _), hvol_refl, ← measureReal_def] at hvol
    have hcov : A ∩ Icc 0 M ⊆ (A ∩ Icc 0 m) ∪ Icc m M := by
      intro x ⟨hxA, hx0, hxM⟩
      rcases le_or_gt x m with hxm | hmx
      · exact Or.inl ⟨hxA, hx0, hxm⟩
      · exact Or.inr ⟨hmx.le, hxM⟩
    have hfin_int : volume (Icc m M) ≠ ⊤ := by simp
    have hcov_vol := (measureReal_mono hcov ((measure_union_le _ _).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hfin1.lt_top, hfin_int.lt_top⟩)).ne).trans
      (measureReal_union_le _ _)
    rw [Real.volume_real_Icc_of_le (le_csSup hbdd hm)] at hcov_vol
    linarith
  have hinter : A ∩ Icc 0 u = A ∩ Icc 0 M := by
    ext x; refine ⟨fun ⟨hxA, hx0, hxu⟩ ↦ ⟨hxA, hx0, le_csSup hbdd ⟨hxA, hx0, hxu⟩⟩,
      fun ⟨hxA, hx0, hxM⟩ ↦ ⟨hxA, hx0, hxM.trans hMu⟩⟩
  rw [hinter] at hgt
  linarith

/-- For a measurable sum-free set `A` of finite measure and `0 ≤ z ≤ R`, `m_A^-(z)` agrees with
`m_{A ∩ [0, R]}^-(z)`. -/
theorem leftEndDiscrepancy_eq_inter_Icc_zero_of_isSumFree {A : Set ℝ} (hAm : MeasurableSet A)
    (hAfin : volume A ≠ ⊤) (hAsf : Set.IsSumFree A) {z R : ℝ} (hz : 0 ≤ z) (hzR : z ≤ R) :
    leftEndDiscrepancy A z = leftEndDiscrepancy (A ∩ Icc 0 R) z := by
  have hARfin : volume (A ∩ Icc 0 R) ≠ ⊤ :=
    ne_top_of_le_ne_top hAfin (measure_mono inter_subset_left)
  refine le_antisymm ?_ (leftEndDiscrepancy_mono inter_subset_left hAfin z)
  rw [leftEndDiscrepancy_le_iff hAfin z]
  intro r hrz
  rcases le_or_gt 0 r with hr0 | hr0
  · have hinter : A ∩ Icc r z = (A ∩ Icc 0 R) ∩ Icc r z := by
      ext y; exact ⟨fun ⟨hyA, hyr, hyz⟩ ↦ ⟨⟨hyA, hr0.trans hyr, hyz.trans hzR⟩, hyr, hyz⟩,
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
      ext y; exact ⟨fun ⟨hyA, hy0, hyz⟩ ↦ ⟨⟨hyA, hy0, hyz.trans hzR⟩, hy0, hyz⟩,
        fun ⟨⟨hyA, _⟩, hy0, hyz⟩ ↦ ⟨hyA, hy0, hyz⟩⟩
    have heq0 : intervalDiscrepancy A 0 z = intervalDiscrepancy (A ∩ Icc 0 R) 0 z := by
      simp only [intervalDiscrepancy_def, hinter]
    rw [intervalDiscrepancy_add A hr0.le hz, heq0]
    linarith [intervalDiscrepancy_le_leftEndDiscrepancy hARfin hz]

end Papers.arxiv_2607_06073
