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

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.Convex.Hull
public import FormalConjecturesProofs.Green3FGY.BalancedIntervals
public import FormalConjecturesProofs.Green3FGY.PeriodicApproximation

import Mathlib.Analysis.Convex.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Order.Compact
import FormalConjecturesProofs.Green3FGY.ProductFreeReduction

/-!
# Sumset Discrepancy Lower Bounds and Stability Corollaries

Lower bounds for the Lebesgue measure of sumsets and difference sets of subsets of `ℝ` in terms
of positive interval discrepancy, together with symmetric-difference stability, shift-disjoint
and bounded-density consequences, discrete integer sumset bounds, the cumulative-measure sum-free
inequalities, off-diagonal unequal-discrepancy sumset bounds, and convex-hull stability in the
small-doubling regime, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_06073.volume_real_add_ge_of_posDiscrepancy_eq`.
* `Papers.arxiv_2607_06073.four_mul_volume_real_sub_two_mul_posDiscrepancy_le_add_of_isCompact`,
  `Papers.arxiv_2607_06073.four_mul_volume_real_sub_two_mul_posDiscrepancy_le_sub_of_isCompact`,
  `Papers.arxiv_2607_06073.ofReal_four_mul_sub_two_mul_posDiscrepancy_le_volume_add`,
  `Papers.arxiv_2607_06073.ofReal_four_mul_sub_two_mul_posDiscrepancy_le_volume_sub`,
  `Papers.arxiv_2607_06073.four_mul_volume_real_sub_two_mul_posDiscrepancy_le_add`,
  `Papers.arxiv_2607_06073.four_mul_volume_real_sub_two_mul_posDiscrepancy_le_sub`.
* `Papers.arxiv_2607_06073.exists_Icc_symmDiff_le_of_volume_real_add_or_sub_le`,
  `Papers.arxiv_2607_06073.exists_Icc_density_ge_of_volume_real_add_le`.
* `Papers.arxiv_2607_06073.ofReal_four_mul_sub_two_mul_le_volume_add`,
  `Papers.arxiv_2607_06073.ofReal_four_mul_sub_two_mul_le_volume_sub`,
  `Papers.arxiv_2607_06073.ofReal_four_mul_sub_two_mul_le_volume_add_of_interval`,
  `Papers.arxiv_2607_06073.ofReal_four_mul_sub_two_mul_le_volume_sub_of_interval`,
  `Papers.arxiv_2607_06073.mem_sub_and_exists_inter_Icc_gt_of_min_volume_lt`.
* `Papers.arxiv_2607_06073.four_mul_card_sub_two_mul_le_card_add_zero_one`.
* `Papers.arxiv_2607_06073.cumMeasure_le_add_posDiscrepancy_div_three`,
  `Papers.arxiv_2607_06073.cumMeasure_le_add_min_div_three`,
  `Papers.arxiv_2607_06073.cumMeasure_sub_one_add_two_mul_le`.
* `Papers.arxiv_2607_06073.volume_real_add_ge_of_posDiscrepancy_ge`,
  `Papers.arxiv_2607_06073.volume_real_add_ge_of_posDiscrepancy_ge_of_pos`,
  `Papers.arxiv_2607_06073.volume_real_sub_ge_of_posDiscrepancy_ge`.
* `Papers.arxiv_2607_06073.min_convexHull_sdiff_le_volume_real_add_sub_two`,
  `Papers.arxiv_2607_06073.sSup_sub_sInf_le_of_volume_real_add_le_of_lt_three`,
  `Papers.arxiv_2607_06073.eq_Icc_sInf_sSup_of_volume_real_add_le_two_mul`.

## Source correspondence

`product_set_arxiv.tex` (`arXiv:2607.06073`):
* Theorem `\label{main2}` (`lines 230–232`):
  `ofReal_four_mul_sub_two_mul_posDiscrepancy_le_volume_add`,
  `ofReal_four_mul_sub_two_mul_posDiscrepancy_le_volume_sub`,
  `four_mul_volume_real_sub_two_mul_posDiscrepancy_le_add`,
  `four_mul_volume_real_sub_two_mul_posDiscrepancy_le_sub`.
* Symmetric-difference and high-density interval reformulations (`lines 259–265, 291`):
  `exists_Icc_symmDiff_le_of_volume_real_add_or_sub_le`,
  `exists_Icc_density_ge_of_volume_real_add_le`.
* Corollary `\label{consequences}` and contrapositive (`lines 322–326`):
  `ofReal_four_mul_sub_two_mul_le_volume_add`,
  `ofReal_four_mul_sub_two_mul_le_volume_sub`,
  `ofReal_four_mul_sub_two_mul_le_volume_add_of_interval`,
  `ofReal_four_mul_sub_two_mul_le_volume_sub_of_interval`,
  `four_mul_volume_real_sub_two_mul_le_add`,
  `four_mul_volume_real_sub_two_mul_le_sub`,
  `mem_sub_and_exists_inter_Icc_gt_of_min_volume_lt`,
  `mem_sub_and_exists_inter_Icc_gt_of_min_volume_real_lt`.
* Corollary `\label{discrete}` (`lines 334–338`):
  `four_mul_card_sub_two_mul_le_card_add_zero_one`.
* Section 2 cumulative-measure bounds (`lines 376–378`) and Lemma `\label{weaker inequality}`
  (`lines 404–411`):
  `cumMeasure_le_add_posDiscrepancy_div_three`,
  `cumMeasure_le_add_min_div_three`,
  `cumMeasure_sub_one_add_two_mul_le`.
* Theorem `\label{offdiagonal main2}` (`lines 600–643`):
  `volume_real_add_ge_of_posDiscrepancy_eq`.
* Corollary `\label{different discrepancies}` (`lines 660–689`):
  `volume_real_add_ge_of_posDiscrepancy_ge`,
  `volume_real_add_ge_of_posDiscrepancy_ge_of_pos`,
  `volume_real_sub_ge_of_posDiscrepancy_ge`.
* Small-doubling convex-hull stability corollary (`lines 265, 268–277, 704–783`):
  `min_convexHull_sdiff_le_volume_real_add_sub_two`,
  `sSup_sub_sInf_le_of_volume_real_add_le_of_lt_three`,
  `eq_Icc_sInf_sSup_of_volume_real_add_le_two_mul`.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Pointwise symmDiff Topology

namespace Papers.arxiv_2607_06073

private lemma volume_neg_eq (S : Set ℝ) : volume (-S) = volume S := by
  have h : -S = (-1 : ℝ) • S := by ext y; simp
  rw [h, Measure.addHaar_smul]
  simp

private lemma volume_real_neg_eq (S : Set ℝ) : volume.real (-S) = volume.real S := by
  rw [measureReal_def, volume_neg_eq, ← measureReal_def]

private lemma isCompact_sub {S T : Set ℝ} (hS : IsCompact S) (hT : IsCompact T) :
    IsCompact (S - T) := by
  rw [sub_eq_add_neg]
  exact hS.add hT.neg

private lemma neg_add_neg_eq (A B : Set ℝ) : (-A) + (-B) = -(A + B) := by
  ext z
  simp only [Set.mem_add, Set.mem_neg]
  exact ⟨fun ⟨u, hu, v, hv, h⟩ ↦ ⟨-u, hu, -v, hv, by linarith⟩,
    fun ⟨u, hu, v, hv, h⟩ ↦ ⟨-u, by simpa using hu, -v, by simpa using hv, by linarith⟩⟩

private lemma intervalCount_neg_le {A : Set ℝ} (hA : IsFiniteClosedIntervalUnion A) :
    intervalCount (-A) ≤ intervalCount A := by
  obtain ⟨x, y, hxy, hord, hAU⟩ := exists_canonical_intervals hA
  refine intervalCount_le_of_decomposition (x := fun i ↦ -y i.rev) (y := fun i ↦ -x i.rev)
    (fun i ↦ neg_le_neg (hxy i.rev))
    (fun i j hij ↦ neg_lt_neg (hord j.rev i.rev (Fin.rev_lt_rev.mpr hij))) ?_
  ext z
  simp only [Set.mem_neg, hAU, Set.mem_iUnion, Set.mem_Icc]
  exact ⟨fun ⟨k, h1, h2⟩ ↦ ⟨k.rev, by simpa using neg_le_neg h2, by simpa using neg_le_neg h1⟩,
    fun ⟨i, h1, h2⟩ ↦ ⟨i.rev, by linarith, by linarith⟩⟩

private lemma intervalCount_neg {A : Set ℝ} (hA : IsFiniteClosedIntervalUnion A) :
    intervalCount (-A) = intervalCount A :=
  le_antisymm (intervalCount_neg_le hA) (by simpa using intervalCount_neg_le hA.neg)

/-! ### Off-diagonal equal-discrepancy sumset theorem -/

private lemma posDiscrepancy_inter_le_of_isMaxLeftBalanced {B : Set ℝ}
    (hB : IsFiniteClosedIntervalUnion B) {c d c₀ d₀ : ℝ} (hJmax : IsMaxLeftBalanced B c d)
    (hJ₀ : IsMaxBalanced B c₀ d₀) (hc_eq : c = c₀) :
    posDiscrepancy (B ∩ Icc c d) ≤ intervalDiscrepancy B c₀ d₀ := by
  obtain ⟨m, hm, cᵢ, dᵢ, hmax_i, _, hpart_cd, hcᵢ0, hdom⟩ :=
    exists_maxBalanced_partition_of_isMaxLeftBalanced hB hJmax
  have hc0_eq : cᵢ ⟨0, hm⟩ = c₀ := hcᵢ0.trans hc_eq
  have hd0_eq : dᵢ ⟨0, hm⟩ = d₀ := by
    by_contra hne
    have hcd0 : c₀ ≤ d₀ :=
      (isLeftBalanced_iff.mp (isBalanced_iff.mp (isMaxBalanced_iff.mp hJ₀).1).1).1
    have hcdᵢ0 : cᵢ ⟨0, hm⟩ ≤ dᵢ ⟨0, hm⟩ :=
      (isLeftBalanced_iff.mp (isBalanced_iff.mp (isMaxBalanced_iff.mp (hmax_i ⟨0, hm⟩).1).1).1).1
    exact Set.disjoint_left.mp
      (disjoint_of_isMaxBalanced (hmax_i ⟨0, hm⟩).1 hJ₀ fun h ↦ hne (congrArg Prod.snd h))
      ⟨le_rfl, hcdᵢ0⟩ ⟨hc0_eq.symm.le, hc0_eq.symm ▸ hcd0⟩
  let B₁ : Set ℝ := B ∩ Icc c d
  have hB₁u : IsFiniteClosedIntervalUnion B₁ := hB.inter_Icc c d
  obtain ⟨hcd, hcB, _⟩ := isLeftBalanced_iff.mp (isMaxLeftBalanced_iff.mp hJmax).1
  have hB₁ne : B₁.Nonempty := ⟨c, hcB, le_rfl, hcd⟩
  obtain ⟨p, hpB₁, q, hqB₁, hpq, hpq_max⟩ :=
    exists_isMax_intervalDiscrepancy_of_isCompact hB₁u.isCompact hB₁ne
  have hsub_cd : Icc p q ⊆ Icc c d := Icc_subset_Icc hpB₁.2.1 hqB₁.2.2
  have hdisc_eq : ∀ u v : ℝ, p ≤ u → u ≤ v → v ≤ q →
      intervalDiscrepancy B u v = intervalDiscrepancy B₁ u v := fun u v hpu _ hvq ↦ by
    have hinter : B ∩ Icc u v = B₁ ∩ Icc u v := by
      ext z
      exact ⟨fun ⟨hzB, hzu, hzv⟩ ↦ ⟨⟨hzB, hsub_cd ⟨hpu.trans hzu, hzv.trans hvq⟩⟩, hzu, hzv⟩,
        fun ⟨⟨hzB, _⟩, hzu, hzv⟩ ↦ ⟨hzB, hzu, hzv⟩⟩
    simp only [intervalDiscrepancy_def, hinter]
  have hbal_pq : IsBalanced B p q :=
    isBalanced_of_forall_subinterval_le hpq hpB₁.1 hqB₁.1 fun u v hpu huv hvq ↦ by
      rw [hdisc_eq u v hpu huv hvq, hdisc_eq p q le_rfl hpq le_rfl, hpq_max]
      exact intervalDiscrepancy_le_posDiscrepancy hB₁u.volume_ne_top huv
  have hp_mem_part : p ∈ ⋃ i : Fin m, B ∩ Icc (cᵢ i) (dᵢ i) := hpart_cd ▸ hpB₁
  obtain ⟨i, _, hpi⟩ := Set.mem_iUnion.mp hp_mem_part
  have hsub_i : Icc p q ⊆ Icc (cᵢ i) (dᵢ i) :=
    (hmax_i i).1.subset_of_inter_nonempty hbal_pq ⟨p, ⟨le_rfl, hpq⟩, hpi⟩
  calc
    posDiscrepancy B₁ = intervalDiscrepancy B₁ p q := hpq_max.symm
    _ = intervalDiscrepancy B p q := (hdisc_eq p q le_rfl hpq le_rfl).symm
    _ ≤ intervalDiscrepancy B (cᵢ i) (dᵢ i) :=
      (isMaxBalanced_iff.mp (hmax_i i).1).1.intervalDiscrepancy_subinterval_le
        (hsub_i ⟨le_rfl, hpq⟩).1 hpq (hsub_i ⟨hpq, le_rfl⟩).2
    _ ≤ intervalDiscrepancy B (cᵢ ⟨0, hm⟩) (dᵢ ⟨0, hm⟩) := (hdom i).1.trans (hdom i).2
    _ = intervalDiscrepancy B c₀ d₀ := by rw [hc0_eq, hd0_eq]

private lemma offdiag_case1 {A B : Set ℝ} (hA : IsFiniteClosedIntervalUnion A)
    (hB : IsFiniteClosedIntervalUnion B) {a₀ b₀ c₁ d₁ : ℝ}
    (hI₀ : IsMaxBalanced A a₀ b₀) (ha₀ : a₀ = sInf A)
    (hJ₁ : IsMaxBalanced B c₁ d₁) (hd₁ : d₁ = sSup B)
    (hdI₀ : posDiscrepancy B ≤ intervalDiscrepancy A a₀ b₀)
    (hdJ₁ : posDiscrepancy A ≤ intervalDiscrepancy B c₁ d₁) :
    2 * volume.real A + 2 * volume.real B - posDiscrepancy A - posDiscrepancy B ≤
      volume.real (A + B) := by
  have hI₀L : IsLeftBalanced A a₀ b₀ := (isBalanced_iff.mp (isMaxBalanced_iff.mp hI₀).1).1
  have hJ₁R : IsRightBalanced B c₁ d₁ := (isBalanced_iff.mp (isMaxBalanced_iff.mp hJ₁).1).2
  have hb₁ := two_mul_volume_real_le_add_inter_of_isLeftBalanced hA.isClosed hB hI₀L hdI₀
  rw [hI₀L.sInf_inter_Icc_eq, ha₀] at hb₁
  have hb₂ := two_mul_volume_real_le_add_inter_of_isRightBalanced hB.isClosed hA hJ₁R hdJ₁
  rw [hJ₁R.sSup_inter_Icc_eq, hd₁] at hb₂
  let L₁ : Set ℝ := Icc (sInf A + sInf B) (sInf A + sSup B + rightDiscrepancy B)
  let L₂ : Set ℝ := Icc (sSup B + sInf A - leftDiscrepancy A) (sSup B + sSup A)
  let S₁ : Set ℝ := (A + B) ∩ L₁
  let S₂ : Set ℝ := (A + B) ∩ L₂
  have hABc : IsCompact (A + B) := hA.isCompact.add hB.isCompact
  have hABfin : volume (A + B) ≠ ⊤ := hABc.measure_lt_top.ne
  have hS₁fin : volume S₁ ≠ ⊤ := ne_top_of_le_ne_top hABfin (measure_mono inter_subset_left)
  have hS₂fin : volume S₂ ≠ ⊤ := ne_top_of_le_ne_top hABfin (measure_mono inter_subset_left)
  have hS₁_ge : 2 * volume.real B ≤ volume.real S₁ := by
    refine hb₁.trans (measureReal_mono ?_ hS₁fin)
    refine inter_subset_inter_left L₁ ?_
    rw [add_comm B _]
    exact add_subset_add_right inter_subset_left
  have hS₂_ge : 2 * volume.real A ≤ volume.real S₂ :=
    hb₂.trans (measureReal_mono (inter_subset_inter_left L₂
      (add_subset_add_left inter_subset_left)) hS₂fin)
  have hS₂m : MeasurableSet S₂ := hABc.isClosed.measurableSet.inter measurableSet_Icc
  have huai := measureReal_union_add_inter (μ := volume) (s := S₁) (t := S₂) hS₂m hS₁fin hS₂fin
  have huni_le : volume.real (S₁ ∪ S₂) ≤ volume.real (A + B) :=
    measureReal_mono (union_subset inter_subset_left inter_subset_left) hABfin
  have hinter_sub : S₁ ∩ S₂ ⊆
      Icc (sInf A + sSup B - leftDiscrepancy A) (sInf A + sSup B + rightDiscrepancy B) := by
    rintro z ⟨⟨_, hz1⟩, _, hz2⟩
    exact ⟨by linarith [hz2.1], hz1.2⟩
  have hinter_le : volume.real (S₁ ∩ S₂) ≤ leftDiscrepancy A + rightDiscrepancy B := by
    have hle := measureReal_mono hinter_sub (by simp : volume (Icc _ _) ≠ ⊤)
    have hnnA := leftDiscrepancy_nonneg hA.volume_ne_top
    have hnnB := rightDiscrepancy_nonneg hB.volume_ne_top
    rw [Real.volume_real_Icc_of_le (by linarith)] at hle
    linarith
  have hdL := leftDiscrepancy_le_posDiscrepancy hA.volume_ne_top
  have hdR := rightDiscrepancy_le_posDiscrepancy hB.volume_ne_top
  linarith

private lemma offdiag_case2_step {N : ℕ}
    (ih : ∀ m < N, ∀ A' B' : Set ℝ, IsFiniteClosedIntervalUnion A' →
      IsFiniteClosedIntervalUnion B' → A'.Nonempty → B'.Nonempty →
      posDiscrepancy A' = posDiscrepancy B' → intervalCount A' + intervalCount B' = m →
      2 * volume.real A' + 2 * volume.real B' - posDiscrepancy A' - posDiscrepancy B' ≤
        volume.real (A' + B'))
    {A B : Set ℝ} (hA : IsFiniteClosedIntervalUnion A) (hB : IsFiniteClosedIntervalUnion B)
    (hAn : A.Nonempty) (hBn : B.Nonempty) (hd : posDiscrepancy A = posDiscrepancy B)
    (hN : intervalCount A + intervalCount B = N) {a₀ b₀ c₀ d₀ : ℝ}
    (hI₀ : IsMaxBalanced A a₀ b₀) (ha₀ : a₀ = sInf A)
    (hJ₀ : IsMaxBalanced B c₀ d₀) (hc₀ : c₀ = sInf B)
    (hle : intervalDiscrepancy B c₀ d₀ ≤ intervalDiscrepancy A a₀ b₀)
    (hlt : intervalDiscrepancy B c₀ d₀ < posDiscrepancy A) :
    2 * volume.real A + 2 * volume.real B - posDiscrepancy A - posDiscrepancy B ≤
      volume.real (A + B) := by
  obtain ⟨ℓ, u, v, hLmax, hLord, hB_Lpart, hB_Lends⟩ := exists_maxLeftBalanced_partition hB
  obtain ⟨hℓ, hu0, _, _⟩ := hB_Lends hBn
  let c : ℝ := u ⟨0, hℓ⟩
  let d : ℝ := v ⟨0, hℓ⟩
  have hJmax : IsMaxLeftBalanced B c d := hLmax ⟨0, hℓ⟩
  have hc_eq_inf : c = sInf B := hu0
  have hc_eq_c₀ : c = c₀ := hc_eq_inf.trans hc₀.symm
  let B₁ : Set ℝ := B ∩ Icc c d
  have hdB₁_le : posDiscrepancy B₁ ≤ intervalDiscrepancy B c₀ d₀ :=
    posDiscrepancy_inter_le_of_isMaxLeftBalanced hB hJmax hJ₀ hc_eq_c₀
  have h1lt_ℓ : 1 < ℓ := by
    by_contra hle1
    have hℓ_eq : ℓ = 1 := by omega
    have hB_eq : B = B₁ := by
      conv_lhs => rw [hB_Lpart]
      ext z; simp only [Set.mem_iUnion, B₁, c, d]
      exact ⟨fun ⟨r, hzr⟩ ↦ (Fin.ext (by omega) : r = ⟨0, hℓ⟩) ▸ hzr, fun hz ↦ ⟨⟨0, hℓ⟩, hz⟩⟩
    have : posDiscrepancy B < posDiscrepancy B := by
      calc
        posDiscrepancy B = posDiscrepancy B₁ := by rw [← hB_eq]
        _ ≤ intervalDiscrepancy B c₀ d₀ := hdB₁_le
        _ < posDiscrepancy A := hlt
        _ = posDiscrepancy B := hd
    exact this.false
  let r₁ : Fin ℓ := ⟨1, h1lt_ℓ⟩
  have hd_lt_ur1 : d < u r₁ := hLord ⟨0, hℓ⟩ r₁ (Fin.lt_def.mpr zero_lt_one)
  have hgap_lt : c + 2 * volume.real B₁ < u r₁ :=
    add_two_mul_volume_real_lt_of_isMaxLeftBalanced hJmax
      (isMaxLeftBalanced_iff.mp (hLmax r₁)).1 hd_lt_ur1
  have hI₀L : IsLeftBalanced A a₀ b₀ := (isBalanced_iff.mp (isMaxBalanced_iff.mp hI₀).1).1
  have hJL : IsLeftBalanced B c d := (isMaxLeftBalanced_iff.mp hJmax).1
  have hB₁L : IsLeftBalanced B₁ c d := by
    obtain ⟨hcd, hcB, hlc⟩ := isLeftBalanced_iff.mp hJL
    refine isLeftBalanced_iff.mpr ⟨hcd, ⟨hcB, le_rfl, hcd⟩, fun x hx ↦ ?_⟩
    have hinter : B₁ ∩ Icc c x = B ∩ Icc c x := by
      ext z
      exact ⟨fun ⟨⟨hzB, _⟩, hzcx⟩ ↦ ⟨hzB, hzcx⟩,
        fun ⟨hzB, hzc, hzx⟩ ↦ ⟨⟨hzB, hzc, hzx.trans hx.2⟩, hzc, hzx⟩⟩
    rw [intervalDiscrepancy_def, hinter, ← intervalDiscrepancy_def]
    exact hlc x hx
  have hB₁fin : volume B₁ ≠ ⊤ :=
    ne_top_of_le_ne_top hB.volume_ne_top (measure_mono inter_subset_left)
  have hK₀_sub : Icc (a₀ + c) (a₀ + c + 2 * volume.real B₁) ⊆ A + B := by
    have hsub := Icc_subset_add_of_isLeftBalanced hA.isClosed (hB.isClosed.inter isClosed_Icc)
      hB₁fin hI₀L hB₁L (hdB₁_le.trans hle)
    have hB₁_idem : B₁ ∩ Icc c d = B₁ := inter_eq_left.mpr inter_subset_right
    rw [hB₁_idem] at hsub
    exact hsub.trans (add_subset_add inter_subset_left inter_subset_left)
  let B' : Set ℝ := B \ Icc c d
  obtain ⟨hB'u, hB'cnt⟩ := hJmax.sdiff_intervalCount_lt hB
  have hur1_mem_B : u r₁ ∈ B :=
    (isLeftBalanced_iff.mp (isMaxLeftBalanced_iff.mp (hLmax r₁)).1).2.1
  have hB'ne : B'.Nonempty :=
    ⟨u r₁, hur1_mem_B, fun hmem ↦ hd_lt_ur1.not_ge hmem.2⟩
  have hB'_lb : ∀ y ∈ B', u r₁ ≤ y := by
    intro y ⟨hyB, hynot⟩
    rw [hB_Lpart] at hyB
    obtain ⟨r, _, hyr⟩ := Set.mem_iUnion.mp hyB
    have hr_ne : r ≠ ⟨0, hℓ⟩ := fun heq ↦ hynot (by simpa [c, d, heq] using hyr)
    have hr1_le : r₁ ≤ r := Fin.le_iff_val_le_val.mpr (by
      have : r.1 ≠ 0 := fun h0 ↦ hr_ne (Fin.ext h0)
      dsimp only [r₁]; omega)
    rcases eq_or_lt_of_le hr1_le with rfl | hlt_r
    · exact hyr.1
    · have hur1_vr1 : u r₁ ≤ v r₁ :=
        (isLeftBalanced_iff.mp (isMaxLeftBalanced_iff.mp (hLmax r₁)).1).1
      exact (hur1_vr1.trans (hLord r₁ r hlt_r).le).trans hyr.1
  have hdB'_eq : posDiscrepancy B' = posDiscrepancy B := by
    refine le_antisymm (posDiscrepancy_mono sdiff_subset hB.volume_ne_top) ?_
    obtain ⟨mB, pB, qB, hBmax, _, _, hBends⟩ := exists_maxBalanced_partition hB
    obtain ⟨_, _, _, i_max, hi_max⟩ := hBends hBn
    have hpq_bal : IsBalanced B (pB i_max) (qB i_max) := (isMaxBalanced_iff.mp (hBmax i_max)).1
    have hpq_le : pB i_max ≤ qB i_max := (isLeftBalanced_iff.mp (isBalanced_iff.mp hpq_bal).1).1
    have hdj_pq : Disjoint (Icc (pB i_max) (qB i_max)) (Icc c d) := by
      by_contra hnd
      rw [Set.not_disjoint_iff_nonempty_inter] at hnd
      have hsub := hJmax.subset_of_inter_nonempty (isBalanced_iff.mp hpq_bal).1 hnd
      have hinter : B ∩ Icc (pB i_max) (qB i_max) = B₁ ∩ Icc (pB i_max) (qB i_max) := by
        ext z
        exact ⟨fun ⟨hzB, hzI⟩ ↦ ⟨⟨hzB, hsub hzI⟩, hzI⟩, fun ⟨⟨hzB, _⟩, hzI⟩ ↦ ⟨hzB, hzI⟩⟩
      have hdisc_B₁ : intervalDiscrepancy B (pB i_max) (qB i_max) ≤ posDiscrepancy B₁ := by
        rw [intervalDiscrepancy_def, hinter, ← intervalDiscrepancy_def]
        exact intervalDiscrepancy_le_posDiscrepancy hB₁fin hpq_le
      linarith [hd]
    have hinter_B' : B' ∩ Icc (pB i_max) (qB i_max) = B ∩ Icc (pB i_max) (qB i_max) := by
      ext z
      exact ⟨fun ⟨⟨hzB, _⟩, hzI⟩ ↦ ⟨hzB, hzI⟩,
        fun ⟨hzB, hzI⟩ ↦ ⟨⟨hzB, Set.disjoint_left.mp hdj_pq hzI⟩, hzI⟩⟩
    rw [← hi_max, intervalDiscrepancy_def, ← hinter_B', ← intervalDiscrepancy_def]
    exact intervalDiscrepancy_le_posDiscrepancy hB'u.volume_ne_top hpq_le
  let K₀ : Set ℝ := Icc (a₀ + c) (a₀ + c + 2 * volume.real B₁)
  have hdisj_sum : Disjoint K₀ (A + B') := by
    rw [Set.disjoint_left]
    intro z hzK hzAB'
    obtain ⟨x, hxA, y, hyB', rfl⟩ := Set.mem_add.mp hzAB'
    have hax : a₀ ≤ x := ha₀ ▸ csInf_le hA.isCompact.bddBelow hxA
    have huy : u r₁ ≤ y := hB'_lb y hyB'
    linarith [hzK.2]
  have hAB'c : IsCompact (A + B') := hA.isCompact.add hB'u.isCompact
  have hABc : IsCompact (A + B) := hA.isCompact.add hB.isCompact
  have huni_sub : K₀ ∪ (A + B') ⊆ A + B :=
    union_subset hK₀_sub (add_subset_add_left sdiff_subset)
  have huni_vol := measureReal_mono huni_sub (hABc.measure_lt_top (μ := volume)).ne
  rw [measureReal_union hdisj_sum hAB'c.isClosed.measurableSet
    (isCompact_Icc.measure_lt_top (μ := volume)).ne
    (hAB'c.measure_lt_top (μ := volume)).ne] at huni_vol
  have hK₀_vol : volume.real K₀ = 2 * volume.real B₁ := by
    dsimp only [K₀]
    have hnn : 0 ≤ 2 * volume.real B₁ := by positivity
    rw [Real.volume_real_Icc_of_le (by linarith)]
    ring
  have hB_split := measureReal_inter_add_sdiff (s := B) (t := Icc c d) measurableSet_Icc
    hB.volume_ne_top
  have hcnt_lt : intervalCount A + intervalCount B' < N := by
    dsimp only [B']; omega
  have hih := ih (intervalCount A + intervalCount B') hcnt_lt A B' hA hB'u hAn hB'ne
    (hd.trans hdB'_eq.symm) rfl
  rw [hdB'_eq] at hih
  dsimp only [B₁, B'] at huni_vol hK₀_vol hih ⊢
  linarith

/-- For nonempty finite unions of closed intervals `A, B ⊆ ℝ` with equal positive discrepancy,
$|A + B| \ge 2|A| + 2|B| - d(A) - d(B)$. -/
theorem volume_real_add_ge_of_posDiscrepancy_eq {A B : Set ℝ}
    (hA : IsFiniteClosedIntervalUnion A) (hB : IsFiniteClosedIntervalUnion B)
    (hAn : A.Nonempty) (hBn : B.Nonempty) (hd : posDiscrepancy A = posDiscrepancy B) :
    2 * volume.real A + 2 * volume.real B - posDiscrepancy A - posDiscrepancy B ≤
      volume.real (A + B) := by
  suffices ∀ N : ℕ, ∀ A' B' : Set ℝ, IsFiniteClosedIntervalUnion A' →
      IsFiniteClosedIntervalUnion B' → A'.Nonempty → B'.Nonempty →
      posDiscrepancy A' = posDiscrepancy B' → intervalCount A' + intervalCount B' = N →
      2 * volume.real A' + 2 * volume.real B' - posDiscrepancy A' - posDiscrepancy B' ≤
        volume.real (A' + B') from
    this (intervalCount A + intervalCount B) A B hA hB hAn hBn hd rfl
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro A B hA hB hAn hBn hd hN
    obtain ⟨kA, aA, bA, hAmax, _, _, hAends⟩ := exists_maxBalanced_partition hA
    obtain ⟨hkA, ha0, hb_last, _⟩ := hAends hAn
    obtain ⟨kB, cB, dB, hBmax, _, _, hBends⟩ := exists_maxBalanced_partition hB
    obtain ⟨hkB, hc0, hd_last, _⟩ := hBends hBn
    let i₀ : Fin kA := ⟨0, hkA⟩
    let i₁ : Fin kA := ⟨kA - 1, Nat.sub_lt hkA zero_lt_one⟩
    let j₀ : Fin kB := ⟨0, hkB⟩
    let j₁ : Fin kB := ⟨kB - 1, Nat.sub_lt hkB zero_lt_one⟩
    let x₁ : ℝ := intervalDiscrepancy A (aA i₀) (bA i₀)
    let x₂ : ℝ := intervalDiscrepancy B (cB j₀) (dB j₀)
    let x₃ : ℝ := intervalDiscrepancy A (aA i₁) (bA i₁)
    let x₄ : ℝ := intervalDiscrepancy B (cB j₁) (dB j₁)
    have hx₁_le : x₁ ≤ posDiscrepancy A :=
      intervalDiscrepancy_le_posDiscrepancy hA.volume_ne_top
        (isLeftBalanced_iff.mp (isBalanced_iff.mp (isMaxBalanced_iff.mp (hAmax i₀)).1).1).1
    have hx₂_le : x₂ ≤ posDiscrepancy A := by
      have hcd : cB j₀ ≤ dB j₀ :=
        (isLeftBalanced_iff.mp (isBalanced_iff.mp (isMaxBalanced_iff.mp (hBmax j₀)).1).1).1
      exact (intervalDiscrepancy_le_posDiscrepancy hB.volume_ne_top hcd).trans_eq hd.symm
    have hx₃_le : x₃ ≤ posDiscrepancy A :=
      intervalDiscrepancy_le_posDiscrepancy hA.volume_ne_top
        (isLeftBalanced_iff.mp (isBalanced_iff.mp (isMaxBalanced_iff.mp (hAmax i₁)).1).1).1
    have hx₄_le : x₄ ≤ posDiscrepancy A := by
      have hcd : cB j₁ ≤ dB j₁ :=
        (isLeftBalanced_iff.mp (isBalanced_iff.mp (isMaxBalanced_iff.mp (hBmax j₁)).1).1).1
      exact (intervalDiscrepancy_le_posDiscrepancy hB.volume_ne_top hcd).trans_eq hd.symm
    let m : ℝ := min (min x₁ x₂) (min x₃ x₄)
    rcases eq_or_lt_of_le (min_le_of_left_le (min_le_of_left_le hx₁_le) : m ≤ posDiscrepancy A)
      with hm_eq | hm_lt
    · have hx₁_eq : x₁ = posDiscrepancy A :=
        le_antisymm hx₁_le (hm_eq ▸ min_le_of_left_le (min_le_left _ _))
      have hx₄_eq : x₄ = posDiscrepancy A :=
        le_antisymm hx₄_le (hm_eq ▸ min_le_of_right_le (min_le_right _ _))
      exact offdiag_case1 hA hB (hAmax i₀) ha0 (hBmax j₁) hd_last
        (hd.symm.trans_le hx₁_eq.symm.le) hx₄_eq.symm.le
    · have hm_le₁ : m ≤ x₁ := min_le_of_left_le (min_le_left _ _)
      have hm_le₂ : m ≤ x₂ := min_le_of_left_le (min_le_right _ _)
      have hm_le₃ : m ≤ x₃ := min_le_of_right_le (min_le_left _ _)
      have hm_le₄ : m ≤ x₄ := min_le_of_right_le (min_le_right _ _)
      rcases min_choice (min x₁ x₂) (min x₃ x₄) with h12 | h34
      · rcases min_choice x₁ x₂ with h1 | h2
        · have hm1 : m = x₁ := h12.trans h1
          have hstep := offdiag_case2_step ih hB hA hBn hAn hd.symm (by omega)
            (hBmax j₀) hc0 (hAmax i₀) ha0
            (by simpa [x₁, x₂] using (hm1 ▸ hm_le₂ : x₁ ≤ x₂))
            (by simpa [x₁, hd] using (hm1 ▸ hm_lt : x₁ < posDiscrepancy A))
          rw [add_comm B A] at hstep
          linarith
        · have hm2 : m = x₂ := h12.trans h2
          exact offdiag_case2_step ih hA hB hAn hBn hd hN
            (hAmax i₀) ha0 (hBmax j₀) hc0
            (by simpa [x₁, x₂] using (hm2 ▸ hm_le₁ : x₂ ≤ x₁))
            (by simpa [x₂] using (hm2 ▸ hm_lt : x₂ < posDiscrepancy A))
      · rcases min_choice x₃ x₄ with h3 | h4
        · have hm3 : m = x₃ := h34.trans h3
          have hI_neg : IsMaxBalanced (-A) (-bA i₁) (-aA i₁) := (hAmax i₁).neg
          have hJ_neg : IsMaxBalanced (-B) (-dB j₁) (-cB j₁) := (hBmax j₁).neg
          have hcnt : intervalCount (-B) + intervalCount (-A) = N := by
            rw [intervalCount_neg hB, intervalCount_neg hA]; omega
          have hstep := offdiag_case2_step ih hB.neg hA.neg hBn.neg hAn.neg
            (by simp [hd]) hcnt hJ_neg (by rw [Real.sInf_neg, hd_last])
            hI_neg (by rw [Real.sInf_neg, hb_last])
            (by simpa [x₃, x₄] using (hm3 ▸ hm_le₄ : x₃ ≤ x₄))
            (by simpa [x₃, hd] using (hm3 ▸ hm_lt : x₃ < posDiscrepancy A))
          rw [volume_real_neg_eq, volume_real_neg_eq, posDiscrepancy_neg, posDiscrepancy_neg,
            neg_add_neg_eq, volume_real_neg_eq, add_comm B A] at hstep
          linarith
        · have hm4 : m = x₄ := h34.trans h4
          have hI_neg : IsMaxBalanced (-A) (-bA i₁) (-aA i₁) := (hAmax i₁).neg
          have hJ_neg : IsMaxBalanced (-B) (-dB j₁) (-cB j₁) := (hBmax j₁).neg
          have hcnt : intervalCount (-A) + intervalCount (-B) = N := by
            rw [intervalCount_neg hA, intervalCount_neg hB]; exact hN
          have hstep := offdiag_case2_step ih hA.neg hB.neg hAn.neg hBn.neg
            (by simp [hd]) hcnt hI_neg (by rw [Real.sInf_neg, hb_last])
            hJ_neg (by rw [Real.sInf_neg, hd_last])
            (by simpa [x₃, x₄] using (hm4 ▸ hm_le₃ : x₄ ≤ x₃))
            (by simpa [x₄] using (hm4 ▸ hm_lt : x₄ < posDiscrepancy A))
          rw [volume_real_neg_eq, volume_real_neg_eq, posDiscrepancy_neg, posDiscrepancy_neg,
            neg_add_neg_eq, volume_real_neg_eq] at hstep
          linarith

/-! ### Main sumset and difference-set discrepancy bounds and symmetric-difference stability -/

/-- Compact sumset discrepancy bound $|K + K| \ge 4|K| - 2 d(K)$. -/
theorem four_mul_volume_real_sub_two_mul_posDiscrepancy_le_add_of_isCompact {K : Set ℝ}
    (hK : IsCompact K) :
    4 * volume.real K - 2 * posDiscrepancy K ≤ volume.real (K + K) := by
  by_cases hKne : K.Nonempty
  · refine ge_of_tendsto (tendsto_volume_real_add_Icc_two_div_of_isCompact (hK.add hK))
      (Filter.Eventually.of_forall fun n : ℕ ↦ ?_)
    let r : ℝ := 1 / ((n : ℝ) + 1)
    have hr : 0 < r := by positivity
    obtain ⟨F, hFu, hFne, hKF, hFsub⟩ :=
      exists_isFiniteClosedIntervalUnion_superset_of_isCompact hK hKne hr
    have hpert :=
      posDiscrepancy_le_add_two_mul_sub hK.isClosed.measurableSet hKF hFu.volume_ne_top
    have hoff := volume_real_add_ge_of_posDiscrepancy_eq hFu hFu hFne hFne rfl
    have hsub_sum : F + F ⊆ (K + K) + Icc (-(2 / ((n : ℝ) + 1))) (2 / ((n : ℝ) + 1)) := by
      have h2r : 2 * r = 2 / ((n : ℝ) + 1) := by dsimp only [r]; ring
      rw [← h2r]
      exact (add_subset_add hFsub hFsub).trans (add_Icc_symm_add_subset K K r)
    have hfin_rhs : volume ((K + K) + Icc (-(2 / ((n : ℝ) + 1))) (2 / ((n : ℝ) + 1))) ≠ ⊤ :=
      ((hK.add hK).add isCompact_Icc).measure_lt_top.ne
    have hm := measureReal_mono hsub_sum hfin_rhs
    linarith
  · rw [Set.not_nonempty_iff_eq_empty.mp hKne]
    simp

/-- Compact difference-set discrepancy bound $|K - K| \ge 4|K| - 2 d(K)$. -/
theorem four_mul_volume_real_sub_two_mul_posDiscrepancy_le_sub_of_isCompact {K : Set ℝ}
    (hK : IsCompact K) :
    4 * volume.real K - 2 * posDiscrepancy K ≤ volume.real (K - K) := by
  by_cases hKne : K.Nonempty
  · refine ge_of_tendsto (tendsto_volume_real_add_Icc_two_div_of_isCompact (isCompact_sub hK hK))
      (Filter.Eventually.of_forall fun n : ℕ ↦ ?_)
    let r : ℝ := 1 / ((n : ℝ) + 1)
    have hr : 0 < r := by positivity
    obtain ⟨F, hFu, hFne, hKF, hFsub⟩ :=
      exists_isFiniteClosedIntervalUnion_superset_of_isCompact hK hKne hr
    have hpert :=
      posDiscrepancy_le_add_two_mul_sub hK.isClosed.measurableSet hKF hFu.volume_ne_top
    have hoff := volume_real_add_ge_of_posDiscrepancy_eq hFu hFu.neg hFne hFne.neg
      (posDiscrepancy_neg F).symm
    rw [volume_real_neg_eq, posDiscrepancy_neg, ← sub_eq_add_neg] at hoff
    have hsub_diff : F - F ⊆ (K - K) + Icc (-(2 / ((n : ℝ) + 1))) (2 / ((n : ℝ) + 1)) := by
      have h2r : 2 * r = 2 / ((n : ℝ) + 1) := by dsimp only [r]; ring
      rw [← h2r]
      exact (sub_subset_sub hFsub hFsub).trans (add_Icc_symm_sub_subset K K r)
    have hfin_rhs : volume ((K - K) + Icc (-(2 / ((n : ℝ) + 1))) (2 / ((n : ℝ) + 1))) ≠ ⊤ :=
      ((isCompact_sub hK hK).add isCompact_Icc).measure_lt_top.ne
    have hm := measureReal_mono hsub_diff hfin_rhs
    linarith
  · rw [Set.not_nonempty_iff_eq_empty.mp hKne]
    simp

/-- Real-valued sumset discrepancy bound $|A + A| \ge 4|A| - 2 d(A)$ for Borel measurable sets of
finite measure when `volume (A + A) ≠ ⊤`. -/
theorem four_mul_volume_real_sub_two_mul_posDiscrepancy_le_add {A : Set ℝ}
    (hAm : MeasurableSet A) (hAfin : volume A ≠ ⊤) (hAA : volume (A + A) ≠ ⊤) :
    4 * volume.real A - 2 * posDiscrepancy A ≤ volume.real (A + A) := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hε4 : 0 < ε / 4 := by linarith
  obtain ⟨K, hKA, hKc, hdiff⟩ :=
    hAm.exists_isCompact_sdiff_lt hAfin (ENNReal.ofReal_pos.mpr hε4).ne'
  have hdiff_real : volume.real (A \ K) < ε / 4 := by
    rw [measureReal_def]
    exact ENNReal.toReal_lt_of_lt_ofReal hdiff
  have hsplit := measureReal_inter_add_sdiff (s := A) (t := K) hKc.isClosed.measurableSet hAfin
  rw [inter_eq_right.mpr hKA] at hsplit
  have hd_le : posDiscrepancy K ≤ posDiscrepancy A := posDiscrepancy_mono hKA hAfin
  have hKbound := four_mul_volume_real_sub_two_mul_posDiscrepancy_le_add_of_isCompact hKc
  have hmono : volume.real (K + K) ≤ volume.real (A + A) :=
    measureReal_mono (add_subset_add hKA hKA) hAA
  linarith

/-- Real-valued difference-set discrepancy bound $|A - A| \ge 4|A| - 2 d(A)$ for Borel measurable
sets of finite measure when `volume (A - A) ≠ ⊤`. -/
theorem four_mul_volume_real_sub_two_mul_posDiscrepancy_le_sub {A : Set ℝ}
    (hAm : MeasurableSet A) (hAfin : volume A ≠ ⊤) (hAA : volume (A - A) ≠ ⊤) :
    4 * volume.real A - 2 * posDiscrepancy A ≤ volume.real (A - A) := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hε4 : 0 < ε / 4 := by linarith
  obtain ⟨K, hKA, hKc, hdiff⟩ :=
    hAm.exists_isCompact_sdiff_lt hAfin (ENNReal.ofReal_pos.mpr hε4).ne'
  have hdiff_real : volume.real (A \ K) < ε / 4 := by
    rw [measureReal_def]
    exact ENNReal.toReal_lt_of_lt_ofReal hdiff
  have hsplit := measureReal_inter_add_sdiff (s := A) (t := K) hKc.isClosed.measurableSet hAfin
  rw [inter_eq_right.mpr hKA] at hsplit
  have hd_le : posDiscrepancy K ≤ posDiscrepancy A := posDiscrepancy_mono hKA hAfin
  have hKbound := four_mul_volume_real_sub_two_mul_posDiscrepancy_le_sub_of_isCompact hKc
  have hmono : volume.real (K - K) ≤ volume.real (A - A) :=
    measureReal_mono (sub_subset_sub hKA hKA) hAA
  linarith

/-- Extended-real sumset discrepancy bound $|A + A| \ge 4|A| - 2 d(A)$ for any Borel measurable
set `A ⊆ ℝ` of finite measure. -/
theorem ofReal_four_mul_sub_two_mul_posDiscrepancy_le_volume_add {A : Set ℝ}
    (hAm : MeasurableSet A) (hAfin : volume A ≠ ⊤) :
    ENNReal.ofReal (4 * volume.real A - 2 * posDiscrepancy A) ≤ volume (A + A) := by
  by_cases hAA : volume (A + A) = ⊤
  · simp [hAA]
  · rw [← ENNReal.ofReal_toReal hAA]
    exact ENNReal.ofReal_le_ofReal
      (four_mul_volume_real_sub_two_mul_posDiscrepancy_le_add hAm hAfin hAA)

/-- Extended-real difference-set discrepancy bound $|A - A| \ge 4|A| - 2 d(A)$ for any Borel
measurable set `A ⊆ ℝ` of finite measure. -/
theorem ofReal_four_mul_sub_two_mul_posDiscrepancy_le_volume_sub {A : Set ℝ}
    (hAm : MeasurableSet A) (hAfin : volume A ≠ ⊤) :
    ENNReal.ofReal (4 * volume.real A - 2 * posDiscrepancy A) ≤ volume (A - A) := by
  by_cases hAA : volume (A - A) = ⊤
  · simp [hAA]
  · rw [← ENNReal.ofReal_toReal hAA]
    exact ENNReal.ofReal_le_ofReal
      (four_mul_volume_real_sub_two_mul_posDiscrepancy_le_sub hAm hAfin hAA)

/-- Sumset discrepancy bound $|A + A| \ge 4|A| - 2 d(A)$ for bounded measurable subsets of `ℝ`. -/
theorem four_mul_volume_real_sub_two_mul_posDiscrepancy_le_add_of_isBounded {A : Set ℝ}
    (hAm : MeasurableSet A) (hAb : Bornology.IsBounded A) :
    4 * volume.real A - 2 * posDiscrepancy A ≤ volume.real (A + A) := by
  have hcl : IsCompact (closure A) := hAb.isCompact_closure
  have hAfin : volume A ≠ ⊤ :=
    ne_top_of_le_ne_top hcl.measure_lt_top.ne (measure_mono subset_closure)
  have hAA : volume (A + A) ≠ ⊤ :=
    ne_top_of_le_ne_top (hcl.add hcl).measure_lt_top.ne
      (measure_mono (add_subset_add subset_closure subset_closure))
  exact four_mul_volume_real_sub_two_mul_posDiscrepancy_le_add hAm hAfin hAA

/-- Difference-set discrepancy bound $|A - A| \ge 4|A| - 2 d(A)$ for bounded measurable subsets
of `ℝ`. -/
theorem four_mul_volume_real_sub_two_mul_posDiscrepancy_le_sub_of_isBounded {A : Set ℝ}
    (hAm : MeasurableSet A) (hAb : Bornology.IsBounded A) :
    4 * volume.real A - 2 * posDiscrepancy A ≤ volume.real (A - A) := by
  have hcl : IsCompact (closure A) := hAb.isCompact_closure
  have hAfin : volume A ≠ ⊤ :=
    ne_top_of_le_ne_top hcl.measure_lt_top.ne (measure_mono subset_closure)
  have hAA : volume (A - A) ≠ ⊤ :=
    ne_top_of_le_ne_top (isCompact_sub hcl hcl).measure_lt_top.ne
      (measure_mono (sub_subset_sub subset_closure subset_closure))
  exact four_mul_volume_real_sub_two_mul_posDiscrepancy_le_sub hAm hAfin hAA

/-- Symmetric-difference stability reformulation: if a nonempty compact set `A ⊆ ℝ` satisfies
$|A + A| \le C |A|$ or $|A - A| \le C |A|$, then there exists a closed interval `[a, b]` with
$|A \triangle [a, b]| \le (C / 2 - 1) |A|$. -/
theorem exists_Icc_symmDiff_le_of_volume_real_add_or_sub_le {A : Set ℝ} (hAc : IsCompact A)
    (hAn : A.Nonempty) {C : ℝ}
    (hC : volume.real (A + A) ≤ C * volume.real A ∨ volume.real (A - A) ≤ C * volume.real A) :
    ∃ a b : ℝ, a ≤ b ∧ volume.real (A ∆ Icc a b) ≤ (C / 2 - 1) * volume.real A := by
  obtain ⟨a, _, b, _, hab, hmax⟩ := exists_isMax_intervalDiscrepancy_of_isCompact hAc hAn
  have hsd := intervalDiscrepancy_eq_volume_real_sub_symmDiff hAc.isClosed.measurableSet
    hAc.measure_lt_top.ne hab
  have hmain : 4 * volume.real A - 2 * posDiscrepancy A ≤ C * volume.real A := by
    rcases hC with hadd | hsub
    · exact (four_mul_volume_real_sub_two_mul_posDiscrepancy_le_add_of_isCompact hAc).trans hadd
    · exact (four_mul_volume_real_sub_two_mul_posDiscrepancy_le_sub_of_isCompact hAc).trans hsub
  refine ⟨a, b, hab, ?_⟩
  linarith

/-- Symmetric-difference stability under $|A + A| \le C |A|$ for compact nonempty `A ⊆ ℝ`. -/
theorem exists_Icc_symmDiff_le_of_volume_real_add_le {A : Set ℝ} (hAc : IsCompact A)
    (hAn : A.Nonempty) {C : ℝ} (hC : volume.real (A + A) ≤ C * volume.real A) :
    ∃ a b : ℝ, a ≤ b ∧ volume.real (A ∆ Icc a b) ≤ (C / 2 - 1) * volume.real A :=
  exists_Icc_symmDiff_le_of_volume_real_add_or_sub_le hAc hAn (Or.inl hC)

/-- Symmetric-difference stability under $|A - A| \le C |A|$ for compact nonempty `A ⊆ ℝ`. -/
theorem exists_Icc_symmDiff_le_of_volume_real_sub_le {A : Set ℝ} (hAc : IsCompact A)
    (hAn : A.Nonempty) {C : ℝ} (hC : volume.real (A - A) ≤ C * volume.real A) :
    ∃ a b : ℝ, a ≤ b ∧ volume.real (A ∆ Icc a b) ≤ (C / 2 - 1) * volume.real A :=
  exists_Icc_symmDiff_le_of_volume_real_add_or_sub_le hAc hAn (Or.inr hC)

/-- High-density interval consequence near doubling threshold `4`: if `A` is compact with
`0 < |A|`, `0 < ε`, and $|A + A| \le (4 - \varepsilon) |A|$, then some interval `[a, b]` satisfies
$b - a \ge \frac{\varepsilon}{2} |A|$ and
$\frac{|A \cap [a, b]|}{b - a} \ge \frac{1}{2} + \frac{\varepsilon |A|}{4 (b - a)}$. -/
theorem exists_Icc_density_ge_of_volume_real_add_le {A : Set ℝ} (hAc : IsCompact A)
    (hApos : 0 < volume.real A) {ε : ℝ} (hε : 0 < ε)
    (hadd : volume.real (A + A) ≤ (4 - ε) * volume.real A) :
    ∃ a b : ℝ, a < b ∧ ε / 2 * volume.real A ≤ b - a ∧
      1 / 2 + ε * volume.real A / (4 * (b - a)) ≤
        volume.real (A ∩ Icc a b) / (b - a) := by
  have hAn : A.Nonempty := by
    by_contra hem
    rw [Set.not_nonempty_iff_eq_empty.mp hem] at hApos
    simp at hApos
  obtain ⟨a, _, b, _, hab, hmax⟩ := exists_isMax_intervalDiscrepancy_of_isCompact hAc hAn
  have hmain :=
    (four_mul_volume_real_sub_two_mul_posDiscrepancy_le_add_of_isCompact hAc).trans hadd
  have hdisc_ge : ε / 2 * volume.real A ≤ intervalDiscrepancy A a b := by linarith
  have hlen_ge : ε / 2 * volume.real A ≤ b - a :=
    hdisc_ge.trans (intervalDiscrepancy_le_sub A hab)
  have hlen_pos : 0 < b - a := lt_of_lt_of_le (by positivity) hlen_ge
  refine ⟨a, b, sub_pos.mp hlen_pos, hlen_ge, ?_⟩
  rw [intervalDiscrepancy_def] at hdisc_ge
  rw [le_div_iff₀ hlen_pos]
  have hsimp : (1 / 2 + ε * volume.real A / (4 * (b - a))) * (b - a) =
      (b - a) / 2 + ε * volume.real A / 4 := by
    field_simp [hlen_pos.ne']
  rw [hsimp]
  linarith

/-! ### Shift-disjoint and bounded-density consequences and contrapositive -/

/-- If `A` is Borel measurable with finite measure, `0 < δ`, and either `A ∩ (A - δ) = ∅` or
every length-`δ` interval intersects `A` in measure at most `δ / 2`, then
$|A + A| \ge 4|A| - 2\delta$ in `ℝ≥0∞`. -/
theorem ofReal_four_mul_sub_two_mul_le_volume_add {A : Set ℝ} (hAm : MeasurableSet A)
    (hAfin : volume A ≠ ⊤) {δ : ℝ} (hδ : 0 < δ)
    (hcond : Disjoint A ((· - δ) '' A) ∨
      ∀ x : ℝ, volume.real (A ∩ Icc x (x + δ)) ≤ δ / 2) :
    ENNReal.ofReal (4 * volume.real A - 2 * δ) ≤ volume (A + A) := by
  have hd : posDiscrepancy A ≤ δ := hcond.elim
    (posDiscrepancy_le_of_disjoint_sub hAm hAfin hδ)
    (posDiscrepancy_le_of_forall_length_le hδ)
  exact (ENNReal.ofReal_le_ofReal (by linarith)).trans
    (ofReal_four_mul_sub_two_mul_posDiscrepancy_le_volume_add hAm hAfin)

/-- If `A` is Borel measurable with finite measure, `0 < δ`, and either `A ∩ (A - δ) = ∅` or
every length-`δ` interval intersects `A` in measure at most `δ / 2`, then
$|A - A| \ge 4|A| - 2\delta$ in `ℝ≥0∞`. -/
theorem ofReal_four_mul_sub_two_mul_le_volume_sub {A : Set ℝ} (hAm : MeasurableSet A)
    (hAfin : volume A ≠ ⊤) {δ : ℝ} (hδ : 0 < δ)
    (hcond : Disjoint A ((· - δ) '' A) ∨
      ∀ x : ℝ, volume.real (A ∩ Icc x (x + δ)) ≤ δ / 2) :
    ENNReal.ofReal (4 * volume.real A - 2 * δ) ≤ volume (A - A) := by
  have hd : posDiscrepancy A ≤ δ := hcond.elim
    (posDiscrepancy_le_of_disjoint_sub hAm hAfin hδ)
    (posDiscrepancy_le_of_forall_length_le hδ)
  exact (ENNReal.ofReal_le_ofReal (by linarith)).trans
    (ofReal_four_mul_sub_two_mul_posDiscrepancy_le_volume_sub hAm hAfin)

/-- Real-valued sumset consequence $|A + A| \ge 4|A| - 2\delta$ when `volume (A + A) ≠ ⊤`. -/
theorem four_mul_volume_real_sub_two_mul_le_add {A : Set ℝ} (hAm : MeasurableSet A)
    (hAfin : volume A ≠ ⊤) (hAA : volume (A + A) ≠ ⊤) {δ : ℝ} (hδ : 0 < δ)
    (hcond : Disjoint A ((· - δ) '' A) ∨
      ∀ x : ℝ, volume.real (A ∩ Icc x (x + δ)) ≤ δ / 2) :
    4 * volume.real A - 2 * δ ≤ volume.real (A + A) := by
  have hd : posDiscrepancy A ≤ δ := hcond.elim
    (posDiscrepancy_le_of_disjoint_sub hAm hAfin hδ)
    (posDiscrepancy_le_of_forall_length_le hδ)
  linarith [four_mul_volume_real_sub_two_mul_posDiscrepancy_le_add hAm hAfin hAA]

/-- Universal interval form of Corollary `consequences` for sumsets: if `A` is Borel measurable
with finite measure, `0 < δ`, and either `A ∩ (A - δ) = ∅` or every bounded interval `I` of
length `δ` satisfies `|A ∩ I| ≤ δ / 2`, then $|A + A| \ge 4|A| - 2\delta$ in `ℝ≥0∞`. -/
theorem ofReal_four_mul_sub_two_mul_le_volume_add_of_interval {A : Set ℝ} (hAm : MeasurableSet A)
    (hAfin : volume A ≠ ⊤) {δ : ℝ} (hδ : 0 < δ)
    (hcond : Disjoint A ((· - δ) '' A) ∨
      ∀ I : Set ℝ, I.OrdConnected → Bornology.IsBounded I → volume.real I = δ →
        volume.real (A ∩ I) ≤ δ / 2) :
    ENNReal.ofReal (4 * volume.real A - 2 * δ) ≤ volume (A + A) := by
  have hd : posDiscrepancy A ≤ δ := hcond.elim
    (posDiscrepancy_le_of_disjoint_sub hAm hAfin hδ)
    (posDiscrepancy_le_of_forall_interval_le hδ)
  exact (ENNReal.ofReal_le_ofReal (by linarith)).trans
    (ofReal_four_mul_sub_two_mul_posDiscrepancy_le_volume_add hAm hAfin)

/-- Universal interval form of Corollary `consequences` for difference sets: if `A` is Borel
measurable with finite measure, `0 < δ`, and either `A ∩ (A - δ) = ∅` or every bounded interval
`I` of length `δ` satisfies `|A ∩ I| ≤ δ / 2`, then $|A - A| \ge 4|A| - 2\delta$ in `ℝ≥0∞`. -/
theorem ofReal_four_mul_sub_two_mul_le_volume_sub_of_interval {A : Set ℝ} (hAm : MeasurableSet A)
    (hAfin : volume A ≠ ⊤) {δ : ℝ} (hδ : 0 < δ)
    (hcond : Disjoint A ((· - δ) '' A) ∨
      ∀ I : Set ℝ, I.OrdConnected → Bornology.IsBounded I → volume.real I = δ →
        volume.real (A ∩ I) ≤ δ / 2) :
    ENNReal.ofReal (4 * volume.real A - 2 * δ) ≤ volume (A - A) := by
  have hd : posDiscrepancy A ≤ δ := hcond.elim
    (posDiscrepancy_le_of_disjoint_sub hAm hAfin hδ)
    (posDiscrepancy_le_of_forall_interval_le hδ)
  exact (ENNReal.ofReal_le_ofReal (by linarith)).trans
    (ofReal_four_mul_sub_two_mul_posDiscrepancy_le_volume_sub hAm hAfin)

/-- Real-valued difference-set consequence $|A - A| \ge 4|A| - 2\delta$ when
`volume (A - A) ≠ ⊤`. -/
theorem four_mul_volume_real_sub_two_mul_le_sub {A : Set ℝ} (hAm : MeasurableSet A)
    (hAfin : volume A ≠ ⊤) (hAA : volume (A - A) ≠ ⊤) {δ : ℝ} (hδ : 0 < δ)
    (hcond : Disjoint A ((· - δ) '' A) ∨
      ∀ x : ℝ, volume.real (A ∩ Icc x (x + δ)) ≤ δ / 2) :
    4 * volume.real A - 2 * δ ≤ volume.real (A - A) := by
  have hd : posDiscrepancy A ≤ δ := hcond.elim
    (posDiscrepancy_le_of_disjoint_sub hAm hAfin hδ)
    (posDiscrepancy_le_of_forall_length_le hδ)
  linarith [four_mul_volume_real_sub_two_mul_posDiscrepancy_le_sub hAm hAfin hAA]

/-- Contrapositive of the shift-disjoint and bounded-density lower bound: if
$\min(|A + A|, |A - A|) < 4|A| - 2 d$ (`0 < d`), then `d ∈ A - A` and some length-`d` interval
intersects `A` in measure strictly greater than `d / 2`. -/
theorem mem_sub_and_exists_inter_Icc_gt_of_min_volume_lt {A : Set ℝ} (hAm : MeasurableSet A)
    (hAfin : volume A ≠ ⊤) {d : ℝ} (hd : 0 < d)
    (hlt : min (volume (A + A)) (volume (A - A)) <
      ENNReal.ofReal (4 * volume.real A - 2 * d)) :
    d ∈ A - A ∧ ∃ x : ℝ, d / 2 < volume.real (A ∩ Icc x (x + d)) := by
  have hnot : ¬ (Disjoint A ((· - d) '' A) ∨
      ∀ x : ℝ, volume.real (A ∩ Icc x (x + d)) ≤ d / 2) := fun hcond ↦
    hlt.not_ge (le_min (ofReal_four_mul_sub_two_mul_le_volume_add hAm hAfin hd hcond)
      (ofReal_four_mul_sub_two_mul_le_volume_sub hAm hAfin hd hcond))
  push Not at hnot
  obtain ⟨hndisj, hex⟩ := hnot
  rw [Set.not_disjoint_iff] at hndisj
  obtain ⟨y, hyA, x, hxA, hxy⟩ := hndisj
  exact ⟨Set.mem_sub.mpr ⟨x, hxA, y, hyA, by linarith⟩, hex⟩

/-- Real-valued contrapositive when both `A + A` and `A - A` have finite measure. -/
theorem mem_sub_and_exists_inter_Icc_gt_of_min_volume_real_lt {A : Set ℝ}
    (hAm : MeasurableSet A) (hAfin : volume A ≠ ⊤) (hAA_add : volume (A + A) ≠ ⊤)
    (hAA_sub : volume (A - A) ≠ ⊤) {d : ℝ} (hd : 0 < d)
    (hlt : min (volume.real (A + A)) (volume.real (A - A)) <
      4 * volume.real A - 2 * d) :
    d ∈ A - A ∧ ∃ x : ℝ, d / 2 < volume.real (A ∩ Icc x (x + d)) := by
  refine mem_sub_and_exists_inter_Icc_gt_of_min_volume_lt hAm hAfin hd ?_
  rcases min_cases (volume (A + A)) (volume (A - A)) with ⟨hmin, hle⟩ | ⟨hmin, hle⟩
  · rw [hmin, ← ENNReal.ofReal_toReal hAA_add]
    refine (ENNReal.ofReal_lt_ofReal_iff_of_nonneg measureReal_nonneg).mpr ?_
    have hle_r : volume.real (A + A) ≤ volume.real (A - A) :=
      (ENNReal.toReal_le_toReal hAA_add hAA_sub).mpr hle
    exact (min_eq_left hle_r ▸ hlt)
  · rw [hmin, ← ENNReal.ofReal_toReal hAA_sub]
    refine (ENNReal.ofReal_lt_ofReal_iff_of_nonneg measureReal_nonneg).mpr ?_
    have hle_r : volume.real (A - A) ≤ volume.real (A + A) :=
      (ENNReal.toReal_le_toReal hAA_sub hAA_add).mpr hle.le
    exact (min_eq_right hle_r ▸ hlt)

/-! ### Discrete integer sumset consequence -/

/-- For any positive integer `k` and finite set `A ⊆ ℤ` disjoint from `A - k`,
$|A + A + \{0, 1\}| \ge 4|A| - 2k$. -/
theorem four_mul_card_sub_two_mul_le_card_add_zero_one {k : ℕ} (hk : 0 < k) {A : Finset ℤ}
    (hdisj : Disjoint A (A.image (· - (k : ℤ)))) :
    4 * (A.card : ℤ) - 2 * (k : ℤ) ≤ ((A + A + ({0, 1} : Finset ℤ)).card : ℤ) := by
  let A' : Set ℝ := ⋃ m ∈ A, Icc (m : ℝ) ((m : ℝ) + 1)
  let A₀ : Set ℝ := ⋃ m ∈ A, Ico (m : ℝ) ((m : ℝ) + 1)
  have hA'c : IsCompact A' := A.finite_toSet.isCompact_biUnion fun _ _ ↦ isCompact_Icc
  have hA₀m : MeasurableSet A₀ := A.measurableSet_biUnion fun _ _ ↦ measurableSet_Ico
  have hA₀_sub : A₀ ⊆ A' := iUnion₂_mono fun _ _ ↦ Ico_subset_Icc_self
  have hA₀fin : volume A₀ ≠ ⊤ :=
    ne_top_of_le_ne_top hA'c.measure_lt_top.ne (measure_mono hA₀_sub)
  have hsdiff_sub : A' \ A₀ ⊆ (fun m : ℤ ↦ (m : ℝ) + 1) '' (A : Set ℤ) := by
    intro x ⟨hxA', hxnot⟩
    obtain ⟨m, hmA, hxm1, hxm2⟩ := Set.mem_iUnion₂.mp hxA'
    have hlt_false : ¬ x < (m : ℝ) + 1 := fun hlt ↦
      hxnot (Set.mem_iUnion₂.mpr ⟨m, hmA, hxm1, hlt⟩)
    exact ⟨m, hmA, le_antisymm (not_lt.mp hlt_false) hxm2⟩
  have hsdiff_null : volume (A' \ A₀) = 0 :=
    measure_mono_null hsdiff_sub ((A.finite_toSet.image _).measure_zero volume)
  have hvol_eq : ∀ S : Set ℝ, volume (A' ∩ S) = volume (A₀ ∩ S) := fun S ↦ by
    refine le_antisymm ?_ (measure_mono (inter_subset_inter_left S hA₀_sub))
    calc
      volume (A' ∩ S) ≤ volume ((A₀ ∩ S) ∪ (A' \ A₀)) :=
        measure_mono fun x ⟨hxA', hxS⟩ ↦ by
          by_cases hx0 : x ∈ A₀
          · exact Or.inl ⟨hx0, hxS⟩
          · exact Or.inr ⟨hxA', hx0⟩
      _ ≤ volume (A₀ ∩ S) + volume (A' \ A₀) := measure_union_le _ _
      _ = volume (A₀ ∩ S) := by rw [hsdiff_null, add_zero]
  have hA'_vol : volume.real A' = (A.card : ℝ) := by
    have heq0 : volume.real A' = volume.real A₀ := by
      have h := hvol_eq Set.univ
      rw [inter_univ, inter_univ] at h
      rw [measureReal_def, h, ← measureReal_def]
    have hpd : (A : Set ℤ).PairwiseDisjoint (fun m : ℤ ↦ Ico (m : ℝ) ((m : ℝ) + 1)) := by
      intro m₁ _ m₂ _ hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) := by exact_mod_cast hlt
        exact Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by linarith [hx₁.2, hx₂.1]
      · have h1 : (m₂ : ℝ) + 1 ≤ (m₁ : ℝ) := by exact_mod_cast hgt
        exact Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by linarith [hx₁.1, hx₂.2]
    rw [heq0, measureReal_biUnion_finset hpd (fun _ _ ↦ measurableSet_Ico) (fun _ _ ↦ by simp)]
    have hunit : ∀ m : ℤ, volume.real (Ico (m : ℝ) ((m : ℝ) + 1)) = 1 := fun m ↦ by
      rw [Real.volume_real_Ico_of_le (by linarith)]
      ring
    simp [hunit]
  have hd_eq : posDiscrepancy A' = posDiscrepancy A₀ := by
    simp only [posDiscrepancy_def, intervalDiscrepancy_def, measureReal_def, hvol_eq]
  have hA₀_disj : Disjoint A₀ ((· - (k : ℝ)) '' A₀) := by
    rw [Set.disjoint_left]
    rintro x hx1 ⟨y, hy2, hyx⟩
    dsimp only at hyx
    obtain ⟨m₁, hm₁A, hx_lo, hx_hi⟩ := Set.mem_iUnion₂.mp hx1
    obtain ⟨m₂, hm₂A, hy_lo, hy_hi⟩ := Set.mem_iUnion₂.mp hy2
    have hfl_x : ⌊x⌋ = m₁ := Int.floor_eq_iff.mpr ⟨hx_lo, hx_hi⟩
    have hfl_y : ⌊y⌋ = m₂ := Int.floor_eq_iff.mpr ⟨hy_lo, hy_hi⟩
    have hyk : y - (k : ℝ) = y - ((k : ℤ) : ℝ) := by push_cast; rfl
    have hm_eq : m₁ = m₂ - (k : ℤ) := by
      rw [← hfl_x, ← hyx, hyk, Int.floor_sub_intCast, hfl_y]
    exact Finset.disjoint_left.mp hdisj hm₁A
      (hm_eq ▸ Finset.mem_image_of_mem (· - (k : ℤ)) hm₂A)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hd_le : posDiscrepancy A' ≤ (k : ℝ) :=
    hd_eq ▸ posDiscrepancy_le_of_disjoint_sub hA₀m hA₀fin hk_pos hA₀_disj
  let S : Finset ℤ := A + A + ({0, 1} : Finset ℤ)
  have hsum_sub : A' + A' ⊆ ⋃ s ∈ S, Icc (s : ℝ) ((s : ℝ) + 1) := by
    rintro z ⟨x₁, hx₁, x₂, hx₂, rfl⟩
    obtain ⟨m₁, hm₁A, hx₁_lo, hx₁_hi⟩ := Set.mem_iUnion₂.mp hx₁
    obtain ⟨m₂, hm₂A, hx₂_lo, hx₂_hi⟩ := Set.mem_iUnion₂.mp hx₂
    have hm12 : m₁ + m₂ ∈ A + A := Finset.add_mem_add hm₁A hm₂A
    rcases le_total (x₁ + x₂) ((m₁ : ℝ) + (m₂ : ℝ) + 1) with hle | hge
    · refine Set.mem_iUnion₂.mpr ⟨m₁ + m₂ + 0, Finset.add_mem_add hm12 (by simp), ?_⟩
      push_cast
      exact ⟨by linarith, by linarith⟩
    · refine Set.mem_iUnion₂.mpr ⟨m₁ + m₂ + 1, Finset.add_mem_add hm12 (by simp), ?_⟩
      push_cast
      exact ⟨by linarith, by linarith⟩
  have hUfin : volume (⋃ s ∈ S, Icc (s : ℝ) ((s : ℝ) + 1)) ≠ ⊤ :=
    (S.finite_toSet.isCompact_biUnion fun _ _ ↦ isCompact_Icc).measure_lt_top.ne
  have hsum_vol : volume.real (A' + A') ≤ (S.card : ℝ) := by
    calc
      volume.real (A' + A') ≤ volume.real (⋃ s ∈ S, Icc (s : ℝ) ((s : ℝ) + 1)) :=
        measureReal_mono hsum_sub hUfin
      _ ≤ ∑ s ∈ S, volume.real (Icc (s : ℝ) ((s : ℝ) + 1)) :=
        measureReal_biUnion_finset_le S _
      _ = (S.card : ℝ) := by
        have hunit : ∀ s : ℤ, volume.real (Icc (s : ℝ) ((s : ℝ) + 1)) = 1 := fun s ↦ by
          rw [Real.volume_real_Icc_of_le (by linarith)]
          ring
        simp [hunit]
  have hmain := four_mul_volume_real_sub_two_mul_posDiscrepancy_le_add_of_isCompact hA'c
  have hreal : (4 * (A.card : ℤ) - 2 * (k : ℤ) : ℝ) ≤ (S.card : ℝ) := by
    push_cast
    linarith
  exact_mod_cast hreal

/-! ### Cumulative-measure sum-free inequalities -/

/-- Section 2 discrepancy-dependent cumulative bound: for any Borel measurable sum-free set
`A ⊆ ℝ` and `u ≥ 0`, `cumMeasure A u ≤ (u + posDiscrepancy (A ∩ Icc 0 u)) / 3`. -/
theorem cumMeasure_le_add_posDiscrepancy_div_three {A : Set ℝ} (hAm : MeasurableSet A)
    (hAsf : Set.IsSumFree A) {u : ℝ} (hu : 0 ≤ u) :
    cumMeasure A u ≤ (u + posDiscrepancy (A ∩ Icc 0 u)) / 3 := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hε4 : 0 < ε / 4 := by linarith
  let A_u : Set ℝ := A ∩ Icc 0 u
  have hA_um : MeasurableSet A_u := hAm.inter measurableSet_Icc
  have hA_ufin : volume A_u ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp : volume (Icc 0 u) ≠ ⊤) (measure_mono inter_subset_right)
  obtain ⟨K, hKA_u, hKc, hdiff⟩ :=
    hA_um.exists_isCompact_sdiff_lt hA_ufin (ENNReal.ofReal_pos.mpr hε4).ne'
  have hdiff_real : volume.real (A_u \ K) < ε / 4 := by
    rw [measureReal_def]
    exact ENNReal.toReal_lt_of_lt_ofReal hdiff
  have hsplit :=
    measureReal_inter_add_sdiff (s := A_u) (t := K) hKc.isClosed.measurableSet hA_ufin
  rw [inter_eq_right.mpr hKA_u] at hsplit
  have hKA : K ⊆ A := hKA_u.trans inter_subset_left
  have hK_Icc : K ⊆ Icc 0 u := hKA_u.trans inter_subset_right
  have hdK : posDiscrepancy K ≤ posDiscrepancy A_u := posDiscrepancy_mono hKA_u hA_ufin
  let D : Set ℝ := K - K
  have hDc : IsCompact D := isCompact_sub hKc hKc
  have hD_bound : 4 * volume.real K - 2 * posDiscrepancy A_u ≤ volume.real D := by
    linarith [four_mul_volume_real_sub_two_mul_posDiscrepancy_le_sub_of_isCompact hKc]
  have hD_sub : D ⊆ Icc (-u) u := by
    rintro z ⟨x, hxK, y, hyK, rfl⟩
    exact ⟨by linarith [(hK_Icc hxK).1, (hK_Icc hyK).2],
      by linarith [(hK_Icc hxK).2, (hK_Icc hyK).1]⟩
  have hD_symm : -D = D := by
    ext z
    simp only [Set.mem_neg, D, Set.mem_sub]
    exact ⟨fun ⟨x, hxK, y, hyK, h⟩ ↦ ⟨y, hyK, x, hxK, by linarith⟩,
      fun ⟨x, hxK, y, hyK, h⟩ ↦ ⟨y, hyK, x, hxK, by linarith⟩⟩
  have hD_pos_eq : D ∩ Ici 0 = D ∩ Icc 0 u := by
    ext z
    exact ⟨fun ⟨hzD, hz0⟩ ↦ ⟨hzD, hz0, (hD_sub hzD).2⟩,
      fun ⟨hzD, hz0, _⟩ ↦ ⟨hzD, hz0⟩⟩
  have hD_neg_eq : -(D \ Ici 0) = D ∩ Ioc 0 u := by
    ext z
    simp only [Set.mem_neg, Set.mem_sdiff, Set.mem_Ici, not_le, Set.mem_inter_iff, Set.mem_Ioc]
    constructor
    · rintro ⟨hz_neg, hz_lt⟩
      have hzD : z ∈ D := hD_symm ▸ Set.mem_neg.mpr hz_neg
      exact ⟨hzD, by linarith, (hD_sub hzD).2⟩
    · rintro ⟨hzD, hz0, _⟩
      have hnzD : -z ∈ D := hD_symm ▸ Set.mem_neg.mpr (by simpa using hzD)
      exact ⟨hnzD, by linarith⟩
  have hD_half : volume.real D = 2 * volume.real (D ∩ Icc 0 u) := by
    have hsp :=
      measureReal_inter_add_sdiff (μ := volume) (s := D) (t := Ici 0) measurableSet_Ici
        hDc.measure_lt_top.ne
    have hv_neg : volume.real (D \ Ici 0) = volume.real (D ∩ Icc 0 u) := by
      rw [← volume_real_neg_eq, hD_neg_eq, measureReal_def, volume_inter_Ioc_eq_Icc,
        ← measureReal_def]
    rw [hD_pos_eq, hv_neg] at hsp
    linarith
  have hdisj_DA : Disjoint (D ∩ Icc 0 u) A_u := by
    rw [Set.disjoint_left]
    rintro z ⟨⟨x, hxK, y, hyK, hxyz⟩, _⟩ ⟨hzA, _⟩
    have hyz : y + z = x := by linarith
    exact hAsf (hKA hyK) hzA (hyz ▸ hKA hxK)
  have hDA_sub : (D ∩ Icc 0 u) ∪ A_u ⊆ Icc 0 u :=
    union_subset inter_subset_right inter_subset_right
  have hI_fin : volume (Icc 0 u) ≠ ⊤ := by simp
  have hDA_vol := measureReal_mono hDA_sub hI_fin
  rw [measureReal_union hdisj_DA hA_um
    (ne_top_of_le_ne_top hI_fin (measure_mono inter_subset_right)) hA_ufin,
    Real.volume_real_Icc_of_le hu, sub_zero] at hDA_vol
  rw [cumMeasure_def]
  change volume.real A_u ≤ (u + posDiscrepancy A_u) / 3 + ε
  linarith

/-- Section 2 minimum-shifted cumulative bound: for any Borel measurable sum-free set `A ⊆ ℝ`
with positive least element `δ` and `u ≥ 0`, `cumMeasure A u ≤ (u + δ) / 3`. -/
theorem cumMeasure_le_add_min_div_three {A : Set ℝ} (hAm : MeasurableSet A)
    (hAsf : Set.IsSumFree A) {δ : ℝ} (hδ : 0 < δ) (hmin : IsLeast A δ)
    {u : ℝ} (hu : 0 ≤ u) :
    cumMeasure A u ≤ (u + δ) / 3 := by
  let A_u : Set ℝ := A ∩ Icc 0 u
  have hA_um : MeasurableSet A_u := hAm.inter measurableSet_Icc
  have hA_ufin : volume A_u ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp : volume (Icc 0 u) ≠ ⊤) (measure_mono inter_subset_right)
  have hdisj : Disjoint A_u ((· - δ) '' A_u) := by
    rw [Set.disjoint_left]
    rintro x ⟨hxA, _⟩ ⟨y, ⟨hyA, _⟩, hyx⟩
    dsimp only at hyx
    have hsum : x + δ = y := by linarith
    exact hAsf hxA hmin.1 (hsum ▸ hyA)
  have hd_le : posDiscrepancy A_u ≤ δ :=
    posDiscrepancy_le_of_disjoint_sub hA_um hA_ufin hδ hdisj
  have hbase := cumMeasure_le_add_posDiscrepancy_div_three hAm hAsf hu
  change cumMeasure A u ≤ (u + posDiscrepancy A_u) / 3 at hbase
  linarith

/-- For any Borel measurable sum-free set `A ⊆ ℝ` with least element `1` and any `u ≥ 0`,
`cumMeasure A (u - 1) + 2 * cumMeasure A u ≤ u`. -/
theorem cumMeasure_sub_one_add_two_mul_le {A : Set ℝ} (hAm : MeasurableSet A)
    (hAsf : Set.IsSumFree A) (hmin : IsLeast A 1) {u : ℝ} (hu : 0 ≤ u) :
    cumMeasure A (u - 1) + 2 * cumMeasure A u ≤ u := by
  rcases le_or_gt u 1 with hu1 | hu1
  · have h0_u : cumMeasure A u = 0 :=
      cumMeasure_eq_zero_of_forall_ge zero_le_one (fun x hx ↦ hmin.2 hx) hu1
    have h0_u1 : cumMeasure A (u - 1) = 0 :=
      cumMeasure_eq_zero_of_forall_ge zero_le_one (fun x hx ↦ hmin.2 hx) (by linarith)
    linarith
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hε2 : 0 < ε / 2 := by linarith
    let A_u : Set ℝ := A ∩ Icc 1 u
    have hcum_u : cumMeasure A u = volume.real A_u :=
      cumMeasure_eq_volume_real_inter_Icc_of_forall_ge zero_le_one (fun x hx ↦ hmin.2 hx) hu1.le
    have hA_um : MeasurableSet A_u := hAm.inter measurableSet_Icc
    have hA_ufin : volume A_u ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp : volume (Icc 1 u) ≠ ⊤) (measure_mono inter_subset_right)
    obtain ⟨K, hKA_u, hKc, hdiff⟩ :=
      hA_um.exists_isCompact_sdiff_lt hA_ufin (ENNReal.ofReal_pos.mpr hε2).ne'
    have hdiff_real : volume.real (A_u \ K) < ε / 2 := by
      rw [measureReal_def]
      exact ENNReal.toReal_lt_of_lt_ofReal hdiff
    have hsplit :=
      measureReal_inter_add_sdiff (s := A_u) (t := K) hKc.isClosed.measurableSet hA_ufin
    rw [inter_eq_right.mpr hKA_u] at hsplit
    have hKA : K ⊆ A := hKA_u.trans inter_subset_left
    have hK_Icc : K ⊆ Icc 1 u := hKA_u.trans inter_subset_right
    have hKdisj : Disjoint K ((· - 1) '' K) := by
      rw [Set.disjoint_left]
      rintro x hxK ⟨y, hyK, hyx⟩
      have hsum : x + 1 = y := by linarith
      exact hAsf (hKA hxK) hmin.1 (hsum ▸ hKA hyK)
    have hdK : posDiscrepancy K ≤ 1 :=
      posDiscrepancy_le_of_disjoint_sub hKc.isClosed.measurableSet hKc.measure_lt_top.ne one_pos
        hKdisj
    let D : Set ℝ := K - K
    have hDc : IsCompact D := isCompact_sub hKc hKc
    have hD_bound : 4 * volume.real K - 2 ≤ volume.real D := by
      linarith [four_mul_volume_real_sub_two_mul_posDiscrepancy_le_sub_of_isCompact hKc]
    have hD_sub : D ⊆ Icc (-(u - 1)) (u - 1) := by
      rintro z ⟨x, hxK, y, hyK, rfl⟩
      exact ⟨by linarith [(hK_Icc hxK).1, (hK_Icc hyK).2],
        by linarith [(hK_Icc hxK).2, (hK_Icc hyK).1]⟩
    have hD_symm : -D = D := by
      ext z
      simp only [Set.mem_neg, D, Set.mem_sub]
      exact ⟨fun ⟨x, hxK, y, hyK, h⟩ ↦ ⟨y, hyK, x, hxK, by linarith⟩,
        fun ⟨x, hxK, y, hyK, h⟩ ↦ ⟨y, hyK, x, hxK, by linarith⟩⟩
    have hD_pos_eq : D ∩ Ici 0 = D ∩ Icc 0 (u - 1) := by
      ext z
      exact ⟨fun ⟨hzD, hz0⟩ ↦ ⟨hzD, hz0, (hD_sub hzD).2⟩,
        fun ⟨hzD, hz0, _⟩ ↦ ⟨hzD, hz0⟩⟩
    have hD_neg_eq : -(D \ Ici 0) = D ∩ Ioc 0 (u - 1) := by
      ext z
      simp only [Set.mem_neg, Set.mem_sdiff, Set.mem_Ici, not_le, Set.mem_inter_iff, Set.mem_Ioc]
      constructor
      · rintro ⟨hz_neg, hz_lt⟩
        have hzD : z ∈ D := hD_symm ▸ Set.mem_neg.mpr hz_neg
        exact ⟨hzD, by linarith, (hD_sub hzD).2⟩
      · rintro ⟨hzD, hz0, _⟩
        have hnzD : -z ∈ D := hD_symm ▸ Set.mem_neg.mpr (by simpa using hzD)
        exact ⟨hnzD, by linarith⟩
    have hD_half : volume.real D = 2 * volume.real (D ∩ Icc 0 (u - 1)) := by
      have hsp :=
        measureReal_inter_add_sdiff (μ := volume) (s := D) (t := Ici 0) measurableSet_Ici
          hDc.measure_lt_top.ne
      have hv_neg : volume.real (D \ Ici 0) = volume.real (D ∩ Icc 0 (u - 1)) := by
        rw [← volume_real_neg_eq, hD_neg_eq, measureReal_def, volume_inter_Ioc_eq_Icc,
          ← measureReal_def]
      rw [hD_pos_eq, hv_neg] at hsp
      linarith
    have hdisj_DA : Disjoint (D ∩ Icc 0 (u - 1)) (A ∩ Icc 0 (u - 1)) := by
      rw [Set.disjoint_left]
      rintro z ⟨⟨x, hxK, y, hyK, hxyz⟩, _⟩ ⟨hzA, _⟩
      have hyz : y + z = x := by linarith
      exact hAsf (hKA hyK) hzA (hyz ▸ hKA hxK)
    have hDA_sub : (D ∩ Icc 0 (u - 1)) ∪ (A ∩ Icc 0 (u - 1)) ⊆ Icc 0 (u - 1) :=
      union_subset inter_subset_right inter_subset_right
    have hI_fin : volume (Icc 0 (u - 1)) ≠ ⊤ := by simp
    have hDA_vol := measureReal_mono hDA_sub hI_fin
    rw [measureReal_union hdisj_DA (hAm.inter measurableSet_Icc)
      (ne_top_of_le_ne_top hI_fin (measure_mono inter_subset_right))
      (ne_top_of_le_ne_top hI_fin (measure_mono inter_subset_right)),
      Real.volume_real_Icc_of_le (by linarith), sub_zero] at hDA_vol
    rw [cumMeasure_def A (u - 1), hcum_u]
    linarith

/-! ### Off-diagonal unequal-discrepancy sumset corollary -/

/-- For finite unions of closed intervals `A, B ⊆ ℝ` with `B` nonempty and `d(B) ≤ d(A)`,
$|A + B| \ge \left(1 + \frac{d(B)}{d(A)}\right) |A| + 2|B| - 2 d(B)$. -/
theorem volume_real_add_ge_of_posDiscrepancy_ge {A B : Set ℝ}
    (hA : IsFiniteClosedIntervalUnion A) (hB : IsFiniteClosedIntervalUnion B)
    (hBn : B.Nonempty) (hd : posDiscrepancy B ≤ posDiscrepancy A) :
    (1 + posDiscrepancy B / posDiscrepancy A) * volume.real A + 2 * volume.real B -
      2 * posDiscrepancy B ≤ volume.real (A + B) := by
  have hABfin : volume (A + B) ≠ ⊤ := (hA.isCompact.add hB.isCompact).measure_lt_top.ne
  rcases eq_or_lt_of_le (posDiscrepancy_nonneg hB.volume_ne_top) with hdB0 | hdB_pos
  · rw [← hdB0, zero_div, add_zero, one_mul,
      volume_eq_zero_of_posDiscrepancy_eq_zero hB hdB0.symm]
    obtain ⟨b₀, hb₀⟩ := hBn
    have hsub : b₀ +ᵥ A ⊆ A + B := by
      rintro z ⟨a, haA, rfl⟩
      exact Set.mem_add.mpr ⟨a, haA, b₀, hb₀, add_comm a b₀⟩
    have hm := measureReal_mono hsub hABfin
    rw [measureReal_def (s := b₀ +ᵥ A), measure_vadd, ← measureReal_def] at hm
    linarith
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨A', hA'sub, hA'u, hA'ne, hdA', hA'vol⟩ :=
      exists_thinning_posDiscrepancy_eq hA hdB_pos hd hε
    have hoff := volume_real_add_ge_of_posDiscrepancy_eq hA'u hB hA'ne hBn hdA'
    have hm := measureReal_mono (add_subset_add_right hA'sub) hABfin
    linarith

/-- Positive-discrepancy variant of Corollary `different discrepancies` where `0 < d(B)`
automatically ensures `B` is nonempty. -/
theorem volume_real_add_ge_of_posDiscrepancy_ge_of_pos {A B : Set ℝ}
    (hA : IsFiniteClosedIntervalUnion A) (hB : IsFiniteClosedIntervalUnion B)
    (hdB : 0 < posDiscrepancy B) (hd : posDiscrepancy B ≤ posDiscrepancy A) :
    (1 + posDiscrepancy B / posDiscrepancy A) * volume.real A + 2 * volume.real B -
      2 * posDiscrepancy B ≤ volume.real (A + B) := by
  have hBn : B.Nonempty := by
    by_contra hem
    rw [Set.not_nonempty_iff_eq_empty.mp hem, posDiscrepancy_empty] at hdB
    exact hdB.false
  exact volume_real_add_ge_of_posDiscrepancy_ge hA hB hBn hd

/-- Difference-set counterpart of Corollary `different discrepancies`: for finite unions of closed
intervals `A, B ⊆ ℝ` with `B` nonempty and `d(B) ≤ d(A)`,
$|A - B| \ge \left(1 + \frac{d(B)}{d(A)}\right) |A| + 2|B| - 2 d(B)$. -/
theorem volume_real_sub_ge_of_posDiscrepancy_ge {A B : Set ℝ}
    (hA : IsFiniteClosedIntervalUnion A) (hB : IsFiniteClosedIntervalUnion B)
    (hBn : B.Nonempty) (hd : posDiscrepancy B ≤ posDiscrepancy A) :
    (1 + posDiscrepancy B / posDiscrepancy A) * volume.real A + 2 * volume.real B -
      2 * posDiscrepancy B ≤ volume.real (A - B) := by
  have h := volume_real_add_ge_of_posDiscrepancy_ge hA hB.neg hBn.neg
    (by simpa [posDiscrepancy_neg] using hd)
  simpa [posDiscrepancy_neg, volume_real_neg_eq, ← sub_eq_add_neg] using h

/-! ### Small-doubling convex-hull stability via integer-translate amplification -/

private lemma convexHull_eq_Icc_of_isCompact {A : Set ℝ} (hAc : IsCompact A)
    (hAn : A.Nonempty) : convexHull ℝ A = Icc (sInf A) (sSup A) := by
  refine Subset.antisymm ?_ ?_
  · exact convexHull_min
      (fun x hx ↦ ⟨csInf_le hAc.bddBelow hx, le_csSup hAc.bddAbove hx⟩)
      (convex_Icc _ _)
  · intro x ⟨hax, hxb⟩
    have ha_mem : sInf A ∈ convexHull ℝ A := subset_convexHull ℝ A (hAc.sInf_mem hAn)
    have hb_mem : sSup A ∈ convexHull ℝ A := subset_convexHull ℝ A (hAc.sSup_mem hAn)
    rcases eq_or_lt_of_le (hax.trans hxb) with hab_eq | hab_lt
    · have hxa : x = sInf A := le_antisymm (hxb.trans_eq hab_eq.symm) hax
      exact hxa ▸ ha_mem
    · let t₁ : ℝ := (sSup A - x) / (sSup A - sInf A)
      let t₂ : ℝ := (x - sInf A) / (sSup A - sInf A)
      have hlen : 0 < sSup A - sInf A := sub_pos.mpr hab_lt
      have ht₁ : 0 ≤ t₁ := div_nonneg (sub_nonneg.mpr hxb) hlen.le
      have ht₂ : 0 ≤ t₂ := div_nonneg (sub_nonneg.mpr hax) hlen.le
      have htsum : t₁ + t₂ = 1 := by
        dsimp only [t₁, t₂]
        field_simp [hlen.ne']
        ring
      have hx_eq : t₁ • sInf A + t₂ • sSup A = x := by
        dsimp only [t₁, t₂]
        simp only [smul_eq_mul]
        field_simp [hlen.ne']
        ring
      exact hx_eq ▸ (convex_convexHull ℝ A) ha_mem hb_mem ht₁ ht₂ htsum

private lemma min_one_sub_le_volume_real_add_sub_two_unit {K : Set ℝ} (hKc : IsCompact K)
    (hKsub : K ⊆ Icc 0 1) (h0 : (0 : ℝ) ∈ K) (h1 : (1 : ℝ) ∈ K) :
    min (1 - volume.real K) (volume.real K) ≤ volume.real (K + K) - 2 * volume.real K := by
  let X : ℝ := 6 * volume.real K - 2 * max (2 * volume.real K - 1) 0 - 2 * volume.real (K + K)
  let M : ℝ := 4 + 2 * volume.real K - volume.real (K + K)
  have hlin_n : ∀ n : ℕ, 1 ≤ n → (n : ℝ) * X ≤ M := fun n hn ↦ by
    have hAn_c := isCompact_amplifiedSet hKc n
    have hmain := four_mul_volume_real_sub_two_mul_posDiscrepancy_le_add_of_isCompact hAn_c
    have hv := volume_real_amplifiedSet hKc hKsub n
    have hd := posDiscrepancy_amplifiedSet_le hKc hKsub n
    have hadd := volume_real_amplifiedSet_add_le hKc h0 h1 hn
    dsimp only [X, M]
    linarith
  have hX_nonpos : X ≤ 0 := by
    by_contra hX_pos
    rw [not_le] at hX_pos
    obtain ⟨n, hn_gt⟩ := exists_nat_gt (max (M / X) 1)
    have hn1 : 1 ≤ n := by
      have : (1 : ℝ) < (n : ℝ) := (le_max_right _ _).trans_lt hn_gt
      exact_mod_cast this.le
    have hM_lt : M < (n : ℝ) * X :=
      (div_lt_iff₀ hX_pos).mp ((le_max_left _ _).trans_lt hn_gt)
    linarith [hlin_n n hn1]
  have hmin_eq : min (1 - volume.real K) (volume.real K) =
      volume.real K - max (2 * volume.real K - 1) 0 := by
    rcases le_total (2 * volume.real K - 1) 0 with hle | hge
    · rw [max_eq_right hle, sub_zero, min_eq_right (by linarith)]
    · rw [max_eq_left hge, min_eq_left (by linarith)]
      ring
  rw [hmin_eq]
  dsimp only [X] at hX_nonpos
  linarith

/-- Symmetric stability for the one-dimensional Brunn–Minkowski inequality: for any compact
subset `A ⊆ ℝ`, $\min(|\mathrm{co}(A) \setminus A|, |A|) \le |A + A| - 2|A|$. -/
theorem min_convexHull_sdiff_le_volume_real_add_sub_two {A : Set ℝ} (hAc : IsCompact A) :
    min (volume.real (convexHull ℝ A \ A)) (volume.real A) ≤
      volume.real (A + A) - 2 * volume.real A := by
  by_cases hAn : A.Nonempty
  · have hco := convexHull_eq_Icc_of_isCompact hAc hAn
    let a : ℝ := sInf A
    let b : ℝ := sSup A
    have haA : a ∈ A := hAc.sInf_mem hAn
    have hbA : b ∈ A := hAc.sSup_mem hAn
    have hab : a ≤ b := csInf_le hAc.bddBelow hbA
    rcases eq_or_lt_of_le hab with hab_eq | hab_lt
    · have hA_sub_pt : A ⊆ {a} := fun x hx ↦
        Set.mem_singleton_iff.mpr (le_antisymm ((le_csSup hAc.bddAbove hx).trans_eq hab_eq.symm)
          (csInf_le hAc.bddBelow hx))
      have hA_zero : volume.real A = 0 := by
        have h0 : volume A = 0 := measure_mono_null hA_sub_pt (measure_singleton a)
        simp [measureReal_def, h0]
      have hsdiff_zero : volume.real (convexHull ℝ A \ A) = 0 := by
        rw [hco, show sInf A = a from rfl, show sSup A = b from rfl, ← hab_eq, Icc_self]
        have h0 : volume ({a} \ A) = 0 := measure_mono_null sdiff_subset (measure_singleton a)
        simp [measureReal_def, h0]
      rw [hA_zero, hsdiff_zero, min_self]
      linarith [measureReal_nonneg (μ := volume) (s := A + A)]
    · let L : ℝ := b - a
      have hL : 0 < L := sub_pos.mpr hab_lt
      let K : Set ℝ := L⁻¹ • ((-a) +ᵥ A)
      have hKc : IsCompact K := by
        have heq : K = (fun x : ℝ ↦ L⁻¹ * x) '' ((-a) +ᵥ A) := by
          ext y; simp [K, Set.mem_smul_set]
        rw [heq]
        exact (hAc.vadd (-a)).image (continuous_const.mul continuous_id)
      have hKsub : K ⊆ Icc 0 1 := by
        rintro y ⟨w, ⟨x, hxA, rfl⟩, rfl⟩
        simp only [vadd_eq_add, smul_eq_mul]
        have hax : a ≤ x := csInf_le hAc.bddBelow hxA
        have hxb : x ≤ b := le_csSup hAc.bddAbove hxA
        refine ⟨mul_nonneg (inv_nonneg.mpr hL.le) (by linarith), ?_⟩
        rw [inv_mul_le_iff₀ hL]
        dsimp only [L]
        linarith
      have h0K : (0 : ℝ) ∈ K := ⟨0, ⟨a, haA, neg_add_cancel a⟩, smul_zero L⁻¹⟩
      have h1K : (1 : ℝ) ∈ K :=
        ⟨L, ⟨b, hbA, by dsimp only [L]; simp [vadd_eq_add]; ring⟩, inv_mul_cancel₀ hL.ne'⟩
      have hK_vol : volume.real K = L⁻¹ * volume.real A := by
        dsimp only [K]
        rw [measureReal_def, Measure.addHaar_smul_of_nonneg volume (inv_nonneg.mpr hL.le),
          measure_vadd, ENNReal.toReal_mul]
        simp [inv_nonneg.mpr hL.le, ← measureReal_def]
      have hKK_eq : K + K = L⁻¹ • ((-2 * a) +ᵥ (A + A)) := by
        ext y
        simp only [K, Set.mem_add, Set.mem_smul_set, Set.mem_vadd_set, vadd_eq_add, smul_eq_mul]
        constructor
        · rintro ⟨_, ⟨_, ⟨x₁, hx₁, rfl⟩, rfl⟩, _, ⟨_, ⟨x₂, hx₂, rfl⟩, rfl⟩, rfl⟩
          exact ⟨-2 * a + (x₁ + x₂), ⟨x₁ + x₂, ⟨x₁, hx₁, x₂, hx₂, rfl⟩, rfl⟩, by ring⟩
        · rintro ⟨_, ⟨z, ⟨x₁, hx₁, x₂, hx₂, rfl⟩, rfl⟩, rfl⟩
          refine ⟨L⁻¹ * (-a + x₁), ⟨-a + x₁, ⟨x₁, hx₁, rfl⟩, rfl⟩,
            L⁻¹ * (-a + x₂), ⟨-a + x₂, ⟨x₂, hx₂, rfl⟩, rfl⟩, ?_⟩
          ring
      have hKK_vol : volume.real (K + K) = L⁻¹ * volume.real (A + A) := by
        rw [hKK_eq, measureReal_def, Measure.addHaar_smul_of_nonneg volume (inv_nonneg.mpr hL.le),
          measure_vadd, ENNReal.toReal_mul]
        simp [inv_nonneg.mpr hL.le, ← measureReal_def]
      have hunit := min_one_sub_le_volume_real_add_sub_two_unit hKc hKsub h0K h1K
      rw [hK_vol, hKK_vol] at hunit
      have hmul := mul_le_mul_of_nonneg_left hunit hL.le
      rw [mul_min_of_nonneg _ _ hL.le] at hmul
      have h1 : L * (1 - L⁻¹ * volume.real A) = L - volume.real A := by
        field_simp [hL.ne']
      have h2 : L * (L⁻¹ * volume.real A) = volume.real A := mul_inv_cancel_left₀ hL.ne' _
      have h3 : L * (L⁻¹ * volume.real (A + A) - 2 * (L⁻¹ * volume.real A)) =
          volume.real (A + A) - 2 * volume.real A := by
        field_simp [hL.ne']
      rw [h1, h2, h3] at hmul
      have hsdiff_eq : volume.real (convexHull ℝ A \ A) = L - volume.real A := by
        rw [hco]
        have hsub : A ⊆ Icc a b := fun x hx ↦
          ⟨csInf_le hAc.bddBelow hx, le_csSup hAc.bddAbove hx⟩
        have hsp := measureReal_inter_add_sdiff (μ := volume) (s := Icc a b) (t := A)
          hAc.isClosed.measurableSet (by simp)
        rw [inter_eq_right.mpr hsub, Real.volume_real_Icc_of_le hab] at hsp
        dsimp only [a, b, L] at hsp ⊢
        linarith
      rwa [hsdiff_eq]
  · rw [Set.not_nonempty_iff_eq_empty.mp hAn]
    simp

/-- Diameter consequence in the doubling `< 3` regime: if `A ⊆ ℝ` is compact with `0 < |A|` and
$|A + A| \le C |A|$ for some `C < 3`, then $\sup A - \inf A \le (C - 1) |A|$. -/
theorem sSup_sub_sInf_le_of_volume_real_add_le_of_lt_three {A : Set ℝ} (hAc : IsCompact A)
    (hApos : 0 < volume.real A) {C : ℝ} (hC : C < 3)
    (hadd : volume.real (A + A) ≤ C * volume.real A) :
    sSup A - sInf A ≤ (C - 1) * volume.real A := by
  have hAn : A.Nonempty := by
    by_contra hem
    rw [Set.not_nonempty_iff_eq_empty.mp hem] at hApos
    simp at hApos
  have hstab := min_convexHull_sdiff_le_volume_real_add_sub_two hAc
  have hmin_lt : min (volume.real (convexHull ℝ A \ A)) (volume.real A) < volume.real A := by
    have : volume.real (A + A) - 2 * volume.real A < volume.real A := by nlinarith
    exact hstab.trans_lt this
  have hsdiff_le : volume.real (convexHull ℝ A \ A) ≤ volume.real A := by
    by_contra hgt
    rw [min_eq_right (not_le.mp hgt).le] at hmin_lt
    exact hmin_lt.false
  rw [min_eq_left hsdiff_le] at hstab
  have hco := convexHull_eq_Icc_of_isCompact hAc hAn
  have hab : sInf A ≤ sSup A := csInf_le hAc.bddBelow (hAc.sSup_mem hAn)
  have hsub : A ⊆ Icc (sInf A) (sSup A) := fun x hx ↦
    ⟨csInf_le hAc.bddBelow hx, le_csSup hAc.bddAbove hx⟩
  have hsp := measureReal_inter_add_sdiff (μ := volume) (s := Icc (sInf A) (sSup A)) (t := A)
    hAc.isClosed.measurableSet (by simp)
  rw [inter_eq_right.mpr hsub, Real.volume_real_Icc_of_le hab, ← hco] at hsp
  linarith

/-- Boundary equality case `C = 2`: if `A ⊆ ℝ` is compact with `0 < |A|` and
$|A + A| \le 2 |A|$, then `A ⊆ [inf A, sup A]` and `[inf A, sup A] \ A` has measure zero. -/
theorem eq_Icc_sInf_sSup_of_volume_real_add_le_two_mul {A : Set ℝ} (hAc : IsCompact A)
    (hApos : 0 < volume.real A) (hadd : volume.real (A + A) ≤ 2 * volume.real A) :
    A ⊆ Icc (sInf A) (sSup A) ∧ volume.real (Icc (sInf A) (sSup A) \ A) = 0 := by
  have hAn : A.Nonempty := by
    by_contra hem
    rw [Set.not_nonempty_iff_eq_empty.mp hem] at hApos
    simp at hApos
  have hsub : A ⊆ Icc (sInf A) (sSup A) := fun x hx ↦
    ⟨csInf_le hAc.bddBelow hx, le_csSup hAc.bddAbove hx⟩
  refine ⟨hsub, ?_⟩
  have hstab := min_convexHull_sdiff_le_volume_real_add_sub_two hAc
  have hmin_le : min (volume.real (convexHull ℝ A \ A)) (volume.real A) ≤ 0 := by linarith
  have hsdiff_le : volume.real (convexHull ℝ A \ A) ≤ 0 := by
    by_contra hgt
    rw [not_le] at hgt
    have : 0 < min (volume.real (convexHull ℝ A \ A)) (volume.real A) := lt_min hgt hApos
    linarith
  rw [convexHull_eq_Icc_of_isCompact hAc hAn] at hsdiff_le
  exact le_antisymm hsdiff_le measureReal_nonneg

end Papers.arxiv_2607_06073
