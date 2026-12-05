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

public import FormalConjecturesProofs.Green3FGY.MaximizingInterval

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Order.Compact
import FormalConjecturesProofs.Green3FGY.BrunnMinkowskiReal

/-!
# Gap Around `x`, Half-Discrepancy Lower Bound, and Range Reduction to `3 < y < 3 + s`

Establishes that the left endpoint `a` of a discrepancy-maximizing interval `[a, b] ⊆ [0, x + 1]`
satisfies `2 < a`, derives difference-set and sumset slack inequalities forcing
`x - 1 - a < lastBefore A (x - a)`, proves that `A` misses `[lastBefore A (x - a) + b - 1, x]`
and has a gap `[lastBefore A x, firstAfter A x]` of length at least `1` around `x`, deduces
`1 / 2 < posDiscrepancy (A ∩ [0, x + 1])`, shows `(A ∩ [a - 2, a - 1]).Nonempty`, bounds the
sumset gap slack from below via `a + m_A^-(c)`, and reduces the range of `y = x + 1 - a` to
`3 < x + 1 - a < 3 + (b - a)`, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_06073.two_lt_left_endpoint`.
* `Papers.arxiv_2607_06073.sumsetGapSlack`,
  `Papers.arxiv_2607_06073.diff_eq_sub_one`,
  `Papers.arxiv_2607_06073.alt_diff_eq`,
  `Papers.arxiv_2607_06073.sumsetGapSlack_nonneg`,
  `Papers.arxiv_2607_06073.five_quarters_mul_add_half_slack_lt`,
  `Papers.arxiv_2607_06073.sub_two_lt_lastBefore`.
* `Papers.arxiv_2607_06073.Icc_subset_and_disjoint_lastBefore_add_right_sub_one`,
  `Papers.arxiv_2607_06073.one_le_firstAfter_x_sub_lastBefore_x`,
  `Papers.arxiv_2607_06073.one_half_lt_posDiscrepancy_inter`.
* `Papers.arxiv_2607_06073.one_sub_add_slack_lt_cumMeasure_a_sub`,
  `Papers.arxiv_2607_06073.nonempty_inter_Icc_sub_two_sub_one`,
  `Papers.arxiv_2607_06073.prevBlockReach`,
  `Papers.arxiv_2607_06073.cumMeasure_a_sub_le_one_sub`,
  `Papers.arxiv_2607_06073.inter_sub_two_mul_le_sumsetGapSlack`,
  `Papers.arxiv_2607_06073.sub_lt_four_sub_prevBlockReach_add`,
  `Papers.arxiv_2607_06073.sub_lt_three_add_length`.

## Source correspondence

`product_set_arxiv.tex` (`arXiv:2607.06073`):
* Subsection 4.7, Lemma $a > 2$ (`lines 1491–1534`): `two_lt_left_endpoint`.
* Equations `\eqref{diff eq}`, `\eqref{alt diff eq}`, `\eqref{direct disc eq}`, and $u > y - 2$
  (`lines 1535–1632`): `sumsetGapSlack`, `diff_eq_sub_one`, `alt_diff_eq`,
  `sumsetGapSlack_nonneg`, `five_quarters_mul_add_half_slack_lt`,
  `five_quarters_mul_lt_cumMeasure_sub`, `sub_two_lt_lastBefore`.
* Lemma `[u + b - 1, x]` gap (`lines 1634–1702`):
  `Icc_subset_and_disjoint_lastBefore_add_right_sub_one`.
* Gap endpoints $u', v'$ around $x$ and Lemma $v' \ge u' + 1$ (`lines 1703–1845`):
  `lastBefore_x_mem`, `sub_one_le_lastBefore_x`,
  `lastBefore_x_lt_lastBefore_add_right_sub_one`, `lastBefore_x_lt`, `firstAfter_x_mem`,
  `lt_firstAfter_x`, `firstAfter_x_le_add_one`, `disjoint_Ioo_lastBefore_firstAfter_x`,
  `cumMeasure_eq_lastBefore_x_of_mem_Icc`, `cumMeasure_eq_lastBefore_x`,
  `cumMeasure_firstAfter_x_eq_lastBefore_x`, `one_le_firstAfter_x_sub_lastBefore_x`.
* Corollary `\label{rough t bound}` ($t > 1/2$, `lines 1848–1886`):
  `one_half_lt_posDiscrepancy_inter`.
* Subsection 4.8, Equations `\eqref{three Fxminus estimate}`, `\eqref{x interval mass estimate}`,
  and `\eqref{boost and interval around a}` (`lines 1890–2015`):
  `three_mul_cumMeasure_x_sub_one_le`, `cumMeasure_add_one_sub_cumMeasure_sub_one_le`,
  `one_sub_add_slack_lt_cumMeasure_a_sub`.
* Lemma $A \cap [a - 2, a - 1] \neq \varnothing$, parameter $w$, and `\eqref{w ineq}`
  (`lines 2018–2090`): `nonempty_inter_Icc_sub_two_sub_one`, `prevBlockReach`,
  `prevBlockReach_nonneg`, `prevBlockReach_le_one`, `sub_two_add_prevBlockReach_mem`,
  `cumMeasure_sub_one_eq_sub_two_add_prevBlockReach`, `cumMeasure_a_sub_le_one_sub`.
* Lemma `\label{c lem}` (`lines 2098–2177`): `inter_sub_two_mul_le_sumsetGapSlack`.
* Lemma $y < 4 - w + s$ (`lines 2180–2257`): `sub_lt_four_sub_prevBlockReach_add`.
* Lemma $y < 3 + s$ (`lines 2259–2332`): `sub_lt_three_add_length`.
-/

public section

open MeasureTheory Set
open scoped ENNReal Pointwise

namespace Papers.arxiv_2607_06073

private lemma volume_neg_eq_self (S : Set ℝ) : volume (-S) = volume S := by
  have h : -S = (-1 : ℝ) • S := by ext y; simp
  rw [h, Measure.addHaar_smul]
  simp

private lemma volume_real_image_sub (z₀ : ℝ) (S : Set ℝ) :
    volume.real ((fun r ↦ z₀ - r) '' S) = volume.real S := by
  have heq : (fun r ↦ z₀ - r) '' S = z₀ +ᵥ (-S) := by
    ext y
    simp only [mem_image, mem_vadd_set, mem_neg, vadd_eq_add]
    exact ⟨fun ⟨r, hr, hry⟩ ↦ ⟨-r, by simpa using hr, by linarith⟩,
      fun ⟨u, hu, huy⟩ ↦ ⟨-u, by simpa using hu, by linarith⟩⟩
  rw [measureReal_def, heq, measure_vadd, volume_neg_eq_self, ← measureReal_def]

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

/-! ### Sumset gap slack and preceding-block reach definitions -/

/-- Sumset gap slack $g = (x - 2 - a) - (2 f_A(x - 1 - a) + (f_A(x - 1) - f_A(a + 1)))$
measuring the deficit from full packing of $(A + A) \cup A$ inside $[a + 1, x - 1]$. -/
noncomputable def sumsetGapSlack (A : Set ℝ) (x a : ℝ) : ℝ :=
  (x - 2 - a) - (2 * cumMeasure A (x - 1 - a) + (cumMeasure A (x - 1) - cumMeasure A (a + 1)))

lemma sumsetGapSlack_def (A : Set ℝ) (x a : ℝ) :
    sumsetGapSlack A x a =
      (x - 2 - a) -
        (2 * cumMeasure A (x - 1 - a) + (cumMeasure A (x - 1) - cumMeasure A (a + 1))) := by
  rfl

/-- Reach $w = \sup(A \cap [a - 2, a - 1]) - (a - 2)$ of `A` into the interval `[a - 2, a - 1]`
preceding the maximizing interval. -/
noncomputable def prevBlockReach (A : Set ℝ) (a : ℝ) : ℝ :=
  sSup (A ∩ Icc (a - 2) (a - 1)) - (a - 2)

lemma prevBlockReach_def (A : Set ℝ) (a : ℝ) :
    prevBlockReach A a = sSup (A ∩ Icc (a - 2) (a - 1)) - (a - 2) := by
  rfl

section

variable {A : Set ℝ} {x ε a b : ℝ}

/-! ### Left-endpoint lower bound `2 < a`, difference/sumset bounds, and `u > y - 2` -/

/-- The left endpoint `a` of the discrepancy-maximizing interval satisfies `2 < a`. -/
theorem two_lt_left_endpoint (hA : IsFiniteClosedIntervalUnion A) (hAsf : Set.IsSumFree A)
    (hmin : IsLeast A 1) (hx1 : 1 ≤ x) (hε : 0 < ε)
    (hH : ∀ w ∈ Icc (x - ε) (x + ε),
      w < cumMeasure A (w - 1) + cumMeasure A w + cumMeasure A (w + 1))
    (hsub : Icc (x - 1 - ε) (x - 1 + ε) ∪ Icc (x + 1 - ε) (x + 1 + ε) ⊆ A)
    (haA : a ∈ A) (hbA : b ∈ A) (hab : a ≤ b) (hIsub : Icc a b ⊆ Icc 0 (x + 1))
    (hmax : intervalDiscrepancy A a b = posDiscrepancy (A ∩ Icc 0 (x + 1))) :
    2 < a := by
  by_contra ha2
  rw [not_lt] at ha2
  have ha1 := one_le_left_endpoint hmin haA
  have hy3 := three_lt_add_one_sub hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub hmax
  have hb_xm1 := right_endpoint_lt_sub_one hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub hmax
  rcases firstAfter_le_left_endpoint_or_right_endpoint_le_lastBefore
      hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub hmax with hva | _
  · have hv_gt := sub_lt_firstAfter_sub hA hAsf hmin hx1 hε hH hsub haA hab hmax
    linarith
  · have hy0 : leftEndDiscrepancy A (x + 1 - a) = 0 :=
      leftEndDiscrepancy_eq_zero_of_mem hA hAsf (by linarith) (by linarith) hab hIsub hmax
        (Or.inl (by rw [show a + (x + 1 - a) = x + 1 by ring]; exact add_one_mem hε hsub))
    have hsum := two_mul_cumMeasure_sub_le_sum_inter_of_eq_zero hA hab hIsub hmax
      (by linarith : 0 ≤ a) (by linarith : a ≤ x + 1 - a) (by linarith : x + 1 - a ≤ x + 1) hy0
    rw [show a + a = 2 * a by ring, show a + (x + 1 - a) = x + 1 by ring] at hsum
    have hsf_sum := volume_real_sum_inter_add_inter_le hA.isCompact hAsf
      (by linarith : 2 * a ≤ x + 1)
    rw [← cumMeasure_sub_eq_volume_real_inter_Icc A (by linarith : 0 ≤ 2 * a)
      (by linarith : 2 * a ≤ x + 1)] at hsf_sum
    have hrefl := volume_real_inter_Icc_le_sdiff_sub_of_isSumFree hAsf (add_one_mem hε hsub) 1 a
    rw [← cumMeasure_eq_volume_real_inter_Icc_of_forall_ge zero_le_one (fun w hw ↦ hmin.2 hw) ha1,
      show (x + 1) - 1 = x by ring] at hrefl
    have hsplit_yx := measureReal_inter_add_sdiff (μ := volume) (s := Icc (x + 1 - a) x) (t := A)
      hA.measurableSet (by simp)
    rw [inter_comm, Real.volume_real_Icc_of_le (by linarith : x + 1 - a ≤ x),
      ← cumMeasure_sub_eq_volume_real_inter_Icc A (by linarith : 0 ≤ x + 1 - a)
        (by linarith : x + 1 - a ≤ x)] at hsplit_yx
    have hfxm1_le : cumMeasure A (x - 1) ≤ cumMeasure A (x + 1 - a) :=
      cumMeasure_mono A (by linarith)
    have h2a_le := volume_real_inter_Icc_le_one_of_isSumFree hA.measurableSet hAsf hmin.1
      (a := a) (b := 2 * a) (by linarith)
    rw [← cumMeasure_sub_eq_volume_real_inter_Icc A (by linarith : 0 ≤ a)
      (by linarith : a ≤ 2 * a)] at h2a_le
    have hb_le : b ≤ x + 1 := (hIsub ⟨hab, le_rfl⟩).2
    have hdisc_1b := intervalDiscrepancy_le_posDiscrepancy_inter (A := A) (p := 1) (q := b)
      (R := x + 1) zero_le_one (by linarith) hb_le
    rw [← hmax, intervalDiscrepancy_add A ha1 hab] at hdisc_1b
    have hdisc_1a : intervalDiscrepancy A 1 a ≤ 0 := by linarith
    rw [intervalDiscrepancy_def,
      ← cumMeasure_eq_volume_real_inter_Icc_of_forall_ge zero_le_one (fun w hw ↦ hmin.2 hw) ha1]
      at hdisc_1a
    have htrip := lt_triple_cumMeasure hε hH
    linarith

/-- Difference-set bound `2 (f(x - 1) - f(x + 1 - a)) + f(a - 2) ≤ a - 2 + t` on
`[x + 1 - a, x - 1]`. -/
theorem diff_eq_sub_one (hA : IsFiniteClosedIntervalUnion A) (hAsf : Set.IsSumFree A)
    (hmin : IsLeast A 1) (hx1 : 1 ≤ x) (hε : 0 < ε)
    (hH : ∀ w ∈ Icc (x - ε) (x + ε),
      w < cumMeasure A (w - 1) + cumMeasure A w + cumMeasure A (w + 1))
    (hsub : Icc (x - 1 - ε) (x - 1 + ε) ∪ Icc (x + 1 - ε) (x + 1 + ε) ⊆ A)
    (haA : a ∈ A) (hbA : b ∈ A) (hab : a ≤ b) (hIsub : Icc a b ⊆ Icc 0 (x + 1))
    (hmax : intervalDiscrepancy A a b = posDiscrepancy (A ∩ Icc 0 (x + 1))) :
    2 * (cumMeasure A (x - 1) - cumMeasure A (x + 1 - a)) + cumMeasure A (a - 2) ≤
      a - 2 + posDiscrepancy (A ∩ Icc 0 (x + 1)) := by
  have ha2 := two_lt_left_endpoint hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub hmax
  have hy3 := three_lt_add_one_sub hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub hmax
  have hoff := two_mul_volume_real_inter_sub_posDiscrepancy_le_diff_inter hA (x := x)
    (p := x + 1 - a) (q := x - 1) (by linarith) (by linarith)
  rw [show (x - 1) - (x + 1 - a) = a - 2 by ring,
    ← cumMeasure_sub_eq_volume_real_inter_Icc A (by linarith : 0 ≤ x + 1 - a)
      (by linarith : x + 1 - a ≤ x - 1)] at hoff
  have hsf := volume_real_diff_inter_add_inter_le hA.isCompact hAsf (by linarith : 0 ≤ a - 2)
  rw [← cumMeasure_def A (a - 2)] at hsf
  linarith

/-- Difference-set bound `2 (f(x + 1) - f(x + 1 - a)) + f(a) ≤ a + t` on
`[x + 1 - a, x + 1]`. -/
theorem alt_diff_eq (hA : IsFiniteClosedIntervalUnion A) (hAsf : Set.IsSumFree A)
    (hab : a ≤ b) (hIsub : Icc a b ⊆ Icc 0 (x + 1)) :
    2 * (cumMeasure A (x + 1) - cumMeasure A (x + 1 - a)) + cumMeasure A a ≤
      a + posDiscrepancy (A ∩ Icc 0 (x + 1)) := by
  have ha_bounds := hIsub ⟨le_rfl, hab⟩
  have hoff := two_mul_volume_real_inter_sub_posDiscrepancy_le_diff_inter hA (x := x)
    (p := x + 1 - a) (q := x + 1) (by linarith [ha_bounds.2]) le_rfl
  rw [show (x + 1) - (x + 1 - a) = a by ring,
    ← cumMeasure_sub_eq_volume_real_inter_Icc A (by linarith [ha_bounds.2])
      (by linarith [ha_bounds.1])] at hoff
  have hsf := volume_real_diff_inter_add_inter_le hA.isCompact hAsf
    (by linarith [ha_bounds.1] : 0 ≤ a)
  rw [← cumMeasure_def A a] at hsf
  linarith

/-- Nonnegativity `0 ≤ sumsetGapSlack A x a` of the sumset gap slack inside `[a + 1, x - 1]`. -/
theorem sumsetGapSlack_nonneg (hA : IsFiniteClosedIntervalUnion A) (hAsf : Set.IsSumFree A)
    (hmin : IsLeast A 1) (hx1 : 1 ≤ x) (hε : 0 < ε)
    (hH : ∀ w ∈ Icc (x - ε) (x + ε),
      w < cumMeasure A (w - 1) + cumMeasure A w + cumMeasure A (w + 1))
    (hsub : Icc (x - 1 - ε) (x - 1 + ε) ∪ Icc (x + 1 - ε) (x + 1 + ε) ⊆ A)
    (haA : a ∈ A) (hbA : b ∈ A) (hab : a ≤ b) (hIsub : Icc a b ⊆ Icc 0 (x + 1))
    (hmax : intervalDiscrepancy A a b = posDiscrepancy (A ∩ Icc 0 (x + 1))) :
    0 ≤ sumsetGapSlack A x a := by
  have ha1 := one_le_left_endpoint hmin haA
  have hy3 := three_lt_add_one_sub hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub hmax
  have hm0 : leftEndDiscrepancy A (x - 1 - a) = 0 :=
    leftEndDiscrepancy_eq_zero_of_mem hA hAsf (by linarith) (by linarith) hab hIsub hmax
      (Or.inl (by rw [show a + (x - 1 - a) = x - 1 by ring]; exact sub_one_mem hε hsub))
  have hsum := two_mul_volume_real_inter_le_sum_inter_of_eq_zero hA hab hIsub hmax
    zero_le_one (by linarith : x - 1 - a ≤ x + 1) hm0
  rw [← cumMeasure_eq_volume_real_inter_Icc_of_forall_ge zero_le_one (fun w hw ↦ hmin.2 hw)
      (by linarith : 1 ≤ x - 1 - a),
    show a + (x - 1 - a) = x - 1 by ring] at hsum
  have hsf := volume_real_sum_inter_add_inter_le hA.isCompact hAsf
    (by linarith : a + 1 ≤ x - 1)
  rw [← cumMeasure_sub_eq_volume_real_inter_Icc A (by linarith : 0 ≤ a + 1)
    (by linarith : a + 1 ≤ x - 1)] at hsf
  rw [sumsetGapSlack_def]
  linarith

/-- Strict lower bound `(5 / 4) (1 - t) + g / 2 < f(x + 1 - a) - f(x - 1 - a)`. -/
theorem five_quarters_mul_add_half_slack_lt (hA : IsFiniteClosedIntervalUnion A)
    (hAsf : Set.IsSumFree A) (hmin : IsLeast A 1) (hx1 : 1 ≤ x) (hε : 0 < ε)
    (hH : ∀ w ∈ Icc (x - ε) (x + ε),
      w < cumMeasure A (w - 1) + cumMeasure A w + cumMeasure A (w + 1))
    (hsub : Icc (x - 1 - ε) (x - 1 + ε) ∪ Icc (x + 1 - ε) (x + 1 + ε) ⊆ A)
    (haA : a ∈ A) (hbA : b ∈ A) (hab : a ≤ b) (hIsub : Icc a b ⊆ Icc 0 (x + 1))
    (hmax : intervalDiscrepancy A a b = posDiscrepancy (A ∩ Icc 0 (x + 1))) :
    (5 / 4) * (1 - posDiscrepancy (A ∩ Icc 0 (x + 1))) + sumsetGapSlack A x a / 2 <
      cumMeasure A (x + 1 - a) - cumMeasure A (x - 1 - a) := by
  have ha1 := one_le_left_endpoint hmin haA
  have hy3 := three_lt_add_one_sub hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub hmax
  have halt := alt_diff_eq hA hAsf hab hIsub
  have hap1 := volume_real_inter_Icc_le_half_add_posDiscrepancy_inter (A := A) (p := a)
    (q := a + 1) (R := x + 1) (by linarith) (by linarith) (by linarith)
  rw [← cumMeasure_sub_eq_volume_real_inter_Icc A (by linarith : 0 ≤ a)
    (by linarith : a ≤ a + 1)] at hap1
  have htrip := lt_triple_cumMeasure hε hH
  have hfxp1 := one_sub_posDiscrepancy_lt_cumMeasure_sub hA hAsf hmin hx1 hε hH
  rw [sumsetGapSlack_def]
  linarith

/-- Consequence `(5 / 4) (1 - t) < f(x + 1 - a) - f(x - 1 - a)` dropping the nonnegative slack. -/
theorem five_quarters_mul_lt_cumMeasure_sub (hA : IsFiniteClosedIntervalUnion A)
    (hAsf : Set.IsSumFree A) (hmin : IsLeast A 1) (hx1 : 1 ≤ x) (hε : 0 < ε)
    (hH : ∀ w ∈ Icc (x - ε) (x + ε),
      w < cumMeasure A (w - 1) + cumMeasure A w + cumMeasure A (w + 1))
    (hsub : Icc (x - 1 - ε) (x - 1 + ε) ∪ Icc (x + 1 - ε) (x + 1 + ε) ⊆ A)
    (haA : a ∈ A) (hbA : b ∈ A) (hab : a ≤ b) (hIsub : Icc a b ⊆ Icc 0 (x + 1))
    (hmax : intervalDiscrepancy A a b = posDiscrepancy (A ∩ Icc 0 (x + 1))) :
    (5 / 4) * (1 - posDiscrepancy (A ∩ Icc 0 (x + 1))) <
      cumMeasure A (x + 1 - a) - cumMeasure A (x - 1 - a) := by
  have hlt := five_quarters_mul_add_half_slack_lt hA hAsf hmin hx1 hε hH hsub haA hbA hab
    hIsub hmax
  have hg := sumsetGapSlack_nonneg hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub hmax
  linarith

/-- Strict lower bound `x - 1 - a < lastBefore A (x - a)` (`u > y - 2`). -/
theorem sub_two_lt_lastBefore (hA : IsFiniteClosedIntervalUnion A) (hAsf : Set.IsSumFree A)
    (hmin : IsLeast A 1) (hx1 : 1 ≤ x) (hε : 0 < ε)
    (hH : ∀ w ∈ Icc (x - ε) (x + ε),
      w < cumMeasure A (w - 1) + cumMeasure A w + cumMeasure A (w + 1))
    (hsub : Icc (x - 1 - ε) (x - 1 + ε) ∪ Icc (x + 1 - ε) (x + 1 + ε) ⊆ A)
    (haA : a ∈ A) (hbA : b ∈ A) (hab : a ≤ b) (hIsub : Icc a b ⊆ Icc 0 (x + 1))
    (hmax : intervalDiscrepancy A a b = posDiscrepancy (A ∩ Icc 0 (x + 1))) :
    x - 1 - a < lastBefore A (x - a) := by
  by_contra hle
  rw [not_lt] at hle
  have hv_gt := sub_lt_firstAfter_sub hA hAsf hmin hx1 hε hH hsub haA hab hmax
  have hs1 := sub_lt_one hA hAsf hmin hIsub hmax
  have ht_le := posDiscrepancy_inter_le_sub hab hmax
  have hcum_eq := cumMeasure_eq_lastBefore_of_mem_Icc hA hAsf hmin hx1 hε hH hab hIsub hmax
    (w := x - 1 - a) ⟨hle, by linarith⟩
  have hfy_fu := cumMeasure_add_one_sub_sub_lastBefore_le hA hAsf hmin hx1 hε hH hsub haA hab
    hIsub hmax
  have hgt := five_quarters_mul_lt_cumMeasure_sub hA hAsf hmin hx1 hε hH hsub haA hbA hab
    hIsub hmax
  linarith

/-! ### Empty interval `[u + b - 1, x]`, length-`1` gap around `x`, and `t > 1 / 2` -/

/-- The interval `[lastBefore A (x - a) + b - 1, x]` contains `[x + (b - a) - 1, x]` and is
disjoint from `A`. -/
theorem Icc_subset_and_disjoint_lastBefore_add_right_sub_one
    (hA : IsFiniteClosedIntervalUnion A) (hAsf : Set.IsSumFree A) (hmin : IsLeast A 1)
    (hx1 : 1 ≤ x) (hε : 0 < ε)
    (hH : ∀ w ∈ Icc (x - ε) (x + ε),
      w < cumMeasure A (w - 1) + cumMeasure A w + cumMeasure A (w + 1))
    (hsub : Icc (x - 1 - ε) (x - 1 + ε) ∪ Icc (x + 1 - ε) (x + 1 + ε) ⊆ A)
    (haA : a ∈ A) (hbA : b ∈ A) (hab : a ≤ b) (hIsub : Icc a b ⊆ Icc 0 (x + 1))
    (hmax : intervalDiscrepancy A a b = posDiscrepancy (A ∩ Icc 0 (x + 1))) :
    Icc (x + (b - a) - 1) x ⊆ Icc (lastBefore A (x - a) + b - 1) x ∧
      Disjoint A (Icc (lastBefore A (x - a) + b - 1) x) := by
  let u : ℝ := lastBefore A (x - a)
  have hu_lt : u < x - a := lastBefore_sub_lt hA hAsf hmin hx1 hε hH hab hIsub hmax
  refine ⟨Icc_subset_Icc_left (by dsimp only [u] at hu_lt; linarith), ?_⟩
  rw [Set.disjoint_left]
  intro z hzA ⟨hz1, hz2⟩
  have hu_gt : x - 1 - a < u :=
    sub_two_lt_lastBefore hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub hmax
  have hy3 := three_lt_add_one_sub hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub hmax
  have hs1 := sub_lt_one hA hAsf hmin hIsub hmax
  have ht_le := posDiscrepancy_inter_le_sub hab hmax
  let p : ℝ := min (z - b) (x - 1 - a)
  let S₁ : Set ℝ := (fun r ↦ z - r) '' (A ∩ Icc a b)
  let S₂ : Set ℝ := A ∩ Icc (x - 1 - a) u
  have hp_zb : p ≤ z - b := min_le_left _ _
  have hp_y2 : p ≤ x - 1 - a := min_le_right _ _
  have hza_p1 : z - a ≤ p + 1 := by
    dsimp only [p]
    have hmin_ge : z - a - 1 ≤ min (z - b) (x - 1 - a) := le_min (by linarith) (by linarith)
    linarith
  have hu_p1 : u ≤ p + 1 := by
    dsimp only [p, u] at *
    have hmin_ge : u - 1 ≤ min (z - b) (x - 1 - a) := le_min (by linarith) (by linarith)
    linarith
  have hS₁_sdiff := image_sub_subset_Icc_sdiff_of_isSumFree hAsf hzA a b
  have hS₁_sub : S₁ ⊆ Icc p (p + 1) :=
    fun w hw ↦ Icc_subset_Icc hp_zb hza_p1 (hS₁_sdiff hw).1
  have hS₂_sub : S₂ ⊆ Icc p (p + 1) :=
    fun w hw ↦ Icc_subset_Icc hp_y2 hu_p1 hw.2
  have hdj : Disjoint S₁ S₂ := by
    rw [Set.disjoint_left]
    exact fun w hw1 hw2 ↦ (hS₁_sdiff hw1).2 hw2.1
  have hS₂m : MeasurableSet S₂ := hA.measurableSet.inter measurableSet_Icc
  have hfin1 : volume S₁ ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp : volume (Icc p (p + 1)) ≠ ⊤) (measure_mono hS₁_sub)
  have hfin2 : volume S₂ ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp : volume (Icc p (p + 1)) ≠ ⊤) (measure_mono hS₂_sub)
  have hpack := measureReal_mono (union_subset hS₁_sub hS₂_sub)
    (by simp : volume (Icc p (p + 1)) ≠ ⊤)
  rw [measureReal_union hdj hS₂m hfin1 hfin2,
    Real.volume_real_Icc_of_le (by linarith : p ≤ p + 1)] at hpack
  have hS₁_vol : volume.real S₁ = (b - a + posDiscrepancy (A ∩ Icc 0 (x + 1))) / 2 := by
    rw [volume_real_image_sub, volume_real_inter_Icc_eq_half_add hmax]
  have hS₂_vol : volume.real S₂ = cumMeasure A u - cumMeasure A (x - 1 - a) :=
    (cumMeasure_sub_eq_volume_real_inter_Icc A (by linarith) hu_gt.le).symm
  have hfy_fu := cumMeasure_add_one_sub_sub_lastBefore_le hA hAsf hmin hx1 hε hH hsub haA hab
    hIsub hmax
  have hgt := five_quarters_mul_lt_cumMeasure_sub hA hAsf hmin hx1 hε hH hsub haA hbA hab
    hIsub hmax
  dsimp only [u] at hpack hS₂_vol
  linarith

/-- `lastBefore A x` belongs to `A`. -/
lemma lastBefore_x_mem (hA : IsFiniteClosedIntervalUnion A) (hε : 0 < ε)
    (hsub : Icc (x - 1 - ε) (x - 1 + ε) ∪ Icc (x + 1 - ε) (x + 1 + ε) ⊆ A) :
    lastBefore A x ∈ A :=
  (lastBefore_mem_and_le (z := x) hA.isClosed
    ⟨x - 1, sub_one_mem hε hsub, mem_Iic.mpr (by linarith)⟩).1

/-- Lower bound `x - 1 ≤ lastBefore A x`. -/
lemma sub_one_le_lastBefore_x (hε : 0 < ε)
    (hsub : Icc (x - 1 - ε) (x - 1 + ε) ∪ Icc (x + 1 - ε) (x + 1 + ε) ⊆ A) :
    x - 1 ≤ lastBefore A x :=
  le_lastBefore (sub_one_mem hε hsub) (by linarith)

/-- Strict upper bound `lastBefore A x < lastBefore A (x - a) + b - 1`. -/
lemma lastBefore_x_lt_lastBefore_add_right_sub_one (hA : IsFiniteClosedIntervalUnion A)
    (hAsf : Set.IsSumFree A) (hmin : IsLeast A 1) (hx1 : 1 ≤ x) (hε : 0 < ε)
    (hH : ∀ w ∈ Icc (x - ε) (x + ε),
      w < cumMeasure A (w - 1) + cumMeasure A w + cumMeasure A (w + 1))
    (hsub : Icc (x - 1 - ε) (x - 1 + ε) ∪ Icc (x + 1 - ε) (x + 1 + ε) ⊆ A)
    (haA : a ∈ A) (hbA : b ∈ A) (hab : a ≤ b) (hIsub : Icc a b ⊆ Icc 0 (x + 1))
    (hmax : intervalDiscrepancy A a b = posDiscrepancy (A ∩ Icc 0 (x + 1))) :
    lastBefore A x < lastBefore A (x - a) + b - 1 := by
  have hmem_le := lastBefore_mem_and_le (z := x) hA.isClosed
    ⟨x - 1, sub_one_mem hε hsub, mem_Iic.mpr (by linarith)⟩
  have hdj := (Icc_subset_and_disjoint_lastBefore_add_right_sub_one
    hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub hmax).2
  by_contra hge
  exact Set.disjoint_left.mp hdj hmem_le.1 ⟨not_lt.mp hge, hmem_le.2⟩

/-- Strict upper bound `lastBefore A x < x`. -/
lemma lastBefore_x_lt (hA : IsFiniteClosedIntervalUnion A) (hAsf : Set.IsSumFree A)
    (hmin : IsLeast A 1) (hx1 : 1 ≤ x) (hε : 0 < ε)
    (hH : ∀ w ∈ Icc (x - ε) (x + ε),
      w < cumMeasure A (w - 1) + cumMeasure A w + cumMeasure A (w + 1))
    (hsub : Icc (x - 1 - ε) (x - 1 + ε) ∪ Icc (x + 1 - ε) (x + 1 + ε) ⊆ A)
    (haA : a ∈ A) (hbA : b ∈ A) (hab : a ≤ b) (hIsub : Icc a b ⊆ Icc 0 (x + 1))
    (hmax : intervalDiscrepancy A a b = posDiscrepancy (A ∩ Icc 0 (x + 1))) :
    lastBefore A x < x := by
  have hu' := lastBefore_x_lt_lastBefore_add_right_sub_one
    hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub hmax
  have hu := lastBefore_sub_lt hA hAsf hmin hx1 hε hH hab hIsub hmax
  have hs1 := sub_lt_one hA hAsf hmin hIsub hmax
  linarith

/-- `firstAfter A x` belongs to `A`. -/
lemma firstAfter_x_mem (hA : IsFiniteClosedIntervalUnion A) (hε : 0 < ε)
    (hsub : Icc (x - 1 - ε) (x - 1 + ε) ∪ Icc (x + 1 - ε) (x + 1 + ε) ⊆ A) :
    firstAfter A x ∈ A :=
  (firstAfter_mem_and_ge (z := x) hA.isClosed
    ⟨x + 1, add_one_mem hε hsub, mem_Ici.mpr (by linarith)⟩).1

/-- Strict lower bound `x < firstAfter A x`. -/
lemma lt_firstAfter_x (hA : IsFiniteClosedIntervalUnion A) (hAsf : Set.IsSumFree A)
    (hmin : IsLeast A 1) (hx1 : 1 ≤ x) (hε : 0 < ε)
    (hH : ∀ w ∈ Icc (x - ε) (x + ε),
      w < cumMeasure A (w - 1) + cumMeasure A w + cumMeasure A (w + 1))
    (hsub : Icc (x - 1 - ε) (x - 1 + ε) ∪ Icc (x + 1 - ε) (x + 1 + ε) ⊆ A)
    (haA : a ∈ A) (hbA : b ∈ A) (hab : a ≤ b) (hIsub : Icc a b ⊆ Icc 0 (x + 1))
    (hmax : intervalDiscrepancy A a b = posDiscrepancy (A ∩ Icc 0 (x + 1))) :
    x < firstAfter A x := by
  have hmem_ge := firstAfter_mem_and_ge (z := x) hA.isClosed
    ⟨x + 1, add_one_mem hε hsub, mem_Ici.mpr (by linarith)⟩
  refine lt_of_le_of_ne hmem_ge.2 fun heq ↦ ?_
  have hxA : x ∈ A := heq ▸ hmem_ge.1
  have hsub_dj := Icc_subset_and_disjoint_lastBefore_add_right_sub_one
    hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub hmax
  have hs1 := sub_lt_one hA hAsf hmin hIsub hmax
  exact Set.disjoint_left.mp hsub_dj.2 hxA (hsub_dj.1 ⟨by linarith, le_rfl⟩)

/-- Upper bound `firstAfter A x ≤ x + 1`. -/
lemma firstAfter_x_le_add_one (hε : 0 < ε)
    (hsub : Icc (x - 1 - ε) (x - 1 + ε) ∪ Icc (x + 1 - ε) (x + 1 + ε) ⊆ A) :
    firstAfter A x ≤ x + 1 :=
  firstAfter_le (add_one_mem hε hsub) (by linarith)

/-- The open gap `(lastBefore A x, firstAfter A x)` around `x` is disjoint from `A`. -/
lemma disjoint_Ioo_lastBefore_firstAfter_x :
    Disjoint A (Ioo (lastBefore A x) (firstAfter A x)) := by
  rw [Set.disjoint_left]
  exact fun _ hwA hwI ↦ notMem_of_mem_Ioo_lastBefore_firstAfter hwI hwA

/-- Constant cumulative measure across `[lastBefore A x, firstAfter A x]`. -/
lemma cumMeasure_eq_lastBefore_x_of_mem_Icc (hx1 : 1 ≤ x) (hε : 0 < ε)
    (hsub : Icc (x - 1 - ε) (x - 1 + ε) ∪ Icc (x + 1 - ε) (x + 1 + ε) ⊆ A) {w : ℝ}
    (hw : w ∈ Icc (lastBefore A x) (firstAfter A x)) :
    cumMeasure A w = cumMeasure A (lastBefore A x) := by
  have hu'0 : 0 ≤ lastBefore A x := by
    have h := sub_one_le_lastBefore_x hε hsub
    linarith
  have hdj : Disjoint A (Ioo (lastBefore A x) w) :=
    (disjoint_Ioo_lastBefore_firstAfter_x (A := A) (x := x)).mono_right
      (Ioo_subset_Ioo_right hw.2)
  have hsub_eq := cumMeasure_sub_eq_volume_real_inter_Icc A hu'0 hw.1
  rw [volume_real_inter_Icc_eq_zero_of_disjoint_Ioo hdj] at hsub_eq
  linarith

/-- Equality `f(x) = f(lastBefore A x)`. -/
lemma cumMeasure_eq_lastBefore_x (hA : IsFiniteClosedIntervalUnion A) (hAsf : Set.IsSumFree A)
    (hmin : IsLeast A 1) (hx1 : 1 ≤ x) (hε : 0 < ε)
    (hH : ∀ w ∈ Icc (x - ε) (x + ε),
      w < cumMeasure A (w - 1) + cumMeasure A w + cumMeasure A (w + 1))
    (hsub : Icc (x - 1 - ε) (x - 1 + ε) ∪ Icc (x + 1 - ε) (x + 1 + ε) ⊆ A)
    (haA : a ∈ A) (hbA : b ∈ A) (hab : a ≤ b) (hIsub : Icc a b ⊆ Icc 0 (x + 1))
    (hmax : intervalDiscrepancy A a b = posDiscrepancy (A ∩ Icc 0 (x + 1))) :
    cumMeasure A x = cumMeasure A (lastBefore A x) := by
  have hu' := lastBefore_x_lt hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub hmax
  have hv' := lt_firstAfter_x hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub hmax
  exact cumMeasure_eq_lastBefore_x_of_mem_Icc hx1 hε hsub ⟨hu'.le, hv'.le⟩

/-- Equality `f(firstAfter A x) = f(lastBefore A x)`. -/
lemma cumMeasure_firstAfter_x_eq_lastBefore_x (hA : IsFiniteClosedIntervalUnion A)
    (hAsf : Set.IsSumFree A) (hmin : IsLeast A 1) (hx1 : 1 ≤ x) (hε : 0 < ε)
    (hH : ∀ w ∈ Icc (x - ε) (x + ε),
      w < cumMeasure A (w - 1) + cumMeasure A w + cumMeasure A (w + 1))
    (hsub : Icc (x - 1 - ε) (x - 1 + ε) ∪ Icc (x + 1 - ε) (x + 1 + ε) ⊆ A)
    (haA : a ∈ A) (hbA : b ∈ A) (hab : a ≤ b) (hIsub : Icc a b ⊆ Icc 0 (x + 1))
    (hmax : intervalDiscrepancy A a b = posDiscrepancy (A ∩ Icc 0 (x + 1))) :
    cumMeasure A (firstAfter A x) = cumMeasure A (lastBefore A x) := by
  have hu' := lastBefore_x_lt hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub hmax
  have hv' := lt_firstAfter_x hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub hmax
  exact cumMeasure_eq_lastBefore_x_of_mem_Icc hx1 hε hsub ⟨(hu'.trans hv').le, le_rfl⟩

/-- The gap around `x` has length at least `1`: `1 ≤ firstAfter A x - lastBefore A x`. -/
theorem one_le_firstAfter_x_sub_lastBefore_x (hA : IsFiniteClosedIntervalUnion A)
    (hAsf : Set.IsSumFree A) (hmin : IsLeast A 1) (hx1 : 1 ≤ x) (hε : 0 < ε)
    (hH : ∀ w ∈ Icc (x - ε) (x + ε),
      w < cumMeasure A (w - 1) + cumMeasure A w + cumMeasure A (w + 1))
    (hsub : Icc (x - 1 - ε) (x - 1 + ε) ∪ Icc (x + 1 - ε) (x + 1 + ε) ⊆ A)
    (haA : a ∈ A) (hbA : b ∈ A) (hab : a ≤ b) (hIsub : Icc a b ⊆ Icc 0 (x + 1))
    (hmax : intervalDiscrepancy A a b = posDiscrepancy (A ∩ Icc 0 (x + 1))) :
    1 ≤ firstAfter A x - lastBefore A x := by
  let u : ℝ := lastBefore A (x - a)
  let v : ℝ := firstAfter A (x - a)
  let u' : ℝ := lastBefore A x
  let v' : ℝ := firstAfter A x
  by_contra hlt
  rw [not_le] at hlt
  have hu'A : u' ∈ A := lastBefore_x_mem hA hε hsub
  have hv'A : v' ∈ A := firstAfter_x_mem hA hε hsub
  have hxm1_u' : x - 1 ≤ u' := sub_one_le_lastBefore_x hε hsub
  have hu'_lt : u' < u + b - 1 :=
    lastBefore_x_lt_lastBefore_add_right_sub_one hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub
      hmax
  have hx_v' : x < v' := lt_firstAfter_x hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub hmax
  have hu_gt : x - 1 - a < u :=
    sub_two_lt_lastBefore hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub hmax
  have hu_lt : u < x - a := lastBefore_sub_lt hA hAsf hmin hx1 hε hH hab hIsub hmax
  have hu1 : 1 ≤ u := one_le_lastBefore_sub hA hAsf hmin hx1 hε hH hab hIsub hmax
  have hy3 := three_lt_add_one_sub hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub hmax
  have hs1 := sub_lt_one hA hAsf hmin hIsub hmax
  have ht_le := posDiscrepancy_inter_le_sub hab hmax
  let E : Set ℝ := (Icc (u' - b) (u' - a) ∪ Icc (v' - b) (v' - a)) ∩ Icc (x - 1 - a) u
  have hEm : MeasurableSet E :=
    (measurableSet_Icc.union measurableSet_Icc).inter measurableSet_Icc
  have hEfin : volume E ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp : volume (Icc (x - 1 - a) u) ≠ ⊤)
      (measure_mono inter_subset_right)
  have hE_split := measureReal_inter_add_sdiff (μ := volume) (s := E) (t := A)
    hA.measurableSet hEfin
  have hEA_pack : volume.real (E \ A) + (cumMeasure A (x - a) - cumMeasure A (x - 1 - a)) ≤
      u - (x - 1 - a) := by
    let A₁ : Set ℝ := A ∩ Icc (x - 1 - a) u
    have hdj_EA : Disjoint (E \ A) A₁ :=
      disjoint_sdiff_left.mono_right inter_subset_left
    have hA₁m : MeasurableSet A₁ := hA.measurableSet.inter measurableSet_Icc
    have hfin1 : volume (E \ A) ≠ ⊤ :=
      ne_top_of_le_ne_top hEfin (measure_mono sdiff_subset)
    have hfin2 : volume A₁ ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp : volume (Icc (x - 1 - a) u) ≠ ⊤)
        (measure_mono inter_subset_right)
    have hsub_u : (E \ A) ∪ A₁ ⊆ Icc (x - 1 - a) u :=
      union_subset (sdiff_subset.trans inter_subset_right) inter_subset_right
    have hm := measureReal_mono hsub_u (by simp : volume (Icc (x - 1 - a) u) ≠ ⊤)
    rw [measureReal_union hdj_EA hA₁m hfin1 hfin2,
      Real.volume_real_Icc_of_le hu_gt.le,
      ← cumMeasure_sub_eq_volume_real_inter_Icc A (by linarith : 0 ≤ x - 1 - a) hu_gt.le,
      ← cumMeasure_sub_eq_lastBefore hA hAsf hmin hx1 hε hH hsub haA hab hIsub hmax] at hm
    exact hm
  have hEA_cov : E ∩ A ⊆ ((fun r ↦ u' - r) '' (Icc a b \ A)) ∪
      ((fun r ↦ v' - r) '' (Icc (v' - u) b \ A)) := by
    rintro w ⟨⟨hw_un | hw_un, _, hwu⟩, hwA⟩
    · refine Or.inl ⟨u' - w, ⟨⟨by linarith [hw_un.2], by linarith [hw_un.1]⟩, fun hrA ↦ ?_⟩,
        by ring⟩
      exact hAsf hwA hrA (by ring_nf; exact hu'A)
    · refine Or.inr ⟨v' - w, ⟨⟨by linarith, by linarith [hw_un.1]⟩, fun hrA ↦ ?_⟩, by ring⟩
      exact hAsf hwA hrA (by ring_nf; exact hv'A)
  have hK₁fin : volume ((fun r ↦ u' - r) '' (Icc a b \ A)) ≠ ⊤ := by
    have h := volume_real_image_sub u' (Icc a b \ A)
    have hsub : (fun r ↦ u' - r) '' (Icc a b \ A) ⊆ Icc (u' - b) (u' - a) := by
      rintro _ ⟨r, ⟨hr, _⟩, rfl⟩
      exact ⟨by linarith [hr.2], by linarith [hr.1]⟩
    exact ne_top_of_le_ne_top (by simp : volume (Icc (u' - b) (u' - a)) ≠ ⊤) (measure_mono hsub)
  have hK₂fin : volume ((fun r ↦ v' - r) '' (Icc (v' - u) b \ A)) ≠ ⊤ := by
    have hsub : (fun r ↦ v' - r) '' (Icc (v' - u) b \ A) ⊆ Icc (v' - b) u := by
      rintro _ ⟨r, ⟨hr, _⟩, rfl⟩
      exact ⟨by linarith [hr.2], by linarith [hr.1]⟩
    exact ne_top_of_le_ne_top (by simp : volume (Icc (v' - b) u) ≠ ⊤) (measure_mono hsub)
  have hEA_le := (measureReal_mono hEA_cov
    ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨hK₁fin.lt_top, hK₂fin.lt_top⟩)).ne
    ).trans (measureReal_union_le _ _)
  rw [volume_real_image_sub, volume_real_image_sub,
    volume_real_Icc_sdiff_eq_half_sub hA.measurableSet hab hmax] at hEA_le
  have ha_v'u : a < v' - u := by dsimp only [u, v'] at *; linarith
  have hv'u_b : v' - u < b := by dsimp only [u, u', v'] at *; linarith
  have hupper : volume.real E + (cumMeasure A (x + 1 - a) - cumMeasure A (x - 1 - a)) ≤
      u - (x - 1 - a) + (b - a) - posDiscrepancy (A ∩ Icc 0 (x + 1)) := by
    rcases le_or_gt (x + 1 - a) v with hvy | hvy
    · have hfy_eq : cumMeasure A (x + 1 - a) = cumMeasure A (x - a) := by
        rw [cumMeasure_eq_lastBefore_of_mem_Icc hA hAsf hmin hx1 hε hH hab hIsub hmax
            ⟨by dsimp only [u] at *; linarith, hvy⟩,
          cumMeasure_sub_eq_lastBefore hA hAsf hmin hx1 hε hH hsub haA hab hIsub hmax]
      have hsdiff_le : volume.real (Icc (v' - u) b \ A) ≤
          (b - a - posDiscrepancy (A ∩ Icc 0 (x + 1))) / 2 := by
        rw [← volume_real_Icc_sdiff_eq_half_sub hA.measurableSet hab hmax]
        refine measureReal_mono (sdiff_subset_sdiff_left (Icc_subset_Icc_left ha_v'u.le)) ?_
        exact ne_top_of_le_ne_top (by simp : volume (Icc a b) ≠ ⊤) (measure_mono sdiff_subset)
      linarith
    · have hfy_fxa : cumMeasure A (x + 1 - a) - cumMeasure A (x - a) ≤
          volume.real (Icc a (x + 1 - v) \ A) := by
        have hfv_eq : cumMeasure A (x - a) = cumMeasure A v := by
          rw [cumMeasure_sub_eq_lastBefore hA hAsf hmin hx1 hε hH hsub haA hab hIsub hmax,
            cumMeasure_firstAfter_eq_lastBefore hA hAsf hmin hx1 hε hH hsub haA hab hIsub hmax]
        have hv_sub := sub_lt_firstAfter_sub hA hAsf hmin hx1 hε hH hsub haA hab hmax
        rw [hfv_eq, cumMeasure_sub_eq_volume_real_inter_Icc A
          (by dsimp only [v] at *; linarith : 0 ≤ v) hvy.le]
        have hrefl := volume_real_inter_Icc_le_sdiff_sub_of_isSumFree hAsf
          (add_one_mem hε hsub) v (x + 1 - a)
        rwa [show (x + 1) - (x + 1 - a) = a by ring] at hrefl
      have hv_sub_u := one_le_firstAfter_sub_lastBefore hA hAsf hmin hx1 hε hH hsub haA hab
        hIsub hmax
      have hsep : x + 1 - v < v' - u := by dsimp only [u, v, v'] at *; linarith
      let D₁ : Set ℝ := Icc a (x + 1 - v) \ A
      let D₂ : Set ℝ := Icc (v' - u) b \ A
      have hdj_D : Disjoint D₁ D₂ := by
        rw [Set.disjoint_left]
        exact fun w hw1 hw2 ↦ (by linarith [hw1.1.2, hw2.1.1] : False)
      have hD₂m : MeasurableSet D₂ := measurableSet_Icc.diff hA.measurableSet
      have hD₁fin : volume D₁ ≠ ⊤ :=
        ne_top_of_le_ne_top (by simp : volume (Icc a (x + 1 - v)) ≠ ⊤)
          (measure_mono sdiff_subset)
      have hD₂fin : volume D₂ ≠ ⊤ :=
        ne_top_of_le_ne_top (by simp : volume (Icc (v' - u) b) ≠ ⊤)
          (measure_mono sdiff_subset)
      have hD_sub : D₁ ∪ D₂ ⊆ Icc a b \ A :=
        union_subset
          (sdiff_subset_sdiff_left (Icc_subset_Icc_right (by linarith [hv_sub_u, hu1])))
          (sdiff_subset_sdiff_left (Icc_subset_Icc_left ha_v'u.le))
      have hD_sum := measureReal_mono hD_sub
        (ne_top_of_le_ne_top (by simp : volume (Icc a b) ≠ ⊤) (measure_mono sdiff_subset))
      rw [measureReal_union hdj_D hD₂m hD₁fin hD₂fin,
        volume_real_Icc_sdiff_eq_half_sub hA.measurableSet hab hmax] at hD_sum
      dsimp only [D₁, D₂] at hD_sum
      linarith
  have hgt_54 := five_quarters_mul_lt_cumMeasure_sub hA hAsf hmin hx1 hε hH hsub haA hbA hab
    hIsub hmax
  have hE_lt : volume.real E < u - (x - 1 - a) - 1 + (b - a) := by linarith
  have hcompl_sub : Icc (x - 1 - a) u \ E ⊆ Icc (u' - a) (v' - b) := by
    intro w ⟨hwJ, hnot⟩
    have hnot1 : w ∉ Icc (u' - b) (u' - a) := fun h1 ↦ hnot ⟨Or.inl h1, hwJ⟩
    have hnot2 : w ∉ Icc (v' - b) (v' - a) := fun h2 ↦ hnot ⟨Or.inr h2, hwJ⟩
    refine ⟨?_, ?_⟩
    · by_contra hle1
      exact hnot1 ⟨by dsimp only [u, u'] at *; linarith [hwJ.1], (not_le.mp hle1).le⟩
    · by_contra hle2
      exact hnot2 ⟨(not_le.mp hle2).le, by dsimp only [u, v'] at *; linarith [hwJ.2]⟩
  have hcompl_le := measureReal_mono hcompl_sub (by simp : volume (Icc (u' - a) (v' - b)) ≠ ⊤)
  have hJ_split := measureReal_inter_add_sdiff (μ := volume) (s := Icc (x - 1 - a) u) (t := E)
    hEm (by simp)
  rw [inter_eq_right.mpr inter_subset_right, Real.volume_real_Icc_of_le hu_gt.le] at hJ_split
  rcases lt_or_ge (v' - b) (u' - a) with hemp | hnonemp
  · rw [Icc_eq_empty_of_lt hemp, measureReal_empty] at hcompl_le
    linarith
  · rw [Real.volume_real_Icc_of_le hnonemp] at hcompl_le
    dsimp only [u', v'] at hlt hcompl_le
    linarith

/-- Discrepancy lower bound `1 / 2 < posDiscrepancy (A ∩ [0, x + 1])`. -/
theorem one_half_lt_posDiscrepancy_inter (hA : IsFiniteClosedIntervalUnion A)
    (hAsf : Set.IsSumFree A) (hmin : IsLeast A 1) (hx1 : 1 ≤ x) (hε : 0 < ε)
    (hH : ∀ w ∈ Icc (x - ε) (x + ε),
      w < cumMeasure A (w - 1) + cumMeasure A w + cumMeasure A (w + 1))
    (hsub : Icc (x - 1 - ε) (x - 1 + ε) ∪ Icc (x + 1 - ε) (x + 1 + ε) ⊆ A)
    (haA : a ∈ A) (hbA : b ∈ A) (hab : a ≤ b) (hIsub : Icc a b ⊆ Icc 0 (x + 1))
    (hmax : intervalDiscrepancy A a b = posDiscrepancy (A ∩ Icc 0 (x + 1))) :
    1 / 2 < posDiscrepancy (A ∩ Icc 0 (x + 1)) := by
  let u' : ℝ := lastBefore A x
  let v' : ℝ := firstAfter A x
  have ha2 := two_lt_left_endpoint hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub hmax
  have hy3 := three_lt_add_one_sub hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub hmax
  have hxm1_u' : x - 1 ≤ u' := sub_one_le_lastBefore_x hε hsub
  have hu'_x : u' < x := lastBefore_x_lt hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub hmax
  have hv'_le : v' ≤ x + 1 := firstAfter_x_le_add_one hε hsub
  have hx_v' : x < v' := lt_firstAfter_x hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub hmax
  have hgap := one_le_firstAfter_x_sub_lastBefore_x hA hAsf hmin hx1 hε hH hsub haA hbA hab
    hIsub hmax
  have hfx_u' : cumMeasure A x = cumMeasure A u' :=
    cumMeasure_eq_lastBefore_x hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub hmax
  have hfv'_u' : cumMeasure A v' = cumMeasure A u' :=
    cumMeasure_firstAfter_x_eq_lastBefore_x hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub hmax
  have hoff := two_mul_volume_real_inter_sub_posDiscrepancy_le_diff_inter hA (x := x)
    (p := 1) (q := u') zero_le_one (by dsimp only [u'] at *; linarith)
  rw [← cumMeasure_eq_volume_real_inter_Icc_of_forall_ge zero_le_one (fun w hw ↦ hmin.2 hw)
    (by dsimp only [u'] at *; linarith : 1 ≤ u')] at hoff
  have hsf := volume_real_diff_inter_add_inter_le hA.isCompact hAsf
    (by dsimp only [u'] at *; linarith : 0 ≤ u' - 1)
  rw [← cumMeasure_def A (u' - 1)] at hsf
  have hv'_xp1 := volume_real_inter_Icc_le_half_add_posDiscrepancy_inter (A := A) (p := v')
    (q := x + 1) (R := x + 1) (by dsimp only [v'] at *; linarith) hv'_le le_rfl
  rw [← cumMeasure_sub_eq_volume_real_inter_Icc A (by dsimp only [v'] at *; linarith : 0 ≤ v')
    hv'_le] at hv'_xp1
  have hu'1_xm1 := volume_real_inter_Icc_le_half_add_posDiscrepancy_inter (A := A) (p := u' - 1)
    (q := x - 1) (R := x + 1) (by dsimp only [u'] at *; linarith)
    (by dsimp only [u'] at *; linarith) (by linarith)
  rw [← cumMeasure_sub_eq_volume_real_inter_Icc A
    (by dsimp only [u'] at *; linarith : 0 ≤ u' - 1)
    (by dsimp only [u'] at *; linarith : u' - 1 ≤ x - 1)] at hu'1_xm1
  have htrip := lt_triple_cumMeasure hε hH
  dsimp only [u', v'] at hgap hoff hsf hv'_xp1 hu'1_xm1 hfx_u' hfv'_u'
  linarith

/-! ### Reducing to the range `3 < x + 1 - a < 3 + (b - a)` -/

/-- Upper bound on `3 f(x - 1)` combining the `[x + 1 - a, x - 1]` difference-set estimate, the
sumset slack identity on `[a + 1, x - 1]`, and the reflection bound on `[x - a, x + 1 - a]`. -/
theorem three_mul_cumMeasure_x_sub_one_le (hA : IsFiniteClosedIntervalUnion A)
    (hAsf : Set.IsSumFree A) (hmin : IsLeast A 1) (hx1 : 1 ≤ x) (hε : 0 < ε)
    (hH : ∀ w ∈ Icc (x - ε) (x + ε),
      w < cumMeasure A (w - 1) + cumMeasure A w + cumMeasure A (w + 1))
    (hsub : Icc (x - 1 - ε) (x - 1 + ε) ∪ Icc (x + 1 - ε) (x + 1 + ε) ⊆ A)
    (haA : a ∈ A) (hbA : b ∈ A) (hab : a ≤ b) (hIsub : Icc a b ⊆ Icc 0 (x + 1))
    (hmax : intervalDiscrepancy A a b = posDiscrepancy (A ∩ Icc 0 (x + 1))) :
    3 * cumMeasure A (x - 1) ≤
      x - 4 + (b - a) + 2 * (cumMeasure A (x - a) - cumMeasure A (x - 1 - a)) +
        cumMeasure A (a + 1) - cumMeasure A (a - 2) - sumsetGapSlack A x a := by
  have hdiff := diff_eq_sub_one hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub hmax
  have hfy_fu := cumMeasure_add_one_sub_sub_lastBefore_le hA hAsf hmin hx1 hε hH hsub haA hab
    hIsub hmax
  rw [← cumMeasure_sub_eq_lastBefore hA hAsf hmin hx1 hε hH hsub haA hab hIsub hmax] at hfy_fu
  rw [sumsetGapSlack_def]
  linarith

/-- Mass upper bound `f(x + 1) - f(x - 1) ≤ 2 - s - (f(y) - f(y - 2)) - (f(a + 1) - f(b))` on
`[x - 1, x + 1]` from the gap `[u', u' + s]` and three disjoint sumset pieces. -/
theorem cumMeasure_add_one_sub_cumMeasure_sub_one_le (hA : IsFiniteClosedIntervalUnion A)
    (hAsf : Set.IsSumFree A) (hmin : IsLeast A 1) (hx1 : 1 ≤ x) (hε : 0 < ε)
    (hH : ∀ w ∈ Icc (x - ε) (x + ε),
      w < cumMeasure A (w - 1) + cumMeasure A w + cumMeasure A (w + 1))
    (hsub : Icc (x - 1 - ε) (x - 1 + ε) ∪ Icc (x + 1 - ε) (x + 1 + ε) ⊆ A)
    (haA : a ∈ A) (hbA : b ∈ A) (hab : a ≤ b) (hIsub : Icc a b ⊆ Icc 0 (x + 1))
    (hmax : intervalDiscrepancy A a b = posDiscrepancy (A ∩ Icc 0 (x + 1))) :
    cumMeasure A (x + 1) - cumMeasure A (x - 1) ≤
      2 - (b - a) - (cumMeasure A (x + 1 - a) - cumMeasure A (x - 1 - a)) -
        (cumMeasure A (a + 1) - cumMeasure A b) := by
  let u : ℝ := lastBefore A (x - a)
  let v : ℝ := firstAfter A (x - a)
  let u' : ℝ := lastBefore A x
  let v' : ℝ := firstAfter A x
  let s : ℝ := b - a
  have ha1 := one_le_left_endpoint hmin haA
  have hy3 := three_lt_add_one_sub hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub hmax
  have hs1 : s < 1 := sub_lt_one hA hAsf hmin hIsub hmax
  have hs0 : 0 ≤ s := sub_nonneg.mpr hab
  have huA : u ∈ A := lastBefore_sub_mem hA hAsf hmin hx1 hε hH hab hIsub hmax
  have hu_lt : u < x - a := lastBefore_sub_lt hA hAsf hmin hx1 hε hH hab hIsub hmax
  have hxm1_u' : x - 1 ≤ u' := sub_one_le_lastBefore_x hε hsub
  have hu'_lt : u' < u + b - 1 :=
    lastBefore_x_lt_lastBefore_add_right_sub_one hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub
      hmax
  have hgap_x : 1 ≤ v' - u' :=
    one_le_firstAfter_x_sub_lastBefore_x hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub hmax
  have hu'a_lt_u : u' - a < u := by dsimp only [s, u, u'] at *; linarith
  have hp2_lt_p3 : u' + s < u + a + 1 := by dsimp only [s, u, u'] at *; linarith
  have hp3_lt_p4 : u + a + 1 < x + 1 := by dsimp only [u] at *; linarith
  have hpiece1 : (cumMeasure A u' - cumMeasure A (x - 1)) +
      (cumMeasure A (u' - a) - cumMeasure A (x - 1 - a)) ≤ u' - (x - 1) := by
    have hvadd := volume_real_inter_Icc_le_sdiff_add_of_isSumFree hAsf haA (x - 1 - a) (u' - a)
    rw [show a + (x - 1 - a) = x - 1 by ring, show a + (u' - a) = u' by ring,
      ← cumMeasure_sub_eq_volume_real_inter_Icc A (by linarith : 0 ≤ x - 1 - a)
        (by linarith : x - 1 - a ≤ u' - a)] at hvadd
    have hsp := measureReal_inter_add_sdiff (μ := volume) (s := Icc (x - 1) u') (t := A)
      hA.measurableSet (by simp)
    rw [inter_comm, Real.volume_real_Icc_of_le hxm1_u',
      ← cumMeasure_sub_eq_volume_real_inter_Icc A (by linarith : 0 ≤ x - 1) hxm1_u'] at hsp
    linarith
  have hpiece2 : cumMeasure A (u' + s) - cumMeasure A u' = 0 := by
    have hdj : Disjoint A (Ioo u' (u' + s)) :=
      (disjoint_Ioo_lastBefore_firstAfter_x (A := A) (x := x)).mono_right
        (Ioo_subset_Ioo_right (by dsimp only [s, u', v'] at *; linarith))
    rw [cumMeasure_sub_eq_volume_real_inter_Icc A (by linarith : 0 ≤ u') (by linarith),
      volume_real_inter_Icc_eq_zero_of_disjoint_Ioo hdj]
  have hpiece3 : (cumMeasure A (u + a + 1) - cumMeasure A (u' + s)) +
      (cumMeasure A u - cumMeasure A (u' - a)) + (cumMeasure A (a + 1) - cumMeasure A b) ≤
        (u + a + 1) - (u' + s) := by
    let S₁ : Set ℝ := A ∩ Icc (u' - a) u
    let S₂ : Set ℝ := A ∩ Icc b (a + 1)
    have hS₁ne : S₁.Nonempty := ⟨u, huA, hu'a_lt_u.le, le_rfl⟩
    have hS₂ne : S₂.Nonempty := ⟨b, hbA, le_rfl, by dsimp only [s] at hs1; linarith⟩
    have hsum_sub : S₁ + S₂ ⊆ (A + A) ∩ Icc (u' + s) (u + a + 1) := by
      rintro w ⟨w₁, hw₁, w₂, hw₂, rfl⟩
      exact ⟨⟨w₁, hw₁.1, w₂, hw₂.1, rfl⟩,
        by dsimp only [s]; linarith [hw₁.2.1, hw₂.2.1], by linarith [hw₁.2.2, hw₂.2.2]⟩
    have hfin_rhs : volume ((A + A) ∩ Icc (u' + s) (u + a + 1)) ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp : volume (Icc (u' + s) (u + a + 1)) ≠ ⊤)
        (measure_mono inter_subset_right)
    have hsum_fin : volume (S₁ + S₂) ≠ ⊤ :=
      ne_top_of_le_ne_top hfin_rhs (measure_mono hsum_sub)
    have hbm := (TauCeti.Real.volume_real_add_volume_real_le hS₁ne hS₂ne
      (hA.measurableSet.inter measurableSet_Icc).nullMeasurableSet hsum_fin).trans
      (measureReal_mono hsum_sub hfin_rhs)
    have hsf := volume_real_sum_inter_add_inter_le hA.isCompact hAsf hp2_lt_p3.le
    rw [← cumMeasure_sub_eq_volume_real_inter_Icc A (by linarith : 0 ≤ u' + s) hp2_lt_p3.le]
      at hsf
    have hS₁_eq : volume.real S₁ = cumMeasure A u - cumMeasure A (u' - a) :=
      (cumMeasure_sub_eq_volume_real_inter_Icc A (by linarith : 0 ≤ u' - a) hu'a_lt_u.le).symm
    have hS₂_eq : volume.real S₂ = cumMeasure A (a + 1) - cumMeasure A b :=
      (cumMeasure_sub_eq_volume_real_inter_Icc A (by linarith : 0 ≤ b)
        (by dsimp only [s] at hs1; linarith)).symm
    linarith
  have hpiece4 : (cumMeasure A (x + 1) - cumMeasure A (u + a + 1)) +
      (cumMeasure A (x + 1 - a) - cumMeasure A u) ≤ (x + 1) - (u + a + 1) := by
    rcases le_or_gt v (x + 1 - a) with hvy | hvy
    · have hv_sub_u := one_le_firstAfter_sub_lastBefore hA hAsf hmin hx1 hε hH hsub haA hab
        hIsub hmax
      have hv_sub := sub_lt_firstAfter_sub hA hAsf hmin hx1 hε hH hsub haA hab hmax
      have hvadd := volume_real_inter_Icc_le_sdiff_add_of_isSumFree hAsf haA v (x + 1 - a)
      rw [show a + (x + 1 - a) = x + 1 by ring,
        ← cumMeasure_sub_eq_volume_real_inter_Icc A (by dsimp only [v] at *; linarith : 0 ≤ v)
          hvy,
        cumMeasure_firstAfter_eq_lastBefore hA hAsf hmin hx1 hε hH hsub haA hab hIsub hmax]
        at hvadd
      have hsdiff_sub : Icc (a + v) (x + 1) \ A ⊆ Icc (u + a + 1) (x + 1) \ A :=
        sdiff_subset_sdiff_left (Icc_subset_Icc_left (by dsimp only [u, v] at *; linarith))
      have hfin : volume (Icc (u + a + 1) (x + 1) \ A) ≠ ⊤ :=
        ne_top_of_le_ne_top (by simp : volume (Icc (u + a + 1) (x + 1)) ≠ ⊤)
          (measure_mono sdiff_subset)
      have hm := hvadd.trans (measureReal_mono hsdiff_sub hfin)
      have hsp := measureReal_inter_add_sdiff (μ := volume) (s := Icc (u + a + 1) (x + 1))
        (t := A) hA.measurableSet (by simp)
      rw [inter_comm, Real.volume_real_Icc_of_le hp3_lt_p4.le,
        ← cumMeasure_sub_eq_volume_real_inter_Icc A (by dsimp only [u] at *; linarith)
          hp3_lt_p4.le] at hsp
      dsimp only [u] at hm hsp ⊢
      linarith
    · have hfy_eq : cumMeasure A (x + 1 - a) = cumMeasure A u :=
        cumMeasure_eq_lastBefore_of_mem_Icc hA hAsf hmin hx1 hε hH hab hIsub hmax
          ⟨by dsimp only [u] at *; linarith, hvy.le⟩
      have hle := cumMeasure_sub_le A hp3_lt_p4.le
      linarith
  dsimp only [s, u, u'] at hpiece1 hpiece2 hpiece3 hpiece4
  linarith

/-- Lower bound `1 - t + g + (s - t) / 2 < f(a) - f(a - 2)` on the mass of `A` in `[a - 2, a]`. -/
theorem one_sub_add_slack_lt_cumMeasure_a_sub (hA : IsFiniteClosedIntervalUnion A)
    (hAsf : Set.IsSumFree A) (hmin : IsLeast A 1) (hx1 : 1 ≤ x) (hε : 0 < ε)
    (hH : ∀ w ∈ Icc (x - ε) (x + ε),
      w < cumMeasure A (w - 1) + cumMeasure A w + cumMeasure A (w + 1))
    (hsub : Icc (x - 1 - ε) (x - 1 + ε) ∪ Icc (x + 1 - ε) (x + 1 + ε) ⊆ A)
    (haA : a ∈ A) (hbA : b ∈ A) (hab : a ≤ b) (hIsub : Icc a b ⊆ Icc 0 (x + 1))
    (hmax : intervalDiscrepancy A a b = posDiscrepancy (A ∩ Icc 0 (x + 1))) :
    1 - posDiscrepancy (A ∩ Icc 0 (x + 1)) + sumsetGapSlack A x a +
        (b - a - posDiscrepancy (A ∩ Icc 0 (x + 1))) / 2 <
      cumMeasure A a - cumMeasure A (a - 2) := by
  have ha1 := one_le_left_endpoint hmin haA
  have hs1 := sub_lt_one hA hAsf hmin hIsub hmax
  have h1 := three_mul_cumMeasure_x_sub_one_le hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub hmax
  have h2 := cumMeasure_add_one_sub_cumMeasure_sub_one_le hA hAsf hmin hx1 hε hH hsub haA hbA hab
    hIsub hmax
  have hm1 : cumMeasure A (x - a) ≤ cumMeasure A (x + 1 - a) := cumMeasure_mono A (by linarith)
  have hm2 : cumMeasure A b ≤ cumMeasure A (a + 1) := cumMeasure_mono A (by linarith)
  have hfb_fa := volume_real_inter_Icc_eq_half_add hmax
  rw [← cumMeasure_sub_eq_volume_real_inter_Icc A (by linarith : 0 ≤ a) hab] at hfb_fa
  have htrip := lt_triple_cumMeasure hε hH
  have hfxp1 := one_sub_posDiscrepancy_lt_cumMeasure_sub hA hAsf hmin hx1 hε hH
  linarith

/-- Nonemptiness `(A ∩ [a - 2, a - 1]).Nonempty` of `A` in `[a - 2, a - 1]`. -/
theorem nonempty_inter_Icc_sub_two_sub_one (hA : IsFiniteClosedIntervalUnion A)
    (hAsf : Set.IsSumFree A) (hmin : IsLeast A 1) (hx1 : 1 ≤ x) (hε : 0 < ε)
    (hH : ∀ w ∈ Icc (x - ε) (x + ε),
      w < cumMeasure A (w - 1) + cumMeasure A w + cumMeasure A (w + 1))
    (hsub : Icc (x - 1 - ε) (x - 1 + ε) ∪ Icc (x + 1 - ε) (x + 1 + ε) ⊆ A)
    (haA : a ∈ A) (hbA : b ∈ A) (hab : a ≤ b) (hIsub : Icc a b ⊆ Icc 0 (x + 1))
    (hmax : intervalDiscrepancy A a b = posDiscrepancy (A ∩ Icc 0 (x + 1))) :
    (A ∩ Icc (a - 2) (a - 1)).Nonempty := by
  by_contra hem
  have ha2 := two_lt_left_endpoint hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub hmax
  have hs1 := sub_lt_one hA hAsf hmin hIsub hmax
  have ht_le := posDiscrepancy_inter_le_sub hab hmax
  have hg := sumsetGapSlack_nonneg hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub hmax
  have h0 : cumMeasure A (a - 1) - cumMeasure A (a - 2) = 0 := by
    rw [cumMeasure_sub_eq_volume_real_inter_Icc A (by linarith : 0 ≤ a - 2)
      (by linarith : a - 2 ≤ a - 1), Set.not_nonempty_iff_eq_empty.mp hem, measureReal_empty]
  have hvadd := volume_real_inter_Icc_le_sdiff_add_of_isSumFree hAsf hmin.1 (a - 1) (b - 1)
  rw [show 1 + (a - 1) = a by ring, show 1 + (b - 1) = b by ring,
    volume_real_Icc_sdiff_eq_half_sub hA.measurableSet hab hmax] at hvadd
  have hlen_ba := volume_real_inter_Icc_le A (a := b - 1) (b := a) (by linarith)
  have hsplit := volume_real_inter_Icc_add A (a := a - 1) (c := b - 1) (b := a)
    (by linarith) (by linarith)
  rw [← cumMeasure_sub_eq_volume_real_inter_Icc A (by linarith : 0 ≤ a - 1)
    (by linarith : a - 1 ≤ a)] at hsplit
  have hgt := one_sub_add_slack_lt_cumMeasure_a_sub hA hAsf hmin hx1 hε hH hsub haA hbA hab
    hIsub hmax
  linarith

/-- Nonnegativity `0 ≤ prevBlockReach A a`. -/
lemma prevBlockReach_nonneg (hA : IsFiniteClosedIntervalUnion A) (hAsf : Set.IsSumFree A)
    (hmin : IsLeast A 1) (hx1 : 1 ≤ x) (hε : 0 < ε)
    (hH : ∀ w ∈ Icc (x - ε) (x + ε),
      w < cumMeasure A (w - 1) + cumMeasure A w + cumMeasure A (w + 1))
    (hsub : Icc (x - 1 - ε) (x - 1 + ε) ∪ Icc (x + 1 - ε) (x + 1 + ε) ⊆ A)
    (haA : a ∈ A) (hbA : b ∈ A) (hab : a ≤ b) (hIsub : Icc a b ⊆ Icc 0 (x + 1))
    (hmax : intervalDiscrepancy A a b = posDiscrepancy (A ∩ Icc 0 (x + 1))) :
    0 ≤ prevBlockReach A a := by
  have hne := nonempty_inter_Icc_sub_two_sub_one hA hAsf hmin hx1 hε hH hsub haA hbA hab
    hIsub hmax
  have hmem := (hA.isCompact.inter_right isClosed_Icc).sSup_mem hne
  rw [prevBlockReach_def]
  linarith [hmem.2.1]

/-- Upper bound `prevBlockReach A a ≤ 1`. -/
lemma prevBlockReach_le_one (hA : IsFiniteClosedIntervalUnion A) (hAsf : Set.IsSumFree A)
    (hmin : IsLeast A 1) (hx1 : 1 ≤ x) (hε : 0 < ε)
    (hH : ∀ w ∈ Icc (x - ε) (x + ε),
      w < cumMeasure A (w - 1) + cumMeasure A w + cumMeasure A (w + 1))
    (hsub : Icc (x - 1 - ε) (x - 1 + ε) ∪ Icc (x + 1 - ε) (x + 1 + ε) ⊆ A)
    (haA : a ∈ A) (hbA : b ∈ A) (hab : a ≤ b) (hIsub : Icc a b ⊆ Icc 0 (x + 1))
    (hmax : intervalDiscrepancy A a b = posDiscrepancy (A ∩ Icc 0 (x + 1))) :
    prevBlockReach A a ≤ 1 := by
  have hne := nonempty_inter_Icc_sub_two_sub_one hA hAsf hmin hx1 hε hH hsub haA hbA hab
    hIsub hmax
  have hmem := (hA.isCompact.inter_right isClosed_Icc).sSup_mem hne
  rw [prevBlockReach_def]
  linarith [hmem.2.2]

/-- Membership `a - 2 + prevBlockReach A a ∈ A`. -/
lemma sub_two_add_prevBlockReach_mem (hA : IsFiniteClosedIntervalUnion A) (hAsf : Set.IsSumFree A)
    (hmin : IsLeast A 1) (hx1 : 1 ≤ x) (hε : 0 < ε)
    (hH : ∀ w ∈ Icc (x - ε) (x + ε),
      w < cumMeasure A (w - 1) + cumMeasure A w + cumMeasure A (w + 1))
    (hsub : Icc (x - 1 - ε) (x - 1 + ε) ∪ Icc (x + 1 - ε) (x + 1 + ε) ⊆ A)
    (haA : a ∈ A) (hbA : b ∈ A) (hab : a ≤ b) (hIsub : Icc a b ⊆ Icc 0 (x + 1))
    (hmax : intervalDiscrepancy A a b = posDiscrepancy (A ∩ Icc 0 (x + 1))) :
    a - 2 + prevBlockReach A a ∈ A := by
  have hne := nonempty_inter_Icc_sub_two_sub_one hA hAsf hmin hx1 hε hH hsub haA hbA hab
    hIsub hmax
  have hmem := (hA.isCompact.inter_right isClosed_Icc).sSup_mem hne
  rw [prevBlockReach_def, add_sub_cancel]
  exact hmem.1

/-- Equality `f(a - 1) = f(a - 2 + prevBlockReach A a)`. -/
lemma cumMeasure_sub_one_eq_sub_two_add_prevBlockReach (hA : IsFiniteClosedIntervalUnion A)
    (hAsf : Set.IsSumFree A) (hmin : IsLeast A 1) (hx1 : 1 ≤ x) (hε : 0 < ε)
    (hH : ∀ w ∈ Icc (x - ε) (x + ε),
      w < cumMeasure A (w - 1) + cumMeasure A w + cumMeasure A (w + 1))
    (hsub : Icc (x - 1 - ε) (x - 1 + ε) ∪ Icc (x + 1 - ε) (x + 1 + ε) ⊆ A)
    (haA : a ∈ A) (hbA : b ∈ A) (hab : a ≤ b) (hIsub : Icc a b ⊆ Icc 0 (x + 1))
    (hmax : intervalDiscrepancy A a b = posDiscrepancy (A ∩ Icc 0 (x + 1))) :
    cumMeasure A (a - 1) = cumMeasure A (a - 2 + prevBlockReach A a) := by
  let K : Set ℝ := A ∩ Icc (a - 2) (a - 1)
  have ha2 := two_lt_left_endpoint hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub hmax
  have hw0 := prevBlockReach_nonneg hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub hmax
  have hw1 := prevBlockReach_le_one hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub hmax
  have hKc : IsCompact K := hA.isCompact.inter_right isClosed_Icc
  have hdj : Disjoint A (Ioo (a - 2 + prevBlockReach A a) (a - 1)) := by
    rw [Set.disjoint_left]
    intro r hrA ⟨hr1, hr2⟩
    have hrK : r ∈ K := ⟨hrA, by linarith, hr2.le⟩
    have hle : r ≤ sSup K := le_csSup hKc.bddAbove hrK
    rw [prevBlockReach_def] at hr1
    linarith
  have hsub_eq := cumMeasure_sub_eq_volume_real_inter_Icc A
    (by linarith : 0 ≤ a - 2 + prevBlockReach A a)
    (by linarith : a - 2 + prevBlockReach A a ≤ a - 1)
  rw [volume_real_inter_Icc_eq_zero_of_disjoint_Ioo hdj] at hsub_eq
  linarith

/-- Upper bound `f(a) - f(a - 2) ≤ 1 - f(2 - prevBlockReach A a)` from translating
`[a - 2, a - 2 + w]` by `1` and `[1, 2 - w]` by `a - 2 + w`. -/
theorem cumMeasure_a_sub_le_one_sub (hA : IsFiniteClosedIntervalUnion A)
    (hAsf : Set.IsSumFree A) (hmin : IsLeast A 1) (hx1 : 1 ≤ x) (hε : 0 < ε)
    (hH : ∀ w ∈ Icc (x - ε) (x + ε),
      w < cumMeasure A (w - 1) + cumMeasure A w + cumMeasure A (w + 1))
    (hsub : Icc (x - 1 - ε) (x - 1 + ε) ∪ Icc (x + 1 - ε) (x + 1 + ε) ⊆ A)
    (haA : a ∈ A) (hbA : b ∈ A) (hab : a ≤ b) (hIsub : Icc a b ⊆ Icc 0 (x + 1))
    (hmax : intervalDiscrepancy A a b = posDiscrepancy (A ∩ Icc 0 (x + 1))) :
    cumMeasure A a - cumMeasure A (a - 2) ≤ 1 - cumMeasure A (2 - prevBlockReach A a) := by
  let w : ℝ := prevBlockReach A a
  have ha2 := two_lt_left_endpoint hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub hmax
  have hw0 : 0 ≤ w := prevBlockReach_nonneg hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub hmax
  have hw1 : w ≤ 1 := prevBlockReach_le_one hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub hmax
  have hwA : a - 2 + w ∈ A :=
    sub_two_add_prevBlockReach_mem hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub hmax
  have hfa1 : cumMeasure A (a - 1) = cumMeasure A (a - 2 + w) :=
    cumMeasure_sub_one_eq_sub_two_add_prevBlockReach hA hAsf hmin hx1 hε hH hsub haA hbA hab
      hIsub hmax
  have hvadd1 := volume_real_inter_Icc_le_sdiff_add_of_isSumFree hAsf hmin.1 (a - 2) (a - 2 + w)
  rw [show 1 + (a - 2) = a - 1 by ring, show 1 + (a - 2 + w) = a - 1 + w by ring,
    ← cumMeasure_sub_eq_volume_real_inter_Icc A (by linarith : 0 ≤ a - 2)
      (by linarith : a - 2 ≤ a - 2 + w)] at hvadd1
  have hsp1 := measureReal_inter_add_sdiff (μ := volume) (s := Icc (a - 1) (a - 1 + w)) (t := A)
    hA.measurableSet (by simp)
  rw [inter_comm, Real.volume_real_Icc_of_le (by linarith : a - 1 ≤ a - 1 + w),
    ← cumMeasure_sub_eq_volume_real_inter_Icc A (by linarith : 0 ≤ a - 1)
      (by linarith : a - 1 ≤ a - 1 + w)] at hsp1
  have hvadd2 := volume_real_inter_Icc_le_sdiff_add_of_isSumFree hAsf hwA 1 (2 - w)
  rw [show (a - 2 + w) + 1 = a - 1 + w by ring, show (a - 2 + w) + (2 - w) = a by ring,
    ← cumMeasure_eq_volume_real_inter_Icc_of_forall_ge zero_le_one (fun r hr ↦ hmin.2 hr)
      (by linarith : 1 ≤ 2 - w)] at hvadd2
  have hsp2 := measureReal_inter_add_sdiff (μ := volume) (s := Icc (a - 1 + w) a) (t := A)
    hA.measurableSet (by simp)
  rw [inter_comm, Real.volume_real_Icc_of_le (by linarith : a - 1 + w ≤ a),
    ← cumMeasure_sub_eq_volume_real_inter_Icc A (by linarith : 0 ≤ a - 1 + w)
      (by linarith : a - 1 + w ≤ a)] at hsp2
  dsimp only [w] at hvadd1 hsp1 hvadd2 hsp2 hfa1
  linarith

/-- Three-interval sumset lower bound on `sumsetGapSlack`: for `c ∈ A` with `c ≤ x - b - 1`,
`|A ∩ [a + m_A^-(c), b]| - 2 |A ∩ [c, c + (b - a)]| ≤ sumsetGapSlack A x a`. -/
theorem inter_sub_two_mul_le_sumsetGapSlack (hA : IsFiniteClosedIntervalUnion A)
    (hAsf : Set.IsSumFree A) (hmin : IsLeast A 1) (hε : 0 < ε)
    (hsub : Icc (x - 1 - ε) (x - 1 + ε) ∪ Icc (x + 1 - ε) (x + 1 + ε) ⊆ A)
    (hab : a ≤ b) (hIsub : Icc a b ⊆ Icc 0 (x + 1))
    (hmax : intervalDiscrepancy A a b = posDiscrepancy (A ∩ Icc 0 (x + 1)))
    {c : ℝ} (hcA : c ∈ A) (hc : c ≤ x - b - 1) :
    volume.real (A ∩ Icc (a + leftEndDiscrepancy A c) b) -
        2 * volume.real (A ∩ Icc c (c + (b - a))) ≤
      sumsetGapSlack A x a := by
  let s : ℝ := b - a
  let m : ℝ := leftEndDiscrepancy A c
  have ha_bounds := hIsub ⟨le_rfl, hab⟩
  have hs0 : 0 ≤ s := sub_nonneg.mpr hab
  have hc1 : 1 ≤ c := hmin.2 hcA
  have hc0 : 0 ≤ c := by linarith
  have hcs_le : c + s ≤ x - 1 - a := by dsimp only [s]; linarith
  have hcx : c ≤ x + 1 := by linarith [ha_bounds.1]
  have hm_nn : 0 ≤ m := leftEndDiscrepancy_nonneg hA.volume_ne_top c
  have hm_le_s : m ≤ s :=
    (leftEndDiscrepancy_le_posDiscrepancy_inter hA.measurableSet hAsf hc0 hcx).trans
      (posDiscrepancy_inter_le_sub hab hmax)
  have hm_y2 : leftEndDiscrepancy A (x - 1 - a) = 0 :=
    leftEndDiscrepancy_eq_zero_of_mem hA hAsf (by linarith) (by linarith [ha_bounds.1]) hab
      hIsub hmax
      (Or.inl (by rw [show a + (x - 1 - a) = x - 1 by ring]; exact sub_one_mem hε hsub))
  have h1 : 2 * cumMeasure A c ≤ volume.real ((A + A) ∩ Icc (a + 1) (a + c + m)) := by
    have h := two_mul_volume_real_inter_le_sum_inter hA hab hIsub hmax zero_le_one hcx
    rwa [← cumMeasure_eq_volume_real_inter_Icc_of_forall_ge zero_le_one (fun r hr ↦ hmin.2 hr)
      hc1] at h
  have h2 : volume.real (A ∩ Icc (a + m) b) ≤
      volume.real ((A + A) ∩ Icc (a + c + m) (b + c)) := by
    have hsub_add : c +ᵥ (A ∩ Icc (a + m) b) ⊆ (A + A) ∩ Icc (a + c + m) (b + c) := by
      rintro y ⟨w, ⟨hwA, hw1, hw2⟩, rfl⟩
      simp only [vadd_eq_add, mem_inter_iff, mem_Icc]
      exact ⟨⟨c, hcA, w, hwA, rfl⟩, by linarith, by linarith⟩
    have hfin : volume ((A + A) ∩ Icc (a + c + m) (b + c)) ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp : volume (Icc _ _) ≠ ⊤) (measure_mono inter_subset_right)
    have hm_sub := measureReal_mono hsub_add hfin
    rwa [measureReal_def, measure_vadd, ← measureReal_def] at hm_sub
  have h3 : 2 * (cumMeasure A (x - 1 - a) - cumMeasure A (c + s)) ≤
      volume.real ((A + A) ∩ Icc (b + c) (x - 1)) := by
    have h := two_mul_cumMeasure_sub_le_sum_inter_of_eq_zero hA hab hIsub hmax
      (by linarith : 0 ≤ c + s) hcs_le (by linarith [ha_bounds.1] : x - 1 - a ≤ x + 1) hm_y2
    rwa [show a + (c + s) = b + c by dsimp only [s]; ring,
      show a + (x - 1 - a) = x - 1 by ring] at h
  have hsp1 := volume_real_inter_Icc_add (A + A) (a := a + 1) (c := a + c + m) (b := x - 1)
    (by linarith) (by dsimp only [s] at hm_le_s; linarith)
  have hsp2 := volume_real_inter_Icc_add (A + A) (a := a + c + m) (c := b + c) (b := x - 1)
    (by dsimp only [s] at hm_le_s; linarith) (by linarith)
  have hsf := volume_real_sum_inter_add_inter_le hA.isCompact hAsf
    (by linarith : a + 1 ≤ x - 1)
  rw [← cumMeasure_sub_eq_volume_real_inter_Icc A (by linarith [ha_bounds.1] : 0 ≤ a + 1)
    (by linarith : a + 1 ≤ x - 1)] at hsf
  have hcum_cs := cumMeasure_sub_eq_volume_real_inter_Icc A hc0 (by linarith : c ≤ c + s)
  rw [sumsetGapSlack_def]
  dsimp only [s, m] at h1 h2 h3 hsp1 hsp2 hcum_cs
  linarith

/-- Strengthened upper bound `x + 1 - a < 4 - prevBlockReach A a + (b - a)` (`y < 4 - w + s`). -/
theorem sub_lt_four_sub_prevBlockReach_add (hA : IsFiniteClosedIntervalUnion A)
    (hAsf : Set.IsSumFree A) (hmin : IsLeast A 1) (hx1 : 1 ≤ x) (hε : 0 < ε)
    (hH : ∀ w ∈ Icc (x - ε) (x + ε),
      w < cumMeasure A (w - 1) + cumMeasure A w + cumMeasure A (w + 1))
    (hsub : Icc (x - 1 - ε) (x - 1 + ε) ∪ Icc (x + 1 - ε) (x + 1 + ε) ⊆ A)
    (haA : a ∈ A) (hbA : b ∈ A) (hab : a ≤ b) (hIsub : Icc a b ⊆ Icc 0 (x + 1))
    (hmax : intervalDiscrepancy A a b = posDiscrepancy (A ∩ Icc 0 (x + 1))) :
    x + 1 - a < 4 - prevBlockReach A a + (b - a) := by
  by_contra hge
  rw [not_lt] at hge
  let w : ℝ := prevBlockReach A a
  let s : ℝ := b - a
  have hw0 : 0 ≤ w := prevBlockReach_nonneg hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub hmax
  have hw1 : w ≤ 1 := prevBlockReach_le_one hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub hmax
  have hwA : a - 2 + w ∈ A :=
    sub_two_add_prevBlockReach_mem hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub hmax
  have hs0 : 0 ≤ s := sub_nonneg.mpr hab
  have ht_le : posDiscrepancy (A ∩ Icc 0 (x + 1)) ≤ s := posDiscrepancy_inter_le_sub hab hmax
  let C : Set ℝ := A ∩ Icc 1 (2 - w)
  have hCc : IsCompact C := hA.isCompact.inter_right isClosed_Icc
  have hCne : C.Nonempty := ⟨1, hmin.1, le_rfl, by linarith⟩
  let c : ℝ := sSup C
  have hc_mem : c ∈ C := hCc.sSup_mem hCne
  have hcA : c ∈ A := hc_mem.1
  have hc1 : 1 ≤ c := hc_mem.2.1
  have hc_2w : c ≤ 2 - w := hc_mem.2.2
  have hdj_c : Disjoint A (Ioo c (2 - w)) := by
    rw [Set.disjoint_left]
    intro r hrA ⟨hr1, hr2⟩
    have hrC : r ∈ C := ⟨hrA, by linarith, hr2.le⟩
    exact hr1.not_ge (le_csSup hCc.bddAbove hrC)
  have hfc_eq : cumMeasure A (2 - w) = cumMeasure A c := by
    have h := cumMeasure_sub_eq_volume_real_inter_Icc A (by linarith : 0 ≤ c) hc_2w
    rw [volume_real_inter_Icc_eq_zero_of_disjoint_Ioo hdj_c] at h
    linarith
  have hclem := inter_sub_two_mul_le_sumsetGapSlack hA hAsf hmin hε hsub hab hIsub hmax hcA
    (by dsimp only [w, s] at hge hc_2w; linarith)
  have hcs_bound : volume.real (A ∩ Icc c (c + s)) ≤
      (s - posDiscrepancy (A ∩ Icc 0 (x + 1))) / 2 := by
    rcases le_or_gt (c + s) (2 - w) with hcs | hcs
    · rw [volume_real_inter_Icc_eq_zero_of_disjoint_Ioo
        (hdj_c.mono_right (Ioo_subset_Ioo_right hcs))]
      linarith
    · rw [volume_real_inter_Icc_add A hc_2w hcs.le,
        volume_real_inter_Icc_eq_zero_of_disjoint_Ioo hdj_c, zero_add]
      have hvadd := volume_real_inter_Icc_le_sdiff_add_of_isSumFree hAsf hwA (2 - w) (c + s)
      have hsdiff_sub : Icc ((a - 2 + w) + (2 - w)) ((a - 2 + w) + (c + s)) \ A ⊆
          Icc a b \ A :=
        sdiff_subset_sdiff_left (Icc_subset_Icc (by linarith) (by dsimp only [s]; linarith))
      have hfin : volume (Icc a b \ A) ≠ ⊤ :=
        ne_top_of_le_ne_top (by simp : volume (Icc a b) ≠ ⊤) (measure_mono sdiff_subset)
      exact (hvadd.trans (measureReal_mono hsdiff_sub hfin)).trans_eq
        (volume_real_Icc_sdiff_eq_half_sub hA.measurableSet hab hmax)
  have htrim := half_add_sub_le_volume_real_inter_add_left hmax
    (leftEndDiscrepancy_nonneg hA.volume_ne_top c)
  have hm_fc := leftEndDiscrepancy_le_cumMeasure hA.measurableSet hAsf (by linarith : 0 ≤ c)
  have hgt := one_sub_add_slack_lt_cumMeasure_a_sub hA hAsf hmin hx1 hε hH hsub haA hbA hab
    hIsub hmax
  have hwineq := cumMeasure_a_sub_le_one_sub hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub hmax
  dsimp only [w, s] at hclem hcs_bound hfc_eq hwineq
  linarith

/-- Range-reduction upper bound `x + 1 - a < 3 + (b - a)` (`y < 3 + s`). -/
theorem sub_lt_three_add_length (hA : IsFiniteClosedIntervalUnion A) (hAsf : Set.IsSumFree A)
    (hmin : IsLeast A 1) (hx1 : 1 ≤ x) (hε : 0 < ε)
    (hH : ∀ w ∈ Icc (x - ε) (x + ε),
      w < cumMeasure A (w - 1) + cumMeasure A w + cumMeasure A (w + 1))
    (hsub : Icc (x - 1 - ε) (x - 1 + ε) ∪ Icc (x + 1 - ε) (x + 1 + ε) ⊆ A)
    (haA : a ∈ A) (hbA : b ∈ A) (hab : a ≤ b) (hIsub : Icc a b ⊆ Icc 0 (x + 1))
    (hmax : intervalDiscrepancy A a b = posDiscrepancy (A ∩ Icc 0 (x + 1))) :
    x + 1 - a < 3 + (b - a) := by
  by_contra hge
  rw [not_lt] at hge
  let w : ℝ := prevBlockReach A a
  let s : ℝ := b - a
  have hs0 : 0 ≤ s := sub_nonneg.mpr hab
  have ht_le : posDiscrepancy (A ∩ Icc 0 (x + 1)) ≤ s := posDiscrepancy_inter_le_sub hab hmax
  let C : Set ℝ := A ∩ Icc 1 (x - b - 1)
  have hCc : IsCompact C := hA.isCompact.inter_right isClosed_Icc
  have hCne : C.Nonempty := ⟨1, hmin.1, le_rfl, by linarith⟩
  let c : ℝ := sSup C
  have hc_mem : c ∈ C := hCc.sSup_mem hCne
  have hcA : c ∈ A := hc_mem.1
  have hc1 : 1 ≤ c := hc_mem.2.1
  have hc_ub : c ≤ x - b - 1 := hc_mem.2.2
  have hdj_c : Disjoint A (Ioo c (x - b - 1)) := by
    rw [Set.disjoint_left]
    intro r hrA ⟨hr1, hr2⟩
    have hrC : r ∈ C := ⟨hrA, by linarith, hr2.le⟩
    exact hr1.not_ge (le_csSup hCc.bddAbove hrC)
  have hclem := inter_sub_two_mul_le_sumsetGapSlack hA hAsf hmin hε hsub hab hIsub hmax hcA hc_ub
  have hcs_bound : volume.real (A ∩ Icc c (c + s)) ≤
      (s - posDiscrepancy (A ∩ Icc 0 (x + 1))) / 2 := by
    rcases le_or_gt (c + s) (x - b - 1) with hcs | hcs
    · rw [volume_real_inter_Icc_eq_zero_of_disjoint_Ioo
        (hdj_c.mono_right (Ioo_subset_Ioo_right hcs))]
      linarith
    · rw [volume_real_inter_Icc_add A hc_ub hcs.le,
        volume_real_inter_Icc_eq_zero_of_disjoint_Ioo hdj_c, zero_add]
      have hrefl := volume_real_inter_Icc_le_sdiff_sub_of_isSumFree hAsf
        (sub_one_mem hε hsub) (x - b - 1) (c + s)
      have hsdiff_sub : Icc ((x - 1) - (c + s)) ((x - 1) - (x - b - 1)) \ A ⊆ Icc a b \ A :=
        sdiff_subset_sdiff_left (Icc_subset_Icc (by dsimp only [s]; linarith) (by linarith))
      have hfin : volume (Icc a b \ A) ≠ ⊤ :=
        ne_top_of_le_ne_top (by simp : volume (Icc a b) ≠ ⊤) (measure_mono sdiff_subset)
      exact (hrefl.trans (measureReal_mono hsdiff_sub hfin)).trans_eq
        (volume_real_Icc_sdiff_eq_half_sub hA.measurableSet hab hmax)
  have htrim := half_add_sub_le_volume_real_inter_add_left hmax
    (leftEndDiscrepancy_nonneg hA.volume_ne_top c)
  have hm_fc := leftEndDiscrepancy_le_cumMeasure hA.measurableSet hAsf (by linarith : 0 ≤ c)
  have hgt := one_sub_add_slack_lt_cumMeasure_a_sub hA hAsf hmin hx1 hε hH hsub haA hbA hab
    hIsub hmax
  have hwineq := cumMeasure_a_sub_le_one_sub hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub hmax
  have hfc_gt : cumMeasure A (2 - w) < cumMeasure A c := by
    dsimp only [w, s] at hclem hcs_bound hwineq ⊢
    linarith
  have hc_gt_2w : 2 - w < c := by
    by_contra hle
    exact hfc_gt.not_ge (cumMeasure_mono A (not_lt.mp hle))
  have hy_lt_4w := sub_lt_four_sub_prevBlockReach_add hA hAsf hmin hx1 hε hH hsub haA hbA hab
    hIsub hmax
  dsimp only [w] at hc_gt_2w
  linarith

end

end Papers.arxiv_2607_06073
