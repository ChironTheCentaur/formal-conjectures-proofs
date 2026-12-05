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

public import FormalConjecturesProofs.Green3FGY.EndpointBoost
public import FormalConjecturesProofs.Green3FGY.ProductFreeReduction
public import FormalConjecturesProofs.Green3FGY.SumsetDiscrepancy

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Order.Compact
import FormalConjecturesProofs.Green3FGY.BrunnMinkowskiReal

/-!
# Discrepancy-Maximizing Interval Gaps and Leftward Position Bounds

Analysis of a discrepancy-maximizing interval $I = [a, b] \subseteq [0, x + 1]$ for a sum-free
finite union $A \subseteq \mathbb{R}$ of closed intervals with minimum $1$ around a local triple
cumulative-measure violation at $x \ge 1$. Establishes positive mass excess in $[x, x + 1]$,
the initial gap $[x - a, x + 1 - b]$ disjoint from $A$, the strict separation bounds $b < x$ and
$a < x - 1$, the length-at-least-$1$ gap $(u, v)$ around $x - a$, the boosted difference-set
corollary at $u$, the small-range endpoint comparison $v \le a$ and $3 f(b - 1)$ upper bound when
$x + 1 - a < 3 + (b - a)$, and the sharpened leftward bounds $b < x - 1$ and $a < x - 2$
(equivalently $x + 1 - a > 3$), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_06073.le_lastBefore`,
  `Papers.arxiv_2607_06073.firstAfter_le`,
  `Papers.arxiv_2607_06073.exists_isMax_intervalDiscrepancy_on_Icc`,
  `Papers.arxiv_2607_06073.hx_mem`,
  `Papers.arxiv_2607_06073.posDiscrepancy_inter_pos`,
  `Papers.arxiv_2607_06073.sub_lt_one`.
* `Papers.arxiv_2607_06073.two_mul_volume_real_inter_sub_posDiscrepancy_le_diff_inter`,
  `Papers.arxiv_2607_06073.one_sub_posDiscrepancy_lt_cumMeasure_sub`.
* `Papers.arxiv_2607_06073.disjoint_Icc_sub_one_sub_length`.
* `Papers.arxiv_2607_06073.right_endpoint_lt`,
  `Papers.arxiv_2607_06073.left_endpoint_lt_sub_one`.
* `Papers.arxiv_2607_06073.one_le_firstAfter_sub_lastBefore`,
  `Papers.arxiv_2607_06073.two_mul_cumMeasure_add_inter_le_diff`.
* `Papers.arxiv_2607_06073.firstAfter_le_left_endpoint_or_right_endpoint_le_lastBefore`,
  `Papers.arxiv_2607_06073.firstAfter_le_left_endpoint_of_lt`,
  `Papers.arxiv_2607_06073.three_mul_cumMeasure_sub_one_le`,
  `Papers.arxiv_2607_06073.cumMeasure_sub_one_add_two_mul_add_one_le`.
* `Papers.arxiv_2607_06073.right_endpoint_lt_sub_one`,
  `Papers.arxiv_2607_06073.left_endpoint_lt_sub_two`,
  `Papers.arxiv_2607_06073.three_lt_add_one_sub`.

## Source correspondence

`product_set_arxiv.tex` (`arXiv:2607.06073`):
* Maximizing-interval setup and basic consequences (`lines 967–975`):
  `exists_isMax_intervalDiscrepancy_on_Icc`, `sub_one_mem`, `add_one_mem`, `hx_mem`,
  `lt_triple_cumMeasure`, `one_le_left_endpoint`, `posDiscrepancy_inter_pos`, `sub_lt_one`,
  `left_endpoint_lt_right_endpoint`.
* Lemma `\label{fx+1-fx}` (`lines 980–994`):
  `two_mul_volume_real_inter_sub_posDiscrepancy_le_diff_inter`,
  `one_sub_posDiscrepancy_lt_cumMeasure_sub`.
* Lemma `\label{gapy}` (`lines 996–1009`): `disjoint_Icc_sub_one_sub_length`.
* Lemma $y > 1 + s$ / $b < x$ (`lines 1014–1051`):
  `right_endpoint_lt`, `one_add_sub_lt`.
* Lemma $y > 2$ / $a < x - 1$ (`lines 1053–1058`):
  `left_endpoint_lt_sub_one`, `two_lt_add_one_sub`.
* Gap endpoints $u, v$ around $y - 1 = x - a$ and Lemma `\label{y - 1 gap lem}`
  (`lines 1066–1099`): `le_lastBefore`, `firstAfter_le`, `lastBefore_sub_mem`,
  `one_le_lastBefore_sub`, `lastBefore_sub_lt`, `firstAfter_sub_mem`, `sub_lt_firstAfter_sub`,
  `firstAfter_sub_le_add_one`, `disjoint_Ioo_lastBefore_firstAfter_sub`,
  `cumMeasure_eq_lastBefore_of_mem_Icc`, `cumMeasure_firstAfter_eq_lastBefore`,
  `cumMeasure_sub_eq_lastBefore`, `one_le_firstAfter_sub_lastBefore`.
* Corollary `\label{another boost cor}` (`lines 1150–1169`):
  `two_mul_cumMeasure_add_inter_le_diff`.
* Lemma `\label{small case}` (`lines 1175–1195`):
  `firstAfter_le_left_endpoint_or_right_endpoint_le_lastBefore`,
  `firstAfter_le_left_endpoint_of_lt`.
* Corollary $3 f(b - 1)$ bound (`lines 1197–1242`):
  `three_mul_cumMeasure_sub_one_le`.
* Shared intermediate $f(x - 1) + 2 f(b + 1)$ bound (`lines 1253–1286, 1431–1435`):
  `cumMeasure_sub_one_add_two_mul_add_one_le`.
* Lemma $y > 2 + s$ / $b < x - 1$ (`lines 1249–1354`):
  `right_endpoint_lt_sub_one`, `two_add_sub_lt`.
* Lemma `\label{y > 3 lem}` (`lines 1360–1488`):
  `cumMeasure_add_one_sub_sub_lastBefore_le`, `left_endpoint_lt_sub_two`,
  `three_lt_add_one_sub`.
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

/-- Any `w ∈ A` with `w ≤ z` is bounded above by `lastBefore A z`. -/
lemma le_lastBefore {A : Set ℝ} {z w : ℝ} (hwA : w ∈ A) (hwz : w ≤ z) :
    w ≤ lastBefore A z := by
  rw [lastBefore_def]
  exact le_csSup ⟨z, fun _ h ↦ h.2⟩ ⟨hwA, hwz⟩

/-- Any `w ∈ A` with `z ≤ w` bounds `firstAfter A z` from above. -/
lemma firstAfter_le {A : Set ℝ} {z w : ℝ} (hwA : w ∈ A) (hzw : z ≤ w) :
    firstAfter A z ≤ w := by
  rw [firstAfter_def]
  exact csInf_le ⟨z, fun _ h ↦ h.2⟩ ⟨hwA, hzw⟩

/-! ### Attainment and standing properties of a discrepancy-maximizing interval -/

/-- For a finite closed-interval union `A` with least element `1` and `1 ≤ x`, there exists a
closed interval `[a, b] ⊆ [0, x + 1]` with endpoints `a, b ∈ A` attaining
`posDiscrepancy (A ∩ [0, x + 1])`. -/
theorem exists_isMax_intervalDiscrepancy_on_Icc {A : Set ℝ}
    (hA : IsFiniteClosedIntervalUnion A) (hmin : IsLeast A 1) {x : ℝ} (hx1 : 1 ≤ x) :
    ∃ a ∈ A, ∃ b ∈ A, a ≤ b ∧ Icc a b ⊆ Icc 0 (x + 1) ∧
      intervalDiscrepancy A a b = posDiscrepancy (A ∩ Icc 0 (x + 1)) := by
  let A₀ : Set ℝ := A ∩ Icc 0 (x + 1)
  have hA₀c : IsCompact A₀ := hA.isCompact.inter_right isClosed_Icc
  have hA₀ne : A₀.Nonempty := ⟨1, hmin.1, zero_le_one, by linarith⟩
  obtain ⟨a, ha, b, hb, hab, hmax₀⟩ := exists_isMax_intervalDiscrepancy_of_isCompact hA₀c hA₀ne
  have hIsub : Icc a b ⊆ Icc 0 (x + 1) := Icc_subset_Icc ha.2.1 hb.2.2
  have hinter : A ∩ Icc a b = A₀ ∩ Icc a b := by
    ext w
    exact ⟨fun ⟨hwA, hwa, hwb⟩ ↦ ⟨⟨hwA, hIsub ⟨hwa, hwb⟩⟩, hwa, hwb⟩,
      fun ⟨⟨hwA, _⟩, hwa, hwb⟩ ↦ ⟨hwA, hwa, hwb⟩⟩
  refine ⟨a, ha.1, b, hb.1, hab, hIsub, ?_⟩
  rw [intervalDiscrepancy_def, hinter, ← intervalDiscrepancy_def, hmax₀]

/-- Central-symmetry difference-set lower bound on `[0, q - p]`: for a finite closed-interval
union `A` and `[p, q] ⊆ [0, x + 1]`,
`|(A - A) ∩ [0, q - p]| ≥ 2 |A ∩ [p, q]| - d(A ∩ [0, x + 1])`. -/
theorem two_mul_volume_real_inter_sub_posDiscrepancy_le_diff_inter {A : Set ℝ}
    (hA : IsFiniteClosedIntervalUnion A) {x p q : ℝ} (hp0 : 0 ≤ p) (hqx : q ≤ x + 1) :
    2 * volume.real (A ∩ Icc p q) - posDiscrepancy (A ∩ Icc 0 (x + 1)) ≤
      volume.real ((A - A) ∩ Icc 0 (q - p)) := by
  have hA₀fin : volume (A ∩ Icc 0 (x + 1)) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp : volume (Icc 0 (x + 1)) ≠ ⊤) (measure_mono inter_subset_right)
  by_cases hBne : (A ∩ Icc p q).Nonempty
  · let B : Set ℝ := A ∩ Icc p q
    have hBu : IsFiniteClosedIntervalUnion B := hA.inter_Icc p q
    have hoff := volume_real_add_ge_of_posDiscrepancy_eq hBu hBu.neg hBne hBne.neg
      (posDiscrepancy_neg B).symm
    rw [volume_real_neg_eq_self, posDiscrepancy_neg, ← sub_eq_add_neg] at hoff
    have hBsubA₀ : B ⊆ A ∩ Icc 0 (x + 1) :=
      fun w ⟨hwA, hpw, hwq⟩ ↦ ⟨hwA, hp0.trans hpw, hwq.trans hqx⟩
    have hdB_le : posDiscrepancy B ≤ posDiscrepancy (A ∩ Icc 0 (x + 1)) :=
      posDiscrepancy_mono hBsubA₀ hA₀fin
    let D : Set ℝ := B - B
    have hDc : IsCompact D := by
      rw [show D = B + -B from sub_eq_add_neg B B]
      exact hBu.isCompact.add hBu.neg.isCompact
    have hD_sub : D ⊆ Icc (-(q - p)) (q - p) := by
      rintro z ⟨u, hu, v, hv, rfl⟩
      exact ⟨by linarith [hu.2.1, hv.2.2], by linarith [hu.2.2, hv.2.1]⟩
    have hD_symm : -D = D := by
      ext z
      simp only [Set.mem_neg, D, Set.mem_sub]
      exact ⟨fun ⟨u, hu, v, hv, h⟩ ↦ ⟨v, hv, u, hu, by linarith⟩,
        fun ⟨u, hu, v, hv, h⟩ ↦ ⟨v, hv, u, hu, by linarith⟩⟩
    have hD_pos : D ∩ Ici 0 = D ∩ Icc 0 (q - p) := by
      ext z
      exact ⟨fun ⟨hzD, hz0⟩ ↦ ⟨hzD, hz0, (hD_sub hzD).2⟩, fun ⟨hzD, hz0, _⟩ ↦ ⟨hzD, hz0⟩⟩
    have hD_neg : -(D \ Ici 0) = D ∩ Ioc 0 (q - p) := by
      ext z
      simp only [Set.mem_neg, Set.mem_sdiff, Set.mem_Ici, not_le, Set.mem_inter_iff, Set.mem_Ioc]
      constructor
      · rintro ⟨hz_neg, hz_lt⟩
        have hzD : z ∈ D := hD_symm ▸ Set.mem_neg.mpr hz_neg
        exact ⟨hzD, by linarith, (hD_sub hzD).2⟩
      · rintro ⟨hzD, hz0, _⟩
        have hnzD : -z ∈ D := hD_symm ▸ Set.mem_neg.mpr (by simpa using hzD)
        exact ⟨hnzD, by linarith⟩
    have hD_half : volume.real D = 2 * volume.real (D ∩ Icc 0 (q - p)) := by
      have hsp := measureReal_inter_add_sdiff (μ := volume) (s := D) (t := Ici 0)
        measurableSet_Ici hDc.measure_lt_top.ne
      have hv_neg : volume.real (D \ Ici 0) = volume.real (D ∩ Icc 0 (q - p)) := by
        rw [← volume_real_neg_eq_self, hD_neg, measureReal_def, volume_inter_Ioc_eq_Icc,
          ← measureReal_def]
      rw [hD_pos, hv_neg] at hsp
      linarith
    have hD_mono : volume.real (D ∩ Icc 0 (q - p)) ≤ volume.real ((A - A) ∩ Icc 0 (q - p)) := by
      refine measureReal_mono (inter_subset_inter_left _ (sub_subset_sub inter_subset_left
        inter_subset_left)) ?_
      exact ne_top_of_le_ne_top (by simp : volume (Icc 0 (q - p)) ≠ ⊤)
        (measure_mono inter_subset_right)
    dsimp only [B, D] at hoff hdB_le hD_half hD_mono
    linarith
  · rw [Set.not_nonempty_iff_eq_empty.mp hBne]
    simp only [measureReal_empty, mul_zero, zero_sub]
    linarith [posDiscrepancy_nonneg hA₀fin,
      measureReal_nonneg (μ := volume) (s := (A - A) ∩ Icc 0 (q - p))]

section

variable {A : Set ℝ} {x ε a b : ℝ}

/-- Membership `x - 1 ∈ A` from the interval-neighborhood inclusion around `x - 1`. -/
lemma sub_one_mem (hε : 0 < ε)
    (hsub : Icc (x - 1 - ε) (x - 1 + ε) ∪ Icc (x + 1 - ε) (x + 1 + ε) ⊆ A) :
    x - 1 ∈ A :=
  hsub (Or.inl ⟨by linarith, by linarith⟩)

/-- Membership `x + 1 ∈ A` from the interval-neighborhood inclusion around `x + 1`. -/
lemma add_one_mem (hε : 0 < ε)
    (hsub : Icc (x - 1 - ε) (x - 1 + ε) ∪ Icc (x + 1 - ε) (x + 1 + ε) ⊆ A) :
    x + 1 ∈ A :=
  hsub (Or.inr ⟨by linarith, by linarith⟩)

/-- Both shifted points `x - 1` and `x + 1` belong to `A`. -/
lemma hx_mem (hε : 0 < ε)
    (hsub : Icc (x - 1 - ε) (x - 1 + ε) ∪ Icc (x + 1 - ε) (x + 1 + ε) ⊆ A) :
    x - 1 ∈ A ∧ x + 1 ∈ A :=
  ⟨sub_one_mem hε hsub, add_one_mem hε hsub⟩

/-- Strict triple cumulative-measure inequality at the center point `x`. -/
lemma lt_triple_cumMeasure (hε : 0 < ε)
    (hH : ∀ w ∈ Icc (x - ε) (x + ε),
      w < cumMeasure A (w - 1) + cumMeasure A w + cumMeasure A (w + 1)) :
    x < cumMeasure A (x - 1) + cumMeasure A x + cumMeasure A (x + 1) :=
  hH x ⟨by linarith, by linarith⟩

/-- The left endpoint `a` of the maximizing interval satisfies `1 ≤ a`. -/
lemma one_le_left_endpoint (hmin : IsLeast A 1) (haA : a ∈ A) : 1 ≤ a :=
  hmin.2 haA

/-- Strictly positive discrepancy `0 < d(A ∩ [0, x + 1])`. -/
theorem posDiscrepancy_inter_pos (hx1 : 1 ≤ x) (hε : 0 < ε)
    (hsub : Icc (x - 1 - ε) (x - 1 + ε) ∪ Icc (x + 1 - ε) (x + 1 + ε) ⊆ A) :
    0 < posDiscrepancy (A ∩ Icc 0 (x + 1)) := by
  let δ : ℝ := min ε 1
  have hδ : 0 < δ := lt_min hε zero_lt_one
  have hδ_ε : δ ≤ ε := min_le_left _ _
  have hδ_1 : δ ≤ 1 := min_le_right _ _
  have hinter : (A ∩ Icc 0 (x + 1)) ∩ Icc (x + 1 - δ) (x + 1) = Icc (x + 1 - δ) (x + 1) := by
    refine inter_eq_right.mpr fun w ⟨hw1, hw2⟩ ↦ ⟨?_, by linarith, hw2⟩
    exact hsub (Or.inr ⟨by linarith, by linarith⟩)
  have hfin : volume (A ∩ Icc 0 (x + 1)) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp : volume (Icc 0 (x + 1)) ≠ ⊤) (measure_mono inter_subset_right)
  have hle := intervalDiscrepancy_le_posDiscrepancy hfin (by linarith : x + 1 - δ ≤ x + 1)
  rw [intervalDiscrepancy_def, hinter, Real.volume_real_Icc_of_le (by linarith)] at hle
  linarith

/-- Any interval `[a, b] ⊆ [0, x + 1]` attaining `posDiscrepancy (A ∩ [0, x + 1])` has length
strictly less than `1`. -/
theorem sub_lt_one (hA : IsFiniteClosedIntervalUnion A) (hAsf : Set.IsSumFree A)
    (hmin : IsLeast A 1) (hIsub : Icc a b ⊆ Icc 0 (x + 1))
    (hmax : intervalDiscrepancy A a b = posDiscrepancy (A ∩ Icc 0 (x + 1))) :
    b - a < 1 := by
  let A₀ : Set ℝ := A ∩ Icc 0 (x + 1)
  have hA₀c : IsCompact A₀ := hA.isCompact.inter_right isClosed_Icc
  have hdisj : Disjoint A₀ ((· - 1) '' A₀) := by
    rw [Set.disjoint_left]
    rintro z hz ⟨w, hw, hwz⟩
    have hzw : z + 1 = w := by linarith
    exact hAsf hz.1 hmin.1 (hzw ▸ hw.1)
  have hinter : A₀ ∩ Icc a b = A ∩ Icc a b := by
    ext w
    exact ⟨fun ⟨⟨hwA, _⟩, hwa, hwb⟩ ↦ ⟨hwA, hwa, hwb⟩,
      fun ⟨hwA, hwa, hwb⟩ ↦ ⟨⟨hwA, hIsub ⟨hwa, hwb⟩⟩, hwa, hwb⟩⟩
  have hmax₀ : intervalDiscrepancy A₀ a b = posDiscrepancy A₀ := by
    rw [intervalDiscrepancy_def, hinter, ← intervalDiscrepancy_def, hmax]
  exact sub_lt_one_of_isMax_intervalDiscrepancy hA₀c hdisj hmax₀

/-- Strict endpoint inequality `a < b` for the discrepancy-maximizing interval. -/
lemma left_endpoint_lt_right_endpoint (hx1 : 1 ≤ x) (hε : 0 < ε)
    (hsub : Icc (x - 1 - ε) (x - 1 + ε) ∪ Icc (x + 1 - ε) (x + 1 + ε) ⊆ A)
    (hab : a ≤ b)
    (hmax : intervalDiscrepancy A a b = posDiscrepancy (A ∩ Icc 0 (x + 1))) :
    a < b := by
  have hpos := posDiscrepancy_inter_pos hx1 hε hsub
  have hle := posDiscrepancy_inter_le_sub hab hmax
  linarith

/-! ### Excess mass in `[x, x + 1]` and the initial gap `[x - a, x + 1 - b]` -/

/-- Mass excess inequality $f(x + 1) - f(x) > 1 - d(A \cap [0, x + 1])$. -/
theorem one_sub_posDiscrepancy_lt_cumMeasure_sub (hA : IsFiniteClosedIntervalUnion A)
    (hAsf : Set.IsSumFree A) (hmin : IsLeast A 1) (hx1 : 1 ≤ x) (hε : 0 < ε)
    (hH : ∀ w ∈ Icc (x - ε) (x + ε),
      w < cumMeasure A (w - 1) + cumMeasure A w + cumMeasure A (w + 1)) :
    1 - posDiscrepancy (A ∩ Icc 0 (x + 1)) < cumMeasure A (x + 1) - cumMeasure A x := by
  have hdiff := two_mul_volume_real_inter_sub_posDiscrepancy_le_diff_inter hA (x := x)
    (p := 1) (q := x) zero_le_one (by linarith)
  rw [← cumMeasure_eq_volume_real_inter_Icc_of_forall_ge zero_le_one (fun w hw ↦ hmin.2 hw) hx1]
    at hdiff
  have hsf := volume_real_diff_inter_add_inter_le hA.isCompact hAsf (by linarith : 0 ≤ x - 1)
  rw [← cumMeasure_def A (x - 1)] at hsf
  have htrip := lt_triple_cumMeasure hε hH
  linarith

/-- Disjointness of `A` from `[x - a, x + 1 - b]` (`A ∩ [y - 1, y - s] = ∅`). -/
theorem disjoint_Icc_sub_one_sub_length (hA : IsFiniteClosedIntervalUnion A)
    (hAsf : Set.IsSumFree A) (hmin : IsLeast A 1) (hx1 : 1 ≤ x) (hε : 0 < ε)
    (hH : ∀ w ∈ Icc (x - ε) (x + ε),
      w < cumMeasure A (w - 1) + cumMeasure A w + cumMeasure A (w + 1))
    (hab : a ≤ b)
    (hmax : intervalDiscrepancy A a b = posDiscrepancy (A ∩ Icc 0 (x + 1))) :
    Disjoint A (Icc (x - a) (x + 1 - b)) := by
  rw [Set.disjoint_left]
  intro r hrA ⟨hr1, hr2⟩
  have hvadd := volume_real_inter_Icc_le_sdiff_add_of_isSumFree hAsf hrA a b
  have hsub_sdiff : Icc (r + a) (r + b) \ A ⊆ Icc x (x + 1) \ A :=
    sdiff_subset_sdiff_left (Icc_subset_Icc (by linarith) (by linarith))
  have hfin : volume (Icc x (x + 1) \ A) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp : volume (Icc x (x + 1)) ≠ ⊤) (measure_mono sdiff_subset)
  have hm := hvadd.trans (measureReal_mono hsub_sdiff hfin)
  have hsplit := measureReal_inter_add_sdiff (μ := volume) (s := Icc x (x + 1)) (t := A)
    hA.measurableSet (by simp)
  rw [inter_comm, Real.volume_real_Icc_of_le (by linarith),
    ← cumMeasure_sub_eq_volume_real_inter_Icc A (by linarith : 0 ≤ x) (by linarith)] at hsplit
  have hmass := volume_real_inter_Icc_eq_half_add hmax
  have htle := posDiscrepancy_inter_le_sub hab hmax
  have hgt := one_sub_posDiscrepancy_lt_cumMeasure_sub hA hAsf hmin hx1 hε hH
  linarith

/-! ### Pushing the maximizing interval away from `x` and the length-`1` gap around `x - a` -/

/-- The right endpoint of the maximizing interval satisfies `b < x`. -/
theorem right_endpoint_lt (hA : IsFiniteClosedIntervalUnion A) (hAsf : Set.IsSumFree A)
    (hmin : IsLeast A 1) (hx1 : 1 ≤ x) (hε : 0 < ε)
    (hH : ∀ w ∈ Icc (x - ε) (x + ε),
      w < cumMeasure A (w - 1) + cumMeasure A w + cumMeasure A (w + 1))
    (hab : a ≤ b) (hIsub : Icc a b ⊆ Icc 0 (x + 1))
    (hmax : intervalDiscrepancy A a b = posDiscrepancy (A ∩ Icc 0 (x + 1))) :
    b < x := by
  by_contra hbx
  rw [not_lt] at hbx
  have hb_le : b ≤ x + 1 := (hIsub ⟨hab, le_rfl⟩).2
  have htrip := lt_triple_cumMeasure hε hH
  rcases le_or_gt 2 b with hb2 | hb2
  · have hb1_0 : leftEndDiscrepancy A (b - 1) = 0 :=
      leftEndDiscrepancy_eq_zero_of_mem hA hAsf (by linarith) (by linarith) hab hIsub hmax
        (Or.inr (by ring_nf; exact hmin.1))
    have hdiff := two_mul_volume_real_inter_le_diff_inter_of_eq_zero hA hab hIsub hmax
      zero_le_one (by linarith : b - 1 ≤ x + 1) hb1_0
    rw [show b - (b - 1) = 1 by ring] at hdiff
    have hsf := volume_real_diff_inter_add_inter_le hA.isCompact hAsf (by linarith : 1 ≤ b - 1)
    have hcum_b1 := cumMeasure_eq_volume_real_inter_Icc_of_forall_ge zero_le_one
      (fun w hw ↦ hmin.2 hw) (by linarith : 1 ≤ b - 1)
    have h3fb1 : 3 * cumMeasure A (b - 1) ≤ b - 2 := by linarith
    have hfb1_nn : 0 ≤ cumMeasure A (b - 1) := cumMeasure_nonneg A (b - 1)
    have hlen2 := volume_real_inter_Icc_le_one_of_isSumFree hA.measurableSet hAsf hmin.1
      (a := b - 1) (b := x + 1) (by linarith)
    rw [← cumMeasure_sub_eq_volume_real_inter_Icc A (by linarith : 0 ≤ b - 1) (by linarith)]
      at hlen2
    have hfx_le := cumMeasure_sub_le A (by linarith : b - 1 ≤ x)
    have hfxm1_le := cumMeasure_mono A (by linarith : x - 1 ≤ b - 1)
    linarith
  · have hfxm1 : cumMeasure A (x - 1) = 0 :=
      cumMeasure_eq_zero_of_forall_ge zero_le_one (fun w hw ↦ hmin.2 hw) (by linarith)
    have hf1 : cumMeasure A 1 = 0 :=
      cumMeasure_eq_zero_of_forall_ge zero_le_one (fun w hw ↦ hmin.2 hw) le_rfl
    have hfx : cumMeasure A x ≤ x - 1 := by
      have h := cumMeasure_sub_le A hx1
      linarith
    have hfxp1 : cumMeasure A (x + 1) ≤ 1 := by
      rw [cumMeasure_eq_volume_real_inter_Icc_of_forall_ge zero_le_one (fun w hw ↦ hmin.2 hw)
        (by linarith : 1 ≤ x + 1)]
      exact volume_real_inter_Icc_le_one_of_isSumFree hA.measurableSet hAsf hmin.1 (by linarith)
    linarith

/-- Equivalent distance formulation $1 + (b - a) < x + 1 - a$ ($y > 1 + s$) of `b < x`. -/
theorem one_add_sub_lt (hA : IsFiniteClosedIntervalUnion A) (hAsf : Set.IsSumFree A)
    (hmin : IsLeast A 1) (hx1 : 1 ≤ x) (hε : 0 < ε)
    (hH : ∀ w ∈ Icc (x - ε) (x + ε),
      w < cumMeasure A (w - 1) + cumMeasure A w + cumMeasure A (w + 1))
    (hab : a ≤ b) (hIsub : Icc a b ⊆ Icc 0 (x + 1))
    (hmax : intervalDiscrepancy A a b = posDiscrepancy (A ∩ Icc 0 (x + 1))) :
    1 + (b - a) < x + 1 - a := by
  have hb := right_endpoint_lt hA hAsf hmin hx1 hε hH hab hIsub hmax
  linarith

/-- The left endpoint of the maximizing interval satisfies `a < x - 1`. -/
theorem left_endpoint_lt_sub_one (hA : IsFiniteClosedIntervalUnion A) (hAsf : Set.IsSumFree A)
    (hmin : IsLeast A 1) (hx1 : 1 ≤ x) (hε : 0 < ε)
    (hH : ∀ w ∈ Icc (x - ε) (x + ε),
      w < cumMeasure A (w - 1) + cumMeasure A w + cumMeasure A (w + 1))
    (hab : a ≤ b) (hIsub : Icc a b ⊆ Icc 0 (x + 1))
    (hmax : intervalDiscrepancy A a b = posDiscrepancy (A ∩ Icc 0 (x + 1))) :
    a < x - 1 := by
  by_contra hax
  rw [not_lt] at hax
  have hb := right_endpoint_lt hA hAsf hmin hx1 hε hH hab hIsub hmax
  have hdj := disjoint_Icc_sub_one_sub_length hA hAsf hmin hx1 hε hH hab hmax
  exact Set.disjoint_left.mp hdj hmin.1 ⟨by linarith, by linarith⟩

/-- Equivalent distance formulation $2 < x + 1 - a$ ($y > 2$) of `a < x - 1`. -/
theorem two_lt_add_one_sub (hA : IsFiniteClosedIntervalUnion A) (hAsf : Set.IsSumFree A)
    (hmin : IsLeast A 1) (hx1 : 1 ≤ x) (hε : 0 < ε)
    (hH : ∀ w ∈ Icc (x - ε) (x + ε),
      w < cumMeasure A (w - 1) + cumMeasure A w + cumMeasure A (w + 1))
    (hab : a ≤ b) (hIsub : Icc a b ⊆ Icc 0 (x + 1))
    (hmax : intervalDiscrepancy A a b = posDiscrepancy (A ∩ Icc 0 (x + 1))) :
    2 < x + 1 - a := by
  have ha := left_endpoint_lt_sub_one hA hAsf hmin hx1 hε hH hab hIsub hmax
  linarith

/-- `lastBefore A (x - a)` belongs to `A`. -/
lemma lastBefore_sub_mem (hA : IsFiniteClosedIntervalUnion A) (hAsf : Set.IsSumFree A)
    (hmin : IsLeast A 1) (hx1 : 1 ≤ x) (hε : 0 < ε)
    (hH : ∀ w ∈ Icc (x - ε) (x + ε),
      w < cumMeasure A (w - 1) + cumMeasure A w + cumMeasure A (w + 1))
    (hab : a ≤ b) (hIsub : Icc a b ⊆ Icc 0 (x + 1))
    (hmax : intervalDiscrepancy A a b = posDiscrepancy (A ∩ Icc 0 (x + 1))) :
    lastBefore A (x - a) ∈ A := by
  have ha := left_endpoint_lt_sub_one hA hAsf hmin hx1 hε hH hab hIsub hmax
  exact (lastBefore_mem_and_le hA.isClosed ⟨1, hmin.1, mem_Iic.mpr (by linarith)⟩).1

/-- Lower bound `1 ≤ lastBefore A (x - a)`. -/
lemma one_le_lastBefore_sub (hA : IsFiniteClosedIntervalUnion A) (hAsf : Set.IsSumFree A)
    (hmin : IsLeast A 1) (hx1 : 1 ≤ x) (hε : 0 < ε)
    (hH : ∀ w ∈ Icc (x - ε) (x + ε),
      w < cumMeasure A (w - 1) + cumMeasure A w + cumMeasure A (w + 1))
    (hab : a ≤ b) (hIsub : Icc a b ⊆ Icc 0 (x + 1))
    (hmax : intervalDiscrepancy A a b = posDiscrepancy (A ∩ Icc 0 (x + 1))) :
    1 ≤ lastBefore A (x - a) :=
  hmin.2 (lastBefore_sub_mem hA hAsf hmin hx1 hε hH hab hIsub hmax)

/-- Strict upper bound `lastBefore A (x - a) < x - a`. -/
lemma lastBefore_sub_lt (hA : IsFiniteClosedIntervalUnion A) (hAsf : Set.IsSumFree A)
    (hmin : IsLeast A 1) (hx1 : 1 ≤ x) (hε : 0 < ε)
    (hH : ∀ w ∈ Icc (x - ε) (x + ε),
      w < cumMeasure A (w - 1) + cumMeasure A w + cumMeasure A (w + 1))
    (hab : a ≤ b) (hIsub : Icc a b ⊆ Icc 0 (x + 1))
    (hmax : intervalDiscrepancy A a b = posDiscrepancy (A ∩ Icc 0 (x + 1))) :
    lastBefore A (x - a) < x - a := by
  have ha := left_endpoint_lt_sub_one hA hAsf hmin hx1 hε hH hab hIsub hmax
  have hle := (lastBefore_mem_and_le (z := x - a) hA.isClosed
    ⟨1, hmin.1, mem_Iic.mpr (by linarith)⟩).2
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have huA : x - a ∈ A := heq ▸ lastBefore_sub_mem hA hAsf hmin hx1 hε hH hab hIsub hmax
  have hs1 := sub_lt_one hA hAsf hmin hIsub hmax
  exact Set.disjoint_left.mp
    (disjoint_Icc_sub_one_sub_length hA hAsf hmin hx1 hε hH hab hmax) huA
    ⟨le_rfl, by linarith⟩

/-- `firstAfter A (x - a)` belongs to `A`. -/
lemma firstAfter_sub_mem (hA : IsFiniteClosedIntervalUnion A) (hmin : IsLeast A 1)
    (hε : 0 < ε)
    (hsub : Icc (x - 1 - ε) (x - 1 + ε) ∪ Icc (x + 1 - ε) (x + 1 + ε) ⊆ A)
    (haA : a ∈ A) :
    firstAfter A (x - a) ∈ A := by
  have ha1 := one_le_left_endpoint hmin haA
  exact (firstAfter_mem_and_ge hA.isClosed
    ⟨x + 1, add_one_mem hε hsub, mem_Ici.mpr (by linarith)⟩).1

/-- Strict lower bound `x + 1 - b < firstAfter A (x - a)`. -/
lemma sub_lt_firstAfter_sub (hA : IsFiniteClosedIntervalUnion A) (hAsf : Set.IsSumFree A)
    (hmin : IsLeast A 1) (hx1 : 1 ≤ x) (hε : 0 < ε)
    (hH : ∀ w ∈ Icc (x - ε) (x + ε),
      w < cumMeasure A (w - 1) + cumMeasure A w + cumMeasure A (w + 1))
    (hsub : Icc (x - 1 - ε) (x - 1 + ε) ∪ Icc (x + 1 - ε) (x + 1 + ε) ⊆ A)
    (haA : a ∈ A) (hab : a ≤ b)
    (hmax : intervalDiscrepancy A a b = posDiscrepancy (A ∩ Icc 0 (x + 1))) :
    x + 1 - b < firstAfter A (x - a) := by
  have ha1 := one_le_left_endpoint hmin haA
  have hge := (firstAfter_mem_and_ge (z := x - a) hA.isClosed
    ⟨x + 1, add_one_mem hε hsub, mem_Ici.mpr (by linarith)⟩).2
  by_contra hle
  rw [not_lt] at hle
  have hvA := firstAfter_sub_mem hA hmin hε hsub haA
  exact Set.disjoint_left.mp
    (disjoint_Icc_sub_one_sub_length hA hAsf hmin hx1 hε hH hab hmax) hvA ⟨hge, hle⟩

/-- Upper bound `firstAfter A (x - a) ≤ x + 1`. -/
lemma firstAfter_sub_le_add_one (hmin : IsLeast A 1) (hε : 0 < ε)
    (hsub : Icc (x - 1 - ε) (x - 1 + ε) ∪ Icc (x + 1 - ε) (x + 1 + ε) ⊆ A)
    (haA : a ∈ A) :
    firstAfter A (x - a) ≤ x + 1 := by
  have ha1 := one_le_left_endpoint hmin haA
  exact firstAfter_le (add_one_mem hε hsub) (by linarith)

/-- The open gap `(lastBefore A (x - a), firstAfter A (x - a))` is disjoint from `A`. -/
lemma disjoint_Ioo_lastBefore_firstAfter_sub :
    Disjoint A (Ioo (lastBefore A (x - a)) (firstAfter A (x - a))) := by
  rw [Set.disjoint_left]
  exact fun _ hwA hwI ↦ notMem_of_mem_Ioo_lastBefore_firstAfter hwI hwA

/-- Constant cumulative measure across `[lastBefore A (x - a), firstAfter A (x - a)]`. -/
lemma cumMeasure_eq_lastBefore_of_mem_Icc (hA : IsFiniteClosedIntervalUnion A)
    (hAsf : Set.IsSumFree A) (hmin : IsLeast A 1) (hx1 : 1 ≤ x) (hε : 0 < ε)
    (hH : ∀ w ∈ Icc (x - ε) (x + ε),
      w < cumMeasure A (w - 1) + cumMeasure A w + cumMeasure A (w + 1))
    (hab : a ≤ b) (hIsub : Icc a b ⊆ Icc 0 (x + 1))
    (hmax : intervalDiscrepancy A a b = posDiscrepancy (A ∩ Icc 0 (x + 1))) {w : ℝ}
    (hw : w ∈ Icc (lastBefore A (x - a)) (firstAfter A (x - a))) :
    cumMeasure A w = cumMeasure A (lastBefore A (x - a)) := by
  have hu1 := one_le_lastBefore_sub hA hAsf hmin hx1 hε hH hab hIsub hmax
  have hdj : Disjoint A (Ioo (lastBefore A (x - a)) w) :=
    (disjoint_Ioo_lastBefore_firstAfter_sub (A := A) (x := x) (a := a)).mono_right
      (Ioo_subset_Ioo_right hw.2)
  have hsub_eq := cumMeasure_sub_eq_volume_real_inter_Icc A (by linarith) hw.1
  rw [volume_real_inter_Icc_eq_zero_of_disjoint_Ioo hdj] at hsub_eq
  linarith

/-- Equality `f(firstAfter A (x - a)) = f(lastBefore A (x - a))`. -/
lemma cumMeasure_firstAfter_eq_lastBefore (hA : IsFiniteClosedIntervalUnion A)
    (hAsf : Set.IsSumFree A) (hmin : IsLeast A 1) (hx1 : 1 ≤ x) (hε : 0 < ε)
    (hH : ∀ w ∈ Icc (x - ε) (x + ε),
      w < cumMeasure A (w - 1) + cumMeasure A w + cumMeasure A (w + 1))
    (hsub : Icc (x - 1 - ε) (x - 1 + ε) ∪ Icc (x + 1 - ε) (x + 1 + ε) ⊆ A)
    (haA : a ∈ A) (hab : a ≤ b) (hIsub : Icc a b ⊆ Icc 0 (x + 1))
    (hmax : intervalDiscrepancy A a b = posDiscrepancy (A ∩ Icc 0 (x + 1))) :
    cumMeasure A (firstAfter A (x - a)) = cumMeasure A (lastBefore A (x - a)) := by
  have hu := lastBefore_sub_lt hA hAsf hmin hx1 hε hH hab hIsub hmax
  have hv := sub_lt_firstAfter_sub hA hAsf hmin hx1 hε hH hsub haA hab hmax
  have hs1 := sub_lt_one hA hAsf hmin hIsub hmax
  exact cumMeasure_eq_lastBefore_of_mem_Icc hA hAsf hmin hx1 hε hH hab hIsub hmax
    ⟨by linarith, le_rfl⟩

/-- Equality `f(x - a) = f(lastBefore A (x - a))`. -/
lemma cumMeasure_sub_eq_lastBefore (hA : IsFiniteClosedIntervalUnion A)
    (hAsf : Set.IsSumFree A) (hmin : IsLeast A 1) (hx1 : 1 ≤ x) (hε : 0 < ε)
    (hH : ∀ w ∈ Icc (x - ε) (x + ε),
      w < cumMeasure A (w - 1) + cumMeasure A w + cumMeasure A (w + 1))
    (hsub : Icc (x - 1 - ε) (x - 1 + ε) ∪ Icc (x + 1 - ε) (x + 1 + ε) ⊆ A)
    (haA : a ∈ A) (hab : a ≤ b) (hIsub : Icc a b ⊆ Icc 0 (x + 1))
    (hmax : intervalDiscrepancy A a b = posDiscrepancy (A ∩ Icc 0 (x + 1))) :
    cumMeasure A (x - a) = cumMeasure A (lastBefore A (x - a)) := by
  have hu := lastBefore_sub_lt hA hAsf hmin hx1 hε hH hab hIsub hmax
  have hv := sub_lt_firstAfter_sub hA hAsf hmin hx1 hε hH hsub haA hab hmax
  have hs1 := sub_lt_one hA hAsf hmin hIsub hmax
  exact cumMeasure_eq_lastBefore_of_mem_Icc hA hAsf hmin hx1 hε hH hab hIsub hmax
    ⟨hu.le, by linarith⟩

/-- The gap around `x - a` has length at least `1`:
`1 ≤ firstAfter A (x - a) - lastBefore A (x - a)`. -/
theorem one_le_firstAfter_sub_lastBefore (hA : IsFiniteClosedIntervalUnion A)
    (hAsf : Set.IsSumFree A) (hmin : IsLeast A 1) (hx1 : 1 ≤ x) (hε : 0 < ε)
    (hH : ∀ w ∈ Icc (x - ε) (x + ε),
      w < cumMeasure A (w - 1) + cumMeasure A w + cumMeasure A (w + 1))
    (hsub : Icc (x - 1 - ε) (x - 1 + ε) ∪ Icc (x + 1 - ε) (x + 1 + ε) ⊆ A)
    (haA : a ∈ A) (hab : a ≤ b) (hIsub : Icc a b ⊆ Icc 0 (x + 1))
    (hmax : intervalDiscrepancy A a b = posDiscrepancy (A ∩ Icc 0 (x + 1))) :
    1 ≤ firstAfter A (x - a) - lastBefore A (x - a) := by
  let u : ℝ := lastBefore A (x - a)
  let v : ℝ := firstAfter A (x - a)
  by_contra hlt
  rw [not_le] at hlt
  have huA : u ∈ A := lastBefore_sub_mem hA hAsf hmin hx1 hε hH hab hIsub hmax
  have hvA : v ∈ A := firstAfter_sub_mem hA hmin hε hsub haA
  have hu_lt : u < x - a := lastBefore_sub_lt hA hAsf hmin hx1 hε hH hab hIsub hmax
  have hv_gt : x + 1 - b < v := sub_lt_firstAfter_sub hA hAsf hmin hx1 hε hH hsub haA hab hmax
  have hs1 : b - a < 1 := sub_lt_one hA hAsf hmin hIsub hmax
  let U : Set ℝ := Icc x (x + 1) \ (Icc (a + u) (b + u) ∪ Icc (a + v) (b + v))
  let K : Set ℝ := Icc a b \ A
  have hcov : A ∩ Icc x (x + 1) ⊆ U ∪ ((u +ᵥ K) ∪ (v +ᵥ K)) := by
    intro w ⟨hwA, hwx1, hwx2⟩
    by_cases hwu : w ∈ Icc (a + u) (b + u)
    · refine Or.inr (Or.inl ⟨w - u, ⟨⟨by linarith [hwu.1], by linarith [hwu.2]⟩, fun hmem ↦ ?_⟩,
        by simp⟩)
      exact hAsf huA hmem (by ring_nf; exact hwA)
    · by_cases hwv : w ∈ Icc (a + v) (b + v)
      · refine Or.inr (Or.inr ⟨w - v, ⟨⟨by linarith [hwv.1], by linarith [hwv.2]⟩,
          fun hmem ↦ ?_⟩, by simp⟩)
        exact hAsf hvA hmem (by ring_nf; exact hwA)
      · exact Or.inl ⟨⟨hwx1, hwx2⟩, fun h ↦ h.elim hwu hwv⟩
  have hUfin : volume U ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp : volume (Icc x (x + 1)) ≠ ⊤) (measure_mono sdiff_subset)
  have hKfin : volume K ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp : volume (Icc a b) ≠ ⊤) (measure_mono sdiff_subset)
  have huKfin : volume (u +ᵥ K) ≠ ⊤ := by rwa [measure_vadd]
  have hvKfin : volume (v +ᵥ K) ≠ ⊤ := by rwa [measure_vadd]
  have hKKfin : volume ((u +ᵥ K) ∪ (v +ᵥ K)) ≠ ⊤ :=
    ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨huKfin.lt_top, hvKfin.lt_top⟩)).ne
  have hall_fin : volume (U ∪ ((u +ᵥ K) ∪ (v +ᵥ K))) ≠ ⊤ :=
    ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨hUfin.lt_top, hKKfin.lt_top⟩)).ne
  have hm1 := (measureReal_mono hcov hall_fin).trans (measureReal_union_le U _)
  have hm2 := measureReal_union_le (μ := volume) (u +ᵥ K) (v +ᵥ K)
  rw [measureReal_def (s := u +ᵥ K), measure_vadd, ← measureReal_def,
    measureReal_def (s := v +ᵥ K), measure_vadd, ← measureReal_def] at hm2
  have hKvol : volume.real K = (b - a - posDiscrepancy (A ∩ Icc 0 (x + 1))) / 2 :=
    volume_real_Icc_sdiff_eq_half_sub hA.measurableSet hab hmax
  have hfx_sub := cumMeasure_sub_eq_volume_real_inter_Icc A (by linarith : 0 ≤ x)
    (by linarith : x ≤ x + 1)
  have hgt := one_sub_posDiscrepancy_lt_cumMeasure_sub hA hAsf hmin hx1 hε hH
  have hU_gt : 1 - (b - a) < volume.real U := by linarith
  have hU_sub : U ⊆ Icc (b + u) (a + v) := by
    intro w ⟨⟨hwx1, hwx2⟩, hnot⟩
    have hnot1 : ¬ (a + u ≤ w ∧ w ≤ b + u) := fun h ↦ hnot (Or.inl h)
    have hnot2 : ¬ (a + v ≤ w ∧ w ≤ b + v) := fun h ↦ hnot (Or.inr h)
    refine ⟨?_, ?_⟩
    · by_contra hle1
      exact hnot1 ⟨by dsimp only [u, v] at *; linarith, (not_le.mp hle1).le⟩
    · by_contra hle2
      exact hnot2 ⟨(not_le.mp hle2).le, by dsimp only [u, v] at *; linarith⟩
  have hU_le := measureReal_mono hU_sub (by simp : volume (Icc (b + u) (a + v)) ≠ ⊤)
  rcases lt_or_ge (a + v) (b + u) with h_emp | h_nonemp
  · rw [Icc_eq_empty_of_lt h_emp, measureReal_empty] at hU_le
    linarith
  · rw [Real.volume_real_Icc_of_le h_nonemp] at hU_le
    dsimp only [u, v] at hlt hU_le
    linarith

/-- Strengthened difference-set boost at `u = lastBefore A (x - a)`: when `m_A^-(d) = 0` and
`u + (b - a) ≤ d ≤ x + 1`,
`|(A - A) ∩ [b - d, b - 1]| ≥ 2 f(d) + |A ∩ [a, b - m_A^-(u)]|`. -/
theorem two_mul_cumMeasure_add_inter_le_diff (hA : IsFiniteClosedIntervalUnion A)
    (hAsf : Set.IsSumFree A) (hmin : IsLeast A 1) (hx1 : 1 ≤ x) (hε : 0 < ε)
    (hH : ∀ w ∈ Icc (x - ε) (x + ε),
      w < cumMeasure A (w - 1) + cumMeasure A w + cumMeasure A (w + 1))
    (hsub : Icc (x - 1 - ε) (x - 1 + ε) ∪ Icc (x + 1 - ε) (x + 1 + ε) ⊆ A)
    (haA : a ∈ A) (hab : a ≤ b) (hIsub : Icc a b ⊆ Icc 0 (x + 1))
    (hmax : intervalDiscrepancy A a b = posDiscrepancy (A ∩ Icc 0 (x + 1))) {d : ℝ}
    (hd0 : leftEndDiscrepancy A d = 0)
    (hdu : lastBefore A (x - a) + (b - a) ≤ d) (hdx : d ≤ x + 1) :
    2 * cumMeasure A d +
        volume.real (A ∩ Icc a (b - leftEndDiscrepancy A (lastBefore A (x - a)))) ≤
      volume.real ((A - A) ∩ Icc (b - d) (b - 1)) := by
  let u : ℝ := lastBefore A (x - a)
  let v : ℝ := firstAfter A (x - a)
  have huA : u ∈ A := lastBefore_sub_mem hA hAsf hmin hx1 hε hH hab hIsub hmax
  have hboost := two_mul_cumMeasure_add_inter_sub_le_diff hA hAsf (fun w hw ↦ hmin.2 hw)
    hab hIsub hmax hd0 hdx huA (by dsimp only [u]; linarith)
  have hv_sub_u := one_le_firstAfter_sub_lastBefore hA hAsf hmin hx1 hε hH hsub haA hab hIsub hmax
  have hs1 := sub_lt_one hA hAsf hmin hIsub hmax
  have hdj : Disjoint A (Ioo u (u + (b - a))) :=
    (disjoint_Ioo_lastBefore_firstAfter_sub (A := A) (x := x) (a := a)).mono_right
      (Ioo_subset_Ioo_right (by dsimp only [u, v]; linarith))
  have hz := volume_real_inter_Icc_eq_zero_of_disjoint_Ioo hdj
  dsimp only [u] at hz
  linarith

/-! ### Pushing the maximizing interval to the left of `x - 1` -/

/-- Dichotomy comparing `[a, b]` with the gap `(lastBefore A (x - a), firstAfter A (x - a))`:
either `firstAfter A (x - a) ≤ a` or `b ≤ lastBefore A (x - a)`. -/
theorem firstAfter_le_left_endpoint_or_right_endpoint_le_lastBefore
    (hA : IsFiniteClosedIntervalUnion A) (hAsf : Set.IsSumFree A) (hmin : IsLeast A 1)
    (hx1 : 1 ≤ x) (hε : 0 < ε)
    (hH : ∀ w ∈ Icc (x - ε) (x + ε),
      w < cumMeasure A (w - 1) + cumMeasure A w + cumMeasure A (w + 1))
    (hsub : Icc (x - 1 - ε) (x - 1 + ε) ∪ Icc (x + 1 - ε) (x + 1 + ε) ⊆ A)
    (haA : a ∈ A) (hbA : b ∈ A) (hab : a ≤ b) (hIsub : Icc a b ⊆ Icc 0 (x + 1))
    (hmax : intervalDiscrepancy A a b = posDiscrepancy (A ∩ Icc 0 (x + 1))) :
    firstAfter A (x - a) ≤ a ∨ b ≤ lastBefore A (x - a) := by
  let u : ℝ := lastBefore A (x - a)
  let v : ℝ := firstAfter A (x - a)
  by_cases hva : v ≤ a
  · exact Or.inl hva
  · right
    have hav : a < v := not_le.mp hva
    have ha_lt_xa : a < x - a := by
      by_contra hge
      have hv_le : v ≤ a := firstAfter_le haA (not_lt.mp hge)
      linarith
    have ha_le_u : a ≤ u := le_lastBefore haA ha_lt_xa.le
    by_contra hub
    have hu_lt_b : u < b := not_le.mp hub
    have hv_le_b : v ≤ b := by
      by_contra hbv
      exact notMem_of_mem_Ioo_lastBefore_firstAfter ⟨hu_lt_b, not_le.mp hbv⟩ hbA
    have hv_sub_u :=
      one_le_firstAfter_sub_lastBefore hA hAsf hmin hx1 hε hH hsub haA hab hIsub hmax
    have hs1 := sub_lt_one hA hAsf hmin hIsub hmax
    dsimp only [u, v] at ha_le_u hv_le_b
    linarith

/-- In the regime `x + 1 - a < 3 + (b - a)` (`y < 3 + s`), `firstAfter A (x - a) ≤ a`. -/
theorem firstAfter_le_left_endpoint_of_lt (hA : IsFiniteClosedIntervalUnion A)
    (hAsf : Set.IsSumFree A) (hmin : IsLeast A 1) (hx1 : 1 ≤ x) (hε : 0 < ε)
    (hH : ∀ w ∈ Icc (x - ε) (x + ε),
      w < cumMeasure A (w - 1) + cumMeasure A w + cumMeasure A (w + 1))
    (hsub : Icc (x - 1 - ε) (x - 1 + ε) ∪ Icc (x + 1 - ε) (x + 1 + ε) ⊆ A)
    (haA : a ∈ A) (hbA : b ∈ A) (hab : a ≤ b) (hIsub : Icc a b ⊆ Icc 0 (x + 1))
    (hmax : intervalDiscrepancy A a b = posDiscrepancy (A ∩ Icc 0 (x + 1)))
    (hy : x + 1 - a < 3 + (b - a)) :
    firstAfter A (x - a) ≤ a := by
  rcases firstAfter_le_left_endpoint_or_right_endpoint_le_lastBefore
      hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub hmax with hva | hbu
  · exact hva
  · exfalso
    let u : ℝ := lastBefore A (x - a)
    let v : ℝ := firstAfter A (x - a)
    have hv_sub_u :=
      one_le_firstAfter_sub_lastBefore hA hAsf hmin hx1 hε hH hsub haA hab hIsub hmax
    have hxm1_lt_v : x - 1 < v := by
      dsimp only [u, v] at *
      linarith
    let ε' : ℝ := min ε ((v - (x - 1)) / 2)
    have hε'_pos : 0 < ε' := lt_min hε (by linarith)
    have hε'_le : ε' ≤ ε := min_le_left _ _
    have hε'_v : x - 1 + ε' < v := by
      have : ε' ≤ (v - (x - 1)) / 2 := min_le_right _ _
      linarith
    have hmem : x - 1 + ε' ∈ A := hsub (Or.inl ⟨by linarith, by linarith⟩)
    have hlt_xa : x - 1 + ε' < x - a := by
      by_contra hge
      have hv_le : v ≤ x - 1 + ε' := firstAfter_le hmem (not_lt.mp hge)
      linarith
    have ha1 := one_le_left_endpoint hmin haA
    linarith

/-- In the regime `x + 1 - a < 3 + (b - a)` (`y < 3 + s`),
`3 f(b - 1) ≤ b - 2 - (b - a + d(A ∩ [0, x + 1])) / 2 + m_A^-(lastBefore A (x - a))`. -/
theorem three_mul_cumMeasure_sub_one_le (hA : IsFiniteClosedIntervalUnion A)
    (hAsf : Set.IsSumFree A) (hmin : IsLeast A 1) (hx1 : 1 ≤ x) (hε : 0 < ε)
    (hH : ∀ w ∈ Icc (x - ε) (x + ε),
      w < cumMeasure A (w - 1) + cumMeasure A w + cumMeasure A (w + 1))
    (hsub : Icc (x - 1 - ε) (x - 1 + ε) ∪ Icc (x + 1 - ε) (x + 1 + ε) ⊆ A)
    (haA : a ∈ A) (hbA : b ∈ A) (hab : a ≤ b) (hIsub : Icc a b ⊆ Icc 0 (x + 1))
    (hmax : intervalDiscrepancy A a b = posDiscrepancy (A ∩ Icc 0 (x + 1)))
    (hy : x + 1 - a < 3 + (b - a)) :
    3 * cumMeasure A (b - 1) ≤
      b - 2 - (b - a + posDiscrepancy (A ∩ Icc 0 (x + 1))) / 2 +
        leftEndDiscrepancy A (lastBefore A (x - a)) := by
  let u : ℝ := lastBefore A (x - a)
  let v : ℝ := firstAfter A (x - a)
  let m : ℝ := leftEndDiscrepancy A u
  have hva : v ≤ a :=
    firstAfter_le_left_endpoint_of_lt hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub hmax hy
  have hv_sub_u := one_le_firstAfter_sub_lastBefore hA hAsf hmin hx1 hε hH hsub haA hab hIsub hmax
  have hu1 := one_le_lastBefore_sub hA hAsf hmin hx1 hε hH hab hIsub hmax
  have hub_le : u + (b - a) ≤ b - 1 := by dsimp only [u, v] at *; linarith
  have hb1_ge1 : 1 ≤ b - 1 := by dsimp only [u] at *; linarith
  have hb_le : b ≤ x + 1 := (hIsub ⟨hab, le_rfl⟩).2
  have hb1_0 : leftEndDiscrepancy A (b - 1) = 0 :=
    leftEndDiscrepancy_eq_zero_of_mem hA hAsf (by linarith) (by linarith) hab hIsub hmax
      (Or.inr (by ring_nf; exact hmin.1))
  have hboost := two_mul_cumMeasure_add_inter_le_diff hA hAsf hmin hx1 hε hH hsub haA hab hIsub
    hmax hb1_0 hub_le (by linarith)
  rw [show b - (b - 1) = 1 by ring] at hboost
  have hsf := volume_real_diff_inter_add_inter_le hA.isCompact hAsf hb1_ge1
  rw [← cumMeasure_eq_volume_real_inter_Icc_of_forall_ge zero_le_one (fun w hw ↦ hmin.2 hw)
    hb1_ge1] at hsf
  have hm_nn : 0 ≤ m := leftEndDiscrepancy_nonneg hA.volume_ne_top u
  have htrim := half_add_sub_le_volume_real_inter_sub_right hmax hm_nn
  dsimp only [u, m] at hboost htrim ⊢
  linarith

private lemma cumMeasure_add_one_sub_right_endpoint_le (hA : IsFiniteClosedIntervalUnion A)
    (hAsf : Set.IsSumFree A) (hmin : IsLeast A 1) (hx1 : 1 ≤ x) (hε : 0 < ε)
    (hH : ∀ w ∈ Icc (x - ε) (x + ε),
      w < cumMeasure A (w - 1) + cumMeasure A w + cumMeasure A (w + 1))
    (haA : a ∈ A) (hab : a ≤ b) (hIsub : Icc a b ⊆ Icc 0 (x + 1))
    (hmax : intervalDiscrepancy A a b = posDiscrepancy (A ∩ Icc 0 (x + 1))) :
    cumMeasure A (a + 1) - cumMeasure A b ≤ (1 - (b - a)) / 2 := by
  have ha1 := one_le_left_endpoint hmin haA
  have ha_lt := left_endpoint_lt_sub_one hA hAsf hmin hx1 hε hH hab hIsub hmax
  have hdisc := intervalDiscrepancy_le_posDiscrepancy_inter (A := A) (p := a) (q := a + 1)
    (R := x + 1) (by linarith) (by linarith) (by linarith)
  rw [intervalDiscrepancy_def,
    ← cumMeasure_sub_eq_volume_real_inter_Icc A (by linarith) (by linarith)] at hdisc
  have hmax_eq := hmax
  rw [intervalDiscrepancy_def,
    ← cumMeasure_sub_eq_volume_real_inter_Icc A (by linarith) hab] at hmax_eq
  linarith

/-- Shared intermediate upper bound on `f(x - 1) + 2 f(b + 1)` in the regime
`x + 1 - a < 3 + (b - a)`. -/
theorem cumMeasure_sub_one_add_two_mul_add_one_le (hA : IsFiniteClosedIntervalUnion A)
    (hAsf : Set.IsSumFree A) (hmin : IsLeast A 1) (hx1 : 1 ≤ x) (hε : 0 < ε)
    (hH : ∀ w ∈ Icc (x - ε) (x + ε),
      w < cumMeasure A (w - 1) + cumMeasure A w + cumMeasure A (w + 1))
    (hsub : Icc (x - 1 - ε) (x - 1 + ε) ∪ Icc (x + 1 - ε) (x + 1 + ε) ⊆ A)
    (haA : a ∈ A) (hbA : b ∈ A) (hab : a ≤ b) (hIsub : Icc a b ⊆ Icc 0 (x + 1))
    (hmax : intervalDiscrepancy A a b = posDiscrepancy (A ∩ Icc 0 (x + 1)))
    (hy : x + 1 - a < 3 + (b - a)) :
    cumMeasure A (x - 1) + 2 * cumMeasure A (b + 1) ≤
      x - (x + 1 - a + 1) / 2 + leftEndDiscrepancy A (lastBefore A (x - a)) + (b - a) +
        2 * (cumMeasure A (a + 1) - cumMeasure A b) := by
  have h3fb1 := three_mul_cumMeasure_sub_one_le hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub
    hmax hy
  have hva := firstAfter_le_left_endpoint_of_lt hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub
    hmax hy
  have hv_sub_u := one_le_firstAfter_sub_lastBefore hA hAsf hmin hx1 hε hH hsub haA hab hIsub hmax
  have hu1 := one_le_lastBefore_sub hA hAsf hmin hx1 hε hH hab hIsub hmax
  have hb_lt_x := right_endpoint_lt hA hAsf hmin hx1 hε hH hab hIsub hmax
  have hs1 := sub_lt_one hA hAsf hmin hIsub hmax
  have hb1_ge1 : 1 ≤ b - 1 := by linarith
  have hbm1_xm1 := volume_real_inter_Icc_le_half_add_posDiscrepancy_inter (A := A) (p := b - 1)
    (q := x - 1) (R := x + 1) (by linarith) (by linarith) (by linarith)
  rw [← cumMeasure_sub_eq_volume_real_inter_Icc A (by linarith) (by linarith)] at hbm1_xm1
  have hab_ab1 : volume.real (A ∩ Icc a b) + volume.real (A ∩ Icc (a + 1) (b + 1)) ≤ b - a := by
    let S₁ : Set ℝ := A ∩ Icc a b
    let S₂ : Set ℝ := (-1 : ℝ) +ᵥ (A ∩ Icc (a + 1) (b + 1))
    have hdj : Disjoint S₁ S₂ := by
      rw [Set.disjoint_left]
      rintro w hw1 ⟨z, hz2, hwz⟩
      simp only [vadd_eq_add] at hwz
      have hsum : w + 1 = z := by linarith
      exact hAsf hw1.1 hmin.1 (hsum ▸ hz2.1)
    have hS₂m : MeasurableSet S₂ := (hA.measurableSet.inter measurableSet_Icc).const_vadd (-1)
    have hsub_ab : S₁ ∪ S₂ ⊆ Icc a b := by
      rintro w (⟨_, h1, h2⟩ | ⟨z, ⟨_, h1, h2⟩, rfl⟩)
      · exact ⟨h1, h2⟩
      · simp only [vadd_eq_add]; exact ⟨by linarith, by linarith⟩
    have hfin1 : volume S₁ ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp : volume (Icc a b) ≠ ⊤) (measure_mono inter_subset_right)
    have hfin2 : volume S₂ ≠ ⊤ := by
      rw [measure_vadd]
      exact ne_top_of_le_ne_top (by simp : volume (Icc (a + 1) (b + 1)) ≠ ⊤)
        (measure_mono inter_subset_right)
    have hm := measureReal_mono hsub_ab (by simp : volume (Icc a b) ≠ ⊤)
    rw [measureReal_union hdj hS₂m hfin1 hfin2, Real.volume_real_Icc_of_le hab,
      measureReal_def (s := S₂), measure_vadd, ← measureReal_def] at hm
    exact hm
  have hsplit1 := cumMeasure_sub_eq_volume_real_inter_Icc A (by linarith : 0 ≤ b - 1)
    (by linarith : b - 1 ≤ b + 1)
  have hsplit2 := volume_real_inter_Icc_add A (a := b - 1) (c := a) (b := b + 1)
    (by linarith) (by linarith)
  have hsplit3 := volume_real_inter_Icc_add A (a := a) (c := b) (b := b + 1)
    hab (by linarith)
  have hsplit4 := volume_real_inter_Icc_add A (a := b) (c := a + 1) (b := b + 1)
    (by linarith) (by linarith)
  have hcum_bm1_a := cumMeasure_sub_eq_volume_real_inter_Icc A (by linarith : 0 ≤ b - 1)
    (by linarith : b - 1 ≤ a)
  have hcum_b_ap1 := cumMeasure_sub_eq_volume_real_inter_Icc A (by linarith : 0 ≤ b)
    (by linarith : b ≤ a + 1)
  have hdisc_bm1_b := intervalDiscrepancy_le_posDiscrepancy_inter (A := A) (p := b - 1)
    (q := b) (R := x + 1) (by linarith) (by linarith) (by linarith)
  rw [intervalDiscrepancy_def,
    ← cumMeasure_sub_eq_volume_real_inter_Icc A (by linarith) (by linarith)] at hdisc_bm1_b
  have hmax_eq := hmax
  rw [intervalDiscrepancy_def,
    ← cumMeasure_sub_eq_volume_real_inter_Icc A (by linarith) hab] at hmax_eq
  linarith

/-- The right endpoint of the maximizing interval satisfies `b < x - 1`. -/
theorem right_endpoint_lt_sub_one (hA : IsFiniteClosedIntervalUnion A) (hAsf : Set.IsSumFree A)
    (hmin : IsLeast A 1) (hx1 : 1 ≤ x) (hε : 0 < ε)
    (hH : ∀ w ∈ Icc (x - ε) (x + ε),
      w < cumMeasure A (w - 1) + cumMeasure A w + cumMeasure A (w + 1))
    (hsub : Icc (x - 1 - ε) (x - 1 + ε) ∪ Icc (x + 1 - ε) (x + 1 + ε) ⊆ A)
    (haA : a ∈ A) (hbA : b ∈ A) (hab : a ≤ b) (hIsub : Icc a b ⊆ Icc 0 (x + 1))
    (hmax : intervalDiscrepancy A a b = posDiscrepancy (A ∩ Icc 0 (x + 1))) :
    b < x - 1 := by
  by_contra hbx1
  rw [not_lt] at hbx1
  have hy_lt : x + 1 - a < 3 + (b - a) := by linarith
  have hmed := cumMeasure_sub_one_add_two_mul_add_one_le hA hAsf hmin hx1 hε hH hsub haA hbA hab
    hIsub hmax hy_lt
  have ha1 := one_le_left_endpoint hmin haA
  have ha_lt := left_endpoint_lt_sub_one hA hAsf hmin hx1 hε hH hab hIsub hmax
  have hb_lt := right_endpoint_lt hA hAsf hmin hx1 hε hH hab hIsub hmax
  have hs1 := sub_lt_one hA hAsf hmin hIsub hmax
  let S₁ : Set ℝ := A ∩ Icc 0 (x - a)
  let S₂ : Set ℝ := A ∩ Icc b (a + 1)
  have hS₁ne : S₁.Nonempty := ⟨1, hmin.1, zero_le_one, by linarith⟩
  have hS₂ne : S₂.Nonempty := ⟨b, hbA, le_rfl, by linarith⟩
  have hsum_sub : S₁ + S₂ ⊆ Icc (b + 1) (x + 1) := by
    rintro w ⟨w₁, hw₁, w₂, hw₂, rfl⟩
    exact ⟨by linarith [hmin.2 hw₁.1, hw₂.2.1], by linarith [hw₁.2.2, hw₂.2.2]⟩
  have hsum_fin : volume (S₁ + S₂) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp : volume (Icc (b + 1) (x + 1)) ≠ ⊤) (measure_mono hsum_sub)
  have hbm := TauCeti.Real.volume_real_add_volume_real_le hS₁ne hS₂ne
    (hA.measurableSet.inter measurableSet_Icc).nullMeasurableSet hsum_fin
  let U₁ : Set ℝ := A ∩ Icc (b + 1) (x + 1)
  have hdj : Disjoint (S₁ + S₂) U₁ :=
    (disjoint_add_self_of_isSumFree hAsf).mono (add_subset_add inter_subset_left
      inter_subset_left) inter_subset_left
  have hU₁m : MeasurableSet U₁ := hA.measurableSet.inter measurableSet_Icc
  have hU₁fin : volume U₁ ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp : volume (Icc (b + 1) (x + 1)) ≠ ⊤)
      (measure_mono inter_subset_right)
  have hpack := measureReal_mono
    (union_subset hsum_sub (inter_subset_right : U₁ ⊆ Icc (b + 1) (x + 1)))
    (by simp : volume (Icc (b + 1) (x + 1)) ≠ ⊤)
  rw [measureReal_union hdj hU₁m hsum_fin hU₁fin,
    Real.volume_real_Icc_of_le (by linarith : b + 1 ≤ x + 1)] at hpack
  have hU₁_eq : volume.real U₁ = cumMeasure A (x + 1) - cumMeasure A (b + 1) :=
    (cumMeasure_sub_eq_volume_real_inter_Icc A (by linarith) (by linarith)).symm
  have hS₁_eq : volume.real S₁ = cumMeasure A (x - a) := (cumMeasure_def A (x - a)).symm
  have hS₂_eq : volume.real S₂ = cumMeasure A (a + 1) - cumMeasure A b :=
    (cumMeasure_sub_eq_volume_real_inter_Icc A (by linarith) (by linarith)).symm
  have hfx_le : cumMeasure A x ≤ cumMeasure A (b + 1) :=
    cumMeasure_mono A (by linarith)
  have hu1 := one_le_lastBefore_sub hA hAsf hmin hx1 hε hH hab hIsub hmax
  have hu_lt := lastBefore_sub_lt hA hAsf hmin hx1 hε hH hab hIsub hmax
  have hm_le : leftEndDiscrepancy A (lastBefore A (x - a)) ≤ cumMeasure A (x - a) :=
    (leftEndDiscrepancy_le_cumMeasure hA.measurableSet hAsf (by linarith)).trans
      (cumMeasure_mono A hu_lt.le)
  have hap1_b := cumMeasure_add_one_sub_right_endpoint_le hA hAsf hmin hx1 hε hH haA hab
    hIsub hmax
  have htrip := lt_triple_cumMeasure hε hH
  linarith

/-- Equivalent distance formulation $2 + (b - a) < x + 1 - a$ ($y > 2 + s$) of `b < x - 1`. -/
theorem two_add_sub_lt (hA : IsFiniteClosedIntervalUnion A) (hAsf : Set.IsSumFree A)
    (hmin : IsLeast A 1) (hx1 : 1 ≤ x) (hε : 0 < ε)
    (hH : ∀ w ∈ Icc (x - ε) (x + ε),
      w < cumMeasure A (w - 1) + cumMeasure A w + cumMeasure A (w + 1))
    (hsub : Icc (x - 1 - ε) (x - 1 + ε) ∪ Icc (x + 1 - ε) (x + 1 + ε) ⊆ A)
    (haA : a ∈ A) (hbA : b ∈ A) (hab : a ≤ b) (hIsub : Icc a b ⊆ Icc 0 (x + 1))
    (hmax : intervalDiscrepancy A a b = posDiscrepancy (A ∩ Icc 0 (x + 1))) :
    2 + (b - a) < x + 1 - a := by
  have hb := right_endpoint_lt_sub_one hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub hmax
  linarith

/-! ### Excluding the range `x + 1 - a ≤ 3` -/

/-- Reflection upper bound `f(x + 1 - a) - f(lastBefore A (x - a)) ≤ (b - a - t) / 2`. -/
theorem cumMeasure_add_one_sub_sub_lastBefore_le (hA : IsFiniteClosedIntervalUnion A)
    (hAsf : Set.IsSumFree A) (hmin : IsLeast A 1) (hx1 : 1 ≤ x) (hε : 0 < ε)
    (hH : ∀ w ∈ Icc (x - ε) (x + ε),
      w < cumMeasure A (w - 1) + cumMeasure A w + cumMeasure A (w + 1))
    (hsub : Icc (x - 1 - ε) (x - 1 + ε) ∪ Icc (x + 1 - ε) (x + 1 + ε) ⊆ A)
    (haA : a ∈ A) (hab : a ≤ b) (hIsub : Icc a b ⊆ Icc 0 (x + 1))
    (hmax : intervalDiscrepancy A a b = posDiscrepancy (A ∩ Icc 0 (x + 1))) :
    cumMeasure A (x + 1 - a) - cumMeasure A (lastBefore A (x - a)) ≤
      (b - a - posDiscrepancy (A ∩ Icc 0 (x + 1))) / 2 := by
  have hu_lt := lastBefore_sub_lt hA hAsf hmin hx1 hε hH hab hIsub hmax
  have hv_gt := sub_lt_firstAfter_sub hA hAsf hmin hx1 hε hH hsub haA hab hmax
  have hs1 := sub_lt_one hA hAsf hmin hIsub hmax
  have hb_lt := right_endpoint_lt hA hAsf hmin hx1 hε hH hab hIsub hmax
  have hcum_eq : cumMeasure A (x + 1 - b) = cumMeasure A (lastBefore A (x - a)) :=
    cumMeasure_eq_lastBefore_of_mem_Icc hA hAsf hmin hx1 hε hH hab hIsub hmax
      ⟨by linarith, hv_gt.le⟩
  have hdiff_eq := cumMeasure_sub_eq_volume_real_inter_Icc A (by linarith : 0 ≤ x + 1 - b)
    (by linarith : x + 1 - b ≤ x + 1 - a)
  have hrefl := volume_real_inter_Icc_le_sdiff_sub_of_isSumFree hAsf (add_one_mem hε hsub)
    (x + 1 - b) (x + 1 - a)
  rw [show (x + 1) - (x + 1 - a) = a by ring, show (x + 1) - (x + 1 - b) = b by ring,
    volume_real_Icc_sdiff_eq_half_sub hA.measurableSet hab hmax] at hrefl
  linarith

/-- The left endpoint of the maximizing interval satisfies `a < x - 2`. -/
theorem left_endpoint_lt_sub_two (hA : IsFiniteClosedIntervalUnion A) (hAsf : Set.IsSumFree A)
    (hmin : IsLeast A 1) (hx1 : 1 ≤ x) (hε : 0 < ε)
    (hH : ∀ w ∈ Icc (x - ε) (x + ε),
      w < cumMeasure A (w - 1) + cumMeasure A w + cumMeasure A (w + 1))
    (hsub : Icc (x - 1 - ε) (x - 1 + ε) ∪ Icc (x + 1 - ε) (x + 1 + ε) ⊆ A)
    (haA : a ∈ A) (hbA : b ∈ A) (hab : a ≤ b) (hIsub : Icc a b ⊆ Icc 0 (x + 1))
    (hmax : intervalDiscrepancy A a b = posDiscrepancy (A ∩ Icc 0 (x + 1))) :
    a < x - 2 := by
  by_contra hax2
  rw [not_lt] at hax2
  have hb_lt_xm1 := right_endpoint_lt_sub_one hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub hmax
  have ha_lt_xm1 := left_endpoint_lt_sub_one hA hAsf hmin hx1 hε hH hab hIsub hmax
  have ha1 := one_le_left_endpoint hmin haA
  have ht_pos := posDiscrepancy_inter_pos hx1 hε hsub
  have ht_le_s := posDiscrepancy_inter_le_sub hab hmax
  have htrip := lt_triple_cumMeasure hε hH
  by_cases hne : (A ∩ Icc (b + 1) x).Nonempty
  · obtain ⟨z, hzA, hbz, hzx⟩ := hne
    have hrefl_z := volume_real_inter_Icc_le_sdiff_sub_of_isSumFree hAsf hzA a b
    have hsdiff_sub : Icc (z - b) (z - a) \ A ⊆ Icc 1 (x - a) \ A :=
      sdiff_subset_sdiff_left (Icc_subset_Icc (by linarith) (by linarith))
    have hfin_1xa : volume (Icc 1 (x - a) \ A) ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp : volume (Icc 1 (x - a)) ≠ ⊤) (measure_mono sdiff_subset)
    have hm_z := hrefl_z.trans (measureReal_mono hsdiff_sub hfin_1xa)
    have hsplit_1xa := measureReal_inter_add_sdiff (μ := volume) (s := Icc 1 (x - a)) (t := A)
      hA.measurableSet (by simp)
    rw [inter_comm, Real.volume_real_Icc_of_le (by linarith : 1 ≤ x - a),
      ← cumMeasure_eq_volume_real_inter_Icc_of_forall_ge zero_le_one (fun w hw ↦ hmin.2 hw)
        (by linarith : 1 ≤ x - a),
      cumMeasure_sub_eq_lastBefore hA hAsf hmin hx1 hε hH hsub haA hab hIsub hmax] at hsplit_1xa
    rw [volume_real_inter_Icc_eq_half_add hmax] at hm_z
    have hfu_le : cumMeasure A (lastBefore A (x - a)) ≤
        x - a - 1 - (b - a + posDiscrepancy (A ∩ Icc 0 (x + 1))) / 2 := by linarith
    have hfy_fu := cumMeasure_add_one_sub_sub_lastBefore_le hA hAsf hmin hx1 hε hH hsub haA hab
      hIsub hmax
    have hoff := two_mul_volume_real_inter_sub_posDiscrepancy_le_diff_inter hA (x := x)
      (p := x + 1 - a) (q := x + 1) (by linarith) le_rfl
    rw [show (x + 1) - (x + 1 - a) = a by ring,
      ← cumMeasure_sub_eq_volume_real_inter_Icc A (by linarith) (by linarith)] at hoff
    have hsf_a := volume_real_diff_inter_add_inter_le hA.isCompact hAsf (by linarith : 0 ≤ a)
    rw [← cumMeasure_def A a] at hsf_a
    have haxm1 := volume_real_inter_Icc_le_half_add_posDiscrepancy_inter (A := A) (p := a)
      (q := x - 1) (R := x + 1) (by linarith) (by linarith) (by linarith)
    rw [← cumMeasure_sub_eq_volume_real_inter_Icc A (by linarith) (by linarith)] at haxm1
    have hfx_fxp1 := one_sub_posDiscrepancy_lt_cumMeasure_sub hA hAsf hmin hx1 hε hH
    linarith
  · have hem : A ∩ Icc (b + 1) x = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have hfx_eq : cumMeasure A x = cumMeasure A (b + 1) := by
      have h := cumMeasure_sub_eq_volume_real_inter_Icc A (by linarith : 0 ≤ b + 1)
        (by linarith : b + 1 ≤ x)
      rw [hem, measureReal_empty] at h
      linarith
    have hy_lt : x + 1 - a < 3 + (b - a) := by linarith
    have hmed := cumMeasure_sub_one_add_two_mul_add_one_le hA hAsf hmin hx1 hε hH hsub haA hbA hab
      hIsub hmax hy_lt
    let T₁ : Set ℝ := A ∩ Icc 0 (x - a)
    let T₂ : Set ℝ := A ∩ Icc (x - 1) (a + 1)
    have hT₁ne : T₁.Nonempty := ⟨1, hmin.1, zero_le_one, by linarith⟩
    have hT₂ne : T₂.Nonempty := ⟨x - 1, sub_one_mem hε hsub, le_rfl, by linarith⟩
    have hsum_sub : T₁ + T₂ ⊆ Icc x (x + 1) := by
      rintro w ⟨w₁, hw₁, w₂, hw₂, rfl⟩
      exact ⟨by linarith [hmin.2 hw₁.1, hw₂.2.1], by linarith [hw₁.2.2, hw₂.2.2]⟩
    have hsum_fin : volume (T₁ + T₂) ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp : volume (Icc x (x + 1)) ≠ ⊤) (measure_mono hsum_sub)
    have hbm := TauCeti.Real.volume_real_add_volume_real_le hT₁ne hT₂ne
      (hA.measurableSet.inter measurableSet_Icc).nullMeasurableSet hsum_fin
    let U₂ : Set ℝ := A ∩ Icc x (x + 1)
    have hdj : Disjoint (T₁ + T₂) U₂ :=
      (disjoint_add_self_of_isSumFree hAsf).mono (add_subset_add inter_subset_left
        inter_subset_left) inter_subset_left
    have hU₂m : MeasurableSet U₂ := hA.measurableSet.inter measurableSet_Icc
    have hU₂fin : volume U₂ ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp : volume (Icc x (x + 1)) ≠ ⊤)
        (measure_mono inter_subset_right)
    have hpack := measureReal_mono
      (union_subset hsum_sub (inter_subset_right : U₂ ⊆ Icc x (x + 1)))
      (by simp : volume (Icc x (x + 1)) ≠ ⊤)
    rw [measureReal_union hdj hU₂m hsum_fin hU₂fin,
      Real.volume_real_Icc_of_le (by linarith : x ≤ x + 1)] at hpack
    have hU₂_eq : volume.real U₂ = cumMeasure A (x + 1) - cumMeasure A x :=
      (cumMeasure_sub_eq_volume_real_inter_Icc A (by linarith) (by linarith)).symm
    have hT₁_eq : volume.real T₁ = cumMeasure A (x - a) := (cumMeasure_def A (x - a)).symm
    have hT₂_eq : volume.real T₂ = cumMeasure A (a + 1) - cumMeasure A (x - 1) :=
      (cumMeasure_sub_eq_volume_real_inter_Icc A (by linarith) (by linarith)).symm
    have hu1 := one_le_lastBefore_sub hA hAsf hmin hx1 hε hH hab hIsub hmax
    have hu_lt := lastBefore_sub_lt hA hAsf hmin hx1 hε hH hab hIsub hmax
    have hm_le : leftEndDiscrepancy A (lastBefore A (x - a)) ≤ cumMeasure A (x - a) :=
      (leftEndDiscrepancy_le_cumMeasure hA.measurableSet hAsf (by linarith)).trans
        (cumMeasure_mono A hu_lt.le)
    have hap1_b := cumMeasure_add_one_sub_right_endpoint_le hA hAsf hmin hx1 hε hH haA hab
      hIsub hmax
    have hdisc_axm1 := intervalDiscrepancy_le_posDiscrepancy_inter (A := A) (p := a)
      (q := x - 1) (R := x + 1) (by linarith) (by linarith) (by linarith)
    rw [intervalDiscrepancy_def,
      ← cumMeasure_sub_eq_volume_real_inter_Icc A (by linarith) (by linarith)] at hdisc_axm1
    have hmax_eq := hmax
    rw [intervalDiscrepancy_def,
      ← cumMeasure_sub_eq_volume_real_inter_Icc A (by linarith) hab] at hmax_eq
    linarith

/-- Equivalent distance formulation $3 < x + 1 - a$ ($y > 3$) of `a < x - 2`. -/
theorem three_lt_add_one_sub (hA : IsFiniteClosedIntervalUnion A) (hAsf : Set.IsSumFree A)
    (hmin : IsLeast A 1) (hx1 : 1 ≤ x) (hε : 0 < ε)
    (hH : ∀ w ∈ Icc (x - ε) (x + ε),
      w < cumMeasure A (w - 1) + cumMeasure A w + cumMeasure A (w + 1))
    (hsub : Icc (x - 1 - ε) (x - 1 + ε) ∪ Icc (x + 1 - ε) (x + 1 + ε) ⊆ A)
    (haA : a ∈ A) (hbA : b ∈ A) (hab : a ≤ b) (hIsub : Icc a b ⊆ Icc 0 (x + 1))
    (hmax : intervalDiscrepancy A a b = posDiscrepancy (A ∩ Icc 0 (x + 1))) :
    3 < x + 1 - a := by
  have ha := left_endpoint_lt_sub_two hA hAsf hmin hx1 hε hH hsub haA hbA hab hIsub hmax
  linarith

end

end Papers.arxiv_2607_06073
