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

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.Order.Compact

/-!
# Discrepancy, Cumulative Measure, and Balanced Interval Definitions

Core definitions and foundational API for interval discrepancy, positive discrepancy, endpoint and
edge discrepancies, cumulative measure on `[0, u]`, nearest gap endpoints around a point, left and
right subintervals, balanced intervals, and finite unions of finite closed intervals on `ℝ`, proved
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_06073.intervalDiscrepancy`, `Papers.arxiv_2607_06073.posDiscrepancy`,
  `Papers.arxiv_2607_06073.leftEndDiscrepancy`, `Papers.arxiv_2607_06073.rightEndDiscrepancy`,
  `Papers.arxiv_2607_06073.leftDiscrepancy`, `Papers.arxiv_2607_06073.rightDiscrepancy`.
* `Papers.arxiv_2607_06073.intervalDiscrepancy_add`,
  `Papers.arxiv_2607_06073.intervalDiscrepancy_eq_volume_real_sub_symmDiff`.
* `Papers.arxiv_2607_06073.cumMeasure`, `Papers.arxiv_2607_06073.lastBefore`,
  `Papers.arxiv_2607_06073.firstAfter`.
* `Papers.arxiv_2607_06073.IsLeftSubinterval`, `Papers.arxiv_2607_06073.IsRightSubinterval`,
  `Papers.arxiv_2607_06073.IsLeftBalanced`, `Papers.arxiv_2607_06073.IsRightBalanced`,
  `Papers.arxiv_2607_06073.IsBalanced`, `Papers.arxiv_2607_06073.IsMaxLeftBalanced`,
  `Papers.arxiv_2607_06073.IsMaxBalanced`,
  `Papers.arxiv_2607_06073.IsFiniteClosedIntervalUnion`.

## Source correspondence

`product_set_arxiv.tex` (`arXiv:2607.06073`):
* Discrepancy definition and symmetric-difference identity (`lines 225–264`).
* Cumulative distribution function `f(u) = |A ∩ [0, u]|` (`lines 371, 382, 787`).
* Left and right subinterval definition (`lines 429–430`):
  `IsLeftSubinterval`, `IsRightSubinterval`.
* Left-balanced, right-balanced, and balanced interval definition and singleton convention
  (`lines 432–437`): `IsLeftBalanced`, `IsRightBalanced`, `IsBalanced`.
* Definition `\label{edge discrepancy}` (`lines 559–561`):
  `leftDiscrepancy`, `rightDiscrepancy`.
* Endpoint discrepancies `m_A^-(z)` and `m_A^+(z)` (`lines 847–851`):
  `leftEndDiscrepancy`, `rightEndDiscrepancy`.
* Nearest gap endpoints around a point (`lines 1066, 1705, 2382`):
  `lastBefore`, `firstAfter`.
-/

public section

open MeasureTheory Set
open scoped ENNReal Pointwise symmDiff

namespace Papers.arxiv_2607_06073

private lemma volume_neg_eq (S : Set ℝ) : volume (-S) = volume S := by
  have h : -S = (-1 : ℝ) • S := by ext y; simp
  rw [h, Measure.addHaar_smul]
  simp

private lemma volume_real_inter_singleton (A : Set ℝ) (a : ℝ) :
    volume.real (A ∩ {a}) = 0 := by
  have h0 : volume (A ∩ {a}) = 0 := measure_mono_null inter_subset_right (measure_singleton a)
  simp [measureReal_def, h0]

/-! ### Interval, positive, endpoint, and edge discrepancies -/

/-- The interval discrepancy $d_A([a, b]) = 2 |A \cap [a, b]| - (b - a)$ of `A : Set ℝ` on
`[a, b]`. -/
noncomputable def intervalDiscrepancy (A : Set ℝ) (a b : ℝ) : ℝ :=
  2 * volume.real (A ∩ Icc a b) - (b - a)

lemma intervalDiscrepancy_def (A : Set ℝ) (a b : ℝ) :
    intervalDiscrepancy A a b = 2 * volume.real (A ∩ Icc a b) - (b - a) := by
  rfl

@[simp, grind =]
lemma intervalDiscrepancy_self (A : Set ℝ) (a : ℝ) :
    intervalDiscrepancy A a a = 0 := by
  simp [intervalDiscrepancy_def, Icc_self, volume_real_inter_singleton]

@[simp, grind =]
lemma intervalDiscrepancy_empty (a b : ℝ) :
    intervalDiscrepancy ∅ a b = -(b - a) := by
  simp [intervalDiscrepancy_def]

lemma intervalDiscrepancy_eq_of_lt {A : Set ℝ} {a b : ℝ} (hab : b < a) :
    intervalDiscrepancy A a b = -(b - a) := by
  simp [intervalDiscrepancy_def, Icc_eq_empty_of_lt hab]

/-- The real Lebesgue measure of `A ∩ [a, b]` is bounded above by `b - a` when `a ≤ b`. -/
lemma volume_real_inter_Icc_le (A : Set ℝ) {a b : ℝ} (hab : a ≤ b) :
    volume.real (A ∩ Icc a b) ≤ b - a := by
  calc
    volume.real (A ∩ Icc a b) ≤ volume.real (Icc a b) :=
      measureReal_mono inter_subset_right (by simp)
    _ = b - a := Real.volume_real_Icc_of_le hab

/-- The interval discrepancy on `[a, b]` is at most `|A ∩ [a, b]|` when `a ≤ b`. -/
lemma intervalDiscrepancy_le_volume_real (A : Set ℝ) {a b : ℝ} (hab : a ≤ b) :
    intervalDiscrepancy A a b ≤ volume.real (A ∩ Icc a b) := by
  have hle := volume_real_inter_Icc_le A hab
  rw [intervalDiscrepancy_def]
  linarith

/-- The interval discrepancy on `[a, b]` is at most `b - a` when `a ≤ b`. -/
lemma intervalDiscrepancy_le_sub (A : Set ℝ) {a b : ℝ} (hab : a ≤ b) :
    intervalDiscrepancy A a b ≤ b - a := by
  have hle := volume_real_inter_Icc_le A hab
  rw [intervalDiscrepancy_def]
  linarith

/-- Monotonicity of interval discrepancy in the set argument. -/
lemma intervalDiscrepancy_mono_set {A B : Set ℝ} (hAB : A ⊆ B) (hB : volume B ≠ ⊤)
    (a b : ℝ) : intervalDiscrepancy A a b ≤ intervalDiscrepancy B a b := by
  rw [intervalDiscrepancy_def, intervalDiscrepancy_def]
  have hfin : volume (B ∩ Icc a b) ≠ ⊤ :=
    ne_top_of_le_ne_top hB (measure_mono inter_subset_left)
  have hm := measureReal_mono (inter_subset_inter_left (Icc a b) hAB) hfin
  linarith

/-- Replacing `(c, b]` by `[c, b]` preserves Lebesgue measure after intersecting with `A`. -/
lemma volume_inter_Ioc_eq_Icc (A : Set ℝ) (c b : ℝ) :
    volume (A ∩ Ioc c b) = volume (A ∩ Icc c b) := by
  have hsdiff : (A ∩ Icc c b) \ (A ∩ Ioc c b) ⊆ {c} := by
    intro x ⟨⟨_, hx1, hx2⟩, hnot⟩
    have : ¬ (c < x ∧ x ≤ b) := fun h ↦ hnot ⟨by assumption, h⟩
    exact mem_singleton_iff.mpr (le_antisymm (not_lt.mp fun hlt ↦ this ⟨hlt, hx2⟩) hx1)
  have hle₁ : volume (A ∩ Ioc c b) ≤ volume (A ∩ Icc c b) :=
    measure_mono (inter_subset_inter_right A Ioc_subset_Icc_self)
  have hle₂ : volume (A ∩ Icc c b) ≤ volume (A ∩ Ioc c b) := by
    calc
      volume (A ∩ Icc c b) ≤ volume ((A ∩ Ioc c b) ∪ {c}) :=
        measure_mono fun x hx ↦ by
          by_cases hx' : x ∈ A ∩ Ioc c b
          · exact Or.inl hx'
          · exact Or.inr (hsdiff ⟨hx, hx'⟩)
      _ ≤ volume (A ∩ Ioc c b) + volume ({c} : Set ℝ) := measure_union_le _ _
      _ = volume (A ∩ Ioc c b) := by simp
  exact le_antisymm hle₁ hle₂

/-- Replacing `[a, c)` by `[a, c]` preserves Lebesgue measure after intersecting with `A`. -/
lemma volume_inter_Ico_eq_Icc (A : Set ℝ) (a c : ℝ) :
    volume (A ∩ Ico a c) = volume (A ∩ Icc a c) := by
  have hsdiff : (A ∩ Icc a c) \ (A ∩ Ico a c) ⊆ {c} := by
    intro x ⟨⟨_, hx1, hx2⟩, hnot⟩
    have : ¬ (a ≤ x ∧ x < c) := fun h ↦ hnot ⟨by assumption, h⟩
    exact mem_singleton_iff.mpr (le_antisymm hx2 (not_lt.mp fun hlt ↦ this ⟨hx1, hlt⟩))
  have hle₁ : volume (A ∩ Ico a c) ≤ volume (A ∩ Icc a c) :=
    measure_mono (inter_subset_inter_right A Ico_subset_Icc_self)
  have hle₂ : volume (A ∩ Icc a c) ≤ volume (A ∩ Ico a c) := by
    calc
      volume (A ∩ Icc a c) ≤ volume ((A ∩ Ico a c) ∪ {c}) :=
        measure_mono fun x hx ↦ by
          by_cases hx' : x ∈ A ∩ Ico a c
          · exact Or.inl hx'
          · exact Or.inr (hsdiff ⟨hx, hx'⟩)
      _ ≤ volume (A ∩ Ico a c) + volume ({c} : Set ℝ) := measure_union_le _ _
      _ = volume (A ∩ Ico a c) := by simp
  exact le_antisymm hle₁ hle₂

/-- Additivity of `volume.real (A ∩ Icc · ·)` across contiguous closed intervals. -/
lemma volume_real_inter_Icc_add (A : Set ℝ) {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b) :
    volume.real (A ∩ Icc a b) = volume.real (A ∩ Icc a c) + volume.real (A ∩ Icc c b) := by
  have h1 : (A ∩ Icc a b) ∩ Iic c = A ∩ Icc a c := by
    ext x; simp only [mem_inter_iff, mem_Icc, mem_Iic]
    exact ⟨fun ⟨⟨hxA, hxa, _⟩, hxc⟩ ↦ ⟨hxA, hxa, hxc⟩,
      fun ⟨hxA, hxa, hxc⟩ ↦ ⟨⟨hxA, hxa, hxc.trans hcb⟩, hxc⟩⟩
  have h2 : (A ∩ Icc a b) \ Iic c = A ∩ Ioc c b := by
    ext x; simp only [mem_sdiff, mem_inter_iff, mem_Icc, mem_Iic, mem_Ioc, not_le]
    exact ⟨fun ⟨⟨hxA, _, hxb⟩, hcx⟩ ↦ ⟨hxA, hcx, hxb⟩,
      fun ⟨hxA, hcx, hxb⟩ ↦ ⟨⟨hxA, hac.trans hcx.le, hxb⟩, hcx⟩⟩
  have hm : volume ((A ∩ Icc a b) ∩ Iic c) + volume ((A ∩ Icc a b) \ Iic c) =
      volume (A ∩ Icc a b) :=
    measure_inter_add_sdiff (A ∩ Icc a b) (measurableSet_Iic (a := c))
  rw [h1, h2, volume_inter_Ioc_eq_Icc] at hm
  have hfin1 : volume (A ∩ Icc a c) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp : volume (Icc a c) ≠ ⊤) (measure_mono inter_subset_right)
  have hfin2 : volume (A ∩ Icc c b) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp : volume (Icc c b) ≠ ⊤) (measure_mono inter_subset_right)
  rw [measureReal_def, measureReal_def, measureReal_def, ← hm, ENNReal.toReal_add hfin1 hfin2]

/-- Interval discrepancy is additive across contiguous closed intervals `[a, c]` and `[c, b]`. -/
theorem intervalDiscrepancy_add (A : Set ℝ) {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b) :
    intervalDiscrepancy A a b = intervalDiscrepancy A a c + intervalDiscrepancy A c b := by
  simp only [intervalDiscrepancy_def, volume_real_inter_Icc_add A hac hcb]
  ring

@[simp]
lemma intervalDiscrepancy_vadd (A : Set ℝ) (x a b : ℝ) :
    intervalDiscrepancy (x +ᵥ A) a b = intervalDiscrepancy A (a - x) (b - x) := by
  have heq : (x +ᵥ A) ∩ Icc a b = x +ᵥ (A ∩ Icc (a - x) (b - x)) := by
    ext y
    simp only [mem_inter_iff, mem_vadd_set, vadd_eq_add, mem_Icc]
    exact ⟨fun ⟨⟨z, hzA, hyz⟩, hay, hyb⟩ ↦
        ⟨z, ⟨hzA, by linarith, by linarith⟩, hyz⟩,
      fun ⟨z, ⟨hzA, haz, hzb⟩, hyz⟩ ↦
        ⟨⟨z, hzA, hyz⟩, by linarith, by linarith⟩⟩
  rw [intervalDiscrepancy_def, intervalDiscrepancy_def, heq]
  have hv : volume (x +ᵥ (A ∩ Icc (a - x) (b - x))) = volume (A ∩ Icc (a - x) (b - x)) :=
    measure_vadd volume x (A ∩ Icc (a - x) (b - x))
  rw [measureReal_def, hv, ← measureReal_def]
  ring

@[simp]
lemma intervalDiscrepancy_neg (A : Set ℝ) (a b : ℝ) :
    intervalDiscrepancy (-A) a b = intervalDiscrepancy A (-b) (-a) := by
  have heq : (-A) ∩ Icc a b = -(A ∩ Icc (-b) (-a)) := by
    ext y
    simp only [mem_inter_iff, mem_neg, mem_Icc]
    exact ⟨fun ⟨hy, ha, hb⟩ ↦ ⟨hy, by linarith, by linarith⟩,
      fun ⟨hy, hb, ha⟩ ↦ ⟨hy, by linarith, by linarith⟩⟩
  rw [intervalDiscrepancy_def, intervalDiscrepancy_def, heq]
  have hv : volume (-(A ∩ Icc (-b) (-a))) = volume (A ∩ Icc (-b) (-a)) := volume_neg_eq _
  rw [measureReal_def, hv, ← measureReal_def]
  ring

/-- Positive scaling law for `intervalDiscrepancy`. -/
lemma intervalDiscrepancy_smul {A : Set ℝ} {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    intervalDiscrepancy (c • A) a b = c * intervalDiscrepancy A (a / c) (b / c) := by
  have heq : (c • A) ∩ Icc a b = c • (A ∩ Icc (a / c) (b / c)) := by
    ext y
    simp only [mem_inter_iff, mem_smul_set, smul_eq_mul, mem_Icc]
    constructor
    · rintro ⟨⟨z, hzA, rfl⟩, hay, hyb⟩
      refine ⟨z, ⟨hzA, ?_, ?_⟩, rfl⟩
      · exact (div_le_iff₀ hc).mpr (by simpa [mul_comm] using hay)
      · exact (le_div_iff₀ hc).mpr (by simpa [mul_comm] using hyb)
    · rintro ⟨z, ⟨hzA, haz, hzb⟩, rfl⟩
      refine ⟨⟨z, hzA, rfl⟩, ?_, ?_⟩
      · have := (div_le_iff₀ hc).mp haz; linarith
      · have := (le_div_iff₀ hc).mp hzb; linarith
  rw [intervalDiscrepancy_def, intervalDiscrepancy_def, heq, measureReal_def,
    Measure.addHaar_smul_of_nonneg volume hc.le, ENNReal.toReal_mul]
  simp [hc.le, ← measureReal_def]
  field_simp

/-- The symmetric-difference identity $d_A([a, b]) = |A| - |A \triangle [a, b]|$ for
measurable sets of finite measure and `a ≤ b`. -/
theorem intervalDiscrepancy_eq_volume_real_sub_symmDiff {A : Set ℝ} (hAm : MeasurableSet A)
    (hAfin : volume A ≠ ⊤) {a b : ℝ} (hab : a ≤ b) :
    intervalDiscrepancy A a b = volume.real A - volume.real (A ∆ Icc a b) := by
  have hIcc_fin : volume (Icc a b) ≠ ⊤ := by simp
  have hsymm : A ∆ Icc a b = (A \ Icc a b) ∪ (Icc a b \ A) := rfl
  have hdisj : Disjoint (A \ Icc a b) (Icc a b \ A) := by
    rw [disjoint_left]; intro x hx1 hx2; exact hx2.2 hx1.1
  have hfin1 : volume (A \ Icc a b) ≠ ⊤ := ne_top_of_le_ne_top hAfin (measure_mono sdiff_subset)
  have hfin2 : volume (Icc a b \ A) ≠ ⊤ :=
    ne_top_of_le_ne_top hIcc_fin (measure_mono sdiff_subset)
  have hA_split : volume.real A = volume.real (A ∩ Icc a b) + volume.real (A \ Icc a b) := by
    have := measureReal_inter_add_sdiff (s := A) (t := Icc a b) measurableSet_Icc hAfin
    linarith
  have hI_split : b - a = volume.real (A ∩ Icc a b) + volume.real (Icc a b \ A) := by
    have := measureReal_inter_add_sdiff (s := Icc a b) (t := A) hAm hIcc_fin
    rw [inter_comm, Real.volume_real_Icc_of_le hab] at this
    linarith
  have hSD : volume.real (A ∆ Icc a b) =
      volume.real (A \ Icc a b) + volume.real (Icc a b \ A) := by
    rw [hsymm, measureReal_union hdisj (measurableSet_Icc.diff hAm) hfin1 hfin2]
  rw [intervalDiscrepancy_def, hSD]
  linarith

/-- Positive interval discrepancy $d(A) = \sup_{a \le b} (2|A \cap [a, b]| - (b - a))$. -/
noncomputable def posDiscrepancy (A : Set ℝ) : ℝ :=
  sSup {r : ℝ | ∃ a b : ℝ, a ≤ b ∧ r = intervalDiscrepancy A a b}

lemma posDiscrepancy_def (A : Set ℝ) :
    posDiscrepancy A = sSup {r : ℝ | ∃ a b : ℝ, a ≤ b ∧ r = intervalDiscrepancy A a b} := by
  rfl

/-- Left-endpoint discrepancy $m_A^-(z) = \sup_{x \le z} d_A([x, z])$. -/
noncomputable def leftEndDiscrepancy (A : Set ℝ) (z : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x : ℝ, x ≤ z ∧ r = intervalDiscrepancy A x z}

lemma leftEndDiscrepancy_def (A : Set ℝ) (z : ℝ) :
    leftEndDiscrepancy A z = sSup {r : ℝ | ∃ x : ℝ, x ≤ z ∧ r = intervalDiscrepancy A x z} := by
  rfl

/-- Right-endpoint discrepancy $m_A^+(z) = \sup_{x \ge z} d_A([z, x])$. -/
noncomputable def rightEndDiscrepancy (A : Set ℝ) (z : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x : ℝ, z ≤ x ∧ r = intervalDiscrepancy A z x}

lemma rightEndDiscrepancy_def (A : Set ℝ) (z : ℝ) :
    rightEndDiscrepancy A z = sSup {r : ℝ | ∃ x : ℝ, z ≤ x ∧ r = intervalDiscrepancy A z x} := by
  rfl

/-- Left discrepancy $d_L(A) = \sup_{x \ge \inf A} d_A([\inf A, x])$. -/
noncomputable def leftDiscrepancy (A : Set ℝ) : ℝ :=
  rightEndDiscrepancy A (sInf A)

lemma leftDiscrepancy_def (A : Set ℝ) :
    leftDiscrepancy A = rightEndDiscrepancy A (sInf A) := by
  rfl

/-- Right discrepancy $d_R(A) = \sup_{x \le \sup A} d_A([x, \sup A])$. -/
noncomputable def rightDiscrepancy (A : Set ℝ) : ℝ :=
  leftEndDiscrepancy A (sSup A)

lemma rightDiscrepancy_def (A : Set ℝ) :
    rightDiscrepancy A = leftEndDiscrepancy A (sSup A) := by
  rfl

private lemma bddAbove_discrepancy_set {A : Set ℝ} (hA : volume A ≠ ⊤) :
    BddAbove {r : ℝ | ∃ a b : ℝ, a ≤ b ∧ r = intervalDiscrepancy A a b} := by
  refine ⟨volume.real A, ?_⟩
  rintro r ⟨a, b, hab, rfl⟩
  exact (intervalDiscrepancy_le_volume_real A hab).trans (measureReal_mono inter_subset_left hA)

private lemma bddAbove_leftEnd_set {A : Set ℝ} (hA : volume A ≠ ⊤) (z : ℝ) :
    BddAbove {r : ℝ | ∃ x : ℝ, x ≤ z ∧ r = intervalDiscrepancy A x z} := by
  refine ⟨volume.real A, ?_⟩
  rintro r ⟨x, hxz, rfl⟩
  exact (intervalDiscrepancy_le_volume_real A hxz).trans (measureReal_mono inter_subset_left hA)

private lemma bddAbove_rightEnd_set {A : Set ℝ} (hA : volume A ≠ ⊤) (z : ℝ) :
    BddAbove {r : ℝ | ∃ x : ℝ, z ≤ x ∧ r = intervalDiscrepancy A z x} := by
  refine ⟨volume.real A, ?_⟩
  rintro r ⟨x, hzx, rfl⟩
  exact (intervalDiscrepancy_le_volume_real A hzx).trans (measureReal_mono inter_subset_left hA)

/-- Every closed interval `[a, b]` (`a ≤ b`) has interval discrepancy at most `posDiscrepancy A`. -/
lemma intervalDiscrepancy_le_posDiscrepancy {A : Set ℝ} (hA : volume A ≠ ⊤)
    {a b : ℝ} (hab : a ≤ b) : intervalDiscrepancy A a b ≤ posDiscrepancy A :=
  le_csSup (bddAbove_discrepancy_set hA) ⟨a, b, hab, rfl⟩

/-- Every interval `[x, z]` (`x ≤ z`) has discrepancy at most `leftEndDiscrepancy A z`. -/
lemma intervalDiscrepancy_le_leftEndDiscrepancy {A : Set ℝ} (hA : volume A ≠ ⊤)
    {x z : ℝ} (hxz : x ≤ z) : intervalDiscrepancy A x z ≤ leftEndDiscrepancy A z :=
  le_csSup (bddAbove_leftEnd_set hA z) ⟨x, hxz, rfl⟩

/-- Every interval `[z, x]` (`z ≤ x`) has discrepancy at most `rightEndDiscrepancy A z`. -/
lemma intervalDiscrepancy_le_rightEndDiscrepancy {A : Set ℝ} (hA : volume A ≠ ⊤)
    {z x : ℝ} (hzx : z ≤ x) : intervalDiscrepancy A z x ≤ rightEndDiscrepancy A z :=
  le_csSup (bddAbove_rightEnd_set hA z) ⟨x, hzx, rfl⟩

/-- Least-upper-bound characterization of `posDiscrepancy`. -/
lemma posDiscrepancy_le_iff {A : Set ℝ} (hA : volume A ≠ ⊤) {M : ℝ} :
    posDiscrepancy A ≤ M ↔ ∀ a b : ℝ, a ≤ b → intervalDiscrepancy A a b ≤ M :=
  ⟨fun h a b hab ↦ (intervalDiscrepancy_le_posDiscrepancy hA hab).trans h,
    fun h ↦ csSup_le ⟨0, 0, 0, le_rfl, by simp⟩ fun _ ⟨a, b, hab, hr⟩ ↦ hr ▸ h a b hab⟩

/-- Least-upper-bound characterization of `leftEndDiscrepancy`. -/
lemma leftEndDiscrepancy_le_iff {A : Set ℝ} (hA : volume A ≠ ⊤) (z : ℝ) {M : ℝ} :
    leftEndDiscrepancy A z ≤ M ↔ ∀ x : ℝ, x ≤ z → intervalDiscrepancy A x z ≤ M :=
  ⟨fun h x hxz ↦ (intervalDiscrepancy_le_leftEndDiscrepancy hA hxz).trans h,
    fun h ↦ csSup_le ⟨0, z, le_rfl, by simp⟩ fun _ ⟨x, hxz, hr⟩ ↦ hr ▸ h x hxz⟩

lemma posDiscrepancy_nonneg {A : Set ℝ} (hA : volume A ≠ ⊤) : 0 ≤ posDiscrepancy A := by
  simpa using intervalDiscrepancy_le_posDiscrepancy hA (le_refl (0 : ℝ))

lemma leftEndDiscrepancy_nonneg {A : Set ℝ} (hA : volume A ≠ ⊤) (z : ℝ) :
    0 ≤ leftEndDiscrepancy A z := by
  simpa using intervalDiscrepancy_le_leftEndDiscrepancy hA (le_refl z)

lemma rightEndDiscrepancy_nonneg {A : Set ℝ} (hA : volume A ≠ ⊤) (z : ℝ) :
    0 ≤ rightEndDiscrepancy A z := by
  simpa using intervalDiscrepancy_le_rightEndDiscrepancy hA (le_refl z)

lemma leftDiscrepancy_nonneg {A : Set ℝ} (hA : volume A ≠ ⊤) : 0 ≤ leftDiscrepancy A :=
  rightEndDiscrepancy_nonneg hA _

lemma rightDiscrepancy_nonneg {A : Set ℝ} (hA : volume A ≠ ⊤) : 0 ≤ rightDiscrepancy A :=
  leftEndDiscrepancy_nonneg hA _

lemma posDiscrepancy_le_volume_real {A : Set ℝ} (hA : volume A ≠ ⊤) :
    posDiscrepancy A ≤ volume.real A :=
  csSup_le ⟨0, 0, 0, le_rfl, by simp⟩ fun _ ⟨_, _, hab, hr⟩ ↦
    hr ▸ (intervalDiscrepancy_le_volume_real A hab).trans (measureReal_mono inter_subset_left hA)

@[simp]
lemma posDiscrepancy_empty : posDiscrepancy ∅ = 0 :=
  le_antisymm (by simpa using posDiscrepancy_le_volume_real (A := ∅) (by simp))
    (posDiscrepancy_nonneg (A := ∅) (by simp))

lemma leftEndDiscrepancy_le_posDiscrepancy {A : Set ℝ} (hA : volume A ≠ ⊤) (z : ℝ) :
    leftEndDiscrepancy A z ≤ posDiscrepancy A :=
  csSup_le ⟨0, z, le_rfl, by simp⟩ fun _ ⟨x, hxz, hr⟩ ↦
    hr ▸ intervalDiscrepancy_le_posDiscrepancy hA hxz

lemma rightEndDiscrepancy_le_posDiscrepancy {A : Set ℝ} (hA : volume A ≠ ⊤) (z : ℝ) :
    rightEndDiscrepancy A z ≤ posDiscrepancy A :=
  csSup_le ⟨0, z, le_rfl, by simp⟩ fun _ ⟨x, hzx, hr⟩ ↦
    hr ▸ intervalDiscrepancy_le_posDiscrepancy hA hzx

lemma leftDiscrepancy_le_posDiscrepancy {A : Set ℝ} (hA : volume A ≠ ⊤) :
    leftDiscrepancy A ≤ posDiscrepancy A :=
  rightEndDiscrepancy_le_posDiscrepancy hA _

lemma rightDiscrepancy_le_posDiscrepancy {A : Set ℝ} (hA : volume A ≠ ⊤) :
    rightDiscrepancy A ≤ posDiscrepancy A :=
  leftEndDiscrepancy_le_posDiscrepancy hA _

lemma posDiscrepancy_mono {A B : Set ℝ} (hAB : A ⊆ B) (hB : volume B ≠ ⊤) :
    posDiscrepancy A ≤ posDiscrepancy B := by
  refine csSup_le ⟨0, 0, 0, le_rfl, by simp⟩ fun r ⟨a, b, hab, hr⟩ ↦ hr ▸ ?_
  exact (intervalDiscrepancy_mono_set hAB hB a b).trans
    (intervalDiscrepancy_le_posDiscrepancy hB hab)

lemma leftEndDiscrepancy_mono {A B : Set ℝ} (hAB : A ⊆ B) (hB : volume B ≠ ⊤) (z : ℝ) :
    leftEndDiscrepancy A z ≤ leftEndDiscrepancy B z := by
  refine csSup_le ⟨0, z, le_rfl, by simp⟩ fun r ⟨x, hxz, hr⟩ ↦ hr ▸ ?_
  exact (intervalDiscrepancy_mono_set hAB hB x z).trans
    (intervalDiscrepancy_le_leftEndDiscrepancy hB hxz)

@[simp]
lemma posDiscrepancy_vadd (A : Set ℝ) (x : ℝ) : posDiscrepancy (x +ᵥ A) = posDiscrepancy A := by
  rw [posDiscrepancy_def, posDiscrepancy_def]
  congr 1; ext r
  exact ⟨fun ⟨a, b, hab, hr⟩ ↦ ⟨a - x, b - x, by linarith, hr.trans (intervalDiscrepancy_vadd ..)⟩,
    fun ⟨a, b, hab, hr⟩ ↦ ⟨a + x, b + x, by linarith, by simp [hr]⟩⟩

@[simp]
lemma posDiscrepancy_neg (A : Set ℝ) : posDiscrepancy (-A) = posDiscrepancy A := by
  rw [posDiscrepancy_def, posDiscrepancy_def]
  congr 1; ext r
  exact ⟨fun ⟨a, b, hab, hr⟩ ↦ ⟨-b, -a, by linarith, hr.trans (intervalDiscrepancy_neg A a b)⟩,
    fun ⟨a, b, hab, hr⟩ ↦ ⟨-b, -a, by linarith, by simp [hr]⟩⟩

/-- Positive scaling law for `posDiscrepancy`. -/
lemma posDiscrepancy_smul {A : Set ℝ} {c : ℝ} (hc : 0 < c) :
    posDiscrepancy (c • A) = c * posDiscrepancy A := by
  let S : Set ℝ := {r : ℝ | ∃ a b : ℝ, a ≤ b ∧ r = intervalDiscrepancy A a b}
  have hSne : S.Nonempty := ⟨0, 0, 0, le_rfl, by simp⟩
  have hS : (fun r ↦ c * r) '' S =
      {r : ℝ | ∃ a b : ℝ, a ≤ b ∧ r = intervalDiscrepancy (c • A) a b} := by
    ext r
    constructor
    · rintro ⟨s, ⟨a, b, hab, rfl⟩, rfl⟩
      refine ⟨c * a, c * b, mul_le_mul_of_nonneg_left hab hc.le, ?_⟩
      rw [intervalDiscrepancy_smul hc, mul_div_cancel_left₀ _ hc.ne',
        mul_div_cancel_left₀ _ hc.ne']
    · rintro ⟨a, b, hab, rfl⟩
      refine ⟨intervalDiscrepancy A (a / c) (b / c),
        ⟨a / c, b / c, div_le_div_of_nonneg_right hab hc.le, rfl⟩,
        (intervalDiscrepancy_smul hc a b).symm⟩
  rw [posDiscrepancy_def, posDiscrepancy_def, ← hS]
  by_cases hA : BddAbove S
  · exact ((OrderIso.mulLeft₀ c hc).map_csSup' hSne hA).symm
  · have hA' : ¬ BddAbove ((fun r ↦ c * r) '' S) := by
      intro ⟨M, hM⟩
      refine hA ⟨M / c, fun r hr ↦ ?_⟩
      exact (le_div_iff₀ hc).mpr (mul_comm c r ▸ hM ⟨r, hr, rfl⟩)
    rw [Real.sSup_of_not_bddAbove hA, Real.sSup_of_not_bddAbove hA', mul_zero]

lemma leftEndDiscrepancy_neg (A : Set ℝ) (z : ℝ) :
    leftEndDiscrepancy (-A) (-z) = rightEndDiscrepancy A z := by
  rw [leftEndDiscrepancy_def, rightEndDiscrepancy_def]
  congr 1; ext r
  exact ⟨fun ⟨x, hxz, hr⟩ ↦ ⟨-x, by linarith, by simp [hr]⟩,
    fun ⟨x, hzx, hr⟩ ↦ ⟨-x, by linarith, by simp [hr]⟩⟩

lemma rightEndDiscrepancy_neg (A : Set ℝ) (z : ℝ) :
    rightEndDiscrepancy (-A) (-z) = leftEndDiscrepancy A z := by
  simpa using (leftEndDiscrepancy_neg (-A) (-z)).symm

@[simp]
lemma leftDiscrepancy_neg (A : Set ℝ) :
    leftDiscrepancy (-A) = rightDiscrepancy A := by
  rw [leftDiscrepancy_def, rightDiscrepancy_def, Real.sInf_neg, rightEndDiscrepancy_neg]

@[simp]
lemma rightDiscrepancy_neg (A : Set ℝ) :
    rightDiscrepancy (-A) = leftDiscrepancy A := by
  rw [rightDiscrepancy_def, leftDiscrepancy_def, Real.sSup_neg, leftEndDiscrepancy_neg]

/-! ### Cumulative measure on `[0, u]` and nearest gap endpoints -/

/-- Cumulative distribution $f_A(u) = |A \cap [0, u]|$ of `A ∩ [0, ∞)` on `[0, u]` (equal to `0`
for `u ≤ 0`). -/
noncomputable def cumMeasure (A : Set ℝ) (u : ℝ) : ℝ :=
  volume.real (A ∩ Icc 0 u)

lemma cumMeasure_def (A : Set ℝ) (u : ℝ) :
    cumMeasure A u = volume.real (A ∩ Icc 0 u) := by
  rfl

@[simp]
lemma cumMeasure_empty (u : ℝ) : cumMeasure ∅ u = 0 := by
  simp [cumMeasure_def]

@[simp]
lemma cumMeasure_zero (A : Set ℝ) : cumMeasure A 0 = 0 := by
  simp [cumMeasure_def, Icc_self, volume_real_inter_singleton]

lemma cumMeasure_of_nonpos (A : Set ℝ) {u : ℝ} (hu : u ≤ 0) : cumMeasure A u = 0 := by
  rcases eq_or_lt_of_le hu with rfl | hlt
  · exact cumMeasure_zero A
  · simp [cumMeasure_def, Icc_eq_empty_of_lt hlt]

lemma cumMeasure_nonneg (A : Set ℝ) (u : ℝ) : 0 ≤ cumMeasure A u :=
  measureReal_nonneg

lemma cumMeasure_mono (A : Set ℝ) {u v : ℝ} (huv : u ≤ v) :
    cumMeasure A u ≤ cumMeasure A v := by
  rcases le_or_gt u 0 with hu | hu
  · rw [cumMeasure_of_nonpos A hu]
    exact cumMeasure_nonneg A v
  · refine measureReal_mono (inter_subset_inter_right A (Icc_subset_Icc_right huv)) ?_
    exact ne_top_of_le_ne_top (by simp : volume (Icc 0 v) ≠ ⊤) (measure_mono inter_subset_right)

lemma cumMeasure_mono_set {A B : Set ℝ} (hAB : A ⊆ B) (u : ℝ) :
    cumMeasure A u ≤ cumMeasure B u := by
  refine measureReal_mono (inter_subset_inter_left _ hAB) ?_
  exact ne_top_of_le_ne_top (by simp : volume (Icc 0 u) ≠ ⊤) (measure_mono inter_subset_right)

/-- Difference identity `f(β) - f(α) = |A ∩ [α, β]|` for `0 ≤ α ≤ β`. -/
lemma cumMeasure_sub_eq_volume_real_inter_Icc (A : Set ℝ) {α β : ℝ} (hα : 0 ≤ α)
    (hαβ : α ≤ β) : cumMeasure A β - cumMeasure A α = volume.real (A ∩ Icc α β) := by
  rw [cumMeasure_def, cumMeasure_def, volume_real_inter_Icc_add A hα hαβ]
  ring

lemma cumMeasure_sub_le (A : Set ℝ) {α β : ℝ} (hαβ : α ≤ β) :
    cumMeasure A β - cumMeasure A α ≤ β - α := by
  rcases le_or_gt β 0 with hβ | hβ
  · rw [cumMeasure_of_nonpos A hβ, cumMeasure_of_nonpos A (hαβ.trans hβ)]
    linarith
  · rcases le_or_gt 0 α with hα | hα
    · rw [cumMeasure_sub_eq_volume_real_inter_Icc A hα hαβ]
      exact volume_real_inter_Icc_le A hαβ
    · rw [cumMeasure_of_nonpos A hα.le, sub_zero, cumMeasure_def]
      exact (volume_real_inter_Icc_le A hβ.le).trans (by linarith)

lemma abs_cumMeasure_sub_le (A : Set ℝ) (u v : ℝ) :
    |cumMeasure A u - cumMeasure A v| ≤ |u - v| := by
  rcases le_total u v with huv | hvu
  · rw [abs_of_nonpos (sub_nonpos.mpr (cumMeasure_mono A huv)),
      abs_of_nonpos (sub_nonpos.mpr huv), neg_sub, neg_sub]
    exact cumMeasure_sub_le A huv
  · rw [abs_of_nonneg (sub_nonneg.mpr (cumMeasure_mono A hvu)),
      abs_of_nonneg (sub_nonneg.mpr hvu)]
    exact cumMeasure_sub_le A hvu

lemma cumMeasure_eq_zero_of_forall_ge {A : Set ℝ} {d : ℝ} (hd : 0 ≤ d) (hmin : ∀ x ∈ A, d ≤ x)
    {u : ℝ} (hu : u ≤ d) : cumMeasure A u = 0 := by
  rcases lt_or_eq_of_le hu with hlt | rfl
  · have hem : A ∩ Icc 0 u = ∅ := by
      ext x; simp only [mem_inter_iff, mem_Icc, mem_empty_iff_false, iff_false, not_and]
      intro hxA _ hxu; linarith [hmin x hxA]
    simp [cumMeasure_def, hem]
  · have hsub : A ∩ Icc 0 u ⊆ {u} := fun x ⟨hxA, _, hxu⟩ ↦
      mem_singleton_iff.mpr (le_antisymm hxu (hmin x hxA))
    have h0 : volume (A ∩ Icc 0 u) = 0 := measure_mono_null hsub (measure_singleton u)
    simp [cumMeasure_def, measureReal_def, h0]

lemma cumMeasure_eq_volume_real_inter_Icc_of_forall_ge {A : Set ℝ} {d : ℝ} (hd : 0 ≤ d)
    (hmin : ∀ x ∈ A, d ≤ x) {u : ℝ} (hu : d ≤ u) :
    cumMeasure A u = volume.real (A ∩ Icc d u) := by
  have h := cumMeasure_sub_eq_volume_real_inter_Icc A hd hu
  rw [cumMeasure_eq_zero_of_forall_ge hd hmin le_rfl, sub_zero] at h
  exact h

/-- Last element $\max(A \cap (-\infty, z])$ of `A` on or before `z`. -/
noncomputable def lastBefore (A : Set ℝ) (z : ℝ) : ℝ :=
  sSup (A ∩ Iic z)

lemma lastBefore_def (A : Set ℝ) (z : ℝ) : lastBefore A z = sSup (A ∩ Iic z) := by
  rfl

/-- First element $\min(A \cap [z, \infty))$ of `A` on or after `z`. -/
noncomputable def firstAfter (A : Set ℝ) (z : ℝ) : ℝ :=
  sInf (A ∩ Ici z)

lemma firstAfter_def (A : Set ℝ) (z : ℝ) : firstAfter A z = sInf (A ∩ Ici z) := by
  rfl

lemma lastBefore_mem_and_le {A : Set ℝ} (hAc : IsClosed A) {z : ℝ}
    (hne : (A ∩ Iic z).Nonempty) : lastBefore A z ∈ A ∧ lastBefore A z ≤ z :=
  (hAc.inter isClosed_Iic).csSup_mem hne ⟨z, fun _ hx ↦ hx.2⟩

lemma firstAfter_mem_and_ge {A : Set ℝ} (hAc : IsClosed A) {z : ℝ}
    (hne : (A ∩ Ici z).Nonempty) : firstAfter A z ∈ A ∧ z ≤ firstAfter A z :=
  (hAc.inter isClosed_Ici).csInf_mem hne ⟨z, fun _ hx ↦ hx.2⟩

lemma notMem_of_mem_Ioo_lastBefore_firstAfter {A : Set ℝ} {z x : ℝ}
    (hx : x ∈ Ioo (lastBefore A z) (firstAfter A z)) : x ∉ A := by
  intro hxA
  rcases le_or_gt x z with hxz | hzx
  · exact hx.1.not_ge (le_csSup ⟨z, fun _ h ↦ h.2⟩ ⟨hxA, hxz⟩)
  · exact hx.2.not_ge (csInf_le ⟨z, fun _ h ↦ h.2⟩ ⟨hxA, hzx.le⟩)

/-! ### Subintervals, balanced intervals, and finite unions of closed intervals -/

/-- `[p, q]` is a left subinterval of `[a, b]` if `p = a` and `q ∈ [a, b]`. -/
def IsLeftSubinterval (a b p q : ℝ) : Prop :=
  p = a ∧ q ∈ Icc a b

@[simp, grind =]
lemma isLeftSubinterval_iff {a b p q : ℝ} :
    IsLeftSubinterval a b p q ↔ p = a ∧ q ∈ Icc a b := by
  rfl

/-- `[p, q]` is a right subinterval of `[a, b]` if `p ∈ [a, b]` and `q = b`. -/
def IsRightSubinterval (a b p q : ℝ) : Prop :=
  p ∈ Icc a b ∧ q = b

@[simp, grind =]
lemma isRightSubinterval_iff {a b p q : ℝ} :
    IsRightSubinterval a b p q ↔ p ∈ Icc a b ∧ q = b := by
  rfl

/-- `[a, b]` is left balanced with respect to `A` if `a ≤ b`, `a ∈ A` (encoding the singleton
convention `[a, a]` left balanced iff `a ∈ A`), and `d_A([a, c]) ≥ 0` for all `c ∈ [a, b]`. -/
def IsLeftBalanced (A : Set ℝ) (a b : ℝ) : Prop :=
  a ≤ b ∧ a ∈ A ∧ ∀ c ∈ Icc a b, 0 ≤ intervalDiscrepancy A a c

@[simp, grind =]
lemma isLeftBalanced_iff {A : Set ℝ} {a b : ℝ} :
    IsLeftBalanced A a b ↔ a ≤ b ∧ a ∈ A ∧ ∀ c ∈ Icc a b, 0 ≤ intervalDiscrepancy A a c := by
  rfl

/-- `[a, b]` is right balanced with respect to `A` if `a ≤ b`, `b ∈ A` (encoding the singleton
convention `[a, a]` right balanced iff `a ∈ A`), and `d_A([c, b]) ≥ 0` for all `c ∈ [a, b]`. -/
def IsRightBalanced (A : Set ℝ) (a b : ℝ) : Prop :=
  a ≤ b ∧ b ∈ A ∧ ∀ c ∈ Icc a b, 0 ≤ intervalDiscrepancy A c b

@[simp, grind =]
lemma isRightBalanced_iff {A : Set ℝ} {a b : ℝ} :
    IsRightBalanced A a b ↔ a ≤ b ∧ b ∈ A ∧ ∀ c ∈ Icc a b, 0 ≤ intervalDiscrepancy A c b := by
  rfl

/-- `[a, b]` is balanced with respect to `A` if it is both left balanced and right balanced. -/
def IsBalanced (A : Set ℝ) (a b : ℝ) : Prop :=
  IsLeftBalanced A a b ∧ IsRightBalanced A a b

@[simp, grind =]
lemma isBalanced_iff {A : Set ℝ} {a b : ℝ} :
    IsBalanced A a b ↔ IsLeftBalanced A a b ∧ IsRightBalanced A a b := by
  rfl

/-- `[a, b]` is a maximal left-balanced interval with respect to `A`. -/
def IsMaxLeftBalanced (A : Set ℝ) (a b : ℝ) : Prop :=
  IsLeftBalanced A a b ∧ ∀ c d : ℝ, IsLeftBalanced A c d → Icc a b ⊆ Icc c d → c = a ∧ d = b

@[simp]
lemma isMaxLeftBalanced_iff {A : Set ℝ} {a b : ℝ} :
    IsMaxLeftBalanced A a b ↔
      IsLeftBalanced A a b ∧
        ∀ c d : ℝ, IsLeftBalanced A c d → Icc a b ⊆ Icc c d → c = a ∧ d = b := by
  rfl

/-- `[a, b]` is a maximal balanced interval with respect to `A`. -/
def IsMaxBalanced (A : Set ℝ) (a b : ℝ) : Prop :=
  IsBalanced A a b ∧ ∀ c d : ℝ, IsBalanced A c d → Icc a b ⊆ Icc c d → c = a ∧ d = b

@[simp]
lemma isMaxBalanced_iff {A : Set ℝ} {a b : ℝ} :
    IsMaxBalanced A a b ↔
      IsBalanced A a b ∧ ∀ c d : ℝ, IsBalanced A c d → Icc a b ⊆ Icc c d → c = a ∧ d = b := by
  rfl

/-- `A : Set ℝ` is a union of finitely many finite closed intervals `[p.1, p.2]` (`p.1 ≤ p.2`). -/
def IsFiniteClosedIntervalUnion (A : Set ℝ) : Prop :=
  ∃ S : Finset (ℝ × ℝ), (∀ p ∈ S, p.1 ≤ p.2) ∧ A = ⋃ p ∈ S, Icc p.1 p.2

lemma isFiniteClosedIntervalUnion_iff {A : Set ℝ} :
    IsFiniteClosedIntervalUnion A ↔
      ∃ S : Finset (ℝ × ℝ), (∀ p ∈ S, p.1 ≤ p.2) ∧ A = ⋃ p ∈ S, Icc p.1 p.2 := by
  rfl

lemma isFiniteClosedIntervalUnion_empty : IsFiniteClosedIntervalUnion ∅ :=
  ⟨∅, by simp, by simp⟩

lemma isFiniteClosedIntervalUnion_Icc (a b : ℝ) : IsFiniteClosedIntervalUnion (Icc a b) := by
  rcases le_or_gt a b with hab | hba
  · exact ⟨{(a, b)}, by simp [hab], by simp⟩
  · rw [Icc_eq_empty_of_lt hba]
    exact isFiniteClosedIntervalUnion_empty

lemma IsFiniteClosedIntervalUnion.union {A B : Set ℝ} (hA : IsFiniteClosedIntervalUnion A)
    (hB : IsFiniteClosedIntervalUnion B) : IsFiniteClosedIntervalUnion (A ∪ B) := by
  classical
  obtain ⟨S₁, hS₁, rfl⟩ := hA
  obtain ⟨S₂, hS₂, rfl⟩ := hB
  refine ⟨S₁ ∪ S₂, fun p hp ↦ ?_, ?_⟩
  · rcases Finset.mem_union.mp hp with hp1 | hp2
    · exact hS₁ p hp1
    · exact hS₂ p hp2
  · ext x
    simp only [mem_union, mem_iUnion, Finset.mem_union]
    exact ⟨fun h ↦ h.elim (fun ⟨p, hp, hx⟩ ↦ ⟨p, Or.inl hp, hx⟩)
        (fun ⟨p, hp, hx⟩ ↦ ⟨p, Or.inr hp, hx⟩),
      fun ⟨p, hp, hx⟩ ↦ hp.elim (fun h1 ↦ Or.inl ⟨p, h1, hx⟩) (fun h2 ↦ Or.inr ⟨p, h2, hx⟩)⟩

lemma IsFiniteClosedIntervalUnion.inter_Icc {A : Set ℝ} (hA : IsFiniteClosedIntervalUnion A)
    (c d : ℝ) : IsFiniteClosedIntervalUnion (A ∩ Icc c d) := by
  classical
  obtain ⟨S, _, rfl⟩ := hA
  let T := (S.image fun p ↦ (max p.1 c, min p.2 d)).filter fun q ↦ q.1 ≤ q.2
  refine ⟨T, fun q hq ↦ (Finset.mem_filter.mp hq).2, ?_⟩
  ext x
  simp only [mem_inter_iff, mem_iUnion, mem_Icc, T, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨p, hpS, hpx1, hpx2⟩, hcx, hxd⟩
    have hmaxmin : (max p.1 c, min p.2 d).1 ≤ (max p.1 c, min p.2 d).2 :=
      (max_le hpx1 hcx).trans (le_min hpx2 hxd)
    exact ⟨(max p.1 c, min p.2 d), ⟨⟨p, hpS, rfl⟩, hmaxmin⟩, max_le hpx1 hcx, le_min hpx2 hxd⟩
  · rintro ⟨q, ⟨⟨p, hpS, rfl⟩, _⟩, hqx1, hqx2⟩
    exact ⟨⟨p, hpS, (le_max_left _ _).trans hqx1, hqx2.trans (min_le_left _ _)⟩,
      (le_max_right _ _).trans hqx1, hqx2.trans (min_le_right _ _)⟩

lemma IsFiniteClosedIntervalUnion.neg {A : Set ℝ} (hA : IsFiniteClosedIntervalUnion A) :
    IsFiniteClosedIntervalUnion (-A) := by
  classical
  obtain ⟨S, hS, rfl⟩ := hA
  refine ⟨S.image fun p ↦ (-p.2, -p.1), ?_, ?_⟩
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    linarith [hS p hp]
  · ext x
    simp only [mem_neg, mem_iUnion, mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨p, hp, h1, h2⟩
      exact ⟨(-p.2, -p.1), ⟨p, hp, rfl⟩, by linarith, by linarith⟩
    · rintro ⟨q, ⟨p, hp, rfl⟩, h1, h2⟩
      exact ⟨p, hp, by linarith, by linarith⟩

lemma IsFiniteClosedIntervalUnion.vadd {A : Set ℝ} (hA : IsFiniteClosedIntervalUnion A) (x : ℝ) :
    IsFiniteClosedIntervalUnion (x +ᵥ A) := by
  classical
  obtain ⟨S, hS, rfl⟩ := hA
  refine ⟨S.image fun p ↦ (x + p.1, x + p.2), ?_, ?_⟩
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    linarith [hS p hp]
  · ext y
    simp only [mem_vadd_set, vadd_eq_add, mem_iUnion, mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨z, ⟨p, hp, h1, h2⟩, rfl⟩
      exact ⟨(x + p.1, x + p.2), ⟨p, hp, rfl⟩, by linarith, by linarith⟩
    · rintro ⟨q, ⟨p, hp, rfl⟩, h1, h2⟩
      exact ⟨y - x, ⟨p, hp, by linarith, by linarith⟩, by ring⟩

lemma IsFiniteClosedIntervalUnion.isCompact {A : Set ℝ} (hA : IsFiniteClosedIntervalUnion A) :
    IsCompact A := by
  obtain ⟨S, _, rfl⟩ := hA
  exact S.finite_toSet.isCompact_biUnion fun _ _ ↦ isCompact_Icc

lemma IsFiniteClosedIntervalUnion.isClosed {A : Set ℝ} (hA : IsFiniteClosedIntervalUnion A) :
    IsClosed A :=
  hA.isCompact.isClosed

lemma IsFiniteClosedIntervalUnion.measurableSet {A : Set ℝ}
    (hA : IsFiniteClosedIntervalUnion A) : MeasurableSet A :=
  hA.isClosed.measurableSet

lemma IsFiniteClosedIntervalUnion.volume_ne_top {A : Set ℝ}
    (hA : IsFiniteClosedIntervalUnion A) : volume A ≠ ⊤ :=
  hA.isCompact.measure_lt_top.ne

end Papers.arxiv_2607_06073
