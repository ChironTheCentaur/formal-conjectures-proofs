module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section

open Set MeasureTheory

namespace Erdos120

def Erdos120For (A : Set ℝ) : Prop := ∃ E : Set ℝ,
  MeasurableSet E ∧ 0 < volume E ∧ ∀ a b : ℝ, a ≠ 0 → ¬ .image (fun x => a * x + b) A ⊆ E

/-- Steinhaus-type argument: a compact `K ⊆ E` of positive measure and an open `U ⊇ K`
of slightly larger measure; small translates of `K` stay in `U`, so finitely many
translates of `K` must share a common point. -/
theorem erdos_120.variants.finite_set {A : Set ℝ} (h : A.Finite) : ¬ Erdos120For A := by
  rintro ⟨E, hEm, hEpos, hno⟩
  set F : Finset ℝ := h.toFinset with hF
  obtain ⟨K, hKE, hKc, hKpos⟩ := hEm.exists_lt_isCompact hEpos
  have hKfin : volume K ≠ ⊤ := hKc.measure_lt_top.ne
  have hc0 : ((F.card : ENNReal) + 1) ≠ 0 := by simp
  have hctop : ((F.card : ENNReal) + 1) ≠ ⊤ := by simp
  set ε : ENNReal := volume K / ((F.card : ENNReal) + 1) with hε
  have hε0 : ε ≠ 0 := ENNReal.div_ne_zero.2 ⟨hKpos.ne', hctop⟩
  have hεtop : ε ≠ ⊤ := ENNReal.div_ne_top hKfin hc0
  obtain ⟨U, hKU, hUo, hU⟩ :=
    Set.exists_isOpen_lt_of_lt K (volume K + ε) (ENNReal.lt_add_right hKfin hε0)
  obtain ⟨δ, hδ, hδU⟩ := hKc.exists_thickening_subset_open hUo hKU
  set M : ℝ := ∑ x ∈ F, |x| + 1 with hM
  have hxM : ∀ x ∈ A, |x| < M := by
    intro x hx
    have : |x| ≤ ∑ y ∈ F, |y| :=
      Finset.single_le_sum (f := fun y => |y|) (fun y _ => abs_nonneg y) (h.mem_toFinset.2 hx)
    linarith
  have hMpos : 0 < M := by
    have : 0 ≤ ∑ y ∈ F, |y| := Finset.sum_nonneg (fun y _ => abs_nonneg y)
    linarith
  set a : ℝ := δ / M with ha
  have ha0 : 0 < a := div_pos hδ hMpos
  have hax : ∀ x ∈ A, |a * x| < δ := by
    intro x hx
    rw [abs_mul, abs_of_pos ha0, ha, div_mul_eq_mul_div, div_lt_iff₀ hMpos]
    exact mul_lt_mul_of_pos_left (hxM x hx) hδ
  let P : ℝ → Set ℝ := fun x => (fun b => a * x + b) ⁻¹' K
  have hPmeas : ∀ x, volume (P x) = volume K := fun x => measure_preimage_add _ _ _
  have hPU : ∀ x ∈ A, P x ⊆ U := by
    intro x hx b hb
    apply hδU
    rw [Metric.mem_thickening_iff]
    refine ⟨a * x + b, hb, ?_⟩
    rw [Real.dist_eq]
    have : b - (a * x + b) = -(a * x) := by ring
    rw [this, abs_neg]
    exact hax x hx
  have hbad : ∀ x ∈ A, volume (U \ P x) < ε := by
    intro x hx
    have hPm : MeasurableSet (P x) :=
      hKc.isClosed.measurableSet.preimage (measurable_const_add _)
    have h1 := measure_sdiff_add_inter (μ := volume) U hPm
    rw [inter_eq_right.2 (hPU x hx), hPmeas] at h1
    have : volume (U \ P x) + volume K < ε + volume K := by
      rw [h1, add_comm ε]; exact hU
    exact (ENNReal.add_lt_add_iff_right hKfin).1 this
  have hunion : volume (⋃ x ∈ F, U \ P x) < volume U := by
    calc volume (⋃ x ∈ F, U \ P x) ≤ ∑ x ∈ F, volume (U \ P x) :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ _x ∈ F, ε :=
          Finset.sum_le_sum (fun x hx => (hbad x (h.mem_toFinset.1 hx)).le)
      _ = (F.card : ENNReal) * ε := by simp
      _ < ((F.card : ENNReal) + 1) * ε := by
          rw [mul_comm _ ε, mul_comm _ ε]
          exact ENNReal.mul_lt_mul_right hε0 hεtop (ENNReal.lt_add_right (by simp) one_ne_zero)
      _ = volume K := ENNReal.mul_div_cancel hc0 hctop
      _ ≤ volume U := measure_mono hKU
  obtain ⟨b, hbU, hb⟩ : ∃ b ∈ U, b ∉ ⋃ x ∈ F, U \ P x := by
    by_contra hcon
    push Not at hcon
    exact (measure_mono hcon).not_gt hunion
  apply hno a b ha0.ne'
  rintro _ ⟨x, hx, rfl⟩
  apply hKE
  simp only [mem_iUnion, mem_sdiff, not_exists, not_and, not_not] at hb
  exact hb x (h.mem_toFinset.2 hx) hbU

end Erdos120
