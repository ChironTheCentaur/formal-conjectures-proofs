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

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.MetricSpace.Lipschitz
public import FormalConjecturesProofs.Green3FGY.Discrepancy

import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Periodic Grid Thinning, Compact Outer Approximation, and Translate Amplification

Periodic grid sets $E_{\delta, \alpha} = \{x \in \mathbb{R} : 0 \le \{x / \delta\} \le \alpha\}$,
interval intersection measure bounds, Lipschitz continuity and intermediate-value thinning of
positive discrepancy on finite closed-interval unions, compact outer approximation by finite
unions of closed intervals, and integer-translate amplification bounds for measure, discrepancy,
and iterated sumsets, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_06073.periodicGridSet`,
  `Papers.arxiv_2607_06073.periodicGridSet_eq_iUnion_Icc`,
  `Papers.arxiv_2607_06073.volume_real_inter_periodicGridSet_bounds`,
  `Papers.arxiv_2607_06073.volume_real_inter_periodicGridSet_bounds_of_ordConnected`,
  `Papers.arxiv_2607_06073.isFiniteClosedIntervalUnion_inter_periodicGridSet`.
* `Papers.arxiv_2607_06073.exists_lipschitzWith_posDiscrepancy_inter_periodicGridSet`,
  `Papers.arxiv_2607_06073.exists_lipschitzOnWith_posDiscrepancy_inter_periodicGridSet`,
  `Papers.arxiv_2607_06073.continuous_posDiscrepancy_inter_periodicGridSet`,
  `Papers.arxiv_2607_06073.exists_thinning_posDiscrepancy_eq`.
* `Papers.arxiv_2607_06073.posDiscrepancy_le_add_two_mul_sub`,
  `Papers.arxiv_2607_06073.exists_isFiniteClosedIntervalUnion_superset_of_isCompact`,
  `Papers.arxiv_2607_06073.tendsto_volume_real_add_Icc_symm_of_isCompact`,
  `Papers.arxiv_2607_06073.tendsto_volume_real_add_Icc_two_div_of_isCompact`,
  `Papers.arxiv_2607_06073.add_Icc_symm_add_subset`,
  `Papers.arxiv_2607_06073.add_Icc_symm_sub_subset`.
* `Papers.arxiv_2607_06073.amplifiedSet`,
  `Papers.arxiv_2607_06073.volume_real_amplifiedSet`,
  `Papers.arxiv_2607_06073.posDiscrepancy_amplifiedSet_le`,
  `Papers.arxiv_2607_06073.volume_real_amplifiedSet_add_le`.

## Source correspondence

`product_set_arxiv.tex` (`arXiv:2607.06073`):
* Compact and finite-interval-union approximation for positive discrepancy (`lines 226–232`):
  `posDiscrepancy_le_add_two_mul_sub`,
  `exists_isFiniteClosedIntervalUnion_superset_of_isCompact`,
  `tendsto_volume_real_add_Icc_symm_of_isCompact`,
  `tendsto_volume_real_add_Icc_two_div_of_isCompact`.
* Lemma `\label{reduce d}` (`lines 647–658`):
  `periodicGridSet`, `volume_real_inter_periodicGridSet_bounds`,
  `volume_real_inter_periodicGridSet_bounds_of_ordConnected`.
* Continuous periodic thinning in the proof of Corollary `\label{different discrepancies}`
  (`lines 665–685`):
  `isFiniteClosedIntervalUnion_inter_periodicGridSet`,
  `exists_lipschitzOnWith_posDiscrepancy_inter_periodicGridSet`,
  `exists_thinning_posDiscrepancy_eq`.
* Integer-translate amplification bounds for sets of small doubling (`lines 720–765`):
  `amplifiedSet`, `volume_real_amplifiedSet`, `posDiscrepancy_amplifiedSet_le`,
  `volume_real_amplifiedSet_add_le`.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2607_06073

private lemma volume_real_inter_singleton (A : Set ℝ) (a : ℝ) :
    volume.real (A ∩ {a}) = 0 := by
  have h0 : volume (A ∩ {a}) = 0 := measure_mono_null inter_subset_right (measure_singleton a)
  simp [measureReal_def, h0]

/-! ### Discrepancy perturbation and compact outer approximation -/

private lemma posDiscrepancy_le_add_two_mul_sdiff {K F : Set ℝ} (hKF : K ⊆ F)
    (hFfin : volume F ≠ ⊤) :
    posDiscrepancy F ≤ posDiscrepancy K + 2 * volume.real (F \ K) := by
  have hKfin : volume K ≠ ⊤ := ne_top_of_le_ne_top hFfin (measure_mono hKF)
  have hsdiff_fin : volume (F \ K) ≠ ⊤ := ne_top_of_le_ne_top hFfin (measure_mono sdiff_subset)
  rw [posDiscrepancy_le_iff hFfin]
  intro a b hab
  have hcov : F ∩ Icc a b ⊆ (K ∩ Icc a b) ∪ (F \ K) := by
    intro x ⟨hxF, hxI⟩
    by_cases hxK : x ∈ K
    · exact Or.inl ⟨hxK, hxI⟩
    · exact Or.inr ⟨hxF, hxK⟩
  have hKI_fin : volume (K ∩ Icc a b) ≠ ⊤ :=
    ne_top_of_le_ne_top hKfin (measure_mono inter_subset_left)
  have huni_fin : volume ((K ∩ Icc a b) ∪ (F \ K)) ≠ ⊤ :=
    ((measure_union_le _ _).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hKI_fin.lt_top, hsdiff_fin.lt_top⟩)).ne
  have hm := (measureReal_mono hcov huni_fin).trans (measureReal_union_le _ _)
  have hdK := intervalDiscrepancy_le_posDiscrepancy hKfin hab
  rw [intervalDiscrepancy_def] at hdK ⊢
  linarith

/-- Perturbation bound $d(F) \le d(K) + 2(|F| - |K|)$ for a measurable subset `K ⊆ F` of a
set `F` of finite Lebesgue measure. -/
theorem posDiscrepancy_le_add_two_mul_sub {K F : Set ℝ} (hKm : MeasurableSet K) (hKF : K ⊆ F)
    (hFfin : volume F ≠ ⊤) :
    posDiscrepancy F ≤ posDiscrepancy K + 2 * (volume.real F - volume.real K) := by
  have hsplit := measureReal_inter_add_sdiff (s := F) (t := K) hKm hFfin
  rw [inter_eq_right.mpr hKF] at hsplit
  have hsdiff : volume.real (F \ K) = volume.real F - volume.real K := by linarith
  exact (posDiscrepancy_le_add_two_mul_sdiff hKF hFfin).trans_eq (by rw [hsdiff])

/-- Every nonempty compact set `K ⊆ ℝ` admits a finite closed-interval-union outer approximation
`F` satisfying `K ⊆ F ⊆ K + [-r, r]` for any `r > 0`. -/
theorem exists_isFiniteClosedIntervalUnion_superset_of_isCompact {K : Set ℝ}
    (hK : IsCompact K) (hKne : K.Nonempty) {r : ℝ} (hr : 0 < r) :
    ∃ F : Set ℝ, IsFiniteClosedIntervalUnion F ∧ F.Nonempty ∧ K ⊆ F ∧ F ⊆ K + Icc (-r) r := by
  classical
  obtain ⟨S, hS⟩ := hK.elim_finite_subcover
    (fun y : ↑K ↦ Ioo ((y : ℝ) - r) ((y : ℝ) + r))
    (fun _ ↦ isOpen_Ioo)
    (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, by linarith, by linarith⟩)
  let F : Set ℝ := ⋃ y ∈ S, Icc ((y : ℝ) - r) ((y : ℝ) + r)
  have hKF : K ⊆ F := fun x hx ↦ by
    obtain ⟨y, hyS, hxy⟩ := mem_iUnion₂.mp (hS hx)
    exact mem_iUnion₂.mpr ⟨y, hyS, Ioo_subset_Icc_self hxy⟩
  have hFu : IsFiniteClosedIntervalUnion F := by
    rw [isFiniteClosedIntervalUnion_iff]
    refine ⟨S.image fun y : ↑K ↦ ((y : ℝ) - r, (y : ℝ) + r), ?_, ?_⟩
    · intro p hp
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hp
      linarith
    · ext x
      simp only [F, mem_iUnion₂]
      constructor
      · rintro ⟨y, hyS, hx⟩
        exact ⟨((y : ℝ) - r, (y : ℝ) + r), Finset.mem_image.mpr ⟨y, hyS, rfl⟩, hx⟩
      · rintro ⟨p, hp, hx⟩
        obtain ⟨y, hyS, rfl⟩ := Finset.mem_image.mp hp
        exact ⟨y, hyS, hx⟩
  have hFsub : F ⊆ K + Icc (-r) r := by
    intro x hx
    obtain ⟨y, _, hx1, hx2⟩ := mem_iUnion₂.mp hx
    exact Set.mem_add.mpr ⟨(y : ℝ), y.2, x - (y : ℝ), ⟨by linarith, by linarith⟩,
      add_sub_cancel _ _⟩
  exact ⟨F, hFu, hKne.mono hKF, hKF, hFsub⟩

private lemma tendsto_volume_real_add_Icc_div_aux {C : Set ℝ} (hC : IsCompact C) {c : ℝ}
    (hc : 0 < c) :
    Filter.Tendsto
      (fun n : ℕ ↦ volume.real (C + Icc (-(c / ((n : ℝ) + 1))) (c / ((n : ℝ) + 1))))
      Filter.atTop (nhds (volume.real C)) := by
  let D : ℕ → Set ℝ := fun n ↦ C + Icc (-(c / ((n : ℝ) + 1))) (c / ((n : ℝ) + 1))
  have hDc : ∀ n : ℕ, IsCompact (D n) := fun _ ↦ hC.add isCompact_Icc
  have hDm : ∀ n : ℕ, NullMeasurableSet (D n) volume :=
    fun n ↦ (hDc n).isClosed.measurableSet.nullMeasurableSet
  have hanti : Antitone D := by
    intro m n hmn
    have hdiv : c / ((n : ℝ) + 1) ≤ c / ((m : ℝ) + 1) :=
      div_le_div_of_nonneg_left hc.le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hmn 1)
    exact add_subset_add_left (Icc_subset_Icc (neg_le_neg hdiv) hdiv)
  have hiInter : (⋂ n : ℕ, D n) = C := by
    apply Subset.antisymm
    · intro z hz
      rw [← hC.isClosed.closure_eq, Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨n, hn⟩ := exists_nat_gt (c / ε)
      have hdiv_lt : c / ((n : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ (by positivity)]
        have := (div_lt_iff₀ hε).mp hn
        linarith
      obtain ⟨w, hwC, u, huI, hwuz⟩ := Set.mem_add.mp (mem_iInter.mp hz n)
      refine ⟨w, hwC, ?_⟩
      have hdist : dist z w = |u| := by
        rw [Real.dist_eq, ← hwuz]
        ring_nf
      rw [hdist]
      exact (abs_le.mpr huI).trans_lt hdiv_lt
    · intro x hx
      refine mem_iInter.mpr fun n ↦ ?_
      have hpos : 0 < c / ((n : ℝ) + 1) := by positivity
      exact Set.mem_add.mpr ⟨x, hx, 0, ⟨by linarith, by linarith⟩, add_zero x⟩
  have htend := MeasureTheory.tendsto_measure_iInter_atTop hDm hanti
    ⟨0, (hDc 0).measure_lt_top.ne⟩
  rw [hiInter] at htend
  exact (ENNReal.tendsto_toReal hC.measure_lt_top.ne).comp htend

/-- Outer continuity of Lebesgue measure along symmetric closed thickenings
`C + [-(1 / (n + 1)), 1 / (n + 1)]` of a compact set `C ⊆ ℝ`. -/
theorem tendsto_volume_real_add_Icc_symm_of_isCompact {C : Set ℝ} (hC : IsCompact C) :
    Filter.Tendsto
      (fun n : ℕ ↦ volume.real (C + Icc (-(1 / ((n : ℝ) + 1))) (1 / ((n : ℝ) + 1))))
      Filter.atTop (nhds (volume.real C)) :=
  tendsto_volume_real_add_Icc_div_aux hC one_pos

/-- Outer continuity of Lebesgue measure along symmetric closed thickenings
`C + [-(2 / (n + 1)), 2 / (n + 1)]` of a compact set `C ⊆ ℝ`. -/
theorem tendsto_volume_real_add_Icc_two_div_of_isCompact {C : Set ℝ} (hC : IsCompact C) :
    Filter.Tendsto
      (fun n : ℕ ↦ volume.real (C + Icc (-(2 / ((n : ℝ) + 1))) (2 / ((n : ℝ) + 1))))
      Filter.atTop (nhds (volume.real C)) :=
  tendsto_volume_real_add_Icc_div_aux hC two_pos

/-- Pointwise sum inclusion for sets thickened by `[-r, r]`. -/
lemma add_Icc_symm_add_subset (K₁ K₂ : Set ℝ) (r : ℝ) :
    (K₁ + Icc (-r) r) + (K₂ + Icc (-r) r) ⊆ (K₁ + K₂) + Icc (-(2 * r)) (2 * r) := by
  intro z hz
  obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Set.mem_add.mp hz
  obtain ⟨k₁, hk₁, u₁, hu₁, rfl⟩ := Set.mem_add.mp hx₁
  obtain ⟨k₂, hk₂, u₂, hu₂, rfl⟩ := Set.mem_add.mp hx₂
  refine Set.mem_add.mpr ⟨k₁ + k₂, add_mem_add hk₁ hk₂, u₁ + u₂,
    ⟨by linarith [hu₁.1, hu₂.1], by linarith [hu₁.2, hu₂.2]⟩, ?_⟩
  ring

/-- Pointwise difference inclusion for sets thickened by `[-r, r]`. -/
lemma add_Icc_symm_sub_subset (K₁ K₂ : Set ℝ) (r : ℝ) :
    (K₁ + Icc (-r) r) - (K₂ + Icc (-r) r) ⊆ (K₁ - K₂) + Icc (-(2 * r)) (2 * r) := by
  intro z hz
  obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Set.mem_sub.mp hz
  obtain ⟨k₁, hk₁, u₁, hu₁, rfl⟩ := Set.mem_add.mp hx₁
  obtain ⟨k₂, hk₂, u₂, hu₂, rfl⟩ := Set.mem_add.mp hx₂
  refine Set.mem_add.mpr ⟨k₁ - k₂, sub_mem_sub hk₁ hk₂, u₁ - u₂,
    ⟨by linarith [hu₁.1, hu₂.2], by linarith [hu₁.2, hu₂.1]⟩, ?_⟩
  ring

/-! ### Periodic grid sets and continuous discrepancy thinning -/

/-- The periodic grid set
$E_{\delta, \alpha} = \{x \in \mathbb{R} : 0 \le \{x / \delta\} \le \alpha\}$ associated with
period $\delta$ and density parameter $\alpha$. -/
def periodicGridSet (δ α : ℝ) : Set ℝ :=
  {x : ℝ | 0 ≤ Int.fract (x / δ) ∧ Int.fract (x / δ) ≤ α}

lemma periodicGridSet_def (δ α : ℝ) :
    periodicGridSet δ α = {x : ℝ | 0 ≤ Int.fract (x / δ) ∧ Int.fract (x / δ) ≤ α} := by
  rfl

@[simp, grind =]
lemma mem_periodicGridSet_iff {δ α x : ℝ} :
    x ∈ periodicGridSet δ α ↔ 0 ≤ Int.fract (x / δ) ∧ Int.fract (x / δ) ≤ α := by
  rfl

@[simp]
lemma periodicGridSet_one (δ : ℝ) : periodicGridSet δ 1 = Set.univ := by
  ext x
  simp [Int.fract_nonneg, (Int.fract_lt_one _).le]

/-- Decomposition of `periodicGridSet δ α` (`δ > 0`) as the union of closed intervals
`[k * δ, (k + α) * δ]` over `k : ℤ`. -/
theorem periodicGridSet_eq_iUnion_Icc {δ α : ℝ} (hδ : 0 < δ) :
    periodicGridSet δ α = ⋃ k : ℤ, Icc ((k : ℝ) * δ) (((k : ℝ) + α) * δ) := by
  ext x
  simp only [mem_periodicGridSet_iff, mem_iUnion, mem_Icc]
  constructor
  · rintro ⟨h0, hα⟩
    refine ⟨⌊x / δ⌋, ?_, ?_⟩
    · have hfl : (⌊x / δ⌋ : ℝ) ≤ x / δ := by
        have := Int.floor_add_fract (x / δ)
        linarith
      exact (le_div_iff₀ hδ).mp hfl
    · have hfr : x / δ ≤ (⌊x / δ⌋ : ℝ) + α := by
        have := Int.floor_add_fract (x / δ)
        linarith
      exact (div_le_iff₀ hδ).mp hfr
  · rintro ⟨k, hk1, hk2⟩
    refine ⟨Int.fract_nonneg _, ?_⟩
    rcases lt_or_ge α 1 with hαlt | hαge
    · have h1 : (k : ℝ) ≤ x / δ := (le_div_iff₀ hδ).mpr hk1
      have h2 : x / δ ≤ (k : ℝ) + α := (div_le_iff₀ hδ).mpr hk2
      have hfl : ⌊x / δ⌋ = k := Int.floor_eq_iff.mpr ⟨h1, by linarith⟩
      rw [← Int.self_sub_floor, hfl]
      linarith
    · exact (Int.fract_lt_one _).le.trans hαge

private lemma periodicGridSet_vadd_int_mul {δ α : ℝ} (hδ : 0 < δ) (k : ℤ) :
    ((k : ℝ) * δ) +ᵥ periodicGridSet δ α = periodicGridSet δ α := by
  ext y
  simp only [mem_vadd_set, vadd_eq_add, mem_periodicGridSet_iff]
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hdiv : ((k : ℝ) * δ + z) / δ = (k : ℝ) + z / δ := by
      rw [add_div, mul_div_cancel_right₀ _ hδ.ne']
    rw [hdiv, Int.fract_intCast_add]
    exact hz
  · intro hy
    refine ⟨y - (k : ℝ) * δ, ?_, by ring⟩
    have hdiv : (y - (k : ℝ) * δ) / δ = y / δ - (k : ℝ) := by
      rw [sub_div, mul_div_cancel_right₀ _ hδ.ne']
    rw [hdiv, Int.fract_sub_intCast]
    exact hy

private lemma volume_real_periodicGridSet_inter_Icc_zero {δ α : ℝ} (hδ : 0 < δ)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    volume.real (periodicGridSet δ α ∩ Icc 0 δ) = α * δ := by
  rcases eq_or_lt_of_le hα1 with rfl | hαlt
  · rw [periodicGridSet_one, univ_inter, Real.volume_real_Icc_of_le hδ.le]
    ring
  · have hco : periodicGridSet δ α ∩ Ico 0 δ = Icc 0 (α * δ) := by
      ext x
      simp only [mem_inter_iff, mem_periodicGridSet_iff, mem_Ico, mem_Icc]
      constructor
      · rintro ⟨⟨_, hfr⟩, hx0, hxδ⟩
        have hfr_eq : Int.fract (x / δ) = x / δ :=
          Int.fract_eq_self.mpr ⟨div_nonneg hx0 hδ.le, (div_lt_one hδ).mpr hxδ⟩
        rw [hfr_eq, div_le_iff₀ hδ] at hfr
        exact ⟨hx0, hfr⟩
      · rintro ⟨hx0, hxα⟩
        have hxδ : x < δ := hxα.trans_lt (by nlinarith)
        have hfr_eq : Int.fract (x / δ) = x / δ :=
          Int.fract_eq_self.mpr ⟨div_nonneg hx0 hδ.le, (div_lt_one hδ).mpr hxδ⟩
        rw [hfr_eq]
        exact ⟨⟨div_nonneg hx0 hδ.le, (div_le_iff₀ hδ).mpr hxα⟩, hx0, hxδ⟩
    rw [measureReal_def, ← volume_inter_Ico_eq_Icc, hco, ← measureReal_def,
      Real.volume_real_Icc_of_le (mul_nonneg hα0 hδ.le), sub_zero]

private lemma volume_real_periodicGridSet_inter_period {δ α : ℝ} (hδ : 0 < δ)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (x : ℝ) :
    volume.real (periodicGridSet δ α ∩ Icc x (x + δ)) = α * δ := by
  let E := periodicGridSet δ α
  let k : ℤ := ⌊x / δ⌋
  let y : ℝ := x - (k : ℝ) * δ
  have hy0 : 0 ≤ y := by
    dsimp only [y, k]
    have := (le_div_iff₀ hδ).mp (Int.floor_le (x / δ))
    linarith
  have hyδ : y ≤ δ := by
    dsimp only [y, k]
    have := (div_lt_iff₀ hδ).mp (Int.lt_floor_add_one (x / δ))
    linarith
  have hshift1 : E ∩ Icc x (x + δ) = ((k : ℝ) * δ) +ᵥ (E ∩ Icc y (y + δ)) := by
    ext z
    simp only [mem_inter_iff, mem_vadd_set, vadd_eq_add, mem_Icc]
    constructor
    · rintro ⟨hzE, hzx, hzxδ⟩
      refine ⟨z - (k : ℝ) * δ, ⟨?_, by dsimp only [y]; linarith, by dsimp only [y]; linarith⟩,
        by ring⟩
      have hper := periodicGridSet_vadd_int_mul (α := α) hδ (-k)
      dsimp only [E] at hzE ⊢
      rw [← hper]
      exact ⟨z, hzE, by simp only [vadd_eq_add]; push_cast; ring⟩
    · rintro ⟨w, ⟨hwE, hwy, hwyδ⟩, rfl⟩
      refine ⟨?_, by dsimp only [y] at hwy; linarith, by dsimp only [y] at hwyδ; linarith⟩
      have hper := periodicGridSet_vadd_int_mul (α := α) hδ k
      dsimp only [E] at hwE ⊢
      rw [← hper]
      exact ⟨w, hwE, rfl⟩
  have hshift2 : E ∩ Icc δ (y + δ) = ((1 : ℤ) * δ) +ᵥ (E ∩ Icc 0 y) := by
    ext z
    simp only [Int.cast_one, one_mul, mem_inter_iff, mem_vadd_set, vadd_eq_add, mem_Icc]
    constructor
    · rintro ⟨hzE, hzδ, hzyδ⟩
      refine ⟨z - δ, ⟨?_, by linarith, by linarith⟩, by ring⟩
      have hper := periodicGridSet_vadd_int_mul (α := α) hδ (-1)
      dsimp only [E] at hzE ⊢
      rw [← hper]
      exact ⟨z, hzE, by simp only [vadd_eq_add]; push_cast; ring⟩
    · rintro ⟨w, ⟨hwE, hw0, hwy⟩, rfl⟩
      refine ⟨?_, by linarith, by linarith⟩
      have hper := periodicGridSet_vadd_int_mul (α := α) hδ 1
      dsimp only [E] at hwE ⊢
      rw [← hper]
      exact ⟨w, hwE, by simp only [vadd_eq_add]; push_cast; ring⟩
  have hv1 : volume.real (E ∩ Icc x (x + δ)) = volume.real (E ∩ Icc y (y + δ)) := by
    rw [hshift1, measureReal_def, measure_vadd, ← measureReal_def]
  have hv2 : volume.real (E ∩ Icc δ (y + δ)) = volume.real (E ∩ Icc 0 y) := by
    rw [hshift2, measureReal_def, measure_vadd, ← measureReal_def]
  rw [hv1, volume_real_inter_Icc_add E hyδ (by linarith : δ ≤ y + δ), hv2, add_comm,
    ← volume_real_inter_Icc_add E hy0 hyδ]
  exact volume_real_periodicGridSet_inter_Icc_zero hδ hα0 hα1

private lemma volume_real_periodicGridSet_inter_nat_mul {δ α : ℝ} (hδ : 0 < δ)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (x : ℝ) (m : ℕ) :
    volume.real (periodicGridSet δ α ∩ Icc x (x + (m : ℝ) * δ)) = (m : ℝ) * (α * δ) := by
  induction m with
  | zero =>
    simp [volume_real_inter_singleton]
  | succ m ih =>
    have h1 : x ≤ x + (m : ℝ) * δ := by
      have : 0 ≤ (m : ℝ) * δ := mul_nonneg (Nat.cast_nonneg m) hδ.le
      linarith
    have h2 : x + (m : ℝ) * δ ≤ x + ((m + 1 : ℕ) : ℝ) * δ := by
      push_cast
      linarith
    rw [volume_real_inter_Icc_add _ h1 h2, ih]
    have heq : x + ((m + 1 : ℕ) : ℝ) * δ = (x + (m : ℝ) * δ) + δ := by
      push_cast
      ring
    rw [heq, volume_real_periodicGridSet_inter_period hδ hα0 hα1]
    push_cast
    ring

/-- Measure bounds $\alpha(b - a) - \alpha\delta \le |[a, b] \cap E_{\delta, \alpha}| \le
\alpha(b - a) + \alpha\delta$ for the intersection of `[a, b]` with `periodicGridSet δ α`. -/
theorem volume_real_inter_periodicGridSet_bounds {δ α a b : ℝ} (hδ : 0 < δ) (hα0 : 0 < α)
    (hα1 : α ≤ 1) (hab : a ≤ b) :
    α * (b - a) - α * δ ≤ volume.real (Icc a b ∩ periodicGridSet δ α) ∧
      volume.real (Icc a b ∩ periodicGridSet δ α) ≤ α * (b - a) + α * δ := by
  rw [inter_comm]
  let m : ℕ := Nat.floor ((b - a) / δ)
  let s : ℝ := (m : ℝ) * δ
  let t : ℝ := ((m + 1 : ℕ) : ℝ) * δ
  have hm_le : (m : ℝ) ≤ (b - a) / δ := Nat.floor_le (div_nonneg (sub_nonneg.mpr hab) hδ.le)
  have hm_lt : (b - a) / δ < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hs_le : s ≤ b - a := by
    dsimp only [s]
    exact (le_div_iff₀ hδ).mp hm_le
  have ht_gt : b - a < t := by
    dsimp only [t]
    push_cast
    exact (div_lt_iff₀ hδ).mp hm_lt
  have hts : t - s = δ := by
    dsimp only [s, t]
    push_cast
    ring
  have hsub1 : periodicGridSet δ α ∩ Icc a (a + s) ⊆ periodicGridSet δ α ∩ Icc a b :=
    inter_subset_inter_right _ (Icc_subset_Icc_right (by linarith))
  have hsub2 : periodicGridSet δ α ∩ Icc a b ⊆ periodicGridSet δ α ∩ Icc a (a + t) :=
    inter_subset_inter_right _ (Icc_subset_Icc_right (by linarith))
  have hfin1 : volume (periodicGridSet δ α ∩ Icc a b) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp : volume (Icc a b) ≠ ⊤) (measure_mono inter_subset_right)
  have hfin2 : volume (periodicGridSet δ α ∩ Icc a (a + t)) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp : volume (Icc a (a + t)) ≠ ⊤) (measure_mono inter_subset_right)
  have hle1 := measureReal_mono hsub1 hfin1
  have hle2 := measureReal_mono hsub2 hfin2
  rw [volume_real_periodicGridSet_inter_nat_mul hδ hα0.le hα1 a m] at hle1
  rw [volume_real_periodicGridSet_inter_nat_mul hδ hα0.le hα1 a (m + 1)] at hle2
  have hs_mul : (m : ℝ) * (α * δ) = α * s := by dsimp only [s]; ring
  have ht_mul : ((m + 1 : ℕ) : ℝ) * (α * δ) = α * t := by dsimp only [t]; ring
  rw [hs_mul] at hle1
  rw [ht_mul] at hle2
  constructor
  · have hαdiff : α * ((b - a) - δ) ≤ α * s :=
      mul_le_mul_of_nonneg_left (by linarith) hα0.le
    linarith
  · have hαdiff : α * t ≤ α * ((b - a) + δ) :=
      mul_le_mul_of_nonneg_left (by linarith) hα0.le
    linarith

/-- Universal interval form of Lemma `reduce d`: for `δ > 0`, `0 < α ≤ 1`, and any bounded
interval `I : Set ℝ` (`I.OrdConnected ∧ Bornology.IsBounded I`),
`α * |I| - α * δ ≤ |I ∩ E_{δ, α}| ≤ α * |I| + α * δ`. -/
theorem volume_real_inter_periodicGridSet_bounds_of_ordConnected {δ α : ℝ} (hδ : 0 < δ)
    (hα0 : 0 < α) (hα1 : α ≤ 1) {I : Set ℝ} (hI : I.OrdConnected)
    (hIb : Bornology.IsBounded I) :
    α * volume.real I - α * δ ≤ volume.real (I ∩ periodicGridSet δ α) ∧
      volume.real (I ∩ periodicGridSet δ α) ≤ α * volume.real I + α * δ := by
  rcases I.eq_empty_or_nonempty with rfl | hIne
  · have hpos : 0 ≤ α * δ := mul_nonneg hα0.le hδ.le
    simp only [measureReal_empty, empty_inter, mul_zero, zero_sub, zero_add]
    exact ⟨neg_nonpos.mpr hpos, hpos⟩
  · let a : ℝ := sInf I
    let b : ℝ := sSup I
    have hab : a ≤ b :=
      (csInf_le hIb.bddBelow hIne.some_mem).trans (le_csSup hIb.bddAbove hIne.some_mem)
    have hIoo : Ioo a b ⊆ I := by
      intro x ⟨hax, hxb⟩
      obtain ⟨y, hy, hyx⟩ := exists_lt_of_csInf_lt hIne hax
      obtain ⟨z, hz, hxz⟩ := exists_lt_of_lt_csSup hIne hxb
      exact hI.out hy hz ⟨hyx.le, hxz.le⟩
    have hIcc : I ⊆ Icc a b :=
      fun x hx ↦ ⟨csInf_le hIb.bddBelow hx, le_csSup hIb.bddAbove hx⟩
    have hvol_eq : ∀ S : Set ℝ, volume.real (S ∩ I) = volume.real (S ∩ Icc a b) := by
      intro S
      have h1 : volume (S ∩ I) ≤ volume (S ∩ Icc a b) :=
        measure_mono (inter_subset_inter_right S hIcc)
      have hcov : S ∩ Icc a b ⊆ (S ∩ I) ∪ ({a} ∪ {b}) := by
        rintro x ⟨hxS, hax, hxb⟩
        rcases eq_or_lt_of_le hax with rfl | hax'
        · exact Or.inr (Or.inl rfl)
        · rcases eq_or_lt_of_le hxb with rfl | hxb'
          · exact Or.inr (Or.inr rfl)
          · exact Or.inl ⟨hxS, hIoo ⟨hax', hxb'⟩⟩
      have hnull : volume ({a} ∪ {b} : Set ℝ) = 0 :=
        measure_union_null (measure_singleton a) (measure_singleton b)
      have h2 : volume (S ∩ Icc a b) ≤ volume (S ∩ I) := by
        calc
          volume (S ∩ Icc a b) ≤ volume ((S ∩ I) ∪ ({a} ∪ {b})) := measure_mono hcov
          _ ≤ volume (S ∩ I) + volume ({a} ∪ {b} : Set ℝ) := measure_union_le _ _
          _ = volume (S ∩ I) := by rw [hnull, add_zero]
      simp only [measureReal_def, le_antisymm h1 h2]
    have hIvol : volume.real I = b - a := by
      have h := hvol_eq univ
      rw [univ_inter, univ_inter, Real.volume_real_Icc_of_le hab] at h
      exact h
    have hIEvol : volume.real (I ∩ periodicGridSet δ α) =
        volume.real (Icc a b ∩ periodicGridSet δ α) := by
      rw [inter_comm, hvol_eq (periodicGridSet δ α), inter_comm]
    rw [hIvol, hIEvol]
    exact volume_real_inter_periodicGridSet_bounds hδ hα0 hα1 hab

private lemma isFiniteClosedIntervalUnion_biUnion {ι : Type*} (S : Finset ι)
    (f : ι → Set ℝ) (hf : ∀ i ∈ S, IsFiniteClosedIntervalUnion (f i)) :
    IsFiniteClosedIntervalUnion (⋃ i ∈ S, f i) := by
  classical
  induction S using Finset.induction with
  | empty =>
    simpa using isFiniteClosedIntervalUnion_empty
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    exact (hf a (Finset.mem_insert_self a s)).union
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Intersecting a finite union of closed intervals with `periodicGridSet δ α` (`δ > 0`) yields a
finite union of closed intervals. -/
theorem isFiniteClosedIntervalUnion_inter_periodicGridSet {A : Set ℝ}
    (hA : IsFiniteClosedIntervalUnion A) {δ α : ℝ} (hδ : 0 < δ) :
    IsFiniteClosedIntervalUnion (A ∩ periodicGridSet δ α) := by
  rw [isFiniteClosedIntervalUnion_iff] at hA
  obtain ⟨S, _, rfl⟩ := hA
  have hdist : (⋃ p ∈ S, Icc p.1 p.2) ∩ periodicGridSet δ α =
      ⋃ p ∈ S, (Icc p.1 p.2 ∩ periodicGridSet δ α) := by
    ext x
    simp only [mem_inter_iff, mem_iUnion₂]
    exact ⟨fun ⟨⟨p, hp, hx1⟩, hx2⟩ ↦ ⟨p, hp, hx1, hx2⟩,
      fun ⟨p, hp, hx1, hx2⟩ ↦ ⟨⟨p, hp, hx1⟩, hx2⟩⟩
  rw [hdist]
  refine isFiniteClosedIntervalUnion_biUnion S _ fun p _ ↦ ?_
  let K : Finset ℤ := Finset.Icc ⌈p.1 / δ - α⌉ ⌊p.2 / δ⌋
  have heq : Icc p.1 p.2 ∩ periodicGridSet δ α =
      ⋃ k ∈ K, Icc (max p.1 ((k : ℝ) * δ)) (min p.2 (((k : ℝ) + α) * δ)) := by
    rw [periodicGridSet_eq_iUnion_Icc hδ]
    ext x
    simp only [mem_inter_iff, mem_iUnion, mem_Icc, K, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hxp1, hxp2⟩, k, hkx1, hkx2⟩
      have hk_hi : k ≤ ⌊p.2 / δ⌋ :=
        Int.le_floor.mpr ((le_div_iff₀ hδ).mpr (hkx1.trans hxp2))
      have hk_lo : ⌈p.1 / δ - α⌉ ≤ k := by
        refine Int.ceil_le.mpr ?_
        have := (div_le_iff₀ hδ).mpr (hxp1.trans hkx2)
        linarith
      exact ⟨k, ⟨hk_lo, hk_hi⟩, max_le hxp1 hkx1, le_min hxp2 hkx2⟩
    · rintro ⟨k, _, hmax, hmin⟩
      exact ⟨⟨(le_max_left _ _).trans hmax, hmin.trans (min_le_left _ _)⟩,
        k, (le_max_right _ _).trans hmax, hmin.trans (min_le_right _ _)⟩
  rw [heq]
  exact isFiniteClosedIntervalUnion_biUnion K _ fun _ _ ↦ isFiniteClosedIntervalUnion_Icc _ _

/-- For a compact set `A ⊆ ℝ` and `δ > 0`, the map `α ↦ posDiscrepancy (A ∩ periodicGridSet δ α)`
is globally Lipschitz. -/
theorem exists_lipschitzWith_posDiscrepancy_inter_periodicGridSet {A : Set ℝ} (hAc : IsCompact A)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ≥0, LipschitzWith K (fun α : ℝ ↦ posDiscrepancy (A ∩ periodicGridSet δ α)) := by
  obtain ⟨R, hAR⟩ := hAc.isBounded.subset_closedBall (0 : ℝ)
  have hAR_Icc : A ⊆ Icc (-R) R := by
    intro x hx
    have hx' := hAR hx
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hx'
    exact hx'
  let P : Finset ℤ := Finset.Icc ⌊(-R) / δ⌋ ⌊R / δ⌋
  let L : ℝ := 2 * (P.card : ℝ) * δ
  have hAfin : volume A ≠ ⊤ := hAc.measure_lt_top.ne
  refine ⟨Real.toNNReal L, LipschitzWith.of_le_add_mul' L fun α₂ α₁ ↦ ?_⟩
  have hA₂fin : volume (A ∩ periodicGridSet δ α₂) ≠ ⊤ :=
    ne_top_of_le_ne_top hAfin (measure_mono inter_subset_left)
  rcases le_total α₂ α₁ with hle | hle
  · have hsub : A ∩ periodicGridSet δ α₂ ⊆ A ∩ periodicGridSet δ α₁ :=
      fun x ⟨hxA, h0, hfr⟩ ↦ ⟨hxA, h0, hfr.trans hle⟩
    have hA₁fin : volume (A ∩ periodicGridSet δ α₁) ≠ ⊤ :=
      ne_top_of_le_ne_top hAfin (measure_mono inter_subset_left)
    have hmono := posDiscrepancy_mono hsub hA₁fin
    have hnonneg : 0 ≤ L * dist α₂ α₁ := by
      dsimp only [L]
      exact mul_nonneg (by positivity) dist_nonneg
    linarith
  · have hsub : A ∩ periodicGridSet δ α₁ ⊆ A ∩ periodicGridSet δ α₂ :=
      fun x ⟨hxA, h0, hfr⟩ ↦ ⟨hxA, h0, hfr.trans hle⟩
    have hcov : (A ∩ periodicGridSet δ α₂) \ (A ∩ periodicGridSet δ α₁) ⊆
        ⋃ k ∈ P, Icc (((k : ℝ) + α₁) * δ) (((k : ℝ) + α₂) * δ) := by
      intro x ⟨⟨hxA, h0, hfr₂⟩, hnot₁⟩
      have hxR := hAR_Icc hxA
      let k : ℤ := ⌊x / δ⌋
      have hkP : k ∈ P := Finset.mem_Icc.mpr
        ⟨Int.floor_mono (div_le_div_of_nonneg_right hxR.1 hδ.le),
          Int.floor_mono (div_le_div_of_nonneg_right hxR.2 hδ.le)⟩
      have hgt₁ : α₁ < Int.fract (x / δ) := by
        by_contra hle₁
        exact hnot₁ ⟨hxA, h0, not_lt.mp hle₁⟩
      have hfr_eq : (k : ℝ) + Int.fract (x / δ) = x / δ := Int.floor_add_fract (x / δ)
      have hx_lo : ((k : ℝ) + α₁) * δ ≤ x :=
        (le_div_iff₀ hδ).mp (by linarith)
      have hx_hi : x ≤ ((k : ℝ) + α₂) * δ :=
        (div_le_iff₀ hδ).mp (by linarith)
      exact mem_iUnion₂.mpr ⟨k, hkP, hx_lo, hx_hi⟩
    have huni_fin : volume (⋃ k ∈ P, Icc (((k : ℝ) + α₁) * δ) (((k : ℝ) + α₂) * δ)) ≠ ⊤ := by
      refine ne_of_lt ?_
      refine (measure_biUnion_finset_le P _).trans_lt ?_
      exact ENNReal.sum_lt_top.mpr fun _ _ ↦ by simp
    have hsdiff_le : volume.real ((A ∩ periodicGridSet δ α₂) \ (A ∩ periodicGridSet δ α₁)) ≤
        (P.card : ℝ) * δ * (α₂ - α₁) := by
      calc
        volume.real ((A ∩ periodicGridSet δ α₂) \ (A ∩ periodicGridSet δ α₁)) ≤
            volume.real (⋃ k ∈ P, Icc (((k : ℝ) + α₁) * δ) (((k : ℝ) + α₂) * δ)) :=
          measureReal_mono hcov huni_fin
        _ ≤ ∑ k ∈ P, volume.real (Icc (((k : ℝ) + α₁) * δ) (((k : ℝ) + α₂) * δ)) :=
          measureReal_biUnion_finset_le P _
        _ = ∑ _k ∈ P, (α₂ - α₁) * δ := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Real.volume_real_Icc_of_le (by nlinarith)]
          ring
        _ = (P.card : ℝ) * δ * (α₂ - α₁) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
    have hpert := posDiscrepancy_le_add_two_mul_sdiff hsub hA₂fin
    have hdist : dist α₂ α₁ = α₂ - α₁ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle)]
    rw [hdist]
    dsimp only [L]
    linarith

/-- For a compact set `A ⊆ ℝ` and `δ > 0`, `α ↦ posDiscrepancy (A ∩ periodicGridSet δ α)` is
Lipschitz on `(0, 1]`. -/
theorem exists_lipschitzOnWith_posDiscrepancy_inter_periodicGridSet {A : Set ℝ}
    (hAc : IsCompact A) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fun α : ℝ ↦ posDiscrepancy (A ∩ periodicGridSet δ α))
      (Ioc 0 1) := by
  obtain ⟨K, hK⟩ := exists_lipschitzWith_posDiscrepancy_inter_periodicGridSet hAc hδ
  exact ⟨K, hK.lipschitzOnWith⟩

/-- Continuity of `α ↦ posDiscrepancy (A ∩ periodicGridSet δ α)` for a compact set `A ⊆ ℝ` and
`δ > 0`. -/
theorem continuous_posDiscrepancy_inter_periodicGridSet {A : Set ℝ} (hAc : IsCompact A)
    {δ : ℝ} (hδ : 0 < δ) :
    Continuous (fun α : ℝ ↦ posDiscrepancy (A ∩ periodicGridSet δ α)) := by
  obtain ⟨_, hK⟩ := exists_lipschitzWith_posDiscrepancy_inter_periodicGridSet hAc hδ
  exact hK.continuous

private lemma exists_pairwiseDisjoint_closedIntervals_of_card :
    ∀ (m : ℕ) (S : Finset (ℝ × ℝ)), S.card ≤ m → (∀ p ∈ S, p.1 ≤ p.2) →
      ∃ T : Finset (ℝ × ℝ), (∀ p ∈ T, p.1 ≤ p.2) ∧
        (T : Set (ℝ × ℝ)).PairwiseDisjoint (fun p ↦ Icc p.1 p.2) ∧
        (⋃ p ∈ T, Icc p.1 p.2) = (⋃ p ∈ S, Icc p.1 p.2) := by
  classical
  intro m
  induction m with
  | zero =>
    intro S hcard _
    have hSem : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    subst hSem
    exact ⟨∅, by simp, by simp, rfl⟩
  | succ m ih =>
    intro S hcard hS
    by_cases hpd : (S : Set (ℝ × ℝ)).PairwiseDisjoint (fun p ↦ Icc p.1 p.2)
    · exact ⟨S, hS, hpd, rfl⟩
    · simp only [Set.PairwiseDisjoint, Set.Pairwise, Finset.mem_coe, not_forall] at hpd
      obtain ⟨p, hpS, q, hqS, hpq, hnot_disj⟩ := hpd
      obtain ⟨z, hzp, hzq⟩ := Set.not_disjoint_iff.mp hnot_disj
      let q_merged : ℝ × ℝ := (min p.1 q.1, max p.2 q.2)
      let S' : Finset (ℝ × ℝ) := insert q_merged ((S.erase p).erase q)
      have hq_mem_er : q ∈ S.erase p := Finset.mem_erase.mpr ⟨hpq.symm, hqS⟩
      have hcard_er1 : (S.erase p).card = S.card - 1 := Finset.card_erase_of_mem hpS
      have hcard_er2 : ((S.erase p).erase q).card = (S.erase p).card - 1 :=
        Finset.card_erase_of_mem hq_mem_er
      have hS_ge2 : 2 ≤ S.card := Finset.one_lt_card_iff.mpr ⟨p, q, hpS, hqS, hpq⟩
      have hcard' : S'.card ≤ m := by
        have hins := Finset.card_insert_le q_merged ((S.erase p).erase q)
        dsimp only [S']
        omega
      have hS' : ∀ r ∈ S', r.1 ≤ r.2 := by
        intro r hr
        rcases Finset.mem_insert.mp hr with rfl | hr_er
        · exact (min_le_left _ _).trans ((hS p hpS).trans (le_max_left _ _))
        · exact hS r (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr_er))
      have hmerge_eq : Icc p.1 p.2 ∪ Icc q.1 q.2 = Icc q_merged.1 q_merged.2 := by
        ext x
        simp only [mem_union, mem_Icc, q_merged]
        constructor
        · rintro (⟨hx1, hx2⟩ | ⟨hx1, hx2⟩)
          · exact ⟨(min_le_left _ _).trans hx1, hx2.trans (le_max_left _ _)⟩
          · exact ⟨(min_le_right _ _).trans hx1, hx2.trans (le_max_right _ _)⟩
        · rintro ⟨hx1, hx2⟩
          rcases le_total x z with hxz | hzx
          · rcases min_cases p.1 q.1 with ⟨hmin, _⟩ | ⟨hmin, _⟩
            · exact Or.inl ⟨hmin ▸ hx1, hxz.trans hzp.2⟩
            · exact Or.inr ⟨hmin ▸ hx1, hxz.trans hzq.2⟩
          · rcases max_cases p.2 q.2 with ⟨hmax, _⟩ | ⟨hmax, _⟩
            · exact Or.inl ⟨hzp.1.trans hzx, hmax ▸ hx2⟩
            · exact Or.inr ⟨hzq.1.trans hzx, hmax ▸ hx2⟩
      have huni_eq : (⋃ r ∈ S', Icc r.1 r.2) = (⋃ r ∈ S, Icc r.1 r.2) := by
        ext x
        simp only [mem_iUnion, S', Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨r, rfl | ⟨_, hrp, hrS⟩, hxr⟩
          · rcases (hmerge_eq ▸ hxr : x ∈ Icc p.1 p.2 ∪ Icc q.1 q.2) with hxp | hxq
            · exact ⟨p, hpS, hxp⟩
            · exact ⟨q, hqS, hxq⟩
          · exact ⟨r, hrS, hxr⟩
        · rintro ⟨r, hrS, hxr⟩
          by_cases hrp : r = p
          · subst hrp
            exact ⟨q_merged, Or.inl rfl, hmerge_eq ▸ Or.inl hxr⟩
          · by_cases hrq : r = q
            · subst hrq
              exact ⟨q_merged, Or.inl rfl, hmerge_eq ▸ Or.inr hxr⟩
            · exact ⟨r, Or.inr ⟨hrq, hrp, hrS⟩, hxr⟩
      obtain ⟨T, hT, hTpd, hTuni⟩ := ih S' hcard' hS'
      exact ⟨T, hT, hTpd, hTuni.trans huni_eq⟩

private lemma volume_real_inter_periodicGridSet_of_pairwiseDisjoint {T : Finset (ℝ × ℝ)}
    (hTpd : (T : Set (ℝ × ℝ)).PairwiseDisjoint (fun p ↦ Icc p.1 p.2))
    {δ α : ℝ} (hδ : 0 < δ) (hα0 : 0 < α) (hα1 : α ≤ 1) (a b : ℝ) :
    α * volume.real ((⋃ p ∈ T, Icc p.1 p.2) ∩ Icc a b) - (T.card : ℝ) * α * δ ≤
      volume.real (((⋃ p ∈ T, Icc p.1 p.2) ∩ periodicGridSet δ α) ∩ Icc a b) ∧
    volume.real (((⋃ p ∈ T, Icc p.1 p.2) ∩ periodicGridSet δ α) ∩ Icc a b) ≤
      α * volume.real ((⋃ p ∈ T, Icc p.1 p.2) ∩ Icc a b) + (T.card : ℝ) * α * δ := by
  classical
  let T' : Finset (ℝ × ℝ) := T.filter fun p ↦ max p.1 a ≤ min p.2 b
  have hcard_le : (T'.card : ℝ) ≤ (T.card : ℝ) := by
    exact_mod_cast Finset.card_filter_le T _
  have hEm : MeasurableSet (periodicGridSet δ α) := by
    rw [periodicGridSet_eq_iUnion_Icc hδ]
    exact MeasurableSet.iUnion fun _ ↦ measurableSet_Icc
  have hT'_sub : (T' : Set (ℝ × ℝ)) ⊆ (T : Set (ℝ × ℝ)) := by
    intro p hp
    exact Finset.mem_coe.mpr (Finset.mem_of_mem_filter p (Finset.mem_coe.mp hp))
  have hpd1 : (T' : Set (ℝ × ℝ)).PairwiseDisjoint (fun p ↦ Icc (max p.1 a) (min p.2 b)) := by
    intro p hp q hq hpq
    exact (hTpd (hT'_sub hp) (hT'_sub hq) hpq).mono
      (Icc_subset_Icc (le_max_left _ _) (min_le_left _ _))
      (Icc_subset_Icc (le_max_left _ _) (min_le_left _ _))
  have hpd2 : (T' : Set (ℝ × ℝ)).PairwiseDisjoint
      (fun p ↦ Icc (max p.1 a) (min p.2 b) ∩ periodicGridSet δ α) := by
    intro p hp q hq hpq
    exact (hpd1 hp hq hpq).mono inter_subset_left inter_subset_left
  have heq1 : (⋃ p ∈ T, Icc p.1 p.2) ∩ Icc a b =
      ⋃ p ∈ T', Icc (max p.1 a) (min p.2 b) := by
    ext x
    simp only [mem_inter_iff, mem_iUnion, mem_Icc, T', Finset.mem_filter]
    constructor
    · rintro ⟨⟨p, hpT, hxp1, hxp2⟩, hxa, hxb⟩
      exact ⟨p, ⟨hpT, (max_le hxp1 hxa).trans (le_min hxp2 hxb)⟩,
        max_le hxp1 hxa, le_min hxp2 hxb⟩
    · rintro ⟨p, ⟨hpT, _⟩, hx1, hx2⟩
      exact ⟨⟨p, hpT, (le_max_left _ _).trans hx1, hx2.trans (min_le_left _ _)⟩,
        (le_max_right _ _).trans hx1, hx2.trans (min_le_right _ _)⟩
  have heq2 : ((⋃ p ∈ T, Icc p.1 p.2) ∩ periodicGridSet δ α) ∩ Icc a b =
      ⋃ p ∈ T', (Icc (max p.1 a) (min p.2 b) ∩ periodicGridSet δ α) := by
    ext x
    simp only [mem_inter_iff, mem_iUnion, mem_Icc, T', Finset.mem_filter]
    constructor
    · rintro ⟨⟨⟨p, hpT, hxp1, hxp2⟩, hxE⟩, hxa, hxb⟩
      exact ⟨p, ⟨hpT, (max_le hxp1 hxa).trans (le_min hxp2 hxb)⟩,
        ⟨max_le hxp1 hxa, le_min hxp2 hxb⟩, hxE⟩
    · rintro ⟨p, ⟨hpT, _⟩, ⟨hx1, hx2⟩, hxE⟩
      exact ⟨⟨⟨p, hpT, (le_max_left _ _).trans hx1, hx2.trans (min_le_left _ _)⟩, hxE⟩,
        (le_max_right _ _).trans hx1, hx2.trans (min_le_right _ _)⟩
  have hvol1 : volume.real ((⋃ p ∈ T, Icc p.1 p.2) ∩ Icc a b) =
      ∑ p ∈ T', (min p.2 b - max p.1 a) := by
    rw [heq1, measureReal_biUnion_finset hpd1 (fun _ _ ↦ measurableSet_Icc)
      (fun _ _ ↦ by simp)]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    exact Real.volume_real_Icc_of_le (Finset.mem_filter.mp hp).2
  have hvol2 : volume.real (((⋃ p ∈ T, Icc p.1 p.2) ∩ periodicGridSet δ α) ∩ Icc a b) =
      ∑ p ∈ T', volume.real (Icc (max p.1 a) (min p.2 b) ∩ periodicGridSet δ α) := by
    rw [heq2]
    exact measureReal_biUnion_finset hpd2 (fun _ _ ↦ measurableSet_Icc.inter hEm)
      (fun _ _ ↦ ne_top_of_le_ne_top (by simp : volume (Icc _ _) ≠ ⊤)
        (measure_mono inter_subset_left))
  rw [hvol1, hvol2, Finset.mul_sum]
  have hsum_lo : ∑ p ∈ T', (α * (min p.2 b - max p.1 a) - α * δ) ≤
      ∑ p ∈ T', volume.real (Icc (max p.1 a) (min p.2 b) ∩ periodicGridSet δ α) :=
    Finset.sum_le_sum fun p hp ↦
      (volume_real_inter_periodicGridSet_bounds hδ hα0 hα1 (Finset.mem_filter.mp hp).2).1
  have hsum_hi : ∑ p ∈ T', volume.real (Icc (max p.1 a) (min p.2 b) ∩ periodicGridSet δ α) ≤
      ∑ p ∈ T', (α * (min p.2 b - max p.1 a) + α * δ) :=
    Finset.sum_le_sum fun p hp ↦
      (volume_real_inter_periodicGridSet_bounds hδ hα0 hα1 (Finset.mem_filter.mp hp).2).2
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum_lo
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum_hi
  have hcard_err : (T'.card : ℝ) * (α * δ) ≤ (T.card : ℝ) * α * δ := by
    have := mul_le_mul_of_nonneg_right hcard_le (mul_nonneg hα0.le hδ.le)
    linarith
  exact ⟨by linarith, by linarith⟩

/-- For a finite closed-interval union `A`, `0 < dB ≤ posDiscrepancy A`, and `0 < ε`, there exists
a finite closed-interval-union subset `A' ⊆ A` with `posDiscrepancy A' = dB` and
`(1 + dB / posDiscrepancy A) * |A| - ε ≤ 2 * |A'|`. -/
theorem exists_thinning_posDiscrepancy_eq {A : Set ℝ} (hA : IsFiniteClosedIntervalUnion A)
    {dB ε : ℝ} (hdB0 : 0 < dB) (hdB : dB ≤ posDiscrepancy A) (hε : 0 < ε) :
    ∃ A' : Set ℝ, A' ⊆ A ∧ IsFiniteClosedIntervalUnion A' ∧ A'.Nonempty ∧
      posDiscrepancy A' = dB ∧
      (1 + dB / posDiscrepancy A) * volume.real A - ε ≤ 2 * volume.real A' := by
  let dA : ℝ := posDiscrepancy A
  have hdB' : dB ≤ dA := hdB
  have hdA_pos : 0 < dA := hdB0.trans_le hdB'
  have hAne : A.Nonempty := by
    by_contra hem
    rw [not_nonempty_iff_eq_empty] at hem
    have : dA = 0 := by simp [dA, hem]
    linarith
  obtain ⟨S₀, hS₀, hAS₀⟩ := isFiniteClosedIntervalUnion_iff.mp hA
  obtain ⟨T, _, hTpd, hTuni⟩ :=
    exists_pairwiseDisjoint_closedIntervals_of_card S₀.card S₀ le_rfl hS₀
  have hAT : A = ⋃ p ∈ T, Icc p.1 p.2 := hAS₀.trans hTuni.symm
  have hTne : T.Nonempty := by
    by_contra hTem
    rw [Finset.not_nonempty_iff_eq_empty] at hTem
    rw [hTem] at hAT
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty] at hAT
    exact hAne.ne_empty hAT
  let n : ℝ := (T.card : ℝ)
  have hn_pos : 0 < n := by
    dsimp only [n]
    exact_mod_cast hTne.card_pos
  have hAvol_nonneg : 0 ≤ volume.real A := measureReal_nonneg
  have hfactor_pos : 0 < volume.real A / dA + 1 := by positivity
  let δ : ℝ := min (dB / (4 * n)) (ε / (4 * n * (volume.real A / dA + 1)))
  have hδ : 0 < δ := by
    dsimp only [δ]
    positivity
  have h2nδ_lt : 2 * n * δ < dB := by
    have hle : δ ≤ dB / (4 * n) := min_le_left _ _
    have hmul : 2 * n * δ ≤ 2 * n * (dB / (4 * n)) :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    have hsimp : 2 * n * (dB / (4 * n)) = dB / 2 := by
      field_simp [hn_pos.ne']
      ring
    linarith
  have h2nδ_eps : 2 * n * δ * (volume.real A / dA + 1) ≤ ε := by
    have hle : δ ≤ ε / (4 * n * (volume.real A / dA + 1)) := min_le_right _ _
    have hmul : 2 * n * δ * (volume.real A / dA + 1) ≤
        2 * n * (ε / (4 * n * (volume.real A / dA + 1))) * (volume.real A / dA + 1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by positivity)) hfactor_pos.le
    have hsimp : 2 * n * (ε / (4 * n * (volume.real A / dA + 1))) *
        (volume.real A / dA + 1) = ε / 2 := by
      field_simp [hn_pos.ne', hfactor_pos.ne']
      ring
    linarith
  let α₀ : ℝ := (1 + (dB - 2 * n * δ) / dA) / 2
  have hα₀_gt_half : 1 / 2 < α₀ := by
    dsimp only [α₀]
    have : 0 < (dB - 2 * n * δ) / dA := div_pos (by linarith) hdA_pos
    linarith
  have h2nδ_pos : 0 < 2 * n * δ := by positivity
  have hα₀_le_one : α₀ ≤ 1 := by
    dsimp only [α₀]
    have : (dB - 2 * n * δ) / dA ≤ 1 := (div_le_one hdA_pos).mpr (by linarith)
    linarith
  have hα₀_pos : 0 < α₀ := by linarith
  have hf_lo : posDiscrepancy (A ∩ periodicGridSet δ α₀) ≤ dB := by
    have hfin : volume (A ∩ periodicGridSet δ α₀) ≠ ⊤ :=
      ne_top_of_le_ne_top hA.volume_ne_top (measure_mono inter_subset_left)
    rw [posDiscrepancy_le_iff hfin]
    intro a b hab
    have hbnd := (volume_real_inter_periodicGridSet_of_pairwiseDisjoint hTpd hδ hα₀_pos
      hα₀_le_one a b).2
    rw [← hAT] at hbnd
    have hId_eq : 2 * α₀ * volume.real (A ∩ Icc a b) - (b - a) =
        (2 - 2 * α₀) * (volume.real (A ∩ Icc a b) - (b - a)) +
          (2 * α₀ - 1) * intervalDiscrepancy A a b := by
      rw [intervalDiscrepancy_def]
      ring
    have hterm1 : (2 - 2 * α₀) * (volume.real (A ∩ Icc a b) - (b - a)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith)
        (sub_nonpos.mpr (volume_real_inter_Icc_le A hab))
    have hterm2 : (2 * α₀ - 1) * intervalDiscrepancy A a b ≤ (2 * α₀ - 1) * dA :=
      mul_le_mul_of_nonneg_left
        (intervalDiscrepancy_le_posDiscrepancy hA.volume_ne_top hab) (by linarith)
    have hα₀_dA : (2 * α₀ - 1) * dA = dB - 2 * n * δ := by
      dsimp only [α₀]
      field_simp [hdA_pos.ne']
      ring
    have hterm3 : 2 * ((T.card : ℝ) * α₀ * δ) ≤ 2 * n * δ := by
      change 2 * (n * α₀ * δ) ≤ 2 * n * δ
      have : n * α₀ * δ ≤ n * 1 * δ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hα₀_le_one hn_pos.le) hδ.le
      linarith
    rw [intervalDiscrepancy_def]
    linarith
  have hf_hi : dB ≤ posDiscrepancy (A ∩ periodicGridSet δ 1) := by
    rw [periodicGridSet_one, inter_univ]
    exact hdB
  let f : ℝ → ℝ := fun α ↦ posDiscrepancy (A ∩ periodicGridSet δ α)
  have hcont : ContinuousOn f (Icc α₀ 1) :=
    (continuous_posDiscrepancy_inter_periodicGridSet hA.isCompact hδ).continuousOn
  have hmem_f : dB ∈ Icc (f α₀) (f 1) := ⟨hf_lo, hf_hi⟩
  obtain ⟨α, hαI, hα_eq⟩ := intermediate_value_Icc hα₀_le_one hcont hmem_f
  let A' : Set ℝ := A ∩ periodicGridSet δ α
  have hA'ne : A'.Nonempty := by
    by_contra hem
    rw [not_nonempty_iff_eq_empty] at hem
    have h0 : posDiscrepancy A' = 0 := by simp [A', hem]
    have hα_eq' : posDiscrepancy A' = dB := hα_eq
    linarith
  have hα_pos : 0 < α := hα₀_pos.trans_le hαI.1
  let m : ℝ := sInf A
  let M : ℝ := sSup A
  have hA_sub_mM : A ⊆ Icc m M := fun x hx ↦
    ⟨csInf_le hA.isCompact.bddBelow hx, le_csSup hA.isCompact.bddAbove hx⟩
  have hvol_lo := (volume_real_inter_periodicGridSet_of_pairwiseDisjoint hTpd hδ hα_pos
    hαI.2 m M).1
  rw [← hAT, inter_eq_left.mpr hA_sub_mM,
    inter_eq_left.mpr (inter_subset_left.trans hA_sub_mM)] at hvol_lo
  have hA'_vol : 2 * α₀ * volume.real A - 2 * n * δ ≤ 2 * volume.real A' := by
    have h1 : α₀ * volume.real A ≤ α * volume.real A :=
      mul_le_mul_of_nonneg_right hαI.1 hAvol_nonneg
    have h2 : (T.card : ℝ) * α * δ ≤ n * δ := by
      change n * α * δ ≤ n * δ
      have : n * α * δ ≤ n * 1 * δ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hαI.2 hn_pos.le) hδ.le
      linarith
    dsimp only [A']
    linarith
  have h2α₀_eq : 2 * α₀ * volume.real A - 2 * n * δ =
      (1 + dB / dA) * volume.real A - 2 * n * δ * (volume.real A / dA + 1) := by
    dsimp only [α₀]
    field_simp [hdA_pos.ne']
    ring
  refine ⟨A', inter_subset_left, isFiniteClosedIntervalUnion_inter_periodicGridSet hA hδ,
    hA'ne, hα_eq, ?_⟩
  dsimp only [dA] at h2α₀_eq h2nδ_eps
  linarith

/-! ### Integer-translate amplification bounds -/

/-- The $n$-fold integer-translate amplification $A_n = \bigcup_{j=0}^{n-1} (j + A)$ of
`A : Set ℝ`. -/
def amplifiedSet (A : Set ℝ) (n : ℕ) : Set ℝ :=
  ⋃ j ∈ Finset.range n, ((j : ℝ) +ᵥ A)

lemma amplifiedSet_def (A : Set ℝ) (n : ℕ) :
    amplifiedSet A n = ⋃ j ∈ Finset.range n, ((j : ℝ) +ᵥ A) := by
  rfl

@[simp, grind =]
lemma mem_amplifiedSet_iff {A : Set ℝ} {n : ℕ} {x : ℝ} :
    x ∈ amplifiedSet A n ↔ ∃ j < n, x - (j : ℝ) ∈ A := by
  rw [amplifiedSet_def]
  simp only [mem_iUnion, Finset.mem_range, mem_vadd_set, vadd_eq_add]
  exact ⟨fun ⟨j, hj, a, ha, hja⟩ ↦ ⟨j, hj, by rwa [← hja, add_sub_cancel_left]⟩,
    fun ⟨j, hj, hx⟩ ↦ ⟨j, hj, x - (j : ℝ), hx, by ring⟩⟩

/-- Pointwise sumset representation `A_n = A + {0, 1, ..., n - 1}`. -/
lemma amplifiedSet_eq_add_image_range (A : Set ℝ) (n : ℕ) :
    amplifiedSet A n = A + ((Finset.range n).image (Nat.cast : ℕ → ℝ) : Set ℝ) := by
  ext x
  rw [mem_amplifiedSet_iff, Set.mem_add]
  simp only [Finset.coe_image, mem_image, Finset.mem_coe, Finset.mem_range]
  constructor
  · rintro ⟨j, hj, hx⟩
    exact ⟨x - (j : ℝ), hx, (j : ℝ), ⟨j, hj, rfl⟩, sub_add_cancel x (j : ℝ)⟩
  · rintro ⟨a, ha, _, ⟨j, hj, rfl⟩, rfl⟩
    exact ⟨j, hj, by simpa using ha⟩

/-- Compactness of `amplifiedSet A n` for compact `A`. -/
lemma isCompact_amplifiedSet {A : Set ℝ} (hAc : IsCompact A) (n : ℕ) :
    IsCompact (amplifiedSet A n) := by
  rw [amplifiedSet_def]
  exact (Finset.range n).finite_toSet.isCompact_biUnion fun j _ ↦ hAc.vadd (j : ℝ)

/-- Measure identity `|A_n| = n * |A|` when `A ⊆ [0, 1]` is compact. -/
theorem volume_real_amplifiedSet {A : Set ℝ} (hAc : IsCompact A) (hAsub : A ⊆ Icc 0 1) (n : ℕ) :
    volume.real (amplifiedSet A n) = (n : ℝ) * volume.real A := by
  have hd : Set.Pairwise (Finset.range n : Set ℕ)
      (Function.onFun (AEDisjoint volume) fun j : ℕ ↦ (j : ℝ) +ᵥ A) := by
    intro i _ j _ hij
    have hnull : ∀ a b : ℕ, a < b → AEDisjoint volume ((a : ℝ) +ᵥ A) ((b : ℝ) +ᵥ A) := by
      intro a b hab
      have hab1 : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hab
      have hsub : ((a : ℝ) +ᵥ A) ∩ ((b : ℝ) +ᵥ A) ⊆ {(a : ℝ) + 1} := by
        rintro x ⟨⟨u, huA, rfl⟩, ⟨v, hvA, hxv⟩⟩
        simp only [vadd_eq_add] at hxv ⊢
        have hu1 := (hAsub huA).2
        have hv0 := (hAsub hvA).1
        exact mem_singleton_iff.mpr (by linarith)
      exact measure_mono_null hsub (measure_singleton _)
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hnull i j hlt
    · exact (hnull j i hgt).symm
  have hm : ∀ j ∈ Finset.range n, NullMeasurableSet ((j : ℝ) +ᵥ A) volume :=
    fun j _ ↦ (hAc.vadd (j : ℝ)).isClosed.measurableSet.nullMeasurableSet
  have hfin : ∀ j ∈ Finset.range n, volume ((j : ℝ) +ᵥ A) ≠ ⊤ :=
    fun j _ ↦ (hAc.vadd (j : ℝ)).measure_lt_top.ne
  rw [amplifiedSet_def, measureReal_biUnion_finset₀ hd hm hfin]
  have hterm : ∀ j : ℕ, volume.real ((j : ℝ) +ᵥ A) = volume.real A := fun j ↦ by
    rw [measureReal_def (s := (j : ℝ) +ᵥ A), measure_vadd, ← measureReal_def]
  simp [hterm]

private lemma volume_real_amplifiedSet_inter_unit {A : Set ℝ} (hAc : IsCompact A)
    (hAsub : A ⊆ Icc 0 1) {n k : ℕ} (hk : k < n) :
    volume.real (amplifiedSet A n ∩ Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)) = volume.real A := by
  have hk_sub : (k : ℝ) +ᵥ A ⊆ amplifiedSet A n ∩ Icc (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
    rintro x ⟨a, haA, rfl⟩
    simp only [vadd_eq_add]
    refine ⟨?_, ?_⟩
    · rw [amplifiedSet_def]
      exact mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hk, ⟨a, haA, rfl⟩⟩
    · have haI := hAsub haA
      push_cast
      exact ⟨by linarith [haI.1], by linarith [haI.2]⟩
  have hcov : amplifiedSet A n ∩ Icc (k : ℝ) ((k + 1 : ℕ) : ℝ) ⊆
      ((k : ℝ) +ᵥ A) ∪ ({(k : ℝ)} ∪ {((k + 1 : ℕ) : ℝ)}) := by
    rintro x ⟨hxAn, hxk, hxk1⟩
    obtain ⟨j, hj, hxj⟩ := mem_amplifiedSet_iff.mp hxAn
    rcases lt_trichotomy j k with hlt | hjk | hgt
    · right; left
      have hj1 : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
      have hxj1 := (hAsub hxj).2
      exact mem_singleton_iff.mpr (by linarith)
    · subst hjk
      left
      exact ⟨x - (j : ℝ), hxj, by simp⟩
    · right; right
      have hk1j : ((k + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hgt
      have hxj0 := (hAsub hxj).1
      exact mem_singleton_iff.mpr (by linarith)
  have hfin1 : volume (amplifiedSet A n ∩ Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp : volume (Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)) ≠ ⊤)
      (measure_mono inter_subset_right)
  have hle1 : volume.real A ≤
      volume.real (amplifiedSet A n ∩ Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)) := by
    calc
      volume.real A = volume.real ((k : ℝ) +ᵥ A) := by
        rw [measureReal_def (s := (k : ℝ) +ᵥ A), measure_vadd, ← measureReal_def]
      _ ≤ volume.real (amplifiedSet A n ∩ Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)) :=
        measureReal_mono hk_sub hfin1
  have hfin2 : volume (((k : ℝ) +ᵥ A) ∪ ({(k : ℝ)} ∪ {((k + 1 : ℕ) : ℝ)})) ≠ ⊤ := by
    refine ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)).ne
    · exact (hAc.vadd (k : ℝ)).measure_lt_top
    · exact (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨by simp, by simp⟩)
  have hle2 : volume.real (amplifiedSet A n ∩ Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)) ≤
      volume.real A := by
    have hm := (measureReal_mono hcov hfin2).trans (measureReal_union_le _ _)
    have hnull : volume.real ({(k : ℝ)} ∪ {((k + 1 : ℕ) : ℝ)} : Set ℝ) = 0 := by
      have h0 : volume ({(k : ℝ)} ∪ {((k + 1 : ℕ) : ℝ)} : Set ℝ) = 0 :=
        ((finite_singleton _).union (finite_singleton _)).measure_zero volume
      rw [measureReal_def, h0, ENNReal.toReal_zero]
    rw [measureReal_def (s := (k : ℝ) +ᵥ A), measure_vadd, ← measureReal_def, hnull,
      add_zero] at hm
    exact hm
  exact le_antisymm hle2 hle1

private lemma intervalDiscrepancy_amplifiedSet_nat {A : Set ℝ} (hAc : IsCompact A)
    (hAsub : A ⊆ Icc 0 1) {n p m : ℕ} (hpm : p + m ≤ n) :
    intervalDiscrepancy (amplifiedSet A n) (p : ℝ) ((p + m : ℕ) : ℝ) =
      (m : ℝ) * (2 * volume.real A - 1) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have h1 : (p : ℝ) ≤ ((p + m : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right p m
    have h2 : ((p + m : ℕ) : ℝ) ≤ ((p + (m + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_le_add_left (Nat.le_succ m) p
    rw [intervalDiscrepancy_add _ h1 h2, ih (by omega)]
    have heq : p + (m + 1) = (p + m) + 1 := by omega
    rw [heq, intervalDiscrepancy_def, volume_real_amplifiedSet_inter_unit hAc hAsub (by omega)]
    push_cast
    ring

/-- Discrepancy bound $d(A_n) \le n \max(2|A| - 1, 0) + 2$ for the integer-translate amplification
`A_n` of a compact set `A ⊆ [0, 1]`. -/
theorem posDiscrepancy_amplifiedSet_le {A : Set ℝ} (hAc : IsCompact A) (hAsub : A ⊆ Icc 0 1)
    (n : ℕ) :
    posDiscrepancy (amplifiedSet A n) ≤ (n : ℝ) * max (2 * volume.real A - 1) 0 + 2 := by
  have hAn_fin : volume (amplifiedSet A n) ≠ ⊤ := (isCompact_amplifiedSet hAc n).measure_lt_top.ne
  have hAn_sub : amplifiedSet A n ⊆ Icc 0 (n : ℝ) := by
    intro x hx
    obtain ⟨j, hj, hxj⟩ := mem_amplifiedSet_iff.mp hx
    have hjI := hAsub hxj
    have hj1 : (j : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hj
    exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) j, hjI.1], by linarith [hjI.2]⟩
  have hrhs_nonneg : 0 ≤ (n : ℝ) * max (2 * volume.real A - 1) 0 :=
    mul_nonneg (Nat.cast_nonneg n) (le_max_right _ _)
  rw [posDiscrepancy_le_iff hAn_fin]
  intro a b hab
  let a' : ℝ := max a 0
  let b' : ℝ := min b (n : ℝ)
  rcases lt_or_ge b' a' with hlt_ab' | hab'
  · have hinter : amplifiedSet A n ∩ Icc a b = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_Icc, mem_empty_iff_false, iff_false, not_and]
      intro hxAn hax hxb
      have hx0n := hAn_sub hxAn
      have ha'x : a' ≤ x := max_le hax hx0n.1
      have hxb' : x ≤ b' := le_min hxb hx0n.2
      linarith
    rw [intervalDiscrepancy_def, hinter]
    simp only [measureReal_empty, mul_zero, zero_sub]
    linarith
  · have hinter : amplifiedSet A n ∩ Icc a b = amplifiedSet A n ∩ Icc a' b' := by
      ext x
      refine ⟨fun ⟨hxAn, hax, hxb⟩ ↦
        ⟨hxAn, max_le hax (hAn_sub hxAn).1, le_min hxb (hAn_sub hxAn).2⟩,
        fun ⟨hxAn, ha'x, hxb'⟩ ↦
          ⟨hxAn, (le_max_left a 0).trans ha'x, hxb'.trans (min_le_left b (n : ℝ))⟩⟩
    have hclip : intervalDiscrepancy (amplifiedSet A n) a b ≤
        intervalDiscrepancy (amplifiedSet A n) a' b' := by
      rw [intervalDiscrepancy_def, intervalDiscrepancy_def, hinter]
      linarith [le_max_left a 0, min_le_left b (n : ℝ)]
    refine hclip.trans ?_
    let p : ℤ := ⌈a'⌉
    let q : ℤ := ⌊b'⌋
    rcases lt_or_ge q p with hqp | hpq
    · have hp_lt : (p : ℝ) < a' + 1 := Int.ceil_lt_add_one a'
      have hq_gt : b' < (q : ℝ) + 1 := Int.lt_floor_add_one b'
      have hqp1 : (q : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hqp
      have hlen : b' - a' ≤ 2 := by linarith
      exact (intervalDiscrepancy_le_sub _ hab').trans (by linarith)
    · have ha'0 : 0 ≤ a' := le_max_right a 0
      have hb'n : b' ≤ (n : ℝ) := min_le_right b (n : ℝ)
      have hp0 : 0 ≤ p := Int.ceil_nonneg ha'0
      have hqn : q ≤ (n : ℤ) := Int.floor_le_iff.mpr (by push_cast; linarith)
      let pₙ : ℕ := p.toNat
      let qₙ : ℕ := q.toNat
      have hp_cast : (pₙ : ℝ) = (p : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hp0
      have hq_cast : (qₙ : ℝ) = (q : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (hp0.trans hpq)
      have hpq_nat : pₙ ≤ qₙ := by omega
      have hq_le_n : qₙ ≤ n := by omega
      have ha'p : a' ≤ (pₙ : ℝ) := hp_cast ▸ Int.le_ceil a'
      have hp_lt : (pₙ : ℝ) < a' + 1 := hp_cast ▸ Int.ceil_lt_add_one a'
      have hqb' : (qₙ : ℝ) ≤ b' := hq_cast ▸ Int.floor_le b'
      have hq_gt : b' < (qₙ : ℝ) + 1 := hq_cast ▸ Int.lt_floor_add_one b'
      have hpq_real : (pₙ : ℝ) ≤ (qₙ : ℝ) := by exact_mod_cast hpq_nat
      rw [intervalDiscrepancy_add _ ha'p (hpq_real.trans hqb'),
        intervalDiscrepancy_add _ hpq_real hqb']
      have hd1 : intervalDiscrepancy (amplifiedSet A n) a' (pₙ : ℝ) ≤ 1 :=
        (intervalDiscrepancy_le_sub _ ha'p).trans (by linarith)
      have hd3 : intervalDiscrepancy (amplifiedSet A n) (qₙ : ℝ) b' ≤ 1 :=
        (intervalDiscrepancy_le_sub _ hqb').trans (by linarith)
      have hq_eq : qₙ = pₙ + (qₙ - pₙ) := (Nat.add_sub_of_le hpq_nat).symm
      have hd2 : intervalDiscrepancy (amplifiedSet A n) (pₙ : ℝ) (qₙ : ℝ) ≤
          (n : ℝ) * max (2 * volume.real A - 1) 0 := by
        conv_lhs => rw [hq_eq]
        rw [intervalDiscrepancy_amplifiedSet_nat hAc hAsub (by omega)]
        calc
          ((qₙ - pₙ : ℕ) : ℝ) * (2 * volume.real A - 1) ≤
              ((qₙ - pₙ : ℕ) : ℝ) * max (2 * volume.real A - 1) 0 :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg _)
          _ ≤ (n : ℝ) * max (2 * volume.real A - 1) 0 :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast (show qₙ - pₙ ≤ n by omega))
              (le_max_right _ _)
      linarith

/-- Sumset measure upper bound $|A_n + A_n| \le (2n - 1)|A + A| - (2n - 2)|A|$ for compact `A`
containing `0` and `1` and `n ≥ 1`. -/
theorem volume_real_amplifiedSet_add_le {A : Set ℝ} (hAc : IsCompact A) (h0 : (0 : ℝ) ∈ A)
    (h1 : (1 : ℝ) ∈ A) {n : ℕ} (hn : 1 ≤ n) :
    volume.real (amplifiedSet A n + amplifiedSet A n) ≤
      (2 * (n : ℝ) - 1) * volume.real (A + A) - (2 * (n : ℝ) - 2) * volume.real A := by
  let U : ℕ → Set ℝ := fun m ↦ ⋃ j ∈ Finset.range m, ((j : ℝ) +ᵥ (A + A))
  have hAAc : IsCompact (A + A) := hAc.add hAc
  have hUc : ∀ m : ℕ, IsCompact (U m) := fun m ↦
    (Finset.range m).finite_toSet.isCompact_biUnion fun j _ ↦ hAAc.vadd (j : ℝ)
  have hsum_eq : amplifiedSet A n + amplifiedSet A n = U (2 * n - 1) := by
    ext z
    simp only [Set.mem_add, mem_amplifiedSet_iff, U, mem_iUnion, Finset.mem_range,
      mem_vadd_set, vadd_eq_add]
    constructor
    · rintro ⟨x, ⟨j₁, hj₁, hx⟩, y, ⟨j₂, hj₂, hy⟩, rfl⟩
      refine ⟨j₁ + j₂, by omega, (x - (j₁ : ℝ)) + (y - (j₂ : ℝ)), add_mem_add hx hy, ?_⟩
      push_cast
      ring
    · rintro ⟨j, hj, w, ⟨a₁, ha₁, a₂, ha₂, rfl⟩, rfl⟩
      let j₁ : ℕ := min j (n - 1)
      let j₂ : ℕ := j - j₁
      have hj₁_lt : j₁ < n := by omega
      have hj₂_lt : j₂ < n := by omega
      have hj_sum : j₁ + j₂ = j := by omega
      refine ⟨(j₁ : ℝ) + a₁, ⟨j₁, hj₁_lt, by simpa using ha₁⟩,
        (j₂ : ℝ) + a₂, ⟨j₂, hj₂_lt, by simpa using ha₂⟩, ?_⟩
      rw [← hj_sum]
      push_cast
      ring
  have hind : ∀ k : ℕ, volume.real (U (k + 1)) ≤
      ((k : ℝ) + 1) * volume.real (A + A) - (k : ℝ) * volume.real A := by
    intro k
    induction k with
    | zero =>
      have hU1 : U 1 = A + A := by
        ext x
        simp [U]
      rw [hU1]
      simp
    | succ k ih =>
      let S₁ : Set ℝ := U (k + 1)
      let S₂ : Set ℝ := ((k + 1 : ℕ) : ℝ) +ᵥ (A + A)
      have hUk2 : U (k + 2) = S₁ ∪ S₂ := by
        ext x
        simp only [U, S₁, S₂, Finset.range_add_one, Finset.mem_insert, mem_iUnion, mem_union]
        exact ⟨fun ⟨j, hj, hx⟩ ↦ hj.elim (fun h ↦ Or.inr (h ▸ hx))
            (fun h ↦ Or.inl ⟨j, h, hx⟩),
          fun h ↦ h.elim (fun ⟨j, hj, hx⟩ ↦ ⟨j, Or.inr hj, hx⟩)
            (fun hx ↦ ⟨k + 1, Or.inl rfl, hx⟩)⟩
      have hS₂c : IsCompact S₂ := hAAc.vadd ((k + 1 : ℕ) : ℝ)
      have hov : ((k + 1 : ℕ) : ℝ) +ᵥ A ⊆ S₁ ∩ S₂ := by
        rintro x ⟨a, haA, rfl⟩
        simp only [vadd_eq_add]
        refine ⟨?_, ?_⟩
        · refine mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k), ?_⟩
          refine ⟨a + 1, add_mem_add haA h1, ?_⟩
          simp only [vadd_eq_add]
          push_cast
          ring
        · refine ⟨a + 0, add_mem_add haA h0, ?_⟩
          simp only [vadd_eq_add, add_zero]
      have hinter_fin : volume (S₁ ∩ S₂) ≠ ⊤ :=
        ne_top_of_le_ne_top hS₂c.measure_lt_top.ne (measure_mono inter_subset_right)
      have hov_vol : volume.real A ≤ volume.real (S₁ ∩ S₂) := by
        calc
          volume.real A = volume.real (((k + 1 : ℕ) : ℝ) +ᵥ A) := by
            rw [measureReal_def (s := ((k + 1 : ℕ) : ℝ) +ᵥ A), measure_vadd, ← measureReal_def]
          _ ≤ volume.real (S₁ ∩ S₂) := measureReal_mono hov hinter_fin
      have huai := measureReal_union_add_inter (μ := volume) (s := S₁) (t := S₂)
        hS₂c.isClosed.measurableSet (hUc (k + 1)).measure_lt_top.ne hS₂c.measure_lt_top.ne
      have hS₂_vol : volume.real S₂ = volume.real (A + A) := by
        dsimp only [S₂]
        rw [measureReal_def (s := ((k + 1 : ℕ) : ℝ) +ᵥ (A + A)), measure_vadd, ← measureReal_def]
      rw [hUk2]
      dsimp only [S₁] at huai
      push_cast at ih ⊢
      linarith
  rw [hsum_eq]
  have hidx : 2 * n - 1 = (2 * n - 2) + 1 := by omega
  rw [hidx]
  have hb := hind (2 * n - 2)
  have hcast1 : ((2 * n - 2 : ℕ) : ℝ) = 2 * (n : ℝ) - 2 := by
    have hge : 2 ≤ 2 * n := by omega
    rw [Nat.cast_sub hge]
    push_cast
    ring
  rw [hcast1] at hb
  linarith

end Papers.arxiv_2607_06073
