/-
Copyright 2026 The Formal Conjectures Proofs Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

/-!
# Lonely runner conjecture, Tao (2017) variant: session 1 (PARTIAL)

Definitions `deltaTuple`, `deltaGap` and the statement of
`lonely_runner_conjecture.variants.tao_2017` are copied verbatim from
`google-deepmind/formal-conjectures` @ `5df6107b116f`,
`FormalConjectures/Wikipedia/LonelyRunnerConjecture.lean` (category/AMS attributes dropped).

*Reference:* T. Tao, *Some remarks on the lonely runner conjecture*, Contrib. Discrete Math. 13
(2018); arXiv:1701.02048. The bound is Theorem 1.2 of arXiv v4 (proved in its Section 3); the
upstream docstring calls it Theorem 1.3.

## What is proved here (Mathlib only, own clean-room Lean)

* `coverage`: for every time `t` some runner is within `deltaTuple v` of the origin.
* `volume_bohr`: a rank-one Bohr set `{t : ‖v • t‖ ≤ δ}` has measure `min 1 (2δ)`.
* `deltaTuple_ge` / `deltaGap_ge_half`: Tao's Proposition 1.1, `δ_n ≥ 1/(2n)`.
* `moment_inequality`: the second/third-moment (Hölder) step of Tao's Section 3,
  `(S₂ - 2S₁ + 1)² ≤ (S₁ - 1) S₃` for the multiplicity function of the covering.
* `pigeonhole_pair`: from the moment step and a rank-two Bohr lower bound, some pair `i, j`
  carries a large rank-three mass.
* `tao_2017_of_core`: the verbatim upstream statement from two named hypotheses,
  `BohrLowerRankTwo` (rank-two Bohr set lower bound, Tao Corollary 2.3) and `TaoCore` (the
  arithmetic part of Section 3: Props 3.3-3.4, major arcs and the sieve bound).

See `HANDOFF` in the project folder for the remaining rungs.
-/

@[expose] public section

open MeasureTheory Filter Set

namespace LonelyRunnerConjecture

/--
For an $n$-tuple of distinct integer velocities $v_1,\dots,v_n$,
`deltaTuple v` is the maximal value of $\min_i \|t v_i\|_{\mathbb{R}/\mathbb{Z}}$ over time.
-/
noncomputable def deltaTuple {n : ℕ} (v : Fin n → ℤ) : ℝ :=
  sSup { δ : ℝ | ∃ t : AddCircle (1 : ℝ), ∀ i : Fin n, δ ≤ dist (v i • t : AddCircle (1 : ℝ)) 0 }

/--
The $n$th *gap of loneliness* $\delta_n$: the infimum of `deltaTuple`
over all $n$-tuples of distinct nonzero integer velocities.
-/
noncomputable def deltaGap (n : ℕ) : ℝ :=
  sInf { d : ℝ | ∃ v : Fin n ↪ ℤ, (∀ i : Fin n, v i ≠ 0) ∧ d = deltaTuple v }

namespace Tao2017

/-- The circle `ℝ/ℤ`. -/
abbrev T := AddCircle (1 : ℝ)

instance : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩

lemma dist_le_half (x : T) : dist x 0 ≤ 1 / 2 := by
  rw [dist_zero_right]
  have := AddCircle.norm_le_half_period (p := (1 : ℝ)) (x := x) one_ne_zero
  simpa using this

/-- The set whose supremum is `deltaTuple v`. -/
def lonelySet {n : ℕ} (v : Fin n → ℤ) : Set ℝ :=
  { δ : ℝ | ∃ t : T, ∀ i : Fin n, δ ≤ dist (v i • t : T) 0 }

lemma deltaTuple_eq {n : ℕ} (v : Fin n → ℤ) : deltaTuple v = sSup (lonelySet v) := rfl

lemma lonelySet_bdd {n : ℕ} (hn : 0 < n) (v : Fin n → ℤ) : BddAbove (lonelySet v) := by
  refine ⟨1 / 2, ?_⟩
  rintro δ ⟨_, ht⟩
  exact (ht ⟨0, hn⟩).trans (dist_le_half _)

lemma zero_mem_lonelySet {n : ℕ} (v : Fin n → ℤ) : (0 : ℝ) ∈ lonelySet v :=
  ⟨0, fun _ => dist_nonneg⟩

lemma deltaTuple_nonneg {n : ℕ} (hn : 0 < n) (v : Fin n → ℤ) : 0 ≤ deltaTuple v :=
  le_csSup (lonelySet_bdd hn v) (zero_mem_lonelySet v)

lemma deltaTuple_le_half {n : ℕ} (hn : 0 < n) (v : Fin n → ℤ) : deltaTuple v ≤ 1 / 2 :=
  csSup_le ⟨0, zero_mem_lonelySet v⟩ fun _ ⟨_, ht⟩ => (ht ⟨0, hn⟩).trans (dist_le_half _)

/-- **Coverage.** At every time some runner is within `deltaTuple v` of the origin. -/
theorem coverage {n : ℕ} (hn : 0 < n) (v : Fin n → ℤ) (t : T) :
    ∃ i : Fin n, dist (v i • t : T) 0 ≤ deltaTuple v := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨i, -, hi⟩ :=
    Finset.exists_mem_eq_inf' hne (fun i => dist (v i • t : T) 0)
  refine ⟨i, ?_⟩
  rw [← hi]
  refine le_csSup (lonelySet_bdd hn v) ⟨t, fun j => ?_⟩
  exact Finset.inf'_le _ (Finset.mem_univ j)

/-- The rank-one Bohr set `B(a; δ) = {t : ‖a t‖ ≤ δ}`. -/
def bohr (a : ℤ) (δ : ℝ) : Set T := { t | dist (a • t : T) 0 ≤ δ }

lemma bohr_eq (a : ℤ) (δ : ℝ) : bohr a δ = (fun t : T => a • t) ⁻¹' Metric.closedBall 0 δ := by
  ext t; simp [bohr, Metric.mem_closedBall]

lemma measurableSet_bohr (a : ℤ) (δ : ℝ) : MeasurableSet (bohr a δ) := by
  rw [bohr_eq]
  exact (continuous_const_smul a).measurable Metric.isClosed_closedBall.measurableSet

lemma volume_univ_T : (volume : Measure T) univ = 1 := by
  simp [AddCircle.measure_univ]

instance : IsProbabilityMeasure (volume : Measure T) := ⟨volume_univ_T⟩

/-- A rank-one Bohr set with nonzero frequency has measure `min 1 (2δ)`. -/
theorem volume_bohr {a : ℤ} (ha : a ≠ 0) (δ : ℝ) :
    (volume : Measure T) (bohr a δ) = ENNReal.ofReal (min 1 (2 * δ)) := by
  rw [bohr_eq, (Measure.measurePreserving_zsmul (volume : Measure T) ha).measure_preimage
    Metric.isClosed_closedBall.measurableSet.nullMeasurableSet]
  exact AddCircle.volume_closedBall (T := 1) δ

lemma measureReal_bohr_le {a : ℤ} (ha : a ≠ 0) (δ : ℝ) :
    (volume : Measure T).real (bohr a δ) ≤ 2 * δ ∨ δ < 0 := by
  rcases lt_or_ge δ 0 with h | h
  · exact Or.inr h
  · left
    rw [measureReal_def, volume_bohr ha, ENNReal.toReal_ofReal (le_min zero_le_one (by linarith))]
    exact min_le_right _ _

lemma measureReal_bohr {a : ℤ} (ha : a ≠ 0) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 2) :
    (volume : Measure T).real (bohr a δ) = 2 * δ := by
  rw [measureReal_def, volume_bohr ha, ENNReal.toReal_ofReal (le_min zero_le_one (by linarith)),
    min_eq_right (by linarith)]

/-- **Tao, Proposition 1.1** for one tuple: `deltaTuple v ≥ 1/(2n)`. -/
theorem deltaTuple_ge {n : ℕ} (hn : 0 < n) (v : Fin n → ℤ) (hv : ∀ i, v i ≠ 0) :
    1 / (2 * (n : ℝ)) ≤ deltaTuple v := by
  set δ := deltaTuple v
  have hδ0 := deltaTuple_nonneg hn v
  have hδ1 := deltaTuple_le_half hn v
  have hcov : (univ : Set T) ⊆ ⋃ i, bohr (v i) δ := fun t _ => by
    obtain ⟨i, hi⟩ := coverage hn v t
    exact mem_iUnion.2 ⟨i, hi⟩
  have h1 : (1 : ℝ) ≤ ∑ i : Fin n, (volume : Measure T).real (bohr (v i) δ) := by
    have := measureReal_mono (μ := (volume : Measure T)) hcov
    rw [probReal_univ] at this
    exact this.trans (measureReal_iUnion_fintype_le _)
  rw [Finset.sum_congr rfl (fun i _ => measureReal_bohr (hv i) hδ0 hδ1)] at h1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- **Tao, Proposition 1.1**: `δ_n ≥ 1/(2n)`. -/
theorem deltaGap_ge_half {n : ℕ} (hn : 0 < n) : 1 / (2 * (n : ℝ)) ≤ deltaGap n := by
  apply le_csInf
  · let e : Fin n ↪ ℤ := ⟨fun i => ((i : ℕ) : ℤ) + 1, fun i j h => by
      simp only [add_left_inj, Nat.cast_inj] at h; exact Fin.ext h⟩
    exact ⟨_, ⟨e, fun i => show ((i : ℕ) : ℤ) + 1 ≠ 0 by omega, rfl⟩⟩
  · rintro d ⟨v, hv, rfl⟩
    exact deltaTuple_ge hn v hv

/-! ### The moment (Hölder) step of Tao's Section 3 -/

section Moments

variable {n : ℕ} (v : Fin n → ℤ) (δ : ℝ)

/-- The multiplicity function `F(t) = ∑ᵢ 1_{B(vᵢ; δ)}(t)`. -/
noncomputable def mult (t : T) : ℝ := ∑ i, (bohr (v i) δ).indicator 1 t

/-- Rank-two Bohr set measure `m(B(vᵢ, vⱼ; δ, δ))`. -/
noncomputable def m2 (i j : Fin n) : ℝ :=
  (volume : Measure T).real (bohr (v i) δ ∩ bohr (v j) δ)

/-- Rank-three Bohr set measure `m(B(vᵢ, vⱼ, vₖ; δ, δ, δ))`. -/
noncomputable def m3 (i j k : Fin n) : ℝ :=
  (volume : Measure T).real (bohr (v i) δ ∩ bohr (v j) δ ∩ bohr (v k) δ)

lemma ind_nonneg (s : Set T) (t : T) : 0 ≤ s.indicator (1 : T → ℝ) t := by
  unfold Set.indicator; split_ifs <;> norm_num

lemma ind_le_one (s : Set T) (t : T) : s.indicator (1 : T → ℝ) t ≤ 1 := by
  unfold Set.indicator; split_ifs <;> norm_num

lemma measurable_mult : Measurable (mult v δ) :=
  Finset.measurable_sum _ fun _ _ => measurable_const.indicator (measurableSet_bohr _ _)

lemma mult_nonneg (t : T) : 0 ≤ mult v δ t :=
  Finset.sum_nonneg fun _ _ => ind_nonneg _ t

lemma mult_le (t : T) : mult v δ t ≤ n := by
  have : mult v δ t ≤ ∑ _i : Fin n, (1 : ℝ) :=
    Finset.sum_le_sum fun _ _ => ind_le_one _ t
  simpa using this

lemma integrable_comp_mult (f : ℝ → ℝ) (hf : Measurable f) (C : ℝ)
    (hC : ∀ x : ℝ, 0 ≤ x → x ≤ n → |f x| ≤ C) :
    Integrable (fun t => f (mult v δ t)) (volume : Measure T) := by
  refine Integrable.of_bound (hf.comp (measurable_mult v δ)).aestronglyMeasurable C ?_
  exact Eventually.of_forall fun t => by
    simpa [Real.norm_eq_abs] using hC _ (mult_nonneg v δ t) (mult_le v δ t)

lemma integrable_ind (s : Set T) (hs : MeasurableSet s) :
    Integrable (s.indicator (1 : T → ℝ)) (volume : Measure T) :=
  (integrable_const (1 : ℝ)).indicator hs

lemma integral_mult (hv : ∀ i, v i ≠ 0) (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 2) :
    ∫ t, mult v δ t = 2 * n * δ := by
  unfold mult
  rw [integral_finsetSum _ fun i _ => integrable_ind _ (measurableSet_bohr _ _)]
  simp_rw [integral_indicator_one (measurableSet_bohr _ _), measureReal_bohr (hv _) h0 h1]
  simp; ring

lemma mult_sq (t : T) :
    mult v δ t ^ 2 = ∑ i, ∑ j, (bohr (v i) δ ∩ bohr (v j) δ).indicator 1 t := by
  rw [sq, mult, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Set.inter_indicator_one]; rfl

lemma mult_cube (t : T) :
    mult v δ t ^ 3 =
      ∑ i, ∑ j, ∑ k, (bohr (v i) δ ∩ bohr (v j) δ ∩ bohr (v k) δ).indicator 1 t := by
  rw [pow_succ, mult_sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mult, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Set.inter_indicator_one (s := bohr (v i) δ ∩ bohr (v j) δ)]; rfl

lemma integral_mult_sq :
    ∫ t, mult v δ t ^ 2 = ∑ i, ∑ j, m2 v δ i j := by
  simp_rw [mult_sq]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_ind _ ((measurableSet_bohr _ _).inter (measurableSet_bohr _ _))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ =>
    integrable_ind _ ((measurableSet_bohr _ _).inter (measurableSet_bohr _ _))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_indicator_one ((measurableSet_bohr _ _).inter (measurableSet_bohr _ _))]; rfl

lemma integral_mult_cube :
    ∫ t, mult v δ t ^ 3 = ∑ i, ∑ j, ∑ k, m3 v δ i j k := by
  have hm : ∀ i j k, MeasurableSet (bohr (v i) δ ∩ bohr (v j) δ ∩ bohr (v k) δ) := fun i j k =>
    ((measurableSet_bohr _ _).inter (measurableSet_bohr _ _)).inter (measurableSet_bohr _ _)
  simp_rw [mult_cube]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_finsetSum _ fun k _ => integrable_ind _ (hm i j k)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
    integrable_ind _ (hm i j k)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun k _ => integrable_ind _ (hm i j k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_indicator_one (hm i j k)]; rfl

/-- Elementary: `2x ≤ λa + b/λ` for all `λ > 0` forces `x² ≤ ab`. -/
lemma sq_le_of_forall_amgm {x a b : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ l : ℝ, 0 < l → 2 * x ≤ l * a + b / l) : x ^ 2 ≤ a * b := by
  rcases hx.eq_or_lt with rfl | hx
  · simp; positivity
  rcases ha.eq_or_lt with rfl | ha
  · exfalso
    have := h ((b + 1) / x) (by positivity)
    rw [mul_zero, zero_add, div_div_eq_mul_div] at this
    have h2 : b * x / (b + 1) < x := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  · have := h (x / a) (by positivity)
    rw [div_mul_cancel₀ _ ha.ne', div_div_eq_mul_div] at this
    have h3 : x ≤ b * a / x := by linarith
    rw [le_div_iff₀ hx] at h3
    nlinarith

/-- **Moment inequality** (Tao §3, Hölder step). If the Bohr sets `B(vᵢ; δ)` cover the circle,
then with `S₁ = 2nδ`, `S₂ = ∑ m(Bᵢ ∩ Bⱼ)`, `S₃ = ∑ m(Bᵢ ∩ Bⱼ ∩ Bₖ)`:
`(S₂ - 2S₁ + 1)² ≤ (S₁ - 1) S₃`. -/
theorem moment_inequality (hv : ∀ i, v i ≠ 0) (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 2)
    (hcov : ∀ t : T, ∃ i, t ∈ bohr (v i) δ) :
    ((∑ i, ∑ j, m2 v δ i j) - 2 * (2 * n * δ) + 1) ^ 2 ≤
      (2 * n * δ - 1) * ∑ i, ∑ j, ∑ k, m3 v δ i j k := by
  set F := mult v δ
  have hF1 : ∀ t, 1 ≤ F t := fun t => by
    obtain ⟨i, hi⟩ := hcov t
    have : (bohr (v i) δ).indicator (1 : T → ℝ) t = 1 := by simp [hi]
    calc (1 : ℝ) = (bohr (v i) δ).indicator (1 : T → ℝ) t := this.symm
      _ ≤ F t := Finset.single_le_sum (f := fun j => (bohr (v j) δ).indicator (1 : T → ℝ) t)
          (fun j _ => ind_nonneg _ t) (Finset.mem_univ i)
  have hFn := mult_le v δ
  have mF := measurable_mult v δ
  -- integrability of the polynomial expressions in `F`
  have iF : Integrable F volume := integrable_comp_mult v δ id measurable_id n
    fun x hx hxn => by rw [id, abs_of_nonneg hx]; exact hxn
  have iF2 : Integrable (fun t => F t ^ 2) volume :=
    integrable_comp_mult v δ (fun x => x ^ 2) (by fun_prop) ((n : ℝ) ^ 2)
      fun x hx hxn => by rw [abs_of_nonneg (by positivity)]; exact pow_le_pow_left₀ hx hxn 2
  have iF3 : Integrable (fun t => F t ^ 3) volume :=
    integrable_comp_mult v δ (fun x => x ^ 3) (by fun_prop) ((n : ℝ) ^ 3)
      fun x hx hxn => by rw [abs_of_nonneg (by positivity)]; exact pow_le_pow_left₀ hx hxn 3
  have ig : Integrable (fun t => F t - 1) volume := iF.sub (integrable_const 1)
  have ig2 : Integrable (fun t => (F t - 1) ^ 2) volume := by
    have := (iF2.sub (iF.const_mul 2)).add (integrable_const (1 : ℝ))
    refine this.congr (Eventually.of_forall fun t => ?_)
    simp only [Pi.add_apply, Pi.sub_apply]; ring
  have ig3 : Integrable (fun t => (F t - 1) ^ 3) volume :=
    integrable_comp_mult v δ (fun x => (x - 1) ^ 3) (by fun_prop) (((n : ℝ) + 1) ^ 3)
      fun x hx hxn => by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (by rw [abs_le]; constructor <;> linarith) 3
  -- the three integrals
  have eg : ∫ t, (F t - 1) = 2 * n * δ - 1 := by
    rw [integral_sub iF (integrable_const 1), integral_mult v δ hv h0 h1]; simp
  have eg2 : ∫ t, (F t - 1) ^ 2 = (∑ i, ∑ j, m2 v δ i j) - 2 * (2 * n * δ) + 1 := by
    have : (fun t => (F t - 1) ^ 2) = fun t => (F t ^ 2 - 2 * F t) + 1 := by
      ext t; ring
    have e1 : ∫ t, (F t ^ 2 - 2 * F t + 1) = (∫ t, (F t ^ 2 - 2 * F t)) + ∫ _t : T, (1 : ℝ) :=
      integral_add (iF2.sub (iF.const_mul 2)) (integrable_const 1)
    have e2 : ∫ t, (F t ^ 2 - 2 * F t) = (∫ t, F t ^ 2) - ∫ t, 2 * F t :=
      integral_sub iF2 (iF.const_mul 2)
    rw [this, e1, e2, integral_const_mul, integral_mult_sq, integral_mult v δ hv h0 h1]
    simp
  have eg3 : ∫ t, (F t - 1) ^ 3 ≤ ∑ i, ∑ j, ∑ k, m3 v δ i j k := by
    rw [← integral_mult_cube]
    refine integral_mono ig3 iF3 fun t => ?_
    have := hF1 t
    exact pow_le_pow_left₀ (by linarith) (by linarith) 3
  have hg0 : 0 ≤ ∫ t, (F t - 1) := integral_nonneg fun t => sub_nonneg.2 (hF1 t)
  have key : (∫ t, (F t - 1) ^ 2) ^ 2 ≤ (∫ t, (F t - 1)) * ∫ t, (F t - 1) ^ 3 := by
    refine sq_le_of_forall_amgm (integral_nonneg fun t => sq_nonneg _) hg0
      (integral_nonneg fun t => pow_nonneg (sub_nonneg.2 (hF1 t)) 3)
      fun l hl => ?_
    rw [← integral_const_mul, ← integral_div, ← integral_const_mul, ← integral_add
      (ig.const_mul l) (ig3.div_const l)]
    refine integral_mono (ig2.const_mul 2) ((ig.const_mul l).add (ig3.div_const l)) fun t => ?_
    have hg : 0 ≤ F t - 1 := by have := hF1 t; linarith
    set g := F t - 1
    show 2 * g ^ 2 ≤ l * g + g ^ 3 / l
    rw [show l * g + g ^ 3 / l = (l ^ 2 * g + g ^ 3) / l by field_simp,
      le_div_iff₀ hl]
    nlinarith [mul_nonneg hg (sq_nonneg (l - g))]
  rw [← eg, ← eg2]
  exact key.trans (mul_le_mul_of_nonneg_left eg3 hg0)

end Moments

/-! ### Rank-two Bohr sets: an elementary lower bound (cf. Tao, Corollary 2.3) -/

section BohrLower

lemma norm_coe_le_abs (x : ℝ) : ‖(x : T)‖ ≤ |x| := by
  rw [AddCircle.norm_eq]
  simpa using round_le x 0

lemma abs_sub_lt_one_of_natFloor_eq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ⌊x⌋₊ = ⌊y⌋₊) : |x - y| < 1 := by
  have h1 := Nat.floor_le hx
  have h2 := Nat.lt_floor_add_one x
  have h3 := Nat.floor_le hy
  have h4 := Nat.lt_floor_add_one y
  rw [h] at h1 h2
  rw [abs_lt]; constructor <;> linarith

/-- The representative of `x ∈ ℝ/ℤ` in `[0, 1)`. -/
noncomputable def rep (x : T) : ℝ := (AddCircle.equivIco 1 0 x : ℝ)

lemma rep_mem (x : T) : 0 ≤ rep x ∧ rep x < 1 := by
  have := (AddCircle.equivIco 1 0 x).2
  simpa [rep] using this

lemma coe_rep (x : T) : ((rep x : ℝ) : T) = x := AddCircle.coe_equivIco

/-- Points of `ℝ/ℤ` whose representatives share a cell of width `1/K` are within `1/K`. -/
lemma dist_le_of_cell {K : ℕ} (hK : 0 < K) {x y : T}
    (h : ⌊(K : ℝ) * rep x⌋₊ = ⌊(K : ℝ) * rep y⌋₊) : dist (x - y) 0 ≤ 1 / K := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  obtain ⟨hx0, -⟩ := rep_mem x
  obtain ⟨hy0, -⟩ := rep_mem y
  have hlt := abs_sub_lt_one_of_natFloor_eq (by positivity) (by positivity) h
  rw [← mul_sub, abs_mul, abs_of_pos hK'] at hlt
  rw [dist_zero_right, ← coe_rep x, ← coe_rep y, ← AddCircle.coe_sub]
  refine (norm_coe_le_abs _).trans ?_
  rw [le_div_iff₀ hK']; linarith

/-- **Rank-two Bohr lower bound**: `m(B(a, b; δ, δ)) ≥ δ²/4` for `0 < δ ≤ 1`. Pigeonhole the
map `t ↦ (a t, b t)` into `K²` cells of side `1/K ≤ δ`; a fat cell `E` satisfies
`E - t₀ ⊆ B(a, b; δ, δ)`. -/
theorem bohr_lower_rank_two (a b : ℤ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    δ ^ 2 / 4 ≤ (volume : Measure T).real (bohr a δ ∩ bohr b δ) := by
  set K : ℕ := ⌈1 / δ⌉₊ with hKdef
  have hKge : 1 / δ ≤ K := Nat.le_ceil _
  have hKpos : 0 < K := by
    have : (0 : ℝ) < K := lt_of_lt_of_le (by positivity) hKge
    exact_mod_cast this
  have hK' : (0 : ℝ) < K := by exact_mod_cast hKpos
  have hKlt : (K : ℝ) < 1 / δ + 1 := Nat.ceil_lt_add_one (by positivity)
  have hKle : (K : ℝ) ≤ 2 / δ := by
    have : 1 ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith
    have : 1 / δ + 1 ≤ 2 / δ := by rw [show (2 : ℝ) / δ = 1 / δ + 1 / δ by ring]; linarith
    linarith
  have hinvK : 1 / (K : ℝ) ≤ δ := by
    rw [div_le_iff₀ hK']; rw [div_le_iff₀ hδ] at hKge; linarith
  let idx : T → ℕ := fun x => ⌊(K : ℝ) * rep x⌋₊
  have hidx : ∀ x, idx x < K := fun x => by
    obtain ⟨h0, h1⟩ := rep_mem x
    exact (Nat.floor_lt (by positivity)).2 (by nlinarith)
  let E : ℕ × ℕ → Set T := fun c => { t | idx (a • t) = c.1 ∧ idx (b • t) = c.2 }
  let s : Finset (ℕ × ℕ) := Finset.range K ×ˢ Finset.range K
  have hcov : (univ : Set T) ⊆ ⋃ c ∈ s, E c := fun t _ => by
    refine mem_iUnion₂.2 ⟨(idx (a • t), idx (b • t)), ?_, rfl, rfl⟩
    simp [s, hidx]
  have hsum : (1 : ENNReal) ≤ ∑ c ∈ s, (volume : Measure T) (E c) := by
    calc (1 : ENNReal) = (volume : Measure T) univ := volume_univ_T.symm
      _ ≤ _ := measure_mono hcov
      _ ≤ _ := measure_biUnion_finset_le s E
  have hcard : (s.card : ENNReal) * ((K : ENNReal) ^ 2)⁻¹ = 1 := by
    have : (s.card : ENNReal) = (K : ENNReal) ^ 2 := by
      simp [s, Finset.card_product, sq]
    rw [this, ENNReal.mul_inv_cancel (by positivity) (by simp)]
  obtain ⟨c, -, hc⟩ : ∃ c ∈ s, ((K : ENNReal) ^ 2)⁻¹ ≤ (volume : Measure T) (E c) := by
    by_contra hcon
    simp only [not_exists, not_and, not_le] at hcon
    have hne : s.Nonempty := ⟨(0, 0), by simp [s, hKpos]⟩
    have := ENNReal.sum_lt_sum_of_nonempty hne hcon
    rw [Finset.sum_const, nsmul_eq_mul, hcard] at this
    exact absurd (hsum.trans_lt this) (lt_irrefl _)
  have hEpos : (volume : Measure T) (E c) ≠ 0 :=
    (lt_of_lt_of_le (ENNReal.inv_pos.2 (by simp)) hc).ne'
  obtain ⟨t0, ht0⟩ := nonempty_of_measure_ne_zero hEpos
  have hsub : E c ⊆ (fun t => t + -t0) ⁻¹' (bohr a δ ∩ bohr b δ) := by
    intro t ht
    refine ⟨?_, ?_⟩
    · show dist (a • (t + -t0)) 0 ≤ δ
      rw [smul_add, smul_neg, ← sub_eq_add_neg]
      exact (dist_le_of_cell hKpos (ht.1.trans ht0.1.symm)).trans hinvK
    · show dist (b • (t + -t0)) 0 ≤ δ
      rw [smul_add, smul_neg, ← sub_eq_add_neg]
      exact (dist_le_of_cell hKpos (ht.2.trans ht0.2.symm)).trans hinvK
  have hB : ((K : ENNReal) ^ 2)⁻¹ ≤ (volume : Measure T) (bohr a δ ∩ bohr b δ) := by
    calc _ ≤ _ := hc
      _ ≤ _ := measure_mono hsub
      _ = _ := measure_preimage_add_right _ _ _
  have hreal : 1 / (K : ℝ) ^ 2 ≤ (volume : Measure T).real (bohr a δ ∩ bohr b δ) := by
    rw [measureReal_def]
    have := ENNReal.toReal_mono (measure_ne_top _ _) hB
    simpa [ENNReal.toReal_inv] using this
  refine le_trans ?_ hreal
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  have : (K : ℝ) * δ ≤ 2 := by rw [le_div_iff₀ hδ] at hKle; linarith
  nlinarith [mul_pos hK' hδ]

end BohrLower

/-! ### Pigeonhole: a pair `i, j` with a large rank-three mass -/

section Pigeonhole

variable {n : ℕ} (v : Fin n → ℤ) (δ : ℝ)

lemma m2_self (hv : ∀ i, v i ≠ 0) (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 2) (i : Fin n) :
    m2 v δ i i = 2 * δ := by
  rw [m2, inter_self, measureReal_bohr (hv i) h0 h1]

/-- **Pigeonhole pair** (Tao §3, from the moment step to a fixed pair `i, j`). If the Bohr
sets cover, `δ ≥ 1/(2n)` and `2nδ - 1 ≤ 1/100`, then for some `i, j`
`m(Bᵢ ∩ Bⱼ) ≤ 5000 (2nδ - 1) ∑ₖ m(Bᵢ ∩ Bⱼ ∩ Bₖ)`. -/
theorem pigeonhole_pair (hn : 2 ≤ n) (hv : ∀ i, v i ≠ 0) (hlo : 1 / (2 * (n : ℝ)) ≤ δ)
    (he : 2 * n * δ - 1 ≤ 1 / 100) (hcov : ∀ t : T, ∃ i, t ∈ bohr (v i) δ) :
    ∃ i j, m2 v δ i j ≤ 5000 * (2 * n * δ - 1) * ∑ k, m3 v δ i j k := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hδpos : 0 < δ := lt_of_lt_of_le (by positivity) hlo
  have h2nδ : 1 ≤ 2 * n * δ := by
    rw [div_le_iff₀ (by positivity)] at hlo; linarith
  have hδhalf : δ ≤ 1 / 2 := by nlinarith
  set e := 2 * (n : ℝ) * δ - 1 with he_def
  have he0 : 0 ≤ e := by linarith
  set S2 := ∑ i, ∑ j, m2 v δ i j
  set S3 := ∑ i, ∑ j, ∑ k, m3 v δ i j k
  have hmom := moment_inequality v δ hv hδpos.le hδhalf hcov
  -- lower bound on `S₂`
  have hrow : ∀ i, 2 * δ + ((n : ℝ) - 1) * (δ ^ 2 / 4) ≤ ∑ j, m2 v δ i j := fun i => by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), m2_self v δ hv hδpos.le hδhalf]
    have hc : ((Finset.univ.erase i).card : ℝ) = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub (by omega)]; simp
    have : ∑ j ∈ Finset.univ.erase i, δ ^ 2 / 4 ≤ ∑ j ∈ Finset.univ.erase i, m2 v δ i j :=
      Finset.sum_le_sum fun j _ => bohr_lower_rank_two _ _ hδpos (by linarith)
    rw [Finset.sum_const, nsmul_eq_mul, hc] at this
    linarith
  have hS2 : 2 * n * δ + (n : ℝ) * ((n - 1) * (δ ^ 2 / 4)) ≤ S2 := by
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hrow i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    linarith
  have hquad : 1 / 32 ≤ (n : ℝ) * ((n - 1) * (δ ^ 2 / 4)) := by
    have h1 : 1 ≤ 4 * (n : ℝ) ^ 2 * δ ^ 2 := by nlinarith
    have h2 : (n : ℝ) ≤ 2 * (n - 1) := by linarith
    nlinarith
  set X := S2 - 2 * (2 * n * δ) + 1
  have hX : 1 / 50 ≤ X := by linarith
  have hS2X : S2 ≤ 100 * X := by
    rcases le_or_gt S2 2 with h | h <;> linarith
  have hS2nn : 0 ≤ S2 := by linarith
  have hkey : S2 ≤ 5000 * (e * S3) := by
    have : X * S2 ≤ 100 * X ^ 2 := by nlinarith
    nlinarith
  by_contra hcon
  simp only [not_exists, not_le] at hcon
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hlt : ∑ i, ∑ j, 5000 * e * ∑ k, m3 v δ i j k < S2 :=
    Finset.sum_lt_sum_of_nonempty hne fun i _ =>
      Finset.sum_lt_sum_of_nonempty hne fun j _ => hcon i j
  simp only [← Finset.mul_sum] at hlt
  linarith

end Pigeonhole

/-! ### The named hypothesis and the main theorem -/

/-- The bound of Tao's theorem. -/
noncomputable def taoBound (c : ℝ) (n : ℕ) : ℝ :=
  (1 : ℝ) / (2 * (n : ℝ)) + c * Real.log (n : ℝ) /
    ((n : ℝ) ^ 2 * (Real.log (Real.log (n : ℝ))) ^ 2)

/-- **Named hypothesis `TaoCore c`**: the arithmetic part of Tao's Section 3 (Props 3.3-3.4,
the commensurability case split, major arcs and the sieve bound). For all large `n`, if the Bohr
sets `B(vᵢ; δ)` of distinct nonzero velocities cover the circle with
`1/(2n) ≤ δ < 1/(2n) + c log n / (n² (log log n)²)`, then no pair `i, j` carries rank-three mass
`∑ₖ m(Bᵢ ∩ Bⱼ ∩ Bₖ) ≥ m(Bᵢ ∩ Bⱼ) / (5000 (2nδ - 1))`. Tao's proof gives this for every fixed
constant in place of `5000`, for `c` small enough. -/
def TaoCore (c : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ v : Fin n → ℤ, Function.Injective v → (∀ i, v i ≠ 0) →
    ∀ δ : ℝ, 1 / (2 * (n : ℝ)) ≤ δ → δ < taoBound c n → (∀ t : T, ∃ i, t ∈ bohr (v i) δ) →
      ∀ i j, 5000 * (2 * n * δ - 1) * ∑ k, m3 v δ i j k < m2 v δ i j

lemma eventually_small (c : ℝ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop,
      2 ≤ n ∧ 2 * c * Real.log n / (n * (Real.log (Real.log n)) ^ 2) ≤ 1 / 100 := by
  have h1 : ∀ᶠ x : ℝ in atTop, ‖Real.log x‖ ≤ (1 / (200 * c)) * ‖x‖ :=
    Real.isLittleO_log_id_atTop.def (by positivity)
  have h1' := tendsto_natCast_atTop_atTop.eventually h1
  have h2 : ∀ᶠ n : ℕ in atTop, Real.exp (Real.exp 1) ≤ n :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [h1', h2, eventually_ge_atTop 2] with n hlog hexp hn2
  refine ⟨hn2, ?_⟩
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlogn : Real.exp 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hnpos]; exact hexp
  have hlogpos : 0 < Real.log n := lt_of_lt_of_le (Real.exp_pos 1) hlogn
  have hll : 1 ≤ Real.log (Real.log n) := by
    rw [Real.le_log_iff_exp_le hlogpos]; exact hlogn
  have hlog' : Real.log n ≤ n / (200 * c) := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hlogpos, abs_of_pos hnpos] at hlog
    simpa [div_eq_inv_mul, mul_comm] using hlog
  rw [div_le_iff₀ (by positivity)]
  have hsq : 1 ≤ (Real.log (Real.log n)) ^ 2 := by nlinarith
  rw [le_div_iff₀ (by positivity)] at hlog'
  nlinarith [mul_le_mul_of_nonneg_left hsq hnpos.le]

/-- Every tuple of distinct nonzero velocities has `deltaTuple v ≥ taoBound c n`, given
`TaoCore c`. -/
theorem deltaTuple_ge_taoBound {c : ℝ} (hc : 0 < c) (hcore : TaoCore c) :
    ∀ᶠ n : ℕ in atTop, ∀ v : Fin n → ℤ, Function.Injective v → (∀ i, v i ≠ 0) →
      taoBound c n ≤ deltaTuple v := by
  filter_upwards [hcore, eventually_small c hc] with n hcn ⟨hn2, hsmall⟩ v hinj hv
  by_contra hlt
  push Not at hlt
  have hn : 0 < n := by omega
  set δ := deltaTuple v
  have hlo := deltaTuple_ge hn v hv
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hcov : ∀ t : T, ∃ i, t ∈ bohr (v i) δ := fun t => coverage hn v t
  have he : 2 * n * δ - 1 ≤ 1 / 100 := by
    have : δ ≤ taoBound c n := hlt.le
    rw [taoBound] at this
    have h3 : 2 * (n : ℝ) * (c * Real.log n / ((n : ℝ) ^ 2 * (Real.log (Real.log n)) ^ 2)) =
        2 * c * Real.log n / (n * (Real.log (Real.log n)) ^ 2) := by
      field_simp
    have h4 : 2 * (n : ℝ) * (1 / (2 * n)) = 1 := by field_simp
    nlinarith
  obtain ⟨i, j, hij⟩ := pigeonhole_pair v δ hn2 hv hlo he hcov
  exact absurd hij (not_le.2 (hcn v hinj hv δ hlo hlt hcov i j))

end Tao2017

open Tao2017 in
/--
**Theorem 1.3 (Tao, 2017; arXiv:1701.02048)**, from the named hypothesis `TaoCore c`.
The conclusion is the upstream statement of `lonely_runner_conjecture.variants.tao_2017`
verbatim.
-/
theorem lonely_runner_conjecture.variants.tao_2017_of_taoCore {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hcore : TaoCore c₀) :
    ∃ c : ℝ, 0 < c ∧
      (∀ᶠ n : ℕ in Filter.atTop,
        deltaGap n ≥
          ((1 : ℝ) / (2 * (n : ℝ))
            + c * Real.log (n : ℝ) /
                ((n : ℝ) ^ 2 * (Real.log (Real.log (n : ℝ))) ^ 2))) := by
  refine ⟨c₀, hc₀, ?_⟩
  filter_upwards [deltaTuple_ge_taoBound hc₀ hcore, eventually_ge_atTop 1] with n hn hn1
  apply le_csInf
  · let e : Fin n ↪ ℤ := ⟨fun i => ((i : ℕ) : ℤ) + 1, fun i j h => by
      simp only [add_left_inj, Nat.cast_inj] at h; exact Fin.ext h⟩
    exact ⟨_, ⟨e, fun i => show ((i : ℕ) : ℤ) + 1 ≠ 0 by omega, rfl⟩⟩
  · rintro d ⟨v, hv, rfl⟩
    exact hn v v.injective hv

end LonelyRunnerConjecture
