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
# Lonely runner conjecture, Tao (2017) variant (sessions 1-9; completed in `LonelyRunnerTaoCore`)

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
* `bohr_upper` (session 2): for `δ ≤ 1/(8(N+1))`,
  `m(B(a₁, …, a_r; δ)) ≤ (4/(N+1))^r · #{m ∈ [-N, N]^r : ∑ mⱼ aⱼ = 0}` (Tao, Lemma 2.2, upper
  direction, via the Dirichlet kernel and orthogonality of `fourier` on `ℝ/ℤ`).
* `relCount_rank_two`, `bohr_upper_rank_two_height` (session 3): the rank-two relation count
  `≤ 2N / max(|h₁|, |h₂|) + 1` for coprime `h₁, h₂`, and the matching Bohr upper bound.
* `dyadic_pigeonhole`, `m2_ge_relCount`, `m3_le_relCount`, `dyadic_step`, `dyadic_step_mult`
  (session 4): Tao's dyadic step (3.10)-(3.12). A pair with large rank-three mass has, for some
  dyadic `A₁`, `≫ A₁ n / (A log A)` indices `k` with
  `μ(P(vᵢ, vⱼ; N)) ≤ C A₁ δ μ(P(vᵢ, vⱼ, vₖ; N))` at the scale `N ≍ 1/δ`.
* `relCount_double`, `relCount_three_le`, `exists_close_pair`, `prop33_count`, `prop33`,
  `prop33_of_pair` (session 5): Tao's Proposition 3.3. If
  `μ(P(vᵢ, vⱼ; N)) ≤ C A₁ δ μ(P(vᵢ, vⱼ, vₖ; N))` then `s vₖ = x vᵢ + y vⱼ` with
  `0 < s ≤ 8 C A₁` and `|x|, |y| ≤ 2N`. The third coordinates of rank-three relations number
  at least `μ₃ / (16 μ₂)` (each fiber is a translate of rank-two relations at scale `2N`, and
  `μ(P(a; 2N)) ≤ 4^r μ(P(a; N))`), so two of them in `[-N, N]` are close.
* `lowest_terms`, `thirdCoords_card_le`, `prop34_comm`, `card_small_relation`,
  `card_small_rational` (session 6): Tao's Proposition 3.4, reduction to lowest terms
  `a' vₖ = n' v₀` ((3.20), (3.25)), its commensurable case in the form `|n'| ≪ A₁ (|hᵢ| + |hⱼ|)`
  for every `k` satisfying the Prop. 3.3 hypothesis, and the two exceptional-set counts
  (`≤ A (2B+1)²` and `≤ A (2B+1)` indices with small relations, using distinct velocities).
* `ap_density`, `forbidden_gap`, `mem_thirdCoords`, `thirdCoords_red`, `incomm_arith`,
  `prop34_incomm`, `prop34`, `prop34_of_pair` (session 7): the incommensurable cases
  `H = max(|hᵢ|, |hⱼ|) ≥ 8N` in one argument (Tao's moderate and high cases together): the
  third coordinates `a' t` have `|t| ≤ N(|hᵢ|+|hⱼ|)/|n'|`, and no two differ by `j s` with
  `2N/B < j < (H - 2N)/B` (`B` the size of the Prop. 3.3 coefficients), so there are
  `≤ 48 N²/|n'| + O(A₁ N / B)` of them. Outside `≤ A₁ (2B₁+1)²` exceptions (`B₁ ≫ A₁²`),
  every `k` then has `a' vₖ = n' v₀`, `a' ≪ A₁`, `|n'| ≪ A₁ N` (Tao (3.18)-(3.20)).
* `union_excess`, `card_paired_le`, `m2_ge_of_rational`, `majorArc`, `majorArc_subset`,
  `measureReal_majorArc`, `majorArc_subset_pair`, `m2_ge_of_common_factor`,
  `card_le_partnered_add` (session 9): the sieve-free half of Tao's final union-bound step
  ((3.31)-(3.37)). Under coverage `∑_{k ∈ S} m(B_k ∩ ⋃_{l ≠ k} B_l) ≤ 2(2nδ - 1)`; two indices
  with `a vₖ = a' v_l` (repeated numerators, Tao's `K₁`) overlap in measure `≥ 2δ/A`; two indices
  whose lowest-terms numerators share a factor `p` (Tao's `K₂`) overlap in a major arc of measure
  `2(p - 1)η`; and all but `#P` of the indices with a factor in `P` have such a partner.
  (Disjointness of arcs for different primes is not needed: one arc per index suffices.)
* `tao_2017_of_taoCore`: the verbatim upstream statement from one named hypothesis, `TaoCore`
  (the arithmetic part of Section 3: Props 3.3-3.4, major arcs and the sieve bound).

`TaoCore` itself is proved in `FormalConjecturesProofs.LonelyRunnerTaoCore` (with the medium-prime
sieve of `LonelyRunnerSieve` and the Mertens estimates of `LonelyRunnerMertens`), which also
states `lonely_runner_conjecture.variants.tao_2017` with no hypotheses.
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

lemma dist_zsmul_le (m : ℤ) (x : T) : dist (m • x : T) 0 ≤ |(m : ℝ)| * dist x 0 := by
  rw [dist_zero_right, dist_zero_right]
  have := norm_zsmul_le m x
  rwa [Int.norm_eq_abs] at this

/-- Rank-two Bohr sets of commensurable frequencies `a = h₁ g`, `b = h₂ g` contain the rank-one
Bohr set `B(g; δ/K)` once `|h₁|, |h₂| ≤ K`. -/
lemma bohr_of_dvd_subset {g h₁ h₂ : ℤ} {K δ : ℝ} (hK : 0 < K) (h1 : |(h₁ : ℝ)| ≤ K)
    (h2 : |(h₂ : ℝ)| ≤ K) :
    bohr g (δ / K) ⊆ bohr (h₁ * g) δ ∩ bohr (h₂ * g) δ := by
  intro t ht
  have key : ∀ h : ℤ, |(h : ℝ)| ≤ K → t ∈ bohr (h * g) δ := fun h hh => by
    show dist ((h * g) • t : T) 0 ≤ δ
    rw [mul_zsmul]
    refine (dist_zsmul_le h _).trans ?_
    have ht' : dist (g • t : T) 0 ≤ δ / K := ht
    calc |(h : ℝ)| * dist (g • t : T) 0 ≤ K * (δ / K) :=
          mul_le_mul hh ht' dist_nonneg hK.le
      _ = δ := by field_simp
  exact ⟨key h₁ h1, key h₂ h2⟩

/-- **Rank-two Bohr lower bound with height.** For `a = h₁ g`, `b = h₂ g` with `g ≠ 0` and
`|h₁|, |h₂| ≤ K`: `m(B(a, b; δ, δ)) ≥ 2δ/K` (when `δ/K ≤ 1/2`). Together with
`bohr_lower_rank_two` this is the lower half of Tao's Lemma 2.2 in rank two,
`m(B(vᵢ, vⱼ; δ, δ)) ≫ δ² (1 + 1/(δH))`. -/
theorem bohr_lower_rank_two_height {g h₁ h₂ : ℤ} (hg : g ≠ 0) {K δ : ℝ} (hK : 0 < K)
    (h1 : |(h₁ : ℝ)| ≤ K) (h2 : |(h₂ : ℝ)| ≤ K) (hδ : 0 ≤ δ) (hδK : δ / K ≤ 1 / 2) :
    2 * δ / K ≤ (volume : Measure T).real (bohr (h₁ * g) δ ∩ bohr (h₂ * g) δ) := by
  have hsub := bohr_of_dvd_subset (g := g) (δ := δ) hK h1 h2
  have := measureReal_mono (μ := (volume : Measure T)) hsub
  rw [measureReal_bohr hg (by positivity) hδK] at this
  calc 2 * δ / K = 2 * (δ / K) := by ring
    _ ≤ _ := this

end BohrLower

/-! ### Bohr sets: upper bound by the number of relations (Tao, Lemma 2.2, upper half) -/

section BohrUpper

lemma integral_fourier (n : ℤ) : ∫ t : T, fourier n t = if n = 0 then 1 else 0 := by
  have h := congr_fun (fourierCoeff_fourier (T := 1) n) 0
  rw [fourierCoeff, AddCircle.integral_haarAddCircle] at h
  simp only [neg_zero, fourier_zero, one_smul, inv_one] at h
  rw [h]; by_cases hn : n = 0 <;> simp [hn, eq_comm]

lemma integrable_fourier (n : ℤ) : Integrable (fun t : T => fourier n t) :=
  (fourier n).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma fourier_zsmul (m a : ℤ) (t : T) : fourier m (a • t) = fourier (m * a) t := by
  rw [fourier_apply, fourier_apply, mul_smul]

lemma fourier_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ) (t : T) :
    ∏ i ∈ s, fourier (f i) t = fourier (∑ i ∈ s, f i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, fourier_add]

/-- The Dirichlet kernel `S_N(x) = ∑_{k=0}^{N} e(kx)`. -/
noncomputable def dirichlet (N : ℕ) (x : T) : ℂ := ∑ k ∈ Finset.range (N + 1), fourier (k : ℤ) x

lemma continuous_dirichlet (N : ℕ) : Continuous (dirichlet N) :=
  continuous_finsetSum _ fun k _ => (fourier (k : ℤ)).continuous

lemma exists_rep_small (x : T) : ∃ s : ℝ, (s : T) = x ∧ |s| = ‖x‖ := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
  refine ⟨r - round r, ?_, ?_⟩
  · rw [QuotientAddGroup.eq]
    have : -(r - (round r : ℝ)) + r = ((round r : ℤ) : ℝ) * 1 := by ring
    rw [this]
    exact AddSubgroup.mem_zmultiples_iff.2 ⟨round r, by simp⟩
  · change |r - round r| = ‖((r : ℝ) : T)‖
    rw [AddCircle.norm_eq]; simp

/-- Near the origin the Dirichlet kernel is large: `‖S_N(x)‖ ≥ (N+1)/2` for
`‖x‖ ≤ 1/(8(N+1))`. -/
lemma dirichlet_lower (N : ℕ) (x : T) (hx : ‖x‖ ≤ 1 / (8 * ((N : ℝ) + 1))) :
    ((N : ℝ) + 1) / 2 ≤ ‖dirichlet N x‖ := by
  obtain ⟨s, rfl, hs⟩ := exists_rep_small x
  rw [← hs] at hx
  have hN : (0 : ℝ) < N + 1 := by positivity
  have hre : ∀ k ∈ Finset.range (N + 1), (1 : ℝ) / 2 ≤ (fourier (k : ℤ) (s : T)).re := by
    intro k hk
    have hk' : (k : ℝ) ≤ N := by
      have := Finset.mem_range.1 hk; exact_mod_cast Nat.lt_succ_iff.1 this
    rw [fourier_coe_apply]
    have : 2 * (Real.pi : ℂ) * Complex.I * ((k : ℤ) : ℂ) * (s : ℂ) / ((1 : ℝ) : ℂ) =
        ((2 * Real.pi * k * s : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.exp_ofReal_mul_I_re]
    have hθ : |2 * Real.pi * k * s| ≤ 1 := by
      have hpi := Real.pi_lt_d2
      have hpi0 := Real.pi_pos
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi * k)]
      have hk2 : (k : ℝ) / (N + 1) ≤ 1 := by rw [div_le_one hN]; linarith
      calc 2 * Real.pi * k * |s| ≤ 2 * Real.pi * k * (1 / (8 * ((N : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left hx (by positivity)
        _ = Real.pi / 4 * ((k : ℝ) / (N + 1)) := by field_simp; ring
        _ ≤ Real.pi / 4 * 1 := mul_le_mul_of_nonneg_left hk2 (by positivity)
        _ ≤ 1 := by linarith
    have := Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi * k * s)
    have h2 : (2 * Real.pi * k * s) ^ 2 ≤ 1 := by
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hθ
    linarith
  calc ((N : ℝ) + 1) / 2 = ∑ _k ∈ Finset.range (N + 1), (1 : ℝ) / 2 := by
        simp; ring
    _ ≤ ∑ k ∈ Finset.range (N + 1), (fourier (k : ℤ) (s : T)).re := Finset.sum_le_sum hre
    _ = (dirichlet N s).re := by rw [dirichlet, Complex.re_sum]
    _ ≤ ‖dirichlet N s‖ := Complex.re_le_norm _

/-- The number of relations `∑ⱼ mⱼ aⱼ = 0` with `|mⱼ| ≤ N`: the multiplicity of the
generalised progression `P(a; N, …, N)` (Tao, §2). -/
def relCount {r : ℕ} (a : Fin r → ℤ) (N : ℕ) : ℕ :=
  ((Fintype.piFinset fun _ : Fin r => Finset.Icc (-(N : ℤ)) N).filter
    (fun m => ∑ j, m j * a j = 0)).card

lemma pairCount_le {r : ℕ} (a : Fin r → ℤ) (N : ℕ) :
    (((Fintype.piFinset fun _ : Fin r => Finset.range (N + 1)) ×ˢ
      (Fintype.piFinset fun _ : Fin r => Finset.range (N + 1))).filter
      (fun p => ∑ j, (p.1 j : ℤ) * a j = ∑ j, (p.2 j : ℤ) * a j)).card ≤
      (N + 1) ^ r * relCount a N := by
  classical
  set B := Fintype.piFinset fun _ : Fin r => Finset.range (N + 1)
  rw [Finset.card_filter, Finset.sum_product]
  have hinner : ∀ k ∈ B, (∑ l ∈ B, if ∑ j, (k j : ℤ) * a j = ∑ j, (l j : ℤ) * a j then 1 else 0)
      ≤ relCount a N := by
    intro k hk
    rw [← Finset.card_filter]
    refine Finset.card_le_card_of_injOn (fun l j => (k j : ℤ) - l j) ?_ ?_
    · intro l hl
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hl
      simp only [Finset.coe_filter, Fintype.mem_piFinset, Finset.mem_Icc, Set.mem_ofPred_eq]
      refine ⟨fun j => ?_, ?_⟩
      · have h1 := Finset.mem_range.1 (Fintype.mem_piFinset.1 hk j)
        have h2 := Finset.mem_range.1 (Fintype.mem_piFinset.1 hl.1 j)
        constructor <;> omega
      · simp only [sub_mul, Finset.sum_sub_distrib]; rw [hl.2]; ring
    · intro l₁ _ l₂ _ h
      funext j
      have := congr_fun h j
      simp only at this
      omega
  calc _ ≤ ∑ _k ∈ B, relCount a N := Finset.sum_le_sum hinner
    _ = (N + 1) ^ r * relCount a N := by
      rw [Finset.sum_const, smul_eq_mul, Fintype.card_piFinset]; simp

/-- The product `P(t) = ∏ⱼ S_N(aⱼ t)`. -/
noncomputable def dirProd {r : ℕ} (a : Fin r → ℤ) (N : ℕ) (t : T) : ℂ :=
  ∏ j, dirichlet N (a j • t)

lemma dirProd_eq {r : ℕ} (a : Fin r → ℤ) (N : ℕ) (t : T) :
    dirProd a N t = ∑ k ∈ Fintype.piFinset (fun _ : Fin r => Finset.range (N + 1)),
      fourier (∑ j, (k j : ℤ) * a j) t := by
  simp_rw [dirProd, dirichlet, fourier_zsmul]
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [fourier_finset_sum]

lemma norm_sq_dirProd {r : ℕ} (a : Fin r → ℤ) (N : ℕ) (t : T) :
    ‖dirProd a N t‖ ^ 2 = (∑ k ∈ Fintype.piFinset (fun _ : Fin r => Finset.range (N + 1)),
      ∑ l ∈ Fintype.piFinset (fun _ : Fin r => Finset.range (N + 1)),
        fourier (∑ j, (k j : ℤ) * a j - ∑ j, (l j : ℤ) * a j) t).re := by
  have h : ‖dirProd a N t‖ ^ 2 = (dirProd a N t * (starRingEnd ℂ) (dirProd a N t)).re := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [h, dirProd_eq, map_sum, Finset.sum_mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [← fourier_neg, ← fourier_add, sub_eq_add_neg]

lemma integral_norm_sq_dirProd {r : ℕ} (a : Fin r → ℤ) (N : ℕ) :
    ∫ t, ‖dirProd a N t‖ ^ 2 =
      ((((Fintype.piFinset fun _ : Fin r => Finset.range (N + 1)) ×ˢ
        (Fintype.piFinset fun _ : Fin r => Finset.range (N + 1))).filter
        (fun p => ∑ j, (p.1 j : ℤ) * a j = ∑ j, (p.2 j : ℤ) * a j)).card : ℝ) := by
  simp_rw [norm_sq_dirProd]
  have h := integral_re (μ := (volume : Measure T)) (integrable_finsetSum
    (Fintype.piFinset fun _ : Fin r => Finset.range (N + 1)) fun k _ => integrable_finsetSum
      (Fintype.piFinset fun _ : Fin r => Finset.range (N + 1)) fun l _ =>
        integrable_fourier (∑ j, (k j : ℤ) * a j - ∑ j, (l j : ℤ) * a j))
  refine h.trans ?_
  rw [RCLike.re_to_complex, integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
    integrable_fourier _]
  simp_rw [integral_finsetSum _ fun l _ => integrable_fourier _, integral_fourier, sub_eq_zero]
  rw [Finset.card_filter, Finset.sum_product]
  push_cast
  simp only [Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  split_ifs <;> simp

/-- **Bohr upper bound via multiplicities** (Tao, Lemma 2.2, upper direction, any rank). For
`δ ≤ 1/(8(N+1))`: `m(B(a₁, …, a_r; δ)) ≤ (4/(N+1))^r · #{m ∈ [-N, N]^r : ∑ mⱼ aⱼ = 0}`. -/
theorem bohr_upper {r : ℕ} (a : Fin r → ℤ) (N : ℕ) {δ : ℝ}
    (hδ : δ ≤ 1 / (8 * ((N : ℝ) + 1))) :
    (volume : Measure T).real (⋂ j, bohr (a j) δ) ≤ (4 / ((N : ℝ) + 1)) ^ r * relCount a N := by
  have hN : (0 : ℝ) < N + 1 := by positivity
  set c : ℝ := (4 / ((N : ℝ) + 1) ^ 2) ^ r
  have hmeas : MeasurableSet (⋂ j, bohr (a j) δ) := MeasurableSet.iInter fun j => by
    have : bohr (a j) δ = (fun t : T => a j • t) ⁻¹' Metric.closedBall 0 δ := by
      ext t; simp [bohr, Metric.mem_closedBall]
    rw [this]
    exact (continuous_const_smul _).measurable Metric.isClosed_closedBall.measurableSet
  have hcont : Continuous fun t => ‖dirProd a N t‖ ^ 2 :=
    ((continuous_finsetProd _ fun j _ =>
      (continuous_dirichlet N).comp (continuous_const_smul _)).norm).pow 2
  have hint : Integrable (fun t => ‖dirProd a N t‖ ^ 2) (volume : Measure T) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpt : ∀ t, (⋂ j, bohr (a j) δ).indicator (1 : T → ℝ) t ≤ c * ‖dirProd a N t‖ ^ 2 := by
    intro t
    by_cases ht : t ∈ ⋂ j, bohr (a j) δ
    · rw [Set.indicator_of_mem ht, Pi.one_apply]
      have hlow : ∀ j ∈ Finset.univ, ((N : ℝ) + 1) / 2 ≤ ‖dirichlet N (a j • t)‖ := by
        intro j _
        refine dirichlet_lower N _ ?_
        have := Set.mem_iInter.1 ht j
        simp only [bohr, Set.mem_ofPred_eq, dist_zero_right] at this
        linarith
      have hprod : (((N : ℝ) + 1) / 2) ^ r ≤ ‖dirProd a N t‖ := by
        rw [dirProd, norm_prod]
        have := Finset.prod_le_prod₀ (fun j _ => by positivity) hlow
        simpa [div_pow] using this
      have hsq : ((((N : ℝ) + 1) / 2) ^ r) ^ 2 ≤ ‖dirProd a N t‖ ^ 2 :=
        pow_le_pow_left₀ (by positivity) hprod 2
      have hc1 : c * ((((N : ℝ) + 1) / 2) ^ r) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm r 2, pow_mul]
        simp only [c]
        rw [← mul_pow]
        have : 4 / ((N : ℝ) + 1) ^ 2 * (((N : ℝ) + 1) / 2) ^ 2 = 1 := by field_simp; ring
        rw [this, one_pow]
      calc (1 : ℝ) = c * ((((N : ℝ) + 1) / 2) ^ r) ^ 2 := hc1.symm
        _ ≤ c * ‖dirProd a N t‖ ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
    · rw [Set.indicator_of_notMem ht]; positivity
  have hpc := pairCount_le a N
  calc (volume : Measure T).real (⋂ j, bohr (a j) δ)
      = ∫ t, (⋂ j, bohr (a j) δ).indicator (1 : T → ℝ) t := (integral_indicator_one hmeas).symm
    _ ≤ ∫ t, c * ‖dirProd a N t‖ ^ 2 :=
        integral_mono ((integrable_const (1 : ℝ)).indicator hmeas) (hint.const_mul c) hpt
    _ = c * _ := by rw [integral_const_mul, integral_norm_sq_dirProd]
    _ ≤ c * (((N + 1) ^ r * relCount a N : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hpc) (by positivity)
    _ = (4 / ((N : ℝ) + 1)) ^ r * relCount a N := by
        simp only [c]; push_cast
        rw [← mul_assoc, ← mul_pow]
        congr 2; field_simp

end BohrUpper

/-! ### Rank-two relation count (input to Tao, Prop. 3.3) -/

section RankTwo

/-- With `u h₁ + w h₂ = 1`, every relation `m₀ h₁ + m₁ h₂ = 0` is `k • (h₂, -h₁)` with
`k = w m₀ - u m₁`. -/
lemma coprime_relation {h₁ h₂ u w m₀ m₁ : ℤ} (hc : u * h₁ + w * h₂ = 1)
    (h : m₀ * h₁ + m₁ * h₂ = 0) :
    m₀ = (w * m₀ - u * m₁) * h₂ ∧ m₁ = -((w * m₀ - u * m₁) * h₁) := by
  constructor
  · linear_combination (-m₀) * hc + u * h
  · linear_combination w * h - m₁ * hc

/-- **Rank-two relation count.** For `a = h₁ g`, `b = h₂ g` with `g ≠ 0` and `h₁, h₂` coprime,
the relations `m₀ a + m₁ b = 0` with `|mᵢ| ≤ N` are the multiples `k (h₂, -h₁)` with
`|k| max(|h₁|, |h₂|) ≤ N`, so there are at most `2N / max(|h₁|, |h₂|) + 1` of them. -/
theorem relCount_rank_two {g h₁ h₂ : ℤ} (hg : g ≠ 0) (hc : IsCoprime h₁ h₂) (N : ℕ) :
    (relCount ![h₁ * g, h₂ * g] N : ℝ) ≤ 2 * N / (max |h₁| |h₂| : ℤ) + 1 := by
  obtain ⟨u, w, huw⟩ := hc
  set M : ℤ := max |h₁| |h₂| with hMdef
  have hM : 0 < M := by
    by_contra hle
    push Not at hle
    have h1 : h₁ = 0 := abs_nonpos_iff.1 (le_trans (le_max_left _ _) hle)
    have h2 : h₂ = 0 := abs_nonpos_iff.1 (le_trans (le_max_right _ _) hle)
    rw [h1, h2] at huw; simp at huw
  set q : ℤ := (N : ℤ) / M with hqdef
  have hq0 : 0 ≤ q := Int.ediv_nonneg (by positivity) hM.le
  have hcard : relCount ![h₁ * g, h₂ * g] N ≤ (Finset.Icc (-q) q).card := by
    unfold relCount
    refine Finset.card_le_card_of_injOn (fun m => w * m 0 - u * m 1) ?_ ?_
    · intro m hm
      simp only [Finset.coe_filter, Fintype.mem_piFinset, Finset.mem_Icc,
        Set.mem_ofPred_eq] at hm
      obtain ⟨hbox, hsum⟩ := hm
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at hsum
      have hrel : m 0 * h₁ + m 1 * h₂ = 0 := by
        have : (m 0 * h₁ + m 1 * h₂) * g = 0 := by linear_combination hsum
        exact (mul_eq_zero.1 this).resolve_right hg
      obtain ⟨e0, e1⟩ := coprime_relation huw hrel
      set k := w * m 0 - u * m 1
      have hb0 : |m 0| ≤ N := abs_le.2 (hbox 0)
      have hb1 : |m 1| ≤ N := abs_le.2 (hbox 1)
      have hk2 : |k| * |h₂| ≤ N := by rw [← abs_mul, ← e0]; exact hb0
      have hk1 : |k| * |h₁| ≤ N := by rw [← abs_mul, ← abs_neg, ← e1]; exact hb1
      have hkM : |k| * M ≤ N := by
        rcases max_choice |h₁| |h₂| with h | h
        · rw [hMdef, h]; exact hk1
        · rw [hMdef, h]; exact hk2
      have hkq : |k| ≤ q := (Int.le_ediv_iff_mul_le hM).2 hkM
      simp only [Finset.coe_Icc, Set.mem_Icc]
      exact ⟨by linarith [neg_abs_le k], le_trans (le_abs_self k) hkq⟩
    · intro m hm m' hm' hk
      simp only [Finset.coe_filter, Fintype.mem_piFinset, Finset.mem_Icc,
        Set.mem_ofPred_eq] at hm hm'
      have rel : ∀ x : Fin 2 → ℤ, (∑ j, x j * ![h₁ * g, h₂ * g] j = 0) →
          x 0 * h₁ + x 1 * h₂ = 0 := by
        intro x hx
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one] at hx
        have : (x 0 * h₁ + x 1 * h₂) * g = 0 := by linear_combination hx
        exact (mul_eq_zero.1 this).resolve_right hg
      obtain ⟨a0, a1⟩ := coprime_relation huw (rel m hm.2)
      obtain ⟨b0, b1⟩ := coprime_relation huw (rel m' hm'.2)
      simp only at hk
      funext j
      fin_cases j
      · simp only [Fin.zero_eta, Fin.isValue]; rw [a0, b0, hk]
      · simp only [Fin.mk_one, Fin.isValue]; rw [a1, b1, hk]
  rw [Int.card_Icc] at hcard
  have hc2 : (relCount ![h₁ * g, h₂ * g] N : ℤ) ≤ 2 * q + 1 := by
    have : (q + 1 - -q).toNat = 2 * q + 1 := by omega
    have h := (Int.ofNat_le.2 hcard)
    rw [Int.ofNat_toNat] at h
    omega
  have hqM : q * M ≤ N := Int.ediv_mul_le _ hM.ne'
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hqr : (q : ℝ) ≤ N / M := by
    rw [le_div_iff₀ hMr]; exact_mod_cast hqM
  have : (relCount ![h₁ * g, h₂ * g] N : ℝ) ≤ 2 * q + 1 := by exact_mod_cast hc2
  calc _ ≤ 2 * (q : ℝ) + 1 := this
    _ ≤ 2 * ((N : ℝ) / M) + 1 := by linarith
    _ = 2 * N / (M : ℝ) + 1 := by ring

/-- **Rank-two Bohr upper bound with height** (Tao, Lemma 2.2 upper, rank 2, in the form used for
Prop. 3.3): for `a = h₁ g`, `b = h₂ g` with `h₁, h₂` coprime and `δ ≤ 1/(8(N+1))`,
`m(B(a, b; δ)) ≤ (4/(N+1))² (2N / max(|h₁|, |h₂|) + 1)`. -/
theorem bohr_upper_rank_two_height {g h₁ h₂ : ℤ} (hg : g ≠ 0) (hc : IsCoprime h₁ h₂) (N : ℕ)
    {δ : ℝ} (hδ : δ ≤ 1 / (8 * ((N : ℝ) + 1))) :
    (volume : Measure T).real (bohr (h₁ * g) δ ∩ bohr (h₂ * g) δ) ≤
      (4 / ((N : ℝ) + 1)) ^ 2 * (2 * N / (max |h₁| |h₂| : ℤ) + 1) := by
  have hI : (⋂ j, bohr (![h₁ * g, h₂ * g] j) δ) = bohr (h₁ * g) δ ∩ bohr (h₂ * g) δ := by
    ext t; simp [Set.mem_iInter, Fin.forall_fin_two]
  have h := bohr_upper ![h₁ * g, h₂ * g] N hδ
  rw [hI] at h
  refine h.trans (mul_le_mul_of_nonneg_left (relCount_rank_two hg hc N) (by positivity))

end RankTwo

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

/-! ### Dyadic step (Tao (3.10)-(3.12), rung R3) -/

section DyadicStep

/-- The dyadic class `2^{-(l+1)} < x ≤ 2^{-l}` of `x ∈ (2^{-(L+1)}, 1]`. -/
lemma exists_dyadic_class {x : ℝ} (hx1 : x ≤ 1) {L : ℕ} (hL : (2:ℝ)⁻¹ ^ (L + 1) < x) :
    ∃ l ∈ Finset.range (L + 1), (2:ℝ)⁻¹ ^ (l + 1) < x ∧ x ≤ (2:ℝ)⁻¹ ^ l := by
  classical
  have hex : ∃ l, (2:ℝ)⁻¹ ^ (l + 1) < x := ⟨L, hL⟩
  refine ⟨Nat.find hex, Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.find_min' hex hL)),
    Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
  · rw [h]; simpa using hx1
  · have := Nat.find_min hex (Nat.sub_lt h one_pos)
    have e : Nat.find hex - 1 + 1 = Nat.find hex := by omega
    rw [not_lt, e] at this
    exact this

/-- **Dyadic pigeonhole** (Tao (3.10)-(3.11)). If `0 ≤ rₖ ≤ 1`, `∑ₖ rₖ ≥ S > 0` and
`#s ≤ 2^L S`, then some dyadic class `2^{-(l+1)} < rₖ ≤ 2^{-l}` with `l ≤ L` has at least
`2^l S / (2(L+1))` members. -/
theorem dyadic_pigeonhole {ι : Type*} (s : Finset ι) (r : ι → ℝ) (hr0 : ∀ k ∈ s, 0 ≤ r k)
    (hr1 : ∀ k ∈ s, r k ≤ 1) {S : ℝ} (hS : 0 < S) (hsum : S ≤ ∑ k ∈ s, r k) (L : ℕ)
    (hL : (s.card : ℝ) ≤ 2 ^ L * S) :
    ∃ l ∈ Finset.range (L + 1), (2:ℝ) ^ l * S / (2 * (L + 1)) ≤
      ((s.filter fun k => (2:ℝ)⁻¹ ^ (l + 1) < r k ∧ r k ≤ (2:ℝ)⁻¹ ^ l).card : ℝ) := by
  classical
  by_contra hcon
  push Not at hcon
  set C : ℕ → Finset ι := fun l => s.filter fun k => (2:ℝ)⁻¹ ^ (l + 1) < r k ∧ r k ≤ (2:ℝ)⁻¹ ^ l
  set D : Finset ι := s.filter fun k => r k ≤ (2:ℝ)⁻¹ ^ (L + 1)
  have hL1 : (0:ℝ) < 2 * (L + 1) := by positivity
  -- each class carries little mass
  have hCl : ∀ l ∈ Finset.range (L + 1), ∑ k ∈ C l, r k < S / (2 * (L + 1)) := fun l hl => by
    have h1 : ∑ k ∈ C l, r k ≤ ∑ k ∈ C l, (2:ℝ)⁻¹ ^ l :=
      Finset.sum_le_sum fun k hk => (Finset.mem_filter.1 hk).2.2
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have h2 := hcon l hl
    have hp : (0:ℝ) < (2:ℝ)⁻¹ ^ l := by positivity
    have h3 : (2:ℝ)⁻¹ ^ l * ((2:ℝ) ^ l * S / (2 * (L + 1))) = S / (2 * (L + 1)) := by
      rw [← mul_div_assoc, ← mul_assoc, ← mul_pow]; norm_num
    calc ∑ k ∈ C l, r k ≤ ((C l).card : ℝ) * (2:ℝ)⁻¹ ^ l := h1
      _ < ((2:ℝ) ^ l * S / (2 * (L + 1))) * (2:ℝ)⁻¹ ^ l := mul_lt_mul_of_pos_right h2 hp
      _ = S / (2 * (L + 1)) := by rw [mul_comm]; exact h3
  have hD : ∑ k ∈ D, r k ≤ S / 2 := by
    have h1 : ∑ k ∈ D, r k ≤ ∑ k ∈ D, (2:ℝ)⁻¹ ^ (L + 1) :=
      Finset.sum_le_sum fun k hk => (Finset.mem_filter.1 hk).2
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have hcard : (D.card : ℝ) ≤ s.card := by exact_mod_cast Finset.card_filter_le _ _
    have h3 : (2:ℝ)⁻¹ ^ (L + 1) * (2 ^ L * S) = S / 2 := by
      rw [pow_succ, mul_comm ((2:ℝ)⁻¹ ^ L), mul_assoc, ← mul_assoc ((2:ℝ)⁻¹ ^ L), ← mul_pow]
      norm_num; ring
    have hp : (0:ℝ) < (2:ℝ)⁻¹ ^ (L + 1) := by positivity
    nlinarith
  -- every term is covered by a class or by `D`
  have hpt : ∀ k ∈ s, r k ≤ ∑ l ∈ Finset.range (L + 1), Set.indicator (C l : Set ι) r k + Set.indicator (D : Set ι) r k :=
    fun k hk => by
    have hnn : ∀ l ∈ Finset.range (L + 1), 0 ≤ Set.indicator (C l : Set ι) r k := fun l _ =>
      Set.indicator_nonneg (fun k hk => hr0 k (Finset.mem_filter.1 hk).1) _
    have hDnn : 0 ≤ Set.indicator (D : Set ι) r k :=
      Set.indicator_nonneg (fun k hk => hr0 k (Finset.mem_filter.1 hk).1) _
    by_cases hsm : r k ≤ (2:ℝ)⁻¹ ^ (L + 1)
    · have : Set.indicator (D : Set ι) r k = r k := Set.indicator_of_mem (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hk, hsm⟩)) _
      linarith [Finset.sum_nonneg hnn]
    · push Not at hsm
      obtain ⟨l, hl, hlo, hhi⟩ := exists_dyadic_class (hr1 k hk) hsm
      have : Set.indicator (C l : Set ι) r k = r k := Set.indicator_of_mem (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hk, hlo, hhi⟩)) _
      have := Finset.single_le_sum hnn hl
      linarith
  have htot : ∑ k ∈ s, r k ≤ ∑ l ∈ Finset.range (L + 1), ∑ k ∈ C l, r k + ∑ k ∈ D, r k := by
    refine (Finset.sum_le_sum hpt).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_comm]
    congr 1
    · refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_indicator_subset _ (Finset.filter_subset _ _)]
    · rw [Finset.sum_indicator_subset _ (Finset.filter_subset _ _)]
  have hsumC : ∑ l ∈ Finset.range (L + 1), ∑ k ∈ C l, r k < S / 2 := by
    calc _ < ∑ l ∈ Finset.range (L + 1), S / (2 * (L + 1)) :=
          Finset.sum_lt_sum_of_nonempty ⟨0, by simp⟩ hCl
      _ = S / 2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; field_simp
  linarith

lemma m3_le_m2 {n : ℕ} (v : Fin n → ℤ) (δ : ℝ) (i j k : Fin n) : m3 v δ i j k ≤ m2 v δ i j :=
  measureReal_mono inter_subset_left

lemma m3_nonneg {n : ℕ} (v : Fin n → ℤ) (δ : ℝ) (i j k : Fin n) : 0 ≤ m3 v δ i j k :=
  measureReal_nonneg

/-- **Rank-two Bohr lower bound in multiplicity form** (Tao, Lemma 2.2, lower direction, rank
two): for `a ≠ 0` and `8(N+1)δ ≤ 1`, `δ² μ(P(a, b; N)) ≤ 5 m(B(a, b; δ))`, where
`μ = relCount`. Write `a = h₁ g`, `b = h₂ g` with `g = gcd(a, b)`; then combine
`relCount_rank_two` with `bohr_lower_rank_two` and `bohr_lower_rank_two_height`. -/
theorem m2_ge_relCount {a b : ℤ} (ha : a ≠ 0) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1 / 2) (N : ℕ) (hN : 8 * ((N : ℝ) + 1) * δ ≤ 1) :
    δ ^ 2 * relCount ![a, b] N ≤ 5 * (volume : Measure T).real (bohr a δ ∩ bohr b δ) := by
  set g : ℤ := (Int.gcd a b : ℤ) with hg_def
  have hgpos : 0 < Int.gcd a b := Int.gcd_pos_of_ne_zero_left b ha
  have hg : g ≠ 0 := by rw [hg_def]; exact_mod_cast hgpos.ne'
  set h₁ := a / g
  set h₂ := b / g
  have ha' : a = h₁ * g := (Int.ediv_mul_cancel (Int.gcd_dvd_left a b)).symm
  have hb' : b = h₂ * g := (Int.ediv_mul_cancel (Int.gcd_dvd_right a b)).symm
  have hc : IsCoprime h₁ h₂ :=
    Int.isCoprime_iff_gcd_eq_one.2 (Int.gcd_div_gcd_div_gcd hgpos)
  have hh₁ : h₁ ≠ 0 := by rintro h; rw [h, zero_mul] at ha'; exact ha ha'
  set M : ℤ := max |h₁| |h₂|
  have hM1 : (1 : ℝ) ≤ M := by
    have : 1 ≤ |h₁| := Int.one_le_abs hh₁
    exact_mod_cast this.trans (le_max_left _ _)
  have hMpos : (0 : ℝ) < M := by linarith
  have hab1 : |(h₁ : ℝ)| ≤ M := by
    have : |h₁| ≤ M := le_max_left _ _
    rw [← Int.cast_abs]; exact_mod_cast this
  have hab2 : |(h₂ : ℝ)| ≤ M := by
    have : |h₂| ≤ M := le_max_right _ _
    rw [← Int.cast_abs]; exact_mod_cast this
  have hrel := relCount_rank_two hg hc N
  rw [ha', hb']
  set m := (volume : Measure T).real (bohr (h₁ * g) δ ∩ bohr (h₂ * g) δ)
  have hlo1 : δ ^ 2 / 4 ≤ m := bohr_lower_rank_two _ _ hδ (by linarith)
  have hlo2 : 2 * δ / M ≤ m :=
    bohr_lower_rank_two_height hg hMpos hab1 hab2 hδ.le
      ((div_le_self hδ.le hM1).trans hδ1)
  have hNδ : (N : ℝ) * δ ≤ 1 / 8 := by nlinarith
  have key : δ ^ 2 * (2 * N / M + 1) ≤ (1 / 8) * (2 * δ / M) + δ ^ 2 := by
    have : δ ^ 2 * (2 * N / M) ≤ (1 / 8) * (2 * δ / M) := by
      rw [show δ ^ 2 * (2 * N / M) = 2 * δ / M * (N * δ) by ring,
        mul_comm (1 / 8 : ℝ)]
      exact mul_le_mul_of_nonneg_left hNδ (by positivity)
    nlinarith
  calc δ ^ 2 * (relCount ![h₁ * g, h₂ * g] N : ℝ) ≤ δ ^ 2 * (2 * N / M + 1) :=
        mul_le_mul_of_nonneg_left hrel (by positivity)
    _ ≤ 5 * m := by nlinarith

/-- Rank-three Bohr upper bound for the triple `vᵢ, vⱼ, vₖ`. -/
theorem m3_le_relCount {n : ℕ} (v : Fin n → ℤ) {δ : ℝ} (i j k : Fin n) (N : ℕ)
    (hδ : δ ≤ 1 / (8 * ((N : ℝ) + 1))) :
    m3 v δ i j k ≤ (4 / ((N : ℝ) + 1)) ^ 3 * relCount ![v i, v j, v k] N := by
  have hI : (⋂ l, bohr (![v i, v j, v k] l) δ) = bohr (v i) δ ∩ bohr (v j) δ ∩ bohr (v k) δ := by
    ext t; simp [Set.mem_iInter, Fin.forall_fin_succ, and_assoc]
  have h := bohr_upper ![v i, v j, v k] N hδ
  rw [hI] at h
  exact h

/-- A scale `N` with `N + 1 ≍ 1/(8δ)`. -/
lemma exists_scale {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 16) :
    ∃ N : ℕ, 8 * ((N : ℝ) + 1) * δ ≤ 1 ∧ 1 ≤ 16 * ((N : ℝ) + 1) * δ := by
  set x : ℝ := 1 / (8 * δ)
  have hx2 : 2 ≤ x := by rw [le_div_iff₀ (by positivity)]; linarith
  have hfl : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx2)
  refine ⟨⌊x⌋₊ - 1, ?_, ?_⟩
  · have hc : ((⌊x⌋₊ - 1 : ℕ) : ℝ) + 1 = ⌊x⌋₊ := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hc]
    have := Nat.floor_le (show 0 ≤ x by linarith)
    have h8 : 8 * x * δ = 1 := by simp only [x]; field_simp
    nlinarith
  · have hc : ((⌊x⌋₊ - 1 : ℕ) : ℝ) + 1 = ⌊x⌋₊ := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hc]
    have h1 := Nat.lt_floor_add_one x
    have h2 : (2 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hfl
    have h8 : 8 * x * δ = 1 := by simp only [x]; field_simp
    nlinarith

/-- **Dyadic step** (Tao (3.10)-(3.12)). Let `i, j` carry rank-three mass
`m2 ≤ 5000 e ∑ₖ m3` (the output of `pigeonhole_pair`, `e = 2nδ - 1`), and let `n ≤ 2^L/(5000 e)`.
Then for some dyadic `A₁ = 2^l`, `l ≤ L`, at least `A₁ / (5000 e) / (2(L+1))` indices `k` satisfy
`δ² μ(P(vᵢ, vⱼ; N)) ≤ 10 A₁ (4/(N+1))³ μ(P(vᵢ, vⱼ, vₖ; N))`. -/
theorem dyadic_step {n : ℕ} (v : Fin n → ℤ) (hv : ∀ i, v i ≠ 0) {δ e : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1 / 2) (he : 0 < e) (i j : Fin n)
    (hij : m2 v δ i j ≤ 5000 * e * ∑ k, m3 v δ i j k) (L : ℕ)
    (hL : (n : ℝ) ≤ 2 ^ L / (5000 * e)) (N : ℕ) (hN : 8 * ((N : ℝ) + 1) * δ ≤ 1) :
    ∃ l ∈ Finset.range (L + 1), (2 : ℝ) ^ l / (5000 * e) / (2 * (L + 1)) ≤
      ((Finset.univ.filter fun k => δ ^ 2 * relCount ![v i, v j] N ≤
          10 * 2 ^ l * ((4 / ((N : ℝ) + 1)) ^ 3 * relCount ![v i, v j, v k] N)).card : ℝ) := by
  have hm2 : δ ^ 2 / 4 ≤ m2 v δ i j := bohr_lower_rank_two _ _ hδ (by linarith)
  have hm2pos : 0 < m2 v δ i j := lt_of_lt_of_le (by positivity) hm2
  set S : ℝ := 1 / (5000 * e)
  have hS : 0 < S := by positivity
  set r : Fin n → ℝ := fun k => m3 v δ i j k / m2 v δ i j
  have hsum : S ≤ ∑ k ∈ Finset.univ, r k := by
    simp only [r, ← Finset.sum_div, S]
    rw [div_le_div_iff₀ (by positivity) hm2pos]; linarith
  have hL' : ((Finset.univ : Finset (Fin n)).card : ℝ) ≤ 2 ^ L * S := by
    simp only [Finset.card_univ, Fintype.card_fin, S]; rwa [mul_one_div]
  obtain ⟨l, hl, hcount⟩ := dyadic_pigeonhole Finset.univ r
    (fun k _ => div_nonneg (m3_nonneg v δ i j k) hm2pos.le)
    (fun k _ => (div_le_one hm2pos).2 (m3_le_m2 v δ i j k)) hS hsum L hL'
  refine ⟨l, hl, ?_⟩
  have hδN : δ ≤ 1 / (8 * ((N : ℝ) + 1)) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  refine le_trans (le_of_eq (by simp only [S]; ring)) (hcount.trans ?_)
  refine Nat.cast_le.2 (Finset.card_le_card fun k hk => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  have hlo := hk.1
  simp only [r] at hlo
  rw [lt_div_iff₀ hm2pos] at hlo
  have hrel := m2_ge_relCount (b := v j) (hv i) hδ hδ1 N hN
  have hup := m3_le_relCount v i j k N hδN
  have hp : (2 : ℝ) ^ l * (2 : ℝ)⁻¹ ^ (l + 1) = 1 / 2 := by
    rw [pow_succ, ← mul_assoc, ← mul_pow]; norm_num
  have h2l : (0 : ℝ) < 2 ^ l := by positivity
  calc δ ^ 2 * (relCount ![v i, v j] N : ℝ) ≤ 5 * m2 v δ i j := hrel
    _ = 10 * 2 ^ l * ((2 : ℝ)⁻¹ ^ (l + 1) * m2 v δ i j) := by
        rw [show 10 * 2 ^ l * ((2 : ℝ)⁻¹ ^ (l + 1) * m2 v δ i j) =
          10 * ((2 : ℝ) ^ l * (2 : ℝ)⁻¹ ^ (l + 1)) * m2 v δ i j by ring, hp]; ring
    _ ≤ 10 * 2 ^ l * m3 v δ i j k := by
        apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left hup (by positivity)


/-- **Dyadic step in multiplicity form** (Tao (3.12)): at the scale `N + 1 ≍ 1/(8δ)`, a pair
`i, j` with large rank-three mass has, for some dyadic `A₁ = 2^l ≤ 2^L`, at least
`A₁ / (5000 e) / (2(L+1))` indices `k` with `μ(P(vᵢ, vⱼ; N)) ≤ 2621440 A₁ δ μ(P(vᵢ, vⱼ, vₖ; N))`. -/
theorem dyadic_step_mult {n : ℕ} (v : Fin n → ℤ) (hv : ∀ i, v i ≠ 0) {δ e : ℝ} (hδ : 0 < δ)
    (hδ16 : δ ≤ 1 / 16) (he : 0 < e) (i j : Fin n)
    (hij : m2 v δ i j ≤ 5000 * e * ∑ k, m3 v δ i j k) (L : ℕ)
    (hL : (n : ℝ) ≤ 2 ^ L / (5000 * e)) :
    ∃ N : ℕ, 8 * ((N : ℝ) + 1) * δ ≤ 1 ∧ 1 ≤ 16 * ((N : ℝ) + 1) * δ ∧
      ∃ l ∈ Finset.range (L + 1), (2 : ℝ) ^ l / (5000 * e) / (2 * (L + 1)) ≤
        ((Finset.univ.filter fun k => (relCount ![v i, v j] N : ℝ) ≤
            2621440 * 2 ^ l * δ * relCount ![v i, v j, v k] N).card : ℝ) := by
  obtain ⟨N, hN1, hN2⟩ := exists_scale hδ hδ16
  refine ⟨N, hN1, hN2, ?_⟩
  obtain ⟨l, hl, hc⟩ := dyadic_step v hv hδ (by linarith) he i j hij L hL N hN1
  refine ⟨l, hl, hc.trans (Nat.cast_le.2 (Finset.card_le_card fun k hk => ?_))⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  have hNp : (0 : ℝ) < N + 1 := by positivity
  have h4 : 4 / ((N : ℝ) + 1) ≤ 64 * δ := by
    rw [div_le_iff₀ hNp]; nlinarith
  have h43 : (4 / ((N : ℝ) + 1)) ^ 3 ≤ (64 * δ) ^ 3 :=
    pow_le_pow_left₀ (by positivity) h4 3
  have hμ : (0 : ℝ) ≤ relCount ![v i, v j, v k] N := Nat.cast_nonneg _
  have h2l : (0 : ℝ) < 2 ^ l := by positivity
  have hk' : δ ^ 2 * relCount ![v i, v j] N ≤
      δ ^ 2 * (2621440 * 2 ^ l * δ * relCount ![v i, v j, v k] N) := by
    refine hk.trans (le_of_le_of_eq (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h43 hμ) (by positivity)) (by ring))
  exact le_of_mul_le_mul_left hk' (by positivity)

end DyadicStep

section Prop33

/-- Same block of length `N + 1` forces distance at most `N`. -/
lemma abs_sub_le_of_ediv_eq {x y : ℤ} {K : ℤ} (hK : 0 < K) (h : x / K = y / K) :
    |x - y| ≤ K - 1 := by
  have h1 := Int.ediv_mul_le x hK.ne'
  have h2 := Int.lt_ediv_add_one_mul_self x hK
  have h3 := Int.ediv_mul_le y hK.ne'
  have h4 := Int.lt_ediv_add_one_mul_self y hK
  rw [h] at h1 h2
  rw [abs_le]; constructor <;> nlinarith

/-- **Doubling of the relation count**: `μ(P(a; 2N)) ≤ 4^r μ(P(a; N))`. -/
theorem relCount_double {r : ℕ} (a : Fin r → ℤ) (N : ℕ) :
    relCount a (2 * N) ≤ 4 ^ r * relCount a N := by
  classical
  set S := (Fintype.piFinset fun _ : Fin r => Finset.Icc (-((2 * N : ℕ) : ℤ)) (2 * N : ℕ)).filter
    (fun m => ∑ j, m j * a j = 0)
  set f : (Fin r → ℤ) → (Fin r → ℤ) := fun x j => (x j + 2 * N) / (N + 1)
  have hK : (0 : ℤ) < N + 1 := by positivity
  have himg : S.image f ⊆ Fintype.piFinset fun _ : Fin r => Finset.Icc (0 : ℤ) 3 := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    simp only [S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hx
    simp only [Fintype.mem_piFinset, Finset.mem_Icc, f]
    intro j
    obtain ⟨h1, h2⟩ := hx.1 j
    push_cast at h1 h2
    constructor
    · exact Int.ediv_nonneg (by omega) hK.le
    · rw [Int.ediv_le_iff_le_mul hK]; nlinarith
  have hcard := Finset.card_le_mul_card_image S (relCount a N) (by
    intro y _
    by_cases hne : (S.filter fun x => f x = y).Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne
      have hx₀' := (Finset.mem_filter.1 hx₀)
      unfold relCount
      refine Finset.card_le_card_of_injOn (fun x j => x j - x₀ j) ?_ ?_
      · intro x hx
        have hx' := Finset.mem_filter.1 (Finset.mem_coe.1 hx)
        have hxS := Finset.mem_filter.1 hx'.1
        have hx₀S := Finset.mem_filter.1 hx₀'.1
        simp only [Finset.coe_filter, Fintype.mem_piFinset, Finset.mem_Icc, Set.mem_ofPred_eq]
        refine ⟨fun j => ?_, ?_⟩
        · have he : f x j = f x₀ j := congr_fun (hx'.2.trans hx₀'.2.symm) j
          have := abs_sub_le_of_ediv_eq hK he
          rw [abs_le] at this
          constructor <;> linarith
        · simp only [sub_mul, Finset.sum_sub_distrib]; rw [hxS.2, hx₀S.2]; ring
      · intro x₁ _ x₂ _ h
        funext j
        have := congr_fun h j
        simp only at this
        omega
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne]; simp)
  calc relCount a (2 * N) = S.card := rfl
    _ ≤ relCount a N * (S.image f).card := hcard
    _ ≤ relCount a N * 4 ^ r := by
      refine Nat.mul_le_mul_left _ ((Finset.card_le_card himg).trans ?_)
      rw [Fintype.card_piFinset]; simp
    _ = 4 ^ r * relCount a N := Nat.mul_comm _ _

/-- The third coordinates of rank-three relations: `m₂ ∈ [-N, N]` with
`m₂ c ∈ {m₀ a + m₁ b : |mᵢ| ≤ N}`. -/
def thirdCoords (a b c : ℤ) (N : ℕ) : Finset ℤ :=
  ((Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(N : ℤ)) N).filter
    (fun m => ∑ j, m j * ![a, b, c] j = 0)).image (fun m => m 2)

/-- **Fiber count**: `μ(P(a, b, c; N)) ≤ #{third coordinates} · μ(P(a, b; 2N))`. -/
theorem relCount_three_le (a b c : ℤ) (N : ℕ) :
    relCount ![a, b, c] N ≤ relCount ![a, b] (2 * N) * (thirdCoords a b c N).card := by
  classical
  unfold relCount thirdCoords
  refine Finset.card_le_mul_card_image _ _ ?_
  intro y _
  by_cases hne : (((Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(N : ℤ)) N).filter
      (fun m => ∑ j, m j * ![a, b, c] j = 0)).filter fun x => x 2 = y).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    have hx₀' := Finset.mem_filter.1 hx₀
    have hx₀S := Finset.mem_filter.1 hx₀'.1
    refine Finset.card_le_card_of_injOn (fun x => ![x 0 - x₀ 0, x 1 - x₀ 1]) ?_ ?_
    · intro x hx
      have hx' := Finset.mem_filter.1 (Finset.mem_coe.1 hx)
      have hxS := Finset.mem_filter.1 hx'.1
      simp only [Fintype.mem_piFinset, Finset.mem_Icc] at hxS hx₀S
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hxS hx₀S
      simp only [Finset.coe_filter, Fintype.mem_piFinset, Finset.mem_Icc, Set.mem_ofPred_eq,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Fin.forall_fin_two]
      have h2 : x 2 = x₀ 2 := by rw [hx'.2, hx₀'.2]
      have b0 := hxS.1 0; have b1 := hxS.1 1
      have c0 := hx₀S.1 0; have c1 := hx₀S.1 1
      push_cast
      refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ?_⟩
      have e := hxS.2; have e₀ := hx₀S.2
      rw [h2] at e
      linear_combination e - e₀
    · intro x₁ hx₁ x₂ hx₂ h
      have h1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hx₁)).2
      have h2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hx₂)).2
      have e0 := congr_fun h 0
      have e1 := congr_fun h 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at e0 e1
      funext j
      fin_cases j
      · simp only [Fin.zero_eta, Fin.isValue]; omega
      · simp only [Fin.mk_one, Fin.isValue]; omega
      · simp only [Fin.reduceFinMk, Fin.isValue]; rw [h1, h2]
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne]; simp

/-- **Block pigeonhole**: more than `2N/(D+1) + 1` integers in `[-N, N]` contain two distinct
ones at distance at most `D`. -/
theorem exists_close_pair (M : Finset ℤ) (N D : ℕ) (hM : ∀ m ∈ M, |m| ≤ N)
    (hcard : 2 * N / (D + 1) + 1 < M.card) :
    ∃ m ∈ M, ∃ m' ∈ M, m ≠ m' ∧ |m - m'| ≤ D := by
  have hK : (0 : ℤ) < D + 1 := by positivity
  set q : ℕ := 2 * N / (D + 1) with hqdef
  have hqz : (q : ℤ) = (2 * N : ℤ) / (D + 1) := by rw [hqdef]; push_cast; rfl
  have hmaps : ∀ m ∈ M, (m + N) / (D + 1) ∈ Finset.Icc (0 : ℤ) (q : ℤ) := by
    intro m hm
    have := abs_le.1 (hM m hm)
    rw [Finset.mem_Icc]
    constructor
    · exact Int.ediv_nonneg (by omega) hK.le
    · rw [hqz]
      exact Int.ediv_le_ediv hK (by omega)
  have hlt : (Finset.Icc (0 : ℤ) (q : ℤ)).card < M.card := by
    rw [Int.card_Icc, sub_zero, ← Nat.cast_add_one, Int.toNat_natCast]; exact hcard
  obtain ⟨m, hm, m', hm', hne, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt hmaps
  refine ⟨m, hm, m', hm', hne, ?_⟩
  have := abs_sub_le_of_ediv_eq hK he
  have e : m + N - (m' + N) = m - m' := by ring
  rw [e] at this
  linarith

/-- **Tao's Proposition 3.3, counting form.** If
`16 μ(P(a, b; N)) (⌊2N/(D+1)⌋ + 1) < μ(P(a, b, c; N))`, then
`s c = x a + y b` for some `0 < s ≤ D` and `|x|, |y| ≤ 2N`. -/
theorem prop33_count (a b c : ℤ) (N D : ℕ)
    (h : 16 * relCount ![a, b] N * (2 * N / (D + 1) + 1) < relCount ![a, b, c] N) :
    ∃ s : ℤ, 0 < s ∧ s ≤ D ∧ ∃ x y : ℤ, |x| ≤ 2 * N ∧ |y| ≤ 2 * N ∧ s * c = x * a + y * b := by
  have h3 := relCount_three_le a b c N
  have hd := relCount_double ![a, b] N
  have hM : 2 * N / (D + 1) + 1 < (thirdCoords a b c N).card := by
    by_contra hle
    push Not at hle
    have : relCount ![a, b, c] N ≤ 16 * relCount ![a, b] N * (2 * N / (D + 1) + 1) :=
      calc _ ≤ relCount ![a, b] (2 * N) * (thirdCoords a b c N).card := h3
        _ ≤ (16 * relCount ![a, b] N) * (2 * N / (D + 1) + 1) :=
          Nat.mul_le_mul (by simpa using hd) hle
    omega
  have hbd : ∀ m ∈ thirdCoords a b c N, |m| ≤ N := by
    intro m hm
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hm
    have := (Fintype.mem_piFinset.1 (Finset.mem_filter.1 hx).1) 2
    exact abs_le.2 (Finset.mem_Icc.1 this)
  obtain ⟨m, hm, m', hm', hne, hdist⟩ := exists_close_pair _ N D hbd hM
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hm
  obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hm'
  have hxS := Finset.mem_filter.1 hx
  have hx'S := Finset.mem_filter.1 hx'
  simp only [Fintype.mem_piFinset, Finset.mem_Icc] at hxS hx'S
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hxS hx'S
  have b0 := hxS.1 0; have b1 := hxS.1 1
  have c0 := hx'S.1 0; have c1 := hx'S.1 1
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨x' 2 - x 2, by omega, ?_, x 0 - x' 0, x 1 - x' 1, ?_, ?_, ?_⟩
    · rw [abs_sub_comm] at hdist; exact le_trans (le_abs_self _) hdist
    · rw [abs_le]; constructor <;> omega
    · rw [abs_le]; constructor <;> omega
    · linear_combination hx'S.2 - hxS.2
  · refine ⟨x 2 - x' 2, by omega, le_trans (le_abs_self _) hdist, x' 0 - x 0, x' 1 - x 1,
      ?_, ?_, ?_⟩
    · rw [abs_le]; constructor <;> omega
    · rw [abs_le]; constructor <;> omega
    · linear_combination hxS.2 - hx'S.2

lemma one_le_relCount {r : ℕ} (a : Fin r → ℤ) (N : ℕ) : 1 ≤ relCount a N := by
  unfold relCount
  refine Finset.card_pos.2 ⟨0, ?_⟩
  simp

/-- **Tao's Proposition 3.3** (real form, at the scale of `dyadic_step_mult`): if
`μ(P(a, b; N)) ≤ K μ(P(a, b, c; N))` with `K = 2621440 · 2^l · δ`, `8(N+1)δ ≤ 1` and
`32 K < 1`, then `s c = x a + y b` with `0 < s ≤ 8 · 2621440 · 2^l` (that is, `s = O(A₁)`) and
`|x|, |y| ≤ 2N ≤ 1/(4δ)`. -/
theorem prop33 (a b c : ℤ) {δ : ℝ} (hδ : 0 < δ) (N l : ℕ) (hN : 8 * ((N : ℝ) + 1) * δ ≤ 1)
    (hK : 32 * (2621440 * 2 ^ l * δ) < 1)
    (h : (relCount ![a, b] N : ℝ) ≤ 2621440 * 2 ^ l * δ * relCount ![a, b, c] N) :
    ∃ s : ℤ, 0 < s ∧ s ≤ 8 * 2621440 * 2 ^ l ∧
      ∃ x y : ℤ, |x| ≤ 2 * N ∧ |y| ≤ 2 * N ∧ s * c = x * a + y * b := by
  set D : ℕ := 8 * 2621440 * 2 ^ l
  set K : ℝ := 2621440 * 2 ^ l * δ with hKdef
  have hKpos : 0 < K := by positivity
  have hμ2 : (1 : ℝ) ≤ relCount ![a, b] N := by exact_mod_cast one_le_relCount _ _
  have hq : ((2 * N / (D + 1) : ℕ) : ℝ) ≤ 1 / (32 * K) := by
    have h1 : ((2 * N / (D + 1) : ℕ) : ℝ) ≤ (2 * N : ℕ) / ((D : ℝ) + 1) := by
      have := Nat.cast_div_le (α := ℝ) (m := 2 * N) (n := D + 1)
      simpa using this
    refine h1.trans ?_
    have hD : (D : ℝ) + 1 ≥ 8 * 2621440 * 2 ^ l := by simp only [D]; push_cast; linarith
    have hN' : (2 * N : ℕ) * (4 * δ) ≤ (1 : ℝ) := by push_cast; nlinarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : 32 * K = 4 * δ * (8 * 2621440 * 2 ^ l) := by rw [hKdef]; ring
    rw [this]
    nlinarith [Nat.cast_nonneg (α := ℝ) (2 * N)]
  obtain ⟨s, hs0, hsD, rest⟩ := prop33_count a b c N D (by
    have key : (16 * relCount ![a, b] N * (2 * N / (D + 1) + 1) : ℕ) <
        (relCount ![a, b, c] N : ℝ) := by
      push_cast
      have h16 : (16 : ℝ) * ((2 * N / (D + 1) : ℕ) + 1) ≤ 1 / (2 * K) + 16 := by
        have : (16 : ℝ) * (1 / (32 * K)) = 1 / (2 * K) := by field_simp; ring
        nlinarith
      have hinv : 1 / (2 * K) + 16 < 1 / K := by
        rw [div_add' _ _ _ (by positivity), div_lt_div_iff₀ (by positivity) hKpos]; nlinarith
      have hμ3 : (relCount ![a, b] N : ℝ) / K ≤ relCount ![a, b, c] N := by
        rw [div_le_iff₀ hKpos]; linarith
      calc (16 : ℝ) * relCount ![a, b] N * ((2 * N / (D + 1) : ℕ) + 1)
          = relCount ![a, b] N * (16 * ((2 * N / (D + 1) : ℕ) + 1)) := by ring
        _ ≤ relCount ![a, b] N * (1 / (2 * K) + 16) :=
          mul_le_mul_of_nonneg_left h16 (by linarith)
        _ < relCount ![a, b] N * (1 / K) := mul_lt_mul_of_pos_left hinv (by linarith)
        _ = relCount ![a, b] N / K := by ring
        _ ≤ _ := hμ3
    exact_mod_cast key)
  exact ⟨s, hs0, by exact_mod_cast hsD, rest⟩

open Classical in
/-- **Tao's Proposition 3.3 from the dyadic step.** A pair `i, j` with large rank-three mass has,
for some dyadic `A₁ = 2^l ≤ 2^L`, at a scale `N + 1 ≍ 1/(8δ)`, at least
`A₁ / (5000 e) / (2(L+1))` indices `k` with a relation `s vₖ = x vᵢ + y vⱼ`,
`0 < s ≤ 20971520 · 2^l` and `|x|, |y| ≤ 2N`. -/
theorem prop33_of_pair {n : ℕ} (v : Fin n → ℤ) (hv : ∀ i, v i ≠ 0) {δ e : ℝ} (hδ : 0 < δ)
    (he : 0 < e) (i j : Fin n)
    (hij : m2 v δ i j ≤ 5000 * e * ∑ k, m3 v δ i j k) (L : ℕ)
    (hL : (n : ℝ) ≤ 2 ^ L / (5000 * e)) (hδL : 32 * (2621440 * 2 ^ L * δ) < 1) :
    ∃ N : ℕ, 8 * ((N : ℝ) + 1) * δ ≤ 1 ∧ 1 ≤ 16 * ((N : ℝ) + 1) * δ ∧
      ∃ l ∈ Finset.range (L + 1), (2 : ℝ) ^ l / (5000 * e) / (2 * (L + 1)) ≤
        ((Finset.univ.filter fun k => ∃ s : ℤ, 0 < s ∧ s ≤ 8 * 2621440 * 2 ^ l ∧
            ∃ x y : ℤ, |x| ≤ 2 * N ∧ |y| ≤ 2 * N ∧ s * v k = x * v i + y * v j).card : ℝ) := by
  have hδ16 : δ ≤ 1 / 16 := by
    have : (1 : ℝ) ≤ 2 ^ L := one_le_pow₀ (by norm_num)
    nlinarith
  obtain ⟨N, hN1, hN2, l, hl, hc⟩ := dyadic_step_mult v hv hδ hδ16 he i j hij L hL
  refine ⟨N, hN1, hN2, l, hl, hc.trans (Nat.cast_le.2 (Finset.card_le_card fun k hk => ?_))⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  have hlL : (2 : ℝ) ^ l ≤ 2 ^ L :=
    pow_le_pow_right₀ (by norm_num) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl))
  exact prop33 (v i) (v j) (v k) hδ N l hN1 (by nlinarith) hk

end Prop33

section Prop34

/-- **Lowest terms** (Tao (3.20), (3.25)): from `s c = n₀ g` with `s > 0` get `a c = n g` with
`0 < a ≤ s`, `a, n` coprime and `|n| ≤ |n₀|`. -/
theorem lowest_terms {s c g : ℤ} (hs : 0 < s) (n₀ : ℤ) (h : s * c = n₀ * g) :
    ∃ a n : ℤ, 0 < a ∧ a ≤ s ∧ IsCoprime a n ∧ |n| ≤ |n₀| ∧ a * c = n * g := by
  have hd : 0 < Int.gcd s n₀ := Int.gcd_pos_of_ne_zero_left n₀ hs.ne'
  have hdz : (0 : ℤ) < (Int.gcd s n₀ : ℤ) := by exact_mod_cast hd
  obtain ⟨a, ha⟩ := Int.gcd_dvd_left s n₀
  obtain ⟨m, hm⟩ := Int.gcd_dvd_right s n₀
  set d : ℤ := (Int.gcd s n₀ : ℤ) with hddef
  have hcop : IsCoprime (s / d) (n₀ / d) :=
    Int.isCoprime_iff_gcd_eq_one.2 (Int.gcd_ediv_gcd_ediv_gcd hd)
  have hsa : s / d = a := by rw [ha]; exact Int.mul_ediv_cancel_left _ hdz.ne'
  have hnm : n₀ / d = m := by rw [hm]; exact Int.mul_ediv_cancel_left _ hdz.ne'
  rw [hsa, hnm] at hcop
  have ha0 : 0 < a := by
    rcases lt_or_ge 0 a with h' | h'
    · exact h'
    · nlinarith
  refine ⟨a, m, ha0, ?_, hcop, ?_, ?_⟩
  · nlinarith
  · rw [hm, abs_mul, abs_of_pos hdz]; nlinarith [abs_nonneg m]
  · have : d * (a * c - m * g) = 0 := by
      rw [ha, hm] at h; linear_combination h
    have := (mul_eq_zero.1 this).resolve_left hdz.ne'
    linarith

/-- **Commensurable count** (Tao, Prop. 3.4, commensurable case): if `a c = n g` with `a > 0`,
`n ≠ 0` coprime, the third coordinates `m` of relations `m₀ h₁ g + m₁ h₂ g + m c = 0` in `[-N, N]³`
are multiples `a t` with `|t| |n| ≤ N (|h₁| + |h₂|)`, so there are at most
`2 ⌊N (|h₁| + |h₂|) / |n|⌋ + 1` of them. -/
theorem thirdCoords_card_le {g h₁ h₂ c a n : ℤ} (hg : g ≠ 0) (ha : 0 < a) (hn : n ≠ 0)
    (hcop : IsCoprime a n) (hrel : a * c = n * g) (N : ℕ) :
    ((thirdCoords (h₁ * g) (h₂ * g) c N).card : ℤ) ≤ 2 * ((N * (|h₁| + |h₂|)) / |n|) + 1 := by
  set q : ℤ := (N * (|h₁| + |h₂|)) / |n| with hqdef
  have hnpos : 0 < |n| := abs_pos.2 hn
  have hq0 : 0 ≤ q := Int.ediv_nonneg (by positivity) hnpos.le
  have hcard : (thirdCoords (h₁ * g) (h₂ * g) c N).card ≤ (Finset.Icc (-q) q).card := by
    refine Finset.card_le_card_of_injOn (fun m => m / a) ?_ ?_
    · intro m hm
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hm)
      have hxS := Finset.mem_filter.1 hx
      simp only [Fintype.mem_piFinset, Finset.mem_Icc] at hxS
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hxS
      have b0 := hxS.1 0; have b1 := hxS.1 1
      have key : (x 2 * n + a * (x 0 * h₁ + x 1 * h₂)) * g = 0 := by
        linear_combination a * hxS.2 - x 2 * hrel
      have key' : x 2 * n = -(a * (x 0 * h₁ + x 1 * h₂)) := by
        have := (mul_eq_zero.1 key).resolve_right hg; linarith
      have hdvd : a ∣ x 2 := hcop.dvd_of_dvd_mul_right ⟨-(x 0 * h₁ + x 1 * h₂), by
        rw [key']; ring⟩
      obtain ⟨t, ht⟩ := hdvd
      have htq : t / 1 = x 2 / a := by rw [ht, Int.mul_ediv_cancel_left _ ha.ne']; simp
      have hteq : t * n = -(x 0 * h₁ + x 1 * h₂) := by
        have : a * (t * n + (x 0 * h₁ + x 1 * h₂)) = 0 := by rw [ht] at key'; linear_combination key'
        have := (mul_eq_zero.1 this).resolve_left ha.ne'; linarith
      have habs : |t| * |n| ≤ N * (|h₁| + |h₂|) := by
        rw [← abs_mul, hteq, abs_neg]
        calc |x 0 * h₁ + x 1 * h₂| ≤ |x 0| * |h₁| + |x 1| * |h₂| := by
              rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
          _ ≤ N * |h₁| + N * |h₂| := by
              gcongr
              · exact abs_le.2 b0
              · exact abs_le.2 b1
          _ = N * (|h₁| + |h₂|) := by ring
      have htq' : |t| ≤ q := (Int.le_ediv_iff_mul_le hnpos).2 habs
      simp only [Finset.coe_Icc, Set.mem_Icc]
      rw [← htq, Int.ediv_one]
      exact ⟨by linarith [neg_abs_le t], le_trans (le_abs_self t) htq'⟩
    · intro m hm m' hm' h
      have dv : ∀ m ∈ (thirdCoords (h₁ * g) (h₂ * g) c N : Set ℤ), a ∣ m := by
        intro m hm
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hm)
        have hxS := Finset.mem_filter.1 hx
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hxS
        have key : (x 2 * n + a * (x 0 * h₁ + x 1 * h₂)) * g = 0 := by
          linear_combination a * hxS.2 - x 2 * hrel
        have key' : x 2 * n = -(a * (x 0 * h₁ + x 1 * h₂)) := by
          have := (mul_eq_zero.1 key).resolve_right hg; linarith
        exact hcop.dvd_of_dvd_mul_right ⟨-(x 0 * h₁ + x 1 * h₂), by rw [key']; ring⟩
      simp only at h
      rw [← Int.ediv_mul_cancel (dv m hm), ← Int.ediv_mul_cancel (dv m' hm'), h]
  rw [Int.card_Icc] at hcard
  have := Int.ofNat_le.2 hcard
  rw [Int.ofNat_toNat] at this
  omega

/-- **Tao's Proposition 3.4, commensurable form.** Under the hypothesis of `prop33` for
`a = h₁ g`, `b = h₂ g`, there is a reduced relation `a' c = n' g` with `0 < a' ≤ 8 · 2621440 · 2^l`
(`a' ≪ A₁`, (3.18)), `a', n'` coprime, and `|n'| ≤ 8 · 2621440 · 2^l · (|h₁| + |h₂|)`
(`|n'| ≪ A₁ H`). For `H ≤ 10 n` this is (3.19). No exceptional `k` are removed. -/
theorem prop34_comm {g h₁ h₂ c : ℤ} (hg : g ≠ 0) {δ : ℝ} (hδ : 0 < δ) (N l : ℕ)
    (hN : 8 * ((N : ℝ) + 1) * δ ≤ 1) (hK : 32 * (2621440 * 2 ^ l * δ) < 1)
    (h : (relCount ![h₁ * g, h₂ * g] N : ℝ) ≤
      2621440 * 2 ^ l * δ * relCount ![h₁ * g, h₂ * g, c] N) :
    ∃ a n : ℤ, 0 < a ∧ a ≤ 8 * 2621440 * 2 ^ l ∧ IsCoprime a n ∧ a * c = n * g ∧
      (|n| : ℝ) ≤ 8 * 2621440 * 2 ^ l * (|h₁| + |h₂|) := by
  obtain ⟨s, hs0, hsD, x, y, -, -, hxy⟩ := prop33 _ _ c hδ N l hN hK h
  obtain ⟨a, n, ha0, has, hcop, -, hrel⟩ :=
    lowest_terms (g := g) hs0 (x * h₁ + y * h₂) (by rw [hxy]; ring)
  refine ⟨a, n, ha0, has.trans hsD, hcop, hrel, ?_⟩
  rcases eq_or_ne n 0 with hn | hn
  · rw [hn]; simp only [abs_zero, Int.cast_zero]; positivity
  set K : ℝ := 2621440 * 2 ^ l * δ with hKdef
  have hKpos : 0 < K := by positivity
  set T : ℕ := (thirdCoords (h₁ * g) (h₂ * g) c N).card
  set H : ℤ := |h₁| + |h₂|
  -- lower bound: 1 ≤ 16 K T
  have h3 := relCount_three_le (h₁ * g) (h₂ * g) c N
  have hd := relCount_double ![h₁ * g, h₂ * g] N
  have hμ2 : (1 : ℝ) ≤ relCount ![h₁ * g, h₂ * g] N := by exact_mod_cast one_le_relCount _ _
  have h3r : (relCount ![h₁ * g, h₂ * g, c] N : ℝ) ≤
      16 * relCount ![h₁ * g, h₂ * g] N * T := by
    have : relCount ![h₁ * g, h₂ * g, c] N ≤ 16 * relCount ![h₁ * g, h₂ * g] N * T :=
      h3.trans (Nat.mul_le_mul_right _ (by simpa using hd))
    exact_mod_cast this
  have hlow : 1 ≤ 16 * K * T := by
    have : (relCount ![h₁ * g, h₂ * g] N : ℝ) * 1 ≤ relCount ![h₁ * g, h₂ * g] N * (16 * K * T) := by
      nlinarith
    exact le_of_mul_le_mul_left this (by linarith)
  -- upper bound: T ≤ 2 N H / |n| + 1
  have hup := thirdCoords_card_le hg ha0 hn hcop hrel N (h₁ := h₁) (h₂ := h₂)
  have hnpos : (0 : ℝ) < |(n : ℝ)| := by rw [abs_pos]; exact_mod_cast hn
  have hq : (((N * H) / |n| : ℤ) : ℝ) ≤ (N : ℝ) * H / |(n : ℝ)| := by
    rw [le_div_iff₀ hnpos]
    have := Int.ediv_mul_le (N * H) (abs_ne_zero.2 hn)
    have : ((N * H / |n| * |n| : ℤ) : ℝ) ≤ ((N * H : ℤ) : ℝ) := by exact_mod_cast this
    push_cast at this; exact this
  have hTr : (T : ℝ) ≤ 2 * ((N : ℝ) * H / |(n : ℝ)|) + 1 := by
    have : (T : ℝ) ≤ 2 * (((N * H) / |n| : ℤ) : ℝ) + 1 := by exact_mod_cast hup
    linarith
  have hH0 : (0 : ℝ) ≤ H := by positivity
  -- combine
  have h1 : 1 ≤ 16 * K * (2 * ((N : ℝ) * H / |(n : ℝ)|) + 1) :=
    hlow.trans (mul_le_mul_of_nonneg_left hTr (by positivity))
  have h2 : (1 : ℝ) / 2 ≤ 32 * K * ((N : ℝ) * H / |(n : ℝ)|) := by nlinarith
  have h3' : |(n : ℝ)| ≤ 64 * K * N * H := by
    rw [mul_div_assoc', le_div_iff₀ hnpos] at h2; nlinarith
  have hNd : (N : ℝ) * δ ≤ 1 / 8 := by nlinarith
  have : 64 * K * N * H = 64 * (2621440 * 2 ^ l) * ((N : ℝ) * δ) * H := by rw [hKdef]; ring
  rw [this] at h3'
  have hpow : (0 : ℝ) ≤ 2621440 * 2 ^ l := by positivity
  calc |(n : ℝ)| ≤ 64 * (2621440 * 2 ^ l) * ((N : ℝ) * δ) * H := h3'
    _ ≤ 64 * (2621440 * 2 ^ l) * (1 / 8) * H := by gcongr
    _ = 8 * 2621440 * 2 ^ l * (|h₁| + |h₂| : ℤ) := by ring
    _ = _ := by simp

open Classical in
/-- **Exceptional set count I** (Tao, proof of Prop. 3.4, first step): for distinct velocities,
at most `A (2B+1)²` indices `k` have a relation `s vₖ = x a + y b` with `0 < s ≤ A`,
`|x|, |y| ≤ B`. -/
theorem card_small_relation {n : ℕ} (v : Fin n → ℤ) (hv : Function.Injective v) (a b : ℤ)
    (A B : ℕ) :
    (Finset.univ.filter fun k => ∃ s x y : ℤ, 0 < s ∧ s ≤ A ∧ |x| ≤ B ∧ |y| ≤ B ∧
      s * v k = x * a + y * b).card ≤ A * (2 * B + 1) ^ 2 := by
  set P := Finset.Icc (1 : ℤ) A ×ˢ (Finset.Icc (-(B : ℤ)) B ×ˢ Finset.Icc (-(B : ℤ)) B)
  have hsub : (Finset.univ.filter fun k => ∃ s x y : ℤ, 0 < s ∧ s ≤ A ∧ |x| ≤ B ∧ |y| ≤ B ∧
      s * v k = x * a + y * b) ⊆ P.biUnion fun p =>
        Finset.univ.filter fun k => p.1 * v k = p.2.1 * a + p.2.2 * b := by
    intro k hk
    obtain ⟨s, x, y, hs0, hsA, hx, hy, he⟩ := (Finset.mem_filter.1 hk).2
    refine Finset.mem_biUnion.2 ⟨(s, x, y), ?_, Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩⟩
    simp only [P, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨hs0, hsA⟩, abs_le.1 hx, abs_le.1 hy⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  have hone : ∀ p ∈ P, (Finset.univ.filter fun k => p.1 * v k = p.2.1 * a + p.2.2 * b).card ≤ 1 := by
    intro p hp
    refine Finset.card_le_one.2 fun k hk k' hk' => hv ?_
    have e := (Finset.mem_filter.1 hk).2
    have e' := (Finset.mem_filter.1 hk').2
    have hp1 : p.1 ≠ 0 := by
      simp only [P, Finset.mem_product, Finset.mem_Icc] at hp; omega
    have : p.1 * (v k - v k') = 0 := by linear_combination e - e'
    have := (mul_eq_zero.1 this).resolve_left hp1
    linarith
  calc ∑ p ∈ P, (Finset.univ.filter fun k => p.1 * v k = p.2.1 * a + p.2.2 * b).card
      ≤ ∑ _p ∈ P, 1 := Finset.sum_le_sum hone
    _ = P.card := by simp
    _ = A * (2 * B + 1) ^ 2 := by
      simp only [P, Finset.card_product, Int.card_Icc]
      have e1 : ((A : ℤ) + 1 - 1).toNat = A := by omega
      have e2 : ((B : ℤ) + 1 - -(B : ℤ)).toNat = 2 * B + 1 := by omega
      rw [e1, e2]; ring

open Classical in
/-- **Exceptional set count II** (Tao, (3.26)): for distinct velocities, at most `A (2B+1)`
indices `k` have `a vₖ = n g` with `0 < a ≤ A`, `|n| ≤ B`. -/
theorem card_small_rational {n : ℕ} (v : Fin n → ℤ) (hv : Function.Injective v) (g : ℤ)
    (A B : ℕ) :
    (Finset.univ.filter fun k => ∃ a m : ℤ, 0 < a ∧ a ≤ A ∧ |m| ≤ B ∧
      a * v k = m * g).card ≤ A * (2 * B + 1) := by
  set P := Finset.Icc (1 : ℤ) A ×ˢ Finset.Icc (-(B : ℤ)) B
  have hsub : (Finset.univ.filter fun k => ∃ a m : ℤ, 0 < a ∧ a ≤ A ∧ |m| ≤ B ∧
      a * v k = m * g) ⊆ P.biUnion fun p => Finset.univ.filter fun k => p.1 * v k = p.2 * g := by
    intro k hk
    obtain ⟨a, m, ha0, haA, hm, he⟩ := (Finset.mem_filter.1 hk).2
    refine Finset.mem_biUnion.2 ⟨(a, m), ?_, Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩⟩
    simp only [P, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨ha0, haA⟩, abs_le.1 hm⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  have hone : ∀ p ∈ P, (Finset.univ.filter fun k => p.1 * v k = p.2 * g).card ≤ 1 := by
    intro p hp
    refine Finset.card_le_one.2 fun k hk k' hk' => hv ?_
    have e := (Finset.mem_filter.1 hk).2
    have e' := (Finset.mem_filter.1 hk').2
    have hp1 : p.1 ≠ 0 := by
      simp only [P, Finset.mem_product, Finset.mem_Icc] at hp; omega
    have : p.1 * (v k - v k') = 0 := by linear_combination e - e'
    have := (mul_eq_zero.1 this).resolve_left hp1
    linarith
  calc ∑ p ∈ P, (Finset.univ.filter fun k => p.1 * v k = p.2 * g).card
      ≤ ∑ _p ∈ P, 1 := Finset.sum_le_sum hone
    _ = P.card := by simp
    _ = A * (2 * B + 1) := by
      simp only [P, Finset.card_product, Int.card_Icc]
      have e1 : ((A : ℤ) + 1 - 1).toNat = A := by omega
      have e2 : ((B : ℤ) + 1 - -(B : ℤ)).toNat = 2 * B + 1 := by omega
      rw [e1, e2]


/-- **AP density**: a set `U ⊂ [-Q, Q]` of integers containing no two elements whose
difference is `j d` with `m < j < M` has at most `(2m+1) · d · (⌊2Q/(dM)⌋ + 1)` elements.
(Split by residue mod `d` and blocks of length `dM`; each class lies in `u₀ + d[-m, m]`.) -/
theorem ap_density (U : Finset ℤ) (Q d M m : ℕ) (hd : 0 < d) (hM : 0 < M)
    (hU : ∀ u ∈ U, |u| ≤ Q)
    (hgap : ∀ u ∈ U, ∀ u' ∈ U, ∀ j : ℤ, u - u' = j * d → (m : ℤ) < j → j < M → False) :
    U.card ≤ (2 * m + 1) * (d * (2 * Q / (d * M) + 1)) := by
  classical
  have hdz : (0 : ℤ) < d := by exact_mod_cast hd
  have hMz : (0 : ℤ) < M := by exact_mod_cast hM
  have hdM : (0 : ℤ) < (d : ℤ) * M := mul_pos hdz hMz
  set f : ℤ → ℤ × ℤ := fun u => (u % d, (u + Q) / ((d : ℤ) * M)) with hfdef
  refine (Finset.card_le_mul_card_image (f := f) U (2 * m + 1) ?_).trans (Nat.mul_le_mul_left _ ?_)
  · intro p hp
    obtain ⟨u₀, hu₀, rfl⟩ := Finset.mem_image.1 hp
    have hmem : ∀ u ∈ U.filter (fun x => f x = f u₀), (d : ℤ) ∣ u - u₀ ∧
        |(u - u₀) / d| < M := by
      intro u hu
      have hu' := Finset.mem_filter.1 hu
      have hfe : f u = f u₀ := hu'.2
      simp only [hfdef, Prod.mk.injEq] at hfe
      have hdvd : (d : ℤ) ∣ u - u₀ := Int.ModEq.dvd hfe.1.symm
      refine ⟨hdvd, ?_⟩
      obtain ⟨j, hj⟩ := hdvd
      have hjd : (u - u₀) / d = j := by rw [hj]; exact Int.mul_ediv_cancel_left _ hdz.ne'
      have hab := abs_sub_le_of_ediv_eq hdM hfe.2
      have e : u + Q - (u₀ + Q) = u - u₀ := by ring
      rw [e, hj, abs_mul, abs_of_pos hdz] at hab
      rw [hjd]
      by_contra hc
      push Not at hc
      nlinarith
    refine (Finset.card_le_card_of_injOn (fun u => (u - u₀) / d)
      (t := Finset.Icc (-(m : ℤ)) m) ?_ ?_).trans ?_
    · intro u hu
      have hu' := Finset.mem_filter.1 (Finset.mem_coe.1 hu)
      obtain ⟨⟨j, hj⟩, hjM⟩ := hmem u (Finset.mem_coe.1 hu)
      have hjd : (u - u₀) / d = j := by rw [hj]; exact Int.mul_ediv_cancel_left _ hdz.ne'
      rw [hjd] at hjM
      rw [abs_lt] at hjM
      simp only [Finset.coe_Icc, Set.mem_Icc]
      rw [hjd]
      constructor
      · by_contra hc
        push Not at hc
        exact hgap u₀ hu₀ u hu'.1 (-j) (by linear_combination -hj) (by omega) (by omega)
      · by_contra hc
        push Not at hc
        exact hgap u hu'.1 u₀ hu₀ j (by rw [hj]; ring) hc (by omega)
    · intro u hu u' hu' h
      obtain ⟨⟨j, hj⟩, -⟩ := hmem u (Finset.mem_coe.1 hu)
      obtain ⟨⟨j', hj'⟩, -⟩ := hmem u' (Finset.mem_coe.1 hu')
      simp only at h
      rw [hj, hj', Int.mul_ediv_cancel_left _ hdz.ne', Int.mul_ediv_cancel_left _ hdz.ne'] at h
      rw [h] at hj
      linarith
    · simp only [Int.card_Icc]
      omega
  · set q : ℕ := 2 * Q / (d * M) with hqdef
    have hqz : (q : ℤ) = (2 * Q : ℤ) / ((d : ℤ) * M) := by rw [hqdef]; push_cast; rfl
    have hsub : U.image f ⊆ Finset.Ico (0 : ℤ) d ×ˢ Finset.Icc (0 : ℤ) q := by
      intro p hp
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hp
      have := abs_le.1 (hU u hu)
      simp only [hfdef, Finset.mem_product, Finset.mem_Ico, Finset.mem_Icc]
      refine ⟨⟨Int.emod_nonneg _ hdz.ne', Int.emod_lt_of_pos _ hdz⟩,
        Int.ediv_nonneg (by omega) hdM.le, ?_⟩
      rw [hqz]
      exact Int.ediv_le_ediv hdM (by omega)
    refine (Finset.card_le_card hsub).trans ?_
    rw [Finset.card_product, Int.card_Ico, Int.card_Icc]
    simp

/-- **Forbidden gaps** (incommensurable cases of Tao's Prop. 3.4). Let `a = h₁ g`, `b = h₂ g`
with `h₁, h₂` coprime and `s c = x a + y b`. If `m s c = X a + Y b` with `|X|, |Y| ≤ 2N`,
`m ≥ 0` and `m · max(|x|, |y|) + 2N < max(|h₁|, |h₂|)`, then the representation is
`m (x, y)` itself, so `m · max(|x|, |y|) ≤ 2N`. -/
lemma forbidden_gap {g h₁ h₂ c s x y X Y m : ℤ} (hg : g ≠ 0) (hcop : IsCoprime h₁ h₂) (N : ℕ)
    (hrel : s * c = x * (h₁ * g) + y * (h₂ * g))
    (hX : |X| ≤ 2 * N) (hY : |Y| ≤ 2 * N) (hm : 0 ≤ m)
    (hXY : m * s * c = X * (h₁ * g) + Y * (h₂ * g))
    (hH : m * max |x| |y| + 2 * N < max |h₁| |h₂|) :
    m * max |x| |y| ≤ 2 * N := by
  obtain ⟨u, w, huw⟩ := hcop
  have h0 : (X - m * x) * h₁ + (Y - m * y) * h₂ = 0 := by
    have : ((X - m * x) * h₁ + (Y - m * y) * h₂) * g = 0 := by
      linear_combination m * hrel - hXY
    exact (mul_eq_zero.1 this).resolve_right hg
  obtain ⟨e1, e2⟩ := coprime_relation huw h0
  set j := w * (X - m * x) - u * (Y - m * y)
  have hmx : m * |x| ≤ m * max |x| |y| := mul_le_mul_of_nonneg_left (le_max_left _ _) hm
  have hmy : m * |y| ≤ m * max |x| |y| := mul_le_mul_of_nonneg_left (le_max_right _ _) hm
  rcases eq_or_ne j 0 with hj | hj
  · have hx : X = m * x := by rw [hj] at e1; linarith
    have hy : Y = m * y := by rw [hj] at e2; linarith
    rw [mul_max_of_nonneg _ _ hm, max_le_iff]
    constructor
    · have : |X| = m * |x| := by rw [hx, abs_mul, abs_of_nonneg hm]
      linarith
    · have : |Y| = m * |y| := by rw [hy, abs_mul, abs_of_nonneg hm]
      linarith
  · exfalso
    have hj1 : 1 ≤ |j| := Int.one_le_abs hj
    have a1 : |h₂| ≤ |X - m * x| := by
      rw [e1, abs_mul]; nlinarith [abs_nonneg h₂]
    have a2 : |h₁| ≤ |Y - m * y| := by
      rw [e2, abs_neg, abs_mul]; nlinarith [abs_nonneg h₁]
    have b1 : |X - m * x| ≤ 2 * N + m * max |x| |y| := by
      have := abs_sub X (m * x)
      rw [abs_mul, abs_of_nonneg hm] at this
      linarith
    have b2 : |Y - m * y| ≤ 2 * N + m * max |x| |y| := by
      have := abs_sub Y (m * y)
      rw [abs_mul, abs_of_nonneg hm] at this
      linarith
    have : max |h₁| |h₂| ≤ 2 * N + m * max |x| |y| := max_le (a2.trans b2) (a1.trans b1)
    linarith

/-- Membership in `thirdCoords`, unfolded. -/
lemma mem_thirdCoords {a b c m : ℤ} {N : ℕ} (hm : m ∈ thirdCoords a b c N) :
    |m| ≤ N ∧ ∃ x₀ x₁ : ℤ, |x₀| ≤ N ∧ |x₁| ≤ N ∧ x₀ * a + x₁ * b + m * c = 0 := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hm
  have hxS := Finset.mem_filter.1 hx
  simp only [Fintype.mem_piFinset, Finset.mem_Icc] at hxS
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hxS
  exact ⟨abs_le.2 (hxS.1 2), x 0, x 1, abs_le.2 (hxS.1 0), abs_le.2 (hxS.1 1), hxS.2⟩


/-- Third coordinates are multiples `a t` with `|t| |n| ≤ N (|h₁| + |h₂|)` when `a c = n g` is
reduced (the inclusion `P_ij ∩ P_k ⊂ P(a' vₖ; 10 H n / |n'|)` of Tao's proof). -/
lemma thirdCoords_red {g h₁ h₂ c a n m : ℤ} (hg : g ≠ 0) (hcop : IsCoprime a n)
    (hrel : a * c = n * g) {N : ℕ} (hm : m ∈ thirdCoords (h₁ * g) (h₂ * g) c N) :
    a ∣ m ∧ ∃ x₀ x₁ : ℤ, |x₀| ≤ N ∧ |x₁| ≤ N ∧ x₀ * (h₁ * g) + x₁ * (h₂ * g) + m * c = 0 ∧
      |m / a| * |n| ≤ N * (|h₁| + |h₂|) := by
  obtain ⟨-, x₀, x₁, b0, b1, he⟩ := mem_thirdCoords hm
  have key : (m * n + a * (x₀ * h₁ + x₁ * h₂)) * g = 0 := by
    linear_combination a * he - m * hrel
  have key' : m * n = -(a * (x₀ * h₁ + x₁ * h₂)) := by
    have := (mul_eq_zero.1 key).resolve_right hg; linarith
  have hdvd : a ∣ m := hcop.dvd_of_dvd_mul_right ⟨-(x₀ * h₁ + x₁ * h₂), by rw [key']; ring⟩
  refine ⟨hdvd, x₀, x₁, b0, b1, he, ?_⟩
  obtain ⟨t, rfl⟩ := hdvd
  rcases eq_or_ne a 0 with ha | ha
  · subst ha; simp; positivity
  rw [Int.mul_ediv_cancel_left _ ha]
  have hteq : a * (t * n + (x₀ * h₁ + x₁ * h₂)) = 0 := by linear_combination key'
  have hteq' : t * n = -(x₀ * h₁ + x₁ * h₂) := by
    have := (mul_eq_zero.1 hteq).resolve_left ha; linarith
  rw [← abs_mul, hteq', abs_neg]
  calc |x₀ * h₁ + x₁ * h₂| ≤ |x₀| * |h₁| + |x₁| * |h₂| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ N * |h₁| + N * |h₂| := by gcongr
    _ = N * (|h₁| + |h₂|) := by ring

/-- The real arithmetic closing `prop34_incomm`. -/
lemma incomm_arith {t n N B M d mk qq Q H C δ : ℝ}
    (hcard : t ≤ (2 * mk + 1) * (d * (qq + 1))) (hlow : 1 ≤ 16 * (C * δ) * t)
    (f4 : qq * (d * M) ≤ 2 * Q) (f2 : Q * n ≤ 2 * N * H) (f3 : H ≤ 2 * M * B)
    (f1 : mk * B ≤ 2 * N) (f5 : B ≤ 2 * N) (hB1 : 1 ≤ B) (hd1 : 1 ≤ d) (hdC : d ≤ 8 * C)
    (hM0 : 0 < M) (hn : 0 < n) (hN : 0 ≤ N) (hNδ : N * δ ≤ 1 / 8) (hC2 : 512 * C ^ 2 ≤ B)
    (hδ2 : 512 * C ^ 2 * δ ≤ 1) (hδ : 0 < δ) (hC1 : 1 ≤ C) (hqq : 0 ≤ qq) :
    n ≤ 192 * C * N := by
  have A2 : d * qq * n ≤ 8 * N * B := by
    have e1 : d * qq * M * n ≤ 2 * Q * n := by
      have := mul_le_mul_of_nonneg_right f4 hn.le
      calc d * qq * M * n = qq * (d * M) * n := by ring
        _ ≤ 2 * Q * n := this
    have e2 : 2 * Q * n ≤ 8 * N * B * M := by
      have : 2 * N * H ≤ 2 * N * (2 * M * B) := mul_le_mul_of_nonneg_left f3 (by positivity)
      linarith
    have : d * qq * n * M ≤ 8 * N * B * M := by linarith
    exact le_of_mul_le_mul_right this hM0
  have A3 : (2 * mk + 1) * B ≤ 4 * N + B := by linarith
  have A4 : (2 * mk + 1) * (d * qq * n) ≤ 48 * N ^ 2 := by
    have hq0 : 0 ≤ d * qq * n := by positivity
    have h1 : (2 * mk + 1) * (d * qq * n) * B ≤ (4 * N + B) * (8 * N * B) := by
      calc (2 * mk + 1) * (d * qq * n) * B = ((2 * mk + 1) * B) * (d * qq * n) := by ring
        _ ≤ (4 * N + B) * (8 * N * B) := mul_le_mul A3 A2 hq0 (by positivity)
    have h2 : (4 * N + B) * (8 * N * B) ≤ 48 * N ^ 2 * B := by
      have : (4 * N + B) * (8 * N) ≤ 48 * N ^ 2 := by nlinarith
      nlinarith
    exact le_of_mul_le_mul_right (h1.trans h2) (by linarith)
  have Bt : (2 * mk + 1) * d * (32 * (C * δ)) ≤ 3 / 4 := by
    have h0 : (2 * mk + 1) * B * d ≤ (4 * N + B) * (8 * C) :=
      mul_le_mul A3 hdC (by positivity) (by positivity)
    have e1 : (2 * mk + 1) * d * (32 * (C * δ)) * B ≤ (4 * N + B) * (8 * C) * (32 * C * δ) := by
      calc (2 * mk + 1) * d * (32 * (C * δ)) * B = ((2 * mk + 1) * B * d) * (32 * C * δ) := by
            ring
        _ ≤ (4 * N + B) * (8 * C) * (32 * C * δ) := mul_le_mul_of_nonneg_right h0 (by positivity)
    have e2 : (4 * N + B) * (8 * C) * (32 * C * δ) =
        1024 * C ^ 2 * (N * δ) + 256 * C ^ 2 * δ * B := by ring
    have e3 : 1024 * C ^ 2 * (N * δ) ≤ 128 * C ^ 2 := by
      have := mul_le_mul_of_nonneg_left hNδ (show (0 : ℝ) ≤ 1024 * C ^ 2 by positivity)
      linarith
    have e4 : 256 * C ^ 2 * δ * B ≤ B / 2 := by
      have := mul_le_mul_of_nonneg_right hδ2 (show (0 : ℝ) ≤ B by linarith)
      linarith
    have : (2 * mk + 1) * d * (32 * (C * δ)) * B ≤ 3 / 4 * B := by linarith
    exact le_of_mul_le_mul_right this (by linarith)
  have hTn : t * n ≤ 48 * N ^ 2 + (2 * mk + 1) * d * n := by
    have := mul_le_mul_of_nonneg_right hcard hn.le
    have e : (2 * mk + 1) * (d * (qq + 1)) * n =
        (2 * mk + 1) * (d * qq * n) + (2 * mk + 1) * d * n := by ring
    linarith
  have hK0 : 0 ≤ 16 * (C * δ) := by positivity
  have e1 : n ≤ 16 * (C * δ) * (t * n) := by
    have := mul_le_mul_of_nonneg_right hlow hn.le
    linarith
  have e2 : 16 * (C * δ) * (t * n) ≤ 16 * (C * δ) * (48 * N ^ 2) + 3 / 8 * n := by
    have h1 := mul_le_mul_of_nonneg_left hTn hK0
    have h2 : 16 * (C * δ) * ((2 * mk + 1) * d * n) ≤ 3 / 8 * n := by
      have := mul_le_mul_of_nonneg_right Bt hn.le
      calc 16 * (C * δ) * ((2 * mk + 1) * d * n) = (2 * mk + 1) * d * (32 * (C * δ)) * n / 2 := by
            ring
        _ ≤ 3 / 4 * n / 2 := by linarith
        _ = 3 / 8 * n := by ring
    linarith
  have e3 : 16 * (C * δ) * (48 * N ^ 2) ≤ 96 * C * N := by
    have : 16 * (C * δ) * (48 * N ^ 2) = 768 * C * N * (N * δ) := by ring
    rw [this]
    have := mul_le_mul_of_nonneg_left hNδ (show (0 : ℝ) ≤ 768 * C * N by positivity)
    linarith
  nlinarith

set_option maxHeartbeats 1600000 in
/-- **Tao's Proposition 3.4, incommensurable form** (`H = max(|h₁|, |h₂|) ≥ 8N`, which covers
Tao's moderately and highly incommensurable cases at once). Under the hypothesis of `prop33`
for `a = h₁ g`, `b = h₂ g` (`h₁, h₂` coprime), if `k` is not exceptional (every Prop 3.3
relation `s c = x a + y b`, `0 < s ≤ 8 · 2621440 · 2^l`, `|x|, |y| ≤ 2N`, has
`max(|x|, |y|) ≥ B₁`, with `B₁ ≥ 512 (2621440 · 2^l)²`), then `a' c = n' g` with
`0 < a' ≤ 8 · 2621440 · 2^l`, `a', n'` coprime and `|n'| ≤ 192 · 2621440 · 2^l · N`
(Tao (3.18)-(3.20): `a' ≪ A₁`, `|n'| ≪ A₁ n`). Route: the third coordinates `a' t` have
`|t| ≤ N(|h₁|+|h₂|)/|n'|`, and two of them never differ by `j s` with
`2N/B < j < (H - 2N)/B` (`forbidden_gap`), so `ap_density` bounds their number by
`48 N²/|n'| + O(A₁ N / B₁)`. -/
theorem prop34_incomm {g h₁ h₂ c : ℤ} (hg : g ≠ 0) (hcop : IsCoprime h₁ h₂) {δ : ℝ}
    (hδ : 0 < δ) (N l B₁ : ℕ) (hN : 8 * ((N : ℝ) + 1) * δ ≤ 1)
    (hK : 32 * (2621440 * 2 ^ l * δ) < 1)
    (h : (relCount ![h₁ * g, h₂ * g] N : ℝ) ≤
      2621440 * 2 ^ l * δ * relCount ![h₁ * g, h₂ * g, c] N)
    (hH : 8 * (N : ℤ) ≤ max |h₁| |h₂|)
    (hexc : ∀ s x y : ℤ, 0 < s → s ≤ 8 * 2621440 * 2 ^ l → |x| ≤ 2 * N → |y| ≤ 2 * N →
      s * c = x * (h₁ * g) + y * (h₂ * g) → (B₁ : ℤ) ≤ max |x| |y|)
    (hB₁ : 512 * ((2621440 : ℝ) * 2 ^ l) ^ 2 ≤ B₁)
    (hδB : 512 * ((2621440 : ℝ) * 2 ^ l) ^ 2 * δ ≤ 1) :
    ∃ a n : ℤ, 0 < a ∧ a ≤ 8 * 2621440 * 2 ^ l ∧ IsCoprime a n ∧ a * c = n * g ∧
      (|n| : ℝ) ≤ 192 * (2621440 * 2 ^ l) * N := by
  classical
  obtain ⟨s, hs0, hsD, x, y, hx, hy, hxy⟩ := prop33 _ _ c hδ N l hN hK h
  have hBx := hexc s x y hs0 hsD hx hy hxy
  obtain ⟨a, n', ha0, has, hcop', -, hrel⟩ :=
    lowest_terms (g := g) hs0 (x * h₁ + y * h₂) (by rw [hxy]; ring)
  refine ⟨a, n', ha0, has.trans hsD, hcop', hrel, ?_⟩
  rcases eq_or_ne n' 0 with hn | hn
  · rw [hn]; simp only [abs_zero, Int.cast_zero]; positivity
  -- constants
  set C : ℝ := 2621440 * 2 ^ l with hCdef
  have hC1 : (1 : ℝ) ≤ C := by
    have : (1 : ℝ) ≤ 2 ^ l := one_le_pow₀ (by norm_num)
    rw [hCdef]; nlinarith
  set B : ℤ := max |x| |y| with hBdef
  set H : ℤ := max |h₁| |h₂| with hHdef
  have hBr : (B₁ : ℝ) ≤ B := by exact_mod_cast hBx
  have hB1 : (1 : ℤ) ≤ B := by
    have : (1 : ℝ) ≤ B := le_trans (le_trans (by nlinarith) hB₁) hBr
    exact_mod_cast this
  have hB0 : (0 : ℤ) < B := by omega
  have hB2N : B ≤ 2 * N := max_le hx hy
  have hh12 : |h₁| + |h₂| ≤ 2 * H := by
    have := le_max_left |h₁| |h₂|; have := le_max_right |h₁| |h₂|; linarith
  -- a ∣ s
  have hsn : s * n' = a * (x * h₁ + y * h₂) := by
    have e : (s * n' - a * (x * h₁ + y * h₂)) * g = 0 := by
      linear_combination (-s) * hrel + a * hxy
    have := (mul_eq_zero.1 e).resolve_right hg; linarith
  obtain ⟨d, hd⟩ : a ∣ s := hcop'.dvd_of_dvd_mul_right ⟨x * h₁ + y * h₂, hsn⟩
  have hd0 : 0 < d := by
    rcases lt_or_ge 0 d with h' | h'
    · exact h'
    · nlinarith
  have hdle : d ≤ s := by nlinarith
  -- the third coordinates
  set T := thirdCoords (h₁ * g) (h₂ * g) c N with hTdef
  have hKpos : 0 < C * δ := by positivity
  have h3 := relCount_three_le (h₁ * g) (h₂ * g) c N
  have hdbl := relCount_double ![h₁ * g, h₂ * g] N
  have hμ2 : (1 : ℝ) ≤ relCount ![h₁ * g, h₂ * g] N := by exact_mod_cast one_le_relCount _ _
  have h3r : (relCount ![h₁ * g, h₂ * g, c] N : ℝ) ≤
      16 * relCount ![h₁ * g, h₂ * g] N * T.card := by
    have : relCount ![h₁ * g, h₂ * g, c] N ≤ 16 * relCount ![h₁ * g, h₂ * g] N * T.card :=
      h3.trans (Nat.mul_le_mul_right _ (by simpa using hdbl))
    exact_mod_cast this
  have hlow : 1 ≤ 16 * (C * δ) * T.card := by
    have h' : (relCount ![h₁ * g, h₂ * g] N : ℝ) ≤ C * δ * relCount ![h₁ * g, h₂ * g, c] N := by
      rw [hCdef]; exact h
    have : (relCount ![h₁ * g, h₂ * g] N : ℝ) * 1 ≤
        relCount ![h₁ * g, h₂ * g] N * (16 * (C * δ) * T.card) := by nlinarith
    exact le_of_mul_le_mul_left this (by linarith)
  -- reduced coordinates
  set U := T.image (fun t => t / a) with hUdef
  have hinj : Set.InjOn (fun t => t / a) (T : Set ℤ) := by
    intro t ht t' ht' he
    have h1 := (thirdCoords_red hg hcop' hrel (Finset.mem_coe.1 ht)).1
    have h2 := (thirdCoords_red hg hcop' hrel (Finset.mem_coe.1 ht')).1
    simp only at he
    rw [← Int.ediv_mul_cancel h1, ← Int.ediv_mul_cancel h2, he]
  have hcardU : U.card = T.card := Finset.card_image_of_injOn hinj
  set Q : ℕ := ((N * (|h₁| + |h₂|)) / |n'|).toNat with hQdef
  have hnpos : 0 < |n'| := abs_pos.2 hn
  have hQz : (Q : ℤ) = (N * (|h₁| + |h₂|)) / |n'| :=
    Int.toNat_of_nonneg (Int.ediv_nonneg (by positivity) hnpos.le)
  have hUQ : ∀ u ∈ U, |u| ≤ Q := by
    intro u hu
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨-, -, -, -, -, -, hb⟩ := thirdCoords_red hg hcop' hrel ht
    rw [hQz]
    exact (Int.le_ediv_iff_mul_le hnpos).2 hb
  set M : ℕ := ((H - 2 * N) / B).toNat with hMdef
  have hHN : 0 ≤ H - 2 * N := by omega
  have hMz : (M : ℤ) = (H - 2 * N) / B := Int.toNat_of_nonneg (Int.ediv_nonneg hHN hB0.le)
  have hMB : (M : ℤ) * B ≤ H - 2 * N := by rw [hMz]; exact Int.ediv_mul_le _ hB0.ne'
  have hMB' : H - 2 * N < (M + 1) * B := by
    rw [hMz]; exact Int.lt_ediv_add_one_mul_self _ hB0
  have hHM : H ≤ 2 * M * B := by nlinarith
  have hM0 : 0 < M := by
    by_contra hc
    push Not at hc
    have : (M : ℤ) = 0 := by omega
    rw [this] at hMB'
    nlinarith
  set mk : ℕ := ((2 * N : ℤ) / B).toNat with hmkdef
  have hmkz : (mk : ℤ) = (2 * N : ℤ) / B := Int.toNat_of_nonneg (Int.ediv_nonneg (by positivity) hB0.le)
  have hmkB : (mk : ℤ) * B ≤ 2 * N := by rw [hmkz]; exact Int.ediv_mul_le _ hB0.ne'
  have hmkB' : (2 * N : ℤ) < (mk + 1) * B := by
    rw [hmkz]; exact Int.lt_ediv_add_one_mul_self _ hB0
  -- the forbidden gaps
  have hgap : ∀ u ∈ U, ∀ u' ∈ U, ∀ j : ℤ, u - u' = j * (d.toNat : ℕ) → (mk : ℤ) < j →
      j < M → False := by
    intro u hu u' hu' j hj hj1 hj2
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨t', ht', rfl⟩ := Finset.mem_image.1 hu'
    obtain ⟨hdv, x₀, x₁, b0, b1, he, -⟩ := thirdCoords_red hg hcop' hrel ht
    obtain ⟨hdv', x₀', x₁', b0', b1', he', -⟩ := thirdCoords_red hg hcop' hrel ht'
    rw [Int.toNat_of_nonneg hd0.le] at hj
    have htt : t - t' = j * s := by
      rw [← Int.ediv_mul_cancel hdv, ← Int.ediv_mul_cancel hdv', hd]
      linear_combination a * hj
    have hXY : j * s * c = (x₀' - x₀) * (h₁ * g) + (x₁' - x₁) * (h₂ * g) := by
      rw [← htt]; linear_combination he - he'
    have hX : |x₀' - x₀| ≤ 2 * N := by
      rw [abs_le] at b0 b0' ⊢; constructor <;> linarith
    have hY : |x₁' - x₁| ≤ 2 * N := by
      rw [abs_le] at b1 b1' ⊢; constructor <;> linarith
    have hj0 : 0 ≤ j := le_trans (Nat.cast_nonneg mk) hj1.le
    have hjB : j * B + 2 * N < H := by
      have : j * B ≤ ((M : ℤ) - 1) * B :=
        mul_le_mul_of_nonneg_right (Int.le_sub_one_of_lt hj2) hB0.le
      linarith
    have := forbidden_gap hg hcop N hxy hX hY hj0 hXY hjB
    have : ((mk : ℤ) + 1) * B ≤ j * B :=
      mul_le_mul_of_nonneg_right (Int.add_one_le_of_lt hj1) hB0.le
    linarith
  have hap := ap_density U Q d.toNat M mk (by omega) hM0 hUQ hgap
  rw [hcardU] at hap
  -- real arithmetic
  set qq : ℕ := 2 * Q / (d.toNat * M) with hqqdef
  have hdnat : ((d.toNat : ℕ) : ℝ) = (d : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hd0.le]
  have hcard : (T.card : ℝ) ≤ (2 * mk + 1) * (d * (qq + 1)) := by
    have : (T.card : ℝ) ≤ ((2 * mk + 1) * (d.toNat * (qq + 1)) : ℕ) := by exact_mod_cast hap
    rw [← hdnat]; push_cast at this; exact this
  have f4 : (qq : ℝ) * ((d : ℝ) * M) ≤ 2 * Q := by
    have : qq * (d.toNat * M) ≤ 2 * Q := Nat.div_mul_le_self _ _
    rw [← hdnat]; exact_mod_cast this
  have f2 : (Q : ℝ) * |(n' : ℝ)| ≤ 2 * N * H := by
    have : (Q : ℤ) * |n'| ≤ 2 * N * H := by
      rw [hQz]
      calc N * (|h₁| + |h₂|) / |n'| * |n'| ≤ N * (|h₁| + |h₂|) := Int.ediv_mul_le _ hnpos.ne'
        _ ≤ N * (2 * H) := by gcongr
        _ = 2 * N * H := by ring
    have : ((Q * |n'| : ℤ) : ℝ) ≤ ((2 * N * H : ℤ) : ℝ) := by exact_mod_cast this
    push_cast at this; exact this
  have f3 : (H : ℝ) ≤ 2 * M * B := by exact_mod_cast hHM
  have f1 : (mk : ℝ) * B ≤ 2 * N := by exact_mod_cast hmkB
  have f5 : (B : ℝ) ≤ 2 * N := by exact_mod_cast hB2N
  have hB1r : (1 : ℝ) ≤ B := by exact_mod_cast hB1
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd0
  have hdC : (d : ℝ) ≤ 8 * C := by
    have : (d : ℝ) ≤ s := by exact_mod_cast hdle
    have hs : (s : ℝ) ≤ 8 * 2621440 * 2 ^ l := by exact_mod_cast hsD
    rw [hCdef]; linarith
  have hM0r : (0 : ℝ) < M := by exact_mod_cast hM0
  have hnr : (0 : ℝ) < |(n' : ℝ)| := by rw [abs_pos]; exact_mod_cast hn
  have hNδ : (N : ℝ) * δ ≤ 1 / 8 := by nlinarith
  have hC2 : 512 * C ^ 2 ≤ (B : ℝ) := le_trans (by rw [hCdef]; exact hB₁) hBr
  have hδ2 : 512 * C ^ 2 * δ ≤ 1 := by rw [hCdef]; exact hδB
  have := incomm_arith hcard hlow f4 f2 f3 f1 f5 hB1r hd1 hdC hM0r hnr (Nat.cast_nonneg N) hNδ
    hC2 hδ2 hδ hC1 (Nat.cast_nonneg _)
  rw [hCdef] at this
  exact this

/-- **Tao's Proposition 3.4** (both cases, explicit constants). Under the hypothesis of `prop33`
for `a = h₁ g`, `b = h₂ g` with `h₁, h₂` coprime, and for `k` outside the exceptional set
(every Prop 3.3 relation `s c = x a + y b` with `0 < s ≤ 8 · 2621440 · 2^l`, `|x|, |y| ≤ 2N` has
`max(|x|, |y|) ≥ B₁`), there are `0 < a' ≤ 8 · 2621440 · 2^l` and `n'` coprime to `a'` with
`a' c = n' g` and `|n'| ≤ 192 · 2621440 · 2^l · N`. Tao (3.18)-(3.20). -/
theorem prop34 {g h₁ h₂ c : ℤ} (hg : g ≠ 0) (hcop : IsCoprime h₁ h₂) {δ : ℝ}
    (hδ : 0 < δ) (N l B₁ : ℕ) (hN : 8 * ((N : ℝ) + 1) * δ ≤ 1)
    (hK : 32 * (2621440 * 2 ^ l * δ) < 1)
    (h : (relCount ![h₁ * g, h₂ * g] N : ℝ) ≤
      2621440 * 2 ^ l * δ * relCount ![h₁ * g, h₂ * g, c] N)
    (hexc : ∀ s x y : ℤ, 0 < s → s ≤ 8 * 2621440 * 2 ^ l → |x| ≤ 2 * N → |y| ≤ 2 * N →
      s * c = x * (h₁ * g) + y * (h₂ * g) → (B₁ : ℤ) ≤ max |x| |y|)
    (hB₁ : 512 * ((2621440 : ℝ) * 2 ^ l) ^ 2 ≤ B₁)
    (hδB : 512 * ((2621440 : ℝ) * 2 ^ l) ^ 2 * δ ≤ 1) :
    ∃ a n : ℤ, 0 < a ∧ a ≤ 8 * 2621440 * 2 ^ l ∧ IsCoprime a n ∧ a * c = n * g ∧
      (|n| : ℝ) ≤ 192 * (2621440 * 2 ^ l) * N := by
  rcases le_or_gt (8 * (N : ℤ)) (max |h₁| |h₂|) with hH | hH
  · exact prop34_incomm hg hcop hδ N l B₁ hN hK h hH hexc hB₁ hδB
  · obtain ⟨a, n, ha, haD, hc, hr, hb⟩ := prop34_comm hg hδ N l hN hK h
    refine ⟨a, n, ha, haD, hc, hr, hb.trans ?_⟩
    have h1 : (|h₁| : ℤ) + |h₂| ≤ 16 * N := by
      have := le_max_left |h₁| |h₂|; have := le_max_right |h₁| |h₂|; linarith
    have h1r : ((|h₁| : ℤ) : ℝ) + ((|h₂| : ℤ) : ℝ) ≤ 16 * N := by exact_mod_cast h1
    have hm := mul_le_mul_of_nonneg_left h1r (show (0 : ℝ) ≤ 8 * 2621440 * 2 ^ l by positivity)
    have hCN : (0 : ℝ) ≤ 2621440 * 2 ^ l * N := by positivity
    linarith

open Classical in
/-- **Tao's Proposition 3.4 from the dyadic step.** For a pair `vᵢ = h₁ g`, `vⱼ = h₂ g` (coprime
`h₁, h₂`) with large rank-three mass, there are a scale `N + 1 ≍ 1/(8δ)` and a dyadic `2^l ≤ 2^L`
such that, apart from at most `8 · 2621440 · 2^l · (2B₁ + 1)²` exceptional indices, at least
`2^l / (5000 e) / (2(L+1))` indices `k` have a reduced relation `a' vₖ = n' g` with
`0 < a' ≤ 8 · 2621440 · 2^l` and `|n'| ≤ 192 · 2621440 · 2^l · N`. -/
theorem prop34_of_pair {n : ℕ} (v : Fin n → ℤ) (hv : ∀ i, v i ≠ 0) (hinj : Function.Injective v)
    {δ e : ℝ} (hδ : 0 < δ) (he : 0 < e) (i j : Fin n) {g h₁ h₂ : ℤ} (hg : g ≠ 0)
    (hcop : IsCoprime h₁ h₂) (hi : v i = h₁ * g) (hj : v j = h₂ * g)
    (hij : m2 v δ i j ≤ 5000 * e * ∑ k, m3 v δ i j k) (L B₁ : ℕ)
    (hL : (n : ℝ) ≤ 2 ^ L / (5000 * e)) (hδL : 32 * (2621440 * 2 ^ L * δ) < 1)
    (hB₁ : 512 * ((2621440 : ℝ) * 2 ^ L) ^ 2 ≤ B₁)
    (hδB : 512 * ((2621440 : ℝ) * 2 ^ L) ^ 2 * δ ≤ 1) :
    ∃ N : ℕ, 8 * ((N : ℝ) + 1) * δ ≤ 1 ∧ 1 ≤ 16 * ((N : ℝ) + 1) * δ ∧
      ∃ l ∈ Finset.range (L + 1), (2 : ℝ) ^ l / (5000 * e) / (2 * (L + 1)) ≤
        ((Finset.univ.filter fun k => ∃ a m : ℤ, 0 < a ∧ a ≤ 8 * 2621440 * 2 ^ l ∧
            IsCoprime a m ∧ a * v k = m * g ∧
            (|m| : ℝ) ≤ 192 * (2621440 * 2 ^ l) * N).card : ℝ) +
          8 * 2621440 * 2 ^ l * (2 * B₁ + 1) ^ 2 := by
  have hδ16 : δ ≤ 1 / 16 := by
    have : (1 : ℝ) ≤ 2 ^ L := one_le_pow₀ (by norm_num)
    nlinarith
  obtain ⟨N, hN1, hN2, l, hl, hc⟩ := dyadic_step_mult v hv hδ hδ16 he i j hij L hL
  refine ⟨N, hN1, hN2, l, hl, hc.trans ?_⟩
  have hlL : (2 : ℝ) ^ l ≤ 2 ^ L :=
    pow_le_pow_right₀ (by norm_num) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl))
  set A : ℕ := 8 * 2621440 * 2 ^ l
  set Exc := Finset.univ.filter fun k => ∃ s x y : ℤ, 0 < s ∧ s ≤ A ∧ |x| ≤ B₁ ∧ |y| ≤ B₁ ∧
      s * v k = x * v i + y * v j
  have hExc := card_small_relation v hinj (v i) (v j) A B₁
  have hsub : (Finset.univ.filter fun k => (relCount ![v i, v j] N : ℝ) ≤
      2621440 * 2 ^ l * δ * relCount ![v i, v j, v k] N) ⊆
      (Finset.univ.filter fun k => ∃ a m : ℤ, 0 < a ∧ a ≤ 8 * 2621440 * 2 ^ l ∧
        IsCoprime a m ∧ a * v k = m * g ∧ (|m| : ℝ) ≤ 192 * (2621440 * 2 ^ l) * N) ∪ Exc := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    by_cases hx : k ∈ Exc
    · exact Finset.mem_union_right _ hx
    refine Finset.mem_union_left _ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hi, hj] at hk
    refine prop34 hg hcop hδ N l B₁ hN1 (by nlinarith) hk ?_
      (le_trans (by gcongr) hB₁) (le_trans (by gcongr) hδB)
    intro s x y hs0 hsA hx2 hy2 hrel
    by_contra hlt
    push Not at hlt
    apply hx
    simp only [Exc, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨s, x, y, hs0, by exact_mod_cast hsA, ?_, ?_, by rw [hi, hj]; exact hrel⟩
    · have := le_max_left |x| |y|; omega
    · have := le_max_right |x| |y|; omega
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (Finset.univ.filter fun k => ∃ a m : ℤ, 0 < a ∧
    a ≤ 8 * 2621440 * 2 ^ l ∧ IsCoprime a m ∧ a * v k = m * g ∧
    (|m| : ℝ) ≤ 192 * (2621440 * 2 ^ l) * N) Exc
  have h3 : ((Finset.univ.filter fun k => (relCount ![v i, v j] N : ℝ) ≤
      2621440 * 2 ^ l * δ * relCount ![v i, v j, v k] N).card : ℝ) ≤
      ((Finset.univ.filter fun k => ∃ a m : ℤ, 0 < a ∧ a ≤ 8 * 2621440 * 2 ^ l ∧
        IsCoprime a m ∧ a * v k = m * g ∧ (|m| : ℝ) ≤ 192 * (2621440 * 2 ^ l) * N).card : ℝ) +
        (A * (2 * B₁ + 1) ^ 2 : ℕ) := by
    exact_mod_cast h1.trans (h2.trans (Nat.add_le_add_left hExc _))
  refine h3.trans (le_of_eq ?_)
  simp only [A]; push_cast; ring

end Prop34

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

/-! ### Side conditions and Props 3.3-3.4 in final form (session 8)

The hypotheses `32·2621440·2^L·δ < 1`, `512(2621440·2^L)²δ ≤ 1` and the exception threshold `B₁` of
`prop34_of_pair` hold for all large `n` once `2^L` is the least power of two above `5000 e n`; then
`2^L ≪ log n` and the exceptions are at most half of the main term. -/

/-- The gcd decomposition used in (3.16): `a = h₁ g`, `b = h₂ g` with `h₁, h₂` coprime. -/
theorem exists_coprime_decomp {a b : ℤ} (ha : a ≠ 0) :
    ∃ g h₁ h₂ : ℤ, g ≠ 0 ∧ IsCoprime h₁ h₂ ∧ a = h₁ * g ∧ b = h₂ * g := by
  have hpos : 0 < Int.gcd a b := Int.gcd_pos_of_ne_zero_left b ha
  obtain ⟨g, h₁, h₂, hg, hc, h1, h2⟩ := Int.exists_gcd_one' hpos
  exact ⟨g, h₁, h₂, by exact_mod_cast hg.ne', Int.isCoprime_iff_gcd_eq_one.2 hc, h1, h2⟩

/-- `M (log n)⁶ ≤ n` for all large `n`. -/
theorem eventually_log_pow_six_le (M : ℝ) (hM : 0 ≤ M) :
    ∀ᶠ n : ℕ in atTop, M * (Real.log n) ^ 6 ≤ n := by
  have hr : (0 : ℝ) < ((6 : ℕ) : ℝ)⁻¹ := by norm_num
  have h := (isLittleO_log_rpow_atTop hr).def (show (0 : ℝ) < 1 / (M + 1) by positivity)
  have h' := tendsto_natCast_atTop_atTop.eventually (h.and (eventually_ge_atTop (1 : ℝ)))
  filter_upwards [h'] with n ⟨hn, hn1⟩
  have hx0 : (0 : ℝ) ≤ n := by linarith
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg hn1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlog0,
    abs_of_nonneg (Real.rpow_nonneg hx0 _)] at hn
  have h6 : (Real.log n) ^ 6 ≤ (1 / (M + 1)) ^ 6 * n := by
    calc (Real.log n) ^ 6 ≤ (1 / (M + 1) * (n : ℝ) ^ (((6 : ℕ) : ℝ)⁻¹)) ^ 6 :=
          pow_le_pow_left₀ hlog0 hn 6
      _ = (1 / (M + 1)) ^ 6 * n := by
          rw [mul_pow, Real.rpow_inv_natCast_pow hx0 (by norm_num)]
  have hq0 : 0 ≤ 1 / (M + 1) := by positivity
  have hq1 : 1 / (M + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hM1 : (1 / (M + 1)) ^ 6 ≤ 1 / (M + 1) := pow_le_of_le_one hq0 hq1 (by norm_num)
  have hMq : M * (1 / (M + 1)) ≤ 1 := by
    rw [mul_one_div, div_le_one (by positivity)]; linarith
  calc M * (Real.log n) ^ 6 ≤ M * ((1 / (M + 1)) * n) := by
        gcongr; exact h6.trans (by gcongr)
    _ = (M * (1 / (M + 1))) * n := by ring
    _ ≤ n := by nlinarith

/-- Choice of the dyadic range: the least `L` with `5000 e n ≤ 2^L` has `2^L ≤ 10000 e n + 1`. -/
theorem exists_dyadic_range {x : ℝ} (hx : 0 ≤ x) :
    ∃ L : ℕ, x ≤ 2 ^ L ∧ (2 : ℝ) ^ L ≤ 2 * x + 1 := by
  classical
  have hex : ∃ L : ℕ, x ≤ 2 ^ L := by
    obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt x (by norm_num : (1 : ℝ) < 2)
    exact ⟨L, hL.le⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0]; norm_num; linarith
  · have hmin := Nat.find_min hex (Nat.sub_lt hpos one_pos)
    push Not at hmin
    have : (2 : ℝ) ^ Nat.find hex = 2 * 2 ^ (Nat.find hex - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [this]; linarith

set_option maxHeartbeats 1000000 in
/-- **Side conditions for the assembly of Props 3.3-3.4.** For all large `n` and every
`δ ∈ (1/(2n), taoBound c n)`, with `e = 2nδ - 1`, there are a dyadic range `L` (with
`2^L ≤ 20000 c log n + 1`, i.e. `2^L ≪ A`) and an exception threshold `B₁` meeting every
hypothesis of `prop34_of_pair`, and the exceptional count `8·2621440·2^l·(2B₁+1)²` is at most
half of the main term `2^l/(5000e)/(2(L+1))` for every `l`. -/
theorem side_conditions {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ δ : ℝ, 1 / (2 * (n : ℝ)) < δ → δ < taoBound c n →
      ∃ L B₁ : ℕ, (n : ℝ) ≤ 2 ^ L / (5000 * (2 * n * δ - 1)) ∧
        32 * (2621440 * 2 ^ L * δ) < 1 ∧
        512 * ((2621440 : ℝ) * 2 ^ L) ^ 2 ≤ B₁ ∧
        512 * ((2621440 : ℝ) * 2 ^ L) ^ 2 * δ ≤ 1 ∧
        (2 : ℝ) ^ L ≤ 20000 * c * Real.log n + 1 ∧
        ∀ l : ℕ, 8 * 2621440 * 2 ^ l * (2 * (B₁ : ℝ) + 1) ^ 2 ≤
          (2 : ℝ) ^ l / (5000 * (2 * n * δ - 1)) / (2 * (L + 1)) / 2 := by
  set c' : ℝ := 20000 * c + 1 with hc'
  have hc'1 : 1 ≤ c' := by rw [hc']; linarith
  set M : ℝ := 10 ^ 44 * (c + 1) * c' ^ 6 with hM
  have hM0 : 0 ≤ M := by positivity
  have hee : ∀ᶠ n : ℕ in atTop, Real.exp (Real.exp 1) ≤ n :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [eventually_log_pow_six_le M hM0, hee, eventually_ge_atTop 1]
    with n hMn hexp hn1 δ hδlo hδhi
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlogn : Real.exp 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hnpos]; exact hexp
  set x := Real.log (n : ℝ) with hxdef
  have hx1 : 1 ≤ x := le_trans (by
    have := Real.add_one_le_exp (1 : ℝ); linarith) hlogn
  have hll : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le (by linarith)]; exact hlogn
  set e : ℝ := 2 * n * δ - 1 with he
  have he0 : 0 < e := by
    rw [he]; have := (div_lt_iff₀ (by positivity)).1 hδlo; linarith
  -- `e ≤ 2 c x / n`
  have hecx : e * n ≤ 2 * c * x := by
    have h1 : δ < 1 / (2 * n) + c * x / (n ^ 2 * (Real.log x) ^ 2) := hδhi
    have hsq : 1 ≤ (Real.log x) ^ 2 := by nlinarith
    have h2 : c * x / (n ^ 2 * (Real.log x) ^ 2) ≤ c * x / n ^ 2 := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      nlinarith [sq_nonneg (n : ℝ)]
    have h6 : 2 * (n : ℝ) * δ < 2 * n * (1 / (2 * n) + c * x / n ^ 2) :=
      mul_lt_mul_of_pos_left (by linarith) (by positivity)
    have h7 : 2 * (n : ℝ) * (1 / (2 * n) + c * x / n ^ 2) = 1 + 2 * c * x / n := by
      field_simp
    have h5 : e < 2 * c * x / n := by
      rw [he]; linarith
    rw [lt_div_iff₀ hnpos] at h5; linarith
  have hx6 : x ≤ x ^ 6 := by
    calc x = x ^ 1 := (pow_one x).symm
      _ ≤ x ^ 6 := pow_le_pow_right₀ hx1 (by norm_num)
  have hcx : 2 * c * x ≤ n := by
    have : 2 * c * x ≤ M * x ^ 6 := by
      have hcM : 2 * c ≤ M := by
        have : (1 : ℝ) ≤ c' ^ 6 := one_le_pow₀ hc'1
        rw [hM]; nlinarith
      calc 2 * c * x ≤ M * x := by gcongr
        _ ≤ M * x ^ 6 := by gcongr
    linarith
  have hδn : δ * n ≤ 1 := by
    have : 2 * n * δ = e + 1 := by rw [he]; ring
    nlinarith
  obtain ⟨L, hL1, hL2⟩ := exists_dyadic_range (show 0 ≤ 5000 * e * n by positivity)
  set Y : ℝ := 2 ^ L with hY
  have hY1 : 1 ≤ Y := one_le_pow₀ (by norm_num)
  have hYc : Y ≤ c' * x := by
    have : Y ≤ 20000 * c * x + 1 := by nlinarith
    rw [hc']; nlinarith
  set B₁ : ℕ := ⌈512 * ((2621440 : ℝ) * Y) ^ 2⌉₊ with hB
  have hB1 : 512 * ((2621440 : ℝ) * Y) ^ 2 ≤ B₁ := Nat.le_ceil _
  have hB2 : (B₁ : ℝ) < 512 * ((2621440 : ℝ) * Y) ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  clear_value B₁ Y e x M c'
  refine ⟨L, B₁, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try rw [← hY]
  rotate_left 2
  · exact hB1
  rotate_right 2
  · rw [le_div_iff₀ (by positivity)]; linarith
  · -- `32 K Y δ < 1`
    have hY' : Y * δ * n ≤ c' * x := by
      calc Y * δ * n = Y * (δ * n) := by ring
        _ ≤ Y * 1 := by gcongr
        _ ≤ c' * x := by linarith
    have hbig : 2 * (32 * 2621440) * (c' * x) ≤ M * x ^ 6 := by
      have h1 : c' * x ≤ c' ^ 6 * x ^ 6 := by
        gcongr
        · calc c' = c' ^ 1 := (pow_one c').symm
            _ ≤ c' ^ 6 := pow_le_pow_right₀ hc'1 (by norm_num)
      have h2 : (2 * (32 * 2621440) : ℝ) ≤ 10 ^ 44 * (c + 1) := by nlinarith
      calc 2 * (32 * 2621440) * (c' * x) ≤ 10 ^ 44 * (c + 1) * (c' ^ 6 * x ^ 6) := by
            gcongr
        _ = M * x ^ 6 := by rw [hM]; ring
    have : 32 * (2621440 * Y * δ) * n < n := by nlinarith
    nlinarith
  · -- `512 K² Y² δ ≤ 1`
    have hYsq : Y ^ 2 * δ * n ≤ c' ^ 2 * x ^ 2 := by
      have h1 : Y ^ 2 ≤ (c' * x) ^ 2 := pow_le_pow_left₀ (by linarith) hYc 2
      calc Y ^ 2 * δ * n = Y ^ 2 * (δ * n) := by ring
        _ ≤ Y ^ 2 * 1 := by gcongr
        _ ≤ c' ^ 2 * x ^ 2 := by nlinarith
    have hbig : 512 * (2621440 : ℝ) ^ 2 * (c' ^ 2 * x ^ 2) ≤ M * x ^ 6 := by
      have h1 : c' ^ 2 * x ^ 2 ≤ c' ^ 6 * x ^ 6 :=
        mul_le_mul (pow_le_pow_right₀ hc'1 (by norm_num)) (pow_le_pow_right₀ hx1 (by norm_num))
          (by positivity) (by positivity)
      have h2 : (512 * (2621440 : ℝ) ^ 2) ≤ 10 ^ 44 * (c + 1) := by nlinarith
      calc 512 * (2621440 : ℝ) ^ 2 * (c' ^ 2 * x ^ 2) ≤ 10 ^ 44 * (c + 1) * (c' ^ 6 * x ^ 6) :=
            mul_le_mul h2 h1 (by positivity) (by positivity)
        _ = M * x ^ 6 := by rw [hM]; ring
    have h4 : 512 * ((2621440 : ℝ) * Y) ^ 2 * δ * n ≤ 1 * n := by
      calc 512 * ((2621440 : ℝ) * Y) ^ 2 * δ * n = 512 * (2621440 : ℝ) ^ 2 * (Y ^ 2 * δ * n) := by
            ring
        _ ≤ 512 * (2621440 : ℝ) ^ 2 * (c' ^ 2 * x ^ 2) := by gcongr
        _ ≤ M * x ^ 6 := hbig
        _ ≤ 1 * n := by linarith
    exact le_of_mul_le_mul_right h4 hnpos
  · show Y ≤ 20000 * c * x + 1
    linarith
  · intro l
    have hl0 : (0 : ℝ) < 2 ^ l := by positivity
    have hLY : ((L : ℝ) + 1) ≤ Y := by
      have : L + 1 ≤ 2 ^ L := Nat.lt_two_pow_self
      rw [hY]; exact_mod_cast this
    have hK2 : (1 : ℝ) ≤ (2621440 : ℝ) ^ 2 * Y ^ 2 :=
      one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hY1)
    have hB3 : 2 * (B₁ : ℝ) + 1 ≤ 1027 * ((2621440 : ℝ) ^ 2 * Y ^ 2) := by
      have : ((2621440 : ℝ) * Y) ^ 2 = (2621440 : ℝ) ^ 2 * Y ^ 2 := mul_pow _ _ _
      rw [this] at hB2; linarith
    have hB4 : (2 * (B₁ : ℝ) + 1) ^ 2 ≤ 1027 ^ 2 * (2621440 : ℝ) ^ 4 * Y ^ 4 := by
      have := pow_le_pow_left₀ (by positivity) hB3 2
      calc (2 * (B₁ : ℝ) + 1) ^ 2 ≤ (1027 * ((2621440 : ℝ) ^ 2 * Y ^ 2)) ^ 2 := this
        _ = 1027 ^ 2 * (2621440 : ℝ) ^ 4 * Y ^ 4 := by ring
    -- the key inequality, `l`-free
    have hY5 : Y ^ 5 ≤ c' ^ 5 * x ^ 5 := by
      have := pow_le_pow_left₀ (by linarith) hYc 5
      calc Y ^ 5 ≤ (c' * x) ^ 5 := this
        _ = c' ^ 5 * x ^ 5 := by ring
    have hkey : 8 * 2621440 * (2 * (B₁ : ℝ) + 1) ^ 2 * (2 * ((L : ℝ) + 1)) * (5000 * e) * 2
        ≤ 1 := by
      have s1 : 8 * 2621440 * (2 * (B₁ : ℝ) + 1) ^ 2 * (2 * ((L : ℝ) + 1)) * (5000 * e) * 2 ≤
          8 * 2621440 * (1027 ^ 2 * (2621440 : ℝ) ^ 4 * Y ^ 4) * (2 * Y) * (5000 * e) * 2 := by
        gcongr
      have s2 : 8 * 2621440 * (1027 ^ 2 * (2621440 : ℝ) ^ 4 * Y ^ 4) * (2 * Y) * (5000 * e) * 2
          = (160000 * 1027 ^ 2 * (2621440 : ℝ) ^ 5) * Y ^ 5 * e := by ring
      have s3 : (160000 * 1027 ^ 2 * (2621440 : ℝ) ^ 5) * Y ^ 5 * e * n ≤
          (160000 * 1027 ^ 2 * (2621440 : ℝ) ^ 5) * (c' ^ 5 * x ^ 5) * (2 * c * x) := by
        have : Y ^ 5 * (e * n) ≤ (c' ^ 5 * x ^ 5) * (2 * c * x) :=
          mul_le_mul hY5 hecx (by positivity) (by positivity)
        calc (160000 * 1027 ^ 2 * (2621440 : ℝ) ^ 5) * Y ^ 5 * e * n
            = (160000 * 1027 ^ 2 * (2621440 : ℝ) ^ 5) * (Y ^ 5 * (e * n)) := by ring
          _ ≤ (160000 * 1027 ^ 2 * (2621440 : ℝ) ^ 5) * ((c' ^ 5 * x ^ 5) * (2 * c * x)) := by
            gcongr
          _ = _ := by ring
      have s4 : (160000 * 1027 ^ 2 * (2621440 : ℝ) ^ 5) * (c' ^ 5 * x ^ 5) * (2 * c * x) ≤
          M * x ^ 6 := by
        have hcc : c' ^ 5 * c ≤ (c + 1) * c' ^ 6 := by
          have : c' ^ 5 * c ≤ c' ^ 5 * (c + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          have h6 : c' ^ 5 * (c + 1) ≤ c' ^ 6 * (c + 1) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc'1 (by norm_num)) (by positivity)
          linarith
        have hnum : (160000 * 1027 ^ 2 * (2621440 : ℝ) ^ 5) * 2 ≤ 10 ^ 44 := by norm_num
        calc (160000 * 1027 ^ 2 * (2621440 : ℝ) ^ 5) * (c' ^ 5 * x ^ 5) * (2 * c * x)
            = ((160000 * 1027 ^ 2 * (2621440 : ℝ) ^ 5) * 2) * (c' ^ 5 * c) * x ^ 6 := by ring
          _ ≤ 10 ^ 44 * ((c + 1) * c' ^ 6) * x ^ 6 := by gcongr
          _ = M * x ^ 6 := by rw [hM]; ring
      have s5 : (160000 * 1027 ^ 2 * (2621440 : ℝ) ^ 5) * Y ^ 5 * e * n ≤ 1 * n :=
        (s3.trans s4).trans (by rw [one_mul]; exact hMn)
      have s6 := le_of_mul_le_mul_right s5 hnpos
      exact (s1.trans_eq s2).trans s6
    have hL0 : (0 : ℝ) < (L : ℝ) + 1 := Nat.cast_add_one_pos L
    have hden : (0 : ℝ) < 5000 * e * (2 * ((L : ℝ) + 1) * 2) :=
      mul_pos (mul_pos (by norm_num) he0) (by linarith only [hL0])
    rw [div_div, div_div, le_div_iff₀ hden]
    calc 8 * 2621440 * 2 ^ l * (2 * (B₁ : ℝ) + 1) ^ 2 * (5000 * e * (2 * (↑L + 1) * 2))
        = 2 ^ l * (8 * 2621440 * (2 * (B₁ : ℝ) + 1) ^ 2 * (2 * ((L : ℝ) + 1)) * (5000 * e) * 2) := by
          ring
      _ ≤ 2 ^ l * 1 := by gcongr
      _ = 2 ^ l := mul_one _

open Classical in
/-- **Props 3.3-3.4 in final form** ((3.28)-(3.30)), with every side condition discharged. For all
large `n`, distinct nonzero velocities, `δ ∈ (1/(2n), taoBound c n)` and a pair `(i, j)` with large
rank-three mass (the output of `pigeonhole_pair`), there are `g ≠ 0` (Tao's `v₀`, with `vᵢ, vⱼ ∈ ℤ g`),
a dyadic range `2^L ≤ 20000 c log n + 1` and `l ≤ L` such that at least
`2^l / (5000 e) / (2(L+1)) / 2` indices `k` satisfy `a' vₖ = n' g` with `0 < a' ≤ 8·2621440·2^l`,
`a'` coprime to `n'`, and `|n'| ≤ 48·2621440·2^l·n`. -/
theorem prop34_final {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ v : Fin n → ℤ, Function.Injective v → (∀ i, v i ≠ 0) →
      ∀ δ : ℝ, 1 / (2 * (n : ℝ)) < δ → δ < taoBound c n →
      ∀ i j, m2 v δ i j ≤ 5000 * (2 * n * δ - 1) * ∑ k, m3 v δ i j k →
      ∃ g : ℤ, g ≠ 0 ∧ (∃ h : ℤ, v i = h * g) ∧ (∃ h : ℤ, v j = h * g) ∧
        ∃ L : ℕ, (2 : ℝ) ^ L ≤ 20000 * c * Real.log n + 1 ∧ ∃ l ≤ L,
        (2 : ℝ) ^ l / (5000 * (2 * n * δ - 1)) / (2 * (L + 1)) / 2 ≤
        ((Finset.univ.filter fun k => ∃ a m : ℤ, 0 < a ∧ a ≤ 8 * 2621440 * 2 ^ l ∧
            IsCoprime a m ∧ a * v k = m * g ∧
            (|m| : ℝ) ≤ 48 * 2621440 * 2 ^ l * n).card : ℝ) := by
  filter_upwards [side_conditions hc, eventually_ge_atTop 1] with n hside hn1 v hinj hv δ hδlo hδhi
    i j hij
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hδ : 0 < δ := lt_of_le_of_lt (by positivity) hδlo
  have he : 0 < 2 * n * δ - 1 := by
    have := (div_lt_iff₀ (by positivity)).1 hδlo; linarith
  obtain ⟨L, B₁, hL, hδL, hB₁, hδB, hLc, hexc⟩ := hside δ hδlo hδhi
  obtain ⟨g, h₁, h₂, hg, hcop, hi, hj⟩ := exists_coprime_decomp (b := v j) (hv i)
  obtain ⟨N, hN1, -, l, hl, hcount⟩ :=
    prop34_of_pair v hv hinj hδ he i j hg hcop hi hj hij L B₁ hL hδL hB₁ hδB
  refine ⟨g, hg, ⟨h₁, hi⟩, ⟨h₂, hj⟩, L, hLc, l, Nat.lt_succ_iff.1 (Finset.mem_range.1 hl), ?_⟩
  have hN4 : 4 * (N : ℝ) ≤ n := by
    have h1 : 8 * ((N : ℝ) + 1) * (1 / (2 * n)) < 1 :=
      lt_of_lt_of_le (mul_lt_mul_of_pos_left hδlo (by positivity)) hN1
    have h2 : 8 * ((N : ℝ) + 1) * (1 / (2 * n)) = 4 * (N + 1) / n := by field_simp; ring
    rw [h2, div_lt_one hnpos] at h1; linarith
  have hmono : (Finset.univ.filter fun k => ∃ a m : ℤ, 0 < a ∧ a ≤ 8 * 2621440 * 2 ^ l ∧
        IsCoprime a m ∧ a * v k = m * g ∧ (|m| : ℝ) ≤ 192 * (2621440 * 2 ^ l) * N) ⊆
      (Finset.univ.filter fun k => ∃ a m : ℤ, 0 < a ∧ a ≤ 8 * 2621440 * 2 ^ l ∧
        IsCoprime a m ∧ a * v k = m * g ∧ (|m| : ℝ) ≤ 48 * 2621440 * 2 ^ l * n) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    obtain ⟨a, m, h1, h2, h3, h4, h5⟩ := hk
    refine ⟨a, m, h1, h2, h3, h4, h5.trans ?_⟩
    have : (0 : ℝ) ≤ 2621440 * 2 ^ l := by positivity
    nlinarith
  have hc2 := Finset.card_le_card hmono
  have hc2r : ((Finset.univ.filter fun k => ∃ a m : ℤ, 0 < a ∧ a ≤ 8 * 2621440 * 2 ^ l ∧
        IsCoprime a m ∧ a * v k = m * g ∧ (|m| : ℝ) ≤ 192 * (2621440 * 2 ^ l) * N).card : ℝ) ≤
      ((Finset.univ.filter fun k => ∃ a m : ℤ, 0 < a ∧ a ≤ 8 * 2621440 * 2 ^ l ∧
        IsCoprime a m ∧ a * v k = m * g ∧ (|m| : ℝ) ≤ 48 * 2621440 * 2 ^ l * n).card : ℝ) := by
    exact_mod_cast hc2
  have hx := hexc l
  set main := (2 : ℝ) ^ l / (5000 * (2 * n * δ - 1)) / (2 * (L + 1))
  set c1 := ((Finset.univ.filter fun k => ∃ a m : ℤ, 0 < a ∧ a ≤ 8 * 2621440 * 2 ^ l ∧
        IsCoprime a m ∧ a * v k = m * g ∧ (|m| : ℝ) ≤ 192 * (2621440 * 2 ^ l) * N).card : ℝ)
  set c2 := ((Finset.univ.filter fun k => ∃ a m : ℤ, 0 < a ∧ a ≤ 8 * 2621440 * 2 ^ l ∧
        IsCoprime a m ∧ a * v k = m * g ∧ (|m| : ℝ) ≤ 48 * 2621440 * 2 ^ l * n).card : ℝ)
  linarith only [hx, hcount, hc2r]

/-! ### R6: the union-bound improvement (Tao (3.31) to the end of Section 3) -/

section UnionBound

/-- Pointwise form of Tao (3.32)-(3.33): under coverage, the points of `B_k` covered by some
other `B_l` (`l ∈ S`) are counted at most `2 (F - 1)` times, `F` the multiplicity. -/
lemma excess_pointwise {n : ℕ} (v : Fin n → ℤ) (δ : ℝ) (S : Finset (Fin n)) (t : T)
    (hcov : ∃ i, t ∈ bohr (v i) δ) :
    ∑ k ∈ S, (bohr (v k) δ ∩ ⋃ l ∈ S.erase k, bohr (v l) δ).indicator (1 : T → ℝ) t
      ≤ 2 * (mult v δ t - 1) := by
  classical
  set s := ∑ k ∈ S, (bohr (v k) δ).indicator (1 : T → ℝ) t with hs
  have hle : ∑ k ∈ S, (bohr (v k) δ ∩ ⋃ l ∈ S.erase k, bohr (v l) δ).indicator (1 : T → ℝ) t
      ≤ s :=
    Finset.sum_le_sum fun k _ =>
      Set.indicator_le_indicator_of_subset Set.inter_subset_left (fun _ => zero_le_one) t
  have hsm : s ≤ mult v δ t := by
    rw [mult]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      fun i _ _ => ind_nonneg _ t
  have hm1 : 1 ≤ mult v δ t := by
    obtain ⟨i, hi⟩ := hcov
    calc (1 : ℝ) = (bohr (v i) δ).indicator 1 t := by simp [hi]
      _ ≤ mult v δ t := by
        rw [mult]
        exact Finset.single_le_sum (f := fun j => (bohr (v j) δ).indicator (1 : T → ℝ) t)
          (fun j _ => ind_nonneg _ t) (Finset.mem_univ i)
  by_cases h : ∃ k ∈ S, ∃ l ∈ S, l ≠ k ∧ t ∈ bohr (v k) δ ∧ t ∈ bohr (v l) δ
  · obtain ⟨k, hk, l, hl, hlk, htk, htl⟩ := h
    have h2 : 2 ≤ s := by
      have hsub : ({k, l} : Finset (Fin n)) ⊆ S := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (f := fun k => (bohr (v k) δ).indicator (1 : T → ℝ) t) fun i _ _ => ind_nonneg _ t
      rw [Finset.sum_pair hlk.symm] at this
      simp only [Set.indicator_of_mem htk, Set.indicator_of_mem htl, Pi.one_apply] at this
      linarith
    linarith
  · push Not at h
    have h0 : ∑ k ∈ S, (bohr (v k) δ ∩ ⋃ l ∈ S.erase k, bohr (v l) δ).indicator (1 : T → ℝ) t
        = 0 := by
      refine Finset.sum_eq_zero fun k hk => Set.indicator_of_notMem ?_ _
      rintro ⟨htk, htU⟩
      simp only [Set.mem_iUnion, Finset.mem_erase] at htU
      obtain ⟨l, ⟨hlk, hl⟩, htl⟩ := htU
      exact h k hk l hl hlk htk htl
    rw [h0]; linarith

/-- **Union excess** (Tao (3.33)-(3.34)). If the Bohr sets `B(vᵢ; δ)` cover the circle, then for
every set `S` of indices, `∑_{k ∈ S} m(B_k ∩ ⋃_{l ∈ S, l ≠ k} B_l) ≤ 2 (2nδ - 1)`. -/
theorem union_excess {n : ℕ} (v : Fin n → ℤ) (hv : ∀ i, v i ≠ 0) {δ : ℝ} (h0 : 0 ≤ δ)
    (h1 : δ ≤ 1 / 2) (hcov : ∀ t : T, ∃ i, t ∈ bohr (v i) δ) (S : Finset (Fin n)) :
    ∑ k ∈ S, (volume : Measure T).real (bohr (v k) δ ∩ ⋃ l ∈ S.erase k, bohr (v l) δ)
      ≤ 2 * (2 * n * δ - 1) := by
  have hm : ∀ k, MeasurableSet (bohr (v k) δ ∩ ⋃ l ∈ S.erase k, bohr (v l) δ) := fun k =>
    (measurableSet_bohr _ _).inter
      (Finset.measurableSet_biUnion _ fun l _ => measurableSet_bohr _ _)
  have hmult : Integrable (mult v δ) (volume : Measure T) := by
    unfold mult
    exact integrable_finsetSum _ fun i _ => integrable_ind _ (measurableSet_bohr _ _)
  calc ∑ k ∈ S, (volume : Measure T).real (bohr (v k) δ ∩ ⋃ l ∈ S.erase k, bohr (v l) δ)
      = ∫ t, ∑ k ∈ S,
          (bohr (v k) δ ∩ ⋃ l ∈ S.erase k, bohr (v l) δ).indicator (1 : T → ℝ) t := by
        rw [integral_finsetSum _ fun k _ => integrable_ind _ (hm k)]
        exact Finset.sum_congr rfl fun k _ => (integral_indicator_one (hm k)).symm
    _ ≤ ∫ t, 2 * (mult v δ t - 1) :=
        integral_mono (integrable_finsetSum _ fun k _ => integrable_ind _ (hm k))
          ((hmult.sub (integrable_const 1)).const_mul 2)
          fun t => excess_pointwise v δ S t (hcov t)
    _ = 2 * (2 * n * δ - 1) := by
        rw [integral_const_mul, integral_sub hmult (integrable_const 1),
          integral_mult v δ hv h0 h1]
        simp

/-- **Paired indices** (the form in which both halves of Tao's union bound use (3.34)). If every
`k ∈ S` has a partner `l ∈ S`, `l ≠ k`, with `m(B_k ∩ B_l) ≥ μ`, then `#S · μ ≤ 2 (2nδ - 1)`. -/
theorem card_paired_le {n : ℕ} (v : Fin n → ℤ) (hv : ∀ i, v i ≠ 0) {δ μ : ℝ} (h0 : 0 ≤ δ)
    (h1 : δ ≤ 1 / 2) (hcov : ∀ t : T, ∃ i, t ∈ bohr (v i) δ) (S : Finset (Fin n))
    (hS : ∀ k ∈ S, ∃ l ∈ S, l ≠ k ∧
      μ ≤ (volume : Measure T).real (bohr (v k) δ ∩ bohr (v l) δ)) :
    (S.card : ℝ) * μ ≤ 2 * (2 * n * δ - 1) := by
  refine le_trans ?_ (union_excess v hv h0 h1 hcov S)
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun k hk => ?_
  obtain ⟨l, hl, hlk, hμ⟩ := hS k hk
  refine hμ.trans (measureReal_mono ?_ (measure_ne_top _ _))
  refine Set.inter_subset_inter_right _ fun t ht => ?_
  exact Set.mem_iUnion₂.2 ⟨l, Finset.mem_erase.2 ⟨hlk, hl⟩, ht⟩

/-- **Repeated numerators** (Tao's set `K₁`, (3.35)-(3.36)). If `a vₖ = a' v_l` with
`0 < a, a' ≤ A`, then `vₖ, v_l` are multiples `h₁ w, h₂ w` of one frequency with `|h₁| ≤ a'`,
`|h₂| ≤ a`, so `m(B_k ∩ B_l) ≥ 2δ/A`. -/
theorem m2_ge_of_rational {vk vl a a' : ℤ} (hvk : vk ≠ 0) (ha : 0 < a) (ha' : 0 < a')
    (h : a * vk = a' * vl) {A δ : ℝ} (hA : (a : ℝ) ≤ A) (hA' : (a' : ℝ) ≤ A) (hδ : 0 ≤ δ)
    (hδA : δ / A ≤ 1 / 2) :
    2 * δ / A ≤ (volume : Measure T).real (bohr vk δ ∩ bohr vl δ) := by
  obtain ⟨w, h₁, h₂, hw, hcop, hk, hl⟩ := exists_coprime_decomp (b := vl) hvk
  have he : a * h₁ = a' * h₂ := by
    have : (a * h₁) * w = (a' * h₂) * w := by rw [mul_assoc, mul_assoc, ← hk, ← hl, h]
    exact mul_right_cancel₀ hw this
  have hd1 : h₁ ∣ a' := hcop.dvd_of_dvd_mul_right ⟨a, by rw [← he]; ring⟩
  have hd2 : h₂ ∣ a := hcop.symm.dvd_of_dvd_mul_right ⟨a', by rw [he]; ring⟩
  have hb1 : |h₁| ≤ a' := Int.le_of_dvd ha' ((abs_dvd _ _).2 hd1)
  have hb2 : |h₂| ≤ a := Int.le_of_dvd ha ((abs_dvd _ _).2 hd2)
  have hA0 : 0 < A := lt_of_lt_of_le (by exact_mod_cast ha) hA
  have hr1 : |(h₁ : ℝ)| ≤ A := by
    rw [← Int.cast_abs]; exact le_trans (by exact_mod_cast hb1) hA'
  have hr2 : |(h₂ : ℝ)| ≤ A := by
    rw [← Int.cast_abs]; exact le_trans (by exact_mod_cast hb2) hA
  rw [hk, hl]
  exact bohr_lower_rank_two_height hw hA0 hr1 hr2 hδ hδA

lemma bohr_mono (a : ℤ) {δ δ' : ℝ} (h : δ ≤ δ') : bohr a δ ⊆ bohr a δ' :=
  fun _ ht => le_trans ht h

/-- Tao's major arc `B_{p}(G; η) = {t : ‖G t - c/p‖ ≤ η for some 0 < c < p}`. -/
def majorArc (G : ℤ) (p : ℕ) (η : ℝ) : Set T :=
  ⋃ c ∈ Finset.Ioo 0 p, (fun t : T => G • t) ⁻¹' Metric.closedBall ((((c : ℝ) / p : ℝ)) : T) η

lemma zsmul_frac_eq_zero (u : ℤ) {p : ℕ} (hp : 0 < p) (c : ℕ) :
    ((u * p : ℤ) • ((((c : ℝ) / p : ℝ)) : T)) = 0 := by
  rw [← AddCircle.coe_zsmul, AddCircle.coe_eq_zero_iff]
  refine ⟨u * c, ?_⟩
  have : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  simp only [zsmul_eq_mul]
  push_cast
  field_simp

/-- **Major arcs lie in the Bohr sets** (Tao, after (3.37)): if `v = u p G`, then
`B_p(G; η) ⊆ B(v; |u| p η)`. -/
theorem majorArc_subset {G u v : ℤ} {p : ℕ} (hp : 0 < p) {η : ℝ} (hv : v = u * (p * G)) :
    majorArc G p η ⊆ bohr v (|(u : ℝ)| * p * η) := by
  intro t ht
  simp only [majorArc, Set.mem_iUnion, Set.mem_preimage, Metric.mem_closedBall] at ht
  obtain ⟨c, -, hc⟩ := ht
  set y : T := ((((c : ℝ) / p : ℝ)) : T)
  have hy : ((u * p : ℤ) • y) = 0 := zsmul_frac_eq_zero u hp c
  have hvt : (v • t : T) = (u * p : ℤ) • (G • t) := by rw [hv, ← mul_assoc, smul_smul]
  show dist (v • t : T) 0 ≤ _
  calc dist (v • t : T) 0 = dist ((u * p : ℤ) • (G • t - y)) 0 := by
        rw [hvt, smul_sub, hy, sub_zero]
    _ ≤ |(((u * p : ℤ)) : ℝ)| * dist (G • t - y) 0 := dist_zsmul_le _ _
    _ = |(u : ℝ)| * p * dist (G • t) y := by
        rw [dist_zero_right, ← dist_eq_norm]; push_cast; rw [abs_mul, Nat.abs_cast]
    _ ≤ |(u : ℝ)| * p * η := by gcongr

lemma norm_frac_ge {p : ℕ} (hp : 0 < p) {k : ℤ} (hk : ¬ (p : ℤ) ∣ k) :
    1 / (p : ℝ) ≤ ‖((((k : ℝ) / p : ℝ)) : T)‖ := by
  rw [UnitAddCircle.norm_eq]
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  set m := round ((k : ℝ) / p)
  have : (k : ℝ) / p - m = ((k - m * p : ℤ) : ℝ) / p := by push_cast; field_simp
  rw [this, abs_div, Nat.abs_cast]
  have hne : k - m * p ≠ 0 := fun h => hk ⟨m, by linarith⟩
  have h1 : (1 : ℝ) ≤ |((k - m * p : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hne
  gcongr

/-- **Measure of a major arc**: `m(B_p(G; η)) = 2 (p - 1) η` for `G ≠ 0` and `2ηp < 1`
(the `p - 1` balls around `c/p` are pairwise disjoint). -/
theorem measureReal_majorArc {G : ℤ} (hG : G ≠ 0) {p : ℕ} (hp : 0 < p) {η : ℝ} (hη : 0 ≤ η)
    (hηp : 2 * η * p < 1) :
    (volume : Measure T).real (majorArc G p η) = 2 * ((p : ℝ) - 1) * η := by
  have hpre : majorArc G p η = (fun t : T => G • t) ⁻¹'
      ⋃ c ∈ Finset.Ioo 0 p, Metric.closedBall ((((c : ℝ) / p : ℝ)) : T) η := by
    simp only [majorArc, Set.preimage_iUnion]
  have hmeas : MeasurableSet
      (⋃ c ∈ Finset.Ioo 0 p, Metric.closedBall ((((c : ℝ) / p : ℝ)) : T) η) :=
    Finset.measurableSet_biUnion _ fun c _ => Metric.isClosed_closedBall.measurableSet
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hdisj : Set.PairwiseDisjoint (↑(Finset.Ioo 0 p) : Set ℕ)
      fun c => Metric.closedBall ((((c : ℝ) / p : ℝ)) : T) η := by
    intro c hc c' hc' hne
    rw [Function.onFun, Set.disjoint_left]
    intro z hz hz'
    rw [Metric.mem_closedBall] at hz hz'
    simp only [Finset.coe_Ioo, Set.mem_Ioo] at hc hc'
    have hk : ¬ (p : ℤ) ∣ ((c : ℤ) - c') := by
      intro hd
      have : (c : ℤ) - c' = 0 :=
        Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> omega)
      exact hne (by omega)
    have hlo := norm_frac_ge hp hk
    have hd : ‖((((((c : ℤ) - c' : ℤ) : ℝ) / p : ℝ)) : T)‖ ≤ 2 * η := by
      have : ((((((c : ℤ) - c' : ℤ) : ℝ) / p : ℝ)) : T) =
          ((((c : ℝ) / p : ℝ)) : T) - ((((c' : ℝ) / p : ℝ)) : T) := by
        rw [← AddCircle.coe_sub]; congr 1; push_cast; ring
      rw [this, ← dist_eq_norm]
      calc _ ≤ dist ((((c : ℝ) / p : ℝ)) : T) z + dist z ((((c' : ℝ) / p : ℝ)) : T) :=
            dist_triangle _ _ _
        _ ≤ η + η := add_le_add (by rw [dist_comm]; exact hz) hz'
        _ = 2 * η := by ring
    have : 1 / (p : ℝ) ≤ 2 * η := hlo.trans hd
    rw [div_le_iff₀ (by linarith)] at this
    linarith
  rw [measureReal_def, hpre,
    (Measure.measurePreserving_zsmul (volume : Measure T) hG).measure_preimage
      hmeas.nullMeasurableSet,
    measure_biUnion_finset hdisj fun c _ => Metric.isClosed_closedBall.measurableSet]
  simp_rw [AddCircle.volume_closedBall]
  have h2η : 2 * η ≤ 1 := by nlinarith
  rw [Finset.sum_const, Nat.card_Ioo, ENNReal.toReal_nsmul, min_eq_right h2η,
    ENNReal.toReal_ofReal (by linarith), nsmul_eq_mul, Nat.sub_zero, Nat.cast_sub (by omega)]
  push_cast; ring

/-- **Major arcs inside a pair of Bohr sets** (Tao, (3.37)). If `a vₖ = m g`, `a' v_l = m' g`
in lowest terms and a prime-or-not `p` divides both numerators, there is `G ≠ 0` (Tao's `g/b`,
`b = lcm(a, a')`) with `B_p(G; η) ⊆ B(vₖ; |m| a' η) ∩ B(v_l; |m'| a η)`. -/
theorem majorArc_subset_pair {g vk vl a a' m m' : ℤ} (hg : g ≠ 0) (ha : 0 < a) (ha' : 0 < a')
    (hc : IsCoprime a m) (hc' : IsCoprime a' m') (hk : a * vk = m * g) (hl : a' * vl = m' * g)
    {p : ℕ} (hp : 0 < p) (hpm : (p : ℤ) ∣ m) (hpm' : (p : ℤ) ∣ m') (η : ℝ) (hη : 0 ≤ η) :
    ∃ G : ℤ, G ≠ 0 ∧
      majorArc G p η ⊆ bohr vk (|(m : ℝ)| * a' * η) ∩ bohr vl (|(m' : ℝ)| * a * η) := by
  have hag : a ∣ g := hc.dvd_of_dvd_mul_left ⟨vk, by rw [← hk]⟩
  have hag' : a' ∣ g := hc'.dvd_of_dvd_mul_left ⟨vl, by rw [← hl]⟩
  obtain ⟨G, hG⟩ := lcm_dvd hag hag'
  obtain ⟨r, hr⟩ := dvd_lcm_left a a'
  obtain ⟨r', hr'⟩ := dvd_lcm_right a a'
  have hb : lcm a a' ∣ a * a' := lcm_dvd (dvd_mul_right a a') (dvd_mul_left a' a)
  have hG0 : G ≠ 0 := by rintro rfl; simp at hG; exact hg hG
  have hrd : r ∣ a' := by
    obtain ⟨s, hs⟩ := hb
    exact ⟨s, mul_left_cancel₀ ha.ne' (by rw [hs, hr]; ring)⟩
  have hrd' : r' ∣ a := by
    obtain ⟨s, hs⟩ := hb
    exact ⟨s, mul_left_cancel₀ ha'.ne' (by rw [mul_comm a' a, hs, hr']; ring)⟩
  have hrb : |r| ≤ a' := Int.le_of_dvd ha' ((abs_dvd _ _).2 hrd)
  have hrb' : |r'| ≤ a := Int.le_of_dvd ha ((abs_dvd _ _).2 hrd')
  obtain ⟨q, hq⟩ := hpm
  obtain ⟨q', hq'⟩ := hpm'
  have hvk : vk = (q * r) * (p * G) := by
    refine mul_left_cancel₀ ha.ne' ?_
    rw [hk, hG, hr, hq]; ring
  have hvl : vl = (q' * r') * (p * G) := by
    refine mul_left_cancel₀ ha'.ne' ?_
    rw [hl, hG, hr', hq']; ring
  refine ⟨G, hG0, fun t ht => ⟨?_, ?_⟩⟩
  · refine bohr_mono _ ?_ (majorArc_subset hp hvk ht)
    have : |((q * r : ℤ) : ℝ)| * p = |(m : ℝ)| * |(r : ℝ)| := by
      rw [hq]; push_cast; simp only [abs_mul, Nat.abs_cast]; ring
    rw [this, mul_assoc, mul_assoc]
    gcongr
    rw [← Int.cast_abs]; exact_mod_cast hrb
  · refine bohr_mono _ ?_ (majorArc_subset hp hvl ht)
    have : |((q' * r' : ℤ) : ℝ)| * p = |(m' : ℝ)| * |(r' : ℝ)| := by
      rw [hq']; push_cast; simp only [abs_mul, Nat.abs_cast]; ring
    rw [this, mul_assoc, mul_assoc]
    gcongr
    rw [← Int.cast_abs]; exact_mod_cast hrb'

/-- **Shared factor ⇒ large overlap** (Tao's set `K₂`, (3.37)). In the setting of
`majorArc_subset_pair`, if `|m| a' η ≤ δ`, `|m'| a η ≤ δ` and `2ηp < 1`, then
`m(B(vₖ; δ) ∩ B(v_l; δ)) ≥ 2 (p - 1) η`. -/
theorem m2_ge_of_common_factor {g vk vl a a' m m' : ℤ} (hg : g ≠ 0) (ha : 0 < a)
    (ha' : 0 < a') (hc : IsCoprime a m) (hc' : IsCoprime a' m') (hk : a * vk = m * g)
    (hl : a' * vl = m' * g) {p : ℕ} (hp : 0 < p) (hpm : (p : ℤ) ∣ m) (hpm' : (p : ℤ) ∣ m')
    {η δ : ℝ} (hη : 0 ≤ η) (hηp : 2 * η * p < 1) (hk' : |(m : ℝ)| * a' * η ≤ δ)
    (hl' : |(m' : ℝ)| * a * η ≤ δ) :
    2 * ((p : ℝ) - 1) * η ≤ (volume : Measure T).real (bohr vk δ ∩ bohr vl δ) := by
  obtain ⟨G, hG, hsub⟩ := majorArc_subset_pair hg ha ha' hc hc' hk hl hp hpm hpm' η hη
  rw [← measureReal_majorArc hG hp hη hηp]
  refine measureReal_mono (hsub.trans (Set.inter_subset_inter (bohr_mono _ hk')
    (bohr_mono _ hl'))) (measure_ne_top _ _)

/-- **Unpartnered indices are few** (Tao's `-1` terms after (3.37)). Among the indices whose key
has a factor `p ∈ P`, all but at most `#P` share such a factor with another index of `S`. -/
theorem card_le_partnered_add {ι : Type*} [DecidableEq ι] (S : Finset ι) (P : Finset ℕ)
    (key : ι → ℤ) :
    (S.filter fun k => ∃ p ∈ P, (p : ℤ) ∣ key k).card ≤
      (S.filter fun k => ∃ p ∈ P, (p : ℤ) ∣ key k ∧ ∃ l ∈ S, l ≠ k ∧ (p : ℤ) ∣ key l).card
        + P.card := by
  classical
  set A := S.filter fun k => ∃ p ∈ P, (p : ℤ) ∣ key k
  set U := S.filter fun k => ∃ p ∈ P, (p : ℤ) ∣ key k ∧ ∃ l ∈ S, l ≠ k ∧ (p : ℤ) ∣ key l
  have hsplit : A ⊆ U ∪ (A \ U) := by
    intro x hx; by_cases h : x ∈ U
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hx, h⟩)
  have hcard : (A \ U).card ≤ P.card := by
    let f : ι → ℕ := fun k => if h : ∃ p ∈ P, (p : ℤ) ∣ key k then h.choose else 0
    have hf : ∀ k ∈ A, f k ∈ P ∧ (f k : ℤ) ∣ key k := by
      intro k hk
      have h : ∃ p ∈ P, (p : ℤ) ∣ key k := (Finset.mem_filter.1 hk).2
      simp only [f, h, ↓reduceDIte]
      exact h.choose_spec
    refine Finset.card_le_card_of_injOn f (fun k hk => (hf k (Finset.mem_sdiff.1 hk).1).1) ?_
    intro k hk k' hk' hkk
    simp only [Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe] at hk hk'
    by_contra hne
    obtain ⟨hpk, hdk⟩ := hf k hk.1
    obtain ⟨-, hdk'⟩ := hf k' hk'.1
    apply hk.2
    refine Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hk.1).1, f k, hpk, hdk, k',
      (Finset.mem_filter.1 hk'.1).1, Ne.symm hne, ?_⟩
    rw [hkk]; exact hdk'
  calc A.card ≤ (U ∪ (A \ U)).card := Finset.card_le_card hsplit
    _ ≤ U.card + (A \ U).card := Finset.card_union_le _ _
    _ ≤ U.card + P.card := by omega

end UnionBound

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
