/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Skyler Niedzielski.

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

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.MeasureTheory.OuterMeasure.AE
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# Koksma's metric equidistribution theorem (1935)

Self-contained proof of Koksma's metric theorem (`Bugeaud61.problem_10_61.variants.almost_every`):
for every real number $\alpha > 1$, the sequence $(\xi \alpha^{n+1})_{n \ge 0}$ is equidistributed
modulo $1$ for Lebesgue-almost every $\xi \in \mathbb{R}$.

*Proof outline:*
1. **Weyl's criterion**: using density of trigonometric polynomials in $C(\mathbb{R}/\mathbb{Z}, \mathbb{C})$
   (`span_fourier_closure_eq_top`), vanishing Cesàro means of $e(m s_k)$ for all $m \in \mathbb{Z} \setminus \{0\}$
   implies Cesàro convergence for every $1$-periodic continuous function, and hence (via piecewise-linear
   trapezoid approximations and shift invariance) equidistribution on every subinterval $[c, d] \subseteq [0, 1]$.
2. **$L^2$ orthogonality on $[-K, K]$**: for $m \ne 0$, the exponential sum
   $S_N(\xi) = \sum_{k=0}^{N-1} e(m \xi \alpha^{k+1})$ satisfies
   $\int_{-K}^K |S_N(\xi)|^2 \, d\xi \le C(\alpha, K) \, N$.
3. **Tonelli + $r^2$ subsequence sandwich**: summing along $N_r = (r + 1)^2$ gives
   $\int_{-K}^K \sum_{r=0}^\infty |S_{(r+1)^2}(\xi) / (r+1)^2|^2 \, d\xi < \infty$, so
   $S_{(r+1)^2}(\xi) / (r+1)^2 \to 0$ almost everywhere on $[-K, K]$. Sandwiching
   $r^2 \le N < (r+1)^2$ extends convergence to all $N \to \infty$, and taking a countable
   intersection over $m \in \mathbb{Z} \setminus \{0\}$ and $K \in \mathbb{N}$ yields the theorem.

*Reference:*
- [Kok35] Koksma, Jurjen F. "Ein mengentheoretischer Satz über die Gleichverteilung
  modulo Eins." Compositio Mathematica 2 (1935): 250-258.
-/

@[expose] public section

open scoped Topology

/--
A sequence `(s_1, s_2, s_3, ...)` of real numbers is said to be equidistributed on
an interval `[a, b]` if for every subinterval `[c, d]` of `[a, b]` we have
`lim_{n→ ∞} |{s_1, ..., s_n} ∩ [c, d]| / n = (d - c)/(b-a)`
-/
def IsEquidistributed (a b : ℝ) (s : ℕ → ℝ) : Prop :=
  ∀ c d, c ≤ d → Set.Icc c d ⊆ Set.Icc a b →
  Filter.atTop.Tendsto (fun n => ((Finset.range n).filter
    fun m => s m ∈ Set.Icc c d).card / (n : ℝ)) (𝓝 <| (d - c) / (b - a))

/--
A sequence `(s_1, s_2, s_3, ...)` of real numbers is said to be equidistributed
modulo 1 or uniformly distributed modulo 1 if the sequence of the fractional parts of
`a_n`, denoted by `(a_n)` or by `a_n − ⌊a_n⌋`, is equidistributed in the interval `[0, 1]`.
-/
def IsEquidistributedModuloOne (s : ℕ → ℝ) : Prop :=
  IsEquidistributed 0 1 (fun n => Int.fract (s n))

namespace Bugeaud61

section Helpers

open Filter MeasureTheory

/-- The additive character $e(x) = \exp(2\pi i x)$. -/
private noncomputable def eChar (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))

private lemma eChar_eq_exp_mul_I (x : ℝ) :
    eChar x = Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) := by
  unfold eChar
  congr 1
  push_cast
  ring

private lemma norm_eChar (x : ℝ) : ‖eChar x‖ = 1 := by
  rw [eChar_eq_exp_mul_I]
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * x)

private lemma eChar_add (x y : ℝ) : eChar (x + y) = eChar x * eChar y := by
  unfold eChar
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma eChar_sub (x y : ℝ) : eChar (x - y) = eChar x * starRingEnd ℂ (eChar y) := by
  rw [eChar_eq_exp_mul_I, eChar_eq_exp_mul_I, eChar_eq_exp_mul_I]
  rw [← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma eChar_int (m : ℤ) : eChar (m : ℝ) = 1 := by
  unfold eChar
  have : 2 * (Real.pi : ℂ) * Complex.I * ((m : ℝ) : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [this]
  exact Complex.exp_int_mul_two_pi_mul_I m

private lemma continuous_eChar : Continuous eChar := by
  unfold eChar
  exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

private lemma fourier_one_coe (m : ℤ) (x : ℝ) :
    fourier (T := (1 : ℝ)) m (x : AddCircle (1 : ℝ)) = eChar ((m : ℝ) * x) := by
  rw [fourier_coe_apply]
  unfold eChar
  push_cast
  simp only [div_one]
  congr 1
  ring

/-- Weyl's exponential-sum equidistribution condition for a real sequence `s`. -/
private def WeylCond (s : ℕ → ℝ) : Prop :=
  ∀ m : ℤ, m ≠ 0 →
    Tendsto (fun N : ℕ => (∑ k ∈ Finset.range N, eChar ((m : ℝ) * s k)) / (N : ℂ)) atTop (𝓝 0)

private lemma weylCond_add_const {s : ℕ → ℝ} (hs : WeylCond s) (t₀ : ℝ) :
    WeylCond (fun k => s k + t₀) := by
  intro m hm
  have h1 := (hs m hm).const_mul (eChar ((m : ℝ) * t₀))
  rw [mul_zero] at h1
  refine h1.congr fun N => ?_
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← eChar_add]
  congr 1
  ring

private lemma integral_fourier_one (m : ℤ) :
    (∫ t in (0 : ℝ)..1, fourier (T := (1 : ℝ)) m (t : AddCircle (1 : ℝ))) =
      if m = 0 then (1 : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp
  · rw [ite_eq_right hm]
    have hfun : (fun t : ℝ => fourier (T := (1 : ℝ)) m (t : AddCircle (1 : ℝ))) =
        fun t : ℝ => Complex.exp ((2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) * (t : ℂ)) := by
      ext t
      rw [fourier_one_coe]
      unfold eChar
      congr 1
      push_cast
      ring
    rw [hfun]
    have hc : (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero) ?_
      · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      · exact Int.cast_ne_zero.mpr hm
    rw [integral_exp_mul_complex hc]
    have h1 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (1 : ℝ)) = 1 := by
      have : 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * ((1 : ℝ) : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [this]
      exact Complex.exp_int_mul_two_pi_mul_I m
    rw [h1]
    simp

/-- Cesàro convergence for all trigonometric polynomials in `span ℂ (range (fourier (T := 1)))`. -/
private lemma tendsto_cesaro_of_mem_span_fourier {s : ℕ → ℝ} (hs : WeylCond s)
    {P : C(AddCircle (1 : ℝ), ℂ)}
    (hP : P ∈ Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ))))) :
    Tendsto (fun N : ℕ => (∑ k ∈ Finset.range N, P (s k : AddCircle (1 : ℝ))) / (N : ℂ))
      atTop (𝓝 (∫ t in (0 : ℝ)..1, P (t : AddCircle (1 : ℝ)))) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hP
  · rintro _ ⟨m, rfl⟩
    rw [integral_fourier_one]
    by_cases hm : m = 0
    · subst hm
      simp only [↓reduceIte]
      refine Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      simp only [fourier_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact (div_self hN0).symm
    · simp only [hm, ↓reduceIte]
      refine (hs m hm).congr fun N => ?_
      congr 1
      refine Finset.sum_congr rfl fun k _ => (fourier_one_coe m (s k)).symm
  · simp only [ContinuousMap.zero_apply, Finset.sum_const_zero, zero_div, intervalIntegral.integral_zero]
    exact tendsto_const_nhds
  · intro f g _ _ hf hg
    have hf_int : IntervalIntegrable (fun t : ℝ => f (t : AddCircle (1 : ℝ))) volume 0 1 :=
      (f.continuous.comp (AddCircle.continuous_mk' 1)).intervalIntegrable 0 1
    have hg_int : IntervalIntegrable (fun t : ℝ => g (t : AddCircle (1 : ℝ))) volume 0 1 :=
      (g.continuous.comp (AddCircle.continuous_mk' 1)).intervalIntegrable 0 1
    have hadd := hf.add hg
    rw [← intervalIntegral.integral_add hf_int hg_int] at hadd
    refine hadd.congr fun N => ?_
    simp only [ContinuousMap.add_apply, Finset.sum_add_distrib, add_div]
  · intro c f _ hf
    have hsmul := hf.const_mul c
    have hint : c * ∫ t in (0 : ℝ)..1, f (t : AddCircle (1 : ℝ)) =
        ∫ t in (0 : ℝ)..1, (c • f) (t : AddCircle (1 : ℝ)) := by
      simp only [ContinuousMap.smul_apply, smul_eq_mul]
      exact (intervalIntegral.integral_const_mul c _).symm
    rw [hint] at hsmul
    refine hsmul.congr fun N => ?_
    simp only [ContinuousMap.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_div_assoc']

/-- Cesàro convergence for every continuous function on `AddCircle (1 : ℝ)` via uniform density of
trigonometric polynomials (`span_fourier_closure_eq_top`). -/
private lemma tendsto_cesaro_continuousMap_addCircle {s : ℕ → ℝ} (hs : WeylCond s)
    (f : C(AddCircle (1 : ℝ), ℂ)) :
    Tendsto (fun N : ℕ => (∑ k ∈ Finset.range N, f (s k : AddCircle (1 : ℝ))) / (N : ℂ))
      atTop (𝓝 (∫ t in (0 : ℝ)..1, f (t : AddCircle (1 : ℝ)))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hdense : f ∈ closure (Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ)))) :
      Set C(AddCircle (1 : ℝ), ℂ)) := by
    have htop := span_fourier_closure_eq_top (T := (1 : ℝ))
    have hf_top : f ∈ (⊤ : Submodule ℂ C(AddCircle (1 : ℝ), ℂ)) := trivial
    rw [← htop] at hf_top
    exact hf_top
  rw [Metric.mem_closure_iff] at hdense
  obtain ⟨P, hP_mem, hPf⟩ := hdense (ε / 3) (by positivity)
  have hP_norm : ‖f - P‖ < ε / 3 := by rwa [dist_eq_norm] at hPf
  have hP_tend := tendsto_cesaro_of_mem_span_fourier hs hP_mem
  rw [Metric.tendsto_atTop] at hP_tend
  obtain ⟨N₀, hN₀⟩ := hP_tend (ε / 3) (by positivity)
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hN0' : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiff_sum : ‖(∑ k ∈ Finset.range N, f (s k : AddCircle (1 : ℝ))) / (N : ℂ) -
      (∑ k ∈ Finset.range N, P (s k : AddCircle (1 : ℝ))) / (N : ℂ)‖ ≤ ε / 3 := by
    rw [← sub_div, ← Finset.sum_sub_distrib, norm_div, Complex.norm_natCast]
    have hsum_le : ‖∑ k ∈ Finset.range N, (f (s k : AddCircle (1 : ℝ)) - P (s k : AddCircle (1 : ℝ)))‖ ≤
        (N : ℝ) * (ε / 3) := by
      calc ‖∑ k ∈ Finset.range N, (f (s k : AddCircle (1 : ℝ)) - P (s k : AddCircle (1 : ℝ)))‖
          ≤ ∑ k ∈ Finset.range N, ‖f (s k : AddCircle (1 : ℝ)) - P (s k : AddCircle (1 : ℝ))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _k ∈ Finset.range N, (ε / 3) := by
            refine Finset.sum_le_sum fun k _ => ?_
            have hpt : ‖(f - P) (s k : AddCircle (1 : ℝ))‖ ≤ ‖f - P‖ := ContinuousMap.norm_coe_le_norm _ _
            exact le_trans hpt hP_norm.le
        _ = (N : ℝ) * (ε / 3) := by simp
    rw [div_le_iff₀ hNpos]
    linarith
  have hdiff_int : ‖(∫ t in (0 : ℝ)..1, P (t : AddCircle (1 : ℝ))) -
      (∫ t in (0 : ℝ)..1, f (t : AddCircle (1 : ℝ)))‖ ≤ ε / 3 := by
    have hf_int : IntervalIntegrable (fun t : ℝ => f (t : AddCircle (1 : ℝ))) volume 0 1 :=
      (f.continuous.comp (AddCircle.continuous_mk' 1)).intervalIntegrable 0 1
    have hP_int : IntervalIntegrable (fun t : ℝ => P (t : AddCircle (1 : ℝ))) volume 0 1 :=
      (P.continuous.comp (AddCircle.continuous_mk' 1)).intervalIntegrable 0 1
    rw [← intervalIntegral.integral_sub hP_int hf_int]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := ε / 3)
      (f := fun t : ℝ => P (t : AddCircle (1 : ℝ)) - f (t : AddCircle (1 : ℝ))) fun t _ => by
        rw [norm_sub_rev]
        have hpt : ‖(f - P) (t : AddCircle (1 : ℝ))‖ ≤ ‖f - P‖ := ContinuousMap.norm_coe_le_norm _ _
        exact le_trans hpt hP_norm.le
    simpa using hle
  have hmid : ‖(∑ k ∈ Finset.range N, P (s k : AddCircle (1 : ℝ))) / (N : ℂ) -
      ∫ t in (0 : ℝ)..1, P (t : AddCircle (1 : ℝ))‖ < ε / 3 := by
    simpa [dist_eq_norm] using hN₀ N hN0'
  rw [dist_eq_norm]
  have htri : (∑ k ∈ Finset.range N, f (s k : AddCircle (1 : ℝ))) / (N : ℂ) -
      ∫ t in (0 : ℝ)..1, f (t : AddCircle (1 : ℝ)) =
      ((∑ k ∈ Finset.range N, f (s k : AddCircle (1 : ℝ))) / (N : ℂ) -
        (∑ k ∈ Finset.range N, P (s k : AddCircle (1 : ℝ))) / (N : ℂ)) +
      ((∑ k ∈ Finset.range N, P (s k : AddCircle (1 : ℝ))) / (N : ℂ) -
        ∫ t in (0 : ℝ)..1, P (t : AddCircle (1 : ℝ))) +
      ((∫ t in (0 : ℝ)..1, P (t : AddCircle (1 : ℝ))) -
        ∫ t in (0 : ℝ)..1, f (t : AddCircle (1 : ℝ))) := by ring
  rw [htri]
  calc ‖_ + _ + _‖
      ≤ ‖_ + _‖ + ‖_‖ := norm_add_le _ _
    _ ≤ (‖_‖ + ‖_‖) + ‖_‖ := by gcongr; exact norm_add_le _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-- Real-valued periodic version: for any continuous `g : ℝ → ℝ` with `g 0 = g 1`,
the Cesàro means of `g (Int.fract (s k))` converge to `∫ t in 0..1, g t`. -/
private lemma tendsto_cesaro_real_periodic {s : ℕ → ℝ} (hs : WeylCond s)
    {g : ℝ → ℝ} (hg_cont : Continuous g) (hg01 : g 0 = g 1) :
    Tendsto (fun N : ℕ => (∑ k ∈ Finset.range N, g (Int.fract (s k))) / (N : ℝ))
      atTop (𝓝 (∫ t in (0 : ℝ)..1, g t)) := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  let f : C(AddCircle (1 : ℝ), ℂ) :=
    ⟨fun x => Complex.ofReal (AddCircle.liftIco (1 : ℝ) 0 g x),
      Complex.continuous_ofReal.comp (AddCircle.liftIco_zero_continuous hg01 hg_cont.continuousOn)⟩
  have hcoe_fract : ∀ y : ℝ, ((Int.fract y : ℝ) : AddCircle (1 : ℝ)) = (y : AddCircle (1 : ℝ)) := by
    intro y
    rw [QuotientAddGroup.eq]
    exact ⟨⌊y⌋, by simp [← Int.self_sub_floor]⟩
  have hf_at : ∀ y : ℝ, f (y : AddCircle (1 : ℝ)) = (g (Int.fract y) : ℂ) := by
    intro y
    rw [← hcoe_fract y]
    show Complex.ofReal (AddCircle.liftIco (1 : ℝ) 0 g ((Int.fract y : ℝ) : AddCircle (1 : ℝ))) = _
    rw [AddCircle.liftIco_zero_coe_apply ⟨Int.fract_nonneg y, Int.fract_lt_one y⟩]
  have hf_on_Icc : ∀ t ∈ Set.Icc (0 : ℝ) 1, f (t : AddCircle (1 : ℝ)) = (g t : ℂ) := by
    intro t ht
    by_cases ht1 : t = 1
    · subst ht1
      have h10 : ((1 : ℝ) : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ)) := by
        rw [QuotientAddGroup.eq]; exact ⟨-1, by simp⟩
      show Complex.ofReal (AddCircle.liftIco (1 : ℝ) 0 g ((1 : ℝ) : AddCircle (1 : ℝ))) = (g 1 : ℂ)
      rw [h10, AddCircle.liftIco_zero_coe_apply ⟨le_rfl, zero_lt_one⟩, hg01]
    · show Complex.ofReal (AddCircle.liftIco (1 : ℝ) 0 g (t : AddCircle (1 : ℝ))) = (g t : ℂ)
      rw [AddCircle.liftIco_zero_coe_apply ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩]
  have hint_eq : (∫ t in (0 : ℝ)..1, f (t : AddCircle (1 : ℝ))) = Complex.ofReal (∫ t in (0 : ℝ)..1, g t) := by
    have hcongr : (∫ t in (0 : ℝ)..1, f (t : AddCircle (1 : ℝ))) = ∫ t in (0 : ℝ)..1, (g t : ℂ) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le zero_le_one] at ht
      exact hf_on_Icc t ht
    rw [hcongr]
    exact Complex.ofRealCLM.intervalIntegral_comp_comm (hg_cont.intervalIntegrable 0 1)
  have htend := (Complex.continuous_re.tendsto _).comp (tendsto_cesaro_continuousMap_addCircle hs f)
  rw [hint_eq, Complex.ofReal_re] at htend
  refine htend.congr fun N => ?_
  simp only [Function.comp_apply, hf_at, ← Complex.ofReal_sum, ← Complex.ofReal_natCast,
    ← Complex.ofReal_div, Complex.ofReal_re]

/-! ### Piecewise-linear trapezoid approximations for Weyl's criterion -/

private noncomputable def trap (a b δ t : ℝ) : ℝ :=
  max 0 (min 1 (min ((t - (a - δ)) / δ) (((b + δ) - t) / δ)))

private lemma continuous_trap (a b δ : ℝ) : Continuous (trap a b δ) := by
  unfold trap
  exact continuous_const.max (continuous_const.min
    (((continuous_id.sub continuous_const).div_const δ).min
      ((continuous_const.sub continuous_id).div_const δ)))

private lemma trap_nonneg (a b δ t : ℝ) : 0 ≤ trap a b δ t :=
  le_max_left _ _

private lemma trap_le_one (a b δ t : ℝ) : trap a b δ t ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma trap_eq_one_of_mem {a b δ t : ℝ} (hδ : 0 < δ) (ht : t ∈ Set.Icc a b) :
    trap a b δ t = 1 := by
  unfold trap
  have h1 : 1 ≤ (t - (a - δ)) / δ := by rw [le_div_iff₀ hδ]; linarith [ht.1]
  have h2 : 1 ≤ ((b + δ) - t) / δ := by rw [le_div_iff₀ hδ]; linarith [ht.2]
  have hmin : min 1 (min ((t - (a - δ)) / δ) (((b + δ) - t) / δ)) = 1 :=
    min_eq_left (le_min h1 h2)
  rw [hmin]
  exact max_eq_right zero_le_one

private lemma trap_eq_zero_of_le {a b δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ a - δ) :
    trap a b δ t = 0 := by
  unfold trap
  have h1 : (t - (a - δ)) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  have hmin : min 1 (min ((t - (a - δ)) / δ) (((b + δ) - t) / δ)) ≤ 0 :=
    le_trans (min_le_right _ _) (le_trans (min_le_left _ _) h1)
  exact max_eq_left hmin

private lemma trap_eq_zero_of_ge {a b δ t : ℝ} (hδ : 0 < δ) (ht : b + δ ≤ t) :
    trap a b δ t = 0 := by
  unfold trap
  have h2 : ((b + δ) - t) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  have hmin : min 1 (min ((t - (a - δ)) / δ) (((b + δ) - t) / δ)) ≤ 0 :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) h2)
  exact max_eq_left hmin

private lemma integral_trap_le {a b δ : ℝ} (hδ : 0 < δ) (ha : 0 ≤ a - δ) (hab : a ≤ b)
    (hb : b + δ ≤ 1) :
    (∫ t in (0 : ℝ)..1, trap a b δ t) ≤ (b - a) + 2 * δ := by
  have hint : ∀ x y : ℝ, IntervalIntegrable (trap a b δ) volume x y :=
    fun x y => (continuous_trap a b δ).intervalIntegrable x y
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals (hint 0 (a - δ)) (hint (a - δ) 1)
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (hint (a - δ) (b + δ)) (hint (b + δ) 1)
  have hleft : (∫ t in (0 : ℝ)..(a - δ), trap a b δ t) = 0 := by
    have hcongr : (∫ t in (0 : ℝ)..(a - δ), trap a b δ t) = ∫ _t in (0 : ℝ)..(a - δ), (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le ha] at ht
      exact trap_eq_zero_of_le hδ ht.2
    rw [hcongr, intervalIntegral.integral_zero]
  have hright : (∫ t in (b + δ)..1, trap a b δ t) = 0 := by
    have hcongr : (∫ t in (b + δ)..1, trap a b δ t) = ∫ _t in (b + δ)..1, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hb] at ht
      exact trap_eq_zero_of_ge hδ ht.1
    rw [hcongr, intervalIntegral.integral_zero]
  have hmid : (∫ t in (a - δ)..(b + δ), trap a b δ t) ≤ (b + δ) - (a - δ) := by
    calc (∫ t in (a - δ)..(b + δ), trap a b δ t)
        ≤ ∫ _t in (a - δ)..(b + δ), (1 : ℝ) :=
          intervalIntegral.integral_mono_on (by linarith) (hint _ _) intervalIntegrable_const
            fun t _ => trap_le_one a b δ t
      _ = (b + δ) - (a - δ) := by simp
  linarith

private lemma le_integral_trap {a b δ : ℝ} (hδ : 0 < δ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    b - a ≤ ∫ t in (0 : ℝ)..1, trap a b δ t := by
  have hint : ∀ x y : ℝ, IntervalIntegrable (trap a b δ) volume x y :=
    fun x y => (continuous_trap a b δ).intervalIntegrable x y
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals (hint 0 a) (hint a 1)
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (hint a b) (hint b 1)
  have hleft : 0 ≤ ∫ t in (0 : ℝ)..a, trap a b δ t :=
    intervalIntegral.integral_nonneg ha fun t _ => trap_nonneg a b δ t
  have hright : 0 ≤ ∫ t in b..1, trap a b δ t :=
    intervalIntegral.integral_nonneg hb fun t _ => trap_nonneg a b δ t
  have hmid : (∫ t in a..b, trap a b δ t) = b - a := by
    have hcongr : (∫ t in a..b, trap a b δ t) = ∫ _t in a..b, (1 : ℝ) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hab] at ht
      exact trap_eq_one_of_mem hδ ht
    rw [hcongr]
    simp
  linarith

/-- Interior subintervals `0 < c ≤ d < 1` satisfy equidistribution under Weyl's condition. -/
private lemma tendsto_Icc_interior_of_weyl {s : ℕ → ℝ} (hs : WeylCond s)
    {c d : ℝ} (hc : 0 < c) (hcd : c ≤ d) (hd : d < 1) :
    Tendsto (fun n => (((Finset.range n).filter fun m => Int.fract (s m) ∈ Set.Icc c d).card : ℝ) / (n : ℝ))
      atTop (𝓝 (d - c)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Upper bound via `trap c d δ_hi`
  set δ_hi := min (min c (1 - d)) (ε / 4)
  have hδ_hi_pos : 0 < δ_hi := lt_min (lt_min hc (by linarith)) (by positivity)
  have hδ_hi_c : δ_hi ≤ c := le_trans (min_le_left _ _) (min_le_left _ _)
  have hδ_hi_d : δ_hi ≤ 1 - d := le_trans (min_le_left _ _) (min_le_right _ _)
  have hδ_hi_ε : δ_hi ≤ ε / 4 := min_le_right _ _
  have hhi_0 : trap c d δ_hi 0 = 0 := trap_eq_zero_of_le hδ_hi_pos (by linarith)
  have hhi_1 : trap c d δ_hi 1 = 0 := trap_eq_zero_of_ge hδ_hi_pos (by linarith)
  have hhi_tend := tendsto_cesaro_real_periodic hs (continuous_trap c d δ_hi) (hhi_0.trans hhi_1.symm)
  have hhi_int : (∫ t in (0 : ℝ)..1, trap c d δ_hi t) ≤ (d - c) + 2 * δ_hi :=
    integral_trap_le hδ_hi_pos (by linarith) hcd (by linarith)
  have hhi_ev : ∀ᶠ n in atTop,
      (((Finset.range n).filter fun m => Int.fract (s m) ∈ Set.Icc c d).card : ℝ) / (n : ℝ) <
        (d - c) + ε := by
    have h1 : ∀ᶠ n in atTop,
        (∑ k ∈ Finset.range n, trap c d δ_hi (Int.fract (s k))) / (n : ℝ) <
          (∫ t in (0 : ℝ)..1, trap c d δ_hi t) + ε / 4 :=
      hhi_tend.eventually (gt_mem_nhds (by linarith))
    filter_upwards [h1] with n hn
    have hcount_le : (((Finset.range n).filter fun m => Int.fract (s m) ∈ Set.Icc c d).card : ℝ) ≤
        ∑ k ∈ Finset.range n, trap c d δ_hi (Int.fract (s k)) := by
      have hcard : (((Finset.range n).filter fun m => Int.fract (s m) ∈ Set.Icc c d).card : ℝ) =
          ∑ k ∈ Finset.range n, if Int.fract (s k) ∈ Set.Icc c d then (1 : ℝ) else 0 := by
        simp [Finset.sum_boole]
      rw [hcard]
      refine Finset.sum_le_sum fun k _ => ?_
      split_ifs with hmem
      · rw [trap_eq_one_of_mem hδ_hi_pos hmem]
      · exact trap_nonneg _ _ _ _
    have hdiv_le : (((Finset.range n).filter fun m => Int.fract (s m) ∈ Set.Icc c d).card : ℝ) / (n : ℝ) ≤
        (∑ k ∈ Finset.range n, trap c d δ_hi (Int.fract (s k))) / (n : ℝ) :=
      div_le_div_of_nonneg_right hcount_le (Nat.cast_nonneg n)
    linarith
  -- Lower bound: trivial if `d - c ≤ ε`, else via `trap (c + δ_lo) (d - δ_lo) δ_lo`
  have hlo_ev : ∀ᶠ n in atTop,
      (d - c) - ε <
        (((Finset.range n).filter fun m => Int.fract (s m) ∈ Set.Icc c d).card : ℝ) / (n : ℝ) := by
    by_cases hsmall : d - c ≤ ε / 2
    · refine Filter.Eventually.of_forall fun n => ?_
      have hnn : 0 ≤ (((Finset.range n).filter fun m => Int.fract (s m) ∈ Set.Icc c d).card : ℝ) / (n : ℝ) :=
        div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      linarith
    · push Not at hsmall
      set δ_lo := min ((d - c) / 3) (ε / 4)
      have hδ_lo_pos : 0 < δ_lo := lt_min (by linarith) (by positivity)
      have hδ_lo_cd : δ_lo ≤ (d - c) / 3 := min_le_left _ _
      have hδ_lo_ε : δ_lo ≤ ε / 4 := min_le_right _ _
      have hlo_0 : trap (c + δ_lo) (d - δ_lo) δ_lo 0 = 0 :=
        trap_eq_zero_of_le hδ_lo_pos (by linarith)
      have hlo_1 : trap (c + δ_lo) (d - δ_lo) δ_lo 1 = 0 :=
        trap_eq_zero_of_ge hδ_lo_pos (by linarith)
      have hlo_tend := tendsto_cesaro_real_periodic hs
        (continuous_trap (c + δ_lo) (d - δ_lo) δ_lo) (hlo_0.trans hlo_1.symm)
      have hlo_int : (d - δ_lo) - (c + δ_lo) ≤ ∫ t in (0 : ℝ)..1, trap (c + δ_lo) (d - δ_lo) δ_lo t :=
        le_integral_trap hδ_lo_pos (by linarith) (by linarith) (by linarith)
      have h1 : ∀ᶠ n in atTop,
          (∫ t in (0 : ℝ)..1, trap (c + δ_lo) (d - δ_lo) δ_lo t) - ε / 4 <
            (∑ k ∈ Finset.range n, trap (c + δ_lo) (d - δ_lo) δ_lo (Int.fract (s k))) / (n : ℝ) :=
        hlo_tend.eventually (lt_mem_nhds (by linarith))
      filter_upwards [h1] with n hn
      have hle_count : ∑ k ∈ Finset.range n, trap (c + δ_lo) (d - δ_lo) δ_lo (Int.fract (s k)) ≤
          (((Finset.range n).filter fun m => Int.fract (s m) ∈ Set.Icc c d).card : ℝ) := by
        have hcard : (((Finset.range n).filter fun m => Int.fract (s m) ∈ Set.Icc c d).card : ℝ) =
            ∑ k ∈ Finset.range n, if Int.fract (s k) ∈ Set.Icc c d then (1 : ℝ) else 0 := by
          simp [Finset.sum_boole]
        rw [hcard]
        refine Finset.sum_le_sum fun k _ => ?_
        split_ifs with hmem
        · exact trap_le_one _ _ _ _
        · rw [Set.mem_Icc, not_and_or, not_le, not_le] at hmem
          rcases hmem with hlt | hgt
          · rw [trap_eq_zero_of_le hδ_lo_pos (by linarith)]
          · rw [trap_eq_zero_of_ge hδ_lo_pos (by linarith)]
      have hdiv_le : (∑ k ∈ Finset.range n, trap (c + δ_lo) (d - δ_lo) δ_lo (Int.fract (s k))) / (n : ℝ) ≤
          (((Finset.range n).filter fun m => Int.fract (s m) ∈ Set.Icc c d).card : ℝ) / (n : ℝ) :=
        div_le_div_of_nonneg_right hle_count (Nat.cast_nonneg n)
      linarith
  have hboth := hhi_ev.and hlo_ev
  rw [Filter.eventually_atTop] at hboth
  obtain ⟨N₀, hN₀⟩ := hboth
  refine ⟨N₀, fun n hn => ?_⟩
  obtain ⟨hhi, hlo⟩ := hN₀ n hn
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Shift identity moving `[0, d]` (`0 ≤ d < 1`) strictly into `(0, 1)`. -/
private lemma fract_mem_Icc_zero_iff_shift {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) (x : ℝ) :
    Int.fract x ∈ Set.Icc 0 d ↔
      Int.fract (x + (1 - d) / 2) ∈ Set.Icc ((1 - d) / 2) (d + (1 - d) / 2) := by
  set δ := (1 - d) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hx0 : 0 ≤ Int.fract x := Int.fract_nonneg x
  have hx1 : Int.fract x < 1 := Int.fract_lt_one x
  have hshift : Int.fract (x + δ) = Int.fract (Int.fract x + δ) := by
    have : x + δ = (Int.fract x + δ) + (⌊x⌋ : ℤ) := by
      rw [Int.fract]; ring
    rw [this, Int.fract_add_intCast]
  rw [hshift]
  by_cases hlt1 : Int.fract x + δ < 1
  · have hfr : Int.fract (Int.fract x + δ) = Int.fract x + δ :=
      Int.fract_eq_self.mpr ⟨by linarith, hlt1⟩
    rw [hfr]
    simp only [Set.mem_Icc]
    constructor <;> intro h <;> exact ⟨by linarith, by linarith⟩
  · push Not at hlt1
    have hfr : Int.fract (Int.fract x + δ) = Int.fract x + δ - 1 := by
      have hsub1 : Int.fract x + δ = (Int.fract x + δ - 1) + (1 : ℤ) := by push_cast; ring
      conv_lhs => rw [hsub1]
      rw [Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by dsimp [δ]; linarith⟩]
    rw [hfr]
    simp only [Set.mem_Icc]
    constructor
    · intro h; dsimp [δ] at hlt1; linarith [h.2]
    · intro h; linarith [h.1]

/-- Left-endpoint subintervals `[0, d]` (`0 ≤ d < 1`) satisfy equidistribution under Weyl's condition. -/
private lemma tendsto_Icc_zero_left_of_weyl {s : ℕ → ℝ} (hs : WeylCond s)
    {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) :
    Tendsto (fun n => (((Finset.range n).filter fun m => Int.fract (s m) ∈ Set.Icc 0 d).card : ℝ) / (n : ℝ))
      atTop (𝓝 d) := by
  set δ := (1 - d) / 2
  have ht := tendsto_Icc_interior_of_weyl (weylCond_add_const hs δ)
    (c := δ) (d := d + δ) (by dsimp [δ]; linarith) (by linarith) (by dsimp [δ]; linarith)
  have hsub : (d + δ) - δ = d := by ring
  rw [hsub] at ht
  refine ht.congr fun n => ?_
  have hfilt : (Finset.range n).filter (fun m => Int.fract (s m + δ) ∈ Set.Icc δ (d + δ)) =
      (Finset.range n).filter (fun m => Int.fract (s m) ∈ Set.Icc 0 d) := by
    ext m
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro _
    exact (fract_mem_Icc_zero_iff_shift hd0 hd1 (s m)).symm
  rw [hfilt]

/-- **Weyl's criterion**: vanishing Cesàro means of `e(m s_k)` for all nonzero integers `m` implies
equidistribution modulo `1`. -/
private lemma weyl_criterion_mod_one {s : ℕ → ℝ} (hs : WeylCond s) :
    IsEquidistributedModuloOne s := by
  intro c d hcd hsub
  have hc0 : 0 ≤ c := (hsub ⟨le_rfl, hcd⟩).1
  have hd1 : d ≤ 1 := (hsub ⟨hcd, le_rfl⟩).2
  have hnorm : (d - c) / (1 - 0) = d - c := by ring
  rw [hnorm]
  by_cases hd_lt1 : d < 1
  · by_cases hc_pos : 0 < c
    · exact tendsto_Icc_interior_of_weyl hs hc_pos hcd hd_lt1
    · have hc_eq0 : c = 0 := by linarith
      subst hc_eq0
      simpa using tendsto_Icc_zero_left_of_weyl hs hcd hd_lt1
  · have hd_eq1 : d = 1 := by linarith
    subst hd_eq1
    by_cases hc0' : c = 0
    · subst hc0'
      rw [sub_zero]
      refine Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hfilt : (Finset.range n).filter (fun m => Int.fract (s m) ∈ Set.Icc (0 : ℝ) 1) = Finset.range n := by
        rw [Finset.filter_eq_self]
        intro m _
        exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
      rw [hfilt, Finset.card_range]
      exact (div_self (Nat.cast_ne_zero.mpr (by omega))).symm
    · by_cases hc1' : c = 1
      · subst hc1'
        rw [sub_self]
        refine Tendsto.congr ?_ tendsto_const_nhds
        intro n
        have hfilt : (Finset.range n).filter (fun m => Int.fract (s m) ∈ Set.Icc (1 : ℝ) 1) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro m _ hm
          linarith [hm.1, Int.fract_lt_one (s m)]
        rw [hfilt, Finset.card_empty, Nat.cast_zero, zero_div]
      · -- `0 < c < 1` and `d = 1`: squeeze `[c, 1 - δ] ⊆ [c, 1] ⊆ [0, 1) \ [0, c - δ]`.
        have hc_pos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hc0')
        have hc_lt1 : c < 1 := lt_of_le_of_ne hcd hc1'
        rw [Metric.tendsto_atTop]
        intro ε hε
        set δ := min (min (c / 2) ((1 - c) / 2)) (ε / 2)
        have hδ_pos : 0 < δ := lt_min (lt_min (by linarith) (by linarith)) (by positivity)
        have hδ_c : δ ≤ c / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
        have hδ_1c : δ ≤ (1 - c) / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
        have hδ_ε : δ ≤ ε / 2 := min_le_right _ _
        have hlo_t := tendsto_Icc_interior_of_weyl hs hc_pos (by linarith : c ≤ 1 - δ) (by linarith : 1 - δ < 1)
        have hcomp_t := tendsto_Icc_zero_left_of_weyl hs (by linarith : 0 ≤ c - δ) (by linarith : c - δ < 1)
        have hlo_ev : ∀ᶠ n in atTop,
            (1 - c) - ε <
              (((Finset.range n).filter fun m => Int.fract (s m) ∈ Set.Icc c 1).card : ℝ) / (n : ℝ) := by
          have h1 := hlo_t.eventually (lt_mem_nhds (by linarith : (1 - c) - ε < (1 - δ) - c))
          filter_upwards [h1] with n hn
          have hle : ((Finset.range n).filter fun m => Int.fract (s m) ∈ Set.Icc c (1 - δ)).card ≤
              ((Finset.range n).filter fun m => Int.fract (s m) ∈ Set.Icc c 1).card := by
            refine Finset.card_le_card fun m hm => ?_
            rw [Finset.mem_filter] at hm ⊢
            exact ⟨hm.1, hm.2.1, by linarith [hm.2.2]⟩
          have hdiv : (((Finset.range n).filter fun m => Int.fract (s m) ∈ Set.Icc c (1 - δ)).card : ℝ) / (n : ℝ) ≤
              (((Finset.range n).filter fun m => Int.fract (s m) ∈ Set.Icc c 1).card : ℝ) / (n : ℝ) :=
            div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) (Nat.cast_nonneg n)
          linarith
        have hhi_ev : ∀ᶠ n in atTop,
            (((Finset.range n).filter fun m => Int.fract (s m) ∈ Set.Icc c 1).card : ℝ) / (n : ℝ) <
              (1 - c) + ε := by
          have h1 := hcomp_t.eventually (lt_mem_nhds (by linarith : c - ε < c - δ))
          filter_upwards [h1, Filter.eventually_ge_atTop 1] with n hn hn1
          have hdisj : Disjoint ((Finset.range n).filter fun m => Int.fract (s m) ∈ Set.Icc 0 (c - δ))
              ((Finset.range n).filter fun m => Int.fract (s m) ∈ Set.Icc c 1) := by
            rw [Finset.disjoint_left]
            intro m hm1 hm2
            linarith [(Finset.mem_filter.mp hm1).2.2, (Finset.mem_filter.mp hm2).2.1]
          have hsum_le : ((Finset.range n).filter fun m => Int.fract (s m) ∈ Set.Icc 0 (c - δ)).card +
              ((Finset.range n).filter fun m => Int.fract (s m) ∈ Set.Icc c 1).card ≤ n := by
            rw [← Finset.card_union_of_disjoint hdisj]
            calc _ ≤ (Finset.range n).card := Finset.card_le_card (Finset.union_subset
                    (Finset.filter_subset _ _) (Finset.filter_subset _ _))
              _ = n := Finset.card_range n
          have hsum_r : (((Finset.range n).filter fun m => Int.fract (s m) ∈ Set.Icc 0 (c - δ)).card : ℝ) / (n : ℝ) +
              (((Finset.range n).filter fun m => Int.fract (s m) ∈ Set.Icc c 1).card : ℝ) / (n : ℝ) ≤ 1 := by
            rw [← add_div, div_le_one (Nat.cast_pos.mpr (by omega))]
            exact_mod_cast hsum_le
          linarith
        have hboth := hhi_ev.and hlo_ev
        rw [Filter.eventually_atTop] at hboth
        obtain ⟨N₀, hN₀⟩ := hboth
        refine ⟨N₀, fun n hn => ?_⟩
        obtain ⟨hhi, hlo⟩ := hN₀ n hn
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith, by linarith⟩

/-! ### Koksma's $L^2$ orthogonality estimate and $r^2$ subsequence sandwich -/

/-- Geometric upper bound for the off-diagonal denominators `1 / (α^{j+1} - α^{k+1})`. -/
private lemma offdiag_geom_bound {α : ℝ} (hα : 1 < α) (N : ℕ) :
    (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range j, (1 : ℝ) / (α ^ (j + 1) - α ^ (k + 1))) ≤
      (N : ℝ) * (α / (α - 1) ^ 2) := by
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  have hinner : ∀ j ∈ Finset.range N,
      (∑ k ∈ Finset.range j, (1 : ℝ) / (α ^ (j + 1) - α ^ (k + 1))) ≤
        (N : ℝ) * (α - 1)⁻¹ * (α⁻¹) ^ j := by
    intro j hj
    have hjN : j ≤ N := (Finset.mem_range.mp hj).le
    have hterm : ∀ k ∈ Finset.range j,
        (1 : ℝ) / (α ^ (j + 1) - α ^ (k + 1)) ≤ (α - 1)⁻¹ * (α⁻¹) ^ j := by
      intro k hk
      have hkj : k + 1 ≤ j := Finset.mem_range.mp hk
      have hpow_le : α ^ (k + 1) ≤ α ^ j := pow_le_pow_right₀ hα.le hkj
      have hdiff_ge : (α - 1) * α ^ j ≤ α ^ (j + 1) - α ^ (k + 1) := by
        rw [pow_succ']
        linarith
      have hpos : 0 < (α - 1) * α ^ j := mul_pos hα1 (pow_pos hα0 j)
      calc (1 : ℝ) / (α ^ (j + 1) - α ^ (k + 1))
          ≤ 1 / ((α - 1) * α ^ j) := one_div_le_one_div_of_le hpos hdiff_ge
        _ = (α - 1)⁻¹ * (α⁻¹) ^ j := by rw [one_div, mul_inv, inv_pow]
    calc ∑ k ∈ Finset.range j, (1 : ℝ) / (α ^ (j + 1) - α ^ (k + 1))
        ≤ ∑ _k ∈ Finset.range j, ((α - 1)⁻¹ * (α⁻¹) ^ j) := Finset.sum_le_sum hterm
      _ = (j : ℝ) * ((α - 1)⁻¹ * (α⁻¹) ^ j) := by simp
      _ ≤ (N : ℝ) * ((α - 1)⁻¹ * (α⁻¹) ^ j) := by
          gcongr
      _ = (N : ℝ) * (α - 1)⁻¹ * (α⁻¹) ^ j := by ring
  have hgeom : ∑ j ∈ Finset.range N, (α⁻¹) ^ j ≤ α / (α - 1) := by
    have hr_lt : α⁻¹ < 1 := inv_lt_one_of_one_lt₀ hα
    have hsum_eq : ∑ j ∈ Finset.range N, (α⁻¹) ^ j = (1 - (α⁻¹) ^ N) / (1 - α⁻¹) := by
      rw [geom_sum_eq (ne_of_lt hr_lt)]
      rw [← neg_div_neg_eq, neg_sub, neg_sub]
    rw [hsum_eq]
    have h1_sub : 0 < 1 - α⁻¹ := by linarith
    have hnum_le : 1 - (α⁻¹) ^ N ≤ 1 := by
      have : 0 ≤ (α⁻¹) ^ N := pow_nonneg (inv_nonneg.mpr hα0.le) N
      linarith
    calc (1 - (α⁻¹) ^ N) / (1 - α⁻¹)
        ≤ 1 / (1 - α⁻¹) := div_le_div_of_nonneg_right hnum_le h1_sub.le
      _ = α / (α - 1) := by field_simp [hα0.ne', hα1.ne']
  calc ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range j, (1 : ℝ) / (α ^ (j + 1) - α ^ (k + 1))
      ≤ ∑ j ∈ Finset.range N, ((N : ℝ) * (α - 1)⁻¹ * (α⁻¹) ^ j) := Finset.sum_le_sum hinner
    _ = ((N : ℝ) * (α - 1)⁻¹) * ∑ j ∈ Finset.range N, (α⁻¹) ^ j := by rw [← Finset.mul_sum]
    _ ≤ ((N : ℝ) * (α - 1)⁻¹) * (α / (α - 1)) := by
        gcongr
    _ = (N : ℝ) * (α / (α - 1) ^ 2) := by field_simp [hα1.ne']

/-- Exponential sum $S_N(\xi) = \sum_{k=0}^{N-1} e(m \xi \alpha^{k+1})$. -/
private noncomputable def expSum (α : ℝ) (m : ℤ) (N : ℕ) (ξ : ℝ) : ℂ :=
  ∑ k ∈ Finset.range N, eChar ((m : ℝ) * (ξ * α ^ (k + 1)))

private lemma continuous_expSum (α : ℝ) (m : ℤ) (N : ℕ) : Continuous (expSum α m N) := by
  unfold expSum
  refine continuous_finsetSum _ fun k _ => ?_
  exact continuous_eChar.comp (continuous_const.mul (continuous_id.mul continuous_const))

/-- Key $L^2$ orthogonality estimate on $[-K, K]$:
$\int_{-K}^K |S_N(\xi)|^2 \, d\xi \le \left(2K + \frac{2\alpha}{\pi(\alpha - 1)^2}\right) N$. -/
private lemma integral_norm_sq_expSum_le {α : ℝ} (hα : 1 < α) {m : ℤ} (hm : m ≠ 0)
    (K N : ℕ) :
    (∫ ξ in (-(K : ℝ))..(K : ℝ), ‖expSum α m N ξ‖ ^ 2) ≤
      (2 * (K : ℝ) + 2 * α / (Real.pi * (α - 1) ^ 2)) * (N : ℝ) := by
  have hnorm_sq : ∀ ξ : ℝ, ‖expSum α m N ξ‖ ^ 2 =
      ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
        (eChar ((m : ℝ) * (α ^ (j + 1) - α ^ (k + 1)) * ξ)).re := by
    intro ξ
    have h1 : ‖expSum α m N ξ‖ ^ 2 = (expSum α m N ξ * starRingEnd ℂ (expSum α m N ξ)).re := by
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [h1]
    unfold expSum
    rw [map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [← eChar_sub]
    congr 2
    ring
  simp_rw [hnorm_sq]
  have hint_term : ∀ j k : ℕ,
      IntervalIntegrable (fun ξ : ℝ => (eChar ((m : ℝ) * (α ^ (j + 1) - α ^ (k + 1)) * ξ)).re)
        volume (-(K : ℝ)) (K : ℝ) := fun j k =>
    (Complex.continuous_re.comp (continuous_eChar.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  have hint_inner : ∀ j : ℕ,
      IntervalIntegrable (fun ξ : ℝ => ∑ k ∈ Finset.range N, (eChar ((m : ℝ) * (α ^ (j + 1) - α ^ (k + 1)) * ξ)).re)
        volume (-(K : ℝ)) (K : ℝ) := fun j =>
    (continuous_finsetSum _ fun k _ =>
      Complex.continuous_re.comp (continuous_eChar.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum (fun j _ => hint_inner j)]
  have hswap : ∀ j ∈ Finset.range N,
      (∫ ξ in (-(K : ℝ))..(K : ℝ),
        ∑ k ∈ Finset.range N, (eChar ((m : ℝ) * (α ^ (j + 1) - α ^ (k + 1)) * ξ)).re) =
      ∑ k ∈ Finset.range N,
        ∫ ξ in (-(K : ℝ))..(K : ℝ), (eChar ((m : ℝ) * (α ^ (j + 1) - α ^ (k + 1)) * ξ)).re :=
    fun j _ => intervalIntegral.integral_finsetSum (fun k _ => hint_term j k)
  rw [Finset.sum_congr rfl hswap]
  -- Bound each `(j, k)` integral: `2 * K` if `j = k`, else `1 / (π * |α^{j+1} - α^{k+1}|)`.
  have hterm_le : ∀ j k : ℕ,
      (∫ ξ in (-(K : ℝ))..(K : ℝ), (eChar ((m : ℝ) * (α ^ (j + 1) - α ^ (k + 1)) * ξ)).re) ≤
        if j = k then 2 * (K : ℝ) else (1 : ℝ) / (Real.pi * |α ^ (j + 1) - α ^ (k + 1)|) := by
    intro j k
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte]
      have h1 : ∀ ξ : ℝ, (eChar ((m : ℝ) * (α ^ (j + 1) - α ^ (j + 1)) * ξ)).re = 1 := fun ξ => by
        simp [eChar]
      simp_rw [h1]
      simp
      ring_nf
      exact le_rfl
    · simp only [hjk, ↓reduceIte]
      have hdiff_ne : α ^ (j + 1) - α ^ (k + 1) ≠ 0 := by
        intro heq
        have hpow_eq : α ^ (j + 1) = α ^ (k + 1) := sub_eq_zero.mp heq
        have hstrict := StrictMono.injective (pow_right_strictMono₀ hα) hpow_eq
        exact hjk (Nat.succ.inj hstrict)
      set r : ℝ := 2 * Real.pi * (m : ℝ) * (α ^ (j + 1) - α ^ (k + 1))
      have hr_ne : r ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) ?_) hdiff_ne
        exact Int.cast_ne_zero.mpr hm
      set c : ℂ := (r : ℂ) * Complex.I
      have hc_ne : c ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hr_ne) Complex.I_ne_zero
      have hre_pull :
          (∫ ξ in (-(K : ℝ))..(K : ℝ), (eChar ((m : ℝ) * (α ^ (j + 1) - α ^ (k + 1)) * ξ)).re) =
          (∫ ξ in (-(K : ℝ))..(K : ℝ), Complex.exp (c * (ξ : ℂ))).re := by
        have hfeq : ∀ ξ : ℝ, eChar ((m : ℝ) * (α ^ (j + 1) - α ^ (k + 1)) * ξ) =
            Complex.exp (c * (ξ : ℂ)) := fun ξ => by
          unfold eChar; dsimp [c, r]; congr 1; push_cast; ring
        simp_rw [hfeq]
        have hintC : IntervalIntegrable (fun ξ : ℝ => Complex.exp (c * (ξ : ℂ))) volume (-(K : ℝ)) (K : ℝ) :=
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _
        exact Complex.reCLM.intervalIntegral_comp_comm hintC
      rw [hre_pull, integral_exp_mul_complex hc_ne]
      simp only [Complex.ofReal_neg]
      have hre_le : ((Complex.exp (c * ((K : ℝ) : ℂ)) - Complex.exp (c * ((-(K : ℝ)) : ℂ))) / c).re ≤
          ‖(Complex.exp (c * ((K : ℝ) : ℂ)) - Complex.exp (c * ((-(K : ℝ)) : ℂ))) / c‖ :=
        Complex.re_le_norm _
      have hnorm_num : ‖Complex.exp (c * ((K : ℝ) : ℂ)) - Complex.exp (c * ((-(K : ℝ)) : ℂ))‖ ≤ 2 := by
        have h1 : ‖Complex.exp (c * ((K : ℝ) : ℂ))‖ = 1 := by
          have : c * ((K : ℝ) : ℂ) = (((r * (K : ℝ) : ℝ) : ℂ) * Complex.I) := by
            dsimp [c]; push_cast; ring
          rw [this]; exact Complex.norm_exp_ofReal_mul_I _
        have h2 : ‖Complex.exp (c * ((-(K : ℝ)) : ℂ))‖ = 1 := by
          have : c * ((-(K : ℝ)) : ℂ) = (((r * (-(K : ℝ)) : ℝ) : ℂ) * Complex.I) := by
            dsimp [c]; push_cast; ring
          rw [this]; exact Complex.norm_exp_ofReal_mul_I _
        calc ‖_ - _‖ ≤ ‖_‖ + ‖_‖ := norm_sub_le _ _
          _ = 2 := by rw [h1, h2]; norm_num
      have hnorm_c : ‖c‖ = |r| := by
        dsimp [c]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
      have hdiv_le : ‖(Complex.exp (c * ((K : ℝ) : ℂ)) - Complex.exp (c * ((-(K : ℝ)) : ℂ))) / c‖ ≤ 2 / |r| := by
        rw [norm_div, hnorm_c]
        exact div_le_div_of_nonneg_right hnorm_num (abs_nonneg r)
      have hm_ge1 : (1 : ℝ) ≤ |(m : ℝ)| := by
        have : (1 : ℤ) ≤ |m| := Int.one_le_abs hm
        exact_mod_cast this
      have hr_ge : 2 * Real.pi * |α ^ (j + 1) - α ^ (k + 1)| ≤ |r| := by
        dsimp [r]
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2), abs_of_pos Real.pi_pos]
        have hpos : 0 ≤ 2 * Real.pi * |α ^ (j + 1) - α ^ (k + 1)| := by positivity
        calc 2 * Real.pi * |α ^ (j + 1) - α ^ (k + 1)|
            = 2 * Real.pi * 1 * |α ^ (j + 1) - α ^ (k + 1)| := by ring
          _ ≤ 2 * Real.pi * |(m : ℝ)| * |α ^ (j + 1) - α ^ (k + 1)| := by gcongr
      have hfinal : 2 / |r| ≤ 1 / (Real.pi * |α ^ (j + 1) - α ^ (k + 1)|) := by
        have hpos_d : 0 < 2 * Real.pi * |α ^ (j + 1) - α ^ (k + 1)| :=
          mul_pos (mul_pos two_pos Real.pi_pos) (abs_pos.mpr hdiff_ne)
        calc 2 / |r|
            ≤ 2 / (2 * Real.pi * |α ^ (j + 1) - α ^ (k + 1)|) :=
              div_le_div_of_nonneg_left (by norm_num) hpos_d hr_ge
          _ = 1 / (Real.pi * |α ^ (j + 1) - α ^ (k + 1)|) := by
              field_simp [Real.pi_ne_zero, abs_ne_zero.mpr hdiff_ne]
      linarith
  have hsum_le :
      (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
        ∫ ξ in (-(K : ℝ))..(K : ℝ), (eChar ((m : ℝ) * (α ^ (j + 1) - α ^ (k + 1)) * ξ)).re) ≤
      ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
        if j = k then 2 * (K : ℝ) else (1 : ℝ) / (Real.pi * |α ^ (j + 1) - α ^ (k + 1)|) :=
    Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hterm_le j k
  -- Split the double sum into diagonal (`j = k`) + lower (`k < j`) + upper (`j < k`).
  have hsplit_sum :
      (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
        if j = k then 2 * (K : ℝ) else (1 : ℝ) / (Real.pi * |α ^ (j + 1) - α ^ (k + 1)|)) =
      2 * (K : ℝ) * (N : ℝ) +
      2 * (Real.pi⁻¹ * ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range j, (1 : ℝ) / (α ^ (j + 1) - α ^ (k + 1))) := by
    let g : ℕ → ℕ → ℝ := fun j k => (1 : ℝ) / (Real.pi * |α ^ (j + 1) - α ^ (k + 1)|)
    have hgsym : ∀ j k, g j k = g k j := fun j k => by
      dsimp [g]; rw [abs_sub_comm]
    have hdiag : ∀ j ∈ Finset.range N,
        (∑ k ∈ Finset.range N, if j = k then 2 * (K : ℝ) else g j k) =
        2 * (K : ℝ) + (∑ k ∈ (Finset.range N).filter (· < j), g j k) +
          (∑ k ∈ (Finset.range N).filter (j < ·), g j k) := by
      intro j hj
      have hjN : j < N := Finset.mem_range.mp hj
      have h1 : (Finset.range N).filter (· < j) = Finset.range j := by
        ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
      have hpart : Finset.range N = insert j (((Finset.range N).filter (· < j)) ∪
          ((Finset.range N).filter (j < ·))) := by
        ext k; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
        constructor
        · intro hk; rcases lt_trichotomy k j with hlt | rfl | hgt
          · exact Or.inr (Or.inl ⟨hk, hlt⟩)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr ⟨hk, hgt⟩)
        · rintro (rfl | ⟨hk, _⟩ | ⟨hk, _⟩)
          · exact hjN
          · exact hk
          · exact hk
      have hj_not : j ∉ ((Finset.range N).filter (· < j)) ∪ ((Finset.range N).filter (j < ·)) := by
        simp
      have hdisj : Disjoint ((Finset.range N).filter (· < j)) ((Finset.range N).filter (j < ·)) := by
        rw [Finset.disjoint_left]; intro k h1' h2'
        exact lt_asymm (Finset.mem_filter.mp h1').2 (Finset.mem_filter.mp h2').2
      conv_lhs => rw [hpart]
      rw [Finset.sum_insert hj_not, ite_eq_left rfl, Finset.sum_union hdisj]
      have hlt_eq : (∑ k ∈ (Finset.range N).filter (· < j), if j = k then 2 * (K : ℝ) else g j k) =
          ∑ k ∈ (Finset.range N).filter (· < j), g j k :=
        Finset.sum_congr rfl fun k hk => ite_eq_right (ne_of_gt (Finset.mem_filter.mp hk).2)
      have hgt_eq : (∑ k ∈ (Finset.range N).filter (j < ·), if j = k then 2 * (K : ℝ) else g j k) =
          ∑ k ∈ (Finset.range N).filter (j < ·), g j k :=
        Finset.sum_congr rfl fun k hk => ite_eq_right (ne_of_lt (Finset.mem_filter.mp hk).2)
      rw [hlt_eq, hgt_eq]
      ring
    rw [Finset.sum_congr rfl hdiag, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hsum_diag : (∑ _j ∈ Finset.range N, 2 * (K : ℝ)) = 2 * (K : ℝ) * (N : ℝ) := by
      simp [mul_comm]
    have hlower : (∑ j ∈ Finset.range N, ∑ k ∈ (Finset.range N).filter (· < j), g j k) =
        Real.pi⁻¹ * ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range j, (1 : ℝ) / (α ^ (j + 1) - α ^ (k + 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjN : j < N := Finset.mem_range.mp hj
      have hf : (Finset.range N).filter (· < j) = Finset.range j := by
        ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hf, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkj : k + 1 < j + 1 := Nat.succ_lt_succ (Finset.mem_range.mp hk)
      have hpos : 0 < α ^ (j + 1) - α ^ (k + 1) := sub_pos.mpr (pow_right_strictMono₀ hα hkj)
      dsimp [g]
      rw [abs_of_pos hpos, one_div, mul_inv, one_div]
    have hupper : (∑ j ∈ Finset.range N, ∑ k ∈ (Finset.range N).filter (j < ·), g j k) =
        ∑ j ∈ Finset.range N, ∑ k ∈ (Finset.range N).filter (· < j), g j k := by
      have h1 : ∀ j, ∑ k ∈ (Finset.range N).filter (j < ·), g j k =
          ∑ k ∈ Finset.range N, if j < k then g j k else 0 := fun j =>
        Finset.sum_filter _ _
      have h2 : ∀ j, ∑ k ∈ (Finset.range N).filter (· < j), g j k =
          ∑ k ∈ Finset.range N, if k < j then g j k else 0 := fun j =>
        Finset.sum_filter _ _
      simp_rw [h1, h2]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp [hgsym]
    rw [hsum_diag, hupper, hlower]
    ring
  have hoff := offdiag_geom_bound hα N
  have hpi_nn : (0 : ℝ) ≤ Real.pi⁻¹ := inv_nonneg.mpr Real.pi_pos.le
  calc _ ≤ _ := hsum_le
    _ = 2 * (K : ℝ) * (N : ℝ) +
        2 * (Real.pi⁻¹ * ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range j, (1 : ℝ) / (α ^ (j + 1) - α ^ (k + 1))) :=
        hsplit_sum
    _ ≤ 2 * (K : ℝ) * (N : ℝ) + 2 * (Real.pi⁻¹ * ((N : ℝ) * (α / (α - 1) ^ 2))) := by gcongr
    _ = (2 * (K : ℝ) + 2 * α / (Real.pi * (α - 1) ^ 2)) * (N : ℝ) := by
        field_simp [Real.pi_ne_zero]

/-- Deterministic $r^2$ subsequence sandwich: for any bounded sequence `‖x k‖ ≤ 1`,
convergence of Cesàro means along `(r + 1)^2` implies convergence along all `N`. -/
private lemma tendsto_cesaro_of_sq_subseq {x : ℕ → ℂ} (hx : ∀ k, ‖x k‖ ≤ 1)
    (hsq : Tendsto (fun r : ℕ => (∑ k ∈ Finset.range ((r + 1) ^ 2), x k) / (((r + 1) ^ 2 : ℕ) : ℂ))
      atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => (∑ k ∈ Finset.range N, x k) / (N : ℂ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at hsq ⊢
  intro ε hε
  obtain ⟨R₀, hR₀⟩ := hsq (ε / 2) (by positivity)
  obtain ⟨R₁, hR₁⟩ := exists_nat_gt (4 / ε)
  let R := max R₀ R₁ + 1
  refine ⟨R ^ 2, fun N hN => ?_⟩
  set m := Nat.sqrt N
  have hm_ge : R ≤ m := by
    rw [Nat.le_sqrt, ← sq]
    exact hN
  have hm_pos : 1 ≤ m := by omega
  have hm_sq_le : m ^ 2 ≤ N := Nat.sqrt_le' N
  have hN_lt : N < (m + 1) ^ 2 := by
    have := Nat.lt_succ_sqrt N
    nlinarith
  have hm_sub : R₀ ≤ m - 1 := by omega
  have hm_eq : (m - 1) + 1 = m := by omega
  have hsq_m : ‖(∑ k ∈ Finset.range (m ^ 2), x k) / ((m ^ 2 : ℕ) : ℂ)‖ < ε / 2 := by
    have h := hR₀ (m - 1) hm_sub
    rw [hm_eq, dist_zero_right] at h
    exact h
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by nlinarith)
  have hm_pos_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsplit : ∑ k ∈ Finset.range N, x k =
      (∑ k ∈ Finset.range (m ^ 2), x k) + ∑ k ∈ Finset.Ico (m ^ 2) N, x k := by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr fun k h1 h2 => by
      simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega)]
    congr 1
    ext k
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have htail : ‖∑ k ∈ Finset.Ico (m ^ 2) N, x k‖ ≤ 2 * (m : ℝ) := by
    calc ‖∑ k ∈ Finset.Ico (m ^ 2) N, x k‖
        ≤ ∑ k ∈ Finset.Ico (m ^ 2) N, ‖x k‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.Ico (m ^ 2) N, (1 : ℝ) := Finset.sum_le_sum fun k _ => hx k
      _ = ((N - m ^ 2 : ℕ) : ℝ) := by simp [Nat.card_Ico]
      _ ≤ 2 * (m : ℝ) := by
          have hsq_exp : (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 := by ring
          have : N - m ^ 2 ≤ 2 * m := by omega
          exact_mod_cast this
  have hmain_le : ‖(∑ k ∈ Finset.range (m ^ 2), x k) / (N : ℂ)‖ < ε / 2 := by
    have hm2_pos : (0 : ℝ) < ((m ^ 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by nlinarith)
    have h1 : ‖(∑ k ∈ Finset.range (m ^ 2), x k) / (N : ℂ)‖ ≤
        ‖(∑ k ∈ Finset.range (m ^ 2), x k) / ((m ^ 2 : ℕ) : ℂ)‖ := by
      rw [norm_div, norm_div, Complex.norm_natCast, Complex.norm_natCast]
      exact div_le_div_of_nonneg_left (norm_nonneg _) hm2_pos (Nat.cast_le.mpr hm_sq_le)
    exact lt_of_le_of_lt h1 hsq_m
  have htail_div : ‖(∑ k ∈ Finset.Ico (m ^ 2) N, x k) / (N : ℂ)‖ < ε / 2 := by
    rw [norm_div, Complex.norm_natCast]
    have h1 : ‖∑ k ∈ Finset.Ico (m ^ 2) N, x k‖ / (N : ℝ) ≤ (2 * (m : ℝ)) / ((m : ℝ) ^ 2) := by
      calc ‖∑ k ∈ Finset.Ico (m ^ 2) N, x k‖ / (N : ℝ)
          ≤ (2 * (m : ℝ)) / (N : ℝ) := div_le_div_of_nonneg_right htail hN_pos.le
        _ ≤ (2 * (m : ℝ)) / ((m : ℝ) ^ 2) := by
            refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
            exact_mod_cast hm_sq_le
    have h2 : (2 * (m : ℝ)) / ((m : ℝ) ^ 2) = 2 / (m : ℝ) := by field_simp [hm_pos_r.ne']
    have h3 : (4 : ℝ) / ε < (m : ℝ) := by
      have : R₁ < m := by omega
      exact lt_trans hR₁ (Nat.cast_lt.mpr this)
    have h4 : 2 / (m : ℝ) < ε / 2 := by
      rw [div_lt_div_iff₀ hm_pos_r two_pos]
      rw [div_lt_iff₀ hε] at h3
      linarith
    linarith
  rw [dist_zero_right, hsplit, add_div]
  calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hmain_le htail_div
    _ = ε := by ring

/-- Almost-everywhere convergence of the normalized exponential sums on `[-K, K]` for fixed `m ≠ 0`. -/
private lemma ae_tendsto_expSum_on_Icc {α : ℝ} (hα : 1 < α) {m : ℤ} (hm : m ≠ 0) (K : ℕ) :
    ∀ᵐ ξ ∂(volume.restrict (Set.Icc (-(K : ℝ)) (K : ℝ))),
      Tendsto (fun N : ℕ => (expSum α m N ξ) / (N : ℂ)) atTop (𝓝 0) := by
  set I : Set ℝ := Set.Icc (-(K : ℝ)) (K : ℝ)
  set μ : Measure ℝ := volume.restrict I
  set C : ℝ := 2 * (K : ℝ) + 2 * α / (Real.pi * (α - 1) ^ 2)
  have hC_nn : 0 ≤ C := by dsimp [C]; positivity
  let f : ℕ → ℝ → ENNReal := fun r ξ =>
    ENNReal.ofReal (‖expSum α m ((r + 1) ^ 2) ξ / ((((r + 1) ^ 2 : ℕ) : ℂ))‖ ^ 2)
  have hf_meas : ∀ r : ℕ, Measurable (f r) := fun r => by
    have hcont : Continuous fun ξ : ℝ =>
        ‖expSum α m ((r + 1) ^ 2) ξ / ((((r + 1) ^ 2 : ℕ) : ℂ))‖ ^ 2 :=
      ((continuous_expSum α m ((r + 1) ^ 2)).div_const _).norm.pow 2
    exact ENNReal.continuous_ofReal.measurable.comp hcont.measurable
  have hint_le : ∀ r : ℕ, (∫⁻ ξ, f r ξ ∂μ) ≤ ENNReal.ofReal (C / ((r + 1 : ℝ) ^ 2)) := by
    intro r
    have hcont : Continuous fun ξ : ℝ =>
        ‖expSum α m ((r + 1) ^ 2) ξ / ((((r + 1) ^ 2 : ℕ) : ℂ))‖ ^ 2 :=
      ((continuous_expSum α m ((r + 1) ^ 2)).div_const _).norm.pow 2
    have hI_int : Integrable (fun ξ : ℝ =>
        ‖expSum α m ((r + 1) ^ 2) ξ / ((((r + 1) ^ 2 : ℕ) : ℂ))‖ ^ 2) μ :=
      hcont.continuousOn.integrableOn_Icc
    have hlin := ofReal_integral_eq_lintegral_ofReal hI_int
      (Filter.Eventually.of_forall fun ξ => sq_nonneg _)
    rw [← hlin]
    refine ENNReal.ofReal_le_ofReal ?_
    have hIoc_eq : (∫ ξ, ‖expSum α m ((r + 1) ^ 2) ξ / ((((r + 1) ^ 2 : ℕ) : ℂ))‖ ^ 2 ∂μ) =
        ∫ ξ in (-(K : ℝ))..(K : ℝ), ‖expSum α m ((r + 1) ^ 2) ξ / ((((r + 1) ^ 2 : ℕ) : ℂ))‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le (by linarith : (-(K : ℝ)) ≤ (K : ℝ))]
      exact setIntegral_congr_set Ioc_ae_eq_Icc.symm
    rw [hIoc_eq]
    have hpull : (∫ ξ in (-(K : ℝ))..(K : ℝ),
        ‖expSum α m ((r + 1) ^ 2) ξ / ((((r + 1) ^ 2 : ℕ) : ℂ))‖ ^ 2) =
        (∫ ξ in (-(K : ℝ))..(K : ℝ), ‖expSum α m ((r + 1) ^ 2) ξ‖ ^ 2) / (((r + 1 : ℝ) ^ 2) ^ 2) := by
      have hfn : (fun ξ : ℝ => ‖expSum α m ((r + 1) ^ 2) ξ / ((((r + 1) ^ 2 : ℕ) : ℂ))‖ ^ 2) =
          fun ξ : ℝ => ‖expSum α m ((r + 1) ^ 2) ξ‖ ^ 2 / (((r + 1 : ℝ) ^ 2) ^ 2) := by
        ext ξ
        rw [norm_div, div_pow, Complex.norm_natCast]
        push_cast
        rfl
      rw [hfn, intervalIntegral.integral_div]
    rw [hpull]
    have hL2 := integral_norm_sq_expSum_le hα hm K ((r + 1) ^ 2)
    have hr_pos : (0 : ℝ) < (r + 1 : ℝ) ^ 2 := by positivity
    calc (∫ ξ in (-(K : ℝ))..(K : ℝ), ‖expSum α m ((r + 1) ^ 2) ξ‖ ^ 2) / (((r + 1 : ℝ) ^ 2) ^ 2)
        ≤ (C * (((r + 1) ^ 2 : ℕ) : ℝ)) / (((r + 1 : ℝ) ^ 2) ^ 2) :=
          div_le_div_of_nonneg_right hL2 (by positivity)
      _ = C / ((r + 1 : ℝ) ^ 2) := by
          push_cast
          field_simp [hr_pos.ne']
  have htsum_ne_top : (∫⁻ ξ, ∑' r : ℕ, f r ξ ∂μ) ≠ ⊤ := by
    rw [lintegral_tsum fun r => (hf_meas r).aemeasurable]
    have hsumm : Summable fun r : ℕ => C / ((r + 1 : ℝ) ^ 2) := by
      have h1 : Summable fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2 :=
        Real.summable_one_div_nat_pow.mpr one_lt_two
      have h2 : Summable fun r : ℕ => (1 : ℝ) / ((r + 1 : ℝ) ^ 2) := by
        simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h1
      simpa [div_eq_mul_inv] using h2.mul_left C
    have hle_tsum : (∑' r : ℕ, ∫⁻ ξ, f r ξ ∂μ) ≤ ENNReal.ofReal (∑' r : ℕ, C / ((r + 1 : ℝ) ^ 2)) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun r => by positivity) hsumm]
      exact ENNReal.tsum_le_tsum hint_le
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle_tsum
  have hae_fin : ∀ᵐ ξ ∂μ, (∑' r : ℕ, f r ξ) < ⊤ :=
    ae_lt_top (Measurable.tsum hf_meas) htsum_ne_top
  filter_upwards [hae_fin] with ξ hξ_lt
  have hto0_enn : Tendsto (fun r : ℕ => f r ξ) atTop (𝓝 0) :=
    ENNReal.tendsto_atTop_zero_of_tsum_ne_top hξ_lt.ne
  have hto0_sq : Tendsto (fun r : ℕ => ‖expSum α m ((r + 1) ^ 2) ξ / ((((r + 1) ^ 2 : ℕ) : ℂ))‖ ^ 2)
      atTop (𝓝 0) := by
    have h := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hto0_enn
    rw [ENNReal.toReal_zero] at h
    refine h.congr fun r => ?_
    simp [f, ENNReal.toReal_ofReal (sq_nonneg _)]
  have hto0_norm : Tendsto (fun r : ℕ => ‖expSum α m ((r + 1) ^ 2) ξ / ((((r + 1) ^ 2 : ℕ) : ℂ))‖)
      atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hto0_sq
    rw [Real.sqrt_zero] at h
    refine h.congr fun r => ?_
    exact Real.sqrt_sq (norm_nonneg _)
  have hto0_sqC : Tendsto (fun r : ℕ => expSum α m ((r + 1) ^ 2) ξ / ((((r + 1) ^ 2 : ℕ) : ℂ)))
      atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hto0_norm
  exact tendsto_cesaro_of_sq_subseq (fun k => (norm_eChar _).le) hto0_sqC

end Helpers

/--
The hypothesis $\xi \in C(\alpha)$ cannot be dropped: by Koksma's metric theorem [Kok35],
for a fixed $\alpha > 1$ the sequence $(\xi \alpha^n)_{n \ge 1}$ is uniformly distributed
modulo one for Lebesgue-almost every $\xi$. Problem 10.61 asks a null set of starting
points to defeat an almost-everywhere law.
-/
theorem problem_10_61.variants.almost_every (α : ℝ) (hα : 1 < α) :
    ∀ᵐ ξ ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ),
      IsEquidistributedModuloOne fun n : ℕ => ξ * α ^ (n + 1) := by
  have hae_Km : ∀ K : ℕ, ∀ m : ℤ,
      ∀ᵐ ξ ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ),
        ξ ∈ Set.Icc (-(K : ℝ)) (K : ℝ) →
          m ≠ 0 → Filter.Tendsto (fun N : ℕ => (expSum α m N ξ) / (N : ℂ)) Filter.atTop (𝓝 0) := by
    intro K m
    by_cases hm : m = 0
    · exact Filter.Eventually.of_forall fun _ _ hne => absurd hm hne
    · have h := MeasureTheory.ae_imp_of_ae_restrict (ae_tendsto_expSum_on_Icc hα hm K)
      filter_upwards [h] with ξ hξ hmem _
      exact hξ hmem
  have hae_all : ∀ᵐ ξ ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ),
      ∀ K : ℕ, ∀ m : ℤ,
        ξ ∈ Set.Icc (-(K : ℝ)) (K : ℝ) →
          m ≠ 0 → Filter.Tendsto (fun N : ℕ => (expSum α m N ξ) / (N : ℂ)) Filter.atTop (𝓝 0) := by
    rw [MeasureTheory.ae_all_iff]
    intro K
    rw [MeasureTheory.ae_all_iff]
    exact hae_Km K
  filter_upwards [hae_all] with ξ hξ
  refine weyl_criterion_mod_one fun m hm => ?_
  obtain ⟨K, hK⟩ := exists_nat_ge |ξ|
  have hmem : ξ ∈ Set.Icc (-(K : ℝ)) (K : ℝ) := abs_le.mp hK
  exact hξ K m hmem hm

end Bugeaud61
