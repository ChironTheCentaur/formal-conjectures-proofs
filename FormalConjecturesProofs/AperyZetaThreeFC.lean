/-
Copyright 2025 The Formal Conjectures Authors.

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

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Apéry's Theorem: Irrationality of $\zeta(3)$

Proves `RiemannZetaValues.irrational_three` (Apéry 1978 / 1979) following Beukers's 1979
triple-integral proof (*Bull. London Math. Soc.* 11 (1979), 268–272) combined with Chebyshev's
30-identity and Mathlib's `Chebyshev.psi_le`:

1. Define the shifted Legendre polynomials $P_n(t) = \frac{1}{n!} \frac{d^n}{dt^n}(t^n(1-t)^n)
   = \sum_{k=0}^n (-1)^k \binom{n}{k} \binom{n+k}{k} t^k$ and the Beukers integral
   $$I_n = \int_0^1 \int_0^1 \frac{-\log(xy)}{1 - xy} P_n(x) P_n(y) \, dx \, dy.$$
2. Evaluating monomials via Tonelli's theorem and telescoping shows that with
   $d_n = \operatorname{lcm}(1, \dots, n)$, there exist integers $A_n, B_n \in \mathbb{Z}$ with
   $d_n^3 I_n = A_n \zeta(3) + B_n$.
3. Repeated integration by parts in $x$, the Möbius involution $z = \frac{1 - w}{1 - (1 - xy)w}$,
   and repeated integration by parts in $y$ yield
   $$I_n = \int_0^1 \int_0^1 \int_0^1 \frac{(x(1-x)y(1-y)w(1-w))^n}{(1 - (1-xy)w)^{n+1}} \, dy \, dw \, dx.$$
4. Three elementary perfect-square identities give
   $0 < I_n \le 2 \zeta(3) (\sqrt{2} - 1)^{4n} < 2 \zeta(3) (1/33)^n$.
5. Chebyshev's 30-identity $\psi(N) - \psi(N/6) \le \log N! - \log\lfloor N/2\rfloor!
   - \log\lfloor N/3\rfloor! - \log\lfloor N/5\rfloor! + \log\lfloor N/30\rfloor!$ combined with
   Mathlib's `Chebyshev.psi_le` at $N/6$ and the integer inequality $3^9 \cdot 5^5 < 2^{26}$
   gives $d_N^3 = e^{3\psi(N)} \le (32.5)^N$ for all sufficiently large $N$.
6. If $\zeta(3) = p/q \in \mathbb{Q}$, then $q d_N^3 I_N$ is a positive integer bounded above by
   $2 q \zeta(3) (32.5 / 33)^N \to 0$, contradiction.
-/

@[expose] public section

open scoped BigOperators
open MeasureTheory Set Filter Topology Real

namespace RiemannZetaValues

/-! ### Part 1: Real value of `riemannZeta 3` and basic `p`-series -/

private noncomputable def zeta3 : ℝ :=
  ∑' m : ℕ, (1 : ℝ) / ((m : ℝ) + 1) ^ 3

private lemma summable_one_div_add_one_pow {p : ℕ} (hp : 1 < p) :
    Summable fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1) ^ p := by
  have h := (Real.summable_one_div_nat_pow.mpr hp).comp_injective Nat.succ_injective
  simpa [Function.comp_def, Nat.cast_succ] using h

private lemma summable_one_div_add_shift_pow {p : ℕ} (hp : 1 < p) (s : ℕ) :
    Summable fun m : ℕ => (1 : ℝ) / ((m : ℝ) + (s : ℝ) + 1) ^ p := by
  have h := (summable_one_div_add_one_pow hp).comp_injective (add_left_injective s)
  refine h.congr fun m => ?_
  simp only [Function.comp_def, Nat.cast_add]

private lemma zeta3_pos : 0 < zeta3 := by
  unfold zeta3
  have hsum := summable_one_div_add_one_pow (p := 3) (by norm_num)
  have h0 : (0 : ℝ) < 1 / ((0 : ℕ) + 1 : ℝ) ^ 3 := by norm_num
  exact lt_of_lt_of_le h0 (hsum.le_tsum 0 fun m _ => by positivity)

private lemma riemannZeta_three_eq_coe : riemannZeta 3 = (zeta3 : ℂ) := by
  have hre : (1 : ℝ) < (3 : ℂ).re := by norm_num
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hre, zeta3, Complex.ofReal_tsum]
  refine tsum_congr fun m => ?_
  rw [show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
  push_cast
  rfl

/-! ### Part 2: Shifted Legendre polynomials, repeated IBP, and Möbius substitution -/

private def legCoeff (n k : ℕ) : ℤ :=
  (-1 : ℤ) ^ k * (n.choose k : ℤ) * ((n + k).choose k : ℤ)

private def P (n : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), (legCoeff n k : ℝ) * t ^ k

private noncomputable def Q (n : ℕ) : Polynomial ℝ :=
  Polynomial.X ^ n * (1 - Polynomial.X) ^ n

private lemma Q_eq_sum (n : ℕ) :
    Q n = ∑ j ∈ Finset.range (n + 1),
      Polynomial.C ((-1 : ℝ) ^ j * (n.choose j : ℝ)) * Polynomial.X ^ (n + j) := by
  unfold Q
  have h1 : (1 - Polynomial.X : Polynomial ℝ) ^ n =
      ∑ j ∈ Finset.range (n + 1),
        Polynomial.C ((-1 : ℝ) ^ j * (n.choose j : ℝ)) * Polynomial.X ^ j := by
    rw [sub_eq_add_neg, add_comm, add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, Polynomial.C_mul,
      show Polynomial.C ((-1 : ℝ) ^ j) = (-1 : Polynomial ℝ) ^ j by simp,
      show Polynomial.C (n.choose j : ℝ) = (n.choose j : Polynomial ℝ) by simp]
    ring
  rw [h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_add]
  ring

private lemma coeff_Q (n m : ℕ) :
    (Q n).coeff m =
      if n ≤ m ∧ m ≤ 2 * n then (-1 : ℝ) ^ (m - n) * (n.choose (m - n) : ℝ) else 0 := by
  rw [Q_eq_sum, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs with hm
  · rw [Finset.sum_eq_single (m - n)]
    · have hadd : n + (m - n) = m := Nat.add_sub_of_le hm.1
      simp [hadd]
    · intro j _ hj
      have hne : m ≠ n + j := by omega
      simp [hne]
    · intro hnot
      exfalso
      apply hnot
      exact Finset.mem_range.mpr (by omega)
  · refine Finset.sum_eq_zero fun j hj => ?_
    have hj' : j < n + 1 := Finset.mem_range.mp hj
    have hne : m ≠ n + j := by omega
    simp [hne]

private lemma Q_comp_one_sub_X (n : ℕ) :
    (Q n).comp (1 - Polynomial.X) = Q n := by
  unfold Q
  rw [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.pow_comp, Polynomial.X_comp,
    Polynomial.sub_comp, Polynomial.one_comp, Polynomial.X_comp]
  have h : (1 - (1 - Polynomial.X) : Polynomial ℝ) = Polynomial.X := by ring
  rw [h, mul_comm]

private lemma iterate_derivative_comp_one_sub_X (f : Polynomial ℝ) :
    ∀ k : ℕ, (Polynomial.derivative^[k] (f.comp (1 - Polynomial.X))) =
      (-1 : Polynomial ℝ) ^ k * (Polynomial.derivative^[k] f).comp (1 - Polynomial.X) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    rw [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_neg,
      Polynomial.derivative_one, neg_zero, mul_zero, zero_mul, zero_add]
    rw [Polynomial.derivative_comp, Polynomial.derivative_sub, Polynomial.derivative_one,
      Polynomial.derivative_X, zero_sub]
    rw [pow_succ]
    ring

private lemma iterate_derivative_Q_eval_zero {n k : ℕ} (hk : k < n) :
    (Polynomial.derivative^[k] (Q n)).eval 0 = 0 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative, zero_add, coeff_Q]
  have hnot : ¬ (n ≤ k ∧ k ≤ 2 * n) := by omega
  simp [hnot]

private lemma iterate_derivative_Q_eval_one {n k : ℕ} (hk : k < n) :
    (Polynomial.derivative^[k] (Q n)).eval 1 = 0 := by
  have hcomp := iterate_derivative_comp_one_sub_X (Q n) k
  rw [Q_comp_one_sub_X] at hcomp
  have hev := congrArg (Polynomial.eval 0) hcomp
  rw [iterate_derivative_Q_eval_zero hk, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_neg, Polynomial.eval_one, Polynomial.eval_comp, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_X, sub_zero] at hev
  rcases mul_eq_zero.mp hev.symm with hsign | h1
  · exact absurd hsign (pow_ne_zero k (by norm_num))
  · exact h1

private lemma iterate_derivative_Q_n_eval (n : ℕ) (t : ℝ) :
    (Polynomial.derivative^[n] (Q n)).eval t = (n.factorial : ℝ) * P n t := by
  set R := Polynomial.derivative^[n] (Q n)
  have hcoeff_gt : ∀ m, n < m → R.coeff m = 0 := by
    intro m hm
    dsimp only [R]
    rw [Polynomial.coeff_iterate_derivative, coeff_Q]
    have hnot : ¬ (n ≤ m + n ∧ m + n ≤ 2 * n) := by omega
    simp only [hnot, ↓reduceIte, smul_zero]
  have hdeg : R.natDegree ≤ n :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => hcoeff_gt m hm
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), P, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  dsimp only [R]
  rw [Polynomial.coeff_iterate_derivative, coeff_Q]
  have hcond : n ≤ k + n ∧ k + n ≤ 2 * n := ⟨by omega, by omega⟩
  simp only [hcond, and_self, ↓reduceIte]
  rw [show k + n - n = k by omega, nsmul_eq_mul,
    Nat.descFactorial_eq_factorial_mul_choose, show k + n = n + k by omega,
    Nat.choose_symm_add]
  dsimp only [legCoeff]
  push_cast
  ring

private lemma hasDerivAt_inv_linear_pow {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (k : ℕ)
    {t : ℝ} (ht : t ∈ Set.uIcc (0 : ℝ) 1) :
    HasDerivAt (fun x : ℝ => (k.factorial : ℝ) * b ^ k / (a + b * x) ^ (k + 1))
      (-(((k + 1).factorial : ℝ) * b ^ (k + 1) / (a + b * t) ^ (k + 2))) t := by
  rw [Set.uIcc_of_le zero_le_one] at ht
  have hpos : 0 < a + b * t := by nlinarith [ht.1]
  have hne : a + b * t ≠ 0 := ne_of_gt hpos
  have hlin : HasDerivAt (fun x : ℝ => a + b * x) b t := by
    have h := (hasDerivAt_const t a).fun_add ((hasDerivAt_id t).const_mul b)
    exact h.congr_deriv (by ring)
  have hpow : HasDerivAt (fun x : ℝ => (a + b * x) ^ (k + 1))
      (((k + 1 : ℕ) : ℝ) * (a + b * t) ^ k * b) t :=
    hlin.pow (k + 1)
  have hdiv : HasDerivAt (fun x : ℝ => (k.factorial : ℝ) * b ^ k / (a + b * x) ^ (k + 1))
      ((0 * (a + b * t) ^ (k + 1) -
        ((k.factorial : ℝ) * b ^ k) * (((k + 1 : ℕ) : ℝ) * (a + b * t) ^ k * b)) /
        ((a + b * t) ^ (k + 1)) ^ 2) t :=
    (hasDerivAt_const t ((k.factorial : ℝ) * b ^ k)).div hpow (pow_ne_zero (k + 1) hne)
  refine hdiv.congr_deriv ?_
  rw [Nat.factorial_succ]
  push_cast
  have hne2 : (a + b * t) ^ (k + 2) ≠ 0 := pow_ne_zero (k + 2) hne
  have hne1 : (a + b * t) ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) hne
  field_simp [hne, hne1, hne2]
  ring

private lemma integral_P_div_linear (n : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    ∫ t in (0 : ℝ)..1, P n t / (a + b * t) =
      ∫ t in (0 : ℝ)..1, t ^ n * (1 - t) ^ n * b ^ n / (a + b * t) ^ (n + 1) := by
  let S : ℕ → ℝ := fun k =>
    ∫ t in (0 : ℝ)..1,
      (Polynomial.derivative^[n - k] (Q n)).eval t *
        ((k.factorial : ℝ) * b ^ k / (a + b * t) ^ (k + 1))
  have hstep : ∀ k < n, S k = S (k + 1) := by
    intro k hk
    set m := n - (k + 1)
    have hmn : m < n := by omega
    have hnk : n - k = m + 1 := by omega
    let u : ℝ → ℝ := fun t => (Polynomial.derivative^[m] (Q n)).eval t
    let u' : ℝ → ℝ := fun t => (Polynomial.derivative^[m + 1] (Q n)).eval t
    let v : ℝ → ℝ := fun t => (k.factorial : ℝ) * b ^ k / (a + b * t) ^ (k + 1)
    let v' : ℝ → ℝ := fun t =>
      -(((k + 1).factorial : ℝ) * b ^ (k + 1) / (a + b * t) ^ (k + 2))
    have hu : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt u (u' t) t := by
      intro t _
      dsimp only [u, u']
      rw [Function.iterate_succ_apply']
      exact (Polynomial.derivative^[m] (Q n)).hasDerivAt t
    have hv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt v (v' t) t :=
      fun t ht => hasDerivAt_inv_linear_pow ha hb k ht
    have hu'_int : IntervalIntegrable u' volume (0 : ℝ) 1 :=
      (Polynomial.derivative^[m + 1] (Q n)).continuous.intervalIntegrable 0 1
    have hv'_cont : ContinuousOn v' (Set.uIcc (0 : ℝ) 1) := by
      rw [Set.uIcc_of_le zero_le_one]
      refine ContinuousOn.neg ?_
      refine ContinuousOn.div continuousOn_const ?_ ?_
      · exact (continuousOn_const.add (continuousOn_const.mul continuousOn_id)).pow (k + 2)
      · intro t ht
        exact pow_ne_zero (k + 2) (ne_of_gt (by nlinarith [ht.1]))
    have hv'_int : IntervalIntegrable v' volume (0 : ℝ) 1 :=
      hv'_cont.intervalIntegrable
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu'_int hv'_int
    have hu0 : u 0 = 0 := iterate_derivative_Q_eval_zero hmn
    have hu1 : u 1 = 0 := iterate_derivative_Q_eval_one hmn
    rw [hu0, hu1, zero_mul, zero_mul, sub_self, zero_sub] at hibp
    have hSk : S k = ∫ t in (0 : ℝ)..1, u' t * v t := by
      dsimp only [S, u', v]
      rw [hnk]
    have hSk1 : S (k + 1) = -(∫ t in (0 : ℝ)..1, u t * v' t) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t _ => ?_
      dsimp only [u, v', m]
      ring
    linarith [hibp, hSk, hSk1]
  have hS0n : S 0 = S n := by
    have hgen : ∀ k ≤ n, S 0 = S k := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [ih (Nat.le_of_succ_le hk), hstep k (Nat.lt_of_succ_le hk)]
    exact hgen n le_rfl
  have hS0 : S 0 = (n.factorial : ℝ) * ∫ t in (0 : ℝ)..1, P n t / (a + b * t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [Nat.sub_zero, Nat.factorial_zero, Nat.cast_one, pow_zero, mul_one, zero_add, pow_one,
      iterate_derivative_Q_n_eval]
    ring
  have hSn : S n = (n.factorial : ℝ) *
      ∫ t in (0 : ℝ)..1, t ^ n * (1 - t) ^ n * b ^ n / (a + b * t) ^ (n + 1) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [Nat.sub_self, Function.iterate_zero, id_eq, Q, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one]
    ring
  rw [hS0, hSn] at hS0n
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  exact mul_left_cancel₀ hfac hS0n

private lemma integral_mobius_z (n : ℕ) {x y : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) :
    ∫ z in (0 : ℝ)..1,
        x ^ n * (1 - x) ^ n * (y * z) ^ n / (1 - (1 - x * y) * z) ^ (n + 1) =
      ∫ w in (0 : ℝ)..1, (1 - x) ^ n * (1 - w) ^ n / (1 - (1 - x * y) * w) := by
  set u : ℝ := x * y
  set a : ℝ := 1 - u
  have hu_pos : 0 < u := mul_pos hx.1 hy.1
  have hu_lt1 : u < 1 := by nlinarith [hx.1, hx.2, hy.1, hy.2]
  have ha_pos : 0 < a := by linarith
  have hden_pos : ∀ w ∈ Set.uIcc (0 : ℝ) 1, 0 < 1 - a * w := by
    intro w hw
    rw [Set.uIcc_of_le zero_le_one] at hw
    have : 1 - a * w = (1 - w) + u * w := by dsimp only [a]; ring
    nlinarith [hw.1, hw.2, hu_pos]
  let φ : ℝ → ℝ := fun w => (1 - w) / (1 - a * w)
  let φ' : ℝ → ℝ := fun w => -u / (1 - a * w) ^ 2
  let g : ℝ → ℝ := fun z =>
    x ^ n * (1 - x) ^ n * (y * z) ^ n / (1 - a * z) ^ (n + 1)
  have hφ_deriv : ∀ w ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt φ (φ' w) w := by
    intro w hw
    have hne : 1 - a * w ≠ 0 := ne_of_gt (hden_pos w hw)
    have hnum : HasDerivAt (fun t : ℝ => 1 - t) (-1) w :=
      ((hasDerivAt_const w (1 : ℝ)).fun_sub (hasDerivAt_id w)).congr_deriv (by ring)
    have hden : HasDerivAt (fun t : ℝ => 1 - a * t) (-a) w :=
      ((hasDerivAt_const w (1 : ℝ)).fun_sub ((hasDerivAt_id w).const_mul a)).congr_deriv (by ring)
    refine (hnum.div hden hne).congr_deriv ?_
    dsimp only [φ', a]
    field_simp [hne]
    ring
  have hφ'_cont : ContinuousOn φ' (Set.uIcc (0 : ℝ) 1) := by
    refine ContinuousOn.div continuousOn_const ?_ ?_
    · exact (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).pow 2
    · intro w hw
      exact pow_ne_zero 2 (ne_of_gt (hden_pos w hw))
  have hφ_maps : φ '' Set.uIcc (0 : ℝ) 1 ⊆ Set.Icc (0 : ℝ) 1 := by
    rintro _ ⟨w, hw, rfl⟩
    rw [Set.uIcc_of_le zero_le_one] at hw
    have hdp : 0 < 1 - a * w := hden_pos w (by rwa [Set.uIcc_of_le zero_le_one])
    refine ⟨div_nonneg (by linarith [hw.2]) (le_of_lt hdp), ?_⟩
    rw [div_le_one hdp]
    nlinarith [hw.1, hu_pos]
  have hg_cont : ContinuousOn g (φ '' Set.uIcc (0 : ℝ) 1) := by
    refine ContinuousOn.mono ?_ hφ_maps
    refine ContinuousOn.div ?_ ?_ ?_
    · exact continuousOn_const.mul ((continuousOn_const.mul continuousOn_id).pow n)
    · exact (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).pow (n + 1)
    · intro z hz
      exact pow_ne_zero (n + 1) (ne_of_gt (hden_pos z (by rwa [Set.uIcc_of_le zero_le_one])))
  have hsub := intervalIntegral.integral_comp_mul_deriv' hφ_deriv hφ'_cont hg_cont
  have hφ0 : φ 0 = 1 := by simp [φ]
  have hφ1 : φ 1 = 0 := by simp [φ]
  rw [hφ0, hφ1, intervalIntegral.integral_symm 0 1] at hsub
  have hneg : ∫ z in (0 : ℝ)..1, g z = -(∫ w in (0 : ℝ)..1, (g ∘ φ) w * φ' w) := by
    linarith [hsub]
  rw [hneg, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun w hw => ?_
  have hdp : 0 < 1 - a * w := hden_pos w hw
  have hne : 1 - a * w ≠ 0 := ne_of_gt hdp
  have h1aφ : 1 - a * φ w = u / (1 - a * w) := by
    dsimp only [φ]
    field_simp [hne]
    dsimp only [a]
    ring
  have hxne : x ≠ 0 := ne_of_gt hx.1
  have hyne : y ≠ 0 := ne_of_gt hy.1
  have hune : u ≠ 0 := ne_of_gt hu_pos
  dsimp only [Function.comp_def, g, φ', φ]
  rw [h1aφ]
  rw [div_pow, mul_pow, div_pow, div_div_eq_mul_div, neg_div, mul_neg, neg_neg]
  have h1 : x ^ n * (1 - x) ^ n * (y ^ n * ((1 - w) ^ n / (1 - a * w) ^ n)) *
      (1 - a * w) ^ (n + 1) / u ^ (n + 1) * (u / (1 - a * w) ^ 2) =
      (1 - x) ^ n * (1 - w) ^ n / (1 - a * w) := by
    have hxy : u ^ n = x ^ n * y ^ n := by dsimp only [u]; rw [mul_pow]
    have hpn : (1 - a * w) ^ n ≠ 0 := pow_ne_zero n hne
    have hp2 : (1 - a * w) ^ 2 ≠ 0 := pow_ne_zero 2 hne
    have hxn : x ^ n ≠ 0 := pow_ne_zero n hxne
    have hyn : y ^ n ≠ 0 := pow_ne_zero n hyne
    rw [show (1 - a * w) ^ (n + 1) = (1 - a * w) ^ n * (1 - a * w) by rw [pow_succ],
      show u ^ (n + 1) = u ^ n * u by rw [pow_succ], hxy]
    field_simp [hne, hpn, hp2, hune, hxn, hyn]
    rw [mul_div_mul_right _ _ (by simpa [mul_comm] using hpn)]
  exact h1

/-! ### Part 3: Measure `μ₀`, 1D log-power integral, and the master kernel `K` -/

private noncomputable abbrev μ₀ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)

private instance : IsFiniteMeasure μ₀ := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ, Real.volume_Ioo]
  simp

private lemma integral_μ₀_eq_intervalIntegral (f : ℝ → ℝ) :
    ∫ x, f x ∂μ₀ = ∫ x in (0 : ℝ)..1, f x := by
  rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]

private noncomputable def K (x y z : ℝ) : ℝ := (1 - (1 - x * y) * z)⁻¹

private lemma K_denom_pos {x y z : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) (hz : z ∈ Ioo (0 : ℝ) 1) :
    0 < 1 - (1 - x * y) * z := by
  have h : 1 - (1 - x * y) * z = (1 - z) + x * y * z := by ring
  rw [h]
  have h1 : 0 < 1 - z := by linarith [hz.2]
  have h2 : 0 < x * y * z := mul_pos (mul_pos hx.1 hy.1) hz.1
  linarith

private lemma K_pos {x y z : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) (hz : z ∈ Ioo (0 : ℝ) 1) :
    0 < K x y z :=
  inv_pos.mpr (K_denom_pos hx hy hz)

private lemma integral_K_z {x y : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) :
    ∫ z, K x y z ∂μ₀ = -Real.log (x * y) / (1 - x * y) := by
  rw [integral_μ₀_eq_intervalIntegral]
  set u : ℝ := x * y
  set a : ℝ := 1 - u
  have hu_pos : 0 < u := mul_pos hx.1 hy.1
  have hu_lt1 : u < 1 := by nlinarith [hx.1, hx.2, hy.1, hy.2]
  have ha_pos : 0 < a := by linarith
  have ha_ne : a ≠ 0 := ne_of_gt ha_pos
  have hden_pos : ∀ z ∈ Set.uIcc (0 : ℝ) 1, 0 < 1 - a * z := by
    intro z hz
    rw [Set.uIcc_of_le zero_le_one] at hz
    have h : 1 - a * z = (1 - z) + u * z := by dsimp only [a]; ring
    nlinarith [hz.1, hz.2, hu_pos]
  let F : ℝ → ℝ := fun z => -Real.log (1 - a * z) / a
  have hderiv : ∀ z ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (K x y z) z := by
    intro z hz
    have hne : 1 - a * z ≠ 0 := ne_of_gt (hden_pos z hz)
    have hlin : HasDerivAt (fun t : ℝ => 1 - a * t) (-a) z :=
      ((hasDerivAt_const z (1 : ℝ)).fun_sub ((hasDerivAt_id z).const_mul a)).congr_deriv (by ring)
    have hlog : HasDerivAt (fun t : ℝ => Real.log (1 - a * t)) (-a / (1 - a * z)) z :=
      hlin.log hne
    refine (hlog.neg.div_const a).congr_deriv ?_
    change -(-a / (1 - a * z)) / a = (1 - a * z)⁻¹
    field_simp [ha_ne, hne]
  have hcont : ContinuousOn (fun z => K x y z) (Set.uIcc (0 : ℝ) 1) := by
    refine ContinuousOn.inv₀
      (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)) ?_
    intro z hz
    exact ne_of_gt (hden_pos z hz)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have h1a : 1 - a * 1 = u := by dsimp only [a]; ring
  simp only [F, mul_zero, sub_zero, Real.log_one, neg_zero, zero_div, h1a]

private lemma lintegral_pow_μ₀ (k : ℕ) :
    ∫⁻ x, ENNReal.ofReal (x ^ k) ∂μ₀ = ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
  have hcont : Continuous fun x : ℝ => x ^ k := continuous_pow k
  have hint : Integrable (fun x : ℝ => x ^ k) μ₀ :=
    hcont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hnn : 0 ≤ᵐ[μ₀] fun x : ℝ => x ^ k := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact pow_nonneg (le_of_lt hx.1) k
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_μ₀_eq_intervalIntegral,
    integral_pow, one_pow, zero_pow (Nat.succ_ne_zero k), sub_zero]

private lemma neg_mul_log_le_two_sqrt {a : ℝ} (ha0 : 0 < a) :
    -a * Real.log a ≤ 2 * Real.sqrt a := by
  have hs : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha0
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hs)
  rw [Real.log_inv, Real.log_sqrt (le_of_lt ha0)] at hlog
  have h1 : -Real.log a ≤ 2 * (Real.sqrt a)⁻¹ := by linarith
  have h2 : -a * Real.log a ≤ a * (2 * (Real.sqrt a)⁻¹) := by nlinarith [ha0, h1]
  have h3 : a * (2 * (Real.sqrt a)⁻¹) = 2 * Real.sqrt a := by
    have hsq : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt (le_of_lt ha0)
    field_simp [ne_of_gt hs]
    linarith [hsq]
  linarith [h2, h3]

private lemma integral_neg_log_mul_pow_subinterval (k : ℕ) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    ∫ x in a..1, (-Real.log x) * x ^ k =
      1 / ((k : ℝ) + 1) ^ 2 + a ^ (k + 1) * Real.log a / ((k : ℝ) + 1) -
        a ^ (k + 1) / ((k : ℝ) + 1) ^ 2 := by
  let F : ℝ → ℝ := fun x =>
    -x ^ (k + 1) * Real.log x / ((k : ℝ) + 1) + x ^ (k + 1) / ((k : ℝ) + 1) ^ 2
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hderiv : ∀ x ∈ Set.uIcc a 1, HasDerivAt F ((-Real.log x) * x ^ k) x := by
    intro x hx
    rw [Set.uIcc_of_le ha1] at hx
    have hx_pos : 0 < x := lt_of_lt_of_le ha0 hx.1
    have hx_ne : x ≠ 0 := ne_of_gt hx_pos
    have hpow : HasDerivAt (fun t : ℝ => t ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * x ^ k) x :=
      hasDerivAt_pow (k + 1) x
    have hlog : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx_ne
    have h1 : HasDerivAt (fun t : ℝ => -t ^ (k + 1) * Real.log t)
        (-(((k + 1 : ℕ) : ℝ) * x ^ k) * Real.log x + (-x ^ (k + 1)) * x⁻¹) x :=
      hpow.neg.mul hlog
    have hF := (h1.div_const ((k : ℝ) + 1)).add (hpow.div_const (((k : ℝ) + 1) ^ 2))
    refine hF.congr_deriv ?_
    push_cast
    rw [pow_succ]
    field_simp [hk1, hx_ne]
    ring
  have hcont : ContinuousOn (fun x => (-Real.log x) * x ^ k) (Set.uIcc a 1) := by
    rw [Set.uIcc_of_le ha1]
    refine ContinuousOn.mul (ContinuousOn.neg ?_) (continuous_pow k).continuousOn
    exact Real.continuousOn_log.mono fun x hx => ne_of_gt (lt_of_lt_of_le ha0 hx.1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  simp only [F, one_pow, Real.log_one, mul_zero, zero_div, zero_add]
  ring

private lemma lintegral_neg_log_mul_pow_μ₀ (k : ℕ) :
    ∫⁻ x, ENNReal.ofReal ((-Real.log x) * x ^ k) ∂μ₀ =
      ENNReal.ofReal (1 / ((k : ℝ) + 1) ^ 2) := by
  let a : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 2)
  have ha_pos : ∀ m, 0 < a m := fun m => by dsimp only [a]; positivity
  have ha_lt1 : ∀ m, a m < 1 := fun m => by
    dsimp only [a]
    rw [div_lt_one (by positivity : (0 : ℝ) < (m : ℝ) + 2)]
    linarith
  have ha_anti : Antitone a := fun m₁ m₂ h => by
    dsimp only [a]
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  let f : ℕ → ℝ → ENNReal := fun m x =>
    Set.indicator (Ioc (a m) 1) (fun t => ENNReal.ofReal ((-Real.log t) * t ^ k)) x
  have hf_meas : ∀ m, Measurable (f m) := by
    intro m
    refine Measurable.indicator ?_ measurableSet_Ioc
    exact ENNReal.measurable_ofReal.comp
      ((Real.measurable_log.neg).mul (measurable_id.pow_const k))
  have hf_mono : Monotone f := by
    intro m₁ m₂ h x
    dsimp only [f]
    by_cases hx : x ∈ Ioc (a m₁) 1
    · have hx2 : x ∈ Ioc (a m₂) 1 := ⟨lt_of_le_of_lt (ha_anti h) hx.1, hx.2⟩
      simp [hx, hx2]
    · simp [hx]
  have hsup : ∀ x ∈ Ioo (0 : ℝ) 1, (⨆ m, f m x) = ENNReal.ofReal ((-Real.log x) * x ^ k) := by
    intro x hx
    refine le_antisymm ?_ ?_
    · refine iSup_le fun m => ?_
      dsimp only [f]
      by_cases hxm : x ∈ Ioc (a m) 1
      · simp [hxm]
      · simp [hxm]
    · obtain ⟨m, hm⟩ := exists_nat_gt (1 / x)
      have hxm : x ∈ Ioc (a m) 1 := by
        refine ⟨?_, le_of_lt hx.2⟩
        dsimp only [a]
        have h1 : 1 / x < (m : ℝ) + 2 := by linarith
        rw [div_lt_iff₀ hx.1] at h1
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 2)]
        linarith
      refine le_trans ?_ (le_iSup (fun m => f m x) m)
      simp [f, hxm]
  have h_ae : (fun x => ENNReal.ofReal ((-Real.log x) * x ^ k)) =ᵐ[μ₀] fun x => ⨆ m, f m x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact (hsup x hx).symm
  rw [lintegral_congr_ae h_ae, lintegral_iSup hf_meas hf_mono]
  have hval : ∀ m, ∫⁻ x, f m x ∂μ₀ =
      ENNReal.ofReal (1 / ((k : ℝ) + 1) ^ 2 +
        (a m) ^ (k + 1) * Real.log (a m) / ((k : ℝ) + 1) -
        (a m) ^ (k + 1) / ((k : ℝ) + 1) ^ 2) := by
    intro m
    have hsub : Ioc (a m) 1 ∩ Ioo (0 : ℝ) 1 = Ioo (a m) 1 := by
      ext x; simp only [mem_inter_iff, mem_Ioc, mem_Ioo]
      constructor
      · rintro ⟨⟨h1, _⟩, ⟨_, h2⟩⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, le_of_lt h2⟩, ⟨lt_trans (ha_pos m) h1, h2⟩⟩
    rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc, hsub,
      setLIntegral_congr Ioo_ae_eq_Ioc]
    have hcont : ContinuousOn (fun x => (-Real.log x) * x ^ k) (Icc (a m) 1) := by
      refine ContinuousOn.mul (ContinuousOn.neg ?_) (continuous_pow k).continuousOn
      exact Real.continuousOn_log.mono fun x hx => ne_of_gt (lt_of_lt_of_le (ha_pos m) hx.1)
    have hint : IntegrableOn (fun x => (-Real.log x) * x ^ k) (Ioc (a m) 1) volume :=
      hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hnn : 0 ≤ᵐ[volume.restrict (Ioc (a m) 1)] fun x => (-Real.log x) * x ^ k := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have hx0 : 0 < x := lt_trans (ha_pos m) hx.1
      exact mul_nonneg (neg_nonneg.mpr (Real.log_nonpos (le_of_lt hx0) hx.2))
        (pow_nonneg (le_of_lt hx0) k)
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
      ← intervalIntegral.integral_of_le (le_of_lt (ha_lt1 m)),
      integral_neg_log_mul_pow_subinterval k (ha_pos m) (le_of_lt (ha_lt1 m))]
  simp_rw [hval]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun m => ENNReal.ofReal_le_ofReal ?_
    have hlog_le : Real.log (a m) ≤ 0 :=
      Real.log_nonpos (le_of_lt (ha_pos m)) (le_of_lt (ha_lt1 m))
    have h1 : (a m) ^ (k + 1) * Real.log (a m) / ((k : ℝ) + 1) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (le_of_lt (ha_pos m)) _) hlog_le)
        (by positivity)
    have h2 : 0 ≤ (a m) ^ (k + 1) / ((k : ℝ) + 1) ^ 2 := by
      have := ha_pos m; positivity
    linarith
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    set δ : ℝ := (ε : ℝ)
    have hδ : 0 < δ := NNReal.coe_pos.mpr hε
    obtain ⟨m, hm⟩ := exists_nat_gt (9 / δ ^ 2)
    have ham_le : a m ≤ (δ / 3) ^ 2 := by
      dsimp only [a]
      have h1 : 9 / δ ^ 2 < (m : ℝ) + 2 := by linarith
      rw [div_lt_iff₀ (sq_pos_of_pos hδ)] at h1
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 2)]
      nlinarith
    have hsqrt_le : Real.sqrt (a m) ≤ δ / 3 := by
      calc Real.sqrt (a m) ≤ Real.sqrt ((δ / 3) ^ 2) := Real.sqrt_le_sqrt ham_le
        _ = δ / 3 := Real.sqrt_sq (by linarith)
    have ham_le_sqrt : a m ≤ Real.sqrt (a m) := by
      have h1 : a m ≤ 1 := le_of_lt (ha_lt1 m)
      have hsq : Real.sqrt (a m) * Real.sqrt (a m) = a m :=
        Real.mul_self_sqrt (le_of_lt (ha_pos m))
      have hsr_le1 : Real.sqrt (a m) ≤ 1 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h1
      nlinarith [Real.sqrt_nonneg (a m)]
    have hpow_le : (a m) ^ (k + 1) ≤ a m := by
      rw [pow_succ]
      have : (a m) ^ k ≤ 1 := pow_le_one₀ (le_of_lt (ha_pos m)) (le_of_lt (ha_lt1 m))
      nlinarith [ha_pos m]
    have hneglog : 0 ≤ -Real.log (a m) :=
      neg_nonneg.mpr (Real.log_nonpos (le_of_lt (ha_pos m)) (le_of_lt (ha_lt1 m)))
    have hterm1 : -((a m) ^ (k + 1) * Real.log (a m) / ((k : ℝ) + 1)) ≤ 2 * Real.sqrt (a m) := by
      have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hnum : -((a m) ^ (k + 1) * Real.log (a m)) ≤ 2 * Real.sqrt (a m) := by
        calc -((a m) ^ (k + 1) * Real.log (a m))
            = (a m) ^ (k + 1) * (-Real.log (a m)) := by ring
          _ ≤ a m * (-Real.log (a m)) := mul_le_mul_of_nonneg_right hpow_le hneglog
          _ = -a m * Real.log (a m) := by ring
          _ ≤ 2 * Real.sqrt (a m) := neg_mul_log_le_two_sqrt (ha_pos m)
      calc -((a m) ^ (k + 1) * Real.log (a m) / ((k : ℝ) + 1))
          = -((a m) ^ (k + 1) * Real.log (a m)) / ((k : ℝ) + 1) := by ring
        _ ≤ -((a m) ^ (k + 1) * Real.log (a m)) / 1 :=
            div_le_div_of_nonneg_left
              (by have hpa : 0 ≤ (a m) ^ (k + 1) := pow_nonneg (le_of_lt (ha_pos m)) _
                  nlinarith [hneglog])
              zero_lt_one hk_ge1
        _ ≤ 2 * Real.sqrt (a m) := by rw [div_one]; exact hnum
    have hterm2 : (a m) ^ (k + 1) / ((k : ℝ) + 1) ^ 2 ≤ Real.sqrt (a m) := by
      have hk_ge1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by
        have : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        nlinarith
      calc (a m) ^ (k + 1) / ((k : ℝ) + 1) ^ 2
          ≤ (a m) ^ (k + 1) / 1 :=
            div_le_div_of_nonneg_left (pow_nonneg (le_of_lt (ha_pos m)) _) zero_lt_one hk_ge1
        _ = (a m) ^ (k + 1) := div_one _
        _ ≤ a m := hpow_le
        _ ≤ Real.sqrt (a m) := ham_le_sqrt
    have hineq : 1 / ((k : ℝ) + 1) ^ 2 ≤
        (1 / ((k : ℝ) + 1) ^ 2 +
          (a m) ^ (k + 1) * Real.log (a m) / ((k : ℝ) + 1) -
          (a m) ^ (k + 1) / ((k : ℝ) + 1) ^ 2) + δ := by
      linarith [hterm1, hterm2, hsqrt_le]
    calc ENNReal.ofReal (1 / ((k : ℝ) + 1) ^ 2)
        ≤ ENNReal.ofReal ((1 / ((k : ℝ) + 1) ^ 2 +
            (a m) ^ (k + 1) * Real.log (a m) / ((k : ℝ) + 1) -
            (a m) ^ (k + 1) / ((k : ℝ) + 1) ^ 2) + δ) := ENNReal.ofReal_le_ofReal hineq
      _ ≤ ENNReal.ofReal (1 / ((k : ℝ) + 1) ^ 2 +
            (a m) ^ (k + 1) * Real.log (a m) / ((k : ℝ) + 1) -
            (a m) ^ (k + 1) / ((k : ℝ) + 1) ^ 2) + ENNReal.ofReal δ := ENNReal.ofReal_add_le
      _ ≤ (⨆ j, ENNReal.ofReal (1 / ((k : ℝ) + 1) ^ 2 +
            (a j) ^ (k + 1) * Real.log (a j) / ((k : ℝ) + 1) -
            (a j) ^ (k + 1) / ((k : ℝ) + 1) ^ 2)) + ε := by
          gcongr
          · exact le_iSup (fun j => ENNReal.ofReal (1 / ((k : ℝ) + 1) ^ 2 +
              (a j) ^ (k + 1) * Real.log (a j) / ((k : ℝ) + 1) -
              (a j) ^ (k + 1) / ((k : ℝ) + 1) ^ 2)) m
          · simp [δ, ENNReal.ofReal_coe_nnreal]

private lemma summable_beukers_term (r s : ℕ) :
    Summable fun m : ℕ =>
      1 / (((m : ℝ) + r + 1) ^ 2 * ((m : ℝ) + s + 1)) +
      1 / (((m : ℝ) + r + 1) * ((m : ℝ) + s + 1) ^ 2) := by
  have h3 := (summable_one_div_add_one_pow (p := 3) (by norm_num)).mul_left (2 : ℝ)
  refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) h3
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hr : (m : ℝ) + 1 ≤ (m : ℝ) + r + 1 := by linarith [Nat.cast_nonneg (α := ℝ) r]
  have hs : (m : ℝ) + 1 ≤ (m : ℝ) + s + 1 := by linarith [Nat.cast_nonneg (α := ℝ) s]
  have h1 : 1 / (((m : ℝ) + r + 1) ^ 2 * ((m : ℝ) + s + 1)) ≤ 1 / ((m : ℝ) + 1) ^ 3 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul, pow_succ]
    exact mul_le_mul (pow_le_pow_left₀ (le_of_lt hm1) hr 2) hs (le_of_lt hm1) (by positivity)
  have h2 : 1 / (((m : ℝ) + r + 1) * ((m : ℝ) + s + 1) ^ 2) ≤ 1 / ((m : ℝ) + 1) ^ 3 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul, pow_succ']
    exact mul_le_mul hr (pow_le_pow_left₀ (le_of_lt hm1) hs 2) (by positivity) (by positivity)
  linarith

private lemma lintegral_monomial_2d (r s : ℕ) :
    ∫⁻ p : ℝ × ℝ,
        ENNReal.ofReal ((-Real.log (p.1 * p.2) / (1 - p.1 * p.2)) * p.1 ^ r * p.2 ^ s)
        ∂(μ₀.prod μ₀) =
      ENNReal.ofReal (∑' m : ℕ,
        (1 / (((m : ℝ) + r + 1) ^ 2 * ((m : ℝ) + s + 1)) +
         1 / (((m : ℝ) + r + 1) * ((m : ℝ) + s + 1) ^ 2))) := by
  let g : ℕ → ℝ × ℝ → ENNReal := fun m p =>
    ENNReal.ofReal ((-Real.log p.1) * p.1 ^ (m + r) * p.2 ^ (m + s)) +
    ENNReal.ofReal (p.1 ^ (m + r) * ((-Real.log p.2) * p.2 ^ (m + s)))
  have h_ae : (fun p : ℝ × ℝ =>
        ENNReal.ofReal ((-Real.log (p.1 * p.2) / (1 - p.1 * p.2)) * p.1 ^ r * p.2 ^ s)) =ᵐ[
        μ₀.prod μ₀]
      fun p => ∑' m : ℕ, g m p := by
    have hmem : ∀ᵐ p : ℝ × ℝ ∂(μ₀.prod μ₀), p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
      rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
    filter_upwards [hmem] with p hp
    rcases hp with ⟨hx, hy⟩
    have hxy0 : 0 < p.1 * p.2 := mul_pos hx.1 hy.1
    have hxy1 : p.1 * p.2 < 1 := by nlinarith [hx.1, hx.2, hy.1, hy.2]
    have hgeom : HasSum (fun m : ℕ => (p.1 * p.2) ^ m) (1 - p.1 * p.2)⁻¹ :=
      hasSum_geometric_of_lt_one (le_of_lt hxy0) hxy1
    have hlog : -Real.log (p.1 * p.2) = (-Real.log p.1) + (-Real.log p.2) := by
      rw [Real.log_mul (ne_of_gt hx.1) (ne_of_gt hy.1)]; ring
    have hnn1 : 0 ≤ -Real.log p.1 := neg_nonneg.mpr (Real.log_nonpos (le_of_lt hx.1) (le_of_lt hx.2))
    have hnn2 : 0 ≤ -Real.log p.2 := neg_nonneg.mpr (Real.log_nonpos (le_of_lt hy.1) (le_of_lt hy.2))
    have hreal_sum : HasSum
        (fun m : ℕ =>
          (-Real.log p.1) * p.1 ^ (m + r) * p.2 ^ (m + s) +
          p.1 ^ (m + r) * ((-Real.log p.2) * p.2 ^ (m + s)))
        ((-Real.log (p.1 * p.2) / (1 - p.1 * p.2)) * p.1 ^ r * p.2 ^ s) := by
      have hmul := hgeom.mul_left ((-Real.log (p.1 * p.2)) * p.1 ^ r * p.2 ^ s)
      convert hmul using 1
      · funext m
        rw [hlog, mul_pow, pow_add, pow_add]
        ring
      · rw [div_eq_mul_inv]; ring
    rw [← hreal_sum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg]
    · refine tsum_congr fun m => ?_
      rw [ENNReal.ofReal_add
        (mul_nonneg (mul_nonneg hnn1 (pow_nonneg (le_of_lt hx.1) _)) (pow_nonneg (le_of_lt hy.1) _))
        (mul_nonneg (pow_nonneg (le_of_lt hx.1) _) (mul_nonneg hnn2 (pow_nonneg (le_of_lt hy.1) _)))]
    · intro m
      exact add_nonneg
        (mul_nonneg (mul_nonneg hnn1 (pow_nonneg (le_of_lt hx.1) _)) (pow_nonneg (le_of_lt hy.1) _))
        (mul_nonneg (pow_nonneg (le_of_lt hx.1) _) (mul_nonneg hnn2 (pow_nonneg (le_of_lt hy.1) _)))
    · exact hreal_sum.summable
  have hg_meas : ∀ m, AEMeasurable (g m) (μ₀.prod μ₀) := by
    intro m
    have hm1 : Measurable (fun p : ℝ × ℝ =>
        ENNReal.ofReal ((-Real.log p.1) * p.1 ^ (m + r) * p.2 ^ (m + s))) :=
      ENNReal.measurable_ofReal.comp
        (((Real.measurable_log.comp measurable_fst).neg.mul
          (measurable_fst.pow_const (m + r))).mul (measurable_snd.pow_const (m + s)))
    have hm2 : Measurable (fun p : ℝ × ℝ =>
        ENNReal.ofReal (p.1 ^ (m + r) * ((-Real.log p.2) * p.2 ^ (m + s)))) :=
      ENNReal.measurable_ofReal.comp
        ((measurable_fst.pow_const (m + r)).mul
          ((Real.measurable_log.comp measurable_snd).neg.mul (measurable_snd.pow_const (m + s))))
    exact (hm1.add hm2).aemeasurable
  rw [lintegral_congr_ae h_ae, lintegral_tsum hg_meas]
  have hterm : ∀ m : ℕ, ∫⁻ p : ℝ × ℝ, g m p ∂(μ₀.prod μ₀) =
      ENNReal.ofReal (1 / (((m : ℝ) + r + 1) ^ 2 * ((m : ℝ) + s + 1)) +
        1 / (((m : ℝ) + r + 1) * ((m : ℝ) + s + 1) ^ 2)) := by
    intro m
    have hm1 : AEMeasurable
        (fun p : ℝ × ℝ => ENNReal.ofReal ((-Real.log p.1) * p.1 ^ (m + r) * p.2 ^ (m + s)))
        (μ₀.prod μ₀) :=
      (ENNReal.measurable_ofReal.comp
        (((Real.measurable_log.comp measurable_fst).neg.mul
          (measurable_fst.pow_const (m + r))).mul (measurable_snd.pow_const (m + s)))).aemeasurable
    have hm2 : AEMeasurable
        (fun p : ℝ × ℝ => ENNReal.ofReal (p.1 ^ (m + r) * ((-Real.log p.2) * p.2 ^ (m + s))))
        (μ₀.prod μ₀) :=
      (ENNReal.measurable_ofReal.comp
        ((measurable_fst.pow_const (m + r)).mul
          ((Real.measurable_log.comp measurable_snd).neg.mul
            (measurable_snd.pow_const (m + s))))).aemeasurable
    dsimp only [g]
    rw [lintegral_add_left' hm1]
    have hsplit1 : (fun p : ℝ × ℝ =>
          ENNReal.ofReal ((-Real.log p.1) * p.1 ^ (m + r) * p.2 ^ (m + s))) =ᵐ[μ₀.prod μ₀]
        fun p => ENNReal.ofReal ((-Real.log p.1) * p.1 ^ (m + r)) *
          ENNReal.ofReal (p.2 ^ (m + s)) := by
      have hmem : ∀ᵐ p : ℝ × ℝ ∂(μ₀.prod μ₀), p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
        rw [Measure.prod_restrict]
        exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
      filter_upwards [hmem] with p ⟨hx, _⟩
      have hnn : 0 ≤ (-Real.log p.1) * p.1 ^ (m + r) :=
        mul_nonneg (neg_nonneg.mpr (Real.log_nonpos (le_of_lt hx.1) (le_of_lt hx.2)))
          (pow_nonneg (le_of_lt hx.1) _)
      rw [ENNReal.ofReal_mul hnn]
    have hsplit2 : (fun p : ℝ × ℝ =>
          ENNReal.ofReal (p.1 ^ (m + r) * ((-Real.log p.2) * p.2 ^ (m + s)))) =ᵐ[μ₀.prod μ₀]
        fun p => ENNReal.ofReal (p.1 ^ (m + r)) *
          ENNReal.ofReal ((-Real.log p.2) * p.2 ^ (m + s)) := by
      have hmem : ∀ᵐ p : ℝ × ℝ ∂(μ₀.prod μ₀), p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
        rw [Measure.prod_restrict]
        exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
      filter_upwards [hmem] with p ⟨hx, _⟩
      rw [ENNReal.ofReal_mul (pow_nonneg (le_of_lt hx.1) _)]
    rw [lintegral_congr_ae hsplit1, lintegral_congr_ae hsplit2]
    have hae_lp : ∀ k, AEMeasurable (fun x : ℝ => ENNReal.ofReal ((-Real.log x) * x ^ k)) μ₀ :=
      fun k => (ENNReal.measurable_ofReal.comp
        (Real.measurable_log.neg.mul (measurable_id.pow_const k))).aemeasurable
    have hae_p : ∀ k, AEMeasurable (fun x : ℝ => ENNReal.ofReal (x ^ k)) μ₀ :=
      fun k => (ENNReal.measurable_ofReal.comp (measurable_id.pow_const k)).aemeasurable
    rw [lintegral_prod_mul (hae_lp (m + r)) (hae_p (m + s)),
      lintegral_prod_mul (hae_p (m + r)) (hae_lp (m + s)),
      lintegral_neg_log_mul_pow_μ₀, lintegral_pow_μ₀, lintegral_pow_μ₀,
      lintegral_neg_log_mul_pow_μ₀,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    rw [one_div_mul_one_div, one_div_mul_one_div]
    push_cast
    rfl
  simp_rw [hterm]
  rw [ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) (summable_beukers_term r s)]

private lemma integrable_monomial_2d (r s : ℕ) :
    Integrable (fun p : ℝ × ℝ =>
      (-Real.log (p.1 * p.2) / (1 - p.1 * p.2)) * p.1 ^ r * p.2 ^ s) (μ₀.prod μ₀) := by
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ =>
      (-Real.log (p.1 * p.2) / (1 - p.1 * p.2)) * p.1 ^ r * p.2 ^ s) (μ₀.prod μ₀) := by
    refine Measurable.aestronglyMeasurable ?_
    exact ((((Real.measurable_log.comp (measurable_fst.mul measurable_snd)).neg.div
      (measurable_const.sub (measurable_fst.mul measurable_snd))).mul
      (measurable_fst.pow_const r)).mul (measurable_snd.pow_const s))
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal]
  · rw [lintegral_monomial_2d r s]
    exact ENNReal.ofReal_lt_top
  · have hmem : ∀ᵐ p : ℝ × ℝ ∂(μ₀.prod μ₀), p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
      rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
    filter_upwards [hmem] with p ⟨hx, hy⟩
    have hxy0 : 0 < p.1 * p.2 := mul_pos hx.1 hy.1
    have hxy1 : p.1 * p.2 < 1 := by nlinarith [hx.1, hx.2, hy.1, hy.2]
    have hlog : 0 ≤ -Real.log (p.1 * p.2) :=
      neg_nonneg.mpr (Real.log_nonpos (le_of_lt hxy0) (le_of_lt hxy1))
    exact mul_nonneg (mul_nonneg (div_nonneg hlog (by linarith)) (pow_nonneg (le_of_lt hx.1) r))
      (pow_nonneg (le_of_lt hy.1) s)

private lemma integral_monomial_2d (r s : ℕ) :
    ∫ x, ∫ y, (-Real.log (x * y) / (1 - x * y)) * x ^ r * y ^ s ∂μ₀ ∂μ₀ =
      ∑' m : ℕ,
        (1 / (((m : ℝ) + r + 1) ^ 2 * ((m : ℝ) + s + 1)) +
         1 / (((m : ℝ) + r + 1) * ((m : ℝ) + s + 1) ^ 2)) := by
  have hint := integrable_monomial_2d r s
  rw [← integral_prod _ hint]
  have hnn : 0 ≤ᵐ[μ₀.prod μ₀] fun p : ℝ × ℝ =>
      (-Real.log (p.1 * p.2) / (1 - p.1 * p.2)) * p.1 ^ r * p.2 ^ s := by
    have hmem : ∀ᵐ p : ℝ × ℝ ∂(μ₀.prod μ₀), p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
      rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
    filter_upwards [hmem] with p ⟨hx, hy⟩
    have hxy0 : 0 < p.1 * p.2 := mul_pos hx.1 hy.1
    have hxy1 : p.1 * p.2 < 1 := by nlinarith [hx.1, hx.2, hy.1, hy.2]
    exact mul_nonneg (mul_nonneg
      (div_nonneg (neg_nonneg.mpr (Real.log_nonpos (le_of_lt hxy0) (le_of_lt hxy1)))
        (by linarith))
      (pow_nonneg (le_of_lt hx.1) r)) (pow_nonneg (le_of_lt hy.1) s)
  have hof := ofReal_integral_eq_lintegral_ofReal hint hnn
  rw [lintegral_monomial_2d r s] at hof
  have h1 : 0 ≤ ∫ p : ℝ × ℝ,
      (-Real.log (p.1 * p.2) / (1 - p.1 * p.2)) * p.1 ^ r * p.2 ^ s ∂(μ₀.prod μ₀) :=
    integral_nonneg_of_ae hnn
  have h2 : 0 ≤ ∑' m : ℕ,
      (1 / (((m : ℝ) + r + 1) ^ 2 * ((m : ℝ) + s + 1)) +
       1 / (((m : ℝ) + r + 1) * ((m : ℝ) + s + 1) ^ 2)) :=
    tsum_nonneg fun m => by positivity
  exact (ENNReal.ofReal_eq_ofReal_iff h1 h2).mp hof

private lemma integrable_K :
    Integrable (fun p : (ℝ × ℝ) × ℝ => K p.1.1 p.1.2 p.2) ((μ₀.prod μ₀).prod μ₀) := by
  have hmeas : Measurable (fun p : (ℝ × ℝ) × ℝ => K p.1.1 p.1.2 p.2) :=
    (measurable_const.sub
      ((measurable_const.sub ((measurable_fst.comp measurable_fst).mul
        (measurable_snd.comp measurable_fst))).mul measurable_snd)).inv
  have hnn : 0 ≤ᵐ[(μ₀.prod μ₀).prod μ₀] fun p : (ℝ × ℝ) × ℝ => K p.1.1 p.1.2 p.2 := by
    have hmem : ∀ᵐ p : (ℝ × ℝ) × ℝ ∂((μ₀.prod μ₀).prod μ₀),
        p ∈ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) ×ˢ Ioo (0 : ℝ) 1 := by
      rw [Measure.prod_restrict, Measure.prod_restrict]
      exact ae_restrict_mem ((measurableSet_Ioo.prod measurableSet_Ioo).prod measurableSet_Ioo)
    filter_upwards [hmem] with p ⟨⟨hx, hy⟩, hz⟩
    exact le_of_lt (K_pos hx hy hz)
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal hnn,
    lintegral_prod (f := fun p : (ℝ × ℝ) × ℝ => ENNReal.ofReal (K p.1.1 p.1.2 p.2))
      (ENNReal.measurable_ofReal.comp hmeas).aemeasurable]
  have hinner : (fun q : ℝ × ℝ => ∫⁻ z, ENNReal.ofReal (K q.1 q.2 z) ∂μ₀) =ᵐ[μ₀.prod μ₀]
      fun q => ENNReal.ofReal (-Real.log (q.1 * q.2) / (1 - q.1 * q.2)) := by
    have hmem : ∀ᵐ q : ℝ × ℝ ∂(μ₀.prod μ₀), q ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
      rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
    filter_upwards [hmem] with q ⟨hx, hy⟩
    have hcont : ContinuousOn (fun z => K q.1 q.2 z) (Icc (0 : ℝ) 1) := by
      refine ContinuousOn.inv₀
        (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)) ?_
      intro z hz
      have h : 1 - (1 - q.1 * q.2) * z = (1 - z) + q.1 * q.2 * z := by ring
      have hxy : 0 < q.1 * q.2 := mul_pos hx.1 hy.1
      refine ne_of_gt ?_
      rw [h]
      by_cases hz0 : z = 0
      · subst hz0; linarith
      · have hpos : 0 < q.1 * q.2 * z := mul_pos hxy (lt_of_le_of_ne hz.1 (Ne.symm hz0))
        linarith [hz.2]
    have hintz : Integrable (fun z => K q.1 q.2 z) μ₀ :=
      hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hnnz : 0 ≤ᵐ[μ₀] fun z => K q.1 q.2 z := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
      exact le_of_lt (K_pos hx hy hz)
    rw [← ofReal_integral_eq_lintegral_ofReal hintz hnnz, integral_K_z hx hy]
  rw [lintegral_congr_ae hinner]
  have h00 := lintegral_monomial_2d 0 0
  simp only [pow_zero, mul_one] at h00
  rw [h00]
  exact ENNReal.ofReal_lt_top

private lemma integral_K_eq_two_zeta3 :
    ∫ x, ∫ y, ∫ z, K x y z ∂μ₀ ∂μ₀ ∂μ₀ = 2 * zeta3 := by
  have h1 : ∫ x, ∫ y, ∫ z, K x y z ∂μ₀ ∂μ₀ ∂μ₀ =
      ∫ x, ∫ y, (-Real.log (x * y) / (1 - x * y)) * x ^ 0 * y ^ 0 ∂μ₀ ∂μ₀ := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    simp only [pow_zero, mul_one]
    exact integral_K_z hx hy
  rw [h1, integral_monomial_2d 0 0, zeta3, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  simp only [Nat.cast_zero, add_zero]
  ring

private lemma integrable_K_yzx :
    Integrable (fun p : (ℝ × ℝ) × ℝ => K p.2 p.1.1 p.1.2) ((μ₀.prod μ₀).prod μ₀) := by
  have h1 : Integrable (fun p : ℝ × ℝ × ℝ => K p.1 p.2.1 p.2.2) (μ₀.prod (μ₀.prod μ₀)) :=
    ((measurePreserving_prodAssoc μ₀ μ₀ μ₀).integrable_comp_emb
      MeasurableEquiv.prodAssoc.measurableEmbedding).mp integrable_K
  have h2 : Integrable (fun p : (ℝ × ℝ) × ℝ => K p.2 p.1.1 p.1.2) ((μ₀.prod μ₀).prod μ₀) :=
    ((Measure.measurePreserving_swap (μ := μ₀.prod μ₀) (ν := μ₀)).integrable_comp_emb
      MeasurableEquiv.prodComm.measurableEmbedding).mpr h1
  exact h2

private lemma integral3_swap_12 {F : ℝ → ℝ → ℝ → ℝ}
    (hF : Integrable (fun p : (ℝ × ℝ) × ℝ => F p.1.1 p.1.2 p.2) ((μ₀.prod μ₀).prod μ₀)) :
    ∫ x, ∫ y, ∫ z, F x y z ∂μ₀ ∂μ₀ ∂μ₀ = ∫ y, ∫ x, ∫ z, F x y z ∂μ₀ ∂μ₀ ∂μ₀ :=
  integral_integral_swap hF.integral_prod_left

private lemma integral3_swap_23 {F : ℝ → ℝ → ℝ → ℝ}
    (hF : Integrable (fun p : (ℝ × ℝ) × ℝ => F p.1.1 p.1.2 p.2) ((μ₀.prod μ₀).prod μ₀)) :
    ∫ x, ∫ y, ∫ z, F x y z ∂μ₀ ∂μ₀ ∂μ₀ = ∫ x, ∫ z, ∫ y, F x y z ∂μ₀ ∂μ₀ ∂μ₀ := by
  have hF' : Integrable (fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2) (μ₀.prod (μ₀.prod μ₀)) :=
    ((measurePreserving_prodAssoc μ₀ μ₀ μ₀).integrable_comp_emb
      MeasurableEquiv.prodAssoc.measurableEmbedding).mp hF
  refine integral_congr_ae ?_
  filter_upwards [hF'.prod_right_ae] with x hx
  exact integral_integral_swap hx

/-! ### Part 4: The Beukers integral `I_n`, linear form in `ζ(3)`, and triple integral -/

private noncomputable def beukersI (n : ℕ) : ℝ :=
  ∫ x, ∫ y, (-Real.log (x * y) / (1 - x * y)) * P n x * P n y ∂μ₀ ∂μ₀

private lemma dvd_lcmUpto {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    k ∣ Nat.lcmUpto n :=
  Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hk1, hkn⟩)

private lemma monomial_eval_diag (r : ℕ) :
    ∑' m : ℕ,
        (1 / (((m : ℝ) + r + 1) ^ 2 * ((m : ℝ) + r + 1)) +
         1 / (((m : ℝ) + r + 1) * ((m : ℝ) + r + 1) ^ 2)) =
      2 * zeta3 - 2 * ∑ i ∈ Finset.range r, (1 : ℝ) / ((i : ℝ) + 1) ^ 3 := by
  have heq : (fun m : ℕ =>
      1 / (((m : ℝ) + r + 1) ^ 2 * ((m : ℝ) + r + 1)) +
      1 / (((m : ℝ) + r + 1) * ((m : ℝ) + r + 1) ^ 2)) =
    fun m : ℕ => (2 : ℝ) * (1 / (((m + r : ℕ) : ℝ) + 1) ^ 3) := by
    funext m; push_cast; ring
  rw [heq, tsum_mul_left]
  have hsum := summable_one_div_add_one_pow (p := 3) (by norm_num)
  have htail := hsum.sum_add_tsum_nat_add r
  have htail' : (∑ i ∈ Finset.range r, (1 : ℝ) / ((i : ℝ) + 1) ^ 3) +
      (∑' m : ℕ, (1 : ℝ) / (((m + r : ℕ) : ℝ) + 1) ^ 3) = zeta3 := by
    simpa [zeta3] using htail
  linarith

private lemma monomial_eval_gt {r s : ℕ} (hsr : s < r) :
    ∑' m : ℕ,
        (1 / (((m : ℝ) + r + 1) ^ 2 * ((m : ℝ) + s + 1)) +
         1 / (((m : ℝ) + r + 1) * ((m : ℝ) + s + 1) ^ 2)) =
      (1 / ((r - s : ℕ) : ℝ)) *
        ∑ i ∈ Finset.range (r - s), (1 : ℝ) / ((i : ℝ) + s + 1) ^ 2 := by
  set d := r - s
  have hd : 0 < d := Nat.sub_pos_of_lt hsr
  have hd_cast : (d : ℝ) = (r : ℝ) - (s : ℝ) := Nat.cast_sub (le_of_lt hsr)
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hd)
  let f : ℕ → ℝ := fun m => 1 / ((m : ℝ) + s + 1) ^ 2
  have hf_sum : Summable f := summable_one_div_add_shift_pow (p := 2) (by norm_num) s
  have hshift_sum : Summable (fun m => f (m + d)) :=
    hf_sum.comp_injective (add_left_injective d)
  have hterm : (fun m : ℕ =>
      1 / (((m : ℝ) + r + 1) ^ 2 * ((m : ℝ) + s + 1)) +
      1 / (((m : ℝ) + r + 1) * ((m : ℝ) + s + 1) ^ 2)) =
    fun m : ℕ => (1 / (d : ℝ)) * (f m - f (m + d)) := by
    funext m
    dsimp only [f]
    have hmr : ((m + d : ℕ) : ℝ) + s + 1 = (m : ℝ) + r + 1 := by
      rw [Nat.cast_add, hd_cast]; ring
    rw [hmr]
    have h1 : ((m : ℝ) + r + 1) ≠ 0 := by positivity
    have h2 : ((m : ℝ) + s + 1) ≠ 0 := by positivity
    field_simp [hd_ne, h1, h2]
    rw [hd_cast]
    ring
  rw [hterm, tsum_mul_left, hf_sum.tsum_sub hshift_sum]
  have htail := hf_sum.sum_add_tsum_nat_add d
  have hdiff : (∑' m, f m) - (∑' m, f (m + d)) = ∑ i ∈ Finset.range d, f i := by
    linarith [htail]
  rw [hdiff]

private lemma monomial_lcm_cubed_int {n r s : ℕ} (hr : r ≤ n) (hs : s ≤ n) :
    ∃ (a b : ℤ),
      ((Nat.lcmUpto n : ℝ) ^ 3) *
        (∫ x, ∫ y, (-Real.log (x * y) / (1 - x * y)) * x ^ r * y ^ s ∂μ₀ ∂μ₀) =
        (a : ℝ) * zeta3 + (b : ℝ) := by
  rw [integral_monomial_2d r s]
  set D := Nat.lcmUpto n
  rcases lt_trichotomy r s with hrs | rfl | hsr
  · -- r < s: symmetric to s < r
    have hsym : (∑' m : ℕ,
        (1 / (((m : ℝ) + r + 1) ^ 2 * ((m : ℝ) + s + 1)) +
         1 / (((m : ℝ) + r + 1) * ((m : ℝ) + s + 1) ^ 2))) =
      ∑' m : ℕ,
        (1 / (((m : ℝ) + s + 1) ^ 2 * ((m : ℝ) + r + 1)) +
         1 / (((m : ℝ) + s + 1) * ((m : ℝ) + r + 1) ^ 2)) := by
      refine tsum_congr fun m => by ring
    rw [hsym, monomial_eval_gt hrs]
    have hd_dvd : (s - r) ∣ D := dvd_lcmUpto (by omega) (by omega)
    obtain ⟨q₀, hq₀⟩ := hd_dvd
    refine ⟨0, ∑ i ∈ Finset.range (s - r), ((q₀ * (D / (i + r + 1)) ^ 2 : ℕ) : ℤ), ?_⟩
    rw [Int.cast_zero, zero_mul, zero_add, Int.cast_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i < s - r := Finset.mem_range.mp hi
    have hk_dvd : (i + r + 1) ∣ D := dvd_lcmUpto (by omega) (by omega)
    have hD_k : (D : ℝ) = ((D / (i + r + 1) : ℕ) : ℝ) * ((i : ℝ) + r + 1) := by
      have := Nat.div_mul_cancel hk_dvd
      have hcast : ((D / (i + r + 1) * (i + r + 1) : ℕ) : ℝ) = (D : ℝ) := by exact_mod_cast this
      push_cast at hcast
      linarith
    have hD_d : (D : ℝ) = ((s - r : ℕ) : ℝ) * (q₀ : ℝ) := by exact_mod_cast hq₀
    have hd_ne : ((s - r : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk_ne : ((i : ℝ) + r + 1) ≠ 0 := by positivity
    push_cast
    calc (D : ℝ) ^ 3 * ((1 / ((s - r : ℕ) : ℝ)) * (1 / ((i : ℝ) + r + 1) ^ 2))
        = ((D : ℝ) / ((s - r : ℕ) : ℝ)) * ((D : ℝ) / ((i : ℝ) + r + 1)) ^ 2 := by
            field_simp [hd_ne, hk_ne]
      _ = (q₀ : ℝ) * ((D / (i + r + 1) : ℕ) : ℝ) ^ 2 := by
            rw [show (D : ℝ) / ((s - r : ℕ) : ℝ) = (q₀ : ℝ) by
              rw [hD_d, mul_div_cancel_left₀ _ hd_ne],
              show (D : ℝ) / ((i : ℝ) + r + 1) = ((D / (i + r + 1) : ℕ) : ℝ) by
              rw [hD_k, mul_div_cancel_right₀ _ hk_ne]]
  · -- r = s
    rw [monomial_eval_diag r]
    refine ⟨(2 * D ^ 3 : ℕ), -(∑ i ∈ Finset.range r, (2 * (D / (i + 1)) ^ 3 : ℕ) : ℤ), ?_⟩
    rw [Int.cast_neg, Int.cast_sum, mul_sub, Finset.mul_sum, Finset.mul_sum]
    have h1 : (D : ℝ) ^ 3 * (2 * zeta3) = (((2 * D ^ 3 : ℕ) : ℤ) : ℝ) * zeta3 := by
      push_cast; ring
    rw [h1, sub_eq_add_neg]
    congr 1
    rw [neg_inj]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i < r := Finset.mem_range.mp hi
    have hk_dvd : (i + 1) ∣ D := dvd_lcmUpto (by omega) (by omega)
    have hD_k : (D : ℝ) = ((D / (i + 1) : ℕ) : ℝ) * ((i : ℝ) + 1) := by
      have := Nat.div_mul_cancel hk_dvd
      have hcast : ((D / (i + 1) * (i + 1) : ℕ) : ℝ) = (D : ℝ) := by exact_mod_cast this
      push_cast at hcast
      linarith
    have hk_ne : ((i : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    calc (D : ℝ) ^ 3 * (2 * (1 / ((i : ℝ) + 1) ^ 3))
        = 2 * ((D : ℝ) / ((i : ℝ) + 1)) ^ 3 := by field_simp [hk_ne]
      _ = 2 * ((D / (i + 1) : ℕ) : ℝ) ^ 3 := by rw [hD_k, mul_div_cancel_right₀ _ hk_ne]
  · -- s < r
    rw [monomial_eval_gt hsr]
    have hd_dvd : (r - s) ∣ D := dvd_lcmUpto (by omega) (by omega)
    obtain ⟨q₀, hq₀⟩ := hd_dvd
    refine ⟨0, ∑ i ∈ Finset.range (r - s), ((q₀ * (D / (i + s + 1)) ^ 2 : ℕ) : ℤ), ?_⟩
    rw [Int.cast_zero, zero_mul, zero_add, Int.cast_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i < r - s := Finset.mem_range.mp hi
    have hk_dvd : (i + s + 1) ∣ D := dvd_lcmUpto (by omega) (by omega)
    have hD_k : (D : ℝ) = ((D / (i + s + 1) : ℕ) : ℝ) * ((i : ℝ) + s + 1) := by
      have := Nat.div_mul_cancel hk_dvd
      have hcast : ((D / (i + s + 1) * (i + s + 1) : ℕ) : ℝ) = (D : ℝ) := by exact_mod_cast this
      push_cast at hcast
      linarith
    have hD_d : (D : ℝ) = ((r - s : ℕ) : ℝ) * (q₀ : ℝ) := by exact_mod_cast hq₀
    have hd_ne : ((r - s : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk_ne : ((i : ℝ) + s + 1) ≠ 0 := by positivity
    push_cast
    calc (D : ℝ) ^ 3 * ((1 / ((r - s : ℕ) : ℝ)) * (1 / ((i : ℝ) + s + 1) ^ 2))
        = ((D : ℝ) / ((r - s : ℕ) : ℝ)) * ((D : ℝ) / ((i : ℝ) + s + 1)) ^ 2 := by
            field_simp [hd_ne, hk_ne]
      _ = (q₀ : ℝ) * ((D / (i + s + 1) : ℕ) : ℝ) ^ 2 := by
            rw [show (D : ℝ) / ((r - s : ℕ) : ℝ) = (q₀ : ℝ) by
              rw [hD_d, mul_div_cancel_left₀ _ hd_ne],
              show (D : ℝ) / ((i : ℝ) + s + 1) = ((D / (i + s + 1) : ℕ) : ℝ) by
              rw [hD_k, mul_div_cancel_right₀ _ hk_ne]]

private lemma beukers_linear_form (n : ℕ) :
    ∃ A B : ℤ, ((Nat.lcmUpto n : ℝ) ^ 3) * beukersI n = (A : ℝ) * zeta3 + (B : ℝ) := by
  have hexpand : ∀ x y : ℝ,
      (-Real.log (x * y) / (1 - x * y)) * P n x * P n y =
        ∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n + 1),
          ((legCoeff n r * legCoeff n s : ℤ) : ℝ) *
            ((-Real.log (x * y) / (1 - x * y)) * x ^ r * y ^ s) := by
    intro x y
    dsimp only [P]
    conv_lhs => arg 1; rw [Finset.mul_sum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    push_cast
    ring
  have hbeukers_sum : beukersI n =
      ∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n + 1),
        ((legCoeff n r * legCoeff n s : ℤ) : ℝ) *
          (∫ x, ∫ y, (-Real.log (x * y) / (1 - x * y)) * x ^ r * y ^ s ∂μ₀ ∂μ₀) := by
    unfold beukersI
    have hprod_int : ∀ r s, Integrable (fun p : ℝ × ℝ =>
        ((legCoeff n r * legCoeff n s : ℤ) : ℝ) *
          ((-Real.log (p.1 * p.2) / (1 - p.1 * p.2)) * p.1 ^ r * p.2 ^ s)) (μ₀.prod μ₀) :=
      fun r s => (integrable_monomial_2d r s).const_mul _
    have hsum_int : Integrable (fun p : ℝ × ℝ =>
        ∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n + 1),
          ((legCoeff n r * legCoeff n s : ℤ) : ℝ) *
            ((-Real.log (p.1 * p.2) / (1 - p.1 * p.2)) * p.1 ^ r * p.2 ^ s)) (μ₀.prod μ₀) :=
      integrable_finsetSum _ fun r _ => integrable_finsetSum _ fun s _ => hprod_int r s
    have hprod_eq : ∫ x, ∫ y, (-Real.log (x * y) / (1 - x * y)) * P n x * P n y ∂μ₀ ∂μ₀ =
        ∫ p : ℝ × ℝ,
          ∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n + 1),
            ((legCoeff n r * legCoeff n s : ℤ) : ℝ) *
              ((-Real.log (p.1 * p.2) / (1 - p.1 * p.2)) * p.1 ^ r * p.2 ^ s) ∂(μ₀.prod μ₀) := by
      rw [integral_prod _ hsum_int]
      refine integral_congr_ae (ae_of_all _ fun x => integral_congr_ae (ae_of_all _ fun y => ?_))
      exact hexpand x y
    rw [hprod_eq, integral_finsetSum _ fun r _ =>
      integrable_finsetSum _ fun s _ => hprod_int r s]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [integral_finsetSum _ fun s _ => hprod_int r s]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [integral_const_mul, integral_prod _ (integrable_monomial_2d r s)]
  rw [hbeukers_sum, Finset.mul_sum]
  have hterm : ∀ r ∈ Finset.range (n + 1), ∀ s ∈ Finset.range (n + 1),
      ∃ a b : ℤ, ((Nat.lcmUpto n : ℝ) ^ 3) *
        (((legCoeff n r * legCoeff n s : ℤ) : ℝ) *
          (∫ x, ∫ y, (-Real.log (x * y) / (1 - x * y)) * x ^ r * y ^ s ∂μ₀ ∂μ₀)) =
        (a : ℝ) * zeta3 + (b : ℝ) := by
    intro r hr s hs
    obtain ⟨a, b, hab⟩ := monomial_lcm_cubed_int
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))
    refine ⟨legCoeff n r * legCoeff n s * a, legCoeff n r * legCoeff n s * b, ?_⟩
    have hmul : ((Nat.lcmUpto n : ℝ) ^ 3) *
        (((legCoeff n r * legCoeff n s : ℤ) : ℝ) *
          (∫ x, ∫ y, (-Real.log (x * y) / (1 - x * y)) * x ^ r * y ^ s ∂μ₀ ∂μ₀)) =
        ((legCoeff n r * legCoeff n s : ℤ) : ℝ) *
          (((Nat.lcmUpto n : ℝ) ^ 3) *
            (∫ x, ∫ y, (-Real.log (x * y) / (1 - x * y)) * x ^ r * y ^ s ∂μ₀ ∂μ₀)) := by ring
    rw [hmul, hab]
    push_cast
    ring
  choose a b hab using hterm
  refine ⟨∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n + 1),
      if hr : r ∈ Finset.range (n + 1) then
        if hs : s ∈ Finset.range (n + 1) then a r hr s hs else 0 else 0,
    ∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n + 1),
      if hr : r ∈ Finset.range (n + 1) then
        if hs : s ∈ Finset.range (n + 1) then b r hr s hs else 0 else 0, ?_⟩
  rw [Int.cast_sum, Int.cast_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [Finset.mul_sum, Int.cast_sum, Int.cast_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s hs => ?_
  simp only [hr, hs, ↓reduceDIte]
  exact hab r hr s hs

private lemma P_bounded_on_Ioo (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Ioo (0 : ℝ) 1, |P n t| ≤ M := by
  refine ⟨∑ k ∈ Finset.range (n + 1), |(legCoeff n k : ℝ)|,
    Finset.sum_nonneg fun _ _ => abs_nonneg _, fun t ht => ?_⟩
  calc |P n t|
      ≤ ∑ k ∈ Finset.range (n + 1), |(legCoeff n k : ℝ) * t ^ k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range (n + 1), |(legCoeff n k : ℝ)| := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [abs_mul, abs_pow, abs_of_pos ht.1]
        have h1 : t ^ k ≤ 1 := pow_le_one₀ (le_of_lt ht.1) (le_of_lt ht.2)
        nlinarith [abs_nonneg (legCoeff n k : ℝ)]

private lemma beukers_triple_integral (n : ℕ) :
    beukersI n =
      ∫ x, ∫ w, ∫ y,
        x ^ n * (1 - x) ^ n * y ^ n * (1 - y) ^ n * w ^ n * (1 - w) ^ n /
          (1 - (1 - x * y) * w) ^ (n + 1) ∂μ₀ ∂μ₀ ∂μ₀ := by
  obtain ⟨M, hM0, hM⟩ := P_bounded_on_Ioo n
  have hP_meas : Measurable (P n) := by
    unfold P
    exact Finset.measurable_sum _ fun k _ => measurable_const.mul (measurable_id.pow_const k)
  have hmem3 : ∀ᵐ p : (ℝ × ℝ) × ℝ ∂((μ₀.prod μ₀).prod μ₀),
      p ∈ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) ×ˢ Ioo (0 : ℝ) 1 := by
    rw [Measure.prod_restrict, Measure.prod_restrict]
    exact ae_restrict_mem ((measurableSet_Ioo.prod measurableSet_Ioo).prod measurableSet_Ioo)
  -- Step 0: Rewrite `beukersI n` as triple integral of `P n x * P n y * K x y z`.
  let F0 : ℝ → ℝ → ℝ → ℝ := fun x y z => P n x * P n y * K x y z
  have h0 : beukersI n = ∫ x, ∫ y, ∫ z, F0 x y z ∂μ₀ ∂μ₀ ∂μ₀ := by
    unfold beukersI
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    dsimp only [F0]
    rw [integral_const_mul, integral_K_z hx hy]
    ring
  have hF0_int : Integrable (fun p : (ℝ × ℝ) × ℝ => F0 p.1.1 p.1.2 p.2)
      ((μ₀.prod μ₀).prod μ₀) := by
    refine Integrable.mono' (integrable_K.const_mul (M * M)) ?_ ?_
    · refine Measurable.aestronglyMeasurable ?_
      exact ((hP_meas.comp (measurable_fst.comp measurable_fst)).mul
        (hP_meas.comp (measurable_snd.comp measurable_fst))).mul
        (measurable_const.sub ((measurable_const.sub
          ((measurable_fst.comp measurable_fst).mul
            (measurable_snd.comp measurable_fst))).mul measurable_snd)).inv
    · filter_upwards [hmem3] with p ⟨⟨hx, hy⟩, hz⟩
      dsimp only [F0]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (K_pos hx hy hz)]
      have h1 : |P n p.1.1| * |P n p.1.2| ≤ M * M :=
        mul_le_mul (hM p.1.1 hx) (hM p.1.2 hy) (abs_nonneg _) hM0
      exact mul_le_mul_of_nonneg_right h1 (le_of_lt (K_pos hx hy hz))
  have hF0_swap_int : Integrable (fun p : (ℝ × ℝ) × ℝ => F0 p.1.2 p.1.1 p.2)
      ((μ₀.prod μ₀).prod μ₀) := by
    refine Integrable.mono' (integrable_K.const_mul (M * M)) ?_ ?_
    · refine Measurable.aestronglyMeasurable ?_
      exact ((hP_meas.comp (measurable_snd.comp measurable_fst)).mul
        (hP_meas.comp (measurable_fst.comp measurable_fst))).mul
        (measurable_const.sub ((measurable_const.sub
          ((measurable_snd.comp measurable_fst).mul
            (measurable_fst.comp measurable_fst))).mul measurable_snd)).inv
    · filter_upwards [hmem3] with p ⟨⟨hy, hx⟩, hz⟩
      dsimp only [F0]
      have hKsym : K p.1.2 p.1.1 p.2 = K p.1.1 p.1.2 p.2 := by simp only [K, mul_comm]
      rw [hKsym, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (K_pos hy hx hz)]
      have h1 : |P n p.1.2| * |P n p.1.1| ≤ M * M :=
        mul_le_mul (hM p.1.2 hx) (hM p.1.1 hy) (abs_nonneg _) hM0
      exact mul_le_mul_of_nonneg_right h1 (le_of_lt (K_pos hy hx hz))
  -- Step 1: Swap `(x, y, z)` to `(y, z, x)` and integrate by parts in `x`.
  let F1 : ℝ → ℝ → ℝ → ℝ := fun y z x =>
    P n y * (x ^ n * (1 - x) ^ n * (y * z) ^ n / (1 - (1 - x * y) * z) ^ (n + 1))
  have h1 : ∫ x, ∫ y, ∫ z, F0 x y z ∂μ₀ ∂μ₀ ∂μ₀ =
      ∫ y, ∫ z, ∫ x, F1 y z x ∂μ₀ ∂μ₀ ∂μ₀ := by
    rw [integral3_swap_12 hF0_int, integral3_swap_23 hF0_swap_int]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    have heq1 : (fun x => F0 x y z) = fun x => P n y * (P n x / ((1 - z) + (y * z) * x)) := by
      funext x; dsimp only [F0, K]
      rw [div_eq_mul_inv, show 1 - (1 - x * y) * z = 1 - z + y * z * x by ring]
      ring
    have heq2 : (fun x => F1 y z x) =
        fun x => P n y * (x ^ n * (1 - x) ^ n * (y * z) ^ n / ((1 - z) + (y * z) * x) ^ (n + 1)) := by
      funext x; dsimp only [F1]
      rw [show 1 - (1 - x * y) * z = 1 - z + y * z * x by ring]
    rw [heq1, heq2, integral_const_mul, integral_const_mul,
      integral_μ₀_eq_intervalIntegral, integral_μ₀_eq_intervalIntegral,
      integral_P_div_linear n (by linarith [hz.2]) (le_of_lt (mul_pos hy.1 hz.1))]
  -- Step 2: Swap `(y, z, x)` to `(y, x, z)` and apply the Möbius substitution in `z`.
  have hF1_int : Integrable (fun p : (ℝ × ℝ) × ℝ => F1 p.1.1 p.1.2 p.2)
      ((μ₀.prod μ₀).prod μ₀) := by
    refine Integrable.mono' (integrable_K_yzx.const_mul M) ?_ ?_
    · refine Measurable.aestronglyMeasurable ?_
      exact (hP_meas.comp (measurable_fst.comp measurable_fst)).mul
        ((((measurable_snd.pow_const n).mul
          ((measurable_const.sub measurable_snd).pow_const n)).mul
          (((measurable_fst.comp measurable_fst).mul
            (measurable_snd.comp measurable_fst)).pow_const n)).div
          ((measurable_const.sub
            ((measurable_const.sub (measurable_snd.mul (measurable_fst.comp measurable_fst))).mul
              (measurable_snd.comp measurable_fst))).pow_const (n + 1)))
    · filter_upwards [hmem3] with p ⟨⟨hy, hz⟩, hx⟩
      dsimp only [F1]
      have hd : 0 < 1 - (1 - p.2 * p.1.1) * p.1.2 := K_denom_pos hx hy hz
      have hxyz_le : p.2 * p.1.1 * p.1.2 ≤ 1 - (1 - p.2 * p.1.1) * p.1.2 := by
        linarith [hz.2]
      have hfrac_le : (p.2 * p.1.1 * p.1.2) ^ n / (1 - (1 - p.2 * p.1.1) * p.1.2) ^ n ≤ 1 := by
        rw [div_le_one (pow_pos hd n)]
        exact pow_le_pow_left₀ (by positivity [hx.1, hy.1, hz.1]) hxyz_le n
      have h1mx_le : (1 - p.2) ^ n ≤ 1 := pow_le_one₀ (by linarith [hx.2]) (by linarith [hx.1])
      have hratio : p.2 ^ n * (1 - p.2) ^ n * (p.1.1 * p.1.2) ^ n /
          (1 - (1 - p.2 * p.1.1) * p.1.2) ^ (n + 1) ≤ K p.2 p.1.1 p.1.2 := by
        dsimp only [K]
        rw [pow_succ, ← div_div, show p.2 ^ n * (1 - p.2) ^ n * (p.1.1 * p.1.2) ^ n =
          (1 - p.2) ^ n * (p.2 * p.1.1 * p.1.2) ^ n by rw [mul_pow, mul_pow]; ring,
          mul_div_assoc, div_eq_mul_inv]
        have hprod : (1 - p.2) ^ n * ((p.2 * p.1.1 * p.1.2) ^ n /
            (1 - (1 - p.2 * p.1.1) * p.1.2) ^ n) ≤ 1 * 1 :=
          mul_le_mul h1mx_le hfrac_le
            (div_nonneg (pow_nonneg (by positivity [hx.1, hy.1, hz.1]) n) (le_of_lt (pow_pos hd n)))
            zero_le_one
        nlinarith [inv_pos.mpr hd]
      have hratio_nn : 0 ≤ p.2 ^ n * (1 - p.2) ^ n * (p.1.1 * p.1.2) ^ n /
          (1 - (1 - p.2 * p.1.1) * p.1.2) ^ (n + 1) := by
        have h1 : 0 ≤ 1 - p.2 := by linarith [hx.2]
        have h2 : 0 ≤ p.2 := le_of_lt hx.1
        have h3 : 0 ≤ p.1.1 * p.1.2 := le_of_lt (mul_pos hy.1 hz.1)
        positivity
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hratio_nn]
      exact mul_le_mul (hM p.1.1 hy) hratio hratio_nn hM0
  let F2 : ℝ → ℝ → ℝ → ℝ := fun y x w =>
    P n y * ((1 - x) ^ n * (1 - w) ^ n * K x y w)
  have h2 : ∫ y, ∫ z, ∫ x, F1 y z x ∂μ₀ ∂μ₀ ∂μ₀ =
      ∫ y, ∫ x, ∫ w, F2 y x w ∂μ₀ ∂μ₀ ∂μ₀ := by
    rw [integral3_swap_23 hF1_int]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    dsimp only [F1, F2, K]
    rw [integral_const_mul, integral_const_mul,
      integral_μ₀_eq_intervalIntegral, integral_μ₀_eq_intervalIntegral,
      integral_mobius_z n hx hy]
    simp_rw [div_eq_mul_inv]
  -- Step 3: Swap `(y, x, w)` to `(x, w, y)` and integrate by parts in `y`.
  have hF2_int : Integrable (fun p : (ℝ × ℝ) × ℝ => F2 p.1.1 p.1.2 p.2)
      ((μ₀.prod μ₀).prod μ₀) := by
    refine Integrable.mono' (integrable_K.const_mul M) ?_ ?_
    · refine Measurable.aestronglyMeasurable ?_
      exact (hP_meas.comp (measurable_fst.comp measurable_fst)).mul
        ((((measurable_const.sub (measurable_snd.comp measurable_fst)).pow_const n).mul
          ((measurable_const.sub measurable_snd).pow_const n)).mul
          (measurable_const.sub ((measurable_const.sub
            ((measurable_snd.comp measurable_fst).mul
              (measurable_fst.comp measurable_fst))).mul measurable_snd)).inv)
    · filter_upwards [hmem3] with p ⟨⟨hy, hx⟩, hw⟩
      dsimp only [F2]
      have hKsym : K p.1.2 p.1.1 p.2 = K p.1.1 p.1.2 p.2 := by simp only [K, mul_comm]
      have h1x : (1 - p.1.2) ^ n ≤ 1 := pow_le_one₀ (by linarith [hx.2]) (by linarith [hx.1])
      have h1w : (1 - p.2) ^ n ≤ 1 := pow_le_one₀ (by linarith [hw.2]) (by linarith [hw.1])
      have hprod_nn : 0 ≤ (1 - p.1.2) ^ n * (1 - p.2) ^ n * K p.1.2 p.1.1 p.2 := by
        have h1 : 0 ≤ 1 - p.1.2 := by linarith [hx.2]
        have h2 : 0 ≤ 1 - p.2 := by linarith [hw.2]
        have h3 : 0 ≤ K p.1.2 p.1.1 p.2 := le_of_lt (K_pos hx hy hw)
        positivity
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hprod_nn, hKsym]
      have hprod_le : (1 - p.1.2) ^ n * (1 - p.2) ^ n ≤ 1 := by
        have := mul_le_mul h1x h1w (pow_nonneg (by linarith [hw.2]) n) zero_le_one
        linarith
      have hKnn : 0 ≤ K p.1.1 p.1.2 p.2 := le_of_lt (K_pos hy hx hw)
      calc |P n p.1.1| * ((1 - p.1.2) ^ n * (1 - p.2) ^ n * K p.1.1 p.1.2 p.2)
          ≤ M * (1 * K p.1.1 p.1.2 p.2) :=
            mul_le_mul (hM p.1.1 hy) (mul_le_mul_of_nonneg_right hprod_le hKnn)
              (by nlinarith [hprod_nn, hKsym]) hM0
        _ = M * K p.1.1 p.1.2 p.2 := by rw [one_mul]
  have hF2_swap_int : Integrable (fun p : (ℝ × ℝ) × ℝ => F2 p.1.2 p.1.1 p.2)
      ((μ₀.prod μ₀).prod μ₀) := by
    refine Integrable.mono' (integrable_K.const_mul M) ?_ ?_
    · refine Measurable.aestronglyMeasurable ?_
      exact (hP_meas.comp (measurable_snd.comp measurable_fst)).mul
        ((((measurable_const.sub (measurable_fst.comp measurable_fst)).pow_const n).mul
          ((measurable_const.sub measurable_snd).pow_const n)).mul
          (measurable_const.sub ((measurable_const.sub
            ((measurable_fst.comp measurable_fst).mul
              (measurable_snd.comp measurable_fst))).mul measurable_snd)).inv)
    · filter_upwards [hmem3] with p ⟨⟨hx, hy⟩, hw⟩
      dsimp only [F2]
      have h1x : (1 - p.1.1) ^ n ≤ 1 := pow_le_one₀ (by linarith [hx.2]) (by linarith [hx.1])
      have h1w : (1 - p.2) ^ n ≤ 1 := pow_le_one₀ (by linarith [hw.2]) (by linarith [hw.1])
      have hKnn : 0 ≤ K p.1.1 p.1.2 p.2 := le_of_lt (K_pos hx hy hw)
      have hprod_nn : 0 ≤ (1 - p.1.1) ^ n * (1 - p.2) ^ n * K p.1.1 p.1.2 p.2 := by
        have h1 : 0 ≤ 1 - p.1.1 := by linarith [hx.2]
        have h2 : 0 ≤ 1 - p.2 := by linarith [hw.2]
        positivity
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hprod_nn]
      have hprod_le : (1 - p.1.1) ^ n * (1 - p.2) ^ n ≤ 1 := by
        have := mul_le_mul h1x h1w (pow_nonneg (by linarith [hw.2]) n) zero_le_one
        linarith
      calc |P n p.1.2| * ((1 - p.1.1) ^ n * (1 - p.2) ^ n * K p.1.1 p.1.2 p.2)
          ≤ M * (1 * K p.1.1 p.1.2 p.2) :=
            mul_le_mul (hM p.1.2 hy) (mul_le_mul_of_nonneg_right hprod_le hKnn)
              hprod_nn hM0
        _ = M * K p.1.1 p.1.2 p.2 := by rw [one_mul]
  rw [h0, h1, h2, integral3_swap_12 hF2_int, integral3_swap_23 hF2_swap_int]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
  have heq1 : (fun y => F2 y x w) =
      fun y => ((1 - x) ^ n * (1 - w) ^ n) * (P n y / ((1 - w) + (x * w) * y)) := by
    funext y; dsimp only [F2, K]
    rw [div_eq_mul_inv, show 1 - (1 - x * y) * w = 1 - w + x * w * y by ring]
    ring
  have heq2 : (fun y =>
      x ^ n * (1 - x) ^ n * y ^ n * (1 - y) ^ n * w ^ n * (1 - w) ^ n /
        (1 - (1 - x * y) * w) ^ (n + 1)) =
      fun y => ((1 - x) ^ n * (1 - w) ^ n) *
        (y ^ n * (1 - y) ^ n * (x * w) ^ n / ((1 - w) + (x * w) * y) ^ (n + 1)) := by
    funext y
    rw [show 1 - (1 - x * y) * w = 1 - w + x * w * y by ring, mul_pow]
    ring
  rw [heq1, heq2, integral_const_mul, integral_const_mul,
    integral_μ₀_eq_intervalIntegral, integral_μ₀_eq_intervalIntegral,
    integral_P_div_linear n (by linarith [hw.2]) (le_of_lt (mul_pos hx.1 hw.1))]

/-! ### Part 5: Strict positivity and exponential upper bound on `I_n` -/

private lemma pointwise_beukers_bound {x y w : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) (hw : w ∈ Ioo (0 : ℝ) 1) :
    x * (1 - x) * y * (1 - y) * w * (1 - w) / (1 - (1 - x * y) * w) ≤
      (Real.sqrt 2 - 1) ^ 4 := by
  set s : ℝ := Real.sqrt (x * y)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (mul_pos hx.1 hy.1)
  have hs_sq : s ^ 2 = x * y := Real.sq_sqrt (le_of_lt (mul_pos hx.1 hy.1))
  have hs_lt1 : s < 1 := by
    have : x * y < 1 := by nlinarith [hx.1, hx.2, hy.1, hy.2]
    calc s = Real.sqrt (x * y) := rfl
      _ < Real.sqrt 1 := Real.sqrt_lt_sqrt (le_of_lt (mul_pos hx.1 hy.1)) this
      _ = 1 := Real.sqrt_one
  have hd_pos : 0 < 1 - (1 - x * y) * w := K_denom_pos hx hy hw
  -- Square 1: `(1 + s)^2 * w * (1 - w) ≤ 1 - (1 - x * y) * w`.
  have hsq1 : (1 + s) ^ 2 * (w * (1 - w)) ≤ 1 - (1 - x * y) * w := by
    have hdiff : (1 - (1 - x * y) * w) - (1 + s) ^ 2 * (w * (1 - w)) =
        (1 - (1 + s) * w) ^ 2 := by
      rw [← hs_sq]; ring
    linarith [sq_nonneg (1 - (1 + s) * w)]
  -- Square 2: `(1 - x) * (1 - y) ≤ (1 - s)^2`.
  have hsq2 : (1 - x) * (1 - y) ≤ (1 - s) ^ 2 := by
    have hsx : Real.sqrt x ^ 2 = x := Real.sq_sqrt (le_of_lt hx.1)
    have hsy : Real.sqrt y ^ 2 = y := Real.sq_sqrt (le_of_lt hy.1)
    have hsxy : Real.sqrt x * Real.sqrt y = s := by
      dsimp only [s]; rw [← Real.sqrt_mul (le_of_lt hx.1)]
    have hdiff : (1 - s) ^ 2 - (1 - x) * (1 - y) = (Real.sqrt x - Real.sqrt y) ^ 2 := by
      nlinarith [hsx, hsy, hsxy, hs_sq]
    linarith [sq_nonneg (Real.sqrt x - Real.sqrt y)]
  -- Square 3: `s * (1 - s) / (1 + s) ≤ (√2 - 1)^2`.
  have hsq3 : s * (1 - s) ≤ (Real.sqrt 2 - 1) ^ 2 * (1 + s) := by
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hdiff : (Real.sqrt 2 - 1) ^ 2 * (1 + s) - s * (1 - s) =
        (s - (Real.sqrt 2 - 1)) ^ 2 := by
      nlinarith [h2]
    linarith [sq_nonneg (s - (Real.sqrt 2 - 1))]
  have hstep1 : w * (1 - w) / (1 - (1 - x * y) * w) ≤ 1 / (1 + s) ^ 2 := by
    rw [div_le_div_iff₀ hd_pos (by positivity)]
    linarith [hsq1]
  have hstep2 : x * (1 - x) * y * (1 - y) ≤ s ^ 2 * (1 - s) ^ 2 := by
    have h1 : x * (1 - x) * y * (1 - y) = (x * y) * ((1 - x) * (1 - y)) := by ring
    rw [h1, ← hs_sq]
    exact mul_le_mul_of_nonneg_left hsq2 (sq_nonneg s)
  have hstep3 : s ^ 2 * (1 - s) ^ 2 / (1 + s) ^ 2 ≤ (Real.sqrt 2 - 1) ^ 4 := by
    rw [div_le_iff₀ (by positivity)]
    have hnn1 : 0 ≤ s * (1 - s) := by nlinarith [hs_pos, hs_lt1]
    have hsq3_sq : (s * (1 - s)) ^ 2 ≤ ((Real.sqrt 2 - 1) ^ 2 * (1 + s)) ^ 2 :=
      pow_le_pow_left₀ hnn1 hsq3 2
    nlinarith [hsq3_sq]
  have hnn_xy : 0 ≤ x * (1 - x) * y * (1 - y) := by
    have : 0 ≤ 1 - x := by linarith [hx.2]
    have : 0 ≤ 1 - y := by linarith [hy.2]
    have : 0 ≤ x := le_of_lt hx.1
    have : 0 ≤ y := le_of_lt hy.1
    positivity
  have hnn_w : 0 ≤ w * (1 - w) / (1 - (1 - x * y) * w) := by
    have : 0 ≤ 1 - w := by linarith [hw.2]
    have : 0 ≤ w := le_of_lt hw.1
    positivity
  calc x * (1 - x) * y * (1 - y) * w * (1 - w) / (1 - (1 - x * y) * w)
      = (x * (1 - x) * y * (1 - y)) * (w * (1 - w) / (1 - (1 - x * y) * w)) := by ring
    _ ≤ (s ^ 2 * (1 - s) ^ 2) * (1 / (1 + s) ^ 2) :=
        mul_le_mul hstep2 hstep1 hnn_w (by positivity)
    _ = s ^ 2 * (1 - s) ^ 2 / (1 + s) ^ 2 := by ring
    _ ≤ (Real.sqrt 2 - 1) ^ 4 := hstep3

private lemma sqrt2_sub_one_pow_four_lt : (Real.sqrt 2 - 1) ^ 4 < 1 / 33 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2_gt : (560 : ℝ) / 396 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hexp : (Real.sqrt 2 - 1) ^ 4 = 17 - 12 * Real.sqrt 2 := by nlinarith [h2]
  rw [hexp]
  linarith

private lemma beukersI_pos (n : ℕ) : 0 < beukersI n := by
  rw [beukers_triple_integral n]
  let g : ℝ → ℝ → ℝ → ℝ := fun x w y =>
    x ^ n * (1 - x) ^ n * y ^ n * (1 - y) ^ n * w ^ n * (1 - w) ^ n /
      (1 - (1 - x * y) * w) ^ (n + 1)
  have hcont_sub : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ w ∈ Ioo (0 : ℝ) 1,
      ContinuousOn (fun y => g x w y) (Icc (0 : ℝ) 1) := by
    intro x hx w hw
    refine ContinuousOn.div ?_ ?_ ?_
    · exact (((((continuousOn_const.mul continuousOn_const).mul
        (continuous_pow n).continuousOn).mul
        ((continuousOn_const.sub continuousOn_id).pow n)).mul continuousOn_const).mul
        continuousOn_const)
    · exact (continuousOn_const.sub
        ((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).mul
          continuousOn_const)).pow (n + 1)
    · intro y hy
      have h : 1 - (1 - x * y) * w = (1 - w) + x * y * w := by ring
      have hxyw : 0 ≤ x * y * w := mul_nonneg (mul_nonneg (le_of_lt hx.1) hy.1) (le_of_lt hw.1)
      exact pow_ne_zero (n + 1) (ne_of_gt (by linarith [hw.2, h, hxyw]))
  have hlower : ∀ x ∈ Icc (1 / 4 : ℝ) (3 / 4), ∀ w ∈ Icc (1 / 4 : ℝ) (3 / 4),
      ∀ y ∈ Icc (1 / 4 : ℝ) (3 / 4), ((1 / 256 : ℝ) ^ n) ≤ g x w y := by
    intro x hx w hw y hy
    dsimp only [g]
    have hd_pos : 0 < 1 - (1 - x * y) * w :=
      K_denom_pos ⟨by linarith [hx.1], by linarith [hx.2]⟩
        ⟨by linarith [hy.1], by linarith [hy.2]⟩ ⟨by linarith [hw.1], by linarith [hw.2]⟩
    have hd_le1 : 1 - (1 - x * y) * w ≤ 1 := by
      have hxy : x * y < 1 := by nlinarith [hx.1, hx.2, hy.1, hy.2]
      nlinarith [hw.1]
    have hpow_le1 : (1 - (1 - x * y) * w) ^ (n + 1) ≤ 1 :=
      pow_le_one₀ (le_of_lt hd_pos) hd_le1
    have hnum_ge : (1 / 256 : ℝ) ^ n ≤
        x ^ n * (1 - x) ^ n * y ^ n * (1 - y) ^ n * w ^ n * (1 - w) ^ n := by
      have hmul : x ^ n * (1 - x) ^ n * y ^ n * (1 - y) ^ n * w ^ n * (1 - w) ^ n =
          (x * (1 - x) * y * (1 - y) * w * (1 - w)) ^ n := by
        simp only [mul_pow]
      rw [hmul]
      refine pow_le_pow_left₀ (by norm_num) ?_ n
      have hx_p : (3 / 16 : ℝ) ≤ x * (1 - x) := by nlinarith [hx.1, hx.2]
      have hy_p : (3 / 16 : ℝ) ≤ y * (1 - y) := by nlinarith [hy.1, hy.2]
      have hw_p : (3 / 16 : ℝ) ≤ w * (1 - w) := by nlinarith [hw.1, hw.2]
      have h12 : (9 / 256 : ℝ) ≤ (x * (1 - x)) * (y * (1 - y)) := by nlinarith
      have h123 : (27 / 4096 : ℝ) ≤ ((x * (1 - x)) * (y * (1 - y))) * (w * (1 - w)) := by
        have hm := mul_le_mul h12 hw_p (by norm_num) (by linarith)
        linarith
      have : x * (1 - x) * y * (1 - y) * w * (1 - w) =
          ((x * (1 - x)) * (y * (1 - y))) * (w * (1 - w)) := by ring
      linarith
    rw [le_div_iff₀ (pow_pos hd_pos (n + 1))]
    calc (1 / 256 : ℝ) ^ n * (1 - (1 - x * y) * w) ^ (n + 1)
        ≤ (1 / 256 : ℝ) ^ n * 1 := mul_le_mul_of_nonneg_left hpow_le1 (by positivity)
      _ = (1 / 256 : ℝ) ^ n := mul_one _
      _ ≤ x ^ n * (1 - x) ^ n * y ^ n * (1 - y) ^ n * w ^ n * (1 - w) ^ n := hnum_ge
  have hg_nn : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ w ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) 1, 0 ≤ g x w y := by
    intro x hx w hw y hy
    dsimp only [g]
    have hd : 0 < 1 - (1 - x * y) * w := K_denom_pos hx hy hw
    have h1 : 0 ≤ 1 - x := by linarith [hx.2]
    have h2 : 0 ≤ 1 - y := by linarith [hy.2]
    have h3 : 0 ≤ 1 - w := by linarith [hw.2]
    have h4 : 0 ≤ x := le_of_lt hx.1
    have h5 : 0 ≤ y := le_of_lt hy.1
    have h6 : 0 ≤ w := le_of_lt hw.1
    positivity
  have hc_pos : (0 : ℝ) < (1 / 256 : ℝ) ^ n := by positivity
  -- Inner `y`-integral is `≥ (1/2) * (1/64)^n` on `[1/4, 3/4]^2`, and `≥ 0` everywhere on `(0,1)^2`.
  have hy_ge : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ w ∈ Ioo (0 : ℝ) 1,
      (if x ∈ Icc (1 / 4 : ℝ) (3 / 4) ∧ w ∈ Icc (1 / 4 : ℝ) (3 / 4) then
        (1 / 2 : ℝ) * (1 / 256 : ℝ) ^ n else 0) ≤ ∫ y, g x w y ∂μ₀ := by
    intro x hx w hw
    have hint_y : Integrable (fun y => g x w y) μ₀ :=
      (hcont_sub x hx w hw).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    split_ifs with hxw
    · have hsub : Icc (1 / 4 : ℝ) (3 / 4) ⊆ Ioo (0 : ℝ) 1 := fun t ht =>
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
      calc (1 / 2 : ℝ) * (1 / 256 : ℝ) ^ n
          = ∫ y in Icc (1 / 4 : ℝ) (3 / 4), (1 / 256 : ℝ) ^ n := by
            rw [setIntegral_const, Measure.real, Real.volume_Icc]
            norm_num
        _ ≤ ∫ y in Icc (1 / 4 : ℝ) (3 / 4), g x w y := by
            refine setIntegral_mono_on (integrableOn_const (by simp))
              ((hcont_sub x hx w hw).integrableOn_Icc.mono_set
                (hsub.trans Ioo_subset_Icc_self)) measurableSet_Icc ?_
            intro y hy; exact hlower x hxw.1 w hxw.2 y hy
        _ ≤ ∫ y in Ioo (0 : ℝ) 1, g x w y :=
            setIntegral_mono_set hint_y
              (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy; exact hg_nn x hx w hw y hy)
              (Eventually.of_forall hsub)
    · refine integral_nonneg_of_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      exact hg_nn x hx w hw y hy
  -- Dominate `g` by `K` for integrability on `(0, 1)^3`.
  have hg_le_K : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ w ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) 1,
      g x w y ≤ ((Real.sqrt 2 - 1) ^ 4) ^ n * K x y w := by
    intro x hx w hw y hy
    have hpt := pointwise_beukers_bound hx hy hw
    have hpt_nn : 0 ≤ x * (1 - x) * y * (1 - y) * w * (1 - w) / (1 - (1 - x * y) * w) := by
      have hd : 0 < 1 - (1 - x * y) * w := K_denom_pos hx hy hw
      have : 0 ≤ 1 - x := by linarith [hx.2]
      have : 0 ≤ 1 - y := by linarith [hy.2]
      have : 0 ≤ 1 - w := by linarith [hw.2]
      have : 0 ≤ x := le_of_lt hx.1
      have : 0 ≤ y := le_of_lt hy.1
      have : 0 ≤ w := le_of_lt hw.1
      positivity
    have hpow := pow_le_pow_left₀ hpt_nn hpt n
    have hrew : g x w y =
        (x * (1 - x) * y * (1 - y) * w * (1 - w) / (1 - (1 - x * y) * w)) ^ n * K x y w := by
      dsimp only [g, K]
      rw [div_pow, pow_succ, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
      simp only [mul_pow]
      ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_right hpow (le_of_lt (K_pos hx hy hw))
  have hg_int3 : Integrable (fun p : (ℝ × ℝ) × ℝ => g p.1.1 p.1.2 p.2)
      ((μ₀.prod μ₀).prod μ₀) := by
    have hK_xwy : Integrable (fun p : (ℝ × ℝ) × ℝ => K p.1.1 p.2 p.1.2)
        ((μ₀.prod μ₀).prod μ₀) := by
      have h1 : Integrable (fun p : (ℝ × ℝ) × ℝ => K p.2 p.1.1 p.1.2) ((μ₀.prod μ₀).prod μ₀) :=
        integrable_K_yzx
      have h2 : Integrable (fun p : (ℝ × ℝ) × ℝ => K p.2 p.1.2 p.1.1) ((μ₀.prod μ₀).prod μ₀) :=
        ((Measure.measurePreserving_swap (μ := μ₀) (ν := μ₀)).prod
          (MeasurePreserving.id μ₀)).integrable_comp_emb
          (MeasurableEquiv.prodComm.measurableEmbedding.prodMap MeasurableEmbedding.id) |>.mp h1
      have h3 : Integrable (fun p : ℝ × ℝ × ℝ => K p.2.2 p.2.1 p.1) (μ₀.prod (μ₀.prod μ₀)) :=
        ((measurePreserving_prodAssoc μ₀ μ₀ μ₀).integrable_comp_emb
          MeasurableEquiv.prodAssoc.measurableEmbedding).mp h2
      have h4 : Integrable (fun p : (ℝ × ℝ) × ℝ => K p.1.2 p.1.1 p.2) ((μ₀.prod μ₀).prod μ₀) :=
        integrable_K.congr (ae_of_all _ fun p => by simp only [K, mul_comm])
      -- Directly: `(x, w, y) ↦ K x y w = K y x w` is `integrable_K_yzx` with `p.1.1` and `p.2` swapped.
      have h5 : Integrable (fun p : ℝ × ℝ × ℝ => K p.1 p.2.2 p.2.1) (μ₀.prod (μ₀.prod μ₀)) := by
        have hK' : Integrable (fun p : ℝ × ℝ × ℝ => K p.1 p.2.1 p.2.2) (μ₀.prod (μ₀.prod μ₀)) :=
          ((measurePreserving_prodAssoc μ₀ μ₀ μ₀).integrable_comp_emb
            MeasurableEquiv.prodAssoc.measurableEmbedding).mp integrable_K
        exact ((MeasurePreserving.id μ₀).prod
          (Measure.measurePreserving_swap (μ := μ₀) (ν := μ₀))).integrable_comp_emb
          (MeasurableEmbedding.id.prodMap MeasurableEquiv.prodComm.measurableEmbedding) |>.mp hK'
      exact ((measurePreserving_prodAssoc μ₀ μ₀ μ₀).integrable_comp_emb
        MeasurableEquiv.prodAssoc.measurableEmbedding).mpr h5
    refine Integrable.mono' (hK_xwy.const_mul (((Real.sqrt 2 - 1) ^ 4) ^ n)) ?_ ?_
    · refine Measurable.aestronglyMeasurable ?_
      exact (((((((measurable_fst.comp measurable_fst).pow_const n).mul
        ((measurable_const.sub (measurable_fst.comp measurable_fst)).pow_const n)).mul
        (measurable_snd.pow_const n)).mul
        ((measurable_const.sub measurable_snd).pow_const n)).mul
        ((measurable_snd.comp measurable_fst).pow_const n)).mul
        ((measurable_const.sub (measurable_snd.comp measurable_fst)).pow_const n)).div
        ((measurable_const.sub ((measurable_const.sub
          ((measurable_fst.comp measurable_fst).mul measurable_snd)).mul
            (measurable_snd.comp measurable_fst))).pow_const (n + 1))
    · have hmem3 : ∀ᵐ p : (ℝ × ℝ) × ℝ ∂((μ₀.prod μ₀).prod μ₀),
          p ∈ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) ×ˢ Ioo (0 : ℝ) 1 := by
        rw [Measure.prod_restrict, Measure.prod_restrict]
        exact ae_restrict_mem ((measurableSet_Ioo.prod measurableSet_Ioo).prod measurableSet_Ioo)
      filter_upwards [hmem3] with p ⟨⟨hx, hw⟩, hy⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn p.1.1 hx p.1.2 hw p.2 hy)]
      exact hg_le_K p.1.1 hx p.1.2 hw p.2 hy
  have hint_xw : Integrable (fun p : ℝ × ℝ => ∫ y, g p.1 p.2 y ∂μ₀) (μ₀.prod μ₀) :=
    hg_int3.integral_prod_left
  let lo : ℝ × ℝ → ℝ :=
    (Icc (1 / 4 : ℝ) (3 / 4) ×ˢ Icc (1 / 4 : ℝ) (3 / 4)).indicator
      (fun _ => (1 / 2 : ℝ) * (1 / 256 : ℝ) ^ n)
  have hlo_int : Integrable lo (μ₀.prod μ₀) :=
    (integrable_const _).indicator (measurableSet_Icc.prod measurableSet_Icc)
  have hlo_le : lo ≤ᵐ[μ₀.prod μ₀] fun p : ℝ × ℝ => ∫ y, g p.1 p.2 y ∂μ₀ := by
    have hmem2 : ∀ᵐ p : ℝ × ℝ ∂(μ₀.prod μ₀), p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
      rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
    filter_upwards [hmem2] with p ⟨hx, hw⟩
    simpa only [lo, Set.indicator, mem_prod] using hy_ge p.1 hx p.2 hw
  have hlo_val : ∫ p : ℝ × ℝ, lo p ∂(μ₀.prod μ₀) =
      (1 / 8 : ℝ) * (1 / 256 : ℝ) ^ n := by
    dsimp only [lo]
    rw [integral_indicator (measurableSet_Icc.prod measurableSet_Icc), setIntegral_const,
      Measure.real, Measure.prod_restrict,
      Measure.restrict_apply (measurableSet_Icc.prod measurableSet_Icc)]
    have hinter : (Icc (1 / 4 : ℝ) (3 / 4) ×ˢ Icc (1 / 4 : ℝ) (3 / 4)) ∩
        (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) =
        Icc (1 / 4 : ℝ) (3 / 4) ×ˢ Icc (1 / 4 : ℝ) (3 / 4) := by
      refine Set.inter_eq_left.mpr fun p hp => ?_
      exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
        ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
    rw [hinter, Measure.prod_prod, Real.volume_Icc]
    norm_num
    ring
  have hpos_lo : (0 : ℝ) < (1 / 8 : ℝ) * (1 / 256 : ℝ) ^ n := by positivity
  rw [← integral_prod _ hint_xw]
  exact lt_of_lt_of_le hpos_lo (hlo_val ▸ integral_mono_ae hlo_int hint_xw hlo_le)

private lemma beukersI_le (n : ℕ) :
    beukersI n ≤ 2 * zeta3 * ((Real.sqrt 2 - 1) ^ 4) ^ n := by
  rw [beukers_triple_integral n]
  let g : ℝ → ℝ → ℝ → ℝ := fun x w y =>
    x ^ n * (1 - x) ^ n * y ^ n * (1 - y) ^ n * w ^ n * (1 - w) ^ n /
      (1 - (1 - x * y) * w) ^ (n + 1)
  have hK_xwy : Integrable (fun p : (ℝ × ℝ) × ℝ => K p.1.1 p.2 p.1.2)
      ((μ₀.prod μ₀).prod μ₀) := by
    have hK' : Integrable (fun p : ℝ × ℝ × ℝ => K p.1 p.2.1 p.2.2) (μ₀.prod (μ₀.prod μ₀)) :=
      ((measurePreserving_prodAssoc μ₀ μ₀ μ₀).integrable_comp_emb
        MeasurableEquiv.prodAssoc.measurableEmbedding).mp integrable_K
    have h5 : Integrable (fun p : ℝ × ℝ × ℝ => K p.1 p.2.2 p.2.1) (μ₀.prod (μ₀.prod μ₀)) :=
      ((MeasurePreserving.id μ₀).prod
        (Measure.measurePreserving_swap (μ := μ₀) (ν := μ₀))).integrable_comp_emb
        (MeasurableEmbedding.id.prodMap MeasurableEquiv.prodComm.measurableEmbedding) |>.mp hK'
    exact ((measurePreserving_prodAssoc μ₀ μ₀ μ₀).integrable_comp_emb
      MeasurableEquiv.prodAssoc.measurableEmbedding).mpr h5
  have hg_le : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ w ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) 1,
      g x w y ≤ ((Real.sqrt 2 - 1) ^ 4) ^ n * K x y w := by
    intro x hx w hw y hy
    have hpt := pointwise_beukers_bound hx hy hw
    have hpt_nn : 0 ≤ x * (1 - x) * y * (1 - y) * w * (1 - w) / (1 - (1 - x * y) * w) := by
      have hd : 0 < 1 - (1 - x * y) * w := K_denom_pos hx hy hw
      have : 0 ≤ 1 - x := by linarith [hx.2]
      have : 0 ≤ 1 - y := by linarith [hy.2]
      have : 0 ≤ 1 - w := by linarith [hw.2]
      have : 0 ≤ x := le_of_lt hx.1
      have : 0 ≤ y := le_of_lt hy.1
      have : 0 ≤ w := le_of_lt hw.1
      positivity
    have hpow := pow_le_pow_left₀ hpt_nn hpt n
    have hrew : g x w y =
        (x * (1 - x) * y * (1 - y) * w * (1 - w) / (1 - (1 - x * y) * w)) ^ n * K x y w := by
      dsimp only [g, K]
      rw [div_pow, pow_succ, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
      simp only [mul_pow]
      ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_right hpow (le_of_lt (K_pos hx hy hw))
  have hg_int : Integrable (fun p : (ℝ × ℝ) × ℝ => g p.1.1 p.1.2 p.2)
      ((μ₀.prod μ₀).prod μ₀) := by
    refine Integrable.mono' (hK_xwy.const_mul (((Real.sqrt 2 - 1) ^ 4) ^ n)) ?_ ?_
    · refine Measurable.aestronglyMeasurable ?_
      exact (((((((measurable_fst.comp measurable_fst).pow_const n).mul
        ((measurable_const.sub (measurable_fst.comp measurable_fst)).pow_const n)).mul
        (measurable_snd.pow_const n)).mul
        ((measurable_const.sub measurable_snd).pow_const n)).mul
        ((measurable_snd.comp measurable_fst).pow_const n)).mul
        ((measurable_const.sub (measurable_snd.comp measurable_fst)).pow_const n)).div
        ((measurable_const.sub ((measurable_const.sub
          ((measurable_fst.comp measurable_fst).mul measurable_snd)).mul
            (measurable_snd.comp measurable_fst))).pow_const (n + 1))
    · have hmem3 : ∀ᵐ p : (ℝ × ℝ) × ℝ ∂((μ₀.prod μ₀).prod μ₀),
          p ∈ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) ×ˢ Ioo (0 : ℝ) 1 := by
        rw [Measure.prod_restrict, Measure.prod_restrict]
        exact ae_restrict_mem ((measurableSet_Ioo.prod measurableSet_Ioo).prod measurableSet_Ioo)
      filter_upwards [hmem3] with p ⟨⟨hx, hw⟩, hy⟩
      have hnn : 0 ≤ g p.1.1 p.1.2 p.2 := by
        dsimp only [g]
        have hd : 0 < 1 - (1 - p.1.1 * p.2) * p.1.2 := K_denom_pos hx hy hw
        have : 0 ≤ 1 - p.1.1 := by linarith [hx.2]
        have : 0 ≤ 1 - p.2 := by linarith [hy.2]
        have : 0 ≤ 1 - p.1.2 := by linarith [hw.2]
        have : 0 ≤ p.1.1 := le_of_lt hx.1
        have : 0 ≤ p.2 := le_of_lt hy.1
        have : 0 ≤ p.1.2 := le_of_lt hw.1
        positivity
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      exact hg_le p.1.1 hx p.1.2 hw p.2 hy
  have hle_prod : ∫ p : (ℝ × ℝ) × ℝ, g p.1.1 p.1.2 p.2 ∂((μ₀.prod μ₀).prod μ₀) ≤
      ∫ p : (ℝ × ℝ) × ℝ, ((Real.sqrt 2 - 1) ^ 4) ^ n * K p.1.1 p.2 p.1.2
        ∂((μ₀.prod μ₀).prod μ₀) := by
    refine integral_mono_ae hg_int (hK_xwy.const_mul _) ?_
    have hmem3 : ∀ᵐ p : (ℝ × ℝ) × ℝ ∂((μ₀.prod μ₀).prod μ₀),
        p ∈ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) ×ˢ Ioo (0 : ℝ) 1 := by
      rw [Measure.prod_restrict, Measure.prod_restrict]
      exact ae_restrict_mem ((measurableSet_Ioo.prod measurableSet_Ioo).prod measurableSet_Ioo)
    filter_upwards [hmem3] with p ⟨⟨hx, hw⟩, hy⟩
    exact hg_le p.1.1 hx p.1.2 hw p.2 hy
  have h1 : ∫ x, ∫ w, ∫ y, g x w y ∂μ₀ ∂μ₀ ∂μ₀ =
      ∫ p : (ℝ × ℝ) × ℝ, g p.1.1 p.1.2 p.2 ∂((μ₀.prod μ₀).prod μ₀) := by
    rw [integral_prod _ hg_int, integral_prod _ hg_int.integral_prod_left]
  have h2 : ∫ p : (ℝ × ℝ) × ℝ, ((Real.sqrt 2 - 1) ^ 4) ^ n * K p.1.1 p.2 p.1.2
        ∂((μ₀.prod μ₀).prod μ₀) =
      ((Real.sqrt 2 - 1) ^ 4) ^ n * ∫ x, ∫ w, ∫ y, K x y w ∂μ₀ ∂μ₀ ∂μ₀ := by
    rw [integral_const_mul, integral_prod _ hK_xwy, integral_prod _ hK_xwy.integral_prod_left]
  have h3 : ∫ x, ∫ w, ∫ y, K x y w ∂μ₀ ∂μ₀ ∂μ₀ = 2 * zeta3 := by
    rw [← integral3_swap_23 integrable_K, integral_K_eq_two_zeta3]
  calc ∫ x, ∫ w, ∫ y, g x w y ∂μ₀ ∂μ₀ ∂μ₀
      = ∫ p : (ℝ × ℝ) × ℝ, g p.1.1 p.1.2 p.2 ∂((μ₀.prod μ₀).prod μ₀) := h1
    _ ≤ ∫ p : (ℝ × ℝ) × ℝ, ((Real.sqrt 2 - 1) ^ 4) ^ n * K p.1.1 p.2 p.1.2
          ∂((μ₀.prod μ₀).prod μ₀) := hle_prod
    _ = ((Real.sqrt 2 - 1) ^ 4) ^ n * (2 * zeta3) := by rw [h2, h3]
    _ = 2 * zeta3 * ((Real.sqrt 2 - 1) ^ 4) ^ n := by ring

/-! ### Part 6: Chebyshev's 30-identity and `lcmUpto N ^ 3 ≤ (32.5)^N` -/

private lemma sum_psi_div_eq_log_factorial (N : ℕ) :
    ∑ m ∈ Finset.Icc 1 N, Chebyshev.psi ((N / m : ℕ) : ℝ) = Real.log (N.factorial : ℝ) := by
  have hfac : Real.log (N.factorial : ℝ) = ∑ k ∈ Finset.Icc 1 N, Real.log (k : ℝ) := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity)
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)),
        ih, Finset.sum_Icc_succ_top (by omega)]
      ring
  rw [hfac]
  simp_rw [← ArithmeticFunction.vonMangoldt_sum]
  -- Swap the double sum over `(k, d)` with `d ∣ k` and `(m, d)` with `m * d ≤ N`.
  have hpsi_eq : ∀ m : ℕ, Chebyshev.psi ((N / m : ℕ) : ℝ) =
      ∑ d ∈ Finset.Icc 1 (N / m), ArithmeticFunction.vonMangoldt d := by
    intro m
    rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
    have hIcc : Finset.Icc 0 (N / m) = insert 0 (Finset.Icc 1 (N / m)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Nat.zero_le, true_and]
      rcases x with _ | x <;> simp
    rw [hIcc, Finset.sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]
  simp_rw [hpsi_eq]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ => ⟨p.1 * p.2, p.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨m, d⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
    rcases hp with ⟨⟨hm1, _⟩, ⟨hd1, hdle⟩⟩
    have hprod_le : m * d ≤ N := by
      have := Nat.mul_le_mul_left m hdle
      exact le_trans this (Nat.mul_div_le N m)
    have hprod_pos : 1 ≤ m * d := Nat.succ_le_of_lt (Nat.mul_pos (by omega) (by omega))
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
    exact ⟨⟨hprod_pos, hprod_le⟩, ⟨dvd_mul_left d m, by omega⟩⟩
  · rintro ⟨m₁, d₁⟩ hp₁ ⟨m₂, d₂⟩ _ heq
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hp₁
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    rcases heq with ⟨hmul, rfl⟩
    have hd_pos : 0 < d₁ := by omega
    exact Sigma.ext (Nat.eq_of_mul_eq_mul_right hd_pos hmul) HEq.rfl
  · rintro ⟨k, d⟩ hk
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hk
    rcases hk with ⟨⟨hk1, hkN⟩, ⟨hdvd, _⟩⟩
    have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd (by omega)
    have hm1 : 1 ≤ k / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hd1
    have hmN : k / d ≤ N := le_trans (Nat.div_le_self k d) hkN
    have hdle : d ≤ N / (k / d) := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      rw [mul_comm, Nat.div_mul_cancel hdvd]
      exact hkN
    refine ⟨⟨k / d, d⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_Icc]
      exact ⟨⟨hm1, hmN⟩, ⟨hd1, hdle⟩⟩
    · simp only [Sigma.mk.inj_iff, heq_eq_eq, and_true]
      exact Nat.div_mul_cancel hdvd
  · intro _ _; rfl

private lemma sum_psi_div_mul_eq_log_factorial_div (N d : ℕ) (hd : 1 ≤ d) :
    ∑ r ∈ (Finset.Icc 1 N).filter (fun r => d ∣ r), Chebyshev.psi ((N / r : ℕ) : ℝ) =
      Real.log ((N / d).factorial : ℝ) := by
  rw [← sum_psi_div_eq_log_factorial (N / d)]
  refine Finset.sum_bij (fun r _ => r / d) ?_ ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_Icc] at hr
    rcases hr with ⟨⟨hr1, hrN⟩, hdvd⟩
    simp only [Finset.mem_Icc]
    exact ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (by omega), Nat.div_le_div_right hrN⟩
  · intro r₁ hr₁ r₂ hr₂ heq
    simp only [Finset.mem_filter] at hr₁ hr₂
    have h1 := Nat.mul_div_cancel' hr₁.2
    have h2 := Nat.mul_div_cancel' hr₂.2
    rw [← h1, ← h2, heq]
  · intro m hm
    simp only [Finset.mem_Icc] at hm
    refine ⟨d * m, ?_, Nat.mul_div_cancel_left m (by omega)⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨Nat.succ_le_of_lt (Nat.mul_pos (by omega) (by omega)), ?_⟩, dvd_mul_right d m⟩
    exact le_trans (Nat.mul_le_mul_left d hm.2) (Nat.mul_div_le N d)
  · intro r hr
    simp only [Finset.mem_filter] at hr
    rw [Nat.div_div_eq_div_mul, Nat.mul_div_cancel' hr.2]

private lemma chebyshev_30_identity (N : ℕ) :
    Chebyshev.psi (N : ℝ) - Chebyshev.psi ((N / 6 : ℕ) : ℝ) ≤
      Real.log (N.factorial : ℝ) - Real.log ((N / 2).factorial : ℝ) -
        Real.log ((N / 3).factorial : ℝ) - Real.log ((N / 5).factorial : ℝ) +
        Real.log ((N / 30).factorial : ℝ) := by
  let f : ℕ → ℝ := fun r => Chebyshev.psi ((N / r : ℕ) : ℝ)
  have hf_anti : ∀ {r₁ r₂ : ℕ}, 1 ≤ r₁ → r₁ ≤ r₂ → f r₂ ≤ f r₁ := by
    intro r₁ r₂ h1 hle
    dsimp only [f]
    exact Chebyshev.psi_mono (Nat.cast_le.mpr (Nat.div_le_div_left hle (by omega)))
  have hf_zero : ∀ r, N < r → f r = 0 := by
    intro r hr
    dsimp only [f]
    rw [Nat.div_eq_of_lt hr, Nat.cast_zero, Chebyshev.psi_zero]
  let a : ℕ → ℝ := fun r =>
    (1 : ℝ) - (if 2 ∣ r then 1 else 0) - (if 3 ∣ r then 1 else 0) -
      (if 5 ∣ r then 1 else 0) + (if 30 ∣ r then 1 else 0)
  have hsum_N : ∑ r ∈ Finset.Icc 1 N, a r * f r =
      Real.log (N.factorial : ℝ) - Real.log ((N / 2).factorial : ℝ) -
        Real.log ((N / 3).factorial : ℝ) - Real.log ((N / 5).factorial : ℝ) +
        Real.log ((N / 30).factorial : ℝ) := by
    have hsplit : ∀ r, a r * f r =
        f r - (if 2 ∣ r then f r else 0) - (if 3 ∣ r then f r else 0) -
          (if 5 ∣ r then f r else 0) + (if 30 ∣ r then f r else 0) := by
      intro r; dsimp only [a]; split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_filter]
    rw [sum_psi_div_eq_log_factorial N,
      sum_psi_div_mul_eq_log_factorial_div N 2 (by norm_num),
      sum_psi_div_mul_eq_log_factorial_div N 3 (by norm_num),
      sum_psi_div_mul_eq_log_factorial_div N 5 (by norm_num),
      sum_psi_div_mul_eq_log_factorial_div N 30 (by norm_num)]
  set K := N / 30 + 1
  have hNK : N ≤ 30 * K := by omega
  have hpad : ∑ r ∈ Finset.Icc 1 (30 * K), a r * f r = ∑ r ∈ Finset.Icc 1 N, a r * f r := by
    symm
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right hNK) ?_
    intro r hr hnot
    simp only [Finset.mem_Icc] at hr hnot
    rw [hf_zero r (by omega), mul_zero]
  -- Partition `Icc 1 (30 * K)` into `K` blocks of length 30.
  have hblock_sum : ∑ r ∈ Finset.Icc 1 (30 * K), a r * f r =
      ∑ j ∈ Finset.range K, ∑ s ∈ Finset.Icc 1 30, a (30 * j + s) * f (30 * j + s) := by
    rw [Finset.sum_sigma']
    symm
    refine Finset.sum_bij (fun p _ => 30 * p.1 + p.2) ?_ ?_ ?_ ?_
    · rintro ⟨j, s⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hp
      simp only [Finset.mem_Icc]
      omega
    · rintro ⟨j₁, s₁⟩ hp₁ ⟨j₂, s₂⟩ hp₂ heq
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hp₁ hp₂
      dsimp only at heq
      have hj : j₁ = j₂ := by omega
      have hs : s₁ = s₂ := by omega
      subst hj; subst hs; rfl
    · intro r hr
      simp only [Finset.mem_Icc] at hr
      refine ⟨⟨(r - 1) / 30, (r - 1) % 30 + 1⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc]
        omega
      · dsimp only; omega
    · intro _ _; rfl
  have ha_mod : ∀ j s : ℕ, a (30 * j + s) = a s := by
    intro j s
    dsimp only [a]
    have h2 : 2 ∣ (30 * j + s) ↔ 2 ∣ s := by omega
    have h3 : 3 ∣ (30 * j + s) ↔ 3 ∣ s := by omega
    have h5 : 5 ∣ (30 * j + s) ↔ 5 ∣ s := by omega
    have h30 : 30 ∣ (30 * j + s) ↔ 30 ∣ s := by omega
    simp only [h2, h3, h5, h30]
  have hinner : ∀ j : ℕ,
      ∑ s ∈ Finset.Icc 1 30, a (30 * j + s) * f (30 * j + s) =
        (f (30 * j + 1) - f (30 * j + 6)) +
        (f (30 * j + 7) - f (30 * j + 10)) +
        (f (30 * j + 11) - f (30 * j + 12)) +
        (f (30 * j + 13) - f (30 * j + 15)) +
        (f (30 * j + 17) - f (30 * j + 18)) +
        (f (30 * j + 19) - f (30 * j + 20)) +
        (f (30 * j + 23) - f (30 * j + 24)) +
        (f (30 * j + 29) - f (30 * j + 30)) := by
    intro j
    simp_rw [ha_mod j]
    have hIcc : Finset.Icc 1 30 =
        {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
         16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30} := by decide
    rw [hIcc]
    simp [a]
    ring
  have hblock_nonneg : ∀ j : ℕ,
      0 ≤ ∑ s ∈ Finset.Icc 1 30, a (30 * j + s) * f (30 * j + s) := by
    intro j
    rw [hinner j]
    have h1 := hf_anti (r₁ := 30 * j + 1) (r₂ := 30 * j + 6) (by omega) (by omega)
    have h2 := hf_anti (r₁ := 30 * j + 7) (r₂ := 30 * j + 10) (by omega) (by omega)
    have h3 := hf_anti (r₁ := 30 * j + 11) (r₂ := 30 * j + 12) (by omega) (by omega)
    have h4 := hf_anti (r₁ := 30 * j + 13) (r₂ := 30 * j + 15) (by omega) (by omega)
    have h5 := hf_anti (r₁ := 30 * j + 17) (r₂ := 30 * j + 18) (by omega) (by omega)
    have h6 := hf_anti (r₁ := 30 * j + 19) (r₂ := 30 * j + 20) (by omega) (by omega)
    have h7 := hf_anti (r₁ := 30 * j + 23) (r₂ := 30 * j + 24) (by omega) (by omega)
    have h8 := hf_anti (r₁ := 30 * j + 29) (r₂ := 30 * j + 30) (by omega) (by omega)
    linarith
  have hblock0 : f 1 - f 6 ≤ ∑ s ∈ Finset.Icc 1 30, a (30 * 0 + s) * f (30 * 0 + s) := by
    rw [hinner 0]
    simp only [mul_zero, zero_add]
    have h2 := hf_anti (r₁ := 7) (r₂ := 10) (by omega) (by omega)
    have h3 := hf_anti (r₁ := 11) (r₂ := 12) (by omega) (by omega)
    have h4 := hf_anti (r₁ := 13) (r₂ := 15) (by omega) (by omega)
    have h5 := hf_anti (r₁ := 17) (r₂ := 18) (by omega) (by omega)
    have h6 := hf_anti (r₁ := 19) (r₂ := 20) (by omega) (by omega)
    have h7 := hf_anti (r₁ := 23) (r₂ := 24) (by omega) (by omega)
    have h8 := hf_anti (r₁ := 29) (r₂ := 30) (by omega) (by omega)
    linarith
  have hKpos : 0 ∈ Finset.range K := Finset.mem_range.mpr (by omega)
  have htotal : f 1 - f 6 ≤ ∑ r ∈ Finset.Icc 1 (30 * K), a r * f r := by
    rw [hblock_sum]
    calc f 1 - f 6
        ≤ ∑ s ∈ Finset.Icc 1 30, a (30 * 0 + s) * f (30 * 0 + s) := hblock0
      _ ≤ ∑ j ∈ Finset.range K, ∑ s ∈ Finset.Icc 1 30, a (30 * j + s) * f (30 * j + s) :=
          Finset.single_le_sum (fun j _ => hblock_nonneg j) hKpos
  rw [hpad, hsum_N] at htotal
  simpa [f] using htotal

private lemma log_factorial_bounds (m : ℕ) (hm : 1 ≤ m) :
    (m : ℝ) * Real.log (m : ℝ) - (m : ℝ) + 1 ≤ Real.log (m.factorial : ℝ) ∧
      Real.log (m.factorial : ℝ) ≤ (m : ℝ) * Real.log (m : ℝ) - (m : ℝ) + 1 + Real.log (m : ℝ) := by
  have hstep : ∀ k : ℕ, 1 ≤ k →
      Real.log (k : ℝ) ≤ ((k + 1 : ℝ) * Real.log ((k : ℝ) + 1) - ((k : ℝ) + 1)) -
        ((k : ℝ) * Real.log (k : ℝ) - (k : ℝ)) ∧
      ((k + 1 : ℝ) * Real.log ((k : ℝ) + 1) - ((k : ℝ) + 1)) -
        ((k : ℝ) * Real.log (k : ℝ) - (k : ℝ)) ≤ Real.log ((k : ℝ) + 1) := by
    intro k hk
    have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    have h1 := Real.log_le_sub_one_of_pos (div_pos hk1 hk0)
    have h2 := Real.log_le_sub_one_of_pos (div_pos hk0 hk1)
    rw [Real.log_div (ne_of_gt hk1) (ne_of_gt hk0)] at h1
    rw [Real.log_div (ne_of_gt hk0) (ne_of_gt hk1)] at h2
    have h1' : (k : ℝ) * (Real.log ((k : ℝ) + 1) - Real.log (k : ℝ)) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left h1 (le_of_lt hk0)
      rw [mul_sub, mul_sub, mul_div_cancel₀ _ (ne_of_gt hk0), mul_one] at this
      linarith
    have h2' : ((k : ℝ) + 1) * (Real.log (k : ℝ) - Real.log ((k : ℝ) + 1)) ≤ -1 := by
      have := mul_le_mul_of_nonneg_left h2 (le_of_lt hk1)
      rw [mul_sub, mul_sub, mul_div_cancel₀ _ (ne_of_gt hk1), mul_one] at this
      linarith
    constructor <;> linarith
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hs := hstep k hk
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity)
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]
    push_cast
    constructor <;> linarith [ih.1, ih.2, hs.1, hs.2]

private lemma psi_le_chebyshev30 (N : ℕ) (hN : 30 ≤ N) :
    Chebyshev.psi (N : ℝ) ≤
      (Real.log 2 / 2 + Real.log 3 / 3 + Real.log 5 / 5 - Real.log 30 / 30 +
        Real.log 4 / 6) * (N : ℝ) + 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) +
        5 * Real.log (N : ℝ) + 2 := by
  have hN0 : (0 : ℝ) < (N : ℝ) := by positivity
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  have h30 := chebyshev_30_identity N
  -- Bound `f(N/d) - f(⌊N/d⌋)` for `d ∈ {2, 3, 5, 30}` using `f(t) = t log t - t`.
  have hfloor_diff : ∀ d : ℕ, 1 ≤ d → d ≤ 30 →
      ((N : ℝ) / (d : ℝ)) * Real.log ((N : ℝ) / (d : ℝ)) - (N : ℝ) / (d : ℝ) -
        (((N / d : ℕ) : ℝ) * Real.log ((N / d : ℕ) : ℝ) - ((N / d : ℕ) : ℝ)) ≤
        Real.log (N : ℝ) := by
    intro d hd1 hd30
    set m : ℕ := N / d
    have hm1 : 1 ≤ m := Nat.div_pos (by omega) (by omega)
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    have hx_ge : (m : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
      rw [le_div_iff₀ hd_pos]
      exact_mod_cast Nat.div_mul_le_self N d
    have hx_le : (N : ℝ) / (d : ℝ) ≤ (m : ℝ) + 1 := by
      rw [div_le_iff₀ hd_pos]
      have : N < (m + 1) * d := by
        have hlt : N < m * d + d := Nat.lt_div_mul_add (a := N) (b := d) (by omega)
        linarith
      exact_mod_cast le_of_lt this
    have hx_le_N : (N : ℝ) / (d : ℝ) ≤ (N : ℝ) :=
      div_le_self (le_of_lt hN0) (by exact_mod_cast hd1)
    have h1 := Real.log_le_sub_one_of_pos (div_pos (lt_of_lt_of_le hm_pos hx_ge) hm_pos)
    rw [Real.log_div (ne_of_gt (lt_of_lt_of_le hm_pos hx_ge)) (ne_of_gt hm_pos)] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt hm_pos)
    rw [mul_sub, mul_sub, mul_div_cancel₀ _ (ne_of_gt hm_pos), mul_one] at hmul
    have hlog_le : Real.log ((N : ℝ) / (d : ℝ)) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (lt_of_lt_of_le hm_pos hx_ge) hx_le_N
    have hlog_nn : 0 ≤ Real.log ((N : ℝ) / (d : ℝ)) :=
      Real.log_nonneg (le_trans (by exact_mod_cast hm1) hx_ge)
    have hdiff_le : ((N : ℝ) / (d : ℝ) - (m : ℝ)) * Real.log ((N : ℝ) / (d : ℝ)) ≤ Real.log (N : ℝ) := by
      calc ((N : ℝ) / (d : ℝ) - (m : ℝ)) * Real.log ((N : ℝ) / (d : ℝ))
          ≤ 1 * Real.log (N : ℝ) := mul_le_mul (by linarith [hx_le]) hlog_le hlog_nn zero_le_one
        _ = Real.log (N : ℝ) := one_mul _
    linarith [hmul, hdiff_le]
  have hfloor_le : ∀ d : ℕ, 1 ≤ d → d ≤ 30 →
      ((N / d : ℕ) : ℝ) * Real.log ((N / d : ℕ) : ℝ) - ((N / d : ℕ) : ℝ) ≤
        ((N : ℝ) / (d : ℝ)) * Real.log ((N : ℝ) / (d : ℝ)) - (N : ℝ) / (d : ℝ) := by
    intro d hd1 hd30
    set m : ℕ := N / d
    have hm1 : 1 ≤ m := Nat.div_pos (by omega) (by omega)
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    have hx_ge : (m : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
      rw [le_div_iff₀ hd_pos]
      exact_mod_cast Nat.div_mul_le_self N d
    have hx_pos : 0 < (N : ℝ) / (d : ℝ) := lt_of_lt_of_le hm_pos hx_ge
    have h2 := Real.log_le_sub_one_of_pos (div_pos hm_pos hx_pos)
    rw [Real.log_div (ne_of_gt hm_pos) (ne_of_gt hx_pos)] at h2
    have hmul := mul_le_mul_of_nonneg_left h2 (le_of_lt hx_pos)
    rw [mul_sub, mul_sub, mul_div_cancel₀ _ (ne_of_gt hx_pos), mul_one] at hmul
    have hlogm_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm1)
    nlinarith [hmul, hlogm_nn, hx_ge]
  have hbN := (log_factorial_bounds N (by omega)).2
  have hb2 := (log_factorial_bounds (N / 2) (by omega)).1
  have hb3 := (log_factorial_bounds (N / 3) (by omega)).1
  have hb5 := (log_factorial_bounds (N / 5) (by omega)).1
  have hb30 := (log_factorial_bounds (N / 30) (by omega)).2
  have hlog30 : Real.log ((N / 30 : ℕ) : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr (Nat.div_le_self N 30))
  have hd2 := hfloor_diff 2 (by norm_num) (by norm_num)
  have hd3 := hfloor_diff 3 (by norm_num) (by norm_num)
  have hd5 := hfloor_diff 5 (by norm_num) (by norm_num)
  have hl30 := hfloor_le 30 (by norm_num) (by norm_num)
  rw [Nat.cast_ofNat, Real.log_div (ne_of_gt hN0) (by norm_num)] at hd2
  rw [Nat.cast_ofNat, Real.log_div (ne_of_gt hN0) (by norm_num)] at hd3
  rw [Nat.cast_ofNat, Real.log_div (ne_of_gt hN0) (by norm_num)] at hd5
  rw [Nat.cast_ofNat, Real.log_div (ne_of_gt hN0) (by norm_num)] at hl30
  have hU_le : Chebyshev.psi (N : ℝ) - Chebyshev.psi ((N / 6 : ℕ) : ℝ) ≤
      (Real.log 2 / 2 + Real.log 3 / 3 + Real.log 5 / 5 - Real.log 30 / 30) * (N : ℝ) +
        5 * Real.log (N : ℝ) + 2 := by
    linarith [h30, hbN, hb2, hb3, hb5, hb30, hlog30, hd2, hd3, hd5, hl30]
  -- Apply Mathlib's `Chebyshev.psi_le` at `N / 6`.
  have hN6_ge1 : (1 : ℝ) ≤ ((N / 6 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ N / 6)
  have hN6_le : ((N / 6 : ℕ) : ℝ) ≤ (N : ℝ) / 6 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 6)]
    exact_mod_cast Nat.div_mul_le_self N 6
  have hpsi6 := Chebyshev.psi_le hN6_ge1
  have hN6_le_N : ((N / 6 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.div_le_self N 6)
  have hsqrt_le : Real.sqrt ((N / 6 : ℕ) : ℝ) ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt hN6_le_N
  have hlog6_le : Real.log ((N / 6 : ℕ) : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by linarith) hN6_le_N
  have hlog6_nn : 0 ≤ Real.log ((N / 6 : ℕ) : ℝ) := Real.log_nonneg hN6_ge1
  have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hpsi6' : Chebyshev.psi ((N / 6 : ℕ) : ℝ) ≤
      (Real.log 4 / 6) * (N : ℝ) + 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
    have h1 : Real.log 4 * ((N / 6 : ℕ) : ℝ) ≤ (Real.log 4 / 6) * (N : ℝ) := by
      have := mul_le_mul_of_nonneg_left hN6_le hlog4_nn
      linarith
    have h2 : Real.sqrt ((N / 6 : ℕ) : ℝ) * Real.log ((N / 6 : ℕ) : ℝ) ≤
        Real.sqrt (N : ℝ) * Real.log (N : ℝ) :=
      mul_le_mul hsqrt_le hlog6_le hlog6_nn (Real.sqrt_nonneg _)
    linarith [hpsi6, h1, h2]
  linarith [hU_le, hpsi6']

private lemma chebyshev30_const_lt_log32 :
    3 * (Real.log 2 / 2 + Real.log 3 / 3 + Real.log 5 / 5 - Real.log 30 / 30 +
      Real.log 4 / 6) < Real.log 32 := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  have h30 : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
  have h32 : Real.log 32 = 5 * Real.log 2 := by
    rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num, Real.log_pow]; norm_num
  rw [h4, h30, h32]
  -- Equivalent to `9 * log 3 + 5 * log 5 < 26 * log 2`, i.e. `3^9 * 5^5 < 2^26`.
  have hint : (3 : ℝ) ^ (9 : ℕ) * (5 : ℝ) ^ (5 : ℕ) < (2 : ℝ) ^ (26 : ℕ) := by norm_num
  have hlog := Real.log_lt_log (by positivity) hint
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

private lemma eventually_lcmUpto_cubed_le :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ((Nat.lcmUpto N : ℝ) ^ 3) ≤ (32.5 : ℝ) ^ N := by
  set c : ℝ := 3 * (Real.log 2 / 2 + Real.log 3 / 3 + Real.log 5 / 5 - Real.log 30 / 30 +
    Real.log 4 / 6)
  have hc_lt : c < Real.log 32.5 :=
    lt_trans chebyshev30_const_lt_log32 (Real.log_lt_log (by norm_num) (by norm_num))
  set δ : ℝ := Real.log 32.5 - c
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  obtain ⟨M, hM⟩ := exists_nat_gt ((100 / δ) ^ 4)
  refine ⟨max 30 M, fun N hN => ?_⟩
  have hN30 : 30 ≤ N := le_trans (le_max_left _ _) hN
  have hNM : M ≤ N := le_trans (le_max_right _ _) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hpsi := psi_le_chebyshev30 N hN30
  -- Bound `log N ≤ 4 * N^(1/4)` using `Real.log_le_rpow_div`.
  have hlog_rpow : Real.log (N : ℝ) ≤ 4 * (N : ℝ) ^ ((1 : ℝ) / 4) := by
    have := Real.log_le_rpow_div (le_of_lt hN_pos) (show (0 : ℝ) < 1 / 4 by norm_num)
    linarith
  have hsqrt_eq : Real.sqrt (N : ℝ) = (N : ℝ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow (N : ℝ)
  have hN_rpow14_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := Real.one_le_rpow hN_ge1 (by norm_num)
  have hN_rpow12_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := Real.one_le_rpow hN_ge1 (by norm_num)
  have hN_rpow34 : (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 4) = (N : ℝ) ^ ((3 : ℝ) / 4) := by
    rw [← Real.rpow_add hN_pos]; norm_num
  have h14_le_34 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ ((3 : ℝ) / 4) := by
    rw [← hN_rpow34]
    nlinarith [Real.rpow_nonneg (le_of_lt hN_pos) ((1 : ℝ) / 4)]
  have h1_le_34 : (1 : ℝ) ≤ (N : ℝ) ^ ((3 : ℝ) / 4) := Real.one_le_rpow hN_ge1 (by norm_num)
  have herr_le : 3 * (2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) + 5 * Real.log (N : ℝ) + 2) ≤
      100 * (N : ℝ) ^ ((3 : ℝ) / 4) := by
    have ht1 : Real.sqrt (N : ℝ) * Real.log (N : ℝ) ≤ 4 * (N : ℝ) ^ ((3 : ℝ) / 4) := by
      rw [hsqrt_eq, ← hN_rpow34]
      have := mul_le_mul_of_nonneg_left hlog_rpow (Real.rpow_nonneg (le_of_lt hN_pos) ((1 : ℝ) / 2))
      linarith
    have ht2 : Real.log (N : ℝ) ≤ 4 * (N : ℝ) ^ ((3 : ℝ) / 4) := by linarith [hlog_rpow, h14_le_34]
    linarith [ht1, ht2, h1_le_34]
  have h100_le : 100 * (N : ℝ) ^ ((3 : ℝ) / 4) ≤ δ * (N : ℝ) := by
    have hgt : (100 / δ) ^ 4 < (N : ℝ) := lt_of_lt_of_le hM (Nat.cast_le.mpr hNM)
    have hpow4 : 100 / δ ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by
      have h1 : ((100 / δ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) :=
        Real.rpow_le_rpow (by positivity) (le_of_lt hgt) (by norm_num)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h1
      norm_num at h1
      exact h1
    have h100 : 100 ≤ δ * (N : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [div_le_iff₀ hδ] at hpow4; linarith
    have hmul := mul_le_mul_of_nonneg_right h100 (Real.rpow_nonneg (le_of_lt hN_pos) ((3 : ℝ) / 4))
    have h34_14 : (N : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((3 : ℝ) / 4) = (N : ℝ) := by
      rw [← Real.rpow_add hN_pos]; norm_num
    nlinarith [hmul, h34_14]
  have h3psi : 3 * Chebyshev.psi (N : ℝ) ≤ (N : ℝ) * Real.log 32.5 := by
    have h3 : 3 * Chebyshev.psi (N : ℝ) ≤ c * (N : ℝ) +
        3 * (2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) + 5 * Real.log (N : ℝ) + 2) := by
      dsimp only [c]; linarith [hpsi]
    have hcd : c + δ = Real.log 32.5 := by dsimp only [δ]; ring
    nlinarith [h3, herr_le, h100_le, hcd]
  have hlcm_pos : (0 : ℝ) < (Nat.lcmUpto N : ℝ) :=
    Nat.cast_pos.mpr (Nat.lcmUpto_pos N)
  have hexp_eq : ((Nat.lcmUpto N : ℝ) ^ 3) = Real.exp (3 * Chebyshev.psi (N : ℝ)) := by
    rw [Chebyshev.psi_eq_log_lcmUpto,
      show (3 : ℝ) * Real.log (Nat.lcmUpto N : ℝ) =
        ((3 : ℕ) : ℝ) * Real.log (Nat.lcmUpto N : ℝ) by norm_num,
      ← Real.log_pow, Real.exp_log (pow_pos hlcm_pos 3)]
  have hexp_rhs : Real.exp ((N : ℝ) * Real.log 32.5) = (32.5 : ℝ) ^ N := by
    rw [← Real.log_pow, Real.exp_log (by positivity)]
  rw [hexp_eq, ← hexp_rhs]
  exact Real.exp_le_exp.mpr h3psi

/-! ### Part 7: Apéry's Theorem (`Irrational ζ(3)` and `RiemannZetaValues.irrational_three`) -/

private lemma irrational_zeta3 : Irrational zeta3 := by
  intro ⟨q, hq⟩
  -- Write `q = a / b` with `b > 0`.
  set a : ℤ := q.num
  set b : ℕ := q.den
  have hb_pos : 0 < b := q.pos
  have hb_cast_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb_pos
  have hzeta_rat : (b : ℝ) * zeta3 = (a : ℝ) := by
    rw [← hq, Rat.cast_def]
    dsimp only [a, b]
    field_simp [ne_of_gt hb_cast_pos]
  obtain ⟨N₀, hN₀⟩ := eventually_lcmUpto_cubed_le
  -- Choose `N ≥ N₀` so large that `2 * b * zeta3 * (32.5 / 33)^N < 1`.
  have hratio_lt1 : (32.5 : ℝ) / 33 < 1 := by norm_num
  have htend : Tendsto (fun N : ℕ => (2 * (b : ℝ) * zeta3) * ((32.5 : ℝ) / 33) ^ N)
      atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) hratio_lt1).const_mul
      (2 * (b : ℝ) * zeta3)
  have hev : ∀ᶠ N : ℕ in atTop,
      (2 * (b : ℝ) * zeta3) * ((32.5 : ℝ) / 33) ^ N < 1 :=
    (tendsto_order.mp htend).2 1 zero_lt_one
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₁, hN₁⟩ := hev
  set N := max N₀ N₁
  have hN_ge0 : N₀ ≤ N := le_max_left _ _
  have hN_ge1 : N₁ ≤ N := le_max_right _ _
  -- On one hand, `b * (lcmUpto N)^3 * I_N` is a positive integer, hence `≥ 1`.
  obtain ⟨A, B, hAB⟩ := beukers_linear_form N
  have hint_val : (b : ℝ) * (((Nat.lcmUpto N : ℝ) ^ 3) * beukersI N) =
      ((A * a + (b : ℤ) * B : ℤ) : ℝ) := by
    rw [hAB, mul_add, ← mul_assoc, mul_comm (b : ℝ) (A : ℝ), mul_assoc, hzeta_rat]
    push_cast
    ring
  have hpos_val : 0 < (b : ℝ) * (((Nat.lcmUpto N : ℝ) ^ 3) * beukersI N) := by
    have hlcm : (0 : ℝ) < (Nat.lcmUpto N : ℝ) ^ 3 :=
      pow_pos (Nat.cast_pos.mpr (Nat.lcmUpto_pos N)) 3
    exact mul_pos hb_cast_pos (mul_pos hlcm (beukersI_pos N))
  have hge1 : (1 : ℝ) ≤ (b : ℝ) * (((Nat.lcmUpto N : ℝ) ^ 3) * beukersI N) := by
    rw [hint_val] at hpos_val ⊢
    have hgt0 : (0 : ℤ) < A * a + (b : ℤ) * B := by exact_mod_cast hpos_val
    exact_mod_cast (Int.add_one_le_iff.mpr hgt0)
  -- On the other hand, `b * (lcmUpto N)^3 * I_N < 1`.
  have hlt1 : (b : ℝ) * (((Nat.lcmUpto N : ℝ) ^ 3) * beukersI N) < 1 := by
    have hlcm_le := hN₀ N hN_ge0
    have hI_le := beukersI_le N
    have hsq_nn : 0 ≤ (Real.sqrt 2 - 1) ^ 4 := by positivity
    have hpow_le : ((Real.sqrt 2 - 1) ^ 4) ^ N ≤ (1 / 33 : ℝ) ^ N :=
      pow_le_pow_left₀ hsq_nn (le_of_lt sqrt2_sub_one_pow_four_lt) N
    have hI_le' : beukersI N ≤ 2 * zeta3 * (1 / 33 : ℝ) ^ N :=
      le_trans hI_le (mul_le_mul_of_nonneg_left hpow_le (by linarith [zeta3_pos]))
    have hprod : ((Nat.lcmUpto N : ℝ) ^ 3) * beukersI N ≤
        (32.5 : ℝ) ^ N * (2 * zeta3 * (1 / 33 : ℝ) ^ N) :=
      mul_le_mul hlcm_le hI_le' (le_of_lt (beukersI_pos N)) (by positivity)
    have hmul : (b : ℝ) * (((Nat.lcmUpto N : ℝ) ^ 3) * beukersI N) ≤
        (2 * (b : ℝ) * zeta3) * ((32.5 : ℝ) / 33) ^ N := by
      calc (b : ℝ) * (((Nat.lcmUpto N : ℝ) ^ 3) * beukersI N)
          ≤ (b : ℝ) * ((32.5 : ℝ) ^ N * (2 * zeta3 * (1 / 33 : ℝ) ^ N)) :=
            mul_le_mul_of_nonneg_left hprod (le_of_lt hb_cast_pos)
        _ = (2 * (b : ℝ) * zeta3) * ((32.5 : ℝ) * (1 / 33)) ^ N := by rw [mul_pow]; ring
        _ = (2 * (b : ℝ) * zeta3) * ((32.5 : ℝ) / 33) ^ N := by ring
    exact lt_of_le_of_lt hmul (hN₁ N hN_ge1)
  linarith

/--
$\zeta(3)$ is irrational.

[Ap79] Apéry, R. (1979). _Irrationalité de ζ(2) et ζ(3)_. Astérisque. 61: 11–13.
-/
theorem irrational_three : ∃ x, Irrational x ∧ riemannZeta 3 = x :=
  ⟨zeta3, irrational_zeta3, riemannZeta_three_eq_coe⟩

end RiemannZetaValues
