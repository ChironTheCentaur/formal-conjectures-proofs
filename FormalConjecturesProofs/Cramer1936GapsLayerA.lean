/-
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

public import FormalConjecturesProofs.Erdos5WestzynthiusFC
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# Cramér (1936) prime gaps, Layer A: the short-interval variance seam

Write $p_n$ for `Nat.nth Nat.Prime n` and $g_n = p_{n+1} - p_n$ for `primeGap n`. The
definition `primeGap` is the verbatim copy of `FormalConjecturesForMathlib/NumberTheory/PrimeGap`
that `FormalConjecturesProofs.Erdos5WestzynthiusFC` already provides; it is reused here, not
redeclared. `RiemannHypothesis` is Mathlib's, which is the one upstream uses.

## The seam

`CramerShortIntervalVariance` is the short-interval mean-square bound for Chebyshev's
$\psi$ (`Chebyshev.psi`):
$$\int_X^{2X} \bigl(\psi(x + hx) - \psi(x) - hx\bigr)^2\,dx \le C\,h\,X^2 (\log X)^2
  \qquad (X \ge 4,\ 1/X \le h \le 1/2).$$
Under the Riemann hypothesis bounds of this shape are classical (Selberg [Se43]). In the form
$\int_1^Y (\psi(x + \delta x) - \psi(x) - \delta x)^2\,dx \ll \delta Y^2 \log^2(2/\delta)$ for
$0 < \delta \le 1$ (Saffari–Vaughan [SV77]) the seam follows with $Y = 2X$. Deriving the seam
from `RiemannHypothesis` is Layer B and is not done in this file.

## Layer A (proved here from the seam, no other hypothesis)

* `primeGap_isBigO_of_variance`: $g_n = O(\sqrt{p_n}\log p_n)$, the conclusion of upstream
  `CramerConjecture.cramer_conjecture.variants.conditional_rh`.
* `sum_primeGap_sq_isBigO_of_variance`: $\sum_{n<N} g_n^2 = O(N (\log N)^4)$, the conclusion of
  upstream `Erdos233.erdos_233.variants.upper_bound`.
* `cramer_conditional_rh_of_variance`, `erdos_233_upper_bound_of_variance`: the two upstream
  statements, verbatim, with the single extra hypothesis
  `RiemannHypothesis → CramerShortIntervalVariance`.

## Method

If the gap $(p_n, p_{n+1})$ has length $g \ge G$ and $x \in [p_n, p_n + g/2]$, then with
$h = G/(8X)$ the interval $(x, x + hx]$ holds no prime. So $\theta(x + hx) = \theta(x)$ and
$\psi(x + hx) - \psi(x)$ counts only prime powers $p^k$, $k \ge 2$. Through
`Chebyshev.psi_eq_theta_add_sum_theta'` this is at most
$2 (\log y)^2 ((y - x)/\sqrt{x} + 1)$ (`psi_sub_theta_sub_le`), which is $\le G/16$ once
$G \ge 64 (\log 4X)^2$. Hence the integrand is $\ge (G/16)^2$ on a set of measure $\ge g/2$,
and summing over gaps (`key_gap_sum`) gives
$G \sum_{g_n \ge G} g_n \le 320\,C\,X (\log 4X)^2$ for the gaps with $p_n \in [X, 2X)$.
With $X = p_n$ and $G = g_n$ this gives the first theorem. A layer-cake sum over $G$ and the
harmonic bound give $\sum g_n^2 \ll X (\log X)^3$ per dyadic block (`block_sq_sum`); the dyadic
blocks sum to $\ll p_N (\log p_N)^3$, and Chebyshev's lower bound for $\theta$ gives
$p_N \le 24 N \log N$.

*References:*
- [Cr36] H. Cramér (1936), Acta Arith. **2**, no. 1, 23–46.
- [Se43] A. Selberg (1943), Arch. Math. Naturvid. **47**, no. 6, 87–105.
- [SV77] B. Saffari and R. C. Vaughan (1977), Ann. Inst. Fourier (Grenoble) **27**, no. 2, 1–30.
-/

@[expose] public section

set_option autoImplicit false

open Filter Real Asymptotics MeasureTheory

namespace Cramer1936

/-! ### The seam -/

/-- **Short-interval variance seam for Chebyshev's `ψ`.** There is a constant `C` such that for
`X ≥ 4` and `1 / X ≤ h ≤ 1 / 2`,
`∫ x in X..2X, (ψ (x + h x) - ψ x - h x) ^ 2 ≤ C h X ^ 2 (log X) ^ 2`. -/
def CramerShortIntervalVariance : Prop :=
  ∃ C : ℝ, ∀ X : ℝ, 4 ≤ X → ∀ h : ℝ, 1 / X ≤ h → h ≤ 1 / 2 →
    ∫ x in X..(2 * X), (Chebyshev.psi (x + h * x) - Chebyshev.psi x - h * x) ^ 2 ≤
      C * h * X ^ 2 * (Real.log X) ^ 2

/-- The integrand of `CramerShortIntervalVariance`. -/
noncomputable def varIntegrand (h x : ℝ) : ℝ :=
  (Chebyshev.psi (x + h * x) - Chebyshev.psi x - h * x) ^ 2

/-- `CramerShortIntervalVariance` with a fixed constant `C`, stated with `varIntegrand`. -/
def VarianceBound (C : ℝ) : Prop :=
  ∀ X : ℝ, 4 ≤ X → ∀ h : ℝ, 1 / X ≤ h → h ≤ 1 / 2 →
    ∫ x in X..(2 * X), varIntegrand h x ≤ C * h * X ^ 2 * (Real.log X) ^ 2

lemma varIntegrand_nonneg (h x : ℝ) : 0 ≤ varIntegrand h x := sq_nonneg _

/-- The seam constant can be taken nonnegative. -/
lemma exists_varianceBound (hvar : CramerShortIntervalVariance) :
    ∃ C : ℝ, 0 ≤ C ∧ VarianceBound C := by
  obtain ⟨C, hC⟩ := hvar
  refine ⟨max C 0, le_max_right _ _, fun X hX h hh1 hh2 => ?_⟩
  have hX0 : 0 < X := by linarith
  have hh0 : 0 ≤ h := le_trans (by positivity) hh1
  refine (hC X hX h hh1 hh2).trans ?_
  have hnn : 0 ≤ h * X ^ 2 * Real.log X ^ 2 := by positivity
  calc C * h * X ^ 2 * Real.log X ^ 2 = C * (h * X ^ 2 * Real.log X ^ 2) := by ring
    _ ≤ max C 0 * (h * X ^ 2 * Real.log X ^ 2) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hnn
    _ = max C 0 * h * X ^ 2 * Real.log X ^ 2 := by ring

/-! ### Consecutive primes -/

lemma nth_prime_strictMono : StrictMono (Nat.nth Nat.Prime) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

lemma nth_prime_lt_succ (n : ℕ) : Nat.nth Nat.Prime n < Nat.nth Nat.Prime (n + 1) :=
  nth_prime_strictMono (Nat.lt_succ_self n)

lemma primeGap_cast (n : ℕ) :
    (primeGap n : ℝ) = (Nat.nth Nat.Prime (n + 1) : ℝ) - Nat.nth Nat.Prime n := by
  rw [primeGap, Nat.cast_sub (nth_prime_lt_succ n).le]

/-- The prime after `p_n` is at most any prime `q > p_n`. -/
lemma nth_prime_succ_le_of_lt {n q : ℕ} (hq : q.Prime) (h : Nat.nth Nat.Prime n < q) :
    Nat.nth Nat.Prime (n + 1) ≤ q := by
  have hq' : Nat.nth Nat.Prime (Nat.count Nat.Prime q) = q := Nat.nth_count hq
  have hlt : n < Nat.count Nat.Prime q := by
    rw [← hq'] at h
    exact nth_prime_strictMono.lt_iff_lt.1 h
  calc Nat.nth Nat.Prime (n + 1) ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime q) :=
        nth_prime_strictMono.monotone (Nat.succ_le_of_lt hlt)
    _ = q := hq'

/-- Bertrand's postulate in the form `p_{n+1} ≤ 2 p_n`. -/
lemma nth_prime_succ_le_two_mul (n : ℕ) :
    Nat.nth Nat.Prime (n + 1) ≤ 2 * Nat.nth Nat.Prime n := by
  obtain ⟨q, hq, hlt, hle⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (Nat.nth Nat.Prime n) (Nat.prime_nth_prime n).ne_zero
  exact (nth_prime_succ_le_of_lt hq hlt).trans hle

lemma primeGap_le_nth (n : ℕ) : primeGap n ≤ Nat.nth Nat.Prime n := by
  have := nth_prime_succ_le_two_mul n
  unfold primeGap
  omega

lemma sum_primeGap_Ico {a b : ℕ} (hab : a ≤ b) :
    ∑ m ∈ Finset.Ico a b, (primeGap m : ℝ) =
      (Nat.nth Nat.Prime b : ℝ) - Nat.nth Nat.Prime a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Ico_succ_top hab, ih, primeGap_cast]
    ring

/-- A finite set of indices with `p_m ∈ [X, 2X)` sits in an index range `[a, b)` with
`X ≤ p_a` and `p_b ≤ 4X`. -/
lemma exists_Ico_cover {X : ℝ} (S : Finset ℕ) (hne : S.Nonempty)
    (hS : ∀ m ∈ S, X ≤ Nat.nth Nat.Prime m ∧ (Nat.nth Nat.Prime m : ℝ) < 2 * X) :
    ∃ a b : ℕ, a ≤ b ∧ S ⊆ Finset.Ico a b ∧ X ≤ Nat.nth Nat.Prime a ∧
      (Nat.nth Nat.Prime b : ℝ) ≤ 4 * X := by
  refine ⟨S.min' hne, S.max' hne + 1, ?_, ?_, (hS _ (S.min'_mem hne)).1, ?_⟩
  · exact (S.min'_le _ (S.max'_mem hne)).trans (Nat.le_succ _)
  · intro m hm
    rw [Finset.mem_Ico]
    exact ⟨S.min'_le m hm, Nat.lt_succ_of_le (S.le_max' m hm)⟩
  · have h1 := (hS _ (S.max'_mem hne)).2
    have h2 : (Nat.nth Nat.Prime (S.max' hne + 1) : ℝ) ≤
        2 * (Nat.nth Nat.Prime (S.max' hne) : ℝ) := by
      exact_mod_cast nth_prime_succ_le_two_mul _
    linarith

/-! ### Prime powers in short intervals -/

/-- `θ` is constant on a stretch `[x, y]` inside a prime gap `[p_n, p_{n+1})`. -/
lemma theta_eq_of_no_prime {x y : ℝ} {n : ℕ} (hx0 : 0 ≤ x) (hxy : x ≤ y)
    (hx : (Nat.nth Nat.Prime n : ℝ) ≤ x) (hy : y < Nat.nth Nat.Prime (n + 1)) :
    Chebyshev.theta y = Chebyshev.theta x := by
  unfold Chebyshev.theta
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext q
  simp only [Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨h0, hqy⟩, hq⟩
    refine ⟨⟨h0, ?_⟩, hq⟩
    by_contra hcon
    have h1 : Nat.nth Nat.Prime n < q := lt_of_le_of_lt (Nat.le_floor hx) (not_le.1 hcon)
    have h2 : q < Nat.nth Nat.Prime (n + 1) := by
      have : (q : ℝ) ≤ y := (Nat.cast_le.2 hqy).trans (Nat.floor_le (hx0.trans hxy))
      exact_mod_cast this.trans_lt hy
    exact absurd (nth_prime_succ_le_of_lt hq h1) (not_le.2 h2)
  · rintro ⟨⟨h0, hqx⟩, hq⟩
    exact ⟨⟨h0, hqx.trans (Nat.floor_mono hxy)⟩, hq⟩

/-- `θ b - θ a ≤ (b - a + 1) log b`. -/
lemma theta_sub_theta_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : 1 ≤ b) :
    Chebyshev.theta b - Chebyshev.theta a ≤ (b - a + 1) * Real.log b := by
  have hfl : ⌊a⌋₊ ≤ ⌊b⌋₊ := Nat.floor_mono hab
  rw [Chebyshev.theta, Chebyshev.theta, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_Ioc_consecutive _ (Nat.zero_le ⌊a⌋₊) hfl, add_sub_cancel_left]
  have hlogb : 0 ≤ Real.log b := Real.log_nonneg hb
  calc ∑ q ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, (if q.Prime then Real.log q else 0)
      ≤ ∑ _q ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, Real.log b := by
        refine Finset.sum_le_sum fun q hq => ?_
        rw [Finset.mem_Ioc] at hq
        split_ifs
        · have hq0 : (0 : ℝ) < q := Nat.cast_pos.2 (Nat.zero_lt_of_lt hq.1)
          exact Real.log_le_log hq0
            ((Nat.cast_le.2 hq.2).trans (Nat.floor_le (ha.trans hab)))
        · exact hlogb
    _ = ((⌊b⌋₊ - ⌊a⌋₊ : ℕ) : ℝ) * Real.log b := by
        rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
    _ ≤ (b - a + 1) * Real.log b := by
        refine mul_le_mul_of_nonneg_right ?_ hlogb
        rw [Nat.cast_sub hfl]
        have h1 := Nat.floor_le (ha.trans hab)
        have h2 := Nat.lt_floor_add_one a
        linarith

/-- `y ^ (1 / k) - x ^ (1 / k) ≤ (y - x) / √x` for `1 ≤ x ≤ y` and `k ≥ 2`. -/
lemma rpow_one_div_sub_le {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) {k : ℕ} (hk : 2 ≤ k) :
    y ^ ((1 : ℝ) / k) - x ^ ((1 : ℝ) / k) ≤ (y - x) / Real.sqrt x := by
  have hk0 : k ≠ 0 := by omega
  have hkpos : (0 : ℝ) < 1 / k := by
    have : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk0
    positivity
  set a := x ^ ((1 : ℝ) / k) with ha_def
  set b := y ^ ((1 : ℝ) / k) with hb_def
  have ha_pow : a ^ k = x := by
    rw [ha_def, one_div]
    exact Real.rpow_inv_natCast_pow (by linarith) hk0
  have hb_pow : b ^ k = y := by
    rw [hb_def, one_div]
    exact Real.rpow_inv_natCast_pow (by linarith) hk0
  have ha1 : 1 ≤ a := Real.one_le_rpow hx hkpos.le
  have hab : a ≤ b := Real.rpow_le_rpow (by linarith) hxy hkpos.le
  have ha0 : 0 ≤ a := by linarith
  have hgeom : (k : ℝ) * a ^ (k - 1) * (b - a) ≤ b ^ k - a ^ k := by
    rw [← geom_sum₂_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 hab)
    calc (k : ℝ) * a ^ (k - 1) = ∑ _i ∈ Finset.range k, a ^ (k - 1) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ i ∈ Finset.range k, b ^ i * a ^ (k - 1 - i) := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [Finset.mem_range] at hi
          calc a ^ (k - 1) = a ^ i * a ^ (k - 1 - i) := by
                rw [← pow_add]
                congr 1
                omega
            _ ≤ b ^ i * a ^ (k - 1 - i) := by gcongr
  have hsqrt : Real.sqrt x ≤ a ^ (k - 1) := by
    rw [← ha_pow, Real.sqrt_le_left (by positivity), ← pow_mul]
    exact pow_le_pow_right₀ ha1 (by omega)
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.2 (by linarith)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hapow0 : 0 ≤ a ^ (k - 1) := pow_nonneg ha0 _
  rw [le_div_iff₀ hsx]
  calc (b - a) * Real.sqrt x ≤ (b - a) * ((k : ℝ) * a ^ (k - 1)) := by
        refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 hab)
        nlinarith
    _ = (k : ℝ) * a ^ (k - 1) * (b - a) := by ring
    _ ≤ b ^ k - a ^ k := hgeom
    _ = y - x := by rw [ha_pow, hb_pow]

/-- **Prime powers in a short interval.** For `2 ≤ x ≤ y`, the prime powers `p ^ k`, `k ≥ 2`,
in `(x, y]` contribute at most `2 (log y) ^ 2 ((y - x) / √x + 1)` to `ψ y - ψ x`. -/
lemma psi_sub_theta_sub_le {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    (Chebyshev.psi y - Chebyshev.theta y) - (Chebyshev.psi x - Chebyshev.theta x) ≤
      2 * Real.log y ^ 2 * ((y - x) / Real.sqrt x + 1) := by
  have hy : 2 ≤ y := hx.trans hxy
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogy : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  set N := ⌊Real.log y / Real.log 2⌋₊ with hN_def
  have hN : ⌊Real.log x / Real.log 2⌋₊ ≤ N :=
    Nat.floor_mono (div_le_div_of_nonneg_right (Real.log_le_log (by linarith) hxy) hlog2.le)
  rw [Chebyshev.psi_eq_theta_add_sum_theta' (N := N) hy le_rfl,
    Chebyshev.psi_eq_theta_add_sum_theta' hx hN, add_sub_cancel_left, add_sub_cancel_left,
    ← Finset.sum_sub_distrib]
  have hq0 : 0 ≤ (y - x) / Real.sqrt x := div_nonneg (by linarith) (Real.sqrt_nonneg _)
  set B := ((y - x) / Real.sqrt x + 1) * Real.log y with hB_def
  have hB : 0 ≤ B := mul_nonneg (by linarith) hlogy
  have hterm : ∀ k ∈ Finset.Icc 2 N,
      Chebyshev.theta (y ^ ((1 : ℝ) / k)) - Chebyshev.theta (x ^ ((1 : ℝ) / k)) ≤ B := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hkpos : (0 : ℝ) ≤ 1 / k := by positivity
    have hxk : 1 ≤ x ^ ((1 : ℝ) / k) := Real.one_le_rpow (by linarith) hkpos
    have hxyk : x ^ ((1 : ℝ) / k) ≤ y ^ ((1 : ℝ) / k) :=
      Real.rpow_le_rpow (by linarith) hxy hkpos
    refine (theta_sub_theta_le (by linarith) hxyk (hxk.trans hxyk)).trans ?_
    have hlogk : Real.log (y ^ ((1 : ℝ) / k)) ≤ Real.log y := by
      rw [Real.log_rpow (by linarith)]
      have hk1 : (1 : ℝ) / k ≤ 1 := by
        rw [div_le_one (by exact_mod_cast (by omega : 0 < k))]
        exact_mod_cast (by omega : 1 ≤ k)
      nlinarith
    have hd := rpow_one_div_sub_le (by linarith) hxy hk.1
    have hlog0 : 0 ≤ Real.log (y ^ ((1 : ℝ) / k)) := Real.log_nonneg (hxk.trans hxyk)
    calc (y ^ ((1 : ℝ) / k) - x ^ ((1 : ℝ) / k) + 1) * Real.log (y ^ ((1 : ℝ) / k))
        ≤ ((y - x) / Real.sqrt x + 1) * Real.log (y ^ ((1 : ℝ) / k)) :=
          mul_le_mul_of_nonneg_right (by linarith) hlog0
      _ ≤ B := mul_le_mul_of_nonneg_left hlogk (by linarith)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
  have h1 : ((N + 1 - 2 : ℕ) : ℝ) ≤ N := by exact_mod_cast (by omega : N + 1 - 2 ≤ N)
  have h2 : (N : ℝ) ≤ Real.log y / Real.log 2 := Nat.floor_le (div_nonneg hlogy hlog2.le)
  have h3 : Real.log y / Real.log 2 ≤ 2 * Real.log y := by
    rw [div_le_iff₀ hlog2]
    have := Real.log_two_gt_d9
    nlinarith
  calc ((N + 1 - 2 : ℕ) : ℝ) * B ≤ (2 * Real.log y) * B :=
        mul_le_mul_of_nonneg_right (by linarith) hB
    _ = 2 * Real.log y ^ 2 * ((y - x) / Real.sqrt x + 1) := by rw [hB_def]; ring

/-! ### Integrability -/

lemma intervalIntegrable_varIntegrand {h a b : ℝ} (hh : 0 ≤ h) (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (varIntegrand h) volume a b := by
  have hψ : Measurable Chebyshev.psi := Chebyshev.psi_mono.measurable
  have hmeas : Measurable (varIntegrand h) := by
    unfold varIntegrand
    fun_prop
  rw [intervalIntegrable_iff, Set.uIoc_of_le hab]
  set M := Chebyshev.psi (b + h * b) + Chebyshev.psi b + h * b
  refine Measure.integrableOn_of_bounded (M := M ^ 2) measure_Ioc_lt_top.ne
    hmeas.aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => ?_
  have hx0 : 0 ≤ x := ha.trans hx.1.le
  have h1 : Chebyshev.psi (x + h * x) ≤ Chebyshev.psi (b + h * b) :=
    Chebyshev.psi_mono (by nlinarith [hx.2])
  have h2 : Chebyshev.psi x ≤ Chebyshev.psi b := Chebyshev.psi_mono hx.2
  have h3 : h * x ≤ h * b := mul_le_mul_of_nonneg_left hx.2 hh
  have h4 := Chebyshev.psi_nonneg (x + h * x)
  have h5 := Chebyshev.psi_nonneg x
  have h6 : 0 ≤ h * x := mul_nonneg hh hx0
  rw [Real.norm_eq_abs, abs_of_nonneg (varIntegrand_nonneg h x), varIntegrand]
  exact sq_le_sq' (by linarith) (by linarith)

/-! ### The key estimate -/

/-- **Key estimate.** Let `X` be large and `G ≥ 64 (log 4X) ^ 2`. For any set `S` of gaps
`(p_m, p_{m+1})` with `p_m ∈ [X, 2X)` and length `≥ G`,
`G ∑_{m ∈ S} g_m ≤ 320 C X (log 4X) ^ 2`. -/
theorem key_gap_sum {C : ℝ} (hC0 : 0 ≤ C) (hC : VarianceBound C) {X : ℝ} (hX4 : 4 ≤ X)
    (hXlog : 24 * Real.log (4 * X) ^ 2 ≤ Real.sqrt X) {G : ℝ}
    (hG : 64 * Real.log (4 * X) ^ 2 ≤ G) (S : Finset ℕ)
    (hS : ∀ m ∈ S, X ≤ Nat.nth Nat.Prime m ∧ (Nat.nth Nat.Prime m : ℝ) < 2 * X ∧
      G ≤ primeGap m) :
    G * ∑ m ∈ S, (primeGap m : ℝ) ≤ 320 * C * X * Real.log (4 * X) ^ 2 := by
  set L := Real.log (4 * X) with hL_def
  have hX0 : 0 < X := by linarith
  have hL1 : 1 ≤ L := by
    rw [hL_def, Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9
    linarith
  rcases S.eq_empty_or_nonempty with hSe | ⟨m₀, hm₀⟩
  · rw [hSe, Finset.sum_empty, mul_zero]
    positivity
  have hG8 : 8 ≤ G := by nlinarith
  have hG2X : G < 2 * X := by
    obtain ⟨_, h2, h3⟩ := hS m₀ hm₀
    have : (primeGap m₀ : ℝ) ≤ Nat.nth Nat.Prime m₀ := by exact_mod_cast primeGap_le_nth m₀
    linarith
  set h := G / (8 * X) with hh_def
  have hhX : h * X = G / 8 := by
    rw [hh_def]
    field_simp
  have hh0 : 0 ≤ h := by positivity
  have hh1 : 1 / X ≤ h := by
    rw [hh_def, div_le_div_iff₀ hX0 (by positivity)]
    nlinarith
  have hh1' : 1 / (2 * X) ≤ h :=
    (one_div_le_one_div_of_le hX0 (by linarith : X ≤ 2 * X)).trans hh1
  have hh2 : h ≤ 1 / 2 := by
    rw [hh_def, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  have hint : ∀ a b : ℝ, 0 ≤ a → a ≤ b → IntervalIntegrable (varIntegrand h) volume a b :=
    fun a b ha hab => intervalIntegrable_varIntegrand hh0 ha hab
  -- Upper bound from the seam on `[X, 2X]` and `[2X, 4X]`.
  have hlogX : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  have hlogXL : Real.log X ≤ L := Real.log_le_log hX0 (by linarith)
  have hlog2X : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
  have hlog2XL : Real.log (2 * X) ≤ L := Real.log_le_log (by positivity) (by linarith)
  have hupper : ∫ x in X..(4 * X), varIntegrand h x ≤ 5 * C * h * X ^ 2 * L ^ 2 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 2 * X)
      (hint X (2 * X) hX0.le (by linarith)) (hint (2 * X) (4 * X) (by linarith) (by linarith))]
    have hI1 := hC X hX4 h hh1 hh2
    have hI2 := hC (2 * X) (by linarith) h hh1' hh2
    rw [show 2 * (2 * X) = 4 * X by ring] at hI2
    have hCh : 0 ≤ C * h * X ^ 2 := by positivity
    have e1 : C * h * X ^ 2 * Real.log X ^ 2 ≤ C * h * X ^ 2 * L ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogX hlogXL 2) hCh
    have e2 : C * h * (2 * X) ^ 2 * Real.log (2 * X) ^ 2 ≤ 4 * (C * h * X ^ 2 * L ^ 2) := by
      have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog2X hlog2XL 2) hCh
      nlinarith
    linarith
  -- Lower bound on each gap window.
  have hlow : ∀ m ∈ S, (G / 16) ^ 2 * ((primeGap m : ℝ) / 2) ≤
      ∫ x in (Nat.nth Nat.Prime m : ℝ)..(Nat.nth Nat.Prime (m + 1) : ℝ), varIntegrand h x := by
    intro m hm
    obtain ⟨hpX, hp2X, hGg⟩ := hS m hm
    set P : ℝ := (Nat.nth Nat.Prime m : ℝ) with hP_def
    set g : ℝ := (primeGap m : ℝ) with hg_def
    have hP1 : (Nat.nth Nat.Prime (m + 1) : ℝ) = P + g := by
      rw [hg_def, primeGap_cast]
      ring
    have hgP : g ≤ P := by
      rw [hg_def, hP_def]
      exact_mod_cast primeGap_le_nth m
    have hg0 : 0 < g := by linarith
    rw [hP1]
    have hmono := intervalIntegral.integral_mono_interval (f := varIntegrand h) (μ := volume)
      (le_refl P) (by linarith : P ≤ P + g / 2) (by linarith : P + g / 2 ≤ P + g)
      (ae_of_all _ (varIntegrand_nonneg h)) (hint P (P + g) (by linarith) (by linarith))
    refine le_trans ?_ hmono
    have hconst : ∫ _x in P..(P + g / 2), (G / 16) ^ 2 = (G / 16) ^ 2 * (g / 2) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [← hconst]
    refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      (hint P (P + g / 2) (by linarith) (by linarith)) fun x hx => ?_
    obtain ⟨hx1, hx2⟩ := hx
    have hxX : X ≤ x := hpX.trans hx1
    have hx3X : x ≤ 3 * X := by linarith
    have hhx1 : G / 8 ≤ h * x := by
      rw [← hhX]
      exact mul_le_mul_of_nonneg_left hxX hh0
    have hhx2 : h * x ≤ 3 * G / 8 := by
      have e1 := mul_le_mul_of_nonneg_left hx3X hh0
      have e2 : h * (3 * X) = 3 * (G / 8) := by rw [← hhX]; ring
      linarith
    set y := x + h * x with hy_def
    have hxy : x ≤ y := by linarith
    have hyP : y < P + g := by linarith
    have hy4X : y ≤ 4 * X := by linarith
    have htheta : Chebyshev.theta y = Chebyshev.theta x :=
      theta_eq_of_no_prime (n := m) (by linarith) hxy hx1 (by rw [hP1]; exact hyP)
    have hloc := psi_sub_theta_sub_le (by linarith : (2 : ℝ) ≤ x) hxy
    have hlogy0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
    have hlogy : Real.log y ≤ L := Real.log_le_log (by linarith) hy4X
    have hlogy2 : Real.log y ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hlogy0 hlogy 2
    have hsX : Real.sqrt X ≤ Real.sqrt x := Real.sqrt_le_sqrt hxX
    have hsx : 0 < Real.sqrt x := Real.sqrt_pos.2 (by linarith)
    set q := (y - x) / Real.sqrt x with hq_def
    have hq0 : 0 ≤ q := div_nonneg (by linarith) (Real.sqrt_nonneg _)
    have hqx : q * Real.sqrt x = y - x := by
      rw [hq_def]
      field_simp
    have hqs : q * Real.sqrt X ≤ 3 * G / 8 := by
      have := mul_le_mul_of_nonneg_left hsX hq0
      linarith
    have hdiff : Chebyshev.psi y - Chebyshev.psi x ≤ G / 16 := by
      have e1 : 2 * Real.log y ^ 2 * (q + 1) ≤ 2 * L ^ 2 * (q + 1) := by
        have := mul_le_mul_of_nonneg_right hlogy2 (by linarith : (0 : ℝ) ≤ q + 1)
        linarith
      have e2 : 2 * L ^ 2 * q ≤ G / 32 := by
        have := mul_le_mul_of_nonneg_right hXlog hq0
        linarith
      have e3 : 2 * L ^ 2 ≤ G / 32 := by linarith
      linarith
    have hneg : G / 16 ≤ -(Chebyshev.psi y - Chebyshev.psi x - h * x) := by linarith
    have hsq := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ G / 16) hneg 2
    rw [neg_sq] at hsq
    exact hsq
  -- Tile `[p_a, p_b]` by consecutive gaps.
  obtain ⟨a, b, hab, hsub, hpa, hpb⟩ := exists_Ico_cover S ⟨m₀, hm₀⟩ fun m hm =>
    ⟨(hS m hm).1, (hS m hm).2.1⟩
  have hpab : (Nat.nth Nat.Prime a : ℝ) ≤ Nat.nth Nat.Prime b := by
    exact_mod_cast nth_prime_strictMono.monotone hab
  have htile : ∑ m ∈ S, (G / 16) ^ 2 * ((primeGap m : ℝ) / 2) ≤
      ∫ x in X..(4 * X), varIntegrand h x := by
    calc ∑ m ∈ S, (G / 16) ^ 2 * ((primeGap m : ℝ) / 2)
        ≤ ∑ m ∈ S, ∫ x in (Nat.nth Nat.Prime m : ℝ)..(Nat.nth Nat.Prime (m + 1) : ℝ),
            varIntegrand h x := Finset.sum_le_sum hlow
      _ ≤ ∑ m ∈ Finset.Ico a b,
            ∫ x in (Nat.nth Nat.Prime m : ℝ)..(Nat.nth Nat.Prime (m + 1) : ℝ),
              varIntegrand h x := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => ?_
          exact intervalIntegral.integral_nonneg (by exact_mod_cast (nth_prime_lt_succ m).le)
            fun x _ => varIntegrand_nonneg h x
      _ = ∫ x in (Nat.nth Nat.Prime a : ℝ)..(Nat.nth Nat.Prime b : ℝ), varIntegrand h x :=
          intervalIntegral.sum_integral_adjacent_intervals_Ico
            (a := fun k => (Nat.nth Nat.Prime k : ℝ)) hab fun k _ =>
              hint _ _ (Nat.cast_nonneg _) (by exact_mod_cast (nth_prime_lt_succ k).le)
      _ ≤ ∫ x in X..(4 * X), varIntegrand h x :=
          intervalIntegral.integral_mono_interval hpa hpab hpb
            (ae_of_all _ (varIntegrand_nonneg h)) (hint X (4 * X) hX0.le (by linarith))
  have hsum := htile.trans hupper
  rw [← Finset.mul_sum, ← Finset.sum_div] at hsum
  have hT0 : 0 ≤ ∑ m ∈ S, (primeGap m : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have e : 5 * C * h * X ^ 2 * L ^ 2 = 5 * C * (h * X) * X * L ^ 2 := by ring
  rw [e, hhX] at hsum
  have key : G * (G * ∑ m ∈ S, (primeGap m : ℝ)) ≤ G * (320 * C * X * L ^ 2) := by
    nlinarith
  exact le_of_mul_le_mul_left key (by linarith)

/-! ### Asymptotic helpers -/

lemma eventually_log_rpow_le {r s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, Real.log x ^ r ≤ ε * x ^ s := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop r hs).bound hε, eventually_ge_atTop 1]
    with x hx hx1
  have hxs : 0 ≤ x ^ s := Real.rpow_nonneg (by linarith) s
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hxs] at hx
  exact (le_abs_self _).trans hx

lemma eventually_log_sq_le_sqrt :
    ∀ᶠ X : ℝ in atTop, 24 * Real.log (4 * X) ^ 2 ≤ Real.sqrt X := by
  filter_upwards [eventually_log_rpow_le (r := 2) (s := 1 / 2) (ε := 1 / 96) (by norm_num)
    (by norm_num), eventually_ge_atTop 4] with X hX hX4
  rw [Real.rpow_two, ← Real.sqrt_eq_rpow] at hX
  have hlogX : Real.log 4 ≤ Real.log X := Real.log_le_log (by norm_num) hX4
  have h4 : Real.log (4 * X) ≤ 2 * Real.log X := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    linarith
  have h0 : 0 ≤ Real.log (4 * X) := Real.log_nonneg (by linarith)
  have : Real.log (4 * X) ^ 2 ≤ 4 * Real.log X ^ 2 := by nlinarith
  linarith

lemma tendsto_nth_prime : Tendsto (fun n : ℕ => (Nat.nth Nat.Prime n : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp nth_prime_strictMono.tendsto_atTop

/-! ### Theorem 1: `g_n = O(√p_n log p_n)` -/

/-- **Cramér's prime gap bound from the variance seam**: `g_n = O(√p_n log p_n)`. -/
theorem primeGap_isBigO_of_variance (hvar : CramerShortIntervalVariance) :
    (fun n : ℕ => (primeGap n : ℝ)) =O[Filter.atTop]
      (fun n : ℕ => Real.sqrt (Nat.nth Nat.Prime n) * Real.log (Nat.nth Nat.Prime n)) := by
  obtain ⟨C, hC0, hC⟩ := exists_varianceBound hvar
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.1 (eventually_log_sq_le_sqrt.and (eventually_ge_atTop 4))
  refine IsBigO.of_bound (max 512 (Real.sqrt (1280 * C))) ?_
  filter_upwards [tendsto_nth_prime.eventually_ge_atTop X₀] with n hn
  obtain ⟨hlog, hP4⟩ := hX₀ _ hn
  set P : ℝ := (Nat.nth Nat.Prime n : ℝ) with hP_def
  set g : ℝ := (primeGap n : ℝ) with hg_def
  have hg0 : 0 ≤ g := Nat.cast_nonneg _
  have hP0 : 0 < P := by linarith
  have hlogP1 : 1 ≤ Real.log P := by
    rw [Real.le_log_iff_exp_le hP0]
    have := Real.exp_one_lt_d9
    linarith
  have hRHS0 : 0 ≤ Real.sqrt P * Real.log P := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hg0, abs_of_nonneg hRHS0]
  have h4 : Real.log (4 * P) ≤ 2 * Real.log P := by
    rw [Real.log_mul (by norm_num) hP0.ne']
    have : Real.log 4 ≤ Real.log P := Real.log_le_log (by norm_num) hP4
    linarith
  have hlog4 : 0 ≤ Real.log (4 * P) := Real.log_nonneg (by linarith)
  have hsq4 : Real.log (4 * P) ^ 2 ≤ 4 * Real.log P ^ 2 := by nlinarith
  by_cases hcase : g < 64 * Real.log (4 * P) ^ 2
  · have hlogsqrt : Real.log P ≤ 2 * Real.sqrt P := by
      have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hP0)
      rw [Real.log_sqrt hP0.le] at h1
      linarith
    have hle : g ≤ 512 * (Real.sqrt P * Real.log P) := by nlinarith
    exact hle.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hRHS0)
  · have hG : 64 * Real.log (4 * P) ^ 2 ≤ g := not_lt.1 hcase
    have hkey := key_gap_sum hC0 hC hP4 hlog hG {n} (by
      intro m hm
      rw [Finset.mem_singleton] at hm
      rw [hm]
      exact ⟨le_rfl, by linarith, le_rfl⟩)
    rw [Finset.sum_singleton] at hkey
    have hsq : g ^ 2 ≤ (Real.sqrt (1280 * C) * (Real.sqrt P * Real.log P)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hP0.le]
      have : 0 ≤ 320 * C * P := by positivity
      nlinarith
    have hle : g ≤ Real.sqrt (1280 * C) * (Real.sqrt P * Real.log P) :=
      (pow_le_pow_iff_left₀ hg0 (by positivity) two_ne_zero).1 hsq
    exact hle.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hRHS0)

/-! ### Theorem 2: `∑_{n<N} g_n ^ 2 = O(N (log N) ^ 4)` -/

/-- **Dyadic block bound.** For large `X` and any set `S` of indices with `p_m ∈ [X, 2X)`,
`∑_{m ∈ S} g_m ^ 2 ≤ (192 + 320 C) X (log 4X) ^ 2 (1 + log 4X)`. -/
theorem block_sq_sum {C : ℝ} (hC0 : 0 ≤ C) (hC : VarianceBound C) {X : ℝ} (hX4 : 4 ≤ X)
    (hXlog : 24 * Real.log (4 * X) ^ 2 ≤ Real.sqrt X) (S : Finset ℕ)
    (hS : ∀ m ∈ S, X ≤ Nat.nth Nat.Prime m ∧ (Nat.nth Nat.Prime m : ℝ) < 2 * X) :
    ∑ m ∈ S, (primeGap m : ℝ) ^ 2 ≤
      (192 + 320 * C) * X * Real.log (4 * X) ^ 2 * (1 + Real.log (4 * X)) := by
  set L := Real.log (4 * X) with hL_def
  have hX0 : 0 < X := by linarith
  have hL1 : 1 ≤ L := by
    rw [hL_def, Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9
    linarith
  have htot : ∀ T ⊆ S, ∑ m ∈ T, (primeGap m : ℝ) ≤ 3 * X := by
    intro T hT
    rcases S.eq_empty_or_nonempty with hSe | hne
    · rw [hSe, Finset.subset_empty] at hT
      rw [hT, Finset.sum_empty]
      positivity
    obtain ⟨a, b, hab, hsub, hpa, hpb⟩ := exists_Ico_cover S hne hS
    calc ∑ m ∈ T, (primeGap m : ℝ) ≤ ∑ m ∈ Finset.Ico a b, (primeGap m : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (hT.trans hsub) fun _ _ _ => Nat.cast_nonneg _
      _ = (Nat.nth Nat.Prime b : ℝ) - Nat.nth Nat.Prime a := sum_primeGap_Ico hab
      _ ≤ 3 * X := by linarith
  set M := ⌊2 * X⌋₊ with hM_def
  have hgM : ∀ m ∈ S, primeGap m ≤ M := by
    intro m hm
    apply Nat.le_floor
    have h2 := (hS m hm).2
    have : (primeGap m : ℝ) ≤ Nat.nth Nat.Prime m := by exact_mod_cast primeGap_le_nth m
    linarith
  -- Layer cake: `g ^ 2 = ∑_{G = 1}^{g} g`.
  have hlayer : ∑ m ∈ S, (primeGap m : ℝ) ^ 2 =
      ∑ G ∈ Finset.Icc 1 M, ∑ m ∈ S.filter (fun m => G ≤ primeGap m), (primeGap m : ℝ) := by
    have h1 : ∀ m ∈ S, (primeGap m : ℝ) ^ 2 =
        ∑ _G ∈ Finset.Icc 1 (primeGap m), (primeGap m : ℝ) := by
      intro m _
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
      ring
    rw [Finset.sum_congr rfl h1]
    refine Finset.sum_comm' fun m G => ?_
    simp only [Finset.mem_Icc, Finset.mem_filter]
    constructor
    · rintro ⟨hm, h1G, hGg⟩
      exact ⟨⟨hm, hGg⟩, h1G, hGg.trans (hgM m hm)⟩
    · rintro ⟨⟨hm, hGg⟩, h1G, _⟩
      exact ⟨hm, h1G, hGg⟩
  have hA0 : 0 ≤ (192 + 320 * C) * X * L ^ 2 := by positivity
  have hlevel : ∀ G ∈ Finset.Icc 1 M,
      ∑ m ∈ S.filter (fun m => G ≤ primeGap m), (primeGap m : ℝ) ≤
        (192 + 320 * C) * X * L ^ 2 * (1 / (G : ℝ)) := by
    intro G hG
    rw [Finset.mem_Icc] at hG
    have hGpos : (0 : ℝ) < G := by exact_mod_cast hG.1
    rw [mul_one_div, le_div_iff₀ hGpos]
    have hT0 : 0 ≤ ∑ m ∈ S.filter (fun m => G ≤ primeGap m), (primeGap m : ℝ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    by_cases hcase : (G : ℝ) < 64 * L ^ 2
    · have hT := htot (S.filter (fun m => G ≤ primeGap m)) (Finset.filter_subset _ _)
      have hCX : 0 ≤ 320 * C * X * L ^ 2 := by positivity
      nlinarith
    · have hk := key_gap_sum hC0 hC hX4 hXlog (G := G) (not_lt.1 hcase)
        (S.filter (fun m => G ≤ primeGap m)) (by
          intro m hm
          rw [Finset.mem_filter] at hm
          exact ⟨(hS m hm.1).1, (hS m hm.1).2, by exact_mod_cast hm.2⟩)
      have : 0 ≤ 192 * X * L ^ 2 := by positivity
      nlinarith
  rw [hlayer]
  calc ∑ G ∈ Finset.Icc 1 M, ∑ m ∈ S.filter (fun m => G ≤ primeGap m), (primeGap m : ℝ)
      ≤ ∑ G ∈ Finset.Icc 1 M, (192 + 320 * C) * X * L ^ 2 * (1 / (G : ℝ)) :=
        Finset.sum_le_sum hlevel
    _ = (192 + 320 * C) * X * L ^ 2 * (harmonic M : ℝ) := by
        rw [← Finset.mul_sum, harmonic_eq_sum_Icc]
        push_cast
        simp only [one_div]
    _ ≤ (192 + 320 * C) * X * L ^ 2 * (1 + L) := by
        refine mul_le_mul_of_nonneg_left ((harmonic_le_one_add_log M).trans ?_) hA0
        rcases Nat.eq_zero_or_pos M with hM0 | hMpos
        · rw [hM0, Nat.cast_zero, Real.log_zero]
          linarith
        · have hM4 : (M : ℝ) ≤ 4 * X := by
            have := Nat.floor_le (by positivity : (0 : ℝ) ≤ 2 * X)
            linarith
          have := Real.log_le_log (by exact_mod_cast hMpos) hM4
          linarith

/-- `π (p_N) = N + 1`. -/
lemma primeCounting_nth (N : ℕ) : Nat.primeCounting (Nat.nth Nat.Prime N) = N + 1 := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_succ, ← Nat.primeCounting',
    Nat.primeCounting'_nth_eq]
  simp [Nat.prime_nth_prime N]

/-- **Chebyshev upper bound for the `N`-th prime**: eventually `p_N ≤ 24 N log N` and
`log (4 p_N) ≤ 4 log N`. -/
lemma eventually_nth_prime_le :
    ∀ᶠ N : ℕ in atTop, (Nat.nth Nat.Prime N : ℝ) ≤ 24 * N * Real.log N ∧
      Real.log (4 * Nat.nth Nat.Prime N) ≤ 4 * Real.log N := by
  have hev : ∀ᶠ x : ℝ in atTop, Real.log x ^ (1 : ℝ) ≤ 1 / 16 * x ^ (1 / 2 : ℝ) :=
    eventually_log_rpow_le (by norm_num) (by norm_num)
  filter_upwards [tendsto_nth_prime.eventually hev, tendsto_nth_prime.eventually_ge_atTop 23,
    eventually_ge_atTop 4] with N hlog h23 hN4
  set P : ℝ := (Nat.nth Nat.Prime N : ℝ) with hP_def
  rw [Real.rpow_one, ← Real.sqrt_eq_rpow] at hlog
  have hN4' : (4 : ℝ) ≤ N := by exact_mod_cast hN4
  have hP0 : 0 < P := by linarith
  have hθup : Chebyshev.theta P ≤ (N + 1) * Real.log P := by
    have := Chebyshev.theta_le_pi_mul_log' P
    rw [hP_def, Nat.floor_natCast, primeCounting_nth] at this
    push_cast at this
    exact this
  have hθlow := Chebyshev.theta_ge' (x := P) (by linarith)
  have hsP : Real.sqrt P ≤ P := by
    rw [Real.sqrt_le_left hP0.le]
    nlinarith
  have hsP0 : 0 < Real.sqrt P := Real.sqrt_pos.2 hP0
  have hlogP0 : 0 ≤ Real.log P := Real.log_nonneg (by linarith)
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have hlogP2 : Real.log (P + 2) ≤ Real.log 2 + Real.log P := by
    rw [← Real.log_mul two_ne_zero hP0.ne']
    exact Real.log_le_log (by linarith) (by linarith)
  have hsl : Real.sqrt P * Real.log P ≤ P / 16 := by
    have := mul_le_mul_of_nonneg_left hlog hsP0.le
    have hss := Real.mul_self_sqrt hP0.le
    nlinarith
  have hP4 : P / 4 ≤ (N + 1) * Real.log P := by nlinarith
  have hsqrtP : Real.sqrt P ≤ (N + 1) / 4 := by
    have hss := Real.mul_self_sqrt hP0.le
    have e1 : (N + 1) * Real.log P ≤ (N + 1) * (1 / 16 * Real.sqrt P) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    nlinarith
  have hPN : P ≤ (N : ℝ) ^ 2 := by
    have hss := Real.mul_self_sqrt hP0.le
    nlinarith
  have hlogPN : Real.log P ≤ 2 * Real.log N := by
    have := Real.log_le_log hP0 hPN
    rw [Real.log_pow] at this
    push_cast at this
    exact this
  have hlogN : Real.log 4 ≤ Real.log N := Real.log_le_log (by norm_num) hN4'
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  constructor
  · nlinarith
  · rw [Real.log_mul (by norm_num) hP0.ne']
    linarith

/-- **Dyadic assembly**: `∑_{n<N} g_n ^ 2 ≤ K₀ + A p_N (log 4p_N) ^ 2 (1 + log 4p_N)`. -/
theorem sum_sq_le_nth (hvar : CramerShortIntervalVariance) :
    ∃ K₀ A : ℝ, 0 ≤ A ∧ ∀ N : ℕ, ∑ n ∈ Finset.range N, (primeGap n : ℝ) ^ 2 ≤
      K₀ + A * (Nat.nth Nat.Prime N : ℝ) * Real.log (4 * Nat.nth Nat.Prime N) ^ 2 *
        (1 + Real.log (4 * Nat.nth Nat.Prime N)) := by
  obtain ⟨C, hC0, hC⟩ := exists_varianceBound hvar
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.1 (eventually_log_sq_le_sqrt.and (eventually_ge_atTop 4))
  obtain ⟨i₀, hi₀⟩ := pow_unbounded_of_one_lt X₀ (by norm_num : (1 : ℝ) < 2)
  set Y : ℕ := 2 ^ i₀ with hY_def
  refine ⟨∑ n ∈ Finset.range Y, (primeGap n : ℝ) ^ 2, 2 * (192 + 320 * C), by positivity,
    fun N => ?_⟩
  set P : ℕ := Nat.nth Nat.Prime N with hP_def
  set I : ℕ := Nat.log 2 P with hI_def
  have hP0 : P ≠ 0 := (Nat.prime_nth_prime N).ne_zero
  have hP2 : 2 ≤ P := (Nat.prime_nth_prime N).two_le
  set LP := Real.log (4 * (P : ℝ)) with hLP_def
  have hLP0 : 0 ≤ LP := Real.log_nonneg (by
    have : (2 : ℝ) ≤ P := by exact_mod_cast hP2
    linarith)
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range N)
    (fun n => Nat.nth Nat.Prime n < Y)]
  have hsmall : ∑ n ∈ (Finset.range N).filter (fun n => Nat.nth Nat.Prime n < Y),
      (primeGap n : ℝ) ^ 2 ≤ ∑ n ∈ Finset.range Y, (primeGap n : ℝ) ^ 2 := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => sq_nonneg _
    intro n hn
    rw [Finset.mem_filter] at hn
    rw [Finset.mem_range]
    have := Nat.add_two_le_nth_prime n
    omega
  set Φ : ℕ → ℝ := fun i =>
    (192 + 320 * C) * (2 : ℝ) ^ i * Real.log (4 * (2 : ℝ) ^ i) ^ 2 *
      (1 + Real.log (4 * (2 : ℝ) ^ i)) with hΦ_def
  have hlarge : ∑ n ∈ (Finset.range N).filter (fun n => ¬ Nat.nth Nat.Prime n < Y),
      (primeGap n : ℝ) ^ 2 ≤ ∑ i ∈ Finset.range (I + 1), Φ i := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun n => Nat.log 2 (Nat.nth Nat.Prime n))
      (t := Finset.range (I + 1))]
    · refine Finset.sum_le_sum fun i _ => ?_
      set B := ((Finset.range N).filter (fun n => ¬ Nat.nth Nat.Prime n < Y)).filter
        (fun n => Nat.log 2 (Nat.nth Nat.Prime n) = i) with hB_def
      have hmem : ∀ n ∈ B, (2 : ℝ) ^ i ≤ Nat.nth Nat.Prime n ∧
          (Nat.nth Nat.Prime n : ℝ) < 2 * (2 : ℝ) ^ i ∧ Y ≤ Nat.nth Nat.Prime n ∧
          Nat.nth Nat.Prime n < 2 ^ (i + 1) := by
        intro n hn
        rw [hB_def, Finset.mem_filter, Finset.mem_filter] at hn
        have hp0 : Nat.nth Nat.Prime n ≠ 0 := (Nat.prime_nth_prime n).ne_zero
        have e1 : 2 ^ i ≤ Nat.nth Nat.Prime n := by
          rw [← hn.2]
          exact Nat.pow_log_le_self 2 hp0
        have e2 : Nat.nth Nat.Prime n < 2 ^ (i + 1) := by
          rw [← hn.2]
          exact Nat.lt_pow_succ_log_self (by norm_num) _
        refine ⟨by exact_mod_cast e1, ?_, not_lt.1 hn.1.2, e2⟩
        rw [← pow_succ']
        exact_mod_cast e2
      rcases B.eq_empty_or_nonempty with hBe | ⟨n₁, hn₁⟩
      · rw [hBe, Finset.sum_empty]
        have : 0 ≤ Real.log (4 * (2 : ℝ) ^ i) :=
          Real.log_nonneg (by have := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := i); linarith)
        simp only [hΦ_def]
        positivity
      · obtain ⟨_, _, h3, h4⟩ := hmem n₁ hn₁
        have hii : i₀ ≤ i := by
          have h5 : 2 ^ i₀ < 2 ^ (i + 1) := by
            rw [hY_def] at h3
            exact lt_of_le_of_lt h3 h4
          have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 h5
          omega
        have hX : X₀ ≤ (2 : ℝ) ^ i :=
          hi₀.le.trans (pow_le_pow_right₀ (by norm_num) hii)
        obtain ⟨hlog, h4⟩ := hX₀ _ hX
        exact block_sq_sum hC0 hC h4 hlog B fun m hm => ⟨(hmem m hm).1, (hmem m hm).2.1⟩
    · intro n hn
      rw [Finset.mem_filter, Finset.mem_range] at hn
      rw [Finset.mem_range, Nat.lt_succ_iff]
      exact Nat.log_mono_right (nth_prime_strictMono hn.1).le
  have hgeom : ∑ i ∈ Finset.range (I + 1), Φ i ≤
      2 * (192 + 320 * C) * (P : ℝ) * LP ^ 2 * (1 + LP) := by
    have hterm : ∀ i ∈ Finset.range (I + 1),
        Φ i ≤ (192 + 320 * C) * LP ^ 2 * (1 + LP) * (2 : ℝ) ^ i := by
      intro i hi
      rw [Finset.mem_range, Nat.lt_succ_iff] at hi
      have h2i : (2 : ℝ) ^ i ≤ P := by
        have : 2 ^ i ≤ P := (Nat.pow_le_pow_right (by norm_num) hi).trans
          (Nat.pow_log_le_self 2 hP0)
        exact_mod_cast this
      have h1 : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
      have hl0 : 0 ≤ Real.log (4 * (2 : ℝ) ^ i) := Real.log_nonneg (by linarith)
      have hl : Real.log (4 * (2 : ℝ) ^ i) ≤ LP := Real.log_le_log (by positivity) (by linarith)
      have e1 : Real.log (4 * (2 : ℝ) ^ i) ^ 2 * (1 + Real.log (4 * (2 : ℝ) ^ i)) ≤
          LP ^ 2 * (1 + LP) :=
        mul_le_mul (pow_le_pow_left₀ hl0 hl 2) (by linarith) (by positivity) (by positivity)
      have e2 : 0 ≤ (192 + 320 * C) * (2 : ℝ) ^ i := by positivity
      have := mul_le_mul_of_nonneg_left e1 e2
      simp only [hΦ_def]
      nlinarith
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum, geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
    have hpow : (2 : ℝ) ^ I ≤ P := by exact_mod_cast Nat.pow_log_le_self 2 hP0
    have hc : 0 ≤ (192 + 320 * C) * LP ^ 2 * (1 + LP) := by positivity
    have : ((2 : ℝ) ^ (I + 1) - 1) / (2 - 1) ≤ 2 * P := by
      rw [pow_succ]
      norm_num
      linarith
    nlinarith
  have := hsmall.trans_eq rfl
  linarith [hlarge.trans hgeom]

/-- **Cramér's sum-of-squares bound from the variance seam**:
`∑_{n<N} g_n ^ 2 = O(N (log N) ^ 4)`. -/
theorem sum_primeGap_sq_isBigO_of_variance (hvar : CramerShortIntervalVariance) :
    (fun N => ((∑ n ∈ Finset.range N, (primeGap n) ^ 2) : ℝ)) =O[atTop]
      fun N => N * (log N) ^ 4 := by
  obtain ⟨K₀, A, hA, hbound⟩ := sum_sq_le_nth hvar
  refine IsBigO.of_bound (|K₀| + 1920 * A) ?_
  filter_upwards [eventually_nth_prime_le, eventually_ge_atTop 4] with N hN hN4
  obtain ⟨h1, h2⟩ := hN
  set P : ℝ := (Nat.nth Nat.Prime N : ℝ) with hP_def
  have hN4' : (4 : ℝ) ≤ N := by exact_mod_cast hN4
  have hlogN : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hP2 : (2 : ℝ) ≤ P := by
    rw [hP_def]
    exact_mod_cast (Nat.prime_nth_prime N).two_le
  have hL0 : 0 ≤ Real.log (4 * P) := Real.log_nonneg (by linarith)
  have hS0 : 0 ≤ ∑ n ∈ Finset.range N, (primeGap n : ℝ) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hR1 : 1 ≤ (N : ℝ) * Real.log N ^ 4 := by
    have : 1 ≤ Real.log N ^ 4 := one_le_pow₀ hlogN
    nlinarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hS0,
    abs_of_nonneg (by linarith : (0 : ℝ) ≤ (N : ℝ) * Real.log N ^ 4)]
  have e1 : Real.log (4 * P) ^ 2 * (1 + Real.log (4 * P)) ≤
      16 * Real.log N ^ 2 * (5 * Real.log N) := by
    have a1 : Real.log (4 * P) ^ 2 ≤ 16 * Real.log N ^ 2 := by nlinarith
    have a2 : 1 + Real.log (4 * P) ≤ 5 * Real.log N := by linarith
    exact mul_le_mul a1 a2 (by positivity) (by positivity)
  have e2 : A * P * (Real.log (4 * P) ^ 2 * (1 + Real.log (4 * P))) ≤
      A * (24 * N * Real.log N) * (16 * Real.log N ^ 2 * (5 * Real.log N)) :=
    mul_le_mul (mul_le_mul_of_nonneg_left h1 hA) e1 (by positivity) (by positivity)
  have e3 : K₀ ≤ |K₀| * ((N : ℝ) * Real.log N ^ 4) := by
    have := le_abs_self K₀
    have := abs_nonneg K₀
    nlinarith
  have hb := hbound N
  rw [← hP_def] at hb
  have e4 : A * (24 * N * Real.log N) * (16 * Real.log N ^ 2 * (5 * Real.log N)) =
      1920 * A * ((N : ℝ) * Real.log N ^ 4) := by ring
  linarith

/-! ### The upstream statements with the seam as the only extra hypothesis -/

/-- Upstream `CramerConjecture.cramer_conjecture.variants.conditional_rh`, verbatim, given the
Layer B seam `RiemannHypothesis → CramerShortIntervalVariance`. -/
theorem cramer_conditional_rh_of_variance
    (hseam : RiemannHypothesis → CramerShortIntervalVariance) (hRH : RiemannHypothesis) :
    (fun n : ℕ => (primeGap n : ℝ)) =O[Filter.atTop]
      (fun n : ℕ => Real.sqrt (Nat.nth Nat.Prime n) * Real.log (Nat.nth Nat.Prime n)) :=
  primeGap_isBigO_of_variance (hseam hRH)

/-- Upstream `Erdos233.erdos_233.variants.upper_bound`, verbatim, given the Layer B seam
`RiemannHypothesis → CramerShortIntervalVariance`. -/
theorem erdos_233_upper_bound_of_variance
    (hseam : RiemannHypothesis → CramerShortIntervalVariance) (h : RiemannHypothesis) :
    (fun N => ((∑ n ∈ Finset.range N, (primeGap n) ^ 2) : ℝ)) =O[atTop]
      fun N => N * (log N) ^ 4 :=
  sum_primeGap_sq_isBigO_of_variance (hseam h)

end Cramer1936
