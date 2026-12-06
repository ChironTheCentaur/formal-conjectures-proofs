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

public import Mathlib

/-!
# Erdős Problem 420: Divisors of Factorials

*References:*
- [erdosproblems.com/420](https://www.erdosproblems.com/420)
- [EGIP96] Erdős, P., Graham, S. W., Ivić, A., and Pomerance, C., *On the number of divisors
  of $n!$*. Analytic number theory, Vol. 1 (Allerton Park, IL, 1995), Progr. Math. 138, Birkhäuser
  Boston (1996), 337–355.

We prove both `Erdos420.erdos_420.variants.rankin_frequently_lt_two` and
`Erdos420.erdos_420.variants.log_frequently_lt_two` (Corollary 2 of [EGIP96]):
for infinitely many $n$,
$$F\!\left(m \mapsto \frac{\log m \cdot \log\log m \cdot \log\log\log\log m}{9 (\log\log\log m)^3}, n\right) < 2,$$
and consequently for every $c > 0$, $F(m \mapsto c \log m, n) < 2$ for infinitely many $n$.

The proof combines:
1. The exact prime-power factorization of $\tau((n+K)!) / \tau(n!)$ and splitting into
   small ($p \le \sqrt{2n}$), medium-large, and very large ($p > (n+K)/(10K)$) primes.
2. An elementary Selberg upper-bound sieve for primes in arithmetic progressions
   $A u + C$, averaged over $t \in [T, 2T)$ for $n = t \cdot x\# + r$.
3. Elementary Mertens first and second theorem bounds from Legendre's formula and Chebyshev's
   bounds, together with Rankin's smooth-number upper bound.
4. A three-stage Chinese Remainder Theorem covering of $\{1, \dots, K\}$ using primes
   $p \le x$ that makes $\sum_{j=1}^K \gcd(r + j, x\#)^{-1} = o(x / \log x)$.
-/

@[expose] public section

open Filter
open scoped ArithmeticFunction.sigma ArithmeticFunction.Moebius Nat.Prime

namespace Erdos420

/-! ### Section 1: Verbatim Definition `F` and Monotonicity -/

/--
`F f n` is
$$F(f,n)=\frac{\tau((n+\lfloor f(n)\rfloor)!)}{\tau(n!)},$$
where $\tau = \sigma_0$ counts divisors. We use the natural floor `⌊f n⌋₊`, which agrees with
$\lfloor f(n) \rfloor$ when $f(n) \geq 0$ and is $0$ when $f(n) < 0$.
-/
noncomputable def F (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  (σ 0 (n + ⌊f n⌋₊).factorial : ℝ) / (σ 0 n.factorial : ℝ)

private lemma sigma_zero_factorial_pos (n : ℕ) : (0 : ℝ) < (σ 0 n.factorial : ℝ) := by
  exact_mod_cast ArithmeticFunction.sigma_pos 0 _ (Nat.factorial_ne_zero n)

private lemma F_le_factorial_ratio {f : ℕ → ℝ} {n K : ℕ} (hK : ⌊f n⌋₊ ≤ K) :
    F f n ≤ (σ 0 (n + K).factorial : ℝ) / (σ 0 n.factorial : ℝ) := by
  unfold F
  gcongr
  simp only [ArithmeticFunction.sigma_zero_apply]
  exact_mod_cast Finset.card_le_card
    (Nat.divisors_subset_of_dvd (Nat.factorial_ne_zero _)
      (Nat.factorial_dvd_factorial (Nat.add_le_add_left hK n)))

private lemma F_mono_of_le {f g : ℕ → ℝ} {n : ℕ} (hfg : f n ≤ g n) :
    F f n ≤ F g n :=
  F_le_factorial_ratio (Nat.floor_mono hfg)

/-! ### Section 2: Divisor Ratio Exponential Bound and Prime Splitting -/

private lemma sigma_zero_eq_prod_primeFactors {m : ℕ} (hm : m ≠ 0) :
    (σ 0 m : ℝ) = ∏ p ∈ m.primeFactors, ((m.factorization p : ℝ) + 1) := by
  have hnat : σ 0 m = ∏ p ∈ m.primeFactors, (m.factorization p + 1) := by
    rw [ArithmeticFunction.isMultiplicative_sigma.multiplicative_factorization _ hm]
    rw [Finsupp.prod]
    exact Finset.prod_congr (Nat.support_factorization m) fun p hp ↦
      ArithmeticFunction.sigma_zero_apply_prime_pow (Nat.prime_of_mem_primeFactors hp)
  rw [hnat]
  push_cast
  rfl

private lemma div_le_factorization_factorial {p : ℕ} (hp : p.Prime) (n : ℕ) :
    n / p ≤ n.factorial.factorization p := by
  rw [Nat.factorization_factorial hp (Nat.lt_add_one (Nat.log p n))]
  by_cases hnp : n < p
  · rw [Nat.div_eq_of_lt hnp]
    exact Nat.zero_le _
  · push Not at hnp
    have hlog : 1 ≤ Nat.log p n := Nat.le_log_of_pow_le hp.one_lt (by simpa using hnp)
    have hmem : (1 : ℕ) ∈ Finset.Ico 1 (Nat.log p n + 1) :=
      Finset.mem_Ico.mpr ⟨le_rfl, Nat.lt_succ_of_le hlog⟩
    simpa only [pow_one] using
      Finset.single_le_sum (f := fun i ↦ n / p ^ i) (fun _ _ ↦ Nat.zero_le _) hmem

private lemma inv_factorization_factorial_add_one_le {p : ℕ} (hp : p.Prime) {n : ℕ} (hn : 1 ≤ n) :
    (1 : ℝ) / ((n.factorial.factorization p : ℝ) + 1) ≤ (p : ℝ) / (n : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hv : (n / p : ℕ) ≤ n.factorial.factorization p := div_le_factorization_factorial hp n
  have h1 : (n : ℝ) / (p : ℝ) < ((n / p : ℕ) : ℝ) + 1 := by
    have hmod : n < p * (n / p + 1) := by
      have := Nat.div_add_mod n p
      have := Nat.mod_lt n hp.pos
      nlinarith
    have hmod' : (n : ℝ) < (p : ℝ) * (((n / p : ℕ) : ℝ) + 1) := by exact_mod_cast hmod
    rwa [div_lt_iff₀' hp_pos]
  have h2 : (n : ℝ) / (p : ℝ) < (n.factorial.factorization p : ℝ) + 1 := by
    have hv' : ((n / p : ℕ) : ℝ) ≤ (n.factorial.factorization p : ℝ) := by exact_mod_cast hv
    linarith
  have hden_pos : (0 : ℝ) < (n.factorial.factorization p : ℝ) + 1 := by positivity
  rw [div_le_div_iff₀ hden_pos hn_pos, one_mul]
  have h3 : (n : ℝ) ≤ (p : ℝ) * ((n.factorial.factorization p : ℝ) + 1) := by
    exact le_of_lt ((div_lt_iff₀' hp_pos).mp h2)
  linarith

private lemma factorization_factorial_add (n K p : ℕ) :
    (n + K).factorial.factorization p =
      n.factorial.factorization p + ∑ j ∈ Finset.Icc 1 K, (n + j).factorization p := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show n + (K + 1) = (n + K) + 1 by omega, Nat.factorial_succ,
      Nat.factorization_mul (Nat.succ_ne_zero _) (Nat.factorial_ne_zero _),
      Finsupp.coe_add, Pi.add_apply, ih]
    rw [show Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
    rw [Finset.sum_insert (by simp)]
    have harg : (n + K).succ = n + (K + 1) := by omega
    rw [harg]
    ring

private lemma factorial_sigma_ratio_le_exp (n K : ℕ) :
    (σ 0 (n + K).factorial : ℝ) / (σ 0 n.factorial : ℝ) ≤
      Real.exp (∑ j ∈ Finset.Icc 1 K, ∑ p ∈ (n + j).primeFactors,
        ((n + j).factorization p : ℝ) / ((n.factorial.factorization p : ℝ) + 1)) := by
  have hfac1 : (n + K).factorial ≠ 0 := Nat.factorial_ne_zero _
  have hfac0 : n.factorial ≠ 0 := Nat.factorial_ne_zero _
  rw [sigma_zero_eq_prod_primeFactors hfac1, sigma_zero_eq_prod_primeFactors hfac0]
  have hsub : n.factorial.primeFactors ⊆ (n + K).factorial.primeFactors := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp ⊢
    exact ⟨hp.1, hp.2.1.trans (Nat.factorial_dvd_factorial (Nat.le_add_right n K)), hfac1⟩
  have hprod0 : ∏ p ∈ n.factorial.primeFactors, ((n.factorial.factorization p : ℝ) + 1) =
      ∏ p ∈ (n + K).factorial.primeFactors, ((n.factorial.factorization p : ℝ) + 1) := by
    refine Finset.prod_subset hsub fun p _ hpnot ↦ ?_
    have hzero : n.factorial.factorization p = 0 := by
      by_contra hne
      exact hpnot (Finsupp.mem_support_iff.mpr hne)
    simp [hzero]
  rw [hprod0, ← Finset.prod_div_distrib]
  have hterm : ∀ p ∈ (n + K).factorial.primeFactors,
      (((n + K).factorial.factorization p : ℝ) + 1) / ((n.factorial.factorization p : ℝ) + 1) ≤
        Real.exp ((∑ j ∈ Finset.Icc 1 K, ((n + j).factorization p : ℝ)) /
          ((n.factorial.factorization p : ℝ) + 1)) := by
    intro p _
    have hden : (0 : ℝ) < (n.factorial.factorization p : ℝ) + 1 := by positivity
    have hadd : ((n + K).factorial.factorization p : ℝ) + 1 =
        ((n.factorial.factorization p : ℝ) + 1) +
          ∑ j ∈ Finset.Icc 1 K, ((n + j).factorization p : ℝ) := by
      have := factorization_factorial_add n K p
      have hcast : ((n + K).factorial.factorization p : ℝ) =
          (n.factorial.factorization p : ℝ) +
            ∑ j ∈ Finset.Icc 1 K, ((n + j).factorization p : ℝ) := by
        exact_mod_cast this
      linarith
    rw [hadd, add_div, div_self hden.ne']
    simpa [add_comm] using Real.add_one_le_exp
      ((∑ j ∈ Finset.Icc 1 K, ((n + j).factorization p : ℝ)) /
        ((n.factorial.factorization p : ℝ) + 1))
  calc ∏ p ∈ (n + K).factorial.primeFactors,
        (((n + K).factorial.factorization p : ℝ) + 1) / ((n.factorial.factorization p : ℝ) + 1)
      ≤ ∏ p ∈ (n + K).factorial.primeFactors,
        Real.exp ((∑ j ∈ Finset.Icc 1 K, ((n + j).factorization p : ℝ)) /
          ((n.factorial.factorization p : ℝ) + 1)) := by
        gcongr with p hp
        exact hterm p hp
    _ = Real.exp (∑ p ∈ (n + K).factorial.primeFactors,
        (∑ j ∈ Finset.Icc 1 K, ((n + j).factorization p : ℝ)) /
          ((n.factorial.factorization p : ℝ) + 1)) := (Real.exp_sum _ _).symm
    _ = Real.exp (∑ j ∈ Finset.Icc 1 K, ∑ p ∈ (n + j).primeFactors,
        ((n + j).factorization p : ℝ) / ((n.factorial.factorization p : ℝ) + 1)) := by
        congr 1
        simp_rw [Finset.sum_div]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjK : j ≤ K := (Finset.mem_Icc.mp hj).2
        have hjpos : 0 < n + j := by
          have := (Finset.mem_Icc.mp hj).1
          omega
        have hsub_j : (n + j).primeFactors ⊆ (n + K).factorial.primeFactors := by
          intro p hp
          rw [Nat.mem_primeFactors] at hp ⊢
          have hle : n + j ≤ n + K := by omega
          exact ⟨hp.1, hp.2.1.trans (Nat.dvd_factorial hjpos hle), hfac1⟩
        refine (Finset.sum_subset hsub_j fun p _ hpnot ↦ ?_).symm
        have hzero : (n + j).factorization p = 0 := by
          by_contra hne
          exact hpnot (Finsupp.mem_support_iff.mpr hne)
        simp [hzero]

private lemma sum_factorization_le_two_mul_log {m : ℕ} (hm : 1 ≤ m) :
    ∑ p ∈ m.primeFactors, (m.factorization p : ℝ) ≤ 2 * Real.log (m : ℝ) := by
  have hm0 : m ≠ 0 := by omega
  have hpow : 2 ^ (∑ p ∈ m.primeFactors, m.factorization p) ≤ m := by
    calc 2 ^ (∑ p ∈ m.primeFactors, m.factorization p)
        = ∏ p ∈ m.primeFactors, 2 ^ (m.factorization p) := (Finset.prod_pow_eq_pow_sum _ _ _).symm
      _ ≤ ∏ p ∈ m.primeFactors, p ^ (m.factorization p) := by
          gcongr with p hp
          exact (Nat.prime_of_mem_primeFactors hp).two_le
      _ = m := by
          rw [← Nat.prod_factorization_eq_prod_primeFactors]
          exact Nat.prod_factorization_pow_eq_self hm0
  have hpowR : (2 : ℝ) ^ (∑ p ∈ m.primeFactors, m.factorization p) ≤ (m : ℝ) := by
    exact_mod_cast hpow
  have hlog : ((∑ p ∈ m.primeFactors, m.factorization p : ℕ) : ℝ) * Real.log 2 ≤
      Real.log (m : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hpowR
    rwa [Real.log_pow] at h1
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hsum_nonneg : (0 : ℝ) ≤ ∑ p ∈ m.primeFactors, (m.factorization p : ℝ) := by positivity
  have hcast : ((∑ p ∈ m.primeFactors, m.factorization p : ℕ) : ℝ) =
      ∑ p ∈ m.primeFactors, (m.factorization p : ℝ) := by push_cast; rfl
  rw [hcast] at hlog
  nlinarith

private lemma inner_prime_sum_bound {x t r K j : ℕ}
    (hK1 : 1 ≤ K) (hKn : K ≤ t * primorial x + r) (hn1 : 1 ≤ t * primorial x + r)
    (hxsqrt : (x : ℝ) ≤ Real.sqrt (2 * ((t * primorial x + r : ℕ) : ℝ)))
    (hj : j ∈ Finset.Icc 1 K) :
    let M := primorial x
    let n := t * M + r
    let d := Nat.gcd (r + j) M
    let A := M / d
    let B := (r + j) / d
    ∑ p ∈ (n + j).primeFactors,
        ((n + j).factorization p : ℝ) / ((n.factorial.factorization p : ℝ) + 1) ≤
      (2 * Real.sqrt (2 * (n : ℝ)) * Real.log (2 * (n : ℝ))) / (n : ℝ) +
      2 / (10 * (K : ℝ)) +
      2 * ∑ s ∈ Finset.Icc 1 (10 * K),
        (if s ∣ A * t + B ∧ ((A * t + B) / s).Prime then (1 : ℝ) else 0) /
          ((d : ℝ) * (s : ℝ)) := by
  intro M n d A B
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hjK : j ≤ K := (Finset.mem_Icc.mp hj).2
  have hnj_le : n + j ≤ 2 * n := by dsimp only [n, M]; omega
  have hnj_pos : 1 ≤ n + j := by dsimp only [n, M]; omega
  have hM_pos : 0 < M := primorial_pos x
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right _ hM_pos
  -- Split primeFactors of (n + j) into p ≤ √(2n) and p > √(2n).
  let small : Finset ℕ := (n + j).primeFactors.filter fun p : ℕ ↦ (p : ℝ) ≤ Real.sqrt (2 * (n : ℝ))
  let large : Finset ℕ := (n + j).primeFactors.filter fun p : ℕ ↦ Real.sqrt (2 * (n : ℝ)) < (p : ℝ)
  have hsplit : ∑ p ∈ (n + j).primeFactors,
        ((n + j).factorization p : ℝ) / ((n.factorial.factorization p : ℝ) + 1) =
      (∑ p ∈ small, ((n + j).factorization p : ℝ) / ((n.factorial.factorization p : ℝ) + 1)) +
      (∑ p ∈ large, ((n + j).factorization p : ℝ) / ((n.factorial.factorization p : ℝ) + 1)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (n + j).primeFactors
      (fun p : ℕ ↦ (p : ℝ) ≤ Real.sqrt (2 * (n : ℝ)))]
    congr 1
    refine Finset.sum_congr (by ext p; simp [large, not_le]) (fun _ _ ↦ rfl)
  rw [hsplit]
  -- Bound the small primes sum.
  have hsmall : ∑ p ∈ small,
        ((n + j).factorization p : ℝ) / ((n.factorial.factorization p : ℝ) + 1) ≤
      (2 * Real.sqrt (2 * (n : ℝ)) * Real.log (2 * (n : ℝ))) / (n : ℝ) := by
    calc ∑ p ∈ small, ((n + j).factorization p : ℝ) / ((n.factorial.factorization p : ℝ) + 1)
        ≤ ∑ p ∈ small, ((n + j).factorization p : ℝ) * (Real.sqrt (2 * (n : ℝ)) / (n : ℝ)) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hp_mem : p ∈ (n + j).primeFactors := (Finset.mem_filter.mp hp).1
          have hp_le : (p : ℝ) ≤ Real.sqrt (2 * (n : ℝ)) := (Finset.mem_filter.mp hp).2
          have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
          have h1 := inv_factorization_factorial_add_one_le hp_prime hn1
          rw [div_eq_mul_one_div]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact h1.trans (div_le_div_of_nonneg_right hp_le hn_pos.le)
      _ = (∑ p ∈ small, ((n + j).factorization p : ℝ)) * (Real.sqrt (2 * (n : ℝ)) / (n : ℝ)) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ p ∈ (n + j).primeFactors, ((n + j).factorization p : ℝ)) *
            (Real.sqrt (2 * (n : ℝ)) / (n : ℝ)) := by
          gcongr
          exact Finset.filter_subset _ _
      _ ≤ (2 * Real.log ((n + j : ℕ) : ℝ)) * (Real.sqrt (2 * (n : ℝ)) / (n : ℝ)) := by
          gcongr
          exact sum_factorization_le_two_mul_log hnj_pos
      _ ≤ (2 * Real.log (2 * (n : ℝ))) * (Real.sqrt (2 * (n : ℝ)) / (n : ℝ)) := by
          gcongr
          exact_mod_cast hnj_le
      _ = (2 * Real.sqrt (2 * (n : ℝ)) * Real.log (2 * (n : ℝ))) / (n : ℝ) := by ring
  -- Bound the large primes sum: `large` has at most 1 element, with multiplicity 1.
  have hlarge_subsingleton : (large : Set ℕ).Subsingleton := by
    intro p₁ hp₁ p₂ hp₂
    by_contra hne
    have hp₁m := Finset.mem_filter.mp hp₁
    have hp₂m := Finset.mem_filter.mp hp₂
    have hp₁P : p₁.Prime := Nat.prime_of_mem_primeFactors hp₁m.1
    have hp₂P : p₂.Prime := Nat.prime_of_mem_primeFactors hp₂m.1
    have hcop : Nat.Coprime p₁ p₂ := (Nat.coprime_primes hp₁P hp₂P).mpr hne
    have hdvd : p₁ * p₂ ∣ n + j :=
      hcop.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp₁m.1)
        (Nat.dvd_of_mem_primeFactors hp₂m.1)
    have hle : p₁ * p₂ ≤ n + j := Nat.le_of_dvd hnj_pos hdvd
    have hgt : 2 * (n : ℝ) < (p₁ : ℝ) * (p₂ : ℝ) := by
      have hsq : Real.sqrt (2 * (n : ℝ)) * Real.sqrt (2 * (n : ℝ)) = 2 * (n : ℝ) :=
        Real.mul_self_sqrt (by positivity)
      nlinarith [hp₁m.2, hp₂m.2, Real.sqrt_nonneg (2 * (n : ℝ))]
    have hleR : (p₁ : ℝ) * (p₂ : ℝ) ≤ 2 * (n : ℝ) := by
      have : p₁ * p₂ ≤ 2 * n := hle.trans hnj_le
      exact_mod_cast this
    linarith
  have hlarge : ∑ p ∈ large,
        ((n + j).factorization p : ℝ) / ((n.factorial.factorization p : ℝ) + 1) ≤
      2 / (10 * (K : ℝ)) +
      2 * ∑ s ∈ Finset.Icc 1 (10 * K),
        (if s ∣ A * t + B ∧ ((A * t + B) / s).Prime then (1 : ℝ) else 0) /
          ((d : ℝ) * (s : ℝ)) := by
    have hsum_nonneg : (0 : ℝ) ≤ 2 * ∑ s ∈ Finset.Icc 1 (10 * K),
        (if s ∣ A * t + B ∧ ((A * t + B) / s).Prime then (1 : ℝ) else 0) /
          ((d : ℝ) * (s : ℝ)) := by
      refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun s _ ↦ ?_)
      split_ifs <;> positivity
    by_cases hempty : large = ∅
    · rw [hempty, Finset.sum_empty]
      linarith [show (0 : ℝ) ≤ 2 / (10 * (K : ℝ)) by positivity]
    · obtain ⟨q, hq⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      have hlarge_eq : large = {q} := by
        ext p
        simp only [Finset.mem_singleton]
        exact ⟨fun hp ↦ hlarge_subsingleton hp hq, fun hp ↦ hp ▸ hq⟩
      rw [hlarge_eq, Finset.sum_singleton]
      have hqm := Finset.mem_filter.mp hq
      have hqP : q.Prime := Nat.prime_of_mem_primeFactors hqm.1
      have hqdvd : q ∣ n + j := Nat.dvd_of_mem_primeFactors hqm.1
      -- Show (n + j).factorization q = 1.
      have hqval : (n + j).factorization q = 1 := by
        have hpos : 1 ≤ (n + j).factorization q :=
          Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hqm.1)
        by_contra hne
        have hge2 : 2 ≤ (n + j).factorization q := by omega
        have hdvd2 : q ^ 2 ∣ n + j :=
          (pow_dvd_pow q hge2).trans (Nat.ordProj_dvd (n + j) q)
        have hle2 : q ^ 2 ≤ 2 * n := (Nat.le_of_dvd hnj_pos hdvd2).trans hnj_le
        have hle2R : (q : ℝ) ^ 2 ≤ 2 * (n : ℝ) := by exact_mod_cast hle2
        have hgt2 : 2 * (n : ℝ) < (q : ℝ) ^ 2 := by
          have hsq : Real.sqrt (2 * (n : ℝ)) ^ 2 = 2 * (n : ℝ) := Real.sq_sqrt (by positivity)
          nlinarith [hqm.2, Real.sqrt_nonneg (2 * (n : ℝ))]
        linarith
      rw [hqval, Nat.cast_one]
      have hq_inv : (1 : ℝ) / ((n.factorial.factorization q : ℝ) + 1) ≤ (q : ℝ) / (n : ℝ) :=
        inv_factorization_factorial_add_one_le hqP hn1
      by_cases hq_med : (q : ℝ) ≤ (2 * (n : ℝ)) / (10 * (K : ℝ))
      · have h1 : (q : ℝ) / (n : ℝ) ≤ 2 / (10 * (K : ℝ)) := by
          rw [div_le_iff₀ hn_pos]
          calc (q : ℝ) ≤ 2 * (n : ℝ) / (10 * (K : ℝ)) := hq_med
            _ = 2 / (10 * (K : ℝ)) * (n : ℝ) := by ring
        linarith
      · push Not at hq_med
        -- q > 2n / (10K): write n + j = k * q, show d ∣ k, k = d * s, s ∈ Icc 1 (10K).
        obtain ⟨k, hk⟩ := hqdvd
        have hk_pos : 1 ≤ k := by
          by_contra h0
          have : k = 0 := by omega
          rw [this, mul_zero] at hk
          omega
        have hq_gt_x : x < q := by
          have : (x : ℝ) < (q : ℝ) := lt_of_le_of_lt hxsqrt hqm.2
          exact_mod_cast this
        have hcop_dq : Nat.Coprime d q := by
          rw [Nat.coprime_comm]
          refine hqP.coprime_iff_not_dvd.mpr fun hqd ↦ ?_
          have hqM : q ∣ M := hqd.trans (Nat.gcd_dvd_right (r + j) M)
          have hqmem : q ∈ M.primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hqP, hqM, hM_pos.ne'⟩
          rw [primeFactors_primorial] at hqmem
          have hqle : q ≤ x := Nat.le_of_mem_primesLE hqmem
          omega
        have hd_dvd_nj : d ∣ n + j := by
          have h1 : d ∣ M := Nat.gcd_dvd_right (r + j) M
          have h2 : d ∣ r + j := Nat.gcd_dvd_left (r + j) M
          have : n + j = t * M + (r + j) := by omega
          rw [this]
          exact dvd_add (dvd_mul_of_dvd_right h1 t) h2
        have hd_dvd_k : d ∣ k := by
          rw [hk, mul_comm] at hd_dvd_nj
          exact hcop_dq.dvd_of_dvd_mul_right hd_dvd_nj
        obtain ⟨s, hs⟩ := hd_dvd_k
        have hs_pos : 1 ≤ s := by
          by_contra h0
          have : s = 0 := by omega
          rw [this, mul_zero] at hs
          omega
        have hk_lt : k < 10 * K := by
          have h1 : (k : ℝ) * (q : ℝ) ≤ 2 * (n : ℝ) := by
            have : q * k ≤ 2 * n := hk ▸ hnj_le
            have : k * q ≤ 2 * n := by linarith
            exact_mod_cast this
          have h2 : (k : ℝ) * ((2 * (n : ℝ)) / (10 * (K : ℝ))) < 2 * (n : ℝ) := by
            have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
            nlinarith
          have h3 : (k : ℝ) < 10 * (K : ℝ) := by
            have h2n : (0 : ℝ) < 2 * (n : ℝ) := by positivity
            have h10K : (0 : ℝ) < 10 * (K : ℝ) := by positivity
            have h4 : (k : ℝ) / (10 * (K : ℝ)) * (2 * (n : ℝ)) < 1 * (2 * (n : ℝ)) := by
              linarith [show (k : ℝ) * (2 * (n : ℝ) / (10 * (K : ℝ))) =
                (k : ℝ) / (10 * (K : ℝ)) * (2 * (n : ℝ)) by ring]
            have h5 : (k : ℝ) / (10 * (K : ℝ)) < 1 := lt_of_mul_lt_mul_right h4 h2n.le
            exact (div_lt_one h10K).mp h5
          exact_mod_cast h3
        have hs_le : s ≤ 10 * K := by
          have : s ≤ d * s := Nat.le_mul_of_pos_left s hd_pos
          omega
        have hs_mem : s ∈ Finset.Icc 1 (10 * K) := Finset.mem_Icc.mpr ⟨hs_pos, hs_le⟩
        have hAtB : A * t + B = s * q := by
          have hdM : d * A = M := Nat.mul_div_cancel' (Nat.gcd_dvd_right (r + j) M)
          have hdr : d * B = r + j := Nat.mul_div_cancel' (Nat.gcd_dvd_left (r + j) M)
          have hmul : d * (A * t + B) = d * (s * q) := by
            calc d * (A * t + B) = (d * A) * t + d * B := by ring
              _ = M * t + (r + j) := by rw [hdM, hdr]
              _ = n + j := by change M * t + (r + j) = t * M + r + j; ring
              _ = q * (d * s) := by rw [hk, hs]
              _ = d * (s * q) := by ring
          exact Nat.eq_of_mul_eq_mul_left hd_pos hmul
        have hs_cond : s ∣ A * t + B ∧ ((A * t + B) / s).Prime := by
          refine ⟨⟨q, hAtB⟩, ?_⟩
          rw [hAtB, Nat.mul_div_cancel_left q hs_pos]
          exact hqP
        have hterm_le : (q : ℝ) / (n : ℝ) ≤ 2 / ((d : ℝ) * (s : ℝ)) := by
          have hds_pos : (0 : ℝ) < (d : ℝ) * (s : ℝ) := by positivity
          have hqk : (d : ℝ) * (s : ℝ) * (q : ℝ) ≤ 2 * (n : ℝ) := by
            have : d * s * q ≤ 2 * n := by
              have : d * s * q = q * k := by rw [hs]; ring
              rw [this, ← hk]
              exact hnj_le
            exact_mod_cast this
          rw [div_le_div_iff₀ hn_pos hds_pos]
          nlinarith
        have hsingle : (1 : ℝ) / ((d : ℝ) * (s : ℝ)) ≤
            ∑ s' ∈ Finset.Icc 1 (10 * K),
              (if s' ∣ A * t + B ∧ ((A * t + B) / s').Prime then (1 : ℝ) else 0) /
                ((d : ℝ) * (s' : ℝ)) := by
          have h := Finset.single_le_sum
            (f := fun s' ↦ (if s' ∣ A * t + B ∧ ((A * t + B) / s').Prime then (1 : ℝ) else 0) /
              ((d : ℝ) * (s' : ℝ)))
            (fun s' _ ↦ by split_ifs <;> positivity) hs_mem
          simpa [hs_cond] using h
        have h2K_pos : (0 : ℝ) ≤ 2 / (10 * (K : ℝ)) := by positivity
        have h2div : 2 / ((d : ℝ) * (s : ℝ)) = 2 * ((1 : ℝ) / ((d : ℝ) * (s : ℝ))) := by ring
        linarith
  linarith

/-! ### Section 3: Finite Euler Product and Elementary Selberg Upper-Bound Sieve -/

private lemma geom_sum_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, r ^ k ≤ (1 - r)⁻¹ := by
  rw [geom_sum_eq hr1.ne]
  have h1 : 0 < 1 - r := sub_pos.mpr hr1
  have h2 : (r ^ N - 1) / (r - 1) = (1 - r ^ N) / (1 - r) := by
    rw [← neg_div_neg_eq]; ring_nf
  rw [h2, inv_eq_one_div]
  gcongr
  linarith [pow_nonneg hr0 N]

/-- Finite Euler product upper bound: for any finite set `P` of primes, any finite set `S`
of positive `P`-smooth integers, and any `σ > 0`,
`∑ m ∈ S, m^(-σ) ≤ ∏ p ∈ P, (1 - p^(-σ))⁻¹`. -/
private lemma sum_rpow_neg_le_prod {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {S : Finset ℕ} (hS : ∀ m ∈ S, m ≠ 0 ∧ m.primeFactors ⊆ P)
    {s : ℝ} (hs : 0 < s) :
    ∑ m ∈ S, (m : ℝ) ^ (-s) ≤ ∏ p ∈ P, (1 - (p : ℝ) ^ (-s))⁻¹ := by
  classical
  induction P using Finset.induction_on generalizing S with
  | empty =>
    rw [Finset.prod_empty]
    have hsub : S ⊆ {1} := by
      intro m hm
      rw [Finset.mem_singleton]
      obtain ⟨hm0, hmf⟩ := hS m hm
      have hempty : m.primeFactors = ∅ := Finset.subset_empty.mp hmf
      rcases Nat.primeFactors_eq_empty.mp hempty with rfl | rfl
      · exact absurd rfl hm0
      · rfl
    calc ∑ m ∈ S, (m : ℝ) ^ (-s)
        ≤ ∑ m ∈ ({1} : Finset ℕ), (m : ℝ) ^ (-s) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
      _ = 1 := by simp
  | @insert p P' hp_not_mem ih =>
    have hp : p.Prime := hP p (Finset.mem_insert_self p P')
    have hP' : ∀ q ∈ P', q.Prime := fun q hq ↦ hP q (Finset.mem_insert_of_mem hq)
    let K := S.sup (fun m ↦ m.factorization p) + 1
    let S' := S.image (fun m ↦ m / p ^ (m.factorization p))
    have hS' : ∀ b ∈ S', b ≠ 0 ∧ b.primeFactors ⊆ P' := by
      intro b hb
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨hm0, hmf⟩ := hS m hm
      have hdvd : p ^ (m.factorization p) ∣ m := Nat.ordProj_dvd m p
      have hb0 : m / p ^ (m.factorization p) ≠ 0 := by
        intro h0
        have hlt : m < p ^ (m.factorization p) := (Nat.div_eq_zero_iff.mp h0).resolve_left
          (pow_ne_zero _ hp.ne_zero)
        exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdvd) (not_le_of_gt hlt)
      refine ⟨hb0, ?_⟩
      intro q hq
      have hqdvd : q ∣ m := (Nat.dvd_of_mem_primeFactors hq).trans (Nat.div_dvd_of_dvd hdvd)
      have hqP : q.Prime := Nat.prime_of_mem_primeFactors hq
      have hqm : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hqP, hqdvd, hm0⟩
      have hqins := hmf hqm
      rcases Finset.mem_insert.mp hqins with hqp | hqP'
      · exfalso
        have hnotdvd : ¬ p ∣ m / p ^ (m.factorization p) := Nat.not_dvd_ordCompl hp hm0
        have hqdvd' : q ∣ m / p ^ (m.factorization p) := Nat.dvd_of_mem_primeFactors hq
        rw [hqp] at hqdvd'
        exact hnotdvd hqdvd'
      · exact hqP'
    have hstep : ∑ m ∈ S, (m : ℝ) ^ (-s) ≤
        (∑ k ∈ Finset.range K, ((p : ℝ) ^ (-s)) ^ k) * (∑ b ∈ S', (b : ℝ) ^ (-s)) := by
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_product']
      let f : ℕ → ℕ × ℕ := fun m ↦ (m.factorization p, m / p ^ (m.factorization p))
      have hinj : Set.InjOn f S := by
        intro m₁ hm₁ m₂ hm₂ hEq
        simp only [f, Prod.mk.injEq] at hEq
        have h1 : m₁ = p ^ (m₁.factorization p) * (m₁ / p ^ (m₁.factorization p)) :=
          (Nat.mul_div_cancel' (Nat.ordProj_dvd m₁ p)).symm
        have h2 : m₂ = p ^ (m₂.factorization p) * (m₂ / p ^ (m₂.factorization p)) :=
          (Nat.mul_div_cancel' (Nat.ordProj_dvd m₂ p)).symm
        rw [h1, h2, hEq.2, hEq.1]
      have hmaps : ∀ m ∈ S, f m ∈ Finset.range K ×ˢ S' := by
        intro m hm
        rw [Finset.mem_product]
        refine ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := fun x ↦ x.factorization p) hm)),
          Finset.mem_image_of_mem _ hm⟩
      calc ∑ m ∈ S, (m : ℝ) ^ (-s)
          = ∑ m ∈ S, ((p : ℝ) ^ (-s)) ^ (f m).1 * ((f m).2 : ℝ) ^ (-s) := by
            refine Finset.sum_congr rfl fun m hm ↦ ?_
            have hmul : m = p ^ (m.factorization p) * (m / p ^ (m.factorization p)) :=
              (Nat.mul_div_cancel' (Nat.ordProj_dvd m p)).symm
            have hmulR : (m : ℝ) = ((p : ℝ) ^ (m.factorization p)) *
                ((m / p ^ (m.factorization p) : ℕ) : ℝ) := by exact_mod_cast hmul
            rw [hmulR, Real.mul_rpow (by positivity) (by positivity)]
            simp only [f]
            congr 1
            rw [← Real.rpow_natCast (p : ℝ), ← Real.rpow_mul (by positivity),
              ← Real.rpow_natCast ((p : ℝ) ^ (-s)), ← Real.rpow_mul (by positivity), mul_comm]
        _ = ∑ x ∈ S.image f, ((p : ℝ) ^ (-s)) ^ x.1 * (x.2 : ℝ) ^ (-s) :=
            (Finset.sum_image (f := fun x : ℕ × ℕ ↦ ((p : ℝ) ^ (-s)) ^ x.1 * (x.2 : ℝ) ^ (-s))
              (fun a ha b hb h ↦ hinj ha hb h)).symm
        _ ≤ ∑ x ∈ Finset.range K ×ˢ S', ((p : ℝ) ^ (-s)) ^ x.1 * (x.2 : ℝ) ^ (-s) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
            intro x hx
            obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
            exact hmaps m hm
    have hp_rpow_lt : (p : ℝ) ^ (-s) < 1 := by
      have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
      exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (neg_lt_zero.mpr hs)
    rw [Finset.prod_insert hp_not_mem]
    calc ∑ m ∈ S, (m : ℝ) ^ (-s)
        ≤ (∑ k ∈ Finset.range K, ((p : ℝ) ^ (-s)) ^ k) * (∑ b ∈ S', (b : ℝ) ^ (-s)) := hstep
      _ ≤ (1 - (p : ℝ) ^ (-s))⁻¹ * ∏ q ∈ P', (1 - (q : ℝ) ^ (-s))⁻¹ := by
          refine mul_le_mul (geom_sum_le_inv_one_sub (by positivity) hp_rpow_lt K)
            (ih hP' hS') (Finset.sum_nonneg fun _ _ ↦ by positivity)
            (inv_nonneg.mpr (sub_nonneg.mpr hp_rpow_lt.le))

private lemma sum_inv_le_prod_one_sub_inv {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {S : Finset ℕ} (hS : ∀ m ∈ S, m ≠ 0 ∧ m.primeFactors ⊆ P) :
    ∑ m ∈ S, (1 : ℝ) / (m : ℝ) ≤ ∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
  have h := sum_rpow_neg_le_prod hP hS one_pos
  simpa only [Real.rpow_neg_one, one_div] using h

private lemma prod_one_sub_inv_eq_div_totient {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, (1 - (1 : ℝ) / (p : ℝ))⁻¹ = (n : ℝ) / (Nat.totient n : ℝ) := by
  have htot := Nat.totient_mul_prod_primeFactors n
  have htotR : (Nat.totient n : ℝ) * ∏ p ∈ n.primeFactors, (p : ℝ) =
      (n : ℝ) * ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := by
    have h1 : ((Nat.totient n * ∏ p ∈ n.primeFactors, p : ℕ) : ℝ) =
        ((n * ∏ p ∈ n.primeFactors, (p - 1) : ℕ) : ℝ) := by exact_mod_cast htot
    push_cast at h1
    rw [h1]
    congr 1
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_le
    simpa only [Nat.cast_one] using Nat.cast_sub (R := ℝ) hp1
  have hphi_pos : (0 : ℝ) < (Nat.totient n : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn)
  have hprod_pos : (0 : ℝ) < ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := by
    refine Finset.prod_pos fun p hp ↦ ?_
    have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    linarith
  have hprod_eq : ∏ p ∈ n.primeFactors, (1 - (1 : ℝ) / (p : ℝ))⁻¹ =
      (∏ p ∈ n.primeFactors, (p : ℝ)) / (∏ p ∈ n.primeFactors, ((p : ℝ) - 1)) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    field_simp
  rw [hprod_eq, div_eq_div_iff hprod_pos.ne' hphi_pos.ne']
  linarith

private lemma div_totient_eq_sum_divisors_inv_totient {m : ℕ} (hm : Squarefree m) :
    (m : ℝ) / (Nat.totient m : ℝ) = ∑ r ∈ m.divisors, (1 : ℝ) / (Nat.totient r : ℝ) := by
  have hm0 : m ≠ 0 := hm.ne_zero
  rw [← prod_one_sub_inv_eq_div_totient hm0]
  have hterm : ∀ p ∈ m.primeFactors,
      (1 - (1 : ℝ) / (p : ℝ))⁻¹ = 1 + (1 : ℝ) / ((p : ℝ) - 1) := by
    intro p hp
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    field_simp
    ring
  rw [Finset.prod_congr rfl hterm, Finset.prod_one_add]
  -- Biject powerset of m.primeFactors with m.divisors via S ↦ ∏ p ∈ S, p.
  refine Finset.sum_nbij (fun S ↦ ∏ p ∈ S, p) ?_ ?_ ?_ ?_
  · intro S hS
    have hSsub : S ⊆ m.primeFactors := Finset.mem_powerset.mp hS
    rw [Nat.mem_divisors]
    refine ⟨?_, hm0⟩
    have hprod_dvd : ∏ p ∈ S, p ∣ ∏ p ∈ m.primeFactors, p :=
      Finset.prod_dvd_prod_of_subset _ _ _ hSsub
    exact hprod_dvd.trans (Nat.prod_primeFactors_dvd m)
  · intro S₁ hS₁ S₂ hS₂ hEq
    have h1sub : S₁ ⊆ m.primeFactors := Finset.mem_powerset.mp hS₁
    have h2sub : S₂ ⊆ m.primeFactors := Finset.mem_powerset.mp hS₂
    have hpf : ∀ S, S ⊆ m.primeFactors → (∏ p ∈ S, p).primeFactors = S := by
      intro S hSsub
      ext q
      rw [Nat.mem_primeFactors]
      constructor
      · rintro ⟨hqP, hqdvd, _⟩
        rw [hqP.prime.dvd_finsetProd_iff] at hqdvd
        obtain ⟨p, hpS, hqp⟩ := hqdvd
        have hpP : p.Prime := Nat.prime_of_mem_primeFactors (hSsub hpS)
        rwa [(Nat.prime_dvd_prime_iff_eq hqP hpP).mp hqp]
      · intro hqS
        have hqP : q.Prime := Nat.prime_of_mem_primeFactors (hSsub hqS)
        refine ⟨hqP, Finset.dvd_prod_of_mem _ hqS, ?_⟩
        exact Finset.prod_ne_zero_iff.mpr fun p hp ↦ (Nat.prime_of_mem_primeFactors (hSsub hp)).ne_zero
    dsimp only at hEq
    rw [← hpf S₁ h1sub, hEq, hpf S₂ h2sub]
  · intro r hr
    have hrdvd : r ∣ m := (Nat.mem_divisors.mp hr).1
    have hr0 : r ≠ 0 := ne_zero_of_dvd_ne_zero hm0 hrdvd
    have hr_sq : Squarefree r := hm.squarefree_of_dvd hrdvd
    refine ⟨r.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono hrdvd hm0), ?_⟩
    exact Nat.prod_primeFactors_of_squarefree hr_sq
  · intro S hS
    have hSsub : S ⊆ m.primeFactors := Finset.mem_powerset.mp hS
    have htot_prod : (Nat.totient (∏ p ∈ S, p) : ℝ) = ∏ p ∈ S, ((p : ℝ) - 1) := by
      induction S using Finset.induction_on with
      | empty => simp
      | @insert p S' hpS' ih =>
        have hpP : p.Prime := Nat.prime_of_mem_primeFactors (hSsub (Finset.mem_insert_self p S'))
        have hS'sub : S' ⊆ m.primeFactors := (Finset.subset_insert p S').trans hSsub
        have hcop : Nat.Coprime p (∏ q ∈ S', q) := by
          refine Nat.Coprime.prod_right fun q hq ↦ ?_
          have hqP : q.Prime := Nat.prime_of_mem_primeFactors (hS'sub hq)
          exact (Nat.coprime_primes hpP hqP).mpr (fun h ↦ hpS' (h ▸ hq))
        rw [Finset.prod_insert hpS', Nat.totient_mul hcop, Nat.totient_prime hpP,
          Nat.cast_mul, Nat.cast_sub hpP.one_le, Nat.cast_one, ih (Finset.mem_powerset.mpr hS'sub) hS'sub,
          Finset.prod_insert hpS']
    rw [htot_prod, Finset.prod_div_distrib, Finset.prod_const_one]

/-- Counting solutions to `A * u + C ≡ 0 [MOD L]` for `u ∈ Finset.range U` when `Coprime A L`. -/
private lemma card_ap_mod_abs_sub_le_one {A C L U : ℕ} (hL : 1 ≤ L) (hcop : Nat.Coprime A L) :
    |((Finset.range U).filter (fun u ↦ L ∣ A * u + C)).card - (U : ℝ) / (L : ℝ)| ≤ 1 := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  -- Find the unique residue u₀ < L with L ∣ A * u₀ + C.
  obtain ⟨u₀, hu₀_lt, hu₀_dvd⟩ : ∃ u₀ < L, L ∣ A * u₀ + C := by
    let invA := Nat.gcdA A L
    have hbez : (A : ℤ) * invA + (L : ℤ) * Nat.gcdB A L = 1 := by
      have h := Nat.gcd_eq_gcd_ab A L
      rw [hcop.gcd_eq_one, Nat.cast_one] at h
      exact h.symm
    let xZ : ℤ := (-(C : ℤ) * invA) % (L : ℤ)
    have hL_posZ : (0 : ℤ) < (L : ℤ) := by exact_mod_cast hL
    have hxZ_nn : 0 ≤ xZ := Int.emod_nonneg _ hL_posZ.ne'
    have hxZ_lt : xZ < (L : ℤ) := Int.emod_lt_of_pos _ hL_posZ
    refine ⟨xZ.toNat, by omega, ?_⟩
    have hcast : (xZ.toNat : ℤ) = xZ := Int.toNat_of_nonneg hxZ_nn
    have hdvdZ : (L : ℤ) ∣ (A : ℤ) * (xZ.toNat : ℤ) + (C : ℤ) := by
      rw [hcast]
      have hmod : (A : ℤ) * xZ ≡ (A : ℤ) * (-(C : ℤ) * invA) [ZMOD (L : ℤ)] :=
        Int.ModEq.mul_left _ (Int.mod_modEq _ _)
      have h1 : (A : ℤ) * (-(C : ℤ) * invA) + (C : ℤ) =
          (L : ℤ) * ((C : ℤ) * Nat.gcdB A L) := by
        have : (A : ℤ) * invA = 1 - (L : ℤ) * Nat.gcdB A L := by linarith
        calc (A : ℤ) * (-(C : ℤ) * invA) + (C : ℤ)
            = -(C : ℤ) * ((A : ℤ) * invA) + (C : ℤ) := by ring
          _ = -(C : ℤ) * (1 - (L : ℤ) * Nat.gcdB A L) + (C : ℤ) := by rw [this]
          _ = (L : ℤ) * ((C : ℤ) * Nat.gcdB A L) := by ring
      have h2 : (A : ℤ) * xZ + (C : ℤ) ≡ 0 [ZMOD (L : ℤ)] := by
        have := hmod.add_right (C : ℤ)
        rw [h1] at this
        exact this.trans (Int.modEq_zero_iff_dvd.mpr ⟨_, rfl⟩)
      exact Int.modEq_zero_iff_dvd.mp h2
    exact_mod_cast hdvdZ
  -- Show L ∣ A * u + C ↔ u % L = u₀.
  have hiff : ∀ u : ℕ, L ∣ A * u + C ↔ u % L = u₀ := by
    intro u
    constructor
    · intro hdvd
      have hZ : (L : ℤ) ∣ (A : ℤ) * ((u : ℤ) - (u₀ : ℤ)) := by
        have h1 : (L : ℤ) ∣ (A : ℤ) * (u : ℤ) + (C : ℤ) := by exact_mod_cast hdvd
        have h2 : (L : ℤ) ∣ (A : ℤ) * (u₀ : ℤ) + (C : ℤ) := by exact_mod_cast hu₀_dvd
        have h3 := dvd_sub h1 h2
        convert h3 using 1; ring
      have hcopZ : IsCoprime (A : ℤ) (L : ℤ) := hcop.isCoprime
      have hLsub : (L : ℤ) ∣ (u : ℤ) - (u₀ : ℤ) :=
        hcopZ.symm.dvd_of_dvd_mul_left hZ
      have hmodEq : u ≡ u₀ [MOD L] := by
        rw [← Int.natCast_modEq_iff]
        exact Int.modEq_iff_dvd.mpr (by simpa [neg_sub] using dvd_neg.mpr hLsub)
      rw [Nat.ModEq] at hmodEq
      rwa [Nat.mod_eq_of_lt hu₀_lt] at hmodEq
    · intro hmod
      have hmodEq : u ≡ u₀ [MOD L] := by
        rw [Nat.ModEq, hmod, Nat.mod_eq_of_lt hu₀_lt]
      have h1 : A * u + C ≡ A * u₀ + C [MOD L] := (hmodEq.mul_left A).add_right C
      exact (Nat.dvd_iff_mod_eq_zero.mpr (by
        rw [h1, Nat.dvd_iff_mod_eq_zero.mp hu₀_dvd]))
  -- Compute exact cardinality.
  by_cases hU : U ≤ u₀
  · have hempty : ((Finset.range U).filter (fun u ↦ L ∣ A * u + C)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro u hu hdv
      have hu_lt : u < U := Finset.mem_range.mp hu
      have hmod := (hiff u).mp hdv
      rw [Nat.mod_eq_of_lt (by omega)] at hmod
      omega
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_sub, abs_neg,
      abs_of_nonneg (by positivity)]
    rw [div_le_one hL_pos]
    exact_mod_cast (show U ≤ L by omega)
  · push Not at hU
    let cnt := (U - 1 - u₀) / L + 1
    have hcard : ((Finset.range U).filter (fun u ↦ L ∣ A * u + C)).card = cnt := by
      have heq : (Finset.range U).filter (fun u ↦ L ∣ A * u + C) =
          (Finset.range cnt).image (fun k ↦ u₀ + k * L) := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, hiff]
        constructor
        · rintro ⟨huU, humod⟩
          refine ⟨u / L, ?_, ?_⟩
          · have hdiv := Nat.div_add_mod u L
            rw [humod] at hdiv
            have hkL : L * (u / L) ≤ U - 1 - u₀ := by omega
            have : u / L ≤ (U - 1 - u₀) / L := (Nat.le_div_iff_mul_le hL).mpr (by linarith)
            omega
          · have hdiv := Nat.div_add_mod u L
            rw [humod] at hdiv
            linarith
        · rintro ⟨k, hk, rfl⟩
          refine ⟨?_, ?_⟩
          · have hk_le : k ≤ (U - 1 - u₀) / L := by omega
            have h1 : k * L ≤ ((U - 1 - u₀) / L) * L := Nat.mul_le_mul_right L hk_le
            have h2 : ((U - 1 - u₀) / L) * L ≤ U - 1 - u₀ := by
              rw [mul_comm]; exact Nat.mul_div_le (U - 1 - u₀) L
            omega
          · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu₀_lt]
      rw [heq, Finset.card_image_of_injective]
      · exact Finset.card_range cnt
      · intro k₁ k₂ h
        dsimp only at h
        have : k₁ * L = k₂ * L := by omega
        exact Nat.eq_of_mul_eq_mul_right hL this
    rw [hcard, abs_le]
    have hdiv_le : ((U - 1 - u₀) / L) * L ≤ U - 1 - u₀ := by
      rw [mul_comm]; exact Nat.mul_div_le _ _
    have hdiv_gt : U - 1 - u₀ < ((U - 1 - u₀) / L + 1) * L := by
      have h1 := Nat.div_add_mod (U - 1 - u₀) L
      have h2 := Nat.mod_lt (U - 1 - u₀) hL
      nlinarith
    have hcnt_upper : (cnt : ℝ) ≤ (U : ℝ) / (L : ℝ) + 1 := by
      have h1 : (cnt - 1) * L ≤ U := by
        have hsub : cnt - 1 = (U - 1 - u₀) / L := Nat.add_sub_cancel _ 1
        rw [hsub]
        exact hdiv_le.trans (by omega)
      have h1R : ((cnt : ℝ) - 1) * (L : ℝ) ≤ (U : ℝ) := by
        have hcnt1 : 1 ≤ cnt := Nat.succ_le_succ (Nat.zero_le _)
        have : ((cnt - 1 : ℕ) : ℝ) * (L : ℝ) ≤ (U : ℝ) := by exact_mod_cast h1
        rwa [Nat.cast_sub hcnt1, Nat.cast_one] at this
      have : (cnt : ℝ) - 1 ≤ (U : ℝ) / (L : ℝ) := (le_div_iff₀ hL_pos).mpr h1R
      linarith
    have hcnt_lower : (U : ℝ) / (L : ℝ) - 1 ≤ (cnt : ℝ) := by
      have h1 : U ≤ cnt * L + L := by
        have hgt : U - 1 - u₀ < cnt * L := hdiv_gt
        have hU_eq : U = (U - 1 - u₀) + u₀ + 1 := by omega
        linarith
      have h1R : (U : ℝ) ≤ (cnt : ℝ) * (L : ℝ) + (L : ℝ) := by exact_mod_cast h1
      have : (U : ℝ) / (L : ℝ) ≤ (cnt : ℝ) + 1 := by
        rw [div_le_iff₀ hL_pos]
        linarith
      linarith
    constructor <;> linarith

/-- Elementary Selberg upper-bound sieve for primes in an arithmetic progression `A * u + C`. -/
private lemma selberg_ap_primes_le {A C U D : ℕ} (hA : 1 ≤ A) (_hcop : Nat.Coprime A C)
    (hD : 2 ≤ D) :
    (((Finset.range U).filter (fun u ↦ (A * u + C).Prime)).card : ℝ) ≤
      (D : ℝ) + (U : ℝ) * ((A : ℝ) / (Nat.totient A : ℝ)) / Real.log ((D : ℝ) + 1) +
        (D : ℝ) ^ 2 := by
  classical
  have hA0 : A ≠ 0 := by omega
  let 𝒟 : Finset ℕ := (Finset.Icc 1 D).filter (fun m ↦ Squarefree m ∧ Nat.Coprime m A)
  have h1𝒟 : 1 ∈ 𝒟 := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩,
    squarefree_one, Nat.coprime_one_left A⟩
  have h𝒟_dvd_closed : ∀ {m d : ℕ}, m ∈ 𝒟 → d ∣ m → d ∈ 𝒟 := by
    intro m d hm hdm
    obtain ⟨hmIcc, hmsq, hmcop⟩ := Finset.mem_filter.mp hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hmIcc).1
    have hmD : m ≤ D := (Finset.mem_Icc.mp hmIcc).2
    have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdm hm1
    have hdD : d ≤ D := (Nat.le_of_dvd hm1 hdm).trans hmD
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, hdD⟩,
      hmsq.squarefree_of_dvd hdm, hmcop.coprime_dvd_left hdm⟩
  let G : ℝ := ∑ d ∈ 𝒟, (1 : ℝ) / (Nat.totient d : ℝ)
  have hG_pos : 0 < G := by
    have h1 : (1 : ℝ) / (Nat.totient 1 : ℝ) ≤ G :=
      Finset.single_le_sum (f := fun d ↦ (1 : ℝ) / (Nat.totient d : ℝ))
        (fun _ _ ↦ by positivity) h1𝒟
    simp only [Nat.totient_one, Nat.cast_one, div_one] at h1
    linarith
  -- Lower bound G ≥ (φ(A)/A) * log(D + 1).
  have hG_lower : ((Nat.totient A : ℝ) / (A : ℝ)) * Real.log ((D : ℝ) + 1) ≤ G := by
    have hharm : Real.log ((D : ℝ) + 1) ≤ ∑ k ∈ Finset.Icc 1 D, (1 : ℝ) / (k : ℝ) := by
      have h := log_add_one_le_harmonic D
      rw [harmonic_eq_sum_Icc] at h
      push_cast at h
      simpa only [one_div] using h
    let S_A := (Finset.Icc 1 D).filter (fun k ↦ k.primeFactors ⊆ A.primeFactors)
    let S'_A := (Finset.Icc 1 D).filter (fun k ↦ Nat.Coprime k A)
    have hprod_bound : ∑ k ∈ Finset.Icc 1 D, (1 : ℝ) / (k : ℝ) ≤
        (∑ k₁ ∈ S_A, (1 : ℝ) / (k₁ : ℝ)) * (∑ k₂ ∈ S'_A, (1 : ℝ) / (k₂ : ℝ)) := by
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_product']
      -- Split each k ∈ Icc 1 D into its A-part and coprime-to-A part.
      let partA (k : ℕ) : ℕ :=
        ∏ p ∈ k.primeFactors.filter (· ∈ A.primeFactors), p ^ (k.factorization p)
      let partB (k : ℕ) : ℕ :=
        ∏ p ∈ k.primeFactors.filter (· ∉ A.primeFactors), p ^ (k.factorization p)
      have hsplit_k : ∀ k ∈ Finset.Icc 1 D, partA k * partB k = k := by
        intro k hk
        have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
        dsimp only [partA, partB]
        rw [Finset.prod_filter_mul_prod_filter_not, ← Nat.prod_factorization_eq_prod_primeFactors]
        exact Nat.prod_factorization_pow_eq_self hk0
      have hpartA_mem : ∀ k ∈ Finset.Icc 1 D, partA k ∈ S_A := by
        intro k hk
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hkD : k ≤ D := (Finset.mem_Icc.mp hk).2
        have hdvd : partA k ∣ k := ⟨partB k, (hsplit_k k hk).symm⟩
        have hpos : 1 ≤ partA k := Nat.pos_of_dvd_of_pos hdvd hk1
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, (Nat.le_of_dvd hk1 hdvd).trans hkD⟩, ?_⟩
        intro q hq
        have hqP : q.Prime := Nat.prime_of_mem_primeFactors hq
        have hqdvd : q ∣ partA k := Nat.dvd_of_mem_primeFactors hq
        rw [hqP.prime.dvd_finsetProd_iff] at hqdvd
        obtain ⟨p, hp, hqp⟩ := hqdvd
        have hpA : p ∈ A.primeFactors := (Finset.mem_filter.mp hp).2
        have hpP : p.Prime := Nat.prime_of_mem_primeFactors hpA
        have hqeq : q = p := (Nat.prime_dvd_prime_iff_eq hqP hpP).mp (hqP.dvd_of_dvd_pow hqp)
        exact hqeq ▸ hpA
      have hpartB_mem : ∀ k ∈ Finset.Icc 1 D, partB k ∈ S'_A := by
        intro k hk
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hkD : k ≤ D := (Finset.mem_Icc.mp hk).2
        have hdvd : partB k ∣ k := ⟨partA k, by rw [mul_comm]; exact (hsplit_k k hk).symm⟩
        have hpos : 1 ≤ partB k := Nat.pos_of_dvd_of_pos hdvd hk1
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, (Nat.le_of_dvd hk1 hdvd).trans hkD⟩, ?_⟩
        refine Nat.coprime_of_dvd fun q hqP hqB hqA ↦ ?_
        rw [hqP.prime.dvd_finsetProd_iff] at hqB
        obtain ⟨p, hp, hqp⟩ := hqB
        have hpnotA : p ∉ A.primeFactors := (Finset.mem_filter.mp hp).2
        have hpP : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
        have hqeq : q = p := (Nat.prime_dvd_prime_iff_eq hqP hpP).mp (hqP.dvd_of_dvd_pow hqp)
        exact hpnotA (hqeq ▸ Nat.mem_primeFactors.mpr ⟨hqP, hqA, hA0⟩)
      let f : ℕ → ℕ × ℕ := fun k ↦ (partA k, partB k)
      have hinj : Set.InjOn f (Finset.Icc 1 D) := by
        intro k₁ hk₁ k₂ hk₂ hEq
        simp only [f, Prod.mk.injEq] at hEq
        rw [← hsplit_k k₁ hk₁, ← hsplit_k k₂ hk₂, hEq.1, hEq.2]
      calc ∑ k ∈ Finset.Icc 1 D, (1 : ℝ) / (k : ℝ)
          = ∑ k ∈ Finset.Icc 1 D, ((1 : ℝ) / ((f k).1 : ℝ)) * ((1 : ℝ) / ((f k).2 : ℝ)) := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hkEq : (k : ℝ) = ((partA k : ℕ) : ℝ) * ((partB k : ℕ) : ℝ) := by
              exact_mod_cast (hsplit_k k hk).symm
            simp only [f]
            rw [hkEq, one_div_mul_one_div]
        _ = ∑ x ∈ (Finset.Icc 1 D).image f, ((1 : ℝ) / (x.1 : ℝ)) * ((1 : ℝ) / (x.2 : ℝ)) :=
            (Finset.sum_image (f := fun x : ℕ × ℕ ↦ ((1 : ℝ) / (x.1 : ℝ)) * ((1 : ℝ) / (x.2 : ℝ)))
              (fun a ha b hb h ↦ hinj ha hb h)).symm
        _ ≤ ∑ x ∈ S_A ×ˢ S'_A, ((1 : ℝ) / (x.1 : ℝ)) * ((1 : ℝ) / (x.2 : ℝ)) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
            intro x hx
            obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
            exact Finset.mem_product.mpr ⟨hpartA_mem k hk, hpartB_mem k hk⟩
    have hfactor1 : ∑ k₁ ∈ S_A, (1 : ℝ) / (k₁ : ℝ) ≤ (A : ℝ) / (Nat.totient A : ℝ) := by
      rw [← prod_one_sub_inv_eq_div_totient hA0]
      refine sum_inv_le_prod_one_sub_inv (fun p hp ↦ Nat.prime_of_mem_primeFactors hp) ?_
      intro m hm
      obtain ⟨hmIcc, hmsub⟩ := Finset.mem_filter.mp hm
      exact ⟨by have := (Finset.mem_Icc.mp hmIcc).1; omega, hmsub⟩
    have hfactor2 : ∑ k₂ ∈ S'_A, (1 : ℝ) / (k₂ : ℝ) ≤ G := by
      let rad (k : ℕ) : ℕ := ∏ p ∈ k.primeFactors, p
      have hrad_mem : ∀ k ∈ S'_A, rad k ∈ 𝒟 := by
        intro k hk
        obtain ⟨hkIcc, hkcop⟩ := Finset.mem_filter.mp hk
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hkIcc).1
        have hkD : k ≤ D := (Finset.mem_Icc.mp hkIcc).2
        have hdvd : rad k ∣ k := Nat.prod_primeFactors_dvd k
        have hpos : 1 ≤ rad k := Nat.pos_of_dvd_of_pos hdvd hk1
        have hsq : Squarefree (rad k) := by
          refine Nat.squarefree_iff_prime_squarefree.mpr fun p hp hp2 ↦ ?_
          have hrad_ne : rad k ≠ 0 := by omega
          -- Every prime divides rad k at most once because factors are distinct primes.
          have hval : (rad k).factorization p ≤ 1 := by
            dsimp only [rad]
            rw [Nat.factorization_prod (fun q hq ↦ (Nat.prime_of_mem_primeFactors hq).ne_zero),
              Finsupp.finsetSum_apply]
            calc ∑ q ∈ k.primeFactors, q.factorization p
                = ∑ q ∈ k.primeFactors, (if q = p then 1 else 0) := by
                  refine Finset.sum_congr rfl fun q hq ↦ ?_
                  have hqP : q.Prime := Nat.prime_of_mem_primeFactors hq
                  by_cases hqp : q = p
                  · subst hqp; simp [hqP.factorization_self]
                  · simp only [hqp, ↓reduceIte]
                    exact Nat.factorization_eq_zero_of_not_dvd
                      (by rwa [Nat.prime_dvd_prime_iff_eq hp hqP, eq_comm])
              _ ≤ 1 := by
                  rw [Finset.sum_ite_eq']
                  split_ifs <;> omega
          have hge2 : 2 ≤ (rad k).factorization p := by
            rw [← sq] at hp2
            exact (hp.pow_dvd_iff_le_factorization hrad_ne).mp hp2
          omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, (Nat.le_of_dvd hk1 hdvd).trans hkD⟩,
          hsq, hkcop.coprime_dvd_left hdvd⟩
      have hgroup : ∑ k₂ ∈ S'_A, (1 : ℝ) / (k₂ : ℝ) =
          ∑ m ∈ 𝒟, ∑ k₂ ∈ S'_A.filter (fun k ↦ rad k = m), (1 : ℝ) / (k₂ : ℝ) := by
        rw [← Finset.sum_fiberwise_of_maps_to hrad_mem]
      rw [hgroup]
      refine Finset.sum_le_sum fun m hm ↦ ?_
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
      have hm0 : m ≠ 0 := by omega
      let Bset := (S'_A.filter (fun k ↦ rad k = m)).image (fun k ↦ k / m)
      have hsum_eq : ∑ k₂ ∈ S'_A.filter (fun k ↦ rad k = m), (1 : ℝ) / (k₂ : ℝ) =
          ((1 : ℝ) / (m : ℝ)) * ∑ b ∈ Bset, (1 : ℝ) / (b : ℝ) := by
        rw [Finset.mul_sum]
        symm
        refine Finset.sum_nbij (fun b ↦ m * b) ?_ ?_ ?_ ?_
        · intro b hb
          obtain ⟨k₂, hk₂, rfl⟩ := Finset.mem_image.mp hb
          have hrad_eq : rad k₂ = m := (Finset.mem_filter.mp hk₂).2
          have hdvd : m ∣ k₂ := hrad_eq ▸ Nat.prod_primeFactors_dvd k₂
          rwa [Nat.mul_div_cancel' hdvd]
        · intro b₁ _ b₂ _ h; exact Nat.eq_of_mul_eq_mul_left hm1 h
        · intro k₂ hk₂
          have hrad_eq : rad k₂ = m := (Finset.mem_filter.mp hk₂).2
          have hdvd : m ∣ k₂ := hrad_eq ▸ Nat.prod_primeFactors_dvd k₂
          exact ⟨k₂ / m, Finset.mem_image_of_mem _ hk₂, Nat.mul_div_cancel' hdvd⟩
        · intro b _
          rw [Nat.cast_mul, one_div_mul_one_div]
      rw [hsum_eq]
      have hBbound : ∑ b ∈ Bset, (1 : ℝ) / (b : ℝ) ≤ (m : ℝ) / (Nat.totient m : ℝ) := by
        rw [← prod_one_sub_inv_eq_div_totient hm0]
        refine sum_inv_le_prod_one_sub_inv (fun p hp ↦ Nat.prime_of_mem_primeFactors hp) ?_
        intro b hb
        obtain ⟨k₂, hk₂, rfl⟩ := Finset.mem_image.mp hb
        have hk₂S : k₂ ∈ S'_A := (Finset.mem_filter.mp hk₂).1
        have hk₂1 : 1 ≤ k₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk₂S).1).1
        have hrad_eq : rad k₂ = m := (Finset.mem_filter.mp hk₂).2
        have hdvd : m ∣ k₂ := hrad_eq ▸ Nat.prod_primeFactors_dvd k₂
        have hb0 : k₂ / m ≠ 0 := by
          have : 1 ≤ k₂ / m := Nat.div_pos (Nat.le_of_dvd hk₂1 hdvd) hm1
          omega
        refine ⟨hb0, ?_⟩
        intro p hp
        have hpP : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hpk₂ : p ∣ k₂ := (Nat.dvd_of_mem_primeFactors hp).trans (Nat.div_dvd_of_dvd hdvd)
        have hpmem : p ∈ k₂.primeFactors := Nat.mem_primeFactors.mpr ⟨hpP, hpk₂, by omega⟩
        have hprad : p ∣ rad k₂ := Finset.dvd_prod_of_mem _ hpmem
        rw [hrad_eq] at hprad
        exact Nat.mem_primeFactors.mpr ⟨hpP, hprad, hm0⟩
      calc ((1 : ℝ) / (m : ℝ)) * ∑ b ∈ Bset, (1 : ℝ) / (b : ℝ)
          ≤ ((1 : ℝ) / (m : ℝ)) * ((m : ℝ) / (Nat.totient m : ℝ)) := by gcongr
        _ = (1 : ℝ) / (Nat.totient m : ℝ) := by
            have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
            field_simp
    have htotA_pos : (0 : ℝ) < (Nat.totient A : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr hA
    have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
    have hcomb : Real.log ((D : ℝ) + 1) ≤ ((A : ℝ) / (Nat.totient A : ℝ)) * G := by
      calc Real.log ((D : ℝ) + 1)
          ≤ ∑ k ∈ Finset.Icc 1 D, (1 : ℝ) / (k : ℝ) := hharm
        _ ≤ (∑ k₁ ∈ S_A, (1 : ℝ) / (k₁ : ℝ)) * (∑ k₂ ∈ S'_A, (1 : ℝ) / (k₂ : ℝ)) := hprod_bound
        _ ≤ ((A : ℝ) / (Nat.totient A : ℝ)) * G :=
            mul_le_mul hfactor1 hfactor2 (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
    calc ((Nat.totient A : ℝ) / (A : ℝ)) * Real.log ((D : ℝ) + 1)
        ≤ ((Nat.totient A : ℝ) / (A : ℝ)) * (((A : ℝ) / (Nat.totient A : ℝ)) * G) := by gcongr
      _ = G := by field_simp
  -- Define optimal Selberg weights y_d and λ_m.
  let y (d : ℕ) : ℝ := ((μ d : ℤ) : ℝ) / (G * (Nat.totient d : ℝ))
  let lam (m : ℕ) : ℝ :=
    (m : ℝ) * ∑ r ∈ 𝒟.filter (fun r ↦ m ∣ r), ((μ (r / m) : ℤ) : ℝ) * y r
  -- Property 1: for all d ∈ 𝒟, ∑_{m ∈ 𝒟, d ∣ m} lam m / m = y d.
  have hsum_lam : ∀ d ∈ 𝒟, ∑ m ∈ 𝒟.filter (fun m ↦ d ∣ m), lam m / (m : ℝ) = y d := by
    intro d hd
    have h1 : ∀ m ∈ 𝒟.filter (fun m ↦ d ∣ m),
        lam m / (m : ℝ) = ∑ r ∈ 𝒟.filter (fun r ↦ m ∣ r), ((μ (r / m) : ℤ) : ℝ) * y r := by
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1).1
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
      dsimp only [lam]
      field_simp
    rw [Finset.sum_congr rfl h1]
    -- Swap sums over m and r.
    have hswap : ∑ m ∈ 𝒟.filter (fun m ↦ d ∣ m),
          ∑ r ∈ 𝒟.filter (fun r ↦ m ∣ r), ((μ (r / m) : ℤ) : ℝ) * y r =
        ∑ r ∈ 𝒟.filter (fun r ↦ d ∣ r),
          y r * ∑ m ∈ 𝒟.filter (fun m ↦ d ∣ m ∧ m ∣ r), ((μ (r / m) : ℤ) : ℝ) := by
      have hL : ∀ m ∈ 𝒟.filter (fun m ↦ d ∣ m),
          ∑ r ∈ 𝒟.filter (fun r ↦ m ∣ r), ((μ (r / m) : ℤ) : ℝ) * y r =
            ∑ r ∈ 𝒟.filter (fun r ↦ d ∣ r),
              if m ∣ r then ((μ (r / m) : ℤ) : ℝ) * y r else 0 := by
        intro m hm
        have hdm : d ∣ m := (Finset.mem_filter.mp hm).2
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
        ext r
        simp only [Finset.mem_filter]
        exact ⟨fun ⟨hr, hmr⟩ ↦ ⟨⟨hr, hdm.trans hmr⟩, hmr⟩, fun ⟨⟨hr, _⟩, hmr⟩ ↦ ⟨hr, hmr⟩⟩
      rw [Finset.sum_congr rfl hL, Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun m _ ↦ by ring)
      ext m
      simp only [Finset.mem_filter]
      tauto
    rw [hswap]
    have hinner : ∀ r ∈ 𝒟.filter (fun r ↦ d ∣ r),
        ∑ m ∈ 𝒟.filter (fun m ↦ d ∣ m ∧ m ∣ r), ((μ (r / m) : ℤ) : ℝ) =
          if r = d then 1 else 0 := by
      intro r hr
      have hr𝒟 : r ∈ 𝒟 := (Finset.mem_filter.mp hr).1
      have hdr : d ∣ r := (Finset.mem_filter.mp hr).2
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr𝒟).1).1
      let q := r / d
      have hq_mul : d * q = r := Nat.mul_div_cancel' hdr
      have hq1 : 1 ≤ q := Nat.div_pos (Nat.le_of_dvd hr1 hdr) hd1
      -- Biject {m ∈ 𝒟 | d ∣ m ∧ m ∣ r} with q.divisors via m ↦ r / m.
      have hbij : ∑ m ∈ 𝒟.filter (fun m ↦ d ∣ m ∧ m ∣ r), ((μ (r / m) : ℤ) : ℝ) =
          ∑ k ∈ q.divisors, ((μ k : ℤ) : ℝ) := by
        refine Finset.sum_nbij (fun m ↦ r / m) ?_ ?_ ?_ (fun _ _ ↦ rfl)
        · intro m hm
          obtain ⟨_, hdm, hmr⟩ := Finset.mem_filter.mp hm
          rw [Nat.mem_divisors]
          refine ⟨?_, by omega⟩
          have hm1 : 0 < m := Nat.pos_of_dvd_of_pos hmr hr1
          obtain ⟨a, ha⟩ := hdm
          obtain ⟨b, hb⟩ := hmr
          have hrm : r / m = b := by
            rw [hb, Nat.mul_div_cancel_left b hm1]
          rw [hrm]
          refine ⟨a, ?_⟩
          have : d * q = d * (a * b) := by rw [hq_mul, hb, ha]; ring
          have := Nat.eq_of_mul_eq_mul_left hd1 this
          linarith
        · intro m₁ hm₁ m₂ hm₂ hEq
          dsimp only at hEq
          have h1 : m₁ ∣ r := (Finset.mem_filter.mp hm₁).2.2
          have h2 : m₂ ∣ r := (Finset.mem_filter.mp hm₂).2.2
          have hpos : 0 < r / m₁ := Nat.div_pos (Nat.le_of_dvd hr1 h1)
            (Nat.pos_of_dvd_of_pos h1 hr1)
          have hmul1 := Nat.mul_div_cancel' h1
          have hmul2 := Nat.mul_div_cancel' h2
          rw [← hEq] at hmul2
          exact Nat.eq_of_mul_eq_mul_right hpos (hmul1.trans hmul2.symm)
        · intro k hk
          have hkq : k ∣ q := (Nat.mem_divisors.mp hk).1
          have hkpos : 1 ≤ k := Nat.pos_of_dvd_of_pos hkq hq1
          let m := d * (q / k)
          have hmk : m * k = r := by
            calc d * (q / k) * k = d * (q / k * k) := by ring
              _ = d * q := by rw [Nat.div_mul_cancel hkq]
              _ = r := hq_mul
          have hmr : m ∣ r := ⟨k, hmk.symm⟩
          have hdm : d ∣ m := dvd_mul_right d _
          refine ⟨m, Finset.mem_filter.mpr ⟨h𝒟_dvd_closed hr𝒟 hmr, hdm, hmr⟩, ?_⟩
          have hmpos : 0 < m := Nat.pos_of_dvd_of_pos hmr hr1
          dsimp only
          rw [← hmk, Nat.mul_div_cancel_left k hmpos]
      rw [hbij]
      have hmoeb : (∑ k ∈ q.divisors, μ k : ℤ) = if q = 1 then 1 else 0 := by
        have h := congr_arg (fun f : ArithmeticFunction ℤ ↦ f q) ArithmeticFunction.moebius_mul_coe_zeta
        simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h
        rw [← h]
        refine Finset.sum_nbij (fun k ↦ (k, q / k)) ?_ ?_ ?_ ?_
        · intro k hk
          have hkq := (Nat.mem_divisors.mp hk).1
          exact Nat.mem_divisorsAntidiagonal.mpr ⟨Nat.mul_div_cancel' hkq, by omega⟩
        · intro k₁ _ k₂ _ hEq; exact congr_arg Prod.fst hEq
        · intro x hx
          obtain ⟨hxmul, hq0⟩ := Nat.mem_divisorsAntidiagonal.mp hx
          have hx1pos : 0 < x.1 := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hxmul; exact hq0 hxmul.symm
          refine ⟨x.1, Nat.mem_divisors.mpr ⟨⟨x.2, hxmul.symm⟩, hq0⟩, ?_⟩
          ext
          · rfl
          · dsimp; rw [← hxmul, Nat.mul_div_cancel_left _ hx1pos]
        · intro k hk
          have hkq := (Nat.mem_divisors.mp hk).1
          have hkpos : 0 < k := Nat.pos_of_dvd_of_pos hkq hq1
          have hqdiv_ne : q / k ≠ 0 := by
            have : 1 ≤ q / k := Nat.div_pos (Nat.le_of_dvd hq1 hkq) hkpos
            omega
          simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hqdiv_ne]
      have hmoebR : ∑ k ∈ q.divisors, ((μ k : ℤ) : ℝ) = if q = 1 then 1 else 0 := by
        have : ((∑ k ∈ q.divisors, μ k : ℤ) : ℝ) = ((if q = 1 then (1 : ℤ) else 0) : ℝ) := by
          exact_mod_cast hmoeb
        push_cast at this
        simpa [apply_ite] using this
      rw [hmoebR]
      have hq_iff : q = 1 ↔ r = d := by
        constructor
        · intro h; rw [← hq_mul, h, mul_one]
        · intro h
          have : d * q = d * 1 := by rw [hq_mul, h, mul_one]
          exact Nat.eq_of_mul_eq_mul_left hd1 this
      simp [hq_iff]
    calc ∑ r ∈ 𝒟.filter (fun r ↦ d ∣ r),
          y r * ∑ m ∈ 𝒟.filter (fun m ↦ d ∣ m ∧ m ∣ r), ((μ (r / m) : ℤ) : ℝ)
        = ∑ r ∈ 𝒟.filter (fun r ↦ d ∣ r), y r * (if r = d then 1 else 0) :=
          Finset.sum_congr rfl fun r hr ↦ by rw [hinner r hr]
      _ = ∑ r ∈ 𝒟.filter (fun r ↦ d ∣ r), if r = d then y r else 0 :=
          Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> ring
      _ = y d := by
          rw [Finset.sum_ite_eq']
          simp [hd]
  -- Property 2: lam 1 = 1.
  have hlam_one : lam 1 = 1 := by
    dsimp only [lam, y]
    rw [Nat.cast_one, one_mul]
    have hfilt : 𝒟.filter (fun r ↦ 1 ∣ r) = 𝒟 := by
      ext r; simp
    rw [hfilt]
    have hterm : ∀ r ∈ 𝒟,
        ((μ (r / 1) : ℤ) : ℝ) * (((μ r : ℤ) : ℝ) / (G * (Nat.totient r : ℝ))) =
          (1 / G) * ((1 : ℝ) / (Nat.totient r : ℝ)) := by
      intro r hr
      have hsq : Squarefree r := (Finset.mem_filter.mp hr).2.1
      have hmu2 : ((μ r : ℤ) : ℝ) * ((μ r : ℤ) : ℝ) = 1 := by
        have h := ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsq
        have hR : ((μ r : ℤ) : ℝ) ^ 2 = 1 := by exact_mod_cast h
        linarith [sq ((μ r : ℤ) : ℝ)]
      rw [Nat.div_one]
      calc ((μ r : ℤ) : ℝ) * (((μ r : ℤ) : ℝ) / (G * (Nat.totient r : ℝ)))
          = (((μ r : ℤ) : ℝ) * ((μ r : ℤ) : ℝ)) / (G * (Nat.totient r : ℝ)) := by ring
        _ = 1 / (G * (Nat.totient r : ℝ)) := by rw [hmu2]
        _ = (1 / G) * ((1 : ℝ) / (Nat.totient r : ℝ)) := by ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    change (1 / G) * G = 1
    field_simp
  -- Property 3: |lam m| ≤ 1 for all m ∈ 𝒟.
  have hlam_abs : ∀ m ∈ 𝒟, |lam m| ≤ 1 := by
    intro m hm
    obtain ⟨hmIcc, hmsq, hmcop⟩ := Finset.mem_filter.mp hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hmIcc).1
    have hphi_m_pos : (0 : ℝ) < (Nat.totient m : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr hm1
    -- Rewrite lam m via r = m * e.
    let Eset := 𝒟.filter (fun e ↦ m * e ≤ D ∧ Nat.Coprime m e)
    have hlam_eq : lam m =
        ((μ m : ℤ) : ℝ) * ((m : ℝ) / (G * (Nat.totient m : ℝ))) *
          ∑ e ∈ Eset, (1 : ℝ) / (Nat.totient e : ℝ) := by
      dsimp only [lam, y]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_nbij (fun r ↦ r / m) ?_ ?_ ?_ ?_
      · intro r hr
        have hr𝒟 : r ∈ 𝒟 := (Finset.mem_filter.mp hr).1
        have hmr : m ∣ r := (Finset.mem_filter.mp hr).2
        have hrsq : Squarefree r := (Finset.mem_filter.mp hr𝒟).2.1
        have hrD : r ≤ D := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr𝒟).1).2
        have hme : m * (r / m) = r := Nat.mul_div_cancel' hmr
        have hcop_me : Nat.Coprime m (r / m) := by
          refine Nat.coprime_of_dvd fun p hp hpm hpe ↦ ?_
          have hp2 : p * p ∣ r := hme ▸ mul_dvd_mul hpm hpe
          exact hp.not_isUnit (hrsq p hp2)
        exact Finset.mem_filter.mpr ⟨h𝒟_dvd_closed hr𝒟 (Nat.div_dvd_of_dvd hmr),
          hme.le.trans hrD, hcop_me⟩
      · intro r₁ hr₁ r₂ hr₂ hEq
        dsimp only at hEq
        have h1 := Nat.mul_div_cancel' (Finset.mem_filter.mp hr₁).2
        have h2 := Nat.mul_div_cancel' (Finset.mem_filter.mp hr₂).2
        rw [← h1, ← h2, hEq]
      · intro e he
        obtain ⟨he𝒟, hmeD, hcop_me⟩ := Finset.mem_filter.mp he
        obtain ⟨heIcc, hesq, hecop⟩ := Finset.mem_filter.mp he𝒟
        have he1 : 1 ≤ e := (Finset.mem_Icc.mp heIcc).1
        have hme1 : 1 ≤ m * e := Nat.mul_pos hm1 he1
        have hmesq : Squarefree (m * e) := (Nat.squarefree_mul hcop_me).mpr ⟨hmsq, hesq⟩
        have hmecop : Nat.Coprime (m * e) A := hmcop.mul_left hecop
        refine ⟨m * e, Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hme1, hmeD⟩, hmesq, hmecop⟩,
            dvd_mul_right m e⟩, Nat.mul_div_cancel_left e hm1⟩
      · intro r hr
        have hr𝒟 : r ∈ 𝒟 := (Finset.mem_filter.mp hr).1
        have hmr : m ∣ r := (Finset.mem_filter.mp hr).2
        have hrsq : Squarefree r := (Finset.mem_filter.mp hr𝒟).2.1
        let e := r / m
        have hme : m * e = r := Nat.mul_div_cancel' hmr
        have hcop_me : Nat.Coprime m e := by
          refine Nat.coprime_of_dvd fun p hp hpm hpe ↦ ?_
          have hp2 : p * p ∣ r := hme ▸ mul_dvd_mul hpm hpe
          exact hp.not_isUnit (hrsq p hp2)
        have hesq : Squarefree e := hrsq.squarefree_of_dvd (Nat.div_dvd_of_dvd hmr)
        have hmu_r : μ r = μ m * μ e := by
          rw [← hme]
          exact ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_me
        have hmu_e2 : ((μ e : ℤ) : ℝ) * ((μ e : ℤ) : ℝ) = 1 := by
          have h := ArithmeticFunction.moebius_sq_eq_one_of_squarefree hesq
          have hR : ((μ e : ℤ) : ℝ) ^ 2 = 1 := by exact_mod_cast h
          linarith [sq ((μ e : ℤ) : ℝ)]
        have htot_r : Nat.totient r = Nat.totient m * Nat.totient e := by
          rw [← hme]; exact Nat.totient_mul hcop_me
        have hmu_rR : ((μ r : ℤ) : ℝ) = ((μ m : ℤ) : ℝ) * ((μ e : ℤ) : ℝ) := by
          exact_mod_cast hmu_r
        have htot_rR : (Nat.totient r : ℝ) = (Nat.totient m : ℝ) * (Nat.totient e : ℝ) := by
          exact_mod_cast htot_r
        change (m : ℝ) * (((μ e : ℤ) : ℝ) * (((μ r : ℤ) : ℝ) / (G * (Nat.totient r : ℝ)))) = _
        rw [hmu_rR, htot_rR]
        calc (m : ℝ) * (((μ e : ℤ) : ℝ) * (((μ m : ℤ) : ℝ) * ((μ e : ℤ) : ℝ) /
              (G * ((Nat.totient m : ℝ) * (Nat.totient e : ℝ)))))
            = ((μ m : ℤ) : ℝ) * (((μ e : ℤ) : ℝ) * ((μ e : ℤ) : ℝ)) *
                ((m : ℝ) / (G * (Nat.totient m : ℝ))) * ((1 : ℝ) / (Nat.totient e : ℝ)) := by ring
          _ = ((μ m : ℤ) : ℝ) * ((m : ℝ) / (G * (Nat.totient m : ℝ))) *
                ((1 : ℝ) / (Nat.totient e : ℝ)) := by rw [hmu_e2, mul_one]
    rw [hlam_eq]
    have hmu_abs : |((μ m : ℤ) : ℝ)| = 1 := by
      have h := ArithmeticFunction.abs_moebius_eq_one_of_squarefree hmsq
      exact_mod_cast h
    have hsumE_nn : (0 : ℝ) ≤ ∑ e ∈ Eset, (1 : ℝ) / (Nat.totient e : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    rw [abs_mul, abs_mul, hmu_abs, one_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) / (G * (Nat.totient m : ℝ))),
      abs_of_nonneg hsumE_nn]
    rw [show (m : ℝ) / (G * (Nat.totient m : ℝ)) * ∑ e ∈ Eset, (1 : ℝ) / (Nat.totient e : ℝ) =
      (1 / G) * (((m : ℝ) / (Nat.totient m : ℝ)) * ∑ e ∈ Eset, (1 : ℝ) / (Nat.totient e : ℝ)) by ring]
    rw [div_totient_eq_sum_divisors_inv_totient hmsq]
    -- Show (∑ r ∈ m.divisors, 1/φ(r)) * (∑ e ∈ Eset, 1/φ(e)) ≤ G via (r, e) ↦ r * e.
    have hprod_le_G : (∑ r ∈ m.divisors, (1 : ℝ) / (Nat.totient r : ℝ)) *
        (∑ e ∈ Eset, (1 : ℝ) / (Nat.totient e : ℝ)) ≤ G := by
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_product']
      let mulMap : ℕ × ℕ → ℕ := fun p ↦ p.1 * p.2
      have hinj : ∀ p₁ ∈ m.divisors ×ˢ Eset, ∀ p₂ ∈ m.divisors ×ˢ Eset,
          mulMap p₁ = mulMap p₂ → p₁ = p₂ := by
        intro p₁ hp₁ p₂ hp₂ hEq
        obtain ⟨hr₁, he₁⟩ := Finset.mem_product.mp hp₁
        obtain ⟨hr₂, he₂⟩ := Finset.mem_product.mp hp₂
        have hr₁m : p₁.1 ∣ m := (Nat.mem_divisors.mp hr₁).1
        have hr₂m : p₂.1 ∣ m := (Nat.mem_divisors.mp hr₂).1
        have hcop₁ : Nat.Coprime m p₁.2 := (Finset.mem_filter.mp he₁).2.2
        have hcop₂ : Nat.Coprime m p₂.2 := (Finset.mem_filter.mp he₂).2.2
        have hgcd1 : Nat.gcd (p₁.1 * p₁.2) m = p₁.1 := by
          rw [Nat.Coprime.gcd_mul_right_cancel p₁.1 hcop₁.symm, Nat.gcd_eq_left hr₁m]
        have hgcd2 : Nat.gcd (p₂.1 * p₂.2) m = p₂.1 := by
          rw [Nat.Coprime.gcd_mul_right_cancel p₂.1 hcop₂.symm, Nat.gcd_eq_left hr₂m]
        dsimp only [mulMap] at hEq
        have hf1 : p₁.1 = p₂.1 := by rw [← hgcd1, ← hgcd2]; exact congr_arg (Nat.gcd · m) hEq
        have hr₁pos : 0 < p₁.1 := Nat.pos_of_dvd_of_pos hr₁m hm1
        have hf2 : p₁.2 = p₂.2 := Nat.eq_of_mul_eq_mul_left hr₁pos (hf1 ▸ hEq)
        exact Prod.ext hf1 hf2
      have hmaps : ∀ p ∈ m.divisors ×ˢ Eset, mulMap p ∈ 𝒟 := by
        intro p hp
        obtain ⟨hr, he⟩ := Finset.mem_product.mp hp
        obtain ⟨he𝒟, hmeD, hcop_me⟩ := Finset.mem_filter.mp he
        obtain ⟨heIcc, hesq, hecop⟩ := Finset.mem_filter.mp he𝒟
        have hrm : p.1 ∣ m := (Nat.mem_divisors.mp hr).1
        have hr1 : 1 ≤ p.1 := Nat.pos_of_dvd_of_pos hrm hm1
        have hr_le : p.1 ≤ m := Nat.le_of_dvd hm1 hrm
        have he1 : 1 ≤ p.2 := (Finset.mem_Icc.mp heIcc).1
        have hcop_re : Nat.Coprime p.1 p.2 := hcop_me.coprime_dvd_left hrm
        have hrsq : Squarefree p.1 := hmsq.squarefree_of_dvd hrm
        have hsq : Squarefree (p.1 * p.2) := (Nat.squarefree_mul hcop_re).mpr ⟨hrsq, hesq⟩
        have hcopA : Nat.Coprime (p.1 * p.2) A := (hmcop.coprime_dvd_left hrm).mul_left hecop
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hr1 he1,
          (Nat.mul_le_mul_right p.2 hr_le).trans hmeD⟩, hsq, hcopA⟩
      calc ∑ p ∈ m.divisors ×ˢ Eset, ((1 : ℝ) / (Nat.totient p.1 : ℝ)) * ((1 : ℝ) / (Nat.totient p.2 : ℝ))
          = ∑ p ∈ m.divisors ×ˢ Eset, (1 : ℝ) / (Nat.totient (mulMap p) : ℝ) := by
            refine Finset.sum_congr rfl fun p hp ↦ ?_
            obtain ⟨hr, he⟩ := Finset.mem_product.mp hp
            have hrm : p.1 ∣ m := (Nat.mem_divisors.mp hr).1
            have hcop_re : Nat.Coprime p.1 p.2 := (Finset.mem_filter.mp he).2.2.coprime_dvd_left hrm
            simp only [mulMap, Nat.totient_mul hcop_re, Nat.cast_mul, one_div_mul_one_div]
        _ = ∑ d ∈ (m.divisors ×ˢ Eset).image mulMap, (1 : ℝ) / (Nat.totient d : ℝ) :=
            (Finset.sum_image (f := fun d : ℕ ↦ (1 : ℝ) / (Nat.totient d : ℝ))
              (fun a ha b hb h ↦ hinj a (Finset.mem_coe.mp ha) b (Finset.mem_coe.mp hb) h)).symm
        _ ≤ ∑ d ∈ 𝒟, (1 : ℝ) / (Nat.totient d : ℝ) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
            intro d hd
            obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hd
            exact hmaps p hp
    calc (1 / G) * ((∑ r ∈ m.divisors, (1 : ℝ) / (Nat.totient r : ℝ)) *
          (∑ e ∈ Eset, (1 : ℝ) / (Nat.totient e : ℝ)))
        ≤ (1 / G) * G := by gcongr
      _ = 1 := by field_simp
  -- Split primes u ∈ range U into A * u + C ≤ D and A * u + C > D.
  let P_le := (Finset.range U).filter (fun u ↦ (A * u + C).Prime ∧ A * u + C ≤ D)
  let P_gt := (Finset.range U).filter (fun u ↦ (A * u + C).Prime ∧ D < A * u + C)
  have hcard_split : (((Finset.range U).filter (fun u ↦ (A * u + C).Prime)).card : ℝ) =
      (P_le.card : ℝ) + (P_gt.card : ℝ) := by
    have hdisj : Disjoint P_le P_gt := by
      rw [Finset.disjoint_filter]
      intro u _ h1 h2; omega
    have hunion : (Finset.range U).filter (fun u ↦ (A * u + C).Prime) = P_le ∪ P_gt := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_union, P_le, P_gt]
      constructor
      · rintro ⟨hu, hP⟩
        by_cases h : A * u + C ≤ D
        · exact Or.inl ⟨hu, hP, h⟩
        · exact Or.inr ⟨hu, hP, by omega⟩
      · rintro (⟨hu, hP, _⟩ | ⟨hu, hP, _⟩) <;> exact ⟨hu, hP⟩
    rw [hunion, Finset.card_union_of_disjoint hdisj, Nat.cast_add]
  have hP_le : (P_le.card : ℝ) ≤ (D : ℝ) := by
    have hnat : P_le.card ≤ (Finset.Icc 1 D).card := by
      refine Finset.card_le_card_of_injOn (fun u ↦ A * u + C) ?_ ?_
      · intro u hu
        obtain ⟨_, hP, hle⟩ := Finset.mem_filter.mp hu
        exact Finset.mem_Icc.mpr ⟨hP.one_le, hle⟩
      · intro u₁ _ u₂ _ hEq
        dsimp only at hEq
        have : A * u₁ = A * u₂ := by omega
        exact Nat.eq_of_mul_eq_mul_left hA this
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using (show (P_le.card : ℝ) ≤ ((Finset.Icc 1 D).card : ℝ) by exact_mod_cast hnat)
  -- Selberg quadratic form bound on P_gt.
  have hP_gt : (P_gt.card : ℝ) ≤ (U : ℝ) / G + (D : ℝ) ^ 2 := by
    have h1 : (P_gt.card : ℝ) ≤
        ∑ u ∈ Finset.range U, (∑ m ∈ 𝒟.filter (fun m ↦ m ∣ A * u + C), lam m) ^ 2 := by
      have hgt_eq : (P_gt.card : ℝ) = ∑ _u ∈ P_gt, (1 : ℝ) := by simp
      rw [hgt_eq]
      calc ∑ _u ∈ P_gt, (1 : ℝ)
          = ∑ u ∈ P_gt, (∑ m ∈ 𝒟.filter (fun m ↦ m ∣ A * u + C), lam m) ^ 2 := by
            refine Finset.sum_congr rfl fun u hu ↦ ?_
            obtain ⟨_, hP, hgt⟩ := Finset.mem_filter.mp hu
            have hfilt : 𝒟.filter (fun m ↦ m ∣ A * u + C) = {1} := by
              ext m
              simp only [Finset.mem_filter, Finset.mem_singleton]
              constructor
              · rintro ⟨hm𝒟, hmdvd⟩
                rcases hP.eq_one_or_self_of_dvd m hmdvd with rfl | rfl
                · rfl
                · have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm𝒟).1).2
                  omega
              · rintro rfl
                exact ⟨h1𝒟, one_dvd _⟩
            rw [hfilt, Finset.sum_singleton, hlam_one, one_pow]
        _ ≤ ∑ u ∈ Finset.range U, (∑ m ∈ 𝒟.filter (fun m ↦ m ∣ A * u + C), lam m) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ ↦ sq_nonneg _)
    -- Expand square and swap sums.
    have hexp : ∑ u ∈ Finset.range U, (∑ m ∈ 𝒟.filter (fun m ↦ m ∣ A * u + C), lam m) ^ 2 =
        ∑ m₁ ∈ 𝒟, ∑ m₂ ∈ 𝒟, lam m₁ * lam m₂ *
          (((Finset.range U).filter (fun u ↦ Nat.lcm m₁ m₂ ∣ A * u + C)).card : ℝ) := by
      have hsq : ∀ u ∈ Finset.range U,
          (∑ m ∈ 𝒟.filter (fun m ↦ m ∣ A * u + C), lam m) ^ 2 =
            ∑ m₁ ∈ 𝒟, ∑ m₂ ∈ 𝒟,
              if Nat.lcm m₁ m₂ ∣ A * u + C then lam m₁ * lam m₂ else 0 := by
        intro u _
        rw [sq, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_filter (s := 𝒟)]
        refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
        by_cases h1d : m₁ ∣ A * u + C
        · simp only [h1d, ↓reduceIte]
          rw [Finset.sum_filter (s := 𝒟)]
          refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
          simp [Nat.lcm_dvd_iff, h1d]
        · simp only [h1d, ↓reduceIte]
          symm
          refine Finset.sum_eq_zero fun m₂ _ ↦ ?_
          have : ¬ Nat.lcm m₁ m₂ ∣ A * u + C := fun h ↦ h1d ((Nat.dvd_lcm_left m₁ m₂).trans h)
          simp [this]
      rw [Finset.sum_congr rfl hsq, Finset.sum_comm]
      refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    -- Bound main term + remainder term.
    have hsplit_main : ∑ m₁ ∈ 𝒟, ∑ m₂ ∈ 𝒟, lam m₁ * lam m₂ *
          (((Finset.range U).filter (fun u ↦ Nat.lcm m₁ m₂ ∣ A * u + C)).card : ℝ) ≤
        (U : ℝ) * (∑ m₁ ∈ 𝒟, ∑ m₂ ∈ 𝒟, lam m₁ * lam m₂ / (Nat.lcm m₁ m₂ : ℝ)) +
        (∑ m₁ ∈ 𝒟, ∑ m₂ ∈ 𝒟, (1 : ℝ)) := by
      rw [Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun m₁ hm₁ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun m₂ hm₂ ↦ ?_
      have hm₁1 : 1 ≤ m₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm₁).1).1
      have hm₂1 : 1 ≤ m₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm₂).1).1
      have hL1 : 1 ≤ Nat.lcm m₁ m₂ := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
      have hcop1 : Nat.Coprime m₁ A := (Finset.mem_filter.mp hm₁).2.2
      have hcop2 : Nat.Coprime m₂ A := (Finset.mem_filter.mp hm₂).2.2
      have hcopL : Nat.Coprime A (Nat.lcm m₁ m₂) := by
        rw [Nat.coprime_comm]
        exact (hcop1.mul_left hcop2).coprime_dvd_left (Nat.lcm_dvd_mul m₁ m₂)
      have herr := card_ap_mod_abs_sub_le_one (C := C) (U := U) hL1 hcopL
      have hlam_prod : |lam m₁ * lam m₂| ≤ 1 := by
        rw [abs_mul]
        calc |lam m₁| * |lam m₂| ≤ 1 * 1 :=
              mul_le_mul (hlam_abs m₁ hm₁) (hlam_abs m₂ hm₂) (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      have hrem : lam m₁ * lam m₂ *
          ((((Finset.range U).filter (fun u ↦ Nat.lcm m₁ m₂ ∣ A * u + C)).card : ℝ) -
            (U : ℝ) / (Nat.lcm m₁ m₂ : ℝ)) ≤ 1 := by
        calc lam m₁ * lam m₂ *
              ((((Finset.range U).filter (fun u ↦ Nat.lcm m₁ m₂ ∣ A * u + C)).card : ℝ) -
                (U : ℝ) / (Nat.lcm m₁ m₂ : ℝ))
            ≤ |lam m₁ * lam m₂ *
                ((((Finset.range U).filter (fun u ↦ Nat.lcm m₁ m₂ ∣ A * u + C)).card : ℝ) -
                  (U : ℝ) / (Nat.lcm m₁ m₂ : ℝ))| := le_abs_self _
          _ = |lam m₁ * lam m₂| *
                |(((Finset.range U).filter (fun u ↦ Nat.lcm m₁ m₂ ∣ A * u + C)).card : ℝ) -
                  (U : ℝ) / (Nat.lcm m₁ m₂ : ℝ)| := abs_mul _ _
          _ ≤ 1 * 1 := mul_le_mul hlam_prod herr (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      linarith [show (U : ℝ) * (lam m₁ * lam m₂ / (Nat.lcm m₁ m₂ : ℝ)) =
        lam m₁ * lam m₂ * ((U : ℝ) / (Nat.lcm m₁ m₂ : ℝ)) by ring]
    -- Diagonalize the main term to 1 / G.
    have hdiag : ∑ m₁ ∈ 𝒟, ∑ m₂ ∈ 𝒟, lam m₁ * lam m₂ / (Nat.lcm m₁ m₂ : ℝ) = 1 / G := by
      have hterm : ∀ m₁ ∈ 𝒟, ∀ m₂ ∈ 𝒟,
          lam m₁ * lam m₂ / (Nat.lcm m₁ m₂ : ℝ) =
            ∑ d ∈ 𝒟, if d ∣ m₁ ∧ d ∣ m₂ then
              (Nat.totient d : ℝ) * (lam m₁ / (m₁ : ℝ)) * (lam m₂ / (m₂ : ℝ)) else 0 := by
        intro m₁ hm₁ m₂ hm₂
        have hm₁1 : 1 ≤ m₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm₁).1).1
        have hm₂1 : 1 ≤ m₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm₂).1).1
        have hgcd_pos : 1 ≤ Nat.gcd m₁ m₂ := Nat.gcd_pos_of_pos_left m₂ hm₁1
        have hlcm_mul : (Nat.gcd m₁ m₂ : ℝ) * (Nat.lcm m₁ m₂ : ℝ) = (m₁ : ℝ) * (m₂ : ℝ) := by
          exact_mod_cast Nat.gcd_mul_lcm m₁ m₂
        have hlcm_pos : (0 : ℝ) < (Nat.lcm m₁ m₂ : ℝ) := by
          exact_mod_cast Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
        have htot_sum : (Nat.gcd m₁ m₂ : ℝ) =
            ∑ d ∈ (Nat.gcd m₁ m₂).divisors, (Nat.totient d : ℝ) := by
          exact_mod_cast (Nat.sum_totient (Nat.gcd m₁ m₂)).symm
        have hfilt_eq : 𝒟.filter (fun d ↦ d ∣ m₁ ∧ d ∣ m₂) = (Nat.gcd m₁ m₂).divisors := by
          ext d
          simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
          exact ⟨fun ⟨_, h⟩ ↦ ⟨h, by omega⟩,
            fun ⟨h, _⟩ ↦ ⟨h𝒟_dvd_closed hm₁ h.1, h⟩⟩
        rw [← Finset.sum_filter, hfilt_eq]
        calc lam m₁ * lam m₂ / (Nat.lcm m₁ m₂ : ℝ)
            = (Nat.gcd m₁ m₂ : ℝ) * (lam m₁ / (m₁ : ℝ)) * (lam m₂ / (m₂ : ℝ)) := by
              have hm₁_pos : (0 : ℝ) < (m₁ : ℝ) := by exact_mod_cast hm₁1
              have hm₂_pos : (0 : ℝ) < (m₂ : ℝ) := by exact_mod_cast hm₂1
              field_simp
              linear_combination (lam m₁ * lam m₂) * hlcm_mul.symm
          _ = (∑ d ∈ (Nat.gcd m₁ m₂).divisors, (Nat.totient d : ℝ)) *
                (lam m₁ / (m₁ : ℝ)) * (lam m₂ / (m₂ : ℝ)) := by rw [htot_sum]
          _ = ∑ d ∈ (Nat.gcd m₁ m₂).divisors,
                (Nat.totient d : ℝ) * (lam m₁ / (m₁ : ℝ)) * (lam m₂ / (m₂ : ℝ)) := by
              rw [Finset.sum_mul, Finset.sum_mul]
      calc ∑ m₁ ∈ 𝒟, ∑ m₂ ∈ 𝒟, lam m₁ * lam m₂ / (Nat.lcm m₁ m₂ : ℝ)
          = ∑ m₁ ∈ 𝒟, ∑ m₂ ∈ 𝒟, ∑ d ∈ 𝒟,
              if d ∣ m₁ ∧ d ∣ m₂ then
                (Nat.totient d : ℝ) * (lam m₁ / (m₁ : ℝ)) * (lam m₂ / (m₂ : ℝ)) else 0 :=
            Finset.sum_congr rfl fun m₁ hm₁ ↦ Finset.sum_congr rfl fun m₂ hm₂ ↦ hterm m₁ hm₁ m₂ hm₂
        _ = ∑ m₁ ∈ 𝒟, ∑ d ∈ 𝒟, ∑ m₂ ∈ 𝒟,
              if d ∣ m₁ ∧ d ∣ m₂ then
                (Nat.totient d : ℝ) * (lam m₁ / (m₁ : ℝ)) * (lam m₂ / (m₂ : ℝ)) else 0 :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ d ∈ 𝒟, ∑ m₁ ∈ 𝒟, ∑ m₂ ∈ 𝒟,
              if d ∣ m₁ ∧ d ∣ m₂ then
                (Nat.totient d : ℝ) * (lam m₁ / (m₁ : ℝ)) * (lam m₂ / (m₂ : ℝ)) else 0 :=
            Finset.sum_comm
        _ = ∑ d ∈ 𝒟, (Nat.totient d : ℝ) * (y d) ^ 2 := by
            refine Finset.sum_congr rfl fun d hd ↦ ?_
            rw [← hsum_lam d hd, sq, Finset.sum_mul, Finset.mul_sum]
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_filter (s := 𝒟)]
            refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
            by_cases h1 : d ∣ m₁
            · simp only [h1, true_and, ↓reduceIte]
              rw [Finset.sum_filter (s := 𝒟)]
              refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
              by_cases h2 : d ∣ m₂
              · simp only [h2, ↓reduceIte]; ring
              · simp only [h2, ↓reduceIte]
            · simp only [h1, false_and, ↓reduceIte, Finset.sum_const_zero]
        _ = 1 / G := by
            have hterm2 : ∀ d ∈ 𝒟,
                (Nat.totient d : ℝ) * (y d) ^ 2 = (1 / G ^ 2) * ((1 : ℝ) / (Nat.totient d : ℝ)) := by
              intro d hd
              have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
              have hsq : Squarefree d := (Finset.mem_filter.mp hd).2.1
              have hphi_pos : (0 : ℝ) < (Nat.totient d : ℝ) := by
                exact_mod_cast Nat.totient_pos.mpr hd1
              have hmu2 : ((μ d : ℤ) : ℝ) ^ 2 = 1 := by
                exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsq
              dsimp only [y]
              rw [div_pow, hmu2, mul_pow]
              field_simp
            rw [Finset.sum_congr rfl hterm2, ← Finset.mul_sum]
            change (1 / G ^ 2) * G = 1 / G
            field_simp
    have herr_card : (∑ _m₁ ∈ 𝒟, ∑ _m₂ ∈ 𝒟, (1 : ℝ)) ≤ (D : ℝ) ^ 2 := by
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, ← sq]
      have hcardD : (𝒟.card : ℝ) ≤ (D : ℝ) := by
        have hle : 𝒟.card ≤ (Finset.Icc 1 D).card := Finset.card_le_card (Finset.filter_subset _ _)
        simpa only [Nat.card_Icc, Nat.add_sub_cancel] using
          (show (𝒟.card : ℝ) ≤ ((Finset.Icc 1 D).card : ℝ) by exact_mod_cast hle)
      gcongr
    calc (P_gt.card : ℝ)
        ≤ (U : ℝ) * (1 / G) + (D : ℝ) ^ 2 := by
          rw [hexp] at h1
          rw [hdiag] at hsplit_main
          linarith
      _ = (U : ℝ) / G + (D : ℝ) ^ 2 := by ring
  have hlog_pos : 0 < Real.log ((D : ℝ) + 1) := by
    refine Real.log_pos ?_
    have : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    linarith
  have hmain_bound : (U : ℝ) / G ≤
      (U : ℝ) * ((A : ℝ) / (Nat.totient A : ℝ)) / Real.log ((D : ℝ) + 1) := by
    have hphiA_pos : (0 : ℝ) < (Nat.totient A : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hA
    have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
    have hinv : 1 / G ≤ ((A : ℝ) / (Nat.totient A : ℝ)) / Real.log ((D : ℝ) + 1) := by
      rw [div_le_div_iff₀ hG_pos hlog_pos, one_mul]
      calc Real.log ((D : ℝ) + 1)
          = ((A : ℝ) / (Nat.totient A : ℝ)) * (((Nat.totient A : ℝ) / (A : ℝ)) *
              Real.log ((D : ℝ) + 1)) := by field_simp
        _ ≤ ((A : ℝ) / (Nat.totient A : ℝ)) * G := by gcongr
    calc (U : ℝ) / G = (U : ℝ) * (1 / G) := by ring
      _ ≤ (U : ℝ) * (((A : ℝ) / (Nat.totient A : ℝ)) / Real.log ((D : ℝ) + 1)) := by gcongr
      _ = (U : ℝ) * ((A : ℝ) / (Nat.totient A : ℝ)) / Real.log ((D : ℝ) + 1) := by ring
  linarith

/-- Selberg upper bound on the count of `t ∈ [T, 2T)` with `s ∣ A * t + B` and
`(A * t + B) / s` prime, when `Coprime A B`. -/
private lemma selberg_div_ap_count_le {A B T s D : ℕ}
    (hA : 1 ≤ A) (hcopAB : Nat.Coprime A B) (hs : 1 ≤ s) (hD : 2 ≤ D) :
    (((Finset.Ico T (2 * T)).filter
        (fun t ↦ s ∣ A * t + B ∧ ((A * t + B) / s).Prime)).card : ℝ) ≤
      (D : ℝ) + ((T / s + 1 : ℕ) : ℝ) * ((A : ℝ) / (Nat.totient A : ℝ)) /
        Real.log ((D : ℝ) + 1) + (D : ℝ) ^ 2 := by
  let S := (Finset.Ico T (2 * T)).filter (fun t ↦ s ∣ A * t + B ∧ ((A * t + B) / s).Prime)
  by_cases hSempty : S = ∅
  · change (S.card : ℝ) ≤ _
    rw [hSempty, Finset.card_empty, Nat.cast_zero]
    have hlog_pos : 0 < Real.log ((D : ℝ) + 1) := by
      refine Real.log_pos ?_
      have : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
      linarith
    positivity
  · obtain ⟨t₁, ht₁⟩ := Finset.nonempty_iff_ne_empty.mpr hSempty
    -- Take the minimum element t₀ of S.
    let t₀ := S.min' (Finset.nonempty_iff_ne_empty.mpr hSempty)
    have ht₀_mem : t₀ ∈ S := Finset.min'_mem S _
    have ht₀_Ico := (Finset.mem_filter.mp ht₀_mem).1
    have ht₀_dvd : s ∣ A * t₀ + B := (Finset.mem_filter.mp ht₀_mem).2.1
    have ht₀_ge : T ≤ t₀ := (Finset.mem_Ico.mp ht₀_Ico).1
    -- Show Coprime A s (otherwise gcd A s divides B, contradicting Coprime A B).
    have hcopAs : Nat.Coprime A s := by
      refine Nat.coprime_of_dvd fun p hp hpA hps ↦ ?_
      have hpAB : p ∣ A * t₀ + B := hps.trans ht₀_dvd
      have hpB : p ∣ B := (Nat.dvd_add_right (dvd_mul_of_dvd_left hpA t₀)).mp hpAB
      exact hp.not_dvd_one (hcopAB.gcd_eq_one ▸ Nat.dvd_gcd hpA hpB)
    let C := (A * t₀ + B) / s
    have hC_mul : s * C = A * t₀ + B := Nat.mul_div_cancel' ht₀_dvd
    have hcopAC : Nat.Coprime A C := by
      refine Nat.coprime_of_dvd fun p hp hpA hpC ↦ ?_
      have hpsC : p ∣ A * t₀ + B := hC_mul ▸ dvd_mul_of_dvd_right hpC s
      have hpB : p ∣ B := (Nat.dvd_add_right (dvd_mul_of_dvd_left hpA t₀)).mp hpsC
      exact hp.not_dvd_one (hcopAB.gcd_eq_one ▸ Nat.dvd_gcd hpA hpB)
    -- Map t ∈ S to u = (t - t₀) / s ∈ Finset.range (T / s + 1) with (A * u + C).Prime.
    let U := T / s + 1
    have hcard_le : S.card ≤ ((Finset.range U).filter (fun u ↦ (A * u + C).Prime)).card := by
      refine Finset.card_le_card_of_injOn (fun t ↦ (t - t₀) / s) ?_ ?_
      · intro t ht
        have ht_ge : t₀ ≤ t := Finset.min'_le S t ht
        have ht_lt : t < 2 * T := (Finset.mem_Ico.mp (Finset.mem_filter.mp ht).1).2
        have ht_dvd : s ∣ A * t + B := (Finset.mem_filter.mp ht).2.1
        have ht_P : ((A * t + B) / s).Prime := (Finset.mem_filter.mp ht).2.2
        have hsdvd_diff : s ∣ A * (t - t₀) := by
          have h1 : A * t + B = A * (t - t₀) + (A * t₀ + B) := by
            have : t = (t - t₀) + t₀ := (Nat.sub_add_cancel ht_ge).symm
            conv_lhs => rw [this]
            ring
          rw [h1] at ht_dvd
          exact (Nat.dvd_add_left ht₀_dvd).mp ht_dvd
        have hsdvd_sub : s ∣ t - t₀ := hcopAs.symm.dvd_of_dvd_mul_left hsdvd_diff
        have hsub_lt : t - t₀ < T := by omega
        have hu_lt : (t - t₀) / s < U := by
          have hle : (t - t₀) / s ≤ T / s := Nat.div_le_div_right hsub_lt.le
          omega
        have hval : A * ((t - t₀) / s) + C = (A * t + B) / s := by
          have hmul : s * (A * ((t - t₀) / s) + C) = A * t + B := by
            calc s * (A * ((t - t₀) / s) + C)
                = A * (s * ((t - t₀) / s)) + s * C := by ring
              _ = A * (t - t₀) + (A * t₀ + B) := by rw [Nat.mul_div_cancel' hsdvd_sub, hC_mul]
              _ = A * ((t - t₀) + t₀) + B := by ring
              _ = A * t + B := by rw [Nat.sub_add_cancel ht_ge]
          rw [← hmul, Nat.mul_div_cancel_left _ hs]
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu_lt, hval ▸ ht_P⟩
      · intro t₁ ht₁ t₂ ht₂ hEq
        dsimp only at hEq
        have ht₁_ge : t₀ ≤ t₁ := Finset.min'_le S t₁ ht₁
        have ht₂_ge : t₀ ≤ t₂ := Finset.min'_le S t₂ ht₂
        have ht₁_dvd : s ∣ A * t₁ + B := (Finset.mem_filter.mp ht₁).2.1
        have ht₂_dvd : s ∣ A * t₂ + B := (Finset.mem_filter.mp ht₂).2.1
        have hsub1 : s ∣ t₁ - t₀ := by
          have h1 : A * t₁ + B = A * (t₁ - t₀) + (A * t₀ + B) := by
            have : t₁ = (t₁ - t₀) + t₀ := (Nat.sub_add_cancel ht₁_ge).symm
            conv_lhs => rw [this]
            ring
          rw [h1] at ht₁_dvd
          exact hcopAs.symm.dvd_of_dvd_mul_left ((Nat.dvd_add_left ht₀_dvd).mp ht₁_dvd)
        have hsub2 : s ∣ t₂ - t₀ := by
          have h1 : A * t₂ + B = A * (t₂ - t₀) + (A * t₀ + B) := by
            have : t₂ = (t₂ - t₀) + t₀ := (Nat.sub_add_cancel ht₂_ge).symm
            conv_lhs => rw [this]
            ring
          rw [h1] at ht₂_dvd
          exact hcopAs.symm.dvd_of_dvd_mul_left ((Nat.dvd_add_left ht₀_dvd).mp ht₂_dvd)
        have hdiff_eq : t₁ - t₀ = t₂ - t₀ := by
          rw [← Nat.mul_div_cancel' hsub1, ← Nat.mul_div_cancel' hsub2, hEq]
        omega
    have hcard_leR : (S.card : ℝ) ≤
        (((Finset.range U).filter (fun u ↦ (A * u + C).Prime)).card : ℝ) := by
      exact_mod_cast hcard_le
    exact hcard_leR.trans (selberg_ap_primes_le hA hcopAC hD)

/-! ### Section 4: Elementary Mertens First and Second Theorem Bounds -/

private lemma sum_Ico_sub_telescope (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (f (k + 1) - f k) = f b - f a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [show Finset.Ico a (m + 1) = insert m (Finset.Ico a m) by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega]
    rw [Finset.sum_insert (by simp), ih]
    ring

private lemma sum_Ico_sub_rev_telescope (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (f k - f (k + 1)) = f a - f b := by
  have h := sum_Ico_sub_telescope (fun k ↦ -f k) hab
  simp only [neg_sub_neg] at h
  exact h

private lemma prod_le_prod_nonneg {ι : Type*} [DecidableEq ι] {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    refine mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private noncomputable def mertensS (n : ℕ) : ℝ :=
  ∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / (p : ℝ)

private lemma log_four_lt_two : Real.log 4 < 2 := by
  have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have h4 : (4 : ℝ) < Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  calc Real.log 4 < Real.log (Real.exp 2) := Real.log_lt_log (by norm_num) h4
    _ = 2 := Real.log_exp 2

private lemma sum_inv_mul_sqrt_le_two (N : ℕ) :
    ∑ k ∈ Finset.Icc 2 N, (1 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)) ≤ 2 := by
  have hterm : ∀ k ∈ Finset.Icc 2 N,
      (1 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)) ≤
        2 * (1 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 1 / Real.sqrt (k : ℝ)) := by
    intro k hk
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
    have hsqk : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
    have hsqkm1 : 0 < Real.sqrt ((k - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hkm1_pos
    have hsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ k)
    have hdiff_mul : (Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ)) *
        (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ)) = 1 := by
      have h1 : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt hk_pos.le
      have h2 : Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Real.mul_self_sqrt hkm1_pos.le, hsub]
      nlinarith
    have hle_sq : Real.sqrt ((k - 1 : ℕ) : ℝ) ≤ Real.sqrt (k : ℝ) :=
      Real.sqrt_le_sqrt (by linarith)
    have hbound : 2 * Real.sqrt (k : ℝ) * (Real.sqrt (k : ℝ) * Real.sqrt ((k - 1 : ℕ) : ℝ)) ≤
        2 * ((k : ℝ) * Real.sqrt (k : ℝ)) := by
      have hsq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt hk_pos.le
      nlinarith [hle_sq, hsqk, hsqkm1]
    have hprod_pos : 0 < Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ) := by linarith
    have hdiff_ge : 1 / (2 * Real.sqrt (k : ℝ)) ≤
        Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [hdiff_mul, hle_sq]
    have hden_pos : 0 < Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ) := mul_pos hsqkm1 hsqk
    have hone_sub : 1 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 1 / Real.sqrt (k : ℝ) =
        (Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ)) /
          (Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ)) := by
      field_simp
    rw [hone_sub]
    calc (1 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ))
        = (2 * (1 / (2 * Real.sqrt (k : ℝ)))) / (Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ)) := by
          have hsq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt hk_pos.le
          field_simp
          linarith
      _ ≤ (2 * (1 / (2 * Real.sqrt (k : ℝ)))) / (Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ)) := by
          gcongr
      _ ≤ (2 * (Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ))) /
            (Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ)) := by
          gcongr
      _ = 2 * ((Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ)) /
            (Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ))) := by ring
  calc ∑ k ∈ Finset.Icc 2 N, (1 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ))
      ≤ ∑ k ∈ Finset.Icc 2 N, 2 * (1 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 1 / Real.sqrt (k : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = 2 * ∑ k ∈ Finset.Icc 2 N, (1 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 1 / Real.sqrt (k : ℝ)) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * 1 := by
        gcongr
        by_cases hN : N < 2
        · have hempty : Finset.Icc 2 N = ∅ := Finset.Icc_eq_empty (by omega)
          rw [hempty, Finset.sum_empty]
          norm_num
        · push Not at hN
          have htele : ∑ k ∈ Finset.Icc 2 N,
              (1 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 1 / Real.sqrt (k : ℝ)) =
              1 / Real.sqrt (1 : ℝ) - 1 / Real.sqrt (N : ℝ) := by
            clear hterm
            induction N, hN using Nat.le_induction with
            | base => simp
            | succ m hm ih =>
              rw [show Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) by
                ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
              rw [Finset.sum_insert (by simp)]
              simp only [Nat.add_sub_cancel, ih]
              ring
          rw [htele, Real.sqrt_one, div_one]
          have : 0 ≤ 1 / Real.sqrt (N : ℝ) := by positivity
          linarith
    _ = 2 := mul_one 2

private lemma log_factorial_eq_sum_primesLE (n : ℕ) :
    Real.log (n.factorial : ℝ) =
      ∑ p ∈ Nat.primesLE n, (n.factorial.factorization p : ℝ) * Real.log (p : ℝ) := by
  have hfac0 : n.factorial ≠ 0 := Nat.factorial_ne_zero n
  have hpf : n.factorial.primeFactors = Nat.primesLE n := by
    ext p
    rw [Nat.mem_primeFactors, Nat.mem_primesLE]
    constructor
    · rintro ⟨hp, hdvd, _⟩
      exact ⟨(Nat.Prime.dvd_factorial hp).mp hdvd, hp⟩
    · rintro ⟨hle, hp⟩
      exact ⟨hp, (Nat.Prime.dvd_factorial hp).mpr hle, hfac0⟩
  have hprod : (n.factorial : ℝ) = ∏ p ∈ Nat.primesLE n, (p : ℝ) ^ (n.factorial.factorization p) := by
    have hnat : n.factorial = ∏ p ∈ Nat.primesLE n, p ^ (n.factorial.factorization p) := by
      rw [← hpf, ← Nat.prod_factorization_eq_prod_primeFactors]
      exact (Nat.prod_factorization_pow_eq_self hfac0).symm
    exact_mod_cast hnat
  rw [hprod, Real.log_prod]
  · refine Finset.sum_congr rfl fun p _ ↦ Real.log_pow (p : ℝ) _
  · intro p hp
    have hpP : p.Prime := Nat.prime_of_mem_primesLE hp
    exact pow_ne_zero _ (by exact_mod_cast hpP.ne_zero)

private lemma factorial_le_self_pow (n : ℕ) : n.factorial ≤ n ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, pow_succ']
    refine Nat.mul_le_mul_left (k + 1) ?_
    exact ih.trans (Nat.pow_le_pow_left (Nat.le_succ k) k)

private lemma mertensS_le {n : ℕ} (hn : 1 ≤ n) :
    mertensS n ≤ Real.log (n : ℝ) + Real.log 4 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlog_upper : Real.log (n.factorial : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by
    have h1 : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast factorial_le_self_pow n
    have h2 := Real.log_le_log (by exact_mod_cast Nat.factorial_pos n) h1
    rwa [Real.log_pow] at h2
  have hlog_lower : (n : ℝ) * mertensS n - Chebyshev.theta (n : ℝ) ≤ Real.log (n.factorial : ℝ) := by
    rw [log_factorial_eq_sum_primesLE, Chebyshev.theta_eq_sum_primesLE_log, mertensS,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hpP : p.Prime := Nat.prime_of_mem_primesLE hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpP.pos
    have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpP.one_le)
    have hv : (n / p : ℕ) ≤ n.factorial.factorization p := div_le_factorization_factorial hpP n
    have hdiv_ge : (n : ℝ) / (p : ℝ) - 1 ≤ ((n / p : ℕ) : ℝ) := by
      have hmod : n < p * (n / p + 1) := by
        have := Nat.div_add_mod n p
        have := Nat.mod_lt n hpP.pos
        nlinarith
      have hmodR : (n : ℝ) < (p : ℝ) * (((n / p : ℕ) : ℝ) + 1) := by exact_mod_cast hmod
      have hlt : (n : ℝ) / (p : ℝ) < ((n / p : ℕ) : ℝ) + 1 := (div_lt_iff₀' hp_pos).mpr hmodR
      linarith
    have hvR : (n : ℝ) / (p : ℝ) - 1 ≤ (n.factorial.factorization p : ℝ) :=
      hdiv_ge.trans (by exact_mod_cast hv)
    calc (n : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) - Real.log (p : ℝ)
        = ((n : ℝ) / (p : ℝ) - 1) * Real.log (p : ℝ) := by ring
      _ ≤ (n.factorial.factorization p : ℝ) * Real.log (p : ℝ) := by gcongr
  have htheta : Chebyshev.theta (n : ℝ) ≤ Real.log 4 * (n : ℝ) :=
    Chebyshev.theta_le_log4_mul_x hn_pos.le
  have hmul : (n : ℝ) * mertensS n ≤ (n : ℝ) * (Real.log (n : ℝ) + Real.log 4) := by linarith
  exact le_of_mul_le_mul_left hmul hn_pos

private lemma mertensS_ge {n : ℕ} (hn : 1 ≤ n) :
    Real.log (n : ℝ) - 9 ≤ mertensS n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  -- Lower bound log(n!) ≥ n log n - n via n^n / n! ≤ exp n.
  have hlog_lower : (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) ≤ Real.log (n.factorial : ℝ) := by
    have hexp : (n : ℝ) ^ n / (n.factorial : ℝ) ≤ Real.exp (n : ℝ) := by
      have hsum := Real.sum_le_exp_of_nonneg hn_pos.le (n + 1)
      have hmem : n ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_self n)
      exact (Finset.single_le_sum (f := fun i ↦ (n : ℝ) ^ i / (i.factorial : ℝ))
        (fun _ _ ↦ by positivity) hmem).trans hsum
    have hlog := Real.log_le_log (by positivity) hexp
    rw [Real.log_div (by positivity) (by exact_mod_cast Nat.factorial_ne_zero n),
      Real.log_pow, Real.log_exp] at hlog
    linarith
  -- Upper bound log(n!) ≤ n * mertensS n + n * ∑ log p / (p * (p - 1)).
  have hlog_upper : Real.log (n.factorial : ℝ) ≤
      (n : ℝ) * mertensS n +
        (n : ℝ) * ∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
    rw [log_factorial_eq_sum_primesLE, mertensS, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hpP : p.Prime := Nat.prime_of_mem_primesLE hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpP.pos
    have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpP.two_le
      linarith
    have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpP.one_le)
    have hv : (n.factorial.factorization p : ℝ) ≤ (n : ℝ) / ((p : ℝ) - 1) := by
      have hnat := Nat.factorization_factorial_le_div_pred hpP n
      have h1 : (n.factorial.factorization p : ℝ) ≤ ((n / (p - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
      have h2 : ((n / (p - 1) : ℕ) : ℝ) * ((p - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self n (p - 1)
      have hsub : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
        simpa using Nat.cast_sub (R := ℝ) hpP.one_le
      rw [hsub] at h2
      exact h1.trans ((le_div_iff₀ hpm1_pos).mpr h2)
    calc (n.factorial.factorization p : ℝ) * Real.log (p : ℝ)
        ≤ ((n : ℝ) / ((p : ℝ) - 1)) * Real.log (p : ℝ) := by gcongr
      _ = (n : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) +
            (n : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
          field_simp
          ring
  -- Bound ∑_{p ≤ n} log p / (p * (p - 1)) ≤ 8 using sum_inv_mul_sqrt_le_two.
  have htail : ∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 8 := by
    have hsub : Nat.primesLE n ⊆ Finset.Icc 2 n := by
      intro p hp
      exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hp).two_le, Nat.le_of_mem_primesLE hp⟩
    calc ∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))
        ≤ ∑ k ∈ Finset.Icc 2 n, Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ ↦ ?_
          have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
          have hlogk : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by linarith)
          have hden : 0 < (k : ℝ) * ((k : ℝ) - 1) := by nlinarith
          positivity
      _ ≤ ∑ k ∈ Finset.Icc 2 n, 4 * ((1 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ))) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
          have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
          have hsqk : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
          have hlog_le : Real.log (k : ℝ) ≤ 2 * Real.sqrt (k : ℝ) := by
            have h1 := Real.log_le_sub_one_of_pos hsqk
            have h2 : Real.log (Real.sqrt (k : ℝ)) = Real.log (k : ℝ) / 2 := Real.log_sqrt hk_pos.le
            linarith
          have hkm1 : (k : ℝ) / 2 ≤ (k : ℝ) - 1 := by linarith
          have hden1 : 0 < (k : ℝ) * ((k : ℝ) - 1) := by nlinarith
          have hden2 : 0 < (k : ℝ) * Real.sqrt (k : ℝ) := mul_pos hk_pos hsqk
          rw [show 4 * ((1 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ))) =
            4 / ((k : ℝ) * Real.sqrt (k : ℝ)) by ring]
          rw [div_le_div_iff₀ hden1 hden2]
          have hsq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt hk_pos.le
          nlinarith [hlog_le, hkm1, hsq, hsqk]
      _ = 4 * ∑ k ∈ Finset.Icc 2 n, (1 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 4 * 2 := by gcongr; exact sum_inv_mul_sqrt_le_two n
      _ = 8 := by norm_num
  have hmul : (n : ℝ) * (Real.log (n : ℝ) - 9) ≤ (n : ℝ) * mertensS n := by
    nlinarith [hlog_lower, hlog_upper, htail]
  exact le_of_mul_le_mul_left hmul hn_pos

private lemma mertensS_succ_sub (n : ℕ) :
    mertensS (n + 1) - mertensS n =
      if (n + 1).Prime then Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) else 0 := by
  unfold mertensS
  by_cases hP : (n + 1).Prime
  · have hins : Nat.primesLE (n + 1) = insert (n + 1) (Nat.primesLE n) := by
      ext p
      simp only [Nat.mem_primesLE, Finset.mem_insert]
      constructor
      · rintro ⟨hle, hp⟩
        rcases Nat.lt_or_eq_of_le hle with hlt | rfl
        · exact Or.inr ⟨Nat.lt_succ_iff.mp hlt, hp⟩
        · exact Or.inl rfl
      · rintro (rfl | ⟨hle, hp⟩)
        · exact ⟨le_rfl, hP⟩
        · exact ⟨hle.trans (Nat.le_succ n), hp⟩
    have hnotmem : n + 1 ∉ Nat.primesLE n := by
      intro h; have := Nat.le_of_mem_primesLE h; omega
    rw [hins, Finset.sum_insert hnotmem]
    simp [hP]
  · have heq : Nat.primesLE (n + 1) = Nat.primesLE n := by
      ext p
      simp only [Nat.mem_primesLE]
      constructor
      · rintro ⟨hle, hp⟩
        rcases Nat.lt_or_eq_of_le hle with hlt | rfl
        · exact ⟨Nat.lt_succ_iff.mp hlt, hp⟩
        · exact absurd hp hP
      · rintro ⟨hle, hp⟩
        exact ⟨hle.trans (Nat.le_succ n), hp⟩
    rw [heq]
    simp [hP]

/-- Discrete Abel summation identity for `∑_{a < p ≤ b} 1 / p`. -/
private lemma abel_sum_inv_primes {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) :
    ∑ p ∈ Nat.primesLE b \ Nat.primesLE a, (1 : ℝ) / (p : ℝ) =
      mertensS b / Real.log (b : ℝ) - mertensS a / Real.log ((a + 1 : ℕ) : ℝ) +
        ∑ k ∈ Finset.Ico (a + 1) b,
          mertensS k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
  induction b, hab using Nat.le_induction with
  | base =>
    rw [Finset.Ico_self, Finset.sum_empty, add_zero, ← sub_div, mertensS_succ_sub]
    have hlog_pos : 0 < Real.log ((a + 1 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < a + 1))
    by_cases hP : (a + 1).Prime
    · have hsdiff : Nat.primesLE (a + 1) \ Nat.primesLE a = {a + 1} := by
        ext p
        simp only [Finset.mem_sdiff, Nat.mem_primesLE, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hle, hp⟩, hnot⟩
          by_contra hne
          exact hnot ⟨by omega, hp⟩
        · rintro rfl
          exact ⟨⟨le_rfl, hP⟩, fun h ↦ by omega⟩
      rw [hsdiff, Finset.sum_singleton]
      simp only [hP, ↓reduceIte]
      field_simp
    · have hsdiff : Nat.primesLE (a + 1) \ Nat.primesLE a = ∅ := by
        ext p
        simp only [Finset.mem_sdiff, Nat.mem_primesLE, Finset.notMem_empty, iff_false]
        rintro ⟨⟨hle, hp⟩, hnot⟩
        rcases Nat.lt_or_eq_of_le hle with hlt | rfl
        · exact hnot ⟨Nat.lt_succ_iff.mp hlt, hp⟩
        · exact hP hp
      rw [hsdiff, Finset.sum_empty]
      simp [hP]
  | succ m hm ih =>
    have hlogm1_pos : 0 < Real.log ((m + 1 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < m + 1))
    have hIco : Finset.Ico (a + 1) (m + 1) = insert m (Finset.Ico (a + 1) m) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIco, Finset.sum_insert (by simp)]
    have hstep_lhs : ∑ p ∈ Nat.primesLE (m + 1) \ Nat.primesLE a, (1 : ℝ) / (p : ℝ) =
        (∑ p ∈ Nat.primesLE m \ Nat.primesLE a, (1 : ℝ) / (p : ℝ)) +
          (if (m + 1).Prime then (1 : ℝ) / ((m + 1 : ℕ) : ℝ) else 0) := by
      by_cases hP : (m + 1).Prime
      · have hins : Nat.primesLE (m + 1) \ Nat.primesLE a =
            insert (m + 1) (Nat.primesLE m \ Nat.primesLE a) := by
          ext p
          simp only [Finset.mem_sdiff, Nat.mem_primesLE, Finset.mem_insert]
          constructor
          · rintro ⟨⟨hle, hp⟩, hnot⟩
            rcases Nat.lt_or_eq_of_le hle with hlt | rfl
            · exact Or.inr ⟨⟨Nat.lt_succ_iff.mp hlt, hp⟩, hnot⟩
            · exact Or.inl rfl
          · rintro (rfl | ⟨⟨hle, hp⟩, hnot⟩)
            · exact ⟨⟨le_rfl, hP⟩, fun h ↦ by omega⟩
            · exact ⟨⟨hle.trans (Nat.le_succ m), hp⟩, hnot⟩
        have hnotmem : m + 1 ∉ Nat.primesLE m \ Nat.primesLE a := by
          intro h; have := Nat.le_of_mem_primesLE (Finset.mem_sdiff.mp h).1; omega
        rw [hins, Finset.sum_insert hnotmem]
        simp only [hP, ↓reduceIte]
        ring
      · have heq : Nat.primesLE (m + 1) \ Nat.primesLE a = Nat.primesLE m \ Nat.primesLE a := by
          ext p
          simp only [Finset.mem_sdiff, Nat.mem_primesLE]
          constructor
          · rintro ⟨⟨hle, hp⟩, hnot⟩
            rcases Nat.lt_or_eq_of_le hle with hlt | rfl
            · exact ⟨⟨Nat.lt_succ_iff.mp hlt, hp⟩, hnot⟩
            · exact absurd hp hP
          · rintro ⟨⟨hle, hp⟩, hnot⟩
            exact ⟨⟨hle.trans (Nat.le_succ m), hp⟩, hnot⟩
        rw [heq]
        simp [hP]
    rw [hstep_lhs, ih]
    have hdiff := mertensS_succ_sub m
    have hstep_val : (if (m + 1).Prime then (1 : ℝ) / ((m + 1 : ℕ) : ℝ) else 0) =
        (mertensS (m + 1) - mertensS m) / Real.log ((m + 1 : ℕ) : ℝ) := by
      rw [hdiff]
      by_cases hP : (m + 1).Prime
      · simp only [hP, ↓reduceIte]
        field_simp
      · simp [hP]
    rw [hstep_val]
    ring

private lemma sum_inv_primesLE_le {n : ℕ} (hn : 2 ≤ n) :
    ∑ p ∈ Nat.primesLE n, (1 : ℝ) / (p : ℝ) ≤ Real.log (Real.log (n : ℝ)) + 5 := by
  have h1empty : Nat.primesLE 1 = ∅ := by
    ext p; simp only [Nat.mem_primesLE, Finset.notMem_empty, iff_false]
    rintro ⟨hle, hp⟩; have := hp.two_le; omega
  have hS1 : mertensS 1 = 0 := by simp [mertensS, h1empty]
  have habel := abel_sum_inv_primes (a := 1) (b := n) le_rfl (by omega)
  rw [h1empty, Finset.sdiff_empty, hS1, zero_div, sub_zero] at habel
  rw [habel]
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos one_lt_two
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hSn : mertensS n / Real.log (n : ℝ) ≤ 1 + 2 / Real.log (n : ℝ) := by
    have h := mertensS_le (by omega : 1 ≤ n)
    have h2 : mertensS n ≤ Real.log (n : ℝ) + 2 := by linarith [log_four_lt_two]
    calc mertensS n / Real.log (n : ℝ)
        ≤ (Real.log (n : ℝ) + 2) / Real.log (n : ℝ) := by gcongr
      _ = 1 + 2 / Real.log (n : ℝ) := by field_simp
  have hsum_le : ∑ k ∈ Finset.Ico 2 n,
        mertensS k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) ≤
      (Real.log (Real.log (n : ℝ)) - Real.log (Real.log (2 : ℝ))) +
        (2 / Real.log (2 : ℝ) - 2 / Real.log (n : ℝ)) := by
    have hterm : ∀ k ∈ Finset.Ico 2 n,
        mertensS k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) ≤
          (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) +
            2 * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
      intro k hk
      have hk2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
      have hlogk : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
      have hlogk1 : 0 < Real.log ((k + 1 : ℕ) : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < k + 1))
      have hlog_le : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ k)
      have hdiff_nn : 0 ≤ 1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ) := by
        have : 1 / Real.log ((k + 1 : ℕ) : ℝ) ≤ 1 / Real.log (k : ℝ) := by gcongr
        linarith
      have hSk : mertensS k ≤ Real.log (k : ℝ) + 2 :=
        (mertensS_le (by omega)).trans (by linarith [log_four_lt_two])
      have hlog_step : 1 - Real.log (k : ℝ) / Real.log ((k + 1 : ℕ) : ℝ) ≤
          Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ)) := by
        have hu_pos : 0 < Real.log ((k + 1 : ℕ) : ℝ) / Real.log (k : ℝ) := div_pos hlogk1 hlogk
        have h1 := Real.one_sub_inv_le_log_of_pos hu_pos
        rw [inv_div, Real.log_div hlogk1.ne' hlogk.ne'] at h1
        exact h1
      calc mertensS k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))
          ≤ (Real.log (k : ℝ) + 2) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
            gcongr
        _ = (1 - Real.log (k : ℝ) / Real.log ((k + 1 : ℕ) : ℝ)) +
              2 * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
            field_simp
        _ ≤ (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) +
              2 * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by linarith
    calc ∑ k ∈ Finset.Ico 2 n,
          mertensS k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))
        ≤ ∑ k ∈ Finset.Ico 2 n,
            ((Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) +
              2 * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))) :=
          Finset.sum_le_sum hterm
      _ = (∑ k ∈ Finset.Ico 2 n,
            (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ)))) +
          2 * ∑ k ∈ Finset.Ico 2 n, (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ = (Real.log (Real.log (n : ℝ)) - Real.log (Real.log (2 : ℝ))) +
            (2 / Real.log (2 : ℝ) - 2 / Real.log (n : ℝ)) := by
          have ht1 := sum_Ico_sub_telescope (fun k ↦ Real.log (Real.log (k : ℝ))) hn
          have ht2 := sum_Ico_sub_rev_telescope (fun k ↦ 1 / Real.log (k : ℝ)) hn
          simp only [Nat.cast_ofNat] at ht1 ht2
          rw [ht1, ht2]
          ring
  have hconst : 1 - Real.log (Real.log (2 : ℝ)) + 2 / Real.log (2 : ℝ) ≤ 5 := by
    have h1 : -Real.log (Real.log (2 : ℝ)) ≤ (Real.log (2 : ℝ))⁻¹ - 1 := by
      rw [← Real.log_inv]
      exact Real.log_le_sub_one_of_pos (inv_pos.mpr hlog2_pos)
    have h2 : (0.69 : ℝ) < Real.log (2 : ℝ) := by linarith [Real.log_two_gt_d9]
    have h3 : 3 / Real.log (2 : ℝ) < 5 := by
      rw [div_lt_iff₀ hlog2_pos]
      linarith
    have h4 : (Real.log (2 : ℝ))⁻¹ + 2 / Real.log (2 : ℝ) = 3 / Real.log (2 : ℝ) := by
      rw [inv_eq_one_div]; ring
    linarith
  linarith

private lemma prod_primorial_div_totient_le {x : ℕ} (hx : 2 ≤ x) :
    ((primorial x : ℝ) / (Nat.totient (primorial x) : ℝ)) ≤ Real.exp 6 * Real.log (x : ℝ) := by
  have hM0 : primorial x ≠ 0 := (primorial_pos x).ne'
  rw [← prod_one_sub_inv_eq_div_totient hM0, primeFactors_primorial]
  have hterm : ∀ p ∈ Nat.primesLE x,
      (1 - (1 : ℝ) / (p : ℝ))⁻¹ ≤ Real.exp ((1 : ℝ) / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
    intro p hp
    have hpP : p.Prime := Nat.prime_of_mem_primesLE hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpP.two_le
    have hp_ne : (p : ℝ) ≠ 0 := by linarith
    have hpm1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
    have hEq : (1 - (1 : ℝ) / (p : ℝ))⁻¹ = 1 + (1 / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
      field_simp
      ring
    rw [hEq, add_comm]
    exact Real.add_one_le_exp _
  have htail : ∑ p ∈ Nat.primesLE x, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 1 := by
    have hsub : Nat.primesLE x ⊆ Finset.Icc 2 x := fun p hp ↦
      Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hp).two_le, Nat.le_of_mem_primesLE hp⟩
    calc ∑ p ∈ Nat.primesLE x, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))
        ≤ ∑ k ∈ Finset.Icc 2 x, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ ↦ ?_
          have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
          have : 0 < (k : ℝ) * ((k : ℝ) - 1) := by nlinarith
          positivity
      _ = ∑ k ∈ Finset.Icc 2 x, (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
          have hsubk : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
            simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ k)
          rw [hsubk]
          have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
          have hk_ne : (k : ℝ) ≠ 0 := by linarith
          have hkm1_ne : (k : ℝ) - 1 ≠ 0 := by linarith
          field_simp
          ring
      _ = 1 - 1 / (x : ℝ) := by
          have hshift : ∑ k ∈ Finset.Icc 2 x, (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) =
              ∑ k ∈ Finset.Ico 1 x, (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) := by
            refine Finset.sum_nbij (fun k ↦ k - 1) ?_ ?_ ?_ ?_
            · intro k hk
              have := Finset.mem_Icc.mp hk
              exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
            · intro k₁ hk₁ k₂ hk₂ hEq
              have h1 := (Finset.mem_Icc.mp hk₁).1
              have h2 := (Finset.mem_Icc.mp hk₂).1
              dsimp only at hEq; omega
            · intro j hj
              have := Finset.mem_Ico.mp hj
              exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.add_sub_cancel j 1⟩
            · intro k hk
              have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
              have hEq : k - 1 + 1 = k := by omega
              rw [hEq]
          rw [hshift, sum_Ico_sub_rev_telescope (fun k ↦ 1 / (k : ℝ)) (by omega : 1 ≤ x)]
          simp
      _ ≤ 1 := by
          have : (0 : ℝ) ≤ 1 / (x : ℝ) := by positivity
          linarith
  have hlogx_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
  calc ∏ p ∈ Nat.primesLE x, (1 - (1 : ℝ) / (p : ℝ))⁻¹
      ≤ ∏ p ∈ Nat.primesLE x, Real.exp ((1 : ℝ) / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
        refine prod_le_prod_nonneg (fun p hp ↦ ?_) hterm
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
        have : (1 : ℝ) / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
        exact inv_nonneg.mpr (by linarith)
    _ = Real.exp (∑ p ∈ Nat.primesLE x, ((1 : ℝ) / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1)))) :=
        (Real.exp_sum _ _).symm
    _ = Real.exp ((∑ p ∈ Nat.primesLE x, (1 : ℝ) / (p : ℝ)) +
          ∑ p ∈ Nat.primesLE x, 1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
        rw [Finset.sum_add_distrib]
    _ ≤ Real.exp (Real.log (Real.log (x : ℝ)) + 6) :=
        Real.exp_le_exp.mpr (by linarith [sum_inv_primesLE_le hx, htail])
    _ = Real.exp 6 * Real.log (x : ℝ) := by
        rw [Real.exp_add, Real.exp_log hlogx_pos, mul_comm]

private lemma sum_inv_primes_Ioc_ge {a b : ℕ} (ha : 3 ≤ a) (hab : a < b) :
    Real.log (Real.log (b : ℝ)) - Real.log (Real.log ((a + 1 : ℕ) : ℝ)) -
        21 / Real.log (a : ℝ) ≤
      ∑ p ∈ Nat.primesLE b \ Nat.primesLE a, (1 : ℝ) / (p : ℝ) := by
  rw [abel_sum_inv_primes (by omega) hab]
  have hloga_pos : 0 < Real.log (a : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < a))
  have hlogb_pos : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  have hloga1_pos : 0 < Real.log ((a + 1 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < a + 1))
  have hloga_le_b : Real.log (a : ℝ) ≤ Real.log (b : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hab.le)
  have hloga_le_a1 : Real.log (a : ℝ) ≤ Real.log ((a + 1 : ℕ) : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ a)
  have hSb : 1 - 9 / Real.log (a : ℝ) ≤ mertensS b / Real.log (b : ℝ) := by
    have h1 := mertensS_ge (by omega : 1 ≤ b)
    have h2 : 9 / Real.log (b : ℝ) ≤ 9 / Real.log (a : ℝ) := by gcongr
    have h3 : (Real.log (b : ℝ) - 9) / Real.log (b : ℝ) ≤ mertensS b / Real.log (b : ℝ) := by gcongr
    have h4 : (Real.log (b : ℝ) - 9) / Real.log (b : ℝ) = 1 - 9 / Real.log (b : ℝ) := by
      field_simp
    linarith
  have hSa : -(1 + 2 / Real.log (a : ℝ)) ≤ -(mertensS a / Real.log ((a + 1 : ℕ) : ℝ)) := by
    have h1 : mertensS a ≤ Real.log (a : ℝ) + 2 :=
      (mertensS_le (by omega)).trans (by linarith [log_four_lt_two])
    have h2 : mertensS a / Real.log ((a + 1 : ℕ) : ℝ) ≤
        (Real.log (a : ℝ) + 2) / Real.log ((a + 1 : ℕ) : ℝ) := by gcongr
    have h3 : Real.log (a : ℝ) / Real.log ((a + 1 : ℕ) : ℝ) ≤ 1 :=
      (div_le_one hloga1_pos).mpr hloga_le_a1
    have h4 : 2 / Real.log ((a + 1 : ℕ) : ℝ) ≤ 2 / Real.log (a : ℝ) := by gcongr
    rw [add_div] at h2
    linarith
  -- Lower bound each term in ∑_{k ∈ Ico (a+1) b}.
  have hsum_ge :
      (Real.log (Real.log (b : ℝ)) - Real.log (Real.log ((a + 1 : ℕ) : ℝ))) -
        1 / Real.log (a : ℝ) - 9 / Real.log (a : ℝ) ≤
      ∑ k ∈ Finset.Ico (a + 1) b,
        mertensS k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
    have hterm : ∀ k ∈ Finset.Ico (a + 1) b,
        (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) -
          (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) -
          9 * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) ≤
        mertensS k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
      intro k hk
      have hk4 : 4 ≤ k := by have := (Finset.mem_Ico.mp hk).1; omega
      have hlogk_ge1 : 1 ≤ Real.log (k : ℝ) := by
        have hk4R : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
        have he4 : Real.exp 1 ≤ (k : ℝ) := by
          have := Real.exp_one_lt_d9
          linarith
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ Real.log (k : ℝ) := Real.log_le_log (Real.exp_pos 1) he4
      have hlogk : 0 < Real.log (k : ℝ) := by linarith
      have hlogk1 : 0 < Real.log ((k + 1 : ℕ) : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < k + 1))
      have hlog_le : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ k)
      have hlogk1_ge1 : 1 ≤ Real.log ((k + 1 : ℕ) : ℝ) := by linarith
      have hdiff_nn : 0 ≤ 1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ) := by
        have : 1 / Real.log ((k + 1 : ℕ) : ℝ) ≤ 1 / Real.log (k : ℝ) := by gcongr
        linarith
      have hSk : Real.log (k : ℝ) - 9 ≤ mertensS k := mertensS_ge (by omega)
      -- Compare log(log(k+1)) - log(log k) with (log(k+1) - log k) / log(k+1).
      have hll_le : Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ)) ≤
          (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) / Real.log (k : ℝ) := by
        rw [← Real.log_div hlogk1.ne' hlogk.ne']
        have h1 := Real.log_le_sub_one_of_pos (div_pos hlogk1 hlogk)
        have h2 : Real.log ((k + 1 : ℕ) : ℝ) / Real.log (k : ℝ) - 1 =
            (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) / Real.log (k : ℝ) := by
          field_simp
        linarith
      have hstep_gap : (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) / Real.log (k : ℝ) -
          (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) / Real.log ((k + 1 : ℕ) : ℝ) ≤
          1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ) := by
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have hd_le : Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) ≤ 1 / (k : ℝ) := by
          rw [← Real.log_div (by positivity) hk_pos.ne']
          have h1 := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ)) hk_pos)
          have h2 : ((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1 = 1 / (k : ℝ) := by
            push_cast; field_simp; ring
          linarith
        have hd_nn : 0 ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by linarith
        have hsq_le : (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) ^ 2 ≤ 1 / (k : ℝ) ^ 2 := by
          have h1 := mul_le_mul hd_le hd_le hd_nn (by positivity)
          simpa only [sq, one_div_mul_one_div] using h1
        have hsubk : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
          simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ k)
        have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
          have hk4R : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
          linarith
        have h1_le_prod : (1 : ℝ) ≤ Real.log (k : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) := by nlinarith
        calc (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) / Real.log (k : ℝ) -
              (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) / Real.log ((k + 1 : ℕ) : ℝ)
            = (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) ^ 2 /
                (Real.log (k : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)) := by
              field_simp
          _ ≤ (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) ^ 2 / 1 := by
              gcongr
          _ ≤ 1 / (k : ℝ) ^ 2 := by rw [div_one]; exact hsq_le
          _ ≤ 1 / ((k : ℝ) * ((k : ℝ) - 1)) := by
              gcongr
              nlinarith
          _ = 1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ) := by
              rw [hsubk]
              have hkm1_ne : (k : ℝ) - 1 ≠ 0 := hkm1_pos.ne'
              field_simp
              ring
      have hmain : Real.log (k : ℝ) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) =
          (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) / Real.log ((k + 1 : ℕ) : ℝ) := by
        field_simp
      calc (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) -
            (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) -
            9 * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))
          ≤ (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) / Real.log ((k + 1 : ℕ) : ℝ) -
            9 * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by linarith
        _ = (Real.log (k : ℝ) - 9) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
            linarith [hmain, show (Real.log (k : ℝ) - 9) *
              (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) =
              Real.log (k : ℝ) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) -
              9 * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) by ring]
        _ ≤ mertensS k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by gcongr
    have hsum_step := Finset.sum_le_sum hterm
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_step
    -- Evaluate the 3 telescoping sums on Ico (a+1) b.
    have hab1 : a + 1 ≤ b := hab
    have ht1 : ∑ k ∈ Finset.Ico (a + 1) b,
        (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) =
        Real.log (Real.log (b : ℝ)) - Real.log (Real.log ((a + 1 : ℕ) : ℝ)) :=
      sum_Ico_sub_telescope (fun k ↦ Real.log (Real.log (k : ℝ))) hab1
    have ht2 : ∑ k ∈ Finset.Ico (a + 1) b, (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) ≤
        1 / Real.log (a : ℝ) := by
      have hshift : ∑ k ∈ Finset.Ico (a + 1) b, (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) =
          ∑ k ∈ Finset.Ico a (b - 1), (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) := by
        refine Finset.sum_nbij (fun k ↦ k - 1) ?_ ?_ ?_ ?_
        · intro k hk
          have := Finset.mem_Ico.mp hk
          exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        · intro k₁ hk₁ k₂ hk₂ hEq
          have h1 := (Finset.mem_Ico.mp hk₁).1
          have h2 := (Finset.mem_Ico.mp hk₂).1
          dsimp only at hEq; omega
        · intro j hj
          have := Finset.mem_Ico.mp hj
          exact ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, Nat.add_sub_cancel j 1⟩
        · intro k hk
          have h1 := (Finset.mem_Ico.mp hk).1
          have hEq : k - 1 + 1 = k := by omega
          rw [hEq]
      rw [hshift, sum_Ico_sub_rev_telescope (fun k ↦ 1 / (k : ℝ)) (by omega : a ≤ b - 1)]
      have h1 : 0 ≤ 1 / ((b - 1 : ℕ) : ℝ) := by positivity
      have h2 : Real.log (a : ℝ) ≤ (a : ℝ) := by
        have := Real.log_le_sub_one_of_pos (by exact_mod_cast (by omega : 0 < a) : (0 : ℝ) < (a : ℝ))
        linarith
      have h3 : 1 / (a : ℝ) ≤ 1 / Real.log (a : ℝ) := by gcongr
      linarith
    have ht3 : ∑ k ∈ Finset.Ico (a + 1) b,
        (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) ≤ 1 / Real.log (a : ℝ) := by
      rw [sum_Ico_sub_rev_telescope (fun k ↦ 1 / Real.log (k : ℝ)) hab1]
      have h1 : 0 ≤ 1 / Real.log (b : ℝ) := by positivity
      have h2 : 1 / Real.log ((a + 1 : ℕ) : ℝ) ≤ 1 / Real.log (a : ℝ) := by gcongr
      linarith
    have h9 : 9 * (1 / Real.log (a : ℝ)) = 9 / Real.log (a : ℝ) := by ring
    linarith
  have h21 : 9 / Real.log (a : ℝ) + 2 / Real.log (a : ℝ) + 1 / Real.log (a : ℝ) +
      9 / Real.log (a : ℝ) = 21 / Real.log (a : ℝ) := by ring
  linarith

/-! ### Section 5: Rankin Smooth-Number Upper Bound -/

private lemma inv_one_sub_le_exp_add_sq {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    (1 - t)⁻¹ ≤ Real.exp (t + t ^ 2) := by
  have h1t : 0 < 1 - t := by linarith
  rw [inv_le_iff_one_le_mul₀' h1t]
  have hu_nn : 0 ≤ t + t ^ 2 := by positivity
  have hexp : 1 + (t + t ^ 2) + (t + t ^ 2) ^ 2 / 2 ≤ Real.exp (t + t ^ 2) := by
    have h := Real.sum_le_exp_of_nonneg hu_nn 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, pow_zero, pow_one,
      Nat.cast_one, Nat.cast_ofNat, div_one] at h
    linarith
  have hpoly : 1 ≤ (1 - t) * (1 + (t + t ^ 2) + (t + t ^ 2) ^ 2 / 2) := by
    have hrem : (1 - t) * (1 + (t + t ^ 2) + (t + t ^ 2) ^ 2 / 2) - 1 =
        (t ^ 2 / 2) * (1 - t - t ^ 2 - t ^ 3) := by ring
    have hpos : 0 ≤ 1 - t - t ^ 2 - t ^ 3 := by nlinarith
    have hmul : 0 ≤ (t ^ 2 / 2) * (1 - t - t ^ 2 - t ^ 3) := by positivity
    linarith
  exact hpoly.trans (mul_le_mul_of_nonneg_left hexp h1t.le)

private lemma smooth_card_le_exp {K y : ℕ} {η : ℝ}
    (hK : 1 ≤ K) (hy : 3 ≤ y) (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) :
    (((Finset.Icc 1 K).filter (fun j ↦ ∀ p ∈ j.primeFactors, p ≤ y)).card : ℝ) ≤
      Real.exp ((1 - η) * Real.log (K : ℝ) + Real.log (Real.log (y : ℝ)) +
        η * (y : ℝ) ^ η * (Real.log (y : ℝ) + 2) + 8) := by
  let S := (Finset.Icc 1 K).filter (fun j ↦ ∀ p ∈ j.primeFactors, p ≤ y)
  let s : ℝ := 1 - η
  have hs_ge : (3 / 4 : ℝ) ≤ s := by dsimp [s]; linarith
  have hs_pos : 0 < s := by linarith
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 0 < y)
  -- Step 1: |S| * K^(-s) ≤ ∑_{j ∈ S} j^(-s) ≤ ∏_{p ≤ y} (1 - p^(-s))⁻¹.
  have hrankin : (S.card : ℝ) * (K : ℝ) ^ (-s) ≤
      ∏ p ∈ Nat.primesLE y, (1 - (p : ℝ) ^ (-s))⁻¹ := by
    calc (S.card : ℝ) * (K : ℝ) ^ (-s)
        = ∑ _j ∈ S, (K : ℝ) ^ (-s) := by simp
      _ ≤ ∑ j ∈ S, (j : ℝ) ^ (-s) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hjIcc := (Finset.mem_filter.mp hj).1
          have hj1 : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hjIcc).1
          have hjK : (j : ℝ) ≤ (K : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hjIcc).2
          exact Real.rpow_le_rpow_of_nonpos hj1 hjK (by linarith)
      _ ≤ ∏ p ∈ Nat.primesLE y, (1 - (p : ℝ) ^ (-s))⁻¹ := by
          refine sum_rpow_neg_le_prod (fun p hp ↦ Nat.prime_of_mem_primesLE hp) ?_ hs_pos
          intro j hj
          obtain ⟨hjIcc, hjsm⟩ := Finset.mem_filter.mp hj
          refine ⟨by have := (Finset.mem_Icc.mp hjIcc).1; omega, fun p hp ↦ ?_⟩
          exact Nat.mem_primesLE.mpr ⟨hjsm p hp, Nat.prime_of_mem_primeFactors hp⟩
  -- Step 2: Bound each prime factor (1 - p^(-s))⁻¹.
  have h2mem : 2 ∈ Nat.primesLE y := Nat.mem_primesLE.mpr ⟨by omega, Nat.prime_two⟩
  have h2fac : (1 - (2 : ℝ) ^ (-s))⁻¹ ≤ Real.exp 1 := by
    have h2pow : (2 : ℝ) ^ (-s) ≤ (2 : ℝ) ^ (-(3 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    -- Show 2^(-3/4) ≤ 3/5 (i.e. (5/3)^4 = 625/81 < 8 = 2^3).
    have h2lt : (2 : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 3 / 5 := by
      have hpow4 : ((5 / 3 : ℝ)) ^ (4 : ℕ) ≤ (2 : ℝ) ^ (3 : ℕ) := by norm_num
      have h1 : (5 / 3 : ℝ) ≤ (2 : ℝ) ^ (3 / 4 : ℝ) := by
        have := Real.rpow_le_rpow (by positivity) hpow4 (by positivity : (0 : ℝ) ≤ 1 / 4)
        rw [← Real.rpow_natCast (5 / 3 : ℝ), ← Real.rpow_mul (by positivity),
          ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by positivity)] at this
        norm_num at this
        exact this
      rw [Real.rpow_neg (by positivity)]
      calc ((2 : ℝ) ^ (3 / 4 : ℝ))⁻¹ ≤ (5 / 3 : ℝ)⁻¹ :=
            inv_anti₀ (by norm_num) h1
        _ = 3 / 5 := by norm_num
    have h1sub : (2 / 5 : ℝ) ≤ 1 - (2 : ℝ) ^ (-s) := by linarith
    have he_gt : (5 / 2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    calc (1 - (2 : ℝ) ^ (-s))⁻¹ ≤ (2 / 5 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h1sub
      _ = 5 / 2 := by norm_num
      _ ≤ Real.exp 1 := he_gt.le
  have hodd_fac : ∀ p ∈ (Nat.primesLE y).erase 2,
      (1 - (p : ℝ) ^ (-s))⁻¹ ≤ Real.exp ((p : ℝ) ^ (-s) + (p : ℝ) ^ (-(2 * s))) := by
    intro p hp
    have hp_mem : p ∈ Nat.primesLE y := Finset.mem_of_mem_erase hp
    have hp_ne2 : p ≠ 2 := Finset.ne_of_mem_erase hp
    have hpP : p.Prime := Nat.prime_of_mem_primesLE hp_mem
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
      have := hpP.two_le
      exact_mod_cast (show 3 ≤ p by omega)
    have hp_le_half : (p : ℝ) ^ (-s) ≤ 1 / 2 := by
      have h1 : (p : ℝ) ^ (-s) ≤ (3 : ℝ) ^ (-(3 / 4 : ℝ)) := by
        calc (p : ℝ) ^ (-s) ≤ (3 : ℝ) ^ (-s) :=
              Real.rpow_le_rpow_of_nonpos (by norm_num) hp3 (by linarith)
          _ ≤ (3 : ℝ) ^ (-(3 / 4 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have h2 : (3 : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 1 / 2 := by
        have hpow4 : (2 : ℝ) ^ (4 : ℕ) ≤ (3 : ℝ) ^ (3 : ℕ) := by norm_num
        have h3 : (2 : ℝ) ≤ (3 : ℝ) ^ (3 / 4 : ℝ) := by
          have := Real.rpow_le_rpow (by positivity) hpow4 (by positivity : (0 : ℝ) ≤ 1 / 4)
          rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by positivity),
            ← Real.rpow_natCast (3 : ℝ), ← Real.rpow_mul (by positivity)] at this
          norm_num at this
          exact this
        rw [Real.rpow_neg (by positivity)]
        calc ((3 : ℝ) ^ (3 / 4 : ℝ))⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h3
          _ = 1 / 2 := by norm_num
      exact h1.trans h2
    have hsq : ((p : ℝ) ^ (-s)) ^ 2 = (p : ℝ) ^ (-(2 * s)) := by
      rw [← Real.rpow_natCast ((p : ℝ) ^ (-s)), ← Real.rpow_mul (by positivity)]
      congr 1; push_cast; ring
    rw [← hsq]
    exact inv_one_sub_le_exp_add_sq (by positivity) hp_le_half
  -- Step 3: Bound the exponent sums.
  have hsum1 : ∑ p ∈ (Nat.primesLE y).erase 2, (p : ℝ) ^ (-s) ≤
      Real.log (Real.log (y : ℝ)) + 5 + η * (y : ℝ) ^ η * (Real.log (y : ℝ) + 2) := by
    have hsub : (Nat.primesLE y).erase 2 ⊆ Nat.primesLE y := Finset.erase_subset 2 _
    calc ∑ p ∈ (Nat.primesLE y).erase 2, (p : ℝ) ^ (-s)
        ≤ ∑ p ∈ Nat.primesLE y, (p : ℝ) ^ (-s) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
      _ ≤ ∑ p ∈ Nat.primesLE y, ((1 : ℝ) / (p : ℝ) + η * (y : ℝ) ^ η * (Real.log (p : ℝ) / (p : ℝ))) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hpP : p.Prime := Nat.prime_of_mem_primesLE hp
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpP.pos
          have hp_le_y : (p : ℝ) ≤ (y : ℝ) := by exact_mod_cast Nat.le_of_mem_primesLE hp
          have hp_rpow : (p : ℝ) ^ (-s) = (p : ℝ) ^ η / (p : ℝ) := by
            dsimp [s]
            rw [show -(1 - η) = η + (-1 : ℝ) by ring, Real.rpow_add hp_pos, Real.rpow_neg_one,
              div_eq_mul_inv]
          -- Elementary inequality: exp u - 1 ≤ u * exp u for u ≥ 0.
          have hexp_sub : (p : ℝ) ^ η - 1 ≤ η * Real.log (p : ℝ) * (y : ℝ) ^ η := by
            have hu : 0 ≤ η * Real.log (p : ℝ) :=
              mul_nonneg hη0.le (Real.log_nonneg (by exact_mod_cast hpP.one_le))
            have h1 := Real.add_one_le_exp (-(η * Real.log (p : ℝ)))
            have h2 : (p : ℝ) ^ η = Real.exp (η * Real.log (p : ℝ)) := by
              rw [Real.rpow_def_of_pos hp_pos, mul_comm]
            have h3 : Real.exp (η * Real.log (p : ℝ)) - 1 ≤
                (η * Real.log (p : ℝ)) * Real.exp (η * Real.log (p : ℝ)) := by
              have hm := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (η * Real.log (p : ℝ))).le
              rw [add_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at hm
              linarith
            have h4 : (p : ℝ) ^ η ≤ (y : ℝ) ^ η := Real.rpow_le_rpow hp_pos.le hp_le_y hη0.le
            rw [h2]
            calc Real.exp (η * Real.log (p : ℝ)) - 1
                ≤ (η * Real.log (p : ℝ)) * Real.exp (η * Real.log (p : ℝ)) := h3
              _ = (η * Real.log (p : ℝ)) * (p : ℝ) ^ η := by rw [← h2]
              _ ≤ (η * Real.log (p : ℝ)) * (y : ℝ) ^ η := by gcongr
          rw [hp_rpow]
          have hdiv : ((p : ℝ) ^ η - 1) / (p : ℝ) ≤ η * (y : ℝ) ^ η * (Real.log (p : ℝ) / (p : ℝ)) := by
            calc ((p : ℝ) ^ η - 1) / (p : ℝ)
                ≤ (η * Real.log (p : ℝ) * (y : ℝ) ^ η) / (p : ℝ) := by gcongr
              _ = η * (y : ℝ) ^ η * (Real.log (p : ℝ) / (p : ℝ)) := by ring
          linarith [show (p : ℝ) ^ η / (p : ℝ) = 1 / (p : ℝ) + ((p : ℝ) ^ η - 1) / (p : ℝ) by ring]
      _ = (∑ p ∈ Nat.primesLE y, (1 : ℝ) / (p : ℝ)) + η * (y : ℝ) ^ η * mertensS y := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
      _ ≤ (Real.log (Real.log (y : ℝ)) + 5) + η * (y : ℝ) ^ η * (Real.log (y : ℝ) + 2) := by
          have h1 := sum_inv_primesLE_le (by omega : 2 ≤ y)
          have h2 : mertensS y ≤ Real.log (y : ℝ) + 2 :=
            (mertensS_le (by omega)).trans (by linarith [log_four_lt_two])
          have h3 : 0 ≤ η * (y : ℝ) ^ η := by positivity
          nlinarith
  have hsum2 : ∑ p ∈ (Nat.primesLE y).erase 2, (p : ℝ) ^ (-(2 * s)) ≤ 2 := by
    have hsub : (Nat.primesLE y).erase 2 ⊆ Finset.Icc 2 y := fun p hp ↦
      Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE (Finset.mem_of_mem_erase hp)).two_le,
        Nat.le_of_mem_primesLE (Finset.mem_of_mem_erase hp)⟩
    calc ∑ p ∈ (Nat.primesLE y).erase 2, (p : ℝ) ^ (-(2 * s))
        ≤ ∑ k ∈ Finset.Icc 2 y, (k : ℝ) ^ (-(2 * s)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
      _ ≤ ∑ k ∈ Finset.Icc 2 y, (1 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by linarith
          have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
          have h1 : (k : ℝ) ^ (-(2 * s)) ≤ (k : ℝ) ^ (-(3 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hk1 (by linarith)
          have h2 : (k : ℝ) ^ (-(3 / 2 : ℝ)) = (1 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)) := by
            rw [Real.sqrt_eq_rpow, Real.rpow_neg hk_pos.le, one_div]
            congr 1
            rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hk_pos, Real.rpow_one]
          exact h1.trans_eq h2
      _ ≤ 2 := sum_inv_mul_sqrt_le_two y
  -- Step 4: Combine everything.
  have hprod_le : ∏ p ∈ Nat.primesLE y, (1 - (p : ℝ) ^ (-s))⁻¹ ≤
      Real.exp (Real.log (Real.log (y : ℝ)) + η * (y : ℝ) ^ η * (Real.log (y : ℝ) + 2) + 8) := by
    rw [← Finset.mul_prod_erase _ _ h2mem]
    have hodd_prod : ∏ p ∈ (Nat.primesLE y).erase 2, (1 - (p : ℝ) ^ (-s))⁻¹ ≤
        Real.exp (∑ p ∈ (Nat.primesLE y).erase 2, ((p : ℝ) ^ (-s) + (p : ℝ) ^ (-(2 * s)))) := by
      calc ∏ p ∈ (Nat.primesLE y).erase 2, (1 - (p : ℝ) ^ (-s))⁻¹
          ≤ ∏ p ∈ (Nat.primesLE y).erase 2, Real.exp ((p : ℝ) ^ (-s) + (p : ℝ) ^ (-(2 * s))) := by
            refine prod_le_prod_nonneg (fun p hp ↦ ?_) hodd_fac
            have hpP : p.Prime := Nat.prime_of_mem_primesLE (Finset.mem_of_mem_erase hp)
            have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hpP.one_lt
            have hlt : (p : ℝ) ^ (-s) < 1 :=
              Real.rpow_lt_one_of_one_lt_of_neg hp1 (neg_lt_zero.mpr hs_pos)
            exact inv_nonneg.mpr (by linarith)
        _ = Real.exp (∑ p ∈ (Nat.primesLE y).erase 2, ((p : ℝ) ^ (-s) + (p : ℝ) ^ (-(2 * s)))) :=
            (Real.exp_sum _ _).symm
    calc (1 - (2 : ℝ) ^ (-s))⁻¹ * ∏ p ∈ (Nat.primesLE y).erase 2, (1 - (p : ℝ) ^ (-s))⁻¹
        ≤ Real.exp 1 *
            Real.exp (∑ p ∈ (Nat.primesLE y).erase 2, ((p : ℝ) ^ (-s) + (p : ℝ) ^ (-(2 * s)))) := by
          refine mul_le_mul h2fac hodd_prod ?_ (Real.exp_pos 1).le
          refine Finset.prod_nonneg fun p hp ↦ ?_
          have hpP : p.Prime := Nat.prime_of_mem_primesLE (Finset.mem_of_mem_erase hp)
          have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hpP.one_lt
          have hlt : (p : ℝ) ^ (-s) < 1 :=
            Real.rpow_lt_one_of_one_lt_of_neg hp1 (neg_lt_zero.mpr hs_pos)
          exact inv_nonneg.mpr (by linarith)
      _ = Real.exp (1 + ((∑ p ∈ (Nat.primesLE y).erase 2, (p : ℝ) ^ (-s)) +
            ∑ p ∈ (Nat.primesLE y).erase 2, (p : ℝ) ^ (-(2 * s)))) := by
          rw [← Real.exp_add, Finset.sum_add_distrib]
      _ ≤ Real.exp (Real.log (Real.log (y : ℝ)) + η * (y : ℝ) ^ η * (Real.log (y : ℝ) + 2) + 8) :=
          Real.exp_le_exp.mpr (by linarith [hsum1, hsum2])
  have hKs : (K : ℝ) ^ s = Real.exp (s * Real.log (K : ℝ)) := by
    rw [Real.rpow_def_of_pos hK_pos, mul_comm]
  calc (S.card : ℝ)
      = (S.card : ℝ) * (K : ℝ) ^ (-s) * (K : ℝ) ^ s := by
        rw [mul_assoc, ← Real.rpow_add hK_pos, neg_add_cancel, Real.rpow_zero, mul_one]
    _ ≤ (∏ p ∈ Nat.primesLE y, (1 - (p : ℝ) ^ (-s))⁻¹) * (K : ℝ) ^ s := by gcongr
    _ ≤ Real.exp (Real.log (Real.log (y : ℝ)) + η * (y : ℝ) ^ η * (Real.log (y : ℝ) + 2) + 8) *
          Real.exp (s * Real.log (K : ℝ)) := by
        rw [hKs]
        gcongr
    _ = Real.exp ((1 - η) * Real.log (K : ℝ) + Real.log (Real.log (y : ℝ)) +
          η * (y : ℝ) ^ η * (Real.log (y : ℝ) + 2) + 8) := by
        rw [← Real.exp_add]
        congr 1; dsimp [s]; ring

/-! ### Section 6: Three-Stage CRT Covering -/

private lemma greedy_sieve (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (S : Finset ℕ) :
    ∃ a : ℕ → ℕ,
      (((S.filter (fun j ↦ ∀ p ∈ P, ¬ p ∣ a p + j)).card : ℝ)) ≤
        (S.card : ℝ) * ∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ)) := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    refine ⟨fun _ ↦ 0, ?_⟩
    simp
  | @insert p P' hp_not ih =>
    have hp : p.Prime := hP p (Finset.mem_insert_self p P')
    have hP' : ∀ q ∈ P', q.Prime := fun q hq ↦ hP q (Finset.mem_insert_of_mem hq)
    obtain ⟨a', ha'⟩ := ih hP'
    let S' := S.filter (fun j ↦ ∀ q ∈ P', ¬ q ∣ a' q + j)
    -- Every j ∈ S' is covered by a unique residue r ∈ Finset.range p.
    have hsum_card : ∑ r ∈ Finset.range p, (S'.filter (fun j ↦ p ∣ r + j)).card = S'.card := by
      have hcard_eq : ∀ r ∈ Finset.range p,
          (S'.filter (fun j ↦ p ∣ r + j)).card =
            ∑ j ∈ S', if p ∣ r + j then 1 else 0 := fun r _ ↦ by simp [Finset.sum_boole]
      rw [Finset.sum_congr rfl hcard_eq, Finset.sum_comm]
      calc ∑ j ∈ S', ∑ r ∈ Finset.range p, (if p ∣ r + j then 1 else 0)
          = ∑ _j ∈ S', 1 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            let r₀ := (p - j % p) % p
            have hr₀_mem : r₀ ∈ Finset.range p := Finset.mem_range.mpr (Nat.mod_lt _ hp.pos)
            have hr₀_dvd : p ∣ r₀ + j := by
              have hlt : j % p < p := Nat.mod_lt j hp.pos
              have hle : j % p ≤ j := Nat.mod_le j p
              rw [Nat.dvd_iff_mod_eq_zero]
              dsimp [r₀]
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              have h1 : p - j % p + j = p + (j - j % p) := by omega
              rw [h1, Nat.add_mod_left]
              have h2 : j - j % p = p * (j / p) := by
                have := Nat.div_add_mod j p
                omega
              rw [h2, Nat.mul_mod_right]
            have huniq : ∀ r ∈ Finset.range p, p ∣ r + j ↔ r = r₀ := by
              intro r hr
              have hr_lt : r < p := Finset.mem_range.mp hr
              have hr₀_lt : r₀ < p := Finset.mem_range.mp hr₀_mem
              constructor
              · intro hdvd
                have hdvd_diff : (p : ℤ) ∣ (r : ℤ) - (r₀ : ℤ) := by
                  have hZ1 : (p : ℤ) ∣ (r : ℤ) + (j : ℤ) := by exact_mod_cast hdvd
                  have hZ2 : (p : ℤ) ∣ (r₀ : ℤ) + (j : ℤ) := by exact_mod_cast hr₀_dvd
                  simpa using dvd_sub hZ1 hZ2
                obtain ⟨k, hk⟩ := hdvd_diff
                have hk0 : k = 0 := by nlinarith
                rw [hk0, mul_zero] at hk
                omega
              · rintro rfl; exact hr₀_dvd
            calc ∑ r ∈ Finset.range p, (if p ∣ r + j then 1 else 0)
                = ∑ r ∈ Finset.range p, (if r = r₀ then 1 else 0) :=
                  Finset.sum_congr rfl fun r hr ↦ by simp [huniq r hr]
              _ = 1 := by rw [Finset.sum_ite_eq']; simp [hr₀_mem]
        _ = S'.card := by simp
    -- By averaging, some r₀ ∈ range p covers at least S'.card / p elements.
    obtain ⟨r₀, hr₀_mem, hr₀_ge⟩ :
        ∃ r₀ ∈ Finset.range p, (S'.card : ℝ) / (p : ℝ) ≤
          ((S'.filter (fun j ↦ p ∣ r₀ + j)).card : ℝ) := by
      by_contra h
      push Not at h
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
      have hlt : ∑ r ∈ Finset.range p, ((S'.filter (fun j ↦ p ∣ r + j)).card : ℝ) <
          ∑ _r ∈ Finset.range p, (S'.card : ℝ) / (p : ℝ) :=
        Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hp.ne_zero) h
      have hsumR : ∑ r ∈ Finset.range p, ((S'.filter (fun j ↦ p ∣ r + j)).card : ℝ) =
          (S'.card : ℝ) := by exact_mod_cast hsum_card
      rw [hsumR, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_div_cancel₀ _ hp_pos.ne'] at hlt
      exact lt_irrefl _ hlt
    refine ⟨fun q ↦ if q = p then r₀ else a' q, ?_⟩
    have hfilt_eq : S.filter (fun j ↦ ∀ q ∈ insert p P', ¬ q ∣ (if q = p then r₀ else a' q) + j) =
        S'.filter (fun j ↦ ¬ p ∣ r₀ + j) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_insert, S']
      constructor
      · rintro ⟨hjS, hfor⟩
        refine ⟨⟨hjS, fun q hq ↦ ?_⟩, ?_⟩
        · have hqp : q ≠ p := fun h ↦ hp_not (h ▸ hq)
          simpa [hqp] using hfor q (Or.inr hq)
        · simpa using hfor p (Or.inl rfl)
      · rintro ⟨⟨hjS, hP'j⟩, hnotp⟩
        refine ⟨hjS, fun q hq ↦ ?_⟩
        rcases hq with rfl | hq'
        · simpa using hnotp
        · have hqp : q ≠ p := fun h ↦ hp_not (h ▸ hq')
          simpa [hqp] using hP'j q hq'
    rw [hfilt_eq, Finset.prod_insert hp_not]
    have hcomp : (S'.filter (fun j ↦ ¬ p ∣ r₀ + j)).card +
        (S'.filter (fun j ↦ p ∣ r₀ + j)).card = S'.card := by
      have hdisj : Disjoint (S'.filter (fun j ↦ ¬ p ∣ r₀ + j))
          (S'.filter (fun j ↦ p ∣ r₀ + j)) := by
        rw [Finset.disjoint_filter]
        intro j _ h1 h2; exact h1 h2
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1
      ext j
      simp only [Finset.mem_union, Finset.mem_filter]
      tauto
    have hcompR : ((S'.filter (fun j ↦ ¬ p ∣ r₀ + j)).card : ℝ) +
        ((S'.filter (fun j ↦ p ∣ r₀ + j)).card : ℝ) = (S'.card : ℝ) := by exact_mod_cast hcomp
    have hstep : ((S'.filter (fun j ↦ ¬ p ∣ r₀ + j)).card : ℝ) ≤
        (1 - (1 : ℝ) / (p : ℝ)) * (S'.card : ℝ) := by
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
      have : (1 - (1 : ℝ) / (p : ℝ)) * (S'.card : ℝ) =
          (S'.card : ℝ) - (S'.card : ℝ) / (p : ℝ) := by ring
      linarith
    have hfac_nn : 0 ≤ 1 - (1 : ℝ) / (p : ℝ) := by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      have : (1 : ℝ) / (p : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      linarith
    calc ((S'.filter (fun j ↦ ¬ p ∣ r₀ + j)).card : ℝ)
        ≤ (1 - (1 : ℝ) / (p : ℝ)) * (S'.card : ℝ) := hstep
      _ ≤ (1 - (1 : ℝ) / (p : ℝ)) * ((S.card : ℝ) * ∏ q ∈ P', (1 - (1 : ℝ) / (q : ℝ))) :=
          mul_le_mul_of_nonneg_left ha' hfac_nn
      _ = (S.card : ℝ) * ((1 - (1 : ℝ) / (p : ℝ)) * ∏ q ∈ P', (1 - (1 : ℝ) / (q : ℝ))) := by ring

private lemma exists_crt_primorial (x : ℕ) (a : ℕ → ℕ) :
    ∃ r < primorial x, ∀ p ∈ Nat.primesLE x, r ≡ a p [MOD p] := by
  have hs : ∀ p ∈ Nat.primesLE x, p ≠ 0 := fun p hp ↦ (Nat.prime_of_mem_primesLE hp).ne_zero
  have hpp : Set.Pairwise (Nat.primesLE x : Set ℕ) (Function.onFun Nat.Coprime id) := by
    intro p hp q hq hne
    exact (Nat.coprime_primes (Nat.prime_of_mem_primesLE hp) (Nat.prime_of_mem_primesLE hq)).mpr hne
  let res := Nat.chineseRemainderOfFinset a id (Nat.primesLE x) hs hpp
  refine ⟨res.1, ?_, res.2⟩
  have hlt := Nat.chineseRemainderOfFinset_lt_prod a id hs hpp
  simpa only [id_eq, ← primorial_eq_prod_primesLE] using hlt

/-- Three-stage CRT covering bound on `∑_{j=1}^K 1 / gcd(r + j, x#)`. -/
private lemma exists_good_residue {x K W₁ y z : ℕ}
    (hW₁ : 1 ≤ W₁) (hWy : W₁ < y) (hyz : y < z) (hzx : z < x)
    (hcard :
      (((Finset.Icc 1 K).filter (fun j ↦ ∃ q ∈ j.primeFactors, z < q)).card : ℝ) *
        ∏ p ∈ Nat.primesLE y \ Nat.primesLE W₁, (1 - (1 : ℝ) / (p : ℝ)) ≤
      ((Nat.primesLE x \ Nat.primesLE z).card : ℝ)) :
    ∃ r < primorial x,
      ∑ j ∈ Finset.Icc 1 K, (1 : ℝ) / (Nat.gcd (r + j) (primorial x) : ℝ) ≤
        (K : ℝ) / (y : ℝ) +
        (((Finset.Icc 1 K).filter (fun j ↦ ∀ p ∈ j.primeFactors, p ≤ y)).card : ℝ) +
        (((Finset.Icc 1 K).filter (fun j ↦ ∃ q ∈ j.primeFactors, z < q)).card : ℝ) / (W₁ : ℝ) +
        ((Nat.primesLE x \ Nat.primesLE z).card : ℝ) / (z : ℝ) := by
  classical
  let SetA := (Finset.Icc 1 K).filter (fun j ↦ ∀ p ∈ j.primeFactors, p ≤ y)
  let SetB := (Finset.Icc 1 K).filter (fun j ↦ ∃ q ∈ j.primeFactors, z < q)
  let P2 := Nat.primesLE y \ Nat.primesLE W₁
  let P3 := Nat.primesLE x \ Nat.primesLE z
  have hP2 : ∀ p ∈ P2, p.Prime := fun p hp ↦ Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp hp).1
  obtain ⟨a₂, ha₂⟩ := greedy_sieve P2 hP2 SetB
  let Srem := SetB.filter (fun j ↦ ∀ p ∈ P2, ¬ p ∣ a₂ p + j)
  have hSrem_le : Srem.card ≤ P3.card := by
    have hR : (Srem.card : ℝ) ≤ (P3.card : ℝ) := ha₂.trans hcard
    exact_mod_cast hR
  -- Construct an injection emb : Srem ↪ P3.
  have hemb_nonempty : Nonempty (Srem ↪ P3) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_coe] using hSrem_le)
  obtain ⟨emb⟩ := hemb_nonempty
  -- Define congruence residues a(p) for all primes p ≤ x.
  let a : ℕ → ℕ := fun p ↦
    if p ∈ P2 then a₂ p
    else if h : ∃ j : Srem, (emb j : ℕ) = p then
      (p - ((Classical.choose h : Srem) : ℕ) % p) % p
    else 0
  obtain ⟨r, hr_lt, hr_mod⟩ := exists_crt_primorial x a
  refine ⟨r, hr_lt, ?_⟩
  have hM_pos : 0 < primorial x := primorial_pos x
  -- Pointwise bound on 1 / gcd(r + j, x#) for each j ∈ Icc 1 K.
  have hpt : ∀ j ∈ Finset.Icc 1 K,
      (1 : ℝ) / (Nat.gcd (r + j) (primorial x) : ℝ) ≤
        (1 : ℝ) / (y : ℝ) +
        (if j ∈ SetA then (1 : ℝ) else 0) +
        (if j ∈ SetB then (1 : ℝ) / (W₁ : ℝ) else 0) +
        (if j ∈ Srem then (1 : ℝ) / (z : ℝ) else 0) := by
    intro j hj
    have hd_pos : 1 ≤ Nat.gcd (r + j) (primorial x) := Nat.gcd_pos_of_pos_right _ hM_pos
    have hd_posR : (0 : ℝ) < (Nat.gcd (r + j) (primorial x) : ℝ) := by exact_mod_cast hd_pos
    have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 0 < y)
    have hW₁_pos : (0 : ℝ) < (W₁ : ℝ) := by exact_mod_cast hW₁
    have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
    have h1_nn : (0 : ℝ) ≤ (1 : ℝ) / (y : ℝ) := by positivity
    have hA_nn : (0 : ℝ) ≤ if j ∈ SetA then (1 : ℝ) else 0 := by split_ifs <;> positivity
    have hB_nn : (0 : ℝ) ≤ if j ∈ SetB then (1 : ℝ) / (W₁ : ℝ) else 0 := by split_ifs <;> positivity
    have hS_nn : (0 : ℝ) ≤ if j ∈ Srem then (1 : ℝ) / (z : ℝ) else 0 := by split_ifs <;> positivity
    by_cases hjA : j ∈ SetA
    · have hle1 : (1 : ℝ) / (Nat.gcd (r + j) (primorial x) : ℝ) ≤ 1 :=
        (div_le_one hd_posR).mpr (by exact_mod_cast hd_pos)
      simp only [hjA, ↓reduceIte]
      linarith
    · by_cases hjB : j ∈ SetB
      · by_cases hjS : j ∈ Srem
        · -- Stage 3: emb ⟨j, hjS⟩ ∈ P3 divides r + j and primorial x.
          let p : ℕ := (emb ⟨j, hjS⟩ : ℕ)
          have hpP3 : p ∈ P3 := (emb ⟨j, hjS⟩).2
          have hp_le_x : p ≤ x := Nat.le_of_mem_primesLE (Finset.mem_sdiff.mp hpP3).1
          have hp_gt_z : z < p := by
            by_contra hle
            push Not at hle
            exact (Finset.mem_sdiff.mp hpP3).2
              (Nat.mem_primesLE.mpr ⟨hle, Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp hpP3).1⟩)
          have hpP : p.Prime := Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp hpP3).1
          have hp_notP2 : p ∉ P2 := by
            intro h
            have := Nat.le_of_mem_primesLE (Finset.mem_sdiff.mp h).1
            omega
          have hex : ∃ j' : Srem, (emb j' : ℕ) = p := ⟨⟨j, hjS⟩, rfl⟩
          have hchoose : ((Classical.choose hex : Srem) : ℕ) = j := by
            have hspec := Classical.choose_spec hex
            have hEq : emb (Classical.choose hex) = emb ⟨j, hjS⟩ := Subtype.ext hspec
            exact congr_arg Subtype.val (emb.injective hEq)
          have hap : a p = (p - j % p) % p := by
            dsimp only [a]
            simp only [hp_notP2, ↓reduceIte, hex, ↓reduceDIte]
            rw [hchoose]
          have hp_dvd_aj : p ∣ a p + j := by
            rw [hap, Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have hlt : j % p < p := Nat.mod_lt j hpP.pos
            have hle : j % p ≤ j := Nat.mod_le j p
            have h1 : p - j % p + j = p + (j - j % p) := by omega
            have h2 : j - j % p = p * (j / p) := by have := Nat.div_add_mod j p; omega
            rw [h1, Nat.add_mod_left, h2, Nat.mul_mod_right]
          have hrmod : r ≡ a p [MOD p] := hr_mod p (Finset.mem_sdiff.mp hpP3).1
          have hp_dvd_rj : p ∣ r + j := by
            rw [Nat.dvd_iff_mod_eq_zero]
            have h1 : r + j ≡ a p + j [MOD p] := hrmod.add_right j
            rw [h1, Nat.dvd_iff_mod_eq_zero.mp hp_dvd_aj]
          have hp_dvd_M : p ∣ primorial x := by
            rw [primorial_eq_prod_primesLE]
            exact Finset.dvd_prod_of_mem _ (Finset.mem_sdiff.mp hpP3).1
          have hp_dvd_d : p ∣ Nat.gcd (r + j) (primorial x) := Nat.dvd_gcd hp_dvd_rj hp_dvd_M
          have hz_le_d : (z : ℝ) ≤ (Nat.gcd (r + j) (primorial x) : ℝ) := by
            have : z ≤ Nat.gcd (r + j) (primorial x) :=
              hp_gt_z.le.trans (Nat.le_of_dvd hd_pos hp_dvd_d)
            exact_mod_cast this
          have hinv : (1 : ℝ) / (Nat.gcd (r + j) (primorial x) : ℝ) ≤ (1 : ℝ) / (z : ℝ) := by
            gcongr
          simp only [hjS, ↓reduceIte]
          linarith
        · -- Stage 2 hit: some p ∈ P2 divides a₂ p + j, hence divides r + j and x#.
          have hex : ∃ p ∈ P2, p ∣ a₂ p + j := by
            by_contra h
            push Not at h
            exact hjS (Finset.mem_filter.mpr ⟨hjB, h⟩)
          obtain ⟨p, hpP2, hp_dvd_aj⟩ := hex
          have hp_le_y : p ≤ y := Nat.le_of_mem_primesLE (Finset.mem_sdiff.mp hpP2).1
          have hpP : p.Prime := hP2 p hpP2
          have hp_gt_W₁ : W₁ < p := by
            by_contra hle
            push Not at hle
            exact (Finset.mem_sdiff.mp hpP2).2 (Nat.mem_primesLE.mpr ⟨hle, hpP⟩)
          have hp_le_x : p ∈ Nat.primesLE x := Nat.mem_primesLE.mpr ⟨by omega, hpP⟩
          have hap : a p = a₂ p := by dsimp only [a]; simp [hpP2]
          have hrmod : r ≡ a₂ p [MOD p] := hap ▸ hr_mod p hp_le_x
          have hp_dvd_rj : p ∣ r + j := by
            rw [Nat.dvd_iff_mod_eq_zero]
            have h1 : r + j ≡ a₂ p + j [MOD p] := hrmod.add_right j
            rw [h1, Nat.dvd_iff_mod_eq_zero.mp hp_dvd_aj]
          have hp_dvd_M : p ∣ primorial x := by
            rw [primorial_eq_prod_primesLE]
            exact Finset.dvd_prod_of_mem _ hp_le_x
          have hp_dvd_d : p ∣ Nat.gcd (r + j) (primorial x) := Nat.dvd_gcd hp_dvd_rj hp_dvd_M
          have hW₁_le_d : (W₁ : ℝ) ≤ (Nat.gcd (r + j) (primorial x) : ℝ) := by
            have : W₁ ≤ Nat.gcd (r + j) (primorial x) :=
              hp_gt_W₁.le.trans (Nat.le_of_dvd hd_pos hp_dvd_d)
            exact_mod_cast this
          have hinv : (1 : ℝ) / (Nat.gcd (r + j) (primorial x) : ℝ) ≤ (1 : ℝ) / (W₁ : ℝ) := by
            gcongr
          simp only [hjB, ↓reduceIte]
          linarith
      · -- Stage 1: j ∉ SetA and j ∉ SetB, so j has a prime factor p ∈ (y, z].
        have hex_p : ∃ p ∈ j.primeFactors, y < p := by
          by_contra h
          push Not at h
          exact hjA (Finset.mem_filter.mpr ⟨hj, h⟩)
        obtain ⟨p, hpj, hp_gt_y⟩ := hex_p
        have hp_le_z : p ≤ z := by
          by_contra hgt
          push Not at hgt
          exact hjB (Finset.mem_filter.mpr ⟨hj, p, hpj, hgt⟩)
        have hpP : p.Prime := Nat.prime_of_mem_primeFactors hpj
        have hp_le_x : p ∈ Nat.primesLE x := Nat.mem_primesLE.mpr ⟨by omega, hpP⟩
        have hp_notP2 : p ∉ P2 := by
          intro h; have := Nat.le_of_mem_primesLE (Finset.mem_sdiff.mp h).1; omega
        have hp_notP3 : ¬ ∃ j' : Srem, (emb j' : ℕ) = p := by
          rintro ⟨j', hj'⟩
          have hmem : p ∈ P3 := hj' ▸ (emb j').2
          have hnot : p ∉ Nat.primesLE z := (Finset.mem_sdiff.mp hmem).2
          exact hnot (Nat.mem_primesLE.mpr ⟨hp_le_z, hpP⟩)
        have hap : a p = 0 := by
          dsimp only [a]
          simp [hp_notP2, hp_notP3]
        have hrmod : r ≡ 0 [MOD p] := hap ▸ hr_mod p hp_le_x
        have hp_dvd_r : p ∣ r := Nat.dvd_iff_mod_eq_zero.mpr hrmod
        have hp_dvd_j : p ∣ j := Nat.dvd_of_mem_primeFactors hpj
        have hp_dvd_rj : p ∣ r + j := dvd_add hp_dvd_r hp_dvd_j
        have hp_dvd_M : p ∣ primorial x := by
          rw [primorial_eq_prod_primesLE]
          exact Finset.dvd_prod_of_mem _ hp_le_x
        have hp_dvd_d : p ∣ Nat.gcd (r + j) (primorial x) := Nat.dvd_gcd hp_dvd_rj hp_dvd_M
        have hy_le_d : (y : ℝ) ≤ (Nat.gcd (r + j) (primorial x) : ℝ) := by
          have : y ≤ Nat.gcd (r + j) (primorial x) :=
            hp_gt_y.le.trans (Nat.le_of_dvd hd_pos hp_dvd_d)
          exact_mod_cast this
        have hinv : (1 : ℝ) / (Nat.gcd (r + j) (primorial x) : ℝ) ≤ (1 : ℝ) / (y : ℝ) := by
          gcongr
        linarith
  -- Sum the pointwise inequality over j ∈ Icc 1 K.
  have hsum := Finset.sum_le_sum hpt
  simp_rw [Finset.sum_add_distrib] at hsum
  have h1 : ∑ _j ∈ Finset.Icc 1 K, (1 : ℝ) / (y : ℝ) = (K : ℝ) / (y : ℝ) := by
    simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    ring
  have h2 : ∑ j ∈ Finset.Icc 1 K, (if j ∈ SetA then (1 : ℝ) else 0) = (SetA.card : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext j; simp only [Finset.mem_filter, SetA]; tauto
  have h3 : ∑ j ∈ Finset.Icc 1 K, (if j ∈ SetB then (1 : ℝ) / (W₁ : ℝ) else 0) =
      (SetB.card : ℝ) / (W₁ : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have heq : (Finset.Icc 1 K).filter (· ∈ SetB) = SetB := by
      ext j; simp only [Finset.mem_filter, SetB]; tauto
    rw [heq]; ring
  have h4 : ∑ j ∈ Finset.Icc 1 K, (if j ∈ Srem then (1 : ℝ) / (z : ℝ) else 0) ≤
      (P3.card : ℝ) / (z : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have heq : (Finset.Icc 1 K).filter (· ∈ Srem) = Srem := by
      ext j; simp only [Finset.mem_filter, Srem, SetB]; tauto
    rw [heq]
    have hSremR : (Srem.card : ℝ) ≤ (P3.card : ℝ) := by exact_mod_cast hSrem_le
    have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
    calc (Srem.card : ℝ) * ((1 : ℝ) / (z : ℝ)) = (Srem.card : ℝ) / (z : ℝ) := by ring
      _ ≤ (P3.card : ℝ) / (z : ℝ) := by gcongr
  rw [h1, h2, h3] at hsum
  linarith

/-! ### Section 7A: Averaging Assembly and Counting Helpers -/

private lemma sum_inv_sq_le_two (N : ℕ) :
    ∑ s ∈ Finset.Icc 1 N, (1 : ℝ) / ((s : ℝ) ^ 2) ≤ 2 := by
  by_cases hN0 : N = 0
  · subst hN0; simp
  · have hN1 : 1 ≤ N := by omega
    have hsplit : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
      ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have htail : ∑ s ∈ Finset.Icc 2 N, (1 : ℝ) / ((s : ℝ) ^ 2) ≤ 1 := by
      by_cases hN2 : N < 2
      · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; norm_num
      · push Not at hN2
        calc ∑ s ∈ Finset.Icc 2 N, (1 : ℝ) / ((s : ℝ) ^ 2)
            ≤ ∑ s ∈ Finset.Icc 2 N, (1 / ((s - 1 : ℕ) : ℝ) - 1 / (s : ℝ)) := by
              refine Finset.sum_le_sum fun s hs ↦ ?_
              have hs2 : 2 ≤ s := (Finset.mem_Icc.mp hs).1
              have hs2R : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs2
              have hsub : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
                simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ s)
              rw [hsub]
              have hs_ne : (s : ℝ) ≠ 0 := by linarith
              have hsm1_ne : (s : ℝ) - 1 ≠ 0 := by linarith
              have hEq : 1 / ((s : ℝ) - 1) - 1 / (s : ℝ) = 1 / ((s : ℝ) * ((s : ℝ) - 1)) := by
                field_simp
                ring
              rw [hEq]
              gcongr
              · nlinarith
              · nlinarith
          _ = ∑ s ∈ Finset.Ico 1 N, (1 / (s : ℝ) - 1 / ((s + 1 : ℕ) : ℝ)) := by
              refine Finset.sum_nbij (fun s ↦ s - 1) ?_ ?_ ?_ ?_
              · intro s hs; have := Finset.mem_Icc.mp hs; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
              · intro s₁ hs₁ s₂ hs₂ hEq
                have h1 := (Finset.mem_Icc.mp hs₁).1
                have h2 := (Finset.mem_Icc.mp hs₂).1
                dsimp only at hEq; omega
              · intro j hj
                have := Finset.mem_Ico.mp hj
                exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.add_sub_cancel j 1⟩
              · intro s hs
                have h1 := (Finset.mem_Icc.mp hs).1
                have hEq : s - 1 + 1 = s := by omega
                rw [hEq]
          _ = 1 - 1 / (N : ℝ) := by
              rw [sum_Ico_sub_rev_telescope (fun s ↦ 1 / (s : ℝ)) hN1]; simp
          _ ≤ 1 := by
              have hnn : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
              linarith
    norm_num at *
    linarith

/-- Upper bound on the number of integers in `[1, K]` having a prime factor `> z`. -/
private lemma setB_card_le {K z : ℕ} {C : ℝ} (hz : 2 ≤ z) (hC : 0 ≤ C)
    (hpi : ∀ X : ℝ, (z : ℝ) ≤ X → (Nat.primeCounting ⌊X⌋₊ : ℝ) ≤ C * X / Real.log X) :
    (((Finset.Icc 1 K).filter (fun j ↦ ∃ q ∈ j.primeFactors, z < q)).card : ℝ) ≤
      (C * (K : ℝ) / Real.log (z : ℝ)) * (1 + Real.log (((K / z : ℕ) : ℝ) + 1)) := by
  classical
  let SetB := (Finset.Icc 1 K).filter (fun j ↦ ∃ q ∈ j.primeFactors, z < q)
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
  have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  -- Cover SetB by ⋃_{m ∈ Icc 1 (K / z)} {m * q | q ∈ primesLE (K / m)}.
  have hsub : SetB ⊆ (Finset.Icc 1 (K / z)).biUnion
      (fun m ↦ (Nat.primesLE (K / m)).image (fun q ↦ m * q)) := by
    intro j hj
    obtain ⟨hjIcc, q, hqpf, hqz⟩ := Finset.mem_filter.mp hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hjIcc).1
    have hjK : j ≤ K := (Finset.mem_Icc.mp hjIcc).2
    have hqP : q.Prime := Nat.prime_of_mem_primeFactors hqpf
    have hqdvd : q ∣ j := Nat.dvd_of_mem_primeFactors hqpf
    let m := j / q
    have hmq : m * q = j := Nat.div_mul_cancel hqdvd
    have hm1 : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd hj1 hqdvd) hqP.pos
    have hmz : m ≤ K / z := by
      refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
      have : m * z ≤ m * q := Nat.mul_le_mul_left m hqz.le
      omega
    have hqKm : q ≤ K / m := by
      refine (Nat.le_div_iff_mul_le hm1).mpr ?_
      rw [mul_comm, hmq]; exact hjK
    refine Finset.mem_biUnion.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm1, hmz⟩, ?_⟩
    exact Finset.mem_image.mpr ⟨q, Nat.mem_primesLE.mpr ⟨hqKm, hqP⟩, hmq⟩
  have hcard_nat : SetB.card ≤ ∑ m ∈ Finset.Icc 1 (K / z), (Nat.primesLE (K / m)).card := by
    calc SetB.card
        ≤ ((Finset.Icc 1 (K / z)).biUnion
            (fun m ↦ (Nat.primesLE (K / m)).image (fun q ↦ m * q))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ m ∈ Finset.Icc 1 (K / z), ((Nat.primesLE (K / m)).image (fun q ↦ m * q)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ m ∈ Finset.Icc 1 (K / z), (Nat.primesLE (K / m)).card :=
          Finset.sum_le_sum fun m _ ↦ Finset.card_image_le
  have hcardR : (SetB.card : ℝ) ≤ ∑ m ∈ Finset.Icc 1 (K / z), (Nat.primeCounting (K / m) : ℝ) := by
    have h1 : (SetB.card : ℝ) ≤ ∑ m ∈ Finset.Icc 1 (K / z), ((Nat.primesLE (K / m)).card : ℝ) := by
      exact_mod_cast hcard_nat
    refine h1.trans_eq (Finset.sum_congr rfl fun m _ ↦ ?_)
    rw [Nat.primesLE_card_eq_primeCounting]
  -- Bound each π(K / m) using hpi with X = K / m ≥ z.
  have hterm : ∀ m ∈ Finset.Icc 1 (K / z),
      (Nat.primeCounting (K / m) : ℝ) ≤ (C * (K : ℝ) / Real.log (z : ℝ)) * ((1 : ℝ) / (m : ℝ)) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmz : m ≤ K / z := (Finset.mem_Icc.mp hm).2
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hmz_mul : m * z ≤ K := by
      have := Nat.mul_le_mul_right z hmz
      have := Nat.div_mul_le_self K z
      omega
    have hz_le_Km : (z : ℝ) ≤ (K : ℝ) / (m : ℝ) := by
      rw [le_div_iff₀ hm_pos]
      have : z * m ≤ K := by linarith
      exact_mod_cast this
    have hfl : ⌊(K : ℝ) / (m : ℝ)⌋₊ = K / m := by
      rw [Nat.floor_eq_iff (by positivity)]
      constructor
      · rw [le_div_iff₀ hm_pos]
        exact_mod_cast Nat.div_mul_le_self K m
      · rw [div_lt_iff₀ hm_pos]
        have hlt : K < (K / m + 1) * m := by
          have := Nat.div_add_mod K m
          have := Nat.mod_lt K hm1
          nlinarith
        exact_mod_cast hlt
    have h1 := hpi ((K : ℝ) / (m : ℝ)) hz_le_Km
    rw [hfl] at h1
    have hlog_ge : Real.log (z : ℝ) ≤ Real.log ((K : ℝ) / (m : ℝ)) :=
      Real.log_le_log hz_pos hz_le_Km
    calc (Nat.primeCounting (K / m) : ℝ)
        ≤ C * ((K : ℝ) / (m : ℝ)) / Real.log ((K : ℝ) / (m : ℝ)) := h1
      _ ≤ C * ((K : ℝ) / (m : ℝ)) / Real.log (z : ℝ) := by gcongr
      _ = (C * (K : ℝ) / Real.log (z : ℝ)) * ((1 : ℝ) / (m : ℝ)) := by ring
  have hharm : ∑ m ∈ Finset.Icc 1 (K / z), (1 : ℝ) / (m : ℝ) ≤
      1 + Real.log (((K / z : ℕ) : ℝ) + 1) := by
    by_cases hL0 : K / z = 0
    · rw [hL0]; simp
    · have h1 := harmonic_le_one_add_log (K / z)
      rw [harmonic_eq_sum_Icc] at h1
      have h1R : ∑ m ∈ Finset.Icc 1 (K / z), (1 : ℝ) / (m : ℝ) ≤ 1 + Real.log ((K / z : ℕ) : ℝ) := by
        simpa only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div] using h1
      have hLpos : (0 : ℝ) < ((K / z : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hL0
      have hlog_le : Real.log ((K / z : ℕ) : ℝ) ≤ Real.log (((K / z : ℕ) : ℝ) + 1) :=
        Real.log_le_log hLpos (by linarith)
      linarith
  calc (SetB.card : ℝ)
      ≤ ∑ m ∈ Finset.Icc 1 (K / z), (Nat.primeCounting (K / m) : ℝ) := hcardR
    _ ≤ ∑ m ∈ Finset.Icc 1 (K / z), (C * (K : ℝ) / Real.log (z : ℝ)) * ((1 : ℝ) / (m : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = (C * (K : ℝ) / Real.log (z : ℝ)) * ∑ m ∈ Finset.Icc 1 (K / z), (1 : ℝ) / (m : ℝ) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (C * (K : ℝ) / Real.log (z : ℝ)) * (1 + Real.log (((K / z : ℕ) : ℝ) + 1)) := by
        gcongr

/-- Lower bound on the number of primes in `(z, x]` in terms of `θ(x) - θ(z)`. -/
private lemma primes_sdiff_card_ge {z x : ℕ} (hzx : z ≤ x) (hx2 : 2 ≤ x) :
    (Chebyshev.theta (x : ℝ) - Chebyshev.theta (z : ℝ)) / Real.log (x : ℝ) ≤
      ((Nat.primesLE x \ Nat.primesLE z).card : ℝ) := by
  have hlogx_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
  rw [div_le_iff₀ hlogx_pos]
  rw [Chebyshev.theta_eq_sum_primesLE_log x, Chebyshev.theta_eq_sum_primesLE_log z]
  have hsub : Nat.primesLE z ⊆ Nat.primesLE x := Nat.primesLE_mono hzx
  have hsdiff : ∑ p ∈ Nat.primesLE x, Real.log (p : ℝ) - ∑ p ∈ Nat.primesLE z, Real.log (p : ℝ) =
      ∑ p ∈ Nat.primesLE x \ Nat.primesLE z, Real.log (p : ℝ) := by
    have := Finset.sum_sdiff (f := fun p : ℕ ↦ Real.log (p : ℝ)) hsub
    linarith
  rw [hsdiff]
  calc ∑ p ∈ Nat.primesLE x \ Nat.primesLE z, Real.log (p : ℝ)
      ≤ ∑ _p ∈ Nat.primesLE x \ Nat.primesLE z, Real.log (x : ℝ) := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        have hp_mem := (Finset.mem_sdiff.mp hp).1
        exact Real.log_le_log (by exact_mod_cast (Nat.prime_of_mem_primesLE hp_mem).pos)
          (by exact_mod_cast Nat.le_of_mem_primesLE hp_mem)
    _ = ((Nat.primesLE x \ Nat.primesLE z).card : ℝ) * Real.log (x : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul]

/-- Averaging master lemma: given valid parameters `(x, K, T, D, W₁, y, z)`, produces an integer
`n ∈ [T * x#, 3 * T * x#)` with `τ((n + K)!) / τ(n!) < 2`. -/
private lemma exists_n_factorial_ratio_lt_two {x K T D W₁ y z : ℕ}
    (hx2 : 2 ≤ x) (hK1 : 1 ≤ K) (hT1 : 1 ≤ T) (hD2 : 2 ≤ D)
    (hW₁ : 1 ≤ W₁) (hWy : W₁ < y) (hyz : y < z) (hzx : z < x)
    (hKn : K ≤ T * primorial x)
    (hxsqrt : (x : ℝ) ≤ Real.sqrt (2 * ((T * primorial x : ℕ) : ℝ)))
    (h10KT : 10 * K ≤ T)
    (hlogD_ge : (x : ℝ) / 100 ≤ Real.log ((D : ℝ) + 1))
    (hD_small : (D : ℝ) + (D : ℝ) ^ 2 ≤ ((T : ℝ) / (10 * (K : ℝ))) / Real.log ((D : ℝ) + 1))
    (hcard :
      (((Finset.Icc 1 K).filter (fun j ↦ ∃ q ∈ j.primeFactors, z < q)).card : ℝ) *
        ∏ p ∈ Nat.primesLE y \ Nat.primesLE W₁, (1 - (1 : ℝ) / (p : ℝ)) ≤
      ((Nat.primesLE x \ Nat.primesLE z).card : ℝ))
    (hsmall_bound :
      (K : ℝ) * (2 * Real.sqrt 2 * Real.log (6 * ((T * primorial x : ℕ) : ℝ)) /
        Real.sqrt ((T * primorial x : ℕ) : ℝ)) ≤ 0.05)
    (hmain_small :
      1600 * Real.exp 6 * (Real.log (x : ℝ) / (x : ℝ)) *
        ((K : ℝ) / (y : ℝ) +
          (((Finset.Icc 1 K).filter (fun j ↦ ∀ p ∈ j.primeFactors, p ≤ y)).card : ℝ) +
          (((Finset.Icc 1 K).filter (fun j ↦ ∃ q ∈ j.primeFactors, z < q)).card : ℝ) / (W₁ : ℝ) +
          ((Nat.primesLE x \ Nat.primesLE z).card : ℝ) / (z : ℝ)) ≤ 0.40) :
    ∃ n : ℕ, T * primorial x ≤ n ∧ n < 3 * T * primorial x ∧
      (σ 0 (n + K).factorial : ℝ) / (σ 0 n.factorial : ℝ) < 2 := by
  let M := primorial x
  have hM_pos : 0 < M := primorial_pos x
  have hTM_pos : 1 ≤ T * M := Nat.mul_pos hT1 hM_pos
  have hTM_posR : (0 : ℝ) < ((T * M : ℕ) : ℝ) := by exact_mod_cast hTM_pos
  have hT_posR : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT1
  have hx_posR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
  have hlogD_pos : 0 < Real.log ((D : ℝ) + 1) := by linarith
  obtain ⟨r, hr_lt, hr_sum⟩ := exists_good_residue hW₁ hWy hyz hzx hcard
  -- For each t ∈ Ico T (2 * T), define E_sum t as the prime-sum upper bound.
  let d (j : ℕ) : ℕ := Nat.gcd (r + j) M
  let A (j : ℕ) : ℕ := M / d j
  let B (j : ℕ) : ℕ := (r + j) / d j
  let E (t : ℕ) : ℝ :=
    ∑ j ∈ Finset.Icc 1 K, ∑ s ∈ Finset.Icc 1 (10 * K),
      (if s ∣ A j * t + B j ∧ ((A j * t + B j) / s).Prime then (1 : ℝ) else 0) /
        ((d j : ℝ) * (s : ℝ))
  -- Step 1: Bound the sum of E t over t ∈ Ico T (2 * T).
  have hE_avg : ∑ t ∈ Finset.Ico T (2 * T), (2 * E t) ≤ 0.40 * (T : ℝ) := by
    rw [← Finset.mul_sum]
    have hswap : ∑ t ∈ Finset.Ico T (2 * T), E t =
        ∑ j ∈ Finset.Icc 1 K, ∑ s ∈ Finset.Icc 1 (10 * K),
          (((Finset.Ico T (2 * T)).filter
              (fun t ↦ s ∣ A j * t + B j ∧ ((A j * t + B j) / s).Prime)).card : ℝ) /
            ((d j : ℝ) * (s : ℝ)) := by
      dsimp only [E]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← Finset.sum_div, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hswap]
    have hM_phi : (M : ℝ) / (Nat.totient M : ℝ) ≤ Real.exp 6 * Real.log (x : ℝ) :=
      prod_primorial_div_totient_le hx2
    have hM_phi_ge1 : (1 : ℝ) ≤ (M : ℝ) / (Nat.totient M : ℝ) := by
      have hphi_pos : (0 : ℝ) < (Nat.totient M : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hM_pos
      rw [one_le_div hphi_pos]
      exact_mod_cast Nat.totient_le M
    have hinner : ∀ j ∈ Finset.Icc 1 K, ∀ s ∈ Finset.Icc 1 (10 * K),
        (((Finset.Ico T (2 * T)).filter
            (fun t ↦ s ∣ A j * t + B j ∧ ((A j * t + B j) / s).Prime)).card : ℝ) /
          ((d j : ℝ) * (s : ℝ)) ≤
        (400 * Real.exp 6 * (Real.log (x : ℝ) / (x : ℝ)) * (T : ℝ)) *
          ((1 : ℝ) / (d j : ℝ)) * ((1 : ℝ) / ((s : ℝ) ^ 2)) := by
      intro j _ s hs
      have hd_pos : 1 ≤ d j := Nat.gcd_pos_of_pos_right _ hM_pos
      have hd_posR : (0 : ℝ) < (d j : ℝ) := by exact_mod_cast hd_pos
      have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
      have hs10K : s ≤ 10 * K := (Finset.mem_Icc.mp hs).2
      have hs_posR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs1
      have hA_pos : 1 ≤ A j := Nat.div_pos (Nat.le_of_dvd hM_pos (Nat.gcd_dvd_right _ _)) hd_pos
      have hcopAB : Nat.Coprime (A j) (B j) := by
        simpa only [A, B, d, Nat.gcd_comm (r + j) M] using
          Nat.coprime_div_gcd_div_gcd (m := M) (n := r + j) (Nat.gcd_pos_of_pos_left (r + j) hM_pos)
      have hA_phi : (A j : ℝ) / (Nat.totient (A j) : ℝ) ≤ (M : ℝ) / (Nat.totient M : ℝ) := by
        rw [← prod_one_sub_inv_eq_div_totient (by omega), ← prod_one_sub_inv_eq_div_totient hM_pos.ne']
        have hsub : (A j).primeFactors ⊆ M.primeFactors :=
          Nat.primeFactors_mono (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)) hM_pos.ne'
        rw [← Finset.prod_sdiff hsub]
        have h1_le : (1 : ℝ) ≤ ∏ p ∈ M.primeFactors \ (A j).primeFactors, (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
          have h := prod_le_prod_nonneg (s := M.primeFactors \ (A j).primeFactors)
            (f := fun _ ↦ (1 : ℝ)) (g := fun p ↦ (1 - (1 : ℝ) / (p : ℝ))⁻¹)
            (fun _ _ ↦ zero_le_one) fun p hp ↦ ?_
          · simpa only [Finset.prod_const_one] using h
          · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
              exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).two_le
            have hlt : 1 - (1 : ℝ) / (p : ℝ) ≤ 1 := by
              have hnn : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
              linarith
            have hpos : 0 < 1 - (1 : ℝ) / (p : ℝ) := by
              have : (1 : ℝ) / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
              linarith
            exact (one_le_inv₀ hpos).mpr hlt
        have hnn : (0 : ℝ) ≤ ∏ p ∈ (A j).primeFactors, (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
          refine Finset.prod_nonneg fun p hp ↦ ?_
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
            exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
          have : (1 : ℝ) / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
          exact inv_nonneg.mpr (by linarith)
        calc ∏ p ∈ (A j).primeFactors, (1 - (1 : ℝ) / (p : ℝ))⁻¹
            = 1 * ∏ p ∈ (A j).primeFactors, (1 - (1 : ℝ) / (p : ℝ))⁻¹ := (one_mul _).symm
          _ ≤ (∏ p ∈ M.primeFactors \ (A j).primeFactors, (1 - (1 : ℝ) / (p : ℝ))⁻¹) *
                ∏ p ∈ (A j).primeFactors, (1 - (1 : ℝ) / (p : ℝ))⁻¹ :=
              mul_le_mul_of_nonneg_right h1_le hnn
      have hsel := selberg_div_ap_count_le (T := T) hA_pos hcopAB hs1 hD2
      -- Bound (T / s + 1) ≤ 2 * T / s and D + D^2 ≤ (T / s + 1) / log(D + 1).
      have hU_le : ((T / s + 1 : ℕ) : ℝ) ≤ 2 * (T : ℝ) / (s : ℝ) := by
        have hdiv_le : ((T / s : ℕ) : ℝ) ≤ (T : ℝ) / (s : ℝ) := by
          rw [le_div_iff₀ hs_posR]
          exact_mod_cast Nat.div_mul_le_self T s
        have h1_le : (1 : ℝ) ≤ (T : ℝ) / (s : ℝ) := by
          rw [one_le_div hs_posR]
          exact_mod_cast (hs10K.trans h10KT)
        push_cast
        have h2eq : 2 * (T : ℝ) / (s : ℝ) = (T : ℝ) / (s : ℝ) + (T : ℝ) / (s : ℝ) := by ring
        linarith only [hdiv_le, h1_le, h2eq]
      have hU_ge : (T : ℝ) / (10 * (K : ℝ)) ≤ ((T / s + 1 : ℕ) : ℝ) := by
        have h1 : (T : ℝ) / (10 * (K : ℝ)) ≤ (T : ℝ) / (s : ℝ) := by
          gcongr
          exact_mod_cast hs10K
        have h2 : (T : ℝ) / (s : ℝ) < ((T / s : ℕ) : ℝ) + 1 := by
          rw [div_lt_iff₀ hs_posR]
          have hmod : T < (T / s + 1) * s := by
            have := Nat.div_add_mod T s
            have := Nat.mod_lt T hs1
            nlinarith
          exact_mod_cast hmod
        push_cast
        linarith only [h1, h2]
      have hD_le : (D : ℝ) + (D : ℝ) ^ 2 ≤
          ((T / s + 1 : ℕ) : ℝ) * ((M : ℝ) / (Nat.totient M : ℝ)) / Real.log ((D : ℝ) + 1) := by
        calc (D : ℝ) + (D : ℝ) ^ 2
            ≤ ((T : ℝ) / (10 * (K : ℝ))) / Real.log ((D : ℝ) + 1) := hD_small
          _ ≤ ((T / s + 1 : ℕ) : ℝ) / Real.log ((D : ℝ) + 1) := by gcongr
          _ = ((T / s + 1 : ℕ) : ℝ) * 1 / Real.log ((D : ℝ) + 1) := by ring
          _ ≤ ((T / s + 1 : ℕ) : ℝ) * ((M : ℝ) / (Nat.totient M : ℝ)) / Real.log ((D : ℝ) + 1) := by
              gcongr
      have hcount_le : (((Finset.Ico T (2 * T)).filter
            (fun t ↦ s ∣ A j * t + B j ∧ ((A j * t + B j) / s).Prime)).card : ℝ) ≤
          400 * Real.exp 6 * (Real.log (x : ℝ) / (x : ℝ)) * (T : ℝ) / (s : ℝ) := by
        have hsel2 : (((Finset.Ico T (2 * T)).filter
              (fun t ↦ s ∣ A j * t + B j ∧ ((A j * t + B j) / s).Prime)).card : ℝ) ≤
            2 * ((T / s + 1 : ℕ) : ℝ) * ((M : ℝ) / (Nat.totient M : ℝ)) / Real.log ((D : ℝ) + 1) := by
          have h1 : ((T / s + 1 : ℕ) : ℝ) * ((A j : ℝ) / (Nat.totient (A j) : ℝ)) /
                Real.log ((D : ℝ) + 1) ≤
              ((T / s + 1 : ℕ) : ℝ) * ((M : ℝ) / (Nat.totient M : ℝ)) /
                Real.log ((D : ℝ) + 1) := by gcongr
          have h2 : 2 * ((T / s + 1 : ℕ) : ℝ) * ((M : ℝ) / (Nat.totient M : ℝ)) /
                Real.log ((D : ℝ) + 1) =
              ((T / s + 1 : ℕ) : ℝ) * ((M : ℝ) / (Nat.totient M : ℝ)) / Real.log ((D : ℝ) + 1) +
              ((T / s + 1 : ℕ) : ℝ) * ((M : ℝ) / (Nat.totient M : ℝ)) / Real.log ((D : ℝ) + 1) := by
            ring
          linarith only [hsel, hD_le, h1, h2]
        have hinvD : 1 / Real.log ((D : ℝ) + 1) ≤ 100 / (x : ℝ) := by
          rw [div_le_div_iff₀ hlogD_pos hx_posR, one_mul]
          linarith only [hlogD_ge]
        have hlogx_nn : 0 ≤ Real.log (x : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ x))
        calc (((Finset.Ico T (2 * T)).filter
              (fun t ↦ s ∣ A j * t + B j ∧ ((A j * t + B j) / s).Prime)).card : ℝ)
            ≤ 2 * ((T / s + 1 : ℕ) : ℝ) * ((M : ℝ) / (Nat.totient M : ℝ)) *
                (1 / Real.log ((D : ℝ) + 1)) := by
              rwa [mul_one_div]
          _ ≤ 2 * (2 * (T : ℝ) / (s : ℝ)) * (Real.exp 6 * Real.log (x : ℝ)) * (100 / (x : ℝ)) := by
              gcongr
          _ = 400 * Real.exp 6 * (Real.log (x : ℝ) / (x : ℝ)) * (T : ℝ) / (s : ℝ) := by ring
      calc (((Finset.Ico T (2 * T)).filter
            (fun t ↦ s ∣ A j * t + B j ∧ ((A j * t + B j) / s).Prime)).card : ℝ) /
            ((d j : ℝ) * (s : ℝ))
          ≤ (400 * Real.exp 6 * (Real.log (x : ℝ) / (x : ℝ)) * (T : ℝ) / (s : ℝ)) /
              ((d j : ℝ) * (s : ℝ)) := by gcongr
        _ = (400 * Real.exp 6 * (Real.log (x : ℝ) / (x : ℝ)) * (T : ℝ)) *
              ((1 : ℝ) / (d j : ℝ)) * ((1 : ℝ) / ((s : ℝ) ^ 2)) := by
            field_simp
    have hlogx_nn : 0 ≤ Real.log (x : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ x))
    calc 2 * ∑ j ∈ Finset.Icc 1 K, ∑ s ∈ Finset.Icc 1 (10 * K),
          (((Finset.Ico T (2 * T)).filter
              (fun t ↦ s ∣ A j * t + B j ∧ ((A j * t + B j) / s).Prime)).card : ℝ) /
            ((d j : ℝ) * (s : ℝ))
        ≤ 2 * ∑ j ∈ Finset.Icc 1 K, ∑ s ∈ Finset.Icc 1 (10 * K),
            (400 * Real.exp 6 * (Real.log (x : ℝ) / (x : ℝ)) * (T : ℝ)) *
              ((1 : ℝ) / (d j : ℝ)) * ((1 : ℝ) / ((s : ℝ) ^ 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun s hs ↦ hinner j hj s hs
      _ = 2 * (400 * Real.exp 6 * (Real.log (x : ℝ) / (x : ℝ)) * (T : ℝ)) *
            (∑ j ∈ Finset.Icc 1 K, (1 : ℝ) / (d j : ℝ)) *
            (∑ s ∈ Finset.Icc 1 (10 * K), (1 : ℝ) / ((s : ℝ) ^ 2)) := by
          simp_rw [← Finset.mul_sum]
          rw [← Finset.sum_mul, ← Finset.mul_sum]
          ring
      _ ≤ 2 * (400 * Real.exp 6 * (Real.log (x : ℝ) / (x : ℝ)) * (T : ℝ)) *
            ((K : ℝ) / (y : ℝ) +
              (((Finset.Icc 1 K).filter (fun j ↦ ∀ p ∈ j.primeFactors, p ≤ y)).card : ℝ) +
              (((Finset.Icc 1 K).filter (fun j ↦ ∃ q ∈ j.primeFactors, z < q)).card : ℝ) / (W₁ : ℝ) +
              ((Nat.primesLE x \ Nat.primesLE z).card : ℝ) / (z : ℝ)) * 2 := by
          have h1 : 0 ≤ 2 * (400 * Real.exp 6 * (Real.log (x : ℝ) / (x : ℝ)) * (T : ℝ)) := by positivity
          have h2 : 0 ≤ ∑ j ∈ Finset.Icc 1 K, (1 : ℝ) / (d j : ℝ) :=
            Finset.sum_nonneg fun _ _ ↦ by positivity
          have h3 : 0 ≤ ∑ s ∈ Finset.Icc 1 (10 * K), (1 : ℝ) / ((s : ℝ) ^ 2) :=
            Finset.sum_nonneg fun _ _ ↦ by positivity
          have hr_sum' : ∑ j ∈ Finset.Icc 1 K, (1 : ℝ) / (d j : ℝ) ≤ _ := hr_sum
          have hsq := sum_inv_sq_le_two (10 * K)
          gcongr
      _ = (1600 * Real.exp 6 * (Real.log (x : ℝ) / (x : ℝ)) *
            ((K : ℝ) / (y : ℝ) +
              (((Finset.Icc 1 K).filter (fun j ↦ ∀ p ∈ j.primeFactors, p ≤ y)).card : ℝ) +
              (((Finset.Icc 1 K).filter (fun j ↦ ∃ q ∈ j.primeFactors, z < q)).card : ℝ) / (W₁ : ℝ) +
              ((Nat.primesLE x \ Nat.primesLE z).card : ℝ) / (z : ℝ))) * (T : ℝ) := by ring
      _ ≤ 0.40 * (T : ℝ) := by gcongr
  -- Step 2: By averaging over t ∈ Ico T (2 * T), pick t with 2 * E t ≤ 0.40.
  obtain ⟨t, ht_mem, ht_le⟩ : ∃ t ∈ Finset.Ico T (2 * T), 2 * E t ≤ 0.40 := by
    by_contra h
    push Not at h
    have hne : (Finset.Ico T (2 * T)).Nonempty :=
      ⟨T, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
    have hlt : ∑ _t ∈ Finset.Ico T (2 * T), (0.40 : ℝ) <
        ∑ t ∈ Finset.Ico T (2 * T), (2 * E t) :=
      Finset.sum_lt_sum_of_nonempty hne h
    have hcard_Ico : (Finset.Ico T (2 * T)).card = T := by
      rw [Nat.card_Ico]; omega
    rw [Finset.sum_const, hcard_Ico, nsmul_eq_mul, mul_comm] at hlt
    linarith only [hlt, hE_avg]
  have ht_ge : T ≤ t := (Finset.mem_Ico.mp ht_mem).1
  have ht_lt : t < 2 * T := (Finset.mem_Ico.mp ht_mem).2
  let n := t * M + r
  have hn_ge : T * M ≤ n := by
    have h1 : T * M ≤ t * M := Nat.mul_le_mul_right M ht_ge
    exact h1.trans (Nat.le_add_right _ r)
  have hn_lt : n < 3 * T * M := by
    have h1 : t * M + r < 2 * T * M + M := by
      have htm : t * M + M ≤ 2 * T * M := by
        have : t + 1 ≤ 2 * T := ht_lt
        have := Nat.mul_le_mul_right M this
        linarith
      have hrm : r < M := hr_lt
      omega
    have h2 : M ≤ T * M := Nat.le_mul_of_pos_left M hT1
    have h3 : 2 * T * M + M ≤ 3 * T * M := by linarith
    exact lt_of_lt_of_le h1 h3
  refine ⟨n, hn_ge, hn_lt, ?_⟩
  have hn1 : 1 ≤ n := hTM_pos.trans hn_ge
  have hKn' : K ≤ n := hKn.trans hn_ge
  have hxsqrt' : (x : ℝ) ≤ Real.sqrt (2 * (n : ℝ)) :=
    hxsqrt.trans (Real.sqrt_le_sqrt (by
      have h1 : ((T * M : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
      linarith only [h1]))
  -- Step 3: Apply factorial_sigma_ratio_le_exp + inner_prime_sum_bound.
  have hsum_le : ∑ j ∈ Finset.Icc 1 K, ∑ p ∈ (n + j).primeFactors,
        ((n + j).factorization p : ℝ) / ((n.factorial.factorization p : ℝ) + 1) ≤ 0.65 := by
    have h1 : ∑ j ∈ Finset.Icc 1 K, ∑ p ∈ (n + j).primeFactors,
          ((n + j).factorization p : ℝ) / ((n.factorial.factorization p : ℝ) + 1) ≤
        ∑ j ∈ Finset.Icc 1 K,
          ((2 * Real.sqrt (2 * (n : ℝ)) * Real.log (2 * (n : ℝ))) / (n : ℝ) +
            2 / (10 * (K : ℝ)) +
            2 * ∑ s ∈ Finset.Icc 1 (10 * K),
              (if s ∣ A j * t + B j ∧ ((A j * t + B j) / s).Prime then (1 : ℝ) else 0) /
                ((d j : ℝ) * (s : ℝ))) :=
      Finset.sum_le_sum fun j hj ↦ inner_prime_sum_bound hK1 hKn' hn1 hxsqrt' hj
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
    have hcardK : (Finset.Icc 1 K).card = K := by simp
    have hmed : ∑ _j ∈ Finset.Icc 1 K, (2 : ℝ) / (10 * (K : ℝ)) = 0.20 := by
      rw [Finset.sum_const, hcardK, nsmul_eq_mul]
      have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
      field_simp
      norm_num
    have hsm : ∑ _j ∈ Finset.Icc 1 K,
          (2 * Real.sqrt (2 * (n : ℝ)) * Real.log (2 * (n : ℝ))) / (n : ℝ) ≤ 0.05 := by
      rw [Finset.sum_const, hcardK, nsmul_eq_mul]
      have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have hsq_eq : Real.sqrt (2 * (n : ℝ)) / (n : ℝ) = Real.sqrt 2 / Real.sqrt (n : ℝ) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have hsqn : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_posR.le
        have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_posR
        rw [div_eq_div_iff hn_posR.ne' hsqn_pos.ne']
        calc Real.sqrt 2 * Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)
            = Real.sqrt 2 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by ring
          _ = Real.sqrt 2 * (n : ℝ) := by rw [hsqn]
      have hterm_le : (2 * Real.sqrt (2 * (n : ℝ)) * Real.log (2 * (n : ℝ))) / (n : ℝ) ≤
          2 * Real.sqrt 2 * Real.log (6 * ((T * M : ℕ) : ℝ)) / Real.sqrt ((T * M : ℕ) : ℝ) := by
        have hlog_le : Real.log (2 * (n : ℝ)) ≤ Real.log (6 * ((T * M : ℕ) : ℝ)) := by
          refine Real.log_le_log (by positivity) ?_
          have h3n : n ≤ 3 * (T * M) := by
            have := hn_lt.le
            simpa only [mul_assoc] using this
          have h3nR : (n : ℝ) ≤ 3 * ((T * M : ℕ) : ℝ) := by exact_mod_cast h3n
          linarith only [h3nR]
        have hsq_ge : Real.sqrt ((T * M : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast hn_ge)
        have hlog_nn : 0 ≤ Real.log (6 * ((T * M : ℕ) : ℝ)) := by
          have h1TM : (1 : ℝ) ≤ ((T * M : ℕ) : ℝ) := by exact_mod_cast hTM_pos
          exact Real.log_nonneg (by linarith only [h1TM])
        calc (2 * Real.sqrt (2 * (n : ℝ)) * Real.log (2 * (n : ℝ))) / (n : ℝ)
            = 2 * (Real.sqrt (2 * (n : ℝ)) / (n : ℝ)) * Real.log (2 * (n : ℝ)) := by ring
          _ = 2 * Real.sqrt 2 * Real.log (2 * (n : ℝ)) / Real.sqrt (n : ℝ) := by
              rw [hsq_eq]; ring
          _ ≤ 2 * Real.sqrt 2 * Real.log (6 * ((T * M : ℕ) : ℝ)) / Real.sqrt ((T * M : ℕ) : ℝ) := by
              gcongr
      calc (K : ℝ) * ((2 * Real.sqrt (2 * (n : ℝ)) * Real.log (2 * (n : ℝ))) / (n : ℝ))
          ≤ (K : ℝ) * (2 * Real.sqrt 2 * Real.log (6 * ((T * M : ℕ) : ℝ)) /
              Real.sqrt ((T * M : ℕ) : ℝ)) := by gcongr
        _ ≤ 0.05 := hsmall_bound
    have hE_eq : 2 * ∑ j ∈ Finset.Icc 1 K, ∑ s ∈ Finset.Icc 1 (10 * K),
          (if s ∣ A j * t + B j ∧ ((A j * t + B j) / s).Prime then (1 : ℝ) else 0) /
            ((d j : ℝ) * (s : ℝ)) = 2 * E t := rfl
    linarith only [h1, hmed, hsm, hE_eq, ht_le]
  have hexp_lt : Real.exp 0.65 < 2 := by
    have hlt : (0.65 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
    calc Real.exp 0.65 < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr hlt
      _ = 2 := Real.exp_log two_pos
  calc (σ 0 (n + K).factorial : ℝ) / (σ 0 n.factorial : ℝ)
      ≤ Real.exp (∑ j ∈ Finset.Icc 1 K, ∑ p ∈ (n + j).primeFactors,
          ((n + j).factorization p : ℝ) / ((n.factorial.factorization p : ℝ) + 1)) :=
        factorial_sigma_ratio_le_exp n K
    _ ≤ Real.exp 0.65 := Real.exp_le_exp.mpr hsum_le
    _ < 2 := hexp_lt

/-! ### Section 7B: Asymptotic Parameter Verification -/

private lemma tendsto_log_div_self_zero :
    Tendsto (fun t : ℝ ↦ Real.log t / t) atTop (nhds 0) := by
  have h := (isLittleO_log_rpow_atTop one_pos).tendsto_div_nhds_zero
  simpa only [Real.rpow_one] using h

private lemma tendsto_pow_log_div_self_zero (k : ℕ) :
    Tendsto (fun t : ℝ ↦ Real.log t ^ k / t) atTop (nhds 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop (k : ℝ) one_pos).tendsto_div_nhds_zero
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  rw [Real.rpow_one, Real.rpow_natCast]

private lemma tendsto_pow_div_exp_pos_mul_zero (k : ℕ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun t : ℝ ↦ t ^ k / Real.exp (b * t)) atTop (nhds 0) :=
  (isLittleO_pow_exp_pos_mul_atTop k hb).tendsto_div_nhds_zero

private lemma tendsto_log_nat_atTop :
    Tendsto (fun x : ℕ ↦ Real.log (x : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma tendsto_log_log_nat_atTop :
    Tendsto (fun x : ℕ ↦ Real.log (Real.log (x : ℝ))) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_log_nat_atTop

private lemma tendsto_log_log_log_nat_atTop :
    Tendsto (fun x : ℕ ↦ Real.log (Real.log (Real.log (x : ℝ)))) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_log_log_nat_atTop

private lemma eventually_theta_bounds :
    ∀ᶠ x : ℕ in atTop,
      0.69 * (x : ℝ) ≤ Chebyshev.theta (x : ℝ) ∧ Chebyshev.theta (x : ℝ) ≤ 1.39 * (x : ℝ) := by
  have hlog4 : Real.log 4 ≤ 1.39 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]
    push_cast
    linarith [Real.log_two_lt_d9]
  have hsqrt_o : Tendsto (fun t : ℝ ↦ Real.log t / Real.sqrt t) atTop (nhds 0) := by
    have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [Real.sqrt_eq_rpow]
  have h1 : ∀ᶠ x : ℕ in atTop, Real.log ((x : ℝ) + 1) ≤ 0.001 * (x : ℝ) := by
    have ht : Tendsto (fun x : ℕ ↦ Real.log ((x : ℝ) + 1) / ((x : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_log_div_self_zero.comp
        ((tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds)
    filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 0.0005)),
      eventually_ge_atTop 2] with x hx h2
    have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
    have hx1_pos : (0 : ℝ) < (x : ℝ) + 1 := by linarith
    have hle := (div_lt_iff₀ hx1_pos).mp hx
    have hx2R : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast h2
    nlinarith
  have h2 : ∀ᶠ x : ℕ in atTop, 2 * Real.sqrt (x : ℝ) * Real.log (x : ℝ) ≤ 0.001 * (x : ℝ) := by
    have ht : Tendsto (fun x : ℕ ↦ Real.log (x : ℝ) / Real.sqrt (x : ℝ)) atTop (nhds 0) :=
      hsqrt_o.comp tendsto_natCast_atTop_atTop
    filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 0.0005)),
      eventually_ge_atTop 1] with x hx h1
    have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast h1
    have hsq_pos : 0 < Real.sqrt (x : ℝ) := Real.sqrt_pos.mpr hx_pos
    have hle := (div_lt_iff₀ hsq_pos).mp hx
    have hsq : Real.sqrt (x : ℝ) * Real.sqrt (x : ℝ) = (x : ℝ) := Real.mul_self_sqrt hx_pos.le
    nlinarith
  filter_upwards [h1, h2] with x hx1 hx2
  refine ⟨?_, ?_⟩
  · have hge := Chebyshev.theta_ge x
    have hlog2 : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hx_nn : (0 : ℝ) ≤ (x : ℝ) := by positivity
    nlinarith
  · have hle := Chebyshev.theta_le_log4_mul_x (x := (x : ℝ)) (by positivity)
    have hx_nn : (0 : ℝ) ≤ (x : ℝ) := by positivity
    nlinarith

-- Parameter definitions for the EGIP96 / Rankin construction as functions of x : ℕ.
private noncomputable def pL1 (x : ℕ) : ℝ := Real.log (x : ℝ)
private noncomputable def pL2 (x : ℕ) : ℝ := Real.log (pL1 x)
private noncomputable def pL3 (x : ℕ) : ℝ := Real.log (pL2 x)
private noncomputable def pT (x : ℕ) : ℕ := ⌊Real.exp ((x : ℝ) / 20)⌋₊
private noncomputable def pD (x : ℕ) : ℕ := ⌊Real.exp ((x : ℝ) / 100)⌋₊
private def pZ (x : ℕ) : ℕ := x / 100
private noncomputable def pW1 (x : ℕ) : ℕ := ⌊pL1 x * pL2 x⌋₊
private noncomputable def pY (x : ℕ) : ℕ :=
  ⌊Real.exp (0.32 * pL1 x * pL3 x / pL2 x)⌋₊
private noncomputable def pK (x : ℕ) : ℕ :=
  ⌊0.13 * Chebyshev.theta (x : ℝ) * pL1 x * pL3 x / (pL2 x) ^ 3⌋₊ + 1

/-- Eventually, basic size and log bounds on `(pT, pD, pZ, pW1, pY, pK)` hold. -/
private lemma eventually_param_estimates :
    ∀ᶠ x : ℕ in atTop,
      100000 ≤ x ∧
      3000 ≤ pL1 x ∧ 3000 ≤ pL2 x ∧ 100 ≤ pL3 x ∧
      0.69 * (x : ℝ) ≤ Chebyshev.theta (x : ℝ) ∧
      Chebyshev.theta (x : ℝ) ≤ 1.39 * (x : ℝ) ∧
      Real.exp ((x : ℝ) / 20) / 2 ≤ (pT x : ℝ) ∧
      (pT x : ℝ) ≤ Real.exp ((x : ℝ) / 20) ∧
      2 ≤ pD x ∧
      (pD x : ℝ) ≤ Real.exp ((x : ℝ) / 100) ∧
      (x : ℝ) / 100 ≤ Real.log ((pD x : ℝ) + 1) ∧
      (x : ℝ) / 200 ≤ (pZ x : ℝ) ∧
      (pZ x : ℝ) ≤ (x : ℝ) / 100 ∧
      0.99 * pL1 x ≤ Real.log (pZ x : ℝ) ∧
      3 ≤ pW1 x ∧
      0.5 * pL1 x * pL2 x ≤ (pW1 x : ℝ) ∧
      (pW1 x : ℝ) ≤ pL1 x * pL2 x ∧
      Real.log ((pW1 x : ℝ) + 1) ≤ 1.01 * pL2 x ∧
      Real.exp (21 / Real.log (pW1 x : ℝ)) ≤ 1.01 ∧
      (pL1 x) ^ 3 ≤ (pY x : ℝ) ∧
      0.319 * pL1 x * pL3 x / pL2 x ≤ Real.log (pY x : ℝ) ∧
      Real.log (pY x : ℝ) ≤ 0.32 * pL1 x * pL3 x / pL2 x ∧
      pW1 x < pY x ∧ pY x < pZ x ∧ pZ x < x ∧
      (x : ℝ) ≤ (pK x : ℝ) ∧
      (pK x : ℝ) ≤ (x : ℝ) * pL1 x ∧
      (pK x : ℝ) ≤ 0.131 * Chebyshev.theta (x : ℝ) * pL1 x * pL3 x / (pL2 x) ^ 3 := by
  have hL1_top : Tendsto pL1 atTop atTop := tendsto_log_nat_atTop
  have hL2_top : Tendsto pL2 atTop atTop := tendsto_log_log_nat_atTop
  have hL3_top : Tendsto pL3 atTop atTop := tendsto_log_log_log_nat_atTop
  have hL3_div_L2 : Tendsto (fun x ↦ pL3 x / pL2 x) atTop (nhds 0) :=
    tendsto_log_div_self_zero.comp hL2_top
  have hL2_div_L1 : Tendsto (fun x ↦ pL2 x / pL1 x) atTop (nhds 0) :=
    tendsto_log_div_self_zero.comp hL1_top
  have hL2sq_div_L1 : Tendsto (fun x ↦ (pL2 x) ^ 2 / pL1 x) atTop (nhds 0) :=
    (tendsto_pow_log_div_self_zero 2).comp hL1_top
  have hL2cb_div_L1 : Tendsto (fun x ↦ (pL2 x) ^ 3 / pL1 x) atTop (nhds 0) :=
    (tendsto_pow_log_div_self_zero 3).comp hL1_top
  filter_upwards [eventually_ge_atTop 100000,
    eventually_theta_bounds,
    hL1_top.eventually (eventually_ge_atTop (3000 : ℝ)),
    hL2_top.eventually (eventually_ge_atTop (3000 : ℝ)),
    hL3_top.eventually (eventually_ge_atTop (100 : ℝ)),
    hL3_div_L2.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 0.005)),
    hL2_div_L1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 0.01)),
    hL2sq_div_L1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 0.01)),
    hL2cb_div_L1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 0.01))] with
    x hx100k htheta hL1 hL2 hL3 hL32 hL21 hL2sq1 hL2cb1
  have hxR : (100000 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx100k
  have hL1_pos : 0 < pL1 x := by linarith
  have hL2_pos : 0 < pL2 x := by linarith
  have hL3_pos : 0 < pL3 x := by linarith
  -- Basic floor bounds for T and D.
  have hT_ub : (pT x : ℝ) ≤ Real.exp ((x : ℝ) / 20) := Nat.floor_le (Real.exp_pos _).le
  have hT_lb : Real.exp ((x : ℝ) / 20) / 2 ≤ (pT x : ℝ) := by
    have h1 : Real.exp ((x : ℝ) / 20) < (pT x : ℝ) + 1 := Nat.lt_floor_add_one _
    have hexp2 : (2 : ℝ) ≤ Real.exp ((x : ℝ) / 20) := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
      exact h2e.trans (Real.exp_le_exp.mpr (by linarith only [hxR]))
    linarith only [h1, hexp2]
  have hD_ub : (pD x : ℝ) ≤ Real.exp ((x : ℝ) / 100) := Nat.floor_le (Real.exp_pos _).le
  have hD_ge2 : 2 ≤ pD x := by
    refine Nat.le_floor ?_
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
    exact h2e.trans (Real.exp_le_exp.mpr (by linarith only [hxR]))
  have hlogD : (x : ℝ) / 100 ≤ Real.log ((pD x : ℝ) + 1) := by
    have h1 : Real.exp ((x : ℝ) / 100) < (pD x : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 := Real.log_le_log (Real.exp_pos _) h1.le
    rwa [Real.log_exp] at h2
  -- Bounds on pZ.
  have hZ_lb : (x : ℝ) / 200 ≤ (pZ x : ℝ) := by
    have h1 : x < (x / 100 + 1) * 100 := by omega
    have h1R : (x : ℝ) < ((pZ x : ℝ) + 1) * 100 := by exact_mod_cast h1
    linarith only [h1R, hxR]
  have hZ_ub : (pZ x : ℝ) ≤ (x : ℝ) / 100 := by
    have h1 : pZ x * 100 ≤ x := Nat.div_mul_le_self x 100
    have h1R : (pZ x : ℝ) * 100 ≤ (x : ℝ) := by exact_mod_cast h1
    linarith only [h1R]
  have hlogZ : 0.99 * pL1 x ≤ Real.log (pZ x : ℝ) := by
    have hlog200 : Real.log 200 ≤ 10 := by
      have : (200 : ℝ) ≤ Real.exp 10 := by
        have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
        calc (200 : ℝ) ≤ (2 : ℝ) ^ (10 : ℕ) := by norm_num
          _ ≤ (Real.exp 1) ^ (10 : ℕ) := pow_le_pow_left₀ (by norm_num) h1 10
          _ = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
      calc Real.log 200 ≤ Real.log (Real.exp 10) := Real.log_le_log (by norm_num) this
        _ = 10 := Real.log_exp 10
    have h1 : Real.log ((x : ℝ) / 200) ≤ Real.log (pZ x : ℝ) :=
      Real.log_le_log (by linarith only [hxR]) hZ_lb
    rw [Real.log_div (by linarith only [hxR]) (by norm_num)] at h1
    change pL1 x - Real.log 200 ≤ Real.log (pZ x : ℝ) at h1
    linarith only [h1, hlog200, hL1]
  -- Bounds on pW1.
  have hW1_ub : (pW1 x : ℝ) ≤ pL1 x * pL2 x := Nat.floor_le (by positivity)
  have hW1_lb : 0.5 * pL1 x * pL2 x ≤ (pW1 x : ℝ) := by
    have h1 : pL1 x * pL2 x < (pW1 x : ℝ) + 1 := Nat.lt_floor_add_one _
    nlinarith only [h1, hL1, hL2]
  have hW1_ge3 : 3 ≤ pW1 x := by
    have : (3 : ℝ) ≤ (pW1 x : ℝ) := by nlinarith only [hW1_lb, hL1, hL2]
    exact_mod_cast this
  have hlogW1_ub : Real.log ((pW1 x : ℝ) + 1) ≤ 1.01 * pL2 x := by
    have h1 : (pW1 x : ℝ) + 1 ≤ 2 * pL1 x * pL2 x := by nlinarith only [hW1_ub, hL1, hL2]
    have h2 : Real.log ((pW1 x : ℝ) + 1) ≤ Real.log (2 * pL1 x * pL2 x) :=
      Real.log_le_log (by positivity) h1
    rw [Real.log_mul (by positivity) hL2_pos.ne', Real.log_mul (by norm_num) hL1_pos.ne'] at h2
    change Real.log ((pW1 x : ℝ) + 1) ≤ Real.log 2 + pL2 x + pL3 x at h2
    have hL3_le : pL3 x ≤ 0.005 * pL2 x := ((div_lt_iff₀ hL2_pos).mp hL32).le
    have hlog2 : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
    linarith only [h2, hL3_le, hlog2, hL2]
  have hexp_W1 : Real.exp (21 / Real.log (pW1 x : ℝ)) ≤ 1.01 := by
    have hW1_ge_L1 : pL1 x ≤ (pW1 x : ℝ) := by nlinarith only [hW1_lb, hL1, hL2]
    have hlogW1_ge : pL2 x ≤ Real.log (pW1 x : ℝ) := Real.log_le_log hL1_pos hW1_ge_L1
    have hlogW1_pos : 0 < Real.log (pW1 x : ℝ) := by linarith only [hlogW1_ge, hL2]
    have hdiv : 21 / Real.log (pW1 x : ℝ) ≤ 0.007 := by
      rw [div_le_iff₀ hlogW1_pos]; linarith only [hlogW1_ge, hL2]
    have h1 : 1 - (0.007 : ℝ) ≤ Real.exp (-0.007) := by
      have h := Real.add_one_le_exp (-0.007 : ℝ); linarith only [h]
    have h2 : Real.exp 0.007 ≤ (1 - (0.007 : ℝ))⁻¹ := by
      rw [← inv_inv (Real.exp 0.007), ← Real.exp_neg]
      exact inv_anti₀ (by norm_num) h1
    have h3 : (1 - (0.007 : ℝ))⁻¹ ≤ 1.01 := by norm_num
    exact (Real.exp_le_exp.mpr hdiv).trans (h2.trans h3)
  -- Bounds on pY.
  let Ey : ℝ := 0.32 * pL1 x * pL3 x / pL2 x
  have hL2sq_le : (pL2 x) ^ 2 ≤ 0.01 * pL1 x := ((div_lt_iff₀ hL1_pos).mp hL2sq1).le
  have hL1_div_L2 : 100 * pL2 x ≤ pL1 x / pL2 x := by
    rw [le_div_iff₀ hL2_pos]; nlinarith only [hL2sq_le]
  have hEy_ge : 3200 * pL2 x ≤ Ey := by
    dsimp only [Ey]
    rw [show 0.32 * pL1 x * pL3 x / pL2 x = 0.32 * (pL1 x / pL2 x) * pL3 x by ring]
    nlinarith only [hL1_div_L2, hL3, hL2]
  have hY_ub : (pY x : ℝ) ≤ Real.exp Ey := Nat.floor_le (Real.exp_pos _).le
  have hY_lb : Real.exp Ey / 2 ≤ (pY x : ℝ) := by
    have h1 : Real.exp Ey < (pY x : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : (2 : ℝ) ≤ Real.exp Ey := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
      exact h2e.trans (Real.exp_le_exp.mpr (by linarith only [hEy_ge, hL2]))
    linarith only [h1, h2]
  have hY_ge_L1cb : (pL1 x) ^ 3 ≤ (pY x : ℝ) := by
    have hlog2 : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
    have h1 : 3 * pL2 x + Real.log 2 ≤ Ey := by linarith only [hEy_ge, hL2, hlog2]
    have h2 : 2 * (pL1 x) ^ 3 ≤ Real.exp Ey := by
      have h3 : Real.exp (3 * pL2 x + Real.log 2) = 2 * (pL1 x) ^ 3 := by
        rw [Real.exp_add, Real.exp_log two_pos,
          show (3 : ℝ) * pL2 x = (3 : ℕ) * Real.log (pL1 x) by push_cast; rfl,
          Real.exp_nat_mul, Real.exp_log hL1_pos, mul_comm]
      rw [← h3]
      exact Real.exp_le_exp.mpr h1
    linarith only [hY_lb, h2]
  have hlogY_lb : 0.319 * pL1 x * pL3 x / pL2 x ≤ Real.log (pY x : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hY_lb
    rw [Real.log_div (Real.exp_pos _).ne' two_ne_zero, Real.log_exp] at h1
    have hlog2 : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
    have hgap : (1 : ℝ) ≤ 0.001 * pL1 x * pL3 x / pL2 x := by
      rw [show 0.001 * pL1 x * pL3 x / pL2 x = 0.001 * (pL1 x / pL2 x) * pL3 x by ring]
      nlinarith only [hL1_div_L2, hL3, hL2]
    have hsub : Ey - 0.319 * pL1 x * pL3 x / pL2 x = 0.001 * pL1 x * pL3 x / pL2 x := by
      dsimp only [Ey]; ring
    linarith only [h1, hlog2, hgap, hsub]
  have hlogY_ub : Real.log (pY x : ℝ) ≤ 0.32 * pL1 x * pL3 x / pL2 x := by
    have hY_pos : (0 : ℝ) < (pY x : ℝ) := lt_of_lt_of_le (pow_pos hL1_pos 3) hY_ge_L1cb
    have h1 := Real.log_le_log hY_pos hY_ub
    rwa [Real.log_exp] at h1
  have hW1_lt_Y : pW1 x < pY x := by
    have hL2_lt_L1 : pL2 x ≤ pL1 x := by
      have h := Real.log_le_sub_one_of_pos hL1_pos
      change pL2 x ≤ pL1 x - 1 at h
      linarith only [h]
    have hL1_sq : pL1 x * pL2 x < pL1 x ^ 3 := by
      have h1 : pL1 x * pL2 x ≤ pL1 x ^ 2 := by nlinarith only [hL1, hL2_lt_L1]
      have h2 : pL1 x ^ 2 < pL1 x ^ 3 := by
        rw [show pL1 x ^ 3 = pL1 x ^ 2 * pL1 x by ring]
        nlinarith only [hL1]
      linarith only [h1, h2]
    have hR : (pW1 x : ℝ) < (pY x : ℝ) := by linarith only [hW1_ub, hY_ge_L1cb, hL1_sq]
    exact_mod_cast hR
  have hY_lt_Z : pY x < pZ x := by
    have hEy_le : Ey ≤ 0.5 * pL1 x := by
      dsimp only [Ey]
      rw [show 0.32 * pL1 x * pL3 x / pL2 x = 0.32 * pL1 x * (pL3 x / pL2 x) by ring]
      nlinarith only [hL32, hL1_pos]
    have hY_sqrt : (pY x : ℝ) ≤ Real.sqrt (x : ℝ) := by
      calc (pY x : ℝ) ≤ Real.exp Ey := hY_ub
        _ ≤ Real.exp (0.5 * pL1 x) := Real.exp_le_exp.mpr hEy_le
        _ = Real.sqrt (x : ℝ) := by
            rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by linarith only [hxR])]
            congr 1; change 0.5 * Real.log (x : ℝ) = Real.log (x : ℝ) * (1 / 2); ring
    have hsqrt_lt : Real.sqrt (x : ℝ) < (x : ℝ) / 200 := by
      rw [Real.sqrt_lt' (by linarith only [hxR])]
      nlinarith only [hxR]
    have hR : (pY x : ℝ) < (pZ x : ℝ) := lt_of_le_of_lt hY_sqrt (lt_of_lt_of_le hsqrt_lt hZ_lb)
    exact_mod_cast hR
  have hZ_lt_x : pZ x < x := by dsimp only [pZ]; omega
  -- Bounds on pK.
  let K0 : ℝ := 0.13 * Chebyshev.theta (x : ℝ) * pL1 x * pL3 x / (pL2 x) ^ 3
  have hL2cb_le : (pL2 x) ^ 3 ≤ 0.01 * pL1 x := ((div_lt_iff₀ hL1_pos).mp hL2cb1).le
  have hL1_div_L2cb : 100 ≤ pL1 x / (pL2 x) ^ 3 := by
    rw [le_div_iff₀ (pow_pos hL2_pos 3)]; linarith only [hL2cb_le]
  have hK0_ge : 800 * (x : ℝ) ≤ K0 := by
    dsimp only [K0]
    rw [show 0.13 * Chebyshev.theta (x : ℝ) * pL1 x * pL3 x / (pL2 x) ^ 3 =
      0.13 * Chebyshev.theta (x : ℝ) * (pL1 x / (pL2 x) ^ 3) * pL3 x by ring]
    have hmul1 : 0.13 * (0.69 * (x : ℝ)) ≤ 0.13 * Chebyshev.theta (x : ℝ) := by
      linarith only [htheta.1]
    have hmul2 : 0.13 * (0.69 * (x : ℝ)) * 100 ≤
        0.13 * Chebyshev.theta (x : ℝ) * (pL1 x / (pL2 x) ^ 3) :=
      mul_le_mul hmul1 hL1_div_L2cb (by norm_num) (by linarith only [htheta.1, hxR])
    have hmul3 : 0.13 * (0.69 * (x : ℝ)) * 100 * 100 ≤
        0.13 * Chebyshev.theta (x : ℝ) * (pL1 x / (pL2 x) ^ 3) * pL3 x :=
      mul_le_mul hmul2 hL3 (by norm_num) (by
        have : 0 ≤ 0.13 * (0.69 * (x : ℝ)) * 100 := by linarith only [hxR]
        linarith only [hmul2, this])
    linarith only [hmul3, hxR]
  have hK_ge_x : (x : ℝ) ≤ (pK x : ℝ) := by
    have h1 := Nat.lt_floor_add_one K0
    have hK_eq : (pK x : ℝ) = (⌊K0⌋₊ : ℝ) + 1 := by simp [pK, K0]
    linarith only [h1, hK_eq, hK0_ge, hxR]
  have hK_ub_tight : (pK x : ℝ) ≤ 0.131 * Chebyshev.theta (x : ℝ) * pL1 x * pL3 x / (pL2 x) ^ 3 := by
    have hfl : (⌊K0⌋₊ : ℝ) ≤ K0 := Nat.floor_le (by linarith only [hK0_ge, hxR])
    have hK_eq : (pK x : ℝ) = (⌊K0⌋₊ : ℝ) + 1 := by simp [pK, K0]
    have hgap : (1 : ℝ) ≤ 0.001 * Chebyshev.theta (x : ℝ) * pL1 x * pL3 x / (pL2 x) ^ 3 := by
      have heq : 0.001 * Chebyshev.theta (x : ℝ) * pL1 x * pL3 x / (pL2 x) ^ 3 = K0 / 130 := by
        dsimp only [K0]; ring
      linarith only [heq, hK0_ge, hxR]
    have hsub : 0.131 * Chebyshev.theta (x : ℝ) * pL1 x * pL3 x / (pL2 x) ^ 3 - K0 =
        0.001 * Chebyshev.theta (x : ℝ) * pL1 x * pL3 x / (pL2 x) ^ 3 := by
      dsimp only [K0]; ring
    linarith only [hfl, hK_eq, hgap, hsub]
  have hK_le_xL1 : (pK x : ℝ) ≤ (x : ℝ) * pL1 x := by
    have hL3_le_cb : pL3 x ≤ (pL2 x) ^ 3 := by
      have h1 : pL3 x ≤ pL2 x := by
        have h := Real.log_le_sub_one_of_pos hL2_pos
        change pL3 x ≤ pL2 x - 1 at h
        linarith only [h]
      have h2 : pL2 x ≤ (pL2 x) ^ 3 := by
        have hsq : pL2 x ≤ (pL2 x) ^ 2 := by nlinarith only [hL2]
        rw [show (pL2 x) ^ 3 = (pL2 x) ^ 2 * pL2 x by ring]
        nlinarith only [hsq, hL2]
      linarith only [h1, h2]
    have hdiv_le1 : pL3 x / (pL2 x) ^ 3 ≤ 1 := (div_le_one (pow_pos hL2_pos 3)).mpr hL3_le_cb
    have h1 : 0.131 * Chebyshev.theta (x : ℝ) * pL1 x * pL3 x / (pL2 x) ^ 3 =
        0.131 * Chebyshev.theta (x : ℝ) * pL1 x * (pL3 x / (pL2 x) ^ 3) := by ring
    have hmul : 0.131 * Chebyshev.theta (x : ℝ) * pL1 x ≤ 0.131 * (1.39 * (x : ℝ)) * pL1 x := by
      nlinarith only [htheta.2, hL1_pos]
    have h2 : 0.131 * Chebyshev.theta (x : ℝ) * pL1 x * (pL3 x / (pL2 x) ^ 3) ≤
        0.131 * (1.39 * (x : ℝ)) * pL1 x * 1 :=
      mul_le_mul hmul hdiv_le1 (by positivity) (by positivity)
    nlinarith only [hK_ub_tight, h1, h2, hxR, hL1_pos]
  exact ⟨hx100k, hL1, hL2, hL3, htheta.1, htheta.2, hT_lb, hT_ub, hD_ge2, hD_ub, hlogD,
    hZ_lb, hZ_ub, hlogZ, hW1_ge3, hW1_lb, hW1_ub, hlogW1_ub, hexp_W1, hY_ge_L1cb,
    hlogY_lb, hlogY_ub, hW1_lt_Y, hY_lt_Z, hZ_lt_x, hK_ge_x, hK_le_xL1, hK_ub_tight⟩

/-- Eventually, the `pT`, `pD`, `pK`, and small-prime hypotheses of `exists_n_factorial_ratio_lt_two` hold. -/
private lemma eventually_TDK_hypotheses :
    ∀ᶠ x : ℕ in atTop,
      pK x ≤ pT x * primorial x ∧
      (x : ℝ) ≤ Real.sqrt (2 * ((pT x * primorial x : ℕ) : ℝ)) ∧
      10 * pK x ≤ pT x ∧
      (pD x : ℝ) + (pD x : ℝ) ^ 2 ≤
        ((pT x : ℝ) / (10 * (pK x : ℝ))) / Real.log ((pD x : ℝ) + 1) ∧
      (pK x : ℝ) * (2 * Real.sqrt 2 * Real.log (6 * ((pT x * primorial x : ℕ) : ℝ)) /
        Real.sqrt ((pT x * primorial x : ℕ) : ℝ)) ≤ 0.05 := by
  have hexp3_100 : Tendsto (fun x : ℕ ↦ (x : ℝ) ^ 3 / Real.exp ((3 / 100 : ℝ) * (x : ℝ)))
      atTop (nhds 0) :=
    (tendsto_pow_div_exp_pos_mul_zero 3 (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hexp3_35 : Tendsto (fun x : ℕ ↦ (x : ℝ) ^ 3 / Real.exp ((35 / 100 : ℝ) * (x : ℝ)))
      atTop (nhds 0) :=
    (tendsto_pow_div_exp_pos_mul_zero 3 (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_param_estimates,
    hexp3_100.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10000)),
    hexp3_35.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10000))] with x hP he1 he2
  rcases hP with ⟨hx100k, hL1, _, _, hth_lb, hth_ub, hT_lb, hT_ub, hD_ge2, hD_ub, hlogD,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, hK_ge_x, hK_le_xL1, _⟩
  have hxR : (100000 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx100k
  have hL1_le_x : pL1 x ≤ (x : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (by linarith only [hxR] : (0 : ℝ) < (x : ℝ))
    change pL1 x ≤ (x : ℝ) - 1 at h
    linarith only [h]
  have hK_le_x2 : (pK x : ℝ) ≤ (x : ℝ) ^ 2 := by
    nlinarith only [hK_le_xL1, hL1_le_x, hxR]
  -- Bound x^3 ≤ exp(3x/100) / 10000.
  have hx3_le1 : 10000 * (x : ℝ) ^ 3 ≤ Real.exp ((3 / 100 : ℝ) * (x : ℝ)) := by
    have h1 := (div_lt_iff₀ (Real.exp_pos _)).mp he1
    linarith only [h1]
  have hx3_le2 : 10000 * (x : ℝ) ^ 3 ≤ Real.exp ((35 / 100 : ℝ) * (x : ℝ)) := by
    have h1 := (div_lt_iff₀ (Real.exp_pos _)).mp he2
    linarith only [h1]
  -- Primorial bounds: exp(0.69 x) ≤ primorial x ≤ exp(1.39 x).
  have hM_eq : (primorial x : ℝ) = Real.exp (Chebyshev.theta (x : ℝ)) := by
    have h := Chebyshev.theta_eq_log_primorial (x : ℝ)
    rw [Nat.floor_natCast] at h
    rw [h, Real.exp_log (by exact_mod_cast primorial_pos x)]
  have hM_lb : Real.exp (0.69 * (x : ℝ)) ≤ (primorial x : ℝ) := by
    rw [hM_eq]; exact Real.exp_le_exp.mpr hth_lb
  have hM_ub : (primorial x : ℝ) ≤ Real.exp (1.39 * (x : ℝ)) := by
    rw [hM_eq]; exact Real.exp_le_exp.mpr hth_ub
  have hTM_lb : Real.exp (0.74 * (x : ℝ)) / 2 ≤ ((pT x * primorial x : ℕ) : ℝ) := by
    push_cast
    calc Real.exp (0.74 * (x : ℝ)) / 2
        = (Real.exp ((x : ℝ) / 20) / 2) * Real.exp (0.69 * (x : ℝ)) := by
          rw [← mul_div_right_comm, ← Real.exp_add]; congr 2; ring
      _ ≤ (pT x : ℝ) * (primorial x : ℝ) :=
          mul_le_mul hT_lb hM_lb (Real.exp_pos _).le (by positivity)
  have hTM_ub : ((pT x * primorial x : ℕ) : ℝ) ≤ Real.exp (1.44 * (x : ℝ)) := by
    push_cast
    calc (pT x : ℝ) * (primorial x : ℝ)
        ≤ Real.exp ((x : ℝ) / 20) * Real.exp (1.39 * (x : ℝ)) :=
          mul_le_mul hT_ub hM_ub (by positivity) (Real.exp_pos _).le
      _ = Real.exp (1.44 * (x : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
  have h10KT : 10 * pK x ≤ pT x := by
    have h1 : (10 * (pK x : ℝ)) ≤ Real.exp ((x : ℝ) / 20) / 2 := by
      have hexp : Real.exp ((3 / 100 : ℝ) * (x : ℝ)) ≤ Real.exp ((x : ℝ) / 20) :=
        Real.exp_le_exp.mpr (by linarith only [hxR])
      have hx2_le_x3 : (x : ℝ) ^ 2 ≤ (x : ℝ) ^ 3 := by nlinarith only [hxR]
      linarith only [hK_le_x2, hx2_le_x3, hx3_le1, hexp]
    have hR : ((10 * pK x : ℕ) : ℝ) ≤ (pT x : ℝ) := by push_cast; linarith only [h1, hT_lb]
    exact_mod_cast hR
  have hKM : pK x ≤ pT x * primorial x := by
    have hM1 : 1 ≤ primorial x := primorial_pos x
    have : pK x ≤ pT x := by omega
    exact this.trans (Nat.le_mul_of_pos_right _ hM1)
  have hxsqrt : (x : ℝ) ≤ Real.sqrt (2 * ((pT x * primorial x : ℕ) : ℝ)) := by
    rw [Real.le_sqrt (by linarith only [hxR]) (by positivity)]
    have h1 : Real.exp ((35 / 100 : ℝ) * (x : ℝ)) ≤ Real.exp (0.74 * (x : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith only [hxR])
    have hx2_le_x3 : (x : ℝ) ^ 2 ≤ (x : ℝ) ^ 3 := by nlinarith only [hxR]
    linarith only [hx2_le_x3, hx3_le2, h1, hTM_lb]
  have hD_small : (pD x : ℝ) + (pD x : ℝ) ^ 2 ≤
      ((pT x : ℝ) / (10 * (pK x : ℝ))) / Real.log ((pD x : ℝ) + 1) := by
    have hlogD_ub : Real.log ((pD x : ℝ) + 1) ≤ (x : ℝ) / 50 := by
      have h1 : (pD x : ℝ) + 1 ≤ 2 * Real.exp ((x : ℝ) / 100) := by
        have h2 : (1 : ℝ) ≤ Real.exp ((x : ℝ) / 100) := Real.one_le_exp (by linarith only [hxR])
        linarith only [hD_ub, h2]
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp] at h2
      have hlog2 : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
      linarith only [h2, hlog2, hxR]
    have hD_sum : (pD x : ℝ) + (pD x : ℝ) ^ 2 ≤ 2 * Real.exp ((x : ℝ) / 50) := by
      have h1 : (pD x : ℝ) ≤ (pD x : ℝ) ^ 2 := by
        have hD2R : (2 : ℝ) ≤ (pD x : ℝ) := by exact_mod_cast hD_ge2
        nlinarith only [hD2R]
      have h2 : (pD x : ℝ) ^ 2 ≤ Real.exp ((x : ℝ) / 50) := by
        calc (pD x : ℝ) ^ 2 ≤ (Real.exp ((x : ℝ) / 100)) ^ 2 := by gcongr
          _ = Real.exp ((x : ℝ) / 50) := by rw [sq, ← Real.exp_add]; congr 1; ring
      linarith only [h1, h2]
    have hK_pos : (0 : ℝ) < (pK x : ℝ) := by linarith only [hK_ge_x, hxR]
    have hlogD_pos : 0 < Real.log ((pD x : ℝ) + 1) := by linarith only [hlogD, hxR]
    have hprod_ub : (10 * (pK x : ℝ)) * Real.log ((pD x : ℝ) + 1) ≤ (x : ℝ) ^ 3 := by
      have h1 : 10 * (pK x : ℝ) ≤ 10 * (x : ℝ) ^ 2 := by linarith only [hK_le_x2]
      have h2 : (10 * (pK x : ℝ)) * Real.log ((pD x : ℝ) + 1) ≤
          (10 * (x : ℝ) ^ 2) * ((x : ℝ) / 50) :=
        mul_le_mul h1 hlogD_ub hlogD_pos.le (by positivity)
      have h3 : (10 * (x : ℝ) ^ 2) * ((x : ℝ) / 50) = 0.2 * (x : ℝ) ^ 3 := by ring
      have hx3_nn : 0 ≤ (x : ℝ) ^ 3 := by positivity
      linarith only [h2, h3, hx3_nn]
    have hrhs_lb : Real.exp ((x : ℝ) / 20) / (2 * (x : ℝ) ^ 3) ≤
        ((pT x : ℝ) / (10 * (pK x : ℝ))) / Real.log ((pD x : ℝ) + 1) := by
      rw [div_div]
      calc Real.exp ((x : ℝ) / 20) / (2 * (x : ℝ) ^ 3)
          = (Real.exp ((x : ℝ) / 20) / 2) / ((x : ℝ) ^ 3) := by ring
        _ ≤ (pT x : ℝ) / ((10 * (pK x : ℝ)) * Real.log ((pD x : ℝ) + 1)) :=
            div_le_div₀ (by positivity) hT_lb (mul_pos (by positivity) hlogD_pos) hprod_ub
    have hmid : 2 * Real.exp ((x : ℝ) / 50) ≤ Real.exp ((x : ℝ) / 20) / (2 * (x : ℝ) ^ 3) := by
      rw [le_div_iff₀ (by positivity)]
      have hexp_eq : Real.exp ((x : ℝ) / 20) =
          Real.exp ((x : ℝ) / 50) * Real.exp ((3 / 100 : ℝ) * (x : ℝ)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp_eq]
      have h4 : 4 * (x : ℝ) ^ 3 ≤ Real.exp ((3 / 100 : ℝ) * (x : ℝ)) := by
        have hx3_nn : 0 ≤ (x : ℝ) ^ 3 := by positivity
        linarith only [hx3_le1, hx3_nn]
      have he_pos := Real.exp_pos ((x : ℝ) / 50)
      nlinarith only [h4, he_pos]
    exact hD_sum.trans (hmid.trans hrhs_lb)
  have hsmall_bound : (pK x : ℝ) * (2 * Real.sqrt 2 * Real.log (6 * ((pT x * primorial x : ℕ) : ℝ)) /
      Real.sqrt ((pT x * primorial x : ℕ) : ℝ)) ≤ 0.05 := by
    have hlog6 : Real.log (6 * ((pT x * primorial x : ℕ) : ℝ)) ≤ 2 * (x : ℝ) := by
      have h1 : 6 * ((pT x * primorial x : ℕ) : ℝ) ≤ Real.exp (2 * (x : ℝ)) := by
        have h6 : (6 : ℝ) ≤ Real.exp (0.56 * (x : ℝ)) := by
          have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
          calc (6 : ℝ) ≤ (2 : ℝ) ^ (3 : ℕ) := by norm_num
            _ ≤ (Real.exp 1) ^ (3 : ℕ) := pow_le_pow_left₀ (by norm_num) h2e 3
            _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
            _ ≤ Real.exp (0.56 * (x : ℝ)) := Real.exp_le_exp.mpr (by linarith only [hxR])
        calc 6 * ((pT x * primorial x : ℕ) : ℝ)
            ≤ Real.exp (0.56 * (x : ℝ)) * Real.exp (1.44 * (x : ℝ)) :=
              mul_le_mul h6 hTM_ub (by positivity) (Real.exp_pos _).le
          _ = Real.exp (2 * (x : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
      have hTM_pos : (0 : ℝ) < ((pT x * primorial x : ℕ) : ℝ) :=
        lt_of_lt_of_le (by positivity) hTM_lb
      calc Real.log (6 * ((pT x * primorial x : ℕ) : ℝ))
          ≤ Real.log (Real.exp (2 * (x : ℝ))) := Real.log_le_log (by positivity) h1
        _ = 2 * (x : ℝ) := Real.log_exp _
    have hsqrt_lb : Real.exp (0.35 * (x : ℝ)) ≤ Real.sqrt ((pT x * primorial x : ℕ) : ℝ) := by
      rw [Real.le_sqrt (Real.exp_pos _).le (by positivity)]
      have h1 : Real.exp (0.70 * (x : ℝ)) ≤ Real.exp (0.74 * (x : ℝ)) / 2 := by
        have h2 : (2 : ℝ) ≤ Real.exp (0.04 * (x : ℝ)) := by
          have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
          exact h2e.trans (Real.exp_le_exp.mpr (by linarith only [hxR]))
        have hexp_eq : Real.exp (0.74 * (x : ℝ)) =
            Real.exp (0.70 * (x : ℝ)) * Real.exp (0.04 * (x : ℝ)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hexp_eq]
        have he_pos := Real.exp_pos (0.70 * (x : ℝ))
        nlinarith only [h2, he_pos]
      calc (Real.exp (0.35 * (x : ℝ))) ^ 2
          = Real.exp (0.70 * (x : ℝ)) := by rw [sq, ← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (0.74 * (x : ℝ)) / 2 := h1
        _ ≤ ((pT x * primorial x : ℕ) : ℝ) := hTM_lb
    have hsq2 : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hnum_le : (pK x : ℝ) * (2 * Real.sqrt 2 * Real.log (6 * ((pT x * primorial x : ℕ) : ℝ))) ≤
        8 * (x : ℝ) ^ 3 := by
      have hlog_nn : 0 ≤ Real.log (6 * ((pT x * primorial x : ℕ) : ℝ)) := by
        have hTM1 : (1 : ℝ) ≤ ((pT x * primorial x : ℕ) : ℝ) := by
          have h1 : (2 : ℝ) ≤ Real.exp (0.74 * (x : ℝ)) := by
            have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
            exact h2e.trans (Real.exp_le_exp.mpr (by linarith only [hxR]))
          linarith only [hTM_lb, h1]
        exact Real.log_nonneg (by linarith only [hTM1])
      have h1 : 2 * Real.sqrt 2 * Real.log (6 * ((pT x * primorial x : ℕ) : ℝ)) ≤ 8 * (x : ℝ) := by
        nlinarith only [hsq2, hlog6, hlog_nn, Real.sqrt_nonneg 2]
      calc (pK x : ℝ) * (2 * Real.sqrt 2 * Real.log (6 * ((pT x * primorial x : ℕ) : ℝ)))
          ≤ (x : ℝ) ^ 2 * (8 * (x : ℝ)) :=
            mul_le_mul hK_le_x2 h1 (by positivity) (by positivity)
        _ = 8 * (x : ℝ) ^ 3 := by ring
    calc (pK x : ℝ) * (2 * Real.sqrt 2 * Real.log (6 * ((pT x * primorial x : ℕ) : ℝ)) /
            Real.sqrt ((pT x * primorial x : ℕ) : ℝ))
        = (pK x : ℝ) * (2 * Real.sqrt 2 * Real.log (6 * ((pT x * primorial x : ℕ) : ℝ))) /
            Real.sqrt ((pT x * primorial x : ℕ) : ℝ) := by ring
      _ ≤ (8 * (x : ℝ) ^ 3) / Real.exp (0.35 * (x : ℝ)) :=
          div_le_div₀ (by positivity) hnum_le (Real.exp_pos _) hsqrt_lb
      _ ≤ 0.05 := by
          rw [div_le_iff₀ (Real.exp_pos _)]
          have heq : Real.exp ((35 / 100 : ℝ) * (x : ℝ)) = Real.exp (0.35 * (x : ℝ)) := by
            congr 1; ring
          have hx3_nn : 0 ≤ (x : ℝ) ^ 3 := by positivity
          linarith only [hx3_le2, heq, hx3_nn]
  exact ⟨hKM, hxsqrt, h10KT, hD_small, hsmall_bound⟩

/-- Eventually, Stage 2 survivors fit inside Stage 3 primes `(pZ x, x]`, and Set B is bounded. -/
private lemma eventually_stage23_and_setB :
    ∀ᶠ x : ℕ in atTop,
      (((Finset.Icc 1 (pK x)).filter (fun j ↦ ∃ q ∈ j.primeFactors, pZ x < q)).card : ℝ) ≤
        1.43 * (pK x : ℝ) * pL2 x / pL1 x ∧
      (((Finset.Icc 1 (pK x)).filter (fun j ↦ ∃ q ∈ j.primeFactors, pZ x < q)).card : ℝ) *
          ∏ p ∈ Nat.primesLE (pY x) \ Nat.primesLE (pW1 x), (1 - (1 : ℝ) / (p : ℝ)) ≤
        ((Nat.primesLE x \ Nat.primesLE (pZ x)).card : ℝ) := by
  have hpi_ev : ∀ᶠ X : ℝ in atTop, (Nat.primeCounting ⌊X⌋₊ : ℝ) ≤ 1.40 * X / Real.log X := by
    have h := Chebyshev.eventually_primeCounting_le (ε := 0.01) (by norm_num)
    filter_upwards [h, eventually_gt_atTop (1 : ℝ)] with X hX hX1
    have hlog4 : Real.log 4 + 0.01 ≤ 1.40 := by
      have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [h4, Real.log_pow]; push_cast; linarith [Real.log_two_lt_d9]
    have hlogX : 0 < Real.log X := Real.log_pos hX1
    calc (Nat.primeCounting ⌊X⌋₊ : ℝ)
        ≤ (Real.log 4 + 0.01) * X / Real.log X := hX
      _ ≤ 1.40 * X / Real.log X := by gcongr
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hpi_ev
  have hz_top : Tendsto (fun x : ℕ ↦ (pZ x : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      ((tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num : (0 : ℝ) < 200))
    filter_upwards [eventually_param_estimates] with x hP
    exact hP.2.2.2.2.2.2.2.2.2.2.2.1
  filter_upwards [eventually_param_estimates,
    hz_top.eventually (eventually_ge_atTop (max X₀ 2))] with x hP hZX₀
  rcases hP with ⟨hx100k, hL1, hL2, hL3, hth_lb, hth_ub, _, _, _, _, _, hZ_lb, hZ_ub, hlogZ,
    hW1_ge3, _, _, hlogW1_ub, hexp_W1, _, hlogY_lb, _, hW1_lt_Y, hY_lt_Z, hZ_lt_x,
    _, hK_le_xL1, hK_ub_tight⟩
  have hxR : (100000 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx100k
  have hZ_ge2 : 2 ≤ pZ x := by
    have : (2 : ℝ) ≤ (pZ x : ℝ) := (le_max_right X₀ 2).trans hZX₀
    exact_mod_cast this
  have hpi_z : ∀ X : ℝ, (pZ x : ℝ) ≤ X → (Nat.primeCounting ⌊X⌋₊ : ℝ) ≤ 1.40 * X / Real.log X :=
    fun X hX ↦ hX₀ X ((le_max_left X₀ 2).trans (hZX₀.trans hX))
  have hB0 := setB_card_le (K := pK x) hZ_ge2 (by norm_num) hpi_z
  -- Bound 1 + log (pK x / pZ x + 1) ≤ 1.01 * pL2 x.
  have hKZ_ub : ((pK x / pZ x : ℕ) : ℝ) + 1 ≤ 201 * pL1 x := by
    have hZ_pos : (0 : ℝ) < (pZ x : ℝ) := by linarith only [hZ_lb, hxR]
    have hdiv : ((pK x / pZ x : ℕ) : ℝ) ≤ (pK x : ℝ) / (pZ x : ℝ) := by
      rw [le_div_iff₀ hZ_pos]; exact_mod_cast Nat.div_mul_le_self (pK x) (pZ x)
    have h2 : (pK x : ℝ) / (pZ x : ℝ) ≤ 200 * pL1 x := by
      rw [div_le_iff₀ hZ_pos]
      calc (pK x : ℝ) ≤ (x : ℝ) * pL1 x := hK_le_xL1
        _ = 200 * pL1 x * ((x : ℝ) / 200) := by ring
        _ ≤ 200 * pL1 x * (pZ x : ℝ) := by gcongr
    linarith only [hdiv, h2, hL1]
  have hlogKZ : 1 + Real.log (((pK x / pZ x : ℕ) : ℝ) + 1) ≤ 1.01 * pL2 x := by
    have hlog201 : Real.log 201 ≤ 10 := by
      have : (201 : ℝ) ≤ Real.exp 10 := by
        have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
        calc (201 : ℝ) ≤ (2 : ℝ) ^ (10 : ℕ) := by norm_num
          _ ≤ (Real.exp 1) ^ (10 : ℕ) := pow_le_pow_left₀ (by norm_num) h1 10
          _ = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
      calc Real.log 201 ≤ Real.log (Real.exp 10) := Real.log_le_log (by norm_num) this
        _ = 10 := Real.log_exp 10
    have h1 : Real.log (((pK x / pZ x : ℕ) : ℝ) + 1) ≤ Real.log (201 * pL1 x) :=
      Real.log_le_log (by positivity) hKZ_ub
    rw [Real.log_mul (by norm_num) (by linarith only [hL1])] at h1
    change Real.log (((pK x / pZ x : ℕ) : ℝ) + 1) ≤ Real.log 201 + pL2 x at h1
    linarith only [h1, hlog201, hL2]
  have hB_le : (((Finset.Icc 1 (pK x)).filter (fun j ↦ ∃ q ∈ j.primeFactors, pZ x < q)).card : ℝ) ≤
      1.43 * (pK x : ℝ) * pL2 x / pL1 x := by
    have h1 : 1.40 * (pK x : ℝ) / Real.log (pZ x : ℝ) ≤ 1.40 * (pK x : ℝ) / (0.99 * pL1 x) := by
      gcongr
    calc (((Finset.Icc 1 (pK x)).filter (fun j ↦ ∃ q ∈ j.primeFactors, pZ x < q)).card : ℝ)
        ≤ (1.40 * (pK x : ℝ) / Real.log (pZ x : ℝ)) * (1 + Real.log (((pK x / pZ x : ℕ) : ℝ) + 1)) := hB0
      _ ≤ (1.40 * (pK x : ℝ) / (0.99 * pL1 x)) * (1.01 * pL2 x) :=
          mul_le_mul h1 hlogKZ (by
            have h0 : 0 ≤ Real.log (((pK x / pZ x : ℕ) : ℝ) + 1) := Real.log_nonneg (by linarith)
            linarith only [h0]) (by positivity)
      _ = (1.40 * 1.01 / 0.99) * ((pK x : ℝ) * pL2 x / pL1 x) := by ring
      _ ≤ 1.43 * ((pK x : ℝ) * pL2 x / pL1 x) := by
          have hnn : 0 ≤ (pK x : ℝ) * pL2 x / pL1 x := by positivity
          nlinarith only [hnn]
      _ = 1.43 * (pK x : ℝ) * pL2 x / pL1 x := by ring
  -- Bound Stage 2 product ∏_{W1 < p ≤ Y} (1 - 1/p) ≤ 3.21 * L2^2 / (L1 * L3).
  have hprod_le : ∏ p ∈ Nat.primesLE (pY x) \ Nat.primesLE (pW1 x), (1 - (1 : ℝ) / (p : ℝ)) ≤
      3.21 * (pL2 x) ^ 2 / (pL1 x * pL3 x) := by
    have h1 : ∏ p ∈ Nat.primesLE (pY x) \ Nat.primesLE (pW1 x), (1 - (1 : ℝ) / (p : ℝ)) ≤
        Real.exp (-∑ p ∈ Nat.primesLE (pY x) \ Nat.primesLE (pW1 x), (1 : ℝ) / (p : ℝ)) := by
      rw [← Finset.sum_neg_distrib, Real.exp_sum]
      refine prod_le_prod_nonneg (fun p hp ↦ ?_) (fun p _ ↦ ?_)
      · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
          exact_mod_cast (Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp hp).1).two_le
        have hle : (1 : ℝ) / (p : ℝ) ≤ 1 := (div_le_one (by linarith only [hp2])).mpr (by linarith only [hp2])
        linarith only [hle]
      · have h := Real.add_one_le_exp (-((1 : ℝ) / (p : ℝ)))
        linarith only [h]
    have hsum_ge := sum_inv_primes_Ioc_ge hW1_ge3 hW1_lt_Y
    have hlogY_pos : 0 < Real.log (pY x : ℝ) := by
      have h0 : 0 < 0.319 * pL1 x * pL3 x / pL2 x := by positivity
      linarith only [h0, hlogY_lb]
    have hlogW1_pos : 0 < Real.log ((pW1 x : ℝ) + 1) := by
      refine Real.log_pos ?_
      have h3 : (3 : ℝ) ≤ (pW1 x : ℝ) := by exact_mod_cast hW1_ge3
      linarith only [h3]
    have h2 : Real.exp (-∑ p ∈ Nat.primesLE (pY x) \ Nat.primesLE (pW1 x), (1 : ℝ) / (p : ℝ)) ≤
        Real.exp (21 / Real.log (pW1 x : ℝ)) * (Real.log ((pW1 x : ℝ) + 1) / Real.log (pY x : ℝ)) := by
      have hneg : -∑ p ∈ Nat.primesLE (pY x) \ Nat.primesLE (pW1 x), (1 : ℝ) / (p : ℝ) ≤
          21 / Real.log (pW1 x : ℝ) +
            (Real.log (Real.log ((pW1 x : ℝ) + 1)) - Real.log (Real.log (pY x : ℝ))) := by
        have hcast : ((pW1 x + 1 : ℕ) : ℝ) = (pW1 x : ℝ) + 1 := by push_cast; rfl
        rw [hcast] at hsum_ge
        linarith only [hsum_ge]
      calc Real.exp (-∑ p ∈ Nat.primesLE (pY x) \ Nat.primesLE (pW1 x), (1 : ℝ) / (p : ℝ))
          ≤ Real.exp (21 / Real.log (pW1 x : ℝ) +
              (Real.log (Real.log ((pW1 x : ℝ) + 1)) - Real.log (Real.log (pY x : ℝ)))) :=
            Real.exp_le_exp.mpr hneg
        _ = Real.exp (21 / Real.log (pW1 x : ℝ)) *
              (Real.log ((pW1 x : ℝ) + 1) / Real.log (pY x : ℝ)) := by
            rw [Real.exp_add, Real.exp_sub, Real.exp_log hlogW1_pos, Real.exp_log hlogY_pos]
    have hratio : Real.log ((pW1 x : ℝ) + 1) / Real.log (pY x : ℝ) ≤
        (1.01 / 0.319) * ((pL2 x) ^ 2 / (pL1 x * pL3 x)) := by
      calc Real.log ((pW1 x : ℝ) + 1) / Real.log (pY x : ℝ)
          ≤ (1.01 * pL2 x) / (0.319 * pL1 x * pL3 x / pL2 x) :=
            div_le_div₀ (by positivity) hlogW1_ub (by positivity) hlogY_lb
        _ = (1.01 / 0.319) * ((pL2 x) ^ 2 / (pL1 x * pL3 x)) := by
            have hL1_ne : pL1 x ≠ 0 := by linarith only [hL1]
            have hL2_ne : pL2 x ≠ 0 := by linarith only [hL2]
            have hL3_ne : pL3 x ≠ 0 := by linarith only [hL3]
            field_simp
    calc ∏ p ∈ Nat.primesLE (pY x) \ Nat.primesLE (pW1 x), (1 - (1 : ℝ) / (p : ℝ))
        ≤ Real.exp (21 / Real.log (pW1 x : ℝ)) *
            (Real.log ((pW1 x : ℝ) + 1) / Real.log (pY x : ℝ)) := h1.trans h2
      _ ≤ 1.01 * ((1.01 / 0.319) * ((pL2 x) ^ 2 / (pL1 x * pL3 x))) :=
          mul_le_mul hexp_W1 hratio (by positivity) (by norm_num)
      _ = (1.01 * 1.01 / 0.319) * ((pL2 x) ^ 2 / (pL1 x * pL3 x)) := by ring
      _ ≤ 3.21 * ((pL2 x) ^ 2 / (pL1 x * pL3 x)) := by
          have hnn : 0 ≤ (pL2 x) ^ 2 / (pL1 x * pL3 x) := by positivity
          nlinarith only [hnn]
      _ = 3.21 * (pL2 x) ^ 2 / (pL1 x * pL3 x) := by ring
  -- Lower bound Stage 3 primes ≥ 0.97 * θ(x) / L1.
  have hP3_ge : 0.97 * Chebyshev.theta (x : ℝ) / pL1 x ≤
      ((Nat.primesLE x \ Nat.primesLE (pZ x)).card : ℝ) := by
    have h1 := primes_sdiff_card_ge hZ_lt_x.le (by omega)
    have hthZ : Chebyshev.theta (pZ x : ℝ) ≤ 0.03 * Chebyshev.theta (x : ℝ) := by
      have h2 := Chebyshev.theta_le_log4_mul_x (x := (pZ x : ℝ)) (by positivity)
      have hlog4 : Real.log 4 ≤ 1.39 := by
        have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
        rw [h4, Real.log_pow]; push_cast; linarith only [Real.log_two_lt_d9]
      have h3 : Chebyshev.theta (pZ x : ℝ) ≤ 1.39 * ((x : ℝ) / 100) := by
        have hZ_nn : (0 : ℝ) ≤ (pZ x : ℝ) := by positivity
        nlinarith only [h2, hlog4, hZ_ub, hZ_nn]
      linarith only [h3, hth_lb]
    have h2 : 0.97 * Chebyshev.theta (x : ℝ) / pL1 x ≤
        (Chebyshev.theta (x : ℝ) - Chebyshev.theta (pZ x : ℝ)) / pL1 x := by
      gcongr; linarith only [hthZ]
    exact h2.trans h1
  refine ⟨hB_le, ?_⟩
  have hprod_nn : 0 ≤ ∏ p ∈ Nat.primesLE (pY x) \ Nat.primesLE (pW1 x), (1 - (1 : ℝ) / (p : ℝ)) := by
    refine Finset.prod_nonneg fun p hp ↦ ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp hp).1).two_le
    have hle : (1 : ℝ) / (p : ℝ) ≤ 1 := (div_le_one (by linarith only [hp2])).mpr (by linarith only [hp2])
    linarith only [hle]
  have hL1_ne : pL1 x ≠ 0 := by linarith only [hL1]
  have hL2_ne : pL2 x ≠ 0 := by linarith only [hL2]
  have hL3_ne : pL3 x ≠ 0 := by linarith only [hL3]
  have hcomb : (1.43 * (pK x : ℝ) * pL2 x / pL1 x) * (3.21 * (pL2 x) ^ 2 / (pL1 x * pL3 x)) ≤
      0.97 * Chebyshev.theta (x : ℝ) / pL1 x := by
    calc (1.43 * (pK x : ℝ) * pL2 x / pL1 x) * (3.21 * (pL2 x) ^ 2 / (pL1 x * pL3 x))
        = (1.43 * 3.21) * (pK x : ℝ) * ((pL2 x) ^ 3 / ((pL1 x) ^ 2 * pL3 x)) := by ring
      _ ≤ (1.43 * 3.21) * (0.131 * Chebyshev.theta (x : ℝ) * pL1 x * pL3 x / (pL2 x) ^ 3) *
            ((pL2 x) ^ 3 / ((pL1 x) ^ 2 * pL3 x)) := by gcongr
      _ = (1.43 * 3.21 * 0.131) * (Chebyshev.theta (x : ℝ) / pL1 x) := by
          field_simp
      _ ≤ 0.97 * (Chebyshev.theta (x : ℝ) / pL1 x) := by
          have hnn : 0 ≤ Chebyshev.theta (x : ℝ) / pL1 x := by positivity
          nlinarith only [hnn]
      _ = 0.97 * Chebyshev.theta (x : ℝ) / pL1 x := by ring
  calc (((Finset.Icc 1 (pK x)).filter (fun j ↦ ∃ q ∈ j.primeFactors, pZ x < q)).card : ℝ) *
        ∏ p ∈ Nat.primesLE (pY x) \ Nat.primesLE (pW1 x), (1 - (1 : ℝ) / (p : ℝ))
      ≤ (1.43 * (pK x : ℝ) * pL2 x / pL1 x) * (3.21 * (pL2 x) ^ 2 / (pL1 x * pL3 x)) :=
        mul_le_mul hB_le hprod_le hprod_nn (by positivity)
    _ ≤ 0.97 * Chebyshev.theta (x : ℝ) / pL1 x := hcomb
    _ ≤ ((Nat.primesLE x \ Nat.primesLE (pZ x)).card : ℝ) := hP3_ge

/-- Eventually, the four CRT covering error terms satisfy the `0.40` bound. -/
private lemma eventually_main_small :
    ∀ᶠ x : ℕ in atTop,
      1600 * Real.exp 6 * (pL1 x / (x : ℝ)) *
        ((pK x : ℝ) / (pY x : ℝ) +
          (((Finset.Icc 1 (pK x)).filter (fun j ↦ ∀ p ∈ j.primeFactors, p ≤ pY x)).card : ℝ) +
          (((Finset.Icc 1 (pK x)).filter (fun j ↦ ∃ q ∈ j.primeFactors, pZ x < q)).card : ℝ) / (pW1 x : ℝ) +
          ((Nat.primesLE x \ Nat.primesLE (pZ x)).card : ℝ) / (pZ x : ℝ)) ≤ 0.40 := by
  have hL1_top : Tendsto pL1 atTop atTop := tendsto_log_nat_atTop
  have hL2_top : Tendsto pL2 atTop atTop := tendsto_log_log_nat_atTop
  have hL3_top : Tendsto pL3 atTop atTop := tendsto_log_log_log_nat_atTop
  have hlogL3_div_L3 : Tendsto (fun x ↦ Real.log (pL3 x) / pL3 x) atTop (nhds 0) :=
    tendsto_log_div_self_zero.comp hL3_top
  have hL3_div_L2 : Tendsto (fun x ↦ pL3 x / pL2 x) atTop (nhds 0) :=
    tendsto_log_div_self_zero.comp hL2_top
  have hL1_div_x : Tendsto (fun x : ℕ ↦ pL1 x / (x : ℝ)) atTop (nhds 0) :=
    tendsto_log_div_self_zero.comp tendsto_natCast_atTop_atTop
  -- Helper constant C0 = 1600 * exp 6.
  let C0 : ℝ := 1600 * Real.exp 6
  have hC0_pos : 0 < C0 := by positivity
  filter_upwards [eventually_param_estimates, eventually_stage23_and_setB,
    hL1_top.eventually (eventually_ge_atTop (10 * C0)),
    hL2_top.eventually (eventually_ge_atTop (10 * C0)),
    hL3_top.eventually (eventually_ge_atTop (1000 : ℝ)),
    hlogL3_div_L3.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 0.005)),
    hL3_div_L2.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 0.001)),
    hL1_div_x.eventually (gt_mem_nhds (show (0 : ℝ) < 0.10 / (200 * C0) by positivity))] with
    x hP hB23 hL1_big hL2_big hL3_1k hlogL3 hL32 hL1x
  rcases hP with ⟨hx100k, hL1, hL2, hL3, _, hth_ub, _, _, _, _, _, hZ_lb, _, _,
    _, hW1_lb, _, _, _, hY_ge_L1cb, hlogY_lb, hlogY_ub, _, hY_lt_Z, hZ_lt_x,
    hK_ge_x, hK_le_xL1, hK_ub_tight⟩
  have hxR : (100000 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx100k
  have hL1_pos : 0 < pL1 x := by linarith only [hL1]
  have hL2_pos : 0 < pL2 x := by linarith only [hL2]
  have hL3_pos : 0 < pL3 x := by linarith only [hL3]
  -- Term 1: C0 * (L1 / x) * (K / Y) ≤ 0.10.
  have hT1 : C0 * (pL1 x / (x : ℝ)) * ((pK x : ℝ) / (pY x : ℝ)) ≤ 0.10 := by
    have h1 : (pK x : ℝ) / (pY x : ℝ) ≤ (x : ℝ) * pL1 x / (pL1 x) ^ 3 :=
      div_le_div₀ (by positivity) hK_le_xL1 (pow_pos hL1_pos 3) hY_ge_L1cb
    calc C0 * (pL1 x / (x : ℝ)) * ((pK x : ℝ) / (pY x : ℝ))
        ≤ C0 * (pL1 x / (x : ℝ)) * ((x : ℝ) * pL1 x / (pL1 x) ^ 3) := by gcongr
      _ = C0 / pL1 x := by
          have hx_ne : (x : ℝ) ≠ 0 := by linarith only [hxR]
          have hL1_ne : pL1 x ≠ 0 := hL1_pos.ne'
          field_simp
      _ ≤ 0.10 := by rw [div_le_iff₀ hL1_pos]; linarith only [hL1_big]
  -- Term 2: C0 * (L1 / x) * |SetA| ≤ 0.10 via smooth_card_le_exp.
  have hT2 : C0 * (pL1 x / (x : ℝ)) *
      (((Finset.Icc 1 (pK x)).filter (fun j ↦ ∀ p ∈ j.primeFactors, p ≤ pY x)).card : ℝ) ≤ 0.10 := by
    have hK1 : 1 ≤ pK x := by
      have : (1 : ℝ) ≤ (pK x : ℝ) := by linarith only [hK_ge_x, hxR]
      exact_mod_cast this
    have hY3 : 3 ≤ pY x := by
      have hcb : (3 : ℝ) ≤ pL1 x ^ 3 := by
        have hsq : (3 : ℝ) ≤ pL1 x ^ 2 := by nlinarith only [hL1]
        rw [show pL1 x ^ 3 = pL1 x ^ 2 * pL1 x by ring]
        nlinarith only [hsq, hL1]
      have : (3 : ℝ) ≤ (pY x : ℝ) := by linarith only [hY_ge_L1cb, hcb]
      exact_mod_cast this
    have hlogY_pos : 0 < Real.log (pY x : ℝ) := by
      have h0 : 0 < 0.319 * pL1 x * pL3 x / pL2 x := by positivity
      linarith only [h0, hlogY_lb]
    have hlogK_lb : pL1 x ≤ Real.log (pK x : ℝ) :=
      Real.log_le_log (by linarith only [hxR]) hK_ge_x
    have hlogK_ub : Real.log (pK x : ℝ) ≤ pL1 x + pL2 x := by
      have h1 := Real.log_le_log (by linarith only [hK_ge_x, hxR]) hK_le_xL1
      rwa [Real.log_mul (by linarith only [hxR]) hL1_pos.ne'] at h1
    let u : ℝ := Real.log (pK x : ℝ) / Real.log (pY x : ℝ)
    have hu_lb : 3.125 * (pL2 x / pL3 x) ≤ u := by
      dsimp only [u]
      calc 3.125 * (pL2 x / pL3 x)
          = pL1 x / (0.32 * pL1 x * pL3 x / pL2 x) := by
            have hL1_ne : pL1 x ≠ 0 := hL1_pos.ne'
            have hL2_ne : pL2 x ≠ 0 := hL2_pos.ne'
            have hL3_ne : pL3 x ≠ 0 := hL3_pos.ne'
            field_simp; ring
        _ ≤ Real.log (pK x : ℝ) / Real.log (pY x : ℝ) :=
            div_le_div₀ (by linarith only [hL1, hlogK_lb]) hlogK_lb hlogY_pos hlogY_ub
    have hu_ub : u ≤ 3.3 * (pL2 x / pL3 x) := by
      dsimp only [u]
      have hL2_le : pL2 x ≤ 0.04 * pL1 x := by
        have hsq : Real.sqrt (pL1 x) ≤ 0.02 * pL1 x := by
          rw [Real.sqrt_le_left (by linarith only [hL1])]
          nlinarith only [hL1]
        have hlog_sq : Real.log (pL1 x) ≤ 2 * Real.sqrt (pL1 x) := by
          have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hL1_pos)
          have h2 := Real.log_sqrt hL1_pos.le
          linarith only [h1, h2]
        change Real.log (pL1 x) ≤ 0.04 * pL1 x
        linarith only [hsq, hlog_sq]
      calc Real.log (pK x : ℝ) / Real.log (pY x : ℝ)
          ≤ (1.04 * pL1 x) / (0.319 * pL1 x * pL3 x / pL2 x) :=
            div_le_div₀ (by linarith only [hL1]) (by linarith only [hlogK_ub, hL2_le])
              (by positivity) hlogY_lb
        _ = (1.04 / 0.319) * (pL2 x / pL3 x) := by
            have hL1_ne : pL1 x ≠ 0 := hL1_pos.ne'
            have hL2_ne : pL2 x ≠ 0 := hL2_pos.ne'
            have hL3_ne : pL3 x ≠ 0 := hL3_pos.ne'
            field_simp
        _ ≤ 3.3 * (pL2 x / pL3 x) := by
            have hnn : 0 ≤ pL2 x / pL3 x := by positivity
            nlinarith only [hnn]
    have hL2_div_L3_ge : (1000 : ℝ) ≤ pL2 x / pL3 x := by
      rw [le_div_iff₀ hL3_pos]
      have h1 : pL3 x ≤ 0.001 * pL2 x := ((div_lt_iff₀ hL2_pos).mp hL32).le
      linarith only [h1]
    have hu_ge1000 : (1000 : ℝ) ≤ u := by linarith only [hu_lb, hL2_div_L3_ge]
    have hu_pos : 0 < u := by linarith only [hu_ge1000]
    have hlogu_ge : 0.995 * pL3 x ≤ Real.log u := by
      have h1 : pL2 x / pL3 x ≤ u := by linarith only [hu_lb, hL2_div_L3_ge]
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_div hL2_pos.ne' hL3_pos.ne'] at h2
      change pL3 x - Real.log (pL3 x) ≤ Real.log u at h2
      have h3 : Real.log (pL3 x) ≤ 0.005 * pL3 x := ((div_lt_iff₀ hL3_pos).mp hlogL3).le
      linarith only [h2, h3]
    have hlogu_pos : 0 < Real.log u := by linarith only [hlogu_ge, hL3]
    have hlogu_ge4 : 4 ≤ Real.log u := by linarith only [hlogu_ge, hL3]
    have hlogu_ub : Real.log u ≤ 2 * pL3 x := by
      have hu_le_L2 : u ≤ 3.3 * pL2 x := by
        have h1 : pL2 x / pL3 x ≤ pL2 x := div_le_self hL2_pos.le (by linarith only [hL3])
        linarith only [hu_ub, h1]
      have h1 := Real.log_le_log hu_pos hu_le_L2
      rw [Real.log_mul (by norm_num) hL2_pos.ne'] at h1
      change Real.log u ≤ Real.log 3.3 + pL3 x at h1
      have hlog33 : Real.log 3.3 ≤ 3.3 := by
        have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3.3); linarith only [h]
      linarith only [h1, hlog33, hL3]
    have hloglogu_nn : 0 ≤ Real.log (Real.log u) := Real.log_nonneg (by linarith only [hlogu_ge4])
    have hloglogu_lt : Real.log (Real.log u) < Real.log u := by
      have h := Real.log_le_sub_one_of_pos hlogu_pos; linarith only [h]
    let lam : ℝ := Real.log u - Real.log (Real.log u)
    let η : ℝ := lam / Real.log (pY x : ℝ)
    have hlam_pos : 0 < lam := by dsimp only [lam]; linarith only [hloglogu_lt]
    have hlam_le : lam ≤ 2 * pL3 x := by dsimp only [lam]; linarith only [hlogu_ub, hloglogu_nn]
    have hη_pos : 0 < η := div_pos hlam_pos hlogY_pos
    have hlogY_ge3L2 : 3 * pL2 x ≤ Real.log (pY x : ℝ) := by
      have h4 := Real.log_le_log (pow_pos hL1_pos 3) hY_ge_L1cb
      rw [Real.log_pow] at h4; push_cast at h4; exact h4
    have hη_le : η ≤ 1 / 4 := by
      dsimp only [η]
      rw [div_le_iff₀ hlogY_pos]
      have hL3_le_L2 : pL3 x ≤ 0.001 * pL2 x := ((div_lt_iff₀ hL2_pos).mp hL32).le
      linarith only [hlam_le, hL3_le_L2, hlogY_ge3L2, hL2]
    have hsm := smooth_card_le_exp hK1 hY3 hη_pos hη_le
    -- Evaluate each term in the exponent of hsm.
    have hY_rpow : (pY x : ℝ) ^ η = u / Real.log u := by
      have hY_pos : (0 : ℝ) < (pY x : ℝ) := by exact_mod_cast (by omega : 0 < pY x)
      rw [Real.rpow_def_of_pos hY_pos]
      have hmul : Real.log (pY x : ℝ) * η = lam := mul_div_cancel₀ lam hlogY_pos.ne'
      rw [hmul]
      dsimp only [lam]
      rw [Real.exp_sub, Real.exp_log hu_pos, Real.exp_log hlogu_pos]
    have hlogY_ge2 : 2 ≤ Real.log (pY x : ℝ) := by linarith only [hlogY_ge3L2, hL2]
    have hη_term : η * (pY x : ℝ) ^ η * (Real.log (pY x : ℝ) + 2) ≤ 2 * u := by
      rw [hY_rpow]
      have h1 : η * (Real.log (pY x : ℝ) + 2) ≤ 2 * Real.log u := by
        dsimp only [η]
        have hEq : lam / Real.log (pY x : ℝ) * (Real.log (pY x : ℝ) + 2) =
            lam * (1 + 2 / Real.log (pY x : ℝ)) := by field_simp
        rw [hEq]
        have hdiv1 : 2 / Real.log (pY x : ℝ) ≤ 1 := (div_le_one hlogY_pos).mpr hlogY_ge2
        have hlam_le_u : lam ≤ Real.log u := by dsimp only [lam]; linarith only [hloglogu_nn]
        nlinarith only [hdiv1, hlam_le_u, hlam_pos]
      calc η * (u / Real.log u) * (Real.log (pY x : ℝ) + 2)
          = (η * (Real.log (pY x : ℝ) + 2)) * (u / Real.log u) := by ring
        _ ≤ (2 * Real.log u) * (u / Real.log u) := by gcongr
        _ = 2 * u := by field_simp
    have hloglogY : Real.log (Real.log (pY x : ℝ)) ≤ pL2 x := by
      have hY_le_x : (pY x : ℝ) ≤ (x : ℝ) := by
        have : pY x ≤ x := hY_lt_Z.le.trans hZ_lt_x.le
        exact_mod_cast this
      have h1 : Real.log (pY x : ℝ) ≤ pL1 x :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < pY x)) hY_le_x
      exact Real.log_le_log hlogY_pos h1
    have h1sub : (1 - η) * Real.log (pK x : ℝ) =
        Real.log (pK x : ℝ) - u * Real.log u + u * Real.log (Real.log u) := by
      dsimp only [η, lam, u]
      field_simp
      ring
    have hu_logu_ge : 3.10 * pL2 x ≤ u * Real.log u := by
      calc 3.10 * pL2 x
          ≤ (3.125 * 0.995) * pL2 x := by linarith only [hL2]
        _ = (3.125 * (pL2 x / pL3 x)) * (0.995 * pL3 x) := by
            have hL3_ne : pL3 x ≠ 0 := hL3_pos.ne'
            field_simp
        _ ≤ u * Real.log u := mul_le_mul hu_lb hlogu_ge (by positivity) (by positivity)
    have hrem_le : u * Real.log (Real.log u) + 2 * u + 8 ≤ 0.05 * pL2 x := by
      have hllu_le : Real.log (Real.log u) ≤ Real.log 2 + Real.log (pL3 x) := by
        have h1 := Real.log_le_log hlogu_pos hlogu_ub
        rwa [Real.log_mul two_ne_zero hL3_pos.ne'] at h1
      have hlog2 : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
      have hlogL3_le : Real.log (pL3 x) ≤ 0.005 * pL3 x := ((div_lt_iff₀ hL3_pos).mp hlogL3).le
      have hfac : Real.log (Real.log u) + 2 ≤ 0.01 * pL3 x := by
        linarith only [hllu_le, hlog2, hlogL3_le, hL3_1k]
      have h1 : u * (Real.log (Real.log u) + 2) ≤ 0.033 * pL2 x := by
        calc u * (Real.log (Real.log u) + 2)
            ≤ (3.3 * (pL2 x / pL3 x)) * (0.01 * pL3 x) :=
              mul_le_mul hu_ub hfac (by linarith only [hloglogu_nn]) (by positivity)
          _ = 0.033 * pL2 x := by
              have hL3_ne : pL3 x ≠ 0 := hL3_pos.ne'
              field_simp; ring
      linarith only [h1, hL2]
    have hexp_le : (1 - η) * Real.log (pK x : ℝ) + Real.log (Real.log (pY x : ℝ)) +
        η * (pY x : ℝ) ^ η * (Real.log (pY x : ℝ) + 2) + 8 ≤
        pL1 x - pL2 x - 0.05 * pL2 x := by
      linarith only [h1sub, hlogK_ub, hloglogY, hη_term, hu_logu_ge, hrem_le]
    have hSetA_le : (((Finset.Icc 1 (pK x)).filter (fun j ↦ ∀ p ∈ j.primeFactors, p ≤ pY x)).card : ℝ) ≤
        ((x : ℝ) / pL1 x) * Real.exp (-0.05 * pL2 x) := by
      calc (((Finset.Icc 1 (pK x)).filter (fun j ↦ ∀ p ∈ j.primeFactors, p ≤ pY x)).card : ℝ)
          ≤ Real.exp (pL1 x - pL2 x - 0.05 * pL2 x) :=
            hsm.trans (Real.exp_le_exp.mpr hexp_le)
        _ = Real.exp (pL1 x - pL2 x) * Real.exp (-0.05 * pL2 x) := by
            rw [← Real.exp_add]; congr 1; ring
        _ = ((x : ℝ) / pL1 x) * Real.exp (-0.05 * pL2 x) := by
            have hE1 : Real.exp (pL1 x) = (x : ℝ) := Real.exp_log (by linarith only [hxR])
            have hE2 : Real.exp (pL2 x) = pL1 x := Real.exp_log hL1_pos
            rw [Real.exp_sub, hE1, hE2]
    have hexp_tiny : C0 * Real.exp (-0.05 * pL2 x) ≤ 0.10 := by
      have h1 : 6 - 0.05 * pL2 x ≤ -144 := by linarith only [hL2]
      have h2 : C0 * Real.exp (-0.05 * pL2 x) = 1600 * Real.exp (6 - 0.05 * pL2 x) := by
        dsimp only [C0]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      rw [h2]
      have h3 : (16000 : ℝ) ≤ Real.exp 144 := by
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
        calc (16000 : ℝ) ≤ (2 : ℝ) ^ (14 : ℕ) := by norm_num
          _ ≤ (Real.exp 1) ^ (14 : ℕ) := pow_le_pow_left₀ (by norm_num) h2e 14
          _ = Real.exp 14 := by rw [← Real.exp_nat_mul]; norm_num
          _ ≤ Real.exp 144 := Real.exp_le_exp.mpr (by norm_num)
      have h4 : Real.exp (6 - 0.05 * pL2 x) ≤ (Real.exp 144)⁻¹ := by
        rw [← Real.exp_neg]
        exact Real.exp_le_exp.mpr h1
      calc 1600 * Real.exp (6 - 0.05 * pL2 x)
          ≤ 1600 * (Real.exp 144)⁻¹ := by gcongr
        _ ≤ 1600 * (16000 : ℝ)⁻¹ := by gcongr
        _ = 0.10 := by norm_num
    calc C0 * (pL1 x / (x : ℝ)) *
          (((Finset.Icc 1 (pK x)).filter (fun j ↦ ∀ p ∈ j.primeFactors, p ≤ pY x)).card : ℝ)
        ≤ C0 * (pL1 x / (x : ℝ)) * (((x : ℝ) / pL1 x) * Real.exp (-0.05 * pL2 x)) := by gcongr
      _ = C0 * Real.exp (-0.05 * pL2 x) := by
          have hx_ne : (x : ℝ) ≠ 0 := by linarith only [hxR]
          have hL1_ne : pL1 x ≠ 0 := hL1_pos.ne'
          field_simp
      _ ≤ 0.10 := hexp_tiny
  -- Term 3: C0 * (L1 / x) * (|SetB| / W1) ≤ 0.10.
  have hT3 : C0 * (pL1 x / (x : ℝ)) *
      ((((Finset.Icc 1 (pK x)).filter (fun j ↦ ∃ q ∈ j.primeFactors, pZ x < q)).card : ℝ) /
        (pW1 x : ℝ)) ≤ 0.10 := by
    have hK_tight2 : (pK x : ℝ) ≤ (x : ℝ) * pL1 x / (pL2 x) ^ 2 := by
      have hL3_le_L2 : pL3 x ≤ pL2 x := by
        have h := Real.log_le_sub_one_of_pos hL2_pos
        change pL3 x ≤ pL2 x - 1 at h
        linarith only [h]
      have hth_nn : 0 ≤ Chebyshev.theta (x : ℝ) := Chebyshev.theta_nonneg _
      calc (pK x : ℝ)
          ≤ 0.131 * Chebyshev.theta (x : ℝ) * pL1 x * pL3 x / (pL2 x) ^ 3 := hK_ub_tight
        _ ≤ 0.131 * (1.39 * (x : ℝ)) * pL1 x * pL2 x / (pL2 x) ^ 3 := by gcongr
        _ = (0.131 * 1.39) * ((x : ℝ) * pL1 x / (pL2 x) ^ 2) := by
            have hL2_ne : pL2 x ≠ 0 := hL2_pos.ne'
            field_simp
        _ ≤ 1 * ((x : ℝ) * pL1 x / (pL2 x) ^ 2) := by
            have hnn : 0 ≤ (x : ℝ) * pL1 x / (pL2 x) ^ 2 := by positivity
            nlinarith only [hnn]
        _ = (x : ℝ) * pL1 x / (pL2 x) ^ 2 := one_mul _
    have hB_ub : (((Finset.Icc 1 (pK x)).filter (fun j ↦ ∃ q ∈ j.primeFactors, pZ x < q)).card : ℝ) ≤
        1.43 * (x : ℝ) / pL2 x := by
      calc (((Finset.Icc 1 (pK x)).filter (fun j ↦ ∃ q ∈ j.primeFactors, pZ x < q)).card : ℝ)
          ≤ 1.43 * (pK x : ℝ) * pL2 x / pL1 x := hB23.1
        _ ≤ 1.43 * ((x : ℝ) * pL1 x / (pL2 x) ^ 2) * pL2 x / pL1 x := by gcongr
        _ = 1.43 * (x : ℝ) / pL2 x := by
            have hL1_ne : pL1 x ≠ 0 := hL1_pos.ne'
            have hL2_ne : pL2 x ≠ 0 := hL2_pos.ne'
            field_simp
    have hdiv : (((Finset.Icc 1 (pK x)).filter (fun j ↦ ∃ q ∈ j.primeFactors, pZ x < q)).card : ℝ) /
        (pW1 x : ℝ) ≤ 2.86 * (x : ℝ) / (pL1 x * (pL2 x) ^ 2) := by
      calc (((Finset.Icc 1 (pK x)).filter (fun j ↦ ∃ q ∈ j.primeFactors, pZ x < q)).card : ℝ) /
            (pW1 x : ℝ)
          ≤ (1.43 * (x : ℝ) / pL2 x) / (0.5 * pL1 x * pL2 x) :=
            div_le_div₀ (by positivity) hB_ub (by positivity) hW1_lb
        _ = 2.86 * (x : ℝ) / (pL1 x * (pL2 x) ^ 2) := by
            have hL1_ne : pL1 x ≠ 0 := hL1_pos.ne'
            have hL2_ne : pL2 x ≠ 0 := hL2_pos.ne'
            field_simp; ring
    calc C0 * (pL1 x / (x : ℝ)) *
          ((((Finset.Icc 1 (pK x)).filter (fun j ↦ ∃ q ∈ j.primeFactors, pZ x < q)).card : ℝ) /
            (pW1 x : ℝ))
        ≤ C0 * (pL1 x / (x : ℝ)) * (2.86 * (x : ℝ) / (pL1 x * (pL2 x) ^ 2)) := by gcongr
      _ = (2.86 * C0) / (pL2 x) ^ 2 := by
          have hx_ne : (x : ℝ) ≠ 0 := by linarith only [hxR]
          have hL1_ne : pL1 x ≠ 0 := hL1_pos.ne'
          have hL2_ne : pL2 x ≠ 0 := hL2_pos.ne'
          field_simp
      _ ≤ 0.10 := by
          rw [div_le_iff₀ (pow_pos hL2_pos 2)]
          nlinarith only [hL2, hL2_big, hC0_pos]
  -- Term 4: C0 * (L1 / x) * (|P3| / Z) ≤ 0.10.
  have hT4 : C0 * (pL1 x / (x : ℝ)) *
      (((Nat.primesLE x \ Nat.primesLE (pZ x)).card : ℝ) / (pZ x : ℝ)) ≤ 0.10 := by
    have hP3_ub : ((Nat.primesLE x \ Nat.primesLE (pZ x)).card : ℝ) ≤ (x : ℝ) := by
      have hsub : Nat.primesLE x \ Nat.primesLE (pZ x) ⊆ Finset.Icc 1 x := fun p hp ↦
        have hm := (Finset.mem_sdiff.mp hp).1
        Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hm).one_le, Nat.le_of_mem_primesLE hm⟩
      have hnat : (Nat.primesLE x \ Nat.primesLE (pZ x)).card ≤ (Finset.Icc 1 x).card :=
        Finset.card_le_card hsub
      simpa only [Nat.card_Icc, Nat.add_sub_cancel] using
        (show ((Nat.primesLE x \ Nat.primesLE (pZ x)).card : ℝ) ≤ ((Finset.Icc 1 x).card : ℝ) by
          exact_mod_cast hnat)
    have hdiv : ((Nat.primesLE x \ Nat.primesLE (pZ x)).card : ℝ) / (pZ x : ℝ) ≤ 200 := by
      calc ((Nat.primesLE x \ Nat.primesLE (pZ x)).card : ℝ) / (pZ x : ℝ)
          ≤ (x : ℝ) / ((x : ℝ) / 200) := div_le_div₀ (by positivity) hP3_ub (by positivity) hZ_lb
        _ = 200 := by
            have hx_ne : (x : ℝ) ≠ 0 := by linarith
            field_simp
    calc C0 * (pL1 x / (x : ℝ)) *
          (((Nat.primesLE x \ Nat.primesLE (pZ x)).card : ℝ) / (pZ x : ℝ))
        ≤ C0 * (pL1 x / (x : ℝ)) * 200 := by gcongr
      _ = (200 * C0) * (pL1 x / (x : ℝ)) := by ring
      _ ≤ (200 * C0) * (0.10 / (200 * C0)) := by gcongr
      _ = 0.10 := by field_simp
  have hdist : 1600 * Real.exp 6 * (pL1 x / (x : ℝ)) *
        ((pK x : ℝ) / (pY x : ℝ) +
          (((Finset.Icc 1 (pK x)).filter (fun j ↦ ∀ p ∈ j.primeFactors, p ≤ pY x)).card : ℝ) +
          (((Finset.Icc 1 (pK x)).filter (fun j ↦ ∃ q ∈ j.primeFactors, pZ x < q)).card : ℝ) / (pW1 x : ℝ) +
          ((Nat.primesLE x \ Nat.primesLE (pZ x)).card : ℝ) / (pZ x : ℝ)) =
      C0 * (pL1 x / (x : ℝ)) * ((pK x : ℝ) / (pY x : ℝ)) +
      C0 * (pL1 x / (x : ℝ)) *
        (((Finset.Icc 1 (pK x)).filter (fun j ↦ ∀ p ∈ j.primeFactors, p ≤ pY x)).card : ℝ) +
      C0 * (pL1 x / (x : ℝ)) *
        ((((Finset.Icc 1 (pK x)).filter (fun j ↦ ∃ q ∈ j.primeFactors, pZ x < q)).card : ℝ) /
          (pW1 x : ℝ)) +
      C0 * (pL1 x / (x : ℝ)) *
        (((Nat.primesLE x \ Nat.primesLE (pZ x)).card : ℝ) / (pZ x : ℝ)) := by
    dsimp only [C0]; ring
  rw [hdist]
  linarith only [hT1, hT2, hT3, hT4]

/-- Eventually, for every `n ∈ [pT x * primorial x, 3 * pT x * primorial x)`, the Rankin
bound function is at most `pK x`. -/
private lemma eventually_rankin_le_pK :
    ∀ᶠ x : ℕ in atTop, ∀ n : ℕ,
      pT x * primorial x ≤ n → n < 3 * pT x * primorial x →
      Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) *
          Real.log (Real.log (Real.log (Real.log (n : ℝ)))) /
            (9 * Real.log (Real.log (Real.log (n : ℝ))) ^ 3) ≤ (pK x : ℝ) := by
  filter_upwards [eventually_param_estimates] with x hP n hn_ge hn_lt
  rcases hP with ⟨hx100k, hL1, hL2, hL3, hth_lb, hth_ub, hT_lb, hT_ub, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  have hxR : (100000 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx100k
  have hL1_pos : 0 < pL1 x := by linarith only [hL1]
  have hL2_pos : 0 < pL2 x := by linarith only [hL2]
  have hL3_pos : 0 < pL3 x := by linarith only [hL3]
  have hM_eq : (primorial x : ℝ) = Real.exp (Chebyshev.theta (x : ℝ)) := by
    have h := Chebyshev.theta_eq_log_primorial (x : ℝ)
    rw [Nat.floor_natCast] at h
    rw [h, Real.exp_log (by exact_mod_cast primorial_pos x)]
  -- Bounds on log n: 0.69 * x ≤ log n ≤ 1.08 * θ(x) ≤ 1.51 * x.
  have hlogn_lb : 0.69 * (x : ℝ) ≤ Real.log (n : ℝ) := by
    have hT1 : (1 : ℝ) ≤ (pT x : ℝ) := by
      have : (2 : ℝ) ≤ Real.exp ((x : ℝ) / 20) := by
        have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
        exact h1.trans (Real.exp_le_exp.mpr (by linarith only [hxR]))
      linarith only [this, hT_lb]
    have h1 : Real.exp (0.69 * (x : ℝ)) ≤ (n : ℝ) := by
      have hn_geR : (pT x : ℝ) * (primorial x : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
      have hM_lb : Real.exp (0.69 * (x : ℝ)) ≤ (primorial x : ℝ) := by
        rw [hM_eq]; exact Real.exp_le_exp.mpr hth_lb
      calc Real.exp (0.69 * (x : ℝ)) = 1 * Real.exp (0.69 * (x : ℝ)) := (one_mul _).symm
        _ ≤ (pT x : ℝ) * (primorial x : ℝ) :=
            mul_le_mul hT1 hM_lb (Real.exp_pos _).le (by linarith only [hT1])
        _ ≤ (n : ℝ) := hn_geR
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hlogn_ub_th : Real.log (n : ℝ) ≤ 1.08 * Chebyshev.theta (x : ℝ) := by
    have hn_ltR : (n : ℝ) ≤ 3 * (pT x : ℝ) * (primorial x : ℝ) := by
      have : n ≤ 3 * pT x * primorial x := hn_lt.le
      exact_mod_cast this
    have h1 : (n : ℝ) ≤ 3 * Real.exp ((x : ℝ) / 20) * Real.exp (Chebyshev.theta (x : ℝ)) := by
      rw [← hM_eq]
      have hM_nn : (0 : ℝ) ≤ (primorial x : ℝ) := by positivity
      have h2 : 3 * (pT x : ℝ) ≤ 3 * Real.exp ((x : ℝ) / 20) := by linarith only [hT_ub]
      exact hn_ltR.trans (mul_le_mul_of_nonneg_right h2 hM_nn)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have hM_pos : 0 < primorial x := primorial_pos x
      have hT_pos : 1 ≤ pT x := by
        have : (1 : ℝ) ≤ (pT x : ℝ) := by
          have : (2 : ℝ) ≤ Real.exp ((x : ℝ) / 20) := by
            have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
            exact h2.trans (Real.exp_le_exp.mpr (by linarith only [hxR]))
          linarith only [this, hT_lb]
        exact_mod_cast this
      exact_mod_cast (Nat.mul_pos hT_pos hM_pos).trans_le hn_ge
    have h2 := Real.log_le_log hn_pos h1
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (by norm_num) (Real.exp_pos _).ne',
      Real.log_exp, Real.log_exp] at h2
    have hlog3 : Real.log 3 ≤ 3 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3); linarith only [this]
    -- x / 20 ≤ 0.05 / 0.69 * θ(x) ≤ 0.073 * θ(x), and log 3 ≤ 3 ≤ 0.001 * θ(x).
    linarith only [h2, hlog3, hth_lb, hxR]
  have hlogn_ub_x : Real.log (n : ℝ) ≤ 1.51 * (x : ℝ) := by
    linarith only [hlogn_ub_th, hth_ub]
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn_lb, hxR]
  -- Iterated log bounds for n.
  have hL1n_lb : 0.99 * pL1 x ≤ Real.log (Real.log (n : ℝ)) := by
    have h1 := Real.log_le_log (by linarith only [hxR]) hlogn_lb
    rw [Real.log_mul (by norm_num) (by linarith only [hxR])] at h1
    have hlog069 : -1 ≤ Real.log (0.69 : ℝ) := by
      have h2 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 0.69)
      linarith only [h2]
    change Real.log 0.69 + pL1 x ≤ Real.log (Real.log (n : ℝ)) at h1
    linarith only [h1, hlog069, hL1]
  have hL1n_ub : Real.log (Real.log (n : ℝ)) ≤ 1.01 * pL1 x := by
    have h1 := Real.log_le_log hlogn_pos hlogn_ub_x
    rw [Real.log_mul (by norm_num) (by linarith only [hxR])] at h1
    have hlog151 : Real.log (1.51 : ℝ) ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1.51); linarith only [this]
    change Real.log (Real.log (n : ℝ)) ≤ Real.log 1.51 + pL1 x at h1
    linarith only [h1, hlog151, hL1]
  have hL1n_pos : 0 < Real.log (Real.log (n : ℝ)) := by linarith only [hL1n_lb, hL1]
  have hL2n_lb : 0.99 * pL2 x ≤ Real.log (Real.log (Real.log (n : ℝ))) := by
    have h1 := Real.log_le_log (by positivity) hL1n_lb
    rw [Real.log_mul (by norm_num) hL1_pos.ne'] at h1
    have hlog099 : -1 ≤ Real.log (0.99 : ℝ) := by
      have h2 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 0.99)
      linarith only [h2]
    change Real.log 0.99 + pL2 x ≤ Real.log (Real.log (Real.log (n : ℝ))) at h1
    linarith only [h1, hlog099, hL2]
  have hL2n_ub : Real.log (Real.log (Real.log (n : ℝ))) ≤ 1.01 * pL2 x := by
    have h1 := Real.log_le_log hL1n_pos hL1n_ub
    rw [Real.log_mul (by norm_num) hL1_pos.ne'] at h1
    have hlog101 : Real.log (1.01 : ℝ) ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1.01); linarith only [this]
    change Real.log (Real.log (Real.log (n : ℝ))) ≤ Real.log 1.01 + pL2 x at h1
    linarith only [h1, hlog101, hL2]
  have hL2n_pos : 0 < Real.log (Real.log (Real.log (n : ℝ))) := by linarith only [hL2n_lb, hL2]
  have hL3n_ub : Real.log (Real.log (Real.log (Real.log (n : ℝ)))) ≤ 1.01 * pL3 x := by
    have h1 := Real.log_le_log hL2n_pos hL2n_ub
    rw [Real.log_mul (by norm_num) hL2_pos.ne'] at h1
    have hlog101 : Real.log (1.01 : ℝ) ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1.01); linarith only [this]
    change Real.log (Real.log (Real.log (Real.log (n : ℝ)))) ≤ Real.log 1.01 + pL3 x at h1
    linarith only [h1, hlog101, hL3]
  -- Combine into rankinFn n ≤ 0.13 * θ(x) * L1 * L3 / L2^3 ≤ pK x.
  have hnum_le : Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) *
      Real.log (Real.log (Real.log (Real.log (n : ℝ)))) ≤
      (1.08 * Chebyshev.theta (x : ℝ)) * (1.01 * pL1 x) * (1.01 * pL3 x) := by
    have hL3n_nn : 0 ≤ Real.log (Real.log (Real.log (Real.log (n : ℝ)))) :=
      Real.log_nonneg (by linarith only [hL2n_lb, hL2])
    have hmul1 : Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ≤
        (1.08 * Chebyshev.theta (x : ℝ)) * (1.01 * pL1 x) :=
      mul_le_mul hlogn_ub_th hL1n_ub hL1n_pos.le (by positivity)
    exact mul_le_mul hmul1 hL3n_ub hL3n_nn (by positivity)
  have hden_ge : 9 * (0.99 * pL2 x) ^ 3 ≤ 9 * Real.log (Real.log (Real.log (n : ℝ))) ^ 3 := by
    gcongr
  have hK_ge_K0 : 0.13 * Chebyshev.theta (x : ℝ) * pL1 x * pL3 x / (pL2 x) ^ 3 ≤ (pK x : ℝ) := by
    have h1 := Nat.lt_floor_add_one (0.13 * Chebyshev.theta (x : ℝ) * pL1 x * pL3 x / (pL2 x) ^ 3)
    have hK_eq : (pK x : ℝ) =
        (⌊0.13 * Chebyshev.theta (x : ℝ) * pL1 x * pL3 x / (pL2 x) ^ 3⌋₊ : ℝ) + 1 := by
      simp [pK]
    linarith only [h1, hK_eq]
  calc Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) *
        Real.log (Real.log (Real.log (Real.log (n : ℝ)))) /
          (9 * Real.log (Real.log (Real.log (n : ℝ))) ^ 3)
      ≤ ((1.08 * Chebyshev.theta (x : ℝ)) * (1.01 * pL1 x) * (1.01 * pL3 x)) /
          (9 * (0.99 * pL2 x) ^ 3) :=
        div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
    _ = (1.08 * 1.01 * 1.01 / (9 * 0.99 ^ 3)) *
          (Chebyshev.theta (x : ℝ) * pL1 x * pL3 x / (pL2 x) ^ 3) := by ring
    _ ≤ 0.13 * (Chebyshev.theta (x : ℝ) * pL1 x * pL3 x / (pL2 x) ^ 3) := by
        have hnn : 0 ≤ Chebyshev.theta (x : ℝ) * pL1 x * pL3 x / (pL2 x) ^ 3 := by positivity
        exact mul_le_mul_of_nonneg_right (by norm_num) hnn
    _ = 0.13 * Chebyshev.theta (x : ℝ) * pL1 x * pL3 x / (pL2 x) ^ 3 := by ring
    _ ≤ (pK x : ℝ) := hK_ge_K0

/-! ### Section 8: Main Theorems (EGIP 1996, Corollary 2) -/

/--
Erdős, Graham, Ivić and Pomerance proved [EGIP96, Corollary 2] that for infinitely many $n$,
$$K(n) > \frac{\log n \cdot \log\log n \cdot \log\log\log\log n}{9(\log\log\log n)^3},$$
with $K(n)$ as in the module docstring. Equivalently,
$F(f,n) < 2$ for infinitely many $n$, where $f(n)$ is the right-hand side.
-/
theorem erdos_420.variants.rankin_frequently_lt_two :
    ∃ᶠ n : ℕ in atTop, F (fun m ↦ Real.log m * Real.log (Real.log m) *
      Real.log (Real.log (Real.log (Real.log m))) /
        (9 * Real.log (Real.log (Real.log m)) ^ 3)) n < 2 := by
  rw [Filter.frequently_atTop]
  intro N
  have hall : ∀ᶠ x : ℕ in atTop,
      N ≤ pT x * primorial x ∧
      (2 ≤ x ∧ 1 ≤ pK x ∧ 1 ≤ pT x ∧ 2 ≤ pD x ∧
        1 ≤ pW1 x ∧ pW1 x < pY x ∧ pY x < pZ x ∧ pZ x < x ∧
        pK x ≤ pT x * primorial x ∧
        (x : ℝ) ≤ Real.sqrt (2 * ((pT x * primorial x : ℕ) : ℝ)) ∧
        10 * pK x ≤ pT x ∧
        (x : ℝ) / 100 ≤ Real.log ((pD x : ℝ) + 1) ∧
        (pD x : ℝ) + (pD x : ℝ) ^ 2 ≤
          ((pT x : ℝ) / (10 * (pK x : ℝ))) / Real.log ((pD x : ℝ) + 1) ∧
        (((Finset.Icc 1 (pK x)).filter (fun j ↦ ∃ q ∈ j.primeFactors, pZ x < q)).card : ℝ) *
            ∏ p ∈ Nat.primesLE (pY x) \ Nat.primesLE (pW1 x), (1 - (1 : ℝ) / (p : ℝ)) ≤
          ((Nat.primesLE x \ Nat.primesLE (pZ x)).card : ℝ) ∧
        (pK x : ℝ) * (2 * Real.sqrt 2 * Real.log (6 * ((pT x * primorial x : ℕ) : ℝ)) /
          Real.sqrt ((pT x * primorial x : ℕ) : ℝ)) ≤ 0.05 ∧
        1600 * Real.exp 6 * (Real.log (x : ℝ) / (x : ℝ)) *
          ((pK x : ℝ) / (pY x : ℝ) +
            (((Finset.Icc 1 (pK x)).filter (fun j ↦ ∀ p ∈ j.primeFactors, p ≤ pY x)).card : ℝ) +
            (((Finset.Icc 1 (pK x)).filter (fun j ↦ ∃ q ∈ j.primeFactors, pZ x < q)).card : ℝ) / (pW1 x : ℝ) +
            ((Nat.primesLE x \ Nat.primesLE (pZ x)).card : ℝ) / (pZ x : ℝ)) ≤ 0.40) ∧
      (∀ n : ℕ, pT x * primorial x ≤ n → n < 3 * pT x * primorial x →
        Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) *
          Real.log (Real.log (Real.log (Real.log (n : ℝ)))) /
            (9 * Real.log (Real.log (Real.log (n : ℝ))) ^ 3) ≤ (pK x : ℝ)) := by
    filter_upwards [eventually_ge_atTop N, eventually_param_estimates, eventually_TDK_hypotheses,
      eventually_stage23_and_setB, eventually_main_small, eventually_rankin_le_pK] with
      x hxN hP hTDK hB23 hMain hRankin
    rcases hP with ⟨hx100k, _, _, _, _, _, _, _, hD_ge2, _, hlogD, _, _, _, hW1_ge3, _, _, _, _,
      _, _, _, hW1_lt_Y, hY_lt_Z, hZ_lt_x, hK_ge_x, _, _⟩
    rcases hTDK with ⟨hKM, hxsqrt, h10KT, hD_small, hsmall⟩
    have hK1 : 1 ≤ pK x := Nat.succ_le_succ (Nat.zero_le _)
    have hT1 : 1 ≤ pT x := by omega
    have hN_le_TM : N ≤ pT x * primorial x := by
      have hx_le_K : x ≤ pK x := by exact_mod_cast hK_ge_x
      exact hxN.trans (hx_le_K.trans hKM)
    exact ⟨hN_le_TM, ⟨by omega, hK1, hT1, hD_ge2, by omega, hW1_lt_Y, hY_lt_Z, hZ_lt_x,
      hKM, hxsqrt, h10KT, hlogD, hD_small, hB23.2, hsmall, hMain⟩, hRankin⟩
  obtain ⟨x, hx⟩ := hall.exists
  rcases hx with ⟨hN_le, ⟨hx2, hK1, hT1, hD2, hW1, hWy, hyz, hzx, hKn, hxsqrt, h10KT,
    hlogD, hD_small, hcard, hsmall, hmain⟩, hRankin⟩
  obtain ⟨n, hn_ge, hn_lt, hratio⟩ :=
    exists_n_factorial_ratio_lt_two hx2 hK1 hT1 hD2 hW1 hWy hyz hzx hKn hxsqrt h10KT
      hlogD hD_small hcard hsmall hmain
  refine ⟨n, hN_le.trans hn_ge, ?_⟩
  have hfl : ⌊Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) *
      Real.log (Real.log (Real.log (Real.log (n : ℝ)))) /
        (9 * Real.log (Real.log (Real.log (n : ℝ))) ^ 3)⌋₊ ≤ pK x :=
    Nat.floor_le_of_le (hRankin n hn_ge hn_lt)
  exact (F_le_factorial_ratio hfl).trans_lt hratio

/--
Erdős, Graham, Ivić and Pomerance proved [EGIP96, Corollary 2] that $K(n)/\log n$ is unbounded,
with $K(n)$ as in the module docstring. Equivalently, for every $c > 0$ we have
$F(c\log n, n) < 2$ for infinitely many $n$. In particular
$\liminf F(c\log n, n) \leq 2$.
-/
theorem erdos_420.variants.log_frequently_lt_two :
    ∀ c > (0 : ℝ), ∃ᶠ n : ℕ in atTop, F (fun m ↦ c * Real.log m) n < 2 := by
  intro c _hc
  have hev : ∀ᶠ m : ℕ in atTop,
      c * Real.log (m : ℝ) ≤
        Real.log (m : ℝ) * Real.log (Real.log (m : ℝ)) *
          Real.log (Real.log (Real.log (Real.log (m : ℝ)))) /
            (9 * Real.log (Real.log (Real.log (m : ℝ))) ^ 3) := by
    have hexp3 : Tendsto (fun t : ℝ ↦ Real.exp t / t ^ (3 : ℕ)) atTop atTop := by
      simpa [Real.rpow_natCast] using tendsto_exp_div_rpow_atTop ((3 : ℕ) : ℝ)
    have hcomp : Tendsto (fun m : ℕ ↦
        Real.exp (Real.log (Real.log (Real.log (m : ℝ)))) /
          Real.log (Real.log (Real.log (m : ℝ))) ^ (3 : ℕ)) atTop atTop :=
      hexp3.comp tendsto_log_log_log_nat_atTop
    have hL4_top : Tendsto (fun m : ℕ ↦ Real.log (Real.log (Real.log (Real.log (m : ℝ)))))
        atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_log_log_log_nat_atTop
    filter_upwards [tendsto_log_nat_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
      tendsto_log_log_nat_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
      tendsto_log_log_log_nat_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
      hL4_top.eventually (eventually_ge_atTop (1 : ℝ)),
      hcomp.eventually (eventually_ge_atTop (9 * c))] with m hL1 hL2 hL3 hL4 hratio
    have hexp_eq : Real.exp (Real.log (Real.log (Real.log (m : ℝ)))) =
        Real.log (Real.log (m : ℝ)) :=
      Real.exp_log (by linarith)
    rw [hexp_eq] at hratio
    have hden_pos : 0 < 9 * Real.log (Real.log (Real.log (m : ℝ))) ^ 3 := by positivity
    have h1 : 9 * c * Real.log (Real.log (Real.log (m : ℝ))) ^ 3 ≤ Real.log (Real.log (m : ℝ)) := by
      exact (le_div_iff₀ (by positivity)).mp hratio
    have h2 : c * Real.log (m : ℝ) * (9 * Real.log (Real.log (Real.log (m : ℝ))) ^ 3) ≤
        Real.log (m : ℝ) * Real.log (Real.log (m : ℝ)) *
          Real.log (Real.log (Real.log (Real.log (m : ℝ)))) := by
      have h3 : c * Real.log (m : ℝ) * (9 * Real.log (Real.log (Real.log (m : ℝ))) ^ 3) =
          Real.log (m : ℝ) * (9 * c * Real.log (Real.log (Real.log (m : ℝ))) ^ 3) := by ring
      rw [h3]
      calc Real.log (m : ℝ) * (9 * c * Real.log (Real.log (Real.log (m : ℝ))) ^ 3)
          ≤ Real.log (m : ℝ) * Real.log (Real.log (m : ℝ)) := by gcongr
        _ = Real.log (m : ℝ) * Real.log (Real.log (m : ℝ)) * 1 := (mul_one _).symm
        _ ≤ Real.log (m : ℝ) * Real.log (Real.log (m : ℝ)) *
              Real.log (Real.log (Real.log (Real.log (m : ℝ)))) := by gcongr
    exact (le_div_iff₀ hden_pos).mpr h2
  exact (erdos_420.variants.rankin_frequently_lt_two.and_eventually hev).mono
    fun n ⟨hlt, hle⟩ ↦ (F_mono_of_le hle).trans_lt hlt

end Erdos420
