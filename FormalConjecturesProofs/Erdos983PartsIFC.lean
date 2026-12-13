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

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Erdős Problem 983 — Part (i)

Disproof of the Erdős–Straus conjecture [Er70b] via Pomerance's prime-convexity theorem
[Po79, Corollary after Theorem 2.2] and the path construction of Liam Price (2026).

*References:*
- [Er70b] Erdős, P., *Some applications of graph theory to number theory*, 1970, pp. 136–145.
- [Po79] Pomerance, C., *The prime number graph*, Math. Comp. 33 (1979), 399–408.
-/

@[expose] public section

open Filter

namespace Erdos983

/-- `numSmooth A S` is the number of elements of `A` all of whose prime factors lie in `S`.
The element `1` has no prime factors, so it is counted for every `S`. -/
def numSmooth (A S : Finset ℕ) : ℕ :=
  (A.filter fun a => ∀ p ∈ a.primeFactors, p ∈ S).card

/-- $f(k,n)$ is the least $r$ such that every $A\subseteq\{1,\ldots,n\}$ with $|A|=k$ has a set
$S$ of $r$ primes with more than $r$ elements of $A$ divisible only by primes from $S$. -/
noncomputable def f (k n : ℕ) : ℕ :=
  sInf {r : ℕ | ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 n → A.card = k →
    ∃ S : Finset ℕ, S.card = r ∧ (∀ p ∈ S, p.Prime) ∧ r < numSmooth A S}

private noncomputable def pSeq (k : ℕ) : ℕ := Nat.nth Nat.Prime k

private lemma pSeq_prime (k : ℕ) : (pSeq k).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k

private lemma pSeq_strictMono : StrictMono pSeq :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

private lemma pSeq_ge_two (k : ℕ) : 2 ≤ pSeq k := (pSeq_prime k).two_le

private lemma pSeq_zero : pSeq 0 = 2 := Nat.nth_prime_zero_eq_two

private lemma primeCounting_pSeq (k : ℕ) : Nat.primeCounting (pSeq k) = k + 1 := by
  have hp := pSeq_prime k
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_succ]
  unfold pSeq at hp ⊢
  rw [Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime]
  simp [hp]

private lemma primeCounting_pSeq_pred (k : ℕ) : Nat.primeCounting (pSeq k - 1) = k := by
  have hpos : 1 ≤ pSeq k := by have := pSeq_ge_two k; omega
  rw [Nat.primeCounting, Nat.primeCounting', Nat.sub_add_cancel hpos]
  unfold pSeq
  exact Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime k

/-- Elementary upper bound `(log p_k)^2 ≤ (12 / log 2) * k` for `k ≥ 4`, from Chebyshev's
`p_k * log 2 - log (p_k + 1) ≤ ψ(p_k) ≤ π(p_k) * log p_k` and `(log x)^3 / 6 ≤ x`. -/
private lemma log_pSeq_sq_le (k : ℕ) (hk : 4 ≤ k) :
    (Real.log (pSeq k : ℝ)) ^ 2 ≤ (12 / Real.log 2) * (k : ℝ) := by
  have hpk_ge7 : 7 ≤ pSeq k := by
    have h4 : 7 ≤ pSeq 3 := by
      have h0 : pSeq 0 = 2 := pSeq_zero
      have h1 : pSeq 0 < pSeq 1 := pSeq_strictMono (by omega)
      have h2 : pSeq 1 < pSeq 2 := pSeq_strictMono (by omega)
      have h3 : pSeq 2 < pSeq 3 := pSeq_strictMono (by omega)
      have hp2 := pSeq_prime 2
      have hp3 := pSeq_prime 3
      have hne4 : pSeq 2 ≠ 4 := fun h => by rw [h] at hp2; exact absurd hp2 (by decide)
      have hne6 : pSeq 3 ≠ 6 := fun h => by rw [h] at hp3; exact absurd hp3 (by decide)
      omega
    exact le_trans h4 (pSeq_strictMono.monotone (by omega))
  have hpk_pos : (0 : ℝ) < (pSeq k : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (pSeq k : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < pSeq k))
  have hcheb1 : (pSeq k : ℝ) * Real.log 2 - Real.log ((pSeq k : ℝ) + 1) ≤
      Chebyshev.psi (pSeq k : ℝ) :=
    Chebyshev.psi_ge (pSeq k)
  have hlog_add1 : Real.log ((pSeq k : ℝ) + 1) ≤ 2 * Real.log (pSeq k : ℝ) := by
    have hle_sq : (pSeq k : ℝ) + 1 ≤ (pSeq k : ℝ) ^ 2 := by
      have hpR : (7 : ℝ) ≤ (pSeq k : ℝ) := by exact_mod_cast hpk_ge7
      nlinarith
    calc Real.log ((pSeq k : ℝ) + 1)
        ≤ Real.log ((pSeq k : ℝ) ^ 2) := Real.log_le_log (by positivity) hle_sq
      _ = 2 * Real.log (pSeq k : ℝ) := by rw [Real.log_pow]; norm_num
  have hcheb2 : Chebyshev.psi (pSeq k : ℝ) ≤
      (Nat.primeCounting (pSeq k) : ℝ) * Real.log (pSeq k : ℝ) :=
    Chebyshev.psi_le_primeCounting_mul_log (pSeq k)
  rw [primeCounting_pSeq] at hcheb2
  have hk_add3 : ((k + 1 : ℕ) : ℝ) + 2 ≤ 2 * (k : ℝ) := by
    have hkR : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    push_cast; linarith
  have hcheb : (pSeq k : ℝ) * Real.log 2 ≤ (2 * (k : ℝ)) * Real.log (pSeq k : ℝ) := by
    have h1 : (pSeq k : ℝ) * Real.log 2 ≤ (((k + 1 : ℕ) : ℝ) + 2) * Real.log (pSeq k : ℝ) := by
      linarith
    have h2 : (((k + 1 : ℕ) : ℝ) + 2) * Real.log (pSeq k : ℝ) ≤
        (2 * (k : ℝ)) * Real.log (pSeq k : ℝ) :=
      mul_le_mul_of_nonneg_right hk_add3 hlog_pos.le
    exact le_trans h1 h2
  have hexp : (Real.log (pSeq k : ℝ)) ^ 3 / (Nat.factorial 3 : ℝ) ≤
      Real.exp (Real.log (pSeq k : ℝ)) :=
    Real.pow_div_factorial_le_exp (Real.log (pSeq k : ℝ)) hlog_pos.le 3
  rw [Real.exp_log hpk_pos] at hexp
  have hcube : (Real.log (pSeq k : ℝ)) ^ 3 ≤ 6 * (pSeq k : ℝ) := by
    have hfac : (Nat.factorial 3 : ℝ) = 6 := by norm_num
    rw [hfac] at hexp
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmul : (Real.log (pSeq k : ℝ)) ^ 3 * Real.log 2 ≤
      12 * (k : ℝ) * Real.log (pSeq k : ℝ) := by
    calc (Real.log (pSeq k : ℝ)) ^ 3 * Real.log 2
        ≤ 6 * (pSeq k : ℝ) * Real.log 2 := by nlinarith
      _ = 6 * ((pSeq k : ℝ) * Real.log 2) := by ring
      _ ≤ 6 * ((2 * (k : ℝ)) * Real.log (pSeq k : ℝ)) := by nlinarith
      _ = 12 * (k : ℝ) * Real.log (pSeq k : ℝ) := by ring
  have hsq : (Real.log (pSeq k : ℝ)) ^ 2 * Real.log 2 ≤ 12 * (k : ℝ) := by
    nlinarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
  exact hsq

/-- Pomerance [Po79, Corollary after Theorem 2.2]: for every `M`, there exists `N > M` such that
`pSeq (N - i) * pSeq (N + i) < (pSeq N) ^ 2` for all `1 ≤ i ≤ N`. -/
private lemma exists_pomerance_peak (M : ℕ) :
    ∃ N : ℕ, M < N ∧ ∀ i : ℕ, 1 ≤ i → i ≤ N → pSeq (N - i) * pSeq (N + i) < (pSeq N) ^ 2 := by
  have hgap : ∀ k ∈ Finset.range (M + 1),
      0 < (Real.log (pSeq (M + 1) : ℝ) - Real.log (pSeq k : ℝ)) / ((M + 1 - k : ℕ) : ℝ) := by
    intro k hk
    have hklt : k < M + 1 := Finset.mem_range.mp hk
    have hlt : (pSeq k : ℝ) < (pSeq (M + 1) : ℝ) := by exact_mod_cast pSeq_strictMono hklt
    have hloglt : Real.log (pSeq k : ℝ) < Real.log (pSeq (M + 1) : ℝ) :=
      Real.log_lt_log (by exact_mod_cast (pSeq_prime k).pos) hlt
    have hden : (0 : ℝ) < ((M + 1 - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M + 1 - k)
    exact div_pos (sub_pos.mpr hloglt) hden
  let S₀ : Finset ℕ := Finset.range (M + 1)
  have hS₀ : S₀.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ M)⟩
  let m₀ : ℝ := (S₀.image fun k =>
    (Real.log (pSeq (M + 1) : ℝ) - Real.log (pSeq k : ℝ)) / ((M + 1 - k : ℕ) : ℝ)).min'
      (hS₀.image _)
  have hm₀_pos : 0 < m₀ := by
    rw [Finset.lt_min'_iff]
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩
    exact hgap k hk
  let b : ℝ := m₀ / 2
  have hb_pos : 0 < b := by positivity
  let g : ℕ → ℝ := fun k => Real.log (pSeq k : ℝ) - b * (k : ℝ)
  have hg_lt_M1 : ∀ k ≤ M, g k < g (M + 1) := by
    intro k hk
    have hkS : k ∈ S₀ := Finset.mem_range.mpr (by omega)
    have hle : m₀ ≤ (Real.log (pSeq (M + 1) : ℝ) - Real.log (pSeq k : ℝ)) /
        ((M + 1 - k : ℕ) : ℝ) :=
      Finset.min'_le _ _ (Finset.mem_image_of_mem _ hkS)
    have hb_lt : b < (Real.log (pSeq (M + 1) : ℝ) - Real.log (pSeq k : ℝ)) /
        ((M + 1 - k : ℕ) : ℝ) := by dsimp only [b]; linarith
    have hden : (0 : ℝ) < ((M + 1 - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M + 1 - k)
    have hmul := (lt_div_iff₀ hden).mp hb_lt
    have hcast : ((M + 1 - k : ℕ) : ℝ) = ((M + 1 : ℕ) : ℝ) - (k : ℝ) := by
      rw [Nat.cast_sub (by omega)]
    rw [hcast] at hmul
    dsimp only [g]
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt ((48 / (b ^ 2 * Real.log 2)) + (2 * |g (M + 1)| / b) + 10)
  let K : ℕ := max (max (M + 1) 4) K₀
  have hg_tail : ∀ k > K, g k < g (M + 1) := by
    intro k hk
    have hk4 : 4 ≤ k := by omega
    have hsq := log_pSeq_sq_le k hk4
    have hk_gt : (48 / (b ^ 2 * Real.log 2)) + (2 * |g (M + 1)| / b) + 10 < (k : ℝ) := by
      have : (K₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : K₀ ≤ k)
      linarith
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hlog_lt : Real.log (pSeq k : ℝ) < (b / 2) * (k : ℝ) := by
      have hB : 48 / (b ^ 2 * Real.log 2) < (k : ℝ) := by
        have : 0 ≤ 2 * |g (M + 1)| / b := by positivity
        linarith
      have hC : 12 / Real.log 2 < (b / 2) ^ 2 * (k : ℝ) := by
        have heq : 12 / Real.log 2 = (48 / (b ^ 2 * Real.log 2)) * (b / 2) ^ 2 := by
          field_simp; ring
        rw [heq, mul_comm ((b / 2) ^ 2)]
        exact mul_lt_mul_of_pos_right hB (by positivity)
      have hsq_lt : (Real.log (pSeq k : ℝ)) ^ 2 < ((b / 2) * (k : ℝ)) ^ 2 := by
        calc (Real.log (pSeq k : ℝ)) ^ 2
            ≤ (12 / Real.log 2) * (k : ℝ) := hsq
          _ < ((b / 2) ^ 2 * (k : ℝ)) * (k : ℝ) := mul_lt_mul_of_pos_right hC hk_pos
          _ = ((b / 2) * (k : ℝ)) ^ 2 := by ring
      have hlog_nonneg : 0 ≤ Real.log (pSeq k : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by have := pSeq_ge_two k; omega : 1 ≤ pSeq k))
      have hbk_nonneg : 0 ≤ (b / 2) * (k : ℝ) := by positivity
      nlinarith
    have hbk_gt : |g (M + 1)| < (b / 2) * (k : ℝ) := by
      have hB2 : 2 * |g (M + 1)| / b < (k : ℝ) := by
        have : 0 ≤ 48 / (b ^ 2 * Real.log 2) := by positivity
        linarith
      have heq : |g (M + 1)| = (2 * |g (M + 1)| / b) * (b / 2) := by field_simp
      rw [heq]
      have := mul_lt_mul_of_pos_right hB2 (by positivity : 0 < b / 2)
      linarith
    have hneg : -|g (M + 1)| ≤ g (M + 1) := neg_abs_le _
    dsimp only [g]
    linarith
  -- Take the global maximum `mval` of `g` on `Icc 0 K`, and let `N` be the largest maximizer.
  let R : Finset ℕ := Finset.Icc 0 K
  have hR : R.Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le K⟩⟩
  let mval : ℝ := (R.image g).max' (hR.image g)
  let MaxSet : Finset ℕ := R.filter fun k => g k = mval
  have hMax_ne : MaxSet.Nonempty := by
    obtain ⟨k, hkR, hgk⟩ := Finset.mem_image.mp (Finset.max'_mem (R.image g) (hR.image g))
    exact ⟨k, Finset.mem_filter.mpr ⟨hkR, hgk⟩⟩
  let N : ℕ := MaxSet.max' hMax_ne
  have hN_mem : N ∈ MaxSet := Finset.max'_mem MaxSet hMax_ne
  have hN_R : N ∈ R := (Finset.mem_filter.mp hN_mem).1
  have hgN_eq : g N = mval := (Finset.mem_filter.mp hN_mem).2
  have hM1_R : M + 1 ∈ R := Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩
  have hgM1_le : g (M + 1) ≤ g N := by
    rw [hgN_eq]
    exact Finset.le_max' (R.image g) _ (Finset.mem_image_of_mem g hM1_R)
  have hN_gt_M : M < N := by
    by_contra hle
    push Not at hle
    linarith [hg_lt_M1 N hle]
  have hg_le : ∀ k : ℕ, g k ≤ g N := by
    intro k
    by_cases hk : k ≤ K
    · rw [hgN_eq]
      exact Finset.le_max' (R.image g) _ (Finset.mem_image_of_mem g
        (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hk⟩))
    · exact le_trans (hg_tail k (by omega)).le hgM1_le
  have hg_lt : ∀ k : ℕ, N < k → g k < g N := by
    intro k hk
    by_cases hkK : k ≤ K
    · have hle := hg_le k
      refine lt_of_le_of_ne hle ?_
      intro heq
      have hkMax : k ∈ MaxSet := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hkK⟩, heq.trans hgN_eq⟩
      have := Finset.le_max' MaxSet k hkMax
      omega
    · exact lt_of_lt_of_le (hg_tail k (by omega)) hgM1_le
  refine ⟨N, hN_gt_M, ?_⟩
  intro i hi1 hiN
  have h1 : g (N - i) ≤ g N := hg_le (N - i)
  have h2 : g (N + i) < g N := hg_lt (N + i) (by omega)
  dsimp only [g] at h1 h2
  have hcast_sub : ((N - i : ℕ) : ℝ) = (N : ℝ) - (i : ℝ) := Nat.cast_sub hiN
  have hcast_add : ((N + i : ℕ) : ℝ) = (N : ℝ) + (i : ℝ) := Nat.cast_add N i
  rw [hcast_sub] at h1
  rw [hcast_add] at h2
  have hlog_sum : Real.log (pSeq (N - i) : ℝ) + Real.log (pSeq (N + i) : ℝ) <
      2 * Real.log (pSeq N : ℝ) := by linarith
  have hprod_lt : (pSeq (N - i) : ℝ) * (pSeq (N + i) : ℝ) < (pSeq N : ℝ) ^ 2 := by
    have hp1 : (0 : ℝ) < (pSeq (N - i) : ℝ) := by exact_mod_cast (pSeq_prime _).pos
    have hp2 : (0 : ℝ) < (pSeq (N + i) : ℝ) := by exact_mod_cast (pSeq_prime _).pos
    have hpN : (0 : ℝ) < (pSeq N : ℝ) := by exact_mod_cast (pSeq_prime _).pos
    have hlog_lhs : Real.log ((pSeq (N - i) : ℝ) * (pSeq (N + i) : ℝ)) =
        Real.log (pSeq (N - i) : ℝ) + Real.log (pSeq (N + i) : ℝ) :=
      Real.log_mul hp1.ne' hp2.ne'
    have hlog_rhs : Real.log ((pSeq N : ℝ) ^ 2) = 2 * Real.log (pSeq N : ℝ) := by
      rw [Real.log_pow]; ring
    have hlog_ineq : Real.log ((pSeq (N - i) : ℝ) * (pSeq (N + i) : ℝ)) <
        Real.log ((pSeq N : ℝ) ^ 2) := by
      rw [hlog_lhs, hlog_rhs]; exact hlog_sum
    have := Real.exp_lt_exp.mpr hlog_ineq
    rwa [Real.exp_log (mul_pos hp1 hp2), Real.exp_log (pow_pos hpN 2)] at this
  exact_mod_cast hprod_lt

/-- Path-vertex counting lemma: if `x : Fin m → ℕ` takes values in `{0, 1}` (`m ≥ 2`) and is not
identically `1`, then `x 0 + x (m - 1) + ∑_{t < m - 1} x t * x (t + 1) ≤ ∑_{t < m} x t`. -/
private lemma binary_path_bound (m : ℕ) (hm : 2 ≤ m) (x : ℕ → ℕ)
    (hx01 : ∀ t < m, x t ≤ 1) (hzero : ∃ k < m, x k = 0) :
    x 0 + x (m - 1) + ∑ t ∈ Finset.range (m - 1), x t * x (t + 1) ≤
      ∑ t ∈ Finset.range m, x t := by
  obtain ⟨k, hkm, hxk⟩ := hzero
  have hprod_le_right : ∀ t < m, x t * x (t + 1) ≤ x (t + 1) := by
    intro t ht
    have := hx01 t ht
    nlinarith
  have hprod_le_left : ∀ t, t + 1 < m → x t * x (t + 1) ≤ x t := by
    intro t ht
    have := hx01 (t + 1) ht
    nlinarith
  -- Split `Finset.range (m - 1)` around `k`.
  by_cases hk0 : k = 0
  · subst hk0
    have hsum_le : ∑ t ∈ Finset.range (m - 1), x t * x (t + 1) ≤
        ∑ t ∈ Finset.range (m - 1), x t := by
      apply Finset.sum_le_sum
      intro t ht
      exact hprod_le_left t (by have := Finset.mem_range.mp ht; omega)
    have hsplit : ∑ t ∈ Finset.range m, x t =
        (∑ t ∈ Finset.range (m - 1), x t) + x (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, Finset.sum_range_succ]
    omega
  · by_cases hkm1 : k = m - 1
    · subst hkm1
      have hsum_le : ∑ t ∈ Finset.range (m - 1), x t * x (t + 1) ≤
          ∑ t ∈ Finset.range (m - 1), x (t + 1) := by
        apply Finset.sum_le_sum
        intro t ht
        exact hprod_le_right t (by have := Finset.mem_range.mp ht; omega)
      have hsplit : ∑ t ∈ Finset.range m, x t =
          x 0 + ∑ t ∈ Finset.range (m - 1), x (t + 1) := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, Finset.sum_range_succ']
        omega
      omega
    · -- `0 < k < m - 1`: split `range (m - 1)` into `range k`, `{k}`, and `Ico (k + 1) (m - 1)`.
      have hk_lt : k < m - 1 := by omega
      have hpart1 : ∑ t ∈ Finset.range (m - 1), x t * x (t + 1) =
          (∑ t ∈ Finset.range k, x t * x (t + 1)) +
          x k * x (k + 1) +
          (∑ t ∈ Finset.Ico (k + 1) (m - 1), x t * x (t + 1)) := by
        rw [← Finset.sum_range_add_sum_Ico _ hk_lt.le]
        have hIco : Finset.Ico k (m - 1) = insert k (Finset.Ico (k + 1) (m - 1)) := by
          ext t; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIco, Finset.sum_insert (by simp)]
        omega
      have hleft : ∑ t ∈ Finset.range k, x t * x (t + 1) ≤
          ∑ t ∈ Finset.range (k - 1), x (t + 1) := by
        rw [show k = (k - 1) + 1 by omega, Finset.sum_range_succ]
        have hlast : x (k - 1) * x (k - 1 + 1) = 0 := by
          rw [show k - 1 + 1 = k by omega, hxk, mul_zero]
        rw [hlast, add_zero]
        apply Finset.sum_le_sum
        intro t ht
        exact hprod_le_right t (by have := Finset.mem_range.mp ht; omega)
      have hright : ∑ t ∈ Finset.Ico (k + 1) (m - 1), x t * x (t + 1) ≤
          ∑ t ∈ Finset.Ico (k + 1) (m - 1), x t := by
        apply Finset.sum_le_sum
        intro t ht
        exact hprod_le_left t (by have := Finset.mem_Ico.mp ht; omega)
      have hfull : ∑ t ∈ Finset.range m, x t =
          (x 0 + ∑ t ∈ Finset.range (k - 1), x (t + 1)) +
          x k +
          ((∑ t ∈ Finset.Ico (k + 1) (m - 1), x t) + x (m - 1)) := by
        have h1 : ∑ t ∈ Finset.range m, x t =
            (∑ t ∈ Finset.range k, x t) + ∑ t ∈ Finset.Ico k m, x t :=
          (Finset.sum_range_add_sum_Ico _ hkm.le).symm
        have h2 : ∑ t ∈ Finset.range k, x t = x 0 + ∑ t ∈ Finset.range (k - 1), x (t + 1) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, Finset.sum_range_succ']
          omega
        have h3 : Finset.Ico k m = insert k (Finset.Ico (k + 1) m) := by
          ext t; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have h4 : Finset.Ico (k + 1) m = insert (m - 1) (Finset.Ico (k + 1) (m - 1)) := by
          ext t; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [h1, h2, h3, Finset.sum_insert (by simp), h4,
          Finset.sum_insert (by simp)]
        omega
      have hmid : x k * x (k + 1) = 0 := by rw [hxk, zero_mul]
      omega

/-- Path indexing bijection on `0 .. 2 * N`:
`idx N (2 * j) = 2 * N - j` and `idx N (2 * j + 1) = j`. -/
private def pathIdx (N t : ℕ) : ℕ :=
  if t % 2 = 0 then 2 * N - t / 2 else t / 2

private lemma pathIdx_lt (N t : ℕ) (ht : t < 2 * N + 1) : pathIdx N t < 2 * N + 1 := by
  unfold pathIdx
  split_ifs <;> omega

private lemma pathIdx_inj (N t₁ t₂ : ℕ) (h₁ : t₁ < 2 * N + 1) (h₂ : t₂ < 2 * N + 1)
    (heq : pathIdx N t₁ = pathIdx N t₂) : t₁ = t₂ := by
  unfold pathIdx at heq
  split_ifs at heq with ha hb <;> omega

private lemma pathIdx_surj (N k : ℕ) (hk : k < 2 * N + 1) :
    ∃ t < 2 * N + 1, pathIdx N t = k := by
  by_cases h : k < N
  · refine ⟨2 * k + 1, by omega, ?_⟩
    unfold pathIdx
    simp; omega
  · refine ⟨2 * (2 * N - k), by omega, ?_⟩
    unfold pathIdx
    simp; omega

/-- At a Pomerance peak `N ≥ 1`, `n = (pSeq N)^2 - 1` satisfies
`2 * π(√n) - f(π(n) + 1, n) ≤ -1`. -/
private lemma peak_gives_neg_one (N : ℕ) (hN : 1 ≤ N)
    (hpeak : ∀ i : ℕ, 1 ≤ i → i ≤ N → pSeq (N - i) * pSeq (N + i) < (pSeq N) ^ 2) :
    2 * (Nat.primeCounting (Nat.sqrt ((pSeq N) ^ 2 - 1)) : ℤ) -
      (f (Nat.primeCounting ((pSeq N) ^ 2 - 1) + 1) ((pSeq N) ^ 2 - 1) : ℤ) ≤ -1 := by
  set n : ℕ := (pSeq N) ^ 2 - 1
  have hpN_ge3 : 3 ≤ pSeq N := by
    have h0 : pSeq 0 = 2 := pSeq_zero
    have hlt : pSeq 0 < pSeq N := pSeq_strictMono (by omega)
    omega
  have hsqrt : Nat.sqrt n = pSeq N - 1 := by
    apply le_antisymm
    · have h1 : 1 ≤ (pSeq N) ^ 2 := by nlinarith
      have hlt : n < (pSeq N) ^ 2 := by dsimp only [n]; omega
      have : Nat.sqrt n < pSeq N := Nat.sqrt_lt'.mpr (by simpa [sq] using hlt)
      omega
    · rw [Nat.le_sqrt]
      have : (pSeq N - 1) * (pSeq N - 1) + 1 ≤ (pSeq N) ^ 2 := by
        have h1 : (pSeq N - 1) + 1 = pSeq N := by omega
        nlinarith
      dsimp only [n]; omega
  have hpi_sqrt : Nat.primeCounting (Nat.sqrt n) = N := by
    rw [hsqrt, primeCounting_pSeq_pred]
  -- Define the `2 * N + 1` primes along the path `q t = pSeq (pathIdx N t)`.
  let q : ℕ → ℕ := fun t => pSeq (pathIdx N t)
  have hq_prime : ∀ t, (q t).Prime := fun t => pSeq_prime (pathIdx N t)
  have hq_inj : ∀ t₁ t₂, t₁ < 2 * N + 1 → t₂ < 2 * N + 1 → q t₁ = q t₂ → t₁ = t₂ := by
    intro t₁ t₂ h₁ h₂ heq
    exact pathIdx_inj N t₁ t₂ h₁ h₂ (pSeq_strictMono.injective heq)
  -- Every adjacent product `q t * q (t + 1)` (`t < 2 * N`) is strictly less than `(pSeq N)^2`,
  -- hence in `Icc 1 n`.
  have hedge_le : ∀ t < 2 * N, q t * q (t + 1) ≤ n := by
    intro t ht
    have hlt : q t * q (t + 1) < (pSeq N) ^ 2 := by
      by_cases heven : t % 2 = 0
      · set j := t / 2
        have hj : j < N := by omega
        have ht0 : pathIdx N t = 2 * N - j := by simp [pathIdx, heven, j]
        have hodd : (t + 1) % 2 ≠ 0 := by omega
        have ht1 : pathIdx N (t + 1) = j := by
          simp only [pathIdx, hodd, ↓reduceIte]; omega
        dsimp only [q]
        rw [ht0, ht1, mul_comm]
        simpa [show N - (N - j) = j by omega, show N + (N - j) = 2 * N - j by omega] using
          hpeak (N - j) (by omega) (by omega)
      · set j := t / 2
        have hj : j < N := by omega
        have ht0 : pathIdx N t = j := by simp [pathIdx, heven, j]
        have heven1 : (t + 1) % 2 = 0 := by omega
        have ht1 : pathIdx N (t + 1) = 2 * N - (j + 1) := by
          simp only [pathIdx, heven1, ↓reduceIte]; omega
        dsimp only [q]
        rw [ht0, ht1]
        have hmono : pSeq (2 * N - (j + 1)) < pSeq (2 * N - j) :=
          pSeq_strictMono (by omega)
        have h1 : pSeq j * pSeq (2 * N - (j + 1)) < pSeq j * pSeq (2 * N - j) :=
          Nat.mul_lt_mul_of_pos_left hmono (pSeq_prime j).pos
        have h2 : pSeq j * pSeq (2 * N - j) < (pSeq N) ^ 2 := by
          simpa [show N - (N - j) = j by omega, show N + (N - j) = 2 * N - j by omega] using
            hpeak (N - j) (by omega) (by omega)
        exact lt_trans h1 h2
    omega
  -- Every prime `pSeq k` for `k < 2 * N + 1` satisfies `pSeq k ≤ n`.
  have hp2N_le : pSeq (2 * N) ≤ n := by
    have h0 := hpeak N hN le_rfl
    rw [Nat.sub_self, pSeq_zero] at h0
    have h2 : N + N = 2 * N := by omega
    rw [h2] at h0
    omega
  have hp_le_n : ∀ k < 2 * N + 1, pSeq k ≤ n := by
    intro k hk
    exact le_trans (pSeq_strictMono.monotone (by omega : k ≤ 2 * N)) hp2N_le
  -- Construct `A` as the disjoint union of:
  -- `E`: the `2 * N` adjacent products `q t * q (t + 1)` (`t < 2 * N`),
  -- `End`: the two endpoint primes `{q 0, q (2 * N)}`,
  -- `Rest`: all primes `≤ n` not in `Q = {pSeq 0, ..., pSeq (2 * N)}`.
  let E : Finset ℕ := (Finset.range (2 * N)).image (fun t => q t * q (t + 1))
  let End : Finset ℕ := {q 0, q (2 * N)}
  let Q : Finset ℕ := (Finset.range (2 * N + 1)).image pSeq
  let P_all : Finset ℕ := (Finset.range (n + 1)).filter Nat.Prime
  let Rest : Finset ℕ := P_all \ Q
  let A : Finset ℕ := E ∪ End ∪ Rest
  have hQ_sub : Q ⊆ P_all := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
    have hk' := Finset.mem_range.mp hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hp_le_n k hk'; omega), pSeq_prime k⟩
  have hP_all_card : P_all.card = Nat.primeCounting n := by
    simp [P_all, Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  have hQ_card : Q.card = 2 * N + 1 := by
    rw [Finset.card_image_of_injective _ pSeq_strictMono.injective, Finset.card_range]
  have hRest_card : Rest.card = Nat.primeCounting n - (2 * N + 1) := by
    rw [Finset.card_sdiff_of_subset hQ_sub, hP_all_card, hQ_card]
  -- `E` has cardinality `2 * N` (edges of a path on distinct primes have distinct prime factorizations).
  have hE_inj : Set.InjOn (fun t => q t * q (t + 1)) (Finset.range (2 * N)) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have h1 := Finset.mem_range.mp ht₁
    have h2 := Finset.mem_range.mp ht₂
    have hp1 : (q t₁).Prime := hq_prime t₁
    have hp1' : (q (t₁ + 1)).Prime := hq_prime (t₁ + 1)
    have hp2 : (q t₂).Prime := hq_prime t₂
    have hp2' : (q (t₂ + 1)).Prime := hq_prime (t₂ + 1)
    have hdvd : q t₁ ∣ q t₂ * q (t₂ + 1) := ⟨q (t₁ + 1), by linarith⟩
    rcases hp1.dvd_mul.mp hdvd with h | h
    · have he1 : q t₁ = q t₂ := (Nat.prime_dvd_prime_iff_eq hp1 hp2).mp h
      exact hq_inj t₁ t₂ (by omega) (by omega) he1
    · have he1 : q t₁ = q (t₂ + 1) := (Nat.prime_dvd_prime_iff_eq hp1 hp2').mp h
      have ht_eq1 : t₁ = t₂ + 1 := hq_inj t₁ (t₂ + 1) (by omega) (by omega) he1
      have he2 : q (t₁ + 1) = q t₂ := by
        dsimp only at heq
        rw [he1, mul_comm (q t₂) (q (t₂ + 1))] at heq
        exact mul_left_cancel₀ hp2'.ne_zero heq
      have ht_eq2 : t₁ + 1 = t₂ := hq_inj (t₁ + 1) t₂ (by omega) (by omega) he2
      omega
  have hE_card : E.card = 2 * N := by
    rw [Finset.card_image_of_injOn hE_inj, Finset.card_range]
  have hEnd_card : End.card = 2 := by
    apply Finset.card_pair
    intro heq
    have := hq_inj 0 (2 * N) (by omega) (by omega) heq
    omega
  -- Every element of `E` is composite, hence not prime.
  have hE_not_prime : ∀ x ∈ E, ¬ x.Prime := by
    intro x hx hxp
    rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩
    rcases (Nat.prime_mul_iff.mp hxp) with ⟨_, h1⟩ | ⟨_, h2⟩
    · exact (hq_prime (t + 1)).ne_one h1
    · exact (hq_prime t).ne_one h2
  have hEnd_sub_Q : End ⊆ Q := by
    intro x hx
    simp only [End, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_image.mpr ⟨pathIdx N 0, Finset.mem_range.mpr (pathIdx_lt N 0 (by omega)), rfl⟩
    · exact Finset.mem_image.mpr
        ⟨pathIdx N (2 * N), Finset.mem_range.mpr (pathIdx_lt N (2 * N) (by omega)), rfl⟩
  have hDisj_E_End : Disjoint E End := by
    rw [Finset.disjoint_left]
    intro x hxE hxEnd
    exact hE_not_prime x hxE ((Finset.mem_filter.mp (hQ_sub (hEnd_sub_Q hxEnd))).2)
  have hDisj_E_Rest : Disjoint E Rest := by
    rw [Finset.disjoint_left]
    intro x hxE hxRest
    exact hE_not_prime x hxE (Finset.mem_filter.mp (Finset.mem_sdiff.mp hxRest).1).2
  have hDisj_End_Rest : Disjoint End Rest := by
    rw [Finset.disjoint_left]
    intro x hxEnd hxRest
    exact (Finset.mem_sdiff.mp hxRest).2 (hEnd_sub_Q hxEnd)
  have hQ_le_pi : 2 * N + 1 ≤ Nat.primeCounting n := by
    rw [← hP_all_card, ← hQ_card]
    exact Finset.card_le_card hQ_sub
  have hA_card : A.card = Nat.primeCounting n + 1 := by
    have h1 : Disjoint (E ∪ End) Rest := Finset.disjoint_union_left.mpr ⟨hDisj_E_Rest, hDisj_End_Rest⟩
    rw [Finset.card_union_of_disjoint h1, Finset.card_union_of_disjoint hDisj_E_End,
      hE_card, hEnd_card, hRest_card]
    omega
  have hA_sub : A ⊆ Finset.Icc 1 n := by
    intro x hx
    simp only [A, Finset.mem_union] at hx
    rcases hx with (hxE | hxEnd) | hxRest
    · rcases Finset.mem_image.mp hxE with ⟨t, ht, rfl⟩
      have ht' := Finset.mem_range.mp ht
      have hpos : 1 ≤ q t * q (t + 1) :=
        Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (hq_prime t).ne_zero (hq_prime (t + 1)).ne_zero)
      exact Finset.mem_Icc.mpr ⟨hpos, hedge_le t ht'⟩
    · have hxP := Finset.mem_filter.mp (hQ_sub (hEnd_sub_Q hxEnd))
      exact Finset.mem_Icc.mpr ⟨hxP.2.one_le, by have := Finset.mem_range.mp hxP.1; omega⟩
    · have hxP := Finset.mem_filter.mp (Finset.mem_sdiff.mp hxRest).1
      exact Finset.mem_Icc.mpr ⟨hxP.2.one_le, by have := Finset.mem_range.mp hxP.1; omega⟩
  -- Now prove `2 * N + 1 ≤ f (π(n) + 1) n`.
  -- First, the set defining `f (π(n) + 1) n` is nonempty (it contains `π(n)`).
  have hR_ne : ({r : ℕ | ∀ B : Finset ℕ, B ⊆ Finset.Icc 1 n → B.card = Nat.primeCounting n + 1 →
      ∃ S : Finset ℕ, S.card = r ∧ (∀ p ∈ S, p.Prime) ∧ r < numSmooth B S}).Nonempty := by
    refine ⟨Nat.primeCounting n, fun B hB hBk => ⟨P_all, hP_all_card,
      fun p hp => (Finset.mem_filter.mp hp).2, ?_⟩⟩
    have hfilt : B.filter (fun a => ∀ p ∈ a.primeFactors, p ∈ P_all) = B := by
      rw [Finset.filter_eq_self]
      intro a ha p hp
      have hap := Nat.mem_primeFactors.mp hp
      have haIcc := Finset.mem_Icc.mp (hB ha)
      have hple : p ≤ a := Nat.le_of_dvd (by omega) hap.2.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hap.1⟩
    rw [numSmooth, hfilt, hBk]
    omega
  have hf_ge : 2 * N + 1 ≤ f (Nat.primeCounting n + 1) n := by
    apply le_csInf hR_ne
    intro r hr
    by_contra hlt
    push Not at hlt
    obtain ⟨S, hScard, _, hSnum⟩ := hr A hA_sub hA_card
    -- Split `S` into `S₁ = S ∩ Q` and `S₂ = S \ Q`.
    let S₁ : Finset ℕ := S ∩ Q
    let S₂ : Finset ℕ := S \ Q
    have hS_split : S₁.card + S₂.card = r := by
      rw [← Finset.card_union_of_disjoint disjoint_inf_sdiff]
      have hunion : S₁ ∪ S₂ = S := by
        ext y; simp only [S₁, S₂, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      rw [hunion, hScard]
    -- `S₁.card ≤ r ≤ 2 * N < 2 * N + 1 = Q.card`, so some `t < 2 * N + 1` has `q t ∉ S`.
    have hS₁_lt : S₁.card < 2 * N + 1 := by omega
    have hzero : ∃ k < 2 * N + 1, (if q k ∈ S then 1 else 0) = 0 := by
      by_contra hall
      push Not at hall
      have hQ_sub_S₁ : Q ⊆ S₁ := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨idx, hidx, rfl⟩
        obtain ⟨t, ht, hpt⟩ := pathIdx_surj N idx (Finset.mem_range.mp hidx)
        have hqt : q t ∈ S := by
          have := hall t ht
          by_contra hnot
          simp [hnot] at this
        have hqt_eq : pSeq idx = q t := by simp [q, hpt]
        rw [hqt_eq] at hx ⊢
        exact Finset.mem_inter.mpr ⟨hqt, hx⟩
      have := Finset.card_le_card hQ_sub_S₁
      rw [hQ_card] at this
      omega
    -- Bound the three disjoint parts of `A.filter smooth`.
    let isSm : ℕ → Prop := fun a => ∀ p ∈ a.primeFactors, p ∈ S
    have hA_filt_le : numSmooth A S ≤
        (E.filter isSm).card + (End.filter isSm).card + (Rest.filter isSm).card := by
      unfold numSmooth
      have h1 : A.filter isSm = (E.filter isSm) ∪ (End.filter isSm) ∪ (Rest.filter isSm) := by
        simp only [A, Finset.filter_union]
      rw [h1]
      calc ((E.filter isSm) ∪ (End.filter isSm) ∪ (Rest.filter isSm)).card
          ≤ ((E.filter isSm) ∪ (End.filter isSm)).card + (Rest.filter isSm).card :=
            Finset.card_union_le _ _
        _ ≤ (E.filter isSm).card + (End.filter isSm).card + (Rest.filter isSm).card := by
            gcongr; exact Finset.card_union_le _ _
    -- Rest part: every smooth `p ∈ Rest` is a prime in `S \ Q = S₂`.
    have hRest_sm : (Rest.filter isSm).card ≤ S₂.card := by
      apply Finset.card_le_card
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hpRest := Finset.mem_sdiff.mp hp'.1
      have hpPrime : p.Prime := (Finset.mem_filter.mp hpRest.1).2
      have hpS : p ∈ S := hp'.2 p (Nat.mem_primeFactors.mpr ⟨hpPrime, dvd_refl p, hpPrime.ne_zero⟩)
      exact Finset.mem_sdiff.mpr ⟨hpS, hpRest.2⟩
    -- Path indicators `x t = if q t ∈ S then 1 else 0`.
    let x : ℕ → ℕ := fun t => if q t ∈ S then 1 else 0
    -- Sum of `x t` over `range (2 * N + 1)` equals `S₁.card`.
    have hsum_x : ∑ t ∈ Finset.range (2 * N + 1), x t = S₁.card := by
      have hbij : ((Finset.range (2 * N + 1)).filter (fun t => q t ∈ S)).card = S₁.card := by
        apply Finset.card_bij (fun t _ => q t)
        · intro t ht
          have ht' := Finset.mem_filter.mp ht
          have htr := Finset.mem_range.mp ht'.1
          exact Finset.mem_inter.mpr ⟨ht'.2, Finset.mem_image.mpr
            ⟨pathIdx N t, Finset.mem_range.mpr (pathIdx_lt N t htr), rfl⟩⟩
        · intro t₁ ht₁ t₂ ht₂ heq
          exact hq_inj t₁ t₂ (Finset.mem_range.mp (Finset.mem_filter.mp ht₁).1)
            (Finset.mem_range.mp (Finset.mem_filter.mp ht₂).1) heq
        · intro y hy
          have hy' := Finset.mem_inter.mp hy
          rcases Finset.mem_image.mp hy'.2 with ⟨idx, hidx, rfl⟩
          obtain ⟨t, ht, hpt⟩ := pathIdx_surj N idx (Finset.mem_range.mp hidx)
          refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, ?_⟩, ?_⟩
          · rw [show q t = pSeq idx by simp [q, hpt]]; exact hy'.1
          · simp [q, hpt]
      rw [← hbij, Finset.card_filter]
    -- Endpoint smooth count ≤ `x 0 + x (2 * N)`.
    have hEnd_sm : (End.filter isSm).card ≤ x 0 + x (2 * N) := by
      let B0 : Finset ℕ := if q 0 ∈ S then {q 0} else ∅
      let B1 : Finset ℕ := if q (2 * N) ∈ S then {q (2 * N)} else ∅
      have hsub : End.filter isSm ⊆ B0 ∪ B1 := by
        intro a ha
        have ha' := Finset.mem_filter.mp ha
        simp only [End, Finset.mem_insert, Finset.mem_singleton] at ha'
        rcases ha'.1 with rfl | rfl
        · have h0 : q 0 ∈ S :=
            ha'.2 (q 0) (Nat.mem_primeFactors.mpr ⟨hq_prime 0, dvd_refl _, (hq_prime 0).ne_zero⟩)
          simp [B0, h0]
        · have h1 : q (2 * N) ∈ S :=
            ha'.2 (q (2 * N)) (Nat.mem_primeFactors.mpr
              ⟨hq_prime (2 * N), dvd_refl _, (hq_prime (2 * N)).ne_zero⟩)
          simp [B1, h1]
      calc (End.filter isSm).card
          ≤ (B0 ∪ B1).card := Finset.card_le_card hsub
        _ ≤ B0.card + B1.card := Finset.card_union_le B0 B1
        _ = x 0 + x (2 * N) := by
            dsimp only [B0, B1, x]
            split_ifs <;> simp
    -- Edge smooth count ≤ `∑ t ∈ range (2 * N), x t * x (t + 1)`.
    have hE_sm : (E.filter isSm).card ≤ ∑ t ∈ Finset.range (2 * N), x t * x (t + 1) := by
      have hsub : E.filter isSm ⊆
          ((Finset.range (2 * N)).filter (fun t => q t ∈ S ∧ q (t + 1) ∈ S)).image
            (fun t => q t * q (t + 1)) := by
        intro a ha
        have ha' := Finset.mem_filter.mp ha
        rcases Finset.mem_image.mp ha'.1 with ⟨t, ht, rfl⟩
        refine Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, ?_, ?_⟩, rfl⟩
        · exact ha'.2 (q t) (Nat.mem_primeFactors.mpr
            ⟨hq_prime t, dvd_mul_right _ _,
             mul_ne_zero (hq_prime t).ne_zero (hq_prime (t + 1)).ne_zero⟩)
        · exact ha'.2 (q (t + 1)) (Nat.mem_primeFactors.mpr
            ⟨hq_prime (t + 1), dvd_mul_left _ _,
             mul_ne_zero (hq_prime t).ne_zero (hq_prime (t + 1)).ne_zero⟩)
      calc (E.filter isSm).card
          ≤ (((Finset.range (2 * N)).filter (fun t => q t ∈ S ∧ q (t + 1) ∈ S)).image
              (fun t => q t * q (t + 1))).card := Finset.card_le_card hsub
        _ ≤ ((Finset.range (2 * N)).filter (fun t => q t ∈ S ∧ q (t + 1) ∈ S)).card :=
            Finset.card_image_le
        _ = ∑ t ∈ Finset.range (2 * N), x t * x (t + 1) := by
            rw [Finset.card_filter]
            apply Finset.sum_congr rfl
            intro t _
            dsimp only [x]
            by_cases h1 : q t ∈ S <;> by_cases h2 : q (t + 1) ∈ S <;> simp [h1, h2]
    have hpath := binary_path_bound (2 * N + 1) (by omega) x
      (fun t _ => by dsimp only [x]; split_ifs <;> omega) hzero
    simp only [Nat.add_sub_cancel] at hpath
    rw [hsum_x] at hpath
    omega
  rw [hpi_sqrt]
  omega

/--
Disproof of the first part of Erdős Problem 983 (Erdős–Straus [Er70b]):
$2\pi(n^{1/2}) - f(\pi(n)+1, n)$ does **not** tend to $\infty$ as $n \to \infty$.
-/
theorem erdos_983.parts.i :
    ¬ Tendsto (fun n : ℕ ↦
      2 * (Nat.primeCounting (Nat.sqrt n) : ℤ) - (f (Nat.primeCounting n + 1) n : ℤ))
      atTop atTop := by
  intro htend
  rw [Filter.tendsto_atTop_atTop] at htend
  obtain ⟨M, hM⟩ := htend (0 : ℤ)
  obtain ⟨N, hNM, hpeak⟩ := exists_pomerance_peak (max M 1)
  have hN1 : 1 ≤ N := by omega
  set n : ℕ := (pSeq N) ^ 2 - 1
  have hn_ge : M ≤ n := by
    have h1 : N ≤ pSeq N := pSeq_strictMono.id_le N
    have h2 : M < pSeq N := lt_of_le_of_lt (le_max_left M 1) (lt_of_lt_of_le hNM h1)
    have h3 : 3 ≤ pSeq N := by
      have : pSeq 0 < pSeq N := pSeq_strictMono (by omega)
      rw [pSeq_zero] at this
      omega
    have hsq : pSeq N + 1 ≤ (pSeq N) ^ 2 := by nlinarith
    dsimp only [n]
    omega
  have hge0 := hM n hn_ge
  have hle_neg1 := peak_gives_neg_one N hN1 hpeak
  dsimp only [n] at hge0
  omega


end Erdos983
