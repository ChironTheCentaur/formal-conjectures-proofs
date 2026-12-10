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
# Mertens-type estimates for the Lonely Runner (Tao 2017) sieve step

Own elementary proofs, no integrals:

* `S_le` (Mertens 1, upper): `∑_{p ≤ N} log p / p ≤ log N + log 4`, from `∏ p^⌊N/p⌋ ∣ N!`,
  `N! ≤ N^N` and Chebyshev's `θ(N) ≤ N log 4` (Mathlib).
* `sum_inv_le` (Mertens 2, upper): `∑_{p ≤ x} 1/p ≤ log log x + 8`, by a dyadic induction on
  `∑_{p ≤ 2^K} 1/p − S(2^K)/(K log 2)` (a discrete Abel summation).
* `prod_inv_one_sub_ge`: `∏_{p ≤ z} (1 − 1/p)⁻¹ ≥ log (z + 1)`, from Mathlib's Euler product over
  smooth numbers and `log (n+1) ≤ H_n`.
* `prod_one_sub_inv_le`: `∏_{y < p ≤ z} (1 − 1/p) ≤ e⁹ · log y / log z`.
-/

@[expose] public section

namespace LonelyRunnerMertens

open Finset Real

/-- The additive constant in Mertens 2 (`sum_inv_le`). -/
noncomputable def mertensB : ℝ := 8

/-- The multiplicative constant in the medium-prime product bound (`prod_one_sub_inv_le`). -/
noncomputable def mertensC : ℝ := Real.exp 9

lemma iic_filter_prime (N : ℕ) : (Finset.Iic N).filter Nat.Prime = Nat.primesLE N := by
  ext p; simp [Nat.mem_primesLE]

/-- `S N = ∑_{p ≤ N} log p / p`. -/
noncomputable def S (N : ℕ) : ℝ := ∑ p ∈ Nat.primesLE N, Real.log p / p

/-- `T N = ∑_{p ≤ N} 1 / p`. -/
noncomputable def T (N : ℕ) : ℝ := ∑ p ∈ Nat.primesLE N, (p : ℝ)⁻¹

lemma S_nonneg (N : ℕ) : 0 ≤ S N :=
  sum_nonneg fun p _ => div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)

/-- `∏_{p ≤ N} p ^ ⌊N/p⌋ ∣ N!`. -/
lemma prod_pow_dvd_factorial (N : ℕ) :
    ∏ p ∈ Nat.primesLE N, p ^ (N / p) ∣ N.factorial := by
  rw [← Int.natCast_dvd_natCast]
  push_cast
  refine Finset.prod_dvd_of_coprime ?_ ?_
  · intro p hp q hq hpq
    simp only [Finset.mem_coe, Nat.mem_primesLE] at hp hq
    have := Nat.isCoprime_iff_coprime.2 (Nat.Coprime.pow (N / p) (N / q)
      ((Nat.coprime_primes hp.2 hq.2).2 hpq))
    simpa [Function.onFun] using this
  · intro p hp
    rw [Nat.mem_primesLE] at hp
    rw [← Nat.cast_pow, Int.natCast_dvd_natCast]
    rw [hp.2.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero N),
      Nat.factorization_factorial hp.2 (Nat.lt_succ_self _)]
    rcases Nat.lt_or_ge N p with h | h
    · simp [Nat.div_eq_of_lt h]
    · have h1 : 1 ∈ Finset.Ico 1 (Nat.log p N + 1) := by
        simp only [Finset.mem_Ico, le_refl, true_and]
        have : 1 ≤ Nat.log p N := Nat.le_log_of_pow_le hp.2.one_lt (by simpa using h)
        omega
      have := Finset.single_le_sum (f := fun i => N / p ^ i) (fun _ _ => Nat.zero_le _) h1
      simpa using this

/-- Chebyshev, in the `primesLE` form. -/
lemma sum_log_le (N : ℕ) : ∑ p ∈ Nat.primesLE N, Real.log p ≤ Real.log 4 * N := by
  have := Chebyshev.theta_le_log4_mul_x (x := (N : ℝ)) (Nat.cast_nonneg N)
  rwa [Chebyshev.theta_eq_sum_primesLE_log] at this

/-- **Mertens 1, upper bound**: `∑_{p ≤ N} log p / p ≤ log N + log 4`. -/
theorem S_le (N : ℕ) (hN : 1 ≤ N) : S N ≤ Real.log N + Real.log 4 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  -- `∑ ⌊N/p⌋ log p ≤ N log N`
  have hfloor : ∑ p ∈ Nat.primesLE N, ((N / p : ℕ) : ℝ) * Real.log p ≤ N * Real.log N := by
    have hd := Nat.le_of_dvd (Nat.factorial_pos N) (prod_pow_dvd_factorial N)
    have hle : ((∏ p ∈ Nat.primesLE N, p ^ (N / p) : ℕ) : ℝ) ≤ (N : ℝ) ^ N := by
      have := hd.trans (Nat.factorial_le_pow N)
      exact_mod_cast this
    have hpos : ∀ p ∈ Nat.primesLE N, ((p : ℝ) ^ (N / p)) ≠ 0 := by
      intro p hp
      rw [Nat.mem_primesLE] at hp
      exact pow_ne_zero _ (by exact_mod_cast hp.2.ne_zero)
    have hlog := Real.log_le_log (by
      push_cast
      exact Finset.prod_pos fun p hp => pow_pos (by
        rw [Nat.mem_primesLE] at hp; exact_mod_cast hp.2.pos) _) hle
    push_cast at hlog
    rw [Real.log_prod hpos, Real.log_pow] at hlog
    simpa [Real.log_pow] using hlog
  -- `N/p ≤ ⌊N/p⌋ + 1`
  have hterm : ∀ p ∈ Nat.primesLE N,
      (N : ℝ) * (Real.log p / p) ≤ ((N / p : ℕ) : ℝ) * Real.log p + Real.log p := by
    intro p hp
    rw [Nat.mem_primesLE] at hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.2.pos
    have hlp : 0 ≤ Real.log p := Real.log_natCast_nonneg p
    have hlt : N < p * (N / p + 1) := Nat.lt_mul_div_succ N hp.2.pos
    have hlt' : (N : ℝ) ≤ p * (((N / p : ℕ) : ℝ) + 1) := by exact_mod_cast hlt.le
    have : (N : ℝ) / p ≤ ((N / p : ℕ) : ℝ) + 1 := by
      rw [div_le_iff₀ hp0]; linarith
    calc (N : ℝ) * (Real.log p / p) = (N / p) * Real.log p := by ring
      _ ≤ (((N / p : ℕ) : ℝ) + 1) * Real.log p := mul_le_mul_of_nonneg_right this hlp
      _ = _ := by ring
  have hsum : (N : ℝ) * S N ≤ N * Real.log N + Real.log 4 * N := by
    rw [S, Finset.mul_sum]
    calc ∑ p ∈ Nat.primesLE N, (N : ℝ) * (Real.log p / p)
        ≤ ∑ p ∈ Nat.primesLE N, (((N / p : ℕ) : ℝ) * Real.log p + Real.log p) :=
          Finset.sum_le_sum hterm
      _ = ∑ p ∈ Nat.primesLE N, ((N / p : ℕ) : ℝ) * Real.log p
            + ∑ p ∈ Nat.primesLE N, Real.log p := Finset.sum_add_distrib
      _ ≤ _ := add_le_add hfloor (sum_log_le N)
  have : (N : ℝ) * S N ≤ N * (Real.log N + Real.log 4) := by linarith
  exact le_of_mul_le_mul_left this hNpos

lemma T_nonneg (N : ℕ) : 0 ≤ T N := sum_nonneg fun p _ => inv_nonneg.2 (Nat.cast_nonneg p)

lemma primesLE_mono {a b : ℕ} (h : a ≤ b) : Nat.primesLE a ⊆ Nat.primesLE b := by
  intro p hp
  rw [Nat.mem_primesLE] at hp ⊢
  exact ⟨hp.1.trans h, hp.2⟩

/-- Split `∑_{p ≤ b}` at `a`. -/
lemma sum_primesLE_split {a b : ℕ} (h : a ≤ b) (f : ℕ → ℝ) :
    ∑ p ∈ Nat.primesLE b, f p =
      ∑ p ∈ Nat.primesLE a, f p + ∑ p ∈ (Nat.primesLE b).filter (fun p => a < p), f p := by
  rw [← Finset.sum_filter_add_sum_filter_not (Nat.primesLE b) (fun p => p ≤ a)]
  congr 1
  · congr 1
    ext p
    simp only [Finset.mem_filter, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨_, hp⟩, hpa⟩; exact ⟨hpa, hp⟩
    · rintro ⟨hpa, hp⟩; exact ⟨⟨hpa.trans h, hp⟩, hpa⟩
  · congr 1
    ext p
    simp only [Finset.mem_filter, not_le]

lemma T_mono {a b : ℕ} (h : a ≤ b) : T a ≤ T b :=
  Finset.sum_le_sum_of_subset_of_nonneg (primesLE_mono h)
    (fun p _ _ => inv_nonneg.2 (Nat.cast_nonneg p))

/-- One dyadic block: `T(2^(K+1)) − T(2^K) ≤ (S(2^(K+1)) − S(2^K)) / (K log 2)`. -/
lemma T_block (K : ℕ) (hK : 1 ≤ K) :
    T (2 ^ (K + 1)) - T (2 ^ K) ≤ (S (2 ^ (K + 1)) - S (2 ^ K)) / (K * Real.log 2) := by
  have hab : 2 ^ K ≤ 2 ^ (K + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ K)
  have hT := sum_primesLE_split hab (fun p => (p : ℝ)⁻¹)
  have hS := sum_primesLE_split hab (fun p => Real.log p / p)
  rw [T, T, hT, S, S, hS]
  simp only [add_sub_cancel_left]
  have hKL : (0 : ℝ) < K * Real.log 2 :=
    mul_pos (by exact_mod_cast hK) (Real.log_pos (by norm_num))
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun p hp => ?_
  simp only [Finset.mem_filter, Nat.mem_primesLE] at hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.1.2.pos
  have hlog : (K : ℝ) * Real.log 2 ≤ Real.log p := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hp.2.le)
  rw [le_div_iff₀ hKL, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right hlog hp0.le

lemma S_pow_two_le (K : ℕ) : S (2 ^ K) ≤ (K + 2) * Real.log 2 := by
  have := S_le (2 ^ K) (Nat.one_le_two_pow)
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  push_cast at this
  rw [Real.log_pow, h4] at this
  linarith

lemma primesLE_two : Nat.primesLE 2 = {2} := by decide

/-- The dyadic invariant: `T(2^(n+1)) − S(2^(n+1))/((n+1) log 2) ≤ H_n + 3 − 2/(n+1)`. -/
lemma dyadic_invariant (n : ℕ) :
    T (2 ^ (n + 1)) - S (2 ^ (n + 1)) / ((n + 1 : ℕ) * Real.log 2)
      ≤ (∑ i ∈ Finset.range n, ((i : ℝ) + 1)⁻¹) + 3 - 2 / ((n : ℝ) + 1) := by
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  induction n with
  | zero =>
    have hT : T 2 = 1 / 2 := by simp [T, primesLE_two]
    have := S_nonneg 2
    simp only [zero_add, pow_one, Finset.range_zero, Finset.sum_empty, Nat.cast_zero] at *
    rw [hT]
    have : 0 ≤ S 2 / Real.log 2 := by positivity
    norm_num
    linarith
  | succ n ih =>
    set K : ℕ := n + 1 with hKdef
    have hK : 1 ≤ K := Nat.le_add_left 1 n
    have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
    have hblock := T_block K hK
    have hSle := S_pow_two_le (K + 1)
    rw [Finset.sum_range_succ]
    have hK1 : ((K + 1 : ℕ) : ℝ) = (K : ℝ) + 1 := by push_cast; ring
    have hn1 : ((n : ℝ) + 1) = K := by rw [hKdef]; push_cast; ring
    have hn2 : (((n + 1 : ℕ) : ℝ) + 1) = (K : ℝ) + 1 := by rw [hKdef]
    rw [hn2]
    rw [hn1] at ih ⊢
    rw [hK1] at hSle ⊢
    set a := S (2 ^ (K + 1))
    set b := S (2 ^ K)
    -- key algebra
    have key : a / (K * Real.log 2) - a / ((K + 1) * Real.log 2)
        ≤ 1 / K + 2 / (K * (K + 1)) := by
      have e1 : a / (K * Real.log 2) - a / ((K + 1) * Real.log 2)
          = a / (Real.log 2 * (K * (K + 1))) := by
        field_simp; ring
      have e2 : (1 : ℝ) / K + 2 / (K * (K + 1))
          = ((K + 3) * Real.log 2) / (Real.log 2 * (K * (K + 1))) := by
        field_simp; ring
      rw [e1, e2]
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith
    have e3 : (2 : ℝ) / (K * (K + 1)) = 2 / K - 2 / (K + 1) := by
      field_simp; ring
    have hbdiv : (S (2 ^ (K + 1)) - S (2 ^ K)) / (K * Real.log 2)
        = a / (K * Real.log 2) - b / (K * Real.log 2) := by rw [sub_div]
    rw [hbdiv] at hblock
    have e4 : (1 : ℝ) / K = (K : ℝ)⁻¹ := one_div _
    linarith [key, e3]

/-- **Mertens 2, upper bound**: `∑_{p ≤ x} 1/p ≤ log log x + 8`. -/
theorem sum_inv_le (x : ℕ) (hx : 2 ≤ x) :
    ∑ p ∈ (Finset.Iic x).filter Nat.Prime, (p : ℝ)⁻¹ ≤ Real.log (Real.log x) + mertensB := by
  rw [iic_filter_prime, mertensB]
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL2 : (1 : ℝ) / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hL1 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  set n := Nat.log 2 x with hn
  have hn1 : 1 ≤ n := Nat.le_log_of_pow_le (by norm_num) (by simpa using hx)
  have hxlt : x < 2 ^ (n + 1) := Nat.lt_pow_succ_log_self (by norm_num) x
  have hpow : 2 ^ n ≤ x := Nat.pow_log_le_self 2 (by omega)
  have hTx : T x ≤ T (2 ^ (n + 1)) := T_mono hxlt.le
  have hinv := dyadic_invariant n
  have hS := S_pow_two_le (n + 1)
  have hnpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hSdiv : S (2 ^ (n + 1)) / ((n + 1 : ℕ) * Real.log 2) ≤ 1 + 2 / ((n : ℝ) + 1) := by
    push_cast at hS ⊢
    rw [div_le_iff₀ (by positivity)]
    have : (1 + 2 / ((n : ℝ) + 1)) * (((n : ℝ) + 1) * Real.log 2) = ((n : ℝ) + 1 + 2) * Real.log 2 := by
      field_simp
    rw [this]; linarith
  -- harmonic bound
  have hH : (∑ i ∈ Finset.range n, ((i : ℝ) + 1)⁻¹) ≤ 1 + Real.log n := by
    have := harmonic_le_one_add_log n
    have e : ((harmonic n : ℚ) : ℝ) = ∑ i ∈ Finset.range n, ((i : ℝ) + 1)⁻¹ := by
      simp [harmonic]
    rw [← e]; exact this
  -- `n ≤ 2 log x`
  have hx0 : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have hlogx : (n : ℝ) * Real.log 2 ≤ Real.log x := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hpow)
  have hnpos' : (0 : ℝ) < n := by exact_mod_cast hn1
  have hlogxpos : 0 < Real.log x := by nlinarith
  have hn2 : (n : ℝ) ≤ 2 * Real.log x := by nlinarith
  have hlogn : Real.log n ≤ Real.log 2 + Real.log (Real.log x) := by
    rw [← Real.log_mul (by norm_num) hlogxpos.ne']
    exact Real.log_le_log hnpos' hn2
  show T x ≤ _
  linarith

lemma one_sub_inv_pos {p : ℕ} (hp : p.Prime) : 0 < 1 - (p : ℝ)⁻¹ := by
  have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have : (p : ℝ)⁻¹ ≤ 1 / 2 := by rw [inv_eq_one_div]; gcongr
  linarith

/-- Telescoping: `∑_{2 ≤ n < m+2} (1/(n−1) − 1/n) = 1 − 1/(m+1)`. -/
lemma telescope (m : ℕ) :
    ∑ n ∈ Finset.Ico 2 (m + 2), (((n : ℝ) - 1)⁻¹ - (n : ℝ)⁻¹) = 1 - ((m : ℝ) + 1)⁻¹ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show m + 1 + 2 = (m + 2) + 1 by ring, Finset.sum_Ico_succ_top (by omega), ih]
    push_cast
    have : ((m : ℝ) + 2 - 1) = (m : ℝ) + 1 := by ring
    rw [this]; ring

lemma sum_inv_pred_le (y : ℕ) (hy : 1 ≤ y) :
    ∑ p ∈ Nat.primesLE y, ((((p : ℝ) - 1)⁻¹ - (p : ℝ)⁻¹)) ≤ 1 := by
  have hsub : Nat.primesLE y ⊆ Finset.Ico 2 ((y - 1) + 2) := by
    intro p hp
    rw [Nat.mem_primesLE] at hp
    have := hp.2.two_le
    simp only [Finset.mem_Ico]; omega
  have hnn : ∀ n ∈ Finset.Ico 2 ((y - 1) + 2), n ∉ Nat.primesLE y →
      0 ≤ (((n : ℝ) - 1)⁻¹ - (n : ℝ)⁻¹) := by
    intro n hn _
    simp only [Finset.mem_Ico] at hn
    have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn.1
    rw [sub_nonneg]
    exact inv_anti₀ (by linarith) (by linarith)
  calc _ ≤ ∑ n ∈ Finset.Ico 2 ((y - 1) + 2), (((n : ℝ) - 1)⁻¹ - (n : ℝ)⁻¹) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub hnn
    _ = 1 - (((y - 1 : ℕ) : ℝ) + 1)⁻¹ := telescope _
    _ ≤ 1 := by
        have : (0 : ℝ) ≤ (((y - 1 : ℕ) : ℝ) + 1)⁻¹ := by positivity
        linarith

/-- `∏_{p ≤ y} (1 − 1/p)⁻¹ ≤ e⁹ log y` (Mertens 3, upper). -/
theorem prod_inv_one_sub_le (y : ℕ) (hy : 2 ≤ y) :
    ∏ p ∈ (Finset.Iic y).filter Nat.Prime, (1 - (p : ℝ)⁻¹)⁻¹ ≤ mertensC * Real.log y := by
  rw [iic_filter_prime, mertensC]
  have hfac : ∀ p ∈ Nat.primesLE y,
      (1 - (p : ℝ)⁻¹)⁻¹ ≤ Real.exp ((((p : ℝ) - 1)⁻¹ - (p : ℝ)⁻¹) + (p : ℝ)⁻¹) := by
    intro p hp
    rw [Nat.mem_primesLE] at hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.2.two_le
    have e : (1 - (p : ℝ)⁻¹)⁻¹ = ((p : ℝ) - 1)⁻¹ + 1 := by
      field_simp
      have : (p : ℝ) - 1 ≠ 0 := by linarith
      field_simp
      ring
    rw [e, sub_add_cancel]
    exact Real.add_one_le_exp _
  have hprod := Finset.prod_le_prod₀ (fun p hp => (inv_pos.2 (one_sub_inv_pos
    ((Nat.mem_primesLE.1 hp).2))).le) hfac
  rw [← Real.exp_sum, Finset.sum_add_distrib] at hprod
  have h1 := sum_inv_pred_le y (by omega)
  have h2 := sum_inv_le y hy
  rw [iic_filter_prime, mertensB] at h2
  have hlogy : 0 < Real.log y := Real.log_pos (by exact_mod_cast (by omega : 1 < y))
  calc _ ≤ _ := hprod
    _ ≤ Real.exp (9 + Real.log (Real.log y)) := Real.exp_le_exp.2 (by linarith)
    _ = Real.exp 9 * Real.log y := by rw [Real.exp_add, Real.exp_log hlogy]

/-- The completely multiplicative `n ↦ 1/n`. -/
noncomputable def invHom : ℕ →* ℝ where
  toFun n := (n : ℝ)⁻¹
  map_one' := by simp
  map_mul' m n := by push_cast; rw [mul_inv]

/-- `log (z+1) ≤ ∏_{p ≤ z} (1 − 1/p)⁻¹` (Euler product over smooth numbers ≥ harmonic sum). -/
theorem log_le_prod_inv_one_sub (z : ℕ) :
    Real.log ((z : ℝ) + 1) ≤ ∏ p ∈ Nat.primesLE z, (1 - (p : ℝ)⁻¹)⁻¹ := by
  have hf : ∀ {p : ℕ}, p.Prime → ‖invHom p‖ < 1 := by
    intro p hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    simp only [invHom, MonoidHom.coe_mk, OneHom.coe_mk, norm_inv, Real.norm_natCast]
    exact inv_lt_one_of_one_lt₀ (by linarith)
  have hs := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    hf (z + 1)).2
  have hprod : ∏ p ∈ (z + 1).primesBelow, (1 - invHom p)⁻¹
      = ∏ p ∈ Nat.primesLE z, (1 - (p : ℝ)⁻¹)⁻¹ := rfl
  rw [hprod] at hs
  classical
  have hle := sum_le_hasSum ((Finset.Ico 1 (z + 1)).subtype (fun m => m ∈ (z + 1).smoothNumbers))
    (fun m _ => by simp only [invHom, MonoidHom.coe_mk, OneHom.coe_mk]; positivity) hs
  rw [Finset.sum_subtype_eq_sum_filter (f := fun m => invHom m)] at hle
  have hfilt : (Finset.Ico 1 (z + 1)).filter (fun m => m ∈ (z + 1).smoothNumbers)
      = Finset.Ico 1 (z + 1) := by
    apply Finset.filter_true_of_mem
    intro m hm
    simp only [Finset.mem_Ico] at hm
    exact Nat.mem_smoothNumbers_of_lt (by omega) hm.2
  rw [hfilt, Finset.sum_Ico_eq_sum_range] at hle
  simp only [invHom, MonoidHom.coe_mk, OneHom.coe_mk, add_tsub_cancel_right] at hle
  have hH := log_add_one_le_harmonic z
  have e : ((harmonic z : ℚ) : ℝ) = ∑ k ∈ Finset.range z, ((1 + k : ℕ) : ℝ)⁻¹ := by
    simp [harmonic, add_comm]
  push_cast at hH
  rw [e] at hH
  exact hH.trans hle

lemma prod_primesLE_split {a b : ℕ} (h : a ≤ b) (f : ℕ → ℝ) :
    ∏ p ∈ Nat.primesLE b, f p =
      (∏ p ∈ Nat.primesLE a, f p) * ∏ p ∈ (Nat.primesLE b).filter (fun p => a < p), f p := by
  rw [← Finset.prod_filter_mul_prod_filter_not (Nat.primesLE b) (fun p => p ≤ a)]
  congr 1
  · congr 1
    ext p
    simp only [Finset.mem_filter, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨_, hp⟩, hpa⟩; exact ⟨hpa, hp⟩
    · rintro ⟨hpa, hp⟩; exact ⟨⟨hpa.trans h, hp⟩, hpa⟩
  · congr 1
    ext p
    simp only [Finset.mem_filter, not_le]

/-- **Medium-prime product**: `∏_{y < p ≤ z} (1 − 1/p) ≤ e⁹ · log y / log z`. -/
theorem prod_one_sub_inv_le (y z : ℕ) (hy : 2 ≤ y) (hyz : y ≤ z) :
    ∏ p ∈ (Finset.Ioc y z).filter Nat.Prime, (1 - (p : ℝ)⁻¹)
      ≤ mertensC * Real.log y / Real.log z := by
  have hset : (Finset.Ioc y z).filter Nat.Prime = (Nat.primesLE z).filter (fun p => y < p) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ioc, Nat.mem_primesLE]; tauto
  rw [hset]
  set Q := ∏ p ∈ (Nat.primesLE z).filter (fun p => y < p), (1 - (p : ℝ)⁻¹)
  set A := ∏ p ∈ Nat.primesLE y, (1 - (p : ℝ)⁻¹)
  have hApos : 0 < A := Finset.prod_pos fun p hp => one_sub_inv_pos (Nat.mem_primesLE.1 hp).2
  have hB := prod_primesLE_split hyz (fun p => 1 - (p : ℝ)⁻¹)
  have hBpos : 0 < ∏ p ∈ Nat.primesLE z, (1 - (p : ℝ)⁻¹) :=
    Finset.prod_pos fun p hp => one_sub_inv_pos (Nat.mem_primesLE.1 hp).2
  -- upper bound for `A⁻¹`
  have hAinv : A⁻¹ ≤ mertensC * Real.log y := by
    have := prod_inv_one_sub_le y hy
    rw [iic_filter_prime, Finset.prod_inv_distrib] at this
    exact this
  -- lower bound for `B⁻¹`
  have hBinv : Real.log z ≤ (∏ p ∈ Nat.primesLE z, (1 - (p : ℝ)⁻¹))⁻¹ := by
    have := log_le_prod_inv_one_sub z
    rw [Finset.prod_inv_distrib] at this
    have hz : (0 : ℝ) < z := by exact_mod_cast (by omega : 0 < z)
    exact (Real.log_le_log hz (by linarith)).trans this
  have hlogz : 0 < Real.log z := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  rw [hB] at hBinv hBpos
  have hQpos : 0 < Q := by
    rcases (mul_pos_iff.1 hBpos) with h | h
    · exact h.2
    · exact absurd h.1 (not_lt.2 hApos.le)
  rw [mul_inv] at hBinv
  -- `log z ≤ A⁻¹ Q⁻¹ ≤ C log y / Q`
  rw [le_div_iff₀ hlogz]
  have h1 : Real.log z * Q ≤ A⁻¹ * Q⁻¹ * Q := mul_le_mul_of_nonneg_right hBinv hQpos.le
  rw [mul_assoc, inv_mul_cancel₀ hQpos.ne', mul_one] at h1
  have h2 : Q * Real.log z ≤ A⁻¹ := by linarith
  linarith

end LonelyRunnerMertens

end
