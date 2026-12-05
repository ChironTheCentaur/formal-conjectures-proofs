module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Real.Pi.Leibniz
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.SumTwoSquares
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Tactic

/-!
# Erdős Problem 399 (Variants)

We prove two classical variants of Erdős Problem 399:

1. `Erdos399.erdos_399.variants.sum_two_squares` (Erdős–Obláth 1937 + Breusch 1932):
   The only solutions to `n ! = x ^ 2 + y ^ 2` with `1 < x * y` are
   `6 ! = 12 ^ 2 + 24 ^ 2 = 24 ^ 2 + 12 ^ 2`.
2. `Erdos399.erdos_399.variants.pollack_shapiro` (Pollack–Shapiro 1973):
   There are no natural numbers `n, x` with `n ! + 1 = x ^ 4`.
-/

set_option autoImplicit false

@[expose] public section

open Nat hiding log
open Finset Real ArithmeticFunction
open scoped Chebyshev Nat.Prime

namespace Erdos399

section SharedMachinery

/-! ### Elementary numerical bounds on logarithms -/

private lemma log_two_lo : (0.69314718 : ℝ) < Real.log 2 :=
  lt_trans (by norm_num) Real.log_two_gt_d9

private lemma log_two_hi : Real.log 2 < (0.69314719 : ℝ) :=
  lt_trans Real.log_two_lt_d9 (by norm_num)

private lemma log_pow_lt_of_nat {a b c d : ℕ} (ha : 0 < a)
    (h : a ^ b < c ^ d) : (b : ℝ) * Real.log a < (d : ℝ) * Real.log c := by
  have h1 : ((a : ℝ) ^ b) < ((c : ℝ) ^ d) := by exact_mod_cast h
  have h2 : Real.log ((a : ℝ) ^ b) < Real.log ((c : ℝ) ^ d) :=
    Real.log_lt_log (by positivity) h1
  simpa [Real.log_pow] using h2

private lemma log_three_lo : (19 : ℝ) / 12 * Real.log 2 < Real.log 3 := by
  have h := log_pow_lt_of_nat (a := 2) (b := 19) (c := 3) (d := 12)
    (by norm_num) (by norm_num)
  norm_num at h
  linarith

private lemma log_three_hi : Real.log 3 < (8 : ℝ) / 5 * Real.log 2 := by
  have h := log_pow_lt_of_nat (a := 3) (b := 5) (c := 2) (d := 8)
    (by norm_num) (by norm_num)
  norm_num at h
  linarith

private lemma log_five_lo : (30 : ℝ) / 13 * Real.log 2 < Real.log 5 := by
  have h := log_pow_lt_of_nat (a := 2) (b := 30) (c := 5) (d := 13)
    (by norm_num) (by norm_num)
  norm_num at h
  linarith

private lemma log_five_hi : Real.log 5 < (7 : ℝ) / 3 * Real.log 2 := by
  have h := log_pow_lt_of_nat (a := 5) (b := 3) (c := 2) (d := 7)
    (by norm_num) (by norm_num)
  norm_num at h
  linarith

private lemma log_seven_lo : (14 : ℝ) / 5 * Real.log 2 < Real.log 7 := by
  have h := log_pow_lt_of_nat (a := 2) (b := 14) (c := 7) (d := 5)
    (by norm_num) (by norm_num)
  norm_num at h
  linarith

private lemma log_seven_hi : Real.log 7 < (31 : ℝ) / 11 * Real.log 2 := by
  have h := log_pow_lt_of_nat (a := 7) (b := 11) (c := 2) (d := 31)
    (by norm_num) (by norm_num)
  norm_num at h
  linarith

private lemma log_eleven_lo : (38 : ℝ) / 11 * Real.log 2 < Real.log 11 := by
  have h := log_pow_lt_of_nat (a := 2) (b := 38) (c := 11) (d := 11)
    (by norm_num) (by norm_num)
  norm_num at h
  linarith

private lemma log_thirteen_hi : Real.log 13 < (26 : ℝ) / 7 * Real.log 2 := by
  have h := log_pow_lt_of_nat (a := 13) (b := 7) (c := 2) (d := 26)
    (by norm_num) (by norm_num)
  norm_num at h
  linarith

private lemma log_six_eq : Real.log 6 = Real.log 2 + Real.log 3 := by
  rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]

private lemma log_thirty_eq : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
  rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num,
    Real.log_mul (by norm_num) (by norm_num),
    Real.log_mul (by norm_num) (by norm_num)]

/-- Chebyshev constant `A = log(2)/2 + log(3)/3 + log(5)/5 - log(30)/30`. -/
private noncomputable def chebA : ℝ :=
  Real.log 2 / 2 + Real.log 3 / 3 + Real.log 5 / 5 - Real.log 30 / 30

private lemma chebA_eq :
    chebA = 7 / 15 * Real.log 2 + 3 / 10 * Real.log 3 + 1 / 6 * Real.log 5 := by
  unfold chebA
  rw [log_thirty_eq]
  ring

private lemma chebA_lo : (0.9193 : ℝ) < chebA := by
  rw [chebA_eq]
  have h2 := log_two_lo
  have h3 := log_three_lo
  have h5 := log_five_lo
  linarith

private lemma chebA_hi : chebA < (0.9258 : ℝ) := by
  rw [chebA_eq]
  have h2 := log_two_hi
  have h3 := log_three_hi
  have h5 := log_five_hi
  linarith

/-! ### Elementary upper bounds on `log x` and `(log x)^2` via `x^(1/4)` -/

private lemma log_le_linear_rpow_quarter {x : ℝ} (hx : 1 ≤ x) {c : ℝ} (hc : 0 < c) :
    Real.log x ≤ 4 * (Real.log c - 1) + (4 / c) * (x ^ ((1 : ℝ) / 4)) := by
  have hx0 : 0 < x := by linarith
  have ht0 : 0 < x ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hx0 _
  have hlog : Real.log x = 4 * Real.log (x ^ ((1 : ℝ) / 4)) := by
    rw [Real.log_rpow hx0]; ring
  have hsub : Real.log ((x ^ ((1 : ℝ) / 4)) / c) ≤ (x ^ ((1 : ℝ) / 4)) / c - 1 :=
    Real.log_le_sub_one_of_pos (div_pos ht0 hc)
  rw [Real.log_div ht0.ne' hc.ne'] at hsub
  rw [hlog]
  have : (4 / c) * (x ^ ((1 : ℝ) / 4)) = 4 * ((x ^ ((1 : ℝ) / 4)) / c) := by ring
  linarith

private lemma rpow_quarter_sq {x : ℝ} (hx : 0 ≤ x) :
    (x ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt x := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

private lemma log_le_c8 {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ 4.5 + 0.5 * x ^ ((1 : ℝ) / 4) := by
  have h := log_le_linear_rpow_quarter hx (c := 8) (by norm_num)
  have hl8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]; norm_num
  rw [hl8] at h
  linarith [log_two_hi]

private lemma log_sq_le_c8 {x : ℝ} (hx : 1 ≤ x) :
    (Real.log x) ^ 2 ≤ 40.5 + 0.5 * Real.sqrt x := by
  have h1 := log_le_c8 hx
  have hnn : 0 ≤ Real.log x := Real.log_nonneg hx
  have hsq : (Real.log x) ^ 2 ≤ (4.5 + 0.5 * x ^ ((1 : ℝ) / 4)) ^ 2 :=
    sq_le_sq' (by linarith) h1
  have h2ab : (4.5 + 0.5 * x ^ ((1 : ℝ) / 4)) ^ 2 ≤
      2 * (4.5 : ℝ) ^ 2 + 2 * (0.5 * x ^ ((1 : ℝ) / 4)) ^ 2 := by
    nlinarith [sq_nonneg (4.5 - 0.5 * x ^ ((1 : ℝ) / 4))]
  have hq : (x ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt x := rpow_quarter_sq (by linarith)
  nlinarith

/-! ### Stirling-free elementary bounds on `T(x) = log(⌊x⌋₊!)` -/

private noncomputable def T (x : ℝ) : ℝ :=
  ∑ k ∈ Ioc 0 ⌊x⌋₊, Real.log k

private lemma T_nat_bounds {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * Real.log n - n + 1 ≤ T n ∧ T n ≤ ((n : ℝ) + 1) * Real.log n - n + 1 := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp [T]
  | succ m hm ih =>
    have hm_pos : (0 : ℝ) < m := by positivity
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hstep : T ((m + 1 : ℕ) : ℝ) = T (m : ℝ) + Real.log ((m : ℝ) + 1) := by
      simp only [T, Nat.floor_natCast]
      rw [show Ioc 0 (m + 1) = insert (m + 1) (Ioc 0 m) by
        ext k; simp only [mem_Ioc, mem_insert]; omega]
      rw [sum_insert (by simp)]
      push_cast
      ring
    have hlog_ub : Real.log (((m : ℝ) + 1) / m) ≤ 1 / (m : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (div_pos hm1_pos hm_pos)
      have heq : ((m : ℝ) + 1) / m - 1 = 1 / m := by field_simp; ring
      linarith
    have hlog_lb : 1 / ((m : ℝ) + 1) ≤ Real.log (((m : ℝ) + 1) / m) := by
      have h := Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
      rw [Real.log_div hm_pos.ne' hm1_pos.ne'] at h
      rw [Real.log_div hm1_pos.ne' hm_pos.ne']
      have heq : (m : ℝ) / ((m : ℝ) + 1) - 1 = -(1 / ((m : ℝ) + 1)) := by field_simp; ring
      linarith
    have hdiff_ub : (m : ℝ) * (Real.log ((m : ℝ) + 1) - Real.log m) ≤ 1 := by
      rw [← Real.log_div hm1_pos.ne' hm_pos.ne']
      calc (m : ℝ) * Real.log (((m : ℝ) + 1) / m)
          ≤ (m : ℝ) * (1 / m) := by gcongr
        _ = 1 := by field_simp
    have hdiff_lb : 1 ≤ ((m : ℝ) + 1) * (Real.log ((m : ℝ) + 1) - Real.log m) := by
      rw [← Real.log_div hm1_pos.ne' hm_pos.ne']
      calc (1 : ℝ) = ((m : ℝ) + 1) * (1 / ((m : ℝ) + 1)) := by field_simp
        _ ≤ ((m : ℝ) + 1) * Real.log (((m : ℝ) + 1) / m) := by gcongr
    rw [hstep]
    push_cast
    constructor <;> linarith [ih.1, ih.2]

private lemma T_bounds {x : ℝ} (hx : 1 ≤ x) :
    x * Real.log x - x - Real.log x + 1 ≤ T x ∧ T x ≤ x * Real.log x - x + Real.log x + 1 := by
  set n := ⌊x⌋₊
  have hn1 : 1 ≤ n := (Nat.one_le_floor_iff x).mpr hx
  have hn_le : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hx_lt : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  have hn_pos : (0 : ℝ) < n := by positivity
  have hx_pos : (0 : ℝ) < x := by positivity
  have hT_eq : T x = T n := by simp [T, n]
  rw [hT_eq]
  obtain ⟨hlo, hhi⟩ := T_nat_bounds hn1
  have hlog_n_le : Real.log n ≤ Real.log x := Real.log_le_log hn_pos hn_le
  have h1 : (n : ℝ) * Real.log n - n ≤ x * Real.log x - x := by
    have hln : 1 - (n : ℝ) / x ≤ Real.log (x / n) := by
      have h := Real.log_le_sub_one_of_pos (div_pos hn_pos hx_pos)
      rw [Real.log_div hn_pos.ne' hx_pos.ne'] at h
      rw [Real.log_div hx_pos.ne' hn_pos.ne']
      linarith
    have hmul : x * (1 - (n : ℝ) / x) ≤ x * Real.log (x / n) := by gcongr
    have hmul' : x - n ≤ x * (Real.log x - Real.log n) := by
      rw [Real.log_div hx_pos.ne' hn_pos.ne'] at hmul
      have : x * (1 - (n : ℝ) / x) = x - n := by field_simp
      linarith
    have hlogn_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
    nlinarith
  have h2 : (x * Real.log x - x) - ((n : ℝ) * Real.log n - n) ≤ Real.log x := by
    have hln : Real.log (x / n) ≤ x / n - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hx_pos hn_pos)
    have hmul : (n : ℝ) * Real.log (x / n) ≤ (n : ℝ) * (x / n - 1) := by gcongr
    have hmul' : (n : ℝ) * (Real.log x - Real.log n) ≤ x - n := by
      rw [Real.log_div hx_pos.ne' hn_pos.ne'] at hmul
      have : (n : ℝ) * (x / n - 1) = x - n := by field_simp
      linarith
    have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg hx
    nlinarith
  constructor <;> linarith

/-! ### Divisor-sum identity for `T(x)` and `U(x)` -/

private lemma floor_div_nat_eq {x : ℝ} (hx : 0 ≤ x) {d : ℕ} (hd : 0 < d) :
    ⌊x / (d : ℝ)⌋₊ = ⌊x⌋₊ / d := by
  have hd_pos : (0 : ℝ) < d := by positivity
  rw [Nat.floor_eq_iff (div_nonneg hx hd_pos.le)]
  constructor
  · rw [le_div_iff₀ hd_pos]
    have h1 : ((⌊x⌋₊ / d * d : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self ⌊x⌋₊ d
    push_cast at h1
    linarith [Nat.floor_le hx]
  · rw [div_lt_iff₀ hd_pos]
    have h2 : (⌊x⌋₊ : ℝ) + 1 ≤ ((⌊x⌋₊ / d * d + d : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_div_mul_add (a := ⌊x⌋₊) hd
    push_cast at h2
    linarith [Nat.lt_floor_add_one x]

private lemma T_eq_sum_vonMangoldt (x : ℝ) :
    T x = ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n * (⌊x⌋₊ / n : ℕ) := by
  unfold T
  have h1 : ∑ k ∈ Ioc 0 ⌊x⌋₊, Real.log k = ∑ k ∈ Ioc 0 ⌊x⌋₊, ∑ d ∈ k.divisors, Λ d := by
    refine sum_congr rfl fun k _ ↦ ?_
    exact ArithmeticFunction.vonMangoldt_sum.symm
  rw [h1]
  have hswap :
      ∑ k ∈ Ioc 0 ⌊x⌋₊, ∑ d ∈ k.divisors, Λ d =
      ∑ d ∈ Ioc 0 ⌊x⌋₊, ∑ k ∈ (Ioc 0 ⌊x⌋₊).filter (fun k ↦ d ∣ k), Λ d := by
    trans ∑ k ∈ Ioc 0 ⌊x⌋₊, ∑ d ∈ Ioc 0 ⌊x⌋₊, if d ∣ k then Λ d else 0
    · refine sum_congr rfl fun k hk ↦ ?_
      rw [← sum_filter]
      refine sum_congr ?_ fun _ _ ↦ rfl
      ext d
      simp only [Nat.mem_divisors, mem_filter, mem_Ioc] at hk ⊢
      constructor
      · rintro ⟨hdk, _⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hdk hk.1, (Nat.le_of_dvd hk.1 hdk).trans hk.2⟩, hdk⟩
      · rintro ⟨_, hdk⟩
        exact ⟨hdk, hk.1.ne'⟩
    · rw [sum_comm]
      refine sum_congr rfl fun d _ ↦ by rw [sum_filter]
  rw [hswap]
  refine sum_congr rfl fun d hd ↦ ?_
  rw [sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  simp only [mem_Ioc] at hd
  have hcard : ((Ioc 0 ⌊x⌋₊).filter (fun k ↦ d ∣ k)).card = ⌊x⌋₊ / d := by
    have hbij : ((Ioc 0 ⌊x⌋₊).filter (fun k ↦ d ∣ k)) = (Ioc 0 (⌊x⌋₊ / d)).image (fun m ↦ d * m) := by
      ext k
      simp only [mem_filter, mem_Ioc, mem_image]
      constructor
      · rintro ⟨⟨hk0, hkx⟩, ⟨m, rfl⟩⟩
        exact ⟨m, ⟨Nat.pos_of_mul_pos_left hk0,
          (Nat.le_div_iff_mul_le hd.1).mpr (by rw [mul_comm]; exact hkx)⟩, rfl⟩
      · rintro ⟨m, ⟨hm0, hmx⟩, rfl⟩
        exact ⟨⟨Nat.mul_pos hd.1 hm0, by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd.1).mp hmx⟩,
          dvd_mul_right d m⟩
    rw [hbij, card_image_of_injective _ (fun a b hab ↦ mul_left_cancel₀ hd.1.ne' hab), Nat.card_Ioc]
    simp
  exact_mod_cast hcard

private lemma T_div_eq_sum_vonMangoldt {x : ℝ} (hx : 0 ≤ x) {d : ℕ} (hd : 0 < d) :
    T (x / (d : ℝ)) = ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n * ((⌊x⌋₊ / n) / d : ℕ) := by
  rw [T_eq_sum_vonMangoldt (x / (d : ℝ)), floor_div_nat_eq hx hd]
  have hswap : ∀ n, ⌊x⌋₊ / d / n = ⌊x⌋₊ / n / d := fun n ↦ by
    rw [Nat.div_div_eq_div_mul, mul_comm, ← Nat.div_div_eq_div_mul]
  simp_rw [hswap]
  exact Finset.sum_subset (Ioc_subset_Ioc_right (Nat.div_le_self _ _)) fun n hn hnot ↦ by
    simp only [mem_Ioc] at hn hnot
    have hlt : ⌊x⌋₊ / d < n := by omega
    have hzero : ⌊x⌋₊ / n / d = 0 := by
      rw [← hswap]
      exact Nat.div_eq_of_lt hlt
    simp [hzero]

private def chebH (t : ℕ) : ℤ :=
  (t : ℤ) - (t / 2 : ℕ) - (t / 3 : ℕ) - (t / 5 : ℕ) + (t / 30 : ℕ)

private lemma chebH_periodic (t : ℕ) : chebH (t + 30) = chebH t := by
  unfold chebH
  omega

private lemma chebH_add_mul_30 (r k : ℕ) : chebH (r + 30 * k) = chebH r := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show r + 30 * (k + 1) = (r + 30 * k) + 30 by ring, chebH_periodic, ih]

private lemma chebH_bounds (t : ℕ) : 0 ≤ chebH t ∧ chebH t ≤ 1 := by
  have hmod : chebH t = chebH (t % 30) := by
    conv_lhs => rw [← Nat.mod_add_div t 30]
    exact chebH_add_mul_30 (t % 30) (t / 30)
  rw [hmod]
  have hr : t % 30 < 30 := Nat.mod_lt t (by norm_num)
  generalize t % 30 = r at hr
  unfold chebH
  omega

private lemma chebH_eq_one_of_lt_six {t : ℕ} (ht1 : 1 ≤ t) (ht6 : t < 6) : chebH t = 1 := by
  unfold chebH
  omega

private noncomputable def U (x : ℝ) : ℝ :=
  T x - T (x / 2) - T (x / 3) - T (x / 5) + T (x / 30)

private lemma U_eq_sum_chebH {x : ℝ} (hx : 0 ≤ x) :
    U x = ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n * (chebH (⌊x⌋₊ / n) : ℝ) := by
  have h2 := T_div_eq_sum_vonMangoldt hx (d := 2) (by norm_num)
  have h3 := T_div_eq_sum_vonMangoldt hx (d := 3) (by norm_num)
  have h5 := T_div_eq_sum_vonMangoldt hx (d := 5) (by norm_num)
  have h30 := T_div_eq_sum_vonMangoldt hx (d := 30) (by norm_num)
  norm_num at h2 h3 h5 h30
  unfold U
  rw [T_eq_sum_vonMangoldt, h2, h3, h5, h30]
  simp only [← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun n _ ↦ ?_
  simp only [chebH, Int.cast_add, Int.cast_sub, Int.cast_natCast]
  ring

private lemma U_div2_eq_sum_chebH {x : ℝ} (hx : 0 ≤ x) :
    U (x / 2) = ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n * (chebH ((⌊x⌋₊ / n) / 2) : ℝ) := by
  have hx2 : 0 ≤ x / 2 := by linarith
  rw [U_eq_sum_chebH hx2]
  have hfl : ⌊x / 2⌋₊ = ⌊x⌋₊ / 2 := by
    simpa using floor_div_nat_eq hx (d := 2) (by norm_num)
  rw [hfl]
  have hswap : ∀ n, ⌊x⌋₊ / 2 / n = ⌊x⌋₊ / n / 2 := fun n ↦ by
    rw [Nat.div_div_eq_div_mul, mul_comm, ← Nat.div_div_eq_div_mul]
  simp_rw [hswap]
  exact Finset.sum_subset (Ioc_subset_Ioc_right (Nat.div_le_self _ _)) fun n hn hnot ↦ by
    simp only [mem_Ioc] at hn hnot
    have hlt : ⌊x⌋₊ / 2 < n := by omega
    have hzero : ⌊x⌋₊ / n / 2 = 0 := by
      rw [← hswap]
      exact Nat.div_eq_of_lt hlt
    simp [hzero, chebH]

private lemma U_bounds {x : ℝ} (hx : 30 ≤ x) :
    chebA * x - 5 * Real.log x - 1 ≤ U x ∧ U x ≤ chebA * x + 5 * Real.log x - 1 := by
  have hx1 : 1 ≤ x := by linarith
  have hx2 : 1 ≤ x / 2 := by linarith
  have hx3 : 1 ≤ x / 3 := by linarith
  have hx5 : 1 ≤ x / 5 := by linarith
  have hx30 : 1 ≤ x / 30 := by linarith
  obtain ⟨h1l, h1u⟩ := T_bounds hx1
  obtain ⟨h2l, h2u⟩ := T_bounds hx2
  obtain ⟨h3l, h3u⟩ := T_bounds hx3
  obtain ⟨h5l, h5u⟩ := T_bounds hx5
  obtain ⟨h30l, h30u⟩ := T_bounds hx30
  have hl2 : Real.log (x / 2) = Real.log x - Real.log 2 :=
    Real.log_div (by linarith) (by norm_num)
  have hl3 : Real.log (x / 3) = Real.log x - Real.log 3 :=
    Real.log_div (by linarith) (by norm_num)
  have hl5 : Real.log (x / 5) = Real.log x - Real.log 5 :=
    Real.log_div (by linarith) (by norm_num)
  have hl30 : Real.log (x / 30) = Real.log x - Real.log 30 :=
    Real.log_div (by linarith) (by norm_num)
  have hlog_pos2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog_pos3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hlog_pos5 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have hlog_pos30 : 0 ≤ Real.log 30 := Real.log_nonneg (by norm_num)
  rw [hl2] at h2l h2u
  rw [hl3] at h3l h3u
  rw [hl5] at h5l h5u
  rw [hl30] at h30l h30u
  unfold U chebA
  constructor <;> linarith

private lemma psi_sub_psi_div_six_le_U {x : ℝ} (hx : 0 ≤ x) :
    ψ x - ψ (x / 6) ≤ U x := by
  rw [U_eq_sum_chebH hx]
  unfold Chebyshev.psi
  have hfl6 : ⌊x / 6⌋₊ = ⌊x⌋₊ / 6 := by
    simpa using floor_div_nat_eq hx (d := 6) (by norm_num)
  rw [hfl6]
  have hsub : Ioc 0 (⌊x⌋₊ / 6) ⊆ Ioc 0 ⌊x⌋₊ := Ioc_subset_Ioc_right (Nat.div_le_self _ _)
  rw [← sum_sdiff hsub, add_sub_cancel_right]
  calc ∑ n ∈ Ioc 0 ⌊x⌋₊ \ Ioc 0 (⌊x⌋₊ / 6), Λ n
      = ∑ n ∈ Ioc 0 ⌊x⌋₊ \ Ioc 0 (⌊x⌋₊ / 6), Λ n * (chebH (⌊x⌋₊ / n) : ℝ) := by
        refine sum_congr rfl fun n hn ↦ ?_
        simp only [mem_sdiff, mem_Ioc] at hn
        have hgt : ⌊x⌋₊ / 6 < n := by omega
        have hge1 : 1 ≤ ⌊x⌋₊ / n := Nat.div_pos hn.1.2 hn.1.1
        have hlt6 : ⌊x⌋₊ / n < 6 := by
          rw [Nat.div_lt_iff_lt_mul hn.1.1]
          have := Nat.lt_div_mul_add (a := ⌊x⌋₊) (b := 6) (by norm_num)
          omega
        rw [chebH_eq_one_of_lt_six hge1 hlt6]
        simp
    _ ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n * (chebH (⌊x⌋₊ / n) : ℝ) := by
        refine sum_le_sum_of_subset_of_nonneg sdiff_subset fun n _ _ ↦ ?_
        have hnn : (0 : ℝ) ≤ (chebH (⌊x⌋₊ / n) : ℝ) := by exact_mod_cast (chebH_bounds _).1
        exact mul_nonneg vonMangoldt_nonneg hnn

private lemma lcmUpto_29_le : Nat.lcmUpto 29 ≤ 2 ^ 42 := by
  decide

private lemma psi_le_30_of_lt_30 {x : ℝ} (hx : x < 30) : ψ x ≤ 30 := by
  have hfl : ⌊x⌋₊ ≤ 29 := by
    by_cases h0 : x < 0
    · rw [Nat.floor_eq_zero.mpr (by linarith : x < 1)]; omega
    · push Not at h0
      have : ⌊x⌋₊ < 30 := (Nat.floor_lt h0).mpr hx
      omega
  calc ψ x = ψ (⌊x⌋₊ : ℝ) := Chebyshev.psi_eq_psi_coe_floor x
    _ ≤ ψ (29 : ℕ) := Chebyshev.psi_mono (by exact_mod_cast hfl)
    _ = Real.log (Nat.lcmUpto 29) := Chebyshev.psi_eq_log_lcmUpto 29
    _ ≤ Real.log ((2 : ℝ) ^ 42) := by
      apply Real.log_le_log (by exact_mod_cast Nat.lcmUpto_pos 29)
      exact_mod_cast lcmUpto_29_le
    _ = 42 * Real.log 2 := by rw [Real.log_pow]; norm_num
    _ ≤ 30 := by linarith [log_two_hi]

/-- Sharper Chebyshev upper bound: `ψ x ≤ (6/5) * A * x + 2 * (log x)^2 + 30` for all `x ≥ 1`. -/
private lemma psi_le_cheb5 {x : ℝ} (hx : 1 ≤ x) :
    ψ x ≤ 6 / 5 * chebA * x + 2 * (Real.log x) ^ 2 + 30 := by
  suffices h : ∀ m : ℕ, ∀ y : ℝ, 1 ≤ y → ⌊y⌋₊ ≤ m →
      ψ y ≤ 6 / 5 * chebA * y + 2 * (Real.log y) ^ 2 + 30 from h ⌊x⌋₊ x hx le_rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro y hy hmy
    by_cases hy30 : y < 30
    · have h30 := psi_le_30_of_lt_30 hy30
      have hA : 0 ≤ chebA := by linarith [chebA_lo]
      nlinarith [sq_nonneg (Real.log y)]
    · push Not at hy30
      have hy6_ge1 : 1 ≤ y / 6 := by linarith
      have hfl_lt : ⌊y / 6⌋₊ < m := by
        have h1 : ⌊y / 6⌋₊ = ⌊y⌋₊ / 6 := by
          simpa using floor_div_nat_eq (by linarith : 0 ≤ y) (d := 6) (by norm_num)
        have h2 : 30 ≤ ⌊y⌋₊ := (Nat.le_floor_iff (by linarith)).mpr hy30
        omega
      have hrec := ih ⌊y / 6⌋₊ hfl_lt (y / 6) hy6_ge1 le_rfl
      have hU := (U_bounds hy30).2
      have hstep := psi_sub_psi_div_six_le_U (by linarith : 0 ≤ y)
      have hl6 : Real.log (y / 6) = Real.log y - Real.log 6 :=
        Real.log_div (by linarith) (by norm_num)
      rw [hl6] at hrec
      have hlog6_lo : (1.79 : ℝ) < Real.log 6 := by
        rw [log_six_eq]; linarith [log_two_lo, log_three_lo]
      have hlog6_hi : Real.log 6 < (1.81 : ℝ) := by
        rw [log_six_eq]; linarith [log_two_hi, log_three_hi]
      have hlog30_lo : (3.38 : ℝ) < Real.log 30 := by
        rw [log_thirty_eq]; linarith [log_two_lo, log_three_lo, log_five_lo]
      have hlogy_ge : Real.log 30 ≤ Real.log y := Real.log_le_log (by norm_num) hy30
      have hquad : 5 * Real.log y - 1 + 2 * (Real.log y - Real.log 6) ^ 2 ≤ 2 * (Real.log y) ^ 2 := by
        nlinarith
      linarith

/-! ### Dirichlet character mod 4 (`χ₄`) and `G(x)` -/

private def chi4 (n : ℕ) : ℤ :=
  if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0

private lemma chi4_mul (a b : ℕ) : chi4 (a * b) = chi4 a * chi4 b := by
  unfold chi4
  have h := Nat.mul_mod a b 4
  have ha : a % 4 < 4 := Nat.mod_lt a (by norm_num)
  have hb : b % 4 < 4 := Nat.mod_lt b (by norm_num)
  interval_cases (a % 4) <;> interval_cases (b % 4) <;> simp_all

private def S4 (m : ℕ) : ℤ :=
  if m % 4 = 1 ∨ m % 4 = 2 then 1 else 0

private lemma S4_periodic (m : ℕ) : S4 (m + 4) = S4 m := by
  unfold S4
  have : (m + 4) % 4 = m % 4 := by omega
  rw [this]

private lemma S4_add_mul_4 (r k : ℕ) : S4 (r + 4 * k) = S4 r := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show r + 4 * (k + 1) = (r + 4 * k) + 4 by ring, S4_periodic, ih]

private lemma sum_chi4_Ioc (m : ℕ) : ∑ j ∈ Ioc 0 m, chi4 j = S4 m := by
  induction m with
  | zero => simp [S4]
  | succ k ih =>
    rw [show Ioc 0 (k + 1) = insert (k + 1) (Ioc 0 k) by
      ext j; simp only [mem_Ioc, mem_insert]; omega]
    rw [sum_insert (by simp), ih]
    unfold chi4 S4
    have hk : k % 4 < 4 := Nat.mod_lt k (by norm_num)
    have h1 : (k + 1) % 4 = (k % 4 + 1) % 4 := by omega
    rw [h1]
    interval_cases (k % 4) <;> decide

private noncomputable def G (x : ℝ) : ℝ :=
  ∑ k ∈ Ioc 0 ⌊x⌋₊, (chi4 k : ℝ) * Real.log k

private lemma G_eq_sum_S4 (x : ℝ) :
    G x = ∑ n ∈ Ioc 0 ⌊x⌋₊, (chi4 n : ℝ) * Λ n * (S4 (⌊x⌋₊ / n) : ℝ) := by
  unfold G
  have h1 : ∑ k ∈ Ioc 0 ⌊x⌋₊, (chi4 k : ℝ) * Real.log k =
      ∑ k ∈ Ioc 0 ⌊x⌋₊, ∑ d ∈ k.divisors, (chi4 k : ℝ) * Λ d := by
    refine sum_congr rfl fun k _ ↦ ?_
    rw [← mul_sum, ArithmeticFunction.vonMangoldt_sum]
  rw [h1]
  have hswap :
      ∑ k ∈ Ioc 0 ⌊x⌋₊, ∑ d ∈ k.divisors, (chi4 k : ℝ) * Λ d =
      ∑ d ∈ Ioc 0 ⌊x⌋₊, ∑ k ∈ (Ioc 0 ⌊x⌋₊).filter (fun k ↦ d ∣ k), (chi4 k : ℝ) * Λ d := by
    trans ∑ k ∈ Ioc 0 ⌊x⌋₊, ∑ d ∈ Ioc 0 ⌊x⌋₊, if d ∣ k then (chi4 k : ℝ) * Λ d else 0
    · refine sum_congr rfl fun k hk ↦ ?_
      rw [← sum_filter]
      refine sum_congr ?_ fun _ _ ↦ rfl
      ext d
      simp only [Nat.mem_divisors, mem_filter, mem_Ioc] at hk ⊢
      constructor
      · rintro ⟨hdk, _⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hdk hk.1, (Nat.le_of_dvd hk.1 hdk).trans hk.2⟩, hdk⟩
      · rintro ⟨_, hdk⟩
        exact ⟨hdk, hk.1.ne'⟩
    · rw [sum_comm]
      refine sum_congr rfl fun d _ ↦ by rw [sum_filter]
  rw [hswap]
  refine sum_congr rfl fun d hd ↦ ?_
  simp only [mem_Ioc] at hd
  have hbij : ((Ioc 0 ⌊x⌋₊).filter (fun k ↦ d ∣ k)) = (Ioc 0 (⌊x⌋₊ / d)).image (fun m ↦ d * m) := by
    ext k
    simp only [mem_filter, mem_Ioc, mem_image]
    constructor
    · rintro ⟨⟨hk0, hkx⟩, ⟨m, rfl⟩⟩
      exact ⟨m, ⟨Nat.pos_of_mul_pos_left hk0,
        (Nat.le_div_iff_mul_le hd.1).mpr (by rw [mul_comm]; exact hkx)⟩, rfl⟩
    · rintro ⟨m, ⟨hm0, hmx⟩, rfl⟩
      exact ⟨⟨Nat.mul_pos hd.1 hm0, by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd.1).mp hmx⟩,
        dvd_mul_right d m⟩
  rw [hbij, sum_image (fun a _ b _ hab ↦ mul_left_cancel₀ hd.1.ne' hab)]
  have hchi : ∀ m, (chi4 (d * m) : ℝ) * Λ d = (chi4 d : ℝ) * Λ d * (chi4 m : ℝ) := by
    intro m
    rw [chi4_mul]
    push_cast
    ring
  simp_rw [hchi, ← mul_sum]
  congr 1
  exact_mod_cast sum_chi4_Ioc (⌊x⌋₊ / d)

private lemma G_div_eq_sum_S4 {x : ℝ} (hx : 0 ≤ x) {d : ℕ} (hd : 0 < d) :
    G (x / (d : ℝ)) = ∑ n ∈ Ioc 0 ⌊x⌋₊, (chi4 n : ℝ) * Λ n * (S4 ((⌊x⌋₊ / n) / d) : ℝ) := by
  rw [G_eq_sum_S4 (x / (d : ℝ)), floor_div_nat_eq hx hd]
  have hswap : ∀ n, ⌊x⌋₊ / d / n = ⌊x⌋₊ / n / d := fun n ↦ by
    rw [Nat.div_div_eq_div_mul, mul_comm, ← Nat.div_div_eq_div_mul]
  simp_rw [hswap]
  exact Finset.sum_subset (Ioc_subset_Ioc_right (Nat.div_le_self _ _)) fun n hn hnot ↦ by
    simp only [mem_Ioc] at hn hnot
    have hlt : ⌊x⌋₊ / d < n := by omega
    have hzero : ⌊x⌋₊ / n / d = 0 := by
      rw [← hswap]
      exact Nat.div_eq_of_lt hlt
    simp [hzero, S4]

private lemma abs_G_le_log {x : ℝ} (hx : 1 ≤ x) : |G x| ≤ Real.log x := by
  set m := ⌊x⌋₊
  have hm1 : 1 ≤ m := (Nat.one_le_floor_iff x).mpr hx
  have hG_eq : G x = ∑ k ∈ Ioc 0 m, (chi4 k : ℝ) * Real.log k := rfl
  rw [hG_eq]
  have hind : ∀ n : ℕ, 1 ≤ n →
      (if n % 4 = 1 ∨ n % 4 = 2 then
        0 ≤ ∑ k ∈ Ioc 0 n, (chi4 k : ℝ) * Real.log k ∧
        ∑ k ∈ Ioc 0 n, (chi4 k : ℝ) * Real.log k ≤ Real.log n
      else
        -Real.log n ≤ ∑ k ∈ Ioc 0 n, (chi4 k : ℝ) * Real.log k ∧
        ∑ k ∈ Ioc 0 n, (chi4 k : ℝ) * Real.log k ≤ 0) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp [chi4]
    | succ k hk ih =>
      have hstep : ∑ j ∈ Ioc 0 (k + 1), (chi4 j : ℝ) * Real.log j =
          (∑ j ∈ Ioc 0 k, (chi4 j : ℝ) * Real.log j) + (chi4 (k + 1) : ℝ) * Real.log ((k : ℝ) + 1) := by
        rw [show Ioc 0 (k + 1) = insert (k + 1) (Ioc 0 k) by
          ext j; simp only [mem_Ioc, mem_insert]; omega]
        rw [sum_insert (by simp)]
        push_cast
        ring
      have hlog_mono : Real.log k ≤ Real.log ((k : ℝ) + 1) :=
        Real.log_le_log (by positivity) (by linarith)
      have hlog_nn : 0 ≤ Real.log ((k : ℝ) + 1) := by
        apply Real.log_nonneg
        have : (1 : ℝ) ≤ k := by exact_mod_cast hk
        linarith
      rw [hstep]
      push_cast
      have hr : k % 4 < 4 := Nat.mod_lt k (by norm_num)
      have hr1 : (k + 1) % 4 = (k % 4 + 1) % 4 := by omega
      unfold chi4 at *
      interval_cases hmod : k % 4
      · simp only [hr1] at ih ⊢; norm_num at ih ⊢; constructor <;> linarith
      · simp only [hr1] at ih ⊢; norm_num at ih ⊢; constructor <;> linarith
      · simp only [hr1] at ih ⊢; norm_num at ih ⊢; constructor <;> linarith
      · simp only [hr1] at ih ⊢; norm_num at ih ⊢; constructor <;> linarith
  have hlogm : Real.log m ≤ Real.log x :=
    Real.log_le_log (by positivity) (Nat.floor_le (by linarith))
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  specialize hind m hm1
  rw [abs_le]
  split_ifs at hind <;> constructor <;> linarith

end SharedMachinery

section BreuschAndSumTwoSquares

/-! ### Breusch's Bertrand-type theorem for primes `q ≡ 3 [MOD 4]` -/

private noncomputable def psi3 (x : ℝ) : ℝ :=
  ∑ n ∈ Ioc 0 ⌊x⌋₊ with n % 4 = 3, Λ n

private noncomputable def theta3 (x : ℝ) : ℝ :=
  ∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime ∧ p % 4 = 3, Real.log p

private lemma theta3_le_psi3 (x : ℝ) : theta3 x ≤ psi3 x := by
  unfold theta3 psi3
  calc ∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime ∧ p % 4 = 3, Real.log p
      = ∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime ∧ p % 4 = 3, Λ p := by
        refine sum_congr rfl fun p hp ↦ ?_
        simp only [mem_filter] at hp
        exact (vonMangoldt_apply_prime hp.2.1).symm
    _ ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊ with n % 4 = 3, Λ n := by
        refine sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_) (fun _ _ _ ↦ vonMangoldt_nonneg)
        simp only [mem_filter] at hp ⊢
        exact ⟨hp.1, hp.2.2⟩

private lemma psi3_sub_theta3_le_psi_sub_theta (x : ℝ) :
    psi3 x - theta3 x ≤ ψ x - θ x := by
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime]
  have hdiff : psi3 x - theta3 x = ∑ n ∈ Ioc 0 ⌊x⌋₊ with n % 4 = 3 ∧ ¬n.Prime, Λ n := by
    unfold psi3 theta3
    have hsub : (Ioc 0 ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ p % 4 = 3) ⊆
        (Ioc 0 ⌊x⌋₊).filter (fun n ↦ n % 4 = 3) := by
      intro p hp
      simp only [mem_filter] at hp ⊢
      exact ⟨hp.1, hp.2.2⟩
    have hsdiff : (Ioc 0 ⌊x⌋₊).filter (fun n ↦ n % 4 = 3) \
        (Ioc 0 ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ p % 4 = 3) =
        (Ioc 0 ⌊x⌋₊).filter (fun n ↦ n % 4 = 3 ∧ ¬n.Prime) := by
      ext n
      simp only [mem_sdiff, mem_filter]
      tauto
    have hlog : ∑ p ∈ (Ioc 0 ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ p % 4 = 3), Real.log p =
        ∑ p ∈ (Ioc 0 ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ p % 4 = 3), Λ p := by
      refine sum_congr rfl fun p hp ↦ ?_
      simp only [mem_filter] at hp
      exact (vonMangoldt_apply_prime hp.2.1).symm
    rw [hlog, ← sum_sdiff hsub, add_sub_cancel_right, hsdiff]
  rw [hdiff]
  refine sum_le_sum_of_subset_of_nonneg (fun n hn ↦ ?_) (fun _ _ _ ↦ vonMangoldt_nonneg)
  simp only [mem_filter] at hn ⊢
  exact ⟨hn.1, hn.2.2⟩

private lemma sum_vonMangoldt_even_le_log {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ (Ioc 0 ⌊x⌋₊).filter (fun n ↦ 2 ∣ n), Λ n ≤ Real.log x := by
  set k := Nat.log 2 ⌊x⌋₊
  have hsub : ((Ioc 0 ⌊x⌋₊).filter (fun n ↦ 2 ∣ n ∧ IsPrimePow n)) ⊆
      (Icc 1 k).image (fun j ↦ 2 ^ j) := by
    intro n hn
    simp only [mem_filter, mem_Ioc, mem_image, mem_Icc] at hn ⊢
    obtain ⟨⟨_, hnx⟩, h2n, hpp⟩ := hn
    rw [isPrimePow_nat_iff] at hpp
    obtain ⟨p, j, hp, hj, rfl⟩ := hpp
    have hp2 : p = 2 := by
      have hdvd : 2 ∣ p := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2n
      exact ((Nat.dvd_prime hp).mp hdvd).resolve_left (by norm_num) |>.symm
    subst hp2
    exact ⟨j, ⟨hj, Nat.le_log_of_pow_le (by norm_num) hnx⟩, rfl⟩
  calc ∑ n ∈ (Ioc 0 ⌊x⌋₊).filter (fun n ↦ 2 ∣ n), Λ n
      = ∑ n ∈ (Ioc 0 ⌊x⌋₊).filter (fun n ↦ 2 ∣ n ∧ IsPrimePow n), Λ n := by
        symm
        refine sum_subset (fun n hn ↦ ?_) fun n hn hnot ↦ ?_
        · simp only [mem_filter] at hn ⊢; exact ⟨hn.1, hn.2.1⟩
        · simp only [mem_filter] at hn hnot
          have : ¬ IsPrimePow n := fun hpp ↦ hnot ⟨hn.1, hn.2, hpp⟩
          exact vonMangoldt_eq_zero_iff.mpr this
    _ ≤ ∑ n ∈ (Icc 1 k).image (fun j ↦ 2 ^ j), Λ n :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ vonMangoldt_nonneg
    _ = ∑ j ∈ Icc 1 k, Λ (2 ^ j) :=
        sum_image fun a _ b _ hab ↦ Nat.pow_right_injective (by norm_num) hab
    _ = ∑ j ∈ Icc 1 k, Real.log 2 := by
        refine sum_congr rfl fun j hj ↦ ?_
        simp only [mem_Icc] at hj
        rw [vonMangoldt_apply_pow (by omega), vonMangoldt_apply_prime Nat.prime_two]
        norm_num
    _ = (k : ℝ) * Real.log 2 := by simp
    _ = Real.log ((2 : ℝ) ^ k) := by rw [Real.log_pow]
    _ ≤ Real.log x := by
        apply Real.log_le_log (by positivity)
        have hfl_pos : ⌊x⌋₊ ≠ 0 := by
          have := (Nat.one_le_floor_iff x).mpr hx
          omega
        have hpow : 2 ^ k ≤ ⌊x⌋₊ := Nat.pow_log_le_self 2 hfl_pos
        exact le_trans (by exact_mod_cast hpow) (Nat.floor_le (by linarith))

private def vH (m : ℕ) : ℤ := chebH m - chebH (m / 2)

private def vW (m : ℕ) : ℤ := -(S4 m - S4 (m / 2)) - (S4 (m / 3) - S4 (m / 6))

private lemma vH_add_mul_120 (r k : ℕ) : vH (r + 120 * k) = vH r := by
  unfold vH
  have h1 : chebH (r + 120 * k) = chebH r := by
    rw [show r + 120 * k = r + 30 * (4 * k) by ring]
    exact chebH_add_mul_30 r (4 * k)
  have h2 : (r + 120 * k) / 2 = r / 2 + 30 * (2 * k) := by omega
  rw [h1, h2, chebH_add_mul_30]

private lemma vW_add_mul_120 (r k : ℕ) : vW (r + 120 * k) = vW r := by
  unfold vW
  have h1 : S4 (r + 120 * k) = S4 r := by
    rw [show r + 120 * k = r + 4 * (30 * k) by ring]; exact S4_add_mul_4 r (30 * k)
  have h2 : (r + 120 * k) / 2 = r / 2 + 4 * (15 * k) := by omega
  have h3 : (r + 120 * k) / 3 = r / 3 + 4 * (10 * k) := by omega
  have h6 : (r + 120 * k) / 6 = r / 6 + 4 * (5 * k) := by omega
  rw [h1, h2, h3, h6, S4_add_mul_4, S4_add_mul_4, S4_add_mul_4]

private lemma vH_le_one (m : ℕ) : vH m ≤ 1 := by
  have hmod : vH m = vH (m % 120) := by
    conv_lhs => rw [← Nat.mod_add_div m 120]
    exact vH_add_mul_120 (m % 120) (m / 120)
  rw [hmod]
  have hr : m % 120 < 120 := Nat.mod_lt m (by norm_num)
  generalize m % 120 = r at hr
  have hcheck : ∀ r < 120, vH r ≤ 1 := by decide
  exact hcheck r hr

private lemma v_coeff_one : vH 1 + vW 1 = 0 ∧ vH 1 - vW 1 = 2 := by
  decide

private lemma v_coeff_ge_two {m : ℕ} (hm : 2 ≤ m) :
    vH m + vW m ≤ (if 5 ≤ m then 1 else 0) + (if 11 ≤ m then 1 else 0) ∧
    vH m - vW m ≤ (if 5 ≤ m then 1 else 0) + (if 11 ≤ m then 1 else 0) := by
  by_cases h11 : 11 ≤ m
  · simp only [show 5 ≤ m by omega, h11, ↓reduceIte]
    have hH : vH m = vH (m % 120) := by
      conv_lhs => rw [← Nat.mod_add_div m 120]
      exact vH_add_mul_120 (m % 120) (m / 120)
    have hW : vW m = vW (m % 120) := by
      conv_lhs => rw [← Nat.mod_add_div m 120]
      exact vW_add_mul_120 (m % 120) (m / 120)
    rw [hH, hW]
    have hr : m % 120 < 120 := Nat.mod_lt m (by norm_num)
    generalize m % 120 = r at hr
    have hcheck : ∀ r < 120, vH r + vW r ≤ 2 ∧ vH r - vW r ≤ 2 := by decide
    exact hcheck r hr
  · have hlt : m < 11 := by omega
    have hcheck : ∀ r < 11, 2 ≤ r →
        vH r + vW r ≤ (if 5 ≤ r then 1 else 0) + (if 11 ≤ r then 1 else 0) ∧
        vH r - vW r ≤ (if 5 ≤ r then 1 else 0) + (if 11 ≤ r then 1 else 0) := by decide
    exact hcheck m hlt hm

private noncomputable def V (x : ℝ) : ℝ :=
  U x - U (x / 2) - G x + G (x / 2) - G (x / 3) + G (x / 6)

private lemma V_lower_bound {x : ℝ} (hx : 60 ≤ x) :
    chebA / 2 * x - 14 * Real.log x ≤ V x := by
  have hx30 : 30 ≤ x := by linarith
  have hx2_30 : 30 ≤ x / 2 := by linarith
  have hUx := (U_bounds hx30).1
  have hUx2 := (U_bounds hx2_30).2
  have hGx := (abs_le.mp (abs_G_le_log (by linarith : 1 ≤ x))).2
  have hGx2 := (abs_le.mp (abs_G_le_log (by linarith : 1 ≤ x / 2))).1
  have hGx3 := (abs_le.mp (abs_G_le_log (by linarith : 1 ≤ x / 3))).2
  have hGx6 := (abs_le.mp (abs_G_le_log (by linarith : 1 ≤ x / 6))).1
  have hl2 : Real.log (x / 2) ≤ Real.log x := Real.log_le_log (by linarith) (by linarith)
  have hl3 : Real.log (x / 3) ≤ Real.log x := Real.log_le_log (by linarith) (by linarith)
  have hl6 : Real.log (x / 6) ≤ Real.log x := Real.log_le_log (by linarith) (by linarith)
  unfold V
  linarith

private lemma V_upper_bound {x : ℝ} (hx : 1 ≤ x) :
    V x ≤ 2 * (psi3 x - psi3 (x / 2)) + ψ (x / 5) + ψ (x / 11) + Real.log x := by
  have hx0 : 0 ≤ x := by linarith
  have hV_sum : V x = ∑ n ∈ Ioc 0 ⌊x⌋₊,
      Λ n * ((vH (⌊x⌋₊ / n) : ℝ) + (chi4 n : ℝ) * (vW (⌊x⌋₊ / n) : ℝ)) := by
    have hU1 := U_eq_sum_chebH hx0
    have hU2 := U_div2_eq_sum_chebH hx0
    have hG1 := G_eq_sum_S4 x
    have hG2 := G_div_eq_sum_S4 hx0 (d := 2) (by norm_num)
    have hG3 := G_div_eq_sum_S4 hx0 (d := 3) (by norm_num)
    have hG6 := G_div_eq_sum_S4 hx0 (d := 6) (by norm_num)
    norm_num at hG2 hG3 hG6
    unfold V
    rw [hU1, hU2, hG1, hG2, hG3, hG6]
    simp only [← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun n _ ↦ ?_
    unfold vH vW
    push_cast
    ring
  have hpsi3_diff : psi3 x - psi3 (x / 2) =
      ∑ n ∈ Ioc 0 ⌊x⌋₊, if n % 4 = 3 ∧ ⌊x⌋₊ / n = 1 then Λ n else 0 := by
    unfold psi3
    have hfl2 : ⌊x / 2⌋₊ = ⌊x⌋₊ / 2 := by
      simpa using floor_div_nat_eq hx0 (d := 2) (by norm_num)
    rw [hfl2]
    have hsub : (Ioc 0 (⌊x⌋₊ / 2)).filter (fun n ↦ n % 4 = 3) ⊆
        (Ioc 0 ⌊x⌋₊).filter (fun n ↦ n % 4 = 3) :=
      filter_subset_filter _ (Ioc_subset_Ioc_right (Nat.div_le_self _ _))
    rw [← sum_sdiff hsub, add_sub_cancel_right, ← sum_filter]
    refine sum_congr ?_ fun _ _ ↦ rfl
    ext n
    simp only [mem_sdiff, mem_filter, mem_Ioc]
    constructor
    · rintro ⟨⟨⟨hn0, hnx⟩, hmod⟩, hnot⟩
      refine ⟨⟨hn0, hnx⟩, hmod, ?_⟩
      have hgt : ⌊x⌋₊ / 2 < n := by
        by_contra hle; push Not at hle; exact hnot ⟨⟨hn0, hle⟩, hmod⟩
      have hge1 : 1 ≤ ⌊x⌋₊ / n := Nat.div_pos hnx hn0
      have hlt2 : ⌊x⌋₊ / n < 2 := by
        rw [Nat.div_lt_iff_lt_mul hn0]; omega
      omega
    · rintro ⟨⟨hn0, hnx⟩, hmod, hdiv1⟩
      refine ⟨⟨⟨hn0, hnx⟩, hmod⟩, ?_⟩
      rintro ⟨⟨_, hle⟩, _⟩
      have hge2 : 2 ≤ ⌊x⌋₊ / n := by
        rw [Nat.le_div_iff_mul_le hn0]; omega
      omega
  have hpsi_div : ∀ d : ℕ, 0 < d →
      ψ (x / (d : ℝ)) = ∑ n ∈ Ioc 0 ⌊x⌋₊, if d ≤ ⌊x⌋₊ / n then Λ n else 0 := by
    intro d hd
    unfold Chebyshev.psi
    rw [floor_div_nat_eq hx0 hd, ← sum_filter]
    refine sum_congr ?_ fun _ _ ↦ rfl
    ext n
    simp only [mem_filter, mem_Ioc]
    constructor
    · rintro ⟨hn0, hnd⟩
      have hnx : n ≤ ⌊x⌋₊ := hnd.trans (Nat.div_le_self _ _)
      refine ⟨⟨hn0, hnx⟩, ?_⟩
      rw [Nat.le_div_iff_mul_le hn0]
      have := (Nat.le_div_iff_mul_le hd).mp hnd
      linarith
    · rintro ⟨⟨hn0, _⟩, hdle⟩
      refine ⟨hn0, ?_⟩
      rw [Nat.le_div_iff_mul_le hd]
      have := (Nat.le_div_iff_mul_le hn0).mp hdle
      linarith
  have hpsi5 : ψ (x / 5) = ∑ n ∈ Ioc 0 ⌊x⌋₊, if 5 ≤ ⌊x⌋₊ / n then Λ n else 0 := by
    simpa using hpsi_div 5 (by norm_num)
  have hpsi11 : ψ (x / 11) = ∑ n ∈ Ioc 0 ⌊x⌋₊, if 11 ≤ ⌊x⌋₊ / n then Λ n else 0 := by
    simpa using hpsi_div 11 (by norm_num)
  have heven := sum_vonMangoldt_even_le_log hx
  rw [sum_filter] at heven
  rw [hV_sum]
  calc ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n * ((vH (⌊x⌋₊ / n) : ℝ) + (chi4 n : ℝ) * (vW (⌊x⌋₊ / n) : ℝ))
      ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊,
          (2 * (if n % 4 = 3 ∧ ⌊x⌋₊ / n = 1 then Λ n else 0) +
           (if 5 ≤ ⌊x⌋₊ / n then Λ n else 0) +
           (if 11 ≤ ⌊x⌋₊ / n then Λ n else 0) +
           (if 2 ∣ n then Λ n else 0)) := by
        refine sum_le_sum fun n hn ↦ ?_
        simp only [mem_Ioc] at hn
        set m := ⌊x⌋₊ / n
        have hm1 : 1 ≤ m := Nat.div_pos hn.2 hn.1
        have hL : 0 ≤ Λ n := vonMangoldt_nonneg
        have hmod4 : n % 4 < 4 := Nat.mod_lt n (by norm_num)
        interval_cases hnm : n % 4
        · have h2 : 2 ∣ n := by omega
          have hchi : chi4 n = 0 := by unfold chi4; omega
          have hH1 : (vH m : ℝ) ≤ 1 := by exact_mod_cast vH_le_one m
          simp only [hchi, Int.cast_zero, zero_mul, add_zero, h2, ↓reduceIte,
            show ¬ (0 = 3 ∧ m = 1) by omega]
          have h5nn : 0 ≤ (if 5 ≤ m then Λ n else 0) := by split_ifs <;> linarith
          have h11nn : 0 ≤ (if 11 ≤ m then Λ n else 0) := by split_ifs <;> linarith
          nlinarith
        · have h2 : ¬ 2 ∣ n := by omega
          have hchi : chi4 n = 1 := by unfold chi4; omega
          simp only [hchi, Int.cast_one, one_mul, h2, ↓reduceIte,
            show ¬ (1 = 3 ∧ m = 1) by omega, mul_zero, zero_add, add_zero]
          by_cases hm_eq1 : m = 1
          · rw [hm_eq1]
            have hc1 : (vH 1 : ℝ) + (vW 1 : ℝ) = 0 := by exact_mod_cast v_coeff_one.1
            simp [hc1]
          · have hm2 : 2 ≤ m := by omega
            have hc := (v_coeff_ge_two hm2).1
            have hc' : (vH m : ℝ) + (vW m : ℝ) ≤
                (if 5 ≤ m then (1 : ℝ) else 0) + (if 11 ≤ m then (1 : ℝ) else 0) := by
              by_cases h5 : 5 ≤ m <;> by_cases h11 : 11 ≤ m <;>
                simp only [h5, h11, ↓reduceIte] at hc ⊢ <;> exact_mod_cast hc
            calc Λ n * ((vH m : ℝ) + (vW m : ℝ))
                ≤ Λ n * ((if 5 ≤ m then (1 : ℝ) else 0) + (if 11 ≤ m then (1 : ℝ) else 0)) :=
                  mul_le_mul_of_nonneg_left hc' hL
              _ = (if 5 ≤ m then Λ n else 0) + (if 11 ≤ m then Λ n else 0) := by
                  split_ifs <;> ring
        · have h2 : 2 ∣ n := by omega
          have hchi : chi4 n = 0 := by unfold chi4; omega
          have hH1 : (vH m : ℝ) ≤ 1 := by exact_mod_cast vH_le_one m
          simp only [hchi, Int.cast_zero, zero_mul, add_zero, h2, ↓reduceIte,
            show ¬ (2 = 3 ∧ m = 1) by omega]
          have h5nn : 0 ≤ (if 5 ≤ m then Λ n else 0) := by split_ifs <;> linarith
          have h11nn : 0 ≤ (if 11 ≤ m then Λ n else 0) := by split_ifs <;> linarith
          nlinarith
        · have h2 : ¬ 2 ∣ n := by omega
          have hchi : chi4 n = -1 := by unfold chi4; omega
          simp only [hchi, Int.cast_neg, Int.cast_one, neg_mul, one_mul, h2, ↓reduceIte, add_zero]
          by_cases hm_eq1 : m = 1
          · rw [hm_eq1]
            have hc3 : (vH 1 : ℝ) - (vW 1 : ℝ) = 2 := by exact_mod_cast v_coeff_one.2
            simp only [and_self, ↓reduceIte, show ¬ (5 ≤ 1) by omega, show ¬ (11 ≤ 1) by omega,
              add_zero]
            nlinarith
          · have hm2 : 2 ≤ m := by omega
            have hc := (v_coeff_ge_two hm2).2
            have hc' : (vH m : ℝ) - (vW m : ℝ) ≤
                (if 5 ≤ m then (1 : ℝ) else 0) + (if 11 ≤ m then (1 : ℝ) else 0) := by
              by_cases h5 : 5 ≤ m <;> by_cases h11 : 11 ≤ m <;>
                simp only [h5, h11, ↓reduceIte] at hc ⊢ <;> exact_mod_cast hc
            simp only [hm_eq1, and_false, ↓reduceIte, mul_zero, zero_add]
            calc Λ n * ((vH m : ℝ) + -(vW m : ℝ))
                = Λ n * ((vH m : ℝ) - (vW m : ℝ)) := by ring
              _ ≤ Λ n * ((if 5 ≤ m then (1 : ℝ) else 0) + (if 11 ≤ m then (1 : ℝ) else 0)) :=
                  mul_le_mul_of_nonneg_left hc' hL
              _ = (if 5 ≤ m then Λ n else 0) + (if 11 ≤ m then Λ n else 0) := by
                  split_ifs <;> ring
    _ = 2 * (psi3 x - psi3 (x / 2)) + ψ (x / 5) + ψ (x / 11) +
        ∑ n ∈ Ioc 0 ⌊x⌋₊, if 2 ∣ n then Λ n else 0 := by
        simp only [sum_add_distrib, ← mul_sum, hpsi3_diff, hpsi5, hpsi11]
    _ ≤ 2 * (psi3 x - psi3 (x / 2)) + ψ (x / 5) + ψ (x / 11) + Real.log x := by
        linarith

private lemma theta3_diff_pos_of_ge_40000 {x : ℝ} (hx : 40000 ≤ x) :
    0 < theta3 x - theta3 (x / 2) := by
  have hx1 : 1 ≤ x := by linarith
  have hx60 : 60 ≤ x := by linarith
  have hVlo := V_lower_bound hx60
  have hVhi := V_upper_bound hx1
  have hpsi3_diff : psi3 x - psi3 (x / 2) ≤ (theta3 x - theta3 (x / 2)) + (ψ x - θ x) := by
    have h1 := psi3_sub_theta3_le_psi_sub_theta x
    have h2 := theta3_le_psi3 (x / 2)
    linarith
  have hcp := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x
  have h5 := psi_le_cheb5 (x := x / 5) (by linarith)
  have h11 := psi_le_cheb5 (x := x / 11) (by linarith)
  have hr2_ge1 : 1 ≤ x ^ (2 : ℝ)⁻¹ := Real.one_le_rpow hx1 (by norm_num)
  have hr3_ge1 : 1 ≤ x ^ (3 : ℝ)⁻¹ := Real.one_le_rpow hx1 (by norm_num)
  have hr5_ge1 : 1 ≤ x ^ (5 : ℝ)⁻¹ := Real.one_le_rpow hx1 (by norm_num)
  have hr2_le : x ^ (2 : ℝ)⁻¹ ≤ Real.sqrt x := by rw [Real.sqrt_eq_rpow]; norm_num
  have hr3_le : x ^ (3 : ℝ)⁻¹ ≤ Real.sqrt x := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have hr5_le : x ^ (5 : ℝ)⁻¹ ≤ Real.sqrt x := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have hr2_lex : x ^ (2 : ℝ)⁻¹ ≤ x := by
    calc x ^ (2 : ℝ)⁻¹ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      _ = x := Real.rpow_one x
  have hr3_lex : x ^ (3 : ℝ)⁻¹ ≤ x := by
    calc x ^ (3 : ℝ)⁻¹ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      _ = x := Real.rpow_one x
  have hr5_lex : x ^ (5 : ℝ)⁻¹ ≤ x := by
    calc x ^ (5 : ℝ)⁻¹ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      _ = x := Real.rpow_one x
  have hp2 := psi_le_cheb5 hr2_ge1
  have hp3 := psi_le_cheb5 hr3_ge1
  have hp5 := psi_le_cheb5 hr5_ge1
  have hlog_sq_mono : ∀ {y : ℝ}, 1 ≤ y → y ≤ x → (Real.log y) ^ 2 ≤ (Real.log x) ^ 2 := by
    intro y hy1 hyx
    have hly : 0 ≤ Real.log y := Real.log_nonneg hy1
    have hle : Real.log y ≤ Real.log x := Real.log_le_log (by linarith) hyx
    nlinarith
  have hls5 := hlog_sq_mono (by linarith : 1 ≤ x / 5) (by linarith)
  have hls11 := hlog_sq_mono (by linarith : 1 ≤ x / 11) (by linarith)
  have hlsr2 := hlog_sq_mono hr2_ge1 hr2_lex
  have hlsr3 := hlog_sq_mono hr3_ge1 hr3_lex
  have hlsr5 := hlog_sq_mono hr5_ge1 hr5_lex
  have hAlo := chebA_lo
  have hAhi := chebA_hi
  have hlog_le : Real.log x ≤ 4.5 + 0.5 * Real.sqrt x := by
    have h1 := log_le_c8 hx1
    have h2 : x ^ ((1 : ℝ) / 4) ≤ Real.sqrt x := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    linarith
  have hlogsq_le := log_sq_le_c8 hx1
  have hsq_ge : (200 : ℝ) ≤ Real.sqrt x := by
    rw [show (200 : ℝ) = Real.sqrt 40000 by
      rw [show (40000 : ℝ) = 200 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hx
  have hsq_sq : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt (by linarith)
  nlinarith

private lemma exists_prime_mod_four_eq_three_ge_40000 {n : ℕ} (hn : 40000 ≤ n) :
    ∃ q, q.Prime ∧ q % 4 = 3 ∧ n / 2 < q ∧ q ≤ n := by
  have hpos := theta3_diff_pos_of_ge_40000 (x := (n : ℝ)) (by exact_mod_cast hn)
  have hdiff : theta3 (n : ℝ) - theta3 ((n : ℝ) / 2) =
      ∑ p ∈ (Ioc 0 n).filter (fun p ↦ p.Prime ∧ p % 4 = 3 ∧ n / 2 < p), Real.log p := by
    unfold theta3
    have hfl2 : ⌊(n : ℝ) / 2⌋₊ = n / 2 := by
      have h := floor_div_nat_eq (x := (n : ℝ)) (by positivity) (d := 2) (by norm_num)
      simpa using h
    rw [Nat.floor_natCast, hfl2]
    have hsub : (Ioc 0 (n / 2)).filter (fun p ↦ p.Prime ∧ p % 4 = 3) ⊆
        (Ioc 0 n).filter (fun p ↦ p.Prime ∧ p % 4 = 3) :=
      filter_subset_filter _ (Ioc_subset_Ioc_right (Nat.div_le_self _ _))
    rw [← sum_sdiff hsub, add_sub_cancel_right]
    refine sum_congr ?_ fun _ _ ↦ rfl
    ext p
    simp only [mem_sdiff, mem_filter, mem_Ioc]
    constructor
    · rintro ⟨⟨⟨hp0, hpn⟩, hpr, hmod⟩, hnot⟩
      refine ⟨⟨hp0, hpn⟩, hpr, hmod, ?_⟩
      by_contra hle; push Not at hle; exact hnot ⟨⟨hp0, hle⟩, hpr, hmod⟩
    · rintro ⟨⟨hp0, hpn⟩, hpr, hmod, hgt⟩
      exact ⟨⟨⟨hp0, hpn⟩, hpr, hmod⟩, fun h ↦ by omega⟩
  rw [hdiff] at hpos
  have hne : ((Ioc 0 n).filter (fun p ↦ p.Prime ∧ p % 4 = 3 ∧ n / 2 < p)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at hpos
  obtain ⟨q, hq⟩ := hne
  simp only [mem_filter, mem_Ioc] at hq
  exact ⟨q, hq.2.1, hq.2.2.1, hq.2.2.2, hq.1.2⟩

/-- Breusch's (1932) Bertrand-type theorem for primes `q ≡ 3 [MOD 4]`:
for every `n ≥ 7`, there exists a prime `q ≡ 3 [MOD 4]` with `n / 2 < q ≤ n`. -/
private lemma exists_prime_mod_four_eq_three {n : ℕ} (hn : 7 ≤ n) :
    ∃ q, q.Prime ∧ q % 4 = 3 ∧ n / 2 < q ∧ q ≤ n := by
  by_cases hbig : 40000 ≤ n
  · exact exists_prime_mod_four_eq_three_ge_40000 hbig
  · push Not at hbig
    by_cases h1 : n < 11
    · exact ⟨7, by norm_num, by norm_num, by omega, by omega⟩
    by_cases h2 : n < 19
    · exact ⟨11, by norm_num, by norm_num, by omega, by omega⟩
    by_cases h3 : n < 31
    · exact ⟨19, by norm_num, by norm_num, by omega, by omega⟩
    by_cases h4 : n < 59
    · exact ⟨31, by norm_num, by norm_num, by omega, by omega⟩
    by_cases h5 : n < 107
    · exact ⟨59, by norm_num, by norm_num, by omega, by omega⟩
    by_cases h6 : n < 211
    · exact ⟨107, by norm_num, by norm_num, by omega, by omega⟩
    by_cases h7 : n < 419
    · exact ⟨211, by norm_num, by norm_num, by omega, by omega⟩
    by_cases h8 : n < 827
    · exact ⟨419, by norm_num, by norm_num, by omega, by omega⟩
    by_cases h9 : n < 1627
    · exact ⟨827, by norm_num, by norm_num, by omega, by omega⟩
    by_cases h10 : n < 3251
    · exact ⟨1627, by norm_num, by norm_num, by omega, by omega⟩
    by_cases h11 : n < 6491
    · exact ⟨3251, by norm_num, by norm_num, by omega, by omega⟩
    by_cases h12 : n < 12979
    · exact ⟨6491, by norm_num, by norm_num, by omega, by omega⟩
    by_cases h13 : n < 25951
    · exact ⟨12979, by norm_num, by norm_num, by omega, by omega⟩
    exact ⟨25951, by norm_num, by norm_num, by omega, by omega⟩

private lemma sq_add_sq_mod_nine_ne_three_six (x y : ℕ) :
    (x ^ 2 + y ^ 2) % 9 ≠ 3 ∧ (x ^ 2 + y ^ 2) % 9 ≠ 6 := by
  have h : (x ^ 2 + y ^ 2) % 9 = ((x % 9) ^ 2 + (y % 9) ^ 2) % 9 := by
    simp [Nat.add_mod, Nat.pow_mod]
  rw [h]
  have hx : x % 9 < 9 := Nat.mod_lt x (by norm_num)
  have hy : y % 9 < 9 := Nat.mod_lt y (by norm_num)
  generalize x % 9 = a at hx
  generalize y % 9 = b at hy
  have hchk : ∀ a < 9, ∀ b < 9, (a ^ 2 + b ^ 2) % 9 ≠ 3 ∧ (a ^ 2 + b ^ 2) % 9 ≠ 6 := by decide
  exact hchk a hx b hy

/--
Erdős and Obláth observed that the Bertrand-style fact (first proved by Breusch [Br32]) that, if
$q_i$ is the sequence of primes congruent to $3\pmod{4}$ then $q_{i+1}<2q_i$ except for $q_1=3$,
together with Fermat's theorem on the sums of two squares implies that the only solution to
$n!=x^2+y^2$ is $6!=12^2+24^2$.
-/
theorem erdos_399.variants.sum_two_squares :
    ∀ {n x y : ℕ}, 1 < x * y → n ! = x ^ 2 + y ^ 2 →
      n = 6 ∧ (x = 12 ∧ y = 24 ∨ x = 24 ∧ y = 12) := by
  intro n x y hxy hEq
  by_cases hn7 : 7 ≤ n
  · obtain ⟨q, hq_prime, hq_mod, hq_gt, hq_le⟩ := exists_prime_mod_four_eq_three hn7
    have : Fact q.Prime := ⟨hq_prime⟩
    have hq_ge3 : 3 ≤ q := by
      have := hq_prime.two_le; omega
    have hq_mem : q ∈ (n !).primeFactors :=
      hq_prime.mem_primeFactors (Nat.dvd_factorial hq_prime.pos hq_le)
        (Nat.factorial_ne_zero n)
    have heven : Even (padicValNat q (n !)) :=
      Nat.eq_sq_add_sq_iff.mp ⟨x, y, hEq⟩ q hq_mem hq_mod
    have hlog_lt : Nat.log q n < 2 := by
      apply Nat.log_lt_of_lt_pow (by omega)
      have h2q : n < 2 * q := by omega
      nlinarith
    have hval : padicValNat q (n !) = 1 := by
      rw [padicValNat_factorial hlog_lt]
      rw [show Ico 1 2 = {1} by decide, sum_singleton, pow_one]
      have h1 : 1 ≤ n / q := Nat.div_pos hq_le hq_prime.pos
      have h2 : n / q < 2 := (Nat.div_lt_iff_lt_mul hq_prime.pos).mpr (by omega)
      omega
    rw [hval] at heven
    exact False.elim (Nat.not_even_one heven)
  · push Not at hn7
    interval_cases n
    · simp [Nat.factorial] at hEq
      have : x ≤ 1 ∧ y ≤ 1 := by constructor <;> nlinarith
      nlinarith
    · simp [Nat.factorial] at hEq
      have : x ≤ 1 ∧ y ≤ 1 := by constructor <;> nlinarith
      nlinarith
    · simp [Nat.factorial] at hEq
      have : x ≤ 1 ∧ y ≤ 1 := by constructor <;> nlinarith
      nlinarith
    · have h9 := (sq_add_sq_mod_nine_ne_three_six x y).2
      rw [← hEq] at h9; norm_num at h9
    · have h9 := (sq_add_sq_mod_nine_ne_three_six x y).2
      rw [← hEq] at h9; norm_num at h9
    · have h9 := (sq_add_sq_mod_nine_ne_three_six x y).1
      rw [← hEq] at h9; norm_num at h9
    · refine ⟨rfl, ?_⟩
      have h720 : x ^ 2 + y ^ 2 = 720 := by simpa [Nat.factorial] using hEq.symm
      have hx27 : x < 27 := by nlinarith
      have hy27 : y < 27 := by nlinarith
      have hchk : ∀ a < 27, ∀ b < 27, a ^ 2 + b ^ 2 = 720 →
          a = 12 ∧ b = 24 ∨ a = 24 ∧ b = 12 := by decide
      exact hchk x hx27 y hy27 h720

end BreuschAndSumTwoSquares

section PollackShapiro

/-! ### Factorization split into `p ≡ 1 [MOD 4]` vs `p = 2` or `p ≡ 3 [MOD 4]` -/

private noncomputable def part1 (k : ℕ) : ℕ :=
  ∏ p ∈ k.primeFactors with p % 4 = 1, p ^ (k.factorization p)

private noncomputable def part23 (k : ℕ) : ℕ :=
  ∏ p ∈ k.primeFactors with p % 4 ≠ 1, p ^ (k.factorization p)

private lemma part1_pos (k : ℕ) : 0 < part1 k := by
  unfold part1
  refine Finset.prod_pos fun p hp ↦ ?_
  simp only [mem_filter] at hp
  exact pow_pos (Nat.prime_of_mem_primeFactors hp.1).pos _

private lemma part23_pos (k : ℕ) : 0 < part23 k := by
  unfold part23
  refine Finset.prod_pos fun p hp ↦ ?_
  simp only [mem_filter] at hp
  exact pow_pos (Nat.prime_of_mem_primeFactors hp.1).pos _

private lemma part1_mul_part23 {k : ℕ} (hk : k ≠ 0) : part1 k * part23 k = k := by
  unfold part1 part23
  rw [Finset.prod_filter_mul_prod_filter_not]
  rw [← Nat.prod_factorization_eq_prod_primeFactors]
  exact Nat.prod_factorization_pow_eq_self hk

private lemma part1_one : part1 1 = 1 := by simp [part1]
private lemma part23_one : part23 1 = 1 := by simp [part23]

private lemma part1_prime {p : ℕ} (hp : p.Prime) :
    part1 p = if p % 4 = 1 then p else 1 := by
  unfold part1
  rw [hp.primeFactors]
  by_cases h : p % 4 = 1
  · simp [Finset.filter_singleton, h, hp.factorization_self]
  · simp [Finset.filter_singleton, h]

private lemma part23_prime {p : ℕ} (hp : p.Prime) :
    part23 p = if p % 4 = 1 then 1 else p := by
  unfold part23
  rw [hp.primeFactors]
  by_cases h : p % 4 = 1
  · simp [Finset.filter_singleton, h]
  · simp [Finset.filter_singleton, h, hp.factorization_self]

private lemma part1_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    part1 (a * b) = part1 a * part1 b := by
  unfold part1
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  have h1 : ∏ p ∈ (a * b).primeFactors with p % 4 = 1, p ^ ((a * b).factorization p) =
      ∏ p ∈ (a * b).primeFactors with p % 4 = 1, (p ^ (a.factorization p) * p ^ (b.factorization p)) := by
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [Nat.factorization_mul ha hb, Finsupp.add_apply, pow_add]
  rw [h1, Finset.prod_mul_distrib]
  congr 1
  · symm
    refine Finset.prod_subset ?_ fun p hp hnot ↦ ?_
    · refine filter_subset_filter _ ?_
      intro p hp
      rw [Nat.primeFactors_mul ha hb]
      exact mem_union_left _ hp
    · simp only [mem_filter] at hp hnot
      have hna : p ∉ a.primeFactors := fun h ↦ hnot ⟨h, hp.2⟩
      have h0 : a.factorization p = 0 := by
        rw [← Finsupp.notMem_support_iff, Nat.support_factorization]; exact hna
      simp [h0]
  · symm
    refine Finset.prod_subset ?_ fun p hp hnot ↦ ?_
    · refine filter_subset_filter _ ?_
      intro p hp
      rw [Nat.primeFactors_mul ha hb]
      exact mem_union_right _ hp
    · simp only [mem_filter] at hp hnot
      have hnb : p ∉ b.primeFactors := fun h ↦ hnot ⟨h, hp.2⟩
      have h0 : b.factorization p = 0 := by
        rw [← Finsupp.notMem_support_iff, Nat.support_factorization]; exact hnb
      simp [h0]

private lemma part23_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    part23 (a * b) = part23 a * part23 b := by
  have hmul : part1 (a * b) * part23 (a * b) = (part1 a * part1 b) * (part23 a * part23 b) := by
    rw [part1_mul_part23 (mul_ne_zero ha hb)]
    calc a * b = (part1 a * part23 a) * (part1 b * part23 b) := by
          rw [part1_mul_part23 ha, part1_mul_part23 hb]
      _ = (part1 a * part1 b) * (part23 a * part23 b) := by ring
  rw [part1_mul ha hb] at hmul
  exact mul_left_cancel₀ (mul_pos (part1_pos a) (part1_pos b)).ne' hmul

private lemma prime_dvd_part23_mod_ne_one {p k : ℕ} (hp : p.Prime) (hdvd : p ∣ part23 k) :
    p % 4 ≠ 1 := by
  unfold part23 at hdvd
  obtain ⟨q, hq, hdq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hdvd
  simp only [mem_filter] at hq
  have hdqp : p ∣ q := hp.dvd_of_dvd_pow hdq
  have hq_prime := Nat.prime_of_mem_primeFactors hq.1
  have heq : p = q := ((Nat.dvd_prime hq_prime).mp hdqp).resolve_left hp.ne_one
  rw [heq]
  exact hq.2

private lemma part1_factorial (n : ℕ) : part1 (n !) = ∏ k ∈ Icc 1 n, part1 k := by
  induction n with
  | zero => simp [part1_one]
  | succ m ih =>
    rw [Nat.factorial_succ, part1_mul (Nat.succ_ne_zero m) (Nat.factorial_ne_zero m), ih]
    rw [show Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) by
      ext k; simp only [mem_Icc, mem_insert]; omega]
    rw [prod_insert (by simp)]

private lemma part23_factorial (n : ℕ) : part23 (n !) = ∏ k ∈ Icc 1 n, part23 k := by
  induction n with
  | zero => simp [part23_one]
  | succ m ih =>
    rw [Nat.factorial_succ, part23_mul (Nat.succ_ne_zero m) (Nat.factorial_ne_zero m), ih]
    rw [show Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) by
      ext k; simp only [mem_Icc, mem_insert]; omega]
    rw [prod_insert (by simp)]

/-- Key reduction for `n ! + 1 = x ^ 4` (`n ≥ 2`): `part23 (n !) < 4 * part1 (n !)`. -/
private lemma part23_lt_four_mul_part1_of_eq {n x : ℕ} (hn : 2 ≤ n) (hEq : n ! + 1 = x ^ 4) :
    part23 (n !) < 4 * part1 (n !) := by
  have h2dvd : 2 ∣ n ! := Nat.dvd_factorial (by norm_num) hn
  have hx_ge1 : 1 ≤ x := by
    by_contra hx0; push Not at hx0
    have : x = 0 := by omega
    subst this
    have := Nat.factorial_pos n
    omega
  have hx_odd : x % 2 = 1 := by
    by_contra hev
    have h2x : 2 ∣ x := by omega
    have h2x4 : 2 ∣ x ^ 4 := dvd_pow h2x (by norm_num)
    have h21 : 2 ∣ 1 := by
      have : n ! + 1 = x ^ 4 := hEq
      omega
    omega
  have hfact_eq : n ! = (x ^ 2 - 1) * (x ^ 2 + 1) := by
    have hx2 : 1 ≤ x ^ 2 := by nlinarith
    zify [hx2] at hEq ⊢
    linarith
  have h2dvd_sq1 : 2 ∣ x ^ 2 + 1 := by
    set q := x / 2
    have hxq : x = 2 * q + 1 := by omega
    have hsq : x ^ 2 + 1 = 2 * (2 * q ^ 2 + 2 * q + 1) := by rw [hxq]; ring
    exact ⟨_, hsq⟩
  set m := (x ^ 2 + 1) / 2
  have hm_eq : x ^ 2 + 1 = 2 * m := (Nat.mul_div_cancel' h2dvd_sq1).symm
  have hm_odd : m % 2 = 1 := by
    set q := x / 2
    have hxq : x = 2 * q + 1 := by omega
    have hsq : x ^ 2 + 1 = 2 * (2 * q ^ 2 + 2 * q + 1) := by rw [hxq]; ring
    omega
  have hm_dvd_fact : m ∣ n ! := by
    rw [hfact_eq, hm_eq]
    exact ⟨(x ^ 2 - 1) * 2, by ring⟩
  have hm_coprime : m.Coprime (part23 (n !)) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
    have hpm : p ∣ m := dvd_trans hpg (Nat.gcd_dvd_left _ _)
    have hp23 : p ∣ part23 (n !) := dvd_trans hpg (Nat.gcd_dvd_right _ _)
    have hp_ne2 : p ≠ 2 := by
      rintro rfl
      omega
    have hp_odd : p % 2 = 1 := by
      have := hp.eq_two_or_odd
      omega
    have hp_sq1 : p ∣ x ^ 2 + 1 := dvd_trans hpm (by rw [hm_eq]; exact dvd_mul_left m 2)
    have : Fact p.Prime := ⟨hp⟩
    have hzmod : ((x : ZMod p) ^ 2) = -(1 : ZMod p) ^ 2 := by
      have h0 : ((x ^ 2 + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hp_sq1
      push_cast at h0
      linear_combination h0
    have hp_ne3 : p % 4 ≠ 3 := ZMod.mod_four_ne_three_of_sq_eq_neg_sq' one_ne_zero hzmod
    have hp_eq1 : p % 4 = 1 := by omega
    exact prime_dvd_part23_mod_ne_one hp hp23 hp_eq1
  have hm_dvd_p1 : m ∣ part1 (n !) := by
    rw [← part1_mul_part23 (Nat.factorial_ne_zero n)] at hm_dvd_fact
    exact hm_coprime.dvd_of_dvd_mul_right hm_dvd_fact
  have hm_le : m ≤ part1 (n !) := Nat.le_of_dvd (part1_pos _) hm_dvd_p1
  have hsq1_le : x ^ 2 + 1 ≤ 2 * part1 (n !) := by omega
  have hprod_lt : part1 (n !) * part23 (n !) < (2 * part1 (n !)) ^ 2 := by
    have hlt : (x ^ 2 - 1) * (x ^ 2 + 1) < (x ^ 2 + 1) * (x ^ 2 + 1) := by
      apply Nat.mul_lt_mul_of_pos_right _ (by positivity)
      have : 1 ≤ x ^ 2 := by nlinarith
      omega
    have hle : (x ^ 2 + 1) * (x ^ 2 + 1) ≤ (2 * part1 (n !)) ^ 2 := by nlinarith
    calc part1 (n !) * part23 (n !) = n ! := part1_mul_part23 (Nat.factorial_ne_zero n)
      _ = (x ^ 2 - 1) * (x ^ 2 + 1) := hfact_eq
      _ < (x ^ 2 + 1) * (x ^ 2 + 1) := hlt
      _ ≤ (2 * part1 (n !)) ^ 2 := hle
  have hp1_pos : 0 < part1 (n !) := part1_pos (n !)
  nlinarith

/-! ### Kernel-fast `D = 2` dyadic check for `3 ≤ n < 1100` -/

private lemma blt_eq_true_iff (a b : ℕ) : Nat.blt a b = true ↔ a < b := by
  simp [Nat.blt, Nat.ble_eq]

private lemma blt_eq_false_iff (a b : ℕ) : Nat.blt a b = false ↔ b ≤ a := by
  cases h : Nat.blt a b
  · simp only [true_iff]
    by_contra hlt; push Not at hlt
    have := (blt_eq_true_iff a b).mpr hlt
    rw [h] at this; exact Bool.false_ne_true this
  · simp only [Bool.true_eq_false, false_iff, not_le]
    exact (blt_eq_true_iff a b).mp h

private def log2Acc : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | f + 1, n, acc => if Nat.blt n 2 then acc else log2Acc f (n / 2) (acc + 1)

private lemma log2Acc_add (f n a b : ℕ) : log2Acc f n (a + b) = log2Acc f n a + b := by
  induction f generalizing n a with
  | zero => simp [log2Acc]
  | succ f ih =>
    unfold log2Acc
    split_ifs
    · rfl
    · rw [show a + b + 1 = (a + 1) + b by omega, ih]

private lemma pow_log2Acc_le (f n : ℕ) (hn : 1 ≤ n) : 2 ^ log2Acc f n 0 ≤ n := by
  induction f generalizing n with
  | zero => simp [log2Acc]; omega
  | succ f ih =>
    unfold log2Acc
    by_cases h : n < 2
    · have hb : Nat.blt n 2 = true := (blt_eq_true_iff n 2).mpr h
      simp [hb]; omega
    · have hb : Nat.blt n 2 = false := (blt_eq_false_iff n 2).mpr (by omega)
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      rw [show (1 : ℕ) = 0 + 1 by rfl, log2Acc_add, _root_.pow_succ']
      have hhalf : 1 ≤ n / 2 := by omega
      have := ih (n / 2) hhalf
      omega

private lemma lt_pow_log2Acc_succ (f n : ℕ) (hn : n < 2 ^ (f + 1)) :
    n < 2 ^ (log2Acc f n 0 + 1) := by
  induction f generalizing n with
  | zero => simp [log2Acc] at hn ⊢; omega
  | succ f ih =>
    unfold log2Acc
    by_cases h : n < 2
    · have hb : Nat.blt n 2 = true := (blt_eq_true_iff n 2).mpr h
      simp [hb]; omega
    · have hb : Nat.blt n 2 = false := (blt_eq_false_iff n 2).mpr (by omega)
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      rw [show (1 : ℕ) = 0 + 1 by rfl, log2Acc_add, _root_.pow_succ']
      have hhalf : n / 2 < 2 ^ (f + 1) := by rw [_root_.pow_succ'] at hn; omega
      have := ih (n / 2) hhalf
      omega

private def findDiv (k : ℕ) : ℕ :=
  if Nat.beq (k % 2) 0 then 2
  else if Nat.beq (k % 3) 0 then 3
  else if Nat.beq (k % 5) 0 then 5
  else if Nat.beq (k % 7) 0 then 7
  else if Nat.beq (k % 11) 0 then 11
  else if Nat.beq (k % 13) 0 then 13
  else if Nat.beq (k % 17) 0 then 17
  else if Nat.beq (k % 19) 0 then 19
  else if Nat.beq (k % 23) 0 then 23
  else if Nat.beq (k % 29) 0 then 29
  else if Nat.beq (k % 31) 0 then 31
  else k

private lemma findDiv_prime_and_dvd {k : ℕ} (hk2 : 2 ≤ k) (hk_lt : k < 1369) :
    (findDiv k).Prime ∧ findDiv k ∣ k := by
  unfold findDiv
  simp only [Nat.beq_eq]
  split_ifs with h2 h3 h5 h7 h11 h13 h17 h19 h23 h29 h31
  · exact ⟨by norm_num, Nat.dvd_of_mod_eq_zero h2⟩
  · exact ⟨by norm_num, Nat.dvd_of_mod_eq_zero h3⟩
  · exact ⟨by norm_num, Nat.dvd_of_mod_eq_zero h5⟩
  · exact ⟨by norm_num, Nat.dvd_of_mod_eq_zero h7⟩
  · exact ⟨by norm_num, Nat.dvd_of_mod_eq_zero h11⟩
  · exact ⟨by norm_num, Nat.dvd_of_mod_eq_zero h13⟩
  · exact ⟨by norm_num, Nat.dvd_of_mod_eq_zero h17⟩
  · exact ⟨by norm_num, Nat.dvd_of_mod_eq_zero h19⟩
  · exact ⟨by norm_num, Nat.dvd_of_mod_eq_zero h23⟩
  · exact ⟨by norm_num, Nat.dvd_of_mod_eq_zero h29⟩
  · exact ⟨by norm_num, Nat.dvd_of_mod_eq_zero h31⟩
  · refine ⟨?_, dvd_rfl⟩
    by_contra hnp
    have hmf_p : k.minFac.Prime := Nat.minFac_prime (by omega)
    have hmf_dvd : k.minFac ∣ k := Nat.minFac_dvd k
    have hmf_sq : k.minFac ^ 2 ≤ k := by
      have := Nat.minFac_sq_le_self (by omega) hnp
      nlinarith
    have hmf_lt37 : k.minFac < 37 := by nlinarith
    have hsmall : ∀ q < 37, q.Prime →
        q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 ∨
        q = 17 ∨ q = 19 ∨ q = 23 ∨ q = 29 ∨ q = 31 := by decide
    rcases hsmall k.minFac hmf_lt37 hmf_p with
      h | h | h | h | h | h | h | h | h | h | h <;>
      (rw [h] at hmf_dvd; have := Nat.mod_eq_zero_of_dvd hmf_dvd; omega)

private def weightAcc : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, l, r => (l, r)
  | f + 1, k, l, r =>
    if Nat.ble k 1 then (l, r)
    else
      let p := findDiv k
      if Nat.beq p 2 then weightAcc f (k / 2) l (r + 2)
      else if Nat.beq (p % 4) 1 then weightAcc f (k / p) (l + (log2Acc 21 (p * p) 0 + 1)) r
      else weightAcc f (k / p) l (r + log2Acc 21 (p * p) 0)

private lemma weightAcc_spec (f k a1 a23 l r : ℕ)
    (hk1 : 1 ≤ k) (hk_lt : k < 1369) (hf : k < 2 ^ f)
    (ha1 : a1 ^ 2 ≤ 2 ^ l) (ha23 : 2 ^ r ≤ a23 ^ 2) :
    (a1 * part1 k) ^ 2 ≤ 2 ^ (weightAcc f k l r).1 ∧
    2 ^ (weightAcc f k l r).2 ≤ (a23 * part23 k) ^ 2 := by
  induction f generalizing k a1 a23 l r with
  | zero => simp at hf; omega
  | succ f ih =>
    unfold weightAcc
    by_cases hle1 : k ≤ 1
    · have hble : Nat.ble k 1 = true := Nat.ble_eq.mpr hle1
      have hk_eq1 : k = 1 := by omega
      subst hk_eq1
      simp [hble, part1_one, part23_one, ha1, ha23]
    · have hble : Nat.ble k 1 = false := by
        cases h : Nat.ble k 1
        · rfl
        · exfalso; exact hle1 (Nat.ble_eq.mp h)
      simp only [hble, Bool.false_eq_true, ↓reduceIte]
      have hk2 : 2 ≤ k := by omega
      set p := findDiv k
      have hp_prime : p.Prime := (findDiv_prime_and_dvd hk2 hk_lt).1
      have hp_dvd : p ∣ k := (findDiv_prime_and_dvd hk2 hk_lt).2
      have hp_ge2 : 2 ≤ p := hp_prime.two_le
      have hp_le : p ≤ k := Nat.le_of_dvd (by omega) hp_dvd
      have hq_pos : 1 ≤ k / p := Nat.div_pos hp_le hp_prime.pos
      have hq_lt : k / p < 1369 := lt_of_le_of_lt (Nat.div_le_self k p) hk_lt
      have hq_f : k / p < 2 ^ f := by
        rw [_root_.pow_succ'] at hf
        have : k / p ≤ k / 2 := Nat.div_le_div_left hp_ge2 (by norm_num)
        omega
      have hk_eq : k = p * (k / p) := (Nat.mul_div_cancel' hp_dvd).symm
      have hp1_eq : part1 k = part1 p * part1 (k / p) := by
        conv_lhs => rw [hk_eq]
        exact part1_mul hp_prime.ne_zero (by omega)
      have hp23_eq : part23 k = part23 p * part23 (k / p) := by
        conv_lhs => rw [hk_eq]
        exact part23_mul hp_prime.ne_zero (by omega)
      have hpp_lt : p * p < 2 ^ (21 + 1) := by
        have hp_le' : p ≤ 1368 := by omega
        have h1 : p * p ≤ 1368 * 1368 := Nat.mul_le_mul hp_le' hp_le'
        omega
      have hpp_ge1 : 1 ≤ p * p := by nlinarith
      simp only [Nat.beq_eq]
      split_ifs with hp2 hp4
      · -- p = 2
        have hp1_2 : part1 p = 1 := by rw [part1_prime hp_prime, hp2]; decide
        have hp23_2 : part23 p = 2 := by rw [part23_prime hp_prime, hp2]; decide
        have ha23' : 2 ^ (r + 2) ≤ (a23 * 2) ^ 2 := by
          rw [pow_add, mul_pow]
          exact Nat.mul_le_mul_right (2 ^ 2) ha23
        have hq_pos2 : 1 ≤ k / 2 := by simpa [hp2] using hq_pos
        have hq_lt2 : k / 2 < 1369 := by simpa [hp2] using hq_lt
        have hq_f2 : k / 2 < 2 ^ f := by simpa [hp2] using hq_f
        have hres := ih (k / 2) a1 (a23 * 2) l (r + 2) hq_pos2 hq_lt2 hq_f2 ha1 ha23'
        rw [hp1_eq, hp23_eq, hp1_2, hp23_2, hp2, one_mul]
        simpa [mul_assoc] using hres
      · -- p ≠ 2, p % 4 = 1
        have hp1_p : part1 p = p := by rw [part1_prime hp_prime]; simp [hp4]
        have hp23_p : part23 p = 1 := by rw [part23_prime hp_prime]; simp [hp4]
        have hlt := lt_pow_log2Acc_succ 21 (p * p) hpp_lt
        have hsq : p ^ 2 ≤ 2 ^ (log2Acc 21 (p * p) 0 + 1) := by rw [sq]; omega
        have ha1' : (a1 * p) ^ 2 ≤ 2 ^ (l + (log2Acc 21 (p * p) 0 + 1)) := by
          rw [mul_pow, pow_add]
          exact Nat.mul_le_mul ha1 hsq
        have hres := ih (k / p) (a1 * p) a23 (l + (log2Acc 21 (p * p) 0 + 1)) r
          hq_pos hq_lt hq_f ha1' ha23
        rw [hp1_eq, hp23_eq, hp1_p, hp23_p, one_mul]
        simpa [mul_assoc] using hres
      · -- p ≠ 2, p % 4 ≠ 1
        have hp1_p : part1 p = 1 := by rw [part1_prime hp_prime]; simp [hp4]
        have hp23_p : part23 p = p := by rw [part23_prime hp_prime]; simp [hp4]
        have hle := pow_log2Acc_le 21 (p * p) hpp_ge1
        have hsq : 2 ^ log2Acc 21 (p * p) 0 ≤ p ^ 2 := by rw [sq]; exact hle
        have ha23' : 2 ^ (r + log2Acc 21 (p * p) 0) ≤ (a23 * p) ^ 2 := by
          rw [pow_add, mul_pow]
          exact Nat.mul_le_mul ha23 hsq
        have hres := ih (k / p) a1 (a23 * p) l (r + log2Acc 21 (p * p) 0)
          hq_pos hq_lt hq_f ha1 ha23'
        rw [hp1_eq, hp23_eq, hp1_p, hp23_p, one_mul]
        simpa [mul_assoc] using hres

private def checkTree : ℕ → ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, k, l, r =>
    match weightAcc 11 k l r with
    | (l', r') =>
      if (Nat.blt k 3 || Nat.ble (l' + 4) r') then some (l', r') else none
  | d + 1, k, l, r =>
    match checkTree d k l r with
    | none => none
    | some (l1, r1) => checkTree d (k + 2 ^ d) l1 r1

private lemma checkTree_sound (d k l r l_end r_end : ℕ)
    (hk1 : 1 ≤ k) (hbound : k + 2 ^ d ≤ 1369)
    (hl : (part1 ((k - 1) !)) ^ 2 ≤ 2 ^ l)
    (hr : 2 ^ r ≤ (part23 ((k - 1) !)) ^ 2)
    (hres : checkTree d k l r = some (l_end, r_end)) :
    ((part1 ((k + 2 ^ d - 1) !)) ^ 2 ≤ 2 ^ l_end ∧
     2 ^ r_end ≤ (part23 ((k + 2 ^ d - 1) !)) ^ 2) ∧
    (∀ n, k ≤ n → n < k + 2 ^ d → 3 ≤ n → 4 * part1 (n !) ≤ part23 (n !)) := by
  induction d generalizing k l r l_end r_end with
  | zero =>
    unfold checkTree at hres
    dsimp only at hres
    set w := weightAcc 11 k l r
    have hw_eq : (w.1, w.2) = weightAcc 11 k l r := rfl
    split_ifs at hres with hcond
    · injection hres with hpair
      have hl_eq : w.1 = l_end := congrArg Prod.fst hpair
      have hr_eq : w.2 = r_end := congrArg Prod.snd hpair
      have hspec := weightAcc_spec 11 k (part1 ((k - 1) !)) (part23 ((k - 1) !)) l r
        hk1 (by omega) (by omega) hl hr
      have hfact_step : k ! = (k - 1) ! * k := by
        cases k with
        | zero => omega
        | succ m => simp [Nat.factorial_succ, mul_comm]
      have hp1_step : part1 ((k - 1) !) * part1 k = part1 (k !) := by
        rw [hfact_step, part1_mul (Nat.factorial_ne_zero _) (by omega)]
      have hp23_step : part23 ((k - 1) !) * part23 k = part23 (k !) := by
        rw [hfact_step, part23_mul (Nat.factorial_ne_zero _) (by omega)]
      rw [hp1_step, hp23_step] at hspec
      have heq_idx : k + 2 ^ 0 - 1 = k := by omega
      rw [heq_idx, ← hl_eq, ← hr_eq]
      refine ⟨hspec, ?_⟩
      intro n hkn hnlt hn3
      have hnk : n = k := by omega
      rw [hnk]
      have hblt : Nat.blt k 3 = false := (blt_eq_false_iff k 3).mpr (by omega)
      simp only [hblt, Bool.false_or, Nat.ble_eq] at hcond
      have hpow : 2 ^ (w.1 + 4) ≤ 2 ^ w.2 := Nat.pow_le_pow_right (by norm_num) hcond
      rw [pow_add] at hpow
      have hsq : (4 * part1 (k !)) ^ 2 ≤ (part23 (k !)) ^ 2 := by
        calc (4 * part1 (k !)) ^ 2 = (part1 (k !)) ^ 2 * 2 ^ 4 := by ring
          _ ≤ 2 ^ w.1 * 2 ^ 4 := Nat.mul_le_mul_right _ hspec.1
          _ ≤ 2 ^ w.2 := hpow
          _ ≤ (part23 (k !)) ^ 2 := hspec.2
      nlinarith
  | succ d ih =>
    unfold checkTree at hres
    cases h1 : checkTree d k l r with
    | none => simp [h1] at hres
    | some p1 =>
      rw [h1] at hres
      obtain ⟨l1, r1⟩ := p1
      have hpow_d : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
      have h2d_pos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      obtain ⟨⟨hl1, hr1⟩, hall1⟩ := ih k l r l1 r1 hk1 (by omega) hl hr h1
      obtain ⟨⟨hl2, hr2⟩, hall2⟩ := ih (k + 2 ^ d) l1 r1 l_end r_end (by omega) (by omega) hl1 hr1 hres
      have hidx2 : k + 2 ^ d + 2 ^ d - 1 = k + 2 ^ (d + 1) - 1 := by omega
      rw [hidx2] at hl2 hr2
      refine ⟨⟨hl2, hr2⟩, ?_⟩
      intro n hkn hnlt hn3
      by_cases hmid : n < k + 2 ^ d
      · exact hall1 n hkn hmid hn3
      · exact hall2 n (by omega) (by omega) hn3

private def checkSmall1152 : Bool :=
  match checkTree 10 1 0 0 with
  | none => false
  | some (l1, r1) => (checkTree 7 1025 l1 r1).isSome

private lemma checkSmall1152_ok : checkSmall1152 = true := rfl

private lemma four_mul_part1_le_part23_small {n : ℕ} (hn3 : 3 ≤ n) (hnlt : n < 1100) :
    4 * part1 (n !) ≤ part23 (n !) := by
  have hok := checkSmall1152_ok
  unfold checkSmall1152 at hok
  cases h1 : checkTree 10 1 0 0 with
  | none => simp [h1] at hok
  | some p1 =>
    rw [h1] at hok
    obtain ⟨l1, r1⟩ := p1
    cases h2 : checkTree 7 1025 l1 r1 with
    | none => simp [h2] at hok
    | some p2 =>
      obtain ⟨l2, r2⟩ := p2
      have h0l : (part1 ((1 - 1) !)) ^ 2 ≤ 2 ^ 0 := by simp [part1_one]
      have h0r : 2 ^ 0 ≤ (part23 ((1 - 1) !)) ^ 2 := by simp [part23_one]
      obtain ⟨⟨hl1, hr1⟩, hall1⟩ := checkTree_sound 10 1 0 0 l1 r1
        (by norm_num) (by norm_num) h0l h0r h1
      have hidx : 1 + 2 ^ 10 - 1 = 1025 - 1 := by norm_num
      rw [hidx] at hl1 hr1
      obtain ⟨_, hall2⟩ := checkTree_sound 7 1025 l1 r1 l2 r2
        (by norm_num) (by norm_num) hl1 hr1 h2
      by_cases hn1025 : n < 1025
      · exact hall1 n (by omega) hn1025 hn3
      · exact hall2 n (by omega) (by omega) hn3

/-! ### Per-integer log comparison and `E(n)` -/

private lemma chi4_pow (p j : ℕ) : chi4 (p ^ j) = (chi4 p) ^ j := by
  induction j with
  | zero => simp [chi4]
  | succ j ih => rw [pow_succ, pow_succ, chi4_mul, ih]

private lemma sum_neg_one_pow_Icc (a : ℕ) :
    ∑ j ∈ Icc 1 a, ((-1 : ℝ) ^ j) = if Odd a then -1 else 0 := by
  induction a with
  | zero => simp
  | succ k ih =>
    rw [show Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) by
      ext j; simp only [mem_Icc, mem_insert]; omega]
    rw [sum_insert (by simp), ih]
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have h1 : ¬ Odd (m + m) := by rw [← two_mul]; exact Nat.not_odd_iff_even.mpr (even_two_mul m)
      have h2 : Odd (m + m + 1) := ⟨m, by omega⟩
      simp only [h1, h2, ↓reduceIte, add_zero]
      exact h2.neg_one_pow
    · have h1 : Odd (2 * m + 1) := ⟨m, rfl⟩
      have h2 : ¬ Odd (2 * m + 1 + 1) := by
        rw [Nat.not_odd_iff_even]; exact ⟨m + 1, by omega⟩
      have hev : Even (2 * m + 1 + 1) := ⟨m + 1, by omega⟩
      simp only [h1, h2, ↓reduceIte, hev.neg_one_pow]
      ring

private lemma sum_divisors_chi4_vonMangoldt {k : ℕ} (hk : 1 ≤ k) :
    ∑ d ∈ k.divisors, (chi4 d : ℝ) * Λ d =
      ∑ p ∈ k.primeFactors, ∑ j ∈ Icc 1 (k.factorization p), (chi4 (p ^ j) : ℝ) * Real.log p := by
  have hk0 : k ≠ 0 := by omega
  have hbi : (k.divisors.filter IsPrimePow) =
      k.primeFactors.biUnion (fun p ↦ (Icc 1 (k.factorization p)).image (fun j ↦ p ^ j)) := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, mem_biUnion, mem_image, mem_Icc]
    constructor
    · rintro ⟨⟨hdk, _⟩, hpp⟩
      rw [isPrimePow_nat_iff] at hpp
      obtain ⟨p, j, hp, hj, rfl⟩ := hpp
      have hp_dvd : p ∣ k := dvd_trans (dvd_pow_self p hj.ne') hdk
      have hp_mem : p ∈ k.primeFactors := hp.mem_primeFactors hp_dvd hk0
      have hj_le : j ≤ k.factorization p := by
        rw [← hp.pow_dvd_iff_le_factorization hk0]; exact hdk
      exact ⟨p, hp_mem, j, ⟨hj, hj_le⟩, rfl⟩
    · rintro ⟨p, hp_mem, j, ⟨hj1, hj_le⟩, rfl⟩
      have hp := Nat.prime_of_mem_primeFactors hp_mem
      refine ⟨⟨(hp.pow_dvd_iff_le_factorization hk0).mpr hj_le, hk0⟩, ?_⟩
      exact hp.isPrimePow.pow (by omega)
  calc ∑ d ∈ k.divisors, (chi4 d : ℝ) * Λ d
      = ∑ d ∈ k.divisors.filter IsPrimePow, (chi4 d : ℝ) * Λ d := by
        symm
        refine sum_subset (filter_subset _ _) fun d hd hnot ↦ ?_
        simp only [mem_filter] at hnot
        have : ¬ IsPrimePow d := fun h ↦ hnot ⟨hd, h⟩
        simp [vonMangoldt_eq_zero_iff.mpr this]
    _ = ∑ d ∈ k.primeFactors.biUnion (fun p ↦ (Icc 1 (k.factorization p)).image (fun j ↦ p ^ j)),
          (chi4 d : ℝ) * Λ d := by rw [hbi]
    _ = ∑ p ∈ k.primeFactors, ∑ d ∈ (Icc 1 (k.factorization p)).image (fun j ↦ p ^ j),
          (chi4 d : ℝ) * Λ d := by
        refine sum_biUnion ?_
        intro p₁ hp₁ p₂ hp₂ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro d hd₁ hd₂
        simp only [mem_image, mem_Icc] at hd₁ hd₂
        obtain ⟨j₁, ⟨hj₁, _⟩, rfl⟩ := hd₁
        obtain ⟨j₂, ⟨hj₂, _⟩, heq⟩ := hd₂
        have h1 := Nat.prime_of_mem_primeFactors hp₁
        have h2 := Nat.prime_of_mem_primeFactors hp₂
        exact hne ((h2.pow_inj' h1 (by omega) (by omega) heq).1.symm)
    _ = ∑ p ∈ k.primeFactors, ∑ j ∈ Icc 1 (k.factorization p),
          (chi4 (p ^ j) : ℝ) * Real.log p := by
        refine sum_congr rfl fun p hp ↦ ?_
        have hpr := Nat.prime_of_mem_primeFactors hp
        rw [sum_image (fun a _ b _ hab ↦ Nat.pow_right_injective hpr.two_le hab)]
        refine sum_congr rfl fun j hj ↦ ?_
        simp only [mem_Icc] at hj
        rw [vonMangoldt_apply_pow (by omega), vonMangoldt_apply_prime hpr]

private lemma log_part1_sub_log_part23_le {k : ℕ} (hk : 1 ≤ k) :
    Real.log (part1 k) - Real.log (part23 k) ≤
      (∑ d ∈ k.divisors, (chi4 d : ℝ) * Λ d) -
      (k.factorization 2 : ℝ) * Real.log 2 -
      (if 9 ∣ k then 2 * Real.log 3 else 0) -
      (if 49 ∣ k then 2 * Real.log 7 else 0) := by
  have hk0 : k ≠ 0 := by omega
  have hlp1 : Real.log (part1 k) =
      ∑ p ∈ k.primeFactors with p % 4 = 1, (k.factorization p : ℝ) * Real.log p := by
    unfold part1
    rw [Nat.cast_prod, Real.log_prod]
    · refine sum_congr rfl fun p _ ↦ by rw [Nat.cast_pow, Real.log_pow]
    · intro p hp
      simp only [mem_filter] at hp
      exact Nat.cast_ne_zero.mpr (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp.1).ne_zero)
  have hlp23 : Real.log (part23 k) =
      ∑ p ∈ k.primeFactors with p % 4 ≠ 1, (k.factorization p : ℝ) * Real.log p := by
    unfold part23
    rw [Nat.cast_prod, Real.log_prod]
    · refine sum_congr rfl fun p _ ↦ by rw [Nat.cast_pow, Real.log_pow]
    · intro p hp
      simp only [mem_filter] at hp
      exact Nat.cast_ne_zero.mpr (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp.1).ne_zero)
  have hlhs : Real.log (part1 k) - Real.log (part23 k) =
      ∑ p ∈ k.primeFactors,
        if p % 4 = 1 then (k.factorization p : ℝ) * Real.log p
        else -((k.factorization p : ℝ) * Real.log p) := by
    rw [hlp1, hlp23, sum_filter, sum_filter, ← sum_sub_distrib]
    refine sum_congr rfl fun p _ ↦ ?_
    by_cases h1 : p % 4 = 1 <;> simp [h1]
  have h2_term : (k.factorization 2 : ℝ) * Real.log 2 =
      ∑ p ∈ k.primeFactors, if p = 2 then (k.factorization p : ℝ) * Real.log p else 0 := by
    rw [sum_ite_eq']
    split_ifs with h2
    · rfl
    · have h0 : k.factorization 2 = 0 := by
        rw [← Finsupp.notMem_support_iff, Nat.support_factorization]; exact h2
      simp [h0]
  have h9_term : (if 9 ∣ k then 2 * Real.log 3 else 0) =
      ∑ p ∈ k.primeFactors, if p = 3 ∧ 2 ≤ k.factorization p then 2 * Real.log p else 0 := by
    have hp3 : Nat.Prime 3 := by norm_num
    have hiff : 9 ∣ k ↔ 3 ∈ k.primeFactors ∧ 2 ≤ k.factorization 3 := by
      rw [show (9 : ℕ) = 3 ^ 2 by norm_num, hp3.pow_dvd_iff_le_factorization hk0]
      constructor
      · intro h2
        exact ⟨hp3.mem_primeFactors (dvd_trans (by norm_num : 3 ∣ 3 ^ 2)
          ((hp3.pow_dvd_iff_le_factorization hk0).mpr h2)) hk0, h2⟩
      · exact And.right
    by_cases h3 : 3 ∈ k.primeFactors
    · rw [Finset.sum_eq_single 3 (fun p _ hp3' ↦ by simp [hp3']) (fun h ↦ False.elim (h h3))]
      by_cases h2 : 2 ≤ k.factorization 3
      · have h9 : 9 ∣ k := hiff.mpr ⟨h3, h2⟩
        simp [h9, h2]
      · have h9 : ¬ 9 ∣ k := fun hd ↦ h2 (hiff.mp hd).2
        simp [h9, h2]
    · have hnot9 : ¬ 9 ∣ k := by rw [hiff]; tauto
      simp only [hnot9, ↓reduceIte]
      symm
      refine sum_eq_zero fun p hp ↦ ?_
      split_ifs with h
      · exact False.elim (h3 (h.1 ▸ hp))
      · rfl
  have h49_term : (if 49 ∣ k then 2 * Real.log 7 else 0) =
      ∑ p ∈ k.primeFactors, if p = 7 ∧ 2 ≤ k.factorization p then 2 * Real.log p else 0 := by
    have hp7 : Nat.Prime 7 := by norm_num
    have hiff : 49 ∣ k ↔ 7 ∈ k.primeFactors ∧ 2 ≤ k.factorization 7 := by
      rw [show (49 : ℕ) = 7 ^ 2 by norm_num, hp7.pow_dvd_iff_le_factorization hk0]
      constructor
      · intro h2
        exact ⟨hp7.mem_primeFactors (dvd_trans (by norm_num : 7 ∣ 7 ^ 2)
          ((hp7.pow_dvd_iff_le_factorization hk0).mpr h2)) hk0, h2⟩
      · exact And.right
    by_cases h7 : 7 ∈ k.primeFactors
    · rw [Finset.sum_eq_single 7 (fun p _ hp7' ↦ by simp [hp7']) (fun h ↦ False.elim (h h7))]
      by_cases h2 : 2 ≤ k.factorization 7
      · have h49 : 49 ∣ k := hiff.mpr ⟨h7, h2⟩
        simp [h49, h2]
      · have h49 : ¬ 49 ∣ k := fun hd ↦ h2 (hiff.mp hd).2
        simp [h49, h2]
    · have hnot49 : ¬ 49 ∣ k := by rw [hiff]; tauto
      simp only [hnot49, ↓reduceIte]
      symm
      refine sum_eq_zero fun p hp ↦ ?_
      split_ifs with h
      · exact False.elim (h7 (h.1 ▸ hp))
      · rfl
  rw [hlhs, sum_divisors_chi4_vonMangoldt hk, h2_term, h9_term, h49_term]
  simp only [← sum_sub_distrib]
  refine sum_le_sum fun p hp ↦ ?_
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hlogp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpr.one_le)
  set a := k.factorization p
  have ha1 : 1 ≤ a := by
    have : a ≠ 0 := by
      rw [← Finsupp.mem_support_iff, Nat.support_factorization]; exact hp
    omega
  rcases hpr.eq_two_or_odd with rfl | hodd
  · -- p = 2
    have hsum0 : ∑ j ∈ Icc 1 a, (chi4 (2 ^ j) : ℝ) * Real.log 2 = 0 := by
      refine sum_eq_zero fun j hj ↦ ?_
      simp only [mem_Icc] at hj
      have hchi : chi4 (2 ^ j) = 0 := by
        rw [chi4_pow]; have : chi4 2 = 0 := by decide
        rw [this, zero_pow (by omega)]
      simp [hchi]
    simp [hsum0]
  · have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases hmod4 with h1 | h3
    · -- p % 4 = 1
      have hchi_p : chi4 p = 1 := by unfold chi4; omega
      have hsum : ∑ j ∈ Icc 1 a, (chi4 (p ^ j) : ℝ) * Real.log p = (a : ℝ) * Real.log p := by
        calc ∑ j ∈ Icc 1 a, (chi4 (p ^ j) : ℝ) * Real.log p
            = ∑ _j ∈ Icc 1 a, Real.log p := by
              refine sum_congr rfl fun j _ ↦ ?_
              rw [chi4_pow, hchi_p, one_pow]; simp
          _ = (a : ℝ) * Real.log p := by simp
      have hp2 : p ≠ 2 := by omega
      have hp3 : p ≠ 3 := by omega
      have hp7 : p ≠ 7 := by omega
      simp [h1, hsum, hp2, hp3, hp7]
    · -- p % 4 = 3
      have hchi_p : chi4 p = -1 := by unfold chi4; omega
      have hsum : ∑ j ∈ Icc 1 a, (chi4 (p ^ j) : ℝ) * Real.log p =
          (if Odd a then -1 else 0) * Real.log p := by
        rw [← sum_mul, ← sum_neg_one_pow_Icc]
        refine congrArg (· * Real.log p) (sum_congr rfl fun j _ ↦ ?_)
        rw [chi4_pow, hchi_p]
        push_cast
        rfl
      have hp2 : p ≠ 2 := by omega
      simp only [show p % 4 ≠ 1 by omega, hp2, ↓reduceIte, hsum, sub_zero]
      -- Need: -(a * log p) ≤ (if Odd a then -1 else 0) * log p - (p=3∧2≤a) - (p=7∧2≤a)
      have ha_bound : -((a : ℝ)) ≤ (if Odd a then (-1 : ℝ) else 0) - (if 2 ≤ a then 2 else 0) := by
        by_cases ha2 : 2 ≤ a
        · simp only [ha2, ↓reduceIte]
          split_ifs with hodd_a
          · have ha3 : 3 ≤ a := by
              rcases hodd_a with ⟨m, hm⟩; omega
            have : (3 : ℝ) ≤ a := by exact_mod_cast ha3
            linarith
          · have : (2 : ℝ) ≤ a := by exact_mod_cast ha2
            linarith
        · have ha_eq1 : a = 1 := by omega
          rw [ha_eq1]
          simp [show Odd 1 from ⟨0, rfl⟩]
      have hmul := mul_le_mul_of_nonneg_right ha_bound hlogp
      have hsub37 : (if p = 3 ∧ 2 ≤ a then 2 * Real.log p else 0) +
          (if p = 7 ∧ 2 ≤ a then 2 * Real.log p else 0) ≤
          (if 2 ≤ a then (2 : ℝ) else 0) * Real.log p := by
        by_cases ha2 : 2 ≤ a
        · by_cases hp3 : p = 3
          · subst hp3; simp [ha2]
          · by_cases hp7 : p = 7
            · subst hp7; simp [ha2]
            · simp [ha2, hp3, hp7]; linarith
        · simp [ha2]
      nlinarith

private noncomputable def E (n : ℕ) : ℝ :=
  ∑ d ∈ Ioc 0 n, (chi4 d : ℝ) * Λ d * (n / d : ℕ)

private lemma E_eq_sum_divisors (n : ℕ) :
    E n = ∑ k ∈ Ioc 0 n, ∑ d ∈ k.divisors, (chi4 d : ℝ) * Λ d := by
  symm
  have hswap :
      ∑ k ∈ Ioc 0 n, ∑ d ∈ k.divisors, (chi4 d : ℝ) * Λ d =
      ∑ d ∈ Ioc 0 n, ∑ k ∈ (Ioc 0 n).filter (fun k ↦ d ∣ k), (chi4 d : ℝ) * Λ d := by
    trans ∑ k ∈ Ioc 0 n, ∑ d ∈ Ioc 0 n, if d ∣ k then (chi4 d : ℝ) * Λ d else 0
    · refine sum_congr rfl fun k hk ↦ ?_
      rw [← sum_filter]
      refine sum_congr ?_ fun _ _ ↦ rfl
      ext d
      simp only [Nat.mem_divisors, mem_filter, mem_Ioc] at hk ⊢
      constructor
      · rintro ⟨hdk, _⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hdk hk.1, (Nat.le_of_dvd hk.1 hdk).trans hk.2⟩, hdk⟩
      · rintro ⟨_, hdk⟩
        exact ⟨hdk, hk.1.ne'⟩
    · rw [sum_comm]
      refine sum_congr rfl fun d _ ↦ by rw [sum_filter]
  rw [hswap]
  unfold E
  refine sum_congr rfl fun d hd ↦ ?_
  rw [sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  simp only [mem_Ioc] at hd
  have hcard : ((Ioc 0 n).filter (fun k ↦ d ∣ k)).card = n / d := by
    have hbij : ((Ioc 0 n).filter (fun k ↦ d ∣ k)) = (Ioc 0 (n / d)).image (fun m ↦ d * m) := by
      ext k
      simp only [mem_filter, mem_Ioc, mem_image]
      constructor
      · rintro ⟨⟨hk0, hkx⟩, ⟨m, rfl⟩⟩
        exact ⟨m, ⟨Nat.pos_of_mul_pos_left hk0,
          (Nat.le_div_iff_mul_le hd.1).mpr (by rw [mul_comm]; exact hkx)⟩, rfl⟩
      · rintro ⟨m, ⟨hm0, hmx⟩, rfl⟩
        exact ⟨⟨Nat.mul_pos hd.1 hm0, by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd.1).mp hmx⟩,
          dvd_mul_right d m⟩
    rw [hbij, card_image_of_injective _ (fun a b hab ↦ mul_left_cancel₀ hd.1.ne' hab), Nat.card_Ioc]
    simp
  exact_mod_cast hcard

private lemma card_Ioc_dvd (n d : ℕ) (hd : 0 < d) :
    ((Ioc 0 n).filter (fun k ↦ d ∣ k)).card = n / d := by
  have hbij : ((Ioc 0 n).filter (fun k ↦ d ∣ k)) = (Ioc 0 (n / d)).image (fun m ↦ d * m) := by
    ext k
    simp only [mem_filter, mem_Ioc, mem_image]
    constructor
    · rintro ⟨⟨hk0, hkx⟩, ⟨m, rfl⟩⟩
      exact ⟨m, ⟨Nat.pos_of_mul_pos_left hk0,
        (Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm]; exact hkx)⟩, rfl⟩
    · rintro ⟨m, ⟨hm0, hmx⟩, rfl⟩
      exact ⟨⟨Nat.mul_pos hd hm0, by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp hmx⟩,
        dvd_mul_right d m⟩
  rw [hbij, card_image_of_injective _ (fun a b hab ↦ mul_left_cancel₀ hd.ne' hab), Nat.card_Ioc]
  simp

private lemma factorization_two_factorial_eq_sum (n : ℕ) :
    (n !).factorization 2 = ∑ k ∈ Ioc 0 n, k.factorization 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, Nat.factorization_mul (Nat.succ_ne_zero m) (Nat.factorial_ne_zero m),
      Finsupp.add_apply, ih]
    rw [show Ioc 0 (m + 1) = insert (m + 1) (Ioc 0 m) by
      ext k; simp only [mem_Ioc, mem_insert]; omega]
    rw [sum_insert (by simp)]

private lemma pollack_shapiro_analytic_lower {n x : ℕ} (hn : 2 ≤ n) (hEq : n ! + 1 = x ^ 4) :
    (((n !).factorization 2 : ℝ) - 2) * Real.log 2 +
    2 * ((n / 9 : ℕ) : ℝ) * Real.log 3 +
    2 * ((n / 49 : ℕ) : ℝ) * Real.log 7 < E n := by
  have hlt := part23_lt_four_mul_part1_of_eq hn hEq
  have hlog_lt : Real.log (part23 (n !)) < Real.log (4 * part1 (n !)) := by
    apply Real.log_lt_log (by exact_mod_cast part23_pos _)
    exact_mod_cast hlt
  have hlog4 : Real.log (4 * part1 (n !) : ℝ) = 2 * Real.log 2 + Real.log (part1 (n !)) := by
    rw [Real.log_mul (by norm_num) (by exact_mod_cast (part1_pos _).ne'),
      show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  rw [hlog4] at hlog_lt
  have hIoc : Icc 1 n = Ioc 0 n := by ext k; simp only [mem_Icc, mem_Ioc]; omega
  have hp1_log : Real.log (part1 (n !)) = ∑ k ∈ Ioc 0 n, Real.log (part1 k) := by
    rw [part1_factorial, hIoc, Nat.cast_prod, Real.log_prod]
    intro k _; exact_mod_cast (part1_pos k).ne'
  have hp23_log : Real.log (part23 (n !)) = ∑ k ∈ Ioc 0 n, Real.log (part23 k) := by
    rw [part23_factorial, hIoc, Nat.cast_prod, Real.log_prod]
    intro k _; exact_mod_cast (part23_pos k).ne'
  have hsum_le : Real.log (part1 (n !)) - Real.log (part23 (n !)) ≤
      E n - ((n !).factorization 2 : ℝ) * Real.log 2 -
      2 * ((n / 9 : ℕ) : ℝ) * Real.log 3 -
      2 * ((n / 49 : ℕ) : ℝ) * Real.log 7 := by
    rw [hp1_log, hp23_log, ← sum_sub_distrib, E_eq_sum_divisors,
      factorization_two_factorial_eq_sum, Nat.cast_sum, sum_mul]
    have h9 : 2 * ((n / 9 : ℕ) : ℝ) * Real.log 3 =
        ∑ k ∈ Ioc 0 n, if 9 ∣ k then 2 * Real.log 3 else 0 := by
      rw [← sum_filter, sum_const, card_Ioc_dvd n 9 (by norm_num), nsmul_eq_mul]; ring
    have h49 : 2 * ((n / 49 : ℕ) : ℝ) * Real.log 7 =
        ∑ k ∈ Ioc 0 n, if 49 ∣ k then 2 * Real.log 7 else 0 := by
      rw [← sum_filter, sum_const, card_Ioc_dvd n 49 (by norm_num), nsmul_eq_mul]; ring
    rw [h9, h49]
    simp only [← sum_sub_distrib]
    refine sum_le_sum fun k hk ↦ ?_
    simp only [mem_Ioc] at hk
    exact log_part1_sub_log_part23_le hk.1
  linarith

private lemma factorization_two_factorial_ge {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) - Real.log n / Real.log 2 - 1 ≤ ((n !).factorization 2 : ℝ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hpad : (n !).factorization 2 = padicValNat 2 (n !) :=
    Nat.factorization_def (n !) Nat.prime_two
  rw [hpad]
  have hleg := sub_one_mul_padicValNat_factorial (p := 2) n
  simp only [show 2 - 1 = 1 by norm_num, one_mul] at hleg
  have hdigits_le : (Nat.digits 2 n).sum ≤ (Nat.digits 2 n).length := by
    have hall : ∀ d ∈ Nat.digits 2 n, d ≤ 1 := by
      intro d hd
      have := Nat.digits_lt_base (by norm_num) hd
      omega
    have := List.sum_le_length_nsmul (Nat.digits 2 n) 1 hall
    simpa using this
  have hlen : (Nat.digits 2 n).length = Nat.log 2 n + 1 :=
    Nat.length_digits 2 n (by norm_num) (by omega)
  have hnat : n ≤ padicValNat 2 (n !) + Nat.log 2 n + 1 := by omega
  have hreal : (n : ℝ) ≤ (padicValNat 2 (n !) : ℝ) + (Nat.log 2 n : ℝ) + 1 := by
    exact_mod_cast hnat
  have hlog_le : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log n := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hlog2_pos : 0 < Real.log 2 := by linarith [log_two_lo]
  have hdiv : (Nat.log 2 n : ℝ) ≤ Real.log n / Real.log 2 :=
    (le_div_iff₀ hlog2_pos).mpr hlog_le
  linarith

/-! ### Leibniz series bounds and `|F(y)| ≤ 5/6` -/

private noncomputable def leibnizL (m : ℕ) : ℝ :=
  ∑ j ∈ Ioc 0 m, (chi4 j : ℝ) / j

private lemma leibnizL_even (k : ℕ) : leibnizL (2 * k + 2) = leibnizL (2 * k + 1) := by
  unfold leibnizL
  rw [show Ioc 0 (2 * k + 2) = insert (2 * k + 2) (Ioc 0 (2 * k + 1)) by
    ext j; simp only [mem_Ioc, mem_insert]; omega]
  rw [sum_insert (by simp)]
  have hchi : chi4 (2 * k + 2) = 0 := by unfold chi4; omega
  simp [hchi]

private lemma leibnizL_odd_eq_range (k : ℕ) :
    leibnizL (2 * k + 1) = ∑ i ∈ range (k + 1), (-1 : ℝ) ^ i / (2 * (i : ℝ) + 1) := by
  induction k with
  | zero => simp [leibnizL, chi4]
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 2) + 1 by ring]
    have hstep : leibnizL ((2 * m + 2) + 1) =
        leibnizL (2 * m + 2) + (chi4 (2 * m + 3) : ℝ) / ((2 * m + 3 : ℕ) : ℝ) := by
      unfold leibnizL
      rw [show Ioc 0 ((2 * m + 2) + 1) = insert (2 * m + 3) (Ioc 0 (2 * m + 2)) by
        ext j; simp only [mem_Ioc, mem_insert]; omega]
      rw [sum_insert (by simp)]
      ring
    rw [hstep, leibnizL_even, ih, sum_range_succ (n := m + 1)]
    congr 1
    have hchi : (chi4 (2 * m + 3) : ℝ) = (-1 : ℝ) ^ (m + 1) := by
      unfold chi4
      rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · have hmod : (2 * (r + r) + 3) % 4 = 3 := by omega
        have hodd : Odd (r + r + 1) := ⟨r, by omega⟩
        simp [hmod, hodd.neg_one_pow]
      · have hmod : (2 * (2 * r + 1) + 3) % 4 = 1 := by omega
        have hev : Even (2 * r + 1 + 1) := ⟨r + 1, by omega⟩
        simp [hmod, hev.neg_one_pow]
    rw [hchi]
    push_cast
    ring

private lemma leibniz_pair_bounds {a : ℝ} (ha : 2 ≤ a) :
    1 / (2 * (a + 1)) - 1 / (2 * (a + 5)) ≤ 1 / a - 1 / (a + 2) ∧
    1 / a - 1 / (a + 2) ≤ 1 / (2 * (a - 1)) - 1 / (2 * (a + 3)) := by
  have ha0 : 0 < a := by linarith
  have ha1 : 0 < a - 1 := by linarith
  have ha2 : 0 < a + 2 := by linarith
  have ha3 : 0 < a + 3 := by linarith
  have ha1p : 0 < a + 1 := by linarith
  have ha5 : 0 < a + 5 := by linarith
  constructor
  · rw [div_sub_div _ _ (by positivity) (by positivity),
      div_sub_div _ _ ha0.ne' ha2.ne',
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · rw [div_sub_div _ _ ha0.ne' ha2.ne',
      div_sub_div _ _ (by positivity) (by positivity),
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

private lemma leibnizL_mod1_bounds (k : ℕ) :
    1 / (2 * (4 * (k : ℝ) + 4)) ≤ leibnizL (4 * k + 1) - Real.pi / 4 ∧
    leibnizL (4 * k + 1) - Real.pi / 4 ≤ 1 / (2 * (4 * (k : ℝ) + 2)) := by
  set s : ℕ → ℝ := fun m ↦ ∑ i ∈ range m, (-1 : ℝ) ^ i / (2 * (i : ℝ) + 1)
  have hLk : leibnizL (4 * k + 1) = s (2 * k + 1) := by
    rw [show 4 * k + 1 = 2 * (2 * k) + 1 by ring, leibnizL_odd_eq_range]
  have hN_bounds : ∀ N : ℕ,
      1 / (2 * (4 * (k : ℝ) + 4)) - 1 / (2 * (4 * ((k + N : ℕ) : ℝ) + 4)) ≤
        s (2 * k + 1) - s (2 * (k + N) + 1) ∧
      s (2 * k + 1) - s (2 * (k + N) + 1) ≤
        1 / (2 * (4 * (k : ℝ) + 2)) - 1 / (2 * (4 * ((k + N : ℕ) : ℝ) + 2)) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have hstep : s (2 * (k + N) + 1) - s (2 * (k + (N + 1)) + 1) =
          1 / (4 * ((k + N : ℕ) : ℝ) + 3) - 1 / (4 * ((k + N : ℕ) : ℝ) + 5) := by
        have h2 : s (2 * (k + (N + 1)) + 1) =
            s (2 * (k + N) + 1) +
            (-1 : ℝ) ^ (2 * (k + N) + 1) / (2 * ((2 * (k + N) + 1 : ℕ) : ℝ) + 1) +
            (-1 : ℝ) ^ (2 * (k + N) + 2) / (2 * ((2 * (k + N) + 2 : ℕ) : ℝ) + 1) := by
          simp only [s]
          rw [show 2 * (k + (N + 1)) + 1 = (2 * (k + N) + 1) + 1 + 1 by ring,
            sum_range_succ, sum_range_succ]
        rw [h2]
        have hodd : Odd (2 * (k + N) + 1) := ⟨k + N, by ring⟩
        have hev : Even (2 * (k + N) + 2) := ⟨k + N + 1, by ring⟩
        rw [hodd.neg_one_pow, hev.neg_one_pow]
        push_cast
        ring
      have hpair := leibniz_pair_bounds (a := 4 * ((k + N : ℕ) : ℝ) + 3)
        (by linarith [show (0 : ℝ) ≤ (k + N : ℕ) by positivity])
      have ha1 : 4 * ((k + N : ℕ) : ℝ) + 3 + 1 = 4 * ((k + N : ℕ) : ℝ) + 4 := by ring
      have ha5 : 4 * ((k + N : ℕ) : ℝ) + 3 + 5 = 4 * ((k + (N + 1) : ℕ) : ℝ) + 4 := by push_cast; ring
      have ha1m : 4 * ((k + N : ℕ) : ℝ) + 3 - 1 = 4 * ((k + N : ℕ) : ℝ) + 2 := by ring
      have ha3 : 4 * ((k + N : ℕ) : ℝ) + 3 + 3 = 4 * ((k + (N + 1) : ℕ) : ℝ) + 2 := by push_cast; ring
      have ha2 : 4 * ((k + N : ℕ) : ℝ) + 3 + 2 = 4 * ((k + N : ℕ) : ℝ) + 5 := by ring
      rw [ha1, ha5, ha1m, ha3, ha2] at hpair
      constructor <;> linarith [ih.1, ih.2, hstep, hpair.1, hpair.2]
  have htend_s : Filter.Tendsto (fun N : ℕ ↦ s (2 * (k + N) + 1)) Filter.atTop (nhds (Real.pi / 4)) := by
    refine Real.tendsto_sum_pi_div_four.comp ?_
    exact Filter.tendsto_atTop_mono (fun N ↦ by omega : ∀ N, N ≤ 2 * (k + N) + 1) Filter.tendsto_id
  have htend_diff : Filter.Tendsto (fun N : ℕ ↦ s (2 * k + 1) - s (2 * (k + N) + 1))
      Filter.atTop (nhds (s (2 * k + 1) - Real.pi / 4)) :=
    tendsto_const_nhds.sub htend_s
  have htend_inv4 : Filter.Tendsto (fun N : ℕ ↦ 1 / (2 * (4 * ((k + N : ℕ) : ℝ) + 4)))
      Filter.atTop (nhds 0) := by
    have hinf : Filter.Tendsto (fun N : ℕ ↦ 2 * (4 * ((k + N : ℕ) : ℝ) + 4))
        Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop_mono (fun N ↦ ?_ : ∀ N : ℕ, (N : ℝ) ≤ 2 * (4 * ((k + N : ℕ) : ℝ) + 4))
        tendsto_natCast_atTop_atTop
      push_cast; linarith
    convert tendsto_inv_atTop_zero.comp hinf using 1
    ext N; simp [one_div]
  have htend_inv2 : Filter.Tendsto (fun N : ℕ ↦ 1 / (2 * (4 * ((k + N : ℕ) : ℝ) + 2)))
      Filter.atTop (nhds 0) := by
    have hinf : Filter.Tendsto (fun N : ℕ ↦ 2 * (4 * ((k + N : ℕ) : ℝ) + 2))
        Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop_mono (fun N ↦ ?_ : ∀ N : ℕ, (N : ℝ) ≤ 2 * (4 * ((k + N : ℕ) : ℝ) + 2))
        tendsto_natCast_atTop_atTop
      push_cast; linarith
    convert tendsto_inv_atTop_zero.comp hinf using 1
    ext N; simp [one_div]
  rw [hLk]
  constructor
  · have hlim : Filter.Tendsto (fun N : ℕ ↦ 1 / (2 * (4 * (k : ℝ) + 4)) - 1 / (2 * (4 * ((k + N : ℕ) : ℝ) + 4)))
        Filter.atTop (nhds (1 / (2 * (4 * (k : ℝ) + 4)) - 0)) :=
      tendsto_const_nhds.sub htend_inv4
    simpa using le_of_tendsto_of_tendsto hlim htend_diff (Filter.Eventually.of_forall fun N ↦ (hN_bounds N).1)
  · have hlim : Filter.Tendsto (fun N : ℕ ↦ 1 / (2 * (4 * (k : ℝ) + 2)) - 1 / (2 * (4 * ((k + N : ℕ) : ℝ) + 2)))
        Filter.atTop (nhds (1 / (2 * (4 * (k : ℝ) + 2)) - 0)) :=
      tendsto_const_nhds.sub htend_inv2
    simpa using le_of_tendsto_of_tendsto htend_diff hlim (Filter.Eventually.of_forall fun N ↦ (hN_bounds N).2)

private lemma leibnizL_mod3_bounds (k : ℕ) :
    1 / (2 * (4 * (k : ℝ) + 6)) ≤ Real.pi / 4 - leibnizL (4 * k + 3) ∧
    Real.pi / 4 - leibnizL (4 * k + 3) ≤ 1 / (2 * (4 * (k : ℝ) + 4)) := by
  set s : ℕ → ℝ := fun m ↦ ∑ i ∈ range m, (-1 : ℝ) ^ i / (2 * (i : ℝ) + 1)
  have hLk : leibnizL (4 * k + 3) = s (2 * k + 2) := by
    rw [show 4 * k + 3 = 2 * (2 * k + 1) + 1 by ring, leibnizL_odd_eq_range]
  have hN_bounds : ∀ N : ℕ,
      1 / (2 * (4 * (k : ℝ) + 6)) - 1 / (2 * (4 * ((k + N : ℕ) : ℝ) + 6)) ≤
        s (2 * (k + N) + 2) - s (2 * k + 2) ∧
      s (2 * (k + N) + 2) - s (2 * k + 2) ≤
        1 / (2 * (4 * (k : ℝ) + 4)) - 1 / (2 * (4 * ((k + N : ℕ) : ℝ) + 4)) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have hstep : s (2 * (k + (N + 1)) + 2) - s (2 * (k + N) + 2) =
          1 / (4 * ((k + N : ℕ) : ℝ) + 5) - 1 / (4 * ((k + N : ℕ) : ℝ) + 7) := by
        have h2 : s (2 * (k + (N + 1)) + 2) =
            s (2 * (k + N) + 2) +
            (-1 : ℝ) ^ (2 * (k + N) + 2) / (2 * ((2 * (k + N) + 2 : ℕ) : ℝ) + 1) +
            (-1 : ℝ) ^ (2 * (k + N) + 3) / (2 * ((2 * (k + N) + 3 : ℕ) : ℝ) + 1) := by
          simp only [s]
          rw [show 2 * (k + (N + 1)) + 2 = (2 * (k + N) + 2) + 1 + 1 by ring,
            sum_range_succ, sum_range_succ]
        rw [h2]
        have hev : Even (2 * (k + N) + 2) := ⟨k + N + 1, by ring⟩
        have hodd : Odd (2 * (k + N) + 3) := ⟨k + N + 1, by ring⟩
        rw [hev.neg_one_pow, hodd.neg_one_pow]
        push_cast
        ring
      have hpair := leibniz_pair_bounds (a := 4 * ((k + N : ℕ) : ℝ) + 5)
        (by linarith [show (0 : ℝ) ≤ (k + N : ℕ) by positivity])
      have ha1 : 4 * ((k + N : ℕ) : ℝ) + 5 + 1 = 4 * ((k + N : ℕ) : ℝ) + 6 := by ring
      have ha5 : 4 * ((k + N : ℕ) : ℝ) + 5 + 5 = 4 * ((k + (N + 1) : ℕ) : ℝ) + 6 := by push_cast; ring
      have ha1m : 4 * ((k + N : ℕ) : ℝ) + 5 - 1 = 4 * ((k + N : ℕ) : ℝ) + 4 := by ring
      have ha3 : 4 * ((k + N : ℕ) : ℝ) + 5 + 3 = 4 * ((k + (N + 1) : ℕ) : ℝ) + 4 := by push_cast; ring
      have ha2 : 4 * ((k + N : ℕ) : ℝ) + 5 + 2 = 4 * ((k + N : ℕ) : ℝ) + 7 := by ring
      rw [ha1, ha5, ha1m, ha3, ha2] at hpair
      constructor <;> linarith [ih.1, ih.2, hstep, hpair.1, hpair.2]
  have htend_s : Filter.Tendsto (fun N : ℕ ↦ s (2 * (k + N) + 2)) Filter.atTop (nhds (Real.pi / 4)) := by
    refine Real.tendsto_sum_pi_div_four.comp ?_
    exact Filter.tendsto_atTop_mono (fun N ↦ by omega : ∀ N, N ≤ 2 * (k + N) + 2) Filter.tendsto_id
  have htend_diff : Filter.Tendsto (fun N : ℕ ↦ s (2 * (k + N) + 2) - s (2 * k + 2))
      Filter.atTop (nhds (Real.pi / 4 - s (2 * k + 2))) :=
    htend_s.sub tendsto_const_nhds
  have htend_inv6 : Filter.Tendsto (fun N : ℕ ↦ 1 / (2 * (4 * ((k + N : ℕ) : ℝ) + 6)))
      Filter.atTop (nhds 0) := by
    have hinf : Filter.Tendsto (fun N : ℕ ↦ 2 * (4 * ((k + N : ℕ) : ℝ) + 6))
        Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop_mono (fun N ↦ ?_ : ∀ N : ℕ, (N : ℝ) ≤ 2 * (4 * ((k + N : ℕ) : ℝ) + 6))
        tendsto_natCast_atTop_atTop
      push_cast; linarith
    convert tendsto_inv_atTop_zero.comp hinf using 1
    ext N; simp [one_div]
  have htend_inv4 : Filter.Tendsto (fun N : ℕ ↦ 1 / (2 * (4 * ((k + N : ℕ) : ℝ) + 4)))
      Filter.atTop (nhds 0) := by
    have hinf : Filter.Tendsto (fun N : ℕ ↦ 2 * (4 * ((k + N : ℕ) : ℝ) + 4))
        Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop_mono (fun N ↦ ?_ : ∀ N : ℕ, (N : ℝ) ≤ 2 * (4 * ((k + N : ℕ) : ℝ) + 4))
        tendsto_natCast_atTop_atTop
      push_cast; linarith
    convert tendsto_inv_atTop_zero.comp hinf using 1
    ext N; simp [one_div]
  rw [hLk]
  constructor
  · have hlim : Filter.Tendsto (fun N : ℕ ↦ 1 / (2 * (4 * (k : ℝ) + 6)) - 1 / (2 * (4 * ((k + N : ℕ) : ℝ) + 6)))
        Filter.atTop (nhds (1 / (2 * (4 * (k : ℝ) + 6)) - 0)) :=
      tendsto_const_nhds.sub htend_inv6
    simpa using le_of_tendsto_of_tendsto hlim htend_diff (Filter.Eventually.of_forall fun N ↦ (hN_bounds N).1)
  · have hlim : Filter.Tendsto (fun N : ℕ ↦ 1 / (2 * (4 * (k : ℝ) + 4)) - 1 / (2 * (4 * ((k + N : ℕ) : ℝ) + 4)))
        Filter.atTop (nhds (1 / (2 * (4 * (k : ℝ) + 4)) - 0)) :=
      tendsto_const_nhds.sub htend_inv4
    simpa using le_of_tendsto_of_tendsto htend_diff hlim (Filter.Eventually.of_forall fun N ↦ (hN_bounds N).2)

private lemma mul_inv_two_le {a b c : ℝ} (hb : 0 < b) (h : a ≤ c * b) :
    a * (1 / (2 * b)) ≤ c / 2 := by
  rw [show a * (1 / (2 * b)) = a / (2 * b) by ring, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

private lemma le_mul_inv_two {a b c : ℝ} (hb : 0 < b) (h : c * b ≤ a) :
    c / 2 ≤ a * (1 / (2 * b)) := by
  rw [show a * (1 / (2 * b)) = a / (2 * b) by ring, div_le_div_iff₀ (by norm_num) (by positivity)]
  linarith

private lemma prod_three_lo {c1 c2 y_lo y L_lo L : ℝ}
    (hc1 : 0 ≤ c1) (hy_lo : 0 ≤ y_lo) (hL_lo : 0 ≤ L_lo)
    (hc : c1 ≤ c2) (hy : y_lo ≤ y) (hL : L_lo ≤ L) :
    c1 * (y_lo * L_lo) ≤ c2 * y * L := by
  have h1 : c1 * y_lo ≤ c2 * y := mul_le_mul hc hy hy_lo (le_trans hc1 hc)
  have h2 : c1 * y_lo * L_lo ≤ c2 * y * L :=
    mul_le_mul h1 hL hL_lo (le_trans (mul_nonneg hc1 hy_lo) h1)
  linarith

private lemma prod_three_hi {c1 c2 y y_hi L L_hi : ℝ}
    (hc1 : 0 ≤ c1) (hy : 0 ≤ y) (hL : 0 ≤ L)
    (hc : c1 ≤ c2) (hy' : y ≤ y_hi) (hL' : L ≤ L_hi) :
    c1 * y * L ≤ c2 * (y_hi * L_hi) := by
  have h1 : c1 * y ≤ c2 * y_hi := mul_le_mul hc hy' hy (le_trans hc1 hc)
  have h2 : c1 * y * L ≤ c2 * y_hi * L_hi :=
    mul_le_mul h1 hL' hL (le_trans (mul_nonneg hc1 hy) h1)
  linarith

private lemma abs_F_le_five_sixths {y : ℝ} (hy : 1 ≤ y) :
    |(⌊y⌋₊ : ℝ) - (4 / Real.pi) * y * leibnizL ⌊y⌋₊ + (S4 ⌊y⌋₊ : ℝ)| ≤ 5 / 6 := by
  set m := ⌊y⌋₊
  have hm1 : 1 ≤ m := (Nat.one_le_floor_iff y).mpr hy
  have hm_le : (m : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hy_lt : y < (m : ℝ) + 1 := Nat.lt_floor_add_one y
  have hy0 : 0 ≤ y := by linarith
  have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_hi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hpi_pos : 0 < Real.pi := by linarith
  have h4pi_lo : (4 : ℝ) / 3.15 ≤ 4 / Real.pi := by
    rw [div_le_div_iff₀ (by norm_num) hpi_pos]; linarith
  have h4pi_hi : 4 / Real.pi ≤ (4 : ℝ) / 3.14 := by
    rw [div_le_div_iff₀ hpi_pos (by norm_num)]; linarith
  have h4pi_nn : 0 ≤ 4 / Real.pi := by positivity
  rw [abs_le]
  have hmod4 : m % 4 < 4 := Nat.mod_lt m (by norm_num)
  set k := m / 4
  have hdecomp : m = 4 * k + m % 4 := (Nat.div_add_mod m 4).symm
  interval_cases hr : m % 4
  · -- m = 4 * j + 4
    have hk1 : 1 ≤ k := by omega
    set j := k - 1
    have hm_eq : m = 4 * j + 4 := by omega
    have hS : S4 m = 0 := by unfold S4; omega
    have hL : leibnizL m = leibnizL (4 * j + 3) := by
      rw [hm_eq]
      simpa [show 2 * (2 * j + 1) + 2 = 4 * j + 4 by ring,
        show 2 * (2 * j + 1) + 1 = 4 * j + 3 by ring] using leibnizL_even (2 * j + 1)
    obtain ⟨hL_lo, hL_hi⟩ := leibnizL_mod3_bounds j
    rw [hS, hL, Int.cast_zero, add_zero]
    have hm_r : (m : ℝ) = 4 * (j : ℝ) + 4 := by exact_mod_cast hm_eq
    have hj_nn : (0 : ℝ) ≤ j := by positivity
    have hrew : (m : ℝ) - 4 / Real.pi * y * leibnizL (4 * j + 3) =
        ((m : ℝ) - y) + 4 / Real.pi * y * (Real.pi / 4 - leibnizL (4 * j + 3)) := by
      field_simp; ring
    rw [hrew]
    have h1_lo : (2 : ℝ) / 3 / 2 ≤ (4 * (j : ℝ) + 4) * (1 / (2 * (4 * (j : ℝ) + 6))) :=
      le_mul_inv_two (by positivity) (by linarith)
    have h1_hi : (4 * (j : ℝ) + 5) * (1 / (2 * (4 * (j : ℝ) + 4))) ≤ (5 / 4 : ℝ) / 2 :=
      mul_inv_two_le (by positivity) (by linarith)
    have hL_nn : 0 ≤ Real.pi / 4 - leibnizL (4 * j + 3) :=
      le_trans (by positivity) hL_lo
    have hprod_lo := prod_three_lo (by norm_num) (by positivity) (by positivity)
      h4pi_lo (by linarith : 4 * (j : ℝ) + 4 ≤ y) hL_lo
    have hprod_hi := prod_three_hi h4pi_nn hy0 hL_nn
      h4pi_hi (by linarith : y ≤ 4 * (j : ℝ) + 5) hL_hi
    have hlo_num : (4 : ℝ) / 3.15 * ((2 : ℝ) / 3 / 2) ≤ 4 / Real.pi * y * (Real.pi / 4 - leibnizL (4 * j + 3)) := by
      linarith [mul_le_mul_of_nonneg_left h1_lo (show (0 : ℝ) ≤ 4 / 3.15 by norm_num)]
    have hhi_num : 4 / Real.pi * y * (Real.pi / 4 - leibnizL (4 * j + 3)) ≤ (4 : ℝ) / 3.14 * ((5 / 4 : ℝ) / 2) := by
      linarith [mul_le_mul_of_nonneg_left h1_hi (show (0 : ℝ) ≤ 4 / 3.14 by norm_num)]
    constructor <;> linarith
  · -- m = 4 * k + 1
    have hm_eq : m = 4 * k + 1 := by omega
    have hS : S4 m = 1 := by unfold S4; omega
    rw [hS, Int.cast_one]
    by_cases hk0 : k = 0
    · have hm_eq1 : m = 1 := by omega
      have hL1 : leibnizL 1 = 1 := by simp [leibnizL, chi4]
      rw [hm_eq1] at hm_le hy_lt ⊢
      rw [hL1]
      simp only [Nat.cast_one, mul_one] at hm_le hy_lt ⊢
      have h1 : (4 : ℝ) / 3.15 * 1 ≤ 4 / Real.pi * y :=
        mul_le_mul h4pi_lo hm_le (by norm_num) h4pi_nn
      have h2 : 4 / Real.pi * y ≤ (4 : ℝ) / 3.14 * 2 :=
        mul_le_mul h4pi_hi (by linarith) hy0 (by norm_num)
      constructor <;> linarith
    · have hk1 : 1 ≤ k := by omega
      have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      have hL_eq : leibnizL m = leibnizL (4 * k + 1) := congrArg leibnizL hm_eq
      rw [hL_eq]
      obtain ⟨hL_lo, hL_hi⟩ := leibnizL_mod1_bounds k
      have hm_r : (m : ℝ) = 4 * (k : ℝ) + 1 := by exact_mod_cast hm_eq
      have hrew : (m : ℝ) - 4 / Real.pi * y * leibnizL (4 * k + 1) + 1 =
          ((m : ℝ) - y + 1) - 4 / Real.pi * y * (leibnizL (4 * k + 1) - Real.pi / 4) := by
        field_simp; ring
      rw [hrew]
      have h1_lo : (5 : ℝ) / 8 / 2 ≤ (4 * (k : ℝ) + 1) * (1 / (2 * (4 * (k : ℝ) + 4))) :=
        le_mul_inv_two (by positivity) (by linarith)
      have h1_hi : (4 * (k : ℝ) + 2) * (1 / (2 * (4 * (k : ℝ) + 2))) ≤ (1 : ℝ) / 2 :=
        mul_inv_two_le (by positivity) (by linarith)
      have hL_nn : 0 ≤ leibnizL (4 * k + 1) - Real.pi / 4 :=
        le_trans (by positivity) hL_lo
      have hprod_lo := prod_three_lo (by norm_num) (by positivity) (by positivity)
        h4pi_lo (by linarith : 4 * (k : ℝ) + 1 ≤ y) hL_lo
      have hprod_hi := prod_three_hi h4pi_nn hy0 hL_nn
        h4pi_hi (by linarith : y ≤ 4 * (k : ℝ) + 2) hL_hi
      have hlo_num : (4 : ℝ) / 3.15 * ((5 : ℝ) / 8 / 2) ≤ 4 / Real.pi * y * (leibnizL (4 * k + 1) - Real.pi / 4) := by
        linarith [mul_le_mul_of_nonneg_left h1_lo (show (0 : ℝ) ≤ 4 / 3.15 by norm_num)]
      have hhi_num : 4 / Real.pi * y * (leibnizL (4 * k + 1) - Real.pi / 4) ≤ (4 : ℝ) / 3.14 * ((1 : ℝ) / 2) := by
        linarith [mul_le_mul_of_nonneg_left h1_hi (show (0 : ℝ) ≤ 4 / 3.14 by norm_num)]
      constructor <;> linarith
  · -- m = 4 * k + 2
    have hm_eq : m = 4 * k + 2 := by omega
    have hS : S4 m = 1 := by unfold S4; omega
    rw [hS, Int.cast_one]
    by_cases hk0 : k = 0
    · have hm_eq2 : m = 2 := by omega
      have hL2 : leibnizL 2 = 1 := by
        have := leibnizL_even 0
        simpa [leibnizL, chi4] using this
      rw [hm_eq2] at hm_le hy_lt ⊢
      rw [hL2]
      simp only [Nat.cast_ofNat, mul_one] at hm_le hy_lt ⊢
      have h1 : (4 : ℝ) / 3.15 * 2 ≤ 4 / Real.pi * y :=
        mul_le_mul h4pi_lo hm_le (by norm_num) h4pi_nn
      have h2 : 4 / Real.pi * y ≤ (4 : ℝ) / 3.14 * 3 :=
        mul_le_mul h4pi_hi (by linarith) hy0 (by norm_num)
      constructor <;> linarith
    · have hk1 : 1 ≤ k := by omega
      have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      have hL : leibnizL m = leibnizL (4 * k + 1) := by
        rw [hm_eq]
        simpa [show 2 * (2 * k) + 2 = 4 * k + 2 by ring,
          show 2 * (2 * k) + 1 = 4 * k + 1 by ring] using leibnizL_even (2 * k)
      rw [hL]
      obtain ⟨hL_lo, hL_hi⟩ := leibnizL_mod1_bounds k
      have hm_r : (m : ℝ) = 4 * (k : ℝ) + 2 := by exact_mod_cast hm_eq
      have hrew : (m : ℝ) - 4 / Real.pi * y * leibnizL (4 * k + 1) + 1 =
          ((m : ℝ) - y + 1) - 4 / Real.pi * y * (leibnizL (4 * k + 1) - Real.pi / 4) := by
        field_simp; ring
      rw [hrew]
      have h1_lo : (3 : ℝ) / 4 / 2 ≤ (4 * (k : ℝ) + 2) * (1 / (2 * (4 * (k : ℝ) + 4))) :=
        le_mul_inv_two (by positivity) (by linarith)
      have h1_hi : (4 * (k : ℝ) + 3) * (1 / (2 * (4 * (k : ℝ) + 2))) ≤ (7 / 6 : ℝ) / 2 :=
        mul_inv_two_le (by positivity) (by linarith)
      have hL_nn : 0 ≤ leibnizL (4 * k + 1) - Real.pi / 4 :=
        le_trans (by positivity) hL_lo
      have hprod_lo := prod_three_lo (by norm_num) (by positivity) (by positivity)
        h4pi_lo (by linarith : 4 * (k : ℝ) + 2 ≤ y) hL_lo
      have hprod_hi := prod_three_hi h4pi_nn hy0 hL_nn
        h4pi_hi (by linarith : y ≤ 4 * (k : ℝ) + 3) hL_hi
      have hlo_num : (4 : ℝ) / 3.15 * ((3 : ℝ) / 4 / 2) ≤ 4 / Real.pi * y * (leibnizL (4 * k + 1) - Real.pi / 4) := by
        linarith [mul_le_mul_of_nonneg_left h1_lo (show (0 : ℝ) ≤ 4 / 3.15 by norm_num)]
      have hhi_num : 4 / Real.pi * y * (leibnizL (4 * k + 1) - Real.pi / 4) ≤ (4 : ℝ) / 3.14 * ((7 / 6 : ℝ) / 2) := by
        linarith [mul_le_mul_of_nonneg_left h1_hi (show (0 : ℝ) ≤ 4 / 3.14 by norm_num)]
      constructor <;> linarith
  · -- m = 4 * k + 3
    have hm_eq : m = 4 * k + 3 := by omega
    have hS : S4 m = 0 := by unfold S4; omega
    have hL_eq : leibnizL m = leibnizL (4 * k + 3) := congrArg leibnizL hm_eq
    rw [hS, hL_eq, Int.cast_zero, add_zero]
    obtain ⟨hL_lo, hL_hi⟩ := leibnizL_mod3_bounds k
    have hm_r : (m : ℝ) = 4 * (k : ℝ) + 3 := by exact_mod_cast hm_eq
    have hk_nn : (0 : ℝ) ≤ k := by positivity
    have hrew : (m : ℝ) - 4 / Real.pi * y * leibnizL (4 * k + 3) =
        ((m : ℝ) - y) + 4 / Real.pi * y * (Real.pi / 4 - leibnizL (4 * k + 3)) := by
      field_simp; ring
    rw [hrew]
    have h1_lo : (1 : ℝ) / 2 / 2 ≤ (4 * (k : ℝ) + 3) * (1 / (2 * (4 * (k : ℝ) + 6))) :=
      le_mul_inv_two (by positivity) (by linarith)
    have h1_hi : (4 * (k : ℝ) + 4) * (1 / (2 * (4 * (k : ℝ) + 4))) ≤ (1 : ℝ) / 2 :=
      mul_inv_two_le (by positivity) (by linarith)
    have hL_nn : 0 ≤ Real.pi / 4 - leibnizL (4 * k + 3) :=
      le_trans (by positivity) hL_lo
    have hprod_lo := prod_three_lo (by norm_num) (by positivity) (by positivity)
      h4pi_lo (by linarith : 4 * (k : ℝ) + 3 ≤ y) hL_lo
    have hprod_hi := prod_three_hi h4pi_nn hy0 hL_nn
      h4pi_hi (by linarith : y ≤ 4 * (k : ℝ) + 4) hL_hi
    have hlo_num : (4 : ℝ) / 3.15 * ((1 : ℝ) / 2 / 2) ≤ 4 / Real.pi * y * (Real.pi / 4 - leibnizL (4 * k + 3)) := by
      linarith [mul_le_mul_of_nonneg_left h1_lo (show (0 : ℝ) ≤ 4 / 3.15 by norm_num)]
    have hhi_num : 4 / Real.pi * y * (Real.pi / 4 - leibnizL (4 * k + 3)) ≤ (4 : ℝ) / 3.14 * ((1 : ℝ) / 2) := by
      linarith [mul_le_mul_of_nonneg_left h1_hi (show (0 : ℝ) ≤ 4 / 3.14 by norm_num)]
    constructor <;> linarith

/-! ### Mertens-style sum `M(n)` and upper bound on `E(n)` -/

private noncomputable def mSum (n : ℕ) : ℝ :=
  ∑ k ∈ Ioc 0 n, (chi4 k : ℝ) * Real.log k / k

private lemma log_div_antitone {a b : ℝ} (ha : 3 ≤ a) (hab : a ≤ b) :
    Real.log b / b ≤ Real.log a / a := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  rw [div_le_div_iff₀ hb0 ha0]
  have h1 : 1 ≤ Real.log a := by
    have h3 : Real.exp 1 < 3 := Real.exp_one_lt_three
    have hlog3 : 1 < Real.log 3 := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) h3
    have := Real.log_le_log (by norm_num) ha
    linarith
  have hsub : Real.log (b / a) ≤ b / a - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
  rw [Real.log_div hb0.ne' ha0.ne'] at hsub
  have hmul : a * (Real.log b - Real.log a) ≤ a * (b / a - 1) := by gcongr
  have heq : a * (b / a - 1) = b - a := by field_simp
  nlinarith

private lemma mSum_le_mSum13 {n : ℕ} (hn : 13 ≤ n) : mSum n ≤ mSum 13 := by
  -- Prove by induction on n ≥ 13 that:
  -- mSum n ≤ mSum 13, and when n % 4 = 3 or 0 we even have mSum n + log n / n ≤ mSum 13?
  -- Even simpler: prove for all m ≥ 13:
  -- if m % 4 = 1 or 2 then mSum m ≤ mSum 13
  -- if m % 4 = 3 or 0 then mSum m + log (m + 1) / (m + 1) ≤ mSum 13 (actually mSum m ≤ mSum 13 - log m / m? No!)
  -- Standard alternating series: track that for all k ≥ 3, mSum (4*k + 1) is decreasing and
  -- mSum (4*k + 1) = mSum (4*k + 2) >= mSum (4*k + 3) = mSum (4*k + 4)!
  have hstep4 : ∀ j : ℕ, 3 ≤ j →
      mSum (4 * (j + 1) + 1) ≤ mSum (4 * j + 1) := by
    intro j hj
    unfold mSum
    have h4 : Ioc 0 (4 * (j + 1) + 1) =
        insert (4 * j + 5) (insert (4 * j + 4) (insert (4 * j + 3) (insert (4 * j + 2) (Ioc 0 (4 * j + 1))))) := by
      ext k; simp only [mem_Ioc, mem_insert]; omega
    rw [h4, sum_insert (by simp), sum_insert (by simp), sum_insert (by simp), sum_insert (by simp)]
    have hc2 : chi4 (4 * j + 2) = 0 := by unfold chi4; omega
    have hc3 : chi4 (4 * j + 3) = -1 := by unfold chi4; omega
    have hc4 : chi4 (4 * j + 4) = 0 := by unfold chi4; omega
    have hc5 : chi4 (4 * j + 5) = 1 := by unfold chi4; omega
    rw [hc2, hc3, hc4, hc5]
    have hanti : Real.log ((4 * j + 5 : ℕ) : ℝ) / ((4 * j + 5 : ℕ) : ℝ) ≤
        Real.log ((4 * j + 3 : ℕ) : ℝ) / ((4 * j + 3 : ℕ) : ℝ) :=
      log_div_antitone (by exact_mod_cast (by omega : 3 ≤ 4 * j + 3))
        (by exact_mod_cast (by omega : 4 * j + 3 ≤ 4 * j + 5))
    simp only [Int.cast_zero, zero_mul, zero_div, zero_add, Int.cast_one, one_mul,
      Int.cast_neg, neg_mul, neg_div]
    linarith
  have hle_j : ∀ j : ℕ, 3 ≤ j → mSum (4 * j + 1) ≤ mSum 13 := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => norm_num
    | succ j hj ih => exact le_trans (hstep4 j hj) ih
  have hmod : n % 4 < 4 := Nat.mod_lt n (by norm_num)
  set j := n / 4
  have hj3 : 3 ≤ j := by omega
  have hdec : n = 4 * j + n % 4 := (Nat.div_add_mod n 4).symm
  interval_cases hr : n % 4
  · -- n = 4 * j, j ≥ 4 (since n ≥ 13): n = 4*(j-1) + 4
    have hj4 : 4 ≤ j := by omega
    set t := j - 1
    have ht3 : 3 ≤ t := by omega
    have hn_eq : n = 4 * t + 4 := by omega
    rw [hn_eq]
    have h4 : Ioc 0 (4 * t + 4) =
        insert (4 * t + 4) (insert (4 * t + 3) (insert (4 * t + 2) (Ioc 0 (4 * t + 1)))) := by
      ext k; simp only [mem_Ioc, mem_insert]; omega
    have hm_le : mSum (4 * t + 4) ≤ mSum (4 * t + 1) := by
      unfold mSum
      rw [h4, sum_insert (by simp), sum_insert (by simp), sum_insert (by simp)]
      have hc2 : chi4 (4 * t + 2) = 0 := by unfold chi4; omega
      have hc3 : chi4 (4 * t + 3) = -1 := by unfold chi4; omega
      have hc4 : chi4 (4 * t + 4) = 0 := by unfold chi4; omega
      rw [hc2, hc3, hc4]
      have hnn : 0 ≤ Real.log ((4 * t + 3 : ℕ) : ℝ) / ((4 * t + 3 : ℕ) : ℝ) :=
        div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 4 * t + 3))) (by positivity)
      simp only [Int.cast_zero, zero_mul, zero_div, zero_add, Int.cast_neg, Int.cast_one, neg_mul, one_mul, neg_div]
      linarith
    exact le_trans hm_le (hle_j t ht3)
  · -- n = 4 * j + 1
    have hn_eq : n = 4 * j + 1 := by omega
    rw [hn_eq]; exact hle_j j hj3
  · -- n = 4 * j + 2
    have hn_eq : n = 4 * j + 2 := by omega
    rw [hn_eq]
    have hm_eq : mSum (4 * j + 2) = mSum (4 * j + 1) := by
      unfold mSum
      rw [show Ioc 0 (4 * j + 2) = insert (4 * j + 2) (Ioc 0 (4 * j + 1)) by
        ext k; simp only [mem_Ioc, mem_insert]; omega]
      rw [sum_insert (by simp)]
      have hc2 : chi4 (4 * j + 2) = 0 := by unfold chi4; omega
      simp [hc2]
    rw [hm_eq]; exact hle_j j hj3
  · -- n = 4 * j + 3
    have hn_eq : n = 4 * j + 3 := by omega
    rw [hn_eq]
    have hm_le : mSum (4 * j + 3) ≤ mSum (4 * j + 1) := by
      unfold mSum
      rw [show Ioc 0 (4 * j + 3) = insert (4 * j + 3) (insert (4 * j + 2) (Ioc 0 (4 * j + 1))) by
        ext k; simp only [mem_Ioc, mem_insert]; omega]
      rw [sum_insert (by simp), sum_insert (by simp)]
      have hc2 : chi4 (4 * j + 2) = 0 := by unfold chi4; omega
      have hc3 : chi4 (4 * j + 3) = -1 := by unfold chi4; omega
      rw [hc2, hc3]
      have hnn : 0 ≤ Real.log ((4 * j + 3 : ℕ) : ℝ) / ((4 * j + 3 : ℕ) : ℝ) :=
        div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 4 * j + 3))) (by positivity)
      simp only [Int.cast_zero, zero_mul, zero_div, zero_add, Int.cast_neg, Int.cast_one, neg_mul, one_mul, neg_div]
      linarith
    exact le_trans hm_le (hle_j j hj3)

private lemma mSum13_val :
    mSum 13 = -(1 / 9) * Real.log 3 + 1 / 5 * Real.log 5 -
      1 / 7 * Real.log 7 - 1 / 11 * Real.log 11 + 1 / 13 * Real.log 13 := by
  unfold mSum
  rw [show Ioc 0 13 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13} by decide]
  have hlog9 : Real.log 9 = 2 * Real.log 3 := by
    rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  norm_num [chi4]
  rw [hlog9]
  ring

private lemma mSum13_hi : mSum 13 < -(0.095 : ℝ) := by
  rw [mSum13_val]
  have h2lo := log_two_lo
  have h2hi := log_two_hi
  have h3lo := log_three_lo
  have h5hi := log_five_hi
  have h7lo := log_seven_lo
  have h11lo := log_eleven_lo
  have h13hi := log_thirteen_hi
  linarith

private lemma mSum_mul_n_eq (n : ℕ) :
    (n : ℝ) * mSum n =
      ∑ d ∈ Ioc 0 n, (chi4 d : ℝ) * Λ d * (((n : ℝ) / d) * leibnizL (n / d)) := by
  unfold mSum
  rw [mul_sum]
  have h1 : ∑ k ∈ Ioc 0 n, (n : ℝ) * ((chi4 k : ℝ) * Real.log k / k) =
      ∑ k ∈ Ioc 0 n, ∑ d ∈ k.divisors, (n : ℝ) * ((chi4 k : ℝ) * Λ d / k) := by
    refine sum_congr rfl fun k _ ↦ ?_
    rw [← ArithmeticFunction.vonMangoldt_sum, mul_sum, sum_div, mul_sum]
  rw [h1]
  have hswap :
      ∑ k ∈ Ioc 0 n, ∑ d ∈ k.divisors, (n : ℝ) * ((chi4 k : ℝ) * Λ d / k) =
      ∑ d ∈ Ioc 0 n, ∑ k ∈ (Ioc 0 n).filter (fun k ↦ d ∣ k), (n : ℝ) * ((chi4 k : ℝ) * Λ d / k) := by
    trans ∑ k ∈ Ioc 0 n, ∑ d ∈ Ioc 0 n, if d ∣ k then (n : ℝ) * ((chi4 k : ℝ) * Λ d / k) else 0
    · refine sum_congr rfl fun k hk ↦ ?_
      rw [← sum_filter]
      refine sum_congr ?_ fun _ _ ↦ rfl
      ext d
      simp only [Nat.mem_divisors, mem_filter, mem_Ioc] at hk ⊢
      constructor
      · rintro ⟨hdk, _⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hdk hk.1, (Nat.le_of_dvd hk.1 hdk).trans hk.2⟩, hdk⟩
      · rintro ⟨_, hdk⟩
        exact ⟨hdk, hk.1.ne'⟩
    · rw [sum_comm]
      refine sum_congr rfl fun d _ ↦ by rw [sum_filter]
  rw [hswap]
  refine sum_congr rfl fun d hd ↦ ?_
  simp only [mem_Ioc] at hd
  have hbij : ((Ioc 0 n).filter (fun k ↦ d ∣ k)) = (Ioc 0 (n / d)).image (fun m ↦ d * m) := by
    ext k
    simp only [mem_filter, mem_Ioc, mem_image]
    constructor
    · rintro ⟨⟨hk0, hkx⟩, ⟨m, rfl⟩⟩
      exact ⟨m, ⟨Nat.pos_of_mul_pos_left hk0,
        (Nat.le_div_iff_mul_le hd.1).mpr (by rw [mul_comm]; exact hkx)⟩, rfl⟩
    · rintro ⟨m, ⟨hm0, hmx⟩, rfl⟩
      exact ⟨⟨Nat.mul_pos hd.1 hm0, by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd.1).mp hmx⟩,
        dvd_mul_right d m⟩
  rw [hbij, sum_image (fun a _ b _ hab ↦ mul_left_cancel₀ hd.1.ne' hab)]
  unfold leibnizL
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [chi4_mul, Nat.cast_mul, Int.cast_mul]
  ring

private lemma E_upper_bound {n : ℕ} (hn : 1 ≤ n) :
    E n ≤ (4 / Real.pi) * ((n : ℝ) * mSum n) - G (n : ℝ) + (5 / 6 : ℝ) * ψ (n : ℝ) := by
  have hG : G (n : ℝ) = ∑ d ∈ Ioc 0 n, (chi4 d : ℝ) * Λ d * (S4 (n / d) : ℝ) := by
    simpa [Nat.floor_natCast] using G_eq_sum_S4 (n : ℝ)
  have hM := mSum_mul_n_eq n
  have hdiff : E n - (4 / Real.pi) * ((n : ℝ) * mSum n) + G (n : ℝ) =
      ∑ d ∈ Ioc 0 n, (chi4 d : ℝ) * Λ d *
        (((n / d : ℕ) : ℝ) - (4 / Real.pi) * ((n : ℝ) / d) * leibnizL (n / d) + (S4 (n / d) : ℝ)) := by
    unfold E
    rw [hM, hG, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun d _ ↦ ?_
    ring
  have hpsi : ψ (n : ℝ) = ∑ d ∈ Ioc 0 n, Λ d := by simp [Chebyshev.psi]
  have hle : E n - (4 / Real.pi) * ((n : ℝ) * mSum n) + G (n : ℝ) ≤ (5 / 6 : ℝ) * ψ (n : ℝ) := by
    rw [hdiff, hpsi, mul_sum]
    refine sum_le_sum fun d hd ↦ ?_
    simp only [mem_Ioc] at hd
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd.1
    have hy : (1 : ℝ) ≤ (n : ℝ) / d := by
      rw [one_le_div hd_pos]
      exact_mod_cast hd.2
    have hfl : ⌊(n : ℝ) / (d : ℝ)⌋₊ = n / d := by
      have h := floor_div_nat_eq (x := (n : ℝ)) (by positivity) hd.1
      simpa [Nat.floor_natCast] using h
    have hF := abs_F_le_five_sixths hy
    rw [hfl] at hF
    have hchi : |(chi4 d : ℝ)| ≤ 1 := by unfold chi4; split_ifs <;> norm_num
    have hL : 0 ≤ Λ d := vonMangoldt_nonneg
    calc (chi4 d : ℝ) * Λ d *
          (((n / d : ℕ) : ℝ) - 4 / Real.pi * ((n : ℝ) / d) * leibnizL (n / d) + (S4 (n / d) : ℝ))
        ≤ |(chi4 d : ℝ) * Λ d *
          (((n / d : ℕ) : ℝ) - 4 / Real.pi * ((n : ℝ) / d) * leibnizL (n / d) + (S4 (n / d) : ℝ))| :=
          le_abs_self _
      _ = |(chi4 d : ℝ)| * Λ d *
          |((n / d : ℕ) : ℝ) - 4 / Real.pi * ((n : ℝ) / d) * leibnizL (n / d) + (S4 (n / d) : ℝ)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hL]
      _ ≤ 1 * Λ d * (5 / 6) := by gcongr
      _ = (5 / 6) * Λ d := by ring
  linarith

private lemma log_le_c4 {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ 1.6 + x ^ ((1 : ℝ) / 4) := by
  have h := log_le_linear_rpow_quarter hx (c := 4) (by norm_num)
  have hl4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  rw [hl4] at h
  linarith [log_two_hi]

private lemma log_sq_le_c4 {x : ℝ} (hx : 1 ≤ x) :
    (Real.log x) ^ 2 ≤ 5.2 + 2 * Real.sqrt x := by
  have h1 := log_le_c4 hx
  have hnn : 0 ≤ Real.log x := Real.log_nonneg hx
  have hsq : (Real.log x) ^ 2 ≤ (1.6 + x ^ ((1 : ℝ) / 4)) ^ 2 :=
    sq_le_sq' (by linarith) h1
  have h2ab : (1.6 + x ^ ((1 : ℝ) / 4)) ^ 2 ≤
      2 * (1.6 : ℝ) ^ 2 + 2 * (x ^ ((1 : ℝ) / 4)) ^ 2 := by
    nlinarith [sq_nonneg (1.6 - x ^ ((1 : ℝ) / 4))]
  have hq : (x ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt x := rpow_quarter_sq (by linarith)
  nlinarith

private lemma pollack_shapiro_large {n x : ℕ} (hn : 1100 ≤ n) (hEq : n ! + 1 = x ^ 4) : False := by
  have hlow := pollack_shapiro_analytic_lower (by omega) hEq
  have hup := E_upper_bound (n := n) (by omega)
  have hv2 := factorization_two_factorial_ge (n := n) (by omega)
  have hpsi := psi_le_cheb5 (x := (n : ℝ)) (by exact_mod_cast (by omega : 1 ≤ n))
  have hG := (abs_le.mp (abs_G_le_log (x := (n : ℝ)) (by exact_mod_cast (by omega : 1 ≤ n)))).1
  have hmSum := lt_of_le_of_lt (mSum_le_mSum13 (n := n) (by omega)) mSum13_hi
  have hpi_hi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have h4pi_lo : (4 : ℝ) / 3.15 < 4 / Real.pi := by
    rw [div_lt_div_iff₀ (by norm_num) hpi_pos]; linarith
  have hM_ub : (4 / Real.pi) * ((n : ℝ) * mSum n) ≤ -(0.12 : ℝ) * (n : ℝ) := by
    have hn_pos : (0 : ℝ) < n := by positivity
    have h1 : (n : ℝ) * mSum n ≤ -(0.095 : ℝ) * (n : ℝ) := by nlinarith
    have h2 : (4 / Real.pi) * ((n : ℝ) * mSum n) ≤ (4 / 3.15) * (-(0.095 : ℝ) * (n : ℝ)) := by
      nlinarith
    nlinarith
  have hdiv9 : (n : ℝ) / 9 - 1 ≤ ((n / 9 : ℕ) : ℝ) := by
    have h := Nat.lt_div_mul_add (a := n) (b := 9) (by norm_num)
    have h' : (n : ℝ) < ((n / 9 : ℕ) : ℝ) * 9 + 9 := by exact_mod_cast h
    linarith
  have hdiv49 : (n : ℝ) / 49 - 1 ≤ ((n / 49 : ℕ) : ℝ) := by
    have h := Nat.lt_div_mul_add (a := n) (b := 49) (by norm_num)
    have h' : (n : ℝ) < ((n / 49 : ℕ) : ℝ) * 49 + 49 := by exact_mod_cast h
    linarith
  have hlog_le : Real.log n ≤ 1.6 + Real.sqrt n := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have h1 := log_le_c4 hn1
    have h2 : (n : ℝ) ^ ((1 : ℝ) / 4) ≤ Real.sqrt n := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    linarith
  have hlogsq_le : (Real.log n) ^ 2 ≤ 5.2 + 2 * Real.sqrt n :=
    log_sq_le_c4 (by exact_mod_cast (by omega : 1 ≤ n))
  have h2lo := log_two_lo
  have h2hi := log_two_hi
  have h3lo := log_three_lo
  have h3hi := log_three_hi
  have h7lo := log_seven_lo
  have h7hi := log_seven_hi
  have hAhi := chebA_hi
  have hv2_mul : (n : ℝ) * Real.log 2 - Real.log n - 3 * Real.log 2 ≤
      (((n !).factorization 2 : ℝ) - 2) * Real.log 2 := by
    have hlog2_pos : 0 < Real.log 2 := by linarith
    have := mul_le_mul_of_nonneg_right hv2 hlog2_pos.le
    have heq : (Real.log n / Real.log 2) * Real.log 2 = Real.log n :=
      div_mul_cancel₀ _ hlog2_pos.ne'
    nlinarith
  have hsq_ge : (33 : ℝ) ≤ Real.sqrt n := by
    rw [show (33 : ℝ) = Real.sqrt 1089 by
      rw [show (1089 : ℝ) = 33 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1089 ≤ n))
  have hsq_sq : (Real.sqrt n) ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
  nlinarith

/-- Pollack and Shapiro [PoSh73] proved there are no solutions to $n! = x^4 - 1$. -/
theorem erdos_399.variants.pollack_shapiro (n x : ℕ) : n ! + 1 ≠ x ^ 4 := by
  intro hEq
  by_cases hn3 : n < 3
  · have hx2 : x < 2 := by
      by_contra h
      push Not at h
      have h16 : 2 ^ 4 ≤ x ^ 4 := Nat.pow_le_pow_left h 4
      interval_cases n <;> simp [Nat.factorial] at hEq <;> omega
    interval_cases n <;> interval_cases x <;> norm_num at hEq
  · push Not at hn3
    by_cases hbig : 1100 ≤ n
    · exact pollack_shapiro_large hbig hEq
    · push Not at hbig
      have h1 := part23_lt_four_mul_part1_of_eq (by omega) hEq
      have h2 := four_mul_part1_le_part23_small hn3 hbig
      omega

end PollackShapiro

end Erdos399
