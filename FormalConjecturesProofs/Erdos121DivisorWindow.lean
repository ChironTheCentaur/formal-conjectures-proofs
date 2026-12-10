module

public import Mathlib
public import FormalConjecturesProofs.LonelyRunnerMertens

/-!
# Erdős 121 `three`: the divisor-window bound, rung R1 (sum tools)

Goal of the rung ladder: prove `Erdos121.DivisorWindowSparse` (Erdős–Tenenbaum–Ford divisor
window) so that `erdos_121.variants.three` holds with no named hypothesis. Route (own write-up,
see `PLAN.md` of this ladder): Erdős's weighted-moment argument run over the prime factors
larger than `N^θ` only.

This rung proves the generic sum tools, all for completely multiplicative weights:

* `primeWeight y a b`: the completely multiplicative `n ↦ a^Ω_{≤y}(n) b^Ω_{>y}(n)`;
* `sum_div_le_euler`: `∑_{n ≤ x} f(n)/n ≤ ∏_{p ≤ x} (1 − f(p)/p)⁻¹`;
* `sum_mul_log_le` (Halberstam–Richert): `(∑_{n ≤ x} f(n)) log x ≤ (log 4 + 5) x ∑_{n ≤ x} f(n)/n`
  for `0 ≤ f ≤ 1`;
* `inv_one_sub_mul_le_rpow` (Bernoulli): `(1 − w/p)⁻¹ ≤ ((1 − 1/p)⁻¹)^w` for `0 ≤ w ≤ 1`.
-/

@[expose] public section

open Finset Real
open scoped ArithmeticFunction.vonMangoldt Chebyshev

namespace Erdos121DivisorWindow

/-! ### Completely multiplicative prime weights -/

/-- Weight of a prime: `a` up to `y`, `b` above. -/
noncomputable def pw (y : ℕ) (a b : ℝ) (p : ℕ) : ℝ := if p ≤ y then a else b

/-- `n ↦ ∏_{p^k ∥ n} (pw y a b p)^k`, with value `0` at `0`. Completely multiplicative. -/
noncomputable def primeWeight (y : ℕ) (a b : ℝ) : ℕ →* ℝ where
  toFun n := if n = 0 then 0 else n.factorization.prod fun p k => pw y a b p ^ k
  map_one' := by simp
  map_mul' m n := by
    by_cases hm : m = 0
    · simp [hm]
    by_cases hn : n = 0
    · simp [hn]
    simp only [mul_eq_zero, hm, hn, or_self, ite_false]
    rw [Nat.factorization_mul hm hn, Finsupp.prod_add_index']
    · intro p; simp
    · intro p k l; rw [pow_add]

lemma primeWeight_zero (y : ℕ) (a b : ℝ) : primeWeight y a b 0 = 0 := by
  simp [primeWeight]

lemma primeWeight_prime (y : ℕ) (a b : ℝ) {p : ℕ} (hp : p.Prime) :
    primeWeight y a b p = pw y a b p := by
  simp only [primeWeight, MonoidHom.coe_mk, OneHom.coe_mk, hp.ne_zero, ite_false,
    hp.factorization]
  rw [Finsupp.prod_single_index (h := fun p k => pw y a b p ^ k) (by simp), pow_one]

/-- A completely multiplicative function is determined by primes: induction helper. -/
lemma mult_induction {P : ℕ → Prop} (h0 : P 0) (h1 : P 1) (hp : ∀ p, p.Prime → P p)
    (hmul : ∀ m n, P m → P n → P (m * n)) (n : ℕ) : P n := by
  induction n using Nat.recOnMul with
  | zero => exact h0
  | one => exact h1
  | prime p hp' => exact hp p hp'
  | mul m n hm hn => exact hmul m n hm hn

lemma primeWeight_nonneg {y : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    0 ≤ primeWeight y a b n := by
  induction n using mult_induction with
  | h0 => simp [primeWeight_zero]
  | h1 => simp
  | hp p hp => rw [primeWeight_prime _ _ _ hp, pw]; split_ifs <;> assumption
  | hmul m n hm hn => rw [map_mul]; exact mul_nonneg hm hn

lemma primeWeight_le_one {y : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ha1 : a ≤ 1)
    (hb1 : b ≤ 1) (n : ℕ) : primeWeight y a b n ≤ 1 := by
  induction n using mult_induction with
  | h0 => simp [primeWeight_zero]
  | h1 => simp
  | hp p hp => rw [primeWeight_prime _ _ _ hp, pw]; split_ifs <;> assumption
  | hmul m n hm hn =>
    rw [map_mul]
    exact (mul_le_mul hm hn (primeWeight_nonneg ha hb n) zero_le_one).trans (by norm_num)

/-! ### Euler-product upper bound -/

/-- `n ↦ f(n)/n`, completely multiplicative. -/
noncomputable def divHom (f : ℕ →* ℝ) : ℕ →* ℝ := f * LonelyRunnerMertens.invHom

lemma divHom_apply (f : ℕ →* ℝ) (n : ℕ) : divHom f n = f n / n := by
  simp [divHom, LonelyRunnerMertens.invHom, div_eq_mul_inv]

/-- **Euler upper bound.** If `f` is completely multiplicative, nonnegative, and `f(p) < p` on
primes, then `∑_{1 ≤ n ≤ x} f(n)/n ≤ ∏_{p ≤ x} (1 − f(p)/p)⁻¹`. -/
theorem sum_div_le_euler (f : ℕ →* ℝ) (hf0 : ∀ n, 0 ≤ f n)
    (hfp : ∀ p, p.Prime → f p < p) (x : ℕ) :
    ∑ n ∈ Ioc 0 x, f n / n ≤ ∏ p ∈ Nat.primesLE x, (1 - f p / p)⁻¹ := by
  have hf : ∀ {p : ℕ}, p.Prime → ‖divHom f p‖ < 1 := by
    intro p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    rw [divHom_apply, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hf0 p) hp0.le),
      div_lt_one hp0]
    exact hfp p hp
  have hs := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    hf (x + 1)).2
  have hprod : ∏ p ∈ (x + 1).primesBelow, (1 - divHom f p)⁻¹
      = ∏ p ∈ Nat.primesLE x, (1 - f p / p)⁻¹ := by
    simp only [divHom_apply]; rfl
  rw [hprod] at hs
  classical
  have hle := sum_le_hasSum ((Ioc 0 x).subtype (fun m => m ∈ (x + 1).smoothNumbers))
    (fun m _ => by rw [divHom_apply]; exact div_nonneg (hf0 _) (Nat.cast_nonneg _)) hs
  rw [Finset.sum_subtype_eq_sum_filter (f := fun m => divHom f m)] at hle
  have hfilt : (Ioc 0 x).filter (fun m => m ∈ (x + 1).smoothNumbers) = Ioc 0 x := by
    apply Finset.filter_true_of_mem
    intro m hm
    simp only [Finset.mem_Ioc] at hm
    exact Nat.mem_smoothNumbers_of_lt (by omega) (by omega)
  rw [hfilt] at hle
  simpa only [divHom_apply] using hle

/-! ### Halberstam–Richert -/

/-- Regrouping `∑_{n ≤ X} ∑_{d ∣ n} G(d, n/d) = ∑_{d ≤ X} ∑_{m ≤ X/d} G(d, m)`. -/
lemma sum_divisors_regroup (X : ℕ) (G : ℕ → ℕ → ℝ) :
    ∑ n ∈ Ioc 0 X, ∑ d ∈ n.divisors, G d (n / d)
      = ∑ d ∈ Ioc 0 X, ∑ m ∈ Ioc 0 (X / d), G d m := by
  classical
  have h1 : ∀ n ∈ Ioc 0 X, ∑ d ∈ n.divisors, G d (n / d)
      = ∑ d ∈ Ioc 0 X, if d ∣ n then G d (n / d) else 0 := by
    intro n hn
    rw [Finset.mem_Ioc] at hn
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨hd, hn0⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega), (Nat.le_of_dvd (by omega) hd).trans hn.2⟩, hd⟩
    · rintro ⟨_, hd⟩; exact ⟨hd, by omega⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Finset.mem_Ioc] at hd
  rw [← Finset.sum_filter]
  apply Finset.sum_nbij' (fun n => n / d) (fun m => d * m)
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hn ⊢
    obtain ⟨⟨hn0, hnX⟩, k, rfl⟩ := hn
    rw [Nat.mul_div_cancel_left _ hd.1]
    refine ⟨Nat.pos_of_ne_zero (by rintro rfl; simp at hn0), ?_⟩
    rw [Nat.le_div_iff_mul_le hd.1]; linarith [mul_comm d k]
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hm ⊢
    refine ⟨⟨Nat.mul_pos hd.1 hm.1, ?_⟩, dvd_mul_right _ _⟩
    have := (Nat.le_div_iff_mul_le hd.1).1 hm.2; linarith [mul_comm d m]
  · intro n hn
    simp only [Finset.mem_filter] at hn
    exact Nat.mul_div_cancel' hn.2
  · intro m _
    exact Nat.mul_div_cancel_left _ hd.1
  · intro n _; rfl

/-- `f(n) log n = ∑_{d ∣ n} f(d) Λ(n/d) f(n/d)` for completely multiplicative `f`. -/
lemma mul_log_eq (f : ℕ →* ℝ) (n : ℕ) :
    f n * Real.log n = ∑ d ∈ n.divisors, f d * (Λ (n / d) * f (n / d)) := by
  rw [← ArithmeticFunction.vonMangoldt_sum, Finset.mul_sum, ← Nat.sum_div_divisors]
  apply Finset.sum_congr rfl
  intro d hd
  have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
  have : f n = f d * f (n / d) := by rw [← map_mul, Nat.mul_div_cancel' hdn]
  rw [this]; ring

/-- `∑_{m ≤ Y} Λ(m) f(m) ≤ ψ(Y) ≤ (log 4 + 4) Y` for `0 ≤ f ≤ 1`. -/
lemma sum_vonMangoldt_mul_le (f : ℕ →* ℝ) (hf1 : ∀ n, f n ≤ 1) (Y : ℕ) :
    ∑ m ∈ Ioc 0 Y, Λ m * f m ≤ (Real.log 4 + 4) * Y := by
  calc ∑ m ∈ Ioc 0 Y, Λ m * f m ≤ ∑ m ∈ Ioc 0 Y, Λ m := by
        apply Finset.sum_le_sum; intro m _
        exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (hf1 m)
    _ = ψ (Y : ℝ) := by rw [Chebyshev.psi, Nat.floor_natCast]
    _ ≤ _ := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg _)

/-- `∑_{n ≤ X} f(n) log n ≤ (log 4 + 4) X ∑_{n ≤ X} f(n)/n`. -/
lemma sum_mul_log_self_le (f : ℕ →* ℝ) (hf0 : ∀ n, 0 ≤ f n) (hf1 : ∀ n, f n ≤ 1) (X : ℕ) :
    ∑ n ∈ Ioc 0 X, f n * Real.log n ≤ (Real.log 4 + 4) * X * ∑ n ∈ Ioc 0 X, f n / n := by
  simp_rw [mul_log_eq f]
  rw [sum_divisors_regroup X (fun d m => f d * (Λ m * f m))]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro d hd
  rw [Finset.mem_Ioc] at hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd.1
  rw [← Finset.mul_sum]
  calc f d * ∑ m ∈ Ioc 0 (X / d), Λ m * f m ≤ f d * ((Real.log 4 + 4) * ((X / d : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_vonMangoldt_mul_le f hf1 _) (hf0 d)
    _ ≤ f d * ((Real.log 4 + 4) * ((X : ℝ) / d)) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left Nat.cast_div_le (by positivity)) (hf0 d)
    _ = (Real.log 4 + 4) * X * (f d / d) := by ring

/-- **Halberstam–Richert.** For completely multiplicative `0 ≤ f ≤ 1`,
`(∑_{n ≤ X} f(n)) · log X ≤ (log 4 + 5) · X · ∑_{n ≤ X} f(n)/n`. -/
theorem sum_mul_log_le (f : ℕ →* ℝ) (hf0 : ∀ n, 0 ≤ f n) (hf1 : ∀ n, f n ≤ 1) (X : ℕ) :
    (∑ n ∈ Ioc 0 X, f n) * Real.log X ≤ (Real.log 4 + 5) * X * ∑ n ∈ Ioc 0 X, f n / n := by
  have hsplit : ∀ n ∈ Ioc 0 X, f n * Real.log X ≤ f n * Real.log n + X * (f n / n) := by
    intro n hn
    rw [Finset.mem_Ioc] at hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn.1
    have hX0 : (0 : ℝ) < X := by exact_mod_cast (lt_of_lt_of_le hn.1 hn.2)
    have hlog : Real.log X = Real.log n + Real.log (X / n) := by
      rw [Real.log_div hX0.ne' hn0.ne']; ring
    have hle : Real.log (X / n) ≤ X / n := (Real.log_le_sub_one_of_pos (by positivity)).trans
      (by linarith)
    rw [hlog, mul_add]
    have : f n * Real.log (X / n) ≤ f n * (X / n) := mul_le_mul_of_nonneg_left hle (hf0 n)
    calc f n * Real.log n + f n * Real.log (X / n) ≤ f n * Real.log n + f n * (X / n) := by
          linarith
      _ = _ := by ring
  rw [Finset.sum_mul]
  calc ∑ n ∈ Ioc 0 X, f n * Real.log X
      ≤ ∑ n ∈ Ioc 0 X, (f n * Real.log n + X * (f n / n)) := Finset.sum_le_sum hsplit
    _ = ∑ n ∈ Ioc 0 X, f n * Real.log n + X * ∑ n ∈ Ioc 0 X, f n / n := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ (Real.log 4 + 4) * X * ∑ n ∈ Ioc 0 X, f n / n + X * ∑ n ∈ Ioc 0 X, f n / n := by
        linarith [sum_mul_log_self_le f hf0 hf1 X]
    _ = _ := by ring

/-! ### Bernoulli comparison of Euler factors -/

/-- `(1 − w/p)⁻¹ ≤ ((1 − 1/p)⁻¹)^w` for `p ≥ 2` and `0 ≤ w ≤ 1`. -/
theorem inv_one_sub_mul_le_rpow {p w : ℝ} (hp : 2 ≤ p) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    (1 - w / p)⁻¹ ≤ ((1 - 1 / p)⁻¹) ^ w := by
  have hs : -1 ≤ -(1 / p) := by
    have : 1 / p ≤ 1 / 2 := by gcongr
    linarith
  have hb := rpow_one_add_le_one_add_mul_self hs hw0 hw1
  have hpos : 0 < 1 + -(1 / p) := by
    have : 1 / p ≤ 1 / 2 := by gcongr
    linarith
  have h1 : (1 + -(1 / p)) ^ w ≤ 1 - w / p := by
    calc (1 + -(1 / p)) ^ w ≤ 1 + w * -(1 / p) := hb
      _ = 1 - w / p := by ring
  have hpow_pos : 0 < (1 + -(1 / p)) ^ w := Real.rpow_pos_of_pos hpos w
  rw [Real.inv_rpow (by linarith), show 1 - 1 / p = 1 + -(1 / p) by ring]
  exact inv_anti₀ hpow_pos h1

end Erdos121DivisorWindow
