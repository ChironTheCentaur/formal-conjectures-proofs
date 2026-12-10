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

/-! ## Rung R2: weighted sums over the primes above `y` -/

/-- `P(y) = ∏_{p ≤ y} (1 − 1/p)⁻¹`. -/
noncomputable def P (y : ℕ) : ℝ := ∏ p ∈ Nat.primesLE y, (1 - (p : ℝ)⁻¹)⁻¹

lemma P_pos (y : ℕ) : 0 < P y :=
  Finset.prod_pos fun _ hp => inv_pos.2 (LonelyRunnerMertens.one_sub_inv_pos
    (Nat.mem_primesLE.1 hp).2)

lemma P_le (y : ℕ) (hy : 2 ≤ y) : P y ≤ Real.exp 9 * Real.log y := by
  have := LonelyRunnerMertens.prod_inv_one_sub_le y hy
  rwa [LonelyRunnerMertens.iic_filter_prime] at this

lemma log_le_P (y : ℕ) : Real.log ((y : ℝ) + 1) ≤ P y :=
  LonelyRunnerMertens.log_le_prod_inv_one_sub y

/-- Euler factors of `primeWeight y a b` split at `y`. -/
lemma euler_split (y x : ℕ) (hyx : y ≤ x) (a b : ℝ) :
    ∏ p ∈ Nat.primesLE x, (1 - primeWeight y a b p / p)⁻¹
      = (∏ p ∈ Nat.primesLE y, (1 - a / p)⁻¹)
        * ∏ p ∈ (Nat.primesLE x).filter (fun p => y < p), (1 - b / p)⁻¹ := by
  rw [LonelyRunnerMertens.prod_primesLE_split hyx]
  congr 1
  · apply Finset.prod_congr rfl
    intro p hp
    rw [Nat.mem_primesLE] at hp
    rw [primeWeight_prime _ _ _ hp.2, pw]; split_ifs <;> first | rfl | omega
  · apply Finset.prod_congr rfl
    intro p hp
    rw [Finset.mem_filter, Nat.mem_primesLE] at hp
    rw [primeWeight_prime _ _ _ hp.1.2, pw]; split_ifs <;> first | rfl | omega

/-- `∏_{y < p ≤ x} (1 − 1/p)⁻¹ = P(x)/P(y)`. -/
lemma prod_large_eq (y x : ℕ) (hyx : y ≤ x) :
    ∏ p ∈ (Nat.primesLE x).filter (fun p => y < p), (1 - (p : ℝ)⁻¹)⁻¹ = P x / P y := by
  rw [P, LonelyRunnerMertens.prod_primesLE_split hyx, ← P]
  field_simp [(P_pos y).ne']

/-- `∏_{y < p ≤ x} (1 − w/p)⁻¹ ≤ (P(x)/P(y))^w` for `0 ≤ w ≤ 1`. -/
lemma prod_large_le (y x : ℕ) (hyx : y ≤ x) {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    ∏ p ∈ (Nat.primesLE x).filter (fun p => y < p), (1 - w / p)⁻¹ ≤ (P x / P y) ^ w := by
  rw [← prod_large_eq y x hyx, ← Real.finsetProd_rpow]
  · apply Finset.prod_le_prod₀
    · intro p hp
      rw [Finset.mem_filter, Nat.mem_primesLE] at hp
      have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.1.2.two_le
      have : w / p ≤ 1 / 2 := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      exact (inv_pos.2 (by linarith)).le
    · intro p hp
      rw [Finset.mem_filter, Nat.mem_primesLE] at hp
      have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.1.2.two_le
      have := inv_one_sub_mul_le_rpow h2 hw0 hw1
      rwa [one_div] at this
  · intro p hp
    rw [Finset.mem_filter, Nat.mem_primesLE] at hp
    exact (inv_pos.2 (LonelyRunnerMertens.one_sub_inv_pos hp.1.2)).le

lemma pw_lt {y : ℕ} {a b : ℝ} (ha : a ≤ 1) (hb : b ≤ 1) (p : ℕ) (hp : p.Prime) :
    primeWeight y a b p < p := by
  rw [primeWeight_prime _ _ _ hp, pw]
  have : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  split_ifs <;> linarith

/-- **`m`-sum, reciprocal form.** `∑_{m ≤ x} w^{Ω_{>y}(m)}/m ≤ P(y)^{1−w} P(x)^w`. -/
theorem sum_div_small_le (y x : ℕ) (hyx : y ≤ x) {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    ∑ m ∈ Ioc 0 x, primeWeight y 1 w m / m ≤ P y ^ (1 - w) * P x ^ w := by
  refine (sum_div_le_euler _ (primeWeight_nonneg zero_le_one hw0) (pw_lt le_rfl hw1) x).trans ?_
  rw [euler_split y x hyx]
  have h1 : ∏ p ∈ Nat.primesLE y, (1 - (1 : ℝ) / p)⁻¹ = P y := by
    simp only [P, one_div]
  rw [h1]
  calc P y * ∏ p ∈ (Nat.primesLE x).filter (fun p => y < p), (1 - w / p)⁻¹
      ≤ P y * (P x / P y) ^ w :=
        mul_le_mul_of_nonneg_left (prod_large_le y x hyx hw0 hw1) (P_pos y).le
    _ = P y ^ (1 - w) * P x ^ w := by
        rw [Real.div_rpow (P_pos x).le (P_pos y).le, Real.rpow_sub (P_pos y), Real.rpow_one]
        field_simp [(Real.rpow_pos_of_pos (P_pos y) w).ne']

/-- **Rough `d`-sum, reciprocal form.** `∑_{d ≤ x, y-rough} w^{Ω(d)}/d ≤ (P(x)/P(y))^w`. -/
theorem sum_div_rough_le (y x : ℕ) (hyx : y ≤ x) {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    ∑ d ∈ Ioc 0 x, primeWeight y 0 w d / d ≤ (P x / P y) ^ w := by
  refine (sum_div_le_euler _ (primeWeight_nonneg le_rfl hw0)
    (pw_lt zero_le_one hw1) x).trans ?_
  rw [euler_split y x hyx]
  simp only [zero_div, sub_zero, inv_one, Finset.prod_const_one, one_mul]
  exact prod_large_le y x hyx hw0 hw1

/-- **`m`-sum.** `(∑_{m ≤ x} w^{Ω_{>y}(m)}) log x ≤ (log 4 + 5) x P(y)^{1−w} P(x)^w`. -/
theorem sum_small_mul_log_le (y x : ℕ) (hyx : y ≤ x) {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    (∑ m ∈ Ioc 0 x, primeWeight y 1 w m) * Real.log x
      ≤ (Real.log 4 + 5) * x * (P y ^ (1 - w) * P x ^ w) := by
  refine (sum_mul_log_le _ (primeWeight_nonneg zero_le_one hw0)
    (primeWeight_le_one zero_le_one hw0 le_rfl hw1) x).trans ?_
  have : 0 ≤ (Real.log 4 + 5) * x := by positivity
  exact mul_le_mul_of_nonneg_left (sum_div_small_le y x hyx hw0 hw1) this

/-- **Rough `d`-sum.** `(∑_{d ≤ x, y-rough} w^{Ω(d)}) log x ≤ (log 4 + 5) x (P(x)/P(y))^w`. -/
theorem sum_rough_mul_log_le (y x : ℕ) (hyx : y ≤ x) {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    (∑ d ∈ Ioc 0 x, primeWeight y 0 w d) * Real.log x
      ≤ (Real.log 4 + 5) * x * (P x / P y) ^ w := by
  refine (sum_mul_log_le _ (primeWeight_nonneg le_rfl hw0)
    (primeWeight_le_one le_rfl hw0 zero_le_one hw1) x).trans ?_
  have : 0 ≤ (Real.log 4 + 5) * x := by positivity
  exact mul_le_mul_of_nonneg_left (sum_div_rough_le y x hyx hw0 hw1) this

/-! ### Counting prime factors above `y` -/

/-- `Ω_{>y}(n)`: prime factors of `n` above `y`, with multiplicity. -/
noncomputable def bigOmegaGt (y n : ℕ) : ℕ :=
  n.factorization.sum fun p k => if y < p then k else 0

/-- `ω_{>y}(n)`: distinct prime factors of `n` above `y`. -/
def omegaGt (y n : ℕ) : ℕ := (n.primeFactors.filter (fun p => y < p)).card

lemma bigOmegaGt_mul (y : ℕ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    bigOmegaGt y (m * n) = bigOmegaGt y m + bigOmegaGt y n := by
  unfold bigOmegaGt
  rw [Nat.factorization_mul hm hn, Finsupp.sum_add_index']
  · intro p; simp
  · intro p k l; split_ifs <;> simp

lemma primeWeight_one_eq (y : ℕ) (b : ℝ) {n : ℕ} (hn : n ≠ 0) :
    primeWeight y 1 b n = b ^ bigOmegaGt y n := by
  simp only [primeWeight, MonoidHom.coe_mk, OneHom.coe_mk, hn, ite_false, bigOmegaGt,
    Finsupp.prod, Finsupp.sum]
  rw [← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro p _
  simp only [pw]
  split_ifs with h1 h2 <;> first | omega | simp

/-- `t^{ω_{>y}(n)} ≤ ∑_{d ∣ n} (t−1)^{Ω(d)} 1_{d\ y\text{-rough}}` for `t ≥ 1`. -/
theorem pow_omegaGt_le (y : ℕ) {t : ℝ} (ht : 1 ≤ t) {n : ℕ} (hn : n ≠ 0) :
    t ^ omegaGt y n ≤ ∑ d ∈ n.divisors, primeWeight y 0 (t - 1) d := by
  classical
  set L := n.primeFactors.filter (fun p => y < p)
  have hLp : ∀ S ∈ L.powerset, ∀ p ∈ S, p.Prime := by
    intro S hS p hp
    exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 (Finset.mem_powerset.1 hS hp)).1
  have hinj : Set.InjOn (fun S : Finset ℕ => ∏ p ∈ S, p) (L.powerset : Set (Finset ℕ)) := by
    intro S hS T hT hST
    have h1 := Nat.primeFactors_prod (hLp S hS)
    have h2 := Nat.primeFactors_prod (hLp T hT)
    simp only at hST
    rw [← h1, ← h2, hST]
  have hsub : L.powerset.image (fun S => ∏ p ∈ S, p) ⊆ n.divisors := by
    intro d hd
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 hd
    rw [Nat.mem_divisors]
    refine ⟨?_, hn⟩
    refine dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ ?_) (Nat.prod_primeFactors_dvd n)
    intro p hp
    exact (Finset.mem_filter.1 (Finset.mem_powerset.1 hS hp)).1
  have hval : ∀ S ∈ L.powerset, primeWeight y 0 (t - 1) (∏ p ∈ S, p) = ∏ p ∈ S, (t - 1) := by
    intro S hS
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro p hp
    have := (Finset.mem_filter.1 (Finset.mem_powerset.1 hS hp)).2
    rw [primeWeight_prime _ _ _ (hLp S hS p hp), pw]; split_ifs <;> first | rfl | omega
  calc t ^ omegaGt y n = ∏ _p ∈ L, ((t - 1) + 1) := by
        rw [Finset.prod_const]; simp [omegaGt, L]
    _ = ∑ S ∈ L.powerset, ∏ _p ∈ S, (t - 1) := Finset.prod_add_one _
    _ = ∑ S ∈ L.powerset, primeWeight y 0 (t - 1) (∏ p ∈ S, p) :=
        Finset.sum_congr rfl fun S hS => (hval S hS).symm
    _ = ∑ d ∈ L.powerset.image (fun S => ∏ p ∈ S, p), primeWeight y 0 (t - 1) d :=
        (Finset.sum_image hinj).symm
    _ ≤ ∑ d ∈ n.divisors, primeWeight y 0 (t - 1) d :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun d _ _ =>
          primeWeight_nonneg le_rfl (by linarith) d

/-- If no `p > y` has `p² ∣ n`, then `Ω_{>y}(n) = ω_{>y}(n)`. -/
lemma bigOmegaGt_eq_omegaGt (y : ℕ) {n : ℕ} (hsq : ∀ p, y < p → p.Prime → ¬ p ^ 2 ∣ n) :
    bigOmegaGt y n = omegaGt y n := by
  classical
  unfold bigOmegaGt omegaGt Finsupp.sum
  rw [Nat.support_factorization, Finset.card_eq_sum_ones, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  split_ifs with h
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have h1 : 0 < n.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1
      (by rwa [Nat.support_factorization]))
    have h2 : n.factorization p < 2 := by
      by_contra hc
      push Not at hc
      have hn0 : n ≠ 0 := by rintro rfl; simp at hp
      exact hsq p h hpp ((Nat.Prime.pow_dvd_iff_le_factorization hpp hn0).2 hc)
    simp only [h, ite_true]; omega
  · simp [h]

/-- **Rankin bound for `ω_{>y}`.** For `1 ≤ t ≤ 2` and `y ≤ N`,
`#{n ≤ N : K < ω_{>y}(n)} · t^K ≤ N (P(N)/P(y))^{t−1}`. -/
theorem card_omegaGt_gt_le (y N K : ℕ) (hyN : y ≤ N) {t : ℝ} (ht1 : 1 ≤ t) (ht2 : t ≤ 2) :
    ((Ioc 0 N).filter (fun n => K < omegaGt y n)).card * t ^ K
      ≤ N * (P N / P y) ^ (t - 1) := by
  classical
  have hH0 : ∀ d, 0 ≤ primeWeight y 0 (t - 1) d := primeWeight_nonneg le_rfl (by linarith)
  have hcount : ((Ioc 0 N).filter (fun n => K < omegaGt y n)).card * t ^ K
      ≤ ∑ n ∈ Ioc 0 N, ∑ d ∈ n.divisors, primeWeight y 0 (t - 1) d := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul, Finset.sum_filter]
    apply Finset.sum_le_sum
    intro n hn
    rw [Finset.mem_Ioc] at hn
    have hpow := pow_omegaGt_le y ht1 (n := n) (by omega)
    split_ifs with h
    · simp only [Nat.cast_one, one_mul]
      exact (pow_le_pow_right₀ ht1 h.le).trans hpow
    · exact Finset.sum_nonneg fun d _ => hH0 d
  refine hcount.trans ?_
  rw [sum_divisors_regroup N (fun d _ => primeWeight y 0 (t - 1) d)]
  have : ∀ d ∈ Ioc 0 N, ∑ _m ∈ Ioc 0 (N / d), primeWeight y 0 (t - 1) d
      ≤ N * (primeWeight y 0 (t - 1) d / d) := by
    intro d hd
    rw [Finset.mem_Ioc] at hd
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd.1
    rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, Nat.sub_zero]
    calc ((N / d : ℕ) : ℝ) * primeWeight y 0 (t - 1) d ≤ ((N : ℝ) / d) * primeWeight y 0 (t - 1) d :=
          mul_le_mul_of_nonneg_right Nat.cast_div_le (hH0 d)
      _ = _ := by ring
  refine (Finset.sum_le_sum this).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_div_rough_le y N hyN (by linarith) (by linarith))
    (Nat.cast_nonneg _)

/-! ### Large square factors -/

lemma sum_inv_sq_le (y N : ℕ) (hy : 1 ≤ y) :
    ∑ k ∈ Ioc y N, ((k : ℝ) ^ 2)⁻¹ ≤ (y : ℝ)⁻¹ := by
  have key : ∀ N, y ≤ N → ∑ k ∈ Ioc y N, ((k : ℝ) ^ 2)⁻¹ ≤ (y : ℝ)⁻¹ - (N : ℝ)⁻¹ := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => simp
    | succ N hyN ih =>
      rw [Finset.sum_Ioc_succ_top (by omega)]
      have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
      have : (((N + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ (N : ℝ)⁻¹ - ((N + 1 : ℕ) : ℝ)⁻¹ := by
        push_cast
        rw [inv_sub_inv hN0.ne' (by positivity)]
        rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
  by_cases h : y ≤ N
  · have := key N h
    have : (0 : ℝ) ≤ (N : ℝ)⁻¹ := by positivity
    linarith
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]; positivity

open Classical in
/-- `#{n ≤ N : p² ∣ n for some prime p > y} ≤ N/y`. -/
theorem card_sq_large_le (y N : ℕ) (hy : 1 ≤ y) :
    (((Ioc 0 N).filter (fun n => ∃ p, y < p ∧ p.Prime ∧ p ^ 2 ∣ n)).card : ℝ) ≤ N / y := by
  classical
  have hsub : (Ioc 0 N).filter (fun n => ∃ p, y < p ∧ p.Prime ∧ p ^ 2 ∣ n)
      ⊆ (Ioc y N).biUnion (fun p => (Ioc 0 N).filter (fun n => p ^ 2 ∣ n)) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Ioc] at hn
    obtain ⟨⟨hn0, hnN⟩, p, hyp, hp, hdvd⟩ := hn
    rw [Finset.mem_biUnion]
    refine ⟨p, ?_, ?_⟩
    · rw [Finset.mem_Ioc]
      refine ⟨hyp, ?_⟩
      have := Nat.le_of_dvd hn0 hdvd
      nlinarith [hp.one_lt]
    · rw [Finset.mem_filter, Finset.mem_Ioc]; exact ⟨⟨hn0, hnN⟩, hdvd⟩
  have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h2 : (((Ioc 0 N).filter (fun n => ∃ p, y < p ∧ p.Prime ∧ p ^ 2 ∣ n)).card : ℝ)
      ≤ ∑ p ∈ Ioc y N, ((N / p ^ 2 : ℕ) : ℝ) := by
    have := (Nat.cast_le (α := ℝ)).2 h1
    rw [Nat.cast_sum] at this
    refine this.trans (le_of_eq (Finset.sum_congr rfl fun p _ => ?_))
    rw [Nat.Ioc_filter_dvd_card_eq_div]
  refine h2.trans ?_
  calc ∑ p ∈ Ioc y N, ((N / p ^ 2 : ℕ) : ℝ) ≤ ∑ p ∈ Ioc y N, (N : ℝ) * ((p : ℝ) ^ 2)⁻¹ := by
        apply Finset.sum_le_sum
        intro p _
        refine Nat.cast_div_le.trans (le_of_eq ?_)
        push_cast; ring
    _ = N * ∑ p ∈ Ioc y N, ((p : ℝ) ^ 2)⁻¹ := by rw [Finset.mul_sum]
    _ ≤ N * (y : ℝ)⁻¹ := mul_le_mul_of_nonneg_left (sum_inv_sq_le y N hy) (Nat.cast_nonneg _)
    _ = N / y := by ring

/-! ### The `y`-smooth part has small total size -/

/-- `log` of the `y`-smooth part of `n`: `∑_{p ≤ y} v_p(n) log p`. -/
noncomputable def smoothLog (y n : ℕ) : ℝ :=
  ∑ p ∈ Nat.primesLE y, (n.factorization p : ℝ) * Real.log p

lemma sum_factorization_eq (N p : ℕ) :
    ∑ n ∈ Ioc 0 N, n.factorization p = (N.factorial).factorization p := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Ioc_succ_top (by omega), ih, Nat.factorial_succ,
      Nat.factorization_mul (by omega) (Nat.factorial_ne_zero N)]
    simp only [Finsupp.add_apply]; ring

lemma sum_factorization_le (N p : ℕ) (hp : p.Prime) :
    ((∑ n ∈ Ioc 0 N, n.factorization p : ℕ) : ℝ) ≤ 2 * N / p := by
  have := Fact.mk hp
  rw [sum_factorization_eq, Nat.factorization_def _ hp]
  have h := sub_one_mul_padicValNat_factorial (p := p) N
  have h' : (p - 1) * padicValNat p N.factorial ≤ N := by rw [h]; exact Nat.sub_le _ _
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hcast : ((p - 1 : ℕ) : ℝ) = p - 1 := by
    rw [Nat.cast_sub hp.one_le]; simp
  have h'' : ((p : ℝ) - 1) * padicValNat p N.factorial ≤ N := by
    rw [← hcast]; exact_mod_cast h'
  rw [le_div_iff₀ (by linarith)]
  have hv : (0 : ℝ) ≤ padicValNat p N.factorial := Nat.cast_nonneg _
  nlinarith

/-- **Markov for the smooth part.** `#{n ≤ N : T < smoothLog y n} · T ≤ 2N(log y + log 4)`. -/
theorem card_smoothLog_gt_le (y N : ℕ) (hy : 1 ≤ y) (T : ℝ) :
    ((Ioc 0 N).filter (fun n => T < smoothLog y n)).card * T
      ≤ 2 * N * (Real.log y + Real.log 4) := by
  classical
  have hnn : ∀ n, 0 ≤ smoothLog y n := fun n => Finset.sum_nonneg fun p hp =>
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by
      exact_mod_cast (Nat.mem_primesLE.1 hp).2.one_lt.le))
  have hcount : ((Ioc 0 N).filter (fun n => T < smoothLog y n)).card * T
      ≤ ∑ n ∈ Ioc 0 N, smoothLog y n := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul, Finset.sum_filter]
    apply Finset.sum_le_sum
    intro n _
    split_ifs with h
    · simp only [Nat.cast_one, one_mul]; exact h.le
    · exact hnn n
  refine hcount.trans ?_
  unfold smoothLog
  rw [Finset.sum_comm]
  have hS := LonelyRunnerMertens.S_le y hy
  unfold LonelyRunnerMertens.S at hS
  calc ∑ p ∈ Nat.primesLE y, ∑ n ∈ Ioc 0 N, (n.factorization p : ℝ) * Real.log p
      ≤ ∑ p ∈ Nat.primesLE y, 2 * N * (Real.log p / p) := by
        apply Finset.sum_le_sum
        intro p hp
        have hpp := (Nat.mem_primesLE.1 hp).2
        have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
        rw [← Finset.sum_mul]
        have := sum_factorization_le N p hpp
        push_cast at this
        calc (∑ n ∈ Ioc 0 N, (n.factorization p : ℝ)) * Real.log p ≤ (2 * N / p) * Real.log p :=
              mul_le_mul_of_nonneg_right this hlog
          _ = _ := by ring
    _ = 2 * N * ∑ p ∈ Nat.primesLE y, Real.log p / p := by rw [Finset.mul_sum]
    _ ≤ 2 * N * (Real.log y + Real.log 4) :=
        mul_le_mul_of_nonneg_left hS (by positivity)

end Erdos121DivisorWindow
