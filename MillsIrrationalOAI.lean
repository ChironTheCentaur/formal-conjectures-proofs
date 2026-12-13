/-
Copyright (c) 2026 Skyler Niedzielski.
Upstream RH formalization: Copyright (c) 2026 OpenAI (`openai/math` @ `0a7d702ba75db81ba09de7600adeefcd637588c1`, Apache-2.0).

Licensed under the Apache License, Version 2.0 (see `LICENSE`).
-/
import FormalConjecturesProofs.MillsIrrationalFC
import FormalConjecturesProofs.Cramer1936Variance
import OAI.NumberTheory.ExtendedRiemannHypothesis.FormalConjectures

/-!
# Mills' Constant Irrationality: Discharging `ShortIntervalPrimes` via `openai/math` RH

Uses `Cramer1936.cramer_conditional_rh` (`p_{n+1} - p_n = O(√p_n log p_n)` under RH) applied to
`OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis` to discharge `ShortIntervalPrimes (5/8)`
(since `5/8 < 2/3`), reducing `Irrational A` for the least Mills constant `A` to
`MahlerRationalPowers` alone.
-/

open Filter Real Asymptotics

namespace Mills

/-- Cramér's RH prime-gap bound `p_{n+1} - p_n = O(√p_n log p_n)` implies `ShortIntervalPrimes (5/8)`. -/
theorem shortIntervalPrimes_five_eighths_of_RH (hRH : RiemannHypothesis) :
    ShortIntervalPrimes (5 / 8 : ℝ) := by
  have hO := Cramer1936.cramer_conditional_rh hRH
  obtain ⟨C, hC_pos, hbound⟩ := Asymptotics.isBigO_iff'.mp hO
  rw [Filter.eventually_atTop] at hbound
  obtain ⟨N₀, hN₀⟩ := hbound
  -- For large x, C * √x * log x < x^(5/8), since (C * log x) / x^(1/8) → 0.
  have hlim : Tendsto (fun x : ℝ => C * Real.log x / x ^ (1 / 8 : ℝ)) atTop (nhds 0) := by
    have h1 := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 8 by norm_num)
    have h2 : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 8 : ℝ)) atTop (nhds 0) :=
      h1.tendsto_div_nhds_zero
    simpa [mul_div_assoc] using h2.const_mul C
  have hev : ∀ᶠ x : ℝ in atTop, C * Real.log x / x ^ (1 / 8 : ℝ) < 1 :=
    hlim.eventually (gt_mem_nhds one_pos)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X₁, hX₁⟩ := hev
  refine ⟨max (max X₁ 4) ((Nat.nth Nat.Prime N₀ : ℝ) + 1), fun x hx => ?_⟩
  have hx1 : X₁ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx4 : (4 : ℝ) ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxN : (Nat.nth Nat.Prime N₀ : ℝ) + 1 ≤ x := le_trans (le_max_right _ _) hx
  have hx_pos : 0 < x := by linarith
  -- Consider the largest index n with p_n ≤ x.
  have hex_gt : ∃ k : ℕ, x < (Nat.nth Nat.Prime k : ℝ) := by
    obtain ⟨k, hk⟩ := Nat.exists_infinite_primes (⌊x⌋₊ + 1)
    refine ⟨Nat.count Nat.Prime k, ?_⟩
    rw [Nat.nth_count hk.2]
    have hlt : x < (⌊x⌋₊ + 1 : ℝ) := Nat.lt_floor_add_one x
    have hle : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
    push_cast at hle
    linarith
  let m := Nat.find hex_gt
  have hm_gt : x < (Nat.nth Nat.Prime m : ℝ) := Nat.find_spec hex_gt
  have hm_pos : N₀ < m := by
    by_contra hle
    push Not at hle
    have hmono : Nat.nth Nat.Prime m ≤ Nat.nth Nat.Prime N₀ :=
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hle
    have hmonoR : (Nat.nth Nat.Prime m : ℝ) ≤ (Nat.nth Nat.Prime N₀ : ℝ) := by exact_mod_cast hmono
    linarith
  have hm_ne : m ≠ 0 := by omega
  let n := m - 1
  have hn_succ : n + 1 = m := Nat.sub_add_cancel (Nat.pos_of_ne_zero hm_ne)
  have hn_ge : N₀ ≤ n := by omega
  have hn_le : (Nat.nth Nat.Prime n : ℝ) ≤ x := by
    by_contra hgt
    push Not at hgt
    have := Nat.find_min hex_gt (show n < m by omega)
    exact this hgt
  have hp_prime : (Nat.nth Nat.Prime n).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n
  have hp_ge2 : (2 : ℝ) ≤ (Nat.nth Nat.Prime n : ℝ) := by exact_mod_cast hp_prime.two_le
  have hp_pos : (0 : ℝ) < (Nat.nth Nat.Prime n : ℝ) := by linarith
  have hlog_p_nonneg : 0 ≤ Real.log (Nat.nth Nat.Prime n : ℝ) := Real.log_nonneg (by linarith)
  have hgap_bound := hN₀ n hn_ge
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hlog_p_nonneg)] at hgap_bound
  have hgap_eq : ((primeGap n : ℕ) : ℝ) =
      (Nat.nth Nat.Prime m : ℝ) - (Nat.nth Nat.Prime n : ℝ) := by
    rw [primeGap, hn_succ, Nat.cast_sub]
    exact ((Nat.nth_strictMono Nat.infinite_setOfPred_prime) (by omega : n < m)).le
  have hsqrt_le : Real.sqrt (Nat.nth Nat.Prime n : ℝ) ≤ Real.sqrt x := Real.sqrt_le_sqrt hn_le
  have hlog_le : Real.log (Nat.nth Nat.Prime n : ℝ) ≤ Real.log x := Real.log_le_log hp_pos hn_le
  have hmul_le : C * (Real.sqrt (Nat.nth Nat.Prime n : ℝ) * Real.log (Nat.nth Nat.Prime n : ℝ)) ≤
      C * (Real.sqrt x * Real.log x) := by
    gcongr
  have hsmall : C * (Real.sqrt x * Real.log x) ≤ x ^ (5 / 8 : ℝ) := by
    have h1 := hX₁ x hx1
    have hx18_pos : 0 < x ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hx_pos _
    have h2 : C * Real.log x < x ^ (1 / 8 : ℝ) := (div_lt_one hx18_pos).mp h1
    have h3 : Real.sqrt x = x ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow x
    have h4 : x ^ (1 / 2 : ℝ) * x ^ (1 / 8 : ℝ) = x ^ (5 / 8 : ℝ) := by
      rw [← Real.rpow_add hx_pos]; norm_num
    have hsq_nonneg : 0 ≤ x ^ (1 / 2 : ℝ) := Real.rpow_nonneg hx_pos.le _
    calc C * (Real.sqrt x * Real.log x)
        = x ^ (1 / 2 : ℝ) * (C * Real.log x) := by rw [h3]; ring
      _ ≤ x ^ (1 / 2 : ℝ) * x ^ (1 / 8 : ℝ) := mul_le_mul_of_nonneg_left h2.le hsq_nonneg
      _ = x ^ (5 / 8 : ℝ) := h4
  refine ⟨Nat.nth Nat.Prime n, hp_prime, ?_, hn_le⟩
  linarith

/-- Discharges `ShortIntervalPrimes (5/8)` via `openai/math` RH. -/
theorem shortIntervalPrimes_five_eighths_via_oai_rh : ShortIntervalPrimes (5 / 8 : ℝ) :=
  shortIntervalPrimes_five_eighths_of_RH
    OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis

/-- **Mills' constant irrationality reduced to Mahler (1957) alone**, with the short-interval
prime input (`θ = 5/8 < 2/3`) discharged via `openai/math` RH + Cramér (1936). -/
theorem irrational_of_mahler_via_oai_rh (hM : MahlerRationalPowers) {A : ℝ} (hA : IsMinMills A) :
    Irrational A :=
  irrational_of_shortIntervalPrimes_mahler (show (5 / 8 : ℝ) < 2 / 3 by norm_num)
    shortIntervalPrimes_five_eighths_via_oai_rh hM hA

end Mills
