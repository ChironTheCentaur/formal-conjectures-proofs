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

public import FormalConjecturesProofs.Artin.LargePrimeRange
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Primorial

/-!
# Target 1 Layer A (H7): Hooley's Four-Range Assembly and Target 3 Corollary

Assembles H3 (`Defs.lean`), H4 (`HooleySplittingBound`), H5 (middle-range Brun–Titchmarsh tail),
H6 (`LargePrimeRange.lean`), and H1's degree lower bound into the master density theorem
`tendsto_primRootCount_div_primeCountLt` and the infinitude corollary `infinite_S_of_pos_density`
(closing Target 3, Erdős 985 `a = 2`, once `HooleySplittingBound 2` is supplied).
-/

@[expose] public section

set_option autoImplicit false

open Filter Topology
open scoped BigOperators

namespace ArtinLayerA

/-- Hooley's Artin density series `∑_{k squarefree} μ(k) / [K_k : ℚ]`. -/
noncomputable def hooleyDensity (a : ℤ) : ℝ :=
  ∑' k : ℕ, if Squarefree k then (ArithmeticFunction.moebius k : ℝ) / (kummerDeg a k : ℝ) else 0

private lemma tendsto_log_pow_div_rpow (n : ℕ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun x : ℕ => (Real.log (x : ℝ)) ^ n / (x : ℝ) ^ r) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => (Real.log x) ^ (n : ℝ) / x ^ r) atTop (𝓝 0) :=
    (isLittleO_log_rpow_rpow_atTop (n : ℝ) hr).tendsto_div_nhds_zero
  have h2 := h1.comp tendsto_natCast_atTop_atTop
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with x hx
  have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show 1 ≤ x by omega)
  simp only [Function.comp_apply, Real.rpow_natCast]

private lemma tendsto_log_div_self_nat :
    Tendsto (fun x : ℕ => Real.log (x : ℝ) / (x : ℝ)) atTop (𝓝 0) := by
  simpa [pow_one, Real.rpow_one] using tendsto_log_pow_div_rpow 1 (by norm_num : (0 : ℝ) < 1)

private lemma odd_le_totient_sq (m : ℕ) (hm : Odd m) : m ≤ (Nat.totient m) ^ 2 := by
  induction m using Nat.strongRecOn with
  | _ n ih =>
    by_cases hn1 : n = 1
    · subst hn1; norm_num
    have hn0 : 0 < n := by
      rcases hm with ⟨k, rfl⟩; omega
    obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn1
    have hp3 : 3 ≤ p := by
      have hp2 := hp.two_le
      have hpne2 : p ≠ 2 := by
        rintro rfl
        rcases hm with ⟨k, rfl⟩
        omega
      omega
    set e := n.factorization p
    have he : 1 ≤ e := Nat.Prime.factorization_pos_of_dvd hp (by omega) hpn
    set r := n / p ^ e
    have hpe_dvd : p ^ e ∣ n := Nat.ordProj_dvd n p
    have hn_eq : n = p ^ e * r := (Nat.mul_div_cancel' hpe_dvd).symm
    have hr_lt : r < n := by
      have hpe_gt : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
      have hr0 : 0 < r := Nat.div_pos (Nat.le_of_dvd hn0 hpe_dvd) (pow_pos hp.pos e)
      nlinarith
    have hr_odd : Odd r := by
      rw [hn_eq] at hm
      exact (Nat.odd_mul.mp hm).2
    have hcop : Nat.Coprime (p ^ e) r := by
      refine Nat.Coprime.pow_left e (hp.coprime_iff_not_dvd.mpr fun hpr => ?_)
      have h1 : p ^ (e + 1) ∣ n := by
        rw [hn_eq, pow_succ]
        exact mul_dvd_mul_left (p ^ e) hpr
      have h2 : e + 1 ≤ n.factorization p :=
        (hp.pow_dvd_iff_le_factorization (by omega)).mp h1
      omega
    have htot_pe : Nat.totient (p ^ e) = p ^ (e - 1) * (p - 1) :=
      Nat.totient_prime_pow hp (by omega)
    have hpe_le : p ^ e ≤ (Nat.totient (p ^ e)) ^ 2 := by
      rw [htot_pe, mul_pow, ← pow_mul]
      have h1 : p ≤ (p - 1) ^ 2 := by
        rcases Nat.exists_eq_add_of_le hp3 with ⟨t, rfl⟩
        simp only [show 3 + t - 1 = 2 + t by omega]
        nlinarith
      have h2 : p ^ (e - 1) ≤ p ^ ((e - 1) * 2) := Nat.pow_le_pow_right hp.pos (by omega)
      calc p ^ e = p ^ (e - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel he]
        _ ≤ p ^ ((e - 1) * 2) * (p - 1) ^ 2 := Nat.mul_le_mul h2 h1
    have hih := ih r hr_lt hr_odd
    rw [hn_eq, Nat.totient_mul hcop, mul_pow]
    exact Nat.mul_le_mul hpe_le hih

private lemma le_two_mul_totient_sq (k : ℕ) (hk : 1 ≤ k) : k ≤ 2 * (Nat.totient k) ^ 2 := by
  set e := k.factorization 2
  set m := k / 2 ^ e
  have h2e_dvd : 2 ^ e ∣ k := Nat.ordProj_dvd k 2
  have hk_eq : k = 2 ^ e * m := (Nat.mul_div_cancel' h2e_dvd).symm
  have hm_odd : Odd m := by
    rw [Nat.odd_iff]
    by_contra h
    have h2m : 2 ∣ m := by omega
    have h1 : 2 ^ (e + 1) ∣ k := by
      rw [hk_eq, pow_succ]
      exact mul_dvd_mul_left (2 ^ e) h2m
    have h2 : e + 1 ≤ k.factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp h1
    omega
  have hcop : Nat.Coprime (2 ^ e) m := by
    refine Nat.Coprime.pow_left e (Nat.prime_two.coprime_iff_not_dvd.mpr fun h2m => ?_)
    rcases hm_odd with ⟨t, ht⟩
    omega
  have hm_le : m ≤ (Nat.totient m) ^ 2 := odd_le_totient_sq m hm_odd
  have h2e_le : 2 ^ e ≤ 2 * (Nat.totient (2 ^ e)) ^ 2 := by
    cases e with
    | zero => norm_num
    | succ d =>
      rw [Nat.totient_prime_pow Nat.prime_two (Nat.succ_pos d)]
      simp only [show 2 - 1 = 1 from rfl, mul_one, ← pow_mul]
      calc 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ, mul_comm]
        _ ≤ 2 * 2 ^ (d * 2) := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) (by omega))
  rw [hk_eq, Nat.totient_mul hcop, mul_pow]
  calc 2 ^ e * m ≤ (2 * (Nat.totient (2 ^ e)) ^ 2) * (Nat.totient m) ^ 2 :=
        Nat.mul_le_mul h2e_le hm_le
    _ = 2 * ((Nat.totient (2 ^ e)) ^ 2 * (Nat.totient m) ^ 2) := by ring

/-- Absolute summability of Hooley's density series from `c * k * φ(k) ≤ kummerDeg a k`. -/
theorem summable_hooleyTerm {a : ℤ} {c : ℝ} (hc : 0 < c)
    (hdeg : ∀ k : ℕ, Squarefree k → c * (k : ℝ) * (Nat.totient k : ℝ) ≤ (kummerDeg a k : ℝ)) :
    Summable fun k : ℕ =>
      if Squarefree k then (ArithmeticFunction.moebius k : ℝ) / (kummerDeg a k : ℝ) else 0 := by
  have hbase : Summable (fun k : ℕ => (Real.sqrt 2 / c) * ((k : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)).mul_left _
  refine Summable.of_norm_bounded hbase fun k => ?_
  by_cases hk : Squarefree k
  · simp only [hk, ↓reduceIte, Real.norm_eq_abs, abs_div]
    have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk.ne_zero
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk1
    have htot_pos : (0 : ℝ) < Nat.totient k := by exact_mod_cast Nat.totient_pos.mpr hk1
    have hdk_pos : (0 : ℝ) < kummerDeg a k := lt_of_lt_of_le (by positivity) (hdeg k hk)
    have hmu : |(ArithmeticFunction.moebius k : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := k)
    have hsq : Real.sqrt ((k : ℝ) / 2) ≤ (Nat.totient k : ℝ) := by
      refine Real.sqrt_le_iff.mpr ⟨htot_pos.le, ?_⟩
      have hnat : (k : ℝ) ≤ 2 * ((Nat.totient k : ℝ)) ^ 2 := by
        exact_mod_cast le_two_mul_totient_sq k hk1
      linarith
    have hsqrt_k : Real.sqrt (k : ℝ) / Real.sqrt 2 ≤ (Nat.totient k : ℝ) := by
      rwa [Real.sqrt_div hkR.le] at hsq
    have h32 : (k : ℝ) ^ (3 / 2 : ℝ) = (k : ℝ) * Real.sqrt (k : ℝ) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hkR, Real.rpow_one,
        Real.sqrt_eq_rpow]
    have hden : c / Real.sqrt 2 * (k : ℝ) ^ (3 / 2 : ℝ) ≤ (kummerDeg a k : ℝ) := by
      rw [h32]
      calc c / Real.sqrt 2 * ((k : ℝ) * Real.sqrt (k : ℝ))
          = c * (k : ℝ) * (Real.sqrt (k : ℝ) / Real.sqrt 2) := by ring
        _ ≤ c * (k : ℝ) * (Nat.totient k : ℝ) := by gcongr
        _ ≤ (kummerDeg a k : ℝ) := hdeg k hk
    have hden_pos : 0 < c / Real.sqrt 2 * (k : ℝ) ^ (3 / 2 : ℝ) := by positivity
    calc |(ArithmeticFunction.moebius k : ℝ)| / |(kummerDeg a k : ℝ)|
        ≤ 1 / (kummerDeg a k : ℝ) := by
          rw [abs_of_pos hdk_pos]
          exact div_le_div_of_nonneg_right hmu hdk_pos.le
      _ ≤ 1 / (c / Real.sqrt 2 * (k : ℝ) ^ (3 / 2 : ℝ)) :=
          one_div_le_one_div_of_le hden_pos hden
      _ = Real.sqrt 2 / c * ((k : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
          field_simp
  · simp only [hk, ↓reduceIte, norm_zero]
    positivity

private lemma primeCountLt_eq_primeCounting_pred {x : ℕ} (hx : 1 ≤ x) :
    primeCountLt x = Nat.primeCounting (x - 1) := by
  unfold primeCountLt
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range, Nat.sub_add_cancel hx]

private lemma primeCountLt_ge_chebyshev :
    ∀ᶠ x : ℕ in atTop, (1 / 4 : ℝ) * (x : ℝ) / Real.log (x : ℝ) ≤ (primeCountLt x : ℝ) := by
  filter_upwards [eventually_ge_atTop 100,
    tendsto_log_div_self_nat.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 0.1))]
    with x hx hrat
  have hxR : (100 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hxm1 : (99 : ℝ) ≤ ((x - 1 : ℕ) : ℝ) := by
    have : 99 ≤ x - 1 := by omega
    exact_mod_cast this
  have hlog_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by linarith)
  have hlogm_pos : 0 < Real.log ((x - 1 : ℕ) : ℝ) := Real.log_pos (by linarith)
  have hlog_le : Real.log ((x - 1 : ℕ) : ℝ) ≤ Real.log (x : ℝ) :=
    Real.log_le_log (by linarith) (by exact_mod_cast Nat.sub_le x 1)
  have hge := Chebyshev.pi_ge (x - 1)
  rw [← primeCountLt_eq_primeCounting_pred (by omega)] at hge
  have hsub_add : (((x - 1 : ℕ) : ℝ) + 1) = (x : ℝ) := by
    have : (x - 1) + 1 = x := by omega
    exact_mod_cast this
  rw [hsub_add] at hge
  have hlogx_le : Real.log (x : ℝ) ≤ 0.1 * (x : ℝ) :=
    le_of_lt ((div_lt_iff₀ (by linarith : (0 : ℝ) < x)).mp hrat)
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hnum : (1 / 4 : ℝ) * (x : ℝ) ≤ ((x - 1 : ℕ) : ℝ) * Real.log 2 - Real.log (x : ℝ) := by
    have hx_sub : ((x - 1 : ℕ) : ℝ) = (x : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hx_sub]
    nlinarith
  have hdiv : (1 / 4 : ℝ) * (x : ℝ) / Real.log (x : ℝ) ≤
      (((x - 1 : ℕ) : ℝ) * Real.log 2 - Real.log (x : ℝ)) / Real.log ((x - 1 : ℕ) : ℝ) := by
    calc (1 / 4 : ℝ) * (x : ℝ) / Real.log (x : ℝ)
        ≤ (1 / 4 : ℝ) * (x : ℝ) / Real.log ((x - 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hlogm_pos hlog_le
      _ ≤ (((x - 1 : ℕ) : ℝ) * Real.log 2 - Real.log (x : ℝ)) / Real.log ((x - 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right hnum hlogm_pos.le
  exact hdiv.trans hge

private lemma tendsto_primeCountLt_atTop :
    Tendsto (fun x : ℕ => (primeCountLt x : ℝ)) atTop atTop := by
  have hcheb : Tendsto (fun x : ℕ => (1 / 4 : ℝ) * (x : ℝ) / Real.log (x : ℝ)) atTop atTop := by
    have hpos : ∀ᶠ x : ℕ in atTop, 0 < Real.log (x : ℝ) / (x : ℝ) := by
      filter_upwards [eventually_ge_atTop 3] with x hx
      have hxR : (3 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
      have : 0 < Real.log (x : ℝ) := Real.log_pos (by linarith)
      positivity
    have hinv := Filter.Tendsto.inv_tendsto_nhdsGT_zero
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_log_div_self_nat hpos)
    have hscaled := hinv.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 4)
    refine hscaled.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with x _
    simp only [Pi.inv_apply, inv_div]
    ring
  exact tendsto_atTop_mono' atTop primeCountLt_ge_chebyshev hcheb

private lemma card_primes_Icc_le {M : ℕ} (hM : 4 ≤ M) :
    (((Finset.Icc 1 M).filter Nat.Prime).card : ℝ) ≤ 5 * (M : ℝ) / Real.log (M : ℝ) := by
  have hcard : ((Finset.Icc 1 M).filter Nat.Prime).card ≤ Nat.primeCounting M := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    refine Finset.card_le_card fun p hp => ?_
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hp ⊢
    exact ⟨by omega, hp.2⟩
  have hMR : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hlogM : 0 < Real.log (M : ℝ) := Real.log_pos (by linarith)
  have hle := Chebyshev.pi_le_log4_mul_div (x := (M : ℝ)) (by linarith)
  rw [Nat.floor_natCast] at hle
  have hlog_sqrt : Real.log (Real.sqrt (M : ℝ)) = Real.log (M : ℝ) / 2 :=
    Real.log_sqrt (by linarith)
  rw [hlog_sqrt] at hle
  have hlog4 : Real.log 4 < 1.4 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_lt_d9
    linarith
  have hsqrt_le : Real.sqrt (M : ℝ) ≤ 2 * (M : ℝ) / Real.log (M : ℝ) := by
    rw [le_div_iff₀ hlogM]
    have h1 : Real.log (Real.sqrt (M : ℝ)) ≤ Real.sqrt (M : ℝ) :=
      Real.log_le_self (Real.sqrt_nonneg _)
    rw [hlog_sqrt] at h1
    have hsq : Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ) = (M : ℝ) := Real.mul_self_sqrt (by linarith)
    nlinarith [Real.sqrt_nonneg (M : ℝ)]
  have hmain : Real.log 4 * (M : ℝ) / (Real.log (M : ℝ) / 2) ≤ 3 * (M : ℝ) / Real.log (M : ℝ) := by
    rw [div_div_eq_mul_div, mul_comm (Real.log 4 * (M : ℝ)) 2, ← mul_assoc]
    exact div_le_div_of_nonneg_right (by nlinarith) hlogM.le
  calc (((Finset.Icc 1 M).filter Nat.Prime).card : ℝ)
      ≤ (Nat.primeCounting M : ℝ) := by exact_mod_cast hcard
    _ ≤ Real.log 4 * (M : ℝ) / (Real.log (M : ℝ) / 2) + Real.sqrt (M : ℝ) := hle
    _ ≤ 3 * (M : ℝ) / Real.log (M : ℝ) + 2 * (M : ℝ) / Real.log (M : ℝ) := add_le_add hmain hsqrt_le
    _ = 5 * (M : ℝ) / Real.log (M : ℝ) := by ring

private lemma card_divisors_primorial_le_two_pow (n : ℕ) :
    (primorial n).divisors.card ≤ 2 ^ n := by
  have hsq : Squarefree (primorial n) := squarefree_primorial n
  have hsub : (primorial n).divisors ⊆
      (primorial n).primeFactors.powerset.image (fun s => ∏ p ∈ s, p) := by
    intro d hd
    rw [Nat.mem_divisors] at hd
    rw [Finset.mem_image]
    exact ⟨d.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono hd.1 hd.2),
      Nat.prod_primeFactors_of_squarefree (hsq.squarefree_of_dvd hd.1)⟩
  have hpf : (primorial n).primeFactors.card ≤ n := by
    rw [primeFactors_primorial]
    have hsub' : Nat.primesLE n ⊆ Finset.Icc 1 n := fun p hp => by
      have hp' := Nat.mem_primesLE.mp hp
      exact Finset.mem_Icc.mpr ⟨hp'.2.pos, hp'.1⟩
    calc (Nat.primesLE n).card ≤ (Finset.Icc 1 n).card := Finset.card_le_card hsub'
      _ = n := by simp
  calc (primorial n).divisors.card
      ≤ ((primorial n).primeFactors.powerset.image (fun s => ∏ p ∈ s, p)).card :=
        Finset.card_le_card hsub
    _ ≤ (primorial n).primeFactors.powerset.card := Finset.card_image_le
    _ = 2 ^ (primorial n).primeFactors.card := Finset.card_powerset _
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hpf

/-- Exact four-range sandbox inequalities for `primRootCount a x`. -/
private lemma primRootCount_le_siftedCount_add (a : ℤ) (P x : ℕ) :
    primRootCount a x ≤ siftedCount a P x + a.natAbs.primeFactors.card := by
  classical
  have hsub : ((Finset.range x).filter fun p : ℕ => p ∈ S a) ⊆
      ((Finset.range x).filter fun p : ℕ =>
        p.Prime ∧ ¬((p : ℤ) ∣ a) ∧ ∀ q ∈ P.primeFactors, ¬ splitsInKummer a q p) ∪
      a.natAbs.primeFactors := by
    intro p hp
    rw [Finset.mem_filter] at hp
    rcases hp with ⟨hpx, hS⟩
    rw [Finset.mem_union]
    by_cases hpa : (p : ℤ) ∣ a
    · right
      have hdvd : p ∣ a.natAbs := Int.ofNat_dvd_left.mp hpa
      have ha0 : a.natAbs ≠ 0 := by
        intro h0
        have : Fact p.Prime := ⟨hS.1⟩
        have haZ : a = 0 := Int.natAbs_eq_zero.mp h0
        have hord := hS.2
        rw [haZ, Int.cast_zero, orderOf_zero] at hord
        have := hS.1.two_le
        omega
      exact Nat.mem_primeFactors.mpr ⟨hS.1, hdvd, ha0⟩
    · left
      rw [Finset.mem_filter]
      refine ⟨hpx, hS.1, hpa, fun q hq => ?_⟩
      exact (mem_S_iff_forall_prime_not_splitsInKummer hS.1 hpa).mp hS q
        (Nat.prime_of_mem_primeFactors hq)
  calc primRootCount a x
      ≤ (((Finset.range x).filter fun p : ℕ =>
          p.Prime ∧ ¬((p : ℤ) ∣ a) ∧ ∀ q ∈ P.primeFactors, ¬ splitsInKummer a q p) ∪
          a.natAbs.primeFactors).card := Finset.card_le_card hsub
    _ ≤ siftedCount a P x + a.natAbs.primeFactors.card := Finset.card_union_le _ _

private lemma siftedCount_le_primRootCount_add_three_ranges (a : ℤ) (x m₁ m₂ m₃ : ℕ) {ξ₃ : ℝ}
    (hξ₃ : (m₃ : ℝ) ≤ ξ₃ ∧ ξ₃ < (m₃ : ℝ) + 1) :
    siftedCount a (primorial m₁) x ≤
      primRootCount a x +
        (∑ q ∈ (Finset.Ioc m₁ m₂).filter Nat.Prime, splitCount a q x) +
        (∑ q ∈ (Finset.Ioc m₂ m₃).filter Nat.Prime, splitCount a q x) +
        (largeRangeSet a x ξ₃).card := by
  classical
  set A := (Finset.range x).filter fun p : ℕ =>
    p.Prime ∧ ¬((p : ℤ) ∣ a) ∧ ∀ q ∈ (primorial m₁).primeFactors, ¬ splitsInKummer a q p
  set B := (Finset.range x).filter fun p : ℕ => p ∈ S a
  set R₂ := ((Finset.Ioc m₁ m₂).filter Nat.Prime).biUnion
    (fun q => (Finset.range x).filter fun p : ℕ => splitsInKummer a q p)
  set R₃ := ((Finset.Ioc m₂ m₃).filter Nat.Prime).biUnion
    (fun q => (Finset.range x).filter fun p : ℕ => splitsInKummer a q p)
  have hsub : A ⊆ B ∪ R₂ ∪ R₃ ∪ largeRangeSet a x ξ₃ := by
    intro p hp
    rw [Finset.mem_filter] at hp
    rcases hp with ⟨hpx, hpp, hpa, hno⟩
    by_cases hS : p ∈ S a
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpx, hS⟩)))
    · have hex : ∃ q : ℕ, q.Prime ∧ splitsInKummer a q p := by
        by_contra hall
        push Not at hall
        exact hS ((mem_S_iff_forall_prime_not_splitsInKummer hpp hpa).mpr hall)
      rcases hex with ⟨q, hqp, hqsp⟩
      have hqm₁ : m₁ < q := by
        by_contra hle
        push Not at hle
        have hmem : q ∈ (primorial m₁).primeFactors := by
          rw [primeFactors_primorial, Nat.mem_primesLE]
          exact ⟨hle, hqp⟩
        exact hno q hmem hqsp
      by_cases hqm₂ : q ≤ m₂
      · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
        rw [Finset.mem_biUnion]
        exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hqm₁, hqm₂⟩, hqp⟩,
          Finset.mem_filter.mpr ⟨hpx, hqsp⟩⟩
      · by_cases hqm₃ : q ≤ m₃
        · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
          rw [Finset.mem_biUnion]
          exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hqm₃⟩, hqp⟩,
            Finset.mem_filter.mpr ⟨hpx, hqsp⟩⟩
        · refine Finset.mem_union_right _ ?_
          rw [largeRangeSet, Finset.mem_filter]
          refine ⟨hpx, q, hqp, ?_, hqsp⟩
          have hqgt : (m₃ : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast (show m₃ + 1 ≤ q by omega)
          linarith
  have h1 : A.card ≤ B.card + R₂.card + R₃.card + (largeRangeSet a x ξ₃).card := by
    calc A.card ≤ (B ∪ R₂ ∪ R₃ ∪ largeRangeSet a x ξ₃).card := Finset.card_le_card hsub
      _ ≤ (B ∪ R₂ ∪ R₃).card + (largeRangeSet a x ξ₃).card := Finset.card_union_le _ _
      _ ≤ (B ∪ R₂).card + R₃.card + (largeRangeSet a x ξ₃).card := by
          have := Finset.card_union_le (B ∪ R₂) R₃; omega
      _ ≤ B.card + R₂.card + R₃.card + (largeRangeSet a x ξ₃).card := by
          have := Finset.card_union_le B R₂; omega
  have hR₂ : R₂.card ≤ ∑ q ∈ (Finset.Ioc m₁ m₂).filter Nat.Prime, splitCount a q x :=
    Finset.card_biUnion_le
  have hR₃ : R₃.card ≤ ∑ q ∈ (Finset.Ioc m₂ m₃).filter Nat.Prime, splitCount a q x :=
    Finset.card_biUnion_le
  change A.card ≤ B.card + _ + _ + _
  omega

private lemma tendsto_mainTerm_primorial {a : ℤ} {c : ℝ} (hc : 0 < c)
    (hdeg : ∀ k : ℕ, Squarefree k → c * (k : ℝ) * (Nat.totient k : ℝ) ≤ (kummerDeg a k : ℝ))
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    Tendsto
      (fun x : ℕ => ∑ k ∈ (primorial (m x)).divisors,
        (ArithmeticFunction.moebius k : ℝ) / (kummerDeg a k : ℝ))
      atTop (𝓝 (hooleyDensity a)) := by
  let f : ℕ → ℝ := fun k =>
    if Squarefree k then (ArithmeticFunction.moebius k : ℝ) / (kummerDeg a k : ℝ) else 0
  have hf_sum : Summable f := summable_hooleyTerm hc hdeg
  have hnorm : Summable (fun k => ‖f k‖) := hf_sum.norm
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hnorm.hasSum.tendsto_sum_nat) (ε / 2) (by linarith)
  have htail : ∀ s : Finset ℕ, Finset.range N ⊆ s →
      |∑ k ∈ s, f k - hooleyDensity a| < ε := by
    intro s hs
    have hdiff_s : |∑ k ∈ s, f k - ∑ k ∈ Finset.range N, f k| ≤
        ∑ k ∈ s \ Finset.range N, ‖f k‖ := by
      rw [← Finset.sum_sdiff hs, add_sub_cancel_right]
      exact Finset.abs_sum_le_sum_abs _ _
    have hsum_sdiff : ∑ k ∈ s \ Finset.range N, ‖f k‖ ≤
        (∑' k, ‖f k‖) - ∑ k ∈ Finset.range N, ‖f k‖ := by
      have hle : ∑ k ∈ s \ Finset.range N, ‖f k‖ + ∑ k ∈ Finset.range N, ‖f k‖ ≤ ∑' k, ‖f k‖ := by
        rw [Finset.sum_sdiff hs]
        exact hnorm.sum_le_tsum s (fun _ _ => norm_nonneg _)
      linarith
    have hnorm_N : |(∑ k ∈ Finset.range N, ‖f k‖) - ∑' k, ‖f k‖| < ε / 2 := by
      simpa [Real.dist_eq] using hN N le_rfl
    have hnorm_le : (∑' k, ‖f k‖) - ∑ k ∈ Finset.range N, ‖f k‖ < ε / 2 := by
      have hge : ∑ k ∈ Finset.range N, ‖f k‖ ≤ ∑' k, ‖f k‖ :=
        hnorm.sum_le_tsum _ (fun _ _ => norm_nonneg _)
      rw [abs_of_nonpos (by linarith)] at hnorm_N
      linarith
    have htsum_N : |∑ k ∈ Finset.range N, f k - hooleyDensity a| ≤
        (∑' k, ‖f k‖) - ∑ k ∈ Finset.range N, ‖f k‖ := by
      have h1 : ∑ k ∈ Finset.range N, f k + ∑' k, f (k + N) = hooleyDensity a :=
        hf_sum.sum_add_tsum_nat_add N
      have h2 : ∑ k ∈ Finset.range N, ‖f k‖ + ∑' k, ‖f (k + N)‖ = ∑' k, ‖f k‖ :=
        hnorm.sum_add_tsum_nat_add N
      have h3 : |∑' k, f (k + N)| ≤ ∑' k, ‖f (k + N)‖ := by
        simpa [Real.norm_eq_abs] using
          norm_tsum_le_tsum_norm (hnorm.comp_injective (add_left_injective N))
      have heq : ∑ k ∈ Finset.range N, f k - hooleyDensity a = -(∑' k, f (k + N)) := by linarith
      rw [heq, abs_neg]
      linarith
    have htri : |∑ k ∈ s, f k - hooleyDensity a| ≤
        |∑ k ∈ s, f k - ∑ k ∈ Finset.range N, f k| +
        |∑ k ∈ Finset.range N, f k - hooleyDensity a| := by
      have heq : ∑ k ∈ s, f k - hooleyDensity a =
          (∑ k ∈ s, f k - ∑ k ∈ Finset.range N, f k) +
          (∑ k ∈ Finset.range N, f k - hooleyDensity a) := by ring
      rw [heq]
      exact abs_add_le _ _
    linarith
  obtain ⟨X, hX⟩ := eventually_atTop.mp (hm.eventually_ge_atTop N)
  refine ⟨X, fun x hx => ?_⟩
  rw [Real.dist_eq]
  have hmx : N ≤ m x := hX x hx
  have hsqP : Squarefree (primorial (m x)) := squarefree_primorial (m x)
  have heq : (∑ k ∈ (primorial (m x)).divisors,
      (ArithmeticFunction.moebius k : ℝ) / (kummerDeg a k : ℝ)) =
      ∑ k ∈ (primorial (m x)).divisors ∪ Finset.range N, f k := by
    have h1 : (∑ k ∈ (primorial (m x)).divisors,
        (ArithmeticFunction.moebius k : ℝ) / (kummerDeg a k : ℝ)) =
        ∑ k ∈ (primorial (m x)).divisors, f k := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hksq : Squarefree k := hsqP.squarefree_of_dvd (Nat.dvd_of_mem_divisors hk)
      simp [f, hksq]
    rw [h1]
    refine Finset.sum_subset Finset.subset_union_left fun k hk hnot => ?_
    simp only [Finset.mem_union] at hk
    have hkN : k ∈ Finset.range N := hk.resolve_left hnot
    have hklt : k < N := Finset.mem_range.mp hkN
    by_cases hksq : Squarefree k
    · exfalso
      apply hnot
      rw [Nat.mem_divisors]
      refine ⟨?_, primorial_ne_zero (m x)⟩
      exact dvd_trans hksq.dvd_primorial (primorial_dvd_primorial (by omega))
    · simp [f, hksq]
  rw [heq]
  exact htail _ Finset.subset_union_right

private lemma tendsto_log_div_six_atTop :
    Tendsto (fun x : ℕ => ⌊Real.log (x : ℝ) / 6⌋₊) atTop atTop :=
  tendsto_nat_floor_atTop.comp
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num))

private lemma range1_err_tendsto_zero {a : ℤ} {C : ℝ} (hC : 0 ≤ C) :
    Tendsto (fun x : ℕ =>
      (∑ k ∈ (primorial ⌊Real.log (x : ℝ) / 6⌋₊).divisors,
        C * (Real.sqrt (x : ℝ) * Real.log ((k : ℝ) * (x : ℝ)) +
          Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1)))) / (primeCountLt x : ℝ))
      atTop (𝓝 0) := by
  have hpow := tendsto_log_pow_div_rpow 2 (by norm_num : (0 : ℝ) < 1 / 4)
  have hA : (1 : ℝ) ≤ (a.natAbs : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) a.natAbs]
  set K : ℝ := 12 * C * (2 + Real.log (2 * ((a.natAbs : ℝ) + 1)))
  have hdom : Tendsto (fun x : ℕ => K * ((Real.log (x : ℝ)) ^ 2 / (x : ℝ) ^ (1 / 4 : ℝ)))
      atTop (𝓝 0) := by simpa using hpow.const_mul K
  refine squeeze_zero' ?_ ?_ hdom
  · filter_upwards [eventually_ge_atTop 100, primeCountLt_ge_chebyshev] with x hx _
    have hxR : (100 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    refine div_nonneg (Finset.sum_nonneg fun k hk => ?_) (Nat.cast_nonneg _)
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hk
    have h1 : 0 ≤ Real.log ((k : ℝ) * (x : ℝ)) := Real.log_nonneg (by nlinarith)
    have h2 : 0 ≤ Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1)) := Real.log_nonneg (by nlinarith)
    positivity
  · filter_upwards [eventually_ge_atTop 1000, primeCountLt_ge_chebyshev] with x hx hpi
    have hxR : (1000 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    have hxpos : (0 : ℝ) < (x : ℝ) := by linarith
    have hlog_ge1 : (1 : ℝ) ≤ Real.log (x : ℝ) := by
      have : Real.exp 1 ≤ (x : ℝ) := Real.exp_one_lt_d9.le.trans (by linarith)
      exact (Real.le_log_iff_exp_le hxpos).mpr this
    have hlog_pos : 0 < Real.log (x : ℝ) := by linarith
    set m := ⌊Real.log (x : ℝ) / 6⌋₊
    have hm_le : (m : ℝ) ≤ Real.log (x : ℝ) / 6 := Nat.floor_le (by positivity)
    have hlog4 : Real.log 4 < 1.5 := by
      have : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      have := Real.log_two_lt_d9
      linarith
    have hP_le : (primorial m : ℝ) ≤ (x : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 : (primorial m : ℝ) ≤ (4 : ℝ) ^ m := by exact_mod_cast primorial_le_four_pow m
      have h2 : (4 : ℝ) ^ m = Real.exp ((m : ℝ) * Real.log 4) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4), mul_comm]
      calc (primorial m : ℝ) ≤ Real.exp ((m : ℝ) * Real.log 4) := by rw [← h2]; exact h1
        _ ≤ Real.exp ((1 / 4 : ℝ) * Real.log (x : ℝ)) := Real.exp_le_exp.mpr (by nlinarith)
        _ = (x : ℝ) ^ (1 / 4 : ℝ) := by rw [Real.rpow_def_of_pos hxpos, mul_comm]
    have hP_le_x : (primorial m : ℝ) ≤ (x : ℝ) := by
      calc (primorial m : ℝ) ≤ (x : ℝ) ^ (1 / 4 : ℝ) := hP_le
        _ ≤ (x : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = (x : ℝ) := Real.rpow_one _
    have hcard_le : ((primorial m).divisors.card : ℝ) ≤ (x : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 : ((primorial m).divisors.card : ℝ) ≤ (2 : ℝ) ^ m := by
        exact_mod_cast card_divisors_primorial_le_two_pow m
      have h2 : (2 : ℝ) ^ m ≤ (4 : ℝ) ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) m
      have h3 : (4 : ℝ) ^ m = Real.exp ((m : ℝ) * Real.log 4) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4), mul_comm]
      calc ((primorial m).divisors.card : ℝ) ≤ Real.exp ((m : ℝ) * Real.log 4) := by
            rw [← h3]; exact h1.trans h2
        _ ≤ Real.exp ((1 / 4 : ℝ) * Real.log (x : ℝ)) := Real.exp_le_exp.mpr (by nlinarith)
        _ = (x : ℝ) ^ (1 / 4 : ℝ) := by rw [Real.rpow_def_of_pos hxpos, mul_comm]
    have hlogA0 : 0 ≤ Real.log (2 * ((a.natAbs : ℝ) + 1)) := Real.log_nonneg (by linarith)
    have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (x : ℝ) := by
      rw [Real.le_sqrt (by norm_num) hxpos.le]; linarith
    have hterm : ∀ k ∈ (primorial m).divisors,
        C * (Real.sqrt (x : ℝ) * Real.log ((k : ℝ) * (x : ℝ)) +
          Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1))) ≤
          3 * C * (2 + Real.log (2 * ((a.natAbs : ℝ) + 1))) *
            (Real.sqrt (x : ℝ) * Real.log (x : ℝ)) := by
      intro k hk
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hk
      have hkx : (k : ℝ) ≤ (x : ℝ) :=
        (show (k : ℝ) ≤ (primorial m : ℝ) by
          exact_mod_cast Nat.le_of_dvd (primorial_pos m) (Nat.dvd_of_mem_divisors hk)).trans hP_le_x
      have hlogkx : Real.log ((k : ℝ) * (x : ℝ)) ≤ 2 * Real.log (x : ℝ) := by
        rw [Real.log_mul (by linarith) hxpos.ne']
        linarith [Real.log_le_log (by linarith) hkx]
      have hlog2ka : Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1)) ≤
          Real.log (x : ℝ) + Real.log (2 * ((a.natAbs : ℝ) + 1)) := by
        rw [show 2 * (k : ℝ) * ((a.natAbs : ℝ) + 1) = (k : ℝ) * (2 * ((a.natAbs : ℝ) + 1)) by ring,
          Real.log_mul (by linarith) (by positivity)]
        linarith [Real.log_le_log (by linarith) hkx]
      have hSL : (1 : ℝ) ≤ Real.sqrt (x : ℝ) * Real.log (x : ℝ) := by nlinarith
      have hSL2 : Real.log (x : ℝ) ≤ Real.sqrt (x : ℝ) * Real.log (x : ℝ) := by nlinarith
      have hinner : Real.sqrt (x : ℝ) * Real.log ((k : ℝ) * (x : ℝ)) +
          Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1)) ≤
          3 * (2 + Real.log (2 * ((a.natAbs : ℝ) + 1))) *
            (Real.sqrt (x : ℝ) * Real.log (x : ℝ)) := by
        have h1 : Real.sqrt (x : ℝ) * Real.log ((k : ℝ) * (x : ℝ)) ≤
            2 * (Real.sqrt (x : ℝ) * Real.log (x : ℝ)) := by nlinarith
        have h2 : Real.log (2 * ((a.natAbs : ℝ) + 1)) ≤
            Real.log (2 * ((a.natAbs : ℝ) + 1)) * (Real.sqrt (x : ℝ) * Real.log (x : ℝ)) := by
          nlinarith
        nlinarith
      calc C * (Real.sqrt (x : ℝ) * Real.log ((k : ℝ) * (x : ℝ)) +
              Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1)))
          ≤ C * (3 * (2 + Real.log (2 * ((a.natAbs : ℝ) + 1))) *
              (Real.sqrt (x : ℝ) * Real.log (x : ℝ))) := mul_le_mul_of_nonneg_left hinner hC
        _ = 3 * C * (2 + Real.log (2 * ((a.natAbs : ℝ) + 1))) *
              (Real.sqrt (x : ℝ) * Real.log (x : ℝ)) := by ring
    have hsum : (∑ k ∈ (primorial m).divisors,
        C * (Real.sqrt (x : ℝ) * Real.log ((k : ℝ) * (x : ℝ)) +
          Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1)))) ≤
        (x : ℝ) ^ (1 / 4 : ℝ) *
          (3 * C * (2 + Real.log (2 * ((a.natAbs : ℝ) + 1))) *
            (Real.sqrt (x : ℝ) * Real.log (x : ℝ))) := by
      calc (∑ k ∈ (primorial m).divisors, _)
          ≤ ∑ _k ∈ (primorial m).divisors,
              (3 * C * (2 + Real.log (2 * ((a.natAbs : ℝ) + 1))) *
                (Real.sqrt (x : ℝ) * Real.log (x : ℝ))) := Finset.sum_le_sum hterm
        _ = ((primorial m).divisors.card : ℝ) * _ := by simp
        _ ≤ (x : ℝ) ^ (1 / 4 : ℝ) * _ := mul_le_mul_of_nonneg_right hcard_le (by positivity)
    have hpi_pos : (0 : ℝ) < (1 / 4 : ℝ) * (x : ℝ) / Real.log (x : ℝ) := by positivity
    have hpow_id : (x : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (x : ℝ) / (x : ℝ) =
        ((x : ℝ) ^ (1 / 4 : ℝ))⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hxpos, show (1 / 4 : ℝ) + 1 / 2 = 3 / 4 by norm_num]
      rw [div_eq_iff hxpos.ne', ← Real.rpow_neg hxpos.le, ← Real.rpow_add_one hxpos.ne']
      norm_num
    calc (∑ k ∈ (primorial m).divisors, _) / (primeCountLt x : ℝ)
        ≤ ((x : ℝ) ^ (1 / 4 : ℝ) *
            (3 * C * (2 + Real.log (2 * ((a.natAbs : ℝ) + 1))) *
              (Real.sqrt (x : ℝ) * Real.log (x : ℝ)))) /
            ((1 / 4 : ℝ) * (x : ℝ) / Real.log (x : ℝ)) :=
          div_le_div₀ (by positivity) hsum hpi_pos hpi
      _ = K * ((Real.log (x : ℝ)) ^ 2 * ((x : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (x : ℝ) / (x : ℝ))) := by
          generalize (x : ℝ) ^ (1 / 4 : ℝ) = r
          simp only [K]; field_simp; ring
      _ = K * ((Real.log (x : ℝ)) ^ 2 / (x : ℝ) ^ (1 / 4 : ℝ)) := by
          rw [hpow_id, ← div_eq_mul_inv (Real.log (x : ℝ) ^ 2)]

private lemma sum_inv_mul_pred_tail_le {m₁ m₂ : ℕ} (hm₁ : 2 ≤ m₁) :
    (∑ q ∈ (Finset.Ioc m₁ m₂).filter Nat.Prime, (1 : ℝ) / ((q : ℝ) * ((q : ℝ) - 1))) ≤
      1 / ((m₁ : ℝ) - 1) := by
  have hm₁R : (2 : ℝ) ≤ (m₁ : ℝ) := by exact_mod_cast hm₁
  have hsub : (Finset.Ioc m₁ m₂).filter Nat.Prime ⊆ Finset.Ioc m₁ m₂ := Finset.filter_subset _ _
  have h1 : (∑ q ∈ (Finset.Ioc m₁ m₂).filter Nat.Prime, (1 : ℝ) / ((q : ℝ) * ((q : ℝ) - 1))) ≤
      ∑ q ∈ Finset.Ioc m₁ m₂, (1 : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun q hq _ => by
      have hq2 : (2 : ℝ) ≤ (q : ℝ) := by
        have := (Finset.mem_Ioc.mp hq).1; exact_mod_cast (show 2 ≤ q by omega)
      have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
      positivity
  have htele : ∀ n : ℕ, (∑ q ∈ Finset.Ioc m₁ n, (1 : ℝ) / ((q : ℝ) * ((q : ℝ) - 1))) ≤
      1 / ((m₁ : ℝ) - 1) := by
    intro n
    by_cases hmn : m₁ ≤ n
    · have heq : (∑ q ∈ Finset.Ioc m₁ n, (1 : ℝ) / ((q : ℝ) * ((q : ℝ) - 1))) =
          1 / (m₁ : ℝ) - 1 / (n : ℝ) := by
        induction n, hmn using Nat.le_induction with
        | base => simp
        | succ k hk ih =>
          rw [Finset.sum_Ioc_succ_top hk, ih]
          have hk1 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
          have hk2 : (0 : ℝ) < (k : ℝ) + 1 := by linarith
          push_cast
          rw [add_sub_cancel_right]
          field_simp
          ring
      rw [heq]
      have h1' : (0 : ℝ) < (m₁ : ℝ) - 1 := by linarith
      have h2' : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
      have h3' : 1 / (m₁ : ℝ) ≤ 1 / ((m₁ : ℝ) - 1) :=
        one_div_le_one_div_of_le h1' (by linarith)
      linarith
    · have : Finset.Ioc m₁ n = ∅ := Finset.Ioc_eq_empty (by omega)
      rw [this, Finset.sum_empty]
      have h1' : (0 : ℝ) < (m₁ : ℝ) - 1 := by linarith
      positivity
  exact h1.trans (htele m₂)

set_option maxHeartbeats 600000 in
private lemma range2_err_tendsto_zero {a : ℤ} {c : ℝ} (hc : 0 < c)
    (hdeg : ∀ k : ℕ, Squarefree k → c * (k : ℝ) * (Nat.totient k : ℝ) ≤ (kummerDeg a k : ℝ))
    (hH4 : HooleySplittingBound a) :
    Tendsto (fun x : ℕ =>
      (∑ q ∈ (Finset.Ioc ⌊Real.log (x : ℝ) / 6⌋₊
        ⌊Real.sqrt (x : ℝ) / (Real.log (x : ℝ)) ^ 2⌋₊).filter Nat.Prime,
        (splitCount a q x : ℝ)) / (primeCountLt x : ℝ))
      atTop (𝓝 0) := by
  rcases hH4 with ⟨C, hC, hbound⟩
  have hlog_inf : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinv_log : Tendsto (fun x : ℕ => (1 : ℝ) / Real.log (x : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog_inf
  have hxi2_inf :
      Tendsto (fun x : ℕ => Real.sqrt (x : ℝ) / (Real.log (x : ℝ)) ^ 2) atTop atTop := by
    have h1 := tendsto_log_pow_div_rpow 2 (by norm_num : (0 : ℝ) < 1 / 2)
    have hpos : ∀ᶠ x : ℕ in atTop, 0 < (Real.log (x : ℝ)) ^ 2 / (x : ℝ) ^ (1 / 2 : ℝ) := by
      filter_upwards [eventually_ge_atTop 10] with x hx
      have hxR : (10 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
      have : 0 < Real.log (x : ℝ) := Real.log_pos (by linarith)
      positivity
    have hinv := Filter.Tendsto.inv_tendsto_nhdsGT_zero
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h1 hpos)
    refine hinv.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with x _
    simp only [Pi.inv_apply, inv_div, Real.sqrt_eq_rpow]
  have hxi2_ratio : Tendsto (fun x : ℕ =>
      Real.log (Real.sqrt (x : ℝ) / (Real.log (x : ℝ)) ^ 2) / Real.log (x : ℝ))
      atTop (𝓝 (1 / 2)) := by
    have hloglog :
        Tendsto (fun x : ℕ => Real.log (Real.log (x : ℝ)) / Real.log (x : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun y : ℝ => Real.log y / y) atTop (𝓝 0) := by
        simpa [Real.rpow_one] using
          (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
      exact h1.comp hlog_inf
    have hlim :
        Tendsto (fun x : ℕ => (1 / 2 : ℝ) - 2 * (Real.log (Real.log (x : ℝ)) / Real.log (x : ℝ)))
        atTop (𝓝 (1 / 2)) := by
      simpa using tendsto_const_nhds.sub (hloglog.const_mul 2)
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 10] with x hx
    have hxR : (10 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    have hlog_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by linarith)
    rw [Real.log_div (Real.sqrt_ne_zero'.mpr (by linarith)) (by positivity),
      Real.log_sqrt (by linarith), Real.log_pow]
    push_cast
    field_simp
  set K₂ : ℝ := 12 / c + 300 * C * (2 + Real.log (2 * ((a.natAbs : ℝ) + 1)))
  have hdom : Tendsto (fun x : ℕ => K₂ / Real.log (x : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hinv_log.const_mul K₂
  refine squeeze_zero' ?_ ?_ hdom
  · filter_upwards [eventually_ge_atTop 2] with x _
    exact div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · filter_upwards [eventually_ge_atTop 1000, primeCountLt_ge_chebyshev,
      hlog_inf.eventually_ge_atTop 24, hxi2_inf.eventually_ge_atTop 10,
      hxi2_ratio.eventually (lt_mem_nhds (by norm_num : (1 / 4 : ℝ) < 1 / 2))]
      with x hx hpi hlog24 hxi2_10 hxi2_rat_gt
    have hxR : (1000 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    have hxpos : (0 : ℝ) < (x : ℝ) := by linarith
    have hlog_pos : 0 < Real.log (x : ℝ) := by linarith
    have hA : (1 : ℝ) ≤ (a.natAbs : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) a.natAbs]
    have hlogA0 : 0 ≤ Real.log (2 * ((a.natAbs : ℝ) + 1)) := Real.log_nonneg (by linarith)
    set m₁ := ⌊Real.log (x : ℝ) / 6⌋₊
    set ξ₂ := Real.sqrt (x : ℝ) / (Real.log (x : ℝ)) ^ 2
    set m₂ := ⌊ξ₂⌋₊
    have hm₁_ge : 4 ≤ m₁ := Nat.le_floor (by norm_num; linarith)
    have hm₂_ge : 10 ≤ m₂ := Nat.le_floor (by norm_num; linarith)
    have hpi_pos : (0 : ℝ) < (primeCountLt x : ℝ) :=
      lt_of_lt_of_le (by positivity) hpi
    have hsplit_le : ∀ q ∈ (Finset.Ioc m₁ m₂).filter Nat.Prime,
        (splitCount a q x : ℝ) ≤
          (primeCountLt x : ℝ) / (c * (q : ℝ) * ((q : ℝ) - 1)) +
          C * (2 + Real.log (2 * ((a.natAbs : ℝ) + 1))) *
            (3 * Real.sqrt (x : ℝ) * Real.log (x : ℝ)) := by
      intro q hq
      have hqp : q.Prime := (Finset.mem_filter.mp hq).2
      have hqsq : Squarefree q := hqp.squarefree
      have hq_le_x : (q : ℝ) ≤ (x : ℝ) := by
        have h1 : q ≤ m₂ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).2
        have h2 : (m₂ : ℝ) ≤ ξ₂ := Nat.floor_le (by positivity)
        have hlog_sq_ge1 : (1 : ℝ) ≤ (Real.log (x : ℝ)) ^ 2 := by nlinarith
        have h3 : ξ₂ ≤ Real.sqrt (x : ℝ) :=
          div_le_self (Real.sqrt_nonneg _) hlog_sq_ge1
        have h4 : Real.sqrt (x : ℝ) ≤ (x : ℝ) := by
          rw [Real.sqrt_le_iff]; exact ⟨hxpos.le, by nlinarith⟩
        exact (show (q : ℝ) ≤ (m₂ : ℝ) by exact_mod_cast h1).trans (h2.trans (h3.trans h4))
      have hb := (abs_sub_le_iff.mp (hbound q hqsq x (by omega))).1
      have htot : (Nat.totient q : ℝ) = (q : ℝ) - 1 := by
        rw [Nat.totient_prime hqp, Nat.cast_sub hqp.one_lt.le, Nat.cast_one]
      have hdeg_q : c * (q : ℝ) * ((q : ℝ) - 1) ≤ (kummerDeg a q : ℝ) := by
        rw [← htot]; exact hdeg q hqsq
      have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqp.two_le
      have hden_q_pos : 0 < c * (q : ℝ) * ((q : ℝ) - 1) := by
        have hqsub : (0 : ℝ) < (q : ℝ) - 1 := by linarith
        positivity
      have hmain : (primeCountLt x : ℝ) / (kummerDeg a q : ℝ) ≤
          (primeCountLt x : ℝ) / (c * (q : ℝ) * ((q : ℝ) - 1)) :=
        div_le_div_of_nonneg_left hpi_pos.le hden_q_pos hdeg_q
      have hlogqx : Real.log ((q : ℝ) * (x : ℝ)) ≤ 2 * Real.log (x : ℝ) := by
        rw [Real.log_mul (by linarith) hxpos.ne']
        linarith [Real.log_le_log (by linarith) hq_le_x]
      have hlog2qa : Real.log (2 * (q : ℝ) * ((a.natAbs : ℝ) + 1)) ≤
          Real.log (x : ℝ) + Real.log (2 * ((a.natAbs : ℝ) + 1)) := by
        rw [show 2 * (q : ℝ) * ((a.natAbs : ℝ) + 1) = (q : ℝ) * (2 * ((a.natAbs : ℝ) + 1)) by ring,
          Real.log_mul (by linarith) (by positivity)]
        linarith [Real.log_le_log (by linarith) hq_le_x]
      have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (x : ℝ) := by
        rw [Real.le_sqrt (by norm_num) hxpos.le]; linarith
      have hSL : (1 : ℝ) ≤ Real.sqrt (x : ℝ) * Real.log (x : ℝ) := by nlinarith
      have hSL2 : Real.log (x : ℝ) ≤ Real.sqrt (x : ℝ) * Real.log (x : ℝ) := by nlinarith
      have herr : C * (Real.sqrt (x : ℝ) * Real.log ((q : ℝ) * (x : ℝ)) +
          Real.log (2 * (q : ℝ) * ((a.natAbs : ℝ) + 1))) ≤
          C * (2 + Real.log (2 * ((a.natAbs : ℝ) + 1))) *
            (3 * Real.sqrt (x : ℝ) * Real.log (x : ℝ)) := by
        have h1 : Real.sqrt (x : ℝ) * Real.log ((q : ℝ) * (x : ℝ)) ≤
            2 * (Real.sqrt (x : ℝ) * Real.log (x : ℝ)) := by nlinarith
        have h2 : Real.log (2 * ((a.natAbs : ℝ) + 1)) ≤
            Real.log (2 * ((a.natAbs : ℝ) + 1)) * (Real.sqrt (x : ℝ) * Real.log (x : ℝ)) := by
          nlinarith
        have hinner : Real.sqrt (x : ℝ) * Real.log ((q : ℝ) * (x : ℝ)) +
            Real.log (2 * (q : ℝ) * ((a.natAbs : ℝ) + 1)) ≤
            (2 + Real.log (2 * ((a.natAbs : ℝ) + 1))) *
              (3 * Real.sqrt (x : ℝ) * Real.log (x : ℝ)) := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left hinner hC]
      linarith
    have hsum_le : (∑ q ∈ (Finset.Ioc m₁ m₂).filter Nat.Prime, (splitCount a q x : ℝ)) ≤
        (primeCountLt x : ℝ) / c * (1 / ((m₁ : ℝ) - 1)) +
        (((Finset.Ioc m₁ m₂).filter Nat.Prime).card : ℝ) *
          (C * (2 + Real.log (2 * ((a.natAbs : ℝ) + 1))) *
            (3 * Real.sqrt (x : ℝ) * Real.log (x : ℝ))) := by
      have h1 := Finset.sum_le_sum hsplit_le
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h1
      have h2 : (∑ q ∈ (Finset.Ioc m₁ m₂).filter Nat.Prime,
          (primeCountLt x : ℝ) / (c * (q : ℝ) * ((q : ℝ) - 1))) =
          (primeCountLt x : ℝ) / c *
            ∑ q ∈ (Finset.Ioc m₁ m₂).filter Nat.Prime, (1 : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        field_simp
      rw [h2] at h1
      have h3 := sum_inv_mul_pred_tail_le (m₁ := m₁) (m₂ := m₂) (by omega)
      nlinarith [mul_le_mul_of_nonneg_left h3 (show 0 ≤ (primeCountLt x : ℝ) / c by positivity)]
    have hm₁_sub : Real.log (x : ℝ) / 12 ≤ (m₁ : ℝ) - 1 := by
      have hfl : Real.log (x : ℝ) / 6 - 1 < (m₁ : ℝ) := Nat.sub_one_lt_floor _
      linarith
    have hpart1 : (1 / c) * (1 / ((m₁ : ℝ) - 1)) ≤ (12 / c) / Real.log (x : ℝ) := by
      have h1 : 1 / ((m₁ : ℝ) - 1) ≤ 1 / (Real.log (x : ℝ) / 12) :=
        one_div_le_one_div_of_le (by positivity) hm₁_sub
      rw [one_div_div] at h1
      calc (1 / c) * (1 / ((m₁ : ℝ) - 1)) ≤ (1 / c) * (12 / Real.log (x : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (12 / c) / Real.log (x : ℝ) := by ring
    have hcard_m₂ : (((Finset.Ioc m₁ m₂).filter Nat.Prime).card : ℝ) ≤
        5 * (m₂ : ℝ) / Real.log (m₂ : ℝ) := by
      have hsub : (Finset.Ioc m₁ m₂).filter Nat.Prime ⊆ (Finset.Icc 1 m₂).filter Nat.Prime := by
        intro q hq
        simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hq ⊢
        exact ⟨⟨by omega, hq.1.2⟩, hq.2⟩
      exact (show _ ≤ (((Finset.Icc 1 m₂).filter Nat.Prime).card : ℝ) by
        exact_mod_cast Finset.card_le_card hsub).trans (card_primes_Icc_le (by omega))
    have hm₂_le : (m₂ : ℝ) ≤ ξ₂ := Nat.floor_le (by positivity)
    have hlog_m₂ : Real.log (x : ℝ) / 5 ≤ Real.log (m₂ : ℝ) := by
      have h1 : Real.log (x : ℝ) / 4 < Real.log ξ₂ := by
        linarith [(lt_div_iff₀ hlog_pos).mp hxi2_rat_gt]
      have h2 : ξ₂ / 2 ≤ (m₂ : ℝ) := by
        have := Nat.sub_one_lt_floor ξ₂; linarith
      have h3 : Real.log ξ₂ - Real.log 2 ≤ Real.log (m₂ : ℝ) := by
        rw [← Real.log_div (by linarith) (by norm_num)]
        exact Real.log_le_log (by linarith) h2
      have hlog2 := Real.log_two_lt_d9
      linarith
    have hcard_ξ₂ : (((Finset.Ioc m₁ m₂).filter Nat.Prime).card : ℝ) ≤
        25 * Real.sqrt (x : ℝ) / (Real.log (x : ℝ)) ^ 3 := by
      have hnum5 : 5 * (m₂ : ℝ) ≤ 5 * ξ₂ := mul_le_mul_of_nonneg_left hm₂_le (by norm_num)
      calc (((Finset.Ioc m₁ m₂).filter Nat.Prime).card : ℝ)
          ≤ 5 * (m₂ : ℝ) / Real.log (m₂ : ℝ) := hcard_m₂
        _ ≤ 5 * ξ₂ / (Real.log (x : ℝ) / 5) :=
            div_le_div₀ (by positivity) hnum5 (by positivity) hlog_m₂
        _ = 25 * Real.sqrt (x : ℝ) / (Real.log (x : ℝ)) ^ 3 := by
            simp only [ξ₂]; field_simp; ring
    have hE2_num : (((Finset.Ioc m₁ m₂).filter Nat.Prime).card : ℝ) *
        (C * (2 + Real.log (2 * ((a.natAbs : ℝ) + 1))) *
          (3 * Real.sqrt (x : ℝ) * Real.log (x : ℝ))) ≤
        75 * C * (2 + Real.log (2 * ((a.natAbs : ℝ) + 1))) *
          ((x : ℝ) / (Real.log (x : ℝ)) ^ 2) := by
      have hsqx : Real.sqrt (x : ℝ) * Real.sqrt (x : ℝ) = (x : ℝ) := Real.mul_self_sqrt hxpos.le
      calc _ ≤ (25 * Real.sqrt (x : ℝ) / (Real.log (x : ℝ)) ^ 3) *
              (C * (2 + Real.log (2 * ((a.natAbs : ℝ) + 1))) *
                (3 * Real.sqrt (x : ℝ) * Real.log (x : ℝ))) :=
            mul_le_mul_of_nonneg_right hcard_ξ₂ (by positivity)
        _ = 75 * C * (2 + Real.log (2 * ((a.natAbs : ℝ) + 1))) *
              ((Real.sqrt (x : ℝ) * Real.sqrt (x : ℝ)) / (Real.log (x : ℝ)) ^ 2) := by
            generalize (2 + Real.log (2 * ((a.natAbs : ℝ) + 1))) = Alog
            field_simp; ring
        _ = _ := by rw [hsqx]
    have hpart2 : ((((Finset.Ioc m₁ m₂).filter Nat.Prime).card : ℝ) *
        (C * (2 + Real.log (2 * ((a.natAbs : ℝ) + 1))) *
          (3 * Real.sqrt (x : ℝ) * Real.log (x : ℝ)))) / (primeCountLt x : ℝ) ≤
        300 * C * (2 + Real.log (2 * ((a.natAbs : ℝ) + 1))) / Real.log (x : ℝ) := by
      calc _ ≤ (75 * C * (2 + Real.log (2 * ((a.natAbs : ℝ) + 1))) *
              ((x : ℝ) / (Real.log (x : ℝ)) ^ 2)) /
              ((1 / 4 : ℝ) * (x : ℝ) / Real.log (x : ℝ)) :=
            div_le_div₀ (by positivity) hE2_num (by positivity) hpi
        _ = 300 * C * (2 + Real.log (2 * ((a.natAbs : ℝ) + 1))) / Real.log (x : ℝ) := by
            generalize (2 + Real.log (2 * ((a.natAbs : ℝ) + 1))) = Alog
            field_simp; ring
    have hdiv_sum : (∑ q ∈ (Finset.Ioc m₁ m₂).filter Nat.Prime, (splitCount a q x : ℝ)) /
        (primeCountLt x : ℝ) ≤
        (1 / c) * (1 / ((m₁ : ℝ) - 1)) +
        ((((Finset.Ioc m₁ m₂).filter Nat.Prime).card : ℝ) *
          (C * (2 + Real.log (2 * ((a.natAbs : ℝ) + 1))) *
            (3 * Real.sqrt (x : ℝ) * Real.log (x : ℝ)))) / (primeCountLt x : ℝ) := by
      rw [div_le_iff₀ hpi_pos, add_mul, div_mul_cancel₀ _ hpi_pos.ne']
      have hmul : (1 / c) * (1 / ((m₁ : ℝ) - 1)) * (primeCountLt x : ℝ) =
          (primeCountLt x : ℝ) / c * (1 / ((m₁ : ℝ) - 1)) := by ring
      rw [hmul]
      exact hsum_le
    calc (∑ q ∈ (Finset.Ioc m₁ m₂).filter Nat.Prime, (splitCount a q x : ℝ)) / (primeCountLt x : ℝ)
        ≤ (1 / c) * (1 / ((m₁ : ℝ) - 1)) +
          ((((Finset.Ioc m₁ m₂).filter Nat.Prime).card : ℝ) *
            (C * (2 + Real.log (2 * ((a.natAbs : ℝ) + 1))) *
              (3 * Real.sqrt (x : ℝ) * Real.log (x : ℝ)))) / (primeCountLt x : ℝ) := hdiv_sum
      _ ≤ (12 / c) / Real.log (x : ℝ) +
          300 * C * (2 + Real.log (2 * ((a.natAbs : ℝ) + 1))) / Real.log (x : ℝ) :=
          add_le_add hpart1 hpart2
      _ = K₂ / Real.log (x : ℝ) := by simp only [K₂]; ring

private lemma range4_err_tendsto_zero {a : ℤ} (ha : 2 ≤ a.natAbs) :
    Tendsto (fun x : ℕ =>
      ((largeRangeSet a x (Real.sqrt (x : ℝ) * Real.log (x : ℝ))).card : ℝ) /
        (primeCountLt x : ℝ))
      atTop (𝓝 0) := by
  have hlog_inf : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinv_log : Tendsto (fun x : ℕ => (1 : ℝ) / Real.log (x : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog_inf
  set K₄ : ℝ := 8 * ((Nat.log 2 a.natAbs : ℝ) + 1)
  have hdom : Tendsto (fun x : ℕ => K₄ / Real.log (x : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hinv_log.const_mul K₄
  refine squeeze_zero' ?_ ?_ hdom
  · filter_upwards [eventually_ge_atTop 2] with x _
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · filter_upwards [eventually_ge_atTop 1000, primeCountLt_ge_chebyshev,
      (tendsto_log_pow_div_rpow 1 (by norm_num : (0 : ℝ) < 1 / 2)).eventually
        (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))]
      with x hx hpi hratio
    have hxR : (1000 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    have hxpos : (0 : ℝ) < (x : ℝ) := by linarith
    have hlog_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by linarith)
    set ξ₃ := Real.sqrt (x : ℝ) * Real.log (x : ℝ)
    have hξ₃_pos : 0 < ξ₃ := by positivity
    have hcard : ((largeRangeSet a x ξ₃).card : ℝ) ≤
        (⌊(x : ℝ) / ξ₃⌋₊ : ℝ) * ((⌊(x : ℝ) / ξ₃⌋₊ : ℝ) + 1) * ((Nat.log 2 a.natAbs : ℝ) + 1) := by
      have hN := card_largeRangeSet_le ha x hξ₃_pos
      exact_mod_cast hN
    have hM_le : (⌊(x : ℝ) / ξ₃⌋₊ : ℝ) ≤ Real.sqrt (x : ℝ) / Real.log (x : ℝ) := by
      calc (⌊(x : ℝ) / ξ₃⌋₊ : ℝ) ≤ (x : ℝ) / ξ₃ := Nat.floor_le (by positivity)
        _ = Real.sqrt (x : ℝ) / Real.log (x : ℝ) := by
            simp only [ξ₃]
            have hsq : Real.sqrt (x : ℝ) * Real.sqrt (x : ℝ) = (x : ℝ) :=
              Real.mul_self_sqrt hxpos.le
            field_simp
            linarith
    have hratio1 : Real.log (x : ℝ) ≤ Real.sqrt (x : ℝ) := by
      have h1 : Real.log (x : ℝ) / (x : ℝ) ^ (1 / 2 : ℝ) < 1 := by simpa [pow_one] using hratio
      rw [← Real.sqrt_eq_rpow, div_lt_one (Real.sqrt_pos.mpr hxpos)] at h1
      exact h1.le
    have hM1 : (1 : ℝ) ≤ Real.sqrt (x : ℝ) / Real.log (x : ℝ) :=
      (one_le_div hlog_pos).mpr hratio1
    have hnum : ((largeRangeSet a x ξ₃).card : ℝ) ≤
        2 * ((Nat.log 2 a.natAbs : ℝ) + 1) * ((x : ℝ) / (Real.log (x : ℝ)) ^ 2) := by
      have hsq : Real.sqrt (x : ℝ) * Real.sqrt (x : ℝ) = (x : ℝ) := Real.mul_self_sqrt hxpos.le
      have hprod : (⌊(x : ℝ) / ξ₃⌋₊ : ℝ) * ((⌊(x : ℝ) / ξ₃⌋₊ : ℝ) + 1) ≤
          2 * ((x : ℝ) / (Real.log (x : ℝ)) ^ 2) := by
        have h1 : (⌊(x : ℝ) / ξ₃⌋₊ : ℝ) * ((⌊(x : ℝ) / ξ₃⌋₊ : ℝ) + 1) ≤
            (Real.sqrt (x : ℝ) / Real.log (x : ℝ)) *
              (2 * (Real.sqrt (x : ℝ) / Real.log (x : ℝ))) := by
          gcongr
          linarith
        calc _ ≤ (Real.sqrt (x : ℝ) / Real.log (x : ℝ)) *
                (2 * (Real.sqrt (x : ℝ) / Real.log (x : ℝ))) := h1
          _ = 2 * ((Real.sqrt (x : ℝ) * Real.sqrt (x : ℝ)) / (Real.log (x : ℝ)) ^ 2) := by ring
          _ = 2 * ((x : ℝ) / (Real.log (x : ℝ)) ^ 2) := by rw [hsq]
      have hprod' := mul_le_mul_of_nonneg_right hprod
        (show 0 ≤ (Nat.log 2 a.natAbs : ℝ) + 1 by positivity)
      nlinarith
    calc ((largeRangeSet a x ξ₃).card : ℝ) / (primeCountLt x : ℝ)
        ≤ (2 * ((Nat.log 2 a.natAbs : ℝ) + 1) * ((x : ℝ) / (Real.log (x : ℝ)) ^ 2)) /
            ((1 / 4 : ℝ) * (x : ℝ) / Real.log (x : ℝ)) :=
          div_le_div₀ (by positivity) hnum (by positivity) hpi
      _ = K₄ / Real.log (x : ℝ) := by simp only [K₄]; field_simp; ring

/-- **Master H7 theorem**: Hooley's density convergence from H4, H5, and H1's degree lower bound. -/
theorem tendsto_primRootCount_div_primeCountLt {a : ℤ} (ha : 2 ≤ a.natAbs)
    {c : ℝ} (hc : 0 < c)
    (hdeg : ∀ k : ℕ, Squarefree k → c * (k : ℝ) * (Nat.totient k : ℝ) ≤ (kummerDeg a k : ℝ))
    (hH4 : HooleySplittingBound a)
    (hH5 : Tendsto (fun x : ℕ =>
      (∑ q ∈ (Finset.Ioc ⌊Real.sqrt (x : ℝ) / (Real.log (x : ℝ)) ^ 2⌋₊
        ⌊Real.sqrt (x : ℝ) * Real.log (x : ℝ)⌋₊).filter Nat.Prime,
        (splitCount a q x : ℝ)) / (primeCountLt x : ℝ))
      atTop (𝓝 0)) :
    Tendsto (fun x : ℕ => (primRootCount a x : ℝ) / (primeCountLt x : ℝ))
      atTop (𝓝 (hooleyDensity a)) := by
  rcases hH4 with ⟨C, hC, hbound⟩
  have hmain := tendsto_mainTerm_primorial hc hdeg tendsto_log_div_six_atTop
  have hE1 := range1_err_tendsto_zero (a := a) hC
  have hE2 := range2_err_tendsto_zero hc hdeg ⟨C, hC, hbound⟩
  have hE4 := range4_err_tendsto_zero ha
  have hconst : Tendsto (fun x : ℕ => (a.natAbs.primeFactors.card : ℝ) / (primeCountLt x : ℝ))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_primeCountLt_atTop
  have hlower : Tendsto (fun x : ℕ =>
      (∑ k ∈ (primorial ⌊Real.log (x : ℝ) / 6⌋₊).divisors,
        (ArithmeticFunction.moebius k : ℝ) / (kummerDeg a k : ℝ)) -
      (∑ k ∈ (primorial ⌊Real.log (x : ℝ) / 6⌋₊).divisors,
        C * (Real.sqrt (x : ℝ) * Real.log ((k : ℝ) * (x : ℝ)) +
          Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1)))) / (primeCountLt x : ℝ) -
      (∑ q ∈ (Finset.Ioc ⌊Real.log (x : ℝ) / 6⌋₊
        ⌊Real.sqrt (x : ℝ) / (Real.log (x : ℝ)) ^ 2⌋₊).filter Nat.Prime,
        (splitCount a q x : ℝ)) / (primeCountLt x : ℝ) -
      (∑ q ∈ (Finset.Ioc ⌊Real.sqrt (x : ℝ) / (Real.log (x : ℝ)) ^ 2⌋₊
        ⌊Real.sqrt (x : ℝ) * Real.log (x : ℝ)⌋₊).filter Nat.Prime,
        (splitCount a q x : ℝ)) / (primeCountLt x : ℝ) -
      ((largeRangeSet a x (Real.sqrt (x : ℝ) * Real.log (x : ℝ))).card : ℝ) /
        (primeCountLt x : ℝ))
      atTop (𝓝 (hooleyDensity a)) := by
    simpa using (((hmain.sub hE1).sub hE2).sub hH5).sub hE4
  have hupper : Tendsto (fun x : ℕ =>
      (∑ k ∈ (primorial ⌊Real.log (x : ℝ) / 6⌋₊).divisors,
        (ArithmeticFunction.moebius k : ℝ) / (kummerDeg a k : ℝ)) +
      (∑ k ∈ (primorial ⌊Real.log (x : ℝ) / 6⌋₊).divisors,
        C * (Real.sqrt (x : ℝ) * Real.log ((k : ℝ) * (x : ℝ)) +
          Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1)))) / (primeCountLt x : ℝ) +
      (a.natAbs.primeFactors.card : ℝ) / (primeCountLt x : ℝ))
      atTop (𝓝 (hooleyDensity a)) := by
    simpa using (hmain.add hE1).add hconst
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop 100, primeCountLt_ge_chebyshev] with x hx hpi
    have hxR : (100 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    have hlog_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by linarith)
    have hpi_pos : 0 < (primeCountLt x : ℝ) := lt_of_lt_of_le (by positivity) hpi
    set m₁ := ⌊Real.log (x : ℝ) / 6⌋₊
    set m₂ := ⌊Real.sqrt (x : ℝ) / (Real.log (x : ℝ)) ^ 2⌋₊
    set ξ₃ := Real.sqrt (x : ℝ) * Real.log (x : ℝ)
    set m₃ := ⌊ξ₃⌋₊
    have hξ₃_nn : 0 ≤ ξ₃ := by positivity
    have hbox := siftedCount_le_primRootCount_add_three_ranges a x m₁ m₂ m₃
      ⟨Nat.floor_le hξ₃_nn, Nat.lt_floor_add_one ξ₃⟩
    have hboxR : (siftedCount a (primorial m₁) x : ℝ) ≤
        (primRootCount a x : ℝ) +
          (∑ q ∈ (Finset.Ioc m₁ m₂).filter Nat.Prime, (splitCount a q x : ℝ)) +
          (∑ q ∈ (Finset.Ioc m₂ m₃).filter Nat.Prime, (splitCount a q x : ℝ)) +
          ((largeRangeSet a x ξ₃).card : ℝ) := by
      exact_mod_cast hbox
    have hsift := siftedCount_eq_sum_moebius_splitCount a (squarefree_primorial m₁) x
    have hdiff : |(siftedCount a (primorial m₁) x : ℝ) -
        (primeCountLt x : ℝ) * ∑ k ∈ (primorial m₁).divisors,
          (ArithmeticFunction.moebius k : ℝ) / (kummerDeg a k : ℝ)| ≤
        ∑ k ∈ (primorial m₁).divisors,
          C * (Real.sqrt (x : ℝ) * Real.log ((k : ℝ) * (x : ℝ)) +
            Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1))) := by
      rw [hsift, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
      have hksq : Squarefree k :=
        (squarefree_primorial m₁).squarefree_of_dvd (Nat.dvd_of_mem_divisors hk)
      have hfactor : (ArithmeticFunction.moebius k : ℝ) * (splitCount a k x : ℝ) -
          (primeCountLt x : ℝ) * ((ArithmeticFunction.moebius k : ℝ) / (kummerDeg a k : ℝ)) =
          (ArithmeticFunction.moebius k : ℝ) *
            ((splitCount a k x : ℝ) - (primeCountLt x : ℝ) / (kummerDeg a k : ℝ)) := by ring
      rw [hfactor, abs_mul]
      have hmu : |(ArithmeticFunction.moebius k : ℝ)| ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := k)
      calc |(ArithmeticFunction.moebius k : ℝ)| *
              |(splitCount a k x : ℝ) - (primeCountLt x : ℝ) / (kummerDeg a k : ℝ)|
          ≤ 1 * |(splitCount a k x : ℝ) - (primeCountLt x : ℝ) / (kummerDeg a k : ℝ)| :=
            mul_le_mul_of_nonneg_right hmu (abs_nonneg _)
        _ ≤ C * (Real.sqrt (x : ℝ) * Real.log ((k : ℝ) * (x : ℝ)) +
              Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1))) := by
            rw [one_mul]; exact hbound k hksq x (by omega)
    have hsift_ge := (abs_sub_le_iff.mp hdiff).2
    have hdiv : (∑ k ∈ (primorial m₁).divisors,
          (ArithmeticFunction.moebius k : ℝ) / (kummerDeg a k : ℝ)) -
        (∑ k ∈ (primorial m₁).divisors,
          C * (Real.sqrt (x : ℝ) * Real.log ((k : ℝ) * (x : ℝ)) +
            Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1)))) / (primeCountLt x : ℝ) ≤
        (siftedCount a (primorial m₁) x : ℝ) / (primeCountLt x : ℝ) := by
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hpi_pos]
      linarith
    have hbox_div : (siftedCount a (primorial m₁) x : ℝ) / (primeCountLt x : ℝ) ≤
        (primRootCount a x : ℝ) / (primeCountLt x : ℝ) +
          (∑ q ∈ (Finset.Ioc m₁ m₂).filter Nat.Prime, (splitCount a q x : ℝ)) /
            (primeCountLt x : ℝ) +
          (∑ q ∈ (Finset.Ioc m₂ m₃).filter Nat.Prime, (splitCount a q x : ℝ)) /
            (primeCountLt x : ℝ) +
          ((largeRangeSet a x ξ₃).card : ℝ) / (primeCountLt x : ℝ) := by
      rw [← add_div, ← add_div, ← add_div]
      exact div_le_div_of_nonneg_right hboxR hpi_pos.le
    linarith
  · filter_upwards [eventually_ge_atTop 100, primeCountLt_ge_chebyshev] with x hx hpi
    have hxR : (100 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    have hlog_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by linarith)
    have hpi_pos : 0 < (primeCountLt x : ℝ) := lt_of_lt_of_le (by positivity) hpi
    set m₁ := ⌊Real.log (x : ℝ) / 6⌋₊
    have hup : (primRootCount a x : ℝ) ≤
        (siftedCount a (primorial m₁) x : ℝ) + (a.natAbs.primeFactors.card : ℝ) := by
      exact_mod_cast primRootCount_le_siftedCount_add a (primorial m₁) x
    have hsift := siftedCount_eq_sum_moebius_splitCount a (squarefree_primorial m₁) x
    have hdiff : |(siftedCount a (primorial m₁) x : ℝ) -
        (primeCountLt x : ℝ) * ∑ k ∈ (primorial m₁).divisors,
          (ArithmeticFunction.moebius k : ℝ) / (kummerDeg a k : ℝ)| ≤
        ∑ k ∈ (primorial m₁).divisors,
          C * (Real.sqrt (x : ℝ) * Real.log ((k : ℝ) * (x : ℝ)) +
            Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1))) := by
      rw [hsift, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
      have hksq : Squarefree k :=
        (squarefree_primorial m₁).squarefree_of_dvd (Nat.dvd_of_mem_divisors hk)
      have hfactor : (ArithmeticFunction.moebius k : ℝ) * (splitCount a k x : ℝ) -
          (primeCountLt x : ℝ) * ((ArithmeticFunction.moebius k : ℝ) / (kummerDeg a k : ℝ)) =
          (ArithmeticFunction.moebius k : ℝ) *
            ((splitCount a k x : ℝ) - (primeCountLt x : ℝ) / (kummerDeg a k : ℝ)) := by ring
      rw [hfactor, abs_mul]
      have hmu : |(ArithmeticFunction.moebius k : ℝ)| ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := k)
      calc |(ArithmeticFunction.moebius k : ℝ)| *
              |(splitCount a k x : ℝ) - (primeCountLt x : ℝ) / (kummerDeg a k : ℝ)|
          ≤ 1 * |(splitCount a k x : ℝ) - (primeCountLt x : ℝ) / (kummerDeg a k : ℝ)| :=
            mul_le_mul_of_nonneg_right hmu (abs_nonneg _)
        _ ≤ C * (Real.sqrt (x : ℝ) * Real.log ((k : ℝ) * (x : ℝ)) +
              Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1))) := by
            rw [one_mul]; exact hbound k hksq x (by omega)
    have hsift_le := (abs_sub_le_iff.mp hdiff).1
    rw [div_le_iff₀ hpi_pos, add_mul, add_mul, div_mul_cancel₀ _ hpi_pos.ne',
      div_mul_cancel₀ _ hpi_pos.ne']
    linarith

/-- **Target 3 (Erdős 985 `a = 2`)**: positive prime density implies `(S a).Infinite`. -/
theorem infinite_S_of_pos_density {a : ℤ} {L : ℝ} (hL : 0 < L)
    (hdens : Tendsto (fun x : ℕ => (primRootCount a x : ℝ) / (primeCountLt x : ℝ)) atTop (𝓝 L)) :
    (S a).Infinite := by
  intro hfin
  have hzero :
      Tendsto (fun x : ℕ => (primRootCount a x : ℝ) / (primeCountLt x : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero (fun x => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (fun x => ?_) (tendsto_const_nhds.div_atTop tendsto_primeCountLt_atTop :
        Tendsto (fun x : ℕ => (hfin.toFinset.card : ℝ) / (primeCountLt x : ℝ)) atTop (𝓝 0))
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact_mod_cast Finset.card_le_card (s := (Finset.range x).filter fun p : ℕ => p ∈ S a)
      (t := hfin.toFinset) fun p hp => hfin.mem_toFinset.mpr (Finset.mem_filter.mp hp).2
  have hEq : L = 0 := tendsto_nhds_unique hdens hzero
  linarith

end ArtinLayerA
