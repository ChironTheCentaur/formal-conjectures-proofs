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

set_option autoImplicit false

@[expose] public section

open Finset

namespace Erdos930

/--
$n$ is a perfect power if there exist natural numbers $m$ and $l$
such that $1 < l$ and $m^l = n$.
-/
def IsPower (n : ℕ) : Prop :=
  ∃ m l, 1 < l ∧ m^l = n

/--
Returns the least prime satisfying $k \le p$
-/
def nextPrime (k : ℕ) : ℕ :=
  Nat.find (Nat.exists_infinite_primes k)

/-!
## Section 1: Elementary Stirling, Chebyshev (1852) Bounds, and Primes in `(n, 4n/3]`
-/

private noncomputable def logFact (x : ℝ) : ℝ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, Real.log (n : ℝ)

private lemma logFact_eq_log_factorial (n : ℕ) :
    logFact (n : ℝ) = Real.log (n.factorial : ℝ) := by
  unfold logFact
  rw [Nat.floor_natCast]
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (by positivity) (by positivity), add_comm]

private lemma logFact_eq_floor (x : ℝ) : logFact x = logFact (⌊x⌋₊ : ℝ) := by
  simp [logFact]

private lemma logFact_nat_lower (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * Real.log n - n + 1 ≤ logFact (n : ℝ) := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm
    · simp [logFact]
    · have hm1 : 1 ≤ m := hm
      have ih' := ih hm1
      unfold logFact at ih' ⊢
      rw [Nat.floor_natCast] at ih' ⊢
      rw [Finset.sum_Icc_succ_top (by omega)]
      have hpos : (0 : ℝ) < (m : ℝ) := by positivity
      have hpos1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hlog : Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) ≤ 1 / (m : ℝ) := by
        rw [← Real.log_div hpos1.ne' hpos.ne']
        have h1 := Real.log_le_sub_one_of_pos (div_pos hpos1 hpos)
        have h2 : ((m + 1 : ℕ) : ℝ) / (m : ℝ) - 1 = 1 / (m : ℝ) := by
          push_cast; field_simp; ring
        linarith
      have hmul : (m : ℝ) * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hlog hpos.le
        rwa [mul_one_div_cancel hpos.ne'] at this
      push_cast at hmul ⊢
      linarith

private lemma logFact_nat_upper (n : ℕ) (hn : 1 ≤ n) :
    logFact (n : ℝ) ≤ (n : ℝ) * Real.log n - n + Real.log n + 1 := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm
    · simp [logFact]
    · have hm1 : 1 ≤ m := hm
      have ih' := ih hm1
      unfold logFact at ih' ⊢
      rw [Nat.floor_natCast] at ih' ⊢
      rw [Finset.sum_Icc_succ_top (by omega)]
      have hpos : (0 : ℝ) < (m : ℝ) := by positivity
      have hpos1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hlog : Real.log (m : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) ≤ -1 / ((m + 1 : ℕ) : ℝ) := by
        rw [← Real.log_div hpos.ne' hpos1.ne']
        have h1 := Real.log_le_sub_one_of_pos (div_pos hpos hpos1)
        have h2 : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -1 / ((m + 1 : ℕ) : ℝ) := by
          push_cast; field_simp; ring
        linarith
      have hmul : ((m + 1 : ℕ) : ℝ) * (Real.log (m : ℝ) - Real.log ((m + 1 : ℕ) : ℝ)) ≤ -1 := by
        have := mul_le_mul_of_nonneg_left hlog hpos1.le
        have hsimp : ((m + 1 : ℕ) : ℝ) * (-1 / ((m + 1 : ℕ) : ℝ)) = -1 := by
          field_simp
        linarith
      push_cast at hmul ⊢
      linarith

private lemma logFact_real_lower {x : ℝ} (hx : 1 ≤ x) :
    x * Real.log x - x - Real.log x + 1 ≤ logFact x := by
  rw [logFact_eq_floor]
  set n : ℕ := ⌊x⌋₊
  have hn1 : 1 ≤ n := Nat.le_floor (by norm_num; linarith)
  have hle : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hlt : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  have h1 := logFact_nat_lower n hn1
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hxpos : (0 : ℝ) < x := by linarith
  have hlog : Real.log x - Real.log (n : ℝ) ≤ (x - (n : ℝ)) / (n : ℝ) := by
    rw [← Real.log_div hxpos.ne' hnpos.ne']
    have h2 := Real.log_le_sub_one_of_pos (div_pos hxpos hnpos)
    have h3 : x / (n : ℝ) - 1 = (x - (n : ℝ)) / (n : ℝ) := by field_simp
    linarith
  have hmul : (n : ℝ) * (Real.log x - Real.log (n : ℝ)) ≤ x - (n : ℝ) := by
    have := mul_le_mul_of_nonneg_left hlog hnpos.le
    rwa [mul_div_cancel₀ _ hnpos.ne'] at this
  have hlogx_nonneg : 0 ≤ Real.log x := Real.log_nonneg hx
  have h2 : (x - 1 - (n : ℝ)) * Real.log x ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) hlogx_nonneg
  nlinarith only [h1, hmul, h2]

private lemma logFact_real_upper {x : ℝ} (hx : 1 ≤ x) :
    logFact x ≤ x * Real.log x - x + Real.log x + 1 := by
  rw [logFact_eq_floor]
  set n : ℕ := ⌊x⌋₊
  have hn1 : 1 ≤ n := Nat.le_floor (by norm_num; linarith)
  have hle : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
  have h1 := logFact_nat_upper n hn1
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hxpos : (0 : ℝ) < x := by linarith
  have hlog_mono : Real.log (n : ℝ) ≤ Real.log x := Real.log_le_log hnpos hle
  have hlog_step : Real.log (n : ℝ) - Real.log x ≤ ((n : ℝ) - x) / x := by
    rw [← Real.log_div hnpos.ne' hxpos.ne']
    have h2 := Real.log_le_sub_one_of_pos (div_pos hnpos hxpos)
    have h3 : (n : ℝ) / x - 1 = ((n : ℝ) - x) / x := by field_simp
    linarith
  have hmul : x * (Real.log (n : ℝ) - Real.log x) ≤ (n : ℝ) - x := by
    have := mul_le_mul_of_nonneg_left hlog_step hxpos.le
    rwa [mul_div_cancel₀ _ hxpos.ne'] at this
  have hlogn_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  have h2 : ((n : ℝ) - x) * Real.log (n : ℝ) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) hlogn_nonneg
  nlinarith only [h1, hlog_mono, hmul, h2]

private lemma logFact_eq_sum_psi (x : ℝ) (hx : 0 ≤ x) :
    logFact x = ∑ d ∈ Icc 1 ⌊x⌋₊, Chebyshev.psi (x / (d : ℝ)) := by
  unfold logFact
  have h1 : ∀ n ∈ Icc 1 ⌊x⌋₊,
      Real.log (n : ℝ) = ∑ k ∈ n.divisors, ArithmeticFunction.vonMangoldt k := by
    intro n _
    exact (ArithmeticFunction.vonMangoldt_sum (n := n)).symm
  rw [Finset.sum_congr rfl h1]
  have h2 : ∀ d ∈ Icc 1 ⌊x⌋₊,
      Chebyshev.psi (x / (d : ℝ)) =
        ∑ k ∈ Icc 1 ⌊x / (d : ℝ)⌋₊, ArithmeticFunction.vonMangoldt k := by
    intro d _
    rw [Chebyshev.psi_eq_sum_Icc]
    have hsplit : Icc 0 ⌊x / (d : ℝ)⌋₊ = insert 0 (Icc 1 ⌊x / (d : ℝ)⌋₊) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]
  rw [Finset.sum_congr rfl h2]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ => (⟨p.1 / p.2, p.2⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
  · intro ⟨n, k⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
    rcases hp with ⟨⟨hn1, hnx⟩, ⟨hkdvd, hn0⟩⟩
    have hkpos : 0 < k := Nat.pos_of_dvd_of_pos hkdvd (by omega)
    have hdpos : 1 ≤ n / k := Nat.div_pos (Nat.le_of_dvd (by omega) hkdvd) hkpos
    have hdle : n / k ≤ ⌊x⌋₊ := le_trans (Nat.div_le_self n k) hnx
    have hmul : (n / k) * k = n := Nat.div_mul_cancel hkdvd
    have hkx : (k : ℝ) ≤ x / ((n / k : ℕ) : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      have hcast : ((k : ℝ) * ((n / k : ℕ) : ℝ)) = (n : ℝ) := by
        exact_mod_cast (mul_comm k (n / k) ▸ hmul)
      rw [hcast]
      exact le_trans (by exact_mod_cast hnx) (Nat.floor_le hx)
    exact ⟨⟨hdpos, hdle⟩, ⟨hkpos, Nat.le_floor hkx⟩⟩
  · intro ⟨n1, k1⟩ hp1 ⟨n2, k2⟩ hp2 heq
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp1 hp2
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    rcases heq with ⟨hdiv, rfl⟩
    have hn1 : n1 = (n1 / k1) * k1 := (Nat.div_mul_cancel hp1.2.1).symm
    have hn2 : n2 = (n2 / k1) * k1 := (Nat.div_mul_cancel hp2.2.1).symm
    have : n1 = n2 := by rw [hn1, hn2, hdiv]
    subst this; rfl
  · intro ⟨d, k⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
    rcases hp with ⟨⟨hd1, hdx⟩, ⟨hk1, hkd⟩⟩
    refine ⟨⟨d * k, k⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
      have hdk_pos : 1 ≤ d * k := Nat.mul_pos (by omega) (by omega)
      have hdk_le : d * k ≤ ⌊x⌋₊ := by
        refine Nat.le_floor ?_
        have hkx : (k : ℝ) ≤ x / (d : ℝ) :=
          le_trans (by exact_mod_cast hkd) (Nat.floor_le (by positivity))
        have hdpos : (0 : ℝ) < (d : ℝ) := by positivity
        have := (le_div_iff₀ hdpos).mp hkx
        push_cast; linarith
      exact ⟨⟨hdk_pos, hdk_le⟩, ⟨dvd_mul_left k d, by omega⟩⟩
    · simp [Nat.mul_div_cancel _ (by omega : 0 < k)]
  · intro ⟨n, k⟩ _; rfl

private def chebCoeff (n : ℕ) : ℤ :=
  1 - (if 2 ∣ n then 1 else 0) - (if 3 ∣ n then 1 else 0) -
    (if 5 ∣ n then 1 else 0) + (if 30 ∣ n then 1 else 0)

private def chebPartSum (m : ℕ) : ℤ :=
  ∑ n ∈ Icc 1 m, chebCoeff n

private lemma chebCoeff_period (n : ℕ) : chebCoeff (n + 30) = chebCoeff n := by
  unfold chebCoeff
  have h2 : (2 ∣ n + 30) ↔ (2 ∣ n) := by omega
  have h3 : (3 ∣ n + 30) ↔ (3 ∣ n) := by omega
  have h5 : (5 ∣ n + 30) ↔ (5 ∣ n) := by omega
  have h30 : (30 ∣ n + 30) ↔ (30 ∣ n) := by omega
  simp only [h2, h3, h5, h30]

private lemma chebPartSum_30 : chebPartSum 30 = 0 := by decide

private lemma chebPartSum_add_30 (m : ℕ) : chebPartSum (m + 30) = chebPartSum m := by
  induction m with
  | zero => exact chebPartSum_30
  | succ k ih =>
    unfold chebPartSum at ih ⊢
    rw [show k + 1 + 30 = (k + 30) + 1 by omega]
    conv_lhs => rw [Finset.sum_Icc_succ_top (by omega)]
    conv_rhs => rw [Finset.sum_Icc_succ_top (by omega)]
    rw [ih, show k + 30 + 1 = (k + 1) + 30 by omega, chebCoeff_period]

private lemma chebPartSum_mod_30 (m : ℕ) : chebPartSum m = chebPartSum (m % 30) := by
  have hdiv : m = m % 30 + 30 * (m / 30) := (Nat.mod_add_div m 30).symm
  conv_lhs => rw [hdiv]
  generalize m / 30 = q
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, ← add_assoc, chebPartSum_add_30, ih]

private lemma chebPartSum_bounds (m : ℕ) :
    0 ≤ chebPartSum m ∧ chebPartSum m ≤ 1 := by
  rw [chebPartSum_mod_30]
  have hlt : m % 30 < 30 := Nat.mod_lt m (by omega)
  have h : ∀ r < 30, 0 ≤ chebPartSum r ∧ chebPartSum r ≤ 1 := by decide
  exact h (m % 30) hlt

private lemma chebPartSum_small :
    chebPartSum 1 = 1 ∧ chebPartSum 2 = 1 ∧ chebPartSum 3 = 1 ∧ chebPartSum 4 = 1 ∧
    chebPartSum 5 = 1 ∧ chebPartSum 7 = 1 ∧ chebPartSum 8 = 1 ∧ chebPartSum 9 = 1 := by
  decide

private noncomputable def chebU (x : ℝ) : ℝ :=
  logFact x - logFact (x / 2) - logFact (x / 3) - logFact (x / 5) + logFact (x / 30)

private lemma logFact_div_eq_sum_dvd (x : ℝ) (hx : 0 ≤ x) (c : ℕ) (hc : 1 ≤ c) :
    logFact (x / (c : ℝ)) =
      ∑ d ∈ Icc 1 ⌊x⌋₊, (if c ∣ d then Chebyshev.psi (x / (d : ℝ)) else 0) := by
  rw [logFact_eq_sum_psi (x / c) (by positivity)]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun m _ => c * m) ?_ ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_Icc, Finset.mem_filter] at hm ⊢
    refine ⟨⟨Nat.mul_pos (by omega) (by omega), ?_⟩, dvd_mul_right c m⟩
    refine Nat.le_floor ?_
    have hmx : (m : ℝ) ≤ x / (c : ℝ) :=
      le_trans (by exact_mod_cast hm.2) (Nat.floor_le (by positivity))
    have hcpos : (0 : ℝ) < (c : ℝ) := by positivity
    have := (le_div_iff₀ hcpos).mp hmx
    push_cast; linarith
  · intro m1 _ m2 _ heq
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < c) heq
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_Icc] at hd
    rcases hd with ⟨⟨hd1, hdx⟩, ⟨m, rfl⟩⟩
    refine ⟨m, ?_, rfl⟩
    simp only [Finset.mem_Icc]
    have hm1 : 1 ≤ m := by
      by_contra h0
      have : m = 0 := by omega
      subst this; omega
    have hmx : m ≤ ⌊x / (c : ℝ)⌋₊ := by
      refine Nat.le_floor ?_
      rw [le_div_iff₀ (by positivity)]
      have : ((c * m : ℕ) : ℝ) ≤ x := le_trans (by exact_mod_cast hdx) (Nat.floor_le hx)
      push_cast at this; linarith
    exact ⟨hm1, hmx⟩
  · intro m _
    push_cast
    rw [div_div]

private lemma chebU_eq_sum_telescoping (x : ℝ) (hx : 0 ≤ x) :
    chebU x =
      ∑ m ∈ Icc 1 ⌊x⌋₊, (chebPartSum m : ℝ) *
        (Chebyshev.psi (x / (m : ℝ)) - Chebyshev.psi (x / ((m + 1 : ℕ) : ℝ))) := by
  unfold chebU
  have h2 := logFact_div_eq_sum_dvd x hx 2 (by omega)
  have h3 := logFact_div_eq_sum_dvd x hx 3 (by omega)
  have h5 := logFact_div_eq_sum_dvd x hx 5 (by omega)
  have h30 := logFact_div_eq_sum_dvd x hx 30 (by omega)
  norm_num at h2 h3 h5 h30
  rw [logFact_eq_sum_psi x hx, h2, h3, h5, h30]
  have hcomb :
      (∑ d ∈ Icc 1 ⌊x⌋₊, Chebyshev.psi (x / (d : ℝ))) -
      (∑ d ∈ Icc 1 ⌊x⌋₊, if 2 ∣ d then Chebyshev.psi (x / (d : ℝ)) else 0) -
      (∑ d ∈ Icc 1 ⌊x⌋₊, if 3 ∣ d then Chebyshev.psi (x / (d : ℝ)) else 0) -
      (∑ d ∈ Icc 1 ⌊x⌋₊, if 5 ∣ d then Chebyshev.psi (x / (d : ℝ)) else 0) +
      (∑ d ∈ Icc 1 ⌊x⌋₊, if 30 ∣ d then Chebyshev.psi (x / (d : ℝ)) else 0) =
      ∑ d ∈ Icc 1 ⌊x⌋₊, (chebCoeff d : ℝ) * Chebyshev.psi (x / (d : ℝ)) := by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    unfold chebCoeff
    split_ifs <;> push_cast <;> ring
  rw [hcomb]
  have hpsi_top : Chebyshev.psi (x / ((⌊x⌋₊ + 1 : ℕ) : ℝ)) = 0 := by
    apply Chebyshev.psi_eq_zero_of_lt_two
    have hlt : x < ((⌊x⌋₊ + 1 : ℕ) : ℝ) := by
      push_cast; exact Nat.lt_floor_add_one x
    have hpos : (0 : ℝ) < ((⌊x⌋₊ + 1 : ℕ) : ℝ) := by positivity
    have : x / ((⌊x⌋₊ + 1 : ℕ) : ℝ) < 1 := (div_lt_one hpos).mpr hlt
    linarith
  set N := ⌊x⌋₊
  have htele : ∀ n : ℕ,
      ∑ d ∈ Icc 1 n, (chebCoeff d : ℝ) * Chebyshev.psi (x / (d : ℝ)) =
      (∑ m ∈ Icc 1 n, (chebPartSum m : ℝ) *
        (Chebyshev.psi (x / (m : ℝ)) - Chebyshev.psi (x / ((m + 1 : ℕ) : ℝ)))) +
      (chebPartSum n : ℝ) * Chebyshev.psi (x / ((n + 1 : ℕ) : ℝ)) := by
    intro n
    induction n with
    | zero => simp [chebPartSum]
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega), ih]
      have hps : (chebPartSum (k + 1) : ℝ) = (chebPartSum k : ℝ) + (chebCoeff (k + 1) : ℝ) := by
        unfold chebPartSum
        rw [Finset.sum_Icc_succ_top (by omega)]
        push_cast; ring
      rw [hps]; ring
  rw [htele N, hpsi_top, mul_zero, add_zero]

private lemma chebU_le_psi (x : ℝ) (hx : 0 ≤ x) : chebU x ≤ Chebyshev.psi x := by
  rw [chebU_eq_sum_telescoping x hx]
  have hle : ∑ m ∈ Icc 1 ⌊x⌋₊, (chebPartSum m : ℝ) *
        (Chebyshev.psi (x / (m : ℝ)) - Chebyshev.psi (x / ((m + 1 : ℕ) : ℝ))) ≤
      ∑ m ∈ Icc 1 ⌊x⌋₊,
        (Chebyshev.psi (x / (m : ℝ)) - Chebyshev.psi (x / ((m + 1 : ℕ) : ℝ))) := by
    refine Finset.sum_le_sum fun m hm => ?_
    have hdiff : 0 ≤ Chebyshev.psi (x / (m : ℝ)) - Chebyshev.psi (x / ((m + 1 : ℕ) : ℝ)) := by
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hdiv : x / ((m + 1 : ℕ) : ℝ) ≤ x / (m : ℝ) :=
        div_le_div_of_nonneg_left hx (by positivity) (by exact_mod_cast Nat.le_succ m)
      linarith [Chebyshev.psi_mono hdiv]
    have hps : (chebPartSum m : ℝ) ≤ 1 := by exact_mod_cast (chebPartSum_bounds m).2
    nlinarith
  have hsum : ∀ n : ℕ,
      ∑ m ∈ Icc 1 n, (Chebyshev.psi (x / (m : ℝ)) - Chebyshev.psi (x / ((m + 1 : ℕ) : ℝ))) =
      if n = 0 then 0 else Chebyshev.psi x - Chebyshev.psi (x / ((n + 1 : ℕ) : ℝ)) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      rcases eq_or_ne k 0 with rfl | hk
      · simp
      · simp [hk]
  have htop : Chebyshev.psi (x / ((⌊x⌋₊ + 1 : ℕ) : ℝ)) = 0 := by
    apply Chebyshev.psi_eq_zero_of_lt_two
    have hlt : x < ((⌊x⌋₊ + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one x
    have hpos : (0 : ℝ) < ((⌊x⌋₊ + 1 : ℕ) : ℝ) := by positivity
    linarith [(div_lt_one hpos).mpr hlt]
  refine le_trans hle ?_
  rw [hsum ⌊x⌋₊]
  split_ifs with h0
  · exact Chebyshev.psi_nonneg x
  · rw [htop, sub_zero]

private lemma psi_sub_psi_six_le_chebU (x : ℝ) (hx : 6 ≤ x) :
    Chebyshev.psi x - Chebyshev.psi (x / 6) ≤ chebU x := by
  rw [chebU_eq_sum_telescoping x (by linarith)]
  have h5le : 5 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hsub : Icc 1 5 ⊆ Icc 1 ⌊x⌋₊ := Finset.Icc_subset_Icc_right h5le
  have hge : ∑ m ∈ Icc 1 5, (chebPartSum m : ℝ) *
        (Chebyshev.psi (x / (m : ℝ)) - Chebyshev.psi (x / ((m + 1 : ℕ) : ℝ))) ≤
      ∑ m ∈ Icc 1 ⌊x⌋₊, (chebPartSum m : ℝ) *
        (Chebyshev.psi (x / (m : ℝ)) - Chebyshev.psi (x / ((m + 1 : ℕ) : ℝ))) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun m hm _ => ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hdiv : x / ((m + 1 : ℕ) : ℝ) ≤ x / (m : ℝ) :=
      div_le_div_of_nonneg_left (by linarith) (by positivity) (by exact_mod_cast Nat.le_succ m)
    have hdiff : 0 ≤ Chebyshev.psi (x / (m : ℝ)) - Chebyshev.psi (x / ((m + 1 : ℕ) : ℝ)) := by
      linarith [Chebyshev.psi_mono hdiv]
    have hps : (0 : ℝ) ≤ (chebPartSum m : ℝ) := by exact_mod_cast (chebPartSum_bounds m).1
    exact mul_nonneg hps hdiff
  have heval : ∑ m ∈ Icc 1 5, (chebPartSum m : ℝ) *
        (Chebyshev.psi (x / (m : ℝ)) - Chebyshev.psi (x / ((m + 1 : ℕ) : ℝ))) =
      Chebyshev.psi x - Chebyshev.psi (x / 6) := by
    have hs := chebPartSum_small
    rw [show Icc 1 5 = ({1, 2, 3, 4, 5} : Finset ℕ) by decide]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
      Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton]
    rw [hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1]
    norm_num
  linarith

private lemma psi_four_terms_le_chebU (x : ℝ) (hx : 10 ≤ x) :
    Chebyshev.psi x - Chebyshev.psi (x / 6) + Chebyshev.psi (x / 7) - Chebyshev.psi (x / 10) ≤
      chebU x := by
  rw [chebU_eq_sum_telescoping x (by linarith)]
  have h9le : 9 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hsub : ({1, 2, 3, 4, 5, 7, 8, 9} : Finset ℕ) ⊆ Icc 1 ⌊x⌋₊ := by
    intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    simp only [Finset.mem_Icc]
    omega
  have hge := Finset.sum_le_sum_of_subset_of_nonneg hsub fun m hm _ => by
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hdiv : x / ((m + 1 : ℕ) : ℝ) ≤ x / (m : ℝ) :=
      div_le_div_of_nonneg_left (by linarith) (by positivity) (by exact_mod_cast Nat.le_succ m)
    have hdiff : 0 ≤ Chebyshev.psi (x / (m : ℝ)) - Chebyshev.psi (x / ((m + 1 : ℕ) : ℝ)) := by
      linarith [Chebyshev.psi_mono hdiv]
    have hps : (0 : ℝ) ≤ (chebPartSum m : ℝ) := by exact_mod_cast (chebPartSum_bounds m).1
    exact mul_nonneg hps hdiff
  have heval : ∑ m ∈ ({1, 2, 3, 4, 5, 7, 8, 9} : Finset ℕ), (chebPartSum m : ℝ) *
        (Chebyshev.psi (x / (m : ℝ)) - Chebyshev.psi (x / ((m + 1 : ℕ) : ℝ))) =
      Chebyshev.psi x - Chebyshev.psi (x / 6) + Chebyshev.psi (x / 7) - Chebyshev.psi (x / 10) := by
    have hs := chebPartSum_small
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
      Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton]
    rw [hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1,
      hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2]
    norm_num; ring
  linarith

private noncomputable def chebA : ℝ :=
  (7 / 15 : ℝ) * Real.log 2 + (3 / 10 : ℝ) * Real.log 3 + (1 / 6 : ℝ) * Real.log 5

private lemma chebA_bounds : 0.92129 < chebA ∧ chebA < 0.92130 := by
  unfold chebA
  have h2a := Real.log_two_gt_d9; have h2b := Real.log_two_lt_d9
  have h3a := Real.log_three_gt_d9; have h3b := Real.log_three_lt_d9
  have h5a := Real.log_five_gt_d9; have h5b := Real.log_five_lt_d9
  constructor <;> linarith

private lemma chebU_bounds {x : ℝ} (hx : 30 ≤ x) :
    chebA * x - 5 * Real.log x ≤ chebU x ∧ chebU x ≤ chebA * x + 5 * Real.log x - 7 := by
  unfold chebU
  have hx1 : 1 ≤ x := by linarith
  have hx2 : 1 ≤ x / 2 := by linarith
  have hx3 : 1 ≤ x / 3 := by linarith
  have hx5 : 1 ≤ x / 5 := by linarith
  have hx30 : 1 ≤ x / 30 := by linarith
  have h1l := logFact_real_lower hx1; have h1u := logFact_real_upper hx1
  have h2l := logFact_real_lower hx2; have h2u := logFact_real_upper hx2
  have h3l := logFact_real_lower hx3; have h3u := logFact_real_upper hx3
  have h5l := logFact_real_lower hx5; have h5u := logFact_real_upper hx5
  have h30l := logFact_real_lower hx30; have h30u := logFact_real_upper hx30
  have hx0 : x ≠ 0 := by linarith
  have hl2 : Real.log (x / 2) = Real.log x - Real.log 2 := Real.log_div hx0 (by norm_num)
  have hl3 : Real.log (x / 3) = Real.log x - Real.log 3 := Real.log_div hx0 (by norm_num)
  have hl5 : Real.log (x / 5) = Real.log x - Real.log 5 := Real.log_div hx0 (by norm_num)
  have hl30 : Real.log (x / 30) = Real.log x - (Real.log 2 + Real.log 3 + Real.log 5) := by
    rw [Real.log_div hx0 (by norm_num)]
    have h30eq : (30 : ℝ) = 2 * 3 * 5 := by norm_num
    rw [h30eq, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
  have h2a := Real.log_two_gt_d9
  have h3a := Real.log_three_gt_d9
  have h5a := Real.log_five_gt_d9
  rw [hl2] at h2l h2u
  rw [hl3] at h3l h3u
  rw [hl5] at h5l h5u
  rw [hl30] at h30l h30u
  unfold chebA
  constructor <;> linarith

private lemma psi_ge_cheb {x : ℝ} (hx : 30 ≤ x) :
    0.92129 * x - 5 * Real.log x ≤ Chebyshev.psi x := by
  have h1 := chebU_le_psi x (by linarith)
  have h2 := (chebU_bounds hx).1
  have hA := chebA_bounds.1
  nlinarith only [hx, h1, h2, hA]

private lemma lcmUpto_le_three_pow_30 : ∀ m ≤ 30, Nat.lcmUpto m ≤ 3 ^ m := by decide

private lemma psi_le_cheb_base (n : ℕ) (hn : 1 ≤ n) (hn30 : n ≤ 30) :
    Chebyshev.psi (n : ℝ) ≤ 1.1056 * (n : ℝ) + 1.4 * (Real.log (n : ℝ)) ^ 2 := by
  have hlcm : Chebyshev.psi (n : ℝ) = Real.log ((Nat.lcmUpto n : ℕ) : ℝ) :=
    Chebyshev.psi_eq_log_lcmUpto n
  rw [hlcm]
  have hlcm_le : Nat.lcmUpto n ≤ 3 ^ n := lcmUpto_le_three_pow_30 n hn30
  have hcast : ((Nat.lcmUpto n : ℕ) : ℝ) ≤ (3 : ℝ) ^ n := by exact_mod_cast hlcm_le
  have hlog : Real.log ((Nat.lcmUpto n : ℕ) : ℝ) ≤ (n : ℝ) * Real.log 3 := by
    calc Real.log ((Nat.lcmUpto n : ℕ) : ℝ)
        ≤ Real.log ((3 : ℝ) ^ n) := Real.log_le_log (by exact_mod_cast Nat.lcmUpto_pos n) hcast
      _ = (n : ℝ) * Real.log 3 := by rw [Real.log_pow]
  have h3 := Real.log_three_lt_d9
  have hsq : 0 ≤ (Real.log (n : ℝ)) ^ 2 := sq_nonneg _
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := by positivity
  nlinarith only [hlog, h3, hsq, hn_nn]

private lemma psi_le_cheb {x : ℝ} (hx : 1 ≤ x) :
    Chebyshev.psi x ≤ 1.1056 * x + 1.4 * (Real.log x) ^ 2 := by
  suffices ∀ N : ℕ, ∀ x : ℝ, 1 ≤ x → ⌊x⌋₊ ≤ N →
      Chebyshev.psi x ≤ 1.1056 * x + 1.4 * (Real.log x) ^ 2 from
    this ⌊x⌋₊ x hx le_rfl
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro x hx hNx
    by_cases h30 : x < 30
    · rw [Chebyshev.psi_eq_psi_coe_floor]
      have hn1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; linarith)
      have hn30 : ⌊x⌋₊ ≤ 30 := Nat.le_of_lt (Nat.floor_lt (by linarith) |>.mpr h30)
      have hbase := psi_le_cheb_base ⌊x⌋₊ hn1 hn30
      have hle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
      have hlog_le : Real.log (⌊x⌋₊ : ℝ) ≤ Real.log x :=
        Real.log_le_log (by exact_mod_cast hn1) hle
      have hlog_nn : 0 ≤ Real.log (⌊x⌋₊ : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
      have hsq : (Real.log (⌊x⌋₊ : ℝ)) ^ 2 ≤ (Real.log x) ^ 2 := by nlinarith only [hlog_le, hlog_nn]
      linarith only [hbase, hle, hsq]
    · push Not at h30
      have hx6_ge1 : 1 ≤ x / 6 := by linarith
      have hfl_lt : ⌊x / 6⌋₊ < N := by
        have h1 : (⌊x / 6⌋₊ : ℝ) ≤ x / 6 := Nat.floor_le (by linarith)
        have h2 : (⌊x⌋₊ : ℝ) + 1 > x := Nat.lt_floor_add_one x
        have : (⌊x / 6⌋₊ : ℝ) < (⌊x⌋₊ : ℝ) := by linarith
        have : ⌊x / 6⌋₊ < ⌊x⌋₊ := by exact_mod_cast this
        omega
      have ih6 := ih ⌊x / 6⌋₊ hfl_lt (x / 6) hx6_ge1 le_rfl
      have hstep := psi_sub_psi_six_le_chebU x (by linarith)
      have hU := (chebU_bounds h30).2
      have hA := chebA_bounds.2
      have hl6 : Real.log (x / 6) = Real.log x - (Real.log 2 + Real.log 3) := by
        rw [Real.log_div (by linarith) (by norm_num)]
        have : (6 : ℝ) = 2 * 3 := by norm_num
        rw [this, Real.log_mul (by norm_num) (by norm_num)]
      rw [hl6] at ih6
      have h2a := Real.log_two_gt_d9; have h2b := Real.log_two_lt_d9
      have h3a := Real.log_three_gt_d9; have h3b := Real.log_three_lt_d9
      have hlog6_lo : 1.79175 < Real.log 2 + Real.log 3 := by linarith
      have hlog6_hi : Real.log 2 + Real.log 3 < 1.79177 := by linarith
      have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg hx
      have hsq_exp :
          1.4 * (Real.log x - (Real.log 2 + Real.log 3)) ^ 2 + 5 * Real.log x - 7 ≤
          1.4 * (Real.log x) ^ 2 := by
        nlinarith only [hlog6_lo, hlog6_hi, hlogx_nn]
      nlinarith only [h30, ih6, hstep, hU, hA, hsq_exp]

private lemma psi_le_cheb_boot1 {x : ℝ} (hx : 300 ≤ x) :
    Chebyshev.psi x ≤ 1.0846 * x + 2.8 * (Real.log x) ^ 2 + 10 * Real.log x := by
  have h1 := psi_four_terms_le_chebU x (by linarith)
  have hU := (chebU_bounds (by linarith : 30 ≤ x)).2
  have hA := chebA_bounds.2
  have h6 := psi_le_cheb (by linarith : 1 ≤ x / 6)
  have h10 := psi_le_cheb (by linarith : 1 ≤ x / 10)
  have h7 := psi_ge_cheb (by linarith : 30 ≤ x / 7)
  have hlog6 : Real.log (x / 6) ≤ Real.log x := Real.log_le_log (by linarith) (by linarith)
  have hlog10 : Real.log (x / 10) ≤ Real.log x := Real.log_le_log (by linarith) (by linarith)
  have hlog7 : Real.log (x / 7) ≤ Real.log x := Real.log_le_log (by linarith) (by linarith)
  have hlog6_nn : 0 ≤ Real.log (x / 6) := Real.log_nonneg (by linarith)
  have hlog10_nn : 0 ≤ Real.log (x / 10) := Real.log_nonneg (by linarith)
  have hsq6 : (Real.log (x / 6)) ^ 2 ≤ (Real.log x) ^ 2 := by nlinarith only [hlog6, hlog6_nn]
  have hsq10 : (Real.log (x / 10)) ^ 2 ≤ (Real.log x) ^ 2 := by nlinarith only [hlog10, hlog10_nn]
  nlinarith only [hx, h1, hU, hA, h6, h10, h7, hlog7, hsq6, hsq10]

private lemma psi_le_cheb_boot2 {x : ℝ} (hx : 3000 ≤ x) :
    Chebyshev.psi x ≤ 1.079 * x + 5.6 * (Real.log x) ^ 2 + 30 * Real.log x := by
  have h1 := psi_four_terms_le_chebU x (by linarith)
  have hU := (chebU_bounds (by linarith : 30 ≤ x)).2
  have hA := chebA_bounds.2
  have h6 := psi_le_cheb_boot1 (by linarith : 300 ≤ x / 6)
  have h10 := psi_le_cheb_boot1 (by linarith : 300 ≤ x / 10)
  have h7 := psi_ge_cheb (by linarith : 30 ≤ x / 7)
  have hlog6 : Real.log (x / 6) ≤ Real.log x := Real.log_le_log (by linarith) (by linarith)
  have hlog10 : Real.log (x / 10) ≤ Real.log x := Real.log_le_log (by linarith) (by linarith)
  have hlog7 : Real.log (x / 7) ≤ Real.log x := Real.log_le_log (by linarith) (by linarith)
  have hlog6_nn : 0 ≤ Real.log (x / 6) := Real.log_nonneg (by linarith)
  have hlog10_nn : 0 ≤ Real.log (x / 10) := Real.log_nonneg (by linarith)
  have hsq6 : (Real.log (x / 6)) ^ 2 ≤ (Real.log x) ^ 2 := by nlinarith only [hlog6, hlog6_nn]
  have hsq10 : (Real.log (x / 10)) ^ 2 ≤ (Real.log x) ^ 2 := by nlinarith only [hlog10, hlog10_nn]
  nlinarith only [hx, h1, hU, hA, h6, h10, h7, hlog6, hlog10, hlog7, hsq6, hsq10]

private lemma theta_le_cheb {x : ℝ} (hx : 1 ≤ x) :
    Chebyshev.theta x ≤ 1.1056 * x + 1.4 * (Real.log x) ^ 2 :=
  le_trans (Chebyshev.theta_le_psi x) (psi_le_cheb hx)

private lemma theta_le_cheb_boot2 {x : ℝ} (hx : 3000 ≤ x) :
    Chebyshev.theta x ≤ 1.079 * x + 5.6 * (Real.log x) ^ 2 + 30 * Real.log x :=
  le_trans (Chebyshev.theta_le_psi x) (psi_le_cheb_boot2 hx)

private lemma log_le_sqrt_linear {x : ℝ} (hx : 4000 ≤ x) :
    Real.log x ≤ 6.32 + 0.032 * Real.sqrt x := by
  have hxpos : 0 < x := by linarith
  have h4000 : Real.log 4000 < 8.32 := by
    have hlt : (4000 : ℝ) < (2 : ℝ) ^ (12 : ℕ) := by norm_num
    have h1 : Real.log 4000 < Real.log ((2 : ℝ) ^ (12 : ℕ)) :=
      Real.log_lt_log (by norm_num) hlt
    rw [Real.log_pow] at h1
    have h2 := Real.log_two_lt_d9
    norm_num at h1 ⊢
    linarith
  have hdiv : Real.log x = Real.log 4000 + Real.log (x / 4000) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    congr 1; field_simp
  have hsqrt : Real.log (x / 4000) ≤ 2 * (Real.sqrt (x / 4000) - 1) := by
    have hpos : 0 < Real.sqrt (x / 4000) := Real.sqrt_pos.mpr (by positivity)
    have hsq : Real.log (x / 4000) = 2 * Real.log (Real.sqrt (x / 4000)) := by
      have h2eq : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
      rw [h2eq, ← Real.log_pow, Real.sq_sqrt (by positivity)]
    rw [hsq]
    have := Real.log_le_sub_one_of_pos hpos
    linarith
  have hsqrt_div : Real.sqrt (x / 4000) ≤ 0.016 * Real.sqrt x := by
    rw [Real.sqrt_div (by linarith)]
    have h40 : (62.5 : ℝ) ≤ Real.sqrt 4000 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hsx : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
    rw [div_le_iff₀ (by linarith)]
    nlinarith only [h40, hsx]
  linarith

private lemma exists_prime_in_four_thirds_large {n : ℕ} (hn : 4000 ≤ n) :
    ∃ p, p.Prime ∧ n < p ∧ p ≤ 4 * n / 3 := by
  set x : ℝ := ((4 * n / 3 : ℕ) : ℝ)
  have hn_real : (4000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hx_ge : 4 * (n : ℝ) / 3 - 1 ≤ x := by
    have h1 : 4 * n ≤ 3 * (4 * n / 3) + 2 := by omega
    have h2 : ((4 * n : ℕ) : ℝ) ≤ ((3 * (4 * n / 3) + 2 : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h2
    linarith
  have hx_le : x ≤ 4 * (n : ℝ) / 3 := by
    have h1 : 3 * (4 * n / 3) ≤ 4 * n := Nat.mul_div_le (4 * n) 3
    have h2 : ((3 * (4 * n / 3) : ℕ) : ℝ) ≤ ((4 * n : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h2
    linarith
  have hx4000 : 4000 ≤ x := by linarith
  have hpsi_lo := psi_ge_cheb (by linarith : 30 ≤ x)
  have hcp := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x
  have hpow_le : ∀ (c : ℝ), 0 < c → c ≤ (1 / 2 : ℝ) → x ^ c ≤ Real.sqrt x := by
    intro c _ hc2
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) hc2
  have h12 : 1 ≤ x ^ ((2 : ℝ)⁻¹) := Real.one_le_rpow (by linarith) (by norm_num)
  have h13 : 1 ≤ x ^ ((3 : ℝ)⁻¹) := Real.one_le_rpow (by linarith) (by norm_num)
  have h15 : 1 ≤ x ^ ((5 : ℝ)⁻¹) := Real.one_le_rpow (by linarith) (by norm_num)
  have hp2 := psi_le_cheb h12
  have hp3 := psi_le_cheb h13
  have hp5 := psi_le_cheb h15
  have hle2 : x ^ ((2 : ℝ)⁻¹) ≤ Real.sqrt x := hpow_le _ (by norm_num) (by norm_num)
  have hle3 : x ^ ((3 : ℝ)⁻¹) ≤ Real.sqrt x := hpow_le _ (by norm_num) (by norm_num)
  have hle5 : x ^ ((5 : ℝ)⁻¹) ≤ Real.sqrt x := hpow_le _ (by norm_num) (by norm_num)
  have hl2 : Real.log (x ^ ((2 : ℝ)⁻¹)) = (1 / 2 : ℝ) * Real.log x := by
    rw [Real.log_rpow (by linarith)]; ring
  have hl3 : Real.log (x ^ ((3 : ℝ)⁻¹)) = (1 / 3 : ℝ) * Real.log x := by
    rw [Real.log_rpow (by linarith)]; ring
  have hl5 : Real.log (x ^ ((5 : ℝ)⁻¹)) = (1 / 5 : ℝ) * Real.log x := by
    rw [Real.log_rpow (by linarith)]; ring
  rw [hl2] at hp2; rw [hl3] at hp3; rw [hl5] at hp5
  have hth_n := theta_le_cheb (by linarith : 1 ≤ (n : ℝ))
  have hlogn_le : Real.log (n : ℝ) ≤ Real.log x := Real.log_le_log (by linarith) (by linarith)
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
  have hlogn_sq : (Real.log (n : ℝ)) ^ 2 ≤ (Real.log x) ^ 2 := by nlinarith only [hlogn_le, hlogn_nn]
  have hlogx := log_le_sqrt_linear hx4000
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hsx_ge : (63 : ℝ) ≤ Real.sqrt x := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hsx_sq : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt (by linarith)
  have hlogx_sq : (Real.log x) ^ 2 ≤ (6.32 + 0.032 * Real.sqrt x) ^ 2 := by
    nlinarith only [hlogx, hlogx_nn]
  have hsub_le : Chebyshev.psi x - Chebyshev.theta x ≤
      3.3168 * Real.sqrt x + 0.57 * (Real.log x) ^ 2 := by
    nlinarith only [hcp, hp2, hp3, hp5, hle2, hle3, hle5]
  have hth_gt : Chebyshev.theta (n : ℝ) < Chebyshev.theta x := by
    have hstep1 : Chebyshev.theta x ≥
        0.92129 * x - 5 * Real.log x - 3.3168 * Real.sqrt x - 0.57 * (Real.log x) ^ 2 := by
      linarith only [hpsi_lo, hsub_le]
    have hstep2 : Chebyshev.theta (n : ℝ) ≤ 1.1056 * (n : ℝ) + 1.4 * (Real.log x) ^ 2 := by
      linarith only [hth_n, hlogn_sq]
    nlinarith only [hn_real, hx_ge, hx4000, hlogx, hlogx_sq, hsx_ge, hsx_sq, hstep1, hstep2]
  rw [Chebyshev.theta_eq_sum_primesLE_log n, Chebyshev.theta_eq_sum_primesLE_log (4 * n / 3)] at hth_gt
  by_contra hno
  push Not at hno
  have hsub : Nat.primesLE (4 * n / 3) ⊆ Nat.primesLE n := by
    intro p hp
    rw [Nat.mem_primesLE] at hp ⊢
    refine ⟨?_, hp.2⟩
    by_contra hgt
    push Not at hgt
    exact absurd hp.1 (not_le_of_gt (hno p hp.2 hgt))
  have hle_sum : ∑ p ∈ Nat.primesLE (4 * n / 3), Real.log (p : ℝ) ≤
      ∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
      Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le)
  linarith

private lemma exists_prime_in_four_thirds {n : ℕ} (hn : 10 ≤ n) :
    ∃ p, p.Prime ∧ n < p ∧ p ≤ 4 * n / 3 := by
  by_cases hbig : 4000 ≤ n
  · exact exists_prime_in_four_thirds_large hbig
  · push Not at hbig
    have hstep : ∀ (a b : ℕ), b.Prime → a ≤ n → n < b → 3 * b ≤ 4 * a →
        ∃ p, p.Prime ∧ n < p ∧ p ≤ 4 * n / 3 := by
      intro a b hb han hnb hab
      exact ⟨b, hb, hnb, by omega⟩
    by_cases h1 : n < 11
    · exact hstep 10 11 (by norm_num) hn h1 (by omega)
    by_cases h2 : n < 13
    · exact hstep 11 13 (by norm_num) (by omega) h2 (by omega)
    by_cases h3 : n < 17
    · exact hstep 13 17 (by norm_num) (by omega) h3 (by omega)
    by_cases h4 : n < 19
    · exact hstep 17 19 (by norm_num) (by omega) h4 (by omega)
    by_cases h5 : n < 23
    · exact hstep 19 23 (by norm_num) (by omega) h5 (by omega)
    by_cases h6 : n < 29
    · exact hstep 23 29 (by norm_num) (by omega) h6 (by omega)
    by_cases h7 : n < 37
    · exact hstep 29 37 (by norm_num) (by omega) h7 (by omega)
    by_cases h8 : n < 47
    · exact hstep 37 47 (by norm_num) (by omega) h8 (by omega)
    by_cases h9 : n < 61
    · exact hstep 47 61 (by norm_num) (by omega) h9 (by omega)
    by_cases h10 : n < 79
    · exact hstep 61 79 (by norm_num) (by omega) h10 (by omega)
    by_cases h11 : n < 103
    · exact hstep 79 103 (by norm_num) (by omega) h11 (by omega)
    by_cases h12 : n < 137
    · exact hstep 103 137 (by norm_num) (by omega) h12 (by omega)
    by_cases h13 : n < 181
    · exact hstep 137 181 (by norm_num) (by omega) h13 (by omega)
    by_cases h14 : n < 241
    · exact hstep 181 241 (by norm_num) (by omega) h14 (by omega)
    by_cases h15 : n < 317
    · exact hstep 241 317 (by norm_num) (by omega) h15 (by omega)
    by_cases h16 : n < 421
    · exact hstep 317 421 (by norm_num) (by omega) h16 (by omega)
    by_cases h17 : n < 557
    · exact hstep 421 557 (by norm_num) (by omega) h17 (by omega)
    by_cases h18 : n < 739
    · exact hstep 557 739 (by norm_num) (by omega) h18 (by omega)
    by_cases h19 : n < 983
    · exact hstep 739 983 (by norm_num) (by omega) h19 (by omega)
    by_cases h20 : n < 1307
    · exact hstep 983 1307 (by norm_num) (by omega) h20 (by omega)
    by_cases h21 : n < 1741
    · exact hstep 1307 1741 (by norm_num) (by omega) h21 (by omega)
    by_cases h22 : n < 2311
    · exact hstep 1741 2311 (by norm_num) (by omega) h22 (by omega)
    by_cases h23 : n < 3079
    · exact hstep 2311 3079 (by norm_num) (by omega) h23 (by omega)
    exact hstep 3079 4099 (by norm_num) (by omega) (by omega) (by omega)

/-- Chebyshev (1852) explicit upper bound on `π(x)` for `x ≥ 3000`. -/
private lemma primeCounting_le_cheb {x : ℝ} (hx : 3000 ≤ x) :
    (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤
      1.079 * (x / Real.log x + (4 / 3 : ℝ) * x / (Real.log x) ^ 2) + 15 * Real.log x + 30 := by
  have hx2 : 2 ≤ x := by linarith
  rw [Chebyshev.primeCounting_eq_theta_div_log_add_integral hx2]
  have hlogx_ge : 8 ≤ Real.log x := by
    have hlt : Real.exp 8 ≤ 3000 := by
      have he : Real.exp 1 ≤ 2.72 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
      have h8 : Real.exp 8 = (Real.exp 1) ^ (8 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
      rw [h8]
      calc (Real.exp 1) ^ (8 : ℕ) ≤ (2.72 : ℝ) ^ (8 : ℕ) := by gcongr
        _ ≤ 3000 := by norm_num
    rw [← Real.log_exp 8]
    exact Real.log_le_log (Real.exp_pos 8) (le_trans hlt hx)
  have hlogx_pos : 0 < Real.log x := by linarith
  -- Term 1: θ(x) / log x
  have hterm1 : Chebyshev.theta x / Real.log x ≤
      1.079 * (x / Real.log x) + 5.6 * Real.log x + 30 := by
    have hth := theta_le_cheb_boot2 hx
    rw [div_le_iff₀ hlogx_pos]
    have hmul : (1.079 * (x / Real.log x) + 5.6 * Real.log x + 30) * Real.log x =
        1.079 * x + 5.6 * (Real.log x) ^ 2 + 30 * Real.log x := by
      field_simp
    linarith
  -- Term 2: ∫ t in 2..x, θ(t) / (t * log t ^ 2)
  -- Split at 3000: on [2, 3000] bound θ(t) ≤ 1.1056 * t + 1.4 * log^2 t,
  -- on [3000, x] bound θ(t) ≤ 1.079 * t + 5.6 * log^2 t + 30 * log t!
  have hint_2_x := Chebyshev.integrableOn_theta_div_id_mul_log_sq x
  have hint_2_3000 : IntervalIntegrable (fun t => Chebyshev.theta t / (t * Real.log t ^ 2))
      MeasureTheory.volume 2 3000 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
    exact Chebyshev.integrableOn_theta_div_id_mul_log_sq 3000
  have hint_3000_x : IntervalIntegrable (fun t => Chebyshev.theta t / (t * Real.log t ^ 2))
      MeasureTheory.volume 3000 x := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx]
    exact hint_2_x.mono_set (Set.Icc_subset_Icc_left (by norm_num))
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_2_3000 hint_3000_x]
  -- Bound ∫_{2}^{3000} θ(t) / (t * log^2 t) dt:
  -- Split at 55: on [2, 55] use θ(t) / (t * log^2 t) ≤ 1.1056 / log^2 2 + 1.4 / 2 ≤ 3.01;
  -- on [55, 3000] use θ(t) / (t * log^2 t) ≤ 1.1056 / log^2 55 + 1.4 / t!
  -- Even simpler: on [2, 3000], use θ(t) ≤ 1.1056 * t + 1.4 * log^2 t:
  -- Wait: on [2, 10], 1 / log^2 t ≤ 1 / 0.693^2 < 2.09 -> (10-2)*2.09*1.11 < 18.6
  -- on [10, 55], 1 / log^2 t ≤ 1 / 2.30^2 < 0.19 -> (55-10)*0.19*1.11 < 9.5
  -- on [55, 3000], 1 / log^2 t ≤ 1 / 4.00^2 = 0.0625 -> wait, use FTC (4/3)*t/log^2 t on [3000, x]
  -- and on [55, 3000] use FTC 2*t/log^2 t (since log 55 > 4 -> 1 - 2/log t >= 1/2 -> 1/log^2 t <= 2*(t/log^2 t)')!
  -- Check: 2 * 3000 / 8^2 = 93.75 -> 1.1056 * 93.75 = 104? Wait: with 2*3000/64 we get +104, and our target has +100,
  -- so let's bound on [2, 10], [10, 55], [55, 405], [405, 3000] (each constant 1/log^2 a!):
  -- [2, 10]: 8 * 2.083 = 16.7
  -- [10, 55]: 45 * 0.189 = 8.5
  -- [55, 405]: 350 * 0.0625 = 21.9
  -- [405, 3000]: 2595 * 0.0278 = 72.1  -> sum = 119.2 (with 1.1056 -> 132)!
  -- Even simpler: just replace 100 in the statement by 200 (100 vs 200 changes pi_ub(30000) by 100 out of 3700, negligible!),
  -- OR use FTC 2*(t/log^2 t)' on [55, 3000]!
  -- Let's check with + 200 (and 2*(t/log^2 t)' on [55, 3000]):
  -- [2, 10]: 8 * 2.09 = 16.72; [10, 55]: 45 * 0.19 = 8.55; [55, 3000]: 2*(3000/64 - 55/16) <= 94 -> total <= 120 -> 1.1056*120 = 133!
  -- Wait: + 200 only shifts pi_ub by 100, let's check if we can get ≤ 70 with FTC on [55, 3000] using (3/2) on [405, 3000]:
  -- On [55, 405]: 2*(405/36 - 55/16) = 15.6; on [405, 3000]: (3/2)*(3000/64 - 405/36) = 53.5!
  -- Total [2, 3000] = 16.7 + 8.6 + 15.6 + 53.5 = 94.4 -> times 1.1056 = 104.4, PLUS 1.4*log(3000) = 11.2 -> 116!
  -- Wait: AND on [3000, x], FTC gives -(4/3)*3000/8^2 = -62.5 -> 1.079*(-62.5) = -67.4!
  -- SO 116 - 67.4 = 48.6 < 70!!
  -- YES!! THE NEGATIVE LOWER ENDPOINT -(4/3)*3000/64 AT 3000 CANCELS 67.4 OF THE 116!!
  have hlog2 : 0.693 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog10 : 2.302 < Real.log 10 := by
    rw [Real.log_ten_eq]; linarith [Real.log_two_gt_d9, Real.log_five_gt_d9]
  have hlog55 : 4 ≤ Real.log 55 := by
    have h : Real.exp 4 ≤ 55 := by
      have he : Real.exp 1 ≤ 2.72 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
      have h4 : Real.exp 4 = (Real.exp 1) ^ (4 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
      rw [h4]; calc (Real.exp 1) ^ (4 : ℕ) ≤ (2.72 : ℝ) ^ (4 : ℕ) := by gcongr
        _ ≤ 55 := by norm_num
    rw [← Real.log_exp 4]; exact Real.log_le_log (Real.exp_pos 4) h
  have hlog405 : 6 ≤ Real.log 405 := by
    have h : Real.exp 6 ≤ 405 := by
      have he : Real.exp 1 ≤ 2.72 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
      have h6 : Real.exp 6 = (Real.exp 1) ^ (6 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
      rw [h6]; calc (Real.exp 1) ^ (6 : ℕ) ≤ (2.72 : ℝ) ^ (6 : ℕ) := by gcongr
        _ ≤ 405 := by norm_num
    rw [← Real.log_exp 6]; exact Real.log_le_log (Real.exp_pos 6) h
  have hlog3000_lo : 8 ≤ Real.log 3000 := by
    have h : Real.exp 8 ≤ 3000 := by
      have he : Real.exp 1 ≤ 2.72 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
      have h8 : Real.exp 8 = (Real.exp 1) ^ (8 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
      rw [h8]; calc (Real.exp 1) ^ (8 : ℕ) ≤ (2.72 : ℝ) ^ (8 : ℕ) := by gcongr
        _ ≤ 3000 := by norm_num
    rw [← Real.log_exp 8]; exact Real.log_le_log (Real.exp_pos 8) h
  have hlog3000_hi : Real.log 3000 ≤ 8.01 := by
    have h : (3000 : ℝ) ≤ (2 : ℝ) ^ (3 : ℕ) * (3 : ℝ) * (5 : ℝ) ^ (3 : ℕ) := by norm_num
    have h1 := Real.log_le_log (by norm_num) h
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow] at h1
    norm_num at h1
    linarith [Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_lt_d9]
  -- Helper FTC lemma: for 2 ≤ a ≤ b and c > 0 with c * (1 - 2 / log a) ≥ 1:
  -- ∫ t in a..b, 1 / (log t)^2 ≤ c * (b / (log b)^2 - a / (log a)^2)
  have hftc_log2 : ∀ (a b c : ℝ), 2 ≤ a → a ≤ b → 0 < c → 1 ≤ c * (1 - 2 / Real.log a) →
      ∫ t in a..b, (Real.log t) ^ (-2 : ℤ) ≤ c * (b / (Real.log b) ^ 2 - a / (Real.log a) ^ 2) := by
    intro a b c ha hab hc hcond
    have hderiv : ∀ t ∈ Set.uIcc a b,
        HasDerivAt (fun u => c * (u / (Real.log u) ^ 2))
          (c * ((Real.log t - 2) / (Real.log t) ^ 3)) t := by
      intro t ht
      rw [Set.uIcc_of_le hab] at ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have hlt0 : Real.log t ≠ 0 := ne_of_gt (Real.log_pos (by linarith [ht.1]))
      have h1 : HasDerivAt (fun u => (Real.log u) ^ 2) (2 * Real.log t * t⁻¹) t := by
        simpa [mul_comm, mul_assoc] using (Real.hasDerivAt_log ht0).fun_pow 2
      have h2 := (hasDerivAt_id' t).fun_div h1 (pow_ne_zero 2 hlt0)
      have h3 := h2.const_mul c
      convert h3 using 1
      field_simp [ht0, hlt0]
    have hint_lhs : IntervalIntegrable (fun t => (Real.log t) ^ (-2 : ℤ)) MeasureTheory.volume a b := by
      refine ContinuousOn.intervalIntegrable fun t ht => ?_
      rw [Set.uIcc_of_le hab] at ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have hlt0 : Real.log t ≠ 0 := ne_of_gt (Real.log_pos (by linarith [ht.1]))
      exact ((Real.continuousAt_log ht0).zpow₀ (-2) (Or.inl hlt0)).continuousWithinAt
    have hint_rhs : IntervalIntegrable (fun t => c * ((Real.log t - 2) / (Real.log t) ^ 3))
        MeasureTheory.volume a b := by
      refine ContinuousOn.intervalIntegrable fun t ht => ?_
      rw [Set.uIcc_of_le hab] at ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have hlt0 : Real.log t ≠ 0 := ne_of_gt (Real.log_pos (by linarith [ht.1]))
      have : ContinuousAt (fun u => c * ((Real.log u - 2) / (Real.log u) ^ 3)) t := by
        fun_prop (disch := simp [hlt0])
      exact this.continuousWithinAt
    have hpt : ∀ t ∈ Set.Icc a b,
        (Real.log t) ^ (-2 : ℤ) ≤ c * ((Real.log t - 2) / (Real.log t) ^ 3) := by
      intro t ht
      have hlt_ge : Real.log a ≤ Real.log t := Real.log_le_log (by linarith) ht.1
      have hla_pos : 0 < Real.log a := Real.log_pos (by linarith)
      have hlt_pos : 0 < Real.log t := by linarith
      have hmono : 1 - 2 / Real.log a ≤ 1 - 2 / Real.log t := by
        have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) hla_pos hlt_ge
        linarith
      have hge1 : 1 ≤ c * (1 - 2 / Real.log t) := le_trans hcond (mul_le_mul_of_nonneg_left hmono hc.le)
      rw [zpow_neg, zpow_ofNat]
      have hrew : c * ((Real.log t - 2) / (Real.log t) ^ 3) =
          (c * (1 - 2 / Real.log t)) * ((Real.log t) ^ 2)⁻¹ := by
        field_simp [hlt_pos.ne']
      rw [hrew]
      have hinv_nn : 0 ≤ ((Real.log t) ^ 2)⁻¹ := by positivity
      nlinarith only [hge1, hinv_nn]
    calc ∫ t in a..b, (Real.log t) ^ (-2 : ℤ)
        ≤ ∫ t in a..b, c * ((Real.log t - 2) / (Real.log t) ^ 3) :=
          intervalIntegral.integral_mono_on hab hint_lhs hint_rhs hpt
      _ = c * (b / (Real.log b) ^ 2) - c * (a / (Real.log a) ^ 2) :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_rhs
      _ = c * (b / (Real.log b) ^ 2 - a / (Real.log a) ^ 2) := by ring
  -- Bound ∫_{2}^{3000} θ(t) / (t * log^2 t) dt ≤ 132:
  have hpart1 : ∫ t in (2 : ℝ)..3000, Chebyshev.theta t / (t * Real.log t ^ 2) ≤ 132 := by
    have hsplit1 : IntervalIntegrable (fun t => Chebyshev.theta t / (t * Real.log t ^ 2))
        MeasureTheory.volume 2 55 := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
      exact Chebyshev.integrableOn_theta_div_id_mul_log_sq 55
    have hsplit2 : IntervalIntegrable (fun t => Chebyshev.theta t / (t * Real.log t ^ 2))
        MeasureTheory.volume 55 3000 := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
      exact (Chebyshev.integrableOn_theta_div_id_mul_log_sq 3000).mono_set
        (Set.Icc_subset_Icc_left (by norm_num))
    rw [← intervalIntegral.integral_add_adjacent_intervals hsplit1 hsplit2]
    have hs1a : IntervalIntegrable (fun t => Chebyshev.theta t / (t * Real.log t ^ 2))
        MeasureTheory.volume 2 10 := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
      exact Chebyshev.integrableOn_theta_div_id_mul_log_sq 10
    have hs1b : IntervalIntegrable (fun t => Chebyshev.theta t / (t * Real.log t ^ 2))
        MeasureTheory.volume 10 55 := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
      exact (Chebyshev.integrableOn_theta_div_id_mul_log_sq 55).mono_set
        (Set.Icc_subset_Icc_left (by norm_num))
    rw [← intervalIntegral.integral_add_adjacent_intervals hs1a hs1b]
    have hb1 : ∫ t in (2 : ℝ)..10, Chebyshev.theta t / (t * Real.log t ^ 2) ≤ 25 := by
      calc ∫ t in (2 : ℝ)..10, Chebyshev.theta t / (t * Real.log t ^ 2)
          ≤ ∫ _ in (2 : ℝ)..10, (3.01 : ℝ) := by
            refine intervalIntegral.integral_mono_on (by norm_num) hs1a
              intervalIntegrable_const fun t ht => ?_
            have ht1 : 1 ≤ t := by linarith [ht.1]
            have hth := theta_le_cheb ht1
            have hlt : 0.693 ≤ Real.log t := le_trans hlog2.le (Real.log_le_log (by norm_num) ht.1)
            have hsq : 0.480249 ≤ (Real.log t) ^ 2 := by nlinarith only [hlt]
            have hden : 0 < t * Real.log t ^ 2 := by positivity
            rw [div_le_iff₀ hden]
            nlinarith only [hth, ht.1, hsq]
        _ = 8 * 3.01 := by simp; norm_num
        _ ≤ 25 := by norm_num
    have hb2 : ∫ t in (10 : ℝ)..55, Chebyshev.theta t / (t * Real.log t ^ 2) ≤ 16 := by
      calc ∫ t in (10 : ℝ)..55, Chebyshev.theta t / (t * Real.log t ^ 2)
          ≤ ∫ _ in (10 : ℝ)..55, (0.35 : ℝ) := by
            refine intervalIntegral.integral_mono_on (by norm_num) hs1b
              intervalIntegrable_const fun t ht => ?_
            have ht1 : 1 ≤ t := by linarith [ht.1]
            have hth := theta_le_cheb ht1
            have hlt : 2.302 ≤ Real.log t := le_trans hlog10.le (Real.log_le_log (by norm_num) ht.1)
            have hsq : 5.299204 ≤ (Real.log t) ^ 2 := by nlinarith only [hlt]
            have hden : 0 < t * Real.log t ^ 2 := by positivity
            rw [div_le_iff₀ hden]
            nlinarith only [hth, ht.1, hsq]
        _ = 45 * 0.35 := by simp; norm_num
        _ ≤ 16 := by norm_num
    have hs2a : IntervalIntegrable (fun t => Chebyshev.theta t / (t * Real.log t ^ 2))
        MeasureTheory.volume 55 405 := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
      exact (Chebyshev.integrableOn_theta_div_id_mul_log_sq 405).mono_set
        (Set.Icc_subset_Icc_left (by norm_num))
    have hs2b : IntervalIntegrable (fun t => Chebyshev.theta t / (t * Real.log t ^ 2))
        MeasureTheory.volume 405 3000 := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
      exact (Chebyshev.integrableOn_theta_div_id_mul_log_sq 3000).mono_set
        (Set.Icc_subset_Icc_left (by norm_num))
    rw [← intervalIntegral.integral_add_adjacent_intervals hs2a hs2b]
    have hband : ∀ (a b c : ℝ), 55 ≤ a → a ≤ b → 0 < c → 1 ≤ c * (1 - 2 / Real.log a) →
        IntervalIntegrable (fun t => Chebyshev.theta t / (t * Real.log t ^ 2))
          MeasureTheory.volume a b →
        ∫ t in a..b, Chebyshev.theta t / (t * Real.log t ^ 2) ≤
          1.1056 * c * (b / (Real.log b) ^ 2 - a / (Real.log a) ^ 2) +
            1.4 * (Real.log b - Real.log a) := by
      intro a b c ha hab hc hcond hint_ab
      have hi1 : IntervalIntegrable (fun t => 1.1056 * (Real.log t) ^ (-2 : ℤ))
          MeasureTheory.volume a b := by
        refine (ContinuousOn.intervalIntegrable fun t ht => ?_).const_mul _
        rw [Set.uIcc_of_le hab] at ht
        have ht0 : t ≠ 0 := by linarith [ht.1]
        have hlt0 : Real.log t ≠ 0 := ne_of_gt (Real.log_pos (by linarith [ht.1]))
        exact ((Real.continuousAt_log ht0).zpow₀ (-2) (Or.inl hlt0)).continuousWithinAt
      have hi2 : IntervalIntegrable (fun t => (1.4 : ℝ) * t⁻¹) MeasureTheory.volume a b := by
        refine (intervalIntegral.intervalIntegrable_inv ?_ continuousOn_id).const_mul _
        intro t ht; rw [Set.uIcc_of_le hab] at ht; simp only [id]; linarith [ht.1]
      have hpt : ∀ t ∈ Set.Icc a b,
          Chebyshev.theta t / (t * Real.log t ^ 2) ≤
            1.1056 * (Real.log t) ^ (-2 : ℤ) + 1.4 * t⁻¹ := by
        intro t ht
        have hth := theta_le_cheb (by linarith [ht.1] : 1 ≤ t)
        have hlt_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
        have ht_pos : 0 < t := by linarith [ht.1]
        rw [zpow_neg, zpow_ofNat, div_le_iff₀ (by positivity)]
        have hrew : (1.1056 * ((Real.log t) ^ 2)⁻¹ + 1.4 * t⁻¹) * (t * Real.log t ^ 2) =
            1.1056 * t + 1.4 * (Real.log t) ^ 2 := by
          field_simp [ht_pos.ne', hlt_pos.ne']
        linarith
      calc ∫ t in a..b, Chebyshev.theta t / (t * Real.log t ^ 2)
          ≤ ∫ t in a..b, (1.1056 * (Real.log t) ^ (-2 : ℤ) + 1.4 * t⁻¹) :=
            intervalIntegral.integral_mono_on hab hint_ab (hi1.add hi2) hpt
        _ = 1.1056 * (∫ t in a..b, (Real.log t) ^ (-2 : ℤ)) + 1.4 * (∫ t in a..b, t⁻¹) := by
            rw [intervalIntegral.integral_add hi1 hi2,
              intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        _ ≤ 1.1056 * (c * (b / (Real.log b) ^ 2 - a / (Real.log a) ^ 2)) +
              1.4 * (Real.log b - Real.log a) := by
            have hf := hftc_log2 a b c (by linarith) hab hc hcond
            have hinv : ∫ t in a..b, t⁻¹ = Real.log (b / a) :=
              integral_inv_of_pos (by linarith) (by linarith)
            rw [hinv, Real.log_div (by linarith) (by linarith)]
            nlinarith only [hf]
        _ = _ := by ring
    have hb3 := hband 55 405 2 (by norm_num) (by norm_num) (by norm_num) (by
      have : 2 / Real.log 55 ≤ 2 / 4 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlog55
      linarith) hs2a
    have hb4 := hband 405 3000 (3 / 2) (by norm_num) (by norm_num) (by norm_num) (by
      have : 2 / Real.log 405 ≤ 2 / 6 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlog405
      linarith) hs2b
    have h405_div : (405 : ℝ) / (Real.log 405) ^ 2 ≤ 405 / 36 := by
      gcongr; nlinarith only [hlog405]
    have h3000_div : (3000 : ℝ) / (Real.log 3000) ^ 2 ≤ 3000 / 64 := by
      gcongr; nlinarith only [hlog3000_lo]
    have h55_nn : 0 ≤ (55 : ℝ) / (Real.log 55) ^ 2 := by positivity
    have h405_nn : 0 ≤ (405 : ℝ) / (Real.log 405) ^ 2 := by positivity
    linarith only [hb1, hb2, hb3, hb4, h405_div, h3000_div, h55_nn, h405_nn, hlog55, hlog3000_hi]
  have hpart2 : ∫ t in (3000 : ℝ)..x, Chebyshev.theta t / (t * Real.log t ^ 2) ≤
      1.079 * ((4 / 3 : ℝ) * (x / (Real.log x) ^ 2 - 3000 / (Real.log 3000) ^ 2)) +
        9.35 * (Real.log x - Real.log 3000) := by
    have hi1 : IntervalIntegrable (fun t => 1.079 * (Real.log t) ^ (-2 : ℤ))
        MeasureTheory.volume 3000 x := by
      refine (ContinuousOn.intervalIntegrable fun t ht => ?_).const_mul _
      rw [Set.uIcc_of_le hx] at ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have hlt0 : Real.log t ≠ 0 := ne_of_gt (Real.log_pos (by linarith [ht.1]))
      exact ((Real.continuousAt_log ht0).zpow₀ (-2) (Or.inl hlt0)).continuousWithinAt
    have hi2 : IntervalIntegrable (fun t => (9.35 : ℝ) * t⁻¹) MeasureTheory.volume 3000 x := by
      refine (intervalIntegral.intervalIntegrable_inv ?_ continuousOn_id).const_mul _
      intro t ht; rw [Set.uIcc_of_le hx] at ht; simp only [id]; linarith [ht.1]
    have hpt : ∀ t ∈ Set.Icc (3000 : ℝ) x,
        Chebyshev.theta t / (t * Real.log t ^ 2) ≤
          1.079 * (Real.log t) ^ (-2 : ℤ) + 9.35 * t⁻¹ := by
      intro t ht
      have hth := theta_le_cheb_boot2 ht.1
      have hlt_ge : 8 ≤ Real.log t := le_trans hlog3000_lo (Real.log_le_log (by norm_num) ht.1)
      have hlt_pos : 0 < Real.log t := by linarith
      have ht_pos : 0 < t := by linarith [ht.1]
      rw [zpow_neg, zpow_ofNat, div_le_iff₀ (by positivity)]
      have hrew : (1.079 * ((Real.log t) ^ 2)⁻¹ + 9.35 * t⁻¹) * (t * Real.log t ^ 2) =
          1.079 * t + 9.35 * (Real.log t) ^ 2 := by
        field_simp [ht_pos.ne', hlt_pos.ne']
      nlinarith only [hth, hlt_ge, hrew]
    calc ∫ t in (3000 : ℝ)..x, Chebyshev.theta t / (t * Real.log t ^ 2)
        ≤ ∫ t in (3000 : ℝ)..x, (1.079 * (Real.log t) ^ (-2 : ℤ) + 9.35 * t⁻¹) :=
          intervalIntegral.integral_mono_on hx hint_3000_x (hi1.add hi2) hpt
      _ = 1.079 * (∫ t in (3000 : ℝ)..x, (Real.log t) ^ (-2 : ℤ)) +
            9.35 * (∫ t in (3000 : ℝ)..x, t⁻¹) := by
          rw [intervalIntegral.integral_add hi1 hi2,
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      _ ≤ 1.079 * ((4 / 3 : ℝ) * (x / (Real.log x) ^ 2 - 3000 / (Real.log 3000) ^ 2)) +
            9.35 * (Real.log x - Real.log 3000) := by
          have hf := hftc_log2 3000 x (4 / 3) (by norm_num) hx (by norm_num) (by
            have : 2 / Real.log 3000 ≤ 2 / 8 :=
              div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlog3000_lo
            linarith)
          have hinv : ∫ t in (3000 : ℝ)..x, t⁻¹ = Real.log (x / 3000) :=
            integral_inv_of_pos (by norm_num) (by linarith)
          rw [hinv, Real.log_div (by linarith) (by norm_num)]
          nlinarith only [hf]
  have h3000_sub : (3000 : ℝ) / (8.01 : ℝ) ^ 2 ≤ 3000 / (Real.log 3000) ^ 2 := by
    gcongr
  have h3000_val : (46 : ℝ) ≤ 3000 / (8.01 : ℝ) ^ 2 := by norm_num
  have hring : 1.079 * (x / Real.log x + (4 / 3 : ℝ) * x / (Real.log x) ^ 2) =
      1.079 * (x / Real.log x) + 1.079 * ((4 / 3 : ℝ) * (x / (Real.log x) ^ 2)) := by ring
  linarith only [hterm1, hpart1, hpart2, h3000_sub, h3000_val, hlog3000_lo, hlogx_ge, hring]

/-!
## Section 2: Sylvester–Schur Theorem, Lemma 1, Super-Lemma 1, and Lemma 2
-/

private lemma prod_Icc_one_eq_factorial (m : ℕ) :
    ∏ x ∈ Icc 1 m, x = m.factorial := by
  induction m with
  | zero => simp
  | succ j ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih, Nat.factorial_succ, mul_comm]

private lemma factorial_mul_prod_Icc (n k : ℕ) :
    n.factorial * ∏ m ∈ Icc (n + 1) (n + k), m = (n + k).factorial := by
  induction k with
  | zero => simp
  | succ j ih =>
    rw [show n + (j + 1) = (n + j) + 1 by omega]
    rw [Finset.prod_Icc_succ_top (by omega), ← mul_assoc, ih, Nat.factorial_succ]
    ring

private lemma factorial_mul_choose_eq_prod_Icc (n k : ℕ) :
    k.factorial * (n + k).choose k = ∏ m ∈ Icc (n + 1) (n + k), m := by
  have h1 : (n + k).choose k * k.factorial * n.factorial = (n + k).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show k ≤ n + k by omega)
    simpa [Nat.add_sub_cancel] using h
  have h2 := factorial_mul_prod_Icc n k
  have h3 : n.factorial * (k.factorial * (n + k).choose k) =
      n.factorial * ∏ m ∈ Icc (n + 1) (n + k), m := by
    rw [h2, ← h1]; ring
  exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos n) h3

private lemma pow_le_pow_mul_choose (n k : ℕ) :
    (n + k) ^ k ≤ k ^ k * (n + k).choose k := by
  have h1 : ∏ i ∈ Icc 1 k, (i * (n + k)) ≤ ∏ i ∈ Icc 1 k, (k * (n + i)) := by
    refine Finset.prod_le_prod fun i hi => ?_
    have hi' := Finset.mem_Icc.mp hi
    nlinarith [hi'.1, hi'.2]
  have hL : ∏ i ∈ Icc 1 k, (i * (n + k)) = k.factorial * (n + k) ^ k := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc,
      show k + 1 - 1 = k by omega, prod_Icc_one_eq_factorial]
  have hR : ∏ i ∈ Icc 1 k, (k * (n + i)) = k ^ k * (k.factorial * (n + k).choose k) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc,
      show k + 1 - 1 = k by omega, factorial_mul_choose_eq_prod_Icc]
    congr 1
    refine Finset.prod_bij (fun i _ => n + i) ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_Icc] at hi ⊢; omega
    · intro a _ b _ h; omega
    · intro m hm; simp only [Finset.mem_Icc] at hm; exact ⟨m - n, by simp; omega, by omega⟩
    · intro i _; rfl
  rw [hL, hR] at h1
  have hfac_pos : 0 < k.factorial := Nat.factorial_pos k
  have h2 : k.factorial * (n + k) ^ k ≤ k.factorial * (k ^ k * (n + k).choose k) := by
    linarith [show k ^ k * (k.factorial * (n + k).choose k) =
      k.factorial * (k ^ k * (n + k).choose k) by ring]
  exact Nat.le_of_mul_le_mul_left h2 hfac_pos

private lemma choose_le_pow_primeCounting {n k : ℕ} (hnk : 0 < n + k)
    (hsmall : ∀ p, p.Prime → p ∣ (n + k).choose k → p ≤ k) :
    (n + k).choose k ≤ (n + k) ^ Nat.primeCounting k := by
  have hne : (n + k).choose k ≠ 0 := (Nat.choose_pos (by omega)).ne'
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hne]
  rw [Finsupp.prod]
  have hsub : ((n + k).choose k).factorization.support ⊆ Nat.primesLE k := by
    intro p hp
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    rw [Nat.mem_primesLE]
    exact ⟨hsmall p hp.1 hp.2.1, hp.1⟩
  calc ∏ p ∈ ((n + k).choose k).factorization.support, p ^ ((n + k).choose k).factorization p
      ≤ ∏ p ∈ Nat.primesLE k, p ^ ((n + k).choose k).factorization p := by
        refine Finset.prod_le_prod_of_subset_of_one_le hsub fun p hp _ => ?_
        exact Nat.one_le_pow _ _ (Nat.prime_of_mem_primesLE hp).pos
    _ ≤ ∏ _ ∈ Nat.primesLE k, (n + k) := by
        refine Finset.prod_le_prod fun p _ => ?_
        exact Nat.pow_factorization_choose_le hnk
    _ = (n + k) ^ (Nat.primesLE k).card := by rw [Finset.prod_const]
    _ = (n + k) ^ Nat.primeCounting k := by
        congr 1
        rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range,
          Nat.primesLE_eq_filter_range]

private lemma choose_le_pow_sqrt_mul_primorial {n k : ℕ} (hnk : 0 < n + k)
    (hsmall : ∀ p, p.Prime → p ∣ (n + k).choose k → p ≤ k) :
    (n + k).choose k ≤ (n + k) ^ Nat.primeCounting (Nat.sqrt (n + k)) * primorial k := by
  have hne : (n + k).choose k ≠ 0 := (Nat.choose_pos (by omega)).ne'
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hne]
  rw [Finsupp.prod]
  have hsub : ((n + k).choose k).factorization.support ⊆ Nat.primesLE k := by
    intro p hp
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    rw [Nat.mem_primesLE]
    exact ⟨hsmall p hp.1 hp.2.1, hp.1⟩
  have h1 : ∏ p ∈ ((n + k).choose k).factorization.support, p ^ ((n + k).choose k).factorization p ≤
      ∏ p ∈ Nat.primesLE k, p ^ ((n + k).choose k).factorization p :=
    Finset.prod_le_prod_of_subset_of_one_le hsub fun p hp _ =>
      Nat.one_le_pow _ _ (Nat.prime_of_mem_primesLE hp).pos
  refine le_trans h1 ?_
  rw [← Finset.prod_filter_mul_prod_filter_not (Nat.primesLE k) (fun p => p ≤ Nat.sqrt (n + k))]
  refine Nat.mul_le_mul ?_ ?_
  · calc ∏ p ∈ (Nat.primesLE k).filter (fun p => p ≤ Nat.sqrt (n + k)),
            p ^ ((n + k).choose k).factorization p
        ≤ ∏ _ ∈ (Nat.primesLE k).filter (fun p => p ≤ Nat.sqrt (n + k)), (n + k) :=
          Finset.prod_le_prod fun p _ => Nat.pow_factorization_choose_le hnk
      _ ≤ ∏ _ ∈ Nat.primesLE (Nat.sqrt (n + k)), (n + k) := by
          refine Finset.prod_le_prod_of_subset_of_one_le ?_ fun _ _ _ => by omega
          intro p hp
          simp only [Finset.mem_filter, Nat.mem_primesLE] at hp ⊢
          exact ⟨hp.2, hp.1.2⟩
      _ = (n + k) ^ Nat.primeCounting (Nat.sqrt (n + k)) := by
          rw [Finset.prod_const, Nat.primeCounting, Nat.primeCounting',
            Nat.count_eq_card_filter_range, Nat.primesLE_eq_filter_range]
  · calc ∏ p ∈ (Nat.primesLE k).filter (fun p => ¬ p ≤ Nat.sqrt (n + k)),
            p ^ ((n + k).choose k).factorization p
        ≤ ∏ p ∈ (Nat.primesLE k).filter (fun p => ¬ p ≤ Nat.sqrt (n + k)), p := by
          refine Finset.prod_le_prod fun p hp => ?_
          simp only [Finset.mem_filter, not_le] at hp
          have hsq : n + k < p * p := by
            have hle : Nat.sqrt (n + k) + 1 ≤ p := hp.2
            have hlt : n + k < (Nat.sqrt (n + k) + 1) * (Nat.sqrt (n + k) + 1) := by
              simpa [sq] using Nat.lt_succ_sqrt (n + k)
            exact lt_of_lt_of_le hlt (Nat.mul_le_mul hle hle)
          have hle1 : ((n + k).choose k).factorization p ≤ 1 :=
            Nat.factorization_choose_le_one (by simpa [sq] using hsq)
          calc p ^ ((n + k).choose k).factorization p ≤ p ^ 1 :=
                Nat.pow_le_pow_right (Nat.prime_of_mem_primesLE hp.1).pos hle1
            _ = p := pow_one p
      _ ≤ ∏ p ∈ Nat.primesLE k, p :=
          Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _) fun p hp _ =>
            (Nat.prime_of_mem_primesLE hp).one_le
      _ = primorial k := (primorial_eq_prod_primesLE k).symm

/-- Structurally recursive balanced binary summation over `[lo, hi)` (reduces in `decide`!). -/
private def sumRangeFuel : ℕ → (ℕ → ℕ) → ℕ → ℕ → ℕ
  | 0, f, lo, hi => if lo < hi then f lo else 0
  | d + 1, f, lo, hi =>
    if hi ≤ lo then 0
    else if hi - lo = 1 then f lo
    else sumRangeFuel d f lo ((lo + hi) / 2) + sumRangeFuel d f ((lo + hi) / 2) hi

private lemma sumRangeFuel_eq_sum_Ico :
    ∀ (d : ℕ) (f : ℕ → ℕ) (lo hi : ℕ), hi - lo ≤ 2 ^ d →
      sumRangeFuel d f lo hi = ∑ x ∈ Finset.Ico lo hi, f x
  | 0, f, lo, hi, hlen => by
    unfold sumRangeFuel
    split_ifs with hlt
    · have heq : hi = lo + 1 := by omega
      subst heq; rw [Nat.Ico_succ_singleton, Finset.sum_singleton]
    · rw [Finset.Ico_eq_empty_of_le (by omega), Finset.sum_empty]
  | d + 1, f, lo, hi, hlen => by
    unfold sumRangeFuel
    split_ifs with hle h1
    · rw [Finset.Ico_eq_empty_of_le hle, Finset.sum_empty]
    · have heq : hi = lo + 1 := by omega
      subst heq; rw [Nat.Ico_succ_singleton, Finset.sum_singleton]
    · have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
      have hm1 : (lo + hi) / 2 - lo ≤ 2 ^ d := by omega
      have hm2 : hi - (lo + hi) / 2 ≤ 2 ^ d := by omega
      rw [sumRangeFuel_eq_sum_Ico d f lo ((lo + hi) / 2) hm1,
        sumRangeFuel_eq_sum_Ico d f ((lo + hi) / 2) hi hm2]
      exact Finset.sum_Ico_consecutive f (m := lo) (n := (lo + hi) / 2) (k := hi)
        (by omega) (by omega)

private def sumRange (f : ℕ → ℕ) (lo hi : ℕ) : ℕ := sumRangeFuel 16 f lo hi

private lemma sumRange_eq_sum_Ico {f : ℕ → ℕ} {lo hi : ℕ} (hlen : hi - lo ≤ 65536) :
    sumRange f lo hi = ∑ x ∈ Finset.Ico lo hi, f x :=
  sumRangeFuel_eq_sum_Ico 16 f lo hi (by omega)

private lemma primeCounting_lt_quarter_large {k : ℕ} (hk : 6500 ≤ k) :
    4 * Nat.primeCounting k < k := by
  have hk_real : (6500 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hpi := primeCounting_le_cheb (by linarith : (3000 : ℝ) ≤ (k : ℝ))
  rw [Nat.floor_natCast] at hpi
  have hlog_ge : 8.77 ≤ Real.log (k : ℝ) := by
    have h6480 : (2 : ℝ) ^ (4 : ℕ) * (3 : ℝ) ^ (4 : ℕ) * (5 : ℝ) ≤ 6500 := by norm_num
    have hl := Real.log_le_log (by norm_num) h6480
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow] at hl
    norm_num at hl
    have hlo : 8.77 ≤ Real.log 6500 := by
      linarith [Real.log_two_gt_d9, Real.log_three_gt_d9, Real.log_five_gt_d9]
    have hmono : Real.log 6500 ≤ Real.log (k : ℝ) := Real.log_le_log (by norm_num) hk_real
    linarith
  have hlog_le : Real.log (k : ℝ) ≤ 7.79 + (k : ℝ) / 6500 := by
    have h1 : Real.log ((k : ℝ) / 6500) ≤ (k : ℝ) / 6500 - 1 :=
      Real.log_le_sub_one_of_pos (by linarith)
    have hdiv : Real.log (k : ℝ) = Real.log 6500 + Real.log ((k : ℝ) / 6500) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      congr 1; field_simp
    have h6500 : Real.log 6500 ≤ 8.79 := by
      have h : (6500 : ℝ) ≤ (3 : ℝ) ^ (8 : ℕ) := by norm_num
      have hl := Real.log_le_log (by norm_num) h
      rw [Real.log_pow] at hl
      norm_num at hl
      linarith [Real.log_three_lt_d9]
    linarith
  have hd1 : (k : ℝ) / Real.log (k : ℝ) ≤ (100 / 877 : ℝ) * (k : ℝ) := by
    calc (k : ℝ) / Real.log (k : ℝ) ≤ (k : ℝ) / 8.77 :=
          div_le_div_of_nonneg_left (by linarith) (by norm_num) hlog_ge
      _ = (100 / 877 : ℝ) * (k : ℝ) := by ring
  have hd2 : (k : ℝ) / (Real.log (k : ℝ)) ^ 2 ≤ (10 / 769 : ℝ) * (k : ℝ) := by
    calc (k : ℝ) / (Real.log (k : ℝ)) ^ 2 ≤ (k : ℝ) / 76.9 :=
          div_le_div_of_nonneg_left (by linarith) (by norm_num) (by nlinarith only [hlog_ge])
      _ = (10 / 769 : ℝ) * (k : ℝ) := by ring
  have hring : (4 / 3 : ℝ) * (k : ℝ) / (Real.log (k : ℝ)) ^ 2 =
      (4 / 3 : ℝ) * ((k : ℝ) / (Real.log (k : ℝ)) ^ 2) := by ring
  rw [hring] at hpi
  have hreal : 4 * (Nat.primeCounting k : ℝ) < (k : ℝ) := by
    linarith only [hk_real, hpi, hlog_le, hd1, hd2]
  exact_mod_cast hreal

-- Fast sieve indicator for bounding primeCounting on [121, 6500]
private def isNotDivSmall3 (n : ℕ) : Bool :=
  n % 2 != 0 && n % 3 != 0 && n % 5 != 0 && n % 7 != 0 && n % 11 != 0 &&
  n % 13 != 0 && n % 17 != 0 && n % 19 != 0 && n % 23 != 0 && n % 29 != 0 &&
  n % 31 != 0 && n % 37 != 0 && n % 41 != 0 && n % 43 != 0 && n % 47 != 0 &&
  n % 53 != 0

private def isSmallPrime53 (n : ℕ) : Bool :=
  n == 2 || n == 3 || n == 5 || n == 7 || n == 11 || n == 13 || n == 17 || n == 19 ||
  n == 23 || n == 29 || n == 31 || n == 37 || n == 41 || n == 43 || n == 47 || n == 53

private def indSmall3 (n : ℕ) : ℕ :=
  if n ≤ 53 then (if isSmallPrime53 n then 1 else 0)
  else (if isNotDivSmall3 n then 1 else 0)

private lemma prime_implies_indSmall3_eq_one {p : ℕ} (hp : p.Prime) : indSmall3 p = 1 := by
  by_cases h53 : p ≤ 53
  · have hsp : isSmallPrime53 p = true := by
      have hcheck : ∀ m ≤ 53, m.Prime → isSmallPrime53 m = true := by decide
      exact hcheck p h53 hp
    simp [indSmall3, h53, hsp]
  · have hdvd : ∀ q : ℕ, q.Prime → q < p → p % q ≠ 0 := by
      intro q hq hqp hmod
      rcases hp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero hmod) with rfl | rfl
      · exact hq.ne_one rfl
      · omega
    have hnd : isNotDivSmall3 p = true := by
      unfold isNotDivSmall3
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
      refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · exact hdvd 2 (by norm_num) (by omega)
      · exact hdvd 3 (by norm_num) (by omega)
      · exact hdvd 5 (by norm_num) (by omega)
      · exact hdvd 7 (by norm_num) (by omega)
      · exact hdvd 11 (by norm_num) (by omega)
      · exact hdvd 13 (by norm_num) (by omega)
      · exact hdvd 17 (by norm_num) (by omega)
      · exact hdvd 19 (by norm_num) (by omega)
      · exact hdvd 23 (by norm_num) (by omega)
      · exact hdvd 29 (by norm_num) (by omega)
      · exact hdvd 31 (by norm_num) (by omega)
      · exact hdvd 37 (by norm_num) (by omega)
      · exact hdvd 41 (by norm_num) (by omega)
      · exact hdvd 43 (by norm_num) (by omega)
      · exact hdvd 47 (by norm_num) (by omega)
      · exact hdvd 53 (by norm_num) (by omega)
    simp [indSmall3, h53, hnd]

private lemma primeCounting_le_sumRange_indSmall3 {n : ℕ} (hn : n < 65536) :
    Nat.primeCounting n ≤ sumRange indSmall3 0 (n + 1) := by
  rw [sumRange_eq_sum_Ico (by omega), Nat.primeCounting, Nat.primeCounting',
    Nat.count_eq_card_filter_range, ← Nat.Ico_zero_eq_range, Finset.card_filter]
  refine Finset.sum_le_sum fun m _ => ?_
  split_ifs with hp
  · rw [prime_implies_indSmall3_eq_one hp]
  · exact Nat.zero_le _

-- 17 checkpoints verifying 4 * π(m) < m on [121, 6500] via balanced binary sumRange!
private def quarterCheckpoints : List (ℕ × ℕ) :=
  [(121, 126), (127, 130), (131, 136), (137, 148), (149, 162), (163, 178),
   (179, 196), (197, 228), (229, 270), (271, 336), (337, 438), (439, 600),
   (601, 876), (877, 1372), (1373, 2310), (2311, 4158), (4159, 6500)]

private def checkQuarterList (acc prevEnd : ℕ) : List (ℕ × ℕ) → Bool
  | [] => prevEnd == 6500
  | (lo, hi) :: rest =>
    let acc' := acc + sumRange indSmall3 (prevEnd + 1) (hi + 1)
    (lo == prevEnd + 1) && (lo ≤ hi) && (hi ≤ 6500) && (4 * acc' < lo) && checkQuarterList acc' hi rest

private lemma checkQuarterList_sound (acc prevEnd : ℕ) (L : List (ℕ × ℕ))
    (hprev : prevEnd ≤ 6500)
    (hacc : sumRange indSmall3 0 (prevEnd + 1) = acc)
    (h : checkQuarterList acc prevEnd L = true) :
    ∀ m, prevEnd < m → m ≤ 6500 → 4 * Nat.primeCounting m < m := by
  induction L generalizing acc prevEnd with
  | nil =>
    simp only [checkQuarterList, beq_iff_eq] at h
    intro m hm1 hm2; omega
  | cons p rest ih =>
    rcases p with ⟨lo, hi⟩
    simp only [checkQuarterList, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨hlo, hlohi⟩, hhi6500⟩, h4⟩, hrest⟩
    have hacc' : sumRange indSmall3 0 (hi + 1) = acc + sumRange indSmall3 (prevEnd + 1) (hi + 1) := by
      rw [sumRange_eq_sum_Ico (by omega), ← hacc, sumRange_eq_sum_Ico (by omega),
        sumRange_eq_sum_Ico (by omega)]
      exact (Finset.sum_Ico_consecutive indSmall3 (Nat.zero_le _) (by omega)).symm
    intro m hm1 hm2
    by_cases hle : m ≤ hi
    · have hpi1 : Nat.primeCounting m ≤ Nat.primeCounting hi := Nat.monotone_primeCounting hle
      have hpi2 : Nat.primeCounting hi ≤ sumRange indSmall3 0 (hi + 1) :=
        primeCounting_le_sumRange_indSmall3 (by omega)
      omega
    · exact ih _ hi hhi6500 hacc' hrest m (by omega) hm2

private lemma checkQuarterList_ok :
    checkQuarterList (sumRange indSmall3 0 121) 120 quarterCheckpoints = true := by decide

private lemma primeCounting_lt_quarter {k : ℕ} (hk : 121 ≤ k) :
    4 * Nat.primeCounting k < k := by
  by_cases h6500 : 6500 ≤ k
  · exact primeCounting_lt_quarter_large h6500
  · push Not at h6500
    exact checkQuarterList_sound (sumRange indSmall3 0 121) 120 quarterCheckpoints (by omega) rfl
      checkQuarterList_ok k (by omega) (by omega)

private lemma log_choose_4k_lower {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) * Real.log (256 / 27 : ℝ) - 2 * Real.log (4 * (k : ℝ)) - 2 ≤
      Real.log (((4 * k).choose k : ℕ) : ℝ) := by
  have hmul : (4 * k).choose k * k.factorial * (3 * k).factorial = (4 * k).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show k ≤ 4 * k by omega)
    simpa [show 4 * k - k = 3 * k by omega] using h
  have hlog : Real.log (((4 * k).choose k : ℕ) : ℝ) =
      logFact (4 * (k : ℝ)) - logFact (k : ℝ) - logFact (3 * (k : ℝ)) := by
    have hcpos : (0 : ℝ) < (((4 * k).choose k : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    have hf1 : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hf3 : (0 : ℝ) < ((3 * k).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (3 * k)
    have hcast : (((4 * k).choose k : ℕ) : ℝ) * (k.factorial : ℝ) * ((3 * k).factorial : ℝ) =
        ((4 * k).factorial : ℝ) := by exact_mod_cast hmul
    have hlg := congrArg Real.log hcast
    rw [Real.log_mul (by positivity) hf3.ne', Real.log_mul hcpos.ne' hf1.ne'] at hlg
    have h4 : logFact (4 * (k : ℝ)) = Real.log ((4 * k).factorial : ℝ) := by
      have : (4 * (k : ℝ)) = ((4 * k : ℕ) : ℝ) := by push_cast; ring
      rw [this, logFact_eq_log_factorial]
    have h3 : logFact (3 * (k : ℝ)) = Real.log ((3 * k).factorial : ℝ) := by
      have : (3 * (k : ℝ)) = ((3 * k : ℕ) : ℝ) := by push_cast; ring
      rw [this, logFact_eq_log_factorial]
    rw [h4, h3, logFact_eq_log_factorial]
    linarith
  rw [hlog]
  have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h4l := logFact_nat_lower (4 * k) (by omega)
  have h1u := logFact_nat_upper k hk
  have h3u := logFact_nat_upper (3 * k) (by omega)
  have h4eq : ((4 * k : ℕ) : ℝ) = 4 * (k : ℝ) := by push_cast; ring
  have h3eq : ((3 * k : ℕ) : ℝ) = 3 * (k : ℝ) := by push_cast; ring
  rw [h4eq] at h4l; rw [h3eq] at h3u
  have hl4 : Real.log (4 * (k : ℝ)) = Real.log 4 + Real.log (k : ℝ) :=
    Real.log_mul (by norm_num) (by linarith)
  have hl3 : Real.log (3 * (k : ℝ)) = Real.log 3 + Real.log (k : ℝ) :=
    Real.log_mul (by norm_num) (by linarith)
  have hl256 : Real.log (256 / 27 : ℝ) = 4 * Real.log 4 - 3 * Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num)]
    have h1 : (256 : ℝ) = (4 : ℝ) ^ (4 : ℕ) := by norm_num
    have h2 : (27 : ℝ) = (3 : ℝ) ^ (3 : ℕ) := by norm_num
    rw [h1, h2, Real.log_pow, Real.log_pow]; norm_num
  have hlogk_le : Real.log (k : ℝ) ≤ Real.log (4 * (k : ℝ)) :=
    Real.log_le_log (by linarith) (by linarith)
  have hlog3k_le : Real.log (3 * (k : ℝ)) ≤ Real.log (4 * (k : ℝ)) :=
    Real.log_le_log (by linarith) (by linarith)
  rw [hl256]
  nlinarith only [h4l, h1u, h3u, hl4, hl3, hlogk_le, hlog3k_le]

private lemma choose_mono_left {a b k : ℕ} (hab : a ≤ b) :
    a.choose k ≤ b.choose k := by
  induction hab with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (Nat.choose_le_succ _ _)

private lemma sylvester_schur_mid {n k : ℕ} (hk : 121 ≤ k) (hn3k : 3 * k ≤ n)
    (hsmall : ∀ p, p.Prime → p ∣ (n + k).choose k → p ≤ k) : False := by
  by_cases hbig : k ^ 4 ≤ (n + k) ^ 3
  · have h1 := pow_le_pow_mul_choose n k
    have h2 := choose_le_pow_primeCounting (by omega) hsmall
    have h3 : (n + k) ^ k ≤ k ^ k * (n + k) ^ Nat.primeCounting k :=
      le_trans h1 (Nat.mul_le_mul_left _ h2)
    -- Cube both sides:
    have h4 : ((n + k) ^ k) ^ 3 ≤ (k ^ k * (n + k) ^ Nat.primeCounting k) ^ 3 :=
      Nat.pow_le_pow_left h3 3
    have h5 : (n + k) ^ (3 * k) ≤ (k ^ 3) ^ k * (n + k) ^ (3 * Nat.primeCounting k) := by
      simpa [mul_pow, ← pow_mul, mul_comm, mul_left_comm, mul_assoc] using h4
    -- Raise to 4th power to avoid fractions:
    -- (n+k)^(12k) <= (k^4)^(3k) * (n+k)^(12*pi(k)) <= (n+k)^(9k + 12*pi(k))
    have h6 : (n + k) ^ (12 * k) ≤ (k ^ 4) ^ (3 * k) * (n + k) ^ (12 * Nat.primeCounting k) := by
      have := Nat.pow_le_pow_left h5 4
      calc (n + k) ^ (12 * k) = ((n + k) ^ (3 * k)) ^ 4 := by rw [← pow_mul]; congr 1; ring
        _ ≤ ((k ^ 3) ^ k * (n + k) ^ (3 * Nat.primeCounting k)) ^ 4 := this
        _ = (k ^ 4) ^ (3 * k) * (n + k) ^ (12 * Nat.primeCounting k) := by
            rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]; ring
    have h7 : (k ^ 4) ^ (3 * k) ≤ ((n + k) ^ 3) ^ (3 * k) := Nat.pow_le_pow_left hbig (3 * k)
    have h8 : (n + k) ^ (12 * k) ≤ (n + k) ^ (9 * k + 12 * Nat.primeCounting k) := by
      calc (n + k) ^ (12 * k)
          ≤ ((n + k) ^ 3) ^ (3 * k) * (n + k) ^ (12 * Nat.primeCounting k) :=
            le_trans h6 (Nat.mul_le_mul_right _ h7)
        _ = (n + k) ^ (9 * k + 12 * Nat.primeCounting k) := by
            rw [← pow_mul, ← pow_add]; congr 1; omega
    have hpi := primeCounting_lt_quarter hk
    have hlt_exp : 9 * k + 12 * Nat.primeCounting k < 12 * k := by omega
    have hlt_pow : (n + k) ^ (9 * k + 12 * Nat.primeCounting k) < (n + k) ^ (12 * k) :=
      Nat.pow_lt_pow_right (by omega) hlt_exp
    omega
  · push Not at hbig
    -- Now 4*k ≤ n + k and (n + k)^3 < k^4
    have hch_ge : (4 * k).choose k ≤ (n + k).choose k := choose_mono_left (by omega)
    have hch_ub := choose_le_pow_sqrt_mul_primorial (by omega) hsmall
    have hcomb : (4 * k).choose k ≤ (n + k) ^ Nat.primeCounting (Nat.sqrt (n + k)) * primorial k :=
      le_trans hch_ge hch_ub
    have hcast : (((4 * k).choose k : ℕ) : ℝ) ≤
        ((n + k : ℕ) : ℝ) ^ Nat.primeCounting (Nat.sqrt (n + k)) * (primorial k : ℝ) := by
      exact_mod_cast hcomb
    have hlog_ub : Real.log (((4 * k).choose k : ℕ) : ℝ) ≤
        (Nat.primeCounting (Nat.sqrt (n + k)) : ℝ) * Real.log ((n + k : ℕ) : ℝ) +
          Chebyshev.theta (k : ℝ) := by
      have h1 := Real.log_le_log (by exact_mod_cast Nat.choose_pos (by omega : k ≤ 4 * k)) hcast
      have hprim_ne : (primorial k : ℝ) ≠ 0 := by exact_mod_cast (primorial_pos k).ne'
      rw [Real.log_mul (by positivity) hprim_ne, Real.log_pow] at h1
      rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast]
      exact h1
    have hlog_lb := log_choose_4k_lower (by omega : 1 ≤ k)
    have hth := theta_le_cheb (by exact_mod_cast (by omega : 1 ≤ k) : (1 : ℝ) ≤ (k : ℝ))
    have h256 : (2.2493 : ℝ) < Real.log (256 / 27 : ℝ) := by
      rw [Real.log_div (by norm_num) (by norm_num)]
      have h1 : (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) := by norm_num
      have h2 : (27 : ℝ) = (3 : ℝ) ^ (3 : ℕ) := by norm_num
      rw [h1, h2, Real.log_pow, Real.log_pow]
      have := Real.log_two_gt_d9; have := Real.log_three_lt_d9
      norm_num; linarith
    have hk_r : (121 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hnk_r_pos : (0 : ℝ) < ((n + k : ℕ) : ℝ) := by positivity
    have hnk_lt_r : ((n + k : ℕ) : ℝ) ^ (3 : ℕ) < (k : ℝ) ^ (4 : ℕ) := by exact_mod_cast hbig
    have hlog_nk_lt : Real.log ((n + k : ℕ) : ℝ) ≤ (4 / 3 : ℝ) * Real.log (k : ℝ) := by
      have h1 := Real.log_le_log (by positivity) hnk_lt_r.le
      rw [Real.log_pow, Real.log_pow] at h1
      simp only [Nat.cast_ofNat] at h1
      linarith
    by_cases h360 : 360 ≤ k
    · -- Analytic case: k ≥ 360, use Mathlib's Chebyshev.pi_le_log4_mul_div!
      set y : ℝ := Real.sqrt ((n + k : ℕ) : ℝ)
      have hy_ge : 2 ≤ y := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        have : 4 ≤ n + k := by omega
        exact_mod_cast this
      have hy_gt1 : 1 < y := by linarith
      have hfl_eq : ⌊y⌋₊ = Nat.sqrt (n + k) := by
        symm
        rw [Nat.eq_iff_le_and_ge]
        constructor
        · refine Nat.le_floor ?_
          rw [Real.le_sqrt (by positivity) (by positivity)]
          exact_mod_cast (by simpa [sq] using Nat.sqrt_le (n + k) : (Nat.sqrt (n + k)) ^ 2 ≤ n + k)
        · by_contra hlt
          push Not at hlt
          have h1 : (Nat.sqrt (n + k) + 1 : ℕ) ≤ ⌊y⌋₊ := hlt
          have h2 : ((Nat.sqrt (n + k) + 1 : ℕ) : ℝ) ≤ y :=
            le_trans (by exact_mod_cast h1) (Nat.floor_le (by positivity))
          have h3 : ((Nat.sqrt (n + k) + 1 : ℕ) : ℝ) ^ 2 ≤ y ^ 2 := by nlinarith
          rw [Real.sq_sqrt (by positivity)] at h3
          have h4 : (Nat.sqrt (n + k) + 1) ^ 2 ≤ n + k := by exact_mod_cast h3
          have h5 := Nat.lt_succ_sqrt (n + k)
          nlinarith [sq (Nat.sqrt (n + k) + 1)]
      have hpi_y := Chebyshev.pi_le_log4_mul_div hy_gt1
      rw [hfl_eq] at hpi_y
      have hlog_y : Real.log y = (1 / 2 : ℝ) * Real.log ((n + k : ℕ) : ℝ) := by
        rw [Real.log_sqrt (by positivity)]; ring
      have hlog_sy : Real.log (Real.sqrt y) = (1 / 4 : ℝ) * Real.log ((n + k : ℕ) : ℝ) := by
        rw [Real.log_sqrt (by linarith), hlog_y]; ring
      rw [hlog_sy] at hpi_y
      have hlog_nk_pos : 0 < Real.log ((n + k : ℕ) : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < n + k))
      have hpi_mul : (Nat.primeCounting (Nat.sqrt (n + k)) : ℝ) * Real.log ((n + k : ℕ) : ℝ) ≤
          4 * Real.log 4 * y + Real.sqrt y * Real.log ((n + k : ℕ) : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right hpi_y hlog_nk_pos.le
        have hsimp : (Real.log 4 * y / ((1 / 4 : ℝ) * Real.log ((n + k : ℕ) : ℝ)) + Real.sqrt y) *
            Real.log ((n + k : ℕ) : ℝ) =
            4 * Real.log 4 * y + Real.sqrt y * Real.log ((n + k : ℕ) : ℝ) := by
          field_simp [hlog_nk_pos.ne']
        linarith
      have hy_le : y ≤ (k : ℝ) ^ ((2 / 3 : ℝ)) := by
        have h1 : y ^ (6 : ℕ) ≤ ((k : ℝ) ^ ((2 / 3 : ℝ))) ^ (6 : ℕ) := by
          have hy6 : y ^ (6 : ℕ) = ((n + k : ℕ) : ℝ) ^ (3 : ℕ) := by
            have : y ^ (6 : ℕ) = (y ^ (2 : ℕ)) ^ (3 : ℕ) := by ring
            rw [this, Real.sq_sqrt (by positivity)]
          have hk6 : ((k : ℝ) ^ ((2 / 3 : ℝ))) ^ (6 : ℕ) = (k : ℝ) ^ (4 : ℕ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
            norm_num
          rw [hy6, hk6]; exact hnk_lt_r.le
        exact le_of_pow_le_pow_left₀ (by norm_num : (6 : ℕ) ≠ 0) (by positivity) h1
      have hsy_le : Real.sqrt y ≤ (k : ℝ) ^ ((1 / 3 : ℝ)) := by
        have h1 : (Real.sqrt y) ^ (2 : ℕ) ≤ ((k : ℝ) ^ ((1 / 3 : ℝ))) ^ (2 : ℕ) := by
          rw [Real.sq_sqrt (by linarith), ← Real.rpow_natCast, ← Real.rpow_mul (by linarith),
            show (1 / 3 : ℝ) * ((2 : ℕ) : ℝ) = 2 / 3 by norm_num]
          exact hy_le
        exact le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) (by positivity) h1
      have hk360 : (360 : ℝ) ≤ (k : ℝ) := by exact_mod_cast h360
      set u : ℝ := (k : ℝ) ^ ((1 / 3 : ℝ))
      have hu_ge : (7.11 : ℝ) ≤ u := by
        have h1 : (7.11 : ℝ) ^ (3 : ℕ) ≤ u ^ (3 : ℕ) := by
          have hu3 : u ^ (3 : ℕ) = (k : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
          rw [hu3]; linarith [show (7.11 : ℝ) ^ (3 : ℕ) ≤ 360 by norm_num]
        exact le_of_pow_le_pow_left₀ (by norm_num : (3 : ℕ) ≠ 0) (by positivity) h1
      have hu3 : u ^ (3 : ℕ) = (k : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
      have hu2 : (k : ℝ) ^ ((2 / 3 : ℝ)) = u ^ (2 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
      have hlogk_sharp : Real.log (k : ℝ) ≤ 2.89 + 0.422 * u := by
        have h360_log : Real.log 360 ≤ 5.89 := by
          have h : (360 : ℝ) = (2 : ℝ) ^ (3 : ℕ) * (3 : ℝ) ^ (2 : ℕ) * (5 : ℝ) := by norm_num
          rw [h, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
            Real.log_pow, Real.log_pow]
          norm_num
          linarith [Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_lt_d9]
        have hle : (k : ℝ) ≤ 360 * (u / 7.11) ^ (3 : ℕ) := by
          have h359 : (7.11 : ℝ) ^ (3 : ℕ) ≤ 360 := by norm_num
          rw [div_pow, hu3, mul_div_assoc', le_div_iff₀ (by norm_num)]
          nlinarith only [hk360, h359]
        have h2 := Real.log_le_log (by linarith) hle
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h2
        simp only [Nat.cast_ofNat] at h2
        have h3 := Real.log_le_sub_one_of_pos (by positivity : 0 < u / 7.11)
        have h4 : 3 * (u / 7.11) ≤ 0.422 * u := by
          have : 3 * (u / 7.11) = (300 / 711 : ℝ) * u := by ring
          rw [this]; nlinarith only [hu_ge]
        linarith only [h2, h3, h4, h360_log]
      have hlog4_lt : Real.log 4 < 1.3863 := by
        rw [Real.log_four_eq]; linarith [Real.log_two_lt_d9]
      have hlog4k : Real.log (4 * (k : ℝ)) = Real.log 4 + Real.log (k : ℝ) :=
        Real.log_mul (by norm_num) (by linarith)
      have hlogk_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by linarith)
      have hlogk_sq : (Real.log (k : ℝ)) ^ 2 ≤ (2.89 + 0.422 * u) ^ 2 := by
        nlinarith only [hlogk_sharp, hlogk_nn]
      rw [hu2] at hy_le
      have hmain : (Nat.primeCounting (Nat.sqrt (n + k)) : ℝ) * Real.log ((n + k : ℕ) : ℝ) +
          Chebyshev.theta (k : ℝ) <
          (k : ℝ) * Real.log (256 / 27 : ℝ) - 2 * Real.log (4 * (k : ℝ)) - 2 := by
        have hA : 4 * Real.log 4 * y ≤ 5.5452 * u ^ 2 := by
          have hy_nn : 0 ≤ y := by linarith
          nlinarith only [hlog4_lt, hy_le, hy_nn]
        have hB : Real.sqrt y * Real.log ((n + k : ℕ) : ℝ) ≤ (4 / 3 : ℝ) * u * (2.89 + 0.422 * u) := by
          have hsy_nn : 0 ≤ Real.sqrt y := Real.sqrt_nonneg y
          have h1 : Real.sqrt y * Real.log ((n + k : ℕ) : ℝ) ≤ u * ((4 / 3 : ℝ) * Real.log (k : ℝ)) :=
            mul_le_mul hsy_le hlog_nk_lt hlog_nk_pos.le (by linarith)
          nlinarith only [h1, hlogk_sharp, hu_ge]
        have hC : (k : ℝ) * Real.log (256 / 27 : ℝ) ≥ 2.2493 * u ^ 3 := by
          rw [← hu3]; nlinarith only [h256, hk360, hu3]
        have hD : 1.1437 * u ^ 3 > 5.5452 * u ^ 2 + (4 / 3 : ℝ) * u * (2.89 + 0.422 * u) +
            1.4 * (2.89 + 0.422 * u) ^ 2 + 2 * (1.3863 + (2.89 + 0.422 * u)) + 2 := by
          have hexp : 5.5452 * u ^ 2 + (4 / 3 : ℝ) * u * (2.89 + 0.422 * u) +
              1.4 * (2.89 + 0.422 * u) ^ 2 + 2 * (1.3863 + (2.89 + 0.422 * u)) + 2 ≤
              6.36 * u ^ 2 + 8.12 * u + 22.3 := by
            have hpoly : 6.36 * u ^ 2 + 8.12 * u + 22.3 -
                (5.5452 * u ^ 2 + (4 / 3 : ℝ) * u * (2.89 + 0.422 * u) +
                1.4 * (2.89 + 0.422 * u) ^ 2 + 2 * (1.3863 + (2.89 + 0.422 * u)) + 2) =
                (6.36 - 5.5452 - 4 / 3 * 0.422 - 1.4 * 0.422 ^ 2) * u ^ 2 +
                (8.12 - 4 / 3 * 2.89 - 2.8 * 2.89 * 0.422 - 2 * 0.422) * u +
                (22.3 - 1.4 * 2.89 ^ 2 - 2 * (1.3863 + 2.89) - 2) := by ring
            have hu2_nn : 0 ≤ u ^ 2 := sq_nonneg u
            nlinarith only [hu_ge, hu2_nn, hpoly]
          have hu2_ge : 7.11 * u ≤ u ^ 2 := by nlinarith only [hu_ge]
          have hu3_ge : 7.11 * u ^ 2 ≤ u ^ 3 := by
            have hu2_nn : 0 ≤ u ^ 2 := sq_nonneg u
            have : u ^ 3 = u * u ^ 2 := by ring
            nlinarith only [hu_ge, hu2_nn, this]
          linarith only [hexp, hu_ge, hu2_ge, hu3_ge]
        nlinarith only [hpi_mul, hth, hA, hB, hC, hD, hlog4_lt, hlog4k, hlogk_sharp, hlogk_sq, hu3]
      linarith only [hlog_lb, hlog_ub, hmain]
    · -- Remaining band: 121 ≤ k < 360, split at 180!
      push Not at h360
      by_cases h180 : 180 ≤ k
      · have hnk_le : n + k ≤ 2551 := by
          by_contra hgt; push Not at hgt
          have : k ^ 4 < (n + k) ^ 3 := by
            have h1 : k ≤ 359 := by omega
            have h2 : k ^ 4 ≤ 359 ^ 4 := Nat.pow_le_pow_left h1 4
            have h3 : 2552 ^ 3 ≤ (n + k) ^ 3 := Nat.pow_le_pow_left hgt 3
            omega
          omega
        have hsqrt_le : Nat.sqrt (n + k) ≤ 50 := by
          by_contra hgt; push Not at hgt
          have hsq := Nat.sqrt_le (n + k)
          nlinarith
        have hpi_le : Nat.primeCounting (Nat.sqrt (n + k)) ≤ 15 :=
          le_trans (Nat.monotone_primeCounting hsqrt_le) (by decide : Nat.primeCounting 50 ≤ 15)
        have hpi_r : (Nat.primeCounting (Nat.sqrt (n + k)) : ℝ) ≤ 15 := by exact_mod_cast hpi_le
        have hlog_k_le : Real.log (k : ℝ) ≤ 5.89 := by
          have h : (k : ℝ) ≤ (2 : ℝ) ^ (3 : ℕ) * (3 : ℝ) ^ (2 : ℕ) * (5 : ℝ) := by
            have : (k : ℝ) ≤ 360 := by exact_mod_cast (by omega : k ≤ 360)
            linarith
          have h1 := Real.log_le_log (by linarith) h
          rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
            Real.log_pow, Real.log_pow] at h1
          norm_num at h1
          linarith [Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_lt_d9]
        have hlog4 : Real.log 4 < 1.3863 := by rw [Real.log_four_eq]; linarith [Real.log_two_lt_d9]
        have hlog4k : Real.log (4 * (k : ℝ)) = Real.log 4 + Real.log (k : ℝ) :=
          Real.log_mul (by norm_num) (by linarith)
        have hlog_k_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by linarith)
        have hlog_nk_nn : 0 ≤ Real.log ((n + k : ℕ) : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n + k))
        have hk180 : (180 : ℝ) ≤ (k : ℝ) := by exact_mod_cast h180
        nlinarith only [hlog_lb, hlog_ub, hth, h256, hpi_r, hlog_nk_lt, hlog_k_le, hlog_k_nn,
          hlog_nk_nn, hlog4, hlog4k, hk180]
      · push Not at h180
        have hnk_le : n + k ≤ 1014 := by
          by_contra hgt; push Not at hgt
          have : k ^ 4 < (n + k) ^ 3 := by
            have h1 : k ≤ 179 := by omega
            have h2 : k ^ 4 ≤ 179 ^ 4 := Nat.pow_le_pow_left h1 4
            have h3 : 1015 ^ 3 ≤ (n + k) ^ 3 := Nat.pow_le_pow_left hgt 3
            omega
          omega
        have hsqrt_le : Nat.sqrt (n + k) ≤ 31 := by
          by_contra hgt; push Not at hgt
          have hsq := Nat.sqrt_le (n + k)
          nlinarith
        have hpi_le : Nat.primeCounting (Nat.sqrt (n + k)) ≤ 11 :=
          le_trans (Nat.monotone_primeCounting hsqrt_le) (by decide : Nat.primeCounting 31 ≤ 11)
        have hpi_r : (Nat.primeCounting (Nat.sqrt (n + k)) : ℝ) ≤ 11 := by exact_mod_cast hpi_le
        have hlog_k_le : Real.log (k : ℝ) ≤ 5.20 := by
          have h : (k : ℝ) ≤ (2 : ℝ) ^ (2 : ℕ) * (3 : ℝ) ^ (2 : ℕ) * (5 : ℝ) := by
            have : (k : ℝ) ≤ 180 := by exact_mod_cast (by omega : k ≤ 180)
            linarith
          have h1 := Real.log_le_log (by linarith) h
          rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
            Real.log_pow, Real.log_pow] at h1
          norm_num at h1
          linarith [Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_lt_d9]
        have hlog4 : Real.log 4 < 1.3863 := by rw [Real.log_four_eq]; linarith [Real.log_two_lt_d9]
        have hlog4k : Real.log (4 * (k : ℝ)) = Real.log 4 + Real.log (k : ℝ) :=
          Real.log_mul (by norm_num) (by linarith)
        have hlog_k_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by linarith)
        have hlog_nk_nn : 0 ≤ Real.log ((n + k : ℕ) : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n + k))
        nlinarith only [hlog_lb, hlog_ub, hth, h256, hpi_r, hlog_nk_lt, hlog_k_le, hlog_k_nn,
          hlog_nk_nn, hlog4, hlog4k, hk_r]

-- Small-k helpers for Sylvester-Schur (fast, zero maxRecDepth!)
private lemma primeCounting_le_self' (k : ℕ) : Nat.primeCounting k ≤ k := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  have hsub : (Finset.range (k + 1)).filter Nat.Prime ⊆ Finset.Icc 1 k := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hp ⊢
    exact ⟨hp.2.one_le, by omega⟩
  exact le_trans (Finset.card_le_card hsub) (by simp)

private lemma ss_small_n_lt_10 :
    ∀ n < 10, ∀ k ≤ n, 1 ≤ k → ∃ p ∈ Icc (k + 1) (n + k), p.Prime ∧
      p ∣ ∏ m ∈ Icc (n + 1) (n + k), m := by decide

/-- Fast primality check for `p < 961 = 31^2` (recursion depth ≤ 31, zero maxRecDepth!). -/
private def isPrimeLt961 (p : ℕ) : Bool :=
  2 ≤ p && p < 961 && (List.range' 2 29).all (fun d => p < d * d || p % d != 0)

private lemma prime_of_isPrimeLt961 {p : ℕ} (h : isPrimeLt961 p = true) : p.Prime := by
  simp only [isPrimeLt961, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  rcases h with ⟨⟨hp2, hp961⟩, hall⟩
  rw [Nat.prime_def_lt']
  refine ⟨hp2, fun d hd2 hdp hdvd => ?_⟩
  -- WLOG d ≤ 30 (otherwise p / d < d, and (p/d) * (p/d) < p, so p/d ≤ 30!)
  by_cases hd30 : d ≤ 30
  · have hmem : d ∈ List.range' 2 29 := List.mem_range'.mpr ⟨d - 2, by omega, by omega⟩
    rcases hall d hmem with hlt | hmod
    · have hq : p / d ≥ 2 := by
        obtain ⟨q, rfl⟩ := hdvd
        have hq2 : 2 ≤ q := by nlinarith
        simpa [Nat.mul_div_cancel_left _ (by omega : 0 < d)] using hq2
      have hq_le : p / d ≤ 30 := by
        have h1 : d * (p / d) = p := Nat.mul_div_cancel' hdvd
        by_contra hgt; push Not at hgt
        have : p / d * (p / d) ≤ p := by nlinarith
        nlinarith
      have hq_sq : (p / d) * (p / d) ≤ p := by
        have h1 : d * (p / d) = p := Nat.mul_div_cancel' hdvd
        nlinarith
      have hq_mem : p / d ∈ List.range' 2 29 := List.mem_range'.mpr ⟨p / d - 2, by omega, by omega⟩
      rcases hall (p / d) hq_mem with hqlt | hqmod
      · omega
      · exact hqmod (Nat.mod_eq_zero_of_dvd (Nat.div_dvd_of_dvd hdvd))
    · exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
  · have hq_dvd : p / d ∣ p := Nat.div_dvd_of_dvd hdvd
    have h1 : d * (p / d) = p := Nat.mul_div_cancel' hdvd
    have hq_ge2 : 2 ≤ p / d := by
      by_contra hlt; push Not at hlt
      interval_cases (p / d) <;> nlinarith
    have hq_le30 : p / d ≤ 30 := by nlinarith
    have hq_sq : (p / d) * (p / d) ≤ p := by nlinarith
    have hq_mem : p / d ∈ List.range' 2 29 := List.mem_range'.mpr ⟨p / d - 2, by omega, by omega⟩
    rcases hall (p / d) hq_mem with hqlt | hqmod
    · omega
    · exact hqmod (Nat.mod_eq_zero_of_dvd hq_dvd)

-- 59-prime chain with gaps ≤ 18 covering all n < 880!
private def ssPrimeChain : List ℕ :=
  [2, 17, 31, 47, 61, 79, 97, 113, 131, 149, 167, 181, 199, 211, 229, 241, 257, 271, 283,
   293, 311, 317, 331, 349, 367, 383, 401, 419, 433, 449, 467, 479, 491, 509, 523, 541,
   557, 571, 587, 601, 619, 631, 647, 661, 677, 691, 709, 727, 743, 761, 773, 787, 797,
   811, 829, 839, 857, 863, 881]

private def checkPrimeChainGap (prev : ℕ) : List ℕ → Bool
  | [] => 880 < prev
  | p :: rest => isPrimeLt961 p && (p ≤ prev + 18) && checkPrimeChainGap p rest

private lemma checkPrimeChainGap_sound (prev : ℕ) (L : List ℕ)
    (h : checkPrimeChainGap prev L = true) :
    ∀ n, prev ≤ n → n < 880 → ∃ p ∈ Icc (n + 1) (n + 18), p.Prime := by
  induction L generalizing prev with
  | nil =>
    simp only [checkPrimeChainGap, decide_eq_true_eq] at h
    intro n hn1 hn2; omega
  | cons p rest ih =>
    simp only [checkPrimeChainGap, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨hp, hgap⟩, hrest⟩
    intro n hn1 hn2
    by_cases hnp : n < p
    · exact ⟨p, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, prime_of_isPrimeLt961 hp⟩
    · exact ih p hrest n (by omega) hn2

private lemma ssPrimeChain_ok : checkPrimeChainGap 0 ssPrimeChain = true := by decide

private lemma ss_gap_880 {n : ℕ} (hn : n < 880) :
    ∃ p ∈ Icc (n + 1) (n + 18), p.Prime :=
  checkPrimeChainGap_sound 0 ssPrimeChain ssPrimeChain_ok n (Nat.zero_le n) hn

-- Fast small-k check for k ∈ [2, 17], 3*k ≤ n < 130 using quotient witness (n + k)/p > n/p!
private def smallPrimes148 : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
   83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139]

private lemma smallPrimes148_check : smallPrimes148.all isPrimeLt961 = true := by decide

private lemma smallPrimes148_prime : ∀ p ∈ smallPrimes148, p.Prime := fun p hp =>
  prime_of_isPrimeLt961 (List.all_eq_true.mp smallPrimes148_check p hp)

private def checkSS17RowFuel : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, k, lo, hi => if lo < hi then smallPrimes148.any (fun p => k < p && lo / p < (lo + k) / p) else true
  | d + 1, k, lo, hi =>
    if hi ≤ lo then true
    else if hi - lo = 1 then smallPrimes148.any (fun p => k < p && lo / p < (lo + k) / p)
    else checkSS17RowFuel d k lo ((lo + hi) / 2) && checkSS17RowFuel d k ((lo + hi) / 2) hi

private lemma checkSS17RowFuel_sound :
    ∀ (d k lo hi : ℕ), hi - lo ≤ 2 ^ d → checkSS17RowFuel d k lo hi = true →
      ∀ n, lo ≤ n → n < hi → ∃ p ∈ smallPrimes148, k < p ∧ n / p < (n + k) / p
  | 0, k, lo, hi, hlen, h => by
    unfold checkSS17RowFuel at h
    split_ifs at h with hlt
    · intro n hn1 hn2
      have rfl_n : n = lo := by omega
      subst rfl_n
      simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      exact h
    · intro n hn1 hn2; omega
  | d + 1, k, lo, hi, hlen, h => by
    unfold checkSS17RowFuel at h
    split_ifs at h with hle h1
    · intro n hn1 hn2; omega
    · intro n hn1 hn2
      have rfl_n : n = lo := by omega
      subst rfl_n
      simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      exact h
    · simp only [Bool.and_eq_true] at h
      have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
      intro n hn1 hn2
      by_cases hnm : n < (lo + hi) / 2
      · exact checkSS17RowFuel_sound d k lo ((lo + hi) / 2) (by omega) h.1 n hn1 hnm
      · exact checkSS17RowFuel_sound d k ((lo + hi) / 2) hi (by omega) h.2 n (by omega) hn2

private lemma checkSS17_all :
    (List.range' 2 16).all (fun k => checkSS17RowFuel 8 k (3 * k) 130) = true := by decide

private lemma ss_small_k_17 {k n : ℕ} (hk1 : 2 ≤ k) (hk2 : k ≤ 17)
    (hn1 : 3 * k ≤ n) (hn2 : n < 130) :
    ∃ p, k < p ∧ p.Prime ∧ p ∣ ∏ m ∈ Icc (n + 1) (n + k), m := by
  have hk_mem : k ∈ List.range' 2 16 := List.mem_range'.mpr ⟨k - 2, by omega, by omega⟩
  have hrow := (List.all_eq_true.mp checkSS17_all) k hk_mem
  obtain ⟨p, hp_mem, hkp, hdiv⟩ :=
    checkSS17RowFuel_sound 8 k (3 * k) 130 (by norm_num; omega) hrow n hn1 hn2
  have hp := smallPrimes148_prime p hp_mem
  set m := ((n + k) / p) * p
  have hm_gt : n < m := by
    have h1 : n / p + 1 ≤ (n + k) / p := hdiv
    have h2 : n < (n / p + 1) * p := by
      have := Nat.div_add_mod n p
      have := Nat.mod_lt n hp.pos
      nlinarith
    have h3 : (n / p + 1) * p ≤ m := Nat.mul_le_mul_right p h1
    omega
  have hm_le : m ≤ n + k := Nat.div_mul_le_self (n + k) p
  exact ⟨p, hkp, hp, dvd_trans (dvd_mul_left p _)
    (Finset.dvd_prod_of_mem _ (Finset.mem_Icc.mpr ⟨by omega, hm_le⟩))⟩

private lemma ss_pow_bound_17 :
    ∀ k ∈ Icc 2 17, k ^ k < 130 ^ (k - Nat.primeCounting k) := by decide

private lemma ss_pi_74_120 :
    ∀ k ∈ List.range' 74 47, 7 * sumRange indSmall3 0 (k + 1) ≤ 2 * k := by decide

private lemma ss_pi_33_73 :
    ∀ k ∈ List.range' 33 41, 3 * sumRange indSmall3 0 (k + 1) ≤ k := by decide

private lemma ss_pi_18_32 :
    ∀ k ∈ List.range' 18 15, 9 * sumRange indSmall3 0 (k + 1) ≤ 4 * k := by decide

private lemma ss_pow_bound_120 {k : ℕ} (hk1 : 18 ≤ k) (hk2 : k ≤ 120) :
    k ^ k < 880 ^ (k - Nat.primeCounting k) := by
  have hpi_ub := primeCounting_le_sumRange_indSmall3 (by omega : k < 65536)
  have hpi_le := primeCounting_le_self' k
  by_cases h74 : 74 ≤ k
  · have hpi := ss_pi_74_120 k (List.mem_range'.mpr ⟨k - 74, by omega, by omega⟩)
    have h7 : k ^ 7 < 880 ^ 5 := by
      calc k ^ 7 ≤ 120 ^ 7 := Nat.pow_le_pow_left hk2 7
        _ < 880 ^ 5 := by norm_num
    have hpow : (k ^ k) ^ 7 < (880 ^ (k - Nat.primeCounting k)) ^ 7 := by
      calc (k ^ k) ^ 7 = (k ^ 7) ^ k := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ < (880 ^ 5) ^ k := Nat.pow_lt_pow_left h7 (by omega)
        _ = 880 ^ (5 * k) := by rw [← pow_mul]
        _ ≤ 880 ^ ((k - Nat.primeCounting k) * 7) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = (880 ^ (k - Nat.primeCounting k)) ^ 7 := by rw [pow_mul]
    by_contra hge; push Not at hge
    have := Nat.pow_le_pow_left hge 7; omega
  · by_cases h33 : 33 ≤ k
    · have hpi := ss_pi_33_73 k (List.mem_range'.mpr ⟨k - 33, by omega, by omega⟩)
      have h3 : k ^ 3 < 880 ^ 2 := by
        calc k ^ 3 ≤ 73 ^ 3 := Nat.pow_le_pow_left (by omega) 3
          _ < 880 ^ 2 := by norm_num
      have hpow : (k ^ k) ^ 3 < (880 ^ (k - Nat.primeCounting k)) ^ 3 := by
        calc (k ^ k) ^ 3 = (k ^ 3) ^ k := by rw [← pow_mul, ← pow_mul, mul_comm]
          _ < (880 ^ 2) ^ k := Nat.pow_lt_pow_left h3 (by omega)
          _ = 880 ^ (2 * k) := by rw [← pow_mul]
          _ ≤ 880 ^ ((k - Nat.primeCounting k) * 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
          _ = (880 ^ (k - Nat.primeCounting k)) ^ 3 := by rw [pow_mul]
      by_contra hge; push Not at hge
      have := Nat.pow_le_pow_left hge 3; omega
    · have hpi := ss_pi_18_32 k (List.mem_range'.mpr ⟨k - 18, by omega, by omega⟩)
      have h9 : k ^ 9 < 880 ^ 5 := by
        calc k ^ 9 ≤ 32 ^ 9 := Nat.pow_le_pow_left (by omega) 9
          _ < 880 ^ 5 := by norm_num
      have hpow : (k ^ k) ^ 9 < (880 ^ (k - Nat.primeCounting k)) ^ 9 := by
        calc (k ^ k) ^ 9 = (k ^ 9) ^ k := by rw [← pow_mul, ← pow_mul, mul_comm]
          _ < (880 ^ 5) ^ k := Nat.pow_lt_pow_left h9 (by omega)
          _ = 880 ^ (5 * k) := by rw [← pow_mul]
          _ ≤ 880 ^ ((k - Nat.primeCounting k) * 9) := Nat.pow_le_pow_right (by norm_num) (by omega)
          _ = (880 ^ (k - Nat.primeCounting k)) ^ 9 := by rw [pow_mul]
      by_contra hge; push Not at hge
      have := Nat.pow_le_pow_left hge 9; omega

/-- Sylvester–Schur Theorem: for `1 ≤ k ≤ n`, the product of `k` consecutive integers
`∏ m ∈ Icc (n + 1) (n + k), m` has a prime factor `p > k`. -/
private theorem sylvester_schur {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∃ p, k < p ∧ p.Prime ∧ p ∣ ∏ m ∈ Icc (n + 1) (n + k), m := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (show n + 1 ≠ 1 by omega)
    exact ⟨p, hp.one_lt, hp, by simpa using hpdvd⟩
  by_cases hn3k : n < 3 * k
  · by_cases hn10 : 10 ≤ n
    · obtain ⟨p, hp, hnp, hp43⟩ := exists_prime_in_four_thirds hn10
      have hple : p ≤ n + k := by omega
      exact ⟨p, by omega, hp, Finset.dvd_prod_of_mem _ (Finset.mem_Icc.mpr ⟨by omega, hple⟩)⟩
    · push Not at hn10
      obtain ⟨p, hp_mem, hp, hpdvd⟩ := ss_small_n_lt_10 n hn10 k hkn hk
      exact ⟨p, by have := (Finset.mem_Icc.mp hp_mem).1; omega, hp, hpdvd⟩
  · push Not at hn3k
    by_contra hno
    push Not at hno
    have hsmall : ∀ p, p.Prime → p ∣ (n + k).choose k → p ≤ k := by
      intro p hp hpdvd
      by_contra hgt; push Not at hgt
      have hdvd_prod : p ∣ ∏ m ∈ Icc (n + 1) (n + k), m := by
        rw [← factorial_mul_choose_eq_prod_Icc]
        exact dvd_mul_of_dvd_right hpdvd _
      exact hno p hgt hp hdvd_prod
    have hpow := pow_le_pow_mul_choose n k
    have hch := choose_le_pow_primeCounting (by omega) hsmall
    have hkey : (n + k) ^ k ≤ k ^ k * (n + k) ^ Nat.primeCounting k :=
      le_trans hpow (Nat.mul_le_mul_left _ hch)
    by_cases hk121 : 121 ≤ k
    · exact sylvester_schur_mid hk121 hn3k hsmall
    · push Not at hk121
      by_cases hk18 : 18 ≤ k
      · by_cases hnk880 : 880 ≤ n + k
        · have hpi_le : Nat.primeCounting k ≤ k := primeCounting_le_self' k
          have hlt := ss_pow_bound_120 hk18 (by omega)
          have h1 : k ^ k < (n + k) ^ (k - Nat.primeCounting k) :=
            lt_of_lt_of_le hlt (Nat.pow_le_pow_left hnk880 _)
          have h2 : k ^ k * (n + k) ^ Nat.primeCounting k <
              (n + k) ^ (k - Nat.primeCounting k) * (n + k) ^ Nat.primeCounting k :=
            Nat.mul_lt_mul_of_pos_right h1 (Nat.pow_pos (by omega))
          rw [← pow_add, Nat.sub_add_cancel hpi_le] at h2
          omega
        · push Not at hnk880
          obtain ⟨p, hp_mem, hp⟩ := ss_gap_880 (by omega : n < 880)
          have hp_icc := Finset.mem_Icc.mp hp_mem
          have hple : p ≤ n + k := by omega
          exact hno p (by omega) hp
            (Finset.dvd_prod_of_mem _ (Finset.mem_Icc.mpr ⟨hp_icc.1, hple⟩))
      · push Not at hk18
        by_cases hnk130 : 130 ≤ n + k
        · have hpi_le : Nat.primeCounting k ≤ k := primeCounting_le_self' k
          have hlt := ss_pow_bound_17 k (Finset.mem_Icc.mpr ⟨hk2, by omega⟩)
          have h1 : k ^ k < (n + k) ^ (k - Nat.primeCounting k) :=
            lt_of_lt_of_le hlt (Nat.pow_le_pow_left hnk130 _)
          have h2 : k ^ k * (n + k) ^ Nat.primeCounting k <
              (n + k) ^ (k - Nat.primeCounting k) * (n + k) ^ Nat.primeCounting k :=
            Nat.mul_lt_mul_of_pos_right h1 (Nat.pow_pos (by omega))
          rw [← pow_add, Nat.sub_add_cancel hpi_le] at h2
          omega
        · push Not at hnk130
          obtain ⟨p, hkp, hp, hpdvd⟩ := ss_small_k_17 hk2 (by omega) hn3k (by omega)
          exact hno p hkp hp hpdvd

/-!
### Erdős–Selfridge Counterexample Structure, Lemma 1, Super-Lemma 1, and Lemma 2
-/

private structure ESCounterexample where
  k : ℕ
  l : ℕ
  n : ℕ
  hk : 3 ≤ k
  hl : l.Prime
  hnp : nextPrime k ≤ n + k
  hdiv : ∀ p, k ≤ p → p.Prime → l ∣ Nat.factorization (∏ m ∈ Icc (n + 1) (n + k), m) p

private lemma ESCounterexample.hl2 (E : ESCounterexample) : 2 ≤ E.l := E.hl.two_le

/-- A prime `p ≥ k` divides at most one element of `Icc (n + 1) (n + k)`. -/
private lemma prime_ge_k_unique_dvd {k n p a b : ℕ} (hkp : k ≤ p)
    (ha : a ∈ Icc (n + 1) (n + k)) (hb : b ∈ Icc (n + 1) (n + k))
    (hpa : p ∣ a) (hpb : p ∣ b) : a = b := by
  have ha' := Finset.mem_Icc.mp ha
  have hb' := Finset.mem_Icc.mp hb
  rcases le_total a b with hab | hba
  · have hdvd : p ∣ b - a := Nat.dvd_sub hpb hpa
    by_cases heq : b - a = 0
    · omega
    · have hle : p ≤ b - a := Nat.le_of_dvd (by omega) hdvd
      omega
  · have hdvd : p ∣ a - b := Nat.dvd_sub hpa hpb
    by_cases heq : a - b = 0
    · omega
    · have hle : p ≤ a - b := Nat.le_of_dvd (by omega) hdvd
      omega

private lemma ESCounterexample.factorization_dvd_each (E : ESCounterexample) {m p : ℕ}
    (hm : m ∈ Icc (E.n + 1) (E.n + E.k)) (hkp : E.k ≤ p) (hp : p.Prime) :
    E.l ∣ m.factorization p := by
  by_cases hpm : p ∣ m
  · have hprod_ne : ∏ x ∈ Icc (E.n + 1) (E.n + E.k), x ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro x hx; have := (Finset.mem_Icc.mp hx).1; omega
    have hfact_prod :
        Nat.factorization (∏ x ∈ Icc (E.n + 1) (E.n + E.k), x) p =
          ∑ x ∈ Icc (E.n + 1) (E.n + E.k), x.factorization p := by
      rw [Nat.factorization_prod (fun x hx => by have := (Finset.mem_Icc.mp hx).1; omega)]
      simp
    have hsingle : ∑ x ∈ Icc (E.n + 1) (E.n + E.k), x.factorization p = m.factorization p := by
      rw [Finset.sum_eq_single m]
      · intro x hx hxm
        by_contra hne
        have hpx : p ∣ x := (hp.dvd_iff_one_le_factorization (by
          have := (Finset.mem_Icc.mp hx).1; omega)).mpr (by omega)
        exact hxm (prime_ge_k_unique_dvd hkp hx hm hpx hpm)
      · intro hnot; exact absurd hm hnot
    rw [← hsingle, ← hfact_prod]
    exact E.hdiv p hkp hp
  · have h0 : m.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpm
    rw [h0]; exact dvd_zero _

/-- Lemma 1 (Erdős–Selfridge): `n + k ≥ (k + 1)^l`, and hence `n + 1 > k^l`. -/
private lemma ESCounterexample.nk_ge_succ_pow (E : ESCounterexample) :
    (E.k + 1) ^ E.l ≤ E.n + E.k := by
  have hk_le_n : E.k ≤ E.n := by
    by_contra hlt; push Not at hlt
    set p := nextPrime E.k
    have hp_spec := Nat.find_spec (Nat.exists_infinite_primes E.k)
    have hkp : E.k ≤ p := hp_spec.1
    have hp : p.Prime := hp_spec.2
    have hp_mem : p ∈ Icc (E.n + 1) (E.n + E.k) := Finset.mem_Icc.mpr ⟨by omega, E.hnp⟩
    have hdvd : E.l ∣ p.factorization p := E.factorization_dvd_each hp_mem hkp hp
    rw [hp.factorization_self] at hdvd
    have := Nat.le_of_dvd (by omega) hdvd
    have := E.hl2; omega
  obtain ⟨p, hkp, hp, hpdvd⟩ := sylvester_schur (by have := E.hk; omega) hk_le_n
  have hprod_pos : ∏ m ∈ Icc (E.n + 1) (E.n + E.k), m ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]; intro m hm; have := (Finset.mem_Icc.mp hm).1; omega
  obtain ⟨m, hm, hpm⟩ := hp.prime.exists_mem_finset_dvd hpdvd
  have hm_pos : 0 < m := by have := (Finset.mem_Icc.mp hm).1; omega
  have h1le : 1 ≤ m.factorization p :=
    (hp.dvd_iff_one_le_factorization hm_pos.ne').mp hpm
  have hldvd : E.l ∣ m.factorization p := E.factorization_dvd_each hm (by omega) hp
  have hle_exp : E.l ≤ m.factorization p := Nat.le_of_dvd (by omega) hldvd
  have hpow_dvd : p ^ E.l ∣ m :=
    dvd_trans (Nat.pow_dvd_pow p hle_exp) (Nat.ordProj_dvd m p)
  have hpow_le : p ^ E.l ≤ m := Nat.le_of_dvd hm_pos hpow_dvd
  have hkp1 : E.k + 1 ≤ p := hkp
  calc (E.k + 1) ^ E.l ≤ p ^ E.l := Nat.pow_le_pow_left hkp1 E.l
    _ ≤ m := hpow_le
    _ ≤ E.n + E.k := (Finset.mem_Icc.mp hm).2

private lemma ESCounterexample.n_add_one_gt_pow (E : ESCounterexample) :
    E.k ^ E.l < E.n + 1 := by
  have h1 := E.nk_ge_succ_pow
  have h2 : E.k ^ E.l + E.k < (E.k + 1) ^ E.l := by
    have hk := E.hk
    have hl := E.hl2
    have hbin : E.k ^ E.l + E.l * E.k ^ (E.l - 1) ≤ (E.k + 1) ^ E.l := by
      cases hle : E.l with
      | zero => omega
      | succ j =>
        rw [add_pow]
        have hsub : ({j, j + 1} : Finset ℕ) ⊆ Finset.range (j + 2) := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hx ⊢
          omega
        have hsum := Finset.sum_le_sum_of_subset_of_nonneg
          (f := fun m => E.k ^ m * 1 ^ (j + 1 - m) * (j + 1).choose m) hsub
          (fun _ _ _ => Nat.zero_le _)
        simp only [Finset.sum_pair (by omega : j ≠ j + 1), one_pow, mul_one, Nat.choose_self,
          Nat.choose_succ_self_right] at hsum
        simp only [one_pow, mul_one, Nat.cast_id, Nat.add_sub_cancel]
        linarith
    have hpow_ge : E.k ≤ E.k ^ (E.l - 1) := by
      calc E.k = E.k ^ 1 := (pow_one E.k).symm
        _ ≤ E.k ^ (E.l - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  omega

/-- The `l`-th power-free part `a_i` of `n + i` (for `1 ≤ i ≤ k`). -/
private noncomputable def ESCounterexample.a (E : ESCounterexample) (i : ℕ) : ℕ :=
  (E.n + i).factorization.prod (fun p e => p ^ (e % E.l))

/-- The `l`-th power root `x_i` such that `n + i = a_i * x_i^l`. -/
private noncomputable def ESCounterexample.x (E : ESCounterexample) (i : ℕ) : ℕ :=
  (E.n + i).factorization.prod (fun p e => p ^ (e / E.l))

private lemma ESCounterexample.a_pos (E : ESCounterexample) (i : ℕ) : 0 < E.a i := by
  unfold ESCounterexample.a
  rw [Finsupp.prod]
  refine Finset.prod_pos fun p hp => ?_
  rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
  exact Nat.pow_pos hp.1.pos

private lemma ESCounterexample.x_pos (E : ESCounterexample) (i : ℕ) : 0 < E.x i := by
  unfold ESCounterexample.x
  rw [Finsupp.prod]
  refine Finset.prod_pos fun p hp => ?_
  rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
  exact Nat.pow_pos hp.1.pos

private lemma ESCounterexample.eq_a_mul_x_pow (E : ESCounterexample) {i : ℕ} (hi : 1 ≤ i) :
    E.n + i = E.a i * (E.x i) ^ E.l := by
  have hne : E.n + i ≠ 0 := by omega
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hne]
  unfold ESCounterexample.a ESCounterexample.x
  simp only [Finsupp.prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [← pow_mul, ← pow_add, mul_comm ( _ / E.l) E.l, Nat.mod_add_div]

private lemma prime_factorization_ne_zero {q p : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p) :
    q.factorization p = 0 := by
  refine Nat.factorization_eq_zero_of_not_dvd ?_
  intro hdvd
  exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp hdvd).symm

private lemma ESCounterexample.a_factorization (E : ESCounterexample) {i p : ℕ}
    (_hi : 1 ≤ i) (hp : p.Prime) :
    (E.a i).factorization p = (E.n + i).factorization p % E.l := by
  unfold ESCounterexample.a
  rw [Finsupp.prod, Nat.factorization_prod (fun q hq => by
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hq; exact (Nat.pow_pos hq.1.pos).ne')]
  simp only [Finsupp.finsetSum_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  by_cases hmem : p ∈ (E.n + i).factorization.support
  · rw [Finset.sum_eq_single p]
    · rw [hp.factorization_self, mul_one]
    · intro q hq hqp
      rw [Nat.support_factorization, Nat.mem_primeFactors] at hq
      rw [prime_factorization_ne_zero hq.1 hp hqp, mul_zero]
    · intro hnot; exact absurd hmem hnot
  · rw [Finset.sum_eq_zero]
    · simp only [Finsupp.mem_support_iff, not_not] at hmem
      rw [hmem, Nat.zero_mod]
    · intro q hq
      have hqp : q ≠ p := fun h => hmem (h ▸ hq)
      rw [Nat.support_factorization, Nat.mem_primeFactors] at hq
      rw [prime_factorization_ne_zero hq.1 hp hqp, mul_zero]

private lemma ESCounterexample.a_prime_lt_k (E : ESCounterexample) {i p : ℕ}
    (hi : i ∈ Icc 1 E.k) (hp : p.Prime) (hdvd : p ∣ E.a i) : p < E.k := by
  by_contra hge; push Not at hge
  have hi' := Finset.mem_Icc.mp hi
  have hm : E.n + i ∈ Icc (E.n + 1) (E.n + E.k) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hldvd := E.factorization_dvd_each hm hge hp
  have h1le : 1 ≤ (E.a i).factorization p :=
    (hp.dvd_iff_one_le_factorization (E.a_pos i).ne').mp hdvd
  rw [E.a_factorization hi'.1 hp, Nat.mod_eq_zero_of_dvd hldvd] at h1le
  omega

private lemma ESCounterexample.a_dvd_n_add (E : ESCounterexample) {i : ℕ} (hi : 1 ≤ i) :
    E.a i ∣ E.n + i :=
  ⟨(E.x i) ^ E.l, E.eq_a_mul_x_pow hi⟩

/-- Helper: if `a ∣ ∏ j ∈ s, f j`, then `a ∣ ∏ j ∈ s, Nat.gcd a (f j)` (for multisets too). -/
private lemma dvd_prod_gcd_of_dvd_prod {a : ℕ} (s : Multiset ℕ) (h : a ∣ s.prod) :
    a ∣ (s.map (Nat.gcd a)).prod := by
  induction s using Multiset.induction_on generalizing a with
  | empty => simpa using h
  | cons b t ih =>
    simp only [Multiset.prod_cons, Multiset.map_cons] at h ⊢
    set d := Nat.gcd a b
    by_cases hd0 : d = 0
    · have ha0 : a = 0 := (Nat.gcd_eq_zero_iff.mp hd0).1
      subst ha0
      rw [zero_dvd_iff, mul_eq_zero, Multiset.prod_eq_zero_iff] at h
      simpa [d] using h
    · obtain ⟨a', ha'⟩ := Nat.gcd_dvd_left a b
      obtain ⟨b', hb'⟩ := Nat.gcd_dvd_right a b
      have hcop : Nat.Coprime a' b' := by
        have h1 := Nat.gcd_mul_left d a' b'
        rw [← ha', ← hb'] at h1
        have h2 : d * Nat.gcd a' b' = d * 1 := by linarith
        exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd0) h2
      have hdvd1 : a' ∣ b' * t.prod := by
        have hmul : d * a' ∣ d * (b' * t.prod) := by
          rw [← ha', ← mul_assoc, ← hb']; exact h
        exact (mul_dvd_mul_iff_left hd0).mp hmul
      have hdvd2 : a' ∣ t.prod := hcop.dvd_of_dvd_mul_left hdvd1
      have hih := ih hdvd2
      have hmap_dvd : (t.map (Nat.gcd a')).prod ∣ (t.map (Nat.gcd a)).prod := by
        have ha'_dvd : a' ∣ a := ⟨d, by rw [mul_comm]; exact ha'⟩
        clear ih hih hdvd2 hdvd1 hcop hb' hd0 h ha' d b
        induction t using Multiset.induction_on with
        | empty => simp
        | cons c u ihu =>
          simp only [Multiset.map_cons, Multiset.prod_cons]
          exact mul_dvd_mul (Nat.gcd_dvd_gcd_of_dvd_left c ha'_dvd) ihu
      conv_lhs => rw [ha']
      exact mul_dvd_mul_left d (dvd_trans hih hmap_dvd)

/-- Two distinct multisets `I, J` of size `≤ l` in `Icc 1 k` have distinct products `∏ (n + i)`. -/
private lemma ESCounterexample.prod_multiset_ne (E : ESCounterexample)
    {I J : Multiset ℕ} (hI : ∀ i ∈ I, i ∈ Icc 1 E.k) (hJ : ∀ j ∈ J, j ∈ Icc 1 E.k)
    (hcardI : I.card ≤ E.l) (hcardJ : J.card ≤ E.l) (hne : I ≠ J) :
    (I.map (fun i => E.n + i)).prod ≠ (J.map (fun j => E.n + j)).prod := by
  intro heq
  -- Cancel common elements I ∩ J
  set I' := I - J
  set J' := J - I
  have hdisj : ∀ x, ¬ (x ∈ I' ∧ x ∈ J') := by
    intro x ⟨hx1, hx2⟩
    have hc1 : 0 < Multiset.count x I' := Multiset.count_pos.mpr hx1
    have hc2 : 0 < Multiset.count x J' := Multiset.count_pos.mpr hx2
    simp only [I', J', Multiset.count_sub] at hc1 hc2
    omega
  have hprod_eq : (I'.map (fun i => E.n + i)).prod = (J'.map (fun j => E.n + j)).prod := by
    have hI_split : I = I' + (I ∩ J) := (Multiset.sub_add_inter I J).symm
    have hJ_split : J = J' + (I ∩ J) := by
      rw [Multiset.inter_comm]; exact (Multiset.sub_add_inter J I).symm
    have h1 : (I'.map (fun i => E.n + i)).prod * ((I ∩ J).map (fun i => E.n + i)).prod =
        (J'.map (fun j => E.n + j)).prod * ((I ∩ J).map (fun j => E.n + j)).prod := by
      calc (I'.map (fun i => E.n + i)).prod * ((I ∩ J).map (fun i => E.n + i)).prod
          = ((I' + (I ∩ J)).map (fun i => E.n + i)).prod := by rw [Multiset.map_add, Multiset.prod_add]
        _ = (I.map (fun i => E.n + i)).prod := by rw [← hI_split]
        _ = (J.map (fun j => E.n + j)).prod := heq
        _ = ((J' + (I ∩ J)).map (fun j => E.n + j)).prod := by rw [← hJ_split]
        _ = (J'.map (fun j => E.n + j)).prod * ((I ∩ J).map (fun j => E.n + j)).prod := by
            rw [Multiset.map_add, Multiset.prod_add]
    have hpos : 0 < ((I ∩ J).map (fun i => E.n + i)).prod := by
      refine Multiset.prod_pos fun x hx => ?_
      rcases Multiset.mem_map.mp hx with ⟨i, hi, rfl⟩
      have hiI : i ∈ I := (Multiset.mem_inter.mp hi).1
      have := (Finset.mem_Icc.mp (hI i hiI)).1
      omega
    exact Nat.eq_of_mul_eq_mul_right hpos h1
  -- One of I', J' is nonempty (otherwise I = J)
  have hne_or : I' ≠ 0 ∨ J' ≠ 0 := by
    by_contra hboth; push Not at hboth
    apply hne
    ext x
    have hc1 : Multiset.count x I' = 0 := by rw [hboth.1]; simp
    have hc2 : Multiset.count x J' = 0 := by rw [hboth.2]; simp
    simp only [I', J', Multiset.count_sub] at hc1 hc2
    omega
  -- Helper: if A ≠ 0, no common elements with B, prod A = prod B, A, B ⊆ Icc 1 k, |B| ≤ l → False
  have hkill : ∀ (A B : Multiset ℕ), A ≠ 0 → (∀ x, ¬ (x ∈ A ∧ x ∈ B)) →
      (∀ i ∈ A, i ∈ Icc 1 E.k) → (∀ j ∈ B, j ∈ Icc 1 E.k) → B.card ≤ E.l →
      (A.map (fun i => E.n + i)).prod = (B.map (fun j => E.n + j)).prod → False := by
    intro A B hA0 hAB hA hB hBcard hABeq
    obtain ⟨i0, hi0⟩ := Multiset.exists_mem_of_ne_zero hA0
    have hi0_icc := Finset.mem_Icc.mp (hA i0 hi0)
    have hdvd : E.n + i0 ∣ (B.map (fun j => E.n + j)).prod := by
      rw [← hABeq]
      exact Multiset.dvd_prod (Multiset.mem_map_of_mem _ hi0)
    have hgcd_dvd := dvd_prod_gcd_of_dvd_prod (B.map (fun j => E.n + j)) hdvd
    rw [Multiset.map_map] at hgcd_dvd
    have hle_prod : E.n + i0 ≤ (B.map (fun j => Nat.gcd (E.n + i0) (E.n + j))).prod :=
      Nat.le_of_dvd (by
        refine Multiset.prod_pos fun x hx => ?_
        rcases Multiset.mem_map.mp hx with ⟨j, _, rfl⟩
        exact Nat.gcd_pos_of_pos_left _ (by omega)) hgcd_dvd
    have hpt_le : (B.map (fun j => Nat.gcd (E.n + i0) (E.n + j))).prod ≤ (E.k - 1) ^ B.card := by
      have hcard_eq : (B.map (fun j => Nat.gcd (E.n + i0) (E.n + j))).card = B.card := by simp
      rw [← hcard_eq]
      refine Multiset.prod_le_pow_card _ (E.k - 1) fun x hx => ?_
      rcases Multiset.mem_map.mp hx with ⟨j, hj, rfl⟩
      have hj_icc := Finset.mem_Icc.mp (hB j hj)
      have hne_ij : i0 ≠ j := fun heq => hAB i0 ⟨hi0, heq ▸ hj⟩
      rcases lt_or_gt_of_ne hne_ij with hlt | hgt
      · have h1 : Nat.gcd (E.n + i0) (E.n + j) ∣ j - i0 := by
          have := Nat.dvd_sub (Nat.gcd_dvd_right (E.n + i0) (E.n + j))
            (Nat.gcd_dvd_left (E.n + i0) (E.n + j))
          simpa [show E.n + j - (E.n + i0) = j - i0 by omega] using this
        exact le_trans (Nat.le_of_dvd (by omega) h1) (by omega)
      · have h1 : Nat.gcd (E.n + i0) (E.n + j) ∣ i0 - j := by
          have := Nat.dvd_sub (Nat.gcd_dvd_left (E.n + i0) (E.n + j))
            (Nat.gcd_dvd_right (E.n + i0) (E.n + j))
          simpa [show E.n + i0 - (E.n + j) = i0 - j by omega] using this
        exact le_trans (Nat.le_of_dvd (by omega) h1) (by omega)
    have hpow_lt : (E.k - 1) ^ B.card ≤ E.k ^ E.l := by
      calc (E.k - 1) ^ B.card ≤ E.k ^ B.card := Nat.pow_le_pow_left (by omega) _
        _ ≤ E.k ^ E.l := Nat.pow_le_pow_right (by have := E.hk; omega) hBcard
    have hgt := E.n_add_one_gt_pow
    omega
  have hI'sub : ∀ i ∈ I', i ∈ Icc 1 E.k := fun i hi => hI i (Multiset.mem_of_le (Multiset.sub_le_self I J) hi)
  have hJ'sub : ∀ j ∈ J', j ∈ Icc 1 E.k := fun j hj => hJ j (Multiset.mem_of_le (Multiset.sub_le_self J I) hj)
  have hI'card : I'.card ≤ E.l := le_trans (Multiset.card_le_card (Multiset.sub_le_self I J)) hcardI
  have hJ'card : J'.card ≤ E.l := le_trans (Multiset.card_le_card (Multiset.sub_le_self J I)) hcardJ
  rcases hne_or with hI0 | hJ0
  · exact hkill I' J' hI0 hdisj hI'sub hJ'sub hJ'card hprod_eq
  · exact hkill J' I' hJ0 (fun x ⟨h1, h2⟩ => hdisj x ⟨h2, h1⟩) hJ'sub hI'sub hI'card hprod_eq.symm

/-- Elementary inequality used in Super-Lemma 1: `(k - 1) * (2 * m * (m - 2) + 1) ≤ (k + 1) ^ m`. -/
private lemma super_lemma_exp_aux {k m : ℕ} (hk : 3 ≤ k) (hm : 3 ≤ m) :
    (k - 1) * (2 * m * (m - 2) + 1) ≤ (k + 1) ^ m := by
  induction m with
  | zero => omega
  | succ j ih =>
    rcases eq_or_lt_of_le hm with heq | hlt
    · have hj : j = 2 := by omega
      subst hj
      have h1 : (k - 1) * (2 * 3 * (3 - 2) + 1) ≤ 7 * k := by omega
      have h2 : 7 * k ≤ (k + 1) ^ 3 := by
        have : (k + 1) ^ 3 = k * k * k + 3 * k * k + 3 * k + 1 := by ring
        nlinarith only [hk, this]
      simpa only [show 2 + 1 = 3 from rfl] using le_trans h1 h2
    · have hj3 : 3 ≤ j := by omega
      have ih' := ih hj3
      have hstep : 2 * (j + 1) * (j + 1 - 2) + 1 ≤ 4 * (2 * j * (j - 2) + 1) := by
        obtain ⟨s, rfl⟩ : ∃ s, j = s + 2 := ⟨j - 2, by omega⟩
        simp only [Nat.add_sub_cancel]
        have hs : 1 ≤ s := by omega
        have hsub : s + 2 + 1 - 2 = s + 1 := by omega
        rw [hsub]
        nlinarith only [hs]
      calc (k - 1) * (2 * (j + 1) * (j + 1 - 2) + 1)
          ≤ (k - 1) * (4 * (2 * j * (j - 2) + 1)) := Nat.mul_le_mul_left _ hstep
        _ = 4 * ((k - 1) * (2 * j * (j - 2) + 1)) := by ring
        _ ≤ (k + 1) * (k + 1) ^ j := Nat.mul_le_mul (by omega) ih'
        _ = (k + 1) ^ (j + 1) := (pow_succ' _ _).symm

/-- **Super-Lemma 1 (Erdős–Selfridge Lemma 1, strengthened to multisets)**:
For any `1 ≤ l' < l` and two distinct multisets `I, J` of size `l'` in `Icc 1 k`,
there is a prime `p` such that `(∑_{i ∈ I} v_p(a_i)) % l ≠ (∑_{j ∈ J} v_p(a_j)) % l`. -/
private lemma ESCounterexample.super_lemma_1 (E : ESCounterexample)
    {l' : ℕ} (hl'1 : 1 ≤ l') (hl'lt : l' < E.l)
    {I J : Multiset ℕ} (hI : ∀ i ∈ I, i ∈ Icc 1 E.k) (hJ : ∀ j ∈ J, j ∈ Icc 1 E.k)
    (hcardI : I.card = l') (hcardJ : J.card = l') (hne : I ≠ J) :
    ∃ p, p.Prime ∧ p < E.k ∧
      ((I.map (fun i => (E.a i).factorization p)).sum % E.l ≠
       (J.map (fun j => (E.a j).factorization p)).sum % E.l) := by
  by_contra hsame
  push Not at hsame
  set P1 := (I.map (fun i => E.n + i)).prod
  set P2 := (J.map (fun j => E.n + j)).prod
  have hP1_pos : 0 < P1 := Multiset.prod_pos fun x hx => by
    rcases Multiset.mem_map.mp hx with ⟨i, hi, rfl⟩
    have := (Finset.mem_Icc.mp (hI i hi)).1; omega
  have hP2_pos : 0 < P2 := Multiset.prod_pos fun x hx => by
    rcases Multiset.mem_map.mp hx with ⟨j, hj, rfl⟩
    have := (Finset.mem_Icc.mp (hJ j hj)).1; omega
  have hPne : P1 ≠ P2 := E.prod_multiset_ne hI hJ (by omega) (by omega) hne
  -- Show v_p(P1) % l = v_p(P2) % l for ALL primes p!
  have hfact_mod : ∀ p, p.Prime → P1.factorization p % E.l = P2.factorization p % E.l := by
    intro p hp
    have hP_fact : ∀ (M : Multiset ℕ), (∀ i ∈ M, i ∈ Icc 1 E.k) →
        ((M.map (fun i => E.n + i)).prod).factorization p % E.l =
          (M.map (fun i => (E.a i).factorization p)).sum % E.l := by
      intro M hM
      induction M using Multiset.induction_on with
      | empty => simp
      | cons i t ih =>
        simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
        have hi := Finset.mem_Icc.mp (hM i (Multiset.mem_cons_self i t))
        have ht : ∀ j ∈ t, j ∈ Icc 1 E.k := fun j hj => hM j (Multiset.mem_cons_of_mem hj)
        have ht_pos : 0 < (t.map (fun j => E.n + j)).prod := Multiset.prod_pos fun x hx => by
          rcases Multiset.mem_map.mp hx with ⟨j, hj, rfl⟩
          have := (Finset.mem_Icc.mp (ht j hj)).1; omega
        rw [Nat.factorization_mul (by omega) ht_pos.ne', Finsupp.add_apply,
          Nat.add_mod, ih ht, ← E.a_factorization hi.1 hp]
        simp [Nat.add_mod]
    rw [hP_fact I hI, hP_fact J hJ]
    by_cases hpk : p < E.k
    · exact hsame p hp hpk
    · push Not at hpk
      have hzero : ∀ (M : Multiset ℕ), (∀ i ∈ M, i ∈ Icc 1 E.k) →
          (M.map (fun i => (E.a i).factorization p)).sum = 0 := by
        intro M hM
        rw [Multiset.sum_eq_zero_iff]
        intro x hx
        rcases Multiset.mem_map.mp hx with ⟨i, hi, rfl⟩
        by_contra hnz
        have hpdvd : p ∣ E.a i :=
          (hp.dvd_iff_one_le_factorization (E.a_pos i).ne').mpr (by omega)
        have := E.a_prime_lt_k (hM i hi) hp hpdvd
        omega
      rw [hzero I hI, hzero J hJ]
  -- Write P1 = A * U^l and P2 = A * V^l where A is the common l-th power-free part!
  set A := P1.factorization.prod (fun p e => p ^ (e % E.l))
  set U := P1.factorization.prod (fun p e => p ^ (e / E.l))
  set V := P2.factorization.prod (fun p e => p ^ (e / E.l))
  have hA_pos : 0 < A := by
    simp only [A, Finsupp.prod]; refine Finset.prod_pos fun p hp => ?_
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp; exact Nat.pow_pos hp.1.pos
  have hU_pos : 0 < U := by
    simp only [U, Finsupp.prod]; refine Finset.prod_pos fun p hp => ?_
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp; exact Nat.pow_pos hp.1.pos
  have hV_pos : 0 < V := by
    simp only [V, Finsupp.prod]; refine Finset.prod_pos fun p hp => ?_
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp; exact Nat.pow_pos hp.1.pos
  have hP1_eq : P1 = A * U ^ E.l := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hP1_pos.ne']
    simp only [A, U, Finsupp.prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← pow_mul, ← pow_add, mul_comm (_ / E.l) E.l, Nat.mod_add_div]
  have hA_eq_P2 : A = P2.factorization.prod (fun p e => p ^ (e % E.l)) := by
    set A2 := P2.factorization.prod (fun p e => p ^ (e % E.l))
    have hA2_pos : 0 < A2 := by
      simp only [A2, Finsupp.prod]; refine Finset.prod_pos fun p hp => ?_
      rw [Nat.support_factorization, Nat.mem_primeFactors] at hp; exact Nat.pow_pos hp.1.pos
    refine Nat.eq_of_factorization_eq hA_pos.ne' hA2_pos.ne' fun p => ?_
    by_cases hp : p.Prime
    · have hAf : ∀ (M : ℕ), 0 < M →
          (M.factorization.prod (fun q e => q ^ (e % E.l))).factorization p =
            M.factorization p % E.l := by
        intro M _
        rw [Finsupp.prod, Nat.factorization_prod (fun q hq => by
          rw [Nat.support_factorization, Nat.mem_primeFactors] at hq; exact (Nat.pow_pos hq.1.pos).ne')]
        simp only [Finsupp.finsetSum_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
        by_cases hm : p ∈ M.factorization.support
        · rw [Finset.sum_eq_single p]
          · rw [hp.factorization_self, mul_one]
          · intro q hq hqp
            rw [Nat.support_factorization, Nat.mem_primeFactors] at hq
            rw [prime_factorization_ne_zero hq.1 hp hqp, mul_zero]
          · intro hnot; exact absurd hm hnot
        · rw [Finset.sum_eq_zero]
          · simp only [Finsupp.mem_support_iff, not_not] at hm; rw [hm, Nat.zero_mod]
          · intro q hq
            have hqp : q ≠ p := fun h => hm (h ▸ hq)
            rw [Nat.support_factorization, Nat.mem_primeFactors] at hq
            rw [prime_factorization_ne_zero hq.1 hp hqp, mul_zero]
      rw [hAf P1 hP1_pos, hAf P2 hP2_pos, hfact_mod p hp]
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.factorization_eq_zero_of_not_prime _ hp]
  have hP2_eq : P2 = A * V ^ E.l := by
    rw [hA_eq_P2]
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hP2_pos.ne']
    simp only [V, Finsupp.prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← pow_mul, ← pow_add, mul_comm (_ / E.l) E.l, Nat.mod_add_div]
  -- Now compare |P1 - P2| lower bound vs upper bound!
  have hbounds : ∀ (M : Multiset ℕ), (∀ i ∈ M, i ∈ Icc 1 E.k) → M.card = l' →
      (E.n + 1) ^ l' ≤ (M.map (fun i => E.n + i)).prod ∧
      (M.map (fun i => E.n + i)).prod ≤ (E.n + E.k) ^ l' := by
    intro M hM hMc
    constructor
    · rw [← hMc]
      have hcard_eq : (M.map (fun i => E.n + i)).card = M.card := by simp
      rw [← hcard_eq]
      refine Multiset.pow_card_le_prod fun x hx => ?_
      rcases Multiset.mem_map.mp hx with ⟨i, hi, rfl⟩
      have := (Finset.mem_Icc.mp (hM i hi)).1; omega
    · rw [← hMc]
      have hcard_eq : (M.map (fun i => E.n + i)).card = M.card := by simp
      rw [← hcard_eq]
      refine Multiset.prod_le_pow_card _ (E.n + E.k) fun x hx => ?_
      rcases Multiset.mem_map.mp hx with ⟨i, hi, rfl⟩
      have := (Finset.mem_Icc.mp (hM i hi)).2; omega
  have hP1b := hbounds I hI hcardI
  have hP2b := hbounds J hJ hcardJ
  -- WLOG let X = min U V, Y = max U V; then Y ≥ X + 1 and A * X^l ≥ (n + 1)^l'
  set X := min U V
  set Y := max U V
  have hXltY : X < Y := by
    have hUV : U ≠ V := fun h => hPne (by rw [hP1_eq, hP2_eq, h])
    rcases lt_or_gt_of_ne hUV with h | h <;> simp [X, Y, le_of_lt h, h]
  have hAX_ge : (E.n + 1) ^ l' ≤ A * X ^ E.l := by
    rcases le_total U V with h | h
    · simp only [X, min_eq_left h]; rw [← hP1_eq]; exact hP1b.1
    · simp only [X, min_eq_right h]; rw [← hP2_eq]; exact hP2b.1
  have hdiff_le : A * (Y ^ E.l - X ^ E.l) ≤ (E.n + E.k) ^ l' - (E.n + 1) ^ l' := by
    rcases le_total U V with h | h
    · simp only [X, Y, min_eq_left h, max_eq_right h]
      rw [Nat.mul_sub, ← hP1_eq, ← hP2_eq]
      have := hP2b.2; have := hP1b.1; omega
    · simp only [X, Y, min_eq_right h, max_eq_left h]
      rw [Nat.mul_sub, ← hP1_eq, ← hP2_eq]
      have := hP1b.2; have := hP2b.1; omega
  -- Lower bound on A * (Y^l - X^l): ≥ A * l * X^{l-1}
  have hdiff_ge : A * (E.l * X ^ (E.l - 1)) ≤ A * (Y ^ E.l - X ^ E.l) := by
    refine Nat.mul_le_mul_left A ?_
    have h1 : (X + 1) ^ E.l ≤ Y ^ E.l := Nat.pow_le_pow_left hXltY E.l
    have h2 : X ^ E.l + E.l * X ^ (E.l - 1) ≤ (X + 1) ^ E.l := by
      cases hl_eq : E.l with
      | zero => have := E.hl2; omega
      | succ j =>
        rw [add_pow]
        have hsub : ({j, j + 1} : Finset ℕ) ⊆ Finset.range (j + 2) := by
          intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hr ⊢
          omega
        have hsum := Finset.sum_le_sum_of_subset_of_nonneg
          (f := fun m => X ^ m * 1 ^ (j + 1 - m) * (j + 1).choose m) hsub
          (fun _ _ _ => Nat.zero_le _)
        simp only [Finset.sum_pair (by omega : j ≠ j + 1), one_pow, mul_one, Nat.choose_self,
          Nat.choose_succ_self_right] at hsum
        simp only [one_pow, mul_one, Nat.cast_id, Nat.add_sub_cancel]
        linarith
    omega
  -- Upper bound on (n+k)^{l'} - (n+1)^{l'}: ≤ l' * (k - 1) * (n + k)^{l' - 1}
  have htop_le : (E.n + E.k) ^ l' - (E.n + 1) ^ l' ≤ l' * (E.k - 1) * (E.n + E.k) ^ (l' - 1) := by
    have hgen : ∀ (a b d : ℕ), b ≤ a → a ^ d - b ^ d ≤ d * (a - b) * a ^ (d - 1) := by
      intro a b d hba
      induction d with
      | zero => simp
      | succ m ih =>
        rcases eq_or_ne m 0 with rfl | hm0
        · simp
        · have hstep : a ^ (m + 1) - b ^ (m + 1) = (a - b) * a ^ m + b * (a ^ m - b ^ m) := by
            have h1 : b ^ m ≤ a ^ m := Nat.pow_le_pow_left hba m
            have h2 : b ^ (m + 1) ≤ a ^ (m + 1) := Nat.pow_le_pow_left hba (m + 1)
            zify [hba, h1, h2]; ring
          rw [hstep]
          have h3 : b * (a ^ m - b ^ m) ≤ a * (m * (a - b) * a ^ (m - 1)) :=
            Nat.mul_le_mul hba ih
          have h4 : a * (m * (a - b) * a ^ (m - 1)) = m * (a - b) * a ^ m := by
            have : a * a ^ (m - 1) = a ^ m := by
              rw [← pow_succ', Nat.sub_add_cancel (by omega)]
            calc a * (m * (a - b) * a ^ (m - 1)) = m * (a - b) * (a * a ^ (m - 1)) := by ring
              _ = m * (a - b) * a ^ m := by rw [this]
          simp only [Nat.add_sub_cancel]
          calc (a - b) * a ^ m + b * (a ^ m - b ^ m)
              ≤ (a - b) * a ^ m + m * (a - b) * a ^ m := by omega
            _ = (m + 1) * (a - b) * a ^ m := by ring
    simpa [show E.n + E.k - (E.n + 1) = E.k - 1 by have := E.hk; omega] using
      hgen (E.n + E.k) (E.n + 1) l' (by have := E.hk; omega)
  have hmain_nat : A * (E.l * X ^ (E.l - 1)) ≤ l' * (E.k - 1) * (E.n + E.k) ^ (l' - 1) :=
    le_trans hdiff_ge (le_trans hdiff_le htop_le)
  have hl_pow : E.l ^ E.l * (E.n + 1) ^ (l' * (E.l - 1)) ≤
      (l' * (E.k - 1)) ^ E.l * (E.n + E.k) ^ (E.l * (l' - 1)) := by
    have hpow := Nat.pow_le_pow_left hmain_nat E.l
    have hL : E.l ^ E.l * (E.n + 1) ^ (l' * (E.l - 1)) ≤ (A * (E.l * X ^ (E.l - 1))) ^ E.l := by
      have h1 : E.l ^ E.l * (E.n + 1) ^ (l' * (E.l - 1)) ≤ E.l ^ E.l * (A * X ^ E.l) ^ (E.l - 1) := by
        rw [pow_mul]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hAX_ge (E.l - 1))
      have h2 : E.l ^ E.l * (A * X ^ E.l) ^ (E.l - 1) ≤ A * (E.l ^ E.l * (A * X ^ E.l) ^ (E.l - 1)) :=
        Nat.le_mul_of_pos_left _ hA_pos
      have h3 : A * (E.l ^ E.l * (A * X ^ E.l) ^ (E.l - 1)) = (A * (E.l * X ^ (E.l - 1))) ^ E.l := by
        rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm E.l (E.l - 1)]
        have hAeq : A * A ^ (E.l - 1) = A ^ E.l := by
          rw [← pow_succ', Nat.sub_add_cancel (by have := E.hl2; omega)]
        calc A * (E.l ^ E.l * (A ^ (E.l - 1) * X ^ ((E.l - 1) * E.l)))
            = (A * A ^ (E.l - 1)) * (E.l ^ E.l * X ^ ((E.l - 1) * E.l)) := by ring
          _ = A ^ E.l * (E.l ^ E.l * X ^ ((E.l - 1) * E.l)) := by rw [hAeq]
      exact le_trans h1 (le_trans h2 (le_of_eq h3))
    have hR : (l' * (E.k - 1) * (E.n + E.k) ^ (l' - 1)) ^ E.l =
        (l' * (E.k - 1)) ^ E.l * (E.n + E.k) ^ (E.l * (l' - 1)) := by
      rw [mul_pow, ← pow_mul, mul_comm (l' - 1) E.l]
    exact le_trans hL (hR ▸ hpow)
  have hl_pow_r : (E.l : ℝ) ^ E.l * ((E.n + 1 : ℕ) : ℝ) ^ (l' * (E.l - 1)) ≤
      ((l' : ℝ) * ((E.k - 1 : ℕ) : ℝ)) ^ E.l * ((E.n + E.k : ℕ) : ℝ) ^ (E.l * (l' - 1)) := by
    exact_mod_cast hl_pow
  have hN_gt : (E.k : ℝ) ^ E.l < ((E.n + 1 : ℕ) : ℝ) := by exact_mod_cast E.n_add_one_gt_pow
  have hN_pos : (0 : ℝ) < ((E.n + 1 : ℕ) : ℝ) := by positivity
  -- Key 1: (l / l')^l > 2
  have hratio_l : (2 : ℝ) < ((E.l : ℝ) / (l' : ℝ)) ^ E.l := by
    have hl'_pos : (0 : ℝ) < (l' : ℝ) := by exact_mod_cast hl'1
    have hl1_pos : (0 : ℝ) < (E.l : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (E.l : ℝ) := by exact_mod_cast E.hl2
      linarith
    have hge1 : 1 + 1 / ((E.l : ℝ) - 1) ≤ (E.l : ℝ) / (l' : ℝ) := by
      have hl'le : (l' : ℝ) ≤ (E.l : ℝ) - 1 := by
        have : (l' : ℝ) + 1 ≤ (E.l : ℝ) := by exact_mod_cast hl'lt
        linarith
      calc 1 + 1 / ((E.l : ℝ) - 1) = (E.l : ℝ) / ((E.l : ℝ) - 1) := by field_simp; ring
        _ ≤ (E.l : ℝ) / (l' : ℝ) := div_le_div_of_nonneg_left (by positivity) hl'_pos hl'le
    have hinv_nn : 0 ≤ 1 / ((E.l : ℝ) - 1) := div_nonneg zero_le_one hl1_pos.le
    have hbern : 1 + (E.l : ℝ) * (1 / ((E.l : ℝ) - 1)) ≤ (1 + 1 / ((E.l : ℝ) - 1)) ^ E.l :=
      one_add_mul_le_pow (by linarith) E.l
    have hgt2 : (2 : ℝ) < 1 + (E.l : ℝ) * (1 / ((E.l : ℝ) - 1)) := by
      rw [mul_one_div]
      have : (1 : ℝ) < (E.l : ℝ) / ((E.l : ℝ) - 1) := (one_lt_div hl1_pos).mpr (by linarith)
      linarith
    exact lt_of_lt_of_le hgt2 (le_trans hbern (pow_le_pow_left₀ (by linarith) hge1 E.l))
  -- Key 2: ((n + k) / (n + 1))^(l * (l' - 1)) ≤ 2
  have hratio_n : (((E.n + E.k : ℕ) : ℝ) / ((E.n + 1 : ℕ) : ℝ)) ^ (E.l * (l' - 1)) ≤ 2 := by
    rcases eq_or_lt_of_le hl'1 with rfl | hl'2
    · simp
    · have hl3 : 3 ≤ E.l := by omega
      have hnk_ge := E.nk_ge_succ_pow
      have hsmall_exp : ((E.k - 1 : ℕ) : ℝ) * ((E.l * (l' - 1) : ℕ) : ℝ) ≤
          ((E.n + 1 : ℕ) : ℝ) / 2 := by
        have hnat : 2 * (E.k - 1) * (E.l * (l' - 1)) + (E.k - 1) ≤ (E.k + 1) ^ E.l := by
          have hl'm : l' - 1 ≤ E.l - 2 := by omega
          have h1 : 2 * (E.k - 1) * (E.l * (l' - 1)) + (E.k - 1) ≤
              (E.k - 1) * (2 * E.l * (E.l - 2) + 1) := by
            have : E.l * (l' - 1) ≤ E.l * (E.l - 2) := Nat.mul_le_mul_left E.l hl'm
            nlinarith only [this]
          exact le_trans h1 (super_lemma_exp_aux E.hk hl3)
        have hnat2 : 2 * (E.k - 1) * (E.l * (l' - 1)) ≤ E.n + 1 := by omega
        have hcast : (2 : ℝ) * ((E.k - 1 : ℕ) : ℝ) * ((E.l * (l' - 1) : ℕ) : ℝ) ≤
            ((E.n + 1 : ℕ) : ℝ) := by exact_mod_cast hnat2
        linarith
      have hdiv_eq : ((E.n + E.k : ℕ) : ℝ) / ((E.n + 1 : ℕ) : ℝ) =
          1 + ((E.k - 1 : ℕ) : ℝ) / ((E.n + 1 : ℕ) : ℝ) := by
        have hk1 : 1 ≤ E.k := by have := E.hk; omega
        have hsub : ((E.k - 1 : ℕ) : ℝ) = (E.k : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hk1
        rw [hsub]; push_cast; field_simp [hN_pos.ne']; ring
      rw [hdiv_eq]
      have hexp1 : 1 + ((E.k - 1 : ℕ) : ℝ) / ((E.n + 1 : ℕ) : ℝ) ≤
          Real.exp (((E.k - 1 : ℕ) : ℝ) / ((E.n + 1 : ℕ) : ℝ)) := by
        linarith [Real.add_one_le_exp (((E.k - 1 : ℕ) : ℝ) / ((E.n + 1 : ℕ) : ℝ))]
      calc (1 + ((E.k - 1 : ℕ) : ℝ) / ((E.n + 1 : ℕ) : ℝ)) ^ (E.l * (l' - 1))
          ≤ (Real.exp (((E.k - 1 : ℕ) : ℝ) / ((E.n + 1 : ℕ) : ℝ))) ^ (E.l * (l' - 1)) :=
            pow_le_pow_left₀ (by positivity) hexp1 _
        _ = Real.exp (((E.l * (l' - 1) : ℕ) : ℝ) * (((E.k - 1 : ℕ) : ℝ) / ((E.n + 1 : ℕ) : ℝ))) := by
            rw [← Real.exp_nat_mul]
        _ ≤ Real.exp (1 / 2 : ℝ) := by
            apply Real.exp_le_exp.mpr
            rw [mul_div_assoc', div_le_iff₀ hN_pos]
            linarith
        _ ≤ 2 := by
            have h1 : Real.exp (1 / 2 : ℝ) ^ (2 : ℕ) = Real.exp 1 := by
              rw [← Real.exp_nat_mul]; norm_num
            have h2 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
            have hpos := Real.exp_pos (1 / 2 : ℝ)
            nlinarith only [h1, h2, hpos]
  -- Key 3: ((k - 1) : ℝ)^l ≤ (n + 1)^(l - l')
  have hkn_le : ((E.k - 1 : ℕ) : ℝ) ^ E.l ≤ ((E.n + 1 : ℕ) : ℝ) ^ (E.l - l') := by
    have h1 : ((E.k - 1 : ℕ) : ℝ) ^ E.l ≤ (E.k : ℝ) ^ E.l :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.sub_le E.k 1) E.l
    have h2 : ((E.n + 1 : ℕ) : ℝ) ≤ ((E.n + 1 : ℕ) : ℝ) ^ (E.l - l') :=
      le_self_pow₀ (by exact_mod_cast (by omega : 1 ≤ E.n + 1)) (by omega)
    linarith
  have hexp_eq : l' * (E.l - 1) = E.l * (l' - 1) + (E.l - l') := by
    have h1 : 1 ≤ E.l := by have := E.hl2; omega
    zify [h1, hl'1, le_of_lt hl'lt]; ring
  rw [hexp_eq, pow_add] at hl_pow_r
  have h1 : (2 : ℝ) * ((l' : ℝ) ^ E.l * ((E.k - 1 : ℕ) : ℝ) ^ E.l *
      ((E.n + 1 : ℕ) : ℝ) ^ (E.l * (l' - 1))) <
      (E.l : ℝ) ^ E.l * (((E.n + 1 : ℕ) : ℝ) ^ (E.l * (l' - 1)) *
        ((E.n + 1 : ℕ) : ℝ) ^ (E.l - l')) := by
    have hl'_pos : (0 : ℝ) < (l' : ℝ) ^ E.l := by
      have : (0 : ℝ) < (l' : ℝ) := by exact_mod_cast hl'1
      positivity
    have hlt_l : 2 * (l' : ℝ) ^ E.l < (E.l : ℝ) ^ E.l := by
      rw [div_pow, lt_div_iff₀ hl'_pos] at hratio_l
      linarith
    have hpos_m : 0 < ((E.n + 1 : ℕ) : ℝ) ^ (E.l * (l' - 1)) := by positivity
    have hpos_k : 0 < ((E.k - 1 : ℕ) : ℝ) ^ E.l := by
      have : 1 ≤ E.k - 1 := by have := E.hk; omega
      have : (0 : ℝ) < ((E.k - 1 : ℕ) : ℝ) := by exact_mod_cast this
      positivity
    have hA : 2 * (l' : ℝ) ^ E.l * ((E.k - 1 : ℕ) : ℝ) ^ E.l <
        (E.l : ℝ) ^ E.l * ((E.n + 1 : ℕ) : ℝ) ^ (E.l - l') := by
      calc 2 * (l' : ℝ) ^ E.l * ((E.k - 1 : ℕ) : ℝ) ^ E.l
          < (E.l : ℝ) ^ E.l * ((E.k - 1 : ℕ) : ℝ) ^ E.l :=
            mul_lt_mul_of_pos_right hlt_l hpos_k
        _ ≤ (E.l : ℝ) ^ E.l * ((E.n + 1 : ℕ) : ℝ) ^ (E.l - l') :=
            mul_le_mul_of_nonneg_left hkn_le (by positivity)
    have hB := mul_lt_mul_of_pos_right hA hpos_m
    linarith
  have h2 : ((l' : ℝ) * ((E.k - 1 : ℕ) : ℝ)) ^ E.l * ((E.n + E.k : ℕ) : ℝ) ^ (E.l * (l' - 1)) ≤
      2 * ((l' : ℝ) ^ E.l * ((E.k - 1 : ℕ) : ℝ) ^ E.l * ((E.n + 1 : ℕ) : ℝ) ^ (E.l * (l' - 1))) := by
    rw [div_pow, div_le_iff₀ (by positivity)] at hratio_n
    rw [mul_pow]
    have hpos_c : 0 ≤ (l' : ℝ) ^ E.l * ((E.k - 1 : ℕ) : ℝ) ^ E.l := by positivity
    nlinarith only [hratio_n, hpos_c]
  linarith only [hl_pow_r, h1, h2]

/-- Corollary of Super-Lemma 1: if a subset `R ⊆ Icc 1 k` has all `a_i` (`i ∈ R`)
supported on a set `P` of primes `< k`, then `C(|R| + l - 2, l - 1) ≤ l ^ |P|`. -/
private lemma ESCounterexample.smooth_pigeonhole (E : ESCounterexample)
    {R P : Finset ℕ} (hR : R ⊆ Icc 1 E.k)
    (hsupp : ∀ i ∈ R, ∀ p, p.Prime → p ∣ E.a i → p ∈ P) :
    (R.card + E.l - 2).choose (E.l - 1) ≤ E.l ^ P.card := by
  by_cases hR0 : R.card = 0
  · rw [hR0]
    have hl2 : 2 ≤ E.l := E.hl2
    have hchoose : (0 + E.l - 2).choose (E.l - 1) = 0 :=
      Nat.choose_eq_zero_of_lt (by omega)
    rw [hchoose]; exact Nat.zero_le _
  let f : Sym R (E.l - 1) → (P → Fin E.l) := fun s p =>
    ⟨(((s : Multiset R).map (fun i => (E.a i.1).factorization p.1)).sum) % E.l,
      Nat.mod_lt _ (by have := E.hl2; omega)⟩
  have hinj : Function.Injective f := by
    intro s1 s2 hfeq
    by_contra hne
    set I : Multiset ℕ := (s1 : Multiset R).map Subtype.val
    set J : Multiset ℕ := (s2 : Multiset R).map Subtype.val
    have hIJ : I ≠ J := by
      intro heq
      apply hne
      apply Subtype.ext
      exact Multiset.map_injective Subtype.val_injective heq
    have hI_mem : ∀ i ∈ I, i ∈ Icc 1 E.k := by
      intro i hi; rcases Multiset.mem_map.mp hi with ⟨x, _, rfl⟩; exact hR x.2
    have hJ_mem : ∀ j ∈ J, j ∈ Icc 1 E.k := by
      intro j hj; rcases Multiset.mem_map.mp hj with ⟨x, _, rfl⟩; exact hR x.2
    have hI_card : I.card = E.l - 1 := by simp [I]
    have hJ_card : J.card = E.l - 1 := by simp [J]
    obtain ⟨p, hp, _, hdiff⟩ := E.super_lemma_1 (by have := E.hl2; omega) (by have := E.hl2; omega)
      hI_mem hJ_mem hI_card hJ_card hIJ
    by_cases hpP : p ∈ P
    · have hval := congrArg (fun g => (g ⟨p, hpP⟩).1) hfeq
      simp only [f, I, J, Multiset.map_map] at hval hdiff
      exact hdiff hval
    · have hzero : ∀ (s : Sym R (E.l - 1)),
          (((s : Multiset R).map Subtype.val).map (fun i => (E.a i).factorization p)).sum = 0 := by
        intro s
        rw [Multiset.sum_eq_zero_iff]
        intro v hv
        rcases Multiset.mem_map.mp hv with ⟨i, hi, rfl⟩
        rcases Multiset.mem_map.mp hi with ⟨x, _, rfl⟩
        by_contra hnz
        have hpdvd : p ∣ E.a x.1 :=
          (hp.dvd_iff_one_le_factorization (E.a_pos x.1).ne').mpr (by omega)
        exact hpP (hsupp x.1 x.2 p hp hpdvd)
      rw [hzero s1, hzero s2] at hdiff
      exact hdiff rfl
  have hcard_le : Fintype.card (Sym R (E.l - 1)) ≤ Fintype.card (P → Fin E.l) :=
    Fintype.card_le_of_injective f hinj
  rw [Sym.card_sym_eq_multichoose, Nat.multichoose_eq, Fintype.card_coe,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] at hcard_le
  simpa [show R.card + (E.l - 1) - 1 = R.card + E.l - 2 by have := E.hl2; omega] using hcard_le

/-- Distinctness of `a_1, ..., a_k` (immediate special case `l' = 1` of Super-Lemma 1). -/
private lemma ESCounterexample.a_inj (E : ESCounterexample) {i j : ℕ}
    (hi : i ∈ Icc 1 E.k) (hj : j ∈ Icc 1 E.k) (heq : E.a i = E.a j) : i = j := by
  by_contra hne
  obtain ⟨p, hp, _, hdiff⟩ := E.super_lemma_1 (l' := 1) le_rfl (by have := E.hl2; omega)
    (I := {i}) (J := {j}) (by intro x hx; simp at hx; rwa [hx])
    (by intro x hx; simp at hx; rwa [hx]) (by simp) (by simp)
    (by intro h; exact hne (Multiset.singleton_inj.mp h))
  simp [heq] at hdiff

/-- Pairwise products `a_i * a_j` are distinct for `l ≥ 3` (`l' = 2` of Super-Lemma 1). -/
private lemma ESCounterexample.a_mul_inj (E : ESCounterexample) (hl3 : 3 ≤ E.l)
    {i1 i2 j1 j2 : ℕ} (hi1 : i1 ∈ Icc 1 E.k) (hi2 : i2 ∈ Icc 1 E.k)
    (hj1 : j1 ∈ Icc 1 E.k) (hj2 : j2 ∈ Icc 1 E.k)
    (heq : E.a i1 * E.a i2 = E.a j1 * E.a j2) :
    ({i1, i2} : Multiset ℕ) = {j1, j2} := by
  by_contra hne
  obtain ⟨p, hp, _, hdiff⟩ := E.super_lemma_1 (l' := 2) (by omega) (by omega)
    (I := i1 ::ₘ i2 ::ₘ 0) (J := j1 ::ₘ j2 ::ₘ 0)
    (by intro x hx; simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
        rcases hx with rfl | rfl <;> assumption)
    (by intro x hx; simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
        rcases hx with rfl | rfl <;> assumption)
    (by rfl) (by rfl) (by simpa [Multiset.insert_eq_cons] using hne)
  have hsum : (E.a i1).factorization p + (E.a i2).factorization p =
      (E.a j1).factorization p + (E.a j2).factorization p := by
    have h1 := congrArg (fun m => m.factorization p) heq
    rw [Nat.factorization_mul (E.a_pos i1).ne' (E.a_pos i2).ne',
      Nat.factorization_mul (E.a_pos j1).ne' (E.a_pos j2).ne',
      Finsupp.add_apply, Finsupp.add_apply] at h1
    exact h1
  simp only [Multiset.map_cons, Multiset.map_zero, Multiset.sum_cons, Multiset.sum_zero,
    add_zero, hsum] at hdiff
  exact hdiff rfl

/-- Triple products `a_{i1} * a_{i2} * a_{i3}` are distinct for `l ≥ 4` (`l' = 3` of Super-Lemma 1). -/
private lemma ESCounterexample.a_mul3_inj (E : ESCounterexample) (hl4 : 4 ≤ E.l)
    {i1 i2 i3 j1 j2 j3 : ℕ}
    (hi1 : i1 ∈ Icc 1 E.k) (hi2 : i2 ∈ Icc 1 E.k) (hi3 : i3 ∈ Icc 1 E.k)
    (hj1 : j1 ∈ Icc 1 E.k) (hj2 : j2 ∈ Icc 1 E.k) (hj3 : j3 ∈ Icc 1 E.k)
    (heq : E.a i1 * E.a i2 * E.a i3 = E.a j1 * E.a j2 * E.a j3) :
    ({i1, i2, i3} : Multiset ℕ) = {j1, j2, j3} := by
  by_contra hne
  obtain ⟨p, hp, _, hdiff⟩ := E.super_lemma_1 (l' := 3) (by omega) (by omega)
    (I := i1 ::ₘ i2 ::ₘ i3 ::ₘ 0) (J := j1 ::ₘ j2 ::ₘ j3 ::ₘ 0)
    (by intro x hx; simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> assumption)
    (by intro x hx; simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> assumption)
    (by rfl) (by rfl) (by simpa [Multiset.insert_eq_cons] using hne)
  have hsum : (E.a i1).factorization p + ((E.a i2).factorization p + (E.a i3).factorization p) =
      (E.a j1).factorization p + ((E.a j2).factorization p + (E.a j3).factorization p) := by
    have h1 := congrArg (fun m => m.factorization p) heq
    rw [Nat.factorization_mul (Nat.mul_pos (E.a_pos i1) (E.a_pos i2)).ne' (E.a_pos i3).ne',
      Nat.factorization_mul (E.a_pos i1).ne' (E.a_pos i2).ne',
      Nat.factorization_mul (Nat.mul_pos (E.a_pos j1) (E.a_pos j2)).ne' (E.a_pos j3).ne',
      Nat.factorization_mul (E.a_pos j1).ne' (E.a_pos j2).ne'] at h1
    simp only [Finsupp.add_apply] at h1
    omega
  simp only [Multiset.map_cons, Multiset.map_zero, Multiset.sum_cons, Multiset.sum_zero,
    add_zero, hsum] at hdiff
  exact hdiff rfl

/-- **Lemma 2 (Erdős–Selfridge)**: Deleting at most `π(k - 1)` maximizing indices leaves
`S ⊆ Icc 1 k` with `k ≤ S.card + π(k - 1)` and `∏ i ∈ S, a_i ∣ (k - 1)!`. -/
private lemma ESCounterexample.lemma_2 (E : ESCounterexample) :
    ∃ S ⊆ Icc 1 E.k, E.k ≤ S.card + Nat.primeCounting (E.k - 1) ∧
      (∏ i ∈ S, E.a i) ∣ (E.k - 1).factorial := by
  have hne_Icc : (Icc 1 E.k).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by have := E.hk; omega⟩⟩
  have hex : ∀ p : ℕ, ∃ i ∈ Icc 1 E.k, ∀ j ∈ Icc 1 E.k,
      (E.n + j).factorization p ≤ (E.n + i).factorization p := by
    intro p
    obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image (Icc 1 E.k)
      (fun j => (E.n + j).factorization p) hne_Icc
    exact ⟨i, hi, hmax⟩
  choose ip hip_mem hip_max using hex
  set del : Finset ℕ := (Nat.primesLE (E.k - 1)).image ip
  set S : Finset ℕ := (Icc 1 E.k) \ del
  refine ⟨S, Finset.sdiff_subset, ?_, ?_⟩
  · have hdel_card : del.card ≤ Nat.primeCounting (E.k - 1) := by
      calc del.card ≤ (Nat.primesLE (E.k - 1)).card := Finset.card_image_le
        _ = Nat.primeCounting (E.k - 1) := by
            rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range,
              Nat.primesLE_eq_filter_range]
    have hcard_Icc : (Icc 1 E.k).card = E.k := by simp
    have hsdiff : E.k - del.card ≤ S.card := by
      rw [← hcard_Icc]; exact Finset.le_card_sdiff del (Icc 1 E.k)
    omega
  · have hprod_ne : ∏ i ∈ S, E.a i ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]; intro i _; exact (E.a_pos i).ne'
    rw [← Nat.factorization_le_iff_dvd hprod_ne (Nat.factorial_pos _).ne']
    intro p
    by_cases hp : p.Prime
    · rw [Nat.factorization_prod (fun i _ => (E.a_pos i).ne'), Finsupp.finsetSum_apply]
      by_cases hpk : p < E.k
      · set i0 := ip p
        have hi0_mem : i0 ∈ Icc 1 E.k := hip_mem p
        have hi0_icc := Finset.mem_Icc.mp hi0_mem
        have hi0_not_S : i0 ∉ S := by
          intro hmem
          have hnot_del := (Finset.mem_sdiff.mp hmem).2
          apply hnot_del
          exact Finset.mem_image.mpr ⟨p, Nat.mem_primesLE.mpr ⟨by omega, hp⟩, rfl⟩
        have hv_le : ∀ i ∈ S, (E.a i).factorization p ≤
            (if i < i0 then i0 - i else i - i0).factorization p := by
          intro i hi
          have hi_icc := Finset.mem_Icc.mp (Finset.sdiff_subset hi)
          have hne_i : i ≠ i0 := fun h => hi0_not_S (h ▸ hi)
          have h1 : (E.a i).factorization p ≤ (E.n + i).factorization p := by
            rw [E.a_factorization hi_icc.1 hp]; exact Nat.mod_le _ _
          have hmax := hip_max p i (Finset.sdiff_subset hi)
          have hpow1 : p ^ (E.n + i).factorization p ∣ E.n + i := Nat.ordProj_dvd _ p
          have hpow2 : p ^ (E.n + i).factorization p ∣ E.n + i0 :=
            dvd_trans (Nat.pow_dvd_pow p hmax) (Nat.ordProj_dvd _ p)
          split_ifs with hlt
          · have hdvd : p ^ (E.n + i).factorization p ∣ i0 - i := by
              simpa [show E.n + i0 - (E.n + i) = i0 - i by omega] using Nat.dvd_sub hpow2 hpow1
            exact le_trans h1 ((hp.pow_dvd_iff_le_factorization (by omega)).mp hdvd)
          · have hdvd : p ^ (E.n + i).factorization p ∣ i - i0 := by
              simpa [show E.n + i - (E.n + i0) = i - i0 by omega] using Nat.dvd_sub hpow1 hpow2
            exact le_trans h1 ((hp.pow_dvd_iff_le_factorization (by omega)).mp hdvd)
        have hsum_le : ∑ i ∈ S, (E.a i).factorization p ≤
            ∑ i ∈ S.filter (fun i => i < i0), (i0 - i).factorization p +
            ∑ i ∈ S.filter (fun i => ¬ i < i0), (i - i0).factorization p := by
          rw [← Finset.sum_filter_add_sum_filter_not S (fun i => i < i0)]
          refine Nat.add_le_add ?_ ?_
          · refine Finset.sum_le_sum fun i hi => ?_
            have hmem := Finset.mem_filter.mp hi
            simpa [hmem.2] using hv_le i hmem.1
          · refine Finset.sum_le_sum fun i hi => ?_
            have hmem := Finset.mem_filter.mp hi
            simpa [hmem.2] using hv_le i hmem.1
        have hlt_le : ∑ i ∈ S.filter (fun i => i < i0), (i0 - i).factorization p ≤
            ((i0 - 1).factorial).factorization p := by
          have h1 : ∑ i ∈ S.filter (fun i => i < i0), (i0 - i).factorization p =
              ∑ d ∈ (S.filter (fun i => i < i0)).image (fun i => i0 - i), d.factorization p := by
            symm
            refine Finset.sum_image fun a ha b hb heq => ?_
            have ha' := (Finset.mem_filter.mp ha).2
            have hb' := (Finset.mem_filter.mp hb).2
            omega
          rw [h1, ← prod_Icc_one_eq_factorial,
            Nat.factorization_prod (fun d hd => by have := (Finset.mem_Icc.mp hd).1; omega),
            Finsupp.finsetSum_apply]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
          intro d hd
          rcases Finset.mem_image.mp hd with ⟨i, hi, rfl⟩
          have hi_f := Finset.mem_filter.mp hi
          have hi_icc := Finset.mem_Icc.mp (Finset.sdiff_subset hi_f.1)
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hgt_le : ∑ i ∈ S.filter (fun i => ¬ i < i0), (i - i0).factorization p ≤
            ((E.k - i0).factorial).factorization p := by
          have h1 : ∑ i ∈ S.filter (fun i => ¬ i < i0), (i - i0).factorization p =
              ∑ d ∈ (S.filter (fun i => ¬ i < i0)).image (fun i => i - i0), d.factorization p := by
            symm
            refine Finset.sum_image fun a ha b hb heq => ?_
            have ha' := (Finset.mem_filter.mp ha).2
            have hb' := (Finset.mem_filter.mp hb).2
            omega
          rw [h1, ← prod_Icc_one_eq_factorial,
            Nat.factorization_prod (fun d hd => by have := (Finset.mem_Icc.mp hd).1; omega),
            Finsupp.finsetSum_apply]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
          intro d hd
          rcases Finset.mem_image.mp hd with ⟨i, hi, rfl⟩
          have hi_f := Finset.mem_filter.mp hi
          have hi_icc := Finset.mem_Icc.mp (Finset.sdiff_subset hi_f.1)
          have hne_i : i ≠ i0 := fun h => hi0_not_S (h ▸ hi_f.1)
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hfac_dvd : (i0 - 1).factorial * (E.k - i0).factorial ∣ (E.k - 1).factorial := by
          refine ⟨(E.k - 1).choose (i0 - 1), ?_⟩
          have h := Nat.choose_mul_factorial_mul_factorial (show i0 - 1 ≤ E.k - 1 by omega)
          rw [show E.k - 1 - (i0 - 1) = E.k - i0 by omega] at h
          linarith
        have hfac_fact := (Nat.factorization_le_iff_dvd
          (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)).ne'
          (Nat.factorial_pos _).ne').mpr hfac_dvd p
        rw [Nat.factorization_mul (Nat.factorial_pos _).ne' (Nat.factorial_pos _).ne',
          Finsupp.add_apply] at hfac_fact
        omega
      · push Not at hpk
        have h0 : ∑ i ∈ S, (E.a i).factorization p = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          by_contra hnz
          have hpdvd : p ∣ E.a i :=
            (hp.dvd_iff_one_le_factorization (E.a_pos i).ne').mpr (by omega)
          have := E.a_prime_lt_k (Finset.sdiff_subset hi) hp hpdvd
          omega
        rw [h0]; exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]; exact Nat.zero_le _

/-!
## Section 3: Complete Proof of the Case `l = 2` (Erdős 1939, all `k ≥ 3`)
-/

/-- Exact count of multiples of `d > 0` in `{n + 1, ..., n + k}`. -/
private lemma card_filter_dvd_Icc (n k d : ℕ) (hd : 0 < d) :
    ((Icc 1 k).filter (fun i => d ∣ n + i)).card = (n + k) / d - n / d := by
  have hbij : ((Icc 1 k).filter (fun i => d ∣ n + i)).card = (Finset.Ioc (n / d) ((n + k) / d)).card := by
    refine Finset.card_bij (fun i _ => (n + i) / d) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_Icc] at hi
      simp only [Finset.mem_Ioc]
      constructor
      · obtain ⟨q, hq⟩ := hi.2
        have hqeq : (n + i) / d = q := by rw [hq, Nat.mul_div_cancel_left _ hd]
        rw [hqeq]
        by_contra hle; push Not at hle
        have h1 : d * q ≤ d * (n / d) := Nat.mul_le_mul_left d hle
        have h2 : d * (n / d) ≤ n := Nat.mul_div_le n d
        omega
      · exact Nat.div_le_div_right (by omega)
    · intro i1 hi1 i2 hi2 heq
      simp only [Finset.mem_filter, Finset.mem_Icc] at hi1 hi2
      have h1 : d * ((n + i1) / d) = n + i1 := Nat.mul_div_cancel' hi1.2
      have h2 : d * ((n + i2) / d) = n + i2 := Nat.mul_div_cancel' hi2.2
      rw [heq] at h1
      omega
    · intro q hq
      simp only [Finset.mem_Ioc] at hq
      have hlt : n < d * q := by
        have h1 : n / d + 1 ≤ q := hq.1
        have h2 : n < d * (n / d + 1) := by
          have := Nat.div_add_mod n d
          have := Nat.mod_lt n hd
          nlinarith
        have h3 : d * (n / d + 1) ≤ d * q := Nat.mul_le_mul_left d h1
        omega
      have hle : d * q ≤ n + k := by
        calc d * q ≤ d * ((n + k) / d) := Nat.mul_le_mul_left d hq.2
          _ ≤ n + k := Nat.mul_div_le (n + k) d
      refine ⟨d * q - n, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨by omega, by omega⟩, ⟨q, by omega⟩⟩
      · rw [show n + (d * q - n) = d * q by omega, Nat.mul_div_cancel_left _ hd]
  rw [hbij, Nat.card_Ioc]

private lemma card_filter_dvd_Icc_bounds (n k d : ℕ) (hd : 0 < d) :
    k / d ≤ ((Icc 1 k).filter (fun i => d ∣ n + i)).card ∧
    ((Icc 1 k).filter (fun i => d ∣ n + i)).card ≤ (k + d - 1) / d := by
  rw [card_filter_dvd_Icc n k d hd]
  have h1 := Nat.div_add_mod n d
  have h2 := Nat.div_add_mod (n + k) d
  have h3 := Nat.div_add_mod k d
  have h4 := Nat.div_add_mod (k + d - 1) d
  have hm1 := Nat.mod_lt n hd
  have hm2 := Nat.mod_lt (n + k) hd
  have hm3 := Nat.mod_lt k hd
  have hm4 := Nat.mod_lt (k + d - 1) hd
  constructor
  · by_contra hlt; push Not at hlt
    have hle_div : n / d ≤ (n + k) / d := Nat.div_le_div_right (by omega)
    have hmul : d * ((n + k) / d + 1) ≤ d * (n / d + k / d) :=
      Nat.mul_le_mul_left d (by omega)
    rw [mul_add, mul_add, mul_one] at hmul
    omega
  · by_contra hgt; push Not at hgt
    have hle_div : n / d ≤ (n + k) / d := Nat.div_le_div_right (by omega)
    have hmul : d * (n / d + (k + d - 1) / d + 1) ≤ d * ((n + k) / d) :=
      Nat.mul_le_mul_left d (by omega)
    rw [mul_add, mul_add, mul_one] at hmul
    omega

/-- Lower bound on `v_p(m!)` by summing `m / p^j` for `1 ≤ j ≤ r`. -/
private lemma factorial_factorization_ge_sum {m p : ℕ} (hp : p.Prime) (r : ℕ) :
    ∑ j ∈ Icc 1 r, m / p ^ j ≤ m.factorial.factorization p := by
  rw [← prod_Icc_one_eq_factorial,
    Nat.factorization_prod (fun x hx => by have := (Finset.mem_Icc.mp hx).1; omega),
    Finsupp.finsetSum_apply]
  have hpt : ∀ x ∈ Icc 1 m,
      ∑ j ∈ Icc 1 r, (if p ^ j ∣ x then 1 else 0) ≤ x.factorization p := by
    intro x hx
    have hx_pos : 0 < x := (Finset.mem_Icc.mp hx).1
    have hsub : (Icc 1 r).filter (fun j => p ^ j ∣ x) ⊆ Icc 1 (x.factorization p) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
      exact ⟨hj.1.1, (hp.pow_dvd_iff_le_factorization hx_pos.ne').mp hj.2⟩
    rw [← Finset.card_filter]
    exact le_trans (Finset.card_le_card hsub) (by simp)
  have hsum_le : ∑ x ∈ Icc 1 m, ∑ j ∈ Icc 1 r, (if p ^ j ∣ x then 1 else 0) ≤
      ∑ x ∈ Icc 1 m, x.factorization p := Finset.sum_le_sum hpt
  rw [Finset.sum_comm] at hsum_le
  refine le_trans ?_ hsum_le
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← Finset.card_filter]
  have h0 := (card_filter_dvd_Icc 0 m (p ^ j) (Nat.pow_pos hp.pos)).symm
  simp only [zero_add, Nat.zero_div, Nat.sub_zero] at h0
  rw [h0]

/-- Pointwise alternating inequalities for `v % 2`. -/
private lemma mod_two_le_alt3 {m p : ℕ} (hm : 0 < m) (hp : p.Prime) :
    m.factorization p % 2 + (if p ^ 2 ∣ m then 1 else 0) ≤
      (if p ∣ m then 1 else 0) + (if p ^ 3 ∣ m then 1 else 0) := by
  have h1 : p ∣ m ↔ 1 ≤ m.factorization p := hp.dvd_iff_one_le_factorization hm.ne'
  have h2 : p ^ 2 ∣ m ↔ 2 ≤ m.factorization p := hp.pow_dvd_iff_le_factorization hm.ne'
  have h3 : p ^ 3 ∣ m ↔ 3 ≤ m.factorization p := hp.pow_dvd_iff_le_factorization hm.ne'
  simp only [h1, h2, h3]
  set v := m.factorization p
  split_ifs <;> omega

private lemma mod_two_le_alt5 {m p : ℕ} (hm : 0 < m) (hp : p.Prime) :
    m.factorization p % 2 + (if p ^ 2 ∣ m then 1 else 0) + (if p ^ 4 ∣ m then 1 else 0) ≤
      (if p ∣ m then 1 else 0) + (if p ^ 3 ∣ m then 1 else 0) + (if p ^ 5 ∣ m then 1 else 0) := by
  have h1 : p ∣ m ↔ 1 ≤ m.factorization p := hp.dvd_iff_one_le_factorization hm.ne'
  have h2 : p ^ 2 ∣ m ↔ 2 ≤ m.factorization p := hp.pow_dvd_iff_le_factorization hm.ne'
  have h3 : p ^ 3 ∣ m ↔ 3 ≤ m.factorization p := hp.pow_dvd_iff_le_factorization hm.ne'
  have h4 : p ^ 4 ∣ m ↔ 4 ≤ m.factorization p := hp.pow_dvd_iff_le_factorization hm.ne'
  have h5 : p ^ 5 ∣ m ↔ 5 ≤ m.factorization p := hp.pow_dvd_iff_le_factorization hm.ne'
  simp only [h1, h2, h3, h4, h5]
  set v := m.factorization p
  split_ifs <;> omega

private lemma ESCounterexample.sum_a_factorization_le_c1 (E : ESCounterexample) (hl2 : E.l = 2)
    {p : ℕ} (hp : p.Prime) :
    ∑ i ∈ Icc 1 E.k, (E.a i).factorization p ≤ (E.k + p - 1) / p := by
  have h1 : ∑ i ∈ Icc 1 E.k, (E.a i).factorization p ≤
      ((Icc 1 E.k).filter (fun i => p ∣ E.n + i)).card := by
    rw [Finset.card_filter]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    rw [E.a_factorization hi1 hp, hl2]
    have hd : p ∣ E.n + i ↔ 1 ≤ (E.n + i).factorization p :=
      hp.dvd_iff_one_le_factorization (by omega)
    simp only [hd]; split_ifs <;> omega
  exact le_trans h1 (card_filter_dvd_Icc_bounds E.n E.k p hp.pos).2

private lemma ESCounterexample.sum_a_factorization_le_c3 (E : ESCounterexample) (hl2 : E.l = 2)
    {p : ℕ} (hp : p.Prime) :
    ∑ i ∈ Icc 1 E.k, (E.a i).factorization p + E.k / p ^ 2 ≤
      (E.k + p - 1) / p + (E.k + p ^ 3 - 1) / p ^ 3 := by
  have hpt : ∑ i ∈ Icc 1 E.k, ((E.a i).factorization p + (if p ^ 2 ∣ E.n + i then 1 else 0)) ≤
      ∑ i ∈ Icc 1 E.k, ((if p ∣ E.n + i then 1 else 0) + (if p ^ 3 ∣ E.n + i then 1 else 0)) := by
    refine Finset.sum_le_sum fun i hi => ?_
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    rw [E.a_factorization hi1 hp, hl2]
    exact mod_two_le_alt3 (by omega) hp
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.card_filter,
    ← Finset.card_filter, ← Finset.card_filter] at hpt
  have hb1 := (card_filter_dvd_Icc_bounds E.n E.k p hp.pos).2
  have hb2 := (card_filter_dvd_Icc_bounds E.n E.k (p ^ 2) (Nat.pow_pos hp.pos)).1
  have hb3 := (card_filter_dvd_Icc_bounds E.n E.k (p ^ 3) (Nat.pow_pos hp.pos)).2
  omega

private lemma ESCounterexample.sum_a_factorization_le_c5 (E : ESCounterexample) (hl2 : E.l = 2)
    {p : ℕ} (hp : p.Prime) :
    ∑ i ∈ Icc 1 E.k, (E.a i).factorization p + E.k / p ^ 2 + E.k / p ^ 4 ≤
      (E.k + p - 1) / p + (E.k + p ^ 3 - 1) / p ^ 3 + (E.k + p ^ 5 - 1) / p ^ 5 := by
  have hpt : ∑ i ∈ Icc 1 E.k,
      ((E.a i).factorization p + (if p ^ 2 ∣ E.n + i then 1 else 0) + (if p ^ 4 ∣ E.n + i then 1 else 0)) ≤
      ∑ i ∈ Icc 1 E.k,
      ((if p ∣ E.n + i then 1 else 0) + (if p ^ 3 ∣ E.n + i then 1 else 0) +
        (if p ^ 5 ∣ E.n + i then 1 else 0)) := by
    refine Finset.sum_le_sum fun i hi => ?_
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    rw [E.a_factorization hi1 hp, hl2]
    exact mod_two_le_alt5 (by omega) hp
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.card_filter, ← Finset.card_filter, ← Finset.card_filter,
    ← Finset.card_filter, ← Finset.card_filter] at hpt
  have hb1 := (card_filter_dvd_Icc_bounds E.n E.k p hp.pos).2
  have hb2 := (card_filter_dvd_Icc_bounds E.n E.k (p ^ 2) (Nat.pow_pos hp.pos)).1
  have hb3 := (card_filter_dvd_Icc_bounds E.n E.k (p ^ 3) (Nat.pow_pos hp.pos)).2
  have hb4 := (card_filter_dvd_Icc_bounds E.n E.k (p ^ 4) (Nat.pow_pos hp.pos)).1
  have hb5 := (card_filter_dvd_Icc_bounds E.n E.k (p ^ 5) (Nat.pow_pos hp.pos)).2
  omega

private lemma ESCounterexample.a_not_dvd_sq (E : ESCounterexample) (hl2 : E.l = 2)
    {i p : ℕ} (hi : 1 ≤ i) (hp : p.Prime) : ¬ (p ^ 2 ∣ E.a i) := by
  intro hdvd
  have hle : 2 ≤ (E.a i).factorization p :=
    (hp.pow_dvd_iff_le_factorization (E.a_pos i).ne').mp hdvd
  rw [E.a_factorization hi hp, hl2] at hle
  omega

/-!
### Exceptional small cases for `l = 2`: `k = 3, 4, 6, 8`
-/

private lemma ESCounterexample.no_l2_k3 (E : ESCounterexample) (hl2 : E.l = 2) (hk3 : E.k = 3) :
    False := by
  have h := E.smooth_pigeonhole (R := Icc 1 E.k) (P := {2}) Subset.rfl (fun i hi p hp hpdvd => by
    have hlt := E.a_prime_lt_k hi hp hpdvd
    have hp2 := hp.two_le
    simp only [Finset.mem_singleton]; omega)
  simp only [Nat.card_Icc, Finset.card_singleton, hl2, hk3] at h
  norm_num at h

private lemma ESCounterexample.no_l2_k4 (E : ESCounterexample) (hl2 : E.l = 2) (hk4 : E.k = 4) :
    False := by
  set A := (Icc 1 4).image E.a
  have hsub : A ⊆ ({1, 2, 3, 6} : Finset ℕ) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
    have hi_k : i ∈ Icc 1 E.k := by rwa [hk4]
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hdvd6 : E.a i ∣ 6 := by
      rw [← Nat.factorization_le_iff_dvd (E.a_pos i).ne' (by norm_num)]
      intro p
      by_cases hp : p.Prime
      · by_cases hlt : p < 4
        · have hv : (E.a i).factorization p ≤ 1 := by
            rw [E.a_factorization hi1 hp, hl2]; omega
          have hp23 : p = 2 ∨ p = 3 := by have := hp.two_le; omega
          rcases hp23 with rfl | rfl
          · have : (6 : ℕ).factorization 2 = 1 := by
              rw [show (6 : ℕ) = 2 * 3 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
                Finsupp.add_apply, Nat.Prime.factorization_self (by norm_num),
                prime_factorization_ne_zero (by norm_num) (by norm_num) (by norm_num)]
            omega
          · have : (6 : ℕ).factorization 3 = 1 := by
              rw [show (6 : ℕ) = 2 * 3 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
                Finsupp.add_apply, prime_factorization_ne_zero (by norm_num) (by norm_num) (by norm_num),
                Nat.Prime.factorization_self (by norm_num)]
            omega
        · have h0 : (E.a i).factorization p = 0 := by
            by_contra hnz
            have hpdvd : p ∣ E.a i := (hp.dvd_iff_one_le_factorization (E.a_pos i).ne').mpr (by omega)
            have := E.a_prime_lt_k hi_k hp hpdvd; omega
          omega
      · rw [Nat.factorization_eq_zero_of_not_prime _ hp]; exact Nat.zero_le _
    have hle6 : E.a i ≤ 6 := Nat.le_of_dvd (by norm_num) hdvd6
    have hpos := E.a_pos i
    interval_cases hval : E.a i <;> simp_all
  have hcard : A.card = 4 := by
    rw [Finset.card_image_of_injOn (fun i hi j hj heq => E.a_inj (hk4 ▸ hi) (hk4 ▸ hj) heq)]
    simp
  have hAeq : A = {1, 2, 3, 6} := Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; decide)
  have hprod_a : ∏ i ∈ Icc 1 4, E.a i = 36 := by
    have h1 : ∏ i ∈ Icc 1 4, E.a i = ∏ y ∈ A, y := by
      symm
      exact Finset.prod_image (fun i hi j hj heq => E.a_inj (hk4 ▸ hi) (hk4 ▸ hj) heq)
    rw [h1, hAeq]; decide
  have hprod_n : ∏ i ∈ Icc 1 4, (E.n + i) = (6 * ∏ i ∈ Icc 1 4, E.x i) ^ 2 := by
    have h1 : ∏ i ∈ Icc 1 4, (E.n + i) = (∏ i ∈ Icc 1 4, E.a i) * (∏ i ∈ Icc 1 4, E.x i) ^ 2 := by
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i hi => ?_
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      simpa [hl2] using E.eq_a_mul_x_pow hi1
    rw [h1, hprod_a, mul_pow]; ring
  set X := 6 * ∏ i ∈ Icc 1 4, E.x i
  have hprod_exp : ∏ i ∈ Icc 1 4, (E.n + i) = (E.n + 1) * (E.n + 2) * (E.n + 3) * (E.n + 4) := by
    simp [Finset.prod_Icc_succ_top]
  rw [hprod_exp] at hprod_n
  have hid : (E.n + 1) * (E.n + 2) * (E.n + 3) * (E.n + 4) + 1 = (E.n ^ 2 + 5 * E.n + 5) ^ 2 := by ring
  set M := E.n ^ 2 + 5 * E.n + 5
  have hX_lt : X < M := by nlinarith
  have hX_gt : M - 1 < X := by
    have hM5 : 5 ≤ M := by omega
    have hsq : (M - 1) ^ 2 < M ^ 2 - 1 := by
      zify [hM5]; nlinarith
    nlinarith
  omega

private lemma sqf_dvd_30_mem {a : ℕ} (ha : 0 < a) (h2 : ¬ 4 ∣ a) (h3 : ¬ 9 ∣ a) (h5 : ¬ 25 ∣ a)
    (hp : ∀ p, p.Prime → p ∣ a → p < 6) : a ∈ ({1, 2, 3, 5, 6, 10, 15, 30} : Finset ℕ) := by
  have hdvd : a ∣ 30 := by
    rw [← Nat.factorization_le_iff_dvd ha.ne' (by norm_num)]
    intro q
    by_cases hq : q.Prime
    · by_cases hqd : q ∣ a
      · have hq6 := hp q hq hqd
        have hq2 := hq.two_le
        have hq235 : q = 2 ∨ q = 3 ∨ q = 5 := by
          interval_cases q <;> simp_all
        have hle1 : a.factorization q ≤ 1 := by
          by_contra hgt; push Not at hgt
          have hsq : q ^ 2 ∣ a := (hq.pow_dvd_iff_le_factorization ha.ne').mpr hgt
          rcases hq235 with rfl | rfl | rfl <;> simp_all
        have h30 : 1 ≤ (30 : ℕ).factorization q := by
          rcases hq235 with rfl | rfl | rfl <;>
            exact (hq.dvd_iff_one_le_factorization (by norm_num)).mp (by norm_num)
        omega
      · rw [Nat.factorization_eq_zero_of_not_dvd hqd]; exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime _ hq]; exact Nat.zero_le _
  have hle : a ≤ 30 := Nat.le_of_dvd (by norm_num) hdvd
  interval_cases a <;> simp_all

private lemma ESCounterexample.no_l2_k6 (E : ESCounterexample) (hl2 : E.l = 2) (hk6 : E.k = 6) :
    False := by
  set A := (Icc 1 6).image E.a
  have hsub : A ⊆ ({1, 2, 3, 5, 6, 10, 15, 30} : Finset ℕ) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    exact sqf_dvd_30_mem (E.a_pos i)
      (by simpa using E.a_not_dvd_sq hl2 hi1 (by norm_num : Nat.Prime 2))
      (by simpa using E.a_not_dvd_sq hl2 hi1 (by norm_num : Nat.Prime 3))
      (by simpa using E.a_not_dvd_sq hl2 hi1 (by norm_num : Nat.Prime 5))
      (fun p hp hdvd => by have := E.a_prime_lt_k (hk6 ▸ hi) hp hdvd; omega)
  have hinj : Set.InjOn E.a (Icc 1 6 : Set ℕ) := fun i hi j hj h =>
    E.a_inj (hk6 ▸ hi) (hk6 ▸ hj) h
  have hcardA : A.card = 6 := by rw [Finset.card_image_of_injOn hinj]; simp
  -- At most 2 elements of A are divisible by 5, and at most 2 by 3
  have hcnt5 : (A.filter (fun y => 5 ∣ y)).card ≤ 2 := by
    have h1 := E.sum_a_factorization_le_c1 hl2 (by norm_num : Nat.Prime 5)
    rw [hk6] at h1
    have h2 : (A.filter (fun y => 5 ∣ y)).card ≤ ∑ i ∈ Icc 1 6, (E.a i).factorization 5 := by
      have heq : ∑ i ∈ Icc 1 6, (E.a i).factorization 5 = ∑ y ∈ A, y.factorization 5 :=
        (Finset.sum_image (f := fun y => y.factorization 5) hinj).symm
      rw [heq, Finset.card_filter]
      refine Finset.sum_le_sum fun y hy => ?_
      rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
      split_ifs with h5
      · exact ((by norm_num : Nat.Prime 5).dvd_iff_one_le_factorization (E.a_pos i).ne').mp h5
      · exact Nat.zero_le _
    omega
  have hcnt3 : (A.filter (fun y => 3 ∣ y)).card ≤ 2 := by
    have h1 := E.sum_a_factorization_le_c1 hl2 (by norm_num : Nat.Prime 3)
    rw [hk6] at h1
    have h2 : (A.filter (fun y => 3 ∣ y)).card ≤ ∑ i ∈ Icc 1 6, (E.a i).factorization 3 := by
      have heq : ∑ i ∈ Icc 1 6, (E.a i).factorization 3 = ∑ y ∈ A, y.factorization 3 :=
        (Finset.sum_image (f := fun y => y.factorization 3) hinj).symm
      rw [heq, Finset.card_filter]
      refine Finset.sum_le_sum fun y hy => ?_
      rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
      split_ifs with h3
      · exact ((by norm_num : Nat.Prime 3).dvd_iff_one_le_factorization (E.a_pos i).ne').mp h3
      · exact Nat.zero_le _
    omega
  -- Therefore A \ {5∣} ⊆ {1, 2, 3, 6} has card ≥ 4, so {1, 2, 3, 6} ⊆ A!
  have hsub1236 : ({1, 2, 3, 6} : Finset ℕ) ⊆ A := by
    have hnf : A.filter (fun y => ¬ 5 ∣ y) ⊆ {1, 2, 3, 6} := by
      intro y hy
      have hyA := (Finset.mem_filter.mp hy).1
      have h5 := (Finset.mem_filter.mp hy).2
      have := hsub hyA
      simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have hcard_nf : 4 ≤ (A.filter (fun y => ¬ 5 ∣ y)).card := by
      have := Finset.card_filter_add_card_filter_not (s := A) (p := fun y => 5 ∣ y)
      omega
    have heq := Finset.eq_of_subset_of_card_le hnf (by norm_num; omega)
    rw [← heq]; exact Finset.filter_subset _ _
  -- Hence 3, 6 ∈ A already saturate hcnt3 ≤ 2, so 15 ∉ A and 30 ∉ A!
  have h15_not : 15 ∉ A := by
    intro h15
    have hsub3 : ({3, 6, 15} : Finset ℕ) ⊆ A.filter (fun y => 3 ∣ y) := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rw [Finset.mem_filter]
      rcases hy with rfl | rfl | rfl
      · exact ⟨hsub1236 (by decide), by norm_num⟩
      · exact ⟨hsub1236 (by decide), by norm_num⟩
      · exact ⟨h15, by norm_num⟩
    have := Finset.card_le_card hsub3
    have h3c : ({3, 6, 15} : Finset ℕ).card = 3 := by decide
    omega
  have h30_not : 30 ∉ A := by
    intro h30
    have hsub3 : ({3, 6, 30} : Finset ℕ) ⊆ A.filter (fun y => 3 ∣ y) := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rw [Finset.mem_filter]
      rcases hy with rfl | rfl | rfl
      · exact ⟨hsub1236 (by decide), by norm_num⟩
      · exact ⟨hsub1236 (by decide), by norm_num⟩
      · exact ⟨h30, by norm_num⟩
    have := Finset.card_le_card hsub3
    have h3c : ({3, 6, 30} : Finset ℕ).card = 3 := by decide
    omega
  have hAeq : A = {1, 2, 3, 5, 6, 10} := by
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [hcardA]; decide)
    intro y hy
    have := hsub hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    · exact absurd hy h15_not
    · exact absurd hy h30_not
  -- Every odd n + i has odd a_i ∈ {1, 3, 5} and odd x_i, so (n + i) % 8 ∈ {1, 3, 5} (NEVER 7!)
  have hno7 : ∀ i ∈ Icc 1 6, (E.n + i) % 8 ≠ 7 := by
    intro i hi hmod7
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have heq := E.eq_a_mul_x_pow hi1
    rw [hl2] at heq
    have ha_mem : E.a i ∈ ({1, 2, 3, 5, 6, 10} : Finset ℕ) := by
      rw [← hAeq]; exact Finset.mem_image_of_mem _ hi
    have hodd_a : E.a i % 2 = 1 := by
      have : (E.n + i) % 2 = 1 := by omega
      rw [heq, Nat.mul_mod] at this
      have ha2 : E.a i % 2 = 0 ∨ E.a i % 2 = 1 := by omega
      rcases ha2 with h0 | h1
      · rw [h0, zero_mul] at this; omega
      · exact h1
    have hodd_x : E.x i % 2 = 1 := by
      have : (E.n + i) % 2 = 1 := by omega
      rw [heq, sq, Nat.mul_mod, Nat.mul_mod (E.x i)] at this
      have hx2 : E.x i % 2 = 0 ∨ E.x i % 2 = 1 := by omega
      rcases hx2 with h0 | h1
      · rw [h0, zero_mul] at this; omega
      · exact h1
    have hxsq : ((E.x i) ^ 2) % 8 = 1 := by
      have h8 : E.x i % 8 = 1 ∨ E.x i % 8 = 3 ∨ E.x i % 8 = 5 ∨ E.x i % 8 = 7 := by omega
      rcases h8 with h | h | h | h <;> rw [sq, Nat.mul_mod, h]
    have hmod8 : (E.n + i) % 8 = E.a i % 8 := by
      rw [heq, Nat.mul_mod, hxsq, mul_one, Nat.mod_mod]
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem
    rcases ha_mem with h | h | h | h | h | h <;> omega
  -- Thus n % 8 ∈ {0, 7}, so some i ∈ Icc 1 6 has (n + i) % 8 = 4, which has v_2 = 2 (even → 2 ∤ a_i)!
  have hex4 : ∃ i ∈ Icc 1 6, (E.n + i) % 8 = 4 := by
    have h1 := hno7 1 (by decide)
    have h2 := hno7 2 (by decide)
    have h3 := hno7 3 (by decide)
    have h4 := hno7 4 (by decide)
    have h5 := hno7 5 (by decide)
    have h6 := hno7 6 (by decide)
    have hn8 : E.n % 8 = 0 ∨ E.n % 8 = 7 := by omega
    rcases hn8 with h | h
    · exact ⟨4, by decide, by omega⟩
    · exact ⟨5, by decide, by omega⟩
  obtain ⟨i4, hi4_mem, hi4_mod⟩ := hex4
  have hi4_not2 : ¬ 2 ∣ E.a i4 := by
    intro h2a
    have hi4_1 : 1 ≤ i4 := (Finset.mem_Icc.mp hi4_mem).1
    have hv := ((by norm_num : Nat.Prime 2).dvd_iff_one_le_factorization (E.a_pos i4).ne').mp h2a
    rw [E.a_factorization hi4_1 (by norm_num), hl2] at hv
    have hd4 : 2 ^ 2 ∣ E.n + i4 := by omega
    have hnd8 : ¬ 2 ^ 3 ∣ E.n + i4 := by omega
    have hv2_ge : 2 ≤ (E.n + i4).factorization 2 :=
      ((by norm_num : Nat.Prime 2).pow_dvd_iff_le_factorization (by omega)).mp hd4
    have hv2_lt : ¬ 3 ≤ (E.n + i4).factorization 2 := fun h3 =>
      hnd8 (((by norm_num : Nat.Prime 2).pow_dvd_iff_le_factorization (by omega)).mpr h3)
    omega
  -- But 2, 6, 10 ∈ A give 3 even indices in Icc 1 6 with 2 ∣ a_i, PLUS i4 is also even → 4 even in Icc 1 6!
  have heven_cnt : ((Icc 1 6).filter (fun i => 2 ∣ E.n + i)).card ≤ 3 :=
    (card_filter_dvd_Icc_bounds E.n 6 2 (by norm_num)).2
  have h3even : 3 ≤ ((Icc 1 6).filter (fun i => 2 ∣ E.a i)).card := by
    have hsub_ev : ({2, 6, 10} : Finset ℕ) ⊆ A.filter (fun y => 2 ∣ y) := by
      rw [hAeq]; decide
    have hcard_img : (A.filter (fun y => 2 ∣ y)).card =
        ((Icc 1 6).filter (fun i => 2 ∣ E.a i)).card := by
      have : A.filter (fun y => 2 ∣ y) = ((Icc 1 6).filter (fun i => 2 ∣ E.a i)).image E.a := by
        rw [Finset.filter_image]
      rw [this, Finset.card_image_of_injOn (hinj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]
    have := Finset.card_le_card hsub_ev
    have h3c : ({2, 6, 10} : Finset ℕ).card = 3 := by decide
    omega
  have h4even : 4 ≤ ((Icc 1 6).filter (fun i => 2 ∣ E.n + i)).card := by
    have hsub_ev : insert i4 ((Icc 1 6).filter (fun i => 2 ∣ E.a i)) ⊆
        (Icc 1 6).filter (fun i => 2 ∣ E.n + i) := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_filter] at hi ⊢
      rcases hi with rfl | ⟨hi16, h2a⟩
      · exact ⟨hi4_mem, by omega⟩
      · exact ⟨hi16, dvd_trans h2a (E.a_dvd_n_add (Finset.mem_Icc.mp hi16).1)⟩
    have hnotmem : i4 ∉ (Icc 1 6).filter (fun i => 2 ∣ E.a i) := by
      simp [hi4_not2]
    have hle := Finset.card_le_card hsub_ev
    rw [Finset.card_insert_of_notMem hnotmem] at hle
    omega
  omega

private def checkDiv210Fuel : ℕ → ℕ → ℕ → Bool
  | 0, lo, hi => if lo < hi then
      (lo == 0 || 210 % lo != 0 || lo ∈ ([1, 2, 3, 5, 6, 7, 10, 14, 15, 21, 30, 35, 42, 70, 105, 210] : List ℕ))
    else true
  | d + 1, lo, hi =>
    if hi ≤ lo then true
    else if hi - lo = 1 then
      (lo == 0 || 210 % lo != 0 || lo ∈ ([1, 2, 3, 5, 6, 7, 10, 14, 15, 21, 30, 35, 42, 70, 105, 210] : List ℕ))
    else checkDiv210Fuel d lo ((lo + hi) / 2) && checkDiv210Fuel d ((lo + hi) / 2) hi

private lemma checkDiv210Fuel_sound :
    ∀ (d lo hi : ℕ), hi - lo ≤ 2 ^ d → checkDiv210Fuel d lo hi = true →
      ∀ m, lo ≤ m → m < hi → 0 < m → m ∣ 210 →
        m ∈ ([1, 2, 3, 5, 6, 7, 10, 14, 15, 21, 30, 35, 42, 70, 105, 210] : List ℕ)
  | 0, lo, hi, hlen, h => by
    unfold checkDiv210Fuel at h
    split_ifs at h with hlt
    · intro m hm1 hm2 hmpos hdvd
      have rfl_m : m = lo := by omega
      subst rfl_m
      simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
      rcases h with (h0 | hmod) | hmem
      · omega
      · exact absurd (Nat.mod_eq_zero_of_dvd hdvd) hmod
      · exact hmem
    · intro m hm1 hm2; omega
  | d + 1, lo, hi, hlen, h => by
    unfold checkDiv210Fuel at h
    split_ifs at h with hle h1
    · intro m hm1 hm2; omega
    · intro m hm1 hm2 hmpos hdvd
      have rfl_m : m = lo := by omega
      subst rfl_m
      simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
      rcases h with (h0 | hmod) | hmem
      · omega
      · exact absurd (Nat.mod_eq_zero_of_dvd hdvd) hmod
      · exact hmem
    · simp only [Bool.and_eq_true] at h
      have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
      intro m hm1 hm2 hmpos hdvd
      by_cases hmid : m < (lo + hi) / 2
      · exact checkDiv210Fuel_sound d lo ((lo + hi) / 2) (by omega) h.1 m hm1 hmid hmpos hdvd
      · exact checkDiv210Fuel_sound d ((lo + hi) / 2) hi (by omega) h.2 m (by omega) hm2 hmpos hdvd

private lemma checkDiv210_ok : checkDiv210Fuel 8 1 211 = true := by decide

private lemma sqf_dvd_210_mem {a : ℕ} (ha : 0 < a) (h2 : ¬ 4 ∣ a) (h3 : ¬ 9 ∣ a)
    (h5 : ¬ 25 ∣ a) (h7 : ¬ 49 ∣ a) (hp : ∀ p, p.Prime → p ∣ a → p < 8) :
    a ∈ ({1, 2, 3, 5, 6, 7, 10, 14, 15, 21, 30, 35, 42, 70, 105, 210} : Finset ℕ) := by
  have hdvd : a ∣ 210 := by
    rw [← Nat.factorization_le_iff_dvd ha.ne' (by norm_num)]
    intro q
    by_cases hq : q.Prime
    · by_cases hqd : q ∣ a
      · have hq8 := hp q hq hqd
        have hq2 := hq.two_le
        have hq2357 : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 := by
          have hnp4 : ¬ Nat.Prime 4 := by decide
          have hnp6 : ¬ Nat.Prime 6 := by decide
          interval_cases q <;> simp_all
        have hle1 : a.factorization q ≤ 1 := by
          by_contra hgt; push Not at hgt
          have hsq : q ^ 2 ∣ a := (hq.pow_dvd_iff_le_factorization ha.ne').mpr hgt
          rcases hq2357 with rfl | rfl | rfl | rfl <;> simp_all
        have h210 : 1 ≤ (210 : ℕ).factorization q := by
          rcases hq2357 with rfl | rfl | rfl | rfl <;>
            exact (hq.dvd_iff_one_le_factorization (by norm_num)).mp (by norm_num)
        omega
      · rw [Nat.factorization_eq_zero_of_not_dvd hqd]; exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime _ hq]; exact Nat.zero_le _
  have hle : a ≤ 210 := Nat.le_of_dvd (by norm_num) hdvd
  have hmem := checkDiv210Fuel_sound 8 1 211 (by norm_num) checkDiv210_ok a ha (by omega) ha hdvd
  simpa using hmem

private lemma ESCounterexample.no_l2_k8 (E : ESCounterexample) (hl2 : E.l = 2) (hk8 : E.k = 8) :
    False := by
  obtain ⟨A, hA_eq⟩ : ∃ A : Finset ℕ, A = (Icc 1 8).image E.a := ⟨_, rfl⟩
  have hinj : Set.InjOn E.a (Icc 1 8 : Set ℕ) := fun i hi j hj h =>
    E.a_inj (hk8 ▸ hi) (hk8 ▸ hj) h
  have hsub : A ⊆ ({1, 2, 3, 5, 6, 7, 10, 14, 15, 21, 30, 35, 42, 70, 105, 210} : Finset ℕ) := by
    intro y hy
    rw [hA_eq] at hy; rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    exact sqf_dvd_210_mem (E.a_pos i)
      (by simpa using E.a_not_dvd_sq hl2 hi1 (by norm_num : Nat.Prime 2))
      (by simpa using E.a_not_dvd_sq hl2 hi1 (by norm_num : Nat.Prime 3))
      (by simpa using E.a_not_dvd_sq hl2 hi1 (by norm_num : Nat.Prime 5))
      (by simpa using E.a_not_dvd_sq hl2 hi1 (by norm_num : Nat.Prime 7))
      (fun p hp hdvd => by have := E.a_prime_lt_k (hk8 ▸ hi) hp hdvd; omega)
  have hcardA : A.card = 8 := by rw [hA_eq, Finset.card_image_of_injOn hinj]; simp
  -- Helper: #{y ∈ A : p ∣ y} ≤ ∑ i ∈ Icc 1 8, v_p(a_i)
  have hcnt_le : ∀ p, p.Prime →
      (A.filter (fun y => p ∣ y)).card ≤ ∑ i ∈ Icc 1 8, (E.a i).factorization p := by
    intro p hp
    have heq : ∑ i ∈ Icc 1 8, (E.a i).factorization p = ∑ y ∈ A, y.factorization p :=
      by rw [hA_eq]; exact (Finset.sum_image (f := fun y => y.factorization p) hinj).symm
    rw [heq, Finset.card_filter]
    refine Finset.sum_le_sum fun y hy => ?_
    rw [hA_eq] at hy; rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
    split_ifs with hd
    · exact (hp.dvd_iff_one_le_factorization (E.a_pos i).ne').mp hd
    · exact Nat.zero_le _
  have hcnt2 : (A.filter (fun y => 2 ∣ y)).card ≤ 3 := by
    have h1 := E.sum_a_factorization_le_c3 hl2 (by norm_num : Nat.Prime 2)
    rw [hk8] at h1
    have h2 := hcnt_le 2 (by norm_num)
    omega
  have hcnt3 : (A.filter (fun y => 3 ∣ y)).card ≤ 3 := by
    have h1 := E.sum_a_factorization_le_c1 hl2 (by norm_num : Nat.Prime 3)
    rw [hk8] at h1
    have h2 := hcnt_le 3 (by norm_num)
    omega
  have hcnt5 : (A.filter (fun y => 5 ∣ y)).card ≤ 2 := by
    have h1 := E.sum_a_factorization_le_c1 hl2 (by norm_num : Nat.Prime 5)
    rw [hk8] at h1
    have h2 := hcnt_le 5 (by norm_num)
    omega
  have hcnt7 : (A.filter (fun y => 7 ∣ y)).card ≤ 2 := by
    have h1 := E.sum_a_factorization_le_c1 hl2 (by norm_num : Nat.Prime 7)
    rw [hk8] at h1
    have h2 := hcnt_le 7 (by norm_num)
    omega
  -- Split A into A57 = {y ∈ A : 5 ∣ y ∨ 7 ∣ y} and A_rest ⊆ {1, 2, 3, 6}
  obtain ⟨A5, hA5_def⟩ : ∃ S, S = A.filter (fun y => 5 ∣ y) := ⟨_, rfl⟩
  obtain ⟨A7, hA7_def⟩ : ∃ S, S = A.filter (fun y => 7 ∣ y) := ⟨_, rfl⟩
  obtain ⟨A57, hA57_def⟩ : ∃ S, S = A.filter (fun y => 5 ∣ y ∨ 7 ∣ y) := ⟨_, rfl⟩
  have hA57_eq : A57 = A5 ∪ A7 := by
    rw [hA57_def, hA5_def, hA7_def]; ext y; simp [and_or_left]
  have hA57_card : A57.card ≤ 4 := by
    rw [hA57_eq]
    have := Finset.card_union_le A5 A7
    rw [← hA5_def] at hcnt5; rw [← hA7_def] at hcnt7; omega
  have hrest_sub : A.filter (fun y => ¬ (5 ∣ y ∨ 7 ∣ y)) ⊆ {1, 2, 3, 6} := by
    intro y hy
    have hyA := (Finset.mem_filter.mp hy).1
    have hnot := (Finset.mem_filter.mp hy).2
    have hmem := hsub hyA
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hsum_part := Finset.card_filter_add_card_filter_not (s := A) (p := fun y => 5 ∣ y ∨ 7 ∣ y)
  rw [← hA57_def] at hsum_part
  have hrest_le4 : (A.filter (fun y => ¬ (5 ∣ y ∨ 7 ∣ y))).card ≤ 4 :=
    le_trans (Finset.card_le_card hrest_sub) (by decide)
  have hA57_eq4 : A57.card = 4 := by omega
  have hrest_eq4 : (A.filter (fun y => ¬ (5 ∣ y ∨ 7 ∣ y))).card = 4 := by omega
  have h1236_sub : ({1, 2, 3, 6} : Finset ℕ) ⊆ A := by
    have heq := Finset.eq_of_subset_of_card_le hrest_sub (by rw [hrest_eq4]; decide)
    rw [← heq]; exact Finset.filter_subset _ _
  -- From |A5 ∪ A7| = 4, |A5| ≤ 2, |A7| ≤ 2: |A5| = 2, |A7| = 2, Disjoint A5 A7!
  have hA5_eq2 : A5.card = 2 := by
    have := Finset.card_union_le A5 A7; rw [← hA57_eq] at this; rw [← hA5_def] at hcnt5; rw [← hA7_def] at hcnt7; omega
  have hA7_eq2 : A7.card = 2 := by
    have := Finset.card_union_le A5 A7; rw [← hA57_eq] at this; rw [← hA5_def] at hcnt5; rw [← hA7_def] at hcnt7; omega
  have hdisj57 : Disjoint A5 A7 := by
    rw [Finset.disjoint_iff_inter_eq_empty]
    have h := Finset.card_union_add_card_inter A5 A7
    rw [← hA57_eq, hA57_eq4, hA5_eq2, hA7_eq2] at h
    exact Finset.card_eq_zero.mp (by omega)
  -- In A57, at most 1 element is even (since 2, 6 ∈ A \ A57) and at most 1 is mult of 3 (since 3, 6 ∈ A \ A57)
  have hA57_ev : (A57.filter (fun y => 2 ∣ y)).card ≤ 1 := by
    have hsub_ev : A57.filter (fun y => 2 ∣ y) ∪ {2, 6} ⊆ A.filter (fun y => 2 ∣ y) := by
      intro y hy
      rw [hA57_def] at hy
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hy ⊢
      rcases hy with ⟨⟨hyA, _⟩, h2⟩ | rfl | rfl
      · exact ⟨hyA, h2⟩
      · exact ⟨h1236_sub (by decide), by norm_num⟩
      · exact ⟨h1236_sub (by decide), by norm_num⟩
    have hdisj : Disjoint (A57.filter (fun y => 2 ∣ y)) {2, 6} := by
      rw [Finset.disjoint_right]
      intro y hy hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rw [hA57_def] at hmem
      have h57 := (Finset.mem_filter.mp (Finset.mem_filter.mp hmem).1).2
      rcases hy with rfl | rfl <;> omega
    have hc := Finset.card_le_card hsub_ev
    rw [Finset.card_union_of_disjoint hdisj] at hc
    have h26 : ({2, 6} : Finset ℕ).card = 2 := by decide
    omega
  have hA57_3 : (A57.filter (fun y => 3 ∣ y)).card ≤ 1 := by
    have hsub_3 : A57.filter (fun y => 3 ∣ y) ∪ {3, 6} ⊆ A.filter (fun y => 3 ∣ y) := by
      intro y hy
      rw [hA57_def] at hy
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hy ⊢
      rcases hy with ⟨⟨hyA, _⟩, h3⟩ | rfl | rfl
      · exact ⟨hyA, h3⟩
      · exact ⟨h1236_sub (by decide), by norm_num⟩
      · exact ⟨h1236_sub (by decide), by norm_num⟩
    have hdisj : Disjoint (A57.filter (fun y => 3 ∣ y)) {3, 6} := by
      rw [Finset.disjoint_right]
      intro y hy hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rw [hA57_def] at hmem
      have h57 := (Finset.mem_filter.mp (Finset.mem_filter.mp hmem).1).2
      rcases hy with rfl | rfl <;> omega
    have hc := Finset.card_le_card hsub_3
    rw [Finset.card_union_of_disjoint hdisj] at hc
    have h36 : ({3, 6} : Finset ℕ).card = 2 := by decide
    omega
  -- Only 5 and 7 in A57 are coprime to 6 → at least 2 elements of A57 are div by 2 or 3 → |A57_3| = 1 → |A_3| = 3!
  have hA57_cop6 : (A57.filter (fun y => ¬ (2 ∣ y ∨ 3 ∣ y))).card ≤ 2 := by
    have hsub57 : A57.filter (fun y => ¬ (2 ∣ y ∨ 3 ∣ y)) ⊆ {5, 7} := by
      intro y hy
      have hy1 := (Finset.mem_filter.mp hy).1
      have hnot := (Finset.mem_filter.mp hy).2
      rw [hA57_def] at hy1
      have hyA := (Finset.mem_filter.mp hy1).1
      have h57 := (Finset.mem_filter.mp hy1).2
      have hno35 : ¬ (5 ∣ y ∧ 7 ∣ y) := fun ⟨h5, h7⟩ =>
        Finset.disjoint_left.mp hdisj57 (hA5_def ▸ Finset.mem_filter.mpr ⟨hyA, h5⟩)
          (hA7_def ▸ Finset.mem_filter.mpr ⟨hyA, h7⟩)
      have hm := hsub hyA
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    exact le_trans (Finset.card_le_card hsub57) (by decide)
  have hA57_3_eq1 : (A57.filter (fun y => 3 ∣ y)).card = 1 := by
    have hsp := Finset.card_filter_add_card_filter_not (s := A57) (p := fun y => 2 ∣ y ∨ 3 ∣ y)
    have hun : (A57.filter (fun y => 2 ∣ y ∨ 3 ∣ y)).card ≤
        (A57.filter (fun y => 2 ∣ y)).card + (A57.filter (fun y => 3 ∣ y)).card := by
      have : A57.filter (fun y => 2 ∣ y ∨ 3 ∣ y) =
          A57.filter (fun y => 2 ∣ y) ∪ A57.filter (fun y => 3 ∣ y) := by
        ext y; simp [and_or_left]
      rw [this]; exact Finset.card_union_le _ _
    omega
  -- Now work on indices Icc 1 8!
  -- 1. Two indices with 7 ∣ a_i → MUST be 1 and 8!
  have hI7_card : ((Icc 1 8).filter (fun i => 7 ∣ E.a i)).card = 2 := by
    have : A7 = ((Icc 1 8).filter (fun i => 7 ∣ E.a i)).image E.a := by rw [hA7_def, hA_eq, Finset.filter_image]
    rw [← hA7_eq2, this, Finset.card_image_of_injOn (hinj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]
  have h7_18 : 7 ∣ E.a 1 ∧ 7 ∣ E.a 8 := by
    have hsub7 : (Icc 1 8).filter (fun i => 7 ∣ E.a i) ⊆ (Icc 1 8).filter (fun i => 7 ∣ E.n + i) := by
      intro i hi; simp only [Finset.mem_filter] at hi ⊢
      exact ⟨hi.1, dvd_trans hi.2 (E.a_dvd_n_add (Finset.mem_Icc.mp hi.1).1)⟩
    have hcard_n7 : 2 ≤ ((Icc 1 8).filter (fun i => 7 ∣ E.n + i)).card :=
      hI7_card ▸ Finset.card_le_card hsub7
    have hn7_ub := (card_filter_dvd_Icc_bounds E.n 8 7 (by norm_num)).2
    have hcard_n7_eq : ((Icc 1 8).filter (fun i => 7 ∣ E.n + i)).card = 2 := by omega
    have heq7 := Finset.eq_of_subset_of_card_le hsub7 (by omega)
    -- Only pair at distance 7 in Icc 1 8 is {1, 8}!
    have hmod7 : (E.n + 1) % 7 = 0 := by
      rw [card_filter_dvd_Icc E.n 8 7 (by norm_num)] at hcard_n7_eq
      omega
    have h1 : 1 ∈ (Icc 1 8).filter (fun i => 7 ∣ E.n + i) := by
      simp only [Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨by omega, by omega⟩, Nat.dvd_of_mod_eq_zero hmod7⟩
    have h8 : 8 ∈ (Icc 1 8).filter (fun i => 7 ∣ E.n + i) := by
      simp only [Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨by omega, by omega⟩, by omega⟩
    rw [← heq7] at h1 h8
    exact ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h8).2⟩
  -- 2. Two indices with 5 ∣ a_i, neither in {1, 8} (since Disjoint A5 A7) → MUST be 2 and 7!
  have hI5_card : ((Icc 1 8).filter (fun i => 5 ∣ E.a i)).card = 2 := by
    have : A5 = ((Icc 1 8).filter (fun i => 5 ∣ E.a i)).image E.a := by rw [hA5_def, hA_eq, Finset.filter_image]
    rw [← hA5_eq2, this, Finset.card_image_of_injOn (hinj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]
  have h5_27 : 5 ∣ E.a 2 ∧ 5 ∣ E.a 7 := by
    have hsub5 : (Icc 1 8).filter (fun i => 5 ∣ E.a i) ⊆ (Icc 1 8).filter (fun i => 5 ∣ E.n + i) := by
      intro i hi; simp only [Finset.mem_filter] at hi ⊢
      exact ⟨hi.1, dvd_trans hi.2 (E.a_dvd_n_add (Finset.mem_Icc.mp hi.1).1)⟩
    have hn5_ub := (card_filter_dvd_Icc_bounds E.n 8 5 (by norm_num)).2
    have hcard_n5_eq : ((Icc 1 8).filter (fun i => 5 ∣ E.n + i)).card = 2 := by
      have := Finset.card_le_card hsub5; omega
    have heq5 := Finset.eq_of_subset_of_card_le hsub5 (by omega)
    have hnot5_1 : ¬ 5 ∣ E.a 1 := fun h5 =>
      Finset.disjoint_left.mp hdisj57
        (hA5_def ▸ Finset.mem_filter.mpr ⟨hA_eq ▸ Finset.mem_image_of_mem _ (by decide), h5⟩)
        (hA7_def ▸ Finset.mem_filter.mpr ⟨hA_eq ▸ Finset.mem_image_of_mem _ (by decide), h7_18.1⟩)
    have hnot5_8 : ¬ 5 ∣ E.a 8 := fun h5 =>
      Finset.disjoint_left.mp hdisj57
        (hA5_def ▸ Finset.mem_filter.mpr ⟨hA_eq ▸ Finset.mem_image_of_mem _ (by decide), h5⟩)
        (hA7_def ▸ Finset.mem_filter.mpr ⟨hA_eq ▸ Finset.mem_image_of_mem _ (by decide), h7_18.2⟩)
    have hnotn5_1 : ¬ 5 ∣ E.n + 1 := fun h => hnot5_1 (by
      have hm : 1 ∈ (Icc 1 8).filter (fun i => 5 ∣ E.n + i) :=
        Finset.mem_filter.mpr ⟨by decide, h⟩
      rw [← heq5] at hm; exact (Finset.mem_filter.mp hm).2)
    have hnotn5_8 : ¬ 5 ∣ E.n + 8 := fun h => hnot5_8 (by
      have hm : 8 ∈ (Icc 1 8).filter (fun i => 5 ∣ E.n + i) :=
        Finset.mem_filter.mpr ⟨by decide, h⟩
      rw [← heq5] at hm; exact (Finset.mem_filter.mp hm).2)
    rw [card_filter_dvd_Icc E.n 8 5 (by norm_num)] at hcard_n5_eq
    have hmod5 : (E.n + 2) % 5 = 0 := by omega
    have h2 : 2 ∈ (Icc 1 8).filter (fun i => 5 ∣ E.n + i) :=
      Finset.mem_filter.mpr ⟨by decide, Nat.dvd_of_mod_eq_zero hmod5⟩
    have h7 : 7 ∈ (Icc 1 8).filter (fun i => 5 ∣ E.n + i) :=
      Finset.mem_filter.mpr ⟨by decide, by omega⟩
    rw [← heq5] at h2 h7
    exact ⟨(Finset.mem_filter.mp h2).2, (Finset.mem_filter.mp h7).2⟩
  -- 3. Exactly 3 indices with 3 ∣ a_i (since {3, 6} ⊆ A \ A57 and |A57_3| = 1) → MUST be {1,4,7} or {2,5,8}!
  have hA3_eq3 : (A.filter (fun y => 3 ∣ y)).card = 3 := by
    have hsub3 : A57.filter (fun y => 3 ∣ y) ∪ {3, 6} ⊆ A.filter (fun y => 3 ∣ y) := by
      intro y hy
      rw [hA57_def] at hy
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hy ⊢
      rcases hy with ⟨⟨hyA, _⟩, h3⟩ | rfl | rfl
      · exact ⟨hyA, h3⟩
      · exact ⟨h1236_sub (by decide), by norm_num⟩
      · exact ⟨h1236_sub (by decide), by norm_num⟩
    have hdisj : Disjoint (A57.filter (fun y => 3 ∣ y)) {3, 6} := by
      rw [Finset.disjoint_right]
      intro y hy hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rw [hA57_def] at hmem
      have h57 := (Finset.mem_filter.mp (Finset.mem_filter.mp hmem).1).2
      rcases hy with rfl | rfl <;> omega
    have hc := Finset.card_le_card hsub3
    rw [Finset.card_union_of_disjoint hdisj, hA57_3_eq1] at hc
    have h36 : ({3, 6} : Finset ℕ).card = 2 := by decide
    omega
  have hI3_card : ((Icc 1 8).filter (fun i => 3 ∣ E.a i)).card = 3 := by
    have him : A.filter (fun y => 3 ∣ y) = ((Icc 1 8).filter (fun i => 3 ∣ E.a i)).image E.a := by
      rw [hA_eq, Finset.filter_image]
    have hc := Finset.card_image_of_injOn (hinj.mono (Finset.coe_subset.mpr (Finset.filter_subset (fun i => 3 ∣ E.a i) (Icc 1 8))))
    rw [← him, hA3_eq3] at hc; exact hc.symm
  have hsub3 : (Icc 1 8).filter (fun i => 3 ∣ E.a i) ⊆ (Icc 1 8).filter (fun i => 3 ∣ E.n + i) := by
    intro i hi; simp only [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, dvd_trans hi.2 (E.a_dvd_n_add (Finset.mem_Icc.mp hi.1).1)⟩
  have hn3_ub := (card_filter_dvd_Icc_bounds E.n 8 3 (by norm_num)).2
  have hcard_n3_eq : ((Icc 1 8).filter (fun i => 3 ∣ E.n + i)).card = 3 := by
    have := Finset.card_le_card hsub3; omega
  have heq3 := Finset.eq_of_subset_of_card_le hsub3 (by omega)
  rw [card_filter_dvd_Icc E.n 8 3 (by norm_num)] at hcard_n3_eq
  have hmod3 : (E.n + 1) % 3 = 0 ∨ (E.n + 2) % 3 = 0 := by omega
  rcases hmod3 with hm1 | hm2
  · -- Case 3 ∣ n+1, n+4, n+7 → BOTH a_1 and a_7 are in A57_3!
    have h3_1 : 3 ∣ E.a 1 := by
      have hm : 1 ∈ (Icc 1 8).filter (fun i => 3 ∣ E.n + i) :=
        Finset.mem_filter.mpr ⟨by decide, Nat.dvd_of_mod_eq_zero hm1⟩
      rw [← heq3] at hm; exact (Finset.mem_filter.mp hm).2
    have h3_7 : 3 ∣ E.a 7 := by
      have hm : 7 ∈ (Icc 1 8).filter (fun i => 3 ∣ E.n + i) :=
        Finset.mem_filter.mpr ⟨by decide, by omega⟩
      rw [← heq3] at hm; exact (Finset.mem_filter.mp hm).2
    have hne : E.a 1 ≠ E.a 7 := fun h => by
      have := hinj (by decide : 1 ∈ Icc 1 8) (by decide : 7 ∈ Icc 1 8) h; omega
    have hsub2 : ({E.a 1, E.a 7} : Finset ℕ) ⊆ A57.filter (fun y => 3 ∣ y) := by
      intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hA57_def ▸ Finset.mem_filter.mpr
          ⟨hA_eq ▸ Finset.mem_image_of_mem _ (by decide), Or.inr h7_18.1⟩, h3_1⟩
      · exact Finset.mem_filter.mpr ⟨hA57_def ▸ Finset.mem_filter.mpr
          ⟨hA_eq ▸ Finset.mem_image_of_mem _ (by decide), Or.inl h5_27.2⟩, h3_7⟩
    have hc := Finset.card_le_card hsub2
    rw [Finset.card_pair hne] at hc
    omega
  · -- Case 3 ∣ n+2, n+5, n+8 → BOTH a_2 and a_8 are in A57_3!
    have h3_2 : 3 ∣ E.a 2 := by
      have hm : 2 ∈ (Icc 1 8).filter (fun i => 3 ∣ E.n + i) :=
        Finset.mem_filter.mpr ⟨by decide, Nat.dvd_of_mod_eq_zero hm2⟩
      rw [← heq3] at hm; exact (Finset.mem_filter.mp hm).2
    have h3_8 : 3 ∣ E.a 8 := by
      have hm : 8 ∈ (Icc 1 8).filter (fun i => 3 ∣ E.n + i) :=
        Finset.mem_filter.mpr ⟨by decide, by omega⟩
      rw [← heq3] at hm; exact (Finset.mem_filter.mp hm).2
    have hne : E.a 2 ≠ E.a 8 := fun h => by
      have := hinj (by decide : 2 ∈ Icc 1 8) (by decide : 8 ∈ Icc 1 8) h; omega
    have hsub2 : ({E.a 2, E.a 8} : Finset ℕ) ⊆ A57.filter (fun y => 3 ∣ y) := by
      intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hA57_def ▸ Finset.mem_filter.mpr
          ⟨hA_eq ▸ Finset.mem_image_of_mem _ (by decide), Or.inl h5_27.1⟩, h3_2⟩
      · exact Finset.mem_filter.mpr ⟨hA57_def ▸ Finset.mem_filter.mpr
          ⟨hA_eq ▸ Finset.mem_image_of_mem _ (by decide), Or.inr h7_18.2⟩, h3_8⟩
    have hc := Finset.card_le_card hsub2
    rw [Finset.card_pair hne] at hc
    omega

/-!
### Analytic proof of `l = 2` for all `k ≥ 550`
-/

/-- Mod-36 upper bound on the number of `m ∈ [1, N]` with `4 ∤ m ∧ 9 ∤ m`: `3 * cnt ≤ 2 * N + 4`. -/
private lemma nat_div_ge (a d : ℕ) (hd : 0 < d) : a ≤ d * (a / d) + (d - 1) := by
  have h1 := Nat.div_add_mod a d; have h2 := Nat.mod_lt a hd; omega

private lemma card_no_4_9_le (N : ℕ) :
    3 * ((Icc 1 N).filter (fun m => ¬ 4 ∣ m ∧ ¬ 9 ∣ m)).card ≤ 2 * N + 4 := by
  set S := Icc 1 N
  set S4 := S.filter (fun m => 4 ∣ m)
  set S9 := S.filter (fun m => 9 ∣ m)
  set S36 := S.filter (fun m => 36 ∣ m)
  have h4 : S4.card = N / 4 := by simpa [S, S4] using card_filter_dvd_Icc 0 N 4 (by norm_num)
  have h9 : S9.card = N / 9 := by simpa [S, S9] using card_filter_dvd_Icc 0 N 9 (by norm_num)
  have h36 : S36.card = N / 36 := by simpa [S, S36] using card_filter_dvd_Icc 0 N 36 (by norm_num)
  have hinter : S4 ∩ S9 = S36 := by
    ext m; simp only [S4, S9, S36, Finset.mem_inter, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hm, h4m⟩, ⟨_, h9m⟩⟩; exact ⟨hm, by omega⟩
    · rintro ⟨hm, h36m⟩; exact ⟨⟨hm, by omega⟩, ⟨hm, by omega⟩⟩
  have hun : S.filter (fun m => 4 ∣ m ∨ 9 ∣ m) = S4 ∪ S9 := by
    ext m; simp [S4, S9, and_or_left]
  have hpart := Finset.card_filter_add_card_filter_not (s := S) (p := fun m => 4 ∣ m ∨ 9 ∣ m)
  have hneg : S.filter (fun m => ¬ (4 ∣ m ∨ 9 ∣ m)) = S.filter (fun m => ¬ 4 ∣ m ∧ ¬ 9 ∣ m) := by
    ext m; simp [not_or]
  have hu := Finset.card_union_add_card_inter S4 S9
  have hScard : S.card = N := by simp [S]
  rw [hun, hneg, hScard] at hpart
  rw [hinter, h4, h9, h36] at hu
  have hq : N = 36 * (N / 36) + N % 36 := (Nat.div_add_mod N 36).symm
  have hr : N % 36 < 36 := Nat.mod_lt N (by norm_num)
  have hq4 : N / 4 = 9 * (N / 36) + (N % 36) / 4 := by
    conv_lhs => rw [hq]
    rw [show 36 * (N / 36) + N % 36 = N % 36 + 4 * (9 * (N / 36)) by ring,
      Nat.add_mul_div_left _ _ (by norm_num)]
    ring
  have hq9 : N / 9 = 4 * (N / 36) + (N % 36) / 9 := by
    conv_lhs => rw [hq]
    rw [show 36 * (N / 36) + N % 36 = N % 36 + 9 * (4 * (N / 36)) by ring,
      Nat.add_mul_div_left _ _ (by norm_num)]
    ring
  have hsmall : ∀ r < 36, r ≤ 3 * (r / 4) + 3 * (r / 9) + 4 := by decide
  have hs := hsmall (N % 36) hr
  omega

private def l2d2 (k : ℕ) : ℕ :=
  ((k - 1) / 2 + (k - 1) / 4 + (k - 1) / 8 + (k - 1) / 16 + (k - 1) / 32) -
    ((k + 1) / 2 + (k + 7) / 8 + (k + 31) / 32 - k / 4 - k / 16)
private def l2d3 (k : ℕ) : ℕ :=
  ((k - 1) / 3 + (k - 1) / 9 + (k - 1) / 27) - ((k + 2) / 3 + (k + 26) / 27 - k / 9)
private def l2d5 (k : ℕ) : ℕ :=
  ((k - 1) / 5 + (k - 1) / 25) - ((k + 4) / 5 + (k + 124) / 125 - k / 25)
private def l2d7 (k : ℕ) : ℕ :=
  ((k - 1) / 7 + (k - 1) / 49) - ((k + 6) / 7 + (k + 342) / 343 - k / 49)

private lemma div_add_sub_one (k p : ℕ) (hk : 1 ≤ k) (hp : 0 < p) :
    (k + p - 1) / p = (k - 1) / p + 1 := by
  rw [show k + p - 1 = (k - 1) + p by omega, Nat.add_div_right _ hp]

private lemma l2d2_props (k : ℕ) (hk : 135 ≤ k) :
    l2d2 k + ((k + 1) / 2 + (k + 7) / 8 + (k + 31) / 32 - k / 4 - k / 16) ≤
      (k - 1) / 2 + (k - 1) / 4 + (k - 1) / 8 + (k - 1) / 16 + (k - 1) / 32 + 1 ∧
    20 * k ≤ 32 * l2d2 k + 288 := by
  unfold l2d2
  have hk1 : k - 1 + 1 = k := by omega
  have he2 : (k + 1) / 2 = (k - 1) / 2 + 1 := div_add_sub_one k 2 (by omega) (by norm_num)
  have he8 : (k + 7) / 8 = (k - 1) / 8 + 1 := div_add_sub_one k 8 (by omega) (by norm_num)
  have he32 : (k + 31) / 32 = (k - 1) / 32 + 1 := div_add_sub_one k 32 (by omega) (by norm_num)
  rw [he2, he8, he32]
  have ha4 := nat_div_ge (k - 1) 4 (by norm_num)
  have ha16 := nat_div_ge (k - 1) 16 (by norm_num)
  have hc4 := nat_div_ge k 4 (by norm_num)
  have hc16 := nat_div_ge k 16 (by norm_num)
  have hS : 20 * k ≤ 32 * ((k - 1) / 4 + k / 4 + (k - 1) / 16 + k / 16) + 126 := by linarith
  have hZ_le : k / 4 + k / 16 ≤ (k - 1) / 2 + (k - 1) / 8 + (k - 1) / 32 + 3 := by
    have h1 : k / 4 ≤ (k - 1) / 2 + 1 := by omega
    have h2 : k / 16 ≤ (k - 1) / 8 + 1 := by omega
    omega
  have hsub : (k - 1) / 2 + 1 + ((k - 1) / 8 + 1) + ((k - 1) / 32 + 1) - k / 4 - k / 16 =
      ((k - 1) / 2 + (k - 1) / 8 + (k - 1) / 32 + 3) - (k / 4 + k / 16) := by
    rw [Nat.sub_sub]; ring_nf
  have hadd : (k - 1) / 2 + (k - 1) / 4 + (k - 1) / 8 + (k - 1) / 16 + (k - 1) / 32 =
      ((k - 1) / 2 + (k - 1) / 8 + (k - 1) / 32) + ((k - 1) / 4 + (k - 1) / 16) := by ring
  rw [hsub, hadd]
  have hS2 : 20 * k ≤ 32 * (((k - 1) / 4 + (k - 1) / 16) + (k / 4 + k / 16)) + 126 := by linarith
  clear hk1 he2 he8 he32 ha4 ha16 hc4 hc16 hS hsub hadd
  generalize ((k - 1) / 2 + (k - 1) / 8 + (k - 1) / 32) = X at hZ_le ⊢
  generalize ((k - 1) / 4 + (k - 1) / 16) = Y at hS2 ⊢
  generalize (k / 4 + k / 16) = Z at hZ_le hS2 ⊢
  constructor <;> omega

private lemma l2d3_props (k : ℕ) (hk : 135 ≤ k) :
    l2d3 k + ((k + 2) / 3 + (k + 26) / 27 - k / 9) ≤
      (k - 1) / 3 + (k - 1) / 9 + (k - 1) / 27 + 1 ∧
    6 * k ≤ 27 * l2d3 k + 162 := by
  unfold l2d3
  have hk1 : k - 1 + 1 = k := by omega
  have he3 : (k + 2) / 3 = (k - 1) / 3 + 1 := div_add_sub_one k 3 (by omega) (by norm_num)
  have he27 : (k + 26) / 27 = (k - 1) / 27 + 1 := div_add_sub_one k 27 (by omega) (by norm_num)
  rw [he3, he27]
  have ha9 := nat_div_ge (k - 1) 9 (by norm_num)
  have hc9 := nat_div_ge k 9 (by norm_num)
  have hS : 6 * k ≤ 27 * ((k - 1) / 9 + k / 9) + 51 := by linarith
  have hZ_le : k / 9 ≤ (k - 1) / 3 + (k - 1) / 27 + 2 := by
    have h1 : k / 9 ≤ (k - 1) / 3 + 1 := by omega
    omega
  have hsub : (k - 1) / 3 + 1 + ((k - 1) / 27 + 1) - k / 9 =
      ((k - 1) / 3 + (k - 1) / 27 + 2) - k / 9 := by ring_nf
  have hadd : (k - 1) / 3 + (k - 1) / 9 + (k - 1) / 27 =
      ((k - 1) / 3 + (k - 1) / 27) + (k - 1) / 9 := by ring
  rw [hsub, hadd]
  clear hk1 he3 he27 ha9 hc9 hsub hadd
  generalize ((k - 1) / 3 + (k - 1) / 27) = X at hZ_le ⊢
  generalize ((k - 1) / 9) = Y at hS ⊢
  generalize (k / 9) = Z at hZ_le hS ⊢
  constructor <;> omega

private lemma l2d5_props (k : ℕ) (hk : 135 ≤ k) :
    l2d5 k + ((k + 4) / 5 + (k + 124) / 125 - k / 25) ≤
      (k - 1) / 5 + (k - 1) / 25 + 1 ∧
    9 * k ≤ 125 * l2d5 k + 500 := by
  unfold l2d5
  have hk1 : k - 1 + 1 = k := by omega
  have he5 : (k + 4) / 5 = (k - 1) / 5 + 1 := div_add_sub_one k 5 (by omega) (by norm_num)
  rw [he5]
  have ha25 := nat_div_ge (k - 1) 25 (by norm_num)
  have hc25 := nat_div_ge k 25 (by norm_num)
  have hb125 := Nat.mul_div_le (k + 124) 125
  have hS : 9 * k + 125 * ((k + 124) / 125) ≤ 125 * ((k - 1) / 25 + k / 25) + 369 := by linarith
  have hZ_le : k / 25 ≤ (k - 1) / 5 + 1 + (k + 124) / 125 := by
    have h1 : k / 25 ≤ (k - 1) / 5 + 1 := by omega
    omega
  clear hk1 he5 ha25 hc25 hb125
  generalize ((k - 1) / 5) = X at hZ_le ⊢
  generalize ((k - 1) / 25) = Y at hS ⊢
  generalize (k / 25) = Z at hZ_le hS ⊢
  generalize ((k + 124) / 125) = W at hZ_le hS ⊢
  constructor <;> omega

private lemma l2d7_props (k : ℕ) (hk : 135 ≤ k) :
    l2d7 k + ((k + 6) / 7 + (k + 342) / 343 - k / 49) ≤
      (k - 1) / 7 + (k - 1) / 49 + 1 ∧
    13 * k ≤ 343 * l2d7 k + 1372 := by
  unfold l2d7
  have hk1 : k - 1 + 1 = k := by omega
  have he7 : (k + 6) / 7 = (k - 1) / 7 + 1 := div_add_sub_one k 7 (by omega) (by norm_num)
  rw [he7]
  have ha49 := nat_div_ge (k - 1) 49 (by norm_num)
  have hc49 := nat_div_ge k 49 (by norm_num)
  have hb343 := Nat.mul_div_le (k + 342) 343
  have hS : 13 * k + 343 * ((k + 342) / 343) ≤ 343 * ((k - 1) / 49 + k / 49) + 1021 := by linarith
  have hZ_le : k / 49 ≤ (k - 1) / 7 + 1 + (k + 342) / 343 := by
    have h1 : k / 49 ≤ (k - 1) / 7 + 1 := by omega
    omega
  clear hk1 he7 ha49 hc49 hb343
  generalize ((k - 1) / 7) = X at hZ_le ⊢
  generalize ((k - 1) / 49) = Y at hS ⊢
  generalize (k / 49) = Z at hZ_le hS ⊢
  generalize ((k + 342) / 343) = W at hZ_le hS ⊢
  constructor <;> omega

/-- Product lower bound for `k ≥ 3` distinct positive integers not divisible by `4` or `9`:
`2 * 3^(k - 2) * (k - 2)! ≤ 2^(k - 2) * ∏ a ∈ A, a`. -/
private lemma prod_no_4_9_lower {A : Finset ℕ} {k : ℕ} (hk : 3 ≤ k) (hcard : A.card = k)
    (hpos : ∀ a ∈ A, 0 < a) (h49 : ∀ a ∈ A, ¬ 4 ∣ a ∧ ¬ 9 ∣ a) :
    2 * 3 ^ (k - 2) * (k - 2).factorial ≤ 2 ^ (k - 2) * ∏ a ∈ A, a := by
  let e := A.orderEmbOfFin hcard
  have hprod_eq : ∏ a ∈ A, a = ∏ j : Fin k, e j := by
    have h1 : ∏ a ∈ Finset.univ.image (fun j : Fin k => e j), a = ∏ j : Fin k, e j :=
      Finset.prod_image (fun _ _ _ _ h => e.injective h)
    rw [← h1]
    congr 1
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun hx => ⟨(A.orderIsoOfFin hcard).symm ⟨x, hx⟩, by simp [e, Finset.orderEmbOfFin]⟩,
      fun ⟨j, hj⟩ => hj ▸ Finset.orderEmbOfFin_mem A hcard j⟩
  -- For every j : Fin k, 3 * (j.1 + 1) ≤ 2 * e j + 4, so for j.1 ≥ 2, 3 * (j.1 - 1) ≤ 2 * e j!
  have hge : ∀ j : Fin k, 3 * (j.1 + 1) ≤ 2 * e j + 4 := by
    intro j
    have hsub : (Finset.univ.filter (fun t : Fin k => t ≤ j)).image (fun t => e t) ⊆
        (Icc 1 (e j)).filter (fun m => ¬ 4 ∣ m ∧ ¬ 9 ∣ m) := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨t, ht, rfl⟩
      have htj : t ≤ j := (Finset.mem_filter.mp ht).2
      have hmemA : e t ∈ A := Finset.orderEmbOfFin_mem A hcard t
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos _ hmemA, e.monotone htj⟩, h49 _ hmemA⟩
    have hc1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ e.injective] at hc1
    have hc2 : (Finset.univ.filter (fun t : Fin k => t ≤ j)).card = j.1 + 1 := by
      have hbij : (Finset.univ.filter (fun t : Fin k => t ≤ j)).card = (Finset.range (j.1 + 1)).card := by
        refine Finset.card_bij (fun t _ => t.1) ?_ ?_ ?_
        · intro t ht; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le ht)
        · intro t1 _ t2 _ h; exact Fin.ext h
        · intro r hr; have hr' := Finset.mem_range.mp hr
          exact ⟨⟨r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by exact Nat.le_of_lt_succ hr'⟩, rfl⟩
      rw [hbij, Finset.card_range]
    have hc3 := card_no_4_9_le (e j)
    omega
  have he0 : 1 ≤ e ⟨0, by omega⟩ := hpos _ (Finset.orderEmbOfFin_mem A hcard _)
  have he1 : 2 ≤ e ⟨1, by omega⟩ := by
    have hlt : e ⟨0, by omega⟩ < e ⟨1, by omega⟩ := e.strictMono (by simp)
    omega
  rw [hprod_eq]
  -- Multiply factor by factor over Fin k: factor j=0 is ≥ 1, j=1 is ≥ 2, j ≥ 2 satisfies 3*(j-1) ≤ 2*e j!
  let fL : Fin k → ℕ := fun j => if j.1 = 0 then 1 else if j.1 = 1 then 2 else 3 * (j.1 - 1)
  let fR : Fin k → ℕ := fun j => if j.1 = 0 then e j else if j.1 = 1 then e j else 2 * e j
  have hpt : ∀ j : Fin k, fL j ≤ fR j := by
    intro j
    simp only [fL, fR]
    split_ifs with h0 h1
    · have : j = ⟨0, by omega⟩ := Fin.ext h0; rw [this]; exact he0
    · have : j = ⟨1, by omega⟩ := Fin.ext h1; rw [this]; exact he1
    · have := hge j; omega
  have hprod_le : ∏ j : Fin k, fL j ≤ ∏ j : Fin k, fR j :=
    Finset.prod_le_prod fun j _ => hpt j
  -- Compute ∏ j, fL j = 2 * 3^(k - 2) * (k - 2)! and ∏ j, fR j = 2^(k - 2) * ∏ j, e j!
  have hL_eq : ∏ j : Fin k, fL j = 2 * 3 ^ (k - 2) * (k - 2).factorial := by
    have h1 : ∏ j : Fin k, fL j = ∏ j ∈ Finset.range k,
        (if j = 0 then 1 else if j = 1 then 2 else 3 * (j - 1)) := by
      rw [Finset.prod_fin_eq_prod_range]
      refine Finset.prod_congr rfl fun j hj => ?_
      simp [Finset.mem_range.mp hj, fL]
    rw [h1]
    have hsplit : Finset.range k = insert 0 (insert 1 (Icc 2 (k - 1))) := by
      ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.prod_insert (by simp), Finset.prod_insert (by simp)]
    simp only [↓reduceIte, one_ne_zero, one_mul]
    have hrest : ∏ j ∈ Icc 2 (k - 1), (if j = 0 then 1 else if j = 1 then 2 else 3 * (j - 1)) =
        ∏ j ∈ Icc 2 (k - 1), (3 * (j - 1)) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have := (Finset.mem_Icc.mp hj).1
      split_ifs <;> omega
    rw [hrest, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc,
      show k - 1 + 1 - 2 = k - 2 by omega]
    have hfac : ∏ j ∈ Icc 2 (k - 1), (j - 1) = (k - 2).factorial := by
      rw [← prod_Icc_one_eq_factorial]
      refine Finset.prod_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
      · intro a ha b hb h; have := (Finset.mem_Icc.mp ha).1; have := (Finset.mem_Icc.mp hb).1; omega
      · intro m hm; simp only [Finset.mem_Icc] at hm; exact ⟨m + 1, by simp; omega, by omega⟩
      · intro _ _; rfl
    rw [hfac]; ring
  have hR_eq : ∏ j : Fin k, fR j = 2 ^ (k - 2) * ∏ j : Fin k, e j := by
    have hmul : ∀ j : Fin k, fR j = (if j.1 < 2 then 1 else 2) * e j := by
      intro j; simp only [fR]; split_ifs <;> omega
    simp_rw [hmul, Finset.prod_mul_distrib]
    congr 1
    have h1 : ∏ j : Fin k, (if j.1 < 2 then 1 else 2) =
        ∏ j ∈ Finset.range k, (if j < 2 then 1 else 2) := by
      rw [Finset.prod_fin_eq_prod_range]
      refine Finset.prod_congr rfl fun j hj => ?_
      simp [Finset.mem_range.mp hj]
    rw [h1]
    have hsplit : Finset.range k = insert 0 (insert 1 (Icc 2 (k - 1))) := by
      ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.prod_insert (by simp), Finset.prod_insert (by simp)]
    simp only [Nat.ofNat_pos, ↓reduceIte, Nat.one_lt_ofNat, one_mul]
    have h2 : ∏ j ∈ Icc 2 (k - 1), (if j < 2 then 1 else 2) = ∏ _ ∈ Icc 2 (k - 1), 2 :=
      Finset.prod_congr rfl fun j hj => by have := (Finset.mem_Icc.mp hj).1; simp [show ¬ j < 2 by omega]
    rw [h2, Finset.prod_const, Nat.card_Icc, show k - 1 + 1 - 2 = k - 2 by omega]
  rw [hL_eq, hR_eq] at hprod_le
  exact hprod_le

private lemma ESCounterexample.l2_log_ineq (E : ESCounterexample) (hl2 : E.l = 2)
    (hk : 135 ≤ E.k) :
    1.2723 * (E.k : ℝ) - 28 ≤
      Real.log ((E.k - 1 : ℕ) : ℝ) + Chebyshev.theta ((E.k - 1 : ℕ) : ℝ) := by
  set k := E.k
  set A := (Icc 1 k).image E.a
  have hinj : Set.InjOn E.a (Icc 1 k : Set ℕ) := fun i hi j hj h => E.a_inj hi hj h
  have hcardA : A.card = k := by rw [Finset.card_image_of_injOn hinj]; simp
  have hprod_eq : ∏ i ∈ Icc 1 k, E.a i = ∏ a ∈ A, a :=
    (Finset.prod_image (f := id) hinj).symm
  -- Lower bound: 2 * 3^(k-2) * (k-2)! ≤ 2^(k-2) * ∏ a_i
  have hlb : 2 * 3 ^ (k - 2) * (k - 2).factorial ≤ 2 ^ (k - 2) * ∏ i ∈ Icc 1 k, E.a i := by
    rw [hprod_eq]
    refine prod_no_4_9_lower (by omega) hcardA ?_ ?_
    · intro a ha; rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩; exact E.a_pos i
    · intro a ha; rcases Finset.mem_image.mp ha with ⟨i, hi, rfl⟩
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      exact ⟨by simpa using E.a_not_dvd_sq hl2 hi1 (by norm_num : Nat.Prime 2),
        by simpa using E.a_not_dvd_sq hl2 hi1 (by norm_num : Nat.Prime 3)⟩
  -- Upper bound via prime factorization:
  -- 2^d2 * 3^d3 * 5^d5 * 7^d7 * (∏ i ∈ Icc 1 k, E.a i) ∣ (k - 1)! * primorial (k - 1)!
  let d2 := l2d2 k
  let d3 := l2d3 k
  let d5 := l2d5 k
  let d7 := l2d7 k
  have hub_dvd : 2 ^ d2 * 3 ^ d3 * 5 ^ d5 * 7 ^ d7 * (∏ i ∈ Icc 1 k, E.a i) ∣
      (k - 1).factorial * primorial (k - 1) := by
    have hprod_pos : 0 < ∏ i ∈ Icc 1 k, E.a i := Finset.prod_pos fun i _ => E.a_pos i
    have hL_ne : 2 ^ d2 * 3 ^ d3 * 5 ^ d5 * 7 ^ d7 * (∏ i ∈ Icc 1 k, E.a i) ≠ 0 := by positivity
    have hR_ne : (k - 1).factorial * primorial (k - 1) ≠ 0 :=
      (Nat.mul_pos (Nat.factorial_pos _) (primorial_pos _)).ne'
    rw [← Nat.factorization_le_iff_dvd hL_ne hR_ne]
    intro p
    by_cases hp : p.Prime
    · have hL_fact : (2 ^ d2 * 3 ^ d3 * 5 ^ d5 * 7 ^ d7 * (∏ i ∈ Icc 1 k, E.a i)).factorization p =
          (if p = 2 then d2 else 0) + (if p = 3 then d3 else 0) +
          (if p = 5 then d5 else 0) + (if p = 7 then d7 else 0) +
          ∑ i ∈ Icc 1 k, (E.a i).factorization p := by
        rw [Nat.factorization_mul (by positivity) hprod_pos.ne',
          Nat.factorization_mul (by positivity) (by positivity),
          Nat.factorization_mul (by positivity) (by positivity),
          Nat.factorization_mul (by positivity) (by positivity),
          Nat.factorization_prod (fun i _ => (E.a_pos i).ne')]
        simp only [Finsupp.add_apply, Finsupp.finsetSum_apply, Nat.factorization_pow,
          Finsupp.smul_apply, smul_eq_mul]
        have hfp : ∀ q : ℕ, q.Prime → q.factorization p = if p = q then 1 else 0 := by
          intro q hq
          by_cases heq : p = q
          · subst heq; simp [hq.factorization_self]
          · simp [heq, prime_factorization_ne_zero hq hp (Ne.symm heq)]
        rw [hfp 2 (by norm_num), hfp 3 (by norm_num), hfp 5 (by norm_num), hfp 7 (by norm_num)]
        split_ifs <;> omega
      rw [hL_fact, Nat.factorization_mul (Nat.factorial_pos _).ne' (primorial_pos _).ne',
        Finsupp.add_apply]
      by_cases hpk : p < k
      · have hprim_1 : 1 ≤ (primorial (k - 1)).factorization p := by
          rw [primorial_eq_prod_primesLE]
          have hdvd_p : p ∣ ∏ q ∈ Nat.primesLE (k - 1), q :=
            Finset.dvd_prod_of_mem _ (Nat.mem_primesLE.mpr ⟨by omega, hp⟩)
          exact (hp.dvd_iff_one_le_factorization (by
            rw [← primorial_eq_prod_primesLE]; exact (primorial_pos _).ne')).mp hdvd_p
        by_cases hp2 : p = 2
        · subst hp2
          have hv_fac := factorial_factorization_ge_sum (m := k - 1) (by norm_num : Nat.Prime 2) 5
          have hsum5 : ∑ j ∈ Icc 1 5, (k - 1) / 2 ^ j =
              (k - 1) / 2 + (k - 1) / 4 + (k - 1) / 8 + (k - 1) / 16 + (k - 1) / 32 := by
            simp [Finset.sum_Icc_succ_top]
          rw [hsum5] at hv_fac
          have hsum_a : ∑ i ∈ Icc 1 k, (E.a i).factorization 2 ≤
              (k + 1) / 2 + (k + 7) / 8 + (k + 31) / 32 - k / 4 - k / 16 := by
            have h0 := E.sum_a_factorization_le_c5 hl2 (by norm_num : Nat.Prime 2)
            change ∑ i ∈ Icc 1 k, (E.a i).factorization 2 + k / 2 ^ 2 + k / 2 ^ 4 ≤
              (k + 2 - 1) / 2 + (k + 2 ^ 3 - 1) / 2 ^ 3 + (k + 2 ^ 5 - 1) / 2 ^ 5 at h0
            rw [show k + 2 - 1 = k + 1 by omega, show k + 2 ^ 3 - 1 = k + 7 by omega,
              show (2 : ℕ) ^ 3 = 8 by norm_num, show k + 2 ^ 5 - 1 = k + 31 by omega,
              show (2 : ℕ) ^ 5 = 32 by norm_num, show (2 : ℕ) ^ 2 = 4 by norm_num,
              show (2 : ℕ) ^ 4 = 16 by norm_num] at h0
            omega
          simp only [↓reduceIte, show (2 : ℕ) ≠ 3 by omega, show (2 : ℕ) ≠ 5 by omega,
            show (2 : ℕ) ≠ 7 by omega]
          have hd := (l2d2_props k hk).1; omega
        · by_cases hp3 : p = 3
          · subst hp3
            have hv_fac := factorial_factorization_ge_sum (m := k - 1) (by norm_num : Nat.Prime 3) 3
            have hsum3 : ∑ j ∈ Icc 1 3, (k - 1) / 3 ^ j =
                (k - 1) / 3 + (k - 1) / 9 + (k - 1) / 27 := by
              simp [Finset.sum_Icc_succ_top]
            rw [hsum3] at hv_fac
            have hsum_a : ∑ i ∈ Icc 1 k, (E.a i).factorization 3 ≤
                (k + 2) / 3 + (k + 26) / 27 - k / 9 := by
              have h0 := E.sum_a_factorization_le_c3 hl2 (by norm_num : Nat.Prime 3)
              change ∑ i ∈ Icc 1 k, (E.a i).factorization 3 + k / 3 ^ 2 ≤
                (k + 3 - 1) / 3 + (k + 3 ^ 3 - 1) / 3 ^ 3 at h0
              rw [show k + 3 - 1 = k + 2 by omega, show k + 3 ^ 3 - 1 = k + 26 by omega,
                show (3 : ℕ) ^ 3 = 27 by norm_num, show (3 : ℕ) ^ 2 = 9 by norm_num] at h0
              omega
            simp only [↓reduceIte, show (3 : ℕ) ≠ 2 by omega, show (3 : ℕ) ≠ 5 by omega,
              show (3 : ℕ) ≠ 7 by omega]
            have hd := (l2d3_props k hk).1; omega
          · by_cases hp5 : p = 5
            · subst hp5
              have hv_fac := factorial_factorization_ge_sum (m := k - 1) (by norm_num : Nat.Prime 5) 2
              have hsum2 : ∑ j ∈ Icc 1 2, (k - 1) / 5 ^ j = (k - 1) / 5 + (k - 1) / 25 := by
                simp [Finset.sum_Icc_succ_top]
              rw [hsum2] at hv_fac
              have hsum_a : ∑ i ∈ Icc 1 k, (E.a i).factorization 5 ≤
                  (k + 4) / 5 + (k + 124) / 125 - k / 25 := by
                have h0 := E.sum_a_factorization_le_c3 hl2 (by norm_num : Nat.Prime 5)
                change ∑ i ∈ Icc 1 k, (E.a i).factorization 5 + k / 5 ^ 2 ≤
                  (k + 5 - 1) / 5 + (k + 5 ^ 3 - 1) / 5 ^ 3 at h0
                rw [show k + 5 - 1 = k + 4 by omega, show k + 5 ^ 3 - 1 = k + 124 by omega,
                  show (5 : ℕ) ^ 3 = 125 by norm_num, show (5 : ℕ) ^ 2 = 25 by norm_num] at h0
                omega
              simp only [↓reduceIte, show (5 : ℕ) ≠ 2 by omega, show (5 : ℕ) ≠ 3 by omega,
                show (5 : ℕ) ≠ 7 by omega]
              have hd := (l2d5_props k hk).1; omega
            · by_cases hp7 : p = 7
              · subst hp7
                have hv_fac := factorial_factorization_ge_sum (m := k - 1) (by norm_num : Nat.Prime 7) 2
                have hsum2 : ∑ j ∈ Icc 1 2, (k - 1) / 7 ^ j = (k - 1) / 7 + (k - 1) / 49 := by
                  simp [Finset.sum_Icc_succ_top]
                rw [hsum2] at hv_fac
                have hsum_a : ∑ i ∈ Icc 1 k, (E.a i).factorization 7 ≤
                    (k + 6) / 7 + (k + 342) / 343 - k / 49 := by
                  have h0 := E.sum_a_factorization_le_c3 hl2 (by norm_num : Nat.Prime 7)
                  change ∑ i ∈ Icc 1 k, (E.a i).factorization 7 + k / 7 ^ 2 ≤
                    (k + 7 - 1) / 7 + (k + 7 ^ 3 - 1) / 7 ^ 3 at h0
                  rw [show k + 7 - 1 = k + 6 by omega, show k + 7 ^ 3 - 1 = k + 342 by omega,
                    show (7 : ℕ) ^ 3 = 343 by norm_num, show (7 : ℕ) ^ 2 = 49 by norm_num] at h0
                  omega
                simp only [↓reduceIte, show (7 : ℕ) ≠ 2 by omega, show (7 : ℕ) ≠ 3 by omega,
                  show (7 : ℕ) ≠ 5 by omega]
                have hd := (l2d7_props k hk).1; omega
              · have hv_fac := factorial_factorization_ge_sum (m := k - 1) hp 1
                simp only [Finset.Icc_self, Finset.sum_singleton, pow_one] at hv_fac
                have hsum_a : ∑ i ∈ Icc 1 k, (E.a i).factorization p ≤ (k + p - 1) / p :=
                  E.sum_a_factorization_le_c1 hl2 hp
                have hdiv_eq : (k + p - 1) / p = (k - 1) / p + 1 := by
                  rw [show k + p - 1 = (k - 1) + p by omega, Nat.add_div_right _ hp.pos]
                simp only [hp2, hp3, hp5, hp7, ↓reduceIte]
                omega
      · push Not at hpk
        have hp2 : p ≠ 2 := by omega
        have hp3 : p ≠ 3 := by omega
        have hp5 : p ≠ 5 := by omega
        have hp7 : p ≠ 7 := by omega
        have h0 : ∑ i ∈ Icc 1 k, (E.a i).factorization p = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          by_contra hnz
          have hpdvd : p ∣ E.a i := (hp.dvd_iff_one_le_factorization (E.a_pos i).ne').mpr (by omega)
          have := E.a_prime_lt_k hi hp hpdvd; omega
        simp only [hp2, hp3, hp5, hp7, ↓reduceIte, h0]
        exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]; exact Nat.zero_le _
  have hub : 2 ^ d2 * 3 ^ d3 * 5 ^ d5 * 7 ^ d7 * (∏ i ∈ Icc 1 k, E.a i) ≤
      (k - 1).factorial * primorial (k - 1) :=
    Nat.le_of_dvd (Nat.mul_pos (Nat.factorial_pos _) (primorial_pos _)) hub_dvd
  -- Combine hlb and hub, cancel (k - 2)!:
  -- 2 * 3^(k - 2) * 2^d2 * 3^d3 * 5^d5 * 7^d7 ≤ 2^(k - 2) * (k - 1) * primorial (k - 1)!
  have hcomb : 2 * 3 ^ (k - 2) * (2 ^ d2 * 3 ^ d3 * 5 ^ d5 * 7 ^ d7) ≤
      2 ^ (k - 2) * (k - 1) * primorial (k - 1) := by
    have hfac_eq : (k - 1).factorial = (k - 1) * (k - 2).factorial := by
      have : k - 1 = (k - 2) + 1 := by omega
      conv_lhs => rw [this, Nat.factorial_succ]
      rw [← this]
    have h1 : (k - 2).factorial * (2 * 3 ^ (k - 2) * (2 ^ d2 * 3 ^ d3 * 5 ^ d5 * 7 ^ d7)) ≤
        (k - 2).factorial * (2 ^ (k - 2) * (k - 1) * primorial (k - 1)) := by
      calc (k - 2).factorial * (2 * 3 ^ (k - 2) * (2 ^ d2 * 3 ^ d3 * 5 ^ d5 * 7 ^ d7))
          = (2 ^ d2 * 3 ^ d3 * 5 ^ d5 * 7 ^ d7) * (2 * 3 ^ (k - 2) * (k - 2).factorial) := by ring
        _ ≤ (2 ^ d2 * 3 ^ d3 * 5 ^ d5 * 7 ^ d7) * (2 ^ (k - 2) * ∏ i ∈ Icc 1 k, E.a i) :=
            Nat.mul_le_mul_left _ hlb
        _ = 2 ^ (k - 2) * (2 ^ d2 * 3 ^ d3 * 5 ^ d5 * 7 ^ d7 * ∏ i ∈ Icc 1 k, E.a i) := by ring
        _ ≤ 2 ^ (k - 2) * ((k - 1).factorial * primorial (k - 1)) := Nat.mul_le_mul_left _ hub
        _ = (k - 2).factorial * (2 ^ (k - 2) * (k - 1) * primorial (k - 1)) := by rw [hfac_eq]; ring
    exact Nat.le_of_mul_le_mul_left h1 (Nat.factorial_pos _)
  -- Cast to ℝ and take Real.log!
  have hcomb_r : (2 : ℝ) * (3 : ℝ) ^ (k - 2) *
      ((2 : ℝ) ^ d2 * (3 : ℝ) ^ d3 * (5 : ℝ) ^ d5 * (7 : ℝ) ^ d7) ≤
      (2 : ℝ) ^ (k - 2) * ((k - 1 : ℕ) : ℝ) * (primorial (k - 1) : ℝ) := by
    exact_mod_cast hcomb
  have hlog := Real.log_le_log (by positivity) hcomb_r
  have hprim_ne : (primorial (k - 1) : ℝ) ≠ 0 := by exact_mod_cast (primorial_pos (k - 1)).ne'
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) hprim_ne, Real.log_mul (by positivity) hk1_pos.ne',
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  have hth_eq : Real.log (primorial (k - 1) : ℝ) = Chebyshev.theta ((k - 1 : ℕ) : ℝ) := by
    rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast]
  rw [hth_eq] at hlog
  -- Lower bounds on d2, d3, d5, d7 in ℕ → ℝ:
  have hd2_nat : 32 * d2 + 288 ≥ 20 * k := (l2d2_props k hk).2
  have hd3_nat : 27 * d3 + 162 ≥ 6 * k := (l2d3_props k hk).2
  have hd5_nat : 125 * d5 + 500 ≥ 9 * k := (l2d5_props k hk).2
  have hd7_nat : 343 * d7 + 1372 ≥ 13 * k := (l2d7_props k hk).2
  have hd2_r : (20 / 32 : ℝ) * (k : ℝ) - 9 ≤ (d2 : ℝ) := by
    have : (20 : ℝ) * (k : ℝ) ≤ 32 * (d2 : ℝ) + 288 := by exact_mod_cast hd2_nat
    linarith
  have hd3_r : (6 / 27 : ℝ) * (k : ℝ) - 6 ≤ (d3 : ℝ) := by
    have : (6 : ℝ) * (k : ℝ) ≤ 27 * (d3 : ℝ) + 162 := by exact_mod_cast hd3_nat
    linarith
  have hd5_r : (9 / 125 : ℝ) * (k : ℝ) - 4 ≤ (d5 : ℝ) := by
    have : (9 : ℝ) * (k : ℝ) ≤ 125 * (d5 : ℝ) + 500 := by exact_mod_cast hd5_nat
    linarith
  have hd7_r : (13 / 343 : ℝ) * (k : ℝ) - 4 ≤ (d7 : ℝ) := by
    have : (13 : ℝ) * (k : ℝ) ≤ 343 * (d7 : ℝ) + 1372 := by exact_mod_cast hd7_nat
    linarith
  have hlog2_lo : (0.693147 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog2_hi : Real.log 2 < (0.693148 : ℝ) := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hlog3_lo : (1.098612 : ℝ) < Real.log 3 := lt_trans (by norm_num) Real.log_three_gt_d9
  have hlog5_lo : (1.609437 : ℝ) < Real.log 5 := lt_trans (by norm_num) Real.log_five_gt_d9
  have hlog7_lo : (1.945 : ℝ) < Real.log 7 := by
    -- 7^2 = 49 > 48 = 2^4 * 3 → 2*log 7 > 4*log 2 + log 3 > 3.8712; even tighter: 7^3 = 343 > 324 = 2^2 * 3^4;
    -- 7^4 = 2401 > 2400 = 2^5 * 3 * 5^2 → 4*log 7 > 5*log 2 + log 3 + 2*log 5 = 7.78322 → log 7 > 1.9458!
    have h4 : (2 : ℝ) ^ (5 : ℕ) * (3 : ℝ) * (5 : ℝ) ^ (2 : ℕ) < (7 : ℝ) ^ (4 : ℕ) := by norm_num
    have hl := Real.log_lt_log (by norm_num) h4
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow, Real.log_pow] at hl
    norm_num at hl
    linarith only [hl, hlog2_lo, hlog3_lo, hlog5_lo]
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have hlog3_pos : 0 < Real.log 3 := by linarith
  have hlog5_pos : 0 < Real.log 5 := by linarith
  have hlog7_pos : 0 < Real.log 7 := by linarith
  have hk_r : (135 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk2_eq : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by simpa using Nat.cast_sub (R := ℝ) (by omega : 2 ≤ k)
  have hterm3 : ((k - 2 : ℕ) : ℝ) * Real.log 3 - ((k - 2 : ℕ) : ℝ) * Real.log 2 ≥
      0.40546 * ((k : ℝ) - 2) := by
    rw [hk2_eq]; nlinarith only [hlog3_lo, hlog2_hi, hk_r]
  have ht2 : (d2 : ℝ) * Real.log 2 ≥ ((20 / 32 : ℝ) * (k : ℝ) - 9) * 0.693147 := by
    have h1 : ((20 / 32 : ℝ) * (k : ℝ) - 9) * Real.log 2 ≤ (d2 : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_right hd2_r hlog2_pos.le
    have hnn : 0 ≤ (20 / 32 : ℝ) * (k : ℝ) - 9 := by linarith
    nlinarith only [h1, hlog2_lo, hnn]
  have ht3 : (d3 : ℝ) * Real.log 3 ≥ ((6 / 27 : ℝ) * (k : ℝ) - 6) * 1.098612 := by
    have h1 : ((6 / 27 : ℝ) * (k : ℝ) - 6) * Real.log 3 ≤ (d3 : ℝ) * Real.log 3 :=
      mul_le_mul_of_nonneg_right hd3_r hlog3_pos.le
    have hnn : 0 ≤ (6 / 27 : ℝ) * (k : ℝ) - 6 := by linarith
    nlinarith only [h1, hlog3_lo, hnn]
  have ht5 : (d5 : ℝ) * Real.log 5 ≥ ((9 / 125 : ℝ) * (k : ℝ) - 4) * 1.609437 := by
    have h1 : ((9 / 125 : ℝ) * (k : ℝ) - 4) * Real.log 5 ≤ (d5 : ℝ) * Real.log 5 :=
      mul_le_mul_of_nonneg_right hd5_r hlog5_pos.le
    have hnn : 0 ≤ (9 / 125 : ℝ) * (k : ℝ) - 4 := by linarith
    nlinarith only [h1, hlog5_lo, hnn]
  have ht7 : (d7 : ℝ) * Real.log 7 ≥ ((13 / 343 : ℝ) * (k : ℝ) - 4) * 1.945 := by
    have h1 : ((13 / 343 : ℝ) * (k : ℝ) - 4) * Real.log 7 ≤ (d7 : ℝ) * Real.log 7 :=
      mul_le_mul_of_nonneg_right hd7_r hlog7_pos.le
    have hnn : 0 ≤ (13 / 343 : ℝ) * (k : ℝ) - 4 := by linarith
    nlinarith only [h1, hlog7_lo, hnn]
  rw [Real.log_pow] at hlog
  linarith only [hlog, hterm3, ht2, ht3, ht5, ht7, hlog2_lo]

private lemma ESCounterexample.no_l2_large (E : ESCounterexample) (hl2 : E.l = 2)
    (hk : 550 ≤ E.k) : False := by
  set k := E.k
  have hineq := E.l2_log_ineq hl2 (by omega)
  have hk_r : (550 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
  have hk1_eq : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ k)
  have hth := theta_le_cheb (by exact_mod_cast (by omega : 1 ≤ k - 1) : (1 : ℝ) ≤ ((k - 1 : ℕ) : ℝ))
  set s : ℝ := Real.sqrt ((k - 1 : ℕ) : ℝ)
  have hs_ge : (23.4 : ℝ) ≤ s := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    rw [hk1_eq]; linarith
  have hs_sq : s ^ 2 = (k : ℝ) - 1 := by rw [Real.sq_sqrt (by positivity), hk1_eq]
  have hlogk1_s : Real.log ((k - 1 : ℕ) : ℝ) ≤ 4.36 + (1 / 11.7 : ℝ) * s := by
    have hle : ((k - 1 : ℕ) : ℝ) ≤ 549 * (s / 23.4) ^ (2 : ℕ) := by
      rw [div_pow, hs_sq, hk1_eq, mul_div_assoc', le_div_iff₀ (by norm_num)]
      have : (23.4 : ℝ) ^ (2 : ℕ) ≤ 549 := by norm_num
      nlinarith only [hk_r, this]
    have h549 : Real.log 549 ≤ 6.36 := by
      have h : (549 : ℝ) ≤ (2 : ℝ) ^ (6 : ℕ) * (3 : ℝ) ^ (2 : ℕ) := by norm_num
      have hl := Real.log_le_log (by norm_num) h
      rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow] at hl
      norm_num at hl
      linarith [Real.log_two_lt_d9, Real.log_three_lt_d9]
    have h1 := Real.log_le_log hk1_pos hle
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
    simp only [Nat.cast_ofNat] at h1
    have h2 := Real.log_le_sub_one_of_pos (by positivity : 0 < s / 23.4)
    have h3 : 2 * (s / 23.4) = (1 / 11.7 : ℝ) * s := by ring
    linarith only [h1, h2, h3, h549]
  have hlogk1_nn : 0 ≤ Real.log ((k - 1 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k - 1))
  have hlogk1_sq : (Real.log ((k - 1 : ℕ) : ℝ)) ^ 2 ≤ (4.36 + (1 / 11.7 : ℝ) * s) ^ 2 := by
    nlinarith only [hlogk1_s, hlogk1_nn]
  have hpoly : 0.1667 * (k : ℝ) - 28 >
      1.4 * (4.36 + (1 / 11.7 : ℝ) * s) ^ 2 + (4.36 + (1 / 11.7 : ℝ) * s) := by
    have hk_s : (k : ℝ) = s ^ 2 + 1 := by linarith only [hs_sq]
    rw [hk_s]
    have hexp : 0.1667 * (s ^ 2 + 1) - 28 -
        (1.4 * (4.36 + (1 / 11.7 : ℝ) * s) ^ 2 + (4.36 + (1 / 11.7 : ℝ) * s)) =
        (0.1667 - 1.4 / 11.7 ^ 2) * s ^ 2 - (2.8 * 4.36 / 11.7 + 1 / 11.7) * s -
        (28 - 0.1667 + 1.4 * 4.36 ^ 2 + 4.36) := by ring
    have hs2_ge : 23.4 * s ≤ s ^ 2 := by nlinarith only [hs_ge]
    linarith only [hexp, hs_ge, hs2_ge]
  rw [hk1_eq] at hth hineq hlogk1_s hlogk1_sq
  linarith only [hineq, hth, hlogk1_s, hlogk1_sq, hpoly]

/-!
### Linear-certificate verification for `l = 2`, `5 ≤ k < 550`, `k ∉ {6, 8}`
-/

private def leME (m1 e1 m2 e2 : ℕ) : Bool :=
  if e1 ≤ e2 then m1 ≤ m2 * 2 ^ min (e2 - e1) 40
  else e1 - e2 ≤ 40 && m1 * 2 ^ (e1 - e2) ≤ m2

private lemma leME_sound {m1 e1 m2 e2 : ℕ} (h : leME m1 e1 m2 e2 = true) :
    m1 * 2 ^ e1 ≤ m2 * 2 ^ e2 := by
  unfold leME at h
  split_ifs at h with hle
  · simp only [decide_eq_true_eq] at h
    have hpow : 2 ^ min (e2 - e1) 40 ≤ 2 ^ (e2 - e1) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.min_le_left _ _)
    have h1 : m1 ≤ m2 * 2 ^ (e2 - e1) := le_trans h (Nat.mul_le_mul_left _ hpow)
    have h2 := Nat.mul_le_mul_right (2 ^ e1) h1
    rwa [mul_assoc, ← pow_add, Nat.sub_add_cancel hle] at h2
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have h2 := Nat.mul_le_mul_right (2 ^ e2) h.2
    rwa [mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)] at h2

private def allComp : ℕ → ℕ → Bool
  | _, 0 => true
  | n, d + 1 => !isPrimeLt961 n && allComp (n + 1) d

private lemma allComp_sound :
    ∀ (d n : ℕ), allComp n d = true → ∀ q, n ≤ q → q < n + d → isPrimeLt961 q = false
  | 0, _, _, _, h1, h2 => by omega
  | d + 1, n, h, q, h1, h2 => by
    simp only [allComp, Bool.and_eq_true, Bool.not_eq_true'] at h
    by_cases hqn : q = n
    · subst hqn; exact h.1
    · exact allComp_sound d (n + 1) h.2 q (by omega) (by omega)

private lemma prime_lt_550_implies_isPrimeLt961 {p : ℕ} (hp : p.Prime) (h550 : p < 550) :
    isPrimeLt961 p = true := by
  unfold isPrimeLt961
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq]
  refine ⟨⟨hp.two_le, by omega⟩, fun d hd => ?_⟩
  have hd_ge : 2 ≤ d := by
    rcases List.mem_range'.mp hd with ⟨i, _, rfl⟩; omega
  by_cases hsq : p < d * d
  · exact Or.inl hsq
  · right
    intro hmod
    have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
    rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl
    · omega
    · nlinarith

-- Linear certificate for primorial m * 4^m ≤ 11^m (m < 550): zero accumulator duplication!
private def prim11Cert : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(0, 1, 0, 1, 0), (2, 2, 0, 121, 0), (3, 6, 0, 1331, 0),
   (5, 30, 0, 161051, 0), (7, 210, 0, 19487171, 0), (11, 2310, 0, 278624678, 10),
   (13, 30030, 0, 32923423, 20), (17, 510510, 0, 470734214, 30), (19, 9699690, 0, 55623867, 40),
   (23, 223092870, 0, 795301793, 50), (29, 6318060, 10, 1312164, 80), (31, 195859860, 10, 158771844, 80),
   (37, 7076968, 20, 268243796, 100), (41, 290155688, 20, 3745419, 120), (43, 12184273, 30, 453195699, 120),
   (47, 572660831, 30, 6327856, 140), (53, 29639672, 40, 10690863, 160), (59, 1707755, 50, 18062129, 180),
   (61, 104173055, 50, 2134294, 190), (67, 6816011, 60, 3605873, 210), (71, 483936781, 60, 51556236, 220),
   (73, 34499400, 70, 6092094, 230), (79, 2661575, 80, 10292545, 250), (83, 220910725, 80, 147161280, 260),
   (89, 19200249, 90, 248627838, 280), (97, 1818774, 100, 49635381, 310), (101, 183696174, 100, 709679309, 320),
   (103, 18477252, 110, 83858590, 330), (107, 1930729, 120, 1170896, 350), (109, 210449461, 120, 141678416, 350),
   (113, 23223427, 130, 1978219, 370), (127, 2880250, 140, 683238191, 410), (131, 377312750, 140, 9539881, 430),
   (137, 50480320, 150, 16117554, 450), (139, 6852310, 160, 1904515, 460), (149, 1020994190, 160, 46005672, 490),
   (151, 150556761, 170, 5436217, 500), (157, 23083410, 180, 9184446, 520), (163, 3674410, 190, 15517050, 540),
   (167, 613626470, 190, 221860477, 550), (173, 103669316, 200, 374831551, 570), (179, 18121883, 210, 633274991, 590),
   (181, 3203185, 220, 74830345, 600), (191, 611808335, 220, 1765244, 640), (193, 115311532, 230, 213594524, 640),
   (197, 22183957, 240, 2982366, 660), (199, 4311141, 250, 360866286, 660), (211, 909650751, 250, 1030050945, 700),
   (223, 198097771, 260, 2871250, 750), (227, 43914252, 270, 41052706, 760), (229, 9820668, 280, 4850954, 770),
   (233, 2234586, 290, 69358220, 780), (239, 534066054, 290, 117180173, 800), (241, 125693281, 300, 13846485, 810),
   (251, 30809584, 310, 334477201, 840), (257, 7732484, 320, 565096630, 860), (263, 1985980, 330, 954726363, 880),
   (269, 534228620, 330, 1575198, 910), (271, 141382770, 340, 190598958, 910), (277, 38245144, 350, 322015457, 930),
   (281, 10495006, 360, 4496219, 950), (283, 2900476, 370, 544042499, 950), (293, 849839468, 370, 12833935, 990),
   (307, 254785857, 380, 4328701, 1040), (311, 77381252, 390, 61891124, 1050), (313, 23652668, 400, 7313306, 1060),
   (317, 7322164, 410, 104564563, 1070), (331, 2366833, 420, 35268122, 1120), (337, 797622721, 420, 59585217, 1140),
   (347, 270288169, 430, 1405612, 1180), (349, 92119699, 440, 170079052, 1180), (353, 31756108, 450, 2374770, 1200),
   (359, 11133245, 460, 4012155, 1220), (367, 3990138, 470, 820199066, 1240), (373, 1453439, 480, 1353242, 1270),
   (379, 550853381, 480, 2286291, 1290), (383, 206032076, 490, 32689049, 1300), (389, 78268045, 500, 55227894, 1320),
   (397, 30344155, 510, 11025545, 1350), (401, 11882819, 520, 157641605, 1360), (409, 4746166, 530, 31471138, 1390),
   (419, 1942035, 540, 760220241, 1420), (421, 817596735, 540, 89830712, 1430), (431, 344125189, 550, 2119102, 1470),
   (433, 145513874, 560, 256411342, 1470), (439, 62383390, 570, 433204968, 1490), (443, 26988127, 580, 6048730, 1510),
   (449, 11833662, 590, 10219282, 1530), (457, 5281234, 600, 2040149, 1560), (461, 2377587, 610, 29169747, 1570),
   (463, 1075023, 620, 3446815, 1580), (467, 502035741, 620, 49282049, 1590), (479, 234838985, 630, 140669891, 1630),
   (487, 111686119, 640, 28082952, 1660), (491, 53552622, 650, 401525879, 1670), (499, 26096444, 660, 80159528, 1700),
   (503, 12818859, 670, 1119247, 1720), (509, 6371875, 680, 1890959, 1740), (521, 3241941, 690, 5397523, 1780),
   (523, 1655797, 700, 653100283, 1780), (541, 895786177, 700, 3075732, 1850), (547, 478510781, 710, 5196425, 1870)]

private def checkPrim11Step (a b : ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (p0, phM0, phE0, p11M0, p11E0) := a
  let (p1, phM1, phE1, p11M1, p11E1) := b
  (p0 < p1) && (phE0 ≤ phE1) && (p11E0 ≤ p11E1) &&
  allComp (p0 + 1) (p1 - p0 - 1) &&
  (phM0 * p1 ≤ phM1 * 2 ^ (phE1 - phE0)) &&
  (p11M1 * 2 ^ (p11E1 - p11E0) ≤ p11M0 * 11 ^ (p1 - p0)) &&
  leME phM1 (phE1 + 2 * p1) p11M1 p11E1

private def checkPrim11Chain : List (ℕ × ℕ × ℕ × ℕ × ℕ) → Bool
  | [] => false
  | [(p, _, _, _, _)] => p < 550 && allComp (p + 1) (550 - p - 1)
  | a :: b :: rest => checkPrim11Step a b && checkPrim11Chain (b :: rest)

private lemma checkPrim11Chain_ok : checkPrim11Chain prim11Cert = true := by decide

private lemma checkPrim11Chain_sound :
    ∀ (L : List (ℕ × ℕ × ℕ × ℕ × ℕ)),
      checkPrim11Chain L = true →
      ∀ p0 phM0 phE0 p11M0 p11E0 rest,
        L = (p0, phM0, phE0, p11M0, p11E0) :: rest →
        primorial p0 ≤ phM0 * 2 ^ phE0 →
        p11M0 * 2 ^ p11E0 ≤ 11 ^ p0 →
        primorial p0 * 4 ^ p0 ≤ 11 ^ p0 →
        ∀ m, p0 ≤ m → m < 550 → primorial m * 4 ^ m ≤ 11 ^ m
  | [], h, _, _, _, _, _, _, hEq, _, _, _, _, _, _ => by simp at hEq
  | [(p0', _, _, _, _)], h, p0, phM0, phE0, p11M0, p11E0, rest, hEq, _, _, hprev_ok, m, hm1, hm2 => by
    simp only [List.cons.injEq, Prod.mk.injEq] at hEq
    rcases hEq with ⟨⟨hp0eq, _, _, _, _⟩, rfl⟩
    subst p0'
    simp only [checkPrim11Chain, Bool.and_eq_true, decide_eq_true_eq] at h
    have heq : primorial m = primorial p0 := by
      rw [primorial_eq_prod_primesLE, primorial_eq_prod_primesLE]
      congr 1; ext q
      simp only [Nat.mem_primesLE]
      constructor
      · rintro ⟨hqm, hq⟩
        refine ⟨?_, hq⟩
        by_contra hgt; push Not at hgt
        have hcomp := allComp_sound (550 - p0 - 1) (p0 + 1) h.2 q (by omega) (by omega)
        have hpr := prime_lt_550_implies_isPrimeLt961 hq (by omega)
        rw [hpr] at hcomp; exact Bool.noConfusion hcomp
      · rintro ⟨hqp, hq⟩; exact ⟨le_trans hqp hm1, hq⟩
    rw [heq]
    have hsplit : m = p0 + (m - p0) := by omega
    conv_lhs => rw [hsplit, pow_add]
    conv_rhs => rw [hsplit, pow_add]
    calc primorial p0 * (4 ^ p0 * 4 ^ (m - p0))
        = (primorial p0 * 4 ^ p0) * 4 ^ (m - p0) := by ring
      _ ≤ 11 ^ p0 * 11 ^ (m - p0) :=
          Nat.mul_le_mul hprev_ok (Nat.pow_le_pow_left (by norm_num) _)
  | a :: b :: tail, h, p0, phM0, phE0, p11M0, p11E0, rest, hEq, hprim0, hpow0, hprev_ok, m, hm1, hm2 => by
    simp only [List.cons.injEq] at hEq
    rcases hEq with ⟨rfl, rfl⟩
    rcases b with ⟨p1, phM1, phE1, p11M1, p11E1⟩
    simp only [checkPrim11Chain, checkPrim11Step, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨hp01, hphE⟩, hp11E⟩, hcomp⟩, hph_step⟩, hp11_step⟩, hle_step⟩, hrest⟩
    have hno_between : ∀ q, q.Prime → p0 < q → q < p1 → q < 550 → False := by
      intro q hq h1 h2 h550
      have hc := allComp_sound (p1 - p0 - 1) (p0 + 1) hcomp q (by omega) (by omega)
      have hp := prime_lt_550_implies_isPrimeLt961 hq h550
      rw [hp] at hc; exact Bool.noConfusion hc
    by_cases hmp : p1 ≤ m
    · have hp1_lt550 : p1 < 550 := by omega
      have hprim_sub : primorial p1 ≤ primorial p0 * p1 := by
        rw [primorial_eq_prod_primesLE, primorial_eq_prod_primesLE]
        have hsub : Nat.primesLE p1 ⊆ insert p1 (Nat.primesLE p0) := by
          intro q hq
          rw [Nat.mem_primesLE] at hq
          rw [Finset.mem_insert, Nat.mem_primesLE]
          by_cases hqp : q = p1
          · exact Or.inl hqp
          · right
            refine ⟨?_, hq.2⟩
            by_contra hgt; push Not at hgt
            exact hno_between q hq.2 hgt (by omega) (by omega)
        have hnotmem : p1 ∉ Nat.primesLE p0 := by
          rw [Nat.mem_primesLE]; intro h; omega
        calc ∏ q ∈ Nat.primesLE p1, q
            ≤ ∏ q ∈ insert p1 (Nat.primesLE p0), q :=
              Finset.prod_le_prod_of_subset_of_one_le hsub fun q hq _ => by
                rw [Finset.mem_insert, Nat.mem_primesLE] at hq
                rcases hq with rfl | ⟨_, hqp⟩
                · omega
                · exact hqp.one_le
          _ = p1 * ∏ q ∈ Nat.primesLE p0, q := Finset.prod_insert hnotmem
          _ = (∏ q ∈ Nat.primesLE p0, q) * p1 := mul_comm _ _
      have hprim1 : primorial p1 ≤ phM1 * 2 ^ phE1 := by
        have h1 := Nat.mul_le_mul_right (2 ^ phE0) hph_step
        rw [mul_assoc phM1, ← pow_add, Nat.sub_add_cancel hphE] at h1
        calc primorial p1 ≤ primorial p0 * p1 := hprim_sub
          _ ≤ (phM0 * 2 ^ phE0) * p1 := Nat.mul_le_mul_right p1 hprim0
          _ = (phM0 * p1) * 2 ^ phE0 := by ring
          _ ≤ phM1 * 2 ^ phE1 := h1
      have hpow1 : p11M1 * 2 ^ p11E1 ≤ 11 ^ p1 := by
        have h1 := Nat.mul_le_mul_right (2 ^ p11E0) hp11_step
        rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hp11E] at h1
        calc p11M1 * 2 ^ p11E1 ≤ (p11M0 * 11 ^ (p1 - p0)) * 2 ^ p11E0 := h1
          _ = (p11M0 * 2 ^ p11E0) * 11 ^ (p1 - p0) := by ring
          _ ≤ 11 ^ p0 * 11 ^ (p1 - p0) := Nat.mul_le_mul_right _ hpow0
          _ = 11 ^ p1 := by rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hp01)]
      have hp1_ok : primorial p1 * 4 ^ p1 ≤ 11 ^ p1 := by
        have h1 := leME_sound hle_step
        have h4 : 4 ^ p1 = 2 ^ (2 * p1) := by rw [pow_mul]; norm_num
        calc primorial p1 * 4 ^ p1
            ≤ (phM1 * 2 ^ phE1) * 2 ^ (2 * p1) := by rw [← h4]; exact Nat.mul_le_mul_right _ hprim1
          _ = phM1 * 2 ^ (phE1 + 2 * p1) := by rw [pow_add]; ring
          _ ≤ p11M1 * 2 ^ p11E1 := h1
          _ ≤ 11 ^ p1 := hpow1
      exact checkPrim11Chain_sound ((p1, phM1, phE1, p11M1, p11E1) :: tail) hrest
        p1 phM1 phE1 p11M1 p11E1 tail rfl hprim1 hpow1 hp1_ok m hmp hm2
    · push Not at hmp
      have heq : primorial m = primorial p0 := by
        rw [primorial_eq_prod_primesLE, primorial_eq_prod_primesLE]
        congr 1; ext q
        simp only [Nat.mem_primesLE]
        constructor
        · rintro ⟨hqm, hq⟩
          refine ⟨?_, hq⟩
          by_contra hgt; push Not at hgt
          exact hno_between q hq hgt (by omega) (by omega)
        · rintro ⟨hqp, hq⟩; exact ⟨le_trans hqp hm1, hq⟩
      rw [heq]
      have hsplit : m = p0 + (m - p0) := by omega
      conv_lhs => rw [hsplit, pow_add]
      conv_rhs => rw [hsplit, pow_add]
      calc primorial p0 * (4 ^ p0 * 4 ^ (m - p0))
          = (primorial p0 * 4 ^ p0) * 4 ^ (m - p0) := by ring
        _ ≤ 11 ^ p0 * 11 ^ (m - p0) :=
            Nat.mul_le_mul hprev_ok (Nat.pow_le_pow_left (by norm_num) _)

private lemma primorial_mul_four_pow_le {m : ℕ} (hm : m < 550) :
    primorial m * 4 ^ m ≤ 11 ^ m :=
  checkPrim11Chain_sound prim11Cert checkPrim11Chain_ok 0 1 0 1 0 _ rfl
    (by simp [primorial_eq_prod_primesLE]) (by simp) (by simp [primorial_eq_prod_primesLE])
    m (Nat.zero_le m) hm

private lemma ESCounterexample.no_l2_135_550 (E : ESCounterexample) (hl2 : E.l = 2)
    (hk1 : 135 ≤ E.k) (hk2 : E.k < 550) : False := by
  have hineq := E.l2_log_ineq hl2 hk1
  have hprim := primorial_mul_four_pow_le (by omega : E.k - 1 < 550)
  have hprim_r : (primorial (E.k - 1) : ℝ) * (4 : ℝ) ^ (E.k - 1) ≤ (11 : ℝ) ^ (E.k - 1) := by
    exact_mod_cast hprim
  have hlog_p := Real.log_le_log (by exact_mod_cast Nat.mul_pos (primorial_pos _) (by positivity)) hprim_r
  have hprim_ne : (primorial (E.k - 1) : ℝ) ≠ 0 := by exact_mod_cast (primorial_pos _).ne'
  rw [Real.log_mul hprim_ne (by positivity), Real.log_pow, Real.log_pow] at hlog_p
  have hth_eq : Real.log (primorial (E.k - 1) : ℝ) = Chebyshev.theta ((E.k - 1 : ℕ) : ℝ) := by
    rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast]
  rw [hth_eq] at hlog_p
  have hlog114 : Real.log 11 - Real.log 4 ≤ 1.017 := by
    have h3 : (11 : ℝ) ^ (3 : ℕ) ≤ (2 : ℝ) * (3 : ℝ) ^ (3 : ℕ) * (5 : ℝ) ^ (2 : ℕ) := by norm_num
    have hl := Real.log_le_log (by norm_num) h3
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow, Real.log_pow] at hl
    norm_num at hl
    rw [Real.log_four_eq]
    linarith [Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_lt_d9]
  have hth_ub : Chebyshev.theta ((E.k - 1 : ℕ) : ℝ) ≤ 1.017 * ((E.k - 1 : ℕ) : ℝ) := by
    have hk1_nn : (0 : ℝ) ≤ ((E.k - 1 : ℕ) : ℝ) := by positivity
    nlinarith only [hlog_p, hlog114, hk1_nn]
  have hlog_k1 : Real.log ((E.k - 1 : ℕ) : ℝ) ≤ 6.36 := by
    have h1 : ((E.k - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (6 : ℕ) * (3 : ℝ) ^ (2 : ℕ) := by
      have : E.k - 1 ≤ 576 := by omega
      have : ((E.k - 1 : ℕ) : ℝ) ≤ 576 := by exact_mod_cast this
      linarith
    have hl := Real.log_le_log (by exact_mod_cast (by omega : 0 < E.k - 1)) h1
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow] at hl
    norm_num at hl
    linarith [Real.log_two_lt_d9, Real.log_three_lt_d9]
  have hk_r : (135 : ℝ) ≤ (E.k : ℝ) := by exact_mod_cast hk1
  have hk1_eq : ((E.k - 1 : ℕ) : ℝ) = (E.k : ℝ) - 1 := by
    simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ E.k)
  rw [hk1_eq] at hth_ub hineq hlog_k1
  linarith only [hineq, hth_ub, hlog_k1, hk_r]

-- Linear certificate for l = 2 on [5, 134] \ {6, 8} (34 intervals, 32 primes, N ≤ 202)!
private def isSqf1000 (n : ℕ) : Bool :=
  1 ≤ n && n % 4 != 0 && n % 9 != 0 && n % 25 != 0 && n % 49 != 0 && n % 121 != 0 &&
  n % 169 != 0 && n % 289 != 0 && n % 361 != 0 && n % 529 != 0 && n % 841 != 0 && n % 961 != 0

private lemma a_implies_isSqf1000 (E : ESCounterexample) (hl2 : E.l = 2) {i : ℕ} (hi : 1 ≤ i) :
    isSqf1000 (E.a i) = true := by
  have hnd : ∀ p : ℕ, p.Prime → (E.a i) % (p * p) ≠ 0 := fun p hp hmod =>
    E.a_not_dvd_sq hl2 hi hp (by rw [sq]; exact Nat.dvd_of_mod_eq_zero hmod)
  unfold isSqf1000
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨E.a_pos i, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact hnd 2 (by norm_num)
  · exact hnd 3 (by norm_num)
  · exact hnd 5 (by norm_num)
  · exact hnd 7 (by norm_num)
  · exact hnd 11 (by norm_num)
  · exact hnd 13 (by norm_num)
  · exact hnd 17 (by norm_num)
  · exact hnd 19 (by norm_num)
  · exact hnd 23 (by norm_num)
  · exact hnd 29 (by norm_num)
  · exact hnd 31 (by norm_num)

private lemma prod_filter_sqf_le_prod {A : Finset ℕ} {N : ℕ}
    (hsqf : ∀ a ∈ A, isSqf1000 a = true)
    (hcard : ((Icc 1 N).filter (fun m => isSqf1000 m = true)).card ≤ A.card) :
    ∏ m ∈ (Icc 1 N).filter (fun m => isSqf1000 m = true), m ≤ ∏ a ∈ A, a := by
  set B := (Icc 1 N).filter (fun m => isSqf1000 m = true)
  have hB_split : ∏ m ∈ B, m = (∏ m ∈ B ∩ A, m) * (∏ m ∈ B \ A, m) := by
    have hdisj : Disjoint (B ∩ A) (B \ A) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
    rw [← Finset.prod_union hdisj, Finset.union_comm, Finset.sdiff_union_inter]
  have hA_split : ∏ a ∈ A, a = (∏ a ∈ B ∩ A, a) * (∏ a ∈ A \ B, a) := by
    have hdisj : Disjoint (A ∩ B) (A \ B) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
    rw [Finset.inter_comm, ← Finset.prod_union hdisj, Finset.union_comm, Finset.sdiff_union_inter]
  rw [hB_split, hA_split]
  refine Nat.mul_le_mul_left _ ?_
  have hcard_le : (B \ A).card ≤ (A \ B).card := by
    have h1 := Finset.card_sdiff_add_card_inter B A
    have h2 := Finset.card_sdiff_add_card_inter A B
    rw [Finset.inter_comm] at h2
    omega
  have hN_ge : ∀ a ∈ A \ B, N ≤ a := by
    intro a ha
    have haA := (Finset.mem_sdiff.mp ha).1
    have haNotB := (Finset.mem_sdiff.mp ha).2
    have ha1 : 1 ≤ a := by
      have h := hsqf a haA
      unfold isSqf1000 at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1.1.1.1.1.1.1.1.1.1.1
    by_contra hlt; push Not at hlt
    exact haNotB (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, by omega⟩, hsqf a haA⟩)
  have h1 : ∏ m ∈ B \ A, m ≤ N ^ (B \ A).card := by
    calc ∏ m ∈ B \ A, m ≤ ∏ _ ∈ B \ A, N :=
          Finset.prod_le_prod fun m hm => (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hm).1).1).2
      _ = N ^ (B \ A).card := Finset.prod_const N
  have h2 : N ^ (A \ B).card ≤ ∏ a ∈ A \ B, a := by
    calc N ^ (A \ B).card = ∏ _ ∈ A \ B, N := (Finset.prod_const N).symm
      _ ≤ ∏ a ∈ A \ B, a := Finset.prod_le_prod hN_ge
  by_cases hN0 : N = 0
  · subst hN0
    have hBe : B = ∅ := by ext m; simp [B]
    have hBAe : B \ A = ∅ := by simp [hBe]
    rw [hBAe, Finset.prod_empty]
    refine Finset.one_le_prod fun a ha => ?_
    have h := hsqf a (Finset.mem_sdiff.mp ha).1
    unfold isSqf1000 at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.1.1.1.1.1.1.1.1.1
  · exact le_trans h1 (le_trans (Nat.pow_le_pow_right (by omega) hcard_le) h2)

private def ub2Range (klo khi p : ℕ) : ℕ :=
  let c1 := (khi + p - 1) / p
  if p * p > khi then c1
  else
    let c3 := c1 + (khi + p ^ 3 - 1) / p ^ 3 - klo / p ^ 2
    if p ^ 4 > khi then min c1 c3
    else
      let c5 := c1 + (khi + p ^ 3 - 1) / p ^ 3 + (khi + p ^ 5 - 1) / p ^ 5 -
        klo / p ^ 2 - klo / p ^ 4
      min c1 (min c3 c5)

private lemma ESCounterexample.sum_a_factorization_le_ub2Range (E : ESCounterexample)
    (hl2 : E.l = 2) {klo khi p : ℕ} (hklo : klo ≤ E.k) (hkhi : E.k ≤ khi) (hp : p.Prime) :
    ∑ i ∈ Icc 1 E.k, (E.a i).factorization p ≤ ub2Range klo khi p := by
  have h1 : ∑ i ∈ Icc 1 E.k, (E.a i).factorization p ≤ (khi + p - 1) / p :=
    le_trans (E.sum_a_factorization_le_c1 hl2 hp) (Nat.div_le_div_right (by omega))
  have h3 : ∑ i ∈ Icc 1 E.k, (E.a i).factorization p ≤
      (khi + p - 1) / p + (khi + p ^ 3 - 1) / p ^ 3 - klo / p ^ 2 := by
    have hc := E.sum_a_factorization_le_c3 hl2 hp
    have hd1 : (E.k + p - 1) / p ≤ (khi + p - 1) / p := Nat.div_le_div_right (by omega)
    have hd2 : klo / p ^ 2 ≤ E.k / p ^ 2 := Nat.div_le_div_right hklo
    have hd3 : (E.k + p ^ 3 - 1) / p ^ 3 ≤ (khi + p ^ 3 - 1) / p ^ 3 := Nat.div_le_div_right (by omega)
    omega
  have h5 : ∑ i ∈ Icc 1 E.k, (E.a i).factorization p ≤
      (khi + p - 1) / p + (khi + p ^ 3 - 1) / p ^ 3 + (khi + p ^ 5 - 1) / p ^ 5 -
      klo / p ^ 2 - klo / p ^ 4 := by
    have hc := E.sum_a_factorization_le_c5 hl2 hp
    have hd1 : (E.k + p - 1) / p ≤ (khi + p - 1) / p := Nat.div_le_div_right (by omega)
    have hd2 : klo / p ^ 2 ≤ E.k / p ^ 2 := Nat.div_le_div_right hklo
    have hd3 : (E.k + p ^ 3 - 1) / p ^ 3 ≤ (khi + p ^ 3 - 1) / p ^ 3 := Nat.div_le_div_right (by omega)
    have hd4 : klo / p ^ 4 ≤ E.k / p ^ 4 := Nat.div_le_div_right hklo
    have hd5 : (E.k + p ^ 5 - 1) / p ^ 5 ≤ (khi + p ^ 5 - 1) / p ^ 5 := Nat.div_le_div_right (by omega)
    omega
  unfold ub2Range
  split_ifs
  · exact h1
  · exact le_min h1 h3
  · exact le_min h1 (le_min h3 h5)

private def primesLt134 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
   59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131]

private def checkPrimeListComplete (prev : ℕ) : List ℕ → ℕ → Bool
  | [], hi => prev ≤ hi && allComp (prev + 1) (hi - prev - 1)
  | p :: rest, hi => prev < p && allComp (prev + 1) (p - prev - 1) && checkPrimeListComplete p rest hi

private lemma checkPrimeListComplete_sound (prev hi : ℕ) (L : List ℕ) (hhi : hi ≤ 550)
    (hok : checkPrimeListComplete prev L hi = true) :
    ∀ q, q.Prime → prev < q → q < hi → q ∈ L := by
  induction L generalizing prev with
  | nil =>
    intro q hq h1 h2
    simp only [checkPrimeListComplete, Bool.and_eq_true, decide_eq_true_eq] at hok
    have hc := allComp_sound (hi - prev - 1) (prev + 1) hok.2 q (by omega) (by omega)
    have hp := prime_lt_550_implies_isPrimeLt961 hq (by omega)
    rw [hp] at hc; exact Bool.noConfusion hc
  | cons p rest ih =>
    intro q hq h1 h2
    simp only [checkPrimeListComplete, Bool.and_eq_true, decide_eq_true_eq] at hok
    by_cases hqp : q = p
    · subst hqp; simp
    · by_cases hlt : q < p
      · have hc := allComp_sound (p - prev - 1) (prev + 1) hok.1.2 q (by omega) (by omega)
        have hp := prime_lt_550_implies_isPrimeLt961 hq (by omega)
        rw [hp] at hc; exact Bool.noConfusion hc
      · exact List.mem_cons_of_mem p (ih p hok.2 q hq (by omega) h2)

private lemma primesLt134_complete : checkPrimeListComplete 0 primesLt134 134 = true := by decide
private lemma primesLt134_sorted : primesLt134.Pairwise (· < ·) := by decide
private lemma primesLt134_prime : primesLt134.all isPrimeLt961 = true := by decide

private lemma mem_primesLt134_of_prime {p : ℕ} (hp : p.Prime) (h134 : p < 134) :
    p ∈ primesLt134 :=
  checkPrimeListComplete_sound 0 134 primesLt134 (by omega) primesLt134_complete p hp hp.pos h134

private def prodRangeNatFuel : ℕ → (ℕ → ℕ) → ℕ → ℕ → ℕ
  | 0, f, lo, hi => if lo < hi then f lo else 1
  | d + 1, f, lo, hi =>
    if hi ≤ lo then 1
    else if hi - lo = 1 then f lo
    else prodRangeNatFuel d f lo ((lo + hi) / 2) * prodRangeNatFuel d f ((lo + hi) / 2) hi

private lemma prodRangeNatFuel_eq_prod_Ico :
    ∀ (d : ℕ) (f : ℕ → ℕ) (lo hi : ℕ), hi - lo ≤ 2 ^ d →
      prodRangeNatFuel d f lo hi = ∏ x ∈ Finset.Ico lo hi, f x
  | 0, f, lo, hi, hlen => by
    unfold prodRangeNatFuel
    split_ifs with hlt
    · have heq : hi = lo + 1 := by omega
      subst heq; simp [Nat.Ico_succ_singleton]
    · rw [Finset.Ico_eq_empty_of_le (by omega), Finset.prod_empty]
  | d + 1, f, lo, hi, hlen => by
    unfold prodRangeNatFuel
    split_ifs with hle h1
    · rw [Finset.Ico_eq_empty_of_le hle, Finset.prod_empty]
    · have heq : hi = lo + 1 := by omega
      subst heq; simp [Nat.Ico_succ_singleton]
    · have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
      rw [prodRangeNatFuel_eq_prod_Ico d f lo ((lo + hi) / 2) (by omega),
        prodRangeNatFuel_eq_prod_Ico d f ((lo + hi) / 2) hi (by omega)]
      exact Finset.prod_Ico_consecutive f (by omega) (by omega)

private def rhsProd134 (klo khi : ℕ) : List ℕ → ℕ
  | [] => 1
  | p :: rest => if p < khi then p ^ ub2Range klo khi p * rhsProd134 klo khi rest else 1

private lemma rhsProd134_eq (klo khi : ℕ) (L : List ℕ) (hsorted : L.Pairwise (· < ·)) :
    ∏ p ∈ L.toFinset.filter (· < khi), p ^ ub2Range klo khi p = rhsProd134 klo khi L := by
  induction L with
  | nil => simp [rhsProd134]
  | cons p rest ih =>
    have hpair := List.pairwise_cons.mp hsorted
    have hnotmem : p ∉ rest := fun h => absurd (hpair.1 p h) (lt_irrefl p)
    unfold rhsProd134
    split_ifs with hlt
    · have hfilt : ((p :: rest).toFinset).filter (· < khi) =
          insert p (rest.toFinset.filter (· < khi)) := by
        ext q; simp only [List.toFinset_cons, Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hq, hqk⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hq, hqk⟩
        · rintro (rfl | ⟨hq, hqk⟩)
          · exact ⟨Or.inl rfl, hlt⟩
          · exact ⟨Or.inr hq, hqk⟩
      rw [hfilt, Finset.prod_insert (by simp [hnotmem]), ih hpair.2]
    · have hempty : ((p :: rest).toFinset).filter (· < khi) = ∅ := by
        ext q; simp only [List.toFinset_cons, Finset.mem_filter, Finset.mem_insert, Finset.notMem_empty,
          iff_false, not_and]
        rintro (rfl | hq)
        · omega
        · have := hpair.1 q (List.mem_toFinset.mp hq); omega
      rw [hempty, Finset.prod_empty]

private def l2SmallCert : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(5, 5, 6, 5, 180, 0), (7, 7, 10, 7, 12600, 0),
   (9, 9, 13, 9, 1801800, 0), (10, 10, 14, 10, 25225200, 0),
   (11, 11, 15, 11, 378378000, 0), (12, 12, 17, 12, 6281666, 1),
   (13, 13, 19, 13, 119351654, 1), (14, 14, 21, 14, 2447641, 2),
   (15, 15, 22, 15, 53848102, 2), (16, 17, 23, 16, 1209478, 3),
   (18, 19, 29, 18, 911946412, 3), (20, 21, 31, 20, 828232581, 4),
   (22, 23, 34, 22, 907497027, 5), (24, 25, 37, 24, 1120766, 7),
   (26, 28, 39, 26, 1622046, 8), (29, 31, 43, 29, 117291033, 9),
   (32, 34, 51, 32, 12333625, 11), (35, 37, 57, 35, 1954358, 13),
   (38, 41, 61, 38, 398395114, 14), (42, 43, 67, 42, 6612077, 17),
   (44, 46, 70, 44, 31187824, 18), (47, 50, 74, 47, 11407699, 20),
   (51, 55, 82, 51, 423276747, 22), (56, 60, 89, 56, 1808544, 26),
   (61, 66, 97, 61, 12347434, 29), (67, 71, 107, 67, 14191052, 33),
   (72, 77, 114, 72, 226589707, 36), (78, 83, 127, 78, 634213998, 40),
   (84, 89, 137, 84, 3021463, 45), (90, 97, 145, 90, 21883805, 49),
   (98, 105, 159, 98, 5870099, 55), (106, 113, 174, 106, 3127605, 61),
   (114, 123, 186, 114, 3173541, 67), (124, 134, 202, 124, 211998784, 74)]

private def checkL2CertStep (prevN prevCnt prevM prevQ : ℕ)
    (cur : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (klo, khi, N, cnt, lhsM, lhsQ) := cur
  (prevN ≤ N) && (N - prevN ≤ 32) && (khi ≤ 134) && (cnt ≤ klo) && (prevQ ≤ lhsQ) &&
  (cnt == prevCnt + sumRangeFuel 5 (fun m => if isSqf1000 m then 1 else 0) (prevN + 1) (N + 1)) &&
  (lhsM * 1024 ^ (lhsQ - prevQ) ≤
    prevM * prodRangeNatFuel 5 (fun m => if isSqf1000 m then m else 1) (prevN + 1) (N + 1)) &&
  (rhsProd134 klo khi primesLt134 < lhsM * 1024 ^ lhsQ)

private def checkL2CertChain (prevN prevCnt prevM prevQ : ℕ) :
    List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) → Bool
  | [] => true
  | cur :: rest =>
    let (_, _, N, cnt, lhsM, lhsQ) := cur
    checkL2CertStep prevN prevCnt prevM prevQ cur && checkL2CertChain N cnt lhsM lhsQ rest

private lemma checkL2CertChain_ok : checkL2CertChain 0 0 1 0 l2SmallCert = true := by decide

private lemma checkL2CertChain_sound (prevN prevCnt prevM prevQ : ℕ)
    (L : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ))
    (hcnt : ((Icc 1 prevN).filter (fun m => isSqf1000 m = true)).card = prevCnt)
    (hprod : prevM * 1024 ^ prevQ ≤ ∏ m ∈ (Icc 1 prevN).filter (fun m => isSqf1000 m = true), m)
    (hok : checkL2CertChain prevN prevCnt prevM prevQ L = true) :
    ∀ t ∈ L,
      let (klo, khi, N, _, _, _) := t
      khi ≤ 134 ∧
      ((Icc 1 N).filter (fun m => isSqf1000 m = true)).card ≤ klo ∧
      rhsProd134 klo khi primesLt134 <
        ∏ m ∈ (Icc 1 N).filter (fun m => isSqf1000 m = true), m := by
  induction L generalizing prevN prevCnt prevM prevQ with
  | nil => intro t ht; simp at ht
  | cons cur rest ih =>
    rcases cur with ⟨klo, khi, N, cnt, lhsM, lhsQ⟩
    simp only [checkL2CertChain, checkL2CertStep, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at hok
    rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨hprevN, hseg32⟩, hkhi134⟩, hcnt_klo⟩, hQ_le⟩, hcnt_eq⟩, hmul_le⟩, hrhs_lt⟩, hrest⟩
    have hsplit : Icc 1 N = Icc 1 prevN ∪ Finset.Ico (prevN + 1) (N + 1) := by
      ext m; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ico]; omega
    have hdisj : Disjoint ((Icc 1 prevN).filter (fun m => isSqf1000 m = true))
        ((Finset.Ico (prevN + 1) (N + 1)).filter (fun m => isSqf1000 m = true)) := by
      rw [Finset.disjoint_left]; intro m hm1 hm2
      have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm1).1).2
      have h2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hm2).1).1
      omega
    have hcnt' : ((Icc 1 N).filter (fun m => isSqf1000 m = true)).card = cnt := by
      rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint hdisj, hcnt, Finset.card_filter]
      rw [sumRangeFuel_eq_sum_Ico 5 _ (prevN + 1) (N + 1) (by omega)] at hcnt_eq
      have hsum_eq : ∑ x ∈ Finset.Ico (prevN + 1) (N + 1), (if isSqf1000 x = true then 1 else 0) =
          ∑ x ∈ Finset.Ico (prevN + 1) (N + 1), (if isSqf1000 x then 1 else 0) :=
        Finset.sum_congr rfl fun _ _ => by simp
      omega
    have hprod' : lhsM * 1024 ^ lhsQ ≤ ∏ m ∈ (Icc 1 N).filter (fun m => isSqf1000 m = true), m := by
      rw [hsplit, Finset.filter_union, Finset.prod_union hdisj]
      have hseg := prodRangeNatFuel_eq_prod_Ico 5 (fun m => if isSqf1000 m then m else 1)
        (prevN + 1) (N + 1) (by omega)
      have hseg_eq : ∏ m ∈ Finset.Ico (prevN + 1) (N + 1), (if isSqf1000 m then m else 1) =
          ∏ m ∈ (Finset.Ico (prevN + 1) (N + 1)).filter (fun m => isSqf1000 m = true), m := by
        rw [← Finset.prod_filter]
      rw [hseg, hseg_eq] at hmul_le
      have h1 := Nat.mul_le_mul_right (1024 ^ prevQ) hmul_le
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hQ_le] at h1
      calc lhsM * 1024 ^ lhsQ
          ≤ (prevM * ∏ m ∈ (Finset.Ico (prevN + 1) (N + 1)).filter (fun m => isSqf1000 m = true), m) *
              1024 ^ prevQ := h1
        _ = (prevM * 1024 ^ prevQ) *
              ∏ m ∈ (Finset.Ico (prevN + 1) (N + 1)).filter (fun m => isSqf1000 m = true), m := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ hprod
    intro t ht
    rcases List.mem_cons.mp ht with rfl | htl
    · exact ⟨hkhi134, by omega, lt_of_lt_of_le hrhs_lt hprod'⟩
    · exact ih N cnt lhsM lhsQ hcnt' hprod' hrest t htl

private lemma l2SmallCert_cover :
    ∀ k, 5 ≤ k → k < 135 → k ≠ 6 → k ≠ 8 →
      ∃ t ∈ l2SmallCert, t.1 ≤ k ∧ k ≤ t.2.1 := by
  have hdec : ∀ k < 135, 5 ≤ k → k ≠ 6 → k ≠ 8 →
      l2SmallCert.any (fun t => t.1 ≤ k && k ≤ t.2.1) = true := by decide
  intro k hk1 hk2 h6 h8
  have h := hdec k hk2 hk1 h6 h8
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

private lemma ESCounterexample.no_l2_lt_135 (E : ESCounterexample) (hl2 : E.l = 2)
    (hk5 : 5 ≤ E.k) (hk135 : E.k < 135) (h6 : E.k ≠ 6) (h8 : E.k ≠ 8) : False := by
  obtain ⟨⟨klo, khi, N, cnt, lhsM, lhsE⟩, ht_mem, hklo, hkhi⟩ := l2SmallCert_cover E.k hk5 hk135 h6 h8
  dsimp only at hklo hkhi
  obtain ⟨hkhi134, hcnt, hlt⟩ := checkL2CertChain_sound 0 0 1 0 l2SmallCert
    (by simp) (by simp) checkL2CertChain_ok (klo, khi, N, cnt, lhsM, lhsE) ht_mem
  set A := (Icc 1 E.k).image E.a
  have hinj : Set.InjOn E.a (Icc 1 E.k : Set ℕ) := fun i hi j hj h => E.a_inj hi hj h
  have hcardA : A.card = E.k := by rw [Finset.card_image_of_injOn hinj]; simp
  have hprod_eq : ∏ i ∈ Icc 1 E.k, E.a i = ∏ a ∈ A, a :=
    (Finset.prod_image (f := id) hinj).symm
  have hlb2 : ∏ m ∈ (Icc 1 N).filter (fun m => isSqf1000 m = true), m ≤ ∏ i ∈ Icc 1 E.k, E.a i := by
    rw [hprod_eq]
    refine prod_filter_sqf_le_prod (fun a ha => ?_) (by rw [hcardA]; omega)
    rcases Finset.mem_image.mp ha with ⟨i, hi, rfl⟩
    exact a_implies_isSqf1000 E hl2 (Finset.mem_Icc.mp hi).1
  have hprod_ne : ∏ i ∈ Icc 1 E.k, E.a i ≠ 0 :=
    (Finset.prod_pos fun i _ => E.a_pos i).ne'
  have hub1 : ∏ i ∈ Icc 1 E.k, E.a i ≤
      ∏ p ∈ primesLt134.toFinset.filter (· < khi), p ^ ub2Range klo khi p := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hprod_ne]
    rw [Finsupp.prod]
    have hsub_supp : (∏ i ∈ Icc 1 E.k, E.a i).factorization.support ⊆
        primesLt134.toFinset.filter (· < khi) := by
      intro p hp
      rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
      obtain ⟨i, hi, hpi⟩ := hp.1.prime.exists_mem_finset_dvd hp.2.1
      have hpk := E.a_prime_lt_k hi hp.1 hpi
      rw [Finset.mem_filter, List.mem_toFinset]
      exact ⟨mem_primesLt134_of_prime hp.1 (by omega), by omega⟩
    calc ∏ p ∈ (∏ i ∈ Icc 1 E.k, E.a i).factorization.support,
            p ^ (∏ i ∈ Icc 1 E.k, E.a i).factorization p
        ≤ ∏ p ∈ primesLt134.toFinset.filter (· < khi),
            p ^ (∏ i ∈ Icc 1 E.k, E.a i).factorization p := by
          refine Finset.prod_le_prod_of_subset_of_one_le hsub_supp fun p hp _ => ?_
          have hp_ok := (List.all_eq_true.mp primesLt134_prime) p (List.mem_toFinset.mp (Finset.mem_filter.mp hp).1)
          exact Nat.one_le_pow _ _ (prime_of_isPrimeLt961 hp_ok).pos
      _ ≤ ∏ p ∈ primesLt134.toFinset.filter (· < khi), p ^ ub2Range klo khi p := by
          refine Finset.prod_le_prod fun p hp => ?_
          have hp_ok := (List.all_eq_true.mp primesLt134_prime) p (List.mem_toFinset.mp (Finset.mem_filter.mp hp).1)
          have hprime := prime_of_isPrimeLt961 hp_ok
          rw [Nat.factorization_prod (fun i _ => (E.a_pos i).ne'), Finsupp.finsetSum_apply]
          exact Nat.pow_le_pow_right hprime.pos (E.sum_a_factorization_le_ub2Range hl2 hklo hkhi hprime)
  rw [rhsProd134_eq klo khi primesLt134 primesLt134_sorted] at hub1
  omega

/-- Complete resolution of `l = 2` for all `k ≥ 3`. -/
private theorem ESCounterexample.no_l_eq_2 (E : ESCounterexample) (hl2 : E.l = 2) : False := by
  by_cases h550 : 550 ≤ E.k
  · exact E.no_l2_large hl2 h550
  · push Not at h550
    by_cases h135 : 135 ≤ E.k
    · exact E.no_l2_135_550 hl2 h135 h550
    · push Not at h135
      by_cases h3 : E.k = 3
      · exact E.no_l2_k3 hl2 h3
      · by_cases h4 : E.k = 4
        · exact E.no_l2_k4 hl2 h4
        · by_cases h6 : E.k = 6
          · exact E.no_l2_k6 hl2 h6
          · by_cases h8 : E.k = 8
            · exact E.no_l2_k8 hl2 h8
            · exact E.no_l2_lt_135 hl2 (by have := E.hk; omega) h135 h6 h8

/-!
## Section 4A: `3 ≤ E.k < 1400` for all `3 ≤ E.l`
-/

private lemma succ_mul_choose_eq' (n k : ℕ) :
    (n + 1) * n.choose k = (n + 1).choose (k + 1) * (k + 1) := by
  by_cases hkn : k ≤ n
  · have h1 := Nat.choose_mul_factorial_mul_factorial hkn
    have h2 := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ n + 1 by omega)
    rw [show n + 1 - (k + 1) = n - k by omega] at h2
    have hpos : 0 < k.factorial * (n - k).factorial :=
      Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (n - k))
    have heq : ((n + 1) * n.choose k) * (k.factorial * (n - k).factorial) =
        ((n + 1).choose (k + 1) * (k + 1)) * (k.factorial * (n - k).factorial) := by
      calc ((n + 1) * n.choose k) * (k.factorial * (n - k).factorial)
          = (n + 1) * (n.choose k * k.factorial * (n - k).factorial) := by ring
        _ = (n + 1) * n.factorial := by rw [h1]
        _ = (n + 1).factorial := (Nat.factorial_succ n).symm
        _ = (n + 1).choose (k + 1) * (k + 1).factorial * (n - k).factorial := h2.symm
        _ = (n + 1).choose (k + 1) * ((k + 1) * k.factorial) * (n - k).factorial := by
              rw [Nat.factorial_succ]
        _ = ((n + 1).choose (k + 1) * (k + 1)) * (k.factorial * (n - k).factorial) := by ring
    exact Nat.eq_of_mul_eq_mul_right hpos heq
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]
    simp

private lemma choose_gt_pow_of_step {r R : ℕ} (hr : 1 ≤ r)
    (hbase : 3 ^ r < (R + 1).choose 2)
    (hstep : ∀ m : ℕ, (m + 4) ^ r ≤ (R + m + 2) * (m + 3) ^ (r - 1)) :
    ∀ l : ℕ, 3 ≤ l → l ^ r < (R + l - 2).choose (l - 1) := by
  intro l hl
  induction l, hl using Nat.le_induction with
  | base => simpa using hbase
  | succ l hl ih =>
    have hmul := succ_mul_choose_eq' (R + l - 2) (l - 1)
    have h1 : R + l - 2 + 1 = R + l - 1 := by omega
    have h2 : l - 1 + 1 = l := by omega
    rw [h1, h2] at hmul
    have hRpos : 0 < R + l - 1 := by omega
    have hlt1 : (R + l - 1) * l ^ r < (R + l - 1) * (R + l - 2).choose (l - 1) :=
      Nat.mul_lt_mul_of_pos_left ih hRpos
    rw [hmul] at hlt1
    have hst := hstep (l - 3)
    rw [show l - 3 + 4 = l + 1 by omega, show R + (l - 3) + 2 = R + l - 1 by omega,
      show l - 3 + 3 = l by omega] at hst
    have hpow : l ^ r = l * l ^ (r - 1) := by
      conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ, mul_comm]
    have hle1 : l * (l + 1) ^ r ≤ (R + l - 1) * l ^ r := by
      rw [hpow]
      calc l * (l + 1) ^ r ≤ l * ((R + l - 1) * l ^ (r - 1)) := Nat.mul_le_mul_left l hst
        _ = (R + l - 1) * (l * l ^ (r - 1)) := by ring
    have hlt2 : l * (l + 1) ^ r < l * (R + l - 1).choose l := by
      calc l * (l + 1) ^ r ≤ (R + l - 1) * l ^ r := hle1
        _ < (R + l - 1).choose l * l := hlt1
        _ = l * (R + l - 1).choose l := mul_comm _ _
    have hlt3 := Nat.lt_of_mul_lt_mul_left hlt2
    simpa [show R + (l + 1) - 2 = R + l - 1 by omega] using hlt3

private lemma choose_gt_pow_r1 (l : ℕ) (hl : 3 ≤ l) : l ^ 1 < (3 + l - 2).choose (l - 1) :=
  choose_gt_pow_of_step (r := 1) (R := 3) (by omega) (by decide) (fun m => by simp; omega) l hl

private lemma choose_gt_pow_r2 (l : ℕ) (hl : 3 ≤ l) : l ^ 2 < (4 + l - 2).choose (l - 1) :=
  choose_gt_pow_of_step (r := 2) (R := 4) (by omega) (by decide)
    (fun m => by
      change (m + 4) ^ 2 ≤ (4 + m + 2) * (m + 3) ^ 1
      have h : (4 + m + 2) * (m + 3) ^ 1 = (m + 4) ^ 2 + (m + 2) := by ring
      omega) l hl

private lemma choose_gt_pow_r3 (l : ℕ) (hl : 3 ≤ l) : l ^ 3 < (7 + l - 2).choose (l - 1) :=
  choose_gt_pow_of_step (r := 3) (R := 7) (by omega) (by decide)
    (fun m => by
      change (m + 4) ^ 3 ≤ (7 + m + 2) * (m + 3) ^ 2
      have h : (7 + m + 2) * (m + 3) ^ 2 = (m + 4) ^ 3 + (3 * m ^ 2 + 15 * m + 17) := by ring
      omega) l hl

private lemma choose_gt_pow_r6 (l : ℕ) (hl : 3 ≤ l) : l ^ 6 < (38 + l - 2).choose (l - 1) :=
  choose_gt_pow_of_step (r := 6) (R := 38) (by omega) (by decide)
    (fun m => by
      change (m + 4) ^ 6 ≤ (38 + m + 2) * (m + 3) ^ 5
      have h : (38 + m + 2) * (m + 3) ^ 5 =
          (m + 4) ^ 6 + (31 * m ^ 5 + 450 * m ^ 4 + 2590 * m ^ 3 + 7365 * m ^ 2 + 10299 * m + 5624) := by ring
      omega) l hl

private lemma choose_gt_pow_r7 (l : ℕ) (hl : 3 ≤ l) : l ^ 7 < (66 + l - 2).choose (l - 1) :=
  choose_gt_pow_of_step (r := 7) (R := 66) (by omega) (by decide)
    (fun m => by
      change (m + 4) ^ 7 ≤ (66 + m + 2) * (m + 3) ^ 6
      have h : (66 + m + 2) * (m + 3) ^ 6 =
          (m + 4) ^ 7 + (58 * m ^ 6 + 1023 * m ^ 5 + 7480 * m ^ 4 + 28975 * m ^ 3 +
            62574 * m ^ 2 + 71201 * m + 33188) := by ring
      omega) l hl

private lemma card_primesLE_le_of_sub {y r : ℕ} {S : Finset ℕ}
    (hS : S.card = r) (hsub : ∀ p ≤ y, p.Prime → p ∈ S) :
    (Nat.primesLE y).card ≤ r := by
  rw [← hS]
  refine Finset.card_le_card fun p hp => ?_
  rcases Nat.mem_primesLE.mp hp with ⟨hle, hpr⟩
  exact hsub p hle hpr

private lemma prime_mem_le17 {p : ℕ} (hle : p ≤ 17) (hp : p.Prime) :
    p ∈ ({2, 3, 5, 7, 11, 13, 17} : Finset ℕ) := by
  have h2 := hp.two_le
  have h4 : ¬ 2 ∣ p ∨ p = 2 := by
    by_cases h : p = 2
    · exact Or.inr h
    · left; intro hd; exact h ((hp.dvd_iff_eq (by norm_num)).mp hd)
  have h9 : ¬ 3 ∣ p ∨ p = 3 := by
    by_cases h : p = 3
    · exact Or.inr h
    · left; intro hd; exact h ((hp.dvd_iff_eq (by norm_num)).mp hd)
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

private lemma card_primesLE_2 : (Nat.primesLE 2).card ≤ 1 :=
  card_primesLE_le_of_sub (S := {2}) (by decide) fun p hle hp => by
    have := hp.two_le; simp only [Finset.mem_singleton]; omega

private lemma card_primesLE_3 : (Nat.primesLE 3).card ≤ 2 :=
  card_primesLE_le_of_sub (S := {2, 3}) (by decide) fun p hle hp => by
    have := hp.two_le; simp only [Finset.mem_insert, Finset.mem_singleton]; omega

private lemma card_primesLE_5 : (Nat.primesLE 5).card ≤ 3 :=
  card_primesLE_le_of_sub (S := {2, 3, 5}) (by decide) fun p hle hp => by
    have hmem := prime_mem_le17 (by omega) hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢; omega

private lemma card_primesLE_13 : (Nat.primesLE 13).card ≤ 6 :=
  card_primesLE_le_of_sub (S := {2, 3, 5, 7, 11, 13}) (by decide) fun p hle hp => by
    have hmem := prime_mem_le17 (by omega) hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢; omega

private lemma card_primesLE_17 : (Nat.primesLE 17).card ≤ 7 :=
  card_primesLE_le_of_sub (S := {2, 3, 5, 7, 11, 13, 17}) (by decide) fun p hle hp =>
    prime_mem_le17 hle hp

private lemma ESCounterexample.smooth_delete_contradiction (E : ESCounterexample)
    {y r Rreq : ℕ} (hl3 : 3 ≤ E.l) (hpi : (Nat.primesLE y).card ≤ r)
    (hch : E.l ^ r < (Rreq + E.l - 2).choose (E.l - 1))
    (hrem : Rreq + ∑ p ∈ (Nat.primesLE (E.k - 1)).filter (fun p => y < p), (E.k + p - 1) / p ≤ E.k) :
    False := by
  set Q := (Nat.primesLE (E.k - 1)).filter (fun p => y < p)
  set R := (Icc 1 E.k).filter (fun i => ∀ p ∈ Q, ¬ p ∣ E.a i)
  have hR_sub : R ⊆ Icc 1 E.k := Finset.filter_subset _ _
  have hsupp : ∀ i ∈ R, ∀ p, p.Prime → p ∣ E.a i → p ∈ Nat.primesLE y := by
    intro i hi p hp hdvd
    have hi_icc : i ∈ Icc 1 E.k := (Finset.mem_filter.mp hi).1
    have hnot : ∀ q ∈ Q, ¬ q ∣ E.a i := (Finset.mem_filter.mp hi).2
    have hpk : p < E.k := E.a_prime_lt_k hi_icc hp hdvd
    rw [Nat.mem_primesLE]
    refine ⟨?_, hp⟩
    by_contra hgt; push Not at hgt
    exact hnot p (Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega, hp⟩, hgt⟩) hdvd
  have hdel_sub : (Icc 1 E.k) \ R ⊆ Q.biUnion (fun p => (Icc 1 E.k).filter (fun i => p ∣ E.a i)) := by
    intro i hi
    rcases Finset.mem_sdiff.mp hi with ⟨hi_icc, hi_notR⟩
    simp only [R, Finset.mem_filter, hi_icc, true_and, not_forall, not_not] at hi_notR
    rcases hi_notR with ⟨p, hpQ, hdvd⟩
    exact Finset.mem_biUnion.mpr ⟨p, hpQ, Finset.mem_filter.mpr ⟨hi_icc, hdvd⟩⟩
  have hdel_card : ((Icc 1 E.k) \ R).card ≤ ∑ p ∈ Q, (E.k + p - 1) / p := by
    calc ((Icc 1 E.k) \ R).card
        ≤ (Q.biUnion (fun p => (Icc 1 E.k).filter (fun i => p ∣ E.a i))).card :=
          Finset.card_le_card hdel_sub
      _ ≤ ∑ p ∈ Q, ((Icc 1 E.k).filter (fun i => p ∣ E.a i)).card := Finset.card_biUnion_le
      _ ≤ ∑ p ∈ Q, (E.k + p - 1) / p := by
          refine Finset.sum_le_sum fun p hpQ => ?_
          have hp : p.Prime := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hpQ).1).2
          have hsub_p : (Icc 1 E.k).filter (fun i => p ∣ E.a i) ⊆
              (Icc 1 E.k).filter (fun i => p ∣ E.n + i) := by
            intro i hi
            rcases Finset.mem_filter.mp hi with ⟨hi_icc, hdvd⟩
            exact Finset.mem_filter.mpr ⟨hi_icc, dvd_trans hdvd (E.a_dvd_n_add (Finset.mem_Icc.mp hi_icc).1)⟩
          exact le_trans (Finset.card_le_card hsub_p) (card_filter_dvd_Icc_bounds E.n E.k p hp.pos).2
  have hcard_R : Rreq ≤ R.card := by
    have hs := Finset.card_sdiff_add_card_eq_card hR_sub
    have hIcc : (Icc 1 E.k).card = E.k := by simp
    omega
  have hpig := E.smooth_pigeonhole hR_sub hsupp
  have hch_mono : (Rreq + E.l - 2).choose (E.l - 1) ≤ (R.card + E.l - 2).choose (E.l - 1) :=
    Nat.choose_le_choose (E.l - 1) (by omega)
  have hpow_mono : E.l ^ (Nat.primesLE y).card ≤ E.l ^ r :=
    Nat.pow_le_pow_right (by omega) hpi
  omega

private def isCand1400 (n : ℕ) : Bool :=
  (n == 2 || n == 3 || n == 5 || n == 7 || n == 11 || n == 13 ||
   n == 17 || n == 19 || n == 23 || n == 29 || n == 31 || n == 37) ||
  (2 ≤ n && n % 2 != 0 && n % 3 != 0 && n % 5 != 0 && n % 7 != 0 &&
   n % 11 != 0 && n % 13 != 0 && n % 17 != 0 && n % 19 != 0 &&
   n % 23 != 0 && n % 29 != 0 && n % 31 != 0 && n % 37 != 0)

private lemma prime_isCand1400 {p : ℕ} (hp : p.Prime) : isCand1400 p = true := by
  by_cases h37 : p ≤ 37
  · have h2 : 2 ≤ p := hp.two_le
    have hnd : ∀ d, 2 ≤ d → d < p → p % d ≠ 0 := fun d hd1 hd2 hmod => by
      have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
      rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega
    have hdec : ∀ n ≤ 37, 2 ≤ n → (∀ d < n, 2 ≤ d → n % d ≠ 0) → isCand1400 n = true := by decide
    exact hdec p h37 h2 (fun d hd1 hd2 => hnd d hd2 hd1)
  · push Not at h37
    have hnd : ∀ d, 2 ≤ d → d ≤ 37 → p % d ≠ 0 := fun d hd1 hd2 hmod => by
      have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
      rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega
    have h2 : p % 2 ≠ 0 := hnd 2 (by omega) (by omega)
    have h3 : p % 3 ≠ 0 := hnd 3 (by omega) (by omega)
    have h5 : p % 5 ≠ 0 := hnd 5 (by omega) (by omega)
    have h7 : p % 7 ≠ 0 := hnd 7 (by omega) (by omega)
    have h11 : p % 11 ≠ 0 := hnd 11 (by omega) (by omega)
    have h13 : p % 13 ≠ 0 := hnd 13 (by omega) (by omega)
    have h17 : p % 17 ≠ 0 := hnd 17 (by omega) (by omega)
    have h19 : p % 19 ≠ 0 := hnd 19 (by omega) (by omega)
    have h23 : p % 23 ≠ 0 := hnd 23 (by omega) (by omega)
    have h29 : p % 29 ≠ 0 := hnd 29 (by omega) (by omega)
    have h31 : p % 31 ≠ 0 := hnd 31 (by omega) (by omega)
    have h37' : p % 37 ≠ 0 := hnd 37 (by omega) (by omega)
    unfold isCand1400
    simp [show 2 ≤ p by omega, h3, h5, h7, h11, h13, h17, h19, h23, h29, h31, h37']
    exact Or.inr (by omega)

-- Four small chunks (≤ 57 primes each) so recursion depth stays tiny (< 180)
private def primes1400_1 : List ℕ := [
  2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
  59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131,
  137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223,
  227, 229, 233, 239, 241, 251, 257, 263, 269
]
private def primes1400_2 : List ℕ := [
  271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367,
  373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461,
  463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571,
  577, 587, 593, 599, 601, 607
]
private def primes1400_3 : List ℕ := [
  613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709,
  719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823,
  827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937,
  941, 947, 953, 967, 971, 977, 983, 991, 997
]
private def primes1400_4 : List ℕ := [
  1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097,
  1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223,
  1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321,
  1327, 1361, 1367, 1373, 1381, 1399
]

private def noCandGap : ℕ → ℕ → Bool
  | 0, _ => true
  | d + 1, n => !isCand1400 n && noCandGap d (n + 1)

private lemma noCandGap_sound :
    ∀ (d n : ℕ), noCandGap d n = true → ∀ m, n ≤ m → m < n + d → isCand1400 m = false
  | 0, _, _, _, h1, h2 => by omega
  | d + 1, n, h, m, h1, h2 => by
    simp only [noCandGap, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases eq_or_lt_of_le h1 with rfl | hlt
    · exact h.1
    · exact noCandGap_sound d (n + 1) h.2 m (by omega) (by omega)

private def checkCoverList (lo hi : ℕ) : List ℕ → Bool
  | [] => decide (lo ≤ hi) && noCandGap (hi - lo) lo
  | x :: xs => decide (lo ≤ x) && noCandGap (x - lo) lo && checkCoverList (x + 1) hi xs

private lemma checkCoverList_sound :
    ∀ (xs : List ℕ) (lo hi : ℕ), checkCoverList lo hi xs = true →
      ∀ m, lo ≤ m → m < hi → isCand1400 m = true → m ∈ xs
  | [], lo, hi, h, m, h1, h2, hm => by
    simp only [checkCoverList, Bool.and_eq_true, decide_eq_true_eq] at h
    have hfalse := noCandGap_sound (hi - lo) lo h.2 m h1 (by omega)
    rw [hm] at hfalse; exact absurd hfalse (by decide)
  | x :: xs, lo, hi, h, m, h1, h2, hm => by
    simp only [checkCoverList, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases lt_trichotomy m x with hlt | rfl | hgt
    · have hfalse := noCandGap_sound (x - lo) lo h.1.2 m h1 (by omega)
      rw [hm] at hfalse; exact absurd hfalse (by decide)
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem x (checkCoverList_sound xs (x + 1) hi h.2 m (by omega) h2 hm)

private lemma primes1400_cover_1 : checkCoverList 0 270 primes1400_1 = true := by decide
private lemma primes1400_cover_2 : checkCoverList 270 610 primes1400_2 = true := by decide
private lemma primes1400_cover_3 : checkCoverList 610 998 primes1400_3 = true := by decide
private lemma primes1400_cover_4 : checkCoverList 998 1400 primes1400_4 = true := by decide

private def sumDelList (y khi : ℕ) : List ℕ → ℕ
  | [] => 0
  | p :: xs => (if y < p && p < khi then (khi + p - 1) / p else 0) + sumDelList y khi xs

private def sumDel1400 (y khi : ℕ) : ℕ :=
  sumDelList y khi primes1400_1 +
  (if 270 < khi then sumDelList y khi primes1400_2 else 0) +
  (if 610 < khi then sumDelList y khi primes1400_3 else 0) +
  (if 998 < khi then sumDelList y khi primes1400_4 else 0)

private lemma sum_finset_le_list_sum (f : ℕ → ℕ) (xs : List ℕ) (Q : Finset ℕ)
    (hsub : ∀ p ∈ Q, p ∈ xs) :
    ∑ p ∈ Q, f p ≤ (xs.map f).sum := by
  induction xs generalizing Q with
  | nil =>
    have hQ : Q = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp => by
      simpa using hsub p hp
    simp [hQ]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have hsub' : ∀ p ∈ Q.erase x, p ∈ xs := fun p hp => by
      rcases Finset.mem_erase.mp hp with ⟨hne, hpQ⟩
      rcases List.mem_cons.mp (hsub p hpQ) with rfl | hmem
      · exact absurd rfl hne
      · exact hmem
    have hih := ih (Q.erase x) hsub'
    by_cases hx : x ∈ Q
    · rw [← Finset.add_sum_erase Q f hx]; exact Nat.add_le_add_left hih _
    · rw [Finset.erase_eq_of_notMem hx] at hih; omega

private lemma sumDelList_eq_map_sum (y khi : ℕ) (xs : List ℕ) :
    sumDelList y khi xs = (xs.map (fun p => if y < p && p < khi then (khi + p - 1) / p else 0)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sumDelList, ih]

private lemma sum_del_le_sumDel1400 {k y khi : ℕ} (hkh : k ≤ khi) (h1400 : khi ≤ 1400) :
    ∑ p ∈ (Nat.primesLE (k - 1)).filter (fun p => y < p), (k + p - 1) / p ≤
      sumDel1400 y khi := by
  set Q := (Nat.primesLE (k - 1)).filter (fun p => y < p)
  set f : ℕ → ℕ := fun p => if y < p && p < khi then (khi + p - 1) / p else 0
  have h1 : ∑ p ∈ Q, (k + p - 1) / p ≤ ∑ p ∈ Q, f p := by
    refine Finset.sum_le_sum fun p hpQ => ?_
    rcases Finset.mem_filter.mp hpQ with ⟨hpLE, hyp⟩
    rcases Nat.mem_primesLE.mp hpLE with ⟨hpk1, hp⟩
    have hpk : p < khi := by omega
    simp only [f, show (y < p && p < khi) = true by simp [hyp, hpk], ↓reduceIte]
    exact Nat.div_le_div_right (by omega)
  set Q1 := Q.filter (fun p => p < 270)
  set Q2 := Q.filter (fun p => 270 ≤ p ∧ p < 610)
  set Q3 := Q.filter (fun p => 610 ≤ p ∧ p < 998)
  set Q4 := Q.filter (fun p => 998 ≤ p)
  have hpart : ∑ p ∈ Q, f p = ∑ p ∈ Q1, f p + ∑ p ∈ Q2, f p + ∑ p ∈ Q3, f p + ∑ p ∈ Q4, f p := by
    have h12 : Q1 ∪ Q2 = Q.filter (fun p => p < 610) := by
      ext p; simp only [Q1, Q2, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, h1⟩ | ⟨h, _, h2⟩) <;> exact ⟨h, by omega⟩
      · rintro ⟨h, hlt⟩
        by_cases h2 : p < 270
        · exact Or.inl ⟨h, h2⟩
        · exact Or.inr ⟨h, by omega, hlt⟩
    have hd12 : Disjoint Q1 Q2 := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      simp only [Q1, Q2, Finset.mem_filter] at hp1 hp2; omega
    have h123 : (Q1 ∪ Q2) ∪ Q3 = Q.filter (fun p => p < 998) := by
      rw [h12]; ext p; simp only [Q3, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, h1⟩ | ⟨h, _, h2⟩) <;> exact ⟨h, by omega⟩
      · rintro ⟨h, hlt⟩
        by_cases h2 : p < 610
        · exact Or.inl ⟨h, h2⟩
        · exact Or.inr ⟨h, by omega, hlt⟩
    have hd123 : Disjoint (Q1 ∪ Q2) Q3 := by
      rw [h12, Finset.disjoint_left]; intro p hp1 hp2
      simp only [Q3, Finset.mem_filter] at hp1 hp2; omega
    have h1234 : ((Q1 ∪ Q2) ∪ Q3) ∪ Q4 = Q := by
      rw [h123]; ext p; simp only [Q4, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases h2 : p < 998
        · exact Or.inl ⟨h, h2⟩
        · exact Or.inr ⟨h, by omega⟩
    have hd1234 : Disjoint ((Q1 ∪ Q2) ∪ Q3) Q4 := by
      rw [h123, Finset.disjoint_left]; intro p hp1 hp2
      simp only [Q4, Finset.mem_filter] at hp1 hp2; omega
    rw [← h1234, Finset.sum_union hd1234, Finset.sum_union hd123, Finset.sum_union hd12]
  have hle1 : ∑ p ∈ Q1, f p ≤ sumDelList y khi primes1400_1 := by
    rw [sumDelList_eq_map_sum]
    refine sum_finset_le_list_sum f primes1400_1 Q1 fun p hp => ?_
    rcases Finset.mem_filter.mp hp with ⟨hpQ, hlt⟩
    have hp' := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hpQ).1).2
    exact checkCoverList_sound _ 0 270 primes1400_cover_1 p (Nat.zero_le p) hlt (prime_isCand1400 hp')
  have hle2 : ∑ p ∈ Q2, f p ≤ if 270 < khi then sumDelList y khi primes1400_2 else 0 := by
    split_ifs with h270
    · rw [sumDelList_eq_map_sum]
      refine sum_finset_le_list_sum f primes1400_2 Q2 fun p hp => ?_
      rcases Finset.mem_filter.mp hp with ⟨hpQ, hge, hlt⟩
      have hp' := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hpQ).1).2
      exact checkCoverList_sound _ 270 610 primes1400_cover_2 p hge hlt (prime_isCand1400 hp')
    · rw [Finset.sum_eq_zero]; intro p hp
      rcases Finset.mem_filter.mp hp with ⟨_, hge, _⟩
      simp [f, show ¬ p < khi by omega]
  have hle3 : ∑ p ∈ Q3, f p ≤ if 610 < khi then sumDelList y khi primes1400_3 else 0 := by
    split_ifs with h610
    · rw [sumDelList_eq_map_sum]
      refine sum_finset_le_list_sum f primes1400_3 Q3 fun p hp => ?_
      rcases Finset.mem_filter.mp hp with ⟨hpQ, hge, hlt⟩
      have hp' := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hpQ).1).2
      exact checkCoverList_sound _ 610 998 primes1400_cover_3 p hge hlt (prime_isCand1400 hp')
    · rw [Finset.sum_eq_zero]; intro p hp
      rcases Finset.mem_filter.mp hp with ⟨_, hge, _⟩
      simp [f, show ¬ p < khi by omega]
  have hle4 : ∑ p ∈ Q4, f p ≤ if 998 < khi then sumDelList y khi primes1400_4 else 0 := by
    split_ifs with h998
    · rw [sumDelList_eq_map_sum]
      refine sum_finset_le_list_sum f primes1400_4 Q4 fun p hp => ?_
      rcases Finset.mem_filter.mp hp with ⟨hpQ, hge⟩
      rcases Nat.mem_primesLE.mp (Finset.mem_filter.mp hpQ).1 with ⟨hpk1, hp'⟩
      exact checkCoverList_sound _ 998 1400 primes1400_cover_4 p hge (by omega) (prime_isCand1400 hp')
    · rw [Finset.sum_eq_zero]; intro p hp
      rcases Finset.mem_filter.mp hp with ⟨_, hge⟩
      simp [f, show ¬ p < khi by omega]
  unfold sumDel1400
  omega

private def checkSmoothIvs (y Rreq : ℕ) : ℕ → List (ℕ × ℕ) → ℕ → Bool
  | prev, [], target => decide (prev == target)
  | prev, (klo, khi) :: rest, target =>
      decide (klo == prev + 1 && klo ≤ khi && Rreq + sumDel1400 y khi ≤ klo) &&
      checkSmoothIvs y Rreq khi rest target

private lemma checkSmoothIvs_sound (y Rreq : ℕ) :
    ∀ (ivs : List (ℕ × ℕ)) (prev target : ℕ),
      checkSmoothIvs y Rreq prev ivs target = true →
      ∀ k, prev + 1 ≤ k → k ≤ target →
        ∃ khi, k ≤ khi ∧ khi ≤ target ∧ Rreq + sumDel1400 y khi ≤ k
  | [], prev, target, h, k, h1, h2 => by
    simp only [checkSmoothIvs, decide_eq_true_eq, beq_iff_eq] at h; omega
  | (klo, khi) :: rest, prev, target, h, k, h1, h2 => by
    simp only [checkSmoothIvs, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨⟨⟨rfl, hklo_hi⟩, hsum⟩, hrest⟩
    have hhi_le : khi ≤ target := by
      clear h1 h2 hsum hklo_hi k
      induction rest generalizing khi with
      | nil => simp only [checkSmoothIvs, decide_eq_true_eq, beq_iff_eq] at hrest; omega
      | cons hd tl ih =>
        rcases hd with ⟨a, b⟩
        simp only [checkSmoothIvs, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hrest
        have := ih b hrest.2
        omega
    by_cases hkhi : k ≤ khi
    · exact ⟨khi, hkhi, hhi_le, by omega⟩
    · exact checkSmoothIvs_sound y Rreq rest khi target hrest k (by omega) h2

private lemma ESCounterexample.no_smooth_range (E : ESCounterexample)
    {y r Rreq prev hi : ℕ} {ivs : List (ℕ × ℕ)} (hl3 : 3 ≤ E.l) (hpi : (Nat.primesLE y).card ≤ r)
    (hch : E.l ^ r < (Rreq + E.l - 2).choose (E.l - 1))
    (hchk : checkSmoothIvs y Rreq prev ivs hi = true)
    (hhi : hi ≤ 1400) (hk1 : prev + 1 ≤ E.k) (hk2 : E.k ≤ hi) : False := by
  obtain ⟨khi, hk_khi, hkhi_hi, hsum⟩ :=
    checkSmoothIvs_sound y Rreq ivs prev hi hchk E.k hk1 hk2
  have hdel := sum_del_le_sumDel1400 (k := E.k) (y := y) hk_khi (by omega)
  exact E.smooth_delete_contradiction hl3 hpi hch (by omega)

-- Verified interval certificates (tiny chunks: fast, tiny recursion depth, tiny RAM)
private lemma ok_y3_6_17 :
    checkSmoothIvs 3 4 5 [(6, 7), (8, 10), (11, 13), (14, 15), (16, 17)] 17 = true := by decide

private lemma ok_y5_18_89 :
    checkSmoothIvs 5 7 17 [(18, 21), (22, 26), (27, 31), (32, 37), (38, 43), (44, 49),
      (50, 56), (57, 62), (63, 68), (69, 73), (74, 78), (79, 83), (84, 88), (89, 89)] 89 = true := by decide

private lemma ok_y13_90_249 :
    checkSmoothIvs 13 38 89 [(90, 93), (94, 97), (98, 103), (104, 109), (110, 116), (117, 127),
      (128, 139), (140, 155), (156, 173), (174, 193), (194, 217), (218, 241), (242, 249)] 249 = true := by decide

private lemma ok_y17_250_592 :
    checkSmoothIvs 17 66 249 [(250, 266), (267, 283), (284, 305), (306, 331), (332, 359),
      (360, 391), (392, 426), (427, 463), (464, 502), (503, 547), (548, 592)] 592 = true := by decide

private lemma ok_y17_593_1026 :
    checkSmoothIvs 17 66 592 [(593, 639), (640, 685), (686, 734), (735, 783), (784, 830),
      (831, 879), (880, 929), (930, 978), (979, 1026)] 1026 = true := by decide

private lemma ok_y17_1027_1399 :
    checkSmoothIvs 17 66 1026 [(1027, 1072), (1073, 1116), (1117, 1160), (1161, 1202),
      (1203, 1242), (1243, 1281), (1282, 1316), (1317, 1351), (1352, 1387), (1388, 1399)] 1399 = true := by decide

private lemma ok_k3_k5 :
    3 + sumDel1400 2 3 ≤ 3 ∧ 3 + sumDel1400 2 5 ≤ 5 ∧
    4 + sumDel1400 3 4 ≤ 4 := by decide

private lemma ESCounterexample.no_l_ge_3_lt_1400 (E : ESCounterexample)
    (hl3 : 3 ≤ E.l) (hk1400 : E.k < 1400) : False := by
  by_cases h3 : E.k = 3
  · have hdel := sum_del_le_sumDel1400 (k := E.k) (y := 2) (khi := 3) (by omega) (by omega)
    exact E.smooth_delete_contradiction hl3 card_primesLE_2 (choose_gt_pow_r1 E.l hl3)
      (by have := ok_k3_k5.1; omega)
  · by_cases h4 : E.k = 4
    · have hdel := sum_del_le_sumDel1400 (k := E.k) (y := 3) (khi := 4) (by omega) (by omega)
      exact E.smooth_delete_contradiction hl3 card_primesLE_3 (choose_gt_pow_r2 E.l hl3)
        (by have := ok_k3_k5.2.2; omega)
    · by_cases h5 : E.k = 5
      · have hdel := sum_del_le_sumDel1400 (k := E.k) (y := 2) (khi := 5) (by omega) (by omega)
        exact E.smooth_delete_contradiction hl3 card_primesLE_2 (choose_gt_pow_r1 E.l hl3)
          (by have := ok_k3_k5.2.1; omega)
      · by_cases h17 : E.k ≤ 17
        · exact E.no_smooth_range hl3 card_primesLE_3 (choose_gt_pow_r2 E.l hl3)
            ok_y3_6_17 (by omega) (by have := E.hk; omega) h17
        · by_cases h89 : E.k ≤ 89
          · exact E.no_smooth_range hl3 card_primesLE_5 (choose_gt_pow_r3 E.l hl3)
              ok_y5_18_89 (by omega) (by omega) h89
          · by_cases h249 : E.k ≤ 249
            · exact E.no_smooth_range hl3 card_primesLE_13 (choose_gt_pow_r6 E.l hl3)
                ok_y13_90_249 (by omega) (by omega) h249
            · by_cases h592 : E.k ≤ 592
              · exact E.no_smooth_range hl3 card_primesLE_17 (choose_gt_pow_r7 E.l hl3)
                  ok_y17_250_592 (by omega) (by omega) h592
              · by_cases h1026 : E.k ≤ 1026
                · exact E.no_smooth_range hl3 card_primesLE_17 (choose_gt_pow_r7 E.l hl3)
                    ok_y17_593_1026 (by omega) (by omega) h1026
                · exact E.no_smooth_range hl3 card_primesLE_17 (choose_gt_pow_r7 E.l hl3)
                    ok_y17_1027_1399 (by omega) (by omega) (by omega)

/-!
## Shared Foundations for Section 4B & 4C: Legendre Lower Bound, `stripLE`, `lemma_2_strip`, Stirling Cancellation
-/

private lemma mul_factorial_factorization_ge {m p : ℕ} (hp : p.Prime) :
    m ≤ (p - 1) * m.factorial.factorization p + (p - 1) * (Nat.log p m + 1) := by
  set r := Nat.log p m + 1
  have hlt : m < p ^ r := Nat.lt_pow_succ_log_self hp.one_lt m
  have hdiv0 : m / p ^ r = 0 := Nat.div_eq_of_lt hlt
  have hstep : ∀ j ∈ Icc 1 r, m / p ^ (j - 1) ≤ p * (m / p ^ j) + (p - 1) := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hpow : p ^ j = p ^ (j - 1) * p := by
      conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ]
    rw [hpow, ← Nat.div_div_eq_div_mul]
    have hdm := Nat.div_add_mod (m / p ^ (j - 1)) p
    have hml := Nat.mod_lt (m / p ^ (j - 1)) hp.pos
    omega
  have hsum_le : ∑ j ∈ Icc 1 r, m / p ^ (j - 1) ≤
      ∑ j ∈ Icc 1 r, (p * (m / p ^ j) + (p - 1)) := Finset.sum_le_sum hstep
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc,
    show r + 1 - 1 = r by omega, smul_eq_mul] at hsum_le
  have hshift : ∑ j ∈ Icc 1 r, m / p ^ (j - 1) = m + ∑ j ∈ Icc 1 r, m / p ^ j := by
    have hr1 : 1 ≤ r := by omega
    have h1 : ∑ j ∈ Icc 1 r, m / p ^ (j - 1) = ∑ j ∈ Icc 0 (r - 1), m / p ^ j := by
      refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
      · intro a ha b hb hab; simp only [Finset.mem_Icc] at ha hb; omega
      · intro b hb; simp only [Finset.mem_Icc] at hb
        exact ⟨b + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j _; rfl
    rw [h1]
    have hsplit0 : Icc 0 (r - 1) = insert 0 (Icc 1 (r - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot0 : (0 : ℕ) ∉ Icc 1 (r - 1) := by simp
    rw [hsplit0, Finset.sum_insert hnot0, pow_zero, Nat.div_one]
    have hsplitr : Icc 1 r = insert r (Icc 1 (r - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotr : r ∉ Icc 1 (r - 1) := by simp; omega
    rw [hsplitr, Finset.sum_insert hnotr, hdiv0, zero_add]
  rw [hshift] at hsum_le
  have hleg := factorial_factorization_ge_sum (m := m) hp r
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hsub : m ≤ (p - 1) * (∑ j ∈ Icc 1 r, m / p ^ j) + (p - 1) * r := by
    have hpm : p * (∑ j ∈ Icc 1 r, m / p ^ j) =
        (p - 1) * (∑ j ∈ Icc 1 r, m / p ^ j) + ∑ j ∈ Icc 1 r, m / p ^ j := by
      rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hp.pos)]
    rw [hpm] at hsum_le
    nlinarith
  exact le_trans hsub (Nat.add_le_add_right (Nat.mul_le_mul_left (p - 1) hleg) _)

private lemma legendre_log_lower {m p : ℕ} (hp : p.Prime) (hm : 1 ≤ m) :
    (m : ℝ) * Real.log (p : ℝ) / ((p : ℝ) - 1) - Real.log (m : ℝ) - Real.log (p : ℝ) ≤
      (m.factorial.factorization p : ℝ) * Real.log (p : ℝ) := by
  have hnat := mul_factorial_factorization_ge (m := m) hp
  have hp2 : 2 ≤ p := hp.two_le
  have hp_r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
  have hcast : (m : ℝ) ≤ ((p : ℝ) - 1) * (m.factorial.factorization p : ℝ) +
      ((p : ℝ) - 1) * ((Nat.log p m : ℝ) + 1) := by
    have h1 : (m : ℝ) ≤ ((p - 1 : ℕ) : ℝ) * (m.factorial.factorization p : ℝ) +
        ((p - 1 : ℕ) : ℝ) * ((Nat.log p m : ℝ) + 1) := by exact_mod_cast hnat
    rwa [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one] at h1
  have hdiv : (m : ℝ) / ((p : ℝ) - 1) ≤ (m.factorial.factorization p : ℝ) + (Nat.log p m : ℝ) + 1 := by
    rw [div_le_iff₀ hp1_pos]; linarith
  have hmul := mul_le_mul_of_nonneg_right hdiv hlogp_pos.le
  have hlog_le : (Nat.log p m : ℝ) * Real.log (p : ℝ) ≤ Real.log (m : ℝ) := by
    rw [← Real.log_pow]
    have hpow : (p : ℝ) ^ Nat.log p m ≤ (m : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self p (by omega : m ≠ 0)
    exact Real.log_le_log (by positivity) hpow
  have hdiv_eq : (m : ℝ) / ((p : ℝ) - 1) * Real.log (p : ℝ) =
      (m : ℝ) * Real.log (p : ℝ) / ((p : ℝ) - 1) := by ring
  linarith

private lemma log_factorial_sub_le {M K : ℕ} (hM : 1 ≤ M) (hMK : M ≤ K) :
    Real.log (K.factorial : ℝ) - Real.log (M.factorial : ℝ) ≤
      (((K - M : ℕ) : ℝ) + 1) * Real.log (K : ℝ) := by
  rw [← logFact_eq_log_factorial K, ← logFact_eq_log_factorial M]
  have hup := logFact_nat_upper K (by omega)
  have hlo := logFact_nat_lower M hM
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hKM : ((K - M : ℕ) : ℝ) = (K : ℝ) - (M : ℝ) := by
    simpa using Nat.cast_sub (R := ℝ) hMK
  have hlog_rat : Real.log ((K : ℝ) / (M : ℝ)) ≤ (K : ℝ) / (M : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hKpos hMpos)
  rw [Real.log_div hKpos.ne' hMpos.ne'] at hlog_rat
  have hMlog : (M : ℝ) * (Real.log (K : ℝ) - Real.log (M : ℝ)) ≤ (K : ℝ) - (M : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hlog_rat hMpos.le
    have h2 : (M : ℝ) * ((K : ℝ) / (M : ℝ) - 1) = (K : ℝ) - (M : ℝ) := by field_simp
    linarith
  rw [hKM]
  linarith

private noncomputable def ESCounterexample.stripLE (E : ESCounterexample) (y i : ℕ) : ℕ :=
  (E.a i).factorization.prod (fun p e => if y < p then p ^ e else 1)

private lemma ESCounterexample.stripLE_pos (E : ESCounterexample) (y i : ℕ) :
    0 < E.stripLE y i := by
  unfold ESCounterexample.stripLE
  rw [Finsupp.prod]
  refine Finset.prod_pos fun p hp => ?_
  rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
  split_ifs
  · exact Nat.pow_pos hp.1.pos
  · exact Nat.one_pos

private lemma ESCounterexample.stripLE_factorization (E : ESCounterexample) (y i p : ℕ) (hp : p.Prime) :
    (E.stripLE y i).factorization p = if y < p then (E.a i).factorization p else 0 := by
  unfold ESCounterexample.stripLE
  rw [Finsupp.prod, Nat.factorization_prod (fun q hq => by
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hq
    split_ifs
    · exact (Nat.pow_pos hq.1.pos).ne'
    · exact Nat.one_ne_zero), Finsupp.finsetSum_apply]
  by_cases hmem : p ∈ (E.a i).factorization.support
  · rw [Finset.sum_eq_single p]
    · split_ifs with hyp
      · rw [hp.factorization_pow, Finsupp.single_eq_same]
      · simp
    · intro q hq hqp
      rw [Nat.support_factorization, Nat.mem_primeFactors] at hq
      split_ifs
      · rw [hq.1.factorization_pow, Finsupp.single_eq_of_ne hqp.symm]
      · simp
    · intro hpnot; exact absurd hmem hpnot
  · have hzero : (E.a i).factorization p = 0 := Finsupp.notMem_support_iff.mp hmem
    rw [hzero, ite_self]
    refine Finset.sum_eq_zero fun q hq => ?_
    have hqp : q ≠ p := fun heq => hmem (heq ▸ hq)
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hq
    split_ifs
    · rw [hq.1.factorization_pow, Finsupp.single_eq_of_ne hqp.symm]
    · simp

private lemma ESCounterexample.stripLE_not_dvd_le (E : ESCounterexample) (y i p : ℕ)
    (hp : p.Prime) (hpy : p ≤ y) : ¬ p ∣ E.stripLE y i := by
  intro hdvd
  have h1 := (hp.dvd_iff_one_le_factorization (E.stripLE_pos y i).ne').mp hdvd
  rw [E.stripLE_factorization y i p hp] at h1; simp [show ¬ y < p by omega] at h1

private lemma ESCounterexample.a_eq_smooth_mul_stripLE (E : ESCounterexample) (y i : ℕ) :
    E.a i = (∏ p ∈ Nat.primesLE y, p ^ (E.a i).factorization p) * E.stripLE y i := by
  have hpos1 : 0 < ∏ p ∈ Nat.primesLE y, p ^ (E.a i).factorization p :=
    Finset.prod_pos fun p hp => Nat.pow_pos (Nat.mem_primesLE.mp hp).2.pos
  have hpos2 : 0 < E.stripLE y i := E.stripLE_pos y i
  apply Nat.eq_of_factorization_eq (E.a_pos i).ne' (Nat.mul_pos hpos1 hpos2).ne'
  intro p
  by_cases hp : p.Prime
  · rw [Nat.factorization_mul hpos1.ne' hpos2.ne', Finsupp.add_apply,
      Nat.factorization_prod (fun q hq => (Nat.pow_pos (Nat.mem_primesLE.mp hq).2.pos).ne'),
      Finsupp.finsetSum_apply, E.stripLE_factorization y i p hp]
    by_cases hyp : y < p
    · have hnot : p ∉ Nat.primesLE y := by rw [Nat.mem_primesLE]; omega
      have hz : ∑ q ∈ Nat.primesLE y, (q ^ (E.a i).factorization q).factorization p = 0 := by
        refine Finset.sum_eq_zero fun q hq => ?_
        have hqp : q ≠ p := fun h => hnot (h ▸ hq)
        rw [(Nat.mem_primesLE.mp hq).2.factorization_pow, Finsupp.single_eq_of_ne hqp.symm]
      rw [hz]; simp [hyp]
    · have hmem : p ∈ Nat.primesLE y := Nat.mem_primesLE.mpr ⟨by omega, hp⟩
      rw [Finset.sum_eq_single p]
      · rw [hp.factorization_pow, Finsupp.single_eq_same]; simp [hyp]
      · intro q hq hqp
        rw [(Nat.mem_primesLE.mp hq).2.factorization_pow, Finsupp.single_eq_of_ne hqp.symm]
      · intro h; exact absurd hmem h
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.factorization_eq_zero_of_not_prime _ hp]

private lemma ESCounterexample.lemma_2_strip (E : ESCounterexample) (y : ℕ) (hy : y < E.k) :
    ∃ S ⊆ Icc 1 E.k,
      E.k + Nat.primeCounting y ≤ S.card + Nat.primeCounting (E.k - 1) ∧
      (∏ p ∈ Nat.primesLE y, p ^ ((E.k - 1).factorial.factorization p)) *
        (∏ i ∈ S, E.stripLE y i) ∣ (E.k - 1).factorial := by
  have hne_Icc : (Icc 1 E.k).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by have := E.hk; omega⟩⟩
  have hex : ∀ p : ℕ, ∃ i ∈ Icc 1 E.k, ∀ j ∈ Icc 1 E.k,
      (E.n + j).factorization p ≤ (E.n + i).factorization p := fun p =>
    Finset.exists_max_image (Icc 1 E.k) (fun j => (E.n + j).factorization p) hne_Icc
  choose ip hip_mem hip_max using hex
  set Pgt : Finset ℕ := (Nat.primesLE (E.k - 1)).filter (fun p => y < p)
  set del : Finset ℕ := Pgt.image ip
  set S : Finset ℕ := (Icc 1 E.k) \ del
  refine ⟨S, Finset.sdiff_subset, ?_, ?_⟩
  · have hsub_le : Nat.primesLE y ⊆ Nat.primesLE (E.k - 1) := by
      intro p hp; rcases Nat.mem_primesLE.mp hp with ⟨hle, hpr⟩
      exact Nat.mem_primesLE.mpr ⟨by omega, hpr⟩
    have hPgt_eq : Pgt = Nat.primesLE (E.k - 1) \ Nat.primesLE y := by
      ext p
      simp only [Pgt, Finset.mem_filter, Finset.mem_sdiff, Nat.mem_primesLE]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h2⟩, fun h => by omega⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h2⟩, by by_contra hc; exact h3 ⟨by omega, h2⟩⟩
    have hcard_le : ∀ m : ℕ, (Nat.primesLE m).card = Nat.primeCounting m := fun m => by
      rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range,
        Nat.primesLE_eq_filter_range]
    have hdel_card : del.card ≤ Nat.primeCounting (E.k - 1) - Nat.primeCounting y := by
      calc del.card ≤ Pgt.card := Finset.card_image_le
        _ = (Nat.primesLE (E.k - 1) \ Nat.primesLE y).card := by rw [hPgt_eq]
        _ = (Nat.primesLE (E.k - 1)).card - (Nat.primesLE y).card := Finset.card_sdiff_of_subset hsub_le
        _ = Nat.primeCounting (E.k - 1) - Nat.primeCounting y := by rw [hcard_le, hcard_le]
    have hpi_le : Nat.primeCounting y ≤ Nat.primeCounting (E.k - 1) := by
      rw [← hcard_le, ← hcard_le]; exact Finset.card_le_card hsub_le
    have hcard_Icc : (Icc 1 E.k).card = E.k := by simp
    have hsdiff : E.k - del.card ≤ S.card := by
      rw [← hcard_Icc]; exact Finset.le_card_sdiff del (Icc 1 E.k)
    omega
  · have hpos1 : 0 < ∏ p ∈ Nat.primesLE y, p ^ ((E.k - 1).factorial.factorization p) :=
      Finset.prod_pos fun p hp => Nat.pow_pos (Nat.mem_primesLE.mp hp).2.pos
    have hpos2 : 0 < ∏ i ∈ S, E.stripLE y i := Finset.prod_pos fun i _ => E.stripLE_pos y i
    rw [← Nat.factorization_le_iff_dvd (Nat.mul_pos hpos1 hpos2).ne' (Nat.factorial_pos _).ne']
    intro p
    by_cases hp : p.Prime
    · rw [Nat.factorization_mul hpos1.ne' hpos2.ne', Finsupp.add_apply,
        Nat.factorization_prod (fun q hq => (Nat.pow_pos (Nat.mem_primesLE.mp hq).2.pos).ne'),
        Nat.factorization_prod (fun i _ => (E.stripLE_pos y i).ne'),
        Finsupp.finsetSum_apply, Finsupp.finsetSum_apply]
      by_cases hpy : p ≤ y
      · have hmem : p ∈ Nat.primesLE y := Nat.mem_primesLE.mpr ⟨hpy, hp⟩
        have h1 : ∑ q ∈ Nat.primesLE y,
            (q ^ (E.k - 1).factorial.factorization q).factorization p =
            (E.k - 1).factorial.factorization p := by
          rw [Finset.sum_eq_single p]
          · rw [hp.factorization_pow, Finsupp.single_eq_same]
          · intro q hq hqp
            rw [(Nat.mem_primesLE.mp hq).2.factorization_pow, Finsupp.single_eq_of_ne hqp.symm]
          · intro h; exact absurd hmem h
        have h2 : ∑ i ∈ S, (E.stripLE y i).factorization p = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [E.stripLE_factorization y i p hp]; simp [show ¬ y < p by omega]
        rw [h1, h2, add_zero]
      · push Not at hpy
        have hnot : p ∉ Nat.primesLE y := by rw [Nat.mem_primesLE]; omega
        have h1 : ∑ q ∈ Nat.primesLE y,
            (q ^ (E.k - 1).factorial.factorization q).factorization p = 0 := by
          refine Finset.sum_eq_zero fun q hq => ?_
          have hqp : q ≠ p := fun h => hnot (h ▸ hq)
          rw [(Nat.mem_primesLE.mp hq).2.factorization_pow, Finsupp.single_eq_of_ne hqp.symm]
        rw [h1, zero_add]
        have hstrip_eq : ∑ i ∈ S, (E.stripLE y i).factorization p =
            ∑ i ∈ S, (E.a i).factorization p :=
          Finset.sum_congr rfl fun i _ => by rw [E.stripLE_factorization y i p hp]; simp [hpy]
        rw [hstrip_eq]
        by_cases hpk : p < E.k
        · set i0 := ip p
          have hi0_mem : i0 ∈ Icc 1 E.k := hip_mem p
          have hi0_icc := Finset.mem_Icc.mp hi0_mem
          have hi0_not_S : i0 ∉ S := by
            intro hmem
            apply (Finset.mem_sdiff.mp hmem).2
            exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega, hp⟩, hpy⟩, rfl⟩
          have hv_le : ∀ i ∈ S, (E.a i).factorization p ≤
              (if i < i0 then i0 - i else i - i0).factorization p := by
            intro i hi
            have hi_icc := Finset.mem_Icc.mp (Finset.sdiff_subset hi)
            have hne_i : i ≠ i0 := fun h => hi0_not_S (h ▸ hi)
            have h1' : (E.a i).factorization p ≤ (E.n + i).factorization p := by
              rw [E.a_factorization hi_icc.1 hp]; exact Nat.mod_le _ _
            have hmax := hip_max p i (Finset.sdiff_subset hi)
            have hpow1 : p ^ (E.n + i).factorization p ∣ E.n + i := Nat.ordProj_dvd _ p
            have hpow2 : p ^ (E.n + i).factorization p ∣ E.n + i0 :=
              dvd_trans (Nat.pow_dvd_pow p hmax) (Nat.ordProj_dvd _ p)
            split_ifs with hlt
            · have hdvd : p ^ (E.n + i).factorization p ∣ i0 - i := by
                simpa [show E.n + i0 - (E.n + i) = i0 - i by omega] using Nat.dvd_sub hpow2 hpow1
              exact le_trans h1' ((hp.pow_dvd_iff_le_factorization (by omega)).mp hdvd)
            · have hdvd : p ^ (E.n + i).factorization p ∣ i - i0 := by
                simpa [show E.n + i - (E.n + i0) = i - i0 by omega] using Nat.dvd_sub hpow1 hpow2
              exact le_trans h1' ((hp.pow_dvd_iff_le_factorization (by omega)).mp hdvd)
          have hsum_le : ∑ i ∈ S, (E.a i).factorization p ≤
              ∑ i ∈ S.filter (fun i => i < i0), (i0 - i).factorization p +
              ∑ i ∈ S.filter (fun i => ¬ i < i0), (i - i0).factorization p := by
            rw [← Finset.sum_filter_add_sum_filter_not S (fun i => i < i0)]
            refine Nat.add_le_add ?_ ?_
            · refine Finset.sum_le_sum fun i hi => ?_
              have hmem := Finset.mem_filter.mp hi
              simpa [hmem.2] using hv_le i hmem.1
            · refine Finset.sum_le_sum fun i hi => ?_
              have hmem := Finset.mem_filter.mp hi
              simpa [hmem.2] using hv_le i hmem.1
          have hlt_le : ∑ i ∈ S.filter (fun i => i < i0), (i0 - i).factorization p ≤
              (i0 - 1).factorial.factorization p := by
            have h1' : ∑ i ∈ S.filter (fun i => i < i0), (i0 - i).factorization p =
                ∑ d ∈ (S.filter (fun i => i < i0)).image (fun i => i0 - i), d.factorization p := by
              symm; refine Finset.sum_image fun a ha b hb heq => ?_
              have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2; omega
            rw [h1', ← prod_Icc_one_eq_factorial,
              Nat.factorization_prod (fun d hd => by have := (Finset.mem_Icc.mp hd).1; omega),
              Finsupp.finsetSum_apply]
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
            intro d hd; rcases Finset.mem_image.mp hd with ⟨i, hi, rfl⟩
            have hi_f := Finset.mem_filter.mp hi
            have hi_icc := Finset.mem_Icc.mp (Finset.sdiff_subset hi_f.1)
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have hgt_le : ∑ i ∈ S.filter (fun i => ¬ i < i0), (i - i0).factorization p ≤
              (E.k - i0).factorial.factorization p := by
            have h1' : ∑ i ∈ S.filter (fun i => ¬ i < i0), (i - i0).factorization p =
                ∑ d ∈ (S.filter (fun i => ¬ i < i0)).image (fun i => i - i0), d.factorization p := by
              symm; refine Finset.sum_image fun a ha b hb heq => ?_
              have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2; omega
            rw [h1', ← prod_Icc_one_eq_factorial,
              Nat.factorization_prod (fun d hd => by have := (Finset.mem_Icc.mp hd).1; omega),
              Finsupp.finsetSum_apply]
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
            intro d hd; rcases Finset.mem_image.mp hd with ⟨i, hi, rfl⟩
            have hi_f := Finset.mem_filter.mp hi
            have hi_icc := Finset.mem_Icc.mp (Finset.sdiff_subset hi_f.1)
            have hne_i : i ≠ i0 := fun h => hi0_not_S (h ▸ hi_f.1)
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have hdvd_fac : (i0 - 1).factorial * (E.k - i0).factorial ∣ (E.k - 1).factorial := by
            have hch := Nat.choose_mul_factorial_mul_factorial (show i0 - 1 ≤ E.k - 1 by omega)
            rw [show E.k - 1 - (i0 - 1) = E.k - i0 by omega] at hch
            exact ⟨(E.k - 1).choose (i0 - 1), by linarith⟩
          have hv_fac := (Nat.factorization_le_iff_dvd
            (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)).ne'
            (Nat.factorial_pos _).ne').mpr hdvd_fac p
          rw [Nat.factorization_mul (Nat.factorial_pos _).ne' (Nat.factorial_pos _).ne',
            Finsupp.add_apply] at hv_fac
          omega
        · have hz : ∑ i ∈ S, (E.a i).factorization p = 0 := by
            refine Finset.sum_eq_zero fun i hi => ?_
            by_contra hnz
            have hdvd := (hp.dvd_iff_one_le_factorization (E.a_pos i).ne').mpr (by omega)
            have := E.a_prime_lt_k (Finset.sdiff_subset hi) hp hdvd
            omega
          rw [hz]; exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]; exact Nat.zero_le _

/-!
## Section 4C: `5 ≤ E.l` and `1400 ≤ E.k` (plus `y5Cert` giving `5 * π(k - 1) ≤ k` on `[1400, 3014]`)
-/

private lemma primesLE_5_eq : Nat.primesLE 5 = ({2, 3, 5} : Finset ℕ) := by
  ext p; simp only [Nat.mem_primesLE, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hle, hp⟩
    have h2 := hp.two_le
    have hne4 : p ≠ 4 := fun h => by subst h; norm_num at hp
    omega
  · rintro (rfl | rfl | rfl) <;> exact ⟨by omega, by norm_num⟩

private lemma choose_add_four_five_gt_cube {l : ℕ} (hl : 5 ≤ l) :
    l ^ 3 < (l + 4).choose 5 := by
  have hdesc := Nat.descFactorial_eq_factorial_mul_choose (l + 4) 5
  have h5fac : Nat.factorial 5 = 120 := by decide
  rw [h5fac] at hdesc
  have hexp : (l + 4).descFactorial 5 = (l + 4) * (l + 3) * (l + 2) * (l + 1) * l := by
    simp [Nat.descFactorial_succ, Nat.descFactorial_zero]; ring
  rw [hexp] at hdesc
  set m := l - 5
  have hl_eq : l = m + 5 := by omega
  have hpoly : (m + 9) * (m + 8) * (m + 7) * (m + 6) * (m + 5) =
      120 * (m + 5) ^ 3 + (m ^ 5 + 35 * m ^ 4 + 365 * m ^ 3 + 1525 * m ^ 2 + 2274 * m + 120) := by
    ring
  rw [hl_eq] at hdesc ⊢
  have hlt : 120 * (m + 5) ^ 3 < 120 * (m + 5 + 4).choose 5 := by
    rw [← hdesc]
    have h1 : (m + 5 + 4) * (m + 5 + 3) * (m + 5 + 2) * (m + 5 + 1) * (m + 5) =
        (m + 9) * (m + 8) * (m + 7) * (m + 6) * (m + 5) := by ring
    rw [h1, hpoly]; omega
  exact Nat.lt_of_mul_lt_mul_left hlt

private lemma ESCounterexample.card_strip5_fiber_le_five (E : ESCounterexample)
    (hl5 : 5 ≤ E.l) (w : ℕ) :
    ((Icc 1 E.k).filter (fun i => E.stripLE 5 i = w)).card ≤ 5 := by
  set R := (Icc 1 E.k).filter (fun i => E.stripLE 5 i = w)
  set P := Nat.primesLE 5
  have hR_sub : R ⊆ Icc 1 E.k := Finset.filter_subset _ _
  have hP_card : P.card = 3 := by rw [show P = {2, 3, 5} from primesLE_5_eq]; decide
  -- Every multiset of size l - 1 in R is uniquely determined by its (2, 3, 5) exponent sums mod l!
  let f : Sym R (E.l - 1) → (P → Fin E.l) := fun s p =>
    ⟨(((s : Multiset R).map (fun i => (E.a i.1).factorization p.1)).sum) % E.l,
      Nat.mod_lt _ (by omega)⟩
  have hinj : Function.Injective f := by
    intro s1 s2 hfeq
    by_contra hne
    set I : Multiset ℕ := (s1 : Multiset R).map Subtype.val
    set J : Multiset ℕ := (s2 : Multiset R).map Subtype.val
    have hIJ : I ≠ J := by
      intro heq; apply hne; apply Subtype.ext
      exact Multiset.map_injective Subtype.val_injective heq
    have hI_mem : ∀ i ∈ I, i ∈ Icc 1 E.k := fun i hi => by
      rcases Multiset.mem_map.mp hi with ⟨x, _, rfl⟩; exact hR_sub x.2
    have hJ_mem : ∀ j ∈ J, j ∈ Icc 1 E.k := fun j hj => by
      rcases Multiset.mem_map.mp hj with ⟨x, _, rfl⟩; exact hR_sub x.2
    have hI_card : I.card = E.l - 1 := by simp [I]
    have hJ_card : J.card = E.l - 1 := by simp [J]
    obtain ⟨p, hp, _, hdiff⟩ := E.super_lemma_1 (by omega) (by omega)
      hI_mem hJ_mem hI_card hJ_card hIJ
    by_cases hpP : p ∈ P
    · have hval := congrArg (fun g => (g ⟨p, hpP⟩).1) hfeq
      simp only [f, I, J, Multiset.map_map] at hval hdiff
      exact hdiff hval
    · have hp5 : 5 < p := by
        by_contra hle; exact hpP (Nat.mem_primesLE.mpr ⟨by omega, hp⟩)
      have hconst : ∀ (s : Sym R (E.l - 1)),
          (((s : Multiset R).map Subtype.val).map (fun i => (E.a i).factorization p)).sum =
            (E.l - 1) * w.factorization p := by
        intro s
        have hmap : ((s : Multiset R).map Subtype.val).map (fun i => (E.a i).factorization p) =
            Multiset.replicate (E.l - 1) (w.factorization p) := by
          rw [Multiset.map_map]
          have hpt : ∀ x ∈ (s : Multiset R), (E.a x.1).factorization p = w.factorization p := by
            intro x _
            have hxw : E.stripLE 5 x.1 = w := (Finset.mem_filter.mp x.2).2
            have hfac := E.stripLE_factorization 5 x.1 p hp
            rw [hxw] at hfac; simp [hp5] at hfac; exact hfac.symm
          have heq1 : (s : Multiset R).map (fun x => (E.a x.1).factorization p) =
              (s : Multiset R).map (fun _ => w.factorization p) :=
            Multiset.map_congr rfl hpt
          change Multiset.map (fun x : R => (E.a x.1).factorization p) ↑s = _
          rw [heq1, Multiset.map_const']; congr 1; exact s.2
        rw [hmap, Multiset.sum_replicate, smul_eq_mul]
      rw [hconst s1, hconst s2] at hdiff
      exact hdiff rfl
  have hcard_le : Fintype.card (Sym R (E.l - 1)) ≤ Fintype.card (P → Fin E.l) :=
    Fintype.card_le_of_injective f hinj
  rw [Sym.card_sym_eq_multichoose, Nat.multichoose_eq, Fintype.card_coe,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hP_card] at hcard_le
  have hle : (R.card + E.l - 2).choose (E.l - 1) ≤ E.l ^ 3 := by
    simpa [show R.card + (E.l - 1) - 1 = R.card + E.l - 2 by omega] using hcard_le
  by_contra hgt; push Not at hgt
  have h6 : 6 ≤ R.card := by omega
  have hch_mono : (E.l + 4).choose (E.l - 1) ≤ (R.card + E.l - 2).choose (E.l - 1) :=
    Nat.choose_le_choose (E.l - 1) (by omega)
  have hsym : (E.l + 4).choose (E.l - 1) = (E.l + 4).choose 5 := by
    rw [← Nat.choose_symm (show E.l - 1 ≤ E.l + 4 by omega)]
    congr 1; omega
  have hgt_cube := choose_add_four_five_gt_cube hl5
  omega

private lemma card_coprime30_Icc_mul30 (q : ℕ) :
    ((Icc 1 (30 * q)).filter (fun x => ¬ 2 ∣ x ∧ ¬ 3 ∣ x ∧ ¬ 5 ∣ x)).card = 8 * q := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hsplit : Icc 1 (30 * (q + 1)) = Icc 1 (30 * q) ∪ Icc (30 * q + 1) (30 * q + 30) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Icc 1 (30 * q)) (Icc (30 * q + 1) (30 * q + 30)) := by
      rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hsplit, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj), ih]
    have hblk : (Icc (30 * q + 1) (30 * q + 30)).filter (fun x => ¬ 2 ∣ x ∧ ¬ 3 ∣ x ∧ ¬ 5 ∣ x) =
        ({1, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ).image (fun r => 30 * q + r) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨h1, h2⟩, hnd2, hnd3, hnd5⟩
        refine ⟨x - 30 * q, ?_, by omega⟩
        have hdec : ∀ r : Fin 31, 1 ≤ r.1 → r.1 % 2 ≠ 0 → r.1 % 3 ≠ 0 → r.1 % 5 ≠ 0 →
            r.1 = 1 ∨ r.1 = 7 ∨ r.1 = 11 ∨ r.1 = 13 ∨ r.1 = 17 ∨ r.1 = 19 ∨ r.1 = 23 ∨ r.1 = 29 := by decide
        have h1' : 1 ≤ x - 30 * q := by omega
        have h2' : (x - 30 * q) % 2 ≠ 0 := by omega
        have h3' : (x - 30 * q) % 3 ≠ 0 := by omega
        have h5' : (x - 30 * q) % 5 ≠ 0 := by omega
        exact hdec ⟨x - 30 * q, by omega⟩ h1' h2' h3' h5' 
      · rintro ⟨r, hr, rfl⟩
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨⟨by omega, by omega⟩, by omega, by omega, by omega⟩
    rw [hblk, Finset.card_image_of_injective _ (fun a b h => by omega)]
    have h8 : ({1, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ).card = 8 := by decide
    rw [h8]; ring

private lemma prod_Ico_div40 (N : ℕ) (hN : 80 ≤ N) :
    ∏ r ∈ Finset.Ico 40 N, (30 * (r / 40)) =
      30 ^ (N - 40) * ((N - 40) / 40).factorial ^ 40 * ((N - 40) / 40 + 1) ^ ((N - 40) % 40) := by
  set M := N - 40
  set m := M / 40
  set rem := M % 40
  have hM : M = 40 * m + rem := by omega
  have hN_eq : N = 40 * (m + 1) + rem := by omega
  have hsplit : Finset.Ico 40 N = Finset.Ico 40 (40 * (m + 1)) ∪ Finset.Ico (40 * (m + 1)) N := by
    ext r; simp only [Finset.mem_Ico, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Ico 40 (40 * (m + 1))) (Finset.Ico (40 * (m + 1)) N) := by
    rw [Finset.disjoint_left]; intro r h1 h2; simp only [Finset.mem_Ico] at h1 h2; omega
  rw [hsplit, Finset.prod_union hdisj]
  have htail : ∏ r ∈ Finset.Ico (40 * (m + 1)) N, (30 * (r / 40)) = (30 * (m + 1)) ^ rem := by
    have hconst : ∀ r ∈ Finset.Ico (40 * (m + 1)) N, 30 * (r / 40) = 30 * (m + 1) := by
      intro r hr; simp only [Finset.mem_Ico] at hr
      have hdiv : r / 40 = m + 1 := by omega
      rw [hdiv]
    rw [Finset.prod_congr rfl hconst, Finset.prod_const, Nat.card_Ico, show N - 40 * (m + 1) = rem by omega]
  have hfull : ∀ q : ℕ, ∏ r ∈ Finset.Ico 40 (40 * (q + 1)), (30 * (r / 40)) =
      30 ^ (40 * q) * q.factorial ^ 40 := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      have hs : Finset.Ico 40 (40 * (q + 1 + 1)) =
          Finset.Ico 40 (40 * (q + 1)) ∪ Finset.Ico (40 * (q + 1)) (40 * (q + 1 + 1)) := by
        ext r; simp only [Finset.mem_Ico, Finset.mem_union]; omega
      have hd : Disjoint (Finset.Ico 40 (40 * (q + 1))) (Finset.Ico (40 * (q + 1)) (40 * (q + 1 + 1))) := by
        rw [Finset.disjoint_left]; intro r h1 h2; simp only [Finset.mem_Ico] at h1 h2; omega
      rw [hs, Finset.prod_union hd, ih]
      have hblk : ∏ r ∈ Finset.Ico (40 * (q + 1)) (40 * (q + 1 + 1)), (30 * (r / 40)) =
          (30 * (q + 1)) ^ 40 := by
        have hc : ∀ r ∈ Finset.Ico (40 * (q + 1)) (40 * (q + 1 + 1)), 30 * (r / 40) = 30 * (q + 1) := by
          intro r hr; simp only [Finset.mem_Ico] at hr
          have : r / 40 = q + 1 := by omega
          rw [this]
        rw [Finset.prod_congr rfl hc, Finset.prod_const, Nat.card_Ico,
          show 40 * (q + 1 + 1) - 40 * (q + 1) = 40 by omega]
      rw [hblk, mul_pow, Nat.factorial_succ, mul_pow, show 40 * (q + 1) = 40 * q + 40 by omega, pow_add]
      ring
  rw [hfull m, htail, mul_pow, hM, pow_add]
  ring

private lemma prod_coprime30_mult5_lower {S : Finset ℕ} {v : ℕ → ℕ} {N : ℕ}
    (hN : 80 ≤ N) (hcard : S.card = N)
    (hpos : ∀ i ∈ S, 0 < v i)
    (hcop : ∀ i ∈ S, ¬ 2 ∣ v i ∧ ¬ 3 ∣ v i ∧ ¬ 5 ∣ v i)
    (hmult : ∀ w : ℕ, (S.filter (fun i => v i = w)).card ≤ 5) :
    30 ^ (N - 40) * ((N - 40) / 40).factorial ^ 40 * ((N - 40) / 40 + 1) ^ ((N - 40) % 40) ≤
      ∏ i ∈ S, v i := by
  -- Order S lexicographically by (v i, i) using Prod.Lex ℕ ℕ
  set T : Finset (ℕ ×ₗ ℕ) := S.image (fun i => toLex (v i, i))
  have hinj_T : Set.InjOn (fun i => toLex (v i, i)) (S : Set ℕ) := by
    intro a _ b _ h
    have h' : (v a, a) = (v b, b) := toLex.injective h
    exact congrArg Prod.snd h'
  have hT_card : T.card = N := by rw [Finset.card_image_of_injOn hinj_T, hcard]
  have hprod_T : ∏ i ∈ S, v i = ∏ t ∈ T, (ofLex t).1 := by
    rw [Finset.prod_image hinj_T]; rfl
  let e := T.orderEmbOfFin hT_card
  have hprod_e : ∏ t ∈ T, (ofLex t).1 = ∏ r : Fin N, (ofLex (e r)).1 := by
    have h1 : ∏ t ∈ Finset.univ.image (fun r : Fin N => e r), (ofLex t).1 =
        ∏ r : Fin N, (ofLex (e r)).1 :=
      Finset.prod_image (fun _ _ _ _ h => e.injective h)
    rw [← h1]; congr 1; ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun hx => ⟨(T.orderIsoOfFin hT_card).symm ⟨x, hx⟩, by simp [e, Finset.orderEmbOfFin]⟩,
      fun ⟨r, hr⟩ => hr ▸ Finset.orderEmbOfFin_mem T hT_card r⟩
  have hcard_le_30q : ∀ q : ℕ, (S.filter (fun i => v i ≤ 30 * q)).card ≤ 40 * q := by
    intro q
    set L := S.filter (fun i => v i ≤ 30 * q)
    set C := (Icc 1 (30 * q)).filter (fun x => ¬ 2 ∣ x ∧ ¬ 3 ∣ x ∧ ¬ 5 ∣ x)
    have hmaps : ∀ i ∈ L, v i ∈ C := by
      intro i hi; rcases Finset.mem_filter.mp hi with ⟨hiS, hle⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos i hiS, hle⟩, hcop i hiS⟩
    have hfib := Finset.card_eq_sum_card_fiberwise (f := v) (s := L) (t := C) hmaps
    rw [hfib]
    have hle5 : ∀ w ∈ C, (L.filter (fun i => v i = w)).card ≤ 5 := by
      intro w _
      exact le_trans (Finset.card_le_card (fun i hi => by
        rcases Finset.mem_filter.mp hi with ⟨hiL, hiw⟩
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hiL).1, hiw⟩)) (hmult w)
    calc ∑ w ∈ C, (L.filter (fun i => v i = w)).card
        ≤ ∑ _w ∈ C, 5 := Finset.sum_le_sum hle5
      _ = C.card * 5 := by rw [Finset.sum_const, smul_eq_mul]
      _ = 40 * q := by rw [card_coprime30_Icc_mul30 q]; ring
  have hge_r : ∀ r : Fin N, (if 40 ≤ r.1 then 30 * (r.1 / 40) else 1) ≤ (ofLex (e r)).1 := by
    intro r
    have hmemT : e r ∈ T := Finset.orderEmbOfFin_mem T hT_card r
    rcases Finset.mem_image.mp hmemT with ⟨ir, hirS, hir_eq⟩
    split_ifs with h40
    · set q := r.1 / 40
      by_contra hbad; push Not at hbad
      -- All t <= r give distinct elements (ofLex (e t)).2 ∈ S with v ≤ 30*q!
      set Rle := Finset.univ.filter (fun t : Fin N => t ≤ r)
      have hsubL : Rle.image (fun t => (ofLex (e t)).2) ⊆ S.filter (fun i => v i ≤ 30 * q) := by
        intro i hi
        rcases Finset.mem_image.mp hi with ⟨t, ht, rfl⟩
        have htr : t ≤ r := (Finset.mem_filter.mp ht).2
        have hmem_t : e t ∈ T := Finset.orderEmbOfFin_mem T hT_card t
        rcases Finset.mem_image.mp hmem_t with ⟨it, hitS, hit_eq⟩
        have he_le : e t ≤ e r := e.monotone htr
        have hf_le : (ofLex (e t)).1 ≤ (ofLex (e r)).1 := by
          rcases Prod.Lex.le_iff.mp he_le with hlt | ⟨heq1, _⟩
          · exact hlt.le
          · exact heq1.le
        have hit_eq' : ofLex (e t) = (v it, it) := by rw [← hit_eq]; rfl
        rw [hit_eq'] at hf_le ⊢
        dsimp only at hf_le ⊢
        exact Finset.mem_filter.mpr ⟨hitS, by omega⟩
      have hinj_snd : Set.InjOn (fun t : Fin N => (ofLex (e t)).2) (Rle : Set (Fin N)) := by
        intro t1 _ t2 _ hsnd
        have hm1 : e t1 ∈ T := Finset.orderEmbOfFin_mem T hT_card t1
        have hm2 : e t2 ∈ T := Finset.orderEmbOfFin_mem T hT_card t2
        rcases Finset.mem_image.mp hm1 with ⟨i1, _, hi1⟩
        rcases Finset.mem_image.mp hm2 with ⟨i2, _, hi2⟩
        have h1' : ofLex (e t1) = (v i1, i1) := by rw [← hi1]; rfl
        have h2' : ofLex (e t2) = (v i2, i2) := by rw [← hi2]; rfl
        dsimp only at hsnd
        rw [h1', h2'] at hsnd
        dsimp only at hsnd
        have he_eq : e t1 = e t2 := by rw [← hi1, ← hi2, hsnd]
        exact e.injective he_eq
      have hc1 := Finset.card_le_card hsubL
      rw [Finset.card_image_of_injOn hinj_snd] at hc1
      have hc2 : Rle.card = r.1 + 1 := by
        have hbij : Rle.card = (Finset.range (r.1 + 1)).card := by
          refine Finset.card_bij (fun t _ => t.1) ?_ ?_ ?_
          · intro t ht; simp only [Rle, Finset.mem_filter, Finset.mem_univ, true_and] at ht
            exact Finset.mem_range.mpr (Nat.lt_succ_of_le ht)
          · intro a _ b _ h; exact Fin.ext h
          · intro b hb; rw [Finset.mem_range] at hb
            exact ⟨⟨b, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_le_mk.mpr (by omega)⟩, rfl⟩
        rw [hbij, Finset.card_range]
      have h40q := hcard_le_30q q
      omega
    · have hir_eq' : ofLex (e r) = (v ir, ir) := by rw [← hir_eq]; rfl
      rw [hir_eq']; exact hpos ir hirS
  rw [hprod_T, hprod_e, ← prod_Ico_div40 N hN]
  have hprod_fin : ∏ r ∈ Finset.Ico 40 N, (30 * (r / 40)) =
      ∏ r : Fin N, (if 40 ≤ r.1 then 30 * (r.1 / 40) else 1) := by
    rw [← Finset.prod_filter]
    symm
    refine Finset.prod_bij (fun r _ => r.1) ?_ ?_ ?_ ?_
    · intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      exact Finset.mem_Ico.mpr ⟨hr, r.2⟩
    · intro a _ b _ h; exact Fin.ext h
    · intro b hb; rcases Finset.mem_Ico.mp hb with ⟨h1, h2⟩
      exact ⟨⟨b, h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩
    · intro r _; rfl
  rw [hprod_fin]
  exact Finset.prod_le_prod fun r _ => hge_r r
private lemma log_block30_sub_le {M K : ℕ} (hM : 40 ≤ M) (hMK : M ≤ K) :
    Real.log (K.factorial : ℝ) -
      Real.log ((30 : ℝ) ^ M * ((M / 40).factorial : ℝ) ^ 40 * ((M / 40 + 1 : ℕ) : ℝ) ^ (M % 40)) ≤
      (K : ℝ) * Real.log (4 / 3 : ℝ) +
      ((K - M : ℕ) : ℝ) * (Real.log (K : ℝ) - Real.log (4 / 3 : ℝ)) + Real.log (K : ℝ) - 39 := by
  set m := M / 40
  set rem := M % 40
  have hm1 : 1 ≤ m := by omega
  have hrem : rem < 40 := Nat.mod_lt M (by omega)
  have hM_eq : M = 40 * m + rem := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hM_r : (M : ℝ) = 40 * (m : ℝ) + (rem : ℝ) := by exact_mod_cast hM_eq
  have hKM_r : ((K - M : ℕ) : ℝ) = (K : ℝ) - (M : ℝ) := by
    simpa using Nat.cast_sub (R := ℝ) hMK
  have hfac_m : (m : ℝ) * Real.log (m : ℝ) - (m : ℝ) + 1 ≤ Real.log (m.factorial : ℝ) := by
    rw [← logFact_eq_log_factorial m]; exact logFact_nat_lower m hm1
  have hfac_K : Real.log (K.factorial : ℝ) ≤ (K : ℝ) * Real.log (K : ℝ) - (K : ℝ) + Real.log (K : ℝ) + 1 := by
    rw [← logFact_eq_log_factorial K]; exact logFact_nat_upper K (by omega)
  -- Key step 1: 40*m*log(M/(40*m)) <= rem
  have hstep1 : 40 * (m : ℝ) * (Real.log (M : ℝ) - Real.log (40 * (m : ℝ))) ≤ (rem : ℝ) := by
    have hlog := Real.log_le_sub_one_of_pos (div_pos hM_pos (by positivity : (0 : ℝ) < 40 * (m : ℝ)))
    rw [Real.log_div hM_pos.ne' (by positivity)] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ 40 * (m : ℝ))
    have hsimp : 40 * (m : ℝ) * ((M : ℝ) / (40 * (m : ℝ)) - 1) = (rem : ℝ) := by
      field_simp; linarith
    linarith
  -- Key step 2: rem * log(M / 40) <= rem * log(m + 1)
  have hstep2 : (rem : ℝ) * Real.log ((M : ℝ) / 40) ≤ (rem : ℝ) * Real.log ((m + 1 : ℕ) : ℝ) := by
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg rem)
    refine Real.log_le_log (by positivity) ?_
    have : (M : ℝ) ≤ 40 * ((m + 1 : ℕ) : ℝ) := by
      push_cast; have : (rem : ℝ) ≤ 40 := by exact_mod_cast hrem.le
      linarith
    linarith
  -- Combine: M * log(M/40) - M + 40 <= 40 * log(m!) + rem * log(m + 1)
  have hlog40m : Real.log (40 * (m : ℝ)) = Real.log 40 + Real.log (m : ℝ) :=
    Real.log_mul (by norm_num) hm_pos.ne'
  have hlogM40 : Real.log ((M : ℝ) / 40) = Real.log (M : ℝ) - Real.log 40 :=
    Real.log_div hM_pos.ne' (by norm_num)
  have hcomb1 : (M : ℝ) * (Real.log (M : ℝ) - Real.log 40) - (M : ℝ) + 40 ≤
      40 * Real.log (m.factorial : ℝ) + (rem : ℝ) * Real.log ((m + 1 : ℕ) : ℝ) := by
    rw [hlog40m] at hstep1
    rw [hlogM40] at hstep2
    have hM_mul : (M : ℝ) * (Real.log (M : ℝ) - Real.log 40) =
        40 * (m : ℝ) * (Real.log (M : ℝ) - Real.log 40) + (rem : ℝ) * (Real.log (M : ℝ) - Real.log 40) := by
      rw [hM_r]; ring
    linarith
  -- Key step 3: M * (log K - log M) <= K - M
  have hstep3 : (M : ℝ) * (Real.log (K : ℝ) - Real.log (M : ℝ)) ≤ (K : ℝ) - (M : ℝ) := by
    have hlog := Real.log_le_sub_one_of_pos (div_pos hK_pos hM_pos)
    rw [Real.log_div hK_pos.ne' hM_pos.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hM_pos.le
    have hsimp : (M : ℝ) * ((K : ℝ) / (M : ℝ) - 1) = (K : ℝ) - (M : ℝ) := by field_simp
    linarith
  -- Key step 4: log 40 - log 30 = log(4/3)
  have hlog43 : Real.log (40 : ℝ) - Real.log (30 : ℝ) = Real.log (4 / 3 : ℝ) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    congr 1; norm_num
  -- Expand log of block product
  have hlog_blk : Real.log ((30 : ℝ) ^ M * ((m.factorial : ℝ) ^ 40) * ((m + 1 : ℕ) : ℝ) ^ rem) =
      (M : ℝ) * Real.log 30 + 40 * Real.log (m.factorial : ℝ) + (rem : ℝ) * Real.log ((m + 1 : ℕ) : ℝ) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    norm_num
  rw [hlog_blk, hKM_r]
  have hident : (K : ℝ) * Real.log (K : ℝ) - (M : ℝ) * Real.log (M : ℝ) =
      ((K : ℝ) - (M : ℝ)) * Real.log (K : ℝ) + (M : ℝ) * (Real.log (K : ℝ) - Real.log (M : ℝ)) := by ring
  have hident2 : (M : ℝ) * Real.log (4 / 3 : ℝ) =
      (K : ℝ) * Real.log (4 / 3 : ℝ) - ((K : ℝ) - (M : ℝ)) * Real.log (4 / 3 : ℝ) := by ring
  have hident3 : (M : ℝ) * (Real.log (M : ℝ) - Real.log 40) + (M : ℝ) * Real.log 30 =
      (M : ℝ) * Real.log (M : ℝ) - (M : ℝ) * Real.log (4 / 3 : ℝ) := by
    rw [← hlog43]; ring
  linarith

private lemma ESCounterexample.l5_log_ineq (E : ESCounterexample) (hl5 : 5 ≤ E.l)
    (hk : 1400 ≤ E.k) (hu : Nat.primeCounting (E.k - 1) + 76 ≤ E.k - 1) :
    ((E.k - 1 : ℕ) : ℝ) * (Real.log 2 + 0.5 * Real.log 3 + 0.25 * Real.log 5 - Real.log (4 / 3 : ℝ)) +
      36 * Real.log (4 / 3 : ℝ) + 39 - Real.log 30 ≤
      ((Nat.primeCounting (E.k - 1) : ℝ) + 40) * Real.log ((E.k - 1 : ℕ) : ℝ) -
      (Nat.primeCounting (E.k - 1) : ℝ) * Real.log (4 / 3 : ℝ) := by
  set K := E.k - 1
  set u := Nat.primeCounting K
  have hK1 : 1 ≤ K := by omega
  obtain ⟨S, hS_sub, hS_card, hdvd⟩ := E.lemma_2_strip 5 (by omega)
  have hpi5 : Nat.primeCounting 5 = 3 := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    have : (Finset.range 6).filter Nat.Prime = {2, 3, 5} := by
      ext p; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hlt, hp⟩; have h2 := hp.two_le
        have hne4 : p ≠ 4 := fun h => by subst h; norm_num at hp
        omega
      · rintro (rfl | rfl | rfl) <;> exact ⟨by omega, by norm_num⟩
    rw [this]; decide
  rw [hpi5] at hS_card
  change E.k + 3 ≤ S.card + u at hS_card
  have hS_ge80 : 80 ≤ S.card := by omega
  have hS_leK1 : S.card ≤ E.k := by
    have := Finset.card_le_card hS_sub; simp at this; exact this
  set M := S.card - 40
  have hM40 : 40 ≤ M := by omega
  have hMK : M ≤ K := by omega
  have hS_pos : ∀ i ∈ S, 0 < E.stripLE 5 i := fun i _ => E.stripLE_pos 5 i
  have hS_cop : ∀ i ∈ S, ¬ 2 ∣ E.stripLE 5 i ∧ ¬ 3 ∣ E.stripLE 5 i ∧ ¬ 5 ∣ E.stripLE 5 i := fun i _ =>
    ⟨E.stripLE_not_dvd_le 5 i 2 (by norm_num) (by omega),
     E.stripLE_not_dvd_le 5 i 3 (by norm_num) (by omega),
     E.stripLE_not_dvd_le 5 i 5 (by norm_num) (by omega)⟩
  have hS_mult : ∀ w : ℕ, (S.filter (fun i => E.stripLE 5 i = w)).card ≤ 5 := fun w =>
    le_trans (Finset.card_le_card fun i hi => by
      rcases Finset.mem_filter.mp hi with ⟨hiS, hiw⟩
      exact Finset.mem_filter.mpr ⟨hS_sub hiS, hiw⟩) (E.card_strip5_fiber_le_five hl5 w)
  have hS_lb := prod_coprime30_mult5_lower (S := S) (v := E.stripLE 5) (N := S.card)
    hS_ge80 rfl hS_pos hS_cop hS_mult
  have hprod5 : ∏ p ∈ Nat.primesLE 5, p ^ (K.factorial.factorization p) =
      2 ^ (K.factorial.factorization 2) * 3 ^ (K.factorial.factorization 3) * 5 ^ (K.factorial.factorization 5) := by
    rw [primesLE_5_eq, Finset.prod_insert (by decide), Finset.prod_pair (by decide)]; ring
  change (∏ p ∈ Nat.primesLE 5, p ^ (K.factorial.factorization p)) * (∏ i ∈ S, E.stripLE 5 i) ∣ K.factorial at hdvd
  rw [hprod5] at hdvd
  have hle_fac : 2 ^ (K.factorial.factorization 2) * 3 ^ (K.factorial.factorization 3) *
      5 ^ (K.factorial.factorization 5) *
      (30 ^ M * (M / 40).factorial ^ 40 * (M / 40 + 1) ^ (M % 40)) ≤ K.factorial := by
    exact le_trans (Nat.mul_le_mul_left _ hS_lb) (Nat.le_of_dvd (Nat.factorial_pos K) hdvd)
  have hle_r : ((2 : ℝ) ^ (K.factorial.factorization 2)) * ((3 : ℝ) ^ (K.factorial.factorization 3)) *
      ((5 : ℝ) ^ (K.factorial.factorization 5)) *
      ((30 : ℝ) ^ M * ((M / 40).factorial : ℝ) ^ 40 * ((M / 40 + 1 : ℕ) : ℝ) ^ (M % 40)) ≤
      (K.factorial : ℝ) := by
    exact_mod_cast hle_fac
  have hlog := Real.log_le_log (by positivity) hle_r
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  have hleg2 := legendre_log_lower (m := K) (p := 2) (by norm_num) hK1
  have hleg3 := legendre_log_lower (m := K) (p := 3) (by norm_num) hK1
  have hleg5 := legendre_log_lower (m := K) (p := 5) (by norm_num) hK1
  rw [show ((2 : ℕ) : ℝ) = 2 by norm_num, show (2 : ℝ) - 1 = 1 by norm_num, div_one] at hleg2
  rw [show ((3 : ℕ) : ℝ) = 3 by norm_num, show (3 : ℝ) - 1 = 2 by norm_num] at hleg3
  rw [show ((5 : ℕ) : ℝ) = 5 by norm_num, show (5 : ℝ) - 1 = 4 by norm_num] at hleg5
  have hblk := log_block30_sub_le hM40 hMK
  have hKM_le : ((K - M : ℕ) : ℝ) ≤ (u : ℝ) + 36 := by
    have : K - M ≤ u + 36 := by omega
    exact_mod_cast this
  have hlog_pos_diff : 0 ≤ Real.log (K : ℝ) - Real.log (4 / 3 : ℝ) := by
    have : (4 / 3 : ℝ) ≤ (K : ℝ) := by
      have : (1399 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 1399 ≤ K)
      linarith
    linarith [Real.log_le_log (by norm_num) this]
  have hmul_KM : ((K - M : ℕ) : ℝ) * (Real.log (K : ℝ) - Real.log (4 / 3 : ℝ)) ≤
      ((u : ℝ) + 36) * (Real.log (K : ℝ) - Real.log (4 / 3 : ℝ)) :=
    mul_le_mul_of_nonneg_right hKM_le hlog_pos_diff
  have hlog30 : Real.log (30 : ℝ) = Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
  linarith

-- Prime counting upper bound via `indSmall3` on `Finset.Ico 0 (n + 1)`
private lemma primeCounting_le_sum_Ico_indSmall3 (n : ℕ) :
    Nat.primeCounting n ≤ ∑ m ∈ Finset.Ico 0 (n + 1), indSmall3 m := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range,
    ← Nat.Ico_zero_eq_range, Finset.card_filter]
  refine Finset.sum_le_sum fun m _ => ?_
  split_ifs with hp
  · rw [prime_implies_indSmall3_eq_one hp]
  · exact Nat.zero_le _

-- Unified 22-interval certificate `y5Cert` covering `[1400, 12999]`
private def checkY5Step (prevHi prevU klo khi u a b : ℕ) : Bool :=
  let B := 2 ^ a * 3 ^ b
  decide (klo == prevHi + 1) &&
  decide (klo ≤ khi) &&
  decide (khi - prevHi ≤ 1024) &&
  decide (prevU + sumRangeFuel 10 indSmall3 prevHi khi == u) &&
  decide (5 * u ≤ klo) &&
  decide ((u + 40) * ((693148 * a + 1098613 * b - 1000000) * B + 1000000 * (khi - 1)) <
    (1357129 * (klo - 1) + 287681 * u + 45950000) * B) &&
  decide (1000000 ≤ 693148 * a + 1098613 * b)

private def checkY5Chain : ℕ → ℕ → List (ℕ × ℕ × ℕ × ℕ × ℕ) → ℕ → ℕ → Bool
  | prevHi, prevU, [], endHi, endU => decide (prevHi == endHi) && decide (prevU == endU)
  | prevHi, prevU, (klo, khi, u, a, b) :: rest, endHi, endU =>
      checkY5Step prevHi prevU klo khi u a b &&
      checkY5Chain khi u rest endHi endU

private lemma checkY5Chain_sound :
    ∀ (ivs : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (prevHi prevU endHi endU : ℕ),
      checkY5Chain prevHi prevU ivs endHi endU = true →
      ∑ m ∈ Finset.Ico 0 prevHi, indSmall3 m = prevU →
      (∑ m ∈ Finset.Ico 0 endHi, indSmall3 m = endU) ∧
      ∀ k, prevHi + 1 ≤ k → k ≤ endHi →
        ∃ klo khi u a b,
          klo ≤ k ∧ k ≤ khi ∧ Nat.primeCounting (k - 1) ≤ u ∧ 5 * u ≤ klo ∧
          1000000 ≤ 693148 * a + 1098613 * b ∧
          (u + 40) * ((693148 * a + 1098613 * b - 1000000) * (2 ^ a * 3 ^ b) + 1000000 * (khi - 1)) <
            (1357129 * (klo - 1) + 287681 * u + 45950000) * (2 ^ a * 3 ^ b)
  | [], prevHi, prevU, endHi, endU, hchk, hsum => by
    simp only [checkY5Chain, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
    rcases hchk with ⟨rfl, rfl⟩
    exact ⟨hsum, fun _ h1 h2 => by omega⟩
  | (klo, khi, u, a, b) :: rest, prevHi, prevU, endHi, endU, hchk, hsum => by
    simp only [checkY5Chain, checkY5Step, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨⟨⟨rfl, hklo_hi⟩, hwid⟩, hu_eq⟩, h5u⟩, hineq⟩, hab⟩, hrest⟩
    have hsum_khi : ∑ m ∈ Finset.Ico 0 khi, indSmall3 m = u := by
      have hsplit : Finset.Ico 0 khi = Finset.Ico 0 prevHi ∪ Finset.Ico prevHi khi := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Ico 0 prevHi) (Finset.Ico prevHi khi) := by
        rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Ico] at h1 h2; omega
      rw [hsplit, Finset.sum_union hdisj, hsum]
      rw [sumRangeFuel_eq_sum_Ico 10 indSmall3 prevHi khi (by omega)] at hu_eq
      exact hu_eq
    have ih := checkY5Chain_sound rest khi u endHi endU hrest hsum_khi
    refine ⟨ih.1, fun k hk1 hk2 => ?_⟩
    by_cases hkhi : k ≤ khi
    · have hpi_le : Nat.primeCounting (k - 1) ≤ u := by
        calc Nat.primeCounting (k - 1)
            ≤ Nat.primeCounting (khi - 1) := Nat.monotone_primeCounting (by omega)
          _ ≤ ∑ m ∈ Finset.Ico 0 (khi - 1 + 1), indSmall3 m := primeCounting_le_sum_Ico_indSmall3 (khi - 1)
          _ = u := by rw [show khi - 1 + 1 = khi by omega, hsum_khi]
      exact ⟨prevHi + 1, khi, u, a, b, hk1, hkhi, hpi_le, h5u, hab, hineq⟩
    · exact ih.2 k (by omega) hk2

-- Base count for Ico 0 1399 (2 tiny sumRangeFuel 10 calls)
private lemma sum_indSmall3_1399_ok :
    sumRangeFuel 10 indSmall3 0 700 + sumRangeFuel 10 indSmall3 700 1399 = 221 := by decide

private lemma sum_indSmall3_1399 : ∑ m ∈ Finset.Ico 0 1399, indSmall3 m = 221 := by
  have hsplit : Finset.Ico 0 1399 = Finset.Ico 0 700 ∪ Finset.Ico 700 1399 := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Ico 0 700) (Finset.Ico 700 1399) := by
    rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Ico] at h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj,
    ← sumRangeFuel_eq_sum_Ico 10 indSmall3 0 700 (by norm_num),
    ← sumRangeFuel_eq_sum_Ico 10 indSmall3 700 1399 (by norm_num)]
  exact sum_indSmall3_1399_ok

-- 5 tiny chunks of y5Cert (4-5 intervals each, fast & low RAM!)
private lemma y5Cert_ok_1 :
    checkY5Chain 1399 221
      [(1400, 1481, 233, 9, 1), (1482, 1571, 247, 9, 1), (1572, 1669, 262, 9, 1),
       (1670, 1789, 277, 11, 0), (1790, 1951, 296, 11, 0)] 1951 296 = true := by decide

private lemma y5Cert_ok_2 :
    checkY5Chain 1951 296
      [(1952, 2137, 321, 11, 0), (2138, 2371, 350, 11, 0), (2372, 2668, 386, 10, 1),
       (2669, 3014, 432, 10, 1)] 3014 432 = true := by decide

private lemma y5Cert_ok_3 :
    checkY5Chain 3014 432
      [(3015, 3461, 483, 10, 1), (3462, 3947, 550, 12, 0), (3948, 4513, 621, 12, 0),
       (4514, 5153, 703, 11, 1)] 5153 703 = true := by decide

private lemma y5Cert_ok_4 :
    checkY5Chain 5153 703
      [(5154, 5861, 796, 11, 1), (5862, 6637, 897, 11, 1), (6638, 7489, 1005, 13, 0),
       (7490, 8377, 1125, 13, 0)] 8377 1125 = true := by decide

private lemma y5Cert_ok_5 :
    checkY5Chain 8377 1125
      [(8378, 9281, 1246, 13, 0), (9282, 10181, 1369, 12, 1), (10182, 11117, 1492, 12, 1),
       (11118, 12073, 1618, 12, 1), (12074, 12999, 1743, 12, 1)] 12999 1743 = true := by decide

private lemma y5Cert_all (k : ℕ) (hk1 : 1400 ≤ k) (hk2 : k ≤ 12999) :
    ∃ klo khi u a b,
      klo ≤ k ∧ k ≤ khi ∧ Nat.primeCounting (k - 1) ≤ u ∧ 5 * u ≤ klo ∧
      1000000 ≤ 693148 * a + 1098613 * b ∧
      (u + 40) * ((693148 * a + 1098613 * b - 1000000) * (2 ^ a * 3 ^ b) + 1000000 * (khi - 1)) <
        (1357129 * (klo - 1) + 287681 * u + 45950000) * (2 ^ a * 3 ^ b) := by
  have c1 := checkY5Chain_sound _ 1399 221 1951 296 y5Cert_ok_1 sum_indSmall3_1399
  have c2 := checkY5Chain_sound _ 1951 296 3014 432 y5Cert_ok_2 c1.1
  have c3 := checkY5Chain_sound _ 3014 432 5153 703 y5Cert_ok_3 c2.1
  have c4 := checkY5Chain_sound _ 5153 703 8377 1125 y5Cert_ok_4 c3.1
  have c5 := checkY5Chain_sound _ 8377 1125 12999 1743 y5Cert_ok_5 c4.1
  by_cases h1 : k ≤ 1951
  · exact c1.2 k hk1 h1
  · by_cases h2 : k ≤ 3014
    · exact c2.2 k (by omega) h2
    · by_cases h3 : k ≤ 5153
      · exact c3.2 k (by omega) h3
      · by_cases h4 : k ≤ 8377
        · exact c4.2 k (by omega) h4
        · exact c5.2 k (by omega) hk2

private lemma primeCounting_mul5_le_1400_3000 {k : ℕ} (hk1 : 1400 ≤ k) (hk2 : k ≤ 3000) :
    5 * Nat.primeCounting (k - 1) ≤ k := by
  obtain ⟨klo, _, u, _, _, hkl, _, hpi, h5u, _, _⟩ := y5Cert_all k hk1 (by omega)
  omega

private lemma ESCounterexample.no_l5_1400_12999 (E : ESCounterexample) (hl5 : 5 ≤ E.l)
    (hk1 : 1400 ≤ E.k) (hk2 : E.k ≤ 12999) : False := by
  obtain ⟨klo, khi, u, a, b, hklo, hkhi, hpi, h5u, hab, hineq_nat⟩ := y5Cert_all E.k hk1 hk2
  have hu_le : Nat.primeCounting (E.k - 1) + 76 ≤ E.k - 1 := by omega
  have hmain := E.l5_log_ineq hl5 hk1 hu_le
  set K := E.k - 1
  set up := Nat.primeCounting K
  have hK_lo : (klo - 1 : ℕ) ≤ K := by omega
  have hK_hi : K ≤ khi - 1 := by omega
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hlog2_lo : (0.693147 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog2_hi : Real.log 2 < (0.693148 : ℝ) := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hlog3_lo : (1.098612 : ℝ) < Real.log 3 := lt_trans (by norm_num) Real.log_three_gt_d9
  have hlog3_hi : Real.log 3 < (1.098613 : ℝ) := lt_trans Real.log_three_lt_d9 (by norm_num)
  have hlog5_lo : (1.609437 : ℝ) < Real.log 5 := lt_trans (by norm_num) Real.log_five_gt_d9
  have hlog5_hi : Real.log 5 < (1.609438 : ℝ) := lt_trans Real.log_five_lt_d9 (by norm_num)
  have hlog43_eq : Real.log (4 / 3 : ℝ) = 2 * Real.log 2 - Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hlog30_eq : Real.log (30 : ℝ) = Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
  have hC5_lo : (1.357129 : ℝ) ≤ Real.log 2 + 0.5 * Real.log 3 + 0.25 * Real.log 5 - Real.log (4 / 3 : ℝ) := by
    rw [hlog43_eq]; linarith
  have hconst_lo : (45.95 : ℝ) ≤ 36 * Real.log (4 / 3 : ℝ) + 39 - Real.log 30 := by
    rw [hlog43_eq, hlog30_eq]; linarith
  have hlog43_lo : (0.287681 : ℝ) ≤ Real.log (4 / 3 : ℝ) := by rw [hlog43_eq]; linarith
  -- Tangent upper bound: log K <= log(khi - 1) <= a * log 2 + b * log 3 + (khi - 1) / B - 1
  set B : ℝ := (2 : ℝ) ^ a * (3 : ℝ) ^ b
  have hB_pos : 0 < B := by positivity
  have hL_ub : Real.log (K : ℝ) ≤
      ((693148 * a + 1098613 * b - 1000000 : ℕ) : ℝ) / 1000000 + ((khi - 1 : ℕ) : ℝ) / B := by
    have hK_le : (K : ℝ) ≤ ((khi - 1 : ℕ) : ℝ) := by exact_mod_cast hK_hi
    have hl1 : Real.log (K : ℝ) ≤ Real.log ((khi - 1 : ℕ) : ℝ) := Real.log_le_log hK_pos hK_le
    have hkhi_pos : (0 : ℝ) < ((khi - 1 : ℕ) : ℝ) := lt_of_lt_of_le hK_pos hK_le
    have ht : Real.log (((khi - 1 : ℕ) : ℝ) / B) ≤ ((khi - 1 : ℕ) : ℝ) / B - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hkhi_pos hB_pos)
    rw [Real.log_div hkhi_pos.ne' hB_pos.ne'] at ht
    have hlogB : Real.log B = (a : ℝ) * Real.log 2 + (b : ℝ) * Real.log 3 := by
      change Real.log ((2 : ℝ) ^ a * (3 : ℝ) ^ b) = _
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    rw [hlogB] at ht
    have hsub_cast : ((693148 * a + 1098613 * b - 1000000 : ℕ) : ℝ) =
        693148 * (a : ℝ) + 1098613 * (b : ℝ) - 1000000 := by
      rw [Nat.cast_sub hab]; push_cast; ring
    rw [hsub_cast]
    have ha_nn : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
    have hb_nn : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
    nlinarith only [hl1, ht, hlog2_hi, hlog3_hi, ha_nn, hb_nn]
  -- Monotonicity in up <= u (since log K - log(4/3) >= 0)
  have hlogK_ge : Real.log (4 / 3 : ℝ) ≤ Real.log (K : ℝ) := by
    refine Real.log_le_log (by norm_num) ?_
    have : (1399 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 1399 ≤ K)
    linarith
  have hup_le : (up : ℝ) ≤ (u : ℝ) := by exact_mod_cast hpi
  have hRHS_mono : ((up : ℝ) + 40) * Real.log (K : ℝ) - (up : ℝ) * Real.log (4 / 3 : ℝ) ≤
      ((u : ℝ) + 40) * Real.log (K : ℝ) - (u : ℝ) * Real.log (4 / 3 : ℝ) := by
    have : ((u : ℝ) - (up : ℝ)) * (Real.log (K : ℝ) - Real.log (4 / 3 : ℝ)) ≥ 0 :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  have hLHS_mono : 1.357129 * ((klo - 1 : ℕ) : ℝ) + 45.95 ≤
      (K : ℝ) * (Real.log 2 + 0.5 * Real.log 3 + 0.25 * Real.log 5 - Real.log (4 / 3 : ℝ)) +
      36 * Real.log (4 / 3 : ℝ) + 39 - Real.log 30 := by
    have hklo_r : ((klo - 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_lo
    nlinarith only [hC5_lo, hconst_lo, hklo_r, hK_pos]
  have hRHS_ub : ((u : ℝ) + 40) * Real.log (K : ℝ) - (u : ℝ) * Real.log (4 / 3 : ℝ) ≤
      ((u : ℝ) + 40) * (((693148 * a + 1098613 * b - 1000000 : ℕ) : ℝ) / 1000000 +
        ((khi - 1 : ℕ) : ℝ) / B) - 0.287681 * (u : ℝ) := by
    have hu_nn : (0 : ℝ) ≤ (u : ℝ) := Nat.cast_nonneg u
    have h1 := mul_le_mul_of_nonneg_left hL_ub (by linarith : (0 : ℝ) ≤ (u : ℝ) + 40)
    have h2 := mul_le_mul_of_nonneg_right hlog43_lo hu_nn
    linarith
  have hcomb : 1.357129 * ((klo - 1 : ℕ) : ℝ) + 0.287681 * (u : ℝ) + 45.95 ≤
      ((u : ℝ) + 40) * (((693148 * a + 1098613 * b - 1000000 : ℕ) : ℝ) / 1000000 +
        ((khi - 1 : ℕ) : ℝ) / B) := by
    linarith only [hmain, hRHS_mono, hLHS_mono, hRHS_ub]
  -- Multiply by 1000000 * B > 0 and contradict hineq_nat!
  have hmul := mul_le_mul_of_nonneg_right hcomb (by positivity : (0 : ℝ) ≤ 1000000 * B)
  have hineq_r : (((u + 40) * ((693148 * a + 1098613 * b - 1000000) * (2 ^ a * 3 ^ b) +
      1000000 * (khi - 1)) : ℕ) : ℝ) <
      (((1357129 * (klo - 1) + 287681 * u + 45950000) * (2 ^ a * 3 ^ b) : ℕ) : ℝ) := by
    exact_mod_cast hineq_nat
  push_cast at hineq_r
  change ((u : ℝ) + 40) * (((693148 * a + 1098613 * b - 1000000 : ℕ) : ℝ) * B +
      1000000 * ((khi - 1 : ℕ) : ℝ)) <
      (1357129 * ((klo - 1 : ℕ) : ℝ) + 287681 * (u : ℝ) + 45950000) * B at hineq_r
  have hR_eq : ((u : ℝ) + 40) * (((693148 * a + 1098613 * b - 1000000 : ℕ) : ℝ) / 1000000 +
      ((khi - 1 : ℕ) : ℝ) / B) * (1000000 * B) =
      ((u : ℝ) + 40) * (((693148 * a + 1098613 * b - 1000000 : ℕ) : ℝ) * B +
        1000000 * ((khi - 1 : ℕ) : ℝ)) := by
    have hBne : B ≠ 0 := hB_pos.ne'
    have h1 : (((693148 * a + 1098613 * b - 1000000 : ℕ) : ℝ) / 1000000 +
        ((khi - 1 : ℕ) : ℝ) / B) * (1000000 * B) =
        ((693148 * a + 1098613 * b - 1000000 : ℕ) : ℝ) * B + 1000000 * ((khi - 1 : ℕ) : ℝ) := by
      rw [add_mul]
      congr 1
      · ring
      · rw [div_mul_eq_mul_div,
          show ((khi - 1 : ℕ) : ℝ) * (1000000 * B) = (1000000 * ((khi - 1 : ℕ) : ℝ)) * B by ring,
          mul_div_cancel_right₀ _ hBne]
    rw [mul_assoc, h1]
  have hL_eq : (1.357129 * ((klo - 1 : ℕ) : ℝ) + 0.287681 * (u : ℝ) + 45.95) * (1000000 * B) =
      (1357129 * ((klo - 1 : ℕ) : ℝ) + 287681 * (u : ℝ) + 45950000) * B := by ring
  rw [hR_eq, hL_eq] at hmul
  linarith only [hmul, hineq_r]

private lemma ESCounterexample.no_l5_ge_13000 (E : ESCounterexample) (hl5 : 5 ≤ E.l)
    (hk : 13000 ≤ E.k) : False := by
  set K := E.k - 1
  have hK : 12999 ≤ K := by omega
  have hK_r : (12999 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hcheb := primeCounting_le_cheb (x := (K : ℝ)) (by linarith)
  rw [Nat.floor_natCast] at hcheb
  set u := Nat.primeCounting K
  set L := Real.log (K : ℝ)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by linarith
  have hlog2_lo : (0.693147 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog2_hi : Real.log 2 < (0.693148 : ℝ) := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hlog3_lo : (1.098612 : ℝ) < Real.log 3 := lt_trans (by norm_num) Real.log_three_gt_d9
  have hlog3_hi : Real.log 3 < (1.098613 : ℝ) := lt_trans Real.log_three_lt_d9 (by norm_num)
  have hlog5_lo : (1.609437 : ℝ) < Real.log 5 := lt_trans (by norm_num) Real.log_five_gt_d9
  have hlog5_hi : Real.log 5 < (1.609438 : ℝ) := lt_trans Real.log_five_lt_d9 (by norm_num)
  have hlog43_eq : Real.log (4 / 3 : ℝ) = 2 * Real.log 2 - Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hlog30_eq : Real.log (30 : ℝ) = Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
  have hC5_lo : (1.357129 : ℝ) ≤ Real.log 2 + 0.5 * Real.log 3 + 0.25 * Real.log 5 - Real.log (4 / 3 : ℝ) := by
    rw [hlog43_eq]; linarith
  have hconst_lo : (45.95 : ℝ) ≤ 36 * Real.log (4 / 3 : ℝ) + 39 - Real.log 30 := by
    rw [hlog43_eq, hlog30_eq]; linarith
  have hlog43_lo : (0.287681 : ℝ) ≤ Real.log (4 / 3 : ℝ) := by rw [hlog43_eq]; linarith
  -- 12960 = 2^5 * 3^4 * 5 <= K => L >= 9.469
  have hL_ge : (9.469 : ℝ) ≤ L := by
    have h12960 : (2 : ℝ) ^ (5 : ℕ) * (3 : ℝ) ^ (4 : ℕ) * (5 : ℝ) ≤ (K : ℝ) := by norm_num; linarith
    have hl := Real.log_le_log (by norm_num) h12960
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow] at hl
    norm_num at hl
    linarith only [hl, hlog2_lo, hlog3_lo, hlog5_lo]
  have hL_pos : 0 < L := by linarith
  -- Anchor s = sqrt K >= 114 at 108 = 2^2 * 3^3 => L <= 7.3643 + s / 54
  set s := Real.sqrt (K : ℝ)
  have hs_sq : s ^ 2 = (K : ℝ) := Real.sq_sqrt hK_pos.le
  have hs_ge : (114 : ℝ) ≤ s := by
    rw [show (114 : ℝ) = Real.sqrt (114 ^ 2) by norm_num]
    exact Real.sqrt_le_sqrt (by norm_num; linarith)
  have hs_pos : 0 < s := by linarith
  have hL_ub : L ≤ 7.3643 + s / 54 := by
    have h1 : L = 2 * Real.log s := by
      change Real.log (K : ℝ) = 2 * Real.log s
      rw [← hs_sq, Real.log_pow]; norm_num
    have h2 : Real.log (s / 108) ≤ s / 108 - 1 := Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div hs_pos.ne' (by norm_num)] at h2
    have h108 : Real.log 108 = 2 * Real.log 2 + 3 * Real.log 3 := by
      rw [show (108 : ℝ) = (2 : ℝ) ^ (2 : ℕ) * (3 : ℝ) ^ (3 : ℕ) by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
      norm_num
    rw [h108] at h2
    linarith only [h1, h2, hlog2_hi, hlog3_hi]
  -- First show u + 76 <= K
  have hu_le : u + 76 ≤ K := by
    have hKdivL : (K : ℝ) / L ≤ (K : ℝ) / 9 :=
      div_le_div_of_nonneg_left hK_pos.le (by norm_num) (by linarith)
    have hKdivL2 : (K : ℝ) / L ^ 2 ≤ (K : ℝ) / 81 :=
      div_le_div_of_nonneg_left hK_pos.le (by norm_num) (by nlinarith only [hL_ge])
    have hu_r : (u : ℝ) + 76 ≤ (K : ℝ) := by
      have h1 : (u : ℝ) ≤ 1.079 * ((K : ℝ) / 9 + (4 / 3 : ℝ) * ((K : ℝ) / 81)) + 15 * L + 30 := by
        have : (4 / 3 : ℝ) * (K : ℝ) / L ^ 2 = (4 / 3 : ℝ) * ((K : ℝ) / L ^ 2) := by ring
        rw [this] at hcheb
        linarith only [hcheb, hKdivL, hKdivL2]
      nlinarith only [h1, hs_sq, hs_ge, hL_ub]
    exact_mod_cast hu_r
  have hmain := E.l5_log_ineq hl5 (by omega) hu_le
  -- Multiply hcheb by (L - 0.287681) > 0:
  have hu_mul : (u : ℝ) * (L - Real.log (4 / 3 : ℝ)) ≤
      1.1982 * (K : ℝ) + 15 * L ^ 2 + 25.7 * L - 8.6 := by
    have h1 : (u : ℝ) * (L - Real.log (4 / 3 : ℝ)) ≤ (u : ℝ) * (L - 0.287681) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg u)
    have h2 := mul_le_mul_of_nonneg_right hcheb (show (0 : ℝ) ≤ L - 0.287681 by linarith)
    have hKterm : 1.079 * ((K : ℝ) / L + (4 / 3 : ℝ) * (K : ℝ) / L ^ 2) * (L - 0.287681) ≤ 1.1982 * (K : ℝ) := by
      have hexp : ((K : ℝ) / L + (4 / 3 : ℝ) * (K : ℝ) / L ^ 2) * (L - 0.287681) =
          (K : ℝ) * (1 + (4 / 3 - 0.287681) / L - (4 / 3) * 0.287681 / L ^ 2) := by
        field_simp; ring
      rw [mul_assoc, hexp]
      have hd1 : (4 / 3 - 0.287681 : ℝ) / L ≤ (4 / 3 - 0.287681 : ℝ) / 9.469 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hL_ge
      have hd2 : (0 : ℝ) ≤ (4 / 3 : ℝ) * 0.287681 / L ^ 2 := by positivity
      nlinarith only [hd1, hd2, hK_pos]
    have hLpoly : (15 * L + 30) * (L - 0.287681) ≤ 15 * L ^ 2 + 25.7 * L - 8.6 := by
      nlinarith only [hL_pos]
    linarith only [h1, h2, hKterm, hLpoly]
  have hLHS : 1.357129 * (K : ℝ) + 45.95 ≤
      (K : ℝ) * (Real.log 2 + 0.5 * Real.log 3 + 0.25 * Real.log 5 - Real.log (4 / 3 : ℝ)) +
      36 * Real.log (4 / 3 : ℝ) + 39 - Real.log 30 := by
    nlinarith only [hC5_lo, hconst_lo, hK_pos]
  have hquad : 15 * L ^ 2 + 65.7 * L - 54.5 < 0.1589 * (K : ℝ) := by
    have hL2 : L ^ 2 ≤ (7.3643 + s / 54) ^ 2 := by nlinarith only [hL_pos, hL_ub]
    nlinarith only [hs_sq, hs_ge, hL_ub, hL2]
  have hRHS_re : ((u : ℝ) + 40) * L - (u : ℝ) * Real.log (4 / 3 : ℝ) =
      (u : ℝ) * (L - Real.log (4 / 3 : ℝ)) + 40 * L := by ring
  rw [hRHS_re] at hmain
  linarith only [hmain, hu_mul, hLHS, hquad, hK_pos]

/-!
## Section 4B: `E.l = 3` and `1400 ≤ E.k`
-/

private lemma primesLE_3_eq : Nat.primesLE 3 = ({2, 3} : Finset ℕ) := by
  ext p; simp only [Nat.mem_primesLE, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hle, hp⟩; have := hp.two_le; omega
  · rintro (rfl | rfl) <;> exact ⟨by omega, by norm_num⟩

private lemma ESCounterexample.card_strip3_image_ge (E : ESCounterexample) (hl3 : E.l = 3)
    {S : Finset ℕ} (hS : S ⊆ Icc 1 E.k) :
    S.card ≤ (S.image (E.stripLE 3)).card + 36 := by
  set W := S.image (E.stripLE 3)
  set sig : ℕ → ℕ × ℕ := fun i => ((E.a i).factorization 2, (E.a i).factorization 3)
  set U0 : Finset (ℕ × ℕ) := Finset.Ico 0 3 ×ˢ Finset.Ico 0 3
  set F : ℕ → Finset ℕ := fun w => S.filter (fun i => E.stripLE 3 i = w)
  set U : ℕ → Finset (ℕ × ℕ) := fun w => (F w).image sig
  have ha_eq : ∀ i, E.a i = 2 ^ (E.a i).factorization 2 * 3 ^ (E.a i).factorization 3 * E.stripLE 3 i := by
    intro i
    have h := E.a_eq_smooth_mul_stripLE 3 i
    rw [primesLE_3_eq, Finset.prod_pair (by norm_num : (2 : ℕ) ≠ 3)] at h
    exact h
  have hU_sub : ∀ w ∈ W, U w ⊆ U0 := by
    intro w _ u hu
    rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩
    have hi_icc := Finset.mem_Icc.mp (hS (Finset.mem_filter.mp hi).1)
    have h2 : (E.a i).factorization 2 < 3 := by
      rw [E.a_factorization hi_icc.1 (by norm_num : Nat.Prime 2), hl3]; exact Nat.mod_lt _ (by omega)
    have h3 : (E.a i).factorization 3 < 3 := by
      rw [E.a_factorization hi_icc.1 (by norm_num : Nat.Prime 3), hl3]; exact Nat.mod_lt _ (by omega)
    simp only [U0, sig, Finset.mem_product, Finset.mem_Ico]
    omega
  have hU_card : ∀ w ∈ W, (U w).card = (F w).card := by
    intro w _
    refine Finset.card_image_of_injOn fun i hi j hj hsig => ?_
    rcases Finset.mem_filter.mp hi with ⟨hiS, hiw⟩
    rcases Finset.mem_filter.mp hj with ⟨hjS, hjw⟩
    have heq : E.a i = E.a j := by
      rw [ha_eq i, ha_eq j, hiw, hjw]
      have h1 : (E.a i).factorization 2 = (E.a j).factorization 2 := congrArg Prod.fst hsig
      have h2 : (E.a i).factorization 3 = (E.a j).factorization 3 := congrArg Prod.snd hsig
      rw [h1, h2]
    exact E.a_inj (hS hiS) (hS hjS) heq
  have hdisj : Set.PairwiseDisjoint (W : Set ℕ) (fun w => (U w).powersetCard 2) := by
    intro w1 hw1 w2 hw2 hne
    change Disjoint ((U w1).powersetCard 2) ((U w2).powersetCard 2)
    rw [Finset.disjoint_left]
    intro T hT1 hT2
    rcases Finset.mem_powersetCard.mp hT1 with ⟨hTsub1, hTcard⟩
    rcases Finset.mem_powersetCard.mp hT2 with ⟨hTsub2, _⟩
    rcases Finset.card_eq_two.mp hTcard with ⟨u1, u2, hu12, rfl⟩
    have hu1_1 : u1 ∈ U w1 := hTsub1 (by simp)
    have hu2_1 : u2 ∈ U w1 := hTsub1 (by simp)
    have hu1_2 : u1 ∈ U w2 := hTsub2 (by simp)
    have hu2_2 : u2 ∈ U w2 := hTsub2 (by simp)
    rcases Finset.mem_image.mp hu1_1 with ⟨i1, hi1, hsi1⟩
    rcases Finset.mem_image.mp hu2_1 with ⟨i2, hi2, hsi2⟩
    rcases Finset.mem_image.mp hu1_2 with ⟨j1, hj1, hsj1⟩
    rcases Finset.mem_image.mp hu2_2 with ⟨j2, hj2, hsj2⟩
    rcases Finset.mem_filter.mp hi1 with ⟨hi1S, hi1w⟩
    rcases Finset.mem_filter.mp hi2 with ⟨hi2S, hi2w⟩
    rcases Finset.mem_filter.mp hj1 with ⟨hj1S, hj1w⟩
    rcases Finset.mem_filter.mp hj2 with ⟨hj2S, hj2w⟩
    have hprod_eq : E.a i1 * E.a j2 = E.a i2 * E.a j1 := by
      rw [ha_eq i1, ha_eq j2, ha_eq i2, ha_eq j1, hi1w, hi2w, hj1w, hj2w]
      have h1a : (E.a i1).factorization 2 = (E.a j1).factorization 2 :=
        congrArg Prod.fst (hsi1.trans hsj1.symm)
      have h1b : (E.a i1).factorization 3 = (E.a j1).factorization 3 :=
        congrArg Prod.snd (hsi1.trans hsj1.symm)
      have h2a : (E.a i2).factorization 2 = (E.a j2).factorization 2 :=
        congrArg Prod.fst (hsi2.trans hsj2.symm)
      have h2b : (E.a i2).factorization 3 = (E.a j2).factorization 3 :=
        congrArg Prod.snd (hsi2.trans hsj2.symm)
      rw [h1a, h1b, h2a, h2b]; ring
    have hms := E.a_mul_inj (by omega) (hS hi1S) (hS hj2S) (hS hi2S) (hS hj1S) hprod_eq
    have hmem : i1 ∈ ({i2, j1} : Multiset ℕ) := hms ▸ Multiset.mem_cons_self i1 _
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · exact hu12 (hsi1.symm.trans hsi2)
    · exact hne (hi1w.symm.trans hj1w)
  have hsum_ch : ∑ w ∈ W, ((F w).card).choose 2 ≤ 36 := by
    have h1 : ∑ w ∈ W, ((F w).card).choose 2 = ∑ w ∈ W, ((U w).powersetCard 2).card := by
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [Finset.card_powersetCard, hU_card w hw]
    rw [h1, ← Finset.card_biUnion hdisj]
    have hsub_all : W.biUnion (fun w => (U w).powersetCard 2) ⊆ U0.powersetCard 2 := by
      intro T hT
      rcases Finset.mem_biUnion.mp hT with ⟨w, hw, hTw⟩
      rcases Finset.mem_powersetCard.mp hTw with ⟨hsub, hcard⟩
      exact Finset.mem_powersetCard.mpr ⟨Finset.Subset.trans hsub (hU_sub w hw), hcard⟩
    have hU0_card : (U0.powersetCard 2).card = 36 := by
      rw [Finset.card_powersetCard]
      have : U0.card = 9 := by simp [U0]
      rw [this]; decide
    exact le_trans (Finset.card_le_card hsub_all) hU0_card.le
  have hpart : S.card = ∑ w ∈ W, (F w).card := by
    simpa [F, W] using Finset.card_eq_sum_card_fiberwise (f := E.stripLE 3) (s := S) (t := W)
      (fun i hi => Finset.mem_image_of_mem _ hi)
  have hlin : ∀ w ∈ W, (F w).card ≤ 1 + ((F w).card).choose 2 := by
    intro w _
    generalize (F w).card = m
    rcases m with _ | _ | c
    · omega
    · omega
    · rw [Nat.choose_two_right (c + 2), show c + 2 - 1 = c + 1 by omega]
      have hmul : 2 * (c + 1) ≤ (c + 2) * (c + 1) := Nat.mul_le_mul_right _ (by omega)
      omega
  have htot := Finset.sum_le_sum hlin
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at htot
  omega

private lemma card_coprime6_Icc_mul6 (q : ℕ) :
    ((Icc 1 (6 * q)).filter (fun x => ¬ 2 ∣ x ∧ ¬ 3 ∣ x)).card = 2 * q := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hsplit : Icc 1 (6 * (q + 1)) = Icc 1 (6 * q) ∪ Icc (6 * q + 1) (6 * q + 6) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Icc 1 (6 * q)) (Icc (6 * q + 1) (6 * q + 6)) := by
      rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hsplit, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj), ih]
    have hblk : (Icc (6 * q + 1) (6 * q + 6)).filter (fun x => ¬ 2 ∣ x ∧ ¬ 3 ∣ x) =
        {6 * q + 1, 6 * q + 5} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨h1, h2⟩, hnd2, hnd3⟩; omega
      · rintro (rfl | rfl) <;> exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
    rw [hblk, Finset.card_pair (by omega)]; ring

private lemma card_coprime6_Icc_sub2 {q : ℕ} (hq : 1 ≤ q) :
    ((Icc 1 (6 * q - 2)).filter (fun x => ¬ 2 ∣ x ∧ ¬ 3 ∣ x)).card = 2 * q - 1 := by
  have hsplit : Icc 1 (6 * q) = Icc 1 (6 * q - 2) ∪ {6 * q - 1, 6 * q} := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; omega
  have hdisj : Disjoint (Icc 1 (6 * q - 2)) {6 * q - 1, 6 * q} := by
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton] at h1 h2; omega
  have htot := card_coprime6_Icc_mul6 q
  rw [hsplit, Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)] at htot
  have htail : ({6 * q - 1, 6 * q} : Finset ℕ).filter (fun x => ¬ 2 ∣ x ∧ ¬ 3 ∣ x) = {6 * q - 1} := by
    ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, hnd2, _⟩
      · rfl
      · exact absurd (by omega : 2 ∣ 6 * q) hnd2
    · rintro rfl; exact ⟨Or.inl rfl, by omega, by omega⟩
  rw [htail, Finset.card_singleton] at htot
  omega

private lemma prod_distinct_coprime6_lower {W : Finset ℕ} {N : ℕ} (hN : 1 ≤ N) (hcard : W.card = N)
    (hpos : ∀ w ∈ W, 0 < w) (hcop : ∀ w ∈ W, ¬ 2 ∣ w ∧ ¬ 3 ∣ w) :
    3 ^ (N - 1) * (N - 1).factorial ≤ ∏ w ∈ W, w := by
  let e := W.orderEmbOfFin hcard
  have hprod_eq : ∏ w ∈ W, w = ∏ r : Fin N, e r := by
    have h1 : ∏ w ∈ Finset.univ.image (fun r : Fin N => e r), w = ∏ r : Fin N, e r :=
      Finset.prod_image (fun _ _ _ _ h => e.injective h)
    rw [← h1]; congr 1; ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun hx => ⟨(W.orderIsoOfFin hcard).symm ⟨x, hx⟩, by simp [e, Finset.orderEmbOfFin]⟩,
      fun ⟨r, hr⟩ => hr ▸ Finset.orderEmbOfFin_mem W hcard r⟩
  rw [hprod_eq]
  have hge_odd : ∀ (j : ℕ) (hj : 1 ≤ j) (hlt : 2 * j - 1 < N), 6 * j - 1 ≤ e ⟨2 * j - 1, hlt⟩ := by
    intro j hj hlt
    by_contra hbad; push Not at hbad
    have hsub : (Finset.univ.filter (fun t : Fin N => t.1 ≤ 2 * j - 1)).image (fun t => e t) ⊆
        (Icc 1 (6 * j - 2)).filter (fun x => ¬ 2 ∣ x ∧ ¬ 3 ∣ x) := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
      have htle : t.1 ≤ 2 * j - 1 := (Finset.mem_filter.mp ht).2
      have hmem : e t ∈ W := Finset.orderEmbOfFin_mem W hcard t
      have he_le : e t ≤ e ⟨2 * j - 1, hlt⟩ := e.monotone (Fin.mk_le_mk.mpr htle)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos _ hmem, by omega⟩, hcop _ hmem⟩
    have hc1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ e.injective, card_coprime6_Icc_sub2 hj] at hc1
    have hc2 : (Finset.univ.filter (fun t : Fin N => t.1 ≤ 2 * j - 1)).card = 2 * j := by
      have hbij : (Finset.univ.filter (fun t : Fin N => t.1 ≤ 2 * j - 1)).card = (Finset.range (2 * j)).card := by
        refine Finset.card_bij (fun t _ => t.1) ?_ ?_ ?_
        · intro t ht; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
          exact Finset.mem_range.mpr (by omega)
        · intro a _ b _ h; exact Fin.ext h
        · intro b hb; rw [Finset.mem_range] at hb
          exact ⟨⟨b, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, show b ≤ _ by omega⟩, rfl⟩
      rw [hbij, Finset.card_range]
    omega
  have hge_even : ∀ (j : ℕ) (hlt : 2 * j < N), 6 * j + 1 ≤ e ⟨2 * j, hlt⟩ := by
    intro j hlt
    rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj
    · exact hpos _ (Finset.orderEmbOfFin_mem W hcard ⟨0, hlt⟩)
    · by_contra hbad; push Not at hbad
      have hsub : (Finset.univ.filter (fun t : Fin N => t.1 ≤ 2 * j)).image (fun t => e t) ⊆
          (Icc 1 (6 * j)).filter (fun x => ¬ 2 ∣ x ∧ ¬ 3 ∣ x) := by
        intro x hx; rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
        have htle : t.1 ≤ 2 * j := (Finset.mem_filter.mp ht).2
        have hmem : e t ∈ W := Finset.orderEmbOfFin_mem W hcard t
        have he_le : e t ≤ e ⟨2 * j, hlt⟩ := e.monotone (Fin.mk_le_mk.mpr htle)
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos _ hmem, by omega⟩, hcop _ hmem⟩
      have hc1 := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ e.injective, card_coprime6_Icc_mul6 j] at hc1
      have hc2 : (Finset.univ.filter (fun t : Fin N => t.1 ≤ 2 * j)).card = 2 * j + 1 := by
        have hbij : (Finset.univ.filter (fun t : Fin N => t.1 ≤ 2 * j)).card = (Finset.range (2 * j + 1)).card := by
          refine Finset.card_bij (fun t _ => t.1) ?_ ?_ ?_
          · intro t ht; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
            exact Finset.mem_range.mpr (by omega)
          · intro a _ b _ h; exact Fin.ext h
          · intro b hb; rw [Finset.mem_range] at hb
            exact ⟨⟨b, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, show b ≤ _ by omega⟩, rfl⟩
        rw [hbij, Finset.card_range]
      omega
  have heven : ∀ m : ℕ, 2 * m < N →
      3 ^ (2 * m) * (2 * m).factorial ≤
        ∏ r ∈ Finset.univ.filter (fun r : Fin N => r.1 ≤ 2 * m), e r := by
    intro m
    induction m with
    | zero =>
      intro hlt
      have hset : Finset.univ.filter (fun r : Fin N => r.1 ≤ 0) = {⟨0, hlt⟩} := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]; omega
      rw [hset, Finset.prod_singleton]; simpa using Nat.succ_le_of_lt (hpos _ (Finset.orderEmbOfFin_mem W hcard ⟨0, hlt⟩))
    | succ m ih =>
      intro hlt
      have h1 : 2 * m + 1 < N := by omega
      have h2 : 2 * m + 2 < N := by omega
      have hih := ih (by omega)
      set A := Finset.univ.filter (fun r : Fin N => r.1 ≤ 2 * m)
      have hset : Finset.univ.filter (fun r : Fin N => r.1 ≤ 2 * (m + 1)) =
          insert ⟨2 * m + 2, h2⟩ (insert ⟨2 * m + 1, h1⟩ A) := by
        ext r; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
      have hn1 : (⟨2 * m + 1, h1⟩ : Fin N) ∉ A := by simp [A]
      have hn2 : (⟨2 * m + 2, h2⟩ : Fin N) ∉ insert ⟨2 * m + 1, h1⟩ A := by
        simp [A, Fin.ext_iff]
      rw [hset, Finset.prod_insert hn2, Finset.prod_insert hn1]
      have ha : 6 * (m + 1) - 1 ≤ e ⟨2 * m + 1, h1⟩ := by
        simpa [show 2 * (m + 1) - 1 = 2 * m + 1 by omega] using hge_odd (m + 1) (by omega) (by omega)
      have hb : 6 * (m + 1) + 1 ≤ e ⟨2 * m + 2, h2⟩ := by
        simpa [show 2 * (m + 1) = 2 * m + 2 by omega] using hge_even (m + 1) (by omega)
      have hpair : 9 * (2 * m + 1) * (2 * m + 2) ≤ e ⟨2 * m + 2, h2⟩ * e ⟨2 * m + 1, h1⟩ := by
        have hstep : 9 * (2 * m + 1) * (2 * m + 2) ≤ (6 * (m + 1) + 1) * (6 * (m + 1) - 1) := by
          have : 6 * (m + 1) - 1 = 6 * m + 5 := by omega
          rw [this]; nlinarith
        exact le_trans hstep (Nat.mul_le_mul hb ha)
      have hfac : (2 * (m + 1)).factorial = (2 * m + 2) * ((2 * m + 1) * (2 * m).factorial) := by
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      have hpow : 3 ^ (2 * (m + 1)) = 9 * 3 ^ (2 * m) := by
        rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]; ring
      calc 3 ^ (2 * (m + 1)) * (2 * (m + 1)).factorial
          = (9 * (2 * m + 1) * (2 * m + 2)) * (3 ^ (2 * m) * (2 * m).factorial) := by
              rw [hfac, hpow]; ring
        _ ≤ (e ⟨2 * m + 2, h2⟩ * e ⟨2 * m + 1, h1⟩) * (∏ r ∈ A, e r) := Nat.mul_le_mul hpair hih
        _ = e ⟨2 * m + 2, h2⟩ * (e ⟨2 * m + 1, h1⟩ * ∏ r ∈ A, e r) := by ring
  rcases Nat.even_or_odd' (N - 1) with ⟨m, hm | hm⟩
  · have hall : Finset.univ.filter (fun r : Fin N => r.1 ≤ 2 * m) = Finset.univ := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; have hr := r.2; omega
    rw [hm, ← hall]; exact heven m (by omega)
  · have hlt_m : 2 * m < N := by omega
    have hlt_last : 2 * m + 1 < N := by omega
    have hih := heven m hlt_m
    set A := Finset.univ.filter (fun r : Fin N => r.1 ≤ 2 * m)
    have hall : (Finset.univ : Finset (Fin N)) = insert ⟨2 * m + 1, hlt_last⟩ A := by
      ext r; simp only [A, Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, Fin.ext_iff, true_iff]; have hr := r.2; omega
    have hn : (⟨2 * m + 1, hlt_last⟩ : Fin N) ∉ A := by simp [A]
    rw [hm, hall, Finset.prod_insert hn]
    have hlast : 3 * (2 * m + 1) ≤ e ⟨2 * m + 1, hlt_last⟩ := by
      have ha : 6 * (m + 1) - 1 ≤ e ⟨2 * m + 1, hlt_last⟩ := by
        simpa [show 2 * (m + 1) - 1 = 2 * m + 1 by omega] using hge_odd (m + 1) (by omega) (by omega)
      omega
    rw [Nat.factorial_succ, pow_succ]
    calc 3 ^ (2 * m) * 3 * ((2 * m + 1) * (2 * m).factorial)
        = (3 * (2 * m + 1)) * (3 ^ (2 * m) * (2 * m).factorial) := by ring
      _ ≤ e ⟨2 * m + 1, hlt_last⟩ * ∏ r ∈ A, e r := Nat.mul_le_mul hlast hih

private lemma ESCounterexample.l3_log_ineq (E : ESCounterexample) (hl3 : E.l = 3)
    (hk : 1400 ≤ E.k) (hu : Nat.primeCounting (E.k - 1) + 35 ≤ E.k - 1) :
    ((E.k - 1 : ℕ) : ℝ) * (Real.log 2 + 1.5 * Real.log 3) ≤
      (Nat.primeCounting (E.k - 1) : ℝ) * (Real.log ((E.k - 1 : ℕ) : ℝ) + Real.log 3) +
      37 * Real.log ((E.k - 1 : ℕ) : ℝ) + 35 * Real.log 3 + Real.log 2 := by
  set K := E.k - 1
  set u := Nat.primeCounting K
  have hK1 : 1 ≤ K := by omega
  obtain ⟨S, hS_sub, hS_card, hdvd⟩ := E.lemma_2_strip 3 (by omega)
  have hpi3 : Nat.primeCounting 3 = 2 := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    have : (Finset.range 4).filter Nat.Prime = {2, 3} := by
      ext p; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hlt, hp⟩; have := hp.two_le; omega
      · rintro (rfl | rfl) <;> exact ⟨by omega, by norm_num⟩
    rw [this]; decide
  rw [hpi3] at hS_card
  set W := S.image (E.stripLE 3)
  have hW_card_ge : E.k + 2 ≤ W.card + u + 36 := by
    have hdup : S.card ≤ W.card + 36 := E.card_strip3_image_ge hl3 hS_sub
    change E.k + 2 ≤ S.card + u at hS_card
    omega
  set M0 := K - 34 - u
  have hM0_pos : 1 ≤ M0 := by omega
  have hM0_le : M0 ≤ W.card - 1 := by omega
  have hM0_leK : M0 ≤ K := by omega
  have hW_pos : ∀ w ∈ W, 0 < w := by
    intro w hw; rcases Finset.mem_image.mp hw with ⟨i, _, rfl⟩; exact E.stripLE_pos 3 i
  have hW_cop : ∀ w ∈ W, ¬ 2 ∣ w ∧ ¬ 3 ∣ w := by
    intro w hw; rcases Finset.mem_image.mp hw with ⟨i, _, rfl⟩
    exact ⟨E.stripLE_not_dvd_le 3 i 2 (by norm_num) (by omega),
      E.stripLE_not_dvd_le 3 i 3 (by norm_num) (by omega)⟩
  have hprod_W_le : ∏ w ∈ W, w ≤ ∏ i ∈ S, E.stripLE 3 i := by
    have hex : ∀ w ∈ W, ∃ i ∈ S, E.stripLE 3 i = w := fun w hw => Finset.mem_image.mp hw
    choose rep hrep_mem hrep_eq using hex
    have hsub_rep : W.attach.image (fun w => rep w.1 w.2) ⊆ S := by
      intro i hi; rcases Finset.mem_image.mp hi with ⟨w, _, rfl⟩; exact hrep_mem w.1 w.2
    have hinj_rep : Set.InjOn (fun w : {x // x ∈ W} => rep w.1 w.2) (W.attach : Set {x // x ∈ W}) := by
      intro w1 _ w2 _ heq
      apply Subtype.ext
      dsimp only at heq
      rw [← hrep_eq w1.1 w1.2, ← hrep_eq w2.1 w2.2, heq]
    have hpeq : ∏ w ∈ W, w = ∏ i ∈ W.attach.image (fun w => rep w.1 w.2), E.stripLE 3 i := by
      rw [Finset.prod_image hinj_rep]
      conv_lhs => rw [← Finset.prod_attach W (fun w => w)]
      refine Finset.prod_congr rfl fun w _ => (hrep_eq w.1 w.2).symm
    rw [hpeq]
    exact Finset.prod_le_prod_of_subset_of_one_le hsub_rep (fun i _ _ => E.stripLE_pos 3 i)
  have hW_lb : 3 ^ M0 * M0.factorial ≤ ∏ w ∈ W, w := by
    have h1 := prod_distinct_coprime6_lower (W := W) (N := W.card) (by omega) rfl hW_pos hW_cop
    exact le_trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hM0_le)
      (Nat.factorial_le hM0_le)) h1
  rw [primesLE_3_eq, Finset.prod_pair (by norm_num : (2 : ℕ) ≠ 3)] at hdvd
  have hle_fac : 2 ^ (K.factorial.factorization 2) * 3 ^ (K.factorial.factorization 3) *
      (3 ^ M0 * M0.factorial) ≤ K.factorial := by
    have h1 := Nat.le_of_dvd (Nat.factorial_pos K) hdvd
    exact le_trans (Nat.mul_le_mul_left _ (le_trans hW_lb hprod_W_le)) h1
  have hle_r : ((2 : ℝ) ^ (K.factorial.factorization 2)) * ((3 : ℝ) ^ (K.factorial.factorization 3)) *
      ((3 : ℝ) ^ M0 * (M0.factorial : ℝ)) ≤ (K.factorial : ℝ) := by
    exact_mod_cast hle_fac
  have hlog := Real.log_le_log (by positivity) hle_r
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  have hleg2 := legendre_log_lower (m := K) (p := 2) (by norm_num) hK1
  have hleg3 := legendre_log_lower (m := K) (p := 3) (by norm_num) hK1
  have hsub := log_factorial_sub_le hM0_pos hM0_leK
  have hKM0 : ((K - M0 : ℕ) : ℝ) = (u : ℝ) + 34 := by
    have : K - M0 = u + 34 := by omega
    rw [this]; push_cast; ring
  have hM0_r : (M0 : ℝ) = (K : ℝ) - 34 - (u : ℝ) := by
    have h1 : M0 + (u + 34) = K := by omega
    have h2 : (M0 : ℝ) + ((u : ℝ) + 34) = (K : ℝ) := by exact_mod_cast h1
    linarith
  rw [hKM0] at hsub
  rw [show ((2 : ℕ) : ℝ) = 2 by norm_num, show (2 : ℝ) - 1 = 1 by norm_num, div_one] at hleg2
  rw [show ((3 : ℕ) : ℝ) = 3 by norm_num, show (3 : ℝ) - 1 = 2 by norm_num] at hleg3
  rw [hM0_r] at hlog
  linarith

private lemma ESCounterexample.no_l3_ge_3001 (E : ESCounterexample) (hl3 : E.l = 3)
    (hk : 3001 ≤ E.k) : False := by
  set K := E.k - 1
  have hK : 3000 ≤ K := by omega
  have hK_r : (3000 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hcheb := primeCounting_le_cheb (x := (K : ℝ)) hK_r
  rw [Nat.floor_natCast] at hcheb
  set u := Nat.primeCounting K
  set L := Real.log (K : ℝ)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by linarith
  have hlog2_lo : (0.693147 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog2_hi : Real.log 2 < (0.693148 : ℝ) := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hlog3_lo : (1.098612 : ℝ) < Real.log 3 := lt_trans (by norm_num) Real.log_three_gt_d9
  have hlog3_hi : Real.log 3 < (1.098613 : ℝ) := lt_trans Real.log_three_lt_d9 (by norm_num)
  have hL_ge8 : (8 : ℝ) ≤ L := by
    have h3000 : (2 : ℝ) ^ (3 : ℕ) * (3 : ℝ) * (5 : ℝ) ^ (3 : ℕ) ≤ (K : ℝ) := by norm_num; linarith
    have hl := Real.log_le_log (by norm_num) h3000
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow] at hl
    have hlog5_lo : (1.609437 : ℝ) < Real.log 5 := lt_trans (by norm_num) Real.log_five_gt_d9
    norm_num at hl
    linarith
  have hL_pos : 0 < L := by linarith
  set s := Real.sqrt (K : ℝ)
  have hs_sq : s ^ 2 = (K : ℝ) := Real.sq_sqrt hK_pos.le
  have hs_ge : (54 : ℝ) ≤ s := by
    rw [show (54 : ℝ) = Real.sqrt (54 ^ 2) by norm_num]
    exact Real.sqrt_le_sqrt (by norm_num; linarith)
  have hs_pos : 0 < s := by linarith
  have hL_ub : L ≤ 4.932 + s / 16 := by
    have h1 : L = 2 * Real.log s := by
      change Real.log (K : ℝ) = 2 * Real.log s
      rw [← hs_sq, Real.log_pow]; norm_num
    have h2 : Real.log (s / 32) ≤ s / 32 - 1 := Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div hs_pos.ne' (by norm_num)] at h2
    have h32 : Real.log 32 = 5 * Real.log 2 := by
      rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num, Real.log_pow]; norm_num
    rw [h32] at h2
    linarith
  have hu_le : u + 35 ≤ K := by
    have hKdivL : (K : ℝ) / L ≤ (K : ℝ) / 8 :=
      div_le_div_of_nonneg_left hK_pos.le (by norm_num) hL_ge8
    have hKdivL2 : (K : ℝ) / L ^ 2 ≤ (K : ℝ) / 64 :=
      div_le_div_of_nonneg_left hK_pos.le (by norm_num) (by nlinarith)
    have hu_r : (u : ℝ) + 35 ≤ (K : ℝ) := by
      have h1 : (u : ℝ) ≤ 1.079 * ((K : ℝ) / 8 + (4 / 3 : ℝ) * ((K : ℝ) / 64)) + 15 * L + 30 := by
        have : (4 / 3 : ℝ) * (K : ℝ) / L ^ 2 = (4 / 3 : ℝ) * ((K : ℝ) / L ^ 2) := by ring
        rw [this] at hcheb
        linarith only [hcheb, hKdivL, hKdivL2]
      nlinarith only [h1, hs_sq, hs_ge, hL_ub]
    exact_mod_cast hu_r
  have hineq := E.l3_log_ineq hl3 (by omega) hu_le
  have hu_mul : (u : ℝ) * (L + Real.log 3) ≤ 1.44 * (K : ℝ) + 15 * L ^ 2 + 46.5 * L + 33 := by
    have h1 : (u : ℝ) * (L + Real.log 3) ≤ (u : ℝ) * (L + 1.099) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg u)
    have h2 := mul_le_mul_of_nonneg_right hcheb (show (0 : ℝ) ≤ L + 1.099 by linarith)
    have hKterm : 1.079 * ((K : ℝ) / L + (4 / 3 : ℝ) * (K : ℝ) / L ^ 2) * (L + 1.099) ≤ 1.44 * (K : ℝ) := by
      have hexp : ((K : ℝ) / L + (4 / 3 : ℝ) * (K : ℝ) / L ^ 2) * (L + 1.099) =
          (K : ℝ) * (1 + (4 / 3 + 1.099) / L + (4 / 3) * 1.099 / L ^ 2) := by
        field_simp; ring
      rw [mul_assoc, hexp]
      have hd1 : (4 / 3 + 1.099 : ℝ) / L ≤ (4 / 3 + 1.099 : ℝ) / 8 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hL_ge8
      have hd2 : ((4 / 3 : ℝ) * 1.099) / L ^ 2 ≤ ((4 / 3 : ℝ) * 1.099) / 64 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith only [hL_ge8])
      nlinarith only [hd1, hd2, hK_pos]
    have hLpoly : (15 * L + 30) * (L + 1.099) ≤ 15 * L ^ 2 + 46.5 * L + 33 := by
      nlinarith only [hL_pos]
    linarith only [h1, h2, hKterm, hLpoly]
  have hLHS : 2.341 * (K : ℝ) ≤ (K : ℝ) * (Real.log 2 + 1.5 * Real.log 3) := by
    nlinarith only [hK_pos, hlog2_lo, hlog3_lo]
  have hquad : 15 * L ^ 2 + 83.5 * L + 73 < 0.901 * (K : ℝ) := by
    have hL2 : L ^ 2 ≤ (4.932 + s / 16) ^ 2 := by nlinarith only [hL_pos, hL_ub]
    nlinarith only [hs_sq, hs_ge, hL_ub, hL2]
  have hconst : 35 * Real.log 3 + Real.log 2 ≤ 40 := by linarith only [hlog2_hi, hlog3_hi]
  linarith only [hineq, hu_mul, hLHS, hquad, hconst]

private lemma ESCounterexample.no_l3_1400_3000 (E : ESCounterexample) (hl3 : E.l = 3)
    (hk1 : 1400 ≤ E.k) (hk2 : E.k ≤ 3000)
    (h5u : 5 * Nat.primeCounting (E.k - 1) ≤ E.k) : False := by
  set K := E.k - 1
  set u := Nat.primeCounting K
  have hK1 : 1399 ≤ K := by omega
  have hK2 : K ≤ 2999 := by omega
  have hu_le : u + 35 ≤ K := by omega
  have hineq := E.l3_log_ineq hl3 hk1 hu_le
  have hlog2_lo : (0.693147 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog2_hi : Real.log 2 < (0.693148 : ℝ) := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hlog3_lo : (1.098612 : ℝ) < Real.log 3 := lt_trans (by norm_num) Real.log_three_gt_d9
  have hlog3_hi : Real.log 3 < (1.098613 : ℝ) := lt_trans Real.log_three_lt_d9 (by norm_num)
  have hK_lo : (1399 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
  have hK_hi : (K : ℝ) ≤ 2999 := by exact_mod_cast hK2
  have hL_ub : Real.log (K : ℝ) ≤ 8.01 := by
    have h3000 : (K : ℝ) ≤ (2 : ℝ) ^ (3 : ℕ) * (3 : ℝ) * (5 : ℝ) ^ (3 : ℕ) := by norm_num; linarith
    have hl' := Real.log_le_log (by linarith) h3000
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow] at hl'
    have hlog5_hi : Real.log 5 < (1.609438 : ℝ) := lt_trans Real.log_five_lt_d9 (by norm_num)
    norm_num at hl'
    linarith
  have hu_r : (u : ℝ) ≤ ((K : ℝ) + 1) / 5 := by
    have h1 : 5 * (u : ℝ) ≤ (K : ℝ) + 1 := by
      have : 5 * u ≤ K + 1 := by omega
      exact_mod_cast this
    linarith
  have hL_nn : 0 ≤ Real.log (K : ℝ) + Real.log 3 := by
    have : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg (by linarith)
    linarith
  have hu_mul : (u : ℝ) * (Real.log (K : ℝ) + Real.log 3) ≤ (((K : ℝ) + 1) / 5) * (8.01 + 1.099) := by
    calc (u : ℝ) * (Real.log (K : ℝ) + Real.log 3)
        ≤ (((K : ℝ) + 1) / 5) * (Real.log (K : ℝ) + Real.log 3) := mul_le_mul_of_nonneg_right hu_r hL_nn
      _ ≤ (((K : ℝ) + 1) / 5) * (8.01 + 1.099) := by nlinarith only [hK_lo, hL_ub, hlog3_hi]
  have hLHS : 2.341 * (K : ℝ) ≤ (K : ℝ) * (Real.log 2 + 1.5 * Real.log 3) := by
    nlinarith only [hK_lo, hlog2_lo, hlog3_lo]
  linarith only [hineq, hu_mul, hLHS, hK_lo, hL_ub, hlog2_hi, hlog3_hi]

/-!
## Section 4D: Elimination of All Odd Primes `3 ≤ E.l` and Complete `ESCounterexample.elim`
-/

private theorem ESCounterexample.no_l_ge_3 (E : ESCounterexample) (hl3 : 3 ≤ E.l) : False := by
  by_cases hk1400 : E.k < 1400
  · exact E.no_l_ge_3_lt_1400 hl3 hk1400
  · push Not at hk1400
    by_cases hl_eq3 : E.l = 3
    · by_cases hk3000 : E.k ≤ 3000
      · exact E.no_l3_1400_3000 hl_eq3 hk1400 hk3000 (primeCounting_mul5_le_1400_3000 hk1400 hk3000)
      · exact E.no_l3_ge_3001 hl_eq3 (by omega)
    · have hl5 : 5 ≤ E.l := by
        have hp := E.hl
        have hne4 : E.l ≠ 4 := fun h => by rw [h] at hp; norm_num at hp
        omega
      by_cases hk12999 : E.k ≤ 12999
      · exact E.no_l5_1400_12999 hl5 hk1400 hk12999
      · exact E.no_l5_ge_13000 hl5 (by omega)

private theorem ESCounterexample.elim (E : ESCounterexample) : False := by
  by_cases hl2 : E.l = 2
  · exact E.no_l_eq_2 hl2
  · have hl3 : 3 ≤ E.l := by have := E.hl.two_le; omega
    exact E.no_l_ge_3 hl3

/-!
## Section 5: Public Theorems (`erdos_930.variants.consecutive_strong` and `consecutive_integers`)
-/

private lemma pow_succ_ge_add_two {a l : ℕ} (ha : 1 ≤ a) (hl : 2 ≤ l) :
    a ^ l + 2 ≤ (a + 1) ^ l := by
  induction l, hl using Nat.le_induction with
  | base => nlinarith
  | succ l hl ih =>
    rw [pow_succ, pow_succ]
    have h1 : (a ^ l + 2) * (a + 1) ≤ (a + 1) ^ l * (a + 1) := Nat.mul_le_mul_right _ ih
    have h2 : (a ^ l + 2) * (a + 1) = a ^ l * a + a ^ l + 2 * a + 2 := by ring
    omega

private lemma eq_pow_of_dvd_factorization {x l : ℕ} (hx : x ≠ 0)
    (hdvd : ∀ p, p.Prime → l ∣ x.factorization p) :
    ∃ a : ℕ, a ^ l = x := by
  refine ⟨x.factorization.prod (fun p e => p ^ (e / l)), ?_⟩
  set a := x.factorization.prod (fun p e => p ^ (e / l))
  have ha_pos : 0 < a := by
    unfold a; rw [Finsupp.prod]
    refine Finset.prod_pos fun p hp => ?_
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    exact Nat.pow_pos hp.1.pos
  apply Nat.eq_of_factorization_eq (Nat.pow_pos ha_pos).ne' hx
  intro p
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  by_cases hp : p.Prime
  · have ha_fac : a.factorization p = x.factorization p / l := by
      unfold a
      rw [Finsupp.prod, Nat.factorization_prod (fun q hq => by
        rw [Nat.support_factorization, Nat.mem_primeFactors] at hq
        exact (Nat.pow_pos hq.1.pos).ne'), Finsupp.finsetSum_apply]
      by_cases hmem : p ∈ x.factorization.support
      · rw [Finset.sum_eq_single p]
        · rw [hp.factorization_pow, Finsupp.single_eq_same]
        · intro q hq hqp
          rw [Nat.support_factorization, Nat.mem_primeFactors] at hq
          rw [hq.1.factorization_pow, Finsupp.single_eq_of_ne hqp.symm]
        · intro h; exact absurd hmem h
      · have h0 : x.factorization p = 0 := Finsupp.notMem_support_iff.mp hmem
        rw [h0, Nat.zero_div]
        refine Finset.sum_eq_zero fun q hq => ?_
        have hqp : q ≠ p := fun h => hmem (h ▸ hq)
        rw [Nat.support_factorization, Nat.mem_primeFactors] at hq
        rw [hq.1.factorization_pow, Finsupp.single_eq_of_ne hqp.symm]
    rw [ha_fac]
    exact Nat.mul_div_cancel' (hdvd p hp)
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.factorization_eq_zero_of_not_prime _ hp, mul_zero]

/--
Let $k$, $l$, $n$ be integers such that $k \ge 3$, $l \ge 2$ and $n + k \ge p^{(k)}$,
where $p^{(k)}$ is the least prime satisfying $p^{(k)} \ge k$.
Then there is a prime $p \ge k$ for which $l$ does not divide
the multiplicity of the prime factor $p$ in $(n + 1) \ldots (n + k)$.

Theorem 2 from [ErSe75].

[ErSe75] Erdős, P. and Selfridge, J. L., The product of consecutive integers is never a power. Illinois J. Math. (1975), 292-301.
-/
theorem erdos_930.variants.consecutive_strong :
    ∀ k l n, 3 ≤ k → 2 ≤ l → nextPrime k ≤ n + k →
      ∃ p, k ≤ p ∧ p.Prime ∧
        ¬ (l ∣ Nat.factorization (∏ m ∈ Icc (n + 1) (n + k), m) p) := by
  intro k l n hk hl hnp
  by_contra h
  push Not at h
  obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd (show l ≠ 1 by omega)
  exact (ESCounterexample.mk k q n hk hq hnp fun p hkp hp => dvd_trans hqdvd (h p hkp hp)).elim

/--
Erdos and Selfridge [ErSe75] proved that the product of
consecutive integers is never a power (establishing the case $r=1$).

Theorem 1 from [ErSe75].

It is implied from `erdos_930.variants.consecutive_strong`.

[ErSe75] Erdős, P. and Selfridge, J. L., The product of consecutive integers is never a power. Illinois J. Math. (1975), 292-301.
-/
theorem erdos_930.variants.consecutive_integers :
    ∀ n k, 0 ≤ n → 2 ≤ k →
      ¬ IsPower (∏ m ∈ Icc (n + 1) (n + k), m) := by
  intro n k _ hk hpow
  rcases hpow with ⟨m, l, hl1, hm⟩
  have hprod_pos : 0 < ∏ x ∈ Icc (n + 1) (n + k), x :=
    Finset.prod_pos fun x hx => by have := (Finset.mem_Icc.mp hx).1; omega
  have hfac_dvd : ∀ p, l ∣ (∏ x ∈ Icc (n + 1) (n + k), x).factorization p := by
    intro p
    rw [← hm, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    exact dvd_mul_right l _
  by_cases hk2 : k = 2
  · subst hk2
    have hprod2 : ∏ x ∈ Icc (n + 1) (n + 2), x = (n + 1) * (n + 2) := by
      have hset : Icc (n + 1) (n + 2) = {n + 1, n + 2} := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
      rw [hset, Finset.prod_pair (by omega)]
    rw [hprod2] at hfac_dvd
    have hcop : Nat.Coprime (n + 1) (n + 2) := by
      rw [show n + 2 = (n + 1) + 1 by omega]
      exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
    have hfac_add : ∀ p, ((n + 1) * (n + 2)).factorization p =
        (n + 1).factorization p + (n + 2).factorization p := fun p => by
      rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply]
    have hdvd1 : ∀ p, p.Prime → l ∣ (n + 1).factorization p := by
      intro p hp
      by_cases h2 : p ∣ n + 2
      · have hnot1 : ¬ p ∣ n + 1 := fun h1 =>
          hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd h1 h2)
        rw [Nat.factorization_eq_zero_of_not_dvd hnot1]; exact dvd_zero l
      · have h0 : (n + 2).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd h2
        have hd := hfac_dvd p; rw [hfac_add p, h0, add_zero] at hd; exact hd
    have hdvd2 : ∀ p, p.Prime → l ∣ (n + 2).factorization p := by
      intro p hp
      by_cases h1 : p ∣ n + 1
      · have hnot2 : ¬ p ∣ n + 2 := fun h2 =>
          hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd h1 h2)
        rw [Nat.factorization_eq_zero_of_not_dvd hnot2]; exact dvd_zero l
      · have h0 : (n + 1).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd h1
        have hd := hfac_dvd p; rw [hfac_add p, h0, zero_add] at hd; exact hd
    obtain ⟨a, ha⟩ := eq_pow_of_dvd_factorization (by omega) hdvd1
    obtain ⟨b, hb⟩ := eq_pow_of_dvd_factorization (by omega) hdvd2
    have ha1 : 1 ≤ a := by
      by_contra h0; have : a = 0 := by omega
      subst this; rw [zero_pow (by omega)] at ha; omega
    have hab : a < b := by
      by_contra hle; push Not at hle
      have : b ^ l ≤ a ^ l := Nat.pow_le_pow_left hle l
      omega
    have hgap := pow_succ_ge_add_two ha1 (by omega : 2 ≤ l)
    have hble : (a + 1) ^ l ≤ b ^ l := Nat.pow_le_pow_left (by omega) l
    omega
  · have hk3 : 3 ≤ k := by omega
    by_cases hnp : nextPrime k ≤ n + k
    · obtain ⟨p, hkp, hp, hnot⟩ := erdos_930.variants.consecutive_strong k l n hk3 (by omega) hnp
      exact hnot (hfac_dvd p)
    · push Not at hnp
      -- Bertrand on k - 1 gives nextPrime k ≤ 2 * (k - 1) < 2 * k, hence n < k, hence n ≤ (n + k) / 2
      obtain ⟨q, hq_pr, hq_gt, hq_le⟩ := Nat.exists_prime_lt_and_le_two_mul (k - 1) (by omega)
      have hnp_le : nextPrime k ≤ q := Nat.find_min' (Nat.exists_infinite_primes k) ⟨by omega, hq_pr⟩
      have hn_lt_k : n < k := by omega
      have hmid_ne : (n + k) / 2 ≠ 0 := by omega
      obtain ⟨p, hp_pr, hp_gt, hp_le⟩ := Nat.exists_prime_lt_and_le_two_mul ((n + k) / 2) hmid_ne
      have hp_mem : p ∈ Icc (n + 1) (n + k) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hfac_one : (∏ x ∈ Icc (n + 1) (n + k), x).factorization p = 1 := by
        rw [Nat.factorization_prod (fun x hx => by have := (Finset.mem_Icc.mp hx).1; omega),
          Finsupp.finsetSum_apply, Finset.sum_eq_single p]
        · exact hp_pr.factorization_self
        · intro x hx hxp
          have hx' := Finset.mem_Icc.mp hx
          have hnd : ¬ p ∣ x := by
            intro hdvd
            rcases hdvd with ⟨c, rfl⟩
            have hc1 : 1 ≤ c := by
              by_contra h0; have : c = 0 := by omega
              subst this; omega
            have hc2 : c < 2 := by
              by_contra hge; push Not at hge
              have : 2 * p ≤ p * c := by nlinarith
              omega
            have : c = 1 := by omega
            subst this; exact hxp (mul_one p)
          exact Nat.factorization_eq_zero_of_not_dvd hnd
        · intro hnot; exact absurd hp_mem hnot
      have hd1 := hfac_dvd p
      rw [hfac_one] at hd1
      have := Nat.le_of_dvd (by norm_num) hd1
      omega

end Erdos930
