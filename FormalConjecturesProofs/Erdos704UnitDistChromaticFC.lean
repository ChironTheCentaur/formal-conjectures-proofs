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

@[expose] public section

open Filter
open scoped Topology

namespace Erdos704

/--
The unit distance graph $G_n$ on $\mathbb{R}^n$: two points are adjacent if and only if the
distance between them is $1$.
-/
def unitDistanceGraph (n : ℕ) : SimpleGraph (EuclideanSpace ℝ (Fin n)) where
  Adj x y := dist x y = 1
  symm := ⟨fun x y h => (dist_comm x y).symm.trans h⟩
  loopless := ⟨fun x h => one_ne_zero (h.symm.trans (dist_self x))⟩

/-! ### Section 1: Elementary Stirling Bounds and Chebyshev's Short-Interval Prime Theorem -/

private lemma log_factorial_ge (m : ℕ) :
    (m : ℝ) * Real.log m - m ≤ Real.log (m.factorial : ℝ) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · have h := Stirling.le_log_factorial_stirling hm
    have hlogm : 0 ≤ Real.log (m : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm)
    have h2pi : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    have hlog2pi : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg h2pi
    linarith

private lemma log_factorial_le (m : ℕ) :
    Real.log (m.factorial : ℝ) ≤ (m : ℝ) * Real.log m - m + Real.log m / 2 + 1 := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    have hanti : Stirling.stirlingSeq (k + 1) ≤ Stirling.stirlingSeq 1 :=
      Stirling.stirlingSeq'_antitone (Nat.zero_le k)
    rw [Stirling.stirlingSeq_one, Stirling.stirlingSeq] at hanti
    have hpos :
        (0 : ℝ) < Real.sqrt (2 * ((k + 1 : ℕ) : ℝ)) *
          (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1) := by
      positivity
    have hfac : ((k + 1).factorial : ℝ) ≤
        Real.exp 1 * Real.sqrt ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1) := by
      have h1 := (div_le_iff₀ hpos).mp hanti
      have hsqrt : Real.sqrt (2 * ((k + 1 : ℕ) : ℝ)) = Real.sqrt 2 * Real.sqrt ((k + 1 : ℕ) : ℝ) :=
        Real.sqrt_mul (by norm_num) _
      rw [hsqrt] at h1
      have hsqrt2 : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
      calc
        ((k + 1).factorial : ℝ) ≤ (Real.exp 1 / Real.sqrt 2) *
            (Real.sqrt 2 * Real.sqrt ((k + 1 : ℕ) : ℝ) *
              (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1)) := h1
        _ = Real.exp 1 * Real.sqrt ((k + 1 : ℕ) : ℝ) *
            (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1) := by
          field_simp [hsqrt2]
    have hlog := Real.log_le_log (by positivity) hfac
    have hrhs : Real.log (Real.exp 1 * Real.sqrt ((k + 1 : ℕ) : ℝ) *
          (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1)) =
        ((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) +
          Real.log ((k + 1 : ℕ) : ℝ) / 2 + 1 := by
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_exp, Real.log_sqrt (by positivity), Real.log_pow,
        Real.log_div (by positivity) (by positivity), Real.log_exp]
      ring
    linarith

private lemma log_factorial_floor_ge {y : ℝ} (hy : 1 ≤ y) :
    y * Real.log y - y - Real.log y ≤ Real.log (⌊y⌋₊.factorial : ℝ) := by
  set m : ℕ := ⌊y⌋₊
  have hm_ge1 : (1 : ℝ) ≤ m := by
    exact_mod_cast (Nat.one_le_floor_iff y).mpr hy
  have hm_pos : (0 : ℝ) < m := by linarith
  have hy_pos : (0 : ℝ) < y := by linarith
  have hm_le : (m : ℝ) ≤ y := Nat.floor_le hy_pos.le
  have hsub_le : y - (m : ℝ) ≤ 1 := by
    have hlt := Nat.lt_floor_add_one y
    linarith
  have hlog : Real.log (y / m) ≤ y / m - 1 := Real.log_le_sub_one_of_pos (div_pos hy_pos hm_pos)
  rw [Real.log_div hy_pos.ne' hm_pos.ne'] at hlog
  have hmul : (m : ℝ) * (Real.log y - Real.log m) ≤ y - m := by
    have := mul_le_mul_of_nonneg_left hlog hm_pos.le
    have hne : (m : ℝ) ≠ 0 := hm_pos.ne'
    have hsimp : (m : ℝ) * (y / m - 1) = y - m := by field_simp [hne]
    linarith
  have hlogy_nonneg : 0 ≤ Real.log y := Real.log_nonneg hy
  have h1 : (y - m) * Real.log y ≤ Real.log y := by nlinarith only [hsub_le, hlogy_nonneg]
  have h2 : y * Real.log y - y - Real.log y ≤ (m : ℝ) * Real.log m - m := by
    linarith only [hmul, h1]
  exact h2.trans (log_factorial_ge m)

private lemma log_factorial_floor_le {y : ℝ} (hy : 1 ≤ y) :
    Real.log (⌊y⌋₊.factorial : ℝ) ≤ y * Real.log y - y + Real.log y / 2 + 1 := by
  set m : ℕ := ⌊y⌋₊
  have hm_ge1 : (1 : ℝ) ≤ m := by
    exact_mod_cast (Nat.one_le_floor_iff y).mpr hy
  have hm_pos : (0 : ℝ) < m := by linarith
  have hy_pos : (0 : ℝ) < y := by linarith
  have hm_le : (m : ℝ) ≤ y := Nat.floor_le hy_pos.le
  have hlog : Real.log ((m : ℝ) / y) ≤ (m : ℝ) / y - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hm_pos hy_pos)
  rw [Real.log_div hm_pos.ne' hy_pos.ne'] at hlog
  have hmul : y * (Real.log m - Real.log y) ≤ (m : ℝ) - y := by
    have := mul_le_mul_of_nonneg_left hlog hy_pos.le
    have hne : y ≠ 0 := hy_pos.ne'
    have hsimp : y * ((m : ℝ) / y - 1) = (m : ℝ) - y := by field_simp [hne]
    linarith
  have hlogm_nonneg : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm_ge1
  have hlogm_le : Real.log (m : ℝ) ≤ Real.log y := Real.log_le_log hm_pos hm_le
  have h1 : (m : ℝ) * Real.log m ≤ y * Real.log m := by nlinarith only [hm_le, hlogm_nonneg]
  have h2 : (m : ℝ) * Real.log m - m + Real.log m / 2 + 1 ≤
      y * Real.log y - y + Real.log y / 2 + 1 := by
    linarith only [hmul, h1, hlogm_le]
  exact (log_factorial_le m).trans h2

private lemma log_factorial_nat_eq_sum_psi (N : ℕ) :
    Real.log (N.factorial : ℝ) = ∑ k ∈ Finset.Icc 1 N, Chebyshev.psi ((N : ℝ) / k) := by
  have hfac : Real.log (N.factorial : ℝ) = ∑ n ∈ Finset.Icc 1 N, Real.log (n : ℝ) := by
    rw [← Real.log_prod (fun n hn => by
      have h1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      positivity)]
    congr 1
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Nat.factorial_succ, Nat.cast_mul, Finset.prod_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le N))]
      rw [mul_comm, ih]
  rw [hfac]
  have hvm : ∑ n ∈ Finset.Icc 1 N, Real.log (n : ℝ) =
      ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, ArithmeticFunction.vonMangoldt d := by
    refine Finset.sum_congr rfl fun n _ => ?_
    exact ArithmeticFunction.vonMangoldt_sum.symm
  rw [hvm]
  have hpsi : ∀ k ∈ Finset.Icc 1 N,
      Chebyshev.psi ((N : ℝ) / k) = ∑ d ∈ Finset.Icc 1 (N / k), ArithmeticFunction.vonMangoldt d := by
    intro k _
    rw [Chebyshev.psi, Nat.floor_div_natCast, Nat.floor_natCast]
    rfl
  rw [Finset.sum_congr rfl hpsi]
  simp_rw [Finset.sum_sigma']
  refine Finset.sum_nbij (fun p => ⟨p.1 / p.2, p.2⟩) ?_ ?_ ?_ ?_
  · intro ⟨n, d⟩ h
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at h ⊢
    rcases h with ⟨⟨hn1, hnN⟩, ⟨hdn, hn0⟩⟩
    have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdn (by omega)
    have hq1 : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdn) (by omega)
    have hqN : n / d ≤ N := (Nat.div_le_self n d).trans hnN
    have hdq : d ≤ N / (n / d) := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdn
      omega
    exact ⟨⟨hq1, hqN⟩, ⟨hd1, hdq⟩⟩
  · intro ⟨n₁, d₁⟩ h₁ ⟨n₂, d₂⟩ h₂ heq
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at h₁ h₂
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    rcases heq with ⟨hq, rfl⟩
    have hn1 : n₁ = d₁ * (n₁ / d₁) := (Nat.mul_div_cancel' h₁.2.1).symm
    have hn2 : n₂ = d₁ * (n₂ / d₁) := (Nat.mul_div_cancel' h₂.2.1).symm
    have : n₁ = n₂ := by rw [hn1, hn2, hq]
    subst this; rfl
  · intro ⟨k, d⟩ h
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc] at h
    rcases h with ⟨⟨hk1, hkN⟩, ⟨hd1, hdk⟩⟩
    refine ⟨⟨k * d, d⟩, ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
      have hkd : k * d ≤ N := by
        have := (Nat.le_div_iff_mul_le (by omega)).mp hdk
        nlinarith
      refine ⟨⟨by nlinarith, hkd⟩, ⟨dvd_mul_left d k, by positivity⟩⟩
    · simp only [Sigma.mk.inj_iff, heq_eq_eq]
      exact ⟨Nat.mul_div_cancel k (by omega), trivial⟩
  · intro ⟨n, d⟩ _
    rfl

private lemma log_factorial_eq_sum_psi {x : ℝ} {M : ℕ} (hM : ⌊x⌋₊ ≤ M) :
    Real.log (⌊x⌋₊.factorial : ℝ) = ∑ k ∈ Finset.Icc 1 M, Chebyshev.psi (x / k) := by
  rw [log_factorial_nat_eq_sum_psi ⌊x⌋₊]
  have hsub : Finset.Icc 1 ⌊x⌋₊ ⊆ Finset.Icc 1 M := Finset.Icc_subset_Icc_right hM
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Chebyshev.psi_eq_psi_coe_floor (x / k), Chebyshev.psi_eq_psi_coe_floor ((⌊x⌋₊ : ℝ) / k)]
    rw [Nat.floor_div_natCast, Nat.floor_div_natCast, Nat.floor_natCast]
  · intro k hk hnot
    have hkgt : ⌊x⌋₊ < k := by
      simp only [Finset.mem_Icc] at hk hnot
      omega
    have hk_pos : (0 : ℝ) < k := by
      have : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      positivity
    have hlt2 : x / k < 2 := by
      have hxlt : x < k := by
        have h1 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
        have h2 : (⌊x⌋₊ : ℝ) + 1 ≤ k := by exact_mod_cast hkgt
        linarith
      rw [div_lt_iff₀ hk_pos]
      linarith
    exact Chebyshev.psi_eq_zero_of_lt_two hlt2

private def chebS (m : ℕ) : ℤ :=
  (m : ℤ) - (m / 2 : ℕ) - (m / 3 : ℕ) - (m / 5 : ℕ) + (m / 30 : ℕ)

private lemma chebS_bounds (m : ℕ) : 0 ≤ chebS m ∧ chebS m ≤ 1 := by
  unfold chebS
  omega

private lemma chebS_small :
    chebS 0 = 0 ∧ chebS 1 = 1 ∧ chebS 2 = 1 ∧ chebS 3 = 1 ∧ chebS 4 = 1 ∧ chebS 5 = 1 := by
  unfold chebS
  omega

private lemma nat_div_sub_pred {m d : ℕ} (hm : 1 ≤ m) (hd : 0 < d) :
    ((m / d : ℕ) : ℤ) - (((m - 1) / d : ℕ) : ℤ) = if d ∣ m then 1 else 0 := by
  split_ifs with h
  · obtain ⟨q, rfl⟩ := h
    have hq : 1 ≤ q := by
      rcases eq_or_ne q 0 with rfl | hq0
      · simp at hm
      · omega
    have h1 : d * q / d = q := Nat.mul_div_right q hd
    have h2 : (d * q - 1) / d = q - 1 := by
      have hdecomp : d * q - 1 = d * (q - 1) + (d - 1) := by
        have : d * (q - 1) + d = d * q := by
          rw [← Nat.mul_add_one, Nat.sub_add_cancel hq]
        omega
      rw [hdecomp, Nat.mul_add_div hd, Nat.div_eq_of_lt (by omega)]
      omega
    rw [h1, h2]
    omega
  · have hmod0 : m % d ≠ 0 := fun h0 => h (Nat.dvd_of_mod_eq_zero h0)
    have hmodlt : m % d < d := Nat.mod_lt m hd
    have hmod : 1 ≤ m % d := by omega
    have hdecomp : m - 1 = d * (m / d) + (m % d - 1) := by
      have := Nat.div_add_mod m d
      omega
    have h2 : (m - 1) / d = m / d := by
      rw [hdecomp, Nat.mul_add_div hd, Nat.div_eq_of_lt (show m % d - 1 < d by omega), add_zero]
    rw [h2]
    omega

private lemma chebS_sub_prev {m : ℕ} (hm : 1 ≤ m) :
    chebS m - chebS (m - 1) =
      1 - (if 2 ∣ m then 1 else 0) - (if 3 ∣ m then 1 else 0) -
        (if 5 ∣ m then 1 else 0) + (if 30 ∣ m then 1 else 0) := by
  unfold chebS
  have h2 := nat_div_sub_pred hm (d := 2) (by norm_num)
  have h3 := nat_div_sub_pred hm (d := 3) (by norm_num)
  have h5 := nat_div_sub_pred hm (d := 5) (by norm_num)
  have h30 := nat_div_sub_pred hm (d := 30) (by norm_num)
  have hm1 : (m : ℤ) - ((m - 1 : ℕ) : ℤ) = 1 := by omega
  linarith

private noncomputable def chebE (x : ℝ) : ℝ :=
  Real.log (⌊x⌋₊.factorial : ℝ) - Real.log (⌊x / 2⌋₊.factorial : ℝ) -
    Real.log (⌊x / 3⌋₊.factorial : ℝ) - Real.log (⌊x / 5⌋₊.factorial : ℝ) +
    Real.log (⌊x / 30⌋₊.factorial : ℝ)

private lemma sum_psi_div_mul {x : ℝ} {d M : ℕ} (hd : 1 ≤ d) (hM : ⌊x⌋₊ ≤ M) :
    Real.log (⌊x / d⌋₊.factorial : ℝ) =
      ∑ m ∈ Finset.Icc 1 M, if d ∣ m then Chebyshev.psi (x / m) else 0 := by
  have hfloor : ⌊x / d⌋₊ ≤ M / d := by
    rw [Nat.floor_div_natCast]
    exact Nat.div_le_div_right hM
  rw [log_factorial_eq_sum_psi hfloor]
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij (fun j => d * j) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_Icc, Finset.mem_filter] at hj ⊢
    refine ⟨⟨by nlinarith, ?_⟩, dvd_mul_right d j⟩
    have := Nat.mul_le_mul_left d hj.2
    exact this.trans (Nat.mul_div_le M d)
  · intro j₁ _ j₂ _ heq
    exact Nat.eq_of_mul_eq_mul_left (by omega) heq
  · intro m hm
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm
    rcases hm with ⟨⟨hm1, hmM⟩, ⟨j, rfl⟩⟩
    refine ⟨j, ?_, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_Icc]
    refine ⟨by nlinarith, ?_⟩
    rw [Nat.le_div_iff_mul_le (by omega)]
    linarith
  · intro j _
    rw [div_div, mul_comm (d : ℝ), ← Nat.cast_mul, mul_comm j d]

private lemma chebE_eq_telescoped {x : ℝ} {M : ℕ} (hM1 : 1 ≤ M) (hMx : ⌊x⌋₊ ≤ M) :
    chebE x = (chebS M : ℝ) * Chebyshev.psi (x / M) +
      ∑ m ∈ Finset.Icc 1 (M - 1),
        (chebS m : ℝ) * (Chebyshev.psi (x / m) - Chebyshev.psi (x / (m + 1 : ℕ))) := by
  have hE : chebE x =
      ∑ m ∈ Finset.Icc 1 M, ((chebS m - chebS (m - 1) : ℤ) : ℝ) * Chebyshev.psi (x / m) := by
    have h2 : Real.log (⌊x / 2⌋₊.factorial : ℝ) =
        ∑ m ∈ Finset.Icc 1 M, if 2 ∣ m then Chebyshev.psi (x / m) else 0 := by
      simpa using sum_psi_div_mul (x := x) (d := 2) (by norm_num) hMx
    have h3 : Real.log (⌊x / 3⌋₊.factorial : ℝ) =
        ∑ m ∈ Finset.Icc 1 M, if 3 ∣ m then Chebyshev.psi (x / m) else 0 := by
      simpa using sum_psi_div_mul (x := x) (d := 3) (by norm_num) hMx
    have h5 : Real.log (⌊x / 5⌋₊.factorial : ℝ) =
        ∑ m ∈ Finset.Icc 1 M, if 5 ∣ m then Chebyshev.psi (x / m) else 0 := by
      simpa using sum_psi_div_mul (x := x) (d := 5) (by norm_num) hMx
    have h30 : Real.log (⌊x / 30⌋₊.factorial : ℝ) =
        ∑ m ∈ Finset.Icc 1 M, if 30 ∣ m then Chebyshev.psi (x / m) else 0 := by
      simpa using sum_psi_div_mul (x := x) (d := 30) (by norm_num) hMx
    unfold chebE
    rw [log_factorial_eq_sum_psi hMx, h2, h3, h5, h30]
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [chebS_sub_prev (Finset.mem_Icc.mp hm).1]
    push_cast
    split_ifs <;> ring
  rw [hE]
  clear hE hMx
  induction M with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · simp [chebS_small.1]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      rw [Finset.sum_Icc_succ_top (by omega), ih (by omega)]
      have h1 : j + 1 + 1 - 1 = j + 1 := by omega
      have h2 : j + 1 - 1 = j := by omega
      rw [h1, h2, Finset.sum_Icc_succ_top (by omega)]
      push_cast
      ring

private lemma chebE_le_psi {x : ℝ} (hx : 0 ≤ x) : chebE x ≤ Chebyshev.psi x := by
  set M : ℕ := max 1 ⌊x⌋₊
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMx : ⌊x⌋₊ ≤ M := le_max_right _ _
  rw [chebE_eq_telescoped hM1 hMx]
  have h1 : (chebS M : ℝ) * Chebyshev.psi (x / M) ≤ 1 * Chebyshev.psi (x / M) := by
    gcongr
    exact_mod_cast (chebS_bounds M).2
  have h2 : ∑ m ∈ Finset.Icc 1 (M - 1),
        (chebS m : ℝ) * (Chebyshev.psi (x / m) - Chebyshev.psi (x / (m + 1 : ℕ))) ≤
      ∑ m ∈ Finset.Icc 1 (M - 1),
        (Chebyshev.psi (x / m) - Chebyshev.psi (x / (m + 1 : ℕ))) := by
    refine Finset.sum_le_sum fun m hm => ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hdiff : 0 ≤ Chebyshev.psi (x / m) - Chebyshev.psi (x / (m + 1 : ℕ)) := by
      have hmono : Chebyshev.psi (x / (m + 1 : ℕ)) ≤ Chebyshev.psi (x / m) := by
        apply Chebyshev.psi_mono
        exact div_le_div_of_nonneg_left hx (by positivity) (by exact_mod_cast Nat.le_succ m)
      linarith
    have hs : (chebS m : ℝ) ≤ 1 := by exact_mod_cast (chebS_bounds m).2
    nlinarith only [hdiff, hs]
  have htel : ∀ k : ℕ, 1 ≤ k →
      Chebyshev.psi (x / k) +
        ∑ m ∈ Finset.Icc 1 (k - 1),
          (Chebyshev.psi (x / m) - Chebyshev.psi (x / (m + 1 : ℕ))) = Chebyshev.psi x := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_ne k 0 with rfl | hk0
      · simp
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        have h1 : j + 1 + 1 - 1 = j + 1 := by omega
        have h2 : j + 1 - 1 = j := by omega
        rw [h1, Finset.sum_Icc_succ_top (by omega)]
        have ih' := ih (by omega)
        rw [h2] at ih'
        linarith
  have hMtel := htel M hM1
  linarith

private lemma psi_sub_psi_div_six_le_chebE {x : ℝ} (hx : 0 ≤ x) :
    Chebyshev.psi x - Chebyshev.psi (x / 6) ≤ chebE x := by
  set M : ℕ := max 6 ⌊x⌋₊
  have hM6 : 6 ≤ M := le_max_left _ _
  have hM1 : 1 ≤ M := by omega
  have hMx : ⌊x⌋₊ ≤ M := le_max_right _ _
  rw [chebE_eq_telescoped hM1 hMx]
  have hterm : 0 ≤ (chebS M : ℝ) * Chebyshev.psi (x / M) := by
    have hs : (0 : ℝ) ≤ chebS M := by exact_mod_cast (chebS_bounds M).1
    exact mul_nonneg hs (Chebyshev.psi_nonneg _)
  have hsub : Finset.Icc 1 5 ⊆ Finset.Icc 1 (M - 1) := Finset.Icc_subset_Icc_right (by omega)
  have hsum_ge : ∑ m ∈ Finset.Icc 1 5,
        (chebS m : ℝ) * (Chebyshev.psi (x / m) - Chebyshev.psi (x / (m + 1 : ℕ))) ≤
      ∑ m ∈ Finset.Icc 1 (M - 1),
        (chebS m : ℝ) * (Chebyshev.psi (x / m) - Chebyshev.psi (x / (m + 1 : ℕ))) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun m hm _ => ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hs : (0 : ℝ) ≤ chebS m := by exact_mod_cast (chebS_bounds m).1
    have hdiff : 0 ≤ Chebyshev.psi (x / m) - Chebyshev.psi (x / (m + 1 : ℕ)) := by
      have hmono : Chebyshev.psi (x / (m + 1 : ℕ)) ≤ Chebyshev.psi (x / m) := by
        apply Chebyshev.psi_mono
        exact div_le_div_of_nonneg_left hx (by positivity) (by exact_mod_cast Nat.le_succ m)
      linarith
    exact mul_nonneg hs hdiff
  have h5 : ∑ m ∈ Finset.Icc 1 5,
        (chebS m : ℝ) * (Chebyshev.psi (x / m) - Chebyshev.psi (x / (m + 1 : ℕ))) =
      Chebyshev.psi x - Chebyshev.psi (x / 6) := by
    have hIcc : Finset.Icc 1 5 = ({1, 2, 3, 4, 5} : Finset ℕ) := by decide
    rw [hIcc]
    simp [chebS_small]
    norm_num
  linarith

private noncomputable def chebC : ℝ :=
  Real.log 2 / 2 + Real.log 3 / 3 + Real.log 5 / 5 - Real.log 30 / 30

private lemma chebC_pos : 0 < chebC := by
  unfold chebC
  have h30 : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
  rw [h30]
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  linarith

private lemma cheb_main_identity {x : ℝ} (hx : 0 < x) :
    (x * Real.log x - x) -
      (x / 2 * Real.log (x / 2) - x / 2) -
      (x / 3 * Real.log (x / 3) - x / 3) -
      (x / 5 * Real.log (x / 5) - x / 5) +
      (x / 30 * Real.log (x / 30) - x / 30) = chebC * x := by
  unfold chebC
  rw [Real.log_div hx.ne' (by norm_num), Real.log_div hx.ne' (by norm_num),
    Real.log_div hx.ne' (by norm_num), Real.log_div hx.ne' (by norm_num)]
  ring

private lemma chebE_ge {x : ℝ} (hx : 30 ≤ x) :
    chebC * x - 4 * Real.log x - 3 ≤ chebE x := by
  unfold chebE
  have hx1 : 1 ≤ x := by linarith
  have hx2 : 1 ≤ x / 2 := by linarith
  have hx3 : 1 ≤ x / 3 := by linarith
  have hx5 : 1 ≤ x / 5 := by linarith
  have hx30 : 1 ≤ x / 30 := by linarith
  have h1 := log_factorial_floor_ge hx1
  have h2 := log_factorial_floor_le hx2
  have h3 := log_factorial_floor_le hx3
  have h5 := log_factorial_floor_le hx5
  have h30 := log_factorial_floor_ge hx30
  have hl2 : Real.log (x / 2) ≤ Real.log x := Real.log_le_log (by linarith) (by linarith)
  have hl3 : Real.log (x / 3) ≤ Real.log x := Real.log_le_log (by linarith) (by linarith)
  have hl5 : Real.log (x / 5) ≤ Real.log x := Real.log_le_log (by linarith) (by linarith)
  have hl30 : Real.log (x / 30) ≤ Real.log x := Real.log_le_log (by linarith) (by linarith)
  have hlx : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hid := cheb_main_identity (by linarith : 0 < x)
  linarith only [h1, h2, h3, h5, h30, hl2, hl3, hl5, hl30, hlx, hid]

private lemma chebE_le {x : ℝ} (hx : 30 ≤ x) :
    chebE x ≤ chebC * x + 4 * Real.log x + 2 := by
  unfold chebE
  have hx1 : 1 ≤ x := by linarith
  have hx2 : 1 ≤ x / 2 := by linarith
  have hx3 : 1 ≤ x / 3 := by linarith
  have hx5 : 1 ≤ x / 5 := by linarith
  have hx30 : 1 ≤ x / 30 := by linarith
  have h1 := log_factorial_floor_le hx1
  have h2 := log_factorial_floor_ge hx2
  have h3 := log_factorial_floor_ge hx3
  have h5 := log_factorial_floor_ge hx5
  have h30 := log_factorial_floor_le hx30
  have hl2 : Real.log (x / 2) ≤ Real.log x := Real.log_le_log (by linarith) (by linarith)
  have hl3 : Real.log (x / 3) ≤ Real.log x := Real.log_le_log (by linarith) (by linarith)
  have hl5 : Real.log (x / 5) ≤ Real.log x := Real.log_le_log (by linarith) (by linarith)
  have hl30 : Real.log (x / 30) ≤ Real.log x := Real.log_le_log (by linarith) (by linarith)
  have hlx : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hid := cheb_main_identity (by linarith : 0 < x)
  linarith only [h1, h2, h3, h5, h30, hl2, hl3, hl5, hl30, hlx, hid]

private lemma psi_sub_psi_div_six_le_all {x : ℝ} (hx : 0 ≤ x) {y : ℝ} (hxy : x ≤ y) (hy : 1 ≤ y) :
    Chebyshev.psi x - Chebyshev.psi (x / 6) ≤
      chebC * x + 4 * Real.log y + (Chebyshev.psi 30 + 2) := by
  have hlogy : 0 ≤ Real.log y := Real.log_nonneg hy
  by_cases hx30 : 30 ≤ x
  · have h1 := psi_sub_psi_div_six_le_chebE hx
    have h2 := chebE_le hx30
    have hl : Real.log x ≤ Real.log y := Real.log_le_log (by linarith) hxy
    have hpsi30 : 0 ≤ Chebyshev.psi 30 := Chebyshev.psi_nonneg 30
    linarith
  · push Not at hx30
    have hpsi_x : Chebyshev.psi x ≤ Chebyshev.psi 30 := Chebyshev.psi_mono hx30.le
    have hpsi_6 : 0 ≤ Chebyshev.psi (x / 6) := Chebyshev.psi_nonneg _
    have hcx : 0 ≤ chebC * x := mul_nonneg chebC_pos.le hx
    linarith

private lemma psi_le_cheb {x : ℝ} (hx : 1 ≤ x) :
    Chebyshev.psi x ≤
      (6 / 5 : ℝ) * chebC * x +
        (Real.log x / Real.log 2 + 1) * (4 * Real.log x + Chebyshev.psi 30 + 2) := by
  set K : ℕ := Nat.log 2 ⌊x⌋₊ + 1
  have hfl_pos : 1 ≤ ⌊x⌋₊ := (Nat.one_le_floor_iff x).mpr hx
  have hlt2K : ⌊x⌋₊ < 2 ^ K := Nat.lt_pow_succ_log_self (by norm_num) ⌊x⌋₊
  have hx_lt_6K : x < (6 : ℝ) ^ K := by
    have h1 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    have h2 : (⌊x⌋₊ : ℝ) + 1 ≤ (2 : ℝ) ^ K := by exact_mod_cast hlt2K
    have h3 : (2 : ℝ) ^ K ≤ (6 : ℝ) ^ K := by gcongr; norm_num
    linarith
  have hpsi_K : Chebyshev.psi (x / (6 : ℝ) ^ K) = 0 := by
    apply Chebyshev.psi_eq_zero_of_lt_two
    have : x / (6 : ℝ) ^ K < 1 := (div_lt_one (by positivity)).mpr hx_lt_6K
    linarith
  have htel : Chebyshev.psi x =
      ∑ j ∈ Finset.range K,
        (Chebyshev.psi (x / (6 : ℝ) ^ j) - Chebyshev.psi (x / (6 : ℝ) ^ (j + 1))) := by
    have h := Finset.sum_range_sub' (fun j => Chebyshev.psi (x / (6 : ℝ) ^ j)) K
    simp only [pow_zero, div_one, hpsi_K, sub_zero] at h
    exact h.symm
  rw [htel]
  have hstep : ∑ j ∈ Finset.range K,
        (Chebyshev.psi (x / (6 : ℝ) ^ j) - Chebyshev.psi (x / (6 : ℝ) ^ (j + 1))) ≤
      ∑ j ∈ Finset.range K,
        (chebC * (x / (6 : ℝ) ^ j) + (4 * Real.log x + Chebyshev.psi 30 + 2)) := by
    refine Finset.sum_le_sum fun j _ => ?_
    have hdiv : x / (6 : ℝ) ^ (j + 1) = (x / (6 : ℝ) ^ j) / 6 := by
      rw [pow_succ, div_div]
    rw [hdiv]
    have hle : x / (6 : ℝ) ^ j ≤ x := div_le_self (by linarith) (one_le_pow₀ (by norm_num))
    have := psi_sub_psi_div_six_le_all (by positivity) hle hx
    linarith
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hstep
  have hgeom : ∑ j ∈ Finset.range K, chebC * (x / (6 : ℝ) ^ j) ≤ (6 / 5 : ℝ) * chebC * x := by
    have hrew : ∑ j ∈ Finset.range K, chebC * (x / (6 : ℝ) ^ j) =
        chebC * x * ∑ j ∈ Finset.range K, ((1 / 6 : ℝ) ^ j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [one_div, inv_pow, div_eq_mul_inv]
      ring
    rw [hrew, geom_sum_eq (by norm_num : (1 / 6 : ℝ) ≠ 1)]
    have hpos : 0 ≤ (1 / 6 : ℝ) ^ K := by positivity
    have hfrac_eq : ((1 / 6 : ℝ) ^ K - 1) / (1 / 6 - 1) = (6 / 5 : ℝ) * (1 - (1 / 6 : ℝ) ^ K) := by
      ring
    have hfrac : ((1 / 6 : ℝ) ^ K - 1) / (1 / 6 - 1) ≤ 6 / 5 := by linarith only [hfrac_eq, hpos]
    have hcx : 0 ≤ chebC * x := mul_nonneg chebC_pos.le (by linarith)
    nlinarith only [hfrac, hcx]
  have hK : (K : ℝ) ≤ Real.log x / Real.log 2 + 1 := by
    have hpow : (2 : ℝ) ^ (Nat.log 2 ⌊x⌋₊) ≤ x := by
      have h1 : 2 ^ Nat.log 2 ⌊x⌋₊ ≤ ⌊x⌋₊ := Nat.pow_log_le_self 2 (by omega)
      have h2 : (2 : ℝ) ^ (Nat.log 2 ⌊x⌋₊) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast h1
      exact h2.trans (Nat.floor_le (by linarith))
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlog
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hdiv : (Nat.log 2 ⌊x⌋₊ : ℝ) ≤ Real.log x / Real.log 2 := (le_div_iff₀ hlog2).mpr hlog
    have hKcast : (K : ℝ) = (Nat.log 2 ⌊x⌋₊ : ℝ) + 1 := by simp [K]
    linarith
  have herr_nonneg : 0 ≤ 4 * Real.log x + Chebyshev.psi 30 + 2 := by
    have h1 : 0 ≤ Real.log x := Real.log_nonneg hx
    have h2 : 0 ≤ Chebyshev.psi 30 := Chebyshev.psi_nonneg 30
    linarith
  have hKerr : (K : ℝ) * (4 * Real.log x + Chebyshev.psi 30 + 2) ≤
      (Real.log x / Real.log 2 + 1) * (4 * Real.log x + Chebyshev.psi 30 + 2) :=
    mul_le_mul_of_nonneg_right hK herr_nonneg
  linarith only [hstep, hgeom, hKerr]

private lemma log_le_four_rpow_quarter {y : ℝ} (hy : 0 < y) :
    Real.log y ≤ 4 * y ^ (1 / 4 : ℝ) := by
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy (1 / 4 : ℝ))
  rw [Real.log_rpow hy] at h
  linarith

private lemma exists_prime_in_short_interval :
    ∃ X₀ : ℝ, ∀ x ≥ X₀, ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ 5 / 4 * x := by
  set C₀ : ℝ := Chebyshev.psi 30 + 2
  have hC₀ : 0 ≤ C₀ := by
    have := Chebyshev.psi_nonneg 30
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set M : ℝ := 32 + 3 + 32 + (4 / Real.log 2 + 1) * (16 + C₀)
  have hM : 0 < M := by positivity
  set X₀ : ℝ := max 30 ((20 * M / chebC + 1) ^ 4)
  refine ⟨X₀, fun x hx => ?_⟩
  have hx30 : 30 ≤ x := (le_max_left _ _).trans hx
  have hx1 : 1 ≤ x := by linarith
  have hx_pos : 0 < x := by linarith
  have hx_big : (20 * M / chebC + 1) ^ 4 ≤ x := (le_max_right _ _).trans hx
  have htheta_lt : Chebyshev.theta x < Chebyshev.theta (5 / 4 * x) := by
    have hy30 : 30 ≤ 5 / 4 * x := by linarith
    have hy1 : 1 ≤ 5 / 4 * x := by linarith
    have hpsi_y : chebC * (5 / 4 * x) - 4 * Real.log (5 / 4 * x) - 3 ≤
        Chebyshev.psi (5 / 4 * x) :=
      (chebE_ge hy30).trans (chebE_le_psi (by linarith))
    have hpsi_sub : Chebyshev.psi (5 / 4 * x) - Chebyshev.theta (5 / 4 * x) ≤
        2 * Real.sqrt (5 / 4 * x) * Real.log (5 / 4 * x) :=
      Chebyshev.psi_sub_theta_le hy1
    have htheta_x : Chebyshev.theta x ≤ Chebyshev.psi x := Chebyshev.theta_le_psi x
    have hpsi_x := psi_le_cheb hx1
    set t : ℝ := x ^ (1 / 4 : ℝ)
    have ht_ge1 : 1 ≤ t := Real.one_le_rpow hx1 (by norm_num)
    have ht_pos : 0 < t := by linarith
    have ht4 : t ^ 4 = x := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]
      norm_num
    have ht2 : t ^ 2 = Real.sqrt x := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]
      norm_num
    have hlogx : Real.log x ≤ 4 * t := log_le_four_rpow_quarter hx_pos
    have hlogy : Real.log (5 / 4 * x) ≤ 8 * t := by
      have h1 := log_le_four_rpow_quarter (by linarith : 0 < 5 / 4 * x)
      have h2 : (5 / 4 * x) ^ (1 / 4 : ℝ) ≤ 2 * t := by
        rw [Real.mul_rpow (by norm_num) hx_pos.le]
        have h54 : (5 / 4 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
          calc (5 / 4 : ℝ) ^ (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 / 4 : ℝ) :=
                Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
            _ ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one 2
        exact mul_le_mul_of_nonneg_right h54 ht_pos.le
      linarith only [h1, h2]
    have hsqrty : Real.sqrt (5 / 4 * x) ≤ 2 * t ^ 2 := by
      rw [ht2, Real.sqrt_mul (by norm_num)]
      have h54 : Real.sqrt (5 / 4 : ℝ) ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      exact mul_le_mul_of_nonneg_right h54 (Real.sqrt_nonneg x)
    have ht1_le_t3 : 1 ≤ t ^ 3 := one_le_pow₀ ht_ge1
    have ht_le_t3 : t ≤ t ^ 3 := by
      have : t * 1 ≤ t * t ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ ht_ge1) ht_pos.le
      linarith only [this]
    have ht2_le_t3 : t ^ 2 ≤ t ^ 3 := by
      have : t ^ 2 * 1 ≤ t ^ 2 * t := mul_le_mul_of_nonneg_left ht_ge1 (sq_nonneg t)
      linarith only [this]
    have he1 : 4 * Real.log (5 / 4 * x) ≤ 32 * t ^ 3 := by linarith only [hlogy, ht_le_t3]
    have he2 : (3 : ℝ) ≤ 3 * t ^ 3 := by linarith only [ht1_le_t3]
    have he3 : 2 * Real.sqrt (5 / 4 * x) * Real.log (5 / 4 * x) ≤ 32 * t ^ 3 := by
      have hly0 : 0 ≤ Real.log (5 / 4 * x) := Real.log_nonneg hy1
      have hprod := mul_le_mul hsqrty hlogy hly0 (by positivity)
      linarith only [hprod]
    have he4 : (Real.log x / Real.log 2 + 1) * (4 * Real.log x + C₀) ≤
        ((4 / Real.log 2 + 1) * (16 + C₀)) * t ^ 3 := by
      have ha : Real.log x / Real.log 2 + 1 ≤ (4 / Real.log 2 + 1) * t := by
        have h1 : Real.log x / Real.log 2 ≤ 4 * t / Real.log 2 :=
          div_le_div_of_nonneg_right hlogx hlog2.le
        have h2 : 4 * t / Real.log 2 = 4 / Real.log 2 * t := by ring
        linarith only [h1, h2, ht_ge1]
      have hb : 4 * Real.log x + C₀ ≤ (16 + C₀) * t := by
        have hC : C₀ ≤ C₀ * t := by
          have := mul_le_mul_of_nonneg_left ht_ge1 hC₀
          linarith only [this]
        linarith only [hlogx, hC]
      have hb0 : 0 ≤ 4 * Real.log x + C₀ := by
        have : 0 ≤ Real.log x := Real.log_nonneg hx1
        linarith only [this, hC₀]
      have hprod := mul_le_mul ha hb hb0 (by positivity)
      have hprod_eq : (4 / Real.log 2 + 1) * t * ((16 + C₀) * t) =
          ((4 / Real.log 2 + 1) * (16 + C₀)) * t ^ 2 := by ring
      have hcoeff : 0 ≤ (4 / Real.log 2 + 1) * (16 + C₀) := by positivity
      have hstep := mul_le_mul_of_nonneg_left ht2_le_t3 hcoeff
      linarith only [hprod, hprod_eq, hstep]
    have ht_gt : 20 * M / chebC < t := by
      have hbase_pos : 0 ≤ 20 * M / chebC + 1 := by positivity [chebC_pos]
      have hle : 20 * M / chebC + 1 ≤ t := by
        have := Real.rpow_le_rpow (by positivity) hx_big (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_pos] at this
        norm_num at this
        exact this
      linarith only [hle]
    have hmain : M * t ^ 3 < (1 / 20 : ℝ) * chebC * x := by
      have h1 : 20 * M < t * chebC := (div_lt_iff₀ chebC_pos).mp ht_gt
      have ht3_pos : 0 < t ^ 3 := by positivity
      have h2 := mul_lt_mul_of_pos_right h1 ht3_pos
      have ht13 : t * chebC * t ^ 3 = chebC * x := by
        calc t * chebC * t ^ 3 = chebC * (t ^ 4) := by ring
          _ = chebC * x := by rw [ht4]
      linarith only [h2, ht13]
    have hMdef : M * t ^ 3 =
        32 * t ^ 3 + 3 * t ^ 3 + 32 * t ^ 3 + ((4 / Real.log 2 + 1) * (16 + C₀)) * t ^ 3 := by
      dsimp only [M]; ring
    linarith only [hpsi_y, hpsi_sub, htheta_x, hpsi_x, he1, he2, he3, he4, hmain, hMdef]
  by_contra hno
  push Not at hno
  have hsub : (Finset.Ioc 0 ⌊5 / 4 * x⌋₊).filter Nat.Prime ⊆ (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp ⊢
    refine ⟨⟨hp.1.1, ?_⟩, hp.2⟩
    have hp_le : (p : ℝ) ≤ 5 / 4 * x :=
      (Nat.le_floor_iff (by linarith)).mp hp.1.2
    have hpx : (p : ℝ) ≤ x := by
      by_contra hgt
      push Not at hgt
      exact absurd hp_le (not_le.mpr (hno p hp.2 hgt))
    exact (Nat.le_floor_iff (by linarith)).mpr hpx
  have hle : Chebyshev.theta (5 / 4 * x) ≤ Chebyshev.theta x := by
    unfold Chebyshev.theta
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => Real.log_natCast_nonneg p
  linarith

/-! ### Section 2: Frankl–Wilson Modular Intersection Theorem and Exponential Lower Bound -/

private lemma factorial_pred_ne_zero_zmod {p : ℕ} [Fact p.Prime] :
    (((p - 1).factorial : ℕ) : ZMod p) ≠ 0 := by
  intro h
  rw [ZMod.natCast_eq_zero_iff] at h
  have hp : p.Prime := Fact.out
  have hle : p ≤ p - 1 := (hp.dvd_factorial).mp h
  have := hp.two_le
  omega

private lemma choose_two_mul_sub_one_zmod {p : ℕ} [Fact p.Prime] :
    (((2 * p - 1).choose (p - 1) : ℕ) : ZMod p) = 1 := by
  have hp : p.Prime := Fact.out
  have hdesc := Nat.descFactorial_eq_factorial_mul_choose (2 * p - 1) (p - 1)
  have hcast : (((2 * p - 1).descFactorial (p - 1) : ℕ) : ZMod p) =
      (((p - 1).factorial : ℕ) : ZMod p) * (((2 * p - 1).choose (p - 1) : ℕ) : ZMod p) := by
    rw [← Nat.cast_mul, hdesc]
  have hprod :
      (((2 * p - 1).descFactorial (p - 1) : ℕ) : ZMod p) = (((p - 1).factorial : ℕ) : ZMod p) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    have hfac : (p - 1).factorial = (p - 1).descFactorial (p - 1) := by
      rw [Nat.descFactorial_self]
    rw [hfac, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hi' : i < p - 1 := Finset.mem_range.mp hi
    have heq : 2 * p - 1 - i = p + (p - 1 - i) := by
      have := hp.two_le
      omega
    rw [heq, Nat.cast_add, ZMod.natCast_self, zero_add]
  have hmul : (((p - 1).factorial : ℕ) : ZMod p) * (((2 * p - 1).choose (p - 1) : ℕ) : ZMod p) =
      (((p - 1).factorial : ℕ) : ZMod p) * 1 := by
    rw [mul_one, ← hcast, hprod]
  exact mul_left_cancel₀ factorial_pred_ne_zero_zmod hmul

private lemma choose_eq_zero_zmod {p k : ℕ} [Fact p.Prime]
    (hk1 : k < 2 * p - 1) (hk2 : k ≠ p - 1) :
    ((k.choose (p - 1) : ℕ) : ZMod p) = 0 := by
  by_cases hlt : k < p - 1
  · rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero]
  · have hpk : p ≤ k := by omega
    have hdesc := Nat.descFactorial_eq_factorial_mul_choose k (p - 1)
    have hcast : ((k.descFactorial (p - 1) : ℕ) : ZMod p) =
        (((p - 1).factorial : ℕ) : ZMod p) * ((k.choose (p - 1) : ℕ) : ZMod p) := by
      rw [← Nat.cast_mul, hdesc]
    have hzero : ((k.descFactorial (p - 1) : ℕ) : ZMod p) = 0 := by
      rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      refine Finset.prod_eq_zero (i := k - p) ?_ ?_
      · rw [Finset.mem_range]
        omega
      · have : k - (k - p) = p := by omega
        rw [this, ZMod.natCast_self]
    have hmul : (((p - 1).factorial : ℕ) : ZMod p) * ((k.choose (p - 1) : ℕ) : ZMod p) =
        (((p - 1).factorial : ℕ) : ZMod p) * 0 := by
      rw [mul_zero, ← hcast, hzero]
    exact mul_left_cancel₀ factorial_pred_ne_zero_zmod hmul

private lemma frankl_wilson_independent_card_le {n p : ℕ} (hp : p.Prime)
    (U : Finset (Finset (Fin n)))
    (hcard : ∀ A ∈ U, A.card = 2 * p - 1)
    (hinter : ∀ A ∈ U, ∀ B ∈ U, (A ∩ B).card ≠ p - 1) :
    U.card ≤ n.choose (p - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  classical
  set W : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard (p - 1)
  let T1 : (U → ZMod p) → (W → ZMod p) := fun c S =>
    ∑ A : U, if S.1 ⊆ A.1 then c A else 0
  let T2 : (W → ZMod p) → (U → ZMod p) := fun g B =>
    ∑ S : W, if S.1 ⊆ B.1 then g S else 0
  have hcomp : ∀ c : U → ZMod p, T2 (T1 c) = c := by
    intro c
    funext B
    simp only [T1, T2]
    have hswap :
        ∑ S : W, (if S.1 ⊆ B.1 then ∑ A : U, (if S.1 ⊆ A.1 then c A else 0) else 0) =
        ∑ A : U, c A * ∑ S : W, (if S.1 ⊆ A.1 ∩ B.1 then (1 : ZMod p) else 0) := by
      calc
        ∑ S : W, (if S.1 ⊆ B.1 then ∑ A : U, (if S.1 ⊆ A.1 then c A else 0) else 0)
            = ∑ S : W, ∑ A : U, (if S.1 ⊆ B.1 then if S.1 ⊆ A.1 then c A else 0 else 0) := by
              refine Finset.sum_congr rfl fun S _ => ?_
              split_ifs <;> simp
        _ = ∑ A : U, ∑ S : W, (if S.1 ⊆ B.1 then if S.1 ⊆ A.1 then c A else 0 else 0) :=
              Finset.sum_comm
        _ = ∑ A : U, c A * ∑ S : W, (if S.1 ⊆ A.1 ∩ B.1 then (1 : ZMod p) else 0) := by
              refine Finset.sum_congr rfl fun A _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun S _ => ?_
              by_cases hA : S.1 ⊆ A.1 <;> by_cases hB : S.1 ⊆ B.1 <;>
                simp [Finset.subset_inter_iff, hA, hB]
    rw [hswap]
    have hcount : ∀ A : U,
        ∑ S : W, (if S.1 ⊆ A.1 ∩ B.1 then (1 : ZMod p) else 0) =
          (((A.1 ∩ B.1).card.choose (p - 1) : ℕ) : ZMod p) := by
      intro A
      rw [Finset.sum_coe_sort W (fun S => if S ⊆ A.1 ∩ B.1 then (1 : ZMod p) else 0)]
      rw [Finset.sum_boole]
      congr 1
      have hfil : W.filter (fun S => S ⊆ A.1 ∩ B.1) = (A.1 ∩ B.1).powersetCard (p - 1) := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_powersetCard, W]
        exact ⟨fun ⟨⟨_, hcardS⟩, hsub⟩ => ⟨hsub, hcardS⟩,
          fun ⟨hsub, hcardS⟩ => ⟨⟨Finset.subset_univ S, hcardS⟩, hsub⟩⟩
      rw [hfil, Finset.card_powersetCard]
    simp_rw [hcount]
    rw [Finset.sum_eq_single B]
    · rw [Finset.inter_self, hcard B.1 B.2, choose_two_mul_sub_one_zmod, mul_one]
    · intro A _ hne
      have hAB_ne : A.1 ≠ B.1 := fun h => hne (Subtype.ext h)
      have hlt : (A.1 ∩ B.1).card < 2 * p - 1 := by
        have hle : (A.1 ∩ B.1).card ≤ A.1.card := Finset.card_le_card Finset.inter_subset_left
        rw [hcard A.1 A.2] at hle
        rcases hle.lt_or_eq with h | heq
        · exact h
        · exfalso
          have h1 : A.1 ∩ B.1 = A.1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left
            (by rw [heq, hcard A.1 A.2])
          have h2 : A.1 ∩ B.1 = B.1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
            (by rw [heq, hcard B.1 B.2])
          exact hAB_ne (h1.symm.trans h2)
      rw [choose_eq_zero_zmod hlt (hinter A.1 A.2 B.1 B.2), mul_zero]
    · intro hB; exact absurd (Finset.mem_univ B) hB
  have hinj : Function.Injective T1 := Function.LeftInverse.injective hcomp
  have hcard_le := Fintype.card_le_of_injective T1 hinj
  simp only [Fintype.card_fun, Fintype.card_coe, ZMod.card] at hcard_le
  have hUleW : U.card ≤ W.card := (Nat.pow_le_pow_iff_right hp.one_lt).mp hcard_le
  simpa [W, Finset.card_powersetCard] using hUleW

private noncomputable def embedSubset (n p : ℕ) (A : Finset (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n => if i ∈ A then (1 : ℝ) / Real.sqrt (2 * p) else 0)

private lemma dist_embedSubset_eq_one {n p : ℕ} (hp : 0 < p) {A B : Finset (Fin n)}
    (hA : A.card = 2 * p - 1) (hB : B.card = 2 * p - 1) (hAB : (A ∩ B).card = p - 1) :
    dist (embedSubset n p A) (embedSubset n p B) = 1 := by
  have hsq : dist (embedSubset n p A) (embedSubset n p B) ^ 2 = 1 := by
    rw [EuclideanSpace.dist_sq_eq]
    have hterm : ∀ i : Fin n,
        dist (embedSubset n p A i) (embedSubset n p B i) ^ 2 =
          (if i ∈ A \ B ∨ i ∈ B \ A then (1 : ℝ) / (2 * p) else 0) := by
      intro i
      simp only [embedSubset, Real.dist_eq, Finset.mem_sdiff]
      by_cases hiA : i ∈ A <;> by_cases hiB : i ∈ B
      · simp [hiA, hiB]
      · simp only [hiA, hiB, ↓reduceIte, sub_zero, true_and, false_and, or_false, not_false_eq_true]
        rw [abs_of_nonneg (by positivity), div_pow, one_pow, Real.sq_sqrt (by positivity)]
      · simp only [hiA, hiB, ↓reduceIte, zero_sub, abs_neg, false_and, true_and, false_or,
          not_false_eq_true]
        rw [abs_of_nonneg (by positivity), div_pow, one_pow, Real.sq_sqrt (by positivity)]
      · simp [hiA, hiB]
    simp_rw [hterm]
    have hdisj : Disjoint (A \ B) (B \ A) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      exact (Finset.mem_sdiff.mp hi1).2 (Finset.mem_sdiff.mp hi2).1
    have hsum : ∑ i : Fin n, (if i ∈ A \ B ∨ i ∈ B \ A then (1 : ℝ) / (2 * p) else 0) =
        (((A \ B).card + (B \ A).card : ℕ) : ℝ) * ((1 : ℝ) / (2 * p)) := by
      have hiff : ∀ i : Fin n, (i ∈ A \ B ∨ i ∈ B \ A) ↔ i ∈ (A \ B) ∪ (B \ A) := fun i =>
        Finset.mem_union.symm
      simp_rw [hiff]
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
        Finset.card_union_of_disjoint hdisj]
    rw [hsum]
    have hs1 : (A \ B).card = p := by
      have := Finset.card_sdiff_add_card_inter A B
      omega
    have hs2 : (B \ A).card = p := by
      have := Finset.card_sdiff_add_card_inter B A
      rw [Finset.inter_comm] at this
      omega
    rw [hs1, hs2]
    have hpR : (p : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hpR]
    ring
  have hnonneg : 0 ≤ dist (embedSubset n p A) (embedSubset n p B) := dist_nonneg
  nlinarith

private lemma choose_le_mul_colorable {n p k : ℕ} (hp : p.Prime)
    (hc : (unitDistanceGraph n).Colorable k) :
    n.choose (2 * p - 1) ≤ k * n.choose (p - 1) := by
  classical
  obtain ⟨C⟩ := hc
  set V : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard (2 * p - 1)
  have hVcard : V.card = n.choose (2 * p - 1) := by
    simp [V, Finset.card_powersetCard]
  have hpart : V.card = ∑ c : Fin k, (V.filter (fun A => C (embedSubset n p A) = c)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext A
      simp
    · intro c₁ _ c₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro A h1 h2
      have hc1 := (Finset.mem_filter.mp h1).2
      have hc2 := (Finset.mem_filter.mp h2).2
      exact hne (hc1.symm.trans hc2)
  rw [← hVcard, hpart]
  calc
    ∑ c : Fin k, (V.filter (fun A => C (embedSubset n p A) = c)).card
        ≤ ∑ _c : Fin k, n.choose (p - 1) := by
          refine Finset.sum_le_sum fun c _ => ?_
          apply frankl_wilson_independent_card_le hp
          · intro A hA
            exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1).2
          · intro A hA B hB hAB
            have hAcard := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1).2
            have hBcard := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hB).1).2
            have hadj : (unitDistanceGraph n).Adj (embedSubset n p A) (embedSubset n p B) :=
              dist_embedSubset_eq_one hp.pos hAcard hBcard hAB
            have hne := C.valid hadj
            exact hne ((Finset.mem_filter.mp hA).2.trans (Finset.mem_filter.mp hB).2.symm)
    _ = k * n.choose (p - 1) := by simp

private noncomputable def fwG (α : ℝ) : ℝ :=
  (α - 1) * Real.log (α - 1) - (α - 2) * Real.log (α - 2) - 2 * Real.log 2

private lemma fwG_hasDerivAt {α : ℝ} (hα : 2 < α) :
    HasDerivAt fwG (Real.log (α - 1) - Real.log (α - 2)) α := by
  have h1 : HasDerivAt (fun x : ℝ => (x - 1) * Real.log (x - 1)) (Real.log (α - 1) + 1) α := by
    have ha : HasDerivAt (fun x : ℝ => x - 1) 1 α := (hasDerivAt_id α).sub_const 1
    have hb : HasDerivAt (fun x : ℝ => Real.log (x - 1)) (1 / (α - 1)) α :=
      ha.log (by linarith)
    have hmul := ha.mul hb
    have hne : α - 1 ≠ 0 := by linarith
    have heq : 1 * Real.log (α - 1) + (α - 1) * (1 / (α - 1)) = Real.log (α - 1) + 1 := by
      field_simp [hne]
    rwa [heq] at hmul
  have h2 : HasDerivAt (fun x : ℝ => (x - 2) * Real.log (x - 2)) (Real.log (α - 2) + 1) α := by
    have ha : HasDerivAt (fun x : ℝ => x - 2) 1 α := (hasDerivAt_id α).sub_const 2
    have hb : HasDerivAt (fun x : ℝ => Real.log (x - 2)) (1 / (α - 2)) α :=
      ha.log (by linarith)
    have hmul := ha.mul hb
    have hne : α - 2 ≠ 0 := by linarith
    have heq : 1 * Real.log (α - 2) + (α - 2) * (1 / (α - 2)) = Real.log (α - 2) + 1 := by
      field_simp [hne]
    rwa [heq] at hmul
  have h3 := (h1.sub h2).sub_const (2 * Real.log 2)
  have heq : Real.log (α - 1) + 1 - (Real.log (α - 2) + 1) = Real.log (α - 1) - Real.log (α - 2) := by
    ring
  rw [heq] at h3
  exact h3

private lemma fwG_concaveOn : ConcaveOn ℝ (Set.Icc (6 : ℝ) 8) fwG := by
  have hcont : ContinuousOn fwG (Set.Icc (6 : ℝ) 8) := fun α hα =>
    (fwG_hasDerivAt (by linarith [hα.1])).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ fwG (interior (Set.Icc (6 : ℝ) 8)) := fun α hα => by
    rw [interior_Icc] at hα
    exact (fwG_hasDerivAt (by linarith [hα.1])).differentiableAt.differentiableWithinAt
  have hanti : AntitoneOn (deriv fwG) (interior (Set.Icc (6 : ℝ) 8)) := by
    intro a ha b hb hab
    rw [interior_Icc] at ha hb
    have ha2 : 2 < a := by linarith [ha.1]
    have hb2 : 2 < b := by linarith [hb.1]
    rw [(fwG_hasDerivAt ha2).deriv, (fwG_hasDerivAt hb2).deriv]
    rw [← Real.log_div (by linarith) (by linarith), ← Real.log_div (by linarith) (by linarith)]
    apply Real.log_le_log (div_pos (by linarith) (by linarith))
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith only [hab]
  exact hanti.concaveOn_of_deriv (convex_Icc 6 8) hcont hdiff

private lemma fwG_ge_linear {α : ℝ} (h6 : 6 ≤ α) (h8 : α ≤ 8) :
    α * Real.log (601 / 500 : ℝ) ≤ fwG α := by
  have hAt6 : 6 * Real.log (601 / 500 : ℝ) ≤ fwG 6 := by
    unfold fwG
    have hlhs : 6 * Real.log (601 / 500 : ℝ) = Real.log ((601 / 500 : ℝ) ^ 6) := by
      rw [Real.log_pow]; norm_num
    have hrhs : (6 - 1 : ℝ) * Real.log (6 - 1) - (6 - 2) * Real.log (6 - 2) - 2 * Real.log 2 =
        Real.log ((5 : ℝ) ^ 5 / (4 ^ 4 * 2 ^ 2)) := by
      rw [Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow]
      norm_num
      ring
    rw [hlhs, hrhs]
    exact Real.log_le_log (by positivity) (by norm_num)
  have hAt8 : 8 * Real.log (601 / 500 : ℝ) ≤ fwG 8 := by
    unfold fwG
    have hlhs : 8 * Real.log (601 / 500 : ℝ) = Real.log ((601 / 500 : ℝ) ^ 8) := by
      rw [Real.log_pow]; norm_num
    have hrhs : (8 - 1 : ℝ) * Real.log (8 - 1) - (8 - 2) * Real.log (8 - 2) - 2 * Real.log 2 =
        Real.log ((7 : ℝ) ^ 7 / (6 ^ 6 * 2 ^ 2)) := by
      rw [Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow]
      norm_num
      ring
    rw [hlhs, hrhs]
    exact Real.log_le_log (by positivity) (by norm_num)
  set t : ℝ := (α - 6) / 2
  have ht0 : 0 ≤ t := by dsimp only [t]; linarith
  have ht1 : 0 ≤ 1 - t := by dsimp only [t]; linarith
  have hsum : (1 - t) + t = 1 := by ring
  have hcomb : (1 - t) * (6 : ℝ) + t * 8 = α := by dsimp only [t]; ring
  have hconc := fwG_concaveOn.2 (⟨le_refl 6, by norm_num⟩ : (6 : ℝ) ∈ Set.Icc 6 8)
    (⟨by norm_num, le_refl 8⟩ : (8 : ℝ) ∈ Set.Icc 6 8) ht1 ht0 hsum
  simp only [smul_eq_mul] at hconc
  rw [hcomb] at hconc
  calc
    α * Real.log (601 / 500 : ℝ)
        = (1 - t) * (6 * Real.log (601 / 500 : ℝ)) + t * (8 * Real.log (601 / 500 : ℝ)) := by
          dsimp only [t]; ring
    _ ≤ (1 - t) * fwG 6 + t * fwG 8 := by nlinarith only [hAt6, hAt8, ht0, ht1]
    _ ≤ fwG α := hconc

private lemma ratio_choose_lower {n p : ℕ} (hp : 1 ≤ p) (h6 : 6 * p ≤ n) (h8 : n ≤ 8 * p) :
    (601 / 500 : ℝ) ^ n / (Real.exp 2 * n) ≤
      (n.choose (2 * p - 1) : ℝ) / (n.choose (p - 1) : ℝ) := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp
  have hn_pos : (0 : ℝ) < n := by
    have : 1 ≤ n := by omega
    exact_mod_cast this
  have hchoose_pos1 : 0 < n.choose (2 * p - 1) := Nat.choose_pos (by omega)
  have hchoose_pos2 : 0 < n.choose (p - 1) := Nat.choose_pos (by omega)
  have hfac_eq :
      (n.choose (2 * p - 1) : ℝ) / (n.choose (p - 1) : ℝ) =
        ((p - 1).factorial : ℝ) * ((n - p + 1).factorial : ℝ) /
          (((2 * p - 1).factorial : ℝ) * ((n - 2 * p + 1).factorial : ℝ)) := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (show 2 * p - 1 ≤ n by omega)
    have h2 := Nat.choose_mul_factorial_mul_factorial (show p - 1 ≤ n by omega)
    have hs1 : n - (2 * p - 1) = n - 2 * p + 1 := by omega
    have hs2 : n - (p - 1) = n - p + 1 := by omega
    rw [hs1] at h1
    rw [hs2] at h2
    have h1R : (n.choose (2 * p - 1) : ℝ) * ((2 * p - 1).factorial : ℝ) *
        ((n - 2 * p + 1).factorial : ℝ) = (n.factorial : ℝ) := by
      exact_mod_cast h1
    have h2R : (n.choose (p - 1) : ℝ) * ((p - 1).factorial : ℝ) *
        ((n - p + 1).factorial : ℝ) = (n.factorial : ℝ) := by
      exact_mod_cast h2
    have hc2 : (n.choose (p - 1) : ℝ) ≠ 0 := by positivity
    have hf1 : ((2 * p - 1).factorial : ℝ) ≠ 0 := by positivity
    have hf2 : ((n - 2 * p + 1).factorial : ℝ) ≠ 0 := by positivity
    rw [div_eq_div_iff hc2 (mul_ne_zero hf1 hf2)]
    linarith only [h1R, h2R]
  have hshift :
      ((p.factorial : ℝ) * ((n - p).factorial : ℝ)) /
          (((2 * p).factorial : ℝ) * ((n - 2 * p).factorial : ℝ)) ≤
        ((p - 1).factorial : ℝ) * ((n - p + 1).factorial : ℝ) /
          (((2 * p - 1).factorial : ℝ) * ((n - 2 * p + 1).factorial : ℝ)) := by
    have hp_fac : (p.factorial : ℝ) = (p : ℝ) * ((p - 1).factorial : ℝ) := by
      have := Nat.mul_factorial_pred (by omega : p ≠ 0)
      exact_mod_cast this.symm
    have h2p_fac : ((2 * p).factorial : ℝ) = (2 * p : ℝ) * ((2 * p - 1).factorial : ℝ) := by
      have := Nat.mul_factorial_pred (by omega : 2 * p ≠ 0)
      exact_mod_cast this.symm
    have hnp_fac : ((n - p + 1).factorial : ℝ) =
        ((n - p + 1 : ℕ) : ℝ) * ((n - p).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ (n - p)
    have hn2p_fac : ((n - 2 * p + 1).factorial : ℝ) =
        ((n - 2 * p + 1 : ℕ) : ℝ) * ((n - 2 * p).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ (n - 2 * p)
    rw [hp_fac, h2p_fac, hnp_fac, hn2p_fac]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hcast1 : ((n - p + 1 : ℕ) : ℝ) = (n : ℝ) - p + 1 := by
      have : p ≤ n := by omega
      rw [Nat.cast_add, Nat.cast_sub this]; norm_num
    have hcast2 : ((n - 2 * p + 1 : ℕ) : ℝ) = (n : ℝ) - 2 * p + 1 := by
      have : 2 * p ≤ n := by omega
      rw [Nat.cast_add, Nat.cast_sub this, Nat.cast_mul]; norm_num
    rw [hcast1, hcast2]
    have hpos_prod : 0 ≤ (p : ℝ) * ((p - 1).factorial : ℝ) * ((n - p).factorial : ℝ) *
        ((2 * p - 1).factorial : ℝ) * ((n - 2 * p).factorial : ℝ) := by positivity
    have hineq : (n : ℝ) - 2 * p + 1 ≤ 2 * ((n : ℝ) - p + 1) := by
      have : (p : ℝ) ≥ 1 := by exact_mod_cast hp
      have : (n : ℝ) ≥ 6 * p := by exact_mod_cast h6
      linarith
    have hmul := mul_le_mul_of_nonneg_left hineq hpos_prod
    linarith only [hmul]
  rw [hfac_eq]
  refine le_trans ?_ hshift
  have hlog_lhs : Real.log ((601 / 500 : ℝ) ^ n / (Real.exp 2 * n)) =
      (n : ℝ) * Real.log (601 / 500 : ℝ) - 2 - Real.log n := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow,
      Real.log_mul (by positivity) hn_pos.ne', Real.log_exp]
    ring
  have hlog_rhs :
      Real.log (((p.factorial : ℝ) * ((n - p).factorial : ℝ)) /
          (((2 * p).factorial : ℝ) * ((n - 2 * p).factorial : ℝ))) =
        Real.log (p.factorial : ℝ) + Real.log ((n - p).factorial : ℝ) -
          Real.log ((2 * p).factorial : ℝ) - Real.log ((n - 2 * p).factorial : ℝ) := by
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
    ring
  rw [← Real.exp_log (by positivity : (0 : ℝ) < (601 / 500 : ℝ) ^ n / (Real.exp 2 * n)),
    ← Real.exp_log (by positivity :
      (0 : ℝ) < ((p.factorial : ℝ) * ((n - p).factorial : ℝ)) /
        (((2 * p).factorial : ℝ) * ((n - 2 * p).factorial : ℝ))),
    Real.exp_le_exp, hlog_lhs, hlog_rhs]
  have hs1 := log_factorial_ge p
  have hs2 := log_factorial_ge (n - p)
  have hs3 := log_factorial_le (2 * p)
  have hs4 := log_factorial_le (n - 2 * p)
  have hcast_np : ((n - p : ℕ) : ℝ) = (n : ℝ) - p := by
    rw [Nat.cast_sub (by omega)]
  have hcast_n2p : ((n - 2 * p : ℕ) : ℝ) = (n : ℝ) - 2 * p := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul]; norm_num
  have hcast_2p : ((2 * p : ℕ) : ℝ) = 2 * p := by
    rw [Nat.cast_mul]; norm_num
  rw [hcast_np] at hs2
  rw [hcast_2p] at hs3
  rw [hcast_n2p] at hs4
  set α : ℝ := (n : ℝ) / p
  have hα6 : 6 ≤ α := by
    rw [le_div_iff₀ hp_pos]; exact_mod_cast h6
  have hα8 : α ≤ 8 := by
    rw [div_le_iff₀ hp_pos]; exact_mod_cast h8
  have hfw := fwG_ge_linear hα6 hα8
  have hmain_id :
      (p : ℝ) * Real.log p + ((n : ℝ) - p) * Real.log ((n : ℝ) - p) -
        (2 * p : ℝ) * Real.log (2 * p) - ((n : ℝ) - 2 * p) * Real.log ((n : ℝ) - 2 * p) =
        (p : ℝ) * fwG α := by
    unfold fwG
    have hnp_eq : (n : ℝ) - p = (p : ℝ) * (α - 1) := by
      dsimp only [α]; field_simp [hp_pos.ne']
    have hn2p_eq : (n : ℝ) - 2 * p = (p : ℝ) * (α - 2) := by
      dsimp only [α]; field_simp [hp_pos.ne']
    rw [hnp_eq, hn2p_eq,
      Real.log_mul hp_pos.ne' (by linarith : α - 1 ≠ 0),
      Real.log_mul hp_pos.ne' (by linarith : α - 2 ≠ 0),
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hp_pos.ne']
    ring
  have hlin : (p : ℝ) * (α * Real.log (601 / 500 : ℝ)) = (n : ℝ) * Real.log (601 / 500 : ℝ) := by
    dsimp only [α]; field_simp [hp_pos.ne']
  have hlog2p : Real.log (2 * (p : ℝ)) ≤ Real.log n :=
    Real.log_le_log (by positivity) (by exact_mod_cast (show 2 * p ≤ n by omega))
  have hlogn2p : Real.log ((n : ℝ) - 2 * p) ≤ Real.log n :=
    Real.log_le_log (by
      have : (6 * p : ℝ) ≤ n := by exact_mod_cast h6
      linarith) (by linarith)
  have hpfw : (n : ℝ) * Real.log (601 / 500 : ℝ) ≤ (p : ℝ) * fwG α := by
    rw [← hlin]
    exact mul_le_mul_of_nonneg_left hfw hp_pos.le
  linarith only [hs1, hs2, hs3, hs4, hmain_id, hlog2p, hlogn2p, hpfw]

private lemma eventually_pow_1_2_le_colorable :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, (unitDistanceGraph n).Colorable k → (1.2 : ℝ) ^ n ≤ (k : ℝ) := by
  obtain ⟨X₀, hX₀⟩ := exists_prime_in_short_interval
  have hbase : (1 : ℝ) < 601 / 600 := by norm_num
  have htend : Tendsto (fun n : ℕ => (n : ℝ) / ((601 / 600 : ℝ) ^ n)) atTop (𝓝 0) := by
    simpa using tendsto_pow_const_div_const_pow_of_one_lt 1 hbase
  have hbound : ∀ᶠ n : ℕ in atTop, (n : ℝ) / ((601 / 600 : ℝ) ^ n) < 1 / Real.exp 2 :=
    htend.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hbound, eventually_ge_atTop (max 16 (Nat.ceil (8 * max X₀ 1)))] with n hn hnge
  intro k hc
  have hn16 : 16 ≤ n := (le_max_left _ _).trans hnge
  have hx_ge : X₀ ≤ (n : ℝ) / 8 := by
    have h1 : (Nat.ceil (8 * max X₀ 1) : ℝ) ≤ n := by
      exact_mod_cast (le_max_right _ _).trans hnge
    have h2 : 8 * max X₀ 1 ≤ (Nat.ceil (8 * max X₀ 1) : ℝ) := Nat.le_ceil _
    have h3 : X₀ ≤ max X₀ 1 := le_max_left _ _
    linarith
  obtain ⟨p, hp, hlt, hle⟩ := hX₀ ((n : ℝ) / 8) hx_ge
  have h6p : 6 * p ≤ n := by
    have h1 : (p : ℝ) ≤ 5 / 32 * n := by linarith
    have h2 : (6 * p : ℝ) ≤ n := by linarith
    exact_mod_cast h2
  have h8p : n ≤ 8 * p := by
    have h1 : (n : ℝ) < 8 * p := by linarith
    exact_mod_cast h1.le
  have hcomb := choose_le_mul_colorable (n := n) (p := p) (k := k) hp hc
  have hchoose_pos : (0 : ℝ) < n.choose (p - 1) := by
    exact_mod_cast Nat.choose_pos (show p - 1 ≤ n by omega)
  have hk_ge : (n.choose (2 * p - 1) : ℝ) / (n.choose (p - 1) : ℝ) ≤ k := by
    rw [div_le_iff₀ hchoose_pos]
    exact_mod_cast hcomb
  have hrat := ratio_choose_lower hp.one_le h6p h8p
  have hexp_ge : (1.2 : ℝ) ^ n ≤ (601 / 500 : ℝ) ^ n / (Real.exp 2 * n) := by
    have hn_pos : (0 : ℝ) < n := by positivity
    rw [le_div_iff₀ (by positivity)]
    have hmul : (1.2 : ℝ) * (601 / 600 : ℝ) = 601 / 500 := by norm_num
    rw [← hmul, mul_pow]
    have hne : (0 : ℝ) < (601 / 600 : ℝ) ^ n := by positivity
    have h1 : Real.exp 2 * n ≤ (601 / 600 : ℝ) ^ n := by
      rw [div_lt_div_iff₀ hne (by positivity)] at hn
      linarith
    have h12 : (0 : ℝ) ≤ (1.2 : ℝ) ^ n := by positivity
    exact mul_le_mul_of_nonneg_left h1 h12
  linarith

/-! ### Section 3: Exponential Upper Bound via Haar Volume Packing and Tychonoff Compactness -/

private lemma unitDistanceGraph_colorable_nine_pow (n : ℕ) :
    (unitDistanceGraph n).Colorable (9 ^ n) := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let Sep : Set (Set E) := {A | ∀ x ∈ A, ∀ y ∈ A, x ≠ y → (1 / 2 : ℝ) ≤ dist x y}
  have hchain : ∀ c ⊆ Sep, IsChain (· ⊆ ·) c → ∃ ub ∈ Sep, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hch
    refine ⟨⋃₀ c, ?_, fun s hs => Set.subset_sUnion_of_mem hs⟩
    intro x hx y hy hne
    rcases Set.mem_sUnion.mp hx with ⟨s₁, hs₁, hxs₁⟩
    rcases Set.mem_sUnion.mp hy with ⟨s₂, hs₂, hys₂⟩
    rcases hch.total hs₁ hs₂ with h12 | h21
    · exact hc hs₂ x (h12 hxs₁) y hys₂ hne
    · exact hc hs₁ x hxs₁ y (h21 hys₂) hne
  obtain ⟨X, hXsep, hXmax⟩ := zorn_subset Sep hchain
  have hcover : ∀ p : E, ∃ x : X, dist p x.1 < 1 / 2 := by
    intro p
    by_contra hno
    push Not at hno
    have hins : insert p X ∈ Sep := by
      intro x hx y hy hne
      rcases Set.mem_insert_iff.mp hx with rfl | hxX <;>
        rcases Set.mem_insert_iff.mp hy with rfl | hyX
      · exact absurd rfl hne
      · exact hno ⟨y, hyX⟩
      · rw [dist_comm]; exact hno ⟨x, hxX⟩
      · exact hXsep x hxX y hyX hne
    have hpX : p ∈ X := hXmax hins (Set.subset_insert p X) (Set.mem_insert p X)
    have := hno ⟨p, hpX⟩
    rw [dist_self] at this
    linarith
  let π : E → X := fun p => Classical.choose (hcover p)
  have hπ : ∀ p : E, dist p (π p).1 < 1 / 2 := fun p => Classical.choose_spec (hcover p)
  let H : SimpleGraph X :=
    { Adj := fun x y => x ≠ y ∧ dist x.1 y.1 < 2
      symm := ⟨fun _ _ ⟨hne, hd⟩ => ⟨hne.symm, by rwa [dist_comm]⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩ }
  have hhom : unitDistanceGraph n →g H :=
    { toFun := π
      map_rel' := by
        intro p q hpq
        have hp := hπ p
        have hq := hπ q
        refine ⟨?_, ?_⟩
        · intro heq
          have hd : dist p q ≤ dist p (π p).1 + dist (π q).1 q := by
            rw [heq]; exact dist_triangle p (π q).1 q
          rw [dist_comm (π q).1 q] at hd
          have h1 : dist p q = 1 := hpq
          linarith
        · calc
            dist (π p).1 (π q).1 ≤ dist (π p).1 p + dist p (π q).1 := dist_triangle _ _ _
            _ ≤ dist (π p).1 p + (dist p q + dist q (π q).1) := by
              linarith [dist_triangle p q (π q).1]
            _ = dist p (π p).1 + dist p q + dist q (π q).1 := by rw [dist_comm (π p).1 p]; ring
            _ < 1 / 2 + 1 + 1 / 2 := by
              have h1 : dist p q = 1 := hpq
              linarith
            _ = 2 := by norm_num }
  apply SimpleGraph.Colorable.of_hom hhom
  -- Uniform degree bound `< 9 ^ n` via Haar volume packing
  have hdeg : ∀ (x : X) (F : Finset X), (∀ y ∈ F, H.Adj x y) → F.card < 9 ^ n := by
    intro x F hF
    have hxF : x ∉ F := fun h => H.loopless.irrefl x (hF x h)
    set S : Finset X := insert x F
    have hScard : S.card = F.card + 1 := Finset.card_insert_of_notMem hxF
    have hdisj : (S : Set X).PairwiseDisjoint (fun y => Metric.ball y.1 (1 / 4 : ℝ)) := by
      intro y₁ _ y₂ _ hne
      change Disjoint _ _
      rw [Set.disjoint_left]
      intro z hz1 hz2
      rw [Metric.mem_ball] at hz1 hz2
      have hsep : (1 / 2 : ℝ) ≤ dist y₁.1 y₂.1 :=
        hXsep y₁.1 y₁.2 y₂.1 y₂.2 (fun h => hne (Subtype.ext h))
      have htri : dist y₁.1 y₂.1 ≤ dist y₁.1 z + dist z y₂.1 := dist_triangle _ _ _
      rw [dist_comm y₁.1 z] at htri
      linarith
    have hsub : (⋃ y ∈ S, Metric.ball y.1 (1 / 4 : ℝ)) ⊆ Metric.ball x.1 (9 / 4 : ℝ) := by
      intro z hz
      simp only [Set.mem_iUnion, Metric.mem_ball] at hz ⊢
      rcases hz with ⟨y, hyS, hzy⟩
      have hxy : dist y.1 x.1 < 2 := by
        rcases Finset.mem_insert.mp hyS with rfl | hyF
        · rw [dist_self]; norm_num
        · rw [dist_comm]; exact (hF y hyF).2
      linarith [dist_triangle z y.1 x.1]
    have hmeas : ∑ y ∈ S, MeasureTheory.volume (Metric.ball y.1 (1 / 4 : ℝ)) ≤
        MeasureTheory.volume (Metric.ball x.1 (9 / 4 : ℝ)) := by
      rw [← MeasureTheory.measure_biUnion_finset hdisj (fun y _ => Metric.isOpen_ball.measurableSet)]
      exact MeasureTheory.measure_mono hsub
    have hfinrank : Module.finrank ℝ E = n := finrank_euclideanSpace_fin
    have hball1 : ∀ y : X, MeasureTheory.volume (Metric.ball y.1 (1 / 4 : ℝ)) =
        ENNReal.ofReal ((1 / 4 : ℝ) ^ n) * MeasureTheory.volume (Metric.ball (0 : E) 1) := by
      intro y
      rw [MeasureTheory.Measure.addHaar_ball_of_pos _ _ (by norm_num : (0 : ℝ) < 1 / 4), hfinrank]
    have hball2 : MeasureTheory.volume (Metric.ball x.1 (9 / 4 : ℝ)) =
        ENNReal.ofReal ((9 / 4 : ℝ) ^ n) * MeasureTheory.volume (Metric.ball (0 : E) 1) := by
      rw [MeasureTheory.Measure.addHaar_ball_of_pos _ _ (by norm_num : (0 : ℝ) < 9 / 4), hfinrank]
    simp_rw [hball1] at hmeas
    rw [hball2, Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at hmeas
    have hvol_pos : 0 < MeasureTheory.volume (Metric.ball (0 : E) 1) :=
      Metric.isOpen_ball.measure_pos MeasureTheory.volume
        (Metric.nonempty_ball.mpr (by norm_num : (0 : ℝ) < 1))
    have hvol_neTop : MeasureTheory.volume (Metric.ball (0 : E) 1) ≠ ⊤ :=
      MeasureTheory.measure_ball_lt_top.ne
    have hvol_real_pos : 0 < (MeasureTheory.volume (Metric.ball (0 : E) 1)).toReal :=
      ENNReal.toReal_pos hvol_pos.ne' hvol_neTop
    have hreal :
        (((S.card : ENNReal) * ENNReal.ofReal ((1 / 4 : ℝ) ^ n)) *
            MeasureTheory.volume (Metric.ball (0 : E) 1)).toReal ≤
          (ENNReal.ofReal ((9 / 4 : ℝ) ^ n) *
            MeasureTheory.volume (Metric.ball (0 : E) 1)).toReal :=
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvol_neTop) hmeas
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ n),
      ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ (9 / 4 : ℝ) ^ n)] at hreal
    have hcancel1 : (S.card : ℝ) * (1 / 4 : ℝ) ^ n ≤ (9 / 4 : ℝ) ^ n :=
      le_of_mul_le_mul_right hreal hvol_real_pos
    have h94 : (9 / 4 : ℝ) ^ n = (9 : ℝ) ^ n * (1 / 4 : ℝ) ^ n := by
      rw [← mul_pow]; norm_num
    rw [h94] at hcancel1
    have hS_real : (S.card : ℝ) ≤ (9 : ℝ) ^ n :=
      le_of_mul_le_mul_right hcancel1 (by positivity : (0 : ℝ) < (1 / 4 : ℝ) ^ n)
    have hS_nat : S.card ≤ 9 ^ n := by exact_mod_cast hS_real
    omega
  -- Every finite subset of `X` is greedily `(9 ^ n)`-colorable
  have hfin : ∀ S : Finset X, ∃ c : X → Fin (9 ^ n),
      ∀ x ∈ S, ∀ y ∈ S, H.Adj x y → c x ≠ c y := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨fun _ => ⟨0, by positivity⟩, fun _ hx => by simp at hx⟩
    | @insert a S ha ih =>
      obtain ⟨c, hc⟩ := ih
      set N : Finset X := S.filter (H.Adj a)
      have hNlt : N.card < 9 ^ n := hdeg a N (fun y hy => (Finset.mem_filter.mp hy).2)
      have himg : (N.image c).card < (Finset.univ : Finset (Fin (9 ^ n))).card := by
        calc (N.image c).card ≤ N.card := Finset.card_image_le
          _ < 9 ^ n := hNlt
          _ = (Finset.univ : Finset (Fin (9 ^ n))).card := by simp
      obtain ⟨col, _, hcol⟩ := Finset.exists_mem_notMem_of_card_lt_card himg
      refine ⟨Function.update c a col, fun x hx y hy hxy => ?_⟩
      rcases Finset.mem_insert.mp hx with hxa | hxS <;>
        rcases Finset.mem_insert.mp hy with hya | hyS
      · rw [hxa, hya] at hxy
        exact absurd hxy (H.loopless.irrefl a)
      · have hyne : y ≠ a := fun h => ha (h ▸ hyS)
        rw [hxa, Function.update_self, Function.update_of_ne hyne]
        intro heq
        rw [hxa] at hxy
        exact hcol (Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hyS, hxy⟩, heq.symm⟩)
      · have hxne : x ≠ a := fun h => ha (h ▸ hxS)
        rw [hya, Function.update_self, Function.update_of_ne hxne]
        intro heq
        rw [hya] at hxy
        exact hcol (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxS, H.symm.symm x a hxy⟩, heq⟩)
      · have hxne : x ≠ a := fun h => ha (h ▸ hxS)
        have hyne : y ≠ a := fun h => ha (h ▸ hyS)
        rw [Function.update_of_ne hxne, Function.update_of_ne hyne]
        exact hc x hxS y hyS hxy
  -- Tychonoff compactness lifts finite colorability to `H`
  let _ : TopologicalSpace (Fin (9 ^ n)) := ⊥
  have _ : DiscreteTopology (Fin (9 ^ n)) := ⟨rfl⟩
  let Edge := {e : X × X // H.Adj e.1 e.2}
  let K : Edge → Set (X → Fin (9 ^ n)) := fun e => {c | c e.1.1 ≠ c e.1.2}
  have hKclosed : ∀ e : Edge, IsClosed (K e) := by
    intro e
    have hcont : Continuous (fun c : X → Fin (9 ^ n) => (c e.1.1, c e.1.2)) :=
      (continuous_apply e.1.1).prodMk (continuous_apply e.1.2)
    have hdisc : IsClosed {p : Fin (9 ^ n) × Fin (9 ^ n) | p.1 ≠ p.2} := isClosed_discrete _
    exact hdisc.preimage hcont
  have hne_inter : (⋂ e : Edge, K e).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hdisj : Disjoint (Set.univ : Set (X → Fin (9 ^ n))) (⋂ e : Edge, K e) := by
      rw [hemp]; exact Set.disjoint_empty _
    obtain ⟨u, hu⟩ := (isCompact_univ.elim_finite_subfamily_closed K hKclosed) hdisj
    set S : Finset X := u.biUnion (fun e => {e.1.1, e.1.2})
    obtain ⟨c, hc⟩ := hfin S
    have hcmem : c ∈ ⋂ e ∈ u, K e := by
      simp only [Set.mem_iInter]
      intro e he
      have h1 : e.1.1 ∈ S := Finset.mem_biUnion.mpr ⟨e, he, by simp⟩
      have h2 : e.1.2 ∈ S := Finset.mem_biUnion.mpr ⟨e, he, by simp⟩
      exact hc e.1.1 h1 e.1.2 h2 e.2
    exact Set.disjoint_left.mp hu (Set.mem_univ c) hcmem
  obtain ⟨c, hc⟩ := hne_inter
  refine ⟨SimpleGraph.Coloring.mk c ?_⟩
  intro x y hxy
  exact Set.mem_iInter.mp hc ⟨(x, y), hxy⟩

/-! ### Section 4: Main Theorems -/

theorem erdos_704.variants.frankl_wilson :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      ∀ k : ℕ, (unitDistanceGraph n).Colorable k → (1 - ε) * 1.2 ^ n ≤ (k : ℝ) := by
  intro ε hε
  filter_upwards [eventually_pow_1_2_le_colorable] with n hn k hk
  have h12 : (0 : ℝ) ≤ (1.2 : ℝ) ^ n := by positivity
  have hle : (1 - ε) * (1.2 : ℝ) ^ n ≤ (1.2 : ℝ) ^ n := by nlinarith only [hε, h12]
  exact hle.trans (hn k hk)

theorem erdos_704.parts.i :
    (∃ c > (1 : ℝ), ∀ᶠ n : ℕ in atTop,
      ∀ k : ℕ, (unitDistanceGraph n).Colorable k → c ^ n ≤ (k : ℝ)) ∧
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      ∃ k : ℕ, (unitDistanceGraph n).Colorable k ∧ (k : ℝ) ≤ C ^ n := by
  refine ⟨⟨1.2, by norm_num, eventually_pow_1_2_le_colorable⟩, ⟨9, ?_⟩⟩
  filter_upwards with n
  exact ⟨9 ^ n, unitDistanceGraph_colorable_nine_pow n, by norm_cast⟩

end Erdos704
