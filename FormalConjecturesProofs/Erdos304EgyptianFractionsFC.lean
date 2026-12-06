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

open Asymptotics Filter

namespace Erdos304

/--
The set of `k` for which `a / b` can be expressed as a sum of `k` distinct unit fractions.
-/
def unitFractionExpressible (a b : ℕ) : Set ℕ :=
  {k | ∃ s : Finset ℕ, s.card = k ∧ (∀ n ∈ s, n > 1) ∧ (a / b : ℚ) = ∑ n ∈ s, (n : ℚ)⁻¹}

/-- Let $$N(a, b)$$, denoted here by `smallestCollection a b` be the minimal k such that there
exist integers $1 < n_1 < n_2 < \dots < n_k$ with
$$\frac{a}{b} = \sum_{i=1}^k \frac{1}{n_i}$$ -/
noncomputable def smallestCollection (a b : ℕ) : ℕ := sInf (unitFractionExpressible a b)

/-- Write $$N(b) = max_{1 \leq a < b} N(a, b)$$. -/
noncomputable def smallestCollectionTo (b : ℕ) : ℕ :=
  sSup {smallestCollection a b | a ∈ Finset.Ico 1 b}

/-! ### Elementary Vose-style practical number construction -/

/-- Triangular numbers `tri n = n * (n + 1) / 2`. -/
private def tri : ℕ → ℕ
  | 0 => 0
  | n + 1 => tri n + (n + 1)

private lemma tri_mono {a b : ℕ} (h : a ≤ b) : tri a ≤ tri b := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (Nat.le_add_right _ _)

private lemma tri_le_sq : ∀ n : ℕ, tri n ≤ n * n
  | 0 => le_rfl
  | n + 1 => by
    have ih := tri_le_sq n
    simp only [tri]
    nlinarith

/-- Odd product `oddProd s = ∏_{j=1}^s (2^j + 1)`. -/
private def oddProd : ℕ → ℕ
  | 0 => 1
  | s + 1 => oddProd s * (2 ^ (s + 1) + 1)

private lemma oddProd_pos : ∀ s : ℕ, 0 < oddProd s
  | 0 => by decide
  | s + 1 => Nat.mul_pos (oddProd_pos s) (Nat.succ_pos _)

private lemma oddProd_dvd_of_le {t s : ℕ} (h : t ≤ s) : oddProd t ∣ oddProd s := by
  induction h with
  | refl => exact dvd_refl _
  | step _ ih => exact ih.trans (dvd_mul_right _ _)

private lemma oddProd_mul_le : ∀ s : ℕ, 1 ≤ s →
    oddProd s * (2 ^ (s - 1) + 1) ≤ 4 * 2 ^ tri s * 2 ^ (s - 1)
  | 0, h => by omega
  | 1, _ => by decide
  | s + 1, _ => by
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · decide
    · have ih := oddProd_mul_le s hs
      have hp : 1 ≤ 2 ^ (s - 1) := Nat.one_le_pow _ _ (by decide)
      have h2s : 2 ^ s = 2 * 2 ^ (s - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hs, pow_succ']
      have h2s1 : 2 ^ (s + 1) = 4 * 2 ^ (s - 1) := by
        rw [pow_succ', h2s]; ring
      have h2s2 : 2 ^ (s + 2) = 8 * 2 ^ (s - 1) := by
        rw [pow_succ', h2s1]; ring
      have hstep : (2 ^ (s + 1) + 1) * (2 ^ s + 1) ≤ 2 ^ (s + 2) * (2 ^ (s - 1) + 1) := by
        rw [h2s, h2s1, h2s2]; nlinarith
      have hpow : 2 ^ (s - 1) * 2 ^ (s + 2) = 2 ^ (s + 1) * 2 ^ s := by
        rw [← pow_add, ← pow_add]
        congr 1
        omega
      calc oddProd (s + 1) * (2 ^ s + 1)
          = oddProd s * ((2 ^ (s + 1) + 1) * (2 ^ s + 1)) := by
            simp only [oddProd]; ring
        _ ≤ oddProd s * (2 ^ (s + 2) * (2 ^ (s - 1) + 1)) := Nat.mul_le_mul_left _ hstep
        _ = (oddProd s * (2 ^ (s - 1) + 1)) * 2 ^ (s + 2) := by ring
        _ ≤ (4 * 2 ^ tri s * 2 ^ (s - 1)) * 2 ^ (s + 2) := Nat.mul_le_mul_right _ ih
        _ = 4 * 2 ^ tri s * (2 ^ (s - 1) * 2 ^ (s + 2)) := by ring
        _ = 4 * 2 ^ tri s * (2 ^ (s + 1) * 2 ^ s) := by rw [hpow]
        _ = 4 * 2 ^ tri (s + 1) * 2 ^ s := by
            simp only [tri, pow_add]; ring

private lemma oddProd_le (s : ℕ) (hs : 1 ≤ s) : oddProd s ≤ 4 * 2 ^ tri s := by
  have h := oddProd_mul_le s hs
  have hpos : 0 < 2 ^ (s - 1) := by positivity
  have h1 : oddProd s * 2 ^ (s - 1) ≤ oddProd s * (2 ^ (s - 1) + 1) :=
    Nat.mul_le_mul_left _ (Nat.le_succ _)
  exact Nat.le_of_mul_le_mul_right (h1.trans h) hpos

/-- For any `x ∈ [1, 2]` and `t : ℕ`, there is a divisor `d` of `2 ^ tri t * oddProd t`
approximating `x * 2 ^ tri t` from below within relative factor `1 + 2⁻ᵗ`. -/
private lemma exists_dyadic_prod_le : ∀ (t : ℕ) (x : ℚ), 1 ≤ x → x ≤ 2 →
    ∃ d : ℕ, d ∣ 2 ^ tri t * oddProd t ∧
      (d : ℚ) ≤ x * (2 ^ tri t : ℚ) ∧
      x * (2 ^ tri t : ℚ) ≤ (d : ℚ) * (1 + (2 ^ t : ℚ)⁻¹)
  | 0, x, hx1, hx2 => by
    refine ⟨1, one_dvd _, ?_, ?_⟩ <;> simp [tri] <;> linarith
  | t + 1, x, hx1, hx2 => by
    obtain ⟨d, hd, hlo, hhi⟩ := exists_dyadic_prod_le t x hx1 hx2
    have htarget : 2 ^ tri (t + 1) * oddProd (t + 1) =
        (2 ^ tri t * oddProd t) * (2 ^ (t + 1) * (2 ^ (t + 1) + 1)) := by
      simp only [tri, oddProd, pow_add]; ring
    have hpow_pos : (0 : ℚ) < (2 ^ (t + 1) : ℚ) := by positivity
    have hd_nonneg : (0 : ℚ) ≤ (d : ℚ) := Nat.cast_nonneg d
    by_cases hcmp : (d : ℚ) * ((2 ^ (t + 1) : ℚ) + 1) ≤ x * (2 ^ tri (t + 1) : ℚ)
    · refine ⟨d * (2 ^ (t + 1) + 1), ?_, ?_, ?_⟩
      · rw [htarget]
        exact mul_dvd_mul hd (dvd_mul_left _ _)
      · push_cast; exact hcmp
      · have hmul : x * (2 ^ tri (t + 1) : ℚ) ≤
            (d : ℚ) * (1 + (2 ^ t : ℚ)⁻¹) * (2 ^ (t + 1) : ℚ) := by
          have := mul_le_mul_of_nonneg_right hhi hpow_pos.le
          simpa only [tri, pow_add, mul_assoc] using this
        have hstep : (1 + (2 ^ t : ℚ)⁻¹) * (2 ^ (t + 1) : ℚ) ≤
            ((2 ^ (t + 1) : ℚ) + 1) * (1 + (2 ^ (t + 1) : ℚ)⁻¹) := by
          have h2t : (2 ^ t : ℚ) ≠ 0 := by positivity
          have h2t1 : (2 ^ (t + 1) : ℚ) ≠ 0 := by positivity
          have hinv_nonneg : (0 : ℚ) ≤ (2 ^ (t + 1) : ℚ)⁻¹ := by positivity
          have hlhs : (1 + (2 ^ t : ℚ)⁻¹) * (2 ^ (t + 1) : ℚ) = (2 ^ (t + 1) : ℚ) + 2 := by
            rw [pow_succ]
            field_simp
          have hrhs : ((2 ^ (t + 1) : ℚ) + 1) * (1 + (2 ^ (t + 1) : ℚ)⁻¹) =
              (2 ^ (t + 1) : ℚ) + 2 + (2 ^ (t + 1) : ℚ)⁻¹ := by
            field_simp
            ring
          linarith
        push_cast
        calc x * (2 ^ tri (t + 1) : ℚ)
            ≤ (d : ℚ) * ((1 + (2 ^ t : ℚ)⁻¹) * (2 ^ (t + 1) : ℚ)) := by linarith
          _ ≤ (d : ℚ) * (((2 ^ (t + 1) : ℚ) + 1) * (1 + (2 ^ (t + 1) : ℚ)⁻¹)) :=
              mul_le_mul_of_nonneg_left hstep hd_nonneg
          _ = (d : ℚ) * ((2 ^ (t + 1) : ℚ) + 1) * (1 + (2 ^ (t + 1) : ℚ)⁻¹) := by ring
    · push Not at hcmp
      refine ⟨d * 2 ^ (t + 1), ?_, ?_, ?_⟩
      · rw [htarget]
        exact mul_dvd_mul hd (dvd_mul_right _ _)
      · push_cast
        have := mul_le_mul_of_nonneg_right hlo hpow_pos.le
        simpa only [tri, pow_add, mul_assoc] using this
      · have heq : ((d * 2 ^ (t + 1) : ℕ) : ℚ) * (1 + (2 ^ (t + 1) : ℚ)⁻¹) =
            (d : ℚ) * ((2 ^ (t + 1) : ℚ) + 1) := by
          have h2t1 : (2 ^ (t + 1) : ℚ) ≠ 0 := by positivity
          push_cast
          field_simp
        linarith

/-- Upper approximation counterpart of `exists_dyadic_prod_le`. -/
private lemma exists_dyadic_prod_ge (t : ℕ) (y : ℚ) (hy1 : 1 ≤ y) (hy2 : y ≤ 2) :
    ∃ d : ℕ, d ∣ 2 ^ (tri t + 1) * oddProd t ∧
      y * (2 ^ tri t : ℚ) ≤ (d : ℚ) ∧
      (d : ℚ) ≤ y * (2 ^ tri t : ℚ) * (1 + (2 ^ t : ℚ)⁻¹) := by
  have hfac_pos : (0 : ℚ) < 1 + (2 ^ t : ℚ)⁻¹ := by positivity
  by_cases hbig : 2 ≤ y * (1 + (2 ^ t : ℚ)⁻¹)
  · refine ⟨2 ^ (tri t + 1), dvd_mul_right _ _, ?_, ?_⟩
    · have hpow : (0 : ℚ) ≤ (2 ^ tri t : ℚ) := by positivity
      have := mul_le_mul_of_nonneg_right hy2 hpow
      push_cast
      rw [pow_succ]
      linarith
    · have hpow : (0 : ℚ) ≤ (2 ^ tri t : ℚ) := by positivity
      have := mul_le_mul_of_nonneg_right hbig hpow
      push_cast
      rw [pow_succ]
      linarith
  · push Not at hbig
    have hx1 : 1 ≤ y * (1 + (2 ^ t : ℚ)⁻¹) := by
      have h1 : (1 : ℚ) ≤ 1 + (2 ^ t : ℚ)⁻¹ := by
        have : (0 : ℚ) ≤ (2 ^ t : ℚ)⁻¹ := by positivity
        linarith
      nlinarith
    obtain ⟨d, hd, hlo, hhi⟩ := exists_dyadic_prod_le t (y * (1 + (2 ^ t : ℚ)⁻¹)) hx1 hbig.le
    refine ⟨d, ?_, ?_, ?_⟩
    · have h2 : 2 ^ tri t ∣ 2 ^ (tri t + 1) := pow_dvd_pow 2 (Nat.le_succ _)
      exact hd.trans (mul_dvd_mul_right h2 _)
    · have hhi' : (y * (2 ^ tri t : ℚ)) * (1 + (2 ^ t : ℚ)⁻¹) ≤ (d : ℚ) * (1 + (2 ^ t : ℚ)⁻¹) := by
        linarith
      exact le_of_mul_le_mul_right hhi' hfac_pos
    · linarith

/-- `DivSumBound N k m` asserts that `m` is a sum of at most `k` distinct divisors of `N`. -/
private def DivSumBound (N k m : ℕ) : Prop :=
  ∃ D : Finset ℕ, D.card ≤ k ∧ (∀ d ∈ D, d ∣ N) ∧ m = ∑ d ∈ D, d

private lemma divSumBound_mono {N k₁ k₂ m : ℕ} (h : k₁ ≤ k₂) (hm : DivSumBound N k₁ m) :
    DivSumBound N k₂ m := by
  obtain ⟨D, hc, hd, hs⟩ := hm
  exact ⟨D, hc.trans h, hd, hs⟩

private lemma divSumBound_zero (N k : ℕ) : DivSumBound N k 0 :=
  ⟨∅, Nat.zero_le _, by simp, by simp⟩

private lemma divSumBound_one (N k : ℕ) (hk : 1 ≤ k) : DivSumBound N k 1 :=
  ⟨{1}, by simpa using hk, by simp, by simp⟩

/-- Greedy step preserving distinctness: if `d ∣ N` satisfies `d ≤ m` and `m - d < d`,
then `d` cannot appear in any divisor-sum representation of `m - d`. -/
private lemma divSumBound_step {N k m d : ℕ}
    (hd : d ∣ N) (hdm : d ≤ m) (hlt : m - d < d) (hrem : DivSumBound N k (m - d)) :
    DivSumBound N (k + 1) m := by
  obtain ⟨D, hcard, hdvd, hsum⟩ := hrem
  have hnotmem : d ∉ D := by
    intro hmem
    have hle : d ≤ ∑ x ∈ D, x := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hmem
    omega
  refine ⟨insert d D, ?_, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hnotmem]; omega
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hd
    · exact hdvd x hx'
  · rw [Finset.sum_insert hnotmem, ← hsum]; omega

/-- The explicit Vose practical-number sequence `voseN s = 2^(s² + s + 3) * ∏_{j=1}^s (2^j + 1)`. -/
private def voseN (s : ℕ) : ℕ := 2 ^ (s * s + s + 3) * oddProd s

private lemma voseN_pos (s : ℕ) : 0 < voseN s :=
  Nat.mul_pos (by positivity) (oddProd_pos s)

private lemma two_pow_sq_le_voseN (s : ℕ) : 2 ^ (s * s) ≤ voseN s := by
  have h1 : 2 ^ (s * s) ≤ 2 ^ (s * s + s + 3) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : 1 ≤ oddProd s := oddProd_pos s
  calc 2 ^ (s * s) ≤ 2 ^ (s * s + s + 3) := h1
    _ = 2 ^ (s * s + s + 3) * 1 := (Nat.mul_one _).symm
    _ ≤ 2 ^ (s * s + s + 3) * oddProd s := Nat.mul_le_mul_left _ h2

/-- Phase 2 shrinking step: for `2^(tri t) ≤ m < 2^(s² + s + 3)`, there is a divisor
`d ∣ voseN s` with `d ≤ m`, `m - d < d`, and `2^t * (m - d) ≤ m`. -/
private lemma shrink_phase2 {s t m : ℕ} (ht1 : 1 ≤ t) (hts : t ≤ s)
    (hlo : 2 ^ tri t ≤ m) (hhi : m < 2 ^ (s * s + s + 3)) :
    ∃ d : ℕ, d ∣ voseN s ∧ d ≤ m ∧ m - d < d ∧ 2 ^ t * (m - d) ≤ m := by
  have hm_pos : 0 < m := lt_of_lt_of_le (by positivity) hlo
  set L : ℕ := Nat.log 2 m
  have hL_ge : tri t ≤ L := (Nat.le_log_iff_pow_le (by decide) hm_pos.ne').mpr hlo
  have hL_lt : L < s * s + s + 3 := (Nat.log_lt_iff_lt_pow (by decide) hm_pos.ne').mpr hhi
  set e : ℕ := L - tri t
  have heL : e + tri t = L := Nat.sub_add_cancel hL_ge
  have hpow_le : 2 ^ L ≤ m := Nat.pow_log_le_self 2 hm_pos.ne'
  have hlt_pow : m < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide) m
  have h2L_pos : (0 : ℚ) < (2 ^ L : ℚ) := by positivity
  set x : ℚ := (m : ℚ) / (2 ^ L : ℚ)
  have hx1 : 1 ≤ x := by
    rw [le_div_iff₀ h2L_pos, one_mul]
    exact_mod_cast hpow_le
  have hx2 : x ≤ 2 := by
    rw [div_le_iff₀ h2L_pos]
    have : m ≤ 2 ^ (L + 1) := hlt_pow.le
    have hcast : (m : ℚ) ≤ (2 ^ (L + 1) : ℚ) := by exact_mod_cast this
    rw [pow_succ'] at hcast
    linarith
  obtain ⟨d₀, hd₀, hle₀, hge₀⟩ := exists_dyadic_prod_le t x hx1 hx2
  set d : ℕ := 2 ^ e * d₀
  have hd_dvd : d ∣ voseN s := by
    have hdvd1 : d ∣ 2 ^ e * (2 ^ tri t * oddProd t) := mul_dvd_mul_left _ hd₀
    have hdvd2 : 2 ^ e * (2 ^ tri t * oddProd t) ∣ voseN s := by
      have : 2 ^ e * (2 ^ tri t * oddProd t) = 2 ^ L * oddProd t := by
        rw [← mul_assoc, ← pow_add, heL]
      rw [this, voseN]
      exact mul_dvd_mul (pow_dvd_pow 2 hL_lt.le) (oddProd_dvd_of_le hts)
    exact hdvd1.trans hdvd2
  have hscale : (2 ^ e : ℚ) * (x * (2 ^ tri t : ℚ)) = (m : ℚ) := by
    have h2L_ne : (2 ^ L : ℚ) ≠ 0 := h2L_pos.ne'
    simp only [x]
    rw [← heL, pow_add] at h2L_ne ⊢
    field_simp
  have h2e_nonneg : (0 : ℚ) ≤ (2 ^ e : ℚ) := by positivity
  have hdm_q : (d : ℚ) ≤ (m : ℚ) := by
    have h := mul_le_mul_of_nonneg_left hle₀ h2e_nonneg
    push_cast [d]
    linarith
  have hdm : d ≤ m := by exact_mod_cast hdm_q
  have hup_q : (m : ℚ) ≤ (d : ℚ) * (1 + (2 ^ t : ℚ)⁻¹) := by
    have h := mul_le_mul_of_nonneg_left hge₀ h2e_nonneg
    rw [hscale, ← mul_assoc] at h
    push_cast [d]
    exact h
  have h2t_pos : (0 : ℚ) < (2 ^ t : ℚ) := by positivity
  have hsub_q : ((2 ^ t * (m - d) : ℕ) : ℚ) ≤ (d : ℚ) := by
    rw [Nat.cast_mul, Nat.cast_sub hdm]
    have hsub : (m : ℚ) - (d : ℚ) ≤ (d : ℚ) * (2 ^ t : ℚ)⁻¹ := by linarith
    have hmul := mul_le_mul_of_nonneg_left hsub h2t_pos.le
    have hcancel : (2 ^ t : ℚ) * ((d : ℚ) * (2 ^ t : ℚ)⁻¹) = (d : ℚ) := by field_simp
    push_cast at hmul hcancel ⊢
    linarith
  have hsub : 2 ^ t * (m - d) ≤ d := by exact_mod_cast hsub_q
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (voseN_pos s)
  have h2le : 2 ≤ 2 ^ t := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) ht1
  have hlt : m - d < d := by
    have : 2 * (m - d) ≤ d := (Nat.mul_le_mul_right _ h2le).trans hsub
    omega
  exact ⟨d, hd_dvd, hdm, hlt, hsub.trans hdm⟩

/-- Phase 1 shrinking step: for `oddProd s < m` and `2^(tri t) * m ≤ voseN s`,
there is a divisor `d ∣ voseN s` with `d ≤ m`, `m - d < d`, and `2^t * (m - d) ≤ m`. -/
private lemma shrink_phase1 {s t m : ℕ} (ht1 : 1 ≤ t) (hts : t ≤ s)
    (hm_gt : oddProd s < m) (hcap : 2 ^ tri t * m ≤ voseN s) :
    ∃ d : ℕ, d ∣ voseN s ∧ d ≤ m ∧ m - d < d ∧ 2 ^ t * (m - d) ≤ m := by
  have hm_pos : 0 < m := lt_of_le_of_lt (Nat.zero_le _) hm_gt
  set q : ℕ := voseN s / m
  have hq_ge : 2 ^ tri t ≤ q := (Nat.le_div_iff_mul_le hm_pos).mpr hcap
  have hq_pos : 0 < q := lt_of_lt_of_le (by positivity) hq_ge
  have hq_lt : q < 2 ^ (s * s + s + 3) := by
    rw [Nat.div_lt_iff_lt_mul hm_pos]
    unfold voseN
    exact Nat.mul_lt_mul_of_pos_left hm_gt (by positivity)
  set L : ℕ := Nat.log 2 q
  have hL_ge : tri t ≤ L := (Nat.le_log_iff_pow_le (by decide) hq_pos.ne').mpr hq_ge
  have hL_lt : L < s * s + s + 3 := (Nat.log_lt_iff_lt_pow (by decide) hq_pos.ne').mpr hq_lt
  set e : ℕ := L - tri t
  have heL : e + tri t = L := Nat.sub_add_cancel hL_ge
  have hpow_le_q : 2 ^ L ≤ q := Nat.pow_log_le_self 2 hq_pos.ne'
  have hq_lt_pow : q < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide) q
  have h2L_pos : (0 : ℚ) < (2 ^ L : ℚ) := by positivity
  have hm_qpos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm_pos
  set z : ℚ := (voseN s : ℚ) / (m : ℚ)
  set y : ℚ := z / (2 ^ L : ℚ)
  have hz_ge : (2 ^ L : ℚ) ≤ z := by
    rw [le_div_iff₀ hm_qpos]
    have h1 : 2 ^ L * m ≤ q * m := Nat.mul_le_mul_right m hpow_le_q
    have h2 : q * m ≤ voseN s := Nat.div_mul_le_self (voseN s) m
    exact_mod_cast h1.trans h2
  have hz_le : z ≤ 2 * (2 ^ L : ℚ) := by
    rw [div_le_iff₀ hm_qpos]
    have h1 : voseN s < (q + 1) * m := by
      have hdm : m * q + voseN s % m = voseN s := Nat.div_add_mod (voseN s) m
      have hmod := Nat.mod_lt (voseN s) hm_pos
      nlinarith
    have h2 : q + 1 ≤ 2 ^ (L + 1) := hq_lt_pow
    have h3 : voseN s ≤ 2 ^ (L + 1) * m := le_trans h1.le (Nat.mul_le_mul_right m h2)
    have hcast : (voseN s : ℚ) ≤ (2 ^ (L + 1) : ℚ) * (m : ℚ) := by exact_mod_cast h3
    rw [pow_succ'] at hcast
    linarith
  have hy1 : 1 ≤ y := by
    rw [le_div_iff₀ h2L_pos, one_mul]; exact hz_ge
  have hy2 : y ≤ 2 := by
    rw [div_le_iff₀ h2L_pos]; exact hz_le
  obtain ⟨u₀, hu₀, hlo₀, hhi₀⟩ := exists_dyadic_prod_ge t y hy1 hy2
  set u : ℕ := 2 ^ e * u₀
  have hu_dvd : u ∣ voseN s := by
    have h1 : u ∣ 2 ^ e * (2 ^ (tri t + 1) * oddProd t) := mul_dvd_mul_left _ hu₀
    have h2 : 2 ^ e * (2 ^ (tri t + 1) * oddProd t) = 2 ^ (L + 1) * oddProd t := by
      rw [← mul_assoc, ← pow_add]
      have : e + (tri t + 1) = L + 1 := by omega
      rw [this]
    rw [h2] at h1
    exact h1.trans (mul_dvd_mul (pow_dvd_pow 2 hL_lt) (oddProd_dvd_of_le hts))
  have hu_pos : 0 < u := Nat.pos_of_dvd_of_pos hu_dvd (voseN_pos s)
  have hu_qpos : (0 : ℚ) < (u : ℚ) := by exact_mod_cast hu_pos
  set d : ℕ := voseN s / u
  have hdu : d * u = voseN s := Nat.div_mul_cancel hu_dvd
  have hd_dvd : d ∣ voseN s := ⟨u, hdu.symm⟩
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (voseN_pos s)
  have h2e_nonneg : (0 : ℚ) ≤ (2 ^ e : ℚ) := by positivity
  have hscale : (2 ^ e : ℚ) * (y * (2 ^ tri t : ℚ)) = z := by
    have h2L_ne : (2 ^ L : ℚ) ≠ 0 := h2L_pos.ne'
    simp only [y]
    rw [← heL, pow_add] at h2L_ne ⊢
    field_simp
  have hz_le_u : z ≤ (u : ℚ) := by
    have h := mul_le_mul_of_nonneg_left hlo₀ h2e_nonneg
    push_cast [u]
    linarith
  have hu_le_z : (u : ℚ) ≤ z * (1 + (2 ^ t : ℚ)⁻¹) := by
    have h := mul_le_mul_of_nonneg_left hhi₀ h2e_nonneg
    rw [← mul_assoc, hscale] at h
    push_cast [u]
    exact h
  have hdu_q : (d : ℚ) * (u : ℚ) = (voseN s : ℚ) := by exact_mod_cast hdu
  have hdm_q : (d : ℚ) ≤ (m : ℚ) := by
    have h1 : (voseN s : ℚ) ≤ (u : ℚ) * (m : ℚ) := by
      have := (div_le_iff₀ hm_qpos).mp hz_le_u
      linarith
    have h2 : (d : ℚ) * (u : ℚ) ≤ (m : ℚ) * (u : ℚ) := by linarith
    exact le_of_mul_le_mul_right h2 hu_qpos
  have hdm : d ≤ m := by exact_mod_cast hdm_q
  have hm_le_d : (m : ℚ) ≤ (d : ℚ) * (1 + (2 ^ t : ℚ)⁻¹) := by
    have h1 : (u : ℚ) * (m : ℚ) ≤ (voseN s : ℚ) * (1 + (2 ^ t : ℚ)⁻¹) := by
      have := mul_le_mul_of_nonneg_right hu_le_z hm_qpos.le
      have hzm : z * (1 + (2 ^ t : ℚ)⁻¹) * (m : ℚ) = (voseN s : ℚ) * (1 + (2 ^ t : ℚ)⁻¹) := by
        simp only [z]
        field_simp
      linarith
    have h2 : (m : ℚ) * (u : ℚ) ≤ (d : ℚ) * (1 + (2 ^ t : ℚ)⁻¹) * (u : ℚ) := by
      nlinarith
    exact le_of_mul_le_mul_right h2 hu_qpos
  have h2t_pos : (0 : ℚ) < (2 ^ t : ℚ) := by positivity
  have hsub_q : ((2 ^ t * (m - d) : ℕ) : ℚ) ≤ (d : ℚ) := by
    rw [Nat.cast_mul, Nat.cast_sub hdm]
    have hsub : (m : ℚ) - (d : ℚ) ≤ (d : ℚ) * (2 ^ t : ℚ)⁻¹ := by linarith
    have hmul := mul_le_mul_of_nonneg_left hsub h2t_pos.le
    have hcancel : (2 ^ t : ℚ) * ((d : ℚ) * (2 ^ t : ℚ)⁻¹) = (d : ℚ) := by field_simp
    push_cast at hmul hcancel ⊢
    linarith
  have hsub : 2 ^ t * (m - d) ≤ d := by exact_mod_cast hsub_q
  have h2le : 2 ≤ 2 ^ t := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) ht1
  have hlt : m - d < d := by
    have : 2 * (m - d) ≤ d := (Nat.mul_le_mul_right _ h2le).trans hsub
    omega
  exact ⟨d, hd_dvd, hdm, hlt, hsub.trans hdm⟩

/-- Phase 2 induction: every `m < 2^(tri t)` is a sum of at most `2 * t - 1` distinct divisors
of `voseN s` (for `1 ≤ t ≤ s`). -/
private lemma divSumBound_phase2_levels {s : ℕ} (hs : 1 ≤ s) :
    ∀ t : ℕ, 1 ≤ t → t ≤ s → ∀ m : ℕ, m < 2 ^ tri t → DivSumBound (voseN s) (2 * t - 1) m
  | 0, ht1, _, _, _ => by omega
  | 1, _, _, m, hm => by
    have hm2 : m < 2 := by simpa [tri] using hm
    have hcases : m = 0 ∨ m = 1 := by omega
    rcases hcases with rfl | rfl
    · exact divSumBound_zero _ _
    · exact divSumBound_one _ _ (by omega)
  | t + 2, _, hts, m, hm => by
    have ih := divSumBound_phase2_levels hs (t + 1) (by omega) (by omega)
    by_cases hsmall : m < 2 ^ tri (t + 1)
    · exact divSumBound_mono (by omega) (ih m hsmall)
    · push Not at hsmall
      have hcap : 2 ^ tri (t + 2) ≤ 2 ^ (s * s + s + 3) := by
        apply Nat.pow_le_pow_right (by decide)
        have h1 : tri (t + 2) ≤ tri s := tri_mono hts
        have h2 : tri s ≤ s * s := tri_le_sq s
        omega
      obtain ⟨d₁, hd₁, hdm₁, hlt₁, hsh₁⟩ :=
        shrink_phase2 (s := s) (t := t + 1) (by omega) (by omega) hsmall (lt_of_lt_of_le hm hcap)
      set m₁ := m - d₁
      by_cases hsmall₁ : m₁ < 2 ^ tri (t + 1)
      · exact divSumBound_mono (by omega) (divSumBound_step hd₁ hdm₁ hlt₁ (ih m₁ hsmall₁))
      · push Not at hsmall₁
        have hm₁_lt : m₁ < 2 ^ (s * s + s + 3) := lt_of_le_of_lt (Nat.sub_le m d₁) (lt_of_lt_of_le hm hcap)
        obtain ⟨d₂, hd₂, hdm₂, hlt₂, hsh₂⟩ :=
          shrink_phase2 (s := s) (t := t + 1) (by omega) (by omega) hsmall₁ hm₁_lt
        set m₂ := m₁ - d₂
        have hm₂_lt : m₂ < 2 ^ tri (t + 1) := by
          have h1 : 2 ^ (t + 1) * (2 ^ (t + 1) * m₂) ≤ m :=
            (Nat.mul_le_mul_left _ hsh₂).trans hsh₁
          have h2 : 2 ^ (t + 1) * 2 ^ (t + 1) = 2 ^ (2 * (t + 1)) := by
            rw [← pow_add]; congr 1; omega
          have h3 : 2 ^ (t + 2) ≤ 2 ^ (2 * (t + 1)) :=
            Nat.pow_le_pow_right (by decide) (by omega)
          have h4 : 2 ^ (t + 2) * m₂ < 2 ^ tri (t + 2) := by
            calc 2 ^ (t + 2) * m₂ ≤ 2 ^ (2 * (t + 1)) * m₂ := Nat.mul_le_mul_right _ h3
              _ = 2 ^ (t + 1) * (2 ^ (t + 1) * m₂) := by rw [← h2, mul_assoc]
              _ ≤ m := h1
              _ < 2 ^ tri (t + 2) := hm
          have h5 : 2 ^ tri (t + 2) = 2 ^ (t + 2) * 2 ^ tri (t + 1) := by
            simp only [tri, pow_add]; ring
          rw [h5] at h4
          exact Nat.lt_of_mul_lt_mul_left h4
        have hrep₂ := ih m₂ hm₂_lt
        have hrep₁ := divSumBound_step hd₂ hdm₂ hlt₂ hrep₂
        have hrep := divSumBound_step hd₁ hdm₁ hlt₁ hrep₁
        exact divSumBound_mono (by omega) hrep

/-- Phase 2 top cap: every `m ≤ oddProd s` is a sum of at most `2 * s + 2` distinct divisors
of `voseN s`. -/
private lemma divSumBound_le_oddProd {s : ℕ} (hs : 1 ≤ s) {m : ℕ} (hm : m ≤ oddProd s) :
    DivSumBound (voseN s) (2 * s + 2) m := by
  have hodd_le : oddProd s ≤ 4 * 2 ^ tri s := oddProd_le s hs
  have hodd_lt_R : oddProd s < 2 ^ (s * s + s + 3) := by
    have h1 : 4 * 2 ^ tri s = 2 ^ (tri s + 2) := by rw [pow_add]; ring
    have h2 : tri s ≤ s * s := tri_le_sq s
    calc oddProd s ≤ 4 * 2 ^ tri s := hodd_le
      _ = 2 ^ (tri s + 2) := h1
      _ < 2 ^ (s * s + s + 3) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hbase := divSumBound_phase2_levels hs s hs le_rfl
  by_cases h0 : m < 2 ^ tri s
  · exact divSumBound_mono (by omega) (hbase m h0)
  · push Not at h0
    obtain ⟨d₁, hd₁, hdm₁, hlt₁, hsh₁⟩ :=
      shrink_phase2 (s := s) (t := s) hs le_rfl h0 (lt_of_le_of_lt hm hodd_lt_R)
    set m₁ := m - d₁
    by_cases h1 : m₁ < 2 ^ tri s
    · exact divSumBound_mono (by omega) (divSumBound_step hd₁ hdm₁ hlt₁ (hbase m₁ h1))
    · push Not at h1
      obtain ⟨d₂, hd₂, hdm₂, hlt₂, hsh₂⟩ :=
        shrink_phase2 (s := s) (t := s) hs le_rfl h1
          (lt_of_le_of_lt ((Nat.sub_le m d₁).trans hm) hodd_lt_R)
      set m₂ := m₁ - d₂
      by_cases h2 : m₂ < 2 ^ tri s
      · have := divSumBound_step hd₁ hdm₁ hlt₁ (divSumBound_step hd₂ hdm₂ hlt₂ (hbase m₂ h2))
        exact divSumBound_mono (by omega) this
      · push Not at h2
        obtain ⟨d₃, hd₃, hdm₃, hlt₃, hsh₃⟩ :=
          shrink_phase2 (s := s) (t := s) hs le_rfl h2
            (lt_of_le_of_lt ((Nat.sub_le m₁ d₂).trans ((Nat.sub_le m d₁).trans hm)) hodd_lt_R)
        set m₃ := m₂ - d₃
        have hm₃_lt : m₃ < 2 ^ tri s := by
          have hc : 2 ^ (3 * s) * m₃ ≤ m := by
            have hpow : 2 ^ (3 * s) = 2 ^ s * (2 ^ s * 2 ^ s) := by
              rw [← pow_add, ← pow_add]; congr 1; omega
            rw [hpow, mul_assoc, mul_assoc]
            exact (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ hsh₃).trans hsh₂)).trans hsh₁
          have h8 : 8 ≤ 2 ^ (3 * s) := by
            calc 8 = 2 ^ 3 := by decide
              _ ≤ 2 ^ (3 * s) := Nat.pow_le_pow_right (by decide) (by omega)
          have h4 : 8 * m₃ < 8 * 2 ^ tri s := by
            calc 8 * m₃ ≤ 2 ^ (3 * s) * m₃ := Nat.mul_le_mul_right _ h8
              _ ≤ m := hc
              _ ≤ oddProd s := hm
              _ ≤ 4 * 2 ^ tri s := hodd_le
              _ < 8 * 2 ^ tri s := by
                  have : 0 < 2 ^ tri s := by positivity
                  omega
          exact Nat.lt_of_mul_lt_mul_left h4
        have hstep3 := divSumBound_step hd₃ hdm₃ hlt₃ (hbase m₃ hm₃_lt)
        have hstep2 := divSumBound_step hd₂ hdm₂ hlt₂ hstep3
        have hstep1 := divSumBound_step hd₁ hdm₁ hlt₁ hstep2
        exact divSumBound_mono (by omega) hstep1

/-- Phase 1 high-`z` induction: for `2^(tri s) * m ≤ voseN s` and `m ≤ 2^(k * s) * oddProd s`,
`m` is a sum of at most `2 * s + 2 + k` distinct divisors of `voseN s`. -/
private lemma divSumBound_phase1_high {s : ℕ} (hs : 1 ≤ s) :
    ∀ (k m : ℕ), 2 ^ tri s * m ≤ voseN s → m ≤ 2 ^ (k * s) * oddProd s →
      DivSumBound (voseN s) (2 * s + 2 + k) m
  | 0, m, _, hm => by
    simp only [Nat.zero_mul, pow_zero, one_mul] at hm
    exact divSumBound_le_oddProd hs hm
  | k + 1, m, hcap, hm => by
    by_cases hsmall : m ≤ oddProd s
    · exact divSumBound_mono (by omega) (divSumBound_le_oddProd hs hsmall)
    · push Not at hsmall
      obtain ⟨d, hd, hdm, hlt, hsh⟩ := shrink_phase1 hs le_rfl hsmall hcap
      have hcap' : 2 ^ tri s * (m - d) ≤ voseN s :=
        (Nat.mul_le_mul_left _ (Nat.sub_le m d)).trans hcap
      have hm' : m - d ≤ 2 ^ (k * s) * oddProd s := by
        have h1 : 2 ^ s * (m - d) ≤ 2 ^ ((k + 1) * s) * oddProd s := hsh.trans hm
        have h2 : 2 ^ ((k + 1) * s) * oddProd s = 2 ^ s * (2 ^ (k * s) * oddProd s) := by
          have hexp : (k + 1) * s = s + k * s := by ring
          rw [hexp, pow_add, mul_assoc]
        rw [h2] at h1
        exact Nat.le_of_mul_le_mul_left h1 (by positivity)
      have ih := divSumBound_phase1_high hs k (m - d) hcap' hm'
      exact divSumBound_mono (by omega) (divSumBound_step hd hdm hlt ih)

/-- Phase 1 medium-`z` downward induction from `t = s` down to `t = 1`. -/
private lemma divSumBound_phase1_levels {s : ℕ} (hs : 1 ≤ s) :
    ∀ d : ℕ, d < s → ∀ m : ℕ, 2 ^ tri (s - d) * m ≤ voseN s →
      DivSumBound (voseN s) (3 * s + 6 + 2 * d) m
  | 0, _, m, hcap => by
    simp only [Nat.sub_zero] at hcap
    have hm_le : m ≤ 2 ^ ((s + 4) * s) * oddProd s := by
      have h1 : m ≤ voseN s := le_trans (Nat.le_mul_of_pos_left m (by positivity)) hcap
      have h2 : s * s + s + 3 ≤ (s + 4) * s := by nlinarith
      exact h1.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h2))
    exact divSumBound_mono (by omega) (divSumBound_phase1_high hs (s + 4) m hcap hm_le)
  | d + 1, hd, m, hcap => by
    have ih := divSumBound_phase1_levels hs d (by omega)
    set t : ℕ := s - (d + 1)
    have ht1 : 1 ≤ t := by omega
    have ht_succ : t + 1 = s - d := by omega
    by_cases hsmall : m ≤ oddProd s
    · exact divSumBound_mono (by omega) (divSumBound_le_oddProd hs hsmall)
    · push Not at hsmall
      by_cases hup : 2 ^ tri (s - d) * m ≤ voseN s
      · exact divSumBound_mono (by omega) (ih m hup)
      · obtain ⟨d₁, hd₁, hdm₁, hlt₁, hsh₁⟩ :=
          shrink_phase1 (s := s) (t := t) ht1 (by omega) hsmall hcap
        set m₁ := m - d₁
        by_cases hsmall₁ : m₁ ≤ oddProd s
        · exact divSumBound_mono (by omega)
            (divSumBound_step hd₁ hdm₁ hlt₁ (divSumBound_le_oddProd hs hsmall₁))
        · push Not at hsmall₁
          by_cases hup₁ : 2 ^ tri (s - d) * m₁ ≤ voseN s
          · exact divSumBound_mono (by omega) (divSumBound_step hd₁ hdm₁ hlt₁ (ih m₁ hup₁))
          · have hcap₁ : 2 ^ tri t * m₁ ≤ voseN s :=
              (Nat.mul_le_mul_left _ (Nat.sub_le m d₁)).trans hcap
            obtain ⟨d₂, hd₂, hdm₂, hlt₂, hsh₂⟩ :=
              shrink_phase1 (s := s) (t := t) ht1 (by omega) hsmall₁ hcap₁
            set m₂ := m₁ - d₂
            have hup₂ : 2 ^ tri (s - d) * m₂ ≤ voseN s := by
              have htri_eq : tri (s - d) = tri t + (t + 1) := by rw [← ht_succ]; rfl
              rw [htri_eq, pow_add]
              have h2t : 2 ^ (t + 1) ≤ 2 ^ t * 2 ^ t := by
                rw [← pow_add]
                exact Nat.pow_le_pow_right (by decide) (by omega)
              calc 2 ^ tri t * 2 ^ (t + 1) * m₂
                  = 2 ^ tri t * (2 ^ (t + 1) * m₂) := by ring
                _ ≤ 2 ^ tri t * ((2 ^ t * 2 ^ t) * m₂) :=
                    Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2t)
                _ = 2 ^ tri t * (2 ^ t * (2 ^ t * m₂)) := by ring
                _ ≤ 2 ^ tri t * (2 ^ t * m₁) :=
                    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsh₂)
                _ ≤ 2 ^ tri t * m := Nat.mul_le_mul_left _ hsh₁
                _ ≤ voseN s := hcap
            have hrep₂ := ih m₂ hup₂
            have hrep₁ := divSumBound_step hd₂ hdm₂ hlt₂ hrep₂
            have hrep := divSumBound_step hd₁ hdm₁ hlt₁ hrep₁
            exact divSumBound_mono (by omega) hrep

/-- Every `m < voseN s` is a sum of at most `5 * s + 5` distinct divisors of `voseN s`. -/
private lemma voseN_divSumBound {s : ℕ} (hs : 1 ≤ s) {m : ℕ} (hm : m < voseN s) :
    DivSumBound (voseN s) (5 * s + 5) m := by
  have hhalf : ∀ x : ℕ, 2 * x ≤ voseN s → DivSumBound (voseN s) (5 * s + 4) x := by
    intro x hx
    have h := divSumBound_phase1_levels hs (s - 1) (by omega) x
    have hsub : s - (s - 1) = 1 := by omega
    rw [hsub] at h
    have hx' : 2 ^ tri 1 * x ≤ voseN s := by simpa [tri] using hx
    exact divSumBound_mono (by omega) (h hx')
  by_cases hle : 2 * m ≤ voseN s
  · exact divSumBound_mono (by omega) (hhalf m hle)
  · have h2dvd : 2 ∣ voseN s := by
      unfold voseN
      exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
    set d : ℕ := voseN s / 2
    have h2d : 2 * d = voseN s := Nat.mul_div_cancel' h2dvd
    have hd_dvd : d ∣ voseN s := ⟨2, by linarith⟩
    have hdm : d ≤ m := by omega
    have hlt : m - d < d := by omega
    have hrem : 2 * (m - d) ≤ voseN s := by omega
    exact divSumBound_step hd_dvd hdm hlt (hhalf (m - d) hrem)

/-! ### Reduction from divisor sums to `smallestCollectionTo` -/

/-- If `N ≥ b ≥ 2` and every `m < N` is a sum of at most `K` distinct divisors of `N`,
then `smallestCollectionTo b ≤ 2 * K`. -/
private lemma smallestCollectionTo_le_of_divSumBound {b N K : ℕ} (hb : 2 ≤ b) (hN : b ≤ N)
    (hrep : ∀ m < N, DivSumBound N K m) :
    smallestCollectionTo b ≤ 2 * K := by
  have hN_pos : 0 < N := lt_of_lt_of_le (by omega) hN
  have hb_pos : 0 < b := by omega
  have hN_qne : (N : ℚ) ≠ 0 := by exact_mod_cast hN_pos.ne'
  have hb_qne : (b : ℚ) ≠ 0 := by exact_mod_cast hb_pos.ne'
  have hbound : ∀ a ∈ Finset.Ico 1 b, smallestCollection a b ≤ 2 * K := by
    intro a ha
    rw [Finset.mem_Ico] at ha
    obtain ⟨ha1, hab⟩ := ha
    set q : ℕ := a * N / b
    set r : ℕ := a * N % b
    have hq_lt : q < N := by
      rw [Nat.div_lt_iff_lt_mul hb_pos]
      have : a * N < b * N := Nat.mul_lt_mul_of_pos_right hab hN_pos
      linarith
    have hr_lt : r < N := lt_of_lt_of_le (Nat.mod_lt _ hb_pos) hN
    obtain ⟨D₁, hcard₁, hdvd₁, hsum₁⟩ := hrep q hq_lt
    obtain ⟨D₂, hcard₂, hdvd₂, hsum₂⟩ := hrep r hr_lt
    set S₁ : Finset ℕ := D₁.image (fun d => N / d)
    set S₂ : Finset ℕ := D₂.image (fun e => b * (N / e))
    set S : Finset ℕ := S₁ ∪ S₂
    have hS₁_le : ∀ n ∈ S₁, 1 < n ∧ n ≤ N := by
      intro n hn
      rcases Finset.mem_image.mp hn with ⟨d, hd, rfl⟩
      have hdN : d ∣ N := hdvd₁ d hd
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdN hN_pos
      have hd_le_q : d ≤ q := by
        rw [hsum₁]
        exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hd
      have hd_lt_N : d < N := lt_of_le_of_lt hd_le_q hq_lt
      have hmul : d * (N / d) = N := Nat.mul_div_cancel' hdN
      refine ⟨?_, Nat.div_le_self N d⟩
      by_contra hle1
      push Not at hle1
      have : d * (N / d) ≤ d * 1 := Nat.mul_le_mul_left d hle1
      omega
    have hS₂_gt : ∀ n ∈ S₂, N < n := by
      intro n hn
      rcases Finset.mem_image.mp hn with ⟨e, he, rfl⟩
      have heN : e ∣ N := hdvd₂ e he
      have he_pos : 0 < e := Nat.pos_of_dvd_of_pos heN hN_pos
      have he_le_r : e ≤ r := by
        rw [hsum₂]
        exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) he
      have he_lt_b : e < b := lt_of_le_of_lt he_le_r (Nat.mod_lt _ hb_pos)
      have hmul : e * (N / e) = N := Nat.mul_div_cancel' heN
      have h1 : e * N < b * N := Nat.mul_lt_mul_of_pos_right he_lt_b hN_pos
      have h2 : b * N = e * (b * (N / e)) := by
        calc b * N = b * (e * (N / e)) := by rw [hmul]
          _ = e * (b * (N / e)) := by ring
      rw [h2] at h1
      exact Nat.lt_of_mul_lt_mul_left h1
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      have h1 := (hS₁_le x hx₁).2
      have h2 := hS₂_gt x hx₂
      omega
    have hinj₁ : Set.InjOn (fun d => N / d) (D₁ : Set ℕ) := by
      intro d₁ hd₁ d₂ hd₂ heq
      dsimp only at heq
      have h1 : d₁ * (N / d₁) = N := Nat.mul_div_cancel' (hdvd₁ d₁ hd₁)
      have h2 : d₂ * (N / d₂) = N := Nat.mul_div_cancel' (hdvd₁ d₂ hd₂)
      have hdiv_pos : 0 < N / d₁ := Nat.pos_of_mul_pos_left (h1.symm ▸ hN_pos)
      rw [← heq] at h2
      exact Nat.eq_of_mul_eq_mul_right hdiv_pos (h1.trans h2.symm)
    have hinj₂ : Set.InjOn (fun e => b * (N / e)) (D₂ : Set ℕ) := by
      intro e₁ he₁ e₂ he₂ heq
      dsimp only at heq
      have heq' : N / e₁ = N / e₂ := Nat.eq_of_mul_eq_mul_left hb_pos heq
      have h1 : e₁ * (N / e₁) = N := Nat.mul_div_cancel' (hdvd₂ e₁ he₁)
      have h2 : e₂ * (N / e₂) = N := Nat.mul_div_cancel' (hdvd₂ e₂ he₂)
      have hdiv_pos : 0 < N / e₁ := Nat.pos_of_mul_pos_left (h1.symm ▸ hN_pos)
      rw [← heq'] at h2
      exact Nat.eq_of_mul_eq_mul_right hdiv_pos (h1.trans h2.symm)
    have hsum_eq : (a / b : ℚ) = ∑ n ∈ S, (n : ℚ)⁻¹ := by
      rw [Finset.sum_union hdisj, Finset.sum_image hinj₁, Finset.sum_image hinj₂]
      have hterm₁ : ∑ d ∈ D₁, ((N / d : ℕ) : ℚ)⁻¹ = (q : ℚ) / (N : ℚ) := by
        have hcongr : ∑ d ∈ D₁, ((N / d : ℕ) : ℚ)⁻¹ = ∑ d ∈ D₁, (d : ℚ) / (N : ℚ) := by
          refine Finset.sum_congr rfl fun d hd => ?_
          have hmul : (d : ℚ) * ((N / d : ℕ) : ℚ) = (N : ℚ) := by
            exact_mod_cast Nat.mul_div_cancel' (hdvd₁ d hd)
          have hdiv_ne : ((N / d : ℕ) : ℚ) ≠ 0 := by
            intro h0
            rw [h0, mul_zero] at hmul
            exact hN_qne hmul.symm
          field_simp
          linarith
        rw [hcongr, ← Finset.sum_div]
        congr 1
        rw [← Nat.cast_sum, ← hsum₁]
      have hterm₂ : ∑ e ∈ D₂, ((b * (N / e) : ℕ) : ℚ)⁻¹ = (r : ℚ) / ((b : ℚ) * (N : ℚ)) := by
        have hcongr : ∑ e ∈ D₂, ((b * (N / e) : ℕ) : ℚ)⁻¹ =
            ∑ e ∈ D₂, (e : ℚ) / ((b : ℚ) * (N : ℚ)) := by
          refine Finset.sum_congr rfl fun e he => ?_
          have hmul : (e : ℚ) * ((N / e : ℕ) : ℚ) = (N : ℚ) := by
            exact_mod_cast Nat.mul_div_cancel' (hdvd₂ e he)
          have hdiv_ne : ((N / e : ℕ) : ℚ) ≠ 0 := by
            intro h0
            rw [h0, mul_zero] at hmul
            exact hN_qne hmul.symm
          push_cast
          field_simp
          linarith
        rw [hcongr, ← Finset.sum_div]
        congr 1
        rw [← Nat.cast_sum, ← hsum₂]
      rw [hterm₁, hterm₂]
      have hdivmod : (b : ℚ) * (q : ℚ) + (r : ℚ) = (a : ℚ) * (N : ℚ) := by
        exact_mod_cast Nat.div_add_mod (a * N) b
      field_simp
      linarith
    have hmem : S.card ∈ unitFractionExpressible a b := by
      refine ⟨S, rfl, ?_, hsum_eq⟩
      intro n hn
      rcases Finset.mem_union.mp hn with hn₁ | hn₂
      · exact (hS₁_le n hn₁).1
      · have := hS₂_gt n hn₂
        omega
    have hcard_le : S.card ≤ 2 * K := by
      calc S.card ≤ S₁.card + S₂.card := Finset.card_union_le S₁ S₂
        _ ≤ D₁.card + D₂.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
        _ ≤ K + K := Nat.add_le_add hcard₁ hcard₂
        _ = 2 * K := by omega
    exact (Nat.sInf_le hmem).trans hcard_le
  unfold smallestCollectionTo
  have hne : {smallestCollection a b | a ∈ Finset.Ico 1 b}.Nonempty :=
    ⟨smallestCollection 1 b, 1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, rfl⟩
  refine csSup_le hne ?_
  rintro _ ⟨a, ha, rfl⟩
  exact hbound a ha

/-! ### Explicit `√(log b)` and `log b / log (log b)` asymptotic bounds -/

private lemma smallestCollectionTo_le_explicit {b : ℕ} (hb : 2 ≤ b) :
    smallestCollectionTo b ≤ 10 * Nat.sqrt (Nat.log 2 b) + 20 := by
  set L : ℕ := Nat.log 2 b
  set s : ℕ := Nat.sqrt L + 1
  have hs : 1 ≤ s := Nat.succ_pos _
  have hL_lt : L < s * s := Nat.lt_succ_sqrt L
  have hb_le : b ≤ voseN s := by
    have h1 : b < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide) b
    have h2 : 2 ^ (L + 1) ≤ 2 ^ (s * s) := Nat.pow_le_pow_right (by decide) hL_lt
    exact (h1.le.trans h2).trans (two_pow_sq_le_voseN s)
  have h := smallestCollectionTo_le_of_divSumBound hb hb_le
    (fun m hm => voseN_divSumBound hs hm)
  omega

private lemma smallestCollectionTo_isBigO_sqrt_log :
    (fun b => (smallestCollectionTo b : ℝ)) =O[atTop]
      (fun b => Real.sqrt (Real.log b)) := by
  refine IsBigO.of_bound 40 ?_
  filter_upwards [eventually_ge_atTop (4 : ℕ)] with b hb
  have hb2 : 2 ≤ b := by omega
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hlogb_ge_one : 1 ≤ Real.log (b : ℝ) := by
    have h4le : (4 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      have : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
      rw [this, Real.log_pow]
      norm_num
    have hmono : Real.log (4 : ℝ) ≤ Real.log (b : ℝ) :=
      Real.log_le_log (by norm_num) h4le
    linarith
  have hsqrt_ge_one : 1 ≤ Real.sqrt (Real.log (b : ℝ)) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hlogb_ge_one
  have hlog_nat : (Nat.log 2 b : ℝ) ≤ 2 * Real.log (b : ℝ) := by
    have hpow : (2 ^ Nat.log 2 b : ℝ) ≤ (b : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hle : Real.log (2 ^ Nat.log 2 b : ℝ) ≤ Real.log (b : ℝ) :=
      Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hle
    nlinarith
  have hsqrt_nat : (Nat.sqrt (Nat.log 2 b) : ℝ) ≤ 2 * Real.sqrt (Real.log (b : ℝ)) := by
    have hsq : (Nat.sqrt (Nat.log 2 b) : ℝ) ^ 2 ≤ 4 * Real.log (b : ℝ) := by
      have h1 : (Nat.sqrt (Nat.log 2 b) : ℝ) ^ 2 ≤ (Nat.log 2 b : ℝ) := by
        have := Nat.sqrt_le (Nat.log 2 b)
        have hcast : (Nat.sqrt (Nat.log 2 b) * Nat.sqrt (Nat.log 2 b) : ℝ) ≤ (Nat.log 2 b : ℝ) := by
          exact_mod_cast this
        linarith [sq (Nat.sqrt (Nat.log 2 b) : ℝ)]
      linarith
    have h2 : (Nat.sqrt (Nat.log 2 b) : ℝ) ≤ Real.sqrt (4 * Real.log (b : ℝ)) := by
      rw [← Real.sqrt_sq (Nat.cast_nonneg _)]
      exact Real.sqrt_le_sqrt hsq
    have h3 : Real.sqrt (4 * Real.log (b : ℝ)) = 2 * Real.sqrt (Real.log (b : ℝ)) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
      norm_num
    linarith
  have hexp : (smallestCollectionTo b : ℝ) ≤ 10 * (Nat.sqrt (Nat.log 2 b) : ℝ) + 20 := by
    exact_mod_cast smallestCollectionTo_le_explicit hb2
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  linarith

/--
In 1950, Erdős [Er50c] proved the upper bound $$N(b) \ll \log b / \log \log b$$.
[Er50c] Erdős, P., Az ${1}/{x_1} + {1}/{x_2} + \ldots + {1}/{x_n} =A/B$ egyenlet eg\'{E}sz sz\'{A}m\'{u} megold\'{A}sairól. Mat. Lapok (1950), 192-210.
-/
theorem erdos_304.variants.upper_1950 :
    (fun b => (smallestCollectionTo b : ℝ)) =O[atTop]
      (fun b => Real.log b / Real.log (Real.log b)) := by
  refine smallestCollectionTo_isBigO_sqrt_log.trans ?_
  refine IsBigO.of_bound 2 ?_
  filter_upwards [eventually_ge_atTop (16 : ℕ)] with b hb
  have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hlogb_gt_one : 1 < Real.log (b : ℝ) := by
    have h16 : (16 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    have hlog16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
      have : (16 : ℝ) = 2 ^ (4 : ℕ) := by norm_num
      rw [this, Real.log_pow]
      norm_num
    have hmono : Real.log (16 : ℝ) ≤ Real.log (b : ℝ) :=
      Real.log_le_log (by norm_num) h16
    linarith
  set u : ℝ := Real.log (b : ℝ)
  have hu_pos : 0 < u := by linarith
  have hlogu_pos : 0 < Real.log u := Real.log_pos hlogb_gt_one
  have hsqrt_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
  have hlogu_le : Real.log u ≤ 2 * Real.sqrt u := by
    have h1 : Real.log (Real.sqrt u) ≤ Real.sqrt u - 1 :=
      Real.log_le_sub_one_of_pos hsqrt_pos
    have h2 : Real.log u = 2 * Real.log (Real.sqrt u) := by
      rw [Real.log_sqrt hu_pos.le]
      ring
    linarith
  have hmain : Real.sqrt u ≤ 2 * (u / Real.log u) := by
    rw [mul_div_assoc', le_div_iff₀ hlogu_pos]
    have hmul := mul_le_mul_of_nonneg_left hlogu_le hsqrt_pos.le
    have hsq : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu_pos.le
    nlinarith
  rw [Real.norm_of_nonneg hsqrt_pos.le,
    Real.norm_of_nonneg (div_nonneg hu_pos.le hlogu_pos.le)]
  exact hmain

/--
In 1985 Vose [Vo85] proved the upper bound $$N(b) \ll \sqrt{\log b}$$.
[Vo85] Vose, Michael D., Egyptian fractions. Bull. London Math. Soc. (1985), 21-24.
-/
theorem erdos_304.variants.upper_1985 :
    (fun b => (smallestCollectionTo b : ℝ)) =O[atTop]
      (fun b => Real.sqrt (Real.log b)) :=
  smallestCollectionTo_isBigO_sqrt_log

end Erdos304
