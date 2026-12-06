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

/-!
# OEIS A206911: Joint Ranking of Harmonic Partial Sums and Logarithms

This file proves the two `category research solved` conjectures from
`FormalConjectures/OEIS/206911.lean`:
* `OeisA206911.conjecture_1`
* `OeisA206911.conjecture_2`

*References:*
- [A206911](https://oeis.org/A206911)
- T. Adamczewski, "OEIS Open: How many conjectures can language models turn into theorems?",
  [arXiv:2608.11941](https://arxiv.org/abs/2608.11941) [cs.AI], 2026.
-/

@[expose] public section

namespace OeisA206911

/-- Position of $n$-th partial sum of the harmonic series when all the partial sums are jointly
ranked with the set $\{\log(k+1)\}$. -/
noncomputable def a (n : ℕ) : ℕ :=
  n + (Int.floor (Real.exp (harmonic n : ℝ) - 1)).toNat

/-- The difference sequence $d(n) = a(n+1) - a(n)$. -/
noncomputable def diff (n : ℕ) : ℤ :=
  (a (n + 1) : ℤ) - (a n : ℤ)

/-- The number of $3$s in the first $N$ terms of the difference sequence $d(1), \dots, d(N)$. -/
noncomputable def count3 (N : ℕ) : ℕ :=
  ∑ n ∈ Finset.range N, if diff (n + 1) = 3 then 1 else 0

/-- The number of $2$s in the first $N$ terms of the difference sequence $d(1), \dots, d(N)$. -/
noncomputable def count2 (N : ℕ) : ℕ :=
  ∑ n ∈ Finset.range N, if diff (n + 1) = 2 then 1 else 0

/-! ### Elementary logarithmic inequalities -/

private lemma two_mul_lt_log_div {v : ℝ} (hv0 : 0 < v) (hv1 : v < 1) :
    2 * v < Real.log ((1 + v) / (1 - v)) := by
  let f : ℝ → ℝ := fun x => Real.log (1 + x) - Real.log (1 - x) - 2 * x
  have hcont : ContinuousOn f (Set.Ico 0 1) := by
    have h1 : ContinuousOn (fun x : ℝ => Real.log (1 + x)) (Set.Ico 0 1) :=
      ContinuousOn.log (continuousOn_const.add continuousOn_id) fun x hx => by
        linarith [hx.1]
    have h2 : ContinuousOn (fun x : ℝ => Real.log (1 - x)) (Set.Ico 0 1) :=
      ContinuousOn.log (continuousOn_const.sub continuousOn_id) fun x hx => by
        linarith [hx.2]
    exact (h1.sub h2).sub (continuousOn_const.mul continuousOn_id)
  have hderiv : ∀ x ∈ interior (Set.Ico (0 : ℝ) 1), 0 < deriv f x := by
    intro x hx
    rw [interior_Ico] at hx
    have h1x : 1 + x ≠ 0 := by linarith [hx.1]
    have h2x : 1 - x ≠ 0 := by linarith [hx.2]
    have hd1 : HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 / (1 + x)) x := by
      simpa using ((hasDerivAt_id x).const_add 1).log h1x
    have hd2 : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-1 / (1 - x)) x := by
      simpa using ((hasDerivAt_id x).const_sub 1).log h2x
    have hd3 : HasDerivAt (fun t : ℝ => 2 * t) 2 x := by
      simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
    have hdf : HasDerivAt f (1 / (1 + x) - (-1 / (1 - x)) - 2) x := (hd1.sub hd2).sub hd3
    rw [hdf.deriv]
    have hden : 0 < (1 + x) * (1 - x) := by nlinarith [hx.1, hx.2]
    have heq : 1 / (1 + x) - -1 / (1 - x) - 2 = 2 * x ^ 2 / ((1 + x) * (1 - x)) := by
      field_simp
      ring
    rw [heq]
    exact div_pos (by nlinarith [hx.1]) hden
  have hmono : StrictMonoOn f (Set.Ico 0 1) :=
    strictMonoOn_of_deriv_pos (convex_Ico 0 1) hcont hderiv
  have hlt : f 0 < f v := hmono ⟨le_rfl, zero_lt_one⟩ ⟨hv0.le, hv1⟩ hv0
  have hf0 : f 0 = 0 := by simp [f]
  have hlog : Real.log ((1 + v) / (1 - v)) = Real.log (1 + v) - Real.log (1 - v) :=
    Real.log_div (by linarith) (by linarith)
  rw [hlog]
  dsimp only [f] at hlt
  linarith

private lemma log_div_lt_two_mul_div {v : ℝ} (hv0 : 0 < v) (hv1 : v < 1) :
    Real.log ((1 + v) / (1 - v)) < 2 * v / (1 - v ^ 2) := by
  let g : ℝ → ℝ := fun x => 2 * x / (1 - x ^ 2) - (Real.log (1 + x) - Real.log (1 - x))
  have hcont : ContinuousOn g (Set.Ico 0 1) := by
    have h0 : ContinuousOn (fun x : ℝ => 2 * x / (1 - x ^ 2)) (Set.Ico 0 1) :=
      (continuousOn_const.mul continuousOn_id).div
        (continuousOn_const.sub (continuousOn_id.pow 2))
        fun x hx => by nlinarith [hx.1, hx.2]
    have h1 : ContinuousOn (fun x : ℝ => Real.log (1 + x)) (Set.Ico 0 1) :=
      ContinuousOn.log (continuousOn_const.add continuousOn_id) fun x hx => by
        linarith [hx.1]
    have h2 : ContinuousOn (fun x : ℝ => Real.log (1 - x)) (Set.Ico 0 1) :=
      ContinuousOn.log (continuousOn_const.sub continuousOn_id) fun x hx => by
        linarith [hx.2]
    exact h0.sub (h1.sub h2)
  have hderiv : ∀ x ∈ interior (Set.Ico (0 : ℝ) 1), 0 < deriv g x := by
    intro x hx
    rw [interior_Ico] at hx
    have h1x : 1 + x ≠ 0 := by linarith [hx.1]
    have h2x : 1 - x ≠ 0 := by linarith [hx.2]
    have hsq : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
    have hd_num : HasDerivAt (fun t : ℝ => 2 * t) 2 x := by
      simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
    have hd_den : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * x)) x := by
      have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      simpa using hp.const_sub 1
    have hd0 : HasDerivAt (fun t : ℝ => 2 * t / (1 - t ^ 2))
        ((2 * (1 - x ^ 2) - 2 * x * (-(2 * x))) / (1 - x ^ 2) ^ 2) x :=
      hd_num.div hd_den hsq
    have hd1 : HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 / (1 + x)) x := by
      simpa using ((hasDerivAt_id x).const_add 1).log h1x
    have hd2 : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-1 / (1 - x)) x := by
      simpa using ((hasDerivAt_id x).const_sub 1).log h2x
    have hdg : HasDerivAt g
        ((2 * (1 - x ^ 2) - 2 * x * (-(2 * x))) / (1 - x ^ 2) ^ 2 -
          (1 / (1 + x) - -1 / (1 - x))) x :=
      hd0.sub (hd1.sub hd2)
    rw [hdg.deriv]
    have heq : (2 * (1 - x ^ 2) - 2 * x * -(2 * x)) / (1 - x ^ 2) ^ 2 -
        (1 / (1 + x) - -1 / (1 - x)) = 4 * x ^ 2 / (1 - x ^ 2) ^ 2 := by
      field_simp
      ring
    rw [heq]
    exact div_pos (by nlinarith [hx.1]) (sq_pos_of_ne_zero hsq)
  have hmono : StrictMonoOn g (Set.Ico 0 1) :=
    strictMonoOn_of_deriv_pos (convex_Ico 0 1) hcont hderiv
  have hlt : g 0 < g v := hmono ⟨le_rfl, zero_lt_one⟩ ⟨hv0.le, hv1⟩ hv0
  have hg0 : g 0 = 0 := by simp [g]
  have hlog : Real.log ((1 + v) / (1 - v)) = Real.log (1 + v) - Real.log (1 - v) :=
    Real.log_div (by linarith) (by linarith)
  rw [hlog]
  dsimp only [g] at hlt
  linarith

/-! ### Tighter monotonic approximations to the Euler–Mascheroni constant -/

private noncomputable def midSeq (n : ℕ) : ℝ :=
  (harmonic n : ℝ) - Real.log ((n : ℝ) + 1 / 2)

private lemma strictAnti_midSeq : StrictAnti midSeq := by
  refine strictAnti_nat_of_succ_lt fun n => ?_
  dsimp only [midSeq]
  rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
  push_cast
  have h1 : (0 : ℝ) < (n : ℝ) + 1 / 2 := by positivity
  have h2 : (0 : ℝ) < (n : ℝ) + 1 + 1 / 2 := by positivity
  have hv0 : (0 : ℝ) < 1 / (2 * (n : ℝ) + 2) := by positivity
  have hv1 : (1 : ℝ) / (2 * (n : ℝ) + 2) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  have hineq := two_mul_lt_log_div hv0 hv1
  have hlhs : 2 * (1 / (2 * (n : ℝ) + 2)) = ((n : ℝ) + 1)⁻¹ := by
    field_simp
  have hrhs : (1 + 1 / (2 * (n : ℝ) + 2)) / (1 - 1 / (2 * (n : ℝ) + 2)) =
      ((n : ℝ) + 1 + 1 / 2) / ((n : ℝ) + 1 / 2) := by
    have hden : (1 : ℝ) - 1 / (2 * (n : ℝ) + 2) ≠ 0 := by linarith
    rw [div_eq_div_iff hden h1.ne']
    field_simp
    ring
  rw [hlhs, hrhs, Real.log_div h2.ne' h1.ne'] at hineq
  linarith

private lemma tendsto_midSeq :
    Filter.Tendsto midSeq Filter.atTop (nhds Real.eulerMascheroniConstant) := by
  have hdiff : Filter.Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1 / 2) - Real.log (n : ℝ))
      Filter.atTop (nhds 0) :=
    (Real.tendsto_log_comp_add_sub_log (1 / 2)).comp tendsto_natCast_atTop_atTop
  have hsub := Real.tendsto_harmonic_sub_log.sub hdiff
  rw [sub_zero] at hsub
  refine hsub.congr fun n => ?_
  dsimp only [midSeq]
  ring

private lemma gamma_lt_midSeq (n : ℕ) : Real.eulerMascheroniConstant < midSeq n :=
  lt_of_le_of_lt
    (strictAnti_midSeq.antitone.le_of_tendsto tendsto_midSeq (n + 1))
    (strictAnti_midSeq (Nat.lt_succ_self n))

private noncomputable def lowSeq (n : ℕ) : ℝ :=
  (harmonic (n + 1) : ℝ) - Real.log ((n + 1 : ℕ) : ℝ) - 1 / (2 * ((n + 1 : ℕ) : ℝ))

private lemma strictMono_lowSeq : StrictMono lowSeq := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  dsimp only [lowSeq]
  set m : ℝ := (n : ℝ) + 1 with hm_def
  have hm : 1 ≤ m := by linarith
  have hm0 : 0 < m := by linarith
  have hm1 : 0 < m + 1 := by linarith
  have hcast1 : ((n + 1 : ℕ) : ℝ) = m := by push_cast; rfl
  have hcast2 : ((n + 1 + 1 : ℕ) : ℝ) = m + 1 := by push_cast; ring
  rw [harmonic_succ (n + 1), Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, hcast1, hcast2]
  have hv0 : (0 : ℝ) < 1 / (2 * m + 1) := by positivity
  have hv1 : (1 : ℝ) / (2 * m + 1) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  have hineq := log_div_lt_two_mul_div hv0 hv1
  have hlhs : (1 + 1 / (2 * m + 1)) / (1 - 1 / (2 * m + 1)) = (m + 1) / m := by
    field_simp
    ring
  have hrhs : 2 * (1 / (2 * m + 1)) / (1 - (1 / (2 * m + 1)) ^ 2) =
      (m + 1)⁻¹ + 1 / (2 * m) - 1 / (2 * (m + 1)) := by
    have hden : (1 : ℝ) - (1 / (2 * m + 1)) ^ 2 ≠ 0 := by nlinarith
    rw [div_eq_iff hden]
    field_simp
    ring
  rw [hlhs, hrhs, Real.log_div hm1.ne' hm0.ne'] at hineq
  linarith

private lemma tendsto_lowSeq :
    Filter.Tendsto lowSeq Filter.atTop (nhds Real.eulerMascheroniConstant) := by
  have h1 : Filter.Tendsto (fun n : ℕ => (harmonic (n + 1) : ℝ) - Real.log ((n + 1 : ℕ) : ℝ))
      Filter.atTop (nhds Real.eulerMascheroniConstant) :=
    Real.tendsto_harmonic_sub_log.comp (Filter.tendsto_add_atTop_nat 1)
  have h2 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / (2 * ((n + 1 : ℕ) : ℝ)))
      Filter.atTop (nhds 0) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat (1 / 2 : ℝ)).comp
      (Filter.tendsto_add_atTop_nat 1)
    refine h.congr fun n => ?_
    dsimp only [Function.comp_apply]
    ring
  have hsub := h1.sub h2
  rw [sub_zero] at hsub
  refine hsub.congr fun n => ?_
  dsimp only [lowSeq, Pi.sub_apply]

private lemma lowSeq_lt_gamma (n : ℕ) : lowSeq n < Real.eulerMascheroniConstant :=
  (strictMono_lowSeq (Nat.lt_succ_self n)).trans_le
    (strictMono_lowSeq.monotone.ge_of_tendsto tendsto_lowSeq (n + 1))

/-! ### Proof of Conjecture 1 -/

private lemma exp_harmonic_sub_one_nonneg (n : ℕ) :
    0 ≤ Real.exp (harmonic n : ℝ) - 1 := by
  have hh : (0 : ℝ) ≤ (harmonic n : ℝ) := by
    have hq : (0 : ℚ) ≤ harmonic n := by
      unfold harmonic
      exact Finset.sum_nonneg fun i _ => by positivity
    exact_mod_cast hq
  linarith [Real.one_le_exp hh]

private lemma a_cast_eq (n : ℕ) :
    (a n : ℤ) = (n : ℤ) + ⌊Real.exp (harmonic n : ℝ) - 1⌋ := by
  unfold a
  rw [Nat.cast_add, Int.toNat_of_nonneg (Int.floor_nonneg.mpr (exp_harmonic_sub_one_nonneg n))]

private lemma diff_eq_one_add_floor_sub (n : ℕ) :
    diff n = 1 + (⌊Real.exp (harmonic (n + 1) : ℝ)⌋ - ⌊Real.exp (harmonic n : ℝ)⌋) := by
  unfold diff
  rw [a_cast_eq (n + 1), a_cast_eq n]
  have h1 : ⌊Real.exp (harmonic (n + 1) : ℝ) - 1⌋ = ⌊Real.exp (harmonic (n + 1) : ℝ)⌋ - 1 :=
    Int.floor_sub_one _
  have h2 : ⌊Real.exp (harmonic n : ℝ) - 1⌋ = ⌊Real.exp (harmonic n : ℝ)⌋ - 1 :=
    Int.floor_sub_one _
  rw [h1, h2]
  push_cast
  ring

private lemma floor_sub_mem_one_two {x y : ℝ} (h1 : 1 < y - x) (h2 : y - x < 2) :
    ⌊y⌋ - ⌊x⌋ = 1 ∨ ⌊y⌋ - ⌊x⌋ = 2 := by
  have hlo : ⌊x⌋ + 1 ≤ ⌊y⌋ := by
    apply Int.le_floor.mpr
    push_cast
    linarith [Int.floor_le x]
  have hhi : ⌊y⌋ < ⌊x⌋ + 3 := by
    apply Int.floor_lt.mpr
    push_cast
    linarith [Int.lt_floor_add_one x]
  omega

private lemma exp_harmonic_succ_sub (n : ℕ) :
    Real.exp (harmonic (n + 1) : ℝ) - Real.exp (harmonic n : ℝ) =
      Real.exp (harmonic n : ℝ) * (Real.exp (1 / ((n : ℝ) + 1)) - 1) := by
  rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, Nat.cast_add, Nat.cast_one,
    Real.exp_add, one_div]
  ring

private lemma exp_harmonic_eq_mul_exp_midSeq (n : ℕ) :
    Real.exp (harmonic n : ℝ) = ((n : ℝ) + 1 / 2) * Real.exp (midSeq n) := by
  have hpos : (0 : ℝ) < (n : ℝ) + 1 / 2 := by positivity
  dsimp only [midSeq]
  rw [Real.exp_sub, Real.exp_log hpos]
  field_simp

private lemma one_lt_exp_harmonic_diff {n : ℕ} (hn : 1 ≤ n) :
    1 < Real.exp (harmonic (n + 1) : ℝ) - Real.exp (harmonic n : ℝ) := by
  rw [exp_harmonic_succ_sub, exp_harmonic_eq_mul_exp_midSeq]
  have hehalf : (4 / 3 : ℝ) < Real.exp (1 / 2) := by
    have hsq : (4 / 3 : ℝ) ^ 2 < (Real.exp (1 / 2)) ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
      linarith [Real.exp_one_gt_two]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hegamma : (4 / 3 : ℝ) < Real.exp Real.eulerMascheroniConstant :=
    hehalf.trans (Real.exp_lt_exp.mpr Real.one_half_lt_eulerMascheroniConstant)
  have hmid : (4 / 3 : ℝ) < Real.exp (midSeq n) :=
    hegamma.trans (Real.exp_lt_exp.mpr (gamma_lt_midSeq n))
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hleft : (n : ℝ) + 1 < ((n : ℝ) + 1 / 2) * Real.exp (midSeq n) := by
    have h1 : ((n : ℝ) + 1 / 2) * (4 / 3) < ((n : ℝ) + 1 / 2) * Real.exp (midSeq n) :=
      mul_lt_mul_of_pos_left hmid (by positivity)
    linarith
  have hright : 1 / ((n : ℝ) + 1) < Real.exp (1 / ((n : ℝ) + 1)) - 1 := by
    have hx : (1 : ℝ) / ((n : ℝ) + 1) ≠ 0 := by positivity
    linarith [Real.add_one_lt_exp hx]
  have hmul : ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1)) <
      (((n : ℝ) + 1 / 2) * Real.exp (midSeq n)) * (Real.exp (1 / ((n : ℝ) + 1)) - 1) :=
    mul_lt_mul'' hleft hright (by positivity) (by positivity)
  have hcancel : ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1)) = 1 := by
    field_simp
  linarith

private lemma exp_harmonic_diff_lt_two {n : ℕ} (hn : 1 ≤ n) :
    Real.exp (harmonic (n + 1) : ℝ) - Real.exp (harmonic n : ℝ) < 2 := by
  rw [exp_harmonic_succ_sub, exp_harmonic_eq_mul_exp_midSeq]
  have hmid_le : midSeq n ≤ midSeq 1 := strictAnti_midSeq.antitone hn
  have hmid1 : Real.exp (midSeq 1) = (2 / 3 : ℝ) * Real.exp 1 := by
    dsimp only [midSeq]
    have hh1 : (harmonic 1 : ℝ) = 1 := by norm_num [harmonic]
    rw [hh1, Nat.cast_one, Real.exp_sub, Real.exp_log (by norm_num)]
    ring
  have hexp_mid : Real.exp (midSeq n) < 182 / 100 := by
    calc Real.exp (midSeq n) ≤ Real.exp (midSeq 1) := Real.exp_le_exp.mpr hmid_le
      _ = (2 / 3 : ℝ) * Real.exp 1 := hmid1
      _ < (2 / 3 : ℝ) * 2.7182818286 := by linarith [Real.exp_one_lt_d9]
      _ < 182 / 100 := by norm_num
  set x : ℝ := 1 / ((n : ℝ) + 1) with hx_def
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hx0 : 0 ≤ x := by positivity
  have hx_half : x ≤ 1 / 2 := by
    rw [hx_def, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hx1 : x ≤ 1 := by linarith
  have hexp_x : Real.exp x - 1 ≤ x + 2 / 3 * x ^ 2 := by
    have hb := Real.exp_bound' hx0 hx1 (n := 3) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      Nat.factorial_zero, Nat.factorial_succ] at hb
    norm_num at hb
    nlinarith [sq_nonneg x]
  have hfac : ((n : ℝ) + 1 / 2) * (x + 2 / 3 * x ^ 2) ≤ 21 / 20 := by
    rw [hx_def]
    have hden : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := by positivity
    have hcomb : ((n : ℝ) + 1 / 2) * (1 / ((n : ℝ) + 1) + 2 / 3 * (1 / ((n : ℝ) + 1)) ^ 2) =
        ((n : ℝ) + 1 / 2) * (3 * (n : ℝ) + 5) / (3 * ((n : ℝ) + 1) ^ 2) := by
      field_simp
      ring
    rw [hcomb, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg ((n : ℝ) - 1)]
  have hprod : ((n : ℝ) + 1 / 2) * Real.exp (midSeq n) * (Real.exp x - 1) ≤
      Real.exp (midSeq n) * (21 / 20) := by
    have h1 : ((n : ℝ) + 1 / 2) * (Real.exp x - 1) ≤ 21 / 20 :=
      (mul_le_mul_of_nonneg_left hexp_x (by positivity)).trans hfac
    calc ((n : ℝ) + 1 / 2) * Real.exp (midSeq n) * (Real.exp x - 1)
        = Real.exp (midSeq n) * (((n : ℝ) + 1 / 2) * (Real.exp x - 1)) := by ring
      _ ≤ Real.exp (midSeq n) * (21 / 20) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
  linarith

/--
"Conjecture: the difference sequence of A206911 consists of $2$s and $3$s."
- _Clark Kimberling_, Feb 13 2012
-/
theorem conjecture_1 (n : ℕ) (hn : 1 ≤ n) : diff n = 2 ∨ diff n = 3 := by
  rw [diff_eq_one_add_floor_sub]
  rcases floor_sub_mem_one_two (one_lt_exp_harmonic_diff hn) (exp_harmonic_diff_lt_two hn) with
    h | h <;> rw [h] <;> norm_num

/-! ### Numerical bounds on `γ` and `exp γ` -/

private lemma gamma_bounds :
    (1153 / 2000 : ℝ) < Real.eulerMascheroniConstant ∧
      Real.eulerMascheroniConstant < 231 / 400 := by
  have hlog12 : Real.log (12 : ℝ) = 2 * Real.log 2 + Real.log 3 := by
    rw [show (12 : ℝ) = 2 * 2 * 3 by norm_num,
      Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
    ring
  have hlog25_2 : Real.log (25 / 2 : ℝ) = 2 * Real.log 5 - Real.log 2 := by
    rw [show (25 / 2 : ℝ) = (5 * 5) / 2 by norm_num,
      Real.log_div (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
    ring
  constructor
  · have hlow := lowSeq_lt_gamma 11
    dsimp only [lowSeq] at hlow
    norm_num at hlow
    rw [hlog12] at hlow
    linarith [Real.log_two_lt_d9, Real.log_three_lt_d9]
  · have hhi := gamma_lt_midSeq 12
    dsimp only [midSeq] at hhi
    norm_num at hhi
    rw [hlog25_2] at hhi
    linarith [Real.log_five_gt_d9, Real.log_two_lt_d9]

private lemma exp_gamma_bounds :
    (1779 / 1000 : ℝ) < Real.exp Real.eulerMascheroniConstant ∧
      Real.exp Real.eulerMascheroniConstant < 1782 / 1000 := by
  rcases gamma_bounds with ⟨hg_lo, hg_hi⟩
  constructor
  · have h1 : (1779 / 1000 : ℝ) < Real.exp (1153 / 2000 : ℝ) := by
      refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 5)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        Nat.factorial_zero, Nat.factorial_succ]
      norm_num
    exact h1.trans (Real.exp_lt_exp.mpr hg_lo)
  · have h2 : Real.exp (231 / 400 : ℝ) < 1782 / 1000 := by
      have hb := Real.exp_bound' (x := 231 / 400) (by norm_num) (by norm_num) (n := 5)
        (by norm_num)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        Nat.factorial_zero, Nat.factorial_succ] at hb
      norm_num at hb
      linarith
    exact (Real.exp_lt_exp.mpr hg_hi).trans h2

/-! ### Counting identities and Proof of Conjecture 2 -/

private lemma count3_add_count2 (N : ℕ) :
    (count3 N : ℤ) + (count2 N : ℤ) = (N : ℤ) := by
  induction N with
  | zero => simp [count3, count2]
  | succ N ih =>
    have hc3 : count3 (N + 1) = count3 N + if diff (N + 1) = 3 then 1 else 0 :=
      Finset.sum_range_succ _ N
    have hc2 : count2 (N + 1) = count2 N + if diff (N + 1) = 2 then 1 else 0 :=
      Finset.sum_range_succ _ N
    rw [hc3, hc2]
    rcases conjecture_1 (N + 1) (Nat.succ_pos N) with h | h
    · simp only [h, show (2 : ℤ) ≠ 3 by decide, ↓reduceIte]
      push_cast
      linarith
    · simp only [h, show (3 : ℤ) ≠ 2 by decide, ↓reduceIte]
      push_cast
      linarith

private lemma three_mul_count3_add_two_mul_count2 (N : ℕ) :
    3 * (count3 N : ℤ) + 2 * (count2 N : ℤ) = (a (N + 1) : ℤ) - (a 1 : ℤ) := by
  induction N with
  | zero => simp [count3, count2]
  | succ N ih =>
    have hc3 : count3 (N + 1) = count3 N + if diff (N + 1) = 3 then 1 else 0 :=
      Finset.sum_range_succ _ N
    have hc2 : count2 (N + 1) = count2 N + if diff (N + 1) = 2 then 1 else 0 :=
      Finset.sum_range_succ _ N
    have hdiff : diff (N + 1) = (a (N + 1 + 1) : ℤ) - (a (N + 1) : ℤ) := rfl
    rw [hc3, hc2]
    rcases conjecture_1 (N + 1) (Nat.succ_pos N) with h | h
    · simp only [h, show (2 : ℤ) ≠ 3 by decide, ↓reduceIte]
      push_cast
      linarith
    · simp only [h, show (3 : ℤ) ≠ 2 by decide, ↓reduceIte]
      push_cast
      linarith

private lemma tendsto_exp_harmonic_div :
    Filter.Tendsto (fun N : ℕ => Real.exp (harmonic (N + 1) : ℝ) / ((N : ℝ) + 1))
      Filter.atTop (nhds (Real.exp Real.eulerMascheroniConstant)) := by
  have h1 : Filter.Tendsto (fun N : ℕ => (harmonic (N + 1) : ℝ) - Real.log ((N + 1 : ℕ) : ℝ))
      Filter.atTop (nhds Real.eulerMascheroniConstant) :=
    Real.tendsto_harmonic_sub_log.comp (Filter.tendsto_add_atTop_nat 1)
  have h2 := (Real.continuous_exp.tendsto Real.eulerMascheroniConstant).comp h1
  refine h2.congr fun N => ?_
  dsimp only [Function.comp_apply]
  have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  rw [Nat.cast_add, Nat.cast_one, Real.exp_sub, Real.exp_log hpos]

private lemma tendsto_a_succ_div :
    Filter.Tendsto (fun N : ℕ => (a (N + 1) : ℝ) / (N : ℝ))
      Filter.atTop (nhds (1 + Real.exp Real.eulerMascheroniConstant)) := by
  have hratio : Filter.Tendsto (fun N : ℕ => ((N : ℝ) + 1) / (N : ℝ))
      Filter.atTop (nhds 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hN)
    field_simp
  have hmain : Filter.Tendsto
      (fun N : ℕ => Real.exp (harmonic (N + 1) : ℝ) / ((N : ℝ) + 1) * (((N : ℝ) + 1) / (N : ℝ)))
      Filter.atTop (nhds (Real.exp Real.eulerMascheroniConstant)) := by
    simpa only [mul_one] using tendsto_exp_harmonic_div.mul hratio
  have hlo : Filter.Tendsto
      (fun N : ℕ => 1 - 1 / (N : ℝ) +
        Real.exp (harmonic (N + 1) : ℝ) / ((N : ℝ) + 1) * (((N : ℝ) + 1) / (N : ℝ)))
      Filter.atTop (nhds (1 + Real.exp Real.eulerMascheroniConstant)) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))).add hmain
    simpa only [sub_zero] using h
  have hhi : Filter.Tendsto
      (fun N : ℕ => 1 +
        Real.exp (harmonic (N + 1) : ℝ) / ((N : ℝ) + 1) * (((N : ℝ) + 1) / (N : ℝ)))
      Filter.atTop (nhds (1 + Real.exp Real.eulerMascheroniConstant)) :=
    (tendsto_const_nhds (x := (1 : ℝ))).add hmain
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hN1pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have ha : (a (N + 1) : ℝ) = (N : ℝ) + 1 + (⌊Real.exp (harmonic (N + 1) : ℝ) - 1⌋ : ℝ) := by
      have h := a_cast_eq (N + 1)
      have hr : ((a (N + 1) : ℤ) : ℝ) = ((N + 1 : ℤ) + ⌊Real.exp (harmonic (N + 1) : ℝ) - 1⌋ : ℤ) := by
        exact_mod_cast h
      push_cast at hr
      exact hr
    have hfl : Real.exp (harmonic (N + 1) : ℝ) - 2 <
        (⌊Real.exp (harmonic (N + 1) : ℝ) - 1⌋ : ℝ) := by
      linarith [Int.sub_one_lt_floor (Real.exp (harmonic (N + 1) : ℝ) - 1)]
    have hsimp : Real.exp (harmonic (N + 1) : ℝ) / ((N : ℝ) + 1) * (((N : ℝ) + 1) / (N : ℝ)) =
        Real.exp (harmonic (N + 1) : ℝ) / (N : ℝ) := by
      field_simp
    rw [hsimp, ha]
    have hle : (N : ℝ) - 1 + Real.exp (harmonic (N + 1) : ℝ) ≤
        (N : ℝ) + 1 + (⌊Real.exp (harmonic (N + 1) : ℝ) - 1⌋ : ℝ) := by linarith
    have hdiv := div_le_div_of_nonneg_right hle hNpos.le
    have hrew : ((N : ℝ) - 1 + Real.exp (harmonic (N + 1) : ℝ)) / (N : ℝ) =
        1 - 1 / (N : ℝ) + Real.exp (harmonic (N + 1) : ℝ) / (N : ℝ) := by
      field_simp
    linarith
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hN1pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have ha : (a (N + 1) : ℝ) = (N : ℝ) + 1 + (⌊Real.exp (harmonic (N + 1) : ℝ) - 1⌋ : ℝ) := by
      have h := a_cast_eq (N + 1)
      have hr : ((a (N + 1) : ℤ) : ℝ) = ((N + 1 : ℤ) + ⌊Real.exp (harmonic (N + 1) : ℝ) - 1⌋ : ℤ) := by
        exact_mod_cast h
      push_cast at hr
      exact hr
    have hfl : (⌊Real.exp (harmonic (N + 1) : ℝ) - 1⌋ : ℝ) ≤
        Real.exp (harmonic (N + 1) : ℝ) - 1 := Int.floor_le _
    have hsimp : Real.exp (harmonic (N + 1) : ℝ) / ((N : ℝ) + 1) * (((N : ℝ) + 1) / (N : ℝ)) =
        Real.exp (harmonic (N + 1) : ℝ) / (N : ℝ) := by
      field_simp
    rw [hsimp, ha]
    have hle : (N : ℝ) + 1 + (⌊Real.exp (harmonic (N + 1) : ℝ) - 1⌋ : ℝ) ≤
        (N : ℝ) + Real.exp (harmonic (N + 1) : ℝ) := by linarith
    have hdiv := div_le_div_of_nonneg_right hle hNpos.le
    have hrew : ((N : ℝ) + Real.exp (harmonic (N + 1) : ℝ)) / (N : ℝ) =
        1 + Real.exp (harmonic (N + 1) : ℝ) / (N : ℝ) := by
      field_simp
    linarith

/--
"Conjecture: the ratio (number of $3$s)/(number of $2$s) tends to a number between $3.5$ and $3.6$."
- _Clark Kimberling_, Feb 13 2012
-/
theorem conjecture_2 :
    ∃ l : ℝ, 3.5 < l ∧ l < 3.6 ∧
      Filter.Tendsto (fun N : ℕ => (count3 N : ℝ) / (count2 N : ℝ)) Filter.atTop (nhds l) := by
  set E : ℝ := Real.exp Real.eulerMascheroniConstant
  refine ⟨(E - 1) / (2 - E), ?_, ?_, ?_⟩
  · rcases exp_gamma_bounds with ⟨hE_lo, hE_hi⟩
    rw [lt_div_iff₀ (by linarith)]
    linarith
  · rcases exp_gamma_bounds with ⟨hE_lo, hE_hi⟩
    rw [div_lt_iff₀ (by linarith)]
    linarith
  · have hS : Filter.Tendsto (fun N : ℕ => ((a (N + 1) : ℝ) - (a 1 : ℝ)) / (N : ℝ))
        Filter.atTop (nhds (1 + E)) := by
      have h := tendsto_a_succ_div.sub (tendsto_const_div_atTop_nhds_zero_nat (a 1 : ℝ))
      rw [sub_zero] at h
      refine h.congr fun N => ?_
      ring
    have hc3 : Filter.Tendsto (fun N : ℕ => (count3 N : ℝ) / (N : ℝ))
        Filter.atTop (nhds (E - 1)) := by
      have h := hS.sub (tendsto_const_nhds (x := (2 : ℝ)))
      rw [show (1 + E) - 2 = E - 1 by ring] at h
      refine h.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hN)
      have hsum : (count3 N : ℝ) + (count2 N : ℝ) = (N : ℝ) := by
        exact_mod_cast count3_add_count2 N
      have hwt : 3 * (count3 N : ℝ) + 2 * (count2 N : ℝ) = (a (N + 1) : ℝ) - (a 1 : ℝ) := by
        exact_mod_cast three_mul_count3_add_two_mul_count2 N
      have hc3eq : (count3 N : ℝ) = (a (N + 1) : ℝ) - (a 1 : ℝ) - 2 * (N : ℝ) := by linarith
      rw [hc3eq]
      field_simp
    have hc2 : Filter.Tendsto (fun N : ℕ => (count2 N : ℝ) / (N : ℝ))
        Filter.atTop (nhds (2 - E)) := by
      have h := (tendsto_const_nhds (x := (3 : ℝ))).sub hS
      rw [show 3 - (1 + E) = 2 - E by ring] at h
      refine h.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hN)
      have hsum : (count3 N : ℝ) + (count2 N : ℝ) = (N : ℝ) := by
        exact_mod_cast count3_add_count2 N
      have hwt : 3 * (count3 N : ℝ) + 2 * (count2 N : ℝ) = (a (N + 1) : ℝ) - (a 1 : ℝ) := by
        exact_mod_cast three_mul_count3_add_two_mul_count2 N
      have hc2eq : (count2 N : ℝ) = 3 * (N : ℝ) - ((a (N + 1) : ℝ) - (a 1 : ℝ)) := by linarith
      rw [hc2eq]
      field_simp
    have h2E : 2 - E ≠ 0 := by
      rcases exp_gamma_bounds with ⟨_, hE_hi⟩
      linarith
    have hquot := hc3.div hc2 h2E
    refine hquot.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hN)
    dsimp only [Pi.div_apply]
    exact div_div_div_cancel_right₀ hN0 _ _

end OeisA206911
