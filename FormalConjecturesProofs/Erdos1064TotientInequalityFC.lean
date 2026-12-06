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
public import FormalConjecturesProofs.Erdos876SubsetSumFreeFC

/-!
# Erdős Problem 1064

*Reference:* [erdosproblems.com/1064](https://www.erdosproblems.com/1064)

This file proves the two open-link `category research solved` theorems from
`FormalConjectures/ErdosProblems/1064.lean`:
* `Erdos1064.erdos_1064`
* `Erdos1064.erdos_1064.variants.general_function`
-/

@[expose] public section

open Nat Filter Topology

namespace Erdos1064

/-! ### Section 1: Density-one criterion -/

private lemma partialDensity_univ_eq (S : Set ℕ) [DecidablePred (· ∈ S)] (N : ℕ) :
    S.partialDensity Set.univ N = (((Finset.range N).filter (· ∈ S)).card : ℝ) / (N : ℝ) := by
  have h1 : (S ∩ Set.univ) ∩ Set.Iio N = ((Finset.range N).filter (· ∈ S) : Set ℕ) := by
    ext x
    simp [and_comm]
  have h2 : Set.univ ∩ Set.Iio N = (Finset.range N : Set ℕ) := by
    ext x
    simp
  simp only [Set.partialDensity, h1, h2, Set.ncard_coe_finset, Finset.card_range]

private lemma hasDensity_one_of_compl_small (S : Set ℕ) [DecidablePred (· ∈ S)]
    (hS : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      (((Finset.range N).filter (· ∉ S)).card : ℝ) ≤ ε * (N : ℝ)) :
    S.HasDensity 1 := by
  rw [Set.HasDensity, Metric.tendsto_atTop]
  intro ε hε
  have hhalf : 0 < ε / 2 := half_pos hε
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hS (ε / 2) hhalf)
  refine ⟨max N₁ 1, fun N hN => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 1 ≤ N := le_trans (le_max_right _ _) hN
    exact_mod_cast (by omega : 0 < N)
  have hcompl := hN₁ N hN1
  have hsum : ((Finset.range N).filter (· ∈ S)).card +
      ((Finset.range N).filter (· ∉ S)).card = N := by
    simpa [Finset.card_range] using
      Finset.card_filter_add_card_filter_not (s := Finset.range N) (p := (· ∈ S))
  have hsumR : (((Finset.range N).filter (· ∈ S)).card : ℝ) +
      (((Finset.range N).filter (· ∉ S)).card : ℝ) = (N : ℝ) := by
    exact_mod_cast hsum
  rw [Real.dist_eq, partialDensity_univ_eq]
  have hsub : (((Finset.range N).filter (· ∈ S)).card : ℝ) / (N : ℝ) - 1 =
      -((((Finset.range N).filter (· ∉ S)).card : ℝ) / (N : ℝ)) := by
    field_simp [hNpos.ne']
    linarith
  rw [hsub, abs_neg, abs_of_nonneg (by positivity)]
  have hdiv : (((Finset.range N).filter (· ∉ S)).card : ℝ) / (N : ℝ) ≤ ε / 2 :=
    (div_le_iff₀ hNpos).mpr hcompl
  linarith

/-! ### Section 2: Elementary average bound for `n / φ n` -/

private lemma totient_cast_real_eq (n : ℕ) :
    (φ n : ℝ) = (n : ℝ) * ∏ p ∈ n.primeFactors, (1 - (1 : ℝ) / p) := by
  have hq := congrArg ((↑) : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors n)
  push_cast at hq
  simpa only [one_div] using hq

private lemma div_totient_eq_prod {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) / (φ n : ℝ) = ∏ p ∈ n.primeFactors, (1 + 1 / ((p : ℝ) - 1)) := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [totient_cast_real_eq n, div_mul_eq_div_div, div_self hnR, one_div, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hpm1 : (p : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    linarith
  field_simp [hp0, hpm1]
  ring

private lemma card_Icc_dvd_le (N d : ℕ) (hd : 1 ≤ d) :
    ((Finset.Icc 1 N).filter (d ∣ ·)).card ≤ N / d := by
  have hcard : (Finset.Icc 1 (N / d)).card = N / d := by
    simp
  rw [← hcard]
  refine Finset.card_le_card_of_injOn (fun n => n / d) ?_ ?_
  · intro n hn
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn
    simp only [Finset.mem_coe, Finset.mem_Icc]
    have hdn : d ≤ n := Nat.le_of_dvd (by omega) hn.2
    exact ⟨Nat.div_pos hdn (by omega), Nat.div_le_div_right hn.1.2⟩
  · intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
    dsimp only at hab
    have h1 := Nat.mul_div_cancel' ha.2
    have h2 := Nat.mul_div_cancel' hb.2
    rw [hab] at h1
    omega

private lemma sum_inv_mul_pred_eq {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ k ∈ Finset.Icc (a + 1) b, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) =
      1 / (a : ℝ) - 1 / (b : ℝ) := by
  induction b with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hab with h | h
    · subst h
      simp
    · have ham : a ≤ m := by omega
      have hIcc : Finset.Icc (a + 1) (m + 1) = insert (m + 1) (Finset.Icc (a + 1) m) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : m + 1 ∉ Finset.Icc (a + 1) m := by
        simp
      rw [hIcc, Finset.sum_insert hnotmem, ih ham]
      have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : m + 1 ≠ 0)
      push_cast
      field_simp [hm0, hm1]
      ring

private lemma sum_inv_mul_pred_le (a b : ℕ) (ha : 1 ≤ a) :
    ∑ k ∈ Finset.Icc (a + 1) b, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) ≤ 1 / (a : ℝ) := by
  by_cases hab : a ≤ b
  · rw [sum_inv_mul_pred_eq ha hab]
    have : (0 : ℝ) ≤ 1 / (b : ℝ) := by positivity
    linarith
  · have hemp : Finset.Icc (a + 1) b = ∅ := by
      ext k
      simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]
      omega
    rw [hemp, Finset.sum_empty]
    positivity

private lemma sum_div_totient_le (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (n : ℝ) / (φ n : ℝ) ≤ 3 * (N : ℝ) := by
  let P : Finset ℕ := (Finset.Icc 1 N).filter Nat.Prime
  let w : Finset ℕ → ℝ := fun S => ∏ p ∈ S, (1 / ((p : ℝ) - 1))
  have hw_nonneg : ∀ S ∈ P.powerset, 0 ≤ w S := by
    intro S hS
    refine Finset.prod_nonneg fun p hp => ?_
    have hpP := Finset.mem_powerset.mp hS hp
    have hp2 : 2 ≤ p := (Finset.mem_filter.mp hpP).2.two_le
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    positivity
  have hstep1 : ∀ n ∈ Finset.Icc 1 N,
      (n : ℝ) / (φ n : ℝ) ≤
        ∑ S ∈ P.powerset, if (∏ p ∈ S, p) ∣ n then w S else 0 := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
    rw [div_totient_eq_prod hn1, Finset.prod_one_add]
    have hsub : n.primeFactors ⊆ P := by
      intro p hp
      simp only [P, Finset.mem_filter, Finset.mem_Icc]
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hdvd := Nat.dvd_of_mem_primeFactors hp
      have hple : p ≤ n := Nat.le_of_dvd (by omega) hdvd
      exact ⟨⟨hpr.one_le, le_trans hple hnN⟩, hpr⟩
    have hpow : n.primeFactors.powerset ⊆ P.powerset := Finset.powerset_mono.mpr hsub
    have hfilt_eq : P.powerset.filter (· ∈ n.primeFactors.powerset) = n.primeFactors.powerset := by
      ext S
      simp only [Finset.mem_filter, and_iff_right_iff_imp]
      exact fun h => hpow h
    rw [← hfilt_eq, Finset.sum_filter]
    refine Finset.sum_le_sum fun S hS => ?_
    by_cases hSm : S ∈ n.primeFactors.powerset
    · have hSsub : S ⊆ n.primeFactors := Finset.mem_powerset.mp hSm
      have hdvd : (∏ p ∈ S, p) ∣ n :=
        Finset.prod_primes_dvd n
          (fun p hp => (Nat.prime_of_mem_primeFactors (hSsub hp)).prime)
          (fun p hp => Nat.dvd_of_mem_primeFactors (hSsub hp))
      simp only [hSm, hdvd, ↓reduceIte]
      exact le_rfl
    · simp only [hSm, ↓reduceIte]
      split_ifs
      · exact hw_nonneg S hS
      · exact le_rfl
  calc
    ∑ n ∈ Finset.Icc 1 N, (n : ℝ) / (φ n : ℝ)
        ≤ ∑ n ∈ Finset.Icc 1 N, ∑ S ∈ P.powerset, if (∏ p ∈ S, p) ∣ n then w S else 0 :=
          Finset.sum_le_sum hstep1
    _ = ∑ S ∈ P.powerset, ∑ n ∈ Finset.Icc 1 N, if (∏ p ∈ S, p) ∣ n then w S else 0 :=
          Finset.sum_comm
    _ = ∑ S ∈ P.powerset,
          (((Finset.Icc 1 N).filter ((∏ p ∈ S, p) ∣ ·)).card : ℝ) * w S := by
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ S ∈ P.powerset,
          ((N : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ)) * w S := by
          refine Finset.sum_le_sum fun S hS => ?_
          have hdpos : 1 ≤ ∏ p ∈ S, p := by
            refine Finset.one_le_prod fun p hp => ?_
            have hpP := Finset.mem_powerset.mp hS hp
            exact (Finset.mem_filter.mp hpP).2.one_le
          have hcard : (((Finset.Icc 1 N).filter ((∏ p ∈ S, p) ∣ ·)).card : ℝ) ≤
              (N : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ) := by
            have h1 : (((Finset.Icc 1 N).filter ((∏ p ∈ S, p) ∣ ·)).card : ℝ) ≤
                ((N / ∏ p ∈ S, p : ℕ) : ℝ) := by
              exact_mod_cast card_Icc_dvd_le N (∏ p ∈ S, p) hdpos
            exact le_trans h1 (Nat.cast_div_le)
          exact mul_le_mul_of_nonneg_right hcard (hw_nonneg S hS)
    _ = (N : ℝ) * ∑ S ∈ P.powerset, ∏ p ∈ S, (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun S _ => ?_
          simp only [w, Nat.cast_prod]
          rw [div_mul_eq_mul_div, mul_div_assoc, ← Finset.prod_div_distrib]
          congr 1
          refine Finset.prod_congr rfl fun p _ => ?_
          rw [div_div, mul_comm ((p : ℝ) - 1) (p : ℝ)]
    _ = (N : ℝ) * ∏ p ∈ P, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
          rw [Finset.prod_one_add]
    _ ≤ (N : ℝ) * ∏ p ∈ P, Real.exp (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N)
          refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p _ => ?_)
          · have hp2 : 2 ≤ p := (Finset.mem_filter.mp hp).2.two_le
            have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
            have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
            positivity
          · linarith [Real.add_one_le_exp (1 / ((p : ℝ) * ((p : ℝ) - 1)))]
    _ = (N : ℝ) * Real.exp (∑ p ∈ P, 1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
          rw [Real.exp_sum]
    _ ≤ (N : ℝ) * Real.exp 1 := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg N)
          have hPsub : P ⊆ Finset.Icc 2 N := by
            intro p hp
            simp only [P, Finset.mem_filter, Finset.mem_Icc] at hp
            simp only [Finset.mem_Icc]
            exact ⟨hp.2.two_le, hp.1.2⟩
          have hsum_le : ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤
              ∑ k ∈ Finset.Icc 2 N, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg hPsub fun k hk _ => ?_
            have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
            have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
            have : (0 : ℝ) < (k : ℝ) - 1 := by linarith
            positivity
          have htele := sum_inv_mul_pred_le 1 N le_rfl
          simp only [Nat.cast_one, div_one] at htele
          exact le_trans hsum_le htele
    _ ≤ 3 * (N : ℝ) := by
          have hexp3 : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
          nlinarith [Nat.cast_nonneg (α := ℝ) N]

/-! ### Section 3: Splitting the totient product at `y` -/

private noncomputable def smallPrimeProd (y n : ℕ) : ℝ :=
  ∏ p ∈ n.primeFactors.filter (· ≤ y), (1 - (1 : ℝ) / p)

private noncomputable def largePrimeProd (y n : ℕ) : ℝ :=
  ∏ p ∈ n.primeFactors.filter (y < ·), (1 - (1 : ℝ) / p)

private lemma totient_div_eq_small_mul_large (y : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (φ n : ℝ) / (n : ℝ) = smallPrimeProd y n * largePrimeProd y n := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [totient_cast_real_eq n, mul_div_cancel_left₀ _ hn0]
  unfold smallPrimeProd largePrimeProd
  have hfilt : n.primeFactors.filter (y < ·) = n.primeFactors.filter (fun p => ¬ p ≤ y) := by
    refine Finset.filter_congr fun p _ => ?_
    exact not_le.symm
  rw [hfilt, Finset.prod_filter_mul_prod_filter_not]

private lemma smallPrimeProd_nonneg (y n : ℕ) : 0 ≤ smallPrimeProd y n := by
  refine Finset.prod_nonneg fun p hp => ?_
  have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_le
  have hpR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp1
  have : (1 : ℝ) / (p : ℝ) ≤ 1 := div_le_one_of_le₀ hpR (by linarith)
  linarith

private lemma largePrimeProd_le_one (y n : ℕ) : largePrimeProd y n ≤ 1 := by
  refine Finset.prod_le_one₀ (fun p hp => ?_) (fun p hp => ?_)
  · have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_le
    have hpR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp1
    have : (1 : ℝ) / (p : ℝ) ≤ 1 := div_le_one_of_le₀ hpR (by linarith)
    linarith
  · have : (0 : ℝ) ≤ (1 : ℝ) / (p : ℝ) := by positivity
    linarith

private lemma one_sub_prod_one_sub_le_sum {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (g : ι → ℝ) (hg : ∀ i ∈ s, 0 ≤ g i ∧ g i ≤ 1) :
    1 - ∏ i ∈ s, (1 - g i) ≤ ∑ i ∈ s, g i := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hga := hg a (Finset.mem_insert_self a s)
    have hgs : ∀ i ∈ s, 0 ≤ g i ∧ g i ≤ 1 := fun i hi => hg i (Finset.mem_insert_of_mem hi)
    have hP1 : ∏ i ∈ s, (1 - g i) ≤ 1 :=
      Finset.prod_le_one₀ (fun i hi => by linarith [(hgs i hi).2])
        (fun i hi => by linarith [(hgs i hi).1])
    have hih := ih hgs
    nlinarith

private lemma prod_le_prod_of_subset_of_le_one {ι : Type*} [DecidableEq ι]
    {s t : Finset ι} (hst : s ⊆ t) {g : ι → ℝ}
    (hg0 : ∀ i ∈ t, 0 ≤ g i) (hg1 : ∀ i ∈ t, g i ≤ 1) :
    ∏ i ∈ t, g i ≤ ∏ i ∈ s, g i := by
  rw [← Finset.prod_sdiff hst]
  have hs0 : 0 ≤ ∏ i ∈ s, g i := Finset.prod_nonneg fun i hi => hg0 i (hst hi)
  have hsd1 : ∏ i ∈ t \ s, g i ≤ 1 :=
    Finset.prod_le_one₀ (fun i hi => hg0 i (Finset.mem_sdiff.mp hi).1)
      (fun i hi => hg1 i (Finset.mem_sdiff.mp hi).1)
  nlinarith

private lemma sum_one_sub_largePrimeProd_le (y N : ℕ) (hy : 1 ≤ y) :
    ∑ n ∈ Finset.Icc 1 N, (1 - largePrimeProd y n) ≤ (N : ℝ) / (y : ℝ) := by
  let Q : Finset ℕ := (Finset.Icc (y + 1) N).filter Nat.Prime
  have hstep : ∀ n ∈ Finset.Icc 1 N,
      1 - largePrimeProd y n ≤ ∑ p ∈ Q, if p ∣ n then (1 : ℝ) / p else 0 := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
    have h1 : 1 - largePrimeProd y n ≤ ∑ p ∈ n.primeFactors.filter (y < ·), (1 : ℝ) / p := by
      refine one_sub_prod_one_sub_le_sum _ _ fun p hp => ?_
      have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_le
      have hpR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp1
      exact ⟨by positivity, div_le_one_of_le₀ hpR (by linarith)⟩
    have hsub : n.primeFactors.filter (y < ·) ⊆ Q := by
      intro p hp
      simp only [Finset.mem_filter] at hp
      simp only [Q, Finset.mem_filter, Finset.mem_Icc]
      have hpr := Nat.prime_of_mem_primeFactors hp.1
      have hdvd := Nat.dvd_of_mem_primeFactors hp.1
      have hple : p ≤ n := Nat.le_of_dvd (by omega) hdvd
      exact ⟨⟨by omega, le_trans hple hnN⟩, hpr⟩
    refine le_trans h1 ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => by positivity)
    intro p hp
    simp only [Finset.mem_filter]
    exact ⟨hsub hp, Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1⟩
  calc
    ∑ n ∈ Finset.Icc 1 N, (1 - largePrimeProd y n)
        ≤ ∑ n ∈ Finset.Icc 1 N, ∑ p ∈ Q, if p ∣ n then (1 : ℝ) / p else 0 :=
          Finset.sum_le_sum hstep
    _ = ∑ p ∈ Q, ∑ n ∈ Finset.Icc 1 N, if p ∣ n then (1 : ℝ) / p else 0 :=
          Finset.sum_comm
    _ = ∑ p ∈ Q, (((Finset.Icc 1 N).filter (p ∣ ·)).card : ℝ) * ((1 : ℝ) / p) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ Q, ((N : ℝ) / (p : ℝ)) * ((1 : ℝ) / p) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp1 : 1 ≤ p := (Finset.mem_filter.mp hp).2.one_le
          have hcard : (((Finset.Icc 1 N).filter (p ∣ ·)).card : ℝ) ≤ (N : ℝ) / (p : ℝ) := by
            have h1 : (((Finset.Icc 1 N).filter (p ∣ ·)).card : ℝ) ≤ ((N / p : ℕ) : ℝ) := by
              exact_mod_cast card_Icc_dvd_le N p hp1
            exact le_trans h1 Nat.cast_div_le
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (N : ℝ) * ∑ p ∈ Q, (1 : ℝ) / ((p : ℝ) * (p : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          ring
    _ ≤ (N : ℝ) * ∑ k ∈ Finset.Icc (y + 1) N, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N)
          have hQsub : Q ⊆ Finset.Icc (y + 1) N := Finset.filter_subset _ _
          have hle1 : ∑ p ∈ Q, (1 : ℝ) / ((p : ℝ) * (p : ℝ)) ≤
              ∑ p ∈ Q, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hp2 : 2 ≤ p := (Finset.mem_filter.mp hp).2.two_le
            have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
            have hden : 0 < (p : ℝ) * ((p : ℝ) - 1) := by nlinarith
            refine one_div_le_one_div_of_le hden ?_
            nlinarith
          refine le_trans hle1 (Finset.sum_le_sum_of_subset_of_nonneg hQsub fun k hk _ => ?_)
          have hk2 : 2 ≤ k := by
            have := (Finset.mem_Icc.mp hk).1
            omega
          have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
          have : (0 : ℝ) < (k : ℝ) - 1 := by linarith
          positivity
    _ ≤ (N : ℝ) * (1 / (y : ℝ)) := by
          exact mul_le_mul_of_nonneg_left (sum_inv_mul_pred_le y N hy) (Nat.cast_nonneg N)
    _ = (N : ℝ) / (y : ℝ) := by ring

/-! ### Section 4: Divergence of `∑_{q ≡ 1 (mod p)} 1 / q` and prime divisors of `φ n` -/

private lemma not_summable_one_div_prime_mod_one {p : ℕ} (hp : p.Prime) :
    ¬ Summable fun q : ℕ ↦ if q.Prime ∧ (q : ZMod p) = 1 then (1 : ℝ) / q else 0 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  intro hf
  let f : ℕ → ℝ := fun q => if q.Prime ∧ (q : ZMod p) = 1 then (1 : ℝ) / q else 0
  let rc : ℕ → ℝ := ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod p)
  let g_p : ℝ → ℕ → ℝ := fun t n => (if n.Prime then rc n else 0) / (n : ℝ) ^ t
  let g_np : ℝ → ℕ → ℝ := fun t n => (if n.Prime then 0 else rc n) / (n : ℝ) ^ t
  have h_np_sum : Summable fun n : ℕ => (if n.Prime then 0 else rc n) / (n : ℝ) :=
    ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div (1 : ZMod p)
  let C_np : ℝ := ∑' n : ℕ, (if n.Prime then 0 else rc n) / (n : ℝ)
  obtain ⟨C, hC⟩ :=
    ArithmeticFunction.vonMangoldt.LSeries_residueClass_lower_bound (isUnit_one : IsUnit (1 : ZMod p))
  have hphi_pos : (0 : ℝ) < (p.totient : ℝ)⁻¹ :=
    inv_pos.mpr (by exact_mod_cast Nat.totient_pos.mpr hp.pos)
  have htend : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, f n) atTop (𝓝 (∑' n, f n)) :=
    hf.hasSum.tendsto_sum_nat
  have hlt : (∑' n, f n) - (p.totient : ℝ)⁻¹ / 2 < ∑' n, f n := by linarith
  obtain ⟨N, hN⟩ := (eventually_atTop.mp (htend.eventually (Ioi_mem_nhds hlt)))
  have htail_lt : ∑' n, f (n + N) < (p.totient : ℝ)⁻¹ / 2 := by
    have hsplit := hf.sum_add_tsum_nat_add N
    have hN' := hN N le_rfl
    linarith
  have hbound_t : ∀ {t : ℝ}, t ∈ Set.Ioc 1 2 →
      (p.totient : ℝ)⁻¹ / 2 <
        (t - 1) * (C + C_np + ∑ n ∈ Finset.range N, Real.log (n : ℝ)) := by
    intro t ht
    have ht1 : 1 < t := ht.1
    have ht1pos : 0 < t - 1 := sub_pos.mpr ht1
    have h_all_sum : Summable fun n : ℕ => rc n / (n : ℝ) ^ t := by
      exact LSeries.summable_real_of_abscissaOfAbsConv_lt <|
        (ArithmeticFunction.vonMangoldt.abscissaOfAbsConv_residueClass_le_one (1 : ZMod p)).trans_lt <|
          by exact_mod_cast ht1
    have hgp_nonneg : ∀ n : ℕ, 0 ≤ g_p t n := fun n => by
      dsimp only [g_p]
      split_ifs
      · exact div_nonneg (ArithmeticFunction.vonMangoldt.residueClass_nonneg _ _) (by positivity)
      · exact div_nonneg le_rfl (by positivity)
    have hgnp_nonneg : ∀ n : ℕ, 0 ≤ g_np t n := fun n => by
      dsimp only [g_np]
      split_ifs
      · exact div_nonneg le_rfl (by positivity)
      · exact div_nonneg (ArithmeticFunction.vonMangoldt.residueClass_nonneg _ _) (by positivity)
    have hgp_sum : Summable (g_p t) := by
      refine h_all_sum.of_nonneg_of_le hgp_nonneg fun n => ?_
      dsimp only [g_p]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      split_ifs
      · exact le_rfl
      · exact ArithmeticFunction.vonMangoldt.residueClass_nonneg _ _
    have hgnp_sum : Summable (g_np t) := by
      refine h_all_sum.of_nonneg_of_le hgnp_nonneg fun n => ?_
      dsimp only [g_np]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      split_ifs
      · exact ArithmeticFunction.vonMangoldt.residueClass_nonneg _ _
      · exact le_rfl
    have htsum_split : ∑' n, rc n / (n : ℝ) ^ t = (∑' n, g_p t n) + ∑' n, g_np t n := by
      rw [← hgp_sum.tsum_add hgnp_sum]
      refine tsum_congr fun n => ?_
      dsimp only [g_p, g_np]
      rw [← add_div]
      split_ifs <;> simp
    have hgnp_le : ∑' n, g_np t n ≤ C_np := by
      refine hgnp_sum.tsum_le_tsum (fun n => ?_) h_np_sum
      dsimp only [g_np]
      rcases n.eq_zero_or_pos with rfl | hn
      · simp [rc]
      · refine div_le_div_of_nonneg_left ?_ (by exact_mod_cast hn) ?_
        · split_ifs
          · exact le_rfl
          · exact ArithmeticFunction.vonMangoldt.residueClass_nonneg _ _
        · conv_lhs => rw [← Real.rpow_one (n : ℝ)]
          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) ht1.le
    have hterm_le : ∀ n : ℕ, (t - 1) * g_p t n ≤ f n := by
      intro n
      dsimp only [g_p, f]
      by_cases hnpr : n.Prime
      · by_cases hmod : (n : ZMod p) = 1
        · simp only [hnpr, hmod, and_self, ↓reduceIte]
          have hrc : rc n = Real.log (n : ℝ) := by
            simp only [rc, ArithmeticFunction.vonMangoldt.residueClass, Set.indicator_apply,
              Set.mem_ofPred_eq, hmod, ↓reduceIte, ArithmeticFunction.vonMangoldt_apply_prime hnpr]
          rw [hrc]
          have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpr.pos
          have hrpow : (n : ℝ) ^ t = (n : ℝ) * (n : ℝ) ^ (t - 1) := by
            conv_lhs => rw [show t = 1 + (t - 1) by ring]
            rw [Real.rpow_add hnR, Real.rpow_one]
          have hexp : (t - 1) * Real.log (n : ℝ) ≤ (n : ℝ) ^ (t - 1) := by
            rw [Real.rpow_def_of_pos hnR, mul_comm (Real.log (n : ℝ)) (t - 1)]
            linarith [Real.add_one_le_exp ((t - 1) * Real.log (n : ℝ))]
          have hpowpos : 0 < (n : ℝ) ^ (t - 1) := Real.rpow_pos_of_pos hnR (t - 1)
          rw [hrpow, mul_div_assoc', div_le_div_iff₀ (mul_pos hnR hpowpos) hnR]
          nlinarith
        · have hrc : rc n = 0 := by
            simp only [rc, ArithmeticFunction.vonMangoldt.residueClass, Set.indicator_apply,
              Set.mem_ofPred_eq, hmod, ↓reduceIte]
          simp [hnpr, hmod, hrc]
      · simp [hnpr]
    have hhead_le : ∑ n ∈ Finset.range N, (t - 1) * g_p t n ≤
        (t - 1) * ∑ n ∈ Finset.range N, Real.log (n : ℝ) := by
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => ?_) ht1pos.le
      dsimp only [g_p]
      by_cases hnpr : n.Prime
      · simp only [hnpr, ↓reduceIte]
        have hrc_le : rc n ≤ Real.log (n : ℝ) := by
          have h1 := ArithmeticFunction.vonMangoldt.residueClass_le (1 : ZMod p) n
          rwa [ArithmeticFunction.vonMangoldt_apply_prime hnpr] at h1
        have hpow_ge : (1 : ℝ) ≤ (n : ℝ) ^ t :=
          Real.one_le_rpow (by exact_mod_cast hnpr.one_le) (by linarith)
        have hrc_nn : 0 ≤ rc n := ArithmeticFunction.vonMangoldt.residueClass_nonneg _ _
        calc
          rc n / (n : ℝ) ^ t ≤ rc n / 1 := div_le_div_of_nonneg_left hrc_nn zero_lt_one hpow_ge
          _ = rc n := div_one _
          _ ≤ Real.log (n : ℝ) := hrc_le
      · simp only [hnpr, ↓reduceIte, zero_div]
        exact Real.log_natCast_nonneg n
    have htail_le : ∑' n, (t - 1) * g_p t (n + N) ≤ ∑' n, f (n + N) := by
      have h1 : Summable (fun n => (t - 1) * g_p t (n + N)) :=
        ((hgp_sum.mul_left (t - 1)).comp_injective (add_left_injective N))
      have h2 : Summable (fun n => f (n + N)) :=
        hf.comp_injective (add_left_injective N)
      exact h1.tsum_le_tsum (fun n => hterm_le (n + N)) h2
    have hmul_sum : (t - 1) * ∑' n, g_p t n =
        (∑ n ∈ Finset.range N, (t - 1) * g_p t n) + ∑' n, (t - 1) * g_p t (n + N) := by
      rw [← tsum_mul_left]
      exact ((hgp_sum.mul_left (t - 1)).sum_add_tsum_nat_add N).symm
    have hlow := hC ht
    rw [htsum_split] at hlow
    have hlow2 : (p.totient : ℝ)⁻¹ / (t - 1) - (C + C_np) ≤ ∑' n, g_p t n := by linarith
    have hlow3 : (p.totient : ℝ)⁻¹ - (C + C_np) * (t - 1) ≤ (t - 1) * ∑' n, g_p t n := by
      have := mul_le_mul_of_nonneg_left hlow2 ht1pos.le
      rw [mul_sub, mul_div_cancel₀ _ ht1pos.ne'] at this
      linarith
    linarith
  let B : ℝ := max 1 (C + C_np + ∑ n ∈ Finset.range N, Real.log (n : ℝ))
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let δt : ℝ := min 1 ((p.totient : ℝ)⁻¹ / (4 * B))
  have hδt_pos : 0 < δt := lt_min zero_lt_one (div_pos hphi_pos (by linarith))
  have hδt_le1 : δt ≤ 1 := min_le_left _ _
  have ht_mem : (1 + δt) ∈ Set.Ioc 1 2 := ⟨by linarith, by linarith⟩
  have hcontra := hbound_t ht_mem
  have hBge : C + C_np + ∑ n ∈ Finset.range N, Real.log (n : ℝ) ≤ B := le_max_right _ _
  have hsub : 1 + δt - 1 = δt := by ring
  rw [hsub] at hcontra
  have h1 : δt * (C + C_np + ∑ n ∈ Finset.range N, Real.log (n : ℝ)) ≤ δt * B :=
    mul_le_mul_of_nonneg_left hBge hδt_pos.le
  have h2 : δt * B ≤ ((p.totient : ℝ)⁻¹ / (4 * B)) * B :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) hBpos.le
  have h3 : ((p.totient : ℝ)⁻¹ / (4 * B)) * B = (p.totient : ℝ)⁻¹ / 4 := by
    field_simp [hBpos.ne']
  linarith

private lemma exists_finset_primes_mod_one_prod_lt {p : ℕ} (hp : p.Prime)
    {η : ℝ} (hη : 0 < η) :
    ∃ Q : Finset ℕ, (∀ q ∈ Q, q.Prime ∧ (q : ZMod p) = 1) ∧
      ∏ q ∈ Q, (1 - (1 : ℝ) / q) < η := by
  let f : ℕ → ℝ := fun q => if q.Prime ∧ (q : ZMod p) = 1 then (1 : ℝ) / q else 0
  have hf_nn : ∀ q : ℕ, 0 ≤ f q := fun q => by
    dsimp only [f]
    split_ifs <;> positivity
  have htend : Tendsto (fun N : ℕ => ∑ q ∈ Finset.range N, f q) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg hf_nn).mp (not_summable_one_div_prime_mod_one hp)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually_gt_atTop (-Real.log η))
  let Q : Finset ℕ := (Finset.range N).filter (fun q => q.Prime ∧ (q : ZMod p) = 1)
  refine ⟨Q, fun q hq => (Finset.mem_filter.mp hq).2, ?_⟩
  have hsumQ : ∑ q ∈ Q, (1 : ℝ) / q = ∑ q ∈ Finset.range N, f q := by
    simp only [Q, f, Finset.sum_filter]
  have hsum_gt : -Real.log η < ∑ q ∈ Q, (1 : ℝ) / q := by
    rw [hsumQ]
    exact hN N le_rfl
  calc
    ∏ q ∈ Q, (1 - (1 : ℝ) / q)
        ≤ ∏ q ∈ Q, Real.exp (-((1 : ℝ) / q)) := by
          refine Finset.prod_le_prod₀ (fun q hq => ?_) (fun q _ => ?_)
          · have hq1 : 1 ≤ q := (Finset.mem_filter.mp hq).2.1.one_le
            have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
            have : (1 : ℝ) / (q : ℝ) ≤ 1 := div_le_one_of_le₀ hqR (by linarith)
            linarith
          · linarith [Real.add_one_le_exp (-((1 : ℝ) / q))]
    _ = Real.exp (- ∑ q ∈ Q, (1 : ℝ) / q) := by
          rw [← Real.exp_sum, Finset.sum_neg_distrib]
    _ < Real.exp (Real.log η) := by
          exact Real.exp_lt_exp.mpr (by linarith)
    _ = η := Real.exp_log hη

private lemma card_range_coprime_mul (k M : ℕ) :
    ((Finset.range (k * M)).filter (fun n => Nat.Coprime n M)).card = k * φ M := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.range ((k + 1) * M) =
        Finset.range (k * M) ∪ (Finset.range M).map
          ⟨fun r => k * M + r, add_right_injective (k * M)⟩ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · intro hx
        by_cases h : x < k * M
        · exact Or.inl h
        · right
          refine ⟨x - k * M, ?_, by omega⟩
          rw [Nat.add_mul, one_mul] at hx
          omega
      · rintro (h | ⟨r, hr, rfl⟩)
        · rw [Nat.add_mul, one_mul]; omega
        · rw [Nat.add_mul, one_mul]; omega
    have hdisj : Disjoint (Finset.range (k * M))
        ((Finset.range M).map ⟨fun r => k * M + r, add_right_injective (k * M)⟩) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_range, Finset.mem_map, Function.Embedding.coeFn_mk] at hx1 hx2
      rcases hx2 with ⟨r, _, rfl⟩
      omega
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint
      (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)), ih]
    have hblock :
        (((Finset.range M).map ⟨fun r => k * M + r, add_right_injective (k * M)⟩).filter
          (fun n => Nat.Coprime n M)).card = φ M := by
      rw [Finset.filter_map, Finset.card_map, Nat.totient_eq_card_coprime]
      congr 1
      refine Finset.filter_congr fun r _ => ?_
      simp only [Function.comp_apply, Function.Embedding.coeFn_mk]
      rw [mul_comm k M, Nat.coprime_mul_left_add_left, Nat.coprime_comm]
    rw [hblock, Nat.add_mul, one_mul]

private lemma card_range_coprime_le (N M : ℕ) (hM : 1 ≤ M) :
    ((Finset.range N).filter (fun n => Nat.Coprime n M)).card ≤ (N / M + 1) * φ M := by
  have hsub : Finset.range N ⊆ Finset.range ((N / M + 1) * M) := by
    refine Finset.range_mono ?_
    have hlt : N < (N / M + 1) * M := by
      have := Nat.lt_div_mul_add (a := N) (b := M) (by omega)
      linarith
    omega
  calc
    ((Finset.range N).filter (fun n => Nat.Coprime n M)).card
        ≤ ((Finset.range ((N / M + 1) * M)).filter (fun n => Nat.Coprime n M)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ hsub)
    _ = (N / M + 1) * φ M := card_range_coprime_mul (N / M + 1) M

private lemma primeFactors_prod_primes (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime) :
    (∏ q ∈ Q, q).primeFactors = Q := by
  ext r
  simp only [Nat.mem_primeFactors]
  have hMne : ∏ q ∈ Q, q ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q hq => (hQ q hq).ne_zero
  constructor
  · rintro ⟨hr, hdvd, _⟩
    obtain ⟨q, hqQ, hrq⟩ := (hr.prime.dvd_finsetProd_iff (fun q => q)).mp hdvd
    have hEq : r = q := (Nat.prime_dvd_prime_iff_eq hr (hQ q hqQ)).mp hrq
    exact hEq ▸ hqQ
  · intro hrQ
    exact ⟨hQ r hrQ, Finset.dvd_prod_of_mem _ hrQ, hMne⟩

private lemma card_range_not_dvd_totient_le {p : ℕ} (hp : p.Prime)
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, ∀ N : ℕ,
      (((Finset.range N).filter (fun n => ¬ p ∣ φ n)).card : ℝ) ≤ η * (N : ℝ) + C := by
  obtain ⟨Q, hQ, hprod⟩ := exists_finset_primes_mod_one_prod_lt hp hη
  let M : ℕ := ∏ q ∈ Q, q
  have hM1 : 1 ≤ M := Finset.one_le_prod fun q hq => (hQ q hq).1.one_le
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hphiM : (φ M : ℝ) ≤ (M : ℝ) * η := by
    rw [totient_cast_real_eq M, primeFactors_prod_primes Q (fun q hq => (hQ q hq).1)]
    exact mul_le_mul_of_nonneg_left hprod.le hMpos.le
  refine ⟨(M : ℝ) * η, fun N => ?_⟩
  have hsub : (Finset.range N).filter (fun n => ¬ p ∣ φ n) ⊆
      (Finset.range N).filter (fun n => Nat.Coprime n M) := by
    intro n hn
    simp only [Finset.mem_filter] at hn ⊢
    refine ⟨hn.1, ?_⟩
    refine Nat.coprime_of_dvd fun r hr hrn hrM => ?_
    obtain ⟨q, hqQ, hrq⟩ := (hr.prime.dvd_finsetProd_iff (fun q => q)).mp hrM
    have hqpr : q.Prime := (hQ q hqQ).1
    have hEq : r = q := (Nat.prime_dvd_prime_iff_eq hr hqpr).mp hrq
    have hqn : q ∣ n := hEq ▸ hrn
    have hmod1 : (q : ZMod p) = 1 := (hQ q hqQ).2
    have hpq1 : p ∣ q - 1 := by
      rw [← ZMod.natCast_eq_zero_iff]
      have hq1 : 1 ≤ q := hqpr.one_le
      rw [Nat.cast_sub hq1, hmod1, Nat.cast_one, sub_self]
    have hq1phi : q - 1 ∣ φ n := by
      rw [← Nat.totient_prime hqpr]
      exact Nat.totient_dvd_of_dvd hqn
    exact hn.2 (hpq1.trans hq1phi)
  have hcard1 : (((Finset.range N).filter (fun n => ¬ p ∣ φ n)).card : ℝ) ≤
      (((N / M + 1 : ℕ) : ℝ)) * (φ M : ℝ) := by
    have h1 := le_trans (Finset.card_le_card hsub) (card_range_coprime_le N M hM1)
    exact_mod_cast h1
  have hdiv : ((N / M + 1 : ℕ) : ℝ) ≤ (N : ℝ) / (M : ℝ) + 1 := by
    push_cast
    linarith [Nat.cast_div_le (m := N) (n := M) (α := ℝ)]
  calc
    (((Finset.range N).filter (fun n => ¬ p ∣ φ n)).card : ℝ)
        ≤ ((N / M + 1 : ℕ) : ℝ) * (φ M : ℝ) := hcard1
    _ ≤ ((N : ℝ) / (M : ℝ) + 1) * ((M : ℝ) * η) :=
          mul_le_mul hdiv hphiM (Nat.cast_nonneg _) (by positivity)
    _ = η * (N : ℝ) + (M : ℝ) * η := by
          field_simp [hMpos.ne']

private lemma eventually_card_exists_prime_not_dvd_totient (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (((Finset.range N).filter (fun n => ∃ p ∈ S, ¬ p ∣ φ n)).card : ℝ) ≤ ε * (N : ℝ) := by
  induction S using Finset.induction generalizing ε with
  | empty =>
    refine Eventually.of_forall fun N => ?_
    simp only [Finset.notMem_empty, false_and, exists_false, Finset.filter_false,
      Finset.card_empty, Nat.cast_zero]
    positivity
  | @insert p s hps ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    obtain ⟨C, hC⟩ := card_range_not_dvd_totient_le hp (η := ε / 4) (by linarith)
    have hp_ev : ∀ᶠ N : ℕ in atTop,
        (((Finset.range N).filter (fun n => ¬ p ∣ φ n)).card : ℝ) ≤ (ε / 2) * (N : ℝ) := by
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (4 * C / ε)
      refine eventually_atTop.mpr ⟨N₀, fun N hN => ?_⟩
      have hCN : C ≤ (ε / 4) * (N : ℝ) := by
        have h1 : 4 * C / ε < (N : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast hN)
        have h2 : 4 * C < (N : ℝ) * ε := (div_lt_iff₀ hε).mp h1
        linarith
      linarith [hC N]
    have hs_ev := ih hs (half_pos hε)
    filter_upwards [hp_ev, hs_ev] with N hNp hNs
    have hsub : (Finset.range N).filter (fun n => ∃ q ∈ insert p s, ¬ q ∣ φ n) ⊆
        (Finset.range N).filter (fun n => ¬ p ∣ φ n) ∪
        (Finset.range N).filter (fun n => ∃ q ∈ s, ¬ q ∣ φ n) := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_insert] at hn ⊢
      rcases hn.2 with ⟨q, rfl | hqs, hnd⟩
      · exact Or.inl ⟨hn.1, hnd⟩
      · exact Or.inr ⟨hn.1, ⟨q, hqs, hnd⟩⟩
    have hcard :
        (((Finset.range N).filter (fun n => ∃ q ∈ insert p s, ¬ q ∣ φ n)).card : ℝ) ≤
        (((Finset.range N).filter (fun n => ¬ p ∣ φ n)).card : ℝ) +
        (((Finset.range N).filter (fun n => ∃ q ∈ s, ¬ q ∣ φ n)).card : ℝ) := by
      have h1 := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      exact_mod_cast h1
    linarith

/-! ### Section 5: Main density-one theorem -/

private lemma hasDensity_one_general (f : ℕ → ℕ)
    (hf : (fun n ↦ (f n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ))) :
    {n : ℕ | φ (n - φ n) + f n < φ n}.HasDensity 1 := by
  classical
  refine hasDensity_one_of_compl_small _ fun ε hε => ?_
  let ε' : ℝ := min ε 1
  have hε'pos : 0 < ε' := lt_min hε zero_lt_one
  have hε'le : ε' ≤ ε := min_le_left _ _
  let δ : ℝ := ε' / 16
  have hδpos : 0 < δ := by positivity
  let y : ℕ := ⌈16 / (ε' * δ)⌉₊ + 1
  have hy1 : 1 ≤ y := Nat.succ_le_succ (Nat.zero_le _)
  have hy_bound : (4 : ℝ) / (δ * (y : ℝ)) ≤ ε' / 4 := by
    have h1 : 16 / (ε' * δ) < (y : ℝ) := by
      have hceil : 16 / (ε' * δ) ≤ (⌈16 / (ε' * δ)⌉₊ : ℝ) := Nat.le_ceil _
      push_cast [y]
      linarith
    have h2 : 16 < (y : ℝ) * (ε' * δ) := (div_lt_iff₀ (mul_pos hε'pos hδpos)).mp h1
    have hden : 0 < δ * (y : ℝ) := mul_pos hδpos (by exact_mod_cast (by omega : 0 < y))
    rw [div_le_iff₀ hden]
    linarith
  have hfo := hf.bound (c := δ ^ 2 / 4) (by positivity)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hfo
  let N₀ : ℕ := max N₁ 2
  have hN₀2 : 2 ≤ N₀ := le_max_right _ _
  have hf_bound : ∀ n : ℕ, N₀ ≤ n → (f n : ℝ) ≤ (δ ^ 2 / 4) * (n : ℝ) := by
    intro n hn
    have h := hN₁ n (le_trans (le_max_left _ _) hn)
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Nat.cast_nonneg (f n)), abs_of_nonneg (Nat.cast_nonneg n)] at h
    exact h
  let Py : Finset ℕ := (Finset.Icc 1 y).filter Nat.Prime
  have hPy : ∀ p ∈ Py, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have hE3_ev := eventually_card_exists_prime_not_dvd_totient Py hPy (ε := ε' / 4) (by linarith)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (4 * (N₀ : ℝ) / ε')
  have hE4_ev : ∀ᶠ N : ℕ in atTop, (N₀ : ℝ) ≤ (ε' / 4) * (N : ℝ) := by
    refine eventually_atTop.mpr ⟨N₂, fun N hN => ?_⟩
    have h1 : 4 * (N₀ : ℝ) / ε' < (N : ℝ) := lt_of_lt_of_le hN₂ (by exact_mod_cast hN)
    have h2 : 4 * (N₀ : ℝ) < (N : ℝ) * ε' := (div_lt_iff₀ hε'pos).mp h1
    linarith
  filter_upwards [hE3_ev, hE4_ev] with N hE3 hE4
  let E1 : Finset ℕ := (Finset.range N).filter (fun n => 1 ≤ n ∧ (φ n : ℝ) < δ * (n : ℝ))
  let E2 : Finset ℕ := (Finset.range N).filter (fun n => 1 ≤ n ∧ δ / 4 ≤ 1 - largePrimeProd y n)
  let E3 : Finset ℕ := (Finset.range N).filter (fun n => ∃ p ∈ Py, ¬ p ∣ φ n)
  let E4 : Finset ℕ := (Finset.range N).filter (fun n => n < N₀)
  have hE1_bound : (E1.card : ℝ) ≤ (ε' / 4) * (N : ℝ) := by
    have hE1_sub : E1 ⊆ Finset.Icc 1 N := by
      intro n hn
      simp only [E1, Finset.mem_filter, Finset.mem_range] at hn
      simp only [Finset.mem_Icc]
      exact ⟨hn.2.1, hn.1.le⟩
    have hsum1 : (E1.card : ℝ) * (1 / δ) ≤ ∑ n ∈ E1, (n : ℝ) / (φ n : ℝ) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun n hn => ?_
      simp only [E1, Finset.mem_filter] at hn
      have hphipos : (0 : ℝ) < (φ n : ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < n)
      rw [div_le_div_iff₀ hδpos hphipos]
      linarith [hn.2.2]
    have hsum2 : ∑ n ∈ E1, (n : ℝ) / (φ n : ℝ) ≤ ∑ n ∈ Finset.Icc 1 N, (n : ℝ) / (φ n : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hE1_sub fun n _ _ => by positivity
    have hsum3 := sum_div_totient_le N
    have hmul : (E1.card : ℝ) * (1 / δ) ≤ 3 * (N : ℝ) := le_trans hsum1 (le_trans hsum2 hsum3)
    have hcard : (E1.card : ℝ) ≤ 3 * δ * (N : ℝ) := by
      have := mul_le_mul_of_nonneg_right hmul hδpos.le
      rw [mul_assoc, one_div_mul_cancel hδpos.ne', mul_one] at this
      linarith
    have : 3 * δ ≤ ε' / 4 := by
      dsimp only [δ]
      linarith
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have hE2_bound : (E2.card : ℝ) ≤ (ε' / 4) * (N : ℝ) := by
    have hE2_sub : E2 ⊆ Finset.Icc 1 N := by
      intro n hn
      simp only [E2, Finset.mem_filter, Finset.mem_range] at hn
      simp only [Finset.mem_Icc]
      exact ⟨hn.2.1, hn.1.le⟩
    have hsum1 : (E2.card : ℝ) * (δ / 4) ≤ ∑ n ∈ E2, (1 - largePrimeProd y n) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun n hn => (Finset.mem_filter.mp hn).2.2
    have hsum2 : ∑ n ∈ E2, (1 - largePrimeProd y n) ≤
        ∑ n ∈ Finset.Icc 1 N, (1 - largePrimeProd y n) :=
      Finset.sum_le_sum_of_subset_of_nonneg hE2_sub fun n _ _ => by
        linarith [largePrimeProd_le_one y n]
    have hsum3 := sum_one_sub_largePrimeProd_le y N hy1
    have hmul : (E2.card : ℝ) * (δ / 4) ≤ (N : ℝ) / (y : ℝ) :=
      le_trans hsum1 (le_trans hsum2 hsum3)
    have hcard : (E2.card : ℝ) ≤ (4 / (δ * (y : ℝ))) * (N : ℝ) := by
      have hpos4 : (0 : ℝ) < 4 / δ := by positivity
      have := mul_le_mul_of_nonneg_right hmul hpos4.le
      have hlhs : (E2.card : ℝ) * (δ / 4) * (4 / δ) = (E2.card : ℝ) := by
        field_simp [hδpos.ne']
      have hrhs : (N : ℝ) / (y : ℝ) * (4 / δ) = (4 / (δ * (y : ℝ))) * (N : ℝ) := by ring
      rw [hlhs, hrhs] at this
      exact this
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have hE4_bound : (E4.card : ℝ) ≤ (ε' / 4) * (N : ℝ) := by
    have hE4_sub : E4 ⊆ Finset.range N₀ := fun n hn =>
      Finset.mem_range.mpr (Finset.mem_filter.mp hn).2
    have hcard : (E4.card : ℝ) ≤ (N₀ : ℝ) := by
      have h1 := Finset.card_le_card hE4_sub
      rw [Finset.card_range] at h1
      exact_mod_cast h1
    exact le_trans hcard hE4
  have hcover : (Finset.range N).filter (· ∉ {n : ℕ | φ (n - φ n) + f n < φ n}) ⊆
      E1 ∪ E2 ∪ E3 ∪ E4 := by
    intro n hn
    simp only [Finset.mem_filter, Set.mem_ofPred_eq] at hn
    by_contra hnot
    simp only [Finset.mem_union, not_or, E1, E2, E3, E4, Finset.mem_filter, hn.1, true_and,
      not_and, not_lt, not_le, not_exists, not_not] at hnot
    rcases hnot with ⟨⟨⟨hnotE1, hnotE2⟩, hnotE3⟩, hN₀n⟩
    have hn2 : 2 ≤ n := le_trans hN₀2 hN₀n
    have hn1 : 1 ≤ n := by omega
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hphi_ge : δ * (n : ℝ) ≤ (φ n : ℝ) := hnotE1 hn1
    have hphi_div_ge : δ ≤ (φ n : ℝ) / (n : ℝ) := (le_div_iff₀ hnR).mpr hphi_ge
    have hBy_lt : 1 - largePrimeProd y n < δ / 4 := hnotE2 hn1
    have hfn_le : (f n : ℝ) ≤ (δ ^ 2 / 4) * (n : ℝ) := hf_bound n hN₀n
    have hphi_lt_n : φ n < n := Nat.totient_lt n (by omega)
    have hsub_pos : 0 < n - φ n := by omega
    have hsub_ne : n - φ n ≠ 0 := by omega
    have hpf_sub : n.primeFactors.filter (· ≤ y) ⊆ (n - φ n).primeFactors := by
      intro p hp
      simp only [Finset.mem_filter] at hp
      have hpr := Nat.prime_of_mem_primeFactors hp.1
      have hpn := Nat.dvd_of_mem_primeFactors hp.1
      have hpPy : p ∈ Py := by
        simp only [Py, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hpr.one_le, hp.2⟩, hpr⟩
      have hpphi : p ∣ φ n := hnotE3 p hpPy
      have hpsub : p ∣ n - φ n := Nat.dvd_sub hpn hpphi
      exact Nat.mem_primeFactors.mpr ⟨hpr, hpsub, hsub_ne⟩
    have hphi_sub_div :
        (φ (n - φ n) : ℝ) / ((n - φ n : ℕ) : ℝ) ≤ smallPrimeProd y n := by
      have hsubR : ((n - φ n : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hsub_ne
      rw [totient_cast_real_eq (n - φ n), mul_div_cancel_left₀ _ hsubR]
      refine prod_le_prod_of_subset_of_le_one hpf_sub (fun p hp => ?_) (fun p hp => ?_)
      · have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_le
        have hpR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp1
        have : (1 : ℝ) / (p : ℝ) ≤ 1 := div_le_one_of_le₀ hpR (by linarith)
        linarith
      · have : (0 : ℝ) ≤ (1 : ℝ) / (p : ℝ) := by positivity
        linarith
    have hsub_cast : ((n - φ n : ℕ) : ℝ) = (n : ℝ) - (φ n : ℝ) :=
      Nat.cast_sub hphi_lt_n.le
    have hsub_posR : (0 : ℝ) < (n : ℝ) - (φ n : ℝ) := by
      rw [← hsub_cast]
      exact_mod_cast hsub_pos
    have hphi_sub_le : (φ (n - φ n) : ℝ) ≤ ((n : ℝ) - (φ n : ℝ)) * smallPrimeProd y n := by
      rw [hsub_cast] at hphi_sub_div
      linarith [(div_le_iff₀ hsub_posR).mp hphi_sub_div]
    have hphi_eq : (φ n : ℝ) = (n : ℝ) * smallPrimeProd y n * largePrimeProd y n := by
      have h := totient_div_eq_small_mul_large y hn1
      have h' := (div_eq_iff hnR.ne').mp h
      linarith
    have hAy_ge : δ ≤ smallPrimeProd y n := by
      have h := totient_div_eq_small_mul_large y hn1
      have hB1 := largePrimeProd_le_one y n
      have hA0 := smallPrimeProd_nonneg y n
      nlinarith
    have hdiff_id :
        (n : ℝ) * smallPrimeProd y n * largePrimeProd y n -
          ((n : ℝ) - (φ n : ℝ)) * smallPrimeProd y n =
        (n : ℝ) * smallPrimeProd y n * ((φ n : ℝ) / (n : ℝ) - (1 - largePrimeProd y n)) := by
      field_simp [hnR.ne']
      ring
    have hgap : (3 * δ ^ 2 / 4) * (n : ℝ) < (φ n : ℝ) - (φ (n - φ n) : ℝ) := by
      have hfactor : 3 * δ / 4 < (φ n : ℝ) / (n : ℝ) - (1 - largePrimeProd y n) := by linarith
      have hprod_lt :
          (n : ℝ) * δ * (3 * δ / 4) <
            (n : ℝ) * smallPrimeProd y n * ((φ n : ℝ) / (n : ℝ) - (1 - largePrimeProd y n)) := by
        have h1 : (n : ℝ) * δ ≤ (n : ℝ) * smallPrimeProd y n :=
          mul_le_mul_of_nonneg_left hAy_ge hnR.le
        have h2 : (n : ℝ) * δ * (3 * δ / 4) <
            (n : ℝ) * δ * ((φ n : ℝ) / (n : ℝ) - (1 - largePrimeProd y n)) :=
          mul_lt_mul_of_pos_left hfactor (mul_pos hnR hδpos)
        have h3 : (n : ℝ) * δ * ((φ n : ℝ) / (n : ℝ) - (1 - largePrimeProd y n)) ≤
            (n : ℝ) * smallPrimeProd y n * ((φ n : ℝ) / (n : ℝ) - (1 - largePrimeProd y n)) :=
          mul_le_mul_of_nonneg_right h1 (by linarith)
        exact lt_of_lt_of_le h2 h3
      linarith
    have hstrict : (φ (n - φ n) : ℝ) + (f n : ℝ) < (φ n : ℝ) := by
      have hδ2 : 0 < δ ^ 2 * (n : ℝ) := by positivity
      linarith
    have hnat : φ (n - φ n) + f n < φ n := by
      exact_mod_cast hstrict
    exact hn.2 hnat
  have hcard_tot :
      (((Finset.range N).filter (· ∉ {n : ℕ | φ (n - φ n) + f n < φ n})).card : ℝ) ≤
        (E1.card : ℝ) + (E2.card : ℝ) + (E3.card : ℝ) + (E4.card : ℝ) := by
    have h1 : ((Finset.range N).filter (· ∉ {n : ℕ | φ (n - φ n) + f n < φ n})).card ≤
        (E1 ∪ E2 ∪ E3 ∪ E4).card := Finset.card_le_card hcover
    have h2 : (E1 ∪ E2 ∪ E3 ∪ E4).card ≤ E1.card + E2.card + E3.card + E4.card := by
      have a := Finset.card_union_le (E1 ∪ E2 ∪ E3) E4
      have b := Finset.card_union_le (E1 ∪ E2) E3
      have c := Finset.card_union_le E1 E2
      omega
    exact_mod_cast le_trans h1 h2
  have hE3_bound : (E3.card : ℝ) ≤ (ε' / 4) * (N : ℝ) := hE3
  have hεN : ε' * (N : ℝ) ≤ ε * (N : ℝ) :=
    mul_le_mul_of_nonneg_right hε'le (Nat.cast_nonneg N)
  refine le_trans hcard_tot ?_
  linarith

/-! ### Section 6: Public target theorems -/

/--
Let $ϕ(n)$ be the Euler's totient function, then the $n$ satisfies $ϕ(n)>ϕ(n - ϕ(n))$
have asymptotic density 1.
Reference: [LuPo02] Luca, Florian and Pomerance, Carl, On some problems of {M}\polhk akowski-{S}chinzel and {E}rd\H
os concerning the arithmetical functions {$\phi$} and
{$\sigma$}. Colloq. Math.
-/
theorem erdos_1064 : {n | φ n > φ (n - φ n)}.HasDensity 1 := by
  have hset : {n | φ n > φ (n - φ n)} = {n : ℕ | φ (n - φ n) + 0 < φ n} := by
    ext n
    simp
  rw [hset]
  have hzero : (fun n : ℕ ↦ ((0 : ℕ) : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ)) := by
    simpa only [Nat.cast_zero] using Asymptotics.isLittleO_zero (fun n : ℕ ↦ (n : ℝ)) atTop
  exact hasDensity_one_general (fun _ => 0) hzero

open Asymptotics Filter

/--
For any function $f(n)=o(n)$,
we have $\phi(n)>\phi(n-\phi(n))+f(n)$ for almost all $n$.
Reference:
[LuPo02] Luca, Florian and Pomerance, Carl, On some problems of {M}\polhk akowski-{S}chinzel and {E}rd\H
os concerning the arithmetical functions {$\phi$} and
{$\sigma$}. Colloq. Math. (2002), 111--130.
-/
theorem erdos_1064.variants.general_function (f : ℕ → ℕ)
    (hf : (fun n ↦ (f n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ))) :
    {n : ℕ | φ (n - φ n) + f n < φ n}.HasDensity 1 :=
  hasDensity_one_general f hf

end Erdos1064
