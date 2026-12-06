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

Statements and definitions in `Erdos1136` are copied verbatim from
`google-deepmind/formal-conjectures` @ `3c015386985e` (Apache-2.0,
© The Formal Conjectures Authors): `FormalConjectures/ErdosProblems/1136.lean`.
-/
module

public import Mathlib
public import FormalConjecturesProofs.Erdos12DivisibilityFC

/-!
# Erdős Problem 1136: sets avoiding pairwise sums equal to powers of two

This file proves the three density variants of Erdős Problem 1136:

* `Erdos1136.erdos_1136.variants.multiples_of_three`: the multiples of `3` avoid powers of `2` as
  pairwise sums and have natural density `1 / 3`.
* `Erdos1136.erdos_1136.variants.mueller`: Müller's set
  `{n | ∃ i, n ≡ 3 * 2 ^ i [MOD 2 ^ (i + 2)]}` avoids powers of `2` as pairwise sums and has
  natural density `1 / 2`.
* `Erdos1136.erdos_1136.variants.upper_bound`: any set of natural numbers avoiding powers of `2`
  as pairwise sums has lower natural density at most `1 / 2`.

*References:*
- [erdosproblems.com/1136](https://www.erdosproblems.com/1136)
- Müller, J. C., *On the maximum density of sets with no two elements summing to a power of two*
  (2011).
-/

@[expose] public section

open Filter
open scoped Topology

namespace Erdos1136

/-- A set `A ⊆ ℕ` avoids powers of two if no two elements of `A` (not necessarily distinct) sum to
a power of two. -/
def AvoidsPowersOfTwo (A : Set ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ k : ℕ, a + b ≠ 2 ^ k

/-- Müller's construction of a set of density `1 / 2` avoiding powers of two as pairwise sums:
the numbers congruent to `3 * 2 ^ i (mod 2 ^ (i + 2))` for some `i : ℕ`. -/
def muellerSet : Set ℕ := {n | ∃ i : ℕ, n ≡ 3 * 2 ^ i [MOD 2 ^ (i + 2)]}

/-! ### Partial density and residue-class counting -/

private lemma partialDensity_univ_eq (S : Set ℕ) [DecidablePred (· ∈ S)] (N : ℕ) :
    S.partialDensity Set.univ N = (((Finset.range N).filter (· ∈ S)).card : ℝ) / (N : ℝ) := by
  have h1 : (S ∩ Set.univ) ∩ Set.Iio N = ↑((Finset.range N).filter (· ∈ S)) := by
    ext x
    simp [and_comm]
  have h2 : Set.univ ∩ Set.Iio N = ↑(Finset.range N) := by
    ext x
    simp
  simp only [Set.partialDensity, h1, h2, Set.ncard_coe_finset, Finset.card_range]

private lemma card_filter_modEq (m r N : ℕ) (hr : r < m) :
    ((Finset.range N).filter (fun n => n ≡ r [MOD m])).card =
      N / m + if r < N % m then 1 else 0 := by
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le r) hr
  set k := N / m + if r < N % m then 1 else 0
  have hiff : ∀ q : ℕ, q * m + r < N ↔ q < k := by
    intro q
    have hdiv := Nat.div_add_mod N m
    have hmod : N % m < m := Nat.mod_lt N hm
    constructor
    · intro hlt
      by_contra hge
      have hle : k ≤ q := Nat.le_of_not_lt hge
      by_cases hrm : r < N % m
      · have hk : k = N / m + 1 := by simp [k, hrm]
        have hq : N / m + 1 ≤ q := by omega
        have hqm : (N / m + 1) * m ≤ q * m := Nat.mul_le_mul_right m hq
        linarith
      · have hk : k = N / m := by simp [k, hrm]
        have hq : N / m ≤ q := by omega
        have hqm : (N / m) * m ≤ q * m := Nat.mul_le_mul_right m hq
        linarith
    · intro hlt
      by_cases hrm : r < N % m
      · have hk : k = N / m + 1 := by simp [k, hrm]
        have hq : q ≤ N / m := by omega
        have hqm : q * m ≤ (N / m) * m := Nat.mul_le_mul_right m hq
        linarith
      · have hk : k = N / m := by simp [k, hrm]
        have hq : q + 1 ≤ N / m := by omega
        calc q * m + r < q * m + m := by omega
          _ = (q + 1) * m := by ring
          _ ≤ (N / m) * m := Nat.mul_le_mul_right m hq
          _ = m * (N / m) := mul_comm _ _
          _ ≤ N := by omega
  have hset : (Finset.range N).filter (fun n => n ≡ r [MOD m]) =
      (Finset.range k).image (fun q => q * m + r) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Nat.ModEq,
      Nat.mod_eq_of_lt hr]
    constructor
    · rintro ⟨hn, hmod⟩
      refine ⟨n / m, ?_, ?_⟩
      · rw [← hiff]
        have hdiv := Nat.div_add_mod n m
        have : n / m * m + r = n := by
          rw [mul_comm, ← hmod]
          exact hdiv
        omega
      · rw [mul_comm, ← hmod]
        exact Nat.div_add_mod n m
    · rintro ⟨q, hq, rfl⟩
      refine ⟨(hiff q).mpr hq, ?_⟩
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  rw [hset, Finset.card_image_of_injective _ (fun a b hab => by
    exact Nat.eq_of_mul_eq_mul_right hm (Nat.add_right_cancel hab)), Finset.card_range]

private lemma abs_card_filter_modEq_sub_le_one (m r N : ℕ) (hr : r < m) :
    |(((Finset.range N).filter (fun n => n ≡ r [MOD m])).card : ℝ) - (N : ℝ) / (m : ℝ)| ≤ 1 := by
  rw [card_filter_modEq m r N hr]
  have hm_nat : 0 < m := lt_of_le_of_lt (Nat.zero_le r) hr
  have hm : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_nat
  have hdiv : (m : ℝ) * ((N / m : ℕ) : ℝ) + ((N % m : ℕ) : ℝ) = (N : ℝ) := by
    exact_mod_cast Nat.div_add_mod N m
  have hmod_lt : ((N % m : ℕ) : ℝ) < (m : ℝ) := Nat.cast_lt.mpr (Nat.mod_lt N hm_nat)
  have hmod_nonneg : (0 : ℝ) ≤ ((N % m : ℕ) : ℝ) := Nat.cast_nonneg _
  have hdiv_le : ((N / m : ℕ) : ℝ) ≤ (N : ℝ) / (m : ℝ) := by
    rw [le_div_iff₀ hm]
    linarith
  have hdiv_gt : (N : ℝ) / (m : ℝ) - 1 < ((N / m : ℕ) : ℝ) := by
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hm]
    linarith
  rw [abs_le]
  split_ifs <;> push_cast <;> constructor <;> linarith

private lemma hasDensity_modEq (m r : ℕ) (hr : r < m) :
    Set.HasDensity {n : ℕ | n ≡ r [MOD m]} (1 / (m : ℝ)) := by
  unfold Set.HasDensity
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / ε)
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (le_max_right N₀ 1) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN0 : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (le_max_left N₀ 1) hN
  have hmne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le r) hr)).ne'
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  rw [Real.dist_eq, partialDensity_univ_eq]
  have habs := abs_card_filter_modEq_sub_le_one m r N hr
  have hdiff :
      (((Finset.range N).filter (fun n => n ≡ r [MOD m])).card : ℝ) / (N : ℝ) - 1 / (m : ℝ) =
      ((((Finset.range N).filter (fun n => n ≡ r [MOD m])).card : ℝ) - (N : ℝ) / (m : ℝ)) /
        (N : ℝ) := by
    field_simp
  change |(((Finset.range N).filter (fun n => n ≡ r [MOD m])).card : ℝ) / (N : ℝ) -
    1 / (m : ℝ)| < ε
  rw [hdiff, abs_div, abs_of_pos hNpos]
  calc |(((Finset.range N).filter (fun n => n ≡ r [MOD m])).card : ℝ) - (N : ℝ) / (m : ℝ)| /
        (N : ℝ)
      ≤ 1 / (N : ℝ) := div_le_div_of_nonneg_right habs hNpos.le
    _ < ε := by
        rw [div_lt_iff₀ hNpos]
        have h1 : 1 / ε < (N : ℝ) := lt_of_lt_of_le hN₀ hN0
        rw [div_lt_iff₀ hε] at h1
        linarith

/-! ### Multiples of three -/

theorem erdos_1136.variants.multiples_of_three :
    AvoidsPowersOfTwo {n : ℕ | 3 ∣ n} ∧ Set.HasDensity {n : ℕ | 3 ∣ n} (1 / 3) := by
  constructor
  · intro a ha b hb k h
    have h3 : 3 ∣ 2 ^ k := by
      rw [← h]
      exact dvd_add ha hb
    have h32 : 3 ∣ 2 := (by norm_num : Nat.Prime 3).dvd_of_dvd_pow h3
    norm_num at h32
  · have hset : {n : ℕ | 3 ∣ n} = {n : ℕ | n ≡ 0 [MOD 3]} := by
      ext n
      simp [Nat.ModEq, Nat.dvd_iff_mod_eq_zero]
    rw [hset]
    simpa using hasDensity_modEq 3 0 (by norm_num)

/-! ### Müller's construction of density `1 / 2` -/

private lemma not_dvd_two_pow_of_odd_gt_one {m k : ℕ} (hodd : Odd m) (hgt : 1 < m)
    (hdvd : m ∣ 2 ^ k) : False := by
  rw [Nat.dvd_prime_pow Nat.prime_two] at hdvd
  rcases hdvd with ⟨l, -, rfl⟩
  rcases l with _ | l
  · omega
  · rcases hodd with ⟨t, ht⟩
    have : 2 ^ (l + 1) = 2 * 2 ^ l := by ring
    omega

private lemma three_mul_pow_lt (i : ℕ) : 3 * 2 ^ i < 2 ^ (i + 2) := by
  have hpow : 2 ^ (i + 2) = 4 * 2 ^ i := by ring
  have hpos : 0 < 2 ^ i := by positivity
  omega

private lemma mem_muellerClass_iff (i n : ℕ) :
    n ≡ 3 * 2 ^ i [MOD 2 ^ (i + 2)] ↔ ∃ u : ℕ, n = 2 ^ i * (4 * u + 3) := by
  have hlt := three_mul_pow_lt i
  simp only [Nat.ModEq, Nat.mod_eq_of_lt hlt]
  constructor
  · intro hmod
    refine ⟨n / 2 ^ (i + 2), ?_⟩
    have hdiv := Nat.div_add_mod n (2 ^ (i + 2))
    rw [hmod] at hdiv
    have hpow : 2 ^ (i + 2) = 4 * 2 ^ i := by ring
    calc n = 2 ^ (i + 2) * (n / 2 ^ (i + 2)) + 3 * 2 ^ i := hdiv.symm
      _ = 4 * 2 ^ i * (n / 2 ^ (i + 2)) + 3 * 2 ^ i := by rw [hpow]
      _ = 2 ^ i * (4 * (n / 2 ^ (i + 2)) + 3) := by ring
  · rintro ⟨u, rfl⟩
    have hre : 2 ^ i * (4 * u + 3) = 3 * 2 ^ i + u * 2 ^ (i + 2) := by ring
    rw [hre, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]

private lemma muellerClass_dvd_and_not_dvd {i n : ℕ} (hn : n ≡ 3 * 2 ^ i [MOD 2 ^ (i + 2)]) :
    2 ^ i ∣ n ∧ ¬ 2 ^ (i + 1) ∣ n := by
  rcases (mem_muellerClass_iff i n).mp hn with ⟨u, rfl⟩
  refine ⟨⟨4 * u + 3, rfl⟩, ?_⟩
  rintro ⟨c, hc⟩
  have hpos : 0 < 2 ^ i := by positivity
  have hmul : 2 ^ i * (4 * u + 3) = 2 ^ i * (2 * c) := by
    calc 2 ^ i * (4 * u + 3) = 2 ^ (i + 1) * c := hc
      _ = 2 ^ i * (2 * c) := by ring
  have heq : 4 * u + 3 = 2 * c := Nat.eq_of_mul_eq_mul_left hpos hmul
  omega

private lemma muellerClass_disjoint {i j n : ℕ} (hi : n ≡ 3 * 2 ^ i [MOD 2 ^ (i + 2)])
    (hj : n ≡ 3 * 2 ^ j [MOD 2 ^ (j + 2)]) : i = j := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · exfalso
    exact (muellerClass_dvd_and_not_dvd hi).2
      ((Nat.pow_dvd_pow 2 hij).trans (muellerClass_dvd_and_not_dvd hj).1)
  · rfl
  · exfalso
    exact (muellerClass_dvd_and_not_dvd hj).2
      ((Nat.pow_dvd_pow 2 hji).trans (muellerClass_dvd_and_not_dvd hi).1)

private lemma avoidsPowersOfTwo_muellerSet : AvoidsPowersOfTwo muellerSet := by
  intro a ha b hb k hsum
  rcases ha with ⟨i, hi⟩
  rcases hb with ⟨j, hj⟩
  wlog hij : i ≤ j generalizing a b i j
  · exact this b a (by rw [add_comm]; exact hsum) j hj i hi (by omega)
  rcases (mem_muellerClass_iff i a).mp hi with ⟨u, rfl⟩
  rcases (mem_muellerClass_iff j b).mp hj with ⟨v, rfl⟩
  rcases eq_or_lt_of_le hij with rfl | hlt
  · have hdvd : 2 * u + 2 * v + 3 ∣ 2 ^ k := by
      refine ⟨2 ^ (i + 1), ?_⟩
      rw [← hsum]
      ring
    exact not_dvd_two_pow_of_odd_gt_one ⟨u + v + 1, by ring⟩ (by omega) hdvd
  · set d := j - i - 1
    have hj_eq : j = i + (d + 1) := by omega
    have hpow : 2 ^ j = 2 ^ i * (2 * 2 ^ d) := by
      rw [hj_eq]
      ring
    set m := 4 * u + 3 + 2 * 2 ^ d * (4 * v + 3)
    have hdvd : m ∣ 2 ^ k := by
      refine ⟨2 ^ i, ?_⟩
      rw [← hsum, hpow]
      dsimp [m]
      ring
    have hodd : Odd m := ⟨2 * u + 1 + 2 ^ d * (4 * v + 3), by dsimp [m]; ring⟩
    have hgt : 1 < m := by dsimp [m]; omega
    exact not_dvd_two_pow_of_odd_gt_one hodd hgt hdvd

private lemma sum_inv_two_pow_add_two (K : ℕ) :
    (∑ i ∈ Finset.range K, (1 : ℝ) / (2 ^ (i + 2) : ℝ)) = 1 / 2 - 1 / (2 ^ (K + 1) : ℝ) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : (2 ^ (K + 1 + 1) : ℝ) = 2 * (2 ^ (K + 1) : ℝ) := by ring
    rw [h1]
    ring

private lemma hasDensity_muellerSet : muellerSet.HasDensity (1 / 2) := by
  classical
  unfold Set.HasDensity
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
  have hK' : (1 : ℝ) / (2 ^ K : ℝ) < ε / 2 := by
    simpa [one_div, inv_pow] using hK
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (((K : ℝ) + 1) / (ε / 2))
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (le_max_right N₀ 1) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN0 : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (le_max_left N₀ 1) hN
  rw [Real.dist_eq, partialDensity_univ_eq]
  let F : ℕ → Finset ℕ := fun i => (Finset.range N).filter (fun n => n ≡ 3 * 2 ^ i [MOD 2 ^ (i + 2)])
  let M : Finset ℕ := (Finset.range N).filter (· ∈ muellerSet)
  let T : Finset ℕ := (Finset.range N).filter (fun n => n ≡ 0 [MOD 2 ^ K])
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range K) : Set ℕ) F := by
    intro i _ j _ hij
    simp only [Function.onFun, Finset.disjoint_left]
    intro n hni hnj
    simp only [F, Finset.mem_filter] at hni hnj
    exact hij (muellerClass_disjoint hni.2 hnj.2)
  have hbi_card : ((Finset.range K).biUnion F).card = ∑ i ∈ Finset.range K, (F i).card :=
    Finset.card_biUnion hdisj
  have hsub_lo : (Finset.range K).biUnion F ⊆ M := by
    intro n hn
    simp only [Finset.mem_biUnion, Finset.mem_range, F, Finset.mem_filter] at hn
    rcases hn with ⟨i, -, hnN, hmod⟩
    simp only [M, Finset.mem_filter, Finset.mem_range]
    exact ⟨hnN, ⟨i, hmod⟩⟩
  have hsub_hi : M ⊆ (Finset.range K).biUnion F ∪ T := by
    intro n hn
    simp only [M, Finset.mem_filter, Finset.mem_range] at hn
    rcases hn with ⟨hnN, ⟨i, hmod⟩⟩
    rw [Finset.mem_union]
    by_cases hiK : i < K
    · left
      simp only [Finset.mem_biUnion, Finset.mem_range, F, Finset.mem_filter]
      exact ⟨i, hiK, hnN, hmod⟩
    · right
      dsimp only [T]
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨hnN, Nat.modEq_zero_iff_dvd.mpr ?_⟩
      exact (Nat.pow_dvd_pow 2 (Nat.le_of_not_lt hiK)).trans (muellerClass_dvd_and_not_dvd hmod).1
  have hM_lo_nat : ∑ i ∈ Finset.range K, (F i).card ≤ M.card := by
    rw [← hbi_card]
    exact Finset.card_le_card hsub_lo
  have hM_hi_nat : M.card ≤ (∑ i ∈ Finset.range K, (F i).card) + T.card := by
    calc M.card ≤ ((Finset.range K).biUnion F ∪ T).card := Finset.card_le_card hsub_hi
      _ ≤ ((Finset.range K).biUnion F).card + T.card := Finset.card_union_le _ _
      _ = (∑ i ∈ Finset.range K, (F i).card) + T.card := by rw [hbi_card]
  have hF_lo : ∀ i : ℕ, (N : ℝ) / (2 ^ (i + 2) : ℝ) - 1 ≤ ((F i).card : ℝ) := by
    intro i
    have h := (abs_le.mp (abs_card_filter_modEq_sub_le_one (2 ^ (i + 2)) (3 * 2 ^ i) N
      (three_mul_pow_lt i))).1
    push_cast at h
    linarith
  have hF_hi : ∀ i : ℕ, ((F i).card : ℝ) ≤ (N : ℝ) / (2 ^ (i + 2) : ℝ) + 1 := by
    intro i
    have h := (abs_le.mp (abs_card_filter_modEq_sub_le_one (2 ^ (i + 2)) (3 * 2 ^ i) N
      (three_mul_pow_lt i))).2
    push_cast at h
    linarith
  have hT_hi : (T.card : ℝ) ≤ (N : ℝ) / (2 ^ K : ℝ) + 1 := by
    have h := (abs_le.mp (abs_card_filter_modEq_sub_le_one (2 ^ K) 0 N (by positivity))).2
    push_cast at h
    linarith
  have hsum_lo :
      (N : ℝ) * (∑ i ∈ Finset.range K, (1 : ℝ) / (2 ^ (i + 2) : ℝ)) - (K : ℝ) ≤ (M.card : ℝ) := by
    have h1 : (∑ i ∈ Finset.range K, ((N : ℝ) / (2 ^ (i + 2) : ℝ) - 1)) ≤
        ∑ i ∈ Finset.range K, ((F i).card : ℝ) :=
      Finset.sum_le_sum (fun i _ => hF_lo i)
    have h2 : (∑ i ∈ Finset.range K, ((F i).card : ℝ)) ≤ (M.card : ℝ) := by
      exact_mod_cast hM_lo_nat
    have h3 : (∑ i ∈ Finset.range K, ((N : ℝ) / (2 ^ (i + 2) : ℝ) - 1)) =
        (N : ℝ) * (∑ i ∈ Finset.range K, (1 : ℝ) / (2 ^ (i + 2) : ℝ)) - (K : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    linarith
  have hsum_hi :
      (M.card : ℝ) ≤
        (N : ℝ) * (∑ i ∈ Finset.range K, (1 : ℝ) / (2 ^ (i + 2) : ℝ)) + (K : ℝ) +
          (N : ℝ) / (2 ^ K : ℝ) + 1 := by
    have h1 : (∑ i ∈ Finset.range K, ((F i).card : ℝ)) ≤
        ∑ i ∈ Finset.range K, ((N : ℝ) / (2 ^ (i + 2) : ℝ) + 1) :=
      Finset.sum_le_sum (fun i _ => hF_hi i)
    have h2 : (M.card : ℝ) ≤ (∑ i ∈ Finset.range K, ((F i).card : ℝ)) + (T.card : ℝ) := by
      exact_mod_cast hM_hi_nat
    have h3 : (∑ i ∈ Finset.range K, ((N : ℝ) / (2 ^ (i + 2) : ℝ) + 1)) =
        (N : ℝ) * (∑ i ∈ Finset.range K, (1 : ℝ) / (2 ^ (i + 2) : ℝ)) + (K : ℝ) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    linarith
  rw [sum_inv_two_pow_add_two K] at hsum_lo hsum_hi
  have h2pow_pos : (0 : ℝ) < (2 ^ K : ℝ) := by positivity
  have h2pow_succ : (1 : ℝ) / (2 ^ (K + 1) : ℝ) = (1 / 2) * (1 / (2 ^ K : ℝ)) := by
    have : (2 ^ (K + 1) : ℝ) = 2 * (2 ^ K : ℝ) := by ring
    rw [this]
    ring
  have hbound_lo : -((1 : ℝ) / (2 ^ K : ℝ) + ((K : ℝ) + 1) / (N : ℝ)) ≤
      (M.card : ℝ) / (N : ℝ) - 1 / 2 := by
    have hdiv : (1 / 2 - 1 / (2 ^ (K + 1) : ℝ)) - (K : ℝ) / (N : ℝ) ≤ (M.card : ℝ) / (N : ℝ) := by
      rw [le_div_iff₀ hNpos]
      have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
      have : ((1 / 2 - 1 / (2 ^ (K + 1) : ℝ)) - (K : ℝ) / (N : ℝ)) * (N : ℝ) =
          (N : ℝ) * (1 / 2 - 1 / (2 ^ (K + 1) : ℝ)) - (K : ℝ) := by
        field_simp
      linarith
    have h1 : (0 : ℝ) ≤ 1 / (2 ^ K : ℝ) := by positivity
    have h2 : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
    have h3 : ((K : ℝ) + 1) / (N : ℝ) = (K : ℝ) / (N : ℝ) + 1 / (N : ℝ) := add_div _ _ _
    linarith
  have hbound_hi : (M.card : ℝ) / (N : ℝ) - 1 / 2 ≤
      (1 : ℝ) / (2 ^ K : ℝ) + ((K : ℝ) + 1) / (N : ℝ) := by
    have hdiv : (M.card : ℝ) / (N : ℝ) ≤
        (1 / 2 - 1 / (2 ^ (K + 1) : ℝ)) + 1 / (2 ^ K : ℝ) + ((K : ℝ) + 1) / (N : ℝ) := by
      rw [div_le_iff₀ hNpos]
      have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
      have h2ne : (2 ^ K : ℝ) ≠ 0 := h2pow_pos.ne'
      have : ((1 / 2 - 1 / (2 ^ (K + 1) : ℝ)) + 1 / (2 ^ K : ℝ) + ((K : ℝ) + 1) / (N : ℝ)) *
          (N : ℝ) =
          (N : ℝ) * (1 / 2 - 1 / (2 ^ (K + 1) : ℝ)) + (K : ℝ) + (N : ℝ) / (2 ^ K : ℝ) + 1 := by
        field_simp
        ring
      linarith
    have h1 : (0 : ℝ) ≤ 1 / (2 ^ K : ℝ) := by positivity
    linarith
  have habs : |(M.card : ℝ) / (N : ℝ) - 1 / 2| ≤
      (1 : ℝ) / (2 ^ K : ℝ) + ((K : ℝ) + 1) / (N : ℝ) :=
    abs_le.mpr ⟨hbound_lo, hbound_hi⟩
  have htail_N : ((K : ℝ) + 1) / (N : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ hNpos]
    have h1 : ((K : ℝ) + 1) / (ε / 2) < (N : ℝ) := lt_of_lt_of_le hN₀ hN0
    rw [div_lt_iff₀ (half_pos hε)] at h1
    linarith
  change |(M.card : ℝ) / (N : ℝ) - 1 / 2| < ε
  linarith

theorem erdos_1136.variants.mueller :
    AvoidsPowersOfTwo muellerSet ∧ muellerSet.HasDensity (1 / 2) :=
  ⟨avoidsPowersOfTwo_muellerSet, hasDensity_muellerSet⟩

/-! ### Upper bound `1 / 2` on lower density -/

private lemma card_avoidsPowersOfTwo_two_pow (A : Set ℕ) [DecidablePred (· ∈ A)]
    (hA : AvoidsPowersOfTwo A) (m : ℕ) :
    ((Finset.range (2 ^ (m + 1))).filter (· ∈ A)).card ≤ 2 ^ m := by
  set H := 2 ^ m
  have hHpos : 1 ≤ H := Nat.one_le_two_pow
  have h2H : 2 ^ (m + 1) = 2 * H := by
    dsimp [H]
    ring
  set S := (Finset.range (2 ^ (m + 1))).filter (· ∈ A)
  have hH_not_mem : H ∉ S := by
    intro hHS
    have hHA : H ∈ A := (Finset.mem_filter.mp hHS).2
    exact hA H hHA H hHA (m + 1) (by omega)
  set S₀ := S.filter (· = 0)
  set S₁ := S.filter (fun x => 1 ≤ x ∧ x < H)
  set S₂ := S.filter (fun x => H < x)
  have hS_sub : S ⊆ S₀ ∪ (S₁ ∪ S₂) := by
    intro x hx
    have hx_ne : x ≠ H := fun h => hH_not_mem (h ▸ hx)
    simp only [Finset.mem_union, S₀, S₁, S₂, Finset.mem_filter, hx, true_and]
    omega
  have hS0_le : S₀.card ≤ 1 := by
    have : S₀ ⊆ {0} := by
      intro x hx
      simp only [S₀, Finset.mem_filter] at hx
      simp [hx.2]
    exact (Finset.card_le_card this).trans (by simp)
  let f : ℕ → ℕ := fun x => 2 * H - x
  have hf_inj : Set.InjOn f (S₂ : Set ℕ) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, S₂, S, Finset.mem_filter, Finset.mem_range] at hx hy
    dsimp [f] at hxy
    omega
  have hS1_sub : S₁ ⊆ Finset.Ico 1 H := by
    intro x hx
    simp only [S₁, Finset.mem_filter] at hx
    exact Finset.mem_Ico.mpr hx.2
  have hS2_img_sub : S₂.image f ⊆ Finset.Ico 1 H := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    simp only [S₂, S, Finset.mem_filter, Finset.mem_range] at hx
    exact Finset.mem_Ico.mpr ⟨by dsimp [f]; omega, by dsimp [f]; omega⟩
  have hdisj : Disjoint S₁ (S₂.image f) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    rcases Finset.mem_image.mp hy2 with ⟨x, hx, hyx⟩
    simp only [S₁, S, Finset.mem_filter, Finset.mem_range] at hy1
    simp only [S₂, S, Finset.mem_filter, Finset.mem_range] at hx
    have hsum : x + y = 2 ^ (m + 1) := by
      dsimp [f] at hyx
      omega
    exact hA x hx.1.2 y hy1.1.2 (m + 1) hsum
  have hS12_le : S₁.card + S₂.card ≤ H - 1 := by
    calc S₁.card + S₂.card
        = S₁.card + (S₂.image f).card := by rw [Finset.card_image_of_injOn hf_inj]
      _ = (S₁ ∪ S₂.image f).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (Finset.Ico 1 H).card := Finset.card_le_card (Finset.union_subset hS1_sub hS2_img_sub)
      _ = H - 1 := Nat.card_Ico 1 H
  calc S.card
      ≤ (S₀ ∪ (S₁ ∪ S₂)).card := Finset.card_le_card hS_sub
    _ ≤ S₀.card + (S₁ ∪ S₂).card := Finset.card_union_le _ _
    _ ≤ S₀.card + (S₁.card + S₂.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
    _ ≤ 1 + (H - 1) := Nat.add_le_add hS0_le hS12_le
    _ = H := by omega

theorem erdos_1136.variants.upper_bound (A : Set ℕ) (hA : AvoidsPowersOfTwo A) :
    A.lowerDensity ≤ 1 / 2 := by
  classical
  unfold Set.lowerDensity
  refine Filter.liminf_le_of_frequently_le ?_ ?_
  · rw [Filter.frequently_atTop]
    intro N
    refine ⟨2 ^ (N + 1), ?_, ?_⟩
    · have h1 : N < 2 ^ N := Nat.lt_two_pow_self
      have h2 : 2 ^ N ≤ 2 ^ (N + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ N)
      omega
    · rw [partialDensity_univ_eq]
      have hcard : (((Finset.range (2 ^ (N + 1))).filter (· ∈ A)).card : ℝ) ≤ (2 ^ N : ℝ) := by
        exact_mod_cast card_avoidsPowersOfTwo_two_pow A hA N
      have hden_pos : (0 : ℝ) < ((2 ^ (N + 1) : ℕ) : ℝ) := by positivity
      calc (((Finset.range (2 ^ (N + 1))).filter (· ∈ A)).card : ℝ) / ((2 ^ (N + 1) : ℕ) : ℝ)
          ≤ (2 ^ N : ℝ) / ((2 ^ (N + 1) : ℕ) : ℝ) := div_le_div_of_nonneg_right hcard hden_pos.le
        _ = 1 / 2 := by
            push_cast
            have hpow : (2 : ℝ) ^ (N + 1) = 2 * (2 : ℝ) ^ N := by ring
            have hne : (2 : ℝ) ^ N ≠ 0 := by positivity
            rw [hpow]
            field_simp
  · refine ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun b => ?_)⟩
    change (0 : ℝ) ≤ A.partialDensity Set.univ b
    unfold Set.partialDensity
    positivity

end Erdos1136
