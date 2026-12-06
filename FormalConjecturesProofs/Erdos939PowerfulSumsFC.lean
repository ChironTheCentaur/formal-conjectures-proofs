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

/-!
# Erdős Problem 939: Sums of `r`-powerful numbers

We prove all five resolved variants of Erdős Problem 939:

1. `Erdos939.erdos_939.variants.infinite_of_six_le`: for every `r ≥ 6`, there are infinitely many
   coprime `(r - 2)`-element sets of positive `r`-powerful numbers whose sum is `r`-powerful.
   The construction expands `(X + Y)^r - (X - Y)^r` with `X = q^r`, `Y = ((2^(r+1))!)^r` for
   arbitrarily large primes `q`, splitting the `j = 3` binomial term into `⌊r/2⌋ - 2` distinct
   positive multiples of `X^(r-3) Y^3`.
2. `Erdos939.erdos_939.variants.finite`, `seven`, and `eight`: immediate corollaries.
3. `Erdos939.erdos_939.variants.triples`: infinitely many coprime triples `(a, b, c)` of positive
   `3`-powerful numbers with `a + b = c`, proved via Nitaj's elementary descent/ascent recurrence
   starting from `2^3 · 3^5 · 73^3 + 271^3 = 919^3`.

*References:*
- [erdosproblems.com/939](https://www.erdosproblems.com/939)
- Nitaj, A., *On a conjecture of Erdős on 3-powerful numbers*. Bull. London Math. Soc. 27 (1995),
  317-318.
-/

namespace Nat

/--
A natural number $n$ is said to be $k$-full (or $k$-powerful) if for every prime factor $p$ of $n$,
the $k$-th power $p^k$ also divides $n$.
-/
def Full (k : ℕ) (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p^k ∣ n

end Nat

/-- A Finset of numbers is coprime, or relatively prime, if its `gcd` is 1. -/
@[reducible] def Finset.Coprime (S : Finset ℕ) : Prop := S.gcd id = 1

open Nat

namespace Erdos939

def Erdos939Sums (r : ℕ) :=
    {S : Finset ℕ | S.card = r - 2 ∧ S.Coprime ∧ r.Full (∑ s ∈ S, s) ∧
      ∀ s ∈ S, 0 < s ∧ r.Full s}

/-! ### General helpers on `Nat.Full` and `Finset.Coprime` -/

private lemma full_pow_of_le {k m a : ℕ} (hkm : k ≤ m) : k.Full (a ^ m) := by
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hdvd := Nat.dvd_of_mem_primeFactors hp
  have hpa : p ∣ a := hprime.dvd_of_dvd_pow hdvd
  exact dvd_trans (pow_dvd_pow p hkm) (pow_dvd_pow_of_dvd hpa m)

private lemma full_pow (k a : ℕ) : k.Full (a ^ k) :=
  full_pow_of_le le_rfl

private lemma full_mul {k a b : ℕ} (ha : k.Full a) (hb : k.Full b) : k.Full (a * b) := by
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hdvd := Nat.dvd_of_mem_primeFactors hp
  have hne : a * b ≠ 0 := (Nat.mem_primeFactors.mp hp).2.2
  have ha0 : a ≠ 0 := left_ne_zero_of_mul hne
  have hb0 : b ≠ 0 := right_ne_zero_of_mul hne
  rcases hprime.dvd_mul.mp hdvd with hpa | hpb
  · exact dvd_mul_of_dvd_left (ha p (Nat.mem_primeFactors.mpr ⟨hprime, hpa, ha0⟩)) b
  · exact dvd_mul_of_dvd_right (hb p (Nat.mem_primeFactors.mpr ⟨hprime, hpb, hb0⟩)) a

private lemma full_mul_pow_of_dvd {k c x : ℕ} (hcx : c ∣ x) : k.Full (c * x ^ k) := by
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hdvd := Nat.dvd_of_mem_primeFactors hp
  have hpx : p ∣ x := by
    rcases hprime.dvd_mul.mp hdvd with hpc | hpxk
    · exact dvd_trans hpc hcx
    · exact hprime.dvd_of_dvd_pow hpxk
  exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hpx k) c

private lemma finset_coprime_of_mem {S : Finset ℕ} {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S)
    (h : Nat.Coprime a b) : S.Coprime := by
  unfold Finset.Coprime
  have h1 : S.gcd id ∣ a := Finset.gcd_dvd ha
  have h2 : S.gcd id ∣ b := Finset.gcd_dvd hb
  exact Nat.eq_one_of_dvd_one (h ▸ Nat.dvd_gcd h1 h2)

/-! ### Part 1: Infinitely many `(r - 2)`-term sums of `r`-powerful numbers for `r ≥ 6` -/

private lemma add_pow_eq_sub_pow_add_sum_odd {X Y r : ℕ} (hYX : Y ≤ X) :
    (X + Y) ^ r = (X - Y) ^ r +
      ∑ j ∈ (Finset.range (r + 1)).filter Odd, 2 * r.choose j * X ^ (r - j) * Y ^ j := by
  have hz :
      ((X : ℤ) + (Y : ℤ)) ^ r - ((X : ℤ) - (Y : ℤ)) ^ r =
        ∑ j ∈ (Finset.range (r + 1)).filter Odd,
          (2 : ℤ) * (r.choose j : ℤ) * (X : ℤ) ^ (r - j) * (Y : ℤ) ^ j := by
    have h1 : ((X : ℤ) + (Y : ℤ)) ^ r =
        ∑ j ∈ Finset.range (r + 1), (Y : ℤ) ^ j * (X : ℤ) ^ (r - j) * (r.choose j : ℤ) := by
      rw [add_comm (X : ℤ) (Y : ℤ), add_pow]
    have h2 : ((X : ℤ) - (Y : ℤ)) ^ r =
        ∑ j ∈ Finset.range (r + 1), (-(Y : ℤ)) ^ j * (X : ℤ) ^ (r - j) * (r.choose j : ℤ) := by
      rw [sub_eq_add_neg, add_comm (X : ℤ) (-(Y : ℤ)), add_pow]
    rw [h1, h2, ← Finset.sum_sub_distrib, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : Odd j
    · simp [hj, hj.neg_pow]
      ring
    · simp [hj, (Nat.not_odd_iff_even.mp hj).neg_pow]
  have hz' :
      (((X + Y) ^ r : ℕ) : ℤ) =
        (((X - Y) ^ r +
          ∑ j ∈ (Finset.range (r + 1)).filter Odd,
            2 * r.choose j * X ^ (r - j) * Y ^ j : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub hYX]
    linarith
  exact_mod_cast hz'

private lemma card_filter_odd_range (n : ℕ) :
    ((Finset.range n).filter Odd).card = n / 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with hk
    · rw [Finset.card_insert_of_notMem (by simp), ih]
      rcases hk with ⟨t, rfl⟩
      omega
    · rw [ih]
      rcases Nat.not_odd_iff_even.mp hk with ⟨t, rfl⟩
      omega

private lemma sum_range_succ_eq (k : ℕ) :
    ∑ i ∈ Finset.range k, (i + 1) = k * (k + 1) / 2 := by
  have h : 2 * ∑ i ∈ Finset.range k, (i + 1) = k * (k + 1) := by
    induction k with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  rw [← h, Nat.mul_div_cancel_left _ (by norm_num)]

private lemma six_mul_choose_three (r : ℕ) :
    6 * r.choose 3 = r * (r - 1) * (r - 2) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose r 3
  simp [Nat.descFactorial_succ, Nat.factorial] at h
  linarith

private lemma choose_le_two_pow (r j : ℕ) : r.choose j ≤ 2 ^ r := by
  by_cases hj : j ≤ r
  · calc r.choose j
        ≤ ∑ m ∈ Finset.range (r + 1), r.choose m :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      _ = 2 ^ r := Nat.sum_range_choose r
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    exact Nat.zero_le _

/-- Number of split summands assigned to the `j = 3` binomial term. -/
private def splitCount (r : ℕ) : ℕ := r - 2 - (r + 1) / 2

/-- Distinct positive coefficients splitting `2 * r.choose 3` into `splitCount r` parts. -/
private def splitCoeff (r i : ℕ) : ℕ :=
  if i < splitCount r - 1 then i + 1 else 2 * r.choose 3 - (splitCount r - 1) * splitCount r / 2

private lemma splitCount_pos {r : ℕ} (hr : 6 ≤ r) : 1 ≤ splitCount r := by
  unfold splitCount
  omega

private lemma splitCoeff_top_bound {r : ℕ} (hr : 6 ≤ r) :
    (splitCount r - 1) * splitCount r / 2 + (splitCount r - 1) < 2 * r.choose 3 := by
  set m := splitCount r
  have hm1 : 1 ≤ m := splitCount_pos hr
  have hm2 : 2 * m ≤ r - 4 := by
    change 2 * (r - 2 - (r + 1) / 2) ≤ r - 4
    omega
  have hch := six_mul_choose_three r
  have hhalf : 2 * ((m - 1) * m / 2) ≤ (m - 1) * m := Nat.mul_div_le _ 2
  have hineq : 3 * ((m - 1) * m) + 6 * (m - 1) < 2 * (r * (r - 1) * (r - 2)) := by
    have h1 : m ≤ r - 4 := by omega
    have h1' : m - 1 ≤ r - 4 := by omega
    have h2 : (m - 1) * m ≤ (r - 4) * (r - 4) := Nat.mul_le_mul h1' h1
    have h3 : 3 * ((r - 4) * (r - 4)) + 6 * (r - 4) < 2 * (r * (r - 1) * (r - 2)) := by
      have hr1 : 1 ≤ r := by omega
      have hr2 : 2 ≤ r := by omega
      have hr4 : 4 ≤ r := by omega
      zify [hr1, hr2, hr4]
      nlinarith
    linarith
  omega

private lemma splitCoeff_pos {r i : ℕ} (hr : 6 ≤ r) : 0 < splitCoeff r i := by
  unfold splitCoeff
  split_ifs
  · omega
  · have h := splitCoeff_top_bound hr
    omega

private lemma splitCoeff_le {r i : ℕ} (hr : 6 ≤ r) :
    splitCoeff r i ≤ 2 * r.choose 3 := by
  unfold splitCoeff
  split_ifs with h
  · have hb := splitCoeff_top_bound hr
    omega
  · exact Nat.sub_le _ _

private lemma splitCoeff_strictMonoOn {r : ℕ} (hr : 6 ≤ r) {i j : ℕ}
    (hi : i < splitCount r) (hj : j < splitCount r) (hij : i < j) :
    splitCoeff r i < splitCoeff r j := by
  unfold splitCoeff
  have hb := splitCoeff_top_bound hr
  split_ifs with h1 h2 h2
  · omega
  · omega
  · omega
  · omega

private lemma sum_splitCoeff {r : ℕ} (hr : 6 ≤ r) :
    ∑ i ∈ Finset.range (splitCount r), splitCoeff r i = 2 * r.choose 3 := by
  have hm1 : 1 ≤ splitCount r := splitCount_pos hr
  have hm_eq : splitCount r = (splitCount r - 1) + 1 := by omega
  have hsub : (splitCount r - 1) * splitCount r / 2 ≤ 2 * r.choose 3 := by
    have hb := splitCoeff_top_bound hr
    omega
  conv_lhs => rw [hm_eq]
  rw [Finset.sum_range_succ]
  have hleft : ∑ i ∈ Finset.range (splitCount r - 1), splitCoeff r i =
      (splitCount r - 1) * splitCount r / 2 := by
    have hcongr : ∑ i ∈ Finset.range (splitCount r - 1), splitCoeff r i =
        ∑ i ∈ Finset.range (splitCount r - 1), (i + 1) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i < splitCount r - 1 := Finset.mem_range.mp hi
      simp [splitCoeff, hi']
    rw [hcongr, sum_range_succ_eq, ← hm_eq]
  have hright : splitCoeff r (splitCount r - 1) =
      2 * r.choose 3 - (splitCount r - 1) * splitCount r / 2 := by
    simp [splitCoeff]
  rw [hleft, hright, Nat.add_sub_of_le hsub]

private lemma factorization_term {r B q c j : ℕ}
    (hq : q.Prime) (hqB : ¬ q ∣ B) (hqc : ¬ q ∣ c) (hc0 : c ≠ 0) (hB0 : B ≠ 0) :
    (c * (q ^ r) ^ (r - j) * (B ^ r) ^ j).factorization q = r * (r - j) := by
  have hq0 : q ≠ 0 := hq.ne_zero
  have h1 : (q ^ r) ^ (r - j) = q ^ (r * (r - j)) := by rw [← pow_mul]
  have h2 : (B ^ r) ^ j = B ^ (r * j) := by rw [← pow_mul]
  rw [h1, h2, Nat.factorization_mul (mul_ne_zero hc0 (pow_ne_zero _ hq0)) (pow_ne_zero _ hB0),
    Nat.factorization_mul hc0 (pow_ne_zero _ hq0)]
  simp [Nat.factorization_pow, hq.factorization_self,
    Nat.factorization_eq_zero_of_not_dvd hqc,
    Nat.factorization_eq_zero_of_not_dvd hqB]

private lemma exists_erdos939Sum_of_prime {r q : ℕ} (hr : 6 ≤ r) (hq : q.Prime)
    (hq_gt : 3 * (2 ^ (r + 1)).factorial < q) :
    ∃ S ∈ Erdos939Sums r, ∑ s ∈ S, s = (q ^ r + ((2 ^ (r + 1)).factorial) ^ r) ^ r := by
  set M := 2 ^ (r + 1)
  set B := M.factorial
  set X := q ^ r
  set Y := B ^ r
  have hB_pos : 0 < B := Nat.factorial_pos M
  have hB0 : B ≠ 0 := hB_pos.ne'
  have hq_pos : 0 < q := hq.pos
  have hBq : B < q := by omega
  have hq_not_dvd_B : ¬ q ∣ B := Nat.not_dvd_of_pos_of_lt hB_pos hBq
  have hcop_qB : Nat.Coprime q B := hq.coprime_iff_not_dvd.mpr hq_not_dvd_B
  have hYX_lt : Y < X := Nat.pow_lt_pow_left hBq (by omega)
  have hYX : Y ≤ X := hYX_lt.le
  have hX_pos : 0 < X := pow_pos hq_pos r
  have hY_pos : 0 < Y := pow_pos hB_pos r
  have hXY_pos : 0 < X - Y := Nat.sub_pos_of_lt hYX_lt
  have h2B_le_q : 2 * B ≤ q := by omega
  have h2r_ge : 3 ≤ 2 ^ r := by
    have : 2 ^ 6 ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
    omega
  have hXY_ge_2Y : 2 * Y ≤ X - Y := by
    have hX_ge : 3 * Y ≤ X := by
      calc 3 * Y ≤ 2 ^ r * B ^ r := Nat.mul_le_mul_right Y h2r_ge
        _ = (2 * B) ^ r := (mul_pow 2 B r).symm
        _ ≤ q ^ r := Nat.pow_le_pow_left h2B_le_q r
    omega
  have hXY_pow_gt : 2 * Y ^ r < (X - Y) ^ r := by
    have h2r_gt : 2 < 2 ^ r := by omega
    calc 2 * Y ^ r < 2 ^ r * Y ^ r := Nat.mul_lt_mul_of_pos_right h2r_gt (pow_pos hY_pos r)
      _ = (2 * Y) ^ r := (mul_pow 2 Y r).symm
      _ ≤ (X - Y) ^ r := Nat.pow_le_pow_left hXY_ge_2Y r
  have hq_not_dvd_XY : ¬ q ∣ X - Y := by
    intro hdiv
    have hqX : q ∣ X := dvd_pow_self q (by omega)
    have hqY : q ∣ Y := by
      have hsub : Y = X - (X - Y) := by omega
      rw [hsub]
      exact Nat.dvd_sub hqX hdiv
    exact hq_not_dvd_B (hq.dvd_of_dvd_pow hqY)
  have hfac_XY : ((X - Y) ^ r).factorization q = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hdiv
    exact hq_not_dvd_XY (hq.dvd_of_dvd_pow hdiv)
  -- Helper: any `1 ≤ c ≤ M` divides `B` and is not divisible by `q`.
  have hM_dvd : ∀ c, 0 < c → c ≤ M → c ∣ B := fun c hc1 hc2 => Nat.dvd_factorial hc1 hc2
  have hM_not_dvd : ∀ c, 0 < c → c ≤ M → ¬ q ∣ c := fun c hc1 hc2 hqc =>
    hq_not_dvd_B (dvd_trans hqc (hM_dvd c hc1 hc2))
  have h2ch_le_M : ∀ j, 2 * r.choose j ≤ M := fun j => by
    calc 2 * r.choose j ≤ 2 * 2 ^ r := Nat.mul_le_mul_left 2 (choose_le_two_pow r j)
      _ = 2 ^ (r + 1) := by ring
  -- Odd indices in `0..r`
  set O := (Finset.range (r + 1)).filter Odd
  have h3O : 3 ∈ O := by
    simp only [O, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, ⟨1, rfl⟩⟩
  have h1O : 1 ∈ O := by
    simp only [O, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, ⟨0, rfl⟩⟩
  set O' := O.erase 3
  have h1O' : 1 ∈ O' := Finset.mem_erase.mpr ⟨by omega, h1O⟩
  have hO_card : O.card = (r + 1) / 2 := card_filter_odd_range (r + 1)
  have hO'_card : O'.card = (r + 1) / 2 - 1 := by
    rw [Finset.card_erase_of_mem h3O, hO_card]
  -- Define the three pieces `S0`, `S1`, `S2`
  let f1 : ℕ → ℕ := fun j => 2 * r.choose j * X ^ (r - j) * Y ^ j
  let f2 : ℕ → ℕ := fun i => splitCoeff r i * X ^ (r - 3) * Y ^ 3
  let S0 : Finset ℕ := {(X - Y) ^ r}
  let S1 : Finset ℕ := O'.image f1
  let S2 : Finset ℕ := (Finset.range (splitCount r)).image f2
  let S : Finset ℕ := S0 ∪ (S1 ∪ S2)
  -- `q`-adic valuations of `f1` and `f2`
  have hfac_f1 : ∀ j ∈ O, (f1 j).factorization q = r * (r - j) := by
    intro j hj
    have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
    have hc_pos : 0 < 2 * r.choose j := Nat.mul_pos (by norm_num) (Nat.choose_pos hjr)
    have hqc : ¬ q ∣ 2 * r.choose j := hM_not_dvd _ hc_pos (h2ch_le_M j)
    exact factorization_term hq hq_not_dvd_B hqc hc_pos.ne' hB0
  have hfac_f2 : ∀ i ∈ Finset.range (splitCount r), (f2 i).factorization q = r * (r - 3) := by
    intro i _
    have hc_pos : 0 < splitCoeff r i := splitCoeff_pos hr
    have hc_le : splitCoeff r i ≤ M := le_trans (splitCoeff_le hr) (h2ch_le_M 3)
    have hqc : ¬ q ∣ splitCoeff r i := hM_not_dvd _ hc_pos hc_le
    exact factorization_term hq hq_not_dvd_B hqc hc_pos.ne' hB0
  -- Injectivity on `O'` and `range (splitCount r)`
  have hf1_inj : Set.InjOn f1 O' := by
    intro j1 hj1 j2 hj2 heq
    have hj1O : j1 ∈ O := Finset.mem_of_mem_erase hj1
    have hj2O : j2 ∈ O := Finset.mem_of_mem_erase hj2
    have hj1r : j1 ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj1O).1)
    have hj2r : j2 ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj2O).1)
    have hfac := congrArg (fun n => n.factorization q) heq
    rw [hfac_f1 j1 hj1O, hfac_f1 j2 hj2O] at hfac
    have hsub : r - j1 = r - j2 := Nat.eq_of_mul_eq_mul_left (by omega) hfac
    omega
  have hf2_inj : Set.InjOn f2 (Finset.range (splitCount r)) := by
    intro i1 hi1 i2 hi2 heq
    have hi1' : i1 < splitCount r := Finset.mem_range.mp hi1
    have hi2' : i2 < splitCount r := Finset.mem_range.mp hi2
    have hZ_pos : 0 < X ^ (r - 3) * Y ^ 3 :=
      Nat.mul_pos (pow_pos hX_pos _) (pow_pos hY_pos _)
    have hmul : splitCoeff r i1 * (X ^ (r - 3) * Y ^ 3) =
        splitCoeff r i2 * (X ^ (r - 3) * Y ^ 3) := by
      simpa [f2, mul_assoc] using heq
    have hc_eq : splitCoeff r i1 = splitCoeff r i2 :=
      Nat.eq_of_mul_eq_mul_right hZ_pos hmul
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := splitCoeff_strictMonoOn hr hi1' hi2' hlt
      omega
    · have := splitCoeff_strictMonoOn hr hi2' hi1' hgt
      omega
  -- Pairwise disjointness of `S0`, `S1`, `S2`
  have hdisj12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨j, hjO', rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨i, hi, heq⟩
    have hjO : j ∈ O := Finset.mem_of_mem_erase hjO'
    have hj3 : j ≠ 3 := (Finset.mem_erase.mp hjO').1
    have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hjO).1)
    have hfac := congrArg (fun n => n.factorization q) heq
    rw [hfac_f2 i hi, hfac_f1 j hjO] at hfac
    have hsub : r - 3 = r - j := Nat.eq_of_mul_eq_mul_left (by omega) hfac
    omega
  have hdisj0_12 : Disjoint S0 (S1 ∪ S2) := by
    rw [Finset.disjoint_left]
    intro x hx0 hx12
    have hx_eq : x = (X - Y) ^ r := Finset.mem_singleton.mp hx0
    subst hx_eq
    rcases Finset.mem_union.mp hx12 with hx1 | hx2
    · rcases Finset.mem_image.mp hx1 with ⟨j, hjO', heq⟩
      have hjO : j ∈ O := Finset.mem_of_mem_erase hjO'
      have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hjO).1)
      have hfac := congrArg (fun n => n.factorization q) heq
      rw [hfac_f1 j hjO, hfac_XY] at hfac
      have hj_eq : j = r := by
        have : r - j = 0 := by nlinarith
        omega
      rw [hj_eq] at heq
      have hf1r : f1 r = 2 * Y ^ r := by simp [f1]
      rw [hf1r] at heq
      omega
    · rcases Finset.mem_image.mp hx2 with ⟨i, hi, heq⟩
      have hfac := congrArg (fun n => n.factorization q) heq
      rw [hfac_f2 i hi, hfac_XY] at hfac
      have : 0 < r * (r - 3) := Nat.mul_pos (by omega) (by omega)
      omega
  -- Cardinality of `S`
  have hS_card : S.card = r - 2 := by
    rw [Finset.card_union_of_disjoint hdisj0_12, Finset.card_union_of_disjoint hdisj12,
      Finset.card_singleton, Finset.card_image_of_injOn hf1_inj,
      Finset.card_image_of_injOn hf2_inj, hO'_card, Finset.card_range]
    unfold splitCount
    omega
  -- Sum of `S`
  have hS_sum : ∑ s ∈ S, s = (X + Y) ^ r := by
    rw [Finset.sum_union hdisj0_12, Finset.sum_union hdisj12,
      Finset.sum_singleton, Finset.sum_image (fun a ha b hb h => hf1_inj ha hb h),
      Finset.sum_image (fun a ha b hb h => hf2_inj ha hb h)]
    have hsum2 : ∑ i ∈ Finset.range (splitCount r), f2 i = f1 3 := by
      have hpull : ∑ i ∈ Finset.range (splitCount r), f2 i =
          (∑ i ∈ Finset.range (splitCount r), splitCoeff r i) * (X ^ (r - 3) * Y ^ 3) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [f2, mul_assoc]
      rw [hpull, sum_splitCoeff hr]
      simp [f1, mul_assoc]
    rw [hsum2, Finset.sum_erase_add O f1 h3O, ← add_pow_eq_sub_pow_add_sum_odd hYX]
  -- Coprimality of `S`: `(X - Y)^r ∈ S` and `f1 1 ∈ S` are coprime
  have hcop_XY_B : Nat.Coprime (X - Y) B := by
    refine Nat.coprime_of_dvd fun p hp hd1 hd2 => ?_
    have hpY : p ∣ Y := dvd_trans hd2 (dvd_pow_self B (by omega))
    have hpX : p ∣ X := by
      have hadd : X = (X - Y) + Y := by omega
      rw [hadd]
      exact dvd_add hd1 hpY
    have hpq : p ∣ q := hp.dvd_of_dvd_pow hpX
    exact hp.not_dvd_one (hcop_qB ▸ Nat.dvd_gcd hpq hd2)
  have hcop_XY_q : Nat.Coprime (X - Y) q := by
    refine Nat.coprime_of_dvd fun p hp hd1 hd2 => ?_
    have hpX : p ∣ X := dvd_trans hd2 (dvd_pow_self q (by omega))
    have hpY : p ∣ Y := by
      have hsub : Y = X - (X - Y) := by omega
      rw [hsub]
      exact Nat.dvd_sub hpX hd1
    have hpB : p ∣ B := hp.dvd_of_dvd_pow hpY
    exact hp.not_dvd_one (hcop_qB ▸ Nat.dvd_gcd hd2 hpB)
  have hcop_S : S.Coprime := by
    have haS : (X - Y) ^ r ∈ S :=
      Finset.mem_union_left _ (Finset.mem_singleton_self _)
    have hbS : f1 1 ∈ S :=
      Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem f1 h1O'))
    have hcop_c1 : Nat.Coprime (X - Y) (2 * r.choose 1) :=
      hcop_XY_B.coprime_dvd_right (hM_dvd _ (by simp; omega) (h2ch_le_M 1))
    have hcop_X : Nat.Coprime (X - Y) (X ^ (r - 1)) :=
      (hcop_XY_q.pow_right r).pow_right (r - 1)
    have hcop_Y : Nat.Coprime (X - Y) (Y ^ 1) :=
      (hcop_XY_B.pow_right r).pow_right 1
    have hcop_ab : Nat.Coprime ((X - Y) ^ r) (f1 1) :=
      ((hcop_c1.mul_right hcop_X).mul_right hcop_Y).pow_left r
    exact finset_coprime_of_mem haS hbS hcop_ab
  -- Every element of `S` is positive and `r`-full
  have hS_elem : ∀ s ∈ S, 0 < s ∧ r.Full s := by
    intro s hs
    rcases Finset.mem_union.mp hs with hs0 | hs12
    · rw [Finset.mem_singleton.mp hs0]
      exact ⟨pow_pos hXY_pos r, full_pow r (X - Y)⟩
    · rcases Finset.mem_union.mp hs12 with hs1 | hs2
      · rcases Finset.mem_image.mp hs1 with ⟨j, hjO', rfl⟩
        have hjO : j ∈ O := Finset.mem_of_mem_erase hjO'
        have hj_odd : Odd j := (Finset.mem_filter.mp hjO).2
        have hj_pos : 1 ≤ j := by rcases hj_odd with ⟨t, rfl⟩; omega
        have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hjO).1)
        have hc_pos : 0 < 2 * r.choose j := Nat.mul_pos (by norm_num) (Nat.choose_pos hjr)
        refine ⟨Nat.mul_pos (Nat.mul_pos hc_pos (pow_pos hX_pos _)) (pow_pos hY_pos _), ?_⟩
        have hrew : f1 j = (2 * r.choose j) * (q ^ (r - j) * B ^ j) ^ r := by
          simp only [f1, X, Y, mul_pow, ← pow_mul]
          ring
        rw [hrew]
        refine full_mul_pow_of_dvd ?_
        exact dvd_trans (hM_dvd _ hc_pos (h2ch_le_M j))
          (dvd_mul_of_dvd_right (dvd_pow_self B (by omega)) _)
      · rcases Finset.mem_image.mp hs2 with ⟨i, _, rfl⟩
        have hc_pos : 0 < splitCoeff r i := splitCoeff_pos hr
        have hc_le : splitCoeff r i ≤ M := le_trans (splitCoeff_le hr) (h2ch_le_M 3)
        refine ⟨Nat.mul_pos (Nat.mul_pos hc_pos (pow_pos hX_pos _)) (pow_pos hY_pos _), ?_⟩
        have hrew : f2 i = splitCoeff r i * (q ^ (r - 3) * B ^ 3) ^ r := by
          simp only [f2, X, Y, mul_pow, ← pow_mul]
          ring
        rw [hrew]
        refine full_mul_pow_of_dvd ?_
        exact dvd_trans (hM_dvd _ hc_pos hc_le)
          (dvd_mul_of_dvd_right (dvd_pow_self B (by omega)) _)
  refine ⟨S, ⟨hS_card, hcop_S, ?_, hS_elem⟩, hS_sum⟩
  rw [hS_sum]
  exact full_pow r (X + Y)

theorem erdos_939.variants.infinite_of_six_le : ∀ r ≥ 6, (Erdos939Sums r).Infinite := by
  intro r hr hfin
  set F := hfin.toFinset
  set N := F.sup (fun S => ∑ s ∈ S, s)
  set B := (2 ^ (r + 1)).factorial
  obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (max (3 * B) N + 1)
  have hq_gt_3B : 3 * B < q := by omega
  have hq_gt_N : N < q := by omega
  obtain ⟨S, hS_mem, hS_sum⟩ := exists_erdos939Sum_of_prime hr hq_prime hq_gt_3B
  have hle : ∑ s ∈ S, s ≤ N := Finset.le_sup (f := fun T => ∑ s ∈ T, s) (hfin.mem_toFinset.mpr hS_mem)
  have hq_le_sum : q ≤ ∑ s ∈ S, s := by
    rw [hS_sum]
    have h1 : q ≤ q ^ r := Nat.le_self_pow (by omega) q
    have h2 : q ^ r ≤ q ^ r + B ^ r := Nat.le_add_right _ _
    have h3 : q ^ r + B ^ r ≤ (q ^ r + B ^ r) ^ r := Nat.le_self_pow (by omega) _
    exact le_trans h1 (le_trans h2 h3)
  omega

theorem erdos_939.variants.finite : ¬ ∀ r ≥ 4, (Erdos939Sums r).Finite := by
  intro h
  exact erdos_939.variants.infinite_of_six_le 6 (by omega) (h 6 (by omega))

theorem erdos_939.variants.seven : (Erdos939Sums 7).Nonempty :=
  (erdos_939.variants.infinite_of_six_le 7 (by omega)).nonempty

theorem erdos_939.variants.eight : (Erdos939Sums 8).Nonempty :=
  (erdos_939.variants.infinite_of_six_le 8 (by omega)).nonempty

/-! ### Part 2: Infinitely many coprime `3`-powerful triples `a + b = c` (Nitaj 1995) -/

private structure NitajState where
  a : ℕ
  b : ℕ
  c : ℕ
  ha_pos : 0 < a
  hb_pos : 0 < b
  habc : a + b = c
  hcop : Nat.Coprime a b
  ha_full : (3).Full a
  hb_full : (3).Full b
  hc_full : (3).Full c
  h3_dvd : 3 ∣ a * b * c

private lemma nitajState_ne (s : NitajState) : s.a ≠ s.b := by
  intro heq
  have hb1 : s.b = 1 := by
    have h := s.hcop
    rw [heq] at h
    simpa [Nat.Coprime] using h
  have hc2 : s.c = 2 := by
    have := s.habc
    omega
  have h2mem : 2 ∈ (2 : ℕ).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_rfl, by norm_num⟩
  have h8 : 2 ^ 3 ∣ 2 := by
    have hfull := s.hc_full
    rw [hc2] at hfull
    exact hfull 2 h2mem
  norm_num at h8

private def nitajBase : NitajState where
  a := 2 ^ 3 * 3 ^ 5 * 73 ^ 3
  b := 271 ^ 3
  c := 919 ^ 3
  ha_pos := by norm_num
  hb_pos := by norm_num
  habc := by norm_num
  hcop := by
    have h2 : Nat.Coprime 2 271 := by decide
    have h3 : Nat.Coprime 3 271 := by decide
    have h73 : Nat.Coprime 73 271 := by decide
    exact (((h2.pow_left 3).mul_left (h3.pow_left 5)).mul_left (h73.pow_left 3)).pow_right 3
  ha_full := full_mul (full_mul (full_pow 3 2) (full_pow_of_le (by omega))) (full_pow 3 73)
  hb_full := full_pow 3 271
  hc_full := full_pow 3 919
  h3_dvd := by
    refine ⟨2 ^ 3 * 3 ^ 4 * 73 ^ 3 * 271 ^ 3 * 919 ^ 3, ?_⟩
    ring

private def nitajNext (s : NitajState) : NitajState :=
  let u := max s.a s.b
  let v := min s.a s.b
  have hne : s.a ≠ s.b := nitajState_ne s
  have huv_lt : v < u := by
    simp only [u, v]
    omega
  have hvu : v ≤ u := huv_lt.le
  have hv_pos : 0 < v := by
    simp only [v]
    exact lt_min s.ha_pos s.hb_pos
  have hu_pos : 0 < u := lt_trans hv_pos huv_lt
  have huvc : u + v = s.c := by
    change max s.a s.b + min s.a s.b = s.c
    linarith [max_add_min s.a s.b, s.habc]
  have huv_cop : Nat.Coprime u v := by
    rcases le_total s.a s.b with h | h
    · simp only [u, v, max_eq_right h, min_eq_left h]
      exact s.hcop.symm
    · simp only [u, v, max_eq_left h, min_eq_right h]
      exact s.hcop
  have hu_full : (3).Full u := by
    rcases le_total s.a s.b with h | h
    · simpa [u, max_eq_right h] using s.hb_full
    · simpa [u, max_eq_left h] using s.ha_full
  have hv_full : (3).Full v := by
    rcases le_total s.a s.b with h | h
    · simpa [v, min_eq_left h] using s.ha_full
    · simpa [v, min_eq_right h] using s.hb_full
  have h3_uvc : 3 ∣ u * v * s.c := by
    have hprod : u * v = s.a * s.b := by
      rcases le_total s.a s.b with h | h
      · simp [u, v, max_eq_right h, min_eq_left h, mul_comm]
      · simp [u, v, max_eq_left h, min_eq_right h]
    rw [hprod]
    exact s.h3_dvd
  { a := s.c * (u - v) ^ 3
    b := v * (2 * u + v) ^ 3
    c := u * (u + 2 * v) ^ 3
    ha_pos := Nat.mul_pos (by omega) (pow_pos (Nat.sub_pos_of_lt huv_lt) 3)
    hb_pos := Nat.mul_pos hv_pos (pow_pos (by omega) 3)
    habc := by
      have hz :
          ((s.c * (u - v) ^ 3 + v * (2 * u + v) ^ 3 : ℕ) : ℤ) =
            ((u * (u + 2 * v) ^ 3 : ℕ) : ℤ) := by
        rw [← huvc]
        push_cast [Nat.cast_sub hvu]
        ring
      exact_mod_cast hz
    hcop := by
      refine Nat.coprime_of_dvd fun p hp hpa hpb => ?_
      rcases hp.dvd_mul.mp hpb with hpv | hp2uv3
      · rcases hp.dvd_mul.mp hpa with hpc | hpuv3
        · rw [← huvc] at hpc
          have hpu : p ∣ u := (Nat.dvd_add_left hpv).mp hpc
          exact hp.not_dvd_one (huv_cop ▸ Nat.dvd_gcd hpu hpv)
        · have hpuv : p ∣ u - v := hp.dvd_of_dvd_pow hpuv3
          have hpu : p ∣ u := by
            have : u = (u - v) + v := by omega
            rw [this]
            exact dvd_add hpuv hpv
          exact hp.not_dvd_one (huv_cop ▸ Nat.dvd_gcd hpu hpv)
      · by_cases hpv : p ∣ v
        · rcases hp.dvd_mul.mp hpa with hpc | hpuv3
          · rw [← huvc] at hpc
            have hpu : p ∣ u := (Nat.dvd_add_left hpv).mp hpc
            exact hp.not_dvd_one (huv_cop ▸ Nat.dvd_gcd hpu hpv)
          · have hpuv : p ∣ u - v := hp.dvd_of_dvd_pow hpuv3
            have hpu : p ∣ u := by
              have : u = (u - v) + v := by omega
              rw [this]
              exact dvd_add hpuv hpv
            exact hp.not_dvd_one (huv_cop ▸ Nat.dvd_gcd hpu hpv)
        · have hp2uv : p ∣ 2 * u + v := hp.dvd_of_dvd_pow hp2uv3
          rcases hp.dvd_mul.mp hpa with hpc | hpuv3
          · rw [← huvc] at hpc
            have hpu : p ∣ u := by
              have : 2 * u + v = u + (u + v) := by omega
              rw [this] at hp2uv
              exact (Nat.dvd_add_left hpc).mp hp2uv
            have : p ∣ v := (Nat.dvd_add_right hpu).mp hpc
            exact hpv this
          · have hpuv : p ∣ u - v := hp.dvd_of_dvd_pow hpuv3
            have hp3u : p ∣ 3 * u := by
              have : 3 * u = (2 * u + v) + (u - v) := by omega
              rw [this]
              exact dvd_add hp2uv hpuv
            have hp3v : p ∣ 3 * v := by
              have : 2 * u + v = 3 * v + 2 * (u - v) := by omega
              rw [this] at hp2uv
              exact (Nat.dvd_add_left (dvd_mul_of_dvd_right hpuv 2)).mp hp2uv
            have hp3 : p ∣ 3 := by
              by_contra hnot3
              have hpv' : p ∣ v := (hp.dvd_mul.mp hp3v).resolve_left hnot3
              exact hpv hpv'
            have hp_eq : p = 3 :=
              (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hp3
            subst hp_eq
            rw [← huvc] at h3_uvc
            have h3_cases : 3 ∣ u ∨ 3 ∣ v ∨ 3 ∣ u + v := by
              rcases Nat.prime_three.dvd_mul.mp h3_uvc with h3uv | h3c
              · rcases Nat.prime_three.dvd_mul.mp h3uv with h3u | h3v
                · exact Or.inl h3u
                · exact Or.inr (Or.inl h3v)
              · exact Or.inr (Or.inr h3c)
            omega
    ha_full := full_mul s.hc_full (full_pow 3 (u - v))
    hb_full := full_mul hv_full (full_pow 3 (2 * u + v))
    hc_full := full_mul hu_full (full_pow 3 (u + 2 * v))
    h3_dvd := by
      have hmul : s.c * (u - v) ^ 3 * (v * (2 * u + v) ^ 3) * (u * (u + 2 * v) ^ 3) =
          (u * v * s.c) * ((u - v) ^ 3 * (2 * u + v) ^ 3 * (u + 2 * v) ^ 3) := by
        ring
      rw [hmul]
      exact dvd_mul_of_dvd_left h3_uvc _ }

private lemma nitajNext_c_lt (s : NitajState) : s.c < (nitajNext s).c := by
  change s.c < max s.a s.b * (max s.a s.b + 2 * min s.a s.b) ^ 3
  have huvc : max s.a s.b + min s.a s.b = s.c := by
    have h := max_add_min s.a s.b
    linarith [s.habc]
  have hu : 1 ≤ max s.a s.b := le_trans s.ha_pos (le_max_left _ _)
  have hv : 1 ≤ min s.a s.b := le_min s.ha_pos s.hb_pos
  have h1 : s.c < max s.a s.b + 2 * min s.a s.b := by omega
  have h2 : max s.a s.b + 2 * min s.a s.b ≤ (max s.a s.b + 2 * min s.a s.b) ^ 3 :=
    Nat.le_self_pow (by norm_num) _
  have h3 : (max s.a s.b + 2 * min s.a s.b) ^ 3 ≤
      max s.a s.b * (max s.a s.b + 2 * min s.a s.b) ^ 3 :=
    Nat.le_mul_of_pos_left _ hu
  omega

private def nitajSeq : ℕ → NitajState
  | 0 => nitajBase
  | n + 1 => nitajNext (nitajSeq n)

theorem erdos_939.variants.triples :
    {(a,b,c) | ({a, b, c} : Finset ℕ).Coprime ∧
      0 < a ∧ 0 < b ∧
      (3).Full a ∧ (3).Full b ∧ (3).Full c ∧
      a + b = c}.Infinite := by
  let f : ℕ → ℕ × ℕ × ℕ := fun n => ((nitajSeq n).a, (nitajSeq n).b, (nitajSeq n).c)
  have hc_strict : StrictMono (fun n => (nitajSeq n).c) :=
    strictMono_nat_of_lt_succ fun n => nitajNext_c_lt (nitajSeq n)
  have hf_inj : Function.Injective f := by
    intro m n h
    apply hc_strict.injective
    exact congrArg (fun t => t.2.2) h
  refine Set.infinite_of_injective_forall_mem hf_inj fun n => ?_
  set s := nitajSeq n
  refine ⟨?_, s.ha_pos, s.hb_pos, s.ha_full, s.hb_full, s.hc_full, s.habc⟩
  exact finset_coprime_of_mem (by simp [s]) (by simp [s]) s.hcop

end Erdos939
