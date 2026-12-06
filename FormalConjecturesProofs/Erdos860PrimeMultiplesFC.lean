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

set_option autoImplicit false

open Filter Asymptotics

namespace Erdos860

def HasPrimeMultiples (n m L : ℕ) : Prop :=
  ∃ a : Fin (Nat.primeCounting n) → ℕ,
    Function.Injective a ∧ ∀ i, m < a i ∧ a i < m + L ∧ Nat.nth Nat.Prime i.val ∣ a i

noncomputable def h (n : ℕ) : ℕ :=
  sInf {L : ℕ | ∀ m, 1 ≤ m → HasPrimeMultiples n m L}

/-! ### Prime-index correspondence -/

private lemma nth_prime_mem_primesLE {n : ℕ} (i : Fin (Nat.primeCounting n)) :
    Nat.nth Nat.Prime i.val ∈ Nat.primesLE n := by
  rw [Nat.mem_primesLE]
  refine ⟨?_, Nat.prime_nth_prime i.val⟩
  have hlt : Nat.nth Nat.Prime i.val < n + 1 :=
    Nat.nth_lt_of_lt_count i.isLt
  omega

private lemma nth_prime_fin_injective (n : ℕ) :
    Function.Injective (fun i : Fin (Nat.primeCounting n) ↦ Nat.nth Nat.Prime i.val) := by
  intro i j hij
  exact Fin.ext (Nat.nth_injective Nat.infinite_setOfPred_prime hij)

private lemma count_prime_lt_primeCounting {n p : ℕ} (hp : p ∈ Nat.primesLE n) :
    Nat.count Nat.Prime p < Nat.primeCounting n := by
  rw [Nat.mem_primesLE] at hp
  rw [Nat.primeCounting, Nat.primeCounting']
  calc Nat.count Nat.Prime p
      < Nat.count Nat.Prime p + 1 := Nat.lt_succ_self _
    _ = Nat.count Nat.Prime (p + 1) := by simp [Nat.count_succ, hp.2]
    _ ≤ Nat.count Nat.Prime (n + 1) := Nat.count_monotone Nat.Prime (by omega)

/-! ### Multiples in an open interval `(m, m + L)` -/

private def mults (m L d : ℕ) : Finset ℕ :=
  (Finset.Ioo m (m + L)).filter (fun a ↦ d ∣ a)

private lemma card_mults (m L d : ℕ) (hL : 1 ≤ L) (hd : 1 ≤ d) :
    (mults m L d).card = (m + L - 1) / d - m / d := by
  have hd_pos : 0 < d := by omega
  have hbij : (mults m L d).card = (Finset.Ioc (m / d) ((m + L - 1) / d)).card := by
    refine Finset.card_bij (fun a _ ↦ a / d) ?_ ?_ ?_
    · intro a ha
      simp only [mults, Finset.mem_filter, Finset.mem_Ioo, Finset.mem_Ioc] at ha ⊢
      obtain ⟨⟨hma, hamL⟩, ⟨k, rfl⟩⟩ := ha
      rw [Nat.mul_div_cancel_left k hd_pos]
      refine ⟨Nat.div_lt_of_lt_mul (by linarith), ?_⟩
      exact (Nat.le_div_iff_mul_le hd_pos).mpr (by rw [mul_comm]; omega)
    · intro a ha b hb hab
      simp only [mults, Finset.mem_filter] at ha hb
      obtain ⟨k₁, rfl⟩ := ha.2
      obtain ⟨k₂, rfl⟩ := hb.2
      rw [Nat.mul_div_cancel_left k₁ hd_pos, Nat.mul_div_cancel_left k₂ hd_pos] at hab
      rw [hab]
    · intro k hk
      simp only [Finset.mem_Ioc] at hk
      refine ⟨d * k, ?_, Nat.mul_div_cancel_left k hd_pos⟩
      simp only [mults, Finset.mem_filter, Finset.mem_Ioo]
      refine ⟨⟨?_, ?_⟩, dvd_mul_right d k⟩
      · have h1 : d * (m / d) + m % d = m := Nat.div_add_mod m d
        have h2 : m % d < d := Nat.mod_lt m hd_pos
        have h3 : m / d + 1 ≤ k := hk.1
        nlinarith
      · have h1 : k * d ≤ m + L - 1 := (Nat.le_div_iff_mul_le hd_pos).mp hk.2
        rw [mul_comm] at h1
        omega
  rw [hbij, Nat.card_Ioc]

private lemma mul_card_mults_ge (m L d : ℕ) (hL : 1 ≤ L) (hd : 1 ≤ d) :
    L ≤ d * (mults m L d).card + d := by
  rw [card_mults m L d hL hd]
  have hd_pos : 0 < d := by omega
  have h1 : d * (m / d) + m % d = m := Nat.div_add_mod m d
  have h2 : d * ((m + L - 1) / d) + (m + L - 1) % d = m + L - 1 :=
    Nat.div_add_mod (m + L - 1) d
  have h3 : (m + L - 1) % d < d := Nat.mod_lt (m + L - 1) hd_pos
  have hle : m / d ≤ (m + L - 1) / d := Nat.div_le_div_right (by omega)
  have hmul : d * ((m + L - 1) / d - m / d) + d * (m / d) = d * ((m + L - 1) / d) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hle]
  omega

private lemma mul_card_mults_le (m L d : ℕ) (hL : 1 ≤ L) (hd : 1 ≤ d) :
    d * (mults m L d).card ≤ L + d := by
  rw [card_mults m L d hL hd]
  have hd_pos : 0 < d := by omega
  have h1 : d * (m / d) + m % d = m := Nat.div_add_mod m d
  have h2 : d * ((m + L - 1) / d) + (m + L - 1) % d = m + L - 1 :=
    Nat.div_add_mod (m + L - 1) d
  have h3 : m % d < d := Nat.mod_lt m hd_pos
  have hle : m / d ≤ (m + L - 1) / d := Nat.div_le_div_right (by omega)
  have hmul : d * ((m + L - 1) / d - m / d) + d * (m / d) = d * ((m + L - 1) / d) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hle]
  omega

private lemma mults_inter_of_coprime (m L p q : ℕ) (hcop : Nat.Coprime p q) :
    mults m L p ∩ mults m L q = mults m L (p * q) := by
  ext a
  simp only [mults, Finset.mem_inter, Finset.mem_filter]
  constructor
  · rintro ⟨⟨ha, hp⟩, ⟨_, hq⟩⟩
    exact ⟨ha, hcop.mul_dvd_of_dvd_of_dvd hp hq⟩
  · rintro ⟨ha, hpq⟩
    exact ⟨⟨ha, dvd_of_mul_right_dvd hpq⟩, ⟨ha, dvd_of_mul_left_dvd hpq⟩⟩

/-! ### Erdős–Pomerance Upper Bound -/

private lemma hall_cond_of_subset {n m L : ℕ} {S : Finset ℕ}
    (hS : S ⊆ Nat.primesLE n) (hnL : 2 * n ≤ L) (hL1 : 1 ≤ L)
    (hquad : 4 * ((n : ℝ) * L + (n : ℝ) ^ 2 +
      (Nat.primeCounting n : ℝ) * L + (Nat.primeCounting n : ℝ) * (n : ℝ) ^ 2) ≤ (L : ℝ) ^ 2) :
    S.card ≤ (S.biUnion (mults m L)).card := by
  classical
  by_cases hSempty : S.card = 0
  · rw [hSempty]; exact Nat.zero_le _
  set U := S.biUnion (mults m L)
  set f : ℕ → ℝ := fun a ↦ ∑ p ∈ S, if a ∈ mults m L p then (p : ℝ) else 0
  have hS_le_pi : (S.card : ℝ) ≤ (Nat.primeCounting n : ℝ) := by
    exact_mod_cast (Finset.card_le_card hS).trans (Nat.primesLE_card_eq_primeCounting n).le
  have hM_sub_U : ∀ p ∈ S, mults m L p ⊆ U := fun p hp ↦ Finset.subset_biUnion_of_mem _ hp
  -- First moment identity & lower bound
  have hsum_f : ∑ a ∈ U, f a = ∑ p ∈ S, (p : ℝ) * ((mults m L p).card : ℝ) := by
    calc ∑ a ∈ U, f a
        = ∑ p ∈ S, ∑ a ∈ U, if a ∈ mults m L p then (p : ℝ) else 0 := Finset.sum_comm
      _ = ∑ p ∈ S, (p : ℝ) * ((mults m L p).card : ℝ) := by
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (hM_sub_U p hp),
            Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hfirst : (S.card : ℝ) * (L : ℝ) / 2 ≤ ∑ a ∈ U, f a := by
    rw [hsum_f]
    calc (S.card : ℝ) * (L : ℝ) / 2
        = ∑ _p ∈ S, ((L : ℝ) / 2) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_div_assoc]
      _ ≤ ∑ p ∈ S, (p : ℝ) * ((mults m L p).card : ℝ) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hp' := Nat.mem_primesLE.mp (hS hp)
          have hge : (L : ℝ) ≤ (p : ℝ) * ((mults m L p).card : ℝ) + (p : ℝ) := by
            exact_mod_cast mul_card_mults_ge m L p hL1 hp'.2.one_le
          have hp_le : (p : ℝ) ≤ (n : ℝ) := by exact_mod_cast hp'.1
          have hnL' : 2 * (n : ℝ) ≤ (L : ℝ) := by exact_mod_cast hnL
          linarith
  -- Second moment identity & upper bound
  have hsum_f_sq :
      ∑ a ∈ U, f a ^ 2 =
        ∑ p ∈ S, ∑ q ∈ S, (p : ℝ) * (q : ℝ) * (((mults m L p) ∩ (mults m L q)).card : ℝ) := by
    have hsq : ∀ a, f a ^ 2 =
        ∑ p ∈ S, ∑ q ∈ S,
          if a ∈ mults m L p ∩ mults m L q then (p : ℝ) * (q : ℝ) else 0 := by
      intro a
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      by_cases hp : a ∈ mults m L p <;> by_cases hq : a ∈ mults m L q <;>
        simp [Finset.mem_inter, hp, hq]
    simp_rw [hsq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hinter_sub : mults m L p ∩ mults m L q ⊆ U :=
      Finset.inter_subset_left.trans (hM_sub_U p hp)
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hinter_sub,
      Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hsecond :
      ∑ a ∈ U, f a ^ 2 ≤
        (S.card : ℝ) * ((n : ℝ) * L + (n : ℝ) ^ 2 +
          (Nat.primeCounting n : ℝ) * L + (Nat.primeCounting n : ℝ) * (n : ℝ) ^ 2) := by
    rw [hsum_f_sq]
    have hinner : ∀ p ∈ S,
        ∑ q ∈ S, (p : ℝ) * (q : ℝ) * (((mults m L p) ∩ (mults m L q)).card : ℝ) ≤
          (n : ℝ) * L + (n : ℝ) ^ 2 +
            (Nat.primeCounting n : ℝ) * L + (Nat.primeCounting n : ℝ) * (n : ℝ) ^ 2 := by
      intro p hp
      have hp' := Nat.mem_primesLE.mp (hS hp)
      have hp_le : (p : ℝ) ≤ (n : ℝ) := by exact_mod_cast hp'.1
      rw [← Finset.add_sum_erase _ _ hp]
      have hdiag : (p : ℝ) * (p : ℝ) * (((mults m L p) ∩ (mults m L p)).card : ℝ) ≤
          (n : ℝ) * L + (n : ℝ) ^ 2 := by
        rw [Finset.inter_self]
        have hle : (p : ℝ) * ((mults m L p).card : ℝ) ≤ (L : ℝ) + (p : ℝ) := by
          exact_mod_cast mul_card_mults_le m L p hL1 hp'.2.one_le
        have h1 : (p : ℝ) * ((p : ℝ) * ((mults m L p).card : ℝ)) ≤ (p : ℝ) * ((L : ℝ) + (p : ℝ)) :=
          mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg p)
        nlinarith
      have hoff : ∑ q ∈ S.erase p,
          (p : ℝ) * (q : ℝ) * (((mults m L p) ∩ (mults m L q)).card : ℝ) ≤
            (Nat.primeCounting n : ℝ) * L + (Nat.primeCounting n : ℝ) * (n : ℝ) ^ 2 := by
        calc ∑ q ∈ S.erase p,
              (p : ℝ) * (q : ℝ) * (((mults m L p) ∩ (mults m L q)).card : ℝ)
            ≤ ∑ _q ∈ S.erase p, ((L : ℝ) + (n : ℝ) ^ 2) := by
              refine Finset.sum_le_sum fun q hq ↦ ?_
              have hq_mem : q ∈ S := Finset.mem_of_mem_erase hq
              have hne : p ≠ q := (Finset.ne_of_mem_erase hq).symm
              have hq' := Nat.mem_primesLE.mp (hS hq_mem)
              have hcop : Nat.Coprime p q := (Nat.coprime_primes hp'.2 hq'.2).mpr hne
              rw [mults_inter_of_coprime m L p q hcop]
              have hle : ((p * q : ℕ) : ℝ) * ((mults m L (p * q)).card : ℝ) ≤
                  (L : ℝ) + ((p * q : ℕ) : ℝ) := by
                exact_mod_cast mul_card_mults_le m L (p * q) hL1
                  (Nat.mul_pos hp'.2.pos hq'.2.pos)
              push_cast at hle
              have hq_le : (q : ℝ) ≤ (n : ℝ) := by exact_mod_cast hq'.1
              have hpq_le : (p : ℝ) * (q : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
              linarith
          _ = ((S.erase p).card : ℝ) * ((L : ℝ) + (n : ℝ) ^ 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (Nat.primeCounting n : ℝ) * ((L : ℝ) + (n : ℝ) ^ 2) := by
              have hcard : ((S.erase p).card : ℝ) ≤ (Nat.primeCounting n : ℝ) := by
                calc ((S.erase p).card : ℝ)
                    ≤ (S.card : ℝ) := by exact_mod_cast Finset.card_erase_le
                  _ ≤ (Nat.primeCounting n : ℝ) := hS_le_pi
              exact mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = (Nat.primeCounting n : ℝ) * L + (Nat.primeCounting n : ℝ) * (n : ℝ) ^ 2 := by ring
      linarith
    calc ∑ p ∈ S, ∑ q ∈ S, (p : ℝ) * (q : ℝ) * (((mults m L p) ∩ (mults m L q)).card : ℝ)
        ≤ ∑ _p ∈ S, ((n : ℝ) * L + (n : ℝ) ^ 2 +
            (Nat.primeCounting n : ℝ) * L + (Nat.primeCounting n : ℝ) * (n : ℝ) ^ 2) :=
          Finset.sum_le_sum hinner
      _ = (S.card : ℝ) * ((n : ℝ) * L + (n : ℝ) ^ 2 +
            (Nat.primeCounting n : ℝ) * L + (Nat.primeCounting n : ℝ) * (n : ℝ) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  -- Apply Cauchy–Schwarz
  have hcs : (∑ a ∈ U, f a) ^ 2 ≤ (U.card : ℝ) * ∑ a ∈ U, f a ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hSempty
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
  have hsq_first : ((S.card : ℝ) * (L : ℝ) / 2) ^ 2 ≤ (∑ a ∈ U, f a) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hfirst 2
  have hchain : (S.card : ℝ) ^ 2 * (L : ℝ) ^ 2 ≤ (U.card : ℝ) * (S.card : ℝ) * (L : ℝ) ^ 2 := by
    have h1 : 4 * ((S.card : ℝ) * (L : ℝ) / 2) ^ 2 = (S.card : ℝ) ^ 2 * (L : ℝ) ^ 2 := by ring
    have h2 : (U.card : ℝ) * ∑ a ∈ U, f a ^ 2 ≤
        (U.card : ℝ) * ((S.card : ℝ) * ((n : ℝ) * L + (n : ℝ) ^ 2 +
          (Nat.primeCounting n : ℝ) * L + (Nat.primeCounting n : ℝ) * (n : ℝ) ^ 2)) :=
      mul_le_mul_of_nonneg_left hsecond (Nat.cast_nonneg _)
    have h3 : (S.card : ℝ) ^ 2 * (L : ℝ) ^ 2 ≤
        (U.card : ℝ) * (S.card : ℝ) *
          (4 * ((n : ℝ) * L + (n : ℝ) ^ 2 +
            (Nat.primeCounting n : ℝ) * L + (Nat.primeCounting n : ℝ) * (n : ℝ) ^ 2)) := by
      linarith
    have h4 : (U.card : ℝ) * (S.card : ℝ) *
          (4 * ((n : ℝ) * L + (n : ℝ) ^ 2 +
            (Nat.primeCounting n : ℝ) * L + (Nat.primeCounting n : ℝ) * (n : ℝ) ^ 2)) ≤
        (U.card : ℝ) * (S.card : ℝ) * (L : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hquad (by positivity)
    exact h3.trans h4
  have hle_real : (S.card : ℝ) ≤ (U.card : ℝ) := by
    have hpos : (0 : ℝ) < (S.card : ℝ) * (L : ℝ) ^ 2 := by positivity
    nlinarith
  exact_mod_cast hle_real

private lemma hasPrimeMultiples_of_quad_bound {n L : ℕ}
    (hnL : 2 * n ≤ L) (hL1 : 1 ≤ L)
    (hquad : 4 * ((n : ℝ) * L + (n : ℝ) ^ 2 +
      (Nat.primeCounting n : ℝ) * L + (Nat.primeCounting n : ℝ) * (n : ℝ) ^ 2) ≤ (L : ℝ) ^ 2) :
    ∀ m, 1 ≤ m → HasPrimeMultiples n m L := by
  intro m _
  let t : Fin (Nat.primeCounting n) → Finset ℕ :=
    fun i ↦ mults m L (Nat.nth Nat.Prime i.val)
  have hHall : ∀ s : Finset (Fin (Nat.primeCounting n)), s.card ≤ (s.biUnion t).card := by
    intro s
    let S := s.image (fun i : Fin (Nat.primeCounting n) ↦ Nat.nth Nat.Prime i.val)
    have hS_sub : S ⊆ Nat.primesLE n := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
      exact nth_prime_mem_primesLE i
    have hScard : S.card = s.card :=
      Finset.card_image_of_injective s (nth_prime_fin_injective n)
    have hbiU : s.biUnion t = S.biUnion (mults m L) := by
      ext a
      simp [S, t]
    rw [← hScard, hbiU]
    exact hall_cond_of_subset hS_sub hnL hL1 hquad
  obtain ⟨a, ha_inj, ha_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hHall
  refine ⟨a, ha_inj, fun i ↦ ?_⟩
  have hi := ha_mem i
  simp only [t, mults, Finset.mem_filter, Finset.mem_Ioo] at hi
  exact ⟨hi.1.1, hi.1.2, hi.2⟩

private lemma eventually_primeCounting_le_three_mul_div_log :
    ∀ᶠ n : ℕ in atTop, (Nat.primeCounting n : ℝ) ≤ 3 * (n : ℝ) / Real.log n := by
  have h1 := tendsto_natCast_atTop_atTop.eventually
    (Chebyshev.eventually_primeCounting_le (ε := 1) zero_lt_one)
  filter_upwards [h1, eventually_ge_atTop 2] with n hn hn2
  simp only [Nat.floor_natCast] at hn
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hlog4 : Real.log 4 + 1 ≤ 3 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    push_cast
    linarith [Real.log_two_lt_d9]
  calc (Nat.primeCounting n : ℝ)
      ≤ (Real.log 4 + 1) * (n : ℝ) / Real.log (n : ℝ) := hn
    _ ≤ 3 * (n : ℝ) / Real.log (n : ℝ) := by
        gcongr

private lemma eventually_erdos_pomerance_bound :
    ∀ᶠ n : ℕ in atTop,
      (∃ L, ∀ m, 1 ≤ m → HasPrimeMultiples n m L) ∧
      (h n : ℝ) ≤ 11 * ((n : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt (Real.log n)) := by
  have hlog_o : (Real.log =o[atTop] fun x : ℝ ↦ x ^ (1 : ℝ)) :=
    isLittleO_log_rpow_atTop zero_lt_one
  have hlog_bound : ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) ≤ (n : ℝ) / 4 := by
    have hb := tendsto_natCast_atTop_atTop.eventually
      (hlog_o.bound (show (0 : ℝ) < 1 / 4 by norm_num))
    filter_upwards [hb, eventually_ge_atTop 2] with n hn hn2
    simp only [Real.rpow_one, Real.norm_eq_abs] at hn
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
    rw [abs_of_nonneg hlog_nn, abs_of_nonneg (Nat.cast_nonneg n)] at hn
    linarith
  filter_upwards [eventually_primeCounting_le_three_mul_div_log, hlog_bound,
    eventually_ge_atTop 2] with n hpi hlogn hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hsqrt_log_pos : 0 < Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_pos.mpr hlog_pos
  set B : ℝ := (n : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt (Real.log (n : ℝ))
  set L : ℕ := ⌈10 * B⌉₊
  have hB_eq : B = (n : ℝ) * Real.sqrt (n : ℝ) / Real.sqrt (Real.log (n : ℝ)) := by
    dsimp only [B]
    congr 1
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hn_pos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have hsqrt_le : Real.sqrt (Real.log (n : ℝ)) ≤ Real.sqrt (n : ℝ) / 2 := by
    calc Real.sqrt (Real.log (n : ℝ))
        ≤ Real.sqrt ((n : ℝ) / 4) := Real.sqrt_le_sqrt hlogn
      _ = Real.sqrt (n : ℝ) / 2 := by
          rw [Real.sqrt_div (Nat.cast_nonneg n), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have h16n_le_10B : 16 * (n : ℝ) ≤ 10 * B := by
    rw [hB_eq]
    have hsqrt_n_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hdiv : 2 ≤ Real.sqrt (n : ℝ) / Real.sqrt (Real.log (n : ℝ)) := by
      rw [le_div_iff₀ hsqrt_log_pos]
      linarith
    have hmul : 20 * (n : ℝ) ≤ 10 * ((n : ℝ) * (Real.sqrt (n : ℝ) / Real.sqrt (Real.log (n : ℝ)))) := by
      nlinarith
    rw [← mul_div_assoc] at hmul
    linarith
  have h10B_le_L : 10 * B ≤ (L : ℝ) := Nat.le_ceil (10 * B)
  have h16n_le_L : 16 * (n : ℝ) ≤ (L : ℝ) := h16n_le_10B.trans h10B_le_L
  have hnL : 2 * n ≤ L := by
    have : (2 * n : ℝ) ≤ (L : ℝ) := by linarith
    exact_mod_cast this
  have hL1 : 1 ≤ L := by omega
  have hL_sq : 100 * (n : ℝ) ^ 3 / Real.log (n : ℝ) ≤ (L : ℝ) ^ 2 := by
    have hB_sq : B ^ 2 = (n : ℝ) ^ 3 / Real.log (n : ℝ) := by
      rw [hB_eq, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n),
        Real.sq_sqrt hlog_pos.le]
      ring
    have h10B_nn : 0 ≤ 10 * B := by positivity
    calc 100 * (n : ℝ) ^ 3 / Real.log (n : ℝ)
        = (10 * B) ^ 2 := by rw [mul_pow, hB_sq]; ring
      _ ≤ (L : ℝ) ^ 2 := pow_le_pow_left₀ h10B_nn h10B_le_L 2
  have hpi_le_n : (Nat.primeCounting n : ℝ) ≤ (n : ℝ) := by
    have hsub : Nat.primesLE n ⊆ Finset.Icc 1 n := by
      intro p hp
      rw [Nat.mem_primesLE] at hp
      exact Finset.mem_Icc.mpr ⟨hp.2.one_le, hp.1⟩
    have hcard : Nat.primeCounting n ≤ n := by
      rw [← Nat.primesLE_card_eq_primeCounting]
      simpa using Finset.card_le_card hsub
    exact_mod_cast hcard
  have hquad : 4 * ((n : ℝ) * L + (n : ℝ) ^ 2 +
      (Nat.primeCounting n : ℝ) * L + (Nat.primeCounting n : ℝ) * (n : ℝ) ^ 2) ≤ (L : ℝ) ^ 2 := by
    have ht1 : 4 * ((n : ℝ) * L) ≤ (L : ℝ) ^ 2 / 4 := by nlinarith
    have ht2 : 4 * (n : ℝ) ^ 2 ≤ (L : ℝ) ^ 2 / 16 := by nlinarith
    have ht3 : 4 * ((Nat.primeCounting n : ℝ) * L) ≤ (L : ℝ) ^ 2 / 4 := by nlinarith
    have ht4 : 4 * ((Nat.primeCounting n : ℝ) * (n : ℝ) ^ 2) ≤ 12 / 100 * (L : ℝ) ^ 2 := by
      have h1 : 4 * ((Nat.primeCounting n : ℝ) * (n : ℝ) ^ 2) ≤
          4 * ((3 * (n : ℝ) / Real.log (n : ℝ)) * (n : ℝ) ^ 2) := by
        gcongr
      have h2 : 4 * ((3 * (n : ℝ) / Real.log (n : ℝ)) * (n : ℝ) ^ 2) =
          12 / 100 * (100 * (n : ℝ) ^ 3 / Real.log (n : ℝ)) := by ring
      linarith
    have hLsq_nn : 0 ≤ (L : ℝ) ^ 2 := sq_nonneg _
    linarith
  have hvalid : ∀ m, 1 ≤ m → HasPrimeMultiples n m L :=
    hasPrimeMultiples_of_quad_bound hnL hL1 hquad
  refine ⟨⟨L, hvalid⟩, ?_⟩
  have hh_le_L : h n ≤ L := Nat.sInf_le hvalid
  have hL_le : (L : ℝ) ≤ 10 * B + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have h1_le_B : 1 ≤ B := by
    have : (16 : ℝ) * 2 ≤ 10 * B := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      linarith
    linarith
  calc (h n : ℝ)
      ≤ (L : ℝ) := by exact_mod_cast hh_le_L
    _ ≤ 10 * B + 1 := hL_le
    _ ≤ 11 * B := by linarith

theorem erdos_860.variants.erdos_pomerance_upper :
    (fun n : ℕ ↦ (h n : ℝ)) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt (Real.log n) := by
  refine IsBigO.of_bound 11 ?_
  filter_upwards [eventually_erdos_pomerance_bound, eventually_ge_atTop 2] with n hn hn2
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  have hnn : 0 ≤ (n : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt (Real.log (n : ℝ)) := by positivity
  rw [abs_of_nonneg hnn]
  exact hn.2

/-! ### Ruzsa Lower Bound and Erdős–Selfridge Corollary -/

private lemma exists_good_residue (M Q p : ℕ) (hQ : Q = M + 1) :
    ∀ R : ℕ, ∃ r < Q ^ R, ∀ j < M, ∀ t < R, ((r + j * p) / Q ^ t) % Q ≠ 0 := by
  intro R
  induction R with
  | zero =>
    exact ⟨0, by simp, fun _ _ _ ht ↦ (Nat.not_lt_zero _ ht).elim⟩
  | succ i ih =>
    obtain ⟨a, ha_lt, ha_good⟩ := ih
    have hQ_pos : 0 < Q := by omega
    let s : ℕ → ℕ := fun j ↦ ((a + j * p) / Q ^ i) % Q
    let bad : ℕ → ℕ := fun j ↦ (Q - s j) % Q
    let B : Finset ℕ := (Finset.range M).image bad
    have hB_card : B.card < (Finset.range Q).card := by
      calc B.card
          ≤ (Finset.range M).card := Finset.card_image_le
        _ = M := Finset.card_range M
        _ < Q := by omega
        _ = (Finset.range Q).card := (Finset.card_range Q).symm
    obtain ⟨d, hd_mem, hd_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hB_card
    have hd_lt : d < Q := Finset.mem_range.mp hd_mem
    refine ⟨a + d * Q ^ i, ?_, ?_⟩
    · have hd_le : d + 1 ≤ Q := hd_lt
      calc a + d * Q ^ i
          < Q ^ i + d * Q ^ i := Nat.add_lt_add_right ha_lt _
        _ = (d + 1) * Q ^ i := by ring
        _ ≤ Q * Q ^ i := Nat.mul_le_mul_right _ hd_le
        _ = Q ^ (i + 1) := by rw [pow_succ']
    · intro j hj t ht
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hti | hti
      · obtain ⟨k, hk⟩ : ∃ k, i = t + (k + 1) := ⟨i - t - 1, by omega⟩
        have hpow : Q ^ i = (Q ^ k * Q) * Q ^ t := by
          rw [hk, pow_add, pow_succ]
          ring
        have hrew : a + d * Q ^ i + j * p = (a + j * p) + (d * Q ^ k * Q) * Q ^ t := by
          rw [hpow]
          ring
        rw [hrew, Nat.add_mul_div_right _ _ (pow_pos hQ_pos t),
          show d * Q ^ k * Q = (d * Q ^ k) * Q from rfl,
          Nat.add_mul_mod_self_right]
        exact ha_good j hj t hti
      · rw [hti]
        have hrew : a + d * Q ^ i + j * p = (a + j * p) + d * Q ^ i := by ring
        rw [hrew, Nat.add_mul_div_right _ _ (pow_pos hQ_pos i), Nat.add_mod]
        have hs_lt : s j < Q := Nat.mod_lt _ hQ_pos
        have hd_ne : d ≠ bad j := by
          intro hEq
          apply hd_not
          exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, hEq.symm⟩
        change (s j + d % Q) % Q ≠ 0
        rw [Nat.mod_eq_of_lt hd_lt]
        dsimp only [bad] at hd_ne
        by_cases hs0 : s j = 0
        · rw [hs0, Nat.sub_zero, Nat.mod_self] at hd_ne
          rw [hs0, zero_add, Nat.mod_eq_of_lt hd_lt]
          exact hd_ne
        · have hsub_lt : Q - s j < Q := by omega
          rw [Nat.mod_eq_of_lt hsub_lt] at hd_ne
          intro h0
          have hdvd : Q ∣ s j + d := Nat.dvd_of_mod_eq_zero h0
          obtain ⟨q, hq⟩ := hdvd
          rcases q with _ | _ | q
          · simp at hq; omega
          · simp at hq; omega
          · rw [Nat.mul_succ, Nat.mul_succ] at hq
            omega

private lemma eq_of_div_pow_and_digits (Q : ℕ) :
    ∀ R x y : ℕ,
      x / Q ^ R = y / Q ^ R →
      (∀ i < R, (x / Q ^ i) % Q = (y / Q ^ i) % Q) →
      x = y := by
  intro R
  induction R with
  | zero =>
    intro x y hdiv _
    simpa using hdiv
  | succ R ih =>
    intro x y hdiv hdig
    have hdiv_step : (x / Q) / Q ^ R = (y / Q) / Q ^ R := by
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_succ']
      exact hdiv
    have hdig_step : ∀ i < R, ((x / Q) / Q ^ i) % Q = ((y / Q) / Q ^ i) % Q := by
      intro i hi
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_succ']
      exact hdig (i + 1) (Nat.succ_lt_succ hi)
    have hq_eq : x / Q = y / Q := ih (x / Q) (y / Q) hdiv_step hdig_step
    have hr_eq : x % Q = y % Q := by
      simpa using hdig 0 (Nat.zero_lt_succ R)
    have hx := Nat.div_add_mod x Q
    have hy := Nat.div_add_mod y Q
    rw [← hx, ← hy, hq_eq, hr_eq]

private lemma card_avoidZeroDigits_le (K n Q R : ℕ)
    (hK : 1 ≤ K) (hQ : 2 ≤ Q) (hQR : n / 100 < Q ^ (R + 1)) :
    ((Finset.Ioo 0 (K * n)).filter (fun t ↦ ∀ i < R, (t / Q ^ i) % Q ≠ 0)).card ≤
      100 * K * Q * (Q - 1) ^ R := by
  have hQ_pos : 0 < Q := by omega
  set U := (Finset.Ioo 0 (K * n)).filter (fun t ↦ ∀ i < R, (t / Q ^ i) % Q ≠ 0)
  set D : Finset ℕ := Finset.Ico 1 Q
  set T : Finset (ℕ × (Fin R → ℕ)) :=
    Finset.range (K * n / Q ^ R + 1) ×ˢ Fintype.piFinset (fun _ : Fin R ↦ D)
  let φ : ℕ → ℕ × (Fin R → ℕ) := fun t ↦ (t / Q ^ R, fun i ↦ (t / Q ^ i.val) % Q)
  have hmaps : Set.MapsTo φ U T := by
    intro t ht
    simp only [U, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioo] at ht
    simp only [T, φ, Finset.mem_coe, Finset.mem_product, Finset.mem_range, Fintype.mem_piFinset,
      D, Finset.mem_Ico]
    refine ⟨Nat.lt_succ_of_le (Nat.div_le_div_right ht.1.2.le), fun i ↦ ?_⟩
    have hne : (t / Q ^ i.val) % Q ≠ 0 := ht.2 i.val i.isLt
    exact ⟨Nat.pos_of_ne_zero hne, Nat.mod_lt _ hQ_pos⟩
  have hinj : Set.InjOn φ U := by
    intro x _ y _ hxy
    have h1 : x / Q ^ R = y / Q ^ R := congrArg Prod.fst hxy
    have h2 : ∀ i < R, (x / Q ^ i) % Q = (y / Q ^ i) % Q := by
      intro i hi
      exact congrFun (congrArg Prod.snd hxy) ⟨i, hi⟩
    exact eq_of_div_pow_and_digits Q R x y h1 h2
  have hcard_le : U.card ≤ T.card := Finset.card_le_card_of_injOn φ hmaps hinj
  have hT_card : T.card = (K * n / Q ^ R + 1) * (Q - 1) ^ R := by
    simp only [T, D, Finset.card_product, Finset.card_range, Fintype.card_piFinset_const,
      Nat.card_Ico]
  have hq_bound : K * n / Q ^ R + 1 ≤ 100 * K * Q := by
    have hpow_pos : 0 < Q ^ R := pow_pos hQ_pos R
    have hn_lt : n < 100 * (Q * Q ^ R) := by
      have h1 : 100 * (n / 100) + n % 100 = n := Nat.div_add_mod n 100
      have h2 : n % 100 < 100 := Nat.mod_lt n (by omega)
      have h3 : n / 100 + 1 ≤ Q * Q ^ R := by
        rw [← pow_succ']
        exact hQR
      nlinarith
    have hKn_lt : K * n < (100 * K * Q) * Q ^ R := by
      have hmul : K * n < K * (100 * (Q * Q ^ R)) :=
        Nat.mul_lt_mul_of_pos_left hn_lt (by omega)
      linarith
    have hdiv_lt : K * n / Q ^ R < 100 * K * Q :=
      (Nat.div_lt_iff_lt_mul hpow_pos).mpr hKn_lt
    omega
  calc U.card
      ≤ T.card := hcard_le
    _ = (K * n / Q ^ R + 1) * (Q - 1) ^ R := hT_card
    _ ≤ (100 * K * Q) * (Q - 1) ^ R := Nat.mul_le_mul_right _ hq_bound

private lemma exists_bad_m_of_card_lt (K n Q R : ℕ)
    (hK : 1 ≤ K) (hQ : Q = 100 * K + 1) (hQR_le : Q ^ R ≤ n / 100)
    (hcard : ((Finset.Ioo 0 (K * n)).filter (fun t ↦ ∀ i < R, (t / Q ^ i) % Q ≠ 0)).card <
      ((Nat.primesLE n).filter (fun p ↦ n / 100 < p)).card) :
    ∃ m, 1 ≤ m ∧ ¬ HasPrimeMultiples n m (K * n) := by
  set S := (Nat.primesLE n).filter (fun p ↦ n / 100 < p)
  set U := (Finset.Ioo 0 (K * n)).filter (fun t ↦ ∀ i < R, (t / Q ^ i) % Q ≠ 0)
  let r : ℕ → ℕ := fun p ↦ (exists_good_residue (100 * K) Q p hQ R).choose
  have hr_lt : ∀ p, r p < Q ^ R :=
    fun p ↦ (exists_good_residue (100 * K) Q p hQ R).choose_spec.1
  have hr_dig : ∀ p, ∀ j < 100 * K, ∀ t < R, ((r p + j * p) / Q ^ t) % Q ≠ 0 :=
    fun p ↦ (exists_good_residue (100 * K) Q p hQ R).choose_spec.2
  have hs_ne : ∀ p ∈ S, p ≠ 0 := by
    intro p hp
    exact (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2.ne_zero
  have hpp : Set.Pairwise (S : Set ℕ) (Function.onFun Nat.Coprime id) := by
    intro p hp q hq hne
    have hp' := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2
    have hq' := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hq).1).2
    exact (Nat.coprime_primes hp' hq').mpr hne
  let crt := Nat.chineseRemainderOfFinset (fun p ↦ p - r p) id S hs_ne hpp
  let Pprod := ∏ q ∈ S, q
  let m := crt.1 + Pprod
  have hPprod_pos : 0 < Pprod :=
    Finset.prod_pos fun q hq ↦ (Nat.mem_primesLE.mp (Finset.mem_filter.mp hq).1).2.pos
  refine ⟨m, by omega, ?_⟩
  rintro ⟨a, ha_inj, ha_spec⟩
  let g : ℕ → ℕ := fun p ↦
    if hp : p ∈ Nat.primesLE n then a ⟨Nat.count Nat.Prime p, count_prime_lt_primeCounting hp⟩ - m
    else 0
  have hmaps : Set.MapsTo g S U := by
    intro p hp
    have hp_mem : p ∈ S := Finset.mem_coe.mp hp
    have hp_le : p ∈ Nat.primesLE n := (Finset.mem_filter.mp hp_mem).1
    have hp_gt : n / 100 < p := (Finset.mem_filter.mp hp_mem).2
    have hp_prime : p.Prime := (Nat.mem_primesLE.mp hp_le).2
    let idx : Fin (Nat.primeCounting n) := ⟨Nat.count Nat.Prime p, count_prime_lt_primeCounting hp_le⟩
    have hnth : Nat.nth Nat.Prime idx.val = p := Nat.nth_count hp_prime
    have hspec := ha_spec idx
    rw [hnth] at hspec
    have hg_eq : g p = a idx - m := by simp only [g, hp_le, ↓reduceDIte, idx]
    rw [hg_eq]
    set t := a idx - m
    have ht_pos : 0 < t := by omega
    have ht_lt : t < K * n := by omega
    have hp_dvd_mt : p ∣ m + t := by
      have : m + t = a idx := by omega
      rw [this]
      exact hspec.2.2
    have hr_lt_p : r p < p := lt_of_lt_of_le (hr_lt p) (le_trans hQR_le (by omega))
    have hm_mod : m ≡ p - r p [MOD p] := by
      have hdvd_prod : p ∣ Pprod := Finset.dvd_prod_of_mem id hp_mem
      have hm_crt : m ≡ crt.1 [MOD p] := by
        dsimp only [m]
        have h0 : Pprod ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hdvd_prod
        simpa using (Nat.ModEq.refl crt.1).add h0
      exact hm_crt.trans (crt.2 p hp_mem)
    have ht_mod : t ≡ r p [MOD p] := by
      have h1 : (p - r p) + t ≡ m + t [MOD p] := hm_mod.symm.add_right t
      have h2 : m + t ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hp_dvd_mt
      have h3 : 0 ≡ p [MOD p] := (Nat.modEq_zero_iff_dvd.mpr dvd_rfl).symm
      have h4 : (p - r p) + t ≡ (p - r p) + r p [MOD p] := by
        rw [Nat.sub_add_cancel hr_lt_p.le]
        exact (h1.trans h2).trans h3
      exact Nat.ModEq.add_left_cancel' (p - r p) h4
    have ht_eq : t = r p + (t / p) * p := by
      have hmod : t % p = r p := by
        have h := ht_mod
        change t % p = r p % p at h
        rw [Nat.mod_eq_of_lt hr_lt_p] at h
        exact h
      have hdm := Nat.div_add_mod t p
      linarith
    have hj_lt : t / p < 100 * K := by
      have hn_lt : n < 100 * p := by
        have h1 : 100 * (n / 100) + n % 100 = n := Nat.div_add_mod n 100
        have h2 : n % 100 < 100 := Nat.mod_lt n (by omega)
        omega
      by_contra hge
      push Not at hge
      have hbig : K * n < (t / p) * p := by nlinarith
      omega
    simp only [U, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioo]
    refine ⟨⟨ht_pos, ht_lt⟩, fun i hi ↦ ?_⟩
    rw [ht_eq]
    exact hr_dig p (t / p) hj_lt i hi
  have hinj : Set.InjOn g S := by
    intro p hp q hq hg_eq
    have hp_le : p ∈ Nat.primesLE n := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).1
    have hq_le : q ∈ Nat.primesLE n := (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).1
    have hp_prime : p.Prime := (Nat.mem_primesLE.mp hp_le).2
    have hq_prime : q.Prime := (Nat.mem_primesLE.mp hq_le).2
    let ip : Fin (Nat.primeCounting n) := ⟨Nat.count Nat.Prime p, count_prime_lt_primeCounting hp_le⟩
    let iq : Fin (Nat.primeCounting n) := ⟨Nat.count Nat.Prime q, count_prime_lt_primeCounting hq_le⟩
    simp only [g, hp_le, hq_le, ↓reduceDIte] at hg_eq
    change a ip - m = a iq - m at hg_eq
    have hap : m < a ip := (ha_spec ip).1
    have haq : m < a iq := (ha_spec iq).1
    have ha_eq : a ip = a iq := by omega
    have hi_eq : ip = iq := ha_inj ha_eq
    have hcnt : Nat.count Nat.Prime p = Nat.count Nat.Prime q := congrArg Fin.val hi_eq
    rw [← Nat.nth_count hp_prime, ← Nat.nth_count hq_prime, hcnt]
  have hle : S.card ≤ U.card := Finset.card_le_card_of_injOn g hmaps hinj
  omega

private lemma eventually_card_large_primes_ge :
    ∀ᶠ n : ℕ in atTop,
      (n : ℝ) / (10 * Real.log n) ≤
        (((Nat.primesLE n).filter (fun p ↦ n / 100 < p)).card : ℝ) := by
  have htend_div : Tendsto (fun n : ℕ ↦ ((n / 100 : ℕ) : ℝ)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨100 * (⌈b⌉₊ + 1), fun n hn ↦ ?_⟩
    have h1 : ⌈b⌉₊ + 1 ≤ n / 100 := by omega
    have h2 : b ≤ (⌈b⌉₊ : ℝ) := Nat.le_ceil b
    have h3 : ((⌈b⌉₊ + 1 : ℕ) : ℝ) ≤ ((n / 100 : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h3
    linarith
  have hpi_upper := htend_div.eventually
    (Chebyshev.eventually_primeCounting_le (ε := 1) zero_lt_one)
  have hlog_o : (Real.log =o[atTop] fun x : ℝ ↦ x ^ (1 : ℝ)) :=
    isLittleO_log_rpow_atTop zero_lt_one
  have hlog_n1 : ∀ᶠ n : ℕ in atTop, Real.log ((n : ℝ) + 1) ≤ (n : ℝ) / 10 := by
    have htend : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hb := htend.eventually (hlog_o.bound (show (0 : ℝ) < 1 / 20 by norm_num))
    filter_upwards [hb, eventually_ge_atTop 2] with n hn hn2
    simp only [Real.rpow_one, Real.norm_eq_abs] at hn
    have hnn : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
    rw [abs_of_nonneg hnn, abs_of_nonneg (by positivity)] at hn
    have hn2' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    linarith
  filter_upwards [hpi_upper, hlog_n1, eventually_ge_atTop 40000] with n hpi100 hlogn1 hn
  simp only [Nat.floor_natCast] at hpi100
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  -- Cardinality equals π(n) - π(n / 100)
  have hS_eq : ((Nat.primesLE n).filter (fun p ↦ n / 100 < p)) =
      Nat.primesLE n \ Nat.primesLE (n / 100) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_sdiff, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨h1, h2⟩, fun h ↦ by omega⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨⟨h1, h2⟩, ?_⟩
      by_contra hle
      exact h3 ⟨by omega, h2⟩
  have hsub : Nat.primesLE (n / 100) ⊆ Nat.primesLE n :=
    Nat.primesLE_mono (Nat.div_le_self n 100)
  have hcard_nat : ((Nat.primesLE n).filter (fun p ↦ n / 100 < p)).card =
      Nat.primeCounting n - Nat.primeCounting (n / 100) := by
    rw [hS_eq, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub,
      Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting]
  have hpi_le : Nat.primeCounting (n / 100) ≤ Nat.primeCounting n :=
    Nat.monotone_primeCounting (Nat.div_le_self n 100)
  rw [hcard_nat, Nat.cast_sub hpi_le]
  -- Lower bound on π(n)
  have hpi_lo : (1 / 2 : ℝ) * (n : ℝ) / Real.log (n : ℝ) ≤ (Nat.primeCounting n : ℝ) := by
    have hge := Chebyshev.pi_ge n
    have hlog2 : (0.6 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hnum : (1 / 2 : ℝ) * (n : ℝ) ≤ (n : ℝ) * Real.log 2 - Real.log ((n : ℝ) + 1) := by
      nlinarith
    calc (1 / 2 : ℝ) * (n : ℝ) / Real.log (n : ℝ)
        ≤ ((n : ℝ) * Real.log 2 - Real.log ((n : ℝ) + 1)) / Real.log (n : ℝ) := by
          exact div_le_div_of_nonneg_right hnum hlog_pos.le
      _ ≤ (Nat.primeCounting n : ℝ) := hge
  -- Upper bound on π(n / 100)
  have hdiv_ge_sqrt : Real.sqrt (n : ℝ) ≤ ((n / 100 : ℕ) : ℝ) := by
    have h1 : (n : ℝ) / 200 ≤ ((n / 100 : ℕ) : ℝ) := by
      have hdm : 100 * (n / 100) + n % 100 = n := Nat.div_add_mod n 100
      have hmod : n % 100 < 100 := Nat.mod_lt n (by omega)
      have hdm' : 100 * ((n / 100 : ℕ) : ℝ) + ((n % 100 : ℕ) : ℝ) = (n : ℝ) := by
        exact_mod_cast hdm
      have hmod' : ((n % 100 : ℕ) : ℝ) < 100 := by exact_mod_cast hmod
      have hn' : (40000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have h2 : Real.sqrt (n : ℝ) ≤ (n : ℝ) / 200 := by
      rw [Real.sqrt_le_left (by positivity)]
      have hn' : (40000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    exact h2.trans h1
  have hlog100_ge : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ Real.log ((n / 100 : ℕ) : ℝ) := by
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have h1 := Real.log_le_log hsqrt_pos hdiv_ge_sqrt
    rw [Real.log_sqrt hn_pos.le] at h1
    linarith
  have hpi_hi : (Nat.primeCounting (n / 100) : ℝ) ≤ (6 / 100 : ℝ) * (n : ℝ) / Real.log (n : ℝ) := by
    have hlog4 : Real.log 4 + 1 ≤ 3 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      push_cast
      linarith [Real.log_two_lt_d9]
    have hdiv_le : ((n / 100 : ℕ) : ℝ) ≤ (n : ℝ) / 100 := by
      have h : (n / 100) * 100 ≤ n := Nat.div_mul_le_self n 100
      have h' : ((n / 100 : ℕ) : ℝ) * 100 ≤ (n : ℝ) := by exact_mod_cast h
      linarith
    calc (Nat.primeCounting (n / 100) : ℝ)
        ≤ (Real.log 4 + 1) * ((n / 100 : ℕ) : ℝ) / Real.log ((n / 100 : ℕ) : ℝ) := hpi100
      _ ≤ 3 * ((n : ℝ) / 100) / ((1 / 2 : ℝ) * Real.log (n : ℝ)) := by
          gcongr
      _ = (6 / 100 : ℝ) * (n : ℝ) / Real.log (n : ℝ) := by ring
  have hdiff : (n : ℝ) / (10 * Real.log (n : ℝ)) ≤
      (1 / 2 : ℝ) * (n : ℝ) / Real.log (n : ℝ) - (6 / 100 : ℝ) * (n : ℝ) / Real.log (n : ℝ) := by
    have h : (1 / 2 : ℝ) * (n : ℝ) / Real.log (n : ℝ) -
        (6 / 100 : ℝ) * (n : ℝ) / Real.log (n : ℝ) -
        (n : ℝ) / (10 * Real.log (n : ℝ)) =
        (34 / 100 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) := by ring
    have hpos : 0 ≤ (34 / 100 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) := by positivity
    linarith
  linarith

private lemma eventually_mul_le_h (K : ℕ) (hK : 1 ≤ K) :
    ∀ᶠ n : ℕ in atTop, K * n ≤ h n := by
  set Q : ℕ := 100 * K + 1
  have hQ_ge : 2 ≤ Q := by omega
  have hQm1_gt1 : (1 : ℝ) < ((Q - 1 : ℕ) : ℝ) := by
    have : 1 < Q - 1 := by omega
    exact_mod_cast this
  have hQm1_lt_Q : ((Q - 1 : ℕ) : ℝ) < (Q : ℝ) := by
    have : Q - 1 < Q := by omega
    exact_mod_cast this
  have hlogQm1_pos : 0 < Real.log ((Q - 1 : ℕ) : ℝ) := Real.log_pos hQm1_gt1
  have hlogQ_pos : 0 < Real.log (Q : ℝ) := Real.log_pos (by linarith)
  set α : ℝ := Real.log ((Q - 1 : ℕ) : ℝ) / Real.log (Q : ℝ)
  have hα_pos : 0 < α := div_pos hlogQm1_pos hlogQ_pos
  have hα_lt : α < 1 := (div_lt_one hlogQ_pos).mpr (Real.log_lt_log (by linarith) hQm1_lt_Q)
  have h1mα_pos : 0 < 1 - α := sub_pos.mpr hα_lt
  have hlog_o : (Real.log =o[atTop] fun x : ℝ ↦ x ^ (1 - α)) :=
    isLittleO_log_rpow_atTop h1mα_pos
  set C : ℝ := 1000 * (K : ℝ) * (Q : ℝ)
  have hC_pos : 0 < C := by positivity
  have hlog_small : ∀ᶠ n : ℕ in atTop, C * Real.log (n : ℝ) < (n : ℝ) ^ (1 - α) := by
    have hb := tendsto_natCast_atTop_atTop.eventually
      (hlog_o.bound (show (0 : ℝ) < 1 / (C + 1) by positivity))
    filter_upwards [hb, eventually_ge_atTop 2] with n hn hn2
    simp only [Real.norm_eq_abs] at hn
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hrpow_pos : 0 < (n : ℝ) ^ (1 - α) := Real.rpow_pos_of_pos (by positivity) _
    rw [abs_of_nonneg hlog_pos.le, abs_of_nonneg hrpow_pos.le] at hn
    have h1 : (C + 1) * Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 - α) := by
      have := mul_le_mul_of_nonneg_left hn (show (0 : ℝ) ≤ C + 1 by positivity)
      field_simp at this
      linarith
    linarith
  filter_upwards [eventually_erdos_pomerance_bound, eventually_card_large_primes_ge,
    hlog_small, eventually_ge_atTop 200] with n hEP hS_ge hlog_lt hn200
  set R : ℕ := Nat.log Q (n / 100)
  have hQR_le : Q ^ R ≤ n / 100 := Nat.pow_log_le_self Q (by omega)
  have hQR_gt : n / 100 < Q ^ (R + 1) := Nat.lt_pow_succ_log_self (by omega) (n / 100)
  have hU_le_nat :
      ((Finset.Ioo 0 (K * n)).filter (fun t ↦ ∀ i < R, (t / Q ^ i) % Q ≠ 0)).card ≤
        100 * K * Q * (Q - 1) ^ R :=
    card_avoidZeroDigits_le K n Q R hK hQ_ge hQR_gt
  have hpow_le : ((Q - 1 : ℕ) : ℝ) ^ R ≤ (n : ℝ) ^ α := by
    have hbase : ((Q - 1 : ℕ) : ℝ) = (Q : ℝ) ^ α := by
      rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (Q : ℝ))]
      dsimp only [α]
      rw [mul_div_cancel₀ _ hlogQ_pos.ne', Real.exp_log (by linarith)]
    calc ((Q - 1 : ℕ) : ℝ) ^ R
        = ((Q : ℝ) ^ α) ^ R := by rw [hbase]
      _ = ((Q : ℝ) ^ (R : ℝ)) ^ α := by
          rw [← Real.rpow_natCast ((Q : ℝ) ^ α) R,
            ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (Q : ℝ)),
            ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (Q : ℝ)), mul_comm]
      _ = ((Q ^ R : ℕ) : ℝ) ^ α := by rw [Real.rpow_natCast]; norm_cast
      _ ≤ (n : ℝ) ^ α := by
          refine Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ hα_pos.le
          exact_mod_cast hQR_le.trans (Nat.div_le_self n 100)
  have hU_lt_S :
      (((Finset.Ioo 0 (K * n)).filter (fun t ↦ ∀ i < R, (t / Q ^ i) % Q ≠ 0)).card : ℝ) <
        (((Nat.primesLE n).filter (fun p ↦ n / 100 < p)).card : ℝ) := by
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hU_real :
        (((Finset.Ioo 0 (K * n)).filter (fun t ↦ ∀ i < R, (t / Q ^ i) % Q ≠ 0)).card : ℝ) ≤
          (100 * (K : ℝ) * (Q : ℝ)) * (n : ℝ) ^ α := by
      calc (((Finset.Ioo 0 (K * n)).filter (fun t ↦ ∀ i < R, (t / Q ^ i) % Q ≠ 0)).card : ℝ)
          ≤ ((100 * K * Q * (Q - 1) ^ R : ℕ) : ℝ) := by exact_mod_cast hU_le_nat
        _ = (100 * (K : ℝ) * (Q : ℝ)) * ((Q - 1 : ℕ) : ℝ) ^ R := by push_cast; ring
        _ ≤ (100 * (K : ℝ) * (Q : ℝ)) * (n : ℝ) ^ α := by gcongr
    have hstrict : (100 * (K : ℝ) * (Q : ℝ)) * (n : ℝ) ^ α <
        (n : ℝ) / (10 * Real.log (n : ℝ)) := by
      rw [lt_div_iff₀ (by positivity)]
      have h1 : (100 * (K : ℝ) * (Q : ℝ)) * (n : ℝ) ^ α * (10 * Real.log (n : ℝ)) =
          (C * Real.log (n : ℝ)) * (n : ℝ) ^ α := by dsimp only [C]; ring
      rw [h1]
      calc (C * Real.log (n : ℝ)) * (n : ℝ) ^ α
          < (n : ℝ) ^ (1 - α) * (n : ℝ) ^ α :=
            mul_lt_mul_of_pos_right hlog_lt (Real.rpow_pos_of_pos hn_pos α)
        _ = (n : ℝ) := by
            rw [← Real.rpow_add hn_pos, sub_add_cancel, Real.rpow_one]
    exact lt_of_le_of_lt hU_real (lt_of_lt_of_le hstrict hS_ge)
  have hU_lt_S_nat :
      ((Finset.Ioo 0 (K * n)).filter (fun t ↦ ∀ i < R, (t / Q ^ i) % Q ≠ 0)).card <
        ((Nat.primesLE n).filter (fun p ↦ n / 100 < p)).card := by
    exact_mod_cast hU_lt_S
  obtain ⟨m, hm1, hnot⟩ := exists_bad_m_of_card_lt K n Q R hK rfl hQR_le hU_lt_S_nat
  refine le_csInf hEP.1 ?_
  intro L hL
  by_contra hlt
  push Not at hlt
  apply hnot
  obtain ⟨a, ha_inj, ha_spec⟩ := hL m hm1
  exact ⟨a, ha_inj, fun i ↦ ⟨(ha_spec i).1, lt_trans (ha_spec i).2.1 (by omega), (ha_spec i).2.2⟩⟩

theorem erdos_860.variants.ruzsa :
    Tendsto (fun n : ℕ ↦ (h n : ℝ) / n) atTop atTop := by
  rw [tendsto_atTop]
  intro b
  set K : ℕ := max 1 ⌈b⌉₊
  have hK : 1 ≤ K := le_max_left 1 _
  filter_upwards [eventually_mul_le_h K hK, eventually_ge_atTop 1] with n hn hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hb_le_K : b ≤ (K : ℝ) :=
    (Nat.le_ceil b).trans (by exact_mod_cast le_max_right 1 ⌈b⌉₊)
  have hK_le : (K : ℝ) * (n : ℝ) ≤ (h n : ℝ) := by exact_mod_cast hn
  calc b
      ≤ (K : ℝ) := hb_le_K
    _ ≤ (h n : ℝ) / (n : ℝ) := (le_div_iff₀ hn_pos).mpr hK_le

theorem erdos_860.variants.erdos_selfridge_lower :
    ∀ ε > (0 : ℝ), ∃ᶠ n : ℕ in atTop, (3 - ε) * n ≤ (h n : ℝ) := by
  intro ε hε
  have h3 := (tendsto_atTop.mp erdos_860.variants.ruzsa) 3
  refine (h3.and (eventually_ge_atTop 1)).frequently.mono fun n ⟨hn3, hn1⟩ ↦ ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h3n : 3 * (n : ℝ) ≤ (h n : ℝ) := (le_div_iff₀ hn_pos).mp hn3
  nlinarith

end Erdos860
