/-
Copyright 2025 The Formal Conjectures Authors.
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

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# Giuga's Theorem (1950): Every Strong Giuga Number Has at Least 9 Prime Factors

Proves `AgohGiuga.agoh_giuga.variants.le_primeFactors_card_of_isStrongGiuga`:
if `a` is a strong Giuga number (`a.Composite` and `a ∣ 1 + ∑ i ∈ Finset.Ioo 0 a, i ^ (a - 1)`),
then `9 ≤ a.primeFactors.card`.
-/

@[expose] public section

abbrev Nat.Composite (n : ℕ) : Prop := 1 < n ∧ ¬n.Prime

namespace AgohGiuga

/-- A (strong) Giuga number is a composite number `n` such that
`∑ i ∈ Finset.Ioo 0 n, i ^ (n - 1) ≡ -1 [MOD n]`. -/
def IsStrongGiuga (n : ℕ) : Prop :=
    n.Composite ∧ n ∣ 1 + ∑ i ∈ Finset.Ioo 0 n, i ^ (n - 1)

section Helpers

private lemma sum_range_mul_periodic {M : Type*} [AddCommMonoid M]
    (f : ℕ → M) (p : ℕ) (hf : ∀ n, f (n + p) = f n) (k : ℕ) :
    ∑ i ∈ Finset.range (k * p), f i = k • ∑ r ∈ Finset.range p, f r := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, add_smul, one_smul]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    clear ih
    induction k with
    | zero => simp
    | succ m ihm =>
      rw [Nat.succ_mul, add_assoc, add_comm p r, ← add_assoc, hf, ihm]

private lemma sum_Ioo_pow_zmod (a p : ℕ) (ha : 1 < a) (hpa : p ∣ a) :
    ((∑ i ∈ Finset.Ioo 0 a, i ^ (a - 1) : ℕ) : ZMod p) =
      ((a / p : ℕ) : ZMod p) * ∑ r ∈ Finset.range p, (r : ZMod p) ^ (a - 1) := by
  have hrange : Finset.range a = insert 0 (Finset.Ioo 0 a) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]
    omega
  have h0not : (0 : ℕ) ∉ Finset.Ioo 0 a := by simp
  have hsum_eq : ∑ i ∈ Finset.range a, i ^ (a - 1) = ∑ i ∈ Finset.Ioo 0 a, i ^ (a - 1) := by
    rw [hrange, Finset.sum_insert h0not, Nat.zero_pow (by omega), zero_add]
  rw [← hsum_eq, Nat.cast_sum]
  conv_lhs =>
    arg 1
    rw [← Nat.div_mul_cancel hpa]
  have hper : ∀ n : ℕ, ((n + p : ℕ) : ZMod p) ^ (a - 1) = (n : ZMod p) ^ (a - 1) := by
    intro n
    simp [Nat.cast_add]
  have hmul := sum_range_mul_periodic (fun n : ℕ => ((n : ZMod p) ^ (a - 1))) p hper (a / p)
  simpa only [nsmul_eq_mul, Nat.cast_pow] using hmul

private lemma sum_range_zmod_eq_univ (p : ℕ) [NeZero p] (f : ZMod p → ZMod p) :
    ∑ r ∈ Finset.range p, f (r : ZMod p) = ∑ x : ZMod p, f x := by
  cases p with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ n =>
    rw [← Fin.sum_univ_eq_sum_range (fun r => f (r : ZMod (n + 1))) (n + 1)]
    let e : Fin (n + 1) ≃ ZMod (n + 1) := Equiv.refl _
    refine Fintype.sum_equiv e (fun i : Fin (n + 1) => f (i.val : ZMod (n + 1))) f fun i => ?_
    exact congrArg f (ZMod.natCast_zmod_val (e i))

private lemma sum_pow_zmod_eq_zero_of_not_dvd (p e : ℕ) [Fact p.Prime] (he : ¬ (p - 1) ∣ e) :
    ∑ x : ZMod p, x ^ e = 0 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  have hge_ne : g ^ e ≠ 1 := by
    intro h1
    exact he (hord ▸ orderOf_dvd_iff_pow_eq_one.mpr h1)
  have hval_ne : ((g : ZMod p) ^ e) ≠ 1 := by
    intro h1
    apply hge_ne
    apply Units.ext
    simpa [Units.val_pow_eq_pow_val] using h1
  set S : ZMod p := ∑ x : ZMod p, x ^ e
  have hmulS : (g : ZMod p) ^ e * S = S := by
    rw [Finset.mul_sum]
    have hstep : ∀ x : ZMod p, (g : ZMod p) ^ e * x ^ e = ((g : ZMod p) * x) ^ e :=
      fun x => (mul_pow _ _ _).symm
    simp_rw [hstep]
    exact Fintype.sum_equiv (Units.mulLeft g) (fun x => ((g : ZMod p) * x) ^ e)
      (fun x => x ^ e) (fun _ => rfl)
  have hzero : ((g : ZMod p) ^ e - 1) * S = 0 := by
    rw [sub_mul, one_mul, hmulS, sub_self]
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hval_ne)

private lemma sum_pow_zmod_eq_neg_one_of_dvd (p e : ℕ) [Fact p.Prime] (he0 : 0 < e)
    (he : (p - 1) ∣ e) :
    ∑ x : ZMod p, x ^ e = (-1 : ZMod p) := by
  have hsplit : ∑ x : ZMod p, x ^ e =
      (0 : ZMod p) ^ e + ∑ x ∈ Finset.univ.erase (0 : ZMod p), x ^ e := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
  rw [hsplit, zero_pow (Nat.ne_of_gt he0), zero_add]
  have h1 : ∀ x ∈ Finset.univ.erase (0 : ZMod p), x ^ e = (1 : ZMod p) := by
    intro x hx
    have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
    obtain ⟨k, rfl⟩ := he
    rw [pow_mul, ZMod.pow_card_sub_one_eq_one hx0, one_pow]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  rw [Nat.cast_sub hp1, ZMod.natCast_self, Nat.cast_one, zero_sub]

private lemma strongGiuga_prime_props {a p : ℕ} (ha : IsStrongGiuga a) (hp : p ∈ a.primeFactors) :
    ¬ p ∣ (a / p) ∧ (p - 1) ∣ (a - 1) ∧ p ∣ (a / p - 1) := by
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpa : p ∣ a := Nat.dvd_of_mem_primeFactors hp
  have : Fact p.Prime := ⟨hp_prime⟩
  have hdiv_p : p ∣ 1 + ∑ i ∈ Finset.Ioo 0 a, i ^ (a - 1) := dvd_trans hpa ha.2
  have hz : ((1 + ∑ i ∈ Finset.Ioo 0 a, i ^ (a - 1) : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hdiv_p
  rw [Nat.cast_add, Nat.cast_one, sum_Ioo_pow_zmod a p ha.1.1 hpa,
    sum_range_zmod_eq_univ p (fun x => x ^ (a - 1))] at hz
  have hS_ne : (∑ x : ZMod p, x ^ (a - 1)) ≠ 0 := by
    intro h0
    rw [h0, mul_zero, add_zero] at hz
    exact one_ne_zero hz
  have hdvd_pm1 : (p - 1) ∣ (a - 1) := by
    by_contra hndvd
    exact hS_ne (sum_pow_zmod_eq_zero_of_not_dvd p (a - 1) hndvd)
  have hS_neg1 : ∑ x : ZMod p, x ^ (a - 1) = (-1 : ZMod p) :=
    sum_pow_zmod_eq_neg_one_of_dvd p (a - 1) (by have := ha.1.1; omega) hdvd_pm1
  rw [hS_neg1, mul_neg_one] at hz
  have hq_one : ((a / p : ℕ) : ZMod p) = 1 := by
    linear_combination -hz
  have hndvd_q : ¬ p ∣ (a / p) := by
    intro hd
    have h0 : ((a / p : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    rw [h0] at hq_one
    exact zero_ne_one hq_one
  have hq_pos : 1 ≤ a / p := Nat.div_pos (Nat.le_of_dvd (by have := ha.1.1; omega) hpa) hp_prime.pos
  have hdvd_qm1 : p ∣ (a / p - 1) := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hq_pos, hq_one, Nat.cast_one, sub_self]
  exact ⟨hndvd_q, hdvd_pm1, hdvd_qm1⟩

private lemma strongGiuga_squarefree {a : ℕ} (ha : IsStrongGiuga a) : Squarefree a := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  have hpa : p ∣ a := dvd_trans (dvd_mul_right p p) hpp
  have hmem : p ∈ a.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpa, by have := ha.1.1; omega⟩
  have hndvd := (strongGiuga_prime_props ha hmem).1
  obtain ⟨k, hk⟩ := hpp
  apply hndvd
  refine ⟨k, ?_⟩
  rw [hk, mul_assoc, Nat.mul_div_cancel_left _ hp.pos]

private lemma strongGiuga_odd {a : ℕ} (ha : IsStrongGiuga a) : ¬ 2 ∣ a := by
  intro h2
  have hsq : Squarefree a := strongGiuga_squarefree ha
  have h2_mem : 2 ∈ a.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, by have := ha.1.1; omega⟩
  have hq_gt1 : 1 < a / 2 := by
    by_contra hle
    have hdiv : a / 2 * 2 = a := Nat.div_mul_cancel h2
    have h1 : a = 2 := by have := ha.1.1; omega
    exact ha.1.2 (h1 ▸ Nat.prime_two)
  obtain ⟨p, hp, hpq⟩ := Nat.exists_prime_and_dvd (Nat.ne_of_gt hq_gt1)
  have hpa : p ∣ a := dvd_trans hpq (Nat.div_dvd_of_dvd h2)
  have hp_ne2 : p ≠ 2 := by
    rintro rfl
    exact (strongGiuga_prime_props ha h2_mem).1 hpq
  have hp_mem : p ∈ a.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpa, by have := ha.1.1; omega⟩
  have hpm1 : (p - 1) ∣ (a - 1) := (strongGiuga_prime_props ha hp_mem).2.1
  have h2_pm1 : 2 ∣ (p - 1) := by
    have hodd := hp.eq_two_or_odd.resolve_left hp_ne2
    omega
  have h2_am1 : 2 ∣ (a - 1) := dvd_trans h2_pm1 hpm1
  have := ha.1.1
  omega

private lemma strongGiuga_sum_recip_gt_one {a : ℕ} (ha : IsStrongGiuga a) :
    (1 : ℚ) < ∑ p ∈ a.primeFactors, (1 / (p : ℚ)) := by
  have ha0 : a ≠ 0 := by have := ha.1.1; omega
  have hsq : Squarefree a := strongGiuga_squarefree ha
  have hprod : ∏ p ∈ a.primeFactors, p = a := Nat.prod_primeFactors_of_squarefree hsq
  have hcard2 : 2 ≤ a.primeFactors.card := by
    by_contra hlt
    interval_cases hc : a.primeFactors.card
    · have hempty : a.primeFactors = ∅ := Finset.card_eq_zero.mp hc
      rw [hempty, Finset.prod_empty] at hprod
      have := ha.1.1; omega
    · obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hc
      have hp_mem : p ∈ a.primeFactors := by rw [hp_eq]; exact Finset.mem_singleton_self p
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      rw [hp_eq, Finset.prod_singleton] at hprod
      exact ha.1.2 (hprod ▸ hp_prime)
  set M : ℕ := ∑ p ∈ a.primeFactors, a / p
  have hM_ge2 : 2 ≤ M := by
    have hterm : ∀ p ∈ a.primeFactors, 1 ≤ a / p := fun p hp =>
      Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero ha0) (Nat.dvd_of_mem_primeFactors hp))
        (Nat.prime_of_mem_primeFactors hp).pos
    calc 2 ≤ a.primeFactors.card := hcard2
      _ = ∑ _p ∈ a.primeFactors, 1 := by simp
      _ ≤ ∑ p ∈ a.primeFactors, a / p := Finset.sum_le_sum hterm
  have hp_dvd : ∀ p ∈ a.primeFactors, p ∣ (M - 1) := by
    intro p hp
    have hsplit : M = a / p + ∑ q ∈ a.primeFactors.erase p, a / q :=
      (Finset.add_sum_erase _ _ hp).symm
    have hq_ge1 : 1 ≤ a / p :=
      Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero ha0) (Nat.dvd_of_mem_primeFactors hp))
        (Nat.prime_of_mem_primeFactors hp).pos
    have hsub : M - 1 = (a / p - 1) + ∑ q ∈ a.primeFactors.erase p, a / q := by
      rw [hsplit]; omega
    rw [hsub]
    apply dvd_add (strongGiuga_prime_props ha hp).2.2
    apply Finset.dvd_sum
    intro q hq
    have hqp : q ≠ p := (Finset.mem_erase.mp hq).1
    have hq_mem : q ∈ a.primeFactors := (Finset.mem_erase.mp hq).2
    have hcop : Nat.Coprime p q :=
      (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq_mem)).mpr hqp.symm
    have hpq_dvd : p * q ∣ a :=
      hcop.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp)
        (Nat.dvd_of_mem_primeFactors hq_mem)
    obtain ⟨k, hk⟩ := hpq_dvd
    refine ⟨k, ?_⟩
    rw [hk, mul_comm p q, mul_assoc,
      Nat.mul_div_cancel_left _ (Nat.prime_of_mem_primeFactors hq_mem).pos]
  have ha_dvd : a ∣ (M - 1) := by
    rw [← hprod]
    exact Finset.prod_primes_dvd (M - 1)
      (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime) hp_dvd
  have ha_le : a ≤ M - 1 := Nat.le_of_dvd (by omega) ha_dvd
  have ha_lt_M : (a : ℚ) < (M : ℚ) := by exact_mod_cast (show a < M by omega)
  have hM_eq : (M : ℚ) = (a : ℚ) * ∑ p ∈ a.primeFactors, (1 / (p : ℚ)) := by
    rw [Finset.mul_sum]
    dsimp only [M]
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpa : p ∣ a := Nat.dvd_of_mem_primeFactors hp
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
    rw [Nat.cast_div hpa hp0]
    ring
  rw [hM_eq] at ha_lt_M
  have ha_pos : (0 : ℚ) < (a : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha0)
  nlinarith

private def first8OddPrimes : Finset ℕ := {3, 5, 7, 11, 13, 17, 19, 23}

private lemma sum_recip_first8OddPrimes_lt_one :
    ∑ q ∈ first8OddPrimes, (1 / (q : ℚ)) < 1 := by
  norm_num [first8OddPrimes]

private lemma odd_prime_ge_29_of_not_mem (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2)
    (hnot : p ∉ first8OddPrimes) : 29 ≤ p := by
  by_contra hlt
  have hlt29 : p < 29 := Nat.lt_of_not_ge hlt
  have hdec : ∀ n < 29, n.Prime → n ≠ 2 → n ∈ first8OddPrimes := by decide
  exact hnot (hdec p hlt29 hp h2)

end Helpers

/--
Giuga showed that a Giuga number has at least 9 prime factors.
Ref: G. Giuga, *Su una presumibile proprieta caratteristica dei numeri primi*.
-/
theorem agoh_giuga.variants.le_primeFactors_card_of_isStrongGiuga
    (a : ℕ) (ha : IsStrongGiuga a) : 9 ≤ a.primeFactors.card := by
  by_contra hlt
  have hle8 : a.primeFactors.card ≤ 8 := by omega
  have hgt1 : (1 : ℚ) < ∑ p ∈ a.primeFactors, (1 / (p : ℚ)) := strongGiuga_sum_recip_gt_one ha
  set P := a.primeFactors
  set S := first8OddPrimes
  have hScard : S.card = 8 := by decide
  have hP_union : (P ∩ S) ∪ (P \ S) = P := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hP_disj : Disjoint (P ∩ S) (P \ S) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hS_union : (P ∩ S) ∪ (S \ P) = S := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hS_disj : Disjoint (P ∩ S) (S \ P) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
  have hsplitP : ∑ p ∈ P, (1 / (p : ℚ)) =
      ∑ p ∈ P ∩ S, (1 / (p : ℚ)) + ∑ p ∈ P \ S, (1 / (p : ℚ)) := by
    rw [← Finset.sum_union hP_disj, hP_union]
  have hsplitS : ∑ q ∈ S, (1 / (q : ℚ)) =
      ∑ q ∈ P ∩ S, (1 / (q : ℚ)) + ∑ q ∈ S \ P, (1 / (q : ℚ)) := by
    rw [← Finset.sum_union hS_disj, hS_union]
  have hcard_le : (P \ S).card ≤ (S \ P).card := by
    have hP : (P ∩ S).card + (P \ S).card = P.card := Finset.card_inter_add_card_sdiff P S
    have hS : (S ∩ P).card + (S \ P).card = S.card := Finset.card_inter_add_card_sdiff S P
    rw [Finset.inter_comm] at hS
    omega
  have hP2_le : ∑ p ∈ P \ S, (1 / (p : ℚ)) ≤ ((P \ S).card : ℚ) * (1 / 29) := by
    calc ∑ p ∈ P \ S, (1 / (p : ℚ))
        ≤ ∑ _p ∈ P \ S, (1 / 29 : ℚ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpP : p ∈ P := (Finset.mem_sdiff.mp hp).1
          have hpNotS : p ∉ S := (Finset.mem_sdiff.mp hp).2
          have hpPrime : p.Prime := Nat.prime_of_mem_primeFactors hpP
          have hpNe2 : p ≠ 2 := by
            rintro rfl
            exact strongGiuga_odd ha (Nat.dvd_of_mem_primeFactors hpP)
          have hge29 : (29 : ℚ) ≤ (p : ℚ) :=
            Nat.cast_le.mpr (odd_prime_ge_29_of_not_mem p hpPrime hpNe2 hpNotS)
          exact one_div_le_one_div_of_le (by norm_num) hge29
      _ = ((P \ S).card : ℚ) * (1 / 29) := by simp
  have hS2_ge : ((S \ P).card : ℚ) * (1 / 23) ≤ ∑ q ∈ S \ P, (1 / (q : ℚ)) := by
    calc ((S \ P).card : ℚ) * (1 / 23)
        = ∑ _q ∈ S \ P, (1 / 23 : ℚ) := by simp
      _ ≤ ∑ q ∈ S \ P, (1 / (q : ℚ)) := by
          refine Finset.sum_le_sum fun q hq => ?_
          have hqS : q ∈ S := (Finset.mem_sdiff.mp hq).1
          have hq_bounds : 0 < q ∧ q ≤ 23 := by
            have hdec : ∀ x ∈ first8OddPrimes, 0 < x ∧ x ≤ 23 := by decide
            exact hdec q hqS
          have hq_pos : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr hq_bounds.1
          have hq_le : (q : ℚ) ≤ 23 := Nat.cast_le.mpr hq_bounds.2
          exact one_div_le_one_div_of_le hq_pos hq_le
  have hmid : ((P \ S).card : ℚ) * (1 / 29) ≤ ((S \ P).card : ℚ) * (1 / 23) := by
    have hc : ((P \ S).card : ℚ) ≤ ((S \ P).card : ℚ) := Nat.cast_le.mpr hcard_le
    nlinarith
  have hleS : ∑ p ∈ P, (1 / (p : ℚ)) ≤ ∑ q ∈ S, (1 / (q : ℚ)) := by
    rw [hsplitP, hsplitS]
    linarith
  linarith [sum_recip_first8OddPrimes_lt_one]

end AgohGiuga
