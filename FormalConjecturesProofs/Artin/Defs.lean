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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.SplittingField.Construction
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.PrimeCounting

/-!
# Target 1 Layer A: Core Definitions, H3 Sieve Identity, and H4 Seam

Defines the elementary Kummer prime-splitting predicate `splitsInKummer`, the named H4 counting
interface `HooleySplittingBound`, and proves H3 (exact Möbius inclusion-exclusion over squarefree
divisors of a primorial modulus `P`).
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace ArtinLayerA

/-- The set of primes `p` for which `a` is a primitive root modulo `p`. -/
abbrev S (a : ℤ) : Set ℕ :=
  {p : ℕ | p.Prime ∧ orderOf (a : ZMod p) = p - 1}

/-- Elementary prime-splitting condition for the Kummer field `ℚ(ζ_k, a^{1/k})`:
`p` is prime, `p ∤ a`, `k ∣ p - 1`, and `a^((p - 1) / k) ≡ 1 (mod p)`. -/
def splitsInKummer (a : ℤ) (k p : ℕ) : Prop :=
  p.Prime ∧ ¬((p : ℤ) ∣ a) ∧ k ∣ (p - 1) ∧ (a : ZMod p) ^ ((p - 1) / k) = 1

/-- Degree `[ℚ(ζ_k, a^{1/k}) : ℚ]` of the splitting field of `X^k - a` over `ℚ`. -/
noncomputable def kummerDeg (a : ℤ) (k : ℕ) : ℕ :=
  Module.finrank ℚ (Polynomial.X ^ k - Polynomial.C (a : ℚ)).SplittingField

/-- Count of primes `p < x` satisfying `splitsInKummer a k p`. -/
noncomputable def splitCount (a : ℤ) (k x : ℕ) : ℕ :=
  open scoped Classical in
  ((Finset.range x).filter fun p : ℕ => splitsInKummer a k p).card

/-- Count of primes `p < x` with `a` a primitive root modulo `p`. -/
noncomputable def primRootCount (a : ℤ) (x : ℕ) : ℕ :=
  open scoped Classical in
  ((Finset.range x).filter fun p : ℕ => p ∈ S a).card

/-- Count of primes `p < x`. -/
def primeCountLt (x : ℕ) : ℕ :=
  ((Finset.range x).filter Nat.Prime).card

/-- Count of primes `p < x` (`p ∤ a`) not splitting in `K_q` for any prime `q ∣ P`. -/
noncomputable def siftedCount (a : ℤ) (P x : ℕ) : ℕ :=
  open scoped Classical in
  ((Finset.range x).filter fun p : ℕ =>
    p.Prime ∧ ¬((p : ℤ) ∣ a) ∧ ∀ q ∈ P.primeFactors, ¬ splitsInKummer a q p).card

/-- **Hooley's H4 seam** between Layer A (sieve + Kummer degrees) and Layer B (ERH ⇒ effective
prime-splitting count for `K_k = ℚ(ζ_k, a^{1/k})`). -/
def HooleySplittingBound (a : ℤ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ), Squarefree k → ∀ (x : ℕ), 2 ≤ x →
    |(splitCount a k x : ℝ) - (primeCountLt x : ℝ) / (kummerDeg a k : ℝ)| ≤
      C * (Real.sqrt (x : ℝ) * Real.log ((k : ℝ) * (x : ℝ)) +
        Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1)))

lemma intCast_zmod_ne_zero_iff {a : ℤ} {p : ℕ} :
    (a : ZMod p) ≠ 0 ↔ ¬((p : ℤ) ∣ a) := by
  rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- **H3 (primitive-root characterization)**: for prime `p ∤ a`, `a` is a primitive root mod `p`
iff `p` does not satisfy `splitsInKummer a q p` for any prime `q`. -/
theorem mem_S_iff_forall_prime_not_splitsInKummer {a : ℤ} {p : ℕ}
    (hp : p.Prime) (hpa : ¬((p : ℤ) ∣ a)) :
    p ∈ S a ↔ ∀ q : ℕ, q.Prime → ¬ splitsInKummer a q p := by
  have : Fact p.Prime := ⟨hp⟩
  have ha0 : (a : ZMod p) ≠ 0 := intCast_zmod_ne_zero_iff.mpr hpa
  have hpow : (a : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one ha0
  have hdvd : orderOf (a : ZMod p) ∣ p - 1 := orderOf_dvd_of_pow_eq_one hpow
  have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  constructor
  · intro hS q hq ⟨_, _, hqd, hqpow⟩
    have h1 : orderOf (a : ZMod p) ∣ (p - 1) / q := orderOf_dvd_of_pow_eq_one hqpow
    rw [hS.2] at h1
    have hdiv_pos : 0 < (p - 1) / q := Nat.div_pos (Nat.le_of_dvd hp1 hqd) hq.pos
    have hle : p - 1 ≤ (p - 1) / q := Nat.le_of_dvd hdiv_pos h1
    have hlt : (p - 1) / q < p - 1 := Nat.div_lt_self hp1 hq.one_lt
    omega
  · intro hno
    refine ⟨hp, ?_⟩
    by_contra hne
    obtain ⟨m, hm⟩ := hdvd
    have hm1 : m ≠ 1 := by
      intro hm1
      rw [hm1, mul_one] at hm
      exact hne hm.symm
    obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd hm1
    have hqd : q ∣ p - 1 := dvd_trans hqm ⟨orderOf (a : ZMod p), by rw [hm, mul_comm]⟩
    have hord_dvd : orderOf (a : ZMod p) ∣ (p - 1) / q := by
      obtain ⟨r, hr⟩ := hqm
      refine ⟨r, ?_⟩
      have hmul : (orderOf (a : ZMod p) * r) * q = p - 1 := by
        rw [hm, hr]; ring
      exact Nat.div_eq_of_eq_mul_left hq.pos hmul.symm
    have hqpow : (a : ZMod p) ^ ((p - 1) / q) = 1 := orderOf_dvd_iff_pow_eq_one.mp hord_dvd
    exact hno q hq ⟨hp, hpa, hqd, hqpow⟩

lemma splitsInKummer_one {a : ℤ} {p : ℕ} :
    splitsInKummer a 1 p ↔ p.Prime ∧ ¬((p : ℤ) ∣ a) := by
  constructor
  · rintro ⟨hp, hpa, -, -⟩; exact ⟨hp, hpa⟩
  · rintro ⟨hp, hpa⟩
    have : Fact p.Prime := ⟨hp⟩
    refine ⟨hp, hpa, one_dvd _, ?_⟩
    rw [Nat.div_one]
    exact ZMod.pow_card_sub_one_eq_one (intCast_zmod_ne_zero_iff.mpr hpa)

/-- **H3 (multiplicativity on squarefree `k`)**: `p` splits in `K_k` iff `p` splits in `K_q`
for every prime `q ∣ k`. -/
theorem splitsInKummer_iff_forall_primeFactors {a : ℤ} {k p : ℕ} (hk : Squarefree k) :
    splitsInKummer a k p ↔
      p.Prime ∧ ¬((p : ℤ) ∣ a) ∧ ∀ q ∈ k.primeFactors, splitsInKummer a q p := by
  have hk0 : k ≠ 0 := hk.ne_zero
  constructor
  · rintro ⟨hp, hpa, hkd, hkpow⟩
    refine ⟨hp, hpa, fun q hq => ?_⟩
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hqk : q ∣ k := Nat.dvd_of_mem_primeFactors hq
    refine ⟨hp, hpa, dvd_trans hqk hkd, ?_⟩
    obtain ⟨t, rfl⟩ := hqk
    have hdiv : (p - 1) / q = t * ((p - 1) / (q * t)) := by
      obtain ⟨r, hr⟩ := hkd
      have ht0 : t ≠ 0 := right_ne_zero_of_mul hk0
      have h1 : (p - 1) / q = t * r := by
        rw [hr, mul_assoc, Nat.mul_div_cancel_left _ hqp.pos]
      have h2 : (p - 1) / (q * t) = r := by
        rw [hr, Nat.mul_div_cancel_left _ (Nat.mul_pos hqp.pos (Nat.pos_of_ne_zero ht0))]
      rw [h1, h2]
    rw [hdiv, mul_comm, pow_mul, hkpow, one_pow]
  · rintro ⟨hp, hpa, hall⟩
    have : Fact p.Prime := ⟨hp⟩
    have ha0 : (a : ZMod p) ≠ 0 := intCast_zmod_ne_zero_iff.mpr hpa
    have hdvd_ord : orderOf (a : ZMod p) ∣ p - 1 :=
      orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ha0)
    obtain ⟨m, hm⟩ := hdvd_ord
    have hord_pos : 0 < orderOf (a : ZMod p) := by
      have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
      exact Nat.pos_of_dvd_of_pos ⟨m, hm⟩ hp1
    have hq_dvd_m : ∀ q ∈ k.primeFactors, q ∣ m := by
      intro q hq
      obtain ⟨_, _, hqd, hqpow⟩ := hall q hq
      have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
      have h1 : orderOf (a : ZMod p) ∣ (p - 1) / q := orderOf_dvd_of_pow_eq_one hqpow
      have h2 : q * orderOf (a : ZMod p) ∣ p - 1 := by
        obtain ⟨r, hr⟩ := h1
        refine ⟨r, ?_⟩
        calc p - 1 = q * ((p - 1) / q) := (Nat.mul_div_cancel' hqd).symm
          _ = q * (orderOf (a : ZMod p) * r) := by rw [hr]
          _ = q * orderOf (a : ZMod p) * r := by ring
      rw [hm, mul_comm q (orderOf (a : ZMod p))] at h2
      exact (mul_dvd_mul_iff_left hord_pos.ne').mp h2
    have hprod_eq : ∏ q ∈ k.primeFactors, q = k := Nat.prod_primeFactors_of_squarefree hk
    have hk_dvd_m : k ∣ m := by
      rw [← hprod_eq]
      exact Finset.prod_primes_dvd m (fun q hq => (Nat.prime_of_mem_primeFactors hq).prime) hq_dvd_m
    obtain ⟨r, hr⟩ := hk_dvd_m
    have hkd : k ∣ p - 1 := ⟨orderOf (a : ZMod p) * r, by rw [hm, hr]; ring⟩
    refine ⟨hp, hpa, hkd, ?_⟩
    have hdiv : (p - 1) / k = orderOf (a : ZMod p) * r := by
      rw [hm, hr]
      have : orderOf (a : ZMod p) * (k * r) = k * (orderOf (a : ZMod p) * r) := by ring
      rw [this, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hk0)]
    rw [hdiv, pow_mul, pow_orderOf_eq_one, one_pow]

/-- **H3 (exact Möbius inclusion-exclusion)** over all divisors of any squarefree `P`. -/
theorem siftedCount_eq_sum_moebius_splitCount (a : ℤ) {P : ℕ} (hP : Squarefree P) (x : ℕ) :
    (siftedCount a P x : ℝ) =
      ∑ k ∈ P.divisors, (ArithmeticFunction.moebius k : ℝ) * (splitCount a k x : ℝ) := by
  classical
  have hpoint : ∀ p : ℕ,
      (if p.Prime ∧ ¬((p : ℤ) ∣ a) ∧ ∀ q ∈ P.primeFactors, ¬ splitsInKummer a q p
        then (1 : ℝ) else 0) =
      ∑ k ∈ P.divisors,
        (ArithmeticFunction.moebius k : ℝ) * (if splitsInKummer a k p then (1 : ℝ) else 0) := by
    intro p
    by_cases hpa : p.Prime ∧ ¬((p : ℤ) ∣ a)
    · let S_p : Finset ℕ := P.primeFactors.filter (fun q => splitsInKummer a q p)
      let g : ℕ := ∏ q ∈ S_p, q
      have hg_dvd : g ∣ P := by
        calc g ∣ ∏ q ∈ P.primeFactors, q :=
              Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
          _ = P := Nat.prod_primeFactors_of_squarefree hP
      have hg_sq : Squarefree g := hP.squarefree_of_dvd hg_dvd
      have hg_pf : g.primeFactors = S_p := by
        ext q
        rw [Nat.mem_primeFactors]
        constructor
        · rintro ⟨hq, hqg, _⟩
          obtain ⟨r, hrS, hqr⟩ := (hq.prime.dvd_finsetProd_iff id).mp hqg
          have hrp : r.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hrS).1
          have hqeq : q = r := (Nat.prime_dvd_prime_iff_eq hq hrp).mp hqr
          exact hqeq ▸ hrS
        · intro hqS
          have hqp : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hqS).1
          exact ⟨hqp, Finset.dvd_prod_of_mem _ hqS, hg_sq.ne_zero⟩
      have hiff : ∀ k ∈ P.divisors, splitsInKummer a k p ↔ k ∈ g.divisors := by
        intro k hkP
        have hkd : k ∣ P := Nat.dvd_of_mem_divisors hkP
        have hksq : Squarefree k := hP.squarefree_of_dvd hkd
        rw [splitsInKummer_iff_forall_primeFactors hksq, Nat.mem_divisors]
        refine ⟨fun ⟨_, _, hall⟩ => ⟨?_, hg_sq.ne_zero⟩, fun ⟨hkg, _⟩ => ⟨hpa.1, hpa.2, ?_⟩⟩
        · rw [← Nat.prod_primeFactors_of_squarefree hksq]
          exact Finset.prod_primes_dvd g (fun q hq => (Nat.prime_of_mem_primeFactors hq).prime)
            fun q hq => Nat.dvd_of_mem_primeFactors (by
              rw [hg_pf, Finset.mem_filter]
              exact ⟨Nat.primeFactors_mono hkd hP.ne_zero hq, hall q hq⟩)
        · intro q hq
          have hqg : q ∈ g.primeFactors := Nat.primeFactors_mono hkg hg_sq.ne_zero hq
          rw [hg_pf, Finset.mem_filter] at hqg
          exact hqg.2
      have hrhs :
          (∑ k ∈ P.divisors,
            (ArithmeticFunction.moebius k : ℝ) * (if splitsInKummer a k p then (1 : ℝ) else 0)) =
          ∑ k ∈ g.divisors, (ArithmeticFunction.moebius k : ℝ) := by
        simp_rw [mul_ite, mul_one, mul_zero]
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext k
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hkP, hsp⟩; exact (hiff k hkP).mp hsp
        · intro hkg
          have hkP : k ∈ P.divisors :=
            Nat.mem_divisors.mpr ⟨dvd_trans (Nat.dvd_of_mem_divisors hkg) hg_dvd, hP.ne_zero⟩
          exact ⟨hkP, (hiff k hkP).mpr hkg⟩
      rw [hrhs]
      have hmoeb : (∑ k ∈ g.divisors, (ArithmeticFunction.moebius k : ℤ)) =
          if g = 1 then 1 else 0 := by
        have h0 := congr_arg (fun f : ArithmeticFunction ℤ => f g)
          ArithmeticFunction.moebius_mul_coe_zeta
        rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h0
        rw [Nat.sum_divisorsAntidiagonal
          (f := fun x y => ArithmeticFunction.moebius x *
            (↑ArithmeticFunction.zeta : ArithmeticFunction ℤ) y)] at h0
        rw [← h0]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hne : g / k ≠ 0 := Nat.div_ne_zero_iff.mpr
          ⟨(Nat.pos_of_mem_divisors hk).ne',
            Nat.le_of_dvd (Nat.pos_of_ne_zero hg_sq.ne_zero) (Nat.dvd_of_mem_divisors hk)⟩
        simp [ArithmeticFunction.zeta_apply, hne]
      have hmoebR : (∑ k ∈ g.divisors, (ArithmeticFunction.moebius k : ℝ)) =
          if g = 1 then (1 : ℝ) else 0 := by
        have hcast := congr_arg (Int.cast (R := ℝ)) hmoeb
        simpa using hcast
      rw [hmoebR]
      have hg1 : g = 1 ↔ ∀ q ∈ P.primeFactors, ¬ splitsInKummer a q p := by
        constructor
        · intro h1 q hq hsp
          have : q ∈ g.primeFactors := by
            rw [hg_pf, Finset.mem_filter]; exact ⟨hq, hsp⟩
          rw [h1] at this
          simp at this
        · intro hno
          have hemp : S_p = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            exact hno
          simp [g, hemp]
      congr 1
      exact propext ⟨fun h => hg1.mpr h.2.2, fun h => ⟨hpa.1, hpa.2, hg1.mp h⟩⟩
    · have hzero : ∀ k, ¬ splitsInKummer a k p := fun k ⟨hp, hpa', _, _⟩ => hpa ⟨hp, hpa'⟩
      simp [hpa, hzero]
  unfold siftedCount splitCount
  rw [Finset.card_filter, Nat.cast_sum]
  calc (∑ p ∈ Finset.range x,
        ((if p.Prime ∧ ¬((p : ℤ) ∣ a) ∧ ∀ q ∈ P.primeFactors, ¬ splitsInKummer a q p
          then 1 else 0 : ℕ) : ℝ))
      = ∑ p ∈ Finset.range x,
          ∑ k ∈ P.divisors,
            (ArithmeticFunction.moebius k : ℝ) *
              (if splitsInKummer a k p then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← hpoint p]
        split_ifs <;> simp
    _ = ∑ k ∈ P.divisors,
          ∑ p ∈ Finset.range x,
            (ArithmeticFunction.moebius k : ℝ) *
              (if splitsInKummer a k p then (1 : ℝ) else 0) := Finset.sum_comm
    _ = ∑ k ∈ P.divisors,
          (ArithmeticFunction.moebius k : ℝ) *
            (((Finset.range x).filter fun p : ℕ => splitsInKummer a k p).card : ℝ) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.mul_sum, Finset.card_filter, Nat.cast_sum]
        congr 1
        refine Finset.sum_congr rfl fun p _ => ?_
        split_ifs <;> simp

end ArtinLayerA
