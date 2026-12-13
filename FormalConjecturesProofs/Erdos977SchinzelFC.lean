/-
Copyright 2026 The Formal Conjectures Authors.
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

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Erdős Problem 977 — Schinzel's Theorem (`P(2^n - 1) > 2n` for `n > 12`)

Elementary proof of Schinzel [Sc62]: for every integer `n > 12`, the greatest prime factor of
`2^n - 1` strictly exceeds `2n`.

The proof combines:
1. Cyclotomic non-primitive divisor uniqueness (`Φ_m(2)` has at most one non-primitive prime factor,
   namely `maxPrimeFac m`, dividing to at most the first power);
2. Möbius-inversion lower bounds on `|Φ_m(2)|` and on the coprime Aurifeuillian Gaussian-norm
   factors `N(Φ_k(1 + i))` and `N(Φ_k(-1 - i))` of `Φ_{4k}(2)` for odd `k`;
3. Quadratic reciprocity for `2` (`ZMod.exists_sq_eq_two_iff`) excluding `p = n + 1` in all
   congruence classes `n ≢ 4 (mod 8)`, and the two distinct coprime Aurifeuillian primitive prime
   divisors for `n ≡ 4 (mod 8)`.

*Reference:*
- [Sc62] Schinzel, A., *On primitive prime factors of `a^n - b^n`*, Proc. Cambridge Philos. Soc.
  58 (1962), 555–562.
-/

@[expose] public section

namespace Nat

/-- The greatest prime divisor of a natural number `n > 1`.
Takes the junk value `0` for `n = 0` and `1` for `n = 1`. -/
def maxPrimeFac (n : ℕ) : ℕ := if n = 1 then 1 else n.primeFactorsList.getLastI

private lemma le_maxPrimeFac_loc {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (h_dvd : p ∣ n) :
    p ≤ maxPrimeFac n := by
  have hmem : p ∈ n.primeFactorsList := (mem_primeFactorsList hn).2 ⟨hp, h_dvd⟩
  have hlist : n.primeFactorsList ≠ [] := List.ne_nil_of_mem hmem
  have hn_one : n ≠ 1 := ((primeFactorsList_ne_nil n).1 hlist).ne'
  have hp_last : p ≤ n.primeFactorsList.getLast hlist :=
    (primeFactorsList_sorted n).pairwise.rel_getLast hmem
  simpa [maxPrimeFac, hn_one, List.getLastI_eq_getLast?_getD,
    List.getLast?_eq_getLast_of_ne_nil hlist] using hp_last

private lemma maxPrimeFac_le_self {n : ℕ} (hn : 1 ≤ n) : maxPrimeFac n ≤ n := by
  by_cases h1 : n = 1
  · simp [maxPrimeFac, h1]
  · have hlt : 1 < n := by omega
    have hlist : n.primeFactorsList ≠ [] := (primeFactorsList_ne_nil n).2 hlt
    have hmem : n.primeFactorsList.getLast hlist ∈ n.primeFactorsList := List.getLast_mem hlist
    have hdvd : n.primeFactorsList.getLast hlist ∣ n := dvd_of_mem_primeFactorsList hmem
    have hle : n.primeFactorsList.getLast hlist ≤ n := Nat.le_of_dvd (by omega) hdvd
    simpa [maxPrimeFac, h1, List.getLastI_eq_getLast?_getD,
      List.getLast?_eq_getLast_of_ne_nil hlist] using hle

end Nat

namespace Erdos977

open Polynomial ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- Sum of `μ q` over divisors of `n ≠ 1` is `0`. -/
private lemma sum_divisors_moebius {n : ℕ} (hn1 : n ≠ 1) : ∑ q ∈ n.divisors, μ q = 0 := by
  have h := congr_arg (fun f : ArithmeticFunction ℤ => f n) ArithmeticFunction.moebius_mul_coe_zeta
  rw [ArithmeticFunction.coe_mul_zeta_apply] at h
  simpa [hn1] using h

private lemma abs_moebius_le_one (n : ℕ) : |μ n| ≤ 1 := by
  by_cases h : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree h]
    simp
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]
    simp

private lemma prod_le_prod_of_nonneg {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hprod_nn : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hih := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hfga hih hprod_nn (le_trans hfa hfga)

/-- Structurally recursive binary modular exponentiation `b ^ e % m` (fuel 10 covers `e < 1024`). -/
private def powModAux (b m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | fuel + 1, e =>
    if e = 0 then 1 % m
    else
      let h := powModAux b m fuel (e / 2)
      let s := (h * h) % m
      if e % 2 = 0 then s else (b * s) % m

private def powMod (b e m : ℕ) : ℕ := powModAux b m 10 e

private lemma powModAux_eq (b m fuel e : ℕ) (he : e < 2 ^ fuel) :
    powModAux b m fuel e = b ^ e % m := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e = 0 := by simp at he; omega
    subst he0; simp [powModAux]
  | succ fuel ih =>
    unfold powModAux
    split_ifs with he0 hev
    · subst he0; simp
    · have hlt : e / 2 < 2 ^ fuel := by rw [pow_succ'] at he; omega
      rw [ih (e / 2) hlt]
      have hsq : (b ^ (e / 2) % m * (b ^ (e / 2) % m)) % m = b ^ (2 * (e / 2)) % m := by
        rw [← Nat.mul_mod, ← pow_add, ← two_mul]
      dsimp only
      rw [hsq]
      have : 2 * (e / 2) = e := by omega
      rw [this]
    · have hlt : e / 2 < 2 ^ fuel := by rw [pow_succ'] at he; omega
      rw [ih (e / 2) hlt]
      have hsq : (b ^ (e / 2) % m * (b ^ (e / 2) % m)) % m = b ^ (2 * (e / 2)) % m := by
        rw [← Nat.mul_mod, ← pow_add, ← two_mul]
      dsimp only
      rw [hsq, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← pow_succ']
      have : 2 * (e / 2) + 1 = e := by omega
      rw [this]

/-- Witness helper: any prime `p > 2 * n` (`n < 1024`) with `powMod 2 n p = 1` certifies
`2 * n < Nat.maxPrimeFac (2 ^ n - 1)`. -/
private lemma witness_prime {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime) (hgt : 2 * n < p)
    (hmod : powMod 2 n p = 1) (hn1024 : n < 1024 := by omega) :
    2 * n < Nat.maxPrimeFac (2 ^ n - 1) := by
  unfold powMod at hmod
  rw [powModAux_eq 2 p 10 n (by omega)] at hmod
  have hpow : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
  have hne : 2 ^ n - 1 ≠ 0 := by
    have : 2 ≤ 2 ^ n := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hn)
    omega
  have hdvd : p ∣ 2 ^ n - 1 := by
    rw [Nat.dvd_iff_mod_eq_zero]
    have hdiv := Nat.div_add_mod (2 ^ n) p
    have hsub : 2 ^ n - 1 = p * (2 ^ n / p) := by omega
    rw [hsub, Nat.mul_mod_right]
  exact lt_of_lt_of_le hgt (Nat.le_maxPrimeFac_loc hne hp hdvd)

/-- Evaluation of the `m`-th cyclotomic polynomial at `2` as a positive integer. -/
private noncomputable def phiTwo (m : ℕ) : ℕ := ((cyclotomic m ℤ).eval 2).natAbs

private lemma eval_cyclotomic_two_pos {m : ℕ} (hm : 1 ≤ m) :
    0 < (cyclotomic m ℤ).eval (2 : ℤ) := by
  rcases eq_or_lt_of_le hm with rfl | h1
  · simp [cyclotomic_one]
  · rcases eq_or_lt_of_le (show 2 ≤ m by omega) with rfl | h2
    · simp [cyclotomic_two]
    · exact Polynomial.cyclotomic_pos h2 2

private lemma phiTwo_coe {m : ℕ} (hm : 1 ≤ m) :
    (phiTwo m : ℤ) = (cyclotomic m ℤ).eval 2 := by
  unfold phiTwo
  exact Int.natAbs_of_nonneg (eval_cyclotomic_two_pos hm).le

private lemma phiTwo_dvd_two_pow_sub_one {m : ℕ} (hm : 1 ≤ m) :
    phiTwo m ∣ 2 ^ m - 1 := by
  have hdvdP : cyclotomic m ℤ ∣ X ^ m - 1 := Polynomial.cyclotomic.dvd_X_pow_sub_one m ℤ
  rcases hdvdP with ⟨Q, hQ⟩
  have hev := congr_arg (Polynomial.eval (2 : ℤ)) hQ
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_mul] at hev
  have hdvdZ : (phiTwo m : ℤ) ∣ (2 : ℤ) ^ m - 1 := ⟨Q.eval 2, by rw [phiTwo_coe hm, ← hev]⟩
  have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
  have hcast : ((2 ^ m - 1 : ℕ) : ℤ) = (2 : ℤ) ^ m - 1 := by
    rw [Nat.cast_sub h1]; push_cast; rfl
  rw [← hcast] at hdvdZ
  exact Int.ofNat_dvd.mp hdvdZ

/-- Every prime divisor of `2 ^ m - 1` is odd. -/
private lemma odd_of_prime_dvd_two_pow_sub_one {m p : ℕ} (hp : p.Prime) (hm : 1 ≤ m)
    (hdvd : p ∣ 2 ^ m - 1) : p ≠ 2 := by
  intro rfl
  have heven : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega)
  have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
  have : 2 ∣ 1 := by
    have := (Nat.dvd_sub_iff_right (show 1 ≤ 2 ^ m from h1) heven).mp hdvd
    exact this
  omega

/-- Key modular congruence: for an odd prime `p`, if `p ∣ a - 1` then
`∑ j ∈ range p, a ^ j ≡ p [ZMOD p ^ 2]`, hence `¬ (p ^ 2 : ℤ) ∣ ∑ j ∈ range p, a ^ j`. -/
private lemma not_sq_dvd_geom_sum {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {a : ℤ}
    (ha : (p : ℤ) ∣ a - 1) :
    ¬ ((p : ℤ) ^ 2 ∣ ∑ j ∈ Finset.range p, a ^ j) := by
  rcases ha with ⟨k, hk⟩
  have ha_eq : a = 1 + (p : ℤ) * k := by linarith
  have hpow : ∀ j : ℕ, ((p : ℤ) ^ 2) ∣ (a ^ j - (1 + (j : ℤ) * (p : ℤ) * k)) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rcases ih with ⟨c, hc⟩
      have h1 : a ^ (j + 1) - (1 + ((j + 1 : ℕ) : ℤ) * (p : ℤ) * k) =
          (a ^ j - (1 + (j : ℤ) * (p : ℤ) * k)) * a +
          (j : ℤ) * (p : ℤ) ^ 2 * k ^ 2 := by
        rw [pow_succ, ha_eq]; push_cast; ring
      rw [h1, hc]
      refine ⟨c * a + (j : ℤ) * k ^ 2, ?_⟩
      ring
  have hsum_dvd : ((p : ℤ) ^ 2) ∣
      (∑ j ∈ Finset.range p, a ^ j) -
        ∑ j ∈ Finset.range p, (1 + (j : ℤ) * (p : ℤ) * k) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.dvd_sum fun j _ => hpow j
  have hsum_val : ∑ j ∈ Finset.range p, (1 + (j : ℤ) * (p : ℤ) * k) =
      (p : ℤ) + (p : ℤ) * k * (∑ j ∈ Finset.range p, (j : ℤ)) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _; ring
  have hgauss : ∑ j ∈ Finset.range p, (j : ℤ) = ((p * (p - 1) / 2 : ℕ) : ℤ) := by
    rw [← Nat.cast_sum, Finset.sum_range_id]
  have hp_odd : 2 ∣ p - 1 := by
    have := hp.eq_two_or_odd
    rcases this with rfl | hodd
    · exact absurd rfl hp2
    · omega
  have htri_dvd : (p : ℤ) ∣ ∑ j ∈ Finset.range p, (j : ℤ) := by
    rw [hgauss]
    rcases hp_odd with ⟨t, ht⟩
    have hmul : p * (p - 1) / 2 = p * t := by
      rw [ht, ← mul_assoc, mul_comm p 2, mul_assoc, Nat.mul_div_right _ (by norm_num)]
    rw [hmul]
    exact ⟨(t : ℤ), by push_cast; ring⟩
  have hsq_tri : (p : ℤ) ^ 2 ∣ (p : ℤ) * k * (∑ j ∈ Finset.range p, (j : ℤ)) := by
    rcases htri_dvd with ⟨t, ht⟩
    rw [ht]
    exact ⟨k * t, by ring⟩
  intro hdiv
  have hdiff : (p : ℤ) ^ 2 ∣ ∑ j ∈ Finset.range p, (1 + (j : ℤ) * (p : ℤ) * k) := by
    have := dvd_sub hdiv hsum_dvd
    simpa using this
  rw [hsum_val] at hdiff
  have hp_dvd : (p : ℤ) ^ 2 ∣ (p : ℤ) := by
    have := dvd_sub hdiff hsq_tri
    simpa using this
  have hnat : p ^ 2 ∣ p := by exact_mod_cast hp_dvd
  have hle : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos hnat
  have hp2_ge : 2 ≤ p := hp.two_le
  nlinarith

/-- Non-primitive prime factor classification for `Φ_m(2)`:
if `m ≥ 3`, `p` is prime, `p ∣ phiTwo m`, and `orderOf (2 : ZMod p) < m`, then
`p = Nat.maxPrimeFac m` and `¬ p ^ 2 ∣ phiTwo m`. -/
private lemma nonprim_prime_eq_maxPrimeFac {m p : ℕ} (hm : 3 ≤ m) (hp : p.Prime)
    (hdvd : p ∣ phiTwo m) (hlt : orderOf (2 : ZMod p) < m) :
    p = Nat.maxPrimeFac m ∧ ¬ p ^ 2 ∣ phiTwo m := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_dvd_pow : p ∣ 2 ^ m - 1 := hdvd.trans (phiTwo_dvd_two_pow_sub_one (by omega))
  have hp2 : p ≠ 2 := odd_of_prime_dvd_two_pow_sub_one hp (by omega) hp_dvd_pow
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have hle := Nat.le_of_dvd (by norm_num) hd
    have := hp.two_le
    omega
  -- `(2 : ZMod p) ^ m = 1`, so `d = orderOf (2 : ZMod p)` divides `m` and `p - 1`.
  have h2m_eq1 : (2 : ZMod p) ^ m = 1 := by
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
    have h0 : ((2 ^ m - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hp_dvd_pow
    rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_eq_zero] at h0
    exact h0
  set d := orderOf (2 : ZMod p)
  have hd_dvd_m : d ∣ m := orderOf_dvd_of_pow_eq_one h2m_eq1
  have hd_dvd_pm1 : d ∣ p - 1 := by
    apply orderOf_dvd_of_pow_eq_one
    exact ZMod.pow_card_sub_one_eq_one h2_ne
  have hd_pos : 0 < d := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨m, by omega, h2m_eq1⟩)
  have hd_lt_p : d < p := lt_of_le_of_lt (Nat.le_of_dvd (by have := hp.two_le; omega) hd_dvd_pm1)
    (by have := hp.two_le; omega)
  -- `2` is a root of `cyclotomic m (ZMod p)`.
  have hroot_phi : Polynomial.IsRoot (cyclotomic m (ZMod p)) (2 : ZMod p) := by
    rw [Polynomial.IsRoot.def]
    have hmap := Polynomial.map_cyclotomic m (Int.castRingHom (ZMod p))
    rw [← hmap, Polynomial.eval_map]
    have h2cast : (2 : ZMod p) = Int.castRingHom (ZMod p) 2 := by simp
    rw [h2cast, Polynomial.eval₂_hom]
    have hZ : (p : ℤ) ∣ (cyclotomic m ℤ).eval 2 := by
      rw [← phiTwo_coe (by omega)]
      exact_mod_cast hdvd
    rcases hZ with ⟨c, hc⟩
    rw [hc]
    simp
  -- Write `m = p ^ a * r` with `p ∤ r`.
  set a := m.factorization p
  set r := m / p ^ a
  have hpa_dvd : p ^ a ∣ m := Nat.ordProj_dvd m p
  have hm_eq : p ^ a * r = m := Nat.mul_div_cancel' hpa_dvd
  have hr_pos : 0 < r := by
    by_contra hr0; push Not at hr0
    have hr_eq : r = 0 := Nat.eq_zero_of_le_zero hr0
    rw [hr_eq, mul_zero] at hm_eq
    omega
  have hp_ndvd_r : ¬ p ∣ r := by
    intro hpr
    have hpow_dvd : p ^ (a + 1) ∣ m := by
      rw [← hm_eq, pow_succ]
      rcases hpr with ⟨t, ht⟩
      exact ⟨t, by rw [ht]; ring⟩
    have hle := (hp.pow_dvd_iff_le_factorization (by omega : m ≠ 0)).mp hpow_dvd
    omega
  have hd_dvd_r : d ∣ r := by
    have hcop : Nat.Coprime d (p ^ a) :=
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd_pos hd_lt_p)).symm.pow_right a
    rw [← hm_eq] at hd_dvd_m
    exact hcop.dvd_of_dvd_mul_left hd_dvd_m
  -- Helper: in `(ZMod p)[X]`, `rootMultiplicity 2 (X ^ r - 1) ≤ 1`.
  have hrm_le1 : Polynomial.rootMultiplicity (2 : ZMod p) ((X : (ZMod p)[X]) ^ r - 1) ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have hne : ((X : (ZMod p)[X]) ^ r - 1) ≠ 0 := by
      intro h0
      have hdeg := congr_arg Polynomial.natDegree h0
      rw [show (1 : (ZMod p)[X]) = C 1 from rfl, Polynomial.natDegree_X_pow_sub_C,
        Polynomial.natDegree_zero] at hdeg
      omega
    have hdvd2 : (X - C (2 : ZMod p)) ^ 2 ∣ (X : (ZMod p)[X]) ^ r - 1 :=
      (Polynomial.le_rootMultiplicity_iff hne).mp hgt
    rcases hdvd2 with ⟨Q, hQ⟩
    have hderiv := congr_arg Polynomial.derivative hQ
    have hev := congr_arg (Polynomial.eval (2 : ZMod p)) hderiv
    simp only [Polynomial.derivative_sub, Polynomial.derivative_pow, Polynomial.derivative_X,
      Polynomial.derivative_one, sub_zero, mul_one, Polynomial.derivative_mul,
      Polynomial.derivative_C, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_C, sub_self,
      Nat.reduceSub, pow_one, zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_mul,
      add_zero] at hev
    have hr_ne : (r : ZMod p) ≠ 0 := by
      intro h0; exact hp_ndvd_r ((ZMod.natCast_eq_zero_iff r p).mp h0)
    have hpow_ne : (2 : ZMod p) ^ (r - 1) ≠ 0 := pow_ne_zero _ h2_ne
    exact mul_ne_zero hr_ne hpow_ne hev
  -- Helper: `2` is a root of `X ^ d - 1` in `ZMod p`.
  have hroot_Xd : Polynomial.IsRoot ((X : (ZMod p)[X]) ^ d - 1) (2 : ZMod p) := by
    simp [Polynomial.IsRoot, d, pow_orderOf_eq_one]
  -- Frobenius in `(ZMod p)[X]`: `(X ^ k - 1) ^ (p ^ a) = X ^ (p ^ a * k) - 1`.
  have hfrob : ∀ k : ℕ, ((X : (ZMod p)[X]) ^ k - 1) ^ (p ^ a) = X ^ (p ^ a * k) - 1 := by
    intro k
    rw [sub_pow_char_pow_of_commute (R := (ZMod p)[X]) p a (Commute.one_right _)]
    rw [one_pow, ← pow_mul, mul_comm k (p ^ a)]
  -- Show `d = r`! Otherwise `p ^ a * d < m`, contradicting `hrm_le1`.
  have hdr : d = r := by
    by_contra hne_dr
    have hlt_dr : d < r := lt_of_le_of_ne (Nat.le_of_dvd hr_pos hd_dvd_r) hne_dr
    have hpad_dvd : p ^ a * d ∣ m := by rw [← hm_eq]; exact mul_dvd_mul_left (p ^ a) hd_dvd_r
    have hpad_lt : p ^ a * d < m := by
      rw [← hm_eq]; exact Nat.mul_lt_mul_of_pos_left hlt_dr (pow_pos hp.pos a)
    have hdvd_polyZ : (X ^ (p ^ a * d) - 1) * cyclotomic m ℤ ∣ X ^ m - 1 :=
      Polynomial.X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ
        (Nat.mem_properDivisors.mpr ⟨hpad_dvd, hpad_lt⟩)
    have hdvd_polyP : ((X : (ZMod p)[X]) ^ (p ^ a * d) - 1) * cyclotomic m (ZMod p) ∣
        X ^ m - 1 := by
      rcases hdvd_polyZ with ⟨Q, hQ⟩
      refine ⟨Q.map (Int.castRingHom (ZMod p)), ?_⟩
      have hmap := congr_arg (Polynomial.map (Int.castRingHom (ZMod p))) hQ
      simpa [Polynomial.map_cyclotomic] using hmap
    rw [← hm_eq, ← hfrob d, ← hfrob r] at hdvd_polyP
    have hrm_pow : ∀ (q : (ZMod p)[X]), q ≠ 0 → ∀ k : ℕ,
        Polynomial.rootMultiplicity (2 : ZMod p) (q ^ k) =
          k * Polynomial.rootMultiplicity (2 : ZMod p) q := by
      intro q hq k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero k hq) hq), ih]
        ring
    have hne_Xr : (X : (ZMod p)[X]) ^ r - 1 ≠ 0 := by
      intro h0
      have hdeg := congr_arg Polynomial.natDegree h0
      rw [show (1 : (ZMod p)[X]) = C 1 from rfl, Polynomial.natDegree_X_pow_sub_C,
        Polynomial.natDegree_zero] at hdeg
      omega
    have hne_Xd : (X : (ZMod p)[X]) ^ d - 1 ≠ 0 := by
      intro h0
      have hdeg := congr_arg Polynomial.natDegree h0
      rw [show (1 : (ZMod p)[X]) = C 1 from rfl, Polynomial.natDegree_X_pow_sub_C,
        Polynomial.natDegree_zero] at hdeg
      omega
    have hne_rhs : ((X : (ZMod p)[X]) ^ r - 1) ^ (p ^ a) ≠ 0 := pow_ne_zero _ hne_Xr
    have hne_lhs1 : ((X : (ZMod p)[X]) ^ d - 1) ^ (p ^ a) ≠ 0 := pow_ne_zero _ hne_Xd
    have hne_lhs2 : cyclotomic m (ZMod p) ≠ 0 := Polynomial.cyclotomic_ne_zero m (ZMod p)
    have hrm_ge : p ^ a + 1 ≤
        Polynomial.rootMultiplicity (2 : ZMod p) (((X : (ZMod p)[X]) ^ r - 1) ^ (p ^ a)) := by
      have hle_mul := Polynomial.rootMultiplicity_le_rootMultiplicity_of_dvd hne_rhs hdvd_polyP 2
      rw [hm_eq, Polynomial.rootMultiplicity_mul (mul_ne_zero hne_lhs1 hne_lhs2),
        hrm_pow _ hne_Xd] at hle_mul
      have h1 : 1 ≤ Polynomial.rootMultiplicity (2 : ZMod p) ((X : (ZMod p)[X]) ^ d - 1) :=
        (Polynomial.rootMultiplicity_pos hne_Xd).mpr hroot_Xd
      have h2 : 1 ≤ Polynomial.rootMultiplicity (2 : ZMod p) (cyclotomic m (ZMod p)) :=
        (Polynomial.rootMultiplicity_pos hne_lhs2).mpr hroot_phi
      have hpa_pos : 1 ≤ p ^ a := Nat.one_le_pow a p hp.pos
      nlinarith
    rw [hrm_pow _ hne_Xr] at hrm_ge
    nlinarith
  -- Since `d = r` and `d < m = p ^ a * r`, we have `1 ≤ a`, hence `p ∣ m`.
  have ha_pos : 1 ≤ a := by
    by_contra ha0; push Not at ha0
    have ha_eq : a = 0 := by omega
    rw [ha_eq, pow_zero, one_mul, ← hdr] at hm_eq
    omega
  have hp_dvd_m : p ∣ m := dvd_trans (dvd_pow_self p (by omega)) hpa_dvd
  -- Every prime factor `q ∣ m` satisfies `q ≤ p` (since `m = p ^ a * d` and `d < p`).
  have hp_max : p = Nat.maxPrimeFac m := by
    apply le_antisymm
    · exact Nat.le_maxPrimeFac_loc (by omega) hp hp_dvd_m
    · have hmax_prime : (Nat.maxPrimeFac m).Prime := by
        have hlt1 : 1 < m := by omega
        have hlist : m.primeFactorsList ≠ [] := (Nat.primeFactorsList_ne_nil m).2 hlt1
        have hmem := List.getLast_mem hlist
        have hpr := Nat.prime_of_mem_primeFactorsList hmem
        simpa [Nat.maxPrimeFac, hlt1.ne', List.getLastI_eq_getLast?_getD,
          List.getLast?_eq_getLast_of_ne_nil hlist] using hpr
      have hmax_dvd : Nat.maxPrimeFac m ∣ m := by
        have hlt1 : 1 < m := by omega
        have hlist : m.primeFactorsList ≠ [] := (Nat.primeFactorsList_ne_nil m).2 hlt1
        have hmem := List.getLast_mem hlist
        have hd := Nat.dvd_of_mem_primeFactorsList hmem
        simpa [Nat.maxPrimeFac, hlt1.ne', List.getLastI_eq_getLast?_getD,
          List.getLast?_eq_getLast_of_ne_nil hlist] using hd
      have hmax_dvd' : Nat.maxPrimeFac m ∣ p ^ a * d := by rwa [hdr, hm_eq]
      rcases hmax_prime.dvd_mul.mp hmax_dvd' with h | h
      · have h' := hmax_prime.dvd_of_dvd_pow h
        have heq := (Nat.prime_dvd_prime_iff_eq hmax_prime hp).mp h'
        omega
      · exact le_of_lt (lt_of_le_of_lt (Nat.le_of_dvd hd_pos h) hd_lt_p)
  refine ⟨hp_max, ?_⟩
  -- Prove `¬ p ^ 2 ∣ phiTwo m` using `s = m / p = p ^ (a - 1) * d`.
  set s := p ^ (a - 1) * d
  have hms : s * p = m := by
    rw [← hm_eq, ← hdr]
    have : p ^ (a - 1) * p = p ^ a := by rw [← pow_succ, Nat.sub_add_cancel ha_pos]
    calc p ^ (a - 1) * d * p = p ^ (a - 1) * p * d := by ring
      _ = p ^ a * d := by rw [this]
  have hs_dvd : s ∣ m := ⟨p, hms.symm⟩
  have hs_lt : s < m := by
    have hs_pos : 0 < s := mul_pos (pow_pos hp.pos _) hd_pos
    have hp2_ge : 2 ≤ p := hp.two_le
    nlinarith
  have hdvd_cyc : (X ^ s - 1) * cyclotomic m ℤ ∣ X ^ m - 1 :=
    Polynomial.X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ
      (Nat.mem_properDivisors.mpr ⟨hs_dvd, hs_lt⟩)
  have hgeom : (X : ℤ[X]) ^ m - 1 = (X ^ s - 1) * ∑ j ∈ Finset.range p, (X ^ s) ^ j := by
    rw [← hms, pow_mul, mul_comm, geom_sum_mul]
  rw [hgeom] at hdvd_cyc
  have hXs_ne : (X : ℤ[X]) ^ s - 1 ≠ 0 := by
    intro h0
    have hdeg := congr_arg Polynomial.natDegree h0
    rw [show (1 : ℤ[X]) = C 1 from rfl, Polynomial.natDegree_X_pow_sub_C,
      Polynomial.natDegree_zero] at hdeg
    have hs_pos : 0 < s := mul_pos (pow_pos hp.pos _) hd_pos
    omega
  have hcyc_dvd_sum : cyclotomic m ℤ ∣ ∑ j ∈ Finset.range p, (X ^ s) ^ j :=
    (mul_dvd_mul_iff_left hXs_ne).mp hdvd_cyc
  rcases hcyc_dvd_sum with ⟨Q, hQ⟩
  have hev := congr_arg (Polynomial.evalRingHom (2 : ℤ)) hQ
  simp only [map_sum, map_pow, map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_X] at hev
  have hphi_dvd_sum : (phiTwo m : ℤ) ∣ ∑ j ∈ Finset.range p, ((2 : ℤ) ^ s) ^ j := by
    rw [phiTwo_coe (by omega)]
    exact ⟨Q.eval 2, hev⟩
  have hp_dvd_2s : (p : ℤ) ∣ (2 : ℤ) ^ s - 1 := by
    have h2s_eq1 : (2 : ZMod p) ^ s = 1 := by
      have hds : d ∣ s := dvd_mul_left d (p ^ (a - 1))
      rcases hds with ⟨t, ht⟩
      rw [ht, pow_mul, pow_orderOf_eq_one, one_pow]
    have h0 : (((2 : ℤ) ^ s - 1 : ℤ) : ZMod p) = 0 := by
      push_cast; rw [h2s_eq1, sub_self]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0
  intro hsq
  have hsqZ : ((p : ℤ) ^ 2) ∣ (phiTwo m : ℤ) := by exact_mod_cast hsq
  exact not_sq_dvd_geom_sum hp hp2 hp_dvd_2s (hsqZ.trans hphi_dvd_sum)

/-- Any divisor `K` of `phiTwo m` (`m ≥ 3`) strictly exceeding `Nat.maxPrimeFac m` has a
primitive prime divisor `p` of `2 ^ m - 1` (i.e. `p ∣ K` and `orderOf (2 : ZMod p) = m`). -/
private lemma exists_primitive_prime_of_dvd_phiTwo {m K : ℕ} (hm : 3 ≤ m)
    (hK_dvd : K ∣ phiTwo m) (hK_gt : Nat.maxPrimeFac m < K) :
    ∃ p : ℕ, p.Prime ∧ p ∣ K ∧ orderOf (2 : ZMod p) = m := by
  by_contra hnone
  push Not at hnone
  have hK_pos : 0 < K := by omega
  have hK_dvd_max : K ∣ Nat.maxPrimeFac m := by
    have hmax_pos : 0 < Nat.maxPrimeFac m := by
      have h1 : 1 < m := by omega
      have hlist : m.primeFactorsList ≠ [] := (Nat.primeFactorsList_ne_nil m).2 h1
      have hpr := Nat.prime_of_mem_primeFactorsList (List.getLast_mem hlist)
      have : Nat.maxPrimeFac m = m.primeFactorsList.getLast hlist := by
        simp [Nat.maxPrimeFac, h1.ne', List.getLastI_eq_getLast?_getD,
          List.getLast?_eq_getLast_of_ne_nil hlist]
      rw [this]; exact hpr.pos
    rw [← Nat.factorization_le_iff_dvd hK_pos.ne' hmax_pos.ne']
    intro p
    by_cases hpK : p ∈ K.primeFactors
    · have hp : p.Prime := Nat.prime_of_mem_primeFactors hpK
      have hp_dvd_K : p ∣ K := Nat.dvd_of_mem_primeFactors hpK
      have hp_dvd_phi : p ∣ phiTwo m := hp_dvd_K.trans hK_dvd
      have h2m : (2 : ZMod p) ^ m = 1 := by
        have hp_pow : p ∣ 2 ^ m - 1 := hp_dvd_phi.trans (phiTwo_dvd_two_pow_sub_one (by omega))
        have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
        have h0 : ((2 ^ m - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hp_pow
        rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_eq_zero] at h0
        exact h0
      have hord_le : orderOf (2 : ZMod p) ≤ m :=
        Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one h2m)
      have hord_ne : orderOf (2 : ZMod p) ≠ m := hnone p hp hp_dvd_K
      have ⟨hp_eq, hnsq⟩ := nonprim_prime_eq_maxPrimeFac hm hp hp_dvd_phi (by omega)
      have hfac_le1 : K.factorization p ≤ 1 := by
        by_contra h2; push Not at h2
        have hp2K : p ^ 2 ∣ K := (hp.pow_dvd_iff_le_factorization hK_pos.ne').mpr h2
        exact hnsq (hp2K.trans hK_dvd)
      rw [← hp_eq, hp.factorization_self]
      exact hfac_le1
    · have : K.factorization p = 0 := by
        rw [Nat.factorization_eq_zero_iff]
        by_cases hpr : p.Prime
        · right; left; intro hdiv
          exact hpK (Nat.mem_primeFactors.mpr ⟨hpr, hdiv, hK_pos.ne'⟩)
        · left; exact hpr
      omega
  have hle : K ≤ Nat.maxPrimeFac m := by
    have hmax_pos : 0 < Nat.maxPrimeFac m := by
      have h1 : 1 < m := by omega
      have hlist : m.primeFactorsList ≠ [] := (Nat.primeFactorsList_ne_nil m).2 h1
      have hpr := Nat.prime_of_mem_primeFactorsList (List.getLast_mem hlist)
      have : Nat.maxPrimeFac m = m.primeFactorsList.getLast hlist := by
        simp [Nat.maxPrimeFac, h1.ne', List.getLastI_eq_getLast?_getD,
          List.getLast?_eq_getLast_of_ne_nil hlist]
      rw [this]; exact hpr.pos
    exact Nat.le_of_dvd hmax_pos hK_dvd_max
  omega

/-- Standard logarithmic bound: for `0 ≤ t < 1` and `1 - t ≤ u ≤ 1 + t`,
`|log u| ≤ t / (1 - t)`. -/
private lemma abs_log_le_div_one_sub {t u : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hlo : 1 - t ≤ u) (hhi : u ≤ 1 + t) : |Real.log u| ≤ t / (1 - t) := by
  have h1mt : 0 < 1 - t := by linarith
  have hu : 0 < u := by linarith
  rw [abs_le]
  constructor
  · have h1 : Real.log (1 - t) ≤ Real.log u := Real.log_le_log h1mt hlo
    have h2 : Real.log ((1 - t)⁻¹) ≤ (1 - t)⁻¹ - 1 := Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_inv] at h2
    have h3 : (1 - t)⁻¹ - 1 = t / (1 - t) := by field_simp; ring
    linarith
  · have h1 : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu
    have h2 : t ≤ t / (1 - t) := by
      rw [le_div_iff₀ h1mt]
      nlinarith
    linarith

/-- Unified Möbius-inversion lower bound for `log ‖(cyclotomic m ℤ).eval z‖` at any `z : ℂ`
with `1 < ‖z‖`. -/
private lemma log_norm_cyclotomic_eq_moebius {m : ℕ} (hm : 1 ≤ m) (z : ℂ) (hz : 1 < ‖z‖) :
    Real.log ‖Polynomial.aeval z (cyclotomic m ℤ)‖ =
      (Nat.totient m : ℝ) * Real.log ‖z‖ +
      ∑ d ∈ m.divisors, (μ (m / d) : ℝ) * Real.log ‖1 - z⁻¹ ^ d‖ := by
  have hz_ne : z ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hz; linarith
  have hzd_ne : ∀ k : ℕ, 1 ≤ k → z ^ k - 1 ≠ 0 := by
    intro k hk h0
    have heq : z ^ k = 1 := sub_eq_zero.mp h0
    have hnorm : ‖z‖ ^ k = 1 := by rw [← norm_pow, heq, norm_one]
    have hgt : 1 < ‖z‖ ^ k := one_lt_pow₀ hz (by omega)
    linarith
  have hcyc_ne : ∀ k : ℕ, 1 ≤ k → Polynomial.aeval z (cyclotomic k ℤ) ≠ 0 := by
    intro k hk h0
    rcases Polynomial.cyclotomic.dvd_X_pow_sub_one k ℤ with ⟨Q, hQ⟩
    have hev := congr_arg (Polynomial.aeval z) hQ
    simp only [map_sub, map_pow, aeval_X, map_one, map_mul, h0, zero_mul] at hev
    exact hzd_ne k hk hev
  -- For every `k ≥ 1`, `∑ d ∈ k.divisors, log ‖Φ_d(z)‖ = log ‖z^k - 1‖`.
  have hsum_log : ∀ k : ℕ, 1 ≤ k →
      ∑ d ∈ k.divisors, Real.log ‖Polynomial.aeval z (cyclotomic d ℤ)‖ =
        Real.log ‖z ^ k - 1‖ := by
    intro k hk
    have hprod := congr_arg (Polynomial.aeval z) (Polynomial.prod_cyclotomic_eq_X_pow_sub_one hk ℤ)
    simp only [map_prod, map_sub, map_pow, aeval_X, map_one] at hprod
    rw [← hprod, norm_prod, Real.log_prod]
    intro d hd
    exact norm_ne_zero_iff.mpr (hcyc_ne d (Nat.pos_of_mem_divisors hd))
  -- Apply Möbius inversion in additive group `ℝ` (via `sum_eq_iff_sum_mul_moebius_eq` or direct).
  have hmob : Real.log ‖Polynomial.aeval z (cyclotomic m ℤ)‖ =
      ∑ d ∈ m.divisors, (μ (m / d) : ℝ) * Real.log ‖z ^ d - 1‖ := by
    -- Direct proof: expand `log ‖z^d - 1‖ = ∑ e ∣ d, log ‖Φ_e(z)‖` and swap sums!
    have hexp : ∑ d ∈ m.divisors, (μ (m / d) : ℝ) * Real.log ‖z ^ d - 1‖ =
        ∑ d ∈ m.divisors, ∑ e ∈ d.divisors,
          (μ (m / d) : ℝ) * Real.log ‖Polynomial.aeval z (cyclotomic e ℤ)‖ := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [← hsum_log d (Nat.pos_of_mem_divisors hd), Finset.mul_sum]
    rw [hexp]
    -- Reindex by `e ∈ m.divisors` and `q = d / e ∈ (m / e).divisors`.
    have hswap : ∑ d ∈ m.divisors, ∑ e ∈ d.divisors,
        (μ (m / d) : ℝ) * Real.log ‖Polynomial.aeval z (cyclotomic e ℤ)‖ =
        ∑ e ∈ m.divisors, (∑ q ∈ (m / e).divisors, (μ q : ℝ)) *
          Real.log ‖Polynomial.aeval z (cyclotomic e ℤ)‖ := by
      -- Map `(d, e)` to `(e, m / d)`! Notice `e ∣ d ∣ m ↔ e ∣ m ∧ (m / d) ∣ (m / e)`.
      rw [Finset.sum_sigma']
      conv_rhs =>
        arg 2; ext x; rw [Finset.sum_mul]
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ => ⟨p.2, m / p.1⟩) ?_ ?_ ?_ ?_
      · intro ⟨d, e⟩ hp
        simp only [Finset.mem_sigma, Nat.mem_divisors] at hp ⊢
        obtain ⟨⟨hdm, hm0⟩, ⟨hed, hd0⟩⟩ := hp
        have hem : e ∣ m := hed.trans hdm
        have he0 : e ≠ 0 := by intro h; rw [h] at hed; exact hd0 (zero_dvd_iff.mp hed)
        refine ⟨⟨hem, hm0⟩, ?_, Nat.div_ne_zero_iff.mpr ⟨he0, Nat.le_of_dvd (by omega) hem⟩⟩
        rcases hdm with ⟨q, hq⟩
        rcases hed with ⟨t, ht⟩
        have hmd : m / d = q := by rw [hq, Nat.mul_div_cancel_left _ (by omega)]
        have hme : m / e = t * q := by
          rw [hq, ht, mul_assoc, Nat.mul_div_cancel_left _ (by omega)]
        rw [hmd, hme]
        exact dvd_mul_left q t
      · intro ⟨d₁, e₁⟩ h₁ ⟨d₂, e₂⟩ h₂ heq
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
        obtain ⟨rfl, hq⟩ := heq
        simp only [Finset.mem_sigma, Nat.mem_divisors] at h₁ h₂
        have hd1 : d₁ * (m / d₁) = m := Nat.mul_div_cancel' h₁.1.1
        have hd2 : d₂ * (m / d₂) = m := Nat.mul_div_cancel' h₂.1.1
        have hq0 : m / d₁ ≠ 0 := Nat.div_ne_zero_iff.mpr
          ⟨h₁.2.2, Nat.le_of_dvd (by omega) h₁.1.1⟩
        have : d₁ = d₂ := mul_right_cancel₀ hq0 (by rw [hd1, hq, hd2])
        subst this; rfl
      · intro ⟨e, q⟩ hp
        simp only [Finset.mem_sigma, Nat.mem_divisors] at hp
        obtain ⟨⟨hem, hm0⟩, ⟨hqme, hme0⟩⟩ := hp
        have hq0 : q ≠ 0 := by
          intro h0; rw [h0] at hqme; exact hme0 (zero_dvd_iff.mp hqme)
        have hqm : q ∣ m := hqme.trans (Nat.div_dvd_of_dvd hem)
        refine ⟨⟨m / q, e⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Nat.mem_divisors]
          refine ⟨⟨Nat.div_dvd_of_dvd hqm, hm0⟩, ?_,
            Nat.div_ne_zero_iff.mpr ⟨hq0, Nat.le_of_dvd (by omega) hqm⟩⟩
          rcases hqme with ⟨t, ht⟩
          have hmq : m / q = e * t := by
            have h1 : m = e * (m / e) := (Nat.mul_div_cancel' hem).symm
            rw [ht] at h1
            have h2 : m = (e * t) * q := by linarith
            rw [h2, Nat.mul_div_cancel _ (by omega)]
          rw [hmq]; exact dvd_mul_right e t
        · simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]
          exact Nat.div_div_self hqm hm0
      · intro ⟨d, e⟩ _; rfl
    rw [hswap]
    -- `∑ q ∈ (m / e).divisors, μ q` is `1` iff `m / e = 1` (i.e. `e = m`), else `0`.
    rw [Finset.sum_eq_single m]
    · simp [Nat.div_self (by omega : 0 < m)]
    · intro e he hem
      have he_dvd := (Nat.mem_divisors.mp he).1
      have hne1 : m / e ≠ 1 := by
        intro h1
        have := Nat.mul_div_cancel' he_dvd
        rw [h1, mul_one] at this
        exact hem this
      have hzero : ∑ q ∈ (m / e).divisors, (μ q : ℤ) = 0 := sum_divisors_moebius hne1
      have hzeroR : ∑ q ∈ (m / e).divisors, (μ q : ℝ) = 0 := by exact_mod_cast hzero
      rw [hzeroR, zero_mul]
    · intro hm_not
      exact absurd (Nat.mem_divisors.mpr ⟨dvd_refl m, by omega⟩) hm_not
  rw [hmob]
  -- Split `log ‖z ^ d - 1‖ = d * log ‖z‖ + log ‖1 - z⁻¹ ^ d‖`.
  have hsplit : ∀ d ∈ m.divisors,
      Real.log ‖z ^ d - 1‖ = (d : ℝ) * Real.log ‖z‖ + Real.log ‖1 - z⁻¹ ^ d‖ := by
    intro d hd
    have hfac : z ^ d - 1 = z ^ d * (1 - z⁻¹ ^ d) := by
      rw [mul_sub, mul_one, ← mul_pow, mul_inv_cancel₀ hz_ne, one_pow]
    have h1_ne : (1 : ℂ) - z⁻¹ ^ d ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hfac
      exact hzd_ne d (Nat.pos_of_mem_divisors hd) hfac
    rw [hfac, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr (pow_ne_zero d hz_ne))
      (norm_ne_zero_iff.mpr h1_ne), norm_pow, Real.log_pow]
  have hsum_split : ∑ d ∈ m.divisors, (μ (m / d) : ℝ) * Real.log ‖z ^ d - 1‖ =
      (∑ d ∈ m.divisors, (μ (m / d) : ℝ) * (d : ℝ)) * Real.log ‖z‖ +
      ∑ d ∈ m.divisors, (μ (m / d) : ℝ) * Real.log ‖1 - z⁻¹ ^ d‖ := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d hd
    rw [hsplit d hd]; ring
  rw [hsum_split]
  congr 1
  congr 1
  -- `∑ d ∈ m.divisors, μ (m / d) * d = φ(m)`.
  have htotZ : (Nat.totient m : ℤ) = ∑ d ∈ m.divisors, μ (m / d) * (d : ℤ) := by
    have h1 := ArithmeticFunction.moebius_mul_coe_zeta
    -- Direct proof via `Nat.sum_totient`: `∑ d ∣ k, φ(d) = k` + Möbius inversion!
    have hmob_id : ∑ d ∈ m.divisors, μ (m / d) * (d : ℤ) =
        ∑ d ∈ m.divisors, ∑ e ∈ d.divisors, μ (m / d) * (Nat.totient e : ℤ) := by
      apply Finset.sum_congr rfl
      intro d _
      rw [← Finset.mul_sum]
      congr 1
      exact_mod_cast (Nat.sum_totient d).symm
    rw [hmob_id]
    have hswap : ∑ d ∈ m.divisors, ∑ e ∈ d.divisors, μ (m / d) * (Nat.totient e : ℤ) =
        ∑ e ∈ m.divisors, (∑ q ∈ (m / e).divisors, μ q) * (Nat.totient e : ℤ) := by
      rw [Finset.sum_sigma']
      conv_rhs =>
        arg 2; ext x; rw [Finset.sum_mul]
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ => ⟨p.2, m / p.1⟩) ?_ ?_ ?_ ?_
      · intro ⟨d, e⟩ hp
        simp only [Finset.mem_sigma, Nat.mem_divisors] at hp ⊢
        obtain ⟨⟨hdm, hm0⟩, ⟨hed, hd0⟩⟩ := hp
        have hem : e ∣ m := hed.trans hdm
        have he0 : e ≠ 0 := by intro h; rw [h] at hed; exact hd0 (zero_dvd_iff.mp hed)
        refine ⟨⟨hem, hm0⟩, ?_, Nat.div_ne_zero_iff.mpr ⟨he0, Nat.le_of_dvd (by omega) hem⟩⟩
        rcases hdm with ⟨q, hq⟩; rcases hed with ⟨t, ht⟩
        have hmd : m / d = q := by rw [hq, Nat.mul_div_cancel_left _ (by omega)]
        have hme : m / e = t * q := by
          rw [hq, ht, mul_assoc, Nat.mul_div_cancel_left _ (by omega)]
        rw [hmd, hme]; exact dvd_mul_left q t
      · intro ⟨d₁, e₁⟩ h₁ ⟨d₂, e₂⟩ h₂ heq
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
        obtain ⟨rfl, hq⟩ := heq
        simp only [Finset.mem_sigma, Nat.mem_divisors] at h₁ h₂
        have hd1 : d₁ * (m / d₁) = m := Nat.mul_div_cancel' h₁.1.1
        have hd2 : d₂ * (m / d₂) = m := Nat.mul_div_cancel' h₂.1.1
        have hq0 : m / d₁ ≠ 0 := Nat.div_ne_zero_iff.mpr
          ⟨h₁.2.2, Nat.le_of_dvd (by omega) h₁.1.1⟩
        have : d₁ = d₂ := mul_right_cancel₀ hq0 (by rw [hd1, hq, hd2])
        subst this; rfl
      · intro ⟨e, q⟩ hp
        simp only [Finset.mem_sigma, Nat.mem_divisors] at hp
        obtain ⟨⟨hem, hm0⟩, ⟨hqme, hme0⟩⟩ := hp
        have hq0 : q ≠ 0 := by intro h0; rw [h0] at hqme; exact hme0 (zero_dvd_iff.mp hqme)
        have hqm : q ∣ m := hqme.trans (Nat.div_dvd_of_dvd hem)
        refine ⟨⟨m / q, e⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Nat.mem_divisors]
          refine ⟨⟨Nat.div_dvd_of_dvd hqm, hm0⟩, ?_,
            Nat.div_ne_zero_iff.mpr ⟨hq0, Nat.le_of_dvd (by omega) hqm⟩⟩
          rcases hqme with ⟨t, ht⟩
          have hmq : m / q = e * t := by
            have h1 : m = e * (m / e) := (Nat.mul_div_cancel' hem).symm
            rw [ht] at h1
            have h2 : m = (e * t) * q := by linarith
            rw [h2, Nat.mul_div_cancel _ (by omega)]
          rw [hmq]; exact dvd_mul_right e t
        · simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]
          exact Nat.div_div_self hqm hm0
      · intro ⟨d, e⟩ _; rfl
    rw [hswap, Finset.sum_eq_single m]
    · simp [Nat.div_self (by omega : 0 < m)]
    · intro e he hem
      have he_dvd := (Nat.mem_divisors.mp he).1
      have hne1 : m / e ≠ 1 := by
        intro h1; have := Nat.mul_div_cancel' he_dvd; rw [h1, mul_one] at this; exact hem this
      have hzero : ∑ q ∈ (m / e).divisors, μ q = 0 := sum_divisors_moebius hne1
      rw [hzero, zero_mul]
    · intro hm_not
      exact absurd (Nat.mem_divisors.mpr ⟨dvd_refl m, by omega⟩) hm_not
  have htotR : ((Nat.totient m : ℕ) : ℝ) = ∑ d ∈ m.divisors, (μ (m / d) : ℝ) * (d : ℝ) := by
    have h := congr_arg (Int.cast (R := ℝ)) htotZ
    push_cast at h
    exact h
  exact htotR.symm

/-- Universal lower bound `2 ^ φ(m) ≤ 4 * phiTwo m` for all `m ≥ 1`. -/
private lemma two_pow_totient_le_four_mul_phiTwo {m : ℕ} (hm : 1 ≤ m) :
    2 ^ Nat.totient m ≤ 4 * phiTwo m := by
  have hlog := log_norm_cyclotomic_eq_moebius hm (2 : ℂ) (by norm_num)
  have hnorm2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  have hnorm_phi : ‖Polynomial.aeval (2 : ℂ) (cyclotomic m ℤ)‖ = (phiTwo m : ℝ) := by
    have heq : Polynomial.aeval (2 : ℂ) (cyclotomic m ℤ) =
        (((cyclotomic m ℤ).eval (2 : ℤ) : ℤ) : ℂ) := by
      simp [Polynomial.aeval_def, Polynomial.eval_eq_sum_range]
    rw [heq, ← phiTwo_coe hm]
    simp
  rw [hnorm2, hnorm_phi] at hlog
  -- Bound the error sum `|∑ d ∈ m.divisors, μ (m / d) * log ‖1 - 2⁻¹ ^ d‖| ≤ log 2 + 2 / 3 < 2 * log 2`.
  have herr : |∑ d ∈ m.divisors, (μ (m / d) : ℝ) * Real.log ‖(1 : ℂ) - (2 : ℂ)⁻¹ ^ d‖| ≤
      Real.log 2 + 2 / 3 := by
    have hterm : ∀ d ∈ m.divisors,
        |(μ (m / d) : ℝ) * Real.log ‖(1 : ℂ) - (2 : ℂ)⁻¹ ^ d‖| ≤
          if d = 1 then Real.log 2 else (4 / 3 : ℝ) * ((1 / 2 : ℝ) ^ d) := by
      intro d hd
      have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors hd
      have hmu : |(μ (m / d) : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (m / d)
      have hlog_bd : |Real.log ‖(1 : ℂ) - (2 : ℂ)⁻¹ ^ d‖| ≤
          if d = 1 then Real.log 2 else (4 / 3 : ℝ) * ((1 / 2 : ℝ) ^ d) := by
        split_ifs with hd1
        · subst hd1
          have hval : ‖(1 : ℂ) - (2 : ℂ)⁻¹ ^ 1‖ = (2 : ℝ)⁻¹ := by
            have : (1 : ℂ) - (2 : ℂ)⁻¹ ^ 1 = ((1 / 2 : ℝ) : ℂ) := by norm_num
            rw [this, Complex.norm_real]
            norm_num
          rw [hval, Real.log_inv, abs_neg, abs_of_pos (Real.log_pos (by norm_num))]
        · have hd2 : 2 ≤ d := by omega
          have ht : (1 / 2 : ℝ) ^ d ≤ 1 / 4 := by
            calc (1 / 2 : ℝ) ^ d ≤ (1 / 2 : ℝ) ^ 2 :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) hd2
              _ = 1 / 4 := by norm_num
          have hnorm_inv : ‖(2 : ℂ)⁻¹ ^ d‖ = (1 / 2 : ℝ) ^ d := by
            rw [norm_pow, norm_inv]; norm_num
          have hlo : 1 - (1 / 2 : ℝ) ^ d ≤ ‖(1 : ℂ) - (2 : ℂ)⁻¹ ^ d‖ := by
            have := norm_sub_norm_le (1 : ℂ) ((2 : ℂ)⁻¹ ^ d)
            rw [norm_one, hnorm_inv] at this
            linarith
          have hhi : ‖(1 : ℂ) - (2 : ℂ)⁻¹ ^ d‖ ≤ 1 + (1 / 2 : ℝ) ^ d := by
            have := norm_sub_le (1 : ℂ) ((2 : ℂ)⁻¹ ^ d)
            rw [norm_one, hnorm_inv] at this
            linarith
          have h1 := abs_log_le_div_one_sub (by positivity) (by linarith) hlo hhi
          have h2 : (1 / 2 : ℝ) ^ d / (1 - (1 / 2 : ℝ) ^ d) ≤ (4 / 3 : ℝ) * (1 / 2 : ℝ) ^ d := by
            rw [div_le_iff₀ (by linarith)]
            nlinarith
          exact le_trans h1 h2
      calc |(μ (m / d) : ℝ) * Real.log ‖(1 : ℂ) - (2 : ℂ)⁻¹ ^ d‖|
          = |(μ (m / d) : ℝ)| * |Real.log ‖(1 : ℂ) - (2 : ℂ)⁻¹ ^ d‖| := abs_mul _ _
        _ ≤ 1 * |Real.log ‖(1 : ℂ) - (2 : ℂ)⁻¹ ^ d‖| :=
            mul_le_mul_of_nonneg_right hmu (abs_nonneg _)
        _ = |Real.log ‖(1 : ℂ) - (2 : ℂ)⁻¹ ^ d‖| := one_mul _
        _ ≤ _ := hlog_bd
    have hsum1 : |∑ d ∈ m.divisors, (μ (m / d) : ℝ) * Real.log ‖(1 : ℂ) - (2 : ℂ)⁻¹ ^ d‖| ≤
        ∑ d ∈ m.divisors, (if d = 1 then Real.log 2 else (4 / 3 : ℝ) * ((1 / 2 : ℝ) ^ d)) :=
      le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum hterm)
    have hsub : m.divisors ⊆ insert 1 (Finset.Ico 2 (m + 1)) := by
      intro d hd
      have hd1 := Nat.pos_of_mem_divisors hd
      have hdm := Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp hd).1
      simp only [Finset.mem_insert, Finset.mem_Ico]
      omega
    have hnonneg : ∀ d : ℕ, 0 ≤ (if d = 1 then Real.log 2 else (4 / 3 : ℝ) * ((1 / 2 : ℝ) ^ d)) := by
      intro d; split_ifs
      · exact (Real.log_pos (by norm_num)).le
      · positivity
    have hsum2 : ∑ d ∈ m.divisors, (if d = 1 then Real.log 2 else (4 / 3 : ℝ) * ((1 / 2 : ℝ) ^ d)) ≤
        Real.log 2 + ∑ d ∈ Finset.Ico 2 (m + 1), (4 / 3 : ℝ) * ((1 / 2 : ℝ) ^ d) := by
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => hnonneg d)
      rw [Finset.sum_insert (by simp)] at h1
      simp only [↓reduceIte] at h1
      have h2 : ∑ d ∈ Finset.Ico 2 (m + 1), (if d = 1 then Real.log 2 else (4 / 3 : ℝ) * ((1 / 2 : ℝ) ^ d)) =
          ∑ d ∈ Finset.Ico 2 (m + 1), (4 / 3 : ℝ) * ((1 / 2 : ℝ) ^ d) := by
        apply Finset.sum_congr rfl
        intro d hd
        have hd2 : d ≠ 1 := by have := (Finset.mem_Ico.mp hd).1; omega
        simp [hd2]
      linarith
    have hgeom : ∑ d ∈ Finset.Ico 2 (m + 1), (1 / 2 : ℝ) ^ d ≤ 1 / 2 := by
      have hle : ∑ d ∈ Finset.Ico 2 (m + 1), (1 / 2 : ℝ) ^ d ≤
          ∑ j ∈ Finset.range (m + 1), (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ j := by
        have hshift : ∑ d ∈ Finset.Ico 2 (m + 1), (1 / 2 : ℝ) ^ d =
            ∑ j ∈ Finset.range (m - 1), (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ j := by
          rw [Finset.sum_Ico_eq_sum_range]
          have : m + 1 - 2 = m - 1 := by omega
          rw [this]
          apply Finset.sum_congr rfl
          intro j _
          rw [pow_add]; ring
        rw [hshift]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
          (fun _ _ _ => by positivity)
      have hgeo_sum : ∑ j ∈ Finset.range (m + 1), (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ j ≤ 1 / 2 := by
        rw [← Finset.mul_sum, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
        have hpos : 0 ≤ (1 / 2 : ℝ) ^ (m + 1) := by positivity
        have hcalc : (1 / 4 : ℝ) * (((1 / 2 : ℝ) ^ (m + 1) - 1) / (1 / 2 - 1)) =
            (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ (m + 1)) := by ring
        rw [hcalc]
        linarith
      exact le_trans hle hgeo_sum
    have hsum3 : ∑ d ∈ Finset.Ico 2 (m + 1), (4 / 3 : ℝ) * ((1 / 2 : ℝ) ^ d) ≤ 2 / 3 := by
      rw [← Finset.mul_sum]
      linarith
    linarith
  have hlog2_gt : (2 / 3 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hlog_ge : ((Nat.totient m : ℝ) - 2) * Real.log 2 ≤ Real.log (phiTwo m : ℝ) := by
    have := neg_le_of_abs_le herr
    linarith
  have hphi_pos : (0 : ℝ) < (phiTwo m : ℝ) := by
    have h1 : 0 < (cyclotomic m ℤ).eval 2 := eval_cyclotomic_two_pos hm
    have h2 : (phiTwo m : ℤ) = (cyclotomic m ℤ).eval 2 := phiTwo_coe hm
    exact_mod_cast (by omega : 0 < phiTwo m)
  have hexp := Real.exp_le_exp.mpr (show (Nat.totient m : ℝ) * Real.log 2 ≤
      Real.log (4 * (phiTwo m : ℝ)) by
    rw [Real.log_mul (by norm_num) hphi_pos.ne', show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast; linarith)
  rw [Real.exp_log (by positivity)] at hexp
  have h2pow : Real.exp ((Nat.totient m : ℝ) * Real.log 2) = (2 : ℝ) ^ Nat.totient m := by
    rw [show (Nat.totient m : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ Nat.totient m) by
      rw [Real.log_pow], Real.exp_log (by positivity)]
  rw [h2pow] at hexp
  exact_mod_cast hexp

/-- Aurifeuillian Gaussian-norm decomposition for odd `k ≥ 1`:
Let `z = 1 + i ∈ ℂ`. Then `N_+(k) = normSq (aeval z (Φ_k))` and
`N_-(k) = normSq (aeval (-z) (Φ_k))` are coprime positive natural numbers whose product is
`phiTwo (4 * k)`. -/
private lemma aeval_int_gaussian (P : ℤ[X]) (z : ℂ) (hre : ∃ a : ℤ, z.re = a)
    (him : ∃ b : ℤ, z.im = b) :
    (∃ a : ℤ, (Polynomial.aeval z P).re = a) ∧ (∃ b : ℤ, (Polynomial.aeval z P).im = b) := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    obtain ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩ := ihp
    obtain ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩ := ihq
    simp only [map_add, Complex.add_re, Complex.add_im]
    exact ⟨⟨a₁ + a₂, by push_cast; linarith⟩, ⟨b₁ + b₂, by push_cast; linarith⟩⟩
  | monomial n c =>
    have hpow : ∀ k : ℕ, (∃ a : ℤ, (z ^ k).re = a) ∧ (∃ b : ℤ, (z ^ k).im = b) := by
      intro k
      induction k with
      | zero => exact ⟨⟨1, by simp⟩, ⟨0, by simp⟩⟩
      | succ k ihk =>
        obtain ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩ := ihk
        obtain ⟨a₂, ha₂⟩ := hre
        obtain ⟨b₂, hb₂⟩ := him
        rw [pow_succ]
        exact ⟨⟨a₁ * a₂ - b₁ * b₂, by simp [Complex.mul_re, ha₁, hb₁, ha₂, hb₂]⟩,
               ⟨a₁ * b₂ + b₁ * a₂, by simp [Complex.mul_im, ha₁, hb₁, ha₂, hb₂]⟩⟩
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hpow n
    simp only [Polynomial.aeval_monomial, eq_intCast, Complex.mul_re, Complex.mul_im,
      Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero, add_zero]
    exact ⟨⟨c * a, by rw [ha]; push_cast; ring⟩, ⟨c * b, by rw [hb]; push_cast; ring⟩⟩

private noncomputable def auriFactor (s : ℤ) (k : ℕ) : ℕ :=
  ⌊Complex.normSq (Polynomial.aeval ((s : ℂ) * (1 + Complex.I)) (cyclotomic k ℤ))⌋₊

private lemma auriFactor_coe (s : ℤ) (k : ℕ) :
    (auriFactor s k : ℝ) =
      Complex.normSq (Polynomial.aeval ((s : ℂ) * (1 + Complex.I)) (cyclotomic k ℤ)) := by
  have hz_re : ∃ a : ℤ, ((s : ℂ) * (1 + Complex.I)).re = a :=
    ⟨s, by simp [Complex.mul_re]⟩
  have hz_im : ∃ b : ℤ, ((s : ℂ) * (1 + Complex.I)).im = b :=
    ⟨s, by simp [Complex.mul_im]⟩
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := aeval_int_gaussian (cyclotomic k ℤ) _ hz_re hz_im
  have hns : Complex.normSq (Polynomial.aeval ((s : ℂ) * (1 + Complex.I)) (cyclotomic k ℤ)) =
      ((a.natAbs ^ 2 + b.natAbs ^ 2 : ℕ) : ℝ) := by
    rw [Complex.normSq_apply, ha, hb]
    have ha2 : (a : ℝ) * (a : ℝ) = (a.natAbs : ℝ) ^ 2 := by
      cases a with
      | ofNat n => simp [sq]
      | negSucc n => simp [Int.negSucc_eq, sq]
    have hb2 : (b : ℝ) * (b : ℝ) = (b.natAbs : ℝ) ^ 2 := by
      cases b with
      | ofNat n => simp [sq]
      | negSucc n => simp [Int.negSucc_eq, sq]
    rw [ha2, hb2]
    push_cast; ring
  unfold auriFactor
  rw [hns, Nat.floor_natCast]

private lemma gaussian_pow_odd {k : ℕ} (hk : Odd k) :
    ∃ a b : ℤ, ((1 + Complex.I : ℂ) ^ k).re = a ∧ ((1 + Complex.I : ℂ) ^ k).im = b ∧
      a ^ 2 = (2 : ℤ) ^ (k - 1) ∧ b ^ 2 = (2 : ℤ) ^ (k - 1) := by
  rcases hk with ⟨j, rfl⟩
  have hsq : (1 + Complex.I : ℂ) ^ 2 = 2 * Complex.I := by
    rw [sq]; ring_nf; simp [Complex.I_sq]
  have hpow : (1 + Complex.I : ℂ) ^ (2 * j + 1) =
      ((2 : ℂ) ^ j) * Complex.I ^ j * (1 + Complex.I) := by
    rw [pow_succ, pow_mul, hsq, mul_pow]
  -- Evaluate `I ^ j` mod 4.
  have hI : ∀ n : ℕ, Complex.I ^ n = 1 ∨ Complex.I ^ n = Complex.I ∨
      Complex.I ^ n = -1 ∨ Complex.I ^ n = -Complex.I := by
    intro n
    induction n with
    | zero => left; simp
    | succ n ih =>
      rcases ih with h | h | h | h
      · right; left; rw [pow_succ, h, one_mul]
      · right; right; left; rw [pow_succ, h, Complex.I_mul_I]
      · right; right; right; rw [pow_succ, h]; ring
      · left; rw [pow_succ, h]; ring_nf; simp [Complex.I_sq]
  have h2j : 2 * j + 1 - 1 = 2 * j := by omega
  have h2re : ((2 : ℂ) ^ j).re = (2 : ℝ) ^ j := by norm_cast
  have h2im : ((2 : ℂ) ^ j).im = 0 := by norm_cast
  have hpow2 : ((2 : ℤ) ^ j) ^ 2 = (2 : ℤ) ^ (2 * j) := by rw [← pow_mul, mul_comm j 2]
  rw [h2j, hpow]
  rcases hI j with h | h | h | h <;> rw [h]
  · refine ⟨(2 : ℤ) ^ j, (2 : ℤ) ^ j, ?_, ?_, hpow2, hpow2⟩ <;>
      simp [Complex.mul_re, Complex.mul_im, h2re, h2im]
  · refine ⟨-(2 : ℤ) ^ j, (2 : ℤ) ^ j, ?_, ?_, by rw [neg_sq]; exact hpow2, hpow2⟩ <;>
      simp [Complex.mul_re, Complex.mul_im, h2re, h2im]
  · refine ⟨-(2 : ℤ) ^ j, -(2 : ℤ) ^ j, ?_, ?_, by rw [neg_sq]; exact hpow2, by rw [neg_sq]; exact hpow2⟩ <;>
      simp [Complex.mul_re, Complex.mul_im, h2re, h2im]
  · refine ⟨(2 : ℤ) ^ j, -(2 : ℤ) ^ j, ?_, ?_, hpow2, by rw [neg_sq]; exact hpow2⟩ <;>
      simp [Complex.mul_re, Complex.mul_im, h2re, h2im]

private lemma auriFactor_mul_eq_phiTwo {k : ℕ} (hk : Odd k) :
    auriFactor 1 k * auriFactor (-1) k = phiTwo (4 * k) ∧
      Nat.Coprime (auriFactor 1 k) (auriFactor (-1) k) := by
  have hk_pos : 1 ≤ k := by rcases hk with ⟨j, rfl⟩; omega
  -- First show `∏ d ∈ k.divisors, (auriFactor 1 d * auriFactor (-1) d) = 2 ^ (2 * k) + 1`
  -- and `∏ d ∈ k.divisors, phiTwo (4 * d) = 2 ^ (2 * k) + 1`, for all odd `k`.
  have hprod_auri : ∀ m : ℕ, Odd m →
      ∏ d ∈ m.divisors, (auriFactor 1 d * auriFactor (-1) d) = 2 ^ (2 * m) + 1 := by
    intro m hm
    have hm_pos : 1 ≤ m := by rcases hm with ⟨j, rfl⟩; omega
    have hR : ((∏ d ∈ m.divisors, (auriFactor 1 d * auriFactor (-1) d) : ℕ) : ℝ) =
        ((2 ^ (2 * m) + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_prod]
      have hmul : ∀ d : ℕ, ((auriFactor 1 d * auriFactor (-1) d : ℕ) : ℝ) =
          Complex.normSq (Polynomial.aeval (1 + Complex.I : ℂ) (cyclotomic d ℤ)) *
          Complex.normSq (Polynomial.aeval (-(1 + Complex.I) : ℂ) (cyclotomic d ℤ)) := by
        intro d
        rw [Nat.cast_mul, auriFactor_coe 1 d, auriFactor_coe (-1) d]
        simp
      simp_rw [hmul]
      rw [Finset.prod_mul_distrib, ← map_prod Complex.normSq, ← map_prod Complex.normSq]
      have hp1 := congr_arg (Polynomial.aeval (1 + Complex.I : ℂ))
        (Polynomial.prod_cyclotomic_eq_X_pow_sub_one hm_pos ℤ)
      have hp2 := congr_arg (Polynomial.aeval (-(1 + Complex.I) : ℂ))
        (Polynomial.prod_cyclotomic_eq_X_pow_sub_one hm_pos ℤ)
      simp only [map_prod, map_sub, map_pow, aeval_X, map_one] at hp1 hp2
      rw [hp1, hp2, ← map_mul]
      have hneg : (-(1 + Complex.I : ℂ)) ^ m = -((1 + Complex.I : ℂ) ^ m) := hm.neg_pow _
      rw [hneg]
      have hdiff : ((1 + Complex.I : ℂ) ^ m - 1) * (-((1 + Complex.I : ℂ) ^ m) - 1) =
          -((1 + Complex.I : ℂ) ^ (2 * m) - 1) := by
        rw [mul_comm 2 m, pow_mul]; ring
      rw [hdiff, Complex.normSq_neg]
      have h2m : (1 + Complex.I : ℂ) ^ (2 * m) = ((2 : ℂ) ^ m) * Complex.I ^ m := by
        have hsq : (1 + Complex.I : ℂ) ^ 2 = 2 * Complex.I := by
          rw [sq]; ring_nf; simp [Complex.I_sq]
        rw [pow_mul, hsq, mul_pow]
      rw [h2m]
      rcases hm with ⟨j, rfl⟩
      have hI2 : Complex.I ^ (2 * j + 1) = ((-1 : ℝ) ^ j : ℂ) * Complex.I := by
        rw [pow_succ, pow_mul, Complex.I_sq]; push_cast; ring
      rw [hI2]
      have h2re : ((2 : ℂ) ^ (2 * j + 1)).re = (2 : ℝ) ^ (2 * j + 1) := by norm_cast
      have h2im : ((2 : ℂ) ^ (2 * j + 1)).im = 0 := by norm_cast
      have hm1re : ((-1 : ℂ) ^ j).re = (-1 : ℝ) ^ j := by norm_cast
      have hm1im : ((-1 : ℂ) ^ j).im = 0 := by norm_cast
      have hre : (((2 : ℂ) ^ (2 * j + 1) * (((-1 : ℝ) ^ j : ℂ) * Complex.I) - 1)).re = -1 := by
        simp [Complex.mul_re, Complex.mul_im, h2re, h2im, hm1im]
      have him : (((2 : ℂ) ^ (2 * j + 1) * (((-1 : ℝ) ^ j : ℂ) * Complex.I) - 1)).im =
          (2 : ℝ) ^ (2 * j + 1) * (-1 : ℝ) ^ j := by
        simp [Complex.mul_re, Complex.mul_im, h2re, h2im, hm1re]
      rw [Complex.normSq_apply, hre, him]
      have hsq1 : ((-1 : ℝ) ^ j) * ((-1 : ℝ) ^ j) = 1 := by
        rw [← sq, ← pow_mul, mul_comm, pow_mul]; norm_num
      have hpow2 : (2 : ℝ) ^ (2 * j + 1) * (2 : ℝ) ^ (2 * j + 1) = (2 : ℝ) ^ (2 * (2 * j + 1)) := by
        rw [← pow_add]; congr 1; omega
      calc (-1 : ℝ) * (-1) + (2 ^ (2 * j + 1) * (-1) ^ j) * (2 ^ (2 * j + 1) * (-1) ^ j)
          = 1 + (2 ^ (2 * j + 1) * 2 ^ (2 * j + 1)) * (((-1) ^ j) * ((-1) ^ j)) := by ring
        _ = 1 + 2 ^ (2 * (2 * j + 1)) * 1 := by rw [hpow2, hsq1]
        _ = ((2 ^ (2 * (2 * j + 1)) + 1 : ℕ) : ℝ) := by push_cast; ring
    exact_mod_cast hR
  have hprod_phi : ∀ m : ℕ, Odd m →
      ∏ d ∈ m.divisors, phiTwo (4 * d) = 2 ^ (2 * m) + 1 := by
    intro m hm
    have hm_pos : 1 ≤ m := by rcases hm with ⟨j, rfl⟩; omega
    -- Divisors of `4 * m` partition into divisors of `2 * m` and `{4 * d | d ∣ m}`.
    have hdiv_part : (4 * m).divisors = (2 * m).divisors ∪ m.divisors.image (4 * ·) := by
      ext x
      simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨hx4m, _⟩
        by_cases h4 : 4 ∣ x
        · right
          rcases h4 with ⟨d, rfl⟩
          refine ⟨d, ⟨?_, by omega⟩, rfl⟩
          exact (mul_dvd_mul_iff_left (by norm_num : 4 ≠ 0)).mp hx4m
        · left
          refine ⟨?_, by omega⟩
          -- `x ∣ 4 * m`, `m` odd, `¬ 4 ∣ x` => `x ∣ 2 * m`.
          have hv2 : x.factorization 2 ≤ 1 := by
            by_contra h2; push Not at h2
            have hx0 : x ≠ 0 := by intro h0; rw [h0] at hx4m; exact absurd (zero_dvd_iff.mp hx4m) (by omega)
            have : 2 ^ 2 ∣ x := (Nat.prime_two.pow_dvd_iff_le_factorization hx0).mpr h2
            exact h4 this
          have hx0 : x ≠ 0 := by intro h0; rw [h0] at hx4m; exact absurd (zero_dvd_iff.mp hx4m) (by omega)
          rw [← Nat.factorization_le_iff_dvd hx0 (by omega : 2 * m ≠ 0)]
          intro p
          by_cases hp2 : p = 2
          · subst hp2
            have h2m : (2 * m).factorization 2 = 1 := by
              rw [Nat.factorization_mul (by norm_num) (by omega), Finsupp.add_apply,
                Nat.prime_two.factorization_self,
                Nat.factorization_eq_zero_of_not_dvd (by rcases hm with ⟨j, rfl⟩; omega)]
            omega
          · have hle4 := (Nat.factorization_le_iff_dvd hx0 (by omega : 4 * m ≠ 0)).mpr hx4m p
            have h4m : (4 * m).factorization p = m.factorization p := by
              by_cases hpr : p.Prime
              · have hndvd4 : ¬ p ∣ 4 := by
                  intro h4
                  have h2 : p ∣ 2 ^ 2 := by simpa using h4
                  exact hp2 ((Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).mp (hpr.dvd_of_dvd_pow h2))
                rw [Nat.factorization_mul (by norm_num) (by omega), Finsupp.add_apply,
                  Nat.factorization_eq_zero_of_not_dvd hndvd4, zero_add]
              · rw [Nat.factorization_eq_zero_of_not_prime _ hpr,
                  Nat.factorization_eq_zero_of_not_prime _ hpr]
            have h2m : (2 * m).factorization p = m.factorization p := by
              by_cases hpr : p.Prime
              · have hndvd2 : ¬ p ∣ 2 := fun h =>
                  hp2 ((Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).mp h)
                rw [Nat.factorization_mul (by norm_num) (by omega), Finsupp.add_apply,
                  Nat.factorization_eq_zero_of_not_dvd hndvd2, zero_add]
              · rw [Nat.factorization_eq_zero_of_not_prime _ hpr,
                  Nat.factorization_eq_zero_of_not_prime _ hpr]
            omega
      · rintro (⟨h2, _⟩ | ⟨d, ⟨hdm, _⟩, rfl⟩)
        · exact ⟨h2.trans ⟨2, by ring⟩, by omega⟩
        · exact ⟨mul_dvd_mul_left 4 hdm, by omega⟩
    have hdisj : Disjoint (2 * m).divisors (m.divisors.image (4 * ·)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx2 with ⟨d, _, rfl⟩
      have h2m := (Nat.mem_divisors.mp hx1).1
      have : 2 ∣ m := by
        rcases h2m with ⟨t, ht⟩
        exact ⟨d * t, by linarith⟩
      rcases hm with ⟨j, rfl⟩
      omega
    have hZ : ((∏ d ∈ m.divisors, phiTwo (4 * d) : ℕ) : ℤ) * ((2 : ℤ) ^ (2 * m) - 1) =
        (2 : ℤ) ^ (4 * m) - 1 := by
      have hp4 := congr_arg (Polynomial.eval (2 : ℤ))
        (Polynomial.prod_cyclotomic_eq_X_pow_sub_one (show 0 < 4 * m by omega) ℤ)
      have hp2 := congr_arg (Polynomial.eval (2 : ℤ))
        (Polynomial.prod_cyclotomic_eq_X_pow_sub_one (show 0 < 2 * m by omega) ℤ)
      simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one] at hp4 hp2
      rw [hdiv_part, Finset.prod_union hdisj, hp2,
        Finset.prod_image (fun a _ b _ h => by omega)] at hp4
      rw [mul_comm, ← hp4]
      congr 1
      rw [Nat.cast_prod]
      apply Finset.prod_congr rfl
      intro d hd
      exact phiTwo_coe (by have := Nat.pos_of_mem_divisors hd; omega)
    have hfac : (2 : ℤ) ^ (4 * m) - 1 = ((2 : ℤ) ^ (2 * m) + 1) * ((2 : ℤ) ^ (2 * m) - 1) := by
      rw [show 4 * m = 2 * m + 2 * m by omega, pow_add]; ring
    rw [hfac] at hZ
    have hne : (2 : ℤ) ^ (2 * m) - 1 ≠ 0 := by
      have : (2 : ℤ) ≤ (2 : ℤ) ^ (2 * m) := le_trans (by norm_num)
        (pow_le_pow_right₀ (by norm_num) (by omega : 1 ≤ 2 * m))
      linarith
    have heqZ := mul_right_cancel₀ hne hZ
    exact_mod_cast heqZ
  -- By strong induction on odd `m`, `auriFactor 1 m * auriFactor (-1) m = phiTwo (4 * m)`.
  have heq_all : ∀ m : ℕ, Odd m → auriFactor 1 m * auriFactor (-1) m = phiTwo (4 * m) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm
      have hm_pos : 1 ≤ m := by rcases hm with ⟨j, rfl⟩; omega
      have h1 := hprod_auri m hm
      have h2 := hprod_phi m hm
      have hsplit1 : ∏ d ∈ m.divisors, (auriFactor 1 d * auriFactor (-1) d) =
          (auriFactor 1 m * auriFactor (-1) m) *
          ∏ d ∈ m.properDivisors, (auriFactor 1 d * auriFactor (-1) d) := by
        rw [← Nat.insert_self_properDivisors (by omega : m ≠ 0),
          Finset.prod_insert (by simp [Nat.mem_properDivisors])]
      have hsplit2 : ∏ d ∈ m.divisors, phiTwo (4 * d) =
          phiTwo (4 * m) * ∏ d ∈ m.properDivisors, phiTwo (4 * d) := by
        rw [← Nat.insert_self_properDivisors (by omega : m ≠ 0),
          Finset.prod_insert (by simp [Nat.mem_properDivisors])]
      have hprop_eq : ∏ d ∈ m.properDivisors, (auriFactor 1 d * auriFactor (-1) d) =
          ∏ d ∈ m.properDivisors, phiTwo (4 * d) := by
        apply Finset.prod_congr rfl
        intro d hd
        have hdm := (Nat.mem_properDivisors.mp hd).1
        have hdlt := (Nat.mem_properDivisors.mp hd).2
        have hd_odd : Odd d := by
          rcases hdm with ⟨t, ht⟩
          by_contra hev
          have h2d : 2 ∣ d := Nat.dvd_of_mod_eq_zero (Nat.even_iff.mp (Nat.not_odd_iff_even.mp hev))
          have h2m : 2 ∣ m := h2d.trans ⟨t, ht⟩
          rcases hm with ⟨j, rfl⟩; omega
        exact ih d hdlt hd_odd
      have hprop_pos : 0 < ∏ d ∈ m.properDivisors, phiTwo (4 * d) := by
        apply Finset.prod_pos
        intro d hd
        have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos (Nat.mem_properDivisors.mp hd).1 (by omega)
        have hposZ := eval_cyclotomic_two_pos (show 1 ≤ 4 * d by omega)
        have hcoe := phiTwo_coe (show 1 ≤ 4 * d by omega)
        omega
      have heq_mul : (auriFactor 1 m * auriFactor (-1) m) *
          ∏ d ∈ m.properDivisors, phiTwo (4 * d) =
          phiTwo (4 * m) * ∏ d ∈ m.properDivisors, phiTwo (4 * d) := by
        calc (auriFactor 1 m * auriFactor (-1) m) * ∏ d ∈ m.properDivisors, phiTwo (4 * d)
            = (auriFactor 1 m * auriFactor (-1) m) *
              ∏ d ∈ m.properDivisors, (auriFactor 1 d * auriFactor (-1) d) := by rw [hprop_eq]
          _ = ∏ d ∈ m.divisors, (auriFactor 1 d * auriFactor (-1) d) := hsplit1.symm
          _ = 2 ^ (2 * m) + 1 := h1
          _ = ∏ d ∈ m.divisors, phiTwo (4 * d) := h2.symm
          _ = phiTwo (4 * m) * ∏ d ∈ m.properDivisors, phiTwo (4 * d) := hsplit2
      exact mul_right_cancel₀ hprop_pos.ne' heq_mul
  refine ⟨heq_all k hk, ?_⟩
  -- Coprimality: `auriFactor 1 k ∣ A` and `auriFactor (-1) k ∣ B`, where
  -- `A = normSq ((1+i)^k - 1)`, `B = normSq ((1+i)^k + 1)` are odd integers differing by a power of 2!
  have hdvdA : auriFactor 1 k ∣ ∏ d ∈ k.divisors, auriFactor 1 d :=
    Finset.dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨dvd_refl k, by omega⟩)
  have hdvdB : auriFactor (-1) k ∣ ∏ d ∈ k.divisors, auriFactor (-1) d :=
    Finset.dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨dvd_refl k, by omega⟩)
  set A := ∏ d ∈ k.divisors, auriFactor 1 d
  set B := ∏ d ∈ k.divisors, auriFactor (-1) d
  have hAB_cop : Nat.Coprime A B := by
    obtain ⟨a, b, ha, hb, ha2, hb2⟩ := gaussian_pow_odd hk
    have hA_val : (A : ℝ) = Complex.normSq ((1 + Complex.I : ℂ) ^ k - 1) := by
      have hp1 := congr_arg (Polynomial.aeval (1 + Complex.I : ℂ))
        (Polynomial.prod_cyclotomic_eq_X_pow_sub_one hk_pos ℤ)
      simp only [map_prod, map_sub, map_pow, aeval_X, map_one] at hp1
      rw [← hp1, map_prod]
      dsimp only [A]; rw [Nat.cast_prod]
      apply Finset.prod_congr rfl
      intro d _; rw [auriFactor_coe 1 d]; simp
    have hB_val : (B : ℝ) = Complex.normSq ((1 + Complex.I : ℂ) ^ k + 1) := by
      have hp2 := congr_arg (Polynomial.aeval (-(1 + Complex.I) : ℂ))
        (Polynomial.prod_cyclotomic_eq_X_pow_sub_one hk_pos ℤ)
      simp only [map_prod, map_sub, map_pow, aeval_X, map_one] at hp2
      have hneg : (-(1 + Complex.I : ℂ)) ^ k - 1 = -((1 + Complex.I : ℂ) ^ k + 1) := by
        rw [hk.neg_pow]; ring
      rw [hneg] at hp2
      have : Complex.normSq ((1 + Complex.I : ℂ) ^ k + 1) =
          Complex.normSq (-((1 + Complex.I : ℂ) ^ k + 1)) := (Complex.normSq_neg _).symm
      rw [this, ← hp2, map_prod]
      dsimp only [B]; rw [Nat.cast_prod]
      apply Finset.prod_congr rfl
      intro d _; rw [auriFactor_coe (-1) d]; simp
    have hA_int : (A : ℤ) = 2 ^ k - 2 * a + 1 := by
      have hR : (A : ℝ) = ((2 ^ k - 2 * a + 1 : ℤ) : ℝ) := by
        rw [hA_val, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero,
          ha, hb]
        have h2k : (a : ℝ) * (a : ℝ) + (b : ℝ) * (b : ℝ) = (2 : ℝ) ^ k := by
          have haR : (a : ℝ) * (a : ℝ) = (2 : ℝ) ^ (k - 1) := by
            have : a * a = (2 : ℤ) ^ (k - 1) := by rw [← sq]; exact ha2
            exact_mod_cast this
          have hbR : (b : ℝ) * (b : ℝ) = (2 : ℝ) ^ (k - 1) := by
            have : b * b = (2 : ℤ) ^ (k - 1) := by rw [← sq]; exact hb2
            exact_mod_cast this
          rw [haR, hbR, ← two_mul, ← pow_succ', Nat.sub_add_cancel hk_pos]
        push_cast; linarith
      exact_mod_cast hR
    have hB_int : (B : ℤ) = 2 ^ k + 2 * a + 1 := by
      have hR : (B : ℝ) = ((2 ^ k + 2 * a + 1 : ℤ) : ℝ) := by
        rw [hB_val, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, add_zero,
          ha, hb]
        have h2k : (a : ℝ) * (a : ℝ) + (b : ℝ) * (b : ℝ) = (2 : ℝ) ^ k := by
          have haR : (a : ℝ) * (a : ℝ) = (2 : ℝ) ^ (k - 1) := by
            have : a * a = (2 : ℤ) ^ (k - 1) := by rw [← sq]; exact ha2
            exact_mod_cast this
          have hbR : (b : ℝ) * (b : ℝ) = (2 : ℝ) ^ (k - 1) := by
            have : b * b = (2 : ℤ) ^ (k - 1) := by rw [← sq]; exact hb2
            exact_mod_cast this
          rw [haR, hbR, ← two_mul, ← pow_succ', Nat.sub_add_cancel hk_pos]
        push_cast; linarith
      exact_mod_cast hR
    -- Any prime `p ∣ gcd A B` divides `B - A = 4 * a` and hence `(4 * a)^2 = 2^(k + 3)`, so `p = 2`,
    -- impossible since `A` is odd!
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne1
    obtain ⟨p, hp, hpgcd⟩ := Nat.exists_prime_and_dvd hne1
    have hpA : p ∣ A := hpgcd.trans (Nat.gcd_dvd_left A B)
    have hpB : p ∣ B := hpgcd.trans (Nat.gcd_dvd_right A B)
    have hp_diff : (p : ℤ) ∣ 4 * a := by
      have h1 : (p : ℤ) ∣ (B : ℤ) - (A : ℤ) := dvd_sub (by exact_mod_cast hpB) (by exact_mod_cast hpA)
      have h2 : (B : ℤ) - (A : ℤ) = 4 * a := by linarith
      rwa [h2] at h1
    have hp_pow2 : (p : ℤ) ∣ (2 : ℤ) ^ (k + 3) := by
      have hsq : (p : ℤ) ∣ (4 * a) ^ 2 := hp_diff.trans (dvd_pow_self _ (by norm_num))
      have heq : (4 * a) ^ 2 = (2 : ℤ) ^ (k + 3) := by
        calc (4 * a) ^ 2 = 16 * a ^ 2 := by ring
          _ = (2 : ℤ) ^ 4 * (2 : ℤ) ^ (k - 1) := by rw [ha2]; norm_num
          _ = (2 : ℤ) ^ (4 + (k - 1)) := by rw [← pow_add]
          _ = (2 : ℤ) ^ (k + 3) := by congr 1; omega
      rwa [heq] at hsq
    have hp2_nat : p ∣ 2 ^ (k + 3) := by exact_mod_cast hp_pow2
    have hp_eq2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      (hp.dvd_of_dvd_pow hp2_nat)
    subst hp_eq2
    have h2A : (2 : ℤ) ∣ (A : ℤ) := by exact_mod_cast hpA
    have h2pow : (2 : ℤ) ∣ (2 : ℤ) ^ k := dvd_pow_self 2 (by omega)
    have h2_1 : (2 : ℤ) ∣ 1 := by
      have : (1 : ℤ) = (A : ℤ) - (2 : ℤ) ^ k + 2 * a := by linarith
      rw [this]
      exact dvd_add (dvd_sub h2A h2pow) ⟨a, rfl⟩
    omega
  exact hAB_cop.coprime_dvd_left hdvdA |>.coprime_dvd_right hdvdB

/-- Lower bound on each Aurifeuillian factor for odd `k ≥ 1`:
`2 ^ φ(k) ≤ 32 * auriFactor s k` for `s ∈ {1, -1}`. -/
private lemma two_pow_totient_le_32_mul_auriFactor {k : ℕ} (hk : Odd k) {s : ℤ}
    (hs : s = 1 ∨ s = -1) : 2 ^ Nat.totient k ≤ 32 * auriFactor s k := by
  have hk_pos : 1 ≤ k := by rcases hk with ⟨j, rfl⟩; omega
  set z : ℂ := (s : ℂ) * (1 + Complex.I)
  have hnorm_z_sq : ‖z‖ ^ 2 = 2 := by
    have hs_norm : ‖(s : ℂ)‖ = 1 := by rcases hs with rfl | rfl <;> simp
    dsimp only [z]
    rw [norm_mul, hs_norm, one_mul, Complex.sq_norm, Complex.normSq_apply]
    norm_num
  have hnorm_z : 1 < ‖z‖ := by
    have h0 : 0 ≤ ‖z‖ := norm_nonneg z
    nlinarith
  have hlog := log_norm_cyclotomic_eq_moebius hk_pos z hnorm_z
  have h2log_z : 2 * Real.log ‖z‖ = Real.log 2 := by
    rw [show (2 : ℝ) * Real.log ‖z‖ = Real.log (‖z‖ ^ 2) by rw [Real.log_pow]; norm_num, hnorm_z_sq]
  have h2log_phi : 2 * Real.log ‖Polynomial.aeval z (cyclotomic k ℤ)‖ =
      Real.log (auriFactor s k : ℝ) := by
    rw [show (2 : ℝ) * Real.log ‖Polynomial.aeval z (cyclotomic k ℤ)‖ =
      Real.log (‖Polynomial.aeval z (cyclotomic k ℤ)‖ ^ 2) by rw [Real.log_pow]; norm_num,
      Complex.sq_norm, ← auriFactor_coe s k]
  -- Multiply `hlog` by 2!
  have h2eq : Real.log (auriFactor s k : ℝ) =
      (Nat.totient k : ℝ) * Real.log 2 +
      ∑ d ∈ k.divisors, (μ (k / d) : ℝ) * (2 * Real.log ‖1 - z⁻¹ ^ d‖) := by
    have hmul2 := congr_arg (2 * ·) hlog
    rw [h2log_phi, mul_add, ← mul_assoc, mul_comm 2 (Nat.totient k : ℝ), mul_assoc, h2log_z,
      Finset.mul_sum] at hmul2
    rw [hmul2]
    congr 1
    apply Finset.sum_congr rfl
    intro d _; ring
  -- Bound the error sum by `log (5 / 2) + 4 / 3 + 1 < 5 * log 2`.
  have herr : |∑ d ∈ k.divisors, (μ (k / d) : ℝ) * (2 * Real.log ‖1 - z⁻¹ ^ d‖)| ≤
      Real.log (5 / 2) + 4 / 3 + 1 := by
    have hterm : ∀ d ∈ k.divisors,
        |(μ (k / d) : ℝ) * (2 * Real.log ‖1 - z⁻¹ ^ d‖)| ≤
          if d = 1 then Real.log (5 / 2)
          else if d = 3 then 4 / 3
          else (5 / 2 : ℝ) * (‖z‖⁻¹ ^ d) := by
      intro d hd
      have hd_dvd := (Nat.mem_divisors.mp hd).1
      have hd_odd : Odd d := by
        rcases hd_dvd with ⟨t, ht⟩
        by_contra hev
        have h2d : 2 ∣ d := Nat.dvd_of_mod_eq_zero (Nat.even_iff.mp (Nat.not_odd_iff_even.mp hev))
        have h2k : 2 ∣ k := h2d.trans ⟨t, ht⟩
        rcases hk with ⟨j, rfl⟩; omega
      have hmu : |(μ (k / d) : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (k / d)
      have h2bd : |2 * Real.log ‖1 - z⁻¹ ^ d‖| ≤
          if d = 1 then Real.log (5 / 2)
          else if d = 3 then 4 / 3
          else (5 / 2 : ℝ) * (‖z‖⁻¹ ^ d) := by
        split_ifs with hd1 hd3
        · subst hd1
          rw [pow_one]
          have hnorm_sq : ‖1 - z⁻¹‖ ^ 2 = (1 / 2 : ℝ) ∨ ‖1 - z⁻¹‖ ^ 2 = (5 / 2 : ℝ) := by
            have hinv : (1 + Complex.I : ℂ)⁻¹ = (1 - Complex.I) / 2 := by
              apply inv_eq_of_mul_eq_one_right
              have : (1 + Complex.I : ℂ) * ((1 - Complex.I) / 2) = (1 - Complex.I ^ 2) / 2 := by ring
              rw [this, Complex.I_sq]; norm_num
            rcases hs with rfl | rfl
            · left
              have hz1 : 1 - z⁻¹ = (1 + Complex.I) / 2 := by
                dsimp only [z]; rw [Int.cast_one, one_mul, hinv]; ring
              rw [hz1, Complex.sq_norm, Complex.normSq_div, Complex.normSq_apply]
              norm_num
            · right
              have hz1 : 1 - z⁻¹ = (3 - Complex.I) / 2 := by
                dsimp only [z]; rw [Int.cast_neg, Int.cast_one, neg_one_mul, inv_neg, hinv]; ring
              rw [hz1, Complex.sq_norm, Complex.normSq_div, Complex.normSq_apply]
              norm_num
          rw [show 2 * Real.log ‖1 - z⁻¹‖ = Real.log (‖1 - z⁻¹‖ ^ 2) by rw [Real.log_pow]; ring]
          rcases hnorm_sq with h | h <;> rw [h]
          · rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv, abs_neg,
              abs_of_pos (Real.log_pos (by norm_num))]
            exact Real.log_le_log (by norm_num) (by norm_num)
          · rw [abs_of_pos (Real.log_pos (by norm_num))]
        · subst hd3
          have hnorm_inv : ‖z⁻¹ ^ 3‖ = ‖z‖⁻¹ ^ 3 := by rw [norm_pow, norm_inv]
          have ht_le : ‖z‖⁻¹ ^ 3 ≤ 2 / 5 := by
            have hsq : (‖z‖⁻¹ ^ 3) ^ 2 ≤ (2 / 5 : ℝ) ^ 2 := by
              have h1 : (‖z‖⁻¹ ^ 3) ^ 2 = (‖z‖ ^ 2)⁻¹ ^ 3 := by
                rw [← inv_pow, ← pow_mul, mul_comm 3 2, pow_mul, inv_pow]
              rw [h1, hnorm_z_sq]
              norm_num
            have h0 : 0 ≤ ‖z‖⁻¹ ^ 3 := by positivity
            nlinarith
          have hlo : 1 - ‖z‖⁻¹ ^ 3 ≤ ‖1 - z⁻¹ ^ 3‖ := by
            have := norm_sub_norm_le (1 : ℂ) (z⁻¹ ^ 3)
            rw [norm_one, hnorm_inv] at this; linarith
          have hhi : ‖1 - z⁻¹ ^ 3‖ ≤ 1 + ‖z‖⁻¹ ^ 3 := by
            have := norm_sub_le (1 : ℂ) (z⁻¹ ^ 3)
            rw [norm_one, hnorm_inv] at this; linarith
          have h1 := abs_log_le_div_one_sub (by positivity) (by linarith) hlo hhi
          have h2 : ‖z‖⁻¹ ^ 3 / (1 - ‖z‖⁻¹ ^ 3) ≤ 2 / 3 := by
            rw [div_le_iff₀ (by linarith)]; linarith
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith
        · have hd5 : 5 ≤ d := by rcases hd_odd with ⟨j, rfl⟩; omega
          have hnorm_inv : ‖z⁻¹ ^ d‖ = ‖z‖⁻¹ ^ d := by rw [norm_pow, norm_inv]
          have hinv_le1 : ‖z‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hnorm_z.le
          have ht_le : ‖z‖⁻¹ ^ d ≤ 1 / 5 := by
            have h1 : ‖z‖⁻¹ ^ d ≤ ‖z‖⁻¹ ^ 5 := pow_le_pow_of_le_one (by positivity) hinv_le1 hd5
            have hsq : (‖z‖⁻¹ ^ 5) ^ 2 ≤ (1 / 5 : ℝ) ^ 2 := by
              have : (‖z‖⁻¹ ^ 5) ^ 2 = (‖z‖ ^ 2)⁻¹ ^ 5 := by
                rw [← inv_pow, ← pow_mul, mul_comm 5 2, pow_mul, inv_pow]
              rw [this, hnorm_z_sq]; norm_num
            have h0 : 0 ≤ ‖z‖⁻¹ ^ 5 := by positivity
            nlinarith
          have hlo : 1 - ‖z‖⁻¹ ^ d ≤ ‖1 - z⁻¹ ^ d‖ := by
            have := norm_sub_norm_le (1 : ℂ) (z⁻¹ ^ d)
            rw [norm_one, hnorm_inv] at this; linarith
          have hhi : ‖1 - z⁻¹ ^ d‖ ≤ 1 + ‖z‖⁻¹ ^ d := by
            have := norm_sub_le (1 : ℂ) (z⁻¹ ^ d)
            rw [norm_one, hnorm_inv] at this; linarith
          have h1 := abs_log_le_div_one_sub (by positivity) (by linarith) hlo hhi
          have h2 : ‖z‖⁻¹ ^ d / (1 - ‖z‖⁻¹ ^ d) ≤ (5 / 4 : ℝ) * ‖z‖⁻¹ ^ d := by
            rw [div_le_iff₀ (by linarith)]; nlinarith
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith
      calc |(μ (k / d) : ℝ) * (2 * Real.log ‖1 - z⁻¹ ^ d‖)|
          = |(μ (k / d) : ℝ)| * |2 * Real.log ‖1 - z⁻¹ ^ d‖| := abs_mul _ _
        _ ≤ 1 * |2 * Real.log ‖1 - z⁻¹ ^ d‖| := mul_le_mul_of_nonneg_right hmu (abs_nonneg _)
        _ = |2 * Real.log ‖1 - z⁻¹ ^ d‖| := one_mul _
        _ ≤ _ := h2bd
    have hsum1 := le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum hterm)
    -- Every divisor `d ∣ k` is odd and in `{1, 3} ∪ {2 * j + 1 | 2 ≤ j ≤ k}`.
    let OddSet : Finset ℕ := (Finset.range (k + 1)).image (fun j => 2 * j + 1)
    have hsub : k.divisors ⊆ insert 1 (insert 3 ((Finset.Ico 2 (k + 1)).image (fun j => 2 * j + 1))) := by
      intro d hd
      have hd_dvd := (Nat.mem_divisors.mp hd).1
      have hdk := Nat.le_of_dvd (by omega) hd_dvd
      have hd_odd : Odd d := by
        rcases hd_dvd with ⟨t, ht⟩
        by_contra hev
        have h2d : 2 ∣ d := Nat.dvd_of_mod_eq_zero (Nat.even_iff.mp (Nat.not_odd_iff_even.mp hev))
        have h2k : 2 ∣ k := h2d.trans ⟨t, ht⟩
        rcases hk with ⟨j, rfl⟩; omega
      rcases hd_odd with ⟨j, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_Ico]
      by_cases hj0 : j = 0
      · left; omega
      · by_cases hj1 : j = 1
        · right; left; omega
        · right; right; exact ⟨j, ⟨by omega, by omega⟩, rfl⟩
    let F : ℕ → ℝ := fun d =>
      if d = 1 then Real.log (5 / 2)
      else if d = 3 then 4 / 3
      else (5 / 2 : ℝ) * (‖z‖⁻¹ ^ d)
    have hF_nn : ∀ d, 0 ≤ F d := by
      intro d; dsimp only [F]; split_ifs
      · exact (Real.log_pos (by norm_num)).le
      · norm_num
      · positivity
    have hsum2 : ∑ d ∈ k.divisors, F d ≤
        Real.log (5 / 2) + 4 / 3 +
          ∑ j ∈ Finset.Ico 2 (k + 1), (5 / 2 : ℝ) * (‖z‖⁻¹ ^ (2 * j + 1)) := by
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => hF_nn d)
      have h1not : 1 ∉ insert 3 ((Finset.Ico 2 (k + 1)).image (fun j => 2 * j + 1)) := by
        simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_Ico]; omega
      have h3not : 3 ∉ (Finset.Ico 2 (k + 1)).image (fun j => 2 * j + 1) := by
        simp only [Finset.mem_image, Finset.mem_Ico]; omega
      rw [Finset.sum_insert h1not, Finset.sum_insert h3not,
        Finset.sum_image (fun a _ b _ h => by omega)] at hle
      have hF1 : F 1 = Real.log (5 / 2) := by simp [F]
      have hF3 : F 3 = 4 / 3 := by simp [F]
      rw [hF1, hF3] at hle
      refine le_trans hle ?_
      have hsum_eq : ∑ j ∈ Finset.Ico 2 (k + 1), F (2 * j + 1) =
          ∑ j ∈ Finset.Ico 2 (k + 1), (5 / 2 : ℝ) * (‖z‖⁻¹ ^ (2 * j + 1)) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hj2 := (Finset.mem_Ico.mp hj).1
        have hne1 : 2 * j + 1 ≠ 1 := by omega
        have hne3 : 2 * j + 1 ≠ 3 := by omega
        dsimp only [F]
        rw [ite_eq_right_iff.mpr fun h => absurd h hne1,
          ite_eq_right_iff.mpr fun h => absurd h hne3]
      rw [hsum_eq]; linarith
    -- Geometric sum: `∑ j ∈ Ico 2 (k + 1), (5 / 2) * ‖z‖⁻¹^(2*j+1) ≤ 5 * ‖z‖⁻¹^5 ≤ 1`.
    have hgeom : ∑ j ∈ Finset.Ico 2 (k + 1), (5 / 2 : ℝ) * (‖z‖⁻¹ ^ (2 * j + 1)) ≤ 1 := by
      have hterm_eq : ∀ j : ℕ, ‖z‖⁻¹ ^ (2 * j + 1) = ‖z‖⁻¹ * ((1 / 2 : ℝ) ^ j) := by
        intro j
        rw [pow_succ', pow_mul, inv_pow, hnorm_z_sq]
        ring
      simp_rw [hterm_eq]
      have hfact : ∑ j ∈ Finset.Ico 2 (k + 1), (5 / 2 : ℝ) * (‖z‖⁻¹ * (1 / 2 : ℝ) ^ j) =
          ((5 / 2 : ℝ) * ‖z‖⁻¹) * ∑ j ∈ Finset.Ico 2 (k + 1), (1 / 2 : ℝ) ^ j := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
      rw [hfact]
      have hgeo_le : ∑ j ∈ Finset.Ico 2 (k + 1), (1 / 2 : ℝ) ^ j ≤ 1 / 2 := by
        have hshift : ∑ j ∈ Finset.Ico 2 (k + 1), (1 / 2 : ℝ) ^ j =
            ∑ i ∈ Finset.range (k - 1), (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ i := by
          rw [Finset.sum_Ico_eq_sum_range, show k + 1 - 2 = k - 1 by omega]
          apply Finset.sum_congr rfl; intro i _; rw [pow_add]; ring
        rw [hshift, ← Finset.mul_sum, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
        have hpos : 0 ≤ (1 / 2 : ℝ) ^ (k - 1) := by positivity
        have hcalc : (1 / 4 : ℝ) * (((1 / 2 : ℝ) ^ (k - 1) - 1) / (1 / 2 - 1)) =
            (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ (k - 1)) := by ring
        rw [hcalc]
        linarith
      have hinv_le : ‖z‖⁻¹ ≤ 4 / 5 := by
        have hsq : (‖z‖⁻¹) ^ 2 ≤ (4 / 5 : ℝ) ^ 2 := by
          rw [inv_pow, hnorm_z_sq]; norm_num
        have h0 : 0 ≤ ‖z‖⁻¹ := by positivity
        nlinarith
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.Ico 2 (k + 1), (1 / 2 : ℝ) ^ j :=
        Finset.sum_nonneg fun _ _ => by positivity
      calc ((5 / 2 : ℝ) * ‖z‖⁻¹) * ∑ j ∈ Finset.Ico 2 (k + 1), (1 / 2 : ℝ) ^ j
          ≤ ((5 / 2 : ℝ) * (4 / 5)) * (1 / 2) :=
            mul_le_mul (by linarith) hgeo_le hsum_nn (by positivity)
        _ = 1 := by norm_num
    linarith
  -- Compare `log (5 / 2) + 4 / 3 + 1 < 5 * log 2`:
  -- `log (5 / 2) ≤ 3 / 2`? Even tighter: `5 / 2 < 2 ^ 2 = 4`, actually `log (5 / 2) ≤ (5/2) - 1 = 1.5`?
  -- Wait: `1.5 + 4/3 + 1 = 3.833 > 3.465 = 5 log 2`! Instead use `log (5/2) = log (1 + 1/4) + log 2 ≤ 1/4 + log 2`!
  -- `1/4 + log 2 + 4/3 + 1 = log 2 + 31/12`, and `4 * log 2 > 4 * 0.693 = 2.772 > 31/12 = 2.5833`!!
  have hlog52 : Real.log (5 / 2 : ℝ) ≤ Real.log 2 + 1 / 4 := by
    have h52 : (5 / 2 : ℝ) = 2 * (5 / 4) := by norm_num
    rw [h52, Real.log_mul (by norm_num) (by norm_num)]
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 4)
    linarith
  have h5log2 : Real.log (5 / 2 : ℝ) + 4 / 3 + 1 ≤ 5 * Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hauri_pos : 0 < auriFactor s k := by
    have hmul := (auriFactor_mul_eq_phiTwo hk).1
    have hphi_pos : 0 < phiTwo (4 * k) := by
      have h1 := eval_cyclotomic_two_pos (show 1 ≤ 4 * k by omega)
      have h2 := phiTwo_coe (show 1 ≤ 4 * k by omega)
      omega
    rcases hs with rfl | rfl
    · exact Nat.pos_of_mul_pos_right (hmul.symm ▸ hphi_pos)
    · exact Nat.pos_of_mul_pos_left (hmul.symm ▸ hphi_pos)
  have hlog_le : (Nat.totient k : ℝ) * Real.log 2 ≤ Real.log (32 * (auriFactor s k : ℝ)) := by
    rw [Real.log_mul (by norm_num) (by positivity), show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]
    push_cast
    have := neg_le_of_abs_le herr
    linarith
  have hexp := Real.exp_le_exp.mpr hlog_le
  rw [Real.exp_log (by positivity),
    show (Nat.totient k : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ Nat.totient k) by
      rw [Real.log_pow],
    Real.exp_log (by positivity)] at hexp
  exact_mod_cast hexp

/-- Elementary totient lower bounds:
1. `m ≤ 2 * (Nat.totient m) ^ 2` for all `m ≥ 1`.
2. `k ≤ (Nat.totient k) ^ 2` for all odd `k ≥ 1`. -/
private lemma totient_sq_ge_odd {k : ℕ} (hk : Odd k) : k ≤ (Nat.totient k) ^ 2 := by
  induction k using Nat.strong_induction_on with
  | h n ih =>
    have hn_pos : 1 ≤ n := by rcases hk with ⟨j, rfl⟩; omega
    by_cases h1 : n = 1
    · subst h1; norm_num
    · have hp := Nat.minFac_prime h1
      have hp_dvd : n.minFac ∣ n := Nat.minFac_dvd n
      have hp_ge3 : 3 ≤ n.minFac := by
        have h2 := hp.two_le
        have hne2 : n.minFac ≠ 2 := by
          intro h2'; rw [h2'] at hp_dvd; rcases hk with ⟨j, rfl⟩; omega
        omega
      set p := n.minFac
      set a := n.factorization p
      have ha_pos : 1 ≤ a := by
        have hne0 : n ≠ 0 := by omega
        have := (hp.pow_dvd_iff_le_factorization hne0).mp (by simpa using hp_dvd : p ^ 1 ∣ n)
        exact this
      set r := n / p ^ a
      have hn_eq : p ^ a * r = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n p)
      have hr_odd : Odd r := by
        by_contra hev
        have h2r : 2 ∣ r := Nat.dvd_of_mod_eq_zero (Nat.even_iff.mp (Nat.not_odd_iff_even.mp hev))
        have h2n : 2 ∣ n := h2r.trans ⟨p ^ a, by linarith⟩
        rcases hk with ⟨j, rfl⟩; omega
      have hr_lt : r < n := by
        have hpa_gt1 : 1 < p ^ a := one_lt_pow₀ (by omega) (by omega)
        have hr_pos : 0 < r := by rcases hr_odd with ⟨j, hj⟩; omega
        nlinarith
      have hcop : Nat.Coprime (p ^ a) r := by
        apply Nat.Coprime.pow_left
        rw [hp.coprime_iff_not_dvd]
        intro hpr
        have hpow : p ^ (a + 1) ∣ n := by
          rw [← hn_eq, pow_succ]; rcases hpr with ⟨t, ht⟩; exact ⟨t, by rw [ht]; ring⟩
        have := (hp.pow_dvd_iff_le_factorization (by omega)).mp hpow
        omega
      have htot_pa : p ^ a ≤ (Nat.totient (p ^ a)) ^ 2 := by
        rw [Nat.totient_prime_pow hp ha_pos]
        have h1 : p ≤ (p - 1) ^ 2 := by
          have : (p - 1) + 1 = p := by omega
          nlinarith
        have h2 : p ^ (a - 1) ≤ (p ^ (a - 1)) ^ 2 := by
          have : 1 ≤ p ^ (a - 1) := Nat.one_le_pow _ _ hp.pos
          nlinarith
        calc p ^ a = p * p ^ (a - 1) := by rw [← pow_succ', Nat.sub_add_cancel ha_pos]
          _ ≤ (p - 1) ^ 2 * (p ^ (a - 1)) ^ 2 := Nat.mul_le_mul h1 h2
          _ = (p ^ (a - 1) * (p - 1)) ^ 2 := by ring
      have htot_r := ih r hr_lt hr_odd
      rw [← hn_eq, Nat.totient_mul hcop, mul_pow]
      exact Nat.mul_le_mul htot_pa htot_r

private lemma totient_sq_ge_half {m : ℕ} (hm : 1 ≤ m) : m ≤ 2 * (Nat.totient m) ^ 2 := by
  set a := m.factorization 2
  set r := m / 2 ^ a
  have hm_eq : 2 ^ a * r = m := Nat.mul_div_cancel' (Nat.ordProj_dvd m 2)
  have hr_odd : Odd r := by
    by_contra hev
    have h2r : 2 ∣ r := Nat.dvd_of_mod_eq_zero (Nat.even_iff.mp (Nat.not_odd_iff_even.mp hev))
    have hpow : 2 ^ (a + 1) ∣ m := by
      rw [← hm_eq, pow_succ]; rcases h2r with ⟨t, ht⟩; exact ⟨t, by rw [ht]; ring⟩
    have := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp hpow
    omega
  have hcop : Nat.Coprime (2 ^ a) r := by
    apply Nat.Coprime.pow_left
    rw [Nat.prime_two.coprime_iff_not_dvd]
    rcases hr_odd with ⟨j, hj⟩; omega
  have h2a : 2 ^ a ≤ 2 * (Nat.totient (2 ^ a)) ^ 2 := by
    cases a with
    | zero => norm_num
    | succ a =>
      rw [Nat.totient_prime_pow Nat.prime_two (Nat.succ_pos a)]
      have h1 : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by norm_num)
      have hsub : a + 1 - 1 = a := by omega
      have h21 : 2 - 1 = 1 := rfl
      rw [hsub, h21, mul_one, pow_succ]
      nlinarith
  have hr := totient_sq_ge_odd hr_odd
  rw [← hm_eq, Nat.totient_mul hcop, mul_pow]
  nlinarith

/-- Helper: for any finset `S` of primes with `S.card ≤ 3`, `∏ p ∈ S, (p - 1 : ℝ) / p ≥ 4 / 15`,
and if all `p ∈ S` are odd then `∏ p ∈ S, (p - 1 : ℝ) / p ≥ 16 / 35`. -/
private lemma prod_prime_ratio_ge {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (hcard : S.card ≤ 3) :
    (4 / 15 : ℝ) ≤ ∏ p ∈ S, ((p - 1 : ℕ) : ℝ) / (p : ℝ) := by
  let S₁ : Finset ℕ := S ∩ {2, 3, 5}
  let S₂ : Finset ℕ := S \ {2, 3, 5}
  have hpart : S = S₁ ∪ S₂ := by
    ext x; simp only [S₁, S₂, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hdisj : Disjoint S₁ S₂ := disjoint_inf_sdiff
  have hcard_sum : S₁.card + S₂.card ≤ 3 := by
    rw [← Finset.card_union_of_disjoint hdisj, ← hpart]; exact hcard
  have hS₂_ge7 : ∀ p ∈ S₂, 7 ≤ p := by
    intro p hp
    have hp' := Finset.mem_sdiff.mp hp
    have hpr := hS p hp'.1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
    have h2 := hpr.two_le
    have hne4 : p ≠ 4 := fun h => by rw [h] at hpr; exact absurd hpr (by decide)
    have hne6 : p ≠ 6 := fun h => by rw [h] at hpr; exact absurd hpr (by decide)
    omega
  have hrat_pos : ∀ p ∈ S, (0 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) / (p : ℝ) := fun _ _ => by positivity
  have hrat_le1 : ∀ p ∈ S, ((p - 1 : ℕ) : ℝ) / (p : ℝ) ≤ 1 := by
    intro p hp
    have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (hS p hp).pos
    rw [div_le_one hp0]
    exact_mod_cast Nat.sub_le p 1
  have hrat_ge : ∀ p : ℕ, 7 ≤ p → (6 / 7 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) / (p : ℝ) := by
    intro p hp
    have hpR : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    rw [Nat.cast_sub (by omega), Nat.cast_one, div_le_div_iff₀ (by norm_num) (by linarith)]
    linarith
  have hprod_S₂ : ((6 / 7 : ℝ) ^ S₂.card) ≤ ∏ p ∈ S₂, ((p - 1 : ℕ) : ℝ) / (p : ℝ) := by
    rw [← Finset.prod_const]
    exact prod_le_prod_of_nonneg (fun _ _ => by norm_num) (fun p hp => hrat_ge p (hS₂_ge7 p hp))
  have hprod_S₁ : ∀ k : ℕ, S₁.card ≤ k →
      (if k = 0 then (1 : ℝ) else if k = 1 then 1 / 2 else if k = 2 then 1 / 3 else 4 / 15) ≤
        ∏ p ∈ S₁, ((p - 1 : ℕ) : ℝ) / (p : ℝ) := by
    intro k hk
    -- Direct finite-subset lower bound on `S₁ ⊆ {2, 3, 5}`.
    have hsub : S₁ ⊆ {2, 3, 5} := Finset.inter_subset_right
    have hby_mem : ∏ p ∈ S₁, ((p - 1 : ℕ) : ℝ) / (p : ℝ) =
        (if 2 ∈ S₁ then (1 / 2 : ℝ) else 1) *
        (if 3 ∈ S₁ then (2 / 3 : ℝ) else 1) *
        (if 5 ∈ S₁ then (4 / 5 : ℝ) else 1) := by
      have h1 : ∏ p ∈ S₁, ((p - 1 : ℕ) : ℝ) / (p : ℝ) =
          ∏ p ∈ ({2, 3, 5} : Finset ℕ), if p ∈ S₁ then ((p - 1 : ℕ) : ℝ) / (p : ℝ) else 1 := by
        rw [← Finset.prod_filter]
        have hfilt : ({2, 3, 5} : Finset ℕ).filter (· ∈ S₁) = S₁ := by
          ext x; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
        rw [hfilt]
      rw [h1, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
      have hv2 : ((2 - 1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = 1 / 2 := by norm_num
      have hv3 : ((3 - 1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) = 2 / 3 := by norm_num
      have hv5 : ((5 - 1 : ℕ) : ℝ) / ((5 : ℕ) : ℝ) = 4 / 5 := by norm_num
      rw [hv2, hv3, hv5]
      ring
    have hcard_eq : S₁.card =
        (if 2 ∈ S₁ then 1 else 0) + (if 3 ∈ S₁ then 1 else 0) + (if 5 ∈ S₁ then 1 else 0) := by
      have h1 : S₁ = ({2, 3, 5} : Finset ℕ).filter (· ∈ S₁) := by
        ext x; simp only [Finset.mem_filter]; exact ⟨fun h => ⟨hsub h, h⟩, fun h => h.2⟩
      conv_lhs => rw [h1]
      rw [Finset.card_filter, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_singleton]
      omega
    rw [hby_mem]
    by_cases h2 : 2 ∈ S₁ <;> by_cases h3 : 3 ∈ S₁ <;> by_cases h5 : 5 ∈ S₁ <;>
      simp only [h2, h3, h5, ↓reduceIte] at hcard_eq ⊢ <;>
      split_ifs <;> first | omega | norm_num
  rw [hpart, Finset.prod_union hdisj]
  have hnn1 : 0 ≤ (if 3 - S₂.card = 0 then (1 : ℝ) else if 3 - S₂.card = 1 then 1 / 2
      else if 3 - S₂.card = 2 then 1 / 3 else 4 / 15) := by split_ifs <;> norm_num
  have h1 := hprod_S₁ (3 - S₂.card) (by omega)
  have hmul := mul_le_mul h1 hprod_S₂ (by positivity) (le_trans hnn1 h1)
  have hnum : (4 / 15 : ℝ) ≤
      (if 3 - S₂.card = 0 then (1 : ℝ) else if 3 - S₂.card = 1 then 1 / 2
       else if 3 - S₂.card = 2 then 1 / 3 else 4 / 15) * (6 / 7 : ℝ) ^ S₂.card := by
    have hle3 : S₂.card ≤ 3 := by omega
    interval_cases S₂.card <;> norm_num
  linarith

private lemma prod_odd_prime_ratio_ge {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (hodd : ∀ p ∈ S, p ≠ 2) (hcard : S.card ≤ 3) :
    (16 / 35 : ℝ) ≤ ∏ p ∈ S, ((p - 1 : ℕ) : ℝ) / (p : ℝ) := by
  let S₁ : Finset ℕ := S ∩ {3, 5}
  let S₂ : Finset ℕ := S \ {3, 5}
  have hpart : S = S₁ ∪ S₂ := by
    ext x; simp only [S₁, S₂, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hdisj : Disjoint S₁ S₂ := disjoint_inf_sdiff
  have hcard_sum : S₁.card + S₂.card ≤ 3 := by
    rw [← Finset.card_union_of_disjoint hdisj, ← hpart]; exact hcard
  have hS₂_ge7 : ∀ p ∈ S₂, 7 ≤ p := by
    intro p hp
    have hp' := Finset.mem_sdiff.mp hp
    have hpr := hS p hp'.1
    have hne2 := hodd p hp'.1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
    have h2 := hpr.two_le
    have hne4 : p ≠ 4 := fun h => by rw [h] at hpr; exact absurd hpr (by decide)
    have hne6 : p ≠ 6 := fun h => by rw [h] at hpr; exact absurd hpr (by decide)
    omega
  have hrat_ge : ∀ p : ℕ, 7 ≤ p → (6 / 7 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) / (p : ℝ) := by
    intro p hp
    have hpR : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    rw [Nat.cast_sub (by omega), Nat.cast_one, div_le_div_iff₀ (by norm_num) (by linarith)]
    linarith
  have hprod_S₂ : ((6 / 7 : ℝ) ^ S₂.card) ≤ ∏ p ∈ S₂, ((p - 1 : ℕ) : ℝ) / (p : ℝ) := by
    rw [← Finset.prod_const]
    exact prod_le_prod_of_nonneg (fun _ _ => by norm_num) (fun p hp => hrat_ge p (hS₂_ge7 p hp))
  have hprod_S₁ : ∀ k : ℕ, S₁.card ≤ k →
      (if k = 0 then (1 : ℝ) else if k = 1 then 2 / 3 else 8 / 15) ≤
        ∏ p ∈ S₁, ((p - 1 : ℕ) : ℝ) / (p : ℝ) := by
    intro k hk
    have hsub : S₁ ⊆ {3, 5} := Finset.inter_subset_right
    have hby_mem : ∏ p ∈ S₁, ((p - 1 : ℕ) : ℝ) / (p : ℝ) =
        (if 3 ∈ S₁ then (2 / 3 : ℝ) else 1) * (if 5 ∈ S₁ then (4 / 5 : ℝ) else 1) := by
      have h1 : ∏ p ∈ S₁, ((p - 1 : ℕ) : ℝ) / (p : ℝ) =
          ∏ p ∈ ({3, 5} : Finset ℕ), if p ∈ S₁ then ((p - 1 : ℕ) : ℝ) / (p : ℝ) else 1 := by
        rw [← Finset.prod_filter]
        have hfilt : ({3, 5} : Finset ℕ).filter (· ∈ S₁) = S₁ := by
          ext x; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
        rw [hfilt]
      rw [h1, Finset.prod_insert (by decide), Finset.prod_singleton]
      have hv3 : ((3 - 1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) = 2 / 3 := by norm_num
      have hv5 : ((5 - 1 : ℕ) : ℝ) / ((5 : ℕ) : ℝ) = 4 / 5 := by norm_num
      rw [hv3, hv5]
    have hcard_eq : S₁.card = (if 3 ∈ S₁ then 1 else 0) + (if 5 ∈ S₁ then 1 else 0) := by
      have h1 : S₁ = ({3, 5} : Finset ℕ).filter (· ∈ S₁) := by
        ext x; simp only [Finset.mem_filter]; exact ⟨fun h => ⟨hsub h, h⟩, fun h => h.2⟩
      conv_lhs => rw [h1]
      rw [Finset.card_filter, Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [hby_mem]
    by_cases h3 : 3 ∈ S₁ <;> by_cases h5 : 5 ∈ S₁ <;>
      simp only [h3, h5, ↓reduceIte] at hcard_eq ⊢ <;>
      split_ifs <;> first | omega | norm_num
  rw [hpart, Finset.prod_union hdisj]
  have hnn1 : 0 ≤ (if 3 - S₂.card = 0 then (1 : ℝ) else if 3 - S₂.card = 1 then 2 / 3 else 8 / 15) := by
    split_ifs <;> norm_num
  have h1 := hprod_S₁ (3 - S₂.card) (by omega)
  have hmul := mul_le_mul h1 hprod_S₂ (by positivity) (le_trans hnn1 h1)
  have hnum : (16 / 35 : ℝ) ≤
      (if 3 - S₂.card = 0 then (1 : ℝ) else if 3 - S₂.card = 1 then 2 / 3 else 8 / 15) *
        (6 / 7 : ℝ) ^ S₂.card := by
    have hle3 : S₂.card ≤ 3 := by omega
    interval_cases S₂.card <;> norm_num
  linarith

private lemma primeFactors_card_le_three_of_lt_210 {m : ℕ} (hm1 : 1 ≤ m) (hm210 : m < 210) :
    m.primeFactors.card ≤ 3 := by
  by_contra h4; push Not at h4
  have hprod_le : ∏ p ∈ m.primeFactors, p ≤ m :=
    Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd m)
  let S₁ : Finset ℕ := m.primeFactors ∩ {2, 3, 5}
  let S₂ : Finset ℕ := m.primeFactors \ {2, 3, 5}
  have hpart : m.primeFactors = S₁ ∪ S₂ := by
    ext x; simp only [S₁, S₂, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hdisj : Disjoint S₁ S₂ := disjoint_inf_sdiff
  have hcard_sum : 4 ≤ S₁.card + S₂.card := by
    rw [← Finset.card_union_of_disjoint hdisj, ← hpart]; exact h4
  have hS₁_le3 : S₁.card ≤ 3 := le_trans (Finset.card_le_card Finset.inter_subset_right) (by decide)
  have hS₂_ge7 : ∀ p ∈ S₂, 7 ≤ p := by
    intro p hp
    have hp' := Finset.mem_sdiff.mp hp
    have hpr := Nat.prime_of_mem_primeFactors hp'.1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
    have h2 := hpr.two_le
    have hne4 : p ≠ 4 := fun h => by rw [h] at hpr; exact absurd hpr (by decide)
    have hne6 : p ≠ 6 := fun h => by rw [h] at hpr; exact absurd hpr (by decide)
    omega
  have hprod_S₂ : 7 ^ S₂.card ≤ ∏ p ∈ S₂, p := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod fun p hp => hS₂_ge7 p hp
  have hprod_S₁ : ∀ k : ℕ, k ≤ S₁.card →
      (if k = 0 then 1 else if k = 1 then 2 else if k = 2 then 6 else 30) ≤ ∏ p ∈ S₁, p := by
    intro k hk
    have hsub : S₁ ⊆ {2, 3, 5} := Finset.inter_subset_right
    have hby_mem : ∏ p ∈ S₁, p =
        (if 2 ∈ S₁ then 2 else 1) * (if 3 ∈ S₁ then 3 else 1) * (if 5 ∈ S₁ then 5 else 1) := by
      have h1 : ∏ p ∈ S₁, p = ∏ p ∈ ({2, 3, 5} : Finset ℕ), if p ∈ S₁ then p else 1 := by
        rw [← Finset.prod_filter]
        have hfilt : ({2, 3, 5} : Finset ℕ).filter (· ∈ S₁) = S₁ := by
          ext x; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
        rw [hfilt]
      rw [h1, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
      ring
    have hcard_eq : S₁.card =
        (if 2 ∈ S₁ then 1 else 0) + (if 3 ∈ S₁ then 1 else 0) + (if 5 ∈ S₁ then 1 else 0) := by
      have h1 : S₁ = ({2, 3, 5} : Finset ℕ).filter (· ∈ S₁) := by
        ext x; simp only [Finset.mem_filter]; exact ⟨fun h => ⟨hsub h, h⟩, fun h => h.2⟩
      conv_lhs => rw [h1]
      rw [Finset.card_filter, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_singleton]
      omega
    rw [hby_mem]
    by_cases h2 : 2 ∈ S₁ <;> by_cases h3 : 3 ∈ S₁ <;> by_cases h5 : 5 ∈ S₁ <;>
      simp only [h2, h3, h5, ↓reduceIte] at hcard_eq ⊢ <;>
      split_ifs <;> omega
  rw [hpart, Finset.prod_union hdisj] at hprod_le
  by_cases hS2_3 : 3 ≤ S₂.card
  · have h1 : 7 ^ 3 ≤ ∏ p ∈ S₂, p := le_trans (Nat.pow_le_pow_right (by norm_num) hS2_3) hprod_S₂
    have h2 : 1 ≤ ∏ p ∈ S₁, p := Finset.one_le_prod fun p hp =>
      (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).one_le
    nlinarith
  · have hlt3 : S₂.card < 3 := by omega
    interval_cases hS2 : S₂.card
    · omega
    · have h1 := hprod_S₁ 3 (by omega)
      simp only [Nat.reduceEqDiff, ↓reduceIte] at h1
      nlinarith
    · have h1 := hprod_S₁ 2 (by omega)
      simp only [Nat.reduceEqDiff, ↓reduceIte] at h1
      nlinarith

/-- For `m ≥ 34`, `m < phiTwo m`, hence `2 ^ m - 1` has a primitive prime divisor. -/
private lemma lt_phiTwo_of_ge_34 {m : ℕ} (hm : 34 ≤ m) : m < phiTwo m := by
  have h1 := two_pow_totient_le_four_mul_phiTwo (by omega : 1 ≤ m)
  suffices h : 4 * m < 2 ^ Nat.totient m by omega
  by_cases h200 : 200 ≤ m
  · have hsq := totient_sq_ge_half (by omega : 1 ≤ m)
    set t := Nat.totient m
    have ht10 : 10 ≤ t := by nlinarith
    have hexp : ∀ n : ℕ, 10 ≤ n → 8 * n ^ 2 < 2 ^ n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ n hn ih =>
        rw [pow_succ 2 n]
        have : 8 * (n + 1) ^ 2 ≤ 16 * n ^ 2 := by nlinarith
        nlinarith
    have := hexp t ht10
    nlinarith
  · have hm210 : m < 210 := by omega
    have hcard := primeFactors_card_le_three_of_lt_210 (by omega) hm210
    have hrat := prod_prime_ratio_ge (fun p hp => Nat.prime_of_mem_primeFactors hp) hcard
    have htot_eq : (Nat.totient m : ℝ) = (m : ℝ) * ∏ p ∈ m.primeFactors, ((p - 1 : ℕ) : ℝ) / (p : ℝ) := by
      have hQ := Nat.totient_eq_mul_prod_factors m
      have hR := congr_arg (Rat.cast (K := ℝ)) hQ
      push_cast at hR
      rw [hR]
      congr 1
      apply Finset.prod_congr rfl
      intro p hp
      have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_le
      have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
      rw [Nat.cast_sub hp1, Nat.cast_one]
      field_simp
    have htot_ge : (4 / 15 : ℝ) * (m : ℝ) ≤ (Nat.totient m : ℝ) := by
      rw [htot_eq, mul_comm (4 / 15 : ℝ)]
      exact mul_le_mul_of_nonneg_left hrat (by positivity)
    have htot_ge10 : 10 ≤ Nat.totient m := by
      have hgt9 : (9 : ℝ) < (Nat.totient m : ℝ) := by
        have hm34 : (34 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        linarith
      have : 9 < Nat.totient m := by exact_mod_cast hgt9
      omega
    have h2_10 : 1024 ≤ 2 ^ Nat.totient m := le_trans (by norm_num)
      (Nat.pow_le_pow_right (by norm_num) htot_ge10)
    omega

/-- For odd `k ≥ 27` and `s ∈ {1, -1}`, `4 * k < auriFactor s k`. -/
private lemma four_mul_lt_auriFactor {k : ℕ} (hk : Odd k) (hk27 : 27 ≤ k) {s : ℤ}
    (hs : s = 1 ∨ s = -1) : k < auriFactor s k := by
  have h1 := two_pow_totient_le_32_mul_auriFactor hk hs
  suffices h : 32 * k < 2 ^ Nat.totient k by omega
  by_cases h169 : 169 ≤ k
  · have hsq := totient_sq_ge_odd hk
    set t := Nat.totient k
    have ht13 : 13 ≤ t := by nlinarith
    have hexp : ∀ n : ℕ, 13 ≤ n → 32 * n ^ 2 < 2 ^ n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ n hn ih =>
        rw [pow_succ 2 n]
        have : 32 * (n + 1) ^ 2 ≤ 64 * n ^ 2 := by nlinarith
        nlinarith
    have := hexp t ht13
    nlinarith
  · have hk210 : k < 210 := by omega
    have hcard := primeFactors_card_le_three_of_lt_210 (by omega) hk210
    have hodd_pf : ∀ p ∈ k.primeFactors, p ≠ 2 := by
      intro p hp h2
      subst h2
      have := Nat.dvd_of_mem_primeFactors hp
      rcases hk with ⟨j, rfl⟩; omega
    have hrat := prod_odd_prime_ratio_ge (fun p hp => Nat.prime_of_mem_primeFactors hp) hodd_pf hcard
    have htot_eq : (Nat.totient k : ℝ) = (k : ℝ) * ∏ p ∈ k.primeFactors, ((p - 1 : ℕ) : ℝ) / (p : ℝ) := by
      have hQ := Nat.totient_eq_mul_prod_factors k
      have hR := congr_arg (Rat.cast (K := ℝ)) hQ
      push_cast at hR
      rw [hR]
      congr 1
      apply Finset.prod_congr rfl
      intro p hp
      have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_le
      have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
      rw [Nat.cast_sub hp1, Nat.cast_one]
      field_simp
    have htot_ge : (16 / 35 : ℝ) * (k : ℝ) ≤ (Nat.totient k : ℝ) := by
      rw [htot_eq, mul_comm (16 / 35 : ℝ)]
      exact mul_le_mul_of_nonneg_left hrat (by positivity)
    have htot_ge13 : 13 ≤ Nat.totient k := by
      have hgt12 : (12 : ℝ) < (Nat.totient k : ℝ) := by
        have hk27R : (27 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk27
        linarith
      have : 12 < Nat.totient k := by exact_mod_cast hgt12
      omega
    have h2_13 : 8192 ≤ 2 ^ Nat.totient k := le_trans (by norm_num)
      (Nat.pow_le_pow_right (by norm_num) htot_ge13)
    omega

/-- For any odd prime `q ≥ 7`, `q < phiTwo q`. -/
private lemma lt_phiTwo_of_prime {q : ℕ} (hq : q.Prime) (hq7 : 7 ≤ q) : q < phiTwo q := by
  have : Fact q.Prime := ⟨hq⟩
  have h1 : (cyclotomic q ℤ).eval 2 = (2 : ℤ) ^ q - 1 := by
    have hmul := Polynomial.cyclotomic_prime_mul_X_sub_one ℤ q
    have hev := congr_arg (Polynomial.eval (2 : ℤ)) hmul
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_pow] at hev
    linarith
  have hcoe := phiTwo_coe hq.one_le
  have hpow : q + 1 < 2 ^ q := by
    have hexp : ∀ n : ℕ, 7 ≤ n → n + 1 < 2 ^ n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ n hn ih => rw [pow_succ]; omega
    exact hexp q hq7
  have h1' : (phiTwo q : ℤ) = (2 : ℤ) ^ q - 1 := by rw [hcoe, h1]
  have hpowZ : ((q + 1 : ℕ) : ℤ) < (2 : ℤ) ^ q := by exact_mod_cast hpow
  omega

/-- Helper: if `p` is an odd prime with `orderOf (2 : ZMod p) = m`, then `m ∣ p - 1`,
and if `m` is odd then `2 * m ∣ p - 1`. -/
private lemma orderOf_two_dvd_pred {m p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hord : orderOf (2 : ZMod p) = m) : m ∣ p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← hord]
  apply orderOf_dvd_of_pow_eq_one
  apply ZMod.pow_card_sub_one_eq_one
  intro h0
  have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
  have hle := Nat.le_of_dvd (by norm_num) hd
  have := hp.two_le
  omega

/-- Helper: for an odd prime `p` with `p % 8 = 1 ∨ p % 8 = 7`, `(2 : ZMod p) ^ ((p - 1) / 2) = 1`. -/
private lemma two_pow_half_eq_one_of_mod_eight {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hmod : p % 8 = 1 ∨ p % 8 = 7) : (2 : ZMod p) ^ ((p - 1) / 2) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨r, hr⟩ := (ZMod.exists_sq_eq_two_iff hp2).mpr hmod
  have hr_ne : r ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hr
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hr)
    have := Nat.le_of_dvd (by norm_num) hd
    have := hp.two_le
    omega
  have heven : 2 * ((p - 1) / 2) = p - 1 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · exact absurd rfl hp2
    · omega
  calc (2 : ZMod p) ^ ((p - 1) / 2)
      = (r ^ 2) ^ ((p - 1) / 2) := by rw [sq, ← hr]
    _ = r ^ (2 * ((p - 1) / 2)) := by rw [← pow_mul]
    _ = r ^ (p - 1) := by rw [heven]
    _ = 1 := ZMod.pow_card_sub_one_eq_one hr_ne

/-- Helper: for an odd prime `p` with `p % 8 = 3`, `(2 : ZMod p) ^ ((p - 1) / 2) ≠ 1`. -/
private lemma two_pow_half_ne_one_of_mod_eight_three {p : ℕ} (hp : p.Prime)
    (hmod : p % 8 = 3) : (2 : ZMod p) ^ ((p - 1) / 2) ≠ 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have hnsq : ¬ IsSquare (2 : ZMod p) := by
    rw [ZMod.exists_sq_eq_two_iff hp2]; omega
  intro h1
  apply hnsq
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by norm_num) hd
    omega
  rw [ZMod.euler_criterion p h2_ne]
  have hdiv : p / 2 = (p - 1) / 2 := by omega
  rwa [hdiv]

/-- Schinzel [Sc62]: for every `n > 12`, the greatest prime divisor of `2^n - 1` is `> 2n`. -/
theorem erdos_977.variants.schinzel :
    ∀ n : ℕ, 12 < n → 2 * n < Nat.maxPrimeFac (2 ^ n - 1) := by
  intro n hn
  have hne2n : 2 ^ n - 1 ≠ 0 := by
    have : 2 ≤ 2 ^ n := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (show 1 ≤ n by omega))
    omega
  -- Handle a primitive prime divisor of `2 ^ n - 1` when `n` is odd (`n ≥ 13`).
  have handle_odd : ∀ m : ℕ, Odd m → 3 ≤ m → m < phiTwo m →
      2 * m < Nat.maxPrimeFac (2 ^ m - 1) := by
    intro m hm hm3 hlt
    have hgt : Nat.maxPrimeFac m < phiTwo m :=
      lt_of_le_of_lt (Nat.maxPrimeFac_le_self (by omega)) hlt
    obtain ⟨p, hp, hp_dvd, hord⟩ := exists_primitive_prime_of_dvd_phiTwo hm3 (dvd_refl _) hgt
    have hp_pow : p ∣ 2 ^ m - 1 := hp_dvd.trans (phiTwo_dvd_two_pow_sub_one (by omega))
    have hp2 : p ≠ 2 := odd_of_prime_dvd_two_pow_sub_one hp (by omega) hp_pow
    have hm_dvd : m ∣ p - 1 := orderOf_two_dvd_pred hp hp2 hord
    have h2_dvd : 2 ∣ p - 1 := by
      rcases hp.eq_two_or_odd with rfl | hodd
      · exact absurd rfl hp2
      · omega
    have hcop : Nat.Coprime 2 m := by
      rw [Nat.prime_two.coprime_iff_not_dvd]; rcases hm with ⟨j, rfl⟩; omega
    have h2m_dvd : 2 * m ∣ p - 1 := hcop.mul_dvd_of_dvd_of_dvd h2_dvd hm_dvd
    have hp_gt : 2 * m < p := by
      have hpos : 0 < p - 1 := by have := hp.two_le; omega
      have hle := Nat.le_of_dvd hpos h2m_dvd
      omega
    have hne_m : 2 ^ m - 1 ≠ 0 := by
      have : 2 ≤ 2 ^ m := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (show 1 ≤ m by omega))
      omega
    exact lt_of_lt_of_le hp_gt (Nat.le_maxPrimeFac_loc hne_m hp hp_pow)
  -- Handle `n ≡ 0 (mod 8)` or `n ≡ 6 (mod 8)` once `n < phiTwo n`.
  have handle_mod8_06 : (n % 8 = 0 ∨ n % 8 = 6) → n < phiTwo n →
      2 * n < Nat.maxPrimeFac (2 ^ n - 1) := by
    intro hmod hlt
    have hgt : Nat.maxPrimeFac n < phiTwo n :=
      lt_of_le_of_lt (Nat.maxPrimeFac_le_self (by omega)) hlt
    obtain ⟨p, hp, hp_dvd, hord⟩ := exists_primitive_prime_of_dvd_phiTwo (by omega) (dvd_refl _) hgt
    have hp_pow : p ∣ 2 ^ n - 1 := hp_dvd.trans (phiTwo_dvd_two_pow_sub_one (by omega))
    have hp2 : p ≠ 2 := odd_of_prime_dvd_two_pow_sub_one hp (by omega) hp_pow
    have hn_dvd : n ∣ p - 1 := orderOf_two_dvd_pred hp hp2 hord
    rcases hn_dvd with ⟨c, hc⟩
    have hc_pos : 1 ≤ c := by
      by_contra h0; push Not at h0
      have : c = 0 := by omega
      rw [this, mul_zero] at hc
      have := hp.two_le; omega
    have hc_ne1 : c ≠ 1 := by
      intro hc1
      rw [hc1, mul_one] at hc
      have hp_eq : p = n + 1 := by omega
      have hp_mod : p % 8 = 1 ∨ p % 8 = 7 := by omega
      have hhalf := two_pow_half_eq_one_of_mod_eight hp hp2 hp_mod
      have hdvd_half : orderOf (2 : ZMod p) ∣ (p - 1) / 2 := orderOf_dvd_of_pow_eq_one hhalf
      rw [hord] at hdvd_half
      have hpos : 0 < (p - 1) / 2 := by omega
      have hle := Nat.le_of_dvd hpos hdvd_half
      omega
    have hp_gt : 2 * n < p := by
      have hc2 : 2 ≤ c := by omega
      have hp1 : 1 ≤ p := hp.one_le
      have hpeq : p = n * c + 1 := by omega
      nlinarith
    exact lt_of_lt_of_le hp_gt (Nat.le_maxPrimeFac_loc hne2n hp hp_pow)
  -- Handle `n ≡ 2 (mod 8)` (`n = 2 * m`, `m` odd) once `m < phiTwo m`.
  have handle_mod8_2 : n % 8 = 2 → n / 2 < phiTwo (n / 2) →
      2 * n < Nat.maxPrimeFac (2 ^ n - 1) := by
    intro hmod hlt
    set m := n / 2
    have hm_eq : 2 * m = n := by omega
    have hm_odd : Odd m := ⟨m / 2, by omega⟩
    have hm3 : 3 ≤ m := by omega
    have hgt : Nat.maxPrimeFac m < phiTwo m :=
      lt_of_le_of_lt (Nat.maxPrimeFac_le_self (by omega)) hlt
    obtain ⟨p, hp, hp_dvd, hord⟩ := exists_primitive_prime_of_dvd_phiTwo hm3 (dvd_refl _) hgt
    have hp_pow_m : p ∣ 2 ^ m - 1 := hp_dvd.trans (phiTwo_dvd_two_pow_sub_one (by omega))
    have hdiv_pow : 2 ^ m - 1 ∣ 2 ^ n - 1 := by
      rw [← hm_eq, mul_comm 2 m, pow_mul]
      have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
      refine ⟨2 ^ m + 1, ?_⟩
      have h2m : 1 ≤ (2 ^ m) ^ 2 := Nat.one_le_pow 2 (2 ^ m) (by positivity)
      zify [h1, h2m]
      ring
    have hp_pow : p ∣ 2 ^ n - 1 := hp_pow_m.trans hdiv_pow
    have hp2 : p ≠ 2 := odd_of_prime_dvd_two_pow_sub_one hp (by omega) hp_pow
    have hm_dvd : m ∣ p - 1 := orderOf_two_dvd_pred hp hp2 hord
    have h2_dvd : 2 ∣ p - 1 := by
      rcases hp.eq_two_or_odd with rfl | hodd
      · exact absurd rfl hp2
      · omega
    have hcop : Nat.Coprime 2 m := by
      rw [Nat.prime_two.coprime_iff_not_dvd]; rcases hm_odd with ⟨j, hj⟩; omega
    have hn_dvd : n ∣ p - 1 := by rw [← hm_eq]; exact hcop.mul_dvd_of_dvd_of_dvd h2_dvd hm_dvd
    rcases hn_dvd with ⟨c, hc⟩
    have hc_pos : 1 ≤ c := by
      by_contra h0; push Not at h0
      have : c = 0 := by omega
      rw [this, mul_zero] at hc
      have := hp.two_le; omega
    have hc_ne1 : c ≠ 1 := by
      intro hc1
      rw [hc1, mul_one] at hc
      have hp_eq : p = n + 1 := by omega
      have hp_mod3 : p % 8 = 3 := by omega
      have hne1 := two_pow_half_ne_one_of_mod_eight_three hp hp_mod3
      have h2m1 : (2 : ZMod p) ^ m = 1 := by rw [← hord, pow_orderOf_eq_one]
      have hhalf : (p - 1) / 2 = m := by omega
      rw [hhalf] at hne1
      exact hne1 h2m1
    have hp_gt : 2 * n < p := by
      have hc2 : 2 ≤ c := by omega
      have hp1 : 1 ≤ p := hp.one_le
      have hpeq : p = n * c + 1 := by omega
      nlinarith
    exact lt_of_lt_of_le hp_gt (Nat.le_maxPrimeFac_loc hne2n hp hp_pow)
  -- Case split on `n % 8`!
  by_cases hodd : n % 2 = 1
  · by_cases h34 : 34 ≤ n
    · exact handle_odd n ⟨n / 2, by omega⟩ (by omega) (lt_phiTwo_of_ge_34 h34)
    · -- Small odd `n ∈ {13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33}`.
      have hle33 : n ≤ 33 := by omega
      interval_cases n
      · exact handle_odd 13 ⟨6, rfl⟩ (by omega) (lt_phiTwo_of_prime (by norm_num) (by omega))
      · omega
      · exact witness_prime (by omega) (by norm_num : Nat.Prime 31) (by omega) (by decide)
      · omega
      · exact handle_odd 17 ⟨8, rfl⟩ (by omega) (lt_phiTwo_of_prime (by norm_num) (by omega))
      · omega
      · exact handle_odd 19 ⟨9, rfl⟩ (by omega) (lt_phiTwo_of_prime (by norm_num) (by omega))
      · omega
      · exact witness_prime (by omega) (by norm_num : Nat.Prime 127) (by omega) (by decide)
      · omega
      · exact handle_odd 23 ⟨11, rfl⟩ (by omega) (lt_phiTwo_of_prime (by norm_num) (by omega))
      · omega
      · exact witness_prime (by omega) (by norm_num : Nat.Prime 601) (by omega) (by decide)
      · omega
      · exact witness_prime (by omega) (by norm_num : Nat.Prime 73) (by omega) (by decide)
      · omega
      · exact handle_odd 29 ⟨14, rfl⟩ (by omega) (lt_phiTwo_of_prime (by norm_num) (by omega))
      · omega
      · exact handle_odd 31 ⟨15, rfl⟩ (by omega) (lt_phiTwo_of_prime (by norm_num) (by omega))
      · omega
      · exact witness_prime (by omega) (by norm_num : Nat.Prime 89) (by omega) (by decide)
  · by_cases hmod06 : n % 8 = 0 ∨ n % 8 = 6
    · by_cases h34 : 34 ≤ n
      · exact handle_mod8_06 hmod06 (lt_phiTwo_of_ge_34 h34)
      · have hle33 : n ≤ 33 := by omega
        interval_cases n <;> first
          | omega
          | exact witness_prime (by omega) (by norm_num : Nat.Prime 43) (by omega) (by decide)
          | exact witness_prime (by omega) (by norm_num : Nat.Prime 257) (by omega) (by decide)
          | exact witness_prime (by omega) (by norm_num : Nat.Prime 89) (by omega) (by decide)
          | exact witness_prime (by omega) (by norm_num : Nat.Prime 241) (by omega) (by decide)
          | exact witness_prime (by omega) (by norm_num : Nat.Prime 151) (by omega) (by decide)
    · by_cases hmod2 : n % 8 = 2
      · by_cases h68 : 68 ≤ n
        · exact handle_mod8_2 hmod2 (lt_phiTwo_of_ge_34 (by omega))
        · have hle67 : n ≤ 67 := by omega
          have hcases : n = 18 ∨ n = 26 ∨ n = 34 ∨ n = 42 ∨ n = 50 ∨ n = 58 ∨ n = 66 := by omega
          rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact witness_prime (by omega) (by norm_num : Nat.Prime 73) (by omega) (by decide)
          · exact handle_mod8_2 (by omega) (lt_phiTwo_of_prime (by norm_num) (by omega))
          · exact handle_mod8_2 (by omega) (lt_phiTwo_of_prime (by norm_num) (by omega))
          · exact witness_prime (by omega) (by norm_num : Nat.Prime 127) (by omega) (by decide)
          · exact witness_prime (by omega) (by norm_num : Nat.Prime 251) (by omega) (by decide)
          · exact handle_mod8_2 (by omega) (lt_phiTwo_of_prime (by norm_num) (by omega))
          · exact witness_prime (by omega) (by norm_num : Nat.Prime 683) (by omega) (by decide)
      · -- Remaining case: `n % 8 = 4`, so `n = 4 * k` with `k` odd and `k ≥ 5`!
        have hmod4 : n % 8 = 4 := by omega
        set k := n / 4
        have hk_eq : 4 * k = n := by omega
        have hk_odd : Odd k := ⟨k / 2, by omega⟩
        by_cases hk27 : 27 ≤ k
        · obtain ⟨hmul, hcop⟩ := auriFactor_mul_eq_phiTwo hk_odd
          have hmax_le_k : Nat.maxPrimeFac n ≤ k := by
            -- `maxPrimeFac (4 * k) = maxPrimeFac k ≤ k` since `k ≥ 27` is odd and has an odd prime factor `≥ 3 > 2`.
            have hlt1 : 1 < n := by omega
            have hlist : n.primeFactorsList ≠ [] := (Nat.primeFactorsList_ne_nil n).2 hlt1
            have hmem := List.getLast_mem hlist
            have hpr := Nat.prime_of_mem_primeFactorsList hmem
            have hd := Nat.dvd_of_mem_primeFactorsList hmem
            have heq_last : Nat.maxPrimeFac n = n.primeFactorsList.getLast hlist := by
              simp [Nat.maxPrimeFac, hlt1.ne', List.getLastI_eq_getLast?_getD,
                List.getLast?_eq_getLast_of_ne_nil hlist]
            rw [heq_last]
            by_cases h2 : n.primeFactorsList.getLast hlist = 2
            · omega
            · have hd' : n.primeFactorsList.getLast hlist ∣ 4 * k := by rwa [hk_eq]
              have hcop4 : Nat.Coprime (n.primeFactorsList.getLast hlist) 4 := by
                have hcop2 : Nat.Coprime (n.primeFactorsList.getLast hlist) 2 :=
                  (hpr.coprime_iff_not_dvd.mpr fun h =>
                    h2 ((Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).mp h))
                simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using hcop2.pow_right 2
              have hdk : n.primeFactorsList.getLast hlist ∣ k := hcop4.dvd_of_dvd_mul_left hd'
              exact Nat.le_of_dvd (by omega) hdk
          have hA_gt : Nat.maxPrimeFac n < auriFactor 1 k :=
            lt_of_le_of_lt hmax_le_k (four_mul_lt_auriFactor hk_odd hk27 (Or.inl rfl))
          have hB_gt : Nat.maxPrimeFac n < auriFactor (-1) k :=
            lt_of_le_of_lt hmax_le_k (four_mul_lt_auriFactor hk_odd hk27 (Or.inr rfl))
          have hA_dvd : auriFactor 1 k ∣ phiTwo n := by
            rw [← hk_eq, ← hmul]; exact dvd_mul_right _ _
          have hB_dvd : auriFactor (-1) k ∣ phiTwo n := by
            rw [← hk_eq, ← hmul]; exact dvd_mul_left _ _
          obtain ⟨p₁, hp₁, hp₁A, hord₁⟩ :=
            exists_primitive_prime_of_dvd_phiTwo (by omega) hA_dvd hA_gt
          obtain ⟨p₂, hp₂, hp₂B, hord₂⟩ :=
            exists_primitive_prime_of_dvd_phiTwo (by omega) hB_dvd hB_gt
          have hne_p : p₁ ≠ p₂ := by
            intro heq; subst heq
            have hd1 : p₁ ∣ Nat.gcd (auriFactor 1 k) (auriFactor (-1) k) := Nat.dvd_gcd hp₁A hp₂B
            rw [hcop.gcd_eq_one] at hd1
            exact hp₁.not_dvd_one hd1
          have hp₁_pow : p₁ ∣ 2 ^ n - 1 :=
            (hp₁A.trans hA_dvd).trans (phiTwo_dvd_two_pow_sub_one (by omega))
          have hp₂_pow : p₂ ∣ 2 ^ n - 1 :=
            (hp₂B.trans hB_dvd).trans (phiTwo_dvd_two_pow_sub_one (by omega))
          have hn_dvd₁ : n ∣ p₁ - 1 :=
            orderOf_two_dvd_pred hp₁ (odd_of_prime_dvd_two_pow_sub_one hp₁ (by omega) hp₁_pow) hord₁
          have hn_dvd₂ : n ∣ p₂ - 1 :=
            orderOf_two_dvd_pred hp₂ (odd_of_prime_dvd_two_pow_sub_one hp₂ (by omega) hp₂_pow) hord₂
          rcases hn_dvd₁ with ⟨c₁, hc₁⟩
          rcases hn_dvd₂ with ⟨c₂, hc₂⟩
          have hc₁_pos : 1 ≤ c₁ := by
            by_contra h0; push Not at h0; have : c₁ = 0 := by omega
            rw [this, mul_zero] at hc₁; have := hp₁.two_le; omega
          have hc₂_pos : 1 ≤ c₂ := by
            by_contra h0; push Not at h0; have : c₂ = 0 := by omega
            rw [this, mul_zero] at hc₂; have := hp₂.two_le; omega
          by_cases hc₁_1 : c₁ = 1
          · have hc₂_ge2 : 2 ≤ c₂ := by
              by_contra hlt2; push Not at hlt2
              have hc₂_1 : c₂ = 1 := by omega
              rw [hc₁_1, mul_one] at hc₁
              rw [hc₂_1, mul_one] at hc₂
              have := hp₁.two_le; have := hp₂.two_le
              exact hne_p (by omega)
            have hp₂_gt : 2 * n < p₂ := by
              have hp2_1 : 1 ≤ p₂ := hp₂.one_le
              have hp2_eq : p₂ = n * c₂ + 1 := by omega
              nlinarith
            exact lt_of_lt_of_le hp₂_gt (Nat.le_maxPrimeFac_loc hne2n hp₂ hp₂_pow)
          · have hp₁_gt : 2 * n < p₁ := by
              have hc1_2 : 2 ≤ c₁ := by omega
              have hp1_1 : 1 ≤ p₁ := hp₁.one_le
              have hp1_eq : p₁ = n * c₁ + 1 := by omega
              nlinarith
            exact lt_of_lt_of_le hp₁_gt (Nat.le_maxPrimeFac_loc hne2n hp₁ hp₁_pow)
        · have hcases : n = 20 ∨ n = 28 ∨ n = 36 ∨ n = 44 ∨ n = 52 ∨ n = 60 ∨
              n = 68 ∨ n = 76 ∨ n = 84 ∨ n = 92 ∨ n = 100 := by omega
          rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact witness_prime (by omega) (by norm_num : Nat.Prime 41) (by omega) (by decide)
          · exact witness_prime (by omega) (by norm_num : Nat.Prime 113) (by omega) (by decide)
          · exact witness_prime (by omega) (by norm_num : Nat.Prime 73) (by omega) (by decide)
          · exact witness_prime (by omega) (by norm_num : Nat.Prime 89) (by omega) (by decide)
          · exact witness_prime (by omega) (by norm_num : Nat.Prime 157) (by omega) (by decide)
          · exact witness_prime (by omega) (by norm_num : Nat.Prime 151) (by omega) (by decide)
          · exact witness_prime (by omega) (by norm_num : Nat.Prime 137) (by omega) (by decide)
          · exact witness_prime (by omega) (by norm_num : Nat.Prime 229) (by omega) (by decide)
          · exact witness_prime (by omega) (by norm_num : Nat.Prime 337) (by omega) (by decide)
          · exact witness_prime (by omega) (by norm_num : Nat.Prime 277) (by omega) (by decide)
          · exact witness_prime (by omega) (by norm_num : Nat.Prime 251) (by omega) (by decide)


end Erdos977
