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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.KummerPolynomial
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.NumberTheory.GaussSum
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Target 1 Layer A (H1a): Quadratic Subfields and Odd Radicals in Cyclotomic Fields

Establishes the two cyclotomic-field building blocks for Hooley's exact Kummer-degree formula:
1. `exists_sq_eq_in_cyclotomic_iff`: for squarefree `k ≥ 1` and squarefree `b₀ ∈ ℤ \ {0, 1}`,
   `√b₀ ∈ ℚ(ζ_k)` if and only if `b₀ ≡ 1 [ZMOD 4]` and `b₀.natAbs ∣ k` (proved via Gauss sums
   `gaussSum_sq` / `gaussSum_mulShift`, CRT on `(ZMod k_odd)ˣ`, and Galois fixed fields).
2. `not_pow_in_cyclotomic_of_odd_prime`: for an odd prime `p`, an integer `b` that is not a
   `p`-th power in `ℤ` remains a non-`p`-th power in every cyclotomic field `ℚ(ζ_k)` (proved via
   commutativity of `Gal(ℚ(ζ_k)/ℚ)`, `X_pow_sub_C_irreducible_of_prime`, and a real embedding).
-/

@[expose] public section

set_option autoImplicit false

open Polynomial
open scoped BigOperators

namespace ArtinLayerA

/-! ### Part 1: Reducing `ℚ(ζ_k)` to odd squarefree conductor `k_odd` -/

private lemma isCyclotomicExtension_odd_part {k : ℕ} (hk : Squarefree k)
    {F : Type*} [Field F] [Algebra ℚ F] [IsCyclotomicExtension {k} ℚ F] :
    IsCyclotomicExtension {if 2 ∣ k then k / 2 else k} ℚ F := by
  by_cases h2k : 2 ∣ k
  · simp only [h2k, ↓reduceIte]
    set m := k / 2
    have hkm : 2 * m = k := Nat.mul_div_cancel' h2k
    have hk0 : k ≠ 0 := hk.ne_zero
    have hm0 : m ≠ 0 := by omega
    have hm_odd : Odd m := by
      rw [Nat.odd_iff]
      by_contra h
      have h2m : 2 ∣ m := by omega
      have h4k : 2 * 2 ∣ k := by rw [← hkm]; exact mul_dvd_mul_left 2 h2m
      exact (by decide : ¬IsUnit (2 : ℕ)) (hk 2 h4k)
    have : NeZero k := ⟨hk0⟩
    have : NeZero m := ⟨hm0⟩
    have hζ := IsCyclotomicExtension.zeta_spec k ℚ F
    set ζ := IsCyclotomicExtension.zeta k ℚ F
    have hζm_sq : (ζ ^ m) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, hkm, hζ.pow_eq_one]
    have hζm_ne1 : ζ ^ m ≠ 1 := hζ.pow_ne_one_of_pos_of_lt hm0 (by omega)
    have hζm_eq : ζ ^ m = -1 := by
      have hfac : (ζ ^ m - 1) * (ζ ^ m + 1) = 0 := by linear_combination hζm_sq
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact False.elim (hζm_ne1 (sub_eq_zero.mp h1))
      · exact eq_neg_of_add_eq_zero_left h2
    have hneg_pow : (-ζ) ^ m = 1 := by
      rw [neg_eq_neg_one_mul, mul_pow, hm_odd.neg_one_pow, hζm_eq]; ring
    have hneg_prim : IsPrimitiveRoot (-ζ) m := by
      rw [IsPrimitiveRoot.iff_def]
      refine ⟨hneg_pow, fun l hl => ?_⟩
      have h2l : ζ ^ (2 * l) = 1 := by
        calc ζ ^ (2 * l) = (ζ ^ l) ^ 2 := by rw [← pow_mul, mul_comm]
          _ = ((-1 : F) ^ l) ^ 2 * (ζ ^ l) ^ 2 := by
              have : ((-1 : F) ^ l) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
              rw [this, one_mul]
          _ = ((-ζ) ^ l) ^ 2 := by rw [← mul_pow, ← mul_pow, neg_one_mul]
          _ = 1 := by rw [hl, one_pow]
      have hk_dvd : k ∣ 2 * l := hζ.dvd_of_pow_eq_one (2 * l) h2l
      rw [← hkm] at hk_dvd
      exact (mul_dvd_mul_iff_left (by norm_num : (2 : ℕ) ≠ 0)).mp hk_dvd
    rw [IsCyclotomicExtension.iff_singleton]
    refine ⟨⟨-ζ, hneg_prim⟩, fun x => ?_⟩
    have hx := (IsCyclotomicExtension.iff_singleton (n := k) (A := ℚ) (B := F)).mp inferInstance
    have hsub : Algebra.adjoin ℚ {r : F | r ^ k = 1} ≤ Algebra.adjoin ℚ {r : F | r ^ m = 1} := by
      rw [Algebra.adjoin_le_iff]
      intro r hr
      obtain ⟨j, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hr
      have hζ_mem : ζ ∈ Algebra.adjoin ℚ {r : F | r ^ m = 1} := by
        have h1 : -ζ ∈ Algebra.adjoin ℚ {r : F | r ^ m = 1} := Algebra.subset_adjoin hneg_pow
        simpa using neg_mem h1
      exact pow_mem hζ_mem j
    exact hsub (hx.2 x)
  · simp only [h2k, ↓reduceIte]
    infer_instance

/-! ### Part 2: Signed odd primes `p* ≡ 1 (mod 4)` and Gauss sums in `ℚ(ζ_k)` -/

private def pStar (p : ℕ) : ℤ :=
  if p % 4 = 1 then (p : ℤ) else -(p : ℤ)

private lemma pStar_modeq_one {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    pStar p ≡ 1 [ZMOD 4] := by
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  unfold pStar
  rw [Int.ModEq]
  split_ifs with h1 <;> omega

private lemma pStar_natAbs (p : ℕ) : (pStar p).natAbs = p := by
  unfold pStar
  split_ifs <;> simp

private lemma int_natAbs_prod {α : Type*} (s : Finset α) (f : α → ℤ) :
    (∏ a ∈ s, f a).natAbs = ∏ a ∈ s, (f a).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has, Int.natAbs_mul, ih]

private noncomputable def legVal (p n : ℕ) : ℤ :=
  if hp : p.Prime then
    letI : Fact p.Prime := ⟨hp⟩
    quadraticChar (ZMod p) (n : ZMod p)
  else 1

private lemma legVal_of_prime {p : ℕ} [hp : Fact p.Prime] (n : ℕ) :
    legVal p n = quadraticChar (ZMod p) (n : ZMod p) := by
  simp [legVal, hp.out]

private lemma legVal_mod {p n m : ℕ} (hmod : n ≡ m [MOD p]) : legVal p n = legVal p m := by
  by_cases hp : p.Prime
  · have : Fact p.Prime := ⟨hp⟩
    rw [legVal_of_prime n, legVal_of_prime m, (ZMod.natCast_eq_natCast_iff n m p).mpr hmod]
  · simp [legVal, hp]

private lemma quadraticChar_zmod_neg_one {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    quadraticChar (ZMod p) (-1) = if p % 4 = 1 then 1 else -1 := by
  have hrc : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hp2
  rw [quadraticChar_neg_one hrc, ZMod.card, ZMod.χ₄_nat_eq_if_mod_four]
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.out.odd_of_ne_two hp2)
  have hne0 : p % 2 ≠ 0 := by omega
  simp only [hne0, ↓reduceIte]

private lemma pow_eq_pow_of_modEq {F : Type*} [Monoid F] {ζ : F} {p a b : ℕ}
    (hζp : ζ ^ p = 1) (hmod : a ≡ b [MOD p]) : ζ ^ a = ζ ^ b := by
  have hrem : ∀ n : ℕ, ζ ^ n = ζ ^ (n % p) := fun n => by
    conv_lhs => rw [← Nat.div_add_mod n p]
    rw [pow_add, pow_mul, hζp, one_pow, one_mul]
  rw [hrem a, hrem b, hmod]

private lemma exists_gauss_elt {k p : ℕ} [NeZero k] (hp : p.Prime) (hp2 : p ≠ 2) (hpk : p ∣ k)
    {F : Type*} [Field F] [Algebra ℚ F] [IsCyclotomicExtension {k} ℚ F]
    (hk_pos : 0 < k) :
    ∃ g : F, g ^ 2 = (pStar p : F) ∧
      ∀ σ : F ≃ₐ[ℚ] F,
        let a : (ZMod k)ˣ :=
          IsCyclotomicExtension.autEquivPow F (cyclotomic.irreducible_rat hk_pos) σ
        σ g = ((legVal p (a : ZMod k).val : ℤ) : F) * g := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ F).injective
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hζ := IsCyclotomicExtension.zeta_spec k ℚ F
  set ζ := IsCyclotomicExtension.zeta k ℚ F
  set ζp : F := ζ ^ (k / p)
  have hζp : IsPrimitiveRoot ζp p := by
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨by simp only [ζp, ← pow_mul, Nat.div_mul_cancel hpk, hζ.pow_eq_one], fun l hl => ?_⟩
    simp only [ζp, ← pow_mul] at hl
    have hk_dvd : k ∣ (k / p) * l := hζ.dvd_of_pow_eq_one _ hl
    have hmul : (k / p) * p = k := Nat.div_mul_cancel hpk
    conv_lhs at hk_dvd => rw [← hmul]
    have hkp0 : k / p ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hk_pos hpk) hp.pos).ne'
    exact (mul_dvd_mul_iff_left hkp0).mp hk_dvd
  let χ : MulChar (ZMod p) F :=
    MulChar.ringHomComp (quadraticChar (ZMod p)) (Int.castRingHom F)
  let ψ : AddChar (ZMod p) F := AddChar.zmodChar p hζp.pow_eq_one
  refine ⟨gaussSum χ ψ, ?_, ?_⟩
  · have hχ_ne : χ ≠ 1 := by
      have hrc : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
      obtain ⟨x, hx⟩ := FiniteField.exists_nonsquare hrc
      have hq : quadraticChar (ZMod p) x = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr hx
      intro h1
      have hval := congr_fun (congr_arg DFunLike.coe h1) x
      have hx0 : x ≠ 0 := by
        rintro rfl
        exact hx ⟨0, by simp⟩
      have hunit : IsUnit x := isUnit_iff_ne_zero.mpr hx0
      simp only [χ, MulChar.ringHomComp_apply, hq, map_neg, map_one,
        MulChar.one_apply hunit] at hval
      have : (2 : F) = 0 := by linear_combination -hval
      exact two_ne_zero this
    have hχ_quad : χ.IsQuadratic := by
      intro x
      simp only [χ, MulChar.ringHomComp_apply]
      rcases quadraticChar_isQuadratic (F := ZMod p) x with h | h | h <;> simp [h]
    have hψ_prim : ψ.IsPrimitive := AddChar.zmodChar_primitive_of_primitive_root p hζp
    rw [gaussSum_sq hχ_ne hχ_quad hψ_prim]
    simp only [χ, MulChar.ringHomComp_apply, ZMod.card, eq_intCast]
    rw [quadraticChar_zmod_neg_one hp2]
    unfold pStar
    split_ifs <;> simp
  · intro σ
    set e := IsCyclotomicExtension.autEquivPow F (cyclotomic.irreducible_rat hk_pos)
    set a : (ZMod k)ˣ := e σ
    let u : (ZMod p)ˣ := Units.map (ZMod.castHom hpk (ZMod p)).toMonoidHom a
    have hσζ : σ ζ = ζ ^ (a : ZMod k).val := by
      have hspec := hζ.autToPow_spec ℚ σ
      simp [e, a]
    have hcast_u : (u : ZMod p) = ((a : ZMod k).val : ZMod p) := by
      change ZMod.castHom hpk (ZMod p) (a : ZMod k) = ((a : ZMod k).val : ZMod p)
      rw [← map_natCast (ZMod.castHom hpk (ZMod p)), ZMod.natCast_zmod_val]
    have hσζp : σ ζp = ζp ^ (u : ZMod p).val := by
      have h1 : σ ζp = ζp ^ (a : ZMod k).val := by
        simp only [ζp, map_pow, hσζ, ← pow_mul, mul_comm]
      rw [h1]
      have hmod : (a : ZMod k).val ≡ (u : ZMod p).val [MOD p] := by
        rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, hcast_u]
      exact pow_eq_pow_of_modEq hζp.pow_eq_one hmod
    have hσψ : ∀ x : ZMod p, σ (ψ x) = AddChar.mulShift ψ (u : ZMod p) x := by
      intro x
      simp only [ψ, AddChar.mulShift_apply, AddChar.zmodChar_apply, map_pow, hσζp, ← pow_mul]
      have hmod : (u : ZMod p).val * x.val ≡ ((u : ZMod p) * x).val [MOD p] := by
        rw [← ZMod.natCast_eq_natCast_iff]
        simp
      exact pow_eq_pow_of_modEq hζp.pow_eq_one hmod
    have hmap : σ (gaussSum χ ψ) = gaussSum χ (AddChar.mulShift ψ (u : ZMod p)) := by
      simp only [gaussSum, map_sum, map_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hσψ x]
      simp only [χ, MulChar.ringHomComp_apply, eq_intCast, map_intCast]
    rw [hmap, gaussSum_mulShift_eq χ ψ u]
    have hinv : χ⁻¹ (u : ZMod p) = χ (u : ZMod p) := by
      have hq : χ.IsQuadratic := by
        intro x
        simp only [χ, MulChar.ringHomComp_apply]
        rcases quadraticChar_isQuadratic (F := ZMod p) x with h | h | h <;> simp [h]
      rw [hq.inv]
    rw [hinv]
    simp only [χ, MulChar.ringHomComp_apply, hcast_u, legVal_of_prime, eq_intCast]

private lemma exists_gauss_prod {k : ℕ} [NeZero k] (hk_odd : Odd k) (hk_pos : 0 < k)
    {F : Type*} [Field F] [Algebra ℚ F] [IsCyclotomicExtension {k} ℚ F]
    (S : Finset ℕ) (hS : S ⊆ k.primeFactors) :
    ∃ γ : F, γ ^ 2 = ((∏ p ∈ S, pStar p : ℤ) : F) ∧
      ∀ σ : F ≃ₐ[ℚ] F,
        let a : (ZMod k)ˣ :=
          IsCyclotomicExtension.autEquivPow F (cyclotomic.irreducible_rat hk_pos) σ
        σ γ = ((∏ p ∈ S, legVal p (a : ZMod k).val : ℤ) : F) * γ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨1, by simp, fun σ => by simp⟩
  | @insert p S hpS ih =>
    have hp_mem : p ∈ k.primeFactors := hS (Finset.mem_insert_self p S)
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hpk : p ∣ k := Nat.dvd_of_mem_primeFactors hp_mem
    have hp2 : p ≠ 2 := by
      rintro rfl
      rcases hk_odd with ⟨t, ht⟩
      rcases hpk with ⟨r, hr⟩
      omega
    obtain ⟨g, hg_sq, hg_act⟩ := exists_gauss_elt (F := F) hp hp2 hpk hk_pos
    obtain ⟨γ, hγ_sq, hγ_act⟩ := ih (fun q hq => hS (Finset.mem_insert_of_mem hq))
    refine ⟨g * γ, ?_, ?_⟩
    · rw [mul_pow, hg_sq, hγ_sq, Finset.prod_insert hpS, Int.cast_mul]
    · intro σ
      dsimp only
      rw [map_mul, hg_act σ, hγ_act σ, Finset.prod_insert hpS, Int.cast_mul]
      ring

/-! ### Part 3: Classification of quadratic characters on `(ZMod k)ˣ` for odd squarefree `k` -/

private lemma hom_zmod_prime_units_eq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (φ : (ZMod p)ˣ →* ℤˣ) :
    (∀ u : (ZMod p)ˣ, (φ u : ℤ) = 1) ∨
      (∀ u : (ZMod p)ˣ, (φ u : ℤ) = legVal p (u : ZMod p).val) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  rcases Int.units_eq_one_or (φ g) with h1 | hneg
  · left
    intro u
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg u)
    rw [map_zpow, h1, one_zpow, Units.val_one]
  · right
    have hg_nsq : ¬IsSquare (g : ZMod p) := by
      rintro ⟨r, hr⟩
      have hr0 : r ≠ 0 := by
        rintro rfl
        simp at hr
      let ru : (ZMod p)ˣ := Units.mk0 r hr0
      have hru : ru ^ 2 = g := Units.ext (by simpa [sq, ru] using hr.symm)
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hg ru)
      have hpow : g ^ (2 * m - 1) = 1 := by
        have h1 : g ^ (2 * m) = g := by
          rw [mul_comm, zpow_mul, hm, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, hru]
        rw [zpow_sub_one, h1, mul_inv_cancel]
      have hord : (orderOf g : ℤ) ∣ 2 * m - 1 := orderOf_dvd_iff_zpow_eq_one.mpr hpow
      have hcard : orderOf g = p - 1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
      have heven : 2 ∣ p - 1 := (hp.even_sub_one hp2).two_dvd
      have h2_dvd : (2 : ℤ) ∣ 2 * m - 1 := dvd_trans (by exact_mod_cast heven) (hcard ▸ hord)
      omega
    have hqg : quadraticChar (ZMod p) (g : ZMod p) = -1 :=
      quadraticChar_neg_one_iff_not_isSquare.mpr hg_nsq
    intro u
    rw [legVal_of_prime, ZMod.natCast_zmod_val]
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg u)
    rw [map_zpow, hneg]
    have hq_pow : quadraticChar (ZMod p) ((g ^ n : (ZMod p)ˣ) : ZMod p) =
        (((-1 : ℤˣ) ^ n : ℤˣ) : ℤ) := by
      cases n with
      | ofNat m =>
        change quadraticChar (ZMod p) ((g ^ (m : ℤ) : (ZMod p)ˣ) : ZMod p) =
          (((-1 : ℤˣ) ^ (m : ℤ) : ℤˣ) : ℤ)
        rw [zpow_natCast, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
          Units.val_neg, Units.val_one, map_pow, hqg]
      | negSucc m =>
        rw [zpow_negSucc, zpow_negSucc]
        have hpos : quadraticChar (ZMod p) ((g ^ (m + 1) : (ZMod p)ˣ) : ZMod p) =
            (-1 : ℤ) ^ (m + 1) := by
          rw [Units.val_pow_eq_pow_val, map_pow, hqg]
        have hmul : quadraticChar (ZMod p) (((g ^ (m + 1))⁻¹ : (ZMod p)ˣ) : ZMod p) *
            quadraticChar (ZMod p) ((g ^ (m + 1) : (ZMod p)ˣ) : ZMod p) = 1 := by
          rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
        rw [hpos] at hmul
        have hsq : ((-1 : ℤ) ^ (m + 1)) * ((-1 : ℤ) ^ (m + 1)) = 1 := by
          rw [← mul_pow]; simp
        have hres : quadraticChar (ZMod p) (((g ^ (m + 1))⁻¹ : (ZMod p)ˣ) : ZMod p) =
            (-1 : ℤ) ^ (m + 1) := by
          have := congr_arg (· * (-1 : ℤ) ^ (m + 1)) hmul
          simpa [mul_assoc, hsq] using this
        rw [hres]
        have hinv : ((-1 : ℤˣ) ^ (m + 1))⁻¹ = (-1 : ℤˣ) ^ (m + 1) := by
          rw [inv_eq_iff_mul_eq_one, ← mul_pow]
          simp
        rw [hinv, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
    exact hq_pow.symm

private lemma exists_subset_hom_zmod_units (k : ℕ) (hk_sq : Squarefree k) (hk_odd : Odd k)
    (φ : (ZMod k)ˣ →* ℤˣ) :
    ∃ S : Finset ℕ, S ⊆ k.primeFactors ∧
      ∀ a : (ZMod k)ˣ, (φ a : ℤ) = ∏ p ∈ S, legVal p (a : ZMod k).val := by
  induction k using Nat.strongRecOn with
  | _ n ih =>
    by_cases hn1 : n = 1
    · subst hn1
      refine ⟨∅, Finset.empty_subset _, fun a => ?_⟩
      have ha1 : a = 1 := Subsingleton.elim a 1
      subst ha1
      simp
    · have hn0 : n ≠ 0 := hk_sq.ne_zero
      obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn1
      have hp2 : p ≠ 2 := by
        rintro rfl
        rcases hk_odd with ⟨t, ht⟩
        rcases hpn with ⟨r, hr⟩
        omega
      obtain ⟨m, rfl⟩ := hpn
      have hm_sq : Squarefree m := hk_sq.squarefree_of_dvd (dvd_mul_left m p)
      have hm_lt : m < p * m := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm_sq.ne_zero) hp.one_lt
      have hm_odd : Odd m := (Nat.odd_mul.mp hk_odd).2
      have hcop : p.Coprime m := (Nat.squarefree_mul_iff.mp hk_sq).1
      let eR : ZMod (p * m) ≃+* ZMod p × ZMod m := ZMod.chineseRemainder hcop
      let eU : (ZMod (p * m))ˣ ≃* (ZMod p)ˣ × (ZMod m)ˣ :=
        (Units.mapEquiv eR.toMulEquiv).trans MulEquiv.prodUnits
      let φ₁ : (ZMod p)ˣ →* ℤˣ :=
        φ.comp (eU.symm.toMonoidHom.comp (MonoidHom.inl (ZMod p)ˣ (ZMod m)ˣ))
      let φ₂ : (ZMod m)ˣ →* ℤˣ :=
        φ.comp (eU.symm.toMonoidHom.comp (MonoidHom.inr (ZMod p)ˣ (ZMod m)ˣ))
      obtain ⟨S', hS'_sub, hS'_eq⟩ := ih m hm_lt hm_sq hm_odd φ₂
      have hS'_sub_n : S' ⊆ (p * m).primeFactors :=
        hS'_sub.trans (Nat.primeFactors_mono (dvd_mul_left m p) hn0)
      have hp_not_S' : p ∉ S' := by
        intro hpS'
        have hpm_dvd : p ∣ m := Nat.dvd_of_mem_primeFactors (hS'_sub hpS')
        exact (hp.coprime_iff_not_dvd.mp hcop) hpm_dvd
      have hsplit : ∀ a : (ZMod (p * m))ˣ, (φ a : ℤ) = (φ₁ (eU a).1 : ℤ) * (φ₂ (eU a).2 : ℤ) := by
        intro a
        have ha_eq : a = eU.symm ((eU a).1, 1) * eU.symm (1, (eU a).2) := by
          rw [← map_mul]
          simp
        conv_lhs => rw [ha_eq, map_mul, Units.val_mul]
        rfl
      have hfst_mod : ∀ a : (ZMod (p * m))ˣ,
          ((eU a).1 : ZMod p).val ≡ (a : ZMod (p * m)).val [MOD p] := by
        intro a
        have : NeZero (p * m) := ⟨hn0⟩
        have : NeZero p := ⟨hp.ne_zero⟩
        rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
        have h1 : ((eU a).1 : ZMod p) = (eR (a : ZMod (p * m))).1 := rfl
        rw [h1]
        have hcast : (a : ZMod (p * m)) = ((a : ZMod (p * m)).val : ZMod (p * m)) :=
          (ZMod.natCast_zmod_val _).symm
        conv_lhs => rw [hcast]
        rw [map_natCast]
        rfl
      have hsnd_mod : ∀ a : (ZMod (p * m))ˣ, ∀ q ∈ S',
          ((eU a).2 : ZMod m).val ≡ (a : ZMod (p * m)).val [MOD q] := by
        intro a q hq
        have hqm : q ∣ m := Nat.dvd_of_mem_primeFactors (hS'_sub hq)
        have hm0 : m ≠ 0 := hm_sq.ne_zero
        have : NeZero (p * m) := ⟨hn0⟩
        have : NeZero m := ⟨hm0⟩
        have h1 : ((eU a).2 : ZMod m) = (eR (a : ZMod (p * m))).2 := rfl
        have hcast : ((eU a).2 : ZMod m) = ((a : ZMod (p * m)).val : ZMod m) := by
          rw [h1]
          have ha_c : (a : ZMod (p * m)) = ((a : ZMod (p * m)).val : ZMod (p * m)) :=
            (ZMod.natCast_zmod_val _).symm
          conv_lhs => rw [ha_c]
          rw [map_natCast]
          rfl
        have hmod_m : ((eU a).2 : ZMod m).val ≡ (a : ZMod (p * m)).val [MOD m] := by
          rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, hcast]
        exact hmod_m.of_dvd hqm
      rcases hom_zmod_prime_units_eq hp hp2 φ₁ with htriv | hquad
      · refine ⟨S', hS'_sub_n, fun a => ?_⟩
        rw [hsplit a, htriv (eU a).1, one_mul, hS'_eq (eU a).2]
        exact Finset.prod_congr rfl fun q hq => legVal_mod (hsnd_mod a q hq)
      · refine ⟨insert p S', Finset.insert_subset_iff.mpr
            ⟨Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_right p m, hn0⟩, hS'_sub_n⟩, fun a => ?_⟩
        rw [Finset.prod_insert hp_not_S', hsplit a, hquad (eU a).1, hS'_eq (eU a).2,
          legVal_mod (hfst_mod a)]
        congr 1
        exact Finset.prod_congr rfl fun q hq => legVal_mod (hsnd_mod a q hq)

/-! ### Part 4: Exact quadratic-subfield theorem `exists_sq_eq_in_cyclotomic_iff` -/

private lemma eq_of_squarefree_mul_sq {a b : ℤ} (ha : Squarefree a) (hb : Squarefree b)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) {q : ℚ} (hq : (a : ℚ) = q ^ 2 * (b : ℚ)) :
    a = b := by
  have hu : a * (q.den : ℤ) ^ 2 = b * q.num ^ 2 := by
    set u : ℤ := q.num
    set d : ℕ := q.den
    have hq_eq : q = (u : ℚ) / (d : ℚ) := (Rat.num_div_den q).symm
    have hden0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hQ : (a : ℚ) * (d : ℚ) ^ 2 = (b : ℚ) * (u : ℚ) ^ 2 := by
      rw [hq, hq_eq, div_pow]
      field_simp
    exact Int.cast_injective (α := ℚ) (by push_cast; exact hQ)
  have hqnum0 : q.num ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num), mul_zero] at hu
    rcases mul_eq_zero.mp hu with h1 | h2
    · exact ha0 h1
    · exact q.den_nz (by exact_mod_cast eq_zero_of_pow_eq_zero h2)
  have hnat : a.natAbs * q.den ^ 2 = b.natAbs * q.num.natAbs ^ 2 := by
    have h := congr_arg Int.natAbs hu
    simpa [Int.natAbs_mul, Int.natAbs_pow] using h
  have hab_abs : a.natAbs = b.natAbs := by
    have ha_sqN : Squarefree a.natAbs := Int.squarefree_natAbs.mpr ha
    have hb_sqN : Squarefree b.natAbs := Int.squarefree_natAbs.mpr hb
    have haN0 : a.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr ha0
    have hbN0 : b.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hb0
    have hqN0 : q.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hqnum0
    refine Nat.eq_of_factorization_eq haN0 hbN0 fun p => ?_
    have hfac := congr_arg (fun t => t.factorization p) hnat
    rw [Nat.factorization_mul haN0 (pow_ne_zero 2 q.den_nz),
      Nat.factorization_mul hbN0 (pow_ne_zero 2 hqN0),
      Finsupp.add_apply, Finsupp.add_apply, Nat.factorization_pow, Nat.factorization_pow,
      Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul] at hfac
    have hle1 : ∀ m : ℕ, Squarefree m → m.factorization p ≤ 1 := fun m hm => by
      by_cases hpp : p.Prime
      · by_contra hgt; push Not at hgt
        have h2 : p ^ 2 ∣ m := (hpp.pow_dvd_iff_le_factorization hm.ne_zero).mpr hgt
        rw [sq] at h2
        exact hpp.not_isUnit (hm p h2)
      · rw [Nat.factorization_eq_zero_of_not_prime m hpp]; omega
    have ha1 := hle1 a.natAbs ha_sqN
    have hb1 := hle1 b.natAbs hb_sqN
    omega
  have hsign : (0 < a ∧ 0 < b) ∨ (a < 0 ∧ b < 0) := by
    have hden_pos : (0 : ℤ) < (q.den : ℤ) ^ 2 := pow_pos (by exact_mod_cast q.den_pos) 2
    have hnum_pos : (0 : ℤ) < q.num ^ 2 := sq_pos_of_ne_zero hqnum0
    rcases lt_or_gt_of_ne ha0 with ha_neg | ha_pos
    · right
      refine ⟨ha_neg, ?_⟩
      by_contra hb_nn; push Not at hb_nn
      have : 0 < b := lt_of_le_of_ne hb_nn hb0.symm
      nlinarith
    · left
      refine ⟨ha_pos, ?_⟩
      by_contra hb_np; push Not at hb_np
      have : b < 0 := lt_of_le_of_ne hb_np hb0
      nlinarith
  rcases hsign with ⟨ha_pos, hb_pos⟩ | ⟨ha_neg, hb_neg⟩
  · omega
  · omega

/-- **Quadratic subfields of squarefree cyclotomic fields**: for squarefree `k ≥ 1` and
squarefree `b₀ ∈ ℤ \ {0}`, `√b₀ ∈ ℚ(ζ_k)` iff `b₀ ≡ 1 [ZMOD 4]` and `b₀.natAbs ∣ k`. -/
theorem exists_sq_eq_in_cyclotomic_iff {k : ℕ} (hk : Squarefree k)
    {F : Type*} [Field F] [Algebra ℚ F] [IsCyclotomicExtension {k} ℚ F]
    {b₀ : ℤ} (hb₀_sq : Squarefree b₀) (hb₀_ne0 : b₀ ≠ 0) :
    (∃ y : F, y ^ 2 = (b₀ : F)) ↔ b₀ ≡ 1 [ZMOD 4] ∧ b₀.natAbs ∣ k := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ F).injective
  set m := if 2 ∣ k then k / 2 else k
  have : IsCyclotomicExtension {m} ℚ F := isCyclotomicExtension_odd_part hk
  have hm_dvd_k : m ∣ k := by
    dsimp only [m]
    split_ifs with h2k
    · exact Nat.div_dvd_of_dvd h2k
    · exact dvd_rfl
  have hm_sq : Squarefree m := hk.squarefree_of_dvd hm_dvd_k
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm_sq.ne_zero
  have : NeZero m := ⟨hm_pos.ne'⟩
  have hm_odd : Odd m := by
    dsimp only [m]
    split_ifs with h2k
    · rw [Nat.odd_iff]
      by_contra h
      have h2m : 2 ∣ k / 2 := by omega
      have h4k : 2 * 2 ∣ k := by rw [← Nat.mul_div_cancel' h2k]; exact mul_dvd_mul_left 2 h2m
      exact (by decide : ¬IsUnit (2 : ℕ)) (hk 2 h4k)
    · rw [Nat.odd_iff]; omega
  have hdvd_iff : b₀ ≡ 1 [ZMOD 4] → (b₀.natAbs ∣ k ↔ b₀.natAbs ∣ m) := fun hmod => by
    constructor
    · intro hd
      dsimp only [m]
      split_ifs with h2k
      · have hodd_b : Odd b₀.natAbs := by
          rw [Int.ModEq] at hmod
          rw [Nat.odd_iff]
          omega
        have hcop2 : Nat.Coprime b₀.natAbs 2 :=
          Nat.coprime_two_right.mpr hodd_b
        rw [← Nat.mul_div_cancel' h2k] at hd
        exact hcop2.dvd_of_dvd_mul_left hd
      · exact hd
    · intro hd; exact dvd_trans hd hm_dvd_k
  constructor
  · rintro ⟨y, hy⟩
    have hy0 : y ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by norm_num)] at hy
      exact hb₀_ne0 (Int.cast_eq_zero.mp hy.symm)
    have hσ_pm : ∀ σ : F ≃ₐ[ℚ] F, σ y = y ∨ σ y = -y := by
      intro σ
      have hsq : (σ y) ^ 2 = y ^ 2 := by rw [← map_pow, hy, map_intCast]
      have hfac : (σ y - y) * (σ y + y) = 0 := by linear_combination hsq
      rcases mul_eq_zero.mp hfac with h1 | h2
      · left; exact sub_eq_zero.mp h1
      · right; exact eq_neg_of_add_eq_zero_left h2
    have hne_neg : -y ≠ y := fun h => hy0 (by
      have : (2 : F) * y = 0 := by linear_combination -h
      exact (mul_eq_zero.mp this).resolve_left two_ne_zero)
    let χ : (F ≃ₐ[ℚ] F) →* ℤˣ := by
      classical
      refine {
        toFun := fun σ => if σ y = y then 1 else -1
        map_one' := by simp
        map_mul' := fun σ τ => ?_
      }
      rcases hσ_pm σ with hσ | hσ <;> rcases hσ_pm τ with hτ | hτ
      · have : (σ * τ) y = y := by simp [AlgEquiv.mul_apply, hτ, hσ]
        simp [hσ, hτ, this]
      · have : (σ * τ) y = -y := by simp [AlgEquiv.mul_apply, hτ, hσ]
        simp [hσ, hτ, hne_neg, this]
      · have : (σ * τ) y = -y := by simp [AlgEquiv.mul_apply, hτ, hσ]
        simp [hσ, hτ, hne_neg, this]
      · have : (σ * τ) y = y := by simp [AlgEquiv.mul_apply, hτ, hσ]
        simp [hσ, hτ, hne_neg, this]
    have hχ_act : ∀ σ : F ≃ₐ[ℚ] F, σ y = ((χ σ : ℤ) : F) * y := by
      intro σ
      dsimp only [χ, MonoidHom.coe_mk, OneHom.coe_mk]
      rcases hσ_pm σ with hσ | hσ
      · simp [hσ]
      · simp [hσ, hne_neg]
    set e := IsCyclotomicExtension.autEquivPow F (cyclotomic.irreducible_rat hm_pos)
    obtain ⟨S, hS_sub, hS_eq⟩ := exists_subset_hom_zmod_units m hm_sq hm_odd (χ.comp e.symm)
    obtain ⟨γ, hγ_sq, hγ_act⟩ := exists_gauss_prod (F := F) hm_odd hm_pos S hS_sub
    set dS : ℤ := ∏ p ∈ S, pStar p
    have hdS_ne0 : dS ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
      have hpp := Nat.prime_of_mem_primeFactors (hS_sub hp)
      unfold pStar
      split_ifs
      · exact Nat.cast_ne_zero.mpr hpp.ne_zero
      · exact neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hpp.ne_zero)
    have hγ0 : γ ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by norm_num)] at hγ_sq
      exact hdS_ne0 (Int.cast_eq_zero.mp hγ_sq.symm)
    have hfix : ∀ σ : F ≃ₐ[ℚ] F, σ (y / γ) = y / γ := by
      intro σ
      rw [map_div₀, hχ_act σ, hγ_act σ]
      have hchi_eq : (χ σ : ℤ) = ∏ p ∈ S, legVal p ((e σ : ZMod m).val) := by
        have h1 := hS_eq (e σ)
        simpa using h1
      rw [← hchi_eq]
      have hne0 : ((χ σ : ℤ) : F) ≠ 0 := by
        rcases Int.units_eq_one_or (χ σ) with h1 | h1 <;> simp [h1]
      exact mul_div_mul_left y γ hne0
    have : IsGalois ℚ F := IsCyclotomicExtension.isGalois {m} ℚ F
    have : FiniteDimensional ℚ F := IsCyclotomicExtension.finiteDimensional {m} ℚ F
    have hmem_bot : y / γ ∈ (⊥ : IntermediateField ℚ F) := by
      rw [← IsGalois.fixedField_top (F := ℚ) (E := F), IntermediateField.mem_fixedField_iff]
      intro σ _
      exact hfix σ
    obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hmem_bot
    have hq_sq : (b₀ : ℚ) = q ^ 2 * (dS : ℚ) := by
      have hF : (Rat.cast (b₀ : ℚ) : F) = Rat.cast (q ^ 2 * (dS : ℚ)) := by
        have h1 : y = (q : F) * γ := by
          have : (q : F) = y / γ := by simpa [eq_ratCast] using hq
          rw [this, div_mul_cancel₀ _ hγ0]
        calc (Rat.cast (b₀ : ℚ) : F) = (b₀ : F) := by simp
          _ = y ^ 2 := hy.symm
          _ = ((q : F) * γ) ^ 2 := by rw [h1]
          _ = (q : F) ^ 2 * γ ^ 2 := mul_pow _ _ 2
          _ = (q : F) ^ 2 * (dS : F) := by rw [hγ_sq]
          _ = Rat.cast (q ^ 2 * (dS : ℚ)) := by push_cast; ring
      exact Rat.cast_injective hF
    have hdS_abs : dS.natAbs = ∏ p ∈ S, p := by
      dsimp only [dS]
      rw [int_natAbs_prod]
      exact Finset.prod_congr rfl fun p _ => pStar_natAbs p
    have hdS_dvd_m : dS.natAbs ∣ m := by
      rw [hdS_abs]
      calc ∏ p ∈ S, p ∣ ∏ p ∈ m.primeFactors, p :=
            Finset.prod_dvd_prod_of_subset _ _ _ hS_sub
        _ = m := Nat.prod_primeFactors_of_squarefree hm_sq
    have hdS_sq : Squarefree dS :=
      Int.squarefree_natAbs.mp (hm_sq.squarefree_of_dvd hdS_dvd_m)
    have hb_eq : b₀ = dS := eq_of_squarefree_mul_sq hb₀_sq hdS_sq hb₀_ne0 hdS_ne0 hq_sq
    have hdS_mod : dS ≡ 1 [ZMOD 4] := by
      dsimp only [dS]
      have hprod : ∀ T : Finset ℕ, (∀ p ∈ T, pStar p ≡ 1 [ZMOD 4]) →
          (∏ p ∈ T, pStar p) ≡ 1 [ZMOD 4] := by
        intro T
        induction T using Finset.induction_on with
        | empty => intro _; simp [Int.ModEq]
        | @insert p T hpT ih =>
          intro hT
          rw [Finset.prod_insert hpT]
          have h1 := hT p (Finset.mem_insert_self p T)
          have h2 := ih fun q hq => hT q (Finset.mem_insert_of_mem hq)
          simpa using h1.mul h2
      refine hprod S fun p hp => ?_
      have hpp := Nat.prime_of_mem_primeFactors (hS_sub hp)
      have hp2 : p ≠ 2 := by
        rintro rfl
        have := Nat.dvd_of_mem_primeFactors (hS_sub hp)
        rcases hm_odd with ⟨t, ht⟩
        rcases this with ⟨r, hr⟩
        omega
      exact pStar_modeq_one hpp hp2
    rw [hb_eq]
    exact ⟨hdS_mod, dvd_trans hdS_dvd_m hm_dvd_k⟩
  · rintro ⟨hmod, hdvd_k⟩
    have hdvd_m : b₀.natAbs ∣ m := (hdvd_iff hmod).mp hdvd_k
    set S := b₀.natAbs.primeFactors
    have hS_sub : S ⊆ m.primeFactors := Nat.primeFactors_mono hdvd_m hm_sq.ne_zero
    obtain ⟨γ, hγ_sq, -⟩ := exists_gauss_prod (F := F) hm_odd hm_pos S hS_sub
    set dS : ℤ := ∏ p ∈ S, pStar p
    have hdS_abs : dS.natAbs = b₀.natAbs := by
      dsimp only [dS]
      rw [int_natAbs_prod]
      calc ∏ p ∈ S, (pStar p).natAbs = ∏ p ∈ S, p :=
            Finset.prod_congr rfl fun p _ => pStar_natAbs p
        _ = b₀.natAbs := Nat.prod_primeFactors_of_squarefree (Int.squarefree_natAbs.mpr hb₀_sq)
    have hdS_mod : dS ≡ 1 [ZMOD 4] := by
      dsimp only [dS]
      have hprod : ∀ T : Finset ℕ, (∀ p ∈ T, pStar p ≡ 1 [ZMOD 4]) →
          (∏ p ∈ T, pStar p) ≡ 1 [ZMOD 4] := by
        intro T
        induction T using Finset.induction_on with
        | empty => intro _; simp [Int.ModEq]
        | @insert p T hpT ih =>
          intro hT
          rw [Finset.prod_insert hpT]
          have h1 := hT p (Finset.mem_insert_self p T)
          have h2 := ih fun q hq => hT q (Finset.mem_insert_of_mem hq)
          simpa using h1.mul h2
      refine hprod S fun p hp => ?_
      have hpp := Nat.prime_of_mem_primeFactors (hS_sub hp)
      have hp2 : p ≠ 2 := by
        rintro rfl
        have := Nat.dvd_of_mem_primeFactors (hS_sub hp)
        rcases hm_odd with ⟨t, ht⟩
        rcases this with ⟨r, hr⟩
        omega
      exact pStar_modeq_one hpp hp2
    have hdS_eq : dS = b₀ := by
      rcases Int.natAbs_eq_natAbs_iff.mp hdS_abs with h | h
      · exact h
      · exfalso
        rw [h] at hdS_mod
        rw [Int.ModEq] at hmod hdS_mod
        omega
    exact ⟨γ, by rw [hγ_sq, hdS_eq]⟩

/-! ### Part 5: Odd-prime non-powers stay non-powers in cyclotomic fields -/

private lemma rat_not_pow_of_int_not_pow {p : ℕ} (hp : p.Prime) {b : ℤ}
    (hb : ∀ r : ℤ, r ^ p ≠ b) : ∀ r : ℚ, r ^ p ≠ (b : ℚ) := by
  intro r hr
  have hr_eq : r = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
  have hden0 : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  have hZ : r.num ^ p = b * (r.den : ℤ) ^ p := by
    have hQ : (r.num : ℚ) ^ p = (b : ℚ) * (r.den : ℚ) ^ p := by
      rw [hr_eq, div_pow] at hr
      have := congr_arg (· * (r.den : ℚ) ^ p) hr
      have hpow0 : (r.den : ℚ) ^ p ≠ 0 := pow_ne_zero p hden0
      simpa [div_mul_cancel₀ _ hpow0] using this
    exact Int.cast_injective (α := ℚ) (by push_cast; exact hQ)
  have hcop : IsCoprime r.num (r.den : ℤ) := Int.isCoprime_iff_nat_coprime.mpr r.reduced
  have hdvd : (r.den : ℤ) ^ p ∣ r.num ^ p := ⟨b, by rw [mul_comm]; exact hZ⟩
  have hcop_pow : IsCoprime (r.num ^ p) ((r.den : ℤ) ^ p) := (hcop.pow_left).pow_right
  have hunit : IsUnit ((r.den : ℤ) ^ p) := isUnit_of_dvd_one (by
    obtain ⟨u, v, huv⟩ := hcop_pow
    obtain ⟨c, hc⟩ := hdvd
    refine ⟨u * c + v, ?_⟩
    calc (1 : ℤ) = u * r.num ^ p + v * (r.den : ℤ) ^ p := huv.symm
      _ = u * ((r.den : ℤ) ^ p * c) + v * (r.den : ℤ) ^ p := by rw [hc]
      _ = (r.den : ℤ) ^ p * (u * c + v) := by ring)
  have hden1 : r.den = 1 := by
    have h1 : (r.den : ℤ).natAbs ^ p = 1 := by
      have := Int.isUnit_iff_natAbs_eq.mp hunit
      simpa [Int.natAbs_pow] using this
    have h2 : r.den ^ p = 1 := by simpa using h1
    exact (Nat.pow_eq_one.mp h2).resolve_right hp.ne_zero
  rw [hden1, Nat.cast_one, one_pow, mul_one] at hZ
  exact hb r.num hZ

private lemma exists_real_odd_root {p : ℕ} (hp_odd : Odd p) (hp_pos : 0 < p) (b : ℤ) :
    ∃ x : ℝ, x ^ p = (b : ℝ) := by
  by_cases hb : 0 ≤ (b : ℝ)
  · refine ⟨(b : ℝ) ^ (1 / (p : ℝ)), ?_⟩
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb]
    have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pos.ne'
    simp [hpR]
  · push Not at hb
    refine ⟨-((- (b : ℝ)) ^ (1 / (p : ℝ))), ?_⟩
    rw [neg_eq_neg_one_mul, mul_pow, hp_odd.neg_one_pow, ← Real.rpow_natCast,
      ← Real.rpow_mul (by linarith)]
    have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pos.ne'
    simp [hpR]

private lemma exists_aut_map_of_minpoly_eq {K F : Type*} [Field K] [Field F] [Algebra K F]
    [Normal K F] {y y' : F} (hy : IsIntegral K y) (hy' : IsIntegral K y')
    (hmin : minpoly K y = minpoly K y') :
    ∃ τ : F ≃ₐ[K] F, τ y = y' := by
  let pb := IntermediateField.adjoin.powerBasis hy
  let pb' := IntermediateField.adjoin.powerBasis hy'
  have hmin_eq : minpoly K pb.gen = minpoly K pb'.gen := by
    rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.adjoin.powerBasis_gen,
      IntermediateField.minpoly_gen, IntermediateField.minpoly_gen, hmin]
  let eEE' := pb.equivOfMinpoly pb' hmin_eq
  refine ⟨AlgEquiv.liftNormal eEE' F, ?_⟩
  have h1 := AlgEquiv.liftNormal_commutes eEE' F pb.gen
  have h2 : eEE' pb.gen = pb'.gen := pb.equivOfMinpoly_gen pb' hmin_eq
  simpa [pb, pb', IntermediateField.adjoin.powerBasis_gen] using
    h1.trans (congrArg Subtype.val h2)

private lemma exists_adjoinSimple_hom {K F R : Type*} [Field K] [Field F] [Algebra K F]
    [Field R] [Algebra K R] {y : F} (hy : IsIntegral K y) {x : R}
    (hx : aeval x (minpoly K y) = 0) :
    Nonempty (IntermediateField.adjoin K ({y} : Set F) →+* R) := by
  let pb := IntermediateField.adjoin.powerBasis hy
  have hx' : aeval x (minpoly K pb.gen) = 0 := by
    rwa [IntermediateField.adjoin.powerBasis_gen, IntermediateField.minpoly_gen]
  exact ⟨(pb.lift x hx').toRingHom⟩

/-- For an odd prime `p`, an integer `b` that is not a `p`-th power in `ℤ` is not a `p`-th power
in any cyclotomic field `ℚ(ζ_k)` (`k ≥ 1`). -/
theorem not_pow_in_cyclotomic_of_odd_prime {k p : ℕ} (hk : 1 ≤ k) (hp : p.Prime) (hp2 : p ≠ 2)
    {F : Type*} [Field F] [Algebra ℚ F] [IsCyclotomicExtension {k} ℚ F]
    {b : ℤ} (hb : ∀ r : ℤ, r ^ p ≠ b) :
    ∀ y : F, y ^ p ≠ (b : F) := by
  classical
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ F).injective
  intro y hy
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  have hb0 : b ≠ 0 := fun h => hb 0 (by simp [h, hp.ne_zero])
  have hQ_not : ∀ r : ℚ, r ^ p ≠ (b : ℚ) := rat_not_pow_of_int_not_pow hp hb
  have hirr : Irreducible (X ^ p - C (b : ℚ)) := X_pow_sub_C_irreducible_of_prime hp hQ_not
  have hmonic : (X ^ p - C (b : ℚ)).Monic := monic_X_pow_sub_C (b : ℚ) hp.ne_zero
  have haeval : aeval y (X ^ p - C (b : ℚ)) = 0 := by simp [hy]
  have hmin : minpoly ℚ y = X ^ p - C (b : ℚ) :=
    (minpoly.eq_of_irreducible_of_monic hirr haeval hmonic).symm
  have : NeZero k := ⟨by omega⟩
  have : IsGalois ℚ F := IsCyclotomicExtension.isGalois {k} ℚ F
  have : FiniteDimensional ℚ F := IsCyclotomicExtension.finiteDimensional {k} ℚ F
  have hsplits : ((X ^ p - C (b : ℚ)).map (algebraMap ℚ F)).Splits := by
    rw [← hmin]
    exact Normal.splits (inferInstance : Normal ℚ F) y
  have hsep : (X ^ p - C (b : ℚ)).Separable :=
    separable_X_pow_sub_C (b : ℚ) (Nat.cast_ne_zero.mpr hp.ne_zero) (Int.cast_ne_zero.mpr hb0)
  have hmap_sep : ((X ^ p - C (b : ℚ)).map (algebraMap ℚ F)).Separable := hsep.map
  have hcard : ((X ^ p - C (b : ℚ)).map (algebraMap ℚ F)).roots.card = p := by
    rw [splits_iff_card_roots.mp hsplits, natDegree_map, natDegree_X_pow_sub_C]
  have hnodup : ((X ^ p - C (b : ℚ)).map (algebraMap ℚ F)).roots.Nodup :=
    nodup_roots hmap_sep
  have hp_gt1 : 1 < p := hp.one_lt
  obtain ⟨y', hy'_mem, hy'_ne⟩ :
      ∃ y' ∈ ((X ^ p - C (b : ℚ)).map (algebraMap ℚ F)).roots, y' ≠ y := by
    by_contra hall; push Not at hall
    have hsub : ((X ^ p - C (b : ℚ)).map (algebraMap ℚ F)).roots.toFinset ⊆ {y} := by
      intro z hz
      rw [Finset.mem_singleton]
      exact hall z (Multiset.mem_toFinset.mp hz)
    have hle : ((X ^ p - C (b : ℚ)).map (algebraMap ℚ F)).roots.card ≤ 1 := by
      rw [← Multiset.toFinset_card_of_nodup hnodup]
      exact (Finset.card_le_card hsub).trans (by simp)
    omega
  have hy'_pow : y' ^ p = (b : F) := by
    have hroot :=
      (mem_roots (Polynomial.map_ne_zero (X_pow_sub_C_ne_zero hp.pos (b : ℚ)))).mp hy'_mem
    simpa [Polynomial.IsRoot, sub_eq_zero] using hroot
  have hmin' : minpoly ℚ y' = X ^ p - C (b : ℚ) :=
    (minpoly.eq_of_irreducible_of_monic hirr (by simp [hy'_pow]) hmonic).symm
  have hint_y : IsIntegral ℚ y := Algebra.IsIntegral.isIntegral y
  have hint_y' : IsIntegral ℚ y' := Algebra.IsIntegral.isIntegral y'
  obtain ⟨τ, hτy⟩ := exists_aut_map_of_minpoly_eq hint_y hint_y' (hmin.trans hmin'.symm)
  have hcomm : ∀ σ₁ σ₂ : F ≃ₐ[ℚ] F, σ₁ * σ₂ = σ₂ * σ₁ :=
    (IsCyclotomicExtension.isMulCommutative {k} ℚ F).is_comm.comm
  let E : IntermediateField ℚ F := IntermediateField.adjoin ℚ {y}
  have hy'_mem_E : y' ∈ E := by
    rw [← IsGalois.fixedField_fixingSubgroup E, IntermediateField.mem_fixedField_iff]
    intro σ hσ
    have hσy : σ y = y := hσ ⟨y, IntermediateField.mem_adjoin_simple_self ℚ y⟩
    have h1 : (σ * τ) y = (τ * σ) y := congr_arg (fun f : F ≃ₐ[ℚ] F => f y) (hcomm σ τ)
    simpa [AlgEquiv.mul_apply, hτy, hσy] using h1
  have hy0 : y ≠ 0 := by
    intro h0
    rw [h0, zero_pow hp.ne_zero] at hy
    exact hb0 (Int.cast_eq_zero.mp hy.symm)
  let ζ : IntermediateField.adjoin ℚ ({y} : Set F) :=
    ⟨y' / y, E.div_mem hy'_mem_E (IntermediateField.mem_adjoin_simple_self ℚ y)⟩
  have hζ_pow : ζ ^ p = 1 := by
    apply Subtype.ext
    change (y' / y) ^ p = 1
    rw [div_pow, hy'_pow, hy, div_self (Int.cast_ne_zero.mpr hb0)]
  have hζ_ne1 : ζ ≠ 1 := by
    intro h1
    have hval : y' / y = 1 := congr_arg Subtype.val h1
    exact hy'_ne (by rw [div_eq_one_iff_eq hy0] at hval; exact hval)
  obtain ⟨xR, hxR⟩ := exists_real_odd_root hp_odd hp.pos b
  obtain ⟨φ⟩ := exists_adjoinSimple_hom (R := ℝ) (x := xR) hint_y (by rw [hmin]; simp [hxR])
  have hφ_pow : (φ ζ) ^ p = (1 : ℝ) ^ p := by
    rw [← map_pow, hζ_pow, map_one, one_pow]
  have hφ_eq1 : φ ζ = 1 := hp_odd.strictMono_pow.injective hφ_pow
  exact hζ_ne1 (φ.injective (by rw [hφ_eq1, map_one]))

end ArtinLayerA
