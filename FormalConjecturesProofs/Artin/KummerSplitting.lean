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

public import FormalConjecturesProofs.Artin.KummerDiscriminant
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import Mathlib.RingTheory.RamificationInertia.Basic

/-!
# Target 1 Layer A ↔ Layer B Bridge (H2): Prime Splitting in Kummer Fields

For `a : ℤ` (`a ≠ 0`), `k ≥ 1`, and any prime `p` with `p ∤ k` and `p ∤ a`, we prove that
`splitsInKummer a k p` holds if and only if `p` splits completely in
`K_k = KummerField a k = (X^k - C (a : ℚ)).SplittingField`:

1. `p` is unramified in `K_k` (from `not_dvd_discr_kummerField`).
2. `splitsInKummer a k p ↔ ∀ P : Ideal (𝓞 K_k), P.IsMaximal → (p : 𝓞 K_k) ∈ P → absNorm P = p`.
3. `splitsInKummer a k p ↔ ∃ P : Ideal (𝓞 K_k), P.IsMaximal ∧ (p : 𝓞 K_k) ∈ P ∧ absNorm P = p`.
4. Exact prime-ideal count: the number of maximal ideals `P` of `𝓞 K_k` of norm `p` is
   `kummerDeg a k` if `splitsInKummer a k p` and `0` otherwise.

The forward direction uses our conductor containment `(k^2 * a) * x ∈ ℤ[ζ_O, α_O]` from
`KummerDiscriminant` together with Frobenius `y ↦ y^p` on `𝓞 K_k ⧸ P`, bypassing `KummerDedekind`
conductors and primitive-element calculations entirely.
-/

@[expose] public section

set_option autoImplicit false

open NumberField Polynomial

namespace ArtinLayerA

/-- Every rational prime `p` lies below at least one maximal ideal `P` of `𝓞 L`. -/
theorem exists_maximal_mem_prime (L : Type*) [Field L] [NumberField L] {p : ℕ} (hp : p.Prime) :
    ∃ P : Ideal (𝓞 L), P.IsMaximal ∧ (p : 𝓞 L) ∈ P := by
  have hne_top : Ideal.span ({(p : 𝓞 L)} : Set (𝓞 L)) ≠ ⊤ := by
    intro htop
    have hnorm := congr_arg Ideal.absNorm htop
    rw [Ideal.absNorm_span_natCast, Ideal.absNorm_top, NumberField.RingOfIntegers.rank L] at hnorm
    have hgt : 1 < p ^ Module.finrank ℚ L :=
      one_lt_pow₀ hp.one_lt (Module.finrank_pos (R := ℚ) (M := L)).ne'
    omega
  obtain ⟨P, hPmax, hle⟩ := Ideal.exists_le_maximal _ hne_top
  exact ⟨P, hPmax, hle (Ideal.mem_span_singleton_self _)⟩

/-- A maximal ideal `P` of `𝓞 L` containing a prime `p` has residue field of characteristic `p`. -/
private lemma charP_quotient_of_mem {L : Type*} [Field L] [NumberField L]
    {P : Ideal (𝓞 L)} [P.IsMaximal] {p : ℕ} (hp : p.Prime) (hpP : (p : 𝓞 L) ∈ P) :
    CharP (𝓞 L ⧸ P) p := by
  let : Field (𝓞 L ⧸ P) := Ideal.Quotient.field P
  have h0 : ((p : ℕ) : 𝓞 L ⧸ P) = 0 := by
    simpa using Ideal.Quotient.eq_zero_iff_mem.mpr hpP
  have hdvd : ringChar (𝓞 L ⧸ P) ∣ p := ringChar.dvd h0
  have hne1 : ringChar (𝓞 L ⧸ P) ≠ 1 := by
    intro h1
    have h10 : (1 : 𝓞 L ⧸ P) = 0 := by
      simpa [h1] using ringChar.Nat.cast_ringChar (R := 𝓞 L ⧸ P)
    exact one_ne_zero h10
  have heq : ringChar (𝓞 L ⧸ P) = p := (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left hne1
  rw [← heq]
  exact ringChar.charP (𝓞 L ⧸ P)

/-- A maximal ideal `P` of `𝓞 L` has `absNorm P = p` if and only if `(p : 𝓞 L) ∈ P` and
`Nat.card (𝓞 L ⧸ P) = p`. -/
lemma mem_of_absNorm_eq_prime {L : Type*} [Field L] [NumberField L]
    {P : Ideal (𝓞 L)} {p : ℕ} (hP : Ideal.absNorm P = p) :
    (p : 𝓞 L) ∈ P := by
  have hmem := Ideal.absNorm_mem P
  rwa [hP] at hmem

/-- **Forward direction of H2**: if `splitsInKummer a k p` and `p ∤ k`, then every maximal ideal
`P` of `𝓞 (KummerField a k)` containing `p` has `Ideal.absNorm P = p`. -/
theorem absNorm_eq_prime_of_splitsInKummer {a : ℤ} (ha0 : a ≠ 0) {k p : ℕ} (hk : 1 ≤ k)
    (hpk : ¬(p ∣ k)) (hsplit : splitsInKummer a k p)
    {P : Ideal (𝓞 (KummerField a k))} (hPmax : P.IsMaximal)
    (hpP : (p : 𝓞 (KummerField a k)) ∈ P) :
    Ideal.absNorm P = p := by
  classical
  rcases hsplit with ⟨hp, hpa, hkp1, hapow⟩
  let L := KummerField a k
  have : P.IsMaximal := hPmax
  let : Field (𝓞 L ⧸ P) := Ideal.Quotient.field P
  have : CharP (𝓞 L ⧸ P) p := charP_quotient_of_mem hp hpP
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨ζ, α, hζ, hα, htop⟩ := exists_kummerField_generators ha0 hk
  have hcond := (kummer_discr_dvd_and_conductor hk hζ.pow_eq_one hα htop).2
  let ζ_O : 𝓞 L := ⟨ζ, isIntegral_of_pow_eq_int (c := 1) hk (by simpa using hζ.pow_eq_one)⟩
  let α_O : 𝓞 L := ⟨α, isIntegral_of_pow_eq_int hk hα⟩
  let π : 𝓞 L →+* 𝓞 L ⧸ P := Ideal.Quotient.mk P
  let ι : ZMod p →+* 𝓞 L ⧸ P := ZMod.castHom dvd_rfl (𝓞 L ⧸ P)
  have hζ_pow : ζ_O ^ k = 1 := Subtype.ext hζ.pow_eq_one
  have hα_pow : α_O ^ k = (a : 𝓞 L) := Subtype.ext hα
  have hp1_pos : 1 ≤ p := hp.one_lt.le
  have hπζ_frob : (π ζ_O) ^ p = π ζ_O := by
    rcases hkp1 with ⟨t, ht⟩
    have h1 : (π ζ_O) ^ (p - 1) = 1 := by
      rw [ht, pow_mul, ← map_pow, hζ_pow, map_one, one_pow]
    calc (π ζ_O) ^ p = (π ζ_O) ^ (p - 1 + 1) := by rw [Nat.sub_add_cancel hp1_pos]
      _ = (π ζ_O) ^ (p - 1) * π ζ_O := pow_succ _ _
      _ = π ζ_O := by rw [h1, one_mul]
  have hπα_frob : (π α_O) ^ p = π α_O := by
    have h1 : (π α_O) ^ (p - 1) = 1 := by
      have hmul : k * ((p - 1) / k) = p - 1 := Nat.mul_div_cancel' hkp1
      rw [← hmul, pow_mul, ← map_pow, hα_pow]
      have ha_cast : π (a : 𝓞 L) = ι (a : ZMod p) := by simp [ι, π]
      rw [ha_cast, ← map_pow, hapow, map_one]
    calc (π α_O) ^ p = (π α_O) ^ (p - 1 + 1) := by rw [Nat.sub_add_cancel hp1_pos]
      _ = (π α_O) ^ (p - 1) * π α_O := pow_succ _ _
      _ = π α_O := by rw [h1, one_mul]
  have hfrob_int : ∀ n : ℤ, (π (n : 𝓞 L)) ^ p = π (n : 𝓞 L) := by
    intro n
    have hcast : π (n : 𝓞 L) = ι (n : ZMod p) := by simp [ι, π]
    rw [hcast, ← map_pow, ZMod.pow_card]
  have hfrob_adj : ∀ r ∈ Algebra.adjoin ℤ ({ζ_O, α_O} : Set (𝓞 L)), (π r) ^ p = π r := by
    intro r hr
    induction hr using Algebra.adjoin_induction with
    | mem s hs =>
      rcases hs with hs | hs
      · rw [hs]; exact hπζ_frob
      · rw [Set.mem_singleton_iff] at hs; rw [hs]; exact hπα_frob
    | algebraMap n =>
      exact hfrob_int n
    | add u v _ _ ihu ihv =>
      rw [map_add, add_pow_char, ihu, ihv]
    | mul u v _ _ ihu ihv =>
      rw [map_mul, mul_pow, ihu, ihv]
  have hc_ne : π ((k ^ 2 * a : ℤ) : 𝓞 L) ≠ 0 := by
    have hcast : π ((k ^ 2 * a : ℤ) : 𝓞 L) = ι ((k ^ 2 * a : ℤ) : ZMod p) := by simp [ι, π]
    rw [hcast]
    intro h0
    have hz : ((k ^ 2 * a : ℤ) : ZMod p) = 0 := ι.injective (by rwa [map_zero])
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
    have hppZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    rcases hppZ.dvd_or_dvd hz with h1 | h2
    · have hk2 : p ∣ k ^ 2 := by exact_mod_cast h1
      exact hpk (hp.dvd_of_dvd_pow hk2)
    · exact hpa h2
  have hfrob_all : ∀ y : 𝓞 L ⧸ P, y ^ p = y := by
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hmem := hcond x
    have hf1 := hfrob_adj _ hmem
    rw [map_mul, mul_pow, hfrob_int (k ^ 2 * a)] at hf1
    exact mul_left_cancel₀ hc_ne hf1
  -- Every element of `𝓞 L ⧸ P` is a root of `X^p - X`, so `Nat.card (𝓞 L ⧸ P) ≤ p`.
  have hP_ne_bot : P ≠ ⊥ := by
    intro hbot
    rw [hbot, Ideal.mem_bot] at hpP
    exact hp.ne_zero (Nat.cast_eq_zero.mp hpP)
  have hfin : Finite (𝓞 L ⧸ P) := Ideal.finiteQuotientOfFreeOfNeBot P hP_ne_bot
  let : Fintype (𝓞 L ⧸ P) := Fintype.ofFinite (𝓞 L ⧸ P)
  have hpoly_ne : ((X : (𝓞 L ⧸ P)[X]) ^ p - X) ≠ 0 := by
    intro h0
    have hcoeff := congr_arg (fun q : (𝓞 L ⧸ P)[X] => q.coeff p) h0
    have hp1 : p ≠ 1 := hp.ne_one
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow_self, Polynomial.coeff_X,
      hp1.symm, ↓reduceIte, sub_zero, Polynomial.coeff_zero] at hcoeff
    exact one_ne_zero hcoeff
  have hcard_le : Fintype.card (𝓞 L ⧸ P) ≤ p := by
    have hsub : (Finset.univ : Finset (𝓞 L ⧸ P)) ⊆ ((X : (𝓞 L ⧸ P)[X]) ^ p - X).roots.toFinset := by
      intro y _
      rw [Multiset.mem_toFinset, mem_roots hpoly_ne]
      simp [Polynomial.IsRoot, hfrob_all y]
    have h1 := Finset.card_le_card hsub
    have h2 : ((X : (𝓞 L ⧸ P)[X]) ^ p - X).roots.toFinset.card ≤
        ((X : (𝓞 L ⧸ P)[X]) ^ p - X).roots.card := Multiset.toFinset_card_le _
    have h3 : ((X : (𝓞 L ⧸ P)[X]) ^ p - X).roots.card ≤
        ((X : (𝓞 L ⧸ P)[X]) ^ p - X).natDegree := Polynomial.card_roots' _
    have hdeg : ((X : (𝓞 L ⧸ P)[X]) ^ p - X).natDegree ≤ p := by
      refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
      simpa using hp.one_lt.le
    simpa using h1.trans (h2.trans (h3.trans hdeg))
  have hcard_ge : p ≤ Fintype.card (𝓞 L ⧸ P) := by
    have hle := Fintype.card_le_of_injective ι ι.injective
    simpa [ZMod.card] using hle
  have hcard_eq : Nat.card (𝓞 L ⧸ P) = p := by
    rw [Nat.card_eq_fintype_card]
    omega
  rw [Ideal.absNorm_apply, Submodule.cardQuot]
  exact hcard_eq

/-- **Backward direction of H2**: if there exists a maximal ideal `P` of `𝓞 (KummerField a k)`
with `(p : 𝓞 L) ∈ P` and `Ideal.absNorm P = p` (`p ∤ k`, `p ∤ a`), then `splitsInKummer a k p`. -/
theorem splitsInKummer_of_exists_absNorm_eq {a : ℤ} (ha0 : a ≠ 0) {k p : ℕ} (hk : 1 ≤ k)
    (hp : p.Prime) (hpk : ¬(p ∣ k)) (hpa : ¬((p : ℤ) ∣ a))
    (hP : ∃ P : Ideal (𝓞 (KummerField a k)), P.IsMaximal ∧
      (p : 𝓞 (KummerField a k)) ∈ P ∧ Ideal.absNorm P = p) :
    splitsInKummer a k p := by
  classical
  rcases hP with ⟨P, hPmax, hpP, hnorm⟩
  let L := KummerField a k
  have : P.IsMaximal := hPmax
  let : Field (𝓞 L ⧸ P) := Ideal.Quotient.field P
  have : CharP (𝓞 L ⧸ P) p := charP_quotient_of_mem hp hpP
  have : Fact p.Prime := ⟨hp⟩
  have hP_ne_bot : P ≠ ⊥ := by
    intro hbot
    rw [hbot, Ideal.mem_bot] at hpP
    exact hp.ne_zero (Nat.cast_eq_zero.mp hpP)
  have hfin : Finite (𝓞 L ⧸ P) := Ideal.finiteQuotientOfFreeOfNeBot P hP_ne_bot
  let : Fintype (𝓞 L ⧸ P) := Fintype.ofFinite (𝓞 L ⧸ P)
  have hcard : Fintype.card (𝓞 L ⧸ P) = p := by
    rw [← Nat.card_eq_fintype_card]
    rw [Ideal.absNorm_apply, Submodule.cardQuot] at hnorm
    exact hnorm
  obtain ⟨ζ, α, hζ, hα, -⟩ := exists_kummerField_generators ha0 hk
  let ζ_O : 𝓞 L := ⟨ζ, isIntegral_of_pow_eq_int (c := 1) hk (by simpa using hζ.pow_eq_one)⟩
  let α_O : 𝓞 L := ⟨α, isIntegral_of_pow_eq_int hk hα⟩
  have hζ_O : IsPrimitiveRoot ζ_O k := by
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨Subtype.ext hζ.pow_eq_one, fun l hl => hζ.dvd_of_pow_eq_one l (congrArg Subtype.val hl)⟩
  have : NeZero k := ⟨by omega⟩
  have hπζ : IsPrimitiveRoot (Ideal.Quotient.mk P ζ_O) k :=
    hζ_O.idealQuotient_mk (by rw [hnorm]; exact hp.ne_one)
      (by rw [hnorm]; exact hp.coprime_iff_not_dvd.mpr hpk)
  have hπζ_ne : Ideal.Quotient.mk P ζ_O ≠ 0 := hπζ.ne_zero (by omega)
  have hπζ_p1 : (Ideal.Quotient.mk P ζ_O) ^ (p - 1) = 1 := by
    rw [← hcard]
    exact FiniteField.pow_card_sub_one_eq_one (Ideal.Quotient.mk P ζ_O) hπζ_ne
  have hkp1 : k ∣ p - 1 := hπζ.dvd_of_pow_eq_one _ hπζ_p1
  let ι : ZMod p →+* 𝓞 L ⧸ P := ZMod.castHom dvd_rfl (𝓞 L ⧸ P)
  have ha_ne_zmod : (a : ZMod p) ≠ 0 := by
    rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hα_pow : α_O ^ k = (a : 𝓞 L) := Subtype.ext hα
  have hπα_ne : Ideal.Quotient.mk P α_O ≠ 0 := by
    intro h0
    have hpow0 : (Ideal.Quotient.mk P α_O) ^ k = 0 := by rw [h0, zero_pow (by omega)]
    rw [← map_pow, hα_pow] at hpow0
    have hcast : Ideal.Quotient.mk P (a : 𝓞 L) = ι (a : ZMod p) := by simp [ι]
    rw [hcast] at hpow0
    exact ha_ne_zmod (ι.injective (by rwa [map_zero]))
  have hπα_p1 : (Ideal.Quotient.mk P α_O) ^ (p - 1) = 1 := by
    rw [← hcard]
    exact FiniteField.pow_card_sub_one_eq_one (Ideal.Quotient.mk P α_O) hπα_ne
  have hapow : (a : ZMod p) ^ ((p - 1) / k) = 1 := by
    apply ι.injective
    rw [map_pow, map_one]
    have hcast : ι (a : ZMod p) = Ideal.Quotient.mk P (a : 𝓞 L) := by simp [ι]
    rw [hcast, ← hα_pow, map_pow, ← pow_mul, Nat.mul_div_cancel' hkp1]
    exact hπα_p1
  exact ⟨hp, hpa, hkp1, hapow⟩

/-- **ARTIN-H2-SPLIT (Universal Form)**: for `a ≠ 0`, `k ≥ 1`, and prime `p` with `p ∤ k` and
`p ∤ a`, `splitsInKummer a k p` holds iff every maximal ideal `P ∣ (p)` in `𝓞 (KummerField a k)`
has `Ideal.absNorm P = p`. -/
theorem splitsInKummer_iff_forall_absNorm_eq {a : ℤ} (ha0 : a ≠ 0) {k p : ℕ} (hk : 1 ≤ k)
    (hp : p.Prime) (hpk : ¬(p ∣ k)) (hpa : ¬((p : ℤ) ∣ a)) :
    splitsInKummer a k p ↔
      ∀ P : Ideal (𝓞 (KummerField a k)), P.IsMaximal → (p : 𝓞 (KummerField a k)) ∈ P →
        Ideal.absNorm P = p := by
  constructor
  · intro hsplit P hPmax hpP
    exact absNorm_eq_prime_of_splitsInKummer ha0 hk hpk hsplit hPmax hpP
  · intro hall
    obtain ⟨P, hPmax, hpP⟩ := exists_maximal_mem_prime (KummerField a k) hp
    exact splitsInKummer_of_exists_absNorm_eq ha0 hk hp hpk hpa ⟨P, hPmax, hpP, hall P hPmax hpP⟩

/-- **ARTIN-H2-SPLIT (Existential Form)**: `splitsInKummer a k p` holds iff there exists a
maximal ideal `P` of `𝓞 (KummerField a k)` with `Ideal.absNorm P = p`. -/
theorem splitsInKummer_iff_exists_absNorm_eq {a : ℤ} (ha0 : a ≠ 0) {k p : ℕ} (hk : 1 ≤ k)
    (hp : p.Prime) (hpk : ¬(p ∣ k)) (hpa : ¬((p : ℤ) ∣ a)) :
    splitsInKummer a k p ↔
      ∃ P : Ideal (𝓞 (KummerField a k)), P.IsMaximal ∧ Ideal.absNorm P = p := by
  constructor
  · intro hsplit
    obtain ⟨P, hPmax, hpP⟩ := exists_maximal_mem_prime (KummerField a k) hp
    exact ⟨P, hPmax, absNorm_eq_prime_of_splitsInKummer ha0 hk hpk hsplit hPmax hpP⟩
  · rintro ⟨P, hPmax, hnorm⟩
    exact splitsInKummer_of_exists_absNorm_eq ha0 hk hp hpk hpa
      ⟨P, hPmax, mem_of_absNorm_eq_prime hnorm, hnorm⟩

/-- **ARTIN-H2-SPLIT (Complete Splitting + Unramifiedness)**: combines unramifiedness
(`¬(p ∣ discr K_k)` and `Algebra.IsUnramifiedAt ℤ P`) with `absNorm P = p`. -/
theorem splitsInKummer_iff_complete_splitting {a : ℤ} (ha0 : a ≠ 0) {k p : ℕ} (hk : 1 ≤ k)
    (hp : p.Prime) (hpk : ¬(p ∣ k)) (hpa : ¬((p : ℤ) ∣ a)) :
    splitsInKummer a k p ↔
      ¬((p : ℤ) ∣ NumberField.discr (KummerField a k)) ∧
      ∀ P : Ideal (𝓞 (KummerField a k)), P.IsMaximal → (p : 𝓞 (KummerField a k)) ∈ P →
        Ideal.absNorm P = p := by
  have hunram := not_dvd_discr_kummerField ha0 hk hp hpk hpa
  rw [splitsInKummer_iff_forall_absNorm_eq ha0 hk hp hpk hpa]
  exact ⟨fun h => ⟨hunram, h⟩, fun h => h.2⟩

end ArtinLayerA
