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

public import FormalConjecturesProofs.Artin.DedekindContinuation
public import FormalConjecturesProofs.Artin.DedekindExplicitFormula
public import FormalConjecturesProofs.Artin.KummerSplitting
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.NumberTheory.RamificationInertia.Galois

/-!
# `CHEBOTAREV-SPLIT-ERH`: Effective Chebotarev for Completely Split Primes under ERH

For every Galois number field `K / ℚ` of degree `n = [K : ℚ]` and discriminant `d_K`, this file
proves, from verbatim `ERH.ExtendedRiemannHypothesis K` together with the unconditional
`ArtinLayerB.exists_hasCompletedDedekindZeta` and the ERH explicit formula
`ArtinLayerB.psiDedekind_sub_id_le_of_completed`:

* `abs_splitTheta_sub_le`:
  `|θ_split(K, x) - x / n| ≤ C √x (n (log x)^4 + (log x)^3 log |d_K|)`;
* `abs_splitPrimeCounting_sub_integral_le`:
  `|π_split(K, x) - ∫_2^x dt / (n log t)| ≤ C √x (n (log x)^4 + (log x)^3 log |d_K|)`;
* `abs_splitPrimeCounting_sub_primeCounting_div_le` (also assuming
  `ERH.ExtendedRiemannHypothesis ℚ`): `|π_split(K, x) - π(x) / n| ≤ C √x (...)`;
* `exists_splitsCompletely_le` (Lagarias–Odlyzko type): some prime `p` splits completely in
  `K` with `p ≤ 2^100 (n + log |d_K|)^2 (log (|d_K| + n + 2))^8`, where
  `error_components_lt_mainTerm` shows that at this cut-off the main term `x / n` strictly exceeds
  the prime-power, ramified-prime, and ERH explicit-formula errors.

Here `splitsCompletely K p` means that `p` is prime and every prime of `𝓞 K` above `p` has
ramification index `1` and inertia degree `1`; `splitsCompletely_iff_ncard_primesOver` shows this
is equivalent to `p` having exactly `n` primes above it. The proof computes the Dedekind von
Mangoldt function at primes (`Λ_K(p) = n log p` if `p` splits completely, `Λ_K(p) = 0` if `p` is
unramified and does not), bounds prime powers by `4 √x (log x)^2` and ramified primes by
`log |d_K|`, and passes from `θ_split` to `π_split` by Abel partial summation.
-/

@[expose] public section

set_option autoImplicit false

open NumberField ArtinLayerA ArtinLayerB
open scoped BigOperators Classical

namespace ChebotarevSplitERH

noncomputable section

/-! ### Part 1: Completely split primes and the Dedekind von Mangoldt function at primes -/

section SplitPrimes

variable (K : Type*) [Field K] [NumberField K]

/-- A rational prime `p` **splits completely** in `K` if every prime `P` of `𝓞 K` above `p` has
ramification index `e(P | p) = 1` and inertia degree `f(P | p) = 1`. -/
def splitsCompletely (p : ℕ) : Prop :=
  p.Prime ∧ ∀ P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
    P.ramificationIdx ℤ = 1 ∧ P.inertiaDeg ℤ = 1

/-- A prime of `𝓞 K` lies over `p` iff it is maximal and contains `p` (finset version). -/
lemma mem_primesOverFinset_iff_isMaximal {p : ℕ} (hp : p.Prime) (P : Ideal (𝓞 K)) :
    P ∈ IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 K) ↔
      P.IsMaximal ∧ (p : 𝓞 K) ∈ P := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hne : Ideal.span {(p : ℤ)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact hpZ.ne_zero
  have : (Ideal.span {(p : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible hpZ.irreducible
  rw [IsDedekindDomain.mem_primesOverFinset_iff hne]
  constructor
  · rintro ⟨hP, hlies⟩
    have hmem : (p : 𝓞 K) ∈ P := by
      simpa using (Ideal.liesOver_span_iff hP.ne_top hpZ).mp hlies
    have hbot : P ≠ ⊥ := by
      intro hb
      rw [hb, Ideal.mem_bot] at hmem
      exact hp.ne_zero (by exact_mod_cast hmem)
    exact ⟨hP.isMaximal hbot, hmem⟩
  · rintro ⟨hP, hmem⟩
    exact ⟨hP.isPrime, (Ideal.liesOver_span_iff hP.ne_top hpZ).mpr (by simpa using hmem)⟩

/-- A prime of `𝓞 K` lies over `p` iff it is maximal and contains `p`. -/
lemma mem_primesOver_iff_isMaximal {p : ℕ} (hp : p.Prime) (P : Ideal (𝓞 K)) :
    P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) ↔ P.IsMaximal ∧ (p : 𝓞 K) ∈ P := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hne : Ideal.span {(p : ℤ)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact hpZ.ne_zero
  have : (Ideal.span {(p : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible hpZ.irreducible
  rw [← mem_primesOverFinset_iff_isMaximal K hp, IsDedekindDomain.mem_primesOverFinset_iff hne]

/-- Fundamental identity `g * (e * f) = [K : ℚ]` for a Galois number field `K`. -/
lemma card_primesOverFinset_mul [IsGalois ℚ K] {p : ℕ} (hp : p.Prime) :
    (IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 K)).card *
      ((Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 K) *
        (Ideal.span {(p : ℤ)}).inertiaDegIn (𝓞 K)) = Module.finrank ℚ K := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hne : Ideal.span {(p : ℤ)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact hpZ.ne_zero
  have : (Ideal.span {(p : ℤ)}).IsMaximal :=
    ((Ideal.span_singleton_prime hpZ.ne_zero).mpr hpZ).isMaximal hne
  rw [← Set.ncard_coe_finset, IsDedekindDomain.coe_primesOverFinset hne,
    Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn _ _ Gal(K/ℚ),
    IsGaloisGroup.card_eq_finrank Gal(K/ℚ) ℚ K]

/-- `Λ_K(p) = #{P | p : N(P) = p} * log p` at every rational prime `p`. -/
lemma dedekindVonMangoldt_prime_eq_card {p : ℕ} (hp : p.Prime) :
    dedekindVonMangoldt K p =
      (((IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 K)).filter
        fun P => Ideal.absNorm P = p).card : ℝ) * Real.log (p : ℝ) := by
  let S : Finset (Ideal (𝓞 K)) := IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 K)
  have hiff : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
      (∃ m : ℕ, 1 ≤ m ∧ (Ideal.absNorm v.asIdeal) ^ m = p) ↔ Ideal.absNorm v.asIdeal = p := by
    intro v
    constructor
    · rintro ⟨m, hm1, hm⟩
      have hgt1 : 1 < Ideal.absNorm v.asIdeal := one_lt_absNorm_of_heightOne K v
      have hdvd : Ideal.absNorm v.asIdeal ∣ p := by
        rw [← hm]; exact dvd_pow_self _ (by omega)
      exact ((Nat.dvd_prime hp).mp hdvd).resolve_left (by omega)
    · intro heq; exact ⟨1, le_rfl, by simpa using heq⟩
  let T : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :=
    (S.filter fun P => Ideal.absNorm P = p).attach.map
      ⟨fun ⟨P, hP⟩ =>
        have hP' := Finset.mem_filter.mp hP
        have hmax := ((mem_primesOverFinset_iff_isMaximal K hp P).mp hP'.1).1
        have hne : P ≠ ⊥ := by
          intro hb
          have hmem := ((mem_primesOverFinset_iff_isMaximal K hp P).mp hP'.1).2
          rw [hb, Ideal.mem_bot] at hmem
          exact hp.ne_zero (by exact_mod_cast hmem)
        ⟨P, hmax.isPrime, hne⟩,
       fun ⟨P₁, _⟩ ⟨P₂, _⟩ h => by
         have hEq : P₁ = P₂ := congr_arg IsDedekindDomain.HeightOneSpectrum.asIdeal h
         exact Subtype.ext hEq⟩
  unfold dedekindVonMangoldt
  rw [tsum_eq_sum (s := T) (fun v hv => by
    have hnot : ¬∃ m : ℕ, 1 ≤ m ∧ (Ideal.absNorm v.asIdeal) ^ m = p := by
      rw [hiff]
      intro hnorm
      apply hv
      rw [Finset.mem_map]
      have hmemS : v.asIdeal ∈ S :=
        (mem_primesOverFinset_iff_isMaximal K hp v.asIdeal).mpr
          ⟨v.isMaximal, mem_of_absNorm_eq_prime hnorm⟩
      refine ⟨⟨v.asIdeal, Finset.mem_filter.mpr ⟨hmemS, hnorm⟩⟩, Finset.mem_attach _ _, ?_⟩
      exact IsDedekindDomain.HeightOneSpectrum.ext rfl
    simp only [hnot, ↓reduceIte])]
  have hcongr : (∑ v ∈ T, if ∃ m : ℕ, 1 ≤ m ∧ (Ideal.absNorm v.asIdeal) ^ m = p then
        Real.log (Ideal.absNorm v.asIdeal) else 0) =
      ∑ _v ∈ T, Real.log (p : ℝ) := by
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [Finset.mem_map] at hv
    rcases hv with ⟨⟨P, hP⟩, _, hv_eq⟩
    have hasId : v.asIdeal = P := by rw [← hv_eq]; rfl
    have hnorm : Ideal.absNorm v.asIdeal = p := by
      rw [hasId]; exact (Finset.mem_filter.mp hP).2
    rw [hiff, hnorm]
    simp
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, Finset.card_map, Finset.card_attach]

variable {K}

/-- If `p` splits completely in a Galois `K`, then all `[K : ℚ]` primes above `p` have norm `p`. -/
lemma card_filter_absNorm_eq_of_splitsCompletely [IsGalois ℚ K] {p : ℕ}
    (hs : splitsCompletely K p) :
    ((IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 K)).filter
      fun P => Ideal.absNorm P = p).card = Module.finrank ℚ K := by
  obtain ⟨hp, hall⟩ := hs
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hnorm : ∀ P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K), Ideal.absNorm P = p := by
    intro P hP
    have : P.IsPrime := hP.1
    have : P.LiesOver (Ideal.span {(p : ℤ)}) := hP.2
    have hn := Ideal.natAbs_pow_inertiaDeg (p : ℤ) P
    rw [Int.natAbs_natCast, (hall P hP).2, pow_one] at hn
    exact hn.symm
  rw [Finset.filter_true_of_mem fun P hP =>
    hnorm P ((mem_primesOver_iff_isMaximal K hp P).mpr
      ((mem_primesOverFinset_iff_isMaximal K hp P).mp hP))]
  have h := card_primesOverFinset_mul K hp
  obtain ⟨P, hPmax, hpP⟩ := exists_maximal_mem_prime K hp
  have hPo : P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) :=
    (mem_primesOver_iff_isMaximal K hp P).mpr ⟨hPmax, hpP⟩
  have : P.IsPrime := hPo.1
  have : P.LiesOver (Ideal.span {(p : ℤ)}) := hPo.2
  have he : (Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 K) = 1 := by
    rw [Ideal.ramificationIdxIn_eq_ramificationIdx _ P Gal(K/ℚ)]
    exact (hall P hPo).1
  have hf : (Ideal.span {(p : ℤ)}).inertiaDegIn (𝓞 K) = 1 := by
    rw [Ideal.inertiaDegIn_eq_inertiaDeg _ P Gal(K/ℚ)]
    exact (hall P hPo).2
  rw [he, hf, mul_one, mul_one] at h
  exact h

/-- If an unramified prime `p` does not split completely in a Galois `K`, then no prime above
`p` has norm `p`. -/
lemma card_filter_absNorm_eq_of_not_splitsCompletely [IsGalois ℚ K] {p : ℕ} (hp : p.Prime)
    (hpd : ¬((p : ℤ) ∣ discr K)) (hs : ¬splitsCompletely K p) :
    ((IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 K)).filter
      fun P => Ideal.absNorm P = p).card = 0 := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hram : ∀ P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K), P.ramificationIdx ℤ = 1 := by
    intro P hP
    have : P.IsPrime := hP.1
    have hmem : (p : 𝓞 K) ∈ P := ((mem_primesOver_iff_isMaximal K hp P).mp hP).2
    have : Algebra.IsUnramifiedAt ℤ P :=
      (NumberField.not_dvd_discr_iff_forall_mem K (𝓞 K) hpZ).mp hpd P hP.1 (by simpa using hmem)
    exact Ideal.ramificationIdx_eq_one P ℤ
  have hex : ∃ P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K), P.inertiaDeg ℤ ≠ 1 := by
    by_contra hno
    push Not at hno
    exact hs ⟨hp, fun P hP => ⟨hram P hP, hno P hP⟩⟩
  obtain ⟨P₀, hP₀, hf₀⟩ := hex
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro Q hQ hnormQ
  have hQo : Q ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) :=
    (mem_primesOver_iff_isMaximal K hp Q).mpr ((mem_primesOverFinset_iff_isMaximal K hp Q).mp hQ)
  have : Q.IsPrime := hQo.1
  have : Q.LiesOver (Ideal.span {(p : ℤ)}) := hQo.2
  have : P₀.IsPrime := hP₀.1
  have : P₀.LiesOver (Ideal.span {(p : ℤ)}) := hP₀.2
  have hfeq : Q.inertiaDeg ℤ = P₀.inertiaDeg ℤ := by
    rw [← Ideal.inertiaDegIn_eq_inertiaDeg (Ideal.span {(p : ℤ)}) Q Gal(K/ℚ),
      Ideal.inertiaDegIn_eq_inertiaDeg (Ideal.span {(p : ℤ)}) P₀ Gal(K/ℚ)]
  have hn := Ideal.natAbs_pow_inertiaDeg (p : ℤ) Q
  rw [Int.natAbs_natCast, hnormQ, hfeq] at hn
  exact hf₀ (Nat.pow_right_injective hp.two_le (hn.trans (pow_one p).symm))

/-- `Λ_K(p) = [K : ℚ] * log p` whenever `p` splits completely in a Galois `K`. -/
theorem dedekindVonMangoldt_of_splitsCompletely [IsGalois ℚ K] {p : ℕ}
    (hs : splitsCompletely K p) :
    dedekindVonMangoldt K p = (Module.finrank ℚ K : ℝ) * Real.log (p : ℝ) := by
  rw [dedekindVonMangoldt_prime_eq_card K hs.1, card_filter_absNorm_eq_of_splitsCompletely hs]

/-- `Λ_K(p) = 0` for an unramified prime `p` that does not split completely in a Galois `K`. -/
theorem dedekindVonMangoldt_of_not_splitsCompletely [IsGalois ℚ K] {p : ℕ} (hp : p.Prime)
    (hpd : ¬((p : ℤ) ∣ discr K)) (hs : ¬splitsCompletely K p) :
    dedekindVonMangoldt K p = 0 := by
  rw [dedekindVonMangoldt_prime_eq_card K hp,
    card_filter_absNorm_eq_of_not_splitsCompletely hp hpd hs, Nat.cast_zero, zero_mul]

/-- For a Galois `K`, `p` splits completely iff there are exactly `[K : ℚ]` primes above `p`. -/
theorem splitsCompletely_iff_ncard_primesOver [IsGalois ℚ K] {p : ℕ} (hp : p.Prime) :
    splitsCompletely K p ↔
      ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard = Module.finrank ℚ K := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hne : Ideal.span {(p : ℤ)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact hpZ.ne_zero
  have : (Ideal.span {(p : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible hpZ.irreducible
  have hcard : (IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 K)).card =
      ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard := by
    rw [← Set.ncard_coe_finset, IsDedekindDomain.coe_primesOverFinset hne]
  have h := card_primesOverFinset_mul K hp
  rw [hcard] at h
  constructor
  · intro hs
    have h2 := card_filter_absNorm_eq_of_splitsCompletely hs
    have hle := Finset.card_filter_le
      (IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 K))
      (fun P => Ideal.absNorm P = p)
    rw [h2, hcard] at hle
    have hn0 : 0 < Module.finrank ℚ K := Module.finrank_pos
    have hef : 1 ≤ (Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 K) *
        (Ideal.span {(p : ℤ)}).inertiaDegIn (𝓞 K) := by
      rcases Nat.eq_zero_or_pos ((Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 K) *
        (Ideal.span {(p : ℤ)}).inertiaDegIn (𝓞 K)) with h0 | h0
      · rw [h0, mul_zero] at h; omega
      · exact h0
    nlinarith
  · intro hg
    refine ⟨hp, fun P hP => ?_⟩
    have : P.IsPrime := hP.1
    have : P.LiesOver (Ideal.span {(p : ℤ)}) := hP.2
    have hn0 : 0 < Module.finrank ℚ K := Module.finrank_pos
    rw [hg] at h
    have hef : (Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 K) *
        (Ideal.span {(p : ℤ)}).inertiaDegIn (𝓞 K) = 1 := by
      have := Nat.eq_of_mul_eq_mul_left hn0 (h.trans (mul_one _).symm)
      exact this
    rw [← Ideal.ramificationIdxIn_eq_ramificationIdx (Ideal.span {(p : ℤ)}) P Gal(K/ℚ),
      ← Ideal.inertiaDegIn_eq_inertiaDeg (Ideal.span {(p : ℤ)}) P Gal(K/ℚ)]
    exact ⟨Nat.eq_one_of_mul_eq_one_right hef, Nat.eq_one_of_mul_eq_one_left hef⟩

/-- Every rational prime splits completely in a Galois `K` of degree one. -/
theorem splitsCompletely_of_finrank_eq_one [IsGalois ℚ K] (hK : Module.finrank ℚ K = 1)
    {p : ℕ} (hp : p.Prime) : splitsCompletely K p := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hne : Ideal.span {(p : ℤ)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact hpZ.ne_zero
  have : (Ideal.span {(p : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible hpZ.irreducible
  have h := card_primesOverFinset_mul K hp
  rw [hK] at h
  rw [splitsCompletely_iff_ncard_primesOver hp, hK, ← IsDedekindDomain.coe_primesOverFinset hne,
    Set.ncard_coe_finset]
  exact Nat.eq_one_of_mul_eq_one_right h

/-- Over `ℚ` itself, a natural number splits completely iff it is prime. -/
theorem splitsCompletely_rat_iff {p : ℕ} : splitsCompletely ℚ p ↔ p.Prime :=
  ⟨fun h => h.1, fun hp => splitsCompletely_of_finrank_eq_one (Module.finrank_self ℚ) hp⟩

end SplitPrimes

/-! ### Part 2: Prime-power and ramified-prime errors; ERH bound for `θ_split` -/

section ThetaBound

variable {K : Type*} [Field K] [NumberField K]

private lemma sum_log_primeFactors_le (N : ℕ) (hN : 1 ≤ N) :
    (∑ p ∈ N.primeFactors, Real.log (p : ℝ)) ≤ Real.log (N : ℝ) := by
  have hprod_le : (∏ p ∈ N.primeFactors, (p : ℝ)) ≤ (N : ℝ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd N)
  have hprod_pos : (0 : ℝ) < ∏ p ∈ N.primeFactors, (p : ℝ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  rw [← Real.log_prod fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero]
  exact Real.log_le_log hprod_pos hprod_le

/-- `1 ≤ |d_K|`. -/
lemma one_le_abs_discr (K : Type*) [Field K] [NumberField K] :
    (1 : ℝ) ≤ |(discr K : ℝ)| := by
  have h1 : (1 : ℤ) ≤ |discr K| := Int.one_le_abs (discr_ne_zero K)
  have h2 : ((|discr K| : ℤ) : ℝ) = |(discr K : ℝ)| := Int.cast_abs
  rw [← h2]
  exact_mod_cast h1

/-- `1 ≤ [K : ℚ]` as a real number. -/
lemma one_le_finrank_real (K : Type*) [Field K] [NumberField K] :
    (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) :=
  Nat.one_le_cast.mpr Module.finrank_pos

/-- The ramified primes contribute at most `∑_{p ∣ d_K} log p ≤ log |d_K|`. -/
lemma sum_log_primeFactors_discr_le (K : Type*) [Field K] [NumberField K] :
    (∑ p ∈ (discr K).natAbs.primeFactors, Real.log (p : ℝ)) ≤ Real.log |(discr K : ℝ)| := by
  have hpos : 1 ≤ (discr K).natAbs := Int.natAbs_pos.mpr (discr_ne_zero K)
  refine (sum_log_primeFactors_le _ hpos).trans (le_of_eq ?_)
  congr 1
  rw [Nat.cast_natAbs, Int.cast_abs]

/-- **Prime-power + ramified-prime error**: for a Galois `K` and `N ≥ 2`,
`|ψ_K(N) / [K : ℚ] - ∑_{p < N, p split} log p| ≤ 4 √N (log N)^2 + log |d_K|`. -/
theorem abs_psiDedekind_div_sub_sum_log_split_le [IsGalois ℚ K] {N : ℕ} (hN : 2 ≤ N) :
    |psiDedekind K (N : ℝ) / (Module.finrank ℚ K : ℝ) -
      ∑ p ∈ (Finset.range N).filter (splitsCompletely K), Real.log (p : ℝ)| ≤
      4 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 + Real.log |(discr K : ℝ)| := by
  set n : ℝ := (Module.finrank ℚ K : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Module.finrank_pos
  have hxR : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlogx_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hpsi_eq : psiDedekind K (N : ℝ) / n =
      ∑ m ∈ Finset.range N, dedekindVonMangoldt K m / n := by
    unfold psiDedekind
    rw [Nat.ceil_natCast, Finset.sum_div]
  have hsplit_eq : (∑ p ∈ (Finset.range N).filter (splitsCompletely K), Real.log (p : ℝ)) =
      ∑ m ∈ Finset.range N, if splitsCompletely K m then Real.log (m : ℝ) else 0 := by
    rw [Finset.sum_filter]
  rw [hpsi_eq, hsplit_eq, ← Finset.sum_sub_distrib]
  have hsplit_term : ∀ m, splitsCompletely K m →
      dedekindVonMangoldt K m / n = Real.log (m : ℝ) := by
    intro m hsp
    rw [dedekindVonMangoldt_of_splitsCompletely hsp]
    exact mul_div_cancel_left₀ _ hn_pos.ne'
  have hnn_all : ∀ m : ℕ,
      0 ≤ dedekindVonMangoldt K m / n - (if splitsCompletely K m then Real.log (m : ℝ) else 0) := by
    intro m
    split_ifs with hsp
    · rw [hsplit_term m hsp, sub_self]
    · rw [sub_zero]; exact div_nonneg (dedekindVonMangoldt_nonneg K m) hn_pos.le
  rw [abs_of_nonneg (Finset.sum_nonneg fun m _ => hnn_all m)]
  -- Partition `Finset.range N` into: good primes, ramified primes `p ∣ d_K`, and prime powers.
  let badP : Finset ℕ := (discr K).natAbs.primeFactors
  let nonP : Finset ℕ := (Finset.range N).filter fun m =>
    ¬m.Prime ∧ dedekindVonMangoldt K m ≠ 0
  have hsub : (Finset.range N).filter (fun m =>
      dedekindVonMangoldt K m / n - (if splitsCompletely K m then Real.log (m : ℝ) else 0) ≠ 0) ⊆
      badP ∪ nonP := by
    intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hmx, hne⟩
    rw [Finset.mem_union]
    by_cases hmp : m.Prime
    · left
      have hbad : (m : ℤ) ∣ discr K := by
        by_contra hgood
        apply hne
        by_cases hsp : splitsCompletely K m
        · simp only [hsp, ↓reduceIte, hsplit_term m hsp, sub_self]
        · simp only [hsp, ↓reduceIte, dedekindVonMangoldt_of_not_splitsCompletely hmp hgood hsp,
            zero_div, sub_zero]
      exact Nat.mem_primeFactors.mpr
        ⟨hmp, Int.ofNat_dvd_left.mp hbad, Int.natAbs_ne_zero.mpr (discr_ne_zero K)⟩
    · right
      refine Finset.mem_filter.mpr ⟨hmx, hmp, fun h0 => hne ?_⟩
      have hnot : ¬splitsCompletely K m := fun hs => hmp hs.1
      simp [h0, hnot]
  have hsum_le : (∑ m ∈ Finset.range N,
        (dedekindVonMangoldt K m / n -
          (if splitsCompletely K m then Real.log (m : ℝ) else 0))) ≤
      (∑ p ∈ badP, Real.log (p : ℝ)) + ∑ m ∈ nonP, Real.log (N : ℝ) := by
    have hfilt : (∑ m ∈ Finset.range N,
          (dedekindVonMangoldt K m / n -
            (if splitsCompletely K m then Real.log (m : ℝ) else 0))) =
        ∑ m ∈ (Finset.range N).filter (fun m =>
          dedekindVonMangoldt K m / n -
            (if splitsCompletely K m then Real.log (m : ℝ) else 0) ≠ 0),
          (dedekindVonMangoldt K m / n -
            (if splitsCompletely K m then Real.log (m : ℝ) else 0)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases h : dedekindVonMangoldt K m / n -
          (if splitsCompletely K m then Real.log (m : ℝ) else 0) = 0
      · simp [h]
      · simp [h]
    rw [hfilt]
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => hnn_all m
    have h2 : (∑ m ∈ badP ∪ nonP,
          (dedekindVonMangoldt K m / n -
            (if splitsCompletely K m then Real.log (m : ℝ) else 0))) ≤
        (∑ p ∈ badP, dedekindVonMangoldt K p / n) +
          ∑ m ∈ nonP, dedekindVonMangoldt K m / n := by
      have hunion := Finset.sum_union_inter (s₁ := badP) (s₂ := nonP)
        (f := fun m => dedekindVonMangoldt K m / n -
          (if splitsCompletely K m then Real.log (m : ℝ) else 0))
      have hinter_nn : 0 ≤ ∑ m ∈ badP ∩ nonP,
          (dedekindVonMangoldt K m / n -
            (if splitsCompletely K m then Real.log (m : ℝ) else 0)) :=
        Finset.sum_nonneg fun m _ => hnn_all m
      have hdrop : ∀ s : Finset ℕ, (∑ m ∈ s,
            (dedekindVonMangoldt K m / n -
              (if splitsCompletely K m then Real.log (m : ℝ) else 0))) ≤
          ∑ m ∈ s, dedekindVonMangoldt K m / n := fun s =>
        Finset.sum_le_sum fun m _ => by
          split_ifs with hsp
          · have : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hsp.1.one_lt.le)
            linarith
          · linarith
      linarith [hdrop badP, hdrop nonP]
    have hbad_le : (∑ p ∈ badP, dedekindVonMangoldt K p / n) ≤
        ∑ p ∈ badP, Real.log (p : ℝ) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).pos
      rw [div_le_iff₀ hn_pos, mul_comm]
      exact dedekindVonMangoldt_le K hp1
    have hnon_le : (∑ m ∈ nonP, dedekindVonMangoldt K m / n) ≤
        ∑ m ∈ nonP, Real.log (N : ℝ) := by
      refine Finset.sum_le_sum fun m hm => ?_
      rcases Finset.mem_filter.mp hm with ⟨hmx, _, hne⟩
      have hm1 : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with rfl | hpos
        · exact absurd (dedekindVonMangoldt_zero K) hne
        · exact hpos
      have hm_le_x : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_range.mp hmx).le
      rw [div_le_iff₀ hn_pos, mul_comm]
      exact (dedekindVonMangoldt_le K hm1).trans
        (mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast hm1) hm_le_x) hn_pos.le)
    linarith
  have hbad_bound := sum_log_primeFactors_discr_le K
  -- `nonP.card ≤ 4 √N log N`: every `m ∈ nonP` is `p^r` with `p ≤ √N` and `2 ≤ r ≤ log₂ N`.
  have hnon_card : (nonP.card : ℝ) ≤ 4 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
    let P : Finset ℕ := Finset.Icc 2 (Nat.sqrt N)
    let E : Finset ℕ := Finset.Icc 2 (Nat.log 2 N)
    have hcov : nonP ⊆ (P ×ˢ E).image (fun pr => pr.1 ^ pr.2) := by
      intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hmx, hnotP, hne⟩
      have hmx' : m < N := Finset.mem_range.mp hmx
      have hex : ∃ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
          ∃ r : ℕ, 1 ≤ r ∧ (Ideal.absNorm v.asIdeal) ^ r = m := by
        by_contra hno
        apply hne
        unfold dedekindVonMangoldt
        have hzero : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
            (if ∃ r : ℕ, 1 ≤ r ∧ (Ideal.absNorm v.asIdeal) ^ r = m then
              Real.log (Ideal.absNorm v.asIdeal) else 0) = 0 := fun v =>
          ite_eq_right fun h => absurd ⟨v, h⟩ hno
        simp_rw [hzero, tsum_zero]
      rcases hex with ⟨v, r, hr1, hr_eq⟩
      set p : Nat.Primes := primeUnder K v
      have : v.asIdeal.IsMaximal := v.isMaximal
      have : v.asIdeal.IsPrime := v.isPrime
      have : v.asIdeal.LiesOver (Ideal.span {((p : ℕ) : ℤ)}) :=
        ⟨(under_eq_span_primeUnder K v).symm⟩
      set f : ℕ := v.asIdeal.inertiaDeg ℤ
      have hf1 : 1 ≤ f := v.asIdeal.inertiaDeg_pos ℤ
      have hnorm_v : Ideal.absNorm v.asIdeal = (p : ℕ) ^ f := by
        simpa [f] using (Ideal.natAbs_pow_inertiaDeg ((p : ℕ) : ℤ) v.asIdeal).symm
      have hm_pow : (p : ℕ) ^ (f * r) = m := by rw [pow_mul, ← hnorm_v, hr_eq]
      have hfr2 : 2 ≤ f * r := by
        by_contra hlt
        have hfr1 : f * r = 1 := by nlinarith
        rw [hfr1, pow_one] at hm_pow
        exact hnotP (hm_pow ▸ p.prop)
      have hp_le : (p : ℕ) ≤ Nat.sqrt N := by
        rw [Nat.le_sqrt]
        calc (p : ℕ) * (p : ℕ) = (p : ℕ) ^ 2 := (sq _).symm
          _ ≤ (p : ℕ) ^ (f * r) := Nat.pow_le_pow_right p.prop.pos hfr2
          _ = m := hm_pow
          _ ≤ N := hmx'.le
      have hfr_le : f * r ≤ Nat.log 2 N := by
        refine Nat.le_log_of_pow_le (by norm_num) ?_
        calc 2 ^ (f * r) ≤ (p : ℕ) ^ (f * r) := Nat.pow_le_pow_left p.prop.two_le _
          _ = m := hm_pow
          _ ≤ N := hmx'.le
      rw [Finset.mem_image]
      exact ⟨((p : ℕ), f * r), Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨p.prop.two_le, hp_le⟩, Finset.mem_Icc.mpr ⟨hfr2, hfr_le⟩⟩,
        hm_pow⟩
    have hcard_nat : nonP.card ≤ Nat.sqrt N * Nat.log 2 N := by
      calc nonP.card ≤ ((P ×ˢ E).image (fun pr => pr.1 ^ pr.2)).card :=
            Finset.card_le_card hcov
        _ ≤ (P ×ˢ E).card := Finset.card_image_le
        _ = P.card * E.card := Finset.card_product P E
        _ ≤ Nat.sqrt N * Nat.log 2 N := by
            have hP : P.card ≤ Nat.sqrt N := by simp [P]
            have hE : E.card ≤ Nat.log 2 N := by simp [E]
            exact Nat.mul_le_mul hP hE
    have hsqrt_le : (Nat.sqrt N : ℝ) ≤ Real.sqrt (N : ℝ) := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
      exact_mod_cast Nat.sqrt_le N
    have hlog2_le : (Nat.log 2 N : ℝ) ≤ 4 * Real.log (N : ℝ) := by
      have hpow : (2 : ℝ) ^ (Nat.log 2 N) ≤ (N : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have hl := Real.log_le_log (by positivity) hpow
      rw [Real.log_pow] at hl
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      nlinarith
    calc (nonP.card : ℝ) ≤ (Nat.sqrt N : ℝ) * (Nat.log 2 N : ℝ) := by exact_mod_cast hcard_nat
      _ ≤ Real.sqrt (N : ℝ) * (4 * Real.log (N : ℝ)) :=
          mul_le_mul hsqrt_le hlog2_le (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
      _ = 4 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by ring
  have hnon_sum :
      (∑ _m ∈ nonP, Real.log (N : ℝ)) ≤ 4 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    calc (nonP.card : ℝ) * Real.log (N : ℝ)
        ≤ (4 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)) * Real.log (N : ℝ) :=
          mul_le_mul_of_nonneg_right hnon_card hlogx_pos.le
      _ = 4 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by ring
  linarith

/-- The three error components (prime powers, ramified primes, ERH explicit formula) are
dominated by `600000 √N ([K : ℚ] (log N)^4 + (log N)^3 log |d_K|)`. -/
theorem error_components_le (K : Type*) [Field K] [NumberField K] {N : ℕ} (hN : 2 ≤ N) :
    4 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 + Real.log |(discr K : ℝ)| +
        570000 * Real.sqrt (N : ℝ) *
          ((Module.finrank ℚ K : ℝ) * (Real.log (N : ℝ)) ^ 4 +
            (Real.log (N : ℝ)) ^ 3 * Real.log |(discr K : ℝ)|) / (Module.finrank ℚ K : ℝ) ≤
      600000 * Real.sqrt (N : ℝ) *
        ((Module.finrank ℚ K : ℝ) * (Real.log (N : ℝ)) ^ 4 +
          (Real.log (N : ℝ)) ^ 3 * Real.log |(discr K : ℝ)|) := by
  set n : ℝ := (Module.finrank ℚ K : ℝ)
  set L : ℝ := Real.log (N : ℝ)
  set lD : ℝ := Real.log |(discr K : ℝ)|
  set s : ℝ := Real.sqrt (N : ℝ)
  have hn1 : 1 ≤ n := one_le_finrank_real K
  have hlD : 0 ≤ lD := Real.log_nonneg (one_le_abs_discr K)
  have hxR : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hL : (2 / 3 : ℝ) ≤ L :=
    (by linarith [Real.log_two_gt_d9] : (2 / 3 : ℝ) ≤ Real.log 2).trans
      (Real.log_le_log (by norm_num) hxR)
  have hs1 : 1 ≤ s := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by linarith)
  have hE_nn : 0 ≤ n * L ^ 4 + L ^ 3 * lD := by
    have : 0 ≤ L := by linarith
    positivity
  have hdiv : 570000 * s * (n * L ^ 4 + L ^ 3 * lD) / n ≤
      570000 * s * (n * L ^ 4 + L ^ 3 * lD) := by
    rw [div_le_iff₀ (by linarith)]
    have : 0 ≤ 570000 * s * (n * L ^ 4 + L ^ 3 * lD) := by positivity
    nlinarith
  have hL2 : L ^ 2 ≤ 4 * L ^ 4 := by
    have hsq : (4 / 9 : ℝ) ≤ L ^ 2 := by nlinarith
    nlinarith
  have h4 : 4 * s * L ^ 2 ≤ 16 * s * (n * L ^ 4) := by
    have hL4 : 0 ≤ L ^ 4 := by positivity
    have : L ^ 4 ≤ n * L ^ 4 := by nlinarith
    nlinarith
  have hL3 : (8 / 27 : ℝ) ≤ L ^ 3 := by
    have h1 : (2 / 3 : ℝ) ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ (by norm_num) hL 3
    norm_num at h1
    linarith
  have hD : lD ≤ 4 * s * (L ^ 3 * lD) := by
    have : 1 ≤ 4 * s * L ^ 3 := by nlinarith
    nlinarith
  nlinarith

/-- **ERH Chebotarev bound for `θ_split`** (strict cut-off `p < N`): for a Galois `K` under
verbatim `ERH.ExtendedRiemannHypothesis K` and `N ≥ 2`,
`|∑_{p < N, p split} log p - N / [K : ℚ]| ≤ 600000 √N ([K:ℚ] (log N)^4 + (log N)^3 log |d_K|)`.
-/
theorem abs_sum_log_split_sub_le [IsGalois ℚ K] (hERH : ERH.ExtendedRiemannHypothesis K)
    {N : ℕ} (hN : 2 ≤ N) :
    |(∑ p ∈ (Finset.range N).filter (splitsCompletely K), Real.log (p : ℝ)) -
        (N : ℝ) / (Module.finrank ℚ K : ℝ)| ≤
      600000 * Real.sqrt (N : ℝ) *
        ((Module.finrank ℚ K : ℝ) * (Real.log (N : ℝ)) ^ 4 +
          (Real.log (N : ℝ)) ^ 3 * Real.log |(discr K : ℝ)|) := by
  obtain ⟨Z, ξ, hZξ⟩ := exists_hasCompletedDedekindZeta K
  have hpsi := psiDedekind_sub_id_le_of_completed K hZξ hERH
    (by exact_mod_cast hN : (2 : ℝ) ≤ (N : ℝ))
  have hgap := abs_psiDedekind_div_sub_sum_log_split_le (K := K) hN
  have hcomp := error_components_le K hN
  set n : ℝ := (Module.finrank ℚ K : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Module.finrank_pos
  have hdiv : |psiDedekind K (N : ℝ) / n - (N : ℝ) / n| ≤
      570000 * Real.sqrt (N : ℝ) *
        (n * (Real.log (N : ℝ)) ^ 4 +
          (Real.log (N : ℝ)) ^ 3 * Real.log |(discr K : ℝ)|) / n := by
    rw [← sub_div, abs_div, abs_of_pos hn_pos]
    exact div_le_div_of_nonneg_right hpsi hn_pos.le
  have htri := abs_sub_le
    (∑ p ∈ (Finset.range N).filter (splitsCompletely K), Real.log (p : ℝ))
    (psiDedekind K (N : ℝ) / n) ((N : ℝ) / n)
  have hcomm := abs_sub_comm
    (∑ p ∈ (Finset.range N).filter (splitsCompletely K), Real.log (p : ℝ))
    (psiDedekind K (N : ℝ) / n)
  linarith

/-- The ERH bound specialised to `K = ℚ` (where `[ℚ : ℚ] = 1` and `d_ℚ = 1`): under the Riemann
hypothesis `ERH.ExtendedRiemannHypothesis ℚ`, `|θ(N) - N| ≤ 600000 √N (log N)^4`. -/
theorem abs_sum_log_prime_sub_le (hERH : ERH.ExtendedRiemannHypothesis ℚ) {N : ℕ}
    (hN : 2 ≤ N) :
    |(∑ p ∈ (Finset.range N).filter Nat.Prime, Real.log (p : ℝ)) - (N : ℝ)| ≤
      600000 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 4 := by
  have h := abs_sum_log_split_sub_le (K := ℚ) hERH hN
  have hfilt : (Finset.range N).filter (splitsCompletely ℚ) = (Finset.range N).filter Nat.Prime :=
    Finset.filter_congr fun p _ => splitsCompletely_rat_iff
  rw [hfilt, Module.finrank_self, NumberField.discr_rat] at h
  simpa using h

end ThetaBound

/-! ### Part 3: Abel partial summation for `π_split` -/

section Abel

variable {K : Type*} [Field K] [NumberField K]

/-- One-step telescoping Abel partial summation on `[2, x)`: if all partial sums
`|∑_{p < m} f p * log p| ≤ B` for `2 ≤ m ≤ x`, then `|∑_{p < x} f p| ≤ 2 * B`. -/
private lemma abel_sum_div_log_le (f : ℕ → ℝ) (hf0 : f 0 = 0) (hf1 : f 1 = 0)
    {x : ℕ} (hx : 2 ≤ x) {B : ℝ} (hB : 0 ≤ B)
    (hS : ∀ m : ℕ, 2 ≤ m → m ≤ x → |∑ p ∈ Finset.range m, f p * Real.log (p : ℝ)| ≤ B) :
    |∑ p ∈ Finset.range x, f p| ≤ 2 * B := by
  let S : ℕ → ℝ := fun m => ∑ p ∈ Finset.range m, f p * Real.log (p : ℝ)
  have hS2 : S 2 = 0 := by simp [S, Finset.sum_range_succ, hf0, hf1]
  have htele : ∀ m : ℕ, 2 ≤ m →
      (∑ p ∈ Finset.range m, f p) =
      (if m = 2 then 0 else S m / Real.log ((m - 1 : ℕ) : ℝ)) +
        ∑ p ∈ Finset.Ico 2 (m - 1),
          S (p + 1) * (1 / Real.log (p : ℝ) - 1 / Real.log ((p + 1 : ℕ) : ℝ)) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp [Finset.sum_range_succ, hf0, hf1]
    | succ k hk ih =>
      rw [Finset.sum_range_succ, ih]
      have hk_pos : (0 : ℝ) < Real.log (k : ℝ) :=
        Real.log_pos (by exact_mod_cast (show 1 < k by omega))
      have hfk : f k = (S (k + 1) - S k) / Real.log (k : ℝ) := by
        have : S (k + 1) - S k = f k * Real.log (k : ℝ) := by
          simp [S, Finset.sum_range_succ]
        rw [this, mul_div_cancel_right₀ _ hk_pos.ne']
      simp only [show k + 1 ≠ 2 by omega, ↓reduceIte, Nat.add_sub_cancel]
      by_cases hk2 : k = 2
      · subst hk2
        simp [hS2, hfk]
      · simp only [hk2, ↓reduceIte]
        have hkm1 : 2 ≤ k - 1 := by omega
        have hIco : Finset.Ico 2 k = insert (k - 1) (Finset.Ico 2 (k - 1)) := by
          have : k = (k - 1) + 1 := by omega
          conv_lhs => rw [this]
          rw [Nat.Ico_succ_right_eq_insert_Ico hkm1]
        rw [hIco, Finset.sum_insert (by simp)]
        have hksub : (k - 1) + 1 = k := by omega
        rw [hksub, hfk]
        ring
  rw [htele x hx]
  by_cases hx2 : x = 2
  · subst hx2; simp [hB]
  · simp only [hx2, ↓reduceIte]
    have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    have hlogxm1_pos : 0 < Real.log ((x - 1 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < x - 1 by omega))
    have h1 : |S x / Real.log ((x - 1 : ℕ) : ℝ)| ≤ B / Real.log ((x - 1 : ℕ) : ℝ) := by
      rw [abs_div, abs_of_pos hlogxm1_pos]
      exact div_le_div_of_nonneg_right (hS x hx le_rfl) hlogxm1_pos.le
    have h2 : |∑ p ∈ Finset.Ico 2 (x - 1),
          S (p + 1) * (1 / Real.log (p : ℝ) - 1 / Real.log ((p + 1 : ℕ) : ℝ))| ≤
        B * (1 / Real.log (2 : ℝ) - 1 / Real.log ((x - 1 : ℕ) : ℝ)) := by
      calc |∑ p ∈ Finset.Ico 2 (x - 1),
              S (p + 1) * (1 / Real.log (p : ℝ) - 1 / Real.log ((p + 1 : ℕ) : ℝ))|
          ≤ ∑ p ∈ Finset.Ico 2 (x - 1),
              |S (p + 1) * (1 / Real.log (p : ℝ) - 1 / Real.log ((p + 1 : ℕ) : ℝ))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ p ∈ Finset.Ico 2 (x - 1),
              B * (1 / Real.log (p : ℝ) - 1 / Real.log ((p + 1 : ℕ) : ℝ)) := by
            refine Finset.sum_le_sum fun p hp => ?_
            rcases Finset.mem_Ico.mp hp with ⟨hp2, hpx⟩
            have hlp : 0 < Real.log (p : ℝ) :=
              Real.log_pos (by exact_mod_cast (show 1 < p by omega))
            have hlp1 : Real.log (p : ℝ) ≤ Real.log ((p + 1 : ℕ) : ℝ) :=
              Real.log_le_log (by exact_mod_cast (show 0 < p by omega))
                (by exact_mod_cast Nat.le_succ p)
            have hdiff_nn : 0 ≤ 1 / Real.log (p : ℝ) - 1 / Real.log ((p + 1 : ℕ) : ℝ) :=
              sub_nonneg.mpr (one_div_le_one_div_of_le hlp hlp1)
            rw [abs_mul, abs_of_nonneg hdiff_nn]
            exact mul_le_mul_of_nonneg_right (hS (p + 1) (by omega) (by omega)) hdiff_nn
        _ = B * ∑ p ∈ Finset.Ico 2 (x - 1),
              (1 / Real.log (p : ℝ) - 1 / Real.log ((p + 1 : ℕ) : ℝ)) :=
            (Finset.mul_sum _ _ _).symm
        _ = B * (1 / Real.log (2 : ℝ) - 1 / Real.log ((x - 1 : ℕ) : ℝ)) := by
            congr 1
            have hsum_tele : ∀ n : ℕ, 2 ≤ n →
                (∑ p ∈ Finset.Ico 2 n,
                  (1 / Real.log (p : ℝ) - 1 / Real.log ((p + 1 : ℕ) : ℝ))) =
                1 / Real.log (2 : ℝ) - 1 / Real.log (n : ℝ) := by
              intro n hn
              induction n, hn using Nat.le_induction with
              | base => simp
              | succ k hk ih =>
                rw [Finset.sum_Ico_succ_top hk, ih]; ring
            exact hsum_tele (x - 1) (by omega)
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log (2 : ℝ) := by linarith [Real.log_two_gt_d9]
    have hinv_le : 1 / Real.log (2 : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hlog2_pos]; linarith
    have htri := abs_add_le (S x / Real.log ((x - 1 : ℕ) : ℝ))
      (∑ p ∈ Finset.Ico 2 (x - 1),
        S (p + 1) * (1 / Real.log (p : ℝ) - 1 / Real.log ((p + 1 : ℕ) : ℝ)))
    have hcomb : B / Real.log ((x - 1 : ℕ) : ℝ) +
        B * (1 / Real.log (2 : ℝ) - 1 / Real.log ((x - 1 : ℕ) : ℝ)) =
        B * (1 / Real.log (2 : ℝ)) := by ring
    nlinarith

variable (K) in
/-- The error shape `√x ([K:ℚ] (log x)^4 + (log x)^3 log |d_K|)` is monotone in `x ≥ 2`. -/
lemma errShape_mono {m x : ℕ} (hm : 2 ≤ m) (hmx : m ≤ x) :
    Real.sqrt (m : ℝ) * ((Module.finrank ℚ K : ℝ) * (Real.log (m : ℝ)) ^ 4 +
        (Real.log (m : ℝ)) ^ 3 * Real.log |(discr K : ℝ)|) ≤
      Real.sqrt (x : ℝ) * ((Module.finrank ℚ K : ℝ) * (Real.log (x : ℝ)) ^ 4 +
        (Real.log (x : ℝ)) ^ 3 * Real.log |(discr K : ℝ)|) := by
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmxR : (m : ℝ) ≤ (x : ℝ) := by exact_mod_cast hmx
  have hlm : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by linarith)
  have hl : Real.log (m : ℝ) ≤ Real.log (x : ℝ) := Real.log_le_log (by linarith) hmxR
  have hlD : 0 ≤ Real.log |(discr K : ℝ)| := Real.log_nonneg (one_le_abs_discr K)
  have hn : 0 ≤ (Module.finrank ℚ K : ℝ) := Nat.cast_nonneg _
  gcongr

variable (K) in
/-- Lower bound `16 / 81 ≤ √x ([K:ℚ] (log x)^4 + (log x)^3 log |d_K|)` for `x ≥ 2`. -/
lemma errShape_ge {x : ℕ} (hx : 2 ≤ x) :
    (16 / 81 : ℝ) ≤ Real.sqrt (x : ℝ) * ((Module.finrank ℚ K : ℝ) * (Real.log (x : ℝ)) ^ 4 +
        (Real.log (x : ℝ)) ^ 3 * Real.log |(discr K : ℝ)|) := by
  have hxR : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hL : (2 / 3 : ℝ) ≤ Real.log (x : ℝ) :=
    (by linarith [Real.log_two_gt_d9] : (2 / 3 : ℝ) ≤ Real.log 2).trans
      (Real.log_le_log (by norm_num) hxR)
  have hL4 : (16 / 81 : ℝ) ≤ (Real.log (x : ℝ)) ^ 4 := by
    have h1 : (2 / 3 : ℝ) ^ 4 ≤ (Real.log (x : ℝ)) ^ 4 := pow_le_pow_left₀ (by norm_num) hL 4
    norm_num at h1
    linarith
  have hs1 : 1 ≤ Real.sqrt (x : ℝ) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by linarith)
  have hn1 := one_le_finrank_real K
  have hlD : 0 ≤ Real.log |(discr K : ℝ)| := Real.log_nonneg (one_le_abs_discr K)
  have h3 : 0 ≤ (Real.log (x : ℝ)) ^ 3 * Real.log |(discr K : ℝ)| := by
    have : 0 ≤ Real.log (x : ℝ) := by linarith
    positivity
  have h4 : (16 / 81 : ℝ) ≤ (Module.finrank ℚ K : ℝ) * (Real.log (x : ℝ)) ^ 4 := by nlinarith
  nlinarith

private lemma filter_two_le_range (m : ℕ) :
    (Finset.range m).filter (fun p => 2 ≤ p) = Finset.Ico 2 m := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  omega

/-- **`π_split` against the discrete logarithmic integral** (strict cut-off `p < X`): under
verbatim `ERH.ExtendedRiemannHypothesis K` for a Galois `K` and `X ≥ 2`,
`|#{p < X split} - (∑_{2 ≤ m < X} 1 / log m) / [K:ℚ]|
  ≤ 1300000 √X ([K:ℚ] (log X)^4 + (log X)^3 log |d_K|)`. -/
theorem abs_card_split_sub_sum_inv_log_le [IsGalois ℚ K] (hERH : ERH.ExtendedRiemannHypothesis K)
    {X : ℕ} (hX : 2 ≤ X) :
    |(((Finset.range X).filter (splitsCompletely K)).card : ℝ) -
        (∑ m ∈ Finset.Ico 2 X, 1 / Real.log (m : ℝ)) / (Module.finrank ℚ K : ℝ)| ≤
      1300000 * (Real.sqrt (X : ℝ) * ((Module.finrank ℚ K : ℝ) * (Real.log (X : ℝ)) ^ 4 +
        (Real.log (X : ℝ)) ^ 3 * Real.log |(discr K : ℝ)|)) := by
  set n : ℝ := (Module.finrank ℚ K : ℝ)
  have hn1 : 1 ≤ n := one_le_finrank_real K
  set A : ℝ := Real.sqrt (X : ℝ) * (n * (Real.log (X : ℝ)) ^ 4 +
    (Real.log (X : ℝ)) ^ 3 * Real.log |(discr K : ℝ)|)
  have hA : (16 / 81 : ℝ) ≤ A := errShape_ge K hX
  let f : ℕ → ℝ := fun p =>
    (if splitsCompletely K p then (1 : ℝ) else 0) -
      (if 2 ≤ p then 1 / Real.log (p : ℝ) / n else 0)
  have hf0 : f 0 = 0 := by
    have h0 : ¬splitsCompletely K 0 := fun h => Nat.not_prime_zero h.1
    simp [f, h0]
  have hf1 : f 1 = 0 := by
    have h1 : ¬splitsCompletely K 1 := fun h => Nat.not_prime_one h.1
    simp [f, h1]
  have hS : ∀ m : ℕ, 2 ≤ m → m ≤ X →
      |∑ p ∈ Finset.range m, f p * Real.log (p : ℝ)| ≤ 610000 * A := by
    intro m hm hmX
    have hpt : ∀ p ∈ Finset.range m, f p * Real.log (p : ℝ) =
        (if splitsCompletely K p then Real.log (p : ℝ) else 0) -
          (if 2 ≤ p then 1 / n else 0) := by
      intro p _
      by_cases h2 : 2 ≤ p
      · have hlog : Real.log (p : ℝ) ≠ 0 :=
          (Real.log_pos (by exact_mod_cast (show 1 < p by omega))).ne'
        have hkey : 1 / Real.log (p : ℝ) / n * Real.log (p : ℝ) = 1 / n := by
          field_simp
        simp only [f, h2, ↓reduceIte, sub_mul, hkey]
        split_ifs <;> ring
      · simp only [f, h2, ↓reduceIte]
        split_ifs <;> ring
    have hsum_eq : (∑ p ∈ Finset.range m, f p * Real.log (p : ℝ)) =
        ((∑ p ∈ (Finset.range m).filter (splitsCompletely K), Real.log (p : ℝ)) -
          (m : ℝ) / n) + 2 / n := by
      rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, ← Finset.sum_filter,
        ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, filter_two_le_range,
        Nat.card_Ico, Nat.cast_sub hm]
      push_cast
      ring
    rw [hsum_eq]
    have hθ := abs_sum_log_split_sub_le hERH hm
    have hmono := errShape_mono K hm hmX
    have h2n : 2 / n ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have h2n0 : 0 ≤ 2 / n := by positivity
    have habs := abs_add_le
      ((∑ p ∈ (Finset.range m).filter (splitsCompletely K), Real.log (p : ℝ)) - (m : ℝ) / n)
      (2 / n)
    rw [abs_of_nonneg h2n0] at habs
    have hθ' : |(∑ p ∈ (Finset.range m).filter (splitsCompletely K), Real.log (p : ℝ)) -
        (m : ℝ) / n| ≤ 600000 * A := by
      have := mul_le_mul_of_nonneg_left hmono (show (0 : ℝ) ≤ 600000 by norm_num)
      linarith
    linarith
  have hA0 : 0 ≤ 610000 * A := by linarith
  have habel := abel_sum_div_log_le f hf0 hf1 hX hA0 hS
  have hf_sum : (∑ p ∈ Finset.range X, f p) =
      (((Finset.range X).filter (splitsCompletely K)).card : ℝ) -
        (∑ m ∈ Finset.Ico 2 X, 1 / Real.log (m : ℝ)) / n := by
    simp only [f, Finset.sum_sub_distrib]
    rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
      filter_two_le_range, Finset.sum_div]
  rw [hf_sum] at habel
  linarith

/-- **`π_split` against `π / [K:ℚ]`** (strict cut-off `p < X`): under verbatim
`ERH.ExtendedRiemannHypothesis K` for a Galois `K` and `ERH.ExtendedRiemannHypothesis ℚ`,
`|#{p < X split} - #{p < X prime} / [K:ℚ]|
  ≤ 2400000 √X ([K:ℚ] (log X)^4 + (log X)^3 log |d_K|)`. -/
theorem abs_card_split_sub_card_prime_div_le [IsGalois ℚ K]
    (hERH : ERH.ExtendedRiemannHypothesis K) (hERH_Q : ERH.ExtendedRiemannHypothesis ℚ)
    {X : ℕ} (hX : 2 ≤ X) :
    |(((Finset.range X).filter (splitsCompletely K)).card : ℝ) -
        (((Finset.range X).filter Nat.Prime).card : ℝ) / (Module.finrank ℚ K : ℝ)| ≤
      2400000 * (Real.sqrt (X : ℝ) * ((Module.finrank ℚ K : ℝ) * (Real.log (X : ℝ)) ^ 4 +
        (Real.log (X : ℝ)) ^ 3 * Real.log |(discr K : ℝ)|)) := by
  set n : ℝ := (Module.finrank ℚ K : ℝ)
  have hn1 : 1 ≤ n := one_le_finrank_real K
  set A : ℝ := Real.sqrt (X : ℝ) * (n * (Real.log (X : ℝ)) ^ 4 +
    (Real.log (X : ℝ)) ^ 3 * Real.log |(discr K : ℝ)|)
  have hA : (16 / 81 : ℝ) ≤ A := errShape_ge K hX
  let f : ℕ → ℝ := fun p =>
    (if splitsCompletely K p then (1 : ℝ) else 0) - (if p.Prime then 1 / n else 0)
  have hf0 : f 0 = 0 := by
    have h0 : ¬splitsCompletely K 0 := fun h => Nat.not_prime_zero h.1
    simp [f, h0, Nat.not_prime_zero]
  have hf1 : f 1 = 0 := by
    have h1 : ¬splitsCompletely K 1 := fun h => Nat.not_prime_one h.1
    simp [f, h1, Nat.not_prime_one]
  have hS : ∀ m : ℕ, 2 ≤ m → m ≤ X →
      |∑ p ∈ Finset.range m, f p * Real.log (p : ℝ)| ≤ 1200000 * A := by
    intro m hm hmX
    have hsum_eq : (∑ p ∈ Finset.range m, f p * Real.log (p : ℝ)) =
        ((∑ p ∈ (Finset.range m).filter (splitsCompletely K), Real.log (p : ℝ)) -
          (m : ℝ) / n) -
        ((∑ p ∈ (Finset.range m).filter Nat.Prime, Real.log (p : ℝ)) - (m : ℝ)) / n := by
      have hpt : ∀ p ∈ Finset.range m, f p * Real.log (p : ℝ) =
          (if splitsCompletely K p then Real.log (p : ℝ) else 0) -
            (if p.Prime then Real.log (p : ℝ) else 0) / n := by
        intro p _
        simp only [f]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, ← Finset.sum_div,
        ← Finset.sum_filter, ← Finset.sum_filter]
      ring
    rw [hsum_eq]
    have hθK := abs_sum_log_split_sub_le hERH hm
    have hθQ := abs_sum_log_prime_sub_le hERH_Q hm
    have hmono := errShape_mono K hm hmX
    have hn_pos : 0 < n := by linarith
    have hQ_le : 600000 * Real.sqrt (m : ℝ) * (Real.log (m : ℝ)) ^ 4 ≤
        600000 * (Real.sqrt (m : ℝ) * (n * (Real.log (m : ℝ)) ^ 4 +
          (Real.log (m : ℝ)) ^ 3 * Real.log |(discr K : ℝ)|)) := by
      have hlm : 0 ≤ Real.log (m : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))
      have hlD : 0 ≤ Real.log |(discr K : ℝ)| := Real.log_nonneg (one_le_abs_discr K)
      have h4 : (Real.log (m : ℝ)) ^ 4 ≤ n * (Real.log (m : ℝ)) ^ 4 := by
        have : 0 ≤ (Real.log (m : ℝ)) ^ 4 := by positivity
        nlinarith
      have h3 : 0 ≤ (Real.log (m : ℝ)) ^ 3 * Real.log |(discr K : ℝ)| := by positivity
      have hs : 0 ≤ Real.sqrt (m : ℝ) := Real.sqrt_nonneg _
      nlinarith
    have hdivQ : |((∑ p ∈ (Finset.range m).filter Nat.Prime, Real.log (p : ℝ)) - (m : ℝ)) / n| ≤
        |(∑ p ∈ (Finset.range m).filter Nat.Prime, Real.log (p : ℝ)) - (m : ℝ)| := by
      rw [abs_div, abs_of_pos hn_pos]
      exact div_le_self (abs_nonneg _) hn1
    have habs := abs_sub
      ((∑ p ∈ (Finset.range m).filter (splitsCompletely K), Real.log (p : ℝ)) - (m : ℝ) / n)
      (((∑ p ∈ (Finset.range m).filter Nat.Prime, Real.log (p : ℝ)) - (m : ℝ)) / n)
    have hmono' := mul_le_mul_of_nonneg_left hmono (show (0 : ℝ) ≤ 600000 by norm_num)
    nlinarith
  have hA0 : 0 ≤ 1200000 * A := by linarith
  have habel := abel_sum_div_log_le f hf0 hf1 hX hA0 hS
  have hf_sum : (∑ p ∈ Finset.range X, f p) =
      (((Finset.range X).filter (splitsCompletely K)).card : ℝ) -
        (((Finset.range X).filter Nat.Prime).card : ℝ) / n := by
    simp only [f, Finset.sum_sub_distrib]
    rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
      nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one_div]
  rw [hf_sum] at habel
  linarith

end Abel

/-! ### Part 4: Effective Chebotarev counts for completely split primes `p ≤ x` -/

section Counting

variable (K : Type*) [Field K] [NumberField K]

/-- `π_split(K, x)`: the number of rational primes `p ≤ x` splitting completely in `K`. -/
def splitPrimeCounting (x : ℕ) : ℕ :=
  ((Finset.range (x + 1)).filter (splitsCompletely K)).card

/-- `θ_split(K, x) = ∑_{p ≤ x, p splits completely in K} log p`. -/
def splitTheta (x : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range (x + 1)).filter (splitsCompletely K), Real.log (p : ℝ)

variable {K}

/-- Passing from the cut-off `x + 1` to `x` costs a factor `32` in the error shape. -/
lemma errShape_succ_le {x : ℕ} (hx : 2 ≤ x) :
    Real.sqrt ((x + 1 : ℕ) : ℝ) * ((Module.finrank ℚ K : ℝ) * (Real.log ((x + 1 : ℕ) : ℝ)) ^ 4 +
        (Real.log ((x + 1 : ℕ) : ℝ)) ^ 3 * Real.log |(discr K : ℝ)|) ≤
      32 * (Real.sqrt (x : ℝ) * ((Module.finrank ℚ K : ℝ) * (Real.log (x : ℝ)) ^ 4 +
        (Real.log (x : ℝ)) ^ 3 * Real.log |(discr K : ℝ)|)) := by
  set n : ℝ := (Module.finrank ℚ K : ℝ)
  set lD : ℝ := Real.log |(discr K : ℝ)|
  have hn1 : 1 ≤ n := one_le_finrank_real K
  have hlD : 0 ≤ lD := Real.log_nonneg (one_le_abs_discr K)
  have hxR : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hcast : ((x + 1 : ℕ) : ℝ) = (x : ℝ) + 1 := by push_cast; ring
  rw [hcast]
  set L : ℝ := Real.log (x : ℝ)
  set L' : ℝ := Real.log ((x : ℝ) + 1)
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  have hLL' : L ≤ L' := Real.log_le_log (by linarith) (by linarith)
  have hL'2 : L' ≤ 2 * L := by
    have h1 : (x : ℝ) + 1 ≤ (x : ℝ) ^ 2 := by nlinarith
    have h2 := Real.log_le_log (by linarith) h1
    rw [Real.log_pow] at h2
    simpa [L, L'] using h2
  have hL'0 : 0 ≤ L' := hL0.trans hLL'
  have h4 : L' ^ 4 ≤ 16 * L ^ 4 := by
    have := pow_le_pow_left₀ hL'0 hL'2 4
    nlinarith
  have h3 : L' ^ 3 ≤ 8 * L ^ 3 := by
    have := pow_le_pow_left₀ hL'0 hL'2 3
    nlinarith
  have hinner : n * L' ^ 4 + L' ^ 3 * lD ≤ 16 * (n * L ^ 4 + L ^ 3 * lD) := by
    have hL3 : 0 ≤ L ^ 3 := by positivity
    nlinarith
  have hs : Real.sqrt ((x : ℝ) + 1) ≤ 2 * Real.sqrt (x : ℝ) := by
    have hsq : (2 * Real.sqrt (x : ℝ)) ^ 2 = 4 * (x : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
    calc Real.sqrt ((x : ℝ) + 1) ≤ Real.sqrt ((2 * Real.sqrt (x : ℝ)) ^ 2) :=
          Real.sqrt_le_sqrt (by rw [hsq]; linarith)
      _ = 2 * Real.sqrt (x : ℝ) := Real.sqrt_sq (by positivity)
  have hinner0 : 0 ≤ n * L' ^ 4 + L' ^ 3 * lD := by positivity
  calc Real.sqrt ((x : ℝ) + 1) * (n * L' ^ 4 + L' ^ 3 * lD)
      ≤ (2 * Real.sqrt (x : ℝ)) * (16 * (n * L ^ 4 + L ^ 3 * lD)) :=
        mul_le_mul hs hinner hinner0 (by positivity)
    _ = 32 * (Real.sqrt (x : ℝ) * (n * L ^ 4 + L ^ 3 * lD)) := by ring

/-- **(1a) ERH Chebotarev bound for `θ_split`**: for every Galois number field `K` under verbatim
`ERH.ExtendedRiemannHypothesis K`, and every `x ≥ 2`,
`|θ_split(K, x) - x / [K:ℚ]| ≤ 2·10^7 √x ([K:ℚ] (log x)^4 + (log x)^3 log |d_K|)`. -/
theorem abs_splitTheta_sub_le [IsGalois ℚ K] (hERH : ERH.ExtendedRiemannHypothesis K)
    {x : ℕ} (hx : 2 ≤ x) :
    |splitTheta K x - (x : ℝ) / (Module.finrank ℚ K : ℝ)| ≤
      20000000 * Real.sqrt (x : ℝ) *
        ((Module.finrank ℚ K : ℝ) * (Real.log (x : ℝ)) ^ 4 +
          (Real.log (x : ℝ)) ^ 3 * Real.log |(discr K : ℝ)|) := by
  have h := abs_sum_log_split_sub_le hERH (N := x + 1) (by omega)
  have hsucc := errShape_succ_le (K := K) hx
  have hA := errShape_ge K hx
  set n : ℝ := (Module.finrank ℚ K : ℝ)
  have hn1 : 1 ≤ n := one_le_finrank_real K
  have hcast : ((x + 1 : ℕ) : ℝ) / n = (x : ℝ) / n + 1 / n := by push_cast; ring
  rw [hcast] at h
  have h1n : 1 / n ≤ 1 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h1n0 : 0 ≤ 1 / n := by positivity
  have htri : |splitTheta K x - (x : ℝ) / n| ≤
      |splitTheta K x - ((x : ℝ) / n + 1 / n)| + 1 / n := by
    have := abs_sub_le (splitTheta K x) ((x : ℝ) / n + 1 / n) ((x : ℝ) / n)
    have h2 : |(x : ℝ) / n + 1 / n - (x : ℝ) / n| = 1 / n := by
      rw [add_sub_cancel_left, abs_of_nonneg h1n0]
    linarith
  unfold splitTheta at htri ⊢
  nlinarith

/-- `∑_{2 ≤ m ≤ x} 1 / log m` differs from `∫_2^x dt / log t` by at most `2`. -/
lemma abs_sum_inv_log_sub_integral_le {x : ℕ} (hx : 2 ≤ x) :
    |(∑ m ∈ Finset.Ico 2 (x + 1), 1 / Real.log (m : ℝ)) -
        ∫ t in (2 : ℝ)..(x : ℝ), 1 / Real.log t| ≤ 2 := by
  set g : ℝ → ℝ := fun t => 1 / Real.log t
  have hanti : AntitoneOn g (Set.Icc ((2 : ℕ) : ℝ) (x : ℝ)) := by
    intro s hs t ht hst
    simp only [Set.mem_Icc, Nat.cast_ofNat] at hs ht
    have hlogs : 0 < Real.log s := Real.log_pos (by linarith)
    exact one_div_le_one_div_of_le hlogs (Real.log_le_log (by linarith) hst)
  have h1 := AntitoneOn.integral_le_sum_Ico hx hanti
  have h2 := AntitoneOn.sum_le_integral_Ico hx hanti
  simp only [Nat.cast_ofNat] at h1 h2
  have hS : (∑ m ∈ Finset.Ico 2 (x + 1), g (m : ℝ)) =
      (∑ m ∈ Finset.Ico 2 x, g (m : ℝ)) + g (x : ℝ) :=
    Finset.sum_Ico_succ_top (by omega) _
  have hS' : (∑ i ∈ Finset.Ico 2 x, g ((i + 1 : ℕ) : ℝ)) =
      (∑ m ∈ Finset.Ico 2 (x + 1), g (m : ℝ)) - g 2 := by
    rw [Finset.sum_Ico_add' (fun m : ℕ => g (m : ℝ)) 2 x 1,
      Finset.sum_eq_sum_Ico_succ_bot (show 2 < x + 1 by omega)]
    simp
  have hgx : 0 ≤ g (x : ℝ) := by
    simp only [g]
    exact div_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ x)))
  have hg2 : g 2 ≤ 2 := by
    simp only [g]
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    rw [div_le_iff₀ (by linarith)]; linarith
  have hg20 : 0 ≤ g 2 := by
    simp only [g]
    exact div_nonneg zero_le_one (Real.log_nonneg (by norm_num))
  rw [abs_le]
  constructor <;> simp only [g] at hS hS' h1 h2 hgx hg2 hg20 ⊢ <;> linarith

/-- **(1b) `π_split` against the logarithmic integral**: for every Galois number field `K` under
verbatim `ERH.ExtendedRiemannHypothesis K`, and every `x ≥ 2`,
`|π_split(K, x) - ∫_2^x dt / ([K:ℚ] log t)|
  ≤ 5·10^7 √x ([K:ℚ] (log x)^4 + (log x)^3 log |d_K|)`. -/
theorem abs_splitPrimeCounting_sub_integral_le [IsGalois ℚ K]
    (hERH : ERH.ExtendedRiemannHypothesis K) {x : ℕ} (hx : 2 ≤ x) :
    |(splitPrimeCounting K x : ℝ) -
        ∫ t in (2 : ℝ)..(x : ℝ), 1 / ((Module.finrank ℚ K : ℝ) * Real.log t)| ≤
      50000000 * Real.sqrt (x : ℝ) *
        ((Module.finrank ℚ K : ℝ) * (Real.log (x : ℝ)) ^ 4 +
          (Real.log (x : ℝ)) ^ 3 * Real.log |(discr K : ℝ)|) := by
  have h := abs_card_split_sub_sum_inv_log_le hERH (X := x + 1) (by omega)
  have hsucc := errShape_succ_le (K := K) hx
  have hA := errShape_ge K hx
  have hI := abs_sum_inv_log_sub_integral_le hx
  set n : ℝ := (Module.finrank ℚ K : ℝ)
  have hn1 : 1 ≤ n := one_le_finrank_real K
  have hn_pos : 0 < n := by linarith
  have hint : (∫ t in (2 : ℝ)..(x : ℝ), 1 / (n * Real.log t)) =
      (∫ t in (2 : ℝ)..(x : ℝ), 1 / Real.log t) / n := by
    rw [← intervalIntegral.integral_div]
    congr 1
    funext t
    rw [div_div, mul_comm]
  rw [hint]
  set S : ℝ := ∑ m ∈ Finset.Ico 2 (x + 1), 1 / Real.log (m : ℝ)
  set I : ℝ := ∫ t in (2 : ℝ)..(x : ℝ), 1 / Real.log t
  have hdiv : |S / n - I / n| ≤ 2 := by
    rw [← sub_div, abs_div, abs_of_pos hn_pos]
    exact (div_le_self (abs_nonneg _) hn1).trans hI
  have htri := abs_sub_le ((splitPrimeCounting K x : ℝ)) (S / n) (I / n)
  unfold splitPrimeCounting at htri ⊢
  nlinarith

/-- **(1c) `π_split` against `π(x) / [K:ℚ]`**: for every Galois number field `K` under verbatim
`ERH.ExtendedRiemannHypothesis K` and `ERH.ExtendedRiemannHypothesis ℚ`, and every `x ≥ 2`,
`|π_split(K, x) - π(x) / [K:ℚ]| ≤ 10^8 √x ([K:ℚ] (log x)^4 + (log x)^3 log |d_K|)`. -/
theorem abs_splitPrimeCounting_sub_primeCounting_div_le [IsGalois ℚ K]
    (hERH : ERH.ExtendedRiemannHypothesis K) (hERH_Q : ERH.ExtendedRiemannHypothesis ℚ)
    {x : ℕ} (hx : 2 ≤ x) :
    |(splitPrimeCounting K x : ℝ) - (Nat.primeCounting x : ℝ) / (Module.finrank ℚ K : ℝ)| ≤
      100000000 * Real.sqrt (x : ℝ) *
        ((Module.finrank ℚ K : ℝ) * (Real.log (x : ℝ)) ^ 4 +
          (Real.log (x : ℝ)) ^ 3 * Real.log |(discr K : ℝ)|) := by
  have h := abs_card_split_sub_card_prime_div_le hERH hERH_Q (X := x + 1) (by omega)
  have hsucc := errShape_succ_le (K := K) hx
  have hA := errShape_ge K hx
  have hpi : Nat.primeCounting x = ((Finset.range (x + 1)).filter Nat.Prime).card := by
    rw [Nat.primeCounting_eq_primeCounting'_succ, ← Nat.primesBelow_card_eq_primeCounting',
      Nat.primesBelow_eq_filter_range]
  rw [hpi]
  unfold splitPrimeCounting
  nlinarith

end Counting

/-! ### Part 5: Lagarias–Odlyzko-type bound for the least completely split prime -/

section LeastPrime

variable (K : Type*) [Field K] [NumberField K]

/-- The Lagarias–Odlyzko cut-off
`x_K = 2^100 ([K:ℚ] + log |d_K|)^2 (log (|d_K| + [K:ℚ] + 2))^8`. -/
def lagariasOdlyzkoBound : ℝ :=
  2 ^ 100 * ((Module.finrank ℚ K : ℝ) + Real.log |(discr K : ℝ)|) ^ 2 *
    (Real.log (|(discr K : ℝ)| + (Module.finrank ℚ K : ℝ) + 2)) ^ 8

/-- `1 ≤ log (|d_K| + [K:ℚ] + 2)`. -/
lemma one_le_log_discr_add :
    1 ≤ Real.log (|(discr K : ℝ)| + (Module.finrank ℚ K : ℝ) + 2) := by
  have hD := one_le_abs_discr K
  have hn := one_le_finrank_real K
  have h4 : (4 : ℝ) ≤ |(discr K : ℝ)| + (Module.finrank ℚ K : ℝ) + 2 := by linarith
  have hl4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have := Real.log_le_log (by norm_num) h4
  linarith [Real.log_two_gt_d9]

/-- **Minkowski**: `[K:ℚ] ≤ 3 log (|d_K| + [K:ℚ] + 2)` (from `NumberField.abs_discr_ge`). -/
lemma finrank_le_three_mul_log :
    (Module.finrank ℚ K : ℝ) ≤ 3 * Real.log (|(discr K : ℝ)| + (Module.finrank ℚ K : ℝ) + 2) := by
  have hΛ := one_le_log_discr_add K
  have hD := one_le_abs_discr K
  have hn := one_le_finrank_real K
  by_cases hK : Module.finrank ℚ K = 1
  · have hK' : (Module.finrank ℚ K : ℝ) = 1 := by rw [hK, Nat.cast_one]
    linarith
  · have h1 : 1 < Module.finrank ℚ K :=
      lt_of_le_of_ne (Nat.succ_le_of_lt Module.finrank_pos) (Ne.symm hK)
    have hmink := NumberField.abs_discr_ge h1
    have hpi : (2 : ℝ) ≤ 3 * Real.pi / 4 := by linarith [Real.pi_gt_three]
    have h2n : (2 : ℝ) ^ Module.finrank ℚ K ≤ (3 * Real.pi / 4) ^ Module.finrank ℚ K :=
      pow_le_pow_left₀ (by norm_num) hpi _
    have hcastD : ((|discr K| : ℤ) : ℝ) = |(discr K : ℝ)| := Int.cast_abs
    have hD' : (4 / 9 : ℝ) * 2 ^ Module.finrank ℚ K ≤ |(discr K : ℝ)| := by
      have : (4 / 9 : ℝ) * 2 ^ Module.finrank ℚ K ≤ (4 / 9 : ℝ) * (3 * Real.pi / 4) ^
          Module.finrank ℚ K := by linarith
      exact this.trans (hcastD ▸ hmink)
    have hsq : (2 : ℝ) ^ Module.finrank ℚ K ≤
        (|(discr K : ℝ)| + (Module.finrank ℚ K : ℝ) + 2) ^ 2 := by
      nlinarith
    have hlog := Real.log_le_log (by positivity) hsq
    rw [Real.log_pow, Real.log_pow] at hlog
    have hlog2 : (2 / 3 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    push_cast at hlog
    nlinarith

variable {K}

/-- **Main term beats the total error**: for every `N` with `x_K ≤ N ≤ 2 x_K`,
`600000 √N ([K:ℚ] (log N)^4 + (log N)^3 log |d_K|) < N / [K:ℚ]`. -/
theorem total_error_lt_mainTerm {N : ℕ} (hN₁ : lagariasOdlyzkoBound K ≤ (N : ℝ))
    (hN₂ : (N : ℝ) ≤ 2 * lagariasOdlyzkoBound K) :
    600000 * Real.sqrt (N : ℝ) *
        ((Module.finrank ℚ K : ℝ) * (Real.log (N : ℝ)) ^ 4 +
          (Real.log (N : ℝ)) ^ 3 * Real.log |(discr K : ℝ)|) <
      (N : ℝ) / (Module.finrank ℚ K : ℝ) := by
  set n : ℝ := (Module.finrank ℚ K : ℝ)
  set D : ℝ := |(discr K : ℝ)|
  set lD : ℝ := Real.log D
  set M : ℝ := n + lD
  set Λ : ℝ := Real.log (D + n + 2)
  set L : ℝ := Real.log (N : ℝ)
  set s : ℝ := Real.sqrt (N : ℝ)
  have hn1 : 1 ≤ n := one_le_finrank_real K
  have hD1 : 1 ≤ D := one_le_abs_discr K
  have hlD : 0 ≤ lD := Real.log_nonneg hD1
  have hM1 : 1 ≤ M := by linarith
  have hΛ1 : 1 ≤ Λ := one_le_log_discr_add K
  have hnΛ : n ≤ 3 * Λ := finrank_le_three_mul_log K
  have hlDΛ : lD ≤ Λ := Real.log_le_log (by linarith) (by linarith)
  have hMΛ : M ≤ 4 * Λ := by linarith
  have hy : lagariasOdlyzkoBound K = 2 ^ 100 * M ^ 2 * Λ ^ 8 := rfl
  rw [hy] at hN₁ hN₂
  have hM2 : 1 ≤ M ^ 2 := one_le_pow₀ hM1
  have hΛ8 : 1 ≤ Λ ^ 8 := one_le_pow₀ hΛ1
  have hy1 : (2 : ℝ) ^ 100 ≤ 2 ^ 100 * M ^ 2 * Λ ^ 8 := by
    have : (1 : ℝ) ≤ M ^ 2 * Λ ^ 8 := one_le_mul_of_one_le_of_one_le hM2 hΛ8
    nlinarith
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by
    have : (3 : ℝ) ≤ 2 ^ 100 := by norm_num
    linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  -- `1 ≤ log N`.
  have hL1 : 1 ≤ L := by
    have hexp : Real.exp 1 ≤ (N : ℝ) := by linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) hexp
    rwa [Real.log_exp] at this
  have hL0 : 0 ≤ L := by linarith
  -- `log N ≤ 105 log 2 + 10 log Λ`.
  have hlogM : Real.log M ≤ 2 * Real.log 2 + Real.log Λ := by
    have h1 := Real.log_le_log (by linarith) hMΛ
    rw [Real.log_mul (by norm_num) (by linarith),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at h1
    push_cast at h1
    linarith
  have hL_le : L ≤ 105 * Real.log 2 + 10 * Real.log Λ := by
    have h1 : L ≤ Real.log (2 ^ 101 * M ^ 2 * Λ ^ 8) := by
      refine Real.log_le_log hN_pos ?_
      have : (2 : ℝ) ^ 101 * M ^ 2 * Λ ^ 8 = 2 * (2 ^ 100 * M ^ 2 * Λ ^ 8) := by ring
      linarith
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
      (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at h1
    push_cast at h1
    linarith
  -- `log Λ ≤ 2 √Λ`.
  have hsΛ1 : 1 ≤ Real.sqrt Λ := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt hΛ1
  have hlogΛ : Real.log Λ ≤ 2 * Real.sqrt Λ := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt Λ by linarith)
    rw [Real.log_sqrt (by linarith)] at h1
    linarith
  have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hL93 : L ≤ 93 * Real.sqrt Λ := by nlinarith
  have hL4 : L ^ 4 ≤ 93 ^ 4 * Λ ^ 2 := by
    have h1 := pow_le_pow_left₀ hL0 hL93 4
    have h2 : (93 * Real.sqrt Λ) ^ 4 = 93 ^ 4 * Λ ^ 2 := by
      rw [mul_pow, show Real.sqrt Λ ^ 4 = (Real.sqrt Λ ^ 2) ^ 2 by ring,
        Real.sq_sqrt (by linarith)]
    linarith
  -- `√N ≥ 2^50 M Λ^4`.
  have hs : 2 ^ 50 * M * Λ ^ 4 ≤ s := by
    have h1 : Real.sqrt ((2 ^ 50 * M * Λ ^ 4) ^ 2) = 2 ^ 50 * M * Λ ^ 4 :=
      Real.sqrt_sq (by positivity)
    rw [← h1]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s * s = (N : ℝ) := Real.mul_self_sqrt hN_pos.le
  -- The bracket is at most `L^4 M`.
  have hinner : n * L ^ 4 + L ^ 3 * lD ≤ L ^ 4 * M := by
    have : L ^ 3 ≤ L ^ 4 := pow_le_pow_right₀ hL1 (by norm_num)
    have : L ^ 3 * lD ≤ L ^ 4 * lD := mul_le_mul_of_nonneg_right this hlD
    nlinarith
  have hinner0 : 0 ≤ n * L ^ 4 + L ^ 3 * lD := by positivity
  have hstep1 : (n * L ^ 4 + L ^ 3 * lD) * n ≤ (93 ^ 4 * Λ ^ 2 * M) * (3 * Λ) := by
    have h1 : n * L ^ 4 + L ^ 3 * lD ≤ 93 ^ 4 * Λ ^ 2 * M := by nlinarith
    exact mul_le_mul h1 hnΛ (by linarith) (by positivity)
  have hΛ3 : Λ ^ 3 ≤ Λ ^ 4 := pow_le_pow_right₀ hΛ1 (by norm_num)
  have hpos : 0 < s * M * Λ ^ 3 := by
    have : 0 < s := by nlinarith
    positivity
  have hN_ge : 2 ^ 50 * (s * M * Λ ^ 3) ≤ (N : ℝ) := by
    rw [← hss]
    have h1 : 2 ^ 50 * M * Λ ^ 3 ≤ s := by
      have : 2 ^ 50 * M * Λ ^ 3 ≤ 2 ^ 50 * M * Λ ^ 4 := by
        have : (0 : ℝ) ≤ 2 ^ 50 * M := by positivity
        exact mul_le_mul_of_nonneg_left hΛ3 this
      linarith
    nlinarith
  have hconst : (600000 : ℝ) * (93 ^ 4 * 3) < 2 ^ 50 := by norm_num
  have hmain : 600000 * s * (n * L ^ 4 + L ^ 3 * lD) * n < (N : ℝ) := by
    calc 600000 * s * (n * L ^ 4 + L ^ 3 * lD) * n
        = 600000 * s * ((n * L ^ 4 + L ^ 3 * lD) * n) := by ring
      _ ≤ 600000 * s * ((93 ^ 4 * Λ ^ 2 * M) * (3 * Λ)) :=
          mul_le_mul_of_nonneg_left hstep1 (by positivity)
      _ = (600000 * (93 ^ 4 * 3)) * (s * M * Λ ^ 3) := by ring
      _ < 2 ^ 50 * (s * M * Λ ^ 3) := mul_lt_mul_of_pos_right hconst hpos
      _ ≤ (N : ℝ) := hN_ge
  rw [lt_div_iff₀ (by linarith)]
  exact hmain

/-- **Explicit main-term domination**: for every `N` with `x_K ≤ N ≤ 2 x_K`, the main term
`N / [K:ℚ]` strictly exceeds the prime-power error `4 √N (log N)^2`, plus the ramified-prime error
`log |d_K|`, plus the ERH explicit-formula error
`570000 √N ([K:ℚ] (log N)^4 + (log N)^3 log |d_K|) / [K:ℚ]`. -/
theorem error_components_lt_mainTerm {N : ℕ} (hN₁ : lagariasOdlyzkoBound K ≤ (N : ℝ))
    (hN₂ : (N : ℝ) ≤ 2 * lagariasOdlyzkoBound K) :
    4 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 + Real.log |(discr K : ℝ)| +
        570000 * Real.sqrt (N : ℝ) *
          ((Module.finrank ℚ K : ℝ) * (Real.log (N : ℝ)) ^ 4 +
            (Real.log (N : ℝ)) ^ 3 * Real.log |(discr K : ℝ)|) / (Module.finrank ℚ K : ℝ) <
      (N : ℝ) / (Module.finrank ℚ K : ℝ) := by
  have hy1 : (2 : ℝ) ≤ lagariasOdlyzkoBound K := by
    have hM : 1 ≤ (Module.finrank ℚ K : ℝ) + Real.log |(discr K : ℝ)| := by
      linarith [one_le_finrank_real K, Real.log_nonneg (one_le_abs_discr K)]
    have hΛ := one_le_log_discr_add K
    have hM2 := one_le_pow₀ (n := 2) hM
    have hΛ8 := one_le_pow₀ (n := 8) hΛ
    unfold lagariasOdlyzkoBound
    have : (1 : ℝ) ≤ ((Module.finrank ℚ K : ℝ) + Real.log |(discr K : ℝ)|) ^ 2 *
        (Real.log (|(discr K : ℝ)| + (Module.finrank ℚ K : ℝ) + 2)) ^ 8 :=
      one_le_mul_of_one_le_of_one_le hM2 hΛ8
    nlinarith
  have hN2 : 2 ≤ N := by exact_mod_cast hy1.trans hN₁
  exact (error_components_le K hN2).trans_lt (total_error_lt_mainTerm hN₁ hN₂)

/-- **(2) Lagarias–Odlyzko-type least completely split prime under ERH**: for every Galois
number field `K` under verbatim `ERH.ExtendedRiemannHypothesis K`, some prime `p` splits completely
in `K` with `p ≤ 2^100 ([K:ℚ] + log |d_K|)^2 (log (|d_K| + [K:ℚ] + 2))^8`. -/
theorem exists_splitsCompletely_le [IsGalois ℚ K] (hERH : ERH.ExtendedRiemannHypothesis K) :
    ∃ p : ℕ, p.Prime ∧ splitsCompletely K p ∧
      (p : ℝ) ≤ 2 ^ 100 * ((Module.finrank ℚ K : ℝ) + Real.log |(discr K : ℝ)|) ^ 2 *
        (Real.log (|(discr K : ℝ)| + (Module.finrank ℚ K : ℝ) + 2)) ^ 8 := by
  set y : ℝ := lagariasOdlyzkoBound K with hy_def
  have hy1 : (1 : ℝ) ≤ y := by
    have hM : 1 ≤ (Module.finrank ℚ K : ℝ) + Real.log |(discr K : ℝ)| := by
      linarith [one_le_finrank_real K, Real.log_nonneg (one_le_abs_discr K)]
    have hΛ := one_le_log_discr_add K
    have hM2 := one_le_pow₀ (n := 2) hM
    have hΛ8 := one_le_pow₀ (n := 8) hΛ
    have : (1 : ℝ) ≤ ((Module.finrank ℚ K : ℝ) + Real.log |(discr K : ℝ)|) ^ 2 *
        (Real.log (|(discr K : ℝ)| + (Module.finrank ℚ K : ℝ) + 2)) ^ 8 :=
      one_le_mul_of_one_le_of_one_le hM2 hΛ8
    rw [hy_def]
    unfold lagariasOdlyzkoBound
    nlinarith
  set N : ℕ := ⌈y⌉₊ with hN_def
  have hN₁ : y ≤ (N : ℝ) := Nat.le_ceil y
  have hN_lt : (N : ℝ) < y + 1 := Nat.ceil_lt_add_one (by linarith)
  have hN₂ : (N : ℝ) ≤ 2 * y := by linarith
  have hN2 : 2 ≤ N := by
    have h := error_components_lt_mainTerm (K := K) hN₁ hN₂
    by_contra hlt
    push Not at hlt
    have hN1 : (N : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp hlt
    have hy2 : (2 : ℝ) ≤ y := by
      rw [hy_def]; unfold lagariasOdlyzkoBound
      have hM : 1 ≤ (Module.finrank ℚ K : ℝ) + Real.log |(discr K : ℝ)| := by
        linarith [one_le_finrank_real K, Real.log_nonneg (one_le_abs_discr K)]
      have hΛ := one_le_log_discr_add K
      have hM2 := one_le_pow₀ (n := 2) hM
      have hΛ8 := one_le_pow₀ (n := 8) hΛ
      have : (1 : ℝ) ≤ ((Module.finrank ℚ K : ℝ) + Real.log |(discr K : ℝ)|) ^ 2 *
          (Real.log (|(discr K : ℝ)| + (Module.finrank ℚ K : ℝ) + 2)) ^ 8 :=
        one_le_mul_of_one_le_of_one_le hM2 hΛ8
      nlinarith
    linarith
  have hθ := abs_sum_log_split_sub_le hERH hN2
  have hlt := total_error_lt_mainTerm (K := K) hN₁ hN₂
  have hpos : 0 < ∑ p ∈ (Finset.range N).filter (splitsCompletely K), Real.log (p : ℝ) := by
    have := (abs_le.mp hθ).1
    linarith
  obtain ⟨p, hp⟩ : ((Finset.range N).filter (splitsCompletely K)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨hpN, hsp⟩ := Finset.mem_filter.mp hp
  refine ⟨p, hsp.1, hsp, ?_⟩
  have hp1 : p + 1 ≤ N := Finset.mem_range.mp hpN
  have hp1R : (p : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hp1
  have : (p : ℝ) ≤ y := by linarith
  exact this

end LeastPrime

end

end ChebotarevSplitERH
