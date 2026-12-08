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

public import FormalConjecturesProofs.Artin.DedekindExplicitFormula
public import FormalConjecturesProofs.Artin.KummerDiscriminant
public import FormalConjecturesProofs.Artin.KummerSplitting
public import FormalConjecturesProofs.Artin.LayerA

/-!
# Target 1 & Target 3 End-to-End ERH Reduction (`ERHReduction`)

Bridges the `ARTIN-B4` Borel–Carathéodory explicit formula `psiDedekind_sub_id_le_of_completed`
(with `(log x)^4` / `(log x)^3 * log |discr K|` error), `ARTIN-B1` (`KummerDiscriminant`),
`ARTIN-H2` (`KummerSplitting`), and `LayerA` (Hooley's four-range sieve with Range 2/3 cutoff
shifted from `√x / (log x)^2` to `√x / (log x)^6`) to prove:
- All four conditional Artin primitive-root density theorems (`parts.i`, `parts.ii`,
  `variants.part_ii_power_squarefreePart_not_modeq_one`,
  `variants.part_ii_power_squarefreePart_modeq_one`), and
- Target 3 (Erdős 985 `a = 2`: `{p | p.Prime ∧ orderOf (2 : ZMod p) = p - 1}.Infinite`),
directly from verbatim `ERH.ExtendedRiemannHypothesis` and `HasCompletedDedekindZeta` on the
squarefree Kummer fields `KummerField a k`.
-/

@[expose] public section

set_option autoImplicit false

open ArtinLayerA Complex Filter NumberField Topology
open scoped BigOperators Classical

namespace ArtinLayerB

noncomputable section

/-! ### Part 1: Polylogarithmic Hooley Splitting Bound from `ARTIN-B4` -/

/-- Polylogarithmic variant of Hooley's H4 splitting bound, directly produced by `ARTIN-B4`'s
zero-Hadamard Borel–Carathéodory explicit formula (`(log x)^3 * log(2k(|a|+1)x)`). -/
def HooleySplittingBoundPoly (a : ℤ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ), Squarefree k → ∀ (x : ℕ), 2 ≤ x →
    |(splitCount a k x : ℝ) - (primeCountLt x : ℝ) / (kummerDeg a k : ℝ)| ≤
      C * (Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 3 *
            Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1) * (x : ℝ)) +
          Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1)))

private lemma kummerField_isGalois (a : ℤ) (k : ℕ) : IsGalois ℚ (KummerField a k) :=
  IsGalois.mk

private lemma kummerDeg_one (a : ℤ) : kummerDeg a 1 = 1 := by
  unfold kummerDeg
  set P : Polynomial ℚ := Polynomial.X ^ 1 - Polynomial.C (a : ℚ)
  have hP_ne : P ≠ 0 := by
    simpa [P, pow_one] using Polynomial.X_sub_C_ne_zero (a : ℚ)
  have htop : (⊤ : Subalgebra ℚ P.SplittingField) = ⊥ := by
    rw [← Polynomial.SplittingField.adjoin_rootSet P, eq_bot_iff, Algebra.adjoin_le_iff]
    intro x hx
    rw [Polynomial.mem_rootSet_of_ne hP_ne] at hx
    simp only [P, Polynomial.aeval_sub, pow_one, Polynomial.aeval_X,
      Polynomial.aeval_C, sub_eq_zero] at hx
    rw [hx]
    exact Algebra.mem_bot.mpr ⟨(a : ℚ), rfl⟩
  have hsurj : Function.Surjective (Algebra.linearMap ℚ P.SplittingField) := fun v => by
    have hv : v ∈ (⊥ : Subalgebra ℚ P.SplittingField) := htop ▸ Algebra.mem_top
    rcases Algebra.mem_bot.mp hv with ⟨r, rfl⟩
    exact ⟨r, rfl⟩
  have heq := LinearEquiv.finrank_eq
    (LinearEquiv.ofBijective (Algebra.linearMap ℚ P.SplittingField)
      ⟨RingHom.injective (algebraMap ℚ P.SplittingField), hsurj⟩)
  rw [← heq, Module.finrank_self]

private lemma mem_primesOverFinset_iff_isMaximal (L : Type*) [Field L] [NumberField L] {p : ℕ}
    (hp : p.Prime) (P : Ideal (𝓞 L)) :
    P ∈ IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 L) ↔
      P.IsMaximal ∧ (p : 𝓞 L) ∈ P := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hne : Ideal.span {(p : ℤ)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact hpZ.ne_zero
  have : (Ideal.span {(p : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible hpZ.irreducible
  rw [IsDedekindDomain.mem_primesOverFinset_iff hne]
  constructor
  · rintro ⟨hP, hlies⟩
    have hmem : (p : 𝓞 L) ∈ P := by
      simpa using (Ideal.liesOver_span_iff hP.ne_top hpZ).mp hlies
    have hbot : P ≠ ⊥ := by
      intro hb
      rw [hb, Ideal.mem_bot] at hmem
      exact hp.ne_zero (by exact_mod_cast hmem)
    exact ⟨hP.isMaximal hbot, hmem⟩
  · rintro ⟨hP, hmem⟩
    exact ⟨hP.isPrime, (Ideal.liesOver_span_iff hP.ne_top hpZ).mpr (by simpa using hmem)⟩

private lemma card_primesOverFinset_mul (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
    {p : ℕ} (hp : p.Prime) :
    (IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 L)).card *
      ((Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 L) *
        (Ideal.span {(p : ℤ)}).inertiaDegIn (𝓞 L)) = Module.finrank ℚ L := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hne : Ideal.span {(p : ℤ)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact hpZ.ne_zero
  have : (Ideal.span {(p : ℤ)}).IsMaximal :=
    ((Ideal.span_singleton_prime hpZ.ne_zero).mpr hpZ).isMaximal hne
  rw [← Set.ncard_coe_finset, IsDedekindDomain.coe_primesOverFinset hne,
    Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn _ _ Gal(L/ℚ),
    IsGaloisGroup.card_eq_finrank Gal(L/ℚ) ℚ L]

open Classical in
private lemma dedekindVonMangoldt_kummer_prime {a : ℤ} (ha0 : a ≠ 0) {k p : ℕ} (hk : 1 ≤ k)
    (hp : p.Prime) (hpk : ¬(p ∣ k)) (hpa : ¬((p : ℤ) ∣ a)) :
    dedekindVonMangoldt (KummerField a k) p =
      if splitsInKummer a k p then (kummerDeg a k : ℝ) * Real.log (p : ℝ) else 0 := by
  let L := KummerField a k
  have : IsGalois ℚ L := kummerField_isGalois a k
  let S : Finset (Ideal (𝓞 L)) := IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 L)
  have hiff : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 L),
      (∃ m : ℕ, 1 ≤ m ∧ (Ideal.absNorm v.asIdeal) ^ m = p) ↔ Ideal.absNorm v.asIdeal = p := by
    intro v
    constructor
    · rintro ⟨m, hm1, hm⟩
      have hgt1 : 1 < Ideal.absNorm v.asIdeal := one_lt_absNorm_of_heightOne L v
      have hdvd : Ideal.absNorm v.asIdeal ∣ p := by
        rw [← hm]; exact dvd_pow_self _ (by omega)
      exact ((Nat.dvd_prime hp).mp hdvd).resolve_left (by omega)
    · intro heq; exact ⟨1, le_rfl, by simpa using heq⟩
  -- Compute the sum over `v : HeightOneSpectrum (𝓞 L)` by restricting to `S.filter (absNorm = p)`.
  let T : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 L)) :=
    (S.filter fun P => Ideal.absNorm P = p).attach.map
      ⟨fun ⟨P, hP⟩ =>
        have hP' := Finset.mem_filter.mp hP
        have hmax := ((mem_primesOverFinset_iff_isMaximal L hp P).mp hP'.1).1
        have hne : P ≠ ⊥ := by
          intro hb
          have hmem := ((mem_primesOverFinset_iff_isMaximal L hp P).mp hP'.1).2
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
        (mem_primesOverFinset_iff_isMaximal L hp v.asIdeal).mpr
          ⟨v.isMaximal, mem_of_absNorm_eq_prime hnorm⟩
      refine ⟨⟨v.asIdeal, Finset.mem_filter.mpr ⟨hmemS, hnorm⟩⟩, Finset.mem_attach _ _, ?_⟩
      exact IsDedekindDomain.HeightOneSpectrum.ext rfl
    simp only [hnot, ↓reduceIte])]
  have hsum_T : (∑ v ∈ T, if ∃ m : ℕ, 1 ≤ m ∧ (Ideal.absNorm v.asIdeal) ^ m = p then
        Real.log (Ideal.absNorm v.asIdeal) else 0) =
      ((S.filter fun P => Ideal.absNorm P = p).card : ℝ) * Real.log (p : ℝ) := by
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
  rw [hsum_T]
  have hcard : (S.filter fun P => Ideal.absNorm P = p).card =
      if splitsInKummer a k p then kummerDeg a k else 0 := by
    split_ifs with hs
    · rw [Finset.filter_true_of_mem]
      · have h := card_primesOverFinset_mul L hp
        obtain ⟨P, hPmax, hpP⟩ := exists_maximal_mem_prime L hp
        have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
        have : P.IsPrime := hPmax.isPrime
        have : P.LiesOver (Ideal.span {(p : ℤ)}) :=
          (Ideal.liesOver_span_iff hPmax.ne_top hpZ).mpr (by simpa using hpP)
        have he : (Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 L) = 1 := by
          rw [Ideal.ramificationIdxIn_eq_ramificationIdx _ P Gal(L/ℚ)]
          have : Algebra.IsUnramifiedAt ℤ P :=
            (NumberField.not_dvd_discr_iff_forall_mem L (𝓞 L) hpZ).mp
              (not_dvd_discr_kummerField ha0 hk hp hpk hpa) P hPmax.isPrime (by simpa using hpP)
          exact Ideal.ramificationIdx_eq_one P ℤ
        have hf : (Ideal.span {(p : ℤ)}).inertiaDegIn (𝓞 L) = 1 := by
          rw [Ideal.inertiaDegIn_eq_inertiaDeg _ P Gal(L/ℚ)]
          have hn := Ideal.natAbs_pow_inertiaDeg (p : ℤ) P
          rw [Int.natAbs_natCast, absNorm_eq_prime_of_splitsInKummer ha0 hk hpk hs hPmax hpP] at hn
          exact Nat.pow_right_injective hp.two_le (hn.trans (pow_one p).symm)
        rw [he, hf, mul_one, mul_one] at h
        exact h
      · intro P hP
        obtain ⟨hmax, hmem⟩ := (mem_primesOverFinset_iff_isMaximal L hp P).mp hP
        exact absNorm_eq_prime_of_splitsInKummer ha0 hk hpk hs hmax hmem
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro P hP hnorm
      obtain ⟨hmax, -⟩ := (mem_primesOverFinset_iff_isMaximal L hp P).mp hP
      exact hs ((splitsInKummer_iff_exists_absNorm_eq ha0 hk hp hpk hpa).mpr ⟨P, hmax, hnorm⟩)
  rw [hcard]
  split_ifs <;> simp

private lemma sum_log_primeFactors_le (N : ℕ) (hN : 1 ≤ N) :
    (∑ p ∈ N.primeFactors, Real.log (p : ℝ)) ≤ Real.log (N : ℝ) := by
  have hprod_le : (∏ p ∈ N.primeFactors, (p : ℝ)) ≤ (N : ℝ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd N)
  have hprod_pos : (0 : ℝ) < ∏ p ∈ N.primeFactors, (p : ℝ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  rw [← Real.log_prod fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero]
  exact Real.log_le_log hprod_pos hprod_le

private lemma psiDedekind_div_sub_sum_log_split_le {a : ℤ} (ha0 : a ≠ 0) {k : ℕ} (hk : 1 ≤ k)
    {x : ℕ} (hx : 2 ≤ x) :
    |psiDedekind (KummerField a k) (x : ℝ) / (kummerDeg a k : ℝ) -
      ∑ p ∈ (Finset.range x).filter (fun p => splitsInKummer a k p), Real.log (p : ℝ)| ≤
      4 * Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 2 +
        Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1)) := by
  classical
  let L := KummerField a k
  set n : ℝ := (kummerDeg a k : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr (Module.finrank_pos (R := ℚ) (M := L))
  have hxR : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hlogx_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by linarith)
  have hpsi_eq : psiDedekind L (x : ℝ) / n =
      ∑ m ∈ Finset.range x, dedekindVonMangoldt L m / n := by
    unfold psiDedekind
    rw [Nat.ceil_natCast, Finset.sum_div]
  have hsplit_eq : (∑ p ∈ (Finset.range x).filter (fun p => splitsInKummer a k p),
        Real.log (p : ℝ)) =
      ∑ m ∈ Finset.range x, if splitsInKummer a k m then Real.log (m : ℝ) else 0 := by
    rw [Finset.sum_filter]
  rw [hpsi_eq, hsplit_eq, ← Finset.sum_sub_distrib]
  -- Pointwise: every term in `Finset.range x` is `≥ 0` and vanishes on good primes (`p ∤ k * a`)!
  have hterm_nn : ∀ m ∈ Finset.range x,
      0 ≤ dedekindVonMangoldt L m / n - (if splitsInKummer a k m then Real.log (m : ℝ) else 0) := by
    intro m _
    split_ifs with hsp
    · have hmp : m.Prime := hsp.1
      have hma : ¬((m : ℤ) ∣ a) := hsp.2.1
      have hmk : ¬(m ∣ k) := by
        intro hd
        have h1 : m ∣ m - 1 := dvd_trans hd hsp.2.2.1
        have h2 : m ∣ 1 := (Nat.dvd_sub_iff_right hmp.pos dvd_rfl).mp h1
        exact hmp.not_dvd_one h2
      rw [dedekindVonMangoldt_kummer_prime ha0 hk hmp hmk hma]
      simp only [hsp, ↓reduceIte]
      have : n * Real.log (m : ℝ) / n = Real.log (m : ℝ) := mul_div_cancel_left₀ _ hn_pos.ne'
      linarith
    · rw [sub_zero]
      exact div_nonneg (dedekindVonMangoldt_nonneg L m) hn_pos.le
  rw [abs_of_nonneg (Finset.sum_nonneg hterm_nn)]
  -- Partition `Finset.range x` into: (good primes), (bad primes `p ∣ k * a.natAbs`), (non-primes).
  let badP : Finset ℕ := (k * a.natAbs).primeFactors
  let nonP : Finset ℕ := (Finset.range x).filter fun m =>
    ¬m.Prime ∧ dedekindVonMangoldt L m ≠ 0
  have hsub : (Finset.range x).filter (fun m =>
      dedekindVonMangoldt L m / n - (if splitsInKummer a k m then Real.log (m : ℝ) else 0) ≠ 0) ⊆
      badP ∪ nonP := by
    intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hmx, hne⟩
    rw [Finset.mem_union]
    by_cases hmp : m.Prime
    · left
      have hbad : m ∣ k ∨ (m : ℤ) ∣ a := by
        by_contra hgood
        push Not at hgood
        apply hne
        rw [dedekindVonMangoldt_kummer_prime ha0 hk hmp hgood.1 hgood.2]
        split_ifs
        · rw [mul_div_cancel_left₀ _ hn_pos.ne', sub_self]
        · simp
      have ha_pos : a.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr ha0
      refine Nat.mem_primeFactors.mpr ⟨hmp, ?_, Nat.mul_ne_zero (by omega) ha_pos⟩
      rcases hbad with h1 | h2
      · exact dvd_mul_of_dvd_left h1 _
      · exact dvd_mul_of_dvd_right (Int.ofNat_dvd_left.mp h2) _
    · right
      refine Finset.mem_filter.mpr ⟨hmx, hmp, fun h0 => hne ?_⟩
      have hnot : ¬splitsInKummer a k m := fun hs => hmp hs.1
      simp [h0, hnot]
  have hsum_le : (∑ m ∈ Finset.range x,
        (dedekindVonMangoldt L m / n - (if splitsInKummer a k m then Real.log (m : ℝ) else 0))) ≤
      (∑ p ∈ badP, Real.log (p : ℝ)) + ∑ m ∈ nonP, Real.log (x : ℝ) := by
    have hfilt : (∑ m ∈ Finset.range x,
          (dedekindVonMangoldt L m / n - (if splitsInKummer a k m then Real.log (m : ℝ) else 0))) =
        ∑ m ∈ (Finset.range x).filter (fun m =>
          dedekindVonMangoldt L m / n -
            (if splitsInKummer a k m then Real.log (m : ℝ) else 0) ≠ 0),
          (dedekindVonMangoldt L m / n -
            (if splitsInKummer a k m then Real.log (m : ℝ) else 0)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases h : dedekindVonMangoldt L m / n -
          (if splitsInKummer a k m then Real.log (m : ℝ) else 0) = 0
      · simp [h]
      · simp [h]
    rw [hfilt]
    have h1 : (∑ m ∈ (Finset.range x).filter (fun m =>
          dedekindVonMangoldt L m / n -
            (if splitsInKummer a k m then Real.log (m : ℝ) else 0) ≠ 0),
          (dedekindVonMangoldt L m / n -
            (if splitsInKummer a k m then Real.log (m : ℝ) else 0))) ≤
        ∑ m ∈ badP ∪ nonP,
          (dedekindVonMangoldt L m / n -
            (if splitsInKummer a k m then Real.log (m : ℝ) else 0)) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun m hm _ => ?_
      split_ifs with hsp
      · have hmp : m.Prime := hsp.1
        have hma : ¬((m : ℤ) ∣ a) := hsp.2.1
        have hmk : ¬(m ∣ k) := by
          intro hd
          exact hmp.not_dvd_one ((Nat.dvd_sub_iff_right hmp.pos dvd_rfl).mp
            (dvd_trans hd hsp.2.2.1))
        rw [dedekindVonMangoldt_kummer_prime ha0 hk hmp hmk hma]
        have hdiv : (kummerDeg a k : ℝ) * Real.log (m : ℝ) / n = Real.log (m : ℝ) :=
          mul_div_cancel_left₀ _ hn_pos.ne'
        simp only [hsp, ↓reduceIte, hdiv, sub_self, le_rfl]
      · rw [sub_zero]
        exact div_nonneg (dedekindVonMangoldt_nonneg L m) hn_pos.le
    have h2 : (∑ m ∈ badP ∪ nonP,
          (dedekindVonMangoldt L m / n -
            (if splitsInKummer a k m then Real.log (m : ℝ) else 0))) ≤
        (∑ p ∈ badP, dedekindVonMangoldt L p / n) + ∑ m ∈ nonP, dedekindVonMangoldt L m / n := by
      have hunion := Finset.sum_union_inter (s₁ := badP) (s₂ := nonP)
        (f := fun m => dedekindVonMangoldt L m / n -
          (if splitsInKummer a k m then Real.log (m : ℝ) else 0))
      have hinter_nn : 0 ≤ ∑ m ∈ badP ∩ nonP,
          (dedekindVonMangoldt L m / n -
            (if splitsInKummer a k m then Real.log (m : ℝ) else 0)) := by
        refine Finset.sum_nonneg fun m hm => ?_
        have hnp : ¬m.Prime := (Finset.mem_filter.mp (Finset.mem_inter.mp hm).2).2.1
        have hnot : ¬splitsInKummer a k m := fun hs => hnp hs.1
        simp only [hnot, ↓reduceIte, sub_zero]
        exact div_nonneg (dedekindVonMangoldt_nonneg L m) hn_pos.le
      have hdrop : ∀ s : Finset ℕ, (∑ m ∈ s,
            (dedekindVonMangoldt L m / n -
              (if splitsInKummer a k m then Real.log (m : ℝ) else 0))) ≤
          ∑ m ∈ s, dedekindVonMangoldt L m / n := fun s =>
        Finset.sum_le_sum fun m _ => by
          split_ifs with hsp
          · have : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hsp.1.one_lt.le)
            linarith
          · linarith
      linarith [hdrop badP, hdrop nonP]
    have hbad_le : (∑ p ∈ badP, dedekindVonMangoldt L p / n) ≤ ∑ p ∈ badP, Real.log (p : ℝ) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).pos
      rw [div_le_iff₀ hn_pos, mul_comm]
      exact dedekindVonMangoldt_le L hp1
    have hnon_le : (∑ m ∈ nonP, dedekindVonMangoldt L m / n) ≤ ∑ m ∈ nonP, Real.log (x : ℝ) := by
      refine Finset.sum_le_sum fun m hm => ?_
      rcases Finset.mem_filter.mp hm with ⟨hmx, _, hne⟩
      have hm1 : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with rfl | hpos
        · exact absurd (dedekindVonMangoldt_zero L) hne
        · exact hpos
      have hm_le_x : (m : ℝ) ≤ (x : ℝ) := by exact_mod_cast (Finset.mem_range.mp hmx).le
      rw [div_le_iff₀ hn_pos, mul_comm]
      exact (dedekindVonMangoldt_le L hm1).trans
        (mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast hm1) hm_le_x) hn_pos.le)
    linarith
  -- Bound the bad-prime sum by `log (2 * k * (|a| + 1))`.
  have hbad_bound : (∑ p ∈ badP, Real.log (p : ℝ)) ≤
      Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1)) := by
    have hka_pos : 1 ≤ k * a.natAbs := Nat.mul_pos hk (Int.natAbs_pos.mpr ha0)
    refine (sum_log_primeFactors_le (k * a.natAbs) hka_pos).trans ?_
    refine Real.log_le_log (by exact_mod_cast hka_pos) ?_
    push_cast
    have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have haR : (0 : ℝ) ≤ (a.natAbs : ℝ) := Nat.cast_nonneg _
    nlinarith
  -- Bound `nonP.card ≤ 4 * √x * log x` (every `m ∈ nonP` is `p^r` with `p ≤ √x`, `2 ≤ r ≤ log₂ x`).
  have hnon_card : (nonP.card : ℝ) ≤ 4 * Real.sqrt (x : ℝ) * Real.log (x : ℝ) := by
    let P : Finset ℕ := Finset.Icc 2 (Nat.sqrt x)
    let E : Finset ℕ := Finset.Icc 2 (Nat.log 2 x)
    have hcov : nonP ⊆ (P ×ˢ E).image (fun pr => pr.1 ^ pr.2) := by
      intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hmx, hnotP, hne⟩
      have hmx' : m < x := Finset.mem_range.mp hmx
      have hex : ∃ v : IsDedekindDomain.HeightOneSpectrum (𝓞 L),
          ∃ r : ℕ, 1 ≤ r ∧ (Ideal.absNorm v.asIdeal) ^ r = m := by
        by_contra hno
        apply hne
        unfold dedekindVonMangoldt
        have hzero : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 L),
            (if ∃ r : ℕ, 1 ≤ r ∧ (Ideal.absNorm v.asIdeal) ^ r = m then
              Real.log (Ideal.absNorm v.asIdeal) else 0) = 0 := fun v =>
          ite_eq_right fun h => absurd ⟨v, h⟩ hno
        simp_rw [hzero, tsum_zero]
      rcases hex with ⟨v, r, hr1, hr_eq⟩
      set p : Nat.Primes := primeUnder L v
      have : v.asIdeal.IsMaximal := v.isMaximal
      have : v.asIdeal.IsPrime := v.isPrime
      have : v.asIdeal.LiesOver (Ideal.span {((p : ℕ) : ℤ)}) :=
        ⟨(under_eq_span_primeUnder L v).symm⟩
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
      have hp_le : (p : ℕ) ≤ Nat.sqrt x := by
        rw [Nat.le_sqrt]
        calc (p : ℕ) * (p : ℕ) = (p : ℕ) ^ 2 := (sq _).symm
          _ ≤ (p : ℕ) ^ (f * r) := Nat.pow_le_pow_right p.prop.pos hfr2
          _ = m := hm_pow
          _ ≤ x := hmx'.le
      have hfr_le : f * r ≤ Nat.log 2 x := by
        refine Nat.le_log_of_pow_le (by norm_num) ?_
        calc 2 ^ (f * r) ≤ (p : ℕ) ^ (f * r) := Nat.pow_le_pow_left p.prop.two_le _
          _ = m := hm_pow
          _ ≤ x := hmx'.le
      rw [Finset.mem_image]
      exact ⟨((p : ℕ), f * r), Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨p.prop.two_le, hp_le⟩, Finset.mem_Icc.mpr ⟨hfr2, hfr_le⟩⟩, hm_pow⟩
    have hcard_nat : nonP.card ≤ Nat.sqrt x * Nat.log 2 x := by
      calc nonP.card ≤ ((P ×ˢ E).image (fun pr => pr.1 ^ pr.2)).card := Finset.card_le_card hcov
        _ ≤ (P ×ˢ E).card := Finset.card_image_le
        _ = P.card * E.card := Finset.card_product P E
        _ ≤ Nat.sqrt x * Nat.log 2 x := by
            have hP : P.card ≤ Nat.sqrt x := by simp [P]
            have hE : E.card ≤ Nat.log 2 x := by simp [E]
            exact Nat.mul_le_mul hP hE
    have hsqrt_le : (Nat.sqrt x : ℝ) ≤ Real.sqrt (x : ℝ) := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
      exact_mod_cast Nat.sqrt_le x
    have hlog2_le : (Nat.log 2 x : ℝ) ≤ 4 * Real.log (x : ℝ) := by
      have hpow : (2 : ℝ) ^ (Nat.log 2 x) ≤ (x : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have hl := Real.log_le_log (by positivity) hpow
      rw [Real.log_pow] at hl
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      nlinarith
    calc (nonP.card : ℝ) ≤ (Nat.sqrt x : ℝ) * (Nat.log 2 x : ℝ) := by exact_mod_cast hcard_nat
      _ ≤ Real.sqrt (x : ℝ) * (4 * Real.log (x : ℝ)) :=
          mul_le_mul hsqrt_le hlog2_le (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
      _ = 4 * Real.sqrt (x : ℝ) * Real.log (x : ℝ) := by ring
  have hnon_sum :
      (∑ _m ∈ nonP, Real.log (x : ℝ)) ≤ 4 * Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 2 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    calc (nonP.card : ℝ) * Real.log (x : ℝ)
        ≤ (4 * Real.sqrt (x : ℝ) * Real.log (x : ℝ)) * Real.log (x : ℝ) :=
          mul_le_mul_of_nonneg_right hnon_card hlogx_pos.le
      _ = 4 * Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 2 := by ring
  linarith

/-- One-step telescoping Abel partial summation on `[2, x)`: if all partial sums
`|∑_{p < m} f p * log p| ≤ B` for `2 ≤ m ≤ x`, then `|∑_{p < x} f p| ≤ 2 * B`. -/
private lemma abel_sum_div_log_le (f : ℕ → ℝ) (hf0 : f 0 = 0) (hf1 : f 1 = 0)
    {x : ℕ} (hx : 2 ≤ x) {B : ℝ} (hB : 0 ≤ B)
    (hS : ∀ m : ℕ, 2 ≤ m → m ≤ x → |∑ p ∈ Finset.range m, f p * Real.log (p : ℝ)| ≤ B) :
    |∑ p ∈ Finset.range x, f p| ≤ 2 * B := by
  let S : ℕ → ℝ := fun m => ∑ p ∈ Finset.range m, f p * Real.log (p : ℝ)
  have hS2 : S 2 = 0 := by simp [S, Finset.sum_range_succ, hf0, hf1]
  -- Telescoping identity for every `m ≥ 2`:
  -- `∑_{p < m} f p = S m / log (m - 1) + ∑_{p ∈ Ico 2 (m - 1)} S (p + 1) * (1/log p - 1/log(p+1))`.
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
              (1 / Real.log (p : ℝ) - 1 / Real.log ((p + 1 : ℕ) : ℝ)) := (Finset.mul_sum _ _ _).symm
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

/-- **Key Layer B Bridge**: Verbatim `ERH` + `HasCompletedDedekindZeta` on all squarefree Kummer
fields `KummerField a k` implies `HooleySplittingBoundPoly a` with a universal constant! -/
theorem hooleySplittingBoundPoly_of_completed {a : ℤ} (ha0 : a ≠ 0)
    (hERH : ∀ k : ℕ, Squarefree k → ERH.ExtendedRiemannHypothesis (KummerField a k))
    (hcomp : ∀ k : ℕ, Squarefree k →
      ∃ Z ξ, HasCompletedDedekindZeta (KummerField a k) Z ξ) :
    HooleySplittingBoundPoly a := by
  refine ⟨10000000, by norm_num, fun k hksq x hx => ?_⟩
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hksq.ne_zero
  set n : ℝ := (kummerDeg a k : ℝ)
  have hn_ge1 : (1 : ℝ) ≤ n :=
    Nat.one_le_cast.mpr (Module.finrank_pos (R := ℚ) (M := KummerField a k))
  -- For `m ∈ [2, x]`, bound `|∑_{p < m, splits(a,k,p)} log p - m / n|` via `ARTIN-B4` + `B1`.
  have hmain_bound : ∀ k' : ℕ, Squarefree k' → ∀ m : ℕ, 2 ≤ m →
      |(∑ p ∈ (Finset.range m).filter (fun p => splitsInKummer a k' p), Real.log (p : ℝ)) -
        (m : ℝ) / (kummerDeg a k' : ℝ)| ≤
      1800000 * (Real.sqrt (m : ℝ) * (Real.log (m : ℝ)) ^ 3 *
          Real.log (2 * (k' : ℝ) * ((a.natAbs : ℝ) + 1) * (m : ℝ)) +
        Real.log (2 * (k' : ℝ) * ((a.natAbs : ℝ) + 1))) := by
    intro k' hk'sq m hm
    have hk'1 : 1 ≤ k' := Nat.pos_of_ne_zero hk'sq.ne_zero
    obtain ⟨Z, ξ, hZξ⟩ := hcomp k' hk'sq
    have hpsi := psiDedekind_sub_id_le_of_completed (KummerField a k') hZξ (hERH k' hk'sq)
      (by exact_mod_cast hm : (2 : ℝ) ≤ (m : ℝ))
    have hdiscr := log_abs_discr_kummerField_le ha0 hk'1
    have hgap := psiDedekind_div_sub_sum_log_split_le ha0 hk'1 hm
    set n' : ℝ := (kummerDeg a k' : ℝ)
    have hn'_pos : 0 < n' :=
      Nat.cast_pos.mpr (Module.finrank_pos (R := ℚ) (M := KummerField a k'))
    have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith)
    have hlogm_ge : (1 / 2 : ℝ) ≤ Real.log (m : ℝ) :=
      (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) ≤ Real.log 2).trans
        (Real.log_le_log (by norm_num) hmR)
    have hA_ge2 : (2 : ℝ) ≤ 2 * (k' : ℝ) * ((a.natAbs : ℝ) + 1) := by
      have : (1 : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hk'1
      have : (1 : ℝ) ≤ (a.natAbs : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) a.natAbs]
      nlinarith
    have hlogA_nn : 0 ≤ Real.log (2 * (k' : ℝ) * ((a.natAbs : ℝ) + 1)) :=
      Real.log_nonneg (by linarith)
    have hlog_split : Real.log (2 * (k' : ℝ) * ((a.natAbs : ℝ) + 1) * (m : ℝ)) =
        Real.log (2 * (k' : ℝ) * ((a.natAbs : ℝ) + 1)) + Real.log (m : ℝ) :=
      Real.log_mul (by linarith) (by linarith)
    have hdiv_psi : |psiDedekind (KummerField a k') (m : ℝ) / n' - (m : ℝ) / n'| ≤
        570000 * Real.sqrt (m : ℝ) *
          ((Real.log (m : ℝ)) ^ 4 +
            2 * (Real.log (m : ℝ)) ^ 3 * Real.log (2 * (k' : ℝ) * ((a.natAbs : ℝ) + 1))) := by
      rw [← sub_div, abs_div, abs_of_pos hn'_pos, div_le_iff₀ hn'_pos]
      have hstep : 570000 * Real.sqrt (m : ℝ) *
            (n' * (Real.log (m : ℝ)) ^ 4 +
              (Real.log (m : ℝ)) ^ 3 * Real.log |(NumberField.discr (KummerField a k') : ℝ)|) ≤
          570000 * Real.sqrt (m : ℝ) *
            ((Real.log (m : ℝ)) ^ 4 +
              2 * (Real.log (m : ℝ)) ^ 3 *
                Real.log (2 * (k' : ℝ) * ((a.natAbs : ℝ) + 1))) * n' := by
        have h1 : (Real.log (m : ℝ)) ^ 3 * Real.log |(NumberField.discr (KummerField a k') : ℝ)| ≤
            (Real.log (m : ℝ)) ^ 3 * (2 * n' * Real.log (2 * (k' : ℝ) * ((a.natAbs : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left hdiscr (by positivity)
        have h2 : n' * (Real.log (m : ℝ)) ^ 4 +
              (Real.log (m : ℝ)) ^ 3 * Real.log |(NumberField.discr (KummerField a k') : ℝ)| ≤
            ((Real.log (m : ℝ)) ^ 4 +
              2 * (Real.log (m : ℝ)) ^ 3 *
                Real.log (2 * (k' : ℝ) * ((a.natAbs : ℝ) + 1))) * n' := by
          linarith
        have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 570000 * Real.sqrt (m : ℝ) by positivity)
        linarith
      exact hpsi.trans hstep
    have htri :
        |(∑ p ∈ (Finset.range m).filter (fun p => splitsInKummer a k' p), Real.log (p : ℝ)) -
          (m : ℝ) / n'| ≤
        |psiDedekind (KummerField a k') (m : ℝ) / n' -
          ∑ p ∈ (Finset.range m).filter (fun p => splitsInKummer a k' p), Real.log (p : ℝ)| +
        |psiDedekind (KummerField a k') (m : ℝ) / n' - (m : ℝ) / n'| := by
      have heq :
          (∑ p ∈ (Finset.range m).filter (fun p => splitsInKummer a k' p), Real.log (p : ℝ)) -
            (m : ℝ) / n' =
          -(psiDedekind (KummerField a k') (m : ℝ) / n' -
            ∑ p ∈ (Finset.range m).filter (fun p => splitsInKummer a k' p), Real.log (p : ℝ)) +
          (psiDedekind (KummerField a k') (m : ℝ) / n' - (m : ℝ) / n') := by ring
      rw [heq]
      exact (abs_add_le _ _).trans (by rw [abs_neg])
    have hpow24 : (Real.log (m : ℝ)) ^ 2 ≤ 4 * (Real.log (m : ℝ)) ^ 4 := by
      have hsq : (1 / 4 : ℝ) ≤ (Real.log (m : ℝ)) ^ 2 := by nlinarith only [hlogm_ge]
      nlinarith only [hsq, sq_nonneg (Real.log (m : ℝ))]
    have hsq_term : 4 * Real.sqrt (m : ℝ) * (Real.log (m : ℝ)) ^ 2 ≤
        16 * Real.sqrt (m : ℝ) * (Real.log (m : ℝ)) ^ 4 := by
      nlinarith only [hpow24, Real.sqrt_nonneg (m : ℝ)]
    have hlog4_le : Real.sqrt (m : ℝ) * (Real.log (m : ℝ)) ^ 4 ≤
        Real.sqrt (m : ℝ) * (Real.log (m : ℝ)) ^ 3 *
          Real.log (2 * (k' : ℝ) * ((a.natAbs : ℝ) + 1) * (m : ℝ)) := by
      rw [hlog_split]
      have : 0 ≤ Real.sqrt (m : ℝ) * (Real.log (m : ℝ)) ^ 3 *
          Real.log (2 * (k' : ℝ) * ((a.natAbs : ℝ) + 1)) := by positivity
      linarith [show Real.sqrt (m : ℝ) * (Real.log (m : ℝ)) ^ 3 *
        (Real.log (2 * (k' : ℝ) * ((a.natAbs : ℝ) + 1)) + Real.log (m : ℝ)) =
        Real.sqrt (m : ℝ) * (Real.log (m : ℝ)) ^ 3 *
          Real.log (2 * (k' : ℝ) * ((a.natAbs : ℝ) + 1)) +
        Real.sqrt (m : ℝ) * (Real.log (m : ℝ)) ^ 4 by ring]
    have hlog3A_le : Real.sqrt (m : ℝ) * (Real.log (m : ℝ)) ^ 3 *
          Real.log (2 * (k' : ℝ) * ((a.natAbs : ℝ) + 1)) ≤
        Real.sqrt (m : ℝ) * (Real.log (m : ℝ)) ^ 3 *
          Real.log (2 * (k' : ℝ) * ((a.natAbs : ℝ) + 1) * (m : ℝ)) := by
      rw [hlog_split]
      have : 0 ≤ Real.sqrt (m : ℝ) * (Real.log (m : ℝ)) ^ 4 := by positivity
      linarith [show Real.sqrt (m : ℝ) * (Real.log (m : ℝ)) ^ 3 *
        (Real.log (2 * (k' : ℝ) * ((a.natAbs : ℝ) + 1)) + Real.log (m : ℝ)) =
        Real.sqrt (m : ℝ) * (Real.log (m : ℝ)) ^ 3 *
          Real.log (2 * (k' : ℝ) * ((a.natAbs : ℝ) + 1)) +
        Real.sqrt (m : ℝ) * (Real.log (m : ℝ)) ^ 4 by ring]
    have hbig : 570000 * Real.sqrt (m : ℝ) *
          ((Real.log (m : ℝ)) ^ 4 +
            2 * (Real.log (m : ℝ)) ^ 3 * Real.log (2 * (k' : ℝ) * ((a.natAbs : ℝ) + 1))) ≤
        1710000 * (Real.sqrt (m : ℝ) * (Real.log (m : ℝ)) ^ 3 *
          Real.log (2 * (k' : ℝ) * ((a.natAbs : ℝ) + 1) * (m : ℝ))) := by
      linarith only [hlog4_le, hlog3A_le]
    have hnn_big : 0 ≤ Real.sqrt (m : ℝ) * (Real.log (m : ℝ)) ^ 3 *
        Real.log (2 * (k' : ℝ) * ((a.natAbs : ℝ) + 1) * (m : ℝ)) := by
      rw [hlog_split]; positivity
    linarith only [htri, hgap, hdiv_psi, hsq_term, hlog4_le, hbig, hlogA_nn, hnn_big]
  -- Now apply `abel_sum_div_log_le` to `f(p) = 1_{splits(a,k,p)} - (1/n) * 1_{p.Prime}`!
  let f : ℕ → ℝ := fun p =>
    (if splitsInKummer a k p then (1 : ℝ) else 0) - (if p.Prime then (1 : ℝ) / n else 0)
  have hf0 : f 0 = 0 := by
    have h1 : ¬splitsInKummer a k 0 := fun h => Nat.not_prime_zero h.1
    simp [f, h1, Nat.not_prime_zero]
  have hf1 : f 1 = 0 := by
    have h1 : ¬splitsInKummer a k 1 := fun h => Nat.not_prime_one h.1
    simp [f, h1, Nat.not_prime_one]
  set B : ℝ := 4000000 * (Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 3 *
        Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1) * (x : ℝ)) +
      Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1)))
  have hB_nn : 0 ≤ B := by
    have hxR : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hlogx : 0 ≤ Real.log (x : ℝ) := Real.log_nonneg (by linarith)
    have hA2 : (2 : ℝ) ≤ 2 * (k : ℝ) * ((a.natAbs : ℝ) + 1) :=
      by nlinarith [Nat.cast_nonneg (α := ℝ) a.natAbs]
    have hlogA : 0 ≤ Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1)) :=
      Real.log_nonneg (by linarith)
    have hlogAx : 0 ≤ Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1) * (x : ℝ)) :=
      Real.log_nonneg (by nlinarith)
    positivity
  have hS_bound : ∀ m : ℕ, 2 ≤ m → m ≤ x → |∑ p ∈ Finset.range m, f p * Real.log (p : ℝ)| ≤ B := by
    intro m hm hmx
    have hsum_eq : (∑ p ∈ Finset.range m, f p * Real.log (p : ℝ)) =
        (∑ p ∈ (Finset.range m).filter (fun p => splitsInKummer a k p), Real.log (p : ℝ)) -
        (1 / n) * (∑ p ∈ (Finset.range m).filter Nat.Prime, Real.log (p : ℝ)) := by
      simp only [f, sub_mul, Finset.sum_sub_distrib, Finset.sum_filter]
      congr 1
      · refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
    rw [hsum_eq]
    -- Compare `∑_{p < m, p.Prime} log p` to `∑_{p < m, splits(a, 1, p)} log p` (diff: `p ∣ a`).
    have h1_diff : |(∑ p ∈ (Finset.range m).filter Nat.Prime, Real.log (p : ℝ)) -
          (∑ p ∈ (Finset.range m).filter (fun p => splitsInKummer a 1 p), Real.log (p : ℝ))| ≤
        Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1)) := by
      have hsub1 : (Finset.range m).filter (fun p => splitsInKummer a 1 p) ⊆
          (Finset.range m).filter Nat.Prime := fun p hp => by
        rcases Finset.mem_filter.mp hp with ⟨h1, h2⟩
        exact Finset.mem_filter.mpr ⟨h1, h2.1⟩
      rw [← Finset.sum_sdiff hsub1, add_sub_cancel_right]
      have hsdiff_sub : ((Finset.range m).filter Nat.Prime \
            (Finset.range m).filter (fun p => splitsInKummer a 1 p)) ⊆ a.natAbs.primeFactors := by
        intro p hp
        rcases Finset.mem_sdiff.mp hp with ⟨hp1, hp2⟩
        rcases Finset.mem_filter.mp hp1 with ⟨hpm, hpp⟩
        have hnot : ¬splitsInKummer a 1 p := fun h => hp2 (Finset.mem_filter.mpr ⟨hpm, h⟩)
        have hpa : (p : ℤ) ∣ a := by
          by_contra hnd
          apply hnot
          have : Fact p.Prime := ⟨hpp⟩
          have ha_ne : (a : ZMod p) ≠ 0 := by rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
          refine ⟨hpp, hnd, one_dvd _, ?_⟩
          rw [Nat.div_one]
          exact ZMod.pow_card_sub_one_eq_one ha_ne
        exact Nat.mem_primeFactors.mpr ⟨hpp, Int.ofNat_dvd_left.mp hpa, Int.natAbs_ne_zero.mpr ha0⟩
      rw [abs_of_nonneg (Finset.sum_nonneg fun p hp =>
        Real.log_nonneg
          (Nat.one_le_cast.mpr (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2.one_lt.le))]
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsdiff_sub fun p hp _ =>
        Real.log_nonneg (Nat.one_le_cast.mpr (Nat.prime_of_mem_primeFactors hp).one_lt.le)
      have h2 := sum_log_primeFactors_le a.natAbs (Int.natAbs_pos.mpr ha0)
      have h3 : Real.log (a.natAbs : ℝ) ≤ Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1)) := by
        refine Real.log_le_log (by exact_mod_cast Int.natAbs_pos.mpr ha0) ?_
        have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        have haR : (0 : ℝ) ≤ (a.natAbs : ℝ) := Nat.cast_nonneg _
        nlinarith
      linarith
    have hb_k := hmain_bound k hksq m hm
    have hb_1 := hmain_bound 1 squarefree_one m hm
    rw [kummerDeg_one, Nat.cast_one, div_one] at hb_1
    have hmono : Real.sqrt (m : ℝ) * (Real.log (m : ℝ)) ^ 3 *
          Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1) * (m : ℝ)) ≤
        Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 3 *
          Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1) * (x : ℝ)) := by
      have hmxR : (m : ℝ) ≤ (x : ℝ) := by exact_mod_cast hmx
      have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      have hA_pos : (0 : ℝ) < 2 * (k : ℝ) * ((a.natAbs : ℝ) + 1) := by positivity
      have h1 : Real.sqrt (m : ℝ) ≤ Real.sqrt (x : ℝ) := Real.sqrt_le_sqrt hmxR
      have h2 : (Real.log (m : ℝ)) ^ 3 ≤ (Real.log (x : ℝ)) ^ 3 :=
        pow_le_pow_left₀ (Real.log_nonneg (by linarith)) (Real.log_le_log (by linarith) hmxR) 3
      have h3 : Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1) * (m : ℝ)) ≤
          Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1) * (x : ℝ)) :=
        Real.log_le_log (by positivity) (by nlinarith)
      have hA2 : (2 : ℝ) ≤ 2 * (k : ℝ) * ((a.natAbs : ℝ) + 1) :=
        by nlinarith [Nat.cast_nonneg (α := ℝ) a.natAbs]
      have h3nn : 0 ≤ Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1) * (m : ℝ)) :=
        Real.log_nonneg (by nlinarith)
      gcongr
    have h1_le_k : Real.sqrt (m : ℝ) * (Real.log (m : ℝ)) ^ 3 *
          Real.log (2 * (1 : ℕ) * ((a.natAbs : ℝ) + 1) * (m : ℝ)) +
          Real.log (2 * (1 : ℕ) * ((a.natAbs : ℝ) + 1)) ≤
        Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 3 *
          Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1) * (x : ℝ)) +
          Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1)) := by
      have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      have ha_nn : (0 : ℝ) ≤ (a.natAbs : ℝ) := Nat.cast_nonneg _
      have hA_le : 2 * ((1 : ℕ) : ℝ) * ((a.natAbs : ℝ) + 1) ≤
          2 * (k : ℝ) * ((a.natAbs : ℝ) + 1) := by
        rw [Nat.cast_one]; nlinarith only [hkR, ha_nn]
      have hA1_pos : (0 : ℝ) < 2 * ((1 : ℕ) : ℝ) * ((a.natAbs : ℝ) + 1) := by positivity
      have hlogA_le : Real.log (2 * ((1 : ℕ) : ℝ) * ((a.natAbs : ℝ) + 1)) ≤
          Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1)) :=
        Real.log_le_log hA1_pos hA_le
      have hlogAm_le : Real.log (2 * ((1 : ℕ) : ℝ) * ((a.natAbs : ℝ) + 1) * (m : ℝ)) ≤
          Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1) * (m : ℝ)) :=
        Real.log_le_log (by positivity) (by nlinarith only [hA_le, hmR])
      have hpart1 : Real.sqrt (m : ℝ) * (Real.log (m : ℝ)) ^ 3 *
            Real.log (2 * ((1 : ℕ) : ℝ) * ((a.natAbs : ℝ) + 1) * (m : ℝ)) ≤
          Real.sqrt (m : ℝ) * (Real.log (m : ℝ)) ^ 3 *
            Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1) * (m : ℝ)) :=
        mul_le_mul_of_nonneg_left hlogAm_le (by
          have : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by linarith only [hmR])
          positivity)
      linarith only [hpart1, hmono, hlogA_le]
    have hrew : (∑ p ∈ (Finset.range m).filter (fun p => splitsInKummer a k p), Real.log (p : ℝ)) -
          (1 / n) * (∑ p ∈ (Finset.range m).filter Nat.Prime, Real.log (p : ℝ)) =
        ((∑ p ∈ (Finset.range m).filter (fun p => splitsInKummer a k p), Real.log (p : ℝ)) -
          (m : ℝ) / n) -
        (1 / n) * ((∑ p ∈ (Finset.range m).filter Nat.Prime, Real.log (p : ℝ)) -
          (∑ p ∈ (Finset.range m).filter (fun p => splitsInKummer a 1 p), Real.log (p : ℝ))) -
        (1 / n) *
          ((∑ p ∈ (Finset.range m).filter (fun p => splitsInKummer a 1 p), Real.log (p : ℝ)) -
          (m : ℝ)) := by ring
    rw [hrew]
    have hinv_n : |(1 / n : ℝ)| ≤ 1 := by
      rw [abs_of_pos (by positivity), one_div]
      exact inv_le_one_of_one_le₀ hn_ge1
    have ht1 := abs_sub ((∑ p ∈ (Finset.range m).filter (fun p => splitsInKummer a k p),
        Real.log (p : ℝ)) - (m : ℝ) / n -
      (1 / n) * ((∑ p ∈ (Finset.range m).filter Nat.Prime, Real.log (p : ℝ)) -
        (∑ p ∈ (Finset.range m).filter (fun p => splitsInKummer a 1 p), Real.log (p : ℝ))))
      ((1 / n) * ((∑ p ∈ (Finset.range m).filter (fun p => splitsInKummer a 1 p),
        Real.log (p : ℝ)) - (m : ℝ)))
    have ht2 := abs_sub ((∑ p ∈ (Finset.range m).filter (fun p => splitsInKummer a k p),
        Real.log (p : ℝ)) - (m : ℝ) / n)
      ((1 / n) * ((∑ p ∈ (Finset.range m).filter Nat.Prime, Real.log (p : ℝ)) -
        (∑ p ∈ (Finset.range m).filter (fun p => splitsInKummer a 1 p), Real.log (p : ℝ))))
    have hterm2 : |(1 / n) * ((∑ p ∈ (Finset.range m).filter Nat.Prime, Real.log (p : ℝ)) -
          (∑ p ∈ (Finset.range m).filter (fun p => splitsInKummer a 1 p), Real.log (p : ℝ)))| ≤
        Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1)) := by
      rw [abs_mul]
      exact (mul_le_mul hinv_n h1_diff (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
    have hterm3 : |(1 / n) * ((∑ p ∈ (Finset.range m).filter (fun p => splitsInKummer a 1 p),
          Real.log (p : ℝ)) - (m : ℝ))| ≤
        1800000 * (Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 3 *
            Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1) * (x : ℝ)) +
          Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1))) := by
      rw [abs_mul]
      have hb_1' : |(∑ p ∈ (Finset.range m).filter (fun p => splitsInKummer a 1 p),
            Real.log (p : ℝ)) - (m : ℝ)| ≤
          1800000 * (Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 3 *
              Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1) * (x : ℝ)) +
            Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1))) := by
        have h1' : Real.sqrt (m : ℝ) * (Real.log (m : ℝ)) ^ 3 *
              Real.log (2 * (1 : ℝ) * ((a.natAbs : ℝ) + 1) * (m : ℝ)) +
              Real.log (2 * (1 : ℝ) * ((a.natAbs : ℝ) + 1)) ≤
            Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 3 *
              Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1) * (x : ℝ)) +
              Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1)) := by
          simpa using h1_le_k
        linarith only [hb_1, h1']
      exact (mul_le_mul hinv_n hb_1' (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
    have hlogA_nn : 0 ≤ Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1)) :=
      Real.log_nonneg (by
        have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        nlinarith [Nat.cast_nonneg (α := ℝ) a.natAbs])
    have hterm1 :
        |(∑ p ∈ (Finset.range m).filter (fun p => splitsInKummer a k p), Real.log (p : ℝ)) -
          (m : ℝ) / n| ≤
        1800000 * (Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 3 *
            Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1) * (x : ℝ)) +
          Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1))) := by
      linarith only [hb_k, hmono]
    have hlogAx_nn : 0 ≤ Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 3 *
        Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1) * (x : ℝ)) := by
      have hxR : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
      have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      have ha_nn : (0 : ℝ) ≤ (a.natAbs : ℝ) := Nat.cast_nonneg _
      have : 0 ≤ Real.log (x : ℝ) := Real.log_nonneg (by linarith only [hxR])
      have hA2 : (2 : ℝ) ≤ 2 * (k : ℝ) * ((a.natAbs : ℝ) + 1) :=
        by nlinarith only [hkR, ha_nn]
      have : 0 ≤ Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1) * (x : ℝ)) :=
        Real.log_nonneg (by nlinarith only [hA2, hxR])
      positivity
    dsimp only [B]
    linarith only [ht1, ht2, hterm1, hterm2, hterm3, hlogA_nn, hlogAx_nn]
  have habel := abel_sum_div_log_le f hf0 hf1 hx hB_nn hS_bound
  have hf_sum : (∑ p ∈ Finset.range x, f p) =
      (splitCount a k x : ℝ) - (primeCountLt x : ℝ) / n := by
    simp only [f, Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      mul_one, splitCount, primeCountLt]
    ring
  rw [hf_sum] at habel
  have hB2 : 2 * B ≤ 10000000 * (Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 3 *
        Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1) * (x : ℝ)) +
      Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1))) := by
    dsimp only [B]
    have hxR : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have ha_nn : (0 : ℝ) ≤ (a.natAbs : ℝ) := Nat.cast_nonneg _
    have hA2 : (2 : ℝ) ≤ 2 * (k : ℝ) * ((a.natAbs : ℝ) + 1) := by nlinarith only [hkR, ha_nn]
    have h1 : 0 ≤ Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 3 *
        Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1) * (x : ℝ)) := by
      have : 0 ≤ Real.log (x : ℝ) := Real.log_nonneg (by linarith only [hxR])
      have : 0 ≤ Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1) * (x : ℝ)) :=
        Real.log_nonneg (by nlinarith only [hA2, hxR])
      positivity
    have h2 : 0 ≤ Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1)) :=
      Real.log_nonneg (by linarith only [hA2])
    linarith only [h1, h2]
  exact habel.trans hB2

/-! ### Part 2: Four-Range Sieve with `(log x)^6` Cutoff → All 4 Artin Theorems + Erdős 985 -/

private lemma tendsto_log_pow_div_rpow_erh (n : ℕ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun x : ℕ => (Real.log (x : ℝ)) ^ n / (x : ℝ) ^ r) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => (Real.log x) ^ (n : ℝ) / x ^ r) atTop (𝓝 0) :=
    (isLittleO_log_rpow_rpow_atTop (n : ℝ) hr).tendsto_div_nhds_zero
  refine (h1.comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with x _
  simp only [Function.comp_apply, Real.rpow_natCast]

private lemma primeCountLt_ge_chebyshev_erh :
    ∀ᶠ x : ℕ in atTop, (1 / 4 : ℝ) * (x : ℝ) / Real.log (x : ℝ) ≤ (primeCountLt x : ℝ) := by
  have hlog_div : Tendsto (fun x : ℕ => Real.log (x : ℝ) / (x : ℝ)) atTop (𝓝 0) := by
    simpa [pow_one, Real.rpow_one] using tendsto_log_pow_div_rpow_erh 1 (by norm_num : (0 : ℝ) < 1)
  filter_upwards [eventually_ge_atTop 100,
    hlog_div.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 0.1))] with x hx hrat
  have hxR : (100 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hxm1 : (99 : ℝ) ≤ ((x - 1 : ℕ) : ℝ) := by exact_mod_cast (show 99 ≤ x - 1 by omega)
  have hlog_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by linarith)
  have hlogm_pos : 0 < Real.log ((x - 1 : ℕ) : ℝ) := Real.log_pos (by linarith)
  have hlog_le : Real.log ((x - 1 : ℕ) : ℝ) ≤ Real.log (x : ℝ) :=
    Real.log_le_log (by linarith) (by exact_mod_cast Nat.sub_le x 1)
  have hge := Chebyshev.pi_ge (x - 1)
  have hpi_eq : primeCountLt x = Nat.primeCounting (x - 1) := by
    unfold primeCountLt
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range,
      Nat.sub_add_cancel (by omega : 1 ≤ x)]
  rw [← hpi_eq] at hge
  have hsub_add : (((x - 1 : ℕ) : ℝ) + 1) = (x : ℝ) := by
    exact_mod_cast (show (x - 1) + 1 = x by omega)
  rw [hsub_add] at hge
  have hlogx_le : Real.log (x : ℝ) ≤ 0.1 * (x : ℝ) :=
    le_of_lt ((div_lt_iff₀ (by linarith : (0 : ℝ) < x)).mp hrat)
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hnum : (1 / 4 : ℝ) * (x : ℝ) ≤ ((x - 1 : ℕ) : ℝ) * Real.log 2 - Real.log (x : ℝ) := by
    have hx_sub : ((x - 1 : ℕ) : ℝ) = (x : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hx_sub]; nlinarith
  calc (1 / 4 : ℝ) * (x : ℝ) / Real.log (x : ℝ)
      ≤ (1 / 4 : ℝ) * (x : ℝ) / Real.log ((x - 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hlogm_pos hlog_le
    _ ≤ (((x - 1 : ℕ) : ℝ) * Real.log 2 - Real.log (x : ℝ)) / Real.log ((x - 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right hnum hlogm_pos.le
    _ ≤ (primeCountLt x : ℝ) := hge

private lemma card_primes_Icc_le_erh {M : ℕ} (hM : 4 ≤ M) :
    (((Finset.Icc 1 M).filter Nat.Prime).card : ℝ) ≤ 5 * (M : ℝ) / Real.log (M : ℝ) := by
  have hcard : ((Finset.Icc 1 M).filter Nat.Prime).card ≤ Nat.primeCounting M := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    refine Finset.card_le_card fun p hp => ?_
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hp ⊢
    exact ⟨by omega, hp.2⟩
  have hMR : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hlogM : 0 < Real.log (M : ℝ) := Real.log_pos (by linarith)
  have hle := Chebyshev.pi_le_log4_mul_div (x := (M : ℝ)) (by linarith)
  rw [Nat.floor_natCast] at hle
  have hlog_sqrt : Real.log (Real.sqrt (M : ℝ)) = Real.log (M : ℝ) / 2 :=
    Real.log_sqrt (by linarith)
  rw [hlog_sqrt] at hle
  have hlog4 : Real.log 4 < 1.4 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith [Real.log_two_lt_d9]
  have hsqrt_le : Real.sqrt (M : ℝ) ≤ 2 * (M : ℝ) / Real.log (M : ℝ) := by
    rw [le_div_iff₀ hlogM]
    have h1 : Real.log (Real.sqrt (M : ℝ)) ≤ Real.sqrt (M : ℝ) :=
      Real.log_le_self (Real.sqrt_nonneg _)
    rw [hlog_sqrt] at h1
    have hsq : Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ) = (M : ℝ) := Real.mul_self_sqrt (by linarith)
    nlinarith [Real.sqrt_nonneg (M : ℝ)]
  have hmain : Real.log 4 * (M : ℝ) / (Real.log (M : ℝ) / 2) ≤ 3 * (M : ℝ) / Real.log (M : ℝ) := by
    rw [div_div_eq_mul_div, mul_comm (Real.log 4 * (M : ℝ)) 2, ← mul_assoc]
    exact div_le_div_of_nonneg_right (by nlinarith) hlogM.le
  calc (((Finset.Icc 1 M).filter Nat.Prime).card : ℝ)
      ≤ (Nat.primeCounting M : ℝ) := by exact_mod_cast hcard
    _ ≤ Real.log 4 * (M : ℝ) / (Real.log (M : ℝ) / 2) + Real.sqrt (M : ℝ) := hle
    _ ≤ 3 * (M : ℝ) / Real.log (M : ℝ) + 2 * (M : ℝ) / Real.log (M : ℝ) := add_le_add hmain hsqrt_le
    _ = 5 * (M : ℝ) / Real.log (M : ℝ) := by ring

private lemma sum_inv_primes_Ioc_le_erh {M N : ℕ} (hM : 4 ≤ M) (_hMN : M ≤ N) :
    (∑ q ∈ (Finset.Ioc M N).filter Nat.Prime, (1 / (q : ℝ))) ≤
      10 * ((Nat.log 2 (N / M) : ℝ) + 1) / Real.log (M : ℝ) := by
  set K := Nat.log 2 (N / M) + 1
  have hMR : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hlogM : 0 < Real.log (M : ℝ) := Real.log_pos (by linarith)
  have hcov : (Finset.Ioc M N).filter Nat.Prime ⊆
      (Finset.range K).biUnion
        (fun j => (Finset.Ioc (M * 2 ^ j) (M * 2 ^ (j + 1))).filter Nat.Prime) := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hqI, hqp⟩
    rcases Finset.mem_Ioc.mp hqI with ⟨hMq, hqN⟩
    have hqM_pos : 1 ≤ (q - 1) / M := (Nat.le_div_iff_mul_le (by omega : 0 < M)).mpr (by omega)
    set j := Nat.log 2 ((q - 1) / M)
    have hj_le : 2 ^ j ≤ (q - 1) / M := Nat.pow_log_le_self 2 (by omega)
    have hj_gt : (q - 1) / M < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have hj_lt_K : j < K := by
      have h1 : (q - 1) / M ≤ N / M := Nat.div_le_div_right (by omega)
      have h2 : j ≤ Nat.log 2 (N / M) := Nat.log_mono_right h1
      omega
    have hlo : M * 2 ^ j < q := by
      have h1 : M * ((q - 1) / M) ≤ q - 1 := Nat.mul_div_le (q - 1) M
      have h2 : M * 2 ^ j ≤ M * ((q - 1) / M) := Nat.mul_le_mul_left M hj_le
      omega
    have hhi : q ≤ M * 2 ^ (j + 1) := by
      have h1 : q - 1 < M * ((q - 1) / M + 1) := by
        have := Nat.div_add_mod (q - 1) M
        have := Nat.mod_lt (q - 1) (show 0 < M by omega)
        nlinarith
      have h2 : (q - 1) / M + 1 ≤ 2 ^ (j + 1) := by omega
      have h3 : M * ((q - 1) / M + 1) ≤ M * 2 ^ (j + 1) := Nat.mul_le_mul_left M h2
      omega
    rw [Finset.mem_biUnion]
    exact ⟨j, Finset.mem_range.mpr hj_lt_K,
      Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hlo, hhi⟩, hqp⟩⟩
  have hblock : ∀ j ∈ Finset.range K,
      (∑ q ∈ (Finset.Ioc (M * 2 ^ j) (M * 2 ^ (j + 1))).filter Nat.Prime, (1 / (q : ℝ))) ≤
        10 / Real.log (M : ℝ) := by
    intro j _
    set A := M * 2 ^ j
    have hA4 : 4 ≤ A := hM.trans (Nat.le_mul_of_pos_right M (pow_pos (by norm_num) j))
    have hAR : (4 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA4
    have hsub : (Finset.Ioc A (M * 2 ^ (j + 1))).filter Nat.Prime ⊆
        (Finset.Icc 1 (2 * A)).filter Nat.Prime := by
      intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hqI, hqp⟩
      rcases Finset.mem_Ioc.mp hqI with ⟨_, hq2A⟩
      have heq : M * 2 ^ (j + 1) = 2 * A := by dsimp only [A]; ring
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hqp.pos, by omega⟩, hqp⟩
    have hcard : (((Finset.Ioc A (M * 2 ^ (j + 1))).filter Nat.Prime).card : ℝ) ≤
        5 * ((2 * A : ℕ) : ℝ) / Real.log ((2 * A : ℕ) : ℝ) :=
      (show _ ≤ (((Finset.Icc 1 (2 * A)).filter Nat.Prime).card : ℝ) by
        exact_mod_cast Finset.card_le_card hsub).trans (card_primes_Icc_le_erh (by omega))
    have hlog_ge : Real.log (M : ℝ) ≤ Real.log ((2 * A : ℕ) : ℝ) := by
      refine Real.log_le_log (by linarith) ?_
      have : M ≤ 2 * A := by
        have hpow : 0 < (2 : ℕ) ^ j := pow_pos (by norm_num) j
        have := Nat.le_mul_of_pos_right M hpow
        omega
      exact_mod_cast this
    calc (∑ q ∈ (Finset.Ioc A (M * 2 ^ (j + 1))).filter Nat.Prime, (1 / (q : ℝ)))
        ≤ ∑ _q ∈ (Finset.Ioc A (M * 2 ^ (j + 1))).filter Nat.Prime, (1 / (A : ℝ)) := by
          refine Finset.sum_le_sum fun q hq => ?_
          have hAq : A < q := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1
          exact one_div_le_one_div_of_le (by linarith) (by exact_mod_cast hAq.le)
      _ = (((Finset.Ioc A (M * 2 ^ (j + 1))).filter Nat.Prime).card : ℝ) * (1 / (A : ℝ)) := by simp
      _ ≤ (5 * ((2 * A : ℕ) : ℝ) / Real.log ((2 * A : ℕ) : ℝ)) * (1 / (A : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ (5 * ((2 * A : ℕ) : ℝ) / Real.log (M : ℝ)) * (1 / (A : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left (by positivity) hlogM hlog_ge) (by positivity)
      _ = 10 / Real.log (M : ℝ) := by push_cast; field_simp; ring
  have hbiUnion : ∀ (s : Finset ℕ) (t : ℕ → Finset ℕ),
      (∑ q ∈ s.biUnion t, (1 / (q : ℝ))) ≤ ∑ j ∈ s, ∑ q ∈ t j, (1 / (q : ℝ)) := by
    intro s t
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert has]
      have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t)
        (f := fun q : ℕ => 1 / (q : ℝ))
      have hi : 0 ≤ ∑ q ∈ t a ∩ s.biUnion t, (1 / (q : ℝ)) :=
        Finset.sum_nonneg fun _ _ => by positivity
      linarith
  calc (∑ q ∈ (Finset.Ioc M N).filter Nat.Prime, (1 / (q : ℝ)))
      ≤ ∑ q ∈ (Finset.range K).biUnion
          (fun j => (Finset.Ioc (M * 2 ^ j) (M * 2 ^ (j + 1))).filter Nat.Prime), (1 / (q : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ => by positivity
    _ ≤ ∑ j ∈ Finset.range K,
          ∑ q ∈ (Finset.Ioc (M * 2 ^ j) (M * 2 ^ (j + 1))).filter Nat.Prime, (1 / (q : ℝ)) :=
        hbiUnion _ _
    _ ≤ ∑ _j ∈ Finset.range K, (10 / Real.log (M : ℝ)) := Finset.sum_le_sum hblock
    _ = (K : ℝ) * (10 / Real.log (M : ℝ)) := by simp
    _ = 10 * ((Nat.log 2 (N / M) : ℝ) + 1) / Real.log (M : ℝ) := by
        simp only [K, Nat.cast_add, Nat.cast_one]; ring

/-- **Middle-range Brun–Titchmarsh tail with `(log x)^6` lower cutoff**:
`(√x / (log x)^6, √x · log x]` contributes `o(π(x))` unconditionally! -/
theorem middleRange_sum_tendsto_zero_pow6 (a : ℤ) :
    Tendsto (fun x : ℕ =>
      (∑ q ∈ (Finset.Ioc ⌊Real.sqrt (x : ℝ) / (Real.log (x : ℝ)) ^ 6⌋₊
        ⌊Real.sqrt (x : ℝ) * Real.log (x : ℝ)⌋₊).filter Nat.Prime,
        (splitCount a q x : ℝ)) / (primeCountLt x : ℝ))
      atTop (𝓝 0) := by
  obtain ⟨C, hC, hBT⟩ := brun_titchmarsh_prime_mod_one
  have hlog_inf : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinv_log : Tendsto (fun x : ℕ => (1 : ℝ) / Real.log (x : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog_inf
  have hloglog :
      Tendsto (fun x : ℕ => Real.log (Real.log (x : ℝ)) / Real.log (x : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun y : ℝ => Real.log y / y) atTop (𝓝 0) := by
      simpa [Real.rpow_one] using
        (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
    exact h1.comp hlog_inf
  have hlog_over_x14 := tendsto_log_pow_div_rpow_erh 1 (by norm_num : (0 : ℝ) < 1 / 4)
  have hlog6_over_x14 := tendsto_log_pow_div_rpow_erh 6 (by norm_num : (0 : ℝ) < 1 / 4)
  have hdom : Tendsto (fun x : ℕ =>
      (1280 * C) * (14 * (Real.log (Real.log (x : ℝ)) / Real.log (x : ℝ)) +
        5 * (1 / Real.log (x : ℝ)))) atTop (𝓝 0) := by
    simpa using ((hloglog.const_mul 14).add (hinv_log.const_mul 5)).const_mul (1280 * C)
  refine squeeze_zero' ?_ ?_ hdom
  · filter_upwards [eventually_ge_atTop 2] with x _
    exact div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · filter_upwards [eventually_ge_atTop 1000, primeCountLt_ge_chebyshev_erh,
      hlog_inf.eventually_ge_atTop 8,
      hlog_over_x14.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      hlog6_over_x14.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
      with x hx hpi hlog8 hrat1 hrat6
    have hxR : (1000 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    have hxpos : (0 : ℝ) < (x : ℝ) := by linarith
    have hlog_pos : 0 < Real.log (x : ℝ) := by linarith
    set ξ₂ := Real.sqrt (x : ℝ) / (Real.log (x : ℝ)) ^ 6
    set ξ₃ := Real.sqrt (x : ℝ) * Real.log (x : ℝ)
    set m₂ := ⌊ξ₂⌋₊
    set m₃ := ⌊ξ₃⌋₊
    have hx14_pos : 0 < (x : ℝ) ^ (1 / 4 : ℝ) := by positivity
    have hx14_sq : (x : ℝ) ^ (1 / 4 : ℝ) * (x : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt (x : ℝ) := by
      rw [← Real.rpow_add hxpos, show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
    have hx14_ge : (5 : ℝ) ≤ (x : ℝ) ^ (1 / 4 : ℝ) := by
      have h5 : (5 : ℝ) ^ (4 : ℕ) = 625 := by norm_num
      have h1 : (5 : ℝ) = (625 : ℝ) ^ (1 / 4 : ℝ) := by
        rw [← h5, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5)]; norm_num
      rw [h1]; exact Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
    have hxi2_ge : 2 * (x : ℝ) ^ (1 / 4 : ℝ) ≤ ξ₂ := by
      have h1 : (Real.log (x : ℝ)) ^ 6 < (1 / 2 : ℝ) * (x : ℝ) ^ (1 / 4 : ℝ) :=
        (div_lt_iff₀ hx14_pos).mp hrat6
      rw [show ξ₂ = Real.sqrt (x : ℝ) / (Real.log (x : ℝ)) ^ 6 from rfl,
        le_div_iff₀ (by positivity)]
      nlinarith [hx14_sq]
    have hm₂_ge_rpow : (x : ℝ) ^ (1 / 4 : ℝ) ≤ (m₂ : ℝ) := by
      have := Nat.sub_one_lt_floor ξ₂; linarith
    have hm₂_ge4 : 4 ≤ m₂ := Nat.le_floor (by norm_num; linarith)
    have hxi3_le : ξ₃ ≤ (1 / 2 : ℝ) * ((x : ℝ) ^ (3 / 4 : ℝ)) := by
      have h1 : Real.log (x : ℝ) < (1 / 2 : ℝ) * (x : ℝ) ^ (1 / 4 : ℝ) := by
        simpa [pow_one] using (div_lt_iff₀ hx14_pos).mp hrat1
      have h34 : Real.sqrt (x : ℝ) * (x : ℝ) ^ (1 / 4 : ℝ) = (x : ℝ) ^ (3 / 4 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hxpos]; norm_num
      have : ξ₃ = Real.sqrt (x : ℝ) * Real.log (x : ℝ) := rfl
      nlinarith [Real.sqrt_nonneg (x : ℝ)]
    have hm₂_le_m₃ : m₂ ≤ m₃ := by
      refine Nat.floor_mono ?_
      have h1 : (1 : ℝ) ≤ (Real.log (x : ℝ)) ^ 6 := one_le_pow₀ (by linarith)
      have h2 : ξ₂ ≤ Real.sqrt (x : ℝ) := div_le_self (Real.sqrt_nonneg _) h1
      have h3 : Real.sqrt (x : ℝ) ≤ ξ₃ := by
        have : ξ₃ = Real.sqrt (x : ℝ) * Real.log (x : ℝ) := rfl
        nlinarith [Real.sqrt_nonneg (x : ℝ)]
      linarith
    have hlog_m₂ : (1 / 4 : ℝ) * Real.log (x : ℝ) ≤ Real.log (m₂ : ℝ) := by
      have h1 := Real.log_le_log hx14_pos hm₂_ge_rpow
      rwa [Real.log_rpow hxpos] at h1
    have hsplit_le : ∀ q ∈ (Finset.Ioc m₂ m₃).filter Nat.Prime,
        (splitCount a q x : ℝ) ≤ (8 * C * (x : ℝ) / Real.log (x : ℝ)) * (1 / (q : ℝ)) := by
      intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hqI, hqp⟩
      rcases Finset.mem_Ioc.mp hqI with ⟨_, hqm₃⟩
      have hqR_le : (q : ℝ) ≤ (1 / 2 : ℝ) * (x : ℝ) ^ (3 / 4 : ℝ) :=
        (show (q : ℝ) ≤ (m₃ : ℝ) by exact_mod_cast hqm₃).trans
          ((Nat.floor_le (by positivity)).trans hxi3_le)
      have hx34_le_x : (x : ℝ) ^ (3 / 4 : ℝ) ≤ (x : ℝ) := by
        calc (x : ℝ) ^ (3 / 4 : ℝ) ≤ (x : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          _ = (x : ℝ) := Real.rpow_one _
      have h2qx : 2 * q ≤ x := by
        have : (2 * q : ℝ) ≤ (x : ℝ) := by linarith
        exact_mod_cast this
      have hcard_le : (splitCount a q x : ℝ) ≤
          (((Finset.range x).filter fun p : ℕ => p.Prime ∧ q ∣ (p - 1)).card : ℝ) := by
        classical
        unfold splitCount
        refine Nat.cast_le.mpr (Finset.card_le_card fun p hp => ?_)
        rcases Finset.mem_filter.mp hp with ⟨hpx, hpp, _, hqd, _⟩
        exact Finset.mem_filter.mpr ⟨hpx, hpp, hqd⟩
      have hbt := hBT q x hqp h2qx
      have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqp.two_le
      have hq1_ge : (q : ℝ) / 2 ≤ (q : ℝ) - 1 := by linarith
      have hxq_ge : (x : ℝ) ^ (1 / 4 : ℝ) ≤ (x : ℝ) / (q : ℝ) := by
        rw [le_div_iff₀ (by linarith : (0 : ℝ) < (q : ℝ))]
        have hmul : (x : ℝ) ^ (1 / 4 : ℝ) * (x : ℝ) ^ (3 / 4 : ℝ) = (x : ℝ) := by
          rw [← Real.rpow_add hxpos]; norm_num
        nlinarith [hx14_pos]
      have hlog_xq : (1 / 4 : ℝ) * Real.log (x : ℝ) ≤ Real.log ((x : ℝ) / (q : ℝ)) := by
        have h1 := Real.log_le_log hx14_pos hxq_ge
        rwa [Real.log_rpow hxpos] at h1
      have hden_le : (q : ℝ) / 2 * ((1 / 4 : ℝ) * Real.log (x : ℝ)) ≤
          ((q : ℝ) - 1) * Real.log ((x : ℝ) / (q : ℝ)) :=
        mul_le_mul hq1_ge hlog_xq (by positivity) (by linarith)
      calc (splitCount a q x : ℝ)
          ≤ C * (x : ℝ) / (((q : ℝ) - 1) * Real.log ((x : ℝ) / (q : ℝ))) := hcard_le.trans hbt
        _ ≤ C * (x : ℝ) / ((q : ℝ) / 2 * ((1 / 4 : ℝ) * Real.log (x : ℝ))) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
        _ = (8 * C * (x : ℝ) / Real.log (x : ℝ)) * (1 / (q : ℝ)) := by field_simp; ring
    have hsum_le :
        (∑ q ∈ (Finset.Ioc m₂ m₃).filter Nat.Prime, (splitCount a q x : ℝ)) ≤
          (8 * C * (x : ℝ) / Real.log (x : ℝ)) *
            (10 * ((Nat.log 2 (m₃ / m₂) : ℝ) + 1) / Real.log (m₂ : ℝ)) := by
      calc (∑ q ∈ (Finset.Ioc m₂ m₃).filter Nat.Prime, (splitCount a q x : ℝ))
          ≤ ∑ q ∈ (Finset.Ioc m₂ m₃).filter Nat.Prime,
              (8 * C * (x : ℝ) / Real.log (x : ℝ)) * (1 / (q : ℝ)) := Finset.sum_le_sum hsplit_le
        _ = (8 * C * (x : ℝ) / Real.log (x : ℝ)) *
              ∑ q ∈ (Finset.Ioc m₂ m₃).filter Nat.Prime, (1 / (q : ℝ)) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (8 * C * (x : ℝ) / Real.log (x : ℝ)) *
              (10 * ((Nat.log 2 (m₃ / m₂) : ℝ) + 1) / Real.log (m₂ : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_inv_primes_Ioc_le_erh hm₂_ge4 hm₂_le_m₃) (by positivity)
    have hnatlog_le : (Nat.log 2 (m₃ / m₂) : ℝ) + 1 ≤
        14 * Real.log (Real.log (x : ℝ)) + 5 := by
      have hratio_le : ((m₃ / m₂ : ℕ) : ℝ) ≤ 2 * (Real.log (x : ℝ)) ^ 7 := by
        have hm₂_ge_half : ξ₂ / 2 ≤ (m₂ : ℝ) := by have := Nat.sub_one_lt_floor ξ₂; linarith
        have hm₃_le : (m₃ : ℝ) ≤ ξ₃ := Nat.floor_le (by positivity)
        have hdiv : ((m₃ / m₂ : ℕ) : ℝ) ≤ (m₃ : ℝ) / (m₂ : ℝ) := by
          rw [le_div_iff₀ (by positivity)]
          exact_mod_cast Nat.div_mul_le_self m₃ m₂
        calc ((m₃ / m₂ : ℕ) : ℝ) ≤ (m₃ : ℝ) / (m₂ : ℝ) := hdiv
          _ ≤ ξ₃ / (ξ₂ / 2) := div_le_div₀ (by positivity) hm₃_le (by positivity) hm₂_ge_half
          _ = 2 * (Real.log (x : ℝ)) ^ 7 := by
              simp only [ξ₂, ξ₃]
              have hsq : Real.sqrt (x : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hxpos).ne'
              field_simp
      have h1 : (Nat.log 2 (m₃ / m₂) : ℝ) ≤ 2 * Real.log (2 * (Real.log (x : ℝ)) ^ 7) := by
        by_cases h0 : m₃ / m₂ = 0
        · rw [h0, Nat.log_zero_right, Nat.cast_zero]
          have : (1 : ℝ) ≤ (Real.log (x : ℝ)) ^ 7 := one_le_pow₀ (by linarith)
          have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * (Real.log (x : ℝ)) ^ 7 by linarith)
          linarith
        · have hpow : (2 : ℝ) ^ (Nat.log 2 (m₃ / m₂)) ≤ 2 * (Real.log (x : ℝ)) ^ 7 :=
            (show (2 : ℝ) ^ (Nat.log 2 (m₃ / m₂)) ≤ ((m₃ / m₂ : ℕ) : ℝ) by
              exact_mod_cast Nat.pow_log_le_self 2 h0).trans hratio_le
          have hlog := Real.log_le_log (by positivity) hpow
          rw [Real.log_pow] at hlog
          have hlog2 : (0.5 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
          nlinarith
      have hlog_prod : Real.log (2 * (Real.log (x : ℝ)) ^ 7) =
          Real.log 2 + 7 * Real.log (Real.log (x : ℝ)) := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        push_cast; ring
      have hlog2_lt : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
      linarith
    have hdiv_step :
        (∑ q ∈ (Finset.Ioc m₂ m₃).filter Nat.Prime, (splitCount a q x : ℝ)) /
          (primeCountLt x : ℝ) ≤
        (8 * C * (x : ℝ) / Real.log (x : ℝ)) *
          (10 * ((Nat.log 2 (m₃ / m₂) : ℝ) + 1) / Real.log (m₂ : ℝ)) /
          ((1 / 4 : ℝ) * (x : ℝ) / Real.log (x : ℝ)) :=
      div_le_div₀ (by positivity) hsum_le (by positivity) hpi
    have hsimp : (8 * C * (x : ℝ) / Real.log (x : ℝ)) *
          (10 * ((Nat.log 2 (m₃ / m₂) : ℝ) + 1) / Real.log (m₂ : ℝ)) /
          ((1 / 4 : ℝ) * (x : ℝ) / Real.log (x : ℝ)) =
        320 * C * ((Nat.log 2 (m₃ / m₂) : ℝ) + 1) / Real.log (m₂ : ℝ) := by
      have hlogm₂_ne : Real.log (m₂ : ℝ) ≠ 0 := (lt_of_lt_of_le (by positivity) hlog_m₂).ne'
      field_simp; ring
    have hfinal : 320 * C * ((Nat.log 2 (m₃ / m₂) : ℝ) + 1) / Real.log (m₂ : ℝ) ≤
        1280 * C * (14 * (Real.log (Real.log (x : ℝ)) / Real.log (x : ℝ)) +
          5 * (1 / Real.log (x : ℝ))) := by
      have hll_nn : 0 ≤ Real.log (Real.log (x : ℝ)) := Real.log_nonneg (by linarith)
      calc 320 * C * ((Nat.log 2 (m₃ / m₂) : ℝ) + 1) / Real.log (m₂ : ℝ)
          ≤ 320 * C * (14 * Real.log (Real.log (x : ℝ)) + 5) / ((1 / 4 : ℝ) * Real.log (x : ℝ)) :=
            div_le_div₀ (by positivity) (by nlinarith) (by positivity) hlog_m₂
        _ = 1280 * C * (14 * (Real.log (Real.log (x : ℝ)) / Real.log (x : ℝ)) +
              5 * (1 / Real.log (x : ℝ))) := by field_simp; ring
    linarith

private lemma range2_sum_tendsto_zero_pow6 {a : ℤ} {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hdeg : ∀ k : ℕ, Squarefree k → c * (k : ℝ) * (Nat.totient k : ℝ) ≤ (kummerDeg a k : ℝ))
    (hbound : ∀ (k : ℕ), Squarefree k → ∀ (x : ℕ), 2 ≤ x →
      |(splitCount a k x : ℝ) - (primeCountLt x : ℝ) / (kummerDeg a k : ℝ)| ≤
        C * (Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 3 *
              Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1) * (x : ℝ)) +
            Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1)))) :
    Tendsto (fun x : ℕ =>
      (∑ q ∈ (Finset.Ioc ⌊Real.log (x : ℝ) / 6⌋₊
        ⌊Real.sqrt (x : ℝ) / (Real.log (x : ℝ)) ^ 6⌋₊).filter Nat.Prime,
        (splitCount a q x : ℝ)) / (primeCountLt x : ℝ))
      atTop (𝓝 0) := by
  have hlog_inf : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinv_log : Tendsto (fun x : ℕ => 1 / Real.log (x : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog_inf
  have hxi2_inf :
      Tendsto (fun x : ℕ => Real.sqrt (x : ℝ) / (Real.log (x : ℝ)) ^ 6) atTop atTop := by
    have h1 := tendsto_log_pow_div_rpow_erh 6 (by norm_num : (0 : ℝ) < 1 / 2)
    have hpos : ∀ᶠ x : ℕ in atTop, 0 < (Real.log (x : ℝ)) ^ 6 / (x : ℝ) ^ (1 / 2 : ℝ) := by
      filter_upwards [eventually_ge_atTop 10] with x hx
      have hxR : (10 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
      have : 0 < Real.log (x : ℝ) := Real.log_pos (by linarith)
      positivity
    have hinv := Filter.Tendsto.inv_tendsto_nhdsGT_zero
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h1 hpos)
    refine hinv.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with x _
    simp only [Pi.inv_apply, inv_div, Real.sqrt_eq_rpow]
  have hxi2_ratio : Tendsto (fun x : ℕ =>
      Real.log (Real.sqrt (x : ℝ) / (Real.log (x : ℝ)) ^ 6) / Real.log (x : ℝ))
      atTop (𝓝 (1 / 2)) := by
    have hloglog :
        Tendsto (fun x : ℕ => Real.log (Real.log (x : ℝ)) / Real.log (x : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun y : ℝ => Real.log y / y) atTop (𝓝 0) := by
        simpa [Real.rpow_one] using
          (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
      exact h1.comp hlog_inf
    have hlim : Tendsto
        (fun x : ℕ => (1 / 2 : ℝ) - 6 * (Real.log (Real.log (x : ℝ)) / Real.log (x : ℝ)))
        atTop (𝓝 (1 / 2)) := by simpa using tendsto_const_nhds.sub (hloglog.const_mul 6)
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 10] with x hx
    have hxR : (10 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    have hlog_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by linarith)
    rw [Real.log_div (Real.sqrt_ne_zero'.mpr (by linarith)) (by positivity),
      Real.log_sqrt (by linarith), Real.log_pow]
    push_cast; field_simp
  set K₂ : ℝ := 12 / c + 300 * C * (2 + Real.log (2 * ((a.natAbs : ℝ) + 1)))
  refine squeeze_zero' ?_ ?_ (by simpa [div_eq_mul_inv] using hinv_log.const_mul K₂ :
      Tendsto (fun x : ℕ => K₂ / Real.log (x : ℝ)) atTop (𝓝 0))
  · filter_upwards [eventually_ge_atTop 2] with x _
    exact div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · filter_upwards [eventually_ge_atTop 1000, primeCountLt_ge_chebyshev_erh,
      hlog_inf.eventually_ge_atTop 24, hxi2_inf.eventually_ge_atTop 10,
      hxi2_ratio.eventually (lt_mem_nhds (by norm_num : (1 / 4 : ℝ) < 1 / 2))]
      with x hx hpi hlog24 hxi2_10 hxi2_rat_gt
    have hxR : (1000 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    have hxpos : (0 : ℝ) < (x : ℝ) := by linarith
    have hlog_pos : 0 < Real.log (x : ℝ) := by linarith
    have hlogA0 : 0 ≤ Real.log (2 * ((a.natAbs : ℝ) + 1)) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) a.natAbs])
    set m₁ := ⌊Real.log (x : ℝ) / 6⌋₊
    set ξ₂ := Real.sqrt (x : ℝ) / (Real.log (x : ℝ)) ^ 6
    set m₂ := ⌊ξ₂⌋₊
    have hm₁_ge : 4 ≤ m₁ := Nat.le_floor (by norm_num; linarith)
    have hm₂_ge : 10 ≤ m₂ := Nat.le_floor (by norm_num; linarith)
    have hpi_pos : (0 : ℝ) < (primeCountLt x : ℝ) := lt_of_lt_of_le (by positivity) hpi
    have hsplit_le : ∀ q ∈ (Finset.Ioc m₁ m₂).filter Nat.Prime,
        (splitCount a q x : ℝ) ≤
          (primeCountLt x : ℝ) / (c * (q : ℝ) * ((q : ℝ) - 1)) +
          3 * C * (2 + Real.log (2 * ((a.natAbs : ℝ) + 1))) *
            (Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 4) := by
      intro q hq
      have hqp : q.Prime := (Finset.mem_filter.mp hq).2
      have hqsq : Squarefree q := hqp.squarefree
      have hq_le_x : (q : ℝ) ≤ (x : ℝ) := by
        have h1 : q ≤ m₂ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).2
        have h2 : (m₂ : ℝ) ≤ ξ₂ := Nat.floor_le (by positivity)
        have h3 : ξ₂ ≤ Real.sqrt (x : ℝ) :=
          div_le_self (Real.sqrt_nonneg _) (one_le_pow₀ (by linarith))
        have h4 : Real.sqrt (x : ℝ) ≤ (x : ℝ) := by
          rw [Real.sqrt_le_iff]; exact ⟨hxpos.le, by nlinarith⟩
        exact (show (q : ℝ) ≤ (m₂ : ℝ) by exact_mod_cast h1).trans (h2.trans (h3.trans h4))
      have hb := (abs_sub_le_iff.mp (hbound q hqsq x (by omega))).1
      have htot : (Nat.totient q : ℝ) = (q : ℝ) - 1 := by
        rw [Nat.totient_prime hqp, Nat.cast_sub hqp.one_lt.le, Nat.cast_one]
      have hdeg_q : c * (q : ℝ) * ((q : ℝ) - 1) ≤ (kummerDeg a q : ℝ) := by
        rw [← htot]; exact hdeg q hqsq
      have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqp.two_le
      have hmain_q : (primeCountLt x : ℝ) / (kummerDeg a q : ℝ) ≤
          (primeCountLt x : ℝ) / (c * (q : ℝ) * ((q : ℝ) - 1)) :=
        div_le_div_of_nonneg_left hpi_pos.le
          (mul_pos (mul_pos hc (by linarith only [hq2])) (by linarith only [hq2])) hdeg_q
      have hlog2qa : Real.log (2 * (q : ℝ) * ((a.natAbs : ℝ) + 1)) ≤
          Real.log (x : ℝ) + Real.log (2 * ((a.natAbs : ℝ) + 1)) := by
        rw [show 2 * (q : ℝ) * ((a.natAbs : ℝ) + 1) =
              (q : ℝ) * (2 * ((a.natAbs : ℝ) + 1)) by ring,
          Real.log_mul (by linarith) (by positivity)]
        linarith [Real.log_le_log (by linarith) hq_le_x]
      have hlog2qax : Real.log (2 * (q : ℝ) * ((a.natAbs : ℝ) + 1) * (x : ℝ)) ≤
          2 * Real.log (x : ℝ) + Real.log (2 * ((a.natAbs : ℝ) + 1)) := by
        rw [Real.log_mul (by positivity) hxpos.ne']; linarith
      have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (x : ℝ) := by
        rw [Real.le_sqrt (by norm_num) hxpos.le]; linarith
      have hlog1 : (1 : ℝ) ≤ Real.log (x : ℝ) := by linarith only [hlog24]
      have hlog3_le4 : (Real.log (x : ℝ)) ^ 3 ≤ (Real.log (x : ℝ)) ^ 4 := by
        have h3 : 0 ≤ (Real.log (x : ℝ)) ^ 3 := by positivity
        nlinarith only [hlog1, h3]
      have hSL : (1 : ℝ) ≤ Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 4 := by
        have h4 : (1 : ℝ) ≤ (Real.log (x : ℝ)) ^ 4 := one_le_pow₀ hlog1
        nlinarith only [hsqrt1, h4]
      have hSL_log : Real.log (x : ℝ) ≤ Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 4 := by
        have h3 : (1 : ℝ) ≤ (Real.log (x : ℝ)) ^ 3 := one_le_pow₀ hlog1
        have h4 : Real.log (x : ℝ) ≤ (Real.log (x : ℝ)) ^ 4 := by nlinarith only [hlog_pos, h3]
        nlinarith only [hsqrt1, h4, hlog_pos]
      have hinner1 : Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 3 *
            Real.log (2 * (q : ℝ) * ((a.natAbs : ℝ) + 1) * (x : ℝ)) ≤
          (2 + Real.log (2 * ((a.natAbs : ℝ) + 1))) *
            (Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 4) := by
        have h1 := mul_le_mul_of_nonneg_left hlog2qax
          (show 0 ≤ Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 3 by positivity)
        have h2 : Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 3 *
              Real.log (2 * ((a.natAbs : ℝ) + 1)) ≤
            Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 4 *
              Real.log (2 * ((a.natAbs : ℝ) + 1)) := by gcongr
        linarith only [h1, h2]
      have hinner2 : Real.log (2 * (q : ℝ) * ((a.natAbs : ℝ) + 1)) ≤
          (2 + Real.log (2 * ((a.natAbs : ℝ) + 1))) *
            (Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 4) := by
        have hA_le := le_mul_of_one_le_right hlogA0 hSL
        linarith only [hlog2qa, hSL_log, hA_le, hSL]
      have herr : C * (Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 3 *
            Real.log (2 * (q : ℝ) * ((a.natAbs : ℝ) + 1) * (x : ℝ)) +
          Real.log (2 * (q : ℝ) * ((a.natAbs : ℝ) + 1))) ≤
          3 * C * (2 + Real.log (2 * ((a.natAbs : ℝ) + 1))) *
            (Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 4) := by
        have hnn : 0 ≤ (2 + Real.log (2 * ((a.natAbs : ℝ) + 1))) *
            (Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 4) := by positivity
        have hsum_in : Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 3 *
              Real.log (2 * (q : ℝ) * ((a.natAbs : ℝ) + 1) * (x : ℝ)) +
            Real.log (2 * (q : ℝ) * ((a.natAbs : ℝ) + 1)) ≤
            3 * ((2 + Real.log (2 * ((a.natAbs : ℝ) + 1))) *
              (Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 4)) :=
          by linarith only [hinner1, hinner2, hnn]
        have := mul_le_mul_of_nonneg_left hsum_in hC
        linarith only [this]
      linarith only [hb, hmain_q, herr]
    have htele_inv : (∑ q ∈ (Finset.Ioc m₁ m₂).filter Nat.Prime,
          (1 : ℝ) / ((q : ℝ) * ((q : ℝ) - 1))) ≤ 1 / ((m₁ : ℝ) - 1) := by
      have h1 : (∑ q ∈ (Finset.Ioc m₁ m₂).filter Nat.Prime, (1 : ℝ) / ((q : ℝ) * ((q : ℝ) - 1))) ≤
          ∑ q ∈ Finset.Ioc m₁ m₂, (1 : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun q hq _ => by
          have : (2 : ℝ) ≤ (q : ℝ) := by
            have := (Finset.mem_Ioc.mp hq).1; exact_mod_cast (show 2 ≤ q by omega)
          have : (0 : ℝ) < (q : ℝ) - 1 := by linarith
          positivity
      refine h1.trans ?_
      by_cases hmn : m₁ ≤ m₂
      · have htele_nat : ∀ a b : ℕ, 2 ≤ a → a ≤ b →
            (∑ q ∈ Finset.Ioc a b, (1 : ℝ) / ((q : ℝ) * ((q : ℝ) - 1))) =
            1 / (a : ℝ) - 1 / (b : ℝ) := by
          intro a b ha hab
          induction b, hab using Nat.le_induction with
          | base => simp
          | succ k hk ih =>
            rw [Finset.sum_Ioc_succ_top hk, ih]
            have hk1 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
            have hk2 : (0 : ℝ) < (k : ℝ) + 1 := by linarith
            push_cast; rw [add_sub_cancel_right]; field_simp; ring
        rw [htele_nat m₁ m₂ (by omega) hmn]
        have hm1R : (2 : ℝ) ≤ (m₁ : ℝ) := by exact_mod_cast (show 2 ≤ m₁ by omega)
        have h3 : 1 / (m₁ : ℝ) ≤ 1 / ((m₁ : ℝ) - 1) :=
          one_div_le_one_div_of_le (by linarith only [hm1R]) (by linarith only [hm1R])
        have hm2_nn : (0 : ℝ) ≤ 1 / (m₂ : ℝ) := by positivity
        linarith only [h3, hm2_nn]
      · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]
        have hm1R : (2 : ℝ) ≤ (m₁ : ℝ) := by exact_mod_cast (show 2 ≤ m₁ by omega)
        have : (0 : ℝ) < (m₁ : ℝ) - 1 := by linarith
        positivity
    have hsum_le : (∑ q ∈ (Finset.Ioc m₁ m₂).filter Nat.Prime, (splitCount a q x : ℝ)) ≤
        (primeCountLt x : ℝ) / c * (1 / ((m₁ : ℝ) - 1)) +
        (((Finset.Ioc m₁ m₂).filter Nat.Prime).card : ℝ) *
          (3 * C * (2 + Real.log (2 * ((a.natAbs : ℝ) + 1))) *
            (Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 4)) := by
      have h1 := Finset.sum_le_sum hsplit_le
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h1
      have h2 : (∑ q ∈ (Finset.Ioc m₁ m₂).filter Nat.Prime,
          (primeCountLt x : ℝ) / (c * (q : ℝ) * ((q : ℝ) - 1))) =
          (primeCountLt x : ℝ) / c *
            ∑ q ∈ (Finset.Ioc m₁ m₂).filter Nat.Prime, (1 : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => by field_simp
      rw [h2] at h1
      nlinarith [mul_le_mul_of_nonneg_left htele_inv
        (show 0 ≤ (primeCountLt x : ℝ) / c by positivity)]
    have hm₁_sub : Real.log (x : ℝ) / 12 ≤ (m₁ : ℝ) - 1 := by
      have := Nat.sub_one_lt_floor (Real.log (x : ℝ) / 6); linarith
    have hpart1 : (1 / c) * (1 / ((m₁ : ℝ) - 1)) ≤ (12 / c) / Real.log (x : ℝ) := by
      have h1 : 1 / ((m₁ : ℝ) - 1) ≤ 1 / (Real.log (x : ℝ) / 12) :=
        one_div_le_one_div_of_le (by positivity) hm₁_sub
      rw [one_div_div] at h1
      calc (1 / c) * (1 / ((m₁ : ℝ) - 1)) ≤ (1 / c) * (12 / Real.log (x : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (12 / c) / Real.log (x : ℝ) := by ring
    have hcard_m₂ : (((Finset.Ioc m₁ m₂).filter Nat.Prime).card : ℝ) ≤
        5 * (m₂ : ℝ) / Real.log (m₂ : ℝ) := by
      have hsub : (Finset.Ioc m₁ m₂).filter Nat.Prime ⊆
          (Finset.Icc 1 m₂).filter Nat.Prime := fun q hq => by
        simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hq ⊢
        exact ⟨⟨by omega, hq.1.2⟩, hq.2⟩
      exact (show _ ≤ (((Finset.Icc 1 m₂).filter Nat.Prime).card : ℝ) by
        exact_mod_cast Finset.card_le_card hsub).trans (card_primes_Icc_le_erh (by omega))
    have hm₂_le : (m₂ : ℝ) ≤ ξ₂ := Nat.floor_le (by positivity)
    have hlog_m₂ : Real.log (x : ℝ) / 5 ≤ Real.log (m₂ : ℝ) := by
      have h1 : Real.log (x : ℝ) / 4 < Real.log ξ₂ := by
        linarith [(lt_div_iff₀ hlog_pos).mp hxi2_rat_gt]
      have h2 : ξ₂ / 2 ≤ (m₂ : ℝ) := by have := Nat.sub_one_lt_floor ξ₂; linarith
      have h3 : Real.log ξ₂ - Real.log 2 ≤ Real.log (m₂ : ℝ) := by
        rw [← Real.log_div (by linarith) (by norm_num)]; exact Real.log_le_log (by linarith) h2
      linarith [Real.log_two_lt_d9]
    have hcard_ξ₂ : (((Finset.Ioc m₁ m₂).filter Nat.Prime).card : ℝ) ≤
        25 * Real.sqrt (x : ℝ) / (Real.log (x : ℝ)) ^ 7 := by
      calc (((Finset.Ioc m₁ m₂).filter Nat.Prime).card : ℝ)
          ≤ 5 * (m₂ : ℝ) / Real.log (m₂ : ℝ) := hcard_m₂
        _ ≤ 5 * ξ₂ / (Real.log (x : ℝ) / 5) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hm₂_le (by norm_num))
              (by positivity) hlog_m₂
        _ = 25 * Real.sqrt (x : ℝ) / (Real.log (x : ℝ)) ^ 7 := by simp only [ξ₂]; field_simp; ring
    have hE2_num : (((Finset.Ioc m₁ m₂).filter Nat.Prime).card : ℝ) *
        (3 * C * (2 + Real.log (2 * ((a.natAbs : ℝ) + 1))) *
          (Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 4)) ≤
        75 * C * (2 + Real.log (2 * ((a.natAbs : ℝ) + 1))) *
          ((x : ℝ) / (Real.log (x : ℝ)) ^ 2) := by
      have hsqx : Real.sqrt (x : ℝ) * Real.sqrt (x : ℝ) = (x : ℝ) := Real.mul_self_sqrt hxpos.le
      have hlog3_ge2 : (Real.log (x : ℝ)) ^ 2 ≤ (Real.log (x : ℝ)) ^ 3 := by
        have : (1 : ℝ) ≤ Real.log (x : ℝ) := by linarith
        nlinarith [sq_nonneg (Real.log (x : ℝ))]
      calc _ ≤ (25 * Real.sqrt (x : ℝ) / (Real.log (x : ℝ)) ^ 7) *
              (3 * C * (2 + Real.log (2 * ((a.natAbs : ℝ) + 1))) *
                (Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 4)) :=
            mul_le_mul_of_nonneg_right hcard_ξ₂ (by positivity)
        _ = 75 * C * (2 + Real.log (2 * ((a.natAbs : ℝ) + 1))) *
              ((Real.sqrt (x : ℝ) * Real.sqrt (x : ℝ)) / (Real.log (x : ℝ)) ^ 3) := by
            generalize (2 + Real.log (2 * ((a.natAbs : ℝ) + 1))) = Alog
            field_simp; ring
        _ = 75 * C * (2 + Real.log (2 * ((a.natAbs : ℝ) + 1))) *
              ((x : ℝ) / (Real.log (x : ℝ)) ^ 3) := by rw [hsqx]
        _ ≤ 75 * C * (2 + Real.log (2 * ((a.natAbs : ℝ) + 1))) *
              ((x : ℝ) / (Real.log (x : ℝ)) ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact div_le_div_of_nonneg_left hxpos.le (by positivity) hlog3_ge2
    have hpart2 : ((((Finset.Ioc m₁ m₂).filter Nat.Prime).card : ℝ) *
        (3 * C * (2 + Real.log (2 * ((a.natAbs : ℝ) + 1))) *
          (Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 4))) / (primeCountLt x : ℝ) ≤
        300 * C * (2 + Real.log (2 * ((a.natAbs : ℝ) + 1))) / Real.log (x : ℝ) := by
      calc _ ≤ (75 * C * (2 + Real.log (2 * ((a.natAbs : ℝ) + 1))) *
              ((x : ℝ) / (Real.log (x : ℝ)) ^ 2)) /
              ((1 / 4 : ℝ) * (x : ℝ) / Real.log (x : ℝ)) :=
            div_le_div₀ (by positivity) hE2_num (by positivity) hpi
        _ = 300 * C * (2 + Real.log (2 * ((a.natAbs : ℝ) + 1))) / Real.log (x : ℝ) := by
            generalize (2 + Real.log (2 * ((a.natAbs : ℝ) + 1))) = Alog
            field_simp; ring
    have hdiv_sum : (∑ q ∈ (Finset.Ioc m₁ m₂).filter Nat.Prime, (splitCount a q x : ℝ)) /
        (primeCountLt x : ℝ) ≤
        (1 / c) * (1 / ((m₁ : ℝ) - 1)) +
        ((((Finset.Ioc m₁ m₂).filter Nat.Prime).card : ℝ) *
          (3 * C * (2 + Real.log (2 * ((a.natAbs : ℝ) + 1))) *
            (Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 4))) / (primeCountLt x : ℝ) := by
      rw [div_le_iff₀ hpi_pos, add_mul, div_mul_cancel₀ _ hpi_pos.ne']
      have hmul : (1 / c) * (1 / ((m₁ : ℝ) - 1)) * (primeCountLt x : ℝ) =
          (primeCountLt x : ℝ) / c * (1 / ((m₁ : ℝ) - 1)) := by ring
      rw [hmul]; exact hsum_le
    calc _ ≤ (1 / c) * (1 / ((m₁ : ℝ) - 1)) + _ := hdiv_sum
      _ ≤ (12 / c) / Real.log (x : ℝ) +
          300 * C * (2 + Real.log (2 * ((a.natAbs : ℝ) + 1))) / Real.log (x : ℝ) :=
          add_le_add hpart1 hpart2
      _ = K₂ / Real.log (x : ℝ) := by simp only [K₂]; ring

/-- **Polylog Four-Range Hooley Assembly**: proves `primRootCount a x / primeCountLt x → ρ(a)`
directly from `HooleySplittingBoundPoly a` (using the `(log x)^6` Range 2/3 cutoff). -/
theorem tendsto_primRootCount_div_primeCountLt_of_poly {a : ℤ} (ha : 2 ≤ a.natAbs)
    {c : ℝ} (hc : 0 < c)
    (hdeg : ∀ k : ℕ, Squarefree k → c * (k : ℝ) * (Nat.totient k : ℝ) ≤ (kummerDeg a k : ℝ))
    (hPoly : HooleySplittingBoundPoly a) :
    Tendsto (fun x : ℕ => (primRootCount a x : ℝ) / (primeCountLt x : ℝ))
      atTop (𝓝 (hooleyDensity a)) := by
  rcases hPoly with ⟨C, hC, hbound⟩
  -- Standard helpers reused from the four-range proof:
  have hlog_inf : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinv_log : Tendsto (fun x : ℕ => (1 : ℝ) / Real.log (x : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog_inf
  have hpi_atTop : Tendsto (fun x : ℕ => (primeCountLt x : ℝ)) atTop atTop := by
    have hlog_div : Tendsto (fun x : ℕ => Real.log (x : ℝ) / (x : ℝ)) atTop (𝓝 0) := by
      simpa [pow_one, Real.rpow_one] using
        tendsto_log_pow_div_rpow_erh 1 (by norm_num : (0 : ℝ) < 1)
    have hpos : ∀ᶠ x : ℕ in atTop, 0 < Real.log (x : ℝ) / (x : ℝ) := by
      filter_upwards [eventually_ge_atTop 3] with x hx
      have hxR : (3 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
      have : 0 < Real.log (x : ℝ) := Real.log_pos (by linarith)
      positivity
    have hinv := Filter.Tendsto.inv_tendsto_nhdsGT_zero
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlog_div hpos)
    have hcheb : Tendsto (fun x : ℕ => (1 / 4 : ℝ) * (x : ℝ) / Real.log (x : ℝ)) atTop atTop := by
      refine (hinv.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 4)).congr' ?_
      filter_upwards [eventually_ge_atTop 2] with x _
      simp only [Pi.inv_apply, inv_div]; ring
    exact tendsto_atTop_mono' atTop primeCountLt_ge_chebyshev_erh hcheb
  -- Main term convergence over `primorial ⌊log x / 6⌋₊`:
  have hmain : Tendsto (fun x : ℕ => ∑ k ∈ (primorial ⌊Real.log (x : ℝ) / 6⌋₊).divisors,
        (ArithmeticFunction.moebius k : ℝ) / (kummerDeg a k : ℝ))
      atTop (𝓝 (hooleyDensity a)) := by
    let f : ℕ → ℝ := fun k =>
      if Squarefree k then (ArithmeticFunction.moebius k : ℝ) / (kummerDeg a k : ℝ) else 0
    have hf_sum : Summable f := summable_hooleyTerm hc hdeg
    have hnorm : Summable (fun k => ‖f k‖) := hf_sum.norm
    have hm : Tendsto (fun x : ℕ => ⌊Real.log (x : ℝ) / 6⌋₊) atTop atTop :=
      tendsto_nat_floor_atTop.comp (hlog_inf.atTop_div_const (by norm_num))
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hnorm.hasSum.tendsto_sum_nat) (ε / 2) (by linarith)
    obtain ⟨X, hX⟩ := eventually_atTop.mp (hm.eventually_ge_atTop N)
    refine ⟨X, fun x hx => ?_⟩
    rw [Real.dist_eq]
    have hmx : N ≤ ⌊Real.log (x : ℝ) / 6⌋₊ := hX x hx
    have hsqP : Squarefree (primorial ⌊Real.log (x : ℝ) / 6⌋₊) := squarefree_primorial _
    set s := (primorial ⌊Real.log (x : ℝ) / 6⌋₊).divisors ∪ Finset.range N
    have heq : (∑ k ∈ (primorial ⌊Real.log (x : ℝ) / 6⌋₊).divisors,
        (ArithmeticFunction.moebius k : ℝ) / (kummerDeg a k : ℝ)) = ∑ k ∈ s, f k := by
      have h1 : (∑ k ∈ (primorial ⌊Real.log (x : ℝ) / 6⌋₊).divisors,
          (ArithmeticFunction.moebius k : ℝ) / (kummerDeg a k : ℝ)) =
          ∑ k ∈ (primorial ⌊Real.log (x : ℝ) / 6⌋₊).divisors, f k :=
        Finset.sum_congr rfl fun k hk => by
          have := hsqP.squarefree_of_dvd (Nat.dvd_of_mem_divisors hk); simp [f, this]
      rw [h1]
      refine Finset.sum_subset Finset.subset_union_left fun k hk hnot => ?_
      have hklt : k < N := Finset.mem_range.mp ((Finset.mem_union.mp hk).resolve_left hnot)
      by_cases hksq : Squarefree k
      · exfalso; apply hnot; rw [Nat.mem_divisors]
        exact ⟨dvd_trans hksq.dvd_primorial (primorial_dvd_primorial (by omega)),
          primorial_ne_zero _⟩
      · simp [f, hksq]
    rw [heq]
    have hs : Finset.range N ⊆ s := Finset.subset_union_right
    have hdiff_s :
        |∑ k ∈ s, f k - ∑ k ∈ Finset.range N, f k| ≤ ∑ k ∈ s \ Finset.range N, ‖f k‖ := by
      rw [← Finset.sum_sdiff hs, add_sub_cancel_right]; exact Finset.abs_sum_le_sum_abs _ _
    have hsum_sdiff :
        ∑ k ∈ s \ Finset.range N, ‖f k‖ ≤ (∑' k, ‖f k‖) - ∑ k ∈ Finset.range N, ‖f k‖ := by
      have := hnorm.sum_le_tsum s (fun _ _ => norm_nonneg _)
      rw [← Finset.sum_sdiff hs] at this; linarith
    have hnorm_N : |(∑ k ∈ Finset.range N, ‖f k‖) - ∑' k, ‖f k‖| < ε / 2 := by
      simpa [Real.dist_eq] using hN N le_rfl
    have hnorm_le : (∑' k, ‖f k‖) - ∑ k ∈ Finset.range N, ‖f k‖ < ε / 2 := by
      have := hnorm.sum_le_tsum (Finset.range N) (fun _ _ => norm_nonneg _)
      rw [abs_of_nonpos (by linarith)] at hnorm_N; linarith
    have htsum_N : |∑ k ∈ Finset.range N, f k - hooleyDensity a| ≤
        (∑' k, ‖f k‖) - ∑ k ∈ Finset.range N, ‖f k‖ := by
      have h1 := hf_sum.sum_add_tsum_nat_add N
      have h2 := hnorm.sum_add_tsum_nat_add N
      have h3 : |∑' k, f (k + N)| ≤ ∑' k, ‖f (k + N)‖ := by
        simpa [Real.norm_eq_abs] using
          norm_tsum_le_tsum_norm (hnorm.comp_injective (add_left_injective N))
      have heq' : ∑ k ∈ Finset.range N, f k - hooleyDensity a = -(∑' k, f (k + N)) := by
        change ∑ k ∈ Finset.range N, f k - (∑' k, f k) = -(∑' k, f (k + N)); linarith
      rw [heq', abs_neg]; linarith
    have htri : |∑ k ∈ s, f k - hooleyDensity a| ≤
        |∑ k ∈ s, f k - ∑ k ∈ Finset.range N, f k| +
          |∑ k ∈ Finset.range N, f k - hooleyDensity a| := by
      rw [show ∑ k ∈ s, f k - hooleyDensity a =
        (∑ k ∈ s, f k - ∑ k ∈ Finset.range N, f k) +
          (∑ k ∈ Finset.range N, f k - hooleyDensity a) by ring]
      exact abs_add_le _ _
    linarith
  -- Range 1 error (`O((log x)^5 / x^(1/4)) → 0`):
  have hE1 : Tendsto (fun x : ℕ =>
      (∑ k ∈ (primorial ⌊Real.log (x : ℝ) / 6⌋₊).divisors,
        C * (Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 3 *
              Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1) * (x : ℝ)) +
            Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1)))) / (primeCountLt x : ℝ))
      atTop (𝓝 0) := by
    have hpow := tendsto_log_pow_div_rpow_erh 5 (by norm_num : (0 : ℝ) < 1 / 4)
    set K₁ : ℝ := 12 * C * (2 + Real.log (2 * ((a.natAbs : ℝ) + 1)))
    refine squeeze_zero' ?_ ?_ (by simpa using hpow.const_mul K₁ :
        Tendsto (fun x : ℕ => K₁ * ((Real.log (x : ℝ)) ^ 5 / (x : ℝ) ^ (1 / 4 : ℝ))) atTop (𝓝 0))
    · filter_upwards [eventually_ge_atTop 100] with x hx
      have hxR : (100 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
      refine div_nonneg (Finset.sum_nonneg fun k hk => ?_) (Nat.cast_nonneg _)
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hk
      have : 0 ≤ Real.log (x : ℝ) := Real.log_nonneg (by linarith)
      have hA2 : (2 : ℝ) ≤ 2 * (k : ℝ) * ((a.natAbs : ℝ) + 1) :=
        by nlinarith [Nat.cast_nonneg (α := ℝ) a.natAbs]
      have : 0 ≤ Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1)) :=
        Real.log_nonneg (by linarith)
      have : 0 ≤ Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1) * (x : ℝ)) :=
        Real.log_nonneg (by nlinarith)
      positivity
    · filter_upwards [eventually_ge_atTop 1000, primeCountLt_ge_chebyshev_erh] with x hx hpi
      have hxR : (1000 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
      have hxpos : (0 : ℝ) < (x : ℝ) := by linarith
      have hlog_ge1 : (1 : ℝ) ≤ Real.log (x : ℝ) :=
        (Real.le_log_iff_exp_le hxpos).mpr (Real.exp_one_lt_d9.le.trans (by linarith))
      have hlog_pos : 0 < Real.log (x : ℝ) := by linarith
      set m := ⌊Real.log (x : ℝ) / 6⌋₊
      have hm_le : (m : ℝ) ≤ Real.log (x : ℝ) / 6 := Nat.floor_le (by positivity)
      have hlog4 : Real.log 4 < 1.5 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num; linarith [Real.log_two_lt_d9]
      have hP_le : (primorial m : ℝ) ≤ (x : ℝ) ^ (1 / 4 : ℝ) := by
        have h1 : (primorial m : ℝ) ≤ (4 : ℝ) ^ m := by exact_mod_cast primorial_le_four_pow m
        have h2 : (4 : ℝ) ^ m = Real.exp ((m : ℝ) * Real.log 4) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4), mul_comm]
        calc (primorial m : ℝ) ≤ Real.exp ((m : ℝ) * Real.log 4) := by rw [← h2]; exact h1
          _ ≤ Real.exp ((1 / 4 : ℝ) * Real.log (x : ℝ)) := Real.exp_le_exp.mpr (by nlinarith)
          _ = (x : ℝ) ^ (1 / 4 : ℝ) := by rw [Real.rpow_def_of_pos hxpos, mul_comm]
      have hP_le_x : (primorial m : ℝ) ≤ (x : ℝ) :=
        hP_le.trans ((Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans
          (le_of_eq (Real.rpow_one _)))
      have hcard_le : ((primorial m).divisors.card : ℝ) ≤ (x : ℝ) ^ (1 / 4 : ℝ) := by
        have hsub : (primorial m).divisors ⊆
            (primorial m).primeFactors.powerset.image (fun s => ∏ p ∈ s, p) := by
          intro d hd; rw [Nat.mem_divisors] at hd; rw [Finset.mem_image]
          exact ⟨d.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono hd.1 hd.2),
            Nat.prod_primeFactors_of_squarefree ((squarefree_primorial m).squarefree_of_dvd hd.1)⟩
        have hpf : (primorial m).primeFactors.card ≤ m := by
          rw [primeFactors_primorial]
          calc (Nat.primesLE m).card ≤ (Finset.Icc 1 m).card :=
                Finset.card_le_card fun p hp => by
                  have h := Nat.mem_primesLE.mp hp; exact Finset.mem_Icc.mpr ⟨h.2.pos, h.1⟩
            _ = m := by simp
        have hnat : (primorial m).divisors.card ≤ 2 ^ m :=
          (Finset.card_le_card hsub).trans (Finset.card_image_le.trans
            (by rw [Finset.card_powerset]; exact Nat.pow_le_pow_right (by norm_num) hpf))
        have h1 : ((primorial m).divisors.card : ℝ) ≤ (4 : ℝ) ^ m :=
          (show ((primorial m).divisors.card : ℝ) ≤ (2 : ℝ) ^ m by exact_mod_cast hnat).trans
            (pow_le_pow_left₀ (by norm_num) (by norm_num) m)
        have h2 : (4 : ℝ) ^ m = Real.exp ((m : ℝ) * Real.log 4) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4), mul_comm]
        have hcard_le : ((primorial m).divisors.card : ℝ) ≤ Real.exp ((m : ℝ) * Real.log 4) := by
          rw [← h2]; exact h1
        calc ((primorial m).divisors.card : ℝ) ≤ Real.exp ((m : ℝ) * Real.log 4) := hcard_le
          _ ≤ Real.exp ((1 / 4 : ℝ) * Real.log (x : ℝ)) := Real.exp_le_exp.mpr (by nlinarith)
          _ = (x : ℝ) ^ (1 / 4 : ℝ) := by rw [Real.rpow_def_of_pos hxpos, mul_comm]
      have hlogA0 : 0 ≤ Real.log (2 * ((a.natAbs : ℝ) + 1)) :=
        Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) a.natAbs])
      have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (x : ℝ) := by
        rw [Real.le_sqrt (by norm_num) hxpos.le]; linarith
      have hterm : ∀ k ∈ (primorial m).divisors,
          C * (Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 3 *
                Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1) * (x : ℝ)) +
              Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1))) ≤
            3 * C * (2 + Real.log (2 * ((a.natAbs : ℝ) + 1))) *
              (Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 4) := by
        intro k hk
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hk
        have hkx : (k : ℝ) ≤ (x : ℝ) :=
          (show (k : ℝ) ≤ (primorial m : ℝ) by
            exact_mod_cast Nat.le_of_dvd (primorial_pos m)
              (Nat.dvd_of_mem_divisors hk)).trans hP_le_x
        have hlog2ka : Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1)) ≤
            Real.log (x : ℝ) + Real.log (2 * ((a.natAbs : ℝ) + 1)) := by
          rw [show 2 * (k : ℝ) * ((a.natAbs : ℝ) + 1) =
                (k : ℝ) * (2 * ((a.natAbs : ℝ) + 1)) by ring,
            Real.log_mul (by linarith) (by positivity)]
          linarith [Real.log_le_log (by linarith) hkx]
        have hlog2kax : Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1) * (x : ℝ)) ≤
            2 * Real.log (x : ℝ) + Real.log (2 * ((a.natAbs : ℝ) + 1)) := by
          rw [Real.log_mul (by positivity) hxpos.ne']; linarith
        have hlog3_ge1 : (1 : ℝ) ≤ (Real.log (x : ℝ)) ^ 3 := one_le_pow₀ hlog_ge1
        have hlog4_ge1 : (1 : ℝ) ≤ (Real.log (x : ℝ)) ^ 4 := one_le_pow₀ hlog_ge1
        have hSL : (1 : ℝ) ≤ Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 4 := by nlinarith
        have hSL_log : Real.log (x : ℝ) ≤ Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 4 := by
          have : Real.log (x : ℝ) ≤ (Real.log (x : ℝ)) ^ 4 := by nlinarith
          nlinarith
        have hinner1 : Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 3 *
              Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1) * (x : ℝ)) ≤
            (2 + Real.log (2 * ((a.natAbs : ℝ) + 1))) *
              (Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 4) := by
          have h1 : Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 3 *
                Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1) * (x : ℝ)) ≤
              Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 3 *
                (2 * Real.log (x : ℝ) + Real.log (2 * ((a.natAbs : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left hlog2kax (by positivity)
          have h2 : (Real.log (x : ℝ)) ^ 3 ≤ (Real.log (x : ℝ)) ^ 4 := by nlinarith
          have h3 : Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 3 *
                Real.log (2 * ((a.natAbs : ℝ) + 1)) ≤
              Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 4 *
                Real.log (2 * ((a.natAbs : ℝ) + 1)) := by gcongr
          linarith
        have hinner2 : Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1)) ≤
            (2 + Real.log (2 * ((a.natAbs : ℝ) + 1))) *
              (Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 4) := by
          have hA_le : Real.log (2 * ((a.natAbs : ℝ) + 1)) ≤
              Real.log (2 * ((a.natAbs : ℝ) + 1)) * (Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 4) :=
            le_mul_of_one_le_right hlogA0 hSL
          linarith
        have hsum_in : Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 3 *
              Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1) * (x : ℝ)) +
            Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1)) ≤
            3 * (2 + Real.log (2 * ((a.natAbs : ℝ) + 1))) *
              (Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 4) := by
          have : 0 ≤ (2 + Real.log (2 * ((a.natAbs : ℝ) + 1))) *
              (Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 4) := by positivity
          linarith
        calc C * _ ≤ C * (3 * (2 + Real.log (2 * ((a.natAbs : ℝ) + 1))) *
                (Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 4)) :=
              mul_le_mul_of_nonneg_left hsum_in hC
          _ = _ := by ring
      have hsum : (∑ k ∈ (primorial m).divisors,
          C * (Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 3 *
                Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1) * (x : ℝ)) +
              Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1)))) ≤
          (x : ℝ) ^ (1 / 4 : ℝ) *
            (3 * C * (2 + Real.log (2 * ((a.natAbs : ℝ) + 1))) *
              (Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 4)) := by
        calc _ ≤ ∑ _k ∈ (primorial m).divisors, _ := Finset.sum_le_sum hterm
          _ = ((primorial m).divisors.card : ℝ) * _ := by simp
          _ ≤ (x : ℝ) ^ (1 / 4 : ℝ) * _ := mul_le_mul_of_nonneg_right hcard_le (by positivity)
      have hpow_id : (x : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (x : ℝ) / (x : ℝ) =
          ((x : ℝ) ^ (1 / 4 : ℝ))⁻¹ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hxpos, show (1 / 4 : ℝ) + 1 / 2 = 3 / 4 by norm_num,
          div_eq_iff hxpos.ne', ← Real.rpow_neg hxpos.le, ← Real.rpow_add_one hxpos.ne']; norm_num
      calc _ ≤ ((x : ℝ) ^ (1 / 4 : ℝ) *
              (3 * C * (2 + Real.log (2 * ((a.natAbs : ℝ) + 1))) *
                (Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 4))) /
              ((1 / 4 : ℝ) * (x : ℝ) / Real.log (x : ℝ)) :=
            div_le_div₀ (by positivity) hsum (by positivity) hpi
        _ = K₁ * ((Real.log (x : ℝ)) ^ 5 *
              ((x : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (x : ℝ) / (x : ℝ))) := by
            generalize (x : ℝ) ^ (1 / 4 : ℝ) = r
            simp only [K₁]; field_simp; ring
        _ = K₁ * ((Real.log (x : ℝ)) ^ 5 / (x : ℝ) ^ (1 / 4 : ℝ)) := by
            rw [hpow_id, ← div_eq_mul_inv (Real.log (x : ℝ) ^ 5)]
  -- Range 2 error (`q ∈ (⌊log x / 6⌋, ⌊√x / (log x)^6⌋]`, `O(1 / log x) → 0`):
  have hE2 := range2_sum_tendsto_zero_pow6 hc hC hdeg hbound
  -- Range 3 (`middleRange_sum_tendsto_zero_pow6`) and Range 4 (`O(1 / log x) → 0`):
  have hE3 := middleRange_sum_tendsto_zero_pow6 a
  have hE4 : Tendsto (fun x : ℕ =>
      ((largeRangeSet a x (Real.sqrt (x : ℝ) * Real.log (x : ℝ))).card : ℝ) /
        (primeCountLt x : ℝ))
      atTop (𝓝 0) := by
    set K₄ : ℝ := 8 * ((Nat.log 2 a.natAbs : ℝ) + 1)
    refine squeeze_zero' ?_ ?_ (by simpa [div_eq_mul_inv] using hinv_log.const_mul K₄ :
        Tendsto (fun x : ℕ => K₄ / Real.log (x : ℝ)) atTop (𝓝 0))
    · filter_upwards [eventually_ge_atTop 2] with x _
      exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · filter_upwards [eventually_ge_atTop 1000, primeCountLt_ge_chebyshev_erh,
        (tendsto_log_pow_div_rpow_erh 1 (by norm_num : (0 : ℝ) < 1 / 2)).eventually
          (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with x hx hpi hratio
      have hxR : (1000 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
      have hxpos : (0 : ℝ) < (x : ℝ) := by linarith
      have hlog_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by linarith)
      set ξ₃ := Real.sqrt (x : ℝ) * Real.log (x : ℝ)
      have hcard : ((largeRangeSet a x ξ₃).card : ℝ) ≤
          (⌊(x : ℝ) / ξ₃⌋₊ : ℝ) * ((⌊(x : ℝ) / ξ₃⌋₊ : ℝ) + 1) * ((Nat.log 2 a.natAbs : ℝ) + 1) := by
        exact_mod_cast card_largeRangeSet_le ha x (by positivity)
      have hM_le : (⌊(x : ℝ) / ξ₃⌋₊ : ℝ) ≤ Real.sqrt (x : ℝ) / Real.log (x : ℝ) := by
        calc (⌊(x : ℝ) / ξ₃⌋₊ : ℝ) ≤ (x : ℝ) / ξ₃ := Nat.floor_le (by positivity)
          _ = Real.sqrt (x : ℝ) / Real.log (x : ℝ) := by
              simp only [ξ₃]
              have hsq := Real.mul_self_sqrt hxpos.le
              field_simp; linarith
      have hratio1 : Real.log (x : ℝ) ≤ Real.sqrt (x : ℝ) := by
        have h1 : Real.log (x : ℝ) / (x : ℝ) ^ (1 / 2 : ℝ) < 1 := by simpa [pow_one] using hratio
        rw [← Real.sqrt_eq_rpow, div_lt_one (Real.sqrt_pos.mpr hxpos)] at h1; exact h1.le
      have hM1 : (1 : ℝ) ≤ Real.sqrt (x : ℝ) / Real.log (x : ℝ) := (one_le_div hlog_pos).mpr hratio1
      have hnum : ((largeRangeSet a x ξ₃).card : ℝ) ≤
          2 * ((Nat.log 2 a.natAbs : ℝ) + 1) * ((x : ℝ) / (Real.log (x : ℝ)) ^ 2) := by
        have hsq := Real.mul_self_sqrt hxpos.le
        have hprod : (⌊(x : ℝ) / ξ₃⌋₊ : ℝ) * ((⌊(x : ℝ) / ξ₃⌋₊ : ℝ) + 1) ≤
            2 * ((x : ℝ) / (Real.log (x : ℝ)) ^ 2) := by
          calc _ ≤ (Real.sqrt (x : ℝ) / Real.log (x : ℝ)) *
                  (2 * (Real.sqrt (x : ℝ) / Real.log (x : ℝ))) := by gcongr; linarith
            _ = 2 * ((Real.sqrt (x : ℝ) * Real.sqrt (x : ℝ)) / (Real.log (x : ℝ)) ^ 2) := by ring
            _ = 2 * ((x : ℝ) / (Real.log (x : ℝ)) ^ 2) := by rw [hsq]
        have := mul_le_mul_of_nonneg_right hprod
          (show 0 ≤ (Nat.log 2 a.natAbs : ℝ) + 1 by positivity)
        nlinarith
      calc ((largeRangeSet a x ξ₃).card : ℝ) / (primeCountLt x : ℝ)
          ≤ (2 * ((Nat.log 2 a.natAbs : ℝ) + 1) * ((x : ℝ) / (Real.log (x : ℝ)) ^ 2)) /
              ((1 / 4 : ℝ) * (x : ℝ) / Real.log (x : ℝ)) :=
            div_le_div₀ (by positivity) hnum (by positivity) hpi
        _ = K₄ / Real.log (x : ℝ) := by simp only [K₄]; field_simp; ring
  have hconst : Tendsto (fun x : ℕ => (a.natAbs.primeFactors.card : ℝ) / (primeCountLt x : ℝ))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop hpi_atTop
  have hlower : Tendsto (fun x : ℕ =>
      (∑ k ∈ (primorial ⌊Real.log (x : ℝ) / 6⌋₊).divisors,
        (ArithmeticFunction.moebius k : ℝ) / (kummerDeg a k : ℝ)) -
      (∑ k ∈ (primorial ⌊Real.log (x : ℝ) / 6⌋₊).divisors,
        C * (Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 3 *
              Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1) * (x : ℝ)) +
            Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1)))) / (primeCountLt x : ℝ) -
      (∑ q ∈ (Finset.Ioc ⌊Real.log (x : ℝ) / 6⌋₊
        ⌊Real.sqrt (x : ℝ) / (Real.log (x : ℝ)) ^ 6⌋₊).filter Nat.Prime,
        (splitCount a q x : ℝ)) / (primeCountLt x : ℝ) -
      (∑ q ∈ (Finset.Ioc ⌊Real.sqrt (x : ℝ) / (Real.log (x : ℝ)) ^ 6⌋₊
        ⌊Real.sqrt (x : ℝ) * Real.log (x : ℝ)⌋₊).filter Nat.Prime,
        (splitCount a q x : ℝ)) / (primeCountLt x : ℝ) -
      ((largeRangeSet a x (Real.sqrt (x : ℝ) * Real.log (x : ℝ))).card : ℝ) /
        (primeCountLt x : ℝ))
      atTop (𝓝 (hooleyDensity a)) := by simpa using (((hmain.sub hE1).sub hE2).sub hE3).sub hE4
  have hupper : Tendsto (fun x : ℕ =>
      (∑ k ∈ (primorial ⌊Real.log (x : ℝ) / 6⌋₊).divisors,
        (ArithmeticFunction.moebius k : ℝ) / (kummerDeg a k : ℝ)) +
      (∑ k ∈ (primorial ⌊Real.log (x : ℝ) / 6⌋₊).divisors,
        C * (Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 3 *
              Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1) * (x : ℝ)) +
            Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1)))) / (primeCountLt x : ℝ) +
      (a.natAbs.primeFactors.card : ℝ) / (primeCountLt x : ℝ))
      atTop (𝓝 (hooleyDensity a)) := by simpa using (hmain.add hE1).add hconst
  -- Combine lower and upper sieve sandwiches identically to `SieveAssembly.lean`.
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop 100, primeCountLt_ge_chebyshev_erh] with x hx hpi
    have hxR : (100 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    have hlog_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by linarith)
    have hpi_pos : 0 < (primeCountLt x : ℝ) := lt_of_lt_of_le (by positivity) hpi
    set m₁ := ⌊Real.log (x : ℝ) / 6⌋₊
    set m₂ := ⌊Real.sqrt (x : ℝ) / (Real.log (x : ℝ)) ^ 6⌋₊
    set ξ₃ := Real.sqrt (x : ℝ) * Real.log (x : ℝ)
    set m₃ := ⌊ξ₃⌋₊
    have hbox : siftedCount a (primorial m₁) x ≤
        primRootCount a x +
          (∑ q ∈ (Finset.Ioc m₁ m₂).filter Nat.Prime, splitCount a q x) +
          (∑ q ∈ (Finset.Ioc m₂ m₃).filter Nat.Prime, splitCount a q x) +
          (largeRangeSet a x ξ₃).card := by
      classical
      set A := (Finset.range x).filter fun p : ℕ =>
        p.Prime ∧ ¬((p : ℤ) ∣ a) ∧ ∀ q ∈ (primorial m₁).primeFactors, ¬ splitsInKummer a q p
      set B := (Finset.range x).filter fun p : ℕ => p ∈ S a
      set R₂ := ((Finset.Ioc m₁ m₂).filter Nat.Prime).biUnion
        (fun q => (Finset.range x).filter fun p : ℕ => splitsInKummer a q p)
      set R₃ := ((Finset.Ioc m₂ m₃).filter Nat.Prime).biUnion
        (fun q => (Finset.range x).filter fun p : ℕ => splitsInKummer a q p)
      have hsub : A ⊆ B ∪ R₂ ∪ R₃ ∪ largeRangeSet a x ξ₃ := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpx, hpp, hpa, hno⟩
        by_cases hS : p ∈ S a
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpx, hS⟩)))
        · have hex : ∃ q : ℕ, q.Prime ∧ splitsInKummer a q p := by
            by_contra hall; push Not at hall
            exact hS ((mem_S_iff_forall_prime_not_splitsInKummer hpp hpa).mpr hall)
          rcases hex with ⟨q, hqp, hqsp⟩
          have hqm₁ : m₁ < q := by
            by_contra hle; push Not at hle
            exact hno q (by rw [primeFactors_primorial, Nat.mem_primesLE]; exact ⟨hle, hqp⟩) hqsp
          by_cases hqm₂ : q ≤ m₂
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨q,
                Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hqm₁, hqm₂⟩, hqp⟩,
                Finset.mem_filter.mpr ⟨hpx, hqsp⟩⟩)))
          · by_cases hqm₃ : q ≤ m₃
            · exact Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_biUnion.mpr ⟨q,
                  Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hqm₃⟩, hqp⟩,
                  Finset.mem_filter.mpr ⟨hpx, hqsp⟩⟩))
            · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpx, q, hqp, ?_, hqsp⟩)
              have hqgt : (m₃ : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast (show m₃ + 1 ≤ q by omega)
              linarith [Nat.lt_floor_add_one ξ₃]
      have h1 : A.card ≤ B.card + R₂.card + R₃.card + (largeRangeSet a x ξ₃).card := by
        have := Finset.card_le_card hsub
        have := Finset.card_union_le (B ∪ R₂ ∪ R₃) (largeRangeSet a x ξ₃)
        have := Finset.card_union_le (B ∪ R₂) R₃
        have := Finset.card_union_le B R₂
        omega
      have hR₂ : R₂.card ≤ ∑ q ∈ (Finset.Ioc m₁ m₂).filter Nat.Prime, splitCount a q x :=
        Finset.card_biUnion_le
      have hR₃ : R₃.card ≤ ∑ q ∈ (Finset.Ioc m₂ m₃).filter Nat.Prime, splitCount a q x :=
        Finset.card_biUnion_le
      change A.card ≤ B.card + _ + _ + _
      omega
    have hboxR : (siftedCount a (primorial m₁) x : ℝ) ≤
        (primRootCount a x : ℝ) +
          (∑ q ∈ (Finset.Ioc m₁ m₂).filter Nat.Prime, (splitCount a q x : ℝ)) +
          (∑ q ∈ (Finset.Ioc m₂ m₃).filter Nat.Prime, (splitCount a q x : ℝ)) +
          ((largeRangeSet a x ξ₃).card : ℝ) := by exact_mod_cast hbox
    have hsift := siftedCount_eq_sum_moebius_splitCount a (squarefree_primorial m₁) x
    have hdiff : |(siftedCount a (primorial m₁) x : ℝ) -
        (primeCountLt x : ℝ) * ∑ k ∈ (primorial m₁).divisors,
          (ArithmeticFunction.moebius k : ℝ) / (kummerDeg a k : ℝ)| ≤
        ∑ k ∈ (primorial m₁).divisors,
          C * (Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 3 *
                Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1) * (x : ℝ)) +
              Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1))) := by
      rw [hsift, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
      have hksq : Squarefree k :=
        (squarefree_primorial m₁).squarefree_of_dvd (Nat.dvd_of_mem_divisors hk)
      rw [show (ArithmeticFunction.moebius k : ℝ) * (splitCount a k x : ℝ) -
          (primeCountLt x : ℝ) * ((ArithmeticFunction.moebius k : ℝ) / (kummerDeg a k : ℝ)) =
          (ArithmeticFunction.moebius k : ℝ) *
            ((splitCount a k x : ℝ) - (primeCountLt x : ℝ) / (kummerDeg a k : ℝ)) by ring, abs_mul]
      have hmu : |(ArithmeticFunction.moebius k : ℝ)| ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := k)
      exact (mul_le_mul hmu (hbound k hksq x (by omega)) (abs_nonneg _) zero_le_one).trans
        (by rw [one_mul])
    have hsift_ge := (abs_sub_le_iff.mp hdiff).2
    have hdiv : (∑ k ∈ (primorial m₁).divisors,
          (ArithmeticFunction.moebius k : ℝ) / (kummerDeg a k : ℝ)) -
        (∑ k ∈ (primorial m₁).divisors,
          C * (Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 3 *
                Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1) * (x : ℝ)) +
              Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1)))) / (primeCountLt x : ℝ) ≤
        (siftedCount a (primorial m₁) x : ℝ) / (primeCountLt x : ℝ) := by
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hpi_pos]; linarith
    have hbox_div : (siftedCount a (primorial m₁) x : ℝ) / (primeCountLt x : ℝ) ≤
        (primRootCount a x : ℝ) / (primeCountLt x : ℝ) +
          (∑ q ∈ (Finset.Ioc m₁ m₂).filter Nat.Prime,
            (splitCount a q x : ℝ)) / (primeCountLt x : ℝ) +
          (∑ q ∈ (Finset.Ioc m₂ m₃).filter Nat.Prime,
            (splitCount a q x : ℝ)) / (primeCountLt x : ℝ) +
          ((largeRangeSet a x ξ₃).card : ℝ) / (primeCountLt x : ℝ) := by
      rw [← add_div, ← add_div, ← add_div]; exact div_le_div_of_nonneg_right hboxR hpi_pos.le
    linarith
  · filter_upwards [eventually_ge_atTop 100, primeCountLt_ge_chebyshev_erh] with x hx hpi
    have hxR : (100 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    have hlog_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by linarith)
    have hpi_pos : 0 < (primeCountLt x : ℝ) := lt_of_lt_of_le (by positivity) hpi
    set m₁ := ⌊Real.log (x : ℝ) / 6⌋₊
    have hup_nat :
        primRootCount a x ≤ siftedCount a (primorial m₁) x + a.natAbs.primeFactors.card := by
      classical
      have hsub : ((Finset.range x).filter fun p : ℕ => p ∈ S a) ⊆
          ((Finset.range x).filter fun p : ℕ =>
            p.Prime ∧ ¬((p : ℤ) ∣ a) ∧ ∀ q ∈ (primorial m₁).primeFactors, ¬ splitsInKummer a q p) ∪
          a.natAbs.primeFactors := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpx, hS⟩
        by_cases hpa : (p : ℤ) ∣ a
        · exact Finset.mem_union_right _
            (Nat.mem_primeFactors.mpr ⟨hS.1, Int.ofNat_dvd_left.mp hpa, by omega⟩)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpx, hS.1, hpa, fun q hq =>
            (mem_S_iff_forall_prime_not_splitsInKummer hS.1 hpa).mp hS q
              (Nat.prime_of_mem_primeFactors hq)⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hup : (primRootCount a x : ℝ) ≤
        (siftedCount a (primorial m₁) x : ℝ) + (a.natAbs.primeFactors.card : ℝ) := by
      exact_mod_cast hup_nat
    have hsift := siftedCount_eq_sum_moebius_splitCount a (squarefree_primorial m₁) x
    have hdiff : |(siftedCount a (primorial m₁) x : ℝ) -
        (primeCountLt x : ℝ) * ∑ k ∈ (primorial m₁).divisors,
          (ArithmeticFunction.moebius k : ℝ) / (kummerDeg a k : ℝ)| ≤
        ∑ k ∈ (primorial m₁).divisors,
          C * (Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 3 *
                Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1) * (x : ℝ)) +
              Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1))) := by
      rw [hsift, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
      have hksq : Squarefree k :=
        (squarefree_primorial m₁).squarefree_of_dvd (Nat.dvd_of_mem_divisors hk)
      rw [show (ArithmeticFunction.moebius k : ℝ) * (splitCount a k x : ℝ) -
          (primeCountLt x : ℝ) * ((ArithmeticFunction.moebius k : ℝ) / (kummerDeg a k : ℝ)) =
          (ArithmeticFunction.moebius k : ℝ) *
            ((splitCount a k x : ℝ) - (primeCountLt x : ℝ) / (kummerDeg a k : ℝ)) by ring, abs_mul]
      have hmu : |(ArithmeticFunction.moebius k : ℝ)| ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := k)
      exact (mul_le_mul hmu (hbound k hksq x (by omega)) (abs_nonneg _) zero_le_one).trans
        (by rw [one_mul])
    have hsift_le := (abs_sub_le_iff.mp hdiff).1
    rw [div_le_iff₀ hpi_pos, add_mul, add_mul, div_mul_cancel₀ _ hpi_pos.ne',
      div_mul_cancel₀ _ hpi_pos.ne']
    linarith

/-! ### Part 3: Headline End-to-End Theorems (Target 1 All 4 Parts + Target 3 Erdős 985 `a = 2`) -/

/-- Master density theorem directly from verbatim `ERH` + `HasCompletedDedekindZeta`. -/
theorem artin_hasDensity_of_ERH_completed {a : ℤ} (ha : ¬IsSquare a) (ha' : a ≠ -1)
    (hERH : ∀ k : ℕ, Squarefree k → ERH.ExtendedRiemannHypothesis (KummerField a k))
    (hcomp : ∀ k : ℕ, Squarefree k →
      ∃ Z ξ, HasCompletedDedekindZeta (KummerField a k) Z ξ) :
    (S a).HasDensity (hooleyDensity a) {p : ℕ | p.Prime} := by
  have ha0 : a ≠ 0 := fun h => ha ⟨0, by simp [h]⟩
  have ha1 : a ≠ 1 := fun h => ha ⟨1, by simp [h]⟩
  have ha_abs : 2 ≤ a.natAbs := by omega
  obtain ⟨c, hc, hdeg⟩ := kummerDeg_ge_of_not_isSquare_ne_neg_one ha ha'
  have hlim := tendsto_primRootCount_div_primeCountLt_of_poly ha_abs hc hdeg
    (hooleySplittingBoundPoly_of_completed ha0 hERH hcomp)
  change Tendsto (fun x : ℕ => (S a).partialDensity {p : ℕ | p.Prime} x) atTop (𝓝 (hooleyDensity a))
  simpa [partialDensity_S_primes_eq] using hlim

/-- **Target 1 (`parts.i`) from verbatim ERH + `HasCompletedDedekindZeta`**. -/
theorem artin_parts_i_of_ERH_completed {a : ℤ} (ha : ¬IsSquare a) (ha' : a ≠ -1)
    (hERH : ∀ k : ℕ, Squarefree k → ERH.ExtendedRiemannHypothesis (KummerField a k))
    (hcomp : ∀ k : ℕ, Squarefree k →
      ∃ Z ξ, HasCompletedDedekindZeta (KummerField a k) Z ξ) :
    ∃ x > 0, (S a).HasDensity x {p : ℕ | p.Prime} :=
  ⟨hooleyDensity a, hooleyDensity_pos ha ha', artin_hasDensity_of_ERH_completed ha ha' hERH hcomp⟩

/-- **Target 1 (`parts.ii`) from verbatim ERH + `HasCompletedDedekindZeta`**. -/
theorem artin_parts_ii_of_ERH_completed {a a₀ b : ℤ} (ha : a = a₀ * b ^ 2)
    (ha' : ∀ n : ℤ, ∀ m : ℕ, m ≠ 1 → a ≠ n ^ m) (ha₀ : Squarefree a₀)
    (ha₀' : ¬a₀ ≡ 1 [ZMOD 4])
    (hERH : ∀ k : ℕ, Squarefree k → ERH.ExtendedRiemannHypothesis (KummerField a k))
    (hcomp : ∀ k : ℕ, Squarefree k →
      ∃ Z ξ, HasCompletedDedekindZeta (KummerField a k) Z ξ) :
    (S a).HasDensity ArtinConstant {p : ℕ | p.Prime} := by
  have hnsq : ¬IsSquare a := by
    rintro ⟨r, rfl⟩; exact ha' r 2 (by norm_num) (sq r).symm
  have hne : a ≠ -1 := fun h => ha' (-1) 3 (by norm_num) (by norm_num [h])
  rw [← hooleyDensity_eq_artinConstant ha ha' ha₀ ha₀']
  exact artin_hasDensity_of_ERH_completed hnsq hne hERH hcomp

/-- **Target 1 (`variants.part_ii_power_squarefreePart_not_modeq_one`) from ERH + completed ζ**. -/
theorem artin_pow_not_modeq_one_of_ERH_completed {a m b : ℕ} (ha : a = b ^ m)
    (hb : ∀ u v : ℕ, 1 < u → b ≠ v ^ u) (hm₁ : 1 < m) (hm₂ : Odd m)
    (hb' : ¬squarefreePart b ≡ 1 [MOD 4])
    (hERH : ∀ k : ℕ, Squarefree k → ERH.ExtendedRiemannHypothesis (KummerField (a : ℤ) k))
    (hcomp : ∀ k : ℕ, Squarefree k →
      ∃ Z ξ, HasCompletedDedekindZeta (KummerField (a : ℤ) k) Z ξ) :
    (S (a : ℤ)).HasDensity (ArtinConstant * powCorrectionFactor m) {p : ℕ | p.Prime} := by
  have hnsq : ¬IsSquare (a : ℤ) := by
    rintro ⟨r, hr⟩
    have ha_nat : a = r.natAbs ^ 2 := by simpa [Int.natAbs_mul, sq] using congr_arg Int.natAbs hr
    have hb0 : b ≠ 0 := fun h => hb 2 0 (by norm_num) (by simp [h])
    have heven : ∀ p : ℕ, Even (b.factorization p) := by
      intro p
      have hfac : (b ^ m).factorization p = (r.natAbs ^ 2).factorization p := by rw [← ha, ha_nat]
      simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hfac
      exact even_iff_two_dvd.mpr
        ((Nat.coprime_two_left.mpr hm₂).dvd_of_dvd_mul_left ⟨r.natAbs.factorization p, hfac⟩)
    refine hb 2 (b.factorization.prod fun p e => p ^ (e / 2)) (by norm_num) ?_
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hb0]
    dsimp only [Finsupp.prod]
    rw [sq, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← pow_add]; rcases heven p with ⟨t, ht⟩; congr 1; omega
  have hne : (a : ℤ) ≠ -1 := by omega
  rw [← hooleyDensity_eq_pow_not_modeq_one ha hb hm₁ hm₂ hb']
  exact artin_hasDensity_of_ERH_completed hnsq hne hERH hcomp

/-- **Target 1 (`variants.part_ii_power_squarefreePart_modeq_one`) from ERH + completed ζ**. -/
theorem artin_pow_modeq_one_of_ERH_completed {a m b : ℕ} (ha : a = b ^ m)
    (hb : ∀ u v : ℕ, 1 < u → b ≠ v ^ u) (hm₁ : 1 < m) (hm₂ : Odd m)
    (hb' : squarefreePart b ≡ 1 [MOD 4])
    (hERH : ∀ k : ℕ, Squarefree k → ERH.ExtendedRiemannHypothesis (KummerField (a : ℤ) k))
    (hcomp : ∀ k : ℕ, Squarefree k →
      ∃ Z ξ, HasCompletedDedekindZeta (KummerField (a : ℤ) k) Z ξ) :
    (S (a : ℤ)).HasDensity (ArtinConstant * powCorrectionFactor m * entanglementFactor b m)
      {p : ℕ | p.Prime} := by
  have hnsq : ¬IsSquare (a : ℤ) := by
    rintro ⟨r, hr⟩
    have ha_nat : a = r.natAbs ^ 2 := by simpa [Int.natAbs_mul, sq] using congr_arg Int.natAbs hr
    have hb0 : b ≠ 0 := fun h => hb 2 0 (by norm_num) (by simp [h])
    have heven : ∀ p : ℕ, Even (b.factorization p) := by
      intro p
      have hfac : (b ^ m).factorization p = (r.natAbs ^ 2).factorization p := by rw [← ha, ha_nat]
      simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hfac
      exact even_iff_two_dvd.mpr
        ((Nat.coprime_two_left.mpr hm₂).dvd_of_dvd_mul_left ⟨r.natAbs.factorization p, hfac⟩)
    refine hb 2 (b.factorization.prod fun p e => p ^ (e / 2)) (by norm_num) ?_
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hb0]
    dsimp only [Finsupp.prod]
    rw [sq, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← pow_add]; rcases heven p with ⟨t, ht⟩; congr 1; omega
  have hne : (a : ℤ) ≠ -1 := by omega
  rw [← hooleyDensity_eq_pow_modeq_one ha hb hm₁ hm₂ hb']
  exact artin_hasDensity_of_ERH_completed hnsq hne hERH hcomp

/-- **Target 3 (Erdős 985 `a = 2`) from verbatim ERH + `HasCompletedDedekindZeta`**. -/
theorem erdos_985_two_of_ERH_completed
    (hERH : ∀ k : ℕ, Squarefree k → ERH.ExtendedRiemannHypothesis (KummerField 2 k))
    (hcomp : ∀ k : ℕ, Squarefree k →
      ∃ Z ξ, HasCompletedDedekindZeta (KummerField 2 k) Z ξ) :
    {p : ℕ | p.Prime ∧ orderOf (2 : ZMod p) = p - 1}.Infinite := by
  have hnsq : ¬IsSquare (2 : ℤ) := by
    rintro ⟨r, hr⟩
    have h1 : 2 = r.natAbs * r.natAbs := by simpa [Int.natAbs_mul] using congr_arg Int.natAbs hr
    have hle : r.natAbs ≤ 2 := by nlinarith
    interval_cases r.natAbs <;> omega
  have hne : (2 : ℤ) ≠ -1 := by norm_num
  have hdens := artin_hasDensity_of_ERH_completed hnsq hne hERH hcomp
  have hlim : Tendsto (fun x : ℕ => (primRootCount 2 x : ℝ) / (primeCountLt x : ℝ))
      atTop (𝓝 (hooleyDensity 2)) := by
    simpa [Set.HasDensity, partialDensity_S_primes_eq] using hdens
  simpa [S] using infinite_S_of_pos_density (hooleyDensity_pos hnsq hne) hlim

end

end ArtinLayerB

