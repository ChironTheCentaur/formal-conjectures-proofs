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

public import FormalConjecturesProofs.Artin.BrunTitchmarsh
public import FormalConjecturesProofs.Artin.KummerDegrees
public import FormalConjecturesProofs.Erdos12DivisibilityFC

/-!
# Target 1 Layer A Capstone + Target 3 (Erdős 985 `a = 2`)

Wires together H1 (`KummerDegrees`), H3 (`Defs`), H5 (`BrunTitchmarsh`), H6 (`LargePrimeRange`),
and H7 (`SieveAssembly`) to prove all four conditional Artin primitive-root density theorems from
`FormalConjectures/Wikipedia/ArtinPrimitiveRootsConjecture.lean`, plus the Erdős 985 `a = 2`
infinitude corollary (`FormalConjectures/ErdosProblems/985.lean`), cleanly modulo Hooley's single
analytic H4 seam `HooleySplittingBound a`.
-/

@[expose] public section

set_option autoImplicit false

open Filter Topology

namespace ArtinLayerA

/-- Exact equality between `Set.partialDensity` relative to `{p : ℕ | p.Prime}` and our finite
prime counting ratio `primRootCount a x / primeCountLt x`. -/
lemma partialDensity_S_primes_eq (a : ℤ) (x : ℕ) :
    (S a).partialDensity {p : ℕ | p.Prime} x = (primRootCount a x : ℝ) / (primeCountLt x : ℝ) := by
  classical
  have h1 : ((S a ∩ {p : ℕ | p.Prime}) ∩ Set.Iio x) =
      (((Finset.range x).filter fun p : ℕ => p ∈ S a : Finset ℕ) : Set ℕ) := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Iio, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_range]
    exact ⟨fun ⟨⟨hpS, _⟩, hpx⟩ => ⟨hpx, hpS⟩, fun ⟨hpx, hpS⟩ => ⟨⟨hpS, hpS.1⟩, hpx⟩⟩
  have h2 : ({p : ℕ | p.Prime} ∩ Set.Iio x) =
      (((Finset.range x).filter Nat.Prime : Finset ℕ) : Set ℕ) := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Iio, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_range]
    exact ⟨fun ⟨hp, hpx⟩ => ⟨hpx, hp⟩, fun ⟨hpx, hp⟩ => ⟨hp, hpx⟩⟩
  simp only [Set.partialDensity, h1, h2, Set.ncard_coe_finset, primRootCount, primeCountLt]

/-- **Master Layer A convergence theorem**: for every integer `a` that is not a square and not `-1`,
Hooley's H4 splitting bound implies `(S a).HasDensity (hooleyDensity a) {p | p.Prime}`. -/
theorem artin_hasDensity_hooleyDensity {a : ℤ} (ha : ¬IsSquare a) (ha' : a ≠ -1)
    (hH4 : HooleySplittingBound a) :
    (S a).HasDensity (hooleyDensity a) {p : ℕ | p.Prime} := by
  have ha0 : a ≠ 0 := fun h => ha ⟨0, by simp [h]⟩
  have ha1 : a ≠ 1 := fun h => ha ⟨1, by simp [h]⟩
  have ha_abs : 2 ≤ a.natAbs := by omega
  obtain ⟨c, hc, hdeg⟩ := kummerDeg_ge_of_not_isSquare_ne_neg_one ha ha'
  have hlim := tendsto_primRootCount_div_primeCountLt ha_abs hc hdeg hH4
    (middleRange_sum_tendsto_zero a)
  change Tendsto (fun x : ℕ => (S a).partialDensity {p : ℕ | p.Prime} x) atTop
    (𝓝 (hooleyDensity a))
  simpa [partialDensity_S_primes_eq] using hlim

/-- **Target 1 (`parts.i`) from H4**: for every `a` with `¬IsSquare a` and `a ≠ -1`, `S a` has
strictly positive density among the primes under `HooleySplittingBound a`. -/
theorem artin_parts_i_of_H4 {a : ℤ} (ha : ¬IsSquare a) (ha' : a ≠ -1)
    (hH4 : HooleySplittingBound a) :
    ∃ x > 0, (S a).HasDensity x {p : ℕ | p.Prime} :=
  ⟨hooleyDensity a, hooleyDensity_pos ha ha', artin_hasDensity_hooleyDensity ha ha' hH4⟩

/-- **Target 1 (`parts.ii`) from H4**: exact Artin constant density when `a` is not a nontrivial
power and `a₀ ≢ 1 (mod 4)`. -/
theorem artin_parts_ii_of_H4 {a a₀ b : ℤ} (ha : a = a₀ * b ^ 2)
    (ha' : ∀ n : ℤ, ∀ m : ℕ, m ≠ 1 → a ≠ n ^ m) (ha₀ : Squarefree a₀)
    (ha₀' : ¬a₀ ≡ 1 [ZMOD 4]) (hH4 : HooleySplittingBound a) :
    (S a).HasDensity ArtinConstant {p : ℕ | p.Prime} := by
  have hnsq : ¬IsSquare a := by
    rintro ⟨r, rfl⟩
    exact ha' r 2 (by norm_num) (sq r).symm
  have hne : a ≠ -1 := fun h => ha' (-1) 3 (by norm_num) (by norm_num [h])
  rw [← hooleyDensity_eq_artinConstant ha ha' ha₀ ha₀']
  exact artin_hasDensity_hooleyDensity hnsq hne hH4

/-- **Target 1 (`variants.part_ii_power_squarefreePart_not_modeq_one`) from H4**. -/
theorem artin_pow_not_modeq_one_of_H4 {a m b : ℕ} (ha : a = b ^ m)
    (hb : ∀ u v : ℕ, 1 < u → b ≠ v ^ u) (hm₁ : 1 < m) (hm₂ : Odd m)
    (hb' : ¬squarefreePart b ≡ 1 [MOD 4]) (hH4 : HooleySplittingBound (a : ℤ)) :
    (S (a : ℤ)).HasDensity (ArtinConstant * powCorrectionFactor m) {p : ℕ | p.Prime} := by
  have hnsq : ¬IsSquare (a : ℤ) := by
    rintro ⟨r, hr⟩
    have ha_nat : a = r.natAbs ^ 2 := by
      have h1 := congr_arg Int.natAbs hr
      simpa [Int.natAbs_mul, sq] using h1
    have hb0 : b ≠ 0 := fun h => hb 2 0 (by norm_num) (by simp [h])
    have hr0 : r.natAbs ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by norm_num)] at ha_nat
      exact pow_ne_zero m hb0 (ha.symm.trans ha_nat)
    have hsq_b : ∃ t : ℕ, b = t ^ 2 := by
      refine ⟨b.factorization.prod fun p e => p ^ (e / 2), ?_⟩
      have heven : ∀ p : ℕ, Even (b.factorization p) := by
        intro p
        have hfac : (b ^ m).factorization p = (r.natAbs ^ 2).factorization p := by
          rw [← ha, ha_nat]
        simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hfac
        have h2dvd : 2 ∣ m * b.factorization p := ⟨r.natAbs.factorization p, hfac⟩
        have h2b : 2 ∣ b.factorization p :=
          (Nat.coprime_two_left.mpr hm₂).dvd_of_dvd_mul_left h2dvd
        exact even_iff_two_dvd.mpr h2b
      conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hb0]
      dsimp only [Finsupp.prod]
      rw [sq, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [← pow_add]
      rcases heven p with ⟨k, hk⟩
      congr 1; omega
    rcases hsq_b with ⟨t, ht⟩
    exact hb 2 t (by norm_num) ht
  have hne : (a : ℤ) ≠ -1 := by omega
  rw [← hooleyDensity_eq_pow_not_modeq_one ha hb hm₁ hm₂ hb']
  exact artin_hasDensity_hooleyDensity hnsq hne hH4

/-- **Target 1 (`variants.part_ii_power_squarefreePart_modeq_one`) from H4**. -/
theorem artin_pow_modeq_one_of_H4 {a m b : ℕ} (ha : a = b ^ m)
    (hb : ∀ u v : ℕ, 1 < u → b ≠ v ^ u) (hm₁ : 1 < m) (hm₂ : Odd m)
    (hb' : squarefreePart b ≡ 1 [MOD 4]) (hH4 : HooleySplittingBound (a : ℤ)) :
    (S (a : ℤ)).HasDensity (ArtinConstant * powCorrectionFactor m * entanglementFactor b m)
      {p : ℕ | p.Prime} := by
  have hnsq : ¬IsSquare (a : ℤ) := by
    rintro ⟨r, hr⟩
    have ha_nat : a = r.natAbs ^ 2 := by
      have h1 := congr_arg Int.natAbs hr
      simpa [Int.natAbs_mul, sq] using h1
    have hb0 : b ≠ 0 := fun h => hb 2 0 (by norm_num) (by simp [h])
    have heven : ∀ p : ℕ, Even (b.factorization p) := by
      intro p
      have hfac : (b ^ m).factorization p = (r.natAbs ^ 2).factorization p := by
        rw [← ha, ha_nat]
      simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hfac
      have h2dvd : 2 ∣ m * b.factorization p := ⟨r.natAbs.factorization p, hfac⟩
      exact even_iff_two_dvd.mpr ((Nat.coprime_two_left.mpr hm₂).dvd_of_dvd_mul_left h2dvd)
    have hsq_b : ∃ t : ℕ, b = t ^ 2 := by
      refine ⟨b.factorization.prod fun p e => p ^ (e / 2), ?_⟩
      conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hb0]
      dsimp only [Finsupp.prod]
      rw [sq, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [← pow_add]
      rcases heven p with ⟨k, hk⟩
      congr 1; omega
    rcases hsq_b with ⟨t, ht⟩
    exact hb 2 t (by norm_num) ht
  have hne : (a : ℤ) ≠ -1 := by omega
  rw [← hooleyDensity_eq_pow_modeq_one ha hb hm₁ hm₂ hb']
  exact artin_hasDensity_hooleyDensity hnsq hne hH4

/-- **Target 3 (Erdős 985 `a = 2`) from H4**: under `HooleySplittingBound 2`, infinitely many
primes have `2` as a primitive root. -/
theorem erdos_985_two_of_H4 (hH4 : HooleySplittingBound 2) :
    {p : ℕ | p.Prime ∧ orderOf (2 : ZMod p) = p - 1}.Infinite := by
  have hnsq : ¬IsSquare (2 : ℤ) := by
    rintro ⟨r, hr⟩
    have h1 : 2 = r.natAbs * r.natAbs := by
      have := congr_arg Int.natAbs hr
      simpa [Int.natAbs_mul] using this
    have hle : r.natAbs ≤ 2 := by nlinarith
    interval_cases r.natAbs <;> omega
  have hne : (2 : ℤ) ≠ -1 := by norm_num
  have hdens := artin_hasDensity_hooleyDensity hnsq hne hH4
  have hlim : Tendsto (fun x : ℕ => (primRootCount 2 x : ℝ) / (primeCountLt x : ℝ))
      atTop (𝓝 (hooleyDensity 2)) := by
    simpa [Set.HasDensity, partialDensity_S_primes_eq] using hdens
  simpa [S] using infinite_S_of_pos_density (hooleyDensity_pos hnsq hne) hlim

end ArtinLayerA
