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

public import FormalConjecturesProofs.Artin.KummerSplitting
public import Mathlib.Algebra.BigOperators.Module
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.NumberTheory.RamificationInertia.Inertia

/-!
# Target 1 Layer B (B2): Prime-Ideal Counts and the Dedekind Chebyshev Function

For `K_k = KummerField a k` (`a ≠ 0`, `k ≥ 1`) we prove:

1. `card_primes_absNorm_eq_prime`: for a prime `p ∤ k * a`, the number of maximal ideals of
   `𝓞 K_k` of norm `p` is `kummerDeg a k` if `splitsInKummer a k p` and `0` otherwise
   (Galois fundamental identity `#primesOver * e * f = [K_k : ℚ]`, `e = 1` from
   `not_dvd_discr_kummerField`, `f = 1` from `splitsInKummer_iff_complete_splitting`).
2. `abs_psiDedekind_div_sub_sum_log_le`: `|ψ_{K_k}(x) / [K_k : ℚ] - θ_k(x)| ≤ √x log x +
   log (2k(|a|+1))`, where `θ_k(x)` sums `log p` over primes `p < x` splitting in `K_k`.
3. `hooleySplittingBound_of_dedekindExplicitFormula`: a GRH-type explicit formula for
   `ψ_{K_k}`, with one constant `C₀` for all squarefree `k`, implies `HooleySplittingBound a`
   (Abel summation against `1 / log m`, cancelling the main term against `K_1`).
-/

@[expose] public section

set_option autoImplicit false

open NumberField Polynomial

namespace ArtinLayerA

/-! ### Part 1: Counting primes of norm `p` -/

/-- `KummerField a k` is Galois over `ℚ`. -/
theorem kummerField_isGalois (a : ℤ) (k : ℕ) : IsGalois ℚ (KummerField a k) := IsGalois.mk

/-- `K_1 = ℚ`: `kummerDeg a 1 = 1`. -/
theorem kummerDeg_one (a : ℤ) : kummerDeg a 1 = 1 := by
  unfold kummerDeg
  have h := SplittingField.adjoin_rootSet (X ^ 1 - C (a : ℚ))
  have hbot : (⊥ : Subalgebra ℚ (X ^ 1 - C (a : ℚ)).SplittingField) = ⊤ := by
    rw [← h]
    refine le_antisymm bot_le (Algebra.adjoin_le ?_)
    intro r hr
    rw [mem_rootSet] at hr
    have h2 := hr.2
    simp only [pow_one, map_sub, aeval_X, aeval_C] at h2
    rw [sub_eq_zero.mp h2]
    exact Subalgebra.algebraMap_mem _ _
  exact Subalgebra.bot_eq_top_iff_finrank_eq_one.mp hbot

theorem kummerDeg_pos (a : ℤ) (k : ℕ) : 0 < kummerDeg a k := Module.finrank_pos

/-- The primes of `𝓞 L` above a rational prime `p` are the maximal ideals containing `p`. -/
theorem mem_primesOverFinset_iff_isMaximal (L : Type*) [Field L] [NumberField L] {p : ℕ}
    (hp : p.Prime) (P : Ideal (𝓞 L)) :
    P ∈ IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 L) ↔
      P.IsMaximal ∧ (p : 𝓞 L) ∈ P := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hne : Ideal.span {(p : ℤ)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact hpZ.ne_zero
  have : (Ideal.span {(p : ℤ)}).IsMaximal :=
    ((Ideal.span_singleton_prime hpZ.ne_zero).mpr hpZ).isMaximal hne
  rw [← Finset.mem_coe, IsDedekindDomain.coe_primesOverFinset hne]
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

/-- Galois fundamental identity `#{P ∣ p} * (e * f) = [L : ℚ]`. -/
theorem card_primesOverFinset_mul (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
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

/-- At most `[L : ℚ]` primes of `𝓞 L` lie above `p`. -/
theorem card_primesOverFinset_le (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
    {p : ℕ} (hp : p.Prime) :
    (IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 L)).card ≤
      Module.finrank ℚ L := by
  have h := card_primesOverFinset_mul L hp
  have hpos : 0 < Module.finrank ℚ L := Module.finrank_pos
  have hef : 0 < (Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 L) *
      (Ideal.span {(p : ℤ)}).inertiaDegIn (𝓞 L) := by
    rcases Nat.eq_zero_or_pos ((Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 L) *
      (Ideal.span {(p : ℤ)}).inertiaDegIn (𝓞 L)) with h0 | h0
    · rw [h0, mul_zero] at h; omega
    · exact h0
  calc _ ≤ _ := Nat.le_mul_of_pos_right _ hef
    _ = _ := h

/-- Every prime of `𝓞 L` above `p` has norm `p ^ f` with `f ≥ 1`. -/
theorem absNorm_eq_pow_of_mem_primesOverFinset (L : Type*) [Field L] [NumberField L] {p : ℕ}
    (hp : p.Prime) {P : Ideal (𝓞 L)}
    (hP : P ∈ IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 L)) :
    ∃ f : ℕ, 0 < f ∧ Ideal.absNorm P = p ^ f := by
  obtain ⟨hmax, hmem⟩ := (mem_primesOverFinset_iff_isMaximal L hp P).mp hP
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have : P.IsPrime := hmax.isPrime
  have : P.LiesOver (Ideal.span {(p : ℤ)}) :=
    (Ideal.liesOver_span_iff hmax.ne_top hpZ).mpr (by simpa using hmem)
  refine ⟨P.inertiaDeg ℤ, Ideal.inertiaDeg_pos P ℤ, ?_⟩
  rw [← Ideal.natAbs_pow_inertiaDeg (p : ℤ) P, Int.natAbs_natCast]

open Classical in
/-- Finset form of `card_primes_absNorm_eq_prime`. -/
theorem card_filter_absNorm_eq_prime {a : ℤ} (ha0 : a ≠ 0) {k p : ℕ} (hk : 1 ≤ k)
    (hp : p.Prime) (hpk : ¬(p ∣ k)) (hpa : ¬((p : ℤ) ∣ a)) :
    ((IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)})
        (𝓞 (KummerField a k))).filter (fun P => Ideal.absNorm P = p)).card =
      if splitsInKummer a k p then kummerDeg a k else 0 := by
  have := kummerField_isGalois a k
  split_ifs with hs
  · rw [Finset.filter_true_of_mem]
    · have h := card_primesOverFinset_mul (KummerField a k) hp
      obtain ⟨P, hPmax, hpP⟩ := exists_maximal_mem_prime (KummerField a k) hp
      have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have : P.IsPrime := hPmax.isPrime
      have : P.LiesOver (Ideal.span {(p : ℤ)}) :=
        (Ideal.liesOver_span_iff hPmax.ne_top hpZ).mpr (by simpa using hpP)
      have he : (Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 (KummerField a k)) = 1 := by
        rw [Ideal.ramificationIdxIn_eq_ramificationIdx _ P Gal(KummerField a k/ℚ)]
        have : Algebra.IsUnramifiedAt ℤ P :=
          (NumberField.not_dvd_discr_iff_forall_mem (KummerField a k) (𝓞 (KummerField a k))
            hpZ).mp (not_dvd_discr_kummerField ha0 hk hp hpk hpa) P hPmax.isPrime
            (by simpa using hpP)
        exact Ideal.ramificationIdx_eq_one P ℤ
      have hf : (Ideal.span {(p : ℤ)}).inertiaDegIn (𝓞 (KummerField a k)) = 1 := by
        rw [Ideal.inertiaDegIn_eq_inertiaDeg _ P Gal(KummerField a k/ℚ)]
        have hn := Ideal.natAbs_pow_inertiaDeg (p : ℤ) P
        rw [Int.natAbs_natCast, absNorm_eq_prime_of_splitsInKummer ha0 hk hpk hs hPmax hpP] at hn
        exact Nat.pow_right_injective hp.two_le (hn.trans (pow_one p).symm)
      rw [he, hf, mul_one, mul_one] at h
      exact h
    · intro P hP
      obtain ⟨hmax, hmem⟩ := (mem_primesOverFinset_iff_isMaximal _ hp P).mp hP
      exact absNorm_eq_prime_of_splitsInKummer ha0 hk hpk hs hmax hmem
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro P hP hnorm
    obtain ⟨hmax, -⟩ := (mem_primesOverFinset_iff_isMaximal _ hp P).mp hP
    exact hs ((splitsInKummer_iff_exists_absNorm_eq ha0 hk hp hpk hpa).mpr ⟨P, hmax, hnorm⟩)

open Classical in
/-- **ARTIN-B2 (prime-ideal count)**: for a prime `p ∤ k * a`, `𝓞 K_k` has exactly
`kummerDeg a k` maximal ideals of norm `p` if `splitsInKummer a k p`, and none otherwise. -/
theorem card_primes_absNorm_eq_prime {a : ℤ} (ha0 : a ≠ 0) {k p : ℕ} (hk : 1 ≤ k)
    (hp : p.Prime) (hpk : ¬(p ∣ k)) (hpa : ¬((p : ℤ) ∣ a)) :
    Set.ncard {P : Ideal (𝓞 (KummerField a k)) | P.IsMaximal ∧ Ideal.absNorm P = p} =
      if splitsInKummer a k p then kummerDeg a k else 0 := by
  rw [← card_filter_absNorm_eq_prime ha0 hk hp hpk hpa, ← Set.ncard_coe_finset]
  congr 1
  ext P
  simp only [Set.mem_ofPred_eq, Finset.coe_filter, mem_primesOverFinset_iff_isMaximal _ hp]
  exact ⟨fun h => ⟨⟨h.1, mem_of_absNorm_eq_prime h.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩

/-! ### Part 2: The Dedekind Chebyshev function -/

/-- Contribution of the primes of `𝓞 K` above `p` to `psiDedekind K x`. -/
noncomputable def psiLocal (K : Type*) [Field K] [NumberField K] (x p : ℕ) : ℝ :=
  ∑ P ∈ IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 K),
    ∑ _m ∈ (Finset.Icc 1 x).filter (fun m => Ideal.absNorm P ^ m < x),
      Real.log (Ideal.absNorm P : ℝ)

/-- Chebyshev function of `K`: `ψ_K(x) = ∑ log N(P)` over nonzero prime ideals `P` of `𝓞 K`
and `m ≥ 1` with `N(P)^m < x`. Each such `P` lies over a unique prime `p ≤ N(P) < x`, and
`m < 2^m ≤ N(P)^m < x`, so grouping by `p < x` and `1 ≤ m ≤ x` loses no term. -/
noncomputable def psiDedekind (K : Type*) [Field K] [NumberField K] (x : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range x).filter Nat.Prime, psiLocal K x p

theorem sum_log_pow_lt_le {N x : ℕ} (hN : 2 ≤ N) (hx : x ≠ 0) :
    ∑ _m ∈ (Finset.Icc 1 x).filter (fun m => N ^ m < x), Real.log (N : ℝ) ≤
      Real.log (x : ℝ) := by
  rw [Finset.sum_const, nsmul_eq_mul]
  have hsub : (Finset.Icc 1 x).filter (fun m => N ^ m < x) ⊆ Finset.Icc 1 (Nat.log N x) := by
    intro m hm
    rw [Finset.mem_filter, Finset.mem_Icc] at hm
    rw [Finset.mem_Icc]
    exact ⟨hm.1.1, Nat.le_log_of_pow_le (by omega) hm.2.le⟩
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hcard
  have hpow : N ^ Nat.log N x ≤ x := Nat.pow_log_le_self N hx
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg N
  calc _ ≤ (Nat.log N x : ℝ) * Real.log (N : ℝ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hlogN
    _ = Real.log ((N : ℝ) ^ Nat.log N x) := by rw [Real.log_pow]
    _ ≤ Real.log (x : ℝ) := by
        apply Real.log_le_log (by positivity)
        exact_mod_cast hpow

theorem psiLocal_nonneg (K : Type*) [Field K] [NumberField K] (x p : ℕ) :
    0 ≤ psiLocal K x p :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _

theorem psiLocal_le (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K] {x p : ℕ}
    (hp : p.Prime) (hx : x ≠ 0) :
    psiLocal K x p ≤ (Module.finrank ℚ K : ℝ) * Real.log (x : ℝ) := by
  unfold psiLocal
  calc _ ≤ ∑ P ∈ IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 K),
        Real.log (x : ℝ) := by
        refine Finset.sum_le_sum fun P hP => ?_
        obtain ⟨f, hf, hN⟩ := absNorm_eq_pow_of_mem_primesOverFinset K hp hP
        have h2 : 2 ≤ Ideal.absNorm P := by
          rw [hN]
          calc 2 ≤ p := hp.two_le
            _ = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ f := Nat.pow_le_pow_right hp.pos hf
        exact sum_log_pow_lt_le h2 hx
    _ = _ * Real.log (x : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right
        (by exact_mod_cast card_primesOverFinset_le K hp) (Real.log_natCast_nonneg x)

open Classical in
theorem psiLocal_eq_of_le_sq (K : Type*) [Field K] [NumberField K] {x p : ℕ}
    (hp : p.Prime) (hpx : p < x) (hxp : x ≤ p * p) :
    psiLocal K x p = (((IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 K)).filter
      (fun P => Ideal.absNorm P = p)).card : ℝ) * Real.log (p : ℝ) := by
  unfold psiLocal
  rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun P hP => ?_
  obtain ⟨f, hf, hN⟩ := absNorm_eq_pow_of_mem_primesOverFinset K hp hP
  by_cases hf1 : f = 1
  · subst hf1
    rw [pow_one] at hN
    have hfilt : (Finset.Icc 1 x).filter (fun m => Ideal.absNorm P ^ m < x) = {1} := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton, hN]
      constructor
      · rintro ⟨⟨h1, -⟩, hlt⟩
        by_contra hm
        have : p * p ≤ p ^ m := by
          rw [← pow_two]; exact Nat.pow_le_pow_right hp.pos (by omega)
        linarith
      · rintro rfl
        exact ⟨⟨le_rfl, by omega⟩, by simpa using hpx⟩
    rw [hfilt, Finset.sum_singleton, hN, ite_eq_left rfl, Nat.cast_one, one_mul]
  · have hfilt : (Finset.Icc 1 x).filter (fun m => Ideal.absNorm P ^ m < x) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro m hm hlt
      rw [Finset.mem_Icc] at hm
      have h1 : p * p ≤ p ^ f := by
        rw [← pow_two]; exact Nat.pow_le_pow_right hp.pos (by omega)
      have h2 : p ^ f ≤ (p ^ f) ^ m := Nat.le_self_pow (by omega) _
      rw [hN] at hlt
      linarith
    have hne : Ideal.absNorm P ≠ p := by
      rw [hN]
      intro h
      exact hf1 (Nat.pow_right_injective hp.two_le (h.trans (pow_one p).symm))
    rw [hfilt, Finset.sum_empty, ite_eq_right hne, Nat.cast_zero, zero_mul]

theorem sum_log_primeFactors_le (n : ℕ) (hn : n ≠ 0) :
    ∑ p ∈ n.primeFactors, Real.log (p : ℝ) ≤ Real.log (n : ℝ) := by
  rw [← Real.log_prod (fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)]
  apply Real.log_le_log
  · exact Finset.prod_pos fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  · rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n)

open Classical in
/-- **ARTIN-B2 (ψ versus θ)**: `|ψ_{K_k}(x) / [K_k : ℚ] - ∑_{p < x split} log p| ≤
√x log x + log (2k(|a|+1))`. Prime powers `N(P)^m` with `N(P)^m ≠ p` force `p < √x`, and
ramified primes `p ∣ k * a` contribute at most `log (k * |a|)`. -/
theorem abs_psiDedekind_div_sub_sum_log_le {a : ℤ} (ha0 : a ≠ 0) {k : ℕ} (hk : 1 ≤ k)
    (x : ℕ) :
    |psiDedekind (KummerField a k) x / (kummerDeg a k : ℝ) -
        ∑ p ∈ (Finset.range x).filter (fun p => splitsInKummer a k p), Real.log (p : ℝ)| ≤
      Real.sqrt (x : ℝ) * Real.log (x : ℝ) +
        Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1)) := by
  have := kummerField_isGalois a k
  have hn : (0 : ℝ) < kummerDeg a k := by exact_mod_cast kummerDeg_pos a k
  have hθ : ∑ p ∈ (Finset.range x).filter (fun p => splitsInKummer a k p), Real.log (p : ℝ) =
      ∑ p ∈ (Finset.range x).filter Nat.Prime,
        (if splitsInKummer a k p then Real.log (p : ℝ) else 0) := by
    rw [← Finset.sum_filter, Finset.filter_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext p
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨h.1, h.2.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  rw [hθ, psiDedekind, Finset.sum_div, ← Finset.sum_sub_distrib]
  have hlogx : 0 ≤ Real.log (x : ℝ) := Real.log_natCast_nonneg x
  have hbound : ∀ p ∈ (Finset.range x).filter Nat.Prime,
      |psiLocal (KummerField a k) x p / (kummerDeg a k : ℝ) -
          (if splitsInKummer a k p then Real.log (p : ℝ) else 0)| ≤
        (if p * p < x then Real.log (x : ℝ) else 0) +
          (if p ∣ k * a.natAbs then Real.log (p : ℝ) else 0) := by
    intro p hpS
    have hpx : p < x := Finset.mem_range.mp (Finset.mem_filter.mp hpS).1
    have hp : p.Prime := (Finset.mem_filter.mp hpS).2
    have hT0 := psiLocal_nonneg (KummerField a k) x p
    have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
    have hlogpx : Real.log (p : ℝ) ≤ Real.log (x : ℝ) :=
      Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hpx.le)
    have hB2 : 0 ≤ (if p ∣ k * a.natAbs then Real.log (p : ℝ) else 0) := by
      split_ifs <;> simp [hlogp]
    by_cases hsmall : p * p < x
    · rw [ite_eq_left hsmall]
      have hT := psiLocal_le (KummerField a k) hp (by omega : x ≠ 0)
      have hTn : psiLocal (KummerField a k) x p / (kummerDeg a k : ℝ) ≤ Real.log (x : ℝ) := by
        rw [div_le_iff₀ hn]
        have : (Module.finrank ℚ (KummerField a k) : ℝ) = kummerDeg a k := rfl
        rw [this] at hT
        linarith
      have hTn0 : 0 ≤ psiLocal (KummerField a k) x p / (kummerDeg a k : ℝ) :=
        div_nonneg hT0 hn.le
      have hs : 0 ≤ (if splitsInKummer a k p then Real.log (p : ℝ) else 0) ∧
          (if splitsInKummer a k p then Real.log (p : ℝ) else 0) ≤ Real.log (x : ℝ) := by
        split_ifs <;> constructor <;> linarith
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    · rw [ite_eq_right hsmall, zero_add,
        psiLocal_eq_of_le_sq (KummerField a k) hp hpx (not_lt.mp hsmall)]
      by_cases hdvd : p ∣ k * a.natAbs
      · rw [ite_eq_left hdvd]
        have hns : ¬ splitsInKummer a k p := by
          rintro ⟨-, hpa, hkp, -⟩
          rcases hp.dvd_mul.mp hdvd with h | h
          · have h1 := Nat.dvd_trans h hkp
            have := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) h1
            have := hp.pos
            omega
          · exact hpa (Int.natCast_dvd.mpr h)
        rw [ite_eq_right hns, sub_zero]
        have hc : (((IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)})
            (𝓞 (KummerField a k))).filter (fun P => Ideal.absNorm P = p)).card : ℝ) ≤
            kummerDeg a k := by
          exact_mod_cast (Finset.card_filter_le _ _).trans
            (card_primesOverFinset_le (KummerField a k) hp)
        rw [abs_of_nonneg (by positivity), div_le_iff₀ hn]
        nlinarith
      · rw [ite_eq_right hdvd]
        have hpk : ¬ p ∣ k := fun h => hdvd (Dvd.dvd.mul_right h _)
        have hpa : ¬ (p : ℤ) ∣ a :=
          fun h => hdvd (Dvd.dvd.mul_left (Int.natCast_dvd.mp h) _)
        rw [card_filter_absNorm_eq_prime ha0 hk hp hpk hpa]
        split_ifs
        · rw [mul_div_right_comm, div_self hn.ne', one_mul, sub_self, abs_zero]
        · simp
  have h1 : ∑ p ∈ (Finset.range x).filter Nat.Prime,
      (if p * p < x then Real.log (x : ℝ) else 0) ≤
        Real.sqrt (x : ℝ) * Real.log (x : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hsub : ((Finset.range x).filter Nat.Prime).filter (fun p => p * p < x) ⊆
        Finset.Icc 1 (Nat.sqrt x) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_range] at hp
      rw [Finset.mem_Icc]
      exact ⟨hp.1.2.one_lt.le, Nat.le_sqrt.mpr hp.2.le⟩
    have hcard := Finset.card_le_card hsub
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hcard
    refine mul_le_mul_of_nonneg_right ?_ hlogx
    calc _ ≤ (Nat.sqrt x : ℝ) := by exact_mod_cast hcard
      _ ≤ _ := Real.nat_sqrt_le_real_sqrt
  have hka : k * a.natAbs ≠ 0 := Nat.mul_ne_zero (by omega) (Int.natAbs_ne_zero.mpr ha0)
  have h2 : ∑ p ∈ (Finset.range x).filter Nat.Prime,
      (if p ∣ k * a.natAbs then Real.log (p : ℝ) else 0) ≤
        Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1)) := by
    rw [← Finset.sum_filter]
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have ha1 : (1 : ℝ) ≤ a.natAbs := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr ha0)
    calc _ ≤ ∑ p ∈ (k * a.natAbs).primeFactors, Real.log (p : ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro p hp
            simp only [Finset.mem_filter, Finset.mem_range] at hp
            exact Nat.mem_primeFactors.mpr ⟨hp.1.2, hp.2, hka⟩
          · intro p _ _
            exact Real.log_natCast_nonneg p
      _ ≤ Real.log ((k : ℝ) * (a.natAbs : ℝ)) := by
          have := sum_log_primeFactors_le _ hka
          push_cast at this
          exact this
      _ ≤ _ := Real.log_le_log (by positivity) (by nlinarith)
  calc _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := Finset.sum_le_sum hbound
    _ = _ := Finset.sum_add_distrib
    _ ≤ _ := add_le_add h1 h2

/-! ### Part 3: Explicit formula ⇒ Hooley's splitting bound -/

/-- GRH-type explicit formula for `ψ_K` with a *given* constant `C₀`. -/
def DedekindExplicitFormulaWith (C₀ : ℝ) (K : Type*) [Field K] [NumberField K] : Prop :=
  ∀ x : ℕ, 2 ≤ x → |psiDedekind K x - (x : ℝ)| ≤
    C₀ * Real.sqrt (x : ℝ) * ((Module.finrank ℚ K : ℝ) * (Real.log (x : ℝ)) ^ 2 +
      Real.log (x : ℝ) * Real.log |(NumberField.discr K : ℝ)|)

/-- GRH-type explicit formula for `ψ_K`, with some constant `C₀ ≥ 0`. -/
def DedekindExplicitFormula (K : Type*) [Field K] [NumberField K] : Prop :=
  ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ x : ℕ, 2 ≤ x → |psiDedekind K x - (x : ℝ)| ≤
    C₀ * Real.sqrt (x : ℝ) * ((Module.finrank ℚ K : ℝ) * (Real.log (x : ℝ)) ^ 2 +
      Real.log (x : ℝ) * Real.log |(NumberField.discr K : ℝ)|)

theorem dedekindExplicitFormula_iff (K : Type*) [Field K] [NumberField K] :
    DedekindExplicitFormula K ↔ ∃ C₀ : ℝ, 0 ≤ C₀ ∧ DedekindExplicitFormulaWith C₀ K :=
  Iff.rfl

open Classical in
/-- Explicit formula for `K_k` ⇒ `θ_k(x) = x / [K_k : ℚ] + O(√x log² x + √x log x · L)`. -/
theorem abs_sum_log_split_sub_le {a : ℤ} (ha0 : a ≠ 0) {k : ℕ} (hk : 1 ≤ k) {C₀ : ℝ}
    (hC₀ : 0 ≤ C₀) (hEF : DedekindExplicitFormulaWith C₀ (KummerField a k)) {x : ℕ}
    (hx : 2 ≤ x) :
    |∑ p ∈ (Finset.range x).filter (fun p => splitsInKummer a k p), Real.log (p : ℝ) -
        (x : ℝ) / (kummerDeg a k : ℝ)| ≤
      Real.sqrt (x : ℝ) * Real.log (x : ℝ) + Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1)) +
        C₀ * Real.sqrt (x : ℝ) * (Real.log (x : ℝ) ^ 2 +
          2 * Real.log (x : ℝ) * Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1))) := by
  have hn : (0 : ℝ) < kummerDeg a k := by exact_mod_cast kummerDeg_pos a k
  have h2 := abs_psiDedekind_div_sub_sum_log_le ha0 hk x
  have h3 := hEF x hx
  have hd := log_abs_discr_kummerField_le ha0 hk
  have hlogx : 0 ≤ Real.log (x : ℝ) := Real.log_natCast_nonneg x
  have hsq : 0 ≤ Real.sqrt (x : ℝ) := Real.sqrt_nonneg _
  have h4 : |psiDedekind (KummerField a k) x / (kummerDeg a k : ℝ) -
      (x : ℝ) / (kummerDeg a k : ℝ)| ≤
      C₀ * Real.sqrt (x : ℝ) * (Real.log (x : ℝ) ^ 2 +
        2 * Real.log (x : ℝ) * Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1))) := by
    rw [← sub_div, abs_div, abs_of_pos hn, div_le_iff₀ hn]
    calc _ ≤ C₀ * Real.sqrt (x : ℝ) * ((kummerDeg a k : ℝ) * (Real.log (x : ℝ)) ^ 2 +
          Real.log (x : ℝ) * Real.log |(NumberField.discr (KummerField a k) : ℝ)|) := h3
      _ ≤ C₀ * Real.sqrt (x : ℝ) * ((kummerDeg a k : ℝ) * (Real.log (x : ℝ)) ^ 2 +
          Real.log (x : ℝ) * (2 * (kummerDeg a k : ℝ) *
            Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1)))) :=
        mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left hd hlogx) _)
          (mul_nonneg hC₀ hsq)
      _ = _ := by ring
  calc _ = |(psiDedekind (KummerField a k) x / (kummerDeg a k : ℝ) -
        (x : ℝ) / (kummerDeg a k : ℝ)) -
        (psiDedekind (KummerField a k) x / (kummerDeg a k : ℝ) -
          ∑ p ∈ (Finset.range x).filter (fun p => splitsInKummer a k p),
            Real.log (p : ℝ))| := by congr 1; ring
    _ ≤ _ := abs_sub _ _
    _ ≤ _ := by linarith

/-- Abel summation against the decreasing weight `1 / log m`. -/
theorem abs_sum_Ico_div_log_le (f : ℕ → ℝ) {y x : ℕ} (hy : 2 ≤ y) (hyx : y < x) {B : ℝ}
    (hB : ∀ t, y ≤ t → t ≤ x → |∑ m ∈ Finset.range t, f m| ≤ B) :
    |∑ m ∈ Finset.Ico y x, f m / Real.log (m : ℝ)| ≤ 2 * B / Real.log (y : ℝ) := by
  set g : ℕ → ℝ := fun m => (Real.log (m : ℝ))⁻¹ with hg
  have hlogpos : ∀ m : ℕ, 2 ≤ m → 0 < Real.log (m : ℝ) := fun m hm =>
    Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hgpos : ∀ m : ℕ, 2 ≤ m → 0 < g m := fun m hm => inv_pos.mpr (hlogpos m hm)
  have hganti : ∀ m : ℕ, 2 ≤ m → g (m + 1) ≤ g m := fun m hm =>
    inv_anti₀ (hlogpos m hm) (Real.log_le_log (by exact_mod_cast (by omega : 0 < m))
      (by exact_mod_cast (by omega : m ≤ m + 1)))
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB y le_rfl hyx.le)
  have htel : ∀ n, y ≤ n → ∑ i ∈ Finset.Ico y n, (g i - g (i + 1)) = g y - g n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih => rw [Finset.sum_Ico_succ_top hn, ih]; ring
  have hsum : ∑ m ∈ Finset.Ico y x, f m / Real.log (m : ℝ) =
      ∑ m ∈ Finset.Ico y x, g m • f m := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [smul_eq_mul, hg, div_eq_inv_mul]
  rw [hsum, Finset.sum_Ico_by_parts g f hyx]
  have hx1 : y ≤ x - 1 := by omega
  have hF : ∀ t, y ≤ t → t ≤ x → |∑ m ∈ Finset.range t, f m| ≤ B := hB
  have hmid : |∑ i ∈ Finset.Ico y (x - 1), (g (i + 1) - g i) • ∑ m ∈ Finset.range (i + 1), f m|
      ≤ (g y - g (x - 1)) * B := by
    calc _ ≤ ∑ i ∈ Finset.Ico y (x - 1),
          |(g (i + 1) - g i) • ∑ m ∈ Finset.range (i + 1), f m| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.Ico y (x - 1), (g i - g (i + 1)) * B := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [Finset.mem_Ico] at hi
          rw [smul_eq_mul, abs_mul, abs_of_nonpos (by linarith [hganti i (by omega)]), neg_sub]
          exact mul_le_mul_of_nonneg_left (hF (i + 1) (by omega) (by omega))
            (by linarith [hganti i (by omega)])
      _ = _ := by rw [← Finset.sum_mul, htel (x - 1) hx1]
  have hgx := hgpos (x - 1) (by omega)
  have hgy := hgpos y hy
  have hgyx : g (x - 1) ≤ g y := by
    have := htel (x - 1) hx1
    have hnn : 0 ≤ ∑ i ∈ Finset.Ico y (x - 1), (g i - g (i + 1)) :=
      Finset.sum_nonneg fun i hi => by
        rw [Finset.mem_Ico] at hi; linarith [hganti i (by omega)]
    linarith
  have hA1 : |g (x - 1) • ∑ m ∈ Finset.range x, f m| ≤ g (x - 1) * B := by
    rw [smul_eq_mul, abs_mul, abs_of_pos hgx]
    exact mul_le_mul_of_nonneg_left (hF x hyx.le le_rfl) hgx.le
  have hA2 : |g y • ∑ m ∈ Finset.range y, f m| ≤ g y * B := by
    rw [smul_eq_mul, abs_mul, abs_of_pos hgy]
    exact mul_le_mul_of_nonneg_left (hF y le_rfl hyx.le) hgy.le
  have hfin : 2 * B / Real.log (y : ℝ) = 2 * (g y * B) := by
    rw [hg]; field_simp
  rw [hfin]
  calc _ ≤ |g (x - 1) • ∑ m ∈ Finset.range x, f m - g y • ∑ m ∈ Finset.range y, f m| +
        |∑ i ∈ Finset.Ico y (x - 1), (g (i + 1) - g i) • ∑ m ∈ Finset.range (i + 1), f m| :=
        abs_sub _ _
    _ ≤ (|g (x - 1) • ∑ m ∈ Finset.range x, f m| + |g y • ∑ m ∈ Finset.range y, f m|) +
        |∑ i ∈ Finset.Ico y (x - 1), (g (i + 1) - g i) • ∑ m ∈ Finset.range (i + 1), f m| :=
        add_le_add_left (abs_sub _ _) _
    _ ≤ _ := by nlinarith

theorem abs_splitCount_one_sub_primeCountLt_le {a : ℤ} (ha0 : a ≠ 0) (x : ℕ) :
    |(splitCount a 1 x : ℝ) - (primeCountLt x : ℝ)| ≤ 2 * Real.log ((a.natAbs : ℝ) + 1) := by
  classical
  have hsub : (Finset.range x).filter (fun p => splitsInKummer a 1 p) ⊆
      (Finset.range x).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, hp.2.1⟩
  have hdiff : (Finset.range x).filter Nat.Prime \
      (Finset.range x).filter (fun p => splitsInKummer a 1 p) ⊆ a.natAbs.primeFactors := by
    intro p hp
    simp only [Finset.mem_sdiff, Finset.mem_filter, splitsInKummer_one] at hp
    rw [Nat.mem_primeFactors]
    refine ⟨hp.1.2, ?_, Int.natAbs_ne_zero.mpr ha0⟩
    have : (p : ℤ) ∣ a := by
      by_contra h
      exact hp.2 ⟨hp.1.1, hp.1.2, h⟩
    exact Int.natCast_dvd.mp this
  have hcard := Finset.card_sdiff_add_card_eq_card hsub
  have hle := Finset.card_le_card hdiff
  have hN : (splitCount a 1 x : ℝ) =
      ((Finset.range x).filter (fun p => splitsInKummer a 1 p)).card := by
    unfold splitCount; congr 2
  have hpi : (primeCountLt x : ℝ) = ((Finset.range x).filter Nat.Prime).card := rfl
  have ha1 : (1 : ℝ) ≤ a.natAbs := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr ha0)
  have hpf : (a.natAbs.primeFactors.card : ℝ) ≤ 2 * Real.log ((a.natAbs : ℝ) + 1) := by
    have h1 : (a.natAbs.primeFactors.card : ℝ) * Real.log 2 ≤
        ∑ p ∈ a.natAbs.primeFactors, Real.log (p : ℝ) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun p hp => Real.log_le_log (by norm_num)
        (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le)
    have h2 := sum_log_primeFactors_le a.natAbs (Int.natAbs_ne_zero.mpr ha0)
    have h3 : Real.log (a.natAbs : ℝ) ≤ Real.log ((a.natAbs : ℝ) + 1) :=
      Real.log_le_log (by linarith) (by linarith)
    have h4 := Real.log_two_gt_d9
    have h5 : (0 : ℝ) ≤ a.natAbs.primeFactors.card := Nat.cast_nonneg _
    nlinarith
  rw [hN, hpi, abs_sub_comm, abs_of_nonneg (by
    rw [sub_nonneg]; exact_mod_cast Finset.card_le_card hsub)]
  have : (((Finset.range x).filter Nat.Prime).card : ℝ) -
      ((Finset.range x).filter (fun p => splitsInKummer a 1 p)).card =
      ((Finset.range x).filter Nat.Prime \
        (Finset.range x).filter (fun p => splitsInKummer a 1 p)).card := by
    rw [← hcard]; push_cast; ring
  rw [this]
  calc _ ≤ (a.natAbs.primeFactors.card : ℝ) := by exact_mod_cast hle
    _ ≤ _ := hpf

/-- **ARTIN-B2 (explicit formula ⇒ H4)**: a GRH-type explicit formula for `ψ_{K_k}` holding
with one constant `C₀` for every squarefree `k` implies `HooleySplittingBound a`. -/
theorem hooleySplittingBound_of_dedekindExplicitFormula {a : ℤ} (ha0 : a ≠ 0)
    (hEF : ∃ C₀ : ℝ, 0 ≤ C₀ ∧
      ∀ k : ℕ, Squarefree k → DedekindExplicitFormulaWith C₀ (KummerField a k)) :
    HooleySplittingBound a := by
  classical
  obtain ⟨C₀, hC₀, hEF⟩ := hEF
  set A := Real.log ((a.natAbs : ℝ) + 1) with hAdef
  have ha1 : (1 : ℝ) ≤ a.natAbs := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr ha0)
  have hA : 0 ≤ A := Real.log_nonneg (by linarith)
  refine ⟨64 * (1 + C₀) * (1 + A), by positivity, fun k hk x hx => ?_⟩
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk.ne_zero
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hn : (0 : ℝ) < kummerDeg a k := by exact_mod_cast kummerDeg_pos a k
  have hn1 : (1 : ℝ) ≤ kummerDeg a k := by exact_mod_cast kummerDeg_pos a k
  set L := Real.log (2 * (k : ℝ) * ((a.natAbs : ℝ) + 1)) with hLdef
  have hL2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by nlinarith)
  have hlog2 := Real.log_two_gt_d9
  have hL0 : 0 ≤ L := by linarith
  have hAL : A ≤ L := Real.log_le_log (by linarith) (by nlinarith)
  have hxR : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have hsqx : 0 ≤ Real.sqrt (x : ℝ) := Real.sqrt_nonneg _
  have hlogkx0 : 0 ≤ Real.log ((k : ℝ) * (x : ℝ)) := Real.log_nonneg (by nlinarith)
  have hR0 : 0 ≤ Real.sqrt (x : ℝ) * Real.log ((k : ℝ) * (x : ℝ)) := mul_nonneg hsqx hlogkx0
  have hCge : 64 ≤ 64 * (1 + C₀) * (1 + A) := by nlinarith [mul_nonneg hC₀ hA]
  -- indicator of splitting
  set s : ℕ → ℕ → ℝ := fun j m => if splitsInKummer a j m then 1 else 0 with hs
  have hs01 : ∀ j m, 0 ≤ s j m ∧ s j m ≤ 1 := by
    intro j m; simp only [hs]; split_ifs <;> norm_num
  have hcount : ∀ j, (splitCount a j x : ℝ) = ∑ m ∈ Finset.range x, s j m := by
    intro j
    simp only [splitCount, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero, hs]
  have hθ : ∀ j t, ∑ p ∈ (Finset.range t).filter (fun p => splitsInKummer a j p),
      Real.log (p : ℝ) = ∑ m ∈ Finset.range t, s j m * Real.log (m : ℝ) := by
    intro j t
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [hs]; split_ifs <;> simp
  have hπ : (primeCountLt x : ℝ) ≤ x := by
    unfold primeCountLt
    exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_range x).le
  have hNk : (splitCount a k x : ℝ) ≤ x := by
    unfold splitCount
    exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_range x).le
  have hNk0 : (0 : ℝ) ≤ splitCount a k x := Nat.cast_nonneg _
  have hπ0 : (0 : ℝ) ≤ primeCountLt x := Nat.cast_nonneg _
  by_cases hx16 : x < 16
  · -- small `x`: trivial bound
    have hxs : (x : ℝ) ≤ 16 := by exact_mod_cast hx16.le
    have hdiv : (primeCountLt x : ℝ) / (kummerDeg a k : ℝ) ≤ x := by
      rw [div_le_iff₀ hn]; nlinarith
    have hdiv0 : 0 ≤ (primeCountLt x : ℝ) / (kummerDeg a k : ℝ) := div_nonneg hπ0 hn.le
    have hlhs : |(splitCount a k x : ℝ) - (primeCountLt x : ℝ) / (kummerDeg a k : ℝ)| ≤ 16 :=
      abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    have : 64 * L ≤ 64 * (1 + C₀) * (1 + A) *
        (Real.sqrt (x : ℝ) * Real.log ((k : ℝ) * (x : ℝ)) + L) := by
      nlinarith
    linarith
  · rw [not_lt] at hx16
    set y := Nat.sqrt x with hy
    have hy4 : 4 ≤ y := Nat.le_sqrt.mpr (by omega)
    have hyx : y < x := Nat.sqrt_lt_self (by omega)
    have hyR : (y : ℝ) ≤ Real.sqrt (x : ℝ) := Real.nat_sqrt_le_real_sqrt
    have hxy4 : x ≤ y ^ 4 := by
      have h1 : x < (y + 1) * (y + 1) := Nat.lt_succ_sqrt x
      have h3 : 4 * y ≤ y * y := Nat.mul_le_mul_right y hy4
      have h4 : y + 1 ≤ y * y := by omega
      have h2 : (y + 1) * (y + 1) ≤ y ^ 4 := by
        calc (y + 1) * (y + 1) ≤ (y * y) * (y * y) := Nat.mul_le_mul h4 h4
          _ = y ^ 4 := by ring
      omega
    have hlogy : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < y))
    have hlogx1 : 1 ≤ Real.log (x : ℝ) := by
      have h4 : Real.log 4 ≤ Real.log (x : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 4 ≤ x))
      have h5 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      linarith
    have hlogxy : Real.log (x : ℝ) ≤ 4 * Real.log (y : ℝ) := by
      have := Real.log_le_log (by positivity) (show (x : ℝ) ≤ (y : ℝ) ^ 4 by exact_mod_cast hxy4)
      rwa [Real.log_pow, Nat.cast_ofNat] at this
    -- the error envelope
    set E : ℝ → ℝ := fun t => Real.sqrt t * Real.log t + L +
      C₀ * Real.sqrt t * (Real.log t ^ 2 + 2 * Real.log t * L) with hE
    have hEmono : ∀ t : ℕ, 2 ≤ t → t ≤ x → E t ≤ E x := by
      intro t ht htx
      have htR : (2 : ℝ) ≤ t := by exact_mod_cast ht
      have h1 : Real.sqrt (t : ℝ) ≤ Real.sqrt (x : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast htx)
      have h2 : Real.log (t : ℝ) ≤ Real.log (x : ℝ) :=
        Real.log_le_log (by linarith) (by exact_mod_cast htx)
      have h3 : 0 ≤ Real.log (t : ℝ) := Real.log_natCast_nonneg t
      have h4 : 0 ≤ Real.sqrt (t : ℝ) := Real.sqrt_nonneg _
      have h5 : Real.log (t : ℝ) ^ 2 + 2 * Real.log (t : ℝ) * L ≤
          Real.log (x : ℝ) ^ 2 + 2 * Real.log (x : ℝ) * L := by nlinarith
      have h6 : 0 ≤ Real.log (t : ℝ) ^ 2 + 2 * Real.log (t : ℝ) * L := by positivity
      simp only [hE]
      have h7 := mul_le_mul h1 h2 h3 hsqx
      have h8 := mul_le_mul (mul_le_mul_of_nonneg_left h1 hC₀) h5 h6
        (mul_nonneg hC₀ hsqx)
      linarith
    -- θ_k and θ_1 approximations
    have hθk : ∀ t : ℕ, 2 ≤ t →
        |∑ m ∈ Finset.range t, s k m * Real.log (m : ℝ) - (t : ℝ) / kummerDeg a k| ≤ E t := by
      intro t ht
      rw [← hθ]
      exact abs_sum_log_split_sub_le ha0 hk1 hC₀ (hEF k hk) ht
    have hθ1 : ∀ t : ℕ, 2 ≤ t →
        |∑ m ∈ Finset.range t, s 1 m * Real.log (m : ℝ) - (t : ℝ)| ≤ E t := by
      intro t ht
      rw [← hθ]
      have h := abs_sum_log_split_sub_le ha0 le_rfl hC₀ (hEF 1 squarefree_one) ht
      simp only [kummerDeg_one, Nat.cast_one, div_one, mul_one] at h
      have hL1 : Real.log (2 * ((a.natAbs : ℝ) + 1)) ≤ L :=
        Real.log_le_log (by positivity) (by nlinarith)
      have ht3 : 0 ≤ Real.log (t : ℝ) := Real.log_natCast_nonneg t
      have ht4 : 0 ≤ Real.sqrt (t : ℝ) := Real.sqrt_nonneg _
      have h9 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL1
        (by positivity : (0 : ℝ) ≤ 2 * Real.log (t : ℝ))) (mul_nonneg hC₀ ht4)
      simp only [hE]
      linarith
    -- the weighted difference `f m = h m * log m`
    set h : ℕ → ℝ := fun m => s k m - s 1 m / kummerDeg a k with hh
    have hF : ∀ t, y ≤ t → t ≤ x →
        |∑ m ∈ Finset.range t, h m * Real.log (m : ℝ)| ≤ 2 * E x := by
      intro t hyt htx
      have ht : 2 ≤ t := by omega
      have heq : ∑ m ∈ Finset.range t, h m * Real.log (m : ℝ) =
          (∑ m ∈ Finset.range t, s k m * Real.log (m : ℝ) - (t : ℝ) / kummerDeg a k) -
          (∑ m ∈ Finset.range t, s 1 m * Real.log (m : ℝ) - (t : ℝ)) / kummerDeg a k := by
        simp only [hh, sub_mul, Finset.sum_sub_distrib, div_mul_eq_mul_div, ← Finset.sum_div]
        ring
      rw [heq]
      have h1 := hθk t ht
      have h2 := hθ1 t ht
      have h3 := hEmono t ht htx
      have h4 : |(∑ m ∈ Finset.range t, s 1 m * Real.log (m : ℝ) - (t : ℝ)) /
          kummerDeg a k| ≤ E t := by
        rw [abs_div, abs_of_pos hn, div_le_iff₀ hn]
        have hE0 : 0 ≤ E t := (abs_nonneg _).trans h2
        nlinarith
      have h5 := abs_sub (∑ m ∈ Finset.range t, s k m * Real.log (m : ℝ) -
        (t : ℝ) / kummerDeg a k)
        ((∑ m ∈ Finset.range t, s 1 m * Real.log (m : ℝ) - (t : ℝ)) / kummerDeg a k)
      linarith
    have hE0 : 0 ≤ E x := by
      have := hF x hyx.le le_rfl
      linarith [abs_nonneg (∑ m ∈ Finset.range x, h m * Real.log (m : ℝ))]
    have htail := abs_sum_Ico_div_log_le (fun m => h m * Real.log (m : ℝ)) (by omega) hyx hF
    have htail' : ∑ m ∈ Finset.Ico y x, h m * Real.log (m : ℝ) / Real.log (m : ℝ) =
        ∑ m ∈ Finset.Ico y x, h m := by
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finset.mem_Ico] at hm
      have : Real.log (m : ℝ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast (by omega : 1 < m))).ne'
      field_simp
    rw [htail'] at htail
    have hhead : |∑ m ∈ Finset.range y, h m| ≤ Real.sqrt (x : ℝ) := by
      calc _ ≤ ∑ m ∈ Finset.range y, |h m| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ Finset.range y, (1 : ℝ) := by
            refine Finset.sum_le_sum fun m _ => ?_
            obtain ⟨h1, h2⟩ := hs01 k m
            obtain ⟨h3, h4⟩ := hs01 1 m
            have h5 : 0 ≤ s 1 m / kummerDeg a k := div_nonneg h3 hn.le
            have h6 : s 1 m / kummerDeg a k ≤ 1 := by rw [div_le_one hn]; linarith
            exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
        _ = y := by simp
        _ ≤ _ := hyR
    have hdecomp : (splitCount a k x : ℝ) - (primeCountLt x : ℝ) / kummerDeg a k =
        ∑ m ∈ Finset.range y, h m + ∑ m ∈ Finset.Ico y x, h m +
          ((splitCount a 1 x : ℝ) - primeCountLt x) / kummerDeg a k := by
      rw [Finset.sum_range_add_sum_Ico _ hyx.le, hcount k, hcount 1]
      simp only [hh, Finset.sum_sub_distrib, ← Finset.sum_div]
      ring
    have hone := abs_splitCount_one_sub_primeCountLt_le ha0 x
    have hone' : |((splitCount a 1 x : ℝ) - primeCountLt x) / kummerDeg a k| ≤ 2 * A := by
      rw [abs_div, abs_of_pos hn, div_le_iff₀ hn]
      have := mul_le_mul_of_nonneg_left hn1 (by linarith : (0 : ℝ) ≤ 2 * A)
      linarith
    -- convert the tail bound
    have htail2 : 2 * (2 * E x) / Real.log (y : ℝ) ≤ 16 * E x / Real.log (x : ℝ) := by
      rw [div_le_div_iff₀ hlogy (by linarith)]
      have := mul_le_mul_of_nonneg_left hlogxy (by linarith : (0 : ℝ) ≤ 4 * E x)
      linarith
    have hEx : 16 * E x / Real.log (x : ℝ) ≤ 16 * (Real.sqrt (x : ℝ) + L +
        C₀ * Real.sqrt (x : ℝ) * (Real.log (x : ℝ) + 2 * L)) := by
      rw [div_le_iff₀ (by linarith)]
      have hEeq : E x = Real.sqrt (x : ℝ) * Real.log (x : ℝ) + L + C₀ * Real.sqrt (x : ℝ) *
          (Real.log (x : ℝ) ^ 2 + 2 * Real.log (x : ℝ) * L) := rfl
      have := mul_le_mul_of_nonneg_left hlogx1 hL0
      have key : 16 * (Real.sqrt (x : ℝ) + L + C₀ * Real.sqrt (x : ℝ) *
          (Real.log (x : ℝ) + 2 * L)) * Real.log (x : ℝ) - 16 * E x =
          16 * (L * Real.log (x : ℝ) - L * 1) := by rw [hEeq]; ring
      linarith
    -- final arithmetic
    have hlogkx : Real.log ((k : ℝ) * (x : ℝ)) = Real.log k + Real.log x :=
      Real.log_mul (by positivity) (by positivity)
    have hLsplit : L = Real.log 2 + Real.log k + A := by
      rw [hLdef, Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by norm_num) (by positivity)]
    have hlogk : 0 ≤ Real.log (k : ℝ) := Real.log_natCast_nonneg k
    have hlog2x : Real.log 2 ≤ Real.log (x : ℝ) := Real.log_le_log (by norm_num) hxR
    have hlam1 : 1 ≤ Real.log ((k : ℝ) * (x : ℝ)) := by rw [hlogkx]; linarith
    have hR1 : Real.sqrt (x : ℝ) ≤ Real.sqrt (x : ℝ) * Real.log ((k : ℝ) * (x : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hlam1 hsqx
      linarith
    have hR2 : Real.sqrt (x : ℝ) * Real.log (x : ℝ) ≤
        Real.sqrt (x : ℝ) * Real.log ((k : ℝ) * (x : ℝ)) :=
      mul_le_mul_of_nonneg_left (by rw [hlogkx]; linarith) hsqx
    have hR3 : Real.sqrt (x : ℝ) * L ≤ Real.sqrt (x : ℝ) * Real.log ((k : ℝ) * (x : ℝ)) +
        A * (Real.sqrt (x : ℝ) * Real.log ((k : ℝ) * (x : ℝ))) := by
      have hA' : A * Real.sqrt (x : ℝ) ≤ A * (Real.sqrt (x : ℝ) *
          Real.log ((k : ℝ) * (x : ℝ))) := mul_le_mul_of_nonneg_left hR1 hA
      have hk' : Real.sqrt (x : ℝ) * (Real.log 2 + Real.log k) ≤
          Real.sqrt (x : ℝ) * Real.log ((k : ℝ) * (x : ℝ)) :=
        mul_le_mul_of_nonneg_left (by rw [hlogkx]; linarith) hsqx
      rw [hLsplit]
      linarith
    have h5 := mul_le_mul_of_nonneg_left hR2 hC₀
    have h6 := mul_le_mul_of_nonneg_left hR3 hC₀
    set R := Real.sqrt (x : ℝ) * Real.log ((k : ℝ) * (x : ℝ)) with hRdef
    have hp1 : 0 ≤ C₀ * R := mul_nonneg hC₀ hR0
    have hp2 : 0 ≤ A * R := mul_nonneg hA hR0
    have hp3 : 0 ≤ C₀ * A * R := mul_nonneg (mul_nonneg hC₀ hA) hR0
    have hp4 : 0 ≤ C₀ * L := mul_nonneg hC₀ hL0
    have hp5 : 0 ≤ A * L := mul_nonneg hA hL0
    have hp6 : 0 ≤ C₀ * A * L := mul_nonneg (mul_nonneg hC₀ hA) hL0
    rw [hdecomp]
    calc _ ≤ |∑ m ∈ Finset.range y, h m + ∑ m ∈ Finset.Ico y x, h m| +
          |((splitCount a 1 x : ℝ) - primeCountLt x) / kummerDeg a k| := abs_add_le _ _
      _ ≤ (|∑ m ∈ Finset.range y, h m| + |∑ m ∈ Finset.Ico y x, h m|) +
          |((splitCount a 1 x : ℝ) - primeCountLt x) / kummerDeg a k| :=
          add_le_add_left (abs_add_le _ _) _
      _ ≤ _ := by linarith

end ArtinLayerA
