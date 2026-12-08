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
public import Mathlib.NumberTheory.LucasPrimality
public import Mathlib.Tactic.NormNum.Prime

/-!
# Mills' constant under the Riemann hypothesis (`MILLS-CC05-RH`)

Proof of `Mills.lower_bound_of_RH` from `formal-conjectures`
(`FormalConjectures/Wikipedia/Mills.lean`): assuming Mathlib's `RiemannHypothesis`, every least
Mills number lies in `(1.3063778838, 1.3063778839)` (Caldwell–Cheng, 2005).

The argument:

1. **RH for `ℚ`.** Every ideal of `𝓞 ℚ` of norm `n ≠ 0` is `(n)`, so `ζ_ℚ = ζ` on `Re s > 1`.
   By the identity theorem every `ERH.IsDedekindZeta ℚ Z` agrees with `riemannZeta` off `s = 1`,
   so `RiemannHypothesis` gives `ERH.ExtendedRiemannHypothesis ℚ`.
2. **Primes between cubes.** `ArtinLayerB.psiDedekind_sub_id_le_of_completed` with `[ℚ : ℚ] = 1`
   and `discr ℚ = 1` gives `|ψ_ℚ(x) - x| ≤ 570000 √x (log x)^4`. Prime powers `p^j` with `j ≥ 2`
   contribute at most `√B · log₂ B · log B` on `[A, B)`, so for every `n ≥ 10^64` there is a
   prime `p` with `n^3 < p` and `p + 2 ≤ (n + 1)^3`.
3. **Certificates.** `2521008887` is prime by Lucas (`p - 1 = 2 · 11 · 23 · 4982231`), and
   `P₅ = 56922417727117 · 2^48 + 1` and `P₆ = 2881841162027987946243756267455899610257 · 2^150 + 1`
   are prime by Proth's theorem with base `3`. The kernel checks the modular powers.
4. **Mills' construction.** The primes `2, 11, 1361, 2521008887, P₅, P₆, …` (continued by step 2)
   satisfy `pₙ³ < pₙ₊₁` and `pₙ₊₁ + 2 ≤ (pₙ + 1)³`, so `A₀ = ⨆ₙ pₙ^(1/3^(n+1))` is a Mills number
   with `A₀^81 < 2521008888 < 1.3063778839^81`.
5. **Lower bound.** For a Mills number `A > 1`, `⌊A^(3^(n+1))⌋₊^3 < ⌊A^(3^(n+2))⌋₊`. Since
   `9, 10`, `1332, …, 1360` and `1361³ + 1, …, 1361³ + 5` are composite, `A^81 ≥ 2521008887`,
   and `1.3063778838^81 < 2521008887`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mills

/--
Given any real $A$, `IsMills A` encodes the statement that $\lfloor A^{3^n}\rfloor,n > 0$ is prime.
-/
abbrev IsMills (A : ℝ) : Prop := ∀ (n : ℕ+), Prime ⌊A ^ (3 ^ (n : ℕ))⌋₊

/--
For a real $A$, `IsMinMills A` is the smallest value satisfying `IsMills A`.
-/
abbrev IsMinMills (A : ℝ) : Prop := IsLeast {x | x > 1 ∧ IsMills x} A

namespace CC05

open ArtinLayerB NumberField

/-! ### 1. `RiemannHypothesis` implies `ERH.ExtendedRiemannHypothesis ℚ` -/

theorem absNorm_span_natCast_rat (n : ℕ) : Ideal.absNorm (Ideal.span {(n : 𝓞 ℚ)}) = n := by
  rw [Ideal.absNorm_span_singleton, ← map_natCast (algebraMap ℤ (𝓞 ℚ)) n,
    Algebra.norm_algebraMap, RingOfIntegers.rank, Module.finrank_self, pow_one,
    Int.natAbs_natCast]

theorem eq_span_of_absNorm_rat {I : Ideal (𝓞 ℚ)} {n : ℕ} (hn : n ≠ 0)
    (hI : Ideal.absNorm I = n) : I = Ideal.span {(n : 𝓞 ℚ)} := by
  have hle : Ideal.span {(n : 𝓞 ℚ)} ≤ I := by
    rw [Ideal.span_le, Set.singleton_subset_iff, ← hI]
    exact Ideal.absNorm_mem I
  obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr hle
  have hnorm := congrArg Ideal.absNorm hJ
  rw [map_mul, absNorm_span_natCast_rat, hI] at hnorm
  have hJ1 : Ideal.absNorm J = 1 :=
    Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hn) (hnorm.symm.trans (mul_one n).symm)
  rw [Ideal.absNorm_eq_one_iff.mp hJ1, Ideal.mul_top] at hJ
  exact hJ.symm

/-- Every nonzero norm is attained by exactly one ideal of `𝓞 ℚ`. -/
theorem card_absNorm_eq_rat {n : ℕ} (hn : n ≠ 0) :
    Nat.card {I : Ideal (𝓞 ℚ) // Ideal.absNorm I = n} = 1 :=
  Nat.card_eq_one_iff_exists.mpr ⟨⟨_, absNorm_span_natCast_rat n⟩,
    fun I => Subtype.ext (eq_span_of_absNorm_rat hn I.2)⟩

/-- `ζ_ℚ = ζ` on the half-plane of absolute convergence. -/
theorem dedekindZeta_rat {s : ℂ} (hs : 1 < s.re) : dedekindZeta ℚ s = riemannZeta s := by
  rw [← LSeries_one_eq_riemannZeta hs, dedekindZeta]
  refine LSeries_congr (fun {n} hn => ?_) s
  simp [card_absNorm_eq_rat hn]

theorem eqOn_riemannZeta_of_isDedekindZeta_rat {Z : ℂ → ℂ} (hZ : ERH.IsDedekindZeta ℚ Z) :
    Set.EqOn Z riemannZeta {1}ᶜ := by
  have hU : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
  have hζ : DifferentiableOn ℂ riemannZeta {1}ᶜ := fun s hs =>
    (differentiableAt_riemannZeta hs).differentiableWithinAt
  have hconn : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) 1).isPreconnected
  refine (hZ.1.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq (hζ.analyticOnNhd hU)
    hconn (z₀ := 2) (by norm_num) ?_
  have hopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  filter_upwards [hopen.mem_nhds (show (2 : ℂ) ∈ {s : ℂ | 1 < s.re} by norm_num)] with s hs
  rw [hZ.2 s hs, dedekindZeta_rat hs]

/-- **RH implies ERH for `ℚ`.** -/
theorem erh_rat (hRH : RiemannHypothesis) : ERH.ExtendedRiemannHypothesis ℚ := by
  intro Z hZ s _ hs1 hZs
  have hs : s ≠ 1 := by
    rintro rfl
    norm_num at hs1
  have hζ : riemannZeta s = 0 := (eqOn_riemannZeta_of_isDedekindZeta_rat hZ hs).symm.trans hZs
  refine hRH s hζ ?_ hs
  rintro ⟨n, rfl⟩
  have : (-2 * ((n : ℂ) + 1)).re < 0 := by
    simp
    positivity
  linarith

/-! ### 2. Primes between consecutive cubes -/

/-- Explicit RH error term for the Chebyshev function of `ℚ`. -/
theorem abs_psiDedekind_rat_sub_le (hRH : RiemannHypothesis) {x : ℝ} (hx : 2 ≤ x) :
    |psiDedekind ℚ x - x| ≤ 570000 * Real.sqrt x * Real.log x ^ 4 := by
  obtain ⟨Z, ξ, hcomp⟩ := exists_hasCompletedDedekindZeta ℚ
  have h := psiDedekind_sub_id_le_of_completed ℚ hcomp (erh_rat hRH) hx
  simpa [Module.finrank_self, NumberField.discr_rat] using h

theorem exists_pow_eq_of_vonMangoldt_rat_ne_zero {m : ℕ}
    (hm : dedekindVonMangoldt ℚ m ≠ 0) (hmp : ¬m.Prime) :
    ∃ p j : ℕ, p.Prime ∧ 2 ≤ j ∧ p ^ j = m := by
  have hex : ∃ v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ),
      ∃ r : ℕ, 1 ≤ r ∧ Ideal.absNorm v.asIdeal ^ r = m := by
    by_contra hno
    apply hm
    have hzero : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ),
        ¬∃ r : ℕ, 1 ≤ r ∧ Ideal.absNorm v.asIdeal ^ r = m := fun v h => hno ⟨v, h⟩
    unfold dedekindVonMangoldt
    simp [hzero]
  obtain ⟨v, r, hr1, hr⟩ := hex
  have : v.asIdeal.IsPrime := v.isPrime
  have : v.asIdeal.LiesOver (Ideal.span {((primeUnder ℚ v : ℕ) : ℤ)}) :=
    ⟨(under_eq_span_primeUnder ℚ v).symm⟩
  have hf1 : 1 ≤ v.asIdeal.inertiaDeg ℤ := v.asIdeal.inertiaDeg_pos ℤ
  have hnorm : Ideal.absNorm v.asIdeal = (primeUnder ℚ v : ℕ) ^ v.asIdeal.inertiaDeg ℤ := by
    simpa using (Ideal.natAbs_pow_inertiaDeg ((primeUnder ℚ v : ℕ) : ℤ) v.asIdeal).symm
  refine ⟨primeUnder ℚ v, v.asIdeal.inertiaDeg ℤ * r, (primeUnder ℚ v).prop, ?_, ?_⟩
  · by_contra hlt
    have h1 : v.asIdeal.inertiaDeg ℤ * r = 1 := by nlinarith
    apply hmp
    rw [← hr, hnorm, ← pow_mul, h1, pow_one]
    exact (primeUnder ℚ v).prop
  · rw [pow_mul, ← hnorm, hr]

/-- Without primes in `[A, B)`, only prime powers `p^j` (`j ≥ 2`) feed `ψ_ℚ(B) - ψ_ℚ(A)`. -/
theorem sum_Ico_vonMangoldt_rat_le {A B : ℕ} (hB : 1 ≤ B)
    (hno : ∀ p : ℕ, A ≤ p → p < B → ¬p.Prime) :
    ∑ m ∈ Finset.Ico A B, dedekindVonMangoldt ℚ m ≤
      (Nat.sqrt B * Nat.log 2 B : ℕ) * Real.log B := by
  set S := (Finset.Ico A B).filter (fun m => dedekindVonMangoldt ℚ m ≠ 0) with hS_def
  have hsub : S ⊆ (Finset.Icc 2 (Nat.sqrt B) ×ˢ Finset.Icc 2 (Nat.log 2 B)).image
      (fun pr => pr.1 ^ pr.2) := by
    intro m hm
    obtain ⟨hmI, hm0⟩ := Finset.mem_filter.mp hm
    obtain ⟨hAm, hmB⟩ := Finset.mem_Ico.mp hmI
    obtain ⟨p, j, hp, hj, rfl⟩ :=
      exists_pow_eq_of_vonMangoldt_rat_ne_zero hm0 (hno _ hAm hmB)
    refine Finset.mem_image.mpr ⟨(p, j), Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨hp.two_le, ?_⟩, Finset.mem_Icc.mpr ⟨hj, ?_⟩⟩, rfl⟩
    · rw [Nat.le_sqrt]
      calc p * p = p ^ 2 := (sq p).symm
        _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj
        _ ≤ B := hmB.le
    · exact Nat.le_log_of_pow_le (by norm_num) ((Nat.pow_le_pow_left hp.two_le j).trans hmB.le)
  have hcard : S.card ≤ Nat.sqrt B * Nat.log 2 B := by
    refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
    rw [Finset.card_product]
    exact Nat.mul_le_mul (by simp) (by simp)
  have hlogB : 0 ≤ Real.log B := Real.log_nonneg (by exact_mod_cast hB)
  calc ∑ m ∈ Finset.Ico A B, dedekindVonMangoldt ℚ m
      = ∑ m ∈ S, dedekindVonMangoldt ℚ m := (Finset.sum_filter_ne_zero _).symm
    _ ≤ ∑ _m ∈ S, Real.log B := by
        refine Finset.sum_le_sum fun m hm => ?_
        obtain ⟨hmI, hm0⟩ := Finset.mem_filter.mp hm
        have hm1 : 1 ≤ m := by
          rcases Nat.eq_zero_or_pos m with rfl | h
          · exact absurd (dedekindVonMangoldt_zero ℚ) hm0
          · exact h
        have hle := dedekindVonMangoldt_le ℚ hm1
        rw [Module.finrank_self, Nat.cast_one, one_mul] at hle
        exact hle.trans (Real.log_le_log (by exact_mod_cast hm1)
          (by exact_mod_cast (Finset.mem_Ico.mp hmI).2.le))
    _ = S.card * Real.log B := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Nat.sqrt B * Nat.log 2 B : ℕ) * Real.log B :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hlogB

/-- **Primes between cubes under RH**: for `n ≥ 10^64` there is a prime `p` with
`n^3 < p` and `p + 2 ≤ (n + 1)^3`. -/
theorem exists_prime_cube_gap (hRH : RiemannHypothesis) {n : ℕ} (hn : 10 ^ 64 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ n ^ 3 < p ∧ p + 2 ≤ (n + 1) ^ 3 := by
  by_contra hcon
  have hcube : (n + 1) ^ 3 = n ^ 3 + 3 * n ^ 2 + 3 * n + 1 := by ring
  have hn1 : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hn3 : 1 ≤ n ^ 3 := Nat.one_le_pow 3 n hn1
  set A : ℕ := n ^ 3 + 1 with hA
  set B : ℕ := n ^ 3 + 3 * n ^ 2 + 3 * n with hB
  have hno : ∀ p : ℕ, A ≤ p → p < B → ¬p.Prime :=
    fun p h1 h2 hp => hcon ⟨p, hp, by omega, by omega⟩
  have hAB : A ≤ B := by omega
  have hA2 : (2 : ℝ) ≤ A := by exact_mod_cast (show 2 ≤ A by omega)
  have hB2 : (2 : ℝ) ≤ B := by exact_mod_cast (show 2 ≤ B by omega)
  have hAR : (A : ℝ) = (n : ℝ) ^ 3 + 1 := by rw [hA]; push_cast; ring
  have hBR : (B : ℝ) = (n : ℝ) ^ 3 + 3 * (n : ℝ) ^ 2 + 3 * n := by rw [hB]; push_cast; ring
  have hpsi : ∀ X : ℕ,
      psiDedekind ℚ (X : ℝ) = ∑ m ∈ Finset.range X, dedekindVonMangoldt ℚ m := by
    intro X
    unfold psiDedekind
    rw [Nat.ceil_natCast]
  have hdiff : psiDedekind ℚ (B : ℝ) - psiDedekind ℚ (A : ℝ) =
      ∑ m ∈ Finset.Ico A B, dedekindVonMangoldt ℚ m := by
    rw [hpsi, hpsi, Finset.sum_Ico_eq_sub _ hAB]
  have hjunk := sum_Ico_vonMangoldt_rat_le (A := A) (B := B) (by omega) hno
  obtain ⟨hψA1, hψA2⟩ := abs_le.mp (abs_psiDedekind_rat_sub_le hRH hA2)
  obtain ⟨hψB1, hψB2⟩ := abs_le.mp (abs_psiDedekind_rat_sub_le hRH hB2)
  -- Write `n + 1 = y ^ 16`, so that `log` is dominated by a power of `y`.
  set y : ℝ := ((n : ℝ) + 1) ^ ((16 : ℕ) : ℝ)⁻¹ with hy_def
  have hy0 : 0 ≤ y := Real.rpow_nonneg (by positivity) _
  have hy16 : y ^ 16 = (n : ℝ) + 1 := Real.rpow_inv_natCast_pow (by positivity) (by norm_num)
  have hnR : (10 : ℝ) ^ 64 ≤ n := by exact_mod_cast hn
  have hy4 : (10 : ℝ) ^ 4 ≤ y := by
    by_contra hlt
    push Not at hlt
    have h1 : y ^ 16 < ((10 : ℝ) ^ 4) ^ 16 := pow_lt_pow_left₀ hlt hy0 (by norm_num)
    rw [hy16] at h1
    norm_num at h1
    linarith
  have hy1 : 1 ≤ y := le_trans (by norm_num) hy4
  have hy_pos : 0 < y := by linarith
  have hBy : (B : ℝ) ≤ y ^ 48 := by
    rw [hBR, show y ^ 48 = (y ^ 16) ^ 3 by ring, hy16]
    nlinarith
  have hAy : (A : ℝ) ≤ y ^ 48 := (show (A : ℝ) ≤ B by exact_mod_cast hAB).trans hBy
  have hsqrt : ∀ x : ℝ, x ≤ y ^ 48 → Real.sqrt x ≤ y ^ 24 := fun x hx => by
    calc Real.sqrt x ≤ Real.sqrt (y ^ 48) := Real.sqrt_le_sqrt hx
      _ = y ^ 24 := by
        rw [show y ^ 48 = (y ^ 24) ^ 2 by ring]
        exact Real.sqrt_sq (by positivity)
  have hlog : ∀ x : ℝ, 0 < x → x ≤ y ^ 48 → Real.log x ≤ 48 * y := fun x hx0 hx => by
    calc Real.log x ≤ Real.log (y ^ 48) := Real.log_le_log hx0 hx
      _ = 48 * Real.log y := by rw [Real.log_pow]; norm_num
      _ ≤ 48 * y := by linarith [Real.log_le_sub_one_of_pos hy_pos]
  have hE : ∀ x : ℝ, 1 ≤ x → x ≤ y ^ 48 →
      570000 * Real.sqrt x * Real.log x ^ 4 ≤ 570000 * y ^ 24 * (48 * y) ^ 4 := by
    intro x hx1 hx
    have h1 := hsqrt x hx
    have h2 : Real.log x ^ 4 ≤ (48 * y) ^ 4 :=
      pow_le_pow_left₀ (Real.log_nonneg hx1) (hlog x (by linarith) hx) 4
    calc 570000 * Real.sqrt x * Real.log x ^ 4 ≤ 570000 * y ^ 24 * Real.log x ^ 4 := by gcongr
      _ ≤ 570000 * y ^ 24 * (48 * y) ^ 4 := by gcongr
  have hJ : ((Nat.sqrt B * Nat.log 2 B : ℕ) : ℝ) * Real.log B ≤ 4608 * y ^ 26 := by
    have hlB := hlog B (by linarith) hBy
    have hlB0 : 0 ≤ Real.log B := Real.log_nonneg (by linarith)
    have hs : (Nat.sqrt B : ℝ) ≤ y ^ 24 := by
      refine le_trans ?_ (hsqrt B hBy)
      rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
      exact_mod_cast Nat.sqrt_le B
    have hl2 : (Nat.log 2 B : ℝ) ≤ 96 * y := by
      have hpow : (2 : ℝ) ^ Nat.log 2 B ≤ (B : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have hl := Real.log_le_log (by positivity) hpow
      rw [Real.log_pow] at hl
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hk0 : (0 : ℝ) ≤ Nat.log 2 B := Nat.cast_nonneg _
      nlinarith
    push_cast
    calc (Nat.sqrt B : ℝ) * Nat.log 2 B * Real.log B ≤ y ^ 24 * (96 * y) * (48 * y) :=
          mul_le_mul (mul_le_mul hs hl2 (Nat.cast_nonneg _) (by positivity)) hlB hlB0
            (mul_nonneg (by positivity) (by linarith))
      _ = 4608 * y ^ 26 := by ring
  have hmain : (B : ℝ) - A ≤ 4608 * y ^ 26 + 2 * (570000 * y ^ 24 * (48 * y) ^ 4) := by
    have h3 := hE A (by linarith) hAy
    have h4 := hE B (by linarith) hBy
    linarith
  have hnR1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hy16n : y ^ 16 ≤ 2 * (n : ℝ) := by linarith
  have hlhs : 3 / 4 * y ^ 32 ≤ (B : ℝ) - A := by
    rw [hBR, hAR, show y ^ 32 = y ^ 16 * y ^ 16 by ring]
    have h0 : 0 ≤ y ^ 16 := by positivity
    have := mul_le_mul hy16n hy16n h0 (by linarith)
    nlinarith
  have hw : (10 : ℝ) ^ 16 * y ^ 28 ≤ y ^ 32 := by
    have h4 : (10 : ℝ) ^ 16 ≤ y ^ 4 := by
      calc (10 : ℝ) ^ 16 = ((10 : ℝ) ^ 4) ^ 4 := by norm_num
        _ ≤ y ^ 4 := pow_le_pow_left₀ (by norm_num) hy4 4
    calc (10 : ℝ) ^ 16 * y ^ 28 ≤ y ^ 4 * y ^ 28 :=
          mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = y ^ 32 := by ring
  have h26 : y ^ 26 ≤ y ^ 28 := pow_le_pow_right₀ hy1 (by norm_num)
  have h28 : 0 < y ^ 28 := by positivity
  have hrhs : 2 * (570000 * y ^ 24 * (48 * y) ^ 4) = 6051594240000 * y ^ 28 := by ring
  linarith

/-! ### 3. Primality certificates -/

/-- Modular exponentiation `a ^ e % m` by repeated squaring, with structural fuel. -/
def powModFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, a, e, m =>
    if e = 0 then 1 % m
    else
      let half := powModFuel fuel a (e / 2) m
      let sq := half * half % m
      if e % 2 = 0 then sq else sq * a % m

theorem powModFuel_eq (fuel a e m : ℕ) (he : e < 2 ^ fuel) :
    powModFuel fuel a e m = a ^ e % m := by
  induction fuel generalizing e with
  | zero =>
    have h0 : e = 0 := by simp at he; omega
    subst h0
    simp [powModFuel]
  | succ fuel ih =>
    by_cases h0 : e = 0
    · subst h0
      simp [powModFuel]
    · have he2 : e / 2 < 2 ^ fuel := by
        rw [pow_succ] at he
        omega
      simp only [powModFuel, h0, ↓reduceIte, ih (e / 2) he2]
      have hsq : a ^ (e / 2) % m * (a ^ (e / 2) % m) % m = a ^ (e / 2 + e / 2) % m := by
        rw [← Nat.mul_mod, ← pow_add]
      rw [hsq]
      split_ifs with h2
      · congr 2
        omega
      · rw [Nat.mod_mul_mod, ← pow_succ]
        congr 2
        omega

theorem zmod_pow_eq_one_of_powModFuel {p a e fuel : ℕ} (he : e < 2 ^ fuel)
    (h : powModFuel fuel a e p = 1) : ((a : ℕ) : ZMod p) ^ e = 1 := by
  rw [← Nat.cast_pow, ← ZMod.natCast_mod, ← powModFuel_eq fuel a e p he, h, Nat.cast_one]

theorem zmod_pow_ne_one_of_powModFuel {p a e fuel : ℕ} (hp : 1 < p) (he : e < 2 ^ fuel)
    (h : powModFuel fuel a e p ≠ 1) : ((a : ℕ) : ZMod p) ^ e ≠ 1 := by
  intro h1
  rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff'] at h1
  rw [← powModFuel_eq fuel a e p he, Nat.mod_eq_of_lt hp] at h1
  exact h h1

/-- **Proth's theorem**: if `N = k * 2 ^ e + 1` with `0 < k < 2 ^ e` and
`a ^ (k * 2 ^ (e - 1)) ≡ -1 (mod N)`, then `N` is prime. -/
theorem prime_of_proth {N k e a : ℕ} (he : 1 ≤ e) (hk0 : 0 < k) (hk : k < 2 ^ e)
    (hN : N = k * 2 ^ e + 1) (ha : a ^ (k * 2 ^ (e - 1)) % N = N - 1) : N.Prime := by
  have h2e : 2 ≤ 2 ^ e := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
  have hN3 : 3 ≤ N := by
    rw [hN]
    nlinarith
  by_contra hNp
  set p := N.minFac with hp_def
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpN : p ∣ N := Nat.minFac_dvd N
  have hsq : p ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hNp
  have hNodd : ¬2 ∣ N := by
    rintro ⟨c, hc⟩
    obtain ⟨d, hd⟩ : 2 ∣ 2 ^ e := dvd_pow_self 2 (by omega)
    rw [hd, show k * (2 * d) = 2 * (k * d) by ring] at hN
    omega
  have hp2 : 2 < p := by
    rcases hp.two_le.lt_or_eq with h | h
    · exact h
    · exact absurd (h ▸ hpN) hNodd
  have := Fact.mk hp
  have : Fact (2 < p) := ⟨hp2⟩
  set b : ZMod p := (a : ZMod p) ^ k with hb_def
  have hNz : (N : ZMod p) = 0 := by
    obtain ⟨c, hc⟩ := hpN
    rw [hc, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  have hb_half : b ^ 2 ^ (e - 1) = -1 := by
    rw [hb_def, ← pow_mul, ← Nat.cast_pow]
    have hmod : ((a ^ (k * 2 ^ (e - 1)) : ℕ) : ZMod p) =
        ((a ^ (k * 2 ^ (e - 1)) % N : ℕ) : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr ((Nat.mod_modEq _ N).of_dvd hpN).symm
    rw [hmod, ha, Nat.cast_sub (by omega), hNz, Nat.cast_one, zero_sub]
  have hb_ne : ¬b ^ 2 ^ (e - 1) = 1 := by
    rw [hb_half]
    exact ZMod.neg_one_ne_one
  have hb_one : b ^ 2 ^ (e - 1 + 1) = 1 := by
    rw [pow_succ, pow_mul, hb_half]
    norm_num
  have hord : orderOf b = 2 ^ (e - 1 + 1) := orderOf_eq_prime_pow hb_ne hb_one
  have hb0 : b ≠ 0 := by
    rintro h
    rw [h, zero_pow (by positivity)] at hb_one
    exact zero_ne_one hb_one
  have hdvd : 2 ^ e ∣ p - 1 := by
    rw [show e = e - 1 + 1 by omega, ← hord]
    exact ZMod.orderOf_dvd_card_sub_one hb0
  have hle : 2 ^ e + 1 ≤ p := by
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  have h1 : (2 ^ e + 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hle 2
  have h2 : k * 2 ^ e < 2 ^ e * 2 ^ e := Nat.mul_lt_mul_of_pos_right hk (by positivity)
  nlinarith

theorem prime_of_proth_cert (N k e a fuel : ℕ) (he : 1 ≤ e) (hk0 : 0 < k) (hk : k < 2 ^ e)
    (hN : N = k * 2 ^ e + 1) (hfuel : k * 2 ^ (e - 1) < 2 ^ fuel)
    (hcert : powModFuel fuel a (k * 2 ^ (e - 1)) N = N - 1) : N.Prime :=
  prime_of_proth he hk0 hk hN (by rw [← powModFuel_eq fuel a _ N hfuel]; exact hcert)

/-- The least prime above `1361 ^ 3`, certified by Lucas' test with base `5`. -/
theorem prime_2521008887 : (2521008887 : ℕ).Prime := by
  have hq : ∀ q : ℕ, q.Prime → q ∣ 2521008887 - 1 →
      q = 2 ∨ q = 11 ∨ q = 23 ∨ q = 4982231 := by
    intro q hq hdvd
    rw [show 2521008887 - 1 = 2 * 11 * 23 * 4982231 by norm_num] at hdvd
    rcases (Nat.Prime.dvd_mul hq).mp hdvd with h | h
    · rcases (Nat.Prime.dvd_mul hq).mp h with h | h
      · rcases (Nat.Prime.dvd_mul hq).mp h with h | h
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
        · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h))
      · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h)))
    · exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h)))
  refine lucas_primality _ ((5 : ℕ) : ZMod 2521008887) ?_ ?_
  · exact zmod_pow_eq_one_of_powModFuel (fuel := 32) (by norm_num) (by decide +kernel)
  · intro q hq' hdvd
    rcases hq q hq' hdvd with rfl | rfl | rfl | rfl <;>
      exact zmod_pow_ne_one_of_powModFuel (fuel := 32) (by norm_num) (by norm_num)
        (by decide +kernel)

/-- The fifth term `P₅ = 56922417727117 * 2 ^ 48 + 1` of the Mills sequence. -/
def millsP5 : ℕ := 16022236204054489816474058753

/-- The sixth term `P₆ = 2881841162027987946243756267455899610257 * 2 ^ 150 + 1`. -/
def millsP6 : ℕ :=
  4113101149249508079654372197264904870815494536071115665495984745795403854660782522369

theorem prime_millsP5 : millsP5.Prime :=
  prime_of_proth_cert _ 56922417727117 48 3 100 (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prime_millsP6 : millsP6.Prime :=
  prime_of_proth_cert _ 2881841162027987946243756267455899610257 150 3 300 (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! ### 4. A Mills number below `1.3063778839` -/

open scoped Classical in
/-- A prime `p` with `m ^ 3 < p` and `p + 2 ≤ (m + 1) ^ 3`, chosen when one exists. -/
noncomputable def cubeNext (m : ℕ) : ℕ :=
  if h : ∃ p : ℕ, p.Prime ∧ m ^ 3 < p ∧ p + 2 ≤ (m + 1) ^ 3 then h.choose else 0

theorem cubeNext_spec {m : ℕ} (h : ∃ p : ℕ, p.Prime ∧ m ^ 3 < p ∧ p + 2 ≤ (m + 1) ^ 3) :
    (cubeNext m).Prime ∧ m ^ 3 < cubeNext m ∧ cubeNext m + 2 ≤ (m + 1) ^ 3 := by
  unfold cubeNext
  split_ifs
  exact h.choose_spec

/-- The Mills primes `2, 11, 1361, 2521008887, P₅, P₆`, continued by `cubeNext`. -/
noncomputable def millsSeq : ℕ → ℕ
  | 0 => 2
  | 1 => 11
  | 2 => 1361
  | 3 => 2521008887
  | 4 => millsP5
  | 5 => millsP6
  | n + 6 => cubeNext (millsSeq (n + 5))

theorem millsSeq_tail (hRH : RiemannHypothesis) (n : ℕ) :
    10 ^ 64 ≤ millsSeq (n + 5) ∧ (millsSeq (n + 5)).Prime := by
  induction n with
  | zero => exact ⟨by norm_num [millsSeq, millsP6], prime_millsP6⟩
  | succ n ih =>
    have h := cubeNext_spec (exists_prime_cube_gap hRH ih.1)
    refine ⟨?_, h.1⟩
    calc 10 ^ 64 ≤ millsSeq (n + 5) := ih.1
      _ ≤ millsSeq (n + 5) ^ 3 := Nat.le_self_pow (by norm_num) _
      _ ≤ cubeNext (millsSeq (n + 5)) := h.2.1.le

theorem millsSeq_spec (hRH : RiemannHypothesis) (n : ℕ) :
    (millsSeq n).Prime ∧ millsSeq n ^ 3 < millsSeq (n + 1) ∧
      millsSeq (n + 1) + 2 ≤ (millsSeq n + 1) ^ 3 := by
  match n with
  | 0 => exact ⟨by norm_num [millsSeq], by norm_num [millsSeq], by norm_num [millsSeq]⟩
  | 1 => exact ⟨by norm_num [millsSeq], by norm_num [millsSeq], by norm_num [millsSeq]⟩
  | 2 => exact ⟨by norm_num [millsSeq], by norm_num [millsSeq], by norm_num [millsSeq]⟩
  | 3 => exact ⟨prime_2521008887, by norm_num [millsSeq, millsP5],
      by norm_num [millsSeq, millsP5]⟩
  | 4 => exact ⟨prime_millsP5, by norm_num [millsSeq, millsP5, millsP6],
      by norm_num [millsSeq, millsP5, millsP6]⟩
  | n + 5 =>
    have h := cubeNext_spec (exists_prime_cube_gap hRH (millsSeq_tail hRH n).1)
    exact ⟨(millsSeq_tail hRH n).2, h.2.1, h.2.2⟩

/-- Lower endpoint `pₙ ^ (1 / 3 ^ (n + 1))`. -/
noncomputable def millsLower (n : ℕ) : ℝ := (millsSeq n : ℝ) ^ ((3 ^ (n + 1) : ℕ) : ℝ)⁻¹

/-- Upper endpoint `(pₙ + 1) ^ (1 / 3 ^ (n + 1))`. -/
noncomputable def millsUpper (n : ℕ) : ℝ :=
  ((millsSeq n : ℝ) + 1) ^ ((3 ^ (n + 1) : ℕ) : ℝ)⁻¹

theorem millsLower_nonneg (n : ℕ) : 0 ≤ millsLower n :=
  Real.rpow_nonneg (Nat.cast_nonneg _) _

theorem millsUpper_nonneg (n : ℕ) : 0 ≤ millsUpper n :=
  Real.rpow_nonneg (by positivity) _

theorem millsLower_pow (n : ℕ) : millsLower n ^ 3 ^ (n + 1) = millsSeq n :=
  Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) (by positivity)

theorem millsUpper_pow (n : ℕ) : millsUpper n ^ 3 ^ (n + 1) = (millsSeq n : ℝ) + 1 :=
  Real.rpow_inv_natCast_pow (by positivity) (by positivity)

theorem millsLower_le_succ (hRH : RiemannHypothesis) (n : ℕ) :
    millsLower n ≤ millsLower (n + 1) := by
  rw [← pow_le_pow_iff_left₀ (millsLower_nonneg n) (millsLower_nonneg (n + 1))
    (by positivity : 3 ^ (n + 1 + 1) ≠ 0), millsLower_pow (n + 1), pow_succ (3 : ℕ) (n + 1),
    pow_mul, millsLower_pow]
  exact_mod_cast (millsSeq_spec hRH n).2.1.le

theorem millsUpper_succ_le (hRH : RiemannHypothesis) (n : ℕ) :
    millsUpper (n + 1) ≤ millsUpper n := by
  rw [← pow_le_pow_iff_left₀ (millsUpper_nonneg (n + 1)) (millsUpper_nonneg n)
    (by positivity : 3 ^ (n + 1 + 1) ≠ 0), millsUpper_pow (n + 1), pow_succ (3 : ℕ) (n + 1),
    pow_mul, millsUpper_pow]
  have h : ((millsSeq (n + 1) + 2 : ℕ) : ℝ) ≤ ((millsSeq n + 1) ^ 3 : ℕ) := by
    exact_mod_cast (millsSeq_spec hRH n).2.2
  push_cast at h
  linarith

theorem millsLower_lt_millsUpper (n : ℕ) : millsLower n < millsUpper n := by
  rw [← pow_lt_pow_iff_left₀ (millsLower_nonneg n) (millsUpper_nonneg n)
    (by positivity : 3 ^ (n + 1) ≠ 0), millsLower_pow, millsUpper_pow]
  linarith

theorem millsLower_le_millsUpper (hRH : RiemannHypothesis) (n m : ℕ) :
    millsLower n ≤ millsUpper m := by
  have hmono : Monotone millsLower := monotone_nat_of_le_succ (millsLower_le_succ hRH)
  have hanti : Antitone millsUpper := antitone_nat_of_succ_le (millsUpper_succ_le hRH)
  calc millsLower n ≤ millsLower (max n m) := hmono (le_max_left n m)
    _ ≤ millsUpper (max n m) := (millsLower_lt_millsUpper (max n m)).le
    _ ≤ millsUpper m := hanti (le_max_right n m)

/-- Mills' construction `A₀ = ⨆ₙ pₙ ^ (1 / 3 ^ (n + 1))`. -/
noncomputable def millsConst : ℝ := ⨆ n, millsLower n

theorem millsLower_le_millsConst (hRH : RiemannHypothesis) (m : ℕ) :
    millsLower m ≤ millsConst :=
  le_ciSup ⟨millsUpper 0, by rintro _ ⟨n, rfl⟩; exact millsLower_le_millsUpper hRH n 0⟩ m

theorem millsConst_nonneg (hRH : RiemannHypothesis) : 0 ≤ millsConst :=
  (millsLower_nonneg 0).trans (millsLower_le_millsConst hRH 0)

theorem millsSeq_le_millsConst_pow (hRH : RiemannHypothesis) (m : ℕ) :
    (millsSeq m : ℝ) ≤ millsConst ^ 3 ^ (m + 1) := by
  calc (millsSeq m : ℝ) = millsLower m ^ 3 ^ (m + 1) := (millsLower_pow m).symm
    _ ≤ millsConst ^ 3 ^ (m + 1) :=
        pow_le_pow_left₀ (millsLower_nonneg m) (millsLower_le_millsConst hRH m) _

theorem millsConst_pow_lt (hRH : RiemannHypothesis) (m : ℕ) :
    millsConst ^ 3 ^ (m + 1) < (millsSeq m : ℝ) + 1 := by
  have hhi : millsConst ≤ millsUpper (m + 1) :=
    ciSup_le fun n => millsLower_le_millsUpper hRH n (m + 1)
  have h1 : millsConst ^ 3 ^ (m + 1) ≤ millsUpper (m + 1) ^ 3 ^ (m + 1) :=
    pow_le_pow_left₀ (millsConst_nonneg hRH) hhi _
  have h2 : (millsUpper (m + 1) ^ 3 ^ (m + 1)) ^ 3 = (millsSeq (m + 1) : ℝ) + 1 := by
    rw [← pow_mul, ← pow_succ, millsUpper_pow]
  have h3 : (millsSeq (m + 1) : ℝ) + 1 < ((millsSeq m : ℝ) + 1) ^ 3 := by
    have h : ((millsSeq (m + 1) + 2 : ℕ) : ℝ) ≤ ((millsSeq m + 1) ^ 3 : ℕ) := by
      exact_mod_cast (millsSeq_spec hRH m).2.2
    push_cast at h
    linarith
  have h4 : millsUpper (m + 1) ^ 3 ^ (m + 1) < (millsSeq m : ℝ) + 1 := by
    rw [← pow_lt_pow_iff_left₀ (pow_nonneg (millsUpper_nonneg _) _) (by positivity)
      (by norm_num : (3 : ℕ) ≠ 0), h2]
    exact h3
  linarith

theorem isMills_millsConst (hRH : RiemannHypothesis) : IsMills millsConst := by
  intro n
  have hfloor : ⌊millsConst ^ 3 ^ (n.natPred + 1)⌋₊ = millsSeq n.natPred :=
    (Nat.floor_eq_iff (pow_nonneg (millsConst_nonneg hRH) _)).mpr
      ⟨millsSeq_le_millsConst_pow hRH _, millsConst_pow_lt hRH _⟩
  rw [← PNat.natPred_add_one n, hfloor]
  exact (millsSeq_spec hRH _).1.prime

theorem one_lt_millsConst (hRH : RiemannHypothesis) : 1 < millsConst := by
  by_contra hle
  push Not at hle
  have h1 : millsConst ^ 3 ^ (0 + 1) ≤ 1 := pow_le_one₀ (millsConst_nonneg hRH) hle
  have h2 := millsSeq_le_millsConst_pow hRH 0
  norm_num [millsSeq] at h2 h1
  linarith

theorem millsConst_lt (hRH : RiemannHypothesis) : millsConst < 1.3063778839 := by
  have h := millsConst_pow_lt hRH 3
  have h3 : (millsSeq 3 : ℝ) + 1 = 2521008888 := by norm_num [millsSeq]
  rw [h3, show (3 : ℕ) ^ (3 + 1) = 81 by norm_num] at h
  have hc : (2521008888 : ℝ) < 1.3063778839 ^ 81 := by norm_num
  exact (pow_lt_pow_iff_left₀ (millsConst_nonneg hRH) (by norm_num)
    (by norm_num : (81 : ℕ) ≠ 0)).mp (h.trans hc)

/-! ### 5. Every Mills number exceeds `1.3063778838` -/

theorem floor_pow_cube_le {A : ℝ} (hA : 0 ≤ A) (n : ℕ) :
    ⌊A ^ 3 ^ (n + 1)⌋₊ ^ 3 ≤ ⌊A ^ 3 ^ (n + 1 + 1)⌋₊ := by
  rw [pow_succ (3 : ℕ) (n + 1), pow_mul]
  apply Nat.le_floor
  push_cast
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (pow_nonneg hA _)) 3

theorem floor_pow_cube_lt {A : ℝ} (hA1 : 1 < A) (hM : IsMills A) (n : ℕ) :
    ⌊A ^ 3 ^ (n + 1)⌋₊ ^ 3 < ⌊A ^ 3 ^ (n + 1 + 1)⌋₊ := by
  have hle := floor_pow_cube_le (by linarith : (0 : ℝ) ≤ A) n
  have hp : (⌊A ^ 3 ^ (n + 1 + 1)⌋₊).Prime := Nat.prime_iff.mpr (hM ⟨n + 1 + 1, by omega⟩)
  refine lt_of_le_of_ne hle fun heq => ?_
  rw [← heq] at hp
  exact absurd ((Nat.Prime.pow_eq_iff hp).mp rfl).2 (by norm_num)

theorem le_of_prime_of_composite {x a b : ℕ} (hx : x.Prime) (hax : a ≤ x)
    (hab : ∀ y : ℕ, a ≤ y → y < b → ¬y.Prime) : b ≤ x := by
  by_contra h
  push Not at h
  exact hab x hax h hx

/-- **Unconditional lower bound**: every Mills number `A > 1` exceeds `1.3063778838`. -/
theorem lt_of_isMills {A : ℝ} (hA1 : 1 < A) (hM : IsMills A) : (1.3063778838 : ℝ) < A := by
  have hprime : ∀ n : ℕ, (⌊A ^ 3 ^ (n + 1)⌋₊).Prime :=
    fun n => Nat.prime_iff.mpr (hM ⟨n + 1, by omega⟩)
  have hstep := floor_pow_cube_lt hA1 hM
  have h0 : 2 ≤ ⌊A ^ 3 ^ (0 + 1)⌋₊ := (hprime 0).two_le
  have h1 : 11 ≤ ⌊A ^ 3 ^ (1 + 1)⌋₊ := by
    refine le_of_prime_of_composite (a := 9) (hprime 1) ?_ ?_
    · have := Nat.pow_le_pow_left h0 3
      have : ⌊A ^ 3 ^ (0 + 1)⌋₊ ^ 3 < ⌊A ^ 3 ^ (1 + 1)⌋₊ := hstep 0
      omega
    · intro y hy1 hy2
      interval_cases y <;> norm_num
  have h2 : 1361 ≤ ⌊A ^ 3 ^ (2 + 1)⌋₊ := by
    refine le_of_prime_of_composite (a := 1332) (hprime 2) ?_ ?_
    · have := Nat.pow_le_pow_left h1 3
      have : ⌊A ^ 3 ^ (1 + 1)⌋₊ ^ 3 < ⌊A ^ 3 ^ (2 + 1)⌋₊ := hstep 1
      omega
    · intro y hy1 hy2
      interval_cases y <;> norm_num
  have h3 : 2521008887 ≤ ⌊A ^ 3 ^ (3 + 1)⌋₊ := by
    refine le_of_prime_of_composite (a := 2521008882) (hprime 3) ?_ ?_
    · have := Nat.pow_le_pow_left h2 3
      have : ⌊A ^ 3 ^ (2 + 1)⌋₊ ^ 3 < ⌊A ^ 3 ^ (3 + 1)⌋₊ := hstep 2
      omega
    · intro y hy1 hy2
      interval_cases y <;> norm_num
  have hA0 : (0 : ℝ) ≤ A := by linarith
  have h81 : (2521008887 : ℝ) ≤ A ^ 81 := by
    have h4 : (2521008887 : ℝ) ≤ (⌊A ^ 3 ^ (3 + 1)⌋₊ : ℝ) := by exact_mod_cast h3
    have h5 := Nat.floor_le (pow_nonneg hA0 (3 ^ (3 + 1)))
    rw [show (3 : ℕ) ^ (3 + 1) = 81 by norm_num] at h4 h5
    linarith
  have hc : (1.3063778838 : ℝ) ^ 81 < 2521008887 := by norm_num
  exact (pow_lt_pow_iff_left₀ (by norm_num) hA0 (by norm_num : (81 : ℕ) ≠ 0)).mp
    (hc.trans_le h81)

end CC05

/--
**Mills' constant lower bound** (Caldwell–Cheng, 2005): assuming the Riemann hypothesis,
Mills' constant begins at $1.3063778838\ldots$.
-/
theorem lower_bound_of_RH (hRH : RiemannHypothesis) {A} (hA : IsMinMills A) :
    A ∈ Set.Ioo (1.3063778838 : ℝ) 1.3063778839 :=
  ⟨CC05.lt_of_isMills hA.1.1 hA.1.2,
    (hA.2 ⟨CC05.one_lt_millsConst hRH, CC05.isMills_millsConst hRH⟩).trans_lt
      (CC05.millsConst_lt hRH)⟩

end Mills
