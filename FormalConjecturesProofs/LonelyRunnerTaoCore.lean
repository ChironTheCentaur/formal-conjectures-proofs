/-
Copyright 2026 The Formal Conjectures Proofs Authors.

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

public import FormalConjecturesProofs.LonelyRunnerTao2017FC
public import FormalConjecturesProofs.LonelyRunnerSieve
public import FormalConjecturesProofs.LonelyRunnerMertens

/-!
# Lonely runner conjecture, Tao (2017): assembly of `TaoCore` (R6e)

This module proves the named hypothesis `TaoCore c` of `LonelyRunnerTao2017FC` for
`c = 10⁻³⁰`, and with it the upstream statement `lonely_runner_conjecture.variants.tao_2017`
with no hypotheses.

Ingredients, all our own Lean on Mathlib:
* `LonelyRunnerTao2017FC`: Props 3.3-3.4 in final form (`prop34_final`), the union-excess bound
  (`card_paired_le`) and the two overlap lower bounds (`m2_ge_of_rational` for Tao's `K₁`,
  `m2_ge_of_common_factor` for `K₂`), `card_le_partnered_add`;
* `LonelyRunnerSieve.card_keys_sifted_le`, with its two Mertens hypotheses discharged here by
  `LonelyRunnerMertens.sum_inv_le` and `LonelyRunnerMertens.prod_one_sub_inv_le`.

Medium primes are `p ∈ (y, z]` with `y = ⌊log n⌋^10`, `z = ⌊√n⌋`.
-/

@[expose] public section

open MeasureTheory Filter Set

namespace LonelyRunnerConjecture

namespace Tao2017

/-! ### The sieve with the Mertens hypotheses discharged -/

/-- The constant of the medium-prime sieve, `(5 + log 4) e^{B+2} C` with `B = 8`, `C = e⁹`. -/
noncomputable def sieveConst : ℝ :=
  (5 + Real.log 4) * Real.exp (LonelyRunnerMertens.mertensB + 2) * LonelyRunnerMertens.mertensC

lemma sieveConst_nonneg : 0 ≤ sieveConst := by
  have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  unfold sieveConst LonelyRunnerMertens.mertensC
  positivity

lemma sieveConst_le : sieveConst ≤ 10 ^ 10 := by
  have hl2 := Real.log_two_lt_d9
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h19 : Real.exp 19 ≤ 3 ^ 19 := by
    rw [show (19 : ℝ) = (19 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le he.le 19
  have hexp : Real.exp (LonelyRunnerMertens.mertensB + 2) * LonelyRunnerMertens.mertensC =
      Real.exp 19 := by
    unfold LonelyRunnerMertens.mertensB LonelyRunnerMertens.mertensC
    rw [← Real.exp_add]; norm_num
  unfold sieveConst
  rw [mul_assoc, hexp]
  have h0 : 0 ≤ Real.exp 19 := (Real.exp_pos _).le
  nlinarith

/-- **Medium-prime upper sieve, unconditional.** `LonelyRunnerSieve.card_keys_sifted_le` with
its hypotheses `MertensSumInv 8` and `MertensProd e⁹` discharged by our Mertens module. -/
theorem card_keys_sifted_le_uncond {ι : Type*} {y z X : ℕ} (hy : 2 ≤ y) (hyz : y ≤ z) (hzX : z ≤ X)
    (S : Finset ι) (key : ι → ℤ) (hinj : Set.InjOn key S) (hX : ∀ k ∈ S, |key k| ≤ X) :
    ((S.filter (fun k => ∀ p ∈ (Finset.Ioc y z).filter Nat.Prime, ¬ (p : ℤ) ∣ key k)).card : ℝ)
      ≤ 2 * (sieveConst * X * (Real.log y / Real.log z)) + 1 :=
  LonelyRunnerSieve.card_keys_sifted_le (fun x hx => LonelyRunnerMertens.sum_inv_le x hx)
    (fun y z hy hyz => LonelyRunnerMertens.prod_one_sub_inv_le y z hy hyz) hy hyz hzX S key hinj hX

/-! ### The union bound over `K = K₁ ∪ K₂` (Tao (3.31) to the end of Section 3) -/

/-- **Counting the set `K` of Prop 3.4.** Under coverage, if every `k ∈ K` has a reduced
rational relation `a vₖ = m g` with `0 < a ≤ A`, `|m| ≤ X`, then
`#K ≤ 2neA + (2·sieveConst·X·log y/log z + 1) + 2neXA/y + z` (`e = 2nδ - 1`): the four
terms are `K₁` (repeated numerators), the numerators with no prime factor in `(y, z]` (sieve),
the numerators sharing such a prime with another one (major arcs), and the unpartnered ones. -/
theorem card_K_le {n : ℕ} (hn : 0 < n) (v : Fin n → ℤ) (hv : ∀ i, v i ≠ 0) {δ : ℝ}
    (hδlo : 1 / (2 * (n : ℝ)) ≤ δ) (hδ1 : δ < 1 / 2) (hcov : ∀ t : T, ∃ i, t ∈ bohr (v i) δ)
    {g : ℤ} (hg : g ≠ 0) {A X y z : ℕ} (hA : 1 ≤ A) (hy : 2 ≤ y) (hyz : y ≤ z) (hzX : z ≤ X)
    (K : Finset (Fin n))
    (hK : ∀ k ∈ K, ∃ a m : ℤ, 0 < a ∧ a ≤ A ∧ IsCoprime a m ∧ a * v k = m * g ∧ |m| ≤ X) :
    (K.card : ℝ) ≤ 2 * n * (2 * n * δ - 1) * A
      + (2 * (sieveConst * X * (Real.log y / Real.log z)) + 1)
      + 2 * n * (2 * n * δ - 1) * X * A / y + z := by
  classical
  choose! a m ha0 haA hcop hrel hmX using hK
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hδ : 0 < δ := lt_of_lt_of_le (by positivity) hδlo
  have h2nδ : 1 ≤ 2 * n * δ := by
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * n)).1 hδlo; linarith
  set e := 2 * (n : ℝ) * δ - 1 with he_def
  have he0 : 0 ≤ e := by linarith
  have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hX2 : (2 : ℝ) ≤ X := by exact_mod_cast (hy.trans (hyz.trans hzX))
  have hy2 : (2 : ℝ) ≤ y := by exact_mod_cast hy
  -- split into repeated numerators `K₁` and distinct numerators `K₂`
  set K₁ := K.filter (fun k => ∃ l ∈ K, l ≠ k ∧ m l = m k) with hK₁
  set K₂ := K.filter (fun k => ¬ ∃ l ∈ K, l ≠ k ∧ m l = m k) with hK₂
  have hsplit : K₁.card + K₂.card = K.card := Finset.card_filter_add_card_filter_not _
  -- `K₁`
  have hK₁b : (K₁.card : ℝ) ≤ 2 * n * e * A := by
    have hpair := card_paired_le v hv hδ.le hδ1.le hcov K₁ (μ := 2 * δ / A) (by
      intro k hk
      obtain ⟨hkK, l, hlK, hlk, hml⟩ := Finset.mem_filter.1 hk
      refine ⟨l, Finset.mem_filter.2 ⟨hlK, k, hkK, hlk.symm, hml.symm⟩, hlk, ?_⟩
      have hrel' : a k * v k = a l * v l := by rw [hrel k hkK, hrel l hlK, hml]
      refine m2_ge_of_rational (hv k) (ha0 k hkK) (ha0 l hlK) hrel' ?_ ?_ hδ.le ?_
      · exact_mod_cast haA k hkK
      · exact_mod_cast haA l hlK
      · rw [div_le_iff₀ (by linarith)]; nlinarith)
    have h1 : (K₁.card : ℝ) * δ ≤ e * A := by
      have h := hpair
      rw [mul_div_assoc', div_le_iff₀ (by linarith)] at h
      nlinarith
    have h2 : e * A ≤ 2 * n * e * A * δ := by
      have : 0 ≤ e * A := by positivity
      nlinarith
    exact le_of_mul_le_mul_right (h1.trans h2) hδ
  -- `K₂`: numerators are distinct
  have hinj : Set.InjOn m K₂ := by
    intro k hk l hl hkl
    by_contra hne
    exact (Finset.mem_filter.1 hk).2 ⟨l, (Finset.mem_filter.1 hl).1, Ne.symm hne, hkl.symm⟩
  have hK₂K : ∀ k ∈ K₂, k ∈ K := fun k hk => (Finset.mem_filter.1 hk).1
  set P := (Finset.Ioc y z).filter Nat.Prime with hP
  set Ks := K₂.filter (fun k => ∃ p ∈ P, (p : ℤ) ∣ m k) with hKs
  have hsplit2 : Ks.card + (K₂.filter (fun k => ¬ ∃ p ∈ P, (p : ℤ) ∣ m k)).card = K₂.card :=
    Finset.card_filter_add_card_filter_not _
  -- sifted part
  have hsift : ((K₂.filter (fun k => ¬ ∃ p ∈ P, (p : ℤ) ∣ m k)).card : ℝ)
      ≤ 2 * (sieveConst * X * (Real.log y / Real.log z)) + 1 := by
    have h := card_keys_sifted_le_uncond hy hyz hzX K₂ m hinj
      (fun k hk => by exact_mod_cast hmX k (hK₂K k hk))
    refine le_trans ?_ h
    have : K₂.filter (fun k => ¬ ∃ p ∈ P, (p : ℤ) ∣ m k) =
        K₂.filter (fun k => ∀ p ∈ P, ¬ (p : ℤ) ∣ m k) := by
      refine Finset.filter_congr fun k _ => ?_
      push Not; rfl
    rw [this]
  -- partnered part
  set U := K₂.filter fun k => ∃ p ∈ P, (p : ℤ) ∣ m k ∧ ∃ l ∈ K₂, l ≠ k ∧ (p : ℤ) ∣ m l with hU
  have hpart : Ks.card ≤ U.card + P.card := by convert card_le_partnered_add K₂ P m
  have hPz : (P.card : ℝ) ≤ z := by
    have : P.card ≤ z := (Finset.card_filter_le _ _).trans (by simp)
    exact_mod_cast this
  set η : ℝ := δ / (X * A) with hη
  have hXA : (0 : ℝ) < X * A := by positivity
  have hη0 : 0 ≤ η := by positivity
  have hUb : (U.card : ℝ) ≤ 2 * n * e * X * A / y := by
    have hpair := card_paired_le v hv hδ.le hδ1.le hcov U (μ := 2 * y * η) (by
      intro k hk
      obtain ⟨hkK₂, p, hpP, hpk, l, hlK₂, hlk, hpl⟩ := Finset.mem_filter.1 hk
      refine ⟨l, Finset.mem_filter.2 ⟨hlK₂, p, hpP, hpl, k, hkK₂, hlk.symm, hpk⟩, hlk, ?_⟩
      obtain ⟨hpIoc, hpprime⟩ := Finset.mem_filter.1 hpP
      obtain ⟨hyp, hpz⟩ := Finset.mem_Ioc.1 hpIoc
      have hkK := hK₂K k hkK₂
      have hlK := hK₂K l hlK₂
      have hpX : (p : ℝ) ≤ X := by exact_mod_cast hpz.trans hzX
      have hbound : ∀ k' l' : Fin n, k' ∈ K → l' ∈ K → |(m k' : ℝ)| * (a l' : ℝ) * η ≤ δ := by
        intro k' l' hk' hl'
        have h1 : |(m k' : ℝ)| ≤ X := by
          rw [← Int.cast_abs]; exact_mod_cast hmX k' hk'
        have h2 : (a l' : ℝ) ≤ A := by exact_mod_cast haA l' hl'
        have h3 : (0 : ℝ) ≤ a l' := by exact_mod_cast (ha0 l' hl').le
        calc |(m k' : ℝ)| * (a l' : ℝ) * η ≤ X * A * η := by gcongr
          _ = δ := by rw [hη]; field_simp
      have hηp : 2 * η * p < 1 := by
        have : η * p ≤ δ := by
          calc η * p ≤ η * (X * A) := by
                gcongr; nlinarith
            _ = δ := by rw [hη]; field_simp
        linarith
      have h := m2_ge_of_common_factor hg (ha0 k hkK) (ha0 l hlK) (hcop k hkK) (hcop l hlK)
        (hrel k hkK) (hrel l hlK) hpprime.pos hpk hpl hη0 hηp (hbound k l hkK hlK)
        (hbound l k hlK hkK)
      have hyp' : (y : ℝ) ≤ p - 1 := by
        have : y + 1 ≤ p := hyp
        have : ((y + 1 : ℕ) : ℝ) ≤ p := by exact_mod_cast this
        push_cast at this; linarith
      calc 2 * (y : ℝ) * η ≤ 2 * ((p : ℝ) - 1) * η := by gcongr
        _ ≤ _ := h)
    -- `#U · 2yη ≤ 2e`, `η = δ/(XA)`, `1/δ ≤ 2n`
    have h1 : (U.card : ℝ) * y * δ ≤ e * X * A := by
      have h := hpair
      rw [hη] at h
      have : (U.card : ℝ) * (2 * y * (δ / (X * A))) = 2 * ((U.card : ℝ) * y * δ) / (X * A) := by
        field_simp
      rw [this, div_le_iff₀ hXA] at h
      nlinarith
    have h2 : e * X * A ≤ 2 * n * e * X * A * δ := by
      have : 0 ≤ e * X * A := by positivity
      nlinarith
    rw [le_div_iff₀ (by linarith)]
    exact le_of_mul_le_mul_right (by nlinarith) hδ
  -- total
  have hKs : (Ks.card : ℝ) ≤ U.card + P.card := by exact_mod_cast hpart
  have htot : (K.card : ℝ) = K₁.card + Ks.card +
      (K₂.filter (fun k => ¬ ∃ p ∈ P, (p : ℤ) ∣ m k)).card := by
    rw [← hsplit, ← hsplit2]; push_cast; ring
  rw [htot]
  linarith

/-! ### The final arithmetic -/

/-- The constant for which we prove `TaoCore`. -/
noncomputable def taoC : ℝ := 1 / 10 ^ 30

lemma taoC_pos : 0 < taoC := by unfold taoC; positivity

/-- Real arithmetic closing Tao's argument: with `e·n·(log log n)² ≤ 2c log n`, `2^l ≤ log n`,
`L + 1 ≤ 3 log log n`, `y ≥ (log n)^10/1024`, `log y/log z ≤ 40 log log n/log n`, `z² ≤ n`,
the four error terms of `card_K_le` are below the main term `2^l/(5000e)/(2(L+1))/2`. Here
`N = n`, `lam = log n`, `ell = log log n`, `u = 2^l`, `Λ = L + 1`, `ρ = log y/log z`. -/
lemma final_arith {N lam ell e u Λ y z ρ sc : ℝ}
    (hlam : 4 ≤ lam) (hell : 1 ≤ ell) (hell_lam : ell ≤ lam) (hN : lam ^ 20 ≤ N)
    (he : 0 < e) (heN : e * N * ell ^ 2 ≤ 2 * taoC * lam)
    (hu : 1 ≤ u) (hulam : u ≤ lam) (hΛ : 1 ≤ Λ) (hΛell : Λ ≤ 3 * ell)
    (hy : lam ^ 10 ≤ 1024 * y) (hρ : 0 ≤ ρ) (hρell : ρ * lam ≤ 40 * ell) (hz0 : 0 ≤ z)
    (hz : z ^ 2 ≤ N) (hsc : sc ≤ 10 ^ 10) :
    2 * N * e * (8 * 2621440 * u) + (2 * (sc * (48 * 2621440 * u * N) * ρ) + 1)
      + 2 * N * e * (48 * 2621440 * u * N) * (8 * 2621440 * u) / y + z
      < u / (5000 * e) / (2 * Λ) / 2 := by
  set c := taoC with hc_def
  have hc : c = 1 / 10 ^ 30 := rfl
  have hc0 : 0 < c := taoC_pos
  have hlam0 : 0 < lam := by linarith
  have hlam1 : 1 ≤ lam := by linarith
  have hlampow : ∀ k : ℕ, k ≤ 20 → lam ^ k ≤ N := fun k hk =>
    le_trans (pow_le_pow_right₀ hlam1 hk) hN
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) (hlampow 1 (by norm_num))
  have hy0 : 0 < y := by
    have : 0 < lam ^ 10 := by positivity
    linarith
  have hΛ0 : 0 < Λ := by linarith
  -- basic bounds
  have hE : e * N ≤ 2 * c * lam := by
    have h1 : e * N ≤ e * N * ell ^ 2 := by
      have : 1 ≤ ell ^ 2 := by nlinarith
      have : 0 ≤ e * N := by positivity
      nlinarith
    linarith
  have hEΛ : e * Λ * N ≤ 6 * c * lam ^ 2 := by
    calc e * Λ * N = (e * N) * Λ := by ring
      _ ≤ (2 * c * lam) * (3 * lam) :=
          mul_le_mul hE (hΛell.trans (by linarith)) hΛ0.le (by positivity)
      _ = 6 * c * lam ^ 2 := by ring
  have heΛ : e * Λ ≤ 6 * c := by
    have h2 : 6 * c * lam ^ 2 ≤ 6 * c * N := by
      have := hlampow 2 (by norm_num); gcongr
    have : e * Λ * N ≤ 6 * c * N := hEΛ.trans h2
    exact le_of_mul_le_mul_right (by linarith) hN0
  have hEEΛ : (e * N) * (e * Λ * N) ≤ 12 * c ^ 2 * lam ^ 3 := by
    calc (e * N) * (e * Λ * N) ≤ (2 * c * lam) * (6 * c * lam ^ 2) :=
          mul_le_mul hE hEΛ (by positivity) (by positivity)
      _ = 12 * c ^ 2 * lam ^ 3 := by ring
  have hNeeΛ : N * e * e * Λ ≤ 12 * c ^ 2 := by
    have h3 : 12 * c ^ 2 * lam ^ 3 ≤ 12 * c ^ 2 * N := by
      have := hlampow 3 (by norm_num); gcongr
    have : (N * e * e * Λ) * N ≤ 12 * c ^ 2 * N := by
      calc (N * e * e * Λ) * N = (e * N) * (e * Λ * N) := by ring
        _ ≤ _ := hEEΛ.trans h3
    exact le_of_mul_le_mul_right this hN0
  have hEΛρ : (e * N) * Λ * ρ ≤ 240 * c := by
    have h1 : (e * N) * Λ * ρ * lam ≤ (e * N) * (3 * ell) * (40 * ell) := by
      have hEn : 0 ≤ e * N := by positivity
      calc (e * N) * Λ * ρ * lam = (e * N) * Λ * (ρ * lam) := by ring
        _ ≤ (e * N) * (3 * ell) * (40 * ell) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left hΛell hEn) hρell (by positivity)
            positivity
    have h2 : (e * N) * (3 * ell) * (40 * ell) ≤ 240 * c * lam := by nlinarith
    exact le_of_mul_le_mul_right (h1.trans h2) hlam0
  have hzlam : z * lam ^ 2 ≤ N := by
    have h4 := hlampow 4 (by norm_num)
    have : (z * lam ^ 2) ^ 2 ≤ N ^ 2 := by
      calc (z * lam ^ 2) ^ 2 = z ^ 2 * lam ^ 4 := by ring
        _ ≤ N * N := mul_le_mul hz h4 (by positivity) hN0.le
        _ = N ^ 2 := by ring
    exact (pow_le_pow_iff_left₀ (by positivity) hN0.le (by norm_num)).1 this
  have hzeΛ : z * (e * Λ) ≤ 6 * c := by
    have : z * (e * Λ) * N ≤ 6 * c * N := by
      calc z * (e * Λ) * N = z * (e * Λ * N) := by ring
        _ ≤ z * (6 * c * lam ^ 2) := mul_le_mul_of_nonneg_left hEΛ hz0
        _ = 6 * c * (z * lam ^ 2) := by ring
        _ ≤ 6 * c * N := by gcongr
    exact le_of_mul_le_mul_right this hN0
  have huEEΛ : u * ((e * N) * (e * Λ * N)) ≤ 12 * c ^ 2 * 1024 * y := by
    have h10 : lam ^ 4 ≤ lam ^ 10 := pow_le_pow_right₀ hlam1 (by norm_num)
    calc u * ((e * N) * (e * Λ * N)) ≤ lam * (12 * c ^ 2 * lam ^ 3) :=
          mul_le_mul hulam hEEΛ (by positivity) hlam0.le
      _ = 12 * c ^ 2 * lam ^ 4 := by ring
      _ ≤ 12 * c ^ 2 * lam ^ 10 := by gcongr
      _ ≤ 12 * c ^ 2 * (1024 * y) := by gcongr
      _ = 12 * c ^ 2 * 1024 * y := by ring
  -- the five pieces, each times `D = 20000 e Λ`, are at most `u/10`
  set D := 20000 * e * Λ with hD
  have hD0 : 0 < D := by positivity
  have hRHS : u / (5000 * e) / (2 * Λ) / 2 = u / D := by
    rw [hD]; field_simp; ring
  rw [hRHS, lt_div_iff₀ hD0]
  have t1 : 2 * N * e * (8 * 2621440 * u) * D ≤ u / 10 := by
    have : 2 * N * e * (8 * 2621440 * u) * D = (2 * 8 * 2621440 * 20000) * u * (N * e * e * Λ) := by
      rw [hD]; ring
    rw [this]
    have h : (2 * 8 * 2621440 * 20000) * (N * e * e * Λ) ≤ 1 / 10 := by
      have := mul_le_mul_of_nonneg_left hNeeΛ (by norm_num : (0 : ℝ) ≤ 2 * 8 * 2621440 * 20000)
      refine this.trans ?_
      rw [hc]; norm_num
    nlinarith
  have t2 : 2 * (sc * (48 * 2621440 * u * N) * ρ) * D ≤ u / 10 := by
    have : 2 * (sc * (48 * 2621440 * u * N) * ρ) * D =
        (2 * 48 * 2621440 * 20000) * u * (sc * ((e * N) * Λ * ρ)) := by
      rw [hD]; ring
    rw [this]
    have h : (2 * 48 * 2621440 * 20000) * (sc * ((e * N) * Λ * ρ)) ≤ 1 / 10 := by
      have h1 : sc * ((e * N) * Λ * ρ) ≤ 10 ^ 10 * (240 * c) :=
        mul_le_mul hsc hEΛρ (by positivity) (by norm_num)
      have := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 2 * 48 * 2621440 * 20000)
      refine this.trans ?_
      rw [hc]; norm_num
    nlinarith
  have t3 : 1 * D ≤ u / 10 := by
    have : 1 * D = 20000 * (e * Λ) := by rw [hD]; ring
    rw [this]
    have : 20000 * (e * Λ) ≤ 1 / 10 := by
      have := mul_le_mul_of_nonneg_left heΛ (by norm_num : (0 : ℝ) ≤ 20000)
      refine this.trans ?_
      rw [hc]; norm_num
    linarith
  have t4 : 2 * N * e * (48 * 2621440 * u * N) * (8 * 2621440 * u) / y * D ≤ u / 10 := by
    have : 2 * N * e * (48 * 2621440 * u * N) * (8 * 2621440 * u) / y * D =
        (2 * 48 * 2621440 * 8 * 2621440 * 20000) * u * (u * ((e * N) * (e * Λ * N))) / y := by
      rw [hD]; ring
    rw [this, div_le_iff₀ hy0]
    have h1 := mul_le_mul_of_nonneg_left huEEΛ
      (by positivity : (0 : ℝ) ≤ (2 * 48 * 2621440 * 8 * 2621440 * 20000) * u)
    refine h1.trans ?_
    have : (2 * 48 * 2621440 * 8 * 2621440 * 20000 : ℝ) * (12 * c ^ 2 * 1024) ≤ 1 / 10 := by
      rw [hc]; norm_num
    have hyu : 0 ≤ u * y := by positivity
    nlinarith
  have t5 : z * D ≤ u / 10 := by
    have : z * D = 20000 * (z * (e * Λ)) := by rw [hD]; ring
    rw [this]
    have : 20000 * (z * (e * Λ)) ≤ 1 / 10 := by
      have := mul_le_mul_of_nonneg_left hzeΛ (by norm_num : (0 : ℝ) ≤ 20000)
      refine this.trans ?_
      rw [hc]; norm_num
    linarith
  have hsum : (2 * N * e * (8 * 2621440 * u) + (2 * (sc * (48 * 2621440 * u * N) * ρ) + 1)
      + 2 * N * e * (48 * 2621440 * u * N) * (8 * 2621440 * u) / y + z) * D =
      2 * N * e * (8 * 2621440 * u) * D + 2 * (sc * (48 * 2621440 * u * N) * ρ) * D + 1 * D
      + 2 * N * e * (48 * 2621440 * u * N) * (8 * 2621440 * u) / y * D + z * D := by ring
  rw [hsum]
  linarith

/-! ### `TaoCore` -/

/-- Large-`n` facts: `4 ≤ log n` and `(log n)^20 ≤ n`. -/
lemma eventually_log_facts :
    ∀ᶠ n : ℕ in atTop, 4 ≤ Real.log n ∧ (Real.log n) ^ 20 ≤ n := by
  have h1 : ∀ᶠ n : ℕ in atTop, Real.exp 4 ≤ n :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  have hr : (0 : ℝ) < ((20 : ℕ) : ℝ)⁻¹ := by norm_num
  have h := (isLittleO_log_rpow_atTop hr).def (show (0 : ℝ) < 1 by norm_num)
  have h' := tendsto_natCast_atTop_atTop.eventually (h.and (eventually_ge_atTop (1 : ℝ)))
  filter_upwards [h1, h'] with n hn4 ⟨hn, hn1⟩
  have hx0 : (0 : ℝ) ≤ n := by linarith
  have hnpos : (0 : ℝ) < n := by linarith
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg hn1
  refine ⟨(Real.le_log_iff_exp_le hnpos).2 hn4, ?_⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlog0,
    abs_of_nonneg (Real.rpow_nonneg hx0 _), one_mul] at hn
  calc (Real.log n) ^ 20 ≤ ((n : ℝ) ^ (((20 : ℕ) : ℝ)⁻¹)) ^ 20 := pow_le_pow_left₀ hlog0 hn 20
    _ = n := Real.rpow_inv_natCast_pow hx0 (by norm_num)

set_option maxHeartbeats 1000000 in
/-- **`TaoCore` holds** for `c = 10⁻³⁰` (Tao, end of Section 3). For all large `n`, under coverage
at `δ ∈ [1/(2n), taoBound c n)`, no pair carries rank-three mass `≥ m2/(5000 e)`: otherwise
`prop34_final` gives a set `K` of `≥ 2^l/(5000e)/(2(L+1))/2` indices with reduced relations
`a' vₖ = n' g`, which `card_K_le` (union bound, `K₁`/`K₂` split, sieve) counts below that. -/
theorem taoCore : TaoCore taoC := by
  classical
  unfold TaoCore
  filter_upwards [prop34_final taoC_pos, eventually_log_facts] with n hP ⟨hlam, h20⟩ v hinj hv
    δ hδlo hδhi hcov i j
  set lam := Real.log n with hlam_def
  set ell := Real.log lam with hell_def
  have hlam0 : 0 < lam := by linarith
  have hN : (4 : ℝ) ^ 20 ≤ n := le_trans (pow_le_pow_left₀ (by norm_num) hlam 20) h20
  have hn2 : 2 ≤ n := by
    by_contra h
    push Not at h
    have : (n : ℝ) ≤ 1 := by exact_mod_cast (show n ≤ 1 by omega)
    linarith
  have hn : 0 < n := by omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn2r : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hδ0 : 0 < δ := lt_of_lt_of_le (by positivity) hδlo
  have hell : 1 ≤ ell := by
    rw [hell_def, Real.le_log_iff_exp_le hlam0]
    linarith [Real.exp_one_lt_d9]
  have hell_lam : ell ≤ lam := Real.log_le_self hlam0.le
  have hlam_n : lam ≤ n := by
    have : lam ^ 1 ≤ lam ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith
  have hc0 := taoC_pos
  have hc1 : taoC ≤ 1 / 10 ^ 30 := le_rfl
  -- the upper bound on `e = 2nδ - 1`
  have heN : (2 * n * δ - 1) * n * ell ^ 2 ≤ 2 * taoC * lam := by
    have h := hδhi
    rw [taoBound] at h
    have hl2 : 0 < ell ^ 2 := by positivity
    have : 2 * (n : ℝ) * δ - 1 < 2 * taoC * lam / (n * ell ^ 2) := by
      have e1 : 2 * (n : ℝ) * (1 / (2 * n)) = 1 := by field_simp
      have e2 : 2 * (n : ℝ) * (taoC * lam / (n ^ 2 * ell ^ 2)) =
          2 * taoC * lam / (n * ell ^ 2) := by field_simp
      have := mul_lt_mul_of_pos_left h (by positivity : (0 : ℝ) < 2 * n)
      rw [mul_add, e1, e2] at this
      linarith
    rw [lt_div_iff₀ (by positivity)] at this
    linarith
  have hδ1 : δ < 1 / 2 := by
    have h1 : (2 * n * δ - 1) * n ≤ (2 * n * δ - 1) * n * ell ^ 2 ∨ 2 * n * δ - 1 < 0 := by
      rcases le_or_gt 0 (2 * n * δ - 1) with h | h
      · left
        have : 1 ≤ ell ^ 2 := by nlinarith
        have : 0 ≤ (2 * n * δ - 1) * n := by positivity
        nlinarith
      · right; exact h
    have h2 : 2 * taoC * lam < n := by
      have : 2 * taoC < 1 := by rw [taoC]; norm_num
      nlinarith
    have he1 : 2 * (n : ℝ) * δ - 1 < 1 := by
      rcases h1 with h1 | h1
      · have : (2 * n * δ - 1) * n < 1 * n := by nlinarith
        exact lt_of_mul_lt_mul_right this hnpos.le
      · linarith
    nlinarith
  by_contra hcon
  push Not at hcon
  rcases hδlo.lt_or_eq with hlt | heq
  swap
  · -- `δ = 1/(2n)`: `e = 0`, but `m2 ≥ δ²/4 > 0`
    have he0 : 2 * (n : ℝ) * δ - 1 = 0 := by rw [← heq]; field_simp; ring
    rw [he0] at hcon
    have hpos := bohr_lower_rank_two (v i) (v j) hδ0 (by linarith)
    have : m2 v δ i j ≤ 0 := by simpa using hcon
    unfold m2 at this
    nlinarith
  obtain ⟨g, hg, -, -, L, hL, l, hl, hcount⟩ := hP v hinj hv δ hlt hδhi i j hcon
  set e := 2 * (n : ℝ) * δ - 1 with he_def
  have he : 0 < e := by
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * n)).1 hlt; linarith
  set u : ℝ := 2 ^ l with hu_def
  -- the dyadic range
  have hLlam : (2 : ℝ) ^ L ≤ lam := by
    have : 20000 * taoC ≤ 1 / 2 := by rw [taoC]; norm_num
    nlinarith
  have hu1 : 1 ≤ u := one_le_pow₀ (by norm_num)
  have hulam : u ≤ lam := le_trans (pow_le_pow_right₀ (by norm_num) hl) hLlam
  have hΛell : (L : ℝ) + 1 ≤ 3 * ell := by
    have h1 : (L : ℝ) * Real.log 2 ≤ ell := by
      rw [← Real.log_pow, hell_def]
      exact Real.log_le_log (by positivity) (by exact_mod_cast hLlam)
    have h2 := Real.log_two_gt_d9
    have h3 : (0 : ℝ) ≤ L := by positivity
    nlinarith
  -- medium primes `(y, z]`
  set y : ℕ := ⌊lam⌋₊ ^ 10 with hy_def
  set z : ℕ := Nat.sqrt n with hz_def
  set A : ℕ := 8 * 2621440 * 2 ^ l with hA_def
  set X : ℕ := 48 * 2621440 * 2 ^ l * n with hX_def
  have hfl : lam / 2 ≤ (⌊lam⌋₊ : ℝ) := by
    have := Nat.sub_one_lt_floor lam; linarith
  have hfl4 : 4 ≤ ⌊lam⌋₊ := Nat.le_floor (by exact_mod_cast hlam)
  have hflpos : (0 : ℝ) < ⌊lam⌋₊ := by exact_mod_cast (show 0 < ⌊lam⌋₊ by omega)
  have hfle : (⌊lam⌋₊ : ℝ) ≤ lam := Nat.floor_le hlam0.le
  have hy2 : 2 ≤ y := by
    rw [hy_def]
    calc 2 ≤ 4 ^ 10 := by norm_num
      _ ≤ ⌊lam⌋₊ ^ 10 := Nat.pow_le_pow_left hfl4 10
  have hyz : y ≤ z := by
    rw [hz_def]
    apply Nat.le_sqrt'.2
    have : ((y ^ 2 : ℕ) : ℝ) ≤ n := by
      rw [hy_def]; push_cast
      calc ((⌊lam⌋₊ : ℝ) ^ 10) ^ 2 = (⌊lam⌋₊ : ℝ) ^ 20 := by ring
        _ ≤ lam ^ 20 := pow_le_pow_left₀ (by positivity) hfle 20
        _ ≤ n := h20
    exact_mod_cast this
  have hzn : z ≤ n := Nat.sqrt_le_self n
  have hzX : z ≤ X := by
    rw [hX_def]
    calc z ≤ n := hzn
      _ ≤ 48 * 2621440 * 2 ^ l * n := Nat.le_mul_of_pos_left n (by positivity)
  have hA1 : 1 ≤ A := Nat.one_le_iff_ne_zero.2 (by rw [hA_def]; positivity)
  have hz1 : 1 ≤ z := le_trans (by omega) hyz
  have hz2 : ((z : ℝ)) ^ 2 ≤ n := by exact_mod_cast Nat.sqrt_le' n
  have hlogz : lam / 4 ≤ Real.log z := by
    have hzpos : (0 : ℝ) < z := by exact_mod_cast hz1
    have h1 : (n : ℝ) < 4 * (z : ℝ) ^ 2 := by
      have h := Nat.lt_succ_sqrt' n
      have : ((n : ℕ) : ℝ) < ((Nat.sqrt n + 1) ^ 2 : ℕ) := by exact_mod_cast h
      push_cast at this
      have hz1r : (1 : ℝ) ≤ z := by exact_mod_cast hz1
      nlinarith
    have h2 : lam < Real.log 4 + 2 * Real.log z := by
      have := Real.log_lt_log hnpos h1
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at this
      push_cast at this; linarith
    have h4 : Real.log 4 < 2 := by
      have : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      rw [this]; linarith [Real.log_two_lt_d9]
    linarith
  have hlogy : Real.log (y : ℝ) ≤ 10 * ell := by
    rw [hy_def]; push_cast
    rw [Real.log_pow]; push_cast
    have := Real.log_le_log hflpos hfle
    linarith
  have hlogy0 : 0 ≤ Real.log (y : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ y))
  have hlogz0 : 0 < Real.log (z : ℝ) := lt_of_lt_of_le (by positivity) hlogz
  have hρ0 : 0 ≤ Real.log (y : ℝ) / Real.log z := div_nonneg hlogy0 hlogz0.le
  have hρ : Real.log (y : ℝ) / Real.log z * lam ≤ 40 * ell := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hlogz0]
    have : 0 ≤ ell := by linarith
    calc Real.log (y : ℝ) * lam ≤ 10 * ell * lam := mul_le_mul_of_nonneg_right hlogy hlam0.le
      _ = 40 * ell * (lam / 4) := by ring
      _ ≤ 40 * ell * Real.log z := by gcongr
  have hyl : lam ^ 10 ≤ 1024 * (y : ℝ) := by
    rw [hy_def]; push_cast
    have := pow_le_pow_left₀ (by positivity) hfl 10
    rw [div_pow] at this
    norm_num at this ⊢
    linarith
  -- the set `K` and its count
  set K := Finset.univ.filter fun k => ∃ a m : ℤ, 0 < a ∧ a ≤ 8 * 2621440 * 2 ^ l ∧
      IsCoprime a m ∧ a * v k = m * g ∧ (|m| : ℝ) ≤ 48 * 2621440 * 2 ^ l * n with hK_def
  have hK : ∀ k ∈ K, ∃ a m : ℤ, 0 < a ∧ a ≤ A ∧ IsCoprime a m ∧ a * v k = m * g ∧
      |m| ≤ X := by
    intro k hk
    obtain ⟨a, m, h1, h2, h3, h4, h5⟩ := (Finset.mem_filter.1 hk).2
    refine ⟨a, m, h1, by rw [hA_def]; push_cast; exact h2, h3, h4, ?_⟩
    have : ((|m| : ℤ) : ℝ) ≤ ((X : ℤ) : ℝ) := by
      rw [hX_def]; push_cast; linarith
    exact_mod_cast this
  have hΛ1 : (1 : ℝ) ≤ L + 1 := by
    have : (0 : ℝ) ≤ L := by positivity
    linarith
  have hcard := card_K_le hn v hv hδlo hδ1 hcov hg hA1 hy2 hyz hzX K hK
  have harith := final_arith (N := n) (y := y) (z := z) (Λ := (L : ℝ) + 1)
    (ρ := Real.log (y : ℝ) / Real.log z) (sc := sieveConst) hlam hell hell_lam h20 he heN hu1
    hulam hΛ1 hΛell hyl hρ0 hρ (by positivity) hz2 sieveConst_le
  have hAc : ((A : ℕ) : ℝ) = 8 * 2621440 * u := by rw [hA_def, hu_def]; push_cast; ring
  have hXc : ((X : ℕ) : ℝ) = 48 * 2621440 * u * n := by rw [hX_def, hu_def]; push_cast; ring
  rw [hAc, hXc] at hcard
  linarith only [hcount, hcard, harith]

end Tao2017

open Tao2017 in
/--
**Theorem 1.2 of arXiv:1701.02048v4 (Tao, 2017)**, the upstream statement
`lonely_runner_conjecture.variants.tao_2017` verbatim, with no hypotheses: `TaoCore` is
discharged by `Tao2017.taoCore` (with `c = 10⁻³⁰`).
-/
theorem lonely_runner_conjecture.variants.tao_2017 :
    ∃ c : ℝ, 0 < c ∧
      (∀ᶠ n : ℕ in Filter.atTop,
        deltaGap n ≥
          ((1 : ℝ) / (2 * (n : ℝ))
            + c * Real.log (n : ℝ) /
                ((n : ℝ) ^ 2 * (Real.log (Real.log (n : ℝ))) ^ 2))) := by
  exact lonely_runner_conjecture.variants.tao_2017_of_taoCore taoC_pos taoCore

end LonelyRunnerConjecture
