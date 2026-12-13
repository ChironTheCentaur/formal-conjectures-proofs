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

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Multiset.Sum
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Erdős Problem 940 — Sums of at most two 2-powerful numbers

Proof of Baker and Brüdern [BaBr94]: the set of natural numbers expressible as the sum of at most
two 2-powerful (squarefull) numbers has natural density `0`.

The proof decomposes every positive 2-powerful number as `a^2 * b^3` (`a, b ≥ 1`):
1. The tail with `b₁ > Y` or `b₂ > Y` contributes at most `(12 / √Y) * N` integers below `N`
   via the elementary telescoping bound `b^{-3/2} ≤ 2 (1/√(b-1) - 1/√b)`.
2. For each fixed pair `(b₁, b₂) ∈ [1, Y]^2`, every prime `p ≡ -1 (mod 8 * b₁ * b₂)` has
   Jacobi symbol `J(-b₁ * b₂ | p) = -1` (by Jacobi quadratic reciprocity), forcing `p ∣ n → p^2 ∣ n`
   for every `n = a₁^2 * b₁^3 + a₂^2 * b₂^3`.
3. By the prime number theorem in arithmetic progressions (`tendsto_card_prime_modEq_mul_log_div_atTop`),
   the reciprocals of primes `p ≡ -1 (mod 8 * b₁ * b₂)` diverge; taking a finite set `P` of such
   primes with `∏_{p ∈ P} (1 - (p - 1) / p^2) < δ` and applying CRT mod `∏_{p ∈ P} p^2` yields
   upper density `< δ` for each binary quadratic form `a₁^2 * b₁^3 + a₂^2 * b₂^3`.

*References:*
- [BaBr94] Baker, R. C. and Brüdern, J., *On sums of two squarefull numbers*, Math. Proc.
  Cambridge Philos. Soc. 116 (1994), 1–5.
-/

@[expose] public section

open Filter
open scoped Topology Finset

namespace Nat

/-- A natural number `n` is `k`-full (or `k`-powerful) if `p ^ k ∣ n` for every prime factor `p` of `n`. -/
def Full (k : ℕ) (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p ^ k ∣ n

end Nat

namespace Set

/-- The partial density of `S` relative to `A` below `b`. -/
@[inline]
noncomputable abbrev partialDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : ℝ :=
  ((S ∩ A) ∩ Iio b).ncard / (A ∩ Iio b).ncard

/-- `S` has natural density `α` relative to `A`. -/
def HasDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (α : ℝ) (A : Set β := Set.univ) : Prop :=
  Tendsto (fun (b : β) => S.partialDensity A b) atTop (𝓝 α)

end Set

namespace Erdos940

/-- Every 2-powerful natural number is either `0` or of the form `a ^ 2 * b ^ 3` with `a, b ≥ 1`. -/
private lemma powerful_eq_sq_mul_cube (s : ℕ) (hs : (2).Full s) :
    s = 0 ∨ ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ s = a ^ 2 * b ^ 3 := by
  induction s using Nat.strong_induction_on with
  | h n ih =>
    by_cases h0 : n = 0
    · exact Or.inl h0
    · right
      by_cases h1 : n = 1
      · exact ⟨1, 1, le_rfl, le_rfl, by rw [h1]; norm_num⟩
      · set p := n.minFac
        have hp : p.Prime := Nat.minFac_prime h1
        have hp_dvd : p ∣ n := Nat.minFac_dvd n
        set e := n.factorization p
        have he2 : 2 ≤ e := by
          have hp2 : p ^ 2 ∣ n := hs p (Nat.mem_primeFactors.mpr ⟨hp, hp_dvd, h0⟩)
          exact (hp.pow_dvd_iff_le_factorization h0).mp hp2
        set r := n / p ^ e
        have hpe_dvd : p ^ e ∣ n := Nat.ordProj_dvd n p
        have hn_eq : p ^ e * r = n := Nat.mul_div_cancel' hpe_dvd
        have hr_ne0 : r ≠ 0 := by
          intro hr0; rw [hr0, mul_zero] at hn_eq; exact h0 hn_eq.symm
        have hr_lt : r < n := by
          have hpe_gt1 : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
          have hr_pos : 0 < r := Nat.pos_of_ne_zero hr_ne0
          nlinarith
        have hcop : Nat.Coprime (p ^ e) r := by
          apply Nat.Coprime.pow_left
          rw [hp.coprime_iff_not_dvd]
          intro hpr
          have hpow : p ^ (e + 1) ∣ n := by
            rw [← hn_eq, pow_succ]; rcases hpr with ⟨t, ht⟩; exact ⟨t, by rw [ht]; ring⟩
          have := (hp.pow_dvd_iff_le_factorization h0).mp hpow
          omega
        have hr_full : (2).Full r := by
          intro q hq
          have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
          have hqr : q ∣ r := Nat.dvd_of_mem_primeFactors hq
          have hqn : q ∣ n := hqr.trans ⟨p ^ e, by linarith⟩
          have hq2n : q ^ 2 ∣ n := hs q (Nat.mem_primeFactors.mpr ⟨hqp, hqn, h0⟩)
          have hcop_q : Nat.Coprime (q ^ 2) (p ^ e) := by
            apply Nat.Coprime.pow_left
            apply Nat.Coprime.pow_right
            rw [hqp.coprime_iff_not_dvd]
            intro hqp_dvd
            have heq := (Nat.prime_dvd_prime_iff_eq hqp hp).mp hqp_dvd
            subst heq
            have : p ∣ Nat.gcd (p ^ e) r := Nat.dvd_gcd (dvd_pow_self p (by omega)) hqr
            rw [hcop.gcd_eq_one] at this
            exact hp.not_dvd_one this
          rw [← hn_eq] at hq2n
          exact hcop_q.dvd_of_dvd_mul_left hq2n
        rcases ih r hr_lt hr_full with hr0 | ⟨a', b', ha', hb', hr_eq⟩
        · exact absurd hr0 hr_ne0
        · by_cases hev : e % 2 = 0
          · refine ⟨p ^ (e / 2) * a', b', mul_pos (pow_pos hp.pos _) ha', hb', ?_⟩
            have h2e : 2 * (e / 2) = e := by omega
            calc n = p ^ e * r := hn_eq.symm
              _ = p ^ (2 * (e / 2)) * (a' ^ 2 * b' ^ 3) := by rw [h2e, hr_eq]
              _ = (p ^ (e / 2) * a') ^ 2 * b' ^ 3 := by rw [mul_comm 2 (e / 2), pow_mul]; ring
          · refine ⟨p ^ ((e - 3) / 2) * a', p * b',
              mul_pos (pow_pos hp.pos _) ha', mul_pos hp.pos hb', ?_⟩
            have h3e : 2 * ((e - 3) / 2) + 3 = e := by omega
            calc n = p ^ e * r := hn_eq.symm
              _ = p ^ (2 * ((e - 3) / 2) + 3) * (a' ^ 2 * b' ^ 3) := by rw [h3e, hr_eq]
              _ = (p ^ ((e - 3) / 2)) ^ 2 * p ^ 3 * (a' ^ 2 * b' ^ 3) := by
                  rw [pow_add, mul_comm 2 ((e - 3) / 2), pow_mul]
              _ = (p ^ ((e - 3) / 2) * a') ^ 2 * (p * b') ^ 3 := by ring

/-- Telescoping bound: for `b ≥ 2`, `1 / (b * √b) ≤ 2 * (1 / √(b - 1) - 1 / √b)`. -/
private lemma inv_mul_sqrt_le_telescoping {b : ℕ} (hb : 2 ≤ b) :
    1 / ((b : ℝ) * Real.sqrt b) ≤
      2 * (1 / Real.sqrt ((b - 1 : ℕ) : ℝ) - 1 / Real.sqrt (b : ℝ)) := by
  set x : ℝ := Real.sqrt ((b - 1 : ℕ) : ℝ)
  set y : ℝ := Real.sqrt (b : ℝ)
  have hx_pos : 0 < x := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < b - 1))
  have hy_pos : 0 < y := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < b))
  have hx2 : x ^ 2 = (b : ℝ) - 1 := by
    rw [Real.sq_sqrt (by positivity), Nat.cast_sub (by omega), Nat.cast_one]
  have hy2 : y ^ 2 = (b : ℝ) := Real.sq_sqrt (by positivity)
  have hxy : x < y := by nlinarith
  have hdiff : (y - x) * (y + x) = 1 := by nlinarith
  have h1 : 1 / x - 1 / y = (y - x) / (x * y) := by field_simp
  rw [h1]
  have hden1 : 0 < (b : ℝ) * y := mul_pos (by positivity) hy_pos
  have hden2 : 0 < x * y := mul_pos hx_pos hy_pos
  rw [mul_div_assoc', div_le_div_iff₀ hden1 hden2]
  have hmul : (y - x) * (y + x) * (b : ℝ) * y = (b : ℝ) * y := by rw [hdiff, one_mul]
  -- Goal: `1 * (x * y) ≤ 2 * (y - x) * (b * y)` i.e. `x * y * (y + x) ≤ 2 * b * y = 2 * y ^ 3`!
  have hineq : x * y * (y + x) ≤ 2 * (b : ℝ) * y := by
    have : x * (y + x) ≤ 2 * y ^ 2 := by nlinarith
    nlinarith
  nlinarith

/-- Upper bound on the number of pairs `(a, b)` with `a ≥ 1`, `b > Y`, `a ^ 2 * b ^ 3 < N`. -/
private lemma card_powerful_pairs_tail (Y N : ℕ) (hY : 1 ≤ Y) :
    (((Finset.Icc 1 N ×ˢ Finset.Icc (Y + 1) N).filter
      fun p => p.1 ^ 2 * p.2 ^ 3 < N).card : ℝ) ≤ (2 / Real.sqrt (Y : ℝ)) * Real.sqrt (N : ℝ) := by
  -- Express as a sum over `b ∈ Icc (Y + 1) N` of the number of valid `a ∈ Icc 1 N`.
  have hcard_eq : ((Finset.Icc 1 N ×ˢ Finset.Icc (Y + 1) N).filter
      fun p => p.1 ^ 2 * p.2 ^ 3 < N).card =
      ∑ b ∈ Finset.Icc (Y + 1) N, ((Finset.Icc 1 N).filter fun a => a ^ 2 * b ^ 3 < N).card := by
    rw [Finset.card_filter, Finset.sum_product_right]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.card_filter]
  rw [hcard_eq, Nat.cast_sum]
  have hterm : ∀ b ∈ Finset.Icc (Y + 1) N,
      (((Finset.Icc 1 N).filter fun a => a ^ 2 * b ^ 3 < N).card : ℝ) ≤
        Real.sqrt (N : ℝ) * (1 / ((b : ℝ) * Real.sqrt (b : ℝ))) := by
    intro b hb
    have hb1 : 1 ≤ b := by have := (Finset.mem_Icc.mp hb).1; omega
    set k := ((Finset.Icc 1 N).filter fun a => a ^ 2 * b ^ 3 < N).card
    have hk_le : ∀ a ∈ (Finset.Icc 1 N).filter fun a => a ^ 2 * b ^ 3 < N,
        (a : ℝ) ≤ Real.sqrt (N : ℝ) / ((b : ℝ) * Real.sqrt (b : ℝ)) := by
      intro a ha
      have ha' := (Finset.mem_filter.mp ha).2
      have haR : (a : ℝ) ^ 2 * (b : ℝ) ^ 3 ≤ (N : ℝ) := by exact_mod_cast ha'.le
      have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
      have hsq_b : ((b : ℝ) * Real.sqrt (b : ℝ)) ^ 2 = (b : ℝ) ^ 3 := by
        rw [mul_pow, Real.sq_sqrt hb_pos.le]; ring
      have hsq : ((a : ℝ) * ((b : ℝ) * Real.sqrt (b : ℝ))) ^ 2 ≤ (Real.sqrt (N : ℝ)) ^ 2 := by
        rw [mul_pow, hsq_b, Real.sq_sqrt (Nat.cast_nonneg N)]
        exact haR
      have hle : (a : ℝ) * ((b : ℝ) * Real.sqrt (b : ℝ)) ≤ Real.sqrt (N : ℝ) := by
        have hnn1 : 0 ≤ (a : ℝ) * ((b : ℝ) * Real.sqrt (b : ℝ)) := by positivity
        have hnn2 : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
        nlinarith
      rw [le_div_iff₀ (by positivity)]
      exact hle
    have hsub : ((Finset.Icc 1 N).filter fun a => a ^ 2 * b ^ 3 < N) ⊆
        Finset.Icc 1 ⌊Real.sqrt (N : ℝ) / ((b : ℝ) * Real.sqrt (b : ℝ))⌋₊ := by
      intro a ha
      have ha1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
      exact Finset.mem_Icc.mpr ⟨ha1, Nat.le_floor (hk_le a ha)⟩
    have hcard_le : (k : ℝ) ≤ ⌊Real.sqrt (N : ℝ) / ((b : ℝ) * Real.sqrt (b : ℝ))⌋₊ := by
      have := Finset.card_le_card hsub
      rw [Nat.card_Icc] at this
      exact_mod_cast (by omega : k ≤ ⌊Real.sqrt (N : ℝ) / ((b : ℝ) * Real.sqrt (b : ℝ))⌋₊)
    have hfl : (⌊Real.sqrt (N : ℝ) / ((b : ℝ) * Real.sqrt (b : ℝ))⌋₊ : ℝ) ≤
        Real.sqrt (N : ℝ) / ((b : ℝ) * Real.sqrt (b : ℝ)) :=
      Nat.floor_le (by positivity)
    calc (k : ℝ) ≤ Real.sqrt (N : ℝ) / ((b : ℝ) * Real.sqrt (b : ℝ)) := le_trans hcard_le hfl
      _ = Real.sqrt (N : ℝ) * (1 / ((b : ℝ) * Real.sqrt (b : ℝ))) := by ring
  have hsum1 := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum] at hsum1
  -- Telescoping sum over `Icc (Y + 1) N`:
  have htele : ∑ b ∈ Finset.Icc (Y + 1) N, (1 / ((b : ℝ) * Real.sqrt (b : ℝ))) ≤
      2 / Real.sqrt (Y : ℝ) := by
    have hle : ∑ b ∈ Finset.Icc (Y + 1) N, (1 / ((b : ℝ) * Real.sqrt (b : ℝ))) ≤
        ∑ b ∈ Finset.Icc (Y + 1) N,
          2 * (1 / Real.sqrt ((b - 1 : ℕ) : ℝ) - 1 / Real.sqrt (b : ℝ)) :=
      Finset.sum_le_sum fun b hb =>
        inv_mul_sqrt_le_telescoping (by have := (Finset.mem_Icc.mp hb).1; omega)
    rw [← Finset.mul_sum] at hle
    have hcancel : ∀ M : ℕ,
        ∑ b ∈ Finset.Icc (Y + 1) M,
          (1 / Real.sqrt ((b - 1 : ℕ) : ℝ) - 1 / Real.sqrt (b : ℝ)) ≤
            1 / Real.sqrt (Y : ℝ) := by
      intro M
      induction M with
      | zero =>
        have hemp : Finset.Icc (Y + 1) 0 = ∅ := by
          ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
        rw [hemp, Finset.sum_empty]; positivity
      | succ M ih =>
        by_cases hM : M < Y
        · have hemp : Finset.Icc (Y + 1) (M + 1) = ∅ := by
            ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
          rw [hemp, Finset.sum_empty]; positivity
        · by_cases hMY : M = Y
          · subst hMY
            have hsing : Finset.Icc (M + 1) (M + 1) = {M + 1} := Finset.Icc_self _
            rw [hsing, Finset.sum_singleton]
            simp only [Nat.add_sub_cancel]
            have : 0 ≤ 1 / Real.sqrt ((M + 1 : ℕ) : ℝ) := by positivity
            linarith
          · have hgt : Y + 1 ≤ M := by omega
            have hsplit : Finset.Icc (Y + 1) (M + 1) = insert (M + 1) (Finset.Icc (Y + 1) M) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hsplit, Finset.sum_insert (by simp)]
            -- Even simpler: prove exact telescoping equality `= 1 / √Y - 1 / √M` for `Y ≤ M`!
            have hexact : ∀ m : ℕ, Y ≤ m →
                ∑ b ∈ Finset.Icc (Y + 1) m,
                  (1 / Real.sqrt ((b - 1 : ℕ) : ℝ) - 1 / Real.sqrt (b : ℝ)) =
                  1 / Real.sqrt (Y : ℝ) - 1 / Real.sqrt (m : ℝ) := by
              intro m hm
              induction m, hm using Nat.le_induction with
              | base =>
                have hemp : Finset.Icc (Y + 1) Y = ∅ := by
                  ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
                rw [hemp, Finset.sum_empty, sub_self]
              | succ m hm ih' =>
                have hsp : Finset.Icc (Y + 1) (m + 1) = insert (m + 1) (Finset.Icc (Y + 1) m) := by
                  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                rw [hsp, Finset.sum_insert (by simp), ih']
                simp only [Nat.add_sub_cancel]
                ring
            rw [hexact M (by omega)]
            simp only [Nat.add_sub_cancel]
            have : 0 ≤ 1 / Real.sqrt ((M + 1 : ℕ) : ℝ) := by positivity
            linarith
    have hN := hcancel N
    calc ∑ b ∈ Finset.Icc (Y + 1) N, (1 / ((b : ℝ) * Real.sqrt (b : ℝ)))
        ≤ 2 * ∑ b ∈ Finset.Icc (Y + 1) N,
            (1 / Real.sqrt ((b - 1 : ℕ) : ℝ) - 1 / Real.sqrt (b : ℝ)) := hle
      _ ≤ 2 * (1 / Real.sqrt (Y : ℝ)) := by linarith
      _ = 2 / Real.sqrt (Y : ℝ) := by ring
  have hsqrtN_nn : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
  calc ∑ b ∈ Finset.Icc (Y + 1) N, (((Finset.Icc 1 N).filter fun a => a ^ 2 * b ^ 3 < N).card : ℝ)
      ≤ Real.sqrt (N : ℝ) * ∑ b ∈ Finset.Icc (Y + 1) N, (1 / ((b : ℝ) * Real.sqrt (b : ℝ))) := hsum1
    _ ≤ Real.sqrt (N : ℝ) * (2 / Real.sqrt (Y : ℝ)) := mul_le_mul_of_nonneg_left htele hsqrtN_nn
    _ = (2 / Real.sqrt (Y : ℝ)) * Real.sqrt (N : ℝ) := by ring

/-- Upper bound on all positive 2-powerful numbers `< N`: at most `3 * √N`. -/
private lemma card_pos_powerful_le (N : ℕ) :
    (((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter
      fun p => p.1 ^ 2 * p.2 ^ 3 < N).card : ℝ) ≤ 3 * Real.sqrt (N : ℝ) := by
  have hpart : Finset.Icc 1 N =
      (if 1 ≤ N then {1} else ∅) ∪ Finset.Icc 2 N := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]
    split_ifs <;> simp <;> omega
  by_cases hN0 : N = 0
  · subst hN0; simp
  · have hN1 : 1 ≤ N := by omega
    have hsplit : ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p => p.1 ^ 2 * p.2 ^ 3 < N) =
        ((Finset.Icc 1 N ×ˢ {1}).filter fun p => p.1 ^ 2 * p.2 ^ 3 < N) ∪
        ((Finset.Icc 1 N ×ˢ Finset.Icc 2 N).filter fun p => p.1 ^ 2 * p.2 ^ 3 < N) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union, Finset.mem_Icc,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨⟨ha1, haN⟩, ⟨hb1, hbN⟩⟩, hlt⟩
        by_cases hb : b = 1
        · left; exact ⟨⟨⟨ha1, haN⟩, hb⟩, hlt⟩
        · right; exact ⟨⟨⟨ha1, haN⟩, ⟨by omega, hbN⟩⟩, hlt⟩
      · rintro (⟨⟨⟨ha1, haN⟩, rfl⟩, hlt⟩ | ⟨⟨⟨ha1, haN⟩, ⟨hb2, hbN⟩⟩, hlt⟩)
        · exact ⟨⟨⟨ha1, haN⟩, ⟨le_rfl, hN1⟩⟩, hlt⟩
        · exact ⟨⟨⟨ha1, haN⟩, ⟨by omega, hbN⟩⟩, hlt⟩
    have hle_union : (((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter
        fun p => p.1 ^ 2 * p.2 ^ 3 < N).card : ℝ) ≤
        (((Finset.Icc 1 N ×ˢ {1}).filter fun p => p.1 ^ 2 * p.2 ^ 3 < N).card : ℝ) +
        (((Finset.Icc 1 N ×ˢ Finset.Icc 2 N).filter fun p => p.1 ^ 2 * p.2 ^ 3 < N).card : ℝ) := by
      rw [hsplit]
      exact_mod_cast Finset.card_union_le _ _
    have h1 : (((Finset.Icc 1 N ×ˢ {1}).filter fun p => p.1 ^ 2 * p.2 ^ 3 < N).card : ℝ) ≤
        Real.sqrt (N : ℝ) := by
      have hsub : ((Finset.Icc 1 N ×ˢ {1}).filter fun p => p.1 ^ 2 * p.2 ^ 3 < N) ⊆
          (Finset.Icc 1 ⌊Real.sqrt (N : ℝ)⌋₊) ×ˢ {1} := by
        intro ⟨a, b⟩ h
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
          Finset.mem_singleton] at h ⊢
        obtain ⟨⟨⟨ha1, _⟩, rfl⟩, hlt⟩ := h
        refine ⟨⟨ha1, Nat.le_floor ?_⟩, rfl⟩
        have hsq : (a : ℝ) ^ 2 ≤ (Real.sqrt (N : ℝ)) ^ 2 := by
          rw [Real.sq_sqrt (Nat.cast_nonneg N)]
          have : a ^ 2 ≤ N := by nlinarith
          exact_mod_cast this
        nlinarith [Real.sqrt_nonneg (N : ℝ)]
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_product, Finset.card_singleton, mul_one, Nat.card_Icc] at hcard
      have hfl : (⌊Real.sqrt (N : ℝ)⌋₊ : ℝ) ≤ Real.sqrt (N : ℝ) := Nat.floor_le (by positivity)
      have hle' : ((((Finset.Icc (1 : ℕ) N ×ˢ ({1} : Finset ℕ)).filter fun p => p.1 ^ 2 * p.2 ^ 3 < N).card : ℕ) : ℝ) ≤
          (⌊Real.sqrt (N : ℝ)⌋₊ : ℝ) := by
        exact_mod_cast (by omega : ((Finset.Icc (1 : ℕ) N ×ˢ ({1} : Finset ℕ)).filter fun p => p.1 ^ 2 * p.2 ^ 3 < N).card ≤ ⌊Real.sqrt (N : ℝ)⌋₊)
      linarith
    have h2 := card_powerful_pairs_tail 1 N le_rfl
    simp only [Nat.cast_one, Real.sqrt_one, div_one] at h2
    linarith

/-- Jacobi quadratic reciprocity key lemma: for any `d ≥ 1` and any prime `p` with
`p ≡ 8 * d - 1 [MOD 8 * d]`, `-d` is a quadratic nonresidue mod `p`. -/
private lemma not_isSquare_neg_of_modEq {d p : ℕ} (hd : 1 ≤ d) (hp : p.Prime)
    (hmod : p ≡ 8 * d - 1 [MOD 8 * d]) : ¬ IsSquare (-(d : ZMod p)) := by
  have : Fact p.Prime := ⟨hp⟩
  -- `p + 1` is divisible by `8 * d`, so `p % 8 = 7`, `p % 4 = 3`, `p` is odd.
  have hp_mod_8d : p % (8 * d) = 8 * d - 1 := by
    rw [Nat.ModEq] at hmod
    rw [hmod, Nat.mod_eq_of_lt (by omega)]
  have h8d_dvd : 8 * d ∣ p + 1 := by
    have hdiv := Nat.div_add_mod p (8 * d)
    rw [hp_mod_8d] at hdiv
    refine ⟨p / (8 * d) + 1, ?_⟩
    have h8d_pos : 1 ≤ 8 * d := by omega
    linarith [Nat.sub_add_cancel h8d_pos]
  have hp8 : p % 8 = 7 := by
    rcases h8d_dvd with ⟨t, ht⟩
    have h8 : 8 ∣ p + 1 := ⟨d * t, by linarith⟩
    rcases h8 with ⟨u, hu⟩
    omega
  have hp4 : p % 4 = 3 := by omega
  have hp_odd : Odd p := ⟨p / 2, by omega⟩
  -- Write `d = 2 ^ e * m` with `m` odd.
  set e := d.factorization 2
  set m := d / 2 ^ e
  have hd_eq : 2 ^ e * m = d := Nat.mul_div_cancel' (Nat.ordProj_dvd d 2)
  have hm_odd : Odd m := by
    by_contra hev
    have h2m : 2 ∣ m := Nat.dvd_of_mod_eq_zero (Nat.even_iff.mp (Nat.not_odd_iff_even.mp hev))
    have hpow : 2 ^ (e + 1) ∣ d := by
      rw [← hd_eq, pow_succ]; rcases h2m with ⟨t, ht⟩; exact ⟨t, by rw [ht]; ring⟩
    have := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp hpow
    omega
  have hm_dvd_p1 : m ∣ p + 1 := by
    have hm_dvd_d : m ∣ d := ⟨2 ^ e, by linarith⟩
    exact (hm_dvd_d.trans (dvd_mul_left d 8)).trans h8d_dvd
  -- Compute `J(-d | p) = -1`.
  have hjac : jacobiSym (-(d : ℤ)) p = -1 := by
    have hneg : (-(d : ℤ)) = (-1 : ℤ) * ((2 : ℤ) ^ e * (m : ℤ)) := by
      rw [← hd_eq]; push_cast; ring
    rw [hneg, jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.pow_left]
    have hJneg1 : jacobiSym (-1) p = -1 := by
      rw [jacobiSym.at_neg_one hp_odd, ZMod.χ₄_nat_three_mod_four hp4]
    have hJ2 : jacobiSym 2 p = 1 := by
      rw [jacobiSym.at_two hp_odd, ZMod.χ₈_nat_mod_eight, hp8]; decide
    have hJm : jacobiSym (m : ℤ) p = 1 := by
      -- Since `p % 4 = 3` and `m` is odd, by Jacobi reciprocity:
      -- if `m % 4 = 1`: `J(m | p) = J(p | m) = J(-1 | m) = 1`;
      -- if `m % 4 = 3`: `J(m | p) = -J(p | m) = -J(-1 | m) = -(-1) = 1`!
      have hp_mod_m : ((p : ℤ) % (m : ℤ)) = ((-1 : ℤ) % (m : ℤ)) := by
        rw [← Int.ModEq]
        rw [Int.modEq_iff_dvd]
        rcases hm_dvd_p1 with ⟨t, ht⟩
        refine ⟨-(t : ℤ), ?_⟩
        have hZ : (p : ℤ) + 1 = (m : ℤ) * (t : ℤ) := by exact_mod_cast ht
        linarith
      have hJpm : jacobiSym (p : ℤ) m = jacobiSym (-1) m := jacobiSym.mod_left' hp_mod_m
      have hm4 : m % 4 = 1 ∨ m % 4 = 3 := by rcases hm_odd with ⟨j, hj⟩; omega
      rcases hm4 with hm4_1 | hm4_3
      · rw [jacobiSym.quadratic_reciprocity_one_mod_four hm4_1 hp_odd, hJpm,
          jacobiSym.at_neg_one hm_odd, ZMod.χ₄_nat_one_mod_four hm4_1]
      · rw [jacobiSym.quadratic_reciprocity_three_mod_four hm4_3 hp4, hJpm,
          jacobiSym.at_neg_one hm_odd, ZMod.χ₄_nat_three_mod_four hm4_3]
        norm_num
    rw [hJneg1, hJ2, one_pow, hJm]
    norm_num
  have hleg : legendreSym p (-(d : ℤ)) = -1 := by
    rw [jacobiSym.legendreSym.to_jacobiSym, hjac]
  intro hsq
  have hne : ¬ (legendreSym p (-(d : ℤ)) = -1) := by
    rw [legendreSym.eq_neg_one_iff]
    push Not
    simpa using hsq
  exact hne hleg

/-- Inert-prime divisibility: for `b₁, b₂ ≥ 1` and any prime `p ≡ 8 * b₁ * b₂ - 1 [MOD 8 * b₁ * b₂]`,
if `p ∣ a₁ ^ 2 * b₁ ^ 3 + a₂ ^ 2 * b₂ ^ 3` then `p ^ 2 ∣ a₁ ^ 2 * b₁ ^ 3 + a₂ ^ 2 * b₂ ^ 3`. -/
private lemma inert_prime_sq_dvd {b₁ b₂ a₁ a₂ p : ℕ} (hb₁ : 1 ≤ b₁) (hb₂ : 1 ≤ b₂)
    (hp : p.Prime) (hmod : p ≡ 8 * (b₁ * b₂) - 1 [MOD 8 * (b₁ * b₂)])
    (hdvd : p ∣ a₁ ^ 2 * b₁ ^ 3 + a₂ ^ 2 * b₂ ^ 3) :
    p ^ 2 ∣ a₁ ^ 2 * b₁ ^ 3 + a₂ ^ 2 * b₂ ^ 3 := by
  have : Fact p.Prime := ⟨hp⟩
  have hd1 : 1 ≤ b₁ * b₂ := Nat.succ_le_of_lt (mul_pos hb₁ hb₂)
  have hnsq := not_isSquare_neg_of_modEq hd1 hp hmod
  -- `p ∤ b₁` and `p ∤ b₂` since `8 * b₁ * b₂ ∣ p + 1`.
  have hp_mod : p % (8 * (b₁ * b₂)) = 8 * (b₁ * b₂) - 1 := by
    rw [Nat.ModEq] at hmod; rw [hmod, Nat.mod_eq_of_lt (by omega)]
  have h8d_dvd : 8 * (b₁ * b₂) ∣ p + 1 := by
    have hdiv := Nat.div_add_mod p (8 * (b₁ * b₂))
    rw [hp_mod] at hdiv
    have h8d_pos : 1 ≤ 8 * (b₁ * b₂) := by omega
    exact ⟨p / (8 * (b₁ * b₂)) + 1, by linarith [Nat.sub_add_cancel h8d_pos]⟩
  have hp_ndvd_b₁ : ¬ p ∣ b₁ := by
    intro h
    have hp_dvd_p1 : p ∣ p + 1 := (h.trans (dvd_mul_right b₁ b₂)).trans ((dvd_mul_left _ 8).trans h8d_dvd)
    have : p ∣ 1 := (Nat.dvd_add_right (dvd_refl p)).mp hp_dvd_p1
    exact hp.not_dvd_one this
  have hp_ndvd_b₂ : ¬ p ∣ b₂ := by
    intro h
    have hp_dvd_p1 : p ∣ p + 1 := (h.trans (dvd_mul_left b₂ b₁)).trans ((dvd_mul_left _ 8).trans h8d_dvd)
    have : p ∣ 1 := (Nat.dvd_add_right (dvd_refl p)).mp hp_dvd_p1
    exact hp.not_dvd_one this
  -- In `ZMod p`, `(b₁ ^ 2 * a₁) ^ 2 = -(b₁ * b₂) * (b₂ * a₂) ^ 2`.
  have hzero : ((a₁ ^ 2 * b₁ ^ 3 + a₂ ^ 2 * b₂ ^ 3 : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
  push_cast at hzero
  have hrel : ((b₁ : ZMod p) ^ 2 * (a₁ : ZMod p)) ^ 2 =
      -(((b₁ * b₂ : ℕ) : ZMod p)) * ((b₂ : ZMod p) * (a₂ : ZMod p)) ^ 2 := by
    push_cast
    have hmul := congr_arg ((b₁ : ZMod p) * ·) hzero
    rw [mul_zero] at hmul
    linear_combination hmul
  have ha2_zero : (a₂ : ZMod p) = 0 := by
    by_contra ha2_ne
    have hb2_ne : (b₂ : ZMod p) ≠ 0 := fun h => hp_ndvd_b₂ ((ZMod.natCast_eq_zero_iff b₂ p).mp h)
    have hprod_ne : (b₂ : ZMod p) * (a₂ : ZMod p) ≠ 0 := mul_ne_zero hb2_ne ha2_ne
    apply hnsq
    refine ⟨((b₁ : ZMod p) ^ 2 * (a₁ : ZMod p)) * ((b₂ : ZMod p) * (a₂ : ZMod p))⁻¹, ?_⟩
    rw [← sq, mul_pow, inv_pow, hrel]
    have hsq_ne : ((b₂ : ZMod p) * (a₂ : ZMod p)) ^ 2 ≠ 0 := pow_ne_zero 2 hprod_ne
    rw [mul_assoc, mul_inv_cancel₀ hsq_ne, mul_one]
  have hp_a₂ : p ∣ a₂ := (ZMod.natCast_eq_zero_iff a₂ p).mp ha2_zero
  have ha1_zero : (a₁ : ZMod p) = 0 := by
    rw [ha2_zero, zero_pow (by norm_num), zero_mul, add_zero] at hzero
    have hb1_ne : (b₁ : ZMod p) ≠ 0 := fun h => hp_ndvd_b₁ ((ZMod.natCast_eq_zero_iff b₁ p).mp h)
    rcases mul_eq_zero.mp hzero with h | h
    · exact eq_zero_of_pow_eq_zero h
    · exact absurd (eq_zero_of_pow_eq_zero h) hb1_ne
  have hp_a₁ : p ∣ a₁ := (ZMod.natCast_eq_zero_iff a₁ p).mp ha1_zero
  rcases hp_a₁ with ⟨u, rfl⟩
  rcases hp_a₂ with ⟨v, rfl⟩
  refine ⟨u ^ 2 * b₁ ^ 3 + v ^ 2 * b₂ ^ 3, ?_⟩
  ring

open ArithmeticFunction.vonMangoldt in
/-- **Dirichlet, `Σ 1/p` form:** The primes in an invertible residue class modulo `q` have
divergent reciprocal sum, derived from Mathlib's `LSeries_residueClass_lower_bound`. -/
private theorem not_summable_prime_inv_residueClass {q : ℕ} [NeZero q] {a : ZMod q}
    (ha : IsUnit a) :
    ¬ Summable (fun n : ℕ => if n.Prime ∧ (n : ZMod q) = a then (1 : ℝ) / n else 0) := by
  intro hf
  set f : ℕ → ℝ := fun n => if n.Prime ∧ (n : ZMod q) = a then (1 : ℝ) / n else 0 with hfdef
  have hf0 : ∀ n, 0 ≤ f n := fun n => by simp only [hfdef]; split_ifs <;> positivity
  have hφ : (0 : ℝ) < (q.totient : ℝ)⁻¹ :=
    inv_pos.mpr (by exact_mod_cast q.totient.pos_of_neZero)
  obtain ⟨P, hP⟩ : ∃ P : ℕ, ∑' k, f (k + P) < (q.totient : ℝ)⁻¹ / 2 :=
    ((tendsto_sum_nat_add f).eventually (gt_mem_nhds (half_pos hφ))).exists
  set t := ∑' k, f (k + P) with ht
  have ht0 : 0 ≤ t := tsum_nonneg fun k => hf0 _
  set g : ℕ → ℝ := fun n => if P ≤ n then f n else 0 with hg
  have hg0 : ∀ n, 0 ≤ g n := fun n => by simp only [hg]; split_ifs <;> simp [hf0]
  have hgs : Summable g :=
    hf.of_nonneg_of_le hg0 (fun n => by simp only [hg]; split_ifs <;> simp [hf0])
  have hgt : ∑' n, g n = t := by
    have h := hgs.sum_add_tsum_nat_add P
    rw [Finset.sum_eq_zero (fun i hi => by
      simp only [hg]; rw [ite_eq_right (by simp only [Finset.mem_range] at hi; omega)])] at h
    rw [← h, zero_add, ht]
    congr 1; ext k; simp only [hg]; rw [ite_eq_left (by omega)]
  set h : ℕ → ℝ := fun n => if n < P then (if n.Prime then residueClass a n else 0) / n else 0
    with hh
  have hh0 : ∀ n, 0 ≤ h n := fun n => by
    simp only [hh]; split_ifs <;> positivity [residueClass_nonneg a n]
  have hhs : Summable h := summable_of_ne_finset_zero (s := Finset.range P) (fun n hn => by
    simp only [hh]; rw [ite_eq_right (by simpa using hn)])
  set np : ℕ → ℝ := fun n => (if n.Prime then 0 else residueClass a n) / n with hnp
  have hnp0 : ∀ n, 0 ≤ np n := fun n => by
    simp only [hnp]; split_ifs <;> positivity [residueClass_nonneg a n]
  have hnps : Summable np := summable_residueClass_non_primes_div a
  obtain ⟨C, hC⟩ := LSeries_residueClass_lower_bound ha
  have key : ∀ x : ℝ, x ∈ Set.Ioc 1 2 →
      (q.totient : ℝ)⁻¹ / (x - 1) - C ≤ ∑' n, np n + ∑' n, h n + t / (x - 1) := by
    intro x hx
    have hx1 : 0 < x - 1 := sub_pos.mpr hx.1
    have hls : Summable fun n : ℕ => residueClass a n / (n : ℝ) ^ x :=
      LSeries.summable_real_of_abscissaOfAbsConv_lt <|
        (abscissaOfAbsConv_residueClass_le_one a).trans_lt <| by exact_mod_cast hx.1
    have hle : ∀ n : ℕ, 1 ≤ n → residueClass a n / (n : ℝ) ^ x ≤ residueClass a n / n := by
      intro n hn
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      refine div_le_div_of_nonneg_left (residueClass_nonneg a _) (by linarith) ?_
      conv_lhs => rw [← Real.rpow_one (n : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hn' hx.1.le
    have hpt : ∀ n : ℕ, residueClass a n / (n : ℝ) ^ x ≤ np n + h n + g n / (x - 1) := by
      intro n
      have hg1 : 0 ≤ g n / (x - 1) := div_nonneg (hg0 n) hx1.le
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp only [residueClass_apply_zero, zero_div]
        linarith [hnp0 0, hh0 0]
      by_cases hpr : n.Prime
      · have hnp' : np n = 0 := by simp only [hnp, ite_eq_left hpr, zero_div]
        by_cases hnP : n < P
        · have : h n = residueClass a n / n := by
            simp only [hh, ite_eq_left hnP, ite_eq_left hpr]
          linarith [hle n hn]
        · by_cases hcl : (n : ZMod q) = a
          · have hrc : residueClass a n = Real.log n := by
              simp only [residueClass, Set.indicator_apply, Set.mem_ofPred_eq, ite_eq_left hcl,
                ArithmeticFunction.vonMangoldt_apply_prime hpr]
            have hgn : g n = 1 / n := by
              simp only [hg, hfdef, ite_eq_left (show P ≤ n by omega),
                ite_eq_left (And.intro hpr hcl)]
            rw [hrc, hgn]
            have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
            have hlog := Real.log_le_rpow_div hn0.le hx1
            have hsplit : (n : ℝ) ^ x = n * (n : ℝ) ^ (x - 1) := by
              rw [← Real.rpow_one_add' hn0.le (by linarith)]; congr 1; ring
            have hpow : 0 < (n : ℝ) ^ (x - 1) := Real.rpow_pos_of_pos hn0 _
            have hh' : h n = 0 := by simp only [hh, ite_eq_right hnP]
            rw [hnp', hh', zero_add, zero_add, hsplit, div_le_iff₀ (by positivity)]
            have : 1 / (n : ℝ) / (x - 1) * (n * (n : ℝ) ^ (x - 1)) =
                (n : ℝ) ^ (x - 1) / (x - 1) := by field_simp
            linarith
          · have hrc : residueClass a n = 0 := by
              simp only [residueClass, Set.indicator_apply, Set.mem_ofPred_eq, ite_eq_right hcl]
            rw [hrc, zero_div]
            linarith [hh0 n]
      · have hh' : h n = 0 := by simp only [hh]; split_ifs <;> simp
        have : np n = residueClass a n / n := by simp only [hnp, ite_eq_right hpr]
        linarith [hle n hn]
    calc (q.totient : ℝ)⁻¹ / (x - 1) - C ≤ ∑' n, residueClass a n / (n : ℝ) ^ x := hC hx
      _ ≤ ∑' n, (np n + h n + g n / (x - 1)) :=
          hls.tsum_le_tsum hpt ((hnps.add hhs).add (hgs.div_const _))
      _ = ∑' n, np n + ∑' n, h n + t / (x - 1) := by
          rw [(hnps.add hhs).tsum_add (hgs.div_const _), hnps.tsum_add hhs, tsum_div_const, hgt]
  set d := (q.totient : ℝ)⁻¹ - t with hd
  have hd0 : 0 < d := by linarith
  set K := ∑' n, np n + ∑' n, h n + C with hK
  set e := min 1 (d / (2 * (|K| + 1))) with he
  have hK1 : 0 < 2 * (|K| + 1) := by positivity
  have he0 : 0 < e := lt_min one_pos (div_pos hd0 hK1)
  have he1 : e ≤ 1 := min_le_left _ _
  have he2 : e ≤ d / (2 * (|K| + 1)) := min_le_right _ _
  have hk := key (1 + e) ⟨by linarith, by linarith⟩
  rw [show 1 + e - 1 = e by ring] at hk
  have hde : d / e ≤ K := by
    rw [hd, sub_div]; linarith
  have hde2 : 2 * (|K| + 1) ≤ d / e := by
    rw [le_div_iff₀ he0]; rw [le_div_iff₀ hK1] at he2; linarith
  linarith [le_abs_self K]

/-- Using Dirichlet's divergence `∑_{p ≡ a [MOD q]} 1/p = ∞`, for any `q ≥ 3` and `a` coprime to
`q`, there exists a finite set `P` of primes `p ≡ a [MOD q]` with
`∏ p ∈ P, (1 - (p - 1 : ℝ) / p ^ 2) < δ`. -/
private lemma exists_modEq_primes_small_prod {q a : ℕ} (hq : 3 ≤ q) (ha : a.Coprime q)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p ≡ a [MOD q]) ∧
      ∏ p ∈ P, (1 - ((p - 1 : ℕ) : ℝ) / (p : ℝ) ^ 2) < δ := by
  have : NeZero q := ⟨by omega⟩
  have ha_unit : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr ha
  have hf0 : ∀ n : ℕ, 0 ≤ (if n.Prime ∧ (n : ZMod q) = (a : ZMod q) then (1 : ℝ) / n else 0) :=
    fun n => by split_ifs <;> positivity
  have htend := (not_summable_iff_tendsto_nat_atTop_of_nonneg hf0).mp
    (not_summable_prime_inv_residueClass ha_unit)
  obtain ⟨N, hN⟩ := (htend.eventually_ge_atTop (2 * (|Real.log δ| + 1) + 1)).exists
  let P : Finset ℕ := (Finset.range N).filter fun p : ℕ => p.Prime ∧ (p : ZMod q) = (a : ZMod q)
  have hP_prop : ∀ p ∈ P, p.Prime ∧ p ≡ a [MOD q] := by
    intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    exact ⟨hp'.1, (ZMod.natCast_eq_natCast_iff p a q).mp hp'.2⟩
  have hsum_P : 2 * (|Real.log δ| + 1) < ∑ p ∈ P, (1 : ℝ) / (p : ℝ) := by
    have hge : 2 * (|Real.log δ| + 1) + 1 ≤ ∑ p ∈ P, (1 : ℝ) / (p : ℝ) := by
      rw [Finset.sum_filter]; exact hN
    linarith
  -- Now bound `∏ p ∈ P, (1 - (p - 1) / p^2) ≤ exp (- ∑ p ∈ P, (p - 1) / p^2) ≤ exp (- (1/2) ∑ 1/p) < δ`.
  refine ⟨P, hP_prop, ?_⟩
  have hprod_le : ∏ p ∈ P, (1 - ((p - 1 : ℕ) : ℝ) / (p : ℝ) ^ 2) ≤
      Real.exp (-∑ p ∈ P, ((p - 1 : ℕ) : ℝ) / (p : ℝ) ^ 2) := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    -- Induction on `P` using `1 - t ≤ exp (-t)` (`Real.add_one_le_exp`).
    have hterm_nn : ∀ p ∈ P, 0 ≤ 1 - ((p - 1 : ℕ) : ℝ) / (p : ℝ) ^ 2 := by
      intro p hp
      have hp2 : 2 ≤ p := (hP_prop p hp).1.two_le
      have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
      rw [sub_nonneg, div_le_one (by positivity), Nat.cast_sub (by omega), Nat.cast_one]
      nlinarith
    have hterm_le : ∀ p ∈ P, 1 - ((p - 1 : ℕ) : ℝ) / (p : ℝ) ^ 2 ≤
        Real.exp (-(((p - 1 : ℕ) : ℝ) / (p : ℝ) ^ 2)) := by
      intro p _
      have := Real.add_one_le_exp (-(((p - 1 : ℕ) : ℝ) / (p : ℝ) ^ 2))
      linarith
    -- Product monotonicity on nonneg factors by induction:
    have hmono : ∀ (S : Finset ℕ) (f g : ℕ → ℝ),
        (∀ x ∈ S, 0 ≤ f x) → (∀ x ∈ S, f x ≤ g x) → ∏ x ∈ S, f x ≤ ∏ x ∈ S, g x := by
      intro S f g hf hfg
      classical
      induction S using Finset.induction_on with
      | empty => simp
      | @insert x S hx ih =>
        rw [Finset.prod_insert hx, Finset.prod_insert hx]
        have hfx := hf x (Finset.mem_insert_self x S)
        have hfgx := hfg x (Finset.mem_insert_self x S)
        have hnn := Finset.prod_nonneg fun y hy => hf y (Finset.mem_insert_of_mem hy)
        exact mul_le_mul hfgx (ih (fun y hy => hf y (Finset.mem_insert_of_mem hy))
          (fun y hy => hfg y (Finset.mem_insert_of_mem hy))) hnn (le_trans hfx hfgx)
    exact hmono P _ _ hterm_nn hterm_le
  have hsum_half : (1 / 2 : ℝ) * ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ≤
      ∑ p ∈ P, ((p - 1 : ℕ) : ℝ) / (p : ℝ) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hp2 : 2 ≤ p := (hP_prop p hp).1.two_le
    have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    have h1 : (1 / 2 : ℝ) * (1 / (p : ℝ)) = 1 / (2 * (p : ℝ)) := by ring
    rw [h1, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hexp_lt : Real.exp (-∑ p ∈ P, ((p - 1 : ℕ) : ℝ) / (p : ℝ) ^ 2) < δ := by
    rw [← Real.exp_log hδ]
    apply Real.exp_lt_exp.mpr
    have hneg : -|Real.log δ| ≤ Real.log δ := neg_abs_le _
    linarith
  exact lt_of_le_of_lt hprod_le hexp_lt

/-- CRT residue count for avoiding `{r | p ∣ r ∧ ¬ p^2 ∣ r}` across a finite set `P` of primes. -/
private lemma crt_good_card (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ((Finset.range (∏ p ∈ P, p ^ 2)).filter
      fun r => ∀ p ∈ P, ¬ (p ∣ r ∧ ¬ p ^ 2 ∣ r)).card =
      ∏ p ∈ P, (p ^ 2 - (p - 1)) := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p S hpS ih =>
    have hp : p.Prime := hP p (Finset.mem_insert_self p S)
    have hS : ∀ q ∈ S, q.Prime := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    set M := ∏ q ∈ S, q ^ 2
    have hM_pos : 0 < M := Finset.prod_pos fun q hq => pow_pos (hS q hq).pos 2
    have hp2_pos : 0 < p ^ 2 := pow_pos hp.pos 2
    have hcop : Nat.Coprime (p ^ 2) M := by
      apply Nat.Coprime.prod_right
      intro q hq
      have hq' := hS q hq
      have hne : p ≠ q := fun heq => hpS (heq ▸ hq)
      exact ((Nat.coprime_primes hp hq').mpr hne).pow 2 2
    rw [Finset.prod_insert hpS, Finset.prod_insert hpS]
    -- Biject good residues mod `p^2 * M` with pairs `(r₁, r₂)` in `range (p^2) × range M`
    -- via `ZMod.chineseRemainder hcop`!
    let GoodP : Finset ℕ := (Finset.range (p ^ 2)).filter fun r => ¬ (p ∣ r ∧ ¬ p ^ 2 ∣ r)
    let GoodS : Finset ℕ := (Finset.range M).filter fun r => ∀ q ∈ S, ¬ (q ∣ r ∧ ¬ q ^ 2 ∣ r)
    let GoodAll : Finset ℕ := (Finset.range (p ^ 2 * M)).filter
      fun r => ∀ q ∈ insert p S, ¬ (q ∣ r ∧ ¬ q ^ 2 ∣ r)
    have hGoodP_card : GoodP.card = p ^ 2 - (p - 1) := by
      have hcomp : ((Finset.range (p ^ 2)).filter fun r => p ∣ r ∧ ¬ p ^ 2 ∣ r) =
          (Finset.Ico 1 p).image (fun k => k * p) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_Ico]
        constructor
        · rintro ⟨hrlt, ⟨k, rfl⟩, hnsq⟩
          refine ⟨k, ⟨?_, ?_⟩, by ring⟩
          · by_contra hk0; push Not at hk0; have : k = 0 := by omega
            subst this; simp at hnsq
          · have : p * k < p * p := by simpa [sq] using hrlt
            exact (mul_lt_mul_iff_right₀ hp.pos).mp this
        · rintro ⟨k, ⟨hk1, hkp⟩, rfl⟩
          refine ⟨?_, ⟨k, by ring⟩, ?_⟩
          · rw [sq]; exact mul_lt_mul_of_pos_right hkp hp.pos
          · intro hsq
            rw [sq] at hsq
            have hpk : p ∣ k := (mul_dvd_mul_iff_right hp.ne_zero).mp hsq
            have := Nat.le_of_dvd (by omega) hpk
            omega
      have hbad_card : ((Finset.range (p ^ 2)).filter fun r => p ∣ r ∧ ¬ p ^ 2 ∣ r).card = p - 1 := by
        rw [hcomp, Finset.card_image_of_injective _ (fun a b h => mul_right_cancel₀ hp.ne_zero h),
          Nat.card_Ico]
      have hsum := Finset.card_filter_add_card_filter_not (s := Finset.range (p ^ 2))
        (fun r => p ∣ r ∧ ¬ p ^ 2 ∣ r)
      rw [Finset.card_range, hbad_card] at hsum
      dsimp only [GoodP]
      omega
    have hbij : GoodAll.card = (GoodP ×ˢ GoodS).card := by
      apply Finset.card_bij (fun r _ => (r % p ^ 2, r % M))
      · intro r hr
        have hr' := Finset.mem_filter.mp hr
        refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
          (Nat.mod_lt r hp2_pos), ?_⟩, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
          (Nat.mod_lt r hM_pos), ?_⟩⟩
        · have hcond := hr'.2 p (Finset.mem_insert_self p S)
          have h1 : p ∣ r % p ^ 2 ↔ p ∣ r := by
            have hdiv := Nat.div_add_mod r (p ^ 2)
            have hp_p2 : p ∣ p ^ 2 := dvd_pow_self p (by norm_num)
            constructor
            · intro h; rw [← hdiv]; exact dvd_add (dvd_mul_of_dvd_left hp_p2 _) h
            · intro h; exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hp_p2 _)).mp (hdiv.symm ▸ h)
          have h2 : p ^ 2 ∣ r % p ^ 2 ↔ p ^ 2 ∣ r := by
            rw [Nat.dvd_iff_mod_eq_zero, Nat.mod_mod, ← Nat.dvd_iff_mod_eq_zero]
          rwa [h1, h2]
        · intro q hq
          have hcond := hr'.2 q (Finset.mem_insert_of_mem hq)
          have hq2M : q ^ 2 ∣ M := Finset.dvd_prod_of_mem _ hq
          have hqM : q ∣ M := (dvd_pow_self q (by norm_num)).trans hq2M
          have h1 : q ∣ r % M ↔ q ∣ r := by
            have hdiv := Nat.div_add_mod r M
            constructor
            · intro h; rw [← hdiv]; exact dvd_add (dvd_mul_of_dvd_left hqM _) h
            · intro h; exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hqM _)).mp (hdiv.symm ▸ h)
          have h2 : q ^ 2 ∣ r % M ↔ q ^ 2 ∣ r := by
            have hdiv := Nat.div_add_mod r M
            constructor
            · intro h; rw [← hdiv]; exact dvd_add (dvd_mul_of_dvd_left hq2M _) h
            · intro h; exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hq2M _)).mp (hdiv.symm ▸ h)
          rwa [h1, h2]
      · intro r₁ hr₁ r₂ hr₂ heq
        simp only [Prod.mk.injEq] at heq
        have h1lt := Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1
        have h2lt := Finset.mem_range.mp (Finset.mem_filter.mp hr₂).1
        have hmod1 : r₁ ≡ r₂ [MOD p ^ 2] := heq.1
        have hmod2 : r₁ ≡ r₂ [MOD M] := heq.2
        have hmod_all : r₁ ≡ r₂ [MOD p ^ 2 * M] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hmod1, hmod2⟩
        rw [Nat.ModEq, Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt h2lt] at hmod_all
        exact hmod_all
      · intro ⟨a, b⟩ hab
        have ha' := Finset.mem_filter.mp (Finset.mem_product.mp hab).1
        have hb' := Finset.mem_filter.mp (Finset.mem_product.mp hab).2
        have halt := Finset.mem_range.mp ha'.1
        have hblt := Finset.mem_range.mp hb'.1
        let crt := Nat.chineseRemainder hcop a b
        let z : ℕ := crt.val % (p ^ 2 * M)
        have hz_lt : z < p ^ 2 * M := Nat.mod_lt _ (mul_pos hp2_pos hM_pos)
        have hza : z % p ^ 2 = a := by
          have h1 : z % p ^ 2 = crt.val % p ^ 2 := Nat.mod_mul_right_mod crt.val (p ^ 2) M
          rw [h1, crt.property.1, Nat.mod_eq_of_lt halt]
        have hzb : z % M = b := by
          have h1 : z % M = crt.val % M := Nat.mod_mul_left_mod crt.val (p ^ 2) M
          rw [h1, crt.property.2, Nat.mod_eq_of_lt hblt]
        refine ⟨z, ?_, Prod.ext hza hzb⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hz_lt, ?_⟩
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hqS
        · have h1 : q ∣ z ↔ q ∣ a := by
            rw [← hza]
            have hdiv := Nat.div_add_mod z (q ^ 2)
            have hq_q2 : q ∣ q ^ 2 := dvd_pow_self q (by norm_num)
            exact ⟨fun h => (Nat.dvd_add_right (dvd_mul_of_dvd_left hq_q2 _)).mp (hdiv.symm ▸ h),
              fun h => by rw [← hdiv]; exact dvd_add (dvd_mul_of_dvd_left hq_q2 _) h⟩
          have h2 : q ^ 2 ∣ z ↔ q ^ 2 ∣ a := by
            rw [← hza, Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, Nat.mod_mod]
          rw [h1, h2]; exact ha'.2
        · have hq2M : q ^ 2 ∣ M := Finset.dvd_prod_of_mem _ hqS
          have hqM : q ∣ M := (dvd_pow_self q (by norm_num)).trans hq2M
          have h1 : q ∣ z ↔ q ∣ b := by
            rw [← hzb]
            have hdiv := Nat.div_add_mod z M
            exact ⟨fun h => (Nat.dvd_add_right (dvd_mul_of_dvd_left hqM _)).mp (hdiv.symm ▸ h),
              fun h => by rw [← hdiv]; exact dvd_add (dvd_mul_of_dvd_left hqM _) h⟩
          have h2 : q ^ 2 ∣ z ↔ q ^ 2 ∣ b := by
            rw [← hzb]
            have hdiv := Nat.div_add_mod z M
            exact ⟨fun h => (Nat.dvd_add_right (dvd_mul_of_dvd_left hq2M _)).mp (hdiv.symm ▸ h),
              fun h => by rw [← hdiv]; exact dvd_add (dvd_mul_of_dvd_left hq2M _) h⟩
          rw [h1, h2]; exact hb'.2 q hqS
    rw [hbij, Finset.card_product, hGoodP_card, ih hS]

/-- Each fixed binary quadratic form `a₁^2 * b₁^3 + a₂^2 * b₂^3` (`b₁, b₂ ≥ 1`) has density `0`. -/
private lemma binary_form_eventually_small {b₁ b₂ : ℕ} (hb₁ : 1 ≤ b₁) (hb₂ : 1 ≤ b₂)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      open scoped Classical in
      (((Finset.range N).filter fun n => ∃ a₁ a₂ : ℕ, n = a₁ ^ 2 * b₁ ^ 3 + a₂ ^ 2 * b₂ ^ 3).card : ℝ) ≤
        δ * (N : ℝ) := by
  classical
  set d := b₁ * b₂
  have hd : 1 ≤ d := Nat.succ_le_of_lt (mul_pos hb₁ hb₂)
  have hcop_a : (8 * d - 1).Coprime (8 * d) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have h1 : 8 * d = (8 * d - 1) + 1 := by omega
    conv_lhs => arg 2; rw [h1]
    rw [Nat.gcd_self_add_right, Nat.gcd_one_right]
  obtain ⟨P, hP, hprod_lt⟩ := exists_modEq_primes_small_prod (q := 8 * d) (a := 8 * d - 1)
    (by omega) hcop_a (by positivity : 0 < δ / 2)
  set M := ∏ p ∈ P, p ^ 2
  have hM_pos : 0 < M := Finset.prod_pos fun p hp => pow_pos (hP p hp).1.pos 2
  let Good : Finset ℕ := (Finset.range M).filter fun r => ∀ p ∈ P, ¬ (p ∣ r ∧ ¬ p ^ 2 ∣ r)
  have hGood_card : Good.card = ∏ p ∈ P, (p ^ 2 - (p - 1)) :=
    crt_good_card P fun p hp => (hP p hp).1
  have hratio : (Good.card : ℝ) / (M : ℝ) < δ / 2 := by
    rw [hGood_card]
    have hdiv : ((∏ p ∈ P, (p ^ 2 - (p - 1)) : ℕ) : ℝ) / ((∏ p ∈ P, p ^ 2 : ℕ) : ℝ) =
        ∏ p ∈ P, (1 - ((p - 1 : ℕ) : ℝ) / (p : ℝ) ^ 2) := by
      rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
      apply Finset.prod_congr rfl
      intro p hp
      have hp2 : 2 ≤ p := (hP p hp).1.two_le
      have hle : p - 1 ≤ p ^ 2 := le_trans (Nat.sub_le p 1) (by nlinarith)
      rw [Nat.cast_sub hle, Nat.cast_pow]
      have hp0 : (p : ℝ) ^ 2 ≠ 0 := by positivity
      field_simp
    rw [hdiv]
    exact hprod_lt
  -- Choose `N₀` so `(M : ℝ) / N₀ ≤ δ / 2`.
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * (M : ℝ) / δ + 1)
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  -- Every representable `n < N` maps to `(n / M, n % M) ∈ range (N / M + 1) × Good`.
  let S : Finset ℕ := (Finset.range N).filter fun n =>
    ∃ a₁ a₂ : ℕ, n = a₁ ^ 2 * b₁ ^ 3 + a₂ ^ 2 * b₂ ^ 3
  have hcard_le : S.card ≤ (N / M + 1) * Good.card := by
    rw [← Finset.card_range (N / M + 1), ← Finset.card_product]
    apply Finset.card_le_card_of_injOn (fun n => (n / M, n % M))
    · intro n hn
      have hn' := Finset.mem_filter.mp hn
      have hnlt := Finset.mem_range.mp hn'.1
      obtain ⟨a₁, a₂, rfl⟩ := hn'.2
      refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.mod_lt _ hM_pos), ?_⟩⟩
      · exact Nat.lt_succ_of_le (Nat.div_le_div_right hnlt.le)
      · intro p hp ⟨hpr, hnsq⟩
        have hp2M : p ^ 2 ∣ M := Finset.dvd_prod_of_mem _ hp
        have hpM : p ∣ M := (dvd_pow_self p (by norm_num)).trans hp2M
        have hdiv := Nat.div_add_mod (a₁ ^ 2 * b₁ ^ 3 + a₂ ^ 2 * b₂ ^ 3) M
        have hp_n : p ∣ a₁ ^ 2 * b₁ ^ 3 + a₂ ^ 2 * b₂ ^ 3 := by
          rw [← hdiv]; exact dvd_add (dvd_mul_of_dvd_left hpM _) hpr
        have hp2_n : p ^ 2 ∣ a₁ ^ 2 * b₁ ^ 3 + a₂ ^ 2 * b₂ ^ 3 :=
          inert_prime_sq_dvd hb₁ hb₂ (hP p hp).1 (hP p hp).2 hp_n
        have hp2_r : p ^ 2 ∣ (a₁ ^ 2 * b₁ ^ 3 + a₂ ^ 2 * b₂ ^ 3) % M :=
          (Nat.dvd_add_right (dvd_mul_of_dvd_left hp2M _)).mp (hdiv.symm ▸ hp2_n)
        exact hnsq hp2_r
    · intro n₁ _ n₂ _ heq
      simp only [Prod.mk.injEq] at heq
      have h1 := Nat.div_add_mod n₁ M
      have h2 := Nat.div_add_mod n₂ M
      rw [← h1, ← h2, heq.1, heq.2]
  have hcast : (S.card : ℝ) ≤ ((N / M : ℕ) : ℝ) * (Good.card : ℝ) + (Good.card : ℝ) := by
    have : (S.card : ℝ) ≤ ((N / M + 1 : ℕ) : ℝ) * (Good.card : ℝ) := by exact_mod_cast hcard_le
    push_cast at this; linarith
  have hdivM : ((N / M : ℕ) : ℝ) ≤ (N : ℝ) / (M : ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self N M
  have hGood_le_M : (Good.card : ℝ) ≤ (M : ℝ) := by
    have : Good.card ≤ M := by
      calc Good.card ≤ (Finset.range M).card := Finset.card_filter_le _ _
        _ = M := Finset.card_range M
    exact_mod_cast this
  have hterm1 : ((N / M : ℕ) : ℝ) * (Good.card : ℝ) ≤ (δ / 2) * (N : ℝ) := by
    calc ((N / M : ℕ) : ℝ) * (Good.card : ℝ)
        ≤ ((N : ℝ) / (M : ℝ)) * (Good.card : ℝ) :=
          mul_le_mul_of_nonneg_right hdivM (Nat.cast_nonneg _)
      _ = ((Good.card : ℝ) / (M : ℝ)) * (N : ℝ) := by ring
      _ ≤ (δ / 2) * (N : ℝ) := mul_le_mul_of_nonneg_right hratio.le (Nat.cast_nonneg _)
  have hterm2 : (Good.card : ℝ) ≤ (δ / 2) * (N : ℝ) := by
    have hN_gt : 2 * (M : ℝ) / δ < (N : ℝ) := by
      have : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_trans (le_max_left N₀ 1) hN)
      linarith
    have hM_le : (M : ℝ) ≤ (δ / 2) * (N : ℝ) := by
      rw [div_lt_iff₀ hδ] at hN_gt
      linarith
    linarith
  linarith

set_option maxHeartbeats 400000 in
/--
The set of integers which are the sum of at most two $2$-powerful numbers has density $0$
(Baker–Brüdern [BaBr94]).
-/
theorem erdos_940.variants.two :
    {n : ℕ | ∃ (S : Multiset ℕ),
      S.card ≤ 2 ∧ (∀ s ∈ S, (2).Full s) ∧ n = S.sum}.HasDensity 0 := by
  classical
  set T : Set ℕ := {n : ℕ | ∃ (S : Multiset ℕ), S.card ≤ 2 ∧ (∀ s ∈ S, (2).Full s) ∧ n = S.sum}
  rw [Set.HasDensity, Metric.tendsto_atTop]
  intro ε hε
  -- Choose `Y ≥ 1` so `12 / √Y < ε / 3`.
  obtain ⟨Y₀, hY₀⟩ := exists_nat_gt ((36 / ε) ^ 2 + 1)
  let Y : ℕ := max Y₀ 1
  have hY1 : 1 ≤ Y := le_max_right Y₀ 1
  have htail_eps : 12 / Real.sqrt (Y : ℝ) < ε / 3 := by
    have hYgt : (36 / ε) ^ 2 < (Y : ℝ) := by
      have : (Y₀ : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (le_max_left Y₀ 1)
      linarith
    have hsq : 36 / ε < Real.sqrt (Y : ℝ) := by
      have h1 : (36 / ε) ^ 2 < (Real.sqrt (Y : ℝ)) ^ 2 := by
        rwa [Real.sq_sqrt (Nat.cast_nonneg Y)]
      have hnn1 : 0 ≤ 36 / ε := by positivity
      have hnn2 : 0 ≤ Real.sqrt (Y : ℝ) := Real.sqrt_nonneg _
      nlinarith
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by positivity))]
    rw [div_lt_iff₀ hε] at hsq
    linarith
  -- For each `(b₁, b₂) ∈ Icc 1 Y × Icc 1 Y`, get `N₀(b₁, b₂)` for `δ = ε / (3 * Y ^ 2)`.
  let δ : ℝ := ε / (3 * (Y : ℝ) ^ 2)
  have hδ : 0 < δ := by positivity
  have hform : ∀ p ∈ Finset.Icc 1 Y ×ˢ Finset.Icc 1 Y,
      ∃ N₀ : ℕ, ∀ N ≥ N₀,
        (((Finset.range N).filter fun n =>
          ∃ a₁ a₂ : ℕ, n = a₁ ^ 2 * p.1 ^ 3 + a₂ ^ 2 * p.2 ^ 3).card : ℝ) ≤ δ * (N : ℝ) := by
    intro p hp
    have hp' := Finset.mem_product.mp hp
    exact binary_form_eventually_small (Finset.mem_Icc.mp hp'.1).1 (Finset.mem_Icc.mp hp'.2).1 hδ
  choose N_form hN_form using hform
  let N_max_form : ℕ := (Finset.Icc 1 Y ×ˢ Finset.Icc 1 Y).sup fun p =>
    if h : p ∈ Finset.Icc 1 Y ×ˢ Finset.Icc 1 Y then N_form p h else 0
  -- Choose `N_small` so `(1 + 3 * √N) / N < ε / 3`.
  obtain ⟨N_small, hN_small⟩ := exists_nat_gt ((12 / ε) ^ 2 + 12 / ε + 4)
  refine ⟨max (max N_max_form N_small) 1, fun N hN => ?_⟩
  have hN_pos : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hN_form_ge : N_max_form ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hN)
  have hN_small_ge : N_small ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hN)
  -- Express `partialDensity` as `((Finset.range N).filter (· ∈ T)).card / N`.
  have hden : ((Set.univ : Set ℕ) ∩ Set.Iio N).ncard = N := by
    rw [Set.univ_inter]
    have hIio : (Set.Iio N : Set ℕ) = (Finset.range N : Set ℕ) := by
      ext x; simp
    rw [hIio, Set.ncard_coe_finset, Finset.card_range]
  have hnum : ((T ∩ Set.univ) ∩ Set.Iio N).ncard =
      ((Finset.range N).filter fun n => n ∈ T).card := by
    rw [Set.inter_univ]
    have hEq : T ∩ Set.Iio N = ↑((Finset.range N).filter fun n => n ∈ T) := by
      ext x; simp [and_comm]
    rw [hEq, Set.ncard_coe_finset]
  rw [Real.dist_eq, sub_zero, Set.partialDensity, hnum, hden,
    abs_of_nonneg (by positivity)]
  rw [div_lt_iff₀ (by exact_mod_cast hN_pos : (0 : ℝ) < (N : ℝ))]
  -- Cover `(Finset.range N).filter (· ∈ T)` by 4 pieces:
  -- 1. `{0}`
  -- 2. single positive 2-powerful numbers (`a ^ 2 * b ^ 3 < N`, `a, b ≥ 1`)
  -- 3. sums of two positive 2-powerful numbers with `b₁ > Y` or `b₂ > Y`
  -- 4. sums of two positive 2-powerful numbers with `1 ≤ b₁, b₂ ≤ Y`
  let P_all : Finset (ℕ × ℕ) := (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p => p.1 ^ 2 * p.2 ^ 3 < N
  let P_tail : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 N ×ˢ Finset.Icc (Y + 1) N).filter fun p => p.1 ^ 2 * p.2 ^ 3 < N
  let S_single : Finset ℕ := P_all.image fun p => p.1 ^ 2 * p.2 ^ 3
  let S_tail1 : Finset ℕ := (P_tail ×ˢ P_all).image fun q =>
    q.1.1 ^ 2 * q.1.2 ^ 3 + q.2.1 ^ 2 * q.2.2 ^ 3
  let S_tail2 : Finset ℕ := (P_all ×ˢ P_tail).image fun q =>
    q.1.1 ^ 2 * q.1.2 ^ 3 + q.2.1 ^ 2 * q.2.2 ^ 3
  let S_main : Finset ℕ := (Finset.Icc 1 Y ×ˢ Finset.Icc 1 Y).biUnion fun p =>
    (Finset.range N).filter fun n => ∃ a₁ a₂ : ℕ, n = a₁ ^ 2 * p.1 ^ 3 + a₂ ^ 2 * p.2 ^ 3
  have hcover : (Finset.range N).filter (fun n => n ∈ T) ⊆
      ({0} : Finset ℕ) ∪ S_single ∪ S_tail1 ∪ S_tail2 ∪ S_main := by
    intro n hn
    have hn' := Finset.mem_filter.mp hn
    have hn_lt : n < N := Finset.mem_range.mp hn'.1
    obtain ⟨M_set, hMcard, hMfull, rfl⟩ := hn'.2
    -- Case split on `M_set.card ∈ {0, 1, 2}`!
    have hcases : M_set.card = 0 ∨ M_set.card = 1 ∨ M_set.card = 2 := by omega
    have hle_ab : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → a ^ 2 * b ^ 3 < N → a ≤ N ∧ b ≤ N := by
      intro a b ha hb hlt
      have ha2 : a ≤ a ^ 2 := Nat.le_self_pow (by norm_num) a
      have hb3 : b ≤ b ^ 3 := Nat.le_self_pow (by norm_num) b
      have ha2_1 : 1 ≤ a ^ 2 := Nat.one_le_pow 2 a (by omega)
      have hb3_1 : 1 ≤ b ^ 3 := Nat.one_le_pow 3 b (by omega)
      exact ⟨by nlinarith, by nlinarith⟩
    rcases hcases with h0 | h1 | h2
    · have hM0 : M_set = 0 := Multiset.card_eq_zero.mp h0
      subst hM0; simp
    · obtain ⟨s, rfl⟩ := Multiset.card_eq_one.mp h1
      simp only [Multiset.sum_singleton] at hn_lt ⊢
      rcases powerful_eq_sq_mul_cube s (hMfull s (Multiset.mem_singleton_self s)) with
        rfl | ⟨a, b, ha, hb, rfl⟩
      · simp
      · obtain ⟨haN, hbN⟩ := hle_ab a b ha hb hn_lt
        have hmem : a ^ 2 * b ^ 3 ∈ S_single :=
          Finset.mem_image.mpr ⟨(a, b), Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha, haN⟩, Finset.mem_Icc.mpr ⟨hb, hbN⟩⟩,
              hn_lt⟩, rfl⟩
        exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_union_right _ hmem)))
    · obtain ⟨s₁, s₂, rfl⟩ := Multiset.card_eq_two.mp h2
      have hsum_pair : ({s₁, s₂} : Multiset ℕ).sum = s₁ + s₂ := by simp
      rw [hsum_pair] at hn_lt ⊢
      have hs₁ := powerful_eq_sq_mul_cube s₁ (hMfull s₁ (by simp))
      have hs₂ := powerful_eq_sq_mul_cube s₂ (hMfull s₂ (by simp))
      rcases hs₁ with rfl | ⟨a₁, b₁, ha₁, hb₁, rfl⟩
      · rcases hs₂ with rfl | ⟨a₂, b₂, ha₂, hb₂, rfl⟩
        · simp
        · rw [zero_add] at hn_lt ⊢
          obtain ⟨haN, hbN⟩ := hle_ab a₂ b₂ ha₂ hb₂ hn_lt
          have hmem : a₂ ^ 2 * b₂ ^ 3 ∈ S_single :=
            Finset.mem_image.mpr ⟨(a₂, b₂), Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha₂, haN⟩, Finset.mem_Icc.mpr ⟨hb₂, hbN⟩⟩,
                hn_lt⟩, rfl⟩
          exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_union_right _ hmem)))
      · rcases hs₂ with rfl | ⟨a₂, b₂, ha₂, hb₂, rfl⟩
        · rw [add_zero] at hn_lt ⊢
          obtain ⟨haN, hbN⟩ := hle_ab a₁ b₁ ha₁ hb₁ hn_lt
          have hmem : a₁ ^ 2 * b₁ ^ 3 ∈ S_single :=
            Finset.mem_image.mpr ⟨(a₁, b₁), Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha₁, haN⟩, Finset.mem_Icc.mpr ⟨hb₁, hbN⟩⟩,
                hn_lt⟩, rfl⟩
          exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_union_right _ hmem)))
        · have h1lt : a₁ ^ 2 * b₁ ^ 3 < N := by omega
          have h2lt : a₂ ^ 2 * b₂ ^ 3 < N := by omega
          obtain ⟨ha₁N, hb₁N⟩ := hle_ab a₁ b₁ ha₁ hb₁ h1lt
          obtain ⟨ha₂N, hb₂N⟩ := hle_ab a₂ b₂ ha₂ hb₂ h2lt
          have hp₁_all : (a₁, b₁) ∈ P_all := Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha₁, ha₁N⟩, Finset.mem_Icc.mpr ⟨hb₁, hb₁N⟩⟩, h1lt⟩
          have hp₂_all : (a₂, b₂) ∈ P_all := Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha₂, ha₂N⟩, Finset.mem_Icc.mpr ⟨hb₂, hb₂N⟩⟩, h2lt⟩
          by_cases hb1Y : Y < b₁
          · have hp₁_tail : (a₁, b₁) ∈ P_tail := Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha₁, ha₁N⟩, Finset.mem_Icc.mpr ⟨by omega, hb₁N⟩⟩, h1lt⟩
            have hmem : a₁ ^ 2 * b₁ ^ 3 + a₂ ^ 2 * b₂ ^ 3 ∈ S_tail1 :=
              Finset.mem_image.mpr ⟨((a₁, b₁), (a₂, b₂)), Finset.mem_product.mpr ⟨hp₁_tail, hp₂_all⟩, rfl⟩
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hmem))
          · by_cases hb2Y : Y < b₂
            · have hp₂_tail : (a₂, b₂) ∈ P_tail := Finset.mem_filter.mpr
                ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha₂, ha₂N⟩, Finset.mem_Icc.mpr ⟨by omega, hb₂N⟩⟩, h2lt⟩
              have hmem : a₁ ^ 2 * b₁ ^ 3 + a₂ ^ 2 * b₂ ^ 3 ∈ S_tail2 :=
                Finset.mem_image.mpr ⟨((a₁, b₁), (a₂, b₂)), Finset.mem_product.mpr ⟨hp₁_all, hp₂_tail⟩, rfl⟩
              exact Finset.mem_union_left _ (Finset.mem_union_right _ hmem)
            · have hmem : a₁ ^ 2 * b₁ ^ 3 + a₂ ^ 2 * b₂ ^ 3 ∈ S_main :=
                Finset.mem_biUnion.mpr ⟨(b₁, b₂),
                  Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hb₁, by omega⟩, Finset.mem_Icc.mpr ⟨hb₂, by omega⟩⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn_lt, ⟨a₁, a₂, rfl⟩⟩⟩
              exact Finset.mem_union_right _ hmem
  -- Sum the 4 cardinality bounds!
  have hcard_tot : (((Finset.range N).filter fun n => n ∈ T).card : ℝ) ≤
      1 + (S_single.card : ℝ) + (S_tail1.card : ℝ) + (S_tail2.card : ℝ) + (S_main.card : ℝ) := by
    have hnat : ((Finset.range N).filter fun n => n ∈ T).card ≤
        1 + S_single.card + S_tail1.card + S_tail2.card + S_main.card := by
      calc ((Finset.range N).filter fun n => n ∈ T).card
          ≤ (({0} : Finset ℕ) ∪ S_single ∪ S_tail1 ∪ S_tail2 ∪ S_main).card := Finset.card_le_card hcover
        _ ≤ (({0} : Finset ℕ) ∪ S_single ∪ S_tail1 ∪ S_tail2).card + S_main.card := Finset.card_union_le _ _
        _ ≤ (({0} : Finset ℕ) ∪ S_single ∪ S_tail1).card + S_tail2.card + S_main.card := by
            have := Finset.card_union_le (({0} : Finset ℕ) ∪ S_single ∪ S_tail1) S_tail2; omega
        _ ≤ (({0} : Finset ℕ) ∪ S_single).card + S_tail1.card + S_tail2.card + S_main.card := by
            have := Finset.card_union_le (({0} : Finset ℕ) ∪ S_single) S_tail1; omega
        _ ≤ ({0} : Finset ℕ).card + S_single.card + S_tail1.card + S_tail2.card + S_main.card := by
            have := Finset.card_union_le ({0} : Finset ℕ) S_single; omega
        _ = 1 + S_single.card + S_tail1.card + S_tail2.card + S_main.card := by simp
    exact_mod_cast hnat
  -- Piece 1 + 2: `1 + S_single.card ≤ 1 + 3 * √N < (ε / 3) * N`.
  have hP_all_le : (P_all.card : ℝ) ≤ 3 * Real.sqrt (N : ℝ) := card_pos_powerful_le N
  have hP_tail_le : (P_tail.card : ℝ) ≤ (2 / Real.sqrt (Y : ℝ)) * Real.sqrt (N : ℝ) :=
    card_powerful_pairs_tail Y N hY1
  have hS_single_le : (S_single.card : ℝ) ≤ 3 * Real.sqrt (N : ℝ) :=
    le_trans (by exact_mod_cast Finset.card_image_le) hP_all_le
  have hpiece12 : 1 + (S_single.card : ℝ) < (ε / 3) * (N : ℝ) := by
    have hN_gt : (12 / ε) ^ 2 + 12 / ε + 4 < (N : ℝ) := by
      have : (N_small : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_small_ge
      linarith
    have hsqrtN_gt : 12 / ε < Real.sqrt (N : ℝ) := by
      have h1 : (12 / ε) ^ 2 < (Real.sqrt (N : ℝ)) ^ 2 := by
        rw [Real.sq_sqrt (Nat.cast_nonneg N)]
        have : 0 ≤ 12 / ε := by positivity
        linarith
      nlinarith [Real.sqrt_nonneg (N : ℝ)]
    have h1_lt : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hN_pos)
    have hmul : 4 * Real.sqrt (N : ℝ) < (ε / 3) * (N : ℝ) := by
      have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg N)
      rw [div_lt_iff₀ hε] at hsqrtN_gt
      have hpos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hN_pos)
      nlinarith
    linarith
  -- Piece 3: `S_tail1.card + S_tail2.card ≤ (12 / √Y) * N < (ε / 3) * N`.
  have htail1 : (S_tail1.card : ℝ) ≤ (6 / Real.sqrt (Y : ℝ)) * (N : ℝ) := by
    have h1 : (S_tail1.card : ℝ) ≤ (P_tail.card : ℝ) * (P_all.card : ℝ) := by
      have : S_tail1.card ≤ (P_tail ×ˢ P_all).card := Finset.card_image_le
      rw [Finset.card_product] at this
      exact_mod_cast this
    have h2 : (P_tail.card : ℝ) * (P_all.card : ℝ) ≤
        ((2 / Real.sqrt (Y : ℝ)) * Real.sqrt (N : ℝ)) * (3 * Real.sqrt (N : ℝ)) :=
      mul_le_mul hP_tail_le hP_all_le (Nat.cast_nonneg _) (by positivity)
    have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg N)
    calc (S_tail1.card : ℝ) ≤ ((2 / Real.sqrt (Y : ℝ)) * Real.sqrt (N : ℝ)) * (3 * Real.sqrt (N : ℝ)) :=
          le_trans h1 h2
      _ = (6 / Real.sqrt (Y : ℝ)) * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by ring
      _ = (6 / Real.sqrt (Y : ℝ)) * (N : ℝ) := by rw [hsq]
  have htail2 : (S_tail2.card : ℝ) ≤ (6 / Real.sqrt (Y : ℝ)) * (N : ℝ) := by
    have h1 : (S_tail2.card : ℝ) ≤ (P_all.card : ℝ) * (P_tail.card : ℝ) := by
      have : S_tail2.card ≤ (P_all ×ˢ P_tail).card := Finset.card_image_le
      rw [Finset.card_product] at this
      exact_mod_cast this
    have h2 : (P_all.card : ℝ) * (P_tail.card : ℝ) ≤
        (3 * Real.sqrt (N : ℝ)) * ((2 / Real.sqrt (Y : ℝ)) * Real.sqrt (N : ℝ)) :=
      mul_le_mul hP_all_le hP_tail_le (Nat.cast_nonneg _) (by positivity)
    have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg N)
    calc (S_tail2.card : ℝ) ≤ (3 * Real.sqrt (N : ℝ)) * ((2 / Real.sqrt (Y : ℝ)) * Real.sqrt (N : ℝ)) :=
          le_trans h1 h2
      _ = (6 / Real.sqrt (Y : ℝ)) * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by ring
      _ = (6 / Real.sqrt (Y : ℝ)) * (N : ℝ) := by rw [hsq]
  have hpiece3 : (S_tail1.card : ℝ) + (S_tail2.card : ℝ) < (ε / 3) * (N : ℝ) := by
    have hN_posR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
    have h1 := mul_lt_mul_of_pos_right htail_eps hN_posR
    have h12 : (12 / Real.sqrt (Y : ℝ)) * (N : ℝ) =
        (6 / Real.sqrt (Y : ℝ)) * (N : ℝ) + (6 / Real.sqrt (Y : ℝ)) * (N : ℝ) := by ring
    linarith
  -- Piece 4: `S_main.card ≤ Y^2 * δ * N = (ε / 3) * N`.
  have hpiece4 : (S_main.card : ℝ) ≤ (ε / 3) * (N : ℝ) := by
    have hbi : (S_main.card : ℝ) ≤ ∑ p ∈ Finset.Icc 1 Y ×ˢ Finset.Icc 1 Y,
        (((Finset.range N).filter fun n =>
          ∃ a₁ a₂ : ℕ, n = a₁ ^ 2 * p.1 ^ 3 + a₂ ^ 2 * p.2 ^ 3).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have hsum_le : ∑ p ∈ Finset.Icc 1 Y ×ˢ Finset.Icc 1 Y,
        (((Finset.range N).filter fun n =>
          ∃ a₁ a₂ : ℕ, n = a₁ ^ 2 * p.1 ^ 3 + a₂ ^ 2 * p.2 ^ 3).card : ℝ) ≤
        ∑ _p ∈ Finset.Icc 1 Y ×ˢ Finset.Icc 1 Y, δ * (N : ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      have hle_sup : N_form p hp ≤ N_max_form := by
        dsimp only [N_max_form]
        have hle := Finset.le_sup (f := fun q =>
          if h : q ∈ Finset.Icc 1 Y ×ˢ Finset.Icc 1 Y then N_form q h else 0) hp
        simpa only [hp, ↓reduceDIte] using hle
      exact hN_form p hp N (le_trans hle_sup hN_form_ge)
    rw [Finset.sum_const, Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at hsum_le
    have hcalc : ((Y * Y : ℕ) : ℝ) * (δ * (N : ℝ)) = (ε / 3) * (N : ℝ) := by
      dsimp only [δ]; push_cast; field_simp
    linarith
  linarith


end Erdos940
