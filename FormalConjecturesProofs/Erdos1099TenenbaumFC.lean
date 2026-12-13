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

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Factors
public import Mathlib.Data.Nat.Nth
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Erdős Problem 1099 — Tenenbaum's Factorial and LCM Theorems (1987)

Formal proofs of all three variants from `ErdosProblems/1099.lean`:
- `Erdos1099.erdos_1099.variants.factorial`: `∀ α > 1, ∃ C, ∀ n, h α n! ≤ C`,
- `Erdos1099.erdos_1099.variants.lcm`: `∀ α > 1, ∃ C, ∀ n, h α (lcm(1..n)) ≤ C`,
- `Erdos1099.erdos_1099.variants.ratio_sum`: `∃ C, ∃ᶠ n, ∑ d_{i+1}/d_i - τ(n) - log n ≤ C`.

Unified elementary proof strategy (for any `N` satisfying `primorial n ∣ N`, all prime factors `≤ n`,
all `k ∈ [1, n]` divide `N`, and `log N ≤ n log n`):
1. Given `α > 1`, fix `K ≥ 2` with `(K - 1) * (α - 1) ≥ 2`.
2. From Chebyshev's bounds (`Chebyshev.theta_ge`, `Chebyshev.theta_le_log4_mul_x`), every octadic
   interval `(m, 8m]` contains at least `m / log m` primes for large `m`.
3. Iterating a 1D pigeonhole argument `j` times produces `≥ c_j m / (log m)^(2^j)` pairwise
   disjoint `2^j`-element prime cubes `a + {0, h_1} + ... + {0, h_j} ⊆ (m, 8m]`.
4. By the `j`-fold Mean Value Theorem for `Real.log`, each cube yields two disjoint products
   `u < v` with `log(v/u) ∈ [8^(-j) Λ_j, Λ_j]`, where `Λ_j = (j-1)! ∏ h_r / m^j`.
5. Chaining levels `K, K - 1, ..., 2, 1` on disjoint intervals `(m_j, 8 m_j]` via a 6-line
   seeded additive covering lemma builds a `t^(-(K-1))`-dense log-divisor interval of length `≥ 1`,
   which then extends across `[t/2, (3/2) t]` by adding the remaining prime factors of `N` in
   increasing order (via Bertrand's postulate).
6. Symmetry `d ↔ N / d` and grouping by `⌊log d_i⌋₊ = k` bounds `h α N` by a finite constant
   plus `∑ 1/k^2 ≤ 2`.
-/

@[expose] public section

open Filter

namespace Erdos1099

/--
For $\alpha>1$ and the divisors $1=d_1<\cdots<d_{\tau(n)}=n$ of $n$,
$$h_\alpha(n) = \sum_i \left( \frac{d_{i+1}}{d_i}-1\right)^\alpha.$$
-/
noncomputable def h (α : ℝ) (n : ℕ) : ℝ :=
  ∑ i : Fin (n.divisors.card - 1),
    ((Nat.nth (· ∣ n) (i + 1) : ℝ) / Nat.nth (· ∣ n) i - 1) ^ α

section RealAndLogHelpers

/-- Elementary growth bound: `C * (log t)^D ≤ t` for all sufficiently large `t`. -/
private lemma exists_log_pow_le (D : ℕ) (C : ℝ) :
    ∃ T : ℝ, 10 ≤ T ∧ ∀ t : ℝ, T ≤ t → C * (Real.log t) ^ D ≤ t := by
  by_cases hD : D = 0
  · subst hD
    refine ⟨max 10 (max C 1), le_max_left _ _, fun t ht => ?_⟩
    simp only [pow_zero, mul_one]
    exact le_trans (le_trans (le_max_left C 1) (le_max_right 10 _)) ht
  · have hDpos : (0 : ℝ) < (2 * D : ℕ) := by exact_mod_cast (by omega : 0 < 2 * D)
    let C' : ℝ := max C 0
    let M : ℝ := C' * ((2 * D : ℕ) : ℝ) ^ D
    let T : ℝ := max 10 (M ^ 2 + 1)
    refine ⟨T, le_max_left _ _, fun t ht => ?_⟩
    have ht1 : 1 ≤ t := by
      have : (10 : ℝ) ≤ t := le_trans (le_max_left _ _) ht
      linarith
    have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
    have hlog_nonneg : 0 ≤ Real.log t := Real.log_nonneg ht1
    have hlog_bound : Real.log t ≤ ((2 * D : ℕ) : ℝ) * t ^ ((1 : ℝ) / ((2 * D : ℕ) : ℝ)) := by
      have hr : Real.log (t ^ ((1 : ℝ) / ((2 * D : ℕ) : ℝ))) =
          ((1 : ℝ) / ((2 * D : ℕ) : ℝ)) * Real.log t := by
        rw [Real.log_rpow htpos]
      have hsub := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos htpos ((1 : ℝ) / ((2 * D : ℕ) : ℝ)))
      rw [hr] at hsub
      have hmul := mul_le_mul_of_nonneg_left hsub (le_of_lt hDpos)
      have hne : ((2 * D : ℕ) : ℝ) ≠ 0 := ne_of_gt hDpos
      have hL : ((2 * D : ℕ) : ℝ) * ((1 : ℝ) / ((2 * D : ℕ) : ℝ) * Real.log t) = Real.log t := by
        field_simp
      linarith
    have hpow : (Real.log t) ^ D ≤ ((2 * D : ℕ) : ℝ) ^ D * Real.sqrt t := by
      have h1 := pow_le_pow_left₀ hlog_nonneg hlog_bound D
      rw [mul_pow, ← Real.rpow_natCast (t ^ _), ← Real.rpow_mul (le_of_lt htpos)] at h1
      have hexp : (1 : ℝ) / ((2 * D : ℕ) : ℝ) * (D : ℝ) = (1 : ℝ) / 2 := by
        have hDne : (D : ℝ) ≠ 0 := by exact_mod_cast hD
        push_cast
        field_simp
      rw [hexp, ← Real.sqrt_eq_rpow] at h1
      exact h1
    have hM_le : M ≤ Real.sqrt t := by
      have hM0 : 0 ≤ M := by positivity
      have hsq : M ^ 2 ≤ t := by
        have : M ^ 2 + 1 ≤ t := le_trans (le_max_right _ _) ht
        linarith
      calc M = Real.sqrt (M ^ 2) := (Real.sqrt_sq hM0).symm
        _ ≤ Real.sqrt t := Real.sqrt_le_sqrt hsq
    calc C * (Real.log t) ^ D
        ≤ C' * (Real.log t) ^ D :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hlog_nonneg D)
      _ ≤ C' * (((2 * D : ℕ) : ℝ) ^ D * Real.sqrt t) :=
          mul_le_mul_of_nonneg_left hpow (le_max_right _ _)
      _ = M * Real.sqrt t := by dsimp [M]; ring
      _ ≤ Real.sqrt t * Real.sqrt t :=
          mul_le_mul_of_nonneg_right hM_le (Real.sqrt_nonneg t)
      _ = t := Real.mul_self_sqrt (le_of_lt htpos)

/-- For `0 ≤ u ≤ 1/2`, `exp u - 1 ≤ 2 * u`. -/
private lemma exp_sub_one_le_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp u - 1 ≤ 2 * u := by
  have h1 : 1 - u ≤ Real.exp (-u) := by
    have := Real.add_one_le_exp (-u)
    linarith
  have h2 : (1 - u) * Real.exp u ≤ 1 := by
    calc (1 - u) * Real.exp u ≤ Real.exp (-u) * Real.exp u :=
          mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos u))
      _ = 1 := by rw [← Real.exp_add]; simp
  have hpos : (0 : ℝ) < 1 - u := by linarith
  have h3 : Real.exp u ≤ 2 := by
    have : (1 / 2 : ℝ) * Real.exp u ≤ 1 := by
      have := mul_le_mul_of_nonneg_right (show (1 / 2 : ℝ) ≤ 1 - u by linarith)
        (le_of_lt (Real.exp_pos u))
      linarith
    linarith
  have h4 : Real.exp u - 1 ≤ u * Real.exp u := by linarith
  have h5 : u * Real.exp u ≤ u * 2 := mul_le_mul_of_nonneg_left h3 hu0
  linarith

/-- For `1 ≤ x`, `x - 1 - log x ≤ (x - 1)^2`. -/
private lemma sub_one_sub_log_le_sq {x : ℝ} (hx : 1 ≤ x) :
    x - 1 - Real.log x ≤ (x - 1) ^ 2 := by
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have h1 : x⁻¹ ≤ Real.exp (-((x - 1) / x)) := by
    have h := Real.add_one_le_exp (-((x - 1) / x))
    have heq : -((x - 1) / x) + 1 = x⁻¹ := by
      have hne : x ≠ 0 := ne_of_gt hxpos
      field_simp
      ring
    rwa [heq] at h
  have h2 : Real.log (x⁻¹) ≤ -((x - 1) / x) := by
    calc Real.log (x⁻¹) ≤ Real.log (Real.exp (-((x - 1) / x))) :=
          Real.log_le_log (inv_pos.mpr hxpos) h1
      _ = -((x - 1) / x) := Real.log_exp _
  rw [Real.log_inv] at h2
  have hlog : (x - 1) / x ≤ Real.log x := by linarith
  have hsq : (x - 1) - (x - 1) / x = (x - 1) ^ 2 / x := by
    have hne : x ≠ 0 := ne_of_gt hxpos
    field_simp
  have hdiv : (x - 1) ^ 2 / x ≤ (x - 1) ^ 2 := div_le_self (sq_nonneg _) hx
  linarith

/-- Telescoping bound: `∑_{k=1}^M (1 / k^2 : ℝ) ≤ 2`. -/
private lemma sum_inv_sq_le_two (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 := by
  have hbound : ∀ N : ℕ, ∑ k ∈ Finset.Icc 1 (N + 1), (1 : ℝ) / (k : ℝ) ^ 2 ≤
      2 - 1 / ((N + 1 : ℕ) : ℝ) := by
    intro N
    induction N with
    | zero => norm_num
    | succ N ih =>
      have hIcc : Finset.Icc 1 (N + 2) = insert (N + 2) (Finset.Icc 1 (N + 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : N + 2 ∉ Finset.Icc 1 (N + 1) := by simp only [Finset.mem_Icc]; omega
      rw [hIcc, Finset.sum_insert hnot]
      have hpos1 : (0 : ℝ) < (N + 1 : ℕ) := by positivity
      have hpos2 : (0 : ℝ) < (N + 2 : ℕ) := by positivity
      have hstep : (1 : ℝ) / ((N + 2 : ℕ) : ℝ) ^ 2 ≤
          1 / ((N + 1 : ℕ) : ℝ) - 1 / ((N + 2 : ℕ) : ℝ) := by
        have hdiff : (1 : ℝ) / ((N + 1 : ℕ) : ℝ) - 1 / ((N + 2 : ℕ) : ℝ) =
            1 / (((N + 1 : ℕ) : ℝ) * ((N + 2 : ℕ) : ℝ)) := by
          have h1 : ((N + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hpos1
          have h2 : ((N + 2 : ℕ) : ℝ) ≠ 0 := ne_of_gt hpos2
          field_simp
          push_cast
          ring
        rw [hdiff]
        have hmul : ((N + 1 : ℕ) : ℝ) * ((N + 2 : ℕ) : ℝ) ≤ ((N + 2 : ℕ) : ℝ) ^ 2 := by
          rw [sq]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : N + 1 ≤ N + 2))
            (le_of_lt hpos2)
        exact one_div_le_one_div_of_le (mul_pos hpos1 hpos2) hmul
      linarith
  cases M with
  | zero => simp
  | succ N =>
    have h := hbound N
    have hpos : (0 : ℝ) ≤ 1 / ((N + 1 : ℕ) : ℝ) := by positivity
    linarith

/-- For `0 < u ≤ v`, `(v - u) / v ≤ log (v / u) ≤ (v - u) / u`. -/
private lemma log_div_bounds {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    (v - u) / v ≤ Real.log (v / u) ∧ Real.log (v / u) ≤ (v - u) / u := by
  have hv : 0 < v := lt_of_lt_of_le hu huv
  constructor
  · have h1 : u / v ≤ Real.exp (-((v - u) / v)) := by
      have h := Real.add_one_le_exp (-((v - u) / v))
      have heq : -((v - u) / v) + 1 = u / v := by
        have hne : v ≠ 0 := ne_of_gt hv
        field_simp
        ring
      rwa [heq] at h
    have h2 : Real.log (u / v) ≤ -((v - u) / v) := by
      calc Real.log (u / v) ≤ Real.log (Real.exp (-((v - u) / v))) :=
            Real.log_le_log (div_pos hu hv) h1
        _ = -((v - u) / v) := Real.log_exp _
    rw [Real.log_div (ne_of_gt hu) (ne_of_gt hv)] at h2
    rw [Real.log_div (ne_of_gt hv) (ne_of_gt hu)]
    linarith
  · have h := Real.log_le_sub_one_of_pos (div_pos hv hu)
    have heq : v / u - 1 = (v - u) / u := by
      have hne : u ≠ 0 := ne_of_gt hu
      field_simp
    rwa [heq] at h

end RealAndLogHelpers

section CoveringLemma

/-- `E : Finset ℕ` is a `δ`-covered divisor set of `M` on log-interval `[A, B]` when every
`d ∈ E` is positive and divides `M`, `A, B` are realized in `log '' E`, and every `t ∈ [A, B]`
lies in `[log d - δ, log d]` for some `d ∈ E`. -/
private def IsDivCovered (M : ℕ) (E : Finset ℕ) (δ A B : ℝ) : Prop :=
  (∀ d ∈ E, 0 < d ∧ d ∣ M) ∧
  (∃ dA ∈ E, Real.log (dA : ℝ) = A) ∧
  (∃ dB ∈ E, Real.log (dB : ℝ) = B) ∧
  (∀ t : ℝ, A ≤ t → t ≤ B → ∃ d ∈ E, t ≤ Real.log (d : ℝ) ∧ Real.log (d : ℝ) ≤ t + δ)

private lemma isDivCovered_base (δ : ℝ) (hδ : 0 ≤ δ) :
    IsDivCovered 1 {1} δ 0 0 := by
  refine ⟨?_, ⟨1, by simp, by simp⟩, ⟨1, by simp, by simp⟩, ?_⟩
  · intro d hd
    rw [Finset.mem_singleton.mp hd]
    exact ⟨Nat.one_pos, dvd_refl 1⟩
  · intro t ht1 ht2
    refine ⟨1, by simp, ?_, ?_⟩ <;> simp <;> linarith

/-- Multiplicative step of the seeded covering lemma: given `E` covering `[A, B]` in `M`,
and positive `u ≤ v` both dividing `M'`, if `log(v/u) ≤ B - A + δ`, then
`(E * u) ∪ (E * v)` covers `[A + log u, B + log v]` in `M * M'`. -/
private lemma isDivCovered_mul_pair {M M' u v : ℕ} {E : Finset ℕ} {δ A B : ℝ}
    (hcov : IsDivCovered M E δ A B)
    (hu : 0 < u) (huv : u ≤ v) (huM' : u ∣ M') (hvM' : v ∣ M')
    (hstep : Real.log (v : ℝ) - Real.log (u : ℝ) ≤ B - A + δ) :
    IsDivCovered (M * M') (E.image (· * u) ∪ E.image (· * v)) δ
      (A + Real.log (u : ℝ)) (B + Real.log (v : ℝ)) := by
  obtain ⟨hE, ⟨dA, hdA, hlogA⟩, ⟨dB, hdB, hlogB⟩, hdense⟩ := hcov
  have hv : 0 < v := lt_of_lt_of_le hu huv
  have huR : (0 : ℝ) < u := by exact_mod_cast hu
  have hvR : (0 : ℝ) < v := by exact_mod_cast hv
  have hlu_le_lv : Real.log (u : ℝ) ≤ Real.log (v : ℝ) :=
    Real.log_le_log huR (by exact_mod_cast huv)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d hd
    rcases Finset.mem_union.mp hd with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨e, he, rfl⟩
      exact ⟨Nat.mul_pos (hE e he).1 hu, mul_dvd_mul (hE e he).2 huM'⟩
    · rcases Finset.mem_image.mp h2 with ⟨e, he, rfl⟩
      exact ⟨Nat.mul_pos (hE e he).1 hv, mul_dvd_mul (hE e he).2 hvM'⟩
  · refine ⟨dA * u, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨dA, hdA, rfl⟩), ?_⟩
    rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast (hE dA hdA).1.ne') (ne_of_gt huR), hlogA]
  · refine ⟨dB * v, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨dB, hdB, rfl⟩), ?_⟩
    rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast (hE dB hdB).1.ne') (ne_of_gt hvR), hlogB]
  · intro t ht1 ht2
    by_cases hle : t ≤ B + Real.log (u : ℝ)
    · obtain ⟨e, he, he1, he2⟩ := hdense (t - Real.log (u : ℝ)) (by linarith) (by linarith)
      refine ⟨e * u, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, he, rfl⟩), ?_, ?_⟩
      · rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast (hE e he).1.ne') (ne_of_gt huR)]
        linarith
      · rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast (hE e he).1.ne') (ne_of_gt huR)]
        linarith
    · by_cases hmid : t ≤ A + Real.log (v : ℝ)
      · refine ⟨dA * v, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨dA, hdA, rfl⟩), ?_, ?_⟩
        · rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast (hE dA hdA).1.ne') (ne_of_gt hvR),
            hlogA]
          exact hmid
        · rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast (hE dA hdA).1.ne') (ne_of_gt hvR),
            hlogA]
          linarith
      · obtain ⟨e, he, he1, he2⟩ := hdense (t - Real.log (v : ℝ)) (by linarith) (by linarith)
        refine ⟨e * v, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, he, rfl⟩), ?_, ?_⟩
        · rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast (hE e he).1.ne') (ne_of_gt hvR)]
          linarith
        · rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast (hE e he).1.ne') (ne_of_gt hvR)]
          linarith

/-- Fold a list of pairs `(u, v)` with ambient factors `m'` over an existing covered divisor set. -/
private lemma isDivCovered_fold_pairs (L : List (ℕ × ℕ × ℕ))
    (hL : ∀ x ∈ L, 0 < x.2.1 ∧ x.2.1 ≤ x.2.2 ∧ x.2.1 ∣ x.1 ∧ x.2.2 ∣ x.1)
    {M : ℕ} {E : Finset ℕ} {δ A B : ℝ}
    (hcov : IsDivCovered M E δ A B)
    (hsteps : ∀ x ∈ L, Real.log (x.2.2 : ℝ) - Real.log (x.2.1 : ℝ) ≤ B - A + δ) :
    ∃ E' : Finset ℕ,
      IsDivCovered (M * (L.map Prod.fst).prod) E' δ
        (A + (L.map (fun x => Real.log (x.2.1 : ℝ))).sum)
        (B + (L.map (fun x => Real.log (x.2.2 : ℝ))).sum) := by
  induction L generalizing M E A B with
  | nil =>
    exact ⟨E, by simpa using hcov⟩
  | cons x xs ih =>
    rcases x with ⟨M', u, v⟩
    have hx := hL (M', u, v) (List.mem_cons_self ..)
    have hstep := hsteps (M', u, v) (List.mem_cons_self ..)
    have hcov1 := isDivCovered_mul_pair hcov hx.1 hx.2.1 hx.2.2.1 hx.2.2.2 hstep
    have hlu_le_lv : Real.log (u : ℝ) ≤ Real.log (v : ℝ) :=
      Real.log_le_log (by exact_mod_cast hx.1) (by exact_mod_cast hx.2.1)
    have hsteps_xs : ∀ y ∈ xs, Real.log (y.2.2 : ℝ) - Real.log (y.2.1 : ℝ) ≤
        (B + Real.log (v : ℝ)) - (A + Real.log (u : ℝ)) + δ := by
      intro y hy
      have := hsteps y (List.mem_cons_of_mem _ hy)
      linarith
    obtain ⟨E', hcov'⟩ := ih (fun y hy => hL y (List.mem_cons_of_mem _ hy)) hcov1 hsteps_xs
    refine ⟨E', ?_⟩
    have hM : M * (M' * (xs.map Prod.fst).prod) = M * M' * (xs.map Prod.fst).prod :=
      (mul_assoc M M' _).symm
    have hA : A + (Real.log (u : ℝ) + (xs.map (fun x => Real.log (x.2.1 : ℝ))).sum) =
        A + Real.log (u : ℝ) + (xs.map (fun x => Real.log (x.2.1 : ℝ))).sum := by ring
    have hB : B + (Real.log (v : ℝ) + (xs.map (fun x => Real.log (x.2.2 : ℝ))).sum) =
        B + Real.log (v : ℝ) + (xs.map (fun x => Real.log (x.2.2 : ℝ))).sum := by ring
    simpa only [List.map_cons, List.prod_cons, List.sum_cons, hM, hA, hB] using hcov'

end CoveringLemma

section IteratedDiffMVT

/-- Iterated forward finite difference along a list of step sizes. -/
private def iterDiff : List ℝ → (ℝ → ℝ) → ℝ → ℝ
  | [], f, x => f x
  | h :: hs, f, x => iterDiff hs f (x + h) - iterDiff hs f x

private lemma iterDiff_hasDerivAt (hs : List ℝ) (hpos : ∀ h ∈ hs, 0 < h)
    {f f' : ℝ → ℝ} (hderiv : ∀ y, 0 < y → HasDerivAt f (f' y) y)
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt (iterDiff hs f) (iterDiff hs f' x) x := by
  induction hs generalizing x with
  | nil => exact hderiv x hx
  | cons h hs ih =>
    have hh : 0 < h := hpos h (List.mem_cons_self ..)
    have hpos' : ∀ a ∈ hs, 0 < a := fun a ha => hpos a (List.mem_cons_of_mem _ ha)
    have h1 : HasDerivAt (fun y => iterDiff hs f (y + h)) (iterDiff hs f' (x + h)) x := by
      have hc := (ih hpos' (by linarith : 0 < x + h)).comp x ((hasDerivAt_id x).add_const h)
      simpa only [Function.comp_def, id_eq, mul_one] using hc
    have h2 : HasDerivAt (iterDiff hs f) (iterDiff hs f' x) x := ih hpos' hx
    exact h1.sub h2

/-- `j`-fold Mean Value Theorem for `iterDiff`. -/
private lemma iterDiff_mvt (hs : List ℝ) (hpos : ∀ h ∈ hs, 0 < h)
    (F : ℕ → ℝ → ℝ) (hderiv : ∀ i y, 0 < y → HasDerivAt (F i) (F (i + 1) y) y)
    {x : ℝ} (hx : 0 < x) :
    ∃ ξ ∈ Set.Icc x (x + hs.sum), iterDiff hs (F 0) x = hs.prod * F hs.length ξ := by
  induction hs generalizing F x with
  | nil =>
    exact ⟨x, ⟨le_refl x, by simp⟩, by simp [iterDiff]⟩
  | cons h hs ih =>
    have hh : 0 < h := hpos h (List.mem_cons_self ..)
    have hpos' : ∀ a ∈ hs, 0 < a := fun a ha => hpos a (List.mem_cons_of_mem _ ha)
    have hdiff : ∀ y ∈ Set.Icc x (x + h),
        HasDerivAt (iterDiff hs (F 0)) (iterDiff hs (F 1) y) y :=
      fun y hy => iterDiff_hasDerivAt hs hpos' (hderiv 0) (lt_of_lt_of_le hx hy.1)
    have hcont : ContinuousOn (iterDiff hs (F 0)) (Set.Icc x (x + h)) :=
      fun y hy => (hdiff y hy).continuousAt.continuousWithinAt
    have hd : DifferentiableOn ℝ (iterDiff hs (F 0)) (Set.Ioo x (x + h)) :=
      fun y hy => (hdiff y (Set.Ioo_subset_Icc_self hy)).differentiableAt.differentiableWithinAt
    obtain ⟨u, hu, hslope⟩ := exists_deriv_eq_slope (iterDiff hs (F 0)) (by linarith : x < x + h)
      hcont hd
    have hdu : deriv (iterDiff hs (F 0)) u = iterDiff hs (F 1) u :=
      (hdiff u (Set.Ioo_subset_Icc_self hu)).deriv
    rw [hdu] at hslope
    have hstep : iterDiff (h :: hs) (F 0) x = h * iterDiff hs (F 1) u := by
      dsimp only [iterDiff]
      have hne : (x + h) - x ≠ 0 := by linarith
      have hsub : (x + h) - x = h := by ring
      rw [hsub] at hslope
      have := congrArg (· * h) hslope
      field_simp [ne_of_gt hh] at this
      linarith
    obtain ⟨ξ, hξ, hξeq⟩ := ih hpos' (fun i => F (i + 1)) (fun i => hderiv (i + 1))
      (lt_trans hx hu.1)
    refine ⟨ξ, ⟨le_trans (le_of_lt hu.1) hξ.1, ?_⟩, ?_⟩
    · simp only [List.sum_cons]
      have : u ≤ x + h := le_of_lt hu.2
      linarith [hξ.2]
    · simp only [List.prod_cons, List.length_cons]
      rw [hstep, hξeq]
      have : F (hs.length + 1) ξ = F (hs.length + 1) ξ := rfl
      ring

/-- Higher derivatives of `Real.log` on `(0, ∞)`. -/
private noncomputable def logDerivSeq : ℕ → ℝ → ℝ
  | 0, x => Real.log x
  | k + 1, x => (-1 : ℝ) ^ k * (k.factorial : ℝ) / x ^ (k + 1)

private lemma logDerivSeq_hasDerivAt (i : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (logDerivSeq i) (logDerivSeq (i + 1) x) x := by
  cases i with
  | zero =>
    have h := Real.hasDerivAt_log (ne_of_gt hx)
    have hfun : logDerivSeq 0 = Real.log := funext fun _ => rfl
    rw [hfun]
    simpa [logDerivSeq, one_div] using h
  | succ k =>
    have hxne : x ≠ 0 := ne_of_gt hx
    have hpow : HasDerivAt (fun y : ℝ => y ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * x ^ k) x :=
      hasDerivAt_pow (k + 1) x
    have hinv : HasDerivAt (fun y : ℝ => (y ^ (k + 1))⁻¹)
        (-(((k + 1 : ℕ) : ℝ) * x ^ k) / (x ^ (k + 1)) ^ 2) x :=
      hpow.inv (pow_ne_zero (k + 1) hxne)
    have hmul := hinv.const_mul ((-1 : ℝ) ^ k * (k.factorial : ℝ))
    have hfun : (fun y : ℝ => (-1 : ℝ) ^ k * (k.factorial : ℝ) * (y ^ (k + 1))⁻¹) =
        logDerivSeq (k + 1) := by
      funext y; simp [logDerivSeq, div_eq_mul_inv]
    rw [hfun] at hmul
    convert hmul using 1
    simp only [logDerivSeq, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    field_simp [hxne]

/-- The two alternating products of a cube `a + {0, h_1} + ... + {0, h_j}`. -/
private def cubeProd : ℕ → List ℕ → ℕ × ℕ
  | a, [] => (a, 1)
  | a, h :: hs =>
    let p1 := cubeProd a hs
    let p2 := cubeProd (a + h) hs
    (p1.1 * p2.2, p1.2 * p2.1)

/-- The finite set of all elements of the cube `a + {0, h_1} + ... + {0, h_j}`. -/
private def cubeFinset : ℕ → List ℕ → Finset ℕ
  | a, [] => {a}
  | a, h :: hs => cubeFinset a hs ∪ cubeFinset (a + h) hs

private lemma cubeFinset_card_le (a : ℕ) (hs : List ℕ) :
    (cubeFinset a hs).card ≤ 2 ^ hs.length := by
  induction hs generalizing a with
  | nil => simp [cubeFinset]
  | cons h hs ih =>
    simp only [cubeFinset, List.length_cons, pow_succ]
    calc (cubeFinset a hs ∪ cubeFinset (a + h) hs).card
        ≤ (cubeFinset a hs).card + (cubeFinset (a + h) hs).card := Finset.card_union_le _ _
      _ ≤ 2 ^ hs.length + 2 ^ hs.length := Nat.add_le_add (ih a) (ih (a + h))
      _ = 2 ^ hs.length * 2 := by ring

private lemma cubeProd_pos {a : ℕ} (ha : 0 < a) (hs : List ℕ) :
    0 < (cubeProd a hs).1 ∧ 0 < (cubeProd a hs).2 := by
  induction hs generalizing a with
  | nil => exact ⟨ha, Nat.one_pos⟩
  | cons h hs ih =>
    have h1 := ih ha
    have h2 := ih (show 0 < a + h by omega)
    exact ⟨Nat.mul_pos h1.1 h2.2, Nat.mul_pos h1.2 h2.1⟩

private lemma cubeProd_mul_eq_prod {a : ℕ} {hs : List ℕ}
    (hcard : (cubeFinset a hs).card = 2 ^ hs.length) :
    (cubeProd a hs).1 * (cubeProd a hs).2 = ∏ x ∈ cubeFinset a hs, x := by
  induction hs generalizing a with
  | nil => simp [cubeProd, cubeFinset]
  | cons h hs ih =>
    simp only [cubeFinset, List.length_cons, pow_succ] at hcard ⊢
    have hle1 := cubeFinset_card_le a hs
    have hle2 := cubeFinset_card_le (a + h) hs
    have hunion := Finset.card_union_add_card_inter (cubeFinset a hs) (cubeFinset (a + h) hs)
    have hc1 : (cubeFinset a hs).card = 2 ^ hs.length := by omega
    have hc2 : (cubeFinset (a + h) hs).card = 2 ^ hs.length := by omega
    have hinter : (cubeFinset a hs ∩ cubeFinset (a + h) hs).card = 0 := by omega
    have hdisj : Disjoint (cubeFinset a hs) (cubeFinset (a + h) hs) :=
      Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hinter)
    rw [Finset.prod_union hdisj, ← ih hc1, ← ih hc2]
    dsimp only [cubeProd]
    ring

private lemma cubeProd_log_diff {a : ℕ} (ha : 0 < a) (hs : List ℕ) :
    Real.log ((cubeProd a hs).1 : ℝ) - Real.log ((cubeProd a hs).2 : ℝ) =
      (-1 : ℝ) ^ hs.length * iterDiff (hs.map (Nat.cast : ℕ → ℝ)) Real.log (a : ℝ) := by
  induction hs generalizing a with
  | nil => simp [cubeProd, iterDiff]
  | cons h hs ih =>
    have h1 := cubeProd_pos ha hs
    have h2 := cubeProd_pos (show 0 < a + h by omega) hs
    have h1' := ih ha
    have h2' := ih (show 0 < a + h by omega)
    dsimp only [cubeProd]
    rw [Nat.cast_mul, Nat.cast_mul,
      Real.log_mul (by exact_mod_cast h1.1.ne') (by exact_mod_cast h2.2.ne'),
      Real.log_mul (by exact_mod_cast h1.2.ne') (by exact_mod_cast h2.1.ne')]
    simp only [List.map_cons, iterDiff, List.length_cons, pow_succ]
    rw [Nat.cast_add] at h2'
    linarith

private lemma cubeFinset_bounds (a : ℕ) (hs : List ℕ) :
    a ∈ cubeFinset a hs ∧ a + hs.sum ∈ cubeFinset a hs ∧
      ∀ x ∈ cubeFinset a hs, a ≤ x ∧ x ≤ a + hs.sum := by
  induction hs generalizing a with
  | nil => simp [cubeFinset]
  | cons h hs ih =>
    obtain ⟨ha1, hs1, hb1⟩ := ih a
    obtain ⟨ha2, hs2, hb2⟩ := ih (a + h)
    refine ⟨Finset.mem_union_left _ ha1, ?_, ?_⟩
    · simp only [cubeFinset, List.sum_cons]
      have : a + (h + hs.sum) = a + h + hs.sum := by omega
      rw [this]
      exact Finset.mem_union_right _ hs2
    · intro x hx
      simp only [cubeFinset, Finset.mem_union, List.sum_cons] at hx ⊢
      rcases hx with h1 | h2
      · obtain ⟨l, r⟩ := hb1 x h1; omega
      · obtain ⟨l, r⟩ := hb2 x h2; omega

/-- Log ratio of the cube pair `(min e o, max e o)` for a cube of length `j ≥ 1` inside `(m, 8m]`. -/
private lemma cubeProd_log_ratio_bounds {a m : ℕ} {hs : List ℕ}
    (hm : 0 < m) (hj : 1 ≤ hs.length) (hpos : ∀ h ∈ hs, 1 ≤ h)
    (hmem : ∀ x ∈ cubeFinset a hs, m < x ∧ x ≤ 8 * m) :
    let e := (cubeProd a hs).1
    let o := (cubeProd a hs).2
    let u := min e o
    let v := max e o
    0 < u ∧ u ≤ v ∧
      (((hs.length - 1).factorial : ℝ) * (hs.prod : ℝ) / ((8 * m : ℕ) : ℝ) ^ hs.length ≤
        Real.log (v : ℝ) - Real.log (u : ℝ)) ∧
      (Real.log (v : ℝ) - Real.log (u : ℝ) ≤
        ((hs.length - 1).factorial : ℝ) * (hs.prod : ℝ) / (m : ℝ) ^ hs.length) := by
  have hb := cubeFinset_bounds a hs
  have ha_gt : m < a := (hmem a hb.1).1
  have ha_pos : 0 < a := lt_trans hm ha_gt
  have hmax_le : a + hs.sum ≤ 8 * m := (hmem (a + hs.sum) hb.2.1).2
  have hposR : ∀ h ∈ hs.map (Nat.cast : ℕ → ℝ), 0 < h := by
    intro h hh
    rcases List.mem_map.mp hh with ⟨k, hk, rfl⟩
    have hk1 : 1 ≤ k := hpos k hk
    exact_mod_cast (show 0 < k by omega)
  have ha_posR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos
  obtain ⟨ξ, hξ, hξeq⟩ := iterDiff_mvt (hs.map (Nat.cast : ℕ → ℝ)) hposR logDerivSeq
    (fun i _ hy => logDerivSeq_hasDerivAt i hy) ha_posR
  have hlog_eq := cubeProd_log_diff ha_pos hs
  have hlen : (hs.map (Nat.cast : ℕ → ℝ)).length = hs.length := List.length_map _
  have hprod : (hs.map (Nat.cast : ℕ → ℝ)).prod = (hs.prod : ℝ) := by
    induction hs with
    | nil => simp
    | cons h hs ih => simp
  have hsum : (hs.map (Nat.cast : ℕ → ℝ)).sum = (hs.sum : ℝ) := by
    induction hs with
    | nil => simp
    | cons h hs ih => simp
  rw [hlen, hprod] at hξeq
  rw [hsum] at hξ
  have hξ_lo : (m : ℝ) < ξ := lt_of_lt_of_le (by exact_mod_cast ha_gt) hξ.1
  have hξ_pos : 0 < ξ := lt_trans (by exact_mod_cast hm) hξ_lo
  have hξ_hi : ξ ≤ ((8 * m : ℕ) : ℝ) := by
    refine le_trans hξ.2 ?_
    exact_mod_cast hmax_le
  have hderiv_abs : |logDerivSeq hs.length ξ| =
      ((hs.length - 1).factorial : ℝ) / ξ ^ hs.length := by
    obtain ⟨k, hk⟩ : ∃ k, hs.length = k + 1 := ⟨hs.length - 1, by omega⟩
    rw [hk]
    have hfac_nn : (0 : ℝ) ≤ (k.factorial : ℝ) := Nat.cast_nonneg _
    simp only [logDerivSeq, Nat.add_sub_cancel, abs_div, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul, abs_of_nonneg hfac_nn, abs_of_pos (pow_pos hξ_pos (k + 1))]
  have hdiff_abs : |Real.log ((cubeProd a hs).1 : ℝ) - Real.log ((cubeProd a hs).2 : ℝ)| =
      ((hs.length - 1).factorial : ℝ) * (hs.prod : ℝ) / ξ ^ hs.length := by
    rw [hlog_eq, show iterDiff (hs.map (Nat.cast : ℕ → ℝ)) Real.log (a : ℝ) =
      iterDiff (hs.map (Nat.cast : ℕ → ℝ)) (logDerivSeq 0) (a : ℝ) from rfl, hξeq]
    have hprod_nn : (0 : ℝ) ≤ (hs.prod : ℝ) := Nat.cast_nonneg _
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_mul,
      abs_of_nonneg hprod_nn, hderiv_abs]
    ring
  have hp := cubeProd_pos ha_pos hs
  have hminmax : Real.log ((max (cubeProd a hs).1 (cubeProd a hs).2 : ℕ) : ℝ) -
      Real.log ((min (cubeProd a hs).1 (cubeProd a hs).2 : ℕ) : ℝ) =
      |Real.log ((cubeProd a hs).1 : ℝ) - Real.log ((cubeProd a hs).2 : ℝ)| := by
    rcases le_total (cubeProd a hs).1 (cubeProd a hs).2 with hle | hle
    · rw [max_eq_right hle, min_eq_left hle, abs_of_nonpos]
      · ring
      · have h1 : (0 : ℝ) < ((cubeProd a hs).1 : ℝ) := by exact_mod_cast hp.1
        have h2 : ((cubeProd a hs).1 : ℝ) ≤ ((cubeProd a hs).2 : ℝ) := by exact_mod_cast hle
        have := Real.log_le_log h1 h2
        linarith
    · rw [max_eq_left hle, min_eq_right hle, abs_of_nonneg]
      have h1 : (0 : ℝ) < ((cubeProd a hs).2 : ℝ) := by exact_mod_cast hp.2
      have h2 : ((cubeProd a hs).2 : ℝ) ≤ ((cubeProd a hs).1 : ℝ) := by exact_mod_cast hle
      have := Real.log_le_log h1 h2
      linarith
  refine ⟨lt_min hp.1 hp.2, min_le_max, ?_, ?_⟩
  · rw [hminmax, hdiff_abs]
    exact div_le_div_of_nonneg_left (by positivity) (pow_pos hξ_pos _)
      (pow_le_pow_left₀ (le_of_lt hξ_pos) hξ_hi _)
  · rw [hminmax, hdiff_abs]
    exact div_le_div_of_nonneg_left (by positivity) (pow_pos (by exact_mod_cast hm) _)
      (pow_le_pow_left₀ (by positivity) (le_of_lt hξ_lo) _)

end IteratedDiffMVT

section PrimeCubesPigeonhole

/-- Primes in `(m, 8 * m]`. -/
private def primesOct (m : ℕ) : Finset ℕ :=
  (Finset.Ioc m (8 * m)).filter Nat.Prime

/-- Elementary lower bound from Chebyshev's theorem: `0.45 * m ≤ θ(m)` for all `m ≥ 10000`. -/
private lemma theta_ge_045 {m : ℕ} (hm : 10000 ≤ m) :
    0.45 * (m : ℝ) ≤ Chebyshev.theta m := by
  have hmR : (10000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < m := by linarith
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hth := Chebyshev.theta_ge m
  have hlog100 : Real.log 100 ≤ 5 := by
    have h1 : (100 : ℝ) ≤ Real.exp 5 := by
      have hexp := Real.exp_one_gt_d9
      have h5 : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
      have hpow : (2.7 : ℝ) ^ 5 ≤ Real.exp 1 ^ 5 :=
        pow_le_pow_left₀ (by norm_num) (by linarith) 5
      rw [h5]
      norm_num at hpow ⊢
      linarith
    calc Real.log 100 ≤ Real.log (Real.exp 5) := Real.log_le_log (by norm_num) h1
      _ = 5 := Real.log_exp 5
  have hlogm1 : Real.log ((m + 1 : ℕ) : ℝ) ≤ 0.02 * (m : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((m + 1 : ℕ) : ℝ) / 100 by positivity)
    rw [Real.log_div (by positivity) (by norm_num)] at h
    push_cast at h ⊢
    linarith
  have hsqrt_m : 2 * Real.sqrt (m : ℝ) * Real.log (m : ℝ) ≤ 0.2 * (m : ℝ) := by
    have hs : (100 : ℝ) ≤ Real.sqrt (m : ℝ) := by
      calc (100 : ℝ) = Real.sqrt (100 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt (m : ℝ) := Real.sqrt_le_sqrt (by linarith)
    have hrt : Real.log (m : ℝ) ≤ 0.1 * Real.sqrt (m : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < Real.sqrt (m : ℝ) / 100 by positivity)
      rw [Real.log_div (by linarith) (by norm_num)] at h
      have hlog_sq : Real.log (m : ℝ) = 2 * Real.log (Real.sqrt (m : ℝ)) := by
        rw [Real.log_sqrt (le_of_lt hm_pos)]; ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left hrt (show 0 ≤ 2 * Real.sqrt (m : ℝ) by positivity)
    have hsq : 2 * Real.sqrt (m : ℝ) * (0.1 * Real.sqrt (m : ℝ)) = 0.2 * (m : ℝ) := by
      calc 2 * Real.sqrt (m : ℝ) * (0.1 * Real.sqrt (m : ℝ))
          = 0.2 * (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) := by ring
        _ = 0.2 * (m : ℝ) := by rw [Real.mul_self_sqrt (le_of_lt hm_pos)]
    linarith
  push_cast at hlogm1
  nlinarith

/-- Chebyshev lower bound: for sufficiently large `m`, `(m, 8m]` contains at least `m / log m` primes. -/
private lemma exists_primesOct_card_ge :
    ∃ M0 : ℕ, 16 ≤ M0 ∧ ∀ m : ℕ, M0 ≤ m → (m : ℝ) / Real.log (m : ℝ) ≤ (primesOct m).card := by
  refine ⟨10000, by omega, fun m hm => ?_⟩
  have hmR : (10000 : ℝ) ≤ m := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < m := by linarith
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith)
  have hlog8m : Real.log ((8 * m : ℕ) : ℝ) ≤ 2 * Real.log (m : ℝ) := by
    have h8 : ((8 * m : ℕ) : ℝ) ≤ (m : ℝ) ^ 2 := by push_cast; nlinarith
    calc Real.log ((8 * m : ℕ) : ℝ) ≤ Real.log ((m : ℝ) ^ 2) :=
          Real.log_le_log (by positivity) h8
      _ = 2 * Real.log (m : ℝ) := by rw [Real.log_pow]; ring
  -- Lower bound θ(8m) - θ(m) ≥ 2 * m
  have htheta8 := theta_ge_045 (show 10000 ≤ 8 * m by omega)
  have htheta1 := Chebyshev.theta_le_log4_mul_x (x := (m : ℝ)) (by positivity)
  have hlog4 : Real.log 4 < 1.4 := by
    have h1 : Real.log 2 < 0.7 := by linarith [Real.log_two_lt_d9]
    have h2 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
    linarith
  have htheta_diff : 2 * (m : ℝ) ≤ Chebyshev.theta ((8 * m : ℕ) : ℝ) - Chebyshev.theta (m : ℝ) := by
    have h8cast : 0.45 * ((8 * m : ℕ) : ℝ) = 3.6 * (m : ℝ) := by push_cast; ring
    nlinarith
  -- Relate θ(8m) - θ(m) to ∑_{p ∈ primesOct m} log p
  have hsum_eq : Chebyshev.theta ((8 * m : ℕ) : ℝ) - Chebyshev.theta (m : ℝ) =
      ∑ p ∈ primesOct m, Real.log (p : ℝ) := by
    rw [Chebyshev.theta_eq_sum_primesLE_log (8 * m), Chebyshev.theta_eq_sum_primesLE_log m]
    have hsub : Nat.primesLE m ⊆ Nat.primesLE (8 * m) := by
      intro p hp
      rw [Nat.mem_primesLE] at hp ⊢
      exact ⟨by omega, hp.2⟩
    have hsdiff : Nat.primesLE (8 * m) \ Nat.primesLE m = primesOct m := by
      ext p
      simp only [Finset.mem_sdiff, Nat.mem_primesLE, primesOct, Finset.mem_filter, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨h8, hp⟩, hnot⟩
        refine ⟨⟨?_, h8⟩, hp⟩
        by_contra hle
        exact hnot ⟨by omega, hp⟩
      · rintro ⟨⟨h1, h8⟩, hp⟩
        exact ⟨⟨h8, hp⟩, fun h => by omega⟩
    rw [← hsdiff, Finset.sum_sdiff_eq_sub hsub]
  have hsum_le : ∑ p ∈ primesOct m, Real.log (p : ℝ) ≤
      ((primesOct m).card : ℝ) * Real.log ((8 * m : ℕ) : ℝ) := by
    calc ∑ p ∈ primesOct m, Real.log (p : ℝ)
        ≤ ∑ _p ∈ primesOct m, Real.log ((8 * m : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp_mem := Finset.mem_filter.mp hp
          have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp_mem.2.pos
          exact Real.log_le_log hp_pos (by exact_mod_cast (Finset.mem_Ioc.mp hp_mem.1).2)
      _ = ((primesOct m).card : ℝ) * Real.log ((8 * m : ℕ) : ℝ) := by
          simp
  rw [div_le_iff₀ hlogm_pos]
  have h1 : 2 * (m : ℝ) ≤ ((primesOct m).card : ℝ) * (2 * Real.log (m : ℝ)) :=
    calc 2 * (m : ℝ) ≤ ∑ p ∈ primesOct m, Real.log (p : ℝ) := hsum_eq ▸ htheta_diff
      _ ≤ ((primesOct m).card : ℝ) * Real.log ((8 * m : ℕ) : ℝ) := hsum_le
      _ ≤ ((primesOct m).card : ℝ) * (2 * Real.log (m : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog8m (Nat.cast_nonneg _)
  linarith

/-- One step of the 1D pigeonhole cube construction: given `R ≥ 8` elements of `B ⊆ (m, 8m]`
with pairwise disjoint cubes for `hs`, produces a step `1 ≤ h ≤ 42 * m / R` and a subset `B'`
of size `≥ R^2 / (252 * m)` with pairwise disjoint cubes for `h :: hs`. -/
private lemma cube_pigeonhole_step {m : ℕ} {hs : List ℕ} {B : Finset ℕ}
    (hm : 1 ≤ m) (hR : 8 ≤ B.card)
    (hB_sub : ∀ a ∈ B, cubeFinset a hs ⊆ primesOct m)
    (hB_card : ∀ a ∈ B, (cubeFinset a hs).card = 2 ^ hs.length)
    (hB_disj : (B : Set ℕ).PairwiseDisjoint (fun a => cubeFinset a hs)) :
    ∃ (h : ℕ) (B' : Finset ℕ),
      1 ≤ h ∧ (h : ℝ) ≤ 42 * (m : ℝ) / (B.card : ℝ) ∧
      ((B.card : ℝ) ^ 2 / (252 * (m : ℝ)) ≤ (B'.card : ℝ)) ∧
      (∀ a ∈ B', cubeFinset a (h :: hs) ⊆ primesOct m) ∧
      (∀ a ∈ B', (cubeFinset a (h :: hs)).card = 2 ^ (h :: hs).length) ∧
      ((B' : Set ℕ).PairwiseDisjoint (fun a => cubeFinset a (h :: hs))) := by
  let L := B.sort (· ≤ ·)
  have hL_len : L.length = B.card := B.length_sort (· ≤ ·)
  have hL_sorted : L.Pairwise (· < ·) :=
    ((B.pairwise_sort (· ≤ ·)).and (B.sort_nodup (· ≤ ·))).imp fun ⟨hle, hne⟩ => lt_of_le_of_ne hle hne
  have hL_mem : ∀ i (hi : i < L.length), L[i] ∈ B := fun i hi =>
    (B.mem_sort (· ≤ ·)).mp (List.getElem_mem hi)
  have hL_lt : ∀ i j (hi : i < L.length) (hj : j < L.length), i < j → L[i] < L[j] :=
    fun i j hi hj hij => List.pairwise_iff_getElem.mp hL_sorted i j hi hj hij
  let Mp : ℕ := B.card / 2
  have hMp_pos : 4 ≤ Mp := by omega
  have hMp2 : 2 * Mp ≤ L.length := by rw [hL_len]; exact Nat.mul_div_le B.card 2
  -- Gaps g i = L[2*i+1] - L[2*i] for i ∈ range Mp
  let g : ℕ → ℕ := fun i =>
    if h : 2 * i + 1 < L.length then L[2 * i + 1] - L[2 * i] else 0
  have hg_pos : ∀ i ∈ Finset.range Mp, 1 ≤ g i := by
    intro i hi
    have hi' : i < Mp := Finset.mem_range.mp hi
    have hlt : 2 * i + 1 < L.length := by omega
    simp only [g, hlt, ↓reduceDIte]
    have := hL_lt (2 * i) (2 * i + 1) (by omega) hlt (by omega)
    omega
  have hsum_gaps : ∑ i ∈ Finset.range Mp, g i ≤ 7 * m := by
    have htel : ∀ k (hk : k ≤ Mp),
        ∑ i ∈ Finset.range k, g i ≤
          if hk0 : 0 < k then L[2 * k - 1]'(by omega) - L[0]'(by omega) else 0 := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [Finset.sum_range_succ]
        have hlt : 2 * k + 1 < L.length := by omega
        have hgk : g k = L[2 * k + 1] - L[2 * k] := by simp only [g, hlt, ↓reduceDIte]
        rw [hgk]
        by_cases hk0 : k = 0
        · subst hk0; simp
        · have ih' := ih (by omega)
          have hposk : 0 < k := by omega
          simp only [hposk, ↓reduceDIte] at ih'
          have hposk1 : 0 < k + 1 := Nat.succ_pos k
          simp only [hposk1, ↓reduceDIte]
          have hle1 : L[2 * k - 1]'(by omega) ≤ L[2 * k]'(by omega) :=
            le_of_lt (hL_lt (2 * k - 1) (2 * k) (by omega) (by omega) (by omega))
          have hle2 : L[0]'(by omega) ≤ L[2 * k - 1]'(by omega) := by
            by_cases h0 : 0 = 2 * k - 1
            · simp [h0]
            · exact le_of_lt (hL_lt 0 (2 * k - 1) (by omega) (by omega) (by omega))
          have hle3 : L[2 * k]'(by omega) ≤ L[2 * k + 1]'hlt :=
            le_of_lt (hL_lt (2 * k) (2 * k + 1) (by omega) hlt (by omega))
          have hidx : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
          have hL_eq : L[2 * (k + 1) - 1]'(by omega) = L[2 * k + 1]'hlt := by congr 1
          rw [hL_eq]
          omega
    have h1 := htel Mp (le_refl Mp)
    have hposMp : 0 < Mp := by omega
    simp only [hposMp, ↓reduceDIte] at h1
    have hmem0 : L[0]'(by omega) ∈ primesOct m :=
      hB_sub _ (hL_mem 0 (by omega)) (cubeFinset_bounds _ hs).1
    have hmemLast : L[2 * Mp - 1]'(by omega) ∈ primesOct m :=
      hB_sub _ (hL_mem (2 * Mp - 1) (by omega)) (cubeFinset_bounds _ hs).1
    have hlo : m < L[0]'(by omega) := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hmem0).1).1
    have hhi : L[2 * Mp - 1]'(by omega) ≤ 8 * m :=
      (Finset.mem_Ioc.mp (Finset.mem_filter.mp hmemLast).1).2
    omega
  -- Markov: at least (Mp + 1) / 2 indices i ∈ range Mp have g i ≤ H := 14 * m / Mp
  let H : ℕ := 14 * m / Mp
  have hH_pos : 1 ≤ H := by
    have h1 : Mp ≤ ∑ i ∈ Finset.range Mp, g i := by
      calc Mp = ∑ _i ∈ Finset.range Mp, 1 := by simp
        _ ≤ ∑ i ∈ Finset.range Mp, g i := Finset.sum_le_sum hg_pos
    have : Mp ≤ 7 * m := le_trans h1 hsum_gaps
    dsimp only [H]
    exact Nat.div_pos (by omega) (by omega)
  let good := (Finset.range Mp).filter (fun i => g i ≤ H)
  let bad := (Finset.range Mp).filter (fun i => ¬ g i ≤ H)
  have hbad_le : bad.card * (H + 1) ≤ 7 * m := by
    calc bad.card * (H + 1) = ∑ _i ∈ bad, (H + 1) := by simp
      _ ≤ ∑ i ∈ bad, g i := Finset.sum_le_sum fun i hi => by
          have := (Finset.mem_filter.mp hi).2; omega
      _ ≤ ∑ i ∈ Finset.range Mp, g i :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ ≤ 7 * m := hsum_gaps
  have hH_mul : 14 * m < (H + 1) * Mp := by
    dsimp only [H]
    have := Nat.lt_div_mul_add (a := 14 * m) (b := Mp) (by omega : 0 < Mp)
    linarith
  have hbad_lt : 2 * bad.card < Mp := by
    by_contra hge
    have h1 : Mp * (H + 1) ≤ (2 * bad.card) * (H + 1) := Nat.mul_le_mul_right _ (by omega)
    have h2 : (2 * bad.card) * (H + 1) = 2 * (bad.card * (H + 1)) := by ring
    have h3 : (H + 1) * Mp = Mp * (H + 1) := mul_comm _ _
    omega
  have hgood_ge : Mp ≤ 2 * good.card := by
    have hsum : good.card + bad.card = Mp := by
      rw [← Finset.card_union_of_disjoint, Finset.filter_union_filter_not_eq, Finset.card_range]
      exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    omega
  -- Pigeonhole over g : good → Finset.Icc 1 H
  have hmaps : ∀ i ∈ good, g i ∈ Finset.Icc 1 H := fun i hi =>
    Finset.mem_Icc.mpr ⟨hg_pos i (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2⟩
  have hIcc_ne : (Finset.Icc 1 H).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, hH_pos⟩⟩
  have hex_h : ∃ h ∈ Finset.Icc 1 H, (good.card : ℝ) / (H : ℝ) ≤
      ((good.filter fun i => g i = h).card : ℝ) := by
    by_contra hno
    push Not at hno
    have hsum_fib : (good.card : ℝ) =
        ∑ h' ∈ Finset.Icc 1 H, ((good.filter fun i => g i = h').card : ℝ) := by
      have hnat : good.card = ∑ h' ∈ Finset.Icc 1 H, (good.filter fun i => g i = h').card :=
        Finset.card_eq_sum_card_fiberwise hmaps
      exact_mod_cast hnat
    have hlt : ∑ h' ∈ Finset.Icc 1 H, ((good.filter fun i => g i = h').card : ℝ) <
        ∑ _h' ∈ Finset.Icc 1 H, (good.card : ℝ) / (H : ℝ) :=
      Finset.sum_lt_sum_of_nonempty hIcc_ne hno
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at hlt
    have hHsub : ((H + 1 - 1 : ℕ) : ℝ) = (H : ℝ) := by simp
    rw [hHsub, mul_div_cancel₀ _ (by exact_mod_cast (by omega : H ≠ 0))] at hlt
    linarith
  obtain ⟨h, hh_mem, hfib_ge⟩ := hex_h
  have hh1 : 1 ≤ h := (Finset.mem_Icc.mp hh_mem).1
  have hhH : h ≤ H := (Finset.mem_Icc.mp hh_mem).2
  let I := good.filter fun i => g i = h
  let B' := I.image fun i => if hi : 2 * i < L.length then L[2 * i] else 0
  have hI_inj : Set.InjOn (fun i => if hi : 2 * i < L.length then L[2 * i] else 0) (I : Set ℕ) := by
    intro i1 hi1 i2 hi2 heq
    have h1 : i1 < Mp := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hi1).1).1
    have h2 : i2 < Mp := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hi2).1).1
    have hl1 : 2 * i1 < L.length := by omega
    have hl2 : 2 * i2 < L.length := by omega
    simp only [hl1, hl2, ↓reduceDIte] at heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact ne_of_lt (hL_lt (2 * i1) (2 * i2) hl1 hl2 (by omega)) heq
    · exact ne_of_gt (hL_lt (2 * i2) (2 * i1) hl2 hl1 (by omega)) heq
  have hB'_card : B'.card = I.card := Finset.card_image_of_injOn hI_inj
  -- Check numerical bounds on h and B'.card
  have hMp_ge : (B.card : ℝ) / 3 ≤ (Mp : ℝ) := by
    have : B.card ≤ 3 * Mp := by omega
    have : (B.card : ℝ) ≤ 3 * (Mp : ℝ) := by exact_mod_cast this
    linarith
  have hH_le : (H : ℝ) ≤ 42 * (m : ℝ) / (B.card : ℝ) := by
    have hH1 : (H : ℝ) ≤ 14 * (m : ℝ) / (Mp : ℝ) := by
      have : H * Mp ≤ 14 * m := Nat.div_mul_le_self (14 * m) Mp
      have hR' : (H : ℝ) * (Mp : ℝ) ≤ 14 * (m : ℝ) := by exact_mod_cast this
      exact (le_div_iff₀ (by exact_mod_cast (by omega : 0 < Mp))).mpr hR'
    have h1 : 14 * (m : ℝ) / (Mp : ℝ) ≤ 14 * (m : ℝ) / ((B.card : ℝ) / 3) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hMp_ge
    have h2 : 14 * (m : ℝ) / ((B.card : ℝ) / 3) = 42 * (m : ℝ) / (B.card : ℝ) := by ring
    linarith
  have hB'_ge : (B.card : ℝ) ^ 2 / (252 * (m : ℝ)) ≤ (B'.card : ℝ) := by
    rw [hB'_card]
    have hgood_R : (B.card : ℝ) / 6 ≤ (good.card : ℝ) := by
      have : (Mp : ℝ) ≤ 2 * (good.card : ℝ) := by exact_mod_cast hgood_ge
      linarith
    have hH_posR : (0 : ℝ) < H := by exact_mod_cast hH_pos
    calc (B.card : ℝ) ^ 2 / (252 * (m : ℝ))
        = ((B.card : ℝ) / 6) / (42 * (m : ℝ) / (B.card : ℝ)) := by
          have hBne : (B.card : ℝ) ≠ 0 := by exact_mod_cast (by omega : B.card ≠ 0)
          have hmne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
          field_simp
          ring
      _ ≤ (good.card : ℝ) / (H : ℝ) := by
          calc ((B.card : ℝ) / 6) / (42 * (m : ℝ) / (B.card : ℝ))
              ≤ ((B.card : ℝ) / 6) / (H : ℝ) :=
                div_le_div_of_nonneg_left (by positivity) hH_posR hH_le
            _ ≤ (good.card : ℝ) / (H : ℝ) :=
                div_le_div_of_nonneg_right hgood_R (le_of_lt hH_posR)
      _ ≤ (I.card : ℝ) := hfib_ge
  -- Helper: each a ∈ B' comes from an index i ∈ I with a = L[2*i] and a + h = L[2*i + 1]
  have hB'_spec : ∀ a ∈ B', ∃ i ∈ I, ∃ hi : 2 * i + 1 < L.length,
      a = L[2 * i]'(by omega) ∧ a + h = L[2 * i + 1]'hi := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨i, hiI, rfl⟩
    have hiMp : i < Mp := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hiI).1).1
    have hgi : g i = h := (Finset.mem_filter.mp hiI).2
    have hlt1 : 2 * i + 1 < L.length := by omega
    have hlt0 : 2 * i < L.length := by omega
    simp only [hlt0, ↓reduceDIte]
    simp only [g, hlt1, ↓reduceDIte] at hgi
    have hle := le_of_lt (hL_lt (2 * i) (2 * i + 1) hlt0 hlt1 (by omega))
    exact ⟨i, hiI, hlt1, rfl, by omega⟩
  refine ⟨h, B', hh1, le_trans (by exact_mod_cast hhH) hH_le, hB'_ge, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨i, _, hlt, ha0, ha1⟩ := hB'_spec a ha
    simp only [cubeFinset]
    refine Finset.union_subset ?_ ?_
    · rw [ha0]; exact hB_sub _ (hL_mem (2 * i) (by omega))
    · rw [ha1]; exact hB_sub _ (hL_mem (2 * i + 1) hlt)
  · intro a ha
    obtain ⟨i, _, hlt, ha0, ha1⟩ := hB'_spec a ha
    simp only [cubeFinset, List.length_cons, pow_succ]
    have hne : L[2 * i]'(by omega) ≠ L[2 * i + 1]'hlt :=
      ne_of_lt (hL_lt (2 * i) (2 * i + 1) (by omega) hlt (by omega))
    have hdisj : Disjoint (cubeFinset a hs) (cubeFinset (a + h) hs) := by
      rw [ha1, ha0]
      exact hB_disj (hL_mem (2 * i) (by omega)) (hL_mem (2 * i + 1) hlt) hne
    rw [Finset.card_union_of_disjoint hdisj, ha1, ha0,
      hB_card _ (hL_mem (2 * i) (by omega)), hB_card _ (hL_mem (2 * i + 1) hlt)]
    ring
  · intro a1 ha1 a2 ha2 hne
    obtain ⟨i1, _, hlt1, h10, h11⟩ := hB'_spec a1 ha1
    obtain ⟨i2, _, hlt2, h20, h21⟩ := hB'_spec a2 ha2
    have hi_ne : i1 ≠ i2 := by
      intro h; subst h; exact hne (h10.trans h20.symm)
    have hne_idx : ∀ k1 k2 (hk1 : k1 < L.length) (hk2 : k2 < L.length), k1 ≠ k2 →
        L[k1]'hk1 ≠ L[k2]'hk2 := by
      intro k1 k2 hk1 hk2 hkn
      rcases lt_or_gt_of_ne hkn with hlt | hlt
      · exact ne_of_lt (hL_lt k1 k2 hk1 hk2 hlt)
      · exact ne_of_gt (hL_lt k2 k1 hk2 hk1 hlt)
    simp only [Function.onFun, cubeFinset]
    rw [h11, h10, h21, h20]
    refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨?_, ?_⟩,
      Finset.disjoint_union_right.mpr ⟨?_, ?_⟩⟩
    · exact hB_disj (hL_mem _ _) (hL_mem _ _) (hne_idx _ _ _ _ (by omega))
    · exact hB_disj (hL_mem _ _) (hL_mem _ _) (hne_idx _ _ _ _ (by omega))
    · exact hB_disj (hL_mem _ _) (hL_mem _ _) (hne_idx _ _ _ _ (by omega))
    · exact hB_disj (hL_mem _ _) (hL_mem _ _) (hne_idx _ _ _ _ (by omega))

/-- Iterated `j`-fold prime cube existence inside `(m, 8m]`. -/
private lemma exists_level_cubes (j : ℕ) :
    ∃ (c P : ℝ) (Mj : ℕ), 0 < c ∧ 0 < P ∧ 16 ≤ Mj ∧
      ∀ m : ℕ, Mj ≤ m →
        ∃ (hs : List ℕ) (B : Finset ℕ),
          hs.length = j ∧ (∀ h ∈ hs, 1 ≤ h) ∧
          (hs.prod : ℝ) ≤ P * (Real.log (m : ℝ)) ^ (2 ^ j - 1) ∧
          c * (m : ℝ) / (Real.log (m : ℝ)) ^ (2 ^ j) ≤ (B.card : ℝ) ∧
          (∀ a ∈ B, cubeFinset a hs ⊆ primesOct m) ∧
          (∀ a ∈ B, (cubeFinset a hs).card = 2 ^ j) ∧
          ((B : Set ℕ).PairwiseDisjoint (fun a => cubeFinset a hs)) := by
  induction j with
  | zero =>
    obtain ⟨M0, hM0, hcount⟩ := exists_primesOct_card_ge
    refine ⟨1, 1, M0, zero_lt_one, zero_lt_one, hM0, fun m hm => ?_⟩
    refine ⟨[], primesOct m, rfl, by simp, by simp, ?_, ?_, ?_, ?_⟩
    · simpa using hcount m hm
    · intro a ha; simp [cubeFinset, ha]
    · intro a _; simp [cubeFinset]
    · intro a1 _ a2 _ hne; simp [Function.onFun, cubeFinset, hne]
  | succ j ih =>
    obtain ⟨c, P, Mj, hc, hP, hMj16, hstep⟩ := ih
    obtain ⟨T, hT10, hT⟩ := exists_log_pow_le (2 ^ j) (8 / c)
    let Mj' := max Mj (⌈T⌉₊ + 1)
    refine ⟨c ^ 2 / 252, P * (42 / c), Mj', by positivity, by positivity,
      le_trans hMj16 (le_max_left _ _), fun m hm => ?_⟩
    have hm_j : Mj ≤ m := le_trans (le_max_left _ _) hm
    have hm_T : T ≤ (m : ℝ) := by
      have : (⌈T⌉₊ : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hm)
      linarith [Nat.le_ceil T]
    obtain ⟨hs, B, hlen, hpos, hprod, hBcard, hBsub, hB2, hBdisj⟩ := hstep m hm_j
    have hm16 : 16 ≤ m := le_trans hMj16 hm_j
    have hlog_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
    have hB8 : 8 ≤ B.card := by
      have h1 := hT (m : ℝ) hm_T
      have h2 : (8 : ℝ) ≤ c * (m : ℝ) / (Real.log (m : ℝ)) ^ (2 ^ j) := by
        rw [le_div_iff₀ (pow_pos hlog_pos _)]
        have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt hc)
        have hL : c * (8 / c * (Real.log (m : ℝ)) ^ 2 ^ j) = 8 * (Real.log (m : ℝ)) ^ 2 ^ j := by
          field_simp [ne_of_gt hc]
        linarith
      have h3 : (8 : ℝ) ≤ (B.card : ℝ) := le_trans h2 hBcard
      exact_mod_cast h3
    obtain ⟨h, B', hh1, hh_le, hB'_ge, hsub', h2', hdisj'⟩ :=
      cube_pigeonhole_step (by omega) hB8 hBsub (by simpa [hlen] using hB2) hBdisj
    refine ⟨h :: hs, B', by simp [hlen], ?_, ?_, ?_, hsub', by simpa [hlen] using h2', hdisj'⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hh1
      · exact hpos x hx'
    · have hh_bound : (h : ℝ) ≤ (42 / c) * (Real.log (m : ℝ)) ^ (2 ^ j) := by
        have hpos_rhs : 0 < c * (m : ℝ) / (Real.log (m : ℝ)) ^ (2 ^ j) := by positivity
        calc (h : ℝ) ≤ 42 * (m : ℝ) / (B.card : ℝ) := hh_le
          _ ≤ 42 * (m : ℝ) / (c * (m : ℝ) / (Real.log (m : ℝ)) ^ (2 ^ j)) :=
              div_le_div_of_nonneg_left (by positivity) hpos_rhs hBcard
          _ = (42 / c) * (Real.log (m : ℝ)) ^ (2 ^ j) := by
              have hne1 : c ≠ 0 := ne_of_gt hc
              have hne2 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
              have hne3 : (Real.log (m : ℝ)) ^ (2 ^ j) ≠ 0 := ne_of_gt (pow_pos hlog_pos _)
              field_simp
      rw [List.prod_cons, Nat.cast_mul]
      have hexp : 2 ^ j + (2 ^ j - 1) = 2 ^ (j + 1) - 1 := by
        have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
        rw [pow_succ]; omega
      calc (h : ℝ) * (hs.prod : ℝ)
          ≤ ((42 / c) * (Real.log (m : ℝ)) ^ (2 ^ j)) * (P * (Real.log (m : ℝ)) ^ (2 ^ j - 1)) :=
            mul_le_mul hh_bound hprod (Nat.cast_nonneg _) (by positivity)
        _ = (P * (42 / c)) * ((Real.log (m : ℝ)) ^ (2 ^ j) * (Real.log (m : ℝ)) ^ (2 ^ j - 1)) := by ring
        _ = (P * (42 / c)) * (Real.log (m : ℝ)) ^ (2 ^ (j + 1) - 1) := by rw [← pow_add, hexp]
    · calc c ^ 2 / 252 * (m : ℝ) / (Real.log (m : ℝ)) ^ (2 ^ (j + 1))
          = (c * (m : ℝ) / (Real.log (m : ℝ)) ^ (2 ^ j)) ^ 2 / (252 * (m : ℝ)) := by
            have hne1 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
            have hne2 : (Real.log (m : ℝ)) ^ (2 ^ j) ≠ 0 := ne_of_gt (pow_pos hlog_pos _)
            have hpow2 : (Real.log (m : ℝ)) ^ (2 ^ (j + 1)) = ((Real.log (m : ℝ)) ^ (2 ^ j)) ^ 2 := by
              rw [← pow_mul, ← pow_succ]
            rw [hpow2]
            field_simp
        _ ≤ (B.card : ℝ) ^ 2 / (252 * (m : ℝ)) := by
            gcongr
        _ ≤ (B'.card : ℝ) := hB'_ge

/-- Level-1 prime blocks in `(m, 8m]`: produces pairwise disjoint prime pairs `(u, v)` in
`primesOct m` with `log(v/u) ≤ 2800 * (log m)^2 / m` and total log-ratio sum `≥ 1`. -/
private lemma exists_level1_prime_pairs :
    ∃ M1 : ℕ, 16 ≤ M1 ∧ ∀ m : ℕ, M1 ≤ m →
      ∃ L : List (ℕ × ℕ × ℕ),
        (∀ x ∈ L, 0 < x.2.1 ∧ x.2.1 ≤ x.2.2 ∧ x.2.1 ∣ x.1 ∧ x.2.2 ∣ x.1) ∧
        (L.map Prod.fst).prod ∣ ∏ p ∈ primesOct m, p ∧
        (∀ x ∈ L, Real.log (x.2.2 : ℝ) - Real.log (x.2.1 : ℝ) ≤
          2800 * (Real.log (m : ℝ)) ^ 2 / (m : ℝ)) ∧
        (1 : ℝ) ≤ (L.map (fun x => Real.log (x.2.2 : ℝ) - Real.log (x.2.1 : ℝ))).sum := by
  obtain ⟨M0, hM0, hcount⟩ := exists_primesOct_card_ge
  obtain ⟨T, hT10, hT⟩ := exists_log_pow_le 2 1000
  let M1 := max M0 (max 1000 (⌈T⌉₊ + 1))
  refine ⟨M1, le_trans hM0 (le_max_left _ _), fun m hm => ?_⟩
  have hm0 : M0 ≤ m := le_trans (le_max_left _ _) hm
  have hm1000 : 1000 ≤ m := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hm)
  have hmT : T ≤ (m : ℝ) := by
    have : (⌈T⌉₊ : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hm))
    linarith [Nat.le_ceil T]
  have hmR : (0 : ℝ) < m := by positivity
  have hlog_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hlog_ge : (2 : ℝ) ≤ Real.log (m : ℝ) := by
    have h1 : Real.exp 2 ≤ (1000 : ℝ) := by
      have := Real.exp_one_lt_d9
      have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 1]
    have h2 : Real.exp 2 ≤ (m : ℝ) := le_trans h1 (by exact_mod_cast hm1000)
    calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ ≤ Real.log (m : ℝ) := Real.log_le_log (Real.exp_pos 2) h2
  let P := primesOct m
  let S := P.sort (· ≤ ·)
  have hS_len : S.length = P.card := P.length_sort (· ≤ ·)
  have hS_sorted : S.Pairwise (· < ·) :=
    ((P.pairwise_sort (· ≤ ·)).and (P.sort_nodup (· ≤ ·))).imp fun ⟨hle, hne⟩ => lt_of_le_of_ne hle hne
  have hS_lt : ∀ i j (hi : i < S.length) (hj : j < S.length), i < j → S[i] < S[j] :=
    fun i j hi hj hij => List.pairwise_iff_getElem.mp hS_sorted i j hi hj hij
  have hS_mem : ∀ i (hi : i < S.length), S[i] ∈ P := fun i hi =>
    (P.mem_sort (· ≤ ·)).mp (List.getElem_mem hi)
  let s : ℕ := ⌈64 * Real.log (m : ℝ)⌉₊
  have hs_ge : 64 * Real.log (m : ℝ) ≤ (s : ℝ) := Nat.le_ceil _
  have hs_le : (s : ℝ) ≤ 65 * Real.log (m : ℝ) := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 64 * Real.log (m : ℝ) by positivity)
    linarith
  have hs_pos : 1 ≤ s := by
    have : (1 : ℝ) ≤ (s : ℝ) := by linarith
    exact_mod_cast this
  let numBlk : ℕ := P.card / (2 * s)
  have hR_ge : (m : ℝ) / Real.log (m : ℝ) ≤ (P.card : ℝ) := hcount m hm0
  have hT_m := hT (m : ℝ) hmT
  have hnumBlk_ge : (m : ℝ) / (200 * (Real.log (m : ℝ)) ^ 2) ≤ (numBlk : ℝ) := by
    have h1 : (m : ℝ) / (130 * (Real.log (m : ℝ)) ^ 2) ≤ (P.card : ℝ) / ((2 * s : ℕ) : ℝ) := by
      have h2s : ((2 * s : ℕ) : ℝ) ≤ 130 * Real.log (m : ℝ) := by push_cast; linarith
      calc (m : ℝ) / (130 * (Real.log (m : ℝ)) ^ 2)
          = ((m : ℝ) / Real.log (m : ℝ)) / (130 * Real.log (m : ℝ)) := by
            field_simp [ne_of_gt hlog_pos]
        _ ≤ (P.card : ℝ) / (130 * Real.log (m : ℝ)) :=
            div_le_div_of_nonneg_right hR_ge (by positivity)
        _ ≤ (P.card : ℝ) / ((2 * s : ℕ) : ℝ) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) h2s
    have hdiv : (P.card : ℝ) / ((2 * s : ℕ) : ℝ) - 1 < (numBlk : ℝ) := by
      have hlt : P.card < (numBlk + 1) * (2 * s) := by
        dsimp only [numBlk]
        linarith [Nat.lt_div_mul_add (a := P.card) (b := 2 * s) (by omega)]
      have hltR : (P.card : ℝ) < ((numBlk : ℝ) + 1) * ((2 * s : ℕ) : ℝ) := by exact_mod_cast hlt
      have hpos2s : (0 : ℝ) < ((2 * s : ℕ) : ℝ) := by positivity
      have := (div_lt_iff₀ hpos2s).mpr hltR
      linarith
    have hbig : (m : ℝ) / (130 * (Real.log (m : ℝ)) ^ 2) - 1 ≥
        (m : ℝ) / (200 * (Real.log (m : ℝ)) ^ 2) := by
      have h1000 : 1000 * (Real.log (m : ℝ)) ^ 2 ≤ (m : ℝ) := hT_m
      have hposL : 0 < (Real.log (m : ℝ)) ^ 2 := pow_pos hlog_pos 2
      have hdiff : (m : ℝ) / (130 * (Real.log (m : ℝ)) ^ 2) -
          (m : ℝ) / (200 * (Real.log (m : ℝ)) ^ 2) =
          7 * (m : ℝ) / (2600 * (Real.log (m : ℝ)) ^ 2) := by
        field_simp [ne_of_gt hposL]; ring
      have hge1 : (1 : ℝ) ≤ 7 * (m : ℝ) / (2600 * (Real.log (m : ℝ)) ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      linarith
    linarith
  have hnumBlk_pos : 4 ≤ numBlk := by
    have : (5 : ℝ) ≤ (numBlk : ℝ) := by
      have h1 : (5 : ℝ) ≤ (m : ℝ) / (200 * (Real.log (m : ℝ)) ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      linarith
    have h5 : 5 ≤ numBlk := by exact_mod_cast this
    omega
  have hS_mul_le : 2 * s * numBlk ≤ S.length := by
    rw [hS_len]
    exact Nat.mul_div_le P.card (2 * s)
  -- Span of block b ∈ range numBlk: S[2*s*b + 2*s - 1] - S[2*s*b]
  let span : ℕ → ℕ := fun b =>
    if h : 2 * s * b + 2 * s - 1 < S.length then S[2 * s * b + 2 * s - 1] - S[2 * s * b] else 0
  have hsum_span : ∑ b ∈ Finset.range numBlk, span b ≤ 7 * m := by
    have htel : ∀ k (hk : k ≤ numBlk),
        ∑ b ∈ Finset.range k, span b ≤
          if hk0 : 0 < k then S[2 * s * k - 1]'(by
            have h1 : 2 * s * k ≤ 2 * s * numBlk := Nat.mul_le_mul_left _ hk
            have h2 : 1 ≤ 2 * s * k := Nat.mul_pos (by omega) hk0
            omega) - S[0]'(by
            have h2 : 1 ≤ 2 * s * numBlk := Nat.mul_pos (by omega) (by omega)
            omega) else 0 := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have hlt : 2 * s * k + 2 * s - 1 < S.length := by
          have h1 : 2 * s * (k + 1) ≤ 2 * s * numBlk := Nat.mul_le_mul_left _ hk
          have h2 : 2 * s * (k + 1) = 2 * s * k + 2 * s := by ring
          omega
        rw [Finset.sum_range_succ]
        have hsk : span k = S[2 * s * k + 2 * s - 1] - S[2 * s * k] := by
          simp only [span, hlt, ↓reduceDIte]
        rw [hsk]
        by_cases hk0 : k = 0
        · subst hk0; simp
        · have ih' := ih (by omega)
          have hposk : 0 < k := by omega
          simp only [hposk, ↓reduceDIte] at ih'
          have hposk1 : 0 < k + 1 := Nat.succ_pos k
          simp only [hposk1, ↓reduceDIte]
          have hpos_2sk : 1 ≤ 2 * s * k := Nat.mul_pos (by omega) hposk
          have hle1 : S[2 * s * k - 1]'(by omega) ≤ S[2 * s * k]'(by omega) :=
            le_of_lt (hS_lt _ _ (by omega) (by omega) (by omega))
          have hle2 : S[0]'(by omega) ≤ S[2 * s * k - 1]'(by omega) := by
            by_cases h0 : 0 = 2 * s * k - 1
            · simp [h0]
            · exact le_of_lt (hS_lt 0 _ (by omega) (by omega) (by omega))
          have hle3 : S[2 * s * k]'(by omega) ≤ S[2 * s * k + 2 * s - 1]'hlt :=
            le_of_lt (hS_lt _ _ (by omega) hlt (by omega))
          have hidx : 2 * s * (k + 1) - 1 = 2 * s * k + 2 * s - 1 := by ring_nf
          have hSeq : S[2 * s * (k + 1) - 1]'(by omega) = S[2 * s * k + 2 * s - 1]'hlt := by
            congr 1
          rw [hSeq]
          omega
    have h1 := htel numBlk (le_refl numBlk)
    have hposB : 0 < numBlk := by omega
    have hpos_prod : 1 ≤ 2 * s * numBlk := Nat.mul_pos (by omega) hposB
    simp only [hposB, ↓reduceDIte] at h1
    have hlo : m < S[0]'(by omega) :=
      (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hS_mem 0 (by omega))).1).1
    have hhi : S[2 * s * numBlk - 1]'(by omega) ≤ 8 * m :=
      (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hS_mem _ (by omega))).1).2
    omega
  -- Keep blocks with span b ≤ H := 14 * m / numBlk
  let H : ℕ := 14 * m / numBlk
  let goodB := (Finset.range numBlk).filter (fun b => span b ≤ H)
  let badB := (Finset.range numBlk).filter (fun b => ¬ span b ≤ H)
  have hgoodB_ge : numBlk ≤ 2 * goodB.card := by
    have hbad_le : badB.card * (H + 1) ≤ 7 * m := by
      calc badB.card * (H + 1) = ∑ _b ∈ badB, (H + 1) := by simp
        _ ≤ ∑ b ∈ badB, span b := Finset.sum_le_sum fun b hb => by
            have := (Finset.mem_filter.mp hb).2; omega
        _ ≤ ∑ b ∈ Finset.range numBlk, span b :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ ≤ 7 * m := hsum_span
    have hH_mul : 14 * m < (H + 1) * numBlk := by
      dsimp only [H]
      have := Nat.lt_div_mul_add (a := 14 * m) (b := numBlk) (by omega : 0 < numBlk)
      linarith
    have hbad_lt : 2 * badB.card < numBlk := by
      by_contra hge
      have h1 : numBlk * (H + 1) ≤ (2 * badB.card) * (H + 1) := Nat.mul_le_mul_right _ (by omega)
      have h2 : (2 * badB.card) * (H + 1) = 2 * (badB.card * (H + 1)) := by ring
      have h3 : (H + 1) * numBlk = numBlk * (H + 1) := mul_comm _ _
      omega
    have hsum : goodB.card + badB.card = numBlk := by
      rw [← Finset.card_union_of_disjoint, Finset.filter_union_filter_not_eq, Finset.card_range]
      exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    omega
  have hH_bound : (H : ℝ) ≤ 2800 * (Real.log (m : ℝ)) ^ 2 := by
    have h1 : (H : ℝ) ≤ 14 * (m : ℝ) / (numBlk : ℝ) := by
      have : H * numBlk ≤ 14 * m := Nat.div_mul_le_self (14 * m) numBlk
      exact (le_div_iff₀ (by exact_mod_cast (by omega : 0 < numBlk))).mpr (by exact_mod_cast this)
    calc (H : ℝ) ≤ 14 * (m : ℝ) / (numBlk : ℝ) := h1
      _ ≤ 14 * (m : ℝ) / ((m : ℝ) / (200 * (Real.log (m : ℝ)) ^ 2)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hnumBlk_ge
      _ = 2800 * (Real.log (m : ℝ)) ^ 2 := by
          field_simp [ne_of_gt hmR]; ring
  -- Build list of pairs (u * v, u, v) for (b, r) ∈ goodB ×ˢ range s
  let idxSet : Finset (ℕ × ℕ) := goodB ×ˢ Finset.range s
  let mkPair : ℕ × ℕ → ℕ × ℕ × ℕ := fun p =>
    if h : 2 * s * p.1 + p.2 + s < S.length then
      let u := S[2 * s * p.1 + p.2]'(by omega)
      let v := S[2 * s * p.1 + p.2 + s]'h
      (u * v, u, v)
    else (1, 1, 1)
  let L := idxSet.toList.map mkPair
  have hmul_le : 2 * s * numBlk ≤ P.card := Nat.mul_div_le P.card (2 * s)
  have hidx_ok : ∀ p ∈ idxSet,
      2 * s * p.1 + p.2 + s < S.length ∧
      2 * s * p.1 + 2 * s - 1 < S.length ∧
      span p.1 ≤ H := by
    intro ⟨b, r⟩ hp
    obtain ⟨hb, hr⟩ := Finset.mem_product.mp hp
    have hb_lt : b < numBlk := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
    have hr_lt : r < s := Finset.mem_range.mp hr
    have hsp : span b ≤ H := (Finset.mem_filter.mp hb).2
    have h1 : 2 * s * (b + 1) ≤ 2 * s * numBlk := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hb_lt)
    have h2 : 2 * s * (b + 1) = 2 * s * b + 2 * s := by ring
    have h3 : 2 * s * b + 2 * s ≤ S.length := le_trans (h2 ▸ h1) hS_mul_le
    dsimp only
    refine ⟨by omega, by omega, hsp⟩
  refine ⟨L, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
    have hp' := Finset.mem_toList.mp hp
    obtain ⟨hlt, _, _⟩ := hidx_ok p hp'
    simp only [mkPair, hlt, ↓reduceDIte]
    have hu_mem := hS_mem (2 * s * p.1 + p.2) (by omega)
    have hu_pos : 0 < S[2 * s * p.1 + p.2]'(by omega) := (Finset.mem_filter.mp hu_mem).2.pos
    have huv : S[2 * s * p.1 + p.2]'(by omega) ≤ S[2 * s * p.1 + p.2 + s]'hlt :=
      le_of_lt (hS_lt _ _ (by omega) hlt (by omega))
    exact ⟨hu_pos, huv, dvd_mul_right _ _, dvd_mul_left _ _⟩
  · -- Divisibility: product of distinct primes in idxSet divides ∏ p ∈ P, p
    have hprod_eq : (L.map Prod.fst).prod =
        ∏ p ∈ idxSet, (mkPair p).1 := by
      simp only [L, List.map_map]
      exact Finset.prod_map_toList idxSet (Prod.fst ∘ mkPair)
    rw [hprod_eq]
    let used : Finset ℕ := idxSet.biUnion fun p =>
      if h : 2 * s * p.1 + p.2 + s < S.length then
        {S[2 * s * p.1 + p.2]'(by omega), S[2 * s * p.1 + p.2 + s]'h}
      else ∅
    have hused_sub : used ⊆ P := by
      intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨p, hp, hxp⟩
      obtain ⟨hlt, _, _⟩ := hidx_ok p hp
      simp only [hlt, ↓reduceDIte, Finset.mem_insert, Finset.mem_singleton] at hxp
      rcases hxp with rfl | rfl
      · exact hS_mem _ _
      · exact hS_mem _ _
    have hused_disj : (idxSet : Set (ℕ × ℕ)).PairwiseDisjoint fun p =>
        if h : 2 * s * p.1 + p.2 + s < S.length then
          ({S[2 * s * p.1 + p.2]'(by omega), S[2 * s * p.1 + p.2 + s]'h} : Finset ℕ)
        else ∅ := by
      intro p1 hp1 p2 hp2 hne
      obtain ⟨hlt1, _, _⟩ := hidx_ok p1 hp1
      obtain ⟨hlt2, _, _⟩ := hidx_ok p2 hp2
      have hr1 : p1.2 < s := Finset.mem_range.mp (Finset.mem_product.mp hp1).2
      have hr2 : p2.2 < s := Finset.mem_range.mp (Finset.mem_product.mp hp2).2
      simp only [Function.onFun, hlt1, hlt2, ↓reduceDIte]
      have hidx_ne : ∀ i j (hi : i < S.length) (hj : j < S.length), i ≠ j →
          S[i]'hi ≠ S[j]'hj := by
        intro i j hi hj hij
        rcases lt_or_gt_of_ne hij with hlt | hlt
        · exact ne_of_lt (hS_lt i j hi hj hlt)
        · exact ne_of_gt (hS_lt j i hj hi hlt)
      have h4 : 2 * s * p1.1 + p1.2 ≠ 2 * s * p2.1 + p2.2 ∧
          2 * s * p1.1 + p1.2 ≠ 2 * s * p2.1 + p2.2 + s ∧
          2 * s * p1.1 + p1.2 + s ≠ 2 * s * p2.1 + p2.2 ∧
          2 * s * p1.1 + p1.2 + s ≠ 2 * s * p2.1 + p2.2 + s := by
        by_cases hb : p1.1 = p2.1
        · have hr : p1.2 ≠ p2.2 := fun h => hne (Prod.ext hb h)
          rw [hb]; omega
        · rcases lt_or_gt_of_ne hb with hlt | hlt
          · have h1 : 2 * s * (p1.1 + 1) ≤ 2 * s * p2.1 := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hlt)
            have h2 : 2 * s * (p1.1 + 1) = 2 * s * p1.1 + 2 * s := by ring
            refine ⟨by omega, by omega, by omega, by omega⟩
          · have h1 : 2 * s * (p2.1 + 1) ≤ 2 * s * p1.1 := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hlt)
            have h2 : 2 * s * (p2.1 + 1) = 2 * s * p2.1 + 2 * s := by ring
            refine ⟨by omega, by omega, by omega, by omega⟩
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      rcases hx1 with rfl | rfl <;> rcases hx2 with heq | heq
      · exact hidx_ne _ _ _ _ h4.1 heq
      · exact hidx_ne _ _ _ _ h4.2.1 heq
      · exact hidx_ne _ _ _ _ h4.2.2.1 heq
      · exact hidx_ne _ _ _ _ h4.2.2.2 heq
    have hprod_used : ∏ p ∈ idxSet, (mkPair p).1 = ∏ x ∈ used, x := by
      rw [Finset.prod_biUnion hused_disj]
      refine Finset.prod_congr rfl fun p hp => ?_
      obtain ⟨hlt, _, _⟩ := hidx_ok p hp
      simp only [mkPair, hlt, ↓reduceDIte]
      have hne : S[2 * s * p.1 + p.2]'(by omega) ≠ S[2 * s * p.1 + p.2 + s]'hlt :=
        ne_of_lt (hS_lt _ _ (by omega) hlt (by omega))
      rw [Finset.prod_pair hne]
    rw [hprod_used]
    exact Finset.prod_dvd_prod_of_subset _ _ _ hused_sub
  · intro x hx
    rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
    have hp' := Finset.mem_toList.mp hp
    obtain ⟨hlt, hlt_end, hsp⟩ := hidx_ok p hp'
    have hr : p.2 < s := Finset.mem_range.mp (Finset.mem_product.mp hp').2
    simp only [mkPair, hlt, ↓reduceDIte]
    set u := S[2 * s * p.1 + p.2]'(by omega)
    set v := S[2 * s * p.1 + p.2 + s]'hlt
    have hu_gt : m < u := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hS_mem _ _)).1).1
    have huv : u ≤ v := le_of_lt (hS_lt _ _ (by omega) hlt (by omega))
    have hdiff_le : v - u ≤ H := by
      have hlo : S[2 * s * p.1]'(by omega) ≤ u := by
        by_cases hr0 : p.2 = 0
        · simp [u, hr0]
        · exact le_of_lt (hS_lt _ _ (by omega) (by omega) (by omega))
      have hhi : v ≤ S[2 * s * p.1 + 2 * s - 1]'hlt_end := by
        by_cases hrs : p.2 + s = 2 * s - 1
        · have heq : 2 * s * p.1 + p.2 + s = 2 * s * p.1 + 2 * s - 1 := by omega
          simp [v, heq]
        · exact le_of_lt (hS_lt _ _ hlt hlt_end (by omega))
      simp only [span, hlt_end, ↓reduceDIte] at hsp
      omega
    have hlog := (log_div_bounds (u := (u : ℝ)) (v := (v : ℝ)) (by exact_mod_cast (by omega : 0 < u))
      (by exact_mod_cast huv)).2
    rw [Real.log_div (by exact_mod_cast (by omega : v ≠ 0)) (by exact_mod_cast (by omega : u ≠ 0))] at hlog
    have hdiffR : (v : ℝ) - (u : ℝ) ≤ (H : ℝ) := by
      have : v ≤ u + H := by omega
      have : (v : ℝ) ≤ (u : ℝ) + (H : ℝ) := by exact_mod_cast this
      linarith
    calc Real.log (v : ℝ) - Real.log (u : ℝ)
        ≤ ((v : ℝ) - (u : ℝ)) / (u : ℝ) := hlog
      _ ≤ (H : ℝ) / (m : ℝ) := by
          calc ((v : ℝ) - (u : ℝ)) / (u : ℝ)
              ≤ (H : ℝ) / (u : ℝ) := div_le_div_of_nonneg_right hdiffR (by positivity)
            _ ≤ (H : ℝ) / (m : ℝ) :=
                div_le_div_of_nonneg_left (Nat.cast_nonneg _) hmR (by exact_mod_cast (le_of_lt hu_gt))
      _ ≤ 2800 * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) :=
          div_le_div_of_nonneg_right hH_bound (le_of_lt hmR)
  · -- Total log-ratio sum ≥ 1
    have hsum_eq : (L.map (fun x => Real.log (x.2.2 : ℝ) - Real.log (x.2.1 : ℝ))).sum =
        ∑ p ∈ idxSet, (Real.log ((mkPair p).2.2 : ℝ) - Real.log ((mkPair p).2.1 : ℝ)) := by
      simp only [L, List.map_map]
      exact Finset.sum_map_toList idxSet ((fun x => Real.log (x.2.2 : ℝ) - Real.log (x.2.1 : ℝ)) ∘ mkPair)
    rw [hsum_eq]
    have hterm : ∀ p ∈ idxSet,
        (s : ℝ) / (8 * (m : ℝ)) ≤
          Real.log ((mkPair p).2.2 : ℝ) - Real.log ((mkPair p).2.1 : ℝ) := by
      intro p hp
      obtain ⟨hlt, _, _⟩ := hidx_ok p hp
      simp only [mkPair, hlt, ↓reduceDIte]
      set u := S[2 * s * p.1 + p.2]'(by omega)
      set v := S[2 * s * p.1 + p.2 + s]'hlt
      have hv_le : v ≤ 8 * m := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hS_mem _ _)).1).2
      have hu_pos : 0 < u := (Finset.mem_filter.mp (hS_mem _ _)).2.pos
      have hgap : s ≤ v - u := by
        -- Strict monotonicity over s steps implies S[a + s] - S[a] ≥ s
        have hinc : ∀ k (hk : 2 * s * p.1 + p.2 + k < S.length),
            S[2 * s * p.1 + p.2]'(by omega) + k ≤ S[2 * s * p.1 + p.2 + k]'hk := by
          intro k
          induction k with
          | zero => intro _; simp
          | succ k ih =>
            intro hk
            have h1 := ih (by omega)
            have h2 := hS_lt (2 * s * p.1 + p.2 + k) (2 * s * p.1 + p.2 + (k + 1))
              (by omega) hk (by omega)
            omega
        have := hinc s hlt
        omega
      have huv : u ≤ v := by omega
      have hlog := (log_div_bounds (u := (u : ℝ)) (v := (v : ℝ)) (by exact_mod_cast hu_pos)
        (by exact_mod_cast huv)).1
      rw [Real.log_div (by exact_mod_cast (by omega : v ≠ 0)) (by exact_mod_cast (by omega : u ≠ 0))] at hlog
      have hsR : (s : ℝ) ≤ (v : ℝ) - (u : ℝ) := by
        have : u + s ≤ v := by omega
        have : (u : ℝ) + (s : ℝ) ≤ (v : ℝ) := by exact_mod_cast this
        linarith
      calc (s : ℝ) / (8 * (m : ℝ))
          ≤ ((v : ℝ) - (u : ℝ)) / (8 * (m : ℝ)) :=
            div_le_div_of_nonneg_right hsR (by positivity)
        _ ≤ ((v : ℝ) - (u : ℝ)) / (v : ℝ) :=
            div_le_div_of_nonneg_left (by linarith) (by exact_mod_cast (by omega : 0 < v))
              (by exact_mod_cast hv_le)
        _ ≤ Real.log (v : ℝ) - Real.log (u : ℝ) := hlog
    have hcard_idx : (idxSet.card : ℝ) * ((s : ℝ) / (8 * (m : ℝ))) ≥ 1 := by
      rw [Finset.card_product, Finset.card_range, Nat.cast_mul]
      have hgB : (numBlk : ℝ) / 2 ≤ (goodB.card : ℝ) := by
        have : (numBlk : ℝ) ≤ 2 * (goodB.card : ℝ) := by exact_mod_cast hgoodB_ge
        linarith
      -- Wait: check exact numeric factor! (m / (200 log^2 m)) / 2 * (64 log m)^2 / (8 m) = 4096 / 3200 > 1!!
      have hhalf : ((m : ℝ) / (200 * (Real.log (m : ℝ)) ^ 2)) / 2 =
          (m : ℝ) / (400 * (Real.log (m : ℝ)) ^ 2) := by ring
      have h1 : (m : ℝ) / (400 * (Real.log (m : ℝ)) ^ 2) ≤ (goodB.card : ℝ) := by linarith
      have h2 : (64 * Real.log (m : ℝ)) ^ 2 ≤ ((s : ℝ) * (s : ℝ)) := by
        nlinarith [hs_ge]
      calc (goodB.card : ℝ) * (s : ℝ) * ((s : ℝ) / (8 * (m : ℝ)))
          = (goodB.card : ℝ) * ((s : ℝ) * (s : ℝ)) / (8 * (m : ℝ)) := by ring
        _ ≥ ((m : ℝ) / (400 * (Real.log (m : ℝ)) ^ 2)) * (64 * Real.log (m : ℝ)) ^ 2 / (8 * (m : ℝ)) := by
            gcongr
        _ = 4096 / 3200 := by
            have hne1 : (m : ℝ) ≠ 0 := ne_of_gt hmR
            have hne2 : Real.log (m : ℝ) ≠ 0 := ne_of_gt hlog_pos
            field_simp
            ring
        _ ≥ 1 := by norm_num
    calc (1 : ℝ) ≤ (idxSet.card : ℝ) * ((s : ℝ) / (8 * (m : ℝ))) := hcard_idx
      _ = ∑ _p ∈ idxSet, (s : ℝ) / (8 * (m : ℝ)) := by simp
      _ ≤ ∑ p ∈ idxSet, (Real.log ((mkPair p).2.2 : ℝ) - Real.log ((mkPair p).2.1 : ℝ)) :=
          Finset.sum_le_sum hterm

end PrimeCubesPigeonhole

section MainDensityTheorem

/-- From a level-`j` cube family (`j ≥ 2`) in `primesOct m`, extract a list of pairs `(M', u, v)`
whose ambient product divides `∏ p ∈ primesOct m, p`, with bounded step size and lower-bounded total length. -/
private lemma level_cubes_to_pairs {j m : ℕ} (hj : 2 ≤ j) (hm : 1 ≤ m)
    {c P : ℝ} (hc : 0 < c)
    {hs : List ℕ} {B : Finset ℕ}
    (hlen : hs.length = j) (hpos : ∀ h ∈ hs, 1 ≤ h)
    (hprod : (hs.prod : ℝ) ≤ P * (Real.log (m : ℝ)) ^ (2 ^ j - 1))
    (hBcard : c * (m : ℝ) / (Real.log (m : ℝ)) ^ (2 ^ j) ≤ (B.card : ℝ))
    (hBsub : ∀ a ∈ B, cubeFinset a hs ⊆ primesOct m)
    (hB2 : ∀ a ∈ B, (cubeFinset a hs).card = 2 ^ j)
    (hBdisj : (B : Set ℕ).PairwiseDisjoint (fun a => cubeFinset a hs)) :
    ∃ L : List (ℕ × ℕ × ℕ),
      (∀ x ∈ L, 0 < x.2.1 ∧ x.2.1 ≤ x.2.2 ∧ x.2.1 ∣ x.1 ∧ x.2.2 ∣ x.1) ∧
      (L.map Prod.fst).prod ∣ ∏ p ∈ primesOct m, p ∧
      (∀ x ∈ L, Real.log (x.2.2 : ℝ) - Real.log (x.2.1 : ℝ) ≤
        ((j - 1).factorial : ℝ) * P * (Real.log (m : ℝ)) ^ (2 ^ j - 1) / (m : ℝ) ^ j) ∧
      (c * ((j - 1).factorial : ℝ) / ((8 : ℝ) ^ j * (m : ℝ) ^ (j - 1) * (Real.log (m : ℝ)) ^ (2 ^ j)) ≤
        (L.map (fun x => Real.log (x.2.2 : ℝ) - Real.log (x.2.1 : ℝ))).sum) := by
  let mk : ℕ → ℕ × ℕ × ℕ := fun a =>
    let e := (cubeProd a hs).1
    let o := (cubeProd a hs).2
    (min e o * max e o, min e o, max e o)
  let L := B.toList.map mk
  have hmem_oct : ∀ a ∈ B, ∀ x ∈ cubeFinset a hs, m < x ∧ x ≤ 8 * m := fun a ha x hx =>
    Finset.mem_Ioc.mp (Finset.mem_filter.mp (hBsub a ha hx)).1
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hprod_ge1 : (1 : ℝ) ≤ (hs.prod : ℝ) := by
    have : 1 ≤ hs.prod := by
      clear hlen hprod hBcard hBsub hB2 hBdisj hmem_oct
      induction hs with
      | nil => simp
      | cons h hs ih =>
        rw [List.prod_cons]
        exact Nat.mul_pos (hpos h (List.mem_cons_self ..)) (ih (fun k hk => hpos k (List.mem_cons_of_mem _ hk)))
    exact_mod_cast this
  refine ⟨L, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
    have haB := Finset.mem_toList.mp ha
    have hb := cubeProd_log_ratio_bounds hm (by omega : 1 ≤ hs.length) hpos (hmem_oct a haB)
    exact ⟨hb.1, hb.2.1, dvd_mul_right _ _, dvd_mul_left _ _⟩
  · have hpeq : (L.map Prod.fst).prod = ∏ a ∈ B, (mk a).1 := by
      simp only [L, List.map_map]
      exact Finset.prod_map_toList B (Prod.fst ∘ mk)
    rw [hpeq]
    have hused : ∏ a ∈ B, (mk a).1 = ∏ p ∈ B.biUnion (fun a => cubeFinset a hs), p := by
      rw [Finset.prod_biUnion hBdisj]
      refine Finset.prod_congr rfl fun a ha => ?_
      dsimp only [mk]
      rw [min_mul_max, cubeProd_mul_eq_prod (hlen ▸ hB2 a ha)]
    rw [hused]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.biUnion_subset.mpr hBsub)
  · intro x hx
    rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
    have haB := Finset.mem_toList.mp ha
    have hb := cubeProd_log_ratio_bounds hm (by omega : 1 ≤ hs.length) hpos (hmem_oct a haB)
    have hup := hb.2.2.2
    rw [hlen] at hup
    calc Real.log ((mk a).2.2 : ℝ) - Real.log ((mk a).2.1 : ℝ)
        ≤ ((j - 1).factorial : ℝ) * (hs.prod : ℝ) / (m : ℝ) ^ j := hup
      _ ≤ ((j - 1).factorial : ℝ) * (P * (Real.log (m : ℝ)) ^ (2 ^ j - 1)) / (m : ℝ) ^ j := by
          gcongr
      _ = ((j - 1).factorial : ℝ) * P * (Real.log (m : ℝ)) ^ (2 ^ j - 1) / (m : ℝ) ^ j := by ring
  · have hseq : (L.map (fun x => Real.log (x.2.2 : ℝ) - Real.log (x.2.1 : ℝ))).sum =
        ∑ a ∈ B, (Real.log ((mk a).2.2 : ℝ) - Real.log ((mk a).2.1 : ℝ)) := by
      simp only [L, List.map_map]
      exact Finset.sum_map_toList B ((fun x => Real.log (x.2.2 : ℝ) - Real.log (x.2.1 : ℝ)) ∘ mk)
    rw [hseq]
    have hterm : ∀ a ∈ B,
        ((j - 1).factorial : ℝ) / ((8 : ℝ) ^ j * (m : ℝ) ^ j) ≤
          Real.log ((mk a).2.2 : ℝ) - Real.log ((mk a).2.1 : ℝ) := by
      intro a ha
      have hb := cubeProd_log_ratio_bounds hm (by omega : 1 ≤ hs.length) hpos (hmem_oct a ha)
      have hlo := hb.2.2.1
      rw [hlen] at hlo
      have h8m : (((8 * m : ℕ) : ℝ) ^ j) = (8 : ℝ) ^ j * (m : ℝ) ^ j := by
        push_cast; rw [mul_pow]
      rw [h8m] at hlo
      calc ((j - 1).factorial : ℝ) / ((8 : ℝ) ^ j * (m : ℝ) ^ j)
          = ((j - 1).factorial : ℝ) * 1 / ((8 : ℝ) ^ j * (m : ℝ) ^ j) := by ring
        _ ≤ ((j - 1).factorial : ℝ) * (hs.prod : ℝ) / ((8 : ℝ) ^ j * (m : ℝ) ^ j) := by gcongr
        _ ≤ Real.log ((mk a).2.2 : ℝ) - Real.log ((mk a).2.1 : ℝ) := hlo
    calc c * ((j - 1).factorial : ℝ) / ((8 : ℝ) ^ j * (m : ℝ) ^ (j - 1) * (Real.log (m : ℝ)) ^ (2 ^ j))
        = (c * (m : ℝ) / (Real.log (m : ℝ)) ^ (2 ^ j)) *
            (((j - 1).factorial : ℝ) / ((8 : ℝ) ^ j * (m : ℝ) ^ j)) := by
          have hpow : (m : ℝ) ^ j = (m : ℝ) * (m : ℝ) ^ (j - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ j)]
          rw [hpow]
          have hmne : (m : ℝ) ≠ 0 := ne_of_gt hmR
          field_simp
      _ ≤ (B.card : ℝ) * (((j - 1).factorial : ℝ) / ((8 : ℝ) ^ j * (m : ℝ) ^ j)) :=
          mul_le_mul_of_nonneg_right hBcard (by positivity)
      _ = ∑ _a ∈ B, ((j - 1).factorial : ℝ) / ((8 : ℝ) ^ j * (m : ℝ) ^ j) := by simp
      _ ≤ ∑ a ∈ B, (Real.log ((mk a).2.2 : ℝ) - Real.log ((mk a).2.1 : ℝ)) :=
          Finset.sum_le_sum hterm

/-- Uniform existential constants across levels `j = 2, ..., K`. -/
private lemma exists_uniform_level_constants (K : ℕ) :
    ∃ (cmin Pmax : ℝ) (Mmax : ℕ), 0 < cmin ∧ 1 ≤ Pmax ∧ 16 ≤ Mmax ∧
      ∀ j, 2 ≤ j → j ≤ K → ∀ m, Mmax ≤ m →
        ∃ L : List (ℕ × ℕ × ℕ),
          (∀ x ∈ L, 0 < x.2.1 ∧ x.2.1 ≤ x.2.2 ∧ x.2.1 ∣ x.1 ∧ x.2.2 ∣ x.1) ∧
          (L.map Prod.fst).prod ∣ ∏ p ∈ primesOct m, p ∧
          (∀ x ∈ L, Real.log (x.2.2 : ℝ) - Real.log (x.2.1 : ℝ) ≤
            ((j - 1).factorial : ℝ) * Pmax * (Real.log (m : ℝ)) ^ (2 ^ j - 1) / (m : ℝ) ^ j) ∧
          (cmin / ((8 : ℝ) ^ j * (m : ℝ) ^ (j - 1) * (Real.log (m : ℝ)) ^ (2 ^ j)) ≤
            (L.map (fun x => Real.log (x.2.2 : ℝ) - Real.log (x.2.1 : ℝ))).sum) := by
  induction K with
  | zero => exact ⟨1, 1, 16, zero_lt_one, le_refl 1, le_refl 16, fun j hj h0 => by omega⟩
  | succ K ih =>
    obtain ⟨c1, P1, M1, hc1, hP1, hM1, hall1⟩ := ih
    by_cases hK : K + 1 < 2
    · exact ⟨c1, P1, M1, hc1, hP1, hM1, fun j hj hle => hall1 j hj (by omega)⟩
    · obtain ⟨c2, P2, M2, hc2, hP2, hM2, hstep2⟩ := exists_level_cubes (K + 1)
      refine ⟨min c1 c2, max P1 (max P2 1), max M1 M2, lt_min hc1 hc2,
        le_trans (le_max_right _ _) (le_max_right _ _), le_trans hM1 (le_max_left _ _),
        fun j hj hle m hm => ?_⟩
      by_cases hjeq : j = K + 1
      · subst hjeq
        have hm2 : M2 ≤ m := le_trans (le_max_right _ _) hm
        obtain ⟨hs, B, hlen, hpos, hprod, hBcard, hBsub, hB2, hBdisj⟩ := hstep2 m hm2
        obtain ⟨L, hL1, hL2, hL3, hL4⟩ := level_cubes_to_pairs hj (by omega) hc2 hlen hpos hprod
          hBcard hBsub hB2 hBdisj
        refine ⟨L, hL1, hL2, ?_, ?_⟩
        · intro x hx
          refine le_trans (hL3 x hx) ?_
          have hP2_le : P2 ≤ max P1 (max P2 1) := le_trans (le_max_left _ _) (le_max_right _ _)
          have hlog0 : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
          gcongr
        · refine le_trans ?_ hL4
          have hc2_le : min c1 c2 ≤ c2 := min_le_right _ _
          have hfac : (1 : ℝ) ≤ ((K + 1 - 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
          have hlog0 : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
          have hnum : min c1 c2 ≤ c2 * ((K + 1 - 1).factorial : ℝ) := by
            calc min c1 c2 ≤ c2 := hc2_le
              _ = c2 * 1 := (mul_one _).symm
              _ ≤ c2 * ((K + 1 - 1).factorial : ℝ) := mul_le_mul_of_nonneg_left hfac (le_of_lt hc2)
          exact div_le_div_of_nonneg_right hnum (by positivity)
      · obtain ⟨L, hL1, hL2, hL3, hL4⟩ := hall1 j hj (by omega) m (le_trans (le_max_left _ _) hm)
        refine ⟨L, hL1, hL2, ?_, ?_⟩
        · intro x hx
          refine le_trans (hL3 x hx) ?_
          have hP1_le : P1 ≤ max P1 (max P2 1) := le_max_left _ _
          have hlog0 : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
          gcongr
        · refine le_trans ?_ hL4
          have hlog0 : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
          exact div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)

/-- Extending a covered divisor set by multiplying in a sorted list of prime factors one by one. -/
private lemma isDivCovered_add_primes {M : ℕ} {E : Finset ℕ} {δ A B : ℝ}
    (hcov : IsDivCovered M E δ A B)
    (qs : List ℕ) (hpos : ∀ q ∈ qs, 0 < q)
    (hstep : ∀ i (hi : i < qs.length),
      Real.log (qs[i] : ℝ) ≤ (B - A) + ((qs.take i).map (fun q : ℕ => Real.log (q : ℝ))).sum + δ) :
    ∃ E' : Finset ℕ,
      IsDivCovered (M * qs.prod) E' δ A
        (B + (qs.map (fun q : ℕ => Real.log (q : ℝ))).sum) := by
  induction qs using List.reverseRecOn generalizing M E A B with
  | nil =>
    exact ⟨E, by simpa using hcov⟩
  | append_singleton qs q ih =>
    have hpos_qs : ∀ r ∈ qs, 0 < r := fun r hr => hpos r (by simp [hr])
    have hpos_q : 0 < q := hpos q (by simp)
    have hstep_qs : ∀ i (hi : i < qs.length),
        Real.log (qs[i] : ℝ) ≤ (B - A) + ((qs.take i).map (fun r : ℕ => Real.log (r : ℝ))).sum + δ := by
      intro i hi
      have hi' : i < (qs ++ [q]).length := by simp; omega
      have h := hstep i hi'
      have hget : (qs ++ [q])[i]'hi' = qs[i]'hi := List.getElem_append_left hi
      have htake : (qs ++ [q]).take i = qs.take i := List.take_append_of_le_length (le_of_lt hi)
      rwa [hget, htake] at h
    obtain ⟨E1, hcov1⟩ := ih hcov hpos_qs hstep_qs
    have hstep_q : Real.log (q : ℝ) - Real.log ((1 : ℕ) : ℝ) ≤
        (B + (qs.map (fun r : ℕ => Real.log (r : ℝ))).sum) - A + δ := by
      have hi' : qs.length < (qs ++ [q]).length := by simp
      have h := hstep qs.length hi'
      have hget : (qs ++ [q])[qs.length]'hi' = q := by simp
      have htake : (qs ++ [q]).take qs.length = qs := by simp
      rw [hget, htake] at h
      simp only [Nat.cast_one, Real.log_one, sub_zero]
      linarith
    have hcov2 := isDivCovered_mul_pair hcov1 Nat.one_pos hpos_q (one_dvd q) (dvd_refl q) hstep_q
    refine ⟨E1.image (· * 1) ∪ E1.image (· * q), ?_⟩
    simp only [Nat.cast_one, Real.log_one, add_zero, List.prod_append, List.prod_singleton,
      List.map_append, List.map_singleton, List.sum_append, List.sum_singleton] at hcov2 ⊢
    rw [← mul_assoc, ← add_assoc]
    exact hcov2

/-- Inductive downward ladder across levels `K, K - 1, ..., 2`, building a `1 / t^(K-1)`-covered
divisor set whose ambient modulus divides `∏_{r=2}^K ∏_{p ∈ primesOct (m r)} p`. -/
private lemma ladder_levels_2_to_K {K Mmax M1 q E Dbig : ℕ} {cmin Pmax Cstep Ctrans t : ℝ}
    (hK : 2 ≤ K) (hcmin : 0 < cmin) (hPmax : 0 < Pmax)
    (hE : E = 2 ^ (K + 2)) (hDbig : Dbig = K * (E * K + 2) + 2 ^ K + 10)
    (hCstep : (K.factorial : ℝ) * Pmax ≤ Cstep)
    (hCtrans : Cstep * (8 : ℝ) ^ K / cmin ≤ Ctrans)
    (ht_pos : 0 < t) (hlogt_ge20 : (20 : ℝ) ≤ Real.log t)
    (hq20 : 20 ≤ q) (hq_le : (q : ℝ) ≤ Real.log t) (hq_ge : Real.log t / 2 ≤ (q : ℝ))
    (hq_big : Ctrans * (2 : ℝ) ^ (E * K + 10) ≤ (q : ℝ))
    (hC_bound : 2 ^ K * (K.factorial : ℝ) * Pmax * (Real.log t) ^ Dbig ≤ t)
    (m : ℕ → ℕ)
    (hm_ge_half : ∀ j, 1 ≤ j → j ≤ K →
      t / (2 * (q : ℝ) ^ (E * j + 2)) ≤ (m j : ℝ) ∧
      (m j : ℝ) ≤ t / (q : ℝ) ^ (E * j + 2) ∧
      max Mmax M1 + 10000 ≤ m j)
    (hlogm_le : ∀ j, 1 ≤ j → j ≤ K → Real.log (m j : ℝ) ≤ Real.log t)
    (hlevels : ∀ j, 2 ≤ j → j ≤ K → ∀ mm : ℕ, Mmax ≤ mm →
      ∃ L : List (ℕ × ℕ × ℕ),
        (∀ x ∈ L, 0 < x.2.1 ∧ x.2.1 ≤ x.2.2 ∧ x.2.1 ∣ x.1 ∧ x.2.2 ∣ x.1) ∧
        (L.map Prod.fst).prod ∣ ∏ p ∈ primesOct mm, p ∧
        (∀ x ∈ L, Real.log (x.2.2 : ℝ) - Real.log (x.2.1 : ℝ) ≤
          ((j - 1).factorial : ℝ) * Pmax * (Real.log (mm : ℝ)) ^ (2 ^ j - 1) / (mm : ℝ) ^ j) ∧
        (cmin / ((8 : ℝ) ^ j * (mm : ℝ) ^ (j - 1) * (Real.log (mm : ℝ)) ^ (2 ^ j)) ≤
          (L.map (fun x => Real.log (x.2.2 : ℝ) - Real.log (x.2.1 : ℝ))).sum)) :
    ∃ (M2K : ℕ) (E2K : Finset ℕ) (A2K B2K : ℝ),
      M2K ∣ ∏ r ∈ Finset.Icc 2 K, ∏ p ∈ primesOct (m r), p ∧
      IsDivCovered M2K E2K (1 / t ^ (K - 1)) A2K B2K ∧
      cmin / ((8 : ℝ) ^ 2 * (m 2 : ℝ) ^ (2 - 1) * (Real.log (m 2 : ℝ)) ^ (2 ^ 2)) ≤ B2K - A2K := by
  let δ : ℝ := 1 / t ^ (K - 1)
  have hδ_pos : 0 < δ := by positivity
  have hlogt_pos : 0 < Real.log t := by linarith
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hCstep_nn : 0 ≤ Cstep := le_trans (by positivity) hCstep
  have hCtrans_nn : 0 ≤ Ctrans := le_trans (by positivity) hCtrans
  have hE16 : 16 ≤ E := by
    have : 2 ^ 4 ≤ 2 ^ (K + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hladder_down : ∀ d : ℕ, d ≤ K - 2 →
      ∃ (Mlad : ℕ) (Elad : Finset ℕ) (Alad Blad : ℝ),
        Mlad ∣ ∏ r ∈ Finset.Icc (K - d) K, ∏ p ∈ primesOct (m r), p ∧
        IsDivCovered Mlad Elad δ Alad Blad ∧
        cmin / ((8 : ℝ) ^ (K - d) * (m (K - d) : ℝ) ^ (K - d - 1) *
            (Real.log (m (K - d) : ℝ)) ^ (2 ^ (K - d))) ≤ Blad - Alad := by
    intro d
    induction d with
    | zero =>
      intro _
      simp only [Nat.sub_zero, Finset.Icc_self, Finset.prod_singleton]
      have hmK := hm_ge_half K (by omega) (le_refl K)
      obtain ⟨L, hL1, hL2, hL3, hL4⟩ := hlevels K hK (le_refl K) (m K) (by have := hmK.2.2; omega)
      have hstepK : ∀ x ∈ L, Real.log (x.2.2 : ℝ) - Real.log (x.2.1 : ℝ) ≤ 0 - 0 + δ := by
        intro x hx
        have h1 := hL3 x hx
        have hlogK_le : Real.log (m K : ℝ) ≤ Real.log t := hlogm_le K (by omega) (le_refl K)
        have hmK_ge10 : 10 ≤ m K := by have := hmK.2.2; omega
        have hlogK_nn : 0 ≤ Real.log (m K : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m K))
        have hfac_le : ((K - 1).factorial : ℝ) ≤ (K.factorial : ℝ) :=
          by exact_mod_cast Nat.factorial_le (Nat.sub_le K 1)
        have hpow_mK : (t / (2 * (q : ℝ) ^ (E * K + 2))) ^ K ≤ (m K : ℝ) ^ K :=
          pow_le_pow_left₀ (by positivity) hmK.1 K
        have hexp_sum : (2 ^ K - 1) + K * (E * K + 2) ≤ Dbig := by
          rw [hDbig]
          have := Nat.sub_le (2 ^ K) 1
          omega
        have hqK : (q : ℝ) ^ (K * (E * K + 2)) ≤ (Real.log t) ^ (K * (E * K + 2)) :=
          pow_le_pow_left₀ (le_of_lt hq_pos) hq_le _
        have hle_δ : ((K - 1).factorial : ℝ) * Pmax * (Real.log (m K : ℝ)) ^ (2 ^ K - 1) / (m K : ℝ) ^ K ≤ δ := by
          calc ((K - 1).factorial : ℝ) * Pmax * (Real.log (m K : ℝ)) ^ (2 ^ K - 1) / (m K : ℝ) ^ K
              ≤ (K.factorial : ℝ) * Pmax * (Real.log t) ^ (2 ^ K - 1) /
                  (t / (2 * (q : ℝ) ^ (E * K + 2))) ^ K := by
                gcongr
            _ = (2 ^ K * (K.factorial : ℝ) * Pmax *
                  ((Real.log t) ^ (2 ^ K - 1) * (q : ℝ) ^ (K * (E * K + 2)))) / t ^ K := by
                rw [div_pow, mul_pow, ← pow_mul]
                have hne1 : t ^ K ≠ 0 := ne_of_gt (pow_pos ht_pos K)
                have hne2 : (2 : ℝ) ^ K ≠ 0 := by positivity
                have hne3 : ((q : ℝ) ^ (E * K + 2)) ^ K ≠ 0 := by positivity
                rw [← pow_mul] at hne3
                rw [mul_comm (E * K + 2) K] at hne3 ⊢
                field_simp
            _ ≤ (2 ^ K * (K.factorial : ℝ) * Pmax * (Real.log t) ^ Dbig) / t ^ K := by
                gcongr
                calc (Real.log t) ^ (2 ^ K - 1) * (q : ℝ) ^ (K * (E * K + 2))
                    ≤ (Real.log t) ^ (2 ^ K - 1) * (Real.log t) ^ (K * (E * K + 2)) :=
                      mul_le_mul_of_nonneg_left hqK (pow_nonneg (le_of_lt hlogt_pos) _)
                  _ = (Real.log t) ^ ((2 ^ K - 1) + K * (E * K + 2)) := (pow_add _ _ _).symm
                  _ ≤ (Real.log t) ^ Dbig := pow_le_pow_right₀ (by linarith) hexp_sum
            _ ≤ t / t ^ K := div_le_div_of_nonneg_right hC_bound (pow_nonneg (le_of_lt ht_pos) K)
            _ = δ := by
                dsimp only [δ]
                have hpowK : t ^ K = t * t ^ (K - 1) := by
                  rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ K)]
                rw [hpowK]
                field_simp [ne_of_gt ht_pos]
        linarith
      obtain ⟨Elad, hcov⟩ := isDivCovered_fold_pairs L hL1 (isDivCovered_base δ (le_of_lt hδ_pos)) hstepK
      simp only [one_mul, zero_add] at hcov
      refine ⟨(L.map Prod.fst).prod, Elad, _, _, hL2, hcov, ?_⟩
      have hdiff : (L.map (fun x => Real.log (x.2.2 : ℝ))).sum -
          (L.map (fun x => Real.log (x.2.1 : ℝ))).sum =
          (L.map (fun x => Real.log (x.2.2 : ℝ) - Real.log (x.2.1 : ℝ))).sum := by
        clear hL1 hL2 hL3 hL4 hstepK hcov
        induction L with
        | nil => simp
        | cons x xs ih => simp; linarith
      rw [hdiff]
      exact hL4
    | succ d ih =>
      intro hd
      obtain ⟨Mprev, Eprev, Aprev, Bprev, hMprev, hcovPrev, hlenPrev⟩ := ih (by omega)
      let j := K - (d + 1)
      have hj2 : 2 ≤ j := by omega
      have hjK : j < K := by omega
      have hj1_eq : K - d = j + 1 := by omega
      rw [hj1_eq] at hMprev hlenPrev
      have hmj := hm_ge_half j (by omega) (by omega)
      have hmj1 := hm_ge_half (j + 1) (by omega) (by omega)
      obtain ⟨L, hL1, hL2, hL3, hL4⟩ := hlevels j hj2 (by omega) (m j) (by omega)
      have hstep_j : ∀ x ∈ L, Real.log (x.2.2 : ℝ) - Real.log (x.2.1 : ℝ) ≤ Bprev - Aprev + δ := by
        intro x hx
        have h1 := hL3 x hx
        have hlogj_le : Real.log (m j : ℝ) ≤ Real.log t := hlogm_le j (by omega) (by omega)
        have hlogj1_le : Real.log (m (j + 1) : ℝ) ≤ Real.log t := hlogm_le (j + 1) (by omega) (by omega)
        have hmj_ge10 : 10 ≤ m j := by omega
        have hmj1_ge10 : 10 ≤ m (j + 1) := by omega
        have hlogj_nn : 0 ≤ Real.log (m j : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m j))
        have hlogj1_pos : 0 < Real.log (m (j + 1) : ℝ) :=
          Real.log_pos (by exact_mod_cast (by omega : 1 < m (j + 1)))
        have hmj_pos : (0 : ℝ) < m j := by exact_mod_cast (by omega : 0 < m j)
        have hmj1_pos : (0 : ℝ) < m (j + 1) := by exact_mod_cast (by omega : 0 < m (j + 1))
        have hratio_m : (m (j + 1) : ℝ) / (m j : ℝ) ≤ 2 / (q : ℝ) ^ E := by
          have hpow : (q : ℝ) ^ (E * (j + 1) + 2) = (q : ℝ) ^ (E * j + 2) * (q : ℝ) ^ E := by
            rw [← pow_add]; congr 1; ring
          calc (m (j + 1) : ℝ) / (m j : ℝ)
              ≤ (t / (q : ℝ) ^ (E * (j + 1) + 2)) / (t / (2 * (q : ℝ) ^ (E * j + 2))) :=
                div_le_div₀ (by positivity) hmj1.2.1 (by positivity) hmj.1
            _ = 2 / (q : ℝ) ^ E := by
                rw [hpow]
                have hne1 : t ≠ 0 := ne_of_gt ht_pos
                have hne2 : (q : ℝ) ^ (E * j + 2) ≠ 0 := by positivity
                have hne3 : (q : ℝ) ^ E ≠ 0 := by positivity
                field_simp
        have hfac_le : ((j - 1).factorial : ℝ) ≤ (K.factorial : ℝ) :=
          by exact_mod_cast Nat.factorial_le (by omega)
        have hCstep_le : ((j - 1).factorial : ℝ) * Pmax ≤ Cstep :=
          le_trans (mul_le_mul_of_nonneg_right hfac_le (by positivity)) hCstep
        have h8j1 : (8 : ℝ) ^ (j + 1) ≤ (8 : ℝ) ^ K :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have hcomp : ((j - 1).factorial : ℝ) * Pmax * (Real.log (m j : ℝ)) ^ (2 ^ j - 1) / (m j : ℝ) ^ j ≤
            cmin / ((8 : ℝ) ^ (j + 1) * (m (j + 1) : ℝ) ^ j * (Real.log (m (j + 1) : ℝ)) ^ (2 ^ (j + 1))) := by
          rw [div_le_div_iff₀ (pow_pos hmj_pos j) (by positivity)]
          have h1 : (((j - 1).factorial : ℝ) * Pmax * (Real.log (m j : ℝ)) ^ (2 ^ j - 1)) *
              ((8 : ℝ) ^ (j + 1) * (m (j + 1) : ℝ) ^ j * (Real.log (m (j + 1) : ℝ)) ^ (2 ^ (j + 1))) ≤
              (Cstep * (8 : ℝ) ^ K) * ((Real.log t) ^ (2 ^ j - 1 + 2 ^ (j + 1)) * (m (j + 1) : ℝ) ^ j) := by
            have hlogs : (Real.log (m j : ℝ)) ^ (2 ^ j - 1) * (Real.log (m (j + 1) : ℝ)) ^ (2 ^ (j + 1)) ≤
                (Real.log t) ^ (2 ^ j - 1 + 2 ^ (j + 1)) := by
              rw [pow_add (Real.log t)]
              exact mul_le_mul (pow_le_pow_left₀ hlogj_nn hlogj_le _)
                (pow_le_pow_left₀ (le_of_lt hlogj1_pos) hlogj1_le _)
                (pow_nonneg (le_of_lt hlogj1_pos) _) (pow_nonneg (le_of_lt hlogt_pos) _)
            have hA : ((j - 1).factorial : ℝ) * Pmax * (8 : ℝ) ^ (j + 1) ≤ Cstep * (8 : ℝ) ^ K :=
              mul_le_mul hCstep_le h8j1 (by positivity) (by positivity)
            calc (((j - 1).factorial : ℝ) * Pmax * (Real.log (m j : ℝ)) ^ (2 ^ j - 1)) *
                  ((8 : ℝ) ^ (j + 1) * (m (j + 1) : ℝ) ^ j * (Real.log (m (j + 1) : ℝ)) ^ (2 ^ (j + 1)))
                = (((j - 1).factorial : ℝ) * Pmax * (8 : ℝ) ^ (j + 1)) *
                  (((Real.log (m j : ℝ)) ^ (2 ^ j - 1) * (Real.log (m (j + 1) : ℝ)) ^ (2 ^ (j + 1))) *
                    (m (j + 1) : ℝ) ^ j) := by ring
              _ ≤ (Cstep * (8 : ℝ) ^ K) *
                  ((Real.log t) ^ (2 ^ j - 1 + 2 ^ (j + 1)) * (m (j + 1) : ℝ) ^ j) := by
                  gcongr
          have h2 : (m (j + 1) : ℝ) ^ j ≤ (2 / (q : ℝ) ^ E) ^ j * (m j : ℝ) ^ j := by
            have := pow_le_pow_left₀ (by positivity) hratio_m j
            rw [div_pow] at this
            have hmul := mul_le_mul_of_nonneg_right this (pow_nonneg (le_of_lt hmj_pos) j)
            rw [div_mul_cancel₀ _ (ne_of_gt (pow_pos hmj_pos j))] at hmul
            simpa [div_pow] using hmul
          have hlogt_2q : Real.log t ≤ 2 * (q : ℝ) := by linarith [hq_ge]
          have h3 : (Cstep * (8 : ℝ) ^ K / cmin) *
              ((Real.log t) ^ (2 ^ j - 1 + 2 ^ (j + 1)) * (2 / (q : ℝ) ^ E) ^ j) ≤ 1 := by
            have hexp_lt : 2 ^ j - 1 + 2 ^ (j + 1) + 1 ≤ E * j := by
              have hle1 : 2 ^ j ≤ 2 ^ K := Nat.pow_le_pow_right (by omega) (by omega)
              have hle2 : 2 ^ (j + 1) ≤ 2 ^ (K + 1) := Nat.pow_le_pow_right (by omega) (by omega)
              have hK1 : 2 ^ (K + 1) = 2 * 2 ^ K := by rw [pow_succ]; ring
              have hE4 : E = 4 * 2 ^ K := by rw [hE, pow_succ, pow_succ]; ring
              have hEj : E ≤ E * j := Nat.le_mul_of_pos_right E (by omega)
              omega
            have hpow_log : (Real.log t) ^ (2 ^ j - 1 + 2 ^ (j + 1)) ≤
                (2 : ℝ) ^ (2 ^ j - 1 + 2 ^ (j + 1)) * (q : ℝ) ^ (2 ^ j - 1 + 2 ^ (j + 1)) := by
              rw [← mul_pow]
              exact pow_le_pow_left₀ (le_of_lt hlogt_pos) hlogt_2q _
            have hpow2_le : (2 : ℝ) ^ (2 ^ j - 1 + 2 ^ (j + 1)) * (2 : ℝ) ^ j ≤
                (2 : ℝ) ^ (E * K + 10) := by
              rw [← pow_add]
              apply pow_le_pow_right₀ (by norm_num)
              have hle1 : 2 ^ j ≤ 2 ^ K := Nat.pow_le_pow_right (by omega) (by omega)
              have hle2 : 2 ^ (j + 1) ≤ 2 ^ (K + 1) := Nat.pow_le_pow_right (by omega) (by omega)
              have hK1 : 2 ^ (K + 1) = 2 * 2 ^ K := by rw [pow_succ]; ring
              have hE4 : E = 4 * 2 ^ K := by rw [hE, pow_succ, pow_succ]; ring
              have hKlt : K < 2 ^ K := Nat.lt_two_pow_self
              have hEK : E ≤ E * K := Nat.le_mul_of_pos_right E (by omega)
              omega
            calc (Cstep * (8 : ℝ) ^ K / cmin) *
                  ((Real.log t) ^ (2 ^ j - 1 + 2 ^ (j + 1)) * (2 / (q : ℝ) ^ E) ^ j)
                ≤ Ctrans * (((2 : ℝ) ^ (2 ^ j - 1 + 2 ^ (j + 1)) * (q : ℝ) ^ (2 ^ j - 1 + 2 ^ (j + 1))) *
                    ((2 : ℝ) ^ j / (q : ℝ) ^ (E * j))) := by
                  rw [div_pow, ← pow_mul]
                  gcongr
              _ = (Ctrans * ((2 : ℝ) ^ (2 ^ j - 1 + 2 ^ (j + 1)) * (2 : ℝ) ^ j)) *
                    ((q : ℝ) ^ (2 ^ j - 1 + 2 ^ (j + 1)) / (q : ℝ) ^ (E * j)) := by ring
              _ ≤ (Ctrans * (2 : ℝ) ^ (E * K + 10)) * ((q : ℝ) ^ (E * j - 1) / (q : ℝ) ^ (E * j)) := by
                  have hsub1 : 2 ^ j - 1 + 2 ^ (j + 1) ≤ E * j - 1 := by omega
                  have hqp : (q : ℝ) ^ (2 ^ j - 1 + 2 ^ (j + 1)) ≤ (q : ℝ) ^ (E * j - 1) :=
                    pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ q)) hsub1
                  gcongr
              _ = (Ctrans * (2 : ℝ) ^ (E * K + 10)) / (q : ℝ) := by
                  have hEj : (q : ℝ) ^ (E * j) = (q : ℝ) ^ (E * j - 1) * (q : ℝ) := by
                    have hEj_pos : 1 ≤ E * j := Nat.mul_pos (by omega) (by omega)
                    rw [← pow_succ, Nat.sub_add_cancel hEj_pos]
                  rw [hEj]
                  field_simp [ne_of_gt hq_pos]
              _ ≤ (q : ℝ) / (q : ℝ) := div_le_div_of_nonneg_right hq_big (le_of_lt hq_pos)
              _ = 1 := div_self (ne_of_gt hq_pos)
          have h4 : (Cstep * (8 : ℝ) ^ K) *
              ((Real.log t) ^ (2 ^ j - 1 + 2 ^ (j + 1)) * (m (j + 1) : ℝ) ^ j) ≤
              cmin * (m j : ℝ) ^ j := by
            calc (Cstep * (8 : ℝ) ^ K) *
                  ((Real.log t) ^ (2 ^ j - 1 + 2 ^ (j + 1)) * (m (j + 1) : ℝ) ^ j)
                ≤ (Cstep * (8 : ℝ) ^ K) *
                  ((Real.log t) ^ (2 ^ j - 1 + 2 ^ (j + 1)) * ((2 / (q : ℝ) ^ E) ^ j * (m j : ℝ) ^ j)) := by
                  gcongr
              _ = cmin * ((Cstep * (8 : ℝ) ^ K / cmin) *
                  ((Real.log t) ^ (2 ^ j - 1 + 2 ^ (j + 1)) * (2 / (q : ℝ) ^ E) ^ j)) * (m j : ℝ) ^ j := by
                  field_simp [ne_of_gt hcmin]
              _ ≤ cmin * 1 * (m j : ℝ) ^ j := by gcongr
              _ = cmin * (m j : ℝ) ^ j := by ring
          exact le_trans h1 h4
        have hlenPrev' : cmin / ((8 : ℝ) ^ (j + 1) * (m (j + 1) : ℝ) ^ j *
            (Real.log (m (j + 1) : ℝ)) ^ (2 ^ (j + 1))) ≤ Bprev - Aprev := by
          simpa using hlenPrev
        linarith
      obtain ⟨Enew, hcovNew⟩ := isDivCovered_fold_pairs L hL1 hcovPrev hstep_j
      have hIcc : Finset.Icc j K = insert j (Finset.Icc (j + 1) K) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : j ∉ Finset.Icc (j + 1) K := by simp only [Finset.mem_Icc]; omega
      refine ⟨Mprev * (L.map Prod.fst).prod, Enew, _, _, ?_, hcovNew, ?_⟩
      · rw [show K - (d + 1) = j from rfl, hIcc, Finset.prod_insert hnot, mul_comm]
        exact mul_dvd_mul hL2 hMprev
      · have hdiff : (Bprev + (L.map (fun x => Real.log (x.2.2 : ℝ))).sum) -
            (Aprev + (L.map (fun x => Real.log (x.2.1 : ℝ))).sum) =
            (Bprev - Aprev) + (L.map (fun x => Real.log (x.2.2 : ℝ) - Real.log (x.2.1 : ℝ))).sum := by
          have : (L.map (fun x => Real.log (x.2.2 : ℝ))).sum -
              (L.map (fun x => Real.log (x.2.1 : ℝ))).sum =
              (L.map (fun x => Real.log (x.2.2 : ℝ) - Real.log (x.2.1 : ℝ))).sum := by
            clear hL1 hL2 hL3 hL4 hstep_j hcovNew
            induction L with
            | nil => simp
            | cons x xs ih => simp; linarith
          linarith
        have hBA_nn : 0 ≤ Bprev - Aprev := le_trans (by positivity) hlenPrev
        rw [hdiff]
        linarith
  obtain ⟨M2K, E2K, A2K, B2K, hM2K_dvd, hcov2K, hlen2K⟩ := hladder_down (K - 2) (le_refl _)
  have hKsub : K - (K - 2) = 2 := by omega
  rw [hKsub] at hM2K_dvd hlen2K
  exact ⟨M2K, E2K, A2K, B2K, hM2K_dvd, hcov2K, hlen2K⟩

/-- Fold level-1 prime pairs into the level `2..K` ladder, yielding a covered log-interval of
length `≥ 1` inside `(m K, 8 * m 1]` with `A1K ≤ log M1K ≤ t / 2`. -/
private lemma ladder_extend_level1 {K Mmax M1 q E M2K : ℕ} {E2K : Finset ℕ}
    {cmin Cstep Ctrans t A2K B2K : ℝ}
    (hK : 2 ≤ K) (hcmin : 0 < cmin) (hE16 : 16 ≤ E)
    (h2800 : (2800 : ℝ) ≤ Cstep) (hCtrans : Cstep * (8 : ℝ) ^ K / cmin ≤ Ctrans)
    (ht_pos : 0 < t) (hlogt_ge20 : (20 : ℝ) ≤ Real.log t)
    (hq20 : 20 ≤ q) (hq_ge : Real.log t / 2 ≤ (q : ℝ))
    (hq_big : Ctrans * (2 : ℝ) ^ (E * K + 10) ≤ (q : ℝ))
    (m : ℕ → ℕ)
    (hm_ge_half : ∀ j, 1 ≤ j → j ≤ K →
      t / (2 * (q : ℝ) ^ (E * j + 2)) ≤ (m j : ℝ) ∧
      (m j : ℝ) ≤ t / (q : ℝ) ^ (E * j + 2) ∧
      max Mmax M1 + 10000 ≤ m j)
    (hlogm_le : ∀ j, 1 ≤ j → j ≤ K → Real.log (m j : ℝ) ≤ Real.log t)
    (hdisj_scales : ∀ j, 1 ≤ j → j < K → 8 * m (j + 1) < m j)
    (hM2K_dvd : M2K ∣ ∏ r ∈ Finset.Icc 2 K, ∏ p ∈ primesOct (m r), p)
    (hcov2K : IsDivCovered M2K E2K (1 / t ^ (K - 1)) A2K B2K)
    (hlen2K : cmin / ((8 : ℝ) ^ 2 * (m 2 : ℝ) ^ (2 - 1) * (Real.log (m 2 : ℝ)) ^ (2 ^ 2)) ≤ B2K - A2K)
    (hlevel1 : ∀ mm : ℕ, M1 ≤ mm →
      ∃ L : List (ℕ × ℕ × ℕ),
        (∀ x ∈ L, 0 < x.2.1 ∧ x.2.1 ≤ x.2.2 ∧ x.2.1 ∣ x.1 ∧ x.2.2 ∣ x.1) ∧
        (L.map Prod.fst).prod ∣ ∏ p ∈ primesOct mm, p ∧
        (∀ x ∈ L, Real.log (x.2.2 : ℝ) - Real.log (x.2.1 : ℝ) ≤
          2800 * (Real.log (mm : ℝ)) ^ 2 / (mm : ℝ)) ∧
        (1 : ℝ) ≤ (L.map (fun x => Real.log (x.2.2 : ℝ) - Real.log (x.2.1 : ℝ))).sum) :
    ∃ (M1K : ℕ) (E1K : Finset ℕ) (A1K B1K : ℝ),
      0 < M1K ∧
      M1K ∣ ∏ p ∈ (Finset.Ioc (m K) (8 * m 1)).filter Nat.Prime, p ∧
      IsDivCovered M1K E1K (1 / t ^ (K - 1)) A1K B1K ∧
      (1 : ℝ) ≤ B1K - A1K ∧
      Real.log (M1K : ℝ) ≤ t / 2 ∧
      A1K ≤ t / 2 := by
  let δ : ℝ := 1 / t ^ (K - 1)
  have hδ_pos : 0 < δ := by positivity
  have hlogt_pos : 0 < Real.log t := by linarith
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hCstep_nn : 0 ≤ Cstep := le_trans (by norm_num) h2800
  have hCtrans_nn : 0 ≤ Ctrans := le_trans (by positivity) hCtrans
  have hm1 := hm_ge_half 1 (le_refl 1) (by omega)
  have hm2 := hm_ge_half 2 (by omega) hK
  obtain ⟨L1, hL1_1, hL1_2, hL1_3, hL1_4⟩ := hlevel1 (m 1) (by omega)
  have hstep1 : ∀ x ∈ L1, Real.log (x.2.2 : ℝ) - Real.log (x.2.1 : ℝ) ≤ B2K - A2K + δ := by
    intro x hx
    have h1 := hL1_3 x hx
    have hlog1_le : Real.log (m 1 : ℝ) ≤ Real.log t := hlogm_le 1 (le_refl 1) (by omega)
    have hlog2_le : Real.log (m 2 : ℝ) ≤ Real.log t := hlogm_le 2 (by omega) hK
    have hm1_ge10 : 10 ≤ m 1 := by omega
    have hm2_ge10 : 10 ≤ m 2 := by omega
    have hlog1_nn : 0 ≤ Real.log (m 1 : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m 1))
    have hlog2_pos : 0 < Real.log (m 2 : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < m 2))
    have hm1_pos : (0 : ℝ) < m 1 := by exact_mod_cast (by omega : 0 < m 1)
    have hm2_pos : (0 : ℝ) < m 2 := by exact_mod_cast (by omega : 0 < m 2)
    have hratio12 : (m 2 : ℝ) / (m 1 : ℝ) ≤ 2 / (q : ℝ) ^ E := by
      have hpow : (q : ℝ) ^ (E * 2 + 2) = (q : ℝ) ^ (E * 1 + 2) * (q : ℝ) ^ E := by
        rw [← pow_add]; congr 1; ring
      calc (m 2 : ℝ) / (m 1 : ℝ)
          ≤ (t / (q : ℝ) ^ (E * 2 + 2)) / (t / (2 * (q : ℝ) ^ (E * 1 + 2))) :=
            div_le_div₀ (by positivity) hm2.2.1 (by positivity) hm1.1
        _ = 2 / (q : ℝ) ^ E := by
            rw [hpow]
            field_simp [ne_of_gt ht_pos]
    have hcomp : 2800 * (Real.log (m 1 : ℝ)) ^ 2 / (m 1 : ℝ) ≤
        cmin / ((8 : ℝ) ^ 2 * (m 2 : ℝ) ^ (2 - 1) * (Real.log (m 2 : ℝ)) ^ (2 ^ 2)) := by
      rw [div_le_div_iff₀ hm1_pos (by positivity)]
      have h8sq : (8 : ℝ) ^ 2 ≤ (8 : ℝ) ^ K := pow_le_pow_right₀ (by norm_num) hK
      have hlogt_2q : Real.log t ≤ 2 * (q : ℝ) := by linarith [hq_ge]
      have hm2_le : (m 2 : ℝ) ≤ (2 / (q : ℝ) ^ E) * (m 1 : ℝ) :=
        (div_le_iff₀ hm1_pos).mp hratio12
      have hbound1 : 2800 * (Real.log (m 1 : ℝ)) ^ 2 *
          ((8 : ℝ) ^ 2 * (m 2 : ℝ) ^ (2 - 1) * (Real.log (m 2 : ℝ)) ^ (2 ^ 2)) ≤
          (Cstep * (8 : ℝ) ^ K) * ((Real.log t) ^ 6 * (m 2 : ℝ)) := by
        have hlogs : (Real.log (m 1 : ℝ)) ^ 2 * (Real.log (m 2 : ℝ)) ^ 4 ≤ (Real.log t) ^ 6 := by
          have : (Real.log t) ^ 6 = (Real.log t) ^ 2 * (Real.log t) ^ 4 := by ring
          rw [this]
          exact mul_le_mul (pow_le_pow_left₀ hlog1_nn hlog1_le 2)
            (pow_le_pow_left₀ (le_of_lt hlog2_pos) hlog2_le 4)
            (pow_nonneg (le_of_lt hlog2_pos) 4) (pow_nonneg (le_of_lt hlogt_pos) 2)
        have hA : (2800 : ℝ) * (8 : ℝ) ^ 2 ≤ Cstep * (8 : ℝ) ^ K :=
          mul_le_mul h2800 h8sq (by positivity) (by positivity)
        calc 2800 * (Real.log (m 1 : ℝ)) ^ 2 *
              ((8 : ℝ) ^ 2 * (m 2 : ℝ) ^ (2 - 1) * (Real.log (m 2 : ℝ)) ^ (2 ^ 2))
            = (2800 * (8 : ℝ) ^ 2) * (((Real.log (m 1 : ℝ)) ^ 2 * (Real.log (m 2 : ℝ)) ^ 4) * (m 2 : ℝ)) := by
              simp only [Nat.reduceSub, pow_one, Nat.reducePow]; ring
          _ ≤ (Cstep * (8 : ℝ) ^ K) * ((Real.log t) ^ 6 * (m 2 : ℝ)) := by gcongr
      have hbound2 : (Cstep * (8 : ℝ) ^ K / cmin) * ((Real.log t) ^ 6 * (2 / (q : ℝ) ^ E)) ≤ 1 := by
        have hpow6 : (Real.log t) ^ 6 ≤ (2 : ℝ) ^ 6 * (q : ℝ) ^ 6 := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (le_of_lt hlogt_pos) hlogt_2q 6
        have h2pow : (2 : ℝ) ^ 6 * 2 ≤ (2 : ℝ) ^ (E * K + 10) := by
          have : (2 : ℝ) ^ 6 * 2 = (2 : ℝ) ^ 7 := by norm_num
          rw [this]
          exact pow_le_pow_right₀ (by norm_num) (by omega)
        have hqpow : (q : ℝ) ^ 6 / (q : ℝ) ^ E ≤ 1 / (q : ℝ) := by
          have hE7 : (q : ℝ) ^ 7 ≤ (q : ℝ) ^ E :=
            pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ q)) (by omega)
          rw [div_le_div_iff₀ (pow_pos hq_pos E) hq_pos]
          have : (q : ℝ) ^ 6 * (q : ℝ) = (q : ℝ) ^ 7 := by ring
          linarith
        calc (Cstep * (8 : ℝ) ^ K / cmin) * ((Real.log t) ^ 6 * (2 / (q : ℝ) ^ E))
            ≤ Ctrans * (((2 : ℝ) ^ 6 * (q : ℝ) ^ 6) * (2 / (q : ℝ) ^ E)) := by gcongr
          _ = (Ctrans * ((2 : ℝ) ^ 6 * 2)) * ((q : ℝ) ^ 6 / (q : ℝ) ^ E) := by ring
          _ ≤ (Ctrans * (2 : ℝ) ^ (E * K + 10)) * (1 / (q : ℝ)) := by gcongr
          _ = (Ctrans * (2 : ℝ) ^ (E * K + 10)) / (q : ℝ) := by ring
          _ ≤ (q : ℝ) / (q : ℝ) := div_le_div_of_nonneg_right hq_big (le_of_lt hq_pos)
          _ = 1 := div_self (ne_of_gt hq_pos)
      calc 2800 * (Real.log (m 1 : ℝ)) ^ 2 *
            ((8 : ℝ) ^ 2 * (m 2 : ℝ) ^ (2 - 1) * (Real.log (m 2 : ℝ)) ^ (2 ^ 2))
          ≤ (Cstep * (8 : ℝ) ^ K) * ((Real.log t) ^ 6 * (m 2 : ℝ)) := hbound1
        _ ≤ (Cstep * (8 : ℝ) ^ K) * ((Real.log t) ^ 6 * ((2 / (q : ℝ) ^ E) * (m 1 : ℝ))) := by gcongr
        _ = cmin * ((Cstep * (8 : ℝ) ^ K / cmin) * ((Real.log t) ^ 6 * (2 / (q : ℝ) ^ E))) * (m 1 : ℝ) := by
            field_simp [ne_of_gt hcmin]
        _ ≤ cmin * 1 * (m 1 : ℝ) := by gcongr
        _ = cmin * (m 1 : ℝ) := by ring
    linarith
  obtain ⟨E1K, hcov1K⟩ := isDivCovered_fold_pairs L1 hL1_1 hcov2K hstep1
  let M1K := M2K * (L1.map Prod.fst).prod
  let A1K := A2K + (L1.map (fun x => Real.log (x.2.1 : ℝ))).sum
  let B1K := B2K + (L1.map (fun x => Real.log (x.2.2 : ℝ))).sum
  have hlen1K : (1 : ℝ) ≤ B1K - A1K := by
    have hdiff : B1K - A1K = (B2K - A2K) +
        (L1.map (fun x => Real.log (x.2.2 : ℝ) - Real.log (x.2.1 : ℝ))).sum := by
      dsimp only [A1K, B1K]
      have : (L1.map (fun x => Real.log (x.2.2 : ℝ))).sum -
          (L1.map (fun x => Real.log (x.2.1 : ℝ))).sum =
          (L1.map (fun x => Real.log (x.2.2 : ℝ) - Real.log (x.2.1 : ℝ))).sum := by
        clear hL1_1 hL1_2 hL1_3 hL1_4 hstep1 hcov1K
        induction L1 with
        | nil => simp
        | cons x xs ih => simp; linarith
      linarith
    have hBA_nn : 0 ≤ B2K - A2K := le_trans (by positivity) hlen2K
    linarith
  have hM1K_dvd_prod : M1K ∣ ∏ p ∈ (Finset.Ioc (m K) (8 * m 1)).filter Nat.Prime, p := by
    have hprod_1K : M1K ∣ ∏ r ∈ Finset.Icc 1 K, ∏ p ∈ primesOct (m r), p := by
      have hIcc : Finset.Icc 1 K = insert 1 (Finset.Icc 2 K) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : 1 ∉ Finset.Icc 2 K := by simp only [Finset.mem_Icc]; omega
      rw [hIcc, Finset.prod_insert hnot, mul_comm]
      exact mul_dvd_mul hM2K_dvd hL1_2
    have hdisj : (Finset.Icc 1 K : Set ℕ).PairwiseDisjoint (fun r => primesOct (m r)) := by
      intro r1 hr1 r2 hr2 hne
      simp only [Finset.mem_coe, Finset.mem_Icc] at hr1 hr2
      have hlt_disj : ∀ a b, 1 ≤ a → a < b → b ≤ K → Disjoint (primesOct (m a)) (primesOct (m b)) := by
        intro a b ha hab hb
        have h8 : 8 * m b < m a := by
          have hchain : ∀ d, a + d ≤ K → 1 ≤ d → 8 * m (a + d) < m a := by
            intro d
            induction d with
            | zero => intro _ h; omega
            | succ d ih =>
              intro had _
              by_cases hd0 : d = 0
              · subst hd0; exact hdisj_scales a ha (by omega)
              · have h1 := hdisj_scales (a + d) (by omega) (by omega)
                have h2 := ih (by omega) (by omega)
                have hadd : a + (d + 1) = a + d + 1 := by omega
                rw [hadd]
                omega
          have := hchain (b - a) (by omega) (by omega)
          rwa [Nat.add_sub_of_le (le_of_lt hab)] at this
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        have h1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp1).1).1
        have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1).2
        omega
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact hlt_disj r1 r2 hr1.1 hlt hr2.2
      · exact (hlt_disj r2 r1 hr2.1 hlt hr1.2).symm
    have hsub : (Finset.Icc 1 K).biUnion (fun r => primesOct (m r)) ⊆
        (Finset.Ioc (m K) (8 * m 1)).filter Nat.Prime := by
      intro p hp
      rcases Finset.mem_biUnion.mp hp with ⟨r, hr, hpr⟩
      obtain ⟨hr1, hrK⟩ := Finset.mem_Icc.mp hr
      have hp_mem := Finset.mem_filter.mp hpr
      have hIoc := Finset.mem_Ioc.mp hp_mem.1
      have hm_mono : ∀ a b, 1 ≤ a → a ≤ b → b ≤ K → m b ≤ m a := by
        intro a b ha hab hb
        have hmono : ∀ d, a + d ≤ K → m (a + d) ≤ m a := by
          intro d
          induction d with
          | zero => intro _; simp
          | succ d ih =>
            intro had
            have h1 := hdisj_scales (a + d) (by omega) (by omega)
            have h2 := ih (by omega)
            have hadd : a + (d + 1) = a + d + 1 := by omega
            rw [hadd]
            omega
        have := hmono (b - a) (by omega)
        rwa [Nat.add_sub_of_le hab] at this
      have hlo : m K ≤ m r := hm_mono r K hr1 hrK (le_refl K)
      have hhi : m r ≤ m 1 := hm_mono 1 r (le_refl 1) hr1 hrK
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, hp_mem.2⟩
    rw [← Finset.prod_biUnion hdisj] at hprod_1K
    exact dvd_trans hprod_1K (Finset.prod_dvd_prod_of_subset _ _ _ hsub)
  have hM1K_pos : 0 < M1K :=
    Nat.pos_of_dvd_of_pos hM1K_dvd_prod
      (Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos)
  have hlog_M1K_le : Real.log (M1K : ℝ) ≤ t / 2 := by
    have hdvd_prim8 : M1K ∣ primorial (8 * m 1) := by
      refine dvd_trans hM1K_dvd_prod ?_
      rw [primorial_eq_prod_primesLE]
      refine Finset.prod_dvd_prod_of_subset _ _ _ fun p hp => ?_
      have h1 := Finset.mem_filter.mp hp
      exact Nat.mem_primesLE.mpr ⟨(Finset.mem_Ioc.mp h1.1).2, h1.2⟩
    have hle_prim : M1K ≤ primorial (8 * m 1) :=
      Nat.le_of_dvd (primorial_pos _) hdvd_prim8
    have htheta := Chebyshev.theta_le_log4_mul_x (x := ((8 * m 1 : ℕ) : ℝ)) (by positivity)
    have hlog_prim : Real.log ((primorial (8 * m 1) : ℕ) : ℝ) = Chebyshev.theta ((8 * m 1 : ℕ) : ℝ) := by
      rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast]
    have hlog4_lt : Real.log 4 ≤ 1.4 := by
      have h1 : Real.log 2 < 0.7 := by linarith [Real.log_two_lt_d9]
      have h2 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
      linarith
    have hm1_le : (m 1 : ℝ) ≤ t / (q : ℝ) ^ (E + 2) := by simpa using hm1.2.1
    have hq_big30 : (30 : ℝ) ≤ (q : ℝ) ^ (E + 2) := by
      calc (30 : ℝ) ≤ (20 : ℝ) ^ 2 := by norm_num
        _ ≤ (q : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hq20) 2
        _ ≤ (q : ℝ) ^ (E + 2) := pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ q)) (by omega)
    calc Real.log (M1K : ℝ)
        ≤ Real.log ((primorial (8 * m 1) : ℕ) : ℝ) :=
          Real.log_le_log (by exact_mod_cast hM1K_pos) (by exact_mod_cast hle_prim)
      _ = Chebyshev.theta ((8 * m 1 : ℕ) : ℝ) := hlog_prim
      _ ≤ Real.log 4 * ((8 * m 1 : ℕ) : ℝ) := htheta
      _ ≤ 1.4 * (8 * (m 1 : ℝ)) := by push_cast; nlinarith
      _ ≤ 12 * (t / (q : ℝ) ^ (E + 2)) := by linarith
      _ ≤ 12 * (t / 30) := by gcongr
      _ ≤ t / 2 := by linarith
  have hA1K_le : A1K ≤ t / 2 := by
    obtain ⟨dA, hdA, hlogA⟩ := hcov1K.2.1
    have hle : dA ≤ M1K := Nat.le_of_dvd hM1K_pos (hcov1K.1 dA hdA).2
    calc A1K = Real.log (dA : ℝ) := hlogA.symm
      _ ≤ Real.log (M1K : ℝ) :=
          Real.log_le_log (by exact_mod_cast (hcov1K.1 dA hdA).1) (by exact_mod_cast hle)
      _ ≤ t / 2 := hlog_M1K_le
  exact ⟨M1K, E1K, A1K, B1K, hM1K_pos, hM1K_dvd_prod, hcov1K, hlen1K, hlog_M1K_le, hA1K_le⟩

/-- Main density theorem: for every `K ≥ 2`, there exists `t₀ ≥ 10` such that for any `n, N` with
`primorial n ∣ N`, all prime factors of `N` at most `n`, and `log N ≤ n log n`, and any
`t ∈ [t₀, (3/5) log N]`, there exists a divisor `d ∣ N` with `t ≤ log d ≤ t + 1 / t^(K - 1)`. -/
private lemma exists_dense_divisor (K : ℕ) (hK : 2 ≤ K) :
    ∃ t0 : ℝ, 10 ≤ t0 ∧
      ∀ (n N : ℕ), 1 ≤ N → primorial n ∣ N → (∀ p ∈ N.primeFactors, p ≤ n) →
        Real.log (N : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) →
        ∀ t : ℝ, t0 ≤ t → t ≤ (3 / 5 : ℝ) * Real.log (N : ℝ) →
          ∃ d : ℕ, 0 < d ∧ d ∣ N ∧
            t ≤ Real.log (d : ℝ) ∧ Real.log (d : ℝ) ≤ t + 1 / t ^ (K - 1) := by
  obtain ⟨cmin, Pmax, Mmax, hcmin, hPmax, hMmax, hlevels⟩ := exists_uniform_level_constants K
  obtain ⟨M1, hM1, hlevel1⟩ := exists_level1_prime_pairs
  let E : ℕ := 2 ^ (K + 2)
  have hE16 : 16 ≤ E := by
    have : 2 ^ 4 ≤ 2 ^ (K + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    simpa [E] using this
  let Cstep : ℝ := max 2800 ((K.factorial : ℝ) * Pmax)
  let Ctrans : ℝ := max (Cstep * (8 : ℝ) ^ K / cmin) 100
  let Dbig : ℕ := K * (E * K + 2) + 2 ^ K + 10
  obtain ⟨Ta, hTa10, hTa⟩ := exists_log_pow_le Dbig
    (max (4 * (Mmax + M1 + 10000 : ℝ)) (max (2 ^ K * (K.factorial : ℝ) * Pmax) (Ctrans * 2 ^ (Dbig + 10))))
  let t0 : ℝ := max Ta (Real.exp (max (Ctrans * 2 ^ (E * K + 10) + 100) 20))
  refine ⟨t0, le_trans hTa10 (le_max_left _ _), fun n N hN1 hprim hpf hNle t ht0 ht_hi => ?_⟩
  have htTa : Ta ≤ t := le_trans (le_max_left _ _) ht0
  have ht10 : 10 ≤ t := le_trans hTa10 htTa
  have ht_pos : 0 < t := by linarith
  have hlogt_ge : max (Ctrans * 2 ^ (E * K + 10) + 100) 20 ≤ Real.log t := by
    have h1 : Real.exp (max (Ctrans * 2 ^ (E * K + 10) + 100) 20) ≤ t :=
      le_trans (le_max_right _ _) ht0
    calc max (Ctrans * 2 ^ (E * K + 10) + 100) 20
        = Real.log (Real.exp _) := (Real.log_exp _).symm
      _ ≤ Real.log t := Real.log_le_log (Real.exp_pos _) h1
  have hlogt_ge20 : (20 : ℝ) ≤ Real.log t := le_trans (le_max_right _ _) hlogt_ge
  have hlogt_pos : 0 < Real.log t := by linarith
  let q : ℕ := ⌊Real.log t⌋₊
  have hq20 : 20 ≤ q := Nat.le_floor hlogt_ge20
  have hq20R : (20 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq20
  have hq_le : (q : ℝ) ≤ Real.log t := Nat.floor_le (le_of_lt hlogt_pos)
  have hq_ge : Real.log t / 2 ≤ (q : ℝ) := by
    have hlt := Nat.lt_floor_add_one (Real.log t)
    linarith
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq_big : Ctrans * (2 : ℝ) ^ (E * K + 10) ≤ (q : ℝ) := by
    have : Ctrans * (2 : ℝ) ^ (E * K + 10) + 100 ≤ Real.log t :=
      le_trans (le_max_left _ _) hlogt_ge
    linarith [Nat.lt_floor_add_one (Real.log t)]
  have hC_bound : 2 ^ K * (K.factorial : ℝ) * Pmax * (Real.log t) ^ Dbig ≤ t :=
    le_trans (mul_le_mul_of_nonneg_right
      (le_trans (le_max_left _ _) (le_max_right _ _)) (pow_nonneg (le_of_lt hlogt_pos) _)) (hTa t htTa)
  let m : ℕ → ℕ := fun j => ⌊t / (q : ℝ) ^ (E * j + 2)⌋₊
  have hm_ge_half : ∀ j, 1 ≤ j → j ≤ K →
      t / (2 * (q : ℝ) ^ (E * j + 2)) ≤ (m j : ℝ) ∧
      (m j : ℝ) ≤ t / (q : ℝ) ^ (E * j + 2) ∧
      max Mmax M1 + 10000 ≤ m j := by
    intro j hj1 hjK
    have hexp_le : E * j + 2 ≤ Dbig := by
      have h1 : E * j ≤ E * K := Nat.mul_le_mul_left E hjK
      have h2 : E * K + 2 ≤ K * (E * K + 2) := Nat.le_mul_of_pos_left _ (by omega)
      have h3 : K * (E * K + 2) ≤ Dbig :=
        le_trans (Nat.le_add_right _ (2 ^ K)) (Nat.le_add_right _ 10)
      exact le_trans (Nat.add_le_add_right h1 2) (le_trans h2 h3)
    have hq_pow_le : (q : ℝ) ^ (E * j + 2) ≤ (Real.log t) ^ Dbig := by
      calc (q : ℝ) ^ (E * j + 2) ≤ (Real.log t) ^ (E * j + 2) :=
            pow_le_pow_left₀ (le_of_lt hq_pos) hq_le _
        _ ≤ (Real.log t) ^ Dbig := pow_le_pow_right₀ (by linarith) hexp_le
    have hTa_t := hTa t htTa
    have hM_bound : 4 * (Mmax + M1 + 10000 : ℝ) * (Real.log t) ^ Dbig ≤ t :=
      le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (le_of_lt hlogt_pos) _)) hTa_t
    have hdiv_ge : 4 * (Mmax + M1 + 10000 : ℝ) ≤ t / (q : ℝ) ^ (E * j + 2) := by
      rw [le_div_iff₀ (pow_pos hq_pos _)]
      calc 4 * (Mmax + M1 + 10000 : ℝ) * (q : ℝ) ^ (E * j + 2)
          ≤ 4 * (Mmax + M1 + 10000 : ℝ) * (Real.log t) ^ Dbig :=
            mul_le_mul_of_nonneg_left hq_pow_le (by positivity)
        _ ≤ t := hM_bound
    have hle : (m j : ℝ) ≤ t / (q : ℝ) ^ (E * j + 2) := Nat.floor_le (by positivity)
    have hlt : t / (q : ℝ) ^ (E * j + 2) - 1 < (m j : ℝ) := by
      have := Nat.lt_floor_add_one (t / (q : ℝ) ^ (E * j + 2))
      linarith
    have hge1 : t / (2 * (q : ℝ) ^ (E * j + 2)) ≤ (m j : ℝ) := by
      have : (2 : ℝ) ≤ t / (q : ℝ) ^ (E * j + 2) := by
        have : (0 : ℝ) ≤ (Mmax : ℝ) := Nat.cast_nonneg _
        have : (0 : ℝ) ≤ (M1 : ℝ) := Nat.cast_nonneg _
        linarith
      have : t / (2 * (q : ℝ) ^ (E * j + 2)) = (t / (q : ℝ) ^ (E * j + 2)) / 2 := by ring
      linarith
    have hgeM : max Mmax M1 + 10000 ≤ m j := by
      have h1 : ((max Mmax M1 + 10000 : ℕ) : ℝ) ≤ (Mmax + M1 + 10000 : ℝ) := by
        have hnat : max Mmax M1 + 10000 ≤ Mmax + M1 + 10000 := by
          have := max_le (Nat.le_add_right Mmax M1) (Nat.le_add_left M1 Mmax)
          omega
        exact_mod_cast hnat
      have h2 : ((max Mmax M1 + 10000 : ℕ) : ℝ) ≤ (m j : ℝ) := by linarith
      exact_mod_cast h2
    exact ⟨hge1, hle, hgeM⟩
  have hdisj_scales : ∀ j, 1 ≤ j → j < K → 8 * m (j + 1) < m j := by
    intro j hj1 hjK
    have h1 := hm_ge_half j hj1 (by omega)
    have h2 := hm_ge_half (j + 1) (by omega) (by omega)
    have hpow : (q : ℝ) ^ (E * (j + 1) + 2) = (q : ℝ) ^ (E * j + 2) * (q : ℝ) ^ E := by
      rw [← pow_add]; congr 1; ring
    have hqE : (32 : ℝ) ≤ (q : ℝ) ^ E := by
      calc (32 : ℝ) ≤ (20 : ℝ) ^ 2 := by norm_num
        _ ≤ (q : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hq20R 2
        _ ≤ (q : ℝ) ^ E := pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ q)) (by omega)
    have hR : 8 * (m (j + 1) : ℝ) < (m j : ℝ) := by
      calc 8 * (m (j + 1) : ℝ)
          ≤ 8 * (t / (q : ℝ) ^ (E * (j + 1) + 2)) := mul_le_mul_of_nonneg_left h2.2.1 (by norm_num)
        _ = 8 * (t / ((q : ℝ) ^ (E * j + 2) * (q : ℝ) ^ E)) := by rw [hpow]
        _ ≤ 8 * (t / ((q : ℝ) ^ (E * j + 2) * 32)) := by gcongr
        _ = t / (4 * (q : ℝ) ^ (E * j + 2)) := by ring
        _ < t / (2 * (q : ℝ) ^ (E * j + 2)) := by
            apply div_lt_div_of_pos_left ht_pos (by positivity)
            linarith [pow_pos hq_pos (E * j + 2)]
        _ ≤ (m j : ℝ) := h1.1
    exact_mod_cast hR
  have h8m1_le_n : 8 * m 1 ≤ n := by
    have h1 := hm_ge_half 1 (le_refl 1) (by omega)
    have ht_le_nlogn : t ≤ (n : ℝ) * Real.log (n : ℝ) := by
      have hN0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
      linarith
    have hn_gt1 : 1 < n := by
      by_contra hle
      have hn1 : n = 0 ∨ n = 1 := by omega
      rcases hn1 with rfl | rfl <;> simp at ht_le_nlogn <;> linarith
    have h8m1_lt : (8 * m 1 : ℝ) * Real.log (8 * m 1 : ℝ) < t := by
      have hm1_le : (m 1 : ℝ) ≤ t / (q : ℝ) ^ (E + 2) := by simpa using h1.2.1
      have h8m1_le : (8 * m 1 : ℝ) ≤ t / Real.log t := by
        have hqpow : 8 * Real.log t ≤ (q : ℝ) ^ (E + 2) := by
          have : (q : ℝ) ^ 2 ≤ (q : ℝ) ^ (E + 2) :=
            pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ q)) (by omega)
          nlinarith [hq_ge, hq20R]
        calc (8 * m 1 : ℝ) ≤ 8 * (t / (q : ℝ) ^ (E + 2)) := by linarith
          _ = t / ((q : ℝ) ^ (E + 2) / 8) := by ring
          _ ≤ t / Real.log t := by
              apply div_le_div_of_nonneg_left (le_of_lt ht_pos) hlogt_pos
              linarith
      have h8m1_pos : (0 : ℝ) < 8 * m 1 := by
        have : 10000 ≤ m 1 := by omega
        positivity
      have hlog_lt : Real.log (8 * m 1 : ℝ) < Real.log t := by
        apply Real.log_lt_log h8m1_pos
        calc (8 * m 1 : ℝ) ≤ t / Real.log t := h8m1_le
          _ < t := div_lt_self ht_pos (by linarith)
      calc (8 * m 1 : ℝ) * Real.log (8 * m 1 : ℝ)
          < (8 * m 1 : ℝ) * Real.log t := mul_lt_mul_of_pos_left hlog_lt h8m1_pos
        _ ≤ (t / Real.log t) * Real.log t := mul_le_mul_of_nonneg_right h8m1_le (le_of_lt hlogt_pos)
        _ = t := div_mul_cancel₀ t (ne_of_gt hlogt_pos)
    by_contra hlt
    have hn_le : (n : ℝ) ≤ (8 * m 1 : ℝ) := by exact_mod_cast (by omega : n ≤ 8 * m 1)
    have hlog_le : Real.log (n : ℝ) ≤ Real.log (8 * m 1 : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) hn_le
    have hmul : (n : ℝ) * Real.log (n : ℝ) ≤ (8 * m 1 : ℝ) * Real.log (8 * m 1 : ℝ) :=
      mul_le_mul hn_le hlog_le (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (by positivity)
    linarith
  let δ : ℝ := 1 / t ^ (K - 1)
  have hδ_pos : 0 < δ := by positivity
  have hlogm_le : ∀ j, 1 ≤ j → j ≤ K → Real.log (m j : ℝ) ≤ Real.log t := by
    intro j hj1 hjK
    have hj := hm_ge_half j hj1 hjK
    have hmj_pos : (0 : ℝ) < m j := by
      have : 10000 ≤ m j := by omega
      positivity
    apply Real.log_le_log hmj_pos
    calc (m j : ℝ) ≤ t / (q : ℝ) ^ (E * j + 2) := hj.2.1
      _ ≤ t := div_le_self (le_of_lt ht_pos) (one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ q)))
  obtain ⟨M2K, E2K, A2K, B2K, hM2K_dvd, hcov2K, hlen2K⟩ :=
    ladder_levels_2_to_K hK hcmin (by linarith : 0 < Pmax) rfl rfl (le_max_right _ _) (le_max_left _ _)
      ht_pos hlogt_ge20 hq20 hq_le hq_ge hq_big hC_bound m hm_ge_half hlogm_le hlevels
  obtain ⟨M1K, E1K, A1K, B1K, hM1K_pos, hM1K_dvd_prod, hcov1K, hlen1K, hlog_M1K_le, hA1K_le⟩ :=
    ladder_extend_level1 hK hcmin hE16 (le_max_left _ _) (le_max_left _ _)
      ht_pos hlogt_ge20 hq20 hq_ge hq_big m hm_ge_half hlogm_le hdisj_scales
      hM2K_dvd hcov2K hlen2K hlevel1
  have hm1 := hm_ge_half 1 (le_refl 1) (by omega)
  have hM1K_dvd_N : M1K ∣ N := by
    have hsub_n : (Finset.Ioc (m K) (8 * m 1)).filter Nat.Prime ⊆ Nat.primesLE n := by
      intro p hp
      have h1 := Finset.mem_filter.mp hp
      have h2 := Finset.mem_Ioc.mp h1.1
      exact Nat.mem_primesLE.mpr ⟨by omega, h1.2⟩
    have hdvd_prim : M1K ∣ primorial n := by
      refine dvd_trans hM1K_dvd_prod ?_
      rw [primorial_eq_prod_primesLE]
      exact Finset.prod_dvd_prod_of_subset _ _ _ hsub_n
    exact dvd_trans hdvd_prim hprim
  -- Step C: Add remaining prime factors of Mrem := N / M1K in sorted order!
  let Mrem : ℕ := N / M1K
  have hMrem_mul : M1K * Mrem = N := Nat.mul_div_cancel' hM1K_dvd_N
  have hMrem_pos : 0 < Mrem := Nat.div_pos (Nat.le_of_dvd hN1 hM1K_dvd_N) hM1K_pos
  let qs : List ℕ := Mrem.primeFactorsList
  have hqs_prod : qs.prod = Mrem := Nat.prod_primeFactorsList (by omega)
  have hqs_prime : ∀ r ∈ qs, r.Prime := fun r hr => Nat.prime_of_mem_primeFactorsList hr
  have hqs_pos : ∀ r ∈ qs, 0 < r := fun r hr => (hqs_prime r hr).pos
  have hqs_sorted : qs.SortedLE := Nat.primeFactorsList_sorted Mrem
  -- Every prime p ≤ m K and every prime p ∈ (8 * m 1, n] divides Mrem!
  have hdvd_Mrem_of_prime : ∀ p : ℕ, p.Prime → (p ≤ m K ∨ (8 * m 1 < p ∧ p ≤ n)) → p ∣ Mrem := by
    intro p hp hrange
    have hp_n : p ≤ n := by
      rcases hrange with h1 | h2
      · have hmKm1 : m K ≤ m 1 := by
          have hmono : ∀ d, 1 + d ≤ K → m (1 + d) ≤ m 1 := by
            intro d
            induction d with
            | zero => intro _; simp
            | succ d ih =>
              intro hd
              have := hdisj_scales (1 + d) (by omega) (by omega)
              have := ih (by omega)
              have hadd : 1 + (d + 1) = 1 + d + 1 := by omega
              rw [hadd]
              omega
          have := hmono (K - 1) (by omega)
          rwa [Nat.add_sub_of_le (by omega : 1 ≤ K)] at this
        omega
      · exact h2.2
    have hpN : p ∣ N := dvd_trans (hp.dvd_primorial_iff.mpr hp_n) hprim
    have hp_not_M1K : ¬ p ∣ M1K := by
      intro hdvd
      have hdvd_prod := dvd_trans hdvd hM1K_dvd_prod
      obtain ⟨r, hr, hpr⟩ := hp.prime.exists_mem_finset_dvd hdvd_prod
      have hr_mem := Finset.mem_filter.mp hr
      have heq : p = r := (Nat.prime_dvd_prime_iff_eq hp hr_mem.2).mp hpr
      have hIoc := Finset.mem_Ioc.mp hr_mem.1
      omega
    rw [← hMrem_mul] at hpN
    exact (hp.dvd_mul.mp hpN).resolve_left hp_not_M1K
  -- Lower bound θ(m K) ≥ 0.45 * m K ≥ 2 * log t ≥ log(16 * m 1)
  have htheta_mK_ge : Real.log ((16 * m 1 : ℕ) : ℝ) ≤ Chebyshev.theta (m K) := by
    have hmK := hm_ge_half K (by omega) (le_refl K)
    have hmK_ge10000 : 10000 ≤ m K := by omega
    have hth_ge : 0.45 * (m K : ℝ) ≤ Chebyshev.theta (m K) := theta_ge_045 hmK_ge10000
    have hlog16_le : Real.log ((16 * m 1 : ℕ) : ℝ) ≤ 2 * Real.log t := by
      have hm1_le_t : (m 1 : ℝ) ≤ t := by
        calc (m 1 : ℝ) ≤ t / (q : ℝ) ^ (E * 1 + 2) := hm1.2.1
          _ ≤ t := div_le_self (le_of_lt ht_pos) (one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ q)))
      have h16_le_t : (16 : ℝ) ≤ t := by
        have h1 : (16 : ℝ) ≤ Real.exp 20 := by
          have hexp := Real.exp_one_gt_d9
          have h20 : Real.exp 20 = Real.exp 1 ^ 20 := by rw [← Real.exp_nat_mul]; norm_num
          have hpow : (2 : ℝ) ^ 20 ≤ Real.exp 1 ^ 20 :=
            pow_le_pow_left₀ (by norm_num) (by linarith) 20
          rw [h20]; norm_num at hpow ⊢; linarith
        have h2 : Real.exp 20 ≤ t := by
          calc Real.exp 20 ≤ Real.exp (Real.log t) := Real.exp_le_exp.mpr hlogt_ge20
            _ = t := Real.exp_log ht_pos
        linarith
      have h16m1_le : ((16 * m 1 : ℕ) : ℝ) ≤ t ^ 2 := by
        push_cast
        nlinarith [hm1_le_t, h16_le_t, ht_pos]
      have h16m1_pos : (0 : ℝ) < ((16 * m 1 : ℕ) : ℝ) := by
        have : 10000 ≤ m 1 := by omega
        positivity
      calc Real.log ((16 * m 1 : ℕ) : ℝ) ≤ Real.log (t ^ 2) := Real.log_le_log h16m1_pos h16m1_le
        _ = 2 * Real.log t := by rw [Real.log_pow]; ring
    have h2log_le : 2 * Real.log t ≤ 0.45 * (m K : ℝ) := by
      have hTa_t := hTa t htTa
      have hM_bound : 4 * (Mmax + M1 + 10000 : ℝ) * (Real.log t) ^ Dbig ≤ t :=
        le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (le_of_lt hlogt_pos) _)) hTa_t
      have hexp_le : (E * K + 2) + 1 ≤ Dbig := by
        have h2 : E * K + 2 ≤ K * (E * K + 2) := Nat.le_mul_of_pos_left _ (by omega)
        have h3 : K * (E * K + 2) + 1 ≤ Dbig := by
          dsimp only [Dbig]
          have hpow : 1 ≤ 2 ^ K := Nat.one_le_two_pow
          omega
        exact le_trans (Nat.add_le_add_right h2 1) h3
      have hq_pow : (q : ℝ) ^ (E * K + 2) * Real.log t ≤ (Real.log t) ^ Dbig := by
        calc (q : ℝ) ^ (E * K + 2) * Real.log t
            ≤ (Real.log t) ^ (E * K + 2) * Real.log t :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (le_of_lt hq_pos) hq_le _) (le_of_lt hlogt_pos)
          _ = (Real.log t) ^ ((E * K + 2) + 1) := (pow_succ (Real.log t) (E * K + 2)).symm
          _ ≤ (Real.log t) ^ Dbig := pow_le_pow_right₀ (by linarith) hexp_le
      have hdiv_ge : 100 * Real.log t ≤ t / (2 * (q : ℝ) ^ (E * K + 2)) := by
        rw [le_div_iff₀ (by positivity)]
        have h40000 : (200 : ℝ) ≤ 4 * (Mmax + M1 + 10000 : ℝ) := by
          have : (0 : ℝ) ≤ (Mmax : ℝ) := Nat.cast_nonneg _
          have : (0 : ℝ) ≤ (M1 : ℝ) := Nat.cast_nonneg _
          linarith
        calc 100 * Real.log t * (2 * (q : ℝ) ^ (E * K + 2))
            = 200 * ((q : ℝ) ^ (E * K + 2) * Real.log t) := by ring
          _ ≤ 4 * (Mmax + M1 + 10000 : ℝ) * (Real.log t) ^ Dbig :=
              mul_le_mul h40000 hq_pow (by positivity) (by positivity)
          _ ≤ t := hM_bound
      linarith [hmK.1]
    linarith
  -- Verify overlap condition for every q_i in qs
  have hstep_qs : ∀ i (hi : i < qs.length),
      Real.log (qs[i] : ℝ) ≤ (B1K - A1K) +
        ((qs.take i).map (fun r : ℕ => Real.log (r : ℝ))).sum + δ := by
    intro i hi
    let p := qs[i]'hi
    have hp : p.Prime := hqs_prime p (List.getElem_mem hi)
    have hpn : p ≤ n := by
      have hpM : p ∣ Mrem := Nat.dvd_of_mem_primeFactorsList (List.getElem_mem hi)
      have hpN : p ∣ N := dvd_trans hpM (hMrem_mul ▸ dvd_mul_left Mrem M1K)
      exact hpf p (Nat.mem_primeFactors.mpr ⟨hp, hpN, by omega⟩)
    -- Any prime r < p dividing Mrem appears in qs.take i
    have hmem_take : ∀ r : ℕ, r.Prime → r < p → r ∣ Mrem → r ∈ qs.take i := by
      intro r hr hrlt hrM
      have hrmem : r ∈ qs := (Nat.mem_primeFactorsList (by omega)).mpr ⟨hr, hrM⟩
      obtain ⟨j, hj, hrj⟩ := List.getElem_of_mem hrmem
      have hji : j < i := by
        by_contra hge
        rcases eq_or_lt_of_le (show i ≤ j by omega) with rfl | hij
        · exact ne_of_lt hrlt hrj.symm
        · have hle := List.pairwise_iff_getElem.mp hqs_sorted.pairwise i j hi hj hij
          omega
      exact List.mem_iff_getElem.mpr ⟨j, by simp [List.length_take]; omega, by simp [hrj]⟩
    have hsum_ge_single : ∀ r : ℕ, r ∈ qs.take i →
        Real.log (r : ℝ) ≤ ((qs.take i).map (fun x : ℕ => Real.log (x : ℝ))).sum := by
      intro r hr
      have hnn : ∀ y ∈ (qs.take i).map (fun x : ℕ => Real.log (x : ℝ)), 0 ≤ y := by
        intro y hy
        rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
        exact Real.log_nonneg (by exact_mod_cast (hqs_pos x (List.mem_of_mem_take hx)))
      exact List.single_le_sum hnn (Real.log (r : ℝ)) (List.mem_map.mpr ⟨r, hr, rfl⟩)
    have hlog2_lt1 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    change Real.log (p : ℝ) ≤ (B1K - A1K) +
      ((qs.take i).map (fun r : ℕ => Real.log (r : ℝ))).sum + δ
    by_cases hp2 : p = 2
    · rw [hp2]
      have hsum_nn : 0 ≤ ((qs.take i).map (fun x : ℕ => Real.log (x : ℝ))).sum :=
        List.sum_nonneg fun y hy => by
          rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
          exact Real.log_nonneg (by exact_mod_cast (hqs_pos x (List.mem_of_mem_take hx)))
      norm_cast
      linarith
    · have hp3 : 3 ≤ p := by have := hp.two_le; omega
      by_cases hpmK : p ≤ m K
      · -- Bertrand: prime r in (p/2, 2*(p/2)] satisfies r < p ≤ m K and p ≤ 2 * r
        obtain ⟨r, hr, hr1, hr2⟩ := Nat.exists_prime_lt_and_le_two_mul (p / 2) (by omega)
        have hrlt : r < p := by
          have hp_odd : p % 2 = 1 := by
            rcases Nat.even_or_odd p with hev | hodd
            · exfalso; exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (even_iff_two_dvd.mp hev)).symm
            · exact Nat.odd_iff.mp hodd
          omega
        have hrM : r ∣ Mrem := hdvd_Mrem_of_prime r hr (Or.inl (by omega))
        have hr_in := hmem_take r hr hrlt hrM
        have hp_le2r : p ≤ 2 * r := by omega
        have hlogp : Real.log (p : ℝ) ≤ Real.log 2 + Real.log (r : ℝ) := by
          calc Real.log (p : ℝ) ≤ Real.log ((2 * r : ℕ) : ℝ) :=
                Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hp_le2r)
            _ = Real.log 2 + Real.log (r : ℝ) := by
                push_cast; rw [Real.log_mul (by norm_num) (by exact_mod_cast hr.ne_zero)]
        linarith [hsum_ge_single r hr_in]
      · by_cases hp16 : p ≤ 16 * m 1
        · -- Every prime r ≤ m K is in qs.take i, so sum ≥ θ(m K) ≥ log(16 * m 1) ≥ log p
          have hsub_nd : (Nat.primesLE (m K)) ⊆ (qs.take i).toFinset := by
            intro r hr
            rw [List.mem_toFinset]
            obtain ⟨hrm, hrp⟩ := Nat.mem_primesLE.mp hr
            exact hmem_take r hrp (by omega) (hdvd_Mrem_of_prime r hrp (Or.inl hrm))
          have hsum_ge_theta : Chebyshev.theta (m K) ≤
              ((qs.take i).map (fun x : ℕ => Real.log (x : ℝ))).sum := by
            rw [Chebyshev.theta_eq_sum_primesLE_log]
            have h1 : ∑ r ∈ Nat.primesLE (m K), Real.log (r : ℝ) ≤
                ∑ r ∈ (qs.take i).toFinset, Real.log (r : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_nd fun r hr _ =>
                Real.log_nonneg (by exact_mod_cast hqs_pos r (List.mem_of_mem_take (List.mem_toFinset.mp hr)))
            have h2 : ∑ r ∈ (qs.take i).toFinset, Real.log (r : ℝ) ≤
                ((qs.take i).map (fun x : ℕ => Real.log (x : ℝ))).sum := by
              have hnd : (qs.take i).dedup.Sublist (qs.take i) := List.dedup_sublist _
              have h3 : ∑ r ∈ (qs.take i).toFinset, Real.log (r : ℝ) =
                  ((qs.take i).dedup.map (fun x : ℕ => Real.log (x : ℝ))).sum := by
                rw [show (qs.take i).toFinset = (qs.take i).dedup.toFinset by ext x; simp,
                  List.sum_toFinset _ (List.nodup_dedup _)]
              rw [h3]
              exact (hnd.map (fun x : ℕ => Real.log (x : ℝ))).sum_le_sum fun y hy => by
                rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
                exact Real.log_nonneg (by exact_mod_cast (hqs_pos x (List.mem_of_mem_take hx)))
            exact le_trans h1 h2
          have hlogp : Real.log (p : ℝ) ≤ Real.log ((16 * m 1 : ℕ) : ℝ) :=
            Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hp16)
          linarith
        · -- p > 16 * m 1: Bertrand gives prime r ∈ (p/2, 2*(p/2)] ⊆ (8 * m 1, p), so r ∣ Mrem
          obtain ⟨r, hr, hr1, hr2⟩ := Nat.exists_prime_lt_and_le_two_mul (p / 2) (by omega)
          have hrlt : r < p := by
            have hp_odd : p % 2 = 1 := by
              rcases Nat.even_or_odd p with hev | hodd
              · exfalso; exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (even_iff_two_dvd.mp hev)).symm
              · exact Nat.odd_iff.mp hodd
            omega
          have hrM : r ∣ Mrem := hdvd_Mrem_of_prime r hr (Or.inr ⟨by omega, by omega⟩)
          have hr_in := hmem_take r hr hrlt hrM
          have hp_le2r : p ≤ 2 * r := by omega
          have hlogp : Real.log (p : ℝ) ≤ Real.log 2 + Real.log (r : ℝ) := by
            calc Real.log (p : ℝ) ≤ Real.log ((2 * r : ℕ) : ℝ) :=
                  Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hp_le2r)
              _ = Real.log 2 + Real.log (r : ℝ) := by
                  push_cast; rw [Real.log_mul (by norm_num) (by exact_mod_cast hr.ne_zero)]
          linarith [hsum_ge_single r hr_in]
  obtain ⟨Efinal, hcovFinal⟩ := isDivCovered_add_primes hcov1K qs hqs_pos hstep_qs
  rw [hqs_prod, hMrem_mul] at hcovFinal
  have hsum_qs : (qs.map (fun r : ℕ => Real.log (r : ℝ))).sum = Real.log (Mrem : ℝ) := by
    have hprod_log : ∀ l : List ℕ, (∀ r ∈ l, 0 < r) →
        Real.log ((l.prod : ℕ) : ℝ) = (l.map (fun r : ℕ => Real.log (r : ℝ))).sum := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons r rs ih =>
        intro hl
        have hr : 0 < r := hl r (List.mem_cons_self ..)
        have hrs : ∀ x ∈ rs, 0 < x := fun x hx => hl x (List.mem_cons_of_mem _ hx)
        have hprod_pos : 0 < rs.prod := List.prod_pos hrs
        rw [List.prod_cons, Nat.cast_mul, Real.log_mul (by exact_mod_cast hr.ne')
          (by exact_mod_cast hprod_pos.ne'), ih hrs]
        simp
    rw [← hprod_log qs hqs_pos, hqs_prod]
  have hBfinal_ge : t ≤ B1K + (qs.map (fun r : ℕ => Real.log (r : ℝ))).sum := by
    rw [hsum_qs]
    have hlogN : Real.log (N : ℝ) = Real.log (M1K : ℝ) + Real.log (Mrem : ℝ) := by
      rw [← hMrem_mul, Nat.cast_mul, Real.log_mul (by exact_mod_cast hM1K_pos.ne')
        (by exact_mod_cast hMrem_pos.ne')]
    have hB1K_nn : 0 ≤ B1K := by
      obtain ⟨dB, hdB, hlogB⟩ := hcov1K.2.2.1
      rw [← hlogB]
      exact Real.log_nonneg (by exact_mod_cast (hcov1K.1 dB hdB).1)
    linarith
  obtain ⟨d, hdE, hd1, hd2⟩ := hcovFinal.2.2.2 t (by linarith) hBfinal_ge
  exact ⟨d, (hcovFinal.1 d hdE).1, (hcovFinal.1 d hdE).2, hd1, hd2⟩

end MainDensityTheorem

section DivisorOrderingAndMainTheorems

/-- Basic properties of `Nat.nth (· ∣ N)` for `1 ≤ N`. -/
private lemma divisors_finite {N : ℕ} (hN : 1 ≤ N) : (Set.ofPred (· ∣ N)).Finite := by
  have heq : Set.ofPred (· ∣ N) = (N.divisors : Set ℕ) := by
    ext d; simp [Nat.mem_divisors, show N ≠ 0 by omega]
  rw [heq]
  exact Finset.finite_toSet _

private lemma toFinset_divisors {N : ℕ} (hN : 1 ≤ N) :
    (divisors_finite hN).toFinset = N.divisors := by
  ext d
  simp [Nat.mem_divisors, show N ≠ 0 by omega]

private lemma nth_dvd_mem {N i : ℕ} (hN : 1 ≤ N) (hi : i < N.divisors.card) :
    Nat.nth (· ∣ N) i ∣ N := by
  have hf := divisors_finite hN
  exact Nat.nth_mem_of_lt_card hf (by rwa [toFinset_divisors hN])

private lemma nth_dvd_pos {N i : ℕ} (hN : 1 ≤ N) (hi : i < N.divisors.card) :
    0 < Nat.nth (· ∣ N) i :=
  Nat.pos_of_dvd_of_pos (nth_dvd_mem hN hi) hN

private lemma nth_dvd_strictMono {N i j : ℕ} (hN : 1 ≤ N) (hij : i < j)
    (hj : j < N.divisors.card) :
    Nat.nth (· ∣ N) i < Nat.nth (· ∣ N) j :=
  Nat.nth_lt_nth_of_lt_card (divisors_finite hN) hij (by rwa [toFinset_divisors hN])

private lemma nth_dvd_succ_le {N i d : ℕ} (hN : 1 ≤ N) (hi : i + 1 < N.divisors.card)
    (hd : d ∣ N) (hlt : Nat.nth (· ∣ N) i < d) :
    Nat.nth (· ∣ N) (i + 1) ≤ d := by
  have hf := divisors_finite hN
  have hc_eq : Nat.nth (· ∣ N) (Nat.count (· ∣ N) d) = d := Nat.nth_count hd
  have hcount_lt : Nat.count (· ∣ N) d < N.divisors.card := by
    rw [← toFinset_divisors hN]
    have hsub : (Finset.range d).filter (· ∣ N) ⊂ hf.toFinset := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_range] at hx
        exact (Set.Finite.mem_toFinset hf).mpr hx.2
      · intro heq
        have : d ∈ (Finset.range d).filter (· ∣ N) := heq ▸ (Set.Finite.mem_toFinset hf).mpr hd
        simp only [Finset.mem_filter, Finset.mem_range] at this
        omega
    rw [Nat.count_eq_card_filter_range]
    exact Finset.card_lt_card hsub
  have hi_lt : i < Nat.count (· ∣ N) d := by
    by_contra hge
    have hle : Nat.count (· ∣ N) d ≤ i := by omega
    rcases lt_or_eq_of_le hle with h | h
    · have := nth_dvd_strictMono hN h (by omega)
      rw [hc_eq] at this; omega
    · rw [← h, hc_eq] at hlt; omega
  have hle' : i + 1 ≤ Nat.count (· ∣ N) d := by omega
  rcases lt_or_eq_of_le hle' with h | h
  · exact le_of_lt (hc_eq ▸ nth_dvd_strictMono hN h hcount_lt)
  · rw [h, hc_eq]

private lemma nth_dvd_zero {N : ℕ} (hN : 1 ≤ N) : Nat.nth (· ∣ N) 0 = 1 := by
  have hcard : 0 < N.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
  have hpos := nth_dvd_pos hN hcard
  have hle : Nat.nth (· ∣ N) 0 ≤ 1 := by
    have h1 : 1 ∣ N := one_dvd N
    have hc := Nat.nth_count (p := (· ∣ N)) h1
    by_cases hc0 : Nat.count (· ∣ N) 1 = 0
    · rw [hc0] at hc; omega
    · have h0 : Nat.nth (· ∣ N) 0 < 1 :=
        Nat.nth_lt_of_lt_count (p := (· ∣ N)) (n := 1) (k := 0) (by omega)
      omega
  omega

private lemma nth_dvd_last {N : ℕ} (hN : 1 ≤ N) :
    Nat.nth (· ∣ N) (N.divisors.card - 1) = N := by
  have hcard : 0 < N.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
  have hdvd := nth_dvd_mem hN (by omega : N.divisors.card - 1 < N.divisors.card)
  have hle : Nat.nth (· ∣ N) (N.divisors.card - 1) ≤ N := Nat.le_of_dvd hN hdvd
  have hge : N ≤ Nat.nth (· ∣ N) (N.divisors.card - 1) := by
    have hNmem : N ∣ N := dvd_refl N
    have hcount_eq : Nat.count (· ∣ N) N = N.divisors.card - 1 := by
      rw [Nat.count_eq_card_filter_range]
      have heq : (Finset.range N).filter (· ∣ N) = N.divisors.erase N := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase, Nat.mem_divisors]
        constructor
        · rintro ⟨hxN, hxd⟩; exact ⟨by omega, hxd, by omega⟩
        · rintro ⟨hne, hxd, _⟩
          have := Nat.le_of_dvd hN hxd
          exact ⟨by omega, hxd⟩
      rw [heq, Finset.card_erase_of_mem (Nat.mem_divisors_self N (by omega))]
    rw [← hcount_eq, Nat.nth_count (p := (· ∣ N)) hNmem]
  omega

/-- Symmetry of divisors: `nth (· ∣ N) (k - 1 - i) = N / nth (· ∣ N) i`. -/
private lemma nth_dvd_symm {N i : ℕ} (hN : 1 ≤ N) (hi : i < N.divisors.card) :
    Nat.nth (· ∣ N) (N.divisors.card - 1 - i) = N / Nat.nth (· ∣ N) i := by
  let d := Nat.nth (· ∣ N) i
  have hd : d ∣ N := nth_dvd_mem hN hi
  have hd_pos : 0 < d := nth_dvd_pos hN hi
  have hq : N / d ∣ N := Nat.div_dvd_of_dvd hd
  have hcount : Nat.count (· ∣ N) (N / d) = N.divisors.card - 1 - i := by
    rw [Nat.count_eq_card_filter_range]
    let S_lt := (Finset.range (N / d)).filter (· ∣ N)
    let S_gt := N.divisors.filter (fun x => d < x)
    have hbij : S_lt.card = S_gt.card := by
      refine Finset.card_bij (fun x _ => N / x) ?_ ?_ ?_
      · intro x hx
        simp only [S_lt, Finset.mem_filter, Finset.mem_range] at hx
        have hx_pos : 0 < x := Nat.pos_of_dvd_of_pos hx.2 hN
        have hlt : d < N / x := by
          have hxmul : x * (N / x) = N := Nat.mul_div_cancel' hx.2
          have hdmul : d * (N / d) = N := Nat.mul_div_cancel' hd
          nlinarith
        exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hx.2, by omega⟩, hlt⟩
      · intro x1 hx1 x2 hx2 heq
        have h1 : x1 ∣ N := (Finset.mem_filter.mp hx1).2
        have h2 : x2 ∣ N := (Finset.mem_filter.mp hx2).2
        have hp1 : 0 < N / x1 := Nat.div_pos (Nat.le_of_dvd hN h1) (Nat.pos_of_dvd_of_pos h1 hN)
        have hmul1 : x1 * (N / x1) = N := Nat.mul_div_cancel' h1
        have hmul2 : x2 * (N / x2) = N := Nat.mul_div_cancel' h2
        rw [heq] at hmul1
        have hp2 : 0 < N / x2 := heq ▸ hp1
        exact Nat.eq_of_mul_eq_mul_right hp2 (hmul1.trans hmul2.symm)
      · intro y hy
        obtain ⟨hyD, hdy⟩ := Finset.mem_filter.mp hy
        have hyN : y ∣ N := (Nat.mem_divisors.mp hyD).1
        have hy_pos : 0 < y := Nat.pos_of_dvd_of_pos hyN hN
        refine ⟨N / y, ?_, Nat.div_div_self hyN (by omega)⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, Nat.div_dvd_of_dvd hyN⟩
        have hqy_pos : 0 < N / y := Nat.div_pos (Nat.le_of_dvd hN hyN) hy_pos
        have hymul : y * (N / y) = N := Nat.mul_div_cancel' hyN
        have hdmul : d * (N / d) = N := Nat.mul_div_cancel' hd
        nlinarith
    have hSgt : S_gt.card = N.divisors.card - 1 - i := by
      have hpart : (N.divisors.filter (fun x => x ≤ d)).card + S_gt.card = N.divisors.card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1
          ext x
          simp only [S_gt, Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro h
            by_cases hxd : x ≤ d
            · exact Or.inl ⟨h, hxd⟩
            · exact Or.inr ⟨h, by omega⟩
        · exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
      have hle_eq : N.divisors.filter (fun x => x ≤ d) =
          (Finset.range (i + 1)).image (Nat.nth (· ∣ N)) := by
        ext x
        simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨⟨hxN, _⟩, hxd⟩
          have hc := Nat.nth_count (p := (· ∣ N)) hxN
          refine ⟨Nat.count (· ∣ N) x, ?_, hc⟩
          by_contra hge
          have hlt : i < Nat.count (· ∣ N) x := by omega
          have hclt : Nat.count (· ∣ N) x < N.divisors.card := by
            rw [← toFinset_divisors hN, Nat.count_eq_card_filter_range]
            refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun y hy =>
              (Set.Finite.mem_toFinset _).mpr (Finset.mem_filter.mp hy).2, fun heq => by
              have : x ∈ (Finset.range x).filter (· ∣ N) := heq ▸ (Set.Finite.mem_toFinset _).mpr hxN
              simp only [Finset.mem_filter, Finset.mem_range] at this; omega⟩)
          have := nth_dvd_strictMono hN hlt hclt
          rw [hc] at this; omega
        · rintro ⟨j, hj, rfl⟩
          refine ⟨⟨nth_dvd_mem hN (by omega), by omega⟩, ?_⟩
          rcases lt_or_eq_of_le (by omega : j ≤ i) with hlt | rfl
          · exact le_of_lt (nth_dvd_strictMono hN hlt hi)
          · exact le_refl _
      have hinj : Set.InjOn (Nat.nth (· ∣ N)) (Finset.range (i + 1) : Set ℕ) := by
        intro j1 hj1 j2 hj2 heq
        simp only [Finset.coe_range, Set.mem_Iio] at hj1 hj2
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · exact ne_of_lt (nth_dvd_strictMono hN hlt (by omega)) heq
        · exact ne_of_gt (nth_dvd_strictMono hN hlt (by omega)) heq
      rw [hle_eq, Finset.card_image_of_injOn hinj, Finset.card_range] at hpart
      omega
    exact hbij.trans hSgt
  rw [← hcount, Nat.nth_count (p := (· ∣ N)) hq]

/-- Symmetry reduction: `h α N ≤ 2 * ∑_{d_i^2 ≤ N} (d_{i+1}/d_i - 1)^α`. -/
private lemma h_le_two_mul_half {α : ℝ} (_hα : 1 < α) {N : ℕ} (hN : 1 ≤ N) :
    h α N ≤ 2 * ∑ i ∈ Finset.univ.filter (fun i : Fin (N.divisors.card - 1) =>
      Nat.nth (· ∣ N) i * Nat.nth (· ∣ N) i ≤ N),
      ((Nat.nth (· ∣ N) (i + 1) : ℝ) / Nat.nth (· ∣ N) i - 1) ^ α := by
  let k := N.divisors.card - 1
  let f : Fin k → ℝ := fun i =>
    ((Nat.nth (· ∣ N) (i + 1) : ℝ) / Nat.nth (· ∣ N) i - 1) ^ α
  have hf_nn : ∀ i : Fin k, 0 ≤ f i := fun i => by
    have hlt := nth_dvd_strictMono hN (Nat.lt_succ_self i.val) (by omega)
    have hpos : (0 : ℝ) < Nat.nth (· ∣ N) i.val := by exact_mod_cast nth_dvd_pos hN (by omega)
    have hge1 : (1 : ℝ) ≤ (Nat.nth (· ∣ N) (i.val + 1) : ℝ) / (Nat.nth (· ∣ N) i.val : ℝ) :=
      (one_le_div hpos).mpr (by exact_mod_cast le_of_lt hlt)
    exact Real.rpow_nonneg (by linarith) α
  let rev : Fin k → Fin k := fun i => ⟨k - 1 - i.val, by omega⟩
  have hrev_eq : ∀ i : Fin k, f (rev i) = f i := by
    intro i
    dsimp only [f, rev]
    have h1 : k - 1 - i.val + 1 = N.divisors.card - 1 - i.val := by omega
    have h2 : k - 1 - i.val = N.divisors.card - 1 - (i.val + 1) := by omega
    rw [h1, h2, nth_dvd_symm hN (by omega), nth_dvd_symm hN (by omega)]
    have hd1 := nth_dvd_mem hN (show i.val < N.divisors.card by omega)
    have hd2 := nth_dvd_mem hN (show i.val + 1 < N.divisors.card by omega)
    have hmul1 : ((N / Nat.nth (· ∣ N) i.val : ℕ) : ℝ) * (Nat.nth (· ∣ N) i.val : ℝ) = (N : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel hd1
    have hmul2 : ((N / Nat.nth (· ∣ N) (i.val + 1) : ℕ) : ℝ) * (Nat.nth (· ∣ N) (i.val + 1) : ℝ) = (N : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel hd2
    have hpos1 : (Nat.nth (· ∣ N) i.val : ℝ) ≠ 0 := by exact_mod_cast (nth_dvd_pos hN (by omega)).ne'
    have hpos2 : (Nat.nth (· ∣ N) (i.val + 1) : ℝ) ≠ 0 := by exact_mod_cast (nth_dvd_pos hN (by omega)).ne'
    have hposq : ((N / Nat.nth (· ∣ N) (i.val + 1) : ℕ) : ℝ) ≠ 0 := by
      have : 0 < N / Nat.nth (· ∣ N) (i.val + 1) :=
        Nat.div_pos (Nat.le_of_dvd hN hd2) (nth_dvd_pos hN (by omega))
      exact_mod_cast this.ne'
    have hdiv : ((N / Nat.nth (· ∣ N) i.val : ℕ) : ℝ) / ((N / Nat.nth (· ∣ N) (i.val + 1) : ℕ) : ℝ) =
        (Nat.nth (· ∣ N) (i.val + 1) : ℝ) / (Nat.nth (· ∣ N) i.val : ℝ) := by
      rw [div_eq_div_iff hposq hpos1]
      nlinarith
    rw [hdiv]
  let S := Finset.univ.filter fun i : Fin k => Nat.nth (· ∣ N) i * Nat.nth (· ∣ N) i ≤ N
  have hcover : ∀ i : Fin k, i ∈ S ∨ rev i ∈ S := by
    intro i
    by_cases hi : Nat.nth (· ∣ N) i.val * Nat.nth (· ∣ N) i.val ≤ N
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
    · right
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp only [rev]
      have h2 : k - 1 - i.val = N.divisors.card - 1 - (i.val + 1) := by omega
      rw [h2, nth_dvd_symm hN (by omega)]
      have hlt := nth_dvd_strictMono hN (Nat.lt_succ_self i.val) (by omega)
      have hd2 := nth_dvd_mem hN (show i.val + 1 < N.divisors.card by omega)
      have hmul : (N / Nat.nth (· ∣ N) (i.val + 1)) * Nat.nth (· ∣ N) (i.val + 1) = N :=
        Nat.div_mul_cancel hd2
      have hgt : N < Nat.nth (· ∣ N) (i.val + 1) * Nat.nth (· ∣ N) (i.val + 1) := by nlinarith
      nlinarith
  have hrev_bij : ∑ i ∈ S.image rev, f i = ∑ i ∈ S, f i := by
    rw [Finset.sum_image]
    · exact Finset.sum_congr rfl fun i _ => hrev_eq i
    · intro i1 _ i2 _ heq
      apply Fin.ext
      have := congrArg Fin.val heq
      dsimp only [rev] at this
      omega
  have hunion : (Finset.univ : Finset (Fin k)) ⊆ S ∪ S.image rev := by
    intro i _
    rcases hcover i with h1 | h2
    · exact Finset.mem_union_left _ h1
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨rev i, h2, ?_⟩)
      apply Fin.ext; dsimp only [rev]; omega
  have hunion_le : ∑ i ∈ S ∪ S.image rev, f i ≤ (∑ i ∈ S, f i) + (∑ i ∈ S.image rev, f i) := by
    have h1 := Finset.sum_union_inter (s₁ := S) (s₂ := S.image rev) (f := f)
    have h2 : 0 ≤ ∑ i ∈ S ∩ S.image rev, f i := Finset.sum_nonneg fun i _ => hf_nn i
    linarith
  calc h α N = ∑ i ∈ (Finset.univ : Finset (Fin k)), f i := rfl
    _ ≤ ∑ i ∈ S ∪ S.image rev, f i := Finset.sum_le_sum_of_subset_of_nonneg hunion fun i _ _ => hf_nn i
    _ ≤ (∑ i ∈ S, f i) + (∑ i ∈ S.image rev, f i) := hunion_le
    _ = 2 * ∑ i ∈ S, f i := by rw [hrev_bij]; ring

/-- Unified Tenenbaum bound for smooth numbers with dense divisors: applies to BOTH `n!` and `lcm(1..n)`. -/
private lemma h_bounded_of_smooth {α : ℝ} (hα : 1 < α) :
    ∃ (N0 : ℕ) (C : ℝ), ∀ (n N : ℕ), N0 ≤ n → 1 ≤ N →
      primorial n ∣ N → (∀ p ∈ N.primeFactors, p ≤ n) →
      (∀ k ∈ Finset.Icc 1 n, k ∣ N) →
      Real.log (N : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) →
      h α N ≤ C := by
  let K : ℕ := ⌈2 / (α - 1)⌉₊ + 2
  have hK2 : 2 ≤ K := by omega
  have hK_exp : (2 : ℝ) ≤ ((K - 1 : ℕ) : ℝ) * (α - 1) := by
    have h1 : 2 / (α - 1) ≤ (⌈2 / (α - 1)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈2 / (α - 1)⌉₊ : ℝ) ≤ ((K - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : ⌈2 / (α - 1)⌉₊ ≤ K - 1)
    have h3 : 2 / (α - 1) ≤ ((K - 1 : ℕ) : ℝ) := le_trans h1 h2
    exact (div_le_iff₀ (sub_pos.mpr hα)).mp h3
  obtain ⟨t0, ht0_10, hdense⟩ := exists_dense_divisor K hK2
  let X0 : ℕ := ⌈Real.exp t0⌉₊ + 2
  -- Ensure log N ≥ 20 * t0 when n ≥ N0 (using primorial n ∣ N and theta_ge_045 n)
  let N0 : ℕ := max X0 (max 10000 (⌈100 * t0⌉₊ + 10))
  refine ⟨N0, 2 * ((X0 : ℝ) + 2 * (4 : ℝ) ^ α), fun n N hnN0 hN1 hprim hpf hallDvd hNle => ?_⟩
  have hlogN_ge : 20 * t0 ≤ Real.log (N : ℝ) := by
    have hprim_le : primorial n ≤ N := Nat.le_of_dvd hN1 hprim
    have hlog_prim : Chebyshev.theta n = Real.log ((primorial n : ℕ) : ℝ) := by
      rw [Chebyshev.theta_eq_log_primorial]; simp
    have hn10000 : 10000 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hnN0)
    have hn100t : 100 * t0 ≤ (n : ℝ) := by
      have : (⌈100 * t0⌉₊ : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast le_trans (Nat.le_add_right _ 10) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnN0))
      linarith [Nat.le_ceil (100 * t0)]
    have hth_ge : 0.45 * (n : ℝ) ≤ Chebyshev.theta n := theta_ge_045 hn10000
    have hle_N : Real.log ((primorial n : ℕ) : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by exact_mod_cast primorial_pos n) (by exact_mod_cast hprim_le)
    linarith
  -- Apply symmetry reduction h α N ≤ 2 * ∑_{S} f i
  refine le_trans (h_le_two_mul_half hα hN1) ?_
  gcongr
  let k := N.divisors.card - 1
  let f : Fin k → ℝ := fun i =>
    ((Nat.nth (· ∣ N) (i + 1) : ℝ) / Nat.nth (· ∣ N) i - 1) ^ α
  let S : Finset (Fin k) := Finset.univ.filter fun i : Fin k => Nat.nth (· ∣ N) i * Nat.nth (· ∣ N) i ≤ N
  let S_small : Finset (Fin k) := S.filter fun i => Nat.nth (· ∣ N) i < X0
  let S_large : Finset (Fin k) := S.filter fun i => ¬ Nat.nth (· ∣ N) i < X0
  have hsplit : ∑ i ∈ S, f i = (∑ i ∈ S_small, f i) + (∑ i ∈ S_large, f i) := by
    rw [← Finset.sum_union]
    · congr 1; exact (Finset.filter_union_filter_not_eq _ _).symm
    · exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  rw [hsplit]
  refine add_le_add ?_ ?_
  · -- Small divisors: d_i < X0 ≤ n, so d_{i+1} = d_i + 1 and f i ≤ 1
    have hf_le1 : ∀ i ∈ S_small, f i ≤ 1 := by
      intro i hi
      have hltX0 : Nat.nth (· ∣ N) i.val < X0 := (Finset.mem_filter.mp hi).2
      have hX0_le_n : X0 ≤ n := le_trans (le_max_left _ _) hnN0
      have hd_pos : 0 < Nat.nth (· ∣ N) i.val := nth_dvd_pos hN1 (by omega)
      have hnext_dvd : Nat.nth (· ∣ N) i.val + 1 ∣ N :=
        hallDvd _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have hnext_le : Nat.nth (· ∣ N) (i.val + 1) ≤ Nat.nth (· ∣ N) i.val + 1 :=
        nth_dvd_succ_le hN1 (by omega) hnext_dvd (Nat.lt_succ_self _)
      have hratio_le : (Nat.nth (· ∣ N) (i.val + 1) : ℝ) / (Nat.nth (· ∣ N) i.val : ℝ) - 1 ≤ 1 := by
        have hposR : (0 : ℝ) < Nat.nth (· ∣ N) i.val := by exact_mod_cast hd_pos
        have h1 : (Nat.nth (· ∣ N) (i.val + 1) : ℝ) ≤ (Nat.nth (· ∣ N) i.val : ℝ) + 1 := by
          exact_mod_cast hnext_le
        have h2 : (1 : ℝ) ≤ (Nat.nth (· ∣ N) i.val : ℝ) := by exact_mod_cast hd_pos
        rw [sub_le_iff_le_add, div_le_iff₀ hposR]
        linarith
      have hratio_nn : 0 ≤ (Nat.nth (· ∣ N) (i.val + 1) : ℝ) / (Nat.nth (· ∣ N) i.val : ℝ) - 1 := by
        have hlt := nth_dvd_strictMono hN1 (Nat.lt_succ_self i.val) (by omega)
        have hposR : (0 : ℝ) < Nat.nth (· ∣ N) i.val := by exact_mod_cast hd_pos
        have hleR : (Nat.nth (· ∣ N) i.val : ℝ) ≤ (Nat.nth (· ∣ N) (i.val + 1) : ℝ) := by
          exact_mod_cast le_of_lt hlt
        have := (one_le_div hposR).mpr hleR
        linarith
      calc f i ≤ (1 : ℝ) ^ α := Real.rpow_le_rpow hratio_nn hratio_le (by linarith)
        _ = 1 := Real.one_rpow α
    have hcard_small : S_small.card ≤ X0 := by
      have hinj : Set.InjOn (fun i : Fin k => Nat.nth (· ∣ N) i.val) (S_small : Set (Fin k)) := by
        intro i1 _ i2 _ heq
        apply Fin.ext
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · exact ne_of_lt (nth_dvd_strictMono hN1 hlt (by omega)) heq
        · exact ne_of_gt (nth_dvd_strictMono hN1 hlt (by omega)) heq
      have hsub : S_small.image (fun i : Fin k => Nat.nth (· ∣ N) i.val) ⊆ Finset.range X0 := by
        intro d hd
        rcases Finset.mem_image.mp hd with ⟨i, hi, rfl⟩
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      calc S_small.card = (S_small.image (fun i : Fin k => Nat.nth (· ∣ N) i.val)).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range X0).card := Finset.card_le_card hsub
        _ = X0 := Finset.card_range X0
    calc ∑ i ∈ S_small, f i ≤ ∑ _i ∈ S_small, (1 : ℝ) := Finset.sum_le_sum hf_le1
      _ = (S_small.card : ℝ) := by simp
      _ ≤ (X0 : ℝ) := by exact_mod_cast hcard_small
  · -- Large divisors: X0 ≤ d_i ≤ √N; group by b = ⌊log d_i⌋₊ ∈ Icc 1 M
    let M : ℕ := ⌊Real.log (N : ℝ)⌋₊ + 1
    let blk (b : ℕ) : Finset (Fin k) :=
      S_large.filter fun i => ⌊Real.log (Nat.nth (· ∣ N) i.val : ℝ)⌋₊ = b
    have hpart : S_large = (Finset.Icc 1 M).biUnion blk := by
      ext i
      simp only [Finset.mem_biUnion, Finset.mem_Icc, blk, Finset.mem_filter]
      constructor
      · intro hi
        have hgeX0 : X0 ≤ Nat.nth (· ∣ N) i.val := by
          have := (Finset.mem_filter.mp hi).2; omega
        have hlog_ge : t0 ≤ Real.log (Nat.nth (· ∣ N) i.val : ℝ) := by
          have hexp : Real.exp t0 ≤ (Nat.nth (· ∣ N) i.val : ℝ) := by
            have : Real.exp t0 ≤ (X0 : ℝ) := by
              have := Nat.le_ceil (Real.exp t0)
              dsimp only [X0]; push_cast; linarith
            exact le_trans this (by exact_mod_cast hgeX0)
          calc t0 = Real.log (Real.exp t0) := (Real.log_exp t0).symm
            _ ≤ Real.log (Nat.nth (· ∣ N) i.val : ℝ) := Real.log_le_log (Real.exp_pos t0) hexp
        have hlog_le : Real.log (Nat.nth (· ∣ N) i.val : ℝ) ≤ Real.log (N : ℝ) :=
          Real.log_le_log (by exact_mod_cast nth_dvd_pos hN1 (by omega))
            (by exact_mod_cast Nat.le_of_dvd hN1 (nth_dvd_mem hN1 (by omega)))
        refine ⟨⌊Real.log (Nat.nth (· ∣ N) i.val : ℝ)⌋₊, ⟨?_, ?_⟩, hi, rfl⟩
        · exact Nat.le_floor (by rw [Nat.cast_one]; linarith)
        · exact le_trans (Nat.floor_mono hlog_le) (Nat.le_succ _)
      · rintro ⟨_, _, hi, _⟩; exact hi
    have hdisj : (Finset.Icc 1 M : Set ℕ).PairwiseDisjoint blk := by
      intro b1 _ b2 _ hne
      exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2)
    rw [hpart, Finset.sum_biUnion hdisj]
    have hblk_bound : ∀ b ∈ Finset.Icc 1 M,
        ∑ i ∈ blk b, f i ≤ (4 : ℝ) ^ α * (1 / (b : ℝ) ^ 2) := by
      intro b hb
      by_cases hne : (blk b).Nonempty
      · have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
        have hbR_pos : (0 : ℝ) < b := by exact_mod_cast hb1
        -- For every i ∈ blk b, log(d_{i+1}) - log(d_i) ≤ 2 / b^(K-1) ≤ 1/2
        have hgap : ∀ i ∈ blk b,
            Real.log (Nat.nth (· ∣ N) (i.val + 1) : ℝ) - Real.log (Nat.nth (· ∣ N) i.val : ℝ) ≤
              2 / (b : ℝ) ^ (K - 1) ∧
            (b : ℝ) ≤ Real.log (Nat.nth (· ∣ N) i.val : ℝ) ∧
            Real.log (Nat.nth (· ∣ N) i.val : ℝ) < (b : ℝ) + 1 ∧
            (10 : ℝ) ≤ Real.log (Nat.nth (· ∣ N) i.val : ℝ) := by
          intro i hi
          have hiL : i ∈ S_large := (Finset.mem_filter.mp hi).1
          have hfl : ⌊Real.log (Nat.nth (· ∣ N) i.val : ℝ)⌋₊ = b := (Finset.mem_filter.mp hi).2
          have hiS : i ∈ S := (Finset.mem_filter.mp hiL).1
          have hgeX0 : X0 ≤ Nat.nth (· ∣ N) i.val := by
            have := (Finset.mem_filter.mp hiL).2; omega
          have hsq : Nat.nth (· ∣ N) i.val * Nat.nth (· ∣ N) i.val ≤ N := (Finset.mem_filter.mp hiS).2
          have hdi_pos : (0 : ℝ) < Nat.nth (· ∣ N) i.val := by exact_mod_cast nth_dvd_pos hN1 (by omega)
          have hlog_ge_t0 : t0 ≤ Real.log (Nat.nth (· ∣ N) i.val : ℝ) := by
            have hexp : Real.exp t0 ≤ (Nat.nth (· ∣ N) i.val : ℝ) := by
              have : Real.exp t0 ≤ (X0 : ℝ) := by
                have := Nat.le_ceil (Real.exp t0)
                dsimp only [X0]; push_cast; linarith
              exact le_trans this (by exact_mod_cast hgeX0)
            calc t0 = Real.log (Real.exp t0) := (Real.log_exp t0).symm
              _ ≤ Real.log (Nat.nth (· ∣ N) i.val : ℝ) := Real.log_le_log (Real.exp_pos t0) hexp
          have hlog_di_pos : 0 < Real.log (Nat.nth (· ∣ N) i.val : ℝ) := by linarith
          have hlog_le_half : Real.log (Nat.nth (· ∣ N) i.val : ℝ) ≤ (1 / 2 : ℝ) * Real.log (N : ℝ) := by
            have hsqR : (Nat.nth (· ∣ N) i.val : ℝ) * (Nat.nth (· ∣ N) i.val : ℝ) ≤ (N : ℝ) := by
              exact_mod_cast hsq
            have h1 := Real.log_le_log (mul_pos hdi_pos hdi_pos) hsqR
            rw [Real.log_mul (ne_of_gt hdi_pos) (ne_of_gt hdi_pos)] at h1
            linarith
          have hb_le : (b : ℝ) ≤ Real.log (Nat.nth (· ∣ N) i.val : ℝ) := by
            rw [← hfl]; exact Nat.floor_le (by linarith)
          have hb_lt : Real.log (Nat.nth (· ∣ N) i.val : ℝ) < (b : ℝ) + 1 := by
            rw [← hfl]; exact Nat.lt_floor_add_one _
          -- Apply hdense at t = log d_i + 1 / (2 * (log d_i)^(K-1))
          let t1 := Real.log (Nat.nth (· ∣ N) i.val : ℝ) +
              1 / (2 * (Real.log (Nat.nth (· ∣ N) i.val : ℝ)) ^ (K - 1))
          have hstep_pos : (0 : ℝ) < 1 / (2 * (Real.log (Nat.nth (· ∣ N) i.val : ℝ)) ^ (K - 1)) := by
            positivity
          have ht1_lo : t0 ≤ t1 := by dsimp [t1]; linarith
          have ht1_hi : t1 ≤ (3 / 5 : ℝ) * Real.log (N : ℝ) := by
            have hsm : 1 / (2 * (Real.log (Nat.nth (· ∣ N) i.val : ℝ)) ^ (K - 1)) ≤ 1 := by
              have hge1 : (1 : ℝ) ≤ (Real.log (Nat.nth (· ∣ N) i.val : ℝ)) ^ (K - 1) :=
                one_le_pow₀ (by linarith)
              rw [div_le_one (by positivity)]; linarith
            dsimp only [t1]
            linarith
          obtain ⟨d, hd_pos, hdN, hd1, hd2⟩ := hdense n N hN1 hprim hpf hNle t1 ht1_lo ht1_hi
          have hd_gt : Nat.nth (· ∣ N) i.val < d := by
            have hlog_lt : Real.log (Nat.nth (· ∣ N) i.val : ℝ) < Real.log (d : ℝ) := by
              dsimp only [t1] at hd1
              linarith
            by_contra hle
            have hleR : (d : ℝ) ≤ (Nat.nth (· ∣ N) i.val : ℝ) := by exact_mod_cast (by omega : d ≤ Nat.nth (· ∣ N) i.val)
            have := Real.log_le_log (by exact_mod_cast hd_pos) hleR
            linarith
          have hsucc_le : Nat.nth (· ∣ N) (i.val + 1) ≤ d :=
            nth_dvd_succ_le hN1 (by omega) hdN hd_gt
          have hlog_succ_le : Real.log (Nat.nth (· ∣ N) (i.val + 1) : ℝ) ≤ Real.log (d : ℝ) :=
            Real.log_le_log (by exact_mod_cast nth_dvd_pos hN1 (by omega)) (by exact_mod_cast hsucc_le)
          have ht1_ge : (b : ℝ) ≤ t1 := by dsimp only [t1]; linarith
          have h1 : 1 / t1 ^ (K - 1) ≤ 1 / (b : ℝ) ^ (K - 1) :=
            one_div_le_one_div_of_le (pow_pos hbR_pos _) (pow_le_pow_left₀ (le_of_lt hbR_pos) ht1_ge _)
          have h2 : 1 / (2 * (Real.log (Nat.nth (· ∣ N) i.val : ℝ)) ^ (K - 1)) ≤ 1 / (b : ℝ) ^ (K - 1) := by
            have : (b : ℝ) ^ (K - 1) ≤ 2 * (Real.log (Nat.nth (· ∣ N) i.val : ℝ)) ^ (K - 1) := by
              have := pow_le_pow_left₀ (le_of_lt hbR_pos) hb_le (K - 1)
              linarith [pow_pos hbR_pos (K - 1)]
            exact one_div_le_one_div_of_le (pow_pos hbR_pos _) this
          refine ⟨?_, hb_le, hb_lt, by linarith⟩
          have htwo : 1 / (b : ℝ) ^ (K - 1) + 1 / (b : ℝ) ^ (K - 1) = 2 / (b : ℝ) ^ (K - 1) := by ring
          dsimp only [t1] at hd2
          linarith
        -- Notice b ≥ 9 since log d_i ≥ 10 for i ∈ blk b
        have ⟨i0, hi0⟩ := hne
        have hb9 : (9 : ℝ) ≤ (b : ℝ) := by
          have := hgap i0 hi0
          linarith
        have hgap_half : 2 / (b : ℝ) ^ (K - 1) ≤ 1 / 2 := by
          have hb_pow : (4 : ℝ) ≤ (b : ℝ) ^ (K - 1) := by
            have : (b : ℝ) ^ 1 ≤ (b : ℝ) ^ (K - 1) := pow_le_pow_right₀ (by linarith) (by omega)
            rw [pow_one] at this; linarith
          rw [div_le_div_iff₀ (pow_pos hbR_pos _) (by norm_num)]
          linarith
        have hterm : ∀ i ∈ blk b,
            f i ≤ (4 / (b : ℝ) ^ (K - 1)) ^ (α - 1) *
              (2 * (Real.log (Nat.nth (· ∣ N) (i.val + 1) : ℝ) - Real.log (Nat.nth (· ∣ N) i.val : ℝ))) := by
          intro i hi
          have hg := hgap i hi
          have hdi_pos : (0 : ℝ) < Nat.nth (· ∣ N) i.val := by exact_mod_cast nth_dvd_pos hN1 (by omega)
          have hdi1_pos : (0 : ℝ) < Nat.nth (· ∣ N) (i.val + 1) := by exact_mod_cast nth_dvd_pos hN1 (by omega)
          let u := Real.log (Nat.nth (· ∣ N) (i.val + 1) : ℝ) - Real.log (Nat.nth (· ∣ N) i.val : ℝ)
          have hu0 : 0 ≤ u := by
            have hlt := nth_dvd_strictMono hN1 (Nat.lt_succ_self i.val) (by omega)
            have hleR : (Nat.nth (· ∣ N) i.val : ℝ) ≤ (Nat.nth (· ∣ N) (i.val + 1) : ℝ) := by
              exact_mod_cast le_of_lt hlt
            have := Real.log_le_log hdi_pos hleR
            linarith
          have hu_le : u ≤ 2 / (b : ℝ) ^ (K - 1) := hg.1
          have hratio_eq : (Nat.nth (· ∣ N) (i.val + 1) : ℝ) / (Nat.nth (· ∣ N) i.val : ℝ) - 1 =
              Real.exp u - 1 := by
            dsimp only [u]
            rw [Real.exp_sub, Real.exp_log hdi1_pos, Real.exp_log hdi_pos]
          have hratio_le : Real.exp u - 1 ≤ 2 * u := exp_sub_one_le_two_mul hu0 (le_trans hu_le hgap_half)
          have hratio_le2 : Real.exp u - 1 ≤ 4 / (b : ℝ) ^ (K - 1) := by
            have : 2 * (2 / (b : ℝ) ^ (K - 1)) = 4 / (b : ℝ) ^ (K - 1) := by ring
            linarith
          have hratio_nn : 0 ≤ Real.exp u - 1 := by
            have := Real.one_le_exp hu0; linarith
          have hsplit_pow : (Real.exp u - 1) ^ α = (Real.exp u - 1) ^ (α - 1) * (Real.exp u - 1) := by
            by_cases h0 : Real.exp u - 1 = 0
            · rw [h0, Real.zero_rpow (by linarith), mul_zero]
            · have hpos : 0 < Real.exp u - 1 := lt_of_le_of_ne hratio_nn (Ne.symm h0)
              conv_lhs => rw [show α = (α - 1) + 1 by ring]
              rw [Real.rpow_add hpos, Real.rpow_one]
          dsimp only [f]
          rw [hratio_eq, hsplit_pow]
          exact mul_le_mul (Real.rpow_le_rpow hratio_nn hratio_le2 (by linarith)) hratio_le
            hratio_nn (Real.rpow_nonneg (by positivity) _)
        -- Sum of log gaps over blk b is at most 2 (telescoping on [b, b + 2])!
        have hsum_log : ∑ i ∈ blk b,
            (Real.log (Nat.nth (· ∣ N) (i.val + 1) : ℝ) - Real.log (Nat.nth (· ∣ N) i.val : ℝ)) ≤ 2 := by
          let imin := (blk b).min' hne
          let imax := (blk b).max' hne
          have hmin_mem : imin ∈ blk b := Finset.min'_mem _ hne
          have hmax_mem : imax ∈ blk b := Finset.max'_mem _ hne
          have hsub_Icc : blk b ⊆ (Finset.Icc imin.val imax.val).attach.image
              (fun x => (⟨x.val, by
                have := (Finset.mem_Icc.mp x.prop).2
                omega⟩ : Fin k)) := by
            intro i hi
            have h1 : imin ≤ i := Finset.min'_le _ i hi
            have h2 : i ≤ imax := Finset.le_max' _ i hi
            exact Finset.mem_image.mpr ⟨⟨i.val, Finset.mem_Icc.mpr ⟨h1, h2⟩⟩,
              Finset.mem_attach _ _, Fin.ext rfl⟩
          have hsum_le_Icc : ∑ i ∈ blk b,
              (Real.log (Nat.nth (· ∣ N) (i.val + 1) : ℝ) - Real.log (Nat.nth (· ∣ N) i.val : ℝ)) ≤
              ∑ j ∈ Finset.Icc imin.val imax.val,
                (Real.log (Nat.nth (· ∣ N) (j + 1) : ℝ) - Real.log (Nat.nth (· ∣ N) j : ℝ)) := by
            have h1 := Finset.sum_le_sum_of_subset_of_nonneg
              (f := fun i : Fin k => Real.log (Nat.nth (· ∣ N) (i.val + 1) : ℝ) -
                Real.log (Nat.nth (· ∣ N) i.val : ℝ)) hsub_Icc fun i _ _ => by
              have hlt := nth_dvd_strictMono hN1 (Nat.lt_succ_self i.val) (by omega)
              have hpos : (0 : ℝ) < Nat.nth (· ∣ N) i.val := by exact_mod_cast nth_dvd_pos hN1 (by omega)
              have hleR : (Nat.nth (· ∣ N) i.val : ℝ) ≤ (Nat.nth (· ∣ N) (i.val + 1) : ℝ) := by
                exact_mod_cast le_of_lt hlt
              have := Real.log_le_log hpos hleR
              linarith
            refine le_trans h1 (le_of_eq ?_)
            rw [Finset.sum_image]
            · rw [← Finset.sum_attach (Finset.Icc imin.val imax.val)]
            · intro x _ y _ heq
              exact Subtype.ext (congrArg Fin.val heq)
          have htel : ∑ j ∈ Finset.Icc imin.val imax.val,
              (Real.log (Nat.nth (· ∣ N) (j + 1) : ℝ) - Real.log (Nat.nth (· ∣ N) j : ℝ)) =
              Real.log (Nat.nth (· ∣ N) (imax.val + 1) : ℝ) - Real.log (Nat.nth (· ∣ N) imin.val : ℝ) := by
            have hle : imin.val ≤ imax.val := Finset.min'_le _ imax hmax_mem
            have hgen : ∀ a c : ℕ, a ≤ c →
                ∑ j ∈ Finset.Icc a c,
                  (Real.log (Nat.nth (· ∣ N) (j + 1) : ℝ) - Real.log (Nat.nth (· ∣ N) j : ℝ)) =
                Real.log (Nat.nth (· ∣ N) (c + 1) : ℝ) - Real.log (Nat.nth (· ∣ N) a : ℝ) := by
              intro a c
              induction c with
              | zero =>
                intro h
                have ha0 : a = 0 := by omega
                subst ha0; simp
              | succ c ih =>
                intro h
                by_cases hac : a = c + 1
                · subst hac; simp
                · have hIcc : Finset.Icc a (c + 1) = insert (c + 1) (Finset.Icc a c) := by
                    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                  have hnot : c + 1 ∉ Finset.Icc a c := by simp only [Finset.mem_Icc]; omega
                  rw [hIcc, Finset.sum_insert hnot, ih (by omega)]
                  ring
            exact hgen imin.val imax.val hle
          have hmin_g := hgap imin hmin_mem
          have hmax_g := hgap imax hmax_mem
          linarith
        -- Combine: ∑ f i ≤ (4 / b^(K-1))^(α-1) * 4 = 4^α / b^((K-1)(α-1)) ≤ 4^α / b^2
        have hpow_le : (4 / (b : ℝ) ^ (K - 1)) ^ (α - 1) * 4 ≤ (4 : ℝ) ^ α * (1 / (b : ℝ) ^ 2) := by
          rw [Real.div_rpow (by norm_num) (pow_nonneg (le_of_lt hbR_pos) _)]
          have h4a : (4 : ℝ) ^ (α - 1) * 4 = (4 : ℝ) ^ α := by
            conv_rhs => rw [show α = (α - 1) + 1 by ring]
            rw [Real.rpow_add (by norm_num), Real.rpow_one]
          have hb_pow : (b : ℝ) ^ 2 ≤ ((b : ℝ) ^ (K - 1)) ^ (α - 1) := by
            rw [← Real.rpow_natCast (b : ℝ) (K - 1), ← Real.rpow_natCast (b : ℝ) 2,
              ← Real.rpow_mul (le_of_lt hbR_pos)]
            exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hb1) hK_exp
          have hinv : 1 / ((b : ℝ) ^ (K - 1)) ^ (α - 1) ≤ 1 / (b : ℝ) ^ 2 :=
            one_div_le_one_div_of_le (pow_pos hbR_pos 2) hb_pow
          calc (4 : ℝ) ^ (α - 1) / ((b : ℝ) ^ (K - 1)) ^ (α - 1) * 4
              = ((4 : ℝ) ^ (α - 1) * 4) * (1 / ((b : ℝ) ^ (K - 1)) ^ (α - 1)) := by ring
            _ = (4 : ℝ) ^ α * (1 / ((b : ℝ) ^ (K - 1)) ^ (α - 1)) := by rw [h4a]
            _ ≤ (4 : ℝ) ^ α * (1 / (b : ℝ) ^ 2) :=
                mul_le_mul_of_nonneg_left hinv (Real.rpow_nonneg (by norm_num) _)
        calc ∑ i ∈ blk b, f i
            ≤ ∑ i ∈ blk b, (4 / (b : ℝ) ^ (K - 1)) ^ (α - 1) *
                (2 * (Real.log (Nat.nth (· ∣ N) (i.val + 1) : ℝ) - Real.log (Nat.nth (· ∣ N) i.val : ℝ))) :=
              Finset.sum_le_sum hterm
          _ = (4 / (b : ℝ) ^ (K - 1)) ^ (α - 1) *
                (2 * ∑ i ∈ blk b, (Real.log (Nat.nth (· ∣ N) (i.val + 1) : ℝ) - Real.log (Nat.nth (· ∣ N) i.val : ℝ))) := by
              rw [← Finset.mul_sum, ← Finset.mul_sum]
          _ ≤ (4 / (b : ℝ) ^ (K - 1)) ^ (α - 1) * (2 * 2) :=
              mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg (by positivity) _)
          _ = (4 / (b : ℝ) ^ (K - 1)) ^ (α - 1) * 4 := by ring
          _ ≤ (4 : ℝ) ^ α * (1 / (b : ℝ) ^ 2) := hpow_le
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
        positivity
    calc ∑ b ∈ Finset.Icc 1 M, ∑ i ∈ blk b, f i
        ≤ ∑ b ∈ Finset.Icc 1 M, (4 : ℝ) ^ α * (1 / (b : ℝ) ^ 2) := Finset.sum_le_sum hblk_bound
      _ = (4 : ℝ) ^ α * ∑ b ∈ Finset.Icc 1 M, (1 : ℝ) / (b : ℝ) ^ 2 := (Finset.mul_sum ..).symm
      _ ≤ (4 : ℝ) ^ α * 2 := mul_le_mul_of_nonneg_left (sum_inv_sq_le_two M)
          (Real.rpow_nonneg (by norm_num) _)
      _ = 2 * (4 : ℝ) ^ α := by ring

/-- Helper: lift an eventual bound `∀ n ≥ N0, g n ≤ C` to a global bound `∀ n, g n ≤ C'`. -/
private lemma exists_global_bound {g : ℕ → ℝ} {N0 : ℕ} {C : ℝ} (h : ∀ n, N0 ≤ n → g n ≤ C) :
    ∃ C' : ℝ, ∀ n : ℕ, g n ≤ C' := by
  refine ⟨max C ((Finset.range (N0 + 1)).sup' (by simp) g), fun n => ?_⟩
  by_cases hn : N0 ≤ n
  · exact le_trans (h n hn) (le_max_left _ _)
  · exact le_trans (Finset.le_sup' g (Finset.mem_range.mpr (by omega))) (le_max_right _ _)

end DivisorOrderingAndMainTheorems

/-- Is $h_\alpha(n!)$ bounded? Tenenbaum [Te87, Théorème 1] proved that it is, for every
$\alpha > 1$. -/
theorem erdos_1099.variants.factorial : ∀ α : ℝ, 1 < α →
    ∃ C : ℝ, ∀ n : ℕ, h α n.factorial ≤ C := by
  intro α hα
  obtain ⟨N0, C, hbound⟩ := h_bounded_of_smooth hα
  refine exists_global_bound (N0 := max N0 2) (C := C) fun n hn => ?_
  have hn0 : N0 ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  refine hbound n n.factorial hn0 (Nat.factorial_pos n) ?_ ?_ ?_ ?_
  · exact dvd_trans (Nat.primorial_dvd_lcmUpto n) (Nat.lcmUpto_dvd_factorial n)
  · intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ n.factorial := Nat.dvd_of_mem_primeFactors hp
    have hp_le : ∀ m, p ∣ m.factorial → p ≤ m := by
      intro m
      induction m with
      | zero =>
        intro h
        have := Nat.le_of_dvd Nat.one_pos h
        have := hp_prime.two_le
        omega
      | succ m ih =>
        intro h
        rw [Nat.factorial_succ] at h
        rcases hp_prime.dvd_mul.mp h with h1 | h2
        · exact Nat.le_of_dvd (Nat.succ_pos m) h1
        · exact Nat.le_succ_of_le (ih h2)
    exact hp_le n hp_dvd
  · intro k hk
    exact Nat.dvd_factorial (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2
  · have hle : n.factorial ≤ n ^ n := Nat.factorial_le_pow n
    calc Real.log (n.factorial : ℝ) ≤ Real.log ((n ^ n : ℕ) : ℝ) :=
          Real.log_le_log (by exact_mod_cast Nat.factorial_pos n) (by exact_mod_cast hle)
      _ = (n : ℝ) * Real.log (n : ℝ) := by push_cast; rw [Real.log_pow]

/-- Is $h_\alpha(\mathrm{lcm}(1,\ldots,n))$ bounded? Tenenbaum [Te87, Théorème 1] proved that it
is, for every $\alpha > 1$. -/
theorem erdos_1099.variants.lcm : ∀ α : ℝ, 1 < α →
    ∃ C : ℝ, ∀ n : ℕ, h α ((Finset.Icc 1 n).lcm id) ≤ C := by
  intro α hα
  obtain ⟨N0, C, hbound⟩ := h_bounded_of_smooth hα
  refine exists_global_bound (N0 := max N0 2) (C := C) fun n hn => ?_
  have hn0 : N0 ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  change h α (Nat.lcmUpto n) ≤ C
  refine hbound n (Nat.lcmUpto n) hn0 (Nat.lcmUpto_pos n) (Nat.primorial_dvd_lcmUpto n) ?_ ?_ ?_
  · intro p hp
    rw [Nat.primeFactors_lcmUpto, Nat.mem_primesLE] at hp
    exact hp.1
  · intro k hk
    exact Finset.dvd_lcm hk
  · have hdvd := Nat.lcmUpto_dvd_factorial n
    have hle : Nat.lcmUpto n ≤ n ^ n := le_trans (Nat.le_of_dvd (Nat.factorial_pos n) hdvd) (Nat.factorial_le_pow n)
    calc Real.log ((Nat.lcmUpto n : ℕ) : ℝ) ≤ Real.log ((n ^ n : ℕ) : ℝ) :=
          Real.log_le_log (by exact_mod_cast Nat.lcmUpto_pos n) (by exact_mod_cast hle)
      _ = (n : ℝ) * Real.log (n : ℝ) := by push_cast; rw [Real.log_pow]

/--
Erdős remarks that this problem occurred to him when considering $\sum_i \frac{d_{i+1}}{d_i}$.
It is easy to see that $\sum_{i} \frac{d_{i+1}}{d_i}> \tau(n)+\log n$, and Erdős asked whether
$$\liminf \left(\sum_{i} \frac{d_{i+1}}{d_i}-\tau(n)-\log n\right)<\infty,$$
which follows from the affirmative answer to the main question.
-/
theorem erdos_1099.variants.ratio_sum : ∃ C : ℝ, ∃ᶠ n : ℕ in atTop,
    ∑ i : Fin (n.divisors.card - 1), ((Nat.nth (· ∣ n) (i + 1) : ℝ) / Nat.nth (· ∣ n) i) -
      n.divisors.card - Real.log n ≤ C := by
  obtain ⟨C, hC⟩ := erdos_1099.variants.factorial 2 (by norm_num)
  refine ⟨C, Filter.frequently_atTop.mpr fun M => ?_⟩
  let m := max M 2
  refine ⟨m.factorial, le_trans (le_max_left M 2) (Nat.self_le_factorial m), ?_⟩
  let N := m.factorial
  have hN1 : 1 ≤ N := Nat.factorial_pos m
  have hcard_pos : 1 ≤ N.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
  have hsum_step : ∀ i : Fin (N.divisors.card - 1),
      (Nat.nth (· ∣ N) (i.val + 1) : ℝ) / (Nat.nth (· ∣ N) i.val : ℝ) - 1 -
        (Real.log (Nat.nth (· ∣ N) (i.val + 1) : ℝ) - Real.log (Nat.nth (· ∣ N) i.val : ℝ)) ≤
      ((Nat.nth (· ∣ N) (i.val + 1) : ℝ) / (Nat.nth (· ∣ N) i.val : ℝ) - 1) ^ (2 : ℝ) := by
    intro i
    have hlt := nth_dvd_strictMono hN1 (Nat.lt_succ_self i.val) (by omega)
    have hp0 : (0 : ℝ) < Nat.nth (· ∣ N) i.val := by exact_mod_cast nth_dvd_pos hN1 (by omega)
    have hp1 : (0 : ℝ) < Nat.nth (· ∣ N) (i.val + 1) := by exact_mod_cast nth_dvd_pos hN1 (by omega)
    have hge1 : (1 : ℝ) ≤ (Nat.nth (· ∣ N) (i.val + 1) : ℝ) / (Nat.nth (· ∣ N) i.val : ℝ) :=
      (one_le_div hp0).mpr (by exact_mod_cast le_of_lt hlt)
    have hsq := sub_one_sub_log_le_sq hge1
    rw [Real.log_div (ne_of_gt hp1) (ne_of_gt hp0)] at hsq
    simpa [Real.rpow_two] using hsq
  have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin (N.divisors.card - 1)))) =>
    hsum_step i
  have htel : ∑ i : Fin (N.divisors.card - 1),
      (Real.log (Nat.nth (· ∣ N) (i.val + 1) : ℝ) - Real.log (Nat.nth (· ∣ N) i.val : ℝ)) =
      Real.log (N : ℝ) := by
    have hgen : ∀ r : ℕ, ∑ i : Fin r,
        (Real.log (Nat.nth (· ∣ N) (i.val + 1) : ℝ) - Real.log (Nat.nth (· ∣ N) i.val : ℝ)) =
        Real.log (Nat.nth (· ∣ N) r : ℝ) - Real.log (Nat.nth (· ∣ N) 0 : ℝ) := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih]
        ring
    rw [hgen, nth_dvd_last hN1, nth_dvd_zero hN1]
    simp
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, htel] at hsum_le
  have hcard_cast : ((N.divisors.card - 1 : ℕ) : ℝ) = (N.divisors.card : ℝ) - 1 := by
    rw [Nat.cast_sub hcard_pos, Nat.cast_one]
  rw [hcard_cast] at hsum_le
  have hbound := hC m
  change ∑ i : Fin (N.divisors.card - 1),
      ((Nat.nth (· ∣ N) (i.val + 1) : ℝ) / (Nat.nth (· ∣ N) i.val : ℝ) - 1) ^ (2 : ℝ) ≤ C at hbound
  linarith

end Erdos1099
