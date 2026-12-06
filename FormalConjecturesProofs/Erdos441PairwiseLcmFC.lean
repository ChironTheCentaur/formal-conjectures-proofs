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

Statements in `Erdos441` are copied verbatim from
`google-deepmind/formal-conjectures` @ `3c015386985e` (Apache-2.0,
© The Formal Conjectures Authors): `FormalConjectures/ErdosProblems/441.lean`.
-/
module

public import Mathlib

/-!
# Erdős Problem 441: Pairwise LCM Bounded Subsets

Statements copied verbatim from `google-deepmind/formal-conjectures` @ `3c015386985e`
(`FormalConjectures/ErdosProblems/441.lean`):

* `Erdos441.erdos_441.variants.lower_bound` (Erdős construction),
* `Erdos441.erdos_441.variants.erdos_upper_bound` (Erdős [Er51b]),
* `Erdos441.erdos_441.variants.chen` (Chen [Ch98]),
* `Erdos441.erdos_441.variants.chen_dai_upper_bound` (Dai–Chen [DaCh06]).

*References:*
- [erdosproblems.com/441](https://www.erdosproblems.com/441)
- [Er51b] P. Erdős, *Problem*. Mat. Lapok (1951), 233.
- [Ch98] Chen, Yong-Gao, *Sequences with bounded l.c.m. of each pair of terms*. Acta Arith.
  (1998), 71-95.
- [DaCh06] Dai, Li-Xia and Chen, Yong-Gao, *Sequences with bounded l.c.m. of each pair of terms.
  II*. Acta Arith. (2006), 315-326.

## Proof outline

* `lower_bound`: `erdosConstruction N` is pairwise-LCM-bounded by `N` and contains `[1, k]`
  together with `{2 j : k / 2 < j ≤ k}` where `k = ⌊√(N / 2)⌋`, giving at least
  `(3 / 2) k ≥ √(9 / 8 * N) - 3 / 2` elements.
* `erdos_upper_bound`: For any admissible `A ⊆ [1, N]` and adjacent elements `a < b` in `A`,
  `gcd(a, b) ∣ (b - a)` and `a b ≤ gcd(a, b) N` imply `1 / a - 1 / b ≥ 1 / N`. Telescoping
  gives `|A ∩ (X, N]| ≤ N / X + 1` for every `X > 0`; taking `X = √N` yields `g N ≤ √(4 N) + 1`.
* `chen_dai_upper_bound` and `chen`:
  1. Cut `A` at `M = ⌊√(N log N)⌋` (tail error `≤ N / M + 1 = O(√(N / log N))`).
  2. Set `y = ⌊log N / 10⌋`, `Q = primorial y ≤ 4 ^ y ≤ N ^ (1 / 5)`, and `Z = ⌊N ^ (1 / 10)⌋`.
     Using an elementary exponential Markov bound on `w(a) = ∑_{p ∣ a, p > y} 1 / p` and Rankin's
     trick on the `y`-smooth part `s(a) > Z`, discard all elements with `w(a) > δ` (for
     `δ = 200 log(log N) / log N`) or `s(a) > Z`.
  3. Partition the remaining set `A₃` by `s = s(a) ≤ Z`. Writing `a = s r` with `gcd(r, Q) = 1`,
     for each `s` delete the largest `E_s = ⌊δ (φ(Q)/Q) (M/s) + (log₂ N) φ(Q)⌋` rough quotients
     and set `x(s) = s r*_s / √N`. By pigeonhole, for every pair `s₁, s₂` with positive `x`,
     there is `r₂ ≥ r*_{s₂}` coprime to `r*_{s₁}`, forcing `x(s₁) x(s₂) ≤ gcd(s₁, s₂)`.
  4. Prove a finitary multi-prime bilinear product theorem by induction on primes `p ∈ L`: if
     `f(s) g(t) ≤ gcd(s, t)` on `L`-smooth numbers, then the weighted expectations satisfy
     `E[f] E[g] ≤ (3 / (2 √2)) ^ 2 = 9 / 8`. Summing the exact primorial counting bound over
     `s ≤ Z` yields `g N ≤ √(9 / 8 * N) + O(√(N / log N) log(log N))`, which together with
     `lower_bound` gives `chen_dai_upper_bound` and immediately `chen`.
-/

@[expose] public section

open Filter Asymptotics

namespace Erdos441

/--
`g N` is the size of the largest `A ⊆ {1, …, N}` such that `lcm(a, b) ≤ N` for all `a, b ∈ A`.
-/
noncomputable def g (N : ℕ) : ℕ :=
  sSup {k | ∃ A : Finset ℕ,
    A ⊆ Finset.Icc 1 N ∧ (∀ a ∈ A, ∀ b ∈ A, Nat.lcm a b ≤ N) ∧ A.card = k}

/--
Erdős' construction: all integers in $[1,(N/2)^{1/2}]$ together with all even integers in
$[(N/2)^{1/2},(2N)^{1/2}]$.
-/
def erdosConstruction (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter fun a ↦ 2 * a ^ 2 ≤ N ∨ (2 ∣ a ∧ a ^ 2 ≤ 2 * N)

/-! ### Basic properties of `g` and Erdős's lower bound -/

private lemma admissible_set_bddAbove (N : ℕ) :
    BddAbove {k | ∃ A : Finset ℕ,
      A ⊆ Finset.Icc 1 N ∧ (∀ a ∈ A, ∀ b ∈ A, Nat.lcm a b ≤ N) ∧ A.card = k} := by
  refine ⟨N, ?_⟩
  rintro k ⟨A, hsub, -, rfl⟩
  calc A.card ≤ (Finset.Icc 1 N).card := Finset.card_le_card hsub
    _ = N := by simp

private lemma card_le_g {N : ℕ} {A : Finset ℕ}
    (hsub : A ⊆ Finset.Icc 1 N) (hlcm : ∀ a ∈ A, ∀ b ∈ A, Nat.lcm a b ≤ N) :
    A.card ≤ g N :=
  le_csSup (admissible_set_bddAbove N) ⟨A, hsub, hlcm, rfl⟩

private lemma g_le_of_forall {N M : ℕ}
    (h : ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
      (∀ a ∈ A, ∀ b ∈ A, Nat.lcm a b ≤ N) → A.card ≤ M) :
    g N ≤ M := by
  refine csSup_le ⟨0, ∅, Finset.empty_subset _, by simp, rfl⟩ ?_
  rintro k ⟨A, hsub, hlcm, rfl⟩
  exact h A hsub hlcm

private lemma g_le_real_of_forall {N : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
      (∀ a ∈ A, ∀ b ∈ A, Nat.lcm a b ≤ N) → (A.card : ℝ) ≤ B) :
    (g N : ℝ) ≤ B := by
  have hg : g N ≤ Nat.floor B := by
    refine g_le_of_forall fun A hsub hlcm ↦ ?_
    exact Nat.le_floor (h A hsub hlcm)
  exact le_trans (Nat.cast_le.mpr hg) (Nat.floor_le hB)

private lemma nat_le_of_sq_le_sq {x y : ℕ} (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  by_contra hlt
  push Not at hlt
  nlinarith

private lemma erdosConstruction_lcm_le {N a b : ℕ}
    (ha : a ∈ erdosConstruction N) (hb : b ∈ erdosConstruction N) :
    Nat.lcm a b ≤ N := by
  rw [erdosConstruction, Finset.mem_filter] at ha hb
  have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha.1).1
  have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb.1).1
  have hgcd_pos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b (by omega)
  have hmul : Nat.gcd a b * Nat.lcm a b = a * b := Nat.gcd_mul_lcm a b
  have hlcm_le_mul : Nat.lcm a b ≤ a * b := by
    calc Nat.lcm a b = 1 * Nat.lcm a b := (one_mul _).symm
      _ ≤ Nat.gcd a b * Nat.lcm a b := Nat.mul_le_mul_right _ hgcd_pos
      _ = a * b := hmul
  rcases ha.2 with ha2 | ⟨⟨a', ha'⟩, ha2⟩ <;> rcases hb.2 with hb2 | ⟨⟨b', hb'⟩, hb2⟩
  · have hsq : (a * b) ^ 2 ≤ N ^ 2 := by nlinarith
    exact le_trans hlcm_le_mul (nat_le_of_sq_le_sq hsq)
  · have hsq : 2 * (a * b) ^ 2 ≤ 2 * N ^ 2 := by nlinarith
    exact le_trans hlcm_le_mul (nat_le_of_sq_le_sq (by omega))
  · have hsq : 2 * (a * b) ^ 2 ≤ 2 * N ^ 2 := by nlinarith
    exact le_trans hlcm_le_mul (nat_le_of_sq_le_sq (by omega))
  · have h2dvd : 2 ∣ Nat.gcd a b := Nat.dvd_gcd ⟨a', ha'⟩ ⟨b', hb'⟩
    have h2le : 2 ≤ Nat.gcd a b := Nat.le_of_dvd hgcd_pos h2dvd
    have h2lcm : 2 * Nat.lcm a b ≤ a * b := by
      calc 2 * Nat.lcm a b ≤ Nat.gcd a b * Nat.lcm a b := Nat.mul_le_mul_right _ h2le
        _ = a * b := hmul
    have hsq : (a * b) ^ 2 ≤ (2 * N) ^ 2 := by nlinarith
    have hab : a * b ≤ 2 * N := nat_le_of_sq_le_sq hsq
    omega

private lemma erdosConstruction_card_ge (N : ℕ) :
    √(9 / 8 * (N : ℝ)) - 3 / 2 ≤ ((erdosConstruction N).card : ℝ) := by
  set k := Nat.sqrt (N / 2)
  have hk_sq : k ^ 2 ≤ N / 2 := by
    simpa [sq] using Nat.sqrt_le (N / 2)
  have hk_succ : N / 2 < (k + 1) ^ 2 := by
    simpa [sq] using Nat.lt_succ_sqrt (N / 2)
  let S1 : Finset ℕ := Finset.Icc 1 k
  let S2 : Finset ℕ := (Finset.Icc (k / 2 + 1) k).image (2 * ·)
  have hS1 : S1 ⊆ erdosConstruction N := by
    intro a ha
    rw [erdosConstruction, Finset.mem_filter, Finset.mem_Icc]
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have hak : a ≤ k := (Finset.mem_Icc.mp ha).2
    have ha_sq : 2 * a ^ 2 ≤ N := by
      have : a ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hak 2
      omega
    refine ⟨⟨ha1, ?_⟩, Or.inl ha_sq⟩
    nlinarith
  have hS2 : S2 ⊆ erdosConstruction N := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨j, hj, rfl⟩
    rw [erdosConstruction, Finset.mem_filter, Finset.mem_Icc]
    have hj1 : 1 ≤ j := by
      have := (Finset.mem_Icc.mp hj).1
      omega
    have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
    have hjsq : j ^ 2 ≤ N / 2 := le_trans (Nat.pow_le_pow_left hjk 2) hk_sq
    have h2jsq : 2 * j ^ 2 ≤ N := by omega
    refine ⟨⟨by omega, by nlinarith⟩, Or.inr ⟨⟨j, rfl⟩, ?_⟩⟩
    have : (2 * j) ^ 2 = 4 * j ^ 2 := by ring
    omega
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    rcases Finset.mem_image.mp ha2 with ⟨j, hj, rfl⟩
    have h1 := (Finset.mem_Icc.mp ha1).2
    have h2 := (Finset.mem_Icc.mp hj).1
    omega
  have hcard_nat : 2 * k - k / 2 ≤ (erdosConstruction N).card := by
    have hsub : S1 ∪ S2 ⊆ erdosConstruction N := Finset.union_subset hS1 hS2
    have hcard_u : (S1 ∪ S2).card = S1.card + S2.card := Finset.card_union_of_disjoint hdisj
    have hS1_card : S1.card = k := by simp [S1]
    have hS2_card : S2.card = k - k / 2 := by
      rw [Finset.card_image_of_injective _ (fun x y hxy ↦ by omega)]
      simp only [Nat.card_Icc]
      omega
    have hle := Finset.card_le_card hsub
    omega
  have hcard_real : (3 / 2 : ℝ) * (k : ℝ) ≤ ((erdosConstruction N).card : ℝ) := by
    have h1 : 3 * k ≤ 2 * (erdosConstruction N).card := by omega
    have h1r : (3 : ℝ) * (k : ℝ) ≤ 2 * ((erdosConstruction N).card : ℝ) := by exact_mod_cast h1
    linarith
  have hk_real : √((N : ℝ) / 2) - 1 ≤ (k : ℝ) := by
    have h2 : (N : ℝ) < 2 * ((k : ℝ) + 1) ^ 2 := by
      have hnat : N < 2 * (k + 1) ^ 2 := by omega
      exact_mod_cast hnat
    have hsq : √((N : ℝ) / 2) ≤ (k : ℝ) + 1 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      nlinarith
    linarith
  have hsqrt_eq : (3 / 2 : ℝ) * √((N : ℝ) / 2) = √(9 / 8 * (N : ℝ)) := by
    have h32 : (3 / 2 : ℝ) = √(9 / 4 : ℝ) := by
      rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h32, ← Real.sqrt_mul (by norm_num)]
    congr 1
    ring
  linarith

/-- Erdős' construction proves that $g(N) \geq \left(\tfrac{9}{8}N\right)^{1/2}+O(1)$. -/
theorem erdos_441.variants.lower_bound :
    ∃ C : ℝ, ∀ N : ℕ, √(9 / 8 * N) - C ≤ g N := by
  refine ⟨3 / 2, fun N ↦ ?_⟩
  have h1 : ((erdosConstruction N).card : ℝ) ≤ (g N : ℝ) :=
    Nat.cast_le.mpr (card_le_g (Finset.filter_subset _ _) fun _ ha _ hb ↦
      erdosConstruction_lcm_le ha hb)
  exact le_trans (erdosConstruction_card_ge N) h1

/-! ### Erdős's telescoping inequality and upper bound -/

private lemma card_admissible_gt_le {N : ℕ} {A : Finset ℕ}
    (hsub : A ⊆ Finset.Icc 1 N) (hlcm : ∀ a ∈ A, ∀ b ∈ A, Nat.lcm a b ≤ N)
    {X : ℝ} (hX : 0 < X) :
    ((A.filter fun a : ℕ ↦ X < (a : ℝ)).card : ℝ) ≤ (N : ℝ) / X + 1 := by
  set S : Finset ℕ := A.filter fun a : ℕ ↦ X < (a : ℝ)
  set L : List ℕ := S.sort (· ≤ ·)
  have hlen : L.length = S.card := Finset.length_sort _
  have hmem : ∀ a ∈ L, a ∈ S := fun a ha ↦ (Finset.mem_sort (· ≤ ·)).mp ha
  have hpair_le : L.Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
  have hnd : L.Nodup := S.sort_nodup (· ≤ ·)
  by_cases hm : L.length = 0
  · rw [← hlen, hm]
    simp only [Nat.cast_zero]
    positivity
  · have hm1 : 1 ≤ L.length := Nat.pos_of_ne_zero hm
    have hstep : ∀ i : ℕ, (hi : i < L.length - 1) →
        (1 : ℝ) / (N : ℝ) ≤
          1 / (L[i]'(by omega) : ℝ) - 1 / (L[i + 1]'(by omega) : ℝ) := by
      intro i hi
      set a : ℕ := L[i]'(by omega)
      set b : ℕ := L[i + 1]'(by omega)
      have haS : a ∈ S := hmem a (List.getElem_mem _)
      have hbS : b ∈ S := hmem b (List.getElem_mem _)
      have haA : a ∈ A := (Finset.mem_filter.mp haS).1
      have hbA : b ∈ A := (Finset.mem_filter.mp hbS).1
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (hsub haA)).1
      have hb1 : 1 ≤ b := (Finset.mem_Icc.mp (hsub hbA)).1
      have haN : a ≤ N := (Finset.mem_Icc.mp (hsub haA)).2
      have hNpos : (0 : ℝ) < (N : ℝ) := by
        exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_trans ha1 haN))
      have hab_le : a ≤ b :=
        List.pairwise_iff_getElem.mp hpair_le i (i + 1) (by omega) (by omega) (by omega)
      have hab_ne : a ≠ b :=
        List.pairwise_iff_getElem.mp hnd i (i + 1) (by omega) (by omega) (by omega)
      have hab : a < b := lt_of_le_of_ne hab_le hab_ne
      have hlcm_ab : Nat.lcm a b ≤ N := hlcm a haA b hbA
      have hd_pos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b (by omega)
      have hd_dvd : Nat.gcd a b ∣ b - a :=
        Nat.dvd_sub (Nat.gcd_dvd_right a b) (Nat.gcd_dvd_left a b)
      have hd_le_sub : Nat.gcd a b ≤ b - a := Nat.le_of_dvd (by omega) hd_dvd
      have hmul : a * b ≤ Nat.gcd a b * N := by
        calc a * b = Nat.gcd a b * Nat.lcm a b := (Nat.gcd_mul_lcm a b).symm
          _ ≤ Nat.gcd a b * N := Nat.mul_le_mul_left _ hlcm_ab
      have hmul_r : (a : ℝ) * (b : ℝ) ≤ ((b : ℝ) - (a : ℝ)) * (N : ℝ) := by
        have hnat : a * b ≤ (b - a) * N := le_trans hmul (Nat.mul_le_mul_right N hd_le_sub)
        have hsub_cast : ((b - a : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) := Nat.cast_sub (le_of_lt hab)
        rw [← hsub_cast]
        exact_mod_cast hnat
      have hapos : (0 : ℝ) < (a : ℝ) := by positivity
      have hbpos : (0 : ℝ) < (b : ℝ) := by positivity
      rw [div_sub_div _ _ hapos.ne' hbpos.ne', one_mul, mul_one,
        div_le_div_iff₀ hNpos (mul_pos hapos hbpos)]
      linarith
    let f : ℕ → ℝ := fun i ↦ if h : i < L.length then 1 / (L[i]'h : ℝ) else 0
    have hsum_ge : ((L.length - 1 : ℕ) : ℝ) / (N : ℝ) ≤
        ∑ i ∈ Finset.range (L.length - 1), (f i - f (i + 1)) := by
      have h1 : ∑ _i ∈ Finset.range (L.length - 1), (1 : ℝ) / (N : ℝ) ≤
          ∑ i ∈ Finset.range (L.length - 1), (f i - f (i + 1)) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi' : i < L.length - 1 := Finset.mem_range.mp hi
        simp only [f, show i < L.length by omega, show i + 1 < L.length by omega, ↓reduceDIte]
        exact hstep i hi'
      simpa [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv] using h1
    have htele : ∑ i ∈ Finset.range (L.length - 1), (f i - f (i + 1)) = f 0 - f (L.length - 1) := by
      have h := Finset.sum_range_sub' f (L.length - 1)
      simpa using h
    have h0_mem : L[0]'(by omega) ∈ S := hmem _ (List.getElem_mem _)
    have h0_gt : X < (L[0]'(by omega) : ℝ) := (Finset.mem_filter.mp h0_mem).2
    have hlast_nonneg : 0 ≤ f (L.length - 1) := by
      simp only [f, show L.length - 1 < L.length by omega, ↓reduceDIte]
      exact div_nonneg zero_le_one (Nat.cast_nonneg _)
    have hf0_lt : f 0 < 1 / X := by
      simp only [f, show 0 < L.length by omega, ↓reduceDIte]
      exact one_div_lt_one_div_of_lt hX h0_gt
    have hNpos : (0 : ℝ) < (N : ℝ) := by
      have h0A := (Finset.mem_filter.mp h0_mem).1
      have h1 := (Finset.mem_Icc.mp (hsub h0A)).1
      have h2 := (Finset.mem_Icc.mp (hsub h0A)).2
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_trans h1 h2))
    have hfinal : ((L.length - 1 : ℕ) : ℝ) / (N : ℝ) ≤ 1 / X := by
      linarith [hsum_ge, htele, hlast_nonneg, hf0_lt]
    have hfinal2 : ((L.length - 1 : ℕ) : ℝ) ≤ (N : ℝ) / X := by
      rw [div_le_div_iff₀ hNpos hX] at hfinal
      rw [le_div_iff₀ hX]
      linarith
    rw [← hlen]
    have hcast : ((L.length - 1 : ℕ) : ℝ) = (L.length : ℝ) - 1 := by
      simpa using Nat.cast_sub (R := ℝ) hm1
    linarith

/-- Erdős [Er51b] proved $g(N) \leq (4N)^{1/2}+O(1)$. -/
theorem erdos_441.variants.erdos_upper_bound :
    ∃ C : ℝ, ∀ N : ℕ, (g N : ℝ) ≤ √(4 * N) + C := by
  refine ⟨1, fun N ↦ ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · have hg0 : g 0 = 0 := by
      apply Nat.eq_zero_of_le_zero
      exact g_le_of_forall fun A hsub _ ↦ by
        have : A = ∅ := Finset.subset_empty.mp (by simpa using hsub)
        simp [this]
    simp [hg0]
  · refine g_le_real_of_forall (by positivity) fun A hsub hlcm ↦ ?_
    have hX : (0 : ℝ) < √(N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hNpos)
    let Alo : Finset ℕ := A.filter fun a : ℕ ↦ (a : ℝ) ≤ √(N : ℝ)
    let Ahi : Finset ℕ := A.filter fun a : ℕ ↦ √(N : ℝ) < (a : ℝ)
    have hsplit : A.card = Alo.card + Ahi.card := by
      have hunion : Alo ∪ Ahi = A := by
        ext a
        simp only [Alo, Ahi, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro ha
          rcases le_or_gt (a : ℝ) √(N : ℝ) with h | h
          · exact Or.inl ⟨ha, h⟩
          · exact Or.inr ⟨ha, h⟩
      have hdisj : Disjoint Alo Ahi := by
        rw [Finset.disjoint_left]
        intro a h1 h2
        have hle := (Finset.mem_filter.mp h1).2
        have hgt := (Finset.mem_filter.mp h2).2
        linarith
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    have hlow : (Alo.card : ℝ) ≤ √(N : ℝ) := by
      have hsub_low : Alo ⊆ Finset.Icc 1 (Nat.floor √(N : ℝ)) := by
        intro a ha
        rw [Finset.mem_filter] at ha
        rw [Finset.mem_Icc]
        exact ⟨(Finset.mem_Icc.mp (hsub ha.1)).1, Nat.le_floor ha.2⟩
      have hle : Alo.card ≤ Nat.floor √(N : ℝ) := by
        simpa using Finset.card_le_card hsub_low
      exact le_trans (Nat.cast_le.mpr hle) (Nat.floor_le (Real.sqrt_nonneg _))
    have hhigh : (Ahi.card : ℝ) ≤ √(N : ℝ) + 1 := by
      have h := card_admissible_gt_le hsub hlcm hX
      have hdiv : (N : ℝ) / √(N : ℝ) = √(N : ℝ) := by
        rw [div_eq_iff hX.ne', Real.mul_self_sqrt (Nat.cast_nonneg N)]
      simpa [Ahi, hdiv] using h
    have h4 : √(4 * (N : ℝ)) = 2 * √(N : ℝ) := by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hsplit, Nat.cast_add, h4]
    linarith

/-! ### Multi-prime bilinear product theorem -/

private noncomputable def primeFactorConst (p : ℕ) : ℝ :=
  if p = 2 then 3 / (2 * √2) else 1

private noncomputable def primeConst (L : List ℕ) : ℝ :=
  if 2 ∈ L then 3 / (2 * √2) else 1

private lemma primeFactorConst_pos (p : ℕ) : 0 < primeFactorConst p := by
  unfold primeFactorConst
  split_ifs <;> positivity

private lemma one_le_primeFactorConst (p : ℕ) : 1 ≤ primeFactorConst p := by
  unfold primeFactorConst
  split_ifs
  · rw [le_div_iff₀ (by positivity), one_mul]
    have hsq : (2 * √2) ^ 2 ≤ 3 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [Real.sqrt_nonneg 2]
  · exact le_rfl

private lemma primeConst_pos (L : List ℕ) : 0 < primeConst L := by
  unfold primeConst
  split_ifs <;> positivity

private lemma primeConst_nil : primeConst [] = 1 := by
  simp [primeConst]

private lemma primeConst_cons {p : ℕ} {L : List ℕ} (hp : p ∉ L) :
    primeConst (p :: L) = primeFactorConst p * primeConst L := by
  unfold primeConst primeFactorConst
  by_cases hp2 : p = 2
  · subst hp2
    simp [hp]
  · simp [hp2, eq_comm]

private lemma nat_endpoint_two (m : ℕ) : 2 * (m + 2) ^ 2 ≤ 9 * 2 ^ m := by
  induction m with
  | zero => norm_num
  | succ k ih =>
    cases k with
    | zero => norm_num
    | succ j =>
      have hstep : (j + 4) ^ 2 ≤ 2 * (j + 3) ^ 2 := by
        have h : 2 * (j + 3) ^ 2 = (j + 4) ^ 2 + (j ^ 2 + 4 * j + 2) := by ring
        omega
      calc 2 * (j + 1 + 1 + 2) ^ 2 = 2 * (j + 4) ^ 2 := by ring
        _ ≤ 2 * (2 * (j + 3) ^ 2) := Nat.mul_le_mul_left 2 hstep
        _ = 2 * (2 * (j + 1 + 2) ^ 2) := by ring
        _ ≤ 2 * (9 * 2 ^ (j + 1)) := Nat.mul_le_mul_left 2 ih
        _ = 9 * 2 ^ (j + 1 + 1) := by ring

private lemma endpoint_bound_two (m : ℕ) :
    ((m : ℝ) + 2) / (2 * √((2 : ℝ) ^ m)) ≤ 3 / (2 * √2) := by
  have h1 : (0 : ℝ) < 2 * √((2 : ℝ) ^ m) := by positivity
  have h2 : (0 : ℝ) < 2 * √2 := by positivity
  rw [div_le_div_iff₀ h1 h2]
  have hsq : (((m : ℝ) + 2) * (2 * √2)) ^ 2 ≤ (3 * (2 * √((2 : ℝ) ^ m))) ^ 2 := by
    have hnat : (2 * (m + 2) ^ 2 : ℝ) ≤ (9 * 2 ^ m : ℝ) := by exact_mod_cast nat_endpoint_two m
    have hl : (((m : ℝ) + 2) * (2 * √2)) ^ 2 = 4 * (2 * ((m : ℝ) + 2) ^ 2) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      ring
    have hr : (3 * (2 * √((2 : ℝ) ^ m))) ^ 2 = 4 * (9 * (2 : ℝ) ^ m) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      ring
    linarith
  nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg ((2 : ℝ) ^ m)]

private lemma nat_endpoint_ge_three {p : ℕ} (hp : 3 ≤ p) (m : ℕ) :
    (m * (p - 1) + p) ^ 2 ≤ p ^ (m + 2) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hp
  induction m with
  | zero => simp [sq]
  | succ k ih =>
    cases k with
    | zero =>
      have h1 : 1 * (q + 3 - 1) + (q + 3) = 2 * q + 5 := by omega
      rw [h1]
      have h : (q + 3) ^ (0 + 1 + 2) = (2 * q + 5) ^ 2 + (q ^ 3 + 5 * q ^ 2 + 7 * q + 2) := by ring
      omega
    | succ j =>
      set A := (j + 1) * (q + 3 - 1) + (q + 3)
      set B := q + 3 - 1
      have hB : B = q + 2 := by omega
      have hA_eq : A = (j + 1) * (q + 2) + (q + 3) := by
        dsimp only [A]
        rw [show q + 3 - 1 = q + 2 by omega]
      have h2B : 2 * B ≤ A := by
        rw [hB, hA_eq]
        nlinarith
      have hstep : (A + B) ^ 2 ≤ 3 * A ^ 2 := by nlinarith
      have h3p : 3 * A ^ 2 ≤ (q + 3) * A ^ 2 := Nat.mul_le_mul_right _ (by omega)
      have hAB : (j + 1 + 1) * (q + 3 - 1) + (q + 3) = A + B := by
        simp only [A, B]
        ring
      rw [hAB]
      calc (A + B) ^ 2 ≤ (q + 3) * A ^ 2 := le_trans hstep h3p
        _ ≤ (q + 3) * (q + 3) ^ (j + 1 + 2) := Nat.mul_le_mul_left (q + 3) ih
        _ = (q + 3) ^ (j + 1 + 1 + 2) := by rw [← pow_succ']

private lemma endpoint_bound_ge_three {p : ℕ} (hp : 3 ≤ p) (m : ℕ) :
    ((m : ℝ) * ((p : ℝ) - 1) + (p : ℝ)) / ((p : ℝ) * √((p : ℝ) ^ m)) ≤ 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hden : (0 : ℝ) < (p : ℝ) * √((p : ℝ) ^ m) := by positivity
  rw [div_le_one hden]
  have hnat : ((m * (p - 1) + p : ℕ) : ℝ) ^ 2 ≤ ((p ^ (m + 2) : ℕ) : ℝ) := by
    exact_mod_cast nat_endpoint_ge_three hp m
  have hcast : ((m * (p - 1) + p : ℕ) : ℝ) = (m : ℝ) * ((p : ℝ) - 1) + (p : ℝ) := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  have hsq : ((m : ℝ) * ((p : ℝ) - 1) + (p : ℝ)) ^ 2 ≤ ((p : ℝ) * √((p : ℝ) ^ m)) ^ 2 := by
    rw [← hcast, mul_pow, Real.sq_sqrt (by positivity)]
    have hpow : ((p ^ (m + 2) : ℕ) : ℝ) = (p : ℝ) ^ 2 * (p : ℝ) ^ m := by
      push_cast
      ring
    linarith
  have hnn1 : 0 ≤ (m : ℝ) * ((p : ℝ) - 1) + (p : ℝ) := by
    have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
    nlinarith
  nlinarith [Real.sqrt_nonneg ((p : ℝ) ^ m)]

private lemma inv_add_mul_le_max {A B u v M : ℝ}
    (hB : 0 ≤ B) (hu : 0 < u) (huM : u ≤ M) (hMv : M ≤ v) :
    A / M + B * M ≤ max (A / u + B * u) (A / v + B * v) := by
  set D := max (A / u + B * u) (A / v + B * v)
  have hDu : A / u + B * u ≤ D := le_max_left _ _
  have hDv : A / v + B * v ≤ D := le_max_right _ _
  have hM : 0 < M := lt_of_lt_of_le hu huM
  have hv : 0 < v := lt_of_lt_of_le hM hMv
  rcases eq_or_lt_of_le (le_trans huM hMv) with huv | huv
  · have : M = u := le_antisymm (huv ▸ hMv) huM
    simpa [this] using hDu
  · have h1 : A + B * u ^ 2 ≤ D * u := by
      have := mul_le_mul_of_nonneg_right hDu hu.le
      rw [add_mul, div_mul_cancel₀ _ hu.ne'] at this
      linarith
    have h2 : A + B * v ^ 2 ≤ D * v := by
      have := mul_le_mul_of_nonneg_right hDv hv.le
      rw [add_mul, div_mul_cancel₀ _ hv.ne'] at this
      linarith
    have hcomb : (v - M) * (A + B * u ^ 2) + (M - u) * (A + B * v ^ 2) ≤
        (v - M) * (D * u) + (M - u) * (D * v) := by
      nlinarith
    have hlhs : (v - u) * (A + B * M ^ 2) ≤
        (v - M) * (A + B * u ^ 2) + (M - u) * (A + B * v ^ 2) := by
      have hid : (v - M) * (A + B * u ^ 2) + (M - u) * (A + B * v ^ 2) -
          (v - u) * (A + B * M ^ 2) = B * (v - u) * (M - u) * (v - M) := by ring
      have hnn : 0 ≤ B * (v - u) * (M - u) * (v - M) := by
        have hvu : 0 ≤ v - u := by linarith
        have hMu : 0 ≤ M - u := by linarith
        have hvM : 0 ≤ v - M := by linarith
        positivity
      linarith
    have hrhs : (v - M) * (D * u) + (M - u) * (D * v) = (v - u) * (D * M) := by ring
    have hfin : A + B * M ^ 2 ≤ D * M := by nlinarith
    rw [← mul_le_mul_iff_left₀ hM, add_mul, div_mul_cancel₀ _ hM.ne']
    nlinarith

private lemma geom_sum_tail_bound {r : ℝ} (hr0 : 0 ≤ r) (m K : ℕ) :
    (1 - r) * ∑ k ∈ (Finset.range K).filter (m < ·), r ^ k ≤ r ^ (m + 1) := by
  by_cases hKm : K ≤ m + 1
  · have hemp : (Finset.range K).filter (m < ·) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro k hk
      rw [Finset.mem_range] at hk
      omega
    rw [hemp, Finset.sum_empty, mul_zero]
    positivity
  · have hfilter : (Finset.range K).filter (m < ·) =
        (Finset.range (K - (m + 1))).image (fun j ↦ (m + 1) + j) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hkK, hmk⟩
        exact ⟨k - (m + 1), by omega, by omega⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨by omega, by omega⟩
    rw [hfilter, Finset.sum_image (fun x _ y _ hxy ↦ by omega)]
    have hpow : ∑ j ∈ Finset.range (K - (m + 1)), r ^ (m + 1 + j) =
        r ^ (m + 1) * ∑ j ∈ Finset.range (K - (m + 1)), r ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ pow_add r (m + 1) j
    rw [hpow, ← mul_assoc, mul_comm (1 - r), mul_assoc]
    have hgeom : (1 - r) * ∑ j ∈ Finset.range (K - (m + 1)), r ^ j = 1 - r ^ (K - (m + 1)) := by
      have h := geom_sum_mul_neg r (K - (m + 1))
      linarith
    rw [hgeom]
    have hle1 : 1 - r ^ (K - (m + 1)) ≤ 1 := by
      have : 0 ≤ r ^ (K - (m + 1)) := pow_nonneg hr0 _
      linarith
    calc r ^ (m + 1) * (1 - r ^ (K - (m + 1))) ≤ r ^ (m + 1) * 1 :=
          mul_le_mul_of_nonneg_left hle1 (pow_nonneg hr0 _)
      _ = r ^ (m + 1) := mul_one _

private lemma one_prime_min_sum_le {p : ℕ} (hp : 2 ≤ p) (K : ℕ) {M : ℝ} (hM : 0 < M) :
    (1 - 1 / (p : ℝ)) * ∑ k ∈ Finset.range K, (1 / (p : ℝ) ^ k) * min ((p : ℝ) ^ k / M) M ≤
      primeFactorConst p := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have h1p : (1 : ℝ) / (p : ℝ) < 1 := by
    rw [div_lt_one hp_pos]
    exact_mod_cast (by omega : 1 < p)
  have h1p0 : 0 ≤ 1 - (1 : ℝ) / (p : ℝ) := by linarith
  by_cases hM1 : M ≤ 1
  · have hsum : ∑ k ∈ Finset.range K, (1 / (p : ℝ) ^ k) * min ((p : ℝ) ^ k / M) M ≤
        ∑ k ∈ Finset.range K, (1 / (p : ℝ)) ^ k := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [one_div_pow]
      calc (1 / (p : ℝ) ^ k) * min ((p : ℝ) ^ k / M) M
          ≤ (1 / (p : ℝ) ^ k) * M := mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        _ ≤ (1 / (p : ℝ) ^ k) * 1 := mul_le_mul_of_nonneg_left hM1 (by positivity)
        _ = 1 / (p : ℝ) ^ k := mul_one _
    have hgeom : (1 - 1 / (p : ℝ)) * ∑ k ∈ Finset.range K, (1 / (p : ℝ)) ^ k ≤ 1 := by
      have h := geom_sum_mul_neg (1 / (p : ℝ)) K
      have hnn : 0 ≤ (1 / (p : ℝ)) ^ K := by positivity
      linarith
    calc (1 - 1 / (p : ℝ)) * ∑ k ∈ Finset.range K, (1 / (p : ℝ) ^ k) * min ((p : ℝ) ^ k / M) M
        ≤ (1 - 1 / (p : ℝ)) * ∑ k ∈ Finset.range K, (1 / (p : ℝ)) ^ k :=
          mul_le_mul_of_nonneg_left hsum h1p0
      _ ≤ 1 := hgeom
      _ ≤ primeFactorConst p := one_le_primeFactorConst p
  · push Not at hM1
    have hM2_ge1 : 1 ≤ Nat.floor (M ^ 2) := Nat.le_floor (by rw [Nat.cast_one]; nlinarith)
    set m := Nat.log p (Nat.floor (M ^ 2))
    have hpm_le : (p : ℝ) ^ m ≤ M ^ 2 := by
      have h1 : p ^ m ≤ Nat.floor (M ^ 2) := Nat.pow_log_le_self p (by omega)
      exact le_trans (by exact_mod_cast h1) (Nat.floor_le (by positivity))
    have hM2_le : M ^ 2 ≤ (p : ℝ) ^ (m + 1) := by
      have h1 : Nat.floor (M ^ 2) < p ^ (m + 1) := Nat.lt_pow_succ_log_self (by omega : 1 < p) _
      have h2 : M ^ 2 < (Nat.floor (M ^ 2) : ℝ) + 1 := Nat.lt_floor_add_one (M ^ 2)
      have h3 : (Nat.floor (M ^ 2) : ℝ) + 1 ≤ ((p ^ (m + 1) : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at h3
      linarith
    set u := √((p : ℝ) ^ m)
    set v := √((p : ℝ) ^ (m + 1))
    have hu_pos : 0 < u := by positivity
    have huM : u ≤ M := by
      rw [Real.sqrt_le_iff]
      exact ⟨hM.le, hpm_le⟩
    have hMv : M ≤ v := by
      rw [Real.le_sqrt hM.le (by positivity)]
      exact hM2_le
    let S1 := (Finset.range K).filter (· ≤ m)
    let S2 := (Finset.range K).filter (m < ·)
    have hsplit : ∑ k ∈ Finset.range K, (1 / (p : ℝ) ^ k) * min ((p : ℝ) ^ k / M) M =
        (∑ k ∈ S1, (1 / (p : ℝ) ^ k) * min ((p : ℝ) ^ k / M) M) +
        (∑ k ∈ S2, (1 / (p : ℝ) ^ k) * min ((p : ℝ) ^ k / M) M) := by
      have hunion : S1 ∪ S2 = Finset.range K := by
        ext k
        simp only [S1, S2, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro hk
          rcases le_or_gt k m with h | h
          · exact Or.inl ⟨hk, h⟩
          · exact Or.inr ⟨hk, h⟩
      have hdisj : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]
        intro k h1 h2
        have a := (Finset.mem_filter.mp h1).2
        have b := (Finset.mem_filter.mp h2).2
        omega
      rw [← hunion, Finset.sum_union hdisj]
    have hS1_bound : ∑ k ∈ S1, (1 / (p : ℝ) ^ k) * min ((p : ℝ) ^ k / M) M ≤
        ((m : ℝ) + 1) / M := by
      have hle1 : ∑ k ∈ S1, (1 / (p : ℝ) ^ k) * min ((p : ℝ) ^ k / M) M ≤
          ∑ _k ∈ S1, (1 / M) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        calc (1 / (p : ℝ) ^ k) * min ((p : ℝ) ^ k / M) M
            ≤ (1 / (p : ℝ) ^ k) * ((p : ℝ) ^ k / M) :=
              mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
          _ = 1 / M := by field_simp
      have hcard : S1.card ≤ m + 1 := by
        have hsub : S1 ⊆ Finset.range (m + 1) := by
          intro k hk
          rw [Finset.mem_range]
          have := (Finset.mem_filter.mp hk).2
          omega
        simpa using Finset.card_le_card hsub
      have hcard_r : (S1.card : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hcard
      calc ∑ k ∈ S1, (1 / (p : ℝ) ^ k) * min ((p : ℝ) ^ k / M) M
          ≤ (S1.card : ℝ) * (1 / M) := by simpa [Finset.sum_const, nsmul_eq_mul] using hle1
        _ ≤ ((m : ℝ) + 1) * (1 / M) := mul_le_mul_of_nonneg_right hcard_r (by positivity)
        _ = ((m : ℝ) + 1) / M := by ring
    have hS2_bound : (1 - 1 / (p : ℝ)) *
        ∑ k ∈ S2, (1 / (p : ℝ) ^ k) * min ((p : ℝ) ^ k / M) M ≤
        (1 / (p : ℝ) ^ (m + 1)) * M := by
      have hle2 : ∑ k ∈ S2, (1 / (p : ℝ) ^ k) * min ((p : ℝ) ^ k / M) M ≤
          (∑ k ∈ S2, (1 / (p : ℝ)) ^ k) * M := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [one_div_pow]
        exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      have htail := geom_sum_tail_bound (r := 1 / (p : ℝ)) (by positivity) m K
      rw [one_div_pow] at htail
      calc (1 - 1 / (p : ℝ)) * ∑ k ∈ S2, (1 / (p : ℝ) ^ k) * min ((p : ℝ) ^ k / M) M
          ≤ (1 - 1 / (p : ℝ)) * ((∑ k ∈ S2, (1 / (p : ℝ)) ^ k) * M) :=
            mul_le_mul_of_nonneg_left hle2 h1p0
        _ = ((1 - 1 / (p : ℝ)) * ∑ k ∈ S2, (1 / (p : ℝ)) ^ k) * M := by ring
        _ ≤ (1 / (p : ℝ) ^ (m + 1)) * M := mul_le_mul_of_nonneg_right htail hM.le
    have hcomb : (1 - 1 / (p : ℝ)) *
        ∑ k ∈ Finset.range K, (1 / (p : ℝ) ^ k) * min ((p : ℝ) ^ k / M) M ≤
        ((m : ℝ) + 1) * (1 - 1 / (p : ℝ)) / M + (1 / (p : ℝ) ^ (m + 1)) * M := by
      rw [hsplit, mul_add]
      have h1 : (1 - 1 / (p : ℝ)) * ∑ k ∈ S1, (1 / (p : ℝ) ^ k) * min ((p : ℝ) ^ k / M) M ≤
          ((m : ℝ) + 1) * (1 - 1 / (p : ℝ)) / M := by
        have := mul_le_mul_of_nonneg_left hS1_bound h1p0
        linarith [show (1 - 1 / (p : ℝ)) * (((m : ℝ) + 1) / M) =
          ((m : ℝ) + 1) * (1 - 1 / (p : ℝ)) / M by ring]
      linarith
    have hconv := inv_add_mul_le_max
      (A := ((m : ℝ) + 1) * (1 - 1 / (p : ℝ))) (B := 1 / (p : ℝ) ^ (m + 1))
      (by positivity) hu_pos huM hMv
    have hval : ∀ n : ℕ,
        ((n : ℝ) * ((p : ℝ) - 1) + (p : ℝ)) / ((p : ℝ) * √((p : ℝ) ^ n)) ≤
          primeFactorConst p := by
      intro n
      rcases eq_or_lt_of_le hp with rfl | hp3
      · unfold primeFactorConst
        simp only [↓reduceIte, Nat.cast_ofNat]
        have heq : ((n : ℝ) * ((2 : ℝ) - 1) + (2 : ℝ)) / ((2 : ℝ) * √((2 : ℝ) ^ n)) =
            ((n : ℝ) + 2) / (2 * √((2 : ℝ) ^ n)) := by ring
        rw [heq]
        exact endpoint_bound_two n
      · unfold primeFactorConst
        simp only [show p ≠ 2 by omega, ↓reduceIte]
        exact endpoint_bound_ge_three (by omega) n
    have hleft : ((m : ℝ) + 1) * (1 - 1 / (p : ℝ)) / u + (1 / (p : ℝ) ^ (m + 1)) * u ≤
        primeFactorConst p := by
      have heq : ((m : ℝ) + 1) * (1 - 1 / (p : ℝ)) / u + (1 / (p : ℝ) ^ (m + 1)) * u =
          ((m : ℝ) * ((p : ℝ) - 1) + (p : ℝ)) / ((p : ℝ) * u) := by
        have hu_sq : u * u = (p : ℝ) ^ m := Real.mul_self_sqrt (by positivity)
        have hpm_ne : (p : ℝ) ^ m ≠ 0 := by positivity
        have hu_ne : u ≠ 0 := hu_pos.ne'
        have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
        rw [show (p : ℝ) ^ (m + 1) = (p : ℝ) ^ m * (p : ℝ) by rw [pow_succ]]
        field_simp
        nlinarith
      rw [heq]
      exact hval m
    have hright : ((m : ℝ) + 1) * (1 - 1 / (p : ℝ)) / v + (1 / (p : ℝ) ^ (m + 1)) * v ≤
        primeFactorConst p := by
      have heq : ((m : ℝ) + 1) * (1 - 1 / (p : ℝ)) / v + (1 / (p : ℝ) ^ (m + 1)) * v =
          (((m + 1 : ℕ) : ℝ) * ((p : ℝ) - 1) + (p : ℝ)) / ((p : ℝ) * v) := by
        have hv_sq : v * v = (p : ℝ) ^ (m + 1) := Real.mul_self_sqrt (by positivity)
        have hv_ne : v ≠ 0 := (lt_of_lt_of_le hu_pos (le_trans huM hMv)).ne'
        have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
        push_cast
        field_simp
        nlinarith
      rw [heq]
      exact hval (m + 1)
    exact le_trans hcomb (le_trans hconv (max_le hleft hright))

private lemma one_prime_bilinear {p : ℕ} (hp : 2 ≤ p) (K : ℕ)
    (F G : ℕ → ℝ) (hF : ∀ k, 0 ≤ F k) (hG : ∀ j, 0 ≤ G j)
    (hFG : ∀ k ∈ Finset.range K, ∀ j ∈ Finset.range K,
      F k * G j ≤ (p : ℝ) ^ (min k j)) :
    ((1 - 1 / (p : ℝ)) * ∑ k ∈ Finset.range K, F k / (p : ℝ) ^ k) *
    ((1 - 1 / (p : ℝ)) * ∑ j ∈ Finset.range K, G j / (p : ℝ) ^ j) ≤
      (primeFactorConst p) ^ 2 := by
  by_cases hK : K = 0
  · subst hK
    simp
    positivity
  · have hne : (Finset.range K).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero hK)⟩
    set Mf := (Finset.range K).sup' hne F
    set Mg := (Finset.range K).sup' hne G
    have hMf_nn : 0 ≤ Mf := le_trans (hF 0)
      (Finset.le_sup' F (Finset.mem_range.mpr (Nat.pos_of_ne_zero hK)))
    have hMg_nn : 0 ≤ Mg := le_trans (hG 0)
      (Finset.le_sup' G (Finset.mem_range.mpr (Nat.pos_of_ne_zero hK)))
    by_cases hzero : Mf = 0 ∨ Mg = 0
    · rcases hzero with hMf0 | hMg0
      · have hsum0 : ∑ k ∈ Finset.range K, F k / (p : ℝ) ^ k = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          have hFk : F k = 0 := le_antisymm (hMf0 ▸ Finset.le_sup' F hk) (hF k)
          simp [hFk]
        rw [hsum0, mul_zero, zero_mul]
        positivity
      · have hsum0 : ∑ j ∈ Finset.range K, G j / (p : ℝ) ^ j = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hGj : G j = 0 := le_antisymm (hMg0 ▸ Finset.le_sup' G hj) (hG j)
          simp [hGj]
        rw [hsum0, mul_zero, mul_zero]
        positivity
    · push Not at hzero
      have hMf_pos : 0 < Mf := lt_of_le_of_ne hMf_nn (Ne.symm hzero.1)
      have hMg_pos : 0 < Mg := lt_of_le_of_ne hMg_nn (Ne.symm hzero.2)
      rcases Finset.exists_mem_eq_sup' hne F with ⟨k0, hk0, hFk0⟩
      rcases Finset.exists_mem_eq_sup' hne G with ⟨j0, hj0, hGj0⟩
      change Mf = F k0 at hFk0
      change Mg = G j0 at hGj0
      set M := √(Mf * Mg)
      set r := √(Mg / Mf)
      have hM_pos : 0 < M := by positivity
      have hr_pos : 0 < r := by positivity
      have hrMf : r * Mf = M := by
        have hsq : (r * Mf) ^ 2 = M ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
          field_simp
        nlinarith [mul_pos hr_pos hMf_pos, hM_pos]
      have hrMg : r⁻¹ * Mg = M := by
        have hsq : (r⁻¹ * Mg) ^ 2 = M ^ 2 := by
          rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
          field_simp
        nlinarith [mul_pos (inv_pos.mpr hr_pos) hMg_pos, hM_pos]
      have h1p0 : 0 ≤ 1 - 1 / (p : ℝ) := by
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
        rw [sub_nonneg, div_le_one hp_pos]
        exact_mod_cast (by omega : 1 ≤ p)
      have hF_bound : (1 - 1 / (p : ℝ)) * ∑ k ∈ Finset.range K, (r * F k) / (p : ℝ) ^ k ≤
          primeFactorConst p := by
        have hle : ∑ k ∈ Finset.range K, (r * F k) / (p : ℝ) ^ k ≤
            ∑ k ∈ Finset.range K, (1 / (p : ℝ) ^ k) * min ((p : ℝ) ^ k / M) M := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [show (r * F k) / (p : ℝ) ^ k = (1 / (p : ℝ) ^ k) * (r * F k) by ring]
          refine mul_le_mul_of_nonneg_left (le_min ?_ ?_) (by positivity)
          · rw [le_div_iff₀ hM_pos]
            have h1 : F k * G j0 ≤ (p : ℝ) ^ (min k j0) := hFG k hk j0 hj0
            have h2 : (p : ℝ) ^ (min k j0) ≤ (p : ℝ) ^ k :=
              pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ p)) (min_le_left k j0)
            calc (r * F k) * M = (r * F k) * (r⁻¹ * Mg) := by rw [hrMg]
              _ = F k * G j0 := by rw [hGj0]; field_simp
              _ ≤ (p : ℝ) ^ k := le_trans h1 h2
          · calc r * F k ≤ r * Mf := mul_le_mul_of_nonneg_left (Finset.le_sup' F hk) hr_pos.le
              _ = M := hrMf
        exact le_trans (mul_le_mul_of_nonneg_left hle h1p0) (one_prime_min_sum_le hp K hM_pos)
      have hG_bound : (1 - 1 / (p : ℝ)) * ∑ j ∈ Finset.range K, (r⁻¹ * G j) / (p : ℝ) ^ j ≤
          primeFactorConst p := by
        have hle : ∑ j ∈ Finset.range K, (r⁻¹ * G j) / (p : ℝ) ^ j ≤
            ∑ j ∈ Finset.range K, (1 / (p : ℝ) ^ j) * min ((p : ℝ) ^ j / M) M := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [show (r⁻¹ * G j) / (p : ℝ) ^ j = (1 / (p : ℝ) ^ j) * (r⁻¹ * G j) by ring]
          refine mul_le_mul_of_nonneg_left (le_min ?_ ?_) (by positivity)
          · rw [le_div_iff₀ hM_pos]
            have h1 : F k0 * G j ≤ (p : ℝ) ^ (min k0 j) := hFG k0 hk0 j hj
            have h2 : (p : ℝ) ^ (min k0 j) ≤ (p : ℝ) ^ j :=
              pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ p)) (min_le_right k0 j)
            calc (r⁻¹ * G j) * M = (r⁻¹ * G j) * (r * Mf) := by rw [hrMf]
              _ = F k0 * G j := by rw [hFk0]; field_simp
              _ ≤ (p : ℝ) ^ j := le_trans h1 h2
          · calc r⁻¹ * G j ≤ r⁻¹ * Mg :=
                mul_le_mul_of_nonneg_left (Finset.le_sup' G hj) (inv_nonneg.mpr hr_pos.le)
              _ = M := hrMg
        exact le_trans (mul_le_mul_of_nonneg_left hle h1p0) (one_prime_min_sum_le hp K hM_pos)
      have hsumF : ∑ k ∈ Finset.range K, (r * F k) / (p : ℝ) ^ k =
          r * ∑ k ∈ Finset.range K, F k / (p : ℝ) ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      have hsumG : ∑ j ∈ Finset.range K, (r⁻¹ * G j) / (p : ℝ) ^ j =
          r⁻¹ * ∑ j ∈ Finset.range K, G j / (p : ℝ) ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsumF] at hF_bound
      rw [hsumG] at hG_bound
      have hnnG : 0 ≤ (1 - 1 / (p : ℝ)) * (r⁻¹ * ∑ j ∈ Finset.range K, G j / (p : ℝ) ^ j) :=
        mul_nonneg h1p0 (mul_nonneg (inv_nonneg.mpr hr_pos.le) (Finset.sum_nonneg fun j _ ↦
          div_nonneg (hG j) (by positivity)))
      have hprod := mul_le_mul hF_bound hG_bound hnnG (primeFactorConst_pos p).le
      have hcancel :
          ((1 - 1 / (p : ℝ)) * (r * ∑ k ∈ Finset.range K, F k / (p : ℝ) ^ k)) *
          ((1 - 1 / (p : ℝ)) * (r⁻¹ * ∑ j ∈ Finset.range K, G j / (p : ℝ) ^ j)) =
          ((1 - 1 / (p : ℝ)) * ∑ k ∈ Finset.range K, F k / (p : ℝ) ^ k) *
          ((1 - 1 / (p : ℝ)) * ∑ j ∈ Finset.range K, G j / (p : ℝ) ^ j) := by
        have hr_ne : r ≠ 0 := hr_pos.ne'
        field_simp
      rw [hcancel, ← sq] at hprod
      exact hprod

private def smoothList : List ℕ → ℕ → Finset ℕ
  | [], _ => {1}
  | p :: L, K => ((Finset.range K) ×ˢ smoothList L K).image fun x ↦ p ^ x.1 * x.2

private lemma smoothList_pos {L : List ℕ} (hL : ∀ p ∈ L, Nat.Prime p) (K : ℕ) :
    ∀ s ∈ smoothList L K, 0 < s := by
  induction L with
  | nil =>
    intro s hs
    simp [smoothList] at hs
    omega
  | cons p L ih =>
    intro s hs
    rw [smoothList, Finset.mem_image] at hs
    rcases hs with ⟨⟨k, t⟩, hkt, rfl⟩
    rw [Finset.mem_product] at hkt
    have hp : Nat.Prime p := hL p (List.mem_cons_self ..)
    have ht : 0 < t := ih (fun q hq ↦ hL q (List.mem_cons_of_mem _ hq)) t hkt.2
    exact Nat.mul_pos (pow_pos hp.pos k) ht

private lemma smoothList_primeFactors_subset {L : List ℕ} (hL : ∀ p ∈ L, Nat.Prime p) (K : ℕ) :
    ∀ s ∈ smoothList L K, ∀ q ∈ s.primeFactors, q ∈ L := by
  induction L with
  | nil =>
    intro s hs q hq
    simp [smoothList] at hs
    subst hs
    simp at hq
  | cons p L ih =>
    intro s hs q hq
    rw [smoothList, Finset.mem_image] at hs
    rcases hs with ⟨⟨k, t⟩, hkt, rfl⟩
    rw [Finset.mem_product] at hkt
    have hp : Nat.Prime p := hL p (List.mem_cons_self ..)
    have ht_pos : 0 < t := smoothList_pos (fun r hr ↦ hL r (List.mem_cons_of_mem _ hr)) K t hkt.2
    have hq_prime : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
    have hq_dvd : q ∣ p ^ k * t := Nat.dvd_of_mem_primeFactors hq
    rcases hq_prime.dvd_mul.mp hq_dvd with hqp | hqt
    · have hqp' : q ∣ p := hq_prime.dvd_of_dvd_pow hqp
      have : q = p := (Nat.prime_dvd_prime_iff_eq hq_prime hp).mp hqp'
      subst this
      exact List.mem_cons_self ..
    · have hq_mem : q ∈ t.primeFactors := Nat.mem_primeFactors.mpr ⟨hq_prime, hqt, ht_pos.ne'⟩
      exact List.mem_cons_of_mem _ (ih (fun r hr ↦ hL r (List.mem_cons_of_mem _ hr)) t hkt.2 q hq_mem)

private lemma smoothList_not_dvd {L : List ℕ} (hL : ∀ q ∈ L, Nat.Prime q) {p : ℕ}
    (hp : Nat.Prime p) (hpL : p ∉ L) (K : ℕ) {s : ℕ} (hs : s ∈ smoothList L K) :
    ¬ p ∣ s := by
  intro hdvd
  have hs_pos : 0 < s := smoothList_pos hL K s hs
  have hp_mem : p ∈ s.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdvd, hs_pos.ne'⟩
  exact hpL (smoothList_primeFactors_subset hL K s hs p hp_mem)

private lemma smoothList_cons_inj {L : List ℕ} (hL : ∀ q ∈ L, Nat.Prime q) {p : ℕ}
    (hp : Nat.Prime p) (hpL : p ∉ L) (K : ℕ) :
    Set.InjOn (fun x : ℕ × ℕ ↦ p ^ x.1 * x.2)
      ((Finset.range K ×ˢ smoothList L K : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
  rintro ⟨k1, t1⟩ h1 ⟨k2, t2⟩ h2 heq
  simp only [Finset.mem_coe, Finset.mem_product] at h1 h2
  have ht1 : ¬ p ∣ t1 := smoothList_not_dvd hL hp hpL K h1.2
  have ht2 : ¬ p ∣ t2 := smoothList_not_dvd hL hp hpL K h2.2
  have hk : k1 = k2 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1' : p ^ k1 * t1 = p ^ k1 * (p ^ (k2 - k1) * t2) := by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
        exact heq
      have hcancel : t1 = p ^ (k2 - k1) * t2 := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos k1) h1'
      have hdvd : p ∣ t1 := by
        rw [hcancel]
        exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) t2
      exact ht1 hdvd
    · have h1' : p ^ k2 * (p ^ (k1 - k2) * t1) = p ^ k2 * t2 := by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (le_of_lt hgt)]
        exact heq
      have hcancel : p ^ (k1 - k2) * t1 = t2 := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos k2) h1'
      have hdvd : p ∣ t2 := by
        rw [← hcancel]
        exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) t1
      exact ht2 hdvd
  subst hk
  have ht : t1 = t2 := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos k1) heq
  exact Prod.ext rfl ht

private lemma sum_smoothList_cons {L : List ℕ} (hL : ∀ q ∈ L, Nat.Prime q) {p : ℕ}
    (hp : Nat.Prime p) (hpL : p ∉ L) (K : ℕ) (f : ℕ → ℝ) :
    ∑ s ∈ smoothList (p :: L) K, f s / (s : ℝ) =
      ∑ k ∈ Finset.range K, (∑ t ∈ smoothList L K, f (p ^ k * t) / (t : ℝ)) / (p : ℝ) ^ k := by
  rw [smoothList, Finset.sum_image (smoothList_cons_inj hL hp hpL K), Finset.sum_product]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  push_cast
  ring

private lemma gcd_pow_mul_of_coprime {p k1 k2 t1 t2 : ℕ}
    (hp : Nat.Prime p) (ht1 : ¬ p ∣ t1) (ht2 : ¬ p ∣ t2) :
    Nat.gcd (p ^ k1 * t1) (p ^ k2 * t2) = p ^ (min k1 k2) * Nat.gcd t1 t2 := by
  have hc1 : Nat.Coprime p t1 := hp.coprime_iff_not_dvd.mpr ht1
  have hc2 : Nat.Coprime p t2 := hp.coprime_iff_not_dvd.mpr ht2
  rcases le_total k1 k2 with hle | hle
  · rw [min_eq_left hle]
    have h2 : p ^ k2 * t2 = p ^ k1 * (p ^ (k2 - k1) * t2) := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hle]
    rw [h2, Nat.gcd_mul_left]
    congr 1
    exact (hc1.pow_left (k2 - k1)).gcd_mul_left_cancel_right t2
  · rw [min_eq_right hle]
    have h1 : p ^ k1 * t1 = p ^ k2 * (p ^ (k1 - k2) * t1) := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hle]
    rw [h1, Nat.gcd_mul_left]
    congr 1
    exact (hc2.pow_left (k1 - k2)).gcd_mul_left_cancel t1

private lemma prod_one_sub_inv_nonneg {L : List ℕ} (hL : ∀ p ∈ L, Nat.Prime p) :
    0 ≤ (L.map fun p : ℕ ↦ 1 - 1 / (p : ℝ)).prod := by
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.map_cons, List.prod_cons]
    have hp : Nat.Prime p := hL p (List.mem_cons_self ..)
    have h1p : 0 ≤ 1 - 1 / (p : ℝ) := by
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
      rw [sub_nonneg, div_le_one hp_pos]
      exact_mod_cast hp.one_le
    exact mul_nonneg h1p (ih fun q hq ↦ hL q (List.mem_cons_of_mem _ hq))

private lemma multi_prime_bilinear (L : List ℕ) (hL_nd : L.Nodup)
    (hL_prime : ∀ p ∈ L, Nat.Prime p) (K : ℕ)
    (f g : ℕ → ℝ) (hf : ∀ s, 0 ≤ f s) (hg : ∀ s, 0 ≤ g s)
    (hfg : ∀ s ∈ smoothList L K, ∀ t ∈ smoothList L K,
      f s * g t ≤ (Nat.gcd s t : ℝ)) :
    ((L.map fun p : ℕ ↦ 1 - 1 / (p : ℝ)).prod *
      ∑ s ∈ smoothList L K, f s / (s : ℝ)) *
    ((L.map fun p : ℕ ↦ 1 - 1 / (p : ℝ)).prod *
      ∑ t ∈ smoothList L K, g t / (t : ℝ)) ≤
      (primeConst L) ^ 2 := by
  induction L generalizing f g with
  | nil =>
    simp only [List.map_nil, List.prod_nil, one_mul, smoothList, Finset.sum_singleton,
      Nat.cast_one, div_one, primeConst_nil, one_pow]
    have h := hfg 1 (by simp [smoothList]) 1 (by simp [smoothList])
    simpa using h
  | cons p L ih =>
    rw [List.nodup_cons] at hL_nd
    rcases hL_nd with ⟨hpL, hL_nd'⟩
    have hp : Nat.Prime p := hL_prime p (List.mem_cons_self ..)
    have hL' : ∀ q ∈ L, Nat.Prime q := fun q hq ↦ hL_prime q (List.mem_cons_of_mem _ hq)
    set PL := (L.map fun q : ℕ ↦ 1 - 1 / (q : ℝ)).prod
    set C := primeConst L
    have hC_pos : 0 < C := primeConst_pos L
    have hPL_nn : 0 ≤ PL := prod_one_sub_inv_nonneg hL'
    let F : ℕ → ℝ := fun k ↦ (PL * ∑ s ∈ smoothList L K, f (p ^ k * s) / (s : ℝ)) / C
    let G : ℕ → ℝ := fun j ↦ (PL * ∑ t ∈ smoothList L K, g (p ^ j * t) / (t : ℝ)) / C
    have hF_nn : ∀ k, 0 ≤ F k := fun k ↦ div_nonneg
      (mul_nonneg hPL_nn (Finset.sum_nonneg fun s _ ↦ div_nonneg (hf _) (Nat.cast_nonneg _)))
      hC_pos.le
    have hG_nn : ∀ j, 0 ≤ G j := fun j ↦ div_nonneg
      (mul_nonneg hPL_nn (Finset.sum_nonneg fun t _ ↦ div_nonneg (hg _) (Nat.cast_nonneg _)))
      hC_pos.le
    have hFG : ∀ k ∈ Finset.range K, ∀ j ∈ Finset.range K,
        F k * G j ≤ (p : ℝ) ^ (min k j) := by
      intro k hk j hj
      have hp_pow_pos : (0 : ℝ) < (p : ℝ) ^ (min k j) := pow_pos (by exact_mod_cast hp.pos) _
      have hih := ih hL_nd' hL'
        (fun s ↦ f (p ^ k * s) / (p : ℝ) ^ (min k j))
        (fun t ↦ g (p ^ j * t))
        (fun s ↦ div_nonneg (hf _) hp_pow_pos.le)
        (fun t ↦ hg _)
        (fun s hs t ht ↦ by
          have hs_mem : p ^ k * s ∈ smoothList (p :: L) K :=
            Finset.mem_image.mpr ⟨(k, s), Finset.mem_product.mpr ⟨hk, hs⟩, rfl⟩
          have ht_mem : p ^ j * t ∈ smoothList (p :: L) K :=
            Finset.mem_image.mpr ⟨(j, t), Finset.mem_product.mpr ⟨hj, ht⟩, rfl⟩
          have hbound := hfg _ hs_mem _ ht_mem
          have hgcd := gcd_pow_mul_of_coprime (k1 := k) (k2 := j) hp
            (smoothList_not_dvd hL' hp hpL K hs)
            (smoothList_not_dvd hL' hp hpL K ht)
          rw [hgcd, Nat.cast_mul, Nat.cast_pow] at hbound
          rw [div_mul_eq_mul_div, div_le_iff₀ hp_pow_pos]
          linarith)
      have hsum_div : ∑ s ∈ smoothList L K, (f (p ^ k * s) / (p : ℝ) ^ (min k j)) / (s : ℝ) =
          (∑ s ∈ smoothList L K, f (p ^ k * s) / (s : ℝ)) / (p : ℝ) ^ (min k j) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun s _ ↦ by ring
      rw [hsum_div] at hih
      have hC2_pos : 0 < C ^ 2 := pow_pos hC_pos 2
      have hmul : (PL * ∑ s ∈ smoothList L K, f (p ^ k * s) / (s : ℝ)) *
          (PL * ∑ t ∈ smoothList L K, g (p ^ j * t) / (t : ℝ)) ≤
          C ^ 2 * (p : ℝ) ^ (min k j) := by
        have h1 : ((PL * ∑ s ∈ smoothList L K, f (p ^ k * s) / (s : ℝ)) *
            (PL * ∑ t ∈ smoothList L K, g (p ^ j * t) / (t : ℝ))) / (p : ℝ) ^ (min k j) ≤
            C ^ 2 := by
          convert hih using 1
          ring
        rwa [div_le_iff₀ hp_pow_pos] at h1
      show ((PL * ∑ s ∈ smoothList L K, f (p ^ k * s) / (s : ℝ)) / C) *
          ((PL * ∑ t ∈ smoothList L K, g (p ^ j * t) / (t : ℝ)) / C) ≤ (p : ℝ) ^ (min k j)
      rw [div_mul_div_comm, ← sq, div_le_iff₀ hC2_pos]
      linarith
    have h1p := one_prime_bilinear hp.two_le K F G hF_nn hG_nn hFG
    rw [sum_smoothList_cons hL' hp hpL K f, sum_smoothList_cons hL' hp hpL K g,
      primeConst_cons hpL, mul_pow]
    simp only [List.map_cons, List.prod_cons]
    have hF_rew : ∑ k ∈ Finset.range K, F k / (p : ℝ) ^ k =
        (PL / C) * ∑ k ∈ Finset.range K,
          (∑ s ∈ smoothList L K, f (p ^ k * s) / (s : ℝ)) / (p : ℝ) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [F]
      ring
    have hG_rew : ∑ j ∈ Finset.range K, G j / (p : ℝ) ^ j =
        (PL / C) * ∑ j ∈ Finset.range K,
          (∑ t ∈ smoothList L K, g (p ^ j * t) / (t : ℝ)) / (p : ℝ) ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [G]
      ring
    rw [hF_rew, hG_rew] at h1p
    have hC2_pos : 0 < C ^ 2 := pow_pos hC_pos 2
    have hmul := mul_le_mul_of_nonneg_right h1p hC2_pos.le
    have hC_ne : C ≠ 0 := hC_pos.ne'
    have hLHS_eq :
        ((1 - 1 / (p : ℝ)) * PL *
          ∑ k ∈ Finset.range K, (∑ s ∈ smoothList L K, f (p ^ k * s) / (s : ℝ)) / (p : ℝ) ^ k) *
        ((1 - 1 / (p : ℝ)) * PL *
          ∑ j ∈ Finset.range K, (∑ t ∈ smoothList L K, g (p ^ j * t) / (t : ℝ)) / (p : ℝ) ^ j) =
        ((1 - 1 / (p : ℝ)) * (PL / C *
          ∑ k ∈ Finset.range K, (∑ s ∈ smoothList L K, f (p ^ k * s) / (s : ℝ)) / (p : ℝ) ^ k)) *
        ((1 - 1 / (p : ℝ)) * (PL / C *
          ∑ j ∈ Finset.range K, (∑ t ∈ smoothList L K, g (p ^ j * t) / (t : ℝ)) / (p : ℝ) ^ j)) *
        C ^ 2 := by
      field_simp
    calc ((1 - 1 / (p : ℝ)) * (L.map fun q : ℕ ↦ 1 - 1 / (q : ℝ)).prod *
            ∑ k ∈ Finset.range K, (∑ s ∈ smoothList L K, f (p ^ k * s) / (s : ℝ)) / (p : ℝ) ^ k) *
          ((1 - 1 / (p : ℝ)) * (L.map fun q : ℕ ↦ 1 - 1 / (q : ℝ)).prod *
            ∑ j ∈ Finset.range K, (∑ t ∈ smoothList L K, g (p ^ j * t) / (t : ℝ)) / (p : ℝ) ^ j)
        = ((1 - 1 / (p : ℝ)) * (PL / C *
            ∑ k ∈ Finset.range K, (∑ s ∈ smoothList L K, f (p ^ k * s) / (s : ℝ)) / (p : ℝ) ^ k)) *
          ((1 - 1 / (p : ℝ)) * (PL / C *
            ∑ j ∈ Finset.range K, (∑ t ∈ smoothList L K, g (p ^ j * t) / (t : ℝ)) / (p : ℝ) ^ j)) *
          C ^ 2 := hLHS_eq
      _ ≤ primeFactorConst p ^ 2 * C ^ 2 := hmul

private lemma multi_prime_self (L : List ℕ) (hL_nd : L.Nodup)
    (hL_prime : ∀ p ∈ L, Nat.Prime p) (K : ℕ)
    (f : ℕ → ℝ) (hf : ∀ s, 0 ≤ f s)
    (hff : ∀ s ∈ smoothList L K, ∀ t ∈ smoothList L K,
      f s * f t ≤ (Nat.gcd s t : ℝ)) :
    (L.map fun p : ℕ ↦ 1 - 1 / (p : ℝ)).prod *
      ∑ s ∈ smoothList L K, f s / (s : ℝ) ≤ primeConst L := by
  have h := multi_prime_bilinear L hL_nd hL_prime K f f hf hf hff
  have hnn : 0 ≤ (L.map fun p : ℕ ↦ 1 - 1 / (p : ℝ)).prod *
      ∑ s ∈ smoothList L K, f s / (s : ℝ) :=
    mul_nonneg (prod_one_sub_inv_nonneg hL_prime)
      (Finset.sum_nonneg fun s _ ↦ div_nonneg (hf s) (Nat.cast_nonneg s))
  nlinarith [primeConst_pos L]

private lemma sum_inv_smoothList_le (L : List ℕ) (hL_nd : L.Nodup)
    (hL_prime : ∀ p ∈ L, Nat.Prime p) (K : ℕ) :
    (L.map fun p : ℕ ↦ 1 - 1 / (p : ℝ)).prod *
      ∑ s ∈ smoothList L K, (1 : ℝ) / (s : ℝ) ≤ 1 := by
  induction L with
  | nil => simp [smoothList]
  | cons p L ih =>
    rw [List.nodup_cons] at hL_nd
    rcases hL_nd with ⟨hpL, hL_nd'⟩
    have hp : Nat.Prime p := hL_prime p (List.mem_cons_self ..)
    have hL' : ∀ q ∈ L, Nat.Prime q := fun q hq ↦ hL_prime q (List.mem_cons_of_mem _ hq)
    rw [sum_smoothList_cons hL' hp hpL K (fun _ ↦ 1)]
    simp only [List.map_cons, List.prod_cons]
    have hsum_fac : ∑ k ∈ Finset.range K, (∑ t ∈ smoothList L K, (1 : ℝ) / (t : ℝ)) / (p : ℝ) ^ k =
        (∑ k ∈ Finset.range K, (1 / (p : ℝ)) ^ k) * (∑ t ∈ smoothList L K, (1 : ℝ) / (t : ℝ)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [one_div_pow]
      ring
    rw [hsum_fac]
    have hgeom : (1 - 1 / (p : ℝ)) * ∑ k ∈ Finset.range K, (1 / (p : ℝ)) ^ k ≤ 1 := by
      have h := geom_sum_mul_neg (1 / (p : ℝ)) K
      have hnn : 0 ≤ (1 / (p : ℝ)) ^ K := by positivity
      linarith
    have h1p0 : 0 ≤ 1 - 1 / (p : ℝ) := by
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
      rw [sub_nonneg, div_le_one hp_pos]
      exact_mod_cast hp.one_le
    have hih := ih hL_nd' hL'
    have hnn2 : 0 ≤ (L.map fun q : ℕ ↦ 1 - 1 / (q : ℝ)).prod *
        ∑ t ∈ smoothList L K, (1 : ℝ) / (t : ℝ) :=
      mul_nonneg (prod_one_sub_inv_nonneg hL') (Finset.sum_nonneg fun _ _ ↦ by positivity)
    calc (1 - 1 / (p : ℝ)) * (L.map fun q : ℕ ↦ 1 - 1 / (q : ℝ)).prod *
          ((∑ k ∈ Finset.range K, (1 / (p : ℝ)) ^ k) * ∑ t ∈ smoothList L K, (1 : ℝ) / (t : ℝ))
        = ((1 - 1 / (p : ℝ)) * ∑ k ∈ Finset.range K, (1 / (p : ℝ)) ^ k) *
          ((L.map fun q : ℕ ↦ 1 - 1 / (q : ℝ)).prod * ∑ t ∈ smoothList L K, (1 : ℝ) / (t : ℝ)) := by
          ring
      _ ≤ 1 * 1 := mul_le_mul hgeom hih hnn2 zero_le_one
      _ = 1 := one_mul 1

private lemma mem_smoothList_of_primeFactors_subset {L : List ℕ} (hL_nd : L.Nodup)
    (hL_prime : ∀ p ∈ L, Nat.Prime p) {K : ℕ} :
    ∀ {s : ℕ}, 0 < s → (∀ q ∈ s.primeFactors, q ∈ L) →
      (∀ p ∈ L, s.factorization p < K) → s ∈ smoothList L K := by
  induction L with
  | nil =>
    intro s hs hpf _
    have hs1 : s = 1 := by
      by_contra hne
      obtain ⟨q, hq, hdvd⟩ := Nat.exists_prime_and_dvd hne
      have hmem : q ∈ s.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hdvd, hs.ne'⟩
      exact List.not_mem_nil (hpf q hmem)
    simp [smoothList, hs1]
  | cons p L ih =>
    rw [List.nodup_cons] at hL_nd
    rcases hL_nd with ⟨hpL, hL_nd'⟩
    have hp : Nat.Prime p := hL_prime p (List.mem_cons_self ..)
    have hL' : ∀ q ∈ L, Nat.Prime q := fun q hq ↦ hL_prime q (List.mem_cons_of_mem _ hq)
    intro s hs hpf hfac
    set k := s.factorization p
    have hk : k < K := hfac p (List.mem_cons_self ..)
    have hdvd : p ^ k ∣ s := Nat.ordProj_dvd s p
    set t := s / p ^ k
    have hs_eq : p ^ k * t = s := Nat.mul_div_cancel' hdvd
    have ht_pos : 0 < t := Nat.div_pos (Nat.le_of_dvd hs hdvd) (pow_pos hp.pos k)
    have hpt : ¬ p ∣ t := by
      intro hpt_dvd
      have hsucc : p ^ (k + 1) ∣ s := by
        rw [← hs_eq, pow_succ]
        exact Nat.mul_dvd_mul_left (p ^ k) hpt_dvd
      have hle : k + 1 ≤ s.factorization p := (hp.pow_dvd_iff_le_factorization hs.ne').mp hsucc
      dsimp only [k] at hle
      omega
    have ht_pf : ∀ q ∈ t.primeFactors, q ∈ L := by
      intro q hq
      have hq_prime := Nat.prime_of_mem_primeFactors hq
      have hq_dvd_t := Nat.dvd_of_mem_primeFactors hq
      have hq_dvd_s : q ∣ s := by
        rw [← hs_eq]
        exact dvd_mul_of_dvd_right hq_dvd_t _
      have hq_mem := hpf q (Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd_s, hs.ne'⟩)
      rcases List.mem_cons.mp hq_mem with rfl | hqL
      · exact (hpt hq_dvd_t).elim
      · exact hqL
    have ht_fac : ∀ q ∈ L, t.factorization q < K := by
      intro q hq
      have hq_dvd : t ∣ s := ⟨p ^ k, by rw [mul_comm, hs_eq]⟩
      have hle : t.factorization q ≤ s.factorization q :=
        (Nat.factorization_le_iff_dvd ht_pos.ne' hs.ne').mpr hq_dvd q
      exact lt_of_le_of_lt hle (hfac q (List.mem_cons_of_mem _ hq))
    have ht_mem : t ∈ smoothList L K := ih hL_nd' hL' ht_pos ht_pf ht_fac
    rw [smoothList, Finset.mem_image]
    exact ⟨(k, t), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hk, ht_mem⟩, hs_eq⟩

/-! ### Primorial counting, exponential Markov bound, and Rankin's trick -/

private lemma card_coprime_Icc_le {Q : ℕ} (hQ : 0 < Q) (u : ℕ) :
    (((Finset.Icc 1 u).filter fun r : ℕ ↦ Nat.Coprime r Q).card : ℝ) ≤
      (Nat.totient Q : ℝ) / (Q : ℝ) * (u : ℝ) + (Nat.totient Q : ℝ) := by
  let S := (Finset.Icc 1 u).filter fun r : ℕ ↦ Nat.Coprime r Q
  let T := Finset.range (u / Q + 1) ×ˢ (Finset.range Q).filter Q.Coprime
  have hmaps : ∀ r ∈ S, (r / Q, r % Q) ∈ T := by
    intro r hr
    rw [Finset.mem_filter, Finset.mem_Icc] at hr
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.lt_succ_of_le (Nat.div_le_div_right hr.1.2), Nat.mod_lt r hQ, ?_⟩
    have hgcd : Nat.gcd Q (r % Q) = Nat.gcd r Q := by
      rw [Nat.gcd_comm, ← Nat.gcd_rec]
      exact Nat.gcd_comm Q r
    exact hgcd.trans hr.2
  have hinj : Set.InjOn (fun r : ℕ ↦ (r / Q, r % Q)) (S : Set ℕ) := by
    intro a _ b _ hab
    have h1 : a / Q = b / Q := congrArg Prod.fst hab
    have h2 : a % Q = b % Q := congrArg Prod.snd hab
    have ha := Nat.div_add_mod a Q
    have hb := Nat.div_add_mod b Q
    rw [← ha, ← hb, h1, h2]
  have hcard_nat : S.card ≤ (u / Q + 1) * Nat.totient Q := by
    calc S.card ≤ T.card := Finset.card_le_card_of_injOn (fun r ↦ (r / Q, r % Q)) hmaps hinj
      _ = (u / Q + 1) * Nat.totient Q := by
          rw [Finset.card_product, Finset.card_range, Nat.totient]
  have hdiv_le : ((u / Q : ℕ) : ℝ) ≤ (u : ℝ) / (Q : ℝ) :=
    Nat.cast_div_le (m := u) (n := Q)
  have hcard_r : (S.card : ℝ) ≤ (((u / Q : ℕ) : ℝ) + 1) * (Nat.totient Q : ℝ) := by
    exact_mod_cast hcard_nat
  calc (S.card : ℝ) ≤ (((u / Q : ℕ) : ℝ) + 1) * (Nat.totient Q : ℝ) := hcard_r
    _ ≤ ((u : ℝ) / (Q : ℝ) + 1) * (Nat.totient Q : ℝ) := by
        gcongr
    _ = (Nat.totient Q : ℝ) / (Q : ℝ) * (u : ℝ) + (Nat.totient Q : ℝ) := by ring

private lemma totient_prod_primes_div (L : List ℕ) (hnd : L.Nodup)
    (hprime : ∀ p ∈ L, Nat.Prime p) :
    (Nat.totient L.prod : ℝ) / (L.prod : ℝ) =
      (L.map fun p : ℕ ↦ 1 - 1 / (p : ℝ)).prod := by
  induction L with
  | nil => simp
  | cons p L ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hpL, hnd'⟩
    have hp : Nat.Prime p := hprime p (List.mem_cons_self ..)
    have hL' : ∀ q ∈ L, Nat.Prime q := fun q hq ↦ hprime q (List.mem_cons_of_mem _ hq)
    have hcop : Nat.Coprime p L.prod := by
      refine Nat.coprime_list_prod_right_iff.mpr fun q hq ↦ ?_
      have hqp : Nat.Prime q := hL' q hq
      have hne : p ≠ q := fun heq ↦ hpL (heq ▸ hq)
      exact (Nat.coprime_primes hp hqp).mpr hne
    rw [List.prod_cons, Nat.totient_mul hcop, Nat.totient_prime hp, List.map_cons, List.prod_cons]
    have hih := ih hnd' hL'
    rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_comm, hih]
    congr 1
    rw [Nat.cast_sub hp.one_le, Nat.cast_one]
    have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    field_simp

private noncomputable def primesList (y : ℕ) : List ℕ :=
  ((Finset.range (y + 1)).filter Nat.Prime).toList

private lemma primesList_nodup (y : ℕ) : (primesList y).Nodup :=
  Finset.nodup_toList _

private lemma mem_primesList {y p : ℕ} : p ∈ primesList y ↔ p ≤ y ∧ Nat.Prime p := by
  simp only [primesList, Finset.mem_toList, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]

private lemma primesList_prod (y : ℕ) : (primesList y).prod = primorial y := by
  rw [primesList, Finset.prod_toList, primorial]

private noncomputable def roughRecipSum (y b : ℕ) : ℝ :=
  ∑ p ∈ b.primeFactors.filter (y < ·), (1 : ℝ) / (p : ℝ)

private lemma exp_le_one_add_two_mul {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2) :
    Real.exp t ≤ 1 + 2 * t := by
  have h1 : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
  have h2 : Real.exp t * Real.exp (-t) = 1 := by
    rw [← Real.exp_add]
    simp
  have h3 : (1 - t) * Real.exp t ≤ 1 := by
    calc (1 - t) * Real.exp t ≤ Real.exp (-t) * Real.exp t :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos t).le
      _ = 1 := by linarith
  have h4 : 1 ≤ (1 - t) * (1 + 2 * t) := by nlinarith
  have hpos : 0 < 1 - t := by linarith
  nlinarith

private lemma sum_inv_sq_gt_le (y M : ℕ) (hy : 1 ≤ y) :
    ∑ n ∈ Finset.Icc (y + 1) M, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / (y : ℝ) := by
  by_cases hM : M ≤ y
  · have hemp : Finset.Icc (y + 1) M = ∅ := by
      rw [Finset.Icc_eq_empty_iff]
      omega
    rw [hemp, Finset.sum_empty]
    positivity
  · have hrew : Finset.Icc (y + 1) M = (Finset.range (M - y)).image (fun k ↦ y + 1 + k) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨n - (y + 1), by omega, by omega⟩
      · rintro ⟨k, hk, rfl⟩
        exact ⟨by omega, by omega⟩
    rw [hrew, Finset.sum_image (fun a _ b _ hab ↦ by omega)]
    let f : ℕ → ℝ := fun k ↦ 1 / ((y + k : ℕ) : ℝ)
    have hstep : ∑ k ∈ Finset.range (M - y), (1 : ℝ) / ((y + 1 + k : ℕ) : ℝ) ^ 2 ≤
        ∑ k ∈ Finset.range (M - y), (f k - f (k + 1)) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hpos1 : (0 : ℝ) < ((y + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < y + k)
      have hpos2 : (0 : ℝ) < ((y + 1 + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < y + 1 + k)
      have hcast : ((y + (k + 1) : ℕ) : ℝ) = ((y + 1 + k : ℕ) : ℝ) := by
        congr 1
        omega
      have hdiff : ((y + 1 + k : ℕ) : ℝ) - ((y + k : ℕ) : ℝ) = 1 := by
        push_cast
        ring
      simp only [f, hcast]
      rw [div_sub_div _ _ hpos1.ne' hpos2.ne', one_mul, mul_one, hdiff,
        div_le_div_iff₀ (pow_pos hpos2 2) (mul_pos hpos1 hpos2)]
      nlinarith
    have htele : ∑ k ∈ Finset.range (M - y), (f k - f (k + 1)) = f 0 - f (M - y) := by
      simpa using Finset.sum_range_sub' f (M - y)
    have hf0 : f 0 = 1 / (y : ℝ) := by simp [f]
    have hfn : 0 ≤ f (M - y) := by simp only [f]; positivity
    linarith

private lemma card_multiples_Icc_le (M d : ℕ) (hd : 0 < d) :
    ((Finset.Icc 1 M).filter (d ∣ ·)).card ≤ M / d := by
  let S := (Finset.Icc 1 M).filter (d ∣ ·)
  have hmaps : ∀ b ∈ S, b / d ∈ Finset.Icc 1 (M / d) := by
    intro b hb
    rw [Finset.mem_filter, Finset.mem_Icc] at hb
    rw [Finset.mem_Icc]
    have hdb : d ≤ b := Nat.le_of_dvd (by omega) hb.2
    exact ⟨Nat.div_pos hdb hd, Nat.div_le_div_right hb.1.2⟩
  have hinj : Set.InjOn (· / d) (S : Set ℕ) := by
    intro a ha b hb hab
    dsimp only at hab
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    calc a = d * (a / d) := (Nat.mul_div_cancel' ha').symm
      _ = d * (b / d) := by rw [hab]
      _ = b := Nat.mul_div_cancel' hb'
  calc S.card ≤ (Finset.Icc 1 (M / d)).card := Finset.card_le_card_of_injOn (· / d) hmaps hinj
    _ = M / d := by simp

private lemma prod_primes_dvd_iff {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) {b : ℕ} :
    (∏ p ∈ S, p) ∣ b ↔ ∀ p ∈ S, p ∣ b := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert p s hps ih =>
    have hp : Nat.Prime p := hS p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, Nat.Prime q := fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hps]
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq ↦ ?_
      exact (Nat.coprime_primes hp (hs q hq)).mpr fun heq ↦ hps (heq ▸ hq)
    constructor
    · intro hdvd q hq
      rcases Finset.mem_insert.mp hq with rfl | hqs
      · exact dvd_trans (dvd_mul_right q _) hdvd
      · exact (ih hs).mp (dvd_trans (dvd_mul_left _ p) hdvd) q hqs
    · intro hall
      have hp_dvd : p ∣ b := hall p (Finset.mem_insert_self p s)
      have hs_dvd : (∏ q ∈ s, q) ∣ b := (ih hs).mpr fun q hq ↦ hall q (Finset.mem_insert_of_mem hq)
      exact hcop.mul_dvd_of_dvd_of_dvd hp_dvd hs_dvd

private lemma sum_exp_roughRecipSum_le {y M : ℕ} (hy : 2 ≤ y) :
    ∑ b ∈ Finset.Icc 1 M, Real.exp ((y : ℝ) / 2 * roughRecipSum y b) ≤ Real.exp 1 * (M : ℝ) := by
  classical
  let Phi : Finset ℕ := (Finset.Icc (y + 1) M).filter Nat.Prime
  have hPhi_prime : ∀ p ∈ Phi, Nat.Prime p := fun p hp ↦ (Finset.mem_filter.mp hp).2
  have hterm : ∀ b ∈ Finset.Icc 1 M,
      Real.exp ((y : ℝ) / 2 * roughRecipSum y b) ≤
        ∑ S ∈ Phi.powerset, if (∏ p ∈ S, p) ∣ b then ∏ p ∈ S, ((y : ℝ) / (p : ℝ)) else 0 := by
    intro b hb
    have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
    have hbM : b ≤ M := (Finset.mem_Icc.mp hb).2
    set Fb := b.primeFactors.filter (y < ·)
    have hFb_sub : Fb ⊆ Phi := by
      intro p hp
      rw [Finset.mem_filter] at hp
      rw [Finset.mem_filter, Finset.mem_Icc]
      have hpp := Nat.prime_of_mem_primeFactors hp.1
      have hpdvd := Nat.dvd_of_mem_primeFactors hp.1
      have hp_le_b : p ≤ b := Nat.le_of_dvd (by omega) hpdvd
      exact ⟨⟨by omega, le_trans hp_le_b hbM⟩, hpp⟩
    have hexp_eq : Real.exp ((y : ℝ) / 2 * roughRecipSum y b) =
        ∏ p ∈ Fb, Real.exp ((y : ℝ) / (2 * (p : ℝ))) := by
      rw [roughRecipSum, Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_congr rfl fun p _ ↦ by ring_nf
    have hprod_le : ∏ p ∈ Fb, Real.exp ((y : ℝ) / (2 * (p : ℝ))) ≤
        ∏ p ∈ Fb, (1 + (y : ℝ) / (p : ℝ)) := by
      refine Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun p hp ↦ ?_
      have hpy : y < p := (Finset.mem_filter.mp hp).2
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
      have ht_le : (y : ℝ) / (2 * (p : ℝ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : (y : ℝ) ≤ (p : ℝ) := by exact_mod_cast le_of_lt hpy
        linarith
      have h2t : 2 * ((y : ℝ) / (2 * (p : ℝ))) = (y : ℝ) / (p : ℝ) := by ring
      simpa [h2t] using exp_le_one_add_two_mul (by positivity) ht_le
    rw [hexp_eq]
    refine le_trans hprod_le ?_
    rw [Finset.prod_one_add]
    have hsum_eq : ∑ S ∈ Fb.powerset, ∏ p ∈ S, ((y : ℝ) / (p : ℝ)) =
        ∑ S ∈ Phi.powerset, if (∏ p ∈ S, p) ∣ b then ∏ p ∈ S, ((y : ℝ) / (p : ℝ)) else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext S
      simp only [Finset.mem_powerset, Finset.mem_filter]
      constructor
      · intro hS_sub
        refine ⟨hS_sub.trans hFb_sub, ?_⟩
        rw [prod_primes_dvd_iff (fun p hp ↦ hPhi_prime p (hFb_sub (hS_sub hp)))]
        intro p hp
        exact Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp (hS_sub hp)).1
      · rintro ⟨hS_Phi, hdvd⟩ p hp
        rw [Finset.mem_filter]
        have hpp : Nat.Prime p := hPhi_prime p (hS_Phi hp)
        have hpy : y < p := by
          have := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hS_Phi hp)).1).1
          omega
        have hp_dvd : p ∣ b := (prod_primes_dvd_iff fun q hq ↦ hPhi_prime q (hS_Phi hq)).mp hdvd p hp
        exact ⟨Nat.mem_primeFactors.mpr ⟨hpp, hp_dvd, by omega⟩, hpy⟩
    exact le_of_eq hsum_eq
  calc ∑ b ∈ Finset.Icc 1 M, Real.exp ((y : ℝ) / 2 * roughRecipSum y b)
      ≤ ∑ b ∈ Finset.Icc 1 M,
          ∑ S ∈ Phi.powerset, if (∏ p ∈ S, p) ∣ b then ∏ p ∈ S, ((y : ℝ) / (p : ℝ)) else 0 :=
        Finset.sum_le_sum hterm
    _ = ∑ S ∈ Phi.powerset,
          ∑ b ∈ Finset.Icc 1 M, if (∏ p ∈ S, p) ∣ b then ∏ p ∈ S, ((y : ℝ) / (p : ℝ)) else 0 :=
        Finset.sum_comm
    _ = ∑ S ∈ Phi.powerset,
          (((Finset.Icc 1 M).filter ((∏ p ∈ S, p) ∣ ·)).card : ℝ) *
            ∏ p ∈ S, ((y : ℝ) / (p : ℝ)) := by
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ S ∈ Phi.powerset,
          ((M : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ)) * ∏ p ∈ S, ((y : ℝ) / (p : ℝ)) := by
        refine Finset.sum_le_sum fun S hS ↦ ?_
        have hS_sub : S ⊆ Phi := Finset.mem_powerset.mp hS
        have hd_pos : 0 < ∏ p ∈ S, p := Finset.prod_pos fun p hp ↦ (hPhi_prime p (hS_sub hp)).pos
        have hcard : (((Finset.Icc 1 M).filter ((∏ p ∈ S, p) ∣ ·)).card : ℝ) ≤
            (M : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ) :=
          le_trans (Nat.cast_le.mpr (card_multiples_Icc_le M _ hd_pos)) Nat.cast_div_le
        refine mul_le_mul_of_nonneg_right hcard ?_
        exact Finset.prod_nonneg fun p _ ↦ by positivity
    _ = (M : ℝ) * ∑ S ∈ Phi.powerset, ∏ p ∈ S, ((y : ℝ) / (p : ℝ) ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [Nat.cast_prod, div_eq_mul_inv, mul_assoc]
        congr 1
        rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun p _ ↦ by ring
    _ = (M : ℝ) * ∏ p ∈ Phi, (1 + (y : ℝ) / (p : ℝ) ^ 2) := by
        rw [Finset.prod_one_add]
    _ ≤ (M : ℝ) * ∏ p ∈ Phi, Real.exp ((y : ℝ) / (p : ℝ) ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg M)
        refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun p _ ↦ ?_
        linarith [Real.add_one_le_exp ((y : ℝ) / (p : ℝ) ^ 2)]
    _ = (M : ℝ) * Real.exp ((y : ℝ) * ∑ p ∈ Phi, (1 : ℝ) / (p : ℝ) ^ 2) := by
        rw [← Real.exp_sum, Finset.mul_sum]
        congr 2
        refine Finset.sum_congr rfl fun p _ ↦ by ring
    _ ≤ (M : ℝ) * Real.exp ((y : ℝ) * (1 / (y : ℝ))) := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg M)
        apply Real.exp_le_exp.mpr
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg y)
        have hsub_Phi : Phi ⊆ Finset.Icc (y + 1) M := Finset.filter_subset _ _
        have hsum_le : ∑ p ∈ Phi, (1 : ℝ) / (p : ℝ) ^ 2 ≤
            ∑ n ∈ Finset.Icc (y + 1) M, (1 : ℝ) / (n : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_Phi fun _ _ _ ↦ by positivity
        exact le_trans hsum_le (sum_inv_sq_gt_le y M (by omega))
    _ = Real.exp 1 * (M : ℝ) := by
        have hy_ne : (y : ℝ) ≠ 0 := by exact_mod_cast (by omega : y ≠ 0)
        rw [mul_one_div_cancel hy_ne, mul_comm]

private lemma card_roughRecipSum_gt_le {y M : ℕ} (hy : 2 ≤ y) (δ : ℝ) :
    (((Finset.Icc 1 M).filter fun b : ℕ ↦ δ < roughRecipSum y b).card : ℝ) ≤
      Real.exp 1 * (M : ℝ) * Real.exp (-(y : ℝ) / 2 * δ) := by
  let B := (Finset.Icc 1 M).filter fun b : ℕ ↦ δ < roughRecipSum y b
  have h1 : (B.card : ℝ) * Real.exp ((y : ℝ) / 2 * δ) ≤
      ∑ b ∈ B, Real.exp ((y : ℝ) / 2 * roughRecipSum y b) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun b hb ↦ ?_
    apply Real.exp_le_exp.mpr
    have hlt := (Finset.mem_filter.mp hb).2
    have hy0 : (0 : ℝ) ≤ (y : ℝ) / 2 := by positivity
    exact mul_le_mul_of_nonneg_left hlt.le hy0
  have h2 : ∑ b ∈ B, Real.exp ((y : ℝ) / 2 * roughRecipSum y b) ≤
      ∑ b ∈ Finset.Icc 1 M, Real.exp ((y : ℝ) / 2 * roughRecipSum y b) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ (Real.exp_pos _).le
  have h3 : (B.card : ℝ) * Real.exp ((y : ℝ) / 2 * δ) ≤ Real.exp 1 * (M : ℝ) :=
    le_trans h1 (le_trans h2 (sum_exp_roughRecipSum_le hy))
  have hmul := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (-(y : ℝ) / 2 * δ)).le
  have hcancel : Real.exp ((y : ℝ) / 2 * δ) * Real.exp (-(y : ℝ) / 2 * δ) = 1 := by
    rw [← Real.exp_add]
    have : (y : ℝ) / 2 * δ + -(y : ℝ) / 2 * δ = 0 := by ring
    rw [this, Real.exp_zero]
  calc (B.card : ℝ) = (B.card : ℝ) * (Real.exp ((y : ℝ) / 2 * δ) * Real.exp (-(y : ℝ) / 2 * δ)) := by
        rw [hcancel, mul_one]
    _ = (B.card : ℝ) * Real.exp ((y : ℝ) / 2 * δ) * Real.exp (-(y : ℝ) / 2 * δ) := by ring
    _ ≤ Real.exp 1 * (M : ℝ) * Real.exp (-(y : ℝ) / 2 * δ) := hmul

private def smoothPart (y a : ℕ) : ℕ :=
  ∏ p ∈ (Finset.range (y + 1)).filter Nat.Prime, p ^ (a.factorization p)

private lemma smoothPart_pos (y a : ℕ) : 0 < smoothPart y a :=
  Finset.prod_pos fun _ hp ↦ pow_pos (Finset.mem_filter.mp hp).2.pos _

private lemma smoothPart_dvd {y a : ℕ} (ha : a ≠ 0) : smoothPart y a ∣ a := by
  have hfac : a = ∏ p ∈ a.primeFactors, p ^ (a.factorization p) :=
    (Nat.prod_factorization_pow_eq_self ha).symm
  have hsub_eq : smoothPart y a = ∏ p ∈ a.primeFactors.filter (· ≤ y), p ^ (a.factorization p) := by
    rw [smoothPart]
    refine (Finset.prod_subset_one_on_sdiff (s₁ := a.primeFactors.filter (· ≤ y)) ?_ ?_ fun _ _ ↦ rfl).symm
    · intro p hp
      rw [Finset.mem_filter] at hp
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le hp.2, Nat.prime_of_mem_primeFactors hp.1⟩
    · intro p hp
      rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range] at hp
      have hnot : p ∉ a.primeFactors := by
        intro hmem
        exact hp.2 (Finset.mem_filter.mpr ⟨hmem, Nat.lt_succ_iff.mp hp.1.1⟩)
      have h0 : a.factorization p = 0 := by
        rw [← Finsupp.notMem_support_iff]
        simpa [Nat.support_factorization] using hnot
      simp [h0]
  rw [hsub_eq]
  conv_rhs => rw [hfac]
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)

private lemma smoothPart_primeFactors_le {y a p : ℕ} (hp : p ∈ (smoothPart y a).primeFactors) :
    p ≤ y := by
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hdvd := Nat.dvd_of_mem_primeFactors hp
  rw [smoothPart] at hdvd
  obtain ⟨q, hq, hq_dvd⟩ := hpp.prime.exists_mem_finset_dvd hdvd
  have hq_mem := Finset.mem_filter.mp hq
  have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hpp hq_mem.2).mp (hpp.dvd_of_dvd_pow hq_dvd)
  subst hpq
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hq_mem.1)

private lemma smoothPart_factorization_eq {y a p : ℕ} (ha : a ≠ 0) (hp : Nat.Prime p) (hpy : p ≤ y) :
    (smoothPart y a).factorization p = a.factorization p := by
  have hdvd_s : smoothPart y a ∣ a := smoothPart_dvd ha
  have hle : (smoothPart y a).factorization p ≤ a.factorization p :=
    (Nat.factorization_le_iff_dvd (smoothPart_pos y a).ne' ha).mpr hdvd_s p
  have hpow_dvd : p ^ (a.factorization p) ∣ smoothPart y a := by
    rw [smoothPart]
    exact Finset.dvd_prod_of_mem (fun q ↦ q ^ (a.factorization q))
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hpy), hp⟩)
  have hge : a.factorization p ≤ (smoothPart y a).factorization p :=
    (hp.pow_dvd_iff_le_factorization (smoothPart_pos y a).ne').mp hpow_dvd
  omega

private lemma coprime_div_smoothPart_primorial {y a : ℕ} (ha : a ≠ 0) :
    Nat.Coprime (a / smoothPart y a) (primorial y) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hp, hpgcd⟩ := Nat.exists_prime_and_dvd hne
  have hp1 : p ∣ a / smoothPart y a := dvd_trans hpgcd (Nat.gcd_dvd_left _ _)
  have hp2 : p ∣ primorial y := dvd_trans hpgcd (Nat.gcd_dvd_right _ _)
  have hp_mem : p ∈ (primorial y).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, hp2, (primorial_pos y).ne'⟩
  rw [primeFactors_primorial] at hp_mem
  have hpy : p ≤ y := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hp_mem).1)
  have hpow : p ^ (a.factorization p) ∣ smoothPart y a := by
    rw [smoothPart]
    exact Finset.dvd_prod_of_mem (fun q ↦ q ^ (a.factorization q))
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hpy), hp⟩)
  have hsucc : p ^ (a.factorization p + 1) ∣ a := by
    have h1 : p ^ (a.factorization p + 1) ∣ smoothPart y a * (a / smoothPart y a) := by
      rw [pow_succ]
      exact Nat.mul_dvd_mul hpow hp1
    rwa [Nat.mul_div_cancel' (smoothPart_dvd ha)] at h1
  have hle : a.factorization p + 1 ≤ a.factorization p :=
    (hp.pow_dvd_iff_le_factorization ha).mp hsucc
  omega

private lemma roughRecipSum_div_smoothPart {y a : ℕ} (ha : a ≠ 0) :
    roughRecipSum y (a / smoothPart y a) = roughRecipSum y a := by
  unfold roughRecipSum
  congr 1
  ext p
  simp only [Finset.mem_filter, Nat.mem_primeFactors]
  have hs_dvd : smoothPart y a ∣ a := smoothPart_dvd ha
  have hs_pos : 0 < smoothPart y a := smoothPart_pos y a
  have hmul : smoothPart y a * (a / smoothPart y a) = a := Nat.mul_div_cancel' hs_dvd
  have hr_ne : a / smoothPart y a ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hmul
    exact ha hmul.symm
  constructor
  · rintro ⟨⟨hp, hdvd, _⟩, hpy⟩
    exact ⟨⟨hp, dvd_trans hdvd (Nat.div_dvd_of_dvd hs_dvd), ha⟩, hpy⟩
  · rintro ⟨⟨hp, hdvd, _⟩, hpy⟩
    refine ⟨⟨hp, ?_, hr_ne⟩, hpy⟩
    rw [← hmul] at hdvd
    rcases hp.dvd_mul.mp hdvd with hps | hpr
    · have hle : p ≤ y :=
        smoothPart_primeFactors_le (Nat.mem_primeFactors.mpr ⟨hp, hps, hs_pos.ne'⟩)
      omega
    · exact hpr

private lemma sum_rpow_smoothList_eq (L : List ℕ) (hL_nd : L.Nodup)
    (hL_prime : ∀ p ∈ L, Nat.Prime p) (K : ℕ) (e : ℝ) :
    ∑ s ∈ smoothList L K, (s : ℝ) ^ e =
      (L.map fun p : ℕ ↦ ∑ k ∈ Finset.range K, ((p : ℝ) ^ e) ^ k).prod := by
  induction L with
  | nil => simp [smoothList]
  | cons p L ih =>
    rw [List.nodup_cons] at hL_nd
    rcases hL_nd with ⟨hpL, hL_nd'⟩
    have hp : Nat.Prime p := hL_prime p (List.mem_cons_self ..)
    have hL' : ∀ q ∈ L, Nat.Prime q := fun q hq ↦ hL_prime q (List.mem_cons_of_mem _ hq)
    rw [smoothList, Finset.sum_image (smoothList_cons_inj hL' hp hpL K), Finset.sum_product,
      List.map_cons, List.prod_cons, ← ih hL_nd' hL']
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [Nat.cast_mul, Nat.cast_pow, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast ((p : ℝ) ^ e) k, ← Real.rpow_natCast (p : ℝ) k,
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity), mul_comm (k : ℝ) e]

private lemma harmonic_sum_Icc_le_log (y : ℕ) (hy : 1 ≤ y) :
    ∑ n ∈ Finset.Icc 2 y, (1 : ℝ) / (n : ℝ) ≤ Real.log (y : ℝ) := by
  by_cases hy1 : y = 1
  · subst hy1
    simp
  · have hrew : Finset.Icc 2 y = (Finset.range (y - 1)).image (fun k ↦ k + 2) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨n - 2, by omega, by omega⟩
      · rintro ⟨k, hk, rfl⟩
        exact ⟨by omega, by omega⟩
    rw [hrew, Finset.sum_image (fun a _ b _ hab ↦ by omega)]
    let f : ℕ → ℝ := fun k ↦ Real.log ((k + 1 : ℕ) : ℝ)
    have hstep : ∑ k ∈ Finset.range (y - 1), (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ≤
        ∑ k ∈ Finset.range (y - 1), (f (k + 1) - f k) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hk2 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
      have h1 : 1 - 1 / ((k + 2 : ℕ) : ℝ) ≤ Real.exp (-(1 / ((k + 2 : ℕ) : ℝ))) := by
        linarith [Real.add_one_le_exp (-(1 / ((k + 2 : ℕ) : ℝ)))]
      have hratio : 1 - 1 / ((k + 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) := by
        push_cast
        field_simp
        ring
      rw [hratio] at h1
      have hlog := Real.log_le_log (div_pos hk1 hk2) h1
      rw [Real.log_div hk1.ne' hk2.ne', Real.log_exp] at hlog
      simp only [f]
      have hcast : ((k + 1 + 1 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) := by norm_cast
      rw [hcast]
      linarith
    have htele : ∑ k ∈ Finset.range (y - 1), (f (k + 1) - f k) = f (y - 1) - f 0 :=
      Finset.sum_range_sub f (y - 1)
    have hf0 : f 0 = 0 := by simp [f]
    have hfy : f (y - 1) = Real.log (y : ℝ) := by
      simp only [f]
      congr 1
      have : y - 1 + 1 = y := by omega
      exact_mod_cast this
    linarith

private lemma card_smoothPart_gt_le {y M Z : ℕ} (hy : 2 ≤ y) (hZ : 1 ≤ Z) :
    (((Finset.Icc 1 M).filter fun a : ℕ ↦ Z < smoothPart y a).card : ℝ) ≤
      (M : ℝ) * ((Z : ℝ) ^ (-(Real.log (3 / 2) / Real.log (y : ℝ)))) * (4 * (y : ℝ) ^ 3) := by
  let L := primesList y
  let K := Nat.log 2 M + 1
  have hL_nd : L.Nodup := primesList_nodup y
  have hL_prime : ∀ p ∈ L, Nat.Prime p := fun p hp ↦ (mem_primesList.mp hp).2
  set α : ℝ := Real.log (3 / 2) / Real.log (y : ℝ)
  have hlogy_pos : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < y))
  have hlog32_pos : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
  have hα_pos : 0 < α := div_pos hlog32_pos hlogy_pos
  let Bad := (Finset.Icc 1 M).filter fun a : ℕ ↦ Z < smoothPart y a
  let S_hi := (smoothList L K).filter (Z < ·)
  have hmaps : ∀ a ∈ Bad, smoothPart y a ∈ S_hi := by
    intro a ha
    rw [Finset.mem_filter, Finset.mem_Icc] at ha
    rw [Finset.mem_filter]
    refine ⟨mem_smoothList_of_primeFactors_subset hL_nd hL_prime (smoothPart_pos y a) ?_ ?_, ha.2⟩
    · intro q hq
      exact mem_primesList.mpr ⟨smoothPart_primeFactors_le hq, Nat.prime_of_mem_primeFactors hq⟩
    · intro p hp
      have hpp := hL_prime p hp
      have hle_a : smoothPart y a ≤ a := Nat.le_of_dvd (by omega) (smoothPart_dvd (by omega))
      have hpow : 2 ^ ((smoothPart y a).factorization p) ≤ M := by
        calc 2 ^ ((smoothPart y a).factorization p)
            ≤ p ^ ((smoothPart y a).factorization p) := Nat.pow_le_pow_left hpp.two_le _
          _ ≤ smoothPart y a := Nat.le_of_dvd (smoothPart_pos y a) (Nat.ordProj_dvd _ p)
          _ ≤ a := hle_a
          _ ≤ M := ha.1.2
      exact Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by norm_num) hpow)
  have hcard_sum : (Bad.card : ℝ) ≤ ∑ s ∈ S_hi, (M : ℝ) / (s : ℝ) := by
    have hnat : Bad.card ≤ ∑ s ∈ S_hi, (Bad.filter fun a ↦ smoothPart y a = s).card := by
      have := Finset.card_eq_sum_card_fiberwise hmaps
      exact le_of_eq this
    calc (Bad.card : ℝ)
        ≤ ∑ s ∈ S_hi, ((Bad.filter fun a ↦ smoothPart y a = s).card : ℝ) := by exact_mod_cast hnat
      _ ≤ ∑ s ∈ S_hi, (M : ℝ) / (s : ℝ) := by
          refine Finset.sum_le_sum fun s hs ↦ ?_
          have hs_pos : 0 < s := smoothList_pos hL_prime K s (Finset.mem_filter.mp hs).1
          have hsub_fib : Bad.filter (fun a ↦ smoothPart y a = s) ⊆ (Finset.Icc 1 M).filter (s ∣ ·) := by
            intro a ha
            rw [Finset.mem_filter] at ha
            have ha1 := (Finset.mem_filter.mp ha.1).1
            have ha_pos : 1 ≤ a := (Finset.mem_Icc.mp ha1).1
            rw [Finset.mem_filter]
            exact ⟨ha1, ha.2 ▸ smoothPart_dvd (by omega)⟩
          have hle1 : (Bad.filter fun a ↦ smoothPart y a = s).card ≤ M / s :=
            le_trans (Finset.card_le_card hsub_fib) (card_multiples_Icc_le M s hs_pos)
          exact le_trans (Nat.cast_le.mpr hle1) Nat.cast_div_le
  have hZ_pos : (0 : ℝ) < (Z : ℝ) := by exact_mod_cast (by omega : 0 < Z)
  have hrankin : ∑ s ∈ S_hi, (M : ℝ) / (s : ℝ) ≤
      (M : ℝ) * (Z : ℝ) ^ (-α) * ∑ s ∈ smoothList L K, (s : ℝ) ^ (α - 1) := by
    have h1 : ∑ s ∈ S_hi, (M : ℝ) / (s : ℝ) ≤
        ∑ s ∈ S_hi, (M : ℝ) * (Z : ℝ) ^ (-α) * (s : ℝ) ^ (α - 1) := by
      refine Finset.sum_le_sum fun s hs ↦ ?_
      have hsZ : Z < s := (Finset.mem_filter.mp hs).2
      have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
      have hZs : (Z : ℝ) ^ α ≤ (s : ℝ) ^ α :=
        Real.rpow_le_rpow hZ_pos.le (by exact_mod_cast le_of_lt hsZ) hα_pos.le
      have hpow_eq : (s : ℝ) ^ (α - 1) = (s : ℝ) ^ α / (s : ℝ) := by
        rw [Real.rpow_sub hs_pos, Real.rpow_one]
      have hZ_inv : (Z : ℝ) ^ (-α) * (Z : ℝ) ^ α = 1 := by
        rw [← Real.rpow_add hZ_pos, neg_add_cancel, Real.rpow_zero]
      have hbound : 1 / (s : ℝ) ≤ (Z : ℝ) ^ (-α) * (s : ℝ) ^ (α - 1) := by
        rw [hpow_eq]
        calc 1 / (s : ℝ) = ((Z : ℝ) ^ (-α) * (Z : ℝ) ^ α) / (s : ℝ) := by rw [hZ_inv]
          _ ≤ ((Z : ℝ) ^ (-α) * (s : ℝ) ^ α) / (s : ℝ) := by gcongr
          _ = (Z : ℝ) ^ (-α) * ((s : ℝ) ^ α / (s : ℝ)) := by ring
      calc (M : ℝ) / (s : ℝ) = (M : ℝ) * (1 / (s : ℝ)) := by ring
        _ ≤ (M : ℝ) * ((Z : ℝ) ^ (-α) * (s : ℝ) ^ (α - 1)) :=
            mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg M)
        _ = (M : ℝ) * (Z : ℝ) ^ (-α) * (s : ℝ) ^ (α - 1) := by ring
    have h2 : ∑ s ∈ S_hi, (M : ℝ) * (Z : ℝ) ^ (-α) * (s : ℝ) ^ (α - 1) ≤
        ∑ s ∈ smoothList L K, (M : ℝ) * (Z : ℝ) ^ (-α) * (s : ℝ) ^ (α - 1) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun s _ _ ↦ by positivity
    conv_rhs at h2 => rw [← Finset.mul_sum]
    exact le_trans h1 h2
  have hprod_bound : ∑ s ∈ smoothList L K, (s : ℝ) ^ (α - 1) ≤ 4 * (y : ℝ) ^ 3 := by
    rw [sum_rpow_smoothList_eq L hL_nd hL_prime K (α - 1)]
    have hfac_bound : ∀ p ∈ L,
        ∑ k ∈ Finset.range K, ((p : ℝ) ^ (α - 1)) ^ k ≤
          if p = 2 then 4 else Real.exp (3 / (p : ℝ)) := by
      intro p hp
      have hpp := hL_prime p hp
      have hpy : p ≤ y := (mem_primesList.mp hp).1
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
      have hp_α : (p : ℝ) ^ α ≤ 3 / 2 := by
        rw [Real.rpow_def_of_pos hp_pos]
        have hlogp : Real.log (p : ℝ) ≤ Real.log (y : ℝ) :=
          Real.log_le_log hp_pos (by exact_mod_cast hpy)
        have hmul : Real.log (p : ℝ) * α ≤ Real.log (3 / 2) := by
          dsimp only [α]
          calc Real.log (p : ℝ) * (Real.log (3 / 2) / Real.log (y : ℝ))
              ≤ Real.log (y : ℝ) * (Real.log (3 / 2) / Real.log (y : ℝ)) :=
                mul_le_mul_of_nonneg_right hlogp (div_nonneg hlog32_pos.le hlogy_pos.le)
            _ = Real.log (3 / 2) := mul_div_cancel₀ _ hlogy_pos.ne'
        calc Real.exp (Real.log (p : ℝ) * α) ≤ Real.exp (Real.log (3 / 2)) :=
              Real.exp_le_exp.mpr hmul
          _ = 3 / 2 := Real.exp_log (by norm_num)
      set r : ℝ := (p : ℝ) ^ (α - 1)
      have hr_eq : r = (p : ℝ) ^ α / (p : ℝ) := by
        dsimp only [r]
        rw [Real.rpow_sub hp_pos, Real.rpow_one]
      have hr_le : r ≤ (3 / 2 : ℝ) / (p : ℝ) := by
        rw [hr_eq]
        exact div_le_div_of_nonneg_right hp_α hp_pos.le
      have hr0 : 0 ≤ r := by positivity
      have hr_lt1 : r < 1 := by
        have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
        have : (3 / 2 : ℝ) / (p : ℝ) ≤ 3 / 4 := by
          rw [div_le_iff₀ hp_pos]
          linarith
        linarith
      have hgeom : ∑ k ∈ Finset.range K, r ^ k ≤ 1 / (1 - r) := by
        have h1mr : 0 < 1 - r := by linarith
        rw [le_div_iff₀ h1mr]
        have h := geom_sum_mul_neg r K
        have hrK : 0 ≤ r ^ K := pow_nonneg hr0 K
        linarith
      split_ifs with hp2
      · subst hp2
        have hr34 : r ≤ 3 / 4 := by
          have : (3 / 2 : ℝ) / ((2 : ℕ) : ℝ) = 3 / 4 := by norm_num
          linarith
        have h1mr : (1 : ℝ) / 4 ≤ 1 - r := by linarith
        refine le_trans hgeom ?_
        rw [div_le_iff₀ (by linarith)]
        linarith
      · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
          have : 3 ≤ p := by
            have := hpp.two_le
            omega
          exact_mod_cast this
        have hr12 : r ≤ 1 / 2 := by
          have : (3 / 2 : ℝ) / (p : ℝ) ≤ 1 / 2 := by
            rw [div_le_iff₀ hp_pos]
            linarith
          linarith
        have hinv : 1 / (1 - r) ≤ 1 + 2 * r := by
          rw [div_le_iff₀ (by linarith)]
          nlinarith
        have h2r : 2 * r ≤ 3 / (p : ℝ) := by
          have : 2 * ((3 / 2 : ℝ) / (p : ℝ)) = 3 / (p : ℝ) := by ring
          linarith
        calc ∑ k ∈ Finset.range K, r ^ k ≤ 1 / (1 - r) := hgeom
          _ ≤ 1 + 2 * r := hinv
          _ ≤ 1 + 3 / (p : ℝ) := by linarith
          _ ≤ Real.exp (3 / (p : ℝ)) := by linarith [Real.add_one_le_exp (3 / (p : ℝ))]
    have hprod_le_if :
        (L.map fun p : ℕ ↦ ∑ k ∈ Finset.range K, ((p : ℝ) ^ (α - 1)) ^ k).prod ≤
          (L.map fun p : ℕ ↦ if p = 2 then (4 : ℝ) else Real.exp (3 / (p : ℝ))).prod := by
      have haux : ∀ l : List ℕ, (∀ p ∈ l, p ∈ L) →
          (l.map fun p : ℕ ↦ ∑ k ∈ Finset.range K, ((p : ℝ) ^ (α - 1)) ^ k).prod ≤
            (l.map fun p : ℕ ↦ if p = 2 then (4 : ℝ) else Real.exp (3 / (p : ℝ))).prod := by
        intro l hl
        induction l with
        | nil => simp
        | cons q l' ihl =>
          simp only [List.map_cons, List.prod_cons]
          have hq := hfac_bound q (hl q (List.mem_cons_self ..))
          have hnn1 : 0 ≤ ∑ k ∈ Finset.range K, ((q : ℝ) ^ (α - 1)) ^ k :=
            Finset.sum_nonneg fun _ _ ↦ by positivity
          have hnn2 : 0 ≤ (l'.map fun p : ℕ ↦ ∑ k ∈ Finset.range K, ((p : ℝ) ^ (α - 1)) ^ k).prod :=
            List.prod_nonneg fun x hx ↦ by
              rcases List.mem_map.mp hx with ⟨p, _, rfl⟩
              exact Finset.sum_nonneg fun _ _ ↦ by positivity
          have hnn3 : 0 ≤ (if q = 2 then (4 : ℝ) else Real.exp (3 / (q : ℝ))) := by
            split_ifs <;> positivity
          exact mul_le_mul hq (ihl fun r hr ↦ hl r (List.mem_cons_of_mem _ hr)) hnn2 hnn3
      exact haux L fun _ h ↦ h
    refine le_trans hprod_le_if ?_
    have h2_mem : 2 ∈ (Finset.range (y + 1)).filter Nat.Prime :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩
    have htoFinset : (L.map fun p : ℕ ↦ if p = 2 then (4 : ℝ) else Real.exp (3 / (p : ℝ))).prod =
        ∏ p ∈ (Finset.range (y + 1)).filter Nat.Prime,
          if p = 2 then (4 : ℝ) else Real.exp (3 / (p : ℝ)) := by
      simp only [L, primesList]
      exact Finset.prod_map_toList _ _
    rw [htoFinset, ← Finset.mul_prod_erase _ _ h2_mem]
    simp only [↓reduceIte]
    have herase : ∏ p ∈ ((Finset.range (y + 1)).filter Nat.Prime).erase 2,
          (if p = 2 then (4 : ℝ) else Real.exp (3 / (p : ℝ))) =
        ∏ p ∈ ((Finset.range (y + 1)).filter Nat.Prime).erase 2, Real.exp (3 / (p : ℝ)) := by
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      have hne : p ≠ 2 := (Finset.mem_erase.mp hp).1
      simp [hne]
    rw [herase, ← Real.exp_sum]
    have hsub_Icc : ((Finset.range (y + 1)).filter Nat.Prime).erase 2 ⊆ Finset.Icc 2 y := by
      intro p hp
      have hp' := Finset.mem_filter.mp (Finset.mem_erase.mp hp).2
      rw [Finset.mem_Icc]
      exact ⟨hp'.2.two_le, Nat.lt_succ_iff.mp (Finset.mem_range.mp hp'.1)⟩
    have hsum_le : ∑ p ∈ ((Finset.range (y + 1)).filter Nat.Prime).erase 2, (3 : ℝ) / (p : ℝ) ≤
        3 * Real.log (y : ℝ) := by
      have h1 : ∑ p ∈ ((Finset.range (y + 1)).filter Nat.Prime).erase 2, (3 : ℝ) / (p : ℝ) ≤
          ∑ n ∈ Finset.Icc 2 y, (3 : ℝ) / (n : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_Icc fun _ _ _ ↦ by positivity
      have h2 : ∑ n ∈ Finset.Icc 2 y, (3 : ℝ) / (n : ℝ) =
          3 * ∑ n ∈ Finset.Icc 2 y, (1 : ℝ) / (n : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ by ring
      linarith [harmonic_sum_Icc_le_log y (by omega)]
    have hexp_le : Real.exp (∑ p ∈ ((Finset.range (y + 1)).filter Nat.Prime).erase 2, (3 : ℝ) / (p : ℝ)) ≤
        (y : ℝ) ^ 3 := by
      calc Real.exp (∑ p ∈ ((Finset.range (y + 1)).filter Nat.Prime).erase 2, (3 : ℝ) / (p : ℝ))
          ≤ Real.exp (3 * Real.log (y : ℝ)) := Real.exp_le_exp.mpr hsum_le
        _ = (y : ℝ) ^ 3 := by
            rw [show (3 : ℝ) * Real.log (y : ℝ) = ((3 : ℕ) : ℝ) * Real.log (y : ℝ) by norm_num,
              Real.exp_nat_mul, Real.exp_log (by exact_mod_cast (by omega : 0 < y))]
    linarith
  exact le_trans hcard_sum (le_trans hrankin (mul_le_mul_of_nonneg_left hprod_bound (by positivity)))

/-! ### Main Dai–Chen quantitative upper bound -/

private lemma card_primeFactors_le_log2 {r N : ℕ} (hr1 : 1 ≤ r) (hrN : r ≤ N) :
    r.primeFactors.card ≤ Nat.log 2 N := by
  have hprod_dvd : (∏ p ∈ r.primeFactors, p) ∣ r := by
    rw [prod_primes_dvd_iff fun p hp ↦ Nat.prime_of_mem_primeFactors hp]
    intro p hp
    exact Nat.dvd_of_mem_primeFactors hp
  have hpow_le : 2 ^ r.primeFactors.card ≤ N := by
    calc 2 ^ r.primeFactors.card = ∏ _p ∈ r.primeFactors, 2 := by simp
      _ ≤ ∏ p ∈ r.primeFactors, p := Finset.prod_le_prod fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ r := Nat.le_of_dvd (by omega) hprod_dvd
      _ ≤ N := hrN
  exact Nat.le_log_of_pow_le (by norm_num) hpow_le

private lemma gcd_mul_of_coprime_cross {s1 r1 s2 r2 : ℕ}
    (h1 : Nat.Coprime s1 r2) (h2 : Nat.Coprime r1 s2) (h3 : Nat.Coprime r1 r2) :
    Nat.gcd (s1 * r1) (s2 * r2) = Nat.gcd s1 s2 := by
  have hr1 : Nat.Coprime r1 (s2 * r2) := h2.mul_right h3
  calc Nat.gcd (s1 * r1) (s2 * r2) = Nat.gcd (r1 * s1) (s2 * r2) := by rw [mul_comm s1 r1]
    _ = Nat.gcd s1 (s2 * r2) := hr1.gcd_mul_left_cancel s1
    _ = Nat.gcd s1 (r2 * s2) := by rw [mul_comm s2 r2]
    _ = Nat.gcd s1 s2 := h1.symm.gcd_mul_left_cancel_right s2

private lemma coprime_of_primeFactors_le_and_coprime_primorial {y s r : ℕ}
    (hs_pos : 0 < s) (hs : ∀ p ∈ s.primeFactors, p ≤ y) (hr : Nat.Coprime r (primorial y)) :
    Nat.Coprime s r := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
  have hps : p ∣ s := dvd_trans hpdvd (Nat.gcd_dvd_left s r)
  have hpr : p ∣ r := dvd_trans hpdvd (Nat.gcd_dvd_right s r)
  have hpy : p ≤ y := hs p (Nat.mem_primeFactors.mpr ⟨hp, hps, hs_pos.ne'⟩)
  have hpQ : p ∣ primorial y := by
    rw [primorial]
    exact Finset.dvd_prod_of_mem (fun q ↦ q)
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hpy), hp⟩)
  have h1 : p ∣ Nat.gcd r (primorial y) := Nat.dvd_gcd hpr hpQ
  rw [hr.gcd_eq_one] at h1
  exact hp.not_dvd_one h1

private lemma getElem_sort_mem (R : Finset ℕ) (idx : ℕ) (hidx : idx < R.card) :
    (R.sort (· ≤ ·))[idx]'(by rwa [Finset.length_sort]) ∈ R :=
  (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)

private lemma card_filter_le_getElem_sort (R : Finset ℕ) (idx : ℕ) (hidx : idx < R.card) :
    idx + 1 ≤
      (R.filter (· ≤ (R.sort (· ≤ ·))[idx]'(by rwa [Finset.length_sort]))).card := by
  set L := R.sort (· ≤ ·)
  have hlen : L.length = R.card := Finset.length_sort _
  have hpair : L.Pairwise (· ≤ ·) := Finset.pairwise_sort R (· ≤ ·)
  have hnd : L.Nodup := R.sort_nodup (· ≤ ·)
  let rStar := L[idx]'(by omega)
  let f : ℕ → ℕ := fun i ↦ if h : i < L.length then L[i]'h else 0
  have hmaps : ∀ i ∈ Finset.range (idx + 1), f i ∈ R.filter (· ≤ rStar) := by
    intro i hi
    have hi' : i < idx + 1 := Finset.mem_range.mp hi
    have hiL : i < L.length := by omega
    simp only [f, hiL, ↓reduceDIte]
    rw [Finset.mem_filter]
    refine ⟨(Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _), ?_⟩
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi') with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hpair i idx hiL (by omega) hlt
  have hinj : Set.InjOn f (Finset.range (idx + 1) : Set ℕ) := by
    intro i hi j hj hij
    have hi' : i < idx + 1 := Finset.mem_range.mp hi
    have hj' : j < idx + 1 := Finset.mem_range.mp hj
    have hiL : i < L.length := by omega
    have hjL : j < L.length := by omega
    simp only [f, hiL, hjL, ↓reduceDIte] at hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact List.pairwise_iff_getElem.mp hnd i j hiL hjL hlt hij
    · exact List.pairwise_iff_getElem.mp hnd j i hjL hiL hgt hij.symm
  have hcard := Finset.card_le_card_of_injOn f hmaps hinj
  simpa using hcard

private lemma card_filter_ge_getElem_sort (R : Finset ℕ) (idx : ℕ) (hidx : idx < R.card) :
    R.card - idx ≤
      (R.filter ((R.sort (· ≤ ·))[idx]'(by rwa [Finset.length_sort]) ≤ ·)).card := by
  set L := R.sort (· ≤ ·)
  have hlen : L.length = R.card := Finset.length_sort _
  have hpair : L.Pairwise (· ≤ ·) := Finset.pairwise_sort R (· ≤ ·)
  have hnd : L.Nodup := R.sort_nodup (· ≤ ·)
  let rStar := L[idx]'(by omega)
  let f : ℕ → ℕ := fun j ↦ if h : idx + j < L.length then L[idx + j]'h else 0
  have hmaps : ∀ j ∈ Finset.range (R.card - idx), f j ∈ R.filter (rStar ≤ ·) := by
    intro j hj
    have hj' : j < R.card - idx := Finset.mem_range.mp hj
    have hjL : idx + j < L.length := by omega
    simp only [f, hjL, ↓reduceDIte]
    rw [Finset.mem_filter]
    refine ⟨(Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _), ?_⟩
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · simp [rStar]
    · exact List.pairwise_iff_getElem.mp hpair idx (idx + j) (by omega) hjL (by omega)
  have hinj : Set.InjOn f (Finset.range (R.card - idx) : Set ℕ) := by
    intro j1 hj1 j2 hj2 hjj
    have hj1' : j1 < R.card - idx := Finset.mem_range.mp hj1
    have hj2' : j2 < R.card - idx := Finset.mem_range.mp hj2
    have hL1 : idx + j1 < L.length := by omega
    have hL2 : idx + j2 < L.length := by omega
    simp only [f, hL1, hL2, ↓reduceDIte] at hjj
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact List.pairwise_iff_getElem.mp hnd (idx + j1) (idx + j2) hL1 hL2 (by omega) hjj
    · exact List.pairwise_iff_getElem.mp hnd (idx + j2) (idx + j1) hL2 hL1 (by omega) hjj.symm
  have hcard := Finset.card_le_card_of_injOn f hmaps hinj
  simpa using hcard

private lemma card_s3_bound_of_params
    {N y M Z : ℕ} {δ : ℝ}
    (hN : 2 ≤ N) (hy : 2 ≤ y) (hδ : 0 ≤ δ)
    (A3 : Finset ℕ) (hsubN : A3 ⊆ Finset.Icc 1 N) (hsubM : ∀ a ∈ A3, a ≤ M)
    (hW : ∀ a ∈ A3, roughRecipSum y a ≤ δ) (hS : ∀ a ∈ A3, smoothPart y a ≤ Z)
    (hlcm : ∀ a ∈ A3, ∀ b ∈ A3, Nat.lcm a b ≤ N) :
    (A3.card : ℝ) ≤
      √(9 / 8 * (N : ℝ)) + δ * (M : ℝ) +
      (Z : ℝ) * (((Nat.log 2 N : ℝ) + 1) * (primorial y : ℝ)) := by
  classical
  set Q := primorial y
  have hQ_pos : 0 < Q := primorial_pos y
  set L := primesList y
  have hL_nd : L.Nodup := primesList_nodup y
  have hL_prime : ∀ p ∈ L, Nat.Prime p := fun p hp ↦ (mem_primesList.mp hp).2
  set K := Nat.log 2 Z + 1
  set Py : ℝ := (Nat.totient Q : ℝ) / (Q : ℝ)
  have hPy_eq : Py = (L.map fun p : ℕ ↦ 1 - 1 / (p : ℝ)).prod := by
    dsimp only [Py, Q, L]
    rw [← primesList_prod y]
    exact totient_prod_primes_div (primesList y) hL_nd hL_prime
  have hPy_nn : 0 ≤ Py := by positivity
  have h2L : 2 ∈ L := mem_primesList.mpr ⟨hy, Nat.prime_two⟩
  have hCL : primeConst L = 3 / (2 * √2) := by
    unfold primeConst
    simp [h2L]
  let S_Z : Finset ℕ := (smoothList L K).filter (· ≤ Z)
  have hSZ_maps : ∀ a ∈ A3, smoothPart y a ∈ S_Z := by
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (hsubN ha)).1
    have haS : smoothPart y a ≤ Z := hS a ha
    rw [Finset.mem_filter]
    refine ⟨mem_smoothList_of_primeFactors_subset hL_nd hL_prime (smoothPart_pos y a) ?_ ?_, haS⟩
    · intro q hq
      exact mem_primesList.mpr ⟨smoothPart_primeFactors_le hq, Nat.prime_of_mem_primeFactors hq⟩
    · intro p hp
      have hpp := hL_prime p hp
      have hpow : 2 ^ ((smoothPart y a).factorization p) ≤ Z := by
        calc 2 ^ ((smoothPart y a).factorization p)
            ≤ p ^ ((smoothPart y a).factorization p) := Nat.pow_le_pow_left hpp.two_le _
          _ ≤ smoothPart y a := Nat.le_of_dvd (smoothPart_pos y a) (Nat.ordProj_dvd _ p)
          _ ≤ Z := haS
      exact Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by norm_num) hpow)
  let R : ℕ → Finset ℕ := fun s ↦ (A3.filter fun a ↦ smoothPart y a = s).image (· / s)
  have hR_card : ∀ s ∈ S_Z, (R s).card = (A3.filter fun a ↦ smoothPart y a = s).card := by
    intro s _
    refine Finset.card_image_of_injOn fun a ha b hb hab ↦ ?_
    have ha' := Finset.mem_filter.mp ha
    have hb' := Finset.mem_filter.mp hb
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (hsubN ha'.1)).1
    have hb1 : 1 ≤ b := (Finset.mem_Icc.mp (hsubN hb'.1)).1
    have hsa : s ∣ a := ha'.2 ▸ smoothPart_dvd (by omega)
    have hsb : s ∣ b := hb'.2 ▸ smoothPart_dvd (by omega)
    calc a = s * (a / s) := (Nat.mul_div_cancel' hsa).symm
      _ = s * (b / s) := by rw [hab]
      _ = b := Nat.mul_div_cancel' hsb
  have hR_prop : ∀ s ∈ S_Z, ∀ r ∈ R s,
      1 ≤ r ∧ s * r ∈ A3 ∧ s * r ≤ M ∧ s * r ≤ N ∧
      Nat.Coprime r Q ∧ roughRecipSum y r ≤ δ := by
    intro s hs r hr
    rcases Finset.mem_image.mp hr with ⟨a, ha, rfl⟩
    have ha' := Finset.mem_filter.mp ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (hsubN ha'.1)).1
    have haN : a ≤ N := (Finset.mem_Icc.mp (hsubN ha'.1)).2
    have haM : a ≤ M := hsubM a ha'.1
    have hs_dvd : s ∣ a := ha'.2 ▸ smoothPart_dvd (by omega)
    have hsr : s * (a / s) = a := Nat.mul_div_cancel' hs_dvd
    have hs_pos : 0 < s := ha'.2 ▸ smoothPart_pos y a
    have hr1 : 1 ≤ a / s := Nat.div_pos (Nat.le_of_dvd (by omega) hs_dvd) hs_pos
    have hcop : Nat.Coprime (a / s) Q := ha'.2 ▸ coprime_div_smoothPart_primorial (y := y) (by omega)
    have hrW : roughRecipSum y (a / s) ≤ δ := by
      have heq : roughRecipSum y (a / s) = roughRecipSum y a :=
        ha'.2 ▸ roughRecipSum_div_smoothPart (y := y) (by omega)
      rw [heq]
      exact hW a ha'.1
    exact ⟨hr1, hsr.symm ▸ ha'.1, hsr.symm ▸ haM, hsr.symm ▸ haN, hcop, hrW⟩
  let E : ℕ → ℕ := fun s ↦
    Nat.floor (δ * Py * ((M : ℝ) / (s : ℝ)) + (Nat.log 2 N : ℝ) * (Nat.totient Q : ℝ))
  let rStar : ℕ → ℕ := fun s ↦
    if h : E s < (R s).card then
      ((R s).sort (· ≤ ·))[(R s).card - 1 - E s]'(by rw [Finset.length_sort]; omega)
    else 0
  let x : ℕ → ℝ := fun s ↦
    if s ∈ S_Z ∧ E s < (R s).card then (s : ℝ) * (rStar s : ℝ) / √(N : ℝ) else 0
  have hx_nn : ∀ s, 0 ≤ x s := by
    intro s
    simp only [x]
    split_ifs <;> positivity
  have hsqrtN_pos : (0 : ℝ) < √(N : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < N))
  have hx_pair : ∀ s1 ∈ smoothList L K, ∀ s2 ∈ smoothList L K,
      x s1 * x s2 ≤ (Nat.gcd s1 s2 : ℝ) := by
    intro s1 hs1 s2 hs2
    by_cases h1 : s1 ∈ S_Z ∧ E s1 < (R s1).card
    · by_cases h2 : s2 ∈ S_Z ∧ E s2 < (R s2).card
      · rcases h1 with ⟨hs1Z, hE1⟩
        rcases h2 with ⟨hs2Z, hE2⟩
        set r1 := rStar s1
        set r2Star := rStar s2
        have hr1_eq : r1 = ((R s1).sort (· ≤ ·))[(R s1).card - 1 - E s1]'(by rw [Finset.length_sort]; omega) := by
          simp only [r1, rStar, hE1, ↓reduceDIte]
        have hr2_eq : r2Star = ((R s2).sort (· ≤ ·))[(R s2).card - 1 - E s2]'(by rw [Finset.length_sort]; omega) := by
          simp only [r2Star, rStar, hE2, ↓reduceDIte]
        have hr1_mem : r1 ∈ R s1 := by
          rw [hr1_eq]
          exact getElem_sort_mem (R s1) ((R s1).card - 1 - E s1) (by omega)
        rcases hR_prop s1 hs1Z r1 hr1_mem with ⟨hr1_pos, ha1_mem, _, ha1_N, hr1_cop, hr1_W⟩
        have hs1_pos : 0 < s1 := smoothList_pos hL_prime K s1 hs1
        have hs2_pos : 0 < s2 := smoothList_pos hL_prime K s2 hs2
        have hr1_le_N : r1 ≤ N := le_trans (Nat.le_mul_of_pos_left r1 hs1_pos) ha1_N
        let Bad := (R s2).filter fun r2 ↦ ¬ Nat.Coprime r1 r2
        have hBad_sub : Bad ⊆ r1.primeFactors.biUnion fun p ↦ (R s2).filter (p ∣ ·) := by
          intro r2 hr2
          rw [Finset.mem_filter] at hr2
          rw [Finset.mem_biUnion]
          have hgcd_ne : Nat.gcd r1 r2 ≠ 1 := by
            intro h1'
            exact hr2.2 (Nat.coprime_iff_gcd_eq_one.mpr h1')
          obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hgcd_ne
          have hpr1 : p ∣ r1 := dvd_trans hpdvd (Nat.gcd_dvd_left r1 r2)
          have hpr2 : p ∣ r2 := dvd_trans hpdvd (Nat.gcd_dvd_right r1 r2)
          exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpr1, by omega⟩,
            Finset.mem_filter.mpr ⟨hr2.1, hpr2⟩⟩
        have hBad_card : (Bad.card : ℝ) ≤
            δ * Py * ((M : ℝ) / (s2 : ℝ)) + (Nat.log 2 N : ℝ) * (Nat.totient Q : ℝ) := by
          have h1 : Bad.card ≤ ∑ p ∈ r1.primeFactors, ((R s2).filter (p ∣ ·)).card :=
            le_trans (Finset.card_le_card hBad_sub) Finset.card_biUnion_le
          have h2 : (Bad.card : ℝ) ≤
              ∑ p ∈ r1.primeFactors, (((R s2).filter (p ∣ ·)).card : ℝ) := by exact_mod_cast h1
          have hpf_bound : ∀ p ∈ r1.primeFactors,
              (((R s2).filter (p ∣ ·)).card : ℝ) ≤
                Py * ((M : ℝ) / ((p : ℝ) * (s2 : ℝ))) + (Nat.totient Q : ℝ) := by
            intro p hp
            have hpp := Nat.prime_of_mem_primeFactors hp
            let T := (Finset.Icc 1 (M / (p * s2))).filter fun u : ℕ ↦ Nat.Coprime u Q
            have hmaps : ∀ r2 ∈ (R s2).filter (p ∣ ·), r2 / p ∈ T := by
              intro r2 hr2
              rw [Finset.mem_filter] at hr2
              rcases hR_prop s2 hs2Z r2 hr2.1 with ⟨hr2_pos, _, hr2_M, _, hr2_cop, _⟩
              rw [Finset.mem_filter, Finset.mem_Icc]
              have hpr2 : p ≤ r2 := Nat.le_of_dvd (by omega) hr2.2
              have hmul_le : p * s2 * (r2 / p) ≤ M := by
                have heq : p * s2 * (r2 / p) = s2 * (p * (r2 / p)) := by ring
                rw [heq, Nat.mul_div_cancel' hr2.2]
                exact hr2_M
              refine ⟨⟨Nat.div_pos hpr2 hpp.pos,
                (Nat.le_div_iff_mul_le (Nat.mul_pos hpp.pos hs2_pos)).mpr (by rw [mul_comm]; exact hmul_le)⟩, ?_⟩
              exact hr2_cop.coprime_dvd_left (Nat.div_dvd_of_dvd hr2.2)
            have hinj : Set.InjOn (· / p) (((R s2).filter (p ∣ ·) : Finset ℕ) : Set ℕ) := by
              intro a ha b hb hab
              dsimp only at hab
              have ha' := (Finset.mem_filter.mp ha).2
              have hb' := (Finset.mem_filter.mp hb).2
              calc a = p * (a / p) := (Nat.mul_div_cancel' ha').symm
                _ = p * (b / p) := by rw [hab]
                _ = b := Nat.mul_div_cancel' hb'
            have hcard_le : ((R s2).filter (p ∣ ·)).card ≤ T.card :=
              Finset.card_le_card_of_injOn (· / p) hmaps hinj
            have hT_le := card_coprime_Icc_le hQ_pos (M / (p * s2))
            have hdiv : ((M / (p * s2) : ℕ) : ℝ) ≤ (M : ℝ) / ((p : ℝ) * (s2 : ℝ)) := by
              have h := Nat.cast_div_le (α := ℝ) (m := M) (n := p * s2)
              simpa [Nat.cast_mul] using h
            calc (((R s2).filter (p ∣ ·)).card : ℝ)
                ≤ (T.card : ℝ) := by exact_mod_cast hcard_le
              _ ≤ Py * ((M / (p * s2) : ℕ) : ℝ) + (Nat.totient Q : ℝ) := hT_le
              _ ≤ Py * ((M : ℝ) / ((p : ℝ) * (s2 : ℝ))) + (Nat.totient Q : ℝ) := by
                  gcongr
          have hpf_eq : r1.primeFactors = r1.primeFactors.filter (y < ·) := by
            ext p
            simp only [Finset.mem_filter, iff_self_and]
            intro hp
            by_contra hle
            push Not at hle
            have hpp := Nat.prime_of_mem_primeFactors hp
            have hpr1 := Nat.dvd_of_mem_primeFactors hp
            have hpQ : p ∣ Q := by
              change p ∣ primorial y
              rw [primorial]
              exact Finset.dvd_prod_of_mem (fun q ↦ q)
                (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle), hpp⟩)
            have h1' : p ∣ Nat.gcd r1 Q := Nat.dvd_gcd hpr1 hpQ
            rw [hr1_cop.gcd_eq_one] at h1'
            exact hpp.not_dvd_one h1'
          have hsum_pf : ∑ p ∈ r1.primeFactors, (1 : ℝ) / (p : ℝ) ≤ δ := by
            have : ∑ p ∈ r1.primeFactors, (1 : ℝ) / (p : ℝ) = roughRecipSum y r1 := by
              unfold roughRecipSum
              rw [← hpf_eq]
            rw [this]
            exact hr1_W
          have hcard_pf : (r1.primeFactors.card : ℝ) ≤ (Nat.log 2 N : ℝ) := by
            exact_mod_cast card_primeFactors_le_log2 hr1_pos hr1_le_N
          calc (Bad.card : ℝ)
              ≤ ∑ p ∈ r1.primeFactors, (Py * ((M : ℝ) / ((p : ℝ) * (s2 : ℝ))) + (Nat.totient Q : ℝ)) :=
                le_trans h2 (Finset.sum_le_sum hpf_bound)
            _ = Py * ((M : ℝ) / (s2 : ℝ)) * (∑ p ∈ r1.primeFactors, (1 : ℝ) / (p : ℝ)) +
                (r1.primeFactors.card : ℝ) * (Nat.totient Q : ℝ) := by
                rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
                congr 1
                refine Finset.sum_congr rfl fun p _ ↦ by ring
            _ ≤ Py * ((M : ℝ) / (s2 : ℝ)) * δ + (Nat.log 2 N : ℝ) * (Nat.totient Q : ℝ) := by
                gcongr
            _ = δ * Py * ((M : ℝ) / (s2 : ℝ)) + (Nat.log 2 N : ℝ) * (Nat.totient Q : ℝ) := by ring
        have hBad_nat : Bad.card ≤ E s2 := Nat.le_floor hBad_card
        let Tail := (R s2).filter (r2Star ≤ ·)
        have hTail_card : E s2 + 1 ≤ Tail.card := by
          have h := card_filter_ge_getElem_sort (R s2) ((R s2).card - 1 - E s2) (by omega)
          have hsub : (R s2).card - ((R s2).card - 1 - E s2) = E s2 + 1 := by omega
          rw [hsub] at h
          simpa [Tail, hr2_eq] using h
        have hdiff_ne : (Tail \ Bad).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hemp
          have hsub : Tail ⊆ Bad := Finset.sdiff_eq_empty_iff_subset.mp hemp
          have := Finset.card_le_card hsub
          omega
        rcases hdiff_ne with ⟨r2, hr2_mem⟩
        rw [Finset.mem_sdiff] at hr2_mem
        have hr2_R : r2 ∈ R s2 := (Finset.mem_filter.mp hr2_mem.1).1
        have hr2_ge : r2Star ≤ r2 := (Finset.mem_filter.mp hr2_mem.1).2
        have hr12_cop : Nat.Coprime r1 r2 := by
          by_contra hnc
          exact hr2_mem.2 (Finset.mem_filter.mpr ⟨hr2_R, hnc⟩)
        rcases hR_prop s2 hs2Z r2 hr2_R with ⟨_, ha2_mem, _, _, hr2_cop, _⟩
        have hs1_pf : ∀ p ∈ s1.primeFactors, p ≤ y := fun p hp ↦
          (mem_primesList.mp (smoothList_primeFactors_subset hL_prime K s1 hs1 p hp)).1
        have hs2_pf : ∀ p ∈ s2.primeFactors, p ≤ y := fun p hp ↦
          (mem_primesList.mp (smoothList_primeFactors_subset hL_prime K s2 hs2 p hp)).1
        have hcop_s1_r2 : Nat.Coprime s1 r2 :=
          coprime_of_primeFactors_le_and_coprime_primorial hs1_pos hs1_pf hr2_cop
        have hcop_r1_s2 : Nat.Coprime r1 s2 :=
          (coprime_of_primeFactors_le_and_coprime_primorial hs2_pos hs2_pf hr1_cop).symm
        have hgcd_eq : Nat.gcd (s1 * r1) (s2 * r2) = Nat.gcd s1 s2 :=
          gcd_mul_of_coprime_cross hcop_s1_r2 hcop_r1_s2 hr12_cop
        have hlcm_le : Nat.lcm (s1 * r1) (s2 * r2) ≤ N := hlcm _ ha1_mem _ ha2_mem
        have hmul_nat : (s1 * r1) * (s2 * r2Star) ≤ Nat.gcd s1 s2 * N := by
          calc (s1 * r1) * (s2 * r2Star)
              ≤ (s1 * r1) * (s2 * r2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hr2_ge)
            _ = Nat.gcd (s1 * r1) (s2 * r2) * Nat.lcm (s1 * r1) (s2 * r2) :=
                (Nat.gcd_mul_lcm _ _).symm
            _ = Nat.gcd s1 s2 * Nat.lcm (s1 * r1) (s2 * r2) := by rw [hgcd_eq]
            _ ≤ Nat.gcd s1 s2 * N := Nat.mul_le_mul_left _ hlcm_le
        have hmul_r : ((s1 : ℝ) * (r1 : ℝ)) * ((s2 : ℝ) * (r2Star : ℝ)) ≤
            (Nat.gcd s1 s2 : ℝ) * (N : ℝ) := by exact_mod_cast hmul_nat
        simp only [x, hs1Z, hE1, hs2Z, hE2, and_self, ↓reduceIte]
        have hN_eq : √(N : ℝ) * √(N : ℝ) = (N : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg N)
        have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
        rw [div_mul_div_comm, hN_eq, div_le_iff₀ hN_pos]
        exact hmul_r
      · simp only [x, h2, ↓reduceIte, mul_zero]
        positivity
    · simp only [x, h1, ↓reduceIte, zero_mul]
      positivity
  have hR_bound : ∀ s ∈ S_Z, ((R s).card : ℝ) ≤
      Py * ((x s * √(N : ℝ)) / (s : ℝ)) + δ * Py * ((M : ℝ) / (s : ℝ)) +
      ((Nat.log 2 N : ℝ) + 1) * (Q : ℝ) := by
    intro s hs
    have hE_le : (E s : ℝ) ≤
        δ * Py * ((M : ℝ) / (s : ℝ)) + (Nat.log 2 N : ℝ) * (Nat.totient Q : ℝ) :=
      Nat.floor_le (by positivity)
    have htot_le : (Nat.totient Q : ℝ) ≤ (Q : ℝ) := by exact_mod_cast Nat.totient_le Q
    by_cases hE : E s < (R s).card
    · set rS := rStar s
      have hrS_eq : rS = ((R s).sort (· ≤ ·))[(R s).card - 1 - E s]'(by rw [Finset.length_sort]; omega) := by
        simp only [rS, rStar, hE, ↓reduceDIte]
      have hle_cnt : (R s).card - E s ≤ ((R s).filter (· ≤ rS)).card := by
        have h := card_filter_le_getElem_sort (R s) ((R s).card - 1 - E s) (by omega)
        have heq : (R s).card - 1 - E s + 1 = (R s).card - E s := by omega
        rw [heq] at h
        simpa [hrS_eq] using h
      have hsub_cop : (R s).filter (· ≤ rS) ⊆ (Finset.Icc 1 rS).filter fun r ↦ Nat.Coprime r Q := by
        intro r hr
        rw [Finset.mem_filter] at hr
        rcases hR_prop s hs r hr.1 with ⟨hr1, _, _, _, hcop, _⟩
        rw [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hr1, hr.2⟩, hcop⟩
      have hcop_cnt := card_coprime_Icc_le hQ_pos rS
      have hle_r : ((R s).card : ℝ) - (E s : ℝ) ≤ Py * (rS : ℝ) + (Nat.totient Q : ℝ) := by
        have hnat : (R s).card - E s ≤ ((Finset.Icc 1 rS).filter fun r ↦ Nat.Coprime r Q).card :=
          le_trans hle_cnt (Finset.card_le_card hsub_cop)
        have hcast : (((R s).card - E s : ℕ) : ℝ) = ((R s).card : ℝ) - (E s : ℝ) :=
          Nat.cast_sub (le_of_lt hE)
        rw [← hcast]
        exact le_trans (by exact_mod_cast hnat) hcop_cnt
      have hs_pos : (0 : ℝ) < (s : ℝ) := by
        exact_mod_cast smoothList_pos hL_prime K s (Finset.mem_filter.mp hs).1
      have hx_eq : (x s * √(N : ℝ)) / (s : ℝ) = (rS : ℝ) := by
        simp only [x, hs, hE, and_self, ↓reduceIte]
        have hs_ne : (s : ℝ) ≠ 0 := hs_pos.ne'
        have hN_ne : √(N : ℝ) ≠ 0 := hsqrtN_pos.ne'
        field_simp
        rfl
      rw [hx_eq]
      have hlog_nn : (0 : ℝ) ≤ (Nat.log 2 N : ℝ) := Nat.cast_nonneg _
      nlinarith
    · push Not at hE
      have hR_le_E : ((R s).card : ℝ) ≤ (E s : ℝ) := by exact_mod_cast hE
      have hlog_nn : (0 : ℝ) ≤ (Nat.log 2 N : ℝ) := Nat.cast_nonneg _
      have hQ_nn : (0 : ℝ) ≤ (Q : ℝ) := Nat.cast_nonneg Q
      have hx0 : x s = 0 := by simp [x, show ¬ (s ∈ S_Z ∧ E s < (R s).card) by omega]
      rw [hx0]
      simp only [zero_mul, zero_div, mul_zero, zero_add]
      nlinarith
  have hA3_eq : (A3.card : ℝ) = ∑ s ∈ S_Z, ((R s).card : ℝ) := by
    have hnat : A3.card = ∑ s ∈ S_Z, (R s).card := by
      rw [Finset.card_eq_sum_card_fiberwise hSZ_maps]
      exact Finset.sum_congr rfl fun s hs ↦ (hR_card s hs).symm
    exact_mod_cast hnat
  have hSZ_card : (S_Z.card : ℝ) ≤ (Z : ℝ) := by
    have hsub : S_Z ⊆ Finset.Icc 1 Z := by
      intro s hs
      rw [Finset.mem_filter] at hs
      rw [Finset.mem_Icc]
      exact ⟨smoothList_pos hL_prime K s hs.1, hs.2⟩
    have hnat : S_Z.card ≤ Z := by simpa using Finset.card_le_card hsub
    exact_mod_cast hnat
  have hmain_sum : √(N : ℝ) * (Py * ∑ s ∈ S_Z, x s / (s : ℝ)) ≤ √(9 / 8 * (N : ℝ)) := by
    have hsub : ∑ s ∈ S_Z, x s / (s : ℝ) ≤ ∑ s ∈ smoothList L K, x s / (s : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun s _ _ ↦
        div_nonneg (hx_nn s) (Nat.cast_nonneg s)
    have hmp : Py * ∑ s ∈ smoothList L K, x s / (s : ℝ) ≤ 3 / (2 * √2) := by
      rw [hPy_eq, ← hCL]
      exact multi_prime_self L hL_nd hL_prime K x hx_nn hx_pair
    have h1 : Py * ∑ s ∈ S_Z, x s / (s : ℝ) ≤ 3 / (2 * √2) :=
      le_trans (mul_le_mul_of_nonneg_left hsub hPy_nn) hmp
    have hconst : √(N : ℝ) * (3 / (2 * √2)) = √(9 / 8 * (N : ℝ)) := by
      have hsq : (3 / (2 * √2)) = √(9 / 8 : ℝ) := by
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 3 / (2 * √2))]
        congr 1
        rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      rw [hsq, ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (N : ℝ))]
      congr 1
      ring
    calc √(N : ℝ) * (Py * ∑ s ∈ S_Z, x s / (s : ℝ))
        ≤ √(N : ℝ) * (3 / (2 * √2)) := mul_le_mul_of_nonneg_left h1 hsqrtN_pos.le
      _ = √(9 / 8 * (N : ℝ)) := hconst
  have hinv_sum : Py * ∑ s ∈ S_Z, (1 : ℝ) / (s : ℝ) ≤ 1 := by
    have hsub : ∑ s ∈ S_Z, (1 : ℝ) / (s : ℝ) ≤ ∑ s ∈ smoothList L K, (1 : ℝ) / (s : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity
    have hmp : Py * ∑ s ∈ smoothList L K, (1 : ℝ) / (s : ℝ) ≤ 1 := by
      rw [hPy_eq]
      exact sum_inv_smoothList_le L hL_nd hL_prime K
    exact le_trans (mul_le_mul_of_nonneg_left hsub hPy_nn) hmp
  calc (A3.card : ℝ)
      = ∑ s ∈ S_Z, ((R s).card : ℝ) := hA3_eq
    _ ≤ ∑ s ∈ S_Z, (Py * ((x s * √(N : ℝ)) / (s : ℝ)) + δ * Py * ((M : ℝ) / (s : ℝ)) +
          ((Nat.log 2 N : ℝ) + 1) * (Q : ℝ)) := Finset.sum_le_sum hR_bound
    _ = √(N : ℝ) * (Py * ∑ s ∈ S_Z, x s / (s : ℝ)) +
        δ * (M : ℝ) * (Py * ∑ s ∈ S_Z, (1 : ℝ) / (s : ℝ)) +
        (S_Z.card : ℝ) * (((Nat.log 2 N : ℝ) + 1) * (Q : ℝ)) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
          Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        congr 1
        congr 1
        · refine Finset.sum_congr rfl fun s _ ↦ by ring
        · refine Finset.sum_congr rfl fun s _ ↦ by ring
    _ ≤ √(9 / 8 * (N : ℝ)) + δ * (M : ℝ) * 1 +
        (Z : ℝ) * (((Nat.log 2 N : ℝ) + 1) * (Q : ℝ)) := by
        gcongr
    _ = √(9 / 8 * (N : ℝ)) + δ * (M : ℝ) +
        (Z : ℝ) * (((Nat.log 2 N : ℝ) + 1) * (primorial y : ℝ)) := by ring

private lemma admissible_card_bound_of_params
    {N y M Z : ℕ} {δ : ℝ}
    (hN : 2 ≤ N) (hy : 2 ≤ y) (hZ : 1 ≤ Z) (hM : 1 ≤ M) (hδ : 0 ≤ δ)
    (A : Finset ℕ) (hsub : A ⊆ Finset.Icc 1 N)
    (hlcm : ∀ a ∈ A, ∀ b ∈ A, Nat.lcm a b ≤ N) :
    (A.card : ℝ) ≤
      √(9 / 8 * (N : ℝ)) +
      ((N : ℝ) / (M : ℝ) + 1) +
      Real.exp 1 * (M : ℝ) * Real.exp (-(y : ℝ) / 2 * δ) +
      (M : ℝ) * ((Z : ℝ) ^ (-(Real.log (3 / 2) / Real.log (y : ℝ)))) * (4 * (y : ℝ) ^ 3) +
      δ * (M : ℝ) +
      (Z : ℝ) * (((Nat.log 2 N : ℝ) + 1) * (primorial y : ℝ)) := by
  let A1 := A.filter (· ≤ M)
  let Agt := A.filter (M < ·)
  have hsplit1 : A.card = A1.card + Agt.card := by
    have hunion : A1 ∪ Agt = A := by
      ext a; simp only [A1, Agt, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro ha; rcases le_or_gt a M with h | h
        · exact Or.inl ⟨ha, h⟩
        · exact Or.inr ⟨ha, h⟩
    have hdisj : Disjoint A1 Agt := by
      rw [Finset.disjoint_left]
      intro a h1 h2
      have a1 := (Finset.mem_filter.mp h1).2
      have a2 := (Finset.mem_filter.mp h2).2
      omega
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hAgt : (Agt.card : ℝ) ≤ (N : ℝ) / (M : ℝ) + 1 := by
    have hfilt : Agt = A.filter fun a : ℕ ↦ (M : ℝ) < (a : ℝ) := by
      ext a; simp only [Agt, Finset.mem_filter, Nat.cast_lt]
    rw [hfilt]
    exact card_admissible_gt_le hsub hlcm (by exact_mod_cast (by omega : 0 < M))
  let A2 := A1.filter fun a ↦ roughRecipSum y a ≤ δ
  let AbadW := A1.filter fun a ↦ δ < roughRecipSum y a
  have hsplit2 : A1.card = A2.card + AbadW.card := by
    have hunion : A2 ∪ AbadW = A1 := by
      ext a; simp only [A2, AbadW, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro ha; rcases le_or_gt (roughRecipSum y a) δ with h | h
        · exact Or.inl ⟨ha, h⟩
        · exact Or.inr ⟨ha, h⟩
    have hdisj : Disjoint A2 AbadW := by
      rw [Finset.disjoint_left]
      intro a h1 h2
      have a1 := (Finset.mem_filter.mp h1).2
      have a2 := (Finset.mem_filter.mp h2).2
      linarith
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hAbadW : (AbadW.card : ℝ) ≤ Real.exp 1 * (M : ℝ) * Real.exp (-(y : ℝ) / 2 * δ) := by
    have hsubW : AbadW ⊆ (Finset.Icc 1 M).filter fun a : ℕ ↦ δ < roughRecipSum y a := by
      intro a ha
      rw [Finset.mem_filter] at ha
      have ha1 := Finset.mem_filter.mp ha.1
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨(Finset.mem_Icc.mp (hsub ha1.1)).1, ha1.2⟩, ha.2⟩
    exact le_trans (by exact_mod_cast Finset.card_le_card hsubW) (card_roughRecipSum_gt_le hy δ)
  let A3 := A2.filter fun a ↦ smoothPart y a ≤ Z
  let AbadS := A2.filter fun a ↦ Z < smoothPart y a
  have hsplit3 : A2.card = A3.card + AbadS.card := by
    have hunion : A3 ∪ AbadS = A2 := by
      ext a; simp only [A3, AbadS, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro ha; rcases le_or_gt (smoothPart y a) Z with h | h
        · exact Or.inl ⟨ha, h⟩
        · exact Or.inr ⟨ha, h⟩
    have hdisj : Disjoint A3 AbadS := by
      rw [Finset.disjoint_left]
      intro a h1 h2
      have a1 := (Finset.mem_filter.mp h1).2
      have a2 := (Finset.mem_filter.mp h2).2
      omega
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hAbadS : (AbadS.card : ℝ) ≤
      (M : ℝ) * ((Z : ℝ) ^ (-(Real.log (3 / 2) / Real.log (y : ℝ)))) * (4 * (y : ℝ) ^ 3) := by
    have hsubS : AbadS ⊆ (Finset.Icc 1 M).filter fun a : ℕ ↦ Z < smoothPart y a := by
      intro a ha
      rw [Finset.mem_filter] at ha
      have ha2 := Finset.mem_filter.mp ha.1
      have ha1 := Finset.mem_filter.mp ha2.1
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨(Finset.mem_Icc.mp (hsub ha1.1)).1, ha1.2⟩, ha.2⟩
    exact le_trans (by exact_mod_cast Finset.card_le_card hsubS) (card_smoothPart_gt_le hy hZ)
  have hA3_sub : A3 ⊆ A :=
    (Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
  have hA3 : (A3.card : ℝ) ≤
      √(9 / 8 * (N : ℝ)) + δ * (M : ℝ) +
      (Z : ℝ) * (((Nat.log 2 N : ℝ) + 1) * (primorial y : ℝ)) := by
    refine card_s3_bound_of_params hN hy hδ A3 (hA3_sub.trans hsub) ?_ ?_ ?_
      fun a ha b hb ↦ hlcm a (hA3_sub ha) b (hA3_sub hb)
    · intro a ha
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1).2
    · intro a ha
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
    · intro a ha
      exact (Finset.mem_filter.mp ha).2
  have hcard_eq : (A.card : ℝ) = (A3.card : ℝ) + (AbadS.card : ℝ) + (AbadW.card : ℝ) + (Agt.card : ℝ) := by
    have hnat : A.card = A3.card + AbadS.card + AbadW.card + Agt.card := by omega
    exact_mod_cast hnat
  linarith

private lemma log_two_ge_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h := exp_le_one_add_two_mul (t := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    linarith
  have h := Real.log_le_log (Real.exp_pos _) hexp
  rwa [Real.log_exp] at h

private lemma log_three_halves_ge_fifth : (1 / 5 : ℝ) ≤ Real.log (3 / 2 : ℝ) := by
  have hexp : Real.exp (1 / 5 : ℝ) ≤ 3 / 2 := by
    have h := exp_le_one_add_two_mul (t := (1 / 5 : ℝ)) (by norm_num) (by norm_num)
    linarith
  have h := Real.log_le_log (Real.exp_pos _) hexp
  rwa [Real.log_exp] at h

private lemma log_four_le_two : Real.log 4 ≤ 2 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h4 : (4 : ℝ) ≤ Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  have h := Real.log_le_log (by norm_num) h4
  rwa [Real.log_exp] at h

private lemma sqrt_mul_log_eq {N : ℕ} (hl : 0 < Real.log (N : ℝ)) :
    √((N : ℝ) * Real.log (N : ℝ)) = √((N : ℝ) / Real.log (N : ℝ)) * Real.log (N : ℝ) := by
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  rw [Real.sqrt_mul hN0, Real.sqrt_div hN0]
  have hne : √(Real.log (N : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hl).ne'
  rw [div_mul_eq_mul_div, eq_div_iff hne, mul_assoc, Real.mul_self_sqrt hl.le]

private lemma chen_dai_term2_le {N M : ℕ} (hN : 2 ≤ N)
    (hl : 0 < Real.log (N : ℝ)) (hM_ge : √((N : ℝ) * Real.log (N : ℝ)) / 2 ≤ (M : ℝ))
    (hE_ge_sqrt : √((N : ℝ) / Real.log (N : ℝ)) ≤
      √((N : ℝ) / Real.log (N : ℝ)) * Real.log (Real.log (N : ℝ)))
    (hE_ge1 : 1 ≤ √((N : ℝ) / Real.log (N : ℝ)) * Real.log (Real.log (N : ℝ))) :
    (N : ℝ) / (M : ℝ) + 1 ≤
      3 * (√((N : ℝ) / Real.log (N : ℝ)) * Real.log (Real.log (N : ℝ))) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hM_pos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le (by positivity) hM_ge
  have h1 : (N : ℝ) / (M : ℝ) ≤ 2 * √((N : ℝ) / Real.log (N : ℝ)) := by
    rw [div_le_iff₀ hM_pos]
    calc (N : ℝ) = √((N : ℝ) / Real.log (N : ℝ)) * √((N : ℝ) * Real.log (N : ℝ)) := by
          rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (N : ℝ) / Real.log (N : ℝ))]
          have : (N : ℝ) / Real.log (N : ℝ) * ((N : ℝ) * Real.log (N : ℝ)) = (N : ℝ) ^ 2 := by
            field_simp
          rw [this, Real.sqrt_sq hN_pos.le]
      _ = 2 * √((N : ℝ) / Real.log (N : ℝ)) * (√((N : ℝ) * Real.log (N : ℝ)) / 2) := by ring
      _ ≤ 2 * √((N : ℝ) / Real.log (N : ℝ)) * (M : ℝ) :=
          mul_le_mul_of_nonneg_left hM_ge (by positivity)
  linarith

private lemma chen_dai_term3_le {N y M : ℕ}
    (hN : 2 ≤ N) (hl : 20 ≤ Real.log (N : ℝ)) (hll : 1 ≤ Real.log (Real.log (N : ℝ)))
    (hy_ge : Real.log (N : ℝ) / 20 ≤ (y : ℝ))
    (hM_le : (M : ℝ) ≤ √((N : ℝ) * Real.log (N : ℝ)))
    (hexp_l4 : Real.exp 1 ≤ (Real.log (N : ℝ)) ^ 4) :
    Real.exp 1 * (M : ℝ) * Real.exp (-(y : ℝ) / 2 * (200 * Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ))) ≤
      √((N : ℝ) / Real.log (N : ℝ)) * Real.log (Real.log (N : ℝ)) := by
  set lN := Real.log (N : ℝ)
  set llN := Real.log lN
  set δ := 200 * llN / lN
  have hl_pos : 0 < lN := by linarith
  have hδ_nn : 0 ≤ δ := by positivity
  have hexp_arg : -(y : ℝ) / 2 * δ ≤ -5 * llN := by
    have h1 : (lN / 20) / 2 * δ ≤ (y : ℝ) / 2 * δ :=
      mul_le_mul_of_nonneg_right (by linarith) hδ_nn
    have h2 : (lN / 20) / 2 * δ = 5 * llN := by
      dsimp only [δ]
      field_simp
      ring
    linarith
  have hexp_le : Real.exp (-(y : ℝ) / 2 * δ) ≤ 1 / lN ^ 5 := by
    calc Real.exp (-(y : ℝ) / 2 * δ)
        ≤ Real.exp (-5 * llN) := Real.exp_le_exp.mpr hexp_arg
      _ = (Real.exp (5 * llN))⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
      _ = 1 / lN ^ 5 := by
          rw [one_div, show (5 : ℝ) * llN = ((5 : ℕ) : ℝ) * Real.log lN by norm_num; rfl,
            Real.exp_nat_mul, Real.exp_log hl_pos]
  have hM' : (M : ℝ) ≤ √((N : ℝ) / lN) * lN := by
    rwa [sqrt_mul_log_eq hl_pos] at hM_le
  have hE_ge : √((N : ℝ) / lN) ≤ √((N : ℝ) / lN) * llN := by
    have : 0 ≤ √((N : ℝ) / lN) := Real.sqrt_nonneg _
    nlinarith
  calc Real.exp 1 * (M : ℝ) * Real.exp (-(y : ℝ) / 2 * δ)
      ≤ Real.exp 1 * (√((N : ℝ) / lN) * lN) * (1 / lN ^ 5) := by
        have h1 := mul_le_mul_of_nonneg_left hM' (Real.exp_pos 1).le
        exact mul_le_mul h1 hexp_le (Real.exp_pos _).le (by positivity)
    _ = √((N : ℝ) / lN) * (Real.exp 1 / lN ^ 4) := by field_simp
    _ ≤ √((N : ℝ) / lN) * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
        rw [div_le_one (pow_pos hl_pos 4)]
        exact hexp_l4
    _ ≤ √((N : ℝ) / lN) * llN := by linarith

private lemma chen_dai_term4_le {N y M Z : ℕ}
    (hN : 2 ≤ N) (hy : 2 ≤ y) (hZ : 1 ≤ Z)
    (hl : 20 ≤ Real.log (N : ℝ)) (hll : 1 ≤ Real.log (Real.log (N : ℝ)))
    (hll_half : Real.log (Real.log (N : ℝ)) ≤ (1 / 25 : ℝ) * (Real.log (N : ℝ)) ^ ((1 : ℝ) / 2))
    (hy_le : (y : ℝ) ≤ Real.log (N : ℝ) / 10)
    (hZ_ge : (N : ℝ) ^ ((1 : ℝ) / 20) ≤ (Z : ℝ))
    (hM_le : (M : ℝ) ≤ √((N : ℝ) * Real.log (N : ℝ))) :
    (M : ℝ) * ((Z : ℝ) ^ (-(Real.log (3 / 2) / Real.log (y : ℝ)))) * (4 * (y : ℝ) ^ 3) ≤
      √((N : ℝ) / Real.log (N : ℝ)) * Real.log (Real.log (N : ℝ)) := by
  set lN := Real.log (N : ℝ)
  set llN := Real.log lN
  set α : ℝ := Real.log (3 / 2) / Real.log (y : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hl_pos : 0 < lN := by linarith
  have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 0 < y)
  have hlogy_pos : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < y))
  have hlogy_le : Real.log (y : ℝ) ≤ llN := Real.log_le_log hy_pos (by linarith)
  have hα_ge : (1 / 5 : ℝ) / llN ≤ α := by
    dsimp only [α]
    have h1 : (1 / 5 : ℝ) / Real.log (y : ℝ) ≤ Real.log (3 / 2) / Real.log (y : ℝ) :=
      div_le_div_of_nonneg_right log_three_halves_ge_fifth hlogy_pos.le
    have h2 : (1 / 5 : ℝ) / llN ≤ (1 / 5 : ℝ) / Real.log (y : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) hlogy_pos hlogy_le
    exact le_trans h2 h1
  have hZ_pos : (0 : ℝ) < (Z : ℝ) := by exact_mod_cast (by omega : 0 < Z)
  have hlogZ_ge : (1 / 20 : ℝ) * lN ≤ Real.log (Z : ℝ) := by
    have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 20)) hZ_ge
    rw [Real.log_rpow hN_pos] at h1
    linarith
  have hll_sq : 500 * llN ^ 2 ≤ lN := by
    have hsq : llN ^ 2 ≤ ((1 / 25 : ℝ) * lN ^ ((1 : ℝ) / 2)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hll_half 2
    rw [mul_pow, ← Real.rpow_natCast (lN ^ _), ← Real.rpow_mul hl_pos.le] at hsq
    norm_num at hsq
    linarith
  have hprod_ge : 5 * llN ≤ α * Real.log (Z : ℝ) := by
    have h1 : ((1 / 5 : ℝ) / llN) * ((1 / 20 : ℝ) * lN) ≤ α * Real.log (Z : ℝ) :=
      mul_le_mul hα_ge hlogZ_ge (by positivity)
        (div_nonneg (Real.log_pos (by norm_num)).le hlogy_pos.le)
    have h2 : 5 * llN ≤ ((1 / 5 : ℝ) / llN) * ((1 / 20 : ℝ) * lN) := by
      rw [show ((1 / 5 : ℝ) / llN) * ((1 / 20 : ℝ) * lN) = lN / (100 * llN) by ring,
        le_div_iff₀ (by positivity)]
      nlinarith
    exact le_trans h2 h1
  have hZrpow : (Z : ℝ) ^ (-α) ≤ 1 / lN ^ 5 := by
    rw [Real.rpow_def_of_pos hZ_pos]
    calc Real.exp (Real.log (Z : ℝ) * -α)
        ≤ Real.exp (-5 * llN) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp (5 * llN))⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
      _ = 1 / lN ^ 5 := by
          rw [one_div, show (5 : ℝ) * llN = ((5 : ℕ) : ℝ) * Real.log lN by norm_num; rfl,
            Real.exp_nat_mul, Real.exp_log hl_pos]
  have hy3_le : 4 * (y : ℝ) ^ 3 ≤ 4 * lN ^ 3 := by
    have h1 : (y : ℝ) ^ 3 ≤ lN ^ 3 := pow_le_pow_left₀ hy_pos.le (by linarith) 3
    linarith
  have hM' : (M : ℝ) ≤ √((N : ℝ) / lN) * lN := by
    rwa [sqrt_mul_log_eq hl_pos] at hM_le
  have hE_ge : √((N : ℝ) / lN) ≤ √((N : ℝ) / lN) * llN := by
    have : 0 ≤ √((N : ℝ) / lN) := Real.sqrt_nonneg _
    nlinarith
  calc (M : ℝ) * (Z : ℝ) ^ (-α) * (4 * (y : ℝ) ^ 3)
      ≤ (√((N : ℝ) / lN) * lN) * (1 / lN ^ 5) * (4 * lN ^ 3) := by gcongr
    _ = √((N : ℝ) / lN) * (4 / lN) := by field_simp
    _ ≤ √((N : ℝ) / lN) * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
        rw [div_le_one hl_pos]
        linarith
    _ ≤ √((N : ℝ) / lN) * llN := by linarith

private lemma chen_dai_term6_le {N y Z : ℕ}
    (hN : 2 ≤ N)
    (hl : 20 ≤ Real.log (N : ℝ)) (hll : 1 ≤ Real.log (Real.log (N : ℝ)))
    (hlogN_rpow : Real.log (N : ℝ) ≤ (1 / 4 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 20))
    (hy_le : (y : ℝ) ≤ Real.log (N : ℝ) / 10)
    (hZ_le : (Z : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 10)) :
    (Z : ℝ) * (((Nat.log 2 N : ℝ) + 1) * (primorial y : ℝ)) ≤
      √((N : ℝ) / Real.log (N : ℝ)) * Real.log (Real.log (N : ℝ)) := by
  set lN := Real.log (N : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hl_pos : 0 < lN := by linarith
  have hprim : (primorial y : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 5) := by
    have h4 : (primorial y : ℝ) ≤ (4 : ℝ) ^ y := by exact_mod_cast primorial_le_four_pow y
    calc (primorial y : ℝ) ≤ (4 : ℝ) ^ y := h4
      _ = Real.exp ((y : ℝ) * Real.log 4) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), mul_comm]
      _ ≤ Real.exp ((lN / 10) * 2) := by
          apply Real.exp_le_exp.mpr
          exact mul_le_mul hy_le log_four_le_two (Real.log_pos (by norm_num)).le (by positivity)
      _ = (N : ℝ) ^ ((1 : ℝ) / 5) := by
          rw [Real.rpow_def_of_pos hN_pos]
          congr 1; ring
  have hlog2 : (Nat.log 2 N : ℝ) ≤ 2 * lN := by
    have hpow : (2 : ℝ) ^ (Nat.log 2 N) ≤ (N : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlog
    have h1 : (Nat.log 2 N : ℝ) * (1 / 2 : ℝ) ≤ (Nat.log 2 N : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left log_two_ge_half (Nat.cast_nonneg _)
    linarith
  have hlog2_plus : (Nat.log 2 N : ℝ) + 1 ≤ (N : ℝ) ^ ((1 : ℝ) / 20) := by linarith
  have hpow_comb : (N : ℝ) ^ ((1 : ℝ) / 10) * ((N : ℝ) ^ ((1 : ℝ) / 20) * (N : ℝ) ^ ((1 : ℝ) / 5)) ≤
      (N : ℝ) ^ ((2 : ℝ) / 5) := by
    rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
  have hlN_le_N15 : lN ≤ (N : ℝ) ^ ((1 : ℝ) / 5) := by
    have h1 : (N : ℝ) ^ ((1 : ℝ) / 20) ≤ (N : ℝ) ^ ((1 : ℝ) / 5) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
    linarith
  have hsqrt_ge : (N : ℝ) ^ ((2 : ℝ) / 5) ≤ √((N : ℝ) / lN) := by
    have hsq : (N : ℝ) ^ ((2 : ℝ) / 5) = √((N : ℝ) ^ ((4 : ℝ) / 5)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN_pos.le]
      congr 1; norm_num
    rw [hsq]
    apply Real.sqrt_le_sqrt
    rw [le_div_iff₀ hl_pos]
    calc (N : ℝ) ^ ((4 : ℝ) / 5) * lN
        ≤ (N : ℝ) ^ ((4 : ℝ) / 5) * (N : ℝ) ^ ((1 : ℝ) / 5) :=
          mul_le_mul_of_nonneg_left hlN_le_N15 (by positivity)
      _ = (N : ℝ) ^ ((4 : ℝ) / 5 + (1 : ℝ) / 5) := (Real.rpow_add hN_pos _ _).symm
      _ = (N : ℝ) := by norm_num
  have hE_ge : √((N : ℝ) / lN) ≤ √((N : ℝ) / lN) * Real.log lN := by
    have : 0 ≤ √((N : ℝ) / lN) := Real.sqrt_nonneg _
    nlinarith
  calc (Z : ℝ) * (((Nat.log 2 N : ℝ) + 1) * (primorial y : ℝ))
      ≤ (N : ℝ) ^ ((1 : ℝ) / 10) * ((N : ℝ) ^ ((1 : ℝ) / 20) * (N : ℝ) ^ ((1 : ℝ) / 5)) := by
        gcongr
    _ ≤ (N : ℝ) ^ ((2 : ℝ) / 5) := hpow_comb
    _ ≤ √((N : ℝ) / lN) := hsqrt_ge
    _ ≤ √((N : ℝ) / lN) * Real.log lN := hE_ge

private lemma g_le_chen_dai_eventually :
    ∀ᶠ N : ℕ in atTop,
      (g N : ℝ) ≤ √(9 / 8 * (N : ℝ)) +
        206 * (√((N : ℝ) / Real.log (N : ℝ)) * Real.log (Real.log (N : ℝ))) := by
  have hN_atTop : Tendsto (fun N : ℕ ↦ (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlogN : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hN_atTop
  have hloglogN : Tendsto (fun N : ℕ ↦ Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlogN
  have hN_ge : ∀ᶠ N : ℕ in atTop, 2 ≤ N := eventually_ge_atTop 2
  have hlogN_ge : ∀ᶠ N : ℕ in atTop, 20 ≤ Real.log (N : ℝ) := hlogN.eventually_ge_atTop 20
  have hloglogN_ge : ∀ᶠ N : ℕ in atTop, 1 ≤ Real.log (Real.log (N : ℝ)) :=
    hloglogN.eventually_ge_atTop 1
  have hlog_pow_half : ∀ᶠ N : ℕ in atTop,
      Real.log (Real.log (N : ℝ)) ≤ (1 / 25 : ℝ) * (Real.log (N : ℝ)) ^ ((1 : ℝ) / 2) := by
    have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).def
      (by norm_num : (0 : ℝ) < 1 / 25)
    filter_upwards [hlogN.eventually h, hlogN_ge, hloglogN_ge] with N hN' hl hll
    rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by positivity)] at hN'
    exact hN'
  have hlog_N_rpow : ∀ᶠ N : ℕ in atTop,
      Real.log (N : ℝ) ≤ (1 / 4 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 20) := by
    have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 20)).def
      (by norm_num : (0 : ℝ) < 1 / 4)
    filter_upwards [hN_atTop.eventually h, hlogN_ge] with N hN' hl
    rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by positivity)] at hN'
    exact hN'
  have hN_rpow_ge : ∀ᶠ N : ℕ in atTop, (4 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 20) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 20)).comp hN_atTop).eventually_ge_atTop 4
  have hlogN_pow4 : ∀ᶠ N : ℕ in atTop, Real.exp 1 ≤ (Real.log (N : ℝ)) ^ 4 :=
    (hlogN.eventually_ge_atTop (Real.exp 1)).mono fun N h ↦ by
      have h1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h2 : Real.exp 1 ≤ (Real.exp 1) ^ 4 := le_self_pow₀ h1 (by norm_num)
      exact le_trans h2 (pow_le_pow_left₀ (by positivity) h 4)
  filter_upwards [hN_ge, hlogN_ge, hloglogN_ge, hlog_pow_half, hlog_N_rpow, hN_rpow_ge, hlogN_pow4]
    with N hN hl hll hll_half hlogN_rpow hN20_4 hexp_l4
  set y : ℕ := Nat.floor (Real.log (N : ℝ) / 10)
  set M : ℕ := Nat.floor √((N : ℝ) * Real.log (N : ℝ))
  set Z : ℕ := Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 10))
  set δ : ℝ := 200 * Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ)
  set E : ℝ := √((N : ℝ) / Real.log (N : ℝ)) * Real.log (Real.log (N : ℝ))
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hl_pos : 0 < Real.log (N : ℝ) := by linarith
  have hN10_eq : (N : ℝ) ^ ((1 : ℝ) / 10) = ((N : ℝ) ^ ((1 : ℝ) / 20)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]
    congr 1; norm_num
  have hN10_ge16 : (16 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 10) := by rw [hN10_eq]; nlinarith
  have hy_ge2 : 2 ≤ y := Nat.le_floor (by norm_cast; linarith)
  have hy_ge : Real.log (N : ℝ) / 20 ≤ (y : ℝ) := by
    have hlt := Nat.lt_floor_add_one (Real.log (N : ℝ) / 10)
    change Real.log (N : ℝ) / 10 < (y : ℝ) + 1 at hlt
    linarith
  have hy_le : (y : ℝ) ≤ Real.log (N : ℝ) / 10 := Nat.floor_le (by positivity)
  have hZ_ge1 : 1 ≤ Z := Nat.le_floor (by norm_cast; linarith)
  have hZ_ge : (N : ℝ) ^ ((1 : ℝ) / 20) ≤ (Z : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((N : ℝ) ^ ((1 : ℝ) / 10))
    change (N : ℝ) ^ ((1 : ℝ) / 10) < (Z : ℝ) + 1 at hlt
    rw [hN10_eq] at hlt
    nlinarith
  have hZ_le : (Z : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 10) := Nat.floor_le (by positivity)
  have hsqrt_Nl_ge4 : 4 ≤ √((N : ℝ) * Real.log (N : ℝ)) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    have hN_ge4 : (4 : ℝ) ≤ (N : ℝ) := by
      have := Real.rpow_le_rpow_of_exponent_le (x := (N : ℝ))
        (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num : (1 : ℝ) / 20 ≤ 1)
      rw [Real.rpow_one] at this
      linarith
    nlinarith
  have hM_ge1 : 1 ≤ M := Nat.le_floor (by norm_cast; linarith)
  have hM_ge : √((N : ℝ) * Real.log (N : ℝ)) / 2 ≤ (M : ℝ) := by
    have hlt := Nat.lt_floor_add_one √((N : ℝ) * Real.log (N : ℝ))
    change √((N : ℝ) * Real.log (N : ℝ)) < (M : ℝ) + 1 at hlt
    linarith
  have hM_le : (M : ℝ) ≤ √((N : ℝ) * Real.log (N : ℝ)) := Nat.floor_le (Real.sqrt_nonneg _)
  have hδ_nn : 0 ≤ δ := by positivity
  have hE_ge_sqrt : √((N : ℝ) / Real.log (N : ℝ)) ≤ E := by
    have : 0 ≤ √((N : ℝ) / Real.log (N : ℝ)) := Real.sqrt_nonneg _
    nlinarith
  have hTerm6 := chen_dai_term6_le hN hl hll hlogN_rpow hy_le hZ_le
  have hE_ge1 : 1 ≤ E := by
    have h1 : (1 : ℝ) ≤ (Z : ℝ) * (((Nat.log 2 N : ℝ) + 1) * (primorial y : ℝ)) := by
      have hZ1 : (1 : ℝ) ≤ (Z : ℝ) := by exact_mod_cast hZ_ge1
      have hQ1 : (1 : ℝ) ≤ (primorial y : ℝ) := by exact_mod_cast primorial_pos y
      have hl1 : (1 : ℝ) ≤ (Nat.log 2 N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 N)]
      exact one_le_mul_of_one_le_of_one_le hZ1 (one_le_mul_of_one_le_of_one_le hl1 hQ1)
    exact le_trans h1 hTerm6
  have hTerm2 := chen_dai_term2_le hN hl_pos hM_ge hE_ge_sqrt hE_ge1
  have hTerm3 := chen_dai_term3_le hN hl hll hy_ge hM_le hexp_l4
  have hTerm4 := chen_dai_term4_le hN hy_ge2 hZ_ge1 hl hll hll_half hy_le hZ_ge hM_le
  have hTerm5 : δ * (M : ℝ) ≤ 200 * E := by
    have hM' : (M : ℝ) ≤ √((N : ℝ) / Real.log (N : ℝ)) * Real.log (N : ℝ) := by
      rwa [sqrt_mul_log_eq hl_pos] at hM_le
    calc δ * (M : ℝ) ≤ (200 * Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ)) *
            (√((N : ℝ) / Real.log (N : ℝ)) * Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hM' hδ_nn
      _ = 200 * E := by
          dsimp only [E]
          have hne : Real.log (N : ℝ) ≠ 0 := hl_pos.ne'
          field_simp
  refine g_le_real_of_forall (by positivity) fun A hsub hlcm ↦ ?_
  have hA := admissible_card_bound_of_params hN hy_ge2 hZ_ge1 hM_ge1 hδ_nn A hsub hlcm
  linarith

/--
Chen and Dai [DaCh06] proved that
$g(N)\leq \left(\tfrac{9}{8}N\right)^{1/2}+
O\left(\left(\frac{N}{\log N}\right)^{1/2}\log\log N\right)$.
-/
theorem erdos_441.variants.chen_dai_upper_bound :
    (fun N : ℕ ↦ (g N : ℝ) - √(9 / 8 * N)) =O[atTop]
      fun N ↦ √(N / Real.log N) * Real.log (Real.log N) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨206, ?_⟩
  have hN_atTop : Tendsto (fun N : ℕ ↦ (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlogN : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hN_atTop
  have hloglogN : Tendsto (fun N : ℕ ↦ Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlogN
  have hlogN_pos : ∀ᶠ N : ℕ in atTop, 1 ≤ Real.log (N : ℝ) := hlogN.eventually_ge_atTop 1
  have hll_ge1 : ∀ᶠ N : ℕ in atTop, 1 ≤ Real.log (Real.log (N : ℝ)) :=
    hloglogN.eventually_ge_atTop 1
  have hN_ge : ∀ᶠ N : ℕ in atTop, 2 ≤ N := eventually_ge_atTop 2
  have hlog_le_N : ∀ᶠ N : ℕ in atTop, Real.log (N : ℝ) ≤ (N : ℝ) / 4 := by
    have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).def
      (by norm_num : (0 : ℝ) < 1 / 4)
    filter_upwards [hN_atTop.eventually h, hlogN_pos] with N hN' hl
    rw [Real.rpow_one, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (Nat.cast_nonneg N)] at hN'
    linarith
  filter_upwards [g_le_chen_dai_eventually, hN_ge, hlogN_pos, hll_ge1, hlog_le_N]
    with N hup _ hl hll hlog_le
  have hlo : √(9 / 8 * (N : ℝ)) - 3 / 2 ≤ (g N : ℝ) := by
    have h1 : ((erdosConstruction N).card : ℝ) ≤ (g N : ℝ) :=
      Nat.cast_le.mpr (card_le_g (Finset.filter_subset _ _) fun _ ha _ hb ↦
        erdosConstruction_lcm_le ha hb)
    exact le_trans (erdosConstruction_card_ge N) h1
  have hE_ge2 : 2 ≤ √((N : ℝ) / Real.log (N : ℝ)) * Real.log (Real.log (N : ℝ)) := by
    have h4 : 4 ≤ (N : ℝ) / Real.log (N : ℝ) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    have h2 : 2 ≤ √((N : ℝ) / Real.log (N : ℝ)) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      linarith
    nlinarith
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by linarith), abs_le]
  constructor <;> linarith

/-- Chen [Ch98] established the asymptotic $g(N) \sim \left(\tfrac{9}{8}N\right)^{1/2}$. -/
theorem erdos_441.variants.chen :
    (fun N : ℕ ↦ (g N : ℝ)) ~[atTop] fun N ↦ √(9 / 8 * N) := by
  change (fun N : ℕ ↦ (g N : ℝ) - √(9 / 8 * (N : ℝ))) =o[atTop] fun N : ℕ ↦ √(9 / 8 * (N : ℝ))
  refine erdos_441.variants.chen_dai_upper_bound.trans_isLittleO ?_
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hN_atTop : Tendsto (fun N : ℕ ↦ (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlogN : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hN_atTop
  have hloglogN : Tendsto (fun N : ℕ ↦ Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlogN
  have hlo := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).def hc
  filter_upwards [hlogN.eventually hlo, hlogN.eventually_ge_atTop 1,
    hloglogN.eventually_ge_atTop 0] with N hN_lo hl hll
  have hl_pos : 0 < Real.log (N : ℝ) := by linarith
  rw [Real.norm_of_nonneg hll, Real.norm_of_nonneg (by positivity),
    ← Real.sqrt_eq_rpow] at hN_lo
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have h1 : √((N : ℝ) / Real.log (N : ℝ)) * Real.log (Real.log (N : ℝ)) ≤ c * √(N : ℝ) := by
    calc √((N : ℝ) / Real.log (N : ℝ)) * Real.log (Real.log (N : ℝ))
        ≤ √((N : ℝ) / Real.log (N : ℝ)) * (c * √(Real.log (N : ℝ))) :=
          mul_le_mul_of_nonneg_left hN_lo (Real.sqrt_nonneg _)
      _ = c * √(N : ℝ) := by
          rw [Real.sqrt_div (Nat.cast_nonneg N)]
          have hne : √(Real.log (N : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hl_pos).ne'
          field_simp
  have h2 : √(N : ℝ) ≤ √(9 / 8 * (N : ℝ)) := by
    apply Real.sqrt_le_sqrt
    linarith [Nat.cast_nonneg (α := ℝ) N]
  exact le_trans h1 (mul_le_mul_of_nonneg_left h2 hc.le)

end Erdos441
