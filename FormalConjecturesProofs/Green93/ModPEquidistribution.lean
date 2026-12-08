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

public import FormalConjecturesProofs.Green93.ModPCase1

/-!
# Equidistribution of Roots of `{0, 1}` Polynomials mod `p`: Small-Order Regime & Full Assembly

Proves the unconditional Breuillard–Varjú mod-`p` root equidistribution upper bound
(`avg_rootCountMod_le_one_add`):
for every `δ > 0`, eventually in `n`, for every prime `p ∈ (n^10 / 2, n^10]`,
`∑ a ∈ zeroOneGood n, (rootCountMod p (monicPoly a) : ℝ) ≤ (1 + δ) * (zeroOneGood n).card`.

Case 1 (`ord_p(r) > 8 (log₂ p + 6)^2`) comes from `ModPCase1.case1_avg_sum_le`.
Case 2 (`2 ≤ ord_p(r) ≤ 8 (log₂ p + 6)^2`) uses a purely elementary, zero-integral
4-tuple base-`4h` anti-concentration argument on `(S₀, S₁) = (∑ x_i, ∑ (i+1) x_i)`.
-/

@[expose] public section

set_option autoImplicit false

open Filter Polynomial
open scoped BigOperators Classical

namespace Green93

noncomputable section

/-! ### Part 1: Elementary Central Binomial & Single-Sum Anti-Concentration -/

private lemma central_binom_sq_le (k : ℕ) :
    ((Nat.choose (2 * k) k : ℝ) / (4 : ℝ) ^ k) ^ 2 ≤ 1 / (2 * (k : ℝ) + 1) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hstepN : (k + 1) * Nat.choose (2 * (k + 1)) (k + 1) =
        2 * (2 * k + 1) * Nat.choose (2 * k) k := by
      have hsym : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k + 1) k := by
        have := Nat.choose_symm_add (a := k) (b := k + 1)
        rw [show k + (k + 1) = 2 * k + 1 by omega] at this
        exact this.symm
      have h1 : Nat.choose (2 * k + 2) (k + 1) = 2 * Nat.choose (2 * k + 1) k := by
        rw [Nat.choose_succ_succ (2 * k + 1) k, Nat.succ_eq_add_one, hsym]
        omega
      have h2 : (2 * k + 1) * Nat.choose (2 * k) k = Nat.choose (2 * k + 1) (k + 1) * (k + 1) :=
        Nat.add_one_mul_choose_eq (2 * k) k
      rw [hsym] at h2
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, h1]
      linarith
    have hstepR : (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) / (4 : ℝ) ^ (k + 1) =
        ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) *
          ((Nat.choose (2 * k) k : ℝ) / (4 : ℝ) ^ k) := by
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have h4k : (4 : ℝ) ^ k ≠ 0 := by positivity
      have hcast : ((k : ℝ) + 1) * (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) =
          2 * (2 * (k : ℝ) + 1) * (Nat.choose (2 * k) k : ℝ) := by
        exact_mod_cast hstepN
      rw [pow_succ]
      field_simp [hk1, h4k]
      linarith
    rw [hstepR, mul_pow]
    have hmul : ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) ^ 2 *
        ((Nat.choose (2 * k) k : ℝ) / (4 : ℝ) ^ k) ^ 2 ≤
        ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) ^ 2 * (1 / (2 * (k : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left ih (sq_nonneg _)
    refine hmul.trans ?_
    rw [div_pow, div_mul_div_comm, mul_one,
      div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    nlinarith

/-- For every `N ≥ 1` and `c : ℕ`, `C(N, c) / 2^N ≤ 1 / √N`. -/
lemma choose_div_two_pow_le_inv_sqrt {N : ℕ} (hN : 1 ≤ N) (c : ℕ) :
    (Nat.choose N c : ℝ) / (2 : ℝ) ^ N ≤ 1 / Real.sqrt (N : ℝ) := by
  have hmid : (Nat.choose N c : ℝ) ≤ (Nat.choose N (N / 2) : ℝ) := by
    exact_mod_cast Nat.choose_le_middle c N
  refine (div_le_div_of_nonneg_right hmid (by positivity)).trans ?_
  have hsq : ((Nat.choose N (N / 2) : ℝ) / (2 : ℝ) ^ N) ^ 2 ≤ (1 / Real.sqrt (N : ℝ)) ^ 2 := by
    conv_rhs => rw [div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
    rcases Nat.even_or_odd N with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hN2 : N = 2 * k := by omega
      have hdiv : N / 2 = k := by omega
      rw [hdiv, hN2, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
      refine (central_binom_sq_le k).trans ?_
      rw [one_div_le_one_div (by positivity) (by exact_mod_cast (by omega : 0 < 2 * k))]
      push_cast; linarith
    · have hdiv : N / 2 = k := by omega
      have h2ch : Nat.choose (2 * (k + 1)) (k + 1) = 2 * Nat.choose (2 * k + 1) k := by
        rw [show 2 * (k + 1) = 2 * k + 2 by omega, Nat.choose_succ_succ (2 * k + 1) k,
          Nat.succ_eq_add_one]
        have hsym : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k + 1) k := by
          have := Nat.choose_symm_add (a := k) (b := k + 1)
          rw [show k + (k + 1) = 2 * k + 1 by omega] at this
          exact this.symm
        omega
      have heq : (Nat.choose N (N / 2) : ℝ) / (2 : ℝ) ^ N =
          (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) / (4 : ℝ) ^ (k + 1) := by
        rw [hdiv, hk]
        have hcast : (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) =
            2 * (Nat.choose (2 * k + 1) k : ℝ) := by exact_mod_cast h2ch
        rw [hcast, show (4 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ (2 * k + 1) by
          rw [pow_succ, pow_succ, pow_mul]; norm_num; ring]
        field_simp
      rw [heq]
      refine (central_binom_sq_le (k + 1)).trans ?_
      rw [one_div_le_one_div (by positivity) (by exact_mod_cast (by omega : 0 < N)), hk]
      push_cast; linarith
  have hnn1 : 0 ≤ (Nat.choose N (N / 2) : ℝ) / (2 : ℝ) ^ N := by positivity
  have hnn2 : 0 ≤ 1 / Real.sqrt (N : ℝ) := by positivity
  nlinarith

/-- Anti-concentration for the sum of `N` independent uniform bits in `{0, 1}`. -/
lemma card_sum_eq_le {N : ℕ} (hN : 1 ≤ N) (c : ℕ) :
    ((Finset.univ.filter fun x : Fin N → Fin 2 =>
        ∑ i : Fin N, (x i : ℕ) = c).card : ℝ) / (2 : ℝ) ^ N ≤
      1 / Real.sqrt (N : ℝ) := by
  have hcard : (Finset.univ.filter fun x : Fin N → Fin 2 =>
      ∑ i : Fin N, (x i : ℕ) = c).card = Nat.choose N c := by
    let f : (Fin N → Fin 2) → Finset (Fin N) := fun x => Finset.univ.filter fun i => x i = 1
    have hf_sum : ∀ x : Fin N → Fin 2, ∑ i : Fin N, (x i : ℕ) = (f x).card := by
      intro x
      have hterm : ∀ i : Fin N, (x i : ℕ) = if x i = 1 then 1 else 0 := by
        intro i
        have hlt := (x i).isLt
        by_cases h1 : x i = 1
        · simp [h1]
        · have h0 : (x i : ℕ) = 0 := by
            have hne : (x i : ℕ) ≠ 1 := fun h => h1 (Fin.ext h)
            omega
          simp [h1, h0]
      simp_rw [hterm]
      rw [Finset.sum_boole, Nat.cast_id]
    have himg : (Finset.univ.filter fun x : Fin N → Fin 2 =>
        ∑ i : Fin N, (x i : ℕ) = c).image f = (Finset.univ : Finset (Fin N)).powersetCard c := by
      ext s
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_powersetCard, Finset.subset_univ]
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [← hf_sum x]; exact hx
      · intro hs
        refine ⟨fun i => if i ∈ s then 1 else 0, ?_, ?_⟩
        · rw [hf_sum]
          have hfeq : f (fun i => if i ∈ s then 1 else 0) = s := by
            ext i; simp [f]
          rw [hfeq]; exact hs
        · ext i; simp [f]
    have hinj : Function.Injective f := by
      intro x y hxy
      funext i
      have hiff : x i = 1 ↔ y i = 1 := by
        have := Finset.ext_iff.mp hxy i
        simpa [f] using this
      have hx := (x i).isLt; have hy := (y i).isLt
      by_cases hx1 : x i = 1
      · rw [hx1, hiff.mp hx1]
      · have hy1 : y i ≠ 1 := mt hiff.mpr hx1
        have hx0 : (x i : ℕ) = 0 := by have : (x i : ℕ) ≠ 1 := fun h => hx1 (Fin.ext h); omega
        have hy0 : (y i : ℕ) = 0 := by have : (y i : ℕ) ≠ 1 := fun h => hy1 (Fin.ext h); omega
        exact Fin.ext (by omega)
    rw [← Finset.card_image_of_injective _ hinj, himg, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]
  rw [hcard]
  exact choose_div_two_pow_le_inv_sqrt hN c

/-! ### Part 2: Zero-Integral 4-Tuple Base-`4h` Joint `(S₀, S₁)` Anti-Concentration -/

private def stateA0 : Fin 4 → Fin 2 := ![1, 0, 1, 0]
private def stateA1 : Fin 4 → Fin 2 := ![0, 1, 0, 1]
private def stateB0 : Fin 4 → Fin 2 := ![1, 1, 0, 0]
private def stateB1 : Fin 4 → Fin 2 := ![0, 0, 1, 1]

private def canon4 (q : Fin 4 → Fin 2) : Fin 4 → Fin 2 :=
  if q = stateA1 then stateA0 else if q = stateB1 then stateB0 else q

private lemma state_distinct :
    stateA0 ≠ stateA1 ∧ stateA0 ≠ stateB0 ∧ stateA0 ≠ stateB1 ∧
      stateA1 ≠ stateB0 ∧ stateA1 ≠ stateB1 ∧ stateB0 ≠ stateB1 := by
  decide

private lemma canon4_eq_A0_iff (q : Fin 4 → Fin 2) :
    canon4 q = stateA0 ↔ q = stateA0 ∨ q = stateA1 := by
  revert q; decide

private lemma canon4_eq_B0_iff (q : Fin 4 → Fin 2) :
    canon4 q = stateB0 ↔ q = stateB0 ∨ q = stateB1 := by
  revert q; decide

private lemma canon4_eq_self_of_ne {q : Fin 4 → Fin 2}
    (hA : canon4 q ≠ stateA0) (hB : canon4 q ≠ stateB0) : canon4 q = q := by
  revert q hA hB; decide

private lemma sum_canon4_A0 :
    ∑ q : Fin 4 → Fin 2, (if canon4 q = stateA0 then (1 / 2 : ℝ) else 1) = 15 := by
  have hsplit : ∑ q : Fin 4 → Fin 2, (if canon4 q = stateA0 then (1 / 2 : ℝ) else 1) =
      ∑ q : Fin 4 → Fin 2, (1 : ℝ) -
        ∑ q : Fin 4 → Fin 2, (if canon4 q = stateA0 then (1 / 2 : ℝ) else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => by split_ifs <;> norm_num
  rw [hsplit]
  have hcard1 : (Finset.univ : Finset (Fin 4 → Fin 2)).card = 16 := by decide
  have hcardA : (Finset.univ.filter fun q : Fin 4 → Fin 2 => canon4 q = stateA0).card = 2 := by
    decide
  rw [Finset.sum_const, hcard1, nsmul_eq_mul, mul_one,
    show ∑ q : Fin 4 → Fin 2, (if canon4 q = stateA0 then (1 / 2 : ℝ) else 0) =
      ((Finset.univ.filter fun q : Fin 4 → Fin 2 => canon4 q = stateA0).card : ℝ) * (1 / 2 : ℝ) by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul],
    hcardA]
  norm_num

private lemma sum_canon4_B0 :
    ∑ q : Fin 4 → Fin 2, (if canon4 q = stateB0 then (1 / 2 : ℝ) else 1) = 15 := by
  have hsplit : ∑ q : Fin 4 → Fin 2, (if canon4 q = stateB0 then (1 / 2 : ℝ) else 1) =
      ∑ q : Fin 4 → Fin 2, (1 : ℝ) -
        ∑ q : Fin 4 → Fin 2, (if canon4 q = stateB0 then (1 / 2 : ℝ) else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => by split_ifs <;> norm_num
  rw [hsplit]
  have hcard1 : (Finset.univ : Finset (Fin 4 → Fin 2)).card = 16 := by decide
  have hcardB : (Finset.univ.filter fun q : Fin 4 → Fin 2 => canon4 q = stateB0).card = 2 := by
    decide
  rw [Finset.sum_const, hcard1, nsmul_eq_mul, mul_one,
    show ∑ q : Fin 4 → Fin 2, (if canon4 q = stateB0 then (1 / 2 : ℝ) else 0) =
      ((Finset.univ.filter fun q : Fin 4 → Fin 2 => canon4 q = stateB0).card : ℝ) * (1 / 2 : ℝ) by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul],
    hcardB]
  norm_num

/-- Exponential tail for the count of Type A (or Type B) 4-tuples via `𝔼[(1/2)^k] = (15/16)^h`. -/
private lemma tail_canon4_count_le (h : ℕ) (target : Fin 4 → Fin 2)
    (htarg : ∑ q : Fin 4 → Fin 2, (if canon4 q = target then (1 / 2 : ℝ) else 1) = 15) :
    ((Finset.univ.filter fun v : Fin h → (Fin 4 → Fin 2) =>
        (Finset.univ.filter fun j : Fin h => canon4 (v j) = target).card ≤ h / 16).card : ℝ) /
      (16 : ℝ) ^ h ≤ (3 / 4 : ℝ) ^ (h / 16) := by
  set t := h / 16
  have hgen : ∑ v : Fin h → (Fin 4 → Fin 2),
      (1 / 2 : ℝ) ^ (Finset.univ.filter fun j : Fin h => canon4 (v j) = target).card =
      (15 : ℝ) ^ h := by
    have hprod_eq : ∀ v : Fin h → (Fin 4 → Fin 2),
        (1 / 2 : ℝ) ^ (Finset.univ.filter fun j : Fin h => canon4 (v j) = target).card =
          ∏ j : Fin h, (if canon4 (v j) = target then (1 / 2 : ℝ) else 1) := by
      intro v
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    simp_rw [hprod_eq]
    rw [← Fintype.prod_sum (fun (_ : Fin h) (q : Fin 4 → Fin 2) =>
        if canon4 q = target then (1 / 2 : ℝ) else 1),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, htarg]
  have hmarkov : ((Finset.univ.filter fun v : Fin h → (Fin 4 → Fin 2) =>
      (Finset.univ.filter fun j : Fin h => canon4 (v j) = target).card ≤ t).card : ℝ) *
      (1 / 2 : ℝ) ^ t ≤ (15 : ℝ) ^ h := by
    calc ((Finset.univ.filter fun v : Fin h → (Fin 4 → Fin 2) =>
            (Finset.univ.filter fun j : Fin h => canon4 (v j) = target).card ≤ t).card : ℝ) *
          (1 / 2 : ℝ) ^ t
        = ∑ _v ∈ Finset.univ.filter (fun v : Fin h → (Fin 4 → Fin 2) =>
            (Finset.univ.filter fun j : Fin h => canon4 (v j) = target).card ≤ t),
            (1 / 2 : ℝ) ^ t := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ Finset.univ.filter (fun v : Fin h → (Fin 4 → Fin 2) =>
            (Finset.univ.filter fun j : Fin h => canon4 (v j) = target).card ≤ t),
            (1 / 2 : ℝ) ^ (Finset.univ.filter fun j : Fin h => canon4 (v j) = target).card := by
          refine Finset.sum_le_sum fun v hv => ?_
          have hle := (Finset.mem_filter.mp hv).2
          exact pow_le_pow_of_le_one (by positivity) (by norm_num) hle
      _ ≤ ∑ v : Fin h → (Fin 4 → Fin 2),
            (1 / 2 : ℝ) ^ (Finset.univ.filter fun j : Fin h => canon4 (v j) = target).card :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
      _ = (15 : ℝ) ^ h := hgen
  have h16t : 16 * t ≤ h := by omega
  have hdiv : ((Finset.univ.filter fun v : Fin h → (Fin 4 → Fin 2) =>
      (Finset.univ.filter fun j : Fin h => canon4 (v j) = target).card ≤ t).card : ℝ) /
      (16 : ℝ) ^ h ≤ (2 : ℝ) ^ t * (15 / 16 : ℝ) ^ h := by
    rw [div_le_iff₀ (by positivity)]
    have hmul : ((Finset.univ.filter fun v : Fin h → (Fin 4 → Fin 2) =>
        (Finset.univ.filter fun j : Fin h => canon4 (v j) = target).card ≤ t).card : ℝ) ≤
        (2 : ℝ) ^ t * (15 : ℝ) ^ h := by
      have h2t : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
      have := mul_le_mul_of_nonneg_left hmarkov h2t.le
      have hcancel : (2 : ℝ) ^ t * (1 / 2 : ℝ) ^ t = 1 := by
        rw [← mul_pow]; norm_num
      linarith [show (2 : ℝ) ^ t * (((Finset.univ.filter fun v : Fin h → (Fin 4 → Fin 2) =>
          (Finset.univ.filter fun j : Fin h => canon4 (v j) = target).card ≤ t).card : ℝ) *
          (1 / 2 : ℝ) ^ t) = ((Finset.univ.filter fun v : Fin h → (Fin 4 → Fin 2) =>
          (Finset.univ.filter fun j : Fin h => canon4 (v j) = target).card ≤ t).card : ℝ) by
        rw [← mul_assoc, mul_comm ((2 : ℝ) ^ t), mul_assoc, hcancel, mul_one]]
    calc ((Finset.univ.filter fun v : Fin h → (Fin 4 → Fin 2) =>
            (Finset.univ.filter fun j : Fin h => canon4 (v j) = target).card ≤ t).card : ℝ)
        ≤ (2 : ℝ) ^ t * (15 : ℝ) ^ h := hmul
      _ = (2 : ℝ) ^ t * (15 / 16 : ℝ) ^ h * (16 : ℝ) ^ h := by
          rw [div_pow, mul_assoc, div_mul_cancel₀ _ (by positivity)]
  refine hdiv.trans ?_
  calc (2 : ℝ) ^ t * (15 / 16 : ℝ) ^ h
      ≤ (2 : ℝ) ^ t * (15 / 16 : ℝ) ^ (16 * t) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) h16t)
          (by positivity)
    _ = (2 * (15 / 16 : ℝ) ^ 16) ^ t := by rw [pow_mul, ← mul_pow]
    _ ≤ (3 / 4 : ℝ) ^ t := pow_le_pow_left₀ (by positivity) (by norm_num) t

/-- Block sums `S₀` and `S₁` for a 4-tuple configuration `v : Fin h → (Fin 4 → Fin 2)` representing
indices `2j, 2j+1, 2j+2h, 2j+2h+1` (weights `2j+1, 2j+2, 2j+2h+1, 2j+2h+2`). -/
private def tupleS0 (q : Fin 4 → Fin 2) : ℕ :=
  (q 0 : ℕ) + (q 1 : ℕ) + (q 2 : ℕ) + (q 3 : ℕ)

private def tupleS1 (h : ℕ) (j : Fin h) (q : Fin 4 → Fin 2) : ℕ :=
  (2 * (j : ℕ) + 1) * (q 0 : ℕ) + (2 * (j : ℕ) + 2) * (q 1 : ℕ) +
    (2 * (j : ℕ) + 2 * h + 1) * (q 2 : ℕ) + (2 * (j : ℕ) + 2 * h + 2) * (q 3 : ℕ)

private lemma tupleS0_canon4 (q : Fin 4 → Fin 2) : tupleS0 (canon4 q) = tupleS0 q := by
  revert q; decide

private lemma tupleS1_A1 (h : ℕ) (j : Fin h) :
    tupleS1 h j stateA1 = tupleS1 h j stateA0 + 2 := by
  simp only [tupleS1, stateA1, stateA0, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  omega

private lemma tupleS1_B1 (h : ℕ) (j : Fin h) :
    tupleS1 h j stateB1 = tupleS1 h j stateB0 + 4 * h := by
  simp only [tupleS1, stateB1, stateB0, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  omega

/-- Fiber cardinality bound on a fixed canonical profile `b : Fin h → (Fin 4 → Fin 2)` with
`kA > h / 16` Type A blocks and `kB > h / 16` Type B blocks. -/
private lemma fiber_S1_bound {h : ℕ} (hh : 1 ≤ h) (b : Fin h → (Fin 4 → Fin 2)) (c₁ : ℕ)
    (hkA : h / 16 < (Finset.univ.filter fun j : Fin h => b j = stateA0).card)
    (hkB : h / 16 < (Finset.univ.filter fun j : Fin h => b j = stateB0).card) :
    let fiber := Finset.univ.filter fun v : Fin h → (Fin 4 → Fin 2) =>
      (fun j => canon4 (v j)) = b
    ((fiber.filter fun v => ∑ j : Fin h, tupleS1 h j (v j) = c₁).card : ℝ) ≤
      (16 / (h : ℝ)) * (fiber.card : ℝ) := by
  intro fiber
  by_cases hne : fiber.Nonempty
  · set IA := Finset.univ.filter fun j : Fin h => b j = stateA0
    set IB := Finset.univ.filter fun j : Fin h => b j = stateB0
    set kA := IA.card
    set kB := IB.card
    have hkA_pos : 1 ≤ kA := by omega
    have hkB_pos : 1 ≤ kB := by omega
    have hdisj : Disjoint IA IB := by
      rw [Finset.disjoint_left]
      intro j hjA hjB
      have h1 := (Finset.mem_filter.mp hjA).2
      have h2 := (Finset.mem_filter.mp hjB).2
      exact state_distinct.2.1 (h1.symm.trans h2)
    have hb_canon : ∀ j : Fin h, canon4 (b j) = b j := by
      rcases hne with ⟨v₀, hv₀⟩
      have hfv := (Finset.mem_filter.mp hv₀).2
      intro j
      rw [← congr_fun hfv j]
      generalize v₀ j = q; revert q; decide
    -- Bijection between `fiber` and `(IA → Fin 2) × (IB → Fin 2)`.
    let mkV : (IA → Fin 2) × (IB → Fin 2) → (Fin h → (Fin 4 → Fin 2)) := fun p j =>
      if hA : j ∈ IA then
        if p.1 ⟨j, hA⟩ = 1 then stateA1 else stateA0
      else if hB : j ∈ IB then
        if p.2 ⟨j, hB⟩ = 1 then stateB1 else stateB0
      else b j
    have hmkV_mem : ∀ p, mkV p ∈ fiber := by
      intro p
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and]
      funext j
      simp only [mkV]
      by_cases hA : j ∈ IA
      · simp only [hA, ↓reduceDIte]
        have hbj : b j = stateA0 := (Finset.mem_filter.mp hA).2
        rw [hbj]
        split_ifs <;> decide
      · simp only [hA, ↓reduceDIte]
        by_cases hB : j ∈ IB
        · simp only [hB, ↓reduceDIte]
          have hbj : b j = stateB0 := (Finset.mem_filter.mp hB).2
          rw [hbj]
          split_ifs <;> decide
        · simp only [hB, ↓reduceDIte]
          exact hb_canon j
    have hmkV_inj : Function.Injective mkV := by
      intro p₁ p₂ heq
      apply Prod.ext
      · funext ⟨j, hj⟩
        have h1 := congr_fun heq j
        simp only [mkV, hj, ↓reduceDIte] at h1
        have hlt1 := (p₁.1 ⟨j, hj⟩).isLt; have hlt2 := (p₂.1 ⟨j, hj⟩).isLt
        by_cases hp1 : p₁.1 ⟨j, hj⟩ = 1 <;> by_cases hp2 : p₂.1 ⟨j, hj⟩ = 1
        · rw [hp1, hp2]
        · simp only [hp1, hp2, ↓reduceIte] at h1; exact absurd h1.symm state_distinct.1
        · simp only [hp1, hp2, ↓reduceIte] at h1; exact absurd h1 state_distinct.1
        · apply Fin.ext
          have hn1 : (p₁.1 ⟨j, hj⟩ : ℕ) ≠ 1 := fun h => hp1 (Fin.ext h)
          have hn2 : (p₂.1 ⟨j, hj⟩ : ℕ) ≠ 1 := fun h => hp2 (Fin.ext h)
          omega
      · funext ⟨j, hj⟩
        have h1 := congr_fun heq j
        have hnotA : j ∉ IA := Finset.disjoint_right.mp hdisj hj
        simp only [mkV, hnotA, hj, ↓reduceDIte] at h1
        have hlt1 := (p₁.2 ⟨j, hj⟩).isLt; have hlt2 := (p₂.2 ⟨j, hj⟩).isLt
        by_cases hp1 : p₁.2 ⟨j, hj⟩ = 1 <;> by_cases hp2 : p₂.2 ⟨j, hj⟩ = 1
        · rw [hp1, hp2]
        · simp only [hp1, hp2, ↓reduceIte] at h1; exact absurd h1.symm state_distinct.2.2.2.2.2
        · simp only [hp1, hp2, ↓reduceIte] at h1; exact absurd h1 state_distinct.2.2.2.2.2
        · apply Fin.ext
          have hn1 : (p₁.2 ⟨j, hj⟩ : ℕ) ≠ 1 := fun h => hp1 (Fin.ext h)
          have hn2 : (p₂.2 ⟨j, hj⟩ : ℕ) ≠ 1 := fun h => hp2 (Fin.ext h)
          omega
    have hmkV_surj : ∀ v ∈ fiber, ∃ p, mkV p = v := by
      intro v hv
      have hfv := (Finset.mem_filter.mp hv).2
      refine ⟨(fun j => if v j.1 = stateA1 then 1 else 0,
        fun j => if v j.1 = stateB1 then 1 else 0), ?_⟩
      funext j
      have hcj : canon4 (v j) = b j := congr_fun hfv j
      simp only [mkV]
      by_cases hA : j ∈ IA
      · simp only [hA, ↓reduceDIte]
        have hbj : b j = stateA0 := (Finset.mem_filter.mp hA).2
        have hcases := (canon4_eq_A0_iff (v j)).mp (hcj.trans hbj)
        rcases hcases with hv0 | hv1
        · have hne : stateA0 ≠ stateA1 := state_distinct.1
          simp [hv0, hne]
        · simp [hv1]
      · simp only [hA, ↓reduceDIte]
        by_cases hB : j ∈ IB
        · simp only [hB, ↓reduceDIte]
          have hbj : b j = stateB0 := (Finset.mem_filter.mp hB).2
          have hcases := (canon4_eq_B0_iff (v j)).mp (hcj.trans hbj)
          rcases hcases with hv0 | hv1
          · have hne : stateB0 ≠ stateB1 := state_distinct.2.2.2.2.2
            simp [hv0, hne]
          · simp [hv1]
        · simp only [hB, ↓reduceDIte]
          have hneA : canon4 (v j) ≠ stateA0 := by
            rw [hcj]; intro h0; exact hA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
          have hneB : canon4 (v j) ≠ stateB0 := by
            rw [hcj]; intro h0; exact hB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
          rw [← hcj, canon4_eq_self_of_ne hneA hneB]
    have hfiber_eq : fiber = Finset.univ.image mkV := by
      ext v
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨hmkV_surj v, fun ⟨p, hp⟩ => hp ▸ hmkV_mem p⟩
    have hfiber_card : fiber.card = 2 ^ kA * 2 ^ kB := by
      rw [hfiber_eq, Finset.card_image_of_injective _ hmkV_inj, Finset.card_univ,
        Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_coe,
        Fintype.card_coe, Fintype.card_fin]
    -- Exact formula for `∑ tupleS1 h j (mkV p j)` in base `4 * h`.
    have hS1_eq : ∀ p : (IA → Fin 2) × (IB → Fin 2),
        ∑ j : Fin h, tupleS1 h j (mkV p j) =
          (∑ j : Fin h, tupleS1 h j (b j)) +
            2 * (∑ j : IA, (p.1 j : ℕ)) + 4 * h * (∑ j : IB, (p.2 j : ℕ)) := by
      intro p
      have hterm : ∀ j : Fin h, tupleS1 h j (mkV p j) = tupleS1 h j (b j) +
          (if hA : j ∈ IA then 2 * (p.1 ⟨j, hA⟩ : ℕ) else 0) +
          (if hB : j ∈ IB then 4 * h * (p.2 ⟨j, hB⟩ : ℕ) else 0) := by
        intro j
        simp only [mkV]
        by_cases hA : j ∈ IA
        · have hnotB : j ∉ IB := Finset.disjoint_left.mp hdisj hA
          have hbj : b j = stateA0 := (Finset.mem_filter.mp hA).2
          simp only [hA, hnotB, ↓reduceDIte, hbj, add_zero]
          have hlt := (p.1 ⟨j, hA⟩).isLt
          by_cases h1 : p.1 ⟨j, hA⟩ = 1
          · simp only [h1, ↓reduceIte, Fin.val_one, mul_one]; exact tupleS1_A1 h j
          · have h0 : (p.1 ⟨j, hA⟩ : ℕ) = 0 := by
              have : (p.1 ⟨j, hA⟩ : ℕ) ≠ 1 := fun h => h1 (Fin.ext h); omega
            simp [h1, h0]
        · by_cases hB : j ∈ IB
          · have hbj : b j = stateB0 := (Finset.mem_filter.mp hB).2
            simp only [hA, hB, ↓reduceDIte, hbj, add_zero]
            have hlt := (p.2 ⟨j, hB⟩).isLt
            by_cases h1 : p.2 ⟨j, hB⟩ = 1
            · simp only [h1, ↓reduceIte, Fin.val_one, mul_one]; exact tupleS1_B1 h j
            · have h0 : (p.2 ⟨j, hB⟩ : ℕ) = 0 := by
                have : (p.2 ⟨j, hB⟩ : ℕ) ≠ 1 := fun h => h1 (Fin.ext h); omega
              simp [h1, h0]
          · simp [hA, hB]
      simp_rw [hterm, Finset.sum_add_distrib]
      have hsumA : ∑ j : Fin h, (if hA : j ∈ IA then 2 * (p.1 ⟨j, hA⟩ : ℕ) else 0) =
          2 * ∑ j : IA, (p.1 j : ℕ) := by
        rw [Finset.mul_sum]
        calc ∑ j : Fin h, (if hA : j ∈ IA then 2 * (p.1 ⟨j, hA⟩ : ℕ) else 0)
            = ∑ j ∈ IA, (if hA : j ∈ IA then 2 * (p.1 ⟨j, hA⟩ : ℕ) else 0) :=
              (Finset.sum_subset (Finset.subset_univ IA) fun j _ hj => by simp [hj]).symm
          _ = ∑ j : IA, 2 * (p.1 j : ℕ) :=
              Finset.sum_bij (fun j hA => (⟨j, hA⟩ : IA)) (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => congr_arg Subtype.val h)
                (fun j _ => ⟨j.1, j.2, rfl⟩) (fun j hA => by simp [hA])
      have hsumB : ∑ j : Fin h, (if hB : j ∈ IB then 4 * h * (p.2 ⟨j, hB⟩ : ℕ) else 0) =
          4 * h * ∑ j : IB, (p.2 j : ℕ) := by
        rw [Finset.mul_sum]
        calc ∑ j : Fin h, (if hB : j ∈ IB then 4 * h * (p.2 ⟨j, hB⟩ : ℕ) else 0)
            = ∑ j ∈ IB, (if hB : j ∈ IB then 4 * h * (p.2 ⟨j, hB⟩ : ℕ) else 0) :=
              (Finset.sum_subset (Finset.subset_univ IB) fun j _ hj => by simp [hj]).symm
          _ = ∑ j : IB, 4 * h * (p.2 j : ℕ) :=
              Finset.sum_bij (fun j hB => (⟨j, hB⟩ : IB)) (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => congr_arg Subtype.val h)
                (fun j _ => ⟨j.1, j.2, rfl⟩) (fun j hB => by simp [hB])
      rw [hsumA, hsumB]
    -- Uniqueness of `(uA, uB)` on the fiber hitting `c₁`:
    set base := ∑ j : Fin h, tupleS1 h j (b j)
    by_cases hhit : (fiber.filter fun v => ∑ j : Fin h, tupleS1 h j (v j) = c₁).Nonempty
    · rcases hhit with ⟨v₀, hv₀⟩
      rw [Finset.mem_filter] at hv₀
      obtain ⟨p₀, rfl⟩ := hmkV_surj v₀ hv₀.1
      set uA₀ := ∑ j : IA, (p₀.1 j : ℕ)
      set uB₀ := ∑ j : IB, (p₀.2 j : ℕ)
      have hhit_sub : (fiber.filter fun v => ∑ j : Fin h, tupleS1 h j (v j) = c₁).card ≤
          (Finset.univ.filter fun x : IA → Fin 2 => ∑ j : IA, (x j : ℕ) = uA₀).card *
          (Finset.univ.filter fun y : IB → Fin 2 => ∑ j : IB, (y j : ℕ) = uB₀).card := by
        rw [← Finset.card_product]
        have hsub : (fiber.filter fun v => ∑ j : Fin h, tupleS1 h j (v j) = c₁) ⊆
            ((Finset.univ.filter fun x : IA → Fin 2 => ∑ j : IA, (x j : ℕ) = uA₀) ×ˢ
             (Finset.univ.filter fun y : IB → Fin 2 => ∑ j : IB, (y j : ℕ) = uB₀)).image mkV := by
          intro v hv
          rw [Finset.mem_filter] at hv
          obtain ⟨p, rfl⟩ := hmkV_surj v hv.1
          rw [Finset.mem_image]
          refine ⟨p, ?_, rfl⟩
          rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
          have heq1 := (hS1_eq p).symm.trans (hv.2.trans (hv₀.2.symm.trans (hS1_eq p₀)))
          have huA_le : ∑ j : IA, (p.1 j : ℕ) ≤ h := by
            calc ∑ j : IA, (p.1 j : ℕ) ≤ ∑ _j : IA, 1 :=
                  Finset.sum_le_sum fun j _ => by have := (p.1 j).isLt; omega
              _ = kA := by simp [kA]
              _ ≤ h := by
                  calc kA ≤ (Finset.univ : Finset (Fin h)).card :=
                        Finset.card_le_card (Finset.filter_subset _ _)
                    _ = h := by simp
          have huA₀_le : uA₀ ≤ h := by
            calc uA₀ ≤ ∑ _j : IA, 1 :=
                  Finset.sum_le_sum fun j _ => by have := (p₀.1 j).isLt; omega
              _ = kA := by simp [kA]
              _ ≤ h := by
                  calc kA ≤ (Finset.univ : Finset (Fin h)).card :=
                        Finset.card_le_card (Finset.filter_subset _ _)
                    _ = h := by simp
          have hlin : 2 * (∑ j : IA, (p.1 j : ℕ)) + 4 * h * (∑ j : IB, (p.2 j : ℕ)) =
              2 * uA₀ + 4 * h * uB₀ := by
            rw [add_assoc, add_assoc] at heq1
            exact Nat.add_left_cancel heq1
          have huB_eq : ∑ j : IB, (p.2 j : ℕ) = uB₀ := by
            by_contra hneB
            rcases lt_or_gt_of_ne hneB with hlt | hgt
            · have h1 : 4 * h * (∑ j : IB, (p.2 j : ℕ) + 1) ≤ 4 * h * uB₀ :=
                Nat.mul_le_mul_left (4 * h) hlt
              have h2 : 4 * h * (∑ j : IB, (p.2 j : ℕ) + 1) =
                  4 * h * (∑ j : IB, (p.2 j : ℕ)) + 4 * h := by ring
              omega
            · have h1 : 4 * h * (uB₀ + 1) ≤ 4 * h * (∑ j : IB, (p.2 j : ℕ)) :=
                Nat.mul_le_mul_left (4 * h) hgt
              have h2 : 4 * h * (uB₀ + 1) = 4 * h * uB₀ + 4 * h := by ring
              omega
          have huA_eq : ∑ j : IA, (p.1 j : ℕ) = uA₀ := by rw [huB_eq] at hlin; omega
          exact ⟨⟨Finset.mem_univ _, huA_eq⟩, ⟨Finset.mem_univ _, huB_eq⟩⟩
        exact (Finset.card_le_card hsub).trans Finset.card_image_le
      -- Convert `IA → Fin 2` and `IB → Fin 2` to `Fin kA → Fin 2` and `Fin kB → Fin 2`.
      have hcardA : ((Finset.univ.filter fun x : IA → Fin 2 =>
          ∑ j : IA, (x j : ℕ) = uA₀).card : ℝ) / (2 : ℝ) ^ kA ≤ 1 / Real.sqrt (kA : ℝ) := by
        let eA : Fin kA ≃ IA := (Fintype.equivFinOfCardEq (Fintype.card_coe IA)).symm
        have hbi : (Finset.univ.filter fun x : IA → Fin 2 => ∑ j : IA, (x j : ℕ) = uA₀).card =
            (Finset.univ.filter fun x : Fin kA → Fin 2 => ∑ i : Fin kA, (x i : ℕ) = uA₀).card := by
          refine Finset.card_bij (fun x _ => x ∘ eA) ?_ ?_ ?_
          · intro x hx
            rw [Finset.mem_filter] at hx ⊢
            refine ⟨Finset.mem_univ _, ?_⟩
            rw [← hx.2]; exact Fintype.sum_equiv eA _ _ (fun _ => rfl)
          · intro x₁ _ x₂ _ h12; funext j
            have := congr_fun h12 (eA.symm j); simpa using this
          · intro y hy
            rw [Finset.mem_filter] at hy
            refine ⟨y ∘ eA.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · rw [← hy.2]; exact Fintype.sum_equiv eA.symm _ _ (fun _ => rfl)
            · funext i; simp
        rw [hbi]
        exact card_sum_eq_le hkA_pos uA₀
      have hcardB : ((Finset.univ.filter fun y : IB → Fin 2 =>
          ∑ j : IB, (y j : ℕ) = uB₀).card : ℝ) / (2 : ℝ) ^ kB ≤ 1 / Real.sqrt (kB : ℝ) := by
        let eB : Fin kB ≃ IB := (Fintype.equivFinOfCardEq (Fintype.card_coe IB)).symm
        have hbi : (Finset.univ.filter fun y : IB → Fin 2 => ∑ j : IB, (y j : ℕ) = uB₀).card =
            (Finset.univ.filter fun y : Fin kB → Fin 2 => ∑ i : Fin kB, (y i : ℕ) = uB₀).card := by
          refine Finset.card_bij (fun y _ => y ∘ eB) ?_ ?_ ?_
          · intro y hy
            rw [Finset.mem_filter] at hy ⊢
            refine ⟨Finset.mem_univ _, ?_⟩
            rw [← hy.2]; exact Fintype.sum_equiv eB _ _ (fun _ => rfl)
          · intro y₁ _ y₂ _ h12; funext j
            have := congr_fun h12 (eB.symm j); simpa using this
          · intro z hz
            rw [Finset.mem_filter] at hz
            refine ⟨z ∘ eB.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · rw [← hz.2]; exact Fintype.sum_equiv eB.symm _ _ (fun _ => rfl)
            · funext i; simp
        rw [hbi]
        exact card_sum_eq_le hkB_pos uB₀
      have h16kA : (h : ℝ) / 16 ≤ (kA : ℝ) := by
        have : h ≤ 16 * kA := by omega
        have hR : (h : ℝ) ≤ 16 * (kA : ℝ) := by exact_mod_cast this
        linarith
      have h16kB : (h : ℝ) / 16 ≤ (kB : ℝ) := by
        have : h ≤ 16 * kB := by omega
        have hR : (h : ℝ) ≤ 16 * (kB : ℝ) := by exact_mod_cast this
        linarith
      have hinv_prod : (1 / Real.sqrt (kA : ℝ)) * (1 / Real.sqrt (kB : ℝ)) ≤ 16 / (h : ℝ) := by
        have hsqA : Real.sqrt ((h : ℝ) / 16) ≤ Real.sqrt (kA : ℝ) := Real.sqrt_le_sqrt h16kA
        have hsqB : Real.sqrt ((h : ℝ) / 16) ≤ Real.sqrt (kB : ℝ) := Real.sqrt_le_sqrt h16kB
        have hpos : (0 : ℝ) < Real.sqrt ((h : ℝ) / 16) := Real.sqrt_pos.mpr (by positivity)
        have h1 : 1 / Real.sqrt (kA : ℝ) ≤ 1 / Real.sqrt ((h : ℝ) / 16) :=
          one_div_le_one_div_of_le hpos hsqA
        have h2 : 1 / Real.sqrt (kB : ℝ) ≤ 1 / Real.sqrt ((h : ℝ) / 16) :=
          one_div_le_one_div_of_le hpos hsqB
        calc (1 / Real.sqrt (kA : ℝ)) * (1 / Real.sqrt (kB : ℝ))
            ≤ (1 / Real.sqrt ((h : ℝ) / 16)) * (1 / Real.sqrt ((h : ℝ) / 16)) :=
              mul_le_mul h1 h2 (by positivity) (by positivity)
          _ = 1 / ((h : ℝ) / 16) := by
              rw [mul_comm, ← sq, div_pow, one_pow, Real.sq_sqrt (by positivity)]
          _ = 16 / (h : ℝ) := by field_simp
      have hcast_le : ((fiber.filter fun v => ∑ j : Fin h, tupleS1 h j (v j) = c₁).card : ℝ) ≤
          ((Finset.univ.filter fun x : IA → Fin 2 => ∑ j : IA, (x j : ℕ) = uA₀).card : ℝ) *
          ((Finset.univ.filter fun y : IB → Fin 2 => ∑ j : IB, (y j : ℕ) = uB₀).card : ℝ) := by
        exact_mod_cast hhit_sub
      have hprod_le : (((Finset.univ.filter fun x : IA → Fin 2 =>
            ∑ j : IA, (x j : ℕ) = uA₀).card : ℝ) / (2 : ℝ) ^ kA) *
          (((Finset.univ.filter fun y : IB → Fin 2 =>
            ∑ j : IB, (y j : ℕ) = uB₀).card : ℝ) / (2 : ℝ) ^ kB) ≤ 16 / (h : ℝ) :=
        (mul_le_mul hcardA hcardB (by positivity) (by positivity)).trans hinv_prod
      rw [hfiber_card]
      push_cast
      have hpos2 : (0 : ℝ) < (2 : ℝ) ^ kA * (2 : ℝ) ^ kB := by positivity
      calc ((fiber.filter fun v => ∑ j : Fin h, tupleS1 h j (v j) = c₁).card : ℝ)
          ≤ ((Finset.univ.filter fun x : IA → Fin 2 => ∑ j : IA, (x j : ℕ) = uA₀).card : ℝ) *
            ((Finset.univ.filter fun y : IB → Fin 2 => ∑ j : IB, (y j : ℕ) = uB₀).card : ℝ) :=
            hcast_le
        _ = ((((Finset.univ.filter fun x : IA → Fin 2 =>
                ∑ j : IA, (x j : ℕ) = uA₀).card : ℝ) / (2 : ℝ) ^ kA) *
             (((Finset.univ.filter fun y : IB → Fin 2 =>
                ∑ j : IB, (y j : ℕ) = uB₀).card : ℝ) / (2 : ℝ) ^ kB)) *
            ((2 : ℝ) ^ kA * (2 : ℝ) ^ kB) := by field_simp
        _ ≤ (16 / (h : ℝ)) * ((2 : ℝ) ^ kA * (2 : ℝ) ^ kB) :=
            mul_le_mul_of_nonneg_right hprod_le hpos2.le
    · rw [Finset.not_nonempty_iff_eq_empty.mp hhit, Finset.card_empty, Nat.cast_zero]
      positivity
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

/-- Joint `(S₀, S₁)` anti-concentration on `4 * h` bits via 4-tuple base-`4h` decomposition. -/
private lemma prob_4h_sum_and_weighted_sum_le {h : ℕ} (hh : 1 ≤ h) (c₀ c₁ : ℕ) :
    ((Finset.univ.filter fun v : Fin h → (Fin 4 → Fin 2) =>
        (∑ j : Fin h, tupleS0 (v j)) = c₀ ∧
        (∑ j : Fin h, tupleS1 h j (v j)) = c₁).card : ℝ) / (16 : ℝ) ^ h ≤
      2 * (3 / 4 : ℝ) ^ (h / 16) + 8 / ((h : ℝ) * Real.sqrt (h : ℝ)) := by
  let Good : Finset (Fin h → (Fin 4 → Fin 2)) :=
    Finset.univ.filter fun v =>
      h / 16 < (Finset.univ.filter fun j : Fin h => canon4 (v j) = stateA0).card ∧
      h / 16 < (Finset.univ.filter fun j : Fin h => canon4 (v j) = stateB0).card
  let BadA : Finset (Fin h → (Fin 4 → Fin 2)) :=
    Finset.univ.filter fun v =>
      (Finset.univ.filter fun j : Fin h => canon4 (v j) = stateA0).card ≤ h / 16
  let BadB : Finset (Fin h → (Fin 4 → Fin 2)) :=
    Finset.univ.filter fun v =>
      (Finset.univ.filter fun j : Fin h => canon4 (v j) = stateB0).card ≤ h / 16
  let Ev : Finset (Fin h → (Fin 4 → Fin 2)) :=
    Finset.univ.filter fun v =>
      (∑ j : Fin h, tupleS0 (v j)) = c₀ ∧ (∑ j : Fin h, tupleS1 h j (v j)) = c₁
  have hsplit_card : Ev.card ≤ (Ev ∩ Good).card + BadA.card + BadB.card := by
    have hsub : Ev ⊆ (Ev ∩ Good) ∪ (BadA ∪ BadB) := by
      intro v hv
      by_cases hG : v ∈ Good
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hv, hG⟩)
      · apply Finset.mem_union_right
        simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_lt] at hG
        rcases hG with hA | hB
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB⟩)
    calc Ev.card ≤ ((Ev ∩ Good) ∪ (BadA ∪ BadB)).card := Finset.card_le_card hsub
      _ ≤ (Ev ∩ Good).card + (BadA ∪ BadB).card := Finset.card_union_le _ _
      _ ≤ (Ev ∩ Good).card + (BadA.card + BadB.card) :=
          Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ = (Ev ∩ Good).card + BadA.card + BadB.card := by omega
  -- Bound `(Ev ∩ Good).card` by partitioning over canonical profiles `b = canon4 ∘ v`.
  let prof : (Fin h → (Fin 4 → Fin 2)) → (Fin h → (Fin 4 → Fin 2)) := fun v j => canon4 (v j)
  let Profs : Finset (Fin h → (Fin 4 → Fin 2)) :=
    Finset.univ.filter fun b =>
      (∑ j : Fin h, tupleS0 (b j)) = c₀ ∧
      h / 16 < (Finset.univ.filter fun j : Fin h => b j = stateA0).card ∧
      h / 16 < (Finset.univ.filter fun j : Fin h => b j = stateB0).card
  have hgood_part : ((Ev ∩ Good).card : ℝ) ≤
      (16 / (h : ℝ)) *
        ((Finset.univ.filter fun v : Fin h → (Fin 4 → Fin 2) =>
            ∑ j : Fin h, tupleS0 (v j) = c₀).card : ℝ) := by
    have hmaps : ∀ v ∈ Ev ∩ Good, prof v ∈ Profs := by
      intro v hv
      rw [Finset.mem_inter] at hv
      have hvE := (Finset.mem_filter.mp hv.1).2
      have hvG := (Finset.mem_filter.mp hv.2).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hvG.1, hvG.2⟩
      have h0 : ∑ j : Fin h, tupleS0 (canon4 (v j)) = ∑ j : Fin h, tupleS0 (v j) :=
        Finset.sum_congr rfl fun j _ => tupleS0_canon4 (v j)
      exact h0.trans hvE.1
    have hcard_eq : (Ev ∩ Good).card =
        ∑ b ∈ Profs, ((Ev ∩ Good).filter fun v => prof v = b).card :=
      Finset.card_eq_sum_card_fiberwise hmaps
    have hcard_S0 : (Finset.univ.filter fun v : Fin h → (Fin 4 → Fin 2) =>
        ∑ j : Fin h, tupleS0 (v j) = c₀).card ≥
        ∑ b ∈ Profs, (Finset.univ.filter fun v : Fin h → (Fin 4 → Fin 2) => prof v = b).card := by
      rw [← Finset.card_biUnion]
      · refine Finset.card_le_card fun v hv => ?_
        rcases Finset.mem_biUnion.mp hv with ⟨b, hb, hvb⟩
        have hbS0 := (Finset.mem_filter.mp hb).2.1
        have hpf := (Finset.mem_filter.mp hvb).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        calc ∑ j : Fin h, tupleS0 (v j) = ∑ j : Fin h, tupleS0 (canon4 (v j)) :=
              Finset.sum_congr rfl fun j _ => (tupleS0_canon4 (v j)).symm
          _ = ∑ j : Fin h, tupleS0 (b j) := by rw [← hpf]
          _ = c₀ := hbS0
      · intro b₁ _ b₂ _ hne
        exact Finset.disjoint_left.mpr fun v hv₁ hv₂ =>
          hne ((Finset.mem_filter.mp hv₁).2.symm.trans (Finset.mem_filter.mp hv₂).2)
    calc ((Ev ∩ Good).card : ℝ)
        = ∑ b ∈ Profs, (((Ev ∩ Good).filter fun v => prof v = b).card : ℝ) := by
          exact_mod_cast hcard_eq
      _ ≤ ∑ b ∈ Profs,
          (((Finset.univ.filter fun v : Fin h → (Fin 4 → Fin 2) => prof v = b).filter
            fun v => ∑ j : Fin h, tupleS1 h j (v j) = c₁).card : ℝ) := by
          refine Finset.sum_le_sum fun b _ => ?_
          exact_mod_cast Finset.card_le_card fun v hv => by
            simp only [Finset.mem_filter, Finset.mem_inter, Ev, Good, Finset.mem_univ,
              true_and] at hv ⊢
            exact ⟨hv.2, hv.1.1.2⟩
      _ ≤ ∑ b ∈ Profs, (16 / (h : ℝ)) *
          ((Finset.univ.filter fun v : Fin h → (Fin 4 → Fin 2) => prof v = b).card : ℝ) := by
          refine Finset.sum_le_sum fun b hb => ?_
          have hbP := (Finset.mem_filter.mp hb).2
          exact fiber_S1_bound hh b c₁ hbP.2.1 hbP.2.2
      _ = (16 / (h : ℝ)) * ∑ b ∈ Profs,
          ((Finset.univ.filter fun v : Fin h → (Fin 4 → Fin 2) => prof v = b).card : ℝ) := by
          rw [← Finset.mul_sum]
      _ ≤ (16 / (h : ℝ)) *
          ((Finset.univ.filter fun v : Fin h → (Fin 4 → Fin 2) =>
              ∑ j : Fin h, tupleS0 (v j) = c₀).card : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact_mod_cast hcard_S0
  -- Convert `tupleS0` count over `Fin h → (Fin 4 → Fin 2)` to `Fin (4 * h) → Fin 2`.
  have hS0_bound : ((Finset.univ.filter fun v : Fin h → (Fin 4 → Fin 2) =>
      ∑ j : Fin h, tupleS0 (v j) = c₀).card : ℝ) / (16 : ℝ) ^ h ≤
      1 / (2 * Real.sqrt (h : ℝ)) := by
    let e4h : (Fin h × Fin 4) ≃ Fin (4 * h) :=
      (Equiv.prodComm (Fin h) (Fin 4)).trans finProdFinEquiv
    have hcard_eq : (Finset.univ.filter fun v : Fin h → (Fin 4 → Fin 2) =>
        ∑ j : Fin h, tupleS0 (v j) = c₀).card =
        (Finset.univ.filter fun x : Fin (4 * h) → Fin 2 =>
          ∑ i : Fin (4 * h), (x i : ℕ) = c₀).card := by
      refine Finset.card_bij (fun v _ i => v (e4h.symm i).1 (e4h.symm i).2) ?_ ?_ ?_
      · intro v hv
        rw [Finset.mem_filter] at hv ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [← hv.2]
        calc ∑ i : Fin (4 * h), (v (e4h.symm i).1 (e4h.symm i).2 : ℕ)
            = ∑ p : Fin h × Fin 4, (v p.1 p.2 : ℕ) :=
              Fintype.sum_equiv e4h.symm _ _ (fun _ => rfl)
          _ = ∑ j : Fin h, ∑ a : Fin 4, (v j a : ℕ) := Fintype.sum_prod_type _
          _ = ∑ j : Fin h, tupleS0 (v j) := Finset.sum_congr rfl fun j _ => by
              simp only [tupleS0, Fin.sum_univ_four]
      · intro v₁ _ v₂ _ h12
        funext j a
        have := congr_fun h12 (e4h (j, a))
        simpa using this
      · intro x hx
        rw [Finset.mem_filter] at hx
        refine ⟨fun j a => x (e4h (j, a)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [← hx.2]
          calc ∑ j : Fin h, tupleS0 (fun a => x (e4h (j, a)))
              = ∑ j : Fin h, ∑ a : Fin 4, (x (e4h (j, a)) : ℕ) :=
                Finset.sum_congr rfl fun j _ => by simp only [tupleS0, Fin.sum_univ_four]
            _ = ∑ p : Fin h × Fin 4, (x (e4h p) : ℕ) :=
                (Fintype.sum_prod_type (fun p : Fin h × Fin 4 => (x (e4h p) : ℕ))).symm
            _ = ∑ i : Fin (4 * h), (x i : ℕ) := Fintype.sum_equiv e4h _ _ (fun _ => rfl)
        · funext i; simp
    rw [hcard_eq, show (16 : ℝ) ^ h = (2 : ℝ) ^ (4 * h) by rw [pow_mul]; norm_num]
    refine (card_sum_eq_le (by omega) c₀).trans_eq ?_
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by norm_num),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hBadA := tail_canon4_count_le h stateA0 sum_canon4_A0
  have hBadB := tail_canon4_count_le h stateB0 sum_canon4_B0
  have hsplitR : (Ev.card : ℝ) / (16 : ℝ) ^ h ≤
      ((Ev ∩ Good).card : ℝ) / (16 : ℝ) ^ h +
        (BadA.card : ℝ) / (16 : ℝ) ^ h + (BadB.card : ℝ) / (16 : ℝ) ^ h := by
    have hcast : (Ev.card : ℝ) ≤ ((Ev ∩ Good).card : ℝ) + (BadA.card : ℝ) + (BadB.card : ℝ) := by
      exact_mod_cast hsplit_card
    have h16 : (0 : ℝ) < (16 : ℝ) ^ h := by positivity
    rw [← add_div, ← add_div]
    exact div_le_div_of_nonneg_right hcast h16.le
  have hgood_div : ((Ev ∩ Good).card : ℝ) / (16 : ℝ) ^ h ≤
      8 / ((h : ℝ) * Real.sqrt (h : ℝ)) := by
    calc ((Ev ∩ Good).card : ℝ) / (16 : ℝ) ^ h
        ≤ ((16 / (h : ℝ)) *
            ((Finset.univ.filter fun v : Fin h → (Fin 4 → Fin 2) =>
                ∑ j : Fin h, tupleS0 (v j) = c₀).card : ℝ)) / (16 : ℝ) ^ h :=
          div_le_div_of_nonneg_right hgood_part (by positivity)
      _ = (16 / (h : ℝ)) *
          (((Finset.univ.filter fun v : Fin h → (Fin 4 → Fin 2) =>
              ∑ j : Fin h, tupleS0 (v j) = c₀).card : ℝ) / (16 : ℝ) ^ h) := by ring
      _ ≤ (16 / (h : ℝ)) * (1 / (2 * Real.sqrt (h : ℝ))) :=
          mul_le_mul_of_nonneg_left hS0_bound (by positivity)
      _ = 8 / ((h : ℝ) * Real.sqrt (h : ℝ)) := by
          have hh0 : (h : ℝ) ≠ 0 := by positivity
          have hsq0 : Real.sqrt (h : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
          field_simp [hh0, hsq0]
          norm_num
  linarith

/-- **Joint `(S₀, S₁)` Anti-Concentration Theorem (Zero-Integral)**:
For `N ≥ 4` and `h = N / 4`, the probability that `N` i.i.d. uniform `{0, 1}` bits simultaneously
satisfy `∑ x_i = c₀` and `∑ (i + 1) x_i = c₁` is at most
`2 * (3/4)^(h / 16) + 8 / (h * √h)`. -/
theorem prob_sum_and_weighted_sum_le {N : ℕ} (hN : 4 ≤ N) (c₀ c₁ : ℕ) :
    let h := N / 4
    ((Finset.univ.filter fun x : Fin N → Fin 2 =>
        (∑ i : Fin N, (x i : ℕ)) = c₀ ∧
        (∑ i : Fin N, ((i : ℕ) + 1) * (x i : ℕ)) = c₁).card : ℝ) / (2 : ℝ) ^ N ≤
      2 * (3 / 4 : ℝ) ^ (h / 16) + 8 / ((h : ℝ) * Real.sqrt (h : ℝ)) := by
  intro h
  have hh : 1 ≤ h := by omega
  set r := N - 4 * h
  have hNr : 4 * h + r = N := by omega
  -- Explicit bijection `(Fin h × Fin 4) ⊕ Fin r ≃ Fin N` pairing `(2j, 2j+1, 2j+2h, 2j+2h+1)`.
  let idxMain : Fin h → Fin 4 → Fin N := fun j a =>
    ⟨2 * (j : ℕ) + (if (a : ℕ) < 2 then (a : ℕ) else 2 * h + ((a : ℕ) - 2)), by
      have hj := j.isLt; have ha := a.isLt; split_ifs <;> omega⟩
  let idxRem : Fin r → Fin N := fun t => ⟨4 * h + (t : ℕ), by omega⟩
  let toN : (Fin h × Fin 4) ⊕ Fin r → Fin N
    | Sum.inl (j, a) => idxMain j a
    | Sum.inr t => idxRem t
  have htoN_inj : Function.Injective toN := by
    intro u₁ u₂ heq
    cases u₁ with
    | inl p₁ =>
      cases u₂ with
      | inl p₂ =>
        rcases p₁ with ⟨j₁, a₁⟩; rcases p₂ with ⟨j₂, a₂⟩
        have hv := congr_arg Fin.val heq
        simp only [toN, idxMain] at hv
        have ha₁ := a₁.isLt; have ha₂ := a₂.isLt
        have hj₁ := j₁.isLt; have hj₂ := j₂.isLt
        by_cases h1 : (a₁ : ℕ) < 2 <;> by_cases h2 : (a₂ : ℕ) < 2
        · simp only [h1, h2, ↓reduceIte] at hv
          have : (j₁ : ℕ) = (j₂ : ℕ) ∧ (a₁ : ℕ) = (a₂ : ℕ) := by omega
          exact congr_arg Sum.inl (Prod.ext (Fin.ext this.1) (Fin.ext this.2))
        · simp only [h1, h2, ↓reduceIte] at hv; omega
        · simp only [h1, h2, ↓reduceIte] at hv; omega
        · simp only [h1, h2, ↓reduceIte] at hv
          have : (j₁ : ℕ) = (j₂ : ℕ) ∧ (a₁ : ℕ) = (a₂ : ℕ) := by omega
          exact congr_arg Sum.inl (Prod.ext (Fin.ext this.1) (Fin.ext this.2))
      | inr t₂ =>
        rcases p₁ with ⟨j₁, a₁⟩
        have hv := congr_arg Fin.val heq
        simp only [toN, idxMain, idxRem] at hv
        have ha₁ := a₁.isLt; have hj₁ := j₁.isLt
        split_ifs at hv <;> omega
    | inr t₁ =>
      cases u₂ with
      | inl p₂ =>
        rcases p₂ with ⟨j₂, a₂⟩
        have hv := congr_arg Fin.val heq
        simp only [toN, idxMain, idxRem] at hv
        have ha₂ := a₂.isLt; have hj₂ := j₂.isLt
        split_ifs at hv <;> omega
      | inr t₂ =>
        have hv := congr_arg Fin.val heq
        simp only [toN, idxRem] at hv
        exact congr_arg Sum.inr (Fin.ext (by omega))
  have hcard_dom : Fintype.card ((Fin h × Fin 4) ⊕ Fin r) = Fintype.card (Fin N) := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; omega
  let eN : (Fin h × Fin 4) ⊕ Fin r ≃ Fin N :=
    Equiv.ofBijective toN ((Fintype.bijective_iff_injective_and_card toN).mpr ⟨htoN_inj, hcard_dom⟩)
  -- Express `S₀` and `S₁` under `(v, y) : (Fin h → Fin 4 → Fin 2) × (Fin r → Fin 2)`.
  let fromPair : (Fin h → Fin 4 → Fin 2) × (Fin r → Fin 2) → (Fin N → Fin 2) := fun p i =>
    match eN.symm i with
    | Sum.inl (j, a) => p.1 j a
    | Sum.inr t => p.2 t
  have hfrom_inj : Function.Injective fromPair := by
    intro p₁ p₂ heq
    apply Prod.ext
    · funext j a
      have := congr_fun heq (eN (Sum.inl (j, a)))
      simpa [fromPair] using this
    · funext t
      have := congr_fun heq (eN (Sum.inr t))
      simpa [fromPair] using this
  have hfrom_surj : Function.Surjective fromPair := by
    intro x
    refine ⟨(fun j a => x (eN (Sum.inl (j, a))), fun t => x (eN (Sum.inr t))), ?_⟩
    funext i
    simp only [fromPair]
    cases h : eN.symm i with
    | inl ja =>
      have h1 : eN (Sum.inl ja) = i := by rw [← h, Equiv.apply_symm_apply]
      simpa [h] using congr_arg x h1
    | inr t =>
      have h1 : eN (Sum.inr t) = i := by rw [← h, Equiv.apply_symm_apply]
      simpa [h] using congr_arg x h1
  have hS0_pair : ∀ v y, ∑ i : Fin N, (fromPair (v, y) i : ℕ) =
      (∑ j : Fin h, tupleS0 (v j)) + ∑ t : Fin r, (y t : ℕ) := by
    intro v y
    calc ∑ i : Fin N, (fromPair (v, y) i : ℕ)
        = ∑ u : (Fin h × Fin 4) ⊕ Fin r, (fromPair (v, y) (eN u) : ℕ) :=
          (Fintype.sum_equiv eN _ _ (fun _ => rfl)).symm
      _ = (∑ ja : Fin h × Fin 4, (v ja.1 ja.2 : ℕ)) + ∑ t : Fin r, (y t : ℕ) := by
          rw [Fintype.sum_sum_type]
          congr 1
          · refine Finset.sum_congr rfl fun ja _ => by simp [fromPair]
          · refine Finset.sum_congr rfl fun t _ => by simp [fromPair]
      _ = (∑ j : Fin h, tupleS0 (v j)) + ∑ t : Fin r, (y t : ℕ) := by
          congr 1; rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun j _ => by simp [tupleS0, Fin.sum_univ_four]
  have hS1_pair : ∀ v y, ∑ i : Fin N, ((i : ℕ) + 1) * (fromPair (v, y) i : ℕ) =
      (∑ j : Fin h, tupleS1 h j (v j)) + ∑ t : Fin r, (4 * h + (t : ℕ) + 1) * (y t : ℕ) := by
    intro v y
    calc ∑ i : Fin N, ((i : ℕ) + 1) * (fromPair (v, y) i : ℕ)
        = ∑ u : (Fin h × Fin 4) ⊕ Fin r,
            (((eN u : Fin N) : ℕ) + 1) * (fromPair (v, y) (eN u) : ℕ) :=
          (Fintype.sum_equiv eN _ _ (fun _ => rfl)).symm
      _ = (∑ ja : Fin h × Fin 4, (((idxMain ja.1 ja.2 : Fin N) : ℕ) + 1) * (v ja.1 ja.2 : ℕ)) +
            ∑ t : Fin r, (4 * h + (t : ℕ) + 1) * (y t : ℕ) := by
          rw [Fintype.sum_sum_type]
          congr 1
          · refine Finset.sum_congr rfl fun ja _ => ?_
            have h1 : fromPair (v, y) (eN (Sum.inl ja)) = v ja.1 ja.2 := by simp [fromPair]
            have h2 : eN (Sum.inl ja) = idxMain ja.1 ja.2 := rfl
            rw [h1, h2]
          · refine Finset.sum_congr rfl fun t _ => ?_
            have h1 : fromPair (v, y) (eN (Sum.inr t)) = y t := by simp [fromPair]
            have h2 : eN (Sum.inr t) = idxRem t := rfl
            rw [h1, h2]
      _ = (∑ j : Fin h, tupleS1 h j (v j)) + ∑ t : Fin r, (4 * h + (t : ℕ) + 1) * (y t : ℕ) := by
          congr 1; rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun j _ => by
            rw [Fin.sum_univ_four]
            have h0 : ((0 : Fin 4) : ℕ) = 0 := rfl
            have h1 : ((1 : Fin 4) : ℕ) = 1 := rfl
            have h2 : ((2 : Fin 4) : ℕ) = 2 := rfl
            have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
            simp only [tupleS1, idxMain, h0, h1, h2, h3,
              show (0 : ℕ) < 2 by decide, show (1 : ℕ) < 2 by decide,
              show ¬((2 : ℕ) < 2) by decide, show ¬((3 : ℕ) < 2) by decide, ↓reduceIte]
            ring
  -- Sum over `y : Fin r → Fin 2` and apply `prob_4h_sum_and_weighted_sum_le` to each fiber!
  have hcard_sum : (Finset.univ.filter fun x : Fin N → Fin 2 =>
      (∑ i : Fin N, (x i : ℕ)) = c₀ ∧
      (∑ i : Fin N, ((i : ℕ) + 1) * (x i : ℕ)) = c₁).card =
      ∑ y : Fin r → Fin 2,
        (Finset.univ.filter fun v : Fin h → (Fin 4 → Fin 2) =>
          (∑ j : Fin h, tupleS0 (v j)) + (∑ t : Fin r, (y t : ℕ)) = c₀ ∧
          (∑ j : Fin h, tupleS1 h j (v j)) +
            (∑ t : Fin r, (4 * h + (t : ℕ) + 1) * (y t : ℕ)) = c₁).card := by
    have hbi : (Finset.univ.filter fun x : Fin N → Fin 2 =>
        (∑ i : Fin N, (x i : ℕ)) = c₀ ∧
        (∑ i : Fin N, ((i : ℕ) + 1) * (x i : ℕ)) = c₁).card =
        (Finset.univ.filter fun p : (Fin h → Fin 4 → Fin 2) × (Fin r → Fin 2) =>
          (∑ j : Fin h, tupleS0 (p.1 j)) + (∑ t : Fin r, (p.2 t : ℕ)) = c₀ ∧
          (∑ j : Fin h, tupleS1 h j (p.1 j)) +
            (∑ t : Fin r, (4 * h + (t : ℕ) + 1) * (p.2 t : ℕ)) = c₁).card := by
      refine (Finset.card_bij (fun p _ => fromPair p) ?_ ?_ ?_).symm
      · intro p hp
        rw [Finset.mem_filter] at hp ⊢
        refine ⟨Finset.mem_univ _, ?_, ?_⟩
        · rw [hS0_pair]; exact hp.2.1
        · rw [hS1_pair]; exact hp.2.2
      · intro p₁ _ p₂ _ h12; exact hfrom_inj h12
      · intro x hx
        rcases hfrom_surj x with ⟨p, rfl⟩
        rw [Finset.mem_filter] at hx
        refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, rfl⟩
        · rw [← hS0_pair]; exact hx.2.1
        · rw [← hS1_pair]; exact hx.2.2
    rw [hbi]
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun y _ => ?_
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rcases hp with ⟨⟨h1, h2⟩, rfl⟩
      exact ⟨h1, h2⟩
    · intro p₁ hp₁ p₂ hp₂ h12
      have hy₁ := (Finset.mem_filter.mp hp₁).2
      have hy₂ := (Finset.mem_filter.mp hp₂).2
      exact Prod.ext h12 (hy₁.trans hy₂.symm)
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact ⟨(v, y), by simp [hv.1, hv.2], rfl⟩
  rw [hcard_sum, Nat.cast_sum, Finset.sum_div,
    show (2 : ℝ) ^ N = (2 : ℝ) ^ r * (16 : ℝ) ^ h by
      rw [← hNr, pow_add, mul_comm, show (2 : ℝ) ^ (4 * h) = (16 : ℝ) ^ h by
        rw [pow_mul]; norm_num]]
  calc ∑ y : Fin r → Fin 2,
        ((Finset.univ.filter fun v : Fin h → (Fin 4 → Fin 2) =>
          (∑ j : Fin h, tupleS0 (v j)) + (∑ t : Fin r, (y t : ℕ)) = c₀ ∧
          (∑ j : Fin h, tupleS1 h j (v j)) +
            (∑ t : Fin r, (4 * h + (t : ℕ) + 1) * (y t : ℕ)) = c₁).card : ℝ) /
          ((2 : ℝ) ^ r * (16 : ℝ) ^ h)
      ≤ ∑ _y : Fin r → Fin 2,
          ((2 : ℝ) ^ r)⁻¹ *
            (2 * (3 / 4 : ℝ) ^ (h / 16) + 8 / ((h : ℝ) * Real.sqrt (h : ℝ))) := by
        refine Finset.sum_le_sum fun y _ => ?_
        rw [div_mul_eq_div_div_swap, div_eq_inv_mul]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        by_cases hle : (∑ t : Fin r, (y t : ℕ)) ≤ c₀ ∧
            (∑ t : Fin r, (4 * h + (t : ℕ) + 1) * (y t : ℕ)) ≤ c₁
        · have heq : (Finset.univ.filter fun v : Fin h → (Fin 4 → Fin 2) =>
              (∑ j : Fin h, tupleS0 (v j)) + (∑ t : Fin r, (y t : ℕ)) = c₀ ∧
              (∑ j : Fin h, tupleS1 h j (v j)) +
                (∑ t : Fin r, (4 * h + (t : ℕ) + 1) * (y t : ℕ)) = c₁) =
            (Finset.univ.filter fun v : Fin h → (Fin 4 → Fin 2) =>
              (∑ j : Fin h, tupleS0 (v j)) = c₀ - (∑ t : Fin r, (y t : ℕ)) ∧
              (∑ j : Fin h, tupleS1 h j (v j)) =
                c₁ - (∑ t : Fin r, (4 * h + (t : ℕ) + 1) * (y t : ℕ))) := by
            ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          rw [heq]
          exact prob_4h_sum_and_weighted_sum_le hh _ _
        · have hemp : (Finset.univ.filter fun v : Fin h → (Fin 4 → Fin 2) =>
              (∑ j : Fin h, tupleS0 (v j)) + (∑ t : Fin r, (y t : ℕ)) = c₀ ∧
              (∑ j : Fin h, tupleS1 h j (v j)) +
                (∑ t : Fin r, (4 * h + (t : ℕ) + 1) * (y t : ℕ)) = c₁) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro v _; omega
          rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]
          positivity
    _ = 2 * (3 / 4 : ℝ) ^ (h / 16) + 8 / ((h : ℝ) * Real.sqrt (h : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc,
          mul_inv_cancel₀ (by positivity), one_mul]

/-! ### Part 3: Small-Order Regime (Case 2) Root-Count Upper Bound -/

/-- Conditioning on the `N = m / q` coordinates `j_t = (t + 1) * q - 1` where `r^(j_t + 1) = 1`,
for a small-order root `r : ZMod p` (`r^q = 1`, `2 ≤ q ≤ M`). -/
private lemma case2_root_bounds {m p q : ℕ} [NeZero p] (hp : p.Prime)
    (hq2 : 2 ≤ q) (hq_lt : q < p) (hm_sq : m ^ 2 < p) (hN4 : 4 ≤ m / q)
    {r : ZMod p} (_hr0 : r ≠ 0) (hrq : r ^ q = 1) :
    let N := m / q
    let h := N / 4
    (((2 : ℝ) ^ m)⁻¹ * ∑ b : Fin m → Fin 2,
        (if ((monicPoly fun j => (consOne b j : ℕ)).map
            (Int.castRingHom (ZMod p))).eval r = 0 then (1 : ℝ) else 0) ≤
        1 / Real.sqrt (N : ℝ)) ∧
    (((2 : ℝ) ^ m)⁻¹ * ∑ b : Fin m → Fin 2,
        (if ((monicPoly fun j => (consOne b j : ℕ)).map
            (Int.castRingHom (ZMod p))).eval r = 0 ∧
            ((monicPoly fun j => (consOne b j : ℕ)).map
            (Int.castRingHom (ZMod p))).derivative.eval r = 0
          then (1 : ℝ) else 0) ≤
        2 * (3 / 4 : ℝ) ^ (h / 16) + 8 / ((h : ℝ) * Real.sqrt (h : ℝ))) := by
  intro N h
  have : Fact p.Prime := ⟨hp⟩
  have hN_le_m : N ≤ m := Nat.div_le_self m q
  have hNq_le : N * q ≤ m := Nat.div_mul_le_self m q
  have hN1 : 1 ≤ N := by omega
  let idxJ : Fin N → Fin m := fun t => ⟨((t : ℕ) + 1) * q - 1, by
    have ht := t.isLt
    have h1 : ((t : ℕ) + 1) * q ≤ N * q := Nat.mul_le_mul_right q ht
    have hpos : 1 ≤ ((t : ℕ) + 1) * q := by nlinarith
    omega⟩
  have hidxJ_val : ∀ t : Fin N, ((idxJ t : Fin m) : ℕ) + 1 = ((t : ℕ) + 1) * q := by
    intro t
    have hpos : 1 ≤ ((t : ℕ) + 1) * q := by nlinarith
    simp only [idxJ]; omega
  have hidxJ_inj : Function.Injective idxJ := by
    intro t₁ t₂ h12
    have hv := congr_arg (fun x : Fin m => (x : ℕ) + 1) h12
    rw [hidxJ_val, hidxJ_val] at hv
    have hq0 : 0 < q := by omega
    have := Nat.eq_of_mul_eq_mul_right hq0 hv
    exact Fin.ext (by omega)
  let J : Finset (Fin m) := Finset.univ.image idxJ
  have hJ_card : J.card = N := by
    rw [Finset.card_image_of_injective _ hidxJ_inj, Finset.card_univ, Fintype.card_fin]
  let Out := {j : Fin m // j ∉ J}
  have hOut_card : Fintype.card Out = m - N := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hJ_card]
  -- Bijection `(Fin N → Fin 2) × (Out → Fin 2) ≃ (Fin m → Fin 2)`.
  let toM : Fin N ⊕ Out → Fin m
    | Sum.inl t => idxJ t
    | Sum.inr j => j.1
  have htoM_inj : Function.Injective toM := by
    intro u₁ u₂ heq
    cases u₁ with
    | inl t₁ =>
      cases u₂ with
      | inl t₂ => exact congr_arg Sum.inl (hidxJ_inj heq)
      | inr j₂ =>
        exfalso
        have h1 : idxJ t₁ = j₂.1 := heq
        exact j₂.2 (h1 ▸ Finset.mem_image_of_mem idxJ (Finset.mem_univ t₁))
    | inr j₁ =>
      cases u₂ with
      | inl t₂ =>
        exfalso
        have h1 : idxJ t₂ = j₁.1 := heq.symm
        exact j₁.2 (h1 ▸ Finset.mem_image_of_mem idxJ (Finset.mem_univ t₂))
      | inr j₂ => exact congr_arg Sum.inr (Subtype.ext heq)
  have hcard_sumM : Fintype.card (Fin N ⊕ Out) = Fintype.card (Fin m) := by
    rw [Fintype.card_sum, Fintype.card_fin, hOut_card, Fintype.card_fin]; omega
  let eM : Fin N ⊕ Out ≃ Fin m :=
    Equiv.ofBijective toM
      ((Fintype.bijective_iff_injective_and_card toM).mpr ⟨htoM_inj, hcard_sumM⟩)
  let mkB : (Fin N → Fin 2) × (Out → Fin 2) → (Fin m → Fin 2) := fun xy j =>
    match eM.symm j with
    | Sum.inl t => xy.1 t
    | Sum.inr o => xy.2 o
  have hmkB_bij : Function.Bijective mkB := by
    constructor
    · intro p₁ p₂ heq
      apply Prod.ext
      · funext t; have := congr_fun heq (eM (Sum.inl t)); simpa [mkB] using this
      · funext o; have := congr_fun heq (eM (Sum.inr o)); simpa [mkB] using this
    · intro b
      refine ⟨(fun t => b (eM (Sum.inl t)), fun o => b (eM (Sum.inr o))), ?_⟩
      funext j
      simp only [mkB]
      cases h : eM.symm j with
      | inl t =>
        have h1 : eM (Sum.inl t) = j := by rw [← h, Equiv.apply_symm_apply]
        simpa [h] using congr_arg b h1
      | inr o =>
        have h1 : eM (Sum.inr o) = j := by rw [← h, Equiv.apply_symm_apply]
        simpa [h] using congr_arg b h1
  let eB : (Fin N → Fin 2) × (Out → Fin 2) ≃ (Fin m → Fin 2) := Equiv.ofBijective mkB hmkB_bij
  -- Evaluate `f(r)` and `r * f'(r)` on `mkB (x, y)`.
  have hpow_J : ∀ t : Fin N, r ^ (((idxJ t : Fin m) : ℕ) + 1) = 1 := by
    intro t
    rw [hidxJ_val, mul_comm, pow_mul, hrq, one_pow]
  have hev_mkB : ∀ x y,
      ((monicPoly fun j => (consOne (mkB (x, y)) j : ℕ)).map
        (Int.castRingHom (ZMod p))).eval r =
      (1 + r ^ (m + 1) + ∑ o : Out, ((y o : ℕ) : ZMod p) * r ^ ((o.1 : ℕ) + 1)) +
        ((∑ t : Fin N, (x t : ℕ) : ℕ) : ZMod p) := by
    intro x y
    rw [eval_monicPoly_consOne]
    have hsum : ∑ j : Fin m, ((mkB (x, y) j : ℕ) : ZMod p) * r ^ ((j : ℕ) + 1) =
        ((∑ t : Fin N, (x t : ℕ) : ℕ) : ZMod p) +
          ∑ o : Out, ((y o : ℕ) : ZMod p) * r ^ ((o.1 : ℕ) + 1) := by
      calc ∑ j : Fin m, ((mkB (x, y) j : ℕ) : ZMod p) * r ^ ((j : ℕ) + 1)
          = ∑ u : Fin N ⊕ Out,
              ((mkB (x, y) (eM u) : ℕ) : ZMod p) * r ^ (((eM u : Fin m) : ℕ) + 1) :=
            (Fintype.sum_equiv eM _ _ (fun _ => rfl)).symm
        _ = (∑ t : Fin N, ((x t : ℕ) : ZMod p) * r ^ (((idxJ t : Fin m) : ℕ) + 1)) +
              ∑ o : Out, ((y o : ℕ) : ZMod p) * r ^ ((o.1 : ℕ) + 1) := by
            rw [Fintype.sum_sum_type]
            congr 1
            · refine Finset.sum_congr rfl fun t _ => ?_
              have h1 : mkB (x, y) (eM (Sum.inl t)) = x t := by simp [mkB]
              have h2 : eM (Sum.inl t) = idxJ t := rfl
              rw [h1, h2]
            · refine Finset.sum_congr rfl fun o _ => ?_
              have h1 : mkB (x, y) (eM (Sum.inr o)) = y o := by simp [mkB]
              have h2 : eM (Sum.inr o) = o.1 := rfl
              rw [h1, h2]
        _ = ((∑ t : Fin N, (x t : ℕ) : ℕ) : ZMod p) +
              ∑ o : Out, ((y o : ℕ) : ZMod p) * r ^ ((o.1 : ℕ) + 1) := by
            congr 1
            simp_rw [hpow_J, mul_one, Nat.cast_sum]
    rw [hsum]; ring
  have hdev_mkB : ∀ x y,
      r * ((monicPoly fun j => (consOne (mkB (x, y)) j : ℕ)).map
        (Int.castRingHom (ZMod p))).derivative.eval r =
      (((m + 1 : ℕ) : ZMod p) * r ^ (m + 1) +
        ∑ o : Out, (((o.1 : ℕ) + 1 : ℕ) : ZMod p) * ((y o : ℕ) : ZMod p) * r ^ ((o.1 : ℕ) + 1)) +
        (q : ZMod p) * ((∑ t : Fin N, ((t : ℕ) + 1) * (x t : ℕ) : ℕ) : ZMod p) := by
    intro x y
    rw [mul_eval_deriv_monicPoly_consOne]
    have hsum : ∑ j : Fin m, (((j : ℕ) + 1 : ℕ) : ZMod p) * ((mkB (x, y) j : ℕ) : ZMod p) *
          r ^ ((j : ℕ) + 1) =
        (q : ZMod p) * ((∑ t : Fin N, ((t : ℕ) + 1) * (x t : ℕ) : ℕ) : ZMod p) +
          ∑ o : Out, (((o.1 : ℕ) + 1 : ℕ) : ZMod p) * ((y o : ℕ) : ZMod p) *
            r ^ ((o.1 : ℕ) + 1) := by
      calc ∑ j : Fin m, (((j : ℕ) + 1 : ℕ) : ZMod p) * ((mkB (x, y) j : ℕ) : ZMod p) *
            r ^ ((j : ℕ) + 1)
          = ∑ u : Fin N ⊕ Out,
              ((((eM u : Fin m) : ℕ) + 1 : ℕ) : ZMod p) *
                ((mkB (x, y) (eM u) : ℕ) : ZMod p) * r ^ (((eM u : Fin m) : ℕ) + 1) :=
            (Fintype.sum_equiv eM _ _ (fun _ => rfl)).symm
        _ = (∑ t : Fin N, ((((idxJ t : Fin m) : ℕ) + 1 : ℕ) : ZMod p) *
              ((x t : ℕ) : ZMod p) * r ^ (((idxJ t : Fin m) : ℕ) + 1)) +
              ∑ o : Out, (((o.1 : ℕ) + 1 : ℕ) : ZMod p) * ((y o : ℕ) : ZMod p) *
                r ^ ((o.1 : ℕ) + 1) := by
            rw [Fintype.sum_sum_type]
            congr 1
            · refine Finset.sum_congr rfl fun t _ => ?_
              have h1 : mkB (x, y) (eM (Sum.inl t)) = x t := by simp [mkB]
              have h2 : eM (Sum.inl t) = idxJ t := rfl
              rw [h1, h2]
            · refine Finset.sum_congr rfl fun o _ => ?_
              have h1 : mkB (x, y) (eM (Sum.inr o)) = y o := by simp [mkB]
              have h2 : eM (Sum.inr o) = o.1 := rfl
              rw [h1, h2]
        _ = (q : ZMod p) * ((∑ t : Fin N, ((t : ℕ) + 1) * (x t : ℕ) : ℕ) : ZMod p) +
              ∑ o : Out, (((o.1 : ℕ) + 1 : ℕ) : ZMod p) * ((y o : ℕ) : ZMod p) *
                r ^ ((o.1 : ℕ) + 1) := by
            congr 1
            rw [Nat.cast_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [hpow_J, mul_one, hidxJ_val]
            push_cast; ring
    rw [hsum]; ring
  have hq_ne0 : (q : ZMod p) ≠ 0 := by
    intro h0
    have hdvd := (ZMod.natCast_eq_zero_iff q p).mp h0
    exact (Nat.not_dvd_of_pos_of_lt (by omega) hq_lt) hdvd
  have hS0_lt_p : ∀ x : Fin N → Fin 2, ∑ t : Fin N, (x t : ℕ) < p := by
    intro x
    have hle : ∑ t : Fin N, (x t : ℕ) ≤ N := by
      calc ∑ t : Fin N, (x t : ℕ) ≤ ∑ _t : Fin N, 1 :=
            Finset.sum_le_sum fun t _ => by have := (x t).isLt; omega
        _ = N := by simp
    have : N ≤ m ^ 2 := by nlinarith
    omega
  have hS1_lt_p : ∀ x : Fin N → Fin 2, ∑ t : Fin N, ((t : ℕ) + 1) * (x t : ℕ) < p := by
    intro x
    have hle : ∑ t : Fin N, ((t : ℕ) + 1) * (x t : ℕ) ≤ N * N := by
      calc ∑ t : Fin N, ((t : ℕ) + 1) * (x t : ℕ)
          ≤ ∑ _t : Fin N, N := Finset.sum_le_sum fun t _ => by
            have hx := (x t).isLt; have ht := t.isLt; nlinarith
        _ = N * N := by simp
    have : N * N ≤ m ^ 2 := by nlinarith
    omega
  have h2m_split : ((2 : ℝ) ^ m)⁻¹ = ((2 : ℝ) ^ (m - N))⁻¹ * ((2 : ℝ) ^ N)⁻¹ := by
    rw [← mul_inv, ← pow_add, Nat.sub_add_cancel hN_le_m]
  have hcard_out_fun : (Fintype.card (Out → Fin 2) : ℝ) = (2 : ℝ) ^ (m - N) := by
    rw [Fintype.card_fun, Fintype.card_fin, hOut_card]; push_cast; rfl
  constructor
  · -- Single root bound: `≤ 1 / √N`.
    rw [Fintype.sum_equiv eB.symm _ (fun xy =>
        if ((monicPoly fun j => (consOne (mkB xy) j : ℕ)).map
            (Int.castRingHom (ZMod p))).eval r = 0 then (1 : ℝ) else 0)
        (fun b => by
          have hb : mkB (eB.symm b) = b := eB.apply_symm_apply b
          rw [hb]),
      Fintype.sum_prod_type_right, h2m_split, mul_assoc, Finset.mul_sum]
    calc ((2 : ℝ) ^ (m - N))⁻¹ * ∑ y : Out → Fin 2, ((2 : ℝ) ^ N)⁻¹ *
            ∑ x : Fin N → Fin 2,
              (if ((monicPoly fun j => (consOne (mkB (x, y)) j : ℕ)).map
                  (Int.castRingHom (ZMod p))).eval r = 0 then (1 : ℝ) else 0)
        ≤ ((2 : ℝ) ^ (m - N))⁻¹ * ∑ _y : Out → Fin 2, (1 / Real.sqrt (N : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) (by positivity)
          set c₀ : ℕ := (-(1 + r ^ (m + 1) +
            ∑ o : Out, ((y o : ℕ) : ZMod p) * r ^ ((o.1 : ℕ) + 1))).val
          have hsub : ∑ x : Fin N → Fin 2,
              (if ((monicPoly fun j => (consOne (mkB (x, y)) j : ℕ)).map
                  (Int.castRingHom (ZMod p))).eval r = 0 then (1 : ℝ) else 0) ≤
              ((Finset.univ.filter fun x : Fin N → Fin 2 =>
                ∑ t : Fin N, (x t : ℕ) = c₀).card : ℝ) := by
            rw [Finset.sum_boole]
            refine Nat.cast_le.mpr (Finset.card_le_card fun x hx => ?_)
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            rw [hev_mkB] at hx
            have hmod : ((∑ t : Fin N, (x t : ℕ) : ℕ) : ZMod p) =
                -(1 + r ^ (m + 1) + ∑ o : Out, ((y o : ℕ) : ZMod p) * r ^ ((o.1 : ℕ) + 1)) := by
              linear_combination hx
            have hval := congr_arg ZMod.val hmod
            rwa [ZMod.val_natCast_of_lt (hS0_lt_p x)] at hval
          calc ((2 : ℝ) ^ N)⁻¹ * ∑ x : Fin N → Fin 2, _
              ≤ ((2 : ℝ) ^ N)⁻¹ * ((Finset.univ.filter fun x : Fin N → Fin 2 =>
                  ∑ t : Fin N, (x t : ℕ) = c₀).card : ℝ) :=
                mul_le_mul_of_nonneg_left hsub (by positivity)
            _ = ((Finset.univ.filter fun x : Fin N → Fin 2 =>
                  ∑ t : Fin N, (x t : ℕ) = c₀).card : ℝ) / (2 : ℝ) ^ N := by ring
            _ ≤ 1 / Real.sqrt (N : ℝ) := card_sum_eq_le hN1 c₀
      _ = 1 / Real.sqrt (N : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_out_fun, ← mul_assoc,
            inv_mul_cancel₀ (by positivity), one_mul]
  · -- Double root bound: `≤ 2 * (3/4)^(h/16) + 8 / (h * √h)`.
    rw [Fintype.sum_equiv eB.symm _ (fun xy =>
        if ((monicPoly fun j => (consOne (mkB xy) j : ℕ)).map
            (Int.castRingHom (ZMod p))).eval r = 0 ∧
            ((monicPoly fun j => (consOne (mkB xy) j : ℕ)).map
            (Int.castRingHom (ZMod p))).derivative.eval r = 0
          then (1 : ℝ) else 0)
        (fun b => by
          have hb : mkB (eB.symm b) = b := eB.apply_symm_apply b
          rw [hb]),
      Fintype.sum_prod_type_right, h2m_split, mul_assoc, Finset.mul_sum]
    calc ((2 : ℝ) ^ (m - N))⁻¹ * ∑ y : Out → Fin 2, ((2 : ℝ) ^ N)⁻¹ *
            ∑ x : Fin N → Fin 2,
              (if ((monicPoly fun j => (consOne (mkB (x, y)) j : ℕ)).map
                  (Int.castRingHom (ZMod p))).eval r = 0 ∧
                  ((monicPoly fun j => (consOne (mkB (x, y)) j : ℕ)).map
                  (Int.castRingHom (ZMod p))).derivative.eval r = 0
                then (1 : ℝ) else 0)
        ≤ ((2 : ℝ) ^ (m - N))⁻¹ * ∑ _y : Out → Fin 2,
            (2 * (3 / 4 : ℝ) ^ (h / 16) + 8 / ((h : ℝ) * Real.sqrt (h : ℝ))) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) (by positivity)
          set c₀ : ℕ := (-(1 + r ^ (m + 1) +
            ∑ o : Out, ((y o : ℕ) : ZMod p) * r ^ ((o.1 : ℕ) + 1))).val
          set c₁ : ℕ := ((q : ZMod p)⁻¹ * (-(((m + 1 : ℕ) : ZMod p) * r ^ (m + 1) +
            ∑ o : Out, (((o.1 : ℕ) + 1 : ℕ) : ZMod p) *
              ((y o : ℕ) : ZMod p) * r ^ ((o.1 : ℕ) + 1)))).val
          have hsub : ∑ x : Fin N → Fin 2,
              (if ((monicPoly fun j => (consOne (mkB (x, y)) j : ℕ)).map
                  (Int.castRingHom (ZMod p))).eval r = 0 ∧
                  ((monicPoly fun j => (consOne (mkB (x, y)) j : ℕ)).map
                  (Int.castRingHom (ZMod p))).derivative.eval r = 0
                then (1 : ℝ) else 0) ≤
              ((Finset.univ.filter fun x : Fin N → Fin 2 =>
                (∑ t : Fin N, (x t : ℕ)) = c₀ ∧
                (∑ t : Fin N, ((t : ℕ) + 1) * (x t : ℕ)) = c₁).card : ℝ) := by
            rw [Finset.sum_boole]
            refine Nat.cast_le.mpr (Finset.card_le_card fun x hx => ?_)
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            rcases hx with ⟨hx0, hx1⟩
            constructor
            · rw [hev_mkB] at hx0
              have hmod : ((∑ t : Fin N, (x t : ℕ) : ℕ) : ZMod p) =
                  -(1 + r ^ (m + 1) + ∑ o : Out, ((y o : ℕ) : ZMod p) * r ^ ((o.1 : ℕ) + 1)) := by
                linear_combination hx0
              have hval := congr_arg ZMod.val hmod
              rwa [ZMod.val_natCast_of_lt (hS0_lt_p x)] at hval
            · have hr_dev : r * ((monicPoly fun j => (consOne (mkB (x, y)) j : ℕ)).map
                  (Int.castRingHom (ZMod p))).derivative.eval r = 0 := by rw [hx1, mul_zero]
              rw [hdev_mkB] at hr_dev
              have hq_mul : (q : ZMod p) *
                  ((∑ t : Fin N, ((t : ℕ) + 1) * (x t : ℕ) : ℕ) : ZMod p) =
                  -(((m + 1 : ℕ) : ZMod p) * r ^ (m + 1) +
                    ∑ o : Out, (((o.1 : ℕ) + 1 : ℕ) : ZMod p) *
                      ((y o : ℕ) : ZMod p) * r ^ ((o.1 : ℕ) + 1)) := by
                linear_combination hr_dev
              have hmod : ((∑ t : Fin N, ((t : ℕ) + 1) * (x t : ℕ) : ℕ) : ZMod p) =
                  (q : ZMod p)⁻¹ * (-(((m + 1 : ℕ) : ZMod p) * r ^ (m + 1) +
                    ∑ o : Out, (((o.1 : ℕ) + 1 : ℕ) : ZMod p) *
                      ((y o : ℕ) : ZMod p) * r ^ ((o.1 : ℕ) + 1))) := by
                rw [← hq_mul, ← mul_assoc, inv_mul_cancel₀ hq_ne0, one_mul]
              have hval := congr_arg ZMod.val hmod
              rwa [ZMod.val_natCast_of_lt (hS1_lt_p x)] at hval
          calc ((2 : ℝ) ^ N)⁻¹ * ∑ x : Fin N → Fin 2, _
              ≤ ((2 : ℝ) ^ N)⁻¹ * ((Finset.univ.filter fun x : Fin N → Fin 2 =>
                  (∑ t : Fin N, (x t : ℕ)) = c₀ ∧
                  (∑ t : Fin N, ((t : ℕ) + 1) * (x t : ℕ)) = c₁).card : ℝ) :=
                mul_le_mul_of_nonneg_left hsub (by positivity)
            _ = ((Finset.univ.filter fun x : Fin N → Fin 2 =>
                  (∑ t : Fin N, (x t : ℕ)) = c₀ ∧
                  (∑ t : Fin N, ((t : ℕ) + 1) * (x t : ℕ)) = c₁).card : ℝ) / (2 : ℝ) ^ N := by
                ring
            _ ≤ 2 * (3 / 4 : ℝ) ^ (h / 16) + 8 / ((h : ℝ) * Real.sqrt (h : ℝ)) :=
                prob_sum_and_weighted_sum_le hN4 c₀ c₁
      _ = 2 * (3 / 4 : ℝ) ^ (h / 16) + 8 / ((h : ℝ) * Real.sqrt (h : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_out_fun, ← mul_assoc,
            inv_mul_cancel₀ (by positivity), one_mul]

/-- Cardinality of small-order elements `r ∈ ZMod p \ {0, 1}` with `∃ q ∈ [1, M], r ^ q = 1`
is at most `M ^ 2`. -/
private lemma card_small_order_le {p M : ℕ} [NeZero p] (hp : p.Prime) :
    ((Finset.univ : Finset (ZMod p)).filter fun r =>
      r ≠ 0 ∧ r ≠ 1 ∧ ∃ q : ℕ, 1 ≤ q ∧ q ≤ M ∧ r ^ q = 1).card ≤ M ^ 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have hsub : ((Finset.univ : Finset (ZMod p)).filter fun r =>
      r ≠ 0 ∧ r ≠ 1 ∧ ∃ q : ℕ, 1 ≤ q ∧ q ≤ M ∧ r ^ q = 1) ⊆
      (Finset.Icc 2 M).biUnion fun q =>
        ((X ^ q - C (1 : ZMod p) : (ZMod p)[X]).roots.toFinset) := by
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    rcases hr with ⟨_, hr1, q, hq1, hqM, hrq⟩
    have hq2 : 2 ≤ q := by
      by_contra hlt
      have hqeq : q = 1 := by omega
      rw [hqeq, pow_one] at hrq
      exact hr1 hrq
    refine Finset.mem_biUnion.mpr ⟨q, Finset.mem_Icc.mpr ⟨hq2, hqM⟩, ?_⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots
      (Polynomial.monic_X_pow_sub_C (1 : ZMod p) (by omega : q ≠ 0)).ne_zero,
      Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, hrq, sub_self]
  calc ((Finset.univ : Finset (ZMod p)).filter _).card
      ≤ ((Finset.Icc 2 M).biUnion fun q =>
          (X ^ q - C (1 : ZMod p) : (ZMod p)[X]).roots.toFinset).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ q ∈ Finset.Icc 2 M, (X ^ q - C (1 : ZMod p) : (ZMod p)[X]).roots.toFinset.card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ Finset.Icc 2 M, M := by
        refine Finset.sum_le_sum fun q hq => ?_
        have hq2 := (Finset.mem_Icc.mp hq).1
        have hqM := (Finset.mem_Icc.mp hq).2
        calc (X ^ q - C (1 : ZMod p) : (ZMod p)[X]).roots.toFinset.card
            ≤ (X ^ q - C (1 : ZMod p) : (ZMod p)[X]).roots.card := Multiset.toFinset_card_le _
          _ ≤ (X ^ q - C (1 : ZMod p) : (ZMod p)[X]).natDegree := Polynomial.card_roots' _
          _ = q := Polynomial.natDegree_X_pow_sub_C
          _ ≤ M := hqM
    _ = (Finset.Icc 2 M).card * M := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ M * M := Nat.mul_le_mul_right M (by rw [Nat.card_Icc]; omega)
    _ = M ^ 2 := (sq M).symm

/-- Elementary quadratic-vs-exponential bound: for all `t : ℕ`, `t^2 * (3/4)^t ≤ 8`. -/
private lemma sq_mul_three_fourths_pow_le (t : ℕ) :
    (t : ℝ) ^ 2 * (3 / 4 : ℝ) ^ t ≤ 8 := by
  induction t with
  | zero => norm_num
  | succ k ih =>
    by_cases hk : k < 7
    · interval_cases k <;> norm_num
    · have hk7 : (7 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 7 ≤ k)
      have hratio : ((k : ℝ) + 1) ^ 2 * (3 / 4 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
      calc ((k + 1 : ℕ) : ℝ) ^ 2 * (3 / 4 : ℝ) ^ (k + 1)
          = (((k : ℝ) + 1) ^ 2 * (3 / 4 : ℝ)) * (3 / 4 : ℝ) ^ k := by
            push_cast; rw [pow_succ]; ring
        _ ≤ (k : ℝ) ^ 2 * (3 / 4 : ℝ) ^ k :=
            mul_le_mul_of_nonneg_right hratio (by positivity)
        _ ≤ 8 := ih

/-- Total contribution of all small-order `r ∈ ZMod p \ {0, 1}` (`ord_p(r) ≤ M`) to the average
root count of `monicPoly (consOne b)`. -/
theorem case2_avg_sum_le {m p M : ℕ} [NeZero p] (hp : p.Prime)
    (_hM_pos : 1 ≤ M) (hM_lt : M < p) (hm_sq : m ^ 2 < p) (hH_ge : 16 ≤ m / (4 * M)) :
    let S2 : Finset (ZMod p) := (Finset.univ : Finset (ZMod p)).filter fun r =>
      r ≠ 0 ∧ r ≠ 1 ∧ ∃ q : ℕ, 1 ≤ q ∧ q ≤ M ∧ r ^ q = 1
    let N₀ := m / M
    let h₀ := N₀ / 4
    ((2 : ℝ) ^ m)⁻¹ *
      ∑ b : Fin m → Fin 2, ∑ r ∈ S2,
        ((if ((monicPoly fun j => (consOne b j : ℕ)).map
            (Int.castRingHom (ZMod p))).eval r = 0 then (1 : ℝ) else 0) +
         ((m + 1 : ℕ) : ℝ) *
           (if ((monicPoly fun j => (consOne b j : ℕ)).map
               (Int.castRingHom (ZMod p))).eval r = 0 ∧
               ((monicPoly fun j => (consOne b j : ℕ)).map
               (Int.castRingHom (ZMod p))).derivative.eval r = 0
            then (1 : ℝ) else 0)) ≤
      (M : ℝ) ^ 2 * (1 / Real.sqrt (N₀ : ℝ) +
        ((m + 1 : ℕ) : ℝ) * (16 / ((h₀ / 16 : ℕ) : ℝ) ^ 2 +
          8 / ((h₀ : ℝ) * Real.sqrt (h₀ : ℝ)))) := by
  intro S2 N₀ h₀
  have hh₀_ge : 16 ≤ h₀ := by
    have : h₀ = m / (4 * M) := by dsimp only [h₀, N₀]; rw [Nat.div_div_eq_div_mul, mul_comm M 4]
    omega
  have hN₀_ge : 64 ≤ N₀ := by omega
  have ht₀_pos : (0 : ℝ) < ((h₀ / 16 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < h₀ / 16)
  rw [Finset.sum_comm, Finset.mul_sum]
  have hr_bound : ∀ r ∈ S2,
      ((2 : ℝ) ^ m)⁻¹ * ∑ b : Fin m → Fin 2,
        ((if ((monicPoly fun j => (consOne b j : ℕ)).map
            (Int.castRingHom (ZMod p))).eval r = 0 then (1 : ℝ) else 0) +
         ((m + 1 : ℕ) : ℝ) *
           (if ((monicPoly fun j => (consOne b j : ℕ)).map
               (Int.castRingHom (ZMod p))).eval r = 0 ∧
               ((monicPoly fun j => (consOne b j : ℕ)).map
               (Int.castRingHom (ZMod p))).derivative.eval r = 0
            then (1 : ℝ) else 0)) ≤
        1 / Real.sqrt (N₀ : ℝ) +
          ((m + 1 : ℕ) : ℝ) * (16 / ((h₀ / 16 : ℕ) : ℝ) ^ 2 +
            8 / ((h₀ : ℝ) * Real.sqrt (h₀ : ℝ))) := by
    intro r hrS2
    simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at hrS2
    rcases hrS2 with ⟨hr0, hr1, q, hq1, hqM, hrq⟩
    have hq2 : 2 ≤ q := by
      by_contra hlt; have hqeq : q = 1 := by omega
      rw [hqeq, pow_one] at hrq; exact hr1 hrq
    have hN_ge : N₀ ≤ m / q := Nat.div_le_div_left hqM (by omega)
    have hh_ge : h₀ ≤ (m / q) / 4 := Nat.div_le_div_right hN_ge
    have ht_ge : h₀ / 16 ≤ ((m / q) / 4) / 16 := Nat.div_le_div_right hh_ge
    obtain ⟨hP1, hP2⟩ := case2_root_bounds hp hq2 (by omega) hm_sq (by omega) hr0 hrq
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add, ← mul_assoc,
      mul_comm (((2 : ℝ) ^ m)⁻¹), mul_assoc]
    have h1 : 1 / Real.sqrt ((m / q : ℕ) : ℝ) ≤ 1 / Real.sqrt (N₀ : ℝ) :=
      one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < N₀)))
        (Real.sqrt_le_sqrt (by exact_mod_cast hN_ge))
    have h2 : 2 * (3 / 4 : ℝ) ^ (((m / q) / 4) / 16) ≤ 16 / ((h₀ / 16 : ℕ) : ℝ) ^ 2 := by
      have hpow : (3 / 4 : ℝ) ^ (((m / q) / 4) / 16) ≤ (3 / 4 : ℝ) ^ (h₀ / 16) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) ht_ge
      have hsq := sq_mul_three_fourths_pow_le (h₀ / 16)
      have hdiv : (3 / 4 : ℝ) ^ (h₀ / 16) ≤ 8 / ((h₀ / 16 : ℕ) : ℝ) ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos ht₀_pos), mul_comm]; exact hsq
      calc 2 * (3 / 4 : ℝ) ^ (((m / q) / 4) / 16)
          ≤ 2 * (8 / ((h₀ / 16 : ℕ) : ℝ) ^ 2) := by linarith
        _ = 16 / ((h₀ / 16 : ℕ) : ℝ) ^ 2 := by ring
    have h3 : 8 / ((((m / q) / 4 : ℕ) : ℝ) * Real.sqrt (((m / q) / 4 : ℕ) : ℝ)) ≤
        8 / ((h₀ : ℝ) * Real.sqrt (h₀ : ℝ)) := by
      refine div_le_div_of_nonneg_left (by norm_num)
        (mul_pos (by exact_mod_cast (by omega : 0 < h₀))
          (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < h₀)))) ?_
      exact mul_le_mul (by exact_mod_cast hh_ge) (Real.sqrt_le_sqrt (by exact_mod_cast hh_ge))
        (Real.sqrt_nonneg _) (by positivity)
    have hP2' := hP2.trans (add_le_add h2 h3)
    have hmul := mul_le_mul_of_nonneg_left hP2' (Nat.cast_nonneg (m + 1))
    linarith [hP1, h1, hmul]
  calc ∑ r ∈ S2, ((2 : ℝ) ^ m)⁻¹ * ∑ b : Fin m → Fin 2, _
      ≤ ∑ _r ∈ S2, (1 / Real.sqrt (N₀ : ℝ) +
          ((m + 1 : ℕ) : ℝ) * (16 / ((h₀ / 16 : ℕ) : ℝ) ^ 2 +
            8 / ((h₀ : ℝ) * Real.sqrt (h₀ : ℝ)))) := Finset.sum_le_sum hr_bound
    _ = (S2.card : ℝ) * (1 / Real.sqrt (N₀ : ℝ) +
          ((m + 1 : ℕ) : ℝ) * (16 / ((h₀ / 16 : ℕ) : ℝ) ^ 2 +
            8 / ((h₀ : ℝ) * Real.sqrt (h₀ : ℝ)))) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (M : ℝ) ^ 2 * (1 / Real.sqrt (N₀ : ℝ) +
          ((m + 1 : ℕ) : ℝ) * (16 / ((h₀ / 16 : ℕ) : ℝ) ^ 2 +
            8 / ((h₀ : ℝ) * Real.sqrt (h₀ : ℝ)))) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast card_small_order_le (p := p) (M := M) hp

/-! ### Part 4: Asymptotic Assembly — Full Mod-`p` Equidistribution Theorem -/

/-- Elementary `log` bound via `log(x^(1/100)) ≤ x^(1/100)`: for `x > 0`,
`Real.log x ≤ 100 * x ^ (1 / 100 : ℝ)`. -/
private lemma log_le_100_rpow {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 100 * x ^ (1 / 100 : ℝ) := by
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx (1 / 100 : ℝ))
  rw [Real.log_rpow hx] at h1
  linarith

/-- Clean algebraic error-sum bound extracted from `avg_rootCountMod_le_one_add` so every
inequality runs with tiny local context. -/
private lemma equidist_error_sum_le {n m p M : ℕ} {a δ : ℝ}
    (hn_ge : 10000 ≤ n) (hnm : n = m + 1) (hp_lo : n ^ 10 / 2 < p)
    (ha_ge1 : 1 ≤ a) (ha_pow100 : a ^ 100 = (n : ℝ))
    (ha25_ge_1e30 : (10 : ℝ) ^ 30 ≤ a ^ 25) (hδ_a25 : (10 : ℝ) ^ 30 / a ^ 25 ≤ δ)
    (hM_le : (M : ℝ) ≤ 4 * (10 : ℝ) ^ 7 * a ^ 2)
    (hN₀_ge : a ^ 98 / (10 : ℝ) ^ 9 ≤ ((m / M : ℕ) : ℝ)) :
    (1 + ((m + 1 : ℕ) : ℝ) / (p : ℝ) + ((m + 2 : ℕ) : ℝ) / (p : ℝ) ^ 2) +
      ((M : ℝ) ^ 2 * (1 / Real.sqrt ((m / M : ℕ) : ℝ) +
        ((m + 1 : ℕ) : ℝ) * (16 / ((((m / M) / 4) / 16 : ℕ) : ℝ) ^ 2 +
          8 / ((((m / M) / 4 : ℕ) : ℝ) * Real.sqrt (((m / M) / 4 : ℕ) : ℝ))))) ≤
      1 + δ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by
    have : 0 < n ^ 10 / 2 := by
      have : 2 ≤ n ^ 10 := le_trans (by omega : 2 ≤ n) (Nat.le_self_pow (by norm_num) n)
      omega
    exact_mod_cast (by omega : 0 < p)
  have ha_pow_mono : ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ → a ^ k₁ ≤ a ^ k₂ := fun _ _ h =>
    pow_le_pow_right₀ ha_ge1 h
  have ha98_ge : (10 : ℝ) ^ 30 ≤ a ^ 98 := le_trans ha25_ge_1e30 (ha_pow_mono 25 98 (by omega))
  have hM2 : (M : ℝ) ^ 2 ≤ 16 * (10 : ℝ) ^ 14 * a ^ 4 := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg M) hM_le 2
    have h2 : (4 * (10 : ℝ) ^ 7 * a ^ 2) ^ 2 = 16 * (10 : ℝ) ^ 14 * a ^ 4 := by ring
    linarith only [h1, h2]
  have hm1_eq : ((m + 1 : ℕ) : ℝ) = a ^ 100 := by rw [← hnm, ha_pow100]
  have hN₀_pos : (0 : ℝ) < ((m / M : ℕ) : ℝ) := by
    have : (0 : ℝ) < a ^ 98 / (10 : ℝ) ^ 9 := by positivity
    linarith only [this, hN₀_ge]
  -- Term 1: `(m+1)/p + (m+2)/p^2 ≤ δ / 4`.
  have herr1 : ((m + 1 : ℕ) : ℝ) / (p : ℝ) + ((m + 2 : ℕ) : ℝ) / (p : ℝ) ^ 2 ≤ δ / 4 := by
    have hp_ge_n2 : (n : ℝ) ^ 2 ≤ (p : ℝ) := by
      have hnat : n ^ 2 * 2 + 2 ≤ n ^ 10 := by
        have h1 : n ^ 3 ≤ n ^ 10 := Nat.pow_le_pow_right (by omega) (by omega)
        have h2 : n ^ 2 * 2 + 2 ≤ n ^ 3 := by
          have : n ^ 3 = n ^ 2 * n := by ring
          nlinarith only [this, hn_ge, Nat.zero_le (n ^ 2)]
        omega
      have : n ^ 2 ≤ p := by omega
      exact_mod_cast this
    have h1 : ((m + 1 : ℕ) : ℝ) / (p : ℝ) ≤ 1 / (n : ℝ) := by
      rw [← hnm, div_le_div_iff₀ hp_pos hn_pos, one_mul, ← sq]; exact hp_ge_n2
    have h2 : ((m + 2 : ℕ) : ℝ) / (p : ℝ) ^ 2 ≤ 2 / (n : ℝ) := by
      have hm2 : ((m + 2 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
        have : (n : ℝ) = (m : ℝ) + 1 := by exact_mod_cast hnm
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        push_cast; linarith only [this, ‹(n : ℝ) = (m : ℝ) + 1›]
      have hn_le_p : (n : ℝ) ≤ (p : ℝ) := by
        have : (n : ℝ) ≤ (n : ℝ) ^ 2 := le_self_pow₀ (by exact_mod_cast (by omega : 1 ≤ n))
          (by norm_num)
        linarith only [this, hp_ge_n2]
      have hp2 : (n : ℝ) ^ 2 ≤ (p : ℝ) ^ 2 := pow_le_pow_left₀ hn_pos.le hn_le_p 2
      rw [div_le_div_iff₀ (sq_pos_of_pos hp_pos) hn_pos]
      nlinarith only [hm2, hp2, hn_pos]
    have hinv_n : 3 / (n : ℝ) ≤ δ / 4 := by
      have ha_ge : a ^ 25 ≤ (n : ℝ) := by rw [← ha_pow100]; exact ha_pow_mono 25 100 (by omega)
      have hdiv : 3 / (n : ℝ) ≤ 3 / a ^ 25 :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) ha_ge
      have hcmp : 3 / a ^ 25 ≤ ((10 : ℝ) ^ 30 / a ^ 25) / 4 := by
        rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have ha25p : (0 : ℝ) < a ^ 25 := by positivity
        nlinarith only [ha25p]
      linarith only [hdiv, hcmp, hδ_a25]
    have hadd : 1 / (n : ℝ) + 2 / (n : ℝ) = 3 / (n : ℝ) := by ring
    linarith only [h1, h2, hinv_n, hadd]
  -- Term 2: `M^2 / √(m / M) ≤ δ / 4`.
  have herr2 : (M : ℝ) ^ 2 * (1 / Real.sqrt ((m / M : ℕ) : ℝ)) ≤ δ / 4 := by
    have hsq_ge : a ^ 49 / (10 : ℝ) ^ 5 ≤ Real.sqrt ((m / M : ℕ) : ℝ) := by
      have hsq_eq : (a ^ 49 / (10 : ℝ) ^ 5) ^ 2 = a ^ 98 / (10 : ℝ) ^ 10 := by ring
      have hdiv_le : a ^ 98 / (10 : ℝ) ^ 10 ≤ a ^ 98 / (10 : ℝ) ^ 9 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by norm_num)
      calc a ^ 49 / (10 : ℝ) ^ 5
          = Real.sqrt ((a ^ 49 / (10 : ℝ) ^ 5) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt ((m / M : ℕ) : ℝ) :=
            Real.sqrt_le_sqrt (by linarith only [hsq_eq, hdiv_le, hN₀_ge])
    have hfrac : (M : ℝ) ^ 2 * (1 / Real.sqrt ((m / M : ℕ) : ℝ)) ≤
        (16 * (10 : ℝ) ^ 19) / a ^ 45 := by
      rw [mul_one_div, div_le_div_iff₀ (Real.sqrt_pos.mpr hN₀_pos) (by positivity)]
      calc (M : ℝ) ^ 2 * a ^ 45 ≤ (16 * (10 : ℝ) ^ 14 * a ^ 4) * a ^ 45 :=
            mul_le_mul_of_nonneg_right hM2 (by positivity)
        _ = (16 * (10 : ℝ) ^ 19) * (a ^ 49 / (10 : ℝ) ^ 5) := by ring
        _ ≤ (16 * (10 : ℝ) ^ 19) * Real.sqrt ((m / M : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hsq_ge (by positivity)
    have h1 : (16 * (10 : ℝ) ^ 19) / a ^ 45 ≤ (16 * (10 : ℝ) ^ 19) / a ^ 25 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (ha_pow_mono 25 45 (by omega))
    have h2 : (16 * (10 : ℝ) ^ 19) / a ^ 25 ≤ ((10 : ℝ) ^ 30 / a ^ 25) / 4 := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have ha25p : (0 : ℝ) < a ^ 25 := by positivity
      nlinarith only [ha25p]
    linarith only [hfrac, h1, h2, hδ_a25]
  -- Lower bounds on `h₀ = (m / M) / 4` and `t₀ = h₀ / 16`.
  have hh₀_ge_a98 : a ^ 98 / (10 : ℝ) ^ 10 ≤ (((m / M) / 4 : ℕ) : ℝ) := by
    have h1 : m / M < ((m / M) / 4 + 1) * 4 := by omega
    have h1R : ((m / M : ℕ) : ℝ) < ((((m / M) / 4 : ℕ) : ℝ) + 1) * 4 := by exact_mod_cast h1
    linarith only [h1R, hN₀_ge, ha98_ge]
  have ht₀_ge_a98 : a ^ 98 / (10 : ℝ) ^ 12 ≤ ((((m / M) / 4) / 16 : ℕ) : ℝ) := by
    have h1 : (m / M) / 4 < (((m / M) / 4) / 16 + 1) * 16 := by omega
    have h1R : (((m / M) / 4 : ℕ) : ℝ) < (((((m / M) / 4) / 16 : ℕ) : ℝ) + 1) * 16 := by
      exact_mod_cast h1
    linarith only [h1R, hh₀_ge_a98, ha98_ge]
  -- Term 3: `M^2 * (m + 1) * (16 / t₀^2) ≤ δ / 4`.
  have herr3 : (M : ℝ) ^ 2 * ((m + 1 : ℕ) : ℝ) *
      (16 / ((((m / M) / 4) / 16 : ℕ) : ℝ) ^ 2) ≤ δ / 4 := by
    have ht_pos : (0 : ℝ) < ((((m / M) / 4) / 16 : ℕ) : ℝ) := by
      have : (0 : ℝ) < a ^ 98 / (10 : ℝ) ^ 12 := by positivity
      linarith only [this, ht₀_ge_a98]
    have hsq_ge : (a ^ 98 / (10 : ℝ) ^ 12) ^ 2 ≤ ((((m / M) / 4) / 16 : ℕ) : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) ht₀_ge_a98 2
    have hle : (M : ℝ) ^ 2 * ((m + 1 : ℕ) : ℝ) *
        (16 / ((((m / M) / 4) / 16 : ℕ) : ℝ) ^ 2) ≤ (256 * (10 : ℝ) ^ 38) / a ^ 92 := by
      rw [hm1_eq, mul_div_assoc', div_le_div_iff₀ (sq_pos_of_pos ht_pos) (by positivity)]
      calc (M : ℝ) ^ 2 * a ^ 100 * 16 * a ^ 92
          = (M : ℝ) ^ 2 * (a ^ 100 * 16 * a ^ 92) := by ring
        _ ≤ (16 * (10 : ℝ) ^ 14 * a ^ 4) * (a ^ 100 * 16 * a ^ 92) :=
            mul_le_mul_of_nonneg_right hM2 (by positivity)
        _ = (256 * (10 : ℝ) ^ 38) * (a ^ 98 / (10 : ℝ) ^ 12) ^ 2 := by ring
        _ ≤ (256 * (10 : ℝ) ^ 38) * ((((m / M) / 4) / 16 : ℕ) : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq_ge (by positivity)
    have ha67 : (10 : ℝ) ^ 60 ≤ a ^ 67 := by
      have h50 : ((10 : ℝ) ^ 30) ^ 2 ≤ (a ^ 25) ^ 2 :=
        pow_le_pow_left₀ (by positivity) ha25_ge_1e30 2
      have h50_67 : (a ^ 25) ^ 2 ≤ a ^ 67 := by rw [← pow_mul]; exact ha_pow_mono 50 67 (by omega)
      have h60 : ((10 : ℝ) ^ 30) ^ 2 = (10 : ℝ) ^ 60 := by norm_num
      linarith only [h50, h50_67, h60]
    have h1 : (256 * (10 : ℝ) ^ 38) / a ^ 92 ≤ ((10 : ℝ) ^ 30 / a ^ 25) / 4 := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul : (10 : ℝ) ^ 60 * a ^ 25 ≤ a ^ 92 := by
        calc (10 : ℝ) ^ 60 * a ^ 25 ≤ a ^ 67 * a ^ 25 :=
              mul_le_mul_of_nonneg_right ha67 (by positivity)
          _ = a ^ 92 := by ring
      have ha25p : (0 : ℝ) < a ^ 25 := by positivity
      nlinarith only [hmul, ha25p]
    linarith only [hle, h1, hδ_a25]
  -- Term 4: `M^2 * (m + 1) * (8 / (h₀ * √h₀)) ≤ δ / 4`.
  have herr4 : (M : ℝ) ^ 2 * ((m + 1 : ℕ) : ℝ) *
      (8 / ((((m / M) / 4 : ℕ) : ℝ) * Real.sqrt (((m / M) / 4 : ℕ) : ℝ))) ≤ δ / 4 := by
    have hh_pos : (0 : ℝ) < (((m / M) / 4 : ℕ) : ℝ) := by
      have : (0 : ℝ) < a ^ 98 / (10 : ℝ) ^ 10 := by positivity
      linarith only [this, hh₀_ge_a98]
    have hsqh_ge : a ^ 49 / (10 : ℝ) ^ 5 ≤ Real.sqrt (((m / M) / 4 : ℕ) : ℝ) := by
      have hsq_eq : (a ^ 49 / (10 : ℝ) ^ 5) ^ 2 = a ^ 98 / (10 : ℝ) ^ 10 := by ring
      calc a ^ 49 / (10 : ℝ) ^ 5
          = Real.sqrt ((a ^ 49 / (10 : ℝ) ^ 5) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt (((m / M) / 4 : ℕ) : ℝ) :=
            Real.sqrt_le_sqrt (by rw [hsq_eq]; exact hh₀_ge_a98)
    have hprod_h : a ^ 147 / (10 : ℝ) ^ 15 ≤
        (((m / M) / 4 : ℕ) : ℝ) * Real.sqrt (((m / M) / 4 : ℕ) : ℝ) := by
      calc a ^ 147 / (10 : ℝ) ^ 15
          = (a ^ 98 / (10 : ℝ) ^ 10) * (a ^ 49 / (10 : ℝ) ^ 5) := by ring
        _ ≤ (((m / M) / 4 : ℕ) : ℝ) * Real.sqrt (((m / M) / 4 : ℕ) : ℝ) :=
            mul_le_mul hh₀_ge_a98 hsqh_ge (by positivity) hh_pos.le
    have hle : (M : ℝ) ^ 2 * ((m + 1 : ℕ) : ℝ) *
        (8 / ((((m / M) / 4 : ℕ) : ℝ) * Real.sqrt (((m / M) / 4 : ℕ) : ℝ))) ≤
        (128 * (10 : ℝ) ^ 29) / a ^ 43 := by
      rw [hm1_eq, mul_div_assoc',
        div_le_div_iff₀ (mul_pos hh_pos (Real.sqrt_pos.mpr hh_pos)) (by positivity)]
      calc (M : ℝ) ^ 2 * a ^ 100 * 8 * a ^ 43
          = (M : ℝ) ^ 2 * (a ^ 100 * 8 * a ^ 43) := by ring
        _ ≤ (16 * (10 : ℝ) ^ 14 * a ^ 4) * (a ^ 100 * 8 * a ^ 43) :=
            mul_le_mul_of_nonneg_right hM2 (by positivity)
        _ = (128 * (10 : ℝ) ^ 29) * (a ^ 147 / (10 : ℝ) ^ 15) := by ring
        _ ≤ (128 * (10 : ℝ) ^ 29) *
            ((((m / M) / 4 : ℕ) : ℝ) * Real.sqrt (((m / M) / 4 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hprod_h (by positivity)
    have ha18 : (10 : ℝ) ^ 15 ≤ a ^ 18 := by
      have hsq : ((10 : ℝ) ^ 15) ^ 2 ≤ (a ^ 18) ^ 2 := by
        calc ((10 : ℝ) ^ 15) ^ 2 = (10 : ℝ) ^ 30 := by norm_num
          _ ≤ a ^ 25 := ha25_ge_1e30
          _ ≤ a ^ 36 := ha_pow_mono 25 36 (by omega)
          _ = (a ^ 18) ^ 2 := by ring
      have ha18_nn : (0 : ℝ) ≤ a ^ 18 := by positivity
      nlinarith only [hsq, ha18_nn]
    have h1 : (128 * (10 : ℝ) ^ 29) / a ^ 43 ≤ ((10 : ℝ) ^ 30 / a ^ 25) / 4 := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul : (10 : ℝ) ^ 15 * a ^ 25 ≤ a ^ 43 := by
        calc (10 : ℝ) ^ 15 * a ^ 25 ≤ a ^ 18 * a ^ 25 :=
              mul_le_mul_of_nonneg_right ha18 (by positivity)
          _ = a ^ 43 := by ring
      have ha25p : (0 : ℝ) < a ^ 25 := by positivity
      nlinarith only [hmul, ha25p]
    linarith only [hle, h1, hδ_a25]
  have hexpand : (M : ℝ) ^ 2 * (1 / Real.sqrt ((m / M : ℕ) : ℝ) +
      ((m + 1 : ℕ) : ℝ) * (16 / ((((m / M) / 4) / 16 : ℕ) : ℝ) ^ 2 +
        8 / ((((m / M) / 4 : ℕ) : ℝ) * Real.sqrt (((m / M) / 4 : ℕ) : ℝ)))) =
      (M : ℝ) ^ 2 * (1 / Real.sqrt ((m / M : ℕ) : ℝ)) +
      (M : ℝ) ^ 2 * ((m + 1 : ℕ) : ℝ) * (16 / ((((m / M) / 4) / 16 : ℕ) : ℝ) ^ 2) +
      (M : ℝ) ^ 2 * ((m + 1 : ℕ) : ℝ) *
        (8 / ((((m / M) / 4 : ℕ) : ℝ) * Real.sqrt (((m / M) / 4 : ℕ) : ℝ))) := by ring
  linarith only [herr1, herr2, herr3, herr4, hexpand]

/-- **Unconditional Breuillard–Varjú Mod-`p` Root Equidistribution**:
For every `δ > 0`, eventually in `n`, for every prime `p` with `n^10 / 2 < p ≤ n^10`,
`∑ a ∈ zeroOneGood n, (rootCountMod p (monicPoly a) : ℝ) ≤ (1 + δ) * (zeroOneGood n).card`. -/
theorem avg_rootCountMod_le_one_add (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ p : Nat.Primes,
      n ^ 10 / 2 < (p : ℕ) → (p : ℕ) ≤ n ^ 10 →
        ∑ a ∈ zeroOneGood n, (rootCountMod p (monicPoly fun j => (a j : ℕ)) : ℝ) ≤
          (1 + δ) * ((zeroOneGood n).card : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((10 : ℝ) ^ 30 / δ + (10 : ℝ) ^ 30)
  rw [Filter.eventually_atTop]
  refine ⟨max 10000 (N₀ ^ 4), fun n hn p hp_lo hp_hi => ?_⟩
  have hn_ge : 10000 ≤ n := le_trans (le_max_left _ _) hn
  have hn_N0 : N₀ ^ 4 ≤ n := le_trans (le_max_right _ _) hn
  set m := n - 1
  have hnm : n = m + 1 := by omega
  have hm_ge : 9999 ≤ m := by omega
  have hm_ge_half : (n : ℝ) / 2 ≤ (m : ℝ) := by
    have h1 : (n : ℝ) = (m : ℝ) + 1 := by exact_mod_cast hnm
    have h2 : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
    linarith only [h1, h2]
  have : NeZero (p : ℕ) := ⟨p.2.ne_zero⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr p.2.pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  set a : ℝ := (n : ℝ) ^ (1 / 100 : ℝ)
  have ha_ge1 : 1 ≤ a := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
  have ha_pow100 : a ^ 100 = (n : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
  have ha_pow25_ge : (N₀ : ℝ) ≤ a ^ 25 := by
    have h1 : ((N₀ : ℝ) ^ 4) ≤ a ^ 100 := by rw [ha_pow100]; exact_mod_cast hn_N0
    have h2 : (N₀ : ℝ) ^ 4 ≤ (a ^ 25) ^ 4 := by rwa [← pow_mul]
    by_contra hlt; push Not at hlt
    exact h2.not_gt (pow_lt_pow_left₀ hlt (by positivity) (by norm_num))
  set L := Nat.log 2 (p : ℕ) + 6
  set B := Nat.floor ((3 / 2 : ℝ) * ((4 * L + 2 : ℕ) : ℝ) ^ 2 * Real.log (p : ℝ))
  set M := 8 * L ^ 2
  have hlogp_le : Real.log (p : ℝ) ≤ 1000 * a := by
    have hpn : (p : ℝ) ≤ (n : ℝ) ^ 10 := by exact_mod_cast hp_hi
    calc Real.log (p : ℝ) ≤ Real.log ((n : ℝ) ^ 10) := Real.log_le_log hp_pos hpn
      _ = 10 * Real.log (n : ℝ) := Real.log_pow (n : ℝ) 10
      _ ≤ 10 * (100 * a) := mul_le_mul_of_nonneg_left (log_le_100_rpow hn_pos) (by norm_num)
      _ = 1000 * a := by ring
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      rw [Real.exp_neg] at h1
      have he : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
      rw [le_inv_comm₀ (by norm_num) he] at h1
      linarith only [h1]
    have h3 := Real.log_le_log (Real.exp_pos _) h2
    rwa [Real.log_exp] at h3
  have hL_le : (L : ℝ) ≤ 2006 * a := by
    have h2pow : (2 : ℝ) ^ Nat.log 2 (p : ℕ) ≤ (p : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 p.2.ne_zero
    have hlog2_mul : (Nat.log 2 (p : ℕ) : ℝ) * Real.log 2 ≤ Real.log (p : ℝ) := by
      calc (Nat.log 2 (p : ℕ) : ℝ) * Real.log 2
          = Real.log ((2 : ℝ) ^ Nat.log 2 (p : ℕ)) := (Real.log_pow 2 _).symm
        _ ≤ Real.log (p : ℝ) := Real.log_le_log (by positivity) h2pow
    have hnatlog : (Nat.log 2 (p : ℕ) : ℝ) ≤ 2000 * a := by
      have hnn := Nat.cast_nonneg (α := ℝ) (Nat.log 2 (p : ℕ))
      nlinarith only [hlog2_mul, hlog2_ge, hlogp_le, hnn]
    have hLcast : (L : ℝ) = (Nat.log 2 (p : ℕ) : ℝ) + 6 := by simp [L]
    linarith only [hLcast, hnatlog, ha_ge1]
  have hL_ge6 : 6 ≤ L := by omega
  have hB1_le : ((B + 1 : ℕ) : ℝ) ≤ (10 : ℝ) ^ 12 * a ^ 3 := by
    have hfl : (B : ℝ) ≤ (3 / 2 : ℝ) * ((4 * L + 2 : ℕ) : ℝ) ^ 2 * Real.log (p : ℝ) :=
      Nat.floor_le (by positivity)
    have h4L2 : ((4 * L + 2 : ℕ) : ℝ) ≤ 10000 * a := by
      push_cast; linarith only [hL_le, ha_ge1]
    have ha3 : 1 ≤ a ^ 3 := one_le_pow₀ ha_ge1
    have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast p.2.one_lt.le)
    have hsq : ((4 * L + 2 : ℕ) : ℝ) ^ 2 ≤ (10000 * a) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h4L2 2
    have hprod : ((4 * L + 2 : ℕ) : ℝ) ^ 2 * Real.log (p : ℝ) ≤ (10000 * a) ^ 2 * (1000 * a) :=
      mul_le_mul hsq hlogp_le hlogp_nn (by positivity)
    have hexp : (10000 * a) ^ 2 * (1000 * a) = (10 : ℝ) ^ 11 * a ^ 3 := by ring
    push_cast
    linarith only [hfl, hprod, hexp, ha3]
  have hM_le : (M : ℝ) ≤ 4 * (10 : ℝ) ^ 7 * a ^ 2 := by
    have hMcast : (M : ℝ) = 8 * (L : ℝ) ^ 2 := by simp [M]
    have hsq : (L : ℝ) ^ 2 ≤ (2006 * a) ^ 2 := pow_le_pow_left₀ (by positivity) hL_le 2
    have h2 : 8 * (2006 * a) ^ 2 ≤ 4 * (10 : ℝ) ^ 7 * a ^ 2 := by
      nlinarith only [sq_nonneg a]
    linarith only [hMcast, hsq, h2]
  have ha25_ge_1e30 : (10 : ℝ) ^ 30 ≤ a ^ 25 := by
    have h1 : (10 : ℝ) ^ 30 ≤ (N₀ : ℝ) := by
      have : (0 : ℝ) ≤ (10 : ℝ) ^ 30 / δ := by positivity
      linarith only [hN₀, this]
    linarith only [h1, ha_pow25_ge]
  have hδ_a25 : (10 : ℝ) ^ 30 / a ^ 25 ≤ δ := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : (10 : ℝ) ^ 30 / δ ≤ (N₀ : ℝ) := by linarith only [hN₀]
    have h2 : (10 : ℝ) ^ 30 / δ ≤ a ^ 25 := le_trans h1 ha_pow25_ge
    rwa [div_le_iff₀ hδ, mul_comm] at h2
  have ha_pow_mono : ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ → a ^ k₁ ≤ a ^ k₂ := fun _ _ h =>
    pow_le_pow_right₀ ha_ge1 h
  have hK_ge : 432 * L ^ 4 + 4 * L + 2 ≤ m / (B + 1) := by
    rw [Nat.le_div_iff_mul_le (Nat.succ_pos B)]
    suffices hR : ((432 * L ^ 4 + 4 * L + 2 : ℕ) : ℝ) * ((B + 1 : ℕ) : ℝ) ≤ (m : ℝ) by
      exact_mod_cast hR
    have h432 : ((432 * L ^ 4 + 4 * L + 2 : ℕ) : ℝ) ≤ (10 : ℝ) ^ 17 * a ^ 4 := by
      have hL4 : (L : ℝ) ^ 4 ≤ (2006 * a) ^ 4 := pow_le_pow_left₀ (by positivity) hL_le 4
      have hL4_num : (2006 * a) ^ 4 = (2006 : ℝ) ^ 4 * a ^ 4 := by ring
      have ha4 : a ≤ a ^ 4 := by simpa using ha_pow_mono 1 4 (by omega)
      have h14 : 1 ≤ a ^ 4 := one_le_pow₀ ha_ge1
      push_cast
      linarith only [hL4, hL4_num, hL_le, ha4, h14]
    have hprod : ((432 * L ^ 4 + 4 * L + 2 : ℕ) : ℝ) * ((B + 1 : ℕ) : ℝ) ≤
        (10 : ℝ) ^ 29 * a ^ 7 := by
      calc _ ≤ ((10 : ℝ) ^ 17 * a ^ 4) * ((10 : ℝ) ^ 12 * a ^ 3) :=
            mul_le_mul h432 hB1_le (by positivity) (by positivity)
        _ = (10 : ℝ) ^ 29 * a ^ 7 := by ring
    have ha7_le : (10 : ℝ) ^ 29 * a ^ 7 ≤ a ^ 100 / 2 := by
      have h1 : (10 : ℝ) ^ 30 * a ^ 7 ≤ a ^ 25 * a ^ 7 :=
        mul_le_mul_of_nonneg_right ha25_ge_1e30 (by positivity)
      have h2 : a ^ 32 ≤ a ^ 100 := ha_pow_mono 32 100 (by omega)
      have h3 : a ^ 25 * a ^ 7 = a ^ 32 := by ring
      have ha7p : (0 : ℝ) ≤ a ^ 7 := by positivity
      linarith only [h1, h2, h3, ha7p]
    linarith only [hprod, ha7_le, ha_pow100, hm_ge_half]
  have hp_gt_m2 : m + 2 < (p : ℕ) := by
    have h1 : (m + 2) * 2 < n ^ 10 := by
      have : n ^ 2 ≤ n ^ 10 := Nat.pow_le_pow_right (by omega) (by omega)
      nlinarith only [this, hnm, hn_ge]
    omega
  have hm_sq_lt_p : m ^ 2 < (p : ℕ) := by
    have h1 : m ^ 2 * 2 + 2 ≤ n ^ 10 := by
      have h310 : n ^ 3 ≤ n ^ 10 := Nat.pow_le_pow_right (by omega) (by omega)
      have h23 : 2 * n ^ 2 + 2 ≤ n ^ 3 := by
        have : n ^ 3 = n ^ 2 * n := by ring
        nlinarith only [this, hn_ge, Nat.zero_le (n ^ 2)]
      have hm_le_n : m ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    omega
  have hM_lt_p : M < (p : ℕ) := by
    have hM_lt_m : M < m := by
      suffices hR : (M : ℝ) < (m : ℝ) by exact_mod_cast hR
      have h1 : 4 * (10 : ℝ) ^ 7 * a ^ 2 < a ^ 100 / 2 := by
        have h2 : (10 : ℝ) ^ 30 * a ^ 2 ≤ a ^ 25 * a ^ 2 :=
          mul_le_mul_of_nonneg_right ha25_ge_1e30 (by positivity)
        have h3 : a ^ 25 * a ^ 2 = a ^ 27 := by ring
        have h4 : a ^ 27 ≤ a ^ 100 := ha_pow_mono 27 100 (by omega)
        have ha2 : (1 : ℝ) ≤ a ^ 2 := one_le_pow₀ ha_ge1
        linarith only [h2, h3, h4, ha2]
      linarith only [hM_le, h1, ha_pow100, hm_ge_half]
    have : m ≤ m ^ 2 := Nat.le_self_pow (by norm_num) m
    omega
  have hM_ge1 : 1 ≤ M := by
    have : 1 ≤ L ^ 2 := by nlinarith only [hL_ge6]
    omega
  have hN₀_ge : a ^ 98 / (10 : ℝ) ^ 9 ≤ ((m / M : ℕ) : ℝ) := by
    have hM_pos : 0 < M := by omega
    have hdiv_ge : (m : ℝ) / (M : ℝ) - 1 ≤ ((m / M : ℕ) : ℝ) := by
      have h1 : m < (m / M + 1) * M := by
        have := Nat.lt_div_mul_add hM_pos (a := m)
        nlinarith only [this]
      have h1R : (m : ℝ) < (((m / M : ℕ) : ℝ) + 1) * (M : ℝ) := by exact_mod_cast h1
      have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
      rw [sub_le_iff_le_add, div_le_iff₀ hMR]
      linarith only [h1R]
    have hfrac : a ^ 98 / (10 : ℝ) ^ 8 ≤ (m : ℝ) / (M : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by exact_mod_cast hM_pos)]
      calc a ^ 98 * (M : ℝ) ≤ a ^ 98 * (4 * (10 : ℝ) ^ 7 * a ^ 2) :=
            mul_le_mul_of_nonneg_left hM_le (by positivity)
        _ = 4 * (10 : ℝ) ^ 7 * a ^ 100 := by ring
        _ ≤ (10 : ℝ) ^ 8 * (a ^ 100 / 2) := by
            have : (0 : ℝ) ≤ a ^ 100 := by positivity
            linarith only [this]
        _ ≤ (10 : ℝ) ^ 8 * (m : ℝ) := by rw [ha_pow100]; linarith only [hm_ge_half]
        _ = (m : ℝ) * (10 : ℝ) ^ 8 := by ring
    have ha98 : (10 : ℝ) ^ 10 ≤ a ^ 98 := by
      have h1 := ha_pow_mono 25 98 (by omega)
      linarith only [h1, ha25_ge_1e30]
    linarith only [hdiv_ge, hfrac, ha98]
  have hH_ge : 16 ≤ m / (4 * M) := by
    have h1 : (m / M) / 4 = m / (4 * M) := by rw [Nat.div_div_eq_div_mul, mul_comm M 4]
    rw [← h1]
    suffices hR : (64 : ℝ) ≤ ((m / M : ℕ) : ℝ) by
      have : 64 ≤ m / M := by exact_mod_cast hR
      omega
    have ha98 : (10 : ℝ) ^ 30 ≤ a ^ 98 := le_trans ha25_ge_1e30 (ha_pow_mono 25 98 (by omega))
    linarith only [hN₀_ge, ha98]
  -- Apply `rootCountMod_consOne_le`, split `S1 ∪ S2`, and combine Case 1 + Case 2.
  rw [hnm, zeroOneGood_succ_eq_image,
    Finset.sum_image (fun b₁ _ b₂ _ h => consOne_injective m h),
    Finset.card_image_of_injective _ (consOne_injective m),
    Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat]
  rw [show (1 + δ) * (2 : ℝ) ^ m = (2 : ℝ) ^ m * (1 + δ) by ring]
  rw [← inv_mul_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)]
  set S1 : Finset (ZMod p) := (Finset.univ : Finset (ZMod p)).filter fun r =>
    r ≠ 0 ∧ r ≠ 1 ∧ ∀ q : ℕ, 1 ≤ q → q ≤ M → r ^ q ≠ 1
  set S2 : Finset (ZMod p) := (Finset.univ : Finset (ZMod p)).filter fun r =>
    r ≠ 0 ∧ r ≠ 1 ∧ ∃ q : ℕ, 1 ≤ q ∧ q ≤ M ∧ r ^ q = 1
  have hS_disj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    rcases (Finset.mem_filter.mp hr1).2 with ⟨_, _, hall⟩
    rcases (Finset.mem_filter.mp hr2).2 with ⟨_, _, q, hq1, hqM, hrq⟩
    exact hall q hq1 hqM hrq
  have hS_union : (Finset.univ : Finset (ZMod p)).filter (fun r => r ≠ 0 ∧ r ≠ 1) = S1 ∪ S2 := by
    ext r
    simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h01 : r ≠ 0 ∧ r ≠ 1
    · simp only [h01.1, h01.2, ne_eq, not_false_eq_true, true_and, true_iff]
      by_cases hex : ∃ q : ℕ, 1 ≤ q ∧ q ≤ M ∧ r ^ q = 1
      · exact Or.inr hex
      · push Not at hex; exact Or.inl hex
    · constructor
      · intro h; exact absurd h h01
      · intro h; rcases h with h1 | h2
        · exact absurd ⟨h1.1, h1.2.1⟩ h01
        · exact absurd ⟨h2.1, h2.2.1⟩ h01
  have havg_split : ((2 : ℝ) ^ m)⁻¹ * ∑ b : Fin m → Fin 2,
      (rootCountMod p (monicPoly fun j => (consOne b j : ℕ)) : ℝ) ≤
      (1 + ((m + 1 : ℕ) : ℝ) / (p : ℝ) + ((m + 2 : ℕ) : ℝ) / (p : ℝ) ^ 2) +
      ((M : ℝ) ^ 2 * (1 / Real.sqrt ((m / M : ℕ) : ℝ) +
        ((m + 1 : ℕ) : ℝ) * (16 / ((((m / M) / 4) / 16 : ℕ) : ℝ) ^ 2 +
          8 / ((((m / M) / 4 : ℕ) : ℝ) * Real.sqrt (((m / M) / 4 : ℕ) : ℝ))))) := by
    have hstep1 : ∑ b : Fin m → Fin 2,
        (rootCountMod p (monicPoly fun j => (consOne b j : ℕ)) : ℝ) ≤
        (∑ b : Fin m → Fin 2, ∑ r ∈ S1,
          ((if ((monicPoly fun j => (consOne b j : ℕ)).map
              (Int.castRingHom (ZMod p))).eval r = 0 then (1 : ℝ) else 0) +
           ((m + 1 : ℕ) : ℝ) *
             (if ((monicPoly fun j => (consOne b j : ℕ)).map
                 (Int.castRingHom (ZMod p))).eval r = 0 ∧
                 ((monicPoly fun j => (consOne b j : ℕ)).map
                 (Int.castRingHom (ZMod p))).derivative.eval r = 0
              then (1 : ℝ) else 0))) +
        (∑ b : Fin m → Fin 2, ∑ r ∈ S2,
          ((if ((monicPoly fun j => (consOne b j : ℕ)).map
              (Int.castRingHom (ZMod p))).eval r = 0 then (1 : ℝ) else 0) +
           ((m + 1 : ℕ) : ℝ) *
             (if ((monicPoly fun j => (consOne b j : ℕ)).map
                 (Int.castRingHom (ZMod p))).eval r = 0 ∧
                 ((monicPoly fun j => (consOne b j : ℕ)).map
                 (Int.castRingHom (ZMod p))).derivative.eval r = 0
              then (1 : ℝ) else 0))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun b _ => ?_
      rw [← Finset.sum_union hS_disj, ← hS_union]
      exact rootCountMod_consOne_le hp_gt_m2 b
    have hc1 := case1_avg_sum_le (m := m) (p := (p : ℕ)) p.2 hK_ge
    have hc2 := case2_avg_sum_le (m := m) (p := (p : ℕ)) (M := M) p.2 hM_ge1
      hM_lt_p hm_sq_lt_p hH_ge
    have hmul := mul_le_mul_of_nonneg_left hstep1 (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ m)⁻¹)
    rw [mul_add] at hmul
    exact hmul.trans (add_le_add hc1 hc2)
  exact havg_split.trans (equidist_error_sum_le hn_ge hnm hp_lo ha_ge1 ha_pow100
    ha25_ge_1e30 hδ_a25 hM_le hN₀_ge)

end

end Green93

