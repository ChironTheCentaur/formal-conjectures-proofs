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

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Erdős Problem 974 (Two-Tuple Variant — Tijdeman 1966)

Formal proof of `Erdos974.erdos_974.variants.two_tuples`:
if `z : Fin n → ℂ` satisfies `z 0 = 1` and there are two distinct `a ≠ b` such that
`∑ i, z i ^ (a + j) = 0` and `∑ i, z i ^ (b + j) = 0` for all `j < n - 1`, then
`IsTuranConfiguration z` holds (for odd `n`, `z` ranges over all `n`th roots of unity;
for even `n`, `z` ranges over the `(n/2)`th roots of `1` together with the `(n/2)`th roots
of some `c ≠ 1` with `‖c‖ = 1`).

The proof is completely elementary and purely algebraic:
1. Polynomial evaluation on `Q_k(X) = ∏_{j ≠ k} (X - z_j)` shows all `z_i` are distinct and
   nonzero, and yields `z_k ^ a * P'(z_k) = P'(1) = z_k ^ b * P'(z_k)`, hence `z_k ^ |b - a| = 1`.
2. Taking complex conjugates yields `z_k ^ (2 * a + n - 2) = 1`. Letting `M ≥ 1` be the least
   common exponent of the `z_k` and `r = a % M`, minimality of `M` forces `2 * r + n - 2 = M`.
3. A 15-line Wronskian identity `P₊' * P₋ - P₊ * P₋' = C * X ^ (m - 1)` classifies both the
   even case (`n = 2m`, splitting `P` by `z_k ^ (r + m - 1) = ±1`) and the odd case
   (`n = 2m + 1`, passing to `P(Y^2)` via the square roots `ζ_k = z_k ^ (r + m)`).
-/

@[expose] public section

open Polynomial

namespace Erdos974

/--
The configuration described by Tijdeman: if `n` is odd then the `z i` are exactly the `n`th roots
of unity, and if `n` is even then they are the vertices of two regular `(n / 2)`-gons with the
same circumscribed circle centred at the origin, that is, the `(n / 2)`th roots of `1` together
with the `(n / 2)`th roots of some other point `c` on the unit circle.
-/
def IsTuranConfiguration {n : ℕ} (z : Fin n → ℂ) : Prop :=
  (Odd n → Set.range z = {ζ : ℂ | ζ ^ n = 1}) ∧
    (Even n → ∃ c : ℂ, ‖c‖ = 1 ∧ c ≠ 1 ∧
      Set.range z = {ζ : ℂ | ζ ^ (n / 2) = 1} ∪ {ζ : ℂ | ζ ^ (n / 2) = c})

/-! ### Section 1: Polynomial Evaluation & Vandermonde Identities -/

private lemma eval_sum_eq_zero_of_pow_sum_eq_zero {S : Finset ℂ} {c : ℂ → ℂ} {m : ℕ}
    (hpow : ∀ j < m, ∑ w ∈ S, c w * w ^ j = 0)
    (Q : ℂ[X]) (hdeg : Q.natDegree < m) :
    ∑ w ∈ S, c w * Q.eval w = 0 := by
  have hQ : ∀ w : ℂ, Q.eval w = ∑ j ∈ Finset.range m, Q.coeff j * w ^ j := by
    intro w
    rw [eval_eq_sum_range' (lt_of_le_of_lt le_rfl hdeg)]
  simp_rw [hQ, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hjm : j < m := Finset.mem_range.mp hj
  have : ∑ w ∈ S, c w * (Q.coeff j * w ^ j) = Q.coeff j * ∑ w ∈ S, c w * w ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => by ring
  rw [this, hpow j hjm, mul_zero]

private lemma coeff_eq_zero_of_pow_sum_eq_zero {S : Finset ℂ} {c : ℂ → ℂ}
    (hpow : ∀ j < S.card, ∑ w ∈ S, c w * w ^ j = 0) :
    ∀ w ∈ S, c w = 0 := by
  intro w₀ hw₀
  let Q : ℂ[X] := ∏ w ∈ S.erase w₀, (X - C w)
  have hQdeg : Q.natDegree = (S.erase w₀).card := by
    dsimp only [Q]
    rw [natDegree_prod_of_monic _ _ (fun w _ => monic_X_sub_C w)]
    simp
  have hQlt : Q.natDegree < S.card := by
    rw [hQdeg, Finset.card_erase_of_mem hw₀]
    have hpos : 0 < S.card := Finset.card_pos.mpr ⟨w₀, hw₀⟩
    omega
  have hsum := eval_sum_eq_zero_of_pow_sum_eq_zero hpow Q hQlt
  have hsingle : ∑ w ∈ S, c w * Q.eval w = c w₀ * Q.eval w₀ := by
    refine Finset.sum_eq_single w₀ (fun w hw hne => ?_) (fun h => (h hw₀).elim)
    have hmem : w ∈ S.erase w₀ := Finset.mem_erase.mpr ⟨hne, hw⟩
    have hzero : Q.eval w = 0 := by
      dsimp only [Q]
      rw [eval_prod]
      exact Finset.prod_eq_zero hmem (by simp)
    rw [hzero, mul_zero]
  rw [hsingle] at hsum
  have hQne : Q.eval w₀ ≠ 0 := by
    dsimp only [Q]
    rw [eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun w hw => ?_
    have hne : w ≠ w₀ := (Finset.mem_erase.mp hw).1
    simp [sub_ne_zero.mpr hne.symm]
  exact (mul_eq_zero.mp hsum).resolve_right hQne

private lemma distinct_and_nonzero {n : ℕ} [NeZero n] (hn : 2 ≤ n) (z : Fin n → ℂ) (hz0 : z 0 = 1)
    {a : ℕ} (ha_pos : 1 ≤ a) (ha : ∀ j < n - 1, ∑ i, z i ^ (a + j) = 0) :
    Function.Injective z ∧ ∀ i : Fin n, z i ≠ 0 := by
  classical
  let S : Finset ℂ := (Finset.univ.image z).erase 0
  let mult : ℂ → ℂ := fun w => ((Finset.univ.filter (fun i : Fin n => z i = w)).card : ℂ)
  have hsum_eq : ∀ k : ℕ, 1 ≤ k → ∑ i : Fin n, z i ^ k = ∑ w ∈ S, (mult w * w ^ k) := by
    intro k hk
    have h1 : ∑ i : Fin n, z i ^ k = ∑ w ∈ Finset.univ.image z,
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => z i = w), z i ^ k := by
      rw [← Finset.sum_biUnion]
      · congr 1
        ext i; simp
      · intro w₁ _ w₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro i h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [h1]
    have h2 : ∀ w ∈ Finset.univ.image z,
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => z i = w), z i ^ k = mult w * w ^ k := by
      intro w _
      have : ∀ i ∈ Finset.univ.filter (fun i : Fin n => z i = w), z i ^ k = w ^ k :=
        fun i hi => by rw [(Finset.mem_filter.mp hi).2]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_congr rfl h2]
    symm
    refine Finset.sum_subset (Finset.erase_subset 0 _) fun w _ hwnot => ?_
    have hw0 : w = 0 := by
      by_contra hne
      exact hwnot (Finset.mem_erase.mpr ⟨hne, ‹_›⟩)
    subst hw0
    rw [zero_pow (by omega), mul_zero]
  have hS_card : S.card = n := by
    have hle : S.card ≤ n := by
      calc S.card ≤ (Finset.univ.image z).card := Finset.card_erase_le
        _ ≤ Finset.univ.card := Finset.card_image_le
        _ = n := by simp
    by_contra hne
    have hlt : S.card < n := lt_of_le_of_ne hle hne
    have hpow : ∀ j < S.card, ∑ w ∈ S, (mult w * w ^ a) * w ^ j = 0 := by
      intro j hj
      have hre : ∑ w ∈ S, (mult w * w ^ a) * w ^ j = ∑ w ∈ S, mult w * w ^ (a + j) := by
        refine Finset.sum_congr rfl fun w _ => by rw [pow_add]; ring
      rw [hre, ← hsum_eq (a + j) (by omega)]
      exact ha j (by omega)
    have h1mem : (1 : ℂ) ∈ S := by
      refine Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, hz0⟩⟩
    have h0 := coeff_eq_zero_of_pow_sum_eq_zero hpow 1 h1mem
    simp only [one_pow, mul_one] at h0
    have hcard_pos : 0 < (Finset.univ.filter (fun i : Fin n => z i = 1)).card :=
      Finset.card_pos.mpr ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz0⟩⟩
    have : mult 1 ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos.ne'
    exact this h0
  have himg_card : (Finset.univ.image z).card = n := by
    have h1 : S.card ≤ (Finset.univ.image z).card := Finset.card_erase_le
    have h2 : (Finset.univ.image z).card ≤ n := by
      calc (Finset.univ.image z).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
        _ = n := by simp
    omega
  have hinj : Function.Injective z := by
    have h := Finset.card_image_iff.mp (himg_card.trans (Fintype.card_fin n).symm)
    intro i j hij
    exact h (Finset.mem_univ i) (Finset.mem_univ j) hij
  have hnz : ∀ i : Fin n, z i ≠ 0 := by
    intro i hi
    have h0mem : (0 : ℂ) ∈ Finset.univ.image z :=
      Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩
    have hlt := Finset.card_erase_lt_of_mem h0mem
    change S.card < (Finset.univ.image z).card at hlt
    omega
  exact ⟨hinj, hnz⟩

private lemma deriv_prod_linear_eval {n : ℕ} (z : Fin n → ℂ) (k : Fin n) :
    (Polynomial.derivative (∏ i : Fin n, (X - C (z i)))).eval (z k) =
      ∏ i ∈ Finset.univ.erase k, (z k - z i) := by
  classical
  rw [derivative_prod_finset, eval_finsetSum]
  refine (Finset.sum_eq_single k (fun i _ hik => ?_) (fun h => (h (Finset.mem_univ k)).elim)).trans ?_
  · rw [eval_mul, eval_prod]
    have hmem : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩
    rw [Finset.prod_eq_zero hmem (by simp), zero_mul]
  · simp [eval_prod]

/-- Key algebraic identity: if `∑ i, z i ^ (a + j) = 0` for `j < n - 1`, then
`z k ^ a * P'(z k) = ∑ i, z i ^ (a + (n - 1))` for every `k`. -/
private lemma pow_mul_deriv_eq_sum {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ)
    {a : ℕ}
    (ha : ∀ j < n - 1, ∑ i : Fin n, z i ^ (a + j) = 0) (k : Fin n) :
    z k ^ a * (Polynomial.derivative (∏ i : Fin n, (X - C (z i)))).eval (z k) =
      ∑ i : Fin n, z i ^ (a + (n - 1)) := by
  classical
  let Q : ℂ[X] := ∏ i ∈ Finset.univ.erase k, (X - C (z i))
  have hQmonic : Q.Monic := monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C (z i))
  have hQdeg : Q.natDegree = n - 1 := by
    dsimp only [Q]
    rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C (z i))]
    simp [Finset.card_erase_of_mem (Finset.mem_univ k)]
  have hQlead : Q.coeff (n - 1) = 1 := by
    rw [← hQdeg]; exact hQmonic.leadingCoeff
  have hlhs : ∑ i : Fin n, z i ^ a * Q.eval (z i) =
      z k ^ a * (Polynomial.derivative (∏ i : Fin n, (X - C (z i)))).eval (z k) := by
    rw [deriv_prod_linear_eval]
    refine (Finset.sum_eq_single k (fun i _ hik => ?_) (fun h => (h (Finset.mem_univ k)).elim)).trans ?_
    · have hmem : i ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hik, Finset.mem_univ i⟩
      have h0 : Q.eval (z i) = 0 := by
        dsimp only [Q]; rw [eval_prod]
        exact Finset.prod_eq_zero hmem (by simp)
      rw [h0, mul_zero]
    · simp [Q, eval_prod]
  have hrhs : ∑ i : Fin n, z i ^ a * Q.eval (z i) = ∑ i : Fin n, z i ^ (a + (n - 1)) := by
    have hQexp : ∀ x : ℂ, Q.eval x = ∑ j ∈ Finset.range n, Q.coeff j * x ^ j := by
      intro x
      exact eval_eq_sum_range' (p := Q) (n := n) (by omega) x
    simp_rw [hQexp, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hsplit : Finset.range n = insert (n - 1) (Finset.range (n - 1)) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hrest : ∑ j ∈ Finset.range (n - 1), ∑ i : Fin n, z i ^ a * (Q.coeff j * z i ^ j) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have : ∑ i : Fin n, z i ^ a * (Q.coeff j * z i ^ j) =
          Q.coeff j * ∑ i : Fin n, z i ^ (a + j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [pow_add]; ring
      rw [this, ha j (Finset.mem_range.mp hj), mul_zero]
    rw [hrest, add_zero, hQlead]
    refine Finset.sum_congr rfl fun i _ => by rw [one_mul, ← pow_add]
  exact hlhs.symm.trans hrhs

/-! ### Section 2: The Wronskian Classification Lemma -/

private lemma natDegree_derivative_complex {p : ℂ[X]} (hp : 1 ≤ p.natDegree) :
    (Polynomial.derivative p).natDegree = p.natDegree - 1 := by
  have hpne : p ≠ 0 := by intro h; simp [h] at hp
  refine le_antisymm (natDegree_derivative_le p) (le_natDegree_of_ne_zero ?_)
  rw [coeff_derivative, show p.natDegree - 1 + 1 = p.natDegree by omega, ← leadingCoeff]
  have hcast : ((p.natDegree - 1 : ℕ) : ℂ) + 1 ≠ 0 := by
    have : ((p.natDegree - 1 : ℕ) : ℂ) + 1 = (p.natDegree : ℂ) := by norm_cast; omega
    rw [this]; exact Nat.cast_ne_zero.mpr (by omega)
  exact mul_ne_zero (leadingCoeff_ne_zero.mpr hpne) hcast

private lemma coeff_mul_top {p q : ℂ[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    (p * q).coeff (p.natDegree + q.natDegree) = p.leadingCoeff * q.leadingCoeff := by
  rw [← natDegree_mul hp hq, ← leadingCoeff, leadingCoeff_mul]

/-- If `P₊, P₋ ∈ ℂ[X]` are monic polynomials with `deg P₊ + deg P₋ = 2m` (`m ≥ 1`),
`F = P₊ * P₋` splits into distinct linear factors, and `F'(α) = +C α^(m-1)` on roots of `P₊`
while `F'(β) = -C β^(m-1)` on roots of `P₋` (for `C ≠ 0`), then `P₊ = X^m - u` and `P₋ = X^m - v`
for distinct `u, v ∈ ℂ`. -/
private lemma wronskian_classification {m : ℕ} (hm : 1 ≤ m) {c₀ : ℂ} (hc₀ : c₀ ≠ 0)
    (S₁ S₂ : Finset ℂ) (hdisj : Disjoint S₁ S₂) (hcard : S₁.card + S₂.card = 2 * m)
    (h1 : ∀ α ∈ S₁, (Polynomial.derivative ((∏ x ∈ S₁, (X - C x)) * (∏ y ∈ S₂, (X - C y)))).eval α =
      c₀ * α ^ (m - 1))
    (h2 : ∀ β ∈ S₂, (Polynomial.derivative ((∏ x ∈ S₁, (X - C x)) * (∏ y ∈ S₂, (X - C y)))).eval β =
      -(c₀ * β ^ (m - 1))) :
    S₁.card = m ∧ S₂.card = m ∧
      ∃ u v : ℂ, u ≠ v ∧
        (∏ x ∈ S₁, (X - C x)) = X ^ m - C u ∧
        (∏ y ∈ S₂, (X - C y)) = X ^ m - C v := by
  classical
  let P₁ : ℂ[X] := ∏ x ∈ S₁, (X - C x)
  let P₂ : ℂ[X] := ∏ y ∈ S₂, (X - C y)
  have hP₁_monic : P₁.Monic := monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
  have hP₂_monic : P₂.Monic := monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
  have hP₁_deg : P₁.natDegree = S₁.card := by
    dsimp only [P₁]
    rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    simp
  have hP₂_deg : P₂.natDegree = S₂.card := by
    dsimp only [P₂]
    rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    simp
  let W : ℂ[X] := Polynomial.derivative P₁ * P₂ - P₁ * Polynomial.derivative P₂ - C c₀ * X ^ (m - 1)
  -- Show W vanishes on every point of S₁ ∪ S₂
  have hW_zero : ∀ z ∈ S₁ ∪ S₂, W.eval z = 0 := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz1 | hz2
    · have hP1z : P₁.eval z = 0 := by
        dsimp only [P₁]; rw [eval_prod]; exact Finset.prod_eq_zero hz1 (by simp)
      have hFz := h1 z hz1
      change (Polynomial.derivative (P₁ * P₂)).eval z = c₀ * z ^ (m - 1) at hFz
      rw [derivative_mul, eval_add, eval_mul, eval_mul, hP1z, zero_mul, add_zero] at hFz
      dsimp only [W]
      simp [hP1z, hFz]
    · have hP2z : P₂.eval z = 0 := by
        dsimp only [P₂]; rw [eval_prod]; exact Finset.prod_eq_zero hz2 (by simp)
      have hFz := h2 z hz2
      change (Polynomial.derivative (P₁ * P₂)).eval z = -(c₀ * z ^ (m - 1)) at hFz
      rw [derivative_mul, eval_add, eval_mul, eval_mul, hP2z, mul_zero, zero_add] at hFz
      dsimp only [W]
      simp [hP2z, hFz]
  -- Bound degree of W < 2 * m
  have hW_deg : W.natDegree < 2 * m := by
    have hd1 : (Polynomial.derivative P₁ * P₂).natDegree < 2 * m := by
      by_cases h0 : Polynomial.derivative P₁ = 0
      · simp [h0]; omega
      · rw [natDegree_mul h0 hP₂_monic.ne_zero]
        have hlt : (Polynomial.derivative P₁).natDegree < P₁.natDegree :=
          natDegree_derivative_lt (fun hP0 => h0 (by rw [eq_C_of_natDegree_eq_zero hP0, derivative_C]))
        omega
    have hd2 : (P₁ * Polynomial.derivative P₂).natDegree < 2 * m := by
      by_cases h0 : Polynomial.derivative P₂ = 0
      · simp [h0]; omega
      · rw [natDegree_mul hP₁_monic.ne_zero h0]
        have hlt : (Polynomial.derivative P₂).natDegree < P₂.natDegree :=
          natDegree_derivative_lt (fun hP0 => h0 (by rw [eq_C_of_natDegree_eq_zero hP0, derivative_C]))
        omega
    have hd3 : (C c₀ * X ^ (m - 1) : ℂ[X]).natDegree < 2 * m := by
      rw [natDegree_C_mul_X_pow (m - 1) c₀ hc₀]
      omega
    exact lt_of_le_of_lt (natDegree_sub_le _ _)
      (max_lt (lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt hd1 hd2)) hd3)
  -- Therefore W = 0 identically!
  have hW_eq_zero : W = 0 := by
    by_contra hWne
    have hroots : S₁ ∪ S₂ ⊆ W.roots.toFinset := by
      intro z hz
      rw [Multiset.mem_toFinset, mem_roots hWne]
      exact hW_zero z hz
    have hc1 : (S₁ ∪ S₂).card ≤ W.roots.toFinset.card := Finset.card_le_card hroots
    have hc2 : W.roots.toFinset.card ≤ W.roots.card := Multiset.toFinset_card_le _
    have hc3 : W.roots.card ≤ W.natDegree := card_roots' W
    rw [Finset.card_union_of_disjoint hdisj, hcard] at hc1
    omega
  have hW_id : Polynomial.derivative P₁ * P₂ - P₁ * Polynomial.derivative P₂ = C c₀ * X ^ (m - 1) :=
    sub_eq_zero.mp hW_eq_zero
  -- Compare coefficient of X^(2m - 1) to deduce S₁.card = S₂.card = m
  have hcoeff_top := congrArg (fun p : ℂ[X] => p.coeff (2 * m - 1)) hW_id
  have hcoeff_rhs : (C c₀ * X ^ (m - 1) : ℂ[X]).coeff (2 * m - 1) = 0 := by
    rw [coeff_C_mul_X_pow]
    exact ite_eq_right (by omega)
  have hcoeff_P1d_P2 : (Polynomial.derivative P₁ * P₂).coeff (2 * m - 1) = (S₁.card : ℂ) := by
    by_cases hS1 : S₁.card = 0
    · have h1 : P₁ = 1 := by
        dsimp only [P₁]; rw [Finset.card_eq_zero.mp hS1]; simp
      simp [h1, hS1]
    · have hdeg_d : (Polynomial.derivative P₁).natDegree = S₁.card - 1 := by
        rw [natDegree_derivative_complex (by omega), hP₁_deg]
      have hP1d_ne : Polynomial.derivative P₁ ≠ 0 := by
        intro h0
        have hc := congrArg (fun p : ℂ[X] => p.coeff (S₁.card - 1)) h0
        rw [coeff_derivative, coeff_zero, show S₁.card - 1 + 1 = P₁.natDegree by omega,
          ← leadingCoeff, hP₁_monic.leadingCoeff, one_mul] at hc
        have : ((S₁.card - 1 : ℕ) : ℂ) + 1 = (S₁.card : ℂ) := by norm_cast; omega
        rw [this] at hc
        exact Nat.cast_ne_zero.mpr hS1 hc
      have hsum_deg : (Polynomial.derivative P₁).natDegree + P₂.natDegree = 2 * m - 1 := by
        rw [hdeg_d, hP₂_deg]; omega
      rw [← hsum_deg, coeff_mul_top hP1d_ne hP₂_monic.ne_zero, hP₂_monic.leadingCoeff, mul_one,
        leadingCoeff, hdeg_d, coeff_derivative]
      have hidx : S₁.card - 1 + 1 = P₁.natDegree := by omega
      rw [hidx, ← leadingCoeff, hP₁_monic.leadingCoeff, one_mul]
      norm_cast; omega
  have hcoeff_P1_P2d : (P₁ * Polynomial.derivative P₂).coeff (2 * m - 1) = (S₂.card : ℂ) := by
    by_cases hS2 : S₂.card = 0
    · have h2 : P₂ = 1 := by
        dsimp only [P₂]; rw [Finset.card_eq_zero.mp hS2]; simp
      simp [h2, hS2]
    · have hdeg_d : (Polynomial.derivative P₂).natDegree = S₂.card - 1 := by
        rw [natDegree_derivative_complex (by omega), hP₂_deg]
      have hP2d_ne : Polynomial.derivative P₂ ≠ 0 := by
        intro h0
        have hc := congrArg (fun p : ℂ[X] => p.coeff (S₂.card - 1)) h0
        rw [coeff_derivative, coeff_zero, show S₂.card - 1 + 1 = P₂.natDegree by omega,
          ← leadingCoeff, hP₂_monic.leadingCoeff, one_mul] at hc
        have : ((S₂.card - 1 : ℕ) : ℂ) + 1 = (S₂.card : ℂ) := by norm_cast; omega
        rw [this] at hc
        exact Nat.cast_ne_zero.mpr hS2 hc
      have hsum_deg : P₁.natDegree + (Polynomial.derivative P₂).natDegree = 2 * m - 1 := by
        rw [hP₁_deg, hdeg_d]; omega
      rw [← hsum_deg, coeff_mul_top hP₁_monic.ne_zero hP2d_ne, hP₁_monic.leadingCoeff, one_mul,
        leadingCoeff, hdeg_d, coeff_derivative]
      have hidx : S₂.card - 1 + 1 = P₂.natDegree := by omega
      rw [hidx, ← leadingCoeff, hP₂_monic.leadingCoeff, one_mul]
      norm_cast; omega
  rw [coeff_sub, hcoeff_P1d_P2, hcoeff_P1_P2d, hcoeff_rhs] at hcoeff_top
  have hS_eq : S₁.card = S₂.card := by
    have : (S₁.card : ℂ) = (S₂.card : ℂ) := sub_eq_zero.mp hcoeff_top
    exact Nat.cast_injective this
  have hS1m : S₁.card = m := by omega
  have hS2m : S₂.card = m := by omega
  -- Now let Q = P₂ - P₁, so deg Q < m and P₁' * Q - P₁ * Q' = c₀ * X^(m - 1)
  let Q : ℂ[X] := P₂ - P₁
  have hQ_eq : Polynomial.derivative P₁ * Q - P₁ * Polynomial.derivative Q = C c₀ * X ^ (m - 1) := by
    dsimp only [Q]
    rw [derivative_sub, mul_sub, mul_sub]
    linear_combination hW_id
  have hQ_ne : Q ≠ 0 := by
    intro h0
    rw [h0, mul_zero, derivative_zero, mul_zero, sub_zero] at hQ_eq
    have hcoeff := congrArg (fun p : ℂ[X] => p.coeff (m - 1)) hQ_eq
    simp at hcoeff
    exact hc₀ hcoeff.symm
  have hQ_deg_lt : Q.natDegree < m := by
    by_contra hge
    have hle : Q.natDegree ≤ m := by
      exact le_trans (natDegree_sub_le P₂ P₁) (max_le (by omega) (by omega))
    have hEq : Q.natDegree = m := by omega
    have hlead := leadingCoeff_ne_zero.mpr hQ_ne
    rw [leadingCoeff, hEq] at hlead
    have hcm : Q.coeff m = 0 := by
      dsimp only [Q]
      rw [coeff_sub, show m = P₂.natDegree by omega, ← leadingCoeff, hP₂_monic.leadingCoeff,
        show P₂.natDegree = P₁.natDegree by omega, ← leadingCoeff, hP₁_monic.leadingCoeff, sub_self]
    exact hlead hcm
  have hQ_deg_zero : Q.natDegree = 0 := by
    by_contra hqpos
    set q : ℕ := Q.natDegree
    have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hqpos
    have hq_lt : q < m := hQ_deg_lt
    have hP1d_deg : (Polynomial.derivative P₁).natDegree = m - 1 := by
      rw [natDegree_derivative_complex (by omega), hP₁_deg, hS1m]
    have hQd_deg : (Polynomial.derivative Q).natDegree = q - 1 :=
      natDegree_derivative_complex hq1
    have hP1d_ne : Polynomial.derivative P₁ ≠ 0 := by
      intro h0
      have hc := congrArg (fun p : ℂ[X] => p.coeff (m - 1)) h0
      rw [coeff_derivative, coeff_zero, show m - 1 + 1 = P₁.natDegree by omega,
        ← leadingCoeff, hP₁_monic.leadingCoeff, one_mul] at hc
      have : ((m - 1 : ℕ) : ℂ) + 1 = (m : ℂ) := by norm_cast; omega
      rw [this] at hc
      exact Nat.cast_ne_zero.mpr (by omega : m ≠ 0) hc
    have hQd_ne : Polynomial.derivative Q ≠ 0 := by
      intro h0
      have hc := congrArg (fun p : ℂ[X] => p.coeff (q - 1)) h0
      rw [coeff_derivative, coeff_zero, show q - 1 + 1 = Q.natDegree by omega, ← leadingCoeff] at hc
      have : ((q - 1 : ℕ) : ℂ) + 1 = (q : ℂ) := by norm_cast; omega
      rw [this] at hc
      exact mul_ne_zero (leadingCoeff_ne_zero.mpr hQ_ne) (Nat.cast_ne_zero.mpr (by omega : q ≠ 0)) hc
    have hc := congrArg (fun p : ℂ[X] => p.coeff (m + q - 1)) hQ_eq
    have hc_rhs : (C c₀ * X ^ (m - 1) : ℂ[X]).coeff (m + q - 1) = 0 := by
      rw [coeff_C_mul_X_pow]
      exact ite_eq_right (by omega)
    have hc_1 : (Polynomial.derivative P₁ * Q).coeff (m + q - 1) = (m : ℂ) * Q.leadingCoeff := by
      have hidx : (Polynomial.derivative P₁).natDegree + Q.natDegree = m + q - 1 := by
        rw [hP1d_deg]; omega
      rw [← hidx, coeff_mul_top hP1d_ne hQ_ne, leadingCoeff, hP1d_deg, coeff_derivative]
      have hm1 : m - 1 + 1 = P₁.natDegree := by omega
      rw [hm1, ← leadingCoeff, hP₁_monic.leadingCoeff, one_mul]
      have : ((m - 1 : ℕ) : ℂ) + 1 = (m : ℂ) := by norm_cast; omega
      rw [this]
    have hc_2 : (P₁ * Polynomial.derivative Q).coeff (m + q - 1) = (q : ℂ) * Q.leadingCoeff := by
      have hidx : P₁.natDegree + (Polynomial.derivative Q).natDegree = m + q - 1 := by
        rw [hP₁_deg, hS1m, hQd_deg]; omega
      rw [← hidx, coeff_mul_top hP₁_monic.ne_zero hQd_ne, hP₁_monic.leadingCoeff, one_mul,
        leadingCoeff, hQd_deg, coeff_derivative]
      have hq1' : q - 1 + 1 = Q.natDegree := by omega
      rw [hq1', ← leadingCoeff]
      have : ((q - 1 : ℕ) : ℂ) + 1 = (q : ℂ) := by exact_mod_cast (by omega : q - 1 + 1 = q)
      rw [this]; ring
    rw [coeff_sub, hc_1, hc_2, hc_rhs] at hc
    have hfac : ((m : ℂ) - (q : ℂ)) * Q.leadingCoeff = 0 := by linear_combination hc
    rcases mul_eq_zero.mp hfac with hmq | hql
    · have : (m : ℂ) = (q : ℂ) := sub_eq_zero.mp hmq
      have : m = q := Nat.cast_injective this
      omega
    · exact leadingCoeff_ne_zero.mpr hQ_ne hql
  -- So Q = C b for some b ≠ 0, and P₁' = m * X^(m - 1)
  have hQ_const : Q = C (Q.coeff 0) := eq_C_of_natDegree_eq_zero hQ_deg_zero
  set b : ℂ := Q.coeff 0
  have hb_ne : b ≠ 0 := by
    intro hb0; apply hQ_ne; rw [hQ_const, hb0, map_zero]
  rw [hQ_const, derivative_C, mul_zero, sub_zero] at hQ_eq
  have hP1d_eq : Polynomial.derivative P₁ = C (m : ℂ) * X ^ (m - 1) := by
    have hbc : b * (m : ℂ) = c₀ := by
      have hc := congrArg (fun p : ℂ[X] => p.coeff (m - 1)) hQ_eq
      rw [coeff_mul_C, coeff_derivative, coeff_C_mul_X_pow, ite_eq_left rfl] at hc
      have hm1 : m - 1 + 1 = P₁.natDegree := by omega
      rw [hm1, ← leadingCoeff, hP₁_monic.leadingCoeff, one_mul] at hc
      have hcast : ((m - 1 : ℕ) : ℂ) + 1 = (m : ℂ) := by norm_cast; omega
      rw [hcast] at hc
      linear_combination hc
    apply mul_right_cancel₀ (C_ne_zero.mpr hb_ne)
    rw [hQ_eq, ← hbc, map_mul]
    ring
  -- Read off all coefficients of P₁: P₁ = X^m + C (P₁.coeff 0)
  set a₀ : ℂ := P₁.coeff 0
  have hP1_eq : P₁ = X ^ m - C (-a₀) := by
    ext k
    by_cases hk0 : k = 0
    · rw [hk0, coeff_sub, coeff_X_pow, coeff_C, ite_eq_right (by omega), ite_eq_left rfl]
      dsimp only [a₀]
      ring
    · by_cases hkm : k = m
      · rw [hkm, show m = P₁.natDegree by omega, ← leadingCoeff, hP₁_monic.leadingCoeff,
          coeff_sub, coeff_X_pow, coeff_C, ite_eq_left rfl, ite_eq_right (by omega), sub_zero]
      · have hP1k : P₁.coeff k = 0 := by
          have hc := congrArg (fun p : ℂ[X] => p.coeff (k - 1)) hP1d_eq
          rw [coeff_derivative, coeff_C_mul_X_pow] at hc
          have hidx : k - 1 + 1 = k := by omega
          rw [hidx, ite_eq_right (by omega)] at hc
          have hkne : ((k - 1 : ℕ) : ℂ) + 1 ≠ 0 := by
            have : ((k - 1 : ℕ) : ℂ) + 1 = (k : ℂ) := by exact_mod_cast (by omega : k - 1 + 1 = k)
            rw [this]; exact Nat.cast_ne_zero.mpr hk0
          exact (mul_eq_zero.mp hc).resolve_right hkne
        rw [hP1k, coeff_sub, coeff_X_pow, coeff_C, ite_eq_right hkm, ite_eq_right hk0, sub_zero]
  have hP2_eq : P₂ = X ^ m - C (-(a₀ + b)) := by
    have : P₂ = P₁ + Q := by dsimp only [Q]; ring
    rw [this, hP1_eq, hQ_const, map_neg, map_neg, map_add]
    ring
  refine ⟨hS1m, hS2m, -a₀, -(a₀ + b), ?_, hP1_eq, hP2_eq⟩
  intro heq
  apply hb_ne
  linear_combination heq

/-! ### Section 3: Main Theorem -/

private lemma range_eq_roots_of_prod_eq_X_pow_sub_C {n : ℕ} (z : Fin n → ℂ)
    (c : ℂ)
    (hprod : (∏ i : Fin n, (X - C (z i))) = X ^ n - C c) :
    Set.range z = {ζ : ℂ | ζ ^ n = c} := by
  ext ζ
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  have heval := congrArg (fun p : ℂ[X] => p.eval ζ) hprod
  simp only [eval_prod, eval_sub, eval_X, eval_C, eval_pow] at heval
  rw [← sub_eq_zero, ← heval, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, Finset.mem_univ i, sub_self _⟩
  · rintro ⟨i, _, hi⟩
    exact ⟨i, (sub_eq_zero.mp hi).symm⟩

/--
Erdős Problem 974 (Two-Tuple Variant — Tijdeman 1966):
if `z : Fin n → ℂ` satisfies `z 0 = 1` and there exist distinct `a ≠ b` such that
`∑ i, z i ^ (a + j) = 0` and `∑ i, z i ^ (b + j) = 0` for all `j < n - 1`, then
`IsTuranConfiguration z` holds.
-/
theorem erdos_974.variants.two_tuples {n : ℕ} [NeZero n] (z : Fin n → ℂ) (hz : z 0 = 1)
    {a b : ℕ} (hab : a ≠ b) (ha : ∀ j < n - 1, ∑ i, z i ^ (a + j) = 0)
    (hb : ∀ j < n - 1, ∑ i, z i ^ (b + j) = 0) :
    IsTuranConfiguration z := by
  classical
  have hn_pos : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  -- Trivial case n = 1
  by_cases hn1 : n = 1
  · subst hn1
    refine ⟨fun _ => ?_, fun hev => absurd hev (by decide)⟩
    ext ζ
    simp only [Set.mem_range, Set.mem_ofPred_eq, pow_one]
    constructor
    · rintro ⟨i, rfl⟩
      rw [Fin.eq_zero i]; exact hz
    · rintro rfl
      exact ⟨0, hz⟩
  have hn2 : 2 ≤ n := by omega
  -- Neither a nor b can be 0 (since j = 0 < n - 1 gives ∑ 1 = n ≠ 0)
  have ha_pos : 1 ≤ a := by
    by_contra h0
    have ha0 : a = 0 := by omega
    have hsum := ha 0 (by omega)
    rw [ha0] at hsum
    simp only [zero_add, pow_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hsum
    exact (Nat.cast_ne_zero.mpr (NeZero.ne n)) hsum
  have hb_pos : 1 ≤ b := by
    by_contra h0
    have hb0 : b = 0 := by omega
    have hsum := hb 0 (by omega)
    rw [hb0] at hsum
    simp only [zero_add, pow_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hsum
    exact (Nat.cast_ne_zero.mpr (NeZero.ne n)) hsum
  -- All z i are pairwise distinct and nonzero
  obtain ⟨hinj, hnz⟩ := distinct_and_nonzero hn2 z hz ha_pos ha
  -- Let P(X) = ∏ (X - z i)
  let P : ℂ[X] := ∏ i : Fin n, (X - C (z i))
  have hP'_ne : ∀ k : Fin n, (Polynomial.derivative P).eval (z k) ≠ 0 := by
    intro k
    rw [deriv_prod_linear_eval]
    refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
    have hik : i ≠ k := (Finset.mem_erase.mp hi).1
    exact sub_ne_zero.mpr (fun h => hik (hinj h.symm))
  -- From pow_mul_deriv_eq_sum at a and b, deduce z k ^ a = z k ^ b for all k
  have hza_deriv : ∀ k : Fin n, z k ^ a * (Polynomial.derivative P).eval (z k) =
      (Polynomial.derivative P).eval 1 := by
    intro k
    have hk := pow_mul_deriv_eq_sum hn_pos z ha k
    have h0 := pow_mul_deriv_eq_sum hn_pos z ha 0
    rw [hz, one_pow, one_mul] at h0
    exact hk.trans h0.symm
  have hzb_deriv : ∀ k : Fin n, z k ^ b * (Polynomial.derivative P).eval (z k) =
      (Polynomial.derivative P).eval 1 := by
    intro k
    have hk := pow_mul_deriv_eq_sum hn_pos z hb k
    have h0 := pow_mul_deriv_eq_sum hn_pos z hb 0
    rw [hz, one_pow, one_mul] at h0
    exact hk.trans h0.symm
  have hpow_eq : ∀ k : Fin n, z k ^ a = z k ^ b := by
    intro k
    exact mul_right_cancel₀ (hP'_ne k) ((hza_deriv k).trans (hzb_deriv k).symm)
  -- Hence every z k is a D-th root of unity where D = max a b - min a b ≥ 1
  set D : ℕ := max a b - min a b
  have hD_pos : 1 ≤ D := by omega
  have hz_pow_D : ∀ k : Fin n, z k ^ D = 1 := by
    intro k
    have hmin_add : min a b + D = max a b := by omega
    have hpow_max : z k ^ max a b = z k ^ min a b := by
      rcases le_total a b with h | h
      · rw [max_eq_right h, min_eq_left h]; exact (hpow_eq k).symm
      · rw [max_eq_left h, min_eq_right h]; exact hpow_eq k
    have hmul : z k ^ min a b * z k ^ D = z k ^ min a b * 1 := by
      rw [← pow_add, hmin_add, hpow_max, mul_one]
    exact mul_left_cancel₀ (pow_ne_zero _ (hnz k)) hmul
  have hz_norm' : ∀ k : Fin n, ‖z k‖ = 1 := by
    intro k
    have h1 : ‖z k‖ ^ D = (1 : ℝ) ^ D := by rw [← norm_pow, hz_pow_D k, norm_one, one_pow]
    have hlt : ∀ x y : ℝ, 0 ≤ x → x < y → x ^ D < y ^ D :=
      fun x y hx hxy => pow_lt_pow_left₀ hxy hx (by omega)
    rcases lt_trichotomy ‖z k‖ 1 with h | h | h
    · exact absurd h1 (ne_of_lt (hlt _ _ (norm_nonneg _) h))
    · exact h
    · exact absurd h1 (ne_of_gt (hlt _ _ zero_le_one h))
  have hz_conj : ∀ k : Fin n, starRingEnd ℂ (z k) = (z k)⁻¹ := by
    intro k
    have hmul : z k * starRingEnd ℂ (z k) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz_norm' k]; norm_num
    exact eq_inv_of_mul_eq_one_right hmul
  -- Conjugate ha: pick K so that K * D ≥ a + n - 2, then z k ^ (K * D - (a + j)) = conj(z k) ^ (a + j)
  let K : ℕ := a + n
  have hKD_ge : a + (n - 2) ≤ K * D := by
    have : K ≤ K * D := Nat.le_mul_of_pos_right K (by omega)
    omega
  set a' : ℕ := K * D - (a + (n - 2))
  have ha'_sum : ∀ j < n - 1, ∑ i : Fin n, z i ^ (a' + j) = 0 := by
    intro j hj
    have hconj_eq : ∀ i : Fin n, z i ^ (a' + j) = starRingEnd ℂ (z i ^ (a + (n - 2 - j))) := by
      intro i
      rw [map_pow, hz_conj i, inv_pow]
      have hexp : (a' + j) + (a + (n - 2 - j)) = K * D := by omega
      have hmul : z i ^ (a' + j) * z i ^ (a + (n - 2 - j)) = 1 := by
        rw [← pow_add, hexp, pow_mul', hz_pow_D i, one_pow]
      exact eq_inv_of_mul_eq_one_left hmul
    simp_rw [hconj_eq, ← map_sum]
    rw [ha (n - 2 - j) (by omega), map_zero]
  have hza'_eq : ∀ k : Fin n, z k ^ a' = z k ^ a := by
    intro k
    have hk := pow_mul_deriv_eq_sum hn_pos z ha'_sum k
    have h0 := pow_mul_deriv_eq_sum hn_pos z ha'_sum 0
    rw [hz, one_pow, one_mul] at h0
    exact mul_right_cancel₀ (hP'_ne k) ((hk.trans h0.symm).trans (hza_deriv k).symm)
  have hz_pow_sym : ∀ k : Fin n, z k ^ (2 * a + (n - 2)) = 1 := by
    intro k
    have hexp : a' + (a + (n - 2)) = K * D := by omega
    have hmul : z k ^ a' * z k ^ (a + (n - 2)) = 1 := by
      rw [← pow_add, hexp, pow_mul', hz_pow_D k, one_pow]
    rw [hza'_eq k, ← pow_add] at hmul
    have : a + (a + (n - 2)) = 2 * a + (n - 2) := by omega
    rwa [this] at hmul
  -- Let M ≥ 1 be the minimal positive common exponent of all z k
  have hex_M : ∃ M : ℕ, 1 ≤ M ∧ ∀ k : Fin n, z k ^ M = 1 := ⟨D, hD_pos, hz_pow_D⟩
  let M : ℕ := Nat.find hex_M
  have hM_spec : 1 ≤ M ∧ ∀ k : Fin n, z k ^ M = 1 := Nat.find_spec hex_M
  have hM_pos : 1 ≤ M := hM_spec.1
  have hz_pow_M : ∀ k : Fin n, z k ^ M = 1 := hM_spec.2
  have hM_dvd : ∀ N : ℕ, (∀ k : Fin n, z k ^ N = 1) → M ∣ N := by
    intro N hN
    by_contra hndvd
    set rem := N % M
    have hrem_pos : 1 ≤ rem := by
      have : rem ≠ 0 := fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0)
      omega
    have hrem_lt : rem < M := Nat.mod_lt N (by omega)
    have hrem_pow : ∀ k : Fin n, z k ^ rem = 1 := by
      intro k
      have hdiv : M * (N / M) + rem = N := Nat.div_add_mod N M
      have h1 : z k ^ (M * (N / M)) * z k ^ rem = 1 := by
        rw [← pow_add, hdiv, hN k]
      rw [pow_mul, hz_pow_M k, one_pow, one_mul] at h1
      exact h1
    exact Nat.find_min hex_M hrem_lt ⟨hrem_pos, hrem_pow⟩
  -- Reduce a modulo M: r = a % M
  set r : ℕ := a % M
  have hr_lt : r < M := Nat.mod_lt a (by omega)
  have hz_pow_r : ∀ k : Fin n, z k ^ r = z k ^ a := by
    intro k
    have hdiv : M * (a / M) + r = a := Nat.div_add_mod a M
    rw [← hdiv, pow_add, pow_mul, hz_pow_M k, one_pow, one_mul]
  have hr_sum : ∀ j < n - 1, ∑ i : Fin n, z i ^ (r + j) = 0 := by
    intro j hj
    have : ∀ i : Fin n, z i ^ (r + j) = z i ^ (a + j) := fun i => by
      rw [pow_add, pow_add, hz_pow_r i]
    simp_rw [this]
    exact ha j hj
  have hr_pos : 1 ≤ r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    have hsum := hr_sum 0 (by omega)
    rw [hr0] at hsum
    simp only [zero_add, pow_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hsum
    exact (Nat.cast_ne_zero.mpr (NeZero.ne n)) hsum
  have hr_upper : r + (n - 2) < M := by
    by_contra hge
    have hle : M ≤ r + (n - 2) := by omega
    set j0 : ℕ := M - r
    have hj0_lt : j0 < n - 1 := by omega
    have hsum := hr_sum j0 hj0_lt
    have heq : r + j0 = M := by omega
    rw [heq] at hsum
    simp_rw [hz_pow_M] at hsum
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum
    exact (Nat.cast_ne_zero.mpr (NeZero.ne n)) hsum
  have h2r_eq_M : 2 * r + (n - 2) = M := by
    have hpow_2r : ∀ k : Fin n, z k ^ (2 * r + (n - 2)) = 1 := by
      intro k
      have : z k ^ (2 * r + (n - 2)) = z k ^ (2 * a + (n - 2)) := by
        rw [pow_add, pow_add, two_mul, two_mul, pow_add, pow_add, hz_pow_r k]
      rw [this, hz_pow_sym k]
    obtain ⟨q, hq⟩ := hM_dvd (2 * r + (n - 2)) hpow_2r
    have hgt0 : 0 < 2 * r + (n - 2) := by omega
    have hlt2M : 2 * r + (n - 2) < 2 * M := by omega
    have hq1 : q = 1 := by nlinarith
    rw [hq1, mul_one] at hq
    exact hq
  -- Key relation: z k ^ r * P'(z k) = C₀ ≠ 0
  set C₀ : ℂ := (Polynomial.derivative P).eval 1
  have hC₀_ne : C₀ ≠ 0 := by dsimp only [C₀]; rw [← hz]; exact hP'_ne 0
  have hzr_deriv : ∀ k : Fin n, z k ^ r * (Polynomial.derivative P).eval (z k) = C₀ := by
    intro k; rw [hz_pow_r k]; exact hza_deriv k
  -- Split into Odd n and Even n
  constructor
  · -- Odd n: write n = 2*m + 1, M = 2*(r + m) - 1
    rintro ⟨m, hm_eq⟩
    have hm1 : 1 ≤ m := by omega
    have hM_odd : M = 2 * (r + m) - 1 := by omega
    -- Define square roots ζ k = z k ^ (r + m), so (ζ k)^2 = z k and (ζ k)^M = 1
    let ζ : Fin n → ℂ := fun k => z k ^ (r + m)
    have hζ_sq : ∀ k : Fin n, ζ k ^ 2 = z k := by
      intro k
      dsimp only [ζ]
      rw [← pow_mul, show (r + m) * 2 = M + 1 by omega, pow_succ, hz_pow_M k, one_mul]
    have hζ_nz : ∀ k : Fin n, ζ k ≠ 0 := fun k h0 => by
      have := hζ_sq k; rw [h0, zero_pow (by norm_num)] at this; exact hnz k this.symm
    have hζ_inj : Function.Injective ζ := fun i j hij =>
      hinj (by rw [← hζ_sq i, ← hζ_sq j, hij])
    let S₁ : Finset ℂ := Finset.univ.image ζ
    let S₂ : Finset ℂ := Finset.univ.image (fun k => -ζ k)
    have hS₁_card : S₁.card = n := by
      dsimp only [S₁]; rw [Finset.card_image_of_injective _ hζ_inj, Finset.card_univ, Fintype.card_fin]
    have hnegζ_inj : Function.Injective (fun k => -ζ k) := fun i j hij => hζ_inj (neg_injective hij)
    have hS₂_card : S₂.card = n := by
      dsimp only [S₂]
      rw [Finset.card_image_of_injective _ hnegζ_inj, Finset.card_univ, Fintype.card_fin]
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hx2
      have hsq : z i = z j := by rw [← hζ_sq i, ← hζ_sq j, ← hj, neg_sq]
      have hij : i = j := hinj hsq
      subst hij
      have : ζ i = 0 := by
        have : ζ i + ζ i = 0 := by linear_combination -hj
        exact (mul_eq_zero.mp (by linear_combination this : (2 : ℂ) * ζ i = 0)).resolve_left (by norm_num)
      exact hζ_nz i this
    -- Product of (X - α) over S₁ and S₂ equals P(X^2)
    have hprod_eq : (∏ x ∈ S₁, (X - C x)) * (∏ y ∈ S₂, (X - C y)) = P.comp (X ^ 2) := by
      have h1 : (∏ x ∈ S₁, (X - C x)) = ∏ k : Fin n, (X - C (ζ k)) :=
        Finset.prod_image (fun i _ j _ hij => hζ_inj hij)
      have h2 : (∏ y ∈ S₂, (X - C y)) = ∏ k : Fin n, (X - C (-ζ k)) :=
        Finset.prod_image (fun i _ j _ hij => (neg_injective.comp hζ_inj) hij)
      rw [h1, h2, ← Finset.prod_mul_distrib]
      dsimp only [P]
      rw [prod_comp]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [sub_comp, X_comp, C_comp, ← hζ_sq k]
      have hsq : C (ζ k ^ 2) = C (ζ k) ^ 2 := map_pow C (ζ k) 2
      rw [hsq, map_neg]
      ring
    -- Derivative of P(X^2) at ±ζ k equals ±2 C₀ (±ζ k)^(n - 1)
    have hderiv_comp : Polynomial.derivative (P.comp (X ^ 2)) =
        (Polynomial.derivative P).comp (X ^ 2) * (C (2 : ℂ) * X) := by
      rw [derivative_comp, derivative_X_pow]
      simp [C_ofNat]
      ring
    have hζ_pow_rel : ∀ k : Fin n, ζ k ^ (2 * r) * ζ k ^ (n - 1) = ζ k := by
      intro k
      rw [← pow_add, show 2 * r + (n - 1) = M + 1 by omega, pow_succ]
      have hζM : ζ k ^ M = 1 := by
        dsimp only [ζ]; rw [← pow_mul, mul_comm, pow_mul, hz_pow_M k, one_pow]
      rw [hζM, one_mul]
    have h1 : ∀ α ∈ S₁, (Polynomial.derivative ((∏ x ∈ S₁, (X - C x)) * (∏ y ∈ S₂, (X - C y)))).eval α =
        (2 * C₀) * α ^ (n - 1) := by
      intro α hα
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hα
      rw [hprod_eq, hderiv_comp, eval_mul, eval_comp, eval_pow, eval_X, hζ_sq k,
        eval_mul, eval_C, eval_X]
      have hzk_r : z k ^ r = ζ k ^ (2 * r) := by
        rw [← hζ_sq k, ← pow_mul]
      apply mul_left_cancel₀ (pow_ne_zero r (hnz k))
      calc z k ^ r * ((Polynomial.derivative P).eval (z k) * (2 * ζ k))
          = (z k ^ r * (Polynomial.derivative P).eval (z k)) * (2 * ζ k) := by ring
        _ = C₀ * (2 * ζ k) := by rw [hzr_deriv k]
        _ = (2 * C₀) * (ζ k ^ (2 * r) * ζ k ^ (n - 1)) := by rw [hζ_pow_rel k]; ring
        _ = z k ^ r * (2 * C₀ * ζ k ^ (n - 1)) := by rw [hzk_r]; ring
    have h2 : ∀ β ∈ S₂, (Polynomial.derivative ((∏ x ∈ S₁, (X - C x)) * (∏ y ∈ S₂, (X - C y)))).eval β =
        -((2 * C₀) * β ^ (n - 1)) := by
      intro β hβ
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hβ
      rw [hprod_eq, hderiv_comp, eval_mul, eval_comp, eval_pow, eval_X, neg_sq, hζ_sq k,
        eval_mul, eval_C, eval_X]
      have hneven : Even (n - 1) := ⟨m, by omega⟩
      rw [hneven.neg_pow]
      have hk1 := h1 (ζ k) (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩)
      rw [hprod_eq, hderiv_comp, eval_mul, eval_comp, eval_pow, eval_X, hζ_sq k,
        eval_mul, eval_C, eval_X] at hk1
      linear_combination -hk1
    obtain ⟨_, _, u, v, _, hP1_eq, hP2_eq⟩ :=
      wronskian_classification hn_pos (mul_ne_zero (by norm_num) hC₀_ne) S₁ S₂ hdisj
        (by omega) h1 h2
    -- Notice S₂ = -S₁ and n is odd, so P₂(X) = -P₁(-X) = X^n + C u, hence v = -u
    have hv_eq : v = -u := by
      have hrel : (∏ y ∈ S₂, (X - C y)) = -((∏ x ∈ S₁, (X - C x)).comp (-X)) := by
        have h1' : (∏ x ∈ S₁, (X - C x)) = ∏ k : Fin n, (X - C (ζ k)) :=
          Finset.prod_image (fun i _ j _ hij => hζ_inj hij)
        have h2' : (∏ y ∈ S₂, (X - C y)) = ∏ k : Fin n, (X - C (-ζ k)) :=
          Finset.prod_image (fun i _ j _ hij => (neg_injective.comp hζ_inj) hij)
        rw [h1', h2', prod_comp]
        have hneg : ∀ k : Fin n, (X - C (ζ k)).comp (-X) = -(X - C (-ζ k)) := by
          intro k; rw [sub_comp, X_comp, C_comp, map_neg]; ring
        simp_rw [hneg, Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
        have hodd : Odd n := ⟨m, hm_eq⟩
        rw [hodd.neg_one_pow]
        ring
      rw [hP2_eq, hP1_eq, sub_comp, pow_comp, X_comp, C_comp] at hrel
      have hodd : Odd n := ⟨m, hm_eq⟩
      rw [hodd.neg_pow] at hrel
      have hc0 := congrArg (fun p : ℂ[X] => p.coeff 0) hrel
      simp at hc0
      linear_combination -hc0
    -- Therefore P(X^2) = (X^n - u)(X^n + u) = X^(2n) - u^2, so P(X) = X^n - u^2
    have hPcomp : P.comp (X ^ 2) = (X ^ n - C (u ^ 2)).comp (X ^ 2) := by
      rw [← hprod_eq, hP1_eq, hP2_eq, hv_eq, sub_comp, pow_comp, X_comp, C_comp, ← pow_mul]
      rw [map_neg, map_pow, show 2 * n = n + n by omega, pow_add]
      ring
    have hP_eq : P = X ^ n - C (u ^ 2) := by
      have hcomp_inj : ∀ p q : ℂ[X], p.comp (X ^ 2) = q.comp (X ^ 2) → p = q := by
        intro p q hpq
        ext k
        have hc := congrArg (fun f : ℂ[X] => f.coeff (2 * k)) hpq
        have hcoeff_sq : ∀ f : ℂ[X], (f.comp (X ^ 2)).coeff (2 * k) = f.coeff k := by
          intro f
          rw [comp_eq_sum_left, Polynomial.sum_def, finsetSum_coeff]
          refine (Finset.sum_eq_single k (fun j _ hjk => ?_) (fun hk => ?_)).trans ?_
          · rw [← pow_mul, coeff_C_mul_X_pow, ite_eq_right (by omega)]
          · rw [notMem_support_iff.mp hk, map_zero, zero_mul, coeff_zero]
          · rw [← pow_mul, coeff_C_mul_X_pow, ite_eq_left rfl]
        rwa [hcoeff_sq p, hcoeff_sq q] at hc
      exact hcomp_inj P (X ^ n - C (u ^ 2)) hPcomp
    have hu2 : u ^ 2 = 1 := by
      have h0 : P.eval 1 = 0 := by
        dsimp only [P]; rw [eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ 0) (by simp [hz])
      rw [hP_eq, eval_sub, eval_pow, eval_X, one_pow, eval_C] at h0
      exact (sub_eq_zero.mp h0).symm
    rw [hu2] at hP_eq
    exact range_eq_roots_of_prod_eq_X_pow_sub_C z 1 hP_eq
  · -- Even n: write n = 2*m, M = 2*(r + m - 1), split by z k ^ (r + m - 1) = ±1
    rintro ⟨m, hm_eq⟩
    have hm1 : 1 ≤ m := by omega
    have hhalf : n / 2 = m := by omega
    have hM_even : M = 2 * (r + m - 1) := by omega
    let ε : Fin n → ℂ := fun k => z k ^ (r + m - 1)
    have hε_sq : ∀ k : Fin n, ε k ^ 2 = 1 := by
      intro k
      dsimp only [ε]
      rw [← pow_mul, show (r + m - 1) * 2 = M by omega, hz_pow_M k]
    have hε_pm : ∀ k : Fin n, ε k = 1 ∨ ε k = -1 := fun k => sq_eq_one_iff.mp (hε_sq k)
    let I₁ : Finset (Fin n) := Finset.univ.filter (fun k => ε k = 1)
    let I₂ : Finset (Fin n) := Finset.univ.filter (fun k => ε k = -1)
    let S₁ : Finset ℂ := I₁.image z
    let S₂ : Finset ℂ := I₂.image z
    have hI_disj : Disjoint I₁ I₂ := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      have e1 : ε k = 1 := (Finset.mem_filter.mp hk1).2
      have e2 : ε k = -1 := (Finset.mem_filter.mp hk2).2
      have : (1 : ℂ) = -1 := e1.symm.trans e2
      norm_num at this
    have hI_union : I₁ ∪ I₂ = Finset.univ := by
      ext k
      simp only [I₁, I₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact hε_pm k
    have hS_disj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨i, hi1, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨j, hj2, hji⟩ := Finset.mem_image.mp hx2
      have hij : j = i := hinj hji
      subst hij
      exact Finset.disjoint_left.mp hI_disj hi1 hj2
    have hS_card : S₁.card + S₂.card = 2 * m := by
      dsimp only [S₁, S₂]
      rw [Finset.card_image_of_injective _ hinj, Finset.card_image_of_injective _ hinj,
        ← Finset.card_union_of_disjoint hI_disj, hI_union, Finset.card_univ, Fintype.card_fin]
      omega
    have hprod_eq : (∏ x ∈ S₁, (X - C x)) * (∏ y ∈ S₂, (X - C y)) = P := by
      dsimp only [S₁, S₂, P]
      rw [Finset.prod_image (fun i _ j _ h => hinj h),
        Finset.prod_image (fun i _ j _ h => hinj h),
        ← Finset.prod_union hI_disj, hI_union]
    have hderiv_rel : ∀ k : Fin n, (Polynomial.derivative P).eval (z k) =
        ε k * (C₀ * z k ^ (m - 1)) := by
      intro k
      apply mul_left_cancel₀ (pow_ne_zero r (hnz k))
      rw [hzr_deriv k]
      dsimp only [ε]
      have hexp : r + (r + m - 1) + (m - 1) = M := by omega
      calc C₀ = C₀ * z k ^ M := by rw [hz_pow_M k, mul_one]
        _ = C₀ * (z k ^ r * z k ^ (r + m - 1) * z k ^ (m - 1)) := by
            rw [← pow_add, ← pow_add, hexp]
        _ = z k ^ r * (z k ^ (r + m - 1) * (C₀ * z k ^ (m - 1))) := by ring
    have h1 : ∀ α ∈ S₁, (Polynomial.derivative ((∏ x ∈ S₁, (X - C x)) * (∏ y ∈ S₂, (X - C y)))).eval α =
        C₀ * α ^ (m - 1) := by
      intro α hα
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hα
      rw [hprod_eq, hderiv_rel k, (Finset.mem_filter.mp hk).2, one_mul]
    have h2 : ∀ β ∈ S₂, (Polynomial.derivative ((∏ x ∈ S₁, (X - C x)) * (∏ y ∈ S₂, (X - C y)))).eval β =
        -(C₀ * β ^ (m - 1)) := by
      intro β hβ
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hβ
      rw [hprod_eq, hderiv_rel k, (Finset.mem_filter.mp hk).2, neg_one_mul]
    obtain ⟨_, hS2_m, u, v, huv, hP1_eq, hP2_eq⟩ :=
      wronskian_classification hm1 hC₀_ne S₁ S₂ hS_disj hS_card h1 h2
    -- Since z 0 = 1 ∈ S₁, u = 1
    have h1mem : (1 : ℂ) ∈ S₁ := by
      refine Finset.mem_image.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hz⟩
      dsimp only [ε]; rw [hz, one_pow]
    have hu1 : u = 1 := by
      have h0 : (∏ x ∈ S₁, (X - C x)).eval 1 = 0 := by
        rw [eval_prod]; exact Finset.prod_eq_zero h1mem (by simp)
      rw [hP1_eq, eval_sub, eval_pow, eval_X, one_pow, eval_C] at h0
      exact (sub_eq_zero.mp h0).symm
    -- Since S₂.card = m ≥ 1, S₂ has a root z k with ‖z k‖ = 1, so ‖v‖ = 1
    have hv_norm : ‖v‖ = 1 := by
      have hne : S₂.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨w, hw⟩ := hne
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hw
      have h0 : (∏ y ∈ S₂, (X - C y)).eval (z k) = 0 := by
        rw [eval_prod]; exact Finset.prod_eq_zero hw (by simp)
      rw [hP2_eq, eval_sub, eval_pow, eval_X, eval_C] at h0
      have hv_eq : v = z k ^ m := (sub_eq_zero.mp h0).symm
      rw [hv_eq, norm_pow, hz_norm' k, one_pow]
    refine ⟨v, hv_norm, hu1 ▸ huv.symm, ?_⟩
    rw [hhalf]
    ext ζ
    simp only [Set.mem_range, Set.mem_union, Set.mem_ofPred_eq]
    have heval := congrArg (fun p : ℂ[X] => p.eval ζ) hprod_eq
    rw [hP1_eq, hP2_eq, hu1] at heval
    simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_C, P, eval_prod] at heval
    rw [← sub_eq_zero (a := ζ ^ m) (b := 1), ← sub_eq_zero (a := ζ ^ m) (b := v),
      ← mul_eq_zero, heval, Finset.prod_eq_zero_iff]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i, Finset.mem_univ i, sub_self _⟩
    · rintro ⟨i, _, hi⟩
      exact ⟨i, (sub_eq_zero.mp hi).symm⟩

end Erdos974
