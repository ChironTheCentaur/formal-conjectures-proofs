/-
Copyright 2026 The Formal Conjectures Authors.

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

public import Mathlib

/-!
# Erdős Problem 990

*References:*
- [erdosproblems.com/990](https://www.erdosproblems.com/990)
- [APSSV26b] B. Alexeev, M. Putterman, M. Sawhney, M. Sellke, and G. Valiant, *Short proofs in
  combinatorics, probability, and number theory II*. arXiv:2604.06609 (2026).
- [ErTu50] Erdős, P. and Turán, P., *On the distribution of roots of polynomials*. Ann. of Math. (2)
  (1950), 105-119.
- [Ha72b] Hayman, W. K., *Angular value distribution of power series with gaps*. Proc. London Math.
  Soc. (3) (1972), 590-624.
-/

@[expose] public section

/-!
# Erdős Problem 990: root angles of sparse polynomials (FC-P60)

Proofs of `Erdos990.erdos_990.variants.hayman` and `Erdos990.erdos_990.variants.counterexample`
from `FormalConjectures/ErdosProblems/990.lean` (google-deepmind/formal-conjectures @ 5df6107b116f).
The definitions `rootArgCount` and `M` and both statements are copied verbatim (attributes dropped).

Both proofs are our own (written clean-room; the unlicensed plby/lean-proofs file was not used).

* `hayman`. For a direction `φ` with no root on the ray `e^{iφ}·(0,∞)`, the continuous argument of
  `r ↦ f(r e^{iφ})` (`r ≥ 0`) moves from `Σ arg(-w)` to `0`, where `w` runs over the rotated roots.
  If it moved by more than `(n-1)π`, the intermediate value theorem would give `n` distinct positive
  zeros of the real polynomial `r ↦ Re(c f(r e^{iφ}))`, which has at most `n` terms; Descartes' rule
  of signs (`Polynomial.roots_countP_pos_le_signVariations`) forbids that (`ray_bound`). Comparing two
  root-free rays gives `|2πN - dL| ≤ 2(n-1)π` for the arc between them (`arc_count`), and moving the
  rays by an arbitrarily small `ε` that avoids the finitely many root directions handles closed
  intervals with roots on their ends.
* `counterexample`. Starting from `X - 1`, the step `F' = L·X^{E-1}·G`, `F(1) = 0` (`step`) adds one
  term and one order of vanishing at `1`, keeps integer coefficients, and (by Descartes) has nonzero
  constant term, so `|F(0)| ≥ 1`. For large `E` the coefficient sum stays below `(2+ε)` times the leading
  coefficient. A final rescaling `x ↦ u x` balances `|F(0)|` against twice the leading coefficient and
  gives `M < (79/38)·√2 < 3`.
-/

open Polynomial

open scoped Real

namespace Erdos990

open scoped Classical in
/--
The number of roots of `f`, counted with multiplicity, whose argument lies in `I`. The argument
is normalised to `[0, 2π)`.
-/
noncomputable def rootArgCount (f : ℂ[X]) (I : Set ℝ) : ℕ :=
  f.roots.countP fun z =>
    (if Complex.arg z < 0 then Complex.arg z + 2 * π else Complex.arg z) ∈ I

/--
For $f = a_0 + \cdots + a_dx^d$, the quantity
$M=\frac{\lvert a_0\rvert+\cdots +\lvert a_d\rvert}{(\lvert a_0\rvert\lvert a_d\rvert)^{1/2}}$.
-/
noncomputable def M (f : ℂ[X]) : ℝ :=
  (∑ i ∈ Finset.range (f.natDegree + 1), ‖f.coeff i‖) /
    Real.sqrt (‖f.coeff 0‖ * ‖f.leadingCoeff‖)

namespace RootAnglesFC

/-! ### Descartes-type bounds, the counterexample construction -/

/-- The product `∏_{j ∈ supp G, j ≠ k} (E + j)`. -/
noncomputable def P (G : ℝ[X]) (E k : ℕ) : ℝ := ∏ j ∈ G.support.erase k, ((E : ℝ) + j)

noncomputable def L (G : ℝ[X]) (E : ℕ) : ℝ := ∏ j ∈ G.support, ((E : ℝ) + j)

noncomputable def z (G : ℝ[X]) (E : ℕ) : ℝ := -∑ k ∈ G.support, G.coeff k * P G E k

noncomputable def step (G : ℝ[X]) (E : ℕ) : ℝ[X] :=
  C (z G E) + ∑ k ∈ G.support, monomial (E + k) (G.coeff k * P G E k)

lemma P_pos (G : ℝ[X]) {E : ℕ} (hE : 1 ≤ E) (k : ℕ) : 0 < P G E k :=
  Finset.prod_pos fun j _ => by
    have : (1:ℝ) ≤ E := by exact_mod_cast hE
    have : (0:ℝ) ≤ j := j.cast_nonneg
    linarith

lemma L_pos (G : ℝ[X]) {E : ℕ} (hE : 1 ≤ E) : 0 < L G E :=
  Finset.prod_pos fun j _ => by
    have : (1:ℝ) ≤ E := by exact_mod_cast hE
    have : (0:ℝ) ≤ j := j.cast_nonneg
    linarith

lemma mul_P {G : ℝ[X]} {E k : ℕ} (hk : k ∈ G.support) : ((E : ℝ) + k) * P G E k = L G E :=
  Finset.mul_prod_erase G.support (fun j : ℕ => (E : ℝ) + j) hk

lemma step_coeff_add (G : ℝ[X]) {E : ℕ} (hE : 1 ≤ E) (k : ℕ) :
    (step G E).coeff (E + k) = G.coeff k * P G E k := by
  classical
  have h1 : E + k ≠ 0 := by omega
  have h2 : ∀ b, (E + b = E + k) ↔ (b = k) := fun b => by omega
  simp only [step, coeff_add, coeff_C, finsetSum_coeff, coeff_monomial, h1, ite_false, zero_add, h2]
  rw [Finset.sum_ite_eq']
  split_ifs with hk
  · rfl
  · simp [notMem_support_iff.mp hk]

lemma step_coeff_zero (G : ℝ[X]) {E : ℕ} (hE : 1 ≤ E) : (step G E).coeff 0 = z G E := by
  classical
  have h2 : E ≠ 0 := by omega
  simp [step, coeff_C, finsetSum_coeff, coeff_monomial, h2]

lemma step_coeff_of_lt (G : ℝ[X]) {E i : ℕ} (h0 : i ≠ 0) (hi : i < E) :
    (step G E).coeff i = 0 := by
  classical
  have h2 : ∀ b, (E + b = i) ↔ False := fun b => iff_false_intro (by omega)
  simp [step, coeff_C, finsetSum_coeff, coeff_monomial, h2, h0]

lemma step_eval_one (G : ℝ[X]) (E : ℕ) : (step G E).eval 1 = 0 := by
  simp [step, eval_finsetSum, z]

lemma step_derivative (G : ℝ[X]) {E : ℕ} (hE : 1 ≤ E) :
    derivative (step G E) = C (L G E) * X ^ (E - 1) * G := by
  classical
  have hG : C (L G E) * X ^ (E - 1) * G =
      ∑ k ∈ G.support, C (L G E) * X ^ (E - 1) * monomial k (G.coeff k) := by
    rw [← Finset.mul_sum, ← as_sum_support]
  rw [hG]
  simp only [step, derivative_add, derivative_C, zero_add, derivative_sum, derivative_monomial]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [show C (L G E) * X ^ (E - 1) * monomial k (G.coeff k) =
      monomial (k + (E - 1)) (L G E * G.coeff k) by
    rw [mul_assoc, X_pow_mul_monomial, C_mul_monomial]]
  rw [← mul_P hk, show E + k - 1 = k + (E - 1) by omega]
  congr 1
  push_cast; ring

lemma signVariations_le_card (P : ℝ[X]) : P.signVariations ≤ P.support.card - 1 := by
  induction h : P.support.card generalizing P with
  | zero =>
    rw [Finset.card_eq_zero, support_eq_empty] at h; subst h; simp [signVariations_zero]
  | succ c ih =>
    have h1 := signVariations_le_eraseLead_succ P
    have hc : P.eraseLead.support.card = c := card_support_eraseLead' h
    by_cases he : P.eraseLead = 0
    · have : P = monomial P.natDegree P.leadingCoeff := by
        have := eraseLead_add_monomial_natDegree_leadingCoeff P
        rw [he, zero_add] at this; exact this.symm
      rw [this, signVariations_monomial]; omega
    · have hc1 : 1 ≤ c := by
        rw [← hc]; exact Finset.card_pos.mpr (support_nonempty.mpr he)
      have := ih P.eraseLead hc; omega

theorem rootMultiplicity_pos_le (P : ℝ[X]) {x : ℝ} (hx : 0 < x) :
    P.rootMultiplicity x ≤ P.support.card - 1 := by
  classical
  rw [← count_roots]
  calc P.roots.count x ≤ P.roots.countP (0 < ·) := by
        rw [Multiset.count_eq_card_filter_eq, Multiset.countP_eq_card_filter]
        apply Multiset.card_le_card
        apply Multiset.monotone_filter_right
        intro y hy; exact hy ▸ hx
    _ ≤ P.signVariations := roots_countP_pos_le_signVariations P
    _ ≤ _ := signVariations_le_card P


/-- Coefficientwise integrality. -/
def IsIntPoly (G : ℝ[X]) : Prop := ∀ k, ∃ q : ℤ, G.coeff k = q

structure Good (m : ℕ) (G : ℝ[X]) : Prop where
  ne : G ≠ 0
  mult : G.rootMultiplicity 1 = m
  card : G.support.card = m + 1
  int : IsIntPoly G

lemma step_coeff_cases (G : ℝ[X]) {E : ℕ} (hE : 1 ≤ E) (i : ℕ) :
    (step G E).coeff i = if i = 0 then z G E else if E ≤ i then G.coeff (i - E) * P G E (i - E)
      else 0 := by
  split_ifs with h0 h1
  · subst h0; exact step_coeff_zero G hE
  · have := step_coeff_add G hE (i - E); rwa [show E + (i - E) = i by omega] at this
  · exact step_coeff_of_lt G h0 (by omega)

lemma step_support_subset (G : ℝ[X]) {E : ℕ} (hE : 1 ≤ E) :
    (step G E).support ⊆ insert 0 (G.support.map (addLeftEmbedding E)) := by
  intro i hi
  rw [mem_support_iff, step_coeff_cases G hE] at hi
  rw [Finset.mem_insert, Finset.mem_map]
  split_ifs at hi with h0 h1
  · exact Or.inl h0
  · right; refine ⟨i - E, ?_, ?_⟩
    · rw [mem_support_iff]; intro h; apply hi; rw [h, zero_mul]
    · simp; omega
  · exact absurd rfl hi

lemma step_support_subset_of_z (G : ℝ[X]) {E : ℕ} (hE : 1 ≤ E) (hz : z G E = 0) :
    (step G E).support ⊆ G.support.map (addLeftEmbedding E) := by
  intro i hi
  have := step_support_subset G hE hi
  rw [Finset.mem_insert] at this
  rcases this with h | h
  · subst h; rw [mem_support_iff, step_coeff_zero G hE] at hi; exact absurd hz hi
  · exact h

lemma step_ne (G : ℝ[X]) (hG : G ≠ 0) {E : ℕ} (hE : 1 ≤ E) : step G E ≠ 0 := by
  intro h
  have := step_derivative G hE
  rw [h, derivative_zero] at this
  have hL := (L_pos G hE).ne'
  exact (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hL) (pow_ne_zero _ X_ne_zero)) hG) this.symm

lemma step_mult (G : ℝ[X]) (hG : G ≠ 0) {E : ℕ} (hE : 1 ≤ E) :
    (step G E).rootMultiplicity 1 = G.rootMultiplicity 1 + 1 := by
  have hroot : (step G E).IsRoot 1 := step_eval_one G E
  have h1 := derivative_rootMultiplicity_of_root hroot
  rw [step_derivative G hE] at h1
  have hL := (L_pos G hE).ne'
  have hA : C (L G E) * X ^ (E - 1) ≠ 0 := mul_ne_zero (C_ne_zero.mpr hL) (pow_ne_zero _ X_ne_zero)
  rw [rootMultiplicity_mul (mul_ne_zero hA hG)] at h1
  have h0 : (C (L G E) * X ^ (E - 1)).rootMultiplicity 1 = 0 := by
    apply rootMultiplicity_eq_zero; simp [hL]
  rw [h0, zero_add] at h1
  have hpos : 0 < (step G E).rootMultiplicity 1 :=
    (rootMultiplicity_pos (step_ne G hG hE)).mpr hroot
  omega

lemma step_z_ne (G : ℝ[X]) {m : ℕ} (hG : Good m G) {E : ℕ} (hE : 1 ≤ E) : z G E ≠ 0 := by
  intro hz
  have hcard : (step G E).support.card ≤ m + 1 := by
    have := Finset.card_le_card (step_support_subset_of_z G hE hz)
    rwa [Finset.card_map, hG.card] at this
  have := rootMultiplicity_pos_le (step G E) one_pos
  rw [step_mult G hG.ne hE, hG.mult] at this
  omega

lemma step_support (G : ℝ[X]) {m : ℕ} (hG : Good m G) {E : ℕ} (hE : 1 ≤ E) :
    (step G E).support = insert 0 (G.support.map (addLeftEmbedding E)) := by
  apply (step_support_subset G hE).antisymm
  intro i hi
  rw [Finset.mem_insert, Finset.mem_map] at hi
  rw [mem_support_iff]
  rcases hi with h | ⟨k, hk, rfl⟩
  · subst h; rw [step_coeff_zero G hE]; exact step_z_ne G hG hE
  · simp only [addLeftEmbedding_apply]
    rw [step_coeff_add G hE]
    exact mul_ne_zero (mem_support_iff.mp hk) (P_pos G hE k).ne'

lemma step_int (G : ℝ[X]) (hG : IsIntPoly G) {E : ℕ} (hE : 1 ≤ E) : IsIntPoly (step G E) := by
  have hP : ∀ k, ∃ q : ℤ, P G E k = q := fun k =>
    ⟨∏ j ∈ G.support.erase k, ((E : ℤ) + j), by simp [P]⟩
  intro i
  rw [step_coeff_cases G hE]
  split_ifs
  · choose q hq using hG
    choose p hp using hP
    refine ⟨-∑ k ∈ G.support, q k * p k, ?_⟩
    simp [z, hq, hp]
  · obtain ⟨a, ha⟩ := hG (i - E); obtain ⟨b, hb⟩ := hP (i - E)
    exact ⟨a * b, by rw [ha, hb]; push_cast; ring⟩
  · exact ⟨0, by simp⟩

theorem step_good (G : ℝ[X]) {m : ℕ} (hG : Good m G) {E : ℕ} (hE : 1 ≤ E) :
    Good (m + 1) (step G E) where
  ne := step_ne G hG.ne hE
  mult := by rw [step_mult G hG.ne hE, hG.mult]
  card := by
    rw [step_support G hG hE, Finset.card_insert_of_notMem, Finset.card_map, hG.card]
    simp; omega
  int := step_int G hG.int hE

lemma step_natDegree (G : ℝ[X]) (hG : G ≠ 0) {E : ℕ} (hE : 1 ≤ E) :
    (step G E).natDegree = E + G.natDegree := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [step_coeff_cases G hE]
    simp only [show ¬N = 0 by omega, show E ≤ N by omega, ↓reduceIte]
    rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  · rw [step_coeff_add G hE]
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr hG) (P_pos G hE _).ne'

lemma step_leadingCoeff (G : ℝ[X]) (hG : G ≠ 0) {E : ℕ} (hE : 1 ≤ E) :
    (step G E).leadingCoeff = G.leadingCoeff * P G E G.natDegree := by
  rw [leadingCoeff, step_natDegree G hG hE, step_coeff_add G hE]; rfl


/-- `ℓ¹` norm of the coefficients. -/
noncomputable def S (G : ℝ[X]) : ℝ := ∑ k ∈ G.support, |G.coeff k|

lemma S_nonneg (G : ℝ[X]) : 0 ≤ S G := Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma P_le (G : ℝ[X]) {E k : ℕ} (hE : 1 ≤ E) (hk : k ∈ G.support) :
    (E : ℝ) * P G E k ≤ L G E := by
  rw [← mul_P hk]
  have := P_pos G hE k
  have : (0:ℝ) ≤ k := k.cast_nonneg
  nlinarith

lemma sum_coeff_eq_eval_one (G : ℝ[X]) : ∑ k ∈ G.support, G.coeff k = G.eval 1 := by
  rw [eval_eq_sum, sum_def]; simp

lemma step_S (G : ℝ[X]) {m : ℕ} (hG : Good m G) {E : ℕ} (hE : 1 ≤ E) :
    S (step G E) = |z G E| + ∑ k ∈ G.support, |G.coeff k| * P G E k := by
  rw [S, step_support G hG hE, Finset.sum_insert, Finset.sum_map, step_coeff_zero G hE]
  · congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [addLeftEmbedding_apply]
    rw [step_coeff_add G hE, abs_mul, abs_of_pos (P_pos G hE k)]
  · simp; omega

lemma upper_part_le (G : ℝ[X]) {E : ℕ} (hE : 1 ≤ E) :
    (E : ℝ) * ∑ k ∈ G.support, |G.coeff k| * P G E k ≤ S G * L G E := by
  rw [Finset.mul_sum, S, Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk => ?_
  have := P_le G hE hk
  have := abs_nonneg (G.coeff k)
  nlinarith

lemma z_le (G : ℝ[X]) (h1 : G.eval 1 = 0) {E : ℕ} (hE : 1 ≤ E) :
    (E : ℝ) ^ 2 * |z G E| ≤ S G * L G E * G.natDegree := by
  have hE' : (0:ℝ) < E := by exact_mod_cast hE
  have hz : (E : ℝ) * z G E = ∑ k ∈ G.support, G.coeff k * (L G E - E * P G E k) := by
    have : ∑ k ∈ G.support, G.coeff k * L G E = 0 := by
      rw [← Finset.sum_mul, sum_coeff_eq_eval_one, h1, zero_mul]
    simp only [z, mul_sub, Finset.sum_sub_distrib, this]
    rw [zero_sub, mul_neg, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun k _ => by ring
  have key : ∀ k ∈ G.support, (E : ℝ) * |L G E - E * P G E k| ≤ L G E * G.natDegree := by
    intro k hk
    have hle := P_le G hE hk
    have hmul := mul_P (E := E) hk
    have hkD : (k : ℝ) ≤ G.natDegree := by exact_mod_cast le_natDegree_of_mem_supp k hk
    rw [abs_of_nonneg (by linarith)]
    have hPp := P_pos G hE k
    -- E * (L - E P) = E * k * P ≤ k * L ≤ D L
    have : (E : ℝ) * (L G E - E * P G E k) = k * (E * P G E k) := by rw [← hmul]; ring
    rw [this]
    have hL := (L_pos G hE).le
    have : (0:ℝ) ≤ k := k.cast_nonneg
    calc (k : ℝ) * (E * P G E k) ≤ k * L G E := mul_le_mul_of_nonneg_left hle this
      _ ≤ G.natDegree * L G E := mul_le_mul_of_nonneg_right hkD hL
      _ = _ := by ring
  calc (E : ℝ) ^ 2 * |z G E| = E * |E * z G E| := by
        rw [abs_mul, abs_of_pos hE']; ring
    _ ≤ E * ∑ k ∈ G.support, |G.coeff k| * |L G E - E * P G E k| := by
        rw [hz]; gcongr; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        simp [abs_mul]
    _ = ∑ k ∈ G.support, |G.coeff k| * (E * |L G E - E * P G E k|) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    _ ≤ ∑ k ∈ G.support, |G.coeff k| * (L G E * G.natDegree) :=
        Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (key k hk) (abs_nonneg _)
    _ = _ := by rw [← Finset.sum_mul, ← S]; ring

lemma top_eq (G : ℝ[X]) (hG : G ≠ 0) {E : ℕ} :
    ((E : ℝ) + G.natDegree) * P G E G.natDegree = L G E :=
  mul_P (natDegree_mem_support_of_nonzero hG)


lemma step_S_bound (G : ℝ[X]) {m : ℕ} (hG : Good m G) (h1 : G.eval 1 = 0) {E : ℕ} (hE : 1 ≤ E) :
    S (step G E) * (E : ℝ) ^ 2 ≤ S G * L G E * (E + G.natDegree) := by
  rw [step_S G hG hE]
  have h2 := z_le G h1 hE
  have h3 := upper_part_le G hE
  have hE' : (0:ℝ) ≤ E := by positivity
  nlinarith

lemma step_top (G : ℝ[X]) (hG : G ≠ 0) {E : ℕ} (hE : 1 ≤ E) :
    |(step G E).leadingCoeff| * ((E : ℝ) + G.natDegree) = |G.leadingCoeff| * L G E := by
  rw [step_leadingCoeff G hG hE, abs_mul, abs_of_pos (P_pos G hE _), mul_assoc, mul_comm (P G E _), top_eq G hG]

lemma tendsto_ratio (D : ℕ) :
    Filter.Tendsto (fun E : ℕ => (((E : ℝ) + D) / E) ^ 2) Filter.atTop (nhds 1) := by
  have h : Filter.Tendsto (fun E : ℕ => (1 : ℝ) + D / E) Filter.atTop (nhds (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (D : ℝ))
  rw [add_zero] at h
  have h2 := h.pow 2
  rw [one_pow] at h2
  refine h2.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with E hE
  have : (E : ℝ) ≠ 0 := by positivity
  field_simp

theorem exists_good (m : ℕ) (hm : 1 ≤ m) :
    ∀ ε : ℝ, 0 < ε → ∃ G : ℝ[X], Good m G ∧ S G ≤ (2 + ε) * |G.leadingCoeff| := by
  induction m, hm using Nat.le_induction with
  | base =>
    intro ε hε
    refine ⟨X - C 1, ⟨X_sub_C_ne_zero 1, rootMultiplicity_X_sub_C_self, ?_, ?_⟩, ?_⟩
    · rw [show (X - C 1 : ℝ[X]).support = {0, 1} by ext i; rcases i with _ | _ | i <;> simp [coeff_X, coeff_one]]
      simp
    · intro k; rcases k with _ | _ | k
      · exact ⟨-1, by simp⟩
      · exact ⟨1, by simp [coeff_X, coeff_one]⟩
      · exact ⟨0, by simp [coeff_X, coeff_one]⟩
    · rw [leadingCoeff_X_sub_C, S, show (X - C 1 : ℝ[X]).support = {0, 1} by
        ext i; rcases i with _ | _ | i <;> simp [coeff_X, coeff_one]]
      simp [coeff_X, coeff_one]; linarith
  | succ m hm ih =>
    intro ε hε
    obtain ⟨G, hG, hS⟩ := ih (ε / 2) (by positivity)
    have h1 : G.eval 1 = 0 := by
      have := (rootMultiplicity_pos hG.ne).mp (by rw [hG.mult]; omega)
      exact this
    set D := G.natDegree
    have hev : ∀ᶠ E : ℕ in Filter.atTop, (2 + ε / 2) * (((E : ℝ) + D) / E) ^ 2 < 2 + ε := by
      have := (tendsto_ratio D).const_mul (2 + ε / 2)
      rw [mul_one] at this
      exact this.eventually (gt_mem_nhds (by linarith))
    obtain ⟨E, hE, hE1⟩ := (hev.and (Filter.eventually_ge_atTop 1)).exists
    refine ⟨step G E, step_good G hG hE1, ?_⟩
    have hb := step_S_bound G hG h1 hE1
    have ht := step_top G hG.ne hE1
    have hEp : (0 : ℝ) < E := by exact_mod_cast hE1
    have hL := L_pos G hE1
    have hED : (0 : ℝ) < E + D := by positivity
    have ht0 : 0 ≤ |G.leadingCoeff| := abs_nonneg _
    rw [div_pow, mul_div_assoc'] at hE
    rw [div_lt_iff₀ (by positivity)] at hE
    -- S F * E^2 ≤ S G * L * (E + D) ≤ (2+ε/2) t L (E+D) ; |lc F| (E+D) = t L
    have hF : S (step G E) * (E : ℝ) ^ 2 * (E + D) ≤
        (2 + ε / 2) * |G.leadingCoeff| * L G E * (E + D) ^ 2 / (E + D) * (E + D) := by
      rw [div_mul_cancel₀ _ hED.ne']
      have := mul_le_mul_of_nonneg_right hb hED.le
      refine this.trans ?_
      have : S G * L G E * (E + D) * (E + D) ≤ (2 + ε / 2) * |G.leadingCoeff| * L G E * (E + D) ^ 2 := by
        have := mul_le_mul_of_nonneg_right hS (mul_nonneg hL.le (sq_nonneg ((E:ℝ) + D)))
        nlinarith
      exact this
    rw [div_mul_cancel₀ _ hED.ne'] at hF
    -- conclude
    have key : S (step G E) * (E : ℝ) ^ 2 * (E + D) ≤ (2 + ε) * |(step G E).leadingCoeff| * (E : ℝ) ^ 2 * (E + D) := by
      calc S (step G E) * (E : ℝ) ^ 2 * (E + D) ≤ (2 + ε / 2) * |G.leadingCoeff| * L G E * (E + D) ^ 2 := hF
        _ = |G.leadingCoeff| * L G E * ((2 + ε / 2) * (E + D) ^ 2) := by ring
        _ ≤ |G.leadingCoeff| * L G E * ((2 + ε) * E ^ 2) := by
            gcongr
        _ = (2 + ε) * (|(step G E).leadingCoeff| * (E + D)) * (E : ℝ) ^ 2 := by rw [ht]; ring
        _ = _ := by ring
    have hpos : (0:ℝ) < (E : ℝ) ^ 2 * (E + D) := by positivity
    nlinarith

noncomputable def resc (F : ℝ[X]) (u : ℝ) : ℂ[X] := (F.map Complex.ofRealHom).comp (C (u : ℂ) * X)

lemma resc_coeff (F : ℝ[X]) (u : ℝ) (i : ℕ) : (resc F u).coeff i = ((F.coeff i * u ^ i : ℝ) : ℂ) := by
  simp [resc, comp_C_mul_X_coeff, coeff_map]

lemma resc_natDegree (F : ℝ[X]) {u : ℝ} (hu : u ≠ 0) : (resc F u).natDegree = F.natDegree := by
  rw [resc, natDegree_comp, natDegree_C_mul_X _ (by exact_mod_cast hu), mul_one,
    natDegree_map]

lemma resc_support (F : ℝ[X]) {u : ℝ} (hu : u ≠ 0) : (resc F u).support = F.support := by
  ext i; simp only [mem_support_iff, resc_coeff, ne_eq, Complex.ofReal_eq_zero, mul_eq_zero,
    pow_eq_zero_iff', hu, false_and, or_false]

lemma resc_rootMultiplicity (F : ℝ[X]) {u : ℝ} (hu : u ≠ 0) :
    (resc F u).rootMultiplicity ((u⁻¹ : ℝ) : ℂ) = F.rootMultiplicity 1 := by
  have hu' : IsUnit (u : ℂ) := (Complex.ofReal_ne_zero.mpr hu).isUnit
  have := rootMultiplicity_comp_C_mul_X_add_C (F.map Complex.ofRealHom) (u : ℂ) 0
    ((u⁻¹ : ℝ) : ℂ) hu'
  rw [C_0, add_zero] at this
  rw [resc, this, eq_rootMultiplicity_map (f := Complex.ofRealHom) Complex.ofReal_injective (1 : ℝ) (p := F)]
  congr 1
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hu]
  simp

/-- The final estimate. -/
theorem M_resc_lt (F : ℝ[X]) (E D' : ℕ) (hE : 1 ≤ E) (hnat : F.natDegree = E + D')
    (hz1 : 1 ≤ |F.coeff 0|) (hsupp : ∀ i ∈ F.support, i ≠ 0 → E ≤ i)
    (hS : ∑ i ∈ F.support.erase 0, |F.coeff i| ≤ 41 / 20 * |F.leadingCoeff|)
    (hz2 : |F.coeff 0| ≤ 2 * |F.leadingCoeff|)
    (hexp : (2 * |F.leadingCoeff|) ^ D' ≤ (20 / 19 : ℝ) ^ E) :
    ∃ u : ℝ, 0 < u ∧ M (resc F u) < 3 := by
  set a := |F.coeff 0| with ha
  set w := |F.leadingCoeff| with hw
  set D := F.natDegree with hD
  have ha0 : 0 < a := by linarith
  have hw0 : 0 < w := by linarith
  have hD0 : D ≠ 0 := by omega
  set q := a / (2 * w) with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q ≤ 1 := by rw [hq, div_le_one (by positivity)]; exact hz2
  set u := q ^ ((D : ℝ)⁻¹) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos hq0 _
  have hu1 : u ≤ 1 := Real.rpow_le_one hq0.le hq1 (by positivity)
  have huD : u ^ D = q := Real.rpow_inv_natCast_pow hq0.le hD0
  -- v = u ^ D' ≥ 19/20
  have hv : (19 / 20 : ℝ) ≤ u ^ D' := by
    have h1 : ((19 / 20 : ℝ)) ^ D ≤ (u ^ D') ^ D := by
      rw [← pow_mul, mul_comm, pow_mul, huD]
      have hqD : (1 / (2 * w)) ^ D' ≤ q ^ D' := by
        apply pow_le_pow_left₀ (by positivity)
        rw [hq]; gcongr
      refine le_trans ?_ hqD
      rw [show (1 / (2 * w)) ^ D' = 1 / (2 * w) ^ D' by rw [div_pow, one_pow],
        le_div_iff₀ (by positivity)]
      calc (19 / 20 : ℝ) ^ D * (2 * w) ^ D' ≤ (19 / 20) ^ D * (20 / 19) ^ E := by gcongr
        _ ≤ (19 / 20) ^ E * (20 / 19) ^ E := by
          gcongr ?_ * _
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
            ((Nat.le_add_right E D').trans_eq hnat.symm)
        _ = 1 := by rw [← mul_pow]; norm_num
    exact (pow_le_pow_iff_left₀ (by norm_num) (by positivity) hD0).mp h1
  have huE : u ^ E * u ^ D' = q := by rw [← pow_add, ← hnat, huD]
  refine ⟨u, hu0, ?_⟩
  -- numerator
  have hnum : ∑ i ∈ Finset.range ((resc F u).natDegree + 1), ‖(resc F u).coeff i‖ ≤
      a + 41 / 20 * w * u ^ E := by
    rw [resc_natDegree F hu0.ne']
    have h0mem : 0 ∈ F.support := mem_support_iff.mpr (by
      intro h; rw [ha, h, abs_zero] at hz1; norm_num at hz1)
    rw [← Finset.sum_subset (s₁ := F.support)]
    · rw [← Finset.add_sum_erase _ _ h0mem]
      simp only [resc_coeff, Complex.norm_real, Real.norm_eq_abs, pow_zero, mul_one]
      gcongr
      calc ∑ i ∈ F.support.erase 0, |F.coeff i * u ^ i| ≤ ∑ i ∈ F.support.erase 0, |F.coeff i| * u ^ E := by
            refine Finset.sum_le_sum fun i hi => ?_
            rw [abs_mul, abs_of_pos (pow_pos hu0 _)]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hu0.le hu1
              (hsupp i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi))) (abs_nonneg _)
        _ = (∑ i ∈ F.support.erase 0, |F.coeff i|) * u ^ E := by rw [Finset.sum_mul]
        _ ≤ _ := by gcongr
    · intro i hi; rw [Finset.mem_range]; have := le_natDegree_of_mem_supp i hi; omega
    · intro i _ hi; rw [resc_coeff, notMem_support_iff.mp hi]; simp
  have hden : Real.sqrt (‖(resc F u).coeff 0‖ * ‖(resc F u).leadingCoeff‖) = a / Real.sqrt 2 := by
    rw [leadingCoeff, resc_natDegree F hu0.ne', resc_coeff, resc_coeff]
    simp only [Complex.norm_real, Real.norm_eq_abs, pow_zero, mul_one, abs_mul,
      abs_of_pos (pow_pos hu0 _)]
    rw [show |F.coeff D| = w from rfl, show |F.coeff 0| = a from rfl, huD, hq]
    rw [show a * (w * (a / (2 * w))) = (a / Real.sqrt 2) ^ 2 by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; field_simp]
    exact Real.sqrt_sq (by positivity)
  rw [M, hden, div_lt_iff₀ (by positivity)]
  refine lt_of_le_of_lt hnum ?_
  -- a + 41/20 w u^E < 3 a / √2
  have hs2 : Real.sqrt 2 < 114 / 79 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs0 : 0 < Real.sqrt 2 := by positivity
  have hkey : 41 / 20 * w * u ^ E ≤ 41 / 38 * a := by
    have : u ^ E * (19 / 20) ≤ q := by rw [← huE]; gcongr
    rw [hq] at this
    have h2 : u ^ E * (19 / 20) * (2 * w) ≤ a := by rwa [le_div_iff₀ (by positivity)] at this
    nlinarith
  rw [mul_div_assoc', lt_div_iff₀ hs0]
  nlinarith


lemma P_le_pow (G : ℝ[X]) {m : ℕ} (hG : Good m G) {E : ℕ} (hE : 1 ≤ E) :
    P G E G.natDegree ≤ ((E : ℝ) + G.natDegree) ^ m := by
  have hc : (G.support.erase G.natDegree).card = m := by
    rw [Finset.card_erase_of_mem (natDegree_mem_support_of_nonzero hG.ne), hG.card]; rfl
  rw [P, ← hc, ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun j _ => by positivity) fun j hj => ?_
  have := le_natDegree_of_mem_supp j (Finset.mem_of_mem_erase hj)
  have : (j : ℝ) ≤ G.natDegree := by exact_mod_cast this
  linarith

theorem exists_real (n : ℕ) (hn : 3 ≤ n) :
    ∃ F : ℝ[X], F.coeff 0 ≠ 0 ∧ F.support.card = n ∧ F.rootMultiplicity 1 = n - 1 ∧
      ∃ u : ℝ, 0 < u ∧ M (resc F u) < 3 := by
  obtain ⟨G, hG, hS⟩ := exists_good (n - 2) (by omega) (1 / 100) (by norm_num)
  have h1 : G.eval 1 = 0 := (rootMultiplicity_pos hG.ne).mp (by rw [hG.mult]; omega)
  set D := G.natDegree with hD
  set t := |G.leadingCoeff| with ht
  set m := n - 2 with hm
  set K : ℝ := (2 * t * 2 ^ m) ^ D with hK
  have hK0 : 0 ≤ K := by positivity
  have hev : ∀ᶠ E : ℕ in Filter.atTop, (E : ℝ) ^ (m * D) / (20 / 19 : ℝ) ^ E < 1 / (K + 1) :=
    (tendsto_pow_const_div_const_pow_of_one_lt (m * D) (by norm_num)).eventually
      (gt_mem_nhds (by positivity))
  obtain ⟨E, hE5, hE1⟩ := (hev.and (Filter.eventually_ge_atTop (51 * D + 1))).exists
  have hE : 1 ≤ E := by omega
  have hEp : (0 : ℝ) < E := by exact_mod_cast hE
  have hED : (51 : ℝ) * D + 1 ≤ E := by exact_mod_cast hE1
  have hD0 : (0 : ℝ) ≤ D := D.cast_nonneg
  set F := step G E with hF
  have hgood := step_good G hG hE
  have hL := L_pos G hE
  have hzint := step_int G hG.int hE 0
  rw [step_coeff_zero G hE] at hzint
  have hz0 := step_z_ne G hG hE
  have hz1 : 1 ≤ |F.coeff 0| := by
    rw [hF, step_coeff_zero G hE]
    obtain ⟨q, hq⟩ := hzint
    rw [hq] at hz0 ⊢
    have : q ≠ 0 := by exact_mod_cast hz0
    exact_mod_cast Int.one_le_abs this
  have hnat := step_natDegree G hG.ne hE
  have htop := step_top G hG.ne hE
  have hzb := z_le G h1 hE
  have hub := upper_part_le G hE
  rw [← hD] at hzb htop hnat
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · intro h; rw [h, abs_zero] at hz1; norm_num at hz1
  · rw [hgood.card]; omega
  · rw [hgood.mult]; omega
  apply M_resc_lt F E D hE hnat hz1
  · intro i hi h0
    have := step_support_subset G hE hi
    rw [Finset.mem_insert, Finset.mem_map] at this
    rcases this with h | ⟨k, _, rfl⟩
    · exact absurd h h0
    · simp
  · -- S' ≤ 41/20 w
    have hsplit := step_S G hG hE
    rw [S, ← Finset.add_sum_erase _ _ (mem_support_iff.mpr (by
      rw [step_coeff_zero G hE]; exact hz0)), step_coeff_zero G hE] at hsplit
    have hU : ∑ i ∈ F.support.erase 0, |F.coeff i| = ∑ k ∈ G.support, |G.coeff k| * P G E k := by
      linarith
    rw [hU]
    -- E * U ≤ S G * L ≤ 2.01 t L ; w (E + D) = t L
    have hw : |F.leadingCoeff| * (E + D) = t * L G E := htop
    have hEDp : (0:ℝ) < E + D := by positivity
    have ht0 : 0 ≤ t := abs_nonneg _
    have h2 : (E : ℝ) * ∑ k ∈ G.support, |G.coeff k| * P G E k ≤ (2 + 1 / 100) * t * L G E :=
      hub.trans (mul_le_mul_of_nonneg_right hS hL.le)
    have h3 : (2 + 1 / 100) * t * L G E * (E + D) ≤ 41 / 20 * (t * L G E) * E := by
      have : (2 + 1 / 100) * ((E : ℝ) + D) ≤ 41 / 20 * E := by linarith
      have := mul_le_mul_of_nonneg_left this (mul_nonneg ht0 hL.le)
      nlinarith
    rw [← hw] at h3
    have hU0 : 0 ≤ ∑ k ∈ G.support, |G.coeff k| * P G E k :=
      Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (P_pos G hE k).le
    nlinarith
  · -- |z| ≤ 2 w
    rw [hF, step_coeff_zero G hE]
    have hw : |F.leadingCoeff| * (E + D) = t * L G E := htop
    have hEDp : (0:ℝ) < E + D := by positivity
    have ht0 : 0 ≤ t := abs_nonneg _
    have h2 : (E : ℝ) ^ 2 * |z G E| ≤ (2 + 1 / 100) * t * L G E * D :=
      hzb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hS hL.le) hD0)
    have h3 : (2 + 1 / 100) * (D : ℝ) * (E + D) ≤ 2 * E ^ 2 := by nlinarith
    have : (E : ℝ) ^ 2 * |z G E| * (E + D) ≤ 2 * |F.leadingCoeff| * (E + D) * E ^ 2 := by
      calc (E : ℝ) ^ 2 * |z G E| * (E + D) ≤ (2 + 1 / 100) * t * L G E * D * (E + D) := by
            gcongr
        _ = t * L G E * ((2 + 1 / 100) * D * (E + D)) := by ring
        _ ≤ t * L G E * (2 * E ^ 2) := by gcongr
        _ = _ := by rw [← hw]; ring
    have hpos : (0:ℝ) < E ^ 2 * (E + D) := by positivity
    nlinarith
  · -- (2 w)^D ≤ (20/19)^E
    have hP := P_le_pow G hG hE
    have hw : |F.leadingCoeff| = t * P G E D := by
      rw [hF, step_leadingCoeff G hG.ne hE, abs_mul, abs_of_pos (P_pos G hE _)]
    have hED2 : (E : ℝ) + D ≤ 2 * E := by linarith
    have hb : 2 * |F.leadingCoeff| ≤ 2 * t * 2 ^ m * (E : ℝ) ^ m := by
      rw [hw]
      have : P G E D ≤ (2 * (E : ℝ)) ^ m := hP.trans (pow_le_pow_left₀ (by positivity) hED2 m)
      rw [mul_pow] at this
      have ht0 : 0 ≤ t := abs_nonneg _
      nlinarith
    calc (2 * |F.leadingCoeff|) ^ D ≤ (2 * t * 2 ^ m * (E : ℝ) ^ m) ^ D :=
          pow_le_pow_left₀ (by positivity) hb D
      _ = K * (E : ℝ) ^ (m * D) := by rw [hK, mul_pow, pow_mul]
      _ ≤ (K + 1) * (E : ℝ) ^ (m * D) := by gcongr; linarith
      _ ≤ (20 / 19 : ℝ) ^ E := by
          rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul] at hE5
          linarith

/-! ### Hayman's bound -/

section Hayman

open Complex Filter Topology

lemma continuousOn_msum {α : Type*} (s : Multiset α) (g : α → ℝ → ℝ) (K : Set ℝ)
    (h : ∀ a ∈ s, ContinuousOn (g a) K) :
    ContinuousOn (fun r => (s.map fun a => g a r).sum) K := by
  induction s using Multiset.induction_on with
  | empty => simpa using continuousOn_const
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact (h a (Multiset.mem_cons_self a s)).add (ih fun b hb => h b (Multiset.mem_cons_of_mem hb))

lemma tendsto_msum {α : Type*} (s : Multiset α) (g : α → ℝ → ℝ)
    (h : ∀ a ∈ s, Tendsto (g a) atTop (𝓝 0)) :
    Tendsto (fun r => (s.map fun a => g a r).sum) atTop (𝓝 0) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    simpa using (h a (Multiset.mem_cons_self a s)).add
      (ih fun b hb => h b (Multiset.mem_cons_of_mem hb))

/-- `r - w` stays in the slit plane for `r ≥ 0` when `w` is not in `[0, ∞)`. -/
lemma sub_mem_slitPlane {w : ℂ} (hw0 : w ≠ 0) (hw : ∀ r : ℝ, 0 < r → w ≠ r) {r : ℝ}
    (hr : 0 ≤ r) : (r : ℂ) - w ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_cases him : w.im = 0
  · left
    have hre : w.re ≤ 0 := by
      by_contra h; replace h := not_le.mp h
      exact hw w.re h (Complex.ext (by simp) (by simp [him]))
    have hre' : w.re ≠ 0 := by
      intro h; exact hw0 (Complex.ext (by simp [h]) (by simp [him]))
    simp only [sub_re, ofReal_re]
    have : w.re < 0 := lt_of_le_of_ne hre hre'
    linarith
  · right; simpa using him

lemma tendsto_arg_sub (w : ℂ) : Tendsto (fun r : ℝ => arg ((r : ℂ) - w)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun r : ℝ => (1 : ℂ) - w * ((r : ℂ))⁻¹) atTop (𝓝 (1 - w * 0)) := by
    refine tendsto_const_nhds.sub (tendsto_const_nhds.mul ?_)
    have := (tendsto_inv_atTop_zero (𝕜 := ℝ))
    have h2 := (Complex.continuous_ofReal.tendsto 0).comp this
    simpa [Function.comp_def] using h2
  rw [mul_zero, sub_zero] at h1
  have h3 := (continuousAt_arg (x := 1) (by simp [mem_slitPlane_iff])).tendsto.comp h1
  rw [arg_one] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  simp only [Function.comp_apply]
  rw [← arg_real_mul _ hr]
  congr 1
  have : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  field_simp


lemma eval_ray (f : ℂ[X]) (φ r : ℝ) :
    f.eval ((r : ℂ) * exp (φ * I)) = f.leadingCoeff * exp (φ * I) ^ f.natDegree *
      (((f.roots.map fun z => ‖(r : ℂ) - z * exp (-(φ * I))‖).prod : ℝ) : ℂ) *
      exp ((((f.roots.map fun z => arg ((r : ℂ) - z * exp (-(φ * I)))).sum : ℝ) : ℂ) * I) := by
  have hf := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := f) IsAlgClosed.card_roots_eq_natDegree
  conv_lhs => rw [← hf]
  rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map]
  have hz : ∀ z : ℂ, (Function.comp (eval ((r : ℂ) * exp (φ * I))) fun a => X - C a) z =
      exp (φ * I) * (((‖(r : ℂ) - z * exp (-(φ * I))‖ : ℝ) : ℂ) *
        exp ((arg ((r : ℂ) - z * exp (-(φ * I))) : ℂ) * I)) := by
    intro z
    rw [norm_mul_exp_arg_mul_I]
    simp only [Function.comp_apply, eval_sub, eval_X, eval_C]
    rw [mul_sub, ← mul_assoc, mul_comm (exp _) (r : ℂ), mul_assoc, mul_comm z,
      ← mul_assoc (exp (φ * I)), ← Complex.exp_add]
    simp
  rw [Multiset.map_congr rfl fun z _ => hz z, Multiset.prod_map_mul, Multiset.prod_map_mul,
    Multiset.map_const', Multiset.prod_replicate, IsAlgClosed.card_roots_eq_natDegree]
  have h1 : (((f.roots.map fun z => ‖(r : ℂ) - z * exp (-(φ * I))‖).prod : ℝ) : ℂ) =
      (f.roots.map fun z => ((‖(r : ℂ) - z * exp (-(φ * I))‖ : ℝ) : ℂ)).prod := by
    rw [show (fun z => ((‖(r : ℂ) - z * exp (-(φ * I))‖ : ℝ) : ℂ)) =
      Complex.ofRealHom ∘ fun z => ‖(r : ℂ) - z * exp (-(φ * I))‖ from rfl, ← Multiset.map_map,
      ← map_multiset_prod]; rfl
  have h2 : exp ((((f.roots.map fun z => arg ((r : ℂ) - z * exp (-(φ * I)))).sum : ℝ) : ℂ) * I) =
      (f.roots.map fun z => exp ((arg ((r : ℂ) - z * exp (-(φ * I))) : ℂ) * I)).prod := by
    rw [show (((f.roots.map fun z => arg ((r : ℂ) - z * exp (-(φ * I)))).sum : ℝ) : ℂ) =
        (f.roots.map fun z => ((arg ((r : ℂ) - z * exp (-(φ * I))) : ℝ) : ℂ)).sum by
      rw [show (fun z => ((arg ((r : ℂ) - z * exp (-(φ * I))) : ℝ) : ℂ)) =
        Complex.ofRealHom ∘ fun z => arg ((r : ℂ) - z * exp (-(φ * I))) from rfl,
        ← Multiset.map_map, ← map_multiset_sum]; rfl]
    rw [← Multiset.sum_map_mul_right, Complex.exp_multiset_sum, Multiset.map_map]; rfl
  rw [h1, h2]; ring


/-- The real polynomial `r ↦ Re (c f(r e^{iφ}))`. -/
noncomputable def rayPoly (f : ℂ[X]) (c : ℂ) (φ : ℝ) : ℝ[X] :=
  ∑ k ∈ f.support, C ((c * f.coeff k * exp (φ * I) ^ k).re) * X ^ k

lemma rayPoly_eval (f : ℂ[X]) (c : ℂ) (φ r : ℝ) :
    (rayPoly f c φ).eval r = (c * f.eval ((r : ℂ) * exp (φ * I))).re := by
  rw [rayPoly, eval_finsetSum, eval_eq_sum, sum_def, Finset.mul_sum, re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [eval_mul, eval_C, eval_pow, eval_X]
  rw [mul_pow, show c * (f.coeff k * ((r : ℂ) ^ k * exp (φ * I) ^ k)) =
    ((r ^ k : ℝ) : ℂ) * (c * f.coeff k * exp (φ * I) ^ k) by push_cast; ring, re_ofReal_mul]
  ring

lemma rayPoly_support (f : ℂ[X]) (c : ℂ) (φ : ℝ) : (rayPoly f c φ).support ⊆ f.support := by
  intro i hi
  by_contra h
  apply mem_support_iff.mp hi
  rw [rayPoly, finsetSum_coeff]
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [coeff_C_mul_X_pow, ite_eq_right_iff]
  rintro rfl; exact (h hk).elim

/-- A nonzero real polynomial with `n` terms has at most `n - 1` distinct positive roots. -/
lemma card_pos_roots_le (Q : ℝ[X]) (hQ : Q ≠ 0) (T : Finset ℝ) (hT : ∀ x ∈ T, 0 < x ∧ Q.eval x = 0) :
    T.card ≤ Q.support.card - 1 := by
  classical
  have hsub : T ⊆ (Q.roots.filter (0 < ·)).toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, Multiset.mem_filter, mem_roots hQ]
    exact ⟨(hT x hx).2, (hT x hx).1⟩
  calc T.card ≤ (Q.roots.filter (0 < ·)).toFinset.card := Finset.card_le_card hsub
    _ ≤ Multiset.card (Q.roots.filter (0 < ·)) := Multiset.toFinset_card_le _
    _ = Q.roots.countP (0 < ·) := (Multiset.countP_eq_card_filter _ _).symm
    _ ≤ Q.signVariations := roots_countP_pos_le_signVariations Q
    _ ≤ _ := signVariations_le_card Q


lemma re_c_eval (f : ℂ[X]) (hf : f ≠ 0) (φ v r : ℝ) :
    ((f.leadingCoeff * exp (φ * I) ^ f.natDegree)⁻¹ * exp (-(v * I)) * (-I) *
      f.eval ((r : ℂ) * exp (φ * I))).re =
    (f.roots.map fun z => ‖(r : ℂ) - z * exp (-(φ * I))‖).prod *
      Real.sin ((f.roots.map fun z => arg ((r : ℂ) - z * exp (-(φ * I)))).sum - v) := by
  set ρ := (f.roots.map fun z => ‖(r : ℂ) - z * exp (-(φ * I))‖).prod
  set A := (f.roots.map fun z => arg ((r : ℂ) - z * exp (-(φ * I)))).sum
  have hl : f.leadingCoeff * exp (φ * I) ^ f.natDegree ≠ 0 :=
    mul_ne_zero (leadingCoeff_ne_zero.mpr hf) (pow_ne_zero _ (Complex.exp_ne_zero _))
  rw [eval_ray]
  have : (f.leadingCoeff * exp (φ * I) ^ f.natDegree)⁻¹ * exp (-(v * I)) * (-I) *
      (f.leadingCoeff * exp (φ * I) ^ f.natDegree * (ρ : ℂ) * exp ((A : ℂ) * I)) =
      (ρ : ℂ) * ((-I) * exp (((A - v : ℝ) : ℂ) * I)) := by
    rw [show (((A - v : ℝ)) : ℂ) * I = (A : ℂ) * I + -((v : ℂ) * I) by push_cast; ring,
      Complex.exp_add]
    calc _ = ((f.leadingCoeff * exp (φ * I) ^ f.natDegree)⁻¹ *
          (f.leadingCoeff * exp (φ * I) ^ f.natDegree)) *
          ((ρ : ℂ) * ((-I) * (exp ((A : ℂ) * I) * exp (-((v : ℂ) * I))))) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hl, one_mul]
  rw [this, re_ofReal_mul]
  congr 1
  rw [Complex.exp_mul_I]
  simp only [neg_mul, neg_re, mul_re, I_re, I_im, zero_mul, one_mul, zero_sub, add_re, add_im,
    mul_im, ← ofReal_cos, ← ofReal_sin, ofReal_re, ofReal_im, mul_zero, sub_zero, I_re]
  ring

/-- Hayman's ray estimate. -/
theorem ray_bound (f : ℂ[X]) (h0 : f.coeff 0 ≠ 0) (φ : ℝ)
    (hray : ∀ z ∈ f.roots, ∀ r : ℝ, 0 < r → z * exp (-(φ * I)) ≠ r) :
    |(f.roots.map fun z => arg (-(z * exp (-(φ * I))))).sum| ≤ ((f.support.card : ℝ) - 1) * π := by
  classical
  have hf : f ≠ 0 := fun h => h0 (by rw [h, coeff_zero])
  set n := f.support.card with hn
  have hn1 : 1 ≤ n := Finset.card_pos.mpr (support_nonempty.mpr hf)
  have hw0 : ∀ z ∈ f.roots, z * exp (-(φ * I)) ≠ 0 := by
    intro z hz h
    have hz0 : z = 0 := by simpa [Complex.exp_ne_zero] using h
    have := (mem_roots hf).mp hz
    rw [hz0, IsRoot, ← coeff_zero_eq_eval_zero] at this
    exact h0 this
  set A : ℝ → ℝ := fun r => (f.roots.map fun z => arg ((r : ℂ) - z * exp (-(φ * I)))).sum
    with hAdef
  set S := (f.roots.map fun z => arg (-(z * exp (-(φ * I))))).sum with hSdef
  have hA0 : A 0 = S := by simp [hAdef, hSdef]
  have hcont : ContinuousOn A (Set.Ici 0) := by
    refine continuousOn_msum _ _ _ fun z hz => ?_
    intro r hr
    refine ContinuousAt.continuousWithinAt ?_
    exact (continuousAt_arg (sub_mem_slitPlane (hw0 z hz) (hray z hz) hr)).comp
      (f := fun x : ℝ => (x : ℂ) - z * exp (-(φ * I))) (by fun_prop)
  have htend : Tendsto A atTop (𝓝 0) := tendsto_msum _ _ fun z _ => tendsto_arg_sub _
  by_contra hcon
  rw [not_le] at hcon
  -- sign and margin
  set σi : ℤ := if 0 ≤ S then 1 else -1 with hσi
  set σ : ℝ := (σi : ℝ) with hσ
  have hσS : σ * S = |S| := by
    rw [hσ, hσi]; split_ifs with h
    · simp [abs_of_nonneg h]
    · push_cast; rw [abs_of_neg (not_le.mp h)]; ring
  have hσ2 : σ * σ = 1 := by rw [hσ, hσi]; split_ifs <;> norm_num
  set δ := min ((|S| - ((n : ℝ) - 1) * π) / 2) (π / 2) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by linarith [Real.pi_pos])
  have hδ1 : δ ≤ (|S| - ((n : ℝ) - 1) * π) / 2 := min_le_left _ _
  have hδ2 : δ ≤ π / 2 := min_le_right _ _
  obtain ⟨R, hR0, hRlt, hRgt⟩ := ((eventually_gt_atTop 0).and
    ((htend.eventually (Iio_mem_nhds hδ0)).and
      (htend.eventually (Ioi_mem_nhds (neg_lt_zero.mpr hδ0))))).exists
  replace hRlt : A R < δ := hRlt
  replace hRgt : -δ < A R := hRgt
  set v : ℕ → ℝ := fun k => S - σ * (δ + k * π) with hv
  have hmem : ∀ k : Fin n, v k ∈ Set.uIcc (A 0) (A R) := by
    intro k
    have hk : (k : ℝ) ≤ n - 1 := by
      have := k.2; have : ((k : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast this
      linarith
    have hkπ : (k : ℝ) * π ≤ ((n : ℝ) - 1) * π := mul_le_mul_of_nonneg_right hk Real.pi_pos.le
    have hk0 : 0 ≤ (k : ℝ) * π := by positivity
    rw [hA0, Set.mem_uIcc]
    rw [hσ, hσi] at hσS
    simp only [hv, hσ, hσi]
    split_ifs at hσS ⊢ with h
    · right; push_cast at hσS ⊢; constructor <;> nlinarith
    · left; push_cast at hσS ⊢; constructor <;> nlinarith
  have hex : ∀ k : Fin n, ∃ r, 0 ≤ r ∧ A r = v k := by
    intro k
    have hsub : Set.uIcc 0 R ⊆ Set.Ici 0 := by
      intro x hx; rw [Set.uIcc_of_le hR0.le] at hx; exact hx.1
    obtain ⟨r, hr, hAr⟩ := intermediate_value_uIcc (hcont.mono hsub) (hmem k)
    exact ⟨r, hsub hr, hAr⟩
  choose r hr0 hAr using hex
  have hσne : σ ≠ 0 := by intro h; rw [h, zero_mul] at hσ2; norm_num at hσ2
  have hrpos : ∀ k, 0 < r k := by
    intro k
    refine lt_of_le_of_ne (hr0 k) fun h => ?_
    have := hAr k; rw [← h, hA0, hv] at this
    have : σ * (δ + k * π) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact hσne h
    · have : (0:ℝ) ≤ k * π := by positivity
      linarith
  have hrinj : Function.Injective r := by
    intro i j hij
    have := (hAr i).symm.trans ((congrArg A hij).trans (hAr j))
    simp only [hv] at this
    have : σ * (((i : ℕ) : ℝ) - (j : ℕ)) * π = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h hσne
      · exact Fin.ext (by exact_mod_cast sub_eq_zero.mp h)
    · exact absurd h Real.pi_ne_zero
  -- the real polynomial
  set c : ℂ := (f.leadingCoeff * exp (φ * I) ^ f.natDegree)⁻¹ * exp (-((v 0 : ℝ) * I)) * (-I)
  set Q := rayPoly f c φ with hQ
  have hQeval : ∀ x : ℝ, Q.eval x = (f.roots.map fun z => ‖(x : ℂ) - z * exp (-(φ * I))‖).prod *
      Real.sin (A x - v 0) := by
    intro x; rw [hQ, rayPoly_eval, re_c_eval f hf]
  have hρ0 : 0 < (f.roots.map fun z => ‖((0 : ℝ) : ℂ) - z * exp (-(φ * I))‖).prod := by
    apply Multiset.prod_pos
    intro a ha
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp ha
    simpa using hw0 z hz
  have hQ0 : Q.eval 0 ≠ 0 := by
    rw [hQeval, hA0]
    refine mul_ne_zero hρ0.ne' ?_
    have : S - v 0 = σ * δ := by simp [hv]
    rw [this]
    have hs : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith [Real.pi_pos])
    rw [hσ, hσi]; split_ifs <;> simp [hs.ne', Real.sin_neg]
  have hQne : Q ≠ 0 := fun h => hQ0 (by rw [h, eval_zero])
  have hroots : ∀ x ∈ Finset.univ.image r, 0 < x ∧ Q.eval x = 0 := by
    intro x hx
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
    refine ⟨hrpos k, ?_⟩
    rw [hQeval, hAr k]
    have : v k - v 0 = ((-σi * k : ℤ) : ℝ) * π := by simp [hv, hσ]; ring
    rw [this, Real.sin_int_mul_pi, mul_zero]
  have hcard := card_pos_roots_le Q hQne _ hroots
  rw [Finset.card_image_of_injective _ hrinj, Finset.card_univ, Fintype.card_fin] at hcard
  have hsupp := Finset.card_le_card (rayPoly_support f c φ)
  rw [← hQ] at hsupp
  omega


/-- The argument normalised to `[0, 2π)`, as in `rootArgCount`. -/
noncomputable def nArg (z : ℂ) : ℝ := if arg z < 0 then arg z + 2 * π else arg z

lemma nArg_mem (z : ℂ) : nArg z ∈ Set.Ico 0 (2 * π) := by
  have h1 := neg_pi_lt_arg z; have h2 := arg_le_pi z; have := Real.pi_pos
  unfold nArg; split_ifs with h <;> constructor <;> linarith

lemma nArg_sub_arg (z : ℂ) : ∃ k : ℤ, nArg z = arg z + k * (2 * π) := by
  unfold nArg; split_ifs
  · exact ⟨1, by ring⟩
  · exact ⟨0, by ring⟩

/-- Angle of `z` measured from the ray of direction `φ`, in `[0, 2π)`. -/
noncomputable def tAng (z : ℂ) (φ : ℝ) : ℝ := toIcoMod Real.two_pi_pos φ (nArg z) - φ

lemma tAng_mem (z : ℂ) (φ : ℝ) : tAng z φ ∈ Set.Ico 0 (2 * π) := by
  have := toIcoMod_mem_Ico Real.two_pi_pos φ (nArg z)
  unfold tAng; constructor <;> linarith [this.1, this.2]

lemma tAng_sub_arg (z : ℂ) (φ : ℝ) : ∃ k : ℤ, tAng z φ + φ - arg z = k * (2 * π) := by
  obtain ⟨k, hk⟩ := nArg_sub_arg z
  have h := self_sub_toIcoMod Real.two_pi_pos φ (nArg z)
  refine ⟨k - toIcoDiv Real.two_pi_pos φ (nArg z), ?_⟩
  unfold tAng; rw [zsmul_eq_mul] at h; push_cast; linarith

lemma arg_neg_rot {z : ℂ} (hz : z ≠ 0) (φ : ℝ) (ht : tAng z φ ≠ 0) :
    arg (-(z * exp (-(φ * I)))) = tAng z φ - π := by
  have hm := tAng_mem z φ
  have ht0 : 0 < tAng z φ := lt_of_le_of_ne hm.1 (Ne.symm ht)
  obtain ⟨k, hk⟩ := tAng_sub_arg z φ
  have hn : (0 : ℝ) < ‖z‖ := norm_pos_iff.mpr hz
  have heq : -(z * exp (-(φ * I))) = (‖z‖ : ℂ) * (cos ((tAng z φ - π : ℝ) : ℂ) +
      sin ((tAng z φ - π : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_mul_I]
    conv_lhs => rw [← norm_mul_exp_arg_mul_I z]
    have harg : (((tAng z φ - π : ℝ)) : ℂ) * I =
        (arg z : ℂ) * I + -((φ : ℂ) * I) + (k : ℂ) * (2 * π * I) + (π : ℂ) * I + -(2 * π * I) := by
      have : tAng z φ = arg z - φ + k * (2 * π) := by linarith
      rw [this]; push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_add, Complex.exp_add, Complex.exp_add,
      exp_int_mul_two_pi_mul_I, exp_pi_mul_I, Complex.exp_neg (2 * π * I), Complex.exp_two_pi_mul_I]
    ring
  rw [heq, arg_mul_cos_add_sin_mul_I hn]
  constructor <;> linarith [hm.2]

lemma tAng_ne_of_ray {z : ℂ} (hz : z ≠ 0) (φ : ℝ) (ht : tAng z φ ≠ 0) :
    ∀ r : ℝ, 0 < r → z * exp (-(φ * I)) ≠ r := by
  intro r hr h
  have := arg_neg_rot hz φ ht
  rw [h, ← ofReal_neg, arg_ofReal_of_neg (by linarith)] at this
  have := (tAng_mem z φ).2
  linarith

lemma tAng_add (z : ℂ) (φ L : ℝ) (hL0 : 0 < L) (hL : L < 2 * π) :
    tAng z (φ + L) = tAng z φ - L + if tAng z φ < L then 2 * π else 0 := by
  have hm := toIcoMod_mem_Ico Real.two_pi_pos φ (nArg z)
  have hs := self_sub_toIcoMod Real.two_pi_pos φ (nArg z)
  set T := toIcoMod Real.two_pi_pos φ (nArg z)
  set m := toIcoDiv Real.two_pi_pos φ (nArg z)
  unfold tAng
  split_ifs with h
  · have : toIcoMod Real.two_pi_pos (φ + L) (nArg z) = T + 2 * π := by
      rw [toIcoMod_eq_iff]
      refine ⟨⟨by linarith [hm.1], by linarith⟩, m - 1, ?_⟩
      rw [zsmul_eq_mul] at hs ⊢; push_cast; linarith
    rw [this]; ring
  · have : toIcoMod Real.two_pi_pos (φ + L) (nArg z) = T := by
      rw [toIcoMod_eq_iff]
      refine ⟨⟨by linarith, by linarith [hm.2]⟩, m, ?_⟩
      rw [zsmul_eq_mul] at hs ⊢; linarith
    rw [this]; ring

lemma msum_ite {α : Type*} (s : Multiset α) (p : α → Prop) [DecidablePred p] (c : ℝ) :
    (s.map fun a => if p a then c else 0).sum = (s.countP p : ℝ) * c := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.countP_cons, ih]
    split_ifs <;> push_cast <;> ring

/-- Root count in an arc between two root-free rays. -/
theorem arc_count (f : ℂ[X]) (h0 : f.coeff 0 ≠ 0) (φ L : ℝ) (hL0 : 0 < L) (hL : L < 2 * π)
    (h1 : ∀ z ∈ f.roots, tAng z φ ≠ 0) (h2 : ∀ z ∈ f.roots, tAng z (φ + L) ≠ 0) :
    |(f.roots.countP (fun z => tAng z φ < L) : ℝ) - L / (2 * π) * f.natDegree| ≤
      (f.support.card : ℝ) - 1 := by
  classical
  have hf : f ≠ 0 := fun h => h0 (by rw [h, coeff_zero])
  have hz0 : ∀ z ∈ f.roots, z ≠ 0 := by
    intro z hz h
    have := (mem_roots hf).mp hz
    rw [h, IsRoot, ← coeff_zero_eq_eval_zero] at this
    exact h0 this
  have hb1 := ray_bound f h0 φ fun z hz => tAng_ne_of_ray (hz0 z hz) φ (h1 z hz)
  have hb2 := ray_bound f h0 (φ + L) fun z hz => tAng_ne_of_ray (hz0 z hz) _ (h2 z hz)
  have e1 : (f.roots.map fun z => arg (-(z * exp (-(φ * I))))).sum =
      (f.roots.map fun z => tAng z φ).sum - f.natDegree * π := by
    rw [Multiset.map_congr rfl fun z hz => arg_neg_rot (hz0 z hz) φ (h1 z hz),
      Multiset.sum_map_sub, Multiset.map_const', Multiset.sum_replicate,
      IsAlgClosed.card_roots_eq_natDegree, nsmul_eq_mul]
  have e2 : (f.roots.map fun z => arg (-(z * exp (-(((φ + L : ℝ) : ℂ) * I))))).sum =
      (f.roots.map fun z => tAng z φ).sum - f.natDegree * L +
        (f.roots.countP fun z => tAng z φ < L) * (2 * π) - f.natDegree * π := by
    rw [Multiset.map_congr rfl fun z hz => arg_neg_rot (hz0 z hz) _ (h2 z hz),
      Multiset.map_congr rfl fun z _ => by rw [tAng_add z φ L hL0 hL],
      Multiset.sum_map_sub, Multiset.sum_map_add, Multiset.sum_map_sub, msum_ite,
      Multiset.map_const', Multiset.sum_replicate, Multiset.map_const', Multiset.sum_replicate,
      IsAlgClosed.card_roots_eq_natDegree, nsmul_eq_mul, nsmul_eq_mul]
  rw [e1] at hb1; rw [e2] at hb2
  have hpi := Real.pi_pos
  rw [abs_le] at hb1 hb2 ⊢
  set N := (f.roots.countP fun z => tAng z φ < L : ℝ)
  set d := (f.natDegree : ℝ)
  set T := (f.roots.map fun z => tAng z φ).sum
  have key : (N - L / (2 * π) * d) * (2 * π) = N * (2 * π) - d * L := by field_simp
  constructor
  · by_contra hc; rw [not_le] at hc
    have : (N - L / (2 * π) * d) * (2 * π) < (-((f.support.card : ℝ) - 1)) * (2 * π) :=
      mul_lt_mul_of_pos_right hc (by positivity)
    rw [key] at this; nlinarith
  · by_contra hc; rw [not_le] at hc
    have : ((f.support.card : ℝ) - 1) * (2 * π) < (N - L / (2 * π) * d) * (2 * π) :=
      mul_lt_mul_of_pos_right hc (by positivity)
    rw [key] at this; nlinarith


lemma tAng_eq_zero {z : ℂ} {φ : ℝ} (h : tAng z φ = 0) : ∃ k : ℤ, nArg z = φ + k * (2 * π) := by
  have hs := self_sub_toIcoMod Real.two_pi_pos φ (nArg z)
  unfold tAng at h
  refine ⟨toIcoDiv Real.two_pi_pos φ (nArg z), ?_⟩
  rw [zsmul_eq_mul] at hs; linarith

lemma int_eq_zero_of_abs {k : ℤ} {x : ℝ} (hx : x = k * (2 * π)) (h : |x| < 2 * π) : k = 0 := by
  have hpi := Real.pi_pos
  rw [hx, abs_lt] at h
  have h1 : (k : ℝ) < 1 := by nlinarith
  have h2 : (-1 : ℝ) < k := by nlinarith
  have : k < 1 := by exact_mod_cast h1
  have : -1 < k := by exact_mod_cast h2
  omega

lemma bad_subsingleton (z : ℂ) (c s η : ℝ) (hs : s = 1 ∨ s = -1) (hη : η ≤ π) :
    {ε ∈ Set.Ioo 0 η | tAng z (c + s * ε) = 0}.Subsingleton := by
  rintro ε₁ ⟨h₁, e₁⟩ ε₂ ⟨h₂, e₂⟩
  obtain ⟨k₁, hk₁⟩ := tAng_eq_zero e₁
  obtain ⟨k₂, hk₂⟩ := tAng_eq_zero e₂
  have hpi := Real.pi_pos
  have hd : s * (ε₁ - ε₂) = ((k₂ - k₁ : ℤ) : ℝ) * (2 * π) := by push_cast; linarith
  have habs : |s * (ε₁ - ε₂)| < 2 * π := by
    rcases hs with rfl | rfl <;> rw [abs_lt] <;> constructor <;>
      linarith [h₁.1, h₁.2, h₂.1, h₂.2]
  have := int_eq_zero_of_abs hd habs
  rw [this] at hd; simp at hd
  rcases hd with h | h
  · rcases hs with rfl | rfl <;> norm_num at h
  · linarith

lemma exists_free (f : ℂ[X]) (a b sa sb η : ℝ) (hsa : sa = 1 ∨ sa = -1) (hsb : sb = 1 ∨ sb = -1)
    (hη0 : 0 < η) (hη : η ≤ π) :
    ∃ ε ∈ Set.Ioo 0 η, ∀ z ∈ f.roots, tAng z (a + sa * ε) ≠ 0 ∧ tAng z (b + sb * ε) ≠ 0 := by
  classical
  set B : Set ℝ := ⋃ z ∈ f.roots.toFinset,
    ({ε ∈ Set.Ioo 0 η | tAng z (a + sa * ε) = 0} ∪ {ε ∈ Set.Ioo 0 η | tAng z (b + sb * ε) = 0})
  have hB : B.Finite := Set.Finite.biUnion (Finset.finite_toSet _) fun z _ =>
    ((bad_subsingleton z a sa η hsa hη).finite).union ((bad_subsingleton z b sb η hsb hη).finite)
  obtain ⟨ε, hε, hεB⟩ := ((Set.Ioo_infinite hη0).sdiff hB).nonempty
  refine ⟨ε, hε, fun z hz => ⟨fun h => hεB ?_, fun h => hεB ?_⟩⟩
  · exact Set.mem_biUnion (Multiset.mem_toFinset.mpr hz) (Or.inl ⟨hε, h⟩)
  · exact Set.mem_biUnion (Multiset.mem_toFinset.mpr hz) (Or.inr ⟨hε, h⟩)

lemma countP_le_of_imp {α : Type*} (s : Multiset α) (p q : α → Prop) [DecidablePred p]
    [DecidablePred q] (h : ∀ a ∈ s, p a → q a) : s.countP p ≤ s.countP q := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.countP_cons, Multiset.countP_cons]
    have := ih fun b hb => h b (Multiset.mem_cons_of_mem hb)
    have ha := h a (Multiset.mem_cons_self a s)
    split_ifs with h1 h2 <;> first | omega | exact absurd (ha h1) h2


lemma nArg_eq (z : ℂ) : (if Complex.arg z < 0 then Complex.arg z + 2 * π else Complex.arg z) = nArg z := rfl

/-- Upper inclusion: roots in `[α, β]` lie in the arc from `α - ε` of length `β - α + 2ε`. -/
lemma upper_incl (z : ℂ) {α β ε : ℝ} (hε : 0 < ε) (hL : β - α + 2 * ε < 2 * π)
    (h : nArg z ∈ Set.Icc α β) : tAng z (α - ε) < β - α + 2 * ε := by
  have : toIcoMod Real.two_pi_pos (α - ε) (nArg z) = nArg z := by
    rw [toIcoMod_eq_self]; constructor <;> linarith [h.1, h.2]
  unfold tAng; rw [this]; linarith [h.2]

lemma lower_incl (z : ℂ) {α β ε : ℝ} (hα : 0 ≤ α) (hβ : β ≤ 2 * π) (hε : 0 < ε)
    (h : tAng z (α + ε) < β - α - 2 * ε) : nArg z ∈ Set.Icc α β := by
  have hm := toIcoMod_mem_Ico Real.two_pi_pos (α + ε) (nArg z)
  have hs := self_sub_toIcoMod Real.two_pi_pos (α + ε) (nArg z)
  have hn := nArg_mem z
  set T := toIcoMod Real.two_pi_pos (α + ε) (nArg z)
  unfold tAng at h
  rw [zsmul_eq_mul] at hs
  have hpi := Real.pi_pos
  have hk := int_eq_zero_of_abs (x := nArg z - T) hs (by
    rw [abs_lt]; constructor <;> linarith [hm.1, hm.2, hn.1, hn.2])
  rw [hk] at hs; simp at hs
  constructor <;> linarith [hm.1]

end Hayman

end RootAnglesFC

open RootAnglesFC in
/--
Hayman [Ha72b] proved
$$
\left\lvert (\# \theta_i \in I) - \frac{\lvert I\rvert}{2\pi}d\right\rvert \leq n-1,
$$
and noted this is essentially sharp since $f(x)=(x^{p}-1)^{n-1}$ has $n$ non-zero coefficients and
has $1$ as a positive real zero of multiplicity $n-1$ (although for this $f$ the parameter $M$
becomes very large).
-/
theorem erdos_990.variants.hayman :
    ∀ f : ℂ[X], f.coeff 0 ≠ 0 → ∀ α β : ℝ, 0 ≤ α → α ≤ β → β ≤ 2 * π →
      |(rootArgCount f (Set.Icc α β) : ℝ) - (β - α) / (2 * π) * (f.natDegree : ℝ)| ≤
        (f.support.card : ℝ) - 1 := by
  classical
  intro f h0 α β hα hαβ hβ
  have hf : f ≠ 0 := fun h => h0 (by rw [h, coeff_zero])
  have hn1 : (1 : ℝ) ≤ f.support.card := by
    exact_mod_cast Finset.card_pos.mpr (support_nonempty.mpr hf)
  have hpi := Real.pi_pos
  set d : ℝ := (f.natDegree : ℝ) with hd
  have hd0 : 0 ≤ d := by positivity
  set N : ℝ := ((rootArgCount f (Set.Icc α β) : ℕ) : ℝ) with hN
  have hNn : N = (@Multiset.countP ℂ (fun z => nArg z ∈ Set.Icc α β)
      (fun _ => Classical.propDecidable _) f.roots : ℕ) := rfl
  rw [abs_le]
  constructor
  · -- lower bound: x - N ≤ n - 1
    rcases eq_or_lt_of_le hαβ with heq | hlt
    · subst heq; simp only [sub_self, zero_div, zero_mul, sub_zero]
      have : (0 : ℝ) ≤ N := by positivity
      linarith
    refine le_of_forall_pos_lt_add fun γ hγ => ?_
    -- want: -(n-1) ≤ N - x + γ ... reformulate
    set η := min (min π ((β - α) / 4)) (γ * π / (2 * (d + 1))) with hη
    have hη0 : 0 < η := lt_min (lt_min hpi (by linarith)) (by positivity)
    obtain ⟨ε, hε, hfree⟩ := exists_free f α β 1 (-1) η (Or.inl rfl) (Or.inr rfl) hη0
      ((min_le_left _ _).trans (min_le_left _ _))
    have hε1 : ε < (β - α) / 4 := hε.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hε2 : ε < γ * π / (2 * (d + 1)) := hε.2.trans_le (min_le_right _ _)
    have hc := arc_count f h0 (α + ε) (β - α - 2 * ε) (by linarith [hε.1]) (by linarith [hε.1])
      (fun z hz => by simpa using (hfree z hz).1)
      (fun z hz => by
        rw [show α + ε + (β - α - 2 * ε) = β + -1 * ε by ring]; exact (hfree z hz).2)
    rw [abs_le] at hc
    have hle : (f.roots.countP fun z => tAng z (α + ε) < β - α - 2 * ε : ℝ) ≤ N := by
      rw [hNn]; exact_mod_cast @countP_le_of_imp ℂ f.roots _ _ _ (fun _ => Classical.propDecidable _)
        fun z _ h => lower_incl z hα hβ hε.1 h
    have hdε : d * ε / π < γ := by
      rw [div_lt_iff₀ hpi]
      have : d * ε ≤ (d + 1) * ε := by nlinarith [hε.1]
      have : (d + 1) * ε < (d + 1) * (γ * π / (2 * (d + 1))) := by gcongr
      have : (d + 1) * (γ * π / (2 * (d + 1))) = γ * π / 2 := by field_simp
      nlinarith
    have : (β - α - 2 * ε) / (2 * π) * d = (β - α) / (2 * π) * d - d * ε / π := by
      field_simp
    rw [this] at hc
    linarith [hc.1]
  · -- upper bound
    rcases eq_or_lt_of_le (show β - α ≤ 2 * π by linarith) with heq | hlt
    · have hα0 : α = 0 := by linarith
      have hβ2 : β = 2 * π := by linarith
      have : N = d := by
        rw [hNn, hd, ← IsAlgClosed.card_roots_eq_natDegree,
          (@Multiset.countP_eq_card ℂ _ (fun _ => Classical.propDecidable _) f.roots).mpr]
        intro z _; have := nArg_mem z; rw [hα0, hβ2]; exact ⟨this.1, this.2.le⟩
      rw [this, heq, div_self (by positivity), one_mul]; linarith
    refine le_of_forall_pos_lt_add fun γ hγ => ?_
    set η := min (min π ((2 * π - (β - α)) / 4)) (γ * π / (2 * (d + 1))) with hη
    have hη0 : 0 < η := lt_min (lt_min hpi (by linarith)) (by positivity)
    obtain ⟨ε, hε, hfree⟩ := exists_free f α β (-1) 1 η (Or.inr rfl) (Or.inl rfl) hη0
      ((min_le_left _ _).trans (min_le_left _ _))
    have hε1 : ε < (2 * π - (β - α)) / 4 :=
      hε.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hε2 : ε < γ * π / (2 * (d + 1)) := hε.2.trans_le (min_le_right _ _)
    have hc := arc_count f h0 (α - ε) (β - α + 2 * ε) (by linarith [hε.1]) (by linarith)
      (fun z hz => by rw [sub_eq_add_neg, show -ε = -1 * ε by ring]; exact (hfree z hz).1)
      (fun z hz => by
        rw [show α - ε + (β - α + 2 * ε) = β + 1 * ε by ring]; exact (hfree z hz).2)
    rw [abs_le] at hc
    have hle : N ≤ (f.roots.countP fun z => tAng z (α - ε) < β - α + 2 * ε : ℝ) := by
      rw [hNn]; exact_mod_cast @countP_le_of_imp ℂ f.roots _ _ (fun _ => Classical.propDecidable _) _
        fun z _ h => upper_incl z hε.1 (by linarith) h
    have hdε : d * ε / π < γ := by
      rw [div_lt_iff₀ hpi]
      have : d * ε ≤ (d + 1) * ε := by nlinarith [hε.1]
      have : (d + 1) * ε < (d + 1) * (γ * π / (2 * (d + 1))) := by gcongr
      have : (d + 1) * (γ * π / (2 * (d + 1))) = γ * π / 2 := by field_simp
      nlinarith
    have : (β - α + 2 * ε) / (2 * π) * d = (β - α) / (2 * π) * d + d * ε / π := by
      field_simp
    rw [this] at hc
    linarith [hc.2]

open RootAnglesFC in
/--
An internal OpenAI model (see [APSSV26b]) has disproved the conjecture, constructing, for every
$n\geq 1$, a polynomial $f$ with $n$ non-zero coefficients such that $M<3$ and with a positive real
zero of multiplicity $n-1$.
-/
theorem erdos_990.variants.counterexample :
    ∀ n : ℕ, 1 ≤ n → ∃ f : ℂ[X], f.coeff 0 ≠ 0 ∧ f.support.card = n ∧ M f < 3 ∧
      ∃ x : ℝ, 0 < x ∧ f.rootMultiplicity (x : ℂ) = n - 1 := by
  intro n hn
  rcases (show n = 1 ∨ n = 2 ∨ 3 ≤ n by omega) with rfl | rfl | hn3
  · refine ⟨C 1, by simp, by rw [support_C one_ne_zero]; rfl, ?_, 1, one_pos, ?_⟩
    · simp [M]
    · rw [rootMultiplicity_eq_zero]; simp
  · have hs : (X - C 1 : ℂ[X]).support = {0, 1} := by
      ext i; rcases i with _ | _ | i <;> simp [coeff_X, coeff_one]
    refine ⟨X - C 1, by simp, by rw [hs]; simp, ?_, 1, one_pos, ?_⟩
    · rw [M, natDegree_X_sub_C, leadingCoeff_X_sub_C]
      simp [Finset.sum_range_succ, coeff_X, coeff_one]; norm_num
    · exact_mod_cast rootMultiplicity_X_sub_C_self (x := (1 : ℂ))
  · obtain ⟨F, hF0, hFc, hFm, u, hu, hM⟩ := exists_real n hn3
    refine ⟨resc F u, ?_, ?_, hM, u⁻¹, inv_pos.mpr hu, ?_⟩
    · rw [resc_coeff]; simpa using hF0
    · rw [resc_support F hu.ne', hFc]
    · rw [resc_rootMultiplicity F hu.ne', hFm]

end Erdos990
