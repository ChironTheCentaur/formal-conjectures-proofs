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

public import Mathlib

@[expose] public section

open Filter
open scoped Pointwise

namespace Set
variable {M : Type*} [CommMonoid M] {A : Set M} {m n : ℕ}

/-- A set `A : Set M` is an asymptotic multiplicative basis of order `n` if the elements that can
be expressed as a product of `n` elements lying in `A` is cofinite. -/
@[to_additive
/-- A set `A : Set M` is an asymptotic additive basis of order `n` if the elements that
can be expressed as a sum of `n` elements lying in `A` is cofinite. -/]
def IsAsymptoticMulBasisOfOrder (A : Set M) (n : ℕ) : Prop := ∀ᶠ a in cofinite, a ∈ A ^ n

end Set

namespace Erdos868

/-- The number of ways in which a natural `n` can be written as the sum of
`o` members of the set `A`. Representations are counted as nondecreasing tuples, so that
two representations differing only in the order of their summands are counted once. -/
noncomputable
def ncard_add_repr (A : Set ℕ) (o : ℕ) (n : ℕ) : ℕ :=
  { a : Fin o → ℕ | Monotone a ∧ Set.range a ⊆ A ∧ ∑ i, a i = n }.ncard

section Helpers

open scoped BigOperators
open Classical

/-- `n` is representable as a sum of two elements of a finite set `P`. -/
private def isRep (P : Finset ℕ) (n : ℕ) : Prop :=
  ∃ x ∈ P, ∃ y ∈ P, x + y = n

/-- Finite set of lower summands of ordered representations `x + (n - x) = n` in `A`. -/
private noncomputable def reprFinset (A : Set ℕ) (n : ℕ) : Finset ℕ :=
  (Finset.Icc 0 n).filter (fun x => x ∈ A ∧ n - x ∈ A ∧ x ≤ n - x)

private lemma ncard_add_repr_eq_card_reprFinset (A : Set ℕ) (n : ℕ) :
    ncard_add_repr A 2 n = (reprFinset A n).card := by
  unfold ncard_add_repr reprFinset
  rw [← Set.ncard_coe_finset]
  symm
  refine Set.ncard_congr (fun x _ => ![x, n - x]) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hx
    rcases hx with ⟨⟨_, hxn⟩, hxA, hnxA, hle⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    · rintro y ⟨i, rfl⟩
      fin_cases i <;> simp [hxA, hnxA]
    · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      omega
  · intro x y _ _ hxy
    have h0 := congr_fun hxy 0
    simpa using h0
  · intro a ha
    rcases ha with ⟨hmono, hrange, hsum⟩
    simp only [Fin.sum_univ_two] at hsum
    have hle : a 0 ≤ a 1 := hmono (by decide : (0 : Fin 2) ≤ 1)
    have h0A : a 0 ∈ A := hrange ⟨0, rfl⟩
    have h1A : a 1 ∈ A := hrange ⟨1, rfl⟩
    have h1eq : n - a 0 = a 1 := by omega
    refine ⟨a 0, ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨Nat.zero_le _, by omega⟩, h0A, by rw [h1eq]; exact h1A, by omega⟩
    · ext i
      fin_cases i
      · simp
      · simp [h1eq]

/-- Number of mixed representations of `n` using one element in `P` and one in `A ∩ [W, n]`. -/
private noncomputable def m1 (A : Set ℕ) (W : ℕ) (P : Finset ℕ) (n : ℕ) : ℕ :=
  ((Finset.Icc W n).filter (fun y => y ∈ A ∧ n - y ∈ P)).card

/-- Indicator (`0` or `1`) of a diagonal representation `n = 2x` with `x ∈ A ∩ [W, n]`. -/
private noncomputable def md (A : Set ℕ) (W : ℕ) (n : ℕ) : ℕ :=
  if 2 ∣ n ∧ W ≤ n / 2 ∧ n / 2 ∈ A then 1 else 0

/-- Number of pure-future off-diagonal representations `x + y = n` with `W ≤ x < y` in `A`. -/
private noncomputable def m2 (A : Set ℕ) (W : ℕ) (n : ℕ) : ℕ :=
  ((Finset.Icc W n).filter (fun x => x ∈ A ∧ n - x ∈ A ∧ x < n - x)).card

/-- Exact probability under independent fair coin flips on `A ∩ [W, ∞)` that `n ∉ (P ∪ X) + (P ∪ X)`. -/
private noncomputable def failProb (A : Set ℕ) (W : ℕ) (P : Finset ℕ) (n : ℕ) : ℝ :=
  if isRep P n then 0
  else (1 / 2 : ℝ) ^ (m1 A W P n + md A W n) * (3 / 4 : ℝ) ^ (m2 A W n)

private lemma failProb_nonneg (A : Set ℕ) (W : ℕ) (P : Finset ℕ) (n : ℕ) :
    0 ≤ failProb A W P n := by
  unfold failProb
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg (by norm_num) _)

private lemma failProb_of_lt {A : Set ℕ} {W : ℕ} {P : Finset ℕ} {n : ℕ} (hn : n < W) :
    failProb A W P n = if isRep P n then 0 else 1 := by
  unfold failProb
  split_ifs with h
  · rfl
  · have hIcc : Finset.Icc W n = ∅ := Finset.Icc_eq_empty (by omega)
    have hm1 : m1 A W P n = 0 := by simp [m1, hIcc]
    have hm2 : m2 A W n = 0 := by simp [m2, hIcc]
    have hmd : md A W n = 0 := by
      unfold md
      split_ifs with hc
      · exfalso; omega
      · rfl
    simp [hm1, hm2, hmd]

private lemma card_reprFinset_le_add_W (A : Set ℕ) (W n : ℕ) :
    (reprFinset A n).card ≤ md A W n + m2 A W n + W := by
  have hsub : reprFinset A n ⊆
      Finset.range W ∪
      ((Finset.Icc W n).filter (fun x => x ∈ A ∧ n - x ∈ A ∧ x < n - x)) ∪
      (if 2 ∣ n ∧ W ≤ n / 2 ∧ n / 2 ∈ A then {n / 2} else ∅) := by
    intro x hx
    simp only [reprFinset, Finset.mem_filter, Finset.mem_Icc] at hx
    rcases hx with ⟨⟨_, hxn⟩, hxA, hnxA, hle⟩
    by_cases hxW : x < W
    · simp [Finset.mem_union, Finset.mem_range, hxW]
    · have hxW' : W ≤ x := Nat.le_of_not_lt hxW
      by_cases hlt : x < n - x
      · simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
        left; right
        exact ⟨⟨hxW', hxn⟩, hxA, hnxA, hlt⟩
      · have heq : x = n - x := by omega
        have h2 : 2 ∣ n := ⟨x, by omega⟩
        have hdiv : n / 2 = x := by omega
        have hcond : 2 ∣ n ∧ W ≤ n / 2 ∧ n / 2 ∈ A := ⟨h2, by omega, by simpa [hdiv] using hxA⟩
        simp only [Finset.mem_union, hcond, and_self, ↓reduceIte, Finset.mem_singleton]
        right; omega
  calc (reprFinset A n).card
      ≤ (Finset.range W ∪
          ((Finset.Icc W n).filter (fun x => x ∈ A ∧ n - x ∈ A ∧ x < n - x)) ∪
          (if 2 ∣ n ∧ W ≤ n / 2 ∧ n / 2 ∈ A then {n / 2} else ∅)).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.range W ∪
          ((Finset.Icc W n).filter (fun x => x ∈ A ∧ n - x ∈ A ∧ x < n - x))).card +
        (if 2 ∣ n ∧ W ≤ n / 2 ∧ n / 2 ∈ A then ({n / 2} : Finset ℕ) else ∅).card :=
        Finset.card_union_le _ _
    _ ≤ (Finset.range W).card + m2 A W n + md A W n := by
        have h1 := Finset.card_union_le (Finset.range W)
          ((Finset.Icc W n).filter (fun x => x ∈ A ∧ n - x ∈ A ∧ x < n - x))
        have h2 : (if 2 ∣ n ∧ W ≤ n / 2 ∧ n / 2 ∈ A then ({n / 2} : Finset ℕ) else ∅).card =
            md A W n := by
          unfold md
          split_ifs <;> simp
        unfold m2
        omega
    _ = md A W n + m2 A W n + W := by
        simp [Finset.card_range]
        omega

private lemma failProb_le_three_quarters_pow (A : Set ℕ) (W : ℕ) (P : Finset ℕ) (n : ℕ) :
    failProb A W P n ≤ (3 / 4 : ℝ) ^ (md A W n + m2 A W n) := by
  unfold failProb
  split_ifs
  · exact pow_nonneg (by norm_num) _
  · have h1 : (1 / 2 : ℝ) ^ (m1 A W P n + md A W n) ≤ (1 / 2 : ℝ) ^ (md A W n) := by
      rw [pow_add]
      have : (1 / 2 : ℝ) ^ m1 A W P n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith [pow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) (md A W n)]
    have h2 : (1 / 2 : ℝ) ^ (md A W n) ≤ (3 / 4 : ℝ) ^ (md A W n) :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    calc (1 / 2 : ℝ) ^ (m1 A W P n + md A W n) * (3 / 4 : ℝ) ^ m2 A W n
        ≤ (3 / 4 : ℝ) ^ md A W n * (3 / 4 : ℝ) ^ m2 A W n :=
          mul_le_mul_of_nonneg_right (h1.trans h2) (pow_nonneg (by norm_num) _)
      _ = (3 / 4 : ℝ) ^ (md A W n + m2 A W n) := (pow_add _ _ _).symm

private lemma three_quarters_pow_le_rpow {c : ℝ} {n : ℕ} {r : ℕ}
    (hn : 1 ≤ n) (hlog : c * Real.log n < r) :
    (3 / 4 : ℝ) ^ r ≤ (n : ℝ) ^ (-(c * Real.log (4 / 3))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h34_pos : (0 : ℝ) < (3 / 4 : ℝ) := by norm_num
  have hlog34 : Real.log (3 / 4 : ℝ) = - Real.log (4 / 3 : ℝ) := by
    rw [show (3 / 4 : ℝ) = (4 / 3 : ℝ)⁻¹ by norm_num, Real.log_inv]
  have h1 : (3 / 4 : ℝ) ^ r = Real.exp ((r : ℝ) * Real.log (3 / 4 : ℝ)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos h34_pos, mul_comm]
  have h2 : (n : ℝ) ^ (-(c * Real.log (4 / 3))) =
      Real.exp (Real.log n * (-(c * Real.log (4 / 3)))) := by
    rw [Real.rpow_def_of_pos hn_pos]
  rw [h1, h2, hlog34]
  apply Real.exp_le_exp.mpr
  have hlog43_pos : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  nlinarith

private lemma three_quarters_pow_mul_shift {K r D : ℕ} (h : r ≤ K + D) :
    (3 / 4 : ℝ) ^ K ≤ (4 / 3 : ℝ) ^ D * (3 / 4 : ℝ) ^ r := by
  have h1 : (3 / 4 : ℝ) ^ (K + D) ≤ (3 / 4 : ℝ) ^ r :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  have h2 : (4 / 3 : ℝ) ^ D * (3 / 4 : ℝ) ^ (K + D) = (3 / 4 : ℝ) ^ K := by
    rw [pow_add, ← mul_assoc, mul_comm ((4 / 3 : ℝ) ^ D), mul_assoc, ← mul_pow]
    norm_num
  rw [← h2]
  exact mul_le_mul_of_nonneg_left h1 (pow_nonneg (by norm_num) _)

private lemma summable_rpow_neg {α : ℝ} (hα : 1 < α) :
    Summable (fun n : ℕ => (n : ℝ) ^ (-α)) := by
  have h := Real.summable_nat_rpow_inv.mpr hα
  refine h.congr fun n => ?_
  rw [Real.rpow_neg (Nat.cast_nonneg n)]

private lemma summable_failProb {A : Set ℕ} {c : ℝ} {N₀ : ℕ}
    (hc : (Real.log (4 / 3))⁻¹ < c) (hN₀ : 1 ≤ N₀)
    (hrep : ∀ n ≥ N₀, c * Real.log n < ncard_add_repr A 2 n)
    (W : ℕ) (P : Finset ℕ) :
    Summable (fun n : ℕ => failProb A W P n) := by
  have hlog43_pos : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  have hα : 1 < c * Real.log (4 / 3) := by
    have := (inv_lt_iff_one_lt_mul₀' hlog43_pos).mp hc
    linarith
  have hsum : Summable (fun n : ℕ => (4 / 3 : ℝ) ^ W * (n : ℝ) ^ (-(c * Real.log (4 / 3)))) :=
    (summable_rpow_neg hα).mul_left _
  rw [← summable_nat_add_iff N₀] at hsum ⊢
  refine Summable.of_nonneg_of_le (fun k => failProb_nonneg A W P (k + N₀)) (fun k => ?_) hsum
  have hn : N₀ ≤ k + N₀ := Nat.le_add_left N₀ k
  calc failProb A W P (k + N₀)
      ≤ (3 / 4 : ℝ) ^ (md A W (k + N₀) + m2 A W (k + N₀)) :=
        failProb_le_three_quarters_pow A W P (k + N₀)
    _ ≤ (4 / 3 : ℝ) ^ W * (3 / 4 : ℝ) ^ (reprFinset A (k + N₀)).card :=
        three_quarters_pow_mul_shift (card_reprFinset_le_add_W A W (k + N₀))
    _ ≤ (4 / 3 : ℝ) ^ W * ((k + N₀ : ℕ) : ℝ) ^ (-(c * Real.log (4 / 3))) := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by norm_num) _)
        apply three_quarters_pow_le_rpow (by omega)
        rw [← ncard_add_repr_eq_card_reprFinset]
        exact hrep (k + N₀) hn

private lemma tendsto_tsum_tail {f : ℕ → ℝ} (hf : Summable f) :
    Tendsto (fun M : ℕ => ∑' k : ℕ, f (k + M)) atTop (nhds 0) := by
  have h1 : Tendsto (fun M : ℕ => (∑' n, f n) - ∑ n ∈ Finset.range M, f n) atTop (nhds 0) := by
    simpa [sub_self] using (tendsto_const_nhds (x := ∑' n, f n)).sub hf.hasSum.tendsto_sum_nat
  refine h1.congr fun M => ?_
  have hsplit := hf.sum_add_tsum_nat_add M
  linarith

/-! ### Part 2: 1-bit martingale and powerset averaging -/

private lemma card_filter_Icc_eq_add_ite (W n : ℕ) (hWn : W ≤ n) (p : ℕ → Prop) [DecidablePred p] :
    ((Finset.Icc W n).filter p).card =
      ((Finset.Icc (W + 1) n).filter p).card + if p W then 1 else 0 := by
  have hIcc : Finset.Icc W n = insert W (Finset.Icc (W + 1) n) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : W ∉ Finset.Icc (W + 1) n := by
    simp only [Finset.mem_Icc]
    omega
  rw [hIcc, Finset.filter_insert]
  split_ifs with hp
  · rw [Finset.card_insert_of_notMem]
    simp [Finset.mem_filter, hnotmem]
  · simp

private lemma failProb_step_not_mem {A : Set ℕ} {W : ℕ} {P : Finset ℕ}
    (hWA : W ∉ A) (n : ℕ) :
    failProb A (W + 1) P n = failProb A W P n := by
  unfold failProb
  split_ifs with hrep
  · rfl
  · have hmd : md A (W + 1) n = md A W n := by
      unfold md
      have hiff : (2 ∣ n ∧ W + 1 ≤ n / 2 ∧ n / 2 ∈ A) ↔ (2 ∣ n ∧ W ≤ n / 2 ∧ n / 2 ∈ A) := by
        constructor
        · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by omega, h3⟩
        · rintro ⟨h1, h2, h3⟩
          refine ⟨h1, ?_, h3⟩
          by_cases heq : n / 2 = W
          · exfalso; exact hWA (heq ▸ h3)
          · omega
      exact ite_congr (propext hiff) (fun _ => rfl) (fun _ => rfl)
    have hm1 : m1 A (W + 1) P n = m1 A W P n := by
      unfold m1
      by_cases hWn : W ≤ n
      · rw [card_filter_Icc_eq_add_ite W n hWn]
        have hfalse : ¬ (W ∈ A ∧ n - W ∈ P) := fun h => hWA h.1
        simp [hfalse]
      · have h1 : Finset.Icc W n = ∅ := Finset.Icc_eq_empty (by omega)
        have h2 : Finset.Icc (W + 1) n = ∅ := Finset.Icc_eq_empty (by omega)
        simp [h1, h2]
    have hm2 : m2 A (W + 1) n = m2 A W n := by
      unfold m2
      by_cases hWn : W ≤ n
      · rw [card_filter_Icc_eq_add_ite W n hWn]
        have hfalse : ¬ (W ∈ A ∧ n - W ∈ A ∧ W < n - W) := fun h => hWA h.1
        simp [hfalse]
      · have h1 : Finset.Icc W n = ∅ := Finset.Icc_eq_empty (by omega)
        have h2 : Finset.Icc (W + 1) n = ∅ := Finset.Icc_eq_empty (by omega)
        simp [h1, h2]
    rw [hm1, hmd, hm2]

private lemma m1_insert_W {A : Set ℕ} {W : ℕ} {P : Finset ℕ}
    (hP : ∀ x ∈ P, x < W) (n : ℕ) :
    m1 A (W + 1) (insert W P) n =
      m1 A (W + 1) P n + if W < n - W ∧ n - W ∈ A then 1 else 0 := by
  unfold m1
  have hWnotP : W ∉ P := fun h => (lt_irrefl W) (hP W h)
  have hsplit : (Finset.Icc (W + 1) n).filter (fun y => y ∈ A ∧ n - y ∈ insert W P) =
      (Finset.Icc (W + 1) n).filter (fun y => y ∈ A ∧ n - y ∈ P) ∪
      (if W < n - W ∧ n - W ∈ A then {n - W} else ∅) := by
    ext y
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
    split_ifs with hc
    · simp only [Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hy1, hy2⟩, hyA, hny | hny⟩
        · right; omega
        · left; exact ⟨⟨hy1, hy2⟩, hyA, hny⟩
      · rintro (⟨h1, h2, h3⟩ | rfl)
        · exact ⟨h1, h2, Or.inr h3⟩
        · exact ⟨⟨by omega, by omega⟩, hc.2, Or.inl (by omega)⟩
    · simp only [Finset.notMem_empty, or_false]
      constructor
      · rintro ⟨⟨hy1, hy2⟩, hyA, hny | hny⟩
        · exfalso
          apply hc
          have heq : y = n - W := by omega
          exact ⟨by omega, heq ▸ hyA⟩
        · exact ⟨⟨hy1, hy2⟩, hyA, hny⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, h2, Or.inr h3⟩
  rw [hsplit, Finset.card_union_of_disjoint]
  · split_ifs <;> simp
  · rw [Finset.disjoint_left]
    intro y hy1 hy2
    simp only [Finset.mem_filter, Finset.mem_Icc] at hy1
    split_ifs at hy2 with hc
    · simp only [Finset.mem_singleton] at hy2
      have hsub : n - y = W := by omega
      exact hWnotP (hsub ▸ hy1.2.2)
    · exact absurd hy2 (Finset.notMem_empty _)

private lemma failProb_step_mem {A : Set ℕ} {W : ℕ} {P : Finset ℕ}
    (hP : ∀ x ∈ P, x < W) (hWA : W ∈ A) (n : ℕ) :
    (1 / 2 : ℝ) * failProb A (W + 1) P n +
      (1 / 2 : ℝ) * failProb A (W + 1) (insert W P) n =
    failProb A W P n := by
  by_cases hrepP : isRep P n
  · have hrepIns : isRep (insert W P) n := by
      rcases hrepP with ⟨x, hx, y, hy, hxy⟩
      exact ⟨x, Finset.mem_insert_of_mem hx, y, Finset.mem_insert_of_mem hy, hxy⟩
    simp [failProb, hrepP, hrepIns]
  · by_cases hnW : n < W
    · have hrepIns : ¬ isRep (insert W P) n := by
        rintro ⟨x, hx, y, hy, hxy⟩
        rcases Finset.mem_insert.mp hx with rfl | hxP
        · omega
        · rcases Finset.mem_insert.mp hy with rfl | hyP
          · omega
          · exact hrepP ⟨x, hxP, y, hyP, hxy⟩
      rw [failProb_of_lt (by omega), failProb_of_lt (by omega), failProb_of_lt hnW]
      simp [hrepP, hrepIns]
      ring
    · have hWn : W ≤ n := Nat.le_of_not_lt hnW
      have hrepIns_iff : isRep (insert W P) n ↔ (2 * W = n) ∨ (n - W ∈ P) := by
        constructor
        · rintro ⟨x, hx, y, hy, hxy⟩
          rcases Finset.mem_insert.mp hx with hxW | hxP <;>
          rcases Finset.mem_insert.mp hy with hyW | hyP
          · left; omega
          · right; have heq : n - W = y := by omega
            rw [heq]; exact hyP
          · right; have heq : n - W = x := by omega
            rw [heq]; exact hxP
          · exfalso; exact hrepP ⟨x, hxP, y, hyP, hxy⟩
        · rintro (h2 | hmem)
          · exact ⟨W, Finset.mem_insert_self _ _, W, Finset.mem_insert_self _ _, by omega⟩
          · exact ⟨W, Finset.mem_insert_self _ _, n - W, Finset.mem_insert_of_mem hmem, by omega⟩
      have hm1_W : m1 A W P n = m1 A (W + 1) P n + if n - W ∈ P then 1 else 0 := by
        unfold m1
        rw [card_filter_Icc_eq_add_ite W n hWn]
        simp [hWA]
      have hm2_W : m2 A W n = m2 A (W + 1) n + if W < n - W ∧ n - W ∈ A then 1 else 0 := by
        unfold m2
        rw [card_filter_Icc_eq_add_ite W n hWn]
        have : (W ∈ A ∧ n - W ∈ A ∧ W < n - W) ↔ (W < n - W ∧ n - W ∈ A) := by
          tauto
        simp [this]
      have hmd_W : md A W n = md A (W + 1) n + if 2 * W = n then 1 else 0 := by
        unfold md
        by_cases h2W : 2 * W = n
        · have hdiv : n / 2 = W := by omega
          have h2n : 2 ∣ n := ⟨W, by omega⟩
          have hc1 : 2 ∣ n ∧ W ≤ n / 2 ∧ n / 2 ∈ A := ⟨h2n, by omega, hdiv.symm ▸ hWA⟩
          have hc2 : ¬ (2 ∣ n ∧ W + 1 ≤ n / 2 ∧ n / 2 ∈ A) := fun ⟨_, hle, _⟩ => by omega
          have h1 : (if 2 ∣ n ∧ W ≤ n / 2 ∧ n / 2 ∈ A then 1 else 0) = 1 := by
            simp [hc1]
          have h2 : (if 2 ∣ n ∧ W + 1 ≤ n / 2 ∧ n / 2 ∈ A then 1 else 0) = 0 := by
            by_cases hc : 2 ∣ n ∧ W + 1 ≤ n / 2 ∧ n / 2 ∈ A
            · exact absurd hc hc2
            · simp only [hc, ↓reduceIte]
          rw [h1, h2]
          simp [h2W]
        · have hiff : (2 ∣ n ∧ W ≤ n / 2 ∧ n / 2 ∈ A) ↔ (2 ∣ n ∧ W + 1 ≤ n / 2 ∧ n / 2 ∈ A) := by
            constructor
            · rintro ⟨⟨k, hk⟩, hle, hA⟩
              exact ⟨⟨k, hk⟩, by omega, hA⟩
            · rintro ⟨h1, h2, h3⟩
              exact ⟨h1, by omega, h3⟩
          simp only [h2W, ↓reduceIte, add_zero]
          exact ite_congr (propext hiff) (fun _ => rfl) (fun _ => rfl)
      by_cases hsubP : n - W ∈ P
      · have hrepIns : isRep (insert W P) n := hrepIns_iff.mpr (Or.inr hsubP)
        have hltW : n - W < W := hP (n - W) hsubP
        have h2W : ¬ (2 * W = n) := by omega
        have hgtW : ¬ (W < n - W ∧ n - W ∈ A) := fun h => by omega
        simp only [failProb, hrepP, hrepIns, ↓reduceIte, mul_zero, add_zero]
        rw [hm1_W, hmd_W, hm2_W]
        simp only [hsubP, h2W, hgtW, ↓reduceIte, add_zero]
        rw [show m1 A (W + 1) P n + 1 + md A (W + 1) n = (m1 A (W + 1) P n + md A (W + 1) n) + 1 by omega]
        rw [pow_succ]
        ring
      · by_cases h2W : 2 * W = n
        · have hrepIns : isRep (insert W P) n := hrepIns_iff.mpr (Or.inl h2W)
          have hgtW : ¬ (W < n - W ∧ n - W ∈ A) := fun h => by omega
          simp only [failProb, hrepP, hrepIns, ↓reduceIte, mul_zero, add_zero]
          rw [hm1_W, hmd_W, hm2_W]
          simp only [hsubP, h2W, hgtW, ↓reduceIte, add_zero]
          rw [show m1 A (W + 1) P n + (md A (W + 1) n + 1) = (m1 A (W + 1) P n + md A (W + 1) n) + 1 by omega]
          rw [pow_succ]
          ring
        · have hrepIns : ¬ isRep (insert W P) n := by
            rw [hrepIns_iff]; tauto
          simp only [failProb, hrepP, hrepIns, ↓reduceIte]
          rw [m1_insert_W hP n, hm1_W, hmd_W, hm2_W]
          simp only [hsubP, h2W, ↓reduceIte, add_zero]
          by_cases hgtW : W < n - W ∧ n - W ∈ A
          · simp only [hgtW, and_self, ↓reduceIte]
            rw [show m1 A (W + 1) P n + 1 + md A (W + 1) n = (m1 A (W + 1) P n + md A (W + 1) n) + 1 by omega]
            rw [pow_succ, pow_succ]
            ring
          · simp only [hgtW, ↓reduceIte, add_zero]
            ring

private lemma sum_powerset_insert {α : Type*} [DecidableEq α] {s : Finset α} {a : α}
    (ha : a ∉ s) (f : Finset α → ℝ) :
    ∑ Q ∈ (insert a s).powerset, f Q = ∑ Q ∈ s.powerset, (f Q + f (insert a Q)) := by
  rw [Finset.powerset_insert, Finset.sum_union]
  · rw [Finset.sum_image]
    · rw [Finset.sum_add_distrib]
    · intro x hx y hy hxy
      have hxa : a ∉ x := fun h => ha (Finset.mem_powerset.mp hx h)
      have hya : a ∉ y := fun h => ha (Finset.mem_powerset.mp hy h)
      have := congr_arg (fun t => t.erase a) hxy
      simpa [Finset.erase_insert hxa, Finset.erase_insert hya] using this
  · rw [Finset.disjoint_left]
    intro Q hQ1 hQ2
    rcases Finset.mem_image.mp hQ2 with ⟨T, _, rfl⟩
    exact ha (Finset.mem_powerset.mp hQ1 (Finset.mem_insert_self a T))

private lemma sum_powerset_failProb {A : Set ℕ} (W : ℕ) (P : Finset ℕ)
    (hP : ∀ x ∈ P, x < W) (k n : ℕ) :
    ∑ Q ∈ ((Finset.Ico W (W + k)).filter (· ∈ A)).powerset,
      failProb A (W + k) (P ∪ Q) n =
    (2 : ℝ) ^ ((Finset.Ico W (W + k)).filter (· ∈ A)).card * failProb A W P n := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hIco : Finset.Ico W (W + (k + 1)) = insert (W + k) (Finset.Ico W (W + k)) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnotIco : W + k ∉ Finset.Ico W (W + k) := by
      simp only [Finset.mem_Ico]
      omega
    rw [hIco, Finset.filter_insert]
    by_cases hmem : W + k ∈ A
    · simp only [hmem, ↓reduceIte]
      have hnotmem : W + k ∉ (Finset.Ico W (W + k)).filter (· ∈ A) := by
        simp [Finset.mem_filter, hnotIco]
      rw [sum_powerset_insert hnotmem, Finset.card_insert_of_notMem hnotmem, pow_succ]
      have hstep : ∀ Q ∈ ((Finset.Ico W (W + k)).filter (· ∈ A)).powerset,
          failProb A (W + (k + 1)) (P ∪ Q) n + failProb A (W + (k + 1)) (P ∪ insert (W + k) Q) n =
          2 * failProb A (W + k) (P ∪ Q) n := by
        intro Q hQ
        have hPQ : ∀ x ∈ P ∪ Q, x < W + k := by
          intro x hx
          rcases Finset.mem_union.mp hx with hxP | hxQ
          · have := hP x hxP; omega
          · have hx' := Finset.mem_powerset.mp hQ hxQ
            simp only [Finset.mem_filter, Finset.mem_Ico] at hx'
            exact hx'.1.2
        have h1 := failProb_step_mem hPQ hmem n
        rw [show W + (k + 1) = (W + k) + 1 by omega,
            show P ∪ insert (W + k) Q = insert (W + k) (P ∪ Q) by
              ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto]
        linarith
      rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum, ih]
      ring
    · simp only [hmem, ↓reduceIte]
      have hstep : ∀ Q ∈ ((Finset.Ico W (W + k)).filter (· ∈ A)).powerset,
          failProb A (W + (k + 1)) (P ∪ Q) n = failProb A (W + k) (P ∪ Q) n := by
        intro Q _
        rw [show W + (k + 1) = (W + k) + 1 by omega]
        exact failProb_step_not_mem hmem n
      rw [Finset.sum_congr rfl hstep, ih]

private lemma sum_powerset_inter_of_subset {α : Type*} [DecidableEq α]
    {S R : Finset α} (hSR : S ⊆ R) (f : Finset α → ℝ) :
    ∑ T ∈ R.powerset, f (T ∩ S) = (2 : ℝ) ^ (R \ S).card * ∑ Q ∈ S.powerset, f Q := by
  have haux : ∀ D : Finset α, Disjoint S D →
      ∑ T ∈ (S ∪ D).powerset, f (T ∩ S) = (2 : ℝ) ^ D.card * ∑ Q ∈ S.powerset, f Q := by
    intro D
    induction D using Finset.induction_on with
    | empty =>
      intro _
      simp only [Finset.union_empty, Finset.card_empty, pow_zero, one_mul]
      refine Finset.sum_congr rfl fun Q hQ => ?_
      rw [Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hQ)]
    | @insert a D ha ih =>
      intro hdisj
      have haS : a ∉ S := Finset.disjoint_right.mp hdisj (Finset.mem_insert_self a D)
      have hdisj' : Disjoint S D :=
        Finset.disjoint_of_subset_right (Finset.subset_insert a D) hdisj
      have haSD : a ∉ S ∪ D := by simp [Finset.mem_union, haS, ha]
      rw [show S ∪ insert a D = insert a (S ∪ D) by
            ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto]
      rw [sum_powerset_insert haSD, Finset.card_insert_of_notMem ha, pow_succ]
      have hcongr : ∀ T ∈ (S ∪ D).powerset,
          f (T ∩ S) + f (insert a T ∩ S) = 2 * f (T ∩ S) := by
        intro T _
        have hinter : insert a T ∩ S = T ∩ S := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hT, hS⟩
            · exact absurd hS haS
            · exact ⟨hT, hS⟩
          · rintro ⟨hT, hS⟩
            exact ⟨Or.inr hT, hS⟩
        rw [hinter]
        ring
      rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum, ih hdisj']
      ring
  have h := haux (R \ S) Finset.disjoint_sdiff
  rwa [Finset.union_sdiff_of_subset hSR] at h

private lemma exists_step_one {A : Set ℕ} {c : ℝ} {N₀ N₁ : ℕ}
    (hc : (Real.log (4 / 3))⁻¹ < c) (hN₀ : 1 ≤ N₀)
    (hrep : ∀ n ≥ N₀, c * Real.log n < ncard_add_repr A 2 n)
    {W : ℕ} {P : Finset ℕ} (hP : ∀ x ∈ P, x ∈ A ∧ x < W)
    (hPhi : ∑' k : ℕ, failProb A W P (N₁ + k) < 1) :
    ∃ P' : Finset ℕ, (∀ x ∈ P', x ∈ A ∧ x < W + 1) ∧
      (∀ x < W, x ∈ P' ↔ x ∈ P) ∧
      ∑' k : ℕ, failProb A (W + 1) P' (N₁ + k) < 1 := by
  have hPlt : ∀ x ∈ P, x < W := fun x hx => (hP x hx).2
  by_cases hWA : W ∈ A
  · have hs1 : Summable (fun k : ℕ => failProb A (W + 1) P (N₁ + k)) := by
      simpa [add_comm] using (summable_nat_add_iff N₁).mpr (summable_failProb hc hN₀ hrep (W + 1) P)
    have hs2 : Summable (fun k : ℕ => failProb A (W + 1) (insert W P) (N₁ + k)) := by
      simpa [add_comm] using
        (summable_nat_add_iff N₁).mpr (summable_failProb hc hN₀ hrep (W + 1) (insert W P))
    have havg : (1 / 2 : ℝ) * (∑' k : ℕ, failProb A (W + 1) P (N₁ + k)) +
        (1 / 2 : ℝ) * (∑' k : ℕ, failProb A (W + 1) (insert W P) (N₁ + k)) =
        ∑' k : ℕ, failProb A W P (N₁ + k) := by
      rw [← tsum_mul_left, ← tsum_mul_left, ← Summable.tsum_add (hs1.mul_left _) (hs2.mul_left _)]
      refine tsum_congr fun k => ?_
      exact failProb_step_mem hPlt hWA (N₁ + k)
    by_cases hlt : ∑' k : ℕ, failProb A (W + 1) P (N₁ + k) < 1
    · refine ⟨P, fun x hx => ⟨(hP x hx).1, by have := (hP x hx).2; omega⟩,
        fun _ _ => Iff.rfl, hlt⟩
    · refine ⟨insert W P, ?_, ?_, by linarith⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxP
        · exact ⟨hWA, by omega⟩
        · exact ⟨(hP x hxP).1, by have := (hP x hxP).2; omega⟩
      · intro x hx
        simp only [Finset.mem_insert]
        constructor
        · rintro (rfl | hxP)
          · omega
          · exact hxP
        · exact Or.inr
  · refine ⟨P, fun x hx => ⟨(hP x hx).1, by have := (hP x hx).2; omega⟩,
      fun _ _ => Iff.rfl, ?_⟩
    have hcongr : (∑' k : ℕ, failProb A (W + 1) P (N₁ + k)) =
        ∑' k : ℕ, failProb A W P (N₁ + k) :=
      tsum_congr fun k => failProb_step_not_mem hWA (N₁ + k)
    linarith

/-! ### Part 3: 4-case involution-matching expectation bound -/

/-- Representative set of an involution `σ` on `U`: one element `x ≤ σ x` per orbit. -/
private noncomputable def orbitReps (U : Finset ℕ) (σ : ℕ → ℕ) : Finset ℕ :=
  U.filter (fun x => x ≤ σ x)

/-- Edge representatives of an involution `τ` on `U`: `x < τ x`. -/
private noncomputable def edgeSet (U : Finset ℕ) (τ : ℕ → ℕ) : Finset ℕ :=
  U.filter (fun x => x < τ x)

/-- Expansion of a subset `T` of representatives into a subset predicate on `ℕ`. -/
private def expandPred (σ : ℕ → ℕ) (T : Finset ℕ) (x : ℕ) : Prop :=
  (x ≤ σ x ∧ x ∈ T) ∨ (¬ x ≤ σ x ∧ σ x ∉ T)

/-- Product of vertex mark weights and `τ`-edge indicator weights. -/
private noncomputable def matchWeight (U V : Finset ℕ) (τ : ℕ → ℕ) (S : ℕ → Prop) : ℝ :=
  (∏ x ∈ V, if S x then (1 / 2 : ℝ) else 1) *
    (∏ x ∈ edgeSet U τ, if S x ∧ S (τ x) then (0 : ℝ) else 1)

/-- Total number of constraints: marks plus `τ`-edges. -/
private noncomputable def matchCount (U V : Finset ℕ) (τ : ℕ → ℕ) : ℕ :=
  V.card + (edgeSet U τ).card

private lemma prod_mark_nonneg (V : Finset ℕ) (S : ℕ → Prop) :
    0 ≤ ∏ x ∈ V, (if S x then (1 / 2 : ℝ) else 1) :=
  Finset.prod_nonneg fun _ _ => by split_ifs <;> norm_num

private lemma prod_edge_nonneg (E : Finset ℕ) (τ : ℕ → ℕ) (S : ℕ → Prop) :
    0 ≤ ∏ x ∈ E, (if S x ∧ S (τ x) then (0 : ℝ) else 1) :=
  Finset.prod_nonneg fun _ _ => by split_ifs <;> norm_num

private lemma matchWeight_nonneg (U V : Finset ℕ) (τ : ℕ → ℕ) (S : ℕ → Prop) :
    0 ≤ matchWeight U V τ S :=
  mul_nonneg (prod_mark_nonneg V S) (prod_edge_nonneg (edgeSet U τ) τ S)

private lemma prod_mark_erase (V : Finset ℕ) (x : ℕ) (S : ℕ → Prop) :
    (∏ u ∈ V, if S u then (1 / 2 : ℝ) else 1) =
      (if x ∈ V then (if S x then (1 / 2 : ℝ) else 1) else 1) *
        ∏ u ∈ V.erase x, if S u then (1 / 2 : ℝ) else 1 := by
  by_cases hx : x ∈ V
  · simp only [hx, ↓reduceIte]
    rw [← Finset.mul_prod_erase V _ hx]
  · simp only [hx, ↓reduceIte, one_mul, Finset.erase_eq_of_notMem hx]

private lemma card_erase_add_ite (V : Finset ℕ) (x : ℕ) :
    V.card = (V.erase x).card + if x ∈ V then 1 else 0 := by
  by_cases hx : x ∈ V
  · simp only [hx, ↓reduceIte]
    exact (Finset.card_erase_add_one hx).symm
  · simp only [hx, ↓reduceIte, add_zero, Finset.erase_eq_of_notMem hx]

private lemma edge_factor_min {τ : ℕ → ℕ} {a b : ℕ} (hτa : τ a = b) (hτb : τ b = a)
    (S : ℕ → Prop) :
    (if S (min a b) ∧ S (τ (min a b)) then (0 : ℝ) else 1) =
      if S a ∧ S b then 0 else 1 := by
  by_cases h : a ≤ b
  · rw [min_eq_left h, hτa]
  · rw [min_eq_right (Nat.le_of_not_le h), hτb]
    by_cases h1 : S a <;> by_cases h2 : S b <;> simp [h1, h2]

private lemma expandPred_insert_eq_of_ne {U : Finset ℕ} {σ : ℕ → ℕ}
    (hσ_inv : ∀ u ∈ U, σ (σ u) = u) {r u : ℕ} (hu : u ∈ U)
    (h1 : u ≠ r) (h2 : u ≠ σ r) (T : Finset ℕ) :
    expandPred σ (insert r T) u ↔ expandPred σ T u := by
  have hσu : σ u ≠ r := by
    intro h
    apply h2
    have := congr_arg σ h
    rwa [hσ_inv u hu] at this
  simp only [expandPred, Finset.mem_insert, h1, hσu, false_or]

private lemma pair_flip_sum {σ : ℕ → ℕ} {T : Finset ℕ} {x y : ℕ}
    (hxy : x ≠ y) (hσx : σ x = y) (hσy : σ y = x) (hr : min x y ∉ T)
    (F : Prop → Prop → ℝ) :
    F (expandPred σ T x) (expandPred σ T y) +
      F (expandPred σ (insert (min x y) T) x) (expandPred σ (insert (min x y) T) y) =
    F True False + F False True := by
  by_cases hlt : x < y
  · have hmin : min x y = x := min_eq_left (le_of_lt hlt)
    have hxT : x ∉ T := hmin ▸ hr
    have hx1 : expandPred σ T x ↔ False := by
      simp [expandPred, hσx, le_of_lt hlt, hxT]
    have hy1 : expandPred σ T y ↔ True := by
      simp [expandPred, hσy, not_le.mpr hlt, hxT]
    have hx2 : expandPred σ (insert x T) x ↔ True := by
      simp [expandPred, hσx, le_of_lt hlt]
    have hy2 : expandPred σ (insert x T) y ↔ False := by
      simp [expandPred, hσy, not_le.mpr hlt]
    rw [hmin, propext hx1, propext hy1, propext hx2, propext hy2, add_comm]
  · have hgt : y < x := by omega
    have hmin : min x y = y := min_eq_right (le_of_lt hgt)
    have hyT : y ∉ T := hmin ▸ hr
    have hx1 : expandPred σ T x ↔ True := by
      simp [expandPred, hσx, not_le.mpr hgt, hyT]
    have hy1 : expandPred σ T y ↔ False := by
      simp [expandPred, hσy, le_of_lt hgt, hyT]
    have hx2 : expandPred σ (insert y T) x ↔ False := by
      simp [expandPred, hσx, not_le.mpr hgt]
    have hy2 : expandPred σ (insert y T) y ↔ True := by
      simp [expandPred, hσy, le_of_lt hgt]
    rw [hmin, propext hx1, propext hy1, propext hx2, propext hy2]

private lemma orbitReps_erase_fixed {U : Finset ℕ} {σ : ℕ → ℕ} {x : ℕ}
    (hxU : x ∈ U) (hσx : σ x = x) :
    orbitReps U σ = insert x (orbitReps (U.erase x) σ) ∧ x ∉ orbitReps (U.erase x) σ := by
  constructor
  · ext u
    simp only [orbitReps, Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨huU, hle⟩
      by_cases h : u = x
      · exact Or.inl h
      · exact Or.inr ⟨⟨h, huU⟩, hle⟩
    · rintro (rfl | ⟨⟨_, huU⟩, hle⟩)
      · exact ⟨hxU, by omega⟩
      · exact ⟨huU, hle⟩
  · simp [orbitReps]

private lemma orbitReps_erase_pair {U : Finset ℕ} {σ : ℕ → ℕ} {x y : ℕ}
    (hxU : x ∈ U) (hyU : y ∈ U) (hσx : σ x = y) (hσy : σ y = x) :
    orbitReps U σ = insert (min x y) (orbitReps ((U.erase x).erase y) σ) ∧
      min x y ∉ orbitReps ((U.erase x).erase y) σ := by
  constructor
  · ext u
    simp only [orbitReps, Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨huU, hle⟩
      by_cases hux : u = x
      · have hlt : x ≤ y := by rw [hux, hσx] at hle; exact hle
        left; rw [hux, min_eq_left hlt]
      · by_cases huy : u = y
        · have hlt : y ≤ x := by rw [huy, hσy] at hle; exact hle
          left; rw [huy, min_eq_right hlt]
        · right; exact ⟨⟨huy, hux, huU⟩, hle⟩
    · rintro (rfl | ⟨⟨_, _, huU⟩, hle⟩)
      · by_cases h : x ≤ y
        · rw [min_eq_left h]; exact ⟨hxU, by omega⟩
        · rw [min_eq_right (Nat.le_of_not_le h)]; exact ⟨hyU, by omega⟩
      · exact ⟨huU, hle⟩
  · simp only [orbitReps, Finset.mem_filter, Finset.mem_erase]
    intro h
    by_cases hle : x ≤ y
    · rw [min_eq_left hle] at h; exact h.1.2.1 rfl
    · rw [min_eq_right (Nat.le_of_not_le hle)] at h; exact h.1.1 rfl

private lemma matching_expectation_bound_aux :
    ∀ m : ℕ, ∀ (U V : Finset ℕ) (σ τ : ℕ → ℕ), U.card = m →
      V ⊆ U →
      (∀ x ∈ U, σ x ∈ U) → (∀ x ∈ U, σ (σ x) = x) →
      (∀ x ∈ U, τ x ∈ U) → (∀ x ∈ U, τ (τ x) = x) →
      (∀ x ∈ V, τ x = x) →
      (∀ x ∈ U, σ x ≠ x → τ x ≠ σ x) →
      ∑ T ∈ (orbitReps U σ).powerset, matchWeight U V τ (expandPred σ T) ≤
        (2 : ℝ) ^ (orbitReps U σ).card * (3 / 4 : ℝ) ^ matchCount U V τ := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro U V σ τ hcard hVU hσ_mem hσ_inv hτ_mem hτ_inv hV_fix h_disj
    by_cases hU : U = ∅
    · subst hU
      have hV0 : V = ∅ := Finset.subset_empty.mp hVU
      subst hV0
      simp [orbitReps, edgeSet, matchWeight, matchCount]
    · have hUne : U.Nonempty := Finset.nonempty_iff_ne_empty.mpr hU
      -- Case 1: isolated vertex (σ x = x ∧ τ x = x)
      by_cases hC1 : ∃ x ∈ U, σ x = x ∧ τ x = x
      · rcases hC1 with ⟨x, hxU, hσx, hτx⟩
        set U' := U.erase x
        set V' := V.erase x
        have hcard' : U'.card < m := by
          rw [← hcard]; exact Finset.card_erase_lt_of_mem hxU
        have hV'U' : V' ⊆ U' := Finset.erase_subset_erase x hVU
        have hσ'_mem : ∀ u ∈ U', σ u ∈ U' := by
          intro u hu
          rcases Finset.mem_erase.mp hu with ⟨hux, huU⟩
          refine Finset.mem_erase.mpr ⟨?_, hσ_mem u huU⟩
          intro h; apply hux; have := congr_arg σ h; rwa [hσ_inv u huU, hσx] at this
        have hσ'_inv : ∀ u ∈ U', σ (σ u) = u := fun u hu => hσ_inv u (Finset.mem_of_mem_erase hu)
        have hτ'_mem : ∀ u ∈ U', τ u ∈ U' := by
          intro u hu
          rcases Finset.mem_erase.mp hu with ⟨hux, huU⟩
          refine Finset.mem_erase.mpr ⟨?_, hτ_mem u huU⟩
          intro h; apply hux; have := congr_arg τ h; rwa [hτ_inv u huU, hτx] at this
        have hτ'_inv : ∀ u ∈ U', τ (τ u) = u := fun u hu => hτ_inv u (Finset.mem_of_mem_erase hu)
        have hV'_fix : ∀ u ∈ V', τ u = u := fun u hu => hV_fix u (Finset.mem_of_mem_erase hu)
        have h_disj' : ∀ u ∈ U', σ u ≠ u → τ u ≠ σ u :=
          fun u hu => h_disj u (Finset.mem_of_mem_erase hu)
        have hE : edgeSet U τ = edgeSet U' τ := by
          ext u
          simp only [edgeSet, Finset.mem_filter, U', Finset.mem_erase]
          constructor
          · rintro ⟨huU, hlt⟩
            refine ⟨⟨?_, huU⟩, hlt⟩
            intro h; subst h; omega
          · rintro ⟨⟨_, huU⟩, hlt⟩
            exact ⟨huU, hlt⟩
        have ⟨hR_eq, hxR⟩ := orbitReps_erase_fixed hxU hσx
        rw [hR_eq, sum_powerset_insert hxR, Finset.card_insert_of_notMem hxR, pow_succ]
        have hpoint : ∀ T ∈ (orbitReps U' σ).powerset,
            matchWeight U V τ (expandPred σ T) + matchWeight U V τ (expandPred σ (insert x T)) =
            (if x ∈ V then (3 / 2 : ℝ) else 2) * matchWeight U' V' τ (expandPred σ T) := by
          intro T hT
          have hxT : x ∉ T := fun h => hxR (Finset.mem_powerset.mp hT h)
          have hagree : ∀ u ∈ U', expandPred σ (insert x T) u ↔ expandPred σ T u := by
            intro u hu
            have hux : u ≠ x := (Finset.mem_erase.mp hu).1
            exact expandPred_insert_eq_of_ne hσ_inv (Finset.mem_of_mem_erase hu) hux (by rwa [hσx]) T
          have hVprod : ∏ u ∈ V', (if expandPred σ (insert x T) u then (1 / 2 : ℝ) else 1) =
              ∏ u ∈ V', (if expandPred σ T u then (1 / 2 : ℝ) else 1) :=
            Finset.prod_congr rfl fun u hu => by simp [hagree u (hV'U' hu)]
          have hEprod : ∏ u ∈ edgeSet U' τ,
                (if expandPred σ (insert x T) u ∧ expandPred σ (insert x T) (τ u) then (0 : ℝ) else 1) =
              ∏ u ∈ edgeSet U' τ,
                (if expandPred σ T u ∧ expandPred σ T (τ u) then (0 : ℝ) else 1) := by
            refine Finset.prod_congr rfl fun u hu => ?_
            have huU' : u ∈ U' := (Finset.mem_filter.mp hu).1
            simp [hagree u huU', hagree (τ u) (hτ'_mem u huU')]
          have hx0 : ¬ expandPred σ T x := by simp [expandPred, hσx, hxT]
          have hx1 : expandPred σ (insert x T) x := by simp [expandPred, hσx]
          unfold matchWeight
          rw [hE, prod_mark_erase V x (expandPred σ T),
              prod_mark_erase V x (expandPred σ (insert x T)), hVprod, hEprod]
          simp only [hx0, hx1, ↓reduceIte]
          by_cases hxV : x ∈ V
          · simp only [hxV, ↓reduceIte]; ring
          · simp only [hxV, ↓reduceIte, one_mul]; ring
        rw [Finset.sum_congr rfl hpoint, ← Finset.mul_sum]
        have hIH := ih U'.card hcard' U' V' σ τ rfl hV'U' hσ'_mem hσ'_inv hτ'_mem hτ'_inv hV'_fix h_disj'
        have hcnt : matchCount U V τ = matchCount U' V' τ + if x ∈ V then 1 else 0 := by
          unfold matchCount
          rw [hE, card_erase_add_ite V x]
          dsimp only [V']
          omega
        rw [hcnt]
        have hfac : 0 ≤ (if x ∈ V then (3 / 2 : ℝ) else 2) := by split_ifs <;> norm_num
        calc (if x ∈ V then (3 / 2 : ℝ) else 2) *
              ∑ T ∈ (orbitReps U' σ).powerset, matchWeight U' V' τ (expandPred σ T)
            ≤ (if x ∈ V then (3 / 2 : ℝ) else 2) *
              ((2 : ℝ) ^ (orbitReps U' σ).card * (3 / 4 : ℝ) ^ matchCount U' V' τ) :=
              mul_le_mul_of_nonneg_left hIH hfac
          _ = (2 : ℝ) ^ (orbitReps U' σ).card * 2 *
              (3 / 4 : ℝ) ^ (matchCount U' V' τ + if x ∈ V then 1 else 0) := by
              split_ifs <;> simp [pow_succ] <;> ring
      -- Case 2: σ x = x ∧ τ x ≠ x
      · by_cases hC2 : ∃ x ∈ U, σ x = x ∧ τ x ≠ x
        · rcases hC2 with ⟨x, hxU, hσx, hτx⟩
          set y := τ x
          have hyU : y ∈ U := hτ_mem x hxU
          have hτy : τ y = x := hτ_inv x hxU
          have hxy : x ≠ y := Ne.symm hτx
          have hxV : x ∉ V := fun h => hτx (hV_fix x h)
          have hyV : y ∉ V := fun h => hxy (hV_fix y h ▸ hτy.symm)
          set U' := U.erase x
          set V' := insert y V
          set τ' : ℕ → ℕ := fun u => if u = y then y else τ u
          have hcard' : U'.card < m := by
            rw [← hcard]; exact Finset.card_erase_lt_of_mem hxU
          have hyU' : y ∈ U' := Finset.mem_erase.mpr ⟨Ne.symm hxy, hyU⟩
          have hV'U' : V' ⊆ U' := by
            intro u hu
            rcases Finset.mem_insert.mp hu with rfl | huV
            · exact hyU'
            · exact Finset.mem_erase.mpr ⟨fun h => hxV (h ▸ huV), hVU huV⟩
          have hσ'_mem : ∀ u ∈ U', σ u ∈ U' := by
            intro u hu
            rcases Finset.mem_erase.mp hu with ⟨hux, huU⟩
            refine Finset.mem_erase.mpr ⟨?_, hσ_mem u huU⟩
            intro h; apply hux; have := congr_arg σ h; rwa [hσ_inv u huU, hσx] at this
          have hσ'_inv : ∀ u ∈ U', σ (σ u) = u := fun u hu => hσ_inv u (Finset.mem_of_mem_erase hu)
          have hτ'_mem : ∀ u ∈ U', τ' u ∈ U' := by
            intro u hu
            simp only [τ']
            split_ifs with huy
            · exact huy ▸ hyU'
            · rcases Finset.mem_erase.mp hu with ⟨_, huU⟩
              refine Finset.mem_erase.mpr ⟨?_, hτ_mem u huU⟩
              intro h; apply huy; have := congr_arg τ h; rwa [hτ_inv u huU] at this
          have hτ'_inv : ∀ u ∈ U', τ' (τ' u) = u := by
            intro u hu
            by_cases huy : u = y
            · subst huy; simp [τ']
            · have hτuy : τ u ≠ y := by
                intro h
                have huU := Finset.mem_of_mem_erase hu
                have : u = x := by
                  have := congr_arg τ h; rwa [hτ_inv u huU, hτy] at this
                exact (Finset.mem_erase.mp hu).1 this
              simp [τ', huy, hτuy, hτ_inv u (Finset.mem_of_mem_erase hu)]
          have hV'_fix : ∀ u ∈ V', τ' u = u := by
            intro u hu
            rcases Finset.mem_insert.mp hu with rfl | huV
            · simp [τ']
            · have huy : u ≠ y := fun h => hyV (h ▸ huV)
              simp [τ', huy, hV_fix u huV]
          have h_disj' : ∀ u ∈ U', σ u ≠ u → τ' u ≠ σ u := by
            intro u hu hne
            by_cases huy : u = y
            · simp only [τ', huy, ↓reduceIte]
              rw [huy] at hne
              exact Ne.symm hne
            · simp only [τ', huy, ↓reduceIte]
              exact h_disj u (Finset.mem_of_mem_erase hu) hne
          have hE : edgeSet U τ = insert (min x y) (edgeSet U' τ') ∧
              min x y ∉ edgeSet U' τ' := by
            constructor
            · ext u
              simp only [edgeSet, Finset.mem_filter, Finset.mem_insert, U', Finset.mem_erase, τ']
              constructor
              · rintro ⟨huU, hlt⟩
                by_cases hux : u = x
                · subst hux; left; exact (min_eq_left (le_of_lt hlt)).symm
                · by_cases huy : u = y
                  · subst huy
                    have : y < x := by rwa [hτy] at hlt
                    left; exact (min_eq_right (le_of_lt this)).symm
                  · right; exact ⟨⟨hux, huU⟩, by simpa [huy] using hlt⟩
              · rintro (rfl | ⟨⟨hux, huU⟩, hlt⟩)
                · by_cases hle : x ≤ y
                  · rw [min_eq_left hle]; exact ⟨hxU, by omega⟩
                  · rw [min_eq_right (Nat.le_of_not_le hle)]; exact ⟨hyU, by omega⟩
                · by_cases huy : u = y
                  · exfalso; simp [huy] at hlt
                  · exact ⟨huU, by simpa [huy] using hlt⟩
            · simp only [edgeSet, Finset.mem_filter, U', Finset.mem_erase, τ']
              intro h
              by_cases hle : x ≤ y
              · rw [min_eq_left hle] at h; exact h.1.1 rfl
              · rw [min_eq_right (Nat.le_of_not_le hle)] at h; simp at h
          have ⟨hR_eq, hxR⟩ := orbitReps_erase_fixed hxU hσx
          rw [hR_eq, sum_powerset_insert hxR, Finset.card_insert_of_notMem hxR, pow_succ]
          have hpoint : ∀ T ∈ (orbitReps U' σ).powerset,
              matchWeight U V τ (expandPred σ T) + matchWeight U V τ (expandPred σ (insert x T)) =
              2 * matchWeight U' V' τ' (expandPred σ T) := by
            intro T hT
            have hxT : x ∉ T := fun h => hxR (Finset.mem_powerset.mp hT h)
            have hagree : ∀ u ∈ U', expandPred σ (insert x T) u ↔ expandPred σ T u := by
              intro u hu
              have hux : u ≠ x := (Finset.mem_erase.mp hu).1
              exact expandPred_insert_eq_of_ne hσ_inv (Finset.mem_of_mem_erase hu) hux (by rwa [hσx]) T
            have hVprod : ∏ u ∈ V, (if expandPred σ (insert x T) u then (1 / 2 : ℝ) else 1) =
                ∏ u ∈ V, (if expandPred σ T u then (1 / 2 : ℝ) else 1) :=
              Finset.prod_congr rfl fun u hu => by
                have huU' : u ∈ U' := Finset.mem_erase.mpr ⟨fun h => hxV (h ▸ hu), hVU hu⟩
                simp [hagree u huU']
            have hEprod1 : ∏ u ∈ edgeSet U' τ',
                  (if expandPred σ T u ∧ expandPred σ T (τ u) then (0 : ℝ) else 1) =
                ∏ u ∈ edgeSet U' τ',
                  (if expandPred σ T u ∧ expandPred σ T (τ' u) then (0 : ℝ) else 1) := by
              refine Finset.prod_congr rfl fun u hu => ?_
              have huy : u ≠ y := by
                intro h; subst h; simp [edgeSet, τ'] at hu
              simp [τ', huy]
            have hEprod2 : ∏ u ∈ edgeSet U' τ',
                  (if expandPred σ (insert x T) u ∧ expandPred σ (insert x T) (τ u) then (0 : ℝ) else 1) =
                ∏ u ∈ edgeSet U' τ',
                  (if expandPred σ T u ∧ expandPred σ T (τ' u) then (0 : ℝ) else 1) := by
              refine Finset.prod_congr rfl fun u hu => ?_
              have huU' : u ∈ U' := (Finset.mem_filter.mp hu).1
              have huy : u ≠ y := by
                intro h; subst h; simp [edgeSet, τ'] at hu
              have hτeq : τ u = τ' u := by simp [τ', huy]
              rw [hτeq]
              simp [hagree u huU', hagree (τ' u) (hτ'_mem u huU')]
            have hx0 : ¬ expandPred σ T x := by simp [expandPred, hσx, hxT]
            have hx1 : expandPred σ (insert x T) x := by simp [expandPred, hσx]
            have hy_eq : expandPred σ (insert x T) y ↔ expandPred σ T y := hagree y hyU'
            unfold matchWeight
            rw [hE.1, Finset.prod_insert hE.2, Finset.prod_insert hE.2,
                edge_factor_min (by rfl : τ x = y) hτy (expandPred σ T),
                edge_factor_min (by rfl : τ x = y) hτy (expandPred σ (insert x T)),
                hEprod1, hEprod2, hVprod, Finset.prod_insert hyV]
            simp only [hx0, hx1, hy_eq, false_and, true_and, ↓reduceIte]
            by_cases hyS : expandPred σ T y <;> simp [hyS] <;> ring
          rw [Finset.sum_congr rfl hpoint, ← Finset.mul_sum]
          have hIH := ih U'.card hcard' U' V' σ τ' rfl hV'U' hσ'_mem hσ'_inv hτ'_mem hτ'_inv hV'_fix h_disj'
          have hcnt : matchCount U V τ = matchCount U' V' τ' := by
            unfold matchCount
            rw [hE.1, Finset.card_insert_of_notMem hE.2, Finset.card_insert_of_notMem hyV]
            omega
          rw [hcnt]
          calc 2 * ∑ T ∈ (orbitReps U' σ).powerset, matchWeight U' V' τ' (expandPred σ T)
              ≤ 2 * ((2 : ℝ) ^ (orbitReps U' σ).card * (3 / 4 : ℝ) ^ matchCount U' V' τ') :=
                mul_le_mul_of_nonneg_left hIH (by norm_num)
            _ = (2 : ℝ) ^ (orbitReps U' σ).card * 2 * (3 / 4 : ℝ) ^ matchCount U' V' τ' := by ring
        -- Case 3: σ x ≠ x ∧ τ x = x
        · by_cases hC3 : ∃ x ∈ U, σ x ≠ x ∧ τ x = x
          · rcases hC3 with ⟨x, hxU, hσx_ne, hτx⟩
            set y := σ x
            have hyU : y ∈ U := hσ_mem x hxU
            have hσy : σ y = x := hσ_inv x hxU
            have hxy : x ≠ y := Ne.symm hσx_ne
            set U' := (U.erase x).erase y
            have hcard' : U'.card < m := by
              have h1 : (U.erase x).card < U.card := Finset.card_erase_lt_of_mem hxU
              have h2 : U'.card ≤ (U.erase x).card := Finset.card_erase_le
              omega
            have hσ'_mem : ∀ u ∈ U', σ u ∈ U' := by
              intro u hu
              rcases Finset.mem_erase.mp hu with ⟨huy, hu1⟩
              rcases Finset.mem_erase.mp hu1 with ⟨hux, huU⟩
              refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hσ_mem u huU⟩⟩
              · intro h; apply hux; have := congr_arg σ h; rwa [hσ_inv u huU, hσy] at this
              · intro h; apply huy; have := congr_arg σ h; rwa [hσ_inv u huU] at this
            have hσ'_inv : ∀ u ∈ U', σ (σ u) = u :=
              fun u hu => hσ_inv u (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu))
            have ⟨hR_eq, hrR⟩ := orbitReps_erase_pair hxU hyU rfl hσy
            have hagree : ∀ (T : Finset ℕ), ∀ u ∈ U',
                expandPred σ (insert (min x y) T) u ↔ expandPred σ T u := by
              intro T u hu
              rcases Finset.mem_erase.mp hu with ⟨huy, hu1⟩
              rcases Finset.mem_erase.mp hu1 with ⟨hux, huU⟩
              apply expandPred_insert_eq_of_ne hσ_inv huU
              · by_cases h : x ≤ y
                · rwa [min_eq_left h]
                · rwa [min_eq_right (Nat.le_of_not_le h)]
              · by_cases h : x ≤ y
                · rwa [min_eq_left h]
                · rw [min_eq_right (Nat.le_of_not_le h), hσy]; exact hux
            -- Subcase 3a: τ y = y
            by_cases hτy : τ y = y
            · set V' := (V.erase x).erase y
              have hV'U' : V' ⊆ U' := Finset.erase_subset_erase y (Finset.erase_subset_erase x hVU)
              have hτ'_mem : ∀ u ∈ U', τ u ∈ U' := by
                intro u hu
                rcases Finset.mem_erase.mp hu with ⟨huy, hu1⟩
                rcases Finset.mem_erase.mp hu1 with ⟨hux, huU⟩
                refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hτ_mem u huU⟩⟩
                · intro h; apply huy; have := congr_arg τ h; rwa [hτ_inv u huU, hτy] at this
                · intro h; apply hux; have := congr_arg τ h; rwa [hτ_inv u huU, hτx] at this
              have hτ'_inv : ∀ u ∈ U', τ (τ u) = u :=
                fun u hu => hτ_inv u (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu))
              have hV'_fix : ∀ u ∈ V', τ u = u :=
                fun u hu => hV_fix u (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu))
              have h_disj' : ∀ u ∈ U', σ u ≠ u → τ u ≠ σ u :=
                fun u hu => h_disj u (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu))
              have hE : edgeSet U τ = edgeSet U' τ := by
                ext u
                simp only [edgeSet, Finset.mem_filter, U', Finset.mem_erase]
                constructor
                · rintro ⟨huU, hlt⟩
                  refine ⟨⟨?_, ?_, huU⟩, hlt⟩
                  · intro h; subst h; omega
                  · intro h; subst h; omega
                · rintro ⟨⟨_, _, huU⟩, hlt⟩
                  exact ⟨huU, hlt⟩
              rw [hR_eq, sum_powerset_insert hrR, Finset.card_insert_of_notMem hrR, pow_succ]
              have hpoint : ∀ T ∈ (orbitReps U' σ).powerset,
                  matchWeight U V τ (expandPred σ T) +
                    matchWeight U V τ (expandPred σ (insert (min x y) T)) =
                  ((if x ∈ V then (1 / 2 : ℝ) else 1) + (if y ∈ V then (1 / 2 : ℝ) else 1)) *
                    matchWeight U' V' τ (expandPred σ T) := by
                intro T hT
                have hrT : min x y ∉ T := fun h => hrR (Finset.mem_powerset.mp hT h)
                have hVprod : ∏ u ∈ V', (if expandPred σ (insert (min x y) T) u then (1 / 2 : ℝ) else 1) =
                    ∏ u ∈ V', (if expandPred σ T u then (1 / 2 : ℝ) else 1) :=
                  Finset.prod_congr rfl fun u hu => by simp [hagree T u (hV'U' hu)]
                have hEprod : ∏ u ∈ edgeSet U' τ,
                      (if expandPred σ (insert (min x y) T) u ∧ expandPred σ (insert (min x y) T) (τ u)
                        then (0 : ℝ) else 1) =
                    ∏ u ∈ edgeSet U' τ,
                      (if expandPred σ T u ∧ expandPred σ T (τ u) then (0 : ℝ) else 1) := by
                  refine Finset.prod_congr rfl fun u hu => ?_
                  have huU' : u ∈ U' := (Finset.mem_filter.mp hu).1
                  simp [hagree T u huU', hagree T (τ u) (hτ'_mem u huU')]
                have hy_erase : (y ∈ V.erase x) ↔ (y ∈ V) := by
                  simp [Finset.mem_erase, Ne.symm hxy]
                have hmw : ∀ S : ℕ → Prop,
                    (∏ u ∈ V, if S u then (1 / 2 : ℝ) else 1) =
                    ((if x ∈ V then if S x then (1 / 2 : ℝ) else 1 else 1) *
                      (if y ∈ V then if S y then (1 / 2 : ℝ) else 1 else 1)) *
                    (∏ u ∈ V', if S u then (1 / 2 : ℝ) else 1) := by
                  intro S
                  rw [prod_mark_erase V x S, prod_mark_erase (V.erase x) y S]
                  simp only [hy_erase, V']
                  ring
                unfold matchWeight
                rw [hE, hmw (expandPred σ T), hmw (expandPred σ (insert (min x y) T)),
                    hVprod, hEprod]
                have hflip := pair_flip_sum hxy (rfl : σ x = y) hσy hrT
                  (fun p q => (if x ∈ V then if p then (1 / 2 : ℝ) else 1 else 1) *
                    (if y ∈ V then if q then (1 / 2 : ℝ) else 1 else 1))
                have hflip' : ((if x ∈ V then if expandPred σ T x then (1 / 2 : ℝ) else 1 else 1) *
                      (if y ∈ V then if expandPred σ T y then (1 / 2 : ℝ) else 1 else 1)) +
                    ((if x ∈ V then if expandPred σ (insert (min x y) T) x then (1 / 2 : ℝ) else 1 else 1) *
                      (if y ∈ V then if expandPred σ (insert (min x y) T) y then (1 / 2 : ℝ) else 1 else 1)) =
                    (if x ∈ V then (1 / 2 : ℝ) else 1) + (if y ∈ V then (1 / 2 : ℝ) else 1) := by
                  rw [hflip]
                  by_cases hxV : x ∈ V <;> by_cases hyV : y ∈ V <;> simp [hxV, hyV]
                calc _ = (((if x ∈ V then if expandPred σ T x then (1 / 2 : ℝ) else 1 else 1) *
                        (if y ∈ V then if expandPred σ T y then (1 / 2 : ℝ) else 1 else 1)) +
                      ((if x ∈ V then if expandPred σ (insert (min x y) T) x then (1 / 2 : ℝ) else 1 else 1) *
                        (if y ∈ V then if expandPred σ (insert (min x y) T) y then (1 / 2 : ℝ) else 1 else 1))) *
                      ((∏ u ∈ V', if expandPred σ T u then (1 / 2 : ℝ) else 1) *
                        (∏ u ∈ edgeSet U' τ, if expandPred σ T u ∧ expandPred σ T (τ u) then (0 : ℝ) else 1)) := by
                      ring
                  _ = _ := by rw [hflip']
              rw [Finset.sum_congr rfl hpoint, ← Finset.mul_sum]
              have hIH := ih U'.card hcard' U' V' σ τ rfl hV'U' hσ'_mem hσ'_inv hτ'_mem hτ'_inv hV'_fix h_disj'
              have hcnt : matchCount U V τ = matchCount U' V' τ +
                  (if x ∈ V then 1 else 0) + (if y ∈ V then 1 else 0) := by
                unfold matchCount
                have hy_erase : (y ∈ V.erase x) ↔ (y ∈ V) := by
                  simp [Finset.mem_erase, Ne.symm hxy]
                rw [hE, card_erase_add_ite V x, card_erase_add_ite (V.erase x) y]
                simp only [hy_erase, V']
                omega
              rw [hcnt]
              have hfac_nonneg : 0 ≤ (if x ∈ V then (1 / 2 : ℝ) else 1) + (if y ∈ V then (1 / 2 : ℝ) else 1) := by
                split_ifs <;> norm_num
              have hfac_le : (if x ∈ V then (1 / 2 : ℝ) else 1) + (if y ∈ V then (1 / 2 : ℝ) else 1) ≤
                  2 * (3 / 4 : ℝ) ^ ((if x ∈ V then 1 else 0) + (if y ∈ V then 1 else 0)) := by
                by_cases hxV : x ∈ V <;> by_cases hyV : y ∈ V <;> simp [hxV, hyV] <;> norm_num
              calc ((if x ∈ V then (1 / 2 : ℝ) else 1) + (if y ∈ V then (1 / 2 : ℝ) else 1)) *
                    ∑ T ∈ (orbitReps U' σ).powerset, matchWeight U' V' τ (expandPred σ T)
                  ≤ ((if x ∈ V then (1 / 2 : ℝ) else 1) + (if y ∈ V then (1 / 2 : ℝ) else 1)) *
                    ((2 : ℝ) ^ (orbitReps U' σ).card * (3 / 4 : ℝ) ^ matchCount U' V' τ) :=
                    mul_le_mul_of_nonneg_left hIH hfac_nonneg
                _ ≤ (2 * (3 / 4 : ℝ) ^ ((if x ∈ V then 1 else 0) + (if y ∈ V then 1 else 0))) *
                    ((2 : ℝ) ^ (orbitReps U' σ).card * (3 / 4 : ℝ) ^ matchCount U' V' τ) :=
                    mul_le_mul_of_nonneg_right hfac_le
                      (mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg (by norm_num) _))
                _ = (2 : ℝ) ^ (orbitReps U' σ).card * 2 *
                    (3 / 4 : ℝ) ^ (matchCount U' V' τ + (if x ∈ V then 1 else 0) + (if y ∈ V then 1 else 0)) := by
                    rw [show matchCount U' V' τ + (if x ∈ V then 1 else 0) + (if y ∈ V then 1 else 0) =
                        matchCount U' V' τ + ((if x ∈ V then 1 else 0) + (if y ∈ V then 1 else 0)) by omega,
                        pow_add]
                    ring
            -- Subcase 3b: τ y ≠ y
            · set z := τ y
              have hzU : z ∈ U := hτ_mem y hyU
              have hτz : τ z = y := hτ_inv y hyU
              have hyz : y ≠ z := Ne.symm hτy
              have hzx : z ≠ x := by
                have hσy_ne : σ y ≠ y := by rwa [hσy]
                have := h_disj y hyU hσy_ne
                rwa [hσy] at this
              have hzU' : z ∈ U' :=
                Finset.mem_erase.mpr ⟨Ne.symm hyz, Finset.mem_erase.mpr ⟨hzx, hzU⟩⟩
              have hyV : y ∉ V := fun h => hτy (hV_fix y h)
              have hzV : z ∉ V := fun h => hyz (hV_fix z h ▸ hτz.symm)
              set V' := insert z (V.erase x)
              set τ' : ℕ → ℕ := fun u => if u = z then z else τ u
              have hzVx : z ∉ V.erase x := fun h => hzV (Finset.mem_of_mem_erase h)
              have hV'U' : V' ⊆ U' := by
                intro u hu
                rcases Finset.mem_insert.mp hu with rfl | huVx
                · exact hzU'
                · rcases Finset.mem_erase.mp huVx with ⟨hux, huV⟩
                  exact Finset.mem_erase.mpr ⟨fun h => hyV (h ▸ huV),
                    Finset.mem_erase.mpr ⟨hux, hVU huV⟩⟩
              have hτ'_mem : ∀ u ∈ U', τ' u ∈ U' := by
                intro u hu
                simp only [τ']
                split_ifs with huz
                · exact huz ▸ hzU'
                · rcases Finset.mem_erase.mp hu with ⟨huy, hu1⟩
                  rcases Finset.mem_erase.mp hu1 with ⟨hux, huU⟩
                  refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hτ_mem u huU⟩⟩
                  · intro h; apply huz; have := congr_arg τ h; rwa [hτ_inv u huU] at this
                  · intro h; apply hux; have := congr_arg τ h; rwa [hτ_inv u huU, hτx] at this
              have hτ'_inv : ∀ u ∈ U', τ' (τ' u) = u := by
                intro u hu
                by_cases huz : u = z
                · subst huz; simp [τ']
                · have hτuz : τ u ≠ z := by
                    intro h
                    have huU := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu)
                    have : u = y := by
                      have := congr_arg τ h; rwa [hτ_inv u huU, hτz] at this
                    exact (Finset.mem_erase.mp hu).1 this
                  simp [τ', huz, hτuz, hτ_inv u (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu))]
              have hV'_fix : ∀ u ∈ V', τ' u = u := by
                intro u hu
                rcases Finset.mem_insert.mp hu with rfl | huVx
                · simp [τ']
                · have huz : u ≠ z := fun h => hzVx (h ▸ huVx)
                  simp [τ', huz, hV_fix u (Finset.mem_of_mem_erase huVx)]
              have h_disj' : ∀ u ∈ U', σ u ≠ u → τ' u ≠ σ u := by
                intro u hu hne
                by_cases huz : u = z
                · simp only [τ', huz, ↓reduceIte]
                  rw [huz] at hne
                  exact Ne.symm hne
                · simp only [τ', huz, ↓reduceIte]
                  exact h_disj u (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu)) hne
              have hE : edgeSet U τ = insert (min y z) (edgeSet U' τ') ∧
                  min y z ∉ edgeSet U' τ' := by
                constructor
                · ext u
                  simp only [edgeSet, Finset.mem_filter, Finset.mem_insert, U', Finset.mem_erase, τ']
                  constructor
                  · rintro ⟨huU, hlt⟩
                    by_cases hux : u = x
                    · exfalso; subst hux; omega
                    · by_cases huy : u = y
                      · subst huy; left; exact (min_eq_left (le_of_lt hlt)).symm
                      · by_cases huz : u = z
                        · subst huz
                          have : z < y := by rwa [hτz] at hlt
                          left; exact (min_eq_right (le_of_lt this)).symm
                        · right; exact ⟨⟨huy, hux, huU⟩, by simpa [huz] using hlt⟩
                  · rintro (rfl | ⟨⟨huy, hux, huU⟩, hlt⟩)
                    · by_cases hle : y ≤ z
                      · rw [min_eq_left hle]; exact ⟨hyU, by omega⟩
                      · rw [min_eq_right (Nat.le_of_not_le hle)]; exact ⟨hzU, by omega⟩
                    · by_cases huz : u = z
                      · exfalso; simp [huz] at hlt
                      · exact ⟨huU, by simpa [huz] using hlt⟩
                · simp only [edgeSet, Finset.mem_filter, U', Finset.mem_erase, τ']
                  intro h
                  by_cases hle : y ≤ z
                  · rw [min_eq_left hle] at h; exact h.1.1 rfl
                  · rw [min_eq_right (Nat.le_of_not_le hle)] at h; simp at h
              rw [hR_eq, sum_powerset_insert hrR, Finset.card_insert_of_notMem hrR, pow_succ]
              have hpoint : ∀ T ∈ (orbitReps U' σ).powerset,
                  matchWeight U V τ (expandPred σ T) +
                    matchWeight U V τ (expandPred σ (insert (min x y) T)) ≤
                  (if x ∈ V then (3 / 2 : ℝ) else 2) * matchWeight U' V' τ' (expandPred σ T) := by
                intro T hT
                have hrT : min x y ∉ T := fun h => hrR (Finset.mem_powerset.mp hT h)
                have hVxU' : V.erase x ⊆ U' := by
                  intro u hu
                  rcases Finset.mem_erase.mp hu with ⟨hux, huV⟩
                  exact Finset.mem_erase.mpr ⟨fun h => hyV (h ▸ huV),
                    Finset.mem_erase.mpr ⟨hux, hVU huV⟩⟩
                have hVprod : ∏ u ∈ V.erase x, (if expandPred σ (insert (min x y) T) u then (1 / 2 : ℝ) else 1) =
                    ∏ u ∈ V.erase x, (if expandPred σ T u then (1 / 2 : ℝ) else 1) :=
                  Finset.prod_congr rfl fun u hu => by simp [hagree T u (hVxU' hu)]
                have hEprod1 : ∏ u ∈ edgeSet U' τ',
                      (if expandPred σ T u ∧ expandPred σ T (τ u) then (0 : ℝ) else 1) =
                    ∏ u ∈ edgeSet U' τ',
                      (if expandPred σ T u ∧ expandPred σ T (τ' u) then (0 : ℝ) else 1) := by
                  refine Finset.prod_congr rfl fun u hu => ?_
                  have huz : u ≠ z := by intro h; subst h; simp [edgeSet, τ'] at hu
                  simp [τ', huz]
                have hEprod2 : ∏ u ∈ edgeSet U' τ',
                      (if expandPred σ (insert (min x y) T) u ∧ expandPred σ (insert (min x y) T) (τ u)
                        then (0 : ℝ) else 1) =
                    ∏ u ∈ edgeSet U' τ',
                      (if expandPred σ T u ∧ expandPred σ T (τ' u) then (0 : ℝ) else 1) := by
                  refine Finset.prod_congr rfl fun u hu => ?_
                  have huU' : u ∈ U' := (Finset.mem_filter.mp hu).1
                  have huz : u ≠ z := by intro h; subst h; simp [edgeSet, τ'] at hu
                  have hτeq : τ u = τ' u := by simp [τ', huz]
                  rw [hτeq]
                  simp [hagree T u huU', hagree T (τ' u) (hτ'_mem u huU')]
                have hz_eq : expandPred σ (insert (min x y) T) z ↔ expandPred σ T z := hagree T z hzU'
                set rest : ℝ := (∏ u ∈ V.erase x, if expandPred σ T u then (1 / 2 : ℝ) else 1) *
                  (∏ u ∈ edgeSet U' τ', if expandPred σ T u ∧ expandPred σ T (τ' u) then (0 : ℝ) else 1)
                have hrest_nonneg : 0 ≤ rest :=
                  mul_nonneg (prod_mark_nonneg _ _) (prod_edge_nonneg _ _ _)
                have hflip := pair_flip_sum hxy (rfl : σ x = y) hσy hrT
                  (fun p q => (if x ∈ V then if p then (1 / 2 : ℝ) else 1 else 1) *
                    (if q ∧ expandPred σ T z then (0 : ℝ) else 1))
                have hlhs : matchWeight U V τ (expandPred σ T) +
                    matchWeight U V τ (expandPred σ (insert (min x y) T)) =
                    (((if x ∈ V then (1 / 2 : ℝ) else 1) * 1) +
                      (1 * (if expandPred σ T z then (0 : ℝ) else 1))) * rest := by
                  unfold matchWeight
                  rw [hE.1, Finset.prod_insert hE.2, Finset.prod_insert hE.2,
                      edge_factor_min (rfl : τ y = z) hτz (expandPred σ T),
                      edge_factor_min (rfl : τ y = z) hτz (expandPred σ (insert (min x y) T)),
                      prod_mark_erase V x (expandPred σ T),
                      prod_mark_erase V x (expandPred σ (insert (min x y) T)),
                      hVprod, hEprod1, hEprod2, propext hz_eq]
                  have hflip' : ((if x ∈ V then if expandPred σ T x then (1 / 2 : ℝ) else 1 else 1) *
                        (if expandPred σ T y ∧ expandPred σ T z then (0 : ℝ) else 1)) +
                      ((if x ∈ V then if expandPred σ (insert (min x y) T) x then (1 / 2 : ℝ) else 1 else 1) *
                        (if expandPred σ (insert (min x y) T) y ∧ expandPred σ T z then (0 : ℝ) else 1)) =
                      ((if x ∈ V then (1 / 2 : ℝ) else 1) * 1) +
                        (1 * (if expandPred σ T z then (0 : ℝ) else 1)) := by
                    rw [hflip]
                    by_cases hxV : x ∈ V <;> by_cases hzS : expandPred σ T z <;> simp [hxV, hzS]
                  calc _ = (((if x ∈ V then if expandPred σ T x then (1 / 2 : ℝ) else 1 else 1) *
                          (if expandPred σ T y ∧ expandPred σ T z then (0 : ℝ) else 1)) +
                        ((if x ∈ V then if expandPred σ (insert (min x y) T) x then (1 / 2 : ℝ) else 1 else 1) *
                          (if expandPred σ (insert (min x y) T) y ∧ expandPred σ T z then (0 : ℝ) else 1))) *
                        rest := by ring
                    _ = _ := by rw [hflip']
                have hrhs : (if x ∈ V then (3 / 2 : ℝ) else 2) * matchWeight U' V' τ' (expandPred σ T) =
                    ((if x ∈ V then (3 / 2 : ℝ) else 2) *
                      (if expandPred σ T z then (1 / 2 : ℝ) else 1)) * rest := by
                  unfold matchWeight
                  rw [Finset.prod_insert hzVx]
                  ring
                rw [hlhs, hrhs]
                apply mul_le_mul_of_nonneg_right _ hrest_nonneg
                by_cases hxV : x ∈ V <;> by_cases hzS : expandPred σ T z <;> simp [hxV, hzS] <;> norm_num
              have hsum_le : ∑ T ∈ (orbitReps U' σ).powerset,
                    (matchWeight U V τ (expandPred σ T) +
                      matchWeight U V τ (expandPred σ (insert (min x y) T))) ≤
                  (if x ∈ V then (3 / 2 : ℝ) else 2) *
                    ∑ T ∈ (orbitReps U' σ).powerset, matchWeight U' V' τ' (expandPred σ T) := by
                rw [Finset.mul_sum]
                exact Finset.sum_le_sum hpoint
              have hIH := ih U'.card hcard' U' V' σ τ' rfl hV'U' hσ'_mem hσ'_inv hτ'_mem hτ'_inv hV'_fix h_disj'
              have hcnt : matchCount U V τ = matchCount U' V' τ' + if x ∈ V then 1 else 0 := by
                unfold matchCount
                rw [hE.1, Finset.card_insert_of_notMem hE.2, Finset.card_insert_of_notMem hzVx,
                    card_erase_add_ite V x]
                omega
              rw [hcnt]
              have hfac_nonneg : 0 ≤ (if x ∈ V then (3 / 2 : ℝ) else 2) := by split_ifs <;> norm_num
              calc _ ≤ (if x ∈ V then (3 / 2 : ℝ) else 2) *
                    ∑ T ∈ (orbitReps U' σ).powerset, matchWeight U' V' τ' (expandPred σ T) := hsum_le
                _ ≤ (if x ∈ V then (3 / 2 : ℝ) else 2) *
                    ((2 : ℝ) ^ (orbitReps U' σ).card * (3 / 4 : ℝ) ^ matchCount U' V' τ') :=
                    mul_le_mul_of_nonneg_left hIH hfac_nonneg
                _ = (2 : ℝ) ^ (orbitReps U' σ).card * 2 *
                    (3 / 4 : ℝ) ^ (matchCount U' V' τ' + if x ∈ V then 1 else 0) := by
                    by_cases hxV : x ∈ V <;> simp [hxV, pow_succ] <;> ring
          -- Case 4: ∀ u ∈ U, σ u ≠ u ∧ τ u ≠ u
          · have hall : ∀ u ∈ U, σ u ≠ u ∧ τ u ≠ u := by
              intro u hu
              refine ⟨?_, ?_⟩
              · intro hσu
                by_cases hτu : τ u = u
                · exact hC1 ⟨u, hu, hσu, hτu⟩
                · exact hC2 ⟨u, hu, hσu, hτu⟩
              · intro hτu
                by_cases hσu : σ u = u
                · exact hC1 ⟨u, hu, hσu, hτu⟩
                · exact hC3 ⟨u, hu, hσu, hτu⟩
            have hVempty : V = ∅ := by
              ext u
              simp only [Finset.notMem_empty, iff_false]
              intro huV
              exact (hall u (hVU huV)).2 (hV_fix u huV)
            rcases hUne with ⟨x, hxU⟩
            set y := σ x
            set z₁ := τ x
            set z₂ := τ y
            have hyU : y ∈ U := hσ_mem x hxU
            have hz₁U : z₁ ∈ U := hτ_mem x hxU
            have hz₂U : z₂ ∈ U := hτ_mem y hyU
            have hσy : σ y = x := hσ_inv x hxU
            have hτz₁ : τ z₁ = x := hτ_inv x hxU
            have hτz₂ : τ z₂ = y := hτ_inv y hyU
            have hxy : x ≠ y := Ne.symm (hall x hxU).1
            have hxz₁ : x ≠ z₁ := Ne.symm (hall x hxU).2
            have hyz₂ : y ≠ z₂ := Ne.symm (hall y hyU).2
            have hyz₁ : y ≠ z₁ := Ne.symm (h_disj x hxU (hall x hxU).1)
            have hxz₂ : x ≠ z₂ := by
              have := h_disj y hyU (hall y hyU).1
              rw [hσy] at this
              exact Ne.symm this
            have hz₁z₂ : z₁ ≠ z₂ := by
              intro h
              apply hxy
              have := congr_arg τ h
              rwa [hτz₁, hτz₂] at this
            set U' := (U.erase x).erase y
            set V' : Finset ℕ := {z₁, z₂}
            set τ' : ℕ → ℕ := fun u => if u = z₁ ∨ u = z₂ then u else τ u
            have hcard' : U'.card < m := by
              have h1 : (U.erase x).card < U.card := Finset.card_erase_lt_of_mem hxU
              have h2 : U'.card ≤ (U.erase x).card := Finset.card_erase_le
              omega
            have hz₁U' : z₁ ∈ U' :=
              Finset.mem_erase.mpr ⟨Ne.symm hyz₁, Finset.mem_erase.mpr ⟨Ne.symm hxz₁, hz₁U⟩⟩
            have hz₂U' : z₂ ∈ U' :=
              Finset.mem_erase.mpr ⟨Ne.symm hyz₂, Finset.mem_erase.mpr ⟨Ne.symm hxz₂, hz₂U⟩⟩
            have hV'U' : V' ⊆ U' := by
              intro u hu
              simp only [V', Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl <;> assumption
            have hσ'_mem : ∀ u ∈ U', σ u ∈ U' := by
              intro u hu
              rcases Finset.mem_erase.mp hu with ⟨huy, hu1⟩
              rcases Finset.mem_erase.mp hu1 with ⟨hux, huU⟩
              refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hσ_mem u huU⟩⟩
              · intro h; apply hux; have := congr_arg σ h; rwa [hσ_inv u huU, hσy] at this
              · intro h; apply huy; have := congr_arg σ h; rwa [hσ_inv u huU] at this
            have hσ'_inv : ∀ u ∈ U', σ (σ u) = u :=
              fun u hu => hσ_inv u (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu))
            have hτ'_mem : ∀ u ∈ U', τ' u ∈ U' := by
              intro u hu
              simp only [τ']
              split_ifs with h12
              · exact hu
              · push Not at h12
                rcases Finset.mem_erase.mp hu with ⟨_, hu1⟩
                rcases Finset.mem_erase.mp hu1 with ⟨_, huU⟩
                refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hτ_mem u huU⟩⟩
                · intro h; apply h12.2; have := congr_arg τ h; rwa [hτ_inv u huU] at this
                · intro h; apply h12.1; have := congr_arg τ h; rwa [hτ_inv u huU] at this
            have hτ'_inv : ∀ u ∈ U', τ' (τ' u) = u := by
              intro u hu
              by_cases h12 : u = z₁ ∨ u = z₂
              · simp [τ', h12]
              · have hτu12 : ¬ (τ u = z₁ ∨ τ u = z₂) := by
                  intro h
                  have huU := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu)
                  rcases h with h | h
                  · have : u = x := by have := congr_arg τ h; rwa [hτ_inv u huU, hτz₁] at this
                    exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hu)).1 this
                  · have : u = y := by have := congr_arg τ h; rwa [hτ_inv u huU, hτz₂] at this
                    exact (Finset.mem_erase.mp hu).1 this
                simp [τ', h12, hτu12, hτ_inv u (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu))]
            have hV'_fix : ∀ u ∈ V', τ' u = u := by
              intro u hu
              simp only [V', Finset.mem_insert, Finset.mem_singleton] at hu
              simp [τ', hu]
            have h_disj' : ∀ u ∈ U', σ u ≠ u → τ' u ≠ σ u := by
              intro u hu hne
              simp only [τ']
              split_ifs with h12
              · exact Ne.symm hne
              · exact h_disj u (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu)) hne
            set m₁ := min x z₁
            set m₂ := min y z₂
            have hm₁m₂ : m₁ ≠ m₂ := by
              dsimp only [m₁, m₂]
              by_cases h1 : x ≤ z₁ <;> by_cases h2 : y ≤ z₂
              · rw [min_eq_left h1, min_eq_left h2]; exact hxy
              · rw [min_eq_left h1, min_eq_right (Nat.le_of_not_le h2)]; exact hxz₂
              · rw [min_eq_right (Nat.le_of_not_le h1), min_eq_left h2]; exact Ne.symm hyz₁
              · rw [min_eq_right (Nat.le_of_not_le h1), min_eq_right (Nat.le_of_not_le h2)]; exact hz₁z₂
            have hE : edgeSet U τ = insert m₁ (insert m₂ (edgeSet U' τ')) ∧
                m₁ ∉ insert m₂ (edgeSet U' τ') ∧ m₂ ∉ edgeSet U' τ' := by
              have hm₁_not : m₁ ∉ edgeSet U' τ' := by
                simp only [edgeSet, Finset.mem_filter, U', Finset.mem_erase, τ', m₁]
                intro h
                by_cases hle : x ≤ z₁
                · rw [min_eq_left hle] at h; exact h.1.2.1 rfl
                · rw [min_eq_right (Nat.le_of_not_le hle)] at h; simp at h
              have hm₂_not : m₂ ∉ edgeSet U' τ' := by
                simp only [edgeSet, Finset.mem_filter, U', Finset.mem_erase, τ', m₂]
                intro h
                by_cases hle : y ≤ z₂
                · rw [min_eq_left hle] at h; exact h.1.1 rfl
                · rw [min_eq_right (Nat.le_of_not_le hle)] at h; simp at h
              refine ⟨?_, by simp [Finset.mem_insert, hm₁m₂, hm₁_not], hm₂_not⟩
              ext u
              simp only [edgeSet, Finset.mem_filter, Finset.mem_insert, U', Finset.mem_erase, τ']
              constructor
              · rintro ⟨huU, hlt⟩
                by_cases hux : u = x
                · subst hux; left; exact (min_eq_left (le_of_lt hlt)).symm
                · by_cases huz₁ : u = z₁
                  · subst huz₁
                    have : z₁ < x := by rwa [hτz₁] at hlt
                    left; exact (min_eq_right (le_of_lt this)).symm
                  · by_cases huy : u = y
                    · subst huy; right; left; exact (min_eq_left (le_of_lt hlt)).symm
                    · by_cases huz₂ : u = z₂
                      · subst huz₂
                        have : z₂ < y := by rwa [hτz₂] at hlt
                        right; left; exact (min_eq_right (le_of_lt this)).symm
                      · right; right; exact ⟨⟨huy, hux, huU⟩, by simpa [huz₁, huz₂] using hlt⟩
              · rintro (rfl | rfl | ⟨⟨huy, hux, huU⟩, hlt⟩)
                · by_cases hle : x ≤ z₁
                  · simp only [m₁, min_eq_left hle]; exact ⟨hxU, by omega⟩
                  · simp only [m₁, min_eq_right (Nat.le_of_not_le hle)]; exact ⟨hz₁U, by omega⟩
                · by_cases hle : y ≤ z₂
                  · simp only [m₂, min_eq_left hle]; exact ⟨hyU, by omega⟩
                  · simp only [m₂, min_eq_right (Nat.le_of_not_le hle)]; exact ⟨hz₂U, by omega⟩
                · by_cases h12 : u = z₁ ∨ u = z₂
                  · exfalso; simp [h12] at hlt
                  · exact ⟨huU, by simpa [h12] using hlt⟩
            have ⟨hR_eq, hrR⟩ := orbitReps_erase_pair hxU hyU rfl hσy
            have hagree : ∀ (T : Finset ℕ), ∀ u ∈ U',
                expandPred σ (insert (min x y) T) u ↔ expandPred σ T u := by
              intro T u hu
              rcases Finset.mem_erase.mp hu with ⟨huy, hu1⟩
              rcases Finset.mem_erase.mp hu1 with ⟨hux, huU⟩
              apply expandPred_insert_eq_of_ne hσ_inv huU
              · by_cases h : x ≤ y
                · rwa [min_eq_left h]
                · rwa [min_eq_right (Nat.le_of_not_le h)]
              · by_cases h : x ≤ y
                · rwa [min_eq_left h]
                · rw [min_eq_right (Nat.le_of_not_le h), hσy]; exact hux
            rw [hR_eq, sum_powerset_insert hrR, Finset.card_insert_of_notMem hrR, pow_succ]
            have hpoint : ∀ T ∈ (orbitReps U' σ).powerset,
                matchWeight U V τ (expandPred σ T) +
                  matchWeight U V τ (expandPred σ (insert (min x y) T)) ≤
                2 * matchWeight U' V' τ' (expandPred σ T) := by
              intro T hT
              have hrT : min x y ∉ T := fun h => hrR (Finset.mem_powerset.mp hT h)
              have hEprod1 : ∏ u ∈ edgeSet U' τ',
                    (if expandPred σ T u ∧ expandPred σ T (τ u) then (0 : ℝ) else 1) =
                  ∏ u ∈ edgeSet U' τ',
                    (if expandPred σ T u ∧ expandPred σ T (τ' u) then (0 : ℝ) else 1) := by
                refine Finset.prod_congr rfl fun u hu => ?_
                have h12 : ¬ (u = z₁ ∨ u = z₂) := by
                  intro h; simp [edgeSet, τ', h] at hu
                simp [τ', h12]
              have hEprod2 : ∏ u ∈ edgeSet U' τ',
                    (if expandPred σ (insert (min x y) T) u ∧ expandPred σ (insert (min x y) T) (τ u)
                      then (0 : ℝ) else 1) =
                  ∏ u ∈ edgeSet U' τ',
                    (if expandPred σ T u ∧ expandPred σ T (τ' u) then (0 : ℝ) else 1) := by
                refine Finset.prod_congr rfl fun u hu => ?_
                have huU' : u ∈ U' := (Finset.mem_filter.mp hu).1
                have h12 : ¬ (u = z₁ ∨ u = z₂) := by
                  intro h; simp [edgeSet, τ', h] at hu
                have hτeq : τ u = τ' u := by simp [τ', h12]
                rw [hτeq]
                simp [hagree T u huU', hagree T (τ' u) (hτ'_mem u huU')]
              have hz₁_eq : expandPred σ (insert (min x y) T) z₁ ↔ expandPred σ T z₁ :=
                hagree T z₁ hz₁U'
              have hz₂_eq : expandPred σ (insert (min x y) T) z₂ ↔ expandPred σ T z₂ :=
                hagree T z₂ hz₂U'
              set rest : ℝ := ∏ u ∈ edgeSet U' τ',
                if expandPred σ T u ∧ expandPred σ T (τ' u) then (0 : ℝ) else 1
              have hrest_nonneg : 0 ≤ rest := prod_edge_nonneg _ _ _
              have hflip := pair_flip_sum hxy (rfl : σ x = y) hσy hrT
                (fun p q => (if p ∧ expandPred σ T z₁ then (0 : ℝ) else 1) *
                  (if q ∧ expandPred σ T z₂ then (0 : ℝ) else 1))
              have hlhs : matchWeight U V τ (expandPred σ T) +
                  matchWeight U V τ (expandPred σ (insert (min x y) T)) =
                  ((if expandPred σ T z₁ then (0 : ℝ) else 1) +
                    (if expandPred σ T z₂ then (0 : ℝ) else 1)) * rest := by
                unfold matchWeight
                simp only [hVempty, Finset.prod_empty, one_mul]
                rw [hE.1, Finset.prod_insert hE.2.1, Finset.prod_insert hE.2.2,
                    Finset.prod_insert hE.2.1, Finset.prod_insert hE.2.2,
                    edge_factor_min (rfl : τ x = z₁) hτz₁ (expandPred σ T),
                    edge_factor_min (rfl : τ y = z₂) hτz₂ (expandPred σ T),
                    edge_factor_min (rfl : τ x = z₁) hτz₁ (expandPred σ (insert (min x y) T)),
                    edge_factor_min (rfl : τ y = z₂) hτz₂ (expandPred σ (insert (min x y) T)),
                    hEprod1, hEprod2, propext hz₁_eq, propext hz₂_eq]
                have hflip' : ((if expandPred σ T x ∧ expandPred σ T z₁ then (0 : ℝ) else 1) *
                      (if expandPred σ T y ∧ expandPred σ T z₂ then (0 : ℝ) else 1)) +
                    ((if expandPred σ (insert (min x y) T) x ∧ expandPred σ T z₁ then (0 : ℝ) else 1) *
                      (if expandPred σ (insert (min x y) T) y ∧ expandPred σ T z₂ then (0 : ℝ) else 1)) =
                    (if expandPred σ T z₁ then (0 : ℝ) else 1) +
                      (if expandPred σ T z₂ then (0 : ℝ) else 1) := by
                  rw [hflip]
                  by_cases h1 : expandPred σ T z₁ <;> by_cases h2 : expandPred σ T z₂ <;>
                    simp [h1, h2]
                calc _ = (((if expandPred σ T x ∧ expandPred σ T z₁ then (0 : ℝ) else 1) *
                        (if expandPred σ T y ∧ expandPred σ T z₂ then (0 : ℝ) else 1)) +
                      ((if expandPred σ (insert (min x y) T) x ∧ expandPred σ T z₁ then (0 : ℝ) else 1) *
                        (if expandPred σ (insert (min x y) T) y ∧ expandPred σ T z₂ then (0 : ℝ) else 1))) *
                      rest := by ring
                  _ = _ := by rw [hflip']
              have hrhs : 2 * matchWeight U' V' τ' (expandPred σ T) =
                  (2 * ((if expandPred σ T z₁ then (1 / 2 : ℝ) else 1) *
                    (if expandPred σ T z₂ then (1 / 2 : ℝ) else 1))) * rest := by
                unfold matchWeight
                have hV'prod : ∏ u ∈ V', (if expandPred σ T u then (1 / 2 : ℝ) else 1) =
                    (if expandPred σ T z₁ then (1 / 2 : ℝ) else 1) *
                      (if expandPred σ T z₂ then (1 / 2 : ℝ) else 1) := by
                  simp [V', Finset.prod_pair hz₁z₂]
                rw [hV'prod]
                ring
              rw [hlhs, hrhs]
              apply mul_le_mul_of_nonneg_right _ hrest_nonneg
              by_cases h1 : expandPred σ T z₁ <;> by_cases h2 : expandPred σ T z₂ <;>
                simp only [h1, h2, ↓reduceIte] <;> norm_num
            have hsum_le : ∑ T ∈ (orbitReps U' σ).powerset,
                  (matchWeight U V τ (expandPred σ T) +
                    matchWeight U V τ (expandPred σ (insert (min x y) T))) ≤
                2 * ∑ T ∈ (orbitReps U' σ).powerset, matchWeight U' V' τ' (expandPred σ T) := by
              rw [Finset.mul_sum]
              exact Finset.sum_le_sum hpoint
            have hIH := ih U'.card hcard' U' V' σ τ' rfl hV'U' hσ'_mem hσ'_inv hτ'_mem hτ'_inv hV'_fix h_disj'
            have hcnt : matchCount U V τ = matchCount U' V' τ' := by
              unfold matchCount
              rw [hVempty, Finset.card_empty, hE.1, Finset.card_insert_of_notMem hE.2.1,
                  Finset.card_insert_of_notMem hE.2.2]
              have hV'card : V'.card = 2 := Finset.card_pair hz₁z₂
              rw [hV'card]
              omega
            rw [hcnt]
            calc _ ≤ 2 * ∑ T ∈ (orbitReps U' σ).powerset, matchWeight U' V' τ' (expandPred σ T) := hsum_le
              _ ≤ 2 * ((2 : ℝ) ^ (orbitReps U' σ).card * (3 / 4 : ℝ) ^ matchCount U' V' τ') :=
                  mul_le_mul_of_nonneg_left hIH (by norm_num)
              _ = (2 : ℝ) ^ (orbitReps U' σ).card * 2 * (3 / 4 : ℝ) ^ matchCount U' V' τ' := by ring

private lemma matching_expectation_bound {U V : Finset ℕ} {σ τ : ℕ → ℕ}
    (hVU : V ⊆ U)
    (hσ_mem : ∀ x ∈ U, σ x ∈ U) (hσ_inv : ∀ x ∈ U, σ (σ x) = x)
    (hτ_mem : ∀ x ∈ U, τ x ∈ U) (hτ_inv : ∀ x ∈ U, τ (τ x) = x)
    (hV_fix : ∀ x ∈ V, τ x = x)
    (h_disj : ∀ x ∈ U, σ x ≠ x → τ x ≠ σ x) :
    ∑ T ∈ (orbitReps U σ).powerset, matchWeight U V τ (expandPred σ T) ≤
      (2 : ℝ) ^ (orbitReps U σ).card * (3 / 4 : ℝ) ^ matchCount U V τ :=
  matching_expectation_bound_aux U.card U V σ τ rfl hVU hσ_mem hσ_inv hτ_mem hτ_inv hV_fix h_disj

/-! ### Part 4: Witness extension step and main basis construction -/

private lemma tsum_finset_sum_comm {α : Type*} [DecidableEq α] (s : Finset α)
    (f : α → ℕ → ℝ) (hf : ∀ a ∈ s, Summable (f a)) :
    ∑ a ∈ s, ∑' k : ℕ, f a k = ∑' k : ℕ, ∑ a ∈ s, f a k := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa : Summable (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ x ∈ s, Summable (f x) := fun x hx => hf x (Finset.mem_insert_of_mem hx)
    have hsum : Summable (fun k => ∑ x ∈ s, f x k) :=
      summable_sum hfs
    rw [Finset.sum_insert ha, ih hfs, ← Summable.tsum_add hfa hsum]
    refine tsum_congr fun k => ?_
    rw [Finset.sum_insert ha]

private lemma exists_mem_gt_of_repr_log {A : Set ℕ} {c : ℝ} {N₀ : ℕ}
    (hc : (Real.log (4 / 3))⁻¹ < c)
    (hrep : ∀ n ≥ N₀, c * Real.log n < ncard_add_repr A 2 n) (B : ℕ) :
    ∃ a ∈ A, B < a := by
  have hlog43 : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  have hc_pos : 0 < c := lt_trans (inv_pos.mpr hlog43) hc
  set n := max N₀ (2 * B + 2)
  have hn2 : 2 ≤ n := le_trans (by omega) (le_max_right N₀ (2 * B + 2))
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hpos : (0 : ℝ) < (ncard_add_repr A 2 n : ℝ) :=
    lt_trans (mul_pos hc_pos hlogn) (hrep n (le_max_left _ _))
  have hcard_pos : 0 < (reprFinset A n).card := by
    rw [← ncard_add_repr_eq_card_reprFinset]
    exact_mod_cast hpos
  rcases Finset.card_pos.mp hcard_pos with ⟨x, hx⟩
  simp only [reprFinset, Finset.mem_filter, Finset.mem_Icc] at hx
  exact ⟨n - x, hx.2.2.1, by omega⟩

private lemma prod_mark_eq_half_pow (V : Finset ℕ) (S : ℕ → Prop) :
    (∏ x ∈ V, if S x then (1 / 2 : ℝ) else 1) = (1 / 2 : ℝ) ^ (V.filter S).card := by
  induction V using Finset.induction_on with
  | empty => simp
  | @insert a V ha ih =>
    rw [Finset.prod_insert ha, Finset.filter_insert]
    by_cases hSa : S a
    · simp only [hSa, ↓reduceIte]
      have ha' : a ∉ V.filter S := fun h => ha (Finset.mem_filter.mp h).1
      rw [Finset.card_insert_of_notMem ha', pow_succ', ih]
    · simp only [hSa, ↓reduceIte, one_mul, ih]

/-- Elements forced out in the witness step for `b` and `w = b + ce`. -/
private noncomputable def witnessFOut (P : Finset ℕ) (b w : ℕ) : Finset ℕ :=
  (P.erase b).image (fun u => w - u) ∪ if 2 ∣ w then {w / 2} else ∅

/-- Unforced elements in `A ∩ [W, w]` for the witness step. -/
private noncomputable def witnessU (A : Set ℕ) (W : ℕ) (P : Finset ℕ) (b ce : ℕ) : Finset ℕ :=
  ((Finset.Icc W (b + ce)).filter (· ∈ A)) \ insert ce (witnessFOut P b (b + ce))

/-- Matching involution `u ↦ w - u` on `U`. -/
private noncomputable def witnessSigma (U : Finset ℕ) (w : ℕ) (u : ℕ) : ℕ :=
  if w - u ∈ U then w - u else u

/-- Representatives of the matching involution for the witness step. -/
private noncomputable def witnessR (A : Set ℕ) (W : ℕ) (P : Finset ℕ) (b ce : ℕ) : Finset ℕ :=
  orbitReps (witnessU A W P b ce) (witnessSigma (witnessU A W P b ce) (b + ce))

/-- Random extension `S(T) ⊆ A ∩ [W, b + ce]` determined by `T ⊆ witnessR`. -/
private noncomputable def witnessS (A : Set ℕ) (W : ℕ) (P : Finset ℕ) (b ce : ℕ)
    (T : Finset ℕ) : Finset ℕ :=
  insert ce ((witnessU A W P b ce).filter
    (fun u => expandPred (witnessSigma (witnessU A W P b ce) (b + ce)) T u))

private lemma witness_regime1 {A : Set ℕ} {W : ℕ} {P : Finset ℕ}
    (hP : ∀ x ∈ P, x ∈ A ∧ x < W) {b ce : ℕ} (hb : b ∈ P) (hceA : ce ∈ A)
    (hce_4W : 4 * W < ce) (n : ℕ) (hn2 : 2 * n < b + ce) :
    ∑ T ∈ (witnessR A W P b ce).powerset,
        failProb A (b + ce + 1) (P ∪ witnessS A W P b ce T) n =
      (2 : ℝ) ^ (witnessR A W P b ce).card * failProb A W P n := by
  have hbW : b < W := (hP b hb).2
  have hPlt : ∀ x ∈ P, x < W := fun x hx => (hP x hx).2
  have hU_sub : ∀ u ∈ witnessU A W P b ce, u ∈ A ∧ W ≤ u ∧ u ≤ b + ce := by
    intro u hu
    have hu1 := (Finset.mem_sdiff.mp hu).1
    simp only [Finset.mem_filter, Finset.mem_Icc] at hu1
    exact ⟨hu1.2, hu1.1.1, hu1.1.2⟩
  have hS_props : ∀ T : Finset ℕ, ∀ x ∈ witnessS A W P b ce T, x ∈ A ∧ W ≤ x ∧ x ≤ b + ce := by
    intro T x hx
    rcases Finset.mem_insert.mp hx with rfl | hxU
    · exact ⟨hceA, by omega, by omega⟩
    · exact hU_sub x (Finset.mem_filter.mp hxU).1
  have hP'_agree : ∀ T : Finset ℕ, ∀ x < W, x ∈ P ∪ witnessS A W P b ce T ↔ x ∈ P := by
    intro T x hx
    simp only [Finset.mem_union]
    constructor
    · rintro (hxP | hxS)
      · exact hxP
      · exfalso; have := (hS_props T x hxS).2.1; omega
    · exact Or.inl
  by_cases hnW : n < W
  · have hcongr : ∀ T ∈ (witnessR A W P b ce).powerset,
        failProb A (b + ce + 1) (P ∪ witnessS A W P b ce T) n = failProb A W P n := by
      intro T _
      rw [failProb_of_lt (by omega : n < b + ce + 1), failProb_of_lt hnW]
      have hrep_iff : isRep (P ∪ witnessS A W P b ce T) n ↔ isRep P n := by
        constructor
        · rintro ⟨x, hx, y, hy, hxy⟩
          exact ⟨x, (hP'_agree T x (by omega)).mp hx, y, (hP'_agree T y (by omega)).mp hy, hxy⟩
        · rintro ⟨x, hx, y, hy, hxy⟩
          exact ⟨x, Finset.mem_union_left _ hx, y, Finset.mem_union_left _ hy, hxy⟩
      exact ite_congr (propext hrep_iff) (fun _ => rfl) (fun _ => rfl)
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]
    simp
  · have hWn : W ≤ n := Nat.le_of_not_lt hnW
    set An : Finset ℕ := (Finset.Ico W (n + 1)).filter (· ∈ A)
    have hAn_sub_R : An ⊆ witnessR A W P b ce := by
      intro x hx
      simp only [An, Finset.mem_filter, Finset.mem_Ico] at hx
      rcases hx with ⟨⟨hWx, hxn⟩, hxA⟩
      have hx_not_ce : x ≠ ce := by omega
      have hx_not_Fout : x ∉ witnessFOut P b (b + ce) := by
        simp only [witnessFOut, Finset.mem_union, Finset.mem_image]
        rintro (⟨u, hu, hux⟩ | hdiv)
        · have huW : u < W := hPlt u (Finset.mem_of_mem_erase hu)
          omega
        · split_ifs at hdiv with h2w
          · simp only [Finset.mem_singleton] at hdiv; omega
          · exact absurd hdiv (Finset.notMem_empty _)
      have hxU : x ∈ witnessU A W P b ce := by
        refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨hWx, by omega⟩, hxA⟩
        · simp only [Finset.mem_insert]
          rintro (rfl | hF)
          · exact hx_not_ce rfl
          · exact hx_not_Fout hF
      have hx_le_σ : x ≤ witnessSigma (witnessU A W P b ce) (b + ce) x := by
        unfold witnessSigma
        split_ifs <;> omega
      exact Finset.mem_filter.mpr ⟨hxU, hx_le_σ⟩
    have hcongr : ∀ T ∈ (witnessR A W P b ce).powerset,
        failProb A (b + ce + 1) (P ∪ witnessS A W P b ce T) n =
          failProb A (n + 1) (P ∪ (T ∩ An)) n := by
      intro T _
      rw [failProb_of_lt (by omega : n < b + ce + 1), failProb_of_lt (by omega : n < n + 1)]
      have hmem_le : ∀ u ≤ n, u ∈ P ∪ witnessS A W P b ce T ↔ u ∈ P ∪ (T ∩ An) := by
        intro u hun
        by_cases huW : u < W
        · rw [hP'_agree T u huW]
          simp only [Finset.mem_union, Finset.mem_inter, An, Finset.mem_filter, Finset.mem_Ico]
          constructor
          · exact Or.inl
          · rintro (h | ⟨_, ⟨h1, _⟩, _⟩)
            · exact h
            · omega
        · have hWu : W ≤ u := Nat.le_of_not_lt huW
          have huP : u ∉ P := fun h => absurd (hPlt u h) (not_lt.mpr hWu)
          simp only [Finset.mem_union, huP, false_or]
          by_cases huA : u ∈ A
          · have huAn : u ∈ An := by
              simp only [An, Finset.mem_filter, Finset.mem_Ico]
              exact ⟨⟨hWu, by omega⟩, huA⟩
            have huR : u ∈ witnessR A W P b ce := hAn_sub_R huAn
            rcases Finset.mem_filter.mp huR with ⟨huU, hu_le_σ⟩
            have hu_ne_ce : u ≠ ce := by omega
            unfold witnessS
            rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_inter]
            simp only [hu_ne_ce, false_or, huU, true_and, huAn, and_true, expandPred,
              hu_le_σ, not_true_eq_false, false_and, or_false]
          · have huS : u ∉ witnessS A W P b ce T := fun h => huA (hS_props T u h).1
            have huAn : u ∉ An := fun h => huA (Finset.mem_filter.mp h).2
            simp [huS, huAn]
      have hrep_iff : isRep (P ∪ witnessS A W P b ce T) n ↔ isRep (P ∪ (T ∩ An)) n := by
        constructor <;> rintro ⟨x, hx, y, hy, hxy⟩
        · exact ⟨x, (hmem_le x (by omega)).mp hx, y, (hmem_le y (by omega)).mp hy, hxy⟩
        · exact ⟨x, (hmem_le x (by omega)).mpr hx, y, (hmem_le y (by omega)).mpr hy, hxy⟩
      exact ite_congr (propext hrep_iff) (fun _ => rfl) (fun _ => rfl)
    rw [Finset.sum_congr rfl hcongr,
        sum_powerset_inter_of_subset hAn_sub_R (fun Q => failProb A (n + 1) (P ∪ Q) n)]
    have hmart := sum_powerset_failProb (A := A) W P hPlt (n + 1 - W) n
    rw [show W + (n + 1 - W) = n + 1 by omega] at hmart
    change (2 : ℝ) ^ (witnessR A W P b ce \ An).card *
        ∑ Q ∈ An.powerset, failProb A (n + 1) (P ∪ Q) n = _
    rw [hmart, ← mul_assoc, ← pow_add, Finset.card_sdiff_add_card_eq_card hAn_sub_R]

private lemma witness_regime2 {A : Set ℕ} {c : ℝ} {N₀ : ℕ}
    (hN₀ : 1 ≤ N₀) (hrep : ∀ n ≥ N₀, c * Real.log n < ncard_add_repr A 2 n)
    {W : ℕ} {P : Finset ℕ} (hP : ∀ x ∈ P, x ∈ A ∧ x < W)
    {b ce : ℕ} (n : ℕ) (hnN₀ : N₀ ≤ n) (hnw : n ≠ b + ce) :
    ∑ T ∈ (witnessR A W P b ce).powerset,
        failProb A (b + ce + 1) (P ∪ witnessS A W P b ce T) n ≤
      (2 : ℝ) ^ (witnessR A W P b ce).card *
        ((4 / 3 : ℝ) ^ (4 * W + 4) * (n : ℝ) ^ (-(c * Real.log (4 / 3)))) := by
  set w := b + ce
  set U := witnessU A W P b ce
  set σ := witnessSigma U w
  have hPlt : ∀ x ∈ P, x < W := fun x hx => (hP x hx).2
  have hU_sub : ∀ u ∈ U, u ∈ A ∧ W ≤ u ∧ u ≤ w := by
    intro u hu
    have hu1 := (Finset.mem_sdiff.mp hu).1
    simp only [Finset.mem_filter, Finset.mem_Icc] at hu1
    exact ⟨hu1.2, hu1.1.1, hu1.1.2⟩
  have hσ_mem : ∀ u ∈ U, σ u ∈ U := by
    intro u hu; dsimp only [σ, witnessSigma]; split_ifs with h
    · exact h
    · exact hu
  have hσ_inv : ∀ u ∈ U, σ (σ u) = u := by
    intro u hu
    by_cases h : w - u ∈ U
    · have h1 : σ u = w - u := by simp [σ, witnessSigma, h]
      have hu_le : u ≤ w := (hU_sub u hu).2.2
      have hsub : w - (w - u) = u := by omega
      rw [h1]
      simp [σ, witnessSigma, hsub, hu]
    · simp [σ, witnessSigma, h]
  set V_mark : Finset ℕ := U.filter (fun x => 2 * x = n ∨ (w < n - x ∧ n - x ∈ A))
  set τ : ℕ → ℕ := fun u => if u ∈ U ∧ n - u ∈ U ∧ u ≤ n ∧ n - u ≠ u then n - u else u
  have hVU : V_mark ⊆ U := Finset.filter_subset _ U
  have hτ_mem : ∀ u ∈ U, τ u ∈ U := by
    intro u hu; dsimp only [τ]; split_ifs with h
    · exact h.2.1
    · exact hu
  have hτ_inv : ∀ u ∈ U, τ (τ u) = u := by
    intro u hu
    by_cases h : u ∈ U ∧ n - u ∈ U ∧ u ≤ n ∧ n - u ≠ u
    · have h1 : τ u = n - u := by simp [τ, h]
      have hsub : n - (n - u) = u := by omega
      have h' : n - u ∈ U ∧ n - (n - u) ∈ U ∧ n - u ≤ n ∧ n - (n - u) ≠ n - u :=
        ⟨h.2.1, hsub.symm ▸ hu, by omega, by omega⟩
      rw [h1]
      dsimp only [τ]
      split_ifs
      exact hsub
    · simp [τ, h]
  have hV_fix : ∀ u ∈ V_mark, τ u = u := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨_, hcond⟩
    dsimp only [τ]
    split_ifs with h
    · exfalso
      rcases hcond with h2 | ⟨hgt, _⟩
      · omega
      · have := (hU_sub (n - u) h.2.1).2.2; omega
    · rfl
  have h_disj : ∀ u ∈ U, σ u ≠ u → τ u ≠ σ u := by
    intro u hu hσne hEq
    have hτne : τ u ≠ u := by rwa [hEq]
    have hσ_if : w - u ∈ U := by
      by_contra hnot; apply hσne; simp [σ, witnessSigma, hnot]
    have hτ_if : u ∈ U ∧ n - u ∈ U ∧ u ≤ n ∧ n - u ≠ u := by
      by_contra hnot; apply hτne; simp [τ, hnot]
    have hσval : σ u = w - u := by simp [σ, witnessSigma, hσ_if]
    have hτval : τ u = n - u := by simp [τ, hτ_if]
    rw [hσval, hτval] at hEq
    have hu_le_w : u ≤ w := (hU_sub u hu).2.2
    exact hnw (by omega)
  set k_fut : ℕ := md A (w + 1) n + m2 A (w + 1) n
  have hpoint : ∀ T : Finset ℕ,
      failProb A (w + 1) (P ∪ witnessS A W P b ce T) n ≤
      (3 / 4 : ℝ) ^ k_fut * matchWeight U V_mark τ (expandPred σ T) := by
    intro T
    by_cases hrepT : isRep (P ∪ witnessS A W P b ce T) n
    · simp only [failProb, hrepT, ↓reduceIte]
      exact mul_nonneg (pow_nonneg (by norm_num) _) (matchWeight_nonneg U V_mark τ _)
    · have hEprod : (∏ x ∈ edgeSet U τ,
          if expandPred σ T x ∧ expandPred σ T (τ x) then (0 : ℝ) else 1) = 1 := by
        refine Finset.prod_eq_one fun x hx => ?_
        rcases Finset.mem_filter.mp hx with ⟨hxU, hxlt⟩
        have hτne : τ x ≠ x := by omega
        have hτcond : x ∈ U ∧ n - x ∈ U ∧ x ≤ n ∧ n - x ≠ x := by
          by_contra hnot; apply hτne; simp [τ, hnot]
        have hτval : τ x = n - x := by simp [τ, hτcond]
        have hnotboth : ¬ (expandPred σ T x ∧ expandPred σ T (τ x)) := by
          rintro ⟨h1, h2⟩
          apply hrepT
          refine ⟨x, Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hxU, h1⟩)),
            τ x, Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hτ_mem x hxU, h2⟩)), ?_⟩
          rw [hτval]; omega
        simp [hnotboth]
      have hVcard : (V_mark.filter (expandPred σ T)).card ≤
          m1 A (w + 1) (P ∪ witnessS A W P b ce T) n := by
        unfold m1
        refine Finset.card_le_card_of_injOn (fun x => n - x) ?_ ?_
        · intro x hx
          simp only [Finset.mem_coe, Finset.mem_filter] at hx
          rcases hx with ⟨hxV, hxEx⟩
          rcases Finset.mem_filter.mp hxV with ⟨hxU, hcond⟩
          have hxPS : x ∈ P ∪ witnessS A W P b ce T :=
            Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hxU, hxEx⟩))
          have hnot2 : 2 * x ≠ n := fun h2 => hrepT ⟨x, hxPS, x, hxPS, by omega⟩
          have hfut : w < n - x ∧ n - x ∈ A := by
            rcases hcond with h2 | hfut
            · exact absurd h2 hnot2
            · exact hfut
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
          have hsub_eq : n - (n - x) = x := by omega
          exact ⟨⟨by omega, Nat.sub_le n x⟩, hfut.2, hsub_eq.symm ▸ hxPS⟩
        · intro x₁ hx₁ x₂ hx₂ heq
          dsimp only at heq
          simp only [Finset.mem_coe, Finset.mem_filter] at hx₁ hx₂
          have hx₁_le : x₁ ≤ n := by
            rcases (Finset.mem_filter.mp hx₁.1).2 with h2 | ⟨hgt, _⟩ <;> omega
          have hx₂_le : x₂ ≤ n := by
            rcases (Finset.mem_filter.mp hx₂.1).2 with h2 | ⟨hgt, _⟩ <;> omega
          omega
      have h1 : (1 / 2 : ℝ) ^ m1 A (w + 1) (P ∪ witnessS A W P b ce T) n ≤
          ∏ x ∈ V_mark, if expandPred σ T x then (1 / 2 : ℝ) else 1 := by
        rw [prod_mark_eq_half_pow]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hVcard
      have h2 : (1 / 2 : ℝ) ^ md A (w + 1) n * (3 / 4 : ℝ) ^ m2 A (w + 1) n ≤
          (3 / 4 : ℝ) ^ k_fut := by
        dsimp only [k_fut]
        rw [pow_add]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (pow_nonneg (by norm_num) _)
      unfold failProb matchWeight
      simp only [hrepT, ↓reduceIte]
      rw [hEprod, mul_one, pow_add, mul_assoc]
      calc (1 / 2 : ℝ) ^ m1 A (w + 1) (P ∪ witnessS A W P b ce T) n *
            ((1 / 2 : ℝ) ^ md A (w + 1) n * (3 / 4 : ℝ) ^ m2 A (w + 1) n)
          ≤ (∏ x ∈ V_mark, if expandPred σ T x then (1 / 2 : ℝ) else 1) *
            (3 / 4 : ℝ) ^ k_fut :=
            mul_le_mul h1 h2
              (mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg (by norm_num) _))
              (prod_mark_nonneg V_mark _)
        _ = (3 / 4 : ℝ) ^ k_fut *
            (∏ x ∈ V_mark, if expandPred σ T x then (1 / 2 : ℝ) else 1) := mul_comm _ _
  have hcount_le : (reprFinset A n).card ≤ k_fut + matchCount U V_mark τ + (4 * W + 4) := by
    set F_out := witnessFOut P b w
    set D : Finset ℕ := Finset.range W ∪ insert ce F_out
    set D_bad : Finset ℕ := D ∪ D.image (fun z => n - z)
    have hP_card : P.card ≤ W := by
      have hsub : P ⊆ Finset.range W := fun x hx => Finset.mem_range.mpr (hPlt x hx)
      simpa [Finset.card_range] using Finset.card_le_card hsub
    have hFout_card : F_out.card ≤ W + 1 := by
      calc F_out.card
          ≤ ((P.erase b).image (fun u => w - u)).card +
            (if 2 ∣ w then ({w / 2} : Finset ℕ) else ∅).card := Finset.card_union_le _ _
        _ ≤ (P.erase b).card + 1 := by
            have h1 := Finset.card_image_le (s := P.erase b) (f := fun u => w - u)
            have h2 : (if 2 ∣ w then ({w / 2} : Finset ℕ) else ∅).card ≤ 1 := by
              split_ifs <;> simp
            omega
        _ ≤ W + 1 := by
            have := Finset.card_erase_le (s := P) (a := b); omega
    have hD_card : D.card ≤ 2 * W + 2 := by
      calc D.card ≤ (Finset.range W).card + (insert ce F_out).card := Finset.card_union_le _ _
        _ ≤ W + (F_out.card + 1) := by
            rw [Finset.card_range]
            have := Finset.card_insert_le ce F_out
            omega
        _ ≤ 2 * W + 2 := by omega
    have hDbad_card : D_bad.card ≤ 4 * W + 4 := by
      calc D_bad.card ≤ D.card + (D.image (fun z => n - z)).card := Finset.card_union_le _ _
        _ ≤ D.card + D.card := by have := Finset.card_image_le (s := D) (f := fun z => n - z); omega
        _ ≤ 4 * W + 4 := by omega
    set diagSet : Finset ℕ := if 2 ∣ n ∧ w + 1 ≤ n / 2 ∧ n / 2 ∈ A then {n / 2} else ∅
    set futSet : Finset ℕ := (Finset.Icc (w + 1) n).filter (fun x => x ∈ A ∧ n - x ∈ A ∧ x < n - x)
    have hsub : reprFinset A n ⊆ D_bad ∪ diagSet ∪ futSet ∪ V_mark ∪ edgeSet U τ := by
      intro x hx
      simp only [reprFinset, Finset.mem_filter, Finset.mem_Icc] at hx
      rcases hx with ⟨⟨_, hxn⟩, hxA, hnxA, hle⟩
      by_cases hxbad : x ∈ D_bad
      · simp [Finset.mem_union, hxbad]
      · have hx_not_D : x ∉ D := fun h => hxbad (Finset.mem_union_left _ h)
        have hnx_not_D : n - x ∉ D := by
          intro h
          apply hxbad
          apply Finset.mem_union_right
          refine Finset.mem_image.mpr ⟨n - x, h, by omega⟩
        have hWx : W ≤ x := by
          by_contra hlt
          exact hx_not_D (Finset.mem_union_left _ (Finset.mem_range.mpr (by omega)))
        have hx_not_cF : x ∉ insert ce F_out := fun h => hx_not_D (Finset.mem_union_right _ h)
        have hnx_not_cF : n - x ∉ insert ce F_out := fun h => hnx_not_D (Finset.mem_union_right _ h)
        by_cases hxw : w < x
        · by_cases hlt : x < n - x
          · have hmem : x ∈ futSet := by
              simp only [futSet, Finset.mem_filter, Finset.mem_Icc]
              exact ⟨⟨by omega, hxn⟩, hxA, hnxA, hlt⟩
            simp [Finset.mem_union, hmem]
          · have h2n : 2 ∣ n := ⟨x, by omega⟩
            have hdiv : n / 2 = x := by omega
            have hcond : 2 ∣ n ∧ w + 1 ≤ n / 2 ∧ n / 2 ∈ A := ⟨h2n, by omega, hdiv.symm ▸ hxA⟩
            have hmem : x ∈ diagSet := by
              simp only [diagSet, hcond, and_self, ↓reduceIte, Finset.mem_singleton]
              omega
            simp [Finset.mem_union, hmem]
        · have hx_le_w : x ≤ w := Nat.le_of_not_lt hxw
          have hxU : x ∈ U := Finset.mem_sdiff.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hWx, hx_le_w⟩, hxA⟩, hx_not_cF⟩
          by_cases hnxw : w < n - x
          · have hmem : x ∈ V_mark := Finset.mem_filter.mpr ⟨hxU, Or.inr ⟨hnxw, hnxA⟩⟩
            simp [Finset.mem_union, hmem]
          · have hnx_le_w : n - x ≤ w := Nat.le_of_not_lt hnxw
            have hnxU : n - x ∈ U := Finset.mem_sdiff.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hnx_le_w⟩, hnxA⟩, hnx_not_cF⟩
            by_cases hlt : x < n - x
            · have hτx : τ x = n - x := by
                simp [τ, hxU, hnxU, hxn, show n - x ≠ x by omega]
              have hmem : x ∈ edgeSet U τ := Finset.mem_filter.mpr ⟨hxU, by rwa [hτx]⟩
              simp [Finset.mem_union, hmem]
            · have h2x : 2 * x = n := by omega
              have hmem : x ∈ V_mark := Finset.mem_filter.mpr ⟨hxU, Or.inl h2x⟩
              simp [Finset.mem_union, hmem]
    have hdiag_card : diagSet.card = md A (w + 1) n := by
      dsimp only [diagSet, md]
      split_ifs <;> simp
    have hfut_card : futSet.card = m2 A (w + 1) n := rfl
    have hc1 := Finset.card_le_card hsub
    have hc2 := Finset.card_union_le (D_bad ∪ diagSet ∪ futSet ∪ V_mark) (edgeSet U τ)
    have hc3 := Finset.card_union_le (D_bad ∪ diagSet ∪ futSet) V_mark
    have hc4 := Finset.card_union_le (D_bad ∪ diagSet) futSet
    have hc5 := Finset.card_union_le D_bad diagSet
    dsimp only [k_fut, matchCount]
    omega
  change ∑ T ∈ (orbitReps U σ).powerset, failProb A (w + 1) (P ∪ witnessS A W P b ce T) n ≤
    (2 : ℝ) ^ (orbitReps U σ).card *
      ((4 / 3 : ℝ) ^ (4 * W + 4) * (n : ℝ) ^ (-(c * Real.log (4 / 3))))
  calc ∑ T ∈ (orbitReps U σ).powerset, failProb A (w + 1) (P ∪ witnessS A W P b ce T) n
      ≤ ∑ T ∈ (orbitReps U σ).powerset, (3 / 4 : ℝ) ^ k_fut * matchWeight U V_mark τ (expandPred σ T) :=
        Finset.sum_le_sum fun T _ => hpoint T
    _ = (3 / 4 : ℝ) ^ k_fut * ∑ T ∈ (orbitReps U σ).powerset, matchWeight U V_mark τ (expandPred σ T) := by
        rw [← Finset.mul_sum]
    _ ≤ (3 / 4 : ℝ) ^ k_fut * ((2 : ℝ) ^ (orbitReps U σ).card * (3 / 4 : ℝ) ^ matchCount U V_mark τ) :=
        mul_le_mul_of_nonneg_left
          (matching_expectation_bound hVU hσ_mem hσ_inv hτ_mem hτ_inv hV_fix h_disj)
          (pow_nonneg (by norm_num) _)
    _ = (2 : ℝ) ^ (orbitReps U σ).card * (3 / 4 : ℝ) ^ (k_fut + matchCount U V_mark τ) := by
        rw [pow_add]; ring
    _ ≤ (2 : ℝ) ^ (orbitReps U σ).card * ((4 / 3 : ℝ) ^ (4 * W + 4) * (3 / 4 : ℝ) ^ (reprFinset A n).card) :=
        mul_le_mul_of_nonneg_left (three_quarters_pow_mul_shift hcount_le)
          (pow_nonneg (by norm_num) _)
    _ ≤ (2 : ℝ) ^ (orbitReps U σ).card * ((4 / 3 : ℝ) ^ (4 * W + 4) * (n : ℝ) ^ (-(c * Real.log (4 / 3)))) := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by norm_num) _)
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by norm_num) _)
        apply three_quarters_pow_le_rpow (by omega)
        rw [← ncard_add_repr_eq_card_reprFinset]
        exact hrep n hnN₀

private lemma witness_no_other_rep {A : Set ℕ} {W : ℕ} {P : Finset ℕ}
    (hP : ∀ x ∈ P, x ∈ A ∧ x < W) {b ce : ℕ} (hb : b ∈ P) (hceA : ce ∈ A)
    (hce_4W : 4 * W < ce) (T : Finset ℕ) :
    ∀ x ∈ P ∪ witnessS A W P b ce T, ∀ y ∈ P ∪ witnessS A W P b ce T,
      x ≠ b → y ≠ b → x + y ≠ b + ce := by
  have hbW : b < W := (hP b hb).2
  have hPlt : ∀ x ∈ P, x < W := fun x hx => (hP x hx).2
  have hU_sub : ∀ u ∈ witnessU A W P b ce, u ∈ A ∧ W ≤ u ∧ u ≤ b + ce := by
    intro u hu
    have hu1 := (Finset.mem_sdiff.mp hu).1
    simp only [Finset.mem_filter, Finset.mem_Icc] at hu1
    exact ⟨hu1.2, hu1.1.1, hu1.1.2⟩
  have hU_not_Fout : ∀ u ∈ witnessU A W P b ce, u ∉ witnessFOut P b (b + ce) := fun u hu hF =>
    (Finset.mem_sdiff.mp hu).2 (Finset.mem_insert_of_mem hF)
  have hU_ne_sub : ∀ u ∈ witnessU A W P b ce, b + ce - u ≠ u := by
    intro u hu heq
    have hu_le : u ≤ b + ce := (hU_sub u hu).2.2
    have h2w : 2 ∣ b + ce := ⟨u, by omega⟩
    have hdiv : (b + ce) / 2 = u := by omega
    apply hU_not_Fout u hu
    simp only [witnessFOut, Finset.mem_union, h2w, ↓reduceIte, Finset.mem_singleton]
    right; exact hdiv.symm
  have hS_ge : ∀ x ∈ witnessS A W P b ce T, W ≤ x := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxU
    · omega
    · exact (hU_sub x (Finset.mem_filter.mp hxU).1).2.1
  have hmain : ∀ u ∈ P ∪ witnessS A W P b ce T, ∀ v ∈ P ∪ witnessS A W P b ce T,
      u ≠ b → v ≠ b → u ≤ v → u + v ≠ b + ce := by
    intro u hu v hv hub hvb huv hadd
    by_cases huW : u < W
    · have huP : u ∈ P := by
        rcases Finset.mem_union.mp hu with h | h
        · exact h
        · exfalso; have := hS_ge u h; omega
      have huPb : u ∈ P.erase b := Finset.mem_erase.mpr ⟨hub, huP⟩
      have hv_eq : v = b + ce - u := by omega
      have hv_Fout : v ∈ witnessFOut P b (b + ce) := by
        simp only [witnessFOut, Finset.mem_union, Finset.mem_image]
        left; exact ⟨u, huPb, hv_eq.symm⟩
      have hvS : v ∈ witnessS A W P b ce T := by
        rcases Finset.mem_union.mp hv with hvP | hvS
        · exfalso; have := hPlt v hvP; omega
        · exact hvS
      rcases Finset.mem_insert.mp hvS with hv_ce | hvU
      · omega
      · exact hU_not_Fout v (Finset.mem_filter.mp hvU).1 hv_Fout
    · have huS : u ∈ witnessS A W P b ce T := by
        rcases Finset.mem_union.mp hu with huP | huS
        · exfalso; have := hPlt u huP; omega
        · exact huS
      have hvS : v ∈ witnessS A W P b ce T := by
        rcases Finset.mem_union.mp hv with hvP | hvS
        · exfalso; have := hPlt v hvP; omega
        · exact hvS
      rcases Finset.mem_insert.mp huS with rfl | huU
      · omega
      · rcases Finset.mem_insert.mp hvS with rfl | hvU
        · omega
        · rcases Finset.mem_filter.mp huU with ⟨huU', huEx⟩
          rcases Finset.mem_filter.mp hvU with ⟨hvU', hvEx⟩
          have hv_eq : b + ce - u = v := by omega
          have hu_eq : b + ce - v = u := by omega
          have hne : u ≠ v := fun h => hU_ne_sub u huU' (by omega)
          have hlt : u < v := lt_of_le_of_ne huv hne
          have hσu : witnessSigma (witnessU A W P b ce) (b + ce) u = v := by
            simp [witnessSigma, hv_eq, hvU']
          have hσv : witnessSigma (witnessU A W P b ce) (b + ce) v = u := by
            simp [witnessSigma, hu_eq, huU']
          have huT : u ∈ T := by
            unfold expandPred at huEx
            rw [hσu] at huEx
            rcases huEx with ⟨_, hmem⟩ | ⟨hnot, _⟩
            · exact hmem
            · exact absurd (le_of_lt hlt) hnot
          have huNotT : u ∉ T := by
            unfold expandPred at hvEx
            rw [hσv] at hvEx
            rcases hvEx with ⟨hle, _⟩ | ⟨_, hnotmem⟩
            · exact absurd hle (not_le.mpr hlt)
            · exact hnotmem
          exact huNotT huT
  intro x hx y hy hxb hyb hsum
  rcases le_total x y with hxy | hyx
  · exact hmain x hx y hy hxb hyb hxy hsum
  · exact hmain y hy x hx hyb hxb hyx (by omega)

private lemma exists_step_witness {A : Set ℕ} {c : ℝ} {N₀ N₁ : ℕ}
    (hc : (Real.log (4 / 3))⁻¹ < c) (hN₀ : 1 ≤ N₀) (hN₀₁ : N₀ ≤ N₁)
    (hrep : ∀ n ≥ N₀, c * Real.log n < ncard_add_repr A 2 n)
    {W : ℕ} {P : Finset ℕ} (hP : ∀ x ∈ P, x ∈ A ∧ x < W)
    (hPhi : ∑' k : ℕ, failProb A W P (N₁ + k) < 1)
    {b : ℕ} (hb : b ∈ P) :
    ∃ W' : ℕ, ∃ P' : Finset ℕ, W < W' ∧
      (∀ x ∈ P', x ∈ A ∧ x < W') ∧
      (∀ x < W, x ∈ P' ↔ x ∈ P) ∧
      (∑' k : ℕ, failProb A W' P' (N₁ + k) < 1) ∧
      ∃ w : ℕ, W ≤ w ∧ w < W' ∧
        ∀ x ∈ P', ∀ y ∈ P', x ≠ b → y ≠ b → x + y ≠ w := by
  have hbW : b < W := (hP b hb).2
  have hlog43_pos : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  have hα : 1 < c * Real.log (4 / 3) := by
    have := (inv_lt_iff_one_lt_mul₀' hlog43_pos).mp hc
    linarith
  have hrpow_sum : Summable (fun n : ℕ => (n : ℝ) ^ (-(c * Real.log (4 / 3)))) :=
    summable_rpow_neg hα
  have hδ : 0 < 1 - ∑' k : ℕ, failProb A W P (N₁ + k) := by linarith
  have hC_pos : 0 < (4 / 3 : ℝ) ^ (4 * W + 4) := pow_pos (by norm_num) _
  have htend := tendsto_tsum_tail hrpow_sum
  have hε : 0 < (1 - ∑' k : ℕ, failProb A W P (N₁ + k)) / (2 * (4 / 3 : ℝ) ^ (4 * W + 4)) :=
    div_pos hδ (by positivity)
  rcases (Metric.tendsto_atTop.mp htend) _ hε with ⟨M_raw, hM_raw⟩
  set M₀ := max N₁ M_raw
  have hM₀_tail : (4 / 3 : ℝ) ^ (4 * W + 4) *
      ∑' k : ℕ, ((k + M₀ : ℕ) : ℝ) ^ (-(c * Real.log (4 / 3))) <
      (1 - ∑' k : ℕ, failProb A W P (N₁ + k)) / 2 := by
    have hdist := hM_raw M₀ (le_max_right N₁ M_raw)
    rw [Real.dist_eq, sub_zero] at hdist
    have hnonneg : 0 ≤ ∑' k : ℕ, ((k + M₀ : ℕ) : ℝ) ^ (-(c * Real.log (4 / 3))) :=
      tsum_nonneg fun k => Real.rpow_nonneg (Nat.cast_nonneg _) _
    rw [abs_of_nonneg hnonneg] at hdist
    have h1 := mul_lt_mul_of_pos_left hdist hC_pos
    have h2 : (4 / 3 : ℝ) ^ (4 * W + 4) *
        ((1 - ∑' k : ℕ, failProb A W P (N₁ + k)) / (2 * (4 / 3 : ℝ) ^ (4 * W + 4))) =
        (1 - ∑' k : ℕ, failProb A W P (N₁ + k)) / 2 := by field_simp
    linarith
  rcases exists_mem_gt_of_repr_log hc hrep (max (2 * M₀) (4 * W)) with ⟨ce, hceA, hce_gt⟩
  have hce_2M₀ : 2 * M₀ < ce := lt_of_le_of_lt (le_max_left _ _) hce_gt
  have hce_4W : 4 * W < ce := lt_of_le_of_lt (le_max_right _ _) hce_gt
  set M := (b + ce + 1) / 2
  have hM_ge_M₀ : M₀ ≤ M := by omega
  have hN₁_le_M : N₁ ≤ M := le_trans (le_max_left N₁ M_raw) hM_ge_M₀
  have hS_props : ∀ T : Finset ℕ, ∀ x ∈ witnessS A W P b ce T, x ∈ A ∧ W ≤ x ∧ x ≤ b + ce := by
    intro T x hx
    rcases Finset.mem_insert.mp hx with rfl | hxU
    · exact ⟨hceA, by omega, by omega⟩
    · have hu1 := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxU).1).1
      simp only [Finset.mem_filter, Finset.mem_Icc] at hu1
      exact ⟨hu1.2, hu1.1.1, hu1.1.2⟩
  have hP'_sub : ∀ T : Finset ℕ, ∀ x ∈ P ∪ witnessS A W P b ce T, x ∈ A ∧ x < b + ce + 1 := by
    intro T x hx
    rcases Finset.mem_union.mp hx with hxP | hxS
    · exact ⟨(hP x hxP).1, by have := (hP x hxP).2; omega⟩
    · have := hS_props T x hxS; exact ⟨this.1, by omega⟩
  have hP'_agree : ∀ T : Finset ℕ, ∀ x < W, x ∈ P ∪ witnessS A W P b ce T ↔ x ∈ P := by
    intro T x hx
    simp only [Finset.mem_union]
    constructor
    · rintro (hxP | hxS)
      · exact hxP
      · exfalso; have := (hS_props T x hxS).2.1; omega
    · exact Or.inl
  have hw_isRep : ∀ T : Finset ℕ, isRep (P ∪ witnessS A W P b ce T) (b + ce) := fun T =>
    ⟨b, Finset.mem_union_left _ hb, ce, Finset.mem_union_right _ (Finset.mem_insert_self _ _), rfl⟩
  have hsum_T : ∀ T : Finset ℕ,
      Summable (fun k : ℕ => failProb A (b + ce + 1) (P ∪ witnessS A W P b ce T) (N₁ + k)) := by
    intro T
    simpa [add_comm] using (summable_nat_add_iff N₁).mpr
      (summable_failProb hc hN₀ hrep (b + ce + 1) (P ∪ witnessS A W P b ce T))
  let F : ℕ → ℝ := fun k => ∑ T ∈ (witnessR A W P b ce).powerset,
      failProb A (b + ce + 1) (P ∪ witnessS A W P b ce T) (N₁ + k)
  have hsum_all : Summable F := summable_sum fun T _ => hsum_T T
  have hsum_WP : Summable (fun k : ℕ => failProb A W P (N₁ + k)) := by
    simpa [add_comm] using (summable_nat_add_iff N₁).mpr (summable_failProb hc hN₀ hrep W P)
  have htail_sum : Summable (fun k : ℕ => ((k + M : ℕ) : ℝ) ^ (-(c * Real.log (4 / 3)))) :=
    (summable_nat_add_iff M).mpr hrpow_sum
  have htail_M0_sum : Summable (fun k : ℕ => ((k + M₀ : ℕ) : ℝ) ^ (-(c * Real.log (4 / 3)))) :=
    (summable_nat_add_iff M₀).mpr hrpow_sum
  have hpart1 : ∑ k ∈ Finset.range (M - N₁), F k ≤
      (2 : ℝ) ^ (witnessR A W P b ce).card * ∑' k : ℕ, failProb A W P (N₁ + k) := by
    have heq1 : ∀ k ∈ Finset.range (M - N₁),
        F k = (2 : ℝ) ^ (witnessR A W P b ce).card * failProb A W P (N₁ + k) := by
      intro k hk
      have hklt : k < M - N₁ := Finset.mem_range.mp hk
      exact witness_regime1 hP hb hceA hce_4W (N₁ + k) (by omega)
    rw [Finset.sum_congr rfl heq1, ← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by norm_num) _)
    exact hsum_WP.sum_le_tsum (Finset.range (M - N₁)) (fun k _ => failProb_nonneg A W P (N₁ + k))
  have hpart2 : ∑' k : ℕ, F (k + (M - N₁)) ≤
      (2 : ℝ) ^ (witnessR A W P b ce).card *
        ((4 / 3 : ℝ) ^ (4 * W + 4) *
          ∑' k : ℕ, ((k + M : ℕ) : ℝ) ^ (-(c * Real.log (4 / 3)))) := by
    rw [← tsum_mul_left, ← tsum_mul_left]
    have hsL : Summable (fun k : ℕ => F (k + (M - N₁))) :=
      (summable_nat_add_iff (M - N₁)).mpr hsum_all
    have hsR : Summable (fun k : ℕ => (2 : ℝ) ^ (witnessR A W P b ce).card *
        ((4 / 3 : ℝ) ^ (4 * W + 4) * ((k + M : ℕ) : ℝ) ^ (-(c * Real.log (4 / 3))))) :=
      (htail_sum.mul_left _).mul_left _
    refine hsL.tsum_le_tsum (fun k => ?_) hsR
    dsimp only [F]
    have hidx : N₁ + (k + (M - N₁)) = k + M := by omega
    rw [hidx]
    by_cases hkw : k + M = b + ce
    · have hzero : ∀ T ∈ (witnessR A W P b ce).powerset,
          failProb A (b + ce + 1) (P ∪ witnessS A W P b ce T) (k + M) = 0 := by
        intro T _
        rw [hkw]
        simp [failProb, hw_isRep T]
      rw [Finset.sum_eq_zero hzero]
      exact mul_nonneg (pow_nonneg (by norm_num) _)
        (mul_nonneg (le_of_lt hC_pos) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    · exact witness_regime2 hN₀ hrep hP (k + M) (by omega) hkw
  have htail_mono : ∑' k : ℕ, ((k + M : ℕ) : ℝ) ^ (-(c * Real.log (4 / 3))) ≤
      ∑' k : ℕ, ((k + M₀ : ℕ) : ℝ) ^ (-(c * Real.log (4 / 3))) := by
    have hsplit := htail_M0_sum.sum_add_tsum_nat_add (M - M₀)
    have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range (M - M₀),
        ((k + M₀ : ℕ) : ℝ) ^ (-(c * Real.log (4 / 3))) :=
      Finset.sum_nonneg fun k _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
    have heq_shift : ∑' k : ℕ, ((k + (M - M₀) + M₀ : ℕ) : ℝ) ^ (-(c * Real.log (4 / 3))) =
        ∑' k : ℕ, ((k + M : ℕ) : ℝ) ^ (-(c * Real.log (4 / 3))) := by
      refine tsum_congr fun k => ?_
      congr 1; exact_mod_cast (show k + (M - M₀) + M₀ = k + M by omega)
    linarith
  have htotal : ∑ T ∈ (witnessR A W P b ce).powerset,
      ∑' k : ℕ, failProb A (b + ce + 1) (P ∪ witnessS A W P b ce T) (N₁ + k) <
      (2 : ℝ) ^ (witnessR A W P b ce).card := by
    rw [tsum_finset_sum_comm (witnessR A W P b ce).powerset _ (fun T _ => hsum_T T)]
    rw [← hsum_all.sum_add_tsum_nat_add (M - N₁)]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (witnessR A W P b ce).card := pow_pos (by norm_num) _
    have hpart2_strict : (4 / 3 : ℝ) ^ (4 * W + 4) *
        ∑' k : ℕ, ((k + M : ℕ) : ℝ) ^ (-(c * Real.log (4 / 3))) <
        (1 - ∑' k : ℕ, failProb A W P (N₁ + k)) / 2 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left htail_mono (le_of_lt hC_pos)) hM₀_tail
    have hmul_strict := mul_lt_mul_of_pos_left hpart2_strict h2pos
    have hcomb : (2 : ℝ) ^ (witnessR A W P b ce).card * (∑' k : ℕ, failProb A W P (N₁ + k)) +
        (2 : ℝ) ^ (witnessR A W P b ce).card *
          ((1 - ∑' k : ℕ, failProb A W P (N₁ + k)) / 2) <
        (2 : ℝ) ^ (witnessR A W P b ce).card := by
      have : (∑' k : ℕ, failProb A W P (N₁ + k)) +
          (1 - ∑' k : ℕ, failProb A W P (N₁ + k)) / 2 < 1 := by linarith
      nlinarith
    linarith
  have hexists : ∃ T ∈ (witnessR A W P b ce).powerset,
      ∑' k : ℕ, failProb A (b + ce + 1) (P ∪ witnessS A W P b ce T) (N₁ + k) < 1 := by
    by_contra hall
    push Not at hall
    have hge : (2 : ℝ) ^ (witnessR A W P b ce).card ≤
        ∑ T ∈ (witnessR A W P b ce).powerset,
          ∑' k : ℕ, failProb A (b + ce + 1) (P ∪ witnessS A W P b ce T) (N₁ + k) := by
      calc (2 : ℝ) ^ (witnessR A W P b ce).card
          = ∑ _T ∈ (witnessR A W P b ce).powerset, (1 : ℝ) := by
            rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, mul_one]; simp
        _ ≤ ∑ T ∈ (witnessR A W P b ce).powerset,
              ∑' k : ℕ, failProb A (b + ce + 1) (P ∪ witnessS A W P b ce T) (N₁ + k) :=
            Finset.sum_le_sum hall
    linarith
  rcases hexists with ⟨T, _, hPhi'⟩
  exact ⟨b + ce + 1, P ∪ witnessS A W P b ce T, by omega, hP'_sub T, hP'_agree T, hPhi',
    ⟨b + ce, by omega, by omega, witness_no_other_rep hP hb hceA hce_4W T⟩⟩

/-- State maintained across stages of the inductive construction. -/
private structure StageState (A : Set ℕ) (N₁ : ℕ) where
  W : ℕ
  P : Finset ℕ
  hP_sub : ∀ x ∈ P, x ∈ A ∧ x < W
  hPhi : ∑' k : ℕ, failProb A W P (N₁ + k) < 1

end Helpers

theorem erdos_868.variants.fixed_ε :
    ∀ᵉ (A : Set ℕ) (c > (Real.log (4 / 3))⁻¹), A.IsAsymptoticAddBasisOfOrder 2 →
      (∀ᶠ (n : ℕ) in atTop, c * Real.log n < ncard_add_repr A 2 n) → ∃ B ⊆ A,
      B.IsAsymptoticAddBasisOfOrder 2 ∧ ∀ b ∈ B, ¬(B \ {b}).IsAsymptoticAddBasisOfOrder 2 := by
  open Classical in
  intro A c hc _hbasis hrep_ev
  rcases Filter.eventually_atTop.mp hrep_ev with ⟨N_raw, hN_raw⟩
  set N₀ := max N_raw 2
  have hN₀ : 1 ≤ N₀ := le_trans (by omega : 1 ≤ 2) (le_max_right _ _)
  have hrep : ∀ n ≥ N₀, c * Real.log n < ncard_add_repr A 2 n :=
    fun n hn => hN_raw n (le_trans (le_max_left _ _) hn)
  -- Choose N₁ ≥ N₀ such that ∑' k, failProb A 0 ∅ (N₁ + k) < 1
  have hsum0 : Summable (fun n : ℕ => failProb A 0 ∅ n) :=
    summable_failProb hc hN₀ hrep 0 ∅
  have htend0 := tendsto_tsum_tail hsum0
  rcases (Metric.tendsto_atTop.mp htend0) 1 one_pos with ⟨M_init, hM_init⟩
  set N₁ := max N₀ M_init
  have hN₀₁ : N₀ ≤ N₁ := le_max_left _ _
  have hPhi0 : ∑' k : ℕ, failProb A 0 ∅ (N₁ + k) < 1 := by
    have hdist := hM_init N₁ (le_max_right N₀ M_init)
    rw [Real.dist_eq, sub_zero] at hdist
    have hnn : 0 ≤ ∑' k : ℕ, failProb A 0 ∅ (k + N₁) :=
      tsum_nonneg fun k => failProb_nonneg A 0 ∅ (k + N₁)
    rw [abs_of_nonneg hnn] at hdist
    have heq : (∑' k : ℕ, failProb A 0 ∅ (N₁ + k)) = ∑' k : ℕ, failProb A 0 ∅ (k + N₁) :=
      tsum_congr fun k => by rw [add_comm]
    linarith
  -- Construct the step transition and sequence of states
  let stepSpec (k : ℕ) (s : StageState A N₁) : Prop :=
    ∃ s' : StageState A N₁,
      s.W < s'.W ∧
      (∀ x < s.W, x ∈ s'.P ↔ x ∈ s.P) ∧
      ((Nat.unpair k).1 ∈ s.P →
        ∃ w : ℕ, s.W ≤ w ∧ w < s'.W ∧
          ∀ x ∈ s'.P, ∀ y ∈ s'.P, x ≠ (Nat.unpair k).1 → y ≠ (Nat.unpair k).1 → x + y ≠ w)
  have hstep : ∀ k (s : StageState A N₁), stepSpec k s := by
    intro k s
    by_cases hb : (Nat.unpair k).1 ∈ s.P
    · rcases exists_step_witness hc hN₀ hN₀₁ hrep s.hP_sub s.hPhi hb with
        ⟨W', P', hWlt, hP'sub, hP'ag, hPhi', hw⟩
      exact ⟨⟨W', P', hP'sub, hPhi'⟩, hWlt, hP'ag, fun _ => hw⟩
    · rcases exists_step_one hc hN₀ hrep s.hP_sub s.hPhi with
        ⟨P', hP'sub, hP'ag, hPhi'⟩
      exact ⟨⟨s.W + 1, P', hP'sub, hPhi'⟩, Nat.lt_succ_self s.W, hP'ag,
        fun h => absurd h hb⟩
  let seq : ℕ → StageState A N₁ :=
    Nat.rec ⟨0, ∅, fun _ h => absurd h (Finset.notMem_empty _), hPhi0⟩
      (fun k s => Classical.choose (hstep k s))
  have hseq_step : ∀ k : ℕ,
      (seq k).W < (seq (k + 1)).W ∧
      (∀ x < (seq k).W, x ∈ (seq (k + 1)).P ↔ x ∈ (seq k).P) ∧
      ((Nat.unpair k).1 ∈ (seq k).P →
        ∃ w : ℕ, (seq k).W ≤ w ∧ w < (seq (k + 1)).W ∧
          ∀ x ∈ (seq (k + 1)).P, ∀ y ∈ (seq (k + 1)).P,
            x ≠ (Nat.unpair k).1 → y ≠ (Nat.unpair k).1 → x + y ≠ w) :=
    fun k => Classical.choose_spec (hstep k (seq k))
  have hW_strict : StrictMono (fun k => (seq k).W) :=
    strictMono_nat_of_lt_succ (fun k => (hseq_step k).1)
  have hW_ge : ∀ k : ℕ, k ≤ (seq k).W := hW_strict.id_le
  have hP_coh : ∀ {k m : ℕ}, k ≤ m → ∀ x < (seq k).W, x ∈ (seq m).P ↔ x ∈ (seq k).P := by
    intro k m hkm
    induction m, hkm using Nat.le_induction with
    | base => intro _ _; exact Iff.rfl
    | succ m hkm ih =>
      intro x hx
      have hx_lt_m : x < (seq m).W := lt_of_lt_of_le hx (hW_strict.monotone hkm)
      exact ((hseq_step m).2.1 x hx_lt_m).trans (ih x hx)
  have hP_mono : ∀ {k m : ℕ}, k ≤ m → (seq k).P ⊆ (seq m).P := by
    intro k m hkm x hx
    exact (hP_coh hkm x ((seq k).hP_sub x hx).2).mpr hx
  -- Define B = ⋃ k, (seq k).P
  refine ⟨{ x : ℕ | ∃ k : ℕ, x ∈ (seq k).P }, ?_, ?_, ?_⟩
  · -- B ⊆ A
    rintro x ⟨k, hk⟩
    exact ((seq k).hP_sub x hk).1
  · -- B.IsAsymptoticAddBasisOfOrder 2
    have hB_coh : ∀ k x, x < (seq k).W → (x ∈ { y : ℕ | ∃ m, y ∈ (seq m).P } ↔ x ∈ (seq k).P) := by
      intro k x hx
      constructor
      · rintro ⟨m, hm⟩
        have h1 : x ∈ (seq (max k m)).P := hP_mono (le_max_right k m) hm
        exact (hP_coh (le_max_left k m) x hx).mp h1
      · exact fun h => ⟨k, h⟩
    rw [Set.IsAsymptoticAddBasisOfOrder, Nat.cofinite_eq_atTop, Filter.eventually_atTop]
    refine ⟨N₁, fun n hn => ?_⟩
    rw [two_nsmul]
    set k := n + 1
    have hn_lt_W : n < (seq k).W := lt_of_lt_of_le (Nat.lt_succ_self n) (hW_ge k)
    have hsum_k : Summable (fun j : ℕ => failProb A (seq k).W (seq k).P (N₁ + j)) := by
      simpa [add_comm] using (summable_nat_add_iff N₁).mpr
        (summable_failProb hc hN₀ hrep (seq k).W (seq k).P)
    have hfp_le : failProb A (seq k).W (seq k).P n ≤
        ∑' j : ℕ, failProb A (seq k).W (seq k).P (N₁ + j) := by
      have h := hsum_k.le_tsum (n - N₁) (fun j _ => failProb_nonneg A (seq k).W (seq k).P (N₁ + j))
      rwa [show N₁ + (n - N₁) = n by omega] at h
    have hfp_lt : failProb A (seq k).W (seq k).P n < 1 := lt_of_le_of_lt hfp_le (seq k).hPhi
    rw [failProb_of_lt hn_lt_W] at hfp_lt
    have hrep_k : isRep (seq k).P n := by
      by_contra hnot
      simp [hnot] at hfp_lt
    rcases hrep_k with ⟨x, hx, y, hy, hxy⟩
    exact Set.mem_add.mpr ⟨x, ⟨k, hx⟩, y, ⟨k, hy⟩, hxy⟩
  · -- Minimality: ∀ b ∈ B, ¬ (B \ {b}).IsAsymptoticAddBasisOfOrder 2
    rintro b ⟨k₀, hk₀⟩ hbasis_sub
    rw [Set.IsAsymptoticAddBasisOfOrder, Nat.cofinite_eq_atTop, Filter.eventually_atTop] at hbasis_sub
    rcases hbasis_sub with ⟨N, hN⟩
    set t := max k₀ N
    set k := Nat.pair b t
    have hk_fst : (Nat.unpair k).1 = b := by rw [Nat.unpair_pair]
    have ht_le_k : t ≤ k := Nat.right_le_pair b t
    have hb_in_k : (Nat.unpair k).1 ∈ (seq k).P := by
      rw [hk_fst]
      exact hP_mono (le_trans (le_max_left k₀ N) ht_le_k) hk₀
    rcases (hseq_step k).2.2 hb_in_k with ⟨w, hw_ge, hw_lt, hw_norep⟩
    rw [hk_fst] at hw_norep
    have hw_ge_N : N ≤ w := le_trans (le_trans (le_max_right k₀ N) (le_trans ht_le_k (hW_ge k))) hw_ge
    have hw_mem := hN w hw_ge_N
    rw [two_nsmul] at hw_mem
    rcases Set.mem_add.mp hw_mem with ⟨x, ⟨⟨mx, hmx⟩, hxb⟩, y, ⟨⟨my, hmy⟩, hyb⟩, hxy⟩
    have hx_in : x ∈ (seq (k + 1)).P := by
      have hx_lt : x < (seq (k + 1)).W := by omega
      have h1 : x ∈ (seq (max (k + 1) mx)).P := hP_mono (le_max_right (k + 1) mx) hmx
      exact (hP_coh (le_max_left (k + 1) mx) x hx_lt).mp h1
    have hy_in : y ∈ (seq (k + 1)).P := by
      have hy_lt : y < (seq (k + 1)).W := by omega
      have h1 : y ∈ (seq (max (k + 1) my)).P := hP_mono (le_max_right (k + 1) my) hmy
      exact (hP_coh (le_max_left (k + 1) my) y hy_lt).mp h1
    exact hw_norep x hx_in y hy_in (by simpa using hxb) (by simpa using hyb) hxy

end Erdos868
