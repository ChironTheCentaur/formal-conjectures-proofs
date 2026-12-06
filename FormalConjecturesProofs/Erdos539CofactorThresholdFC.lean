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

/-!
# Erdős Problem 539: Cofactor Threshold Bounds

This file proves the two remaining unlinked `category research solved` theorems from
`FormalConjectures/ErdosProblems/539.lean`:
* `Erdos539.erdos_539.variants.sq_isBigO` (Erdős–Szemerédi: $\sqrt{n} \ll h(n)$)
* `Erdos539.erdos_539.variants.isBigO_sq_cube_root` (Granville–Roesler: $h(n) \ll n^{2/3}$)

*References:*
- [erdosproblems.com/539](https://www.erdosproblems.com/539)
- [GR99] Granville, A., & Roesler, F. (1999). _The Set of Differences of a Given Set_.
  The American Mathematical Monthly, 106(4), 338–344.
- [Er73] Erdős, P., _Problems and results on combinatorial number theory_.
  A survey of combinatorial theory (1973), 117–138.
-/

@[expose] public section

open Filter
open scoped Asymptotics Finset

namespace Erdos539

/-- We say that $m$ is a cofactor lower bound for a given $n$ if, for every set $A$ of $n$
non-negative integers, there are at least $m$ cofactors $a / (a, b)$, where $a, b\in A$.-/
def IsCofactorLowerBound (n m : ℕ) : Prop := ∀ A : Finset ℕ, #A = n →
  m ≤ #((A ×ˢ A).image fun (a, b) ↦ a / a.gcd b)

/-- The cofactor threshold $h(n)$, for every positive $n$, is the largest cofactor lower bound
for $n$. -/
noncomputable def cofactorThreshold (n : ℕ) : ℕ :=
  sSup {m | IsCofactorLowerBound n m}

/-! ### Part 1: Lower bound $\sqrt{n} \ll h(n)$ (Erdős–Szemerédi) -/

private lemma bddAbove_isCofactorLowerBound (n : ℕ) :
    BddAbove {m | IsCofactorLowerBound n m} := by
  refine ⟨#(((Finset.range n) ×ˢ (Finset.range n)).image fun (a, b) ↦ a / a.gcd b), ?_⟩
  intro m hm
  exact hm (Finset.range n) (Finset.card_range n)

private lemma cofactor_pair_inj {b₀ : ℕ} (hb₀ : b₀ ≠ 0) :
    Function.Injective (fun a : ℕ ↦ (a / a.gcd b₀, b₀ / b₀.gcd a)) := by
  intro a₁ a₂ h
  have h1 : a₁ / a₁.gcd b₀ = a₂ / a₂.gcd b₀ := congrArg Prod.fst h
  have h2 : b₀ / b₀.gcd a₁ = b₀ / b₀.gcd a₂ := congrArg Prod.snd h
  have hd₁ : b₀.gcd a₁ ∣ b₀ := Nat.gcd_dvd_left b₀ a₁
  have hd₂ : b₀.gcd a₂ ∣ b₀ := Nat.gcd_dvd_left b₀ a₂
  have hm₁ : b₀ / b₀.gcd a₁ * b₀.gcd a₁ = b₀ := Nat.div_mul_cancel hd₁
  have hm₂ : b₀ / b₀.gcd a₂ * b₀.gcd a₂ = b₀ := Nat.div_mul_cancel hd₂
  have hqpos : 0 < b₀ / b₀.gcd a₁ := by
    rcases Nat.eq_zero_or_pos (b₀ / b₀.gcd a₁) with h0 | hpos
    · exfalso
      rw [h0, zero_mul] at hm₁
      exact hb₀ hm₁.symm
    · exact hpos
  have hgcd : b₀.gcd a₁ = b₀.gcd a₂ := by
    apply Nat.eq_of_mul_eq_mul_left hqpos
    rw [hm₁, h2, hm₂]
  have hgcd' : a₁.gcd b₀ = a₂.gcd b₀ := by
    rw [Nat.gcd_comm a₁ b₀, Nat.gcd_comm a₂ b₀, hgcd]
  calc
    a₁ = a₁ / a₁.gcd b₀ * a₁.gcd b₀ := (Nat.div_mul_cancel (Nat.gcd_dvd_left a₁ b₀)).symm
    _ = a₂ / a₂.gcd b₀ * a₂.gcd b₀ := by rw [h1, hgcd']
    _ = a₂ := Nat.div_mul_cancel (Nat.gcd_dvd_left a₂ b₀)

private lemma card_le_sq_card_cofactors {A : Finset ℕ} (hA : 2 ≤ #A) :
    #A ≤ (#((A ×ˢ A).image fun (a, b) ↦ a / a.gcd b)) ^ 2 := by
  have hne : (A.erase 0).Nonempty := by
    rw [← Finset.card_pos]
    have h1 : #A - 1 ≤ #(A.erase 0) := Finset.pred_card_le_card_erase
    omega
  obtain ⟨b₀, hb₀_mem⟩ := hne
  have hb₀_ne : b₀ ≠ 0 := (Finset.mem_erase.mp hb₀_mem).1
  have hb₀_A : b₀ ∈ A := (Finset.mem_erase.mp hb₀_mem).2
  set Q := (A ×ˢ A).image fun (a, b) ↦ a / a.gcd b
  have hcard : #A ≤ #(Q ×ˢ Q) := by
    refine Finset.card_le_card_of_injOn (fun a ↦ (a / a.gcd b₀, b₀ / b₀.gcd a)) ?_ ?_
    · intro a ha
      have ha' : a ∈ A := Finset.mem_coe.mp ha
      rw [Finset.mem_coe, Finset.mem_product]
      refine ⟨?_, ?_⟩
      · exact Finset.mem_image.mpr ⟨(a, b₀), Finset.mem_product.mpr ⟨ha', hb₀_A⟩, rfl⟩
      · exact Finset.mem_image.mpr ⟨(b₀, a), Finset.mem_product.mpr ⟨hb₀_A, ha'⟩, rfl⟩
    · intro a₁ _ a₂ _ h
      exact cofactor_pair_inj hb₀_ne h
  simpa [Finset.card_product, sq] using hcard

private lemma natSqrt_le_cofactorThreshold {n : ℕ} (hn : 2 ≤ n) :
    Nat.sqrt n ≤ cofactorThreshold n := by
  apply le_csSup (bddAbove_isCofactorLowerBound n)
  intro A hA
  have hsq : n ≤ (#((A ×ˢ A).image fun (a, b) ↦ a / a.gcd b)) ^ 2 := by
    rw [← hA]
    exact card_le_sq_card_cofactors (by omega)
  have h1 : Nat.sqrt n ≤ Nat.sqrt ((#((A ×ˢ A).image fun (a, b) ↦ a / a.gcd b)) ^ 2) :=
    Nat.sqrt_le_sqrt hsq
  simpa [sq, Nat.sqrt_eq] using h1

/-- Erdős and Szemerédi proved that $n^{1/2} \ll h(n)$. -/
theorem erdos_539.variants.sq_isBigO :
    (fun n : ℕ ↦ √n) =O[atTop] fun n ↦ (cofactorThreshold n : ℝ) := by
  refine Asymptotics.IsBigO.of_bound 2 ?_
  rw [Filter.eventually_atTop]
  refine ⟨2, fun n hn ↦ ?_⟩
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hlt : n < (Nat.sqrt n + 1) ^ 2 := by
    simpa [sq] using Nat.lt_succ_sqrt n
  have hsqrt_le : √(n : ℝ) ≤ (Nat.sqrt n : ℝ) + 1 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    exact_mod_cast le_of_lt hlt
  have h1 : (1 : ℝ) ≤ (Nat.sqrt n : ℝ) := by
    have : 1 ≤ Nat.sqrt n := by
      calc
        1 = Nat.sqrt 1 := by norm_num
        _ ≤ Nat.sqrt n := Nat.sqrt_le_sqrt (by omega)
    exact_mod_cast this
  have hth : (Nat.sqrt n : ℝ) ≤ (cofactorThreshold n : ℝ) := by
    exact_mod_cast natSqrt_le_cofactorThreshold hn
  linarith

/-! ### Part 2: Upper bound $h(n) \ll n^{2/3}$ (Granville–Roesler) -/

private lemma coprime_two_pow_three_pow (a b : ℕ) : Nat.Coprime (2 ^ a) (3 ^ b) :=
  (by decide : Nat.Coprime 2 3).pow a b

private lemma two_pow_le_of_eq {x₁ y₁ x₂ y₂ : ℕ} (h : 2 ^ x₁ * 3 ^ y₁ = 2 ^ x₂ * 3 ^ y₂) :
    x₁ ≤ x₂ := by
  by_contra hlt
  have hlt : x₂ < x₁ := Nat.lt_of_not_ge hlt
  have hfac : 2 ^ x₂ * (2 ^ (x₁ - x₂) * 3 ^ y₁) = 2 ^ x₂ * 3 ^ y₂ := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt), h]
  have hcancel : 2 ^ (x₁ - x₂) * 3 ^ y₁ = 3 ^ y₂ :=
    Nat.eq_of_mul_eq_mul_left (by positivity) hfac
  have hdvd : 2 ∣ 3 ^ y₂ := by
    rw [← hcancel]
    have h2 : 2 ∣ 2 ^ (x₁ - x₂) := dvd_pow_self 2 (by omega)
    exact dvd_mul_of_dvd_left h2 _
  have hcop : Nat.Coprime 2 (3 ^ y₂) := (by decide : Nat.Coprime 2 3).pow_right y₂
  have h21 : 2 ∣ 1 := by
    simpa [hcop.gcd_eq_one] using Nat.dvd_gcd dvd_rfl hdvd
  exact absurd h21 (by decide)

private lemma two_pow_mul_three_pow_inj {x₁ y₁ x₂ y₂ : ℕ}
    (h : 2 ^ x₁ * 3 ^ y₁ = 2 ^ x₂ * 3 ^ y₂) : x₁ = x₂ ∧ y₁ = y₂ := by
  have hx : x₁ = x₂ := le_antisymm (two_pow_le_of_eq h) (two_pow_le_of_eq h.symm)
  subst hx
  have hy_pow : 3 ^ y₁ = 3 ^ y₂ := Nat.eq_of_mul_eq_mul_left (by positivity) h
  exact ⟨rfl, Nat.pow_right_injective (by norm_num) hy_pow⟩

private lemma gcd_two_three_pow (x₁ y₁ x₂ y₂ : ℕ) :
    (2 ^ x₁ * 3 ^ y₁).gcd (2 ^ x₂ * 3 ^ y₂) = 2 ^ min x₁ x₂ * 3 ^ min y₁ y₂ := by
  have h1 : 2 ^ x₁ * 3 ^ y₁ =
      (2 ^ min x₁ x₂ * 3 ^ min y₁ y₂) * (2 ^ (x₁ - x₂) * 3 ^ (y₁ - y₂)) := by
    have hx : min x₁ x₂ + (x₁ - x₂) = x₁ := by omega
    have hy : min y₁ y₂ + (y₁ - y₂) = y₁ := by omega
    calc
      2 ^ x₁ * 3 ^ y₁ = 2 ^ (min x₁ x₂ + (x₁ - x₂)) * 3 ^ (min y₁ y₂ + (y₁ - y₂)) := by
        rw [hx, hy]
      _ = (2 ^ min x₁ x₂ * 2 ^ (x₁ - x₂)) * (3 ^ min y₁ y₂ * 3 ^ (y₁ - y₂)) := by
        rw [pow_add, pow_add]
      _ = (2 ^ min x₁ x₂ * 3 ^ min y₁ y₂) * (2 ^ (x₁ - x₂) * 3 ^ (y₁ - y₂)) := by ring
  have h2 : 2 ^ x₂ * 3 ^ y₂ =
      (2 ^ min x₁ x₂ * 3 ^ min y₁ y₂) * (2 ^ (x₂ - x₁) * 3 ^ (y₂ - y₁)) := by
    have hx : min x₁ x₂ + (x₂ - x₁) = x₂ := by omega
    have hy : min y₁ y₂ + (y₂ - y₁) = y₂ := by omega
    calc
      2 ^ x₂ * 3 ^ y₂ = 2 ^ (min x₁ x₂ + (x₂ - x₁)) * 3 ^ (min y₁ y₂ + (y₂ - y₁)) := by
        rw [hx, hy]
      _ = (2 ^ min x₁ x₂ * 2 ^ (x₂ - x₁)) * (3 ^ min y₁ y₂ * 3 ^ (y₂ - y₁)) := by
        rw [pow_add, pow_add]
      _ = (2 ^ min x₁ x₂ * 3 ^ min y₁ y₂) * (2 ^ (x₂ - x₁) * 3 ^ (y₂ - y₁)) := by ring
  rw [h1, h2, Nat.gcd_mul_left]
  suffices hcop : (2 ^ (x₁ - x₂) * 3 ^ (y₁ - y₂)).gcd (2 ^ (x₂ - x₁) * 3 ^ (y₂ - y₁)) = 1 by
    rw [hcop, mul_one]
  rcases le_total x₁ x₂ with hx | hx <;> rcases le_total y₁ y₂ with hy | hy
  · simp [Nat.sub_eq_zero_of_le hx, Nat.sub_eq_zero_of_le hy]
  · simp only [Nat.sub_eq_zero_of_le hx, Nat.sub_eq_zero_of_le hy, pow_zero, one_mul, mul_one]
    exact (coprime_two_pow_three_pow (x₂ - x₁) (y₁ - y₂)).symm.gcd_eq_one
  · simp only [Nat.sub_eq_zero_of_le hx, Nat.sub_eq_zero_of_le hy, pow_zero, one_mul, mul_one]
    exact (coprime_two_pow_three_pow (x₁ - x₂) (y₂ - y₁)).gcd_eq_one
  · simp [Nat.sub_eq_zero_of_le hx, Nat.sub_eq_zero_of_le hy]

private lemma cofactor_two_three_pow (x₁ y₁ x₂ y₂ : ℕ) :
    (2 ^ x₁ * 3 ^ y₁) / (2 ^ x₁ * 3 ^ y₁).gcd (2 ^ x₂ * 3 ^ y₂) =
      2 ^ (x₁ - x₂) * 3 ^ (y₁ - y₂) := by
  rw [gcd_two_three_pow]
  have h1 : 2 ^ x₁ * 3 ^ y₁ =
      (2 ^ min x₁ x₂ * 3 ^ min y₁ y₂) * (2 ^ (x₁ - x₂) * 3 ^ (y₁ - y₂)) := by
    have hx : min x₁ x₂ + (x₁ - x₂) = x₁ := by omega
    have hy : min y₁ y₂ + (y₁ - y₂) = y₁ := by omega
    calc
      2 ^ x₁ * 3 ^ y₁ = 2 ^ (min x₁ x₂ + (x₁ - x₂)) * 3 ^ (min y₁ y₂ + (y₁ - y₂)) := by
        rw [hx, hy]
      _ = (2 ^ min x₁ x₂ * 2 ^ (x₁ - x₂)) * (3 ^ min y₁ y₂ * 3 ^ (y₁ - y₂)) := by
        rw [pow_add, pow_add]
      _ = (2 ^ min x₁ x₂ * 3 ^ min y₁ y₂) * (2 ^ (x₁ - x₂) * 3 ^ (y₁ - y₂)) := by ring
  rw [h1]
  exact Nat.mul_div_cancel_left _ (by positivity)

private def stripPairs (k : ℕ) : Finset (ℕ × ℕ) :=
  Finset.range (k ^ 2) ×ˢ Finset.range k

private def stripVal (k : ℕ) (p : ℕ × ℕ) : ℕ :=
  2 ^ p.1 * 3 ^ (k ^ 2 - p.1 + p.2)

private def stripSet (k : ℕ) : Finset ℕ :=
  (stripPairs k).image (stripVal k)

private def stripCover (k : ℕ) : Finset ℕ :=
  (Finset.range (k ^ 2 + k)).image (fun v ↦ 3 ^ v) ∪
  (Finset.range (k ^ 2)).image (fun u ↦ 2 ^ u) ∪
  ((Finset.range k ×ˢ Finset.range k).image fun (u, v) ↦ 2 ^ u * 3 ^ v)

private lemma card_stripSet (k : ℕ) : #(stripSet k) = k ^ 3 := by
  unfold stripSet stripPairs
  rw [Finset.card_image_of_injOn]
  · simp [Finset.card_product, pow_succ]
  · intro p₁ _ p₂ _ h
    have ⟨h1, h2⟩ := two_pow_mul_three_pow_inj h
    ext
    · exact h1
    · rw [h1] at h2
      omega

private lemma stripSet_cofactors_subset (k : ℕ) :
    ((stripSet k ×ˢ stripSet k).image fun (a, b) ↦ a / a.gcd b) ⊆ stripCover k := by
  intro q hq
  rcases Finset.mem_image.mp hq with ⟨⟨a, b⟩, hab, rfl⟩
  rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
  rcases Finset.mem_image.mp ha with ⟨⟨x₁, s₁⟩, hp₁, rfl⟩
  rcases Finset.mem_image.mp hb with ⟨⟨x₂, s₂⟩, hp₂, rfl⟩
  rcases Finset.mem_product.mp hp₁ with ⟨hx₁, hs₁⟩
  rcases Finset.mem_product.mp hp₂ with ⟨hx₂, hs₂⟩
  rw [Finset.mem_range] at hx₁ hs₁ hx₂ hs₂
  dsimp only [stripVal]
  rw [cofactor_two_three_pow]
  set y₁ := k ^ 2 - x₁ + s₁
  set y₂ := k ^ 2 - x₂ + s₂
  by_cases hu : x₁ - x₂ = 0
  · rw [hu, pow_zero, one_mul]
    apply Finset.mem_union_left
    apply Finset.mem_union_left
    refine Finset.mem_image.mpr ⟨y₁ - y₂, Finset.mem_range.mpr ?_, rfl⟩
    omega
  · by_cases hv : y₁ - y₂ = 0
    · rw [hv, pow_zero, mul_one]
      apply Finset.mem_union_left
      apply Finset.mem_union_right
      refine Finset.mem_image.mpr ⟨x₁ - x₂, Finset.mem_range.mpr ?_, rfl⟩
      omega
    · apply Finset.mem_union_right
      refine Finset.mem_image.mpr ⟨(x₁ - x₂, y₁ - y₂), Finset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩
      · rw [Finset.mem_range]
        omega
      · rw [Finset.mem_range]
        omega

private lemma card_stripCover_le (k : ℕ) : #(stripCover k) ≤ 4 * k ^ 2 := by
  unfold stripCover
  have h1 : #((Finset.range (k ^ 2 + k)).image (fun v ↦ 3 ^ v)) ≤ k ^ 2 + k :=
    Finset.card_image_le.trans (by simp)
  have h2 : #((Finset.range (k ^ 2)).image (fun u ↦ 2 ^ u)) ≤ k ^ 2 :=
    Finset.card_image_le.trans (by simp)
  have h3 : #((Finset.range k ×ˢ Finset.range k).image fun (u, v) ↦ 2 ^ u * 3 ^ v) ≤ k ^ 2 :=
    Finset.card_image_le.trans (by simp [Finset.card_product, sq])
  have hle : k ≤ k ^ 2 := by
    rw [sq]
    exact Nat.le_mul_self k
  calc
    #((Finset.range (k ^ 2 + k)).image (fun v ↦ 3 ^ v) ∪
        (Finset.range (k ^ 2)).image (fun u ↦ 2 ^ u) ∪
        (Finset.range k ×ˢ Finset.range k).image fun (u, v) ↦ 2 ^ u * 3 ^ v)
      ≤ #((Finset.range (k ^ 2 + k)).image (fun v ↦ 3 ^ v) ∪
          (Finset.range (k ^ 2)).image (fun u ↦ 2 ^ u)) +
        #((Finset.range k ×ˢ Finset.range k).image fun (u, v) ↦ 2 ^ u * 3 ^ v) :=
          Finset.card_union_le _ _
    _ ≤ #((Finset.range (k ^ 2 + k)).image (fun v ↦ 3 ^ v)) +
        #((Finset.range (k ^ 2)).image (fun u ↦ 2 ^ u)) +
        #((Finset.range k ×ˢ Finset.range k).image fun (u, v) ↦ 2 ^ u * 3 ^ v) := by
          gcongr
          exact Finset.card_union_le _ _
    _ ≤ (k ^ 2 + k) + k ^ 2 + k ^ 2 := by omega
    _ ≤ 4 * k ^ 2 := by omega

private lemma cofactorThreshold_le_of_le_cube {n k : ℕ} (hnk : n ≤ k ^ 3) :
    cofactorThreshold n ≤ 4 * k ^ 2 := by
  have hle : n ≤ #(stripSet k) := by rw [card_stripSet]; exact hnk
  obtain ⟨A, hA_sub, hA_card⟩ := Finset.exists_subset_card_eq hle
  apply csSup_le
  · refine ⟨0, fun _ _ ↦ Nat.zero_le _⟩
  · intro m hm
    have h1 : m ≤ #((A ×ˢ A).image fun (a, b) ↦ a / a.gcd b) := hm A hA_card
    have h2 : ((A ×ˢ A).image fun (a, b) ↦ a / a.gcd b) ⊆
        ((stripSet k ×ˢ stripSet k).image fun (a, b) ↦ a / a.gcd b) :=
      Finset.image_subset_image (Finset.product_subset_product hA_sub hA_sub)
    exact h1.trans ((Finset.card_le_card (h2.trans (stripSet_cofactors_subset k))).trans
      (card_stripCover_le k))

/-- Granville and Roesler [GR99] showed that $h(n) \ll n^{2/3}$. -/
theorem erdos_539.variants.isBigO_sq_cube_root :
    (fun n ↦ (cofactorThreshold n : ℝ)) =O[atTop] fun n ↦ (n : ℝ) ^ ((2 : ℝ) / 3) := by
  refine Asymptotics.IsBigO.of_bound 16 ?_
  rw [Filter.eventually_atTop]
  refine ⟨1, fun n hn ↦ ?_⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  set r : ℝ := (n : ℝ) ^ ((1 : ℝ) / 3)
  have hr_nonneg : 0 ≤ r := Real.rpow_nonneg (Nat.cast_nonneg n) _
  set k : ℕ := ⌊r⌋₊ + 1
  have hr_lt_k : r < (k : ℝ) := by
    simpa [k] using Nat.lt_floor_add_one r
  have hnk : n ≤ k ^ 3 := by
    have hr3 : r ^ (3 : ℕ) = (n : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
      norm_num
    have hlt : (n : ℝ) < ((k ^ 3 : ℕ) : ℝ) := by
      rw [← hr3, Nat.cast_pow]
      exact pow_lt_pow_left₀ hr_lt_k hr_nonneg (by norm_num)
    exact le_of_lt (Nat.cast_lt.mp hlt)
  have hth : (cofactorThreshold n : ℝ) ≤ 4 * (k : ℝ) ^ 2 := by
    exact_mod_cast cofactorThreshold_le_of_le_cube hnk
  have h1_le_r : (1 : ℝ) ≤ r := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact Real.one_le_rpow hn1 (by norm_num)
  have hk_le : (k : ℝ) ≤ 2 * r := by
    have hfl : (⌊r⌋₊ : ℝ) ≤ r := Nat.floor_le hr_nonneg
    have hk_eq : (k : ℝ) = (⌊r⌋₊ : ℝ) + 1 := by simp [k]
    linarith
  have hk2_le : (k : ℝ) ^ 2 ≤ 4 * r ^ 2 := by
    have hsq : (k : ℝ) ^ 2 ≤ (2 * r) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg k) hk_le 2
    linarith
  have hr2 : r ^ (2 : ℕ) = (n : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
  rw [hr2] at hk2_le
  linarith

end Erdos539
