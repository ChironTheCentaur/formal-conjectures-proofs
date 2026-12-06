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
public import FormalConjecturesProofs.Erdos829CubeSumsFC
public import FormalConjecturesProofs.Green31FC

@[expose] public section

open Filter Real AdditiveCombinatorics

namespace Erdos772

/-- $H_k(n)$ is the maximal $r$ such that if $A\subset\mathbb{N}$ has $\lvert A\rvert=n$ and
$\| 1_A\ast 1_A\|_\infty \leq k$ then $A$ contains a Sidon set of size at least $r$.

Here $1_A\ast 1_A(m)$ counts the ordered pairs $(a,b)\in A^2$ with $a+b=m$. (The value is
truncated at $n$, which only matters when no such $A$ exists.) -/
noncomputable def H (k n : ℕ) : ℕ :=
  sSup {r | r ≤ n ∧ ∀ A : Finset ℕ, A.card = n → (∀ m, sumRep A m ≤ k) →
    ∃ S ⊆ A, IsSidon (S : Set ℕ) ∧ r ≤ S.card}

/-! ### Shared helper: `sumRep` as filtered product cardinality -/

private lemma sumRep_eq_card_filter (A : Finset ℕ) (m : ℕ) :
    sumRep (A : Set ℕ) m = ((A ×ˢ A).filter (fun p : ℕ × ℕ => p.1 + p.2 = m)).card := by
  unfold sumRep sumConv Set.indicatorOne
  have hterm : ∀ p : ℕ × ℕ,
      Set.indicator (A : Set ℕ) (fun _ => (1 : ℕ)) p.1 *
        Set.indicator (A : Set ℕ) (fun _ => (1 : ℕ)) p.2 =
      if p.1 ∈ A ∧ p.2 ∈ A then 1 else 0 := by
    intro p
    by_cases h1 : p.1 ∈ A <;> by_cases h2 : p.2 ∈ A <;>
      simp [Set.indicator, h1, h2]
  simp_rw [hterm]
  rw [← Finset.card_filter]
  congr 1
  ext ⟨x, y⟩
  simp [and_comm]

/-! ### Part 1: Lower bound `H k n ≫_k n^(2/3)` (Alon–Erdős) -/

private def badTriples (A : Finset ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (A ×ˢ (A ×ˢ A)).filter (fun t => t.1 < t.2.1 ∧ t.1 + t.2.1 = 2 * t.2.2)

private def badQuads (A : Finset ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (A ×ˢ (A ×ˢ (A ×ˢ A))).filter
    (fun q => q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2 ∧
      q.1 + q.2.2.2 = q.2.1 + q.2.2.1)

private def tripleSet (t : ℕ × ℕ × ℕ) : Finset ℕ :=
  {t.1, t.2.1, t.2.2}

private def quadSet (q : ℕ × ℕ × ℕ × ℕ) : Finset ℕ :=
  {q.1, q.2.1, q.2.2.1, q.2.2.2}

private lemma tripleSet_subset {A : Finset ℕ} {t : ℕ × ℕ × ℕ} (ht : t ∈ badTriples A) :
    tripleSet t ⊆ A := by
  simp only [badTriples, Finset.mem_filter, Finset.mem_product] at ht
  intro x hx
  simp only [tripleSet, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · exact ht.1.1
  · exact ht.1.2.1
  · exact ht.1.2.2

private lemma tripleSet_card {A : Finset ℕ} {t : ℕ × ℕ × ℕ} (ht : t ∈ badTriples A) :
    (tripleSet t).card = 3 := by
  simp only [badTriples, Finset.mem_filter, Finset.mem_product] at ht
  rcases ht with ⟨_, hlt, heq⟩
  have h12 : t.1 ≠ t.2.1 := by omega
  have h13 : t.1 ≠ t.2.2 := by omega
  have h23 : t.2.1 ≠ t.2.2 := by omega
  simp [tripleSet, h12, h13, h23]

private lemma quadSet_subset {A : Finset ℕ} {q : ℕ × ℕ × ℕ × ℕ} (hq : q ∈ badQuads A) :
    quadSet q ⊆ A := by
  simp only [badQuads, Finset.mem_filter, Finset.mem_product] at hq
  intro x hx
  simp only [quadSet, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact hq.1.1
  · exact hq.1.2.1
  · exact hq.1.2.2.1
  · exact hq.1.2.2.2

private lemma quadSet_card {A : Finset ℕ} {q : ℕ × ℕ × ℕ × ℕ} (hq : q ∈ badQuads A) :
    (quadSet q).card = 4 := by
  simp only [badQuads, Finset.mem_filter, Finset.mem_product] at hq
  rcases hq with ⟨_, h1, h2, h3, _⟩
  have h12 : q.1 ≠ q.2.1 := by omega
  have h13 : q.1 ≠ q.2.2.1 := by omega
  have h14 : q.1 ≠ q.2.2.2 := by omega
  have h23 : q.2.1 ≠ q.2.2.1 := by omega
  have h24 : q.2.1 ≠ q.2.2.2 := by omega
  have h34 : q.2.2.1 ≠ q.2.2.2 := by omega
  simp [quadSet, h12, h13, h14, h23, h24, h34]

private lemma card_badTriples_le {A : Finset ℕ} {k : ℕ}
    (hrep : ∀ m, sumRep (A : Set ℕ) m ≤ k) :
    (badTriples A).card ≤ k * A.card := by
  have hsub : badTriples A ⊆
      A.biUnion (fun c =>
        ((A ×ˢ A).filter (fun p : ℕ × ℕ => p.1 + p.2 = 2 * c)).image
          (fun p => (p.1, p.2, c))) := by
    intro t ht
    simp only [badTriples, Finset.mem_filter, Finset.mem_product] at ht
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_product]
    exact ⟨t.2.2, ht.1.2.2, (t.1, t.2.1), ⟨⟨ht.1.1, ht.1.2.1⟩, ht.2.2⟩, rfl⟩
  calc
    (badTriples A).card
      ≤ (A.biUnion (fun c =>
          ((A ×ˢ A).filter (fun p : ℕ × ℕ => p.1 + p.2 = 2 * c)).image
            (fun p => (p.1, p.2, c)))).card := Finset.card_le_card hsub
    _ ≤ ∑ c ∈ A,
          (((A ×ˢ A).filter (fun p : ℕ × ℕ => p.1 + p.2 = 2 * c)).image
            (fun p => (p.1, p.2, c))).card := Finset.card_biUnion_le
    _ ≤ ∑ c ∈ A, ((A ×ˢ A).filter (fun p : ℕ × ℕ => p.1 + p.2 = 2 * c)).card :=
          Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
    _ = ∑ c ∈ A, sumRep (A : Set ℕ) (2 * c) := by
          simp_rw [← sumRep_eq_card_filter]
    _ ≤ ∑ _c ∈ A, k := Finset.sum_le_sum (fun c _ => hrep (2 * c))
    _ = k * A.card := by simp [mul_comm]

private lemma card_badQuads_le {A : Finset ℕ} {k : ℕ}
    (hrep : ∀ m, sumRep (A : Set ℕ) m ≤ k) :
    (badQuads A).card ≤ k * A.card ^ 2 := by
  have hsub : badQuads A ⊆
      (A ×ˢ A).biUnion (fun ad =>
        ((A ×ˢ A).filter (fun bc : ℕ × ℕ => bc.1 + bc.2 = ad.1 + ad.2)).image
          (fun bc => (ad.1, bc.1, bc.2, ad.2))) := by
    intro q hq
    simp only [badQuads, Finset.mem_filter, Finset.mem_product] at hq
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_product]
    exact ⟨(q.1, q.2.2.2), ⟨hq.1.1, hq.1.2.2.2⟩, (q.2.1, q.2.2.1),
      ⟨⟨hq.1.2.1, hq.1.2.2.1⟩, hq.2.2.2.2.symm⟩, rfl⟩
  calc
    (badQuads A).card
      ≤ ((A ×ˢ A).biUnion (fun ad =>
          ((A ×ˢ A).filter (fun bc : ℕ × ℕ => bc.1 + bc.2 = ad.1 + ad.2)).image
            (fun bc => (ad.1, bc.1, bc.2, ad.2)))).card := Finset.card_le_card hsub
    _ ≤ ∑ ad ∈ A ×ˢ A,
          (((A ×ˢ A).filter (fun bc : ℕ × ℕ => bc.1 + bc.2 = ad.1 + ad.2)).image
            (fun bc => (ad.1, bc.1, bc.2, ad.2))).card := Finset.card_biUnion_le
    _ ≤ ∑ ad ∈ A ×ˢ A,
          ((A ×ˢ A).filter (fun bc : ℕ × ℕ => bc.1 + bc.2 = ad.1 + ad.2)).card :=
          Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
    _ = ∑ ad ∈ A ×ˢ A, sumRep (A : Set ℕ) (ad.1 + ad.2) := by
          simp_rw [← sumRep_eq_card_filter]
    _ ≤ ∑ _ad ∈ A ×ˢ A, k := Finset.sum_le_sum (fun ad _ => hrep (ad.1 + ad.2))
    _ = k * A.card ^ 2 := by simp [Finset.card_product, sq, mul_comm]

private lemma isSidon_of_no_bad {A S : Finset ℕ} (hSA : S ⊆ A)
    (h3 : ∀ t ∈ badTriples A, ¬ tripleSet t ⊆ S)
    (h4 : ∀ q ∈ badQuads A, ¬ quadSet q ⊆ S) :
    IsSidon (S : Set ℕ) := by
  intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ hsum
  simp only [Finset.mem_coe] at hi₁ hj₁ hi₂ hj₂
  by_contra hnot
  have hij1 : i₁ ≠ j₁ := fun h => hnot (Or.inl ⟨h, by omega⟩)
  have hij2 : i₁ ≠ j₂ := fun h => hnot (Or.inr ⟨h, by omega⟩)
  have hij3 : i₂ ≠ j₁ := fun h => hnot (Or.inr ⟨by omega, h⟩)
  have hij4 : i₂ ≠ j₂ := fun h => hnot (Or.inl ⟨by omega, h⟩)
  by_cases hi : i₁ = i₂
  · by_cases hj : j₁ < j₂
    · refine h3 (j₁, j₂, i₁) ?_ ?_
      · simp only [badTriples, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hSA hj₁, hSA hj₂, hSA hi₁⟩, hj, by omega⟩
      · intro x hx
        simp only [tripleSet, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
    · have hjlt : j₂ < j₁ := by
        have : j₁ ≠ j₂ := by omega
        omega
      refine h3 (j₂, j₁, i₁) ?_ ?_
      · simp only [badTriples, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hSA hj₂, hSA hj₁, hSA hi₁⟩, hjlt, by omega⟩
      · intro x hx
        simp only [tripleSet, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
  · by_cases hj : j₁ = j₂
    · rcases lt_or_gt_of_ne hi with hilt | higt
      · refine h3 (i₁, i₂, j₁) ?_ ?_
        · simp only [badTriples, Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨hSA hi₁, hSA hi₂, hSA hj₁⟩, hilt, by omega⟩
        · intro x hx
          simp only [tripleSet, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
      · refine h3 (i₂, i₁, j₁) ?_ ?_
        · simp only [badTriples, Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨hSA hi₂, hSA hi₁, hSA hj₁⟩, higt, by omega⟩
        · intro x hx
          simp only [tripleSet, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
    · have hpair : ∀ {u₁ u₂ v₁ v₂ : ℕ},
          u₁ ∈ S → u₂ ∈ S → v₁ ∈ S → v₂ ∈ S →
          u₁ < u₂ → v₁ < v₂ → u₁ + u₂ = v₁ + v₂ → u₁ ≠ v₁ → False := by
        intro u₁ u₂ v₁ v₂ hu₁ hu₂ hv₁ hv₂ hu hv huv hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · refine h4 (u₁, v₁, v₂, u₂) ?_ ?_
          · simp only [badQuads, Finset.mem_filter, Finset.mem_product]
            exact ⟨⟨hSA hu₁, hSA hv₁, hSA hv₂, hSA hu₂⟩, hlt, hv, by omega, huv⟩
          · intro x hx
            simp only [quadSet, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl <;> assumption
        · refine h4 (v₁, u₁, u₂, v₂) ?_ ?_
          · simp only [badQuads, Finset.mem_filter, Finset.mem_product]
            exact ⟨⟨hSA hv₁, hSA hu₁, hSA hu₂, hSA hv₂⟩, hgt, hu, by omega, huv.symm⟩
          · intro x hx
            simp only [quadSet, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl <;> assumption
      rcases lt_or_gt_of_ne hi with hilt | higt <;>
        rcases lt_or_gt_of_ne hj with hjlt | hjgt
      · exact hpair hi₁ hi₂ hj₁ hj₂ hilt hjlt hsum hij1
      · exact hpair hi₁ hi₂ hj₂ hj₁ hilt hjgt (by omega) hij2
      · exact hpair hi₂ hi₁ hj₁ hj₂ higt hjlt (by omega) hij3
      · exact hpair hi₂ hi₁ hj₂ hj₁ higt hjgt (by omega) hij4

private lemma sum_bernoulli_powerset (A : Finset ℕ) (p : ℝ) :
    ∑ S ∈ A.powerset, p ^ S.card * (1 - p) ^ (A.card - S.card) = 1 := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have h1 : ∑ S ∈ s.powerset,
          p ^ S.card * (1 - p) ^ ((insert a s).card - S.card) =
          (1 - p) * ∑ S ∈ s.powerset, p ^ S.card * (1 - p) ^ (s.card - S.card) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun S hS => ?_)
        have hle : S.card ≤ s.card := Finset.card_le_card (Finset.mem_powerset.mp hS)
        rw [Finset.card_insert_of_notMem ha, Nat.succ_sub hle, pow_succ]
        ring
      have h2 : ∑ S ∈ s.powerset.image (insert a),
          p ^ S.card * (1 - p) ^ ((insert a s).card - S.card) =
          p * ∑ S ∈ s.powerset, p ^ S.card * (1 - p) ^ (s.card - S.card) := by
        rw [Finset.sum_image]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun S hS => ?_)
          have haS : a ∉ S := fun h => ha (Finset.mem_powerset.mp hS h)
          rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem haS,
            Nat.succ_sub_succ_eq_sub, pow_succ]
          ring
        · intro S₁ hS₁ S₂ hS₂ heq
          have ha₁ : a ∉ S₁ := fun h => ha (Finset.mem_powerset.mp hS₁ h)
          have ha₂ : a ∉ S₂ := fun h => ha (Finset.mem_powerset.mp hS₂ h)
          have := congrArg (fun X => X.erase a) heq
          simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using this
      rw [h1, h2, ih]
      ring
    · rw [Finset.disjoint_left]
      intro S hS hSim
      simp only [Finset.mem_image] at hSim
      rcases hSim with ⟨T, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hS (Finset.mem_insert_self a T))

private lemma sum_bernoulli_filter_subset (A T : Finset ℕ) (hTA : T ⊆ A) (p : ℝ) :
    ∑ S ∈ A.powerset.filter (fun S => T ⊆ S),
      p ^ S.card * (1 - p) ^ (A.card - S.card) = p ^ T.card := by
  have hbij : ∑ R ∈ (A \ T).powerset,
      p ^ T.card * (p ^ R.card * (1 - p) ^ ((A \ T).card - R.card)) =
      ∑ S ∈ A.powerset.filter (fun S => T ⊆ S),
        p ^ S.card * (1 - p) ^ (A.card - S.card) := by
    refine Finset.sum_bij (fun R _ => R ∪ T) ?_ ?_ ?_ ?_
    · intro R hR
      rw [Finset.mem_powerset] at hR
      rw [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.union_subset (hR.trans Finset.sdiff_subset) hTA, Finset.subset_union_right⟩
    · intro R₁ hR₁ R₂ hR₂ heq
      rw [Finset.mem_powerset] at hR₁ hR₂
      have hd₁ : Disjoint R₁ T := Finset.disjoint_of_subset_left hR₁ Finset.sdiff_disjoint
      have hd₂ : Disjoint R₂ T := Finset.disjoint_of_subset_left hR₂ Finset.sdiff_disjoint
      have := congrArg (fun X => X \ T) heq
      simpa [Finset.union_sdiff_cancel_right hd₁, Finset.union_sdiff_cancel_right hd₂] using this
    · intro S hS
      rw [Finset.mem_filter, Finset.mem_powerset] at hS
      refine ⟨S \ T, ?_, Finset.sdiff_union_of_subset hS.2⟩
      rw [Finset.mem_powerset]
      exact Finset.sdiff_subset_sdiff hS.1 (Finset.Subset.refl T)
    · intro R hR
      rw [Finset.mem_powerset] at hR
      have hd : Disjoint R T := Finset.disjoint_of_subset_left hR Finset.sdiff_disjoint
      rw [Finset.card_union_of_disjoint hd, Finset.card_sdiff, Finset.inter_eq_left.mpr hTA,
        pow_add, Nat.sub_sub, add_comm R.card T.card]
      ring
  rw [← hbij, ← Finset.mul_sum, sum_bernoulli_powerset, mul_one]

private lemma sum_bernoulli_count_contained {ι : Type*} (A : Finset ℕ) (I : Finset ι)
    (f : ι → Finset ℕ) (m : ℕ)
    (hf_sub : ∀ x ∈ I, f x ⊆ A) (hf_card : ∀ x ∈ I, (f x).card = m) (p : ℝ) :
    ∑ S ∈ A.powerset,
      (p ^ S.card * (1 - p) ^ (A.card - S.card)) *
        ((I.filter (fun x => f x ⊆ S)).card : ℝ) = (I.card : ℝ) * p ^ m := by
  have hcast : ∀ S : Finset ℕ,
      ((I.filter (fun x => f x ⊆ S)).card : ℝ) =
        ∑ x ∈ I, if f x ⊆ S then (1 : ℝ) else 0 := by
    intro S
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    split_ifs <;> simp
  simp_rw [hcast, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ x ∈ I,
      ∑ S ∈ A.powerset,
        (p ^ S.card * (1 - p) ^ (A.card - S.card)) *
          (if f x ⊆ S then (1 : ℝ) else 0) = p ^ m := by
    intro x hx
    have hite : ∀ S : Finset ℕ,
        (p ^ S.card * (1 - p) ^ (A.card - S.card)) * (if f x ⊆ S then (1 : ℝ) else 0) =
          if f x ⊆ S then p ^ S.card * (1 - p) ^ (A.card - S.card) else 0 := by
      intro S
      split_ifs <;> ring
    simp_rw [hite, ← Finset.sum_filter]
    rw [sum_bernoulli_filter_subset A (f x) (hf_sub x hx) p, hf_card x hx]
  rw [Finset.sum_congr rfl hinner]
  simp

private lemma exists_sidon_subset_prob {A : Finset ℕ} {k n : ℕ}
    (hk : 1 ≤ k) (hn : 256 * k ≤ n) (hcard : A.card = n)
    (hrep : ∀ m, sumRep (A : Set ℕ) m ≤ k) :
    ∃ S' ⊆ A, IsSidon (S' : Set ℕ) ∧
      (1 / 2 : ℝ) * ((4 * (k : ℝ)) ^ (-(1 : ℝ) / 3) * (n : ℝ) ^ (2 / 3 : ℝ)) ≤ (S'.card : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 1 ≤ n := by omega
    positivity
  have h4kn_pos : (0 : ℝ) < 4 * (k : ℝ) * (n : ℝ) := by positivity
  set p : ℝ := (4 * (k : ℝ) * (n : ℝ)) ^ (-(1 : ℝ) / 3)
  have hp_pos : 0 < p := Real.rpow_pos_of_pos h4kn_pos _
  have hp3 : p ^ 3 = (4 * (k : ℝ) * (n : ℝ))⁻¹ := by
    calc
      p ^ 3 = ((4 * (k : ℝ) * (n : ℝ)) ^ (-(1 : ℝ) / 3)) ^ ((3 : ℕ) : ℝ) :=
        (Real.rpow_natCast _ 3).symm
      _ = (4 * (k : ℝ) * (n : ℝ)) ^ ((-(1 : ℝ) / 3) * ((3 : ℕ) : ℝ)) :=
        (Real.rpow_mul h4kn_pos.le _ _).symm
      _ = (4 * (k : ℝ) * (n : ℝ)) ^ (-1 : ℝ) := by norm_num
      _ = (4 * (k : ℝ) * (n : ℝ))⁻¹ := Real.rpow_neg_one _
  have h4kn_gt_one : (1 : ℝ) < 4 * (k : ℝ) * (n : ℝ) := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hn1 : (256 : ℝ) ≤ (n : ℝ) := by
      have : 256 ≤ n := by omega
      exact_mod_cast this
    nlinarith
  have hp_lt_one : p < 1 := by
    by_contra hge
    push Not at hge
    have h1 : (1 : ℝ) ≤ p ^ 3 := one_le_pow₀ hge
    rw [hp3] at h1
    have hinv : (4 * (k : ℝ) * (n : ℝ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ h4kn_gt_one
    linarith
  have h1mp_pos : 0 < 1 - p := by linarith
  have hpn_eq : p * (n : ℝ) = (4 * (k : ℝ)) ^ (-(1 : ℝ) / 3) * (n : ℝ) ^ (2 / 3 : ℝ) := by
    have h4k_pos : (0 : ℝ) < 4 * (k : ℝ) := by positivity
    calc
      p * (n : ℝ)
        = ((4 * (k : ℝ)) ^ (-(1 : ℝ) / 3) * (n : ℝ) ^ (-(1 : ℝ) / 3)) * (n : ℝ) ^ (1 : ℝ) := by
          rw [show p = (4 * (k : ℝ) * (n : ℝ)) ^ (-(1 : ℝ) / 3) from rfl,
            Real.mul_rpow h4k_pos.le hn_pos.le, Real.rpow_one]
      _ = (4 * (k : ℝ)) ^ (-(1 : ℝ) / 3) *
            ((n : ℝ) ^ (-(1 : ℝ) / 3) * (n : ℝ) ^ (1 : ℝ)) := by ring
      _ = (4 * (k : ℝ)) ^ (-(1 : ℝ) / 3) * (n : ℝ) ^ (-(1 : ℝ) / 3 + 1) := by
          rw [← Real.rpow_add hn_pos]
      _ = (4 * (k : ℝ)) ^ (-(1 : ℝ) / 3) * (n : ℝ) ^ (2 / 3 : ℝ) := by norm_num
  have hpn_ge_4 : (4 : ℝ) ≤ p * (n : ℝ) := by
    have hpn_pos : 0 < p * (n : ℝ) := mul_pos hp_pos hn_pos
    have hcube : (64 : ℝ) ≤ (p * (n : ℝ)) ^ 3 := by
      have hnk : (256 : ℝ) * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
      have hsq : 256 * (k : ℝ) * (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      have hcub : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by nlinarith
      have h1 : (p * (n : ℝ)) ^ 3 = (n : ℝ) ^ 3 / (4 * (k : ℝ) * (n : ℝ)) := by
        rw [mul_pow, hp3, inv_mul_eq_div]
      rw [h1, le_div_iff₀ h4kn_pos]
      linarith
    by_contra hlt
    push Not at hlt
    have : (p * (n : ℝ)) ^ 3 < 4 ^ 3 := pow_lt_pow_left₀ hlt hpn_pos.le (by norm_num)
    norm_num at this
    linarith
  let w : Finset ℕ → ℝ := fun S => p ^ S.card * (1 - p) ^ (A.card - S.card)
  let c3 : Finset ℕ → Finset (ℕ × ℕ × ℕ) :=
    fun S => (badTriples A).filter (fun t => tripleSet t ⊆ S)
  let c4 : Finset ℕ → Finset (ℕ × ℕ × ℕ × ℕ) :=
    fun S => (badQuads A).filter (fun q => quadSet q ⊆ S)
  let X : Finset ℕ → ℝ := fun S => (S.card : ℝ) - ((c3 S).card : ℝ) - ((c4 S).card : ℝ)
  have hE1 : ∑ S ∈ A.powerset, w S * (S.card : ℝ) = p * (n : ℝ) := by
    have h := sum_bernoulli_count_contained A A (fun a => {a}) 1
      (fun a ha => Finset.singleton_subset_iff.mpr ha)
      (fun _ _ => Finset.card_singleton _) p
    have hcongr : ∑ S ∈ A.powerset, w S * (S.card : ℝ) =
        ∑ S ∈ A.powerset, w S * ((A.filter (fun a => ({a} : Finset ℕ) ⊆ S)).card : ℝ) := by
      refine Finset.sum_congr rfl (fun S hS => ?_)
      have hSA : S ⊆ A := Finset.mem_powerset.mp hS
      have hfilt : A.filter (fun a => ({a} : Finset ℕ) ⊆ S) = S := by
        ext a
        simp only [Finset.mem_filter, Finset.singleton_subset_iff]
        exact ⟨fun h => h.2, fun h => ⟨hSA h, h⟩⟩
      rw [hfilt]
    rw [hcongr, h, hcard, pow_one, mul_comm]
  have hE3 : ∑ S ∈ A.powerset, w S * ((c3 S).card : ℝ) = ((badTriples A).card : ℝ) * p ^ 3 :=
    sum_bernoulli_count_contained A (badTriples A) tripleSet 3
      (fun _ ht => tripleSet_subset ht) (fun _ ht => tripleSet_card ht) p
  have hE4 : ∑ S ∈ A.powerset, w S * ((c4 S).card : ℝ) = ((badQuads A).card : ℝ) * p ^ 4 :=
    sum_bernoulli_count_contained A (badQuads A) quadSet 4
      (fun _ hq => quadSet_subset hq) (fun _ hq => quadSet_card hq) p
  have hB3_bound : ((badTriples A).card : ℝ) * p ^ 3 ≤ 1 / 4 := by
    have hb : ((badTriples A).card : ℝ) ≤ (k : ℝ) * (n : ℝ) := by
      have := card_badTriples_le hrep
      rw [hcard] at this
      exact_mod_cast this
    have h1 : ((badTriples A).card : ℝ) * p ^ 3 ≤ ((k : ℝ) * (n : ℝ)) * p ^ 3 :=
      mul_le_mul_of_nonneg_right hb (pow_nonneg hp_pos.le 3)
    rw [hp3] at h1
    have hsimp : ((k : ℝ) * (n : ℝ)) * (4 * (k : ℝ) * (n : ℝ))⁻¹ = 1 / 4 := by
      field_simp
    rw [hp3]
    linarith
  have hB4_bound : ((badQuads A).card : ℝ) * p ^ 4 ≤ (1 / 4 : ℝ) * (p * (n : ℝ)) := by
    have hb : ((badQuads A).card : ℝ) ≤ (k : ℝ) * (n : ℝ) ^ 2 := by
      have := card_badQuads_le hrep
      rw [hcard] at this
      exact_mod_cast this
    have h1 : ((badQuads A).card : ℝ) * p ^ 4 ≤ ((k : ℝ) * (n : ℝ) ^ 2) * p ^ 4 :=
      mul_le_mul_of_nonneg_right hb (pow_nonneg hp_pos.le 4)
    have hp4 : p ^ 4 = (4 * (k : ℝ) * (n : ℝ))⁻¹ * p := by
      rw [pow_succ, hp3]
    rw [hp4] at h1
    have hsimp : ((k : ℝ) * (n : ℝ) ^ 2) * ((4 * (k : ℝ) * (n : ℝ))⁻¹ * p) =
        (1 / 4 : ℝ) * (p * (n : ℝ)) := by
      field_simp
    rw [hp4]
    linarith
  have hEX : (1 / 2 : ℝ) * (p * (n : ℝ)) ≤ ∑ S ∈ A.powerset, w S * X S := by
    have hsplit : ∑ S ∈ A.powerset, w S * X S =
        (∑ S ∈ A.powerset, w S * (S.card : ℝ)) -
        (∑ S ∈ A.powerset, w S * ((c3 S).card : ℝ)) -
        (∑ S ∈ A.powerset, w S * ((c4 S).card : ℝ)) := by
      simp only [X, mul_sub, Finset.sum_sub_distrib]
    rw [hsplit, hE1, hE3, hE4]
    linarith
  have hexS : ∃ S ∈ A.powerset, (1 / 2 : ℝ) * (p * (n : ℝ)) ≤ X S := by
    by_contra hall
    push Not at hall
    have hlt : ∑ S ∈ A.powerset, w S * X S <
        ∑ S ∈ A.powerset, w S * ((1 / 2 : ℝ) * (p * (n : ℝ))) := by
      refine Finset.sum_lt_sum_of_nonempty ⟨∅, Finset.empty_mem_powerset A⟩ (fun S hS => ?_)
      have hw_pos : 0 < w S := mul_pos (pow_pos hp_pos _) (pow_pos h1mp_pos _)
      exact mul_lt_mul_of_pos_left (hall S hS) hw_pos
    rw [← Finset.sum_mul, sum_bernoulli_powerset, one_mul] at hlt
    linarith
  rcases hexS with ⟨S, hS_mem, hXS⟩
  have hSA : S ⊆ A := Finset.mem_powerset.mp hS_mem
  let D3 : Finset ℕ := (c3 S).image (fun t => t.1)
  let D4 : Finset ℕ := (c4 S).image (fun q => q.1)
  let S' : Finset ℕ := S \ (D3 ∪ D4)
  refine ⟨S', Finset.sdiff_subset.trans hSA, ?_, ?_⟩
  · refine isSidon_of_no_bad (Finset.sdiff_subset.trans hSA) ?_ ?_
    · intro t ht hsub
      have htS : t ∈ c3 S := by
        simp only [c3, Finset.mem_filter]
        exact ⟨ht, hsub.trans Finset.sdiff_subset⟩
      have ht1_in_D : t.1 ∈ D3 ∪ D4 :=
        Finset.mem_union_left D4 (Finset.mem_image_of_mem _ htS)
      have ht1_in_S' : t.1 ∈ S' := hsub (by simp [tripleSet])
      exact (Finset.mem_sdiff.mp ht1_in_S').2 ht1_in_D
    · intro q hq hsub
      have hqS : q ∈ c4 S := by
        simp only [c4, Finset.mem_filter]
        exact ⟨hq, hsub.trans Finset.sdiff_subset⟩
      have hq1_in_D : q.1 ∈ D3 ∪ D4 :=
        Finset.mem_union_right D3 (Finset.mem_image_of_mem _ hqS)
      have hq1_in_S' : q.1 ∈ S' := hsub (by simp [quadSet])
      exact (Finset.mem_sdiff.mp hq1_in_S').2 hq1_in_D
  · have hcov : S ⊆ S' ∪ (D3 ∪ D4) := by
      intro x hx
      by_cases hxD : x ∈ D3 ∪ D4
      · exact Finset.mem_union_right _ hxD
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxD⟩)
    have hcard_nat : S.card ≤ S'.card + (c3 S).card + (c4 S).card := by
      calc
        S.card ≤ (S' ∪ (D3 ∪ D4)).card := Finset.card_le_card hcov
        _ ≤ S'.card + (D3 ∪ D4).card := Finset.card_union_le _ _
        _ ≤ S'.card + (D3.card + D4.card) :=
          Nat.add_le_add_left (Finset.card_union_le _ _) _
        _ ≤ S'.card + ((c3 S).card + (c4 S).card) :=
          Nat.add_le_add_left (Nat.add_le_add Finset.card_image_le Finset.card_image_le) _
        _ = S'.card + (c3 S).card + (c4 S).card := by omega
    have hcard_real : (S.card : ℝ) ≤ (S'.card : ℝ) + ((c3 S).card : ℝ) + ((c4 S).card : ℝ) := by
      exact_mod_cast hcard_nat
    rw [← hpn_eq]
    linarith

/-- Alon and Erdős [AlEr85] proved that $H_k(n) \gg_k n^{2/3}$. -/
theorem erdos_772.variants.alon_erdos (k : ℕ) (hk : 1 ≤ k) :
    ∃ c > 0, ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ (2 / 3 : ℝ) ≤ H k n := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  refine ⟨(1 / 4 : ℝ) * (4 * (k : ℝ)) ^ (-(1 : ℝ) / 3), by positivity, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨256 * k, fun n hn => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 1 ≤ n := by omega
    positivity
  set M_real : ℝ := (4 * (k : ℝ)) ^ (-(1 : ℝ) / 3) * (n : ℝ) ^ (2 / 3 : ℝ)
  have hM_ge_4 : (4 : ℝ) ≤ M_real := by
    have h4k_pos : (0 : ℝ) < 4 * (k : ℝ) := by positivity
    have hM_pos : 0 < M_real := by positivity
    have hcube : (64 : ℝ) ≤ M_real ^ 3 := by
      have hM3 : M_real ^ 3 = (n : ℝ) ^ 2 / (4 * (k : ℝ)) := by
        have h1 : ((4 * (k : ℝ)) ^ (-(1 : ℝ) / 3)) ^ (3 : ℕ) = (4 * (k : ℝ))⁻¹ := by
          calc
            ((4 * (k : ℝ)) ^ (-(1 : ℝ) / 3)) ^ (3 : ℕ)
              = ((4 * (k : ℝ)) ^ (-(1 : ℝ) / 3)) ^ ((3 : ℕ) : ℝ) :=
                (Real.rpow_natCast _ 3).symm
            _ = (4 * (k : ℝ)) ^ ((-(1 : ℝ) / 3) * ((3 : ℕ) : ℝ)) :=
                (Real.rpow_mul h4k_pos.le _ _).symm
            _ = (4 * (k : ℝ)) ^ (-1 : ℝ) := by norm_num
            _ = (4 * (k : ℝ))⁻¹ := Real.rpow_neg_one _
        have h2 : ((n : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) = (n : ℝ) ^ 2 := by
          calc
            ((n : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℕ)
              = ((n : ℝ) ^ (2 / 3 : ℝ)) ^ ((3 : ℕ) : ℝ) :=
                (Real.rpow_natCast _ 3).symm
            _ = (n : ℝ) ^ ((2 / 3 : ℝ) * ((3 : ℕ) : ℝ)) :=
                (Real.rpow_mul hn_pos.le _ _).symm
            _ = (n : ℝ) ^ ((2 : ℕ) : ℝ) := by norm_num
            _ = (n : ℝ) ^ (2 : ℕ) := Real.rpow_natCast _ 2
        rw [mul_pow, h1, h2, inv_mul_eq_div]
      rw [hM3, le_div_iff₀ h4k_pos]
      have hnk : (256 : ℝ) * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      nlinarith
    by_contra hlt
    push Not at hlt
    have : M_real ^ 3 < 4 ^ 3 := pow_lt_pow_left₀ hlt hM_pos.le (by norm_num)
    norm_num at this
    linarith
  have hM_le_n : M_real ≤ (n : ℝ) := by
    have h4k_ge_1 : (1 : ℝ) ≤ 4 * (k : ℝ) := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have h1 : (4 * (k : ℝ)) ^ (-(1 : ℝ) / 3) ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have h3 : (1 : ℝ) < ((4 * (k : ℝ)) ^ (-(1 : ℝ) / 3)) ^ (3 : ℕ) :=
        one_lt_pow₀ hgt (by norm_num)
      have heq : ((4 * (k : ℝ)) ^ (-(1 : ℝ) / 3)) ^ (3 : ℕ) = (4 * (k : ℝ))⁻¹ := by
        calc
          ((4 * (k : ℝ)) ^ (-(1 : ℝ) / 3)) ^ (3 : ℕ)
            = ((4 * (k : ℝ)) ^ (-(1 : ℝ) / 3)) ^ ((3 : ℕ) : ℝ) :=
              (Real.rpow_natCast _ 3).symm
          _ = (4 * (k : ℝ)) ^ ((-(1 : ℝ) / 3) * ((3 : ℕ) : ℝ)) :=
              (Real.rpow_mul (by positivity) _ _).symm
          _ = (4 * (k : ℝ)) ^ (-1 : ℝ) := by norm_num
          _ = (4 * (k : ℝ))⁻¹ := Real.rpow_neg_one _
      rw [heq] at h3
      have hinv : (4 * (k : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h4k_ge_1
      linarith
    have h2 : (n : ℝ) ^ (2 / 3 : ℝ) ≤ (n : ℝ) := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
        have : 1 ≤ n := by omega
        exact_mod_cast this
      calc
        (n : ℝ) ^ (2 / 3 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
        _ = (n : ℝ) := Real.rpow_one _
    calc
      M_real = (4 * (k : ℝ)) ^ (-(1 : ℝ) / 3) * (n : ℝ) ^ (2 / 3 : ℝ) := rfl
      _ ≤ 1 * (n : ℝ) := mul_le_mul h1 h2 (by positivity) (by norm_num)
      _ = (n : ℝ) := one_mul _
  set r : ℕ := ⌊(1 / 2 : ℝ) * M_real⌋₊
  have hr_le_n : r ≤ n := by
    have hcast : (r : ℝ) ≤ (n : ℝ) := by
      calc
        (r : ℝ) ≤ (1 / 2 : ℝ) * M_real := Nat.floor_le (by positivity)
        _ ≤ M_real := by linarith
        _ ≤ (n : ℝ) := hM_le_n
    exact_mod_cast hcast
  have hr_mem : r ∈ {r | r ≤ n ∧ ∀ A : Finset ℕ, A.card = n → (∀ m, sumRep A m ≤ k) →
      ∃ S ⊆ A, IsSidon (S : Set ℕ) ∧ r ≤ S.card} := by
    refine ⟨hr_le_n, fun A hcard hrep => ?_⟩
    rcases exists_sidon_subset_prob hk hn hcard hrep with ⟨S', hS'A, hSidon, hS'card⟩
    refine ⟨S', hS'A, hSidon, ?_⟩
    have hcast : (r : ℝ) ≤ (S'.card : ℝ) :=
      (Nat.floor_le (by positivity)).trans hS'card
    exact_mod_cast hcast
  have hbdd : BddAbove {r | r ≤ n ∧ ∀ A : Finset ℕ, A.card = n → (∀ m, sumRep A m ≤ k) →
      ∃ S ⊆ A, IsSidon (S : Set ℕ) ∧ r ≤ S.card} :=
    ⟨n, fun _ h => h.1⟩
  have hr_le_H : r ≤ H k n := le_csSup hbdd hr_mem
  have hr_le_H_real : (r : ℝ) ≤ (H k n : ℝ) := by exact_mod_cast hr_le_H
  have hfloor_lb : (1 / 2 : ℝ) * M_real - 1 < (r : ℝ) := Nat.sub_one_lt_floor _
  have hgoal : (1 / 4 : ℝ) * M_real ≤ (r : ℝ) := by linarith
  calc
    (1 / 4 : ℝ) * (4 * (k : ℝ)) ^ (-(1 : ℝ) / 3) * (n : ℝ) ^ (2 / 3 : ℝ)
      = (1 / 4 : ℝ) * M_real := by simp only [M_real]; ring
    _ ≤ (r : ℝ) := hgoal
    _ ≤ (H k n : ℝ) := hr_le_H_real

/-! ### Part 2: Upper bound `H k n ≪ n^(2/3)` for `k ≥ 4` (Erdős) -/

private lemma two_pow_add_eq_of_le {a b c d : ℕ} (hab : a ≤ b) (hcd : c ≤ d)
    (h : 2 ^ a + 2 ^ b = 2 ^ c + 2 ^ d) : a = c ∧ b = d := by
  have hbd : b = d := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hab
      have h2 : 2 ^ (b + 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hlt
      have h3 : 0 < 2 ^ c := Nat.pos_of_ne_zero (by positivity)
      rw [pow_succ'] at h2
      omega
    · have h1 : 2 ^ c ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hcd
      have h2 : 2 ^ (d + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hgt
      have h3 : 0 < 2 ^ a := Nat.pos_of_ne_zero (by positivity)
      rw [pow_succ'] at h2
      omega
  subst hbd
  have hac : 2 ^ a = 2 ^ c := by omega
  exact ⟨Nat.pow_right_injective (by norm_num : 2 ≤ 2) hac, rfl⟩

private lemma two_pow_add_eq {a b c d : ℕ} (h : 2 ^ a + 2 ^ b = 2 ^ c + 2 ^ d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rcases le_total a b with hab | hba <;> rcases le_total c d with hcd | hdc
  · exact Or.inl (two_pow_add_eq_of_le hab hcd h)
  · have := two_pow_add_eq_of_le hab hdc (by omega)
    exact Or.inr ⟨this.1, this.2⟩
  · have := two_pow_add_eq_of_le hba hcd (by omega)
    exact Or.inr ⟨this.2, this.1⟩
  · have := two_pow_add_eq_of_le hba hdc (by omega)
    exact Or.inl ⟨this.2, this.1⟩

private lemma mul_add_eq_iff {q₁ r₁ q₂ r₂ M : ℕ} (hr₁ : r₁ < M) (hr₂ : r₂ < M)
    (h : q₁ * M + r₁ = q₂ * M + r₂) : q₁ = q₂ ∧ r₁ = r₂ := by
  have hq : q₁ = q₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (q₁ + 1) * M ≤ q₂ * M := Nat.mul_le_mul_right M hlt
      nlinarith
    · have : (q₂ + 1) * M ≤ q₁ * M := Nat.mul_le_mul_right M hgt
      nlinarith
  exact ⟨hq, by subst hq; omega⟩

private def gridEnc (b : ℕ) (p : ℕ × ℕ) : ℕ :=
  2 ^ p.1 * 2 ^ (b + 1) + 2 ^ p.2

private lemma gridEnc_injOn (a b : ℕ) :
    Set.InjOn (gridEnc b) ((Finset.range a ×ˢ Finset.range b : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
  intro p₁ hp₁ p₂ hp₂ heq
  simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hp₁ hp₂
  have hr₁ : 2 ^ p₁.2 < 2 ^ (b + 1) :=
    Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hr₂ : 2 ^ p₂.2 < 2 ^ (b + 1) :=
    Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hsplit := mul_add_eq_iff hr₁ hr₂ heq
  have h1 : p₁.1 = p₂.1 := Nat.pow_right_injective (by norm_num : 2 ≤ 2) hsplit.1
  have h2 : p₁.2 = p₂.2 := Nat.pow_right_injective (by norm_num : 2 ≤ 2) hsplit.2
  exact Prod.ext h1 h2

private lemma sumRep_grid_le_four {a b : ℕ} {A : Finset ℕ}
    (hAP : A ⊆ (Finset.range a ×ˢ Finset.range b).image (gridEnc b)) (m : ℕ) :
    sumRep (A : Set ℕ) m ≤ 4 := by
  rw [sumRep_eq_card_filter]
  set F : Finset (ℕ × ℕ) := (A ×ˢ A).filter (fun xy => xy.1 + xy.2 = m)
  by_cases hne : F.Nonempty
  · rcases hne with ⟨⟨x₀, y₀⟩, hxy₀⟩
    simp only [F, Finset.mem_filter, Finset.mem_product] at hxy₀
    have hx₀P := Finset.mem_image.mp (hAP hxy₀.1.1)
    have hy₀P := Finset.mem_image.mp (hAP hxy₀.1.2)
    rcases hx₀P with ⟨⟨i₁, j₁⟩, hij₁, rfl⟩
    rcases hy₀P with ⟨⟨i₂, j₂⟩, hij₂, rfl⟩
    simp only [Finset.mem_product, Finset.mem_range] at hij₁ hij₂
    let Q : Finset (ℕ × ℕ) :=
      {(gridEnc b (i₁, j₁), gridEnc b (i₂, j₂)),
       (gridEnc b (i₁, j₂), gridEnc b (i₂, j₁)),
       (gridEnc b (i₂, j₁), gridEnc b (i₁, j₂)),
       (gridEnc b (i₂, j₂), gridEnc b (i₁, j₁))}
    have hFQ : F ⊆ Q := by
      intro ⟨x, y⟩ hxy
      simp only [F, Finset.mem_filter, Finset.mem_product] at hxy
      rcases Finset.mem_image.mp (hAP hxy.1.1) with ⟨⟨i₃, j₃⟩, hij₃, rfl⟩
      rcases Finset.mem_image.mp (hAP hxy.1.2) with ⟨⟨i₄, j₄⟩, hij₄, rfl⟩
      simp only [Finset.mem_product, Finset.mem_range] at hij₃ hij₄
      have hsum : (2 ^ i₃ + 2 ^ i₄) * 2 ^ (b + 1) + (2 ^ j₃ + 2 ^ j₄) =
          (2 ^ i₁ + 2 ^ i₂) * 2 ^ (b + 1) + (2 ^ j₁ + 2 ^ j₂) := by
        have heq : gridEnc b (i₃, j₃) + gridEnc b (i₄, j₄) =
            gridEnc b (i₁, j₁) + gridEnc b (i₂, j₂) := by
          omega
        simp only [gridEnc] at heq
        linarith
      have hr34 : 2 ^ j₃ + 2 ^ j₄ < 2 ^ (b + 1) := by
        have h3 : 2 ^ j₃ < 2 ^ b := Nat.pow_lt_pow_right (by norm_num) hij₃.2
        have h4 : 2 ^ j₄ < 2 ^ b := Nat.pow_lt_pow_right (by norm_num) hij₄.2
        rw [pow_succ']
        omega
      have hr12 : 2 ^ j₁ + 2 ^ j₂ < 2 ^ (b + 1) := by
        have h1 : 2 ^ j₁ < 2 ^ b := Nat.pow_lt_pow_right (by norm_num) hij₁.2
        have h2 : 2 ^ j₂ < 2 ^ b := Nat.pow_lt_pow_right (by norm_num) hij₂.2
        rw [pow_succ']
        omega
      have hsplit := mul_add_eq_iff hr34 hr12 hsum
      have hi := two_pow_add_eq hsplit.1
      have hj := two_pow_add_eq hsplit.2
      simp only [Q, Finset.mem_insert, Finset.mem_singleton]
      rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    have hQcard : Q.card ≤ 4 := by
      calc
        Q.card ≤ ({(gridEnc b (i₁, j₂), gridEnc b (i₂, j₁)),
            (gridEnc b (i₂, j₁), gridEnc b (i₁, j₂)),
            (gridEnc b (i₂, j₂), gridEnc b (i₁, j₁))} : Finset (ℕ × ℕ)).card + 1 :=
          Finset.card_insert_le _ _
        _ ≤ ({(gridEnc b (i₂, j₁), gridEnc b (i₁, j₂)),
            (gridEnc b (i₂, j₂), gridEnc b (i₁, j₁))} : Finset (ℕ × ℕ)).card + 1 + 1 :=
          Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ ≤ ({(gridEnc b (i₂, j₂), gridEnc b (i₁, j₁))} : Finset (ℕ × ℕ)).card + 1 + 1 + 1 :=
          Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1
        _ = 4 := by simp
    exact (Finset.card_le_card hFQ).trans hQcard
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

private lemma sq_sum_le_card_mul_sum_sq_real (s : Finset ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have hnonneg : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hexpand : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * ((s.card : ℝ) * ∑ i ∈ s, f i ^ 2) - 2 * (∑ i ∈ s, f i) ^ 2 := by
    have h1 : ∀ i j, (f i - f j) ^ 2 = f i ^ 2 + f j ^ 2 - 2 * (f i * f j) := fun i j => by ring
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, sq]
    ring
  linarith

private lemma sidon_grid_card_sq_le {a b : ℕ} {U : Finset ℕ}
    (hUP : U ⊆ (Finset.range a ×ˢ Finset.range b).image (gridEnc b))
    (hSidon : IsSidon (U : Set ℕ)) :
    (U.card : ℝ) ^ 2 ≤ (b : ℝ) * ((a : ℝ) ^ 2 + (U.card : ℝ)) := by
  let E : Finset (ℕ × ℕ) := (Finset.range a ×ˢ Finset.range b).filter (fun p => gridEnc b p ∈ U)
  have hEU : E.image (gridEnc b) = U := by
    ext x
    simp only [Finset.mem_image, E, Finset.mem_filter]
    constructor
    · rintro ⟨p, ⟨_, hpU⟩, rfl⟩
      exact hpU
    · intro hxU
      rcases Finset.mem_image.mp (hUP hxU) with ⟨p, hp, rfl⟩
      exact ⟨p, ⟨hp, hxU⟩, rfl⟩
  have hEcard : E.card = U.card := by
    rw [← hEU, Finset.card_image_of_injOn]
    exact (gridEnc_injOn a b).mono (by
      intro p hp
      exact Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).1)
  have hrect : ∀ {i₁ i₂ j₁ j₂ : ℕ}, i₁ ≠ i₂ → j₁ ≠ j₂ →
      (i₁, j₁) ∈ E → (i₁, j₂) ∈ E → (i₂, j₁) ∈ E → (i₂, j₂) ∈ E → False := by
    intro i₁ i₂ j₁ j₂ hi hj h11 h12 h21 h22
    have hmem11 : gridEnc b (i₁, j₁) ∈ (U : Set ℕ) := (Finset.mem_filter.mp h11).2
    have hmem12 : gridEnc b (i₁, j₂) ∈ (U : Set ℕ) := (Finset.mem_filter.mp h12).2
    have hmem21 : gridEnc b (i₂, j₁) ∈ (U : Set ℕ) := (Finset.mem_filter.mp h21).2
    have hmem22 : gridEnc b (i₂, j₂) ∈ (U : Set ℕ) := (Finset.mem_filter.mp h22).2
    have hsum : gridEnc b (i₁, j₁) + gridEnc b (i₂, j₂) =
        gridEnc b (i₁, j₂) + gridEnc b (i₂, j₁) := by
      simp only [gridEnc]
      ring
    have hinj := gridEnc_injOn a b
    rcases hSidon _ hmem11 _ hmem12 _ hmem22 _ hmem21 hsum with ⟨heq, _⟩ | ⟨heq, _⟩
    · have hp := hinj (Finset.mem_filter.mp h11).1 (Finset.mem_filter.mp h12).1 heq
      exact hj (congrArg Prod.snd hp)
    · have hp := hinj (Finset.mem_filter.mp h11).1 (Finset.mem_filter.mp h21).1 heq
      exact hi (congrArg Prod.fst hp)
  let N : ℕ → Finset ℕ := fun j => (Finset.range a).filter (fun i => (i, j) ∈ E)
  have hsumN : ∑ j ∈ Finset.range b, (N j).card = E.card := by
    have h1 : E.card = ∑ p ∈ Finset.range a ×ˢ Finset.range b, if p ∈ E then 1 else 0 := by
      rw [← Finset.card_filter]
      congr 1
      ext p
      simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨(Finset.mem_filter.mp h).1, h⟩, fun h => h.2⟩
    rw [h1, Finset.sum_product_right]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.card_filter]
  have hdisj : Set.PairwiseDisjoint (Finset.range b : Set ℕ) (fun j => (N j).offDiag) := by
    intro j₁ _ j₂ _ hne
    change Disjoint (N j₁).offDiag (N j₂).offDiag
    rw [Finset.disjoint_left]
    intro ⟨i₁, i₂⟩ h1 h2
    simp only [Finset.mem_offDiag, N, Finset.mem_filter] at h1 h2
    exact hrect h1.2.2 hne h1.1.2 h2.1.2 h1.2.1.2 h2.2.1.2
  have hoff_sub : (Finset.range b).biUnion (fun j => (N j).offDiag) ⊆ (Finset.range a).offDiag := by
    intro ⟨i₁, i₂⟩ h
    simp only [Finset.mem_biUnion, Finset.mem_offDiag, N, Finset.mem_filter] at h ⊢
    rcases h with ⟨j, _, ⟨hi₁, _⟩, ⟨hi₂, _⟩, hne⟩
    exact ⟨hi₁, hi₂, hne⟩
  have hsum_off : ∑ j ∈ Finset.range b, ((N j).card * (N j).card - (N j).card) ≤ a * a := by
    calc
      ∑ j ∈ Finset.range b, ((N j).card * (N j).card - (N j).card)
        = ∑ j ∈ Finset.range b, (N j).offDiag.card := by
          simp_rw [Finset.offDiag_card]
      _ = ((Finset.range b).biUnion (fun j => (N j).offDiag)).card :=
          (Finset.card_biUnion hdisj).symm
      _ ≤ (Finset.range a).offDiag.card := Finset.card_le_card hoff_sub
      _ = a * a - a := by rw [Finset.offDiag_card, Finset.card_range]
      _ ≤ a * a := Nat.sub_le _ _
  have hsum_sq_nat : ∑ j ∈ Finset.range b, (N j).card * (N j).card ≤ a * a + E.card := by
    have hsplit : ∑ j ∈ Finset.range b, (N j).card * (N j).card =
        (∑ j ∈ Finset.range b, ((N j).card * (N j).card - (N j).card)) +
        (∑ j ∈ Finset.range b, (N j).card) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      exact (Nat.sub_add_cancel (Nat.le_mul_self (N j).card)).symm
    rw [hsplit, hsumN]
    exact Nat.add_le_add_right hsum_off E.card
  have hsum_sq_real : ∑ j ∈ Finset.range b, ((N j).card : ℝ) ^ 2 ≤ (a : ℝ) ^ 2 + (U.card : ℝ) := by
    have hcast : ((∑ j ∈ Finset.range b, (N j).card * (N j).card : ℕ) : ℝ) ≤
        ((a * a + E.card : ℕ) : ℝ) := by exact_mod_cast hsum_sq_nat
    simp only [Nat.cast_sum, Nat.cast_add, Nat.cast_mul, hEcard] at hcast
    simp_rw [← sq] at hcast
    exact hcast
  have hcs := sq_sum_le_card_mul_sum_sq_real (Finset.range b) (fun j => ((N j).card : ℝ))
  have hsumN_real : ∑ j ∈ Finset.range b, ((N j).card : ℝ) = (U.card : ℝ) := by
    rw [← hEcard, ← hsumN, Nat.cast_sum]
  rw [hsumN_real, Finset.card_range] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_left hsum_sq_real (Nat.cast_nonneg b))

/-- Erdős [Er84d] proved that $H_k(n) \ll n^{2/3}$, where the implied constant is absolute.

Since $1_A\ast 1_A$ counts ordered pairs, the bound needs $k\geq 4$: the construction of
Erdős has at most two unordered representations of each sum, hence at most four ordered ones,
while $k\leq 2$ forces $A$ itself to be Sidon and so $H_k(n)=n$. For $k=3$ the only collisions
are $a+b=2c$, so the Sidon subsets of $A$ are its $3$-term-progression-free subsets, which have
size $n^{1-o(1)}$, and the bound fails there too. -/
theorem erdos_772.variants.upper_bound :
    ∃ C : ℝ, ∀ k ≥ 4, ∀ᶠ n : ℕ in atTop,
      (H k n : ℝ) ≤ C * (n : ℝ) ^ (2 / 3 : ℝ) := by
  refine ⟨4, fun k hk => ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨1, fun n hn => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set t : ℝ := (n : ℝ) ^ (1 / 3 : ℝ)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hn_pos _
  have ht_ge_1 : (1 : ℝ) ≤ t := Real.one_le_rpow hn1 (by norm_num)
  have ht2 : t ^ 2 = (n : ℝ) ^ (2 / 3 : ℝ) := by
    calc
      t ^ 2 = ((n : ℝ) ^ (1 / 3 : ℝ)) ^ ((2 : ℕ) : ℝ) := (Real.rpow_natCast _ 2).symm
      _ = (n : ℝ) ^ ((1 / 3 : ℝ) * ((2 : ℕ) : ℝ)) := (Real.rpow_mul hn_pos.le _ _).symm
      _ = (n : ℝ) ^ (2 / 3 : ℝ) := by norm_num
  have ht3 : t * t ^ 2 = (n : ℝ) := by
    calc
      t * t ^ 2 = (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) := by rw [ht2]
      _ = (n : ℝ) ^ ((1 / 3 : ℝ) + (2 / 3 : ℝ)) := by rw [← Real.rpow_add hn_pos]
      _ = (n : ℝ) ^ (1 : ℝ) := by norm_num
      _ = (n : ℝ) := Real.rpow_one _
  set a : ℕ := ⌈t⌉₊
  set b : ℕ := ⌈t ^ 2⌉₊
  have ha_ge : t ≤ (a : ℝ) := Nat.le_ceil t
  have hb_ge : t ^ 2 ≤ (b : ℝ) := Nat.le_ceil (t ^ 2)
  have ha_le : (a : ℝ) ≤ 2 * t := by
    have h := Nat.ceil_lt_add_one ht_pos.le
    linarith
  have hb_le : (b : ℝ) ≤ 2 * t ^ 2 := by
    have h := Nat.ceil_lt_add_one (sq_nonneg t)
    have ht2_ge_1 : (1 : ℝ) ≤ t ^ 2 := by nlinarith
    linarith
  have hab_ge_n : n ≤ a * b := by
    have hreal : (n : ℝ) ≤ ((a * b : ℕ) : ℝ) := by
      push_cast
      rw [← ht3]
      exact mul_le_mul ha_ge hb_ge (sq_nonneg t) (Nat.cast_nonneg a)
    exact_mod_cast hreal
  let P : Finset ℕ := (Finset.range a ×ˢ Finset.range b).image (gridEnc b)
  have hPcard : P.card = a * b := by
    rw [Finset.card_image_of_injOn (gridEnc_injOn a b), Finset.card_product,
      Finset.card_range, Finset.card_range]
  rcases Finset.exists_subset_card_eq (hPcard ▸ hab_ge_n) with ⟨A, hAP, hAcard⟩
  have hArep : ∀ m, sumRep (A : Set ℕ) m ≤ k :=
    fun m => (sumRep_grid_le_four hAP m).trans hk
  let B : ℕ := ⌊4 * (n : ℝ) ^ (2 / 3 : ℝ)⌋₊
  have hH_le_B : H k n ≤ B := by
    refine csSup_le ?_ ?_
    · refine ⟨0, Nat.zero_le n, fun A' _ _ => ⟨∅, Finset.empty_subset A', ?_, Nat.zero_le _⟩⟩
      intro i₁ hi₁
      simp at hi₁
    · intro r hr
      rcases hr.2 A hAcard hArep with ⟨U, hUA, hSidon, hrU⟩
      have hU_sq := sidon_grid_card_sq_le (hUA.trans hAP) hSidon
      have hU_le : (U.card : ℝ) ≤ 4 * t ^ 2 := by
        have hquad : (U.card : ℝ) ^ 2 ≤ 8 * t ^ 4 + 2 * t ^ 2 * (U.card : ℝ) := by
          have ha2 : (a : ℝ) ^ 2 ≤ 4 * t ^ 2 := by nlinarith
          have hb_mul : (b : ℝ) * ((a : ℝ) ^ 2 + (U.card : ℝ)) ≤
              (2 * t ^ 2) * (4 * t ^ 2 + (U.card : ℝ)) :=
            mul_le_mul hb_le (by linarith) (by positivity) (by positivity)
          linarith
        have hfac : ((U.card : ℝ) - 4 * t ^ 2) * ((U.card : ℝ) + 2 * t ^ 2) ≤ 0 := by
          nlinarith
        have hpos : 0 < (U.card : ℝ) + 2 * t ^ 2 := by positivity
        nlinarith
      have hr_real : (r : ℝ) ≤ 4 * (n : ℝ) ^ (2 / 3 : ℝ) := by
        rw [← ht2]
        exact (Nat.cast_le.mpr hrU).trans hU_le
      exact Nat.le_floor hr_real
  exact (Nat.cast_le.mpr hH_le_B).trans (Nat.floor_le (by positivity))

end Erdos772
