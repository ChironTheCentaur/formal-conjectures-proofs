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

namespace Erdos867

def ConsecutiveSumFree (A : Finset ℕ) : Prop :=
  ∀ m n : ℕ, 2 ≤ (Finset.Icc m n ∩ A).card → (∑ a ∈ Finset.Icc m n ∩ A, a) ∉ A

section Helpers

private lemma exists_mod_eq_in (x d r : ℕ) (hr : r < d) :
    ∃ y, x ≤ y ∧ y < x + d ∧ y % d = r := by
  have hdiv := Nat.div_add_mod x d
  have hmod : x % d < d := Nat.mod_lt x (by omega)
  by_cases h : x % d ≤ r
  · refine ⟨d * (x / d) + r, by omega, by omega, ?_⟩
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  · refine ⟨d * (x / d + 1) + r, ?_, ?_, ?_⟩
    · have : d * (x / d + 1) = d * (x / d) + d := by ring
      omega
    · have : d * (x / d + 1) = d * (x / d) + d := by ring
      omega
    · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

private lemma card_filter_mod_eq_one (b d r : ℕ) (hr : r < d) :
    ((Finset.Icc (b + 1) (b + d)).filter (fun x => x % d = r)).card = 1 := by
  obtain ⟨y, hy1, hy2, hy3⟩ := exists_mod_eq_in (b + 1) d r hr
  have heq : (Finset.Icc (b + 1) (b + d)).filter (fun x => x % d = r) = {y} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hx1, hx2⟩, hx3⟩
      have hdivx := Nat.div_add_mod x d
      have hdivy := Nat.div_add_mod y d
      have hq : x / d = y / d := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h1 : d * (x / d + 1) ≤ d * (y / d) := Nat.mul_le_mul_left d hlt
          have h2 : d * (x / d + 1) = d * (x / d) + d := by ring
          omega
        · have h1 : d * (y / d + 1) ≤ d * (x / d) := Nat.mul_le_mul_left d hgt
          have h2 : d * (y / d + 1) = d * (y / d) + d := by ring
          omega
      rw [hq] at hdivx
      omega
    · rintro rfl
      exact ⟨⟨hy1, by omega⟩, hy3⟩
  rw [heq, Finset.card_singleton]

private lemma card_filter_mod_eq (a k d r : ℕ) (hr : r < d) :
    ((Finset.Icc (a + 1) (a + k * d)).filter (fun x => x % d = r)).card = k := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hsplit : Finset.Icc (a + 1) (a + (k + 1) * d) =
        Finset.Icc (a + 1) (a + k * d) ∪ Finset.Icc (a + k * d + 1) (a + k * d + d) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_union]
      have : (k + 1) * d = k * d + d := by ring
      omega
    have hdisj : Disjoint
        ((Finset.Icc (a + 1) (a + k * d)).filter (fun x => x % d = r))
        ((Finset.Icc (a + k * d + 1) (a + k * d + d)).filter (fun x => x % d = r)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_Icc] at hx1 hx2
      omega
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint hdisj, ih,
      card_filter_mod_eq_one (a + k * d) d r hr]

private lemma card_filter_mod_mem (a k d : ℕ) (R : Finset ℕ) (hR : ∀ r ∈ R, r < d) :
    ((Finset.Icc (a + 1) (a + k * d)).filter (fun x => x % d ∈ R)).card = R.card * k := by
  have heq : (Finset.Icc (a + 1) (a + k * d)).filter (fun x => x % d ∈ R) =
      R.biUnion (fun r => (Finset.Icc (a + 1) (a + k * d)).filter (fun x => x % d = r)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨hx, hxr⟩
      exact ⟨x % d, hxr, hx, rfl⟩
    · rintro ⟨r, hr, hx, rfl⟩
      exact ⟨hx, hr⟩
  rw [heq, Finset.card_biUnion]
  · calc ∑ r ∈ R, ((Finset.Icc (a + 1) (a + k * d)).filter (fun x => x % d = r)).card
        = ∑ _r ∈ R, k := Finset.sum_congr rfl (fun r hr => card_filter_mod_eq a k d r (hR r hr))
      _ = R.card * k := by simp
  · intro r1 _ r2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter] at hx1 hx2
    exact hne (hx1.2.symm.trans hx2.2)

private lemma filter_Icc_eq_of_prefix {p : ℕ → Prop} [DecidablePred p]
    {a b c : ℕ} {U : Finset ℕ}
    (hU : (Finset.Icc a c).filter p = U)
    (hc : c ∈ U)
    (hcard : ((Finset.Icc a b).filter p).card = U.card) :
    (Finset.Icc a b).filter p = U := by
  by_cases hcb : c ≤ b
  · have hsub : U ⊆ (Finset.Icc a b).filter p := by
      rw [← hU]
      exact Finset.filter_subset_filter p (Finset.Icc_subset_Icc_right hcb)
    exact (Finset.eq_of_subset_of_card_le hsub hcard.le).symm
  · have hlt : b < c := Nat.lt_of_not_ge hcb
    have hssub : (Finset.Icc a b).filter p ⊂ U := by
      rw [← hU]
      refine Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.filter_subset_filter p (Finset.Icc_subset_Icc_right hlt.le), ?_⟩
      intro heq
      have hc' : c ∈ (Finset.Icc a b).filter p := by rw [heq, hU]; exact hc
      simp only [Finset.mem_filter, Finset.mem_Icc] at hc'
      omega
    exact absurd hcard (Finset.card_lt_card hssub).ne

private lemma filter_Icc_shift_periodic {p : ℕ → Prop} [DecidablePred p] {d : ℕ}
    (hp : ∀ x, p x ↔ p (x % d)) (a len : ℕ) :
    (Finset.Icc a (a + len)).filter p =
      ((Finset.range (len + 1)).filter (fun t => p (a % d + t))).image (fun t => a + t) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨⟨hx1, hx2⟩, hpx⟩
    refine ⟨x - a, ⟨by omega, ?_⟩, by omega⟩
    have hmod : (a % d + (x - a)) % d = x % d := by
      rw [Nat.add_mod, Nat.mod_mod a d, ← Nat.add_mod, Nat.add_sub_of_le hx1]
    rw [hp (a % d + (x - a)), hmod, ← hp x]
    exact hpx
  · rintro ⟨t, ⟨ht, hpt⟩, rfl⟩
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have hmod : (a + t) % d = (a % d + t) % d := by
      rw [Nat.add_mod, Nat.add_mod (a % d) t, Nat.mod_mod a d]
    rw [hp (a + t), hmod, ← hp (a % d + t)]
    exact hpt

private lemma sum_filter_Icc_eq_two {p : ℕ → Prop} [DecidablePred p] {a b u₁ : ℕ}
    (h1 : a < u₁)
    (hU : (Finset.Icc a u₁).filter p = {a, u₁})
    (hcard : ((Finset.Icc a b).filter p).card = 2) :
    ∑ x ∈ (Finset.Icc a b).filter p, x = a + u₁ := by
  have hc2 : ({a, u₁} : Finset ℕ).card = 2 := Finset.card_pair (by omega)
  have heq : (Finset.Icc a b).filter p = {a, u₁} :=
    filter_Icc_eq_of_prefix hU (by simp) (hcard.trans hc2.symm)
  rw [heq, Finset.sum_pair (by omega)]

private lemma sum_filter_Icc_eq_three {p : ℕ → Prop} [DecidablePred p] {a b u₁ u₂ : ℕ}
    (h1 : a < u₁) (h2 : u₁ < u₂)
    (hU : (Finset.Icc a u₂).filter p = {a, u₁, u₂})
    (hcard : ((Finset.Icc a b).filter p).card = 3) :
    ∑ x ∈ (Finset.Icc a b).filter p, x = a + u₁ + u₂ := by
  have hc3 : ({a, u₁, u₂} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_pair (by omega)]
  have heq : (Finset.Icc a b).filter p = {a, u₁, u₂} :=
    filter_Icc_eq_of_prefix hU (by simp) (hcard.trans hc3.symm)
  rw [heq, Finset.sum_insert (by simp; omega), Finset.sum_pair (by omega)]
  omega

private lemma sum_filter_Icc_eq_four {p : ℕ → Prop} [DecidablePred p] {a b u₁ u₂ u₃ : ℕ}
    (h1 : a < u₁) (h2 : u₁ < u₂) (h3 : u₂ < u₃)
    (hU : (Finset.Icc a u₃).filter p = {a, u₁, u₂, u₃})
    (hcard : ((Finset.Icc a b).filter p).card = 4) :
    ∑ x ∈ (Finset.Icc a b).filter p, x = a + u₁ + u₂ + u₃ := by
  have hc4 : ({a, u₁, u₂, u₃} : Finset ℕ).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_pair (by omega)]
  have heq : (Finset.Icc a b).filter p = {a, u₁, u₂, u₃} :=
    filter_Icc_eq_of_prefix hU (by simp) (hcard.trans hc4.symm)
  rw [heq, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
      Finset.sum_pair (by omega)]
  omega

private lemma sum_filter_Icc_eq_five {p : ℕ → Prop} [DecidablePred p] {a b u₁ u₂ u₃ u₄ : ℕ}
    (h1 : a < u₁) (h2 : u₁ < u₂) (h3 : u₂ < u₃) (h4 : u₃ < u₄)
    (hU : (Finset.Icc a u₄).filter p = {a, u₁, u₂, u₃, u₄})
    (hcard : ((Finset.Icc a b).filter p).card = 5) :
    ∑ x ∈ (Finset.Icc a b).filter p, x = a + u₁ + u₂ + u₃ + u₄ := by
  have hc5 : ({a, u₁, u₂, u₃, u₄} : Finset ℕ).card = 5 := by
    rw [Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_pair (by omega)]
  have heq : (Finset.Icc a b).filter p = {a, u₁, u₂, u₃, u₄} :=
    filter_Icc_eq_of_prefix hU (by simp) (hcard.trans hc5.symm)
  rw [heq, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
      Finset.sum_insert (by simp; omega), Finset.sum_pair (by omega)]
  omega

private lemma sum_filter_periodic_two {p : ℕ → Prop} [DecidablePred p] {d a b r t1 : ℕ}
    (hp : ∀ x, p x ↔ p (x % d)) (hr : a % d = r) (ht1 : 0 < t1)
    (hdec : (Finset.range (t1 + 1)).filter (fun t => p (r + t)) = {0, t1})
    (hcard : ((Finset.Icc a b).filter p).card = 2) :
    ∑ x ∈ (Finset.Icc a b).filter p, x = a + (a + t1) := by
  refine sum_filter_Icc_eq_two (by omega) ?_ hcard
  rw [filter_Icc_shift_periodic hp a t1, hr, hdec]
  simp

private lemma sum_filter_periodic_three {p : ℕ → Prop} [DecidablePred p] {d a b r t1 t2 : ℕ}
    (hp : ∀ x, p x ↔ p (x % d)) (hr : a % d = r) (ht1 : 0 < t1) (ht2 : t1 < t2)
    (hdec : (Finset.range (t2 + 1)).filter (fun t => p (r + t)) = {0, t1, t2})
    (hcard : ((Finset.Icc a b).filter p).card = 3) :
    ∑ x ∈ (Finset.Icc a b).filter p, x = a + (a + t1) + (a + t2) := by
  refine sum_filter_Icc_eq_three (by omega) (by omega) ?_ hcard
  rw [filter_Icc_shift_periodic hp a t2, hr, hdec]
  simp

private def consecSums (B : Finset ℕ) : Finset ℕ :=
  ((B ×ˢ B).filter (fun p => 2 ≤ (Finset.Icc p.1 p.2 ∩ B).card)).image
    (fun p => ∑ a ∈ Finset.Icc p.1 p.2 ∩ B, a)

private lemma sum_mem_consecSums {B : Finset ℕ} {m n : ℕ}
    (h2 : 2 ≤ (Finset.Icc m n ∩ B).card) :
    (∑ a ∈ Finset.Icc m n ∩ B, a) ∈ consecSums B := by
  set S := Finset.Icc m n ∩ B with hSdef
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  set p1 := S.min' hne
  set p2 := S.max' hne
  have hp1S : p1 ∈ S := Finset.min'_mem S hne
  have hp2S : p2 ∈ S := Finset.max'_mem S hne
  have hSeq : Finset.Icc p1 p2 ∩ B = S := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_Icc, hSdef]
    constructor
    · rintro ⟨⟨h1, h2'⟩, hxB⟩
      have hm1 : m ≤ p1 := (Finset.mem_Icc.mp (Finset.mem_inter.mp hp1S).1).1
      have hn2 : p2 ≤ n := (Finset.mem_Icc.mp (Finset.mem_inter.mp hp2S).1).2
      exact ⟨⟨by omega, by omega⟩, hxB⟩
    · rintro ⟨hxIcc, hxB⟩
      have hxS : x ∈ S := Finset.mem_inter.mpr ⟨Finset.mem_Icc.mpr hxIcc, hxB⟩
      exact ⟨⟨Finset.min'_le S x hxS, Finset.le_max' S x hxS⟩, hxB⟩
  rw [consecSums, Finset.mem_image]
  refine ⟨(p1, p2), ?_, by rw [hSeq]⟩
  simp only [Finset.mem_filter, Finset.mem_product]
  exact ⟨⟨(Finset.mem_inter.mp hp1S).2, (Finset.mem_inter.mp hp2S).2⟩, by rw [hSeq]; exact h2⟩

private lemma consecutiveSumFree_union_top (H : ℕ) (B : Finset ℕ)
    (hB_sub : B ⊆ Finset.Icc 1 H) (hH : H ∈ B)
    (hB_csf : ConsecutiveSumFree B) :
    let T := Finset.Icc (H + 1) (2 * H) \ consecSums B
    B ∪ T ⊆ Finset.Icc 1 (2 * H) ∧
    ConsecutiveSumFree (B ∪ T) ∧
    (B ∪ T).card = B.card + H - (consecSums B ∩ Finset.Icc (H + 1) (2 * H)).card := by
  intro T
  have hT_sub : T ⊆ Finset.Icc (H + 1) (2 * H) := Finset.sdiff_subset
  have hsub : B ∪ T ⊆ Finset.Icc 1 (2 * H) := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxB | hxT
    · have := Finset.mem_Icc.mp (hB_sub hxB); exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · have := Finset.mem_Icc.mp (hT_sub hxT); exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hdisj : Disjoint B T := by
    rw [Finset.disjoint_left]
    intro x hxB hxT
    have h1 := Finset.mem_Icc.mp (hB_sub hxB)
    have h2 := Finset.mem_Icc.mp (hT_sub hxT)
    omega
  refine ⟨hsub, ?_, ?_⟩
  · intro m n hcard hmem
    set S := Finset.Icc m n ∩ (B ∪ T) with hSdef
    by_cases hhi : ∃ t ∈ S, H < t
    · obtain ⟨t, htS, htH⟩ := hhi
      have hgt1 : 1 < S.card := by omega
      obtain ⟨a, haS, hat⟩ := Finset.exists_mem_ne hgt1 t
      have hsum_gt : 2 * H < ∑ x ∈ S, x := by
        by_cases haH : H < a
        · have hsub2 : ({a, t} : Finset ℕ) ⊆ S := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          have hle := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x) hsub2
          rw [Finset.sum_pair hat] at hle
          omega
        · have hH_in_Icc : H ∈ Finset.Icc m n := by
            have haI := Finset.mem_Icc.mp (Finset.mem_inter.mp haS).1
            have htI := Finset.mem_Icc.mp (Finset.mem_inter.mp htS).1
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have hHS : H ∈ S := Finset.mem_inter.mpr ⟨hH_in_Icc, Finset.mem_union_left T hH⟩
          have hsub2 : ({H, t} : Finset ℕ) ⊆ S := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          have hle := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x) hsub2
          rw [Finset.sum_pair (by omega : H ≠ t)] at hle
          omega
      have hmem2 := Finset.mem_Icc.mp (hsub hmem)
      omega
    · push Not at hhi
      have hSeq : S = Finset.Icc m n ∩ B := by
        ext x
        simp only [hSdef, Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hxI, hxB | hxT⟩
          · exact ⟨hxI, hxB⟩
          · have hxS : x ∈ S := Finset.mem_inter.mpr ⟨hxI, Finset.mem_union_right B hxT⟩
            have h1 := hhi x hxS
            have h2 := Finset.mem_Icc.mp (hT_sub hxT)
            omega
        · rintro ⟨hxI, hxB⟩
          exact ⟨hxI, Or.inl hxB⟩
      rw [hSeq] at hcard hmem
      rcases Finset.mem_union.mp hmem with hmemB | hmemT
      · exact hB_csf m n hcard hmemB
      · exact (Finset.mem_sdiff.mp hmemT).2 (sum_mem_consecSums hcard)
  · rw [Finset.card_union_of_disjoint hdisj]
    have hTcard : T.card = (Finset.Icc (H + 1) (2 * H)).card -
        (consecSums B ∩ Finset.Icc (H + 1) (2 * H)).card := by
      simp only [T, Finset.card_sdiff]
    have hIccCard : (Finset.Icc (H + 1) (2 * H)).card = H := by
      rw [Nat.card_Icc]; omega
    have hle : (consecSums B ∩ Finset.Icc (H + 1) (2 * H)).card ≤ H := by
      calc (consecSums B ∩ Finset.Icc (H + 1) (2 * H)).card
          ≤ (Finset.Icc (H + 1) (2 * H)).card := Finset.card_le_card Finset.inter_subset_right
        _ = H := hIccCard
    rw [hTcard, hIccCard]
    omega

/-! ### Explicit 9-piece construction on `[1, 34560 * M]` -/

private def p0a (x : ℕ) : Prop := x % 12 = 6
private def p0b (x : ℕ) : Prop := x % 4 = 2
private def p20a (x : ℕ) : Prop := x % 18 = 0
private def p20b (x : ℕ) : Prop :=
  x % 24 = 0 ∨ x % 24 = 4 ∨ x % 24 = 14 ∨ x % 24 = 16 ∨ x % 24 = 20 ∨ x % 24 = 22
private def p2a (x : ℕ) : Prop :=
  x % 12 = 1 ∨ x % 12 = 2 ∨ x % 12 = 3 ∨ x % 12 = 5 ∨ x % 12 = 10 ∨ x % 12 = 11
private def p2b (x : ℕ) : Prop := x % 3 = 1 ∨ x % 3 = 2
private def p2c (x : ℕ) : Prop := x % 16 = 4 ∨ x % 16 = 12
private def p3 (x : ℕ) : Prop := x % 2 = 0

private instance : DecidablePred p0a := fun x => inferInstanceAs (Decidable (x % 12 = 6))
private instance : DecidablePred p0b := fun x => inferInstanceAs (Decidable (x % 4 = 2))
private instance : DecidablePred p20a := fun x => inferInstanceAs (Decidable (x % 18 = 0))
private instance : DecidablePred p20b := fun x =>
  inferInstanceAs (Decidable (x % 24 = 0 ∨ x % 24 = 4 ∨ x % 24 = 14 ∨ x % 24 = 16 ∨ x % 24 = 20 ∨ x % 24 = 22))
private instance : DecidablePred p2a := fun x =>
  inferInstanceAs (Decidable (x % 12 = 1 ∨ x % 12 = 2 ∨ x % 12 = 3 ∨ x % 12 = 5 ∨ x % 12 = 10 ∨ x % 12 = 11))
private instance : DecidablePred p2b := fun x => inferInstanceAs (Decidable (x % 3 = 1 ∨ x % 3 = 2))
private instance : DecidablePred p2c := fun x => inferInstanceAs (Decidable (x % 16 = 4 ∨ x % 16 = 12))
private instance : DecidablePred p3 := fun x => inferInstanceAs (Decidable (x % 2 = 0))

private lemma p20b_periodic (x : ℕ) : p20b x ↔ p20b (x % 24) := by
  simp only [p20b, Nat.mod_mod]

private lemma p2a_periodic (x : ℕ) : p2a x ↔ p2a (x % 12) := by
  simp only [p2a, Nat.mod_mod]

private def B0a (M : ℕ) : Finset ℕ := (Finset.Icc (5760 * M + 1) (6480 * M)).filter p0a
private def B0b (M : ℕ) : Finset ℕ := (Finset.Icc (6480 * M + 1) (6912 * M)).filter p0b
private def B1 (M : ℕ) : Finset ℕ := Finset.Icc (6912 * M + 1) (8640 * M)
private def B20a (M : ℕ) : Finset ℕ := (Finset.Icc (8640 * M + 1) (9720 * M)).filter p20a
private def B20b (M : ℕ) : Finset ℕ := (Finset.Icc (9720 * M + 1) (10368 * M)).filter p20b
private def B2a (M : ℕ) : Finset ℕ := (Finset.Icc (10368 * M + 1) (11520 * M)).filter p2a
private def B2b (M : ℕ) : Finset ℕ := (Finset.Icc (11520 * M + 1) (12960 * M - 12)).filter p2b
private def B2c (M : ℕ) : Finset ℕ := (Finset.Icc (12960 * M + 1) (13824 * M)).filter p2c
private def B3 (M : ℕ) : Finset ℕ := (Finset.Icc (13824 * M + 1) (17280 * M)).filter p3

private def Bset (M : ℕ) : Finset ℕ :=
  B0a M ∪ B0b M ∪ B1 M ∪ B20a M ∪ B20b M ∪ B2a M ∪ B2b M ∪ B2c M ∪ B3 M

private def J1 (M : ℕ) : Finset ℕ :=
  (Finset.Icc (17280 * M + 1) (19440 * M)).filter (fun x => x % 36 = 18)
private def J2 (M : ℕ) : Finset ℕ :=
  (Finset.Icc (19440 * M + 1) (20736 * M)).filter (fun x =>
    x % 48 = 4 ∨ x % 48 = 6 ∨ x % 48 = 18 ∨ x % 48 = 30 ∨ x % 48 = 36 ∨ x % 48 = 42 ∨ x % 48 = 46)
private def J3 (M : ℕ) : Finset ℕ :=
  (Finset.Icc (20736 * M + 1) (23040 * M)).filter (fun x =>
    x % 24 = 0 ∨ x % 24 = 3 ∨ x % 24 = 5 ∨ x % 24 = 6 ∨ x % 24 = 8 ∨
    x % 24 = 9 ∨ x % 24 = 12 ∨ x % 24 = 15 ∨ x % 24 = 18 ∨ x % 24 = 21)
private def J4 (M : ℕ) : Finset ℕ :=
  (Finset.Icc (23040 * M + 1) (25920 * M)).filter (fun x => x % 3 = 0)
private def J5 (M : ℕ) : Finset ℕ :=
  (Finset.Icc (25920 * M + 1) (27648 * M)).filter (fun x => x % 16 = 0 ∨ x % 54 = 0)
private def J6 (M : ℕ) : Finset ℕ :=
  (Finset.Icc (27648 * M + 1) (29160 * M)).filter (fun x => x % 4 = 2 ∨ x % 108 = 0)
private def J7 (M : ℕ) : Finset ℕ :=
  (Finset.Icc (29160 * M + 1) (34560 * M)).filter (fun x => x % 4 = 2)

private def Forb (M : ℕ) : Finset ℕ :=
  J1 M ∪ J2 M ∪ J3 M ∪ J4 M ∪ J5 M ∪ J6 M ∪ J7 M

private def BoundaryBad (M : ℕ) : Finset ℕ :=
  ({6480 * M, 6912 * M, 8640 * M, 9720 * M, 10368 * M, 11520 * M, 12960 * M, 13824 * M} :
    Finset ℕ).biUnion fun c =>
      ({2, 3, 4, 5} : Finset ℕ).biUnion fun k =>
        Finset.Icc (k * c - 750) (k * c + 750)

/-! ### Piece-wise range & projection lemmas -/

private lemma mem_B0a_bounds {M x : ℕ} (h : x ∈ B0a M) : 5760 * M + 1 ≤ x ∧ x ≤ 6480 * M := by
  simp only [B0a, Finset.mem_filter, Finset.mem_Icc] at h; exact h.1
private lemma mem_B0b_bounds {M x : ℕ} (h : x ∈ B0b M) : 6480 * M + 1 ≤ x ∧ x ≤ 6912 * M := by
  simp only [B0b, Finset.mem_filter, Finset.mem_Icc] at h; exact h.1
private lemma mem_B1_bounds {M x : ℕ} (h : x ∈ B1 M) : 6912 * M + 1 ≤ x ∧ x ≤ 8640 * M := by
  simp only [B1, Finset.mem_Icc] at h; exact h
private lemma mem_B20a_bounds {M x : ℕ} (h : x ∈ B20a M) : 8640 * M + 1 ≤ x ∧ x ≤ 9720 * M := by
  simp only [B20a, Finset.mem_filter, Finset.mem_Icc] at h; exact h.1
private lemma mem_B20b_bounds {M x : ℕ} (h : x ∈ B20b M) : 9720 * M + 1 ≤ x ∧ x ≤ 10368 * M := by
  simp only [B20b, Finset.mem_filter, Finset.mem_Icc] at h; exact h.1
private lemma mem_B2a_bounds {M x : ℕ} (h : x ∈ B2a M) : 10368 * M + 1 ≤ x ∧ x ≤ 11520 * M := by
  simp only [B2a, Finset.mem_filter, Finset.mem_Icc] at h; exact h.1
private lemma mem_B2b_bounds {M x : ℕ} (h : x ∈ B2b M) : 11520 * M + 1 ≤ x ∧ x ≤ 12960 * M - 12 := by
  simp only [B2b, Finset.mem_filter, Finset.mem_Icc] at h; exact h.1
private lemma mem_B2c_bounds {M x : ℕ} (h : x ∈ B2c M) : 12960 * M + 1 ≤ x ∧ x ≤ 13824 * M := by
  simp only [B2c, Finset.mem_filter, Finset.mem_Icc] at h; exact h.1
private lemma mem_B3_bounds {M x : ℕ} (h : x ∈ B3 M) : 13824 * M + 1 ≤ x ∧ x ≤ 17280 * M := by
  simp only [B3, Finset.mem_filter, Finset.mem_Icc] at h; exact h.1

private lemma mem_Bset_bounds {M x : ℕ} (hx : x ∈ Bset M) :
    5760 * M + 1 ≤ x ∧ x ≤ 17280 * M := by
  simp only [Bset, Finset.mem_union] at hx
  rcases hx with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h)
  · have := mem_B0a_bounds h; omega
  · have := mem_B0b_bounds h; omega
  · have := mem_B1_bounds h; omega
  · have := mem_B20a_bounds h; omega
  · have := mem_B20b_bounds h; omega
  · have := mem_B2a_bounds h; omega
  · have := mem_B2b_bounds h; omega
  · have := mem_B2c_bounds h; omega
  · have := mem_B3_bounds h; omega

private lemma Bset_subset_Icc (M : ℕ) : Bset M ⊆ Finset.Icc 1 (17280 * M) := by
  intro x hx
  have h := mem_Bset_bounds hx
  exact Finset.mem_Icc.mpr ⟨by omega, h.2⟩

private lemma top_mem_Bset {M : ℕ} (hM : 1 ≤ M) : 17280 * M ∈ Bset M := by
  simp only [Bset, Finset.mem_union]
  right
  simp only [B3, Finset.mem_filter, Finset.mem_Icc, p3]
  omega

private lemma mem_Bset_iff_B0a {M x : ℕ} (hx : x ≤ 6480 * M) : x ∈ Bset M ↔ x ∈ B0a M := by
  constructor
  · intro h; simp only [Bset, Finset.mem_union] at h
    rcases h with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h)
    · exact h
    · exfalso; have := mem_B0b_bounds h; omega
    · exfalso; have := mem_B1_bounds h; omega
    · exfalso; have := mem_B20a_bounds h; omega
    · exfalso; have := mem_B20b_bounds h; omega
    · exfalso; have := mem_B2a_bounds h; omega
    · exfalso; have := mem_B2b_bounds h; omega
    · exfalso; have := mem_B2c_bounds h; omega
    · exfalso; have := mem_B3_bounds h; omega
  · intro h; simp only [Bset, Finset.mem_union]; left; left; left; left; left; left; left; left; exact h

private lemma mem_Bset_iff_B0b {M x : ℕ} (hx1 : 6480 * M < x) (hx2 : x ≤ 6912 * M) :
    x ∈ Bset M ↔ x ∈ B0b M := by
  constructor
  · intro h; simp only [Bset, Finset.mem_union] at h
    rcases h with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h)
    · exfalso; have := mem_B0a_bounds h; omega
    · exact h
    · exfalso; have := mem_B1_bounds h; omega
    · exfalso; have := mem_B20a_bounds h; omega
    · exfalso; have := mem_B20b_bounds h; omega
    · exfalso; have := mem_B2a_bounds h; omega
    · exfalso; have := mem_B2b_bounds h; omega
    · exfalso; have := mem_B2c_bounds h; omega
    · exfalso; have := mem_B3_bounds h; omega
  · intro h; simp only [Bset, Finset.mem_union]; left; left; left; left; left; left; left; right; exact h

private lemma mem_Bset_iff_B1 {M x : ℕ} (hx1 : 6912 * M < x) (hx2 : x ≤ 8640 * M) :
    x ∈ Bset M ↔ x ∈ B1 M := by
  constructor
  · intro h; simp only [Bset, Finset.mem_union] at h
    rcases h with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h)
    · exfalso; have := mem_B0a_bounds h; omega
    · exfalso; have := mem_B0b_bounds h; omega
    · exact h
    · exfalso; have := mem_B20a_bounds h; omega
    · exfalso; have := mem_B20b_bounds h; omega
    · exfalso; have := mem_B2a_bounds h; omega
    · exfalso; have := mem_B2b_bounds h; omega
    · exfalso; have := mem_B2c_bounds h; omega
    · exfalso; have := mem_B3_bounds h; omega
  · intro h; simp only [Bset, Finset.mem_union]; left; left; left; left; left; left; right; exact h

private lemma mem_Bset_iff_B20a {M x : ℕ} (hx1 : 8640 * M < x) (hx2 : x ≤ 9720 * M) :
    x ∈ Bset M ↔ x ∈ B20a M := by
  constructor
  · intro h; simp only [Bset, Finset.mem_union] at h
    rcases h with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h)
    · exfalso; have := mem_B0a_bounds h; omega
    · exfalso; have := mem_B0b_bounds h; omega
    · exfalso; have := mem_B1_bounds h; omega
    · exact h
    · exfalso; have := mem_B20b_bounds h; omega
    · exfalso; have := mem_B2a_bounds h; omega
    · exfalso; have := mem_B2b_bounds h; omega
    · exfalso; have := mem_B2c_bounds h; omega
    · exfalso; have := mem_B3_bounds h; omega
  · intro h; simp only [Bset, Finset.mem_union]; left; left; left; left; left; right; exact h

private lemma mem_Bset_iff_B20b {M x : ℕ} (hx1 : 9720 * M < x) (hx2 : x ≤ 10368 * M) :
    x ∈ Bset M ↔ x ∈ B20b M := by
  constructor
  · intro h; simp only [Bset, Finset.mem_union] at h
    rcases h with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h)
    · exfalso; have := mem_B0a_bounds h; omega
    · exfalso; have := mem_B0b_bounds h; omega
    · exfalso; have := mem_B1_bounds h; omega
    · exfalso; have := mem_B20a_bounds h; omega
    · exact h
    · exfalso; have := mem_B2a_bounds h; omega
    · exfalso; have := mem_B2b_bounds h; omega
    · exfalso; have := mem_B2c_bounds h; omega
    · exfalso; have := mem_B3_bounds h; omega
  · intro h; simp only [Bset, Finset.mem_union]; left; left; left; left; right; exact h

private lemma mem_Bset_iff_B2a {M x : ℕ} (hx1 : 10368 * M < x) (hx2 : x ≤ 11520 * M) :
    x ∈ Bset M ↔ x ∈ B2a M := by
  constructor
  · intro h; simp only [Bset, Finset.mem_union] at h
    rcases h with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h)
    · exfalso; have := mem_B0a_bounds h; omega
    · exfalso; have := mem_B0b_bounds h; omega
    · exfalso; have := mem_B1_bounds h; omega
    · exfalso; have := mem_B20a_bounds h; omega
    · exfalso; have := mem_B20b_bounds h; omega
    · exact h
    · exfalso; have := mem_B2b_bounds h; omega
    · exfalso; have := mem_B2c_bounds h; omega
    · exfalso; have := mem_B3_bounds h; omega
  · intro h; simp only [Bset, Finset.mem_union]; left; left; left; right; exact h

private lemma mem_Bset_iff_B2b {M x : ℕ} (hx1 : 11520 * M < x) (hx2 : x ≤ 12960 * M) :
    x ∈ Bset M ↔ x ∈ B2b M := by
  constructor
  · intro h; simp only [Bset, Finset.mem_union] at h
    rcases h with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h)
    · exfalso; have := mem_B0a_bounds h; omega
    · exfalso; have := mem_B0b_bounds h; omega
    · exfalso; have := mem_B1_bounds h; omega
    · exfalso; have := mem_B20a_bounds h; omega
    · exfalso; have := mem_B20b_bounds h; omega
    · exfalso; have := mem_B2a_bounds h; omega
    · exact h
    · exfalso; have := mem_B2c_bounds h; omega
    · exfalso; have := mem_B3_bounds h; omega
  · intro h; simp only [Bset, Finset.mem_union]; left; left; right; exact h

private lemma mem_Bset_iff_B2c {M x : ℕ} (hx1 : 12960 * M < x) (hx2 : x ≤ 13824 * M) :
    x ∈ Bset M ↔ x ∈ B2c M := by
  constructor
  · intro h; simp only [Bset, Finset.mem_union] at h
    rcases h with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h)
    · exfalso; have := mem_B0a_bounds h; omega
    · exfalso; have := mem_B0b_bounds h; omega
    · exfalso; have := mem_B1_bounds h; omega
    · exfalso; have := mem_B20a_bounds h; omega
    · exfalso; have := mem_B20b_bounds h; omega
    · exfalso; have := mem_B2a_bounds h; omega
    · exfalso; have := mem_B2b_bounds h; omega
    · exact h
    · exfalso; have := mem_B3_bounds h; omega
  · intro h; simp only [Bset, Finset.mem_union]; left; right; exact h

private lemma mem_Bset_iff_B3 {M x : ℕ} (hx1 : 13824 * M < x) :
    x ∈ Bset M ↔ x ∈ B3 M := by
  constructor
  · intro h; simp only [Bset, Finset.mem_union] at h
    rcases h with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h)
    · exfalso; have := mem_B0a_bounds h; omega
    · exfalso; have := mem_B0b_bounds h; omega
    · exfalso; have := mem_B1_bounds h; omega
    · exfalso; have := mem_B20a_bounds h; omega
    · exfalso; have := mem_B20b_bounds h; omega
    · exfalso; have := mem_B2a_bounds h; omega
    · exfalso; have := mem_B2b_bounds h; omega
    · exfalso; have := mem_B2c_bounds h; omega
    · exact h
  · intro h; simp only [Bset, Finset.mem_union]; right; exact h

/-! ### Cardinalities -/

private lemma card_Bset {M : ℕ} (hM : 1 ≤ M) : (Bset M).card = 5490 * M - 8 := by
  have c0a : (B0a M).card = 60 * M := by
    have hi : 6480 * M = 5760 * M + 60 * M * 12 := by omega
    simp only [B0a, p0a, hi]; exact card_filter_mod_eq (5760 * M) (60 * M) 12 6 (by omega)
  have c0b : (B0b M).card = 108 * M := by
    have hi : 6912 * M = 6480 * M + 108 * M * 4 := by omega
    simp only [B0b, p0b, hi]; exact card_filter_mod_eq (6480 * M) (108 * M) 4 2 (by omega)
  have c1 : (B1 M).card = 1728 * M := by
    simp only [B1, Nat.card_Icc]; omega
  have c20a : (B20a M).card = 60 * M := by
    have hi : 9720 * M = 8640 * M + 60 * M * 18 := by omega
    simp only [B20a, p20a, hi]; exact card_filter_mod_eq (8640 * M) (60 * M) 18 0 (by omega)
  have c20b : (B20b M).card = 162 * M := by
    have := card_filter_mod_mem (9720 * M) (27 * M) 24 {0, 4, 14, 16, 20, 22} (by decide)
    have hR : ({0, 4, 14, 16, 20, 22} : Finset ℕ).card = 6 := by decide
    rw [hR] at this
    have heq : B20b M = (Finset.Icc (9720 * M + 1) (9720 * M + 27 * M * 24)).filter
        (fun x => x % 24 ∈ ({0, 4, 14, 16, 20, 22} : Finset ℕ)) := by
      have hi : 10368 * M = 9720 * M + 27 * M * 24 := by omega
      ext x; simp only [B20b, p20b, hi, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert,
        Finset.mem_singleton]
    rw [heq, this]; omega
  have c2a : (B2a M).card = 576 * M := by
    have := card_filter_mod_mem (10368 * M) (96 * M) 12 {1, 2, 3, 5, 10, 11} (by decide)
    have hR : ({1, 2, 3, 5, 10, 11} : Finset ℕ).card = 6 := by decide
    rw [hR] at this
    have heq : B2a M = (Finset.Icc (10368 * M + 1) (10368 * M + 96 * M * 12)).filter
        (fun x => x % 12 ∈ ({1, 2, 3, 5, 10, 11} : Finset ℕ)) := by
      have hi : 11520 * M = 10368 * M + 96 * M * 12 := by omega
      ext x; simp only [B2a, p2a, hi, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert,
        Finset.mem_singleton]
    rw [heq, this]; omega
  have c2b : (B2b M).card = 960 * M - 8 := by
    have := card_filter_mod_mem (11520 * M) (480 * M - 4) 3 {1, 2} (by decide)
    have hR : ({1, 2} : Finset ℕ).card = 2 := by decide
    rw [hR] at this
    have heq : B2b M = (Finset.Icc (11520 * M + 1) (11520 * M + (480 * M - 4) * 3)).filter
        (fun x => x % 3 ∈ ({1, 2} : Finset ℕ)) := by
      have hi : 12960 * M - 12 = 11520 * M + (480 * M - 4) * 3 := by omega
      ext x; simp only [B2b, p2b, hi, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert,
        Finset.mem_singleton]
    rw [heq, this]; omega
  have c2c : (B2c M).card = 108 * M := by
    have := card_filter_mod_mem (12960 * M) (54 * M) 16 {4, 12} (by decide)
    have hR : ({4, 12} : Finset ℕ).card = 2 := by decide
    rw [hR] at this
    have heq : B2c M = (Finset.Icc (12960 * M + 1) (12960 * M + 54 * M * 16)).filter
        (fun x => x % 16 ∈ ({4, 12} : Finset ℕ)) := by
      have hi : 13824 * M = 12960 * M + 54 * M * 16 := by omega
      ext x; simp only [B2c, p2c, hi, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert,
        Finset.mem_singleton]
    rw [heq, this]; omega
  have c3 : (B3 M).card = 1728 * M := by
    have hi : 17280 * M = 13824 * M + 1728 * M * 2 := by omega
    simp only [B3, p3, hi]; exact card_filter_mod_eq (13824 * M) (1728 * M) 2 0 (by omega)
  have d1 : Disjoint (B0a M) (B0b M) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    have := mem_B0a_bounds h1; have := mem_B0b_bounds h2; omega
  have d2 : Disjoint (B0a M ∪ B0b M) (B1 M) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    have := mem_B1_bounds h2
    rcases Finset.mem_union.mp h1 with h | h
    · have := mem_B0a_bounds h; omega
    · have := mem_B0b_bounds h; omega
  have d3 : Disjoint (B0a M ∪ B0b M ∪ B1 M) (B20a M) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    have := mem_B20a_bounds h2
    simp only [Finset.mem_union] at h1
    rcases h1 with ((h | h) | h)
    · have := mem_B0a_bounds h; omega
    · have := mem_B0b_bounds h; omega
    · have := mem_B1_bounds h; omega
  have d4 : Disjoint (B0a M ∪ B0b M ∪ B1 M ∪ B20a M) (B20b M) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    have := mem_B20b_bounds h2
    simp only [Finset.mem_union] at h1
    rcases h1 with (((h | h) | h) | h)
    · have := mem_B0a_bounds h; omega
    · have := mem_B0b_bounds h; omega
    · have := mem_B1_bounds h; omega
    · have := mem_B20a_bounds h; omega
  have d5 : Disjoint (B0a M ∪ B0b M ∪ B1 M ∪ B20a M ∪ B20b M) (B2a M) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    have := mem_B2a_bounds h2
    simp only [Finset.mem_union] at h1
    rcases h1 with ((((h | h) | h) | h) | h)
    · have := mem_B0a_bounds h; omega
    · have := mem_B0b_bounds h; omega
    · have := mem_B1_bounds h; omega
    · have := mem_B20a_bounds h; omega
    · have := mem_B20b_bounds h; omega
  have d6 : Disjoint (B0a M ∪ B0b M ∪ B1 M ∪ B20a M ∪ B20b M ∪ B2a M) (B2b M) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    have := mem_B2b_bounds h2
    simp only [Finset.mem_union] at h1
    rcases h1 with (((((h | h) | h) | h) | h) | h)
    · have := mem_B0a_bounds h; omega
    · have := mem_B0b_bounds h; omega
    · have := mem_B1_bounds h; omega
    · have := mem_B20a_bounds h; omega
    · have := mem_B20b_bounds h; omega
    · have := mem_B2a_bounds h; omega
  have d7 : Disjoint (B0a M ∪ B0b M ∪ B1 M ∪ B20a M ∪ B20b M ∪ B2a M ∪ B2b M) (B2c M) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    have := mem_B2c_bounds h2
    simp only [Finset.mem_union] at h1
    rcases h1 with ((((((h | h) | h) | h) | h) | h) | h)
    · have := mem_B0a_bounds h; omega
    · have := mem_B0b_bounds h; omega
    · have := mem_B1_bounds h; omega
    · have := mem_B20a_bounds h; omega
    · have := mem_B20b_bounds h; omega
    · have := mem_B2a_bounds h; omega
    · have := mem_B2b_bounds h; omega
  have d8 : Disjoint (B0a M ∪ B0b M ∪ B1 M ∪ B20a M ∪ B20b M ∪ B2a M ∪ B2b M ∪ B2c M) (B3 M) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    have := mem_B3_bounds h2
    simp only [Finset.mem_union] at h1
    rcases h1 with (((((((h | h) | h) | h) | h) | h) | h) | h)
    · have := mem_B0a_bounds h; omega
    · have := mem_B0b_bounds h; omega
    · have := mem_B1_bounds h; omega
    · have := mem_B20a_bounds h; omega
    · have := mem_B20b_bounds h; omega
    · have := mem_B2a_bounds h; omega
    · have := mem_B2b_bounds h; omega
    · have := mem_B2c_bounds h; omega
  simp only [Bset]
  rw [Finset.card_union_of_disjoint d8, Finset.card_union_of_disjoint d7,
      Finset.card_union_of_disjoint d6, Finset.card_union_of_disjoint d5,
      Finset.card_union_of_disjoint d4, Finset.card_union_of_disjoint d3,
      Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1,
      c0a, c0b, c1, c20a, c20b, c2a, c2b, c2c, c3]
  omega

private lemma card_Forb_le (M : ℕ) : (Forb M).card ≤ 4047 * M := by
  have c1 : (J1 M).card = 60 * M := by
    have hi : 19440 * M = 17280 * M + 60 * M * 36 := by omega
    simp only [J1, hi]; exact card_filter_mod_eq (17280 * M) (60 * M) 36 18 (by omega)
  have c2 : (J2 M).card = 189 * M := by
    have := card_filter_mod_mem (19440 * M) (27 * M) 48 {4, 6, 18, 30, 36, 42, 46} (by decide)
    have hR : ({4, 6, 18, 30, 36, 42, 46} : Finset ℕ).card = 7 := by decide
    rw [hR] at this
    have heq : J2 M = (Finset.Icc (19440 * M + 1) (19440 * M + 27 * M * 48)).filter
        (fun x => x % 48 ∈ ({4, 6, 18, 30, 36, 42, 46} : Finset ℕ)) := by
      have hi : 20736 * M = 19440 * M + 27 * M * 48 := by omega
      ext x; simp only [J2, hi, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert,
        Finset.mem_singleton]
    rw [heq, this]; omega
  have c3 : (J3 M).card = 960 * M := by
    have := card_filter_mod_mem (20736 * M) (96 * M) 24 {0, 3, 5, 6, 8, 9, 12, 15, 18, 21} (by decide)
    have hR : ({0, 3, 5, 6, 8, 9, 12, 15, 18, 21} : Finset ℕ).card = 10 := by decide
    rw [hR] at this
    have heq : J3 M = (Finset.Icc (20736 * M + 1) (20736 * M + 96 * M * 24)).filter
        (fun x => x % 24 ∈ ({0, 3, 5, 6, 8, 9, 12, 15, 18, 21} : Finset ℕ)) := by
      have hi : 23040 * M = 20736 * M + 96 * M * 24 := by omega
      ext x; simp only [J3, hi, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert,
        Finset.mem_singleton]
    rw [heq, this]; omega
  have c4 : (J4 M).card = 960 * M := by
    have hi : 25920 * M = 23040 * M + 960 * M * 3 := by omega
    simp only [J4, hi]; exact card_filter_mod_eq (23040 * M) (960 * M) 3 0 (by omega)
  have c5 : (J5 M).card = 136 * M := by
    set I := Finset.Icc (25920 * M + 1) (27648 * M)
    set S16 := I.filter (fun x => x % 16 = 0)
    set S54 := I.filter (fun x => x % 54 = 0)
    have hU : J5 M = S16 ∪ S54 := by
      ext x; simp only [J5, S16, S54, I, Finset.mem_union, Finset.mem_filter]; tauto
    have hI : S16 ∩ S54 = I.filter (fun x => x % 432 = 0) := by
      ext x; simp only [S16, S54, Finset.mem_inter, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hx, h1⟩, ⟨_, h2⟩⟩; exact ⟨hx, by omega⟩
      · rintro ⟨hx, h⟩; exact ⟨⟨hx, by omega⟩, ⟨hx, by omega⟩⟩
    have h16 : S16.card = 108 * M := by
      have hi : 27648 * M = 25920 * M + 108 * M * 16 := by omega
      simp only [S16, I, hi]; exact card_filter_mod_eq (25920 * M) (108 * M) 16 0 (by omega)
    have h54 : S54.card = 32 * M := by
      have hi : 27648 * M = 25920 * M + 32 * M * 54 := by omega
      simp only [S54, I, hi]; exact card_filter_mod_eq (25920 * M) (32 * M) 54 0 (by omega)
    have h432 : (I.filter (fun x => x % 432 = 0)).card = 4 * M := by
      have hi : 27648 * M = 25920 * M + 4 * M * 432 := by omega
      simp only [I, hi]; exact card_filter_mod_eq (25920 * M) (4 * M) 432 0 (by omega)
    have hinc := Finset.card_union_add_card_inter S16 S54
    rw [← hU, hI, h16, h54, h432] at hinc
    omega
  have c6 : (J6 M).card = 392 * M := by
    set I := Finset.Icc (27648 * M + 1) (29160 * M)
    set S4 := I.filter (fun x => x % 4 = 2)
    set S108 := I.filter (fun x => x % 108 = 0)
    have hU : J6 M = S4 ∪ S108 := by
      ext x; simp only [J6, S4, S108, I, Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint S4 S108 := by
      rw [Finset.disjoint_left]; intro x h1 h2
      simp only [S4, S108, Finset.mem_filter] at h1 h2; omega
    have h4 : S4.card = 378 * M := by
      have hi : 29160 * M = 27648 * M + 378 * M * 4 := by omega
      simp only [S4, I, hi]; exact card_filter_mod_eq (27648 * M) (378 * M) 4 2 (by omega)
    have h108 : S108.card = 14 * M := by
      have hi : 29160 * M = 27648 * M + 14 * M * 108 := by omega
      simp only [S108, I, hi]; exact card_filter_mod_eq (27648 * M) (14 * M) 108 0 (by omega)
    rw [hU, Finset.card_union_of_disjoint hdisj, h4, h108]; omega
  have c7 : (J7 M).card = 1350 * M := by
    have hi : 34560 * M = 29160 * M + 1350 * M * 4 := by omega
    simp only [J7, hi]; exact card_filter_mod_eq (29160 * M) (1350 * M) 4 2 (by omega)
  have hle : (Forb M).card ≤
      (J1 M).card + (J2 M).card + (J3 M).card + (J4 M).card + (J5 M).card + (J6 M).card + (J7 M).card := by
    simp only [Forb]
    calc (J1 M ∪ J2 M ∪ J3 M ∪ J4 M ∪ J5 M ∪ J6 M ∪ J7 M).card
        ≤ (J1 M ∪ J2 M ∪ J3 M ∪ J4 M ∪ J5 M ∪ J6 M).card + (J7 M).card := Finset.card_union_le _ _
      _ ≤ (J1 M ∪ J2 M ∪ J3 M ∪ J4 M ∪ J5 M).card + (J6 M).card + (J7 M).card := by
          have := Finset.card_union_le (J1 M ∪ J2 M ∪ J3 M ∪ J4 M ∪ J5 M) (J6 M); omega
      _ ≤ (J1 M ∪ J2 M ∪ J3 M ∪ J4 M).card + (J5 M).card + (J6 M).card + (J7 M).card := by
          have := Finset.card_union_le (J1 M ∪ J2 M ∪ J3 M ∪ J4 M) (J5 M); omega
      _ ≤ (J1 M ∪ J2 M ∪ J3 M).card + (J4 M).card + (J5 M).card + (J6 M).card + (J7 M).card := by
          have := Finset.card_union_le (J1 M ∪ J2 M ∪ J3 M) (J4 M); omega
      _ ≤ (J1 M ∪ J2 M).card + (J3 M).card + (J4 M).card + (J5 M).card + (J6 M).card + (J7 M).card := by
          have := Finset.card_union_le (J1 M ∪ J2 M) (J3 M); omega
      _ ≤ (J1 M).card + (J2 M).card + (J3 M).card + (J4 M).card + (J5 M).card + (J6 M).card + (J7 M).card := by
          have := Finset.card_union_le (J1 M) (J2 M); omega
  omega

private lemma card_BoundaryBad_le (M : ℕ) : (BoundaryBad M).card ≤ 48032 := by
  simp only [BoundaryBad]
  refine (Finset.card_biUnion_le).trans ?_
  have h1 : ∀ c : ℕ, (({2, 3, 4, 5} : Finset ℕ).biUnion fun k =>
      Finset.Icc (k * c - 750) (k * c + 750)).card ≤ 6004 := by
    intro c
    refine (Finset.card_biUnion_le).trans ?_
    have h2 : ∀ k ∈ ({2, 3, 4, 5} : Finset ℕ), (Finset.Icc (k * c - 750) (k * c + 750)).card ≤ 1501 := by
      intro k _; rw [Nat.card_Icc]; omega
    calc ∑ k ∈ ({2, 3, 4, 5} : Finset ℕ), (Finset.Icc (k * c - 750) (k * c + 750)).card
        ≤ ∑ _k ∈ ({2, 3, 4, 5} : Finset ℕ), 1501 := Finset.sum_le_sum h2
      _ = ({2, 3, 4, 5} : Finset ℕ).card * 1501 := by simp
      _ ≤ 4 * 1501 := Nat.mul_le_mul_right 1501 (by decide)
      _ = 6004 := by norm_num
  calc ∑ c ∈ ({6480 * M, 6912 * M, 8640 * M, 9720 * M, 10368 * M, 11520 * M, 12960 * M, 13824 * M} : Finset ℕ),
        (({2, 3, 4, 5} : Finset ℕ).biUnion fun k => Finset.Icc (k * c - 750) (k * c + 750)).card
      ≤ ∑ _c ∈ ({6480 * M, 6912 * M, 8640 * M, 9720 * M, 10368 * M, 11520 * M, 12960 * M, 13824 * M} : Finset ℕ),
          6004 := Finset.sum_le_sum (fun c _ => h1 c)
    _ = ({6480 * M, 6912 * M, 8640 * M, 9720 * M, 10368 * M, 11520 * M, 12960 * M, 13824 * M} : Finset ℕ).card * 6004 := by
        simp
    _ ≤ 8 * 6004 := by
        refine Nat.mul_le_mul_right 6004 ?_
        calc ({6480 * M, 6912 * M, 8640 * M, 9720 * M, 10368 * M, 11520 * M, 12960 * M, 13824 * M} : Finset ℕ).card
            ≤ 1 + ({6912 * M, 8640 * M, 9720 * M, 10368 * M, 11520 * M, 12960 * M, 13824 * M} : Finset ℕ).card := by
              have := Finset.card_insert_le (6480 * M) {6912 * M, 8640 * M, 9720 * M, 10368 * M, 11520 * M, 12960 * M, 13824 * M}; omega
          _ ≤ 2 + ({8640 * M, 9720 * M, 10368 * M, 11520 * M, 12960 * M, 13824 * M} : Finset ℕ).card := by
              have := Finset.card_insert_le (6912 * M) {8640 * M, 9720 * M, 10368 * M, 11520 * M, 12960 * M, 13824 * M}; omega
          _ ≤ 3 + ({9720 * M, 10368 * M, 11520 * M, 12960 * M, 13824 * M} : Finset ℕ).card := by
              have := Finset.card_insert_le (8640 * M) {9720 * M, 10368 * M, 11520 * M, 12960 * M, 13824 * M}; omega
          _ ≤ 4 + ({10368 * M, 11520 * M, 12960 * M, 13824 * M} : Finset ℕ).card := by
              have := Finset.card_insert_le (9720 * M) {10368 * M, 11520 * M, 12960 * M, 13824 * M}; omega
          _ ≤ 5 + ({11520 * M, 12960 * M, 13824 * M} : Finset ℕ).card := by
              have := Finset.card_insert_le (10368 * M) {11520 * M, 12960 * M, 13824 * M}; omega
          _ ≤ 6 + ({12960 * M, 13824 * M} : Finset ℕ).card := by
              have := Finset.card_insert_le (11520 * M) {12960 * M, 13824 * M}; omega
          _ ≤ 7 + ({13824 * M} : Finset ℕ).card := by
              have := Finset.card_insert_le (12960 * M) {13824 * M}; omega
          _ = 8 := by simp
    _ = 48032 := by norm_num

/-! ### Consecutive-sum-freeness of `Bset M` -/

private lemma Bset_consecutiveSumFree {M : ℕ} (hM : 1 ≤ M) : ConsecutiveSumFree (Bset M) := by
  intro m n hcard hmem
  set S := Finset.Icc m n ∩ Bset M with hSdef
  have hsum_le : ∑ a ∈ S, a ≤ 17280 * M := (mem_Bset_bounds hmem).2
  have hcard_le2 : S.card ≤ 2 := by
    by_contra hgt
    have hge3 : 3 ≤ S.card := by omega
    have hlb : ∑ _a ∈ S, (5760 * M + 1) ≤ ∑ a ∈ S, a :=
      Finset.sum_le_sum (fun a ha => (mem_Bset_bounds (Finset.mem_inter.mp ha).2).1)
    simp only [Finset.sum_const, smul_eq_mul] at hlb
    nlinarith
  have hcard2 : S.card = 2 := by omega
  obtain ⟨x, y, hxy, hSxy⟩ := Finset.card_eq_two.mp hcard2
  wlog hlt : x < y generalizing x y
  · exact this y x hxy.symm (by rw [hSxy, Finset.pair_comm]) (by omega)
  have hxS : x ∈ S := by rw [hSxy]; simp
  have hyS : y ∈ S := by rw [hSxy]; simp
  have hxB : x ∈ Bset M := (Finset.mem_inter.mp hxS).2
  have hyB : y ∈ Bset M := (Finset.mem_inter.mp hyS).2
  have hxI : x ∈ Finset.Icc m n := (Finset.mem_inter.mp hxS).1
  have hyI : y ∈ Finset.Icc m n := (Finset.mem_inter.mp hyS).1
  have hsum_eq : ∑ a ∈ S, a = x + y := by rw [hSxy, Finset.sum_pair hxy]
  rw [hsum_eq] at hsum_le hmem
  have hno_between : ∀ z ∈ Bset M, x < z → y ≤ z := by
    intro z hzB hxz
    by_contra hzy
    have hzI : z ∈ Finset.Icc m n := by
      simp only [Finset.mem_Icc] at hxI hyI ⊢; omega
    have hzS : z ∈ S := Finset.mem_inter.mpr ⟨hzI, hzB⟩
    rw [hSxy] at hzS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzS
    omega
  have hx_lt : x < 8640 * M := by omega
  by_cases hx1 : x ≤ 6480 * M
  · have hx0a := (mem_Bset_iff_B0a hx1).mp hxB
    simp only [B0a, Finset.mem_filter, Finset.mem_Icc, p0a] at hx0a
    by_cases htop : x + 12 ≤ 6480 * M
    · have hnext : x + 12 ∈ Bset M := (mem_Bset_iff_B0a htop).mpr (by
        simp only [B0a, Finset.mem_filter, Finset.mem_Icc, p0a]; omega)
      have hyle : y ≤ x + 12 := hno_between (x + 12) hnext (by omega)
      have hy0a := (mem_Bset_iff_B0a (by omega)).mp hyB
      simp only [B0a, Finset.mem_filter, Finset.mem_Icc, p0a] at hy0a
      have hyeq : y = x + 12 := by omega
      have hxy2b := (mem_Bset_iff_B2b (by omega) (by omega)).mp hmem
      simp only [B2b, Finset.mem_filter, Finset.mem_Icc, p2b] at hxy2b
      omega
    · have hxeq : x = 6480 * M - 6 := by omega
      have hnext : 6480 * M + 2 ∈ Bset M := (mem_Bset_iff_B0b (by omega) (by omega)).mpr (by
        simp only [B0b, Finset.mem_filter, Finset.mem_Icc, p0b]; omega)
      have hyle : y ≤ 6480 * M + 2 := hno_between (6480 * M + 2) hnext (by omega)
      have hyeq : y = 6480 * M + 2 := by
        by_cases hy0 : y ≤ 6480 * M
        · have hy0a := (mem_Bset_iff_B0a hy0).mp hyB
          simp only [B0a, Finset.mem_filter, Finset.mem_Icc, p0a] at hy0a; omega
        · have hy0b := (mem_Bset_iff_B0b (by omega) (by omega)).mp hyB
          simp only [B0b, Finset.mem_filter, Finset.mem_Icc, p0b] at hy0b; omega
      have hxy2b := (mem_Bset_iff_B2b (by omega) (by omega)).mp hmem
      simp only [B2b, Finset.mem_filter, Finset.mem_Icc, p2b] at hxy2b
      omega
  · by_cases hx2 : x ≤ 6912 * M
    · have hx0b := (mem_Bset_iff_B0b (by omega) hx2).mp hxB
      simp only [B0b, Finset.mem_filter, Finset.mem_Icc, p0b] at hx0b
      by_cases htop : x + 4 ≤ 6912 * M
      · have hnext : x + 4 ∈ Bset M := (mem_Bset_iff_B0b (by omega) htop).mpr (by
          simp only [B0b, Finset.mem_filter, Finset.mem_Icc, p0b]; omega)
        have hyle : y ≤ x + 4 := hno_between (x + 4) hnext (by omega)
        have hy0b := (mem_Bset_iff_B0b (by omega) (by omega)).mp hyB
        simp only [B0b, Finset.mem_filter, Finset.mem_Icc, p0b] at hy0b
        have hyeq : y = x + 4 := by omega
        have hxy2c := (mem_Bset_iff_B2c (by omega) (by omega)).mp hmem
        simp only [B2c, Finset.mem_filter, Finset.mem_Icc, p2c] at hxy2c
        omega
      · have hxeq : x = 6912 * M - 2 := by omega
        have hnext : 6912 * M + 1 ∈ Bset M := (mem_Bset_iff_B1 (by omega) (by omega)).mpr (by
          simp only [B1, Finset.mem_Icc]; omega)
        have hyle : y ≤ 6912 * M + 1 := hno_between (6912 * M + 1) hnext (by omega)
        have hyeq : y = 6912 * M + 1 := by
          by_cases hy0 : y ≤ 6912 * M
          · have hy0b := (mem_Bset_iff_B0b (by omega) hy0).mp hyB
            simp only [B0b, Finset.mem_filter, Finset.mem_Icc, p0b] at hy0b; omega
          · omega
        have hxy2c := (mem_Bset_iff_B2c (by omega) (by omega)).mp hmem
        simp only [B2c, Finset.mem_filter, Finset.mem_Icc, p2c] at hxy2c
        omega
    · have hnext : x + 1 ∈ Bset M := (mem_Bset_iff_B1 (by omega) (by omega)).mpr (by
        simp only [B1, Finset.mem_Icc]; omega)
      have hyle : y ≤ x + 1 := hno_between (x + 1) hnext (by omega)
      have hyeq : y = x + 1 := by omega
      have hxy3 := (mem_Bset_iff_B3 (by omega)).mp hmem
      simp only [B3, Finset.mem_filter, Finset.mem_Icc, p3] at hxy3
      omega

/-! ### Window coverage for crossing sums -/

private lemma exists_mem_Bset_window {M : ℕ} (hM : 1 ≤ M) (x : ℕ)
    (hx1 : 5760 * M + 1 ≤ x) (hx2 : x + 24 ≤ 17280 * M) :
    ∃ y ∈ Bset M, x ≤ y ∧ y ≤ x + 24 := by
  by_cases h1 : x ≤ 6480 * M - 12
  · obtain ⟨y, hy1, hy2, hy3⟩ := exists_mod_eq_in x 12 6 (by omega)
    refine ⟨y, (mem_Bset_iff_B0a (by omega)).mpr ?_, hy1, by omega⟩
    simp only [B0a, Finset.mem_filter, Finset.mem_Icc, p0a]; omega
  · by_cases h2 : x ≤ 6480 * M
    · refine ⟨6480 * M + 2, (mem_Bset_iff_B0b (by omega) (by omega)).mpr ?_, by omega, by omega⟩
      simp only [B0b, Finset.mem_filter, Finset.mem_Icc, p0b]; omega
    · by_cases h3 : x ≤ 6912 * M - 4
      · obtain ⟨y, hy1, hy2, hy3⟩ := exists_mod_eq_in x 4 2 (by omega)
        refine ⟨y, (mem_Bset_iff_B0b (by omega) (by omega)).mpr ?_, hy1, by omega⟩
        simp only [B0b, Finset.mem_filter, Finset.mem_Icc, p0b]; omega
      · by_cases h4 : x ≤ 6912 * M
        · refine ⟨6912 * M + 1, (mem_Bset_iff_B1 (by omega) (by omega)).mpr ?_, by omega, by omega⟩
          simp only [B1, Finset.mem_Icc]; omega
        · by_cases h5 : x ≤ 8640 * M
          · refine ⟨x, (mem_Bset_iff_B1 (by omega) h5).mpr ?_, le_rfl, by omega⟩
            simp only [B1, Finset.mem_Icc]; omega
          · by_cases h6 : x ≤ 9720 * M - 18
            · obtain ⟨y, hy1, hy2, hy3⟩ := exists_mod_eq_in x 18 0 (by omega)
              refine ⟨y, (mem_Bset_iff_B20a (by omega) (by omega)).mpr ?_, hy1, by omega⟩
              simp only [B20a, Finset.mem_filter, Finset.mem_Icc, p20a]; omega
            · by_cases h7 : x ≤ 9720 * M
              · refine ⟨9720 * M, (mem_Bset_iff_B20a (by omega) (by omega)).mpr ?_, by omega, by omega⟩
                simp only [B20a, Finset.mem_filter, Finset.mem_Icc, p20a]; omega
              · by_cases h8 : x ≤ 10368 * M - 24
                · obtain ⟨y, hy1, hy2, hy3⟩ := exists_mod_eq_in x 24 0 (by omega)
                  refine ⟨y, (mem_Bset_iff_B20b (by omega) (by omega)).mpr ?_, hy1, by omega⟩
                  simp only [B20b, Finset.mem_filter, Finset.mem_Icc, p20b]
                  exact ⟨⟨by omega, by omega⟩, Or.inl hy3⟩
                · by_cases h9 : x ≤ 10368 * M
                  · refine ⟨10368 * M, (mem_Bset_iff_B20b (by omega) (by omega)).mpr ?_, by omega, by omega⟩
                    simp only [B20b, Finset.mem_filter, Finset.mem_Icc, p20b]
                    exact ⟨⟨by omega, by omega⟩, Or.inl (by omega)⟩
                  · by_cases h10 : x ≤ 11520 * M - 12
                    · obtain ⟨y, hy1, hy2, hy3⟩ := exists_mod_eq_in x 12 1 (by omega)
                      refine ⟨y, (mem_Bset_iff_B2a (by omega) (by omega)).mpr ?_, hy1, by omega⟩
                      simp only [B2a, Finset.mem_filter, Finset.mem_Icc, p2a]
                      exact ⟨⟨by omega, by omega⟩, Or.inl hy3⟩
                    · by_cases h11 : x ≤ 11520 * M
                      · refine ⟨11520 * M + 1, (mem_Bset_iff_B2b (by omega) (by omega)).mpr ?_, by omega, by omega⟩
                        simp only [B2b, Finset.mem_filter, Finset.mem_Icc, p2b]
                        exact ⟨⟨by omega, by omega⟩, Or.inl (by omega)⟩
                      · by_cases h12 : x ≤ 12960 * M - 16
                        · obtain ⟨y, hy1, hy2, hy3⟩ := exists_mod_eq_in x 3 1 (by omega)
                          refine ⟨y, (mem_Bset_iff_B2b (by omega) (by omega)).mpr ?_, hy1, by omega⟩
                          simp only [B2b, Finset.mem_filter, Finset.mem_Icc, p2b]
                          exact ⟨⟨by omega, by omega⟩, Or.inl hy3⟩
                        · by_cases h13 : x ≤ 12960 * M
                          · refine ⟨12960 * M + 4, (mem_Bset_iff_B2c (by omega) (by omega)).mpr ?_, by omega, by omega⟩
                            simp only [B2c, Finset.mem_filter, Finset.mem_Icc, p2c]
                            exact ⟨⟨by omega, by omega⟩, Or.inl (by omega)⟩
                          · by_cases h14 : x ≤ 13824 * M - 16
                            · obtain ⟨y, hy1, hy2, hy3⟩ := exists_mod_eq_in x 16 4 (by omega)
                              refine ⟨y, (mem_Bset_iff_B2c (by omega) (by omega)).mpr ?_, hy1, by omega⟩
                              simp only [B2c, Finset.mem_filter, Finset.mem_Icc, p2c]
                              exact ⟨⟨by omega, by omega⟩, Or.inl hy3⟩
                            · by_cases h15 : x ≤ 13824 * M
                              · refine ⟨13824 * M + 2, (mem_Bset_iff_B3 (by omega)).mpr ?_, by omega, by omega⟩
                                simp only [B3, Finset.mem_filter, Finset.mem_Icc, p3]; omega
                              · obtain ⟨y, hy1, hy2, hy3⟩ := exists_mod_eq_in x 2 0 (by omega)
                                refine ⟨y, (mem_Bset_iff_B3 (by omega)).mpr ?_, hy1, by omega⟩
                                simp only [B3, Finset.mem_filter, Finset.mem_Icc, p3]; omega

private lemma diam_le_of_card_le_five {M a b : ℕ} (hM : 1 ≤ M)
    (ha : a ∈ Bset M) (hb : b ∈ Bset M)
    (hcard : (Finset.Icc a b ∩ Bset M).card ≤ 5) :
    b < a + 150 := by
  by_contra hge
  have hle : a + 150 ≤ b := by omega
  have ha1 := (mem_Bset_bounds ha).1
  have hb2 := (mem_Bset_bounds hb).2
  have hw : ∀ j : ℕ, j < 6 → ∃ y ∈ Bset M, a + 25 * j ≤ y ∧ y ≤ a + 25 * j + 24 := by
    intro j hj
    exact exists_mem_Bset_window hM (a + 25 * j) (by omega) (by omega)
  obtain ⟨y0, hy0B, hy0l, hy0r⟩ := hw 0 (by omega)
  obtain ⟨y1, hy1B, hy1l, hy1r⟩ := hw 1 (by omega)
  obtain ⟨y2, hy2B, hy2l, hy2r⟩ := hw 2 (by omega)
  obtain ⟨y3, hy3B, hy3l, hy3r⟩ := hw 3 (by omega)
  obtain ⟨y4, hy4B, hy4l, hy4r⟩ := hw 4 (by omega)
  obtain ⟨y5, hy5B, hy5l, hy5r⟩ := hw 5 (by omega)
  have hsub : ({y0, y1, y2, y3, y4, y5} : Finset ℕ) ⊆ Finset.Icc a b ∩ Bset M := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact Finset.mem_inter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by assumption⟩
  have h6 : ({y0, y1, y2, y3, y4, y5} : Finset ℕ).card = 6 := by
    rw [Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_pair (by omega)]
  have := Finset.card_le_card hsub
  omega

/-! ### Single-piece sum characterizations -/

private lemma sum_bounds_of_Icc {S : Finset ℕ} {L R : ℕ}
    (hS : ∀ x ∈ S, L < x ∧ x ≤ R) :
    S.card * L < ∑ x ∈ S, x ∨ S.card = 0 := by
  by_cases h0 : S.card = 0
  · exact Or.inr h0
  · left
    have hlb : ∑ _x ∈ S, (L + 1) ≤ ∑ x ∈ S, x :=
      Finset.sum_le_sum (fun x hx => by have := (hS x hx).1; omega)
    simp only [Finset.sum_const, smul_eq_mul] at hlb
    have hpos : 0 < S.card := Nat.pos_of_ne_zero h0
    nlinarith

private lemma sum_upper_of_Icc {S : Finset ℕ} {R : ℕ}
    (hS : ∀ x ∈ S, x ≤ R) :
    ∑ x ∈ S, x ≤ S.card * R := by
  calc ∑ x ∈ S, x ≤ ∑ _x ∈ S, R := Finset.sum_le_sum hS
    _ = S.card * R := by simp

private lemma single_piece_B0a {M a b : ℕ} (hM : 1 ≤ M)
    (ha1 : 5760 * M < a) (hb2 : b ≤ 6480 * M)
    (haP : p0a a)
    (hcard : 2 ≤ ((Finset.Icc a b).filter p0a).card)
    (hsum_lo : 17280 * M < ∑ x ∈ (Finset.Icc a b).filter p0a, x)
    (hsum_hi : ∑ x ∈ (Finset.Icc a b).filter p0a, x ≤ 34560 * M) :
    (∑ x ∈ (Finset.Icc a b).filter p0a, x) ∈ Forb M := by
  set S := (Finset.Icc a b).filter p0a with hSdef
  have hmem : ∀ x ∈ S, 5760 * M < x ∧ x ≤ 6480 * M := by
    intro x hx; simp only [hSdef, Finset.mem_filter, Finset.mem_Icc] at hx; omega
  have hlo := (sum_bounds_of_Icc hmem).resolve_right (by omega)
  have hhi := sum_upper_of_Icc (fun x hx => (hmem x hx).2)
  have hk_hi : S.card ≤ 5 := by nlinarith
  have hk_lo : 3 ≤ S.card := by nlinarith
  simp only [p0a] at haP
  have hcases : S.card = 3 ∨ S.card = 4 ∨ S.card = 5 := by omega
  rcases hcases with h3 | h4 | h5
  · have hsum : ∑ x ∈ S, x = a + (a + 12) + (a + 24) :=
      sum_filter_Icc_eq_three (p := p0a) (a := a) (b := b) (u₁ := a + 12) (u₂ := a + 24)
        (by omega) (by omega)
        (by ext x; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton, p0a]; omega)
        h3
    simp only [Forb, Finset.mem_union]
    left; left; left; left; left; left
    simp only [J1, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, by nlinarith⟩, by omega⟩
  · have hsum : ∑ x ∈ S, x = a + (a + 12) + (a + 24) + (a + 36) :=
      sum_filter_Icc_eq_four (p := p0a) (a := a) (b := b) (u₁ := a + 12) (u₂ := a + 24) (u₃ := a + 36)
        (by omega) (by omega) (by omega)
        (by ext x; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton, p0a]; omega)
        h4
    simp only [Forb, Finset.mem_union]
    left; left; left; right
    simp only [J4, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by nlinarith, by nlinarith⟩, by omega⟩
  · have hsum : ∑ x ∈ S, x = a + (a + 12) + (a + 24) + (a + 36) + (a + 48) :=
      sum_filter_Icc_eq_five (p := p0a) (a := a) (b := b)
        (u₁ := a + 12) (u₂ := a + 24) (u₃ := a + 36) (u₄ := a + 48)
        (by omega) (by omega) (by omega) (by omega)
        (by ext x; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton, p0a]; omega)
        h5
    by_cases hsplit : ∑ x ∈ S, x ≤ 29160 * M
    · simp only [Forb, Finset.mem_union]
      left; right
      simp only [J6, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by nlinarith, hsplit⟩, Or.inl (by omega)⟩
    · simp only [Forb, Finset.mem_union]
      right
      simp only [J7, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, hsum_hi⟩, by omega⟩

private lemma single_piece_B0b {M a b : ℕ} (hM : 1 ≤ M)
    (ha1 : 6480 * M < a) (hb2 : b ≤ 6912 * M)
    (haP : p0b a)
    (hcard : 2 ≤ ((Finset.Icc a b).filter p0b).card)
    (hsum_lo : 17280 * M < ∑ x ∈ (Finset.Icc a b).filter p0b, x)
    (hsum_hi : ∑ x ∈ (Finset.Icc a b).filter p0b, x ≤ 34560 * M) :
    (∑ x ∈ (Finset.Icc a b).filter p0b, x) ∈ Forb M := by
  set S := (Finset.Icc a b).filter p0b with hSdef
  have hmem : ∀ x ∈ S, 6480 * M < x ∧ x ≤ 6912 * M := by
    intro x hx; simp only [hSdef, Finset.mem_filter, Finset.mem_Icc] at hx; omega
  have hlo := (sum_bounds_of_Icc hmem).resolve_right (by omega)
  have hhi := sum_upper_of_Icc (fun x hx => (hmem x hx).2)
  have hk_hi : S.card ≤ 5 := by nlinarith
  have hk_lo : 3 ≤ S.card := by nlinarith
  simp only [p0b] at haP
  have hcases : S.card = 3 ∨ S.card = 4 ∨ S.card = 5 := by omega
  rcases hcases with h3 | h4 | h5
  · have hsum : ∑ x ∈ S, x = a + (a + 4) + (a + 8) :=
      sum_filter_Icc_eq_three (p := p0b) (a := a) (b := b) (u₁ := a + 4) (u₂ := a + 8)
        (by omega) (by omega)
        (by ext x; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton, p0b]; omega)
        h3
    simp only [Forb, Finset.mem_union]
    left; left; left; left; left; right
    simp only [J2, Finset.mem_filter, Finset.mem_Icc]
    have hm12 : (∑ x ∈ S, x) % 12 = 6 := by omega
    refine ⟨⟨by nlinarith, by nlinarith⟩, ?_⟩
    have h48 : (∑ x ∈ S, x) % 48 = 6 ∨ (∑ x ∈ S, x) % 48 = 18 ∨
        (∑ x ∈ S, x) % 48 = 30 ∨ (∑ x ∈ S, x) % 48 = 42 := by omega
    rcases h48 with h | h | h | h <;> simp [h]
  · have hsum : ∑ x ∈ S, x = a + (a + 4) + (a + 8) + (a + 12) :=
      sum_filter_Icc_eq_four (p := p0b) (a := a) (b := b) (u₁ := a + 4) (u₂ := a + 8) (u₃ := a + 12)
        (by omega) (by omega) (by omega)
        (by ext x; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton, p0b]; omega)
        h4
    simp only [Forb, Finset.mem_union]
    left; left; right
    simp only [J5, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by nlinarith, by nlinarith⟩, Or.inl (by omega)⟩
  · have hsum : ∑ x ∈ S, x = a + (a + 4) + (a + 8) + (a + 12) + (a + 16) :=
      sum_filter_Icc_eq_five (p := p0b) (a := a) (b := b)
        (u₁ := a + 4) (u₂ := a + 8) (u₃ := a + 12) (u₄ := a + 16)
        (by omega) (by omega) (by omega) (by omega)
        (by ext x; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton, p0b]; omega)
        h5
    simp only [Forb, Finset.mem_union]
    right
    simp only [J7, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by nlinarith, hsum_hi⟩, by omega⟩

private lemma single_piece_B1 {M a b : ℕ}
    (ha1 : 6912 * M < a) (hb2 : b ≤ 8640 * M) (hab : a ≤ b)
    (hcard : 2 ≤ (Finset.Icc a b).card)
    (hsum_lo : 17280 * M < ∑ x ∈ Finset.Icc a b, x)
    (hsum_hi : ∑ x ∈ Finset.Icc a b, x ≤ 34560 * M) :
    (∑ x ∈ Finset.Icc a b, x) ∈ Forb M := by
  set S := Finset.Icc a b with hSdef
  have hmem : ∀ x ∈ S, 6912 * M < x ∧ x ≤ 8640 * M := by
    intro x hx; simp only [hSdef, Finset.mem_Icc] at hx; omega
  have hlo := (sum_bounds_of_Icc hmem).resolve_right (by omega)
  have hhi := sum_upper_of_Icc (fun x hx => (hmem x hx).2)
  have hk_hi : S.card ≤ 4 := by nlinarith
  have hk_lo : 3 ≤ S.card := by nlinarith
  have hcard_eq : S.card = b + 1 - a := by rw [hSdef, Nat.card_Icc]
  have hcases : S.card = 3 ∨ S.card = 4 := by omega
  rcases hcases with h3 | h4
  · have hbe : b = a + 2 := by omega
    have hSeq : S = {a, a + 1, a + 2} := by
      ext x; simp only [hSdef, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
    have hsum : ∑ x ∈ S, x = 3 * a + 3 := by
      rw [hSeq, Finset.sum_insert (by simp), Finset.sum_pair (by omega)]; omega
    by_cases hsplit : ∑ x ∈ S, x ≤ 23040 * M
    · simp only [Forb, Finset.mem_union]
      left; left; left; left; right
      simp only [J3, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by nlinarith, hsplit⟩, ?_⟩
      have h24 : (∑ x ∈ S, x) % 24 = 0 ∨ (∑ x ∈ S, x) % 24 = 3 ∨ (∑ x ∈ S, x) % 24 = 6 ∨
          (∑ x ∈ S, x) % 24 = 9 ∨ (∑ x ∈ S, x) % 24 = 12 ∨ (∑ x ∈ S, x) % 24 = 15 ∨
          (∑ x ∈ S, x) % 24 = 18 ∨ (∑ x ∈ S, x) % 24 = 21 := by omega
      rcases h24 with h | h | h | h | h | h | h | h <;> simp [h]
    · simp only [Forb, Finset.mem_union]
      left; left; left; right
      simp only [J4, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by nlinarith⟩, by omega⟩
  · have hbe : b = a + 3 := by omega
    have hSeq : S = {a, a + 1, a + 2, a + 3} := by
      ext x; simp only [hSdef, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
    have hsum : ∑ x ∈ S, x = 4 * a + 6 := by
      rw [hSeq, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
          Finset.sum_pair (by omega)]; omega
    by_cases hsplit : ∑ x ∈ S, x ≤ 29160 * M
    · simp only [Forb, Finset.mem_union]
      left; right
      simp only [J6, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by nlinarith, hsplit⟩, Or.inl (by omega)⟩
    · simp only [Forb, Finset.mem_union]
      right
      simp only [J7, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, hsum_hi⟩, by omega⟩

private lemma single_piece_B20a {M a b : ℕ}
    (ha1 : 8640 * M < a) (hb2 : b ≤ 9720 * M)
    (haP : p20a a)
    (hcard : 2 ≤ ((Finset.Icc a b).filter p20a).card)
    (hsum_hi : ∑ x ∈ (Finset.Icc a b).filter p20a, x ≤ 34560 * M) :
    (∑ x ∈ (Finset.Icc a b).filter p20a, x) ∈ Forb M := by
  set S := (Finset.Icc a b).filter p20a with hSdef
  have hmem : ∀ x ∈ S, 8640 * M < x ∧ x ≤ 9720 * M := by
    intro x hx; simp only [hSdef, Finset.mem_filter, Finset.mem_Icc] at hx; omega
  have hlo := (sum_bounds_of_Icc hmem).resolve_right (by omega)
  have hhi := sum_upper_of_Icc (fun x hx => (hmem x hx).2)
  have hk_hi : S.card ≤ 3 := by nlinarith
  simp only [p20a] at haP
  have hcases : S.card = 2 ∨ S.card = 3 := by omega
  rcases hcases with h2 | h3
  · have hsum : ∑ x ∈ S, x = a + (a + 18) :=
      sum_filter_Icc_eq_two (p := p20a) (a := a) (b := b) (u₁ := a + 18)
        (by omega)
        (by ext x; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton, p20a]; omega)
        h2
    simp only [Forb, Finset.mem_union]
    left; left; left; left; left; left
    simp only [J1, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by nlinarith, by nlinarith⟩, by omega⟩
  · have hsum : ∑ x ∈ S, x = a + (a + 18) + (a + 36) :=
      sum_filter_Icc_eq_three (p := p20a) (a := a) (b := b) (u₁ := a + 18) (u₂ := a + 36)
        (by omega) (by omega)
        (by ext x; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton, p20a]; omega)
        h3
    by_cases hsplit : ∑ x ∈ S, x ≤ 27648 * M
    · simp only [Forb, Finset.mem_union]
      left; left; right
      simp only [J5, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by nlinarith, hsplit⟩, Or.inr (by omega)⟩
    · simp only [Forb, Finset.mem_union]
      left; right
      simp only [J6, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by nlinarith⟩, by omega⟩

private lemma single_piece_B20b {M a b : ℕ} (hM : 1 ≤ M)
    (ha1 : 9720 * M < a) (hb2 : b ≤ 10368 * M)
    (haP : p20b a)
    (hcard : 2 ≤ ((Finset.Icc a b).filter p20b).card)
    (hsum_hi : ∑ x ∈ (Finset.Icc a b).filter p20b, x ≤ 34560 * M) :
    (∑ x ∈ (Finset.Icc a b).filter p20b, x) ∈ Forb M := by
  set S := (Finset.Icc a b).filter p20b with hSdef
  have hmem : ∀ x ∈ S, 9720 * M < x ∧ x ≤ 10368 * M := by
    intro x hx; simp only [hSdef, Finset.mem_filter, Finset.mem_Icc] at hx; omega
  have hlo := (sum_bounds_of_Icc hmem).resolve_right (by omega)
  have hhi := sum_upper_of_Icc (fun x hx => (hmem x hx).2)
  have hk_hi : S.card ≤ 3 := by nlinarith
  simp only [p20b] at haP
  have hcases : S.card = 2 ∨ S.card = 3 := by omega
  rcases hcases with h2 | h3
  · simp only [Forb, Finset.mem_union]
    left; left; left; left; left; right
    simp only [J2, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by nlinarith, by nlinarith⟩, ?_⟩
    rcases haP with hr | hr | hr | hr | hr | hr
    · have hs : ∑ x ∈ S, x = a + (a + 4) := sum_filter_periodic_two p20b_periodic hr (t1 := 4) (by omega) (by decide) h2
      have : (∑ x ∈ S, x) % 48 = 4 := by omega
      simp [this]
    · have hs : ∑ x ∈ S, x = a + (a + 10) := sum_filter_periodic_two p20b_periodic hr (t1 := 10) (by omega) (by decide) h2
      have : (∑ x ∈ S, x) % 48 = 18 := by omega
      simp [this]
    · have hs : ∑ x ∈ S, x = a + (a + 2) := sum_filter_periodic_two p20b_periodic hr (t1 := 2) (by omega) (by decide) h2
      have : (∑ x ∈ S, x) % 48 = 30 := by omega
      simp [this]
    · have hs : ∑ x ∈ S, x = a + (a + 4) := sum_filter_periodic_two p20b_periodic hr (t1 := 4) (by omega) (by decide) h2
      have : (∑ x ∈ S, x) % 48 = 36 := by omega
      simp [this]
    · have hs : ∑ x ∈ S, x = a + (a + 2) := sum_filter_periodic_two p20b_periodic hr (t1 := 2) (by omega) (by decide) h2
      have : (∑ x ∈ S, x) % 48 = 42 := by omega
      simp [this]
    · have hs : ∑ x ∈ S, x = a + (a + 2) := sum_filter_periodic_two p20b_periodic hr (t1 := 2) (by omega) (by decide) h2
      have : (∑ x ∈ S, x) % 48 = 46 := by omega
      simp [this]
  · simp only [Forb, Finset.mem_union]
    right
    simp only [J7, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by nlinarith, hsum_hi⟩, ?_⟩
    rcases haP with hr | hr | hr | hr | hr | hr
    · have hs : ∑ x ∈ S, x = a + (a + 4) + (a + 14) :=
        sum_filter_periodic_three p20b_periodic hr (t1 := 4) (t2 := 14) (by omega) (by omega) (by decide) h3
      omega
    · have hs : ∑ x ∈ S, x = a + (a + 10) + (a + 12) :=
        sum_filter_periodic_three p20b_periodic hr (t1 := 10) (t2 := 12) (by omega) (by omega) (by decide) h3
      omega
    · have hs : ∑ x ∈ S, x = a + (a + 2) + (a + 6) :=
        sum_filter_periodic_three p20b_periodic hr (t1 := 2) (t2 := 6) (by omega) (by omega) (by decide) h3
      omega
    · have hs : ∑ x ∈ S, x = a + (a + 4) + (a + 6) :=
        sum_filter_periodic_three p20b_periodic hr (t1 := 4) (t2 := 6) (by omega) (by omega) (by decide) h3
      omega
    · have hs : ∑ x ∈ S, x = a + (a + 2) + (a + 4) :=
        sum_filter_periodic_three p20b_periodic hr (t1 := 2) (t2 := 4) (by omega) (by omega) (by decide) h3
      omega
    · have hs : ∑ x ∈ S, x = a + (a + 2) + (a + 6) :=
        sum_filter_periodic_three p20b_periodic hr (t1 := 2) (t2 := 6) (by omega) (by omega) (by decide) h3
      omega

private lemma single_piece_B2a {M a b : ℕ} (hM : 1 ≤ M)
    (ha1 : 10368 * M < a) (hb2 : b ≤ 11520 * M)
    (haP : p2a a)
    (hcard : 2 ≤ ((Finset.Icc a b).filter p2a).card)
    (hsum_hi : ∑ x ∈ (Finset.Icc a b).filter p2a, x ≤ 34560 * M) :
    (∑ x ∈ (Finset.Icc a b).filter p2a, x) ∈ Forb M := by
  set S := (Finset.Icc a b).filter p2a with hSdef
  have hmem : ∀ x ∈ S, 10368 * M < x ∧ x ≤ 11520 * M := by
    intro x hx; simp only [hSdef, Finset.mem_filter, Finset.mem_Icc] at hx; omega
  have hlo := (sum_bounds_of_Icc hmem).resolve_right (by omega)
  have hhi := sum_upper_of_Icc (fun x hx => (hmem x hx).2)
  have hk_hi : S.card ≤ 3 := by nlinarith
  simp only [p2a] at haP
  have hcases : S.card = 2 ∨ S.card = 3 := by omega
  rcases hcases with h2 | h3
  · simp only [Forb, Finset.mem_union]
    left; left; left; left; right
    simp only [J3, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by nlinarith, by nlinarith⟩, ?_⟩
    rcases haP with hr | hr | hr | hr | hr | hr
    · have hs : ∑ x ∈ S, x = a + (a + 1) := sum_filter_periodic_two p2a_periodic hr (t1 := 1) (by omega) (by decide) h2
      have : (∑ x ∈ S, x) % 24 = 3 := by omega
      simp [this]
    · have hs : ∑ x ∈ S, x = a + (a + 1) := sum_filter_periodic_two p2a_periodic hr (t1 := 1) (by omega) (by decide) h2
      have : (∑ x ∈ S, x) % 24 = 5 := by omega
      simp [this]
    · have hs : ∑ x ∈ S, x = a + (a + 2) := sum_filter_periodic_two p2a_periodic hr (t1 := 2) (by omega) (by decide) h2
      have : (∑ x ∈ S, x) % 24 = 8 := by omega
      simp [this]
    · have hs : ∑ x ∈ S, x = a + (a + 5) := sum_filter_periodic_two p2a_periodic hr (t1 := 5) (by omega) (by decide) h2
      have : (∑ x ∈ S, x) % 24 = 15 := by omega
      simp [this]
    · have hs : ∑ x ∈ S, x = a + (a + 1) := sum_filter_periodic_two p2a_periodic hr (t1 := 1) (by omega) (by decide) h2
      have : (∑ x ∈ S, x) % 24 = 21 := by omega
      simp [this]
    · have hs : ∑ x ∈ S, x = a + (a + 2) := sum_filter_periodic_two p2a_periodic hr (t1 := 2) (by omega) (by decide) h2
      have : (∑ x ∈ S, x) % 24 = 0 := by omega
      simp [this]
  · simp only [Forb, Finset.mem_union]
    right
    simp only [J7, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by nlinarith, hsum_hi⟩, ?_⟩
    rcases haP with hr | hr | hr | hr | hr | hr
    · have hs : ∑ x ∈ S, x = a + (a + 1) + (a + 2) :=
        sum_filter_periodic_three p2a_periodic hr (t1 := 1) (t2 := 2) (by omega) (by omega) (by decide) h3
      omega
    · have hs : ∑ x ∈ S, x = a + (a + 1) + (a + 3) :=
        sum_filter_periodic_three p2a_periodic hr (t1 := 1) (t2 := 3) (by omega) (by omega) (by decide) h3
      omega
    · have hs : ∑ x ∈ S, x = a + (a + 2) + (a + 7) :=
        sum_filter_periodic_three p2a_periodic hr (t1 := 2) (t2 := 7) (by omega) (by omega) (by decide) h3
      omega
    · have hs : ∑ x ∈ S, x = a + (a + 5) + (a + 6) :=
        sum_filter_periodic_three p2a_periodic hr (t1 := 5) (t2 := 6) (by omega) (by omega) (by decide) h3
      omega
    · have hs : ∑ x ∈ S, x = a + (a + 1) + (a + 3) :=
        sum_filter_periodic_three p2a_periodic hr (t1 := 1) (t2 := 3) (by omega) (by omega) (by decide) h3
      omega
    · have hs : ∑ x ∈ S, x = a + (a + 2) + (a + 3) :=
        sum_filter_periodic_three p2a_periodic hr (t1 := 2) (t2 := 3) (by omega) (by omega) (by decide) h3
      omega

private lemma single_piece_B2b {M a b : ℕ} (hM : 1 ≤ M)
    (ha1 : 11520 * M < a) (hb2 : b ≤ 12960 * M - 12)
    (haP : p2b a)
    (hcard : 2 ≤ ((Finset.Icc a b).filter p2b).card)
    (hsum_hi : ∑ x ∈ (Finset.Icc a b).filter p2b, x ≤ 34560 * M) :
    (∑ x ∈ (Finset.Icc a b).filter p2b, x) ∈ Forb M := by
  set S := (Finset.Icc a b).filter p2b with hSdef
  have hmem : ∀ x ∈ S, 11520 * M < x ∧ x ≤ 12960 * M := by
    intro x hx; simp only [hSdef, Finset.mem_filter, Finset.mem_Icc] at hx; omega
  have hlo := (sum_bounds_of_Icc hmem).resolve_right (by omega)
  have hhi := sum_upper_of_Icc (fun x hx => (hmem x hx).2)
  have h2 : S.card = 2 := by nlinarith
  simp only [p2b] at haP
  have hmod : (∑ x ∈ S, x) % 3 = 0 := by
    rcases haP with hr | hr
    · have hs : ∑ x ∈ S, x = a + (a + 1) :=
        sum_filter_Icc_eq_two (p := p2b) (a := a) (b := b) (u₁ := a + 1) (by omega)
          (by ext x; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton, p2b]; omega) h2
      omega
    · have hs : ∑ x ∈ S, x = a + (a + 2) :=
        sum_filter_Icc_eq_two (p := p2b) (a := a) (b := b) (u₁ := a + 2) (by omega)
          (by ext x; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton, p2b]; omega) h2
      omega
  simp only [Forb, Finset.mem_union]
  left; left; left; right
  simp only [J4, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨by nlinarith, by nlinarith⟩, hmod⟩

private lemma single_piece_B2c {M a b : ℕ} (hM : 1 ≤ M)
    (ha1 : 12960 * M < a) (hb2 : b ≤ 13824 * M)
    (haP : p2c a)
    (hcard : 2 ≤ ((Finset.Icc a b).filter p2c).card)
    (hsum_hi : ∑ x ∈ (Finset.Icc a b).filter p2c, x ≤ 34560 * M) :
    (∑ x ∈ (Finset.Icc a b).filter p2c, x) ∈ Forb M := by
  set S := (Finset.Icc a b).filter p2c with hSdef
  have hmem : ∀ x ∈ S, 12960 * M < x ∧ x ≤ 13824 * M := by
    intro x hx; simp only [hSdef, Finset.mem_filter, Finset.mem_Icc] at hx; omega
  have hlo := (sum_bounds_of_Icc hmem).resolve_right (by omega)
  have hhi := sum_upper_of_Icc (fun x hx => (hmem x hx).2)
  have h2 : S.card = 2 := by nlinarith
  simp only [p2c] at haP
  have hmod : (∑ x ∈ S, x) % 16 = 0 := by
    have hs : ∑ x ∈ S, x = a + (a + 8) :=
      sum_filter_Icc_eq_two (p := p2c) (a := a) (b := b) (u₁ := a + 8) (by omega)
        (by ext x; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton, p2c]; omega) h2
    omega
  simp only [Forb, Finset.mem_union]
  left; left; right
  simp only [J5, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨by nlinarith, by nlinarith⟩, Or.inl hmod⟩

private lemma single_piece_B3 {M a b : ℕ} (hM : 1 ≤ M)
    (ha1 : 13824 * M < a) (hb2 : b ≤ 17280 * M)
    (haP : p3 a)
    (hcard : 2 ≤ ((Finset.Icc a b).filter p3).card)
    (hsum_hi : ∑ x ∈ (Finset.Icc a b).filter p3, x ≤ 34560 * M) :
    (∑ x ∈ (Finset.Icc a b).filter p3, x) ∈ Forb M := by
  set S := (Finset.Icc a b).filter p3 with hSdef
  have hmem : ∀ x ∈ S, 13824 * M < x ∧ x ≤ 17280 * M := by
    intro x hx; simp only [hSdef, Finset.mem_filter, Finset.mem_Icc] at hx; omega
  have hlo := (sum_bounds_of_Icc hmem).resolve_right (by omega)
  have hhi := sum_upper_of_Icc (fun x hx => (hmem x hx).2)
  have h2 : S.card = 2 := by nlinarith
  simp only [p3] at haP
  have hsum : ∑ x ∈ S, x = a + (a + 2) :=
    sum_filter_Icc_eq_two (p := p3) (a := a) (b := b) (u₁ := a + 2) (by omega)
      (by ext x; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton, p3]; omega) h2
  by_cases hsplit : ∑ x ∈ S, x ≤ 29160 * M
  · simp only [Forb, Finset.mem_union]
    left; right
    simp only [J6, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by nlinarith, hsplit⟩, Or.inl (by omega)⟩
  · simp only [Forb, Finset.mem_union]
    right
    simp only [J7, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, hsum_hi⟩, by omega⟩

/-! ### Covering all consecutive sums of `Bset M` in `(17280*M, 34560*M]` -/

private lemma crossing_mem_BoundaryBad {M a b c : ℕ} (hM : 1 ≤ M)
    (ha : a ∈ Bset M) (hb : b ∈ Bset M)
    (hcard_lo : 2 ≤ (Finset.Icc a b ∩ Bset M).card)
    (hcard_hi : (Finset.Icc a b ∩ Bset M).card ≤ 5)
    (hc_mem : c ∈ ({6480 * M, 6912 * M, 8640 * M, 9720 * M, 10368 * M, 11520 * M, 12960 * M, 13824 * M} : Finset ℕ))
    (hac : a ≤ c) (hcb : c < b) :
    (∑ x ∈ Finset.Icc a b ∩ Bset M, x) ∈ BoundaryBad M := by
  set S := Finset.Icc a b ∩ Bset M with hSdef
  have hdiam : b < a + 150 := diam_le_of_card_le_five hM ha hb hcard_hi
  have hlo : S.card * (c - 150) ≤ ∑ x ∈ S, x := by
    calc S.card * (c - 150) = ∑ _x ∈ S, (c - 150) := by simp
      _ ≤ ∑ x ∈ S, x := Finset.sum_le_sum (fun x hx => by
          have := Finset.mem_Icc.mp (Finset.mem_inter.mp hx).1; omega)
  have hhi : ∑ x ∈ S, x ≤ S.card * (c + 150) := by
    calc ∑ x ∈ S, x ≤ ∑ _x ∈ S, (c + 150) := Finset.sum_le_sum (fun x hx => by
          have := Finset.mem_Icc.mp (Finset.mem_inter.mp hx).1; omega)
      _ = S.card * (c + 150) := by simp
  have hc_ge : 750 ≤ c := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc_mem; omega
  have hlo2 : S.card * c - 750 ≤ ∑ x ∈ S, x := by
    have : S.card * c - 750 ≤ S.card * (c - 150) := by
      have h1 : S.card * (c - 150) + S.card * 150 = S.card * c := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
      omega
    omega
  have hhi2 : ∑ x ∈ S, x ≤ S.card * c + 750 := by
    have : S.card * (c + 150) ≤ S.card * c + 750 := by nlinarith
    omega
  simp only [BoundaryBad, Finset.mem_biUnion, Finset.mem_Icc]
  refine ⟨c, hc_mem, S.card, ?_, hlo2, hhi2⟩
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

private lemma consecSums_subset_Forb_union_BoundaryBad_hi {M a b : ℕ} (hM : 1 ≤ M)
    (haB : a ∈ Bset M) (hbB : b ∈ Bset M) (hab : a ≤ b)
    (ha_gt : 9720 * M < a)
    (hcard : 2 ≤ (Finset.Icc a b ∩ Bset M).card)
    (hcard_le5 : (Finset.Icc a b ∩ Bset M).card ≤ 5)
    (hs_hi : ∑ x ∈ Finset.Icc a b ∩ Bset M, x ≤ 34560 * M) :
    (∑ x ∈ Finset.Icc a b ∩ Bset M, x) ∈ Forb M ∪ BoundaryBad M := by
  set S := Finset.Icc a b ∩ Bset M with hSdef
  have hb_bounds := mem_Bset_bounds hbB
  rw [Finset.mem_union]
  by_cases hc4 : a ≤ 10368 * M
  · by_cases hb4 : b ≤ 10368 * M
    · left
      have hSeq : S = (Finset.Icc a b).filter p20b := by
        ext x; simp only [hSdef, Finset.mem_inter, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨h1, h2⟩, hxB⟩
          exact ⟨⟨h1, h2⟩, (Finset.mem_filter.mp ((mem_Bset_iff_B20b (by omega) (by omega)).mp hxB)).2⟩
        · rintro ⟨⟨h1, h2⟩, hpx⟩
          exact ⟨⟨h1, h2⟩, (mem_Bset_iff_B20b (by omega) (by omega)).mpr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hpx⟩)⟩
      have haP : p20b a := (Finset.mem_filter.mp ((mem_Bset_iff_B20b ha_gt hc4).mp haB)).2
      rw [hSeq] at hcard hs_hi ⊢
      exact single_piece_B20b hM ha_gt hb4 haP hcard hs_hi
    · right
      exact crossing_mem_BoundaryBad (c := 10368 * M) hM haB hbB hcard hcard_le5
        (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]) hc4 (by omega)
  · by_cases hc5 : a ≤ 11520 * M
    · by_cases hb5 : b ≤ 11520 * M
      · left
        have hSeq : S = (Finset.Icc a b).filter p2a := by
          ext x; simp only [hSdef, Finset.mem_inter, Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨h1, h2⟩, hxB⟩
            exact ⟨⟨h1, h2⟩, (Finset.mem_filter.mp ((mem_Bset_iff_B2a (by omega) (by omega)).mp hxB)).2⟩
          · rintro ⟨⟨h1, h2⟩, hpx⟩
            exact ⟨⟨h1, h2⟩, (mem_Bset_iff_B2a (by omega) (by omega)).mpr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hpx⟩)⟩
        have haP : p2a a := (Finset.mem_filter.mp ((mem_Bset_iff_B2a (by omega) hc5).mp haB)).2
        rw [hSeq] at hcard hs_hi ⊢
        exact single_piece_B2a hM (by omega) hb5 haP hcard hs_hi
      · right
        exact crossing_mem_BoundaryBad (c := 11520 * M) hM haB hbB hcard hcard_le5
          (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]) hc5 (by omega)
    · by_cases hc6 : a ≤ 12960 * M
      · by_cases hb6 : b ≤ 12960 * M
        · left
          have hb6' : b ≤ 12960 * M - 12 :=
            (mem_B2b_bounds ((mem_Bset_iff_B2b (by omega) hb6).mp hbB)).2
          have hSeq : S = (Finset.Icc a b).filter p2b := by
            ext x; simp only [hSdef, Finset.mem_inter, Finset.mem_filter, Finset.mem_Icc]
            constructor
            · rintro ⟨⟨h1, h2⟩, hxB⟩
              exact ⟨⟨h1, h2⟩, (Finset.mem_filter.mp ((mem_Bset_iff_B2b (by omega) (by omega)).mp hxB)).2⟩
            · rintro ⟨⟨h1, h2⟩, hpx⟩
              exact ⟨⟨h1, h2⟩, (mem_Bset_iff_B2b (by omega) (by omega)).mpr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hpx⟩)⟩
          have haP : p2b a := (Finset.mem_filter.mp ((mem_Bset_iff_B2b (by omega) hc6).mp haB)).2
          rw [hSeq] at hcard hs_hi ⊢
          exact single_piece_B2b hM (by omega) hb6' haP hcard hs_hi
        · right
          exact crossing_mem_BoundaryBad (c := 12960 * M) hM haB hbB hcard hcard_le5
            (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]) hc6 (by omega)
      · by_cases hc7 : a ≤ 13824 * M
        · by_cases hb7 : b ≤ 13824 * M
          · left
            have hSeq : S = (Finset.Icc a b).filter p2c := by
              ext x; simp only [hSdef, Finset.mem_inter, Finset.mem_filter, Finset.mem_Icc]
              constructor
              · rintro ⟨⟨h1, h2⟩, hxB⟩
                exact ⟨⟨h1, h2⟩, (Finset.mem_filter.mp ((mem_Bset_iff_B2c (by omega) (by omega)).mp hxB)).2⟩
              · rintro ⟨⟨h1, h2⟩, hpx⟩
                exact ⟨⟨h1, h2⟩, (mem_Bset_iff_B2c (by omega) (by omega)).mpr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hpx⟩)⟩
            have haP : p2c a := (Finset.mem_filter.mp ((mem_Bset_iff_B2c (by omega) hc7).mp haB)).2
            rw [hSeq] at hcard hs_hi ⊢
            exact single_piece_B2c hM (by omega) hb7 haP hcard hs_hi
          · right
            exact crossing_mem_BoundaryBad (c := 13824 * M) hM haB hbB hcard hcard_le5
              (by simp only [Finset.mem_insert, Finset.mem_singleton, or_true]) hc7 (by omega)
        · left
          have hSeq : S = (Finset.Icc a b).filter p3 := by
            ext x; simp only [hSdef, Finset.mem_inter, Finset.mem_filter, Finset.mem_Icc]
            constructor
            · rintro ⟨⟨h1, h2⟩, hxB⟩
              exact ⟨⟨h1, h2⟩, (Finset.mem_filter.mp ((mem_Bset_iff_B3 (by omega)).mp hxB)).2⟩
            · rintro ⟨⟨h1, h2⟩, hpx⟩
              exact ⟨⟨h1, h2⟩, (mem_Bset_iff_B3 (by omega)).mpr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hpx⟩)⟩
          have haP : p3 a := (Finset.mem_filter.mp ((mem_Bset_iff_B3 (by omega)).mp haB)).2
          rw [hSeq] at hcard hs_hi ⊢
          exact single_piece_B3 hM (by omega) hb_bounds.2 haP hcard hs_hi

private lemma consecSums_subset_Forb_union_BoundaryBad_mid {M a b : ℕ} (hM : 1 ≤ M)
    (haB : a ∈ Bset M) (hbB : b ∈ Bset M) (hab : a ≤ b)
    (ha_gt : 6912 * M < a)
    (hcard : 2 ≤ (Finset.Icc a b ∩ Bset M).card)
    (hcard_le5 : (Finset.Icc a b ∩ Bset M).card ≤ 5)
    (hs_lo : 17280 * M < ∑ x ∈ Finset.Icc a b ∩ Bset M, x)
    (hs_hi : ∑ x ∈ Finset.Icc a b ∩ Bset M, x ≤ 34560 * M) :
    (∑ x ∈ Finset.Icc a b ∩ Bset M, x) ∈ Forb M ∪ BoundaryBad M := by
  set S := Finset.Icc a b ∩ Bset M with hSdef
  by_cases hc2 : a ≤ 8640 * M
  · rw [Finset.mem_union]
    by_cases hb2 : b ≤ 8640 * M
    · left
      have hSeq : S = Finset.Icc a b := by
        ext x; simp only [hSdef, Finset.mem_inter, Finset.mem_Icc]
        constructor
        · rintro ⟨h, _⟩; exact h
        · rintro ⟨h1, h2⟩
          exact ⟨⟨h1, h2⟩, (mem_Bset_iff_B1 (by omega) (by omega)).mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩
      rw [hSeq] at hcard hs_lo hs_hi ⊢
      exact single_piece_B1 ha_gt hb2 hab hcard hs_lo hs_hi
    · right
      exact crossing_mem_BoundaryBad (c := 8640 * M) hM haB hbB hcard hcard_le5
        (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]) hc2 (by omega)
  · by_cases hc3 : a ≤ 9720 * M
    · rw [Finset.mem_union]
      by_cases hb3 : b ≤ 9720 * M
      · left
        have hSeq : S = (Finset.Icc a b).filter p20a := by
          ext x; simp only [hSdef, Finset.mem_inter, Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨h1, h2⟩, hxB⟩
            exact ⟨⟨h1, h2⟩, (Finset.mem_filter.mp ((mem_Bset_iff_B20a (by omega) (by omega)).mp hxB)).2⟩
          · rintro ⟨⟨h1, h2⟩, hpx⟩
            exact ⟨⟨h1, h2⟩, (mem_Bset_iff_B20a (by omega) (by omega)).mpr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hpx⟩)⟩
        have haP : p20a a := (Finset.mem_filter.mp ((mem_Bset_iff_B20a (by omega) hc3).mp haB)).2
        rw [hSeq] at hcard hs_hi ⊢
        exact single_piece_B20a (by omega) hb3 haP hcard hs_hi
      · right
        exact crossing_mem_BoundaryBad (c := 9720 * M) hM haB hbB hcard hcard_le5
          (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]) hc3 (by omega)
    · exact consecSums_subset_Forb_union_BoundaryBad_hi hM haB hbB hab (by omega) hcard hcard_le5 hs_hi

private lemma consecSums_subset_Forb_union_BoundaryBad {M : ℕ} (hM : 1 ≤ M) :
    consecSums (Bset M) ∩ Finset.Icc (17280 * M + 1) (34560 * M) ⊆ Forb M ∪ BoundaryBad M := by
  intro s hs
  obtain ⟨hsC, hsI⟩ := Finset.mem_inter.mp hs
  have hsI' := Finset.mem_Icc.mp hsI
  rw [consecSums, Finset.mem_image] at hsC
  obtain ⟨⟨a, b⟩, hab_mem, rfl⟩ := hsC
  simp only [Finset.mem_filter, Finset.mem_product] at hab_mem
  obtain ⟨⟨haB, hbB⟩, hcard⟩ := hab_mem
  set S := Finset.Icc a b ∩ Bset M with hSdef
  have hcard_le5 : S.card ≤ 5 := by
    by_contra hgt
    have hge6 : 6 ≤ S.card := by omega
    have hlb : ∑ _x ∈ S, (5760 * M + 1) ≤ ∑ x ∈ S, x :=
      Finset.sum_le_sum (fun x hx => (mem_Bset_bounds (Finset.mem_inter.mp hx).2).1)
    simp only [Finset.sum_const, smul_eq_mul] at hlb
    nlinarith
  have hab : a ≤ b := by
    by_contra hlt
    have hempty : S = ∅ := by
      ext x; simp only [hSdef, Finset.mem_inter, Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hempty, Finset.card_empty] at hcard; omega
  have ha_bounds := mem_Bset_bounds haB
  by_cases hc0 : a ≤ 6480 * M
  · rw [Finset.mem_union]
    by_cases hb0 : b ≤ 6480 * M
    · left
      have hSeq : S = (Finset.Icc a b).filter p0a := by
        ext x; simp only [hSdef, Finset.mem_inter, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨h1, h2⟩, hxB⟩
          exact ⟨⟨h1, h2⟩, (Finset.mem_filter.mp ((mem_Bset_iff_B0a (by omega)).mp hxB)).2⟩
        · rintro ⟨⟨h1, h2⟩, hpx⟩
          exact ⟨⟨h1, h2⟩, (mem_Bset_iff_B0a (by omega)).mpr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hpx⟩)⟩
      have haP : p0a a := (Finset.mem_filter.mp ((mem_Bset_iff_B0a hc0).mp haB)).2
      rw [hSeq] at hcard hsI' ⊢
      exact single_piece_B0a hM (by omega) hb0 haP hcard (by omega) hsI'.2
    · right
      exact crossing_mem_BoundaryBad (c := 6480 * M) hM haB hbB hcard hcard_le5
        (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or]) hc0 (by omega)
  · by_cases hc1 : a ≤ 6912 * M
    · rw [Finset.mem_union]
      by_cases hb1 : b ≤ 6912 * M
      · left
        have hSeq : S = (Finset.Icc a b).filter p0b := by
          ext x; simp only [hSdef, Finset.mem_inter, Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨h1, h2⟩, hxB⟩
            exact ⟨⟨h1, h2⟩, (Finset.mem_filter.mp ((mem_Bset_iff_B0b (by omega) (by omega)).mp hxB)).2⟩
          · rintro ⟨⟨h1, h2⟩, hpx⟩
            exact ⟨⟨h1, h2⟩, (mem_Bset_iff_B0b (by omega) (by omega)).mpr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hpx⟩)⟩
        have haP : p0b a := (Finset.mem_filter.mp ((mem_Bset_iff_B0b (by omega) hc1).mp haB)).2
        rw [hSeq] at hcard hsI' ⊢
        exact single_piece_B0b hM (by omega) hb1 haP hcard (by omega) hsI'.2
      · right
        exact crossing_mem_BoundaryBad (c := 6912 * M) hM haB hbB hcard hcard_le5
          (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]) hc1 (by omega)
    · exact consecSums_subset_Forb_union_BoundaryBad_mid hM haB hbB hab (by omega) hcard hcard_le5
        (by rw [← hSdef]; omega) hsI'.2

end Helpers

theorem erdos_867.variants.coppersmith_phillips_lower_bound :
    ∃ C : ℝ, ∀ N : ℕ, ∃ A ⊆ Finset.Icc 1 N, ConsecutiveSumFree A ∧
      ((13 / 24 : ℝ) * (N : ℝ) - C ≤ (A.card : ℝ)) := by
  refine ⟨70000, fun N => ?_⟩
  set M := N / 34560 with hMdef
  by_cases hM0 : M = 0
  · refine ⟨∅, Finset.empty_subset _, ?_, ?_⟩
    · intro m n hcard; simp at hcard
    · have hNlt : N < 34560 := by omega
      have hNle : (N : ℝ) ≤ 34560 := by exact_mod_cast hNlt.le
      simp only [Finset.card_empty, Nat.cast_zero]
      linarith
  · have hM : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr hM0
    have hleN : 34560 * M ≤ N := by omega
    have hNlt : N < 34560 * (M + 1) := by omega
    have hmain := consecutiveSumFree_union_top (17280 * M) (Bset M)
      (Bset_subset_Icc M) (top_mem_Bset hM) (Bset_consecutiveSumFree hM)
    set T := Finset.Icc (17280 * M + 1) (2 * (17280 * M)) \ consecSums (Bset M)
    refine ⟨Bset M ∪ T, ?_, hmain.2.1, ?_⟩
    · intro x hx
      have h1 := Finset.mem_Icc.mp (hmain.1 hx)
      exact Finset.mem_Icc.mpr ⟨h1.1, by omega⟩
    · have h2H : 2 * (17280 * M) = 34560 * M := by omega
      have hconsec_le : (consecSums (Bset M) ∩ Finset.Icc (17280 * M + 1) (2 * (17280 * M))).card ≤
          4047 * M + 48032 := by
        rw [h2H]
        calc (consecSums (Bset M) ∩ Finset.Icc (17280 * M + 1) (34560 * M)).card
            ≤ (Forb M ∪ BoundaryBad M).card :=
              Finset.card_le_card (consecSums_subset_Forb_union_BoundaryBad hM)
          _ ≤ (Forb M).card + (BoundaryBad M).card := Finset.card_union_le _ _
          _ ≤ 4047 * M + 48032 := Nat.add_le_add (card_Forb_le M) (card_BoundaryBad_le M)
      have hcardB : (Bset M).card = 5490 * M - 8 := card_Bset hM
      have hcardA : (Bset M ∪ T).card = (Bset M).card + 17280 * M -
          (consecSums (Bset M) ∩ Finset.Icc (17280 * M + 1) (2 * (17280 * M))).card := hmain.2.2
      have hA_nat : 18723 * M ≤ (Bset M ∪ T).card + 48040 := by omega
      have hA_real : (18723 : ℝ) * (M : ℝ) ≤ ((Bset M ∪ T).card : ℝ) + 48040 := by
        exact_mod_cast hA_nat
      have hN_real : (N : ℝ) ≤ 34560 * ((M : ℝ) + 1) := by
        exact_mod_cast hNlt.le
      have hM_nonneg : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      linarith

theorem erdos_867.variants.freud :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∃ A ⊆ Finset.Icc 1 N, ConsecutiveSumFree A ∧
      (((19 / 36 : ℝ) - ε) * (N : ℝ) ≤ (A.card : ℝ)) := by
  intro ε hε
  obtain ⟨C, hC⟩ := erdos_867.variants.coppersmith_phillips_lower_bound
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (72 * C)
  rw [eventually_atTop]
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨A, hAsub, hAcsf, hAcard⟩ := hC N
  refine ⟨A, hAsub, hAcsf, ?_⟩
  have hN_real : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  nlinarith

end Erdos867
