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

namespace Erdos806

/-! ### Part 1: Alon–Bukh–Sudakov upper bound (`erdos_806.variants.alon_bukh_sudakov`) -/

private lemma partition_into_chunks (S : Finset ℕ) {k : ℕ} (hk : 0 < k) :
    ∃ chunks : List (Finset ℕ),
      (∀ F ∈ chunks, F.Nonempty ∧ F.card ≤ k ∧ F ⊆ S) ∧
      (∀ x ∈ S, ∃ F ∈ chunks, x ∈ F) ∧
      chunks.length ≤ S.card / k + 1 := by
  classical
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | _ m ih =>
    by_cases hE : S = ∅
    · subst hE
      exact ⟨[], by simp, by simp, by simp⟩
    · have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hE
      by_cases hle : S.card ≤ k
      · refine ⟨[S], ?_, ?_, ?_⟩
        · intro F hF
          simp only [List.mem_singleton] at hF
          subst hF
          exact ⟨hne, hle, Finset.Subset.refl _⟩
        · intro x hx
          exact ⟨S, List.mem_singleton_self S, hx⟩
        · simp
      · have hklt : k < S.card := Nat.lt_of_not_ge hle
        obtain ⟨F, hFS, hFcard⟩ := Finset.exists_subset_card_eq (le_of_lt hklt)
        have hFne : F.Nonempty := Finset.card_pos.mp (hFcard ▸ hk)
        have hsubcard : (S \ F).card = S.card - k := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hFS, hFcard]
        have hltm : (S \ F).card < m := by omega
        obtain ⟨rest, hrest_ok, hrest_cov, hrest_len⟩ := ih (S \ F).card hltm (S \ F) rfl
        refine ⟨F :: rest, ?_, ?_, ?_⟩
        · intro G hG
          simp only [List.mem_cons] at hG
          rcases hG with rfl | hG
          · exact ⟨hFne, le_of_eq hFcard, hFS⟩
          · obtain ⟨h1, h2, h3⟩ := hrest_ok G hG
            exact ⟨h1, h2, h3.trans Finset.sdiff_subset⟩
        · intro x hx
          by_cases hxF : x ∈ F
          · exact ⟨F, List.mem_cons_self, hxF⟩
          · obtain ⟨G, hG, hxG⟩ := hrest_cov x (Finset.mem_sdiff.mpr ⟨hx, hxF⟩)
            exact ⟨G, List.mem_cons_of_mem F hG, hxG⟩
        · simp only [List.length_cons]
          have hdiv : S.card / k = (S.card - k) / k + 1 := Nat.div_eq_sub_div hk (le_of_lt hklt)
          rw [hsubcard, hcard] at hrest_len
          rw [hcard] at hdiv
          omega

private lemma partition_A_into_shifted_chunks {n L D k : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 n) (hD : 0 < D) (hLD : n < L * D) (hk : 0 < k) :
    ∃ pieces : List (Finset ℕ × ℕ),
      (∀ p ∈ pieces, p.1.Nonempty ∧ p.1.card ≤ k ∧ p.1 ⊆ Finset.range D) ∧
      (∀ a ∈ A, ∃ p ∈ pieces, ∃ f ∈ p.1, a = f + p.2) ∧
      pieces.length ≤ A.card / k + L := by
  classical
  let slice : ℕ → Finset ℕ := fun j => (A.filter (fun a => a / D = j)).image (fun a => a % D)
  have hslice_sub : ∀ j, slice j ⊆ Finset.range D := by
    intro j x hx
    simp only [slice, Finset.mem_image, Finset.mem_filter] at hx
    rcases hx with ⟨a, _, rfl⟩
    exact Finset.mem_range.mpr (Nat.mod_lt a hD)
  have hslice_card : ∀ j, (slice j).card = (A.filter (fun a => a / D = j)).card := by
    intro j
    apply Finset.card_image_of_injOn
    intro a ha b hb hab
    have ha' := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
    have hb' := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
    dsimp only at hab
    have h1 := Nat.div_add_mod a D
    have h2 := Nat.div_add_mod b D
    rw [ha'] at h1
    rw [hb'] at h2
    linarith
  have hchunks : ∀ j : ℕ, ∃ chunks : List (Finset ℕ),
      (∀ F ∈ chunks, F.Nonempty ∧ F.card ≤ k ∧ F ⊆ slice j) ∧
      (∀ x ∈ slice j, ∃ F ∈ chunks, x ∈ F) ∧
      chunks.length ≤ (slice j).card / k + 1 :=
    fun j => partition_into_chunks (slice j) hk
  choose fchunks hfok hfcov hflen using hchunks
  let pieces : List (Finset ℕ × ℕ) :=
    (List.range L).flatMap (fun j => (fchunks j).map (fun F => (F, j * D)))
  refine ⟨pieces, ?_, ?_, ?_⟩
  · intro p hp
    simp only [pieces, List.mem_flatMap, List.mem_range, List.mem_map] at hp
    rcases hp with ⟨j, _, F, hF, rfl⟩
    obtain ⟨hne, hcard, hsub⟩ := hfok j F hF
    exact ⟨hne, hcard, hsub.trans (hslice_sub j)⟩
  · intro a ha
    have han : a ≤ n := (Finset.mem_Icc.mp (hA ha)).2
    have haLD : a < L * D := lt_of_le_of_lt han hLD
    have hjL : a / D < L := (Nat.div_lt_iff_lt_mul hD).mpr haLD
    have hmem_slice : a % D ∈ slice (a / D) := by
      simp only [slice, Finset.mem_image, Finset.mem_filter]
      exact ⟨a, ⟨ha, rfl⟩, rfl⟩
    obtain ⟨F, hF, hmemF⟩ := hfcov (a / D) (a % D) hmem_slice
    refine ⟨(F, (a / D) * D), ?_, a % D, hmemF, ?_⟩
    · simp only [pieces, List.mem_flatMap, List.mem_range, List.mem_map]
      exact ⟨a / D, hjL, F, hF, rfl⟩
    · have hdm := Nat.div_add_mod a D
      have hcomm : D * (a / D) = (a / D) * D := Nat.mul_comm D (a / D)
      omega
  · have hlen_eq : pieces.length = ∑ j ∈ Finset.range L, (fchunks j).length := by
      simp only [pieces, List.length_flatMap, List.length_map, Finset.sum_range]
      rw [← List.sum_ofFn]
      congr 1
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp
    rw [hlen_eq]
    have hsum_le : ∑ j ∈ Finset.range L, (fchunks j).length ≤
        ∑ j ∈ Finset.range L, ((slice j).card / k + 1) :=
      Finset.sum_le_sum (fun j _ => hflen j)
    have hsum_cards : ∑ j ∈ Finset.range L, (slice j).card = A.card := by
      calc ∑ j ∈ Finset.range L, (slice j).card
          = ∑ j ∈ Finset.range L, (A.filter (fun a => a / D = j)).card := by
              congr 1; ext j; exact hslice_card j
        _ = ((Finset.range L).biUnion (fun j => A.filter (fun a => a / D = j))).card := by
              symm
              apply Finset.card_biUnion
              intro i _ j _ hij
              dsimp only [Function.onFun]
              rw [Finset.disjoint_left]
              intro a hai haj
              simp only [Finset.mem_filter] at hai haj
              exact hij (hai.2.symm.trans haj.2)
        _ = A.card := by
              congr 1
              ext a
              simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
              constructor
              · rintro ⟨_, _, ha, _⟩; exact ha
              · intro ha
                have han : a ≤ n := (Finset.mem_Icc.mp (hA ha)).2
                exact ⟨a / D, (Nat.div_lt_iff_lt_mul hD).mpr (lt_of_le_of_lt han hLD), ha, rfl⟩
    have hdiv_sum : ∑ j ∈ Finset.range L, (slice j).card / k ≤ A.card / k := by
      rw [Nat.le_div_iff_mul_le hk]
      calc (∑ j ∈ Finset.range L, (slice j).card / k) * k
          = ∑ j ∈ Finset.range L, ((slice j).card / k) * k := Finset.sum_mul _ _ _
        _ ≤ ∑ j ∈ Finset.range L, (slice j).card :=
            Finset.sum_le_sum (fun j _ => Nat.div_mul_le_self _ _)
        _ = A.card := hsum_cards
    calc ∑ j ∈ Finset.range L, (fchunks j).length
        ≤ ∑ j ∈ Finset.range L, ((slice j).card / k + 1) := hsum_le
      _ = (∑ j ∈ Finset.range L, (slice j).card / k) + ∑ _j ∈ Finset.range L, 1 :=
          Finset.sum_add_distrib
      _ = (∑ j ∈ Finset.range L, (slice j).card / k) + L := by simp
      _ ≤ A.card / k + L := Nat.add_le_add_right hdiv_sum L

private lemma exists_disjoint_translates {D k : ℕ} {F : Finset ℕ}
    (hFne : F.Nonempty) (hFcard : F.card ≤ k) :
    ∃ X : Finset ℕ, X ⊆ Finset.range D ∧
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y → Disjoint (F.image (· + x)) (F.image (· + y))) ∧
      D ≤ X.card * (k * k) := by
  classical
  let Good : Finset (Finset ℕ) :=
    (Finset.range D).powerset.filter (fun X =>
      ∀ x ∈ X, ∀ y ∈ X, x ≠ y → Disjoint (F.image (· + x)) (F.image (· + y)))
  have hGood_ne : Good.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, ?_⟩⟩
    intro x hx; simp at hx
  obtain ⟨X, hXmem, hXmax⟩ := Finset.exists_max_image Good Finset.card hGood_ne
  obtain ⟨hXsub_pow, hXdisj⟩ := Finset.mem_filter.mp hXmem
  have hXsub : X ⊆ Finset.range D := Finset.mem_powerset.mp hXsub_pow
  refine ⟨X, hXsub, hXdisj, ?_⟩
  let cover : Finset ℕ := X.biUnion (fun x => (F ×ˢ F).image (fun p => x + p.2 - p.1))
  have hrange_sub : Finset.range D ⊆ cover := by
    intro y hy
    by_cases hyX : y ∈ X
    · obtain ⟨f, hf⟩ := hFne
      simp only [cover, Finset.mem_biUnion, Finset.mem_image, Finset.mem_product]
      exact ⟨y, hyX, (f, f), ⟨hf, hf⟩, by omega⟩
    · have hnot : insert y X ∉ Good := by
        intro hmem
        have hle := hXmax (insert y X) hmem
        rw [Finset.card_insert_of_notMem hyX] at hle
        omega
      have hins_pow : insert y X ∈ (Finset.range D).powerset :=
        Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hy, hXsub⟩)
      have hnotdisj : ¬ ∀ a ∈ insert y X, ∀ b ∈ insert y X, a ≠ b →
          Disjoint (F.image (· + a)) (F.image (· + b)) := fun h =>
        hnot (Finset.mem_filter.mpr ⟨hins_pow, h⟩)
      push Not at hnotdisj
      obtain ⟨a, ha, b, hb, hab, hnd⟩ := hnotdisj
      rw [Finset.not_disjoint_iff] at hnd
      obtain ⟨z, hza, hzb⟩ := hnd
      simp only [Finset.mem_image] at hza hzb
      rcases hza with ⟨f₁, hf₁, rfl⟩
      rcases hzb with ⟨f₂, hf₂, heq⟩
      simp only [Finset.mem_insert] at ha hb
      rcases ha with rfl | haX <;> rcases hb with rfl | hbX
      · exact absurd rfl hab
      · simp only [cover, Finset.mem_biUnion, Finset.mem_image, Finset.mem_product]
        exact ⟨b, hbX, (f₁, f₂), ⟨hf₁, hf₂⟩, by omega⟩
      · simp only [cover, Finset.mem_biUnion, Finset.mem_image, Finset.mem_product]
        exact ⟨a, haX, (f₂, f₁), ⟨hf₂, hf₁⟩, by omega⟩
      · exact absurd (hXdisj a haX b hbX hab) (by
          rw [Finset.not_disjoint_iff]
          exact ⟨f₁ + a, Finset.mem_image.mpr ⟨f₁, hf₁, rfl⟩,
            Finset.mem_image.mpr ⟨f₂, hf₂, heq⟩⟩)
  calc D = (Finset.range D).card := (Finset.card_range D).symm
    _ ≤ cover.card := Finset.card_le_card hrange_sub
    _ ≤ ∑ x ∈ X, ((F ×ˢ F).image (fun p => x + p.2 - p.1)).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ X, (k * k) := by
        apply Finset.sum_le_sum
        intro x _
        calc ((F ×ˢ F).image (fun p => x + p.2 - p.1)).card
            ≤ (F ×ˢ F).card := Finset.card_image_le
          _ = F.card * F.card := Finset.card_product F F
          _ ≤ k * k := Nat.mul_le_mul hFcard hFcard
    _ = X.card * (k * k) := by simp

private def binomWeight (S : Finset ℕ) (p : ℝ) (U : Finset ℕ) : ℝ :=
  p ^ U.card * (1 - p) ^ (S.card - U.card)

private lemma binomWeight_nonneg {S U : Finset ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ binomWeight S p U := by
  unfold binomWeight
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  positivity

private lemma sum_binomWeight_eq_one (S : Finset ℕ) (p : ℝ) :
    ∑ U ∈ S.powerset, binomWeight S p U = 1 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp [binomWeight]
  | insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have h1 : ∑ U ∈ s.powerset, binomWeight (insert a s) p U =
          (1 - p) * ∑ U ∈ s.powerset, binomWeight s p U := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro U hU
        have hle : U.card ≤ s.card := Finset.card_le_card (Finset.mem_powerset.mp hU)
        have hsub : (insert a s).card - U.card = (s.card - U.card) + 1 := by
          rw [Finset.card_insert_of_notMem ha]; omega
        unfold binomWeight
        rw [hsub, pow_succ]
        ring
      have h2 : ∑ U ∈ s.powerset.image (insert a), binomWeight (insert a s) p U =
          p * ∑ U ∈ s.powerset, binomWeight s p U := by
        rw [Finset.sum_image]
        · rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro U hU
          have haU : a ∉ U := fun h => ha (Finset.mem_powerset.mp hU h)
          unfold binomWeight
          rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem haU,
            Nat.add_sub_add_right, pow_succ]
          ring
        · intro U₁ hU₁ U₂ hU₂ heq
          have ha1 : a ∉ U₁ := fun h => ha (Finset.mem_powerset.mp hU₁ h)
          have ha2 : a ∉ U₂ := fun h => ha (Finset.mem_powerset.mp hU₂ h)
          have := congrArg (fun t => t.erase a) heq
          simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
      rw [h1, h2, ih]
      ring
    · rw [Finset.disjoint_left]
      intro U hU1 hU2
      simp only [Finset.mem_image] at hU2
      rcases hU2 with ⟨V, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hU1 (Finset.mem_insert_self a V))

private lemma sum_binomWeight_mul_card (S : Finset ℕ) (p : ℝ) :
    ∑ U ∈ S.powerset, binomWeight S p U * (U.card : ℝ) = p * (S.card : ℝ) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp [binomWeight]
  | insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have h1 : ∑ U ∈ s.powerset, binomWeight (insert a s) p U * (U.card : ℝ) =
          (1 - p) * ∑ U ∈ s.powerset, binomWeight s p U * (U.card : ℝ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro U hU
        have hle : U.card ≤ s.card := Finset.card_le_card (Finset.mem_powerset.mp hU)
        have hsub : (insert a s).card - U.card = (s.card - U.card) + 1 := by
          rw [Finset.card_insert_of_notMem ha]; omega
        unfold binomWeight
        rw [hsub, pow_succ]
        ring
      have h2 : ∑ U ∈ s.powerset.image (insert a), binomWeight (insert a s) p U * (U.card : ℝ) =
          p * ((∑ U ∈ s.powerset, binomWeight s p U * (U.card : ℝ)) +
            ∑ U ∈ s.powerset, binomWeight s p U) := by
        rw [Finset.sum_image]
        · rw [← Finset.sum_add_distrib, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro U hU
          have haU : a ∉ U := fun h => ha (Finset.mem_powerset.mp hU h)
          unfold binomWeight
          rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem haU,
            Nat.add_sub_add_right, pow_succ]
          push_cast
          ring
        · intro U₁ hU₁ U₂ hU₂ heq
          have ha1 : a ∉ U₁ := fun h => ha (Finset.mem_powerset.mp hU₁ h)
          have ha2 : a ∉ U₂ := fun h => ha (Finset.mem_powerset.mp hU₂ h)
          have := congrArg (fun t => t.erase a) heq
          simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
      rw [h1, h2, ih, sum_binomWeight_eq_one, Finset.card_insert_of_notMem ha]
      push_cast
      ring
    · rw [Finset.disjoint_left]
      intro U hU1 hU2
      simp only [Finset.mem_image] at hU2
      rcases hU2 with ⟨V, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hU1 (Finset.mem_insert_self a V))

private lemma sum_binomWeight_union_factor {S₁ S₂ : Finset ℕ} (hdisj : Disjoint S₁ S₂)
    (p : ℝ) (P₁ P₂ : Finset ℕ → Prop) [DecidablePred P₁] [DecidablePred P₂] :
    ∑ U ∈ (S₁ ∪ S₂).powerset.filter (fun U => P₁ (U ∩ S₁) ∧ P₂ (U ∩ S₂)),
        binomWeight (S₁ ∪ S₂) p U =
      (∑ U₁ ∈ S₁.powerset.filter P₁, binomWeight S₁ p U₁) *
      (∑ U₂ ∈ S₂.powerset.filter P₂, binomWeight S₂ p U₂) := by
  classical
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun q _ => q.1 ∪ q.2) ?_ ?_ ?_ ?_
  · rintro ⟨U₁, U₂⟩ hq
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset] at hq
    rcases hq with ⟨⟨hU₁, hP₁⟩, ⟨hU₂, hP₂⟩⟩
    have hint1 : (U₁ ∪ U₂) ∩ S₁ = U₁ := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hU₁,
        Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hU₂ hdisj.symm), Finset.union_empty]
    have hint2 : (U₁ ∪ U₂) ∩ S₂ = U₂ := by
      rw [Finset.union_inter_distrib_right,
        Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hU₁ hdisj),
        Finset.inter_eq_left.mpr hU₂, Finset.empty_union]
    simp only [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.union_subset_union hU₁ hU₂, ?_, ?_⟩
    · rw [hint1]; exact hP₁
    · rw [hint2]; exact hP₂
  · rintro ⟨U₁, U₂⟩ hq ⟨V₁, V₂⟩ hr heq
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset] at hq hr
    have h1 : U₁ = V₁ := by
      have := congrArg (fun t => t ∩ S₁) heq
      simp only [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hq.1.1,
        Finset.inter_eq_left.mpr hr.1.1,
        Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hq.2.1 hdisj.symm),
        Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hr.2.1 hdisj.symm),
        Finset.union_empty] at this
      exact this
    have h2 : U₂ = V₂ := by
      have := congrArg (fun t => t ∩ S₂) heq
      simp only [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hq.2.1,
        Finset.inter_eq_left.mpr hr.2.1,
        Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hq.1.1 hdisj),
        Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hr.1.1 hdisj),
        Finset.empty_union] at this
      exact this
    exact Prod.ext h1 h2
  · intro U hU
    simp only [Finset.mem_filter, Finset.mem_powerset] at hU
    refine ⟨(U ∩ S₁, U ∩ S₂), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨⟨Finset.inter_subset_right, hU.2.1⟩, ⟨Finset.inter_subset_right, hU.2.2⟩⟩
    · rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hU.1]
  · rintro ⟨U₁, U₂⟩ hq
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset] at hq
    have hdu : Disjoint U₁ U₂ := Disjoint.mono hq.1.1 hq.2.1 hdisj
    have hc1 : U₁.card ≤ S₁.card := Finset.card_le_card hq.1.1
    have hc2 : U₂.card ≤ S₂.card := Finset.card_le_card hq.2.1
    have hsub : (S₁ ∪ S₂).card - (U₁ ∪ U₂).card =
        (S₁.card - U₁.card) + (S₂.card - U₂.card) := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_union_of_disjoint hdu]
      omega
    dsimp only
    unfold binomWeight
    rw [hsub, Finset.card_union_of_disjoint hdu, pow_add, pow_add]
    ring

private lemma sum_binomWeight_avoid_single (T : Finset ℕ) (p : ℝ) :
    ∑ U ∈ T.powerset.filter (fun U => ¬ T ⊆ U), binomWeight T p U = 1 - p ^ T.card := by
  classical
  have hsplit : T.powerset = insert T (T.powerset.filter (fun U => ¬ T ⊆ U)) := by
    ext U
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · intro hUT
      by_cases hTU : T ⊆ U
      · left; exact Finset.Subset.antisymm hUT hTU
      · right; exact ⟨hUT, hTU⟩
    · rintro (rfl | ⟨hUT, _⟩)
      · exact Finset.Subset.refl _
      · exact hUT
  have hnotmem : T ∉ T.powerset.filter (fun U => ¬ T ⊆ U) := by
    simp
  have h1 := sum_binomWeight_eq_one T p
  rw [hsplit, Finset.sum_insert hnotmem] at h1
  have hT : binomWeight T p T = p ^ T.card := by
    simp [binomWeight]
  linarith

private lemma sum_binomWeight_avoid_disjoint_family (X : Finset ℕ) (T : ℕ → Finset ℕ) (p : ℝ) :
    ∀ S : Finset ℕ,
      (∀ x ∈ X, T x ⊆ S) →
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y → Disjoint (T x) (T y)) →
      ∑ U ∈ S.powerset.filter (fun U => ∀ x ∈ X, ¬ T x ⊆ U), binomWeight S p U =
        ∏ x ∈ X, (1 - p ^ (T x).card) := by
  classical
  induction X using Finset.induction_on with
  | empty =>
    intro S _ _
    simp [sum_binomWeight_eq_one]
  | insert x₀ X hx₀ ih =>
    intro S hsub hdisj
    have hx₀S : T x₀ ⊆ S := hsub x₀ (Finset.mem_insert_self x₀ X)
    let S₁ : Finset ℕ := T x₀
    let S₂ : Finset ℕ := S \ T x₀
    have hS : S₁ ∪ S₂ = S := Finset.union_sdiff_of_subset hx₀S
    have hSdisj : Disjoint S₁ S₂ := Finset.disjoint_sdiff
    have hXsub : ∀ x ∈ X, T x ⊆ S₂ := by
      intro x hx
      rw [Finset.subset_sdiff]
      refine ⟨hsub x (Finset.mem_insert_of_mem hx), ?_⟩
      exact hdisj x (Finset.mem_insert_of_mem hx) x₀ (Finset.mem_insert_self x₀ X)
        (fun h => hx₀ (h ▸ hx))
    have hXdisj : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → Disjoint (T x) (T y) := fun x hx y hy hxy =>
      hdisj x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy
    have hfilt : S.powerset.filter (fun U => ∀ x ∈ insert x₀ X, ¬ T x ⊆ U) =
        (S₁ ∪ S₂).powerset.filter (fun U => (¬ T x₀ ⊆ U ∩ S₁) ∧ (∀ x ∈ X, ¬ T x ⊆ U ∩ S₂)) := by
      rw [hS]
      apply Finset.filter_congr
      intro U _
      simp only [Finset.mem_insert, forall_eq_or_imp]
      constructor
      · rintro ⟨h0, hX⟩
        refine ⟨fun h => h0 (h.trans Finset.inter_subset_left), fun x hx h =>
          hX x hx (h.trans Finset.inter_subset_left)⟩
      · rintro ⟨h0, hX⟩
        refine ⟨fun h => h0 (Finset.subset_inter h (Finset.Subset.refl _)), fun x hx h =>
          hX x hx (Finset.subset_inter h (hXsub x hx))⟩
    rw [hfilt, ← hS, sum_binomWeight_union_factor hSdisj p
      (fun U₁ => ¬ T x₀ ⊆ U₁) (fun U₂ => ∀ x ∈ X, ¬ T x ⊆ U₂)]
    rw [sum_binomWeight_avoid_single (T x₀) p, ih S₂ hXsub hXdisj,
      Finset.prod_insert hx₀]

private lemma prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfgs : ∀ i ∈ s, f i ≤ g i := fun i hi => hfg i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hfga (ih hfs hfgs) (Finset.prod_nonneg hfs) (le_trans hfa hfga)

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ℝ)
    (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  have h1 := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have h2 : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg (fun x _ => hf x)
  linarith

private lemma sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (t : ι → Finset α) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact le_trans (sum_union_le_of_nonneg (t a) (s.biUnion t) f hf) (add_le_add le_rfl ih)

private lemma sum_binomWeight_avoid_le_exp {S X : Finset ℕ} {T : ℕ → Finset ℕ} {k : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hsub : ∀ x ∈ X, T x ⊆ S)
    (hdisj : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → Disjoint (T x) (T y))
    (hcard : ∀ x ∈ X, (T x).card ≤ k) :
    ∑ U ∈ S.powerset.filter (fun U => ∀ x ∈ X, ¬ T x ⊆ U), binomWeight S p U ≤
      Real.exp (- (X.card : ℝ) * p ^ k) := by
  classical
  rw [sum_binomWeight_avoid_disjoint_family X T p S hsub hdisj]
  calc ∏ x ∈ X, (1 - p ^ (T x).card)
      ≤ ∏ _x ∈ X, Real.exp (- p ^ k) := by
        apply prod_le_prod_of_nonneg
        · intro x _
          have : p ^ (T x).card ≤ 1 := pow_le_one₀ hp0 hp1
          linarith
        · intro x hx
          have hpow : p ^ k ≤ p ^ (T x).card := pow_le_pow_of_le_one hp0 hp1 (hcard x hx)
          have hexp : - p ^ k + 1 ≤ Real.exp (- p ^ k) := Real.add_one_le_exp (- p ^ k)
          linarith
    _ = (Real.exp (- p ^ k)) ^ X.card := by simp
    _ = Real.exp ((X.card : ℝ) * (- p ^ k)) := by rw [← Real.exp_nat_mul]
    _ = Real.exp (- (X.card : ℝ) * p ^ k) := by ring_nf

private lemma exists_good_subset_binom {D k : ℕ} {p M : ℝ}
    (hD : 0 < D) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (pieces : List (Finset ℕ × ℕ))
    (hpieces : ∀ q ∈ pieces, q.1.Nonempty ∧ q.1.card ≤ k ∧ q.1 ⊆ Finset.range D)
    (hM : ∀ X : Finset ℕ, D ≤ X.card * (k * k) → M ≤ (X.card : ℝ))
    (hbound : (pieces.length : ℝ) * Real.exp (- M * p ^ k) < 3 / 5) :
    ∃ U : Finset ℕ, U ⊆ Finset.range (2 * D) ∧
      (U.card : ℝ) ≤ 5 * (D : ℝ) * p ∧
      ∀ i : Fin pieces.length, ∃ x < D, pieces[i].1.image (· + x) ⊆ U := by
  classical
  let S : Finset ℕ := Finset.range (2 * D)
  have hXexists : ∀ i : Fin pieces.length, ∃ X : Finset ℕ, X ⊆ Finset.range D ∧
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y →
        Disjoint (pieces[i].1.image (· + x)) (pieces[i].1.image (· + y))) ∧
      D ≤ X.card * (k * k) := fun i =>
    exists_disjoint_translates (hpieces _ (List.getElem_mem i.isLt)).1
      (hpieces _ (List.getElem_mem i.isLt)).2.1
  choose fX hfXsub hfXdisj hfXcard using hXexists
  let BadSize : Finset (Finset ℕ) := S.powerset.filter (fun U => 5 * (D : ℝ) * p < (U.card : ℝ))
  let BadChunk : Fin pieces.length → Finset (Finset ℕ) := fun i =>
    S.powerset.filter (fun U => ∀ x ∈ fX i, ¬ pieces[i].1.image (· + x) ⊆ U)
  have hBadSize : ∑ U ∈ BadSize, binomWeight S p U ≤ 2 / 5 := by
    have hmul : 5 * (D : ℝ) * p * (∑ U ∈ BadSize, binomWeight S p U) ≤
        2 * (D : ℝ) * p := by
      calc 5 * (D : ℝ) * p * (∑ U ∈ BadSize, binomWeight S p U)
          = ∑ U ∈ BadSize, 5 * (D : ℝ) * p * binomWeight S p U := Finset.mul_sum _ _ _
        _ ≤ ∑ U ∈ BadSize, binomWeight S p U * (U.card : ℝ) := by
            apply Finset.sum_le_sum
            intro U hU
            have hlt : 5 * (D : ℝ) * p < (U.card : ℝ) := (Finset.mem_filter.mp hU).2
            have hw : 0 ≤ binomWeight S p U := binomWeight_nonneg (le_of_lt hp0) hp1
            nlinarith
        _ ≤ ∑ U ∈ S.powerset, binomWeight S p U * (U.card : ℝ) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            intro U _ _
            exact mul_nonneg (binomWeight_nonneg (le_of_lt hp0) hp1) (Nat.cast_nonneg _)
        _ = p * (S.card : ℝ) := sum_binomWeight_mul_card S p
        _ = 2 * (D : ℝ) * p := by
            simp only [S, Finset.card_range]
            push_cast
            ring
    have hDp : 0 < (D : ℝ) * p := mul_pos (Nat.cast_pos.mpr hD) hp0
    nlinarith
  have hBadChunk : ∀ i : Fin pieces.length,
      ∑ U ∈ BadChunk i, binomWeight S p U ≤ Real.exp (- M * p ^ k) := by
    intro i
    have hsubS : ∀ x ∈ fX i, pieces[i].1.image (· + x) ⊆ S := by
      intro x hx y hy
      simp only [Finset.mem_image] at hy
      rcases hy with ⟨f, hf, rfl⟩
      have hfD : f < D := Finset.mem_range.mp ((hpieces _ (List.getElem_mem i.isLt)).2.2 hf)
      have hxD : x < D := Finset.mem_range.mp (hfXsub i hx)
      exact Finset.mem_range.mpr (by omega)
    have hcardT : ∀ x ∈ fX i, (pieces[i].1.image (· + x)).card ≤ k := by
      intro x _
      exact Finset.card_image_le.trans (hpieces _ (List.getElem_mem i.isLt)).2.1
    calc ∑ U ∈ BadChunk i, binomWeight S p U
        ≤ Real.exp (- ((fX i).card : ℝ) * p ^ k) :=
          sum_binomWeight_avoid_le_exp (le_of_lt hp0) hp1 hsubS (hfXdisj i) hcardT
      _ ≤ Real.exp (- M * p ^ k) := by
          apply Real.exp_le_exp.mpr
          have hMi : M ≤ ((fX i).card : ℝ) := hM (fX i) (hfXcard i)
          have hpk : 0 ≤ p ^ k := pow_nonneg (le_of_lt hp0) k
          nlinarith
  let AllBad : Finset (Finset ℕ) := BadSize ∪ Finset.univ.biUnion BadChunk
  have hAllBad_lt : ∑ U ∈ AllBad, binomWeight S p U < 1 := by
    have hw_nn : ∀ U, 0 ≤ binomWeight S p U := fun U => binomWeight_nonneg (le_of_lt hp0) hp1
    have h1 : ∑ U ∈ AllBad, binomWeight S p U ≤
        (∑ U ∈ BadSize, binomWeight S p U) +
        ∑ U ∈ Finset.univ.biUnion BadChunk, binomWeight S p U :=
      sum_union_le_of_nonneg _ _ _ hw_nn
    have h2 : ∑ U ∈ Finset.univ.biUnion BadChunk, binomWeight S p U ≤
        ∑ i : Fin pieces.length, ∑ U ∈ BadChunk i, binomWeight S p U :=
      sum_biUnion_le_of_nonneg _ _ _ hw_nn
    have h3 : ∑ i : Fin pieces.length, ∑ U ∈ BadChunk i, binomWeight S p U ≤
        (pieces.length : ℝ) * Real.exp (- M * p ^ k) := by
      calc ∑ i : Fin pieces.length, ∑ U ∈ BadChunk i, binomWeight S p U
          ≤ ∑ _i : Fin pieces.length, Real.exp (- M * p ^ k) :=
            Finset.sum_le_sum (fun i _ => hBadChunk i)
        _ = (pieces.length : ℝ) * Real.exp (- M * p ^ k) := by simp
    linarith
  have hex : ∃ U ∈ S.powerset, U ∉ AllBad := by
    by_contra h
    push Not at h
    have hsub : S.powerset ⊆ AllBad := h
    have h1 : (1 : ℝ) = ∑ U ∈ S.powerset, binomWeight S p U := (sum_binomWeight_eq_one S p).symm
    have h2 : ∑ U ∈ S.powerset, binomWeight S p U ≤ ∑ U ∈ AllBad, binomWeight S p U :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun U _ _ => binomWeight_nonneg (le_of_lt hp0) hp1)
    linarith
  obtain ⟨U, hUpow, hUnotbad⟩ := hex
  have hUS : U ⊆ S := Finset.mem_powerset.mp hUpow
  have hUsize : (U.card : ℝ) ≤ 5 * (D : ℝ) * p := by
    by_contra hlt
    push Not at hlt
    exact hUnotbad (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hUpow, hlt⟩))
  refine ⟨U, hUS, hUsize, ?_⟩
  intro i
  have hUnoti : U ∉ BadChunk i := fun hi =>
    hUnotbad (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hi⟩))
  have hnotall : ¬ ∀ x ∈ fX i, ¬ pieces[i].1.image (· + x) ⊆ U := fun h =>
    hUnoti (Finset.mem_filter.mpr ⟨hUpow, h⟩)
  push Not at hnotall
  obtain ⟨x, hx, hsubU⟩ := hnotall
  exact ⟨x, Finset.mem_range.mp (hfXsub i hx), hsubU⟩

private lemma tendsto_log_nat : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma tendsto_log_log_nat :
    Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ))) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_log_nat

private lemma tendsto_rpow_nat {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ r) atTop atTop :=
  (tendsto_rpow_atTop hr).comp tendsto_natCast_atTop_atTop

private lemma log_le_rpow_div {x r : ℝ} (hx : 0 < x) (hr : 0 < r) :
    Real.log x ≤ x ^ r / r := by
  have h1 : Real.log (x ^ r) ≤ x ^ r - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx r)
  rw [Real.log_rpow hx] at h1
  rw [le_div_iff₀ hr]
  linarith

/--
Alon, Bukh, and Sudakov [ABS09] proved that for any $A\subseteq \{1,\ldots,n\}$ with
$\lvert A\rvert \leq n^{1/2}$ there exists some $B$ such that $A\subseteq B+B$ and
$\lvert B\rvert \ll \frac{\log\log n}{\log n}n^{1/2}$.
-/
theorem erdos_806.variants.alon_bukh_sudakov : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 n → (A.card : ℝ) ≤ √n →
      ∃ B : Finset ℤ, A.map Nat.castEmbedding ⊆ B + B ∧
        (B.card : ℝ) ≤ C * Real.log (Real.log n) / Real.log n * √n := by
  classical
  refine ⟨40, ?_⟩
  have h1 : ∀ᶠ n : ℕ in atTop, (16 : ℝ) ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop 16)
  have h2 : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ Real.log (Real.log (n : ℝ)) :=
    tendsto_log_log_nat.eventually (eventually_ge_atTop 1)
  have h3 : ∀ᶠ n : ℕ in atTop, Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) ≤ 1 / 20 := by
    filter_upwards [tendsto_log_nat.eventually (eventually_ge_atTop (1600 : ℝ))] with n hL
    have hLpos : 0 < Real.log (n : ℝ) := by linarith
    have hlog : Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2 : ℝ) :=
      log_le_rpow_div hLpos (by norm_num)
    have hsqrt_ge : (40 : ℝ) ≤ √(Real.log (n : ℝ)) := by
      calc (40 : ℝ) = √((40 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ √(Real.log (n : ℝ)) := Real.sqrt_le_sqrt (by linarith)
    have hsq : √(Real.log (n : ℝ)) * √(Real.log (n : ℝ)) = Real.log (n : ℝ) :=
      Real.mul_self_sqrt (le_of_lt hLpos)
    rw [← Real.sqrt_eq_rpow] at hlog
    rw [div_le_iff₀ hLpos]
    nlinarith
  have h4 : ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 10 : ℝ) := by
    filter_upwards [(tendsto_rpow_nat (by norm_num : (0 : ℝ) < 1 / 20)).eventually
        (eventually_ge_atTop (20 : ℝ)),
      tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with n hrp hpos
    have hlog : Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 20 : ℝ) / (1 / 20 : ℝ) :=
      log_le_rpow_div hpos (by norm_num)
    have hmul : (n : ℝ) ^ (1 / 20 : ℝ) * (n : ℝ) ^ (1 / 20 : ℝ) = (n : ℝ) ^ (1 / 10 : ℝ) := by
      rw [← Real.rpow_add hpos]; norm_num
    nlinarith
  have h5 : ∀ᶠ n : ℕ in atTop, (30000 : ℝ) < (n : ℝ) ^ (1 / 10 : ℝ) :=
    (tendsto_rpow_nat (by norm_num : (0 : ℝ) < 1 / 10)).eventually (eventually_gt_atTop 30000)
  have h6 : ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) ≤ √(n : ℝ) := by
    filter_upwards [h4, h1] with n h4n hn16
    rw [Real.sqrt_eq_rpow]
    exact le_trans h4n (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
  filter_upwards [h1, h2, h3, h4, h5, h6] with n hn16 hLL1 hα_le hL_rpow hn_rpow hL_sqrt
  intro A hA hAcard
  set L_n : ℝ := Real.log (n : ℝ)
  set LL_n : ℝ := Real.log L_n
  set α : ℝ := LL_n / L_n
  set s : ℝ := √(n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hL_pos : 0 < L_n := Real.log_pos (by linarith)
  have hLL_pos : 0 < LL_n := by linarith
  have hα_pos : 0 < α := div_pos hLL_pos hL_pos
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hn_pos
  have hs_ge : 4 ≤ s := by
    have : (4 : ℝ) ^ 2 ≤ (n : ℝ) := by linarith
    calc (4 : ℝ) = √((4 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ √(n : ℝ) := Real.sqrt_le_sqrt this
  have hs_sq : s * s = (n : ℝ) := Real.mul_self_sqrt (le_of_lt hn_pos)
  have hsα_ge1 : 1 ≤ s * α := by
    have h1' : 1 / L_n ≤ α := by
      simp only [α]
      exact div_le_div_of_nonneg_right hLL1 (le_of_lt hL_pos)
    calc (1 : ℝ) = L_n * (1 / L_n) := by field_simp
      _ ≤ s * (1 / L_n) := mul_le_mul_of_nonneg_right hL_sqrt (by positivity)
      _ ≤ s * α := mul_le_mul_of_nonneg_left h1' (le_of_lt hs_pos)
  -- Parameters L, D, k
  set L : ℕ := ⌈s * α⌉₊
  have hL_ge : s * α ≤ (L : ℝ) := Nat.le_ceil (s * α)
  have hL_lt : (L : ℝ) < s * α + 1 := Nat.ceil_lt_add_one (by positivity)
  have hL_le : (L : ℝ) ≤ 2 * s * α := by linarith
  have hL_nat_pos : 0 < L := by
    have : (0 : ℝ) < (L : ℝ) := by linarith
    exact_mod_cast this
  set D : ℕ := n / L + 1
  have hD_pos : 0 < D := Nat.succ_pos _
  have hLD : n < L * D := by
    have hdm := Nat.div_add_mod n L
    have hmod := Nat.mod_lt n hL_nat_pos
    have : L * (n / L + 1) = L * (n / L) + L := by ring
    simp only [D]
    omega
  have hD_ge_div : (n : ℝ) / (L : ℝ) ≤ (D : ℝ) := by
    have h1' : (n : ℝ) < (L : ℝ) * (D : ℝ) := by exact_mod_cast hLD
    have hLposR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_nat_pos
    exact le_of_lt ((div_lt_iff₀ hLposR).mpr (by linarith))
  have hD_le_div : (D : ℝ) ≤ (n : ℝ) / (L : ℝ) + 1 := by
    have h1' : ((n / L : ℕ) : ℝ) * (L : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self n L
    have hLposR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_nat_pos
    have h2' : ((n / L : ℕ) : ℝ) ≤ (n : ℝ) / (L : ℝ) := (le_div_iff₀ hLposR).mpr h1'
    simp only [D, Nat.cast_add, Nat.cast_one]
    linarith
  have hD_ge_s : s ≤ (D : ℝ) := by
    have hLposR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_nat_pos
    have h1' : s / (2 * α) ≤ (n : ℝ) / (L : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hLposR]
      calc s * (L : ℝ) ≤ s * (2 * s * α) := mul_le_mul_of_nonneg_left hL_le (le_of_lt hs_pos)
        _ = (s * s) * (2 * α) := by ring
        _ = (n : ℝ) * (2 * α) := by rw [hs_sq]
    have h2' : s ≤ s / (2 * α) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    linarith
  have hD_le_2sα : (D : ℝ) ≤ 2 * s / α := by
    have hLposR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_nat_pos
    have h1' : (n : ℝ) / (L : ℝ) ≤ s / α := by
      rw [div_le_div_iff₀ hLposR hα_pos]
      calc (n : ℝ) * α = (s * s) * α := by rw [hs_sq]
        _ = s * (s * α) := by ring
        _ ≤ s * (L : ℝ) := mul_le_mul_of_nonneg_left hL_ge (le_of_lt hs_pos)
    have h2' : (1 : ℝ) ≤ s / α := by
      rw [one_le_div hα_pos]
      linarith
    have h3' : 2 * s / α = s / α + s / α := by ring
    linarith
  set k : ℕ := ⌊L_n / (10 * LL_n)⌋₊
  have hk_x_ge2 : 2 ≤ L_n / (10 * LL_n) := by
    rw [le_div_iff₀ (by positivity)]
    have h1' : LL_n ≤ (1 / 20) * L_n := (div_le_iff₀ hL_pos).mp hα_le
    linarith
  have hk_le : (k : ℝ) ≤ L_n / (10 * LL_n) := Nat.floor_le (by positivity)
  have hk_ge : L_n / (20 * LL_n) ≤ (k : ℝ) := by
    have hlt := Nat.lt_floor_add_one (L_n / (10 * LL_n))
    have : L_n / (10 * LL_n) = 2 * (L_n / (20 * LL_n)) := by ring
    linarith
  have hk_pos : 0 < k := by
    have h1' : (1 : ℝ) ≤ L_n / (20 * LL_n) := by
      rw [one_le_div (by positivity)]
      have h2' : LL_n ≤ (1 / 20) * L_n := (div_le_iff₀ hL_pos).mp hα_le
      linarith
    have : (0 : ℝ) < (k : ℝ) := by linarith
    exact_mod_cast this
  have hk_le_L : (k : ℝ) ≤ L_n := by
    calc (k : ℝ) ≤ L_n / (10 * LL_n) := hk_le
      _ ≤ L_n / 1 := div_le_div_of_nonneg_left (le_of_lt hL_pos) (by norm_num) (by linarith)
      _ = L_n := div_one _
  -- Partition A into shifted chunks
  obtain ⟨pieces, hpieces_ok, hpieces_cov, hpieces_len⟩ :=
    partition_A_into_shifted_chunks hA hD_pos hLD hk_pos
  have hr_le : (pieces.length : ℝ) ≤ 22 * s * α := by
    have hlenR : (pieces.length : ℝ) ≤ ((A.card / k : ℕ) : ℝ) + (L : ℝ) := by
      exact_mod_cast hpieces_len
    have hdivR : ((A.card / k : ℕ) : ℝ) ≤ (A.card : ℝ) / (k : ℝ) := by
      have hkposR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
      rw [le_div_iff₀ hkposR]
      exact_mod_cast Nat.div_mul_le_self A.card k
    have hAk : (A.card : ℝ) / (k : ℝ) ≤ 20 * s * α := by
      have hkposR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
      rw [div_le_iff₀ hkposR]
      calc (A.card : ℝ) ≤ s := hAcard
        _ = 20 * s * α * (L_n / (20 * LL_n)) := by
            simp only [α]
            field_simp
        _ ≤ 20 * s * α * (k : ℝ) := mul_le_mul_of_nonneg_left hk_ge (by positivity)
    linarith
  -- Apply probabilistic existence lemma
  set p : ℝ := α ^ 2
  have hp0 : 0 < p := pow_pos hα_pos 2
  have hp1 : p ≤ 1 := by
    have : α ≤ 1 := by linarith
    nlinarith
  set M : ℝ := s / L_n ^ 2
  have hM_ok : ∀ X : Finset ℕ, D ≤ X.card * (k * k) → M ≤ (X.card : ℝ) := by
    intro X hX
    have hXR : (D : ℝ) ≤ (X.card : ℝ) * ((k : ℝ) ^ 2) := by
      have : (D : ℝ) ≤ (X.card : ℝ) * ((k : ℝ) * (k : ℝ)) := by exact_mod_cast hX
      linarith
    have hkposR : (0 : ℝ) < (k : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr hk_pos) 2
    calc M = s / L_n ^ 2 := rfl
      _ ≤ (D : ℝ) / L_n ^ 2 := div_le_div_of_nonneg_right hD_ge_s (by positivity)
      _ ≤ (D : ℝ) / (k : ℝ) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) hkposR
            (pow_le_pow_left₀ (by positivity) hk_le_L 2)
      _ ≤ (X.card : ℝ) := (div_le_iff₀ hkposR).mpr hXR
  have hpk_ge : Real.exp (- L_n / 5) ≤ p ^ k := by
    have hα_ge : Real.exp (- LL_n) ≤ α := by
      rw [Real.exp_neg, Real.exp_log hL_pos]
      simp only [α]
      exact (inv_eq_one_div L_n ▸ div_le_div_of_nonneg_right hLL1 (le_of_lt hL_pos))
    have hp_ge : Real.exp (- 2 * LL_n) ≤ p := by
      calc Real.exp (- 2 * LL_n) = Real.exp ((- LL_n) + (- LL_n)) := by ring_nf
        _ = (Real.exp (- LL_n)) ^ 2 := by rw [Real.exp_add, sq]
        _ ≤ α ^ 2 := pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hα_ge 2
    have h2kLL : 2 * (k : ℝ) * LL_n ≤ L_n / 5 := by
      have : (k : ℝ) * (10 * LL_n) ≤ L_n := (le_div_iff₀ (by positivity)).mp hk_le
      linarith
    calc Real.exp (- L_n / 5)
        ≤ Real.exp ((k : ℝ) * (- 2 * LL_n)) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp (- 2 * LL_n)) ^ k := by rw [Real.exp_nat_mul]
      _ ≤ p ^ k := pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hp_ge k
  have hMpk_ge : (n : ℝ) ^ (1 / 10 : ℝ) ≤ M * p ^ k := by
    have hexp_rpow : Real.exp (- L_n / 5) = (n : ℝ) ^ (- 1 / 5 : ℝ) := by
      rw [Real.rpow_def_of_pos hn_pos]
      congr 1
      ring
    have hL2 : L_n ^ 2 ≤ (n : ℝ) ^ (2 / 10 : ℝ) := by
      calc L_n ^ 2 ≤ ((n : ℝ) ^ (1 / 10 : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (le_of_lt hL_pos) hL_rpow 2
        _ = (n : ℝ) ^ ((1 / 10 : ℝ) * (2 : ℕ)) := (Real.rpow_natCast _ 2).symm ▸
            (Real.rpow_mul (le_of_lt hn_pos) (1 / 10) 2).symm
        _ = (n : ℝ) ^ (2 / 10 : ℝ) := by norm_num
    have hM_ge : (n : ℝ) ^ (3 / 10 : ℝ) ≤ M := by
      simp only [M, s, Real.sqrt_eq_rpow]
      have hrp2 : 0 < (n : ℝ) ^ (2 / 10 : ℝ) := Real.rpow_pos_of_pos hn_pos _
      calc (n : ℝ) ^ (3 / 10 : ℝ)
          = (n : ℝ) ^ (1 / 2 : ℝ) / (n : ℝ) ^ (2 / 10 : ℝ) := by
            rw [← Real.rpow_sub hn_pos]; norm_num
        _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) / L_n ^ 2 :=
            div_le_div_of_nonneg_left (le_of_lt (Real.rpow_pos_of_pos hn_pos _))
              (pow_pos hL_pos 2) hL2
    calc (n : ℝ) ^ (1 / 10 : ℝ)
        = (n : ℝ) ^ (3 / 10 : ℝ) * (n : ℝ) ^ (- 1 / 5 : ℝ) := by
          rw [← Real.rpow_add hn_pos]; norm_num
      _ = (n : ℝ) ^ (3 / 10 : ℝ) * Real.exp (- L_n / 5) := by rw [hexp_rpow]
      _ ≤ M * p ^ k := mul_le_mul hM_ge hpk_ge (le_of_lt (Real.exp_pos _)) (by positivity)
  have hbound : (pieces.length : ℝ) * Real.exp (- M * p ^ k) < 3 / 5 := by
    set x : ℝ := (n : ℝ) ^ (1 / 10 : ℝ)
    have hx_pos : 0 < x := Real.rpow_pos_of_pos hn_pos _
    have hx6_le_exp : x ^ 6 / (Nat.factorial 6 : ℝ) ≤ Real.exp x :=
      Real.pow_div_factorial_le_exp x (le_of_lt hx_pos) 6
    have hexp_inv : Real.exp (- M * p ^ k) ≤ 720 / x ^ 6 := by
      have h1' : Real.exp (- M * p ^ k) ≤ Real.exp (- x) :=
        Real.exp_le_exp.mpr (by linarith)
      have h2' : Real.exp (- x) ≤ 720 / x ^ 6 := by
        rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos x) (pow_pos hx_pos 6)]
        have hfac : (Nat.factorial 6 : ℝ) = 720 := by norm_num [Nat.factorial]
        rw [hfac] at hx6_le_exp
        have := (div_le_iff₀ (by norm_num : (0 : ℝ) < 720)).mp hx6_le_exp
        linarith
      linarith
    have hx6 : x ^ 6 = (n : ℝ) ^ (6 / 10 : ℝ) := by
      simp only [x]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn_pos)]
      norm_num
    have hs_eq : s = (n : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow (n : ℝ)
    have hr_le_22s : (pieces.length : ℝ) ≤ 22 * s := by nlinarith
    calc (pieces.length : ℝ) * Real.exp (- M * p ^ k)
        ≤ (22 * s) * (720 / x ^ 6) :=
          mul_le_mul hr_le_22s hexp_inv (le_of_lt (Real.exp_pos _)) (by positivity)
      _ = 15840 * ((n : ℝ) ^ (1 / 2 : ℝ) / (n : ℝ) ^ (6 / 10 : ℝ)) := by
          rw [hs_eq, hx6]; ring
      _ = 15840 / x := by
          simp only [x]
          rw [← Real.rpow_sub hn_pos]
          have : (1 / 2 : ℝ) - 6 / 10 = - (1 / 10 : ℝ) := by norm_num
          rw [this, Real.rpow_neg (le_of_lt hn_pos), ← div_eq_mul_inv]
      _ < 3 / 5 := by
          rw [div_lt_iff₀ hx_pos]
          linarith
  obtain ⟨U, _, hUsize, hUcov⟩ :=
    exists_good_subset_binom hD_pos hp0 hp1 pieces hpieces_ok hM_ok hbound
  choose fx hfxD hfxU using hUcov
  let B : Finset ℤ :=
    U.image (Nat.cast : ℕ → ℤ) ∪
    Finset.univ.image (fun i : Fin pieces.length => (pieces[i].2 : ℤ) - (fx i : ℤ))
  refine ⟨B, ?_, ?_⟩
  · intro z hz
    simp only [Finset.mem_map, Nat.castEmbedding_apply] at hz
    rcases hz with ⟨a, ha, rfl⟩
    obtain ⟨q, hqmem, f, hf, ha_eq⟩ := hpieces_cov a ha
    obtain ⟨i, hi_lt, rfl⟩ := List.mem_iff_getElem.mp hqmem
    let idx : Fin pieces.length := ⟨i, hi_lt⟩
    have h1 : ((f + fx idx : ℕ) : ℤ) ∈ B := by
      refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨f + fx idx, ?_, rfl⟩)
      exact hfxU idx (Finset.mem_image.mpr ⟨f, hf, rfl⟩)
    have h2 : (pieces[idx].2 : ℤ) - (fx idx : ℤ) ∈ B :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨idx, Finset.mem_univ idx, rfl⟩)
    have hsum : ((f + fx idx : ℕ) : ℤ) + ((pieces[idx].2 : ℤ) - (fx idx : ℤ)) = (a : ℤ) := by
      change ((f + fx idx : ℕ) : ℤ) + ((pieces[i].2 : ℤ) - (fx idx : ℤ)) = (a : ℤ)
      rw [ha_eq]
      push_cast
      ring
    rw [← hsum]
    exact Finset.add_mem_add h1 h2
  · have hBcard : B.card ≤ U.card + pieces.length := by
      calc B.card
          ≤ (U.image (Nat.cast : ℕ → ℤ)).card +
            (Finset.univ.image (fun i : Fin pieces.length =>
              (pieces[i].2 : ℤ) - (fx i : ℤ))).card := Finset.card_union_le _ _
        _ ≤ U.card + (Finset.univ : Finset (Fin pieces.length)).card :=
            Nat.add_le_add Finset.card_image_le Finset.card_image_le
        _ = U.card + pieces.length := by simp
    have hBcardR : (B.card : ℝ) ≤ (U.card : ℝ) + (pieces.length : ℝ) := by
      exact_mod_cast hBcard
    have hUsize2 : (U.card : ℝ) ≤ 10 * s * α := by
      calc (U.card : ℝ) ≤ 5 * (D : ℝ) * p := hUsize
        _ ≤ 5 * (2 * s / α) * α ^ 2 := by
            apply mul_le_mul_of_nonneg_right
            · exact mul_le_mul_of_nonneg_left hD_le_2sα (by norm_num)
            · positivity
        _ = 10 * s * α := by field_simp; ring
    have hgoal_eq : 40 * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) * √(n : ℝ) =
        40 * s * α := by
      simp only [s, α, LL_n, L_n]
      ring
    rw [hgoal_eq]
    have hsα_nn : 0 ≤ s * α := by positivity
    linarith

/-! ### Part 2: Erdős–Newman lower bound (`erdos_806.variants.erdos_newman`) -/

private def coordKer {α : Type*} (W : Submodule ℚ (α → ℚ)) (I : Finset α) : Submodule ℚ W where
  carrier := {w : W | ∀ a ∈ I, w.val a = 0}
  add_mem' := fun {u v} hu hv a ha => by
    change u.val a + v.val a = 0
    rw [hu a ha, hv a ha, add_zero]
  zero_mem' := fun a _ => rfl
  smul_mem' := fun c {u} hu a ha => by
    change c * u.val a = 0
    rw [hu a ha, mul_zero]

private lemma exists_injective_coord_subset_aux {α : Type*} [Fintype α] [DecidableEq α]
    (W : Submodule ℚ (α → ℚ)) :
    ∀ (d : ℕ) (I : Finset α),
      Module.finrank ℚ (coordKer W I) = d →
      ∃ J : Finset α, J.card ≤ I.card + d ∧
        ∀ w₁ w₂ : W, (∀ a ∈ J, w₁.val a = w₂.val a) → w₁ = w₂ := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro I hd
    by_cases hKbot : coordKer W I = ⊥
    · refine ⟨I, Nat.le_add_right _ _, ?_⟩
      intro w₁ w₂ hagree
      have hmem : w₁ - w₂ ∈ coordKer W I := by
        intro a ha
        change w₁.val a - w₂.val a = 0
        rw [hagree a ha, sub_self]
      rw [hKbot, Submodule.mem_bot] at hmem
      exact sub_eq_zero.mp hmem
    · obtain ⟨w, hwK, hwne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKbot
      have hwval : w.val ≠ 0 := fun h => hwne (Subtype.ext h)
      have hex_a : ∃ a : α, w.val a ≠ 0 := by
        by_contra h
        push Not at h
        exact hwval (funext h)
      obtain ⟨a, ha⟩ := hex_a
      have hlt_sub : coordKer W (insert a I) < coordKer W I := by
        refine lt_of_le_of_ne ?_ ?_
        · intro u hu b hb
          exact hu b (Finset.mem_insert_of_mem hb)
        · intro heq
          have hwK' : w ∈ coordKer W (insert a I) := heq ▸ hwK
          exact ha (hwK' a (Finset.mem_insert_self a I))
      have hlt_rank : Module.finrank ℚ (coordKer W (insert a I)) < Module.finrank ℚ (coordKer W I) :=
        Submodule.finrank_lt_finrank_of_lt hlt_sub
      have hlt_d : Module.finrank ℚ (coordKer W (insert a I)) < d := hd ▸ hlt_rank
      obtain ⟨J, hJcard, hJinj⟩ := ih (Module.finrank ℚ (coordKer W (insert a I))) hlt_d (insert a I) rfl
      refine ⟨J, ?_, hJinj⟩
      have hins : (insert a I).card ≤ I.card + 1 := Finset.card_insert_le a I
      omega

private lemma exists_injective_coord_subset {α : Type*} [Fintype α] [DecidableEq α]
    (W : Submodule ℚ (α → ℚ)) :
    ∃ I : Finset α, I.card ≤ Module.finrank ℚ W ∧
      ∀ w₁ w₂ : W, (∀ a ∈ I, w₁.val a = w₂.val a) → w₁ = w₂ := by
  have hK0_top : coordKer W ∅ = ⊤ := by
    ext w
    simp [coordKer]
  have hrank : Module.finrank ℚ (coordKer W ∅) = Module.finrank ℚ W := by
    rw [hK0_top, finrank_top]
  obtain ⟨J, hJcard, hJinj⟩ := exists_injective_coord_subset_aux W (Module.finrank ℚ W) ∅ hrank
  exact ⟨J, by simpa using hJcard, hJinj⟩

open scoped Classical in
private lemma card_covered_by_edge_set_le {n m k : ℕ} (hn : 1 ≤ n)
    (E : Finset (Fin k × Fin k)) :
    (((Finset.Icc 1 n).powersetCard m).filter (fun A : Finset ℕ =>
      ∃ v : Fin k → ℤ, A.map Nat.castEmbedding = E.image (fun e : Fin k × Fin k => v e.1 + v e.2))).card ≤
      n ^ k := by
  classical
  let T : (Fin k → ℚ) →ₗ[ℚ] (E → ℚ) :=
    { toFun := fun v e => v e.val.1 + v e.val.2
      map_add' := fun u v => by ext e; simp; ring
      map_smul' := fun c v => by ext e; simp; ring }
  let W : Submodule ℚ (E → ℚ) := LinearMap.range T
  have hWrank : Module.finrank ℚ W ≤ k := by
    calc Module.finrank ℚ W
        ≤ Module.finrank ℚ (Fin k → ℚ) := LinearMap.finrank_range_le T
      _ = k := Module.finrank_fin_fun ℚ
  obtain ⟨I, hIcard, hIinj⟩ := exists_injective_coord_subset W
  let S := ((Finset.Icc 1 n).powersetCard m).filter (fun A =>
    ∃ v : Fin k → ℤ, A.map Nat.castEmbedding = E.image (fun e => v e.1 + v e.2))
  have hv_ex : ∀ A : S, ∃ v : Fin k → ℤ,
      A.val.map Nat.castEmbedding = E.image (fun e => v e.1 + v e.2) :=
    fun A => (Finset.mem_filter.mp A.property).2
  choose fv hfv using hv_ex
  let fval : S → E → ℕ := fun A e => (fv A e.val.1 + fv A e.val.2).toNat
  have hfval_spec : ∀ (A : S) (e : E),
      ((fval A e : ℕ) : ℤ) = fv A e.val.1 + fv A e.val.2 ∧ fval A e ∈ A.val := by
    intro A e
    have hmem : fv A e.val.1 + fv A e.val.2 ∈ A.val.map Nat.castEmbedding := by
      rw [hfv A]
      exact Finset.mem_image.mpr ⟨e.val, e.property, rfl⟩
    simp only [Finset.mem_map, Nat.castEmbedding_apply] at hmem
    rcases hmem with ⟨a, ha, haeq⟩
    have htoNat : fval A e = a := by
      simp only [fval, ← haeq, Int.toNat_natCast]
    exact ⟨htoNat ▸ haeq, htoNat ▸ ha⟩
  have hA_eq : ∀ A : S, A.val = Finset.univ.image (fval A) := by
    intro A
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro ha
      have hmem : (a : ℤ) ∈ E.image (fun e => fv A e.1 + fv A e.2) := by
        rw [← hfv A]
        exact Finset.mem_map.mpr ⟨a, ha, rfl⟩
      simp only [Finset.mem_image] at hmem
      rcases hmem with ⟨e, he, heq⟩
      refine ⟨⟨e, he⟩, ?_⟩
      have h1 := (hfval_spec A ⟨e, he⟩).1
      have : ((fval A ⟨e, he⟩ : ℕ) : ℤ) = (a : ℤ) := h1.trans heq
      exact_mod_cast this
    · rintro ⟨e, rfl⟩
      exact (hfval_spec A e).2
  let Φ : S → (I → Finset.Icc 1 n) := fun A i =>
    ⟨fval A i.val,
      (Finset.mem_powersetCard.mp (Finset.mem_filter.mp A.property).1).1
        (hfval_spec A i.val).2⟩
  have hΦ_inj : Function.Injective Φ := by
    intro A₁ A₂ hΦeq
    let w₁ : W := ⟨fun e => (fval A₁ e : ℚ),
      ⟨fun j => (fv A₁ j : ℚ), by
        ext e
        simp only [T, LinearMap.coe_mk, AddHom.coe_mk]
        have h1 := (hfval_spec A₁ e).1
        exact_mod_cast h1.symm⟩⟩
    let w₂ : W := ⟨fun e => (fval A₂ e : ℚ),
      ⟨fun j => (fv A₂ j : ℚ), by
        ext e
        simp only [T, LinearMap.coe_mk, AddHom.coe_mk]
        have h2 := (hfval_spec A₂ e).1
        exact_mod_cast h2.symm⟩⟩
    have hagree : ∀ e ∈ I, w₁.val e = w₂.val e := by
      intro e he
      have := congrArg (fun g => (g ⟨e, he⟩).val) hΦeq
      simp only [Φ] at this
      dsimp only [w₁, w₂]
      exact_mod_cast this
    have hw_eq : w₁ = w₂ := hIinj w₁ w₂ hagree
    apply Subtype.ext
    rw [hA_eq A₁, hA_eq A₂]
    congr 1
    ext e
    have heq := congrArg (fun w : W => w.val e) hw_eq
    dsimp only [w₁, w₂] at heq
    exact_mod_cast heq
  have hcard_le : Fintype.card S ≤ Fintype.card (I → Finset.Icc 1 n) :=
    Fintype.card_le_of_injective Φ hΦ_inj
  calc S.card = Fintype.card S := (Fintype.card_coe S).symm
    _ ≤ Fintype.card (I → Finset.Icc 1 n) := hcard_le
    _ = (Finset.Icc 1 n).card ^ I.card := by simp [Fintype.card_pi]
    _ = n ^ I.card := by simp [Nat.card_Icc]
    _ ≤ n ^ k := Nat.pow_le_pow_right hn (hIcard.trans hWrank)

open scoped Classical in
private lemma card_covered_subsets_le {n m k : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    (((Finset.Icc 1 n).powersetCard m).filter (fun A : Finset ℕ =>
      ∃ B : Finset ℤ, B.card ≤ k ∧ A.map Nat.castEmbedding ⊆ B + B)).card ≤
      (k * k).choose m * n ^ k := by
  classical
  let U := (Finset.Icc 1 n).powersetCard m
  let Covered := U.filter (fun A =>
    ∃ B : Finset ℤ, B.card ≤ k ∧ A.map Nat.castEmbedding ⊆ B + B)
  let Edges := (Finset.univ : Finset (Fin k × Fin k)).powersetCard m
  let CoveredBy : Finset (Fin k × Fin k) → Finset (Finset ℕ) := fun E =>
    U.filter (fun A => ∃ v : Fin k → ℤ, A.map Nat.castEmbedding = E.image (fun e => v e.1 + v e.2))
  have hsub : Covered ⊆ Edges.biUnion CoveredBy := by
    intro A hA
    obtain ⟨hAU, B, hBcard, hABB⟩ := Finset.mem_filter.mp hA
    have hAcard : A.card = m := (Finset.mem_powersetCard.mp hAU).2
    have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a₀, ha₀⟩ := hAne
    have hBne : B.Nonempty := by
      have hmem : (a₀ : ℤ) ∈ B + B := hABB (Finset.mem_map.mpr ⟨a₀, ha₀, rfl⟩)
      obtain ⟨b₁, hb₁, _, _, _⟩ := Finset.mem_add.mp hmem
      exact ⟨b₁, hb₁⟩
    obtain ⟨b₀, hb₀⟩ := hBne
    let eB := B.equivFin
    let v : Fin k → ℤ := fun i =>
      if h : i.val < B.card then (eB.symm ⟨i.val, h⟩).val else b₀
    have hv_surj : ∀ b ∈ B, ∃ i : Fin k, v i = b := by
      intro b hb
      let j := eB ⟨b, hb⟩
      have hjk : j.val < k := lt_of_lt_of_le j.isLt hBcard
      refine ⟨⟨j.val, hjk⟩, ?_⟩
      simp only [v, j.isLt, ↓reduceDIte]
      have := eB.symm_apply_apply ⟨b, hb⟩
      exact congrArg Subtype.val this
    have hpair : ∀ a : ℕ, a ∈ A → ∃ e : Fin k × Fin k, v e.1 + v e.2 = (a : ℤ) := by
      intro a ha
      have hmem : (a : ℤ) ∈ B + B := hABB (Finset.mem_map.mpr ⟨a, ha, rfl⟩)
      obtain ⟨b₁, hb₁, b₂, hb₂, hsum⟩ := Finset.mem_add.mp hmem
      obtain ⟨i₁, hi₁⟩ := hv_surj b₁ hb₁
      obtain ⟨i₂, hi₂⟩ := hv_surj b₂ hb₂
      exact ⟨(i₁, i₂), by rw [hi₁, hi₂, hsum]⟩
    have hkpos : 0 < k := lt_of_lt_of_le (Finset.card_pos.mpr ⟨b₀, hb₀⟩) hBcard
    let pick' : ℕ → Fin k × Fin k := fun a =>
      if h : a ∈ A then Classical.choose (hpair a h) else (⟨0, hkpos⟩, ⟨0, hkpos⟩)
    have hpick' : ∀ a ∈ A, v (pick' a).1 + v (pick' a).2 = (a : ℤ) := by
      intro a ha
      simp only [pick', ha, ↓reduceDIte]
      exact Classical.choose_spec (hpair a ha)
    let E : Finset (Fin k × Fin k) := A.image pick'
    have hEcard : E.card = m := by
      rw [Finset.card_image_of_injOn, hAcard]
      intro a ha b hb hab
      have h1 := hpick' a ha
      have h2 := hpick' b hb
      rw [hab] at h1
      have : (a : ℤ) = (b : ℤ) := h1.symm.trans h2
      exact_mod_cast this
    have hE_mem : E ∈ Edges :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ E, hEcard⟩
    refine Finset.mem_biUnion.mpr ⟨E, hE_mem, Finset.mem_filter.mpr ⟨hAU, v, ?_⟩⟩
    ext z
    simp only [Finset.mem_map, Nat.castEmbedding_apply, Finset.mem_image, E]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨pick' a, ⟨a, ha, rfl⟩, hpick' a ha⟩
    · rintro ⟨e, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨a, ha, (hpick' a ha).symm⟩
  calc Covered.card
      ≤ (Edges.biUnion CoveredBy).card := Finset.card_le_card hsub
    _ ≤ ∑ E ∈ Edges, (CoveredBy E).card := Finset.card_biUnion_le
    _ ≤ ∑ _E ∈ Edges, n ^ k :=
        Finset.sum_le_sum (fun E _ => card_covered_by_edge_set_le hn E)
    _ = Edges.card * n ^ k := by simp
    _ = (k * k).choose m * n ^ k := by
        simp [Edges, Finset.card_powersetCard, Fintype.card_prod]

private lemma pow_le_choose_mul_pow {n m : ℕ} (hmn : m ≤ n) :
    n ^ m ≤ n.choose m * m ^ m := by
  have hprod : ∏ i ∈ Finset.range m, (n * (m - i)) ≤
      ∏ i ∈ Finset.range m, ((n - i) * m) := by
    apply Finset.prod_le_prod
    intro i hi
    have him : i < m := Finset.mem_range.mp hi
    have hin : i ≤ n := le_trans (le_of_lt him) hmn
    have h1 : n * (m - i) = n * m - n * i := Nat.mul_sub_left_distrib n m i
    have h2 : (n - i) * m = n * m - i * m := Nat.mul_sub_right_distrib n i m
    have h3 : i * m ≤ n * i := by
      rw [Nat.mul_comm n i]
      exact Nat.mul_le_mul_left i hmn
    omega
  have hlhs : ∏ i ∈ Finset.range m, (n * (m - i)) = n ^ m * m.factorial := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    congr 1
    have hdesc : ∏ i ∈ Finset.range m, (m - i) = m.descFactorial m :=
      (Nat.descFactorial_eq_prod_range m m).symm
    rw [hdesc, Nat.descFactorial_self]
  have hrhs : ∏ i ∈ Finset.range m, ((n - i) * m) = n.choose m * m.factorial * m ^ m := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
      ← Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_factorial_mul_choose]
    ring
  rw [hlhs, hrhs] at hprod
  have hfac : 0 < m.factorial := Nat.factorial_pos m
  have hprod' : n ^ m * m.factorial ≤ (n.choose m * m ^ m) * m.factorial := by
    linarith
  exact Nat.le_of_mul_le_mul_right hprod' hfac

private lemma choose_le_exp_pow (a : ℕ) {m : ℕ} (hm : 0 < m) :
    (a.choose m : ℝ) ≤ (Real.exp 1 * (a : ℝ) / (m : ℝ)) ^ m := by
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hdesc : (a.choose m : ℝ) * (m.factorial : ℝ) ≤ (a : ℝ) ^ m := by
    have h1 : a.choose m * m.factorial = a.descFactorial m := by
      rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    have h2 : a.descFactorial m ≤ a ^ m := Nat.descFactorial_le_pow a m
    exact_mod_cast h1 ▸ h2
  have hexp : (m : ℝ) ^ m / (m.factorial : ℝ) ≤ Real.exp (m : ℝ) :=
    Real.pow_div_factorial_le_exp (m : ℝ) (le_of_lt hm_pos) m
  have hexp_pow : Real.exp (m : ℝ) = (Real.exp 1) ^ m := by
    rw [← Real.exp_nat_mul, mul_one]
  have hinv_fac : 1 / (m.factorial : ℝ) ≤ (Real.exp 1 / (m : ℝ)) ^ m := by
    rw [div_pow, ← hexp_pow]
    have h1 : (m : ℝ) ^ m ≤ Real.exp (m : ℝ) * (m.factorial : ℝ) :=
      (div_le_iff₀ hfac_pos).mp hexp
    rw [div_le_div_iff₀ hfac_pos (pow_pos hm_pos m)]
    linarith
  calc (a.choose m : ℝ)
      = (a.choose m : ℝ) * (m.factorial : ℝ) * (1 / (m.factorial : ℝ)) := by field_simp
    _ ≤ (a : ℝ) ^ m * (Real.exp 1 / (m : ℝ)) ^ m :=
        mul_le_mul hdesc hinv_fac (by positivity) (by positivity)
    _ = (Real.exp 1 * (a : ℝ) / (m : ℝ)) ^ m := by
        rw [← mul_pow]
        congr 1
        ring

/--
Erdős and Newman [ErNe77] proved that there exist $A\subseteq\{1,\ldots,n\}$ with
$\lvert A\rvert\asymp n^{1/2}$ such that if $A\subseteq B+B$ then
$\lvert B\rvert \gg \frac{\log\log n}{\log n}n^{1/2}$.
-/
theorem erdos_806.variants.erdos_newman : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 n ∧ c * √n ≤ A.card ∧ (A.card : ℝ) ≤ √n ∧
      ∀ B : Finset ℤ, A.map Nat.castEmbedding ⊆ B + B →
        c * Real.log (Real.log n) / Real.log n * √n ≤ B.card := by
  classical
  refine ⟨1 / 4, by norm_num, ?_⟩
  have h1 : ∀ᶠ n : ℕ in atTop, (16 : ℝ) ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop 16)
  have h2 : ∀ᶠ n : ℕ in atTop, (1 : ℝ) < Real.log (n : ℝ) :=
    tendsto_log_nat.eventually (eventually_gt_atTop 1)
  have h3 : ∀ᶠ n : ℕ in atTop, (0 : ℝ) < Real.log (Real.log (n : ℝ)) :=
    tendsto_log_log_nat.eventually (eventually_gt_atTop 0)
  have h4 : ∀ᶠ n : ℕ in atTop, Real.log (Real.log (n : ℝ)) < √(Real.log (n : ℝ)) := by
    filter_upwards [tendsto_log_nat.eventually (eventually_gt_atTop (256 : ℝ))] with n hL
    have hLpos : 0 < Real.log (n : ℝ) := by linarith
    have hlog : Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) ^ (1 / 4 : ℝ) / (1 / 4 : ℝ) :=
      log_le_rpow_div hLpos (by norm_num)
    have hrp_gt : (4 : ℝ) < Real.log (n : ℝ) ^ (1 / 4 : ℝ) := by
      have h256 : (4 : ℝ) = (256 : ℝ) ^ (1 / 4 : ℝ) := by
        have h44 : (256 : ℝ) = (4 : ℝ) ^ (4 : ℝ) := by norm_num
        rw [h44, ← Real.rpow_mul (by norm_num)]
        norm_num
      calc (4 : ℝ) = (256 : ℝ) ^ (1 / 4 : ℝ) := h256
        _ < Real.log (n : ℝ) ^ (1 / 4 : ℝ) :=
          Real.rpow_lt_rpow (by norm_num) hL (by norm_num)
    have hmul : Real.log (n : ℝ) ^ (1 / 4 : ℝ) * Real.log (n : ℝ) ^ (1 / 4 : ℝ) =
        √(Real.log (n : ℝ)) := by
      rw [← Real.rpow_add hLpos, Real.sqrt_eq_rpow]
      norm_num
    have hrp_pos : 0 < Real.log (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hLpos _
    nlinarith
  filter_upwards [h1, h2, h3, h4] with n hn16 hL_gt1 hLL_pos hLL_lt_sqrtL
  set L_n : ℝ := Real.log (n : ℝ)
  set LL_n : ℝ := Real.log L_n
  set s : ℝ := √(n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn_ge1 : 1 ≤ n := by
    have : (1 : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast this
  have hL_pos : 0 < L_n := by linarith
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hn_pos
  have hs_ge4 : 4 ≤ s := by
    have : (4 : ℝ) ^ 2 ≤ (n : ℝ) := by linarith
    calc (4 : ℝ) = √((4 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ √(n : ℝ) := Real.sqrt_le_sqrt this
  have hs_sq : s * s = (n : ℝ) := Real.mul_self_sqrt (le_of_lt hn_pos)
  set m : ℕ := ⌊s⌋₊
  have hm_le_s : (m : ℝ) ≤ s := Nat.floor_le (le_of_lt hs_pos)
  have hm_gt_s1 : s - 1 < (m : ℝ) := by linarith [Nat.lt_floor_add_one s]
  have hm_ge_half : (1 / 2 : ℝ) * s ≤ (m : ℝ) := by linarith
  have hm_ge_quarter : (1 / 4 : ℝ) * s ≤ (m : ℝ) := by linarith
  have hm_pos : 0 < m := by
    have : (0 : ℝ) < (m : ℝ) := by linarith
    exact_mod_cast this
  have hm_le_n : m ≤ n := by
    have h1' : s ≤ (n : ℝ) := by
      calc s = √(n : ℝ) := rfl
        _ ≤ √((n : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = (n : ℝ) := Real.sqrt_sq (le_of_lt hn_pos)
    have : (m : ℝ) ≤ (n : ℝ) := le_trans hm_le_s h1'
    exact_mod_cast this
  set k : ℕ := ⌊(1 / 4 : ℝ) * LL_n / L_n * s⌋₊
  have hk_le : (k : ℝ) ≤ (1 / 4 : ℝ) * LL_n / L_n * s :=
    Nat.floor_le (by positivity)
  have hcov_lt : (k * k).choose m * n ^ k < n.choose m := by
    suffices hR : (((k * k).choose m * n ^ k : ℕ) : ℝ) < (n.choose m : ℝ) by
      exact_mod_cast hR
    push_cast
    have hexp1 : Real.exp 1 < 8 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hbase1 : Real.exp 1 * ((k * k : ℕ) : ℝ) / (m : ℝ) ≤
        (LL_n / L_n) ^ 2 * s := by
      have hmposR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
      have hk2 : ((k * k : ℕ) : ℝ) ≤ ((1 / 4 : ℝ) * LL_n / L_n * s) ^ 2 := by
        push_cast
        rw [← sq]
        exact pow_le_pow_left₀ (Nat.cast_nonneg k) hk_le 2
      have hnum : Real.exp 1 * ((k * k : ℕ) : ℝ) ≤
          (Real.exp 1 / 16) * (LL_n / L_n) ^ 2 * (s * s) := by
        calc Real.exp 1 * ((k * k : ℕ) : ℝ)
            ≤ Real.exp 1 * ((1 / 4 : ℝ) * LL_n / L_n * s) ^ 2 :=
              mul_le_mul_of_nonneg_left hk2 (le_of_lt (Real.exp_pos 1))
          _ = (Real.exp 1 / 16) * (LL_n / L_n) ^ 2 * (s * s) := by ring
      rw [div_le_iff₀ hmposR]
      calc Real.exp 1 * ((k * k : ℕ) : ℝ)
          ≤ (Real.exp 1 / 16) * (LL_n / L_n) ^ 2 * (s * s) := hnum
        _ ≤ (1 / 2 : ℝ) * (LL_n / L_n) ^ 2 * (s * s) := by
            have : 0 ≤ (LL_n / L_n) ^ 2 * (s * s) := by positivity
            nlinarith
        _ = ((LL_n / L_n) ^ 2 * s) * ((1 / 2 : ℝ) * s) := by ring
        _ ≤ ((LL_n / L_n) ^ 2 * s) * (m : ℝ) :=
            mul_le_mul_of_nonneg_left hm_ge_half (by positivity)
    have hchoose_up : ((k * k).choose m : ℝ) ≤ ((LL_n / L_n) ^ 2 * s) ^ m := by
      calc ((k * k).choose m : ℝ)
          ≤ (Real.exp 1 * ((k * k : ℕ) : ℝ) / (m : ℝ)) ^ m := choose_le_exp_pow (k * k) hm_pos
        _ ≤ ((LL_n / L_n) ^ 2 * s) ^ m :=
            pow_le_pow_left₀ (by positivity) hbase1 m
    have hnk_up : (n : ℝ) ^ k ≤ (√L_n) ^ m := by
      have hsqrt_exp : Real.exp (LL_n / 2) = √L_n := by
        symm
        rw [Real.sqrt_eq_iff_mul_self_eq (le_of_lt hL_pos) (le_of_lt (Real.exp_pos _))]
        rw [← Real.exp_add, add_halves, Real.exp_log hL_pos]
      have hkL : (k : ℝ) * L_n ≤ (m : ℝ) * (LL_n / 2) := by
        calc (k : ℝ) * L_n
            ≤ ((1 / 4 : ℝ) * LL_n / L_n * s) * L_n :=
              mul_le_mul_of_nonneg_right hk_le (le_of_lt hL_pos)
          _ = ((1 / 2 : ℝ) * s) * (LL_n / 2) := by field_simp; ring
          _ ≤ (m : ℝ) * (LL_n / 2) :=
              mul_le_mul_of_nonneg_right hm_ge_half (by positivity)
      calc (n : ℝ) ^ k = (Real.exp L_n) ^ k := by rw [Real.exp_log hn_pos]
        _ = Real.exp ((k : ℝ) * L_n) := by rw [← Real.exp_nat_mul]
        _ ≤ Real.exp ((m : ℝ) * (LL_n / 2)) := Real.exp_le_exp.mpr hkL
        _ = (Real.exp (LL_n / 2)) ^ m := by rw [Real.exp_nat_mul]
        _ = (√L_n) ^ m := by rw [hsqrt_exp]
    have hfac_lt1 : (LL_n / L_n) ^ 2 * √L_n < 1 := by
      have hLL2 : LL_n ^ 2 < L_n := by
        calc LL_n ^ 2 < (√L_n) ^ 2 := by
              nlinarith [Real.sqrt_nonneg L_n]
          _ = L_n := Real.sq_sqrt (le_of_lt hL_pos)
      have hsqrt_lt : √L_n < L_n := by
        have : (√L_n) ^ 2 < L_n ^ 2 := by
          rw [Real.sq_sqrt (le_of_lt hL_pos)]
          nlinarith
        nlinarith [Real.sqrt_nonneg L_n]
      have h1' : LL_n ^ 2 / L_n < 1 := (div_lt_one hL_pos).mpr hLL2
      have h2' : √L_n / L_n < 1 := (div_lt_one hL_pos).mpr hsqrt_lt
      calc (LL_n / L_n) ^ 2 * √L_n = (LL_n ^ 2 / L_n) * (√L_n / L_n) := by ring
        _ < 1 * 1 := mul_lt_mul'' h1' h2' (by positivity) (by positivity)
        _ = 1 := one_mul 1
    have hchoose_lo : s ^ m ≤ (n.choose m : ℝ) := by
      have hmposR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
      have h1' : (n : ℝ) ^ m ≤ (n.choose m : ℝ) * (m : ℝ) ^ m := by
        exact_mod_cast pow_le_choose_mul_pow hm_le_n
      have h2' : ((n : ℝ) / (m : ℝ)) ^ m ≤ (n.choose m : ℝ) := by
        rw [div_pow, div_le_iff₀ (pow_pos hmposR m)]
        exact h1'
      have h3' : s ≤ (n : ℝ) / (m : ℝ) := by
        rw [le_div_iff₀ hmposR]
        calc s * (m : ℝ) ≤ s * s := mul_le_mul_of_nonneg_left hm_le_s (le_of_lt hs_pos)
          _ = (n : ℝ) := hs_sq
      exact le_trans (pow_le_pow_left₀ (le_of_lt hs_pos) h3' m) h2'
    calc ((k * k).choose m : ℝ) * (n : ℝ) ^ k
        ≤ ((LL_n / L_n) ^ 2 * s) ^ m * (√L_n) ^ m :=
          mul_le_mul hchoose_up hnk_up (by positivity) (by positivity)
      _ = ((LL_n / L_n) ^ 2 * √L_n * s) ^ m := by rw [← mul_pow]; congr 1; ring
      _ < s ^ m := by
          apply pow_lt_pow_left₀ _ (by positivity) (Nat.ne_of_gt hm_pos)
          nlinarith
      _ ≤ (n.choose m : ℝ) := hchoose_lo
  let U := (Finset.Icc 1 n).powersetCard m
  let Covered := U.filter (fun A =>
    ∃ B : Finset ℤ, B.card ≤ k ∧ A.map Nat.castEmbedding ⊆ B + B)
  have hcard_lt : Covered.card < U.card := by
    calc Covered.card
        ≤ (k * k).choose m * n ^ k := card_covered_subsets_le hn_ge1 hm_pos
      _ < n.choose m := hcov_lt
      _ = U.card := by simp [U, Finset.card_powersetCard, Nat.card_Icc]
  obtain ⟨A, hAU, hAnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  obtain ⟨hAsub, hAcard⟩ := Finset.mem_powersetCard.mp hAU
  refine ⟨A, hAsub, ?_, ?_, ?_⟩
  · rw [hAcard]; exact hm_ge_quarter
  · rw [hAcard]; exact hm_le_s
  · intro B hB
    have hnotle : ¬ B.card ≤ k := fun hle =>
      hAnot (Finset.mem_filter.mpr ⟨hAU, B, hle, hB⟩)
    have hge : k + 1 ≤ B.card := Nat.succ_le_of_lt (Nat.lt_of_not_ge hnotle)
    have hgeR : (k : ℝ) + 1 ≤ (B.card : ℝ) := by exact_mod_cast hge
    have hlt := Nat.lt_floor_add_one ((1 / 4 : ℝ) * LL_n / L_n * s)
    linarith

end Erdos806
