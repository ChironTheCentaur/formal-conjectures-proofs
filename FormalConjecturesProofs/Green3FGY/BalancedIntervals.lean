module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Franchi, W. T. Gowers, Fredy Yip,
   "Product-free subsets of $(0,1)$", arXiv:2607.06073v1, https://arxiv.org/abs/2607.06073v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import FormalConjecturesProofs.Green3FGY.Discrepancy

import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.Order.Compact

/-!
# Balanced Intervals, Canonical Interval Decompositions, and Sumset Bounds

Canonical disjoint closed-interval decompositions of finite closed-interval unions on `ℝ`,
structural properties of left-balanced, right-balanced, and balanced intervals, maximal balanced
partitions, balanced-interval intersection and sumset identities, and the key one-sided sumset
measure bounds, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_06073.intervalCount`,
  `Papers.arxiv_2607_06073.exists_canonical_intervals`,
  `Papers.arxiv_2607_06073.sdiff_Icc_intervalCount_lt`.
* `Papers.arxiv_2607_06073.IsLeftBalanced.union`,
  `Papers.arxiv_2607_06073.IsBalanced.union`,
  `Papers.arxiv_2607_06073.disjoint_of_isMaxLeftBalanced`,
  `Papers.arxiv_2607_06073.disjoint_of_isMaxBalanced`.
* `Papers.arxiv_2607_06073.exists_maxLeftBalanced_partition`,
  `Papers.arxiv_2607_06073.exists_maxBalanced_partition`.
* `Papers.arxiv_2607_06073.exists_mem_inter_of_isBalanced_eq`,
  `Papers.arxiv_2607_06073.inter_Icc_add_inter_Icc_eq_of_isBalanced_eq`,
  `Papers.arxiv_2607_06073.exists_maxBalanced_partition_of_isMaxLeftBalanced`.
* `Papers.arxiv_2607_06073.Icc_subset_sub_of_isRightBalanced_isLeftBalanced`,
  `Papers.arxiv_2607_06073.Icc_subset_add_of_isLeftBalanced`,
  `Papers.arxiv_2607_06073.Icc_subset_add_of_isRightBalanced`,
  `Papers.arxiv_2607_06073.two_mul_volume_real_le_add_inter_of_isLeftBalanced`,
  `Papers.arxiv_2607_06073.two_mul_volume_real_le_add_inter_of_isRightBalanced`.

## Source correspondence

`product_set_arxiv.tex` (`arXiv:2607.06073`):
* Subinterval characterization and strict positivity of balanced intervals (`lines 435–437`):
  `IsBalanced.intervalDiscrepancy_subinterval_le`, `isBalanced_of_isMax_intervalDiscrepancy`,
  `IsBalanced.discrepancy_pos_of_lt`.
* Lemma `\label{union left balanced}` (`lines 439–448`): `IsLeftBalanced.union`.
* Corollary `\label{balanced intervals}` (`lines 452–461`):
  `disjoint_of_isMaxLeftBalanced`, `IsBalanced.union`, `disjoint_of_isMaxBalanced`.
* Lemma `\label{intersect balanced}` (`lines 463–475`): `exists_mem_inter_of_isBalanced_eq`.
* Corollary `\label{add balanced}` (`lines 477–484`):
  `inter_Icc_add_inter_Icc_eq_of_isBalanced_eq`,
  `inter_Icc_sub_inter_Icc_eq_of_isBalanced_eq`.
* Lemma `\label{partition}` (`lines 486–506`):
  `exists_maxBalanced_partition_of_isMaxLeftBalanced`.
* Lemma `\label{main step}` (`lines 508–544`):
  `Icc_subset_sub_of_isRightBalanced_isLeftBalanced`.
* Corollary `\label{main step sums}` (`lines 546–555`):
  `Icc_subset_add_of_isLeftBalanced`, `Icc_subset_add_of_isRightBalanced`.
* Corollary `\label{key bound}` (`lines 565–592`):
  `two_mul_volume_real_le_add_inter_of_isLeftBalanced`,
  `two_mul_volume_real_le_add_inter_of_isRightBalanced`.
-/

public section

open MeasureTheory Set
open scoped ENNReal Pointwise

namespace Papers.arxiv_2607_06073

/-! ### Canonical disjoint closed-interval decompositions and component count -/

private lemma Icc_union_Icc_of_inter_nonempty {a b c d : ℝ}
    (hne : (Icc a b ∩ Icc c d).Nonempty) :
    Icc a b ∪ Icc c d = Icc (min a c) (max b d) := by
  obtain ⟨z, ⟨haz, hzb⟩, ⟨hcz, hzd⟩⟩ := hne
  ext x; simp only [mem_union, mem_Icc, min_le_iff, le_max_iff]
  refine ⟨fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨Or.inl h1, Or.inl h2⟩)
    (fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, Or.inr h2⟩), fun ⟨h1, h2⟩ ↦ ?_⟩
  by_cases hxb : x ≤ b
  · rcases h1 with hax | hcx
    · exact Or.inl ⟨hax, hxb⟩
    · exact (le_or_gt x d).elim (fun hxd ↦ Or.inr ⟨hcx, hxd⟩) (fun _ ↦ Or.inl ⟨by linarith, hxb⟩)
  · rw [not_le] at hxb
    exact h2.elim (fun hxb' ↦ absurd hxb' hxb.not_ge) (fun hxd ↦ Or.inr ⟨by linarith, hxd⟩)

private lemma exists_disjoint_finset_intervals {A : Set ℝ} (hA : IsFiniteClosedIntervalUnion A) :
    ∃ T : Finset (ℝ × ℝ), (∀ p ∈ T, p.1 ≤ p.2) ∧
      (T : Set (ℝ × ℝ)).PairwiseDisjoint (fun p ↦ Icc p.1 p.2) ∧
      A = ⋃ p ∈ T, Icc p.1 p.2 := by
  classical
  obtain ⟨S₀, hS₀, hAS₀⟩ := isFiniteClosedIntervalUnion_iff.mp hA
  suffices ∀ n : ℕ, ∀ S : Finset (ℝ × ℝ), S.card = n → (∀ p ∈ S, p.1 ≤ p.2) →
      ∃ T : Finset (ℝ × ℝ), (∀ p ∈ T, p.1 ≤ p.2) ∧
        (T : Set (ℝ × ℝ)).PairwiseDisjoint (fun p ↦ Icc p.1 p.2) ∧
        (⋃ p ∈ T, Icc p.1 p.2) = ⋃ p ∈ S, Icc p.1 p.2 by
    obtain ⟨T, hT1, hT2, hTU⟩ := this S₀.card S₀ rfl hS₀
    exact ⟨T, hT1, hT2, hAS₀.trans hTU.symm⟩
  intro n; induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S hcard hS
    by_cases hpd : (S : Set (ℝ × ℝ)).PairwiseDisjoint (fun p ↦ Icc p.1 p.2)
    · exact ⟨S, hS, hpd, rfl⟩
    · simp only [Set.PairwiseDisjoint, Set.Pairwise, Finset.mem_coe, not_forall] at hpd
      obtain ⟨p, hp, q, hq, hpq, hndisj⟩ := hpd
      rw [Set.not_disjoint_iff_nonempty_inter] at hndisj
      let r : ℝ × ℝ := (min p.1 q.1, max p.2 q.2)
      let S' : Finset (ℝ × ℝ) := insert r ((S.erase p).erase q)
      have hq_er : q ∈ S.erase p := Finset.mem_erase.mpr ⟨hpq.symm, hq⟩
      have he1 := Finset.card_erase_of_mem hq_er
      have he2 := Finset.card_erase_of_mem hp
      have h1 : 1 ≤ S.card := Finset.card_pos.mpr ⟨p, hp⟩
      have h2 : 1 ≤ (S.erase p).card := Finset.card_pos.mpr ⟨q, hq_er⟩
      have hcard_lt : S'.card < n := by
        have hle := Finset.card_insert_le r ((S.erase p).erase q); dsimp only [S']; omega
      have hS' : ∀ u ∈ S', u.1 ≤ u.2 := fun u hu ↦ (Finset.mem_insert.mp hu).elim
        (fun h ↦ h ▸ (min_le_left _ _).trans ((hS p hp).trans (le_max_left _ _)))
        (fun hu' ↦ hS u (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu')))
      have huni : (⋃ u ∈ S', Icc u.1 u.2) = ⋃ u ∈ S, Icc u.1 u.2 := by
        have hru := Icc_union_Icc_of_inter_nonempty hndisj
        ext x; simp only [mem_iUnion, S', Finset.mem_insert, Finset.mem_erase]
        refine ⟨?_, fun ⟨u, huS, hxu⟩ ↦ ?_⟩
        · rintro ⟨u, rfl | ⟨_, _, huS⟩, hxu⟩
          · exact (hru.symm ▸ hxu).elim (⟨p, hp, ·⟩) (⟨q, hq, ·⟩)
          · exact ⟨u, huS, hxu⟩
        · by_cases hup : u = p
          · exact ⟨r, Or.inl rfl, hru ▸ Or.inl (hup ▸ hxu)⟩
          · by_cases huq : u = q
            · exact ⟨r, Or.inl rfl, hru ▸ Or.inr (huq ▸ hxu)⟩
            · exact ⟨u, Or.inr ⟨huq, hup, huS⟩, hxu⟩
      obtain ⟨T, hT1, hT2, hTU⟩ := ih S'.card hcard_lt S' rfl hS'
      exact ⟨T, hT1, hT2, hTU.trans huni⟩

private lemma exists_ordered_intervals_of_disjoint_finset (T : Finset (ℝ × ℝ))
    (hT : ∀ p ∈ T, p.1 ≤ p.2)
    (hpd : (T : Set (ℝ × ℝ)).PairwiseDisjoint (fun p ↦ Icc p.1 p.2)) :
    ∃ x y : Fin T.card → ℝ, (∀ i, (x i, y i) ∈ T) ∧ (∀ i, x i ≤ y i) ∧
      (∀ i j, i < j → y i < x j) ∧ (⋃ p ∈ T, Icc p.1 p.2) = ⋃ i, Icc (x i) (y i) := by
  classical
  have hinj : Set.InjOn Prod.fst (T : Set (ℝ × ℝ)) := fun p hp q hq heq ↦ by
    by_contra hpq
    exact Set.disjoint_left.mp (hpd hp hq hpq) ⟨le_rfl, hT p hp⟩
      ⟨heq.symm.le, heq.le.trans (hT q hq)⟩
  let F : Finset ℝ := T.image Prod.fst
  let e : Fin T.card ≃o F := F.orderIsoOfFin (Finset.card_image_of_injOn hinj)
  have hex : ∀ i : Fin T.card, ∃ p ∈ T, p.1 = (e i : ℝ) := fun i ↦ Finset.mem_image.mp (e i).2
  let pOf : Fin T.card → ℝ × ℝ := fun i ↦ (hex i).choose
  have hpOf_mem : ∀ i, pOf i ∈ T := fun i ↦ (hex i).choose_spec.1
  have hpOf_fst : ∀ i, (pOf i).1 = (e i : ℝ) := fun i ↦ (hex i).choose_spec.2
  refine ⟨fun i ↦ (pOf i).1, fun i ↦ (pOf i).2, fun i ↦ by simpa using hpOf_mem i,
    fun i ↦ hT _ (hpOf_mem i), fun i j hij ↦ ?_, ?_⟩
  · have hlt_fst : (pOf i).1 < (pOf j).1 := by rw [hpOf_fst, hpOf_fst]; exact e.strictMono hij
    by_contra hle
    exact Set.disjoint_left.mp
      (hpd (hpOf_mem i) (hpOf_mem j) fun h ↦ hlt_fst.ne (congrArg Prod.fst h))
      ⟨hlt_fst.le, not_lt.mp hle⟩ ⟨le_rfl, hT _ (hpOf_mem j)⟩
  · ext z; simp only [mem_iUnion]
    refine ⟨fun ⟨p, hp, hzp⟩ ↦ ?_, fun ⟨i, hzi⟩ ↦ ⟨pOf i, hpOf_mem i, hzi⟩⟩
    let i : Fin T.card := e.symm ⟨p.1, Finset.mem_image_of_mem Prod.fst hp⟩
    have heq : pOf i = p := hinj (hpOf_mem i) hp (by rw [hpOf_fst]; simp [i])
    exact ⟨i, heq.symm ▸ hzp⟩

/-- Number of connected closed-interval components $n(A)$ of a finite closed-interval union
`A : Set ℝ`. -/
noncomputable def intervalCount (A : Set ℝ) : ℕ :=
  sInf {n : ℕ | ∃ x y : Fin n → ℝ, (∀ i, x i ≤ y i) ∧ (∀ i j, i < j → y i < x j) ∧
    A = ⋃ i, Icc (x i) (y i)}

lemma intervalCount_def (A : Set ℝ) :
    intervalCount A = sInf {n : ℕ | ∃ x y : Fin n → ℝ, (∀ i, x i ≤ y i) ∧
      (∀ i j, i < j → y i < x j) ∧ A = ⋃ i, Icc (x i) (y i)} := by
  rfl

/-- Every `IsFiniteClosedIntervalUnion` admits a strictly ordered disjoint closed-interval
decomposition into `intervalCount A` components. -/
theorem exists_canonical_intervals {A : Set ℝ} (hA : IsFiniteClosedIntervalUnion A) :
    ∃ x y : Fin (intervalCount A) → ℝ, (∀ i, x i ≤ y i) ∧ (∀ i j, i < j → y i < x j) ∧
      A = ⋃ i, Icc (x i) (y i) := by
  obtain ⟨T, hT, hpd, hAT⟩ := exists_disjoint_finset_intervals hA
  obtain ⟨x₀, y₀, _, hx₀y₀, hord₀, hU₀⟩ := exists_ordered_intervals_of_disjoint_finset T hT hpd
  rw [intervalCount_def]
  exact Nat.sInf_mem (s := {n : ℕ | ∃ x y : Fin n → ℝ, (∀ i, x i ≤ y i) ∧
    (∀ i j, i < j → y i < x j) ∧ A = ⋃ i, Icc (x i) (y i)})
    ⟨T.card, x₀, y₀, hx₀y₀, hord₀, hAT.trans hU₀⟩

lemma intervalCount_le_of_decomposition {A : Set ℝ} {n : ℕ} {x y : Fin n → ℝ}
    (hxy : ∀ i, x i ≤ y i) (hord : ∀ i j, i < j → y i < x j)
    (hA : A = ⋃ i, Icc (x i) (y i)) :
    intervalCount A ≤ n := by
  rw [intervalCount_def]
  exact Nat.sInf_le ⟨x, y, hxy, hord, hA⟩

@[simp]
lemma intervalCount_empty : intervalCount ∅ = 0 := by
  rw [← Nat.le_zero]
  exact intervalCount_le_of_decomposition (n := 0) (x := Fin.elim0) (y := Fin.elim0)
    (fun i ↦ i.elim0) (fun i ↦ i.elim0) (by simp)

lemma intervalCount_pos_of_nonempty {A : Set ℝ} (hA : IsFiniteClosedIntervalUnion A)
    (hne : A.Nonempty) : 0 < intervalCount A := by
  obtain ⟨x, y, _, _, hAU⟩ := exists_canonical_intervals hA
  by_contra h0
  obtain ⟨z, hz⟩ := hne; rw [hAU] at hz; obtain ⟨i, _⟩ := mem_iUnion.mp hz
  exact Fin.elim0 (Nat.eq_zero_of_not_pos h0 ▸ i)

theorem intervalCount_eq_one_iff {A : Set ℝ} (hA : IsFiniteClosedIntervalUnion A) :
    intervalCount A = 1 ↔ ∃ a b : ℝ, a ≤ b ∧ A = Icc a b := by
  constructor
  · intro h1
    obtain ⟨x, y, hxy, _, hAU⟩ := exists_canonical_intervals hA
    let i₀ : Fin (intervalCount A) := ⟨0, by omega⟩
    refine ⟨x i₀, y i₀, hxy i₀, ?_⟩
    rw [hAU]; ext z; simp only [mem_iUnion]
    exact ⟨fun ⟨i, hz⟩ ↦ (Fin.ext (by omega) : i = i₀) ▸ hz, fun hz ↦ ⟨i₀, hz⟩⟩
  · rintro ⟨a, b, hab, rfl⟩
    have hle := intervalCount_le_of_decomposition (A := Icc a b) (n := 1)
      (x := fun _ ↦ a) (y := fun _ ↦ b)
      (fun _ ↦ hab) (fun i j hij ↦ absurd hij (by omega)) (by ext z; simp)
    have hpos := intervalCount_pos_of_nonempty hA ⟨a, le_rfl, hab⟩
    omega

/-- Intersecting a finite closed-interval union with `[c, d]` does not increase `intervalCount`. -/
lemma intervalCount_inter_Icc_le {A : Set ℝ} (hA : IsFiniteClosedIntervalUnion A) (c d : ℝ) :
    intervalCount (A ∩ Icc c d) ≤ intervalCount A := by
  classical
  obtain ⟨x, y, hxy, hord, hAU⟩ := exists_canonical_intervals hA
  let S : Finset (Fin (intervalCount A)) :=
    Finset.univ.filter fun i ↦ max (x i) c ≤ min (y i) d
  let e : Fin S.card ≃o S := S.orderIsoOfFin rfl
  refine (intervalCount_le_of_decomposition
    (x := fun k ↦ max (x (e k).1) c) (y := fun k ↦ min (y (e k).1) d)
    (fun k ↦ (Finset.mem_filter.mp (e k).2).2)
    (fun k₁ k₂ hk ↦ (min_le_left _ _).trans_lt ((hord _ _ (e.strictMono hk)).trans_le
      (le_max_left _ _))) ?_).trans ((Finset.card_le_univ S).trans_eq (Fintype.card_fin _))
  ext z; simp only [hAU, mem_inter_iff, mem_iUnion, mem_Icc]
  exact ⟨fun ⟨⟨i, hxi, hyi⟩, hcz, hzd⟩ ↦
      ⟨e.symm ⟨i, Finset.mem_filter.mpr
        ⟨Finset.mem_univ i, (max_le hxi hcz).trans (le_min hyi hzd)⟩⟩,
        by simp [max_le hxi hcz, le_min hyi hzd]⟩,
    fun ⟨k, h1, h2⟩ ↦ ⟨⟨(e k).1, (le_max_left _ _).trans h1, h2.trans (min_le_left _ _)⟩,
      (le_max_right _ _).trans h1, h2.trans (min_le_right _ _)⟩⟩

/-- If `A` is a finite union of closed intervals with `posDiscrepancy A = 0`, then `|A| = 0`. -/
lemma volume_eq_zero_of_posDiscrepancy_eq_zero {A : Set ℝ} (hA : IsFiniteClosedIntervalUnion A)
    (hd : posDiscrepancy A = 0) : volume.real A = 0 := by
  obtain ⟨x, y, hxy, _, hAU⟩ := exists_canonical_intervals hA
  have heq : ∀ i, x i = y i := fun i ↦ by
    have hinter : A ∩ Icc (x i) (y i) = Icc (x i) (y i) :=
      inter_eq_right.mpr (hAU ▸ subset_iUnion (fun j ↦ Icc (x j) (y j)) i)
    have hdisc : intervalDiscrepancy A (x i) (y i) = y i - x i := by
      rw [intervalDiscrepancy_def, hinter, Real.volume_real_Icc_of_le (hxy i)]; ring
    linarith [intervalDiscrepancy_le_posDiscrepancy hA.volume_ne_top (hxy i), hxy i]
  have hnull : volume A = 0 := by
    rw [hAU]; exact measure_iUnion_null fun i ↦ by rw [heq i, Icc_self]; exact measure_singleton _
  simp [measureReal_def, hnull]

/-- Removing a closed interval `[a, b]` that absorbs every intersecting closed subinterval of `A`
and meets `A` yields a finite closed-interval union with strictly smaller `intervalCount`. -/
theorem sdiff_Icc_intervalCount_lt {A : Set ℝ} (hA : IsFiniteClosedIntervalUnion A) {a b : ℝ}
    (hab : ∀ x₀ y₀ : ℝ, x₀ ≤ y₀ → Icc x₀ y₀ ⊆ A → (Icc x₀ y₀ ∩ Icc a b).Nonempty →
      Icc x₀ y₀ ⊆ Icc a b)
    (hne : (A ∩ Icc a b).Nonempty) :
    IsFiniteClosedIntervalUnion (A \ Icc a b) ∧
      intervalCount (A \ Icc a b) < intervalCount A := by
  classical
  obtain ⟨x, y, hxy, hord, hAU⟩ := exists_canonical_intervals hA
  let S : Finset (Fin (intervalCount A)) :=
    Finset.univ.filter fun i ↦ Disjoint (Icc (x i) (y i)) (Icc a b)
  obtain ⟨z₀, hz₀A, hz₀I⟩ := hne; rw [hAU] at hz₀A; obtain ⟨i₀, hzi₀⟩ := mem_iUnion.mp hz₀A
  have hi₀_not : i₀ ∉ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Set.not_disjoint_iff.mpr ⟨z₀, hzi₀, hz₀I⟩
  have hcard_lt : S.card < intervalCount A := by
    simpa using Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ S, fun h ↦ hi₀_not (h.symm ▸ Finset.mem_univ i₀)⟩)
  let e : Fin S.card ≃o S := S.orderIsoOfFin rfl
  have hsdiff_eq : A \ Icc a b = ⋃ k : Fin S.card, Icc (x (e k).1) (y (e k).1) := by
    ext z; simp only [mem_sdiff, hAU, mem_iUnion]
    refine ⟨fun ⟨⟨i, hzi⟩, hznot⟩ ↦ ?_, fun ⟨k, hzk⟩ ↦
      ⟨⟨(e k).1, hzk⟩, Set.disjoint_left.mp (Finset.mem_filter.mp (e k).2).2 hzk⟩⟩
    have hi_disj : Disjoint (Icc (x i) (y i)) (Icc a b) := by
      by_contra hnd; rw [Set.not_disjoint_iff_nonempty_inter] at hnd
      exact hznot (hab _ _ (hxy i) (hAU ▸ subset_iUnion (fun j ↦ Icc (x j) (y j)) i) hnd hzi)
    exact ⟨e.symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_disj⟩⟩, by simp [hzi]⟩
  refine ⟨isFiniteClosedIntervalUnion_iff.mpr
    ⟨Finset.univ.image fun k : Fin S.card ↦ (x (e k).1, y (e k).1), fun p hp ↦ ?_,
      by rw [hsdiff_eq]; ext z; simp⟩,
    (intervalCount_le_of_decomposition (fun k ↦ hxy (e k).1)
      (fun _ _ hk ↦ hord _ _ (e.strictMono hk)) hsdiff_eq).trans_lt hcard_lt⟩
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hp; exact hxy (e k).1

/-! ### Symmetry, subinterval maximality, and strict positivity of balanced intervals -/

lemma IsLeftBalanced.neg {A : Set ℝ} {a b : ℝ} (h : IsLeftBalanced A a b) :
    IsRightBalanced (-A) (-b) (-a) := by
  obtain ⟨hab, ha, hc⟩ := isLeftBalanced_iff.mp h
  refine isRightBalanced_iff.mpr ⟨by linarith, by simpa using ha, fun c hcI ↦ ?_⟩
  rw [intervalDiscrepancy_neg, neg_neg]
  exact hc (-c) ⟨by linarith [hcI.2], by linarith [hcI.1]⟩

lemma IsRightBalanced.neg {A : Set ℝ} {a b : ℝ} (h : IsRightBalanced A a b) :
    IsLeftBalanced (-A) (-b) (-a) := by
  obtain ⟨hab, hb, hc⟩ := isRightBalanced_iff.mp h
  refine isLeftBalanced_iff.mpr ⟨by linarith, by simpa using hb, fun c hcI ↦ ?_⟩
  rw [intervalDiscrepancy_neg, neg_neg]
  exact hc (-c) ⟨by linarith [hcI.2], by linarith [hcI.1]⟩

lemma IsBalanced.neg {A : Set ℝ} {a b : ℝ} (h : IsBalanced A a b) :
    IsBalanced (-A) (-b) (-a) :=
  isBalanced_iff.mpr ⟨(isBalanced_iff.mp h).2.neg, (isBalanced_iff.mp h).1.neg⟩

lemma IsLeftBalanced.vadd {A : Set ℝ} {a b : ℝ} (h : IsLeftBalanced A a b) (x : ℝ) :
    IsLeftBalanced (x +ᵥ A) (x + a) (x + b) := by
  obtain ⟨hab, ha, hc⟩ := isLeftBalanced_iff.mp h
  refine isLeftBalanced_iff.mpr ⟨by linarith, ⟨a, ha, rfl⟩, fun c hcI ↦ ?_⟩
  rw [intervalDiscrepancy_vadd, show x + a - x = a by ring]
  exact hc (c - x) ⟨by linarith [hcI.1], by linarith [hcI.2]⟩

lemma IsRightBalanced.vadd {A : Set ℝ} {a b : ℝ} (h : IsRightBalanced A a b) (x : ℝ) :
    IsRightBalanced (x +ᵥ A) (x + a) (x + b) := by
  obtain ⟨hab, hb, hc⟩ := isRightBalanced_iff.mp h
  refine isRightBalanced_iff.mpr ⟨by linarith, ⟨b, hb, rfl⟩, fun c hcI ↦ ?_⟩
  rw [intervalDiscrepancy_vadd, show x + b - x = b by ring]
  exact hc (c - x) ⟨by linarith [hcI.1], by linarith [hcI.2]⟩

lemma IsBalanced.vadd {A : Set ℝ} {a b : ℝ} (h : IsBalanced A a b) (x : ℝ) :
    IsBalanced (x +ᵥ A) (x + a) (x + b) :=
  isBalanced_iff.mpr ⟨(isBalanced_iff.mp h).1.vadd x, (isBalanced_iff.mp h).2.vadd x⟩

lemma IsMaxBalanced.neg {A : Set ℝ} {a b : ℝ} (h : IsMaxBalanced A a b) :
    IsMaxBalanced (-A) (-b) (-a) := by
  obtain ⟨hbal, hmax⟩ := isMaxBalanced_iff.mp h
  refine isMaxBalanced_iff.mpr ⟨hbal.neg, fun c d hcd hsub ↦ ?_⟩
  have hsub' : Icc a b ⊆ Icc (-d) (-c) := fun z ⟨haz, hzb⟩ ↦
    ⟨by linarith [(hsub ⟨by linarith, by linarith⟩ : -z ∈ Icc c d).2],
      by linarith [(hsub ⟨by linarith, by linarith⟩ : -z ∈ Icc c d).1]⟩
  obtain ⟨h1, h2⟩ := hmax (-d) (-c) (by simpa using hcd.neg) hsub'
  exact ⟨by linarith, by linarith⟩

lemma IsLeftBalanced.discrepancy_nonneg {A : Set ℝ} {a b : ℝ} (h : IsLeftBalanced A a b) :
    0 ≤ intervalDiscrepancy A a b :=
  (isLeftBalanced_iff.mp h).2.2 b ⟨(isLeftBalanced_iff.mp h).1, le_rfl⟩

lemma IsRightBalanced.discrepancy_nonneg {A : Set ℝ} {a b : ℝ} (h : IsRightBalanced A a b) :
    0 ≤ intervalDiscrepancy A a b :=
  (isRightBalanced_iff.mp h).2.2 a ⟨le_rfl, (isRightBalanced_iff.mp h).1⟩

lemma IsBalanced.discrepancy_nonneg {A : Set ℝ} {a b : ℝ} (h : IsBalanced A a b) :
    0 ≤ intervalDiscrepancy A a b :=
  (isBalanced_iff.mp h).1.discrepancy_nonneg

/-- Every subinterval `[p, q] ⊆ [a, b]` (`p ≤ q`) of a balanced interval `[a, b]` has discrepancy
at most `intervalDiscrepancy A a b`. -/
theorem IsBalanced.intervalDiscrepancy_subinterval_le {A : Set ℝ} {a b : ℝ}
    (h : IsBalanced A a b) {p q : ℝ} (hap : a ≤ p) (hpq : p ≤ q) (hqb : q ≤ b) :
    intervalDiscrepancy A p q ≤ intervalDiscrepancy A a b := by
  obtain ⟨hl, hr⟩ := isBalanced_iff.mp h
  linarith [(isLeftBalanced_iff.mp hl).2.2 p ⟨hap, hpq.trans hqb⟩,
    (isRightBalanced_iff.mp hr).2.2 q ⟨hap.trans hpq, hqb⟩,
    intervalDiscrepancy_add A hap (hpq.trans hqb), intervalDiscrepancy_add A hpq hqb]

/-- If `a ≤ b`, `a, b ∈ A`, and `intervalDiscrepancy A p q ≤ intervalDiscrepancy A a b` for all
subintervals `[p, q] ⊆ [a, b]`, then `[a, b]` is balanced with respect to `A`. -/
theorem isBalanced_of_forall_subinterval_le {A : Set ℝ} {a b : ℝ} (hab : a ≤ b)
    (ha : a ∈ A) (hb : b ∈ A)
    (hmax : ∀ p q : ℝ, a ≤ p → p ≤ q → q ≤ b →
      intervalDiscrepancy A p q ≤ intervalDiscrepancy A a b) :
    IsBalanced A a b :=
  isBalanced_iff.mpr
    ⟨isLeftBalanced_iff.mpr ⟨hab, ha, fun c ⟨hac, hcb⟩ ↦
        by linarith [intervalDiscrepancy_add A hac hcb, hmax c b hac hcb le_rfl]⟩,
     isRightBalanced_iff.mpr ⟨hab, hb, fun c ⟨hac, hcb⟩ ↦
        by linarith [intervalDiscrepancy_add A hac hcb, hmax a c le_rfl hac hcb]⟩⟩

/-- Any `[a, b]` (`a ≤ b`, `a, b ∈ A`) attaining `posDiscrepancy A` is balanced. -/
theorem isBalanced_of_isMax_intervalDiscrepancy {A : Set ℝ} (hAfin : volume A ≠ ⊤) {a b : ℝ}
    (hab : a ≤ b) (ha : a ∈ A) (hb : b ∈ A)
    (hmax : intervalDiscrepancy A a b = posDiscrepancy A) :
    IsBalanced A a b :=
  isBalanced_of_forall_subinterval_le hab ha hb fun _ _ _ hpq _ ↦
    (intervalDiscrepancy_le_posDiscrepancy hAfin hpq).trans_eq hmax.symm

private lemma exists_expand_left_discrepancy_of_inter_Icc_empty {S : Set ℝ} (hSc : IsClosed S)
    {p u v : ℝ} (hpu : p < u) (huv : u ≤ v) (hem : S ∩ Icc u v = ∅) :
    ∃ ε : ℝ, 0 < ε ∧ p ≤ u - ε ∧ intervalDiscrepancy S (u - ε) v = -(v - u + ε) := by
  have hu_not : u ∉ S := fun hu ↦ notMem_empty u (hem ▸ ⟨hu, le_rfl, huv⟩)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hSc.isOpen_compl u hu_not
  let ε := min (δ / 2) ((u - p) / 2)
  have hε : 0 < ε := by positivity
  have hε1 : ε ≤ δ / 2 := min_le_left _ _
  have hε2 : ε ≤ (u - p) / 2 := min_le_right _ _
  have hem' : S ∩ Icc (u - ε) v = ∅ := by
    ext z; simp only [mem_inter_iff, mem_Icc, mem_empty_iff_false, iff_false, not_and]
    intro hzS hz1 hz2
    rcases lt_or_ge z u with hlt | hge
    · refine hball ?_ hzS
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]
      linarith
    · exact notMem_empty z (hem ▸ ⟨hzS, hge, hz2⟩)
  refine ⟨ε, hε, by linarith, ?_⟩
  rw [intervalDiscrepancy_def, hem']; simp; ring

private lemma exists_expand_right_discrepancy_of_inter_Icc_empty {S : Set ℝ} (hSc : IsClosed S)
    {u v q : ℝ} (huv : u ≤ v) (hvq : v < q) (hem : S ∩ Icc u v = ∅) :
    ∃ ε : ℝ, 0 < ε ∧ v + ε ≤ q ∧ intervalDiscrepancy S u (v + ε) = -(v - u + ε) := by
  have hem_neg : (-S) ∩ Icc (-v) (-u) = ∅ := by
    ext z; simp only [mem_inter_iff, mem_neg, mem_Icc, mem_empty_iff_false, iff_false, not_and]
    exact fun hzS h1 h2 ↦ notMem_empty (-z) (hem ▸ ⟨hzS, by linarith, by linarith⟩)
  obtain ⟨ε, hε, hle, hdisc⟩ := exists_expand_left_discrepancy_of_inter_Icc_empty hSc.neg
    (by linarith : -q < -v) (by linarith : -v ≤ -u) hem_neg
  refine ⟨ε, hε, by linarith, ?_⟩
  rw [intervalDiscrepancy_neg, neg_neg, show -(-v - ε) = v + ε by ring] at hdisc
  linarith

/-- If `A` is closed and `[a, b] ⊆ [u, v]` (`a < b`) attains `posDiscrepancy (A ∩ Icc u v)`, then
`a ∈ A`, `b ∈ A`, and `[a, b]` is balanced with respect to `A`. -/
theorem mem_and_isBalanced_of_isClosed_max_on_Icc {A : Set ℝ} (hAc : IsClosed A)
    {a b u v : ℝ} (hab : a < b) (hsub : Icc a b ⊆ Icc u v)
    (hmax : intervalDiscrepancy A a b = posDiscrepancy (A ∩ Icc u v)) :
    a ∈ A ∧ b ∈ A ∧ IsBalanced A a b := by
  have hfin : volume (A ∩ Icc u v) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp : volume (Icc u v) ≠ ⊤) (measure_mono inter_subset_right)
  have hsub_le : ∀ p q : ℝ, a ≤ p → p ≤ q → q ≤ b →
      intervalDiscrepancy A p q ≤ intervalDiscrepancy A a b := fun p q hap hpq hqb ↦ by
    have hinter : A ∩ Icc p q = (A ∩ Icc u v) ∩ Icc p q := by
      ext z; exact ⟨fun ⟨hzA, h1, h2⟩ ↦ ⟨⟨hzA, hsub ⟨hap.trans h1, h2.trans hqb⟩⟩, h1, h2⟩,
        fun ⟨⟨hzA, _⟩, h1, h2⟩ ↦ ⟨hzA, h1, h2⟩⟩
    exact ((by simp only [intervalDiscrepancy_def, hinter] :
      intervalDiscrepancy A p q = intervalDiscrepancy (A ∩ Icc u v) p q).trans_le
        (intervalDiscrepancy_le_posDiscrepancy hfin hpq)).trans_eq hmax.symm
  have ha : a ∈ A := by
    by_contra ha_not
    have hem : A ∩ Icc a a = ∅ := by
      ext z; simp only [Icc_self, mem_inter_iff, mem_singleton_iff, mem_empty_iff_false,
        iff_false, not_and]; rintro hzA rfl; exact ha_not hzA
    obtain ⟨ε, hε, haε, hdisc⟩ :=
      exists_expand_right_discrepancy_of_inter_Icc_empty hAc le_rfl hab hem
    linarith [intervalDiscrepancy_add A (by linarith : a ≤ a + ε) haε,
      hsub_le (a + ε) b (by linarith) haε le_rfl]
  have hb : b ∈ A := by
    by_contra hb_not
    have hem : A ∩ Icc b b = ∅ := by
      ext z; simp only [Icc_self, mem_inter_iff, mem_singleton_iff, mem_empty_iff_false,
        iff_false, not_and]; rintro hzA rfl; exact hb_not hzA
    obtain ⟨ε, hε, haε, hdisc⟩ :=
      exists_expand_left_discrepancy_of_inter_Icc_empty hAc hab le_rfl hem
    linarith [intervalDiscrepancy_add A haε (by linarith : b - ε ≤ b),
      hsub_le a (b - ε) le_rfl haε (by linarith)]
  exact ⟨ha, hb, isBalanced_of_forall_subinterval_le hab.le ha hb hsub_le⟩

/-- Any closed interval `[x₀, y₀] ⊆ A` (`x₀ ≤ y₀`) is balanced with discrepancy `y₀ - x₀`. -/
lemma isBalanced_of_Icc_subset {A : Set ℝ} {x₀ y₀ : ℝ} (hxy : x₀ ≤ y₀) (hsub : Icc x₀ y₀ ⊆ A) :
    IsBalanced A x₀ y₀ ∧ intervalDiscrepancy A x₀ y₀ = y₀ - x₀ := by
  have hdisc_sub : ∀ p q : ℝ, x₀ ≤ p → p ≤ q → q ≤ y₀ → intervalDiscrepancy A p q = q - p :=
    fun p q hxp hpq hqy ↦ by
      rw [intervalDiscrepancy_def, inter_eq_right.mpr ((Icc_subset_Icc hxp hqy).trans hsub),
        Real.volume_real_Icc_of_le hpq]; ring
  exact ⟨isBalanced_iff.mpr ⟨isLeftBalanced_iff.mpr ⟨hxy, hsub ⟨le_rfl, hxy⟩, fun c ⟨hxc, hcy⟩ ↦
      by linarith [hdisc_sub x₀ c le_rfl hxc hcy]⟩,
    isRightBalanced_iff.mpr ⟨hxy, hsub ⟨hxy, le_rfl⟩, fun c ⟨hxc, hcy⟩ ↦
      by linarith [hdisc_sub c y₀ hxc hcy le_rfl]⟩⟩,
    hdisc_sub x₀ y₀ le_rfl hxy le_rfl⟩

/-- If `A` is a finite union of closed intervals and `[a, b]` is balanced with `a < b`, then
`0 < intervalDiscrepancy A a b`. -/
theorem IsBalanced.discrepancy_pos_of_lt {A : Set ℝ} (hA : IsFiniteClosedIntervalUnion A)
    {a b : ℝ} (hbal : IsBalanced A a b) (hab : a < b) :
    0 < intervalDiscrepancy A a b := by
  obtain ⟨hl, hr⟩ := isBalanced_iff.mp hbal
  obtain ⟨_, haA, hlc⟩ := isLeftBalanced_iff.mp hl
  obtain ⟨_, _, hrc⟩ := isRightBalanced_iff.mp hr
  obtain ⟨x, y, hxy, hord, hAU⟩ := exists_canonical_intervals hA
  rw [hAU] at haA; obtain ⟨i, hai⟩ := mem_iUnion.mp haA
  have hay : a < y i := by
    rcases lt_or_eq_of_le hai.2 with hlt | heq
    · exact hlt
    · exfalso
      have hgap : ∃ ε : ℝ, 0 < ε ∧ a + ε ≤ b ∧ A ∩ Ioc a (a + ε) = ∅ := by
        by_cases hi1 : (i : ℕ) + 1 < intervalCount A
        · let i' : Fin (intervalCount A) := ⟨(i : ℕ) + 1, hi1⟩
          have hyx : y i < x i' := hord i i' (Fin.lt_def.mpr (Nat.lt_succ_self _))
          let ε := min (b - a) ((x i' - a) / 2)
          have hε1 : ε ≤ b - a := min_le_left _ _
          have hε2 : ε ≤ (x i' - a) / 2 := min_le_right _ _
          refine ⟨ε, lt_min (by linarith) (by linarith), by linarith, ?_⟩
          ext z; simp only [hAU, mem_inter_iff, mem_iUnion, mem_Icc, mem_Ioc, mem_empty_iff_false,
            iff_false, not_and]
          rintro ⟨k, hxk, hyk⟩ haz hza
          rcases le_or_gt k i with hki | hik
          · have hyki : y k ≤ y i := (eq_or_lt_of_le hki).elim (fun h ↦ h ▸ le_rfl)
              (fun hlt ↦ (hord k i hlt).le.trans (hxy i))
            linarith
          · have hi'k : i' ≤ k := Fin.le_iff_val_le_val.mpr (by dsimp only [i']; omega)
            have hxki : x i' ≤ x k := (eq_or_lt_of_le hi'k).elim (fun h ↦ h ▸ le_rfl)
              (fun hlt ↦ (hxy i').trans (hord i' k hlt).le)
            linarith
        · refine ⟨b - a, by linarith, by linarith, ?_⟩
          ext z; simp only [hAU, mem_inter_iff, mem_iUnion, mem_Icc, mem_Ioc, mem_empty_iff_false,
            iff_false, not_and]
          rintro ⟨k, _, hyk⟩ haz _
          have hki : k ≤ i := Fin.le_iff_val_le_val.mpr (by omega)
          have hyki : y k ≤ y i := (eq_or_lt_of_le hki).elim (fun h ↦ h ▸ le_rfl)
            (fun hlt ↦ (hord k i hlt).le.trans (hxy i))
          linarith
      obtain ⟨ε, hε, haεb, hem⟩ := hgap
      have hvol0 : volume.real (A ∩ Icc a (a + ε)) = 0 := by
        rw [measureReal_def, ← volume_inter_Ioc_eq_Icc, hem]; simp
      have hneg : intervalDiscrepancy A a (a + ε) < 0 := by
        rw [intervalDiscrepancy_def, hvol0]; linarith
      exact hneg.not_ge (hlc (a + ε) ⟨by linarith, haεb⟩)
  let c := min b (y i)
  have hac : a < c := lt_min hab hay
  have hsub_ac : Icc a c ⊆ A := hAU ▸ (Icc_subset_Icc hai.1 (min_le_right b (y i))).trans
    (subset_iUnion (fun j ↦ Icc (x j) (y j)) i)
  rw [intervalDiscrepancy_add A hac.le (min_le_left b (y i))]
  linarith [(isBalanced_of_Icc_subset hac.le hsub_ac).2, hrc c ⟨hac.le, min_le_left b (y i)⟩]

/-! ### Unions, disjointness, compact existence, and partitions of balanced intervals -/

/-- The union of two intersecting left-balanced intervals is left balanced. -/
theorem IsLeftBalanced.union {A : Set ℝ} {a b c d : ℝ} (h₁ : IsLeftBalanced A a b)
    (h₂ : IsLeftBalanced A c d) (hne : (Icc a b ∩ Icc c d).Nonempty) :
    IsLeftBalanced A (min a c) (max b d) := by
  have key : ∀ {a₁ b₁ a₂ b₂ : ℝ}, a₁ ≤ a₂ → IsLeftBalanced A a₁ b₁ → IsLeftBalanced A a₂ b₂ →
      (Icc a₁ b₁ ∩ Icc a₂ b₂).Nonempty → IsLeftBalanced A a₁ (max b₁ b₂) := by
    intro a₁ b₁ a₂ b₂ ha₁₂ hl₁ hl₂ ⟨z, ⟨_, hzb₁⟩, ⟨ha₂z, _⟩⟩
    obtain ⟨hab₁, ha₁A, hc₁⟩ := isLeftBalanced_iff.mp hl₁
    obtain ⟨_, _, hc₂⟩ := isLeftBalanced_iff.mp hl₂
    refine isLeftBalanced_iff.mpr ⟨hab₁.trans (le_max_left _ _), ha₁A, fun x ⟨ha₁x, hxM⟩ ↦ ?_⟩
    rcases le_or_gt x b₁ with hxb₁ | hb₁x
    · exact hc₁ x ⟨ha₁x, hxb₁⟩
    · have hxb₂ : x ≤ b₂ := (le_max_iff.mp hxM).elim (fun h ↦ by linarith) id
      rw [intervalDiscrepancy_add A ha₁₂ (ha₂z.trans (hzb₁.trans hb₁x.le))]
      linarith [hc₁ a₂ ⟨ha₁₂, ha₂z.trans hzb₁⟩, hc₂ x ⟨ha₂z.trans (hzb₁.trans hb₁x.le), hxb₂⟩]
  rcases le_total a c with hac | hca
  · rw [min_eq_left hac]; exact key hac h₁ h₂ hne
  · rw [min_eq_right hca, max_comm]; exact key hca h₂ h₁ (inter_comm (Icc a b) (Icc c d) ▸ hne)

/-- The union of two intersecting right-balanced intervals is right balanced. -/
theorem IsRightBalanced.union {A : Set ℝ} {a b c d : ℝ} (h₁ : IsRightBalanced A a b)
    (h₂ : IsRightBalanced A c d) (hne : (Icc a b ∩ Icc c d).Nonempty) :
    IsRightBalanced A (min a c) (max b d) := by
  obtain ⟨z, hz1, hz2⟩ := hne
  have hu := (h₁.neg.union h₂.neg ⟨-z, ⟨by linarith [hz1.2], by linarith [hz1.1]⟩,
    ⟨by linarith [hz2.2], by linarith [hz2.1]⟩⟩).neg
  have hmin : -max (-a) (-c) = min a c := (le_total a c).elim
    (fun h ↦ by rw [min_eq_left h, max_eq_left (neg_le_neg h), neg_neg])
    (fun h ↦ by rw [min_eq_right h, max_eq_right (neg_le_neg h), neg_neg])
  have hmax : -min (-b) (-d) = max b d := (le_total b d).elim
    (fun h ↦ by rw [max_eq_right h, min_eq_right (neg_le_neg h), neg_neg])
    (fun h ↦ by rw [max_eq_left h, min_eq_left (neg_le_neg h), neg_neg])
  simpa [hmin, hmax] using hu

/-- The union of two intersecting balanced intervals is balanced. -/
theorem IsBalanced.union {A : Set ℝ} {a b c d : ℝ} (h₁ : IsBalanced A a b)
    (h₂ : IsBalanced A c d) (hne : (Icc a b ∩ Icc c d).Nonempty) :
    IsBalanced A (min a c) (max b d) :=
  isBalanced_iff.mpr ⟨(isBalanced_iff.mp h₁).1.union (isBalanced_iff.mp h₂).1 hne,
    (isBalanced_iff.mp h₁).2.union (isBalanced_iff.mp h₂).2 hne⟩

/-- Any left-balanced interval meeting a maximal left-balanced interval is contained in it. -/
lemma IsMaxLeftBalanced.subset_of_inter_nonempty {A : Set ℝ} {a b c d : ℝ}
    (hmax : IsMaxLeftBalanced A a b) (hl : IsLeftBalanced A c d)
    (hne : (Icc c d ∩ Icc a b).Nonempty) :
    Icc c d ⊆ Icc a b := by
  obtain ⟨hab, hmx⟩ := isMaxLeftBalanced_iff.mp hmax
  obtain ⟨hmin, hmax'⟩ := hmx _ _ (hab.union hl (inter_comm _ _ ▸ hne))
    (Icc_subset_Icc (min_le_left _ _) (le_max_left _ _))
  exact Icc_subset_Icc (hmin ▸ min_le_right a c) (hmax' ▸ le_max_right b d)

/-- Any balanced interval meeting a maximal balanced interval is contained in it. -/
lemma IsMaxBalanced.subset_of_inter_nonempty {A : Set ℝ} {a b c d : ℝ}
    (hmax : IsMaxBalanced A a b) (hb : IsBalanced A c d)
    (hne : (Icc c d ∩ Icc a b).Nonempty) :
    Icc c d ⊆ Icc a b := by
  obtain ⟨hab, hmx⟩ := isMaxBalanced_iff.mp hmax
  obtain ⟨hmin, hmax'⟩ := hmx _ _ (hab.union hb (inter_comm _ _ ▸ hne))
    (Icc_subset_Icc (min_le_left _ _) (le_max_left _ _))
  exact Icc_subset_Icc (hmin ▸ min_le_right a c) (hmax' ▸ le_max_right b d)

/-- Removing a maximal left-balanced interval from a finite closed-interval union strictly reduces
`intervalCount`. -/
lemma IsMaxLeftBalanced.sdiff_intervalCount_lt {A : Set ℝ} (hA : IsFiniteClosedIntervalUnion A)
    {a b : ℝ} (hmax : IsMaxLeftBalanced A a b) :
    IsFiniteClosedIntervalUnion (A \ Icc a b) ∧
      intervalCount (A \ Icc a b) < intervalCount A := by
  obtain ⟨hab, haA, _⟩ := isLeftBalanced_iff.mp (isMaxLeftBalanced_iff.mp hmax).1
  exact sdiff_Icc_intervalCount_lt hA (fun _ _ hxy hsub hne ↦
    hmax.subset_of_inter_nonempty (isBalanced_iff.mp (isBalanced_of_Icc_subset hxy hsub).1).1 hne)
    ⟨a, haA, le_rfl, hab⟩

/-- Any two distinct maximal left-balanced intervals are disjoint. -/
theorem disjoint_of_isMaxLeftBalanced {A : Set ℝ} {a b c d : ℝ}
    (h₁ : IsMaxLeftBalanced A a b) (h₂ : IsMaxLeftBalanced A c d) (hne : (a, b) ≠ (c, d)) :
    Disjoint (Icc a b) (Icc c d) := by
  by_contra hnd; rw [Set.not_disjoint_iff_nonempty_inter] at hnd
  have hsub₁ := h₁.subset_of_inter_nonempty (isMaxLeftBalanced_iff.mp h₂).1 (inter_comm _ _ ▸ hnd)
  obtain ⟨hc, hd⟩ := (isMaxLeftBalanced_iff.mp h₂).2 a b (isMaxLeftBalanced_iff.mp h₁).1 hsub₁
  exact hne (Prod.ext hc hd)

/-- Any two distinct maximal balanced intervals are disjoint. -/
theorem disjoint_of_isMaxBalanced {A : Set ℝ} {a b c d : ℝ}
    (h₁ : IsMaxBalanced A a b) (h₂ : IsMaxBalanced A c d) (hne : (a, b) ≠ (c, d)) :
    Disjoint (Icc a b) (Icc c d) := by
  by_contra hnd; rw [Set.not_disjoint_iff_nonempty_inter] at hnd
  have hsub₁ := h₁.subset_of_inter_nonempty (isMaxBalanced_iff.mp h₂).1 (inter_comm _ _ ▸ hnd)
  obtain ⟨hc, hd⟩ := (isMaxBalanced_iff.mp h₂).2 a b (isMaxBalanced_iff.mp h₁).1 hsub₁
  exact hne (Prod.ext hc hd)

private lemma isCompact_leftBalanced_containing {A : Set ℝ} (hAc : IsCompact A) (x : ℝ) :
    IsCompact {p : ℝ × ℝ | x ∈ Icc p.1 p.2 ∧ IsLeftBalanced A p.1 p.2} := by
  let m := sInf A; let M := sSup A
  let B : Set (ℝ × ℝ) := Icc m M ×ˢ Icc m (M + 2 * volume.real A)
  have hsub : {p : ℝ × ℝ | x ∈ Icc p.1 p.2 ∧ IsLeftBalanced A p.1 p.2} ⊆ B := by
    rintro ⟨a, b⟩ ⟨_, hbal⟩
    dsimp only [mem_ofPred_eq] at hbal
    obtain ⟨hab, haA, _⟩ := isLeftBalanced_iff.mp hbal
    have ham : m ≤ a := csInf_le hAc.bddBelow haA
    have haM : a ≤ M := le_csSup hAc.bddAbove haA
    have hdisc : 0 ≤ intervalDiscrepancy A a b := hbal.discrepancy_nonneg
    have hvol := measureReal_mono (inter_subset_left (t := Icc a b))
      (hAc.measure_lt_top (μ := volume)).ne
    rw [intervalDiscrepancy_def] at hdisc
    exact ⟨⟨ham, haM⟩, ⟨ham.trans hab, by linarith⟩⟩
  have hSeq : {p : ℝ × ℝ | x ∈ Icc p.1 p.2 ∧ IsLeftBalanced A p.1 p.2} =
      ({p : ℝ × ℝ | p.1 ≤ x} ∩ {p : ℝ × ℝ | x ≤ p.2}) ∩
      ({p : ℝ × ℝ | p.1 ≤ p.2} ∩ (Prod.fst ⁻¹' A)) ∩
      ⋂ c : ℝ, {p : ℝ × ℝ | 0 ≤ intervalDiscrepancy A p.1 (max p.1 (min p.2 c))} := by
    ext ⟨a, b⟩
    simp only [mem_ofPred_eq, mem_inter_iff, mem_Icc, mem_preimage, mem_iInter,
      isLeftBalanced_iff]
    exact ⟨fun ⟨h1, hab, haA, hc⟩ ↦ ⟨⟨h1, hab, haA⟩, fun c ↦ hc _ ⟨le_max_left _ _,
      max_le hab (min_le_left _ _)⟩⟩, fun ⟨⟨h1, hab, haA⟩, hc⟩ ↦ ⟨h1, hab, haA,
      fun c ⟨hac, hcb⟩ ↦ by simpa [min_eq_right hcb, max_eq_right hac] using hc c⟩⟩
  refine (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset ?_ hsub
  rw [hSeq]
  refine (((isClosed_le continuous_fst continuous_const).inter
    (isClosed_le continuous_const continuous_snd)).inter
    ((isClosed_le continuous_fst continuous_snd).inter
      (hAc.isClosed.preimage continuous_fst))).inter (isClosed_iInter fun _ ↦ ?_)
  exact isClosed_Ici.preimage ((continuous_intervalDiscrepancy A).comp
    (continuous_fst.prodMk (continuous_fst.max (continuous_snd.min continuous_const))))

/-- Every element `x ∈ A` of a compact set `A` belongs to a maximal left-balanced interval. -/
theorem exists_isMaxLeftBalanced_of_mem {A : Set ℝ} (hAc : IsCompact A) {x : ℝ} (hx : x ∈ A) :
    ∃ a b : ℝ, x ∈ Icc a b ∧ IsMaxLeftBalanced A a b := by
  let S := {p : ℝ × ℝ | x ∈ Icc p.1 p.2 ∧ IsLeftBalanced A p.1 p.2}
  have hxS : (x, x) ∈ S := ⟨⟨le_rfl, le_rfl⟩, isLeftBalanced_iff.mpr ⟨le_rfl, hx,
    fun c ⟨h1, h2⟩ ↦ by rw [le_antisymm h2 h1]; simp⟩⟩
  obtain ⟨⟨a, b⟩, habS, hmax⟩ := (isCompact_leftBalanced_containing hAc x).exists_isMaxOn
    (f := fun p : ℝ × ℝ ↦ p.2 - p.1) ⟨(x, x), hxS⟩
    (continuous_snd.sub continuous_fst).continuousOn
  refine ⟨a, b, habS.1, isMaxLeftBalanced_iff.mpr ⟨habS.2, fun c d hcd hsub ↦ ?_⟩⟩
  have hab : a ≤ b := (isLeftBalanced_iff.mp habS.2).1
  have hlen : d - c ≤ b - a := isMaxOn_iff.mp hmax (c, d) ⟨hsub habS.1, hcd⟩
  exact ⟨by linarith [(hsub ⟨le_rfl, hab⟩).1, (hsub ⟨hab, le_rfl⟩).2],
    by linarith [(hsub ⟨le_rfl, hab⟩).1, (hsub ⟨hab, le_rfl⟩).2]⟩

/-- Every element `x ∈ A` of a compact set `A` belongs to a maximal balanced interval. -/
theorem exists_isMaxBalanced_of_mem {A : Set ℝ} (hAc : IsCompact A) {x : ℝ} (hx : x ∈ A) :
    ∃ a b : ℝ, x ∈ Icc a b ∧ IsMaxBalanced A a b := by
  let S₁ := {p : ℝ × ℝ | x ∈ Icc p.1 p.2 ∧ IsLeftBalanced A p.1 p.2}
  let S₂ := (fun p : ℝ × ℝ ↦ (-p.2, -p.1)) ⁻¹'
    {q : ℝ × ℝ | -x ∈ Icc q.1 q.2 ∧ IsLeftBalanced (-A) q.1 q.2}
  let S := {p : ℝ × ℝ | x ∈ Icc p.1 p.2 ∧ IsBalanced A p.1 p.2}
  have hSeq : S = S₁ ∩ S₂ := by
    ext ⟨a, b⟩
    simp only [S, S₁, S₂, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Icc, isBalanced_iff]
    exact ⟨fun ⟨⟨hax, hxb⟩, hl, hr⟩ ↦ ⟨⟨⟨hax, hxb⟩, hl⟩, ⟨by linarith, by linarith⟩, hr.neg⟩,
      fun ⟨⟨⟨hax, hxb⟩, hl⟩, _, hrneg⟩ ↦ ⟨⟨hax, hxb⟩, hl, by simpa using hrneg.neg⟩⟩
  have hSc : IsCompact S := hSeq ▸ (isCompact_leftBalanced_containing hAc x).inter_right
    ((isCompact_leftBalanced_containing hAc.neg (-x)).isClosed.preimage
      ((continuous_snd.neg).prodMk (continuous_fst.neg)))
  have hxS : (x, x) ∈ S := ⟨⟨le_rfl, le_rfl⟩, isBalanced_iff.mpr
    ⟨isLeftBalanced_iff.mpr ⟨le_rfl, hx, fun c ⟨h1, h2⟩ ↦ by rw [le_antisymm h2 h1]; simp⟩,
     isRightBalanced_iff.mpr ⟨le_rfl, hx, fun c ⟨h1, h2⟩ ↦ by rw [le_antisymm h2 h1]; simp⟩⟩⟩
  obtain ⟨⟨a, b⟩, habS, hmax⟩ := hSc.exists_isMaxOn (f := fun p : ℝ × ℝ ↦ p.2 - p.1)
    ⟨(x, x), hxS⟩ (continuous_snd.sub continuous_fst).continuousOn
  refine ⟨a, b, habS.1, isMaxBalanced_iff.mpr ⟨habS.2, fun c d hcd hsub ↦ ?_⟩⟩
  have hab : a ≤ b := (isLeftBalanced_iff.mp (isBalanced_iff.mp habS.2).1).1
  have hlen : d - c ≤ b - a := isMaxOn_iff.mp hmax (c, d) ⟨hsub habS.1, hcd⟩
  exact ⟨by linarith [(hsub ⟨le_rfl, hab⟩).1, (hsub ⟨hab, le_rfl⟩).2],
    by linarith [(hsub ⟨le_rfl, hab⟩).1, (hsub ⟨hab, le_rfl⟩).2]⟩

private lemma exists_ordered_max_cover {A : Set ℝ} (hA : IsFiniteClosedIntervalUnion A)
    {P : ℝ → ℝ → Prop}
    (hexP : ∀ x ∈ A, ∃ a b : ℝ, x ∈ Icc a b ∧ P a b)
    (hleP : ∀ a b, P a b → a ≤ b)
    (hmemL : ∀ a b, P a b → a ∈ A)
    (habs : ∀ a b x₀ y₀, P a b → x₀ ≤ y₀ → Icc x₀ y₀ ⊆ A →
      (Icc x₀ y₀ ∩ Icc a b).Nonempty → Icc x₀ y₀ ⊆ Icc a b)
    (hdj : ∀ a b c d, P a b → P c d → (a, b) ≠ (c, d) → Disjoint (Icc a b) (Icc c d)) :
    ∃ k : ℕ, ∃ c d : Fin k → ℝ,
      (∀ i, P (c i) (d i)) ∧ (∀ i, c i ≤ d i) ∧ (∀ i j, i < j → d i < c j) ∧
      (A ⊆ ⋃ i, Icc (c i) (d i)) ∧ A = (⋃ i, A ∩ Icc (c i) (d i)) ∧
      (∀ _ : A.Nonempty, ∃ hk : 0 < k, c ⟨0, hk⟩ = sInf A) := by
  classical
  obtain ⟨x, y, hxy, _, hAU⟩ := exists_canonical_intervals hA
  have hex : ∀ j : Fin (intervalCount A), ∃ p : ℝ × ℝ, x j ∈ Icc p.1 p.2 ∧ P p.1 p.2 := by
    intro j
    obtain ⟨u, v, hm, hp⟩ := hexP (x j) (hAU ▸ mem_iUnion.mpr ⟨j, le_rfl, hxy j⟩)
    exact ⟨(u, v), hm, hp⟩
  let T : Finset (ℝ × ℝ) := Finset.univ.image fun j ↦ (hex j).choose
  have hTP : ∀ p ∈ T, P p.1 p.2 := by
    intro p hp; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp; exact (hex j).choose_spec.2
  obtain ⟨c, d, hcd_mem, hcd_le, hord, hTU⟩ := exists_ordered_intervals_of_disjoint_finset T
    (fun p hp ↦ hleP p.1 p.2 (hTP p hp))
    (fun p hp q hq hpq ↦ hdj p.1 p.2 q.1 q.2 (hTP p hp) (hTP q hq) hpq)
  have hPi : ∀ i, P (c i) (d i) := fun i ↦ hTP _ (hcd_mem i)
  have hcov : A ⊆ ⋃ i, Icc (c i) (d i) := by
    intro z hzA; rw [hAU] at hzA; obtain ⟨j, hzj⟩ := mem_iUnion.mp hzA
    let p := (hex j).choose
    have hsub_j : Icc (x j) (y j) ⊆ A := hAU ▸ subset_iUnion (fun l ↦ Icc (x l) (y l)) j
    have hsub_p := habs p.1 p.2 (x j) (y j) (hex j).choose_spec.2 (hxy j) hsub_j
      ⟨x j, ⟨le_rfl, hxy j⟩, (hex j).choose_spec.1⟩
    rw [← hTU]
    exact mem_iUnion₂.mpr ⟨p, Finset.mem_image_of_mem _ (Finset.mem_univ j), hsub_p hzj⟩
  have hpart : A = ⋃ i, A ∩ Icc (c i) (d i) := by
    ext z; simp only [mem_iUnion, mem_inter_iff]
    exact ⟨fun hz ↦ (mem_iUnion.mp (hcov hz)).imp fun _ hi ↦ ⟨hz, hi⟩, fun ⟨_, hz, _⟩ ↦ hz⟩
  refine ⟨T.card, c, d, hPi, hcd_le, hord, hcov, hpart, fun hne ↦ ?_⟩
  have hk : 0 < T.card := by
    obtain ⟨z₀, hz₀⟩ := hne; obtain ⟨i₀, _⟩ := mem_iUnion.mp (hcov hz₀)
    exact Nat.zero_lt_of_lt i₀.2
  refine ⟨hk, ?_⟩
  obtain ⟨i, hiI⟩ := mem_iUnion.mp (hcov (hA.isCompact.sInf_mem hne))
  have h1 : sInf A ≤ c ⟨0, hk⟩ := csInf_le hA.isCompact.bddBelow (hmemL _ _ (hPi ⟨0, hk⟩))
  have h0i : (⟨0, hk⟩ : Fin T.card) ≤ i := Fin.le_iff_val_le_val.mpr (Nat.zero_le i.1)
  have h2 : c ⟨0, hk⟩ ≤ c i := by
    rcases eq_or_lt_of_le h0i with heq | hlt
    · exact (congrArg c heq).le
    · exact (hcd_le ⟨0, hk⟩).trans (hord ⟨0, hk⟩ i hlt).le
  exact le_antisymm (h2.trans hiI.1) h1

/-- Finite strictly ordered partition of a finite closed-interval union `A` by its maximal
left-balanced intervals. -/
theorem exists_maxLeftBalanced_partition {A : Set ℝ} (hA : IsFiniteClosedIntervalUnion A) :
    ∃ k : ℕ, ∃ c d : Fin k → ℝ,
      (∀ i, IsMaxLeftBalanced A (c i) (d i)) ∧
      (∀ i j, i < j → d i < c j) ∧
      A = (⋃ i, A ∩ Icc (c i) (d i)) ∧
      (∀ _ : A.Nonempty, ∃ hk : 0 < k,
        c ⟨0, hk⟩ = sInf A ∧
        sSup (A ∩ Icc (c ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩)
          (d ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩)) = sSup A ∧
        A ∩ Icc (c ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩)
          (d ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩) =
          A ∩ Icc (c ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩) (sSup A)) := by
  obtain ⟨k, c, d, hmax_i, _, hord, hcov, hpart, hmin0⟩ := exists_ordered_max_cover hA
    (fun _ hx ↦ exists_isMaxLeftBalanced_of_mem hA.isCompact hx)
    (fun _ _ h ↦ (isLeftBalanced_iff.mp (isMaxLeftBalanced_iff.mp h).1).1)
    (fun _ _ h ↦ (isLeftBalanced_iff.mp (isMaxLeftBalanced_iff.mp h).1).2.1)
    (fun _ _ _ _ h hxy hsub hne ↦ h.subset_of_inter_nonempty
      (isBalanced_iff.mp (isBalanced_of_Icc_subset hxy hsub).1).1 hne)
    (fun _ _ _ _ ↦ disjoint_of_isMaxLeftBalanced)
  refine ⟨k, c, d, hmax_i, hord, hpart, fun hne ↦ ?_⟩
  obtain ⟨hk, hc0⟩ := hmin0 hne
  let last : Fin k := ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩
  have hsup_mem : sSup A ∈ A := hA.isCompact.sSup_mem hne
  have hmem_last : sSup A ∈ A ∩ Icc (c last) (d last) := by
    obtain ⟨i, hiI⟩ := mem_iUnion.mp (hcov hsup_mem)
    have hilast : i = last := by
      have hle : i ≤ last := Fin.le_iff_val_le_val.mpr (by dsimp only [last]; omega)
      rcases eq_or_lt_of_le hle with rfl | hlt
      · rfl
      · exfalso
        have hcl : c last ∈ A :=
          (isLeftBalanced_iff.mp (isMaxLeftBalanced_iff.mp (hmax_i last)).1).2.1
        linarith [hiI.2, hord i last hlt, le_csSup hA.isCompact.bddAbove hcl]
    exact ⟨hsup_mem, hilast ▸ hiI⟩
  refine ⟨hk, hc0, le_antisymm
    (csSup_le ⟨sSup A, hmem_last⟩ fun w hw ↦ le_csSup hA.isCompact.bddAbove hw.1)
    (le_csSup (hA.isCompact.bddAbove.mono inter_subset_left) hmem_last), ?_⟩
  ext w; simp only [mem_inter_iff, mem_Icc]
  exact ⟨fun ⟨hwA, hcw, _⟩ ↦ ⟨hwA, hcw, le_csSup hA.isCompact.bddAbove hwA⟩,
    fun ⟨hwA, hcw, hwS⟩ ↦ ⟨hwA, hcw, hwS.trans hmem_last.2.2⟩⟩

/-- Finite strictly ordered partition of a finite closed-interval union `A` by its maximal
balanced intervals, attaining `posDiscrepancy A` when `A` is nonempty. -/
theorem exists_maxBalanced_partition {A : Set ℝ} (hA : IsFiniteClosedIntervalUnion A) :
    ∃ k : ℕ, ∃ a b : Fin k → ℝ,
      (∀ i, IsMaxBalanced A (a i) (b i)) ∧
      (∀ i j, i < j → b i < a j) ∧
      A = (⋃ i, A ∩ Icc (a i) (b i)) ∧
      (∀ _ : A.Nonempty, ∃ hk : 0 < k,
        a ⟨0, hk⟩ = sInf A ∧
        b ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ = sSup A ∧
        (∃ i : Fin k, intervalDiscrepancy A (a i) (b i) = posDiscrepancy A)) := by
  obtain ⟨k, a, b, hmax_i, hab_le, hord, hcov, hpart, hmin0⟩ := exists_ordered_max_cover hA
    (fun _ hx ↦ exists_isMaxBalanced_of_mem hA.isCompact hx)
    (fun _ _ h ↦ (isLeftBalanced_iff.mp (isBalanced_iff.mp (isMaxBalanced_iff.mp h).1).1).1)
    (fun _ _ h ↦ (isLeftBalanced_iff.mp (isBalanced_iff.mp (isMaxBalanced_iff.mp h).1).1).2.1)
    (fun _ _ _ _ h hxy hsub hne ↦ h.subset_of_inter_nonempty (isBalanced_of_Icc_subset hxy hsub).1
      hne)
    (fun _ _ _ _ ↦ disjoint_of_isMaxBalanced)
  refine ⟨k, a, b, hmax_i, hord, hpart, fun hne ↦ ?_⟩
  obtain ⟨hk, ha0⟩ := hmin0 hne
  refine ⟨hk, ha0, ?_, ?_⟩
  · let last : Fin k := ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩
    obtain ⟨i, hiI⟩ := mem_iUnion.mp (hcov (hA.isCompact.sSup_mem hne))
    have hbA : b last ∈ A :=
      (isRightBalanced_iff.mp (isBalanced_iff.mp (isMaxBalanced_iff.mp (hmax_i last)).1).2).2.1
    have h1 : b last ≤ sSup A := le_csSup hA.isCompact.bddAbove hbA
    have h2 : b i ≤ b last := by
      have hle : i ≤ last := Fin.le_iff_val_le_val.mpr (by dsimp only [last]; omega)
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact le_rfl
      · exact (hord i last hlt).le.trans (hab_le last)
    exact le_antisymm h1 (hiI.2.trans h2)
  · obtain ⟨p, hpA, q, hqA, hpq, hpq_max⟩ :=
      exists_isMax_intervalDiscrepancy_of_isCompact hA.isCompact hne
    have hpq_bal := isBalanced_of_isMax_intervalDiscrepancy hA.volume_ne_top hpq hpA hqA hpq_max
    obtain ⟨i, hpi⟩ := mem_iUnion.mp (hcov hpA)
    have hsub := (hmax_i i).subset_of_inter_nonempty hpq_bal ⟨p, ⟨le_rfl, hpq⟩, hpi⟩
    refine ⟨i, le_antisymm (intervalDiscrepancy_le_posDiscrepancy hA.volume_ne_top (hab_le i)) ?_⟩
    rw [← hpq_max]
    exact (isMaxBalanced_iff.mp (hmax_i i)).1.intervalDiscrepancy_subinterval_le
      (hsub ⟨le_rfl, hpq⟩).1 hpq (hsub ⟨hpq, le_rfl⟩).2

/-! ### Intersection, sumsets, and balanced refinement of maximal left-balanced intervals -/

private lemma Icc_subset_of_isClosed_intervalDiscrepancy_eq_sub {S : Set ℝ} (hSc : IsClosed S)
    {u v : ℝ} (huv : u < v) (heq : intervalDiscrepancy S u v = v - u) :
    Icc u v ⊆ S := by
  rw [intervalDiscrepancy_def] at heq
  have hvol : volume.real (S ∩ Icc u v) = v - u := by linarith
  have hsplit := measureReal_inter_add_sdiff (μ := volume) (s := Icc u v) (t := S)
    hSc.measurableSet (by simp)
  rw [inter_comm, Real.volume_real_Icc_of_le huv.le, hvol] at hsplit
  have hzero : volume.real (Icc u v \ S) = 0 := by linarith
  have hfin : volume (Icc u v \ S) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp : volume (Icc u v) ≠ ⊤) (measure_mono sdiff_subset)
  rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hzero
  have hnull : volume (Ioo u v \ S) = 0 :=
    le_zero_iff.mp ((measure_mono (sdiff_subset_sdiff_left Ioo_subset_Icc_self)).trans_eq
      (hzero.resolve_right hfin))
  have hIoo : Ioo u v ⊆ S := sdiff_eq_empty.mp ((isOpen_Ioo.sdiff hSc).measure_zero_iff_eq_empty.mp
    hnull)
  rw [← closure_Ioo huv.ne]
  exact hSc.closure_subset_iff.mpr hIoo

/-- Intersecting balanced intervals with equal discrepancy meet on `A` and `B`. -/
theorem exists_mem_inter_of_isBalanced_eq {A B : Set ℝ} (hA : IsFiniteClosedIntervalUnion A)
    (hB : IsFiniteClosedIntervalUnion B) {a b c d : ℝ} (hIA : IsBalanced A a b)
    (hJB : IsBalanced B c d) (hne : (Icc a b ∩ Icc c d).Nonempty)
    (heq : intervalDiscrepancy A a b = intervalDiscrepancy B c d) :
    ((A ∩ Icc a b) ∩ (B ∩ Icc c d)).Nonempty := by
  have key : ∀ {A₁ A₂ : Set ℝ} {a₁ b₁ a₂ b₂ : ℝ},
      IsFiniteClosedIntervalUnion A₁ → IsFiniteClosedIntervalUnion A₂ →
      a₁ ≤ a₂ → IsBalanced A₁ a₁ b₁ → IsBalanced A₂ a₂ b₂ →
      (Icc a₁ b₁ ∩ Icc a₂ b₂).Nonempty →
      intervalDiscrepancy A₁ a₁ b₁ = intervalDiscrepancy A₂ a₂ b₂ →
      ((A₁ ∩ Icc a₁ b₁) ∩ (A₂ ∩ Icc a₂ b₂)).Nonempty := by
    intro A₁ A₂ a₁ b₁ a₂ b₂ hU₁ hU₂ ha₁₂ hb₁ hb₂ hne' heq'
    obtain ⟨hl₁, hr₁⟩ := isBalanced_iff.mp hb₁
    obtain ⟨hab₁, ha₁A, hlc₁⟩ := isLeftBalanced_iff.mp hl₁
    obtain ⟨_, hb₁A, hrc₁⟩ := isRightBalanced_iff.mp hr₁
    obtain ⟨hl₂, _⟩ := isBalanced_iff.mp hb₂
    obtain ⟨hab₂, ha₂A, hlc₂⟩ := isLeftBalanced_iff.mp hl₂
    obtain ⟨z₀, ⟨_, hz₀b₁⟩, ⟨ha₂z₀, _⟩⟩ := hne'
    have ha₂b₁ : a₂ ≤ b₁ := ha₂z₀.trans hz₀b₁
    rcases eq_or_lt_of_le hb₁.discrepancy_nonneg with hd0 | hdpos
    · have heq₁ : a₁ = b₁ := by
        by_contra hne₁
        exact (hb₁.discrepancy_pos_of_lt hU₁ (lt_of_le_of_ne hab₁ hne₁)).ne' hd0.symm
      have heq₂ : a₂ = b₂ := by
        by_contra hne₂
        exact (hb₂.discrepancy_pos_of_lt hU₂ (lt_of_le_of_ne hab₂ hne₂)).ne' (heq' ▸ hd0.symm)
      have ha₁₂_eq : a₁ = a₂ := le_antisymm ha₁₂ (heq₁ ▸ ha₂b₁)
      exact ⟨a₁, ⟨ha₁A, le_rfl, hab₁⟩,
        ⟨ha₁₂_eq.symm ▸ ha₂A, ha₁₂_eq.symm.le, ha₁₂_eq.le.trans hab₂⟩⟩
    · rcases le_or_gt b₁ b₂ with hb₁₂ | hb₂₁
      · have hd1 : 0 ≤ intervalDiscrepancy A₁ a₂ b₁ := hrc₁ a₂ ⟨ha₁₂, ha₂b₁⟩
        have hd2 : 0 ≤ intervalDiscrepancy A₂ a₂ b₁ := hlc₂ b₁ ⟨ha₂b₁, hb₁₂⟩
        rw [intervalDiscrepancy_def] at hd1 hd2
        obtain ⟨w, hw1, hw2⟩ := exists_mem_inter_of_isClosed_subset_Icc ha₂b₁
          (hU₁.isClosed.inter isClosed_Icc) (hU₂.isClosed.inter isClosed_Icc)
          inter_subset_right inter_subset_right
          ⟨b₁, hb₁A, ha₂b₁, le_rfl⟩ ⟨a₂, ha₂A, le_rfl, ha₂b₁⟩ (by linarith)
        exact ⟨w, ⟨hw1.1, ha₁₂.trans hw1.2.1, hw1.2.2⟩,
          ⟨hw2.1, hw2.2.1, hw2.2.2.trans hb₁₂⟩⟩
      · have hd_ad : 0 ≤ intervalDiscrepancy A₁ a₁ b₂ := hlc₁ b₂ ⟨ha₁₂.trans hab₂, hb₂₁.le⟩
        have hd_cb : 0 ≤ intervalDiscrepancy A₁ a₂ b₁ := hrc₁ a₂ ⟨ha₁₂, ha₂b₁⟩
        have hadd1 := intervalDiscrepancy_add A₁ ha₁₂ hab₂
        have hadd2 := intervalDiscrepancy_add A₁ ha₁₂ (hab₂.trans hb₂₁.le)
        have hadd3 := intervalDiscrepancy_add A₁ hab₂ hb₂₁.le
        have hsum : 0 ≤ intervalDiscrepancy A₁ a₂ b₂ + intervalDiscrepancy A₂ a₂ b₂ := by linarith
        have hA₁_ne : (A₁ ∩ Icc a₂ b₂).Nonempty := by
          by_contra hem
          rw [not_nonempty_iff_eq_empty] at hem
          have ha₁_lt : a₁ < a₂ := lt_of_le_of_ne ha₁₂ fun h ↦
            notMem_empty a₂ (hem ▸ ⟨h ▸ ha₁A, le_rfl, hab₂⟩)
          obtain ⟨ε, hε, ha₁ε, hdisc_emp⟩ :=
            exists_expand_left_discrepancy_of_inter_Icc_empty hU₁.isClosed ha₁_lt hab₂ hem
          have hsub_le := hb₁.intervalDiscrepancy_subinterval_le le_rfl ha₁ε
            ((by linarith : a₂ - ε ≤ b₂).trans hb₂₁.le)
          have hsplit := intervalDiscrepancy_add A₁ ha₁ε (by linarith : a₂ - ε ≤ b₂)
          linarith [intervalDiscrepancy_le_sub A₂ hab₂]
        rw [intervalDiscrepancy_def, intervalDiscrepancy_def] at hsum
        obtain ⟨w, hw1, hw2⟩ := exists_mem_inter_of_isClosed_subset_Icc hab₂
          (hU₁.isClosed.inter isClosed_Icc) (hU₂.isClosed.inter isClosed_Icc)
          inter_subset_right inter_subset_right
          hA₁_ne ⟨a₂, ha₂A, le_rfl, hab₂⟩ (by linarith)
        exact ⟨w, ⟨hw1.1, ha₁₂.trans hw1.2.1, hw1.2.2.trans hb₂₁.le⟩, hw2⟩
  rcases le_total a c with hac | hca
  · exact key hA hB hac hIA hJB hne heq
  · obtain ⟨w, hw2, hw1⟩ := key hB hA hca hJB hIA (inter_comm _ _ ▸ hne) heq.symm
    exact ⟨w, hw1, hw2⟩

/-- Sumset of balanced intervals with equal discrepancy equals the sumset of the intervals. -/
theorem inter_Icc_add_inter_Icc_eq_of_isBalanced_eq {A B : Set ℝ}
    (hA : IsFiniteClosedIntervalUnion A) (hB : IsFiniteClosedIntervalUnion B) {a b c d : ℝ}
    (hIA : IsBalanced A a b) (hJB : IsBalanced B c d)
    (heq : intervalDiscrepancy A a b = intervalDiscrepancy B c d) :
    (A ∩ Icc a b) + (B ∩ Icc c d) = Icc (a + c) (b + d) := by
  have hab : a ≤ b := (isLeftBalanced_iff.mp (isBalanced_iff.mp hIA).1).1
  have hcd : c ≤ d := (isLeftBalanced_iff.mp (isBalanced_iff.mp hJB).1).1
  refine Subset.antisymm ?_ ?_
  · rintro x ⟨u, ⟨_, hau, hub⟩, v, ⟨_, hcv, hvd⟩, rfl⟩
    exact ⟨by linarith, by linarith⟩
  · intro x ⟨hacx, hxbd⟩
    have hJB' : IsBalanced (x +ᵥ (-B)) (x + -d) (x + -c) := hJB.neg.vadd x
    have hU' : IsFiniteClosedIntervalUnion (x +ᵥ (-B)) := hB.neg.vadd x
    have hdisc' :
        intervalDiscrepancy (x +ᵥ (-B)) (x + -d) (x + -c) = intervalDiscrepancy A a b := by
      rw [intervalDiscrepancy_vadd]
      have h1 : x + -d - x = -d := by ring
      have h2 : x + -c - x = -c := by ring
      rw [h1, h2, intervalDiscrepancy_neg, neg_neg, neg_neg, heq]
    have hne : (Icc a b ∩ Icc (x + -d) (x + -c)).Nonempty :=
      ⟨max a (x + -d), ⟨le_max_left _ _, max_le hab (by linarith)⟩,
        ⟨le_max_right _ _, max_le (by linarith) (by linarith)⟩⟩
    obtain ⟨u, huA, huB⟩ :=
      exists_mem_inter_of_isBalanced_eq hA hU' hIA hJB' hne hdisc'.symm
    rcases huB.1 with ⟨v, hvB, huv⟩
    simp only [vadd_eq_add] at huv
    refine ⟨u, huA, -v, ⟨mem_neg.mp hvB, by linarith [huB.2.2], by linarith [huB.2.1]⟩, ?_⟩
    linarith

/-- Difference-set of balanced intervals with equal discrepancy equals the difference-set of the
intervals. -/
theorem inter_Icc_sub_inter_Icc_eq_of_isBalanced_eq {A B : Set ℝ}
    (hA : IsFiniteClosedIntervalUnion A) (hB : IsFiniteClosedIntervalUnion B) {a b c d : ℝ}
    (hIA : IsBalanced A a b) (hJB : IsBalanced B c d)
    (heq : intervalDiscrepancy A a b = intervalDiscrepancy B c d) :
    (A ∩ Icc a b) - (B ∩ Icc c d) = Icc (a - d) (b - c) := by
  have hadd := inter_Icc_add_inter_Icc_eq_of_isBalanced_eq hA hB.neg hIA hJB.neg
    (by simpa using heq)
  have hneg_inter : (-B) ∩ Icc (-d) (-c) = -(B ∩ Icc c d) := by
    ext y; simp only [mem_inter_iff, mem_neg, mem_Icc]
    exact ⟨fun ⟨hy, h1, h2⟩ ↦ ⟨hy, by linarith, by linarith⟩,
      fun ⟨hy, h1, h2⟩ ↦ ⟨hy, by linarith, by linarith⟩⟩
  rw [sub_eq_add_neg, ← hneg_inter, hadd]
  rfl

/-- Partition of `A ∩ [a, b]` for a maximal left-balanced interval `[a, b]` into maximal balanced
intervals with discrepancy dominated by the leftmost block. -/
theorem exists_maxBalanced_partition_of_isMaxLeftBalanced {A : Set ℝ}
    (hA : IsFiniteClosedIntervalUnion A) {a b : ℝ} (hmax : IsMaxLeftBalanced A a b) :
    ∃ k : ℕ, ∃ hk : 0 < k, ∃ aᵢ bᵢ : Fin k → ℝ,
      (∀ i, IsMaxBalanced A (aᵢ i) (bᵢ i) ∧ Icc (aᵢ i) (bᵢ i) ⊆ Icc a b) ∧
      (∀ i j, i < j → bᵢ i < aᵢ j) ∧
      A ∩ Icc a b = (⋃ i, A ∩ Icc (aᵢ i) (bᵢ i)) ∧
      aᵢ ⟨0, hk⟩ = a ∧
      (∀ i : Fin k,
        intervalDiscrepancy A (aᵢ i) (bᵢ i) ≤ intervalDiscrepancy A (aᵢ ⟨0, hk⟩) (bᵢ i) ∧
        intervalDiscrepancy A (aᵢ ⟨0, hk⟩) (bᵢ i) ≤
          intervalDiscrepancy A (aᵢ ⟨0, hk⟩) (bᵢ ⟨0, hk⟩)) := by
  classical
  obtain ⟨hab_l, _⟩ := isMaxLeftBalanced_iff.mp hmax
  obtain ⟨hab, haA, hlc⟩ := isLeftBalanced_iff.mp hab_l
  obtain ⟨m, u, v, huv_max, huv_ord, hA_part, _⟩ := exists_maxBalanced_partition hA
  have huv_le : ∀ j, u j ≤ v j := fun j ↦
    (isLeftBalanced_iff.mp (isBalanced_iff.mp (isMaxBalanced_iff.mp (huv_max j)).1).1).1
  have huv_dichot : ∀ j : Fin m,
      Icc (u j) (v j) ⊆ Icc a b ∨ Disjoint (Icc (u j) (v j)) (Icc a b) := by
    intro j
    by_cases hdj : Disjoint (Icc (u j) (v j)) (Icc a b)
    · exact Or.inr hdj
    · rw [Set.not_disjoint_iff_nonempty_inter] at hdj
      exact Or.inl (hmax.subset_of_inter_nonempty
        (isBalanced_iff.mp (isMaxBalanced_iff.mp (huv_max j)).1).1 hdj)
  let S : Finset (Fin m) := Finset.univ.filter fun j ↦ Icc (u j) (v j) ⊆ Icc a b
  have ha_mem : a ∈ ⋃ j, A ∩ Icc (u j) (v j) := hA_part ▸ haA
  obtain ⟨j₀, _, haj₀⟩ := mem_iUnion.mp ha_mem
  have hj₀_sub : Icc (u j₀) (v j₀) ⊆ Icc a b :=
    (huv_dichot j₀).resolve_right (Set.not_disjoint_iff.mpr ⟨a, haj₀, le_rfl, hab⟩)
  have hj₀S : j₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀_sub⟩
  have hk : 0 < S.card := Finset.card_pos.mpr ⟨j₀, hj₀S⟩
  let e : Fin S.card ≃o S := S.orderIsoOfFin rfl
  let aᵢ : Fin S.card → ℝ := fun i ↦ u (e i).1
  let bᵢ : Fin S.card → ℝ := fun i ↦ v (e i).1
  have hsub_i : ∀ i, Icc (aᵢ i) (bᵢ i) ⊆ Icc a b := fun i ↦ (Finset.mem_filter.mp (e i).2).2
  have hmax_i : ∀ i, IsMaxBalanced A (aᵢ i) (bᵢ i) := fun i ↦ huv_max (e i).1
  have hab_i : ∀ i, aᵢ i ≤ bᵢ i := fun i ↦ huv_le (e i).1
  have hord_i : ∀ i j, i < j → bᵢ i < aᵢ j := fun i j hij ↦ huv_ord _ _ (e.strictMono hij)
  have hpart_ab : A ∩ Icc a b = ⋃ i : Fin S.card, A ∩ Icc (aᵢ i) (bᵢ i) := by
    ext z; constructor
    · rintro ⟨hzA, hzab⟩
      rw [hA_part] at hzA; obtain ⟨j, hzA', hzj⟩ := mem_iUnion.mp hzA
      have hj_sub := (huv_dichot j).resolve_right (Set.not_disjoint_iff.mpr ⟨z, hzj, hzab⟩)
      exact mem_iUnion.mpr ⟨e.symm ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_sub⟩⟩, hzA',
        by simp [aᵢ, bᵢ, hzj]⟩
    · intro hz; obtain ⟨i, hzA, hzi⟩ := mem_iUnion.mp hz; exact ⟨hzA, hsub_i i hzi⟩
  have ha0 : aᵢ ⟨0, hk⟩ = a := by
    let i₀ := e.symm ⟨j₀, hj₀S⟩
    have hai₀ : aᵢ i₀ = a := by
      simpa [aᵢ, i₀] using le_antisymm haj₀.1 (hj₀_sub ⟨le_rfl, huv_le j₀⟩).1
    have ha_le : a ≤ aᵢ ⟨0, hk⟩ := (hsub_i ⟨0, hk⟩ ⟨le_rfl, hab_i ⟨0, hk⟩⟩).1
    have hle : (⟨0, hk⟩ : Fin S.card) ≤ i₀ := Fin.le_iff_val_le_val.mpr (Nat.zero_le i₀.1)
    have h0_le : aᵢ ⟨0, hk⟩ ≤ aᵢ i₀ := by
      rcases eq_or_lt_of_le hle with heq | hlt
      · exact (congrArg aᵢ heq).le
      · exact (hab_i ⟨0, hk⟩).trans (hord_i ⟨0, hk⟩ i₀ hlt).le
    exact le_antisymm (h0_le.trans_eq hai₀) ha_le
  have hineq1 : ∀ i : Fin S.card,
      intervalDiscrepancy A (aᵢ i) (bᵢ i) ≤ intervalDiscrepancy A (aᵢ ⟨0, hk⟩) (bᵢ i) := by
    intro i; rw [ha0]
    have ha_ai : a ≤ aᵢ i := (hsub_i i ⟨le_rfl, hab_i i⟩).1
    have hai_b : aᵢ i ≤ b := (hab_i i).trans (hsub_i i ⟨hab_i i, le_rfl⟩).2
    rw [intervalDiscrepancy_add A ha_ai (hab_i i)]
    linarith [hlc (aᵢ i) ⟨ha_ai, hai_b⟩]
  have hineq2 : ∀ n : ℕ, ∀ hn : n < S.card,
      intervalDiscrepancy A a (bᵢ ⟨n, hn⟩) ≤ intervalDiscrepancy A a (bᵢ ⟨0, hk⟩) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn_pos
      · exact le_rfl
      · by_contra hgt
        rw [not_le] at hgt
        let i : Fin S.card := ⟨n, hn⟩
        have h0i : (⟨0, hk⟩ : Fin S.card) < i := Fin.lt_def.mpr hn_pos
        have hb0_lt_bi : bᵢ ⟨0, hk⟩ < bᵢ i := (hord_i ⟨0, hk⟩ i h0i).trans_le (hab_i i)
        have hbi_le_b : bᵢ i ≤ b := (hsub_i i ⟨hab_i i, le_rfl⟩).2
        have ha_le_bi : a ≤ bᵢ i := (hsub_i i ⟨le_rfl, hab_i i⟩).1.trans (hab_i i)
        have hnot_bal : ¬ IsBalanced A a (bᵢ i) := by
          intro hbal
          have hsub0 : Icc (aᵢ ⟨0, hk⟩) (bᵢ ⟨0, hk⟩) ⊆ Icc a (bᵢ i) := by
            rw [ha0]; exact Icc_subset_Icc le_rfl hb0_lt_bi.le
          obtain ⟨_, hbe⟩ := (isMaxBalanced_iff.mp (hmax_i ⟨0, hk⟩)).2 a (bᵢ i) hbal hsub0
          exact hb0_lt_bi.ne hbe.symm
        have hl_abi : IsLeftBalanced A a (bᵢ i) :=
          isLeftBalanced_iff.mpr ⟨ha_le_bi, haA, fun c ⟨hac, hcbi⟩ ↦
            hlc c ⟨hac, hcbi.trans hbi_le_b⟩⟩
        have hbiA : bᵢ i ∈ A :=
          (isRightBalanced_iff.mp (isBalanced_iff.mp (isMaxBalanced_iff.mp (hmax_i i)).1).2).2.1
        have hnot_right : ¬ IsRightBalanced A a (bᵢ i) := fun hr ↦
          hnot_bal (isBalanced_iff.mpr ⟨hl_abi, hr⟩)
        simp only [isRightBalanced_iff, ha_le_bi, hbiA, true_and, not_forall, not_le] at hnot_right
        obtain ⟨x, ⟨hax, hxbi⟩, hx_neg⟩ := hnot_right
        have hx_lt_ai : x < aᵢ i := by
          by_contra hge
          have hrc_i := (isRightBalanced_iff.mp
            (isBalanced_iff.mp (isMaxBalanced_iff.mp (hmax_i i)).1).2).2.2 x
            ⟨not_lt.mp hge, hxbi⟩
          linarith
        let J : Finset (Fin S.card) := Finset.univ.filter fun j ↦ j < i ∧ aᵢ j ≤ x
        have h0J : (⟨0, hk⟩ : Fin S.card) ∈ J :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0i, ha0.symm ▸ hax⟩
        let j : Fin S.card := J.max' ⟨⟨0, hk⟩, h0J⟩
        obtain ⟨_, hji, haj_x⟩ := Finset.mem_filter.mp (J.max'_mem ⟨⟨0, hk⟩, h0J⟩)
        have hbj_bi : bᵢ j ≤ bᵢ i := (hord_i j i hji).le.trans (hab_i i)
        have ha_bj : a ≤ bᵢ j := (hsub_i j ⟨le_rfl, hab_i j⟩).1.trans (hab_i j)
        have hneg_j : intervalDiscrepancy A (bᵢ j) (bᵢ i) < 0 := by
          rcases le_or_gt x (bᵢ j) with hxbj | hbjx
          · have hrc_j := (isRightBalanced_iff.mp
              (isBalanced_iff.mp (isMaxBalanced_iff.mp (hmax_i j)).1).2).2.2 x ⟨haj_x, hxbj⟩
            linarith [intervalDiscrepancy_add A hxbj hbj_bi]
          · have hj1_lt : (j : ℕ) + 1 < S.card := Nat.lt_of_le_of_lt (Fin.lt_def.mp hji) hn
            let j' : Fin S.card := ⟨(j : ℕ) + 1, hj1_lt⟩
            have hx_lt_aj' : x < aᵢ j' := by
              have hj'i : j' ≤ i := Fin.le_iff_val_le_val.mpr (by dsimp only [j']; omega)
              rcases eq_or_lt_of_le hj'i with heq | hj'lt
              · exact heq.symm ▸ hx_lt_ai
              · by_contra hge
                have hj'J : j' ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'lt,
                  not_lt.mp hge⟩
                have : (j' : ℕ) ≤ (j : ℕ) := Fin.le_iff_val_le_val.mp (J.le_max' j' hj'J)
                dsimp only [j'] at this; omega
            have hem_gap : A ∩ Ioc (bᵢ j) x = ∅ := by
              ext w; simp only [mem_inter_iff, mem_Ioc, mem_empty_iff_false, iff_false, not_and]
              intro hwA hbjw hwx
              have hw_ab : w ∈ A ∩ Icc a b :=
                ⟨hwA, ha_bj.trans hbjw.le, hwx.trans (hxbi.trans hbi_le_b)⟩
              rw [hpart_ab] at hw_ab; obtain ⟨l, _, hwl⟩ := mem_iUnion.mp hw_ab
              rcases le_or_gt l j with hlj | hjl
              · have hbl : bᵢ l ≤ bᵢ j := by
                  rcases eq_or_lt_of_le hlj with rfl | hlt
                  · exact le_rfl
                  · exact (hord_i l j hlt).le.trans (hab_i j)
                linarith [hwl.2]
              · have hj'l : j' ≤ l := Fin.le_iff_val_le_val.mpr (by dsimp only [j']; omega)
                have hal : aᵢ j' ≤ aᵢ l := by
                  rcases eq_or_lt_of_le hj'l with rfl | hlt
                  · exact le_rfl
                  · exact (hab_i j').trans (hord_i j' l hlt).le
                linarith [hwl.1]
            have hvol0 : volume.real (A ∩ Icc (bᵢ j) x) = 0 := by
              rw [measureReal_def, ← volume_inter_Ioc_eq_Icc, hem_gap]; simp
            have hdisc_gap : intervalDiscrepancy A (bᵢ j) x = -(x - bᵢ j) := by
              rw [intervalDiscrepancy_def, hvol0]; ring
            linarith [intervalDiscrepancy_add A hbjx.le hxbi]
        have hih := ih j.1 (Fin.lt_def.mp hji) j.2
        have hj_eq : (⟨j.1, j.2⟩ : Fin S.card) = j := rfl
        rw [hj_eq] at hih
        linarith [intervalDiscrepancy_add A ha_bj hbj_bi]
  refine ⟨S.card, hk, aᵢ, bᵢ, fun i ↦ ⟨hmax_i i, hsub_i i⟩, hord_i, hpart_ab, ha0, fun i ↦
    ⟨hineq1 i, ?_⟩⟩
  rw [ha0]; exact hineq2 i.1 i.2

/-! ### One-sided balanced sumset and difference-set inclusions and measure bounds -/

private lemma exists_mem_sub_of_discrepancy_sum_nonneg {A B : Set ℝ} (hAc : IsClosed A)
    (hBc : IsClosed B) {a b c d x u v : ℝ} (huv : u ≤ v) (hsubB : Icc u v ⊆ Icc c d)
    (hsubA : Icc (u - x) (v - x) ⊆ Icc a b) (hneA : ((x +ᵥ A) ∩ Icc u v).Nonempty)
    (hneB : (B ∩ Icc u v).Nonempty)
    (hsum : 0 ≤ intervalDiscrepancy A (u - x) (v - x) + intervalDiscrepancy B u v) :
    x ∈ (B ∩ Icc c d) - (A ∩ Icc a b) := by
  have hsh : intervalDiscrepancy (x +ᵥ A) u v = intervalDiscrepancy A (u - x) (v - x) :=
    intervalDiscrepancy_vadd A x u v
  rw [← hsh, intervalDiscrepancy_def, intervalDiscrepancy_def] at hsum
  obtain ⟨z, ⟨⟨w, hwA, hzw⟩, hzu, hzv⟩, hzB, _⟩ :=
    exists_mem_inter_of_isClosed_subset_Icc huv ((hAc.vadd x).inter isClosed_Icc)
      (hBc.inter isClosed_Icc) inter_subset_right inter_subset_right hneA hneB (by linarith)
  simp only [vadd_eq_add] at hzw
  exact ⟨z, ⟨hzB, hsubB ⟨hzu, hzv⟩⟩, w, ⟨hwA, hsubA ⟨by linarith, by linarith⟩⟩, by linarith⟩

/-- Main difference-set inclusion for right- and left-balanced intervals. -/
theorem Icc_subset_sub_of_isRightBalanced_isLeftBalanced {A B : Set ℝ} (hAc : IsClosed A)
    (hBc : IsClosed B) (hBfin : volume B ≠ ⊤) {a b c d : ℝ} (hIA : IsRightBalanced A a b)
    (hJB : IsLeftBalanced B c d) (hd : posDiscrepancy B ≤ intervalDiscrepancy A a b) :
    Icc (c - b) (c - b + 2 * volume.real (B ∩ Icc c d)) ⊆ (B ∩ Icc c d) - (A ∩ Icc a b) := by
  obtain ⟨hab, hbA, hrcA⟩ := isRightBalanced_iff.mp hIA
  obtain ⟨hcd, hcB, hlcB⟩ := isLeftBalanced_iff.mp hJB
  have hd_le_ab : intervalDiscrepancy A a b ≤ b - a := intervalDiscrepancy_le_sub A hab
  have hdJB_eq : intervalDiscrepancy B c d = 2 * volume.real (B ∩ Icc c d) - (d - c) :=
    intervalDiscrepancy_def B c d
  have hdJB_nn : 0 ≤ intervalDiscrepancy B c d := hJB.discrepancy_nonneg
  intro x ⟨hxl, hxr⟩
  rcases le_or_gt x (d - b) with hxdb | hdbx
  · rcases le_or_gt x (c - a) with hxca | hcax
    · refine exists_mem_sub_of_discrepancy_sum_nonneg hAc hBc (u := c) (v := b + x) (by linarith)
        (Icc_subset_Icc le_rfl (by linarith)) (Icc_subset_Icc (by linarith) (by linarith))
        ⟨b + x, ⟨b, hbA, by simp [add_comm]⟩, by linarith, le_rfl⟩
        ⟨c, hcB, le_rfl, by linarith⟩ ?_
      have h1 := hrcA (c - x) ⟨by linarith, by linarith⟩
      have h2 := hlcB (b + x) ⟨by linarith, by linarith⟩
      have heq : b + x - x = b := by ring
      rw [heq]; linarith
    · have hsum : 0 ≤ intervalDiscrepancy A a b + intervalDiscrepancy B (a + x) (b + x) := by
        have h1 := intervalDiscrepancy_le_posDiscrepancy hBfin (by linarith : c ≤ a + x)
        have h2 := hlcB (b + x) ⟨by linarith, by linarith⟩
        have hadd :=
          intervalDiscrepancy_add B (by linarith : c ≤ a + x) (by linarith : a + x ≤ b + x)
        linarith
      have hneB : (B ∩ Icc (a + x) (b + x)).Nonempty := by
        by_contra hem; rw [not_nonempty_iff_eq_empty] at hem
        obtain ⟨ε, hε, hcε, hdisc_emp⟩ := exists_expand_left_discrepancy_of_inter_Icc_empty hBc
          (by linarith : c < a + x) (by linarith) hem
        have h1 := intervalDiscrepancy_le_posDiscrepancy hBfin hcε
        have h2 := hlcB (b + x) ⟨by linarith, by linarith⟩
        have hadd := intervalDiscrepancy_add B hcε (by linarith : a + x - ε ≤ b + x)
        linarith
      refine exists_mem_sub_of_discrepancy_sum_nonneg hAc hBc (u := a + x) (v := b + x)
        (by linarith) (Icc_subset_Icc (by linarith) (by linarith))
        (by intro z hz; exact ⟨by linarith [hz.1], by linarith [hz.2]⟩)
        ⟨b + x, ⟨b, hbA, by simp [add_comm]⟩, by linarith, le_rfl⟩ hneB ?_
      have heq1 : a + x - x = a := by ring
      have heq2 : b + x - x = b := by ring
      rw [heq1, heq2]; exact hsum
  · have hfirst : x - d + b ≤ intervalDiscrepancy B c d := by linarith
    have hdx_b : d - x ≤ b := by linarith
    rcases lt_or_ge x (c - a) with hxca | hcax
    · have hsum : 0 ≤ intervalDiscrepancy A (c - x) (d - x) + intervalDiscrepancy B c d := by
        have h1 := hrcA (c - x) ⟨by linarith, by linarith⟩
        have h2 := intervalDiscrepancy_le_sub A hdx_b
        have hadd := intervalDiscrepancy_add A (by linarith : c - x ≤ d - x) hdx_b
        linarith
      have hneA : ((x +ᵥ A) ∩ Icc c d).Nonempty := by
        by_contra hem
        have hem' : A ∩ Icc (c - x) (d - x) = ∅ := by
          ext w; simp only [mem_inter_iff, mem_Icc, mem_empty_iff_false, iff_false, not_and]
          intro hwA hw1 hw2
          exact notMem_empty (x + w) ((not_nonempty_iff_eq_empty.mp hem) ▸
            ⟨⟨w, hwA, rfl⟩, by linarith, by linarith⟩)
        obtain ⟨ε, hε, haε, hdisc_emp⟩ := exists_expand_left_discrepancy_of_inter_Icc_empty hAc
          (by linarith : a < c - x) (by linarith) hem'
        have h1 := hrcA (c - x - ε) ⟨haε, by linarith⟩
        have h2 := intervalDiscrepancy_le_sub A hdx_b
        have hadd := intervalDiscrepancy_add A (by linarith : c - x - ε ≤ d - x) hdx_b
        have hdJB_le := intervalDiscrepancy_le_sub B hcd
        linarith
      exact exists_mem_sub_of_discrepancy_sum_nonneg hAc hBc hcd Subset.rfl
        (Icc_subset_Icc (by linarith) hdx_b) hneA ⟨c, hcB, le_rfl, hcd⟩ hsum
    · have hax_d : a + x ≤ d := by
        have := intervalDiscrepancy_le_posDiscrepancy hBfin hcd
        linarith
      rcases eq_or_lt_of_le hax_d with hax_eq | hax_lt
      · have hdA_eq : intervalDiscrepancy A a b = b - a := by
          have := intervalDiscrepancy_le_posDiscrepancy hBfin hcd
          linarith
        have hdB_eq : intervalDiscrepancy B c d = posDiscrepancy B := by
          have := intervalDiscrepancy_le_posDiscrepancy hBfin hcd
          linarith
        have haA : a ∈ A := by
          rcases eq_or_lt_of_le hab with rfl | hab_lt
          · exact hbA
          · exact Icc_subset_of_isClosed_intervalDiscrepancy_eq_sub hAc hab_lt hdA_eq
              ⟨le_rfl, hab⟩
        have hdB_mem : d ∈ B := by
          rcases eq_or_lt_of_le hcd with rfl | hcd_lt
          · exact hcB
          · by_contra hd_not
            have hem_d : B ∩ Icc d d = ∅ := by
              ext w; simp only [Icc_self, mem_inter_iff, mem_singleton_iff, mem_empty_iff_false,
                iff_false, not_and]
              rintro hwB rfl; exact hd_not hwB
            obtain ⟨ε, hε, hcε, hdisc_emp⟩ :=
              exists_expand_left_discrepancy_of_inter_Icc_empty hBc hcd_lt le_rfl hem_d
            have hadd := intervalDiscrepancy_add B hcε (by linarith : d - ε ≤ d)
            have hle := intervalDiscrepancy_le_posDiscrepancy hBfin hcε
            linarith
        exact ⟨d, ⟨hdB_mem, hcd, le_rfl⟩, a, ⟨haA, le_rfl, hab⟩, by linarith⟩
      · have hadx : a ≤ d - x := by linarith
        have hsum : 0 ≤ intervalDiscrepancy A a (d - x) + intervalDiscrepancy B (a + x) d := by
          have hsec : intervalDiscrepancy A a b - (b - (d - x)) ≤
              intervalDiscrepancy A a (d - x) := by
            linarith [intervalDiscrepancy_add A hadx hdx_b, intervalDiscrepancy_le_sub A hdx_b]
          have h1 := intervalDiscrepancy_le_posDiscrepancy hBfin (by linarith : c ≤ a + x)
          have hadd := intervalDiscrepancy_add B (by linarith : c ≤ a + x) hax_lt.le
          linarith
        have hneA : ((x +ᵥ A) ∩ Icc (a + x) d).Nonempty := by
          by_contra hem
          have hem' : A ∩ Icc a (d - x) = ∅ := by
            ext w; simp only [mem_inter_iff, mem_Icc, mem_empty_iff_false, iff_false, not_and]
            intro hwA hw1 hw2
            exact notMem_empty (x + w) ((not_nonempty_iff_eq_empty.mp hem) ▸
              ⟨⟨w, hwA, rfl⟩, by linarith, by linarith⟩)
          obtain ⟨ε, hε, hεb, hdisc_emp⟩ :=
            exists_expand_right_discrepancy_of_inter_Icc_empty hAc hadx
              (by linarith : d - x < b) hem'
          have haddA := intervalDiscrepancy_add A (by linarith : a ≤ d - x + ε) hεb
          have hleA := intervalDiscrepancy_le_sub A hεb
          have haddB := intervalDiscrepancy_add B (by linarith : c ≤ a + x) hax_lt.le
          have hleB1 := intervalDiscrepancy_le_posDiscrepancy hBfin (by linarith : c ≤ a + x)
          have hleB2 := intervalDiscrepancy_le_sub B hax_lt.le
          linarith
        have hneB : (B ∩ Icc (a + x) d).Nonempty := by
          by_contra hem; rw [not_nonempty_iff_eq_empty] at hem
          have hc_lt : c < a + x := lt_of_le_of_ne (by linarith) fun h ↦
            notMem_empty c (by rw [← hem]; exact ⟨hcB, h.symm.le, hcd⟩)
          obtain ⟨ε, hε, hcε, hdisc_emp⟩ :=
            exists_expand_left_discrepancy_of_inter_Icc_empty hBc hc_lt hax_lt.le hem
          have haddB := intervalDiscrepancy_add B hcε (by linarith : a + x - ε ≤ d)
          have hleB := intervalDiscrepancy_le_posDiscrepancy hBfin hcε
          linarith
        refine exists_mem_sub_of_discrepancy_sum_nonneg hAc hBc hax_lt.le
          (Icc_subset_Icc (by linarith) le_rfl) (Icc_subset_Icc (by linarith) hdx_b)
          hneA hneB ?_
        have heq1 : a + x - x = a := by ring
        rw [heq1]; exact hsum

/-- Sumset inclusion for two left-balanced intervals. -/
theorem Icc_subset_add_of_isLeftBalanced {A B : Set ℝ} (hAc : IsClosed A) (hBc : IsClosed B)
    (hBfin : volume B ≠ ⊤) {a b c d : ℝ} (hIA : IsLeftBalanced A a b)
    (hJB : IsLeftBalanced B c d) (hd : posDiscrepancy B ≤ intervalDiscrepancy A a b) :
    Icc (a + c) (a + c + 2 * volume.real (B ∩ Icc c d)) ⊆ (A ∩ Icc a b) + (B ∩ Icc c d) := by
  have hsub := Icc_subset_sub_of_isRightBalanced_isLeftBalanced hAc.neg hBc hBfin hIA.neg hJB
    (by simpa using hd)
  intro x ⟨hx1, hx2⟩
  obtain ⟨v, hvB, u, ⟨huA, hbu, hua⟩, hxvu⟩ :=
    Set.mem_sub.mp (hsub (show x ∈ Icc _ _ from ⟨by linarith, by linarith⟩))
  exact Set.mem_add.mpr ⟨-u, ⟨mem_neg.mp huA, by linarith, by linarith⟩, v, hvB, by linarith⟩

/-- Sumset inclusion for two right-balanced intervals. -/
theorem Icc_subset_add_of_isRightBalanced {A B : Set ℝ} (hAc : IsClosed A) (hBc : IsClosed B)
    (hBfin : volume B ≠ ⊤) {a b c d : ℝ} (hIA : IsRightBalanced A a b)
    (hJB : IsRightBalanced B c d) (hd : posDiscrepancy B ≤ intervalDiscrepancy A a b) :
    Icc (b + d - 2 * volume.real (B ∩ Icc c d)) (b + d) ⊆ (A ∩ Icc a b) + (B ∩ Icc c d) := by
  have hBneg_fin : volume (-B) ≠ ⊤ := by
    have h : -B = (-1 : ℝ) • B := by ext y; simp
    rw [h, Measure.addHaar_smul]; simpa using hBfin
  have hvol_neg : volume.real ((-B) ∩ Icc (-d) (-c)) = volume.real (B ∩ Icc c d) := by
    have heq : (-B) ∩ Icc (-d) (-c) = (-1 : ℝ) • (B ∩ Icc c d) := by
      ext y; simp only [mem_inter_iff, mem_neg, mem_Icc, mem_smul_set, smul_eq_mul]
      exact ⟨fun ⟨hy, h1, h2⟩ ↦ ⟨-y, ⟨hy, by linarith, by linarith⟩, by ring⟩,
        fun ⟨z, ⟨hz, h1, h2⟩, hzy⟩ ↦ ⟨by simpa [← hzy] using hz, by linarith, by linarith⟩⟩
    rw [measureReal_def, heq, Measure.addHaar_smul]; simp [measureReal_def]
  have hsub := Icc_subset_add_of_isLeftBalanced hAc.neg hBc.neg hBneg_fin hIA.neg hJB.neg
    (by simpa using hd)
  intro x ⟨hx1, hx2⟩
  obtain ⟨u, ⟨huA, h1, h2⟩, v, ⟨hvB, h3, h4⟩, hxuv⟩ :=
    Set.mem_add.mp (hsub (show -x ∈ Icc _ _ from ⟨by linarith, by linarith [hvol_neg]⟩))
  exact Set.mem_add.mpr ⟨-u, ⟨mem_neg.mp huA, by linarith, by linarith⟩,
    -v, ⟨mem_neg.mp hvB, by linarith, by linarith⟩, by linarith⟩

/-- A maximal left-balanced interval `[c₁, d₁]` separated from a left-balanced interval `[c₂, d₂]`
(`d₁ < c₂`) satisfies `c₁ + 2|B ∩ [c₁, d₁]| < c₂`. -/
lemma add_two_mul_volume_real_lt_of_isMaxLeftBalanced {B : Set ℝ} {c₁ d₁ c₂ d₂ : ℝ}
    (h₁ : IsMaxLeftBalanced B c₁ d₁) (h₂ : IsLeftBalanced B c₂ d₂) (hd₁c₂ : d₁ < c₂) :
    c₁ + 2 * volume.real (B ∩ Icc c₁ d₁) < c₂ := by
  by_contra hge
  rw [not_lt] at hge
  obtain ⟨hl₁, hmax₁⟩ := isMaxLeftBalanced_iff.mp h₁
  obtain ⟨hc₁d₁, hc₁B, hlc₁⟩ := isLeftBalanced_iff.mp hl₁
  obtain ⟨hc₂d₂, _, hlc₂⟩ := isLeftBalanced_iff.mp h₂
  have hgap_disc : ∀ x ∈ Icc d₁ c₂, 0 ≤ intervalDiscrepancy B c₁ x := by
    intro x ⟨hd₁x, hxc₂⟩
    have hm : volume.real (B ∩ Icc c₁ d₁) ≤ volume.real (B ∩ Icc c₁ x) :=
      measureReal_mono (inter_subset_inter_right B (Icc_subset_Icc_right hd₁x))
        (ne_top_of_le_ne_top (by simp : volume (Icc c₁ x) ≠ ⊤) (measure_mono inter_subset_right))
    rw [intervalDiscrepancy_def]
    linarith
  have hl_u : IsLeftBalanced B c₁ d₂ := by
    refine isLeftBalanced_iff.mpr
      ⟨(hc₁d₁.trans hd₁c₂.le).trans hc₂d₂, hc₁B, fun x ⟨hc₁x, hxd₂⟩ ↦ ?_⟩
    rcases le_or_gt x d₁ with hxd₁ | hd₁x
    · exact hlc₁ x ⟨hc₁x, hxd₁⟩
    · rcases le_or_gt x c₂ with hxc₂ | hc₂x
      · exact hgap_disc x ⟨hd₁x.le, hxc₂⟩
      · rw [intervalDiscrepancy_add B (hc₁d₁.trans hd₁c₂.le) hc₂x.le]
        linarith [hgap_disc c₂ ⟨hd₁c₂.le, le_rfl⟩, hlc₂ x ⟨hc₂x.le, hxd₂⟩]
  obtain ⟨_, hd_eq⟩ := hmax₁ c₁ d₂ hl_u (Icc_subset_Icc le_rfl (hd₁c₂.le.trans hc₂d₂))
  linarith

lemma IsLeftBalanced.sInf_inter_Icc_eq {A : Set ℝ} {a b : ℝ} (h : IsLeftBalanced A a b) :
    sInf (A ∩ Icc a b) = a := by
  obtain ⟨hab, haA, _⟩ := isLeftBalanced_iff.mp h
  exact le_antisymm (csInf_le ⟨a, fun _ hx ↦ hx.2.1⟩ ⟨haA, le_rfl, hab⟩)
    (le_csInf ⟨a, haA, le_rfl, hab⟩ fun _ hx ↦ hx.2.1)

lemma IsRightBalanced.sSup_inter_Icc_eq {A : Set ℝ} {a b : ℝ} (h : IsRightBalanced A a b) :
    sSup (A ∩ Icc a b) = b := by
  obtain ⟨hab, hbA, _⟩ := isRightBalanced_iff.mp h
  exact le_antisymm (csSup_le ⟨b, hbA, hab, le_rfl⟩ fun _ hx ↦ hx.2.2)
    (le_csSup ⟨b, fun _ hx ↦ hx.2.2⟩ ⟨hbA, hab, le_rfl⟩)

private lemma volume_real_iUnion_fin_disjoint {k : ℕ} {f : Fin k → Set ℝ}
    (hm : ∀ i, MeasurableSet (f i)) (hfin : ∀ i, volume (f i) ≠ ⊤)
    (hdj : Pairwise fun i j ↦ Disjoint (f i) (f j)) :
    volume.real (⋃ i, f i) = ∑ i, volume.real (f i) := by
  rw [measureReal_def, measure_iUnion hdj hm, tsum_fintype, ENNReal.toReal_sum fun i _ ↦ hfin i]
  rfl

/-- Left-balanced one-sided sumset measure bound. -/
theorem two_mul_volume_real_le_add_inter_of_isLeftBalanced {A B : Set ℝ} (hAc : IsClosed A)
    (hB : IsFiniteClosedIntervalUnion B) {a b : ℝ} (hIA : IsLeftBalanced A a b)
    (hd : posDiscrepancy B ≤ intervalDiscrepancy A a b) :
    2 * volume.real B ≤
      volume.real ((B + (A ∩ Icc a b)) ∩
        Icc (sInf (A ∩ Icc a b) + sInf B)
          (sInf (A ∩ Icc a b) + sSup B + rightDiscrepancy B)) := by
  by_cases hBne : B.Nonempty
  · rw [hIA.sInf_inter_Icc_eq]
    obtain ⟨k, c, d, hmax, hord, hBpart, hBends⟩ := exists_maxLeftBalanced_partition hB
    obtain ⟨hk, hc0, _, hBlast⟩ := hBends hBne
    let last : Fin k := ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩
    let K : Fin k → Set ℝ :=
      fun i ↦ Icc (a + c i) (a + c i + 2 * volume.real (B ∩ Icc (c i) (d i)))
    have hcd_le : ∀ i, c i ≤ d i := fun i ↦
      (isLeftBalanced_iff.mp (isMaxLeftBalanced_iff.mp (hmax i)).1).1
    have hK_lt : ∀ i j, i < j →
        a + c i + 2 * volume.real (B ∩ Icc (c i) (d i)) < a + c j := fun i j hij ↦ by
      linarith [add_two_mul_volume_real_lt_of_isMaxLeftBalanced (hmax i)
        (isMaxLeftBalanced_iff.mp (hmax j)).1 (hord i j hij)]
    have hlast_hi :
        a + c last + 2 * volume.real (B ∩ Icc (c last) (d last)) ≤
          a + sSup B + rightDiscrepancy B := by
      have hcl_mem : c last ∈ B :=
        (isLeftBalanced_iff.mp (isMaxLeftBalanced_iff.mp (hmax last)).1).2.1
      have hcl_le : c last ≤ sSup B := le_csSup hB.isCompact.bddAbove hcl_mem
      have hle_R : intervalDiscrepancy B (c last) (sSup B) ≤ rightDiscrepancy B := by
        rw [rightDiscrepancy_def]
        exact intervalDiscrepancy_le_leftEndDiscrepancy hB.volume_ne_top hcl_le
      rw [intervalDiscrepancy_def, ← hBlast] at hle_R
      linarith
    have hK_sub : (⋃ i, K i) ⊆
        (B + (A ∩ Icc a b)) ∩ Icc (a + sInf B) (a + sSup B + rightDiscrepancy B) := by
      refine iUnion_subset fun i ↦ subset_inter ?_ ?_
      · have h1 := Icc_subset_add_of_isLeftBalanced hAc hB.isClosed hB.volume_ne_top hIA
          (isMaxLeftBalanced_iff.mp (hmax i)).1 hd
        exact h1.trans ((add_subset_add_left inter_subset_left).trans_eq (add_comm _ _))
      · refine Icc_subset_Icc ?_ ?_
        · have h0i : (⟨0, hk⟩ : Fin k) ≤ i := Fin.le_iff_val_le_val.mpr (Nat.zero_le i.1)
          rcases eq_or_lt_of_le h0i with heq | hlt
          · linarith [congrArg c heq]
          · linarith [hcd_le ⟨0, hk⟩, hord ⟨0, hk⟩ i hlt]
        · have hil : i ≤ last := Fin.le_iff_val_le_val.mpr (by dsimp only [last]; omega)
          rcases eq_or_lt_of_le hil with rfl | hlt
          · exact hlast_hi
          · have hnn : 0 ≤ volume.real (B ∩ Icc (c last) (d last)) := measureReal_nonneg
            linarith [hK_lt i last hlt]
    have hK_dj : Pairwise fun i j ↦ Disjoint (K i) (K j) := by
      intro i j hij
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact Set.disjoint_left.mpr fun z hz1 hz2 ↦ by linarith [hz1.2, hz2.1, hK_lt i j hlt]
      · exact Set.disjoint_left.mpr fun z hz1 hz2 ↦ by linarith [hz1.1, hz2.2, hK_lt j i hgt]
    have hB_dj : Pairwise fun i j ↦ Disjoint (B ∩ Icc (c i) (d i)) (B ∩ Icc (c j) (d j)) := by
      intro i j hij
      exact (disjoint_of_isMaxLeftBalanced (hmax i) (hmax j) fun h ↦
        hij (by rcases lt_or_gt_of_ne hij with hlt | hgt
                · linarith [hcd_le i, hord i j hlt, congrArg Prod.fst h, congrArg Prod.snd h]
                · linarith [hcd_le j, hord j i hgt, congrArg Prod.fst h, congrArg Prod.snd h])).mono
        inter_subset_right inter_subset_right
    have hB_sum : volume.real B = ∑ i : Fin k, volume.real (B ∩ Icc (c i) (d i)) := by
      conv_lhs => rw [hBpart]
      exact volume_real_iUnion_fin_disjoint (fun _ ↦ hB.measurableSet.inter measurableSet_Icc)
        (fun _ ↦ ne_top_of_le_ne_top hB.volume_ne_top (measure_mono inter_subset_left)) hB_dj
    have hK_sum : volume.real (⋃ i, K i) = 2 * volume.real B := by
      rw [volume_real_iUnion_fin_disjoint (fun _ ↦ measurableSet_Icc)
        (fun _ ↦ (isCompact_Icc.measure_lt_top (μ := volume)).ne) hK_dj, hB_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hnn : 0 ≤ 2 * volume.real (B ∩ Icc (c i) (d i)) := by positivity
      change volume.real (Icc (a + c i) (a + c i + 2 * volume.real (B ∩ Icc (c i) (d i)))) = _
      rw [Real.volume_real_Icc_of_le (by linarith)]
      ring
    have hfin_rhs : volume ((B + (A ∩ Icc a b)) ∩
        Icc (a + sInf B) (a + sSup B + rightDiscrepancy B)) ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp : volume (Icc _ _) ≠ ⊤) (measure_mono inter_subset_right)
    exact hK_sum ▸ measureReal_mono hK_sub hfin_rhs
  · rw [not_nonempty_iff_eq_empty.mp hBne]
    simp

/-- Right-balanced one-sided sumset measure bound. -/
theorem two_mul_volume_real_le_add_inter_of_isRightBalanced {A B : Set ℝ} (hAc : IsClosed A)
    (hB : IsFiniteClosedIntervalUnion B) {a b : ℝ} (hIA : IsRightBalanced A a b)
    (hd : posDiscrepancy B ≤ intervalDiscrepancy A a b) :
    2 * volume.real B ≤
      volume.real ((B + (A ∩ Icc a b)) ∩
        Icc (sSup (A ∩ Icc a b) + sInf B - leftDiscrepancy B)
          (sSup (A ∩ Icc a b) + sSup B)) := by
  rw [hIA.sSup_inter_Icc_eq]
  have h1 := two_mul_volume_real_le_add_inter_of_isLeftBalanced hAc.neg hB.neg hIA.neg
    (by simpa using hd)
  have hBvol : volume.real (-B) = volume.real B := by
    have h : -B = (-1 : ℝ) • B := by ext y; simp
    rw [measureReal_def, h, Measure.addHaar_smul]; simp [measureReal_def]
  rw [hBvol, hIA.neg.sInf_inter_Icc_eq, Real.sInf_neg, Real.sSup_neg,
    rightDiscrepancy_neg] at h1
  have heq : ((-B) + ((-A) ∩ Icc (-b) (-a))) ∩
      Icc (-b + -sSup B) (-b + -sInf B + leftDiscrepancy B) =
      (-1 : ℝ) • ((B + (A ∩ Icc a b)) ∩ Icc (b + sInf B - leftDiscrepancy B) (b + sSup B)) := by
    ext y
    simp only [mem_inter_iff, mem_add, mem_neg, mem_Icc, mem_smul_set, smul_eq_mul]
    constructor
    · rintro ⟨⟨u, huB, v, ⟨hvA, h1', h2'⟩, rfl⟩, hy1, hy2⟩
      exact ⟨-(u + v), ⟨⟨-u, huB, -v, ⟨hvA, by linarith, by linarith⟩, by ring⟩,
        by linarith, by linarith⟩, by ring⟩
    · rintro ⟨z, ⟨⟨u, huB, v, ⟨hvA, h1', h2'⟩, rfl⟩, hz1, hz2⟩, rfl⟩
      refine ⟨⟨-u, by simpa using huB, -v, ⟨by simpa using hvA, by linarith, by linarith⟩, ?_⟩,
        by linarith, by linarith⟩
      ring
  simp only [heq, measureReal_def, Measure.addHaar_smul] at h1
  simpa [measureReal_def] using h1

end Papers.arxiv_2607_06073
