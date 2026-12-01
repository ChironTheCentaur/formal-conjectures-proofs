module

public import FormalConjecturesProofs.Erdos669FC
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Tactic

@[expose] public section

open scoped EuclideanGeometry

namespace EuclideanGeometry

def NonCollinearFor {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (n : ℕ) (S : Set P) : Prop :=
  ∀ (A : Set P), A ⊆ S → A.Finite → A.ncard = n → ¬ Collinear ℝ A

end EuclideanGeometry

open EuclideanGeometry Filter Asymptotics

namespace Erdos588

noncomputable def numLinesWithPointsMax (k n : ℕ) : ℕ :=
  sSup {((linesWithPointsFor k S).ncard) | (S : Set ℝ²)
    (_ : S.ncard = n) (_ : S.Finite) (_ : NonCollinearFor (k + 1) S)}

section Helpers

private def mkPt (x y : ℝ) : ℝ² := WithLp.toLp 2 ![x, y]

@[simp] private lemma mkPt_zero (x y : ℝ) : mkPt x y 0 = x := rfl

@[simp] private lemma mkPt_one (x y : ℝ) : mkPt x y 1 = y := rfl

/-! ### Part 1: Basic collinearity & trivial upper bound -/

private lemma collinear_coe_affineSpan_pair (p q : ℝ²) :
    Collinear ℝ ((affineSpan ℝ ({p, q} : Set ℝ²) : AffineSubspace ℝ ℝ²) : Set ℝ²) := by
  have h := collinear_pair ℝ p q
  rw [Collinear] at h ⊢
  rwa [← AffineSubspace.direction_eq_vectorSpan, direction_affineSpan]

private lemma affineSpan_pair_eq_of_mem {p₀ q₀ p q : ℝ²}
    (hp : p ∈ affineSpan ℝ ({p₀, q₀} : Set ℝ²))
    (hq : q ∈ affineSpan ℝ ({p₀, q₀} : Set ℝ²))
    (hpq : p ≠ q) :
    affineSpan ℝ ({p, q} : Set ℝ²) = affineSpan ℝ ({p₀, q₀} : Set ℝ²) := by
  have hcol := collinear_coe_affineSpan_pair p₀ q₀
  have heq := hcol.affineSpan_eq_of_ne hp hq hpq
  rwa [AffineSubspace.affineSpan_coe] at heq

private lemma linesWithPointsFor_finite {k : ℕ} {S : Set ℝ²} (hS : S.Finite) :
    (linesWithPointsFor k S).Finite := by
  have hsub : linesWithPointsFor k S ⊆
      (fun x : ℝ² × ℝ² => affineSpan ℝ ({x.1, x.2} : Set ℝ²)) '' (S ×ˢ S) := by
    rintro L ⟨⟨p, hp, q, hq, _, rfl⟩, _⟩
    exact ⟨(p, q), ⟨hp, hq⟩, rfl⟩
  exact ((hS.prod hS).image _).subset hsub

private lemma six_mul_linesWithPointsFor_le {S : Set ℝ²} (hS : S.Finite) :
    6 * (linesWithPointsFor 3 S).ncard ≤ S.ncard * (S.ncard - 1) := by
  classical
  have hLfin : (linesWithPointsFor 3 S).Finite := linesWithPointsFor_finite hS
  let Sfin : Finset ℝ² := hS.toFinset
  let Lfin : Finset (AffineSubspace ℝ ℝ²) := hLfin.toFinset
  have hScard : S.ncard = Sfin.card := Set.ncard_eq_toFinset_card S hS
  have hLcard : (linesWithPointsFor 3 S).ncard = Lfin.card :=
    Set.ncard_eq_toFinset_card _ hLfin
  rw [hScard, hLcard]
  let pairs : AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) :=
    fun L => (Sfin.filter (fun p => p ∈ L)).offDiag
  have hdisj : Set.PairwiseDisjoint (Lfin : Set (AffineSubspace ℝ ℝ²)) pairs := by
    intro L₁ hL₁ L₂ hL₂ hne
    change Disjoint (pairs L₁) (pairs L₂)
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [pairs, Finset.mem_offDiag, Finset.mem_filter] at hx₁ hx₂
    have hL₁' : L₁ ∈ linesWithPointsFor 3 S := (Set.Finite.mem_toFinset hLfin).mp hL₁
    have hL₂' : L₂ ∈ linesWithPointsFor 3 S := (Set.Finite.mem_toFinset hLfin).mp hL₂
    rcases hL₁'.1 with ⟨p₁, _, q₁, _, _, rfl⟩
    rcases hL₂'.1 with ⟨p₂, _, q₂, _, _, rfl⟩
    have e₁ := affineSpan_pair_eq_of_mem hx₁.1.2 hx₁.2.1.2 hx₁.2.2
    have e₂ := affineSpan_pair_eq_of_mem hx₂.1.2 hx₂.2.1.2 hx₂.2.2
    exact hne (e₁.symm.trans e₂)
  have hsub : Lfin.biUnion pairs ⊆ Sfin.offDiag := by
    intro x hx
    simp only [Finset.mem_biUnion, pairs, Finset.mem_offDiag, Finset.mem_filter] at hx ⊢
    rcases hx with ⟨L, _, ⟨hp, _⟩, ⟨hq, _⟩, hpq⟩
    exact ⟨hp, hq, hpq⟩
  have hcard_pair : ∀ L ∈ Lfin, (pairs L).card = 6 := by
    intro L hL
    have hL' : L ∈ linesWithPointsFor 3 S := (Set.Finite.mem_toFinset hLfin).mp hL
    have hcoe : ((Sfin.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (↑L ∩ S) := by
      ext p
      simp [Sfin, Set.Finite.mem_toFinset, and_comm]
    have hc : (Sfin.filter (fun p => p ∈ L)).card = 3 := by
      rw [← Set.ncard_coe_finset, hcoe]
      exact hL'.2
    simp only [pairs, Finset.offDiag_card, hc]
  have hsum : (Lfin.biUnion pairs).card = ∑ L ∈ Lfin, (pairs L).card :=
    Finset.card_biUnion hdisj
  have hle : (Lfin.biUnion pairs).card ≤ Sfin.offDiag.card := Finset.card_le_card hsub
  rw [hsum, Finset.sum_congr rfl hcard_pair, Finset.sum_const, smul_eq_mul,
    Finset.offDiag_card] at hle
  have hmul : Sfin.card * Sfin.card - Sfin.card = Sfin.card * (Sfin.card - 1) := by
    rw [Nat.mul_sub_one]
  omega

private lemma bddAbove_numLinesWithPointsMax_three (n : ℕ) :
    BddAbove {((linesWithPointsFor 3 S).ncard) | (S : Set ℝ²)
      (_ : S.ncard = n) (_ : S.Finite) (_ : NonCollinearFor 4 S)} := by
  refine ⟨n * (n - 1) / 6, ?_⟩
  rintro c ⟨S, hcard, hfin, _, rfl⟩
  have h := six_mul_linesWithPointsFor_le hfin
  rw [hcard] at h
  omega

private lemma six_mul_numLinesWithPointsMax_three_le (n : ℕ) :
    6 * numLinesWithPointsMax 3 n ≤ n * (n - 1) := by
  have hle : numLinesWithPointsMax 3 n ≤ n * (n - 1) / 6 := by
    apply csSup_le'
    rintro c ⟨S, hcard, hfin, _, rfl⟩
    have h := six_mul_linesWithPointsFor_le hfin
    rw [hcard] at h
    omega
  omega

private lemma numLinesWithPointsMax_three_upper_real (n : ℕ) :
    (numLinesWithPointsMax 3 n : ℝ) ≤ (n : ℝ) ^ 2 / 6 := by
  have h := six_mul_numLinesWithPointsMax_three_le n
  have hle : 6 * numLinesWithPointsMax 3 n ≤ n * n :=
    h.trans (Nat.mul_le_mul_left n (Nat.sub_le n 1))
  have hreal : (6 : ℝ) * (numLinesWithPointsMax 3 n : ℝ) ≤ (n : ℝ) * (n : ℝ) := by
    exact_mod_cast hle
  linarith [sq (n : ℝ)]

/-! ### Part 2: 2D cross-product collinearity & Sylvester cubic curve -/

private lemma collinear_triple_iff_cross_zero (p₁ p₂ p₃ : ℝ²) :
    Collinear ℝ ({p₁, p₂, p₃} : Set ℝ²) ↔
      (p₂ 0 - p₁ 0) * (p₃ 1 - p₁ 1) - (p₂ 1 - p₁ 1) * (p₃ 0 - p₁ 0) = 0 := by
  rw [collinear_iff_of_mem (by simp : p₁ ∈ ({p₁, p₂, p₃} : Set ℝ²))]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨r₂, hr₂⟩ := hv p₂ (by simp)
    obtain ⟨r₃, hr₃⟩ := hv p₃ (by simp)
    have h20 : p₂ 0 = r₂ * v 0 + p₁ 0 := by simpa using congrArg (fun x : ℝ² => x 0) hr₂
    have h21 : p₂ 1 = r₂ * v 1 + p₁ 1 := by simpa using congrArg (fun x : ℝ² => x 1) hr₂
    have h30 : p₃ 0 = r₃ * v 0 + p₁ 0 := by simpa using congrArg (fun x : ℝ² => x 0) hr₃
    have h31 : p₃ 1 = r₃ * v 1 + p₁ 1 := by simpa using congrArg (fun x : ℝ² => x 1) hr₃
    rw [h20, h21, h30, h31]
    ring
  · intro hcross
    by_cases h12 : p₂ = p₁
    · refine ⟨p₃ - p₁, fun p hp => ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨0, by simp [h12]⟩
      · exact ⟨1, by simp⟩
    · refine ⟨p₂ - p₁, fun p hp => ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · have hne : p₂ 0 - p₁ 0 ≠ 0 ∨ p₂ 1 - p₁ 1 ≠ 0 := by
          by_contra hall
          push Not at hall
          apply h12
          ext i
          fin_cases i
          · simpa using sub_eq_zero.mp hall.1
          · simpa using sub_eq_zero.mp hall.2
        rcases hne with hx | hy
        · refine ⟨(p 0 - p₁ 0) / (p₂ 0 - p₁ 0), ?_⟩
          ext i
          fin_cases i
          · change p 0 = (p 0 - p₁ 0) / (p₂ 0 - p₁ 0) * (p₂ 0 - p₁ 0) + p₁ 0
            field_simp [hx]
            ring
          · change p 1 = (p 0 - p₁ 0) / (p₂ 0 - p₁ 0) * (p₂ 1 - p₁ 1) + p₁ 1
            field_simp [hx]
            linarith
        · refine ⟨(p 1 - p₁ 1) / (p₂ 1 - p₁ 1), ?_⟩
          ext i
          fin_cases i
          · change p 0 = (p 1 - p₁ 1) / (p₂ 1 - p₁ 1) * (p₂ 0 - p₁ 0) + p₁ 0
            field_simp [hy]
            linarith
          · change p 1 = (p 1 - p₁ 1) / (p₂ 1 - p₁ 1) * (p₂ 1 - p₁ 1) + p₁ 1
            field_simp [hy]
            ring

private noncomputable def sylPt (t : ℝ) : ℝ² :=
  mkPt (t / (1 + t ^ 2)) (t ^ 3 / (1 + t ^ 2))

private lemma sylPt_injective : Function.Injective sylPt := by
  intro t₁ t₂ h
  have hy : t₁ ^ 3 / (1 + t₁ ^ 2) = t₂ ^ 3 / (1 + t₂ ^ 2) :=
    congrArg (fun x : ℝ² => x 1) h
  have hd1 : (1 : ℝ) + t₁ ^ 2 ≠ 0 := by positivity
  have hd2 : (1 : ℝ) + t₂ ^ 2 ≠ 0 := by positivity
  have hmul : t₁ ^ 3 * (1 + t₂ ^ 2) = t₂ ^ 3 * (1 + t₁ ^ 2) := by
    field_simp [hd1, hd2] at hy
    linarith
  have hfac : (t₁ - t₂) * (t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2 + (t₁ * t₂) ^ 2) = 0 := by
    linear_combination hmul
  rcases mul_eq_zero.mp hfac with hdiff | hquad
  · linarith
  · have hsum : (2 * t₁ + t₂) ^ 2 + 3 * t₂ ^ 2 + 4 * (t₁ * t₂) ^ 2 = 0 := by
      linear_combination 4 * hquad
    have ht2_sq : t₂ ^ 2 = 0 := by
      have ha : 0 ≤ (2 * t₁ + t₂) ^ 2 := sq_nonneg _
      have hb : 0 ≤ t₂ ^ 2 := sq_nonneg _
      have hc : 0 ≤ (t₁ * t₂) ^ 2 := sq_nonneg _
      linarith
    have ht2 : t₂ = 0 := sq_eq_zero_iff.mp ht2_sq
    subst ht2
    have ht1_sq : (2 * t₁ + 0) ^ 2 = 0 := by linarith
    have ht1 : 2 * t₁ + 0 = 0 := sq_eq_zero_iff.mp ht1_sq
    linarith

private lemma collinear_sylPt_iff {t₁ t₂ t₃ : ℝ}
    (h12 : t₁ ≠ t₂) (h13 : t₁ ≠ t₃) (h23 : t₂ ≠ t₃) :
    Collinear ℝ ({sylPt t₁, sylPt t₂, sylPt t₃} : Set ℝ²) ↔
      t₁ + t₂ + t₃ = t₁ * t₂ * t₃ := by
  rw [collinear_triple_iff_cross_zero]
  simp only [sylPt, mkPt_zero, mkPt_one]
  have hd1 : (0 : ℝ) < 1 + t₁ ^ 2 := by positivity
  have hd2 : (0 : ℝ) < 1 + t₂ ^ 2 := by positivity
  have hd3 : (0 : ℝ) < 1 + t₃ ^ 2 := by positivity
  have hid :
      (1 + t₁ ^ 2) * (1 + t₂ ^ 2) * (1 + t₃ ^ 2) *
        ((t₂ / (1 + t₂ ^ 2) - t₁ / (1 + t₁ ^ 2)) *
          (t₃ ^ 3 / (1 + t₃ ^ 2) - t₁ ^ 3 / (1 + t₁ ^ 2)) -
         (t₂ ^ 3 / (1 + t₂ ^ 2) - t₁ ^ 3 / (1 + t₁ ^ 2)) *
          (t₃ / (1 + t₃ ^ 2) - t₁ / (1 + t₁ ^ 2))) =
      (t₂ - t₁) * (t₃ - t₁) * (t₃ - t₂) * (t₁ + t₂ + t₃ - t₁ * t₂ * t₃) := by
    field_simp [hd1.ne', hd2.ne', hd3.ne']
    ring
  have hd_ne : (1 + t₁ ^ 2) * (1 + t₂ ^ 2) * (1 + t₃ ^ 2) ≠ 0 := by positivity
  have hdiff_ne : (t₂ - t₁) * (t₃ - t₁) * (t₃ - t₂) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;> exact sub_ne_zero.mpr (Ne.symm ‹_›)
  constructor
  · intro h
    rw [h, mul_zero] at hid
    have h0 := (mul_eq_zero.mp hid.symm).resolve_left hdiff_ne
    linarith
  · intro h
    have h0 : (t₂ - t₁) * (t₃ - t₁) * (t₃ - t₂) * (t₁ + t₂ + t₃ - t₁ * t₂ * t₃) = 0 := by
      rw [h, sub_self, mul_zero]
    rw [h0] at hid
    exact (mul_eq_zero.mp hid).resolve_left hd_ne

private lemma exists_four_distinct_of_card_eq_four {α : Type*} [DecidableEq α] {F : Finset α}
    (hF : F.card = 4) :
    ∃ a b c d : α, a ∈ F ∧ b ∈ F ∧ c ∈ F ∧ d ∈ F ∧
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  have h1 : (0 : ℕ) < F.card := by omega
  obtain ⟨a, ha⟩ := Finset.card_pos.mp h1
  let F₁ := F.erase a
  have hF₁ : F₁.card = F.card - 1 := Finset.card_erase_of_mem ha
  have h2 : (0 : ℕ) < F₁.card := by omega
  obtain ⟨b, hb⟩ := Finset.card_pos.mp h2
  let F₂ := F₁.erase b
  have hF₂ : F₂.card = F₁.card - 1 := Finset.card_erase_of_mem hb
  have h3 : (0 : ℕ) < F₂.card := by omega
  obtain ⟨c, hc⟩ := Finset.card_pos.mp h3
  let F₃ := F₂.erase c
  have hF₃ : F₃.card = F₂.card - 1 := Finset.card_erase_of_mem hc
  have h4 : (0 : ℕ) < F₃.card := by omega
  obtain ⟨d, hd⟩ := Finset.card_pos.mp h4
  have hb' : b ≠ a ∧ b ∈ F := Finset.mem_erase.mp hb
  have hc' : c ≠ b ∧ c ∈ F₁ := Finset.mem_erase.mp hc
  have hc'' : c ≠ a ∧ c ∈ F := Finset.mem_erase.mp hc'.2
  have hd' : d ≠ c ∧ d ∈ F₂ := Finset.mem_erase.mp hd
  have hd'' : d ≠ b ∧ d ∈ F₁ := Finset.mem_erase.mp hd'.2
  have hd''' : d ≠ a ∧ d ∈ F := Finset.mem_erase.mp hd''.2
  exact ⟨a, b, c, d, ha, hb'.2, hc''.2, hd'''.2,
    hb'.1.symm, hc''.1.symm, hd'''.1.symm, hc'.1.symm, hd''.1.symm, hd'.1.symm⟩

private lemma nonCollinearFor_four_sylPt (T : Set ℝ) :
    NonCollinearFor 4 (sylPt '' T) := by
  classical
  intro A hA hAfin hAcard hcol
  have hFcard : hAfin.toFinset.card = 4 := by
    rw [← Set.ncard_eq_toFinset_card A hAfin]; exact hAcard
  obtain ⟨p₁, p₂, p₃, p₄, hp₁, hp₂, hp₃, hp₄, h12, h13, h14, h23, h24, h34⟩ :=
    exists_four_distinct_of_card_eq_four hFcard
  rw [Set.Finite.mem_toFinset] at hp₁ hp₂ hp₃ hp₄
  obtain ⟨t₁, _, rfl⟩ := hA hp₁
  obtain ⟨t₂, _, rfl⟩ := hA hp₂
  obtain ⟨t₃, _, rfl⟩ := hA hp₃
  obtain ⟨t₄, _, rfl⟩ := hA hp₄
  have ht12 : t₁ ≠ t₂ := fun h => h12 (congrArg sylPt h)
  have ht13 : t₁ ≠ t₃ := fun h => h13 (congrArg sylPt h)
  have ht14 : t₁ ≠ t₄ := fun h => h14 (congrArg sylPt h)
  have ht23 : t₂ ≠ t₃ := fun h => h23 (congrArg sylPt h)
  have ht24 : t₂ ≠ t₄ := fun h => h24 (congrArg sylPt h)
  have ht34 : t₃ ≠ t₄ := fun h => h34 (congrArg sylPt h)
  have hcol3 : Collinear ℝ ({sylPt t₁, sylPt t₂, sylPt t₃} : Set ℝ²) :=
    hcol.subset (by intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
                    rcases hx with rfl | rfl | rfl <;> assumption)
  have hcol4 : Collinear ℝ ({sylPt t₁, sylPt t₂, sylPt t₄} : Set ℝ²) :=
    hcol.subset (by intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
                    rcases hx with rfl | rfl | rfl <;> assumption)
  have heq3 : t₁ + t₂ + t₃ = t₁ * t₂ * t₃ := (collinear_sylPt_iff ht12 ht13 ht23).mp hcol3
  have heq4 : t₁ + t₂ + t₄ = t₁ * t₂ * t₄ := (collinear_sylPt_iff ht12 ht14 ht24).mp hcol4
  have hfac : (t₃ - t₄) * (1 - t₁ * t₂) = 0 := by linear_combination heq3 - heq4
  have hprod : 1 - t₁ * t₂ = 0 := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr ht34)
  have hsum : t₁ + t₂ = 0 := by linear_combination heq3 - t₃ * hprod
  have hsq : t₁ ^ 2 + 1 = 0 := by linear_combination t₁ * hsum + hprod
  linarith [sq_nonneg t₁]

/-! ### Part 3: Odd-order tangent construction on Sylvester's cubic -/

private noncomputable def theta (r : ℕ) (k : ℤ) : ℝ :=
  (k : ℝ) * Real.pi / (2 * (r : ℝ) + 1)

private noncomputable def tanPt (r : ℕ) (k : ℤ) : ℝ :=
  Real.tan (theta r k)

private def idxSet (r : ℕ) : Finset ℤ :=
  Finset.Icc (-(r : ℤ)) (r : ℤ)

private lemma idxSet_card (r : ℕ) : (idxSet r).card = 2 * r + 1 := by
  simp only [idxSet, Int.card_Icc]
  omega

private lemma theta_mem_Ioo {r : ℕ} {k : ℤ} (hk : k ∈ idxSet r) :
    theta r k ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  simp only [idxSet, Finset.mem_Icc] at hk
  have hkl : -(r : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
  have hku : (k : ℝ) ≤ (r : ℝ) := by exact_mod_cast hk.2
  have hden : (0 : ℝ) < 2 * (r : ℝ) + 1 := by positivity
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  simp only [Set.mem_Ioo, theta]
  constructor
  · rw [← neg_div, div_lt_div_iff₀ (by positivity : (0 : ℝ) < 2) hden]
    have h1 : -(2 * (r : ℝ) + 1) < 2 * (k : ℝ) := by linarith
    have h2 := mul_lt_mul_of_pos_right h1 hpi
    linarith
  · rw [div_lt_div_iff₀ hden (by positivity : (0 : ℝ) < 2)]
    have h1 : 2 * (k : ℝ) < 2 * (r : ℝ) + 1 := by linarith
    have h2 := mul_lt_mul_of_pos_right h1 hpi
    linarith

private lemma cos_theta_pos {r : ℕ} {k : ℤ} (hk : k ∈ idxSet r) :
    0 < Real.cos (theta r k) :=
  Real.cos_pos_of_mem_Ioo (theta_mem_Ioo hk)

private lemma theta_strictMono (r : ℕ) : StrictMono (theta r) := by
  intro a b hab
  have hpi : (0 : ℝ) < Real.pi / (2 * (r : ℝ) + 1) := by positivity [Real.pi_pos]
  have hab' : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
  simp only [theta, mul_div_assoc]
  exact mul_lt_mul_of_pos_right hab' hpi

private lemma tanPt_injOn (r : ℕ) : Set.InjOn (tanPt r) (idxSet r : Set ℤ) := by
  intro a ha b hb h
  have hmono : StrictMonoOn Real.tan (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :=
    Real.strictMonoOn_tan
  have htheta : theta r a = theta r b :=
    hmono.injOn (theta_mem_Ioo ha) (theta_mem_Ioo hb) h
  exact (theta_strictMono r).injective htheta

private lemma sylTan_injOn (r : ℕ) :
    Set.InjOn (fun k : ℤ => sylPt (tanPt r k)) (idxSet r : Set ℤ) := by
  intro a ha b hb h
  exact tanPt_injOn r ha hb (sylPt_injective h)

private lemma tan_add_triple {x y z : ℝ}
    (hx : Real.cos x ≠ 0) (hy : Real.cos y ≠ 0) (hz : Real.cos z ≠ 0) :
    Real.tan x + Real.tan y + Real.tan z - Real.tan x * Real.tan y * Real.tan z =
      Real.sin (x + y + z) / (Real.cos x * Real.cos y * Real.cos z) := by
  rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos,
    Real.sin_add, Real.sin_add, Real.cos_add]
  field_simp [hx, hy, hz]
  ring

private lemma collinear_sylTan_of_dvd {r : ℕ} {a b c : ℤ}
    (ha : a ∈ idxSet r) (hb : b ∈ idxSet r) (hc : c ∈ idxSet r)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (q : ℤ) (hq : a + b + c = q * (2 * (r : ℤ) + 1)) :
    Collinear ℝ ({sylPt (tanPt r a), sylPt (tanPt r b), sylPt (tanPt r c)} : Set ℝ²) := by
  have htab : tanPt r a ≠ tanPt r b := fun h => hab (tanPt_injOn r ha hb h)
  have htac : tanPt r a ≠ tanPt r c := fun h => hac (tanPt_injOn r ha hc h)
  have htbc : tanPt r b ≠ tanPt r c := fun h => hbc (tanPt_injOn r hb hc h)
  rw [collinear_sylPt_iff htab htac htbc]
  have hca : Real.cos (theta r a) ≠ 0 := (cos_theta_pos ha).ne'
  have hcb : Real.cos (theta r b) ≠ 0 := (cos_theta_pos hb).ne'
  have hcc : Real.cos (theta r c) ≠ 0 := (cos_theta_pos hc).ne'
  have hid := tan_add_triple hca hcb hcc
  have hsum : theta r a + theta r b + theta r c = (q : ℝ) * Real.pi := by
    have hq' : (a : ℝ) + (b : ℝ) + (c : ℝ) = (q : ℝ) * (2 * (r : ℝ) + 1) := by
      exact_mod_cast hq
    have hden : (2 * (r : ℝ) + 1) ≠ 0 := by positivity
    simp only [theta]
    rw [← add_div, ← add_div, ← add_mul, ← add_mul, hq', mul_right_comm,
      mul_div_cancel_right₀ _ hden]
  rw [hsum, Real.sin_int_mul_pi, zero_div] at hid
  change tanPt r a + tanPt r b + tanPt r c = tanPt r a * tanPt r b * tanPt r c
  simp only [tanPt]
  linarith

private def third (r : ℕ) (a b : ℤ) : ℤ :=
  if (r : ℤ) < a + b then (2 * (r : ℤ) + 1) - (a + b)
  else if a + b < -(r : ℤ) then -(2 * (r : ℤ) + 1) - (a + b)
  else -(a + b)

private lemma third_mem {r : ℕ} {a b : ℤ} (ha : a ∈ idxSet r) (hb : b ∈ idxSet r) :
    third r a b ∈ idxSet r := by
  simp only [idxSet, Finset.mem_Icc, third] at ha hb ⊢
  split_ifs <;> omega

private lemma third_sum_eq {r : ℕ} (a b : ℤ) :
    ∃ q : ℤ, a + b + third r a b = q * (2 * (r : ℤ) + 1) := by
  simp only [third]
  split_ifs
  · exact ⟨1, by ring⟩
  · exact ⟨-1, by ring⟩
  · exact ⟨0, by ring⟩

private lemma eq_of_sub_eq_mul_odd {r : ℕ} {x y q : ℤ}
    (hx : x ∈ idxSet r) (hy : y ∈ idxSet r) (h : x - y = q * (2 * (r : ℤ) + 1)) :
    x = y := by
  simp only [idxSet, Finset.mem_Icc] at hx hy
  have hpos : (0 : ℤ) ≤ 2 * (r : ℤ) + 1 := by omega
  have hq : q = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : q ≤ -1 := by omega
      have := mul_le_mul_of_nonneg_right hle hpos
      omega
    · have hge : 1 ≤ q := by omega
      have := mul_le_mul_of_nonneg_right hge hpos
      omega
  subst hq
  omega

private lemma odd_construction_lower (r : ℕ) :
    (2 * r + 1) * (2 * r + 1) ≤
      6 * numLinesWithPointsMax 3 (2 * r + 1) + 3 * (2 * r + 1) := by
  classical
  let I : Finset ℤ := idxSet r
  let m : ℕ := 2 * r + 1
  have hIcard : I.card = m := idxSet_card r
  let f : ℤ → ℝ² := fun k => sylPt (tanPt r k)
  let Sfin : Finset ℝ² := I.image f
  let S : Set ℝ² := (Sfin : Set ℝ²)
  have hSfin : S.Finite := Finset.finite_toSet Sfin
  have hScard : S.ncard = m := by
    rw [Set.ncard_coe_finset, Finset.card_image_of_injOn (sylTan_injOn r), hIcard]
  have hSnoncol : NonCollinearFor 4 S := by
    intro A hA hAfin hAcard
    refine nonCollinearFor_four_sylPt Set.univ A ?_ hAfin hAcard
    intro x hx
    have hx' : x ∈ Sfin := hA hx
    rcases Finset.mem_image.mp hx' with ⟨k, _, rfl⟩
    exact ⟨tanPt r k, trivial, rfl⟩
  let G : Finset (ℤ × ℤ) :=
    (I ×ˢ I).filter (fun p => p.1 ≠ p.2 ∧ p.1 ≠ third r p.1 p.2 ∧ p.2 ≠ third r p.1 p.2)
  let B₁ : Finset (ℤ × ℤ) := I.image (fun a => (a, a))
  let B₂ : Finset (ℤ × ℤ) := I.image (fun a => (a, third r a a))
  let B₃ : Finset (ℤ × ℤ) := I.image (fun b => (third r b b, b))
  have hcover : I ×ˢ I ⊆ G ∪ (B₁ ∪ (B₂ ∪ B₃)) := by
    intro p hp
    rcases p with ⟨a, b⟩
    simp only [Finset.mem_product] at hp
    by_cases h1 : a = b
    · subst h1
      exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp.1))
    · by_cases h2 : a = third r a b
      · obtain ⟨q₁, hq₁⟩ := third_sum_eq (r := r) a b
        obtain ⟨q₂, hq₂⟩ := third_sum_eq (r := r) a a
        have hb_eq : b = third r a a := by
          apply eq_of_sub_eq_mul_odd hp.2 (third_mem hp.1 hp.1) (q := q₁ - q₂)
          linarith
        subst hb_eq
        exact Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp.1)))
      · by_cases h3 : b = third r a b
        · obtain ⟨q₁, hq₁⟩ := third_sum_eq (r := r) a b
          obtain ⟨q₂, hq₂⟩ := third_sum_eq (r := r) b b
          have ha_eq : a = third r b b := by
            apply eq_of_sub_eq_mul_odd hp.1 (third_mem hp.2 hp.2) (q := q₁ - q₂)
            linarith
          subst ha_eq
          exact Finset.mem_union_right _
            (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp.2)))
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr hp, h1, h2, h3⟩)
  have hGcard : m * m ≤ G.card + 3 * m := by
    have h1 := Finset.card_le_card hcover
    have h2 : (G ∪ (B₁ ∪ (B₂ ∪ B₃))).card ≤ G.card + B₁.card + B₂.card + B₃.card := by
      have u1 := Finset.card_union_le G (B₁ ∪ (B₂ ∪ B₃))
      have u2 := Finset.card_union_le B₁ (B₂ ∪ B₃)
      have u3 := Finset.card_union_le B₂ B₃
      omega
    have hB1 : B₁.card ≤ m := (Finset.card_image_le).trans hIcard.le
    have hB2 : B₂.card ≤ m := (Finset.card_image_le).trans hIcard.le
    have hB3 : B₃.card ≤ m := (Finset.card_image_le).trans hIcard.le
    rw [Finset.card_product, hIcard] at h1
    omega
  have hLfin : (linesWithPointsFor 3 S).Finite := linesWithPointsFor_finite hSfin
  let Lfin : Finset (AffineSubspace ℝ ℝ²) := hLfin.toFinset
  let lineOf : ℤ × ℤ → AffineSubspace ℝ ℝ² :=
    fun p => affineSpan ℝ ({f p.1, f p.2} : Set ℝ²)
  have hmaps : ∀ p ∈ G, lineOf p ∈ Lfin := by
    intro p hp
    rcases p with ⟨a, b⟩
    simp only [G, Finset.mem_filter, Finset.mem_product] at hp
    rcases hp with ⟨⟨ha, hb⟩, hab, hac, hbc⟩
    let c := third r a b
    have hc : c ∈ I := third_mem ha hb
    obtain ⟨q, hq⟩ := third_sum_eq (r := r) a b
    have hfab : f a ≠ f b := fun h => hab (sylTan_injOn r ha hb h)
    have hfac : f a ≠ f c := fun h => hac (sylTan_injOn r ha hc h)
    have hfbc : f b ≠ f c := fun h => hbc (sylTan_injOn r hb hc h)
    have hcol : Collinear ℝ ({f a, f b, f c} : Set ℝ²) :=
      collinear_sylTan_of_dvd ha hb hc hab hac hbc q hq
    have hfc_mem : f c ∈ lineOf (a, b) :=
      hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hfab
    have hfa_mem : f a ∈ lineOf (a, b) := subset_affineSpan ℝ _ (by simp)
    have hfb_mem : f b ∈ lineOf (a, b) := subset_affineSpan ℝ _ (by simp)
    have hfaS : f a ∈ S := Finset.mem_image_of_mem f ha
    have hfbS : f b ∈ S := Finset.mem_image_of_mem f hb
    have hfcS : f c ∈ S := Finset.mem_image_of_mem f hc
    have hinter : ((lineOf (a, b) : Set ℝ²) ∩ S) = {f a, f b, f c} := by
      ext x
      constructor
      · rintro ⟨hxL, hxS⟩
        by_contra hnot
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
        let A : Set ℝ² := {x, f a, f b, f c}
        have hAsub : A ⊆ S := by
          intro y hy
          simp only [A, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
          rcases hy with rfl | rfl | rfl | rfl <;> assumption
        have hAfin : A.Finite := by simp [A]
        have hAcard : A.ncard = 4 := by
          simp only [A]
          rw [Set.ncard_insert_of_notMem (by simp [hnot.1, hnot.2.1, hnot.2.2]),
              Set.ncard_insert_of_notMem (by simp [hfab, hfac]),
              Set.ncard_insert_of_notMem (by simp [hfbc]),
              Set.ncard_singleton]
        have hAcol : Collinear ℝ A := by
          refine (collinear_coe_affineSpan_pair (f a) (f b)).subset ?_
          intro y hy
          simp only [A, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
          rcases hy with rfl | rfl | rfl | rfl <;> assumption
        exact hSnoncol A hAsub hAfin hAcard hAcol
      · intro hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl
        · exact ⟨hfa_mem, hfaS⟩
        · exact ⟨hfb_mem, hfbS⟩
        · exact ⟨hfc_mem, hfcS⟩
    have hncard3 : ((lineOf (a, b) : Set ℝ²) ∩ S).ncard = 3 := by
      rw [hinter,
          Set.ncard_insert_of_notMem (by simp [hfab, hfac]),
          Set.ncard_insert_of_notMem (by simp [hfbc]),
          Set.ncard_singleton]
    rw [Set.Finite.mem_toFinset]
    exact ⟨⟨f a, hfaS, f b, hfbS, hfab, rfl⟩, hncard3⟩
  have hfiber : ∀ L ∈ Lfin, (G.filter (fun p => lineOf p = L)).card ≤ 6 := by
    intro L hL
    have hL' : L ∈ linesWithPointsFor 3 S := (Set.Finite.mem_toFinset hLfin).mp hL
    let target : Finset (ℝ² × ℝ²) := (Sfin.filter (fun x => x ∈ L)).offDiag
    have hcoe : ((Sfin.filter (fun x => x ∈ L) : Finset ℝ²) : Set ℝ²) = (↑L ∩ S) := by
      ext x
      simp [S, and_comm]
    have htarget_card : target.card = 6 := by
      have hc : (Sfin.filter (fun x => x ∈ L)).card = 3 := by
        rw [← Set.ncard_coe_finset, hcoe]
        exact hL'.2
      simp only [target, Finset.offDiag_card, hc]
    rw [← htarget_card]
    refine Finset.card_le_card_of_injOn (fun p : ℤ × ℤ => (f p.1, f p.2)) ?_ ?_
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, G, Finset.mem_product] at hp
      rcases hp with ⟨⟨⟨ha, hb⟩, hab, _, _⟩, hline⟩
      simp only [Finset.mem_coe, target, Finset.mem_offDiag, Finset.mem_filter]
      refine ⟨⟨Finset.mem_image_of_mem f ha, ?_⟩, ⟨Finset.mem_image_of_mem f hb, ?_⟩, ?_⟩
      · rw [← hline]; exact subset_affineSpan ℝ _ (by simp)
      · rw [← hline]; exact subset_affineSpan ℝ _ (by simp)
      · exact fun h => hab (sylTan_injOn r ha hb h)
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, G, Finset.mem_product] at hp₁ hp₂
      rcases p₁ with ⟨a₁, b₁⟩
      rcases p₂ with ⟨a₂, b₂⟩
      simp only [Prod.mk.injEq] at heq ⊢
      exact ⟨sylTan_injOn r hp₁.1.1.1 hp₂.1.1.1 heq.1,
             sylTan_injOn r hp₁.1.1.2 hp₂.1.1.2 heq.2⟩
  have hG_le : G.card ≤ 6 * Lfin.card := by
    calc
      G.card = ∑ L ∈ Lfin, (G.filter (fun p => lineOf p = L)).card :=
        Finset.card_eq_sum_card_fiberwise hmaps
      _ ≤ ∑ _L ∈ Lfin, 6 := Finset.sum_le_sum hfiber
      _ = 6 * Lfin.card := by simp [mul_comm]
  have hL_le : Lfin.card ≤ numLinesWithPointsMax 3 m := by
    rw [← Set.ncard_eq_toFinset_card _ hLfin]
    exact le_csSup (bddAbove_numLinesWithPointsMax_three m) ⟨S, hScard, hSfin, hSnoncol, rfl⟩
  dsimp only [m] at hGcard hL_le
  omega

/-! ### Part 4: Adding one off-line point via the parabola trick -/

private def parab (u : ℝ) : ℝ² := mkPt u (u ^ 2)

private lemma parab_injective : Function.Injective parab := by
  intro u₁ u₂ h
  simpa [parab] using congrArg (fun x : ℝ² => x 0) h

private lemma not_collinear_parab_triple {u₁ u₂ u₃ : ℝ}
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃) :
    ¬ Collinear ℝ ({parab u₁, parab u₂, parab u₃} : Set ℝ²) := by
  rw [collinear_triple_iff_cross_zero]
  simp only [parab, mkPt_zero, mkPt_one]
  have hid :
      (u₂ - u₁) * (u₃ ^ 2 - u₁ ^ 2) - (u₂ ^ 2 - u₁ ^ 2) * (u₃ - u₁) =
        (u₂ - u₁) * (u₃ - u₁) * (u₃ - u₂) := by ring
  rw [hid]
  refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;> exact sub_ne_zero.mpr (Ne.symm ‹_›)

private lemma parab_on_line_card_le_two (N : ℕ) (p q : ℝ²)
    [DecidablePred (fun u : ℕ => parab (u : ℝ) ∈ affineSpan ℝ ({p, q} : Set ℝ²))] :
    ((Finset.range N).filter (fun u : ℕ =>
      parab (u : ℝ) ∈ affineSpan ℝ ({p, q} : Set ℝ²))).card ≤ 2 := by
  let T := (Finset.range N).filter (fun u : ℕ =>
    parab (u : ℝ) ∈ affineSpan ℝ ({p, q} : Set ℝ²))
  change T.card ≤ 2
  by_contra hgt
  have h3 : 3 ≤ T.card := by omega
  obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  let T₁ := T.erase u₁
  have hT1card : T₁.card = T.card - 1 := Finset.card_erase_of_mem hu₁
  have hT1 : 0 < T₁.card := by omega
  obtain ⟨u₂, hu₂⟩ := Finset.card_pos.mp hT1
  let T₂ := T₁.erase u₂
  have hT2card : T₂.card = T₁.card - 1 := Finset.card_erase_of_mem hu₂
  have hT2 : 0 < T₂.card := by omega
  obtain ⟨u₃, hu₃⟩ := Finset.card_pos.mp hT2
  have hu₂' : u₂ ≠ u₁ ∧ u₂ ∈ T := Finset.mem_erase.mp hu₂
  have hu₃' : u₃ ≠ u₂ ∧ u₃ ∈ T₁ := Finset.mem_erase.mp hu₃
  have hu₃'' : u₃ ≠ u₁ ∧ u₃ ∈ T := Finset.mem_erase.mp hu₃'.2
  have hm₁ : parab (u₁ : ℝ) ∈ affineSpan ℝ ({p, q} : Set ℝ²) := (Finset.mem_filter.mp hu₁).2
  have hm₂ : parab (u₂ : ℝ) ∈ affineSpan ℝ ({p, q} : Set ℝ²) := (Finset.mem_filter.mp hu₂'.2).2
  have hm₃ : parab (u₃ : ℝ) ∈ affineSpan ℝ ({p, q} : Set ℝ²) := (Finset.mem_filter.mp hu₃''.2).2
  have hcol : Collinear ℝ ({parab (u₁ : ℝ), parab (u₂ : ℝ), parab (u₃ : ℝ)} : Set ℝ²) := by
    refine (collinear_coe_affineSpan_pair p q).subset ?_
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  exact not_collinear_parab_triple
    (Nat.cast_injective.ne hu₂'.1.symm)
    (Nat.cast_injective.ne hu₃''.1.symm)
    (Nat.cast_injective.ne hu₃'.1.symm) hcol

private lemma exists_point_off_lines {S : Set ℝ²} (hS : S.Finite) :
    ∃ q : ℝ², q ∉ S ∧ ∀ p₁ ∈ S, ∀ p₂ ∈ S, p₁ ≠ p₂ → q ∉ affineSpan ℝ ({p₁, p₂} : Set ℝ²) := by
  classical
  let Sfin : Finset ℝ² := hS.toFinset
  let pairs : Finset (ℝ² × ℝ²) := Sfin.offDiag
  let N : ℕ := Sfin.card + 2 * pairs.card + 1
  let badS : Finset ℕ := (Finset.range N).filter (fun u : ℕ => parab (u : ℝ) ∈ Sfin)
  let badL : Finset ℕ := pairs.biUnion (fun x =>
    (Finset.range N).filter (fun u : ℕ => parab (u : ℝ) ∈ affineSpan ℝ ({x.1, x.2} : Set ℝ²)))
  have hbadS : badS.card ≤ Sfin.card := by
    refine Finset.card_le_card_of_injOn (fun u : ℕ => parab (u : ℝ)) ?_ ?_
    · intro u hu
      exact (Finset.mem_filter.mp hu).2
    · intro u₁ _ u₂ _ h
      exact Nat.cast_injective (parab_injective h)
  have hbadL : badL.card ≤ 2 * pairs.card := by
    calc
      badL.card ≤ ∑ x ∈ pairs,
          ((Finset.range N).filter (fun u : ℕ =>
            parab (u : ℝ) ∈ affineSpan ℝ ({x.1, x.2} : Set ℝ²))).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ pairs, 2 := Finset.sum_le_sum (fun x _ => parab_on_line_card_le_two N x.1 x.2)
      _ = 2 * pairs.card := by simp [mul_comm]
  have hbad : (badS ∪ badL).card < (Finset.range N).card := by
    have hu := Finset.card_union_le badS badL
    rw [Finset.card_range]
    omega
  have hne : ((Finset.range N) \ (badS ∪ badL)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : Finset.range N ⊆ badS ∪ badL := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have := Finset.card_le_card hsub
    omega
  obtain ⟨u, hu⟩ := hne
  rw [Finset.mem_sdiff, Finset.mem_union, not_or] at hu
  refine ⟨parab (u : ℝ), ?_, ?_⟩
  · intro hmem
    apply hu.2.1
    exact Finset.mem_filter.mpr ⟨hu.1, (Set.Finite.mem_toFinset hS).mpr hmem⟩
  · intro p₁ hp₁ p₂ hp₂ hpne hmem
    apply hu.2.2
    rw [Finset.mem_biUnion]
    refine ⟨(p₁, p₂), ?_, Finset.mem_filter.mpr ⟨hu.1, hmem⟩⟩
    simp only [pairs, Finset.mem_offDiag, Sfin, Set.Finite.mem_toFinset]
    exact ⟨hp₁, hp₂, hpne⟩

private lemma numLinesWithPointsMax_three_le_succ (n : ℕ) :
    numLinesWithPointsMax 3 n ≤ numLinesWithPointsMax 3 (n + 1) := by
  classical
  apply csSup_le'
  rintro c ⟨S, hScard, hSfin, hSnoncol, rfl⟩
  obtain ⟨q, hqS, hqL⟩ := exists_point_off_lines hSfin
  let S' : Set ℝ² := insert q S
  have hS'fin : S'.Finite := hSfin.insert q
  have hS'card : S'.ncard = n + 1 := by
    rw [Set.ncard_insert_of_notMem hqS hSfin, hScard]
  have hS'noncol : NonCollinearFor 4 S' := by
    intro A hA hAfin hAcard hcol
    by_cases hqA : q ∈ A
    · have hfin_diff : (A \ {q}).Finite := hAfin.subset Set.sdiff_subset
      have hdiff : (A \ {q}).ncard = 3 := by
        have h1 : A = insert q (A \ {q}) := (Set.insert_sdiff_self_of_mem hqA).symm
        have hnot : q ∉ A \ {q} := by simp
        have h2 := Set.ncard_insert_of_notMem hnot hfin_diff
        rw [← h1, hAcard] at h2
        omega
      let F := hfin_diff.toFinset
      have hFcard : F.card = 3 := by
        rw [← Set.ncard_eq_toFinset_card _ hfin_diff]
        exact hdiff
      obtain ⟨p₁, hp₁⟩ := Finset.card_pos.mp (by omega : 0 < F.card)
      have hFer : (F.erase p₁).card = F.card - 1 := Finset.card_erase_of_mem hp₁
      obtain ⟨p₂, hp₂⟩ := Finset.card_pos.mp (by omega : 0 < (F.erase p₁).card)
      have hp₂' : p₂ ≠ p₁ ∧ p₂ ∈ F := Finset.mem_erase.mp hp₂
      have hp₁' : p₁ ∈ A \ {q} := (Set.Finite.mem_toFinset _).mp hp₁
      have hp₂'' : p₂ ∈ A \ {q} := (Set.Finite.mem_toFinset _).mp hp₂'.2
      have hp₁S : p₁ ∈ S := by
        rcases hA hp₁'.1 with rfl | h
        · exact absurd rfl hp₁'.2
        · exact h
      have hp₂S : p₂ ∈ S := by
        rcases hA hp₂''.1 with rfl | h
        · exact absurd rfl hp₂''.2
        · exact h
      have hqmem : q ∈ affineSpan ℝ ({p₁, p₂} : Set ℝ²) :=
        hcol.mem_affineSpan_of_mem_of_ne hp₁'.1 hp₂''.1 hqA hp₂'.1.symm
      exact hqL p₁ hp₁S p₂ hp₂S hp₂'.1.symm hqmem
    · refine hSnoncol A ?_ hAfin hAcard hcol
      intro x hx
      rcases hA hx with rfl | hxS
      · exact absurd hx hqA
      · exact hxS
  have hLsub : linesWithPointsFor 3 S ⊆ linesWithPointsFor 3 S' := by
    rintro L ⟨⟨p, hp, p', hp', hne, rfl⟩, hncard⟩
    refine ⟨⟨p, Set.mem_insert_of_mem q hp, p', Set.mem_insert_of_mem q hp', hne, rfl⟩, ?_⟩
    have hinter : ((affineSpan ℝ ({p, p'} : Set ℝ²) : AffineSubspace ℝ ℝ²) : Set ℝ²) ∩ S' =
        ((affineSpan ℝ ({p, p'} : Set ℝ²) : AffineSubspace ℝ ℝ²) : Set ℝ²) ∩ S := by
      ext x
      simp only [Set.mem_inter_iff, SetLike.mem_coe, S', Set.mem_insert_iff]
      constructor
      · rintro ⟨hxL, rfl | hxS⟩
        · exact absurd hxL (hqL p hp p' hp' hne)
        · exact ⟨hxL, hxS⟩
      · rintro ⟨hxL, hxS⟩
        exact ⟨hxL, Or.inr hxS⟩
    rw [hinter]
    exact hncard
  have hncard_le : (linesWithPointsFor 3 S).ncard ≤ (linesWithPointsFor 3 S').ncard :=
    Set.ncard_le_ncard hLsub (linesWithPointsFor_finite hS'fin)
  exact hncard_le.trans
    (le_csSup (bddAbove_numLinesWithPointsMax_three (n + 1)) ⟨S', hS'card, hS'fin, hS'noncol, rfl⟩)

private lemma numLinesWithPointsMax_three_lower_real (n : ℕ) :
    (n : ℝ) ^ 2 / 6 - (n : ℝ) ≤ (numLinesWithPointsMax 3 n : ℝ) := by
  rcases Nat.even_or_odd' n with ⟨r, rfl | rfl⟩
  · cases r with
    | zero =>
      simp
    | succ r =>
      have hodd := odd_construction_lower r
      have hmono := numLinesWithPointsMax_three_le_succ (2 * r + 1)
      have heq : 2 * (r + 1) = (2 * r + 1) + 1 := by omega
      rw [heq]
      have hnat : (2 * r + 1) * (2 * r + 1) ≤
          6 * numLinesWithPointsMax 3 ((2 * r + 1) + 1) + 3 * (2 * r + 1) := by
        omega
      have hreal : ((2 * r + 1 : ℕ) : ℝ) * ((2 * r + 1 : ℕ) : ℝ) ≤
          6 * (numLinesWithPointsMax 3 ((2 * r + 1) + 1) : ℝ) +
            3 * ((2 * r + 1 : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at hreal ⊢
      linarith
  · have hodd := odd_construction_lower r
    have hreal : ((2 * r + 1 : ℕ) : ℝ) * ((2 * r + 1 : ℕ) : ℝ) ≤
        6 * (numLinesWithPointsMax 3 (2 * r + 1) : ℝ) + 3 * ((2 * r + 1 : ℕ) : ℝ) := by
      exact_mod_cast hodd
    push_cast at hreal ⊢
    linarith

end Helpers

theorem erdos_588.variants.sylvester :
    (fun n : ℕ ↦ (numLinesWithPointsMax 3 n : ℝ) - (n : ℝ) ^ 2 / 6) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun n => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_le, abs_of_nonneg (Nat.cast_nonneg n)]
  have hup := numLinesWithPointsMax_three_upper_real n
  have hlo := numLinesWithPointsMax_three_lower_real n
  constructor <;> linarith

theorem erdos_588.variants.three_lower :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      (1 / 6 - ε) * (n : ℝ) ^ 2 ≤ (numLinesWithPointsMax 3 n : ℝ) := by
  intro ε hε
  rw [Filter.eventually_atTop]
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun n hn => ?_⟩
  have hlo := numLinesWithPointsMax_three_lower_real n
  have hN_le : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 : 1 / ε < (n : ℝ) := lt_of_lt_of_le hN hN_le
  have h2 : 1 < ε * (n : ℝ) := by
    have := (div_lt_iff₀ hε).mp h1
    linarith
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have h3 : (n : ℝ) ≤ ε * (n : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_right h2.le hn_nonneg
    nlinarith
  linarith

theorem erdos_588.variants.three_not_isLittleO :
    ¬ (fun n : ℕ ↦ (numLinesWithPointsMax 3 n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  intro ho
  have h1 := ho.bound (show (0 : ℝ) < 1 / 12 by norm_num)
  have h2 := erdos_588.variants.three_lower (1 / 24) (by norm_num)
  have h3 : ∀ᶠ n : ℕ in atTop, 1 ≤ n := Filter.eventually_ge_atTop 1
  obtain ⟨n, ⟨hn1, hn2⟩, hn3⟩ := ((h1.and h2).and h3).exists
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (sq_nonneg _)] at hn1
  have hn_pos : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
  have hn_sq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  linarith

end Erdos588

