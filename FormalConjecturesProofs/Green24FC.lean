module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Zify

@[expose] public section

set_option autoImplicit false

open Filter

namespace Green24

noncomputable def max013AffineTranslates (n : ℕ) : ℕ :=
  sSup { k |
    ∃ A : Finset ℤ,
      A.card = n ∧
      k = ((A ×ˢ A).filter (fun (x, y) ↦ x ≠ y ∧ x + 3 * (y - x) ∈ A)).card
  }

private lemma four_mul_sum_min_le_sq :
    ∀ n : ℕ, 4 * ∑ j ∈ Finset.range n, min j (n - 1 - j) ≤ n ^ 2
  | 0 => by simp
  | 1 => by simp
  | n + 2 => by
    have ih := four_mul_sum_min_le_sq n
    have hstep :
        ∑ j ∈ Finset.range (n + 2), min j (n + 2 - 1 - j) =
        (∑ j ∈ Finset.range n, min j (n - 1 - j)) + n := by
      have hsub : n + 2 - 1 = n + 1 := rfl
      rw [hsub, Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [Nat.sub_self, Nat.min_zero, Nat.zero_min, add_zero]
      have hterm : ∀ j ∈ Finset.range n,
          min (j + 1) (n + 1 - (j + 1)) = min j (n - 1 - j) + 1 := by
        intro j hj
        rw [Finset.mem_range] at hj
        omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_range, smul_eq_mul, mul_one]
    rw [hstep]
    nlinarith

private lemma card_affine_le (A : Finset ℤ) :
    2 * ((A ×ˢ A).filter (fun (x, y) ↦ x ≠ y ∧ x + 3 * (y - x) ∈ A)).card ≤ A.card ^ 2 := by
  let L : ℤ → ℕ := fun y => (A.filter (· < y)).card
  let R : ℤ → ℕ := fun y => (A.filter (y < ·)).card
  have hsum :
      ((A ×ˢ A).filter (fun (x, y) ↦ x ≠ y ∧ x + 3 * (y - x) ∈ A)).card =
      ∑ y ∈ A, (A.filter (fun x ↦ x ≠ y ∧ x + 3 * (y - x) ∈ A)).card := by
    rw [Finset.card_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.card_filter]
  have hrow : ∀ y ∈ A,
      (A.filter (fun x ↦ x ≠ y ∧ x + 3 * (y - x) ∈ A)).card ≤ 2 * min (L y) (R y) := by
    intro y _
    let S1 := A.filter (fun x ↦ x < y ∧ x + 3 * (y - x) ∈ A)
    let S2 := A.filter (fun x ↦ y < x ∧ x + 3 * (y - x) ∈ A)
    have hsub : A.filter (fun x ↦ x ≠ y ∧ x + 3 * (y - x) ∈ A) ⊆ S1 ∪ S2 := by
      intro x hx
      simp only [S1, S2, Finset.mem_union, Finset.mem_filter] at hx ⊢
      rcases hx with ⟨hxA, hne, hz⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨hxA, hlt, hz⟩
      · exact Or.inr ⟨hxA, hgt, hz⟩
    have hS1_L : S1.card ≤ L y := Finset.card_le_card fun x hx => by
      simp only [S1, Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, hx.2.1⟩
    have hS1_R : S1.card ≤ R y := by
      refine Finset.card_le_card_of_injOn (fun x => x + 3 * (y - x)) ?_ ?_
      · intro x hx
        simp only [S1, Finset.mem_coe, Finset.mem_filter] at hx ⊢
        exact ⟨hx.2.2, by omega⟩
      · intro x₁ _ x₂ _ h
        dsimp only at h
        omega
    have hS2_R : S2.card ≤ R y := Finset.card_le_card fun x hx => by
      simp only [S2, Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, hx.2.1⟩
    have hS2_L : S2.card ≤ L y := by
      refine Finset.card_le_card_of_injOn (fun x => x + 3 * (y - x)) ?_ ?_
      · intro x hx
        simp only [S2, Finset.mem_coe, Finset.mem_filter] at hx ⊢
        exact ⟨hx.2.2, by omega⟩
      · intro x₁ _ x₂ _ h
        dsimp only at h
        omega
    have hcard : (A.filter (fun x ↦ x ≠ y ∧ x + 3 * (y - x) ∈ A)).card ≤ S1.card + S2.card :=
      le_trans (Finset.card_le_card hsub) (Finset.card_union_le S1 S2)
    omega
  have hLR : ∀ y ∈ A, L y + R y = A.card - 1 := by
    intro y hy
    have hunion : A.filter (· < y) ∪ A.filter (y < ·) = A.erase y := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro (⟨hxA, hlt⟩ | ⟨hxA, hgt⟩)
        · exact ⟨ne_of_lt hlt, hxA⟩
        · exact ⟨ne_of_gt hgt, hxA⟩
      · rintro ⟨hne, hxA⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨hxA, hlt⟩
        · exact Or.inr ⟨hxA, hgt⟩
    have hdisj : Disjoint (A.filter (· < y)) (A.filter (y < ·)) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
    calc L y + R y
        = (A.filter (· < y) ∪ A.filter (y < ·)).card := (Finset.card_union_of_disjoint hdisj).symm
      _ = (A.erase y).card := by rw [hunion]
      _ = A.card - 1 := Finset.card_erase_of_mem hy
  have hL_lt : ∀ y ∈ A, L y < A.card := by
    intro y hy
    have hpos : 0 < A.card := Finset.card_pos.mpr ⟨y, hy⟩
    have h := hLR y hy
    omega
  have hL_mono : ∀ y₁ ∈ A, ∀ y₂ ∈ A, y₁ < y₂ → L y₁ < L y₂ := by
    intro y₁ hy₁ y₂ _ hlt
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun x hx => ?_, fun heq => ?_⟩
    · simp only [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, lt_trans hx.2 hlt⟩
    · have hmem : y₁ ∈ A.filter (· < y₂) := Finset.mem_filter.mpr ⟨hy₁, hlt⟩
      rw [← heq, Finset.mem_filter] at hmem
      exact lt_irrefl y₁ hmem.2
  have hL_inj : Set.InjOn L A := by
    intro y₁ hy₁ y₂ hy₂ heq
    rcases lt_trichotomy y₁ y₂ with hlt | rfl | hgt
    · exact absurd heq (ne_of_lt (hL_mono y₁ hy₁ y₂ hy₂ hlt))
    · rfl
    · exact absurd heq.symm (ne_of_lt (hL_mono y₂ hy₂ y₁ hy₁ hgt))
  have hL_img : A.image L = Finset.range A.card := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro k hk
      rcases Finset.mem_image.mp hk with ⟨y, hy, rfl⟩
      exact Finset.mem_range.mpr (hL_lt y hy)
    · rw [Finset.card_range, Finset.card_image_of_injOn hL_inj]
  have hsum_bound :
      2 * ((A ×ˢ A).filter (fun (x, y) ↦ x ≠ y ∧ x + 3 * (y - x) ∈ A)).card ≤
      4 * ∑ y ∈ A, min (L y) (A.card - 1 - L y) := by
    rw [hsum]
    have h1 : ∑ y ∈ A, (A.filter (fun x ↦ x ≠ y ∧ x + 3 * (y - x) ∈ A)).card ≤
        ∑ y ∈ A, 2 * min (L y) (A.card - 1 - L y) := by
      refine Finset.sum_le_sum fun y hy => ?_
      have hR : R y = A.card - 1 - L y := by
        have h := hLR y hy
        omega
      rw [← hR]
      exact hrow y hy
    rw [← Finset.mul_sum] at h1
    omega
  have hsum_eq :
      ∑ y ∈ A, min (L y) (A.card - 1 - L y) =
      ∑ j ∈ Finset.range A.card, min j (A.card - 1 - j) := by
    rw [← hL_img, Finset.sum_image (fun x hx y hy h => hL_inj hx hy h)]
  rw [hsum_eq] at hsum_bound
  exact le_trans hsum_bound (four_mul_sum_min_le_sq A.card)

private lemma max013_set_bddAbove (n : ℕ) :
    BddAbove { k |
      ∃ A : Finset ℤ,
        A.card = n ∧
        k = ((A ×ˢ A).filter (fun (x, y) ↦ x ≠ y ∧ x + 3 * (y - x) ∈ A)).card
    } := by
  refine ⟨n ^ 2 / 2, ?_⟩
  rintro k ⟨A, hA, rfl⟩
  have h := card_affine_le A
  rw [hA] at h
  omega

private lemma max013_le_half_sq (n : ℕ) :
    2 * max013AffineTranslates n ≤ n ^ 2 := by
  let A : Finset ℤ := (Finset.range n).image Int.ofNat
  have hA : A.card = n := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => Int.ofNat.inj h), Finset.card_range]
  have hne : { k |
      ∃ A : Finset ℤ,
        A.card = n ∧
        k = ((A ×ˢ A).filter (fun (x, y) ↦ x ≠ y ∧ x + 3 * (y - x) ∈ A)).card
    }.Nonempty :=
    ⟨((A ×ˢ A).filter (fun (x, y) ↦ x ≠ y ∧ x + 3 * (y - x) ∈ A)).card, A, hA, rfl⟩
  have hle : max013AffineTranslates n ≤ n ^ 2 / 2 := by
    refine csSup_le hne ?_
    rintro k ⟨B, hB, rfl⟩
    have h := card_affine_le B
    rw [hB] at h
    omega
  omega

private lemma lower_bound_nat (n : ℕ) :
    (n / 3) * (n / 3) - (n / 3) ≤ max013AffineTranslates n := by
  let m := n / 3
  let A : Finset ℤ := (Finset.range n).image Int.ofNat
  have hA : A.card = n := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => Int.ofNat.inj h), Finset.card_range]
  have hmemA : ∀ k : ℕ, k < n → (k : ℤ) ∈ A := fun k hk =>
    Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩
  let φ : ℕ × ℕ → ℤ × ℤ := fun p => (3 * (p.1 : ℤ), 2 * (p.1 : ℤ) + (p.2 : ℤ))
  have hcard :
      m * m - m ≤ ((A ×ˢ A).filter (fun (x, y) ↦ x ≠ y ∧ x + 3 * (y - x) ∈ A)).card := by
    have hoff : m * m - m = (Finset.range m).offDiag.card := by
      rw [Finset.offDiag_card, Finset.card_range]
    rw [hoff]
    refine Finset.card_le_card_of_injOn φ ?_ ?_
    · rintro ⟨u, v⟩ huv
      simp only [Finset.mem_coe, Finset.mem_offDiag, Finset.mem_range] at huv
      rcases huv with ⟨hu, hv, hne⟩
      simp only [φ, Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨?_, ?_⟩, by omega, ?_⟩
      · have h1 : (3 * (u : ℤ)) = ((3 * u : ℕ) : ℤ) := by push_cast; rfl
        rw [h1]
        exact hmemA (3 * u) (by omega)
      · have h2 : (2 * (u : ℤ) + (v : ℤ)) = ((2 * u + v : ℕ) : ℤ) := by push_cast; rfl
        rw [h2]
        exact hmemA (2 * u + v) (by omega)
      · have h3 : 3 * (u : ℤ) + 3 * (2 * (u : ℤ) + (v : ℤ) - 3 * (u : ℤ)) = ((3 * v : ℕ) : ℤ) := by
          push_cast; omega
        rw [h3]
        exact hmemA (3 * v) (by omega)
    · rintro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h
      simp only [φ, Prod.mk.injEq] at h
      exact Prod.ext (by omega) (by omega)
  exact le_trans hcard (le_csSup (max013_set_bddAbove n) ⟨A, hA, rfl⟩)

namespace variants

noncomputable def gamma : ℝ :=
  limsup (fun n : ℕ => (max013AffineTranslates n : ℝ) / ((n : ℝ)^2)) atTop

private lemma ratio_nonneg (n : ℕ) :
    0 ≤ (max013AffineTranslates n : ℝ) / ((n : ℝ) ^ 2) := by
  positivity

private lemma ratio_le_half (n : ℕ) :
    (max013AffineTranslates n : ℝ) / ((n : ℝ) ^ 2) ≤ 1 / 2 := by
  by_cases hn : n = 0
  · subst hn
    norm_num
  · have hpos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    have hnat : 2 * max013AffineTranslates n ≤ n ^ 2 := max013_le_half_sq n
    have hreal : 2 * (max013AffineTranslates n : ℝ) ≤ (n : ℝ) ^ 2 := by
      exact_mod_cast hnat
    rw [div_le_iff₀ hpos]
    linarith

theorem upper_HL : gamma ≤ 3/4 := by
  unfold gamma
  refine Filter.limsup_le_of_le ?_ ?_
  · exact Filter.IsBoundedUnder.isCoboundedUnder_le
      ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall ratio_nonneg)⟩
  · exact Filter.Eventually.of_forall fun n =>
      le_trans (ratio_le_half n) (by norm_num)

theorem lower_HL : gamma ≥ 1/12 := by
  unfold gamma
  refine Filter.le_limsup_of_frequently_le ?_ ?_
  · refine (Filter.eventually_atTop.mpr ⟨27, fun n hn => ?_⟩).frequently
    have hpos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    have hnat : n ^ 2 ≤ 12 * max013AffineTranslates n := by
      have h1 := lower_bound_nat n
      set m := n / 3
      have hm : 9 ≤ m := by omega
      have hnm : n ≤ 3 * m + 2 := by omega
      have hsub : m ≤ m * m := Nat.le_mul_self m
      have h2 : n ^ 2 ≤ 12 * (m * m - m) := by
        zify [hsub]
        nlinarith
      omega
    have hreal : (n : ℝ) ^ 2 ≤ 12 * (max013AffineTranslates n : ℝ) := by
      exact_mod_cast hnat
    rw [le_div_iff₀ hpos]
    linarith
  · exact ⟨1 / 2, Filter.eventually_map.mpr (Filter.Eventually.of_forall ratio_le_half)⟩

end variants

end Green24

