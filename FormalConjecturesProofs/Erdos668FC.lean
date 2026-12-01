module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Sym
public import Mathlib.Geometry.Euclidean.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import FormalConjecturesProofs.Geometry2dDefs
public import FormalConjecturesProofs.MetricDefs

@[expose] public section

open Filter Finset
open scoped EuclideanGeometry

namespace Erdos90

noncomputable def unitDistanceCounts (n : ℕ) : Set ℕ :=
  {unitDistNum points | (points : Finset ℝ²) (_ : points.card = n)}

noncomputable def maxUnitDistances (n : ℕ) : ℕ :=
  sSup (unitDistanceCounts n)

end Erdos90

namespace Erdos668

open Erdos90

section Helpers

private noncomputable def pt (x y : ℝ) : ℝ² :=
  WithLp.toLp 2 ![x, y]

@[simp]
private lemma pt_zero (x y : ℝ) : pt x y 0 = x := rfl

@[simp]
private lemma pt_one (x y : ℝ) : pt x y 1 = y := rfl

private lemma ext_R2 {u v : ℝ²} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma dist_sq_eq (u v : ℝ²) :
    dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
  simp [Real.dist_eq]

private lemma dist_eq_one_iff (u v : ℝ²) :
    dist u v = 1 ↔ (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 = 1 := by
  constructor
  · intro h
    rw [← dist_sq_eq, h]
    norm_num
  · intro h
    rw [← dist_sq_eq] at h
    nlinarith only [h, dist_nonneg (x := u) (y := v)]

private noncomputable def a₀ : ℝ² := pt (1 / 2) (Real.sqrt 3 / 2)
private noncomputable def b₀ : ℝ² := pt 0 0
private noncomputable def c₀ : ℝ² := pt 1 0
private noncomputable def d₀ : ℝ² := pt (1 / 2) (-(Real.sqrt 3 / 2))

private lemma sq_sqrt_three : Real.sqrt 3 ^ 2 = 3 :=
  Real.sq_sqrt (by norm_num)

private lemma sq_half_sqrt_three : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
  rw [div_pow, sq_sqrt_three]
  norm_num

private lemma sqrt_three_pos : 0 < Real.sqrt 3 :=
  Real.sqrt_pos.mpr (by norm_num)

private lemma dist_a₀_b₀ : dist a₀ b₀ = 1 := by
  rw [dist_eq_one_iff]
  simp only [a₀, b₀, pt_zero, pt_one, sub_zero]
  rw [sq_half_sqrt_three]
  norm_num

private lemma dist_a₀_c₀ : dist a₀ c₀ = 1 := by
  rw [dist_eq_one_iff]
  simp only [a₀, c₀, pt_zero, pt_one, sub_zero]
  rw [sq_half_sqrt_three]
  norm_num

private lemma dist_b₀_c₀ : dist b₀ c₀ = 1 := by
  rw [dist_eq_one_iff]
  simp only [b₀, c₀, pt_zero, pt_one]
  norm_num

private lemma dist_b₀_d₀ : dist b₀ d₀ = 1 := by
  rw [dist_eq_one_iff]
  simp only [b₀, d₀, pt_zero, pt_one, zero_sub, neg_neg]
  rw [sq_half_sqrt_three]
  norm_num

private lemma dist_c₀_d₀ : dist c₀ d₀ = 1 := by
  rw [dist_eq_one_iff]
  simp only [c₀, d₀, pt_zero, pt_one, zero_sub, neg_neg]
  rw [sq_half_sqrt_three]
  norm_num

private lemma dist_a₀_d₀_ne_one : dist a₀ d₀ ≠ 1 := by
  intro h
  rw [dist_eq_one_iff] at h
  simp only [a₀, d₀, pt_zero, pt_one] at h
  have h1 : (Real.sqrt 3 / 2 - -(Real.sqrt 3 / 2)) ^ 2 = Real.sqrt 3 ^ 2 := by ring
  rw [h1, sq_sqrt_three] at h
  norm_num at h

private lemma a₀_ne_b₀ : a₀ ≠ b₀ := by
  intro h
  have h1 := congrArg (fun p : ℝ² => p 0) h
  simp [a₀, b₀] at h1

private lemma a₀_ne_c₀ : a₀ ≠ c₀ := by
  intro h
  have h1 := congrArg (fun p : ℝ² => p 0) h
  simp [a₀, c₀] at h1

private lemma a₀_ne_d₀ : a₀ ≠ d₀ := by
  intro h
  have h1 := congrArg (fun p : ℝ² => p 1) h
  simp [a₀, d₀] at h1
  linarith [sqrt_three_pos]

private lemma b₀_ne_c₀ : b₀ ≠ c₀ := by
  intro h
  have h1 := congrArg (fun p : ℝ² => p 0) h
  simp [b₀, c₀] at h1

private lemma b₀_ne_d₀ : b₀ ≠ d₀ := by
  intro h
  have h1 := congrArg (fun p : ℝ² => p 0) h
  simp [b₀, d₀] at h1

private lemma c₀_ne_d₀ : c₀ ≠ d₀ := by
  intro h
  have h1 := congrArg (fun p : ℝ² => p 0) h
  simp [c₀, d₀] at h1

private lemma card_diamond₀ : ({a₀, b₀, c₀, d₀} : Finset ℝ²).card = 4 := by
  simp [a₀_ne_b₀, a₀_ne_c₀, a₀_ne_d₀, b₀_ne_c₀, b₀_ne_d₀, c₀_ne_d₀]

private lemma dist_out_mk {X : Type*} [MetricSpace X] (x y : X) :
    dist (s(x, y)).out.1 (s(x, y)).out.2 = dist x y := by
  have h : s((s(x, y)).out.1, (s(x, y)).out.2) = s(x, y) := Quot.out_eq s(x, y)
  rw [Sym2.eq_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, dist_comm]

private lemma dist_out_map_isometry {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (f : X ≃ᵢ Y) (p : Sym2 X) :
    dist (Sym2.map f p).out.1 (Sym2.map f p).out.2 = dist p.out.1 p.out.2 := by
  induction p using Sym2.ind with
  | _ x y =>
    change dist (s(f x, f y)).out.1 (s(f x, f y)).out.2 = dist (s(x, y)).out.1 (s(x, y)).out.2
    rw [dist_out_mk, dist_out_mk, f.dist_eq]

private lemma sym2_map_isometry_injective {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (f : X ≃ᵢ Y) : Function.Injective (Sym2.map f) := by
  intro p q h
  have h' := congrArg (Sym2.map f.symm) h
  simpa [Sym2.map_map] using h'

private lemma unitDistNum_image_isometry (f : ℝ² ≃ᵢ ℝ²) (s : Finset ℝ²) :
    unitDistNum (s.image f) = unitDistNum s := by
  classical
  unfold unitDistNum
  have hset :
      {q ∈ (s.image f).sym2 | dist q.out.1 q.out.2 = 1} =
      ({p ∈ s.sym2 | dist p.out.1 p.out.2 = 1}).image (Sym2.map f) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_sym2_iff]
    constructor
    · rintro ⟨hq, hd⟩
      induction q using Sym2.ind with
      | _ u v =>
        obtain ⟨x, hx, hfx⟩ : ∃ x ∈ s, f x = u := hq u (Sym2.mem_mk_left u v)
        obtain ⟨y, hy, hfy⟩ : ∃ y ∈ s, f y = v := hq v (Sym2.mem_mk_right u v)
        subst hfx hfy
        refine ⟨s(x, y), ⟨?_, ?_⟩, rfl⟩
        · intro z hz
          rw [Sym2.mem_iff] at hz
          rcases hz with rfl | rfl <;> assumption
        · simpa [dist_out_mk, f.dist_eq] using hd
    · rintro ⟨p, ⟨hp, hd⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · intro z hz
        rw [Sym2.mem_map] at hz
        rcases hz with ⟨w, hw, rfl⟩
        exact ⟨w, hp w hw, rfl⟩
      · rw [dist_out_map_isometry]
        exact hd
  rw [hset, Finset.card_image_of_injective _ (sym2_map_isometry_injective f)]

private lemma unitDistNum_eq_of_isometry_image (f : ℝ² ≃ᵢ ℝ²) (A B : Finset ℝ²)
    (h : f '' (A : Set ℝ²) = (B : Set ℝ²)) :
    unitDistNum B = unitDistNum A := by
  classical
  have hAB : A.image f = B := by
    apply Finset.coe_injective
    simpa [Finset.coe_image] using h
  rw [← hAB, unitDistNum_image_isometry]

private lemma card_eq_four_exists {α : Type*} [DecidableEq α] {s : Finset α} (hs : s.card = 4) :
    ∃ x₁ x₂ x₃ x₄ : α,
      x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₁ ≠ x₄ ∧ x₂ ≠ x₃ ∧ x₂ ≠ x₄ ∧ x₃ ≠ x₄ ∧
      s = {x₁, x₂, x₃, x₄} := by
  obtain ⟨x₁, t, hx₁, rfl, ht⟩ := Finset.card_eq_succ.mp hs
  obtain ⟨x₂, x₃, x₄, h23, h24, h34, rfl⟩ := Finset.card_eq_three.mp ht
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx₁
  exact ⟨x₁, x₂, x₃, x₄, hx₁.1, hx₁.2.1, hx₁.2.2, h23, h24, h34, rfl⟩

private lemma pair_ne_of_ne {α : Type*} {a b c d : α}
    (h : ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c))) : s(a, b) ≠ s(c, d) := by
  intro heq
  rw [Sym2.eq_iff] at heq
  exact h heq

private lemma pairs_of_four_subset {x₁ x₂ x₃ x₄ : ℝ²} :
    {p ∈ ({x₁, x₂, x₃, x₄} : Finset ℝ²).sym2 | dist p.out.1 p.out.2 = 1} =
    {p ∈ ({s(x₁, x₂), s(x₁, x₃), s(x₁, x₄), s(x₂, x₃), s(x₂, x₄), s(x₃, x₄)} : Finset (Sym2 ℝ²)) |
      dist p.out.1 p.out.2 = 1} := by
  ext p
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hp, hd⟩
    refine ⟨?_, hd⟩
    induction p using Sym2.ind with
    | _ u v =>
      rw [dist_out_mk] at hd
      have huv : u ≠ v := by
        intro h
        subst h
        simp at hd
      rw [Finset.mem_sym2_iff] at hp
      have hu : u ∈ ({x₁, x₂, x₃, x₄} : Finset ℝ²) := hp u (Sym2.mem_mk_left u v)
      have hv : v ∈ ({x₁, x₂, x₃, x₄} : Finset ℝ²) := hp v (Sym2.mem_mk_right u v)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv ⊢
      rcases hu with rfl | rfl | rfl | rfl <;>
      rcases hv with rfl | rfl | rfl | rfl
      all_goals
        first
        | exact (huv rfl).elim
        | simp [Sym2.eq_swap]
  · rintro ⟨hp, hd⟩
    refine ⟨?_, hd⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [Finset.mem_sym2_iff]; intro z hz; rw [Sym2.mem_iff] at hz;
       rcases hz with rfl | rfl <;> simp)

private lemma card_six_pairs {α : Type*} [DecidableEq α] {x₁ x₂ x₃ x₄ : α}
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h14 : x₁ ≠ x₄)
    (h23 : x₂ ≠ x₃) (h24 : x₂ ≠ x₄) (h34 : x₃ ≠ x₄) :
    ({s(x₁, x₂), s(x₁, x₃), s(x₁, x₄), s(x₂, x₃), s(x₂, x₄), s(x₃, x₄)} :
      Finset (Sym2 α)).card = 6 := by
  have ne1 : s(x₁, x₂) ≠ s(x₁, x₃) := pair_ne_of_ne (by tauto)
  have ne2 : s(x₁, x₂) ≠ s(x₁, x₄) := pair_ne_of_ne (by tauto)
  have ne3 : s(x₁, x₂) ≠ s(x₂, x₃) := pair_ne_of_ne (by tauto)
  have ne4 : s(x₁, x₂) ≠ s(x₂, x₄) := pair_ne_of_ne (by tauto)
  have ne5 : s(x₁, x₂) ≠ s(x₃, x₄) := pair_ne_of_ne (by tauto)
  have ne6 : s(x₁, x₃) ≠ s(x₁, x₄) := pair_ne_of_ne (by tauto)
  have ne7 : s(x₁, x₃) ≠ s(x₂, x₃) := pair_ne_of_ne (by tauto)
  have ne8 : s(x₁, x₃) ≠ s(x₂, x₄) := pair_ne_of_ne (by tauto)
  have ne9 : s(x₁, x₃) ≠ s(x₃, x₄) := pair_ne_of_ne (by tauto)
  have ne10 : s(x₁, x₄) ≠ s(x₂, x₃) := pair_ne_of_ne (by tauto)
  have ne11 : s(x₁, x₄) ≠ s(x₂, x₄) := pair_ne_of_ne (by tauto)
  have ne12 : s(x₁, x₄) ≠ s(x₃, x₄) := pair_ne_of_ne (by tauto)
  have ne13 : s(x₂, x₃) ≠ s(x₂, x₄) := pair_ne_of_ne (by tauto)
  have ne14 : s(x₂, x₃) ≠ s(x₃, x₄) := pair_ne_of_ne (by tauto)
  have ne15 : s(x₂, x₄) ≠ s(x₃, x₄) := pair_ne_of_ne (by tauto)
  simp [ne1, ne2, ne3, ne4, ne5, ne6, ne7, ne8, ne9, ne10, ne11, ne12, ne13, ne14, ne15]

private lemma unitDistNum_diamond₀ : unitDistNum {a₀, b₀, c₀, d₀} = 5 := by
  classical
  unfold unitDistNum
  rw [pairs_of_four_subset]
  have hcard := card_six_pairs a₀_ne_b₀ a₀_ne_c₀ a₀_ne_d₀ b₀_ne_c₀ b₀_ne_d₀ c₀_ne_d₀
  set T : Finset (Sym2 ℝ²) :=
    {s(a₀, b₀), s(a₀, c₀), s(a₀, d₀), s(b₀, c₀), s(b₀, d₀), s(c₀, d₀)}
  have hfilt :
      {p ∈ T | dist p.out.1 p.out.2 = 1} = T.erase s(a₀, d₀) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_erase, T, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hp, hd⟩
      refine ⟨?_, hp⟩
      rintro rfl
      rw [dist_out_mk] at hd
      exact dist_a₀_d₀_ne_one hd
    · rintro ⟨hne, hp⟩
      refine ⟨hp, ?_⟩
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [dist_out_mk]; exact dist_a₀_b₀
      · rw [dist_out_mk]; exact dist_a₀_c₀
      · exact (hne rfl).elim
      · rw [dist_out_mk]; exact dist_b₀_c₀
      · rw [dist_out_mk]; exact dist_b₀_d₀
      · rw [dist_out_mk]; exact dist_c₀_d₀
  rw [hfilt, Finset.card_erase_of_mem (by simp [T]), hcard]

private lemma no_unit_K4 (x y z w : ℝ²)
    (hxy : dist x y = 1) (hxz : dist x z = 1) (hxw : dist x w = 1)
    (hyz : dist y z = 1) (hyw : dist y w = 1) (hzw : dist z w = 1) : False := by
  rw [dist_eq_one_iff] at hxy hxz hxw hyz hyw hzw
  set u₀ : ℝ := y 0 - x 0
  set u₁ : ℝ := y 1 - x 1
  set v₀ : ℝ := z 0 - x 0
  set v₁ : ℝ := z 1 - x 1
  set t₀ : ℝ := w 0 - x 0
  set t₁ : ℝ := w 1 - x 1
  have hu : u₀ ^ 2 + u₁ ^ 2 = 1 := by
    have h : (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 = u₀ ^ 2 + u₁ ^ 2 := by simp [u₀, u₁]; ring
    linarith only [h, hxy]
  have hv : v₀ ^ 2 + v₁ ^ 2 = 1 := by
    have h : (x 0 - z 0) ^ 2 + (x 1 - z 1) ^ 2 = v₀ ^ 2 + v₁ ^ 2 := by simp [v₀, v₁]; ring
    linarith only [h, hxz]
  have ht : t₀ ^ 2 + t₁ ^ 2 = 1 := by
    have h : (x 0 - w 0) ^ 2 + (x 1 - w 1) ^ 2 = t₀ ^ 2 + t₁ ^ 2 := by simp [t₀, t₁]; ring
    linarith only [h, hxw]
  have huv : u₀ * v₀ + u₁ * v₁ = 1 / 2 := by
    have h : (y 0 - z 0) ^ 2 + (y 1 - z 1) ^ 2 =
        (u₀ ^ 2 + u₁ ^ 2) + (v₀ ^ 2 + v₁ ^ 2) - 2 * (u₀ * v₀ + u₁ * v₁) := by
      simp [u₀, u₁, v₀, v₁]; ring
    linarith only [h, hyz, hu, hv]
  have hut : u₀ * t₀ + u₁ * t₁ = 1 / 2 := by
    have h : (y 0 - w 0) ^ 2 + (y 1 - w 1) ^ 2 =
        (u₀ ^ 2 + u₁ ^ 2) + (t₀ ^ 2 + t₁ ^ 2) - 2 * (u₀ * t₀ + u₁ * t₁) := by
      simp [u₀, u₁, t₀, t₁]; ring
    linarith only [h, hyw, hu, ht]
  have hvt : v₀ * t₀ + v₁ * t₁ = 1 / 2 := by
    have h : (z 0 - w 0) ^ 2 + (z 1 - w 1) ^ 2 =
        (v₀ ^ 2 + v₁ ^ 2) + (t₀ ^ 2 + t₁ ^ 2) - 2 * (v₀ * t₀ + v₁ * t₁) := by
      simp [v₀, v₁, t₀, t₁]; ring
    linarith only [h, hzw, hv, ht]
  set A : ℝ := v₀ * t₁ - v₁ * t₀
  set B : ℝ := t₀ * u₁ - t₁ * u₀
  set C : ℝ := u₀ * v₁ - u₁ * v₀
  have hlin0 : A * u₀ + B * v₀ + C * t₀ = 0 := by simp [A, B, C]; ring
  have hlin1 : A * u₁ + B * v₁ + C * t₁ = 0 := by simp [A, B, C]; ring
  have hgram :
      (A * u₀ + B * v₀ + C * t₀) ^ 2 + (A * u₁ + B * v₁ + C * t₁) ^ 2 =
      A ^ 2 * (u₀ ^ 2 + u₁ ^ 2) + B ^ 2 * (v₀ ^ 2 + v₁ ^ 2) + C ^ 2 * (t₀ ^ 2 + t₁ ^ 2) +
        2 * A * B * (u₀ * v₀ + u₁ * v₁) + 2 * A * C * (u₀ * t₀ + u₁ * t₁) +
        2 * B * C * (v₀ * t₀ + v₁ * t₁) := by ring
  have hquad : A ^ 2 + B ^ 2 + C ^ 2 + A * B + A * C + B * C = 0 := by
    rw [hlin0, hlin1, hu, hv, ht, huv, hut, hvt] at hgram
    linarith only [hgram]
  have hsum :
      (A + B + C) ^ 2 + A ^ 2 + B ^ 2 + C ^ 2 =
      2 * (A ^ 2 + B ^ 2 + C ^ 2 + A * B + A * C + B * C) := by ring
  have hCsq : C ^ 2 = (u₀ ^ 2 + u₁ ^ 2) * (v₀ ^ 2 + v₁ ^ 2) - (u₀ * v₀ + u₁ * v₁) ^ 2 := by
    simp [C]; ring
  rw [hu, hv, huv] at hCsq
  have h1 : 0 ≤ (A + B + C) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ A ^ 2 := sq_nonneg _
  have h3 : 0 ≤ B ^ 2 := sq_nonneg _
  linarith only [hsum, hquad, hCsq, h1, h2, h3]

private lemma unitDistNum_le_five {B : Finset ℝ²} (hB : B.card = 4) :
    unitDistNum B ≤ 5 := by
  classical
  obtain ⟨x₁, x₂, x₃, x₄, h12, h13, h14, h23, h24, h34, rfl⟩ := card_eq_four_exists hB
  unfold unitDistNum
  rw [pairs_of_four_subset]
  set T : Finset (Sym2 ℝ²) :=
    {s(x₁, x₂), s(x₁, x₃), s(x₁, x₄), s(x₂, x₃), s(x₂, x₄), s(x₃, x₄)}
  set F : Finset (Sym2 ℝ²) := {p ∈ T | dist p.out.1 p.out.2 = 1}
  have hTcard : T.card = 6 := card_six_pairs h12 h13 h14 h23 h24 h34
  have hsub : F ⊆ T := Finset.filter_subset _ T
  have hne : F ≠ T := by
    intro hFT
    have hmem : ∀ p ∈ T, dist p.out.1 p.out.2 = 1 := by
      intro p hp
      have hpF : p ∈ F := hFT ▸ hp
      exact (Finset.mem_filter.mp hpF).2
    have d12 : dist x₁ x₂ = 1 := by simpa [dist_out_mk] using hmem s(x₁, x₂) (by simp [T])
    have d13 : dist x₁ x₃ = 1 := by simpa [dist_out_mk] using hmem s(x₁, x₃) (by simp [T])
    have d14 : dist x₁ x₄ = 1 := by simpa [dist_out_mk] using hmem s(x₁, x₄) (by simp [T])
    have d23 : dist x₂ x₃ = 1 := by simpa [dist_out_mk] using hmem s(x₂, x₃) (by simp [T])
    have d24 : dist x₂ x₄ = 1 := by simpa [dist_out_mk] using hmem s(x₂, x₄) (by simp [T])
    have d34 : dist x₃ x₄ = 1 := by simpa [dist_out_mk] using hmem s(x₃, x₄) (by simp [T])
    exact no_unit_K4 x₁ x₂ x₃ x₄ d12 d13 d14 d23 d24 d34
  have hssub : F ⊂ T := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
  have hlt : F.card < T.card := Finset.card_lt_card hssub
  omega

private lemma maxUnitDistances_four : maxUnitDistances 4 = 5 := by
  have hmem : 5 ∈ unitDistanceCounts 4 :=
    ⟨{a₀, b₀, c₀, d₀}, card_diamond₀, unitDistNum_diamond₀⟩
  have hle : ∀ m ∈ unitDistanceCounts 4, m ≤ 5 := by
    rintro m ⟨B, hB, rfl⟩
    exact unitDistNum_le_five hB
  exact le_antisymm (csSup_le ⟨5, hmem⟩ hle) (le_csSup ⟨5, hle⟩ hmem)

private noncomputable def mkOrthoIso (b : ℝ²) (e₁₀ e₁₁ σ : ℝ)
    (he1 : e₁₀ ^ 2 + e₁₁ ^ 2 = 1) (hσ : σ ^ 2 = 1) : ℝ² ≃ᵢ ℝ² :=
  let e₂₀ : ℝ := σ * (-e₁₁)
  let e₂₁ : ℝ := σ * e₁₀
  let toFun : ℝ² → ℝ² := fun x =>
    pt (b 0 + x 0 * e₁₀ + x 1 * e₂₀) (b 1 + x 0 * e₁₁ + x 1 * e₂₁)
  let invFun : ℝ² → ℝ² := fun y =>
    pt ((y 0 - b 0) * e₁₀ + (y 1 - b 1) * e₁₁) ((y 0 - b 0) * e₂₀ + (y 1 - b 1) * e₂₁)
  have he2 : e₂₀ ^ 2 + e₂₁ ^ 2 = 1 := by
    have h : e₂₀ ^ 2 + e₂₁ ^ 2 = σ ^ 2 * (e₁₀ ^ 2 + e₁₁ ^ 2) := by ring
    rw [h, hσ, he1]; norm_num
  have hdot : e₁₀ * e₂₀ + e₁₁ * e₂₁ = 0 := by ring
  have hrow0 : e₁₀ ^ 2 + e₂₀ ^ 2 = 1 := by
    have h : e₁₀ ^ 2 + e₂₀ ^ 2 = e₁₀ ^ 2 + σ ^ 2 * e₁₁ ^ 2 := by ring
    rw [h, hσ]; linarith only [he1]
  have hrow1 : e₁₁ ^ 2 + e₂₁ ^ 2 = 1 := by
    have h : e₁₁ ^ 2 + e₂₁ ^ 2 = e₁₁ ^ 2 + σ ^ 2 * e₁₀ ^ 2 := by ring
    rw [h, hσ]; linarith only [he1]
  have hrow01 : e₁₀ * e₁₁ + e₂₀ * e₂₁ = 0 := by
    have h : e₁₀ * e₁₁ + e₂₀ * e₂₁ = e₁₀ * e₁₁ * (1 - σ ^ 2) := by ring
    rw [h, hσ]; ring
  { toEquiv :=
      { toFun := toFun
        invFun := invFun
        left_inv := fun x => by
          apply ext_R2
          · simp only [invFun, toFun, pt_zero, pt_one]
            have h : (b 0 + x 0 * e₁₀ + x 1 * e₂₀ - b 0) * e₁₀ +
                (b 1 + x 0 * e₁₁ + x 1 * e₂₁ - b 1) * e₁₁ =
                x 0 * (e₁₀ ^ 2 + e₁₁ ^ 2) + x 1 * (e₁₀ * e₂₀ + e₁₁ * e₂₁) := by ring
            rw [h, he1, hdot]; ring
          · simp only [invFun, toFun, pt_zero, pt_one]
            have h : (b 0 + x 0 * e₁₀ + x 1 * e₂₀ - b 0) * e₂₀ +
                (b 1 + x 0 * e₁₁ + x 1 * e₂₁ - b 1) * e₂₁ =
                x 0 * (e₁₀ * e₂₀ + e₁₁ * e₂₁) + x 1 * (e₂₀ ^ 2 + e₂₁ ^ 2) := by ring
            rw [h, hdot, he2]; ring
        right_inv := fun y => by
          apply ext_R2
          · simp only [invFun, toFun, pt_zero, pt_one]
            have h : b 0 + ((y 0 - b 0) * e₁₀ + (y 1 - b 1) * e₁₁) * e₁₀ +
                ((y 0 - b 0) * e₂₀ + (y 1 - b 1) * e₂₁) * e₂₀ =
                b 0 + (y 0 - b 0) * (e₁₀ ^ 2 + e₂₀ ^ 2) +
                  (y 1 - b 1) * (e₁₀ * e₁₁ + e₂₀ * e₂₁) := by ring
            rw [h, hrow0, hrow01]; ring
          · simp only [invFun, toFun, pt_zero, pt_one]
            have h : b 1 + ((y 0 - b 0) * e₁₀ + (y 1 - b 1) * e₁₁) * e₁₁ +
                ((y 0 - b 0) * e₂₀ + (y 1 - b 1) * e₂₁) * e₂₁ =
                b 1 + (y 0 - b 0) * (e₁₀ * e₁₁ + e₂₀ * e₂₁) +
                  (y 1 - b 1) * (e₁₁ ^ 2 + e₂₁ ^ 2) := by ring
            rw [h, hrow01, hrow1]; ring }
    isometry_toFun := by
      rw [isometry_iff_dist_eq]
      intro x y
      have hsq : dist (toFun x) (toFun y) ^ 2 = dist x y ^ 2 := by
        rw [dist_sq_eq, dist_sq_eq]
        simp only [toFun, pt_zero, pt_one]
        have hring :
            (b 0 + x 0 * e₁₀ + x 1 * e₂₀ - (b 0 + y 0 * e₁₀ + y 1 * e₂₀)) ^ 2 +
            (b 1 + x 0 * e₁₁ + x 1 * e₂₁ - (b 1 + y 0 * e₁₁ + y 1 * e₂₁)) ^ 2 =
            (x 0 - y 0) ^ 2 * (e₁₀ ^ 2 + e₁₁ ^ 2) +
            2 * (x 0 - y 0) * (x 1 - y 1) * (e₁₀ * e₂₀ + e₁₁ * e₂₁) +
            (x 1 - y 1) ^ 2 * (e₂₀ ^ 2 + e₂₁ ^ 2) := by ring
        rw [hring, he1, hdot, he2]; ring
      nlinarith only [hsq, dist_nonneg (x := toFun x) (y := toFun y),
        dist_nonneg (x := x) (y := y)] }

private lemma mkOrthoIso_apply_zero (b : ℝ²) (e₁₀ e₁₁ σ : ℝ)
    (he1 : e₁₀ ^ 2 + e₁₁ ^ 2 = 1) (hσ : σ ^ 2 = 1) (x : ℝ²) :
    mkOrthoIso b e₁₀ e₁₁ σ he1 hσ x 0 = b 0 + x 0 * e₁₀ + x 1 * (σ * (-e₁₁)) := rfl

private lemma mkOrthoIso_apply_one (b : ℝ²) (e₁₀ e₁₁ σ : ℝ)
    (he1 : e₁₀ ^ 2 + e₁₁ ^ 2 = 1) (hσ : σ ^ 2 = 1) (x : ℝ²) :
    mkOrthoIso b e₁₀ e₁₁ σ he1 hσ x 1 = b 1 + x 0 * e₁₁ + x 1 * (σ * e₁₀) := rfl

private lemma mkOrthoIso_symm_apply_zero (b : ℝ²) (e₁₀ e₁₁ σ : ℝ)
    (he1 : e₁₀ ^ 2 + e₁₁ ^ 2 = 1) (hσ : σ ^ 2 = 1) (y : ℝ²) :
    (mkOrthoIso b e₁₀ e₁₁ σ he1 hσ).symm y 0 = (y 0 - b 0) * e₁₀ + (y 1 - b 1) * e₁₁ := rfl

private lemma mkOrthoIso_symm_apply_one (b : ℝ²) (e₁₀ e₁₁ σ : ℝ)
    (he1 : e₁₀ ^ 2 + e₁₁ ^ 2 = 1) (hσ : σ ^ 2 = 1) (y : ℝ²) :
    (mkOrthoIso b e₁₀ e₁₁ σ he1 hσ).symm y 1 =
      (y 0 - b 0) * (σ * (-e₁₁)) + (y 1 - b 1) * (σ * e₁₀) := rfl

private lemma exists_iso_of_diamond {a b c d : ℝ²}
    (hab : dist a b = 1) (hac : dist a c = 1) (hbc : dist b c = 1)
    (hbd : dist b d = 1) (hcd : dist c d = 1) (had : a ≠ d) :
    ∃ f : ℝ² ≃ᵢ ℝ², f '' ({a₀, b₀, c₀, d₀} : Set ℝ²) = ({a, b, c, d} : Set ℝ²) := by
  set e₁₀ : ℝ := c 0 - b 0
  set e₁₁ : ℝ := c 1 - b 1
  set u₀ : ℝ := a 0 - b 0
  set u₁ : ℝ := a 1 - b 1
  have he1 : e₁₀ ^ 2 + e₁₁ ^ 2 = 1 := by
    rw [dist_eq_one_iff] at hbc
    have h : (b 0 - c 0) ^ 2 + (b 1 - c 1) ^ 2 = e₁₀ ^ 2 + e₁₁ ^ 2 := by simp [e₁₀, e₁₁]; ring
    linarith only [h, hbc]
  have hu : u₀ ^ 2 + u₁ ^ 2 = 1 := by
    rw [dist_eq_one_iff] at hab
    simpa [u₀, u₁] using hab
  have hudot : u₀ * e₁₀ + u₁ * e₁₁ = 1 / 2 := by
    rw [dist_eq_one_iff] at hac
    have h : (a 0 - c 0) ^ 2 + (a 1 - c 1) ^ 2 =
        (u₀ ^ 2 + u₁ ^ 2) + (e₁₀ ^ 2 + e₁₁ ^ 2) - 2 * (u₀ * e₁₀ + u₁ * e₁₁) := by
      simp [u₀, u₁, e₁₀, e₁₁]; ring
    linarith only [h, hac, hu, he1]
  set s : ℝ := u₀ * (-e₁₁) + u₁ * e₁₀
  have hssq : s ^ 2 = (Real.sqrt 3 / 2) ^ 2 := by
    have hlag : (u₀ * e₁₀ + u₁ * e₁₁) ^ 2 + s ^ 2 =
        (u₀ ^ 2 + u₁ ^ 2) * (e₁₀ ^ 2 + e₁₁ ^ 2) := by
      simp [s]; ring
    rw [hudot, hu, he1] at hlag
    linarith only [hlag, sq_half_sqrt_three]
  have hs_cases : s = Real.sqrt 3 / 2 ∨ s = -(Real.sqrt 3 / 2) :=
    sq_eq_sq_iff_eq_or_eq_neg.mp hssq
  obtain ⟨σ, hσsq, hσs⟩ : ∃ σ : ℝ, σ ^ 2 = 1 ∧ σ * s = Real.sqrt 3 / 2 := by
    rcases hs_cases with hs | hs
    · exact ⟨1, by norm_num, by linarith only [hs]⟩
    · exact ⟨-1, by norm_num, by linarith only [hs]⟩
  let f : ℝ² ≃ᵢ ℝ² := mkOrthoIso b e₁₀ e₁₁ σ he1 hσsq
  have hfb : f b₀ = b := by
    apply ext_R2
    · rw [mkOrthoIso_apply_zero]; simp [b₀]
    · rw [mkOrthoIso_apply_one]; simp [b₀]
  have hfc : f c₀ = c := by
    apply ext_R2
    · rw [mkOrthoIso_apply_zero]; simp [c₀, e₁₀]
    · rw [mkOrthoIso_apply_one]; simp [c₀, e₁₁]
  have hfa_inv : f.symm a = a₀ := by
    apply ext_R2
    · rw [mkOrthoIso_symm_apply_zero]
      simpa [a₀, u₀, u₁] using hudot
    · rw [mkOrthoIso_symm_apply_one]
      have h : (a 0 - b 0) * (σ * (-e₁₁)) + (a 1 - b 1) * (σ * e₁₀) = σ * s := by
        simp [s, u₀, u₁]; ring
      rw [h, hσs]
      simp [a₀]
  have hfa : f a₀ = a := by
    rw [← hfa_inv, f.apply_symm_apply]
  have hfd_inv : f.symm d = d₀ := by
    set α : ℝ := (f.symm d) 0
    set β : ℝ := (f.symm d) 1
    have hd_b : dist (f.symm d) b₀ = 1 := by
      have : f.symm b = b₀ := by rw [← hfb, f.symm_apply_apply]
      rw [← this, f.symm.dist_eq, dist_comm, hbd]
    have hd_c : dist (f.symm d) c₀ = 1 := by
      have : f.symm c = c₀ := by rw [← hfc, f.symm_apply_apply]
      rw [← this, f.symm.dist_eq, dist_comm, hcd]
    rw [dist_eq_one_iff] at hd_b hd_c
    simp only [b₀, c₀, pt_zero, pt_one, sub_zero] at hd_b hd_c
    have hα : α = 1 / 2 := by
      have h : (α - 1) ^ 2 + β ^ 2 = (α ^ 2 + β ^ 2) - 2 * α + 1 := by ring
      linarith only [h, hd_b, hd_c]
    have hβsq : β ^ 2 = (Real.sqrt 3 / 2) ^ 2 := by
      have h : α ^ 2 + β ^ 2 = 1 := hd_b
      rw [hα] at h
      linarith only [h, sq_half_sqrt_three]
    have hβ_cases : β = Real.sqrt 3 / 2 ∨ β = -(Real.sqrt 3 / 2) :=
      sq_eq_sq_iff_eq_or_eq_neg.mp hβsq
    rcases hβ_cases with hβ | hβ
    · exfalso
      have hda_inv : f.symm d = a₀ := ext_R2 (by simpa [a₀] using hα) (by simpa [a₀] using hβ)
      have hda : d = a := by
        rw [← f.apply_symm_apply d, hda_inv, hfa]
      exact had hda.symm
    · exact ext_R2 (by simpa [d₀] using hα) (by simpa [d₀] using hβ)
  have hfd : f d₀ = d := by
    rw [← hfd_inv, f.apply_symm_apply]
  refine ⟨f, ?_⟩
  ext y
  simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, rfl | rfl | rfl | rfl, rfl⟩
    · exact Or.inl hfa
    · exact Or.inr (Or.inl hfb)
    · exact Or.inr (Or.inr (Or.inl hfc))
    · exact Or.inr (Or.inr (Or.inr hfd))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨a₀, Or.inl rfl, hfa⟩
    · exact ⟨b₀, Or.inr (Or.inl rfl), hfb⟩
    · exact ⟨c₀, Or.inr (Or.inr (Or.inl rfl)), hfc⟩
    · exact ⟨d₀, Or.inr (Or.inr (Or.inr rfl)), hfd⟩

private lemma pair_ne_of_ne_left {α : Type*} {a b c d : α}
    (h : (a ≠ c ∧ a ≠ d) ∨ (b ≠ c ∧ b ≠ d)) : s(a, b) ≠ s(c, d) := by
  intro heq
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h1 rfl
  · exact h2 rfl
  · exact h2 rfl
  · exact h1 rfl

private lemma iso_of_perm {a b c d x₁ x₂ x₃ x₄ : ℝ²}
    (hab : dist a b = 1) (hac : dist a c = 1) (hbc : dist b c = 1)
    (hbd : dist b d = 1) (hcd : dist c d = 1) (had : a ≠ d)
    (hset : ({a, b, c, d} : Set ℝ²) = ({x₁, x₂, x₃, x₄} : Set ℝ²)) :
    ∃ f : ℝ² ≃ᵢ ℝ², f '' ({a₀, b₀, c₀, d₀} : Set ℝ²) =
      (({x₁, x₂, x₃, x₄} : Finset ℝ²) : Set ℝ²) := by
  obtain ⟨f, hf⟩ := exists_iso_of_diamond hab hac hbc hbd hcd had
  refine ⟨f, ?_⟩
  rw [hf, hset]
  simp

private lemma exists_iso_of_unitDistNum_eq_five {B : Finset ℝ²}
    (hB : B.card = 4) (hu : unitDistNum B = 5) :
    ∃ f : ℝ² ≃ᵢ ℝ², f '' ({a₀, b₀, c₀, d₀} : Set ℝ²) = (B : Set ℝ²) := by
  classical
  obtain ⟨x₁, x₂, x₃, x₄, h12, h13, h14, h23, h24, h34, rfl⟩ := card_eq_four_exists hB
  unfold unitDistNum at hu
  rw [pairs_of_four_subset] at hu
  set T : Finset (Sym2 ℝ²) :=
    {s(x₁, x₂), s(x₁, x₃), s(x₁, x₄), s(x₂, x₃), s(x₂, x₄), s(x₃, x₄)}
  set F : Finset (Sym2 ℝ²) := {p ∈ T | dist p.out.1 p.out.2 = 1}
  have hTcard : T.card = 6 := card_six_pairs h12 h13 h14 h23 h24 h34
  have hsub : F ⊆ T := Finset.filter_subset _ T
  have hne : F ≠ T := by
    intro hFT
    rw [hFT, hTcard] at hu
    omega
  have hdiff_ne : (T \ F).Nonempty :=
    Finset.sdiff_nonempty.mpr (fun h => hne (Finset.Subset.antisymm hsub h))
  obtain ⟨p₀, hp₀⟩ := hdiff_ne
  rw [Finset.mem_sdiff] at hp₀
  have hF_eq : F = T.erase p₀ := by
    apply Finset.eq_of_subset_of_card_le
    · intro p hp
      exact Finset.mem_erase.mpr ⟨fun h => hp₀.2 (h ▸ hp), hsub hp⟩
    · rw [Finset.card_erase_of_mem hp₀.1, hTcard, hu]
  have hdist : ∀ p ∈ T, p ≠ p₀ → dist p.out.1 p.out.2 = 1 := by
    intro p hp hne'
    have : p ∈ F := hF_eq ▸ Finset.mem_erase.mpr ⟨hne', hp⟩
    exact (Finset.mem_filter.mp this).2
  have get_d : ∀ (u v : ℝ²), s(u, v) ∈ T → s(u, v) ≠ p₀ → dist u v = 1 := by
    intro u v hm hne'
    simpa [dist_out_mk] using hdist s(u, v) hm hne'
  have d12 : s(x₁, x₂) ≠ p₀ → dist x₁ x₂ = 1 := get_d x₁ x₂ (by simp [T])
  have d13 : s(x₁, x₃) ≠ p₀ → dist x₁ x₃ = 1 := get_d x₁ x₃ (by simp [T])
  have d14 : s(x₁, x₄) ≠ p₀ → dist x₁ x₄ = 1 := get_d x₁ x₄ (by simp [T])
  have d23 : s(x₂, x₃) ≠ p₀ → dist x₂ x₃ = 1 := get_d x₂ x₃ (by simp [T])
  have d24 : s(x₂, x₄) ≠ p₀ → dist x₂ x₄ = 1 := get_d x₂ x₄ (by simp [T])
  have d34 : s(x₃, x₄) ≠ p₀ → dist x₃ x₄ = 1 := get_d x₃ x₄ (by simp [T])
  have hmemT := hp₀.1
  simp only [T, Finset.mem_insert, Finset.mem_singleton] at hmemT
  rcases hmemT with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iso_of_perm
      (d13 (pair_ne_of_ne_left (Or.inr ⟨h13.symm, h23.symm⟩)))
      (d14 (pair_ne_of_ne_left (Or.inr ⟨h14.symm, h24.symm⟩)))
      (d34 (pair_ne_of_ne_left (Or.inl ⟨h13.symm, h23.symm⟩)))
      (by rw [dist_comm]; exact d23 (pair_ne_of_ne_left (Or.inr ⟨h13.symm, h23.symm⟩)))
      (by rw [dist_comm]; exact d24 (pair_ne_of_ne_left (Or.inr ⟨h14.symm, h24.symm⟩)))
      h12
      (by ext y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; constructor <;>
          rintro (rfl | rfl | rfl | rfl) <;> simp)
  · exact iso_of_perm
      (d12 (pair_ne_of_ne_left (Or.inr ⟨h12.symm, h23⟩)))
      (d14 (pair_ne_of_ne_left (Or.inr ⟨h14.symm, h34.symm⟩)))
      (d24 (pair_ne_of_ne_left (Or.inl ⟨h12.symm, h23⟩)))
      (d23 (pair_ne_of_ne_left (Or.inl ⟨h12.symm, h23⟩)))
      (by rw [dist_comm]; exact d34 (pair_ne_of_ne_left (Or.inr ⟨h14.symm, h34.symm⟩)))
      h13
      (by ext y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; constructor <;>
          rintro (rfl | rfl | rfl | rfl) <;> simp)
  · exact iso_of_perm
      (d12 (pair_ne_of_ne_left (Or.inr ⟨h12.symm, h24⟩)))
      (d13 (pair_ne_of_ne_left (Or.inr ⟨h13.symm, h34⟩)))
      (d23 (pair_ne_of_ne_left (Or.inl ⟨h12.symm, h24⟩)))
      (d24 (pair_ne_of_ne_left (Or.inl ⟨h12.symm, h24⟩)))
      (d34 (pair_ne_of_ne_left (Or.inl ⟨h13.symm, h34⟩)))
      h14 rfl
  · exact iso_of_perm
      (by rw [dist_comm]; exact d12 (pair_ne_of_ne_left (Or.inl ⟨h12, h13⟩)))
      (d24 (pair_ne_of_ne_left (Or.inr ⟨h24.symm, h34.symm⟩)))
      (d14 (pair_ne_of_ne_left (Or.inl ⟨h12, h13⟩)))
      (d13 (pair_ne_of_ne_left (Or.inl ⟨h12, h13⟩)))
      (by rw [dist_comm]; exact d34 (pair_ne_of_ne_left (Or.inr ⟨h24.symm, h34.symm⟩)))
      h23
      (by ext y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; constructor <;>
          rintro (rfl | rfl | rfl | rfl) <;> simp)
  · exact iso_of_perm
      (by rw [dist_comm]; exact d12 (pair_ne_of_ne_left (Or.inl ⟨h12, h14⟩)))
      (d23 (pair_ne_of_ne_left (Or.inr ⟨h23.symm, h34⟩)))
      (d13 (pair_ne_of_ne_left (Or.inl ⟨h12, h14⟩)))
      (d14 (pair_ne_of_ne_left (Or.inl ⟨h12, h14⟩)))
      (d34 (pair_ne_of_ne_left (Or.inl ⟨h23.symm, h34⟩)))
      h24
      (by ext y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; constructor <;>
          rintro (rfl | rfl | rfl | rfl) <;> simp)
  · exact iso_of_perm
      (by rw [dist_comm]; exact d13 (pair_ne_of_ne_left (Or.inl ⟨h13, h14⟩)))
      (by rw [dist_comm]; exact d23 (pair_ne_of_ne_left (Or.inl ⟨h23, h24⟩)))
      (d12 (pair_ne_of_ne_left (Or.inl ⟨h13, h14⟩)))
      (d14 (pair_ne_of_ne_left (Or.inl ⟨h13, h14⟩)))
      (d24 (pair_ne_of_ne_left (Or.inl ⟨h23, h24⟩)))
      h34
      (by ext y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; constructor <;>
          rintro (rfl | rfl | rfl | rfl) <;> simp)

end Helpers

theorem erdos_668.variants.four_points :
    ∃ a b c d : ℝ², dist a b = 1 ∧ dist a c = 1 ∧ dist b c = 1 ∧ dist b d = 1 ∧ dist c d = 1 ∧
      ({a, b, c, d} : Finset ℝ²).card = 4 ∧
      ∀ B : Finset ℝ², B.card = 4 →
        (unitDistNum B = maxUnitDistances 4 ↔ ∃ f : ℝ² ≃ᵢ ℝ², f '' {a, b, c, d} = B) := by
  refine ⟨a₀, b₀, c₀, d₀, dist_a₀_b₀, dist_a₀_c₀, dist_b₀_c₀, dist_b₀_d₀, dist_c₀_d₀,
    card_diamond₀, ?_⟩
  intro B hB
  rw [maxUnitDistances_four]
  constructor
  · exact exists_iso_of_unitDistNum_eq_five hB
  · rintro ⟨f, hf⟩
    have hf' : f '' (({a₀, b₀, c₀, d₀} : Finset ℝ²) : Set ℝ²) = (B : Set ℝ²) := by
      simpa using hf
    rw [unitDistNum_eq_of_isometry_image f {a₀, b₀, c₀, d₀} B hf', unitDistNum_diamond₀]

theorem erdos_668.parts.ii :
    ¬ ∀ n : ℕ, 3 < n → ∃ A B : Finset ℝ², A.card = n ∧ B.card = n ∧
      unitDistNum A = maxUnitDistances n ∧ unitDistNum B = maxUnitDistances n ∧
      ¬ ∃ f : ℝ² ≃ᵢ ℝ², f '' A = B := by
  intro h
  obtain ⟨A, B, hA, hB, hAu, hBu, hno⟩ := h 4 (by norm_num)
  obtain ⟨a, b, c, d, _, _, _, _, _, _, huniq⟩ := erdos_668.variants.four_points
  obtain ⟨f, hf⟩ := (huniq A hA).mp hAu
  obtain ⟨g, hg⟩ := (huniq B hB).mp hBu
  apply hno
  refine ⟨f.symm.trans g, ?_⟩
  ext y
  rw [← hg, ← hf]
  simp only [Set.mem_image]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨x, hx, ?_⟩
    change g x = g (f.symm (f x))
    rw [f.symm_apply_apply]
  · rintro ⟨x, hx, rfl⟩
    refine ⟨f x, ⟨x, hx, rfl⟩, ?_⟩
    change g (f.symm (f x)) = g x
    rw [f.symm_apply_apply]

end Erdos668
