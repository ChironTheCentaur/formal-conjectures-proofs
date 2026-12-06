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
# Mathoverflow 34145

Can the unit square be covered by $1/k$-by-$1/(k+1)$ rectangles (across $1 \le k$ natural)?

This file proves the two `category research solved` theorems from
`FormalConjectures/Mathoverflow/34145.lean`:
* `Mathoverflow34145.rectangles_pack_square_501_div_500`
* `Mathoverflow34145.rectangles_pack_square_133_div_132`

*Reference:* [mathoverflow/34145](https://mathoverflow.net/q/34145)
-/

@[expose] public section

open Real MeasureTheory Measure Module
namespace Mathoverflow34145

/-- A rectangle is specified by its width, height, starting point, and rotation.
The rectangle is assumed to start in the lower left corner. For example, the unit square
$\{ (x, y) \mid 0 \le x \le 1, 0 \le y \le 1 \}$ is specified as `⟨1, 1, (0, 0), 0⟩`  -/
structure Rectangle : Type where
  width : ℝ
  height : ℝ
  start : ℝ × ℝ
  rotation : Angle

/-- A combination of a rotation and a translation to map the standard rectangle to the desired
rectangle.
-/
noncomputable def rigidMotion (start : ℝ × ℝ) (θ : Angle) (p : ℝ × ℝ) : (ℝ × ℝ) :=
  (start.1 + p.1 * θ.cos - p.2 * θ.sin, start.2 + p.1 * θ.sin + p.2 * θ.cos)

/-- A scaling to map the unit square to a standard rectangle. -/
noncomputable def scale (x y : ℝ) (p : ℝ × ℝ) : (ℝ × ℝ) :=
  (x * p.1, y * p.2)

/-- The unit square. -/
def unitSquare : Set (ℝ × ℝ) :=
  { p | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 }

/-- Converts a rectangle to a set in `ℝ × ℝ`. -/
def Rectangle.toSet (r : Rectangle) : Set (ℝ × ℝ) :=
  rigidMotion r.start r.rotation '' (scale r.width r.height '' unitSquare)

/-- A configuration of rectangles of sides `1 / (n + 1)` and `1 / (n + 2)`. -/
structure Configuration : Type where
  rect (n : ℕ) : Rectangle
  rect_width (n : ℕ) : (rect n).width = 1 / (n + 1)
  rect_height (n : ℕ) : (rect n).height = 1 / (n + 2)

/-- A "packing" means that the interiors of any two rectangles are disjoint. -/
def Configuration.IsPacking (c : Configuration) : Prop :=
  Pairwise fun m n ↦ interior (c.rect m).toSet ∩ interior (c.rect n).toSet = ∅

/-! ### Private Geometry Helpers -/

private def boxSet (x0 y0 x1 y1 : ℝ) : Set (ℝ × ℝ) :=
  Set.Icc x0 x1 ×ˢ Set.Icc y0 y1

private lemma interior_boxSet (x0 y0 x1 y1 : ℝ) :
    interior (boxSet x0 y0 x1 y1) = Set.Ioo x0 x1 ×ˢ Set.Ioo y0 y1 := by
  rw [boxSet, interior_prod_eq, interior_Icc, interior_Icc]

private lemma boxSet_subset_boxSet {x0 y0 x1 y1 a0 b0 a1 b1 : ℝ}
    (hx0 : a0 ≤ x0) (hx1 : x1 ≤ a1) (hy0 : b0 ≤ y0) (hy1 : y1 ≤ b1) :
    boxSet x0 y0 x1 y1 ⊆ boxSet a0 b0 a1 b1 :=
  Set.prod_mono (Set.Icc_subset_Icc hx0 hx1) (Set.Icc_subset_Icc hy0 hy1)

private lemma boxSet_disjoint_of_le_x {x0 y0 x1 y1 x0' y0' x1' y1' : ℝ} (h : x1 ≤ x0') :
    interior (boxSet x0 y0 x1 y1) ∩ interior (boxSet x0' y0' x1' y1') = ∅ := by
  rw [interior_boxSet, interior_boxSet, Set.eq_empty_iff_forall_notMem]
  rintro ⟨a, b⟩ ⟨⟨⟨_, ha1⟩, _⟩, ⟨⟨ha0', _⟩, _⟩⟩
  linarith

private lemma boxSet_disjoint_of_le_y {x0 y0 x1 y1 x0' y0' x1' y1' : ℝ} (h : y1 ≤ y0') :
    interior (boxSet x0 y0 x1 y1) ∩ interior (boxSet x0' y0' x1' y1') = ∅ := by
  rw [interior_boxSet, interior_boxSet, Set.eq_empty_iff_forall_notMem]
  rintro ⟨a, b⟩ ⟨⟨_, ⟨_, hb1⟩⟩, ⟨_, ⟨hb0', _⟩⟩⟩
  linarith

private lemma boxSet_disjoint_of_sep {x0 y0 x1 y1 x0' y0' x1' y1' : ℝ}
    (h : x1 ≤ x0' ∨ x1' ≤ x0 ∨ y1 ≤ y0' ∨ y1' ≤ y0) :
    interior (boxSet x0 y0 x1 y1) ∩ interior (boxSet x0' y0' x1' y1') = ∅ := by
  rcases h with h | h | h | h
  · exact boxSet_disjoint_of_le_x h
  · rw [Set.inter_comm]; exact boxSet_disjoint_of_le_x h
  · exact boxSet_disjoint_of_le_y h
  · rw [Set.inter_comm]; exact boxSet_disjoint_of_le_y h

private lemma interior_disjoint_of_subset {A B C D : Set (ℝ × ℝ)}
    (hAC : A ⊆ C) (hBD : B ⊆ D) (hCD : interior C ∩ interior D = ∅) :
    interior A ∩ interior B = ∅ :=
  Set.eq_empty_of_subset_empty <| by
    rw [← hCD]
    exact Set.inter_subset_inter (interior_mono hAC) (interior_mono hBD)

private lemma rect_toSet_rot0 {w h x y : ℝ} (hw : 0 < w) (hh : 0 < h) :
    Rectangle.toSet ⟨w, h, (x, y), 0⟩ = boxSet x y (x + w) (y + h) := by
  ext ⟨a, b⟩
  simp only [Rectangle.toSet, boxSet, Set.mem_image, Set.mem_prod, Set.mem_Icc, unitSquare,
    scale, rigidMotion, Real.Angle.cos_zero, Real.Angle.sin_zero, mul_one, mul_zero,
    sub_zero, add_zero, Set.mem_ofPred_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨_, ⟨⟨u, v⟩, ⟨hu0, hu1, hv0, hv1⟩, rfl⟩, rfl, rfl⟩
    exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
  · rintro ⟨⟨ha0, ha1⟩, ⟨hb0, hb1⟩⟩
    refine ⟨(w * ((a - x) / w), h * ((b - y) / h)),
      ⟨((a - x) / w, (b - y) / h),
        ⟨div_nonneg (by linarith) hw.le, (div_le_one hw).mpr (by linarith),
         div_nonneg (by linarith) hh.le, (div_le_one hh).mpr (by linarith)⟩, rfl⟩, ?_, ?_⟩
    · rw [mul_div_cancel₀ _ hw.ne']; ring
    · rw [mul_div_cancel₀ _ hh.ne']; ring

private lemma rect_toSet_rot90 {w h x y : ℝ} (hw : 0 < w) (hh : 0 < h) :
    Rectangle.toSet ⟨w, h, (x + h, y), ((π / 2 : ℝ) : Angle)⟩ = boxSet x y (x + h) (y + w) := by
  ext ⟨a, b⟩
  simp only [Rectangle.toSet, boxSet, Set.mem_image, Set.mem_prod, Set.mem_Icc, unitSquare,
    scale, rigidMotion, Real.Angle.cos_coe, Real.Angle.sin_coe, Real.cos_pi_div_two,
    Real.sin_pi_div_two, mul_one, mul_zero, add_zero, Set.mem_ofPred_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨_, ⟨⟨u, v⟩, ⟨hu0, hu1, hv0, hv1⟩, rfl⟩, rfl, rfl⟩
    exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
  · rintro ⟨⟨ha0, ha1⟩, ⟨hb0, hb1⟩⟩
    refine ⟨(w * ((b - y) / w), h * ((x + h - a) / h)),
      ⟨((b - y) / w, (x + h - a) / h),
        ⟨div_nonneg (by linarith) hw.le, (div_le_one hw).mpr (by linarith),
         div_nonneg (by linarith) hh.le, (div_le_one hh).mpr (by linarith)⟩, rfl⟩, ?_, ?_⟩
    · rw [mul_div_cancel₀ _ hh.ne']; ring
    · rw [mul_div_cancel₀ _ hw.ne']; ring

/-! ### Private Shelf Packing for Tails -/

private noncomputable def rW (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
private noncomputable def rH (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2)

private lemma rW_pos (n : ℕ) : 0 < rW n := by unfold rW; positivity
private lemma rH_pos (n : ℕ) : 0 < rH n := by unfold rH; positivity

private lemma rW_anti {m n : ℕ} (h : m ≤ n) : rW n ≤ rW m := by
  unfold rW
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1)

private lemma rH_anti {m n : ℕ} (h : m ≤ n) : rH n ≤ rH m := by
  unfold rH
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right h 2)

private lemma rH_lt_rW (n : ℕ) : rH n < rW n := by
  unfold rH rW
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

private lemma sum_Ico_area {a b : ℕ} (hab : a ≤ b) :
    ∑ i ∈ Finset.Ico a b, rW i * rH i = rW a - rW b := by
  induction hab with
  | refl => simp
  | @step k hak ih =>
    rw [Finset.sum_Ico_succ_top hak, ih]
    unfold rW rH
    push_cast
    field_simp
    ring

private lemma exists_sum_Ico_rW_gt (W : ℝ) (a : ℕ) :
    ∃ m : ℕ, W < ∑ i ∈ Finset.Ico a (a + m), rW i := by
  have ht := Real.tendsto_sum_range_one_div_nat_succ_atTop
  rw [Filter.tendsto_atTop_atTop] at ht
  obtain ⟨K, hK⟩ := ht (W + (∑ i ∈ Finset.range a, rW i) + 1)
  refine ⟨K, ?_⟩
  have h1 : W + (∑ i ∈ Finset.range a, rW i) + 1 ≤ ∑ i ∈ Finset.range (a + K), (1 / ((i : ℝ) + 1)) := by
    have := hK (a + K) (Nat.le_add_left K a)
    simpa [Nat.cast_add, Nat.cast_one] using this
  have hsplit : (∑ i ∈ Finset.range a, rW i) + (∑ i ∈ Finset.Ico a (a + K), rW i) =
      ∑ i ∈ Finset.range (a + K), rW i :=
    Finset.sum_range_add_sum_Ico rW (Nat.le_add_right a K)
  have heq : (∑ i ∈ Finset.range (a + K), rW i) = ∑ i ∈ Finset.range (a + K), (1 / ((i : ℝ) + 1)) := rfl
  linarith

private noncomputable def nextStart (W : ℝ) (a : ℕ) : ℕ :=
  a + (Nat.find (exists_sum_Ico_rW_gt W a) - 1)

private lemma nextStart_find_ge_two {W : ℝ} {a : ℕ} (hW : rW a ≤ W) :
    2 ≤ Nat.find (exists_sum_Ico_rW_gt W a) := by
  set m := Nat.find (exists_sum_Ico_rW_gt W a)
  have hm : W < ∑ i ∈ Finset.Ico a (a + m), rW i := Nat.find_spec (exists_sum_Ico_rW_gt W a)
  by_contra hlt
  have hle : m ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
  · rw [h0, add_zero, Finset.Ico_self, Finset.sum_empty] at hm
    linarith [rW_pos a]
  · rw [h1, Nat.Ico_succ_singleton, Finset.sum_singleton] at hm
    linarith

private lemma nextStart_gt {W : ℝ} {a : ℕ} (hW : rW a ≤ W) : a < nextStart W a := by
  unfold nextStart
  have := nextStart_find_ge_two hW
  omega

private lemma sum_Ico_nextStart_le {W : ℝ} {a : ℕ} (hW : rW a ≤ W) :
    ∑ i ∈ Finset.Ico a (nextStart W a), rW i ≤ W := by
  unfold nextStart
  have hge := nextStart_find_ge_two hW
  have hmin := Nat.find_min (exists_sum_Ico_rW_gt W a) (m := Nat.find (exists_sum_Ico_rW_gt W a) - 1) (by omega)
  exact le_of_not_gt hmin

private lemma lt_sum_Ico_nextStart_succ {W : ℝ} {a : ℕ} (hW : rW a ≤ W) :
    W < ∑ i ∈ Finset.Ico a (nextStart W a + 1), rW i := by
  have hge := nextStart_find_ge_two hW
  have heq : nextStart W a + 1 = a + Nat.find (exists_sum_Ico_rW_gt W a) := by
    unfold nextStart; omega
  rw [heq]
  exact Nat.find_spec (exists_sum_Ico_rW_gt W a)

private noncomputable def shelfStart (N : ℕ) (W : ℝ) : ℕ → ℕ
  | 0 => N
  | k + 1 => nextStart W (shelfStart N W k)

private lemma shelfStart_ge {N : ℕ} {W : ℝ} (hW : rW N ≤ W) :
    ∀ k : ℕ, N + k ≤ shelfStart N W k := by
  intro k
  induction k with
  | zero => simp [shelfStart]
  | succ k ih =>
    have hNk : N ≤ shelfStart N W k := by omega
    have hlt : shelfStart N W k < nextStart W (shelfStart N W k) :=
      nextStart_gt (le_trans (rW_anti hNk) hW)
    change N + (k + 1) ≤ nextStart W (shelfStart N W k)
    omega

private lemma shelfStart_lt_succ {N : ℕ} {W : ℝ} (hW : rW N ≤ W) (k : ℕ) :
    shelfStart N W k < shelfStart N W (k + 1) := by
  have hNk : N ≤ shelfStart N W k := le_trans (Nat.le_add_right N k) (shelfStart_ge hW k)
  exact nextStart_gt (le_trans (rW_anti hNk) hW)

private lemma exists_shelfIdx {N : ℕ} {W : ℝ} (hW : rW N ≤ W) {n : ℕ} (hn : N ≤ n) :
    ∃ k : ℕ, shelfStart N W k ≤ n ∧ n < shelfStart N W (k + 1) := by
  have hex : ∃ j : ℕ, n < shelfStart N W j := ⟨n + 1, by have := shelfStart_ge hW (n + 1); omega⟩
  set j := Nat.find hex
  have hj_spec : n < shelfStart N W j := Nat.find_spec hex
  have hj_pos : 0 < j := by
    by_contra h0
    have hj0 : j = 0 := by omega
    rw [hj0, shelfStart] at hj_spec
    omega
  refine ⟨j - 1, ?_, ?_⟩
  · have hmin := Nat.find_min hex (m := j - 1) (by omega)
    omega
  · have : j - 1 + 1 = j := by omega
    rw [this]; exact hj_spec

private noncomputable def shelfIdx (N : ℕ) (W : ℝ) (n : ℕ) : ℕ :=
  open Classical in
  if h : ∃ k, shelfStart N W k ≤ n ∧ n < shelfStart N W (k + 1) then Classical.choose h else 0

private lemma shelfIdx_spec {N : ℕ} {W : ℝ} (hW : rW N ≤ W) {n : ℕ} (hn : N ≤ n) :
    shelfStart N W (shelfIdx N W n) ≤ n ∧ n < shelfStart N W (shelfIdx N W n + 1) := by
  have hex := exists_shelfIdx hW hn
  simp only [shelfIdx, hex, ↓reduceDIte]
  exact Classical.choose_spec hex

private noncomputable def shelfX (N : ℕ) (W : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.Ico (shelfStart N W (shelfIdx N W n)) n, rW i

private noncomputable def shelfY (N : ℕ) (W : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (shelfIdx N W n), rH (shelfStart N W j)

private lemma shelfX_nonneg (N : ℕ) (W : ℝ) (n : ℕ) : 0 ≤ shelfX N W n :=
  Finset.sum_nonneg fun i _ => (rW_pos i).le

private lemma shelfY_nonneg (N : ℕ) (W : ℝ) (n : ℕ) : 0 ≤ shelfY N W n :=
  Finset.sum_nonneg fun _ _ => (rH_pos _).le

private lemma shelfX_add_rW_le {N : ℕ} {W : ℝ} (hW : rW N ≤ W) {n : ℕ} (hn : N ≤ n) :
    shelfX N W n + rW n ≤ W := by
  have ⟨hlo, hhi⟩ := shelfIdx_spec hW hn
  set k := shelfIdx N W n
  have hNk : N ≤ shelfStart N W k := le_trans (Nat.le_add_right N k) (shelfStart_ge hW k)
  unfold shelfX
  rw [← Finset.sum_Ico_succ_top hlo]
  calc ∑ i ∈ Finset.Ico (shelfStart N W k) (n + 1), rW i
      ≤ ∑ i ∈ Finset.Ico (shelfStart N W k) (shelfStart N W (k + 1)), rW i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hhi)
          (fun i _ _ => (rW_pos i).le)
    _ ≤ W := sum_Ico_nextStart_le (le_trans (rW_anti hNk) hW)

private lemma shelf_disjoint_coords {N : ℕ} {W : ℝ} (hW : rW N ≤ W) {m n : ℕ}
    (hm : N ≤ m) (hn : N ≤ n) (hne : m ≠ n) :
    shelfX N W m + rW m ≤ shelfX N W n ∨
    shelfX N W n + rW n ≤ shelfX N W m ∨
    shelfY N W m + rH m ≤ shelfY N W n ∨
    shelfY N W n + rH n ≤ shelfY N W m := by
  have hsm := shelfIdx_spec hW hm
  have hsn := shelfIdx_spec hW hn
  rcases lt_trichotomy (shelfIdx N W m) (shelfIdx N W n) with hlt | heq | hgt
  · right; right; left
    have h1 : shelfY N W m + rH m ≤
        (∑ j ∈ Finset.range (shelfIdx N W m), rH (shelfStart N W j)) +
          rH (shelfStart N W (shelfIdx N W m)) :=
      add_le_add le_rfl (rH_anti hsm.1)
    rw [← Finset.sum_range_succ] at h1
    exact le_trans h1 (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono hlt) (fun _ _ _ => (rH_pos _).le))
  · rcases lt_or_gt_of_ne hne with hmn | hnm
    · left
      unfold shelfX
      rw [← Finset.sum_Ico_succ_top hsm.1, heq]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hmn)
        (fun i _ _ => (rW_pos i).le)
    · right; left
      unfold shelfX
      rw [← Finset.sum_Ico_succ_top hsn.1, ← heq]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hnm)
        (fun i _ _ => (rW_pos i).le)
  · right; right; right
    have h1 : shelfY N W n + rH n ≤
        (∑ j ∈ Finset.range (shelfIdx N W n), rH (shelfStart N W j)) +
          rH (shelfStart N W (shelfIdx N W n)) :=
      add_le_add le_rfl (rH_anti hsn.1)
    rw [← Finset.sum_range_succ] at h1
    exact le_trans h1 (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono hgt) (fun _ _ _ => (rH_pos _).le))

private lemma sum_range_sub_succ (f : ℕ → ℝ) (k : ℕ) :
    ∑ j ∈ Finset.range k, (f j - f (j + 1)) = f 0 - f k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; ring

private lemma shelf_step_bound {N : ℕ} {W : ℝ} (hW : rW N ≤ W) (j : ℕ) :
    (W - rH N) * rH (shelfStart N W (j + 1)) ≤
      rW (shelfStart N W j) - rW (shelfStart N W (j + 1)) := by
  set a := shelfStart N W j
  set b := shelfStart N W (j + 1)
  have hNa : N ≤ a := le_trans (Nat.le_add_right N j) (shelfStart_ge hW j)
  have hab : a < b := shelfStart_lt_succ hW j
  have hNb : N + 1 ≤ b := by omega
  have hrb : rW b ≤ rH N := by
    unfold rW rH
    have : ((N : ℝ) + 2) ≤ (b : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hNb 1
    exact one_div_le_one_div_of_le (by positivity) this
  have hsum : W < ∑ i ∈ Finset.Ico a (b + 1), rW i :=
    lt_sum_Ico_nextStart_succ (le_trans (rW_anti hNa) hW)
  rw [Finset.sum_Ico_succ_top hab.le] at hsum
  have hsub : W - rH N ≤ ∑ i ∈ Finset.Ico a b, rW i := by linarith
  calc (W - rH N) * rH b
      ≤ (∑ i ∈ Finset.Ico a b, rW i) * rH b :=
        mul_le_mul_of_nonneg_right hsub (rH_pos b).le
    _ = ∑ i ∈ Finset.Ico a b, rW i * rH b := Finset.sum_mul ..
    _ ≤ ∑ i ∈ Finset.Ico a b, rW i * rH i :=
        Finset.sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_left (rH_anti (Finset.mem_Ico.mp hi).2.le) (rW_pos i).le
    _ = rW a - rW b := sum_Ico_area hab.le

private lemma shelfY_add_rH_le {N : ℕ} {W : ℝ} (hW : rW N ≤ W) {n : ℕ} (hn : N ≤ n) :
    shelfY N W n + rH n ≤ rH N + (rW N - rW n) / (W - rH N) := by
  have ⟨hlo, _⟩ := shelfIdx_spec hW hn
  set k := shelfIdx N W n
  have hpos : 0 < W - rH N := by linarith [rH_lt_rW N]
  have hstep : (W - rH N) * (∑ j ∈ Finset.range k, rH (shelfStart N W (j + 1))) ≤
      rW N - rW (shelfStart N W k) := by
    rw [Finset.mul_sum]
    calc ∑ j ∈ Finset.range k, (W - rH N) * rH (shelfStart N W (j + 1))
        ≤ ∑ j ∈ Finset.range k, (rW (shelfStart N W j) - rW (shelfStart N W (j + 1))) :=
          Finset.sum_le_sum fun j _ => shelf_step_bound hW j
      _ = rW (shelfStart N W 0) - rW (shelfStart N W k) :=
          sum_range_sub_succ (fun j => rW (shelfStart N W j)) k
      _ = rW N - rW (shelfStart N W k) := rfl
  have hdiv : ∑ j ∈ Finset.range k, rH (shelfStart N W (j + 1)) ≤ (rW N - rW n) / (W - rH N) := by
    rw [le_div_iff₀ hpos, mul_comm]
    have hwn : rW n ≤ rW (shelfStart N W k) := rW_anti hlo
    linarith
  have hy : shelfY N W n + rH n ≤ rH N + ∑ j ∈ Finset.range k, rH (shelfStart N W (j + 1)) := by
    unfold shelfY
    calc (∑ j ∈ Finset.range k, rH (shelfStart N W j)) + rH n
        ≤ (∑ j ∈ Finset.range k, rH (shelfStart N W j)) + rH (shelfStart N W k) :=
          add_le_add le_rfl (rH_anti hlo)
      _ = ∑ j ∈ Finset.range (k + 1), rH (shelfStart N W j) := (Finset.sum_range_succ _ k).symm
      _ = (∑ j ∈ Finset.range k, rH (shelfStart N W (j + 1))) + rH (shelfStart N W 0) :=
          Finset.sum_range_succ' _ k
      _ = rH N + ∑ j ∈ Finset.range k, rH (shelfStart N W (j + 1)) := by rw [add_comm]; rfl
  linarith

/-! ### Private Guillotine Packing Tree & Verified Checker -/

private def gridD : ℕ := 50000
private def gridLD : ℕ := 50100

private structure Box where
  x0 : ℕ
  y0 : ℕ
  x1 : ℕ
  y1 : ℕ

private def rootBox : Box := ⟨0, 0, gridLD, gridLD⟩

private noncomputable def Box.toSet (B : Box) : Set (ℝ × ℝ) :=
  boxSet ((B.x0 : ℝ) / gridD) ((B.y0 : ℝ) / gridD) ((B.x1 : ℝ) / gridD) ((B.y1 : ℝ) / gridD)

private inductive GTree where
  | rect (n : ℕ) (rot : Bool)
  | tail (a : ℕ) (b : Option ℕ) (rot : Bool)
  | sx (c : ℕ) (l r : GTree)
  | sy (c : ℕ) (b t : GTree)

private def inTail (a : ℕ) (b : Option ℕ) (n : ℕ) : Bool :=
  Nat.ble a n && match b with | none => true | some m => Nat.blt n m

private lemma inTail_iff {a : ℕ} {b : Option ℕ} {n : ℕ} :
    inTail a b n = true ↔ a ≤ n ∧ match b with | none => True | some m => n < m := by
  unfold inTail
  cases b <;> simp [Nat.ble_eq, Nat.blt_eq]

private noncomputable def mkRect (x y : ℝ) (n : ℕ) (rot : Bool) : Rectangle :=
  if rot then ⟨rW n, rH n, (x + rH n, y), ((π / 2 : ℝ) : Angle)⟩
  else ⟨rW n, rH n, (x, y), 0⟩

private lemma mkRect_width (x y : ℝ) (n : ℕ) (rot : Bool) :
    (mkRect x y n rot).width = 1 / ((n : ℝ) + 1) := by
  cases rot <;> rfl

private lemma mkRect_height (x y : ℝ) (n : ℕ) (rot : Bool) :
    (mkRect x y n rot).height = 1 / ((n : ℝ) + 2) := by
  cases rot <;> rfl

private lemma mkRect_toSet_false (x y : ℝ) (n : ℕ) :
    (mkRect x y n false).toSet = boxSet x y (x + rW n) (y + rH n) :=
  rect_toSet_rot0 (rW_pos n) (rH_pos n)

private lemma mkRect_toSet_true (x y : ℝ) (n : ℕ) :
    (mkRect x y n true).toSet = boxSet x y (x + rH n) (y + rW n) :=
  rect_toSet_rot90 (rW_pos n) (rH_pos n)

private noncomputable def mkShelfRect (B : Box) (a : ℕ) (rot : Bool) (n : ℕ) : Rectangle :=
  let x0 : ℝ := (B.x0 : ℝ) / gridD
  let y0 : ℝ := (B.y0 : ℝ) / gridD
  if rot then
    let W : ℝ := ((B.y1 - B.y0 : ℕ) : ℝ) / gridD
    mkRect (x0 + shelfY a W n) (y0 + shelfX a W n) n true
  else
    let W : ℝ := ((B.x1 - B.x0 : ℕ) : ℝ) / gridD
    mkRect (x0 + shelfX a W n) (y0 + shelfY a W n) n false

private noncomputable def GTree.place : GTree → Box → ℕ → Option Rectangle
  | .rect k rot, B, n =>
      if n = k then some (mkRect ((B.x0 : ℝ) / gridD) ((B.y0 : ℝ) / gridD) k rot) else none
  | .tail a b rot, B, n =>
      if inTail a b n then some (mkShelfRect B a rot n) else none
  | .sx c l r, B, n =>
      match l.place ⟨B.x0, B.y0, c, B.y1⟩ n with
      | some R => some R
      | none => r.place ⟨c, B.y0, B.x1, B.y1⟩ n
  | .sy c b t, B, n =>
      match b.place ⟨B.x0, B.y0, B.x1, c⟩ n with
      | some R => some R
      | none => t.place ⟨B.x0, c, B.x1, B.y1⟩ n

private def validTail (bw bh a : ℕ) (b : Option ℕ) (rot : Bool) : Bool :=
  let wi := if rot then bh else bw
  let hi := if rot then bw else bh
  Nat.ble gridD (wi * (a + 1)) && Nat.ble gridD (hi * (a + 2)) &&
  let lhs := (wi * (a + 2) - gridD) * (hi * (a + 2) - gridD)
  match b with
  | none => Nat.ble (gridD * gridD * (a + 2) * (a + 2)) (lhs * (a + 1))
  | some m =>
      Nat.blt a m &&
      Nat.ble (gridD * gridD * (a + 2) * (a + 2) * (m - (a + 1))) (lhs * (a + 1) * m)

private def GTree.valid : GTree → Box → Bool
  | .rect n rot, B =>
      Nat.ble B.x0 B.x1 && Nat.ble B.y0 B.y1 &&
      let bw := B.x1 - B.x0
      let bh := B.y1 - B.y0
      if rot then Nat.ble gridD (bw * (n + 2)) && Nat.ble gridD (bh * (n + 1))
      else Nat.ble gridD (bw * (n + 1)) && Nat.ble gridD (bh * (n + 2))
  | .tail a b rot, B =>
      Nat.ble B.x0 B.x1 && Nat.ble B.y0 B.y1 &&
      validTail (B.x1 - B.x0) (B.y1 - B.y0) a b rot
  | .sx c l r, B =>
      Nat.ble B.x0 c && Nat.ble c B.x1 &&
      l.valid ⟨B.x0, B.y0, c, B.y1⟩ && r.valid ⟨c, B.y0, B.x1, B.y1⟩
  | .sy c b t, B =>
      Nat.ble B.y0 c && Nat.ble c B.y1 &&
      b.valid ⟨B.x0, B.y0, B.x1, c⟩ && t.valid ⟨B.x0, c, B.x1, B.y1⟩

private lemma gridD_pos : (0 : ℝ) < (gridD : ℝ) := by unfold gridD; norm_num

private lemma nat_le_div_of_mul {p k : ℕ} (hk : 0 < k) (h : gridD ≤ p * k) :
    (1 : ℝ) / (k : ℝ) ≤ (p : ℝ) / (gridD : ℝ) := by
  have hk' : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  rw [div_le_div_iff₀ hk' gridD_pos]
  have hcast : (gridD : ℝ) ≤ (p : ℝ) * (k : ℝ) := by exact_mod_cast h
  linarith

private lemma rW_le_div_of_mul {p n : ℕ} (h : gridD ≤ p * (n + 1)) :
    rW n ≤ (p : ℝ) / (gridD : ℝ) := by
  have := nat_le_div_of_mul (show 0 < n + 1 by omega) h
  have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  rw [hcast] at this
  exact this

private lemma rH_le_div_of_mul {p n : ℕ} (h : gridD ≤ p * (n + 2)) :
    rH n ≤ (p : ℝ) / (gridD : ℝ) := by
  have := nat_le_div_of_mul (show 0 < n + 2 by omega) h
  have hcast : ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
  rw [hcast] at this
  exact this

private lemma validTail_bounds {bw bh a : ℕ} {b : Option ℕ} {rot : Bool}
    (hv : validTail bw bh a b rot = true) :
    let wi := if rot then bh else bw
    let hi := if rot then bw else bh
    rW a ≤ (wi : ℝ) / gridD ∧
    ∀ n : ℕ, inTail a b n = true →
      shelfY a ((wi : ℝ) / gridD) n + rH n ≤ (hi : ℝ) / gridD := by
  dsimp only [validTail] at hv
  set wi := if rot then bh else bw
  set hi := if rot then bw else bh
  simp only [Bool.and_eq_true, Nat.ble_eq] at hv
  rcases hv with ⟨⟨hW_nat, hH_nat⟩, hBound⟩
  have hW : rW a ≤ (wi : ℝ) / gridD := rW_le_div_of_mul hW_nat
  refine ⟨hW, fun n hin => ?_⟩
  obtain ⟨han, hbn⟩ := inTail_iff.mp hin
  have hDpos := gridD_pos
  have ha1 : (0 : ℝ) < (a : ℝ) + 1 := by positivity
  have ha2 : (0 : ℝ) < (a : ℝ) + 2 := by positivity
  have hW_sub_pos : 0 < (wi : ℝ) / gridD - rH a := by linarith [rH_lt_rW a]
  have hW_le2 : gridD ≤ wi * (a + 2) := le_trans hW_nat (Nat.mul_le_mul_left wi (by omega))
  have hcastW : ((wi * (a + 2) - gridD : ℕ) : ℝ) = (wi : ℝ) * ((a : ℝ) + 2) - gridD := by
    rw [Nat.cast_sub hW_le2]; push_cast; ring
  have hcastH : ((hi * (a + 2) - gridD : ℕ) : ℝ) = (hi : ℝ) * ((a : ℝ) + 2) - gridD := by
    rw [Nat.cast_sub hH_nat]; push_cast; ring
  have hprod : ((wi : ℝ) / gridD - rH a) * ((hi : ℝ) / gridD - rH a) =
      (((wi * (a + 2) - gridD) * (hi * (a + 2) - gridD) : ℕ) : ℝ) /
        ((gridD : ℝ) * gridD * ((a : ℝ) + 2) * ((a : ℝ) + 2)) := by
    rw [Nat.cast_mul, hcastW, hcastH]
    unfold rH
    field_simp
  have hshelf := shelfY_add_rH_le hW han
  suffices hneed : rW a - rW n ≤ ((wi : ℝ) / gridD - rH a) * ((hi : ℝ) / gridD - rH a) by
    have : (rW a - rW n) / ((wi : ℝ) / gridD - rH a) ≤ (hi : ℝ) / gridD - rH a := by
      rw [div_le_iff₀ hW_sub_pos]; linarith
    linarith
  rw [hprod]
  cases b with
  | none =>
    simp only [Nat.ble_eq] at hBound
    have hcast : (gridD : ℝ) * gridD * ((a : ℝ) + 2) * ((a : ℝ) + 2) ≤
        (((wi * (a + 2) - gridD) * (hi * (a + 2) - gridD) : ℕ) : ℝ) * ((a : ℝ) + 1) := by
      exact_mod_cast hBound
    have hden : (0 : ℝ) < (gridD : ℝ) * gridD * ((a : ℝ) + 2) * ((a : ℝ) + 2) := by positivity
    have h1 : rW a ≤ (((wi * (a + 2) - gridD) * (hi * (a + 2) - gridD) : ℕ) : ℝ) /
        ((gridD : ℝ) * gridD * ((a : ℝ) + 2) * ((a : ℝ) + 2)) := by
      unfold rW
      rw [div_le_div_iff₀ ha1 hden]
      linarith
    linarith [rW_pos n]
  | some m =>
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hBound
    rcases hBound with ⟨ham, hBm⟩
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hnm : n + 1 ≤ m := hbn
    have hrm : (1 : ℝ) / (m : ℝ) ≤ rW n := by
      unfold rW
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hnm)
    have hsub_le : rW a - rW n ≤ ((m - (a + 1) : ℕ) : ℝ) / (((a : ℝ) + 1) * (m : ℝ)) := by
      have hsub_eq : ((m - (a + 1) : ℕ) : ℝ) = (m : ℝ) - ((a : ℝ) + 1) := by
        rw [Nat.cast_sub (show a + 1 ≤ m by omega)]; push_cast; ring
      rw [hsub_eq]
      have : rW a - 1 / (m : ℝ) = ((m : ℝ) - ((a : ℝ) + 1)) / (((a : ℝ) + 1) * (m : ℝ)) := by
        unfold rW; field_simp
      linarith
    have hcast : (gridD : ℝ) * gridD * ((a : ℝ) + 2) * ((a : ℝ) + 2) * ((m - (a + 1) : ℕ) : ℝ) ≤
        (((wi * (a + 2) - gridD) * (hi * (a + 2) - gridD) : ℕ) : ℝ) * ((a : ℝ) + 1) * (m : ℝ) := by
      exact_mod_cast hBm
    have hden1 : (0 : ℝ) < ((a : ℝ) + 1) * (m : ℝ) := by positivity
    have hden2 : (0 : ℝ) < (gridD : ℝ) * gridD * ((a : ℝ) + 2) * ((a : ℝ) + 2) := by positivity
    have h2 : ((m - (a + 1) : ℕ) : ℝ) / (((a : ℝ) + 1) * (m : ℝ)) ≤
        (((wi * (a + 2) - gridD) * (hi * (a + 2) - gridD) : ℕ) : ℝ) /
          ((gridD : ℝ) * gridD * ((a : ℝ) + 2) * ((a : ℝ) + 2)) := by
      rw [div_le_div_iff₀ hden1 hden2]
      linarith
    linarith

private lemma place_spec {t : GTree} {B : Box} {n : ℕ} {R : Rectangle}
    (hv : t.valid B = true) (hp : t.place B n = some R) :
    R.width = 1 / ((n : ℝ) + 1) ∧ R.height = 1 / ((n : ℝ) + 2) ∧ R.toSet ⊆ B.toSet := by
  induction t generalizing B R with
  | rect k rot =>
    simp only [GTree.place] at hp
    split_ifs at hp with hnk
    · subst hnk
      have hR : R = mkRect ((B.x0 : ℝ) / gridD) ((B.y0 : ℝ) / gridD) n rot :=
        Option.some.inj hp.symm
      subst hR
      refine ⟨mkRect_width _ _ _ _, mkRect_height _ _ _ _, ?_⟩
      simp only [GTree.valid, Bool.and_eq_true, Nat.ble_eq] at hv
      rcases hv with ⟨⟨hx, hy⟩, hfit⟩
      have hx_add : (B.x0 : ℝ) / gridD + ((B.x1 - B.x0 : ℕ) : ℝ) / gridD = (B.x1 : ℝ) / gridD := by
        rw [Nat.cast_sub hx]; ring
      have hy_add : (B.y0 : ℝ) / gridD + ((B.y1 - B.y0 : ℕ) : ℝ) / gridD = (B.y1 : ℝ) / gridD := by
        rw [Nat.cast_sub hy]; ring
      cases rot
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] at hfit
        rw [mkRect_toSet_false, Box.toSet]
        have hw := rW_le_div_of_mul hfit.1
        have hh := rH_le_div_of_mul hfit.2
        exact boxSet_subset_boxSet le_rfl (by linarith) le_rfl (by linarith)
      · simp only [↓reduceIte, Bool.and_eq_true, Nat.ble_eq] at hfit
        rw [mkRect_toSet_true, Box.toSet]
        have hh := rH_le_div_of_mul hfit.1
        have hw := rW_le_div_of_mul hfit.2
        exact boxSet_subset_boxSet le_rfl (by linarith) le_rfl (by linarith)
  | tail a b rot =>
    simp only [GTree.place] at hp
    split_ifs at hp with hmem
    · have hR : R = mkShelfRect B a rot n := Option.some.inj hp.symm
      subst hR
      simp only [GTree.valid, Bool.and_eq_true, Nat.ble_eq] at hv
      rcases hv with ⟨⟨hx, hy⟩, hvt⟩
      have hx_add : (B.x0 : ℝ) / gridD + ((B.x1 - B.x0 : ℕ) : ℝ) / gridD = (B.x1 : ℝ) / gridD := by
        rw [Nat.cast_sub hx]; ring
      have hy_add : (B.y0 : ℝ) / gridD + ((B.y1 - B.y0 : ℕ) : ℝ) / gridD = (B.y1 : ℝ) / gridD := by
        rw [Nat.cast_sub hy]; ring
      have htb := validTail_bounds hvt
      have han : a ≤ n := (inTail_iff.mp hmem).1
      cases rot
      · simp only [Bool.false_eq_true, ↓reduceIte] at htb
        rcases htb with ⟨hW, hH⟩
        refine ⟨by simp [mkShelfRect, mkRect_width], by simp [mkShelfRect, mkRect_height], ?_⟩
        simp only [mkShelfRect, Bool.false_eq_true, ↓reduceIte, mkRect_toSet_false, Box.toSet]
        have hx0 := shelfX_nonneg a (((B.x1 - B.x0 : ℕ) : ℝ) / gridD) n
        have hy0 := shelfY_nonneg a (((B.x1 - B.x0 : ℕ) : ℝ) / gridD) n
        have hx1 := shelfX_add_rW_le hW han
        have hy1 := hH n hmem
        exact boxSet_subset_boxSet (by linarith) (by linarith) (by linarith) (by linarith)
      · simp only [↓reduceIte] at htb
        rcases htb with ⟨hW, hH⟩
        refine ⟨by simp [mkShelfRect, mkRect_width], by simp [mkShelfRect, mkRect_height], ?_⟩
        simp only [mkShelfRect, ↓reduceIte, mkRect_toSet_true, Box.toSet]
        have hx0 := shelfX_nonneg a (((B.y1 - B.y0 : ℕ) : ℝ) / gridD) n
        have hy0 := shelfY_nonneg a (((B.y1 - B.y0 : ℕ) : ℝ) / gridD) n
        have hx1 := shelfX_add_rW_le hW han
        have hy1 := hH n hmem
        exact boxSet_subset_boxSet (by linarith) (by linarith) (by linarith) (by linarith)
  | sx c l r ihl ihr =>
    simp only [GTree.valid, Bool.and_eq_true, Nat.ble_eq] at hv
    rcases hv with ⟨⟨⟨hx0c, hcx1⟩, hvl⟩, hvr⟩
    simp only [GTree.place] at hp
    cases hpl : l.place ⟨B.x0, B.y0, c, B.y1⟩ n with
    | some Rl =>
      rw [hpl] at hp
      have hR : R = Rl := Option.some.inj hp.symm
      subst hR
      obtain ⟨hw, hh, hsub⟩ := ihl hvl hpl
      refine ⟨hw, hh, hsub.trans (boxSet_subset_boxSet le_rfl ?_ le_rfl le_rfl)⟩
      exact div_le_div_of_nonneg_right (by exact_mod_cast hcx1) gridD_pos.le
    | none =>
      rw [hpl] at hp
      obtain ⟨hw, hh, hsub⟩ := ihr hvr hp
      refine ⟨hw, hh, hsub.trans (boxSet_subset_boxSet ?_ le_rfl le_rfl le_rfl)⟩
      exact div_le_div_of_nonneg_right (by exact_mod_cast hx0c) gridD_pos.le
  | sy c b t ihb iht =>
    simp only [GTree.valid, Bool.and_eq_true, Nat.ble_eq] at hv
    rcases hv with ⟨⟨⟨hy0c, hcy1⟩, hvb⟩, hvt⟩
    simp only [GTree.place] at hp
    cases hpb : b.place ⟨B.x0, B.y0, B.x1, c⟩ n with
    | some Rb =>
      rw [hpb] at hp
      have hR : R = Rb := Option.some.inj hp.symm
      subst hR
      obtain ⟨hw, hh, hsub⟩ := ihb hvb hpb
      refine ⟨hw, hh, hsub.trans (boxSet_subset_boxSet le_rfl le_rfl le_rfl ?_)⟩
      exact div_le_div_of_nonneg_right (by exact_mod_cast hcy1) gridD_pos.le
    | none =>
      rw [hpb] at hp
      obtain ⟨hw, hh, hsub⟩ := iht hvt hp
      refine ⟨hw, hh, hsub.trans (boxSet_subset_boxSet le_rfl le_rfl ?_ le_rfl)⟩
      exact div_le_div_of_nonneg_right (by exact_mod_cast hy0c) gridD_pos.le

private lemma place_disjoint {t : GTree} {B : Box} {m n : ℕ} {Rm Rn : Rectangle}
    (hv : t.valid B = true) (hpm : t.place B m = some Rm) (hpn : t.place B n = some Rn)
    (hne : m ≠ n) :
    interior Rm.toSet ∩ interior Rn.toSet = ∅ := by
  induction t generalizing B Rm Rn with
  | rect k rot =>
    simp only [GTree.place] at hpm hpn
    split_ifs at hpm with hm
    split_ifs at hpn with hn
    exact (hne (hm.trans hn.symm)).elim
  | tail a b rot =>
    simp only [GTree.place] at hpm hpn
    split_ifs at hpm with hm
    split_ifs at hpn with hn
    have hRm : Rm = mkShelfRect B a rot m := Option.some.inj hpm.symm
    have hRn : Rn = mkShelfRect B a rot n := Option.some.inj hpn.symm
    subst hRm; subst hRn
    simp only [GTree.valid, Bool.and_eq_true, Nat.ble_eq] at hv
    have htb := validTail_bounds hv.2
    have hm1 := (inTail_iff.mp hm).1
    have hn1 := (inTail_iff.mp hn).1
    cases rot
    · simp only [Bool.false_eq_true, ↓reduceIte] at htb
      simp only [mkShelfRect, Bool.false_eq_true, ↓reduceIte, mkRect_toSet_false]
      have hsep := shelf_disjoint_coords htb.1 hm1 hn1 hne
      apply boxSet_disjoint_of_sep
      rcases hsep with h | h | h | h
      · left; linarith
      · right; left; linarith
      · right; right; left; linarith
      · right; right; right; linarith
    · simp only [↓reduceIte] at htb
      simp only [mkShelfRect, ↓reduceIte, mkRect_toSet_true]
      have hsep := shelf_disjoint_coords htb.1 hm1 hn1 hne
      apply boxSet_disjoint_of_sep
      rcases hsep with h | h | h | h
      · right; right; left; linarith
      · right; right; right; linarith
      · left; linarith
      · right; left; linarith
  | sx c l r ihl ihr =>
    simp only [GTree.valid, Bool.and_eq_true, Nat.ble_eq] at hv
    rcases hv with ⟨⟨_, hvl⟩, hvr⟩
    simp only [GTree.place] at hpm hpn
    cases hlm : l.place ⟨B.x0, B.y0, c, B.y1⟩ m with
    | some Rlm =>
      rw [hlm] at hpm
      have hRm : Rm = Rlm := Option.some.inj hpm.symm
      subst hRm
      cases hln : l.place ⟨B.x0, B.y0, c, B.y1⟩ n with
      | some Rln =>
        rw [hln] at hpn
        have hRn : Rn = Rln := Option.some.inj hpn.symm
        subst hRn
        exact ihl hvl hlm hln
      | none =>
        rw [hln] at hpn
        have hsubm := (place_spec hvl hlm).2.2
        have hsubn := (place_spec hvr hpn).2.2
        exact interior_disjoint_of_subset hsubm hsubn (boxSet_disjoint_of_le_x le_rfl)
    | none =>
      rw [hlm] at hpm
      cases hln : l.place ⟨B.x0, B.y0, c, B.y1⟩ n with
      | some Rln =>
        rw [hln] at hpn
        have hRn : Rn = Rln := Option.some.inj hpn.symm
        subst hRn
        have hsubm := (place_spec hvr hpm).2.2
        have hsubn := (place_spec hvl hln).2.2
        rw [Set.inter_comm]
        exact interior_disjoint_of_subset hsubn hsubm (boxSet_disjoint_of_le_x le_rfl)
      | none =>
        rw [hln] at hpn
        exact ihr hvr hpm hpn
  | sy c b t ihb iht =>
    simp only [GTree.valid, Bool.and_eq_true, Nat.ble_eq] at hv
    rcases hv with ⟨⟨_, hvb⟩, hvt⟩
    simp only [GTree.place] at hpm hpn
    cases hbm : b.place ⟨B.x0, B.y0, B.x1, c⟩ m with
    | some Rbm =>
      rw [hbm] at hpm
      have hRm : Rm = Rbm := Option.some.inj hpm.symm
      subst hRm
      cases hbn : b.place ⟨B.x0, B.y0, B.x1, c⟩ n with
      | some Rbn =>
        rw [hbn] at hpn
        have hRn : Rn = Rbn := Option.some.inj hpn.symm
        subst hRn
        exact ihb hvb hbm hbn
      | none =>
        rw [hbn] at hpn
        have hsubm := (place_spec hvb hbm).2.2
        have hsubn := (place_spec hvt hpn).2.2
        exact interior_disjoint_of_subset hsubm hsubn (boxSet_disjoint_of_le_y le_rfl)
    | none =>
      rw [hbm] at hpm
      cases hbn : b.place ⟨B.x0, B.y0, B.x1, c⟩ n with
      | some Rbn =>
        rw [hbn] at hpn
        have hRn : Rn = Rbn := Option.some.inj hpn.symm
        subst hRn
        have hsubm := (place_spec hvt hpm).2.2
        have hsubn := (place_spec hvb hbn).2.2
        rw [Set.inter_comm]
        exact interior_disjoint_of_subset hsubn hsubm (boxSet_disjoint_of_le_y le_rfl)
      | none =>
        rw [hbn] at hpn
        exact iht hvt hpm hpn

/-! ### Balanced Depth-8 Radix-Trie Coverage Verification -/

private inductive BitTrie where
  | leaf (b : Bool)
  | node (l r : BitTrie)

private def BitTrie.set : ℕ → ℕ → BitTrie → BitTrie
  | 0, _, _ => .leaf true
  | d + 1, n, .leaf b =>
      if Nat.beq (n % 2) 0 then .node (BitTrie.set d (n / 2) (.leaf b)) (.leaf b)
      else .node (.leaf b) (BitTrie.set d (n / 2) (.leaf b))
  | d + 1, n, .node l r =>
      if Nat.beq (n % 2) 0 then .node (BitTrie.set d (n / 2) l) r
      else .node l (BitTrie.set d (n / 2) r)

private def BitTrie.get : ℕ → ℕ → BitTrie → Bool
  | 0, _, .leaf b => b
  | 0, _, .node _ _ => false
  | _ + 1, _, .leaf b => b
  | d + 1, n, .node l r =>
      if Nat.beq (n % 2) 0 then l.get d (n / 2) else r.get d (n / 2)

private def BitTrie.union : BitTrie → BitTrie → BitTrie
  | .leaf true, _ => .leaf true
  | _, .leaf true => .leaf true
  | .leaf false, t => t
  | t, .leaf false => t
  | .node l1 r1, .node l2 r2 => .node (l1.union l2) (r1.union r2)

private lemma BitTrie.get_leaf_false (d n : ℕ) : (BitTrie.leaf false).get d n = false := by
  cases d <;> rfl

private lemma BitTrie.get_set_leaf_false {d k n : ℕ}
    (hk : k < 2 ^ d) (hn : n < 2 ^ d) (h : ((BitTrie.leaf false).set d k).get d n = true) :
    n = k := by
  induction d generalizing k n with
  | zero => omega
  | succ d ih =>
    have hk' : k / 2 < 2 ^ d := by rw [pow_succ'] at hk; omega
    have hn' : n / 2 < 2 ^ d := by rw [pow_succ'] at hn; omega
    simp only [BitTrie.set] at h
    split_ifs at h with hke
    · simp only [BitTrie.get] at h
      split_ifs at h with hne
      · have hdiv := ih hk' hn' h
        have hkm : k % 2 = 0 := Nat.eq_of_beq_eq_true hke
        have hnm : n % 2 = 0 := Nat.eq_of_beq_eq_true hne
        omega
      · rw [BitTrie.get_leaf_false] at h; cases h
    · simp only [BitTrie.get] at h
      split_ifs at h with hne
      · rw [BitTrie.get_leaf_false] at h; cases h
      · have hdiv := ih hk' hn' h
        have hkm : k % 2 ≠ 0 := by intro he; exact hke (by simp [he])
        have hnm : n % 2 ≠ 0 := by intro he; exact hne (by simp [he])
        omega

private lemma BitTrie.get_union_imp {d n : ℕ} {t1 t2 : BitTrie}
    (h : (t1.union t2).get d n = true) : t1.get d n = true ∨ t2.get d n = true := by
  induction d generalizing n t1 t2 with
  | zero =>
    cases t1 with
    | leaf b1 =>
      cases b1
      · cases t2 with
        | leaf b2 => cases b2 <;> simp [BitTrie.union, BitTrie.get] at h ⊢
        | node _ _ => simp [BitTrie.union, BitTrie.get] at h
      · exact Or.inl rfl
    | node _ _ =>
      cases t2 with
      | leaf b2 => cases b2 <;> simp [BitTrie.union, BitTrie.get] at h ⊢
      | node _ _ => simp [BitTrie.union, BitTrie.get] at h
  | succ d ih =>
    cases t1 with
    | leaf b1 =>
      cases b1
      · cases t2 with
        | leaf b2 => cases b2 <;> simp [BitTrie.union, BitTrie.get] at h ⊢
        | node _ _ => exact Or.inr h
      · exact Or.inl rfl
    | node l1 r1 =>
      cases t2 with
      | leaf b2 =>
        cases b2
        · exact Or.inl h
        · exact Or.inr rfl
      | node l2 r2 =>
        simp only [BitTrie.union, BitTrie.get] at h ⊢
        split_ifs at h ⊢ <;> exact ih h

private def GTree.toTrie : GTree → BitTrie
  | .rect k _ => if Nat.blt k 256 then (BitTrie.leaf false).set 8 k else .leaf false
  | .tail _ _ _ => .leaf false
  | .sx _ l r => l.toTrie.union r.toTrie
  | .sy _ b t => b.toTrie.union t.toTrie

private lemma isSome_of_toTrie {t : GTree} {B : Box} {n : ℕ}
    (hn : n < 256) (h : t.toTrie.get 8 n = true) : (t.place B n).isSome = true := by
  induction t generalizing B with
  | rect k rot =>
    simp only [GTree.toTrie] at h
    split_ifs at h with hk
    · have hk' : k < 2 ^ 8 := by have := Nat.blt_eq.mp hk; omega
      have hnk : n = k := BitTrie.get_set_leaf_false hk' (by omega) h
      simp [GTree.place, hnk]
    · rw [BitTrie.get_leaf_false] at h; cases h
  | tail _ _ _ =>
    simp [GTree.toTrie, BitTrie.get_leaf_false] at h
  | sx c l r ihl ihr =>
    simp only [GTree.toTrie] at h
    simp only [GTree.place]
    cases hpl : l.place ⟨B.x0, B.y0, c, B.y1⟩ n with
    | some R => rfl
    | none =>
      rcases BitTrie.get_union_imp h with hl | hr
      · have := ihl (B := ⟨B.x0, B.y0, c, B.y1⟩) hl
        rw [hpl] at this; cases this
      · exact ihr hr
  | sy c b t ihb iht =>
    simp only [GTree.toTrie] at h
    simp only [GTree.place]
    cases hpb : b.place ⟨B.x0, B.y0, B.x1, c⟩ n with
    | some R => rfl
    | none =>
      rcases BitTrie.get_union_imp h with hb | ht
      · have := ihb (B := ⟨B.x0, B.y0, B.x1, c⟩) hb
        rw [hpb] at this; cases this
      · exact iht ht

private def BitTrie.checkRange (tr : BitTrie) : ℕ → ℕ → Bool
  | 0, lo => tr.get 8 lo
  | fuel + 1, lo => tr.checkRange fuel lo && tr.checkRange fuel (lo + 2 ^ fuel)

private lemma BitTrie.get_of_checkRange {tr : BitTrie} {fuel lo n : ℕ}
    (hc : tr.checkRange fuel lo = true) (hlo : lo ≤ n) (hhi : n < lo + 2 ^ fuel) :
    tr.get 8 n = true := by
  induction fuel generalizing lo with
  | zero =>
    have : n = lo := by omega
    subst this; exact hc
  | succ f ih =>
    simp only [BitTrie.checkRange, Bool.and_eq_true] at hc
    by_cases hmid : n < lo + 2 ^ f
    · exact ih hc.1 hlo hmid
    · exact ih hc.2 (by omega) (by rw [pow_succ'] at hhi; omega)

private def GTree.hasTail (a : ℕ) (b : Option ℕ) : GTree → Bool
  | .rect _ _ => false
  | .tail a' b' _ => (a == a') && (b == b')
  | .sx _ l r => l.hasTail a b || r.hasTail a b
  | .sy _ bt tp => bt.hasTail a b || tp.hasTail a b

private lemma isSome_of_hasTail {t : GTree} {B : Box} {a n : ℕ} {b : Option ℕ}
    (ht : t.hasTail a b = true) (hin : inTail a b n = true) :
    (t.place B n).isSome = true := by
  induction t generalizing B with
  | rect _ _ => simp [GTree.hasTail] at ht
  | tail a' b' rot =>
    simp only [GTree.hasTail, Bool.and_eq_true, beq_iff_eq] at ht
    rcases ht with ⟨rfl, rfl⟩
    simp [GTree.place, hin]
  | sx c l r ihl ihr =>
    simp only [GTree.hasTail, Bool.or_eq_true] at ht
    simp only [GTree.place]
    cases hpl : l.place ⟨B.x0, B.y0, c, B.y1⟩ n with
    | some R => rfl
    | none =>
      rcases ht with hl | hr
      · have := ihl (B := ⟨B.x0, B.y0, c, B.y1⟩) hl
        rw [hpl] at this; cases this
      · exact ihr hr
  | sy c bt tp ihb iht =>
    simp only [GTree.hasTail, Bool.or_eq_true] at ht
    simp only [GTree.place]
    cases hpb : bt.place ⟨B.x0, B.y0, B.x1, c⟩ n with
    | some R => rfl
    | none =>
      rcases ht with hb | ht'
      · have := ihb (B := ⟨B.x0, B.y0, B.x1, c⟩) hb
        rw [hpb] at this; cases this
      · exact iht ht'

private def GTree.checkTailChain (t : GTree) : ℕ → List (Option ℕ) → Bool
  | _, [] => false
  | cur, none :: _ => t.hasTail cur none
  | cur, some m :: rest => t.hasTail cur (some m) && t.checkTailChain m rest

private lemma isSome_of_checkTailChain {t : GTree} {B : Box} {chain : List (Option ℕ)}
    {cur n : ℕ} (hc : t.checkTailChain cur chain = true) (hcn : cur ≤ n) :
    (t.place B n).isSome = true := by
  induction chain generalizing cur with
  | nil => simp [GTree.checkTailChain] at hc
  | cons hd tl ih =>
    cases hd with
    | none =>
      exact isSome_of_hasTail hc (inTail_iff.mpr ⟨hcn, trivial⟩)
    | some m =>
      simp only [GTree.checkTailChain, Bool.and_eq_true] at hc
      by_cases hnm : n < m
      · exact isSome_of_hasTail hc.1 (inTail_iff.mpr ⟨hcn, hnm⟩)
      · exact ih hc.2 (by omega)

/-! ### Explicit Verified Guillotine Partition of `[0, 501/500]²` -/

private def packingTree : GTree :=
  (.sy 25000
    (.sx 50000 (.rect 0 false) (.tail 614 (some 695) true))
    (.sx 25000
      (.sy 41667
        (.rect 1 false)
        (.sx 8334
          (.sy 48810
            (.rect 5 false)
            (.sx 1316
              (.rect 37 false)
              (.sx 2599
                (.rect 38 false)
                (.sx 3849
                  (.rect 39 false)
                  (.sx 5069
                    (.sy 50001 (.rect 40 false) (.tail 25675 none false))
                    (.sx 5839
                      (.sy 49568 (.rect 64 false) (.rect 92 false))
                      (.sx 6597
                        (.sy 49557 (.rect 65 false) (.rect 91 false))
                        (.sx 7344
                          (.sy 49546 (.rect 66 false) (.rect 89 false))
                          (.sy 49535
                            (.sx 8080 (.rect 67 false) (.tail 2362 (some 2796) true))
                            (.sx 7913 (.rect 87 false) (.rect 117 true)))))))))))
          (.sx 15477
            (.sy 47917
              (.rect 6 false)
              (.sx 10607
                (.rect 21 false)
                (.sx 12531
                  (.sy 49769
                    (.rect 25 false)
                    (.sx 10939
                      (.rect 150 false)
                      (.sx 11268
                        (.rect 151 false)
                        (.sx 11595
                          (.rect 152 false)
                          (.sx 11916 (.rect 155 false) (.rect 156 false))))))
                  (.sx 14383
                    (.sy 49703
                      (.rect 26 false)
                      (.sx 12931
                        (.rect 124 false)
                        (.sx 13328
                          (.rect 125 false)
                          (.sx 13722 (.rect 126 false) (.rect 132 false)))))
                    (.sy 49029 (.rect 44 true) (.rect 45 false))))))
            (.sx 21727
              (.sy 47223
                (.rect 7 false)
                (.sx 18419
                  (.sy 50001 (.rect 16 false) (.tail 1711 (some 1988) false))
                  (.sx 21197
                    (.sy 49855 (.rect 17 false) (.tail 485 (some 524) false))
                    (.sy 47755
                      (.rect 93 true)
                      (.sy 48271
                        (.rect 95 false)
                        (.sy 48782
                          (.rect 96 false)
                          (.sy 49288
                            (.rect 97 false)
                            (.sy 49788 (.rect 98 false) (.rect 161 false)))))))))
              (.sy 45001
                (.sx 24852 (.rect 14 true) (.tail 865 (some 964) true))
                (.sy 47943
                  (.sx 24852 (.rect 15 false) (.tail 964 (some 1081) true))
                  (.sx 23901
                    (.sy 50027 (.rect 22 false) (.tail 5126 (some 7128) false))
                    (.sy 48750
                      (.sx 24721 (.rect 60 false) (.tail 1988 (some 2362) true))
                      (.sy 49544
                        (.sx 24708 (.rect 61 false) (.tail 1507 (some 1711) true))
                        (.sx 24463 (.rect 88 false) (.rect 101 false)))))))))))
      (.sy 37500
        (.sx 41667
          (.rect 2 false)
          (.sy 35000
            (.sx 50001 (.rect 4 true) (.tail 773 (some 865) true))
            (.sx 44299
              (.rect 18 false)
              (.sx 46799
                (.sy 37381 (.rect 19 false) (.tail 1343 (some 1507) false))
                (.sx 49180
                  (.sy 37273 (.rect 20 false) (.tail 695 (some 773) false))
                  (.sy 35926
                    (.rect 53 true)
                    (.sy 36819
                      (.rect 54 false)
                      (.sx 49865 (.rect 72 false) (.tail 2796 (some 3334) true)))))))))
        (.sx 37500
          (.sy 47500
            (.rect 3 false)
            (.sx 26786
              (.sy 49225 (.rect 27 false) (.sx 25878 (.rect 56 false) (.rect 57 false)))
              (.sx 28511
                (.sy 49167 (.rect 28 false) (.sx 27730 (.rect 52 false) (.rect 63 true)))
                (.sx 30178
                  (.sy 49113
                    (.rect 29 false)
                    (.sx 29511
                      (.rect 49 false)
                      (.sy 49789 (.rect 73 true) (.sx 29824 (.rect 159 false) (.rect 160 false)))))
                  (.sx 31791
                    (.sy 49063
                      (.rect 30 false)
                      (.sx 31220 (.rect 47 false) (.sy 49638 (.rect 86 true) (.rect 107 false))))
                    (.sx 33354
                      (.sy 49016
                        (.rect 31 false)
                        (.sx 32855 (.rect 46 false) (.sy 49516 (.rect 99 true) (.rect 100 false))))
                      (.sx 34870
                        (.sy 48971
                          (.rect 32 false)
                          (.sx 34491
                            (.rect 43 false)
                            (.sy 49353
                              (.rect 130 true)
                              (.sy 49729 (.rect 131 false) (.rect 133 false)))))
                        (.sy 48929
                          (.sx 36341
                            (.rect 33 false)
                            (.sy 48663 (.rect 42 true) (.tail 1081 (some 1210) false)))
                          (.sx 36061
                            (.rect 41 false)
                            (.sx 36855
                              (.sy 49711
                                (.rect 62 false)
                                (.sx 36449 (.rect 128 false) (.rect 129 false)))
                              (.sy 49579 (.rect 76 true) (.rect 94 false))))))))))))
          (.sy 42500
            (.sx 43056
              (.rect 8 false)
              (.sx 48056
                (.sy 42046
                  (.rect 9 false)
                  (.sx 43511
                    (.rect 109 false)
                    (.sx 43962
                      (.rect 110 false)
                      (.sx 44409
                        (.rect 111 false)
                        (.sx 44852
                          (.rect 112 false)
                          (.sx 45291
                            (.rect 113 false)
                            (.sx 45726
                              (.rect 114 false)
                              (.sx 46158
                                (.rect 115 false)
                                (.sx 46586
                                  (.rect 116 false)
                                  (.sx 47007
                                    (.rect 118 false)
                                    (.sx 47424 (.rect 119 false) (.rect 120 false))))))))))))
                (.sy 39584
                  (.rect 23 true)
                  (.sy 41508
                    (.rect 24 false)
                    (.sx 48904
                      (.sy 42342 (.rect 58 false) (.tail 7128 (some 11175) false))
                      (.sx 49738
                        (.sy 42328 (.rect 59 false) (.tail 4039 (some 5126) false))
                        (.sy 41871 (.rect 137 true) (.rect 138 false))))))))
            (.sx 42046
              (.sy 46667
                (.rect 10 false)
                (.sx 41072
                  (.sy 50001 (.rect 13 false) (.tail 1210 (some 1343) false))
                  (.sy 47648
                    (.rect 50 true)
                    (.sy 48592
                      (.rect 51 false)
                      (.sy 49470 (.rect 55 false) (.sx 41705 (.rect 78 false) (.rect 145 true)))))))
              (.sy 46347
                (.sx 46213
                  (.rect 11 false)
                  (.sx 46617
                    (.sy 42900
                      (.rect 123 false)
                      (.sy 43268
                        (.rect 134 false)
                        (.sy 43633
                          (.rect 135 false)
                          (.sy 43996
                            (.rect 136 false)
                            (.sy 44351
                              (.rect 139 false)
                              (.sy 44704
                                (.rect 140 false)
                                (.sy 45054
                                  (.rect 141 false)
                                  (.sy 45402
                                    (.rect 142 false)
                                    (.sy 45747 (.rect 143 false) (.rect 144 false))))))))))
                    (.sy 42838
                      (.sx 46958
                        (.rect 146 false)
                        (.sx 47296
                          (.rect 147 false)
                          (.sx 47632
                            (.rect 148 false)
                            (.sx 47966
                              (.rect 149 false)
                              (.sx 48283
                                (.rect 157 false)
                                (.sx 48598 (.rect 158 false) (.tail 524 (some 565) false)))))))
                      (.tail 162 (some 485) true))))
                (.sx 45893
                  (.sy 49919 (.rect 12 false) (.tail 565 (some 614) false))
                  (.sx 47322
                    (.sy 47736
                      (.rect 34 false)
                      (.sy 49088
                        (.rect 35 false)
                        (.sx 46914
                          (.rect 48 false)
                          (.sy 49498 (.rect 121 true) (.rect 122 false)))))
                    (.sy 47663
                      (.sx 48674
                        (.rect 36 false)
                        (.sx 49399
                          (.sy 47062 (.rect 68 false) (.rect 82 false))
                          (.sy 47052 (.rect 70 true) (.rect 80 false))))
                      (.sx 48037
                        (.sy 48368
                          (.rect 69 false)
                          (.sy 49053
                            (.rect 71 false)
                            (.sy 49711
                              (.rect 74 false)
                              (.sx 47713 (.rect 127 false) (.rect 153 true)))))
                        (.sy 48313
                          (.sx 48695
                            (.rect 75 false)
                            (.sx 49337 (.rect 77 false) (.rect 79 false)))
                          (.sx 48647
                            (.sy 48916
                              (.rect 81 false)
                              (.sy 49505 (.rect 83 false) (.rect 84 false)))
                            (.sy 48888
                              (.sx 49229
                                (.rect 85 false)
                                (.sx 49779 (.rect 90 false) (.rect 154 true)))
                              (.sx 49133
                                (.sy 49369 (.rect 102 false) (.rect 103 false))
                                (.sy 49360
                                  (.sx 49610 (.rect 104 false) (.rect 105 false))
                                  (.sx 49601
                                    (.sy 49823 (.rect 106 false) (.tail 11175 (some 25675) false))
                                    (.sy 49815 (.rect 108 false) (.tail 3334 (some 4039) false)))))))))))))))))))

private def packingChain : List (Option ℕ) :=
  [some 485, some 524, some 565, some 614, some 695, some 773, some 865, some 964, some 1081, some 1210, some 1343, some 1507, some 1711, some 1988, some 2362, some 2796, some 3334, some 4039, some 5126, some 7128, some 11175, some 25675, none]

private theorem packingTree_valid : packingTree.valid rootBox = true := by decide

private theorem packingTree_prefix :
    (let tr := packingTree.toTrie
     tr.checkRange 7 0 && tr.checkRange 5 128 && tr.checkRange 1 160) = true := by decide

private theorem packingTree_chain : packingTree.checkTailChain 162 packingChain = true := by decide

private lemma packingTree_isSome (n : ℕ) : (packingTree.place rootBox n).isSome = true := by
  by_cases hn : n < 162
  · have hp := packingTree_prefix
    dsimp only at hp
    simp only [Bool.and_eq_true] at hp
    have hget : packingTree.toTrie.get 8 n = true := by
      by_cases h1 : n < 128
      · exact BitTrie.get_of_checkRange hp.1.1 (by omega) (by omega)
      · by_cases h2 : n < 160
        · exact BitTrie.get_of_checkRange hp.1.2 (by omega) (by omega)
        · exact BitTrie.get_of_checkRange hp.2 (by omega) (by omega)
    exact isSome_of_toTrie (by omega) hget
  · exact isSome_of_checkTailChain packingTree_chain (by omega)

private lemma rootBox_toSet_eq :
    rootBox.toSet = Rectangle.toSet ⟨501/500, 501/500, (0, 0), 0⟩ := by
  rw [rect_toSet_rot0 (by norm_num) (by norm_num)]
  simp only [rootBox, Box.toSet, gridD, gridLD]
  norm_num

/-- It is known that packing the rectangles into a square of side length `501/500` is possible.

Reference: https://www.sciencedirect.com/science/article/pii/S0167506008706009
-/
theorem rectangles_pack_square_501_div_500 :
    (∃ c : Configuration,
      (∀ n, (c.rect n).toSet ⊆ Rectangle.toSet ⟨501/500, 501/500, (0, 0), 0⟩) ∧
      c.IsPacking) := by
  let c : Configuration :=
    { rect := fun n => (packingTree.place rootBox n).get (packingTree_isSome n)
      rect_width := fun n =>
        (place_spec packingTree_valid (Option.some_get (packingTree_isSome n)).symm).1
      rect_height := fun n =>
        (place_spec packingTree_valid (Option.some_get (packingTree_isSome n)).symm).2.1 }
  refine ⟨c, fun n => ?_, fun m n hne => ?_⟩
  · rw [← rootBox_toSet_eq]
    exact (place_spec packingTree_valid (Option.some_get (packingTree_isSome n)).symm).2.2
  · exact place_disjoint packingTree_valid
      (Option.some_get (packingTree_isSome m)).symm
      (Option.some_get (packingTree_isSome n)).symm hne

/-- It is known that packing the rectangles into a square of side length `133/132` is possible.

Reference: https://www.sciencedirect.com/science/article/pii/0097316594901163
-/
theorem rectangles_pack_square_133_div_132 :
    (∃ c : Configuration,
      (∀ n, (c.rect n).toSet ⊆ Rectangle.toSet ⟨133/132, 133/132, (0, 0), 0⟩) ∧
      c.IsPacking) := by
  obtain ⟨c, hsub, hpack⟩ := rectangles_pack_square_501_div_500
  have hsq : Rectangle.toSet ⟨501/500, 501/500, (0, 0), 0⟩ ⊆
      Rectangle.toSet ⟨133/132, 133/132, (0, 0), 0⟩ := by
    rw [rect_toSet_rot0 (by norm_num) (by norm_num),
      rect_toSet_rot0 (by norm_num) (by norm_num)]
    exact boxSet_subset_boxSet le_rfl (by norm_num) le_rfl (by norm_num)
  exact ⟨c, fun n => (hsub n).trans hsq, hpack⟩

end Mathoverflow34145
