module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Oriented.Affine
public import Mathlib.Geometry.Euclidean.Basic
public import FormalConjecturesProofs.Geometry2dDefs

@[expose] public section

open scoped EuclideanGeometry

namespace EuclideanGeometry

variable {V P : Type*} {n : ℕ}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
variable [Module.Oriented ℝ V (Fin 2)] [Fact (Module.finrank ℝ V = 2)]

def IsCcwConvexPolygon (p : Fin n → P) : Prop :=
  ∀ ⦃i j k⦄, i < j → j < k → (∡ (p i) (p j) (p k)).sign = 1

end EuclideanGeometry

open Affine EuclideanGeometry

namespace Erdos189

def Erdos189For (P : ℝ² → ℝ² → ℝ² → ℝ² → Prop) (A : ℝ² → ℝ² → ℝ² → ℝ² → ℝ) :=
    ∀ᵉ (n > 0) (colouring : ℝ² → Fin n), ∃ colour, ∀ area > (0 : ℝ), ∃ a b c d,
      {a, b, c, d} ⊆ colouring⁻¹' {colour} ∧
      IsCcwConvexPolygon ![a, b, c, d] ∧
      A a b c d = area ∧
      P a b c d

/-- Two reals whose horizontal strips of width `1/3` have the same index mod `10`
cannot differ by an amount whose square lies in `[1/2, 1]`. -/
lemma strip_key (x y : ℝ)
    (h : (⌊3 * x⌋ % 10).toNat = (⌊3 * y⌋ % 10).toNat)
    (h1 : 1 / 2 ≤ (y - x) ^ 2) (h2 : (y - x) ^ 2 ≤ 1) : False := by
  have hx1 := Int.floor_le (3 * x)
  have hx2 := Int.lt_floor_add_one (3 * x)
  have hy1 := Int.floor_le (3 * y)
  have hy2 := Int.lt_floor_add_one (3 * y)
  have hdvd : (10 : ℤ) ∣ ⌊3 * y⌋ - ⌊3 * x⌋ := by omega
  obtain ⟨t, ht⟩ := hdvd
  have ht' : ((⌊3 * y⌋ : ℤ) : ℝ) = (⌊3 * x⌋ : ℝ) + 10 * (t : ℝ) := by
    have : ⌊3 * y⌋ = ⌊3 * x⌋ + 10 * t := by omega
    rw [this]; push_cast; ring
  rcases lt_trichotomy t 0 with ht0 | ht0 | ht0
  · have htr : (t : ℝ) ≤ -1 := by exact_mod_cast (by omega : t ≤ -1)
    have hlt : 3 < x - y := by linarith
    nlinarith [mul_lt_mul'' hlt hlt (by norm_num) (by norm_num)]
  · subst ht0
    have hlo : 0 < 1 - 3 * (y - x) := by
      rw [Int.cast_zero, mul_zero, add_zero] at ht'
      linarith
    have hhi : 0 < 1 + 3 * (y - x) := by
      rw [Int.cast_zero, mul_zero, add_zero] at ht'
      linarith
    nlinarith [mul_pos hlo hhi]
  · have htr : (1 : ℝ) ≤ t := by exact_mod_cast (by omega : 1 ≤ t)
    have hlt : 3 < y - x := by linarith
    nlinarith [mul_lt_mul'' hlt hlt (by norm_num) (by norm_num)]

set_option linter.unusedVariables false in
theorem erdos_189.variants.square :
    ¬ Erdos189For
      (fun a b c d ↦
        line[ℝ, a, b].direction ⟂ line[ℝ, b, c].direction ∧
        line[ℝ, b, c].direction ⟂ line[ℝ, c, d].direction ∧
        line[ℝ, c, d].direction ⟂ line[ℝ, d, a].direction ∧
        dist a b = dist b c)
      (fun a b c d ↦ dist a b * dist b c) := by
  intro h
  obtain ⟨colour, hcol⟩ := h 10 (by norm_num)
    (fun p => ⟨((Int.floor (3 * p 1)) % 10).toNat, by omega⟩)
  obtain ⟨a, b, c, d, hsub, -, harea, hperp, -, -, hdist⟩ := hcol 1 one_pos
  have ha := hsub (by simp : a ∈ ({a, b, c, d} : Set ℝ²))
  have hb := hsub (by simp : b ∈ ({a, b, c, d} : Set ℝ²))
  have hc := hsub (by simp : c ∈ ({a, b, c, d} : Set ℝ²))
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at ha hb hc
  have hab : (⌊3 * a 1⌋ % 10).toNat = (⌊3 * b 1⌋ % 10).toNat := by
    have := ha.trans hb.symm
    exact congrArg Fin.val this
  have hbc : (⌊3 * b 1⌋ % 10).toNat = (⌊3 * c 1⌋ % 10).toNat := by
    have := hb.trans hc.symm
    exact congrArg Fin.val this
  -- side lengths are both 1
  have hd1 : dist a b = 1 := by
    have h0 := dist_nonneg (x := a) (y := b)
    simp only at harea hdist
    rw [← hdist] at harea
    have hm : (dist a b - 1) * (dist a b + 1) = 0 := by linear_combination harea
    rcases mul_eq_zero.mp hm with h' | h'
    · linarith
    · linarith
  have hd2 : dist b c = 1 := by
    rw [← hdist, hd1]
  -- orthogonality of consecutive sides
  have hinner : inner ℝ (b -ᵥ a) (c -ᵥ b) = 0 := by
    rw [Submodule.isOrtho_iff_inner_eq] at hperp
    apply hperp
    · exact AffineSubspace.vsub_mem_direction (right_mem_affineSpan_pair ℝ a b)
        (left_mem_affineSpan_pair ℝ a b)
    · exact AffineSubspace.vsub_mem_direction (right_mem_affineSpan_pair ℝ b c)
        (left_mem_affineSpan_pair ℝ b c)
  have hs1 := EuclideanSpace.dist_sq_eq a b
  have hs2 := EuclideanSpace.dist_sq_eq b c
  rw [hd1] at hs1
  rw [hd2] at hs2
  simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs] at hs1 hs2
  simp only [vsub_eq_sub, PiLp.inner_apply, Fin.sum_univ_two, PiLp.sub_apply,
    RCLike.inner_apply, conj_trivial] at hinner
  have hu : (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 = 1 := by linear_combination -hs1
  have hv : (c 0 - b 0) ^ 2 + (c 1 - b 1) ^ 2 = 1 := by linear_combination -hs2
  have huv : (b 0 - a 0) * (c 0 - b 0) + (b 1 - a 1) * (c 1 - b 1) = 0 := by
    linear_combination hinner
  have hkey : (b 1 - a 1) ^ 2 + (c 1 - b 1) ^ 2 = 1 := by
    linear_combination
      (-((b 0 - a 0) * (c 0 - b 0) - (b 1 - a 1) * (c 1 - b 1))) * huv
      + (c 0 - b 0) ^ 2 * hu + (1 - (b 1 - a 1) ^ 2) * hv
  have hsq1 := sq_nonneg (b 1 - a 1)
  have hsq2 := sq_nonneg (c 1 - b 1)
  rcases le_total (1 / 2 : ℝ) ((b 1 - a 1) ^ 2) with h12 | h12
  · exact strip_key (a 1) (b 1) hab h12 (by linarith)
  · exact strip_key (b 1) (c 1) hbc (by linarith) (by linarith)

end Erdos189
