module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.Tactic

@[expose] public section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace EuclideanGeometry

def IsLine (L : AffineSubspace ℝ ℝ²) : Prop :=
  Module.finrank ℝ L.direction = 1

end EuclideanGeometry

namespace Erdos211

open EuclideanGeometry Filter

open scoped Classical in
noncomputable def determinedLines (s : Finset ℝ²) : Finset (AffineSubspace ℝ ℝ²) :=
  s.offDiag.image fun p => line[ℝ, p.1, p.2]

/-! ### Line and double-counting helpers -/

private theorem mem_determinedLines {s : Finset ℝ²} {L : AffineSubspace ℝ ℝ²} :
    L ∈ determinedLines s ↔ ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ line[ℝ, a, b] = L := by
  classical
  simp only [determinedLines, Finset.mem_image, Finset.mem_offDiag]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, rfl⟩
    exact ⟨a, ha, b, hb, hab, rfl⟩
  · rintro ⟨a, ha, b, hb, hab, rfl⟩
    exact ⟨(a, b), ⟨ha, hb, hab⟩, rfl⟩

private theorem isLine_pair {a b : ℝ²} (hab : a ≠ b) : IsLine (line[ℝ, a, b]) := by
  unfold IsLine
  rw [direction_affineSpan, vectorSpan_pair]
  exact finrank_span_singleton (vsub_ne_zero.mpr hab)

private theorem line_pair_eq {a b : ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : IsLine L) (ha : a ∈ L) (hb : b ∈ L) (hab : a ≠ b) :
    line[ℝ, a, b] = L := by
  apply (AffineSubspace.eq_iff_direction_eq_of_mem (left_mem_affineSpan_pair ℝ a b) ha).mpr
  apply Submodule.eq_of_le_of_finrank_eq
  · exact AffineSubspace.direction_le (affineSpan_pair_le_of_mem_of_mem ha hb)
  · exact (isLine_pair hab).trans hL.symm

private theorem isLine_of_mem_determinedLines {s : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ determinedLines s) : IsLine L := by
  obtain ⟨a, _, b, _, hab, rfl⟩ := mem_determinedLines.mp hL
  exact isLine_pair hab

open scoped Classical in
private theorem pair_fiber_eq {s : Finset ℝ²} {L : AffineSubspace ℝ ℝ²} (hL : IsLine L) :
    (s.offDiag.filter fun p => line[ℝ, p.1, p.2] = L) =
      (s.filter fun p => p ∈ L).offDiag := by
  classical
  ext p
  simp only [Finset.mem_filter, Finset.mem_offDiag]
  constructor
  · rintro ⟨⟨ha, hb, hab⟩, heq⟩
    exact ⟨⟨ha, heq ▸ left_mem_affineSpan_pair ℝ p.1 p.2⟩,
      ⟨hb, heq ▸ right_mem_affineSpan_pair ℝ p.1 p.2⟩, hab⟩
  · rintro ⟨⟨ha, haL⟩, ⟨hb, hbL⟩, hab⟩
    exact ⟨⟨ha, hb, hab⟩, line_pair_eq hL haL hbL hab⟩

open scoped Classical in
private theorem ordered_pair_count (s : Finset ℝ²) :
    s.card * (s.card - 1) = ∑ L ∈ determinedLines s,
      (s.filter fun p => p ∈ L).card * ((s.filter fun p => p ∈ L).card - 1) := by
  classical
  have h := Finset.card_eq_sum_card_image (fun p : ℝ² × ℝ² => line[ℝ, p.1, p.2]) s.offDiag
  have hoff : s.offDiag.card = s.card * (s.card - 1) := by
    rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, Nat.mul_one]
  rw [hoff] at h
  calc
    s.card * (s.card - 1) = _ := h
    _ = _ := by
      apply Finset.sum_congr rfl
      intro L hL
      rw [pair_fiber_eq (isLine_of_mem_determinedLines hL), Finset.offDiag_card,
        Nat.mul_sub_left_distrib, Nat.mul_one]

/-! ### Sylvester rational cubic curve -/

private noncomputable def sylP (t : ℝ) : ℝ² :=
  !₂[t / (1 + t ^ 2), t ^ 3 / (1 + t ^ 2)]

private lemma sylP_zero (t : ℝ) : sylP t 0 = t / (1 + t ^ 2) := rfl

private lemma sylP_one (t : ℝ) : sylP t 1 = t ^ 3 / (1 + t ^ 2) := rfl

private lemma sylP_injective : Function.Injective sylP := by
  intro t₁ t₂ h
  have hx : t₁ / (1 + t₁ ^ 2) = t₂ / (1 + t₂ ^ 2) := congrArg (fun p : ℝ² => p 0) h
  have hy : t₁ ^ 3 / (1 + t₁ ^ 2) = t₂ ^ 3 / (1 + t₂ ^ 2) := congrArg (fun p : ℝ² => p 1) h
  have hd₁ : (0 : ℝ) < 1 + t₁ ^ 2 := by positivity
  have hd₂ : (0 : ℝ) < 1 + t₂ ^ 2 := by positivity
  by_cases ht₁ : t₁ = 0
  · subst ht₁
    simp only [zero_div] at hx
    have : t₂ = 0 := (div_eq_zero_iff.mp hx.symm).resolve_right hd₂.ne'
    exact this.symm
  · have hxne : t₁ / (1 + t₁ ^ 2) ≠ 0 := div_ne_zero ht₁ hd₁.ne'
    have hsq_mul : t₁ ^ 2 * (t₁ / (1 + t₁ ^ 2)) = t₂ ^ 2 * (t₁ / (1 + t₁ ^ 2)) := by
      calc
        t₁ ^ 2 * (t₁ / (1 + t₁ ^ 2)) = t₁ ^ 3 / (1 + t₁ ^ 2) := by ring
        _ = t₂ ^ 3 / (1 + t₂ ^ 2) := hy
        _ = t₂ ^ 2 * (t₂ / (1 + t₂ ^ 2)) := by ring
        _ = t₂ ^ 2 * (t₁ / (1 + t₁ ^ 2)) := by rw [← hx]
    have hsq : t₁ ^ 2 = t₂ ^ 2 := mul_right_cancel₀ hxne hsq_mul
    rw [hsq] at hx
    exact (div_left_inj' hd₂.ne').mp hx

private lemma mem_line_iff_cross_eq {p₁ p₂ p₃ : ℝ²} (h12 : p₁ ≠ p₂) :
    p₃ ∈ line[ℝ, p₁, p₂] ↔
      (p₂ 0 - p₁ 0) * (p₃ 1 - p₁ 1) = (p₂ 1 - p₁ 1) * (p₃ 0 - p₁ 0) := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨r, hr⟩
    have h0 : r * (p₂ 0 - p₁ 0) + p₁ 0 = p₃ 0 := by
      have := congrArg (fun p : ℝ² => p 0) hr
      simpa [AffineMap.lineMap_apply] using this
    have h1 : r * (p₂ 1 - p₁ 1) + p₁ 1 = p₃ 1 := by
      have := congrArg (fun p : ℝ² => p 1) hr
      simpa [AffineMap.lineMap_apply] using this
    linear_combination (p₂ 1 - p₁ 1) * h0 - (p₂ 0 - p₁ 0) * h1
  · intro hcross
    by_cases hx : p₂ 0 - p₁ 0 ≠ 0
    · refine ⟨(p₃ 0 - p₁ 0) / (p₂ 0 - p₁ 0), ?_⟩
      ext j
      fin_cases j
      · simp only [AffineMap.lineMap_apply, Fin.zero_eta, PiLp.add_apply,
          PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, vadd_eq_add, vsub_eq_sub]
        field_simp [hx]
        ring
      · simp only [AffineMap.lineMap_apply, Fin.mk_one, PiLp.add_apply,
          PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, vadd_eq_add, vsub_eq_sub]
        field_simp [hx]
        linarith
    · have hx : p₂ 0 - p₁ 0 = 0 := not_ne_iff.mp hx
      have hy : p₂ 1 - p₁ 1 ≠ 0 := by
        intro hy0
        apply h12
        ext j
        fin_cases j
        · simp only [Fin.zero_eta]
          linarith
        · simp only [Fin.mk_one]
          linarith
      refine ⟨(p₃ 1 - p₁ 1) / (p₂ 1 - p₁ 1), ?_⟩
      ext j
      fin_cases j
      · simp only [AffineMap.lineMap_apply, Fin.zero_eta, PiLp.add_apply,
          PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, vadd_eq_add, vsub_eq_sub]
        field_simp [hy]
        linarith
      · simp only [AffineMap.lineMap_apply, Fin.mk_one, PiLp.add_apply,
          PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, vadd_eq_add, vsub_eq_sub]
        field_simp [hy]
        ring

private lemma sylP_mem_line_iff {t₁ t₂ t₃ : ℝ}
    (h12 : t₁ ≠ t₂) (h13 : t₁ ≠ t₃) (h23 : t₂ ≠ t₃) :
    sylP t₃ ∈ line[ℝ, sylP t₁, sylP t₂] ↔ t₁ + t₂ + t₃ = t₁ * t₂ * t₃ := by
  rw [mem_line_iff_cross_eq (sylP_injective.ne h12)]
  have hd₁ : (0 : ℝ) < 1 + t₁ ^ 2 := by positivity
  have hd₂ : (0 : ℝ) < 1 + t₂ ^ 2 := by positivity
  have hd₃ : (0 : ℝ) < 1 + t₃ ^ 2 := by positivity
  have hid :
      (1 + t₁ ^ 2) * (1 + t₂ ^ 2) * (1 + t₃ ^ 2) *
        ((sylP t₂ 0 - sylP t₁ 0) * (sylP t₃ 1 - sylP t₁ 1) -
          (sylP t₂ 1 - sylP t₁ 1) * (sylP t₃ 0 - sylP t₁ 0)) =
      (t₂ - t₁) * (t₃ - t₁) * (t₃ - t₂) * (t₁ + t₂ + t₃ - t₁ * t₂ * t₃) := by
    simp only [sylP_zero, sylP_one]
    field_simp [hd₁.ne', hd₂.ne', hd₃.ne']
    ring
  have hprod_ne : (1 + t₁ ^ 2) * (1 + t₂ ^ 2) * (1 + t₃ ^ 2) ≠ 0 := by positivity
  have hdiff_ne : (t₂ - t₁) * (t₃ - t₁) * (t₃ - t₂) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h12.symm) (sub_ne_zero.mpr h13.symm))
      (sub_ne_zero.mpr h23.symm)
  constructor
  · intro h
    have h0 : (t₂ - t₁) * (t₃ - t₁) * (t₃ - t₂) * (t₁ + t₂ + t₃ - t₁ * t₂ * t₃) = 0 := by
      rw [← hid, h, sub_self, mul_zero]
    have h1 : t₁ + t₂ + t₃ - t₁ * t₂ * t₃ = 0 :=
      (mul_eq_zero.mp h0).resolve_left hdiff_ne
    linarith
  · intro h
    have h0 : (1 + t₁ ^ 2) * (1 + t₂ ^ 2) * (1 + t₃ ^ 2) *
        ((sylP t₂ 0 - sylP t₁ 0) * (sylP t₃ 1 - sylP t₁ 1) -
          (sylP t₂ 1 - sylP t₁ 1) * (sylP t₃ 0 - sylP t₁ 0)) = 0 := by
      rw [hid, sub_eq_zero.mpr h, mul_zero]
    have h1 := (mul_eq_zero.mp h0).resolve_left hprod_ne
    linarith

open scoped Classical in
private lemma card_filter_le_three_of_subset_range_sylP {S : Finset ℝ²}
    (hS : ∀ p ∈ S, ∃ t : ℝ, sylP t = p) {L : AffineSubspace ℝ ℝ²} (hL : IsLine L) :
    (S.filter fun p => p ∈ L).card ≤ 3 := by
  classical
  by_contra hgt
  set T := S.filter fun p => p ∈ L
  have hT4 : 4 ≤ T.card := Nat.lt_of_not_le hgt
  obtain ⟨p₁, hp₁⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  have hcard1 : (T.erase p₁).card = T.card - 1 := Finset.card_erase_of_mem hp₁
  obtain ⟨p₂, hp₂'⟩ := Finset.card_pos.mp (by omega : 0 < (T.erase p₁).card)
  have hp₂ : p₂ ∈ T := Finset.mem_of_mem_erase hp₂'
  have h21 : p₂ ≠ p₁ := Finset.ne_of_mem_erase hp₂'
  have hcard2 : ((T.erase p₁).erase p₂).card = T.card - 2 := by
    rw [Finset.card_erase_of_mem hp₂', hcard1]
    omega
  obtain ⟨p₃, hp₃'⟩ := Finset.card_pos.mp (by omega : 0 < ((T.erase p₁).erase p₂).card)
  have h32 : p₃ ≠ p₂ := Finset.ne_of_mem_erase hp₃'
  have hp₃'' : p₃ ∈ T.erase p₁ := Finset.mem_of_mem_erase hp₃'
  have h31 : p₃ ≠ p₁ := Finset.ne_of_mem_erase hp₃''
  have hp₃ : p₃ ∈ T := Finset.mem_of_mem_erase hp₃''
  have hcard3 : (((T.erase p₁).erase p₂).erase p₃).card = T.card - 3 := by
    rw [Finset.card_erase_of_mem hp₃', hcard2]
    omega
  obtain ⟨p₄, hp₄'⟩ := Finset.card_pos.mp (by omega : 0 < (((T.erase p₁).erase p₂).erase p₃).card)
  have h43 : p₄ ≠ p₃ := Finset.ne_of_mem_erase hp₄'
  have hp₄'' : p₄ ∈ (T.erase p₁).erase p₂ := Finset.mem_of_mem_erase hp₄'
  have h42 : p₄ ≠ p₂ := Finset.ne_of_mem_erase hp₄''
  have hp₄''' : p₄ ∈ T.erase p₁ := Finset.mem_of_mem_erase hp₄''
  have h41 : p₄ ≠ p₁ := Finset.ne_of_mem_erase hp₄'''
  have hp₄ : p₄ ∈ T := Finset.mem_of_mem_erase hp₄'''
  obtain ⟨hp₁S, hp₁L⟩ := Finset.mem_filter.mp hp₁
  obtain ⟨hp₂S, hp₂L⟩ := Finset.mem_filter.mp hp₂
  obtain ⟨hp₃S, hp₃L⟩ := Finset.mem_filter.mp hp₃
  obtain ⟨hp₄S, hp₄L⟩ := Finset.mem_filter.mp hp₄
  have hLeq : line[ℝ, p₁, p₂] = L := line_pair_eq hL hp₁L hp₂L h21.symm
  obtain ⟨t₁, rfl⟩ := hS p₁ hp₁S
  obtain ⟨t₂, rfl⟩ := hS p₂ hp₂S
  obtain ⟨t₃, rfl⟩ := hS p₃ hp₃S
  obtain ⟨t₄, rfl⟩ := hS p₄ hp₄S
  have ht12 : t₁ ≠ t₂ := fun h => h21.symm (congrArg sylP h)
  have ht13 : t₁ ≠ t₃ := fun h => h31.symm (congrArg sylP h)
  have ht23 : t₂ ≠ t₃ := fun h => h32.symm (congrArg sylP h)
  have ht14 : t₁ ≠ t₄ := fun h => h41.symm (congrArg sylP h)
  have ht24 : t₂ ≠ t₄ := fun h => h42.symm (congrArg sylP h)
  have ht34 : t₃ ≠ t₄ := fun h => h43.symm (congrArg sylP h)
  have h3 : t₁ + t₂ + t₃ = t₁ * t₂ * t₃ :=
    (sylP_mem_line_iff ht12 ht13 ht23).mp (hLeq.symm ▸ hp₃L)
  have h4 : t₁ + t₂ + t₄ = t₁ * t₂ * t₄ :=
    (sylP_mem_line_iff ht12 ht14 ht24).mp (hLeq.symm ▸ hp₄L)
  have hdiff : (t₃ - t₄) * (1 - t₁ * t₂) = 0 := by linear_combination h3 - h4
  have hprod : 1 - t₁ * t₂ = 0 := (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr ht34)
  have hsum : t₁ + t₂ = 0 := by linear_combination h3 - t₃ * hprod
  have hpos : (0 : ℝ) < t₁ ^ 2 + 1 := by positivity
  have hzero : t₁ ^ 2 + 1 = 0 := by linear_combination t₁ * hsum + hprod
  linarith

/-! ### Trigonometric construction on the Sylvester cubic -/

private def rad (i : ℕ) : ℕ := i + 1

private def numPts (i : ℕ) : ℕ := 2 * rad i + 1

private def idxSet (i : ℕ) : Finset ℤ := Finset.Icc (-(rad i : ℤ)) (rad i : ℤ)

private noncomputable def ang (i : ℕ) (k : ℤ) : ℝ :=
  (k : ℝ) * Real.pi / (numPts i : ℝ)

private noncomputable def param (i : ℕ) (k : ℤ) : ℝ :=
  Real.tan (ang i k)

private noncomputable def pt (i : ℕ) (k : ℤ) : ℝ² :=
  sylP (param i k)

private noncomputable def cfg (i : ℕ) : Finset ℝ² :=
  (idxSet i).image (pt i)

private lemma idxSet_card (i : ℕ) : (idxSet i).card = numPts i := by
  simp only [idxSet, Int.card_Icc, numPts]
  omega

private lemma numPts_pos (i : ℕ) : 0 < numPts i := by
  unfold numPts rad
  omega

private lemma ang_mem_Ioo {i : ℕ} {k : ℤ} (hk : k ∈ idxSet i) :
    ang i k ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  rw [idxSet, Finset.mem_Icc] at hk
  have hm : (0 : ℝ) < (numPts i : ℝ) := by exact_mod_cast numPts_pos i
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hk_le : (2 * k : ℝ) < (numPts i : ℝ) := by
    have : 2 * k < (numPts i : ℤ) := by unfold numPts; omega
    exact_mod_cast this
  have hk_ge : -(numPts i : ℝ) < (2 * k : ℝ) := by
    have : -(numPts i : ℤ) < 2 * k := by unfold numPts; omega
    exact_mod_cast this
  unfold ang
  constructor
  · rw [lt_div_iff₀ hm]
    nlinarith
  · rw [div_lt_iff₀ hm]
    nlinarith

private lemma pt_injOn (i : ℕ) : Set.InjOn (pt i) (idxSet i : Set ℤ) := by
  intro a ha b hb hab
  have hparam : param i a = param i b := sylP_injective hab
  have hang : ang i a = ang i b :=
    Real.strictMonoOn_tan.injOn (ang_mem_Ioo ha) (ang_mem_Ioo hb) hparam
  have hm : (numPts i : ℝ) ≠ 0 := by exact_mod_cast (numPts_pos i).ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  unfold ang at hang
  have hmul : (a : ℝ) * Real.pi = (b : ℝ) * Real.pi := (div_left_inj' hm).mp hang
  have hcast : (a : ℝ) = (b : ℝ) := mul_right_cancel₀ hpi hmul
  exact_mod_cast hcast

private lemma cfg_card (i : ℕ) : (cfg i).card = numPts i := by
  rw [cfg, Finset.card_image_of_injOn (pt_injOn i), idxSet_card]

private lemma param_triple_eq {i : ℕ} {a b c : ℤ}
    (ha : a ∈ idxSet i) (hb : b ∈ idxSet i) (hc : c ∈ idxSet i)
    (hdvd : (numPts i : ℤ) ∣ a + b + c) :
    param i a + param i b + param i c = param i a * param i b * param i c := by
  have hca : Real.cos (ang i a) ≠ 0 := (Real.cos_pos_of_mem_Ioo (ang_mem_Ioo ha)).ne'
  have hcb : Real.cos (ang i b) ≠ 0 := (Real.cos_pos_of_mem_Ioo (ang_mem_Ioo hb)).ne'
  have hcc : Real.cos (ang i c) ≠ 0 := (Real.cos_pos_of_mem_Ioo (ang_mem_Ioo hc)).ne'
  obtain ⟨q, hq⟩ := hdvd
  have hsum_ang : ang i a + ang i b + ang i c = (q : ℝ) * Real.pi := by
    have hm : (numPts i : ℝ) ≠ 0 := by exact_mod_cast (numPts_pos i).ne'
    have hq' : (a : ℝ) + (b : ℝ) + (c : ℝ) = (numPts i : ℝ) * (q : ℝ) := by exact_mod_cast hq
    unfold ang
    field_simp [hm]
    linarith [hq']
  have hsin : Real.sin (ang i a + ang i b + ang i c) = 0 := by
    rw [hsum_ang]
    exact Real.sin_int_mul_pi q
  have htan :
      param i a + param i b + param i c - param i a * param i b * param i c =
        Real.sin (ang i a + ang i b + ang i c) /
          (Real.cos (ang i a) * Real.cos (ang i b) * Real.cos (ang i c)) := by
    unfold param
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
    rw [Real.sin_add, Real.sin_add, Real.cos_add]
    field_simp [hca, hcb, hcc]
    ring
  rw [hsin, zero_div] at htan
  linarith

private def thirdIdx (i : ℕ) (a b : ℤ) : ℤ :=
  if a + b > (rad i : ℤ) then -(a + b) + (numPts i : ℤ)
  else if a + b < -(rad i : ℤ) then -(a + b) - (numPts i : ℤ)
  else -(a + b)

private lemma thirdIdx_mem {i : ℕ} {a b : ℤ} (ha : a ∈ idxSet i) (hb : b ∈ idxSet i) :
    thirdIdx i a b ∈ idxSet i := by
  rw [idxSet, Finset.mem_Icc] at ha hb ⊢
  unfold thirdIdx numPts
  split_ifs <;> omega

private lemma thirdIdx_dvd (i : ℕ) (a b : ℤ) :
    (numPts i : ℤ) ∣ a + b + thirdIdx i a b := by
  unfold thirdIdx
  split_ifs
  · refine ⟨1, ?_⟩
    ring
  · refine ⟨-1, ?_⟩
    ring
  · refine ⟨0, ?_⟩
    ring

private lemma eq_of_dvd_sub_mem_idxSet {i : ℕ} {x y : ℤ}
    (hx : x ∈ idxSet i) (hy : y ∈ idxSet i) (hdvd : (numPts i : ℤ) ∣ x - y) :
    x = y := by
  rw [idxSet, Finset.mem_Icc] at hx hy
  obtain ⟨q, hq⟩ := hdvd
  have hm : (numPts i : ℤ) = 2 * (rad i : ℤ) + 1 := by unfold numPts; omega
  have hq0 : q = 0 := by nlinarith
  rw [hq0, mul_zero] at hq
  omega

open scoped Classical in
private noncomputable def threeLines (i : ℕ) : Finset (AffineSubspace ℝ ℝ²) :=
  (determinedLines (cfg i)).filter fun L => ((cfg i).filter fun p => p ∈ L).card = 3

private lemma upper_bound_threeLines (i : ℕ) :
    6 * (threeLines i).card ≤ numPts i * (numPts i - 1) := by
  classical
  have h1 : 6 * (threeLines i).card =
      ∑ L ∈ threeLines i,
        ((cfg i).filter fun p => p ∈ L).card * (((cfg i).filter fun p => p ∈ L).card - 1) := by
    calc
      6 * (threeLines i).card = ∑ _L ∈ threeLines i, 6 := by simp [Nat.mul_comm]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro L hL
        have hc : ((cfg i).filter fun p => p ∈ L).card = 3 := (Finset.mem_filter.mp hL).2
        simp [hc]
  have h2 : ∑ L ∈ threeLines i,
        ((cfg i).filter fun p => p ∈ L).card * (((cfg i).filter fun p => p ∈ L).card - 1) ≤
      ∑ L ∈ determinedLines (cfg i),
        ((cfg i).filter fun p => p ∈ L).card * (((cfg i).filter fun p => p ∈ L).card - 1) :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have h3 := ordered_pair_count (cfg i)
  rw [cfg_card] at h3
  omega

private lemma line_mem_threeLines_of_triple {i : ℕ} {a b : ℤ}
    (ha : a ∈ idxSet i) (hb : b ∈ idxSet i)
    (hab : a ≠ b) (hac : a ≠ thirdIdx i a b) (hbc : b ≠ thirdIdx i a b) :
    line[ℝ, pt i a, pt i b] ∈ threeLines i := by
  classical
  set c := thirdIdx i a b
  have hc : c ∈ idxSet i := thirdIdx_mem ha hb
  have hpa : pt i a ∈ cfg i := Finset.mem_image_of_mem _ ha
  have hpb : pt i b ∈ cfg i := Finset.mem_image_of_mem _ hb
  have hpc : pt i c ∈ cfg i := Finset.mem_image_of_mem _ hc
  have hne_ab : pt i a ≠ pt i b := fun h => hab (pt_injOn i ha hb h)
  have hne_ac : pt i a ≠ pt i c := fun h => hac (pt_injOn i ha hc h)
  have hne_bc : pt i b ≠ pt i c := fun h => hbc (pt_injOn i hb hc h)
  have hdet : line[ℝ, pt i a, pt i b] ∈ determinedLines (cfg i) :=
    mem_determinedLines.mpr ⟨pt i a, hpa, pt i b, hpb, hne_ab, rfl⟩
  have hpc_mem : pt i c ∈ line[ℝ, pt i a, pt i b] := by
    have hta_tb : param i a ≠ param i b := fun h => hne_ab (congrArg sylP h)
    have hta_tc : param i a ≠ param i c := fun h => hne_ac (congrArg sylP h)
    have htb_tc : param i b ≠ param i c := fun h => hne_bc (congrArg sylP h)
    exact (sylP_mem_line_iff hta_tb hta_tc htb_tc).mpr
      (param_triple_eq ha hb hc (thirdIdx_dvd i a b))
  have hsub : ({pt i a, pt i b, pt i c} : Finset ℝ²) ⊆
      (cfg i).filter (fun p => p ∈ line[ℝ, pt i a, pt i b]) := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨hpa, left_mem_affineSpan_pair ℝ _ _⟩
    · exact Finset.mem_filter.mpr ⟨hpb, right_mem_affineSpan_pair ℝ _ _⟩
    · exact Finset.mem_filter.mpr ⟨hpc, hpc_mem⟩
  have hge3 : 3 ≤ ((cfg i).filter (fun p => p ∈ line[ℝ, pt i a, pt i b])).card := by
    have h3 : ({pt i a, pt i b, pt i c} : Finset ℝ²).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hne_bc]
      · simp [hne_ab, hne_ac]
    exact h3 ▸ Finset.card_le_card hsub
  have hle3 : ((cfg i).filter (fun p => p ∈ line[ℝ, pt i a, pt i b])).card ≤ 3 :=
    card_filter_le_three_of_subset_range_sylP
      (fun p hp => by
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hp
        exact ⟨param i k, rfl⟩)
      (isLine_pair hne_ab)
  exact Finset.mem_filter.mpr ⟨hdet, Nat.le_antisymm hle3 hge3⟩

private lemma lower_bound_threeLines (i : ℕ) :
    numPts i * numPts i ≤ 6 * (threeLines i).card + 3 * numPts i := by
  classical
  set P2 := idxSet i ×ˢ idxSet i
  set Good := P2.filter fun p => p.1 ≠ p.2 ∧ p.1 ≠ thirdIdx i p.1 p.2 ∧ p.2 ≠ thirdIdx i p.1 p.2
  set Bad1 := P2.filter fun p => p.1 = p.2
  set Bad2 := P2.filter fun p => p.1 = thirdIdx i p.1 p.2
  set Bad3 := P2.filter fun p => p.2 = thirdIdx i p.1 p.2
  have hcov : P2 ⊆ Good ∪ Bad1 ∪ Bad2 ∪ Bad3 := by
    intro p hp
    simp only [Finset.mem_union, Finset.mem_filter, Good, Bad1, Bad2, Bad3]
    by_cases h1 : p.1 = p.2
    · exact Or.inl (Or.inl (Or.inr ⟨hp, h1⟩))
    · by_cases h2 : p.1 = thirdIdx i p.1 p.2
      · exact Or.inl (Or.inr ⟨hp, h2⟩)
      · by_cases h3 : p.2 = thirdIdx i p.1 p.2
        · exact Or.inr ⟨hp, h3⟩
        · exact Or.inl (Or.inl (Or.inl ⟨hp, h1, h2, h3⟩))
  have hcard_P2 : P2.card = numPts i * numPts i := by
    rw [Finset.card_product, idxSet_card]
  have hcard_cov : numPts i * numPts i ≤ Good.card + Bad1.card + Bad2.card + Bad3.card := by
    rw [← hcard_P2]
    calc
      P2.card ≤ (Good ∪ Bad1 ∪ Bad2 ∪ Bad3).card := Finset.card_le_card hcov
      _ ≤ (Good ∪ Bad1 ∪ Bad2).card + Bad3.card := Finset.card_union_le _ _
      _ ≤ (Good ∪ Bad1).card + Bad2.card + Bad3.card := by
        have := Finset.card_union_le (Good ∪ Bad1) Bad2; omega
      _ ≤ Good.card + Bad1.card + Bad2.card + Bad3.card := by
        have := Finset.card_union_le Good Bad1; omega
  have hBad1 : Bad1.card ≤ numPts i := by
    rw [← idxSet_card i]
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro p hp
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    · intro p hp q hq hf
      have hp1 : p.1 = p.2 := (Finset.mem_filter.mp hp).2
      have hq1 : q.1 = q.2 := (Finset.mem_filter.mp hq).2
      exact Prod.ext hf (by omega)
  have hBad2 : Bad2.card ≤ numPts i := by
    rw [← idxSet_card i]
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro p hp
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    · intro p hp q hq hf
      have hpP := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      have hqP := Finset.mem_product.mp (Finset.mem_filter.mp hq).1
      have hp2 : p.1 = thirdIdx i p.1 p.2 := (Finset.mem_filter.mp hp).2
      have hq2 : q.1 = thirdIdx i q.1 q.2 := (Finset.mem_filter.mp hq).2
      have hd1 : (numPts i : ℤ) ∣ p.1 + p.2 + p.1 := by
        simpa [← hp2] using thirdIdx_dvd i p.1 p.2
      have hd2 : (numPts i : ℤ) ∣ q.1 + q.2 + q.1 := by
        simpa [← hq2] using thirdIdx_dvd i q.1 q.2
      have hdsub : (numPts i : ℤ) ∣ p.2 - q.2 := by
        have hsub := dvd_sub hd1 hd2
        have heq : (p.1 + p.2 + p.1) - (q.1 + q.2 + q.1) = p.2 - q.2 := by
          have : p.1 = q.1 := hf
          omega
        rwa [heq] at hsub
      exact Prod.ext hf (eq_of_dvd_sub_mem_idxSet hpP.2 hqP.2 hdsub)
  have hBad3 : Bad3.card ≤ numPts i := by
    rw [← idxSet_card i]
    apply Finset.card_le_card_of_injOn Prod.snd
    · intro p hp
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
    · intro p hp q hq hs
      have hpP := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      have hqP := Finset.mem_product.mp (Finset.mem_filter.mp hq).1
      have hp3 : p.2 = thirdIdx i p.1 p.2 := (Finset.mem_filter.mp hp).2
      have hq3 : q.2 = thirdIdx i q.1 q.2 := (Finset.mem_filter.mp hq).2
      have hd1 : (numPts i : ℤ) ∣ p.1 + p.2 + p.2 := by
        simpa [← hp3] using thirdIdx_dvd i p.1 p.2
      have hd2 : (numPts i : ℤ) ∣ q.1 + q.2 + q.2 := by
        simpa [← hq3] using thirdIdx_dvd i q.1 q.2
      have hdsub : (numPts i : ℤ) ∣ p.1 - q.1 := by
        have hsub := dvd_sub hd1 hd2
        have heq : (p.1 + p.2 + p.2) - (q.1 + q.2 + q.2) = p.1 - q.1 := by
          have : p.2 = q.2 := hs
          omega
        rwa [heq] at hsub
      exact Prod.ext (eq_of_dvd_sub_mem_idxSet hpP.1 hqP.1 hdsub) hs
  have hGood_le : Good.card ≤ 6 * (threeLines i).card := by
    let f : ℤ × ℤ → AffineSubspace ℝ ℝ² := fun p => line[ℝ, pt i p.1, pt i p.2]
    have hmaps : ∀ p ∈ Good, f p ∈ threeLines i := by
      intro p hp
      obtain ⟨hpP, h12, h13, h23⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpP
      exact line_mem_threeLines_of_triple hp1 hp2 h12 h13 h23
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    calc
      ∑ L ∈ threeLines i, (Good.filter fun p => f p = L).card
          ≤ ∑ _L ∈ threeLines i, 6 := by
            apply Finset.sum_le_sum
            intro L hL
            have hLcard : ((cfg i).filter fun q => q ∈ L).card = 3 :=
              (Finset.mem_filter.mp hL).2
            have hoff_card : (((cfg i).filter fun q => q ∈ L).offDiag).card = 6 := by
              rw [Finset.offDiag_card, hLcard]
            rw [← hoff_card]
            apply Finset.card_le_card_of_injOn (fun p : ℤ × ℤ => (pt i p.1, pt i p.2))
            · intro p hp
              obtain ⟨hpG, hfp⟩ := Finset.mem_filter.mp hp
              obtain ⟨hpP, h12, _, _⟩ := Finset.mem_filter.mp hpG
              obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpP
              simp only [Finset.mem_coe, Finset.mem_offDiag, Finset.mem_filter]
              refine ⟨⟨Finset.mem_image_of_mem _ hp1, hfp ▸ left_mem_affineSpan_pair ℝ _ _⟩,
                ⟨Finset.mem_image_of_mem _ hp2, hfp ▸ right_mem_affineSpan_pair ℝ _ _⟩,
                fun h => h12 (pt_injOn i hp1 hp2 h)⟩
            · intro p hp q hq heq
              have hpP := Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
              have hqP := Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
              have h1 := congrArg Prod.fst heq
              have h2 := congrArg Prod.snd heq
              exact Prod.ext (pt_injOn i hpP.1 hqP.1 h1) (pt_injOn i hpP.2 hqP.2 h2)
      _ = 6 * (threeLines i).card := by simp [Nat.mul_comm]
  omega

open scoped Classical in
theorem erdos_211.variants.sharpness :
  ∃ s : ℕ → Finset ℝ²,
    Tendsto (fun i => (s i).card) atTop atTop ∧
    (∀ (i : ℕ) (L : AffineSubspace ℝ ℝ²), IsLine L →
      ((s i).filter fun p => p ∈ L).card ≤ 3) ∧
    Tendsto (fun i =>
      (((determinedLines (s i)).filter fun L => ((s i).filter fun p => p ∈ L).card = 3).card : ℝ) /
        ((s i).card : ℝ) ^ 2) atTop (nhds (1 / 6 : ℝ)) := by
  refine ⟨cfg, ?_, ?_, ?_⟩
  · rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨b, fun i hi => ?_⟩
    rw [cfg_card]
    unfold numPts rad
    omega
  · intro i L hL
    exact card_filter_le_three_of_subset_range_sylP
      (fun p hp => by
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hp
        exact ⟨param i k, rfl⟩)
      hL
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun i hi => ?_⟩
    have hm_pos : (0 : ℝ) < (numPts i : ℝ) := by exact_mod_cast numPts_pos i
    have hm_sq : (0 : ℝ) < (numPts i : ℝ) ^ 2 := by positivity
    have hcard : ((cfg i).card : ℝ) = (numPts i : ℝ) := by exact_mod_cast cfg_card i
    have hup_nat : 6 * (threeLines i).card ≤ numPts i * numPts i :=
      (upper_bound_threeLines i).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    have hup_real : 6 * ((threeLines i).card : ℝ) ≤ (numPts i : ℝ) ^ 2 := by
      have : (6 * (threeLines i).card : ℝ) ≤ (numPts i * numPts i : ℝ) := by
        exact_mod_cast hup_nat
      linarith
    have hlo_real : (numPts i : ℝ) ^ 2 ≤
        6 * ((threeLines i).card : ℝ) + 3 * (numPts i : ℝ) := by
      have : (numPts i * numPts i : ℝ) ≤
          (6 * (threeLines i).card + 3 * numPts i : ℝ) := by
        exact_mod_cast lower_bound_threeLines i
      linarith
    have hle : ((threeLines i).card : ℝ) / (numPts i : ℝ) ^ 2 ≤ 1 / 6 := by
      rw [div_le_div_iff₀ hm_sq (by norm_num : (0 : ℝ) < 6)]
      linarith
    have hge : 1 / 6 - 1 / (2 * (numPts i : ℝ)) ≤
        ((threeLines i).card : ℝ) / (numPts i : ℝ) ^ 2 := by
      have h6m2 : (0 : ℝ) < 6 * (numPts i : ℝ) ^ 2 := by positivity
      have hmul : (1 / 6 - 1 / (2 * (numPts i : ℝ))) * (6 * (numPts i : ℝ) ^ 2) ≤
          (((threeLines i).card : ℝ) / (numPts i : ℝ) ^ 2) * (6 * (numPts i : ℝ) ^ 2) := by
        have hlhs : (1 / 6 - 1 / (2 * (numPts i : ℝ))) * (6 * (numPts i : ℝ) ^ 2) =
            (numPts i : ℝ) ^ 2 - 3 * (numPts i : ℝ) := by
          field_simp [hm_pos.ne']
          ring
        have hrhs : (((threeLines i).card : ℝ) / (numPts i : ℝ) ^ 2) *
            (6 * (numPts i : ℝ) ^ 2) = 6 * ((threeLines i).card : ℝ) := by
          field_simp [hm_pos.ne']
        linarith
      exact le_of_mul_le_mul_right hmul h6m2
    have hdist : dist (((threeLines i).card : ℝ) / (numPts i : ℝ) ^ 2) (1 / 6 : ℝ) ≤
        1 / (2 * (numPts i : ℝ)) := by
      rw [Real.dist_eq, abs_of_nonpos (by linarith)]
      linarith
    have hsmall : 1 / (2 * (numPts i : ℝ)) < ε := by
      have hNm : (N : ℝ) < 2 * (numPts i : ℝ) := by
        have : N < 2 * numPts i := by unfold numPts rad; omega
        exact_mod_cast this
      have h1 : 1 / ε < 2 * (numPts i : ℝ) := lt_trans hN hNm
      have h2 : 1 < 2 * (numPts i : ℝ) * ε := (div_lt_iff₀ hε).mp h1
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (numPts i : ℝ))]
      linarith
    have hgoal : dist (((threeLines i).card : ℝ) / ((cfg i).card : ℝ) ^ 2) (1 / 6 : ℝ) < ε := by
      rw [hcard]
      exact lt_of_le_of_lt hdist hsmall
    simpa [threeLines] using hgoal

end Erdos211
