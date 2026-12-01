module

public import FormalConjecturesProofs.AsymptoticsDefs
public import FormalConjecturesProofs.Geometry2dDefs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.TwoDim
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

open Asymptotics Filter Topology
open scoped EuclideanGeometry

namespace Erdos507

noncomputable def minTriangleArea (S : Finset ℝ²) : ℝ :=
  sInf {abs (EuclideanGeometry.triangle_area (p 0) (p 1) (p 2)) |
    (p : Fin 3 → ℝ²) (_ : Function.Injective p) (_ : ∀ i, p i ∈ S)}

noncomputable def α (n : ℕ) : ℝ :=
  sSup (minTriangleArea '' { S : Finset ℝ² |
    S.card = n ∧ ↑S ⊆ Metric.closedBall (0 : ℝ²) 1 ∧ ¬ Collinear ℝ (S : Set ℝ²) })

private lemma triangle_area_eq (a b c : ℝ²) :
    EuclideanGeometry.triangle_area a b c =
      ((a 0 - c 0) * (b 1 - c 1) - (b 0 - c 0) * (a 1 - c 1)) / 2 := by
  unfold EuclideanGeometry.triangle_area
  rw [Orientation.areaForm_to_volumeForm]
  have h : (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation =
      Module.Oriented.positiveOrientation := rfl
  rw [Module.Oriented.positiveOrientation.volumeForm_robust (EuclideanSpace.basisFun (Fin 2) ℝ) h]
  rw [Module.Basis.det_apply, Matrix.det_fin_two]
  simp [Module.Basis.toMatrix_apply, EuclideanSpace.basisFun_toBasis]

private lemma abs_coord_le_one_of_mem_closedBall {u : ℝ²}
    (hu : u ∈ Metric.closedBall (0 : ℝ²) 1) (i : Fin 2) : |u i| ≤ 1 := by
  rw [Metric.mem_closedBall, dist_zero_right] at hu
  calc |u i| = ‖u i‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖u‖ := PiLp.norm_apply_le u i
    _ ≤ 1 := hu

private lemma minTriangleArea_nonneg (S : Finset ℝ²) : 0 ≤ minTriangleArea S := by
  unfold minTriangleArea
  refine Real.sInf_nonneg ?_
  rintro _ ⟨_, _, _, rfl⟩
  exact abs_nonneg _

private lemma alpha_nonneg (n : ℕ) : 0 ≤ α n := by
  unfold α
  refine Real.sSup_nonneg ?_
  rintro _ ⟨S, _, rfl⟩
  exact minTriangleArea_nonneg S

private lemma sum_range_sub_add_two (g : ℕ → ℝ) (m : ℕ) :
    ∑ i ∈ Finset.range m, (g (i + 2) - g i) = (g (m + 1) + g m) - (g 1 + g 0) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private lemma minTriangleArea_le_of_card {n : ℕ} (hn : 3 ≤ n) {S : Finset ℝ²}
    (hcard : S.card = n) (hball : (S : Set ℝ²) ⊆ Metric.closedBall (0 : ℝ²) 1) :
    minTriangleArea S ≤ 8 / ((n : ℝ) - 2) := by
  have hcardS : Fintype.card S = n := by simpa using hcard
  let e : Fin n ≃ S := (Fintype.equivFinOfCardEq hcardS).symm
  let f₀ : Fin n → ℝ² := fun i => (e i).1
  let σ : Equiv.Perm (Fin n) := Tuple.sort (fun i => (f₀ i) 0)
  let f : Fin n → ℝ² := f₀ ∘ σ
  have hf_inj : Function.Injective f := (Subtype.val_injective.comp e.injective).comp σ.injective
  have hf_mem : ∀ i, f i ∈ S := fun i => (e (σ i)).2
  have hf_mono : Monotone (fun i => (f i) 0) := Tuple.monotone_sort (fun i => (f₀ i) 0)
  have hf_coord : ∀ (i : Fin n) (j : Fin 2), |(f i) j| ≤ 1 :=
    fun i j => abs_coord_le_one_of_mem_closedBall (hball (hf_mem i)) j
  let g : ℕ → ℝ := fun k => if hk : k < n then (f ⟨k, hk⟩) 0 else 0
  have hg_bounds : ∀ k (hk : k < n), -1 ≤ g k ∧ g k ≤ 1 := by
    intro k hk
    simpa [g, hk] using abs_le.mp (hf_coord ⟨k, hk⟩ 0)
  have hsum : ∑ i ∈ Finset.range (n - 2), (g (i + 2) - g i) ≤ 4 := by
    rw [sum_range_sub_add_two]
    have h1 := hg_bounds (n - 2 + 1) (by omega)
    have h2 := hg_bounds (n - 2) (by omega)
    have h3 := hg_bounds 1 (by omega)
    have h4 := hg_bounds 0 (by omega)
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hex : ∃ i ∈ Finset.range (n - 2), g (i + 2) - g i ≤ 4 / ((n : ℝ) - 2) := by
    by_contra! h
    have hne : (Finset.range (n - 2)).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
    have hlt := Finset.sum_lt_sum_of_nonempty hne h
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlt
    have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := Nat.cast_sub (by omega)
    rw [hcast, mul_div_cancel₀ _ hn_pos.ne'] at hlt
    linarith
  obtain ⟨i, hi, hgap⟩ := hex
  rw [Finset.mem_range] at hi
  let a : ℝ² := f ⟨i, by omega⟩
  let b : ℝ² := f ⟨i + 1, by omega⟩
  let c : ℝ² := f ⟨i + 2, by omega⟩
  have hgap_ca : c 0 - a 0 ≤ 4 / ((n : ℝ) - 2) := by
    simpa [g, a, c, show i + 2 < n by omega, show i < n by omega] using hgap
  have hab0 : a 0 ≤ b 0 := hf_mono (show (⟨i, by omega⟩ : Fin n) ≤ ⟨i + 1, by omega⟩ by
    exact Fin.mk_le_mk.mpr (by omega))
  have hbc0 : b 0 ≤ c 0 := hf_mono (show (⟨i + 1, by omega⟩ : Fin n) ≤ ⟨i + 2, by omega⟩ by
    exact Fin.mk_le_mk.mpr (by omega))
  have ha1 : |a 1| ≤ 1 := hf_coord ⟨i, by omega⟩ 1
  have hb1 : |b 1| ≤ 1 := hf_coord ⟨i + 1, by omega⟩ 1
  have hc1 : |c 1| ≤ 1 := hf_coord ⟨i + 2, by omega⟩ 1
  have hac0 : |a 0 - c 0| ≤ 4 / ((n : ℝ) - 2) := by
    rw [abs_le]
    constructor <;> linarith
  have hbc0_abs : |b 0 - c 0| ≤ 4 / ((n : ℝ) - 2) := by
    rw [abs_le]
    constructor <;> linarith
  have hbc1 : |b 1 - c 1| ≤ 2 := by
    calc |b 1 - c 1| ≤ |b 1| + |c 1| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add hb1 hc1
      _ = 2 := by norm_num
  have hac1 : |a 1 - c 1| ≤ 2 := by
    calc |a 1 - c 1| ≤ |a 1| + |c 1| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add ha1 hc1
      _ = 2 := by norm_num
  have harea : |EuclideanGeometry.triangle_area a b c| ≤ 8 / ((n : ℝ) - 2) := by
    rw [triangle_area_eq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc |(a 0 - c 0) * (b 1 - c 1) - (b 0 - c 0) * (a 1 - c 1)| / 2
        ≤ (|(a 0 - c 0) * (b 1 - c 1)| + |(b 0 - c 0) * (a 1 - c 1)|) / 2 :=
          div_le_div_of_nonneg_right (abs_sub _ _) (by norm_num)
      _ = (|a 0 - c 0| * |b 1 - c 1| + |b 0 - c 0| * |a 1 - c 1|) / 2 := by
          rw [abs_mul, abs_mul]
      _ ≤ ((4 / ((n : ℝ) - 2)) * 2 + (4 / ((n : ℝ) - 2)) * 2) / 2 := by
          refine div_le_div_of_nonneg_right (add_le_add ?_ ?_) (by norm_num)
          · exact mul_le_mul hac0 hbc1 (abs_nonneg _) (by positivity)
          · exact mul_le_mul hbc0_abs hac1 (abs_nonneg _) (by positivity)
      _ = 8 / ((n : ℝ) - 2) := by ring
  let idx : Fin 3 → Fin n := ![⟨i, by omega⟩, ⟨i + 1, by omega⟩, ⟨i + 2, by omega⟩]
  let p : Fin 3 → ℝ² := f ∘ idx
  have hp_inj : Function.Injective p := by
    refine hf_inj.comp fun x y hxy => ?_
    fin_cases x <;> fin_cases y
    all_goals first | rfl | simp [idx] at hxy
  have hp_mem : ∀ k : Fin 3, p k ∈ S := fun k => hf_mem (idx k)
  have hbdd : BddBelow {abs (EuclideanGeometry.triangle_area (p 0) (p 1) (p 2)) |
      (p : Fin 3 → ℝ²) (_ : Function.Injective p) (_ : ∀ i, p i ∈ S)} :=
    ⟨0, by rintro _ ⟨_, _, _, rfl⟩; exact abs_nonneg _⟩
  calc minTriangleArea S
      ≤ |EuclideanGeometry.triangle_area (p 0) (p 1) (p 2)| :=
        csInf_le hbdd ⟨p, hp_inj, hp_mem, rfl⟩
    _ = |EuclideanGeometry.triangle_area a b c| := rfl
    _ ≤ 8 / ((n : ℝ) - 2) := harea

theorem erdos_507.variants.upper_trivial : α ≪ (fun n ↦ 1 / (n : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨24, Filter.eventually_atTop.mpr ⟨3, fun n hn => ?_⟩⟩
  have hn_real : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hα_le : α n ≤ 24 / (n : ℝ) := by
    unfold α
    refine Real.sSup_le ?_ (by positivity)
    rintro _ ⟨S, ⟨hcard, hball, _⟩, rfl⟩
    calc minTriangleArea S
        ≤ 8 / ((n : ℝ) - 2) := minTriangleArea_le_of_card hn hcard hball
      _ ≤ 24 / (n : ℝ) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (alpha_nonneg n),
    abs_of_nonneg (by positivity), mul_one_div]
  exact hα_le

private lemma alpha_ge_erdos {n : ℕ} (hn : 3 ≤ n) :
    1 / (32 * (n : ℝ) ^ 2) ≤ α n := by
  obtain ⟨p, hp, hnp, hp2n⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  have : Fact p.Prime := ⟨hp⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let q : Fin n → ℝ² := fun k =>
    WithLp.toLp 2 ![((k.val : ℝ) / (2 * (p : ℝ))), (((k.val ^ 2 % p : ℕ) : ℝ) / (2 * (p : ℝ)))]
  have hq0 : ∀ k : Fin n, (q k) 0 = (k.val : ℝ) / (2 * (p : ℝ)) := fun _ => rfl
  have hq1 : ∀ k : Fin n, (q k) 1 = ((k.val ^ 2 % p : ℕ) : ℝ) / (2 * (p : ℝ)) := fun _ => rfl
  have hq_inj : Function.Injective q := by
    intro i j hij
    have h0 := congrArg (fun v : ℝ² => v 0) hij
    rw [hq0, hq0] at h0
    have hden : (2 * (p : ℝ)) ≠ 0 := by positivity
    have h1 : (i.val : ℝ) = (j.val : ℝ) := (div_left_inj' hden).mp h0
    exact Fin.ext (Nat.cast_injective h1)
  let S : Finset ℝ² := Finset.univ.image q
  have hS_card : S.card = n := by
    rw [Finset.card_image_of_injective _ hq_inj, Finset.card_univ, Fintype.card_fin]
  have hS_ball : (S : Set ℝ²) ⊆ Metric.closedBall (0 : ℝ²) 1 := by
    intro x hx
    rw [Finset.mem_coe, Finset.mem_image] at hx
    obtain ⟨k, _, rfl⟩ := hx
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    rw [Real.sqrt_le_one, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, hq0, hq1]
    have hk0_le : (k.val : ℝ) / (2 * (p : ℝ)) ≤ 1 / 2 := by
      have hk_lt : (k.val : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast le_of_lt (lt_trans k.isLt hnp)
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hk1_le : ((k.val ^ 2 % p : ℕ) : ℝ) / (2 * (p : ℝ)) ≤ 1 / 2 := by
      have hmod_lt : ((k.val ^ 2 % p : ℕ) : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast le_of_lt (Nat.mod_lt _ hp.pos)
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hk0_nonneg : 0 ≤ (k.val : ℝ) / (2 * (p : ℝ)) := by positivity
    have hk1_nonneg : 0 ≤ ((k.val ^ 2 % p : ℕ) : ℝ) / (2 * (p : ℝ)) := by positivity
    nlinarith
  have hcast_inj : ∀ a b : Fin n, (a.val : ZMod p) = (b.val : ZMod p) → a = b := by
    intro a b hab
    rw [ZMod.natCast_eq_natCast_iff'] at hab
    rw [Nat.mod_eq_of_lt (lt_trans a.isLt hnp), Nat.mod_eq_of_lt (lt_trans b.isLt hnp)] at hab
    exact Fin.ext hab
  have hq_area : ∀ i j k : Fin n, i ≠ j → j ≠ k → i ≠ k →
      1 / (32 * (n : ℝ) ^ 2) ≤ |EuclideanGeometry.triangle_area (q i) (q j) (q k)| := by
    intro i j k hij hjk hik
    let D : ℤ :=
      ((i.val : ℤ) - (k.val : ℤ)) * (((j.val ^ 2 % p : ℕ) : ℤ) - ((k.val ^ 2 % p : ℕ) : ℤ)) -
      ((j.val : ℤ) - (k.val : ℤ)) * (((i.val ^ 2 % p : ℕ) : ℤ) - ((k.val ^ 2 % p : ℕ) : ℤ))
    have harea_eq : EuclideanGeometry.triangle_area (q i) (q j) (q k) =
        (D : ℝ) / (8 * (p : ℝ) ^ 2) := by
      rw [triangle_area_eq, hq0, hq0, hq0, hq1, hq1, hq1]
      simp only [D, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
      field_simp
      ring
    have hD_ne : D ≠ 0 := by
      intro hD0
      have hmod : (D : ZMod p) = 0 := by rw [hD0, Int.cast_zero]
      have hmod_eq : (D : ZMod p) =
          ((i.val : ZMod p) - (k.val : ZMod p)) *
          ((j.val : ZMod p) - (k.val : ZMod p)) *
          ((j.val : ZMod p) - (i.val : ZMod p)) := by
        simp only [D, Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_mod, Nat.cast_pow]
        ring
      rw [hmod_eq] at hmod
      rcases mul_eq_zero.mp hmod with h1 | h3
      · rcases mul_eq_zero.mp h1 with h1a | h1b
        · exact hik (hcast_inj i k (sub_eq_zero.mp h1a))
        · exact hjk (hcast_inj j k (sub_eq_zero.mp h1b))
      · exact hij.symm (hcast_inj j i (sub_eq_zero.mp h3))
    have hD_abs : (1 : ℝ) ≤ |(D : ℝ)| := by
      have h1 : (1 : ℤ) ≤ |D| := Int.one_le_abs hD_ne
      exact_mod_cast h1
    rw [harea_eq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 8 * (p : ℝ) ^ 2)]
    have hp2n_real : (p : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hp2n
    have hdenom : 8 * (p : ℝ) ^ 2 ≤ 32 * (n : ℝ) ^ 2 := by nlinarith
    calc 1 / (32 * (n : ℝ) ^ 2)
        ≤ 1 / (8 * (p : ℝ) ^ 2) := one_div_le_one_div_of_le (by positivity) hdenom
      _ ≤ |(D : ℝ)| / (8 * (p : ℝ) ^ 2) := div_le_div_of_nonneg_right hD_abs (by positivity)
  have hS_not_col : ¬ Collinear ℝ (S : Set ℝ²) := by
    intro hcol
    rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
    obtain ⟨p₀, v, hv⟩ := hcol
    have hmem : ∀ k : Fin n, q k ∈ (S : Set ℝ²) :=
      fun k => Finset.mem_coe.mpr (Finset.mem_image_of_mem q (Finset.mem_univ k))
    obtain ⟨r₀, hr₀⟩ := hv (q ⟨0, by omega⟩) (hmem ⟨0, by omega⟩)
    obtain ⟨r₁, hr₁⟩ := hv (q ⟨1, by omega⟩) (hmem ⟨1, by omega⟩)
    obtain ⟨r₂, hr₂⟩ := hv (q ⟨2, by omega⟩) (hmem ⟨2, by omega⟩)
    have hzero : EuclideanGeometry.triangle_area
        (q ⟨0, by omega⟩) (q ⟨1, by omega⟩) (q ⟨2, by omega⟩) = 0 := by
      rw [triangle_area_eq, hr₀, hr₁, hr₂]
      simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hpos : 1 / (32 * (n : ℝ) ^ 2) ≤ |EuclideanGeometry.triangle_area
        (q ⟨0, by omega⟩) (q ⟨1, by omega⟩) (q ⟨2, by omega⟩)| :=
      hq_area ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
    rw [hzero, abs_zero] at hpos
    have : (0 : ℝ) < 1 / (32 * (n : ℝ) ^ 2) := by positivity
    linarith
  have hmin : 1 / (32 * (n : ℝ) ^ 2) ≤ minTriangleArea S := by
    unfold minTriangleArea
    refine le_csInf ?_ ?_
    · let idx : Fin 3 → Fin n := ![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩]
      let r : Fin 3 → ℝ² := q ∘ idx
      refine ⟨|EuclideanGeometry.triangle_area (r 0) (r 1) (r 2)|, r, ?_, ?_, rfl⟩
      · refine hq_inj.comp fun x y hxy => ?_
        fin_cases x <;> fin_cases y
        all_goals first | rfl | simp [idx] at hxy
      · exact fun t => Finset.mem_image_of_mem q (Finset.mem_univ (idx t))
    · rintro _ ⟨r, hr_inj, hr_mem, rfl⟩
      obtain ⟨k₀, _, hk₀⟩ := Finset.mem_image.mp (hr_mem 0)
      obtain ⟨k₁, _, hk₁⟩ := Finset.mem_image.mp (hr_mem 1)
      obtain ⟨k₂, _, hk₂⟩ := Finset.mem_image.mp (hr_mem 2)
      have h01 : k₀ ≠ k₁ := fun h => by
        have := hr_inj (by rw [← hk₀, ← hk₁, h] : r 0 = r 1)
        exact absurd this (by decide)
      have h12 : k₁ ≠ k₂ := fun h => by
        have := hr_inj (by rw [← hk₁, ← hk₂, h] : r 1 = r 2)
        exact absurd this (by decide)
      have h02 : k₀ ≠ k₂ := fun h => by
        have := hr_inj (by rw [← hk₀, ← hk₂, h] : r 0 = r 2)
        exact absurd this (by decide)
      rw [← hk₀, ← hk₁, ← hk₂]
      exact hq_area k₀ k₁ k₂ h01 h12 h02
  have hbdd : BddAbove (minTriangleArea '' { T : Finset ℝ² |
      T.card = n ∧ ↑T ⊆ Metric.closedBall (0 : ℝ²) 1 ∧ ¬ Collinear ℝ (T : Set ℝ²) }) :=
    ⟨8 / ((n : ℝ) - 2), by
      rintro _ ⟨T, ⟨hTcard, hTball, _⟩, rfl⟩
      exact minTriangleArea_le_of_card hn hTcard hTball⟩
  exact le_trans hmin (le_csSup hbdd ⟨S, ⟨hS_card, hS_ball, hS_not_col⟩, rfl⟩)

theorem erdos_507.variants.lower_erdos : α ≫ (fun n ↦ 1 / (n : ℝ) ^ 2) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨32, Filter.eventually_atTop.mpr ⟨3, fun n hn => ?_⟩⟩
  have hge := alpha_ge_erdos hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (alpha_nonneg n)]
  have h32 : 1 / (n : ℝ) ^ 2 = 32 * (1 / (32 * (n : ℝ) ^ 2)) := by ring
  rw [h32]
  exact mul_le_mul_of_nonneg_left hge (by norm_num)

end Erdos507

