module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace EuclideanGeometry

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

noncomputable def ordinaryLines (s : Finset V) : Finset (AffineSubspace ℝ V) := by
  classical
  exact (((s ×ˢ s).filter fun p => p.1 ≠ p.2).image
    fun p => line[ℝ, p.1, p.2]).filter fun L => (s.filter fun p => p ∈ L).card = 2

end EuclideanGeometry

namespace Erdos210

open EuclideanGeometry Filter

noncomputable def f (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ s : Finset ℝ²,
    s.card = n ∧ ¬ Collinear ℝ (s : Set ℝ²) ∧ (ordinaryLines s).card = m}

private lemma sin_eq_zero_of_abs_lt_pi {x : ℝ} (hx : |x| < Real.pi) (h : Real.sin x = 0) :
    x = 0 := by
  rw [abs_lt] at hx
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · have hpos : 0 < Real.sin (-x) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [Real.sin_neg] at hpos
    linarith
  · rfl
  · have hpos : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hgt hx.2
    linarith

private noncomputable def theta0 (m : ℕ) : ℝ :=
  Real.pi / (4 * (m : ℝ))

private noncomputable def linL (m : ℕ) (u : Fin 3 → ℝ) : ℝ :=
  u 2 + (1 / 2) * (u 0 * Real.cos (theta0 m) + u 1 * Real.sin (theta0 m))

private noncomputable def proj (m : ℕ) (u : Fin 3 → ℝ) : ℝ² :=
  !₂[u 0 / linL m u, u 1 / linL m u]

private lemma linL_smul (m : ℕ) (c : ℝ) (u : Fin 3 → ℝ) :
    linL m (c • u) = c * linL m u := by
  simp only [linL, Pi.smul_apply, smul_eq_mul]
  ring

private lemma linL_add_smul (m : ℕ) (a b : ℝ) (u v : Fin 3 → ℝ) :
    linL m (a • u + b • v) = a * linL m u + b * linL m v := by
  simp only [linL, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma proj_eq_iff {m : ℕ} {u v : Fin 3 → ℝ} (hu : linL m u ≠ 0) (hv : linL m v ≠ 0) :
    proj m u = proj m v ↔ ∃ c : ℝ, c ≠ 0 ∧ u = c • v := by
  constructor
  · intro h
    refine ⟨linL m u / linL m v, div_ne_zero hu hv, ?_⟩
    have h0 : u 0 / linL m u = v 0 / linL m v := by
      have := congrArg (fun p : ℝ² => p 0) h
      simpa [proj] using this
    have h1 : u 1 / linL m u = v 1 / linL m v := by
      have := congrArg (fun p : ℝ² => p 1) h
      simpa [proj] using this
    have hu0 : u 0 = (linL m u / linL m v) * v 0 := by
      field_simp [hu, hv] at h0 ⊢
      linarith
    have hu1 : u 1 = (linL m u / linL m v) * v 1 := by
      field_simp [hu, hv] at h1 ⊢
      linarith
    ext i
    fin_cases i
    · simpa using hu0
    · simpa using hu1
    · change u 2 = (linL m u / linL m v) * v 2
      let c : ℝ := linL m u / linL m v
      change u 2 = c * v 2
      have hL : linL m u = c * linL m v := by
        dsimp only [c]
        field_simp [hv]
      dsimp only [linL] at hL
      have hu0' : u 0 = c * v 0 := hu0
      have hu1' : u 1 = c * v 1 := hu1
      rw [hu0', hu1'] at hL
      linear_combination hL
  · rintro ⟨c, hc, rfl⟩
    have hL : linL m (c • v) = c * linL m v := linL_smul m c v
    ext i
    fin_cases i
    · simp only [proj, hL, Pi.smul_apply, smul_eq_mul]
      change (c * v 0) / (c * linL m v) = v 0 / linL m v
      field_simp [hc, hv]
    · simp only [proj, hL, Pi.smul_apply, smul_eq_mul]
      change (c * v 1) / (c * linL m v) = v 1 / linL m v
      field_simp [hc, hv]

private lemma mem_line_proj_of_lin_comb {m : ℕ} {u v w : Fin 3 → ℝ}
    (hu : linL m u ≠ 0) (hv : linL m v ≠ 0) (hw : linL m w ≠ 0)
    {a b : ℝ} (hcomb : w = a • u + b • v) :
    proj m w ∈ line[ℝ, proj m u, proj m v] := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  refine ⟨b * linL m v / linL m w, ?_⟩
  have hLw : linL m w = a * linL m u + b * linL m v := by
    rw [hcomb, linL_add_smul]
  have hw0 : w 0 = a * u 0 + b * v 0 := by simp [hcomb]
  have hw1 : w 1 = a * u 1 + b * v 1 := by simp [hcomb]
  rw [AffineMap.lineMap_apply_module]
  ext i
  fin_cases i
  · change (1 - b * linL m v / linL m w) * (u 0 / linL m u) +
      (b * linL m v / linL m w) * (v 0 / linL m v) = w 0 / linL m w
    rw [hw0]
    field_simp [hu, hv, hw]
    rw [hLw]
    ring
  · change (1 - b * linL m v / linL m w) * (u 1 / linL m u) +
      (b * linL m v / linL m w) * (v 1 / linL m v) = w 1 / linL m w
    rw [hw1]
    field_simp [hu, hv, hw]
    rw [hLw]
    ring

private lemma lin_comb_of_mem_line_proj {m : ℕ} {u v w : Fin 3 → ℝ}
    (hu : linL m u ≠ 0) (hv : linL m v ≠ 0) (hw : linL m w ≠ 0)
    (hmem : proj m w ∈ line[ℝ, proj m u, proj m v]) :
    ∃ a b : ℝ, w = a • u + b • v := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hmem
  obtain ⟨t, ht⟩ := hmem
  rw [AffineMap.lineMap_apply_module] at ht
  let a : ℝ := (1 - t) * linL m w / linL m u
  let b : ℝ := t * linL m w / linL m v
  refine ⟨a, b, ?_⟩
  have h0 : (1 - t) * (u 0 / linL m u) + t * (v 0 / linL m v) = w 0 / linL m w := by
    have := congrArg (fun p : ℝ² => p 0) ht
    simpa [proj] using this
  have h1 : (1 - t) * (u 1 / linL m u) + t * (v 1 / linL m v) = w 1 / linL m w := by
    have := congrArg (fun p : ℝ² => p 1) ht
    simpa [proj] using this
  have hw0 : w 0 = a * u 0 + b * v 0 := by
    dsimp only [a, b]
    field_simp [hu, hv, hw] at h0 ⊢
    linarith
  have hw1 : w 1 = a * u 1 + b * v 1 := by
    dsimp only [a, b]
    field_simp [hu, hv, hw] at h1 ⊢
    linarith
  have hLw : linL m w = a * linL m u + b * linL m v := by
    dsimp only [a, b]
    field_simp [hu, hv]
    ring
  ext i
  fin_cases i
  · simpa using hw0
  · simpa using hw1
  · change w 2 = a * u 2 + b * v 2
    dsimp only [linL] at hLw
    rw [hw0, hw1] at hLw
    linear_combination hLw

private noncomputable def alpha (m : ℕ) (k : ZMod m) : ℝ :=
  2 * Real.pi * (k.val : ℝ) / (m : ℝ)

private noncomputable def beta (m : ℕ) (j : ZMod m) : ℝ :=
  Real.pi * (j.val : ℝ) / (m : ℝ)

private noncomputable def vecV (m : ℕ) (k : ZMod m) : Fin 3 → ℝ :=
  ![Real.cos (alpha m k), Real.sin (alpha m k), 1]

private noncomputable def vecW (m : ℕ) (j : ZMod m) : Fin 3 → ℝ :=
  ![-Real.sin (beta m j), Real.cos (beta m j), 0]

private noncomputable def pv (m : ℕ) (k : ZMod m) : ℝ² :=
  proj m (vecV m k)

private noncomputable def pw (m : ℕ) (j : ZMod m) : ℝ² :=
  proj m (vecW m j)

private lemma linL_vecV_ne_zero (m : ℕ) (k : ZMod m) : linL m (vecV m k) ≠ 0 := by
  have hval : linL m (vecV m k) = 1 + (1 / 2) * Real.cos (alpha m k - theta0 m) := by
    simp only [linL, vecV, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [Real.cos_sub]
  have hge : -1 ≤ Real.cos (alpha m k - theta0 m) := Real.neg_one_le_cos _
  linarith

private lemma linL_vecW_ne_zero {m : ℕ} (hm : 3 ≤ m) (j : ZMod m) : linL m (vecW m j) ≠ 0 := by
  have : NeZero m := ⟨by omega⟩
  have hval : linL m (vecW m j) = -(1 / 2) * Real.sin (beta m j - theta0 m) := by
    simp only [linL, vecW, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [Real.sin_sub]
    ring
  rw [hval]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsin_ne : Real.sin (beta m j - theta0 m) ≠ 0 := by
    by_cases hj0 : j.val = 0
    · have harg : beta m j - theta0 m = -(Real.pi / (4 * (m : ℝ))) := by
        simp [beta, theta0, hj0]
      rw [harg, Real.sin_neg]
      have hpos : 0 < Real.sin (Real.pi / (4 * (m : ℝ))) := by
        apply Real.sin_pos_of_pos_of_lt_pi
        · positivity
        · rw [div_lt_iff₀ (by positivity)]
          have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          nlinarith
      linarith
    · have hj_ge : (1 : ℝ) ≤ (j.val : ℝ) := by
        have : 1 ≤ j.val := Nat.pos_of_ne_zero hj0
        exact_mod_cast this
      have hj_lt : (j.val : ℝ) < (m : ℝ) := by
        exact_mod_cast ZMod.val_lt j
      have harg : beta m j - theta0 m = Real.pi * (4 * (j.val : ℝ) - 1) / (4 * (m : ℝ)) := by
        simp only [beta, theta0]
        field_simp [hm_pos.ne']
      rw [harg]
      have hpos : 0 < Real.sin (Real.pi * (4 * (j.val : ℝ) - 1) / (4 * (m : ℝ))) := by
        apply Real.sin_pos_of_pos_of_lt_pi
        · apply div_pos
          · exact mul_pos hpi (by linarith)
          · positivity
        · rw [div_lt_iff₀ (by positivity)]
          have : 4 * (j.val : ℝ) - 1 < 4 * (m : ℝ) := by linarith
          nlinarith
      linarith
  exact mul_ne_zero (by norm_num) hsin_ne

private lemma alpha_nonneg (m : ℕ) (k : ZMod m) : 0 ≤ alpha m k := by
  unfold alpha
  positivity

private lemma alpha_lt_two_pi {m : ℕ} (hm : 3 ≤ m) (k : ZMod m) : alpha m k < 2 * Real.pi := by
  have : NeZero m := ⟨by omega⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hk_lt : (k.val : ℝ) < (m : ℝ) := by exact_mod_cast ZMod.val_lt k
  unfold alpha
  rw [div_lt_iff₀ hm_pos]
  nlinarith [Real.pi_pos]

private lemma beta_nonneg (m : ℕ) (j : ZMod m) : 0 ≤ beta m j := by
  unfold beta
  positivity

private lemma beta_lt_pi {m : ℕ} (hm : 3 ≤ m) (j : ZMod m) : beta m j < Real.pi := by
  have : NeZero m := ⟨by omega⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hj_lt : (j.val : ℝ) < (m : ℝ) := by exact_mod_cast ZMod.val_lt j
  unfold beta
  rw [div_lt_iff₀ hm_pos]
  nlinarith [Real.pi_pos]

private lemma pv_ne_pw {m : ℕ} (hm : 3 ≤ m) (k j : ZMod m) : pv m k ≠ pw m j := by
  intro h
  rw [pv, pw, proj_eq_iff (linL_vecV_ne_zero m k) (linL_vecW_ne_zero hm j)] at h
  obtain ⟨c, _, hc⟩ := h
  have h2 := congrArg (fun f : Fin 3 → ℝ => f 2) hc
  simp [vecV, vecW] at h2

private lemma pv_injective {m : ℕ} (hm : 3 ≤ m) : Function.Injective (pv m) := by
  have : NeZero m := ⟨by omega⟩
  intro k₁ k₂ h
  rw [pv, pv, proj_eq_iff (linL_vecV_ne_zero m k₁) (linL_vecV_ne_zero m k₂)] at h
  obtain ⟨c, _, hc⟩ := h
  have h2 := congrArg (fun f : Fin 3 → ℝ => f 2) hc
  simp only [vecV, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, mul_one] at h2
  have hc1 : c = 1 := h2.symm
  subst hc1
  have h0 : Real.cos (alpha m k₁) = Real.cos (alpha m k₂) := by
    have := congrArg (fun f : Fin 3 → ℝ => f 0) hc
    simpa [vecV] using this
  have h1 : Real.sin (alpha m k₁) = Real.sin (alpha m k₂) := by
    have := congrArg (fun f : Fin 3 → ℝ => f 1) hc
    simpa [vecV] using this
  have hcos_sub : Real.cos (alpha m k₁ - alpha m k₂) = 1 := by
    rw [Real.cos_sub, h0, h1, ← sq, ← sq, Real.cos_sq_add_sin_sq]
  have hsin_half : Real.sin ((alpha m k₁ - alpha m k₂) / 2) = 0 := by
    have h2m := Real.cos_two_mul ((alpha m k₁ - alpha m k₂) / 2)
    have hsq := Real.sin_sq_add_cos_sq ((alpha m k₁ - alpha m k₂) / 2)
    have harg : 2 * ((alpha m k₁ - alpha m k₂) / 2) = alpha m k₁ - alpha m k₂ := by ring
    rw [harg, hcos_sub] at h2m
    have hsin_sq : Real.sin ((alpha m k₁ - alpha m k₂) / 2) ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp hsin_sq
  have habs : |(alpha m k₁ - alpha m k₂) / 2| < Real.pi := by
    rw [abs_lt]
    have ha1_lo := alpha_nonneg m k₁
    have ha1_hi := alpha_lt_two_pi hm k₁
    have ha2_lo := alpha_nonneg m k₂
    have ha2_hi := alpha_lt_two_pi hm k₂
    constructor <;> linarith
  have hdiff : (alpha m k₁ - alpha m k₂) / 2 = 0 := sin_eq_zero_of_abs_lt_pi habs hsin_half
  have hα : alpha m k₁ = alpha m k₂ := by linarith
  have hval_r : (k₁.val : ℝ) = (k₂.val : ℝ) := by
    unfold alpha at hα
    have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hm_ne] at hα
    nlinarith [Real.pi_pos]
  have hval : k₁.val = k₂.val := Nat.cast_injective hval_r
  rw [← ZMod.natCast_zmod_val k₁, ← ZMod.natCast_zmod_val k₂, hval]

private lemma beta_eq_iff {m : ℕ} (hm : 3 ≤ m) {j₁ j₂ : ZMod m} :
    beta m j₁ = beta m j₂ ↔ j₁ = j₂ := by
  have : NeZero m := ⟨by omega⟩
  constructor
  · intro hβ
    have hval_r : (j₁.val : ℝ) = (j₂.val : ℝ) := by
      unfold beta at hβ
      have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
      field_simp [hm_ne] at hβ
      nlinarith [Real.pi_pos]
    have hval : j₁.val = j₂.val := Nat.cast_injective hval_r
    rw [← ZMod.natCast_zmod_val j₁, ← ZMod.natCast_zmod_val j₂, hval]
  · intro h
    rw [h]

private lemma sin_beta_sub_ne_zero {m : ℕ} (hm : 3 ≤ m) {j₁ j₂ : ZMod m} (hne : j₁ ≠ j₂) :
    Real.sin (beta m j₁ - beta m j₂) ≠ 0 := by
  intro hsin
  have habs : |beta m j₁ - beta m j₂| < Real.pi := by
    rw [abs_lt]
    have hb1_lo := beta_nonneg m j₁
    have hb1_hi := beta_lt_pi hm j₁
    have hb2_lo := beta_nonneg m j₂
    have hb2_hi := beta_lt_pi hm j₂
    constructor <;> linarith
  have hdiff := sin_eq_zero_of_abs_lt_pi habs hsin
  exact hne ((beta_eq_iff hm).mp (by linarith))

private lemma pw_injective {m : ℕ} (hm : 3 ≤ m) : Function.Injective (pw m) := by
  intro j₁ j₂ h
  by_contra hne
  rw [pw, pw, proj_eq_iff (linL_vecW_ne_zero hm j₁) (linL_vecW_ne_zero hm j₂)] at h
  obtain ⟨c, _, hc⟩ := h
  have h0 : -Real.sin (beta m j₁) = c * (-Real.sin (beta m j₂)) := by
    have := congrArg (fun f : Fin 3 → ℝ => f 0) hc
    simpa [vecW] using this
  have h1 : Real.cos (beta m j₁) = c * Real.cos (beta m j₂) := by
    have := congrArg (fun f : Fin 3 → ℝ => f 1) hc
    simpa [vecW] using this
  have hsin : Real.sin (beta m j₁ - beta m j₂) = 0 := by
    rw [Real.sin_sub]
    linear_combination -Real.cos (beta m j₂) * h0 - Real.sin (beta m j₂) * h1
  exact sin_beta_sub_ne_zero hm hne hsin

private lemma vecV_sub_eq_smul_vecW {m : ℕ} (hm : 3 ≤ m) {k l : ZMod m} (hne : k ≠ l) :
    ∃ s : ℝ, s ≠ 0 ∧ vecV m k - vecV m l = s • vecW m (k + l) := by
  have : NeZero m := ⟨by omega⟩
  let A : ℝ := (alpha m k + alpha m l) / 2
  let D : ℝ := (alpha m k - alpha m l) / 2
  have hαk : alpha m k = A + D := by dsimp [A, D]; ring
  have hαl : alpha m l = A - D := by dsimp [A, D]; ring
  have hsinD_ne : Real.sin D ≠ 0 := by
    intro hsin
    have habs : |D| < Real.pi := by
      dsimp only [D]
      rw [abs_lt]
      have ha1_lo := alpha_nonneg m k
      have ha1_hi := alpha_lt_two_pi hm k
      have ha2_lo := alpha_nonneg m l
      have ha2_hi := alpha_lt_two_pi hm l
      constructor <;> linarith
    have hD0 : D = 0 := sin_eq_zero_of_abs_lt_pi habs hsin
    have hα : alpha m k = alpha m l := by dsimp [D] at hD0; linarith
    have hval_r : (k.val : ℝ) = (l.val : ℝ) := by
      unfold alpha at hα
      have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
      field_simp [hm_ne] at hα
      nlinarith [Real.pi_pos]
    have hval : k.val = l.val := Nat.cast_injective hval_r
    apply hne
    rw [← ZMod.natCast_zmod_val k, ← ZMod.natCast_zmod_val l, hval]
  have hk_lt : k.val < m := ZMod.val_lt k
  have hl_lt : l.val < m := ZMod.val_lt l
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  by_cases hsum : k.val + l.val < m
  · have hval_add : (k + l).val = k.val + l.val := by
      rw [ZMod.val_add, Nat.mod_eq_of_lt hsum]
    have hβ : beta m (k + l) = A := by
      simp only [beta, A, alpha, hval_add, Nat.cast_add]
      field_simp [hm_ne]
    refine ⟨2 * Real.sin D, mul_ne_zero two_ne_zero hsinD_ne, ?_⟩
    ext i
    fin_cases i
    · change Real.cos (alpha m k) - Real.cos (alpha m l) =
        (2 * Real.sin D) * (-Real.sin (beta m (k + l)))
      rw [hαk, hαl, hβ, Real.cos_add, Real.cos_sub]
      ring
    · change Real.sin (alpha m k) - Real.sin (alpha m l) =
        (2 * Real.sin D) * Real.cos (beta m (k + l))
      rw [hαk, hαl, hβ, Real.sin_add, Real.sin_sub]
      ring
    · change (1 : ℝ) - 1 = (2 * Real.sin D) * 0
      ring
  · have hge : m ≤ k.val + l.val := Nat.le_of_not_lt hsum
    have hval_add : (k + l).val = k.val + l.val - m := by
      rw [ZMod.val_add, Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
    have hβ : beta m (k + l) = A - Real.pi := by
      simp only [beta, A, alpha, hval_add]
      rw [Nat.cast_sub hge, Nat.cast_add]
      field_simp [hm_ne]
    refine ⟨-(2 * Real.sin D), neg_ne_zero.mpr (mul_ne_zero two_ne_zero hsinD_ne), ?_⟩
    ext i
    fin_cases i
    · change Real.cos (alpha m k) - Real.cos (alpha m l) =
        -(2 * Real.sin D) * (-Real.sin (beta m (k + l)))
      rw [hαk, hαl, hβ, Real.cos_add, Real.cos_sub, Real.sin_sub_pi]
      ring
    · change Real.sin (alpha m k) - Real.sin (alpha m l) =
        -(2 * Real.sin D) * Real.cos (beta m (k + l))
      rw [hαk, hαl, hβ, Real.sin_add, Real.sin_sub, Real.cos_sub_pi]
      ring
    · change (1 : ℝ) - 1 = -(2 * Real.sin D) * 0
      ring

private lemma vecW_lin_comb {m : ℕ} (hm : 3 ≤ m) {i j : ZMod m} (hne : i ≠ j) (r : ZMod m) :
    ∃ a b : ℝ, vecW m r = a • vecW m i + b • vecW m j := by
  have hd : Real.sin (beta m j - beta m i) ≠ 0 := sin_beta_sub_ne_zero hm hne.symm
  refine ⟨Real.sin (beta m j - beta m r) / Real.sin (beta m j - beta m i),
    Real.sin (beta m r - beta m i) / Real.sin (beta m j - beta m i), ?_⟩
  ext t
  fin_cases t
  · change -Real.sin (beta m r) =
      Real.sin (beta m j - beta m r) / Real.sin (beta m j - beta m i) * (-Real.sin (beta m i)) +
      Real.sin (beta m r - beta m i) / Real.sin (beta m j - beta m i) * (-Real.sin (beta m j))
    field_simp [hd]
    simp only [Real.sin_sub]
    ring
  · change Real.cos (beta m r) =
      Real.sin (beta m j - beta m r) / Real.sin (beta m j - beta m i) * Real.cos (beta m i) +
      Real.sin (beta m r - beta m i) / Real.sin (beta m j - beta m i) * Real.cos (beta m j)
    field_simp [hd]
    simp only [Real.sin_sub]
    ring
  · change (0 : ℝ) =
      Real.sin (beta m j - beta m r) / Real.sin (beta m j - beta m i) * 0 +
      Real.sin (beta m r - beta m i) / Real.sin (beta m j - beta m i) * 0
    ring

private lemma not_collinear_config {m : ℕ} (hm : 3 ≤ m)
    {S : Finset ℝ²} (h0 : pv m 0 ∈ S) (h1 : pv m 1 ∈ S) (h2 : pv m 2 ∈ S) :
    ¬ Collinear ℝ (S : Set ℝ²) := by
  have : NeZero m := ⟨by omega⟩
  intro hcol
  have hne01 : (0 : ZMod m) ≠ 1 := by
    intro heq
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_zero, show (1 : ZMod m) = ((1 : ℕ) : ZMod m) by simp,
      ZMod.val_natCast_of_lt (by omega : 1 < m)] at hval
    omega
  have hp01 : pv m 0 ≠ pv m 1 := fun h => hne01 (pv_injective hm h)
  have hmem : pv m 2 ∈ line[ℝ, pv m 0, pv m 1] :=
    hcol.mem_affineSpan_of_mem_of_ne (Finset.mem_coe.mpr h0) (Finset.mem_coe.mpr h1)
      (Finset.mem_coe.mpr h2) hp01
  obtain ⟨a, b, hab⟩ := lin_comb_of_mem_line_proj
    (linL_vecV_ne_zero m 0) (linL_vecV_ne_zero m 1) (linL_vecV_ne_zero m 2) hmem
  let φ : ℝ := 2 * Real.pi / (m : ℝ)
  have hα0 : alpha m 0 = 0 := by
    simp [alpha]
  have hα1 : alpha m 1 = φ := by
    have hv1 : (1 : ZMod m).val = 1 := by
      rw [show (1 : ZMod m) = ((1 : ℕ) : ZMod m) by simp,
        ZMod.val_natCast_of_lt (by omega : 1 < m)]
    simp [alpha, φ, hv1]
  have hα2 : alpha m 2 = 2 * φ := by
    have hv2 : (2 : ZMod m).val = 2 := by
      rw [show (2 : ZMod m) = ((2 : ℕ) : ZMod m) by simp,
        ZMod.val_natCast_of_lt (by omega : 2 < m)]
    simp only [alpha, φ, hv2, Nat.cast_ofNat]
    ring
  have hc0 : Real.cos (2 * φ) = a + b * Real.cos φ := by
    have := congrArg (fun f : Fin 3 → ℝ => f 0) hab
    simpa [vecV, hα0, hα1, hα2] using this
  have hc1 : Real.sin (2 * φ) = b * Real.sin φ := by
    have := congrArg (fun f : Fin 3 → ℝ => f 1) hab
    simpa [vecV, hα0, hα1, hα2] using this
  have hc2 : (1 : ℝ) = a + b := by
    have := congrArg (fun f : Fin 3 → ℝ => f 2) hab
    simpa [vecV] using this
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hφ_pos : 0 < φ := by dsimp [φ]; positivity
  have hφ_lt_pi : φ < Real.pi := by
    dsimp [φ]
    rw [div_lt_iff₀ hm_pos]
    nlinarith [Real.pi_pos]
  have hsinφ_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ_pos hφ_lt_pi
  have hb : b = 2 * Real.cos φ := by
    rw [Real.sin_two_mul] at hc1
    have : (b - 2 * Real.cos φ) * Real.sin φ = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  have hcos_eq : Real.cos φ = 1 := by
    rw [Real.cos_two_mul, hb] at hc0
    rw [hb] at hc2
    linear_combination (hc0 - hc2) / 2
  have hcos_lt : Real.cos φ < 1 := by
    have hanti := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
      ⟨hφ_pos.le, hφ_lt_pi.le⟩ hφ_pos
    simpa [Real.cos_zero] using hanti
  linarith

private lemma three_points_not_card_two {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    [DecidableEq ℝ²] [DecidablePred fun p => p ∈ L]
    {x y z : ℝ²} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (hxL : x ∈ L) (hyL : y ∈ L) (hzL : z ∈ L)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hcard : (S.filter fun p => p ∈ L).card = 2) : False := by
  have hsub : ({x, y, z} : Finset ℝ²) ⊆ S.filter fun p => p ∈ L := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    simp only [Finset.mem_filter]
    rcases hp with rfl | rfl | rfl
    · exact ⟨hx, hxL⟩
    · exact ⟨hy, hyL⟩
    · exact ⟨hz, hzL⟩
  have h3 : ({x, y, z} : Finset ℝ²).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hyz]
    · simp [hxy, hxz]
  have hle := Finset.card_le_card hsub
  omega

private lemma f_two_mul_le {m : ℕ} (hm : 3 ≤ m) : f (2 * m) ≤ m := by
  classical
  have : NeZero m := ⟨by omega⟩
  let Sv : Finset ℝ² := Finset.univ.image (pv m)
  let Sw : Finset ℝ² := Finset.univ.image (pw m)
  let S : Finset ℝ² := Sv ∪ Sw
  have hpv_mem : ∀ k : ZMod m, pv m k ∈ S := fun k =>
    Finset.mem_union_left Sw (Finset.mem_image_of_mem _ (Finset.mem_univ k))
  have hpw_mem : ∀ j : ZMod m, pw m j ∈ S := fun j =>
    Finset.mem_union_right Sv (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  have hdisj : Disjoint Sv Sw := by
    rw [Finset.disjoint_left]
    intro p hpv hpw
    rcases Finset.mem_image.mp hpv with ⟨k, _, rfl⟩
    rcases Finset.mem_image.mp hpw with ⟨j, _, hjk⟩
    exact pv_ne_pw hm k j hjk.symm
  have hS_card : S.card = 2 * m := by
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (pv_injective hm),
      Finset.card_image_of_injective _ (pw_injective hm),
      Finset.card_univ, ZMod.card]
    omega
  have hS_not_col : ¬ Collinear ℝ (S : Set ℝ²) :=
    not_collinear_config hm (hpv_mem 0) (hpv_mem 1) (hpv_mem 2)
  let T : Finset (AffineSubspace ℝ ℝ²) :=
    (Finset.univ : Finset (ZMod m)).image (fun k => line[ℝ, pv m k, pw m (2 * k)])
  have hsub : ordinaryLines S ⊆ T := by
    intro L hL
    simp only [ordinaryLines, Finset.mem_filter, Finset.mem_image, Finset.mem_product] at hL
    rcases hL with ⟨⟨⟨p, q⟩, ⟨⟨hp, hq⟩, hpq⟩, rfl⟩, hcard⟩
    have hmixed : ∀ (k j : ZMod m),
        (S.filter fun x => x ∈ line[ℝ, pv m k, pw m j]).card = 2 →
        line[ℝ, pv m k, pw m j] ∈ T := by
      intro k j hcard'
      by_cases hjk : j = 2 * k
      · subst hjk
        exact Finset.mem_image_of_mem _ (Finset.mem_univ k)
      · exfalso
        let l : ZMod m := j - k
        have hkl : k ≠ l := by
          intro heq
          apply hjk
          have : j = k + k := by
            have : j - k = k := heq.symm
            calc j = (j - k) + k := by ring
              _ = k + k := by rw [this]
          rw [this, two_mul]
        have hkl_add : k + l = j := by dsimp [l]; ring
        obtain ⟨s, _, hs⟩ := vecV_sub_eq_smul_vecW hm hkl
        rw [hkl_add] at hs
        have hvl : vecV m l = (1 : ℝ) • vecV m k + (-s) • vecW m j := by
          ext t
          have ht := congrArg (fun g : Fin 3 → ℝ => g t) hs
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at ht
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          linarith
        have hmem_l : pv m l ∈ line[ℝ, pv m k, pw m j] :=
          mem_line_proj_of_lin_comb (linL_vecV_ne_zero m k) (linL_vecW_ne_zero hm j)
            (linL_vecV_ne_zero m l) hvl
        exact three_points_not_card_two (hpv_mem k) (hpw_mem j) (hpv_mem l)
          (left_mem_affineSpan_pair ℝ _ _) (right_mem_affineSpan_pair ℝ _ _) hmem_l
          (pv_ne_pw hm k j) (fun h => hkl (pv_injective hm h)) (pv_ne_pw hm l j).symm hcard'
    rcases Finset.mem_union.mp hp with hpv | hpw <;>
    rcases Finset.mem_union.mp hq with hqv | hqw
    · exfalso
      rcases Finset.mem_image.mp hpv with ⟨k, _, rfl⟩
      rcases Finset.mem_image.mp hqv with ⟨l, _, rfl⟩
      have hkl : k ≠ l := fun h => hpq (congrArg (pv m) h)
      obtain ⟨s, hs0, hs⟩ := vecV_sub_eq_smul_vecW hm hkl
      have hw_comb : vecW m (k + l) = s⁻¹ • vecV m k + (-s⁻¹) • vecV m l := by
        ext t
        have ht := congrArg (fun g : Fin 3 → ℝ => g t) hs
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at ht
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        field_simp [hs0]
        linarith
      have hmem_w : pw m (k + l) ∈ line[ℝ, pv m k, pv m l] :=
        mem_line_proj_of_lin_comb (linL_vecV_ne_zero m k) (linL_vecV_ne_zero m l)
          (linL_vecW_ne_zero hm (k + l)) hw_comb
      exact three_points_not_card_two (hpv_mem k) (hpv_mem l) (hpw_mem (k + l))
        (left_mem_affineSpan_pair ℝ _ _) (right_mem_affineSpan_pair ℝ _ _) hmem_w
        hpq (pv_ne_pw hm k (k + l)) (pv_ne_pw hm l (k + l)) hcard
    · rcases Finset.mem_image.mp hpv with ⟨k, _, rfl⟩
      rcases Finset.mem_image.mp hqw with ⟨j, _, rfl⟩
      exact hmixed k j hcard
    · rcases Finset.mem_image.mp hpw with ⟨j, _, rfl⟩
      rcases Finset.mem_image.mp hqv with ⟨k, _, rfl⟩
      have hcomm : line[ℝ, pw m j, pv m k] = line[ℝ, pv m k, pw m j] := by
        rw [Set.pair_comm]
      rw [hcomm] at hcard ⊢
      exact hmixed k j hcard
    · exfalso
      rcases Finset.mem_image.mp hpw with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hqw with ⟨j, _, rfl⟩
      have hij : i ≠ j := fun h => hpq (congrArg (pw m) h)
      have hlt : ({i, j} : Finset (ZMod m)).card < (Finset.univ : Finset (ZMod m)).card := by
        have hle : ({i, j} : Finset (ZMod m)).card ≤ 2 := Finset.card_le_two
        rw [Finset.card_univ, ZMod.card]
        omega
      obtain ⟨r, _, hr⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
      obtain ⟨a, b, hab⟩ := vecW_lin_comb hm hij r
      have hmem_r : pw m r ∈ line[ℝ, pw m i, pw m j] :=
        mem_line_proj_of_lin_comb (linL_vecW_ne_zero hm i) (linL_vecW_ne_zero hm j)
          (linL_vecW_ne_zero hm r) hab
      exact three_points_not_card_two (hpw_mem i) (hpw_mem j) (hpw_mem r)
        (left_mem_affineSpan_pair ℝ _ _) (right_mem_affineSpan_pair ℝ _ _) hmem_r
        hpq (fun h => hr.1 (pw_injective hm h).symm) (fun h => hr.2 (pw_injective hm h).symm) hcard
  have hord_le : (ordinaryLines S).card ≤ m := by
    calc (ordinaryLines S).card ≤ T.card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (ZMod m)).card := Finset.card_image_le
      _ = m := by rw [Finset.card_univ, ZMod.card]
  have hf_le : f (2 * m) ≤ (ordinaryLines S).card :=
    Nat.sInf_le ⟨S, hS_card, hS_not_col, rfl⟩
  omega

theorem erdos_210.variants.even_upper_bound :
    ∀ᶠ n : ℕ in atTop, Even n → 2 * f n ≤ n := by
  refine Filter.eventually_atTop.mpr ⟨6, ?_⟩
  intro n hn heven
  obtain ⟨m, rfl⟩ := heven
  have hm : 3 ≤ m := by omega
  have hle : f (2 * m) ≤ m := f_two_mul_le hm
  rw [show m + m = 2 * m by omega]
  omega

end Erdos210
