module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.GroupTheory.ResiduallyFinite
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

set_option autoImplicit false

namespace Green100

noncomputable def hammingDistNorm {n : ℕ} (σ τ : Equiv.Perm (Fin n)) : ℝ :=
  (hammingDist (⇑σ) (⇑τ) : ℝ) / n

noncomputable def hsDist {n : ℕ} (u v : Matrix.unitaryGroup (Fin n) ℂ) : ℝ :=
  Real.sqrt ((∑ i, ∑ j,
    ‖(u : Matrix (Fin n) (Fin n) ℂ) i j - (v : Matrix (Fin n) (Fin n) ℂ) i j‖ ^ 2) / n)

def IsSofic (G : Type*) [Group G] : Prop :=
  ∀ (F : Finset G) (ε : ℝ), 0 < ε → ∃ (n : ℕ) (θ : G → Equiv.Perm (Fin n)),
    (∀ g ∈ F, ∀ h ∈ F, g * h ∈ F → hammingDistNorm (θ g * θ h) (θ (g * h)) < ε) ∧
    (1 ∈ F → hammingDistNorm (θ 1) 1 < ε) ∧
    ∀ x ∈ F, ∀ y ∈ F, x ≠ y → (1 / 4 : ℝ) ≤ hammingDistNorm (θ x) (θ y)

def IsHyperlinear (G : Type*) [Group G] : Prop :=
  ∀ (F : Finset G) (ε : ℝ), 0 < ε → ∃ (n : ℕ) (θ : G → Matrix.unitaryGroup (Fin n) ℂ),
    (∀ g ∈ F, ∀ h ∈ F, g * h ∈ F → hsDist (θ g * θ h) (θ (g * h)) < ε) ∧
    (1 ∈ F → hsDist (θ 1) 1 < ε) ∧
    ∀ x ∈ F, ∀ y ∈ F, x ≠ y → (1 / 4 : ℝ) ≤ hsDist (θ x) (θ y)

private lemma hammingDistNorm_nonneg {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    0 ≤ hammingDistNorm σ τ := by
  unfold hammingDistNorm
  positivity

private lemma hammingDistNorm_self {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    hammingDistNorm σ σ = 0 := by
  simp [hammingDistNorm]

private def permUnitaryHom {n : ℕ} : Equiv.Perm (Fin n) →* Matrix.unitaryGroup (Fin n) ℂ where
  toFun σ := ⟨Matrix.permMatrixHom (R := ℂ) σ, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.permMatrixHom_apply,
      Matrix.conjTranspose_permMatrix, inv_inv]
    change Matrix.permMatrixHom (R := ℂ) σ * Matrix.permMatrixHom (R := ℂ) σ⁻¹ = 1
    rw [← map_mul, mul_inv_cancel, map_one]⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' σ τ := Subtype.ext (map_mul _ σ τ)

private lemma permUnitaryHom_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    ((permUnitaryHom σ : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) i j =
      if σ j = i then 1 else 0 := by
  change (σ⁻¹.permMatrix ℂ) i j = if σ j = i then 1 else 0
  simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_def, Option.some.injEq]
  exact if_congr ((Equiv.symm_apply_eq σ).trans eq_comm) rfl rfl

private lemma sum_sq_norm_permUnitaryHom {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    (∑ i : Fin n, ∑ j : Fin n,
      ‖((permUnitaryHom σ : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) i j -
        ((permUnitaryHom τ : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) i j‖ ^ 2) =
      2 * (hammingDist (⇑σ) (⇑τ) : ℝ) := by
  simp_rw [permUnitaryHom_apply]
  rw [Finset.sum_comm]
  have hcol : ∀ j : Fin n,
      (∑ i : Fin n,
        ‖(if σ j = i then (1 : ℂ) else 0) - (if τ j = i then (1 : ℂ) else 0)‖ ^ 2) =
      if σ j ≠ τ j then (2 : ℝ) else 0 := by
    intro j
    split_ifs with h
    · have hterm : ∀ i : Fin n,
          ‖(if σ j = i then (1 : ℂ) else 0) - (if τ j = i then (1 : ℂ) else 0)‖ ^ 2 =
          (if σ j = i then (1 : ℝ) else 0) + (if τ j = i then (1 : ℝ) else 0) := by
        intro i
        by_cases h1 : σ j = i
        · have h2 : τ j ≠ i := fun h2 => h (h1.trans h2.symm)
          simp [h1, h2]
        · by_cases h2 : τ j = i
          · simp [h1, h2]
          · simp [h1, h2]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib]
      norm_num
    · have heq : σ j = τ j := not_ne_iff.mp h
      simp [heq]
  simp_rw [hcol]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rfl

private lemma hsDist_permUnitaryHom {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    hsDist (permUnitaryHom σ) (permUnitaryHom τ) = Real.sqrt (2 * hammingDistNorm σ τ) := by
  unfold hsDist hammingDistNorm
  rw [sum_sq_norm_permUnitaryHom, mul_div_assoc]

theorem green_100.variants.sofic_isHyperlinear (G : Type*) [Group G] (hG : IsSofic G) :
    IsHyperlinear G := by
  intro F ε hε
  obtain ⟨n, θ, hmul, hone, hsep⟩ := hG F (ε ^ 2 / 2) (by positivity)
  refine ⟨n, fun g => permUnitaryHom (θ g), ?_, ?_, ?_⟩
  · intro g hg h hh hgh
    rw [← map_mul, hsDist_permUnitaryHom]
    have hlt : 2 * hammingDistNorm (θ g * θ h) (θ (g * h)) < ε ^ 2 := by
      have := hmul g hg h hh hgh
      linarith
    calc
      Real.sqrt (2 * hammingDistNorm (θ g * θ h) (θ (g * h))) < Real.sqrt (ε ^ 2) :=
        Real.sqrt_lt_sqrt (by linarith [hammingDistNorm_nonneg (θ g * θ h) (θ (g * h))]) hlt
      _ = ε := Real.sqrt_sq hε.le
  · intro h1
    rw [← map_one (permUnitaryHom (n := n)), hsDist_permUnitaryHom]
    have hlt : 2 * hammingDistNorm (θ 1) 1 < ε ^ 2 := by
      have := hone h1
      linarith
    calc
      Real.sqrt (2 * hammingDistNorm (θ 1) 1) < Real.sqrt (ε ^ 2) :=
        Real.sqrt_lt_sqrt (by linarith [hammingDistNorm_nonneg (θ 1) 1]) hlt
      _ = ε := Real.sqrt_sq hε.le
  · intro x hx y hy hxy
    rw [hsDist_permUnitaryHom]
    apply Real.le_sqrt_of_sq_le
    have := hsep x hx y hy hxy
    linarith

private lemma exists_finiteIndexNormalSubgroup_disjoint {G : Type*} [Group G]
    [Group.ResiduallyFinite G] (S : Finset G) (h1 : (1 : G) ∉ S) :
    ∃ N : FiniteIndexNormalSubgroup G, ∀ g ∈ S, g ∉ N := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨FiniteIndexNormalSubgroup.ofSubgroup ⊤, fun _ h => absurd h (Finset.notMem_empty _)⟩
  | @insert a s _ ih =>
    have ha : a ≠ 1 := fun h => h1 (h ▸ Finset.mem_insert_self a s)
    have hs : (1 : G) ∉ s := fun h => h1 (Finset.mem_insert_of_mem h)
    obtain ⟨H, hH⟩ := Group.exists_finiteIndexNormalSubgroup_notMem a ha
    obtain ⟨N, hN⟩ := ih hs
    refine ⟨H ⊓ N, fun g hg => ?_⟩
    rcases Finset.mem_insert.mp hg with rfl | hgs
    · exact fun hmem => hH hmem.1
    · exact fun hmem => hN g hgs hmem.2

theorem green_100.variants.residuallyFinite_isSofic (G : Type*) [Group G]
    [Group.ResiduallyFinite G] : IsSofic G := by
  classical
  intro F ε hε
  let S : Finset G := ((F ×ˢ F).filter (fun p => p.1 ≠ p.2)).image (fun p => p.1⁻¹ * p.2)
  have h1S : (1 : G) ∉ S := by
    simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_product, not_exists, not_and]
    intro p hp hinv
    exact hp.2 (eq_of_inv_mul_eq_one hinv)
  obtain ⟨N, hN⟩ := exists_finiteIndexNormalSubgroup_disjoint S h1S
  let Q := G ⧸ N.toSubgroup
  have : Fintype Q := Fintype.ofFinite Q
  let n : ℕ := Fintype.card Q
  have hn_pos : 0 < n := Fintype.card_pos_iff.mpr ⟨(1 : Q)⟩
  let e : Q ≃ Fin n := Fintype.equivFin Q
  let θ : G → Equiv.Perm (Fin n) :=
    fun g => e.symm.trans ((Equiv.mulLeft (QuotientGroup.mk g : Q)).trans e)
  have hθ_mul : ∀ g h : G, θ g * θ h = θ (g * h) := by
    intro g h
    apply Equiv.ext
    intro i
    change e ((QuotientGroup.mk g : Q) * e.symm (e ((QuotientGroup.mk h : Q) * e.symm i))) =
      e ((QuotientGroup.mk (g * h) : Q) * e.symm i)
    rw [Equiv.symm_apply_apply, ← mul_assoc, QuotientGroup.mk_mul]
  have hθ_one : θ 1 = 1 := by
    apply Equiv.ext
    intro i
    change e ((QuotientGroup.mk (1 : G) : Q) * e.symm i) = i
    rw [QuotientGroup.mk_one, one_mul, Equiv.apply_symm_apply]
  refine ⟨n, θ, ?_, ?_, ?_⟩
  · intro g _ h _ _
    rw [hθ_mul, hammingDistNorm_self]
    exact hε
  · intro _
    rw [hθ_one, hammingDistNorm_self]
    exact hε
  · intro x hx y hy hxy
    have hnotmem : x⁻¹ * y ∉ N := by
      apply hN
      simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_product]
      exact ⟨(x, y), ⟨⟨hx, hy⟩, hxy⟩, rfl⟩
    have hne : ∀ i : Fin n, θ x i ≠ θ y i := by
      intro i heq
      have hq : (QuotientGroup.mk x : Q) * e.symm i = (QuotientGroup.mk y : Q) * e.symm i :=
        e.injective heq
      have hmk : (QuotientGroup.mk x : Q) = (QuotientGroup.mk y : Q) := mul_right_cancel hq
      exact hnotmem (QuotientGroup.eq.mp hmk)
    have hdist : hammingDist (⇑(θ x)) (⇑(θ y)) = n := by
      unfold hammingDist
      rw [Finset.filter_true_of_mem (fun i _ => hne i), Finset.card_univ, Fintype.card_fin]
    unfold hammingDistNorm
    rw [hdist, div_self (Nat.cast_ne_zero.mpr hn_pos.ne')]
    norm_num

end Green100

