module

public import Mathlib
public import FormalConjecturesProofs.Erdos792FC

@[expose] public section

open scoped MatrixGroups InnerProductSpace
local notation "SL₂" p => SL(2, ZMod p)

namespace Green5

section GeneralGroupOps

variable {G : Type*} [Group G]

/-- Right-translation representation `(R g f)(x) = f(x * g)` on `L²(G)`. -/
private noncomputable def rightReg (g : G) :
    EuclideanSpace ℂ G →ₗ[ℂ] EuclideanSpace ℂ G where
  toFun f := WithLp.toLp 2 (fun x => f (x * g))
  map_add' _ _ := by ext x; rfl
  map_smul' _ _ := by ext x; rfl

@[simp]
private lemma rightReg_apply (g : G) (f : EuclideanSpace ℂ G) (x : G) :
    rightReg g f x = f (x * g) := rfl

private lemma rightReg_one (f : EuclideanSpace ℂ G) : rightReg (1 : G) f = f := by
  ext x; simp

private lemma rightReg_mul (g h : G) (f : EuclideanSpace ℂ G) :
    rightReg (g * h) f = rightReg g (rightReg h f) := by
  ext x; simp [mul_assoc]

/-- Left convolution operator `(A_S f)(x) = ∑ s ∈ S, f(s⁻¹ * x)` on `L²(G)`. -/
private noncomputable def convOp (S : Finset G) :
    EuclideanSpace ℂ G →ₗ[ℂ] EuclideanSpace ℂ G where
  toFun f := WithLp.toLp 2 (fun x => ∑ s ∈ S, f (s⁻¹ * x))
  map_add' f g := by
    ext x
    change ∑ s ∈ S, (f (s⁻¹ * x) + g (s⁻¹ * x)) = (∑ s ∈ S, f (s⁻¹ * x)) + ∑ s ∈ S, g (s⁻¹ * x)
    exact Finset.sum_add_distrib
  map_smul' c f := by
    ext x
    change ∑ s ∈ S, c * f (s⁻¹ * x) = c * ∑ s ∈ S, f (s⁻¹ * x)
    rw [Finset.mul_sum]

@[simp]
private lemma convOp_apply (S : Finset G) (f : EuclideanSpace ℂ G) (x : G) :
    convOp S f x = ∑ s ∈ S, f (s⁻¹ * x) := rfl

/-- Adjoint of `convOp S`: `(A_S* f)(x) = ∑ s ∈ S, f(s * x)`. -/
private noncomputable def convOpAdj (S : Finset G) :
    EuclideanSpace ℂ G →ₗ[ℂ] EuclideanSpace ℂ G where
  toFun f := WithLp.toLp 2 (fun x => ∑ s ∈ S, f (s * x))
  map_add' f g := by
    ext x
    change ∑ s ∈ S, (f (s * x) + g (s * x)) = (∑ s ∈ S, f (s * x)) + ∑ s ∈ S, g (s * x)
    exact Finset.sum_add_distrib
  map_smul' c f := by
    ext x
    change ∑ s ∈ S, c * f (s * x) = c * ∑ s ∈ S, f (s * x)
    rw [Finset.mul_sum]

@[simp]
private lemma convOpAdj_apply (S : Finset G) (f : EuclideanSpace ℂ G) (x : G) :
    convOpAdj S f x = ∑ s ∈ S, f (s * x) := rfl

private lemma convOp_comm_rightReg (S : Finset G) (g : G) (f : EuclideanSpace ℂ G) :
    convOp S (rightReg g f) = rightReg g (convOp S f) := by
  ext x; simp [mul_assoc]

private lemma convOpAdj_comm_rightReg (S : Finset G) (g : G) (f : EuclideanSpace ℂ G) :
    convOpAdj S (rightReg g f) = rightReg g (convOpAdj S f) := by
  ext x; simp [mul_assoc]

end GeneralGroupOps

section GeneralGroupInd

variable {G : Type*} [DecidableEq G]

/-- Indicator function `1_S` as a vector in `L²(G)`. -/
private noncomputable def indVec (S : Finset G) : EuclideanSpace ℂ G :=
  WithLp.toLp 2 (fun x => if x ∈ S then (1 : ℂ) else 0)

@[simp]
private lemma indVec_apply (S : Finset G) (x : G) :
    indVec S x = if x ∈ S then (1 : ℂ) else 0 := rfl

end GeneralGroupInd

section GeneralGroupFintype

variable {G : Type*} [Group G] [Fintype G]

private lemma inner_convOpAdj (S : Finset G) (f g : EuclideanSpace ℂ G) :
    ⟪convOpAdj S f, g⟫_ℂ = ⟪f, convOp S g⟫_ℂ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
    convOpAdj_apply, convOp_apply, star_sum, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  calc
    ∑ x : G, g x * star (f (s * x))
      = ∑ x : G, g (s⁻¹ * (s * x)) * star (f (s * x)) :=
        Finset.sum_congr rfl fun x _ => by simp
    _ = ∑ y : G, g (s⁻¹ * y) * star (f y) :=
        Equiv.sum_comp (Equiv.mulLeft s) (fun y : G => g (s⁻¹ * y) * star (f y))

private lemma inner_convOp_right (S : Finset G) (f g : EuclideanSpace ℂ G) :
    ⟪f, convOpAdj S g⟫_ℂ = ⟪convOp S f, g⟫_ℂ := by
  rw [← inner_conj_symm f (convOpAdj S g), inner_convOpAdj, inner_conj_symm]

/-- The zero-sum subspace `V₀ = {f ∈ L²(G) | ∑ x, f x = 0}`. -/
private noncomputable def zeroSumSubspace (G : Type*) [Group G] [Fintype G] :
    Submodule ℂ (EuclideanSpace ℂ G) :=
  LinearMap.ker
    ({ toFun := fun f : EuclideanSpace ℂ G => ∑ x : G, f x
       map_add' := fun f g => by
         change ∑ x : G, (f x + g x) = (∑ x : G, f x) + ∑ x : G, g x
         exact Finset.sum_add_distrib
       map_smul' := fun c f => by
         change ∑ x : G, c * f x = c * ∑ x : G, f x
         rw [Finset.mul_sum] } : EuclideanSpace ℂ G →ₗ[ℂ] ℂ)

private lemma mem_zeroSumSubspace {f : EuclideanSpace ℂ G} :
    f ∈ zeroSumSubspace G ↔ ∑ x : G, f x = 0 := Iff.rfl

private lemma rightReg_mem_zeroSum (g : G) {f : EuclideanSpace ℂ G}
    (hf : f ∈ zeroSumSubspace G) : rightReg g f ∈ zeroSumSubspace G := by
  rw [mem_zeroSumSubspace] at hf ⊢
  simpa [rightReg_apply] using (Equiv.sum_comp (Equiv.mulRight g) (fun x => f x)).trans hf

private lemma convOp_mem_zeroSum (S : Finset G) {f : EuclideanSpace ℂ G}
    (hf : f ∈ zeroSumSubspace G) : convOp S f ∈ zeroSumSubspace G := by
  rw [mem_zeroSumSubspace] at hf ⊢
  simp only [convOp_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun s _ => ?_
  exact (Equiv.sum_comp (Equiv.mulLeft s⁻¹) (fun x => f x)).trans hf

private lemma convOpAdj_mem_zeroSum (S : Finset G) {f : EuclideanSpace ℂ G}
    (hf : f ∈ zeroSumSubspace G) : convOpAdj S f ∈ zeroSumSubspace G := by
  rw [mem_zeroSumSubspace] at hf ⊢
  simp only [convOpAdj_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun s _ => ?_
  exact (Equiv.sum_comp (Equiv.mulLeft s) (fun x => f x)).trans hf

end GeneralGroupFintype

section GeneralGroup

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

omit [Group G] in
private lemma basisFun_apply_eq (x y : G) :
    (EuclideanSpace.basisFun G ℂ x) y = if y = x then (1 : ℂ) else 0 := by
  have hrepr : (EuclideanSpace.basisFun G ℂ x) y =
      ⟪EuclideanSpace.basisFun G ℂ y, EuclideanSpace.basisFun G ℂ x⟫_ℂ := by
    rw [← (EuclideanSpace.basisFun G ℂ).repr_apply_apply]
    rfl
  rw [hrepr]
  by_cases h : y = x
  · subst h
    simp only [↓reduceIte, inner_self_eq_norm_sq_to_K, (EuclideanSpace.basisFun G ℂ).orthonormal.1 y]
    simp
  · simp only [h, ↓reduceIte]
    exact (EuclideanSpace.basisFun G ℂ).orthonormal.2 h

private lemma norm_sq_convOpAdj_basisFun (S : Finset G) (x : G) :
    ‖convOpAdj S (EuclideanSpace.basisFun G ℂ x)‖ ^ 2 = (S.card : ℝ) := by
  have hparseval := (EuclideanSpace.basisFun G ℂ).sum_sq_norm_inner_right
    (convOpAdj S (EuclideanSpace.basisFun G ℂ x))
  rw [← hparseval]
  have hterm : ∀ y : G,
      ‖⟪EuclideanSpace.basisFun G ℂ y, convOpAdj S (EuclideanSpace.basisFun G ℂ x)⟫_ℂ‖ ^ 2 =
        if x * y⁻¹ ∈ S then (1 : ℝ) else 0 := by
    intro y
    rw [EuclideanSpace.basisFun_inner, convOpAdj_apply]
    have hsum : ∑ s ∈ S, (EuclideanSpace.basisFun G ℂ x) (s * y) =
        if x * y⁻¹ ∈ S then (1 : ℂ) else 0 := by
      have heq : ∀ s ∈ S,
          (EuclideanSpace.basisFun G ℂ x) (s * y) = if s = x * y⁻¹ then (1 : ℂ) else 0 := by
        intro s _
        simp only [basisFun_apply_eq, eq_mul_inv_iff_mul_eq]
      rw [Finset.sum_congr rfl heq, Finset.sum_ite_eq']
    rw [hsum]
    split_ifs <;> simp
  simp_rw [hterm]
  let e : G ≃ G := (Equiv.inv G).trans (Equiv.mulLeft x)
  have hbi : ∑ y : G, (if x * y⁻¹ ∈ S then (1 : ℝ) else 0) =
      ∑ z : G, (if z ∈ S then (1 : ℝ) else 0) :=
    Equiv.sum_comp e (fun z : G => if z ∈ S then (1 : ℝ) else 0)
  rw [hbi]
  simp

private lemma inner_indVec_convOp_eq_zero {S : Finset G}
    (hpf : IsProductFree (S : Set G)) :
    ⟪indVec S, convOp S (indVec S)⟫_ℂ = 0 := by
  rw [isProductFree_iff] at hpf
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
    convOp_apply, indVec_apply]
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hx : x ∈ S
  · simp only [hx, ↓reduceIte, star_one, mul_one]
    refine Finset.sum_eq_zero fun s hs => ?_
    have hnot : s⁻¹ * x ∉ S := by
      intro hmem
      have hprod : s * (s⁻¹ * x) ∉ (S : Set G) := hpf s hs (s⁻¹ * x) hmem
      rw [mul_inv_cancel_left] at hprod
      exact hprod hx
    simp [hnot]
  · simp [hx]

/--
Spectral bound on the zero-sum subspace `V₀`:
if every nonzero right-translation-invariant subspace `W ⊆ L²(G)` with no nonzero `G`-fixed
vector has dimension at least `d`, then there exists `lmax ≥ 0` with `d * lmax ≤ |G| * |S|`
and `‖convOp S v‖² ≤ lmax * ‖v‖²` for all `v ∈ V₀`.
-/
private lemma spectral_convOp_bound
    (hG_nt : Nontrivial G) (d : ℕ)
    (hrep : ∀ W : Submodule ℂ (EuclideanSpace ℂ G),
      W ≠ ⊥ →
      (∀ g : G, ∀ f ∈ W, rightReg g f ∈ W) →
      (∀ f ∈ W, (∀ g : G, rightReg g f = f) → f = 0) →
      d ≤ Module.finrank ℂ W)
    (S : Finset G) :
    ∃ lmax : ℝ, 0 ≤ lmax ∧
      (d : ℝ) * lmax ≤ (Fintype.card G : ℝ) * (S.card : ℝ) ∧
      ∀ v ∈ zeroSumSubspace G, ‖convOp S v‖ ^ 2 ≤ lmax * ‖v‖ ^ 2 := by
  -- Step 1: `V₀ = zeroSumSubspace G` is nontrivial, so `m = finrank ℂ V₀ > 0`.
  have hV0_nt : Nontrivial (zeroSumSubspace G) := by
    obtain ⟨g₁, g₂, hne⟩ := exists_pair_ne G
    let v : EuclideanSpace ℂ G :=
      EuclideanSpace.basisFun G ℂ g₁ - EuclideanSpace.basisFun G ℂ g₂
    have hv_mem : v ∈ zeroSumSubspace G := by
      rw [mem_zeroSumSubspace]
      change ∑ x : G, ((EuclideanSpace.basisFun G ℂ g₁) x -
        (EuclideanSpace.basisFun G ℂ g₂) x) = 0
      rw [Finset.sum_sub_distrib]
      simp_rw [basisFun_apply_eq]
      simp
    have hv_ne : v ≠ 0 := by
      intro hzero
      have h1 : v g₁ = 0 := by rw [hzero]; rfl
      change (EuclideanSpace.basisFun G ℂ g₁) g₁ -
        (EuclideanSpace.basisFun G ℂ g₂) g₁ = 0 at h1
      rw [basisFun_apply_eq, basisFun_apply_eq] at h1
      simp [hne] at h1
    exact ⟨⟨⟨v, hv_mem⟩, 0, fun h => hv_ne (congrArg Subtype.val h)⟩⟩
  set V₀ := zeroSumSubspace G
  set m := Module.finrank ℂ V₀
  have hm_pos : 0 < m := Module.finrank_pos
  have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
  -- Step 2: Define the positive self-adjoint operator `T₀ = (A_S* ∘ A_S)|_{V₀}`.
  let T : EuclideanSpace ℂ G →ₗ[ℂ] EuclideanSpace ℂ G := (convOpAdj S).comp (convOp S)
  have hT_inv : ∀ f ∈ V₀, T f ∈ V₀ := fun f hf =>
    convOpAdj_mem_zeroSum S (convOp_mem_zeroSum S hf)
  let T₀ := T.restrict hT_inv
  have hT_symm : T.IsSymmetric := fun u v => by
    simp only [T, LinearMap.comp_apply, inner_convOpAdj, inner_convOp_right]
  have hT₀_symm := hT_symm.restrict_invariant hT_inv
  -- Step 3: Spectral decomposition of `T₀` on `V₀`.
  let b : OrthonormalBasis (Fin m) ℂ V₀ := hT₀_symm.eigenvectorBasis rfl
  let μ : Fin m → ℝ := hT₀_symm.eigenvalues rfl
  have hb_apply : ∀ i : Fin m, T₀ (b i) = (μ i : ℂ) • b i :=
    hT₀_symm.apply_eigenvectorBasis rfl
  have hμ_eq : ∀ i : Fin m, μ i = ‖convOp S (b i : EuclideanSpace ℂ G)‖ ^ 2 := by
    intro i
    have h1 : ⟪b i, T₀ (b i)⟫_ℂ = (μ i : ℂ) := by
      rw [hb_apply i, Submodule.coe_inner, Submodule.coe_smul, inner_smul_right]
      have hnorm : ⟪(b i : EuclideanSpace ℂ G), (b i : EuclideanSpace ℂ G)⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K]
        have h1 : ‖(b i : EuclideanSpace ℂ G)‖ = 1 := b.orthonormal.1 i
        rw [h1]
        simp
      rw [hnorm, mul_one]
    have h2 : ⟪b i, T₀ (b i)⟫_ℂ = ((‖convOp S (b i : EuclideanSpace ℂ G)‖ ^ 2 : ℝ) : ℂ) := by
      change ⟪(b i : EuclideanSpace ℂ G),
        convOpAdj S (convOp S (b i : EuclideanSpace ℂ G))⟫_ℂ = _
      rw [inner_convOp_right, inner_self_eq_norm_sq_to_K]
      simp
    exact Complex.ofReal_injective (h1.symm.trans h2)
  have hμ_nonneg : ∀ i : Fin m, 0 ≤ μ i := fun i => by rw [hμ_eq i]; positivity
  -- Step 4: Trace / Hilbert-Schmidt bound `∑ i, μ i ≤ |G| * |S|` via Bessel's inequality.
  have htrace : ∑ i : Fin m, μ i ≤ (Fintype.card G : ℝ) * (S.card : ℝ) := by
    let e := EuclideanSpace.basisFun G ℂ
    have hb_orth : Orthonormal ℂ (fun i : Fin m => (b i : EuclideanSpace ℂ G)) :=
      ⟨fun i => b.orthonormal.1 i, fun i j hij => b.orthonormal.2 hij⟩
    have hstep1 : ∀ i : Fin m,
        μ i = ∑ x : G, ‖⟪(b i : EuclideanSpace ℂ G), convOpAdj S (e x)⟫_ℂ‖ ^ 2 := by
      intro i
      rw [hμ_eq i, ← e.sum_sq_norm_inner_right (convOp S (b i : EuclideanSpace ℂ G))]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← inner_convOpAdj, ← inner_conj_symm, RCLike.norm_conj]
    simp_rw [hstep1]
    rw [Finset.sum_comm]
    calc
      ∑ x : G, ∑ i : Fin m, ‖⟪(b i : EuclideanSpace ℂ G), convOpAdj S (e x)⟫_ℂ‖ ^ 2
        ≤ ∑ x : G, ‖convOpAdj S (e x)‖ ^ 2 :=
          Finset.sum_le_sum fun x _ => hb_orth.sum_inner_products_le (convOpAdj S (e x))
      _ = ∑ _x : G, (S.card : ℝ) :=
          Finset.sum_congr rfl fun x _ => norm_sq_convOpAdj_basisFun S x
      _ = (Fintype.card G : ℝ) * (S.card : ℝ) := by simp
  -- Step 5: Let `lmax` be the top eigenvalue of `T₀` and `W` its eigenspace in `L²(G)`.
  set lmax : ℝ := Finset.univ.sup' Finset.univ_nonempty μ
  have hμ_le : ∀ i : Fin m, μ i ≤ lmax := fun i =>
    Finset.le_sup' μ (Finset.mem_univ i)
  let I : Finset (Fin m) := Finset.univ.filter (fun i => μ i = lmax)
  let W_sub : Submodule ℂ V₀ := Module.End.eigenspace T₀ (lmax : ℂ)
  let W : Submodule ℂ (EuclideanSpace ℂ G) := W_sub.map V₀.subtype
  have hW_ne : W ≠ ⊥ := by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty μ
    have hi₀' : μ i₀ = lmax := hi₀.symm
    have hmem : b i₀ ∈ W_sub := by
      dsimp only [W_sub]
      rw [Module.End.mem_eigenspace_iff, hb_apply i₀, hi₀']
    have hne0 : (b i₀ : EuclideanSpace ℂ G) ≠ 0 := by
      intro h0
      have hn1 : ‖(b i₀ : EuclideanSpace ℂ G)‖ = 1 := b.orthonormal.1 i₀
      rw [h0, norm_zero] at hn1
      norm_num at hn1
    intro hbot
    have hmemW : (b i₀ : EuclideanSpace ℂ G) ∈ W := ⟨b i₀, hmem, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmemW
    exact hne0 hmemW
  have hW_inv : ∀ g : G, ∀ f ∈ W, rightReg g f ∈ W := by
    rintro g _ ⟨u, hu, rfl⟩
    refine ⟨⟨rightReg g (u : EuclideanSpace ℂ G), rightReg_mem_zeroSum g u.2⟩, ?_, rfl⟩
    simp only [W_sub, SetLike.mem_coe, Module.End.mem_eigenspace_iff] at hu ⊢
    apply Subtype.ext
    change T (rightReg g (u : EuclideanSpace ℂ G)) =
      (lmax : ℂ) • rightReg g (u : EuclideanSpace ℂ G)
    have hcomm : T (rightReg g (u : EuclideanSpace ℂ G)) =
        rightReg g (T (u : EuclideanSpace ℂ G)) := by
      simp only [T, LinearMap.comp_apply, convOp_comm_rightReg, convOpAdj_comm_rightReg]
    have hu_val : T (u : EuclideanSpace ℂ G) = (lmax : ℂ) • (u : EuclideanSpace ℂ G) :=
      congrArg Subtype.val hu
    rw [hcomm, hu_val, map_smul]
  have hW_nofix : ∀ f ∈ W, (∀ g : G, rightReg g f = f) → f = 0 := by
    rintro _ ⟨u, _, rfl⟩ hfix
    have hconst : ∀ g : G, (u : EuclideanSpace ℂ G) g = (u : EuclideanSpace ℂ G) 1 := by
      intro g
      have hg := congrArg (fun h : EuclideanSpace ℂ G => h 1) (hfix g)
      simpa [rightReg_apply] using hg
    have hsum : ∑ g : G, (u : EuclideanSpace ℂ G) g = 0 := u.2
    simp_rw [hconst] at hsum
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    have hcard_ne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have h1 : (u : EuclideanSpace ℂ G) 1 = 0 := (mul_eq_zero.mp hsum).resolve_left hcard_ne
    ext g
    change (u : EuclideanSpace ℂ G) g = 0
    rw [hconst g, h1]
  -- Step 6: Multiplicity bound `d ≤ finrank ℂ W ≤ I.card`, hence `d * lmax ≤ |G| * |S|`.
  have hd_le_W : d ≤ Module.finrank ℂ W := hrep W hW_ne hW_inv hW_nofix
  have hW_le_I : Module.finrank ℂ W ≤ I.card := by
    have hfin_eq : Module.finrank ℂ W = Module.finrank ℂ W_sub :=
      (Submodule.equivMapOfInjective V₀.subtype V₀.injective_subtype W_sub).finrank_eq.symm
    rw [hfin_eq]
    have hsub : W_sub ≤ Submodule.span ℂ ((I.image b : Finset V₀) : Set V₀) := by
      intro v hv
      dsimp only [W_sub] at hv
      rw [Module.End.mem_eigenspace_iff] at hv
      rw [← b.sum_repr' v]
      have hzero : ∀ i : Fin m, i ∉ I → ⟪b i, v⟫_ℂ = 0 := by
        intro i hi
        have hne_μ : μ i ≠ lmax := by simpa [I] using hi
        have h1 : (lmax : ℂ) * ⟪b i, v⟫_ℂ = ⟪b i, T₀ v⟫_ℂ := by
          rw [hv]
          simp only [Submodule.coe_inner, Submodule.coe_smul, inner_smul_right]
        have h2 : ⟪b i, T₀ v⟫_ℂ = (μ i : ℂ) * ⟪b i, v⟫_ℂ := by
          rw [← hT₀_symm, hb_apply i]
          simp only [Submodule.coe_inner, Submodule.coe_smul, inner_smul_left,
            Complex.conj_ofReal]
        have h3 : ((lmax : ℂ) - (μ i : ℂ)) * ⟪b i, v⟫_ℂ = 0 := by
          linear_combination h1.trans h2
        have hdiff : (lmax : ℂ) - (μ i : ℂ) ≠ 0 := by
          intro h
          exact hne_μ (Complex.ofReal_injective (sub_eq_zero.mp h).symm)
        exact (mul_eq_zero.mp h3).resolve_left hdiff
      have hsum_eq : ∑ i : Fin m, ⟪b i, v⟫_ℂ • b i = ∑ i ∈ I, ⟪b i, v⟫_ℂ • b i := by
        symm
        refine Finset.sum_subset (Finset.subset_univ I) fun i _ hi => ?_
        rw [hzero i hi, zero_smul]
      rw [hsum_eq]
      refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem b hi))
    calc
      Module.finrank ℂ W_sub
        ≤ Module.finrank ℂ (Submodule.span ℂ ((I.image b : Finset V₀) : Set V₀)) :=
          Submodule.finrank_mono hsub
      _ ≤ (I.image b).card := by
          simpa using finrank_span_le_card ((I.image b : Finset V₀) : Set V₀)
      _ ≤ I.card := Finset.card_image_le
  have hd_le_I : d ≤ I.card := hd_le_W.trans hW_le_I
  have hlmax_nonneg : 0 ≤ lmax := (hμ_nonneg ⟨0, hm_pos⟩).trans (hμ_le ⟨0, hm_pos⟩)
  have hdlmax_le : (d : ℝ) * lmax ≤ (Fintype.card G : ℝ) * (S.card : ℝ) := by
    calc
      (d : ℝ) * lmax
        ≤ (I.card : ℝ) * lmax := by gcongr
      _ = ∑ _i ∈ I, lmax := by simp
      _ = ∑ i ∈ I, μ i := Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2.symm
      _ ≤ ∑ i : Fin m, μ i := Finset.sum_le_univ_sum_of_nonneg hμ_nonneg
      _ ≤ (Fintype.card G : ℝ) * (S.card : ℝ) := htrace
  -- Step 7: Operator norm bound `‖convOp S v‖² ≤ lmax * ‖v‖²` for every `v : V₀`.
  refine ⟨lmax, hlmax_nonneg, hdlmax_le, fun v hv => ?_⟩
  let v₀ : V₀ := ⟨v, hv⟩
  have hinner : ⟪v₀, T₀ v₀⟫_ℂ = ((‖convOp S v‖ ^ 2 : ℝ) : ℂ) := by
    change ⟪v, convOpAdj S (convOp S v)⟫_ℂ = _
    rw [inner_convOp_right, inner_self_eq_norm_sq_to_K]
    simp
  have hexpand : ⟪v₀, T₀ v₀⟫_ℂ = ∑ i : Fin m, ((μ i * ‖⟪b i, v₀⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    have hTv : T₀ v₀ = ∑ i : Fin m, (⟪b i, v₀⟫_ℂ * (μ i : ℂ)) • b i := by
      conv_lhs => rw [← b.sum_repr' v₀]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, hb_apply i, smul_smul]
    rw [hTv, Submodule.coe_inner, Submodule.coe_sum, inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Submodule.coe_smul, inner_smul_right, ← Submodule.coe_inner, ← inner_conj_symm v₀ (b i)]
    have hmul : ⟪b i, v₀⟫_ℂ * (starRingEnd ℂ) ⟪b i, v₀⟫_ℂ =
        ((‖⟪b i, v₀⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast at hmul ⊢
    linear_combination (μ i : ℂ) * hmul
  have hnorm_eq : ‖convOp S v‖ ^ 2 = ∑ i : Fin m, μ i * ‖⟪b i, v₀⟫_ℂ‖ ^ 2 := by
    apply Complex.ofReal_injective
    rw [← hinner, hexpand, Complex.ofReal_sum]
  rw [hnorm_eq]
  calc
    ∑ i : Fin m, μ i * ‖⟪b i, v₀⟫_ℂ‖ ^ 2
      ≤ ∑ i : Fin m, lmax * ‖⟪b i, v₀⟫_ℂ‖ ^ 2 :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_right (hμ_le i) (sq_nonneg _)
    _ = lmax * ∑ i : Fin m, ‖⟪b i, v₀⟫_ℂ‖ ^ 2 := by rw [← Finset.mul_sum]
    _ = lmax * ‖v₀‖ ^ 2 := by rw [b.sum_sq_norm_inner_right v₀]
    _ = lmax * ‖v‖ ^ 2 := rfl

/--
Abstract Gowers product-free bound on a finite group `G`:
if every nonzero right-translation-invariant subspace `W ⊆ L²(G)` with no nonzero `G`-fixed
vector has dimension at least `d`, then every product-free `S ⊆ G` satisfies `d * |S|³ ≤ |G|³`.
-/
private theorem gowers_product_free_bound
    (hG_nt : Nontrivial G) (d : ℕ) (hd : 0 < d)
    (hrep : ∀ W : Submodule ℂ (EuclideanSpace ℂ G),
      W ≠ ⊥ →
      (∀ g : G, ∀ f ∈ W, rightReg g f ∈ W) →
      (∀ f ∈ W, (∀ g : G, rightReg g f = f) → f = 0) →
      d ≤ Module.finrank ℂ W)
    (S : Finset G) (hpf : IsProductFree (S : Set G)) :
    (d : ℝ) * (S.card : ℝ) ^ 3 ≤ (Fintype.card G : ℝ) ^ 3 := by
  by_cases hS : S.card = 0
  · simp [hS]
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS)
  have hn_pos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨lmax, hlmax_nonneg, hdlmax_le, hop_bound⟩ :=
    spectral_convOp_bound hG_nt d hrep S
  -- Decompose `1_S = c · 1 + f₀` with `f₀ ∈ zeroSumSubspace G` and apply Cauchy-Schwarz.
  let c : ℝ := (S.card : ℝ) / (Fintype.card G : ℝ)
  let constC : EuclideanSpace ℂ G := WithLp.toLp 2 (fun _ => (c : ℂ))
  let f₀ : EuclideanSpace ℂ G := indVec S - constC
  have hf₀_mem : f₀ ∈ zeroSumSubspace G := by
    rw [mem_zeroSumSubspace]
    change ∑ x : G, ((if x ∈ S then (1 : ℂ) else 0) - (c : ℂ)) = 0
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, c]
    push_cast
    have hn_ne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp [hn_ne]
    ring
  have hAconst : convOp S constC = WithLp.toLp 2 (fun _ => ((S.card : ℝ) * c : ℂ)) := by
    ext x
    simp [convOp_apply, constC]
  have hinner_const_Af0 : ⟪constC, convOp S f₀⟫_ℂ = 0 := by
    have hAf0 : ∑ x : G, convOp S f₀ x = 0 := convOp_mem_zeroSum S hf₀_mem
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
      constC, Complex.star_def, Complex.conj_ofReal]
    rw [← Finset.sum_mul, hAf0, zero_mul]
  have hinner_f0_Aconst : ⟪f₀, convOp S constC⟫_ℂ = 0 := by
    have hf0_sum : ∑ x : G, f₀ x = 0 := hf₀_mem
    rw [hAconst]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply]
    rw [← Finset.mul_sum, ← star_sum, hf0_sum, star_zero, mul_zero]
  have hinner_const_Aconst :
      ⟪constC, convOp S constC⟫_ℂ = (((S.card : ℝ) ^ 3 / (Fintype.card G : ℝ) : ℝ) : ℂ) := by
    rw [hAconst]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
      constC, Complex.star_def, Complex.conj_ofReal,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp only [c]
    push_cast
    have hn_ne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp [hn_ne]
  have hinner_f0 :
      ⟪f₀, convOp S f₀⟫_ℂ = -(((S.card : ℝ) ^ 3 / (Fintype.card G : ℝ) : ℝ) : ℂ) := by
    have hsplit : indVec S = constC + f₀ := by simp [f₀]
    have h0 := inner_indVec_convOp_eq_zero hpf
    rw [hsplit, map_add, inner_add_left, inner_add_right, inner_add_right,
      hinner_const_Af0, hinner_f0_Aconst, hinner_const_Aconst] at h0
    linear_combination h0
  have hnorm_f0_sq : ‖f₀‖ ^ 2 ≤ (S.card : ℝ) := by
    have horth : ⟪constC, f₀⟫_ℂ = 0 := by
      have hf0_sum : ∑ x : G, f₀ x = 0 := hf₀_mem
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
        constC, Complex.star_def, Complex.conj_ofReal]
      rw [← Finset.sum_mul, hf0_sum, zero_mul]
    have hpyth : ‖indVec S‖ ^ 2 = ‖constC‖ ^ 2 + ‖f₀‖ ^ 2 := by
      have hsplit : indVec S = constC + f₀ := by simp [f₀]
      have hre : RCLike.re ⟪constC, f₀⟫_ℂ = 0 := by rw [horth]; simp
      rw [hsplit, norm_add_sq (𝕜 := ℂ), hre]
      ring
    have hind_norm : ‖indVec S‖ ^ 2 = (S.card : ℝ) := by
      rw [← (EuclideanSpace.basisFun G ℂ).sum_sq_norm_inner_right (indVec S)]
      have hterm : ∀ x : G,
          ‖⟪EuclideanSpace.basisFun G ℂ x, indVec S⟫_ℂ‖ ^ 2 =
            if x ∈ S then (1 : ℝ) else 0 := fun x => by
        rw [EuclideanSpace.basisFun_inner, indVec_apply]
        by_cases hx : x ∈ S <;> simp [hx]
      simp_rw [hterm]
      simp
    linarith [sq_nonneg ‖constC‖]
  -- Combine Cauchy-Schwarz, operator bound, and `d * lmax ≤ n * |S|`.
  have hcs : (S.card : ℝ) ^ 3 / (Fintype.card G : ℝ) ≤ ‖f₀‖ * ‖convOp S f₀‖ := by
    have hnorm_eq : ‖⟪f₀, convOp S f₀⟫_ℂ‖ = (S.card : ℝ) ^ 3 / (Fintype.card G : ℝ) := by
      rw [hinner_f0, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [← hnorm_eq]
    exact norm_inner_le_norm f₀ (convOp S f₀)
  have hcs_sq : ((S.card : ℝ) ^ 3 / (Fintype.card G : ℝ)) ^ 2 ≤
      lmax * (S.card : ℝ) ^ 2 := by
    have h1 : ((S.card : ℝ) ^ 3 / (Fintype.card G : ℝ)) ^ 2 ≤
        (‖f₀‖ * ‖convOp S f₀‖) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hcs 2
    have h2 : (‖f₀‖ * ‖convOp S f₀‖) ^ 2 = ‖f₀‖ ^ 2 * ‖convOp S f₀‖ ^ 2 := by ring
    have h3 : ‖convOp S f₀‖ ^ 2 ≤ lmax * ‖f₀‖ ^ 2 := hop_bound f₀ hf₀_mem
    calc
      ((S.card : ℝ) ^ 3 / (Fintype.card G : ℝ)) ^ 2
        ≤ ‖f₀‖ ^ 2 * ‖convOp S f₀‖ ^ 2 := by linarith
      _ ≤ ‖f₀‖ ^ 2 * (lmax * ‖f₀‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
      _ = lmax * (‖f₀‖ ^ 2) ^ 2 := by ring
      _ ≤ lmax * (S.card : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (sq_nonneg _) hnorm_f0_sq 2) hlmax_nonneg
  have h6 : (d : ℝ) * (S.card : ℝ) ^ 6 ≤ (Fintype.card G : ℝ) ^ 3 * (S.card : ℝ) ^ 3 := by
    have hmul : (d : ℝ) * (Fintype.card G : ℝ) ^ 2 *
        ((S.card : ℝ) ^ 3 / (Fintype.card G : ℝ)) ^ 2 ≤
        (d : ℝ) * (Fintype.card G : ℝ) ^ 2 * (lmax * (S.card : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hcs_sq (by positivity)
    have hlhs : (d : ℝ) * (Fintype.card G : ℝ) ^ 2 *
        ((S.card : ℝ) ^ 3 / (Fintype.card G : ℝ)) ^ 2 =
        (d : ℝ) * (S.card : ℝ) ^ 6 := by
      field_simp [hn_pos.ne']
    have hrhs : (d : ℝ) * (Fintype.card G : ℝ) ^ 2 * (lmax * (S.card : ℝ) ^ 2) =
        ((d : ℝ) * lmax) * ((Fintype.card G : ℝ) ^ 2 * (S.card : ℝ) ^ 2) := by ring
    rw [hlhs, hrhs] at hmul
    calc
      (d : ℝ) * (S.card : ℝ) ^ 6
        ≤ ((d : ℝ) * lmax) * ((Fintype.card G : ℝ) ^ 2 * (S.card : ℝ) ^ 2) := hmul
      _ ≤ ((Fintype.card G : ℝ) * (S.card : ℝ)) *
          ((Fintype.card G : ℝ) ^ 2 * (S.card : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hdlmax_le (by positivity)
      _ = (Fintype.card G : ℝ) ^ 3 * (S.card : ℝ) ^ 3 := by ring
  nlinarith [pow_pos hS_pos 3]

end GeneralGroup

section SL2Frobenius

variable {p : ℕ} [Fact p.Prime]

private lemma sl2_det_eq_one (g : SL₂ p) :
    g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
  rw [← Matrix.det_fin_two]
  exact g.2

/-- Upper unipotent matrix `[[1, a], [0, 1]] ∈ SL₂(𝔽_p)`. -/
private def slU (a : ZMod p) : SL₂ p :=
  ⟨!![1, a; 0, 1], by simp [Matrix.det_fin_two]⟩

/-- Lower unipotent matrix `[[1, 0], [a, 1]] ∈ SL₂(𝔽_p)`. -/
private def slL (a : ZMod p) : SL₂ p :=
  ⟨!![1, 0; a, 1], by simp [Matrix.det_fin_two]⟩

/-- Weyl element `[[0, -1], [1, 0]] ∈ SL₂(𝔽_p)`. -/
private def slW : SL₂ p :=
  ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩

/-- Diagonal torus element `[[t, 0], [0, t⁻¹]] ∈ SL₂(𝔽_p)`. -/
private def slH (t : (ZMod p)ˣ) : SL₂ p :=
  ⟨!![(t : ZMod p), 0; 0, ((t⁻¹ : (ZMod p)ˣ) : ZMod p)], by
    rw [Matrix.det_fin_two]
    change (t : ZMod p) * ((t⁻¹ : (ZMod p)ˣ) : ZMod p) - 0 * 0 = 1
    rw [mul_zero, sub_zero, ← Units.val_mul, mul_inv_cancel, Units.val_one]⟩

private lemma slU_zero : slU (0 : ZMod p) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [slU]

private lemma slL_zero : slL (0 : ZMod p) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [slL]

private lemma slU_add (a b : ZMod p) : slU (a + b) = slU a * slU b := by
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul]
  fin_cases i <;> fin_cases j <;> simp [slU, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

private lemma slL_add (a b : ZMod p) : slL (a + b) = slL a * slL b := by
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul]
  fin_cases i <;> fin_cases j <;> simp [slL, Matrix.mul_apply, Fin.sum_univ_two]

private lemma slU_natCast (n : ℕ) : slU (n : ZMod p) = (slU (1 : ZMod p)) ^ n := by
  induction n with
  | zero => simp [slU_zero]
  | succ k ih => rw [Nat.cast_succ, slU_add, ih, pow_succ]

private lemma slW_conj_slU (a : ZMod p) :
    (slW : SL₂ p) * slU a * slW⁻¹ = slL (-a) := by
  rw [mul_inv_eq_iff_eq_mul]
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
  fin_cases i <;> fin_cases j <;> simp [slW, slU, slL, Matrix.mul_apply, Fin.sum_univ_two]

private lemma slH_conj_slU (t : (ZMod p)ˣ) (a : ZMod p) :
    slH t * slU a * (slH t)⁻¹ = slU ((t : ZMod p) ^ 2 * a) := by
  rw [mul_inv_eq_iff_eq_mul]
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j
  · change (t : ZMod p) * 1 + 0 * 0 = 1 * (t : ZMod p) + (t : ZMod p) ^ 2 * a * 0
    ring
  · change (t : ZMod p) * a + 0 * 1 =
      1 * 0 + (t : ZMod p) ^ 2 * a * ((t⁻¹ : (ZMod p)ˣ) : ZMod p)
    have ht : (t : ZMod p) * ((t⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    calc
      (t : ZMod p) * a + 0 * 1
        = (t : ZMod p) * a * ((t : ZMod p) * ((t⁻¹ : (ZMod p)ˣ) : ZMod p)) := by
          rw [ht]; ring
      _ = 1 * 0 + (t : ZMod p) ^ 2 * a * ((t⁻¹ : (ZMod p)ˣ) : ZMod p) := by ring
  · change (0 : ZMod p) * 1 + ((t⁻¹ : (ZMod p)ˣ) : ZMod p) * 0 = 0 * (t : ZMod p) + 1 * 0
    ring
  · change (0 : ZMod p) * a + ((t⁻¹ : (ZMod p)ˣ) : ZMod p) * 1 =
      0 * 0 + 1 * ((t⁻¹ : (ZMod p)ˣ) : ZMod p)
    ring

private lemma sl2_decomp_of_c_ne_zero (g : SL₂ p) (hc : g.1 1 0 ≠ 0) :
    ∃ x y z : ZMod p, g = slU x * slL y * slU z := by
  set a := g.1 0 0
  set b := g.1 0 1
  set c := g.1 1 0
  set d := g.1 1 1
  have hdet : a * d - b * c = 1 := sl2_det_eq_one g
  refine ⟨(a - 1) * c⁻¹, c, (d - 1) * c⁻¹, ?_⟩
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, slU, slL, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  · change a = (1 * 1 + (a - 1) * c⁻¹ * c) * 1 + (1 * 0 + (a - 1) * c⁻¹ * 1) * 0
    field_simp [hc]; ring
  · change b = (1 * 1 + (a - 1) * c⁻¹ * c) * ((d - 1) * c⁻¹) + (1 * 0 + (a - 1) * c⁻¹ * 1) * 1
    field_simp [hc]
    linear_combination -hdet
  · change c = (0 * 1 + 1 * c) * 1 + (0 * 0 + 1 * 1) * 0
    ring
  · change d = (0 * 1 + 1 * c) * ((d - 1) * c⁻¹) + (0 * 0 + 1 * 1) * 1
    field_simp [hc]; ring

/-- Every element of `SL₂(𝔽_p)` is a product of at most four unipotent elements `slU`, `slL`. -/
private lemma sl2_decomp (g : SL₂ p) :
    (∃ x y z : ZMod p, g = slU x * slL y * slU z) ∨
    (∃ x y z : ZMod p, g = slL (-1) * (slU x * slL y * slU z)) := by
  by_cases hc : g.1 1 0 ≠ 0
  · exact Or.inl (sl2_decomp_of_c_ne_zero g hc)
  · push Not at hc
    right
    have ha : g.1 0 0 ≠ 0 := by
      have hdet := sl2_det_eq_one g
      rw [hc, mul_zero, sub_zero] at hdet
      exact left_ne_zero_of_mul_eq_one hdet
    have hc' : (slL (1 : ZMod p) * g).1 1 0 ≠ 0 := by
      have hval : (slL (1 : ZMod p) * g).1 1 0 = g.1 0 0 := by
        rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
        simp [slL, hc]
      rw [hval]
      exact ha
    obtain ⟨x, y, z, hxyz⟩ := sl2_decomp_of_c_ne_zero (slL (1 : ZMod p) * g) hc'
    refine ⟨x, y, z, ?_⟩
    calc
      g = slL (-1) * (slL 1 * g) := by
        rw [← mul_assoc, ← slL_add, neg_add_cancel, slL_zero, one_mul]
      _ = slL (-1) * (slU x * slL y * slU z) := by rw [hxyz]

/-- Additive character `χ_p(a) = exp(2πi · a.val / p)` on `ZMod p`. -/
private noncomputable def addCharP (p : ℕ) (a : ZMod p) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (a.val : ℂ) / (p : ℂ))

private lemma addCharP_zero : addCharP p 0 = 1 := by
  simp [addCharP]

private lemma addCharP_add (a b : ZMod p) :
    addCharP p (a + b) = addCharP p a * addCharP p b := by
  simp only [addCharP, ← Complex.exp_add]
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pos.ne'
  have hval : (a + b).val + p * ((a.val + b.val) / p) = a.val + b.val := by
    rw [ZMod.val_add]
    exact Nat.mod_add_div (a.val + b.val) p
  have hvalC : ((a.val : ℂ) + (b.val : ℂ)) =
      ((a + b).val : ℂ) + (p : ℂ) * (((a.val + b.val) / p : ℕ) : ℂ) := by
    exact_mod_cast hval.symm
  have harg : 2 * Real.pi * Complex.I * (a.val : ℂ) / (p : ℂ) +
      2 * Real.pi * Complex.I * (b.val : ℂ) / (p : ℂ) =
      2 * Real.pi * Complex.I * ((a + b).val : ℂ) / (p : ℂ) +
      (((a.val + b.val) / p : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    have h1 : 2 * Real.pi * Complex.I * (a.val : ℂ) / (p : ℂ) +
        2 * Real.pi * Complex.I * (b.val : ℂ) / (p : ℂ) =
        2 * Real.pi * Complex.I * ((a.val : ℂ) + (b.val : ℂ)) / (p : ℂ) := by ring
    rw [h1, hvalC]
    field_simp [hp_ne]
  rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

private lemma addCharP_eq_one_iff (a : ZMod p) : addCharP p a = 1 ↔ a = 0 := by
  constructor
  · intro h
    rw [addCharP, Complex.exp_eq_one_iff] at h
    obtain ⟨k, hk⟩ := h
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
    have h2pi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hdiv : ((a.val : ℂ) / (p : ℂ)) = (k : ℂ) := by
      apply mul_left_cancel₀ h2pi_ne
      calc
        2 * ↑Real.pi * Complex.I * ((a.val : ℂ) / (p : ℂ))
          = 2 * ↑Real.pi * Complex.I * (a.val : ℂ) / (p : ℂ) := by ring
        _ = (k : ℂ) * (2 * ↑Real.pi * Complex.I) := hk
        _ = 2 * ↑Real.pi * Complex.I * (k : ℂ) := by ring
    have hreal : (a.val : ℝ) / (p : ℝ) = (k : ℝ) :=
      Complex.ofReal_injective (by push_cast; exact hdiv)
    have hlt : (a.val : ℝ) < (p : ℝ) := Nat.cast_lt.mpr (ZMod.val_lt a)
    have hge : (0 : ℝ) ≤ (a.val : ℝ) / (p : ℝ) := by positivity
    have hlt1 : (a.val : ℝ) / (p : ℝ) < 1 := (div_lt_one hp_pos).mpr hlt
    rw [hreal] at hge hlt1
    have hk0 : k = 0 := by
      have hk_ge : (0 : ℤ) ≤ k := by exact_mod_cast hge
      have hk_lt : k < 1 := by exact_mod_cast hlt1
      omega
    have ha0 : a.val = 0 := by
      rw [hk0, Int.cast_zero, div_eq_zero_iff] at hreal
      exact Nat.cast_eq_zero.mp (hreal.resolve_right hp_pos.ne')
    exact (ZMod.val_eq_zero a).mp ha0
  · rintro rfl
    exact addCharP_zero

private lemma addCharP_injective : Function.Injective (addCharP p) := by
  intro a b hab
  have h1 : addCharP p (a - b) * addCharP p b = 1 * addCharP p b := by
    rw [← addCharP_add, sub_add_cancel, hab, one_mul]
  have hne : addCharP p b ≠ 0 := Complex.exp_ne_zero _
  have h2 : addCharP p (a - b) = 1 := mul_right_cancel₀ hne h1
  exact sub_eq_zero.mp ((addCharP_eq_one_iff (a - b)).mp h2)

private lemma sum_addCharP_mul (j : ZMod p) :
    ∑ k : ZMod p, addCharP p (-k * j) = if j = 0 then (p : ℂ) else 0 := by
  by_cases hj : j = 0
  · subst hj
    simp [addCharP_zero, ZMod.card]
  · simp only [hj, ↓reduceIte]
    set S := ∑ k : ZMod p, addCharP p (-k * j)
    have hshift : S = addCharP p (-j) * S := by
      have h1 : S = ∑ k : ZMod p, addCharP p (-(k + 1) * j) :=
        (Equiv.sum_comp (Equiv.addRight (1 : ZMod p))
          (fun k : ZMod p => addCharP p (-k * j))).symm
      conv_lhs => rw [h1]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have heq : -(k + 1) * j = -j + -k * j := by ring
      rw [heq, addCharP_add]
    have hne1 : addCharP p (-j) ≠ 1 :=
      mt (addCharP_eq_one_iff (-j)).mp (neg_ne_zero.mpr hj)
    have hmul : (1 - addCharP p (-j)) * S = 0 := by linear_combination hshift
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne1.symm)

/-- The finite set of nonzero squares in `ZMod p`. -/
private def nonzeroSquares (p : ℕ) [Fact p.Prime] : Finset (ZMod p) :=
  Finset.univ.image (fun t : (ZMod p)ˣ => (t : ZMod p) ^ 2)

private lemma one_mem_nonzeroSquares : (1 : ZMod p) ∈ nonzeroSquares p := by
  rw [nonzeroSquares, Finset.mem_image]
  exact ⟨1, Finset.mem_univ _, by simp⟩

private lemma nonzeroSquares_card_pos : 0 < (nonzeroSquares p).card :=
  Finset.card_pos.mpr ⟨1, one_mem_nonzeroSquares⟩

private lemma pred_le_two_mul_nonzeroSquares_card :
    p - 1 ≤ 2 * (nonzeroSquares p).card := by
  have hcard_units : Fintype.card (ZMod p)ˣ = p - 1 := by
    have h := Fintype.card_units (ZMod p)
    rw [ZMod.card p] at h
    omega
  rw [← hcard_units]
  let f : (ZMod p)ˣ → ZMod p := fun t => (t : ZMod p) ^ 2
  have hpart : Fintype.card (ZMod p)ˣ =
      ∑ y ∈ nonzeroSquares p, (Finset.univ.filter (fun t : (ZMod p)ˣ => f t = y)).card := by
    rw [← Finset.card_univ, ← Finset.card_biUnion]
    · congr 1
      ext t
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
      exact ⟨f t, Finset.mem_image_of_mem f (Finset.mem_univ t), rfl⟩
    · intro y₁ _ y₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left, Finset.mem_filter]
      intro t ht₁ ht₂
      exact hne (ht₁.2.symm.trans ht₂.2)
  rw [hpart]
  calc
    ∑ y ∈ nonzeroSquares p, (Finset.univ.filter (fun t : (ZMod p)ˣ => f t = y)).card
      ≤ ∑ _y ∈ nonzeroSquares p, 2 := by
        refine Finset.sum_le_sum fun y hy => ?_
        obtain ⟨t₀, _, rfl⟩ := Finset.mem_image.mp hy
        have hsub : Finset.univ.filter (fun t : (ZMod p)ˣ => f t = f t₀) ⊆ {t₀, -t₀} := by
          intro t ht
          have hsq : (t : ZMod p) ^ 2 = (t₀ : ZMod p) ^ 2 := (Finset.mem_filter.mp ht).2
          have hor : (t : ZMod p) = (t₀ : ZMod p) ∨ (t : ZMod p) = -(t₀ : ZMod p) :=
            sq_eq_sq_iff_eq_or_eq_neg.mp hsq
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases hor with h | h
          · exact Or.inl (Units.ext h)
          · exact Or.inr (Units.ext h)
        exact (Finset.card_le_card hsub).trans Finset.card_le_two
    _ = 2 * (nonzeroSquares p).card := by simp [mul_comm]

/--
Frobenius's dimension lower bound for `SL₂(𝔽_p)`:
every nonzero right-translation-invariant subspace `W ⊆ L²(SL₂(𝔽_p))` with no nonzero
`SL₂(𝔽_p)`-fixed vector has complex dimension at least `|(ZMod p)ˣ²|` (which is `≥ (p - 1) / 2`).
-/
private theorem frobenius_sl2_dim_bound
    (W : Submodule ℂ (EuclideanSpace ℂ (SL₂ p)))
    (hW_ne : W ≠ ⊥)
    (hW_inv : ∀ g : SL₂ p, ∀ f ∈ W, rightReg g f ∈ W)
    (hW_nofix : ∀ f ∈ W, (∀ g : SL₂ p, rightReg g f = f) → f = 0) :
    (nonzeroSquares p).card ≤ Module.finrank ℂ W := by
  -- Step 1: `slU 1` cannot act trivially on all of `W`.
  have hex_not_fix : ∃ v ∈ W, rightReg (slU (1 : ZMod p)) v ≠ v := by
    by_contra hall
    push Not at hall
    have hfix_pow : ∀ n : ℕ, ∀ f ∈ W, rightReg ((slU (1 : ZMod p)) ^ n) f = f := by
      intro n
      induction n with
      | zero => intro f _; simp [rightReg_one]
      | succ k ih =>
        intro f hf
        rw [pow_succ, rightReg_mul, hall f hf, ih f hf]
    have hfix_U : ∀ a : ZMod p, ∀ f ∈ W, rightReg (slU a) f = f := by
      intro a f hf
      have ha : slU a = (slU (1 : ZMod p)) ^ a.val := by
        rw [← slU_natCast, ZMod.natCast_zmod_val]
      rw [ha]
      exact hfix_pow a.val f hf
    have hfix_L : ∀ b : ZMod p, ∀ f ∈ W, rightReg (slL b) f = f := by
      intro b f hf
      have hconj : slL b = slW * slU (-b) * slW⁻¹ := by
        simpa using (slW_conj_slU (-b)).symm
      rw [hconj, rightReg_mul, rightReg_mul,
        hfix_U (-b) _ (hW_inv slW⁻¹ f hf), ← rightReg_mul, mul_inv_cancel, rightReg_one]
    have hfix_all : ∀ g : SL₂ p, ∀ f ∈ W, rightReg g f = f := by
      intro g f hf
      rcases sl2_decomp g with ⟨x, y, z, rfl⟩ | ⟨x, y, z, rfl⟩
      · rw [rightReg_mul, rightReg_mul, hfix_U z f hf, hfix_L y f hf, hfix_U x f hf]
      · rw [rightReg_mul, rightReg_mul, rightReg_mul,
          hfix_U z f hf, hfix_L y f hf, hfix_U x f hf, hfix_L (-1) f hf]
    obtain ⟨f, hfW, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne
    exact hf0 (hW_nofix f hfW (fun g => hfix_all g f hfW))
  obtain ⟨v, hvW, hv_not_fix⟩ := hex_not_fix
  -- Step 2: Fourier projection along the unipotent subgroup `U = {slU j}`.
  let proj : ZMod p → EuclideanSpace ℂ (SL₂ p) :=
    fun k => ∑ j : ZMod p, addCharP p (-k * j) • rightReg (slU j) v
  have hproj_mem : ∀ k : ZMod p, proj k ∈ W := fun k =>
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hW_inv (slU j) v hvW)
  have hproj_eig : ∀ k b : ZMod p,
      rightReg (slU b) (proj k) = addCharP p (k * b) • proj k := by
    intro k b
    simp only [proj, map_sum, map_smul, ← rightReg_mul, ← slU_add]
    rw [Finset.smul_sum]
    refine Fintype.sum_equiv (Equiv.addLeft b) _ _ fun j => ?_
    simp only [Equiv.coe_addLeft, smul_smul]
    congr 1
    rw [← addCharP_add]
    congr 1
    ring
  have hproj_sum : ∑ k : ZMod p, proj k = (p : ℂ) • v := by
    simp only [proj]
    rw [Finset.sum_comm]
    have hinner : ∀ j : ZMod p,
        ∑ k : ZMod p, addCharP p (-k * j) • rightReg (slU j) v =
          (if j = 0 then (p : ℂ) else 0) • rightReg (slU j) v := by
      intro j
      rw [← Finset.sum_smul, sum_addCharP_mul]
    simp_rw [hinner]
    rw [Finset.sum_eq_single (0 : ZMod p)]
    · simp [slU_zero, rightReg_one]
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_univ 0) h
  have hex_eig : ∃ a : ZMod p, a ≠ 0 ∧ proj a ≠ 0 := by
    by_contra hall
    push Not at hall
    have hsum0 : ∑ k : ZMod p, proj k = proj 0 := by
      refine Finset.sum_eq_single (0 : ZMod p) ?_ ?_
      · intro k _ hk; exact hall k hk
      · intro h; exact absurd (Finset.mem_univ 0) h
    have hpv : (p : ℂ) • v = proj 0 := hproj_sum.symm.trans hsum0
    have hU : rightReg (slU (1 : ZMod p)) ((p : ℂ) • v) = (p : ℂ) • v := by
      rw [hpv, hproj_eig 0 1, zero_mul, addCharP_zero, one_smul]
    rw [map_smul] at hU
    have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    have hfix : rightReg (slU (1 : ZMod p)) v = v := by
      have := congrArg (fun x => (p : ℂ)⁻¹ • x) hU
      simpa [smul_smul, hp_ne] using this
    exact hv_not_fix hfix
  obtain ⟨a, ha0, hpa0⟩ := hex_eig
  -- Step 3: Conjugate by the diagonal torus `slH t` to get `|(ZMod p)ˣ²|` distinct eigenvalues.
  let U_W : Module.End ℂ W :=
    (rightReg (slU (1 : ZMod p))).restrict (fun f hf => hW_inv _ f hf)
  let pickT : nonzeroSquares p → (ZMod p)ˣ :=
    fun s => (Finset.mem_image.mp s.2).choose
  have hpickT : ∀ s : nonzeroSquares p, ((pickT s : (ZMod p)ˣ) : ZMod p) ^ 2 = s.1 :=
    fun s => (Finset.mem_image.mp s.2).choose_spec.2
  let eigenvec : nonzeroSquares p → W :=
    fun s => ⟨rightReg (slH (pickT s))⁻¹ (proj a), hW_inv _ _ (hproj_mem a)⟩
  let eigenval : nonzeroSquares p → ℂ := fun s => addCharP p (a * s.1)
  have heigenval_inj : Function.Injective eigenval := by
    intro s₁ s₂ h
    have hmul : a * s₁.1 = a * s₂.1 := addCharP_injective h
    exact Subtype.ext (mul_left_cancel₀ ha0 hmul)
  have hhas_eig : ∀ s : nonzeroSquares p, U_W.HasEigenvector (eigenval s) (eigenvec s) := by
    intro s
    refine ⟨?_, ?_⟩
    · rw [Module.End.mem_eigenspace_iff]
      apply Subtype.ext
      change rightReg (slU (1 : ZMod p)) (rightReg (slH (pickT s))⁻¹ (proj a)) =
        addCharP p (a * s.1) • rightReg (slH (pickT s))⁻¹ (proj a)
      have hconj : slU (1 : ZMod p) * (slH (pickT s))⁻¹ =
          (slH (pickT s))⁻¹ * slU s.1 := by
        have h1 := slH_conj_slU (pickT s) (1 : ZMod p)
        rw [mul_one, hpickT s] at h1
        calc
          slU (1 : ZMod p) * (slH (pickT s))⁻¹
            = (slH (pickT s))⁻¹ * (slH (pickT s) * slU (1 : ZMod p) * (slH (pickT s))⁻¹) := by
              group
          _ = (slH (pickT s))⁻¹ * slU s.1 := by rw [h1]
      rw [← rightReg_mul, hconj, rightReg_mul, hproj_eig a s.1, map_smul]
    · intro h0
      have hval : rightReg (slH (pickT s))⁻¹ (proj a) = 0 := congrArg Subtype.val h0
      have hpa : proj a = 0 := by
        calc
          proj a = rightReg (slH (pickT s) * (slH (pickT s))⁻¹) (proj a) := by
            rw [mul_inv_cancel, rightReg_one]
          _ = rightReg (slH (pickT s)) (rightReg (slH (pickT s))⁻¹ (proj a)) :=
            rightReg_mul _ _ _
          _ = 0 := by rw [hval, map_zero]
      exact hpa0 hpa
  have hlin : LinearIndependent ℂ eigenvec :=
    U_W.eigenvectors_linearIndependent' eigenval heigenval_inj eigenvec hhas_eig
  simpa using hlin.fintype_card_le_finrank

/-- Elementary upper bound `|SL₂(𝔽_p)| ≤ p³`. -/
private lemma card_sl2_le_cube : Fintype.card (SL₂ p) ≤ p ^ 3 := by
  let A₁ : Finset (SL₂ p) := Finset.univ.filter (fun g => g.1 0 0 ≠ 0)
  let A₂ : Finset (SL₂ p) := Finset.univ.filter (fun g => g.1 0 0 = 0)
  have hsplit : Fintype.card (SL₂ p) = A₁.card + A₂.card := by
    rw [← Finset.card_univ, ← Finset.card_filter_add_card_filter_not
      (p := fun g : SL₂ p => g.1 0 0 ≠ 0)]
    congr 2
    ext g
    simp [A₂]
  have hA₁ : A₁.card ≤ (p - 1) * p * p := by
    let T₁ : Finset (ZMod p × ZMod p × ZMod p) :=
      (Finset.univ.erase (0 : ZMod p)) ×ˢ Finset.univ ×ˢ Finset.univ
    have hcardT₁ : T₁.card = (p - 1) * p * p := by
      simp [T₁, Finset.card_erase_of_mem, ZMod.card, mul_assoc]
    rw [← hcardT₁]
    refine Finset.card_le_card_of_injOn (fun g => (g.1 0 0, g.1 0 1, g.1 1 0)) ?_ ?_
    · intro g hg
      have ha : g.1 0 0 ≠ 0 := (Finset.mem_filter.mp hg).2
      simp [T₁, ha]
    · intro g₁ hg₁ g₂ hg₂ heq
      have ha₁ : g₁.1 0 0 ≠ 0 := (Finset.mem_filter.mp hg₁).2
      have h00 : g₁.1 0 0 = g₂.1 0 0 := congrArg Prod.fst heq
      have h01 : g₁.1 0 1 = g₂.1 0 1 := congrArg (fun x => x.2.1) heq
      have h10 : g₁.1 1 0 = g₂.1 1 0 := congrArg (fun x => x.2.2) heq
      have hd₁ := sl2_det_eq_one g₁
      have hd₂ := sl2_det_eq_one g₂
      have h11 : g₁.1 1 1 = g₂.1 1 1 := by
        apply mul_left_cancel₀ ha₁
        rw [← h00, ← h01, ← h10] at hd₂
        linear_combination hd₁ - hd₂
      ext i j; fin_cases i <;> fin_cases j <;> assumption
  have hA₂ : A₂.card ≤ p * p := by
    let T₂ : Finset (ZMod p × ZMod p) := Finset.univ ×ˢ Finset.univ
    have hcardT₂ : T₂.card = p * p := by simp [T₂, ZMod.card]
    rw [← hcardT₂]
    refine Finset.card_le_card_of_injOn (fun g => (g.1 0 1, g.1 1 1)) ?_ ?_
    · intro g _; simp [T₂]
    · intro g₁ hg₁ g₂ hg₂ heq
      have h00₁ : g₁.1 0 0 = 0 := (Finset.mem_filter.mp hg₁).2
      have h00₂ : g₂.1 0 0 = 0 := (Finset.mem_filter.mp hg₂).2
      have h01 : g₁.1 0 1 = g₂.1 0 1 := congrArg Prod.fst heq
      have h11 : g₁.1 1 1 = g₂.1 1 1 := congrArg Prod.snd heq
      have hd₁ : -(g₁.1 0 1 * g₁.1 1 0) = 1 := by
        have h := sl2_det_eq_one g₁
        rw [h00₁, zero_mul, zero_sub] at h
        exact h
      have hd₂ : -(g₂.1 0 1 * g₂.1 1 0) = 1 := by
        have h := sl2_det_eq_one g₂
        rw [h00₂, zero_mul, zero_sub] at h
        exact h
      have hb₁ : g₁.1 0 1 ≠ 0 := by
        intro h0; rw [h0, zero_mul, neg_zero] at hd₁; exact zero_ne_one hd₁
      have h10 : g₁.1 1 0 = g₂.1 1 0 := by
        apply mul_left_cancel₀ hb₁
        rw [← h01] at hd₂
        linear_combination -(hd₁ - hd₂)
      ext i j; fin_cases i <;> fin_cases j
      · exact h00₁.trans h00₂.symm
      · exact h01
      · exact h10
      · exact h11
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  have hsum : (p - 1) * p * p + p * p = p ^ 3 := by
    have : (p - 1) + 1 = p := Nat.sub_add_cancel hp1
    calc
      (p - 1) * p * p + p * p = ((p - 1) + 1) * (p * p) := by ring
      _ = p * (p * p) := by rw [this]
      _ = p ^ 3 := by ring
  omega

private lemma sl2_nontrivial : Nontrivial (SL₂ p) := by
  refine ⟨⟨1, slU (1 : ZMod p), ?_⟩⟩
  intro h
  have h01 : (1 : SL₂ p).1 0 1 = (slU (1 : ZMod p)).1 0 1 := congrArg (fun g => g.1 0 1) h
  simp [slU] at h01

end SL2Frobenius

/--
Gowers's product-free bound for `SL₂(𝔽_p)` (Gowers 2008):
there exists a constant `C > 0` (in fact `C = 2` suffices) such that every product-free subset
`S ⊆ SL₂(𝔽_p)` satisfies `|S| ≤ C · |SL₂(𝔽_p)|^(8/9)`.
-/
theorem green_5.variants.gowers_sl_two :
    ∃ C > (0 : ℝ), ∀ (p : ℕ) [Fact p.Prime], ∀ S : Finset (SL₂ p),
      IsProductFree (S : Set (SL₂ p)) →
      (S.card : ℝ) ≤ C * (Fintype.card (SL₂ p) : ℝ) ^ ((8 : ℝ) / 9) := by
  refine ⟨2, by norm_num, ?_⟩
  intro p hp S hpf
  set d := (nonzeroSquares p).card
  set n := Fintype.card (SL₂ p)
  have hd_pos : 0 < d := nonzeroSquares_card_pos
  have hd_posR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have hn_posR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hgowers : (d : ℝ) * (S.card : ℝ) ^ 3 ≤ (n : ℝ) ^ 3 :=
    gowers_product_free_bound sl2_nontrivial d hd_pos frobenius_sl2_dim_bound S hpf
  have hp2 : 2 ≤ p := hp.out.two_le
  have hpd : p ≤ 4 * d := by
    have h1 : p - 1 ≤ 2 * d := pred_le_two_mul_nonzeroSquares_card
    omega
  have hn_le : (n : ℝ) ≤ 2 ^ 9 * (d : ℝ) ^ 3 := by
    have hn_nat : n ≤ 2 ^ 9 * d ^ 3 := by
      calc
        n ≤ p ^ 3 := card_sl2_le_cube
        _ ≤ (4 * d) ^ 3 := Nat.pow_le_pow_left hpd 3
        _ = 64 * d ^ 3 := by ring
        _ ≤ 2 ^ 9 * d ^ 3 := by omega
    exact_mod_cast hn_nat
  have hpow9 : (S.card : ℝ) ^ 9 ≤ (2 * (n : ℝ) ^ ((8 : ℝ) / 9)) ^ 9 := by
    have hcubed : ((d : ℝ) * (S.card : ℝ) ^ 3) ^ 3 ≤ ((n : ℝ) ^ 3) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hgowers 3
    have h9 : (d : ℝ) ^ 3 * (S.card : ℝ) ^ 9 ≤ (d : ℝ) ^ 3 * (2 ^ 9 * (n : ℝ) ^ 8) := by
      calc
        (d : ℝ) ^ 3 * (S.card : ℝ) ^ 9
          = ((d : ℝ) * (S.card : ℝ) ^ 3) ^ 3 := by ring
        _ ≤ ((n : ℝ) ^ 3) ^ 3 := hcubed
        _ = (n : ℝ) * (n : ℝ) ^ 8 := by ring
        _ ≤ (2 ^ 9 * (d : ℝ) ^ 3) * (n : ℝ) ^ 8 :=
            mul_le_mul_of_nonneg_right hn_le (by positivity)
        _ = (d : ℝ) ^ 3 * (2 ^ 9 * (n : ℝ) ^ 8) := by ring
    have hS9 : (S.card : ℝ) ^ 9 ≤ 2 ^ 9 * (n : ℝ) ^ 8 :=
      le_of_mul_le_mul_left h9 (pow_pos hd_posR 3)
    have hrhs : (2 * (n : ℝ) ^ ((8 : ℝ) / 9)) ^ 9 = 2 ^ 9 * (n : ℝ) ^ 8 := by
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ ((8 : ℝ) / 9)) 9,
        ← Real.rpow_mul hn_posR.le]
      norm_num
    rw [hrhs]
    exact hS9
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow9

end Green5
