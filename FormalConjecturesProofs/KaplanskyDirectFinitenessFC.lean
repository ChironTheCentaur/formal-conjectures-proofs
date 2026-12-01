module

public import Mathlib

@[expose] public section

open scoped InnerProductSpace ComplexConjugate Polynomial nonZeroDivisors

namespace Kaplansky

/-! ### Part 1: Hilbert-space proof for `MonoidAlgebra ℂ G` -/

section ComplexCase

private noncomputable abbrev L2 (G : Type*) := lp (fun _ : G => ℂ) 2

private noncomputable def delta {G : Type*} [DecidableEq G] (g : G) : L2 G :=
  lp.single 2 g (1 : ℂ)

private lemma inner_delta_left {G : Type*} [DecidableEq G] (g : G) (ψ : L2 G) :
    ⟪delta g, ψ⟫_ℂ = ψ g := by
  rw [delta, lp.inner_single_left]
  simp

private lemma inner_delta_right {G : Type*} [DecidableEq G] (φ : L2 G) (g : G) :
    ⟪φ, delta g⟫_ℂ = conj (φ g) := by
  rw [delta, lp.inner_single_right]
  simp

private lemma parseval {G : Type*} [DecidableEq G] (φ ψ : L2 G) :
    ⟪φ, ψ⟫_ℂ = ∑' g : G, ⟪φ, delta g⟫_ℂ * ⟪delta g, ψ⟫_ℂ := by
  rw [lp.inner_eq_tsum]
  congr 1
  ext g
  rw [inner_delta_right, inner_delta_left, RCLike.inner_apply, mul_comm]

private lemma memℓp_comp_equiv {G : Type*} (e : G ≃ G) (ψ : L2 G) :
    Memℓp (fun h : G => ψ (e h)) 2 := by
  have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  rw [memℓp_gen_iff h2]
  have hψ : Summable (fun h : G => ‖ψ h‖ ^ (2 : ENNReal).toReal) :=
    (memℓp_gen_iff h2).mp (lp.memℓp ψ)
  exact (e.summable_iff).mpr hψ

private noncomputable def permShiftLI {G : Type*} (e : G ≃ G) : L2 G →ₗᵢ[ℂ] L2 G where
  toFun ψ := ⟨fun h => ψ (e h), memℓp_comp_equiv e ψ⟩
  map_add' _ _ := by ext h; rfl
  map_smul' _ _ := by ext h; rfl
  norm_map' ψ := by
    let ψ' : L2 G := ⟨fun h => ψ (e h), memℓp_comp_equiv e ψ⟩
    change ‖ψ'‖ = ‖ψ‖
    have hinner : ⟪ψ', ψ'⟫_ℂ = ⟪ψ, ψ⟫_ℂ := by
      rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
      exact e.tsum_eq fun h => ⟪ψ h, ψ h⟫_ℂ
    have hsq : ‖ψ'‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ) ψ', ← inner_self_eq_norm_sq (𝕜 := ℂ) ψ, hinner]
    nlinarith [norm_nonneg ψ', norm_nonneg ψ]

private noncomputable def Lshift {G : Type*} [Group G] (g : G) : L2 G →L[ℂ] L2 G :=
  (permShiftLI (Equiv.mulLeft g⁻¹)).toContinuousLinearMap

private noncomputable def Rshift {G : Type*} [Group G] (g : G) : L2 G →L[ℂ] L2 G :=
  (permShiftLI (Equiv.mulRight g)).toContinuousLinearMap

private lemma Lshift_apply {G : Type*} [Group G] (g : G) (ψ : L2 G) (h : G) :
    Lshift g ψ h = ψ (g⁻¹ * h) := rfl

private lemma Rshift_apply {G : Type*} [Group G] (g : G) (ψ : L2 G) (h : G) :
    Rshift g ψ h = ψ (h * g) := rfl

private lemma Lshift_one {G : Type*} [Group G] : Lshift (1 : G) = 1 := by
  ext ψ h
  simp [Lshift_apply]

private lemma Lshift_mul {G : Type*} [Group G] (g₁ g₂ : G) :
    Lshift (g₁ * g₂) = Lshift g₁ * Lshift g₂ := by
  ext ψ h
  simp [Lshift_apply, mul_assoc]

private lemma Rshift_mul {G : Type*} [Group G] (g₁ g₂ : G) :
    Rshift (g₁ * g₂) = Rshift g₁ * Rshift g₂ := by
  ext ψ h
  simp [Rshift_apply, mul_assoc]

private lemma Rshift_one {G : Type*} [Group G] : Rshift (1 : G) = 1 := by
  ext ψ h
  simp [Rshift_apply]

private lemma Lshift_Rshift_comm {G : Type*} [Group G] (g₁ g₂ : G) :
    Lshift g₁ ∘L Rshift g₂ = Rshift g₂ ∘L Lshift g₁ := by
  ext ψ h
  simp [Lshift_apply, Rshift_apply, mul_assoc]

private lemma inner_Rshift_Rshift {G : Type*} [Group G] (g : G) (φ ψ : L2 G) :
    ⟪Rshift g φ, Rshift g ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ :=
  (permShiftLI (Equiv.mulRight g)).inner_map_map φ ψ

private lemma inner_Rshift_left {G : Type*} [Group G] (g : G) (φ ψ : L2 G) :
    ⟪Rshift g φ, ψ⟫_ℂ = ⟪φ, Rshift g⁻¹ ψ⟫_ℂ := by
  have h : Rshift g (Rshift g⁻¹ ψ) = ψ := by
    ext h; simp [Rshift_apply, mul_assoc]
  conv_lhs => rw [← h]
  exact inner_Rshift_Rshift g φ (Rshift g⁻¹ ψ)

private lemma Lshift_delta {G : Type*} [Group G] [DecidableEq G] (g h : G) :
    Lshift g (delta h) = delta (g * h) := by
  ext k
  simp only [Lshift_apply, delta, lp.single_apply, Pi.single_apply]
  congr 1
  exact propext inv_mul_eq_iff_eq_mul

private lemma Rshift_delta {G : Type*} [Group G] [DecidableEq G] (g h : G) :
    Rshift g (delta h) = delta (h * g⁻¹) := by
  ext k
  simp only [Rshift_apply, delta, lp.single_apply, Pi.single_apply]
  congr 1
  exact propext eq_mul_inv_iff_mul_eq.symm

private noncomputable def LshiftHom (G : Type*) [Group G] : G →* (L2 G →L[ℂ] L2 G) where
  toFun := Lshift
  map_one' := Lshift_one
  map_mul' := Lshift_mul

private noncomputable def Lrep (G : Type*) [Group G] :
    MonoidAlgebra ℂ G →ₐ[ℂ] (L2 G →L[ℂ] L2 G) :=
  MonoidAlgebra.lift ℂ (L2 G →L[ℂ] L2 G) G (LshiftHom G)

private lemma Lrep_single {G : Type*} [Group G] (g : G) (c : ℂ) :
    Lrep G (MonoidAlgebra.single g c) = c • Lshift g := by
  simp [Lrep, LshiftHom]

private lemma Lrep_Rshift_comm {G : Type*} [Group G] (x : MonoidAlgebra ℂ G) (g : G) :
    Lrep G x ∘L Rshift g = Rshift g ∘L Lrep G x := by
  apply ContinuousLinearMap.ext
  intro ψ
  rw [← MonoidAlgebra.sum_coeff_single x]
  simp only [Finsupp.sum, map_sum, ContinuousLinearMap.comp_apply, FunLike.coe_sum,
    Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Lrep_single, smul_apply, smul_apply, map_smul]
  exact congrArg (x.coeff k • ·)
    (congrArg (fun f : L2 G →L[ℂ] L2 G => f ψ) (Lshift_Rshift_comm k g))

private lemma Lrep_delta_one_apply {G : Type*} [Group G] [DecidableEq G]
    (x : MonoidAlgebra ℂ G) (h : G) :
    Lrep G x (delta (1 : G)) h = x.coeff h := by
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single x]
  rw [Finsupp.sum, map_sum]
  simp only [FunLike.coe_sum, Finset.sum_apply, lp.coeFn_sum]
  calc
    ∑ k ∈ x.coeff.support, (Lrep G (MonoidAlgebra.single k (x.coeff k)) (delta 1)) h
        = ∑ k ∈ x.coeff.support, x.coeff k * (delta k h) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Lrep_single, smul_apply, Lshift_delta, mul_one]
          rfl
    _ = ∑ k ∈ x.coeff.support, if h = k then x.coeff k else 0 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          simp [delta, Pi.single_apply]
    _ = x.coeff h := by
          rw [Finset.sum_ite_eq x.coeff.support h x.coeff]
          by_cases hh : h ∈ x.coeff.support
          · simp [hh]
          · simp [hh, Finsupp.notMem_support_iff.mp hh]

private lemma inner_delta_Lrep_delta_one {G : Type*} [Group G] [DecidableEq G]
    (x : MonoidAlgebra ℂ G) (h : G) :
    ⟪delta h, Lrep G x (delta (1 : G))⟫_ℂ = x.coeff h := by
  rw [inner_delta_left, Lrep_delta_one_apply]

private lemma trace_symm {G : Type*} [Group G] [DecidableEq G]
    (S T : L2 G →L[ℂ] L2 G)
    (hS : ∀ g : G, S ∘L Rshift g = Rshift g ∘L S)
    (hT : ∀ g : G, T ∘L Rshift g = Rshift g ∘L T) :
    ⟪delta (1 : G), S (T (delta (1 : G)))⟫_ℂ = ⟪delta (1 : G), T (S (delta (1 : G)))⟫_ℂ := by
  have hS_app : ∀ (g : G) (ψ : L2 G), S (Rshift g ψ) = Rshift g (S ψ) := fun g ψ =>
    congrArg (fun f : L2 G →L[ℂ] L2 G => f ψ) (hS g)
  have hT_app : ∀ (g : G) (ψ : L2 G), T (Rshift g ψ) = Rshift g (T ψ) := fun g ψ =>
    congrArg (fun f : L2 G →L[ℂ] L2 G => f ψ) (hT g)
  calc
    ⟪delta (1 : G), S (T (delta (1 : G)))⟫_ℂ
        = ⟪S.adjoint (delta 1), T (delta 1)⟫_ℂ :=
          (ContinuousLinearMap.adjoint_inner_left S (T (delta 1)) (delta 1)).symm
    _ = ∑' g : G, ⟪S.adjoint (delta 1), delta g⟫_ℂ * ⟪delta g, T (delta 1)⟫_ℂ :=
          parseval (S.adjoint (delta 1)) (T (delta 1))
    _ = ∑' g : G, ⟪T.adjoint (delta 1), delta g⁻¹⟫_ℂ * ⟪delta g⁻¹, S (delta 1)⟫_ℂ := by
          congr 1
          ext g
          have hg1 : Rshift g⁻¹ (delta (1 : G)) = delta g := by
            rw [Rshift_delta, one_mul, inv_inv]
          have hg2 : Rshift g (delta (1 : G)) = delta g⁻¹ := by
            rw [Rshift_delta, one_mul]
          have h1 : ⟪S.adjoint (delta 1), delta g⟫_ℂ = ⟪delta g⁻¹, S (delta 1)⟫_ℂ := by
            rw [ContinuousLinearMap.adjoint_inner_left, ← hg1, hS_app, ← inner_Rshift_left, hg2]
          have h2 : ⟪delta g, T (delta 1)⟫_ℂ = ⟪T.adjoint (delta 1), delta g⁻¹⟫_ℂ := by
            rw [← hg1, inner_Rshift_left, inv_inv, ← hT_app, hg2,
              ← ContinuousLinearMap.adjoint_inner_left]
          rw [h1, h2, mul_comm]
    _ = ∑' h : G, ⟪T.adjoint (delta 1), delta h⟫_ℂ * ⟪delta h, S (delta 1)⟫_ℂ :=
          (Equiv.inv G).tsum_eq (fun h : G => ⟪T.adjoint (delta 1), delta h⟫_ℂ * ⟪delta h, S (delta 1)⟫_ℂ)
    _ = ⟪T.adjoint (delta 1), S (delta 1)⟫_ℂ :=
          (parseval (T.adjoint (delta 1)) (S (delta 1))).symm
    _ = ⟪delta (1 : G), T (S (delta (1 : G)))⟫_ℂ :=
          ContinuousLinearMap.adjoint_inner_left T (S (delta 1)) (delta 1)

private lemma coeff_mul_one_comm {G : Type*} [Group G] (a b : MonoidAlgebra ℂ G) :
    (b * a).coeff 1 = (a * b).coeff 1 := by
  rw [MonoidAlgebra.coeff_mul_apply_left, MonoidAlgebra.coeff_mul_apply_right]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp [mul_comm]

private theorem direct_finiteness_complex (G : Type*) [Group G] :
    IsDedekindFiniteMonoid (MonoidAlgebra ℂ G) := by
  classical
  refine ⟨fun {a b} hab => ?_⟩
  let f : MonoidAlgebra ℂ G := 1 - b * a
  have hf_idem : f * f = f := by
    have hmul : (b * a) * (b * a) = b * a := by
      calc
        (b * a) * (b * a) = b * (a * b) * a := by simp only [mul_assoc]
        _ = b * 1 * a := by rw [hab]
        _ = b * a := by rw [mul_one]
    simp only [f, mul_sub, sub_mul, one_mul, mul_one, hmul]
    abel
  have hf_one : f.coeff 1 = 0 := by
    change (1 - b * a).coeff 1 = 0
    rw [MonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply, coeff_mul_one_comm a b, hab, sub_self]
  let T : L2 G →L[ℂ] L2 G := Lrep G f
  have hT_idem : ∀ ψ : L2 G, T (T ψ) = T ψ := fun ψ => by
    have hTT : T * T = T := by
      simpa [T, ← map_mul] using congrArg (Lrep G) hf_idem
    exact congrArg (fun S : L2 G →L[ℂ] L2 G => S ψ) hTT
  have hT_comm : ∀ g : G, T ∘L Rshift g = Rshift g ∘L T := fun g =>
    Lrep_Rshift_comm f g
  have hT_comm_app : ∀ (g : G) (ψ : L2 G), T (Rshift g ψ) = Rshift g (T ψ) := fun g ψ =>
    congrArg (fun S : L2 G →L[ℂ] L2 G => S ψ) (hT_comm g)
  let U : Submodule ℂ (L2 G) := LinearMap.ker ((1 : L2 G →L[ℂ] L2 G) - T).toLinearMap
  have hU_mem : ∀ ψ : L2 G, ψ ∈ U ↔ T ψ = ψ := fun ψ => by
    dsimp only [U]
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply, one_apply_eq_self,
      sub_eq_zero, eq_comm]
  have hU_closed : IsClosed (U : Set (L2 G)) :=
    ((1 : L2 G →L[ℂ] L2 G) - T).isClosed_ker
  have : CompleteSpace U := hU_closed.completeSpace_coe
  let P : L2 G →L[ℂ] L2 G := U.starProjection
  have hPT : ∀ ψ : L2 G, P (T ψ) = T ψ := fun ψ =>
    Submodule.starProjection_eq_self_iff.mpr ((hU_mem (T ψ)).mpr (hT_idem ψ))
  have hTP : ∀ ψ : L2 G, T (P ψ) = P ψ := fun ψ =>
    (hU_mem (P ψ)).mp (U.starProjection_apply_mem ψ)
  have hP_comm : ∀ g : G, P ∘L Rshift g = Rshift g ∘L P := by
    intro g
    apply ContinuousLinearMap.ext
    intro ψ
    change U.starProjection (Rshift g ψ) = Rshift g (P ψ)
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · exact (hU_mem _).mpr (by rw [hT_comm_app, hTP])
    · intro w hw
      have hsub : Rshift g ψ - Rshift g (P ψ) = Rshift g (ψ - P ψ) := (map_sub _ _ _).symm
      rw [hsub, inner_Rshift_left]
      have hw' : Rshift g⁻¹ w ∈ U := (hU_mem _).mpr (by rw [hT_comm_app, (hU_mem w).mp hw])
      exact U.starProjection_inner_eq_zero ψ (Rshift g⁻¹ w) hw'
  have hP_comm_app : ∀ (g : G) (ψ : L2 G), P (Rshift g ψ) = Rshift g (P ψ) := fun g ψ =>
    congrArg (fun S : L2 G →L[ℂ] L2 G => S ψ) (hP_comm g)
  have hP_delta_one_inner : ⟪P (delta (1 : G)), P (delta (1 : G))⟫_ℂ = 0 := by
    calc
      ⟪P (delta (1 : G)), P (delta (1 : G))⟫_ℂ
          = ⟪delta (1 : G), P (P (delta (1 : G)))⟫_ℂ :=
            Submodule.inner_starProjection_left_eq_right U (delta 1) (P (delta 1))
      _ = ⟪delta (1 : G), P (delta (1 : G))⟫_ℂ := by
            rw [Submodule.starProjection_eq_self_iff.mpr (U.starProjection_apply_mem _)]
      _ = ⟪delta (1 : G), T (P (delta (1 : G)))⟫_ℂ := by rw [hTP]
      _ = ⟪delta (1 : G), P (T (delta (1 : G)))⟫_ℂ := (trace_symm P T hP_comm hT_comm).symm
      _ = ⟪delta (1 : G), T (delta (1 : G))⟫_ℂ := by rw [hPT]
      _ = f.coeff 1 := inner_delta_Lrep_delta_one f 1
      _ = 0 := hf_one
  have hP_delta_one : P (delta (1 : G)) = 0 := inner_self_eq_zero.mp hP_delta_one_inner
  have hf_zero : f = 0 := by
    ext g
    have hg : Rshift g⁻¹ (delta (1 : G)) = delta g := by
      rw [Rshift_delta, one_mul, inv_inv]
    have hP_delta_g : P (delta g) = 0 := by
      rw [← hg, hP_comm_app, hP_delta_one, map_zero]
    calc
      f.coeff g = ⟪delta g, T (delta (1 : G))⟫_ℂ := (inner_delta_Lrep_delta_one f g).symm
      _ = ⟪delta g, P (T (delta (1 : G)))⟫_ℂ := by rw [hPT]
      _ = ⟪P (delta g), T (delta (1 : G))⟫_ℂ :=
            (Submodule.inner_starProjection_left_eq_right U (delta g) (T (delta 1))).symm
      _ = ⟪(0 : L2 G), T (delta (1 : G))⟫_ℂ := by rw [hP_delta_g]
      _ = 0 := inner_zero_left _
  exact (sub_eq_zero.mp hf_zero).symm

end ComplexCase

/-! ### Part 2: Embedding finitely generated `ℚ`-subfields into `ℂ` -/

section FieldEmbedding

private lemma countable_polynomial {E : Type*} [Semiring E] [Countable E] :
    Countable E[X] :=
  Polynomial.toFinsupp_injective.countable

private lemma countable_adjoin_simple {K : Type*} [Field K] [CharZero K]
    (E : IntermediateField ℚ K) [Countable E] (x : K) :
    Countable (IntermediateField.adjoin E ({x} : Set K)) := by
  have : Countable E[X] := countable_polynomial
  let f : E[X] × E[X] → K := fun p => Polynomial.aeval x p.1 / Polynomial.aeval x p.2
  have hsurj : ∀ y : IntermediateField.adjoin E ({x} : Set K), ∃ p : E[X] × E[X], f p = y.1 := by
    intro y
    rcases (IntermediateField.mem_adjoin_simple_iff E y.1).mp y.2 with ⟨r, s, hrs⟩
    exact ⟨(r, s), hrs.symm⟩
  choose g hg using hsurj
  have hginj : Function.Injective g := by
    intro y₁ y₂ h
    apply Subtype.ext
    rw [← hg y₁, ← hg y₂, h]
  exact hginj.countable

private lemma exists_embedding_adjoin_simple {K : Type*} [Field K] [CharZero K]
    (E : IntermediateField ℚ K) [Countable E] (φ : E →+* ℂ) (x : K) :
    Nonempty (IntermediateField.adjoin E ({x} : Set K) →+* ℂ) := by
  by_cases hx : IsIntegral E x
  · -- Algebraic case: lift through `AdjoinRoot (minpoly E x)`
    let e : AdjoinRoot (minpoly E x) ≃ₐ[E] IntermediateField.adjoin E ({x} : Set K) :=
      IntermediateField.adjoinRootEquivAdjoin E hx
    let p : ℂ[X] := (minpoly E x).map φ
    have hdeg_pos : 0 < (minpoly E x).degree := minpoly.degree_pos hx
    have hp_deg : p.degree ≠ 0 := by
      rw [Polynomial.degree_map_eq_of_injective φ.injective]
      exact hdeg_pos.ne'
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_root p hp_deg
    have hα' : (minpoly E x).eval₂ φ α = 0 := by
      rwa [← Polynomial.eval_map]
    exact ⟨(AdjoinRoot.lift φ α hα').comp e.symm.toRingHom⟩
  · -- Transcendental case: pick a transcendental `t : ℂ` over `φ(E)` and lift via `RatFunc`
    have htrans : ∀ p : E[X], p ≠ 0 → Polynomial.aeval x p ≠ 0 := by
      intro p hp0 hpx
      exact hx (isAlgebraic_iff_isIntegral.mp ⟨p, hp0, hpx⟩)
    have : Countable E[X] := countable_polynomial
    let A : Set ℂ := ⋃ p : {p : E[X] // p ≠ 0}, {z : ℂ | (p.1.map φ).eval z = 0}
    have hA_count : A.Countable := by
      refine Set.countable_iUnion fun p => ?_
      have hne : p.1.map φ ≠ 0 :=
        (Polynomial.map_ne_zero_iff φ.injective).mpr p.2
      exact (Polynomial.finite_setOfPred_isRoot hne).countable
    have hne_univ : A ≠ Set.univ := fun h => not_countable_complex (h ▸ hA_count)
    obtain ⟨t, ht⟩ : ∃ t : ℂ, t ∉ A := by
      by_contra h
      push Not at h
      exact hne_univ (Set.eq_univ_iff_forall.mpr h)
    have ht_trans : ∀ p : E[X], p ≠ 0 → Polynomial.eval₂ φ t p ≠ 0 := by
      intro p hp0 hpt
      apply ht
      refine Set.mem_iUnion.mpr ⟨⟨p, hp0⟩, ?_⟩
      simpa [Polynomial.eval_map] using hpt
    -- Build isomorphism `RatFunc E ≃+* E⟮x⟯`
    let f₁ : E[X] →+* IntermediateField.adjoin E ({x} : Set K) :=
      (Polynomial.aeval (IntermediateField.AdjoinSimple.gen E x)).toRingHom
    have hf₁_val : ∀ p : E[X], ((f₁ p : IntermediateField.adjoin E ({x} : Set K)) : K) =
        Polynomial.aeval x p := by
      intro p
      change (IntermediateField.adjoin E ({x} : Set K)).val
        (Polynomial.aeval (IntermediateField.AdjoinSimple.gen E x) p) = Polynomial.aeval x p
      rw [← Polynomial.aeval_algHom_apply]
      rfl
    have hf₁_nz : E[X]⁰ ≤ (IntermediateField.adjoin E ({x} : Set K))⁰.comap f₁ := by
      intro p hp
      rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
      intro h0
      have hp0 : p ≠ 0 := nonZeroDivisors.ne_zero hp
      have hval : Polynomial.aeval x p = 0 := by
        rw [← hf₁_val p, h0]; rfl
      exact htrans p hp0 hval
    let j : RatFunc E →+* IntermediateField.adjoin E ({x} : Set K) :=
      RatFunc.liftRingHom f₁ hf₁_nz
    have hj_surj : Function.Surjective j := by
      intro y
      rcases (IntermediateField.mem_adjoin_simple_iff E y.1).mp y.2 with ⟨r, s, hrs⟩
      by_cases hs : s = 0
      · refine ⟨0, ?_⟩
        apply Subtype.ext
        simp [hrs, hs]
      · let ds : E[X]⁰ := ⟨s, mem_nonZeroDivisors_iff_ne_zero.mpr hs⟩
        refine ⟨RatFunc.ofFractionRing (Localization.mk r ds), ?_⟩
        rw [RatFunc.liftRingHom_apply_ofFractionRing_mk]
        apply Subtype.ext
        change ((f₁ r : IntermediateField.adjoin E ({x} : Set K)) : K) /
            ((f₁ s : IntermediateField.adjoin E ({x} : Set K)) : K) = y.1
        rw [hf₁_val, hf₁_val, hrs]
    let e : RatFunc E ≃+* IntermediateField.adjoin E ({x} : Set K) :=
      RingEquiv.ofBijective j ⟨j.injective, hj_surj⟩
    -- Build embedding `RatFunc E →+* ℂ` sending `X ↦ t`
    let f₂ : E[X] →+* ℂ := Polynomial.eval₂RingHom φ t
    have hf₂_nz : E[X]⁰ ≤ ℂ⁰.comap f₂ := by
      intro p hp
      rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
      exact ht_trans p (nonZeroDivisors.ne_zero hp)
    let k : RatFunc E →+* ℂ := RatFunc.liftRingHom f₂ hf₂_nz
    exact ⟨k.comp e.symm.toRingHom⟩

private lemma exists_embedding_adjoin_finset {K : Type*} [Field K] [CharZero K]
    (S : Finset K) :
    Nonempty (IntermediateField.adjoin ℚ (S : Set K) →+* ℂ) := by
  suffices h : Countable (IntermediateField.adjoin ℚ (S : Set K)) ∧
      Nonempty (IntermediateField.adjoin ℚ (S : Set K) →+* ℂ) from h.2
  refine IntermediateField.induction_on_adjoin_finset (F := ℚ)
    (motive := fun E : IntermediateField ℚ K => Countable E ∧ Nonempty (E →+* ℂ)) S ?_ ?_
  · constructor
    · exact (IntermediateField.botEquiv ℚ K).toEquiv.countable_iff.mpr inferInstance
    · exact ⟨(algebraMap ℚ ℂ).comp (IntermediateField.botEquiv ℚ K).toRingHom⟩
  · intro E x _ ⟨hCount, ⟨φ⟩⟩
    have : Countable E := hCount
    have : Countable (IntermediateField.adjoin E ({x} : Set K)) :=
      countable_adjoin_simple E x
    obtain ⟨ψ⟩ := exists_embedding_adjoin_simple E φ x
    let eqv : (IntermediateField.adjoin E ({x} : Set K)).restrictScalars ℚ ≃+*
        IntermediateField.adjoin E ({x} : Set K) :=
      { toFun := fun y => ⟨y.1, y.2⟩
        invFun := fun y => ⟨y.1, y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl
        map_add' := fun _ _ => rfl }
    exact ⟨eqv.toEquiv.countable_iff.mpr inferInstance, ⟨ψ.comp eqv.toRingHom⟩⟩

private lemma mapRingHom_injective {R S G : Type*} [Semiring R] [Semiring S] [Monoid G]
    (f : R →+* S) (hf : Function.Injective f) :
    Function.Injective (MonoidAlgebra.mapRingHom G f) := by
  intro x y hxy
  ext g
  apply hf
  have h := congrArg (fun z : MonoidAlgebra S G => z.coeff g) hxy
  simpa [MonoidAlgebra.coeff_mapRingHom] using h

end FieldEmbedding

/-! ### Part 3: Main theorem -/

theorem direct_finiteness_conjecture.variants.char_zero (K : Type*) [Field K] [CharZero K]
    (G : Type*) [Group G] : IsDedekindFiniteMonoid (MonoidAlgebra K G) := by
  classical
  refine ⟨fun {a b} hab => ?_⟩
  let S : Finset K := a.coeff.support.image a.coeff ∪ b.coeff.support.image b.coeff
  let E : IntermediateField ℚ K := IntermediateField.adjoin ℚ (S : Set K)
  have ha_mem : ∀ g : G, a.coeff g ∈ E := fun g => by
    by_cases h : a.coeff g = 0
    · rw [h]; exact E.zero_mem
    · exact IntermediateField.subset_adjoin ℚ (S : Set K)
        (Finset.mem_coe.mpr (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨g, Finsupp.mem_support_iff.mpr h, rfl⟩)))
  have hb_mem : ∀ g : G, b.coeff g ∈ E := fun g => by
    by_cases h : b.coeff g = 0
    · rw [h]; exact E.zero_mem
    · exact IntermediateField.subset_adjoin ℚ (S : Set K)
        (Finset.mem_coe.mpr (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨g, Finsupp.mem_support_iff.mpr h, rfl⟩)))
  let aE : MonoidAlgebra E G :=
    MonoidAlgebra.ofCoeff ⟨a.coeff.support, fun g => ⟨a.coeff g, ha_mem g⟩, fun g => by
      simp [Finsupp.mem_support_iff, Subtype.ext_iff]⟩
  let bE : MonoidAlgebra E G :=
    MonoidAlgebra.ofCoeff ⟨b.coeff.support, fun g => ⟨b.coeff g, hb_mem g⟩, fun g => by
      simp [Finsupp.mem_support_iff, Subtype.ext_iff]⟩
  let ι : MonoidAlgebra E G →+* MonoidAlgebra K G :=
    MonoidAlgebra.mapRingHom G E.val.toRingHom
  have hι_inj : Function.Injective ι := mapRingHom_injective E.val.toRingHom Subtype.val_injective
  have haE : ι aE = a := by
    ext g; simp [ι, aE, MonoidAlgebra.coeff_mapRingHom]
  have hbE : ι bE = b := by
    ext g; simp [ι, bE, MonoidAlgebra.coeff_mapRingHom]
  have habE : aE * bE = 1 := by
    apply hι_inj
    rw [map_mul, map_one, haE, hbE, hab]
  obtain ⟨φ⟩ := exists_embedding_adjoin_finset S
  let Φ : MonoidAlgebra E G →+* MonoidAlgebra ℂ G := MonoidAlgebra.mapRingHom G φ
  have hΦ_inj : Function.Injective Φ := mapRingHom_injective φ φ.injective
  have habC : Φ aE * Φ bE = 1 := by
    rw [← map_mul, habE, map_one]
  have : IsDedekindFiniteMonoid (MonoidAlgebra ℂ G) := direct_finiteness_complex G
  have hbaC : Φ bE * Φ aE = 1 := IsDedekindFiniteMonoid.mul_eq_one_symm habC
  have hbaE : bE * aE = 1 := by
    apply hΦ_inj
    rw [map_mul, map_one, hbaC]
  rw [← haE, ← hbE, ← map_mul, hbaE, map_one]

end Kaplansky
