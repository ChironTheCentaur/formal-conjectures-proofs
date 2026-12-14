/-
Copyright 2026 The Formal Conjectures Authors.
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

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Open Quantum Problem 14: Trivial Upper Bound

Proves `OpenQuantumProblem14.tough_error_models.variants.upper_bound`:
for $1 \le e \le n^2$, there exists an $e$-dimensional error model $E$ on $\mathbb{C}^n$ such that
every correcting quantum code $C \subseteq \mathbb{C}^n$ satisfies
$\dim_{\mathbb{C}} C \le \lceil n / e \rceil$.

## Proof outline

Set $m = \min(e, n)$ (so $1 \le m \le n$ and $m \le e$). Partition $\{0, \dots, n - 1\}$ into the
$m$ residue classes modulo $m$, each nonempty of cardinality at most $\lceil n / e \rceil$, and let
$P_0, \dots, P_{m-1} \in \mathrm{Op}(n)$ be the corresponding orthogonal diagonal projections.
Then $P_r^* P_r = P_r$, $P_r P_s = 0$ for $r \ne s$, $\sum_r P_r = 1$, and $\{P_r\}$ are linearly
independent. Since $m \le e \le n^2 = \dim_{\mathbb{C}} \mathrm{Op}(n)$, we extend
$\operatorname{span}\{P_r\}$ to an $e$-dimensional subspace $E \subseteq \mathrm{Op}(n)$.

For any nonzero code $C$ correcting $E$, Knill–Laflamme gives scalars $s_r \in \mathbb{C}$ with
$P_C P_r P_C = s_r P_C$. Summing over $r$ yields $\sum_r s_r = 1$, so $s_r \ne 0$ for some $r$.
For that $r$, the restriction $P_r|_C : C \to \operatorname{ran}(P_r)$ is injective, whence
$\dim_{\mathbb{C}} C \le \dim_{\mathbb{C}} \operatorname{ran}(P_r) \le \lceil n / e \rceil$.
-/

@[expose] public section
noncomputable section

namespace OpenQuantumProblem14

/-- The $n$-dimensional Hilbert space $\mathbb{C}^n$. -/
abbrev Hilb (n : ℕ) := EuclideanSpace ℂ (Fin n)

/-- Operators on $\mathbb{C}^n$. -/
abbrev Op (n : ℕ) := Hilb n →L[ℂ] Hilb n

/-- The code `C` corrects the error model `E` (the Knill–Laflamme condition): for all
$A, B \in E$ there is a scalar $s$ with $P_C A^* B P_C = s P_C$. -/
def CorrectsErrors {n : ℕ} (C : Submodule ℂ (Hilb n)) (E : Submodule ℂ (Op n)) : Prop :=
  ∀ A ∈ E, ∀ B ∈ E, ∃ s : ℂ,
    C.starProjection * (star A * B) * C.starProjection = s • C.starProjection

/-- The trivial upper bound $c(e, n) \le \lceil n/e \rceil$ for $1 \le e \le n^2$: some
$e$-dimensional error model has no correcting code of larger dimension. For $e \le n$, take the
span of $e$ orthogonal projections of rank about $n/e$ that sum to the identity. For $e > n$, take
an error model containing the $n$ rank-one projections onto the basis vectors. -/
theorem tough_error_models.variants.upper_bound (e n : ℕ) (he : 1 ≤ e) (hen : e ≤ n ^ 2) :
    ∃ E : Submodule ℂ (Op n), Module.finrank ℂ E = e ∧
      ∀ C : Submodule ℂ (Hilb n), CorrectsErrors C E →
        Module.finrank ℂ C ≤ ⌈(n : ℝ) / e⌉₊ := by
  classical
  have hn : 1 ≤ n := by
    by_contra h
    have hn0 : n = 0 := by omega
    subst hn0
    omega
  set m : ℕ := min e n
  have hm_pos : 1 ≤ m := le_min he hn
  have hm_le_e : m ≤ e := min_le_left e n
  have hm_le_n : m ≤ n := min_le_right e n
  -- Diagonal orthogonal projections onto residue classes modulo `m`
  let Pmat : Fin m → Matrix (Fin n) (Fin n) ℂ := fun r ↦
    Matrix.diagonal fun j : Fin n ↦ if j.val % m = r.val then (1 : ℂ) else 0
  let P : Fin m → Op n := fun r ↦ Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (Pmat r)
  have hP_star (r : Fin m) : star (P r) = P r := by
    rw [show P r = Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (Pmat r) from rfl, ← map_star]
    congr 1
    rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
    congr 1; ext j; simp only [Pi.star_apply]; split_ifs <;> simp
  have hP_mul (r s : Fin m) : P r * P s = if r = s then P r else 0 := by
    rw [show P r = Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (Pmat r) from rfl,
      show P s = Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (Pmat s) from rfl, ← map_mul]
    by_cases hrs : r = s
    · subst hrs
      simp only [↓reduceIte]
      congr 1
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; ext j; split_ifs <;> simp
    · simp only [hrs, ↓reduceIte]
      rw [← map_zero (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ))]
      congr 1
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      simp only [Matrix.diagonal_apply, Matrix.zero_apply]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        by_cases hr : i.val % m = r.val
        · have hs : r.val ≠ s.val := fun h ↦ hrs (Fin.ext h)
          simp [hr, hs]
        · simp [hr]
      · simp [hij]
  have hP_sum : ∑ r : Fin m, P r = 1 := by
    change ∑ r : Fin m, Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (Pmat r) = 1
    rw [← map_sum, ← map_one (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ))]
    congr 1
    ext i j
    simp only [Matrix.sum_apply, Pmat, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single ⟨i.val % m, Nat.mod_lt _ (by omega)⟩]
      · simp
      · intro r _ hr
        have hne : i.val % m ≠ r.val := fun h ↦ hr (Fin.ext h.symm)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp [hij]
  -- Extend `{P r}` explicitly using `e - m` matrix units outside `{(r, r) | r < m}`
  let diagM : Finset (Fin n × Fin n) :=
    (Finset.univ : Finset (Fin m)).image fun r ↦ (⟨r.val, by omega⟩, ⟨r.val, by omega⟩)
  have hdiagM_card : diagM.card = m := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_fin m
    · intro r₁ r₂ h
      have := congrArg (fun pq : Fin n × Fin n ↦ pq.1.val) h
      exact Fin.ext this
  let rest : Finset (Fin n × Fin n) := Finset.univ \ diagM
  have hrest_card : rest.card = n ^ 2 - m := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, hdiagM_card, sq]
  have hrem_le : e - m ≤ rest.card := by rw [hrest_card]; omega
  obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hrem_le
  let Bmat : Fin m ⊕ T → Matrix (Fin n) (Fin n) ℂ := fun x ↦
    match x with
    | Sum.inl r => Pmat r
    | Sum.inr pq => Matrix.single pq.1.1 pq.1.2 (1 : ℂ)
  let B : Fin m ⊕ T → Op n := fun x ↦ Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (Bmat x)
  have hB_li : LinearIndependent ℂ B := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hmat : ∑ x : Fin m ⊕ T, c x • Bmat x = 0 := by
      have h1 := congrArg (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).symm hc
      simp only [map_sum, map_smul, map_zero, B, StarAlgEquiv.symm_apply_apply] at h1
      exact h1
    have hc_inl (r : Fin m) : c (Sum.inl r) = 0 := by
      have hentry := congrFun (congrFun hmat ⟨r.val, by omega⟩) ⟨r.val, by omega⟩
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply,
        Fintype.sum_sum_type] at hentry
      have hsum1 : ∑ s : Fin m, c (Sum.inl s) * Bmat (Sum.inl s) ⟨r.val, by omega⟩ ⟨r.val, by omega⟩ =
          c (Sum.inl r) := by
        rw [Finset.sum_eq_single r]
        · have hmod : r.val % m = r.val := Nat.mod_eq_of_lt r.isLt
          simp [Bmat, Pmat, hmod]
        · intro s _ hsr
          have hmod : r.val % m = r.val := Nat.mod_eq_of_lt r.isLt
          have hne : r.val ≠ s.val := fun h ↦ hsr (Fin.ext h.symm)
          simp [Bmat, Pmat, hmod, hne]
        · intro h; exact absurd (Finset.mem_univ r) h
      have hsum2 : ∑ pq : T, c (Sum.inr pq) * Bmat (Sum.inr pq) ⟨r.val, by omega⟩ ⟨r.val, by omega⟩ = 0 := by
        refine Finset.sum_eq_zero fun pq _ ↦ ?_
        have hnot : pq.1 ∉ diagM := (Finset.mem_sdiff.mp (hT_sub pq.2)).2
        have hne : ¬ (pq.1.1 = ⟨r.val, by omega⟩ ∧ pq.1.2 = ⟨r.val, by omega⟩) := by
          rintro ⟨h1, h2⟩
          apply hnot
          refine Finset.mem_image.mpr ⟨r, Finset.mem_univ r, Prod.ext h1.symm h2.symm⟩
        simp only [Bmat, Matrix.single, Matrix.of_apply]
        have hne' : ¬ (pq.1.1 = ⟨r.val, by omega⟩ ∧ pq.1.2 = ⟨r.val, by omega⟩) := hne
        by_cases h1 : pq.1.1 = ⟨r.val, by omega⟩ ∧ pq.1.2 = ⟨r.val, by omega⟩
        · exact absurd h1 hne'
        · simp [h1]
      rw [hsum1, hsum2, add_zero] at hentry
      exact hentry
    intro x
    cases x with
    | inl r => exact hc_inl r
    | inr pq =>
      have hentry := congrFun (congrFun hmat pq.1.1) pq.1.2
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply,
        Fintype.sum_sum_type] at hentry
      have hsum1 : ∑ s : Fin m, c (Sum.inl s) * Bmat (Sum.inl s) pq.1.1 pq.1.2 = 0 :=
        Finset.sum_eq_zero fun s _ ↦ by rw [hc_inl s, zero_mul]
      have hsum2 : ∑ pq' : T, c (Sum.inr pq') * Bmat (Sum.inr pq') pq.1.1 pq.1.2 = c (Sum.inr pq) := by
        rw [Finset.sum_eq_single pq]
        · simp [Bmat, Matrix.single]
        · intro pq' _ hne
          have hne' : ¬ (pq'.1.1 = pq.1.1 ∧ pq'.1.2 = pq.1.2) := by
            rintro ⟨h1, h2⟩
            exact hne (Subtype.ext (Prod.ext h1 h2))
          simp [Bmat, Matrix.single, hne']
        · intro h; exact absurd (Finset.mem_univ pq) h
      rw [hsum1, hsum2, zero_add] at hentry
      exact hentry
  let E : Submodule ℂ (Op n) := Submodule.span ℂ (Set.range B)
  have hE_dim : Module.finrank ℂ E = e := by
    rw [finrank_span_eq_card hB_li, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe, hT_card]
    omega
  have hP_mem (r : Fin m) : P r ∈ E :=
    Submodule.subset_span ⟨Sum.inl r, rfl⟩
  -- Bound the rank of each `P r` by `⌈(n : ℝ) / e⌉₊`
  have hPr_rank (r : Fin m) :
      Module.finrank ℂ (LinearMap.range (P r).toLinearMap) ≤ ⌈(n : ℝ) / e⌉₊ := by
    let Sr : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.val % m = r.val
    have hle_span : LinearMap.range (P r).toLinearMap ≤
        Submodule.span ℂ ((fun j : Fin n ↦ EuclideanSpace.single j (1 : ℂ)) '' (Sr : Set (Fin n))) := by
      rintro _ ⟨x, rfl⟩
      have hexp : P r x = ∑ j ∈ Sr, x j • EuclideanSpace.single j (1 : ℂ) := by
        apply PiLp.ext; intro i
        change (Matrix.mulVec (Pmat r) x.ofLp) i = _
        dsimp only [Pmat]
        rw [Matrix.mulVec_diagonal]
        simp [Sr, EuclideanSpace.single, Pi.single_apply]
      rw [ContinuousLinearMap.coe_coe, hexp]
      exact Submodule.sum_mem _ fun j hj ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
    have hfin_span : Module.finrank ℂ (LinearMap.range (P r).toLinearMap) ≤ Sr.card := by
      calc Module.finrank ℂ (LinearMap.range (P r).toLinearMap)
          ≤ Module.finrank ℂ (Submodule.span ℂ
              ((fun j : Fin n ↦ EuclideanSpace.single j (1 : ℂ)) '' (Sr : Set (Fin n)))) :=
            Submodule.finrank_mono hle_span
        _ ≤ ((Sr.image fun j : Fin n ↦ EuclideanSpace.single j (1 : ℂ)) : Finset (Hilb n)).card := by
            rw [← Finset.coe_image]
            exact finrank_span_finset_le_card _
        _ ≤ Sr.card := Finset.card_image_le
    -- Map `Sr` injectively into `Fin ⌈(n : ℝ) / e⌉₊` via `j ↦ j.val / m`
    have hcard_le : Sr.card ≤ ⌈(n : ℝ) / e⌉₊ := by
      have hdiv_lt (j : Fin n) : j.val / m < ⌈(n : ℝ) / e⌉₊ := by
        by_cases hen' : e ≤ n
        · have hm_eq : m = e := min_eq_left hen'
          have hlt_real : ((j.val / m : ℕ) : ℝ) < (n : ℝ) / e := by
            rw [lt_div_iff₀ (by positivity : (0 : ℝ) < (e : ℝ))]
            have hnat : (j.val / m) * e < n := by
              rw [← hm_eq]
              have := Nat.div_mul_le_self j.val m
              omega
            exact_mod_cast hnat
          have hle_ceil : (n : ℝ) / e ≤ (⌈(n : ℝ) / e⌉₊ : ℝ) := Nat.le_ceil _
          exact_mod_cast hlt_real.trans_le hle_ceil
        · have hm_eq : m = n := min_eq_right (by omega)
          have hq0 : j.val / m = 0 := Nat.div_eq_of_lt (by omega)
          have hpos : (0 : ℝ) < (n : ℝ) / e := by positivity
          have hceil_pos : 0 < ⌈(n : ℝ) / e⌉₊ := Nat.ceil_pos.mpr hpos
          omega
      have hinj : Set.InjOn (fun j : Fin n ↦ (⟨j.val / m, hdiv_lt j⟩ : Fin ⌈(n : ℝ) / e⌉₊))
          (Sr : Set (Fin n)) := by
        intro j₁ hj₁ j₂ hj₂ h
        have hq : j₁.val / m = j₂.val / m := congrArg Fin.val h
        have hr1 : j₁.val % m = r.val := (Finset.mem_filter.mp hj₁).2
        have hr2 : j₂.val % m = r.val := (Finset.mem_filter.mp hj₂).2
        have h1 := Nat.div_add_mod j₁.val m
        have h2 := Nat.div_add_mod j₂.val m
        rw [hq, hr1, ← hr2] at h1
        exact Fin.ext (h1.symm.trans h2)
      calc Sr.card
          = (Sr.image fun j : Fin n ↦ (⟨j.val / m, hdiv_lt j⟩ : Fin ⌈(n : ℝ) / e⌉₊)).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset (Fin ⌈(n : ℝ) / e⌉₊)).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = ⌈(n : ℝ) / e⌉₊ := Finset.card_fin _
    exact hfin_span.trans hcard_le
  -- Conclude the upper bound for every code `C` correcting `E`
  refine ⟨E, hE_dim, fun C hC ↦ ?_⟩
  by_cases hCbot : C = ⊥
  · subst hCbot; simp
  obtain ⟨v₀, hv₀C, hv₀_ne⟩ : ∃ v₀ ∈ C, v₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hCbot (eq_bot_iff.mpr fun x hx ↦ h x hx)
  have hs_ex (r : Fin m) : ∃ s : ℂ,
      C.starProjection * P r * C.starProjection = s • C.starProjection := by
    obtain ⟨s, hs⟩ := hC (P r) (hP_mem r) (P r) (hP_mem r)
    rw [hP_star r, hP_mul r r] at hs
    simp only [↓reduceIte] at hs
    exact ⟨s, hs⟩
  choose s hs using hs_ex
  have hstar_self : ∀ x ∈ C, C.starProjection x = x := fun x hx ↦
    Submodule.eq_starProjection_of_mem_orthogonal hx (by rw [sub_self]; exact Cᗮ.zero_mem)
  have hsum_eq : ∑ r : Fin m, s r = 1 := by
    have h1 : (∑ r : Fin m, s r) • C.starProjection = C.starProjection := by
      calc (∑ r : Fin m, s r) • C.starProjection
          = ∑ r : Fin m, s r • C.starProjection := Finset.sum_smul
        _ = ∑ r : Fin m, C.starProjection * P r * C.starProjection := by
            refine Finset.sum_congr rfl fun r _ ↦ (hs r).symm
        _ = C.starProjection * (∑ r : Fin m, P r) * C.starProjection := by
            rw [Finset.mul_sum, Finset.sum_mul]
        _ = C.starProjection * C.starProjection := by rw [hP_sum, mul_one]
        _ = C.starProjection := by
            ext1 x
            rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
            exact hstar_self _ (Submodule.starProjection_apply_mem C x)
    have hv := congrArg (fun T : Op n ↦ T v₀) h1
    have hpv₀ : C.starProjection v₀ = v₀ := hstar_self v₀ hv₀C
    simp only [FunLike.coe_smul, Pi.smul_apply, hpv₀] at hv
    have : (∑ r : Fin m, s r - 1) • v₀ = 0 := by
      rw [sub_smul, one_smul, hv, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right hv₀_ne)
  have hex_ne : ∃ r : Fin m, s r ≠ 0 := by
    by_contra hall
    push Not at hall
    have : ∑ r : Fin m, s r = 0 := Finset.sum_eq_zero fun r _ ↦ hall r
    rw [this] at hsum_eq
    exact zero_ne_one hsum_eq
  obtain ⟨r, hsr⟩ := hex_ne
  let f : C →ₗ[ℂ] LinearMap.range (P r).toLinearMap :=
    { toFun := fun x ↦ ⟨P r x.1, x.1, rfl⟩
      map_add' := fun x y ↦ Subtype.ext (map_add (P r) x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (map_smul (P r) c x.1) }
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have hsub : P r (x.1 - y.1) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact congrArg Subtype.val hxy
    have hz : x.1 - y.1 ∈ C := C.sub_mem x.2 y.2
    have hv := congrArg (fun T : Op n ↦ T (x.1 - y.1)) (hs r)
    have hproj : C.starProjection (x.1 - y.1) = x.1 - y.1 := hstar_self _ hz
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      FunLike.coe_smul, Pi.smul_apply, hproj, hsub, map_zero] at hv
    have hxmy : x.1 - y.1 = 0 := (smul_eq_zero.mp hv.symm).resolve_left hsr
    exact Subtype.ext (sub_eq_zero.mp hxmy)
  exact (LinearMap.finrank_le_finrank_of_injective hf_inj).trans (hPr_rank r)

end OpenQuantumProblem14
