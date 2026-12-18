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
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Order.Compact

/-!
# Open Quantum Problem 14: Knill–Laflamme–Viola Lower Bound (Theorem 4)

Proves `OpenQuantumProblem14.tough_error_models.variants.lower_bound_of_one_mem`: for any positive
ambient dimension $n > 0$, any $e$-dimensional error model $E$ on $\mathbb{C}^n$ containing the
identity operator (so $e \ge 1$) is corrected by a quantum code $C \subseteq \mathbb{C}^n$ of
dimension at least $n / (e^2 (e^2 + 1))$. In dimension $n = 0$ (where $1 = 0$ on $\mathbb{C}^0$, so
$e = 0$ is also admitted), Lean evaluates $0 / 0$ to $0$ and the zero code $C = \bot$ satisfies
the bound.

The proof is completely self-contained and proceeds in three parts:
1. Bárány's Colorful Carathéodory theorem (via minimum-norm optimization over the compact standard
   simplex and a Carathéodory linear-dependence drop).
2. Sarkaria's tensor-product proof of Tverberg's theorem from Colorful Carathéodory.
3. The Knill–Laflamme–Viola greedy orthogonal frame construction on the $*$-closed operator space
   $S = \operatorname{span}\{A^* B \mid A, B \in E\}$ of dimension $D \le e^2$, followed by
   Tverberg's theorem in $\mathbb{R}^D$ to partition the frame into $r \ge \lceil n / (D(D+1)) \rceil$
   blocks yielding an $r$-dimensional Knill–Laflamme code.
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

/-! ### Part 1: Bárány's Colorful Carathéodory Theorem -/

/-- Bárány's Colorful Carathéodory Theorem in $\mathbb{R}^m$: if $m + 1$ finite families
$V_0, \dots, V_m \subseteq \mathbb{R}^m$ each contain $0$ in their convex hull, then there is a
rainbow selection containing $0$ in its convex hull. -/
private lemma colorful_caratheodory {m : ℕ} {κ : Type*} [Fintype κ] [Nonempty κ]
    (V : Fin (m + 1) → κ → EuclideanSpace ℝ (Fin m))
    (h0 : ∀ i : Fin (m + 1), ∃ w : κ → ℝ, (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧
      ∑ j, w j • V i j = 0) :
    ∃ (s : Fin (m + 1) → κ) (c : Fin (m + 1) → ℝ),
      (∀ i, 0 ≤ c i) ∧ (∑ i, c i = 1) ∧ ∑ i, c i • V i (s i) = 0 := by
  let S : Set (Fin (m + 1) → ℝ) := { c | (∀ i, 0 ≤ c i) ∧ ∑ i, c i = 1 }
  have hS_comp : IsCompact S := by
    have hbox : IsCompact (Set.pi Set.univ fun _ : Fin (m + 1) ↦ Set.Icc (0 : ℝ) 1) :=
      isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hsub : S ⊆ Set.pi Set.univ fun _ : Fin (m + 1) ↦ Set.Icc (0 : ℝ) 1 := by
      intro c hc i _
      refine ⟨hc.1 i, ?_⟩
      calc c i ≤ ∑ j : Fin (m + 1), c j :=
            Finset.single_le_sum (fun j _ ↦ hc.1 j) (Finset.mem_univ i)
        _ = 1 := hc.2
    have hclosed : IsClosed S := by
      have h1 : IsClosed { c : Fin (m + 1) → ℝ | ∀ i, 0 ≤ c i } := by
        simpa only [Set.ofPred_forall] using
          isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
      have h2 : IsClosed { c : Fin (m + 1) → ℝ | ∑ i, c i = 1 } :=
        isClosed_eq (continuous_finsetSum Finset.univ fun i _ ↦ continuous_apply i) continuous_const
      exact h1.inter h2
    exact hbox.of_isClosed_subset hclosed hsub
  have hS_ne : S.Nonempty := ⟨fun i ↦ if i = 0 then 1 else 0, by
    refine ⟨fun i ↦ ?_, by simp⟩
    dsimp only
    split_ifs <;> norm_num⟩
  -- For each rainbow choice `s`, minimize `‖∑ i, c i • V i (s i)‖ ^ 2` over the standard simplex
  have hex_min (s : Fin (m + 1) → κ) :
      ∃ c ∈ S, IsMinOn (fun c : Fin (m + 1) → ℝ ↦ ‖∑ i, c i • V i (s i)‖ ^ 2) S c := by
    refine hS_comp.exists_isMinOn hS_ne ?_
    have hcont : Continuous (fun c : Fin (m + 1) → ℝ ↦ ∑ i, c i • V i (s i)) :=
      continuous_finsetSum Finset.univ fun i _ ↦ (continuous_apply i).smul continuous_const
    exact (hcont.norm.pow 2).continuousOn
  choose c_opt hc_mem hc_min using hex_min
  -- Minimize over the finite nonempty set of all rainbow choices `s : Fin (m + 1) → κ`
  let val (s : Fin (m + 1) → κ) : ℝ := ‖∑ i, c_opt s i • V i (s i)‖ ^ 2
  have huniv_ne : (Finset.univ : Finset (Fin (m + 1) → κ)).Nonempty := Finset.univ_nonempty
  obtain ⟨s, -, hs_min⟩ := Finset.exists_min_image Finset.univ val huniv_ne
  set c : Fin (m + 1) → ℝ := c_opt s
  set p : EuclideanSpace ℝ (Fin m) := ∑ i, c i • V i (s i)
  have hglobal (s' : Fin (m + 1) → κ) (c' : Fin (m + 1) → ℝ) (hc' : c' ∈ S) :
      ‖p‖ ^ 2 ≤ ‖∑ i, c' i • V i (s' i)‖ ^ 2 := by
    calc ‖p‖ ^ 2 = val s := rfl
      _ ≤ val s' := hs_min s' (Finset.mem_univ s')
      _ ≤ ‖∑ i, c' i • V i (s' i)‖ ^ 2 := isMinOn_iff.mp (hc_min s') c' hc'
  -- Show `p = 0` by contradiction
  suffices hp0 : p = 0 by
    exact ⟨s, c, (hc_mem s).1, (hc_mem s).2, hp0⟩
  by_contra hp_ne
  have hp_pos : 0 < ‖p‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hp_ne)
  -- Helper: convex combination of `c₁ ∈ S` and `Pi.single k 1` lies in `S`
  have hconv_mem {c₁ : Fin (m + 1) → ℝ} (hc₁ : c₁ ∈ S) (k : Fin (m + 1)) {t : ℝ}
      (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
      (fun i ↦ (1 - t) * c₁ i + t * (if i = k then (1 : ℝ) else 0)) ∈ S := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · have h1 : 0 ≤ (1 - t) * c₁ i := mul_nonneg (sub_nonneg.mpr ht1) (hc₁.1 i)
      have h2 : 0 ≤ t * (if i = k then (1 : ℝ) else 0) := by split_ifs <;> linarith
      linarith
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hc₁.2]
      simp [Finset.sum_ite_eq']
  -- Step 1: First-order optimality gives `‖p‖ ^ 2 ≤ inner ℝ p (V i (s i))` for every `i`
  have hopt (i : Fin (m + 1)) : ‖p‖ ^ 2 ≤ inner ℝ p (V i (s i)) := by
    by_contra hlt
    push Not at hlt
    set d := V i (s i) - p
    have hd_neg : inner ℝ p d < 0 := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq]
      linarith
    set t : ℝ := min (1 / 2) ((-inner ℝ p d) / (‖d‖ ^ 2 + 1))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos (neg_pos.mpr hd_neg) (by positivity))
    have ht_le1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
    let c' : Fin (m + 1) → ℝ := fun j ↦ (1 - t) * c j + t * (if j = i then 1 else 0)
    have hc'_mem : c' ∈ S := hconv_mem (hc_mem s) i ht_pos.le ht_le1
    have hsum' : ∑ j, c' j • V j (s j) = p + t • d := by
      have h1 : ∑ j, c' j • V j (s j) = (1 - t) • p + t • V i (s i) := by
        simp only [c', add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]
        congr 1
        simp [ite_smul, Finset.sum_ite_eq']
      rw [h1]
      simp only [d, sub_smul, smul_sub, one_smul]
      abel
    have hle := hglobal s c' hc'_mem
    rw [hsum', norm_add_sq_real, norm_smul, Real.norm_of_nonneg ht_pos.le,
      inner_smul_right] at hle
    have ht_bound : t * (‖d‖ ^ 2 + 1) ≤ -inner ℝ p d := by
      have hmin : t ≤ (-inner ℝ p d) / (‖d‖ ^ 2 + 1) := min_le_right _ _
      exact (le_div_iff₀ (by positivity : (0 : ℝ) < ‖d‖ ^ 2 + 1)).mp hmin
    have hquad : t ^ 2 * ‖d‖ ^ 2 < -t * inner ℝ p d := by
      have h1 : t * ‖d‖ ^ 2 < -inner ℝ p d := by linarith
      nlinarith
    nlinarith [sq_nonneg t]
  -- Step 2: Find `k : Fin (m + 1)` and `c' ∈ S` with `c' k = 0` and `∑ i, c' i • V i (s i) = p`
  have hex_drop : ∃ (k : Fin (m + 1)) (c' : Fin (m + 1) → ℝ),
      c' ∈ S ∧ c' k = 0 ∧ ∑ i, c' i • V i (s i) = p := by
    by_cases hzero : ∃ k : Fin (m + 1), c k = 0
    · obtain ⟨k, hk⟩ := hzero
      exact ⟨k, c, hc_mem s, hk, rfl⟩
    · push Not at hzero
      have hc_pos (i : Fin (m + 1)) : 0 < c i := lt_of_le_of_ne ((hc_mem s).1 i) (Ne.symm (hzero i))
      -- Every `V i (s i)` lies on the hyperplane `inner ℝ p x = ‖p‖ ^ 2`
      have hhyp (i : Fin (m + 1)) : inner ℝ p (V i (s i)) = ‖p‖ ^ 2 := by
        have hsum_zero : ∑ j : Fin (m + 1), c j * (inner ℝ p (V j (s j)) - ‖p‖ ^ 2) = 0 := by
          have h1 : ∑ j : Fin (m + 1), c j * inner ℝ p (V j (s j)) = ‖p‖ ^ 2 := by
            rw [← real_inner_self_eq_norm_sq p]
            conv_rhs => rw [show p = ∑ j, c j • V j (s j) from rfl]
            rw [inner_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [inner_smul_right]
          have h2 : ∑ j : Fin (m + 1), c j * ‖p‖ ^ 2 = ‖p‖ ^ 2 := by
            rw [← Finset.sum_mul, (hc_mem s).2, one_mul]
          simp only [mul_sub, Finset.sum_sub_distrib, h1, h2, sub_self]
        have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦
          mul_nonneg (hc_pos j).le (sub_nonneg.mpr (hopt j)))).mp hsum_zero i (Finset.mem_univ i)
        have hsub0 : inner ℝ p (V i (s i)) - ‖p‖ ^ 2 = 0 :=
          (mul_eq_zero.mp hterm).resolve_left (hc_pos i).ne'
        linarith
      -- Linear map `L : (Fin (m+1) → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin m) × ℝ)` lands in `ker φ`
      let L : (Fin (m + 1) → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin m) × ℝ) :=
        { toFun := fun μ ↦ (∑ i, μ i • V i (s i), ∑ i, μ i)
          map_add' := fun μ ν ↦ by
            ext
            · simp [add_smul, Finset.sum_add_distrib]
            · simp [Finset.sum_add_distrib]
          map_smul' := fun r μ ↦ by
            ext
            · simp [mul_smul, Finset.smul_sum]
            · simp [Finset.mul_sum] }
      let φ : (EuclideanSpace ℝ (Fin m) × ℝ) →ₗ[ℝ] ℝ :=
        { toFun := fun q ↦ inner ℝ p q.1 - q.2 * ‖p‖ ^ 2
          map_add' := fun q₁ q₂ ↦ by simp [inner_add_right]; ring
          map_smul' := fun r q ↦ by simp [inner_smul_right]; ring }
      have hrange_le : LinearMap.range L ≤ LinearMap.ker φ := by
        rintro _ ⟨μ, rfl⟩
        rw [LinearMap.mem_ker]
        simp only [φ, L, LinearMap.coe_mk, AddHom.coe_mk, inner_sum, inner_smul_right, hhyp,
          ← Finset.sum_mul, sub_self]
      have hφ_ne : LinearMap.range φ ≠ ⊥ := by
        intro hbot
        have hmem : φ (0, 1) ∈ LinearMap.range φ := ⟨(0, 1), rfl⟩
        rw [hbot, Submodule.mem_bot] at hmem
        simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, inner_zero_right, one_mul, zero_sub,
          neg_eq_zero] at hmem
        linarith
      have hφ_range_pos : 1 ≤ Module.finrank ℝ (LinearMap.range φ) := by
        by_contra h0
        have : Module.finrank ℝ (LinearMap.range φ) = 0 := by omega
        exact hφ_ne (Submodule.finrank_eq_zero.mp this)
      have hker_φ_le : Module.finrank ℝ (LinearMap.ker φ) ≤ m := by
        have hdim := LinearMap.finrank_range_add_finrank_ker φ
        have hprod : Module.finrank ℝ (EuclideanSpace ℝ (Fin m) × ℝ) = m + 1 := by
          rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]
        omega
      have hker_L_pos : 1 ≤ Module.finrank ℝ (LinearMap.ker L) := by
        have hdim := LinearMap.finrank_range_add_finrank_ker L
        have hdom : Module.finrank ℝ (Fin (m + 1) → ℝ) = m + 1 := by
          rw [Module.finrank_fin_fun]
        have hr_le : Module.finrank ℝ (LinearMap.range L) ≤ Module.finrank ℝ (LinearMap.ker φ) :=
          Submodule.finrank_mono hrange_le
        omega
      have hker_L_ne : LinearMap.ker L ≠ ⊥ := by
        intro hbot
        rw [hbot, finrank_bot] at hker_L_pos
        omega
      obtain ⟨μ, hμ_mem, hμ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_L_ne
      rw [LinearMap.mem_ker] at hμ_mem
      have hμ_vec : ∑ i, μ i • V i (s i) = 0 := congrArg Prod.fst hμ_mem
      have hμ_sum : ∑ i, μ i = 0 := congrArg Prod.snd hμ_mem
      -- Some coordinate `μ i₀` must be strictly positive
      have hex_pos : ∃ i₀ : Fin (m + 1), 0 < μ i₀ := by
        by_contra hle
        push Not at hle
        have hall0 : ∀ i : Fin (m + 1), μ i = 0 := by
          have hneg_sum : ∑ i : Fin (m + 1), (-μ i) = 0 := by
            rw [Finset.sum_neg_distrib, hμ_sum, neg_zero]
          intro i
          have h := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ neg_nonneg.mpr (hle j))).mp
            hneg_sum i (Finset.mem_univ i)
          linarith
        exact hμ_ne (funext hall0)
      let P_pos : Finset (Fin (m + 1)) := Finset.univ.filter (fun i ↦ 0 < μ i)
      have hP_ne : P_pos.Nonempty := by
        obtain ⟨i₀, hi₀⟩ := hex_pos
        exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
      obtain ⟨k, hk_mem, hk_min⟩ := Finset.exists_min_image P_pos (fun i ↦ c i / μ i) hP_ne
      have hμk_pos : 0 < μ k := (Finset.mem_filter.mp hk_mem).2
      set t : ℝ := c k / μ k
      have ht_pos : 0 < t := div_pos (hc_pos k) hμk_pos
      let c' : Fin (m + 1) → ℝ := fun i ↦ c i - t * μ i
      refine ⟨k, c', ⟨fun i ↦ ?_, ?_⟩, ?_, ?_⟩
      · by_cases hi : 0 < μ i
        · have hle : t ≤ c i / μ i := hk_min i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
          have := (le_div_iff₀ hi).mp hle
          linarith
        · push Not at hi
          have : t * μ i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_pos.le hi
          linarith [hc_pos i]
      · simp only [c', Finset.sum_sub_distrib, ← Finset.mul_sum, hμ_sum, mul_zero, sub_zero]
        exact (hc_mem s).2
      · simp only [c', t, div_mul_cancel₀ _ hμk_pos.ne', sub_self]
      · simp only [c', sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, hμ_vec,
          smul_zero, sub_zero]
        rfl
  -- Step 3: Swap color `k` to a vector `V k j₀` with `inner ℝ p (V k j₀) ≤ 0` and decrease `‖p‖`
  obtain ⟨k, c', hc'_mem, hc'k, hc'_sum⟩ := hex_drop
  obtain ⟨w, hw_nn, hw_sum, hw_zero⟩ := h0 k
  have hex_j₀ : ∃ j₀ : κ, inner ℝ p (V k j₀) ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hinner_sum : ∑ j : κ, w j * inner ℝ p (V k j) = 0 := by
      have h1 : inner ℝ p (∑ j, w j • V k j) = 0 := by rw [hw_zero, inner_zero_right]
      rw [inner_sum] at h1
      simpa only [inner_smul_right] using h1
    have hall0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦
      mul_nonneg (hw_nn j) (hpos j).le)).mp hinner_sum
    have hw0 : ∀ j : κ, w j = 0 := fun j ↦
      (mul_eq_zero.mp (hall0 j (Finset.mem_univ j))).resolve_right (hpos j).ne'
    have : ∑ j : κ, w j = 0 := Finset.sum_eq_zero fun j _ ↦ hw0 j
    linarith
  obtain ⟨j₀, hj₀⟩ := hex_j₀
  let s' : Fin (m + 1) → κ := Function.update s k j₀
  have hsum_s' : ∑ i, c' i • V i (s' i) = p := by
    rw [← hc'_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hik : i = k
    · subst hik; simp [hc'k]
    · simp [s', Function.update_of_ne hik]
  set d := V k j₀ - p
  have hd_le : inner ℝ p d ≤ -‖p‖ ^ 2 := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq]
    linarith
  set t : ℝ := min (1 / 2) (‖p‖ ^ 2 / (‖d‖ ^ 2 + 1))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hp_pos (by positivity))
  have ht_le1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
  let c'' : Fin (m + 1) → ℝ := fun i ↦ (1 - t) * c' i + t * (if i = k then 1 else 0)
  have hc''_mem : c'' ∈ S := hconv_mem hc'_mem k ht_pos.le ht_le1
  have hsum'' : ∑ i, c'' i • V i (s' i) = p + t • d := by
    have h1 : ∑ i, c'' i • V i (s' i) = (1 - t) • p + t • V k j₀ := by
      simp only [c'', add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, hsum_s']
      congr 1
      simp [ite_smul, Finset.sum_ite_eq', s']
    rw [h1]
    simp only [d, sub_smul, smul_sub, one_smul]
    abel
  have hle := hglobal s' c'' hc''_mem
  rw [hsum'', norm_add_sq_real, norm_smul, Real.norm_of_nonneg ht_pos.le, inner_smul_right] at hle
  have ht_bound : t * (‖d‖ ^ 2 + 1) ≤ ‖p‖ ^ 2 :=
    (le_div_iff₀ (by positivity : (0 : ℝ) < ‖d‖ ^ 2 + 1)).mp (min_le_right _ _)
  have h1 : t * ‖d‖ ^ 2 < ‖p‖ ^ 2 := by linarith
  have h2 : t ^ 2 * ‖d‖ ^ 2 < t * ‖p‖ ^ 2 := by nlinarith
  have h3 : 2 * t * inner ℝ p d ≤ -2 * t * ‖p‖ ^ 2 := by nlinarith
  nlinarith

/-! ### Part 2: Sarkaria's Proof of Tverberg's Theorem -/

/-- Tverberg's Theorem (for $r \ge 2$): any $(d+1)(r-1) + 1$ points in $\mathbb{R}^d$ can be
partitioned into $r$ blocks whose convex hulls share a common point $z \in \mathbb{R}^d$. -/
private lemma tverberg {d r : ℕ} (hr : 2 ≤ r)
    (x : Fin ((d + 1) * (r - 1) + 1) → Fin d → ℝ) :
    ∃ (part : Fin ((d + 1) * (r - 1) + 1) → Fin r)
      (μ : Fin ((d + 1) * (r - 1) + 1) → ℝ) (z : Fin d → ℝ),
      (∀ i, 0 ≤ μ i) ∧
      (∀ s : Fin r, ∑ i ∈ Finset.univ.filter (fun i ↦ part i = s), μ i = 1) ∧
      (∀ s : Fin r, ∀ a : Fin d,
        ∑ i ∈ Finset.univ.filter (fun i ↦ part i = s), μ i * x i a = z a) := by
  have hr_pos : 0 < r := by omega
  have : Nonempty (Fin r) := ⟨⟨0, hr_pos⟩⟩
  let m : ℕ := (d + 1) * (r - 1)
  let e : Fin (d + 1) × Fin (r - 1) ≃ Fin m := finProdFinEquiv
  -- Lift `x i` to `(x i, 1) ∈ ℝ^(d+1)`
  let xbar (i : Fin (m + 1)) (a : Fin (d + 1)) : ℝ :=
    if h : a.val < d then x i ⟨a.val, h⟩ else 1
  -- Simplex vertices `u 0, ..., u (r-1) ∈ ℝ^(r-1)` with `∑ s, u s = 0`
  let u (s : Fin r) (b : Fin (r - 1)) : ℝ :=
    if s.val < r - 1 then (if s.val = b.val then 1 else 0) else -1
  let last : Fin r := ⟨r - 1, by omega⟩
  have hu_sum (b : Fin (r - 1)) : ∑ s : Fin r, u s b = 0 := by
    let sb : Fin r := ⟨b.val, by omega⟩
    have hsb_ne : sb ≠ last := by
      intro h; have := congrArg Fin.val h; dsimp [sb, last] at this; omega
    have hsum : ∑ s : Fin r, u s b = u sb b + u last b := by
      have hzero : ∀ s ∈ (Finset.univ : Finset (Fin r)), s ∉ ({sb, last} : Finset (Fin r)) →
          u s b = 0 := by
        intro s _ hs
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
        have h1 : s.val ≠ b.val := fun h ↦ hs.1 (Fin.ext h)
        have h2 : s.val < r - 1 := by
          have : s.val ≠ r - 1 := fun h ↦ hs.2 (Fin.ext h)
          omega
        simp [u, h2, h1]
      rw [← Finset.sum_subset (Finset.subset_univ {sb, last}) hzero,
        Finset.sum_pair hsb_ne]
    rw [hsum]
    have h1 : u sb b = 1 := by simp [u, sb, b.isLt]
    have h2 : u last b = -1 := by simp [u, last]
    linarith
  have hu_const (α : Fin r → ℝ) (hα : ∀ b : Fin (r - 1), ∑ s : Fin r, α s * u s b = 0)
      (s : Fin r) : α s = α last := by
    by_cases hs : s.val < r - 1
    · let b : Fin (r - 1) := ⟨s.val, hs⟩
      have hs_ne : s ≠ last := by
        intro h; have := congrArg Fin.val h; dsimp [last] at this; omega
      have hzero : ∀ t ∈ (Finset.univ : Finset (Fin r)), t ∉ ({s, last} : Finset (Fin r)) →
          α t * u t b = 0 := by
        intro t _ ht
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
        have h1 : t.val ≠ b.val := fun h ↦ ht.1 (Fin.ext h)
        have h2 : t.val < r - 1 := by
          have : t.val ≠ r - 1 := fun h ↦ ht.2 (Fin.ext h)
          omega
        simp [u, h2, h1]
      have hsum : ∑ t : Fin r, α t * u t b = α s * u s b + α last * u last b := by
        rw [← Finset.sum_subset (Finset.subset_univ {s, last}) hzero, Finset.sum_pair hs_ne]
      have h0 := hα b
      rw [hsum] at h0
      have h1 : u s b = 1 := by simp [u, b, hs]
      have h2 : u last b = -1 := by simp [u, last]
      rw [h1, h2] at h0
      linarith
    · have hse : s = last := Fin.ext (by dsimp [last]; omega)
      rw [hse]
  -- Color sets `V i s = xbar i ⊗ u s ∈ ℝ^m`
  let V (i : Fin (m + 1)) (s : Fin r) : EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 (fun p : Fin m ↦ xbar i (e.symm p).1 * u s (e.symm p).2)
  have h0 (i : Fin (m + 1)) : ∃ w : Fin r → ℝ, (∀ s, 0 ≤ w s) ∧ (∑ s, w s = 1) ∧
      ∑ s, w s • V i s = 0 := by
    refine ⟨fun _ ↦ (r : ℝ)⁻¹, fun _ ↦ by positivity, ?_, ?_⟩
    · simp [hr_pos.ne']
    · apply PiLp.ext; intro p
      have hsum_app : (∑ s : Fin r, (r : ℝ)⁻¹ • V i s) p =
          ∑ s : Fin r, (r : ℝ)⁻¹ * (xbar i (e.symm p).1 * u s (e.symm p).2) := by
        rw [WithLp.ofLp_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rfl
      change (∑ s : Fin r, (r : ℝ)⁻¹ • V i s) p = 0
      rw [hsum_app]
      have hfact : ∑ s : Fin r, (r : ℝ)⁻¹ * (xbar i (e.symm p).1 * u s (e.symm p).2) =
          (r : ℝ)⁻¹ * xbar i (e.symm p).1 * ∑ s : Fin r, u s (e.symm p).2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ by ring
      rw [hfact, hu_sum, mul_zero]
  obtain ⟨part, c, hc_nn, hc_sum, hV_zero⟩ := colorful_caratheodory V h0
  -- Group by `s = part i`
  let α (a : Fin (d + 1)) (s : Fin r) : ℝ :=
    ∑ i ∈ Finset.univ.filter (fun i ↦ part i = s), c i * xbar i a
  have hα_const (a : Fin (d + 1)) (s : Fin r) : α a s = α a last := by
    refine hu_const (α a) (fun b ↦ ?_) s
    have hp : ∑ i : Fin (m + 1), c i * (xbar i a * u (part i) b) = 0 := by
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v.ofLp (e (a, b))) hV_zero
      rw [WithLp.ofLp_sum, Finset.sum_apply] at h1
      simpa only [V, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp,
        Equiv.symm_apply_apply, PiLp.zero_apply] using h1
    rw [← hp]
    calc ∑ t : Fin r, α a t * u t b
        = ∑ t : Fin r, ∑ i ∈ Finset.univ.filter (fun i ↦ part i = t),
            c i * (xbar i a * u (part i) b) := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hpi : part i = t := (Finset.mem_filter.mp hi).2
          rw [hpi]; ring
      _ = ∑ i : Fin (m + 1), c i * (xbar i a * u (part i) b) :=
          Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
  -- Look at the last coordinate `a = ⟨d, _⟩` where `xbar i a = 1`
  let ad : Fin (d + 1) := ⟨d, Nat.lt_succ_self d⟩
  have hα_ad (s : Fin r) :
      ∑ i ∈ Finset.univ.filter (fun i ↦ part i = s), c i = α ad last := by
    have h1 : α ad s = α ad last := hα_const ad s
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [xbar, ad]
  have hr_mul : (r : ℝ) * α ad last = 1 := by
    calc (r : ℝ) * α ad last
        = ∑ s : Fin r, α ad last := by simp
      _ = ∑ s : Fin r, ∑ i ∈ Finset.univ.filter (fun i ↦ part i = s), c i := by
          refine Finset.sum_congr rfl fun s _ ↦ (hα_ad s).symm
      _ = ∑ i : Fin (m + 1), c i :=
          Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
      _ = 1 := hc_sum
  refine ⟨part, fun i ↦ (r : ℝ) * c i, fun a ↦ (r : ℝ) * α ⟨a.val, by omega⟩ last,
    fun i ↦ mul_nonneg (Nat.cast_nonneg r) (hc_nn i), fun s ↦ ?_, fun s a ↦ ?_⟩
  · dsimp only
    rw [← Finset.mul_sum, hα_ad s, hr_mul]
  · dsimp only
    have hstep : ∑ i ∈ Finset.univ.filter (fun i ↦ part i = s), (r : ℝ) * c i * x i a =
        (r : ℝ) * α ⟨a.val, by omega⟩ s := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [xbar, a.isLt, mul_assoc]
    rw [hstep, hα_const]

/-! ### Part 3: Knill–Laflamme–Viola Greedy Frame and Code Construction -/

private lemma finrank_iSup_le_sum {ι : Type*} [Fintype ι] {𝕜 : Type*} [DivisionRing 𝕜]
    {V : Type*} [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
    (M : ι → Submodule 𝕜 V) :
    Module.finrank 𝕜 (⨆ i : ι, M i : Submodule 𝕜 V) ≤ ∑ i : ι, Module.finrank 𝕜 (M i) := by
  classical
  have hfin (s : Finset ι) :
      Module.finrank 𝕜 (s.sup M : Submodule 𝕜 V) ≤ ∑ i ∈ s, Module.finrank 𝕜 (M i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sup_insert, Finset.sum_insert ha]
      have h := Submodule.finrank_sup_add_finrank_inf_eq (M a) (s.sup M)
      omega
  have heq : (⨆ i : ι, M i : Submodule 𝕜 V) = Finset.univ.sup M := by
    simp [Finset.sup_eq_iSup]
  rw [heq]
  exact hfin Finset.univ

/-- Greedy orthogonality (KLV Theorem 3): if `(t - 1) * finrank S < n`, there exist `t` orthonormal
vectors `w : Fin t → Hilb n` satisfying `⟨w i, X (w j)⟩ = 0` for all `i ≠ j` and all `X ∈ S`. -/
private lemma exists_orthogonal_frame {n : ℕ} (S : Submodule ℂ (Op n))
    (h1 : (1 : Op n) ∈ S) (hstar : ∀ X ∈ S, star X ∈ S) :
    ∀ t : ℕ, (t = 0 ∨ (t - 1) * Module.finrank ℂ S < n) →
      ∃ w : Fin t → Hilb n, Orthonormal ℂ w ∧
        ∀ i j : Fin t, i ≠ j → ∀ X ∈ S, inner ℂ (w i) (X (w j)) = 0 := by
  intro t
  induction t with
  | zero =>
    intro _
    exact ⟨Fin.elim0, ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩, fun i ↦ Fin.elim0 i⟩
  | succ t ih =>
    intro ht
    have hlt : t * Module.finrank ℂ S < n := by
      rcases ht with h0 | hlt
      · omega
      · simpa using hlt
    have ht_prev : t = 0 ∨ (t - 1) * Module.finrank ℂ S < n := by
      by_cases h0 : t = 0
      · exact Or.inl h0
      · right
        have hle : (t - 1) * Module.finrank ℂ S ≤ t * Module.finrank ℂ S :=
          Nat.mul_le_mul_right _ (Nat.sub_le t 1)
        omega
    obtain ⟨w, hw_orth, hw_sep⟩ := ih ht_prev
    -- Subspace `U = span { X (w i) | i : Fin t, X ∈ S }` has `finrank ≤ t * finrank S < n`
    let eval (i : Fin t) : S →ₗ[ℂ] Hilb n :=
      { toFun := fun X ↦ (X : Op n) (w i)
        map_add' := fun X Y ↦ rfl
        map_smul' := fun c X ↦ rfl }
    let U : Submodule ℂ (Hilb n) := ⨆ i : Fin t, LinearMap.range (eval i)
    have hU_dim : Module.finrank ℂ U < n := by
      calc Module.finrank ℂ U
          ≤ ∑ i : Fin t, Module.finrank ℂ (LinearMap.range (eval i)) :=
            finrank_iSup_le_sum _
        _ ≤ ∑ _i : Fin t, Module.finrank ℂ S :=
            Finset.sum_le_sum fun i _ ↦ LinearMap.finrank_range_le (eval i)
        _ = t * Module.finrank ℂ S := by simp
        _ < n := hlt
    have hU_orth_ne : Uᗮ ≠ ⊥ := by
      intro hbot
      have hadd := Submodule.finrank_add_finrank_orthogonal U
      rw [hbot, finrank_bot, add_zero, finrank_euclideanSpace_fin] at hadd
      omega
    obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU_orth_ne
    have hu_norm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
    let v : Hilb n := ((‖u‖ : ℂ)⁻¹) • u
    have hv_mem : v ∈ Uᗮ := Submodule.smul_mem _ _ hu_mem
    have hv_norm : ‖v‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hu_norm_pos.le,
        inv_mul_cancel₀ hu_norm_pos.ne']
    have hv_inner_X (i : Fin t) (X : Op n) (hX : X ∈ S) : inner ℂ (X (w i)) v = 0 := by
      have hmem : X (w i) ∈ U := by
        refine Submodule.mem_iSup_of_mem i ?_
        exact ⟨⟨X, hX⟩, rfl⟩
      have := (Submodule.mem_orthogonal U v).mp hv_mem (X (w i)) hmem
      exact this
    have hv_inner_X_left (i : Fin t) (X : Op n) (hX : X ∈ S) : inner ℂ v (X (w i)) = 0 := by
      rw [← inner_conj_symm, hv_inner_X i X hX, map_zero]
    have hv_inner_X_right (i : Fin t) (X : Op n) (hX : X ∈ S) : inner ℂ (w i) (X v) = 0 := by
      have hadj : inner ℂ (w i) (X v) = inner ℂ ((star X) (w i)) v := by
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
      rw [hadj]
      exact hv_inner_X i (star X) (hstar X hX)
    let w' : Fin (t + 1) → Hilb n := Fin.snoc w v
    refine ⟨w', ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩, fun i j hij X hX ↦ ?_⟩
    · refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · simp [w', hv_norm]
      · simp [w', hw_orth.1 i']
    · revert hij
      refine Fin.lastCases (fun hij ↦ ?_) (fun i' hij ↦ ?_) i
      · revert hij
        refine Fin.lastCases (fun hij ↦ absurd rfl hij) (fun j' _ ↦ ?_) j
        simp only [w', Fin.snoc_last, Fin.snoc_castSucc]
        simpa using hv_inner_X_left j' 1 h1
      · revert hij
        refine Fin.lastCases (fun _ ↦ ?_) (fun j' hij ↦ ?_) j
        · simp only [w', Fin.snoc_last, Fin.snoc_castSucc]
          simpa using hv_inner_X i' 1 h1
        · simp only [w', Fin.snoc_castSucc]
          exact hw_orth.2 (fun h ↦ hij (congrArg Fin.castSucc h))
    · revert hij
      refine Fin.lastCases (fun hij ↦ ?_) (fun i' hij ↦ ?_) i
      · revert hij
        refine Fin.lastCases (fun hij ↦ absurd rfl hij) (fun j' _ ↦ ?_) j
        simp only [w', Fin.snoc_last, Fin.snoc_castSucc]
        exact hv_inner_X_left j' X hX
      · revert hij
        refine Fin.lastCases (fun _ ↦ ?_) (fun j' hij ↦ ?_) j
        · simp only [w', Fin.snoc_last, Fin.snoc_castSucc]
          exact hv_inner_X_right i' X hX
        · simp only [w', Fin.snoc_castSucc]
          exact hw_sep i' j' (fun h ↦ hij (congrArg Fin.castSucc h)) X hX

/-- Explicit formula for the orthogonal projection onto the span of an orthonormal family. -/
private lemma starProjection_span_orthonormal {n r : ℕ} (v : Fin r → Hilb n)
    (hv : Orthonormal ℂ v) (z : Hilb n) :
    (Submodule.span ℂ (Set.range v)).starProjection z =
      ∑ s : Fin r, inner ℂ (v s) z • v s := by
  set C : Submodule ℂ (Hilb n) := Submodule.span ℂ (Set.range v)
  set q : Hilb n := ∑ s : Fin r, inner ℂ (v s) z • v s
  have hq_mem : q ∈ C := Submodule.sum_mem _ fun s _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  have hsub_orth : z - q ∈ Cᗮ := by
    rw [Submodule.mem_orthogonal']
    intro u hu
    refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy ↦ by
      rw [inner_add_right, hx, hy, add_zero]) (fun a x _ hx ↦ by
      rw [inner_smul_right, hx, mul_zero]) hu
    rintro _ ⟨t, rfl⟩
    rw [inner_sub_left, sum_inner]
    have hsum : ∑ s : Fin r, inner ℂ (inner ℂ (v s) z • v s) (v t) = inner ℂ z (v t) := by
      have hterm (s : Fin r) :
          inner ℂ (inner ℂ (v s) z • v s) (v t) = if s = t then inner ℂ z (v t) else 0 := by
        rw [inner_smul_left]
        split_ifs with hst
        · subst hst
          rw [inner_self_eq_norm_sq_to_K, hv.1 s]
          simp [inner_conj_symm]
        · rw [hv.2 hst, mul_zero]
      simp [hterm]
    rw [hsum, sub_self]
  exact Submodule.eq_starProjection_of_mem_orthogonal hq_mem hsub_orth

/-- If an operator `X` has constant diagonal `λ` and zero off-diagonal entries in an orthonormal
basis `v` of `C`, then `P_C X P_C = λ • P_C`. -/
private lemma starProjection_mul_eq_smul_of_orthonormal {n r : ℕ} (v : Fin r → Hilb n)
    (hv : Orthonormal ℂ v) (X : Op n) (lam : ℂ)
    (hX : ∀ s t : Fin r, inner ℂ (v s) (X (v t)) = if s = t then lam else 0) :
    let C := Submodule.span ℂ (Set.range v)
    C.starProjection * X * C.starProjection = lam • C.starProjection := by
  intro C
  ext1 z
  change C.starProjection (X (C.starProjection z)) = lam • C.starProjection z
  conv_lhs => rw [starProjection_span_orthonormal v hv (X (C.starProjection z))]
  rw [starProjection_span_orthonormal v hv z, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_sum, inner_sum]
  have hinner : ∑ t : Fin r, inner ℂ (v s) (X (inner ℂ (v t) z • v t)) =
      lam * inner ℂ (v s) z := by
    have hterm (t : Fin r) :
        inner ℂ (v s) (X (inner ℂ (v t) z • v t)) =
          if t = s then lam * inner ℂ (v s) z else 0 := by
      rw [map_smul, inner_smul_right, hX s t]
      by_cases hts : t = s
      · subst hts; simp [mul_comm]
      · have hst : s ≠ t := Ne.symm hts
        simp [hts, hst]
    rw [Finset.sum_congr rfl fun t _ ↦ hterm t]
    simp
  rw [hinner, mul_smul]

/-- Knill, Laflamme and Viola, Theorem 4, for an $e$-dimensional error model $E$ containing the
identity on $\mathbb{C}^n$: for positive ambient dimension $n > 0$ (where $1 \in E$ forces
$e \ge 1$), the products $A^* B$ span a $*$-closed space of dimension $D \le e^2$ containing the
identity, so some code of dimension at least $\lceil \lceil n/D \rceil / (D + 1) \rceil \ge
n / (e^2(e^2 + 1))$ corrects $E$. In dimension $n = 0$ (where $1 = 0$ on $\mathbb{C}^0$, so
$e = 0$ is also admitted), Lean evaluates the real quotient $0 / 0$ to $0$ and the zero code
$C = \bot$ satisfies the bound. -/
theorem tough_error_models.variants.lower_bound_of_one_mem (e n : ℕ) (E : Submodule ℂ (Op n))
    (hE : Module.finrank ℂ E = e) (h1 : (1 : Op n) ∈ E) :
    ∃ C : Submodule ℂ (Hilb n), CorrectsErrors C E ∧
      (n : ℝ) / (e ^ 2 * (e ^ 2 + 1)) ≤ Module.finrank ℂ C := by
  -- Trivial case n = 0
  by_cases hn : n = 0
  · subst hn
    refine ⟨⊥, fun A _ B _ ↦ ⟨0, by simp [Submodule.starProjection_bot]⟩, by simp⟩
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  -- Define `S = span { star A * B | A, B ∈ E }`
  let gen : Set (Op n) := { X | ∃ A ∈ E, ∃ B ∈ E, X = star A * B }
  let S : Submodule ℂ (Op n) := Submodule.span ℂ gen
  have h1S : (1 : Op n) ∈ S := Submodule.subset_span ⟨1, h1, 1, h1, by simp⟩
  have hstar_zero : star (0 : Op n) = 0 := by
    rw [ContinuousLinearMap.star_eq_adjoint, map_zero]
  have hstar_add (X Y : Op n) : star (X + Y) = star X + star Y := by
    rw [ContinuousLinearMap.star_eq_adjoint, map_add]; rfl
  have hstar_sub (X Y : Op n) : star (X - Y) = star X - star Y := by
    rw [ContinuousLinearMap.star_eq_adjoint, map_sub]; rfl
  have hstar_sum (s : Finset (Fin e)) (g : Fin e → Op n) :
      star (∑ i ∈ s, g i) = ∑ i ∈ s, star (g i) := by
    rw [ContinuousLinearMap.star_eq_adjoint, map_sum]; rfl
  have hstarS : ∀ X ∈ S, star X ∈ S := by
    intro X hX
    refine Submodule.span_induction ?_ (by rw [hstar_zero]; exact Submodule.zero_mem S)
      (fun x y _ _ hx hy ↦ by rw [hstar_add]; exact Submodule.add_mem _ hx hy)
      (fun a x _ hx ↦ by rw [star_smul]; exact Submodule.smul_mem _ _ hx) hX
    rintro _ ⟨A, hA, B, hB, rfl⟩
    rw [star_mul, star_star]
    exact Submodule.subset_span ⟨B, hB, A, hA, rfl⟩
  -- Dimension bounds: 1 ≤ D ≤ e^2
  set D : ℕ := Module.finrank ℂ S
  have h1_ne : (1 : Op n) ≠ 0 := by
    intro h0
    let v0 : Hilb n := EuclideanSpace.single ⟨0, hn_pos⟩ 1
    have hv0 : (1 : Op n) v0 = v0 := rfl
    rw [h0, zero_apply] at hv0
    have hcoord := congrArg (fun v : Hilb n ↦ v ⟨0, hn_pos⟩) hv0
    simp [v0] at hcoord
  have hD_pos : 0 < D := by
    by_contra hD0
    have h0 : Module.finrank ℂ S = 0 := by omega
    have hbot : S = ⊥ := Submodule.finrank_eq_zero.mp h0
    rw [hbot, Submodule.mem_bot] at h1S
    exact h1_ne h1S
  have hD_le : D ≤ e ^ 2 := by
    have : Module.Free ℂ E := Module.Free.of_divisionRing ℂ E
    let bE := Module.finBasisOfFinrankEq ℂ E hE
    let f : Fin e × Fin e → Op n := fun p ↦ star (bE p.1 : Op n) * (bE p.2 : Op n)
    have hS_le : S ≤ Submodule.span ℂ (Set.range f) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨A, hA, B, hB, rfl⟩
      have hA_eq : A = ∑ i : Fin e, bE.repr ⟨A, hA⟩ i • (bE i : Op n) := by
        have h : (∑ i : Fin e, bE.repr ⟨A, hA⟩ i • bE i : E) = ⟨A, hA⟩ := bE.sum_repr ⟨A, hA⟩
        have hv := congrArg Subtype.val h
        rw [AddSubmonoidClass.coe_finsetSum] at hv
        exact hv.symm
      have hB_eq : B = ∑ j : Fin e, bE.repr ⟨B, hB⟩ j • (bE j : Op n) := by
        have h : (∑ j : Fin e, bE.repr ⟨B, hB⟩ j • bE j : E) = ⟨B, hB⟩ := bE.sum_repr ⟨B, hB⟩
        have hv := congrArg Subtype.val h
        rw [AddSubmonoidClass.coe_finsetSum] at hv
        exact hv.symm
      rw [hA_eq, hB_eq, hstar_sum, Finset.sum_mul]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      have hsmul_mul (c : ℂ) (X Y : Op n) : (c • X) * Y = c • (X * Y) := rfl
      have hmul_smul (c : ℂ) (X Y : Op n) : X * (c • Y) = c • (X * Y) := by
        ext1 v; simp [ContinuousLinearMap.mul_def]
      rw [star_smul, hsmul_mul, hmul_smul]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, j), rfl⟩))
    calc D = Module.finrank ℂ S := rfl
      _ ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range f)) := Submodule.finrank_mono hS_le
      _ ≤ Fintype.card (Fin e × Fin e) := finrank_range_le_card f
      _ = e ^ 2 := by simp [sq]
  -- Extract a spanning family `H : Fin D → Op n` of `D` self-adjoint operators in `S`
  let S_sa : Set (Op n) := { H | H ∈ S ∧ IsSelfAdjoint H }
  have hspan_sa : Submodule.span ℂ S_sa = S := by
    refine le_antisymm (Submodule.span_le.mpr fun H hH ↦ hH.1) fun X hX ↦ ?_
    let H₁ : Op n := (1 / 2 : ℂ) • (X + star X)
    let H₂ : Op n := (-Complex.I / 2 : ℂ) • (X - star X)
    have hH₁ : H₁ ∈ S_sa := by
      refine ⟨Submodule.smul_mem _ _ (Submodule.add_mem _ hX (hstarS X hX)), ?_⟩
      rw [IsSelfAdjoint, star_smul, hstar_add, star_star]
      simp [H₁, add_comm]
    have hH₂ : H₂ ∈ S_sa := by
      refine ⟨Submodule.smul_mem _ _ (Submodule.sub_mem _ hX (hstarS X hX)), ?_⟩
      rw [IsSelfAdjoint, star_smul, hstar_sub, star_star]
      simp only [H₂, star_div₀, star_neg, Complex.star_def, Complex.conj_I, neg_neg, star_ofNat]
      rw [← neg_sub X (star X), smul_neg, ← neg_smul, neg_div]
    have hX_eq : X = H₁ + Complex.I • H₂ := by
      ext1 v
      simp only [H₁, H₂, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
        FunLike.coe_sub, Pi.sub_apply, smul_add, smul_sub, smul_smul]
      have hI : Complex.I * (-Complex.I / 2) = (1 / 2 : ℂ) := by
        calc Complex.I * (-Complex.I / 2) = -(Complex.I * Complex.I) / 2 := by ring
          _ = 1 / 2 := by rw [Complex.I_mul_I]; ring
      rw [hI]
      module
    rw [hX_eq]
    exact Submodule.add_mem _ (Submodule.subset_span hH₁)
      (Submodule.smul_mem _ _ (Submodule.subset_span hH₂))
  obtain ⟨B, hB_sub, hB_span, hB_ind⟩ := exists_linearIndependent ℂ S_sa
  rw [hspan_sa] at hB_span
  have hB_fin : Finite B := hB_ind.finite
  have : Fintype B := Fintype.ofFinite B
  have hB_card : Fintype.card B = D := by
    have h1 := finrank_span_eq_card hB_ind
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hB_span] at h1
    exact h1.symm
  let eB : Fin D ≃ B := (Fintype.equivFinOfCardEq hB_card).symm
  let H : Fin D → Op n := fun ℓ ↦ (eB ℓ : Op n)
  have hH_sa (ℓ : Fin D) : IsSelfAdjoint (H ℓ) := (hB_sub (eB ℓ).property).2
  have hH_mem (ℓ : Fin D) : H ℓ ∈ S := (hB_sub (eB ℓ).property).1
  have hH_span : Submodule.span ℂ (Set.range H) = S := by
    rw [← hB_span]
    congr 1
    ext x
    simp only [Set.mem_range, H]
    constructor
    · rintro ⟨ℓ, rfl⟩; exact (eB ℓ).property
    · intro hx; exact ⟨eB.symm ⟨x, hx⟩, by simp⟩
  -- Choose `m = (n - 1) / D + 1` and `r = (m - 1) / (D + 1) + 1`
  set m : ℕ := (n - 1) / D + 1
  set r : ℕ := (m - 1) / (D + 1) + 1
  have hm_pos : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le _)
  have hm_lt : (m - 1) * D < n := by
    have h1 : (n - 1) / D * D ≤ n - 1 := Nat.div_mul_le_self (n - 1) D
    have h2 : m - 1 = (n - 1) / D := by omega
    rw [h2]; omega
  have hm_ge : n ≤ m * D := by
    have h1 : n - 1 < ((n - 1) / D + 1) * D := by
      have := Nat.lt_div_mul_add (a := n - 1) hD_pos
      linarith
    have h2 : m = (n - 1) / D + 1 := rfl
    rw [h2]; omega
  have hr_ge : m ≤ r * (D + 1) := by
    have h1 : m - 1 < ((m - 1) / (D + 1) + 1) * (D + 1) := by
      have := Nat.lt_div_mul_add (a := m - 1) (Nat.succ_pos D)
      linarith
    have h2 : r = (m - 1) / (D + 1) + 1 := rfl
    rw [h2]; omega
  have hbound : (n : ℝ) / (e ^ 2 * (e ^ 2 + 1)) ≤ (r : ℝ) := by
    have he_pos : 0 < e := by
      by_contra he0
      have h0 : e = 0 := by omega
      rw [h0] at hD_le
      omega
    have hdenom_pos : (0 : ℝ) < (e : ℝ) ^ 2 * ((e : ℝ) ^ 2 + 1) := by positivity
    rw [div_le_iff₀ hdenom_pos]
    have hnat : n ≤ r * (e ^ 2 * (e ^ 2 + 1)) := by
      calc n ≤ m * D := hm_ge
        _ ≤ (r * (D + 1)) * D := Nat.mul_le_mul_right D hr_ge
        _ = r * (D * (D + 1)) := by ring
        _ ≤ r * (e ^ 2 * (e ^ 2 + 1)) :=
            Nat.mul_le_mul_left r (Nat.mul_le_mul hD_le (Nat.add_le_add_right hD_le 1))
    exact_mod_cast hnat
  -- Step 1: Greedy orthonormal frame `w : Fin m → Hilb n`
  obtain ⟨w, hw_orth, hw_sep⟩ := exists_orthogonal_frame S h1S hstarS m (Or.inr hm_lt)
  -- Case r = 1: a 1-dimensional code `ℂ ∙ w 0` corrects everything!
  by_cases hr1 : r < 2
  · have hr_pos : 1 ≤ r := Nat.succ_le_succ (Nat.zero_le _)
    have hr_eq : r = 1 := by omega
    let v0 : Hilb n := w ⟨0, hm_pos⟩
    have hv0_ne : v0 ≠ 0 := by
      intro h0
      have h1 := hw_orth.1 ⟨0, hm_pos⟩
      change ‖v0‖ = 1 at h1
      rw [h0, norm_zero] at h1
      norm_num at h1
    refine ⟨ℂ ∙ v0, ?_, ?_⟩
    · intro A _ B _
      refine ⟨inner ℂ v0 ((star A * B) v0) / (RCLike.ofReal (‖v0‖ ^ 2) : ℂ), ?_⟩
      ext1 u
      set X := star A * B
      simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_apply]
      rw [Submodule.starProjection_singleton ℂ u, map_smul, map_smul,
        Submodule.starProjection_singleton ℂ (X v0), smul_smul, smul_smul]
      congr 1
      ring
    · rw [finrank_span_singleton hv0_ne]
      simpa [hr_eq] using hbound
  -- Case r ≥ 2: apply Tverberg's theorem in `ℝ^D`
  push Not at hr1
  have hN_le : (D + 1) * (r - 1) + 1 ≤ m := by
    have h1 : (m - 1) / (D + 1) * (D + 1) ≤ m - 1 := Nat.div_mul_le_self (m - 1) (D + 1)
    have h2 : r - 1 = (m - 1) / (D + 1) := rfl
    rw [h2, mul_comm]
    omega
  let x : Fin ((D + 1) * (r - 1) + 1) → Fin D → ℝ :=
    fun i ℓ ↦ (inner ℂ (w (Fin.castLE hN_le i)) (H ℓ (w (Fin.castLE hN_le i)))).re
  obtain ⟨part, μ, z, hμ_nn, hμ_sum, hμ_avg⟩ := tverberg hr1 x
  -- Define code basis vectors `v s = ∑_{part i = s} √(μ i) • w i`
  let v : Fin r → Hilb n := fun s ↦
    ∑ i ∈ Finset.univ.filter (fun i ↦ part i = s),
      ((Real.sqrt (μ i) : ℝ) : ℂ) • w (Fin.castLE hN_le i)
  have hv_orth : Orthonormal ℂ v := by
    refine ⟨fun s ↦ ?_, fun s t hst ↦ ?_⟩
    · have hinner : inner ℂ (v s) (v s) = 1 := by
        simp only [v, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
        have hdiag (j : Fin ((D + 1) * (r - 1) + 1)) (hj : part j = s) :
            ((Real.sqrt (μ j) : ℝ) : ℂ) *
              ∑ i ∈ Finset.univ.filter (fun i ↦ part i = s),
                (starRingEnd ℂ) ((Real.sqrt (μ i) : ℝ) : ℂ) *
                  inner ℂ (w (Fin.castLE hN_le i)) (w (Fin.castLE hN_le j)) =
              (μ j : ℂ) := by
          rw [Finset.mul_sum]
          have hterm (i : Fin ((D + 1) * (r - 1) + 1)) :
              ((Real.sqrt (μ j) : ℝ) : ℂ) * ((starRingEnd ℂ) ((Real.sqrt (μ i) : ℝ) : ℂ) *
                inner ℂ (w (Fin.castLE hN_le i)) (w (Fin.castLE hN_le j))) =
              if i = j then (μ j : ℂ) else 0 := by
            split_ifs with hij
            · subst hij
              rw [inner_self_eq_norm_sq_to_K, hw_orth.1]
              simp only [Complex.conj_ofReal]
              have h1 : ((Real.sqrt (μ i) : ℝ) : ℂ) * ((Real.sqrt (μ i) : ℝ) : ℂ) = (μ i : ℂ) := by
                exact_mod_cast Real.mul_self_sqrt (hμ_nn i)
              simp [h1]
            · have hne : Fin.castLE hN_le i ≠ Fin.castLE hN_le j :=
                fun h ↦ hij (Fin.castLE_injective hN_le h)
              rw [hw_orth.2 hne, mul_zero, mul_zero]
          calc ∑ i ∈ Finset.univ.filter (fun i ↦ part i = s),
                ((Real.sqrt (μ j) : ℝ) : ℂ) * ((starRingEnd ℂ) ((Real.sqrt (μ i) : ℝ) : ℂ) *
                  inner ℂ (w (Fin.castLE hN_le i)) (w (Fin.castLE hN_le j)))
              = ∑ i ∈ Finset.univ.filter (fun i ↦ part i = s),
                  (if i = j then (μ j : ℂ) else 0) :=
                Finset.sum_congr rfl fun i _ ↦ hterm i
            _ = (μ j : ℂ) := by simp [hj]
        calc ∑ j ∈ Finset.univ.filter (fun j ↦ part j = s),
              ((Real.sqrt (μ j) : ℝ) : ℂ) *
                ∑ i ∈ Finset.univ.filter (fun i ↦ part i = s),
                  (starRingEnd ℂ) ((Real.sqrt (μ i) : ℝ) : ℂ) *
                    inner ℂ (w (Fin.castLE hN_le i)) (w (Fin.castLE hN_le j))
            = ∑ j ∈ Finset.univ.filter (fun j ↦ part j = s), (μ j : ℂ) :=
              Finset.sum_congr rfl fun j hj ↦ hdiag j (Finset.mem_filter.mp hj).2
          _ = ((∑ j ∈ Finset.univ.filter (fun j ↦ part j = s), μ j : ℝ) : ℂ) := by
              push_cast; rfl
          _ = 1 := by rw [hμ_sum s, Complex.ofReal_one]
      have hsq : ‖v s‖ ^ 2 = 1 := by
        have h1 : (inner ℂ (v s) (v s)).re = ‖v s‖ ^ 2 := by
          simpa using inner_self_eq_norm_sq (𝕜 := ℂ) (v s)
        rw [← h1, hinner, Complex.one_re]
      nlinarith [norm_nonneg (v s)]
    · simp only [v, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have his : part i = s := (Finset.mem_filter.mp hi).2
      have hjt : part j = t := (Finset.mem_filter.mp hj).2
      have hij : i ≠ j := fun h ↦ hst (his.symm.trans (h ▸ hjt))
      have hne : Fin.castLE hN_le i ≠ Fin.castLE hN_le j :=
        fun h ↦ hij (Fin.castLE_injective hN_le h)
      rw [hw_orth.2 hne, mul_zero, mul_zero]
  let C : Submodule ℂ (Hilb n) := Submodule.span ℂ (Set.range v)
  have hC_dim : Module.finrank ℂ C = r := by
    rw [finrank_span_eq_card hv_orth.linearIndependent, Fintype.card_fin]
  -- Check Knill–Laflamme on every basis operator `H ℓ`
  have hH_corr (ℓ : Fin D) :
      C.starProjection * H ℓ * C.starProjection = ((z ℓ : ℝ) : ℂ) • C.starProjection := by
    refine starProjection_mul_eq_smul_of_orthonormal v hv_orth (H ℓ) ((z ℓ : ℝ) : ℂ) fun s t ↦ ?_
    simp only [v, map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
    split_ifs with hst
    · subst hst
      have hdiag (j : Fin ((D + 1) * (r - 1) + 1)) (hj : part j = s) :
          ((Real.sqrt (μ j) : ℝ) : ℂ) *
            ∑ i ∈ Finset.univ.filter (fun i ↦ part i = s),
              (starRingEnd ℂ) ((Real.sqrt (μ i) : ℝ) : ℂ) *
                inner ℂ (w (Fin.castLE hN_le i)) (H ℓ (w (Fin.castLE hN_le j))) =
            ((μ j * x j ℓ : ℝ) : ℂ) := by
        rw [Finset.mul_sum]
        have hterm (i : Fin ((D + 1) * (r - 1) + 1)) :
            ((Real.sqrt (μ j) : ℝ) : ℂ) * ((starRingEnd ℂ) ((Real.sqrt (μ i) : ℝ) : ℂ) *
              inner ℂ (w (Fin.castLE hN_le i)) (H ℓ (w (Fin.castLE hN_le j)))) =
            if i = j then ((μ j * x j ℓ : ℝ) : ℂ) else 0 := by
          split_ifs with hij
          · subst hij
            rw [Complex.conj_ofReal]
            have hreal : inner ℂ (w (Fin.castLE hN_le i)) (H ℓ (w (Fin.castLE hN_le i))) =
                (x i ℓ : ℂ) := by
              have hconj : star (inner ℂ (w (Fin.castLE hN_le i)) (H ℓ (w (Fin.castLE hN_le i)))) =
                  inner ℂ (w (Fin.castLE hN_le i)) (H ℓ (w (Fin.castLE hN_le i))) := by
                rw [Complex.star_def, inner_conj_symm]
                have hadj : inner ℂ (H ℓ (w (Fin.castLE hN_le i))) (w (Fin.castLE hN_le i)) =
                    inner ℂ (w (Fin.castLE hN_le i)) ((star (H ℓ)) (w (Fin.castLE hN_le i))) := by
                  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
                rw [hadj, (hH_sa ℓ).star_eq]
              exact (Complex.conj_eq_iff_re.mp hconj).symm
            rw [hreal, ← mul_assoc]
            have hsqrt : ((Real.sqrt (μ i) : ℝ) : ℂ) * ((Real.sqrt (μ i) : ℝ) : ℂ) = (μ i : ℂ) := by
              exact_mod_cast Real.mul_self_sqrt (hμ_nn i)
            rw [hsqrt, Complex.ofReal_mul]
          · have hne : Fin.castLE hN_le i ≠ Fin.castLE hN_le j :=
              fun h ↦ hij (Fin.castLE_injective hN_le h)
            rw [hw_sep _ _ hne (H ℓ) (hH_mem ℓ), mul_zero, mul_zero]
        calc ∑ i ∈ Finset.univ.filter (fun i ↦ part i = s),
              ((Real.sqrt (μ j) : ℝ) : ℂ) * ((starRingEnd ℂ) ((Real.sqrt (μ i) : ℝ) : ℂ) *
                inner ℂ (w (Fin.castLE hN_le i)) (H ℓ (w (Fin.castLE hN_le j))))
            = ∑ i ∈ Finset.univ.filter (fun i ↦ part i = s),
                (if i = j then ((μ j * x j ℓ : ℝ) : ℂ) else 0) :=
              Finset.sum_congr rfl fun i _ ↦ hterm i
          _ = ((μ j * x j ℓ : ℝ) : ℂ) := by simp [hj]
      calc ∑ j ∈ Finset.univ.filter (fun j ↦ part j = s),
            ((Real.sqrt (μ j) : ℝ) : ℂ) *
              ∑ i ∈ Finset.univ.filter (fun i ↦ part i = s),
                (starRingEnd ℂ) ((Real.sqrt (μ i) : ℝ) : ℂ) *
                  inner ℂ (w (Fin.castLE hN_le i)) (H ℓ (w (Fin.castLE hN_le j)))
          = ∑ j ∈ Finset.univ.filter (fun j ↦ part j = s), ((μ j * x j ℓ : ℝ) : ℂ) :=
            Finset.sum_congr rfl fun j hj ↦ hdiag j (Finset.mem_filter.mp hj).2
        _ = ((∑ j ∈ Finset.univ.filter (fun j ↦ part j = s), μ j * x j ℓ : ℝ) : ℂ) := by
            push_cast; rfl
        _ = ((z ℓ : ℝ) : ℂ) := by rw [hμ_avg s ℓ]
    · refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have his : part i = s := (Finset.mem_filter.mp hi).2
      have hjt : part j = t := (Finset.mem_filter.mp hj).2
      have hij : i ≠ j := fun h ↦ hst (his.symm.trans (h ▸ hjt))
      have hne : Fin.castLE hN_le i ≠ Fin.castLE hN_le j :=
        fun h ↦ hij (Fin.castLE_injective hN_le h)
      rw [hw_sep _ _ hne (H ℓ) (hH_mem ℓ), mul_zero, mul_zero]
  -- Extend Knill–Laflamme from `{H ℓ}` to all of `S = span {H ℓ}`
  have hS_corr : ∀ X ∈ S, ∃ lam : ℂ,
      C.starProjection * X * C.starProjection = lam • C.starProjection := by
    intro X hX
    rw [← hH_span] at hX
    refine Submodule.span_induction ?_ ⟨0, by simp⟩ (fun x y _ _ hx hy ↦ ?_)
      (fun a x _ hx ↦ ?_) hX
    · rintro _ ⟨ℓ, rfl⟩
      exact ⟨(z ℓ : ℂ), hH_corr ℓ⟩
    · obtain ⟨lx, hlx⟩ := hx
      obtain ⟨ly, hly⟩ := hy
      exact ⟨lx + ly, by rw [mul_add, add_mul, hlx, hly, add_smul]⟩
    · obtain ⟨lx, hlx⟩ := hx
      exact ⟨a * lx, by rw [mul_smul_comm, smul_mul_assoc, hlx, mul_smul]⟩
  refine ⟨C, fun A hA B hB ↦ hS_corr (star A * B) (Submodule.subset_span ⟨A, hA, B, hB, rfl⟩), ?_⟩
  rw [hC_dim]
  exact hbound

end OpenQuantumProblem14
