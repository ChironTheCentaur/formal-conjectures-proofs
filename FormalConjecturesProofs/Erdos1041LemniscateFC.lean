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

@[expose] public section

/-!
# Erdős Problem 1041: Component Lemma of Erdős, Herzog, and Piranian (1958)

For a monic complex polynomial `f` of degree `n ≥ 2` whose roots all lie in the open unit disk,
some connected component of the lemniscate `{z : ℂ | ‖f.eval z‖ < 1}` contains at least two roots
of `f` (counted with multiplicity).

The proof has two elementary parts:
1. Using the resultant identity `∏ i, f'(zᵢ) = ± nⁿ ∏ k, f(cₖ)` together with Hadamard's
   determinant inequality on the Vandermonde matrix of the roots of `f`, we show that `f` has a
   critical point `c` satisfying `‖f.eval c‖ < 1`.
2. Letting `Comp` be the connected component of `{z | ‖f.eval z‖ < 1}` containing `c`, the
   logarithmic derivative contour integral counts the roots of `f - C w` in small disks around
   each fiber point, showing that `w ↦ ((f - C w).roots.filter (· ∈ Comp)).card` is locally
   constant on the open unit disk, hence constant. Evaluating at `w = 0` and `w = f.eval c` gives
   the bound `≥ 2`.
-/

open Polynomial MeasureTheory ENNReal

namespace Erdos1041

section Helpers

open scoped Classical

/-! ### Part 1: Existence of a critical point inside the lemniscate -/

private lemma hadamard_det_sq_le {n : ℕ} (V : Matrix (Fin n) (Fin n) ℂ) :
    ‖V.det‖ ^ 2 ≤ ∏ i : Fin n, ∑ j : Fin n, ‖V i j‖ ^ 2 := by
  let e : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)) :=
    EuclideanSpace.basisFun (Fin n) ℂ
  let r : Fin n → EuclideanSpace ℂ (Fin n) := fun i => WithLp.toLp 2 (V i)
  have hdim : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = Fintype.card (Fin n) := by
    simp [finrank_euclideanSpace]
  let b : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)) :=
    InnerProductSpace.gramSchmidtOrthonormalBasis hdim r
  have hmat : e.toBasis.toMatrix r = V.transpose := by
    ext j i
    rw [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr]
    rfl
  have hdet_eq : V.det = e.toBasis.det b * b.toBasis.det r := by
    rw [← Matrix.det_transpose, ← hmat, Module.Basis.det_apply, Module.Basis.det_apply,
      ← Matrix.det_mul, ← OrthonormalBasis.coe_toBasis b, Module.Basis.toMatrix_mul_toMatrix]
  have hb_det : b.toBasis.det r = ∏ i : Fin n, inner ℂ (b i) (r i) :=
    InnerProductSpace.gramSchmidtOrthonormalBasis_det hdim r
  have hnorm_le : ‖V.det‖ ≤ ∏ i : Fin n, ‖r i‖ := by
    rw [hdet_eq, norm_mul, OrthonormalBasis.det_to_matrix_orthonormalBasis, one_mul,
      hb_det, norm_prod]
    refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_
    calc
      ‖inner ℂ (b i) (r i)‖ ≤ ‖b i‖ * ‖r i‖ := norm_inner_le_norm (b i) (r i)
      _ = ‖r i‖ := by rw [b.orthonormal.1 i, one_mul]
  calc
    ‖V.det‖ ^ 2 ≤ (∏ i : Fin n, ‖r i‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    _ = ∏ i : Fin n, ‖r i‖ ^ 2 := by rw [Finset.prod_pow]
    _ = ∏ i : Fin n, ∑ j : Fin n, ‖V i j‖ ^ 2 := by
      refine Finset.prod_congr rfl fun i _ => ?_
      simpa [r] using EuclideanSpace.norm_sq_eq (r i)

private lemma vandermonde_norm_det_sq_lt {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℂ)
    (hz : ∀ i, ‖z i‖ < 1) :
    ‖(Matrix.vandermonde z).det‖ ^ 2 < (n : ℝ) ^ n := by
  have hhad := hadamard_det_sq_le (Matrix.vandermonde z)
  let a : Fin n → ℝ := fun i => ∑ j : Fin n, ‖(Matrix.vandermonde z) i j‖ ^ 2
  have ha_nonneg : ∀ i : Fin n, 0 ≤ a i := fun i =>
    Finset.sum_nonneg fun j _ => sq_nonneg _
  have ha_lt : ∀ i : Fin n, a i < (n : ℝ) := by
    intro i
    have h1lt : ‖(Matrix.vandermonde z) i ⟨1, by omega⟩‖ ^ 2 < 1 := by
      simp only [Matrix.vandermonde_apply, pow_one]
      nlinarith [hz i, norm_nonneg (z i)]
    have hle : ∀ j : Fin n, ‖(Matrix.vandermonde z) i j‖ ^ 2 ≤ 1 := by
      intro j
      simp only [Matrix.vandermonde_apply, norm_pow]
      have hpow : ‖z i‖ ^ (j : ℕ) ≤ 1 := pow_le_one₀ (norm_nonneg _) (hz i).le
      nlinarith [pow_nonneg (norm_nonneg (z i)) (j : ℕ)]
    calc
      a i < ∑ _j : Fin n, (1 : ℝ) :=
        Finset.sum_lt_sum (fun j _ => hle j) ⟨⟨1, by omega⟩, Finset.mem_univ _, h1lt⟩
      _ = (n : ℝ) := by simp
  let i₀ : Fin n := ⟨0, by omega⟩
  have hrest_le :
      (∏ i ∈ Finset.univ.erase i₀, a i) ≤ (n : ℝ) ^ (n - 1) := by
    calc
      (∏ i ∈ Finset.univ.erase i₀, a i)
          ≤ ∏ _i ∈ Finset.univ.erase i₀, (n : ℝ) :=
        Finset.prod_le_prod₀ (fun i _ => ha_nonneg i) (fun i _ => (ha_lt i).le)
      _ = (n : ℝ) ^ (n - 1) := by
        rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
          Finset.card_univ, Fintype.card_fin]
  have hpow_pos : (0 : ℝ) < (n : ℝ) ^ (n - 1) := by positivity
  calc
    ‖(Matrix.vandermonde z).det‖ ^ 2
        ≤ ∏ i : Fin n, a i := hhad
    _ = a i₀ * ∏ i ∈ Finset.univ.erase i₀, a i :=
        (Finset.mul_prod_erase Finset.univ a (Finset.mem_univ i₀)).symm
    _ ≤ a i₀ * (n : ℝ) ^ (n - 1) :=
        mul_le_mul_of_nonneg_left hrest_le (ha_nonneg i₀)
    _ < (n : ℝ) * (n : ℝ) ^ (n - 1) :=
        mul_lt_mul_of_pos_right (ha_lt i₀) hpow_pos
    _ = (n : ℝ) ^ n := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]

private lemma prod_norm_sub_eq_norm_det_vandermonde_sq {n : ℕ} (z : Fin n → ℂ) :
    (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, ‖z i - z j‖) =
      ‖(Matrix.vandermonde z).det‖ ^ 2 := by
  have hsplit : ∀ i : Fin n,
      ∏ j ∈ Finset.univ.erase i, ‖z i - z j‖ =
        (∏ j ∈ Finset.Iio i, ‖z i - z j‖) * (∏ j ∈ Finset.Ioi i, ‖z i - z j‖) := by
    intro i
    have hunion : Finset.univ.erase i = Finset.Iio i ∪ Finset.Ioi i := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_Iio, Finset.mem_Ioi, ne_iff_lt_or_gt]
    have hdisj : Disjoint (Finset.Iio i) (Finset.Ioi i) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      exact (lt_trans (Finset.mem_Iio.mp hj1) (Finset.mem_Ioi.mp hj2)).false
    rw [hunion, Finset.prod_union hdisj]
  have hfirst :
      (∏ i : Fin n, ∏ j ∈ Finset.Iio i, ‖z i - z j‖) =
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ‖z j - z i‖ := by
    calc
      (∏ i : Fin n, ∏ j ∈ Finset.Iio i, ‖z i - z j‖)
          = ∏ i : Fin n, ∏ j : Fin n, if j < i then ‖z i - z j‖ else 1 := by
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [← Finset.prod_filter]
            congr 1
            ext j
            simp
      _ = ∏ j : Fin n, ∏ i : Fin n, if j < i then ‖z i - z j‖ else 1 := Finset.prod_comm
      _ = ∏ j : Fin n, ∏ i ∈ Finset.Ioi j, ‖z i - z j‖ := by
            refine Finset.prod_congr rfl fun j _ => ?_
            rw [← Finset.prod_filter]
            congr 1
            ext i
            simp
  have hsecond :
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ‖z i - z j‖) =
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ‖z j - z i‖ := by
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => norm_sub_rev _ _
  calc
    (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, ‖z i - z j‖)
        = (∏ i : Fin n, ∏ j ∈ Finset.Iio i, ‖z i - z j‖) *
          (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ‖z i - z j‖) := by
          simp_rw [hsplit, Finset.prod_mul_distrib]
    _ = (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ‖z j - z i‖) ^ 2 := by
          rw [hfirst, hsecond, sq]
    _ = ‖(Matrix.vandermonde z).det‖ ^ 2 := by
          rw [Matrix.det_vandermonde, norm_prod]
          simp_rw [norm_prod]

private lemma eval_derivative_prod_X_sub_C {n : ℕ} (z : Fin n → ℂ) (i : Fin n) :
    (derivative (∏ j : Fin n, (X - C (z j)))).eval (z i) =
      ∏ j ∈ Finset.univ.erase i, (z i - z j) := by
  rw [derivative_prod_finset, eval_finsetSum]
  rw [Finset.sum_eq_single i]
  · simp [derivative_sub, derivative_X, derivative_C, eval_prod]
  · intro j _ hji
    rw [eval_mul, eval_prod]
    have hzero : (∏ k ∈ Finset.univ.erase j, (X - C (z k)).eval (z i)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ _⟩) ?_
      simp
    rw [hzero, zero_mul]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma multiset_map_prod_eq_fin_prod {α β : Type*} [CommMonoid β]
    (s : Multiset α) (n : ℕ) (hcard : s.card = n) (g : α → β) :
    ∃ v : Fin n → α, (∀ i, v i ∈ s) ∧ (s.map g).prod = ∏ i : Fin n, g (v i) := by
  let l := s.toList
  have hlen : l.length = n := by
    simpa [l] using hcard
  refine ⟨fun i => l[i.val]'(by omega), ?_, ?_⟩
  · intro i
    have hmem : l[i.val]'(by omega) ∈ l := List.getElem_mem _
    exact Multiset.mem_toList.mp hmem
  · have h1 : (s.map g).prod = (l.map g).prod := by
      rw [← Multiset.coe_toList s, Multiset.map_coe, Multiset.prod_coe]
    rw [h1, ← List.prod_ofFn]
    congr 1
    refine List.ext_getElem (by simp [hlen]) fun k hk1 hk2 => ?_
    simp [List.getElem_ofFn]

private lemma exists_critical_point_norm_lt_one {n : ℕ} {f : ℂ[X]}
    (hn : 2 ≤ n) (hnum : f.natDegree = n) (h_monic : f.Monic)
    (h : f.rootSet ℂ ⊆ Metric.ball 0 1) :
    ∃ c : ℂ, (derivative f).eval c = 0 ∧ ‖f.eval c‖ < 1 := by
  have hf_card : f.roots.card = n := by
    rw [← (IsAlgClosed.splits f).natDegree_eq_card_roots, hnum]
  obtain ⟨z, hz_mem, hf_prod_eq⟩ :=
    multiset_map_prod_eq_fin_prod f.roots n hf_card (fun a : ℂ => X - C a)
  have hf_eq : f = ∏ i : Fin n, (X - C (z i)) := by
    rw [← hf_prod_eq, prod_multiset_X_sub_C_of_monic_of_roots_card_eq h_monic (by rw [hf_card, hnum])]
  have hz_norm : ∀ i : Fin n, ‖z i‖ < 1 := by
    intro i
    have hroot : z i ∈ f.rootSet ℂ := by
      rw [mem_rootSet_of_ne h_monic.ne_zero]
      exact (mem_roots h_monic.ne_zero).mp (hz_mem i)
    simpa [Metric.mem_ball, dist_zero_right] using h hroot
  have hderiv_coeff : (derivative f).coeff (n - 1) = (n : ℂ) := by
    rw [coeff_derivative, Nat.sub_add_cancel (by omega : 1 ≤ n)]
    have hcn : f.coeff n = 1 := by
      rw [← hnum]
      exact h_monic.coeff_natDegree
    rw [hcn, one_mul]
    norm_cast
    omega
  have hderiv_deg : (derivative f).natDegree = n - 1 := by
    refine le_antisymm ?_ ?_
    · exact (natDegree_derivative_le f).trans (by omega)
    · refine le_natDegree_of_ne_zero ?_
      rw [hderiv_coeff]
      exact Nat.cast_ne_zero.mpr (by omega)
  have hderiv_lc : (derivative f).leadingCoeff = (n : ℂ) := by
    rw [leadingCoeff, hderiv_deg, hderiv_coeff]
  have hderiv_ne : derivative f ≠ 0 := by
    intro h0
    have : (n : ℂ) = 0 := by rw [← hderiv_lc, h0, leadingCoeff_zero]
    exact Nat.cast_ne_zero.mpr (by omega) this
  have hderiv_card : (derivative f).roots.card = n - 1 := by
    rw [← (IsAlgClosed.splits (derivative f)).natDegree_eq_card_roots, hderiv_deg]
  obtain ⟨c, hc_mem, hderiv_prod_eq⟩ :=
    multiset_map_prod_eq_fin_prod (derivative f).roots (n - 1) hderiv_card (fun a : ℂ => X - C a)
  have hderiv_eq : derivative f = C (n : ℂ) * ∏ k : Fin (n - 1), (X - C (c k)) := by
    rw [← hderiv_prod_eq, ← hderiv_lc]
    exact (C_leadingCoeff_mul_prod_multiset_X_sub_C
      (by rw [hderiv_card, hderiv_deg])).symm
  have hprod_id :
      (∏ i : Fin n, (derivative f).eval (z i)) =
        (n : ℂ) ^ n * ∏ k : Fin (n - 1), ((-1 : ℂ) ^ n * f.eval (c k)) := by
    calc
      (∏ i : Fin n, (derivative f).eval (z i))
          = ∏ i : Fin n, ((n : ℂ) * ∏ k : Fin (n - 1), (z i - c k)) := by
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [hderiv_eq, eval_mul, eval_C, eval_prod]
            simp
      _ = (n : ℂ) ^ n * ∏ i : Fin n, ∏ k : Fin (n - 1), (z i - c k) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = (n : ℂ) ^ n * ∏ k : Fin (n - 1), ∏ i : Fin n, (z i - c k) := by
            rw [Finset.prod_comm]
      _ = (n : ℂ) ^ n * ∏ k : Fin (n - 1), ((-1 : ℂ) ^ n * f.eval (c k)) := by
            congr 1
            refine Finset.prod_congr rfl fun k _ => ?_
            calc
              (∏ i : Fin n, (z i - c k))
                  = ∏ i : Fin n, ((-1 : ℂ) * (c k - z i)) := by
                    refine Finset.prod_congr rfl fun i _ => by ring
              _ = (-1 : ℂ) ^ n * ∏ i : Fin n, (c k - z i) := by
                    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
                      Fintype.card_fin]
              _ = (-1 : ℂ) ^ n * f.eval (c k) := by
                    rw [hf_eq, eval_prod]
                    simp
  have hnorm_eq :
      (n : ℝ) ^ n * ∏ k : Fin (n - 1), ‖f.eval (c k)‖ =
        ‖(Matrix.vandermonde z).det‖ ^ 2 := by
    have hLHS :
        ‖∏ i : Fin n, (derivative f).eval (z i)‖ = ‖(Matrix.vandermonde z).det‖ ^ 2 := by
      rw [← prod_norm_sub_eq_norm_det_vandermonde_sq z, norm_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [hf_eq, eval_derivative_prod_X_sub_C, norm_prod]
    have hRHS :
        ‖(n : ℂ) ^ n * ∏ k : Fin (n - 1), ((-1 : ℂ) ^ n * f.eval (c k))‖ =
          (n : ℝ) ^ n * ∏ k : Fin (n - 1), ‖f.eval (c k)‖ := by
      rw [norm_mul, norm_pow, Complex.norm_natCast, norm_prod]
      congr 1
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    rw [← hRHS, ← hprod_id, hLHS]
  have hprod_lt : (∏ k : Fin (n - 1), ‖f.eval (c k)‖) < 1 := by
    have hnpos : (0 : ℝ) < (n : ℝ) ^ n := by positivity
    have hlt : (n : ℝ) ^ n * ∏ k : Fin (n - 1), ‖f.eval (c k)‖ < (n : ℝ) ^ n * 1 := by
      rw [hnorm_eq, mul_one]
      exact vandermonde_norm_det_sq_lt hn z hz_norm
    exact lt_of_mul_lt_mul_left hlt hnpos.le
  have hex : ∃ k : Fin (n - 1), ‖f.eval (c k)‖ < 1 := by
    by_contra hall
    push Not at hall
    have hge : (1 : ℝ) ≤ ∏ k : Fin (n - 1), ‖f.eval (c k)‖ := by
      calc
        (1 : ℝ) = ∏ _k : Fin (n - 1), (1 : ℝ) := by simp
        _ ≤ ∏ k : Fin (n - 1), ‖f.eval (c k)‖ :=
          Finset.prod_le_prod₀ (fun _ _ => zero_le_one) (fun k _ => hall k)
    linarith
  obtain ⟨k, hk⟩ := hex
  exact ⟨c k, (mem_roots hderiv_ne).mp (hc_mem k), hk⟩

/-! ### Part 2: Root counting via logarithmic derivative contour integrals -/

private lemma logDeriv_prod_multiset (s : Multiset ℂ) (z : ℂ) (hz : ∀ r ∈ s, z ≠ r) :
    (s.map fun r => X - C r).prod.eval z ≠ 0 ∧
      (derivative (s.map fun r => X - C r).prod).eval z /
        (s.map fun r => X - C r).prod.eval z =
      (s.map fun r => (z - r)⁻¹).sum := by
  induction s using Multiset.induction_on with
  | empty =>
    simp
  | cons r t ih =>
    have hzr : z - r ≠ 0 := sub_ne_zero.mpr (hz r (Multiset.mem_cons_self r t))
    have ht : ∀ a ∈ t, z ≠ a := fun a ha => hz a (Multiset.mem_cons_of_mem ha)
    obtain ⟨hq_ne, hq_eq⟩ := ih ht
    set q : ℂ[X] := (t.map fun a => X - C a).prod
    have hprod_eval : ((X - C r) * q).eval z = (z - r) * q.eval z := by
      simp [eval_mul, eval_sub, eval_X, eval_C]
    have hp_ne : ((X - C r) * q).eval z ≠ 0 := by
      rw [hprod_eval]
      exact mul_ne_zero hzr hq_ne
    refine ⟨by simpa [q] using hp_ne, ?_⟩
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    rw [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
      eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_mul, eval_sub, eval_X, eval_C]
    change (q.eval z + (z - r) * (derivative q).eval z) / ((z - r) * q.eval z) =
      (z - r)⁻¹ + (t.map fun a => (z - a)⁻¹).sum
    rw [← hq_eq]
    field_simp [hzr, hq_ne]

private lemma circleIntegral_sub_inv_of_not_mem_closedBall {a r : ℂ} {ε : ℝ}
    (hε : 0 ≤ ε) (hr : r ∉ Metric.closedBall a ε) :
    (∮ z in C(a, ε), (z - r)⁻¹) = 0 := by
  have hne : ∀ z ∈ Metric.closedBall a ε, z - r ≠ 0 := by
    intro z hz h0
    exact hr (sub_eq_zero.mp h0 ▸ hz)
  refine Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hε Set.countable_empty
    ?_ ?_
  · exact (continuousOn_id.sub continuousOn_const).inv₀ hne
  · intro z hz
    exact (differentiableAt_id.sub_const r).inv (hne z (Metric.ball_subset_closedBall hz.1))

private lemma continuousOn_multiset_sum_sub_inv (s : Multiset ℂ) {a : ℂ} {ε : ℝ}
    (hs : ∀ r ∈ s, r ∉ Metric.sphere a ε) :
    ContinuousOn (fun z : ℂ => (s.map fun r => (z - r)⁻¹).sum) (Metric.sphere a ε) := by
  induction s using Multiset.induction_on with
  | empty =>
    simpa using (continuousOn_const (c := (0 : ℂ)))
  | cons r t ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    have hr : ContinuousOn (fun z : ℂ => (z - r)⁻¹) (Metric.sphere a ε) := by
      refine (continuousOn_id.sub continuousOn_const).inv₀ fun z hz h0 => ?_
      have hzr : z = r := sub_eq_zero.mp h0
      exact hs r (Multiset.mem_cons_self r t) (hzr ▸ hz)
    exact hr.add (ih fun u hu => hs u (Multiset.mem_cons_of_mem hu))

private lemma circleIntegral_multiset_sum_sub_inv (s : Multiset ℂ) {a : ℂ} {ε : ℝ} (hε : 0 ≤ ε)
    (hs : ∀ r ∈ s, r ∉ Metric.sphere a ε) :
    (∮ z in C(a, ε), (s.map fun r => (z - r)⁻¹).sum) =
      (s.map fun r => ∮ z in C(a, ε), (z - r)⁻¹).sum := by
  induction s using Multiset.induction_on with
  | empty =>
    simp [circleIntegral]
  | cons r t ih =>
    have hr : r ∉ Metric.sphere a ε := hs r (Multiset.mem_cons_self r t)
    have ht : ∀ u ∈ t, u ∉ Metric.sphere a ε := fun u hu => hs u (Multiset.mem_cons_of_mem hu)
    have hcont_r : ContinuousOn (fun z : ℂ => (z - r)⁻¹) (Metric.sphere a ε) := by
      refine (continuousOn_id.sub continuousOn_const).inv₀ fun z hz h0 => ?_
      have hzr : z = r := sub_eq_zero.mp h0
      exact hr (hzr ▸ hz)
    have hcont_t : ContinuousOn (fun z : ℂ => (t.map fun u => (z - u)⁻¹).sum) (Metric.sphere a ε) :=
      continuousOn_multiset_sum_sub_inv t ht
    simp only [Multiset.map_cons, Multiset.sum_cons]
    rw [circleIntegral.integral_add (hcont_r.circleIntegrable hε) (hcont_t.circleIntegrable hε),
      ih ht]

private lemma circleIntegral_logDeriv_eq_card_roots_ball (g : ℂ[X]) (hg : g.Monic)
    {a : ℂ} {ε : ℝ} (hε : 0 < ε) (hsp : ∀ z ∈ Metric.sphere a ε, g.eval z ≠ 0) :
    (2 * Real.pi * Complex.I : ℂ)⁻¹ • (∮ z in C(a, ε), (derivative g).eval z / g.eval z) =
      ((g.roots.filter (· ∈ Metric.ball a ε)).card : ℂ) := by
  have hg_prod : (g.roots.map fun r => X - C r).prod = g :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq hg
      (IsAlgClosed.splits g).natDegree_eq_card_roots.symm
  have hroots_nosp : ∀ r ∈ g.roots, r ∉ Metric.sphere a ε := by
    intro r hr hmem
    exact hsp r hmem ((mem_roots hg.ne_zero).mp hr)
  have hcongr :
      (∮ z in C(a, ε), (derivative g).eval z / g.eval z) =
        ∮ z in C(a, ε), (g.roots.map fun r => (z - r)⁻¹).sum := by
    refine circleIntegral.integral_congr hε.le fun z hz => ?_
    have hz_ne : ∀ r ∈ g.roots, z ≠ r := by
      intro r hr hzr
      exact hroots_nosp r hr (hzr ▸ hz)
    have hld := (logDeriv_prod_multiset g.roots z hz_ne).2
    rwa [hg_prod] at hld
  rw [hcongr, circleIntegral_multiset_sum_sub_inv g.roots hε.le hroots_nosp]
  have heval_each :
      (g.roots.map fun r => ∮ z in C(a, ε), (z - r)⁻¹) =
        g.roots.map fun r => if r ∈ Metric.ball a ε then (2 * Real.pi * Complex.I : ℂ) else 0 := by
    refine Multiset.map_congr rfl fun r hr => ?_
    by_cases hmem : r ∈ Metric.ball a ε
    · simp only [hmem, ↓reduceIte]
      exact circleIntegral.integral_sub_inv_of_mem_ball hmem
    · simp only [hmem, ↓reduceIte]
      have hnotcl : r ∉ Metric.closedBall a ε := by
        intro hcl
        have hlt : dist r a < ε :=
          lt_of_le_of_ne (Metric.mem_closedBall.mp hcl) (Metric.mem_sphere.not.mp (hroots_nosp r hr))
        exact hmem (Metric.mem_ball.mpr hlt)
      exact circleIntegral_sub_inv_of_not_mem_closedBall hε.le hnotcl
  rw [heval_each]
  have hsum : ∀ s : Multiset ℂ,
      ((s.map fun r =>
          if r ∈ Metric.ball a ε then (2 * Real.pi * Complex.I : ℂ) else 0).sum) =
        ((s.filter (· ∈ Metric.ball a ε)).card : ℂ) * (2 * Real.pi * Complex.I : ℂ) := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons r t ih =>
      by_cases hmem : r ∈ Metric.ball a ε
      · simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.filter_cons, hmem, ↓reduceIte,
          Multiset.card_add, Multiset.card_singleton, Nat.cast_add, Nat.cast_one, ih]
        ring
      · simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.filter_cons, hmem, ↓reduceIte,
          zero_add]
        exact ih
  rw [hsum g.roots, smul_eq_mul]
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  field_simp [h2piI]

private lemma monic_sub_C {f : ℂ[X]} (hf : f.Monic) (hdeg : 1 ≤ f.natDegree) (w : ℂ) :
    (f - C w).Monic := by
  have hlt : (C w).degree < f.degree := by
    calc
      (C w).degree ≤ 0 := degree_C_le
      _ < (1 : WithBot ℕ) := by decide
      _ ≤ (f.natDegree : WithBot ℕ) := WithBot.coe_le_coe.mpr hdeg
      _ = f.degree := (degree_eq_natDegree hf.ne_zero).symm
  exact hf.sub_of_left hlt

private lemma card_roots_ball_locally_constant (f : ℂ[X]) (hf_monic : f.Monic)
    (hf_deg : 1 ≤ f.natDegree) (w₀ : ℂ) {a : ℂ} {ε η : ℝ}
    (hε : 0 < ε) (hη : 0 < η) (hsp : ∀ z ∈ Metric.sphere a ε, η ≤ ‖f.eval z - w₀‖) :
    ∃ δ > 0, ∀ w : ℂ, ‖w - w₀‖ < δ →
      ((f - C w).roots.filter (· ∈ Metric.ball a ε)).card =
        ((f - C w₀).roots.filter (· ∈ Metric.ball a ε)).card := by
  obtain ⟨M, hM⟩ :=
    (isCompact_sphere a ε).exists_bound_of_continuousOn (derivative f).continuous.continuousOn
  set M₀ : ℝ := max M 0
  have hM₀_nonneg : 0 ≤ M₀ := le_max_right M 0
  have hM₀_bound : ∀ z ∈ Metric.sphere a ε, ‖(derivative f).eval z‖ ≤ M₀ :=
    fun z hz => (hM z hz).trans (le_max_left M 0)
  set δ : ℝ := min (η / 2) ((η / 2) * η / (ε * (M₀ + 1) + 1))
  have hδ_pos : 0 < δ := by
    refine lt_min (by positivity) ?_
    positivity
  refine ⟨δ, hδ_pos, fun w hw => ?_⟩
  have hw_half : ‖w - w₀‖ < η / 2 := hw.trans_le (min_le_left _ _)
  have hw_bound : ‖w - w₀‖ < (η / 2) * η / (ε * (M₀ + 1) + 1) := hw.trans_le (min_le_right _ _)
  have hsp_w : ∀ z ∈ Metric.sphere a ε, η / 2 ≤ ‖f.eval z - w‖ := by
    intro z hz
    have h1 : ‖f.eval z - w₀‖ ≤ ‖f.eval z - w‖ + ‖w - w₀‖ := by
      have heq : f.eval z - w₀ = (f.eval z - w) + (w - w₀) := by ring
      rw [heq]
      exact norm_add_le _ _
    linarith [hsp z hz]
  have hne_w₀ : ∀ z ∈ Metric.sphere a ε, (f - C w₀).eval z ≠ 0 := by
    intro z hz h0
    have : ‖f.eval z - w₀‖ = 0 := by
      simpa [eval_sub, eval_C] using congrArg norm h0
    linarith [hsp z hz]
  have hne_w : ∀ z ∈ Metric.sphere a ε, (f - C w).eval z ≠ 0 := by
    intro z hz h0
    have : ‖f.eval z - w‖ = 0 := by
      simpa [eval_sub, eval_C] using congrArg norm h0
    linarith [hsp_w z hz]
  have hid_w :=
    circleIntegral_logDeriv_eq_card_roots_ball (f - C w) (monic_sub_C hf_monic hf_deg w) hε hne_w
  have hid_w₀ :=
    circleIntegral_logDeriv_eq_card_roots_ball (f - C w₀) (monic_sub_C hf_monic hf_deg w₀) hε hne_w₀
  have hcont_w : ContinuousOn (fun z => (derivative (f - C w)).eval z / (f - C w).eval z)
      (Metric.sphere a ε) :=
    (derivative (f - C w)).continuous.continuousOn.div (f - C w).continuous.continuousOn hne_w
  have hcont_w₀ : ContinuousOn (fun z => (derivative (f - C w₀)).eval z / (f - C w₀).eval z)
      (Metric.sphere a ε) :=
    (derivative (f - C w₀)).continuous.continuousOn.div (f - C w₀).continuous.continuousOn hne_w₀
  have hdiff_eq :
      (((f - C w).roots.filter (· ∈ Metric.ball a ε)).card : ℂ) -
        (((f - C w₀).roots.filter (· ∈ Metric.ball a ε)).card : ℂ) =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ •
        ∮ z in C(a, ε),
          ((derivative (f - C w)).eval z / (f - C w).eval z -
            (derivative (f - C w₀)).eval z / (f - C w₀).eval z) := by
    rw [← hid_w, ← hid_w₀, ← smul_sub,
      ← circleIntegral.integral_sub (hcont_w.circleIntegrable hε.le)
          (hcont_w₀.circleIntegrable hε.le)]
  have hnorm_integrand :
      ∀ z ∈ Metric.sphere a ε,
        ‖(derivative (f - C w)).eval z / (f - C w).eval z -
          (derivative (f - C w₀)).eval z / (f - C w₀).eval z‖ ≤
        M₀ * ‖w - w₀‖ / ((η / 2) * η) := by
    intro z hz
    have hderiv_sub : ∀ u : ℂ, derivative (f - C u) = derivative f := fun u => by
      simp [derivative_sub, derivative_C]
    rw [hderiv_sub w, hderiv_sub w₀]
    simp only [eval_sub, eval_C]
    have h1 : f.eval z - w ≠ 0 := by simpa [eval_sub, eval_C] using hne_w z hz
    have h2 : f.eval z - w₀ ≠ 0 := by simpa [eval_sub, eval_C] using hne_w₀ z hz
    have halg :
        (derivative f).eval z / (f.eval z - w) - (derivative f).eval z / (f.eval z - w₀) =
          (derivative f).eval z * (w - w₀) / ((f.eval z - w) * (f.eval z - w₀)) := by
      field_simp [h1, h2]
      ring
    rw [halg, norm_div, norm_mul, norm_mul]
    have hnum_le : ‖(derivative f).eval z‖ * ‖w - w₀‖ ≤ M₀ * ‖w - w₀‖ :=
      mul_le_mul_of_nonneg_right (hM₀_bound z hz) (norm_nonneg _)
    have hden_le : (η / 2) * η ≤ ‖f.eval z - w‖ * ‖f.eval z - w₀‖ :=
      mul_le_mul (hsp_w z hz) (hsp z hz) hη.le (norm_nonneg _)
    exact div_le_div₀ (by positivity) hnum_le (by positivity) hden_le
  have hnorm_lt_one :
      ‖(((f - C w).roots.filter (· ∈ Metric.ball a ε)).card : ℂ) -
        (((f - C w₀).roots.filter (· ∈ Metric.ball a ε)).card : ℂ)‖ < 1 := by
    rw [hdiff_eq]
    have hM_le : M₀ ≤ M₀ + 1 := by linarith
    have hw_le : ‖w - w₀‖ ≤ (η / 2) * η / (ε * (M₀ + 1) + 1) := hw_bound.le
    calc
      ‖(2 * Real.pi * Complex.I : ℂ)⁻¹ •
          ∮ z in C(a, ε),
            ((derivative (f - C w)).eval z / (f - C w).eval z -
              (derivative (f - C w₀)).eval z / (f - C w₀).eval z)‖
          ≤ ε * (M₀ * ‖w - w₀‖ / ((η / 2) * η)) :=
        circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hε.le hnorm_integrand
      _ ≤ ε * ((M₀ + 1) * ((η / 2) * η / (ε * (M₀ + 1) + 1)) / ((η / 2) * η)) := by
        gcongr
      _ = ε * (M₀ + 1) / (ε * (M₀ + 1) + 1) := by
        have hpos1 : (η / 2) * η ≠ 0 := by positivity
        have hpos2 : ε * (M₀ + 1) + 1 ≠ 0 := by positivity
        field_simp [hpos1, hpos2]
      _ < 1 := by
        rw [div_lt_one (by positivity)]
        linarith
  set m₁ : ℕ := ((f - C w).roots.filter (· ∈ Metric.ball a ε)).card
  set m₂ : ℕ := ((f - C w₀).roots.filter (· ∈ Metric.ball a ε)).card
  have habs : |(m₁ : ℝ) - (m₂ : ℝ)| < 1 := by
    have hnorm_eq : ‖(m₁ : ℂ) - (m₂ : ℂ)‖ = |(m₁ : ℝ) - (m₂ : ℝ)| := by
      rw [← Complex.ofReal_natCast m₁, ← Complex.ofReal_natCast m₂, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
    rwa [← hnorm_eq]
  have habs_int : |(m₁ : ℤ) - (m₂ : ℤ)| < 1 := by
    exact_mod_cast habs
  have heq_int : (m₁ : ℤ) = (m₂ : ℤ) := by
    rw [abs_lt] at habs_int
    omega
  exact Int.ofNat.inj heq_int

private lemma frontier_connectedComponentIn_sublevel (f : ℂ[X]) (c : ℂ) :
    frontier (connectedComponentIn {z : ℂ | ‖f.eval z‖ < 1} c) ⊆ {z : ℂ | ‖f.eval z‖ = 1} := by
  set U : Set ℂ := {z : ℂ | ‖f.eval z‖ < 1}
  set Comp : Set ℂ := connectedComponentIn U c
  have hU_open : IsOpen U := isOpen_lt f.continuous.norm continuous_const
  have hComp_open : IsOpen Comp := hU_open.connectedComponentIn
  intro z hz
  have hz_cl : z ∈ closure Comp := hz.1
  have hz_not : z ∉ Comp := by
    rw [← hComp_open.interior_eq]
    exact hz.2
  have hle : ‖f.eval z‖ ≤ 1 := by
    have hU_le : U ⊆ {w : ℂ | ‖f.eval w‖ ≤ 1} := fun _ hw => Set.mem_ofPred.mpr (le_of_lt hw)
    have hcl_sub : closure Comp ⊆ {w : ℂ | ‖f.eval w‖ ≤ 1} :=
      closure_minimal ((connectedComponentIn_subset U c).trans hU_le)
        (isClosed_le f.continuous.norm continuous_const)
    exact hcl_sub hz_cl
  have hnotlt : ¬ ‖f.eval z‖ < 1 := by
    intro hlt
    have hzU : z ∈ U := hlt
    have hVz_open : IsOpen (connectedComponentIn U z) := hU_open.connectedComponentIn
    have hz_mem_Vz : z ∈ connectedComponentIn U z := mem_connectedComponentIn hzU
    obtain ⟨x, hxV, hxComp⟩ :=
      mem_closure_iff.mp hz_cl (connectedComponentIn U z) hVz_open hz_mem_Vz
    have hComp_eq : connectedComponentIn U z = Comp := by
      have h1 : connectedComponentIn U z = connectedComponentIn U x :=
        connectedComponentIn_eq hxV
      have h2 : Comp = connectedComponentIn U x := connectedComponentIn_eq hxComp
      exact h1.trans h2.symm
    exact hz_not (hComp_eq ▸ hz_mem_Vz)
  exact le_antisymm hle (not_lt.mp hnotlt)

private lemma fold_min_pos {α : Type*} (s : Finset α) (b : ℝ) (g : α → ℝ)
    (hb : 0 < b) (hg : ∀ x ∈ s, 0 < g x) :
    0 < s.fold min b g := by
  induction s using Finset.induction_on with
  | empty => simpa using hb
  | insert x t hx ih =>
    rw [Finset.fold_insert hx]
    exact lt_min (hg x (Finset.mem_insert_self x t))
      (ih fun y hy => hg y (Finset.mem_insert_of_mem hy))

private lemma fold_min_le_base {α : Type*} (s : Finset α) (b : ℝ) (g : α → ℝ) :
    s.fold min b g ≤ b :=
  (Finset.fold_min_le b).mpr (Or.inl le_rfl)

private lemma fold_min_le_of_mem {α : Type*} (s : Finset α) (b : ℝ) (g : α → ℝ)
    {x : α} (hx : x ∈ s) :
    s.fold min b g ≤ g x :=
  (Finset.fold_min_le (g x)).mpr (Or.inr ⟨x, hx, le_rfl⟩)

private lemma card_roots_component_locally_constant (f : ℂ[X]) (hf_monic : f.Monic)
    (hf_deg : 1 ≤ f.natDegree) (c : ℂ) :
    ∀ w₀ ∈ Metric.ball (0 : ℂ) 1, ∃ δ > 0, ∀ w : ℂ, ‖w - w₀‖ < δ →
      ((f - C w).roots.filter (· ∈ connectedComponentIn {z | ‖f.eval z‖ < 1} c)).card =
        ((f - C w₀).roots.filter (· ∈ connectedComponentIn {z | ‖f.eval z‖ < 1} c)).card := by
  set U : Set ℂ := {z : ℂ | ‖f.eval z‖ < 1}
  set Comp : Set ℂ := connectedComponentIn U c
  have hU_open : IsOpen U := isOpen_lt f.continuous.norm continuous_const
  have hComp_open : IsOpen Comp := hU_open.connectedComponentIn
  have hdeg_pos : 0 < f.degree := by
    rw [degree_eq_natDegree hf_monic.ne_zero]
    exact Nat.cast_pos.mpr (by omega)
  have htend : Filter.Tendsto (fun z : ℂ => ‖f.eval z‖) (Bornology.cobounded ℂ) Filter.atTop :=
    f.tendsto_norm_atTop hdeg_pos tendsto_norm_cobounded_atTop
  have hlarge : ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, R ≤ ‖z‖ → 2 ≤ ‖f.eval z‖ := by
    have hev : ∀ᶠ z : ℂ in Bornology.cobounded ℂ, (2 : ℝ) ≤ ‖f.eval z‖ :=
      htend.eventually (Filter.eventually_ge_atTop 2)
    obtain ⟨R₀, _, hR₀⟩ := (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).eventually_iff.mp hev
    refine ⟨max R₀ 0 + 1, by positivity, fun z hz => ?_⟩
    apply hR₀
    intro hcl
    have hle : ‖z‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hcl
    linarith [le_max_left R₀ 0]
  obtain ⟨R, hR_pos, hR_ge⟩ := hlarge
  intro w₀ hw₀
  have hw₀_lt : ‖w₀‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw₀
  let g₀ : ℂ[X] := f - C w₀
  have hg₀_monic : g₀.Monic := monic_sub_C hf_monic hf_deg w₀
  let S : Finset ℂ := g₀.roots.toFinset
  have hS_root : ∀ a ∈ S, f.eval a = w₀ := by
    intro a ha
    have h0 : g₀.eval a = 0 := (mem_roots hg₀_monic.ne_zero).mp (Multiset.mem_toFinset.mp ha)
    simpa [g₀, eval_sub, eval_C, sub_eq_zero] using h0
  have hS_rad : ∀ a ∈ S, ∃ r > 0,
      (a ∈ Comp → Metric.closedBall a r ⊆ Comp) ∧ (a ∉ Comp → Disjoint (Metric.closedBall a r) Comp) := by
    intro a ha
    by_cases haComp : a ∈ Comp
    · obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hComp_open a haComp
      refine ⟨r / 2, half_pos hr_pos, fun _ => ?_, fun h => absurd haComp h⟩
      exact (Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans hr_sub
    · have ha_ncl : a ∉ closure Comp := by
        intro hcl
        have hfr : a ∈ frontier Comp := ⟨hcl, by rwa [hComp_open.interior_eq]⟩
        have hnorm1 : ‖f.eval a‖ = 1 := frontier_connectedComponentIn_sublevel f c hfr
        rw [hS_root a ha] at hnorm1
        linarith
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl a ha_ncl
      refine ⟨r / 2, half_pos hr_pos, fun h => absurd h haComp, fun _ => ?_⟩
      rw [Set.disjoint_left]
      intro z hz hzComp
      have hz_ncl : z ∈ (closure Comp)ᶜ :=
        hr_sub (Metric.closedBall_subset_ball (half_lt_self hr_pos) hz)
      exact hz_ncl (subset_closure hzComp)
  choose rad hrad_pos hrad_prop using fun a : S => hS_rad a.1 a.2
  -- Choose uniform positive radius `ε`
  let r_mem : ℝ := S.attach.fold min 1 (fun a => rad a)
  have hr_mem_pos : 0 < r_mem :=
    fold_min_pos S.attach 1 (fun a => rad a) one_pos fun a _ => hrad_pos a
  have hr_mem_le : ∀ a : S, r_mem ≤ rad a := fun a =>
    fold_min_le_of_mem S.attach 1 (fun x => rad x) (Finset.mem_attach S a)
  let pairs : Finset (ℂ × ℂ) := (S ×ˢ S).filter (fun p => p.1 ≠ p.2)
  let ε : ℝ := pairs.fold min r_mem (fun p => dist p.1 p.2 / 3)
  have hε_pos : 0 < ε :=
    fold_min_pos pairs r_mem (fun p => dist p.1 p.2 / 3) hr_mem_pos fun p hp =>
      div_pos (dist_pos.mpr (Finset.mem_filter.mp hp).2) (by norm_num)
  have hε_le_r_mem : ε ≤ r_mem :=
    fold_min_le_base pairs r_mem (fun p => dist p.1 p.2 / 3)
  have hε_le_rad : ∀ a : S, ε ≤ rad a := fun a => hε_le_r_mem.trans (hr_mem_le a)
  have hε_le_dist : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ε ≤ dist a b / 3 := fun a ha b hb hab =>
    fold_min_le_of_mem pairs r_mem (fun p => dist p.1 p.2 / 3) (x := (a, b))
      (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩)
  have hball_in_Comp : ∀ a ∈ S, a ∈ Comp → Metric.closedBall a ε ⊆ Comp := fun a ha haComp =>
    (Metric.closedBall_subset_closedBall (hε_le_rad ⟨a, ha⟩)).trans ((hrad_prop ⟨a, ha⟩).1 haComp)
  have hball_disj_Comp : ∀ a ∈ S, a ∉ Comp → Disjoint (Metric.closedBall a ε) Comp := fun a ha haComp =>
    ((hrad_prop ⟨a, ha⟩).2 haComp).mono_left (Metric.closedBall_subset_closedBall (hε_le_rad ⟨a, ha⟩))
  have hball_disj : ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
      Disjoint (Metric.closedBall a ε) (Metric.closedBall b ε) := by
    intro a ha b hb hab
    rw [Set.disjoint_left]
    intro z hza hzb
    have hle : ε ≤ dist a b / 3 := hε_le_dist a ha b hb hab
    have htri : dist a b ≤ dist a z + dist z b := dist_triangle a z b
    rw [dist_comm a z] at htri
    have h1 : dist z a ≤ ε := Metric.mem_closedBall.mp hza
    have h2 : dist z b ≤ ε := Metric.mem_closedBall.mp hzb
    linarith [dist_pos.mpr hab]
  -- Compact complement `K` where `f - C w₀` has no roots
  let R' : ℝ := R + ε
  let K : Set ℂ := Metric.closedBall 0 R' \ ⋃ a ∈ S, Metric.ball a ε
  have hK_compact : IsCompact K :=
    (isCompact_closedBall (0 : ℂ) R').diff (isOpen_biUnion fun _ _ => Metric.isOpen_ball)
  have hK_ne : ∀ z ∈ K, f.eval z - w₀ ≠ 0 := by
    intro z hz h0
    have hzS : z ∈ S := by
      rw [Multiset.mem_toFinset]
      exact (mem_roots hg₀_monic.ne_zero).mpr (by simpa [g₀, eval_sub, eval_C] using h0)
    exact hz.2 (Set.mem_biUnion hzS (Metric.mem_ball_self hε_pos))
  have hη_ex : ∃ η > 0, ∀ z ∈ K, η ≤ ‖f.eval z - w₀‖ := by
    rcases K.eq_empty_or_nonempty with hK_emp | hK_ne'
    · exact ⟨1, one_pos, fun z hz => absurd (hK_emp ▸ hz) (Set.notMem_empty z)⟩
    · have hcont : ContinuousOn (fun z : ℂ => ‖f.eval z - w₀‖) K :=
        (f.continuous.sub continuous_const).norm.continuousOn
      obtain ⟨z₀, hz₀K, hz₀_min⟩ := hK_compact.exists_isMinOn hK_ne' hcont
      exact ⟨‖f.eval z₀ - w₀‖, norm_pos_iff.mpr (hK_ne z₀ hz₀K), fun z hz => hz₀_min hz⟩
  obtain ⟨η, hη_pos, hη_bound⟩ := hη_ex
  have hsphere_sub_K : ∀ a ∈ S, Metric.sphere a ε ⊆ K := by
    intro a ha z hz
    refine ⟨?_, ?_⟩
    · have ha_lt_R : ‖a‖ < R := by
        by_contra hge
        have h2 := hR_ge a (not_lt.mp hge)
        rw [hS_root a ha] at h2
        linarith
      have hz_norm : ‖z‖ ≤ R' := by
        have hdist : ‖z - a‖ = ε := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
        have htri : ‖z‖ ≤ ‖z - a‖ + ‖a‖ := by
          have : z = (z - a) + a := by ring
          conv_lhs => rw [this]
          exact norm_add_le _ _
        linarith
      simpa [Metric.mem_closedBall, dist_zero_right] using hz_norm
    · intro hmem
      obtain ⟨b, hbS, hzb⟩ := Set.mem_iUnion₂.mp hmem
      by_cases hab : a = b
      · subst hab
        have h1 : dist z a = ε := Metric.mem_sphere.mp hz
        have h2 : dist z a < ε := Metric.mem_ball.mp hzb
        linarith
      · exact Set.disjoint_left.mp (hball_disj a ha b hbS hab)
          (Metric.sphere_subset_closedBall hz) (Metric.ball_subset_closedBall hzb)
  -- Local constancy on each ball `B(a, ε)` for `a ∈ S.filter (· ∈ Comp)`
  let S_in : Finset ℂ := S.filter (· ∈ Comp)
  have hball_loc : ∀ a ∈ S_in, ∃ δ_a > 0, ∀ w : ℂ, ‖w - w₀‖ < δ_a →
      ((f - C w).roots.filter (· ∈ Metric.ball a ε)).card =
        ((f - C w₀).roots.filter (· ∈ Metric.ball a ε)).card := by
    intro a ha
    have haS : a ∈ S := (Finset.mem_filter.mp ha).1
    exact card_roots_ball_locally_constant f hf_monic hf_deg w₀ hε_pos hη_pos
      (fun z hz => hη_bound z (hsphere_sub_K a haS hz))
  choose δ_a hδ_a_pos hδ_a_eq using fun a : S_in => hball_loc a.1 a.2
  let δ₀ : ℝ := min η (1 - ‖w₀‖)
  have hδ₀_pos : 0 < δ₀ := lt_min hη_pos (by linarith)
  let δ : ℝ := S_in.attach.fold min δ₀ (fun a => δ_a a)
  have hδ_pos : 0 < δ :=
    fold_min_pos S_in.attach δ₀ (fun a => δ_a a) hδ₀_pos fun a _ => hδ_a_pos a
  have hδ_le_δ₀ : δ ≤ δ₀ :=
    fold_min_le_base S_in.attach δ₀ (fun a => δ_a a)
  have hδ_le_a : ∀ a : S_in, δ ≤ δ_a a := fun a =>
    fold_min_le_of_mem S_in.attach δ₀ (fun x => δ_a x) (Finset.mem_attach S_in a)
  -- For any `w` with `‖w - w₀‖ < δ₀`, the roots of `f - C w` in `Comp` partition across `S_in`
  have hdecomp : ∀ w : ℂ, ‖w - w₀‖ < δ₀ →
      ((f - C w).roots.filter (· ∈ Comp)).card =
        ∑ a ∈ S_in, ((f - C w).roots.filter (· ∈ Metric.ball a ε)).card := by
    intro w hw
    have hw_η : ‖w - w₀‖ < η := hw.trans_le (min_le_left _ _)
    have hw_ball : ‖w‖ < 1 := by
      have htri : ‖w‖ ≤ ‖w - w₀‖ + ‖w₀‖ := by
        have : w = (w - w₀) + w₀ := by ring
        conv_lhs => rw [this]
        exact norm_add_le _ _
      linarith [hw.trans_le (min_le_right _ _)]
    have hroots_in_balls : ∀ z ∈ (f - C w).roots, ∃ a ∈ S, z ∈ Metric.ball a ε := by
      intro z hz
      have hfz : f.eval z = w := by
        have h0 : (f - C w).eval z = 0 :=
          (mem_roots (monic_sub_C hf_monic hf_deg w).ne_zero).mp hz
        simpa [eval_sub, eval_C, sub_eq_zero] using h0
      have hz_norm : ‖z‖ ≤ R' := by
        have hltR : ‖z‖ < R := by
          by_contra hge
          have h2 := hR_ge z (not_lt.mp hge)
          rw [hfz] at h2
          linarith
        linarith
      by_contra hnot
      push Not at hnot
      have hzK : z ∈ K := ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hz_norm,
        fun hmem => by
          obtain ⟨a, haS, hza⟩ := Set.mem_iUnion₂.mp hmem
          exact hnot a haS hza⟩
      have hge := hη_bound z hzK
      rw [hfz] at hge
      linarith
    have hmem_iff : ∀ z ∈ (f - C w).roots,
        z ∈ Comp ↔ ∃ a ∈ S_in, z ∈ Metric.ball a ε := by
      intro z hz
      constructor
      · intro hzComp
        obtain ⟨a, haS, hza⟩ := hroots_in_balls z hz
        have haComp : a ∈ Comp := by
          by_contra ha_not
          exact Set.disjoint_left.mp (hball_disj_Comp a haS ha_not)
            (Metric.ball_subset_closedBall hza) hzComp
        exact ⟨a, Finset.mem_filter.mpr ⟨haS, haComp⟩, hza⟩
      · rintro ⟨a, ha_in, hza⟩
        obtain ⟨haS, haComp⟩ := Finset.mem_filter.mp ha_in
        exact hball_in_Comp a haS haComp (Metric.ball_subset_closedBall hza)
    have hcard_multiset : ∀ s : Multiset ℂ,
        (∀ z ∈ s, z ∈ Comp ↔ ∃ a ∈ S_in, z ∈ Metric.ball a ε) →
        (s.filter (· ∈ Comp)).card = ∑ a ∈ S_in, (s.filter (· ∈ Metric.ball a ε)).card := by
      intro s
      induction s using Multiset.induction_on with
      | empty =>
        intro _
        simp
      | cons z t ih =>
        intro hiff
        have ht := ih fun u hu => hiff u (Multiset.mem_cons_of_mem hu)
        simp only [Multiset.filter_cons]
        by_cases hzComp : z ∈ Comp
        · simp only [hzComp, ↓reduceIte, Multiset.card_add, Multiset.card_singleton]
          obtain ⟨a₀, ha₀_in, hza₀⟩ := (hiff z (Multiset.mem_cons_self z t)).mp hzComp
          have huniq : ∀ a ∈ S_in, z ∈ Metric.ball a ε ↔ a = a₀ := by
            intro a ha
            constructor
            · intro hza
              by_contra hne
              have haS : a ∈ S := (Finset.mem_filter.mp ha).1
              have ha₀S : a₀ ∈ S := (Finset.mem_filter.mp ha₀_in).1
              exact Set.disjoint_left.mp (hball_disj a haS a₀ ha₀S hne)
                (Metric.ball_subset_closedBall hza) (Metric.ball_subset_closedBall hza₀)
            · rintro rfl
              exact hza₀
          have hsum_step :
              (∑ a ∈ S_in,
                ((if z ∈ Metric.ball a ε then ({z} : Multiset ℂ) else 0).card +
                  (t.filter (· ∈ Metric.ball a ε)).card)) =
              1 + ∑ a ∈ S_in, (t.filter (· ∈ Metric.ball a ε)).card := by
            calc
              (∑ a ∈ S_in,
                  ((if z ∈ Metric.ball a ε then ({z} : Multiset ℂ) else 0).card +
                    (t.filter (· ∈ Metric.ball a ε)).card))
                  = ∑ a ∈ S_in,
                      ((if a = a₀ then 1 else 0) + (t.filter (· ∈ Metric.ball a ε)).card) := by
                    refine Finset.sum_congr rfl fun a ha => ?_
                    simp only [huniq a ha]
                    split_ifs <;> simp
              _ = (∑ a ∈ S_in, if a = a₀ then 1 else 0) +
                    ∑ a ∈ S_in, (t.filter (· ∈ Metric.ball a ε)).card := Finset.sum_add_distrib
              _ = 1 + ∑ a ∈ S_in, (t.filter (· ∈ Metric.ball a ε)).card := by
                    simp [ha₀_in]
          rw [hsum_step, ht]
        · simp only [hzComp, ↓reduceIte, zero_add, ht]
          refine Finset.sum_congr rfl fun a ha => ?_
          have hnot : z ∉ Metric.ball a ε := fun hza =>
            hzComp ((hiff z (Multiset.mem_cons_self z t)).mpr ⟨a, ha, hza⟩)
          simp [hnot]
    exact hcard_multiset (f - C w).roots hmem_iff
  refine ⟨δ, hδ_pos, fun w hw => ?_⟩
  rw [hdecomp w (hw.trans_le hδ_le_δ₀), hdecomp w₀ (by simpa using hδ₀_pos)]
  refine Finset.sum_congr rfl fun a ha => ?_
  exact hδ_a_eq ⟨a, ha⟩ w (hw.trans_le (hδ_le_a ⟨a, ha⟩))

private lemma eq_of_locally_constant_on_ball {g : ℂ → ℕ}
    (hloc : ∀ w₀ ∈ Metric.ball (0 : ℂ) 1, ∃ δ > 0, ∀ w : ℂ, ‖w - w₀‖ < δ → g w = g w₀)
    {w₁ w₂ : ℂ} (hw₁ : w₁ ∈ Metric.ball (0 : ℂ) 1) (hw₂ : w₂ ∈ Metric.ball (0 : ℂ) 1) :
    g w₁ = g w₂ := by
  let B : Set ℂ := Metric.ball (0 : ℂ) 1
  let U₁ : Set ℂ := {w ∈ B | g w = g w₁}
  let U₂ : Set ℂ := {w ∈ B | g w ≠ g w₁}
  have hU₁_open : IsOpen U₁ := by
    rw [Metric.isOpen_iff]
    intro w hw
    obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball w hw.1
    obtain ⟨δ₂, hδ₂_pos, hδ₂_eq⟩ := hloc w hw.1
    refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun z hz => ?_⟩
    have hz1 : z ∈ Metric.ball w δ₁ := Metric.mem_ball.mpr ((Metric.mem_ball.mp hz).trans_le (min_le_left _ _))
    have hz2 : ‖z - w‖ < δ₂ := by
      simpa [dist_eq_norm] using (Metric.mem_ball.mp hz).trans_le (min_le_right _ _)
    exact ⟨hδ₁_sub hz1, (hδ₂_eq z hz2).trans hw.2⟩
  have hU₂_open : IsOpen U₂ := by
    rw [Metric.isOpen_iff]
    intro w hw
    obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball w hw.1
    obtain ⟨δ₂, hδ₂_pos, hδ₂_eq⟩ := hloc w hw.1
    refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun z hz => ?_⟩
    have hz1 : z ∈ Metric.ball w δ₁ := Metric.mem_ball.mpr ((Metric.mem_ball.mp hz).trans_le (min_le_left _ _))
    have hz2 : ‖z - w‖ < δ₂ := by
      simpa [dist_eq_norm] using (Metric.mem_ball.mp hz).trans_le (min_le_right _ _)
    exact ⟨hδ₁_sub hz1, by rw [hδ₂_eq z hz2]; exact hw.2⟩
  have hB_pre : IsPreconnected B := (convex_ball (0 : ℂ) 1).isPreconnected
  by_contra hne
  have hne' : g w₂ ≠ g w₁ := Ne.symm hne
  have hinter : (B ∩ (U₁ ∩ U₂)).Nonempty :=
    hB_pre U₁ U₂ hU₁_open hU₂_open
      (fun w hw => by by_cases h : g w = g w₁; exact Or.inl ⟨hw, h⟩; exact Or.inr ⟨hw, h⟩)
      ⟨w₁, hw₁, hw₁, rfl⟩
      ⟨w₂, hw₂, hw₂, hne'⟩
  obtain ⟨w, _, hw1, hw2⟩ := hinter
  exact hw2.2 hw1.2

end Helpers

section ComponentLemma

variable (n : ℕ) (f : ℂ[X]) (hn : n ≥ 2) (hnum : f.natDegree = n)
variable (h_monic : f.Monic)
variable (h : f.rootSet ℂ ⊆ Metric.ball 0 1)
include hn hnum h h_monic

open scoped Classical in
theorem exists_connected_component_contains_two_roots :
    ∃ C, C ⊆ {z | ‖f.eval z‖ < 1} ∧ IsConnected C ∧
      2 ≤ (f.roots.filter (· ∈ C)).card := by
  obtain ⟨c, hc_deriv, hc_norm⟩ := exists_critical_point_norm_lt_one hn hnum h_monic h
  set Comp : Set ℂ := connectedComponentIn {z : ℂ | ‖f.eval z‖ < 1} c
  refine ⟨Comp, connectedComponentIn_subset _ _, isConnected_connectedComponentIn_iff.mpr hc_norm, ?_⟩
  have hdeg : 1 ≤ f.natDegree := by omega
  have hloc := card_roots_component_locally_constant f h_monic hdeg c
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by simp
  have hfc_mem : f.eval c ∈ Metric.ball (0 : ℂ) 1 := by
    simpa [Metric.mem_ball, dist_zero_right] using hc_norm
  have hcard_eq :
      (f.roots.filter (· ∈ Comp)).card =
        ((f - C (f.eval c)).roots.filter (· ∈ Comp)).card := by
    simpa using eq_of_locally_constant_on_ball hloc h0_mem hfc_mem
  rw [hcard_eq]
  set g : ℂ[X] := f - C (f.eval c)
  have hg_ne : g ≠ 0 := (monic_sub_C h_monic hdeg (f.eval c)).ne_zero
  have hg_root : g.IsRoot c := by simp [g, IsRoot]
  have hg_deriv_root : (derivative g).IsRoot c := by
    simpa [g, IsRoot, derivative_sub, derivative_C] using hc_deriv
  have htwo_le_mult : 2 ≤ g.rootMultiplicity c := by
    have hlt : 1 < g.rootMultiplicity c := by
      rw [one_lt_rootMultiplicity_iff_isRoot_iterate_derivative hg_ne]
      intro m hm
      interval_cases m
      · exact hg_root
      · exact hg_deriv_root
    omega
  have hc_in_Comp : c ∈ Comp := mem_connectedComponentIn hc_norm
  calc
    2 ≤ g.rootMultiplicity c := htwo_le_mult
    _ = g.roots.count c := (count_roots g).symm
    _ = (g.roots.filter (· ∈ Comp)).count c := (Multiset.count_filter_of_pos hc_in_Comp).symm
    _ ≤ (g.roots.filter (· ∈ Comp)).card := Multiset.count_le_card c _

end ComponentLemma

end Erdos1041
