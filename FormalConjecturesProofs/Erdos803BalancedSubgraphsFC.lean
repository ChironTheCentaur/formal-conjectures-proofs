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

set_option autoImplicit false

@[expose] public section

namespace SimpleGraph

variable {V : Type*} [Fintype V]

/--
We call a graph $D$-balanced (or $D$-almost-regular) if the maximum degree is at most $D$ times the
minimum degree.
-/
def IsBalanced (G : SimpleGraph V) (D : ℝ) [DecidableRel G.Adj] : Prop :=
    G.maxDegree <= D * G.minDegree

end SimpleGraph

open Filter Real SimpleGraph

namespace Erdos803

/-! ### Section 1: Elementary Real, Combinatorial, and Product-Bernoulli Helpers -/

private lemma choose_le_exp_div_pow (N k : ℕ) (hk : 0 < k) :
    (N.choose k : ℝ) ≤ (Real.exp 1 * (N : ℝ) / (k : ℝ)) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hdesc : (k.factorial : ℝ) * (N.choose k : ℝ) ≤ (N : ℝ) ^ k := by
    have h1 : k.factorial * N.choose k = N.descFactorial k :=
      (Nat.descFactorial_eq_factorial_mul_choose N k).symm
    have h2 : N.descFactorial k ≤ N ^ k := Nat.descFactorial_le_pow N k
    exact_mod_cast h1.le.trans h2
  have hexp_term : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg k) (k + 1)
    have hmem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
    have hle : (k : ℝ) ^ k / (k.factorial : ℝ) ≤
        ∑ i ∈ Finset.range (k + 1), (k : ℝ) ^ i / (i.factorial : ℝ) :=
      Finset.single_le_sum (f := fun i => (k : ℝ) ^ i / (i.factorial : ℝ))
        (fun i _ => by positivity) hmem
    exact hle.trans hsum
  have hexp_pow : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
    rw [← Real.exp_nat_mul, mul_one]
  calc
    (N.choose k : ℝ) ≤ (N : ℝ) ^ k / (k.factorial : ℝ) := by
      rwa [le_div_iff₀ hfac_pos, mul_comm]
    _ = ((N : ℝ) / (k : ℝ)) ^ k * ((k : ℝ) ^ k / (k.factorial : ℝ)) := by
      rw [div_pow]
      field_simp [hk_pos.ne', hfac_pos.ne']
    _ ≤ ((N : ℝ) / (k : ℝ)) ^ k * Real.exp (k : ℝ) := by
      gcongr
    _ = (Real.exp 1 * (N : ℝ) / (k : ℝ)) ^ k := by
      rw [hexp_pow, ← mul_pow, mul_comm ((N : ℝ) / (k : ℝ)), mul_div_assoc]

private lemma exp_half_le_one_add {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp (x / 2) ≤ 1 + x := by
  have h1 : 1 - x / 2 ≤ Real.exp (-(x / 2)) := by
    have := Real.add_one_le_exp (-(x / 2))
    linarith
  have hpos : 0 < 1 - x / 2 := by linarith
  have hexp_inv : Real.exp (x / 2) = (Real.exp (-(x / 2)))⁻¹ := by
    rw [Real.exp_neg, inv_inv]
  rw [hexp_inv]
  have h2 : (Real.exp (-(x / 2)))⁻¹ ≤ (1 - x / 2)⁻¹ :=
    inv_anti₀ hpos h1
  have h3 : (1 - x / 2)⁻¹ ≤ 1 + x := by
    rw [inv_le_iff_one_le_mul₀ hpos]
    nlinarith
  exact h2.trans h3

private lemma half_le_log_one_add {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x / 2 ≤ Real.log (1 + x) := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  exact exp_half_le_one_add hx0 hx1

private lemma sqrt_log_ge_half {m : ℕ} (hm : 2 ≤ m) : (1 / 2 : ℝ) ≤ √(Real.log m) := by
  have hlog2 : (1 / 4 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hlogm : (1 / 4 : ℝ) ≤ Real.log (m : ℝ) :=
    hlog2.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hm))
  calc
    (1 / 2 : ℝ) = √(1 / 4 : ℝ) := by norm_num
    _ ≤ √(Real.log (m : ℝ)) := Real.sqrt_le_sqrt hlogm

/-- Product-Bernoulli probability weight on subsets of a finite type. -/
private def prodWeight {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ) (S : Finset ι) : ℝ :=
  (∏ i ∈ S, p i) * (∏ i ∈ Finset.univ \ S, (1 - p i))

private lemma prodWeight_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) (S : Finset ι) :
    0 ≤ prodWeight p S := by
  unfold prodWeight
  apply mul_nonneg
  · exact Finset.prod_nonneg (fun i _ => hp0 i)
  · exact Finset.prod_nonneg (fun i _ => sub_nonneg.mpr (hp1 i))

private lemma sum_prod_compl {ι : Type*} [DecidableEq ι] (U : Finset ι) (p : ι → ℝ) :
    ∑ S ∈ U.powerset, (∏ i ∈ S, p i) * (∏ i ∈ U \ S, (1 - p i)) = 1 := by
  have h := Finset.prod_add (f := p) (g := fun i => 1 - p i) U
  have hone : ∏ i ∈ U, (p i + (1 - p i)) = 1 := by
    apply Finset.prod_eq_one
    intro i _
    ring
  rw [hone] at h
  exact h.symm

private lemma sum_prodWeight {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ) :
    ∑ S : Finset ι, prodWeight p S = 1 := by
  have hpow : (Finset.univ : Finset (Finset ι)) = (Finset.univ : Finset ι).powerset := by
    ext S; simp
  rw [hpow]
  exact sum_prod_compl (Finset.univ : Finset ι) p

private lemma sum_prodWeight_subset {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (T : Finset ι) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset ι => T ⊆ S), prodWeight p S = ∏ i ∈ T, p i := by
  let U : Finset ι := Finset.univ \ T
  have hbij : ∑ S ∈ Finset.univ.filter (fun S : Finset ι => T ⊆ S), prodWeight p S =
      ∑ R ∈ U.powerset, prodWeight p (T ∪ R) := by
    refine Finset.sum_nbij (fun S => S \ T) ?_ ?_ ?_ ?_
    · intro S _
      simp only [Finset.mem_powerset, U]
      intro x hx
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hx ⊢
      exact hx.2
    · intro S₁ hS₁ S₂ hS₂ heq
      dsimp only at heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hS₁ hS₂
      have h1 : T ∪ (S₁ \ T) = S₁ := Finset.union_sdiff_of_subset hS₁
      have h2 : T ∪ (S₂ \ T) = S₂ := Finset.union_sdiff_of_subset hS₂
      rw [← h1, ← h2, heq]
    · intro R hR
      simp only [Finset.mem_coe, Finset.mem_powerset, U] at hR
      refine ⟨T ∪ R, ?_, ?_⟩
      · simp [Finset.subset_union_left]
      · have hdisj : Disjoint T R := by
          rw [Finset.disjoint_left]
          intro x hxT hxR
          have := hR hxR
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at this
          exact this hxT
        exact Finset.union_sdiff_cancel_left hdisj
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      rw [Finset.union_sdiff_of_subset hS]
  rw [hbij]
  have hterm : ∀ R ∈ U.powerset,
      prodWeight p (T ∪ R) = (∏ i ∈ T, p i) * ((∏ i ∈ R, p i) * (∏ i ∈ U \ R, (1 - p i))) := by
    intro R hR
    simp only [Finset.mem_powerset] at hR
    have hdisj : Disjoint T R := by
      rw [Finset.disjoint_left]
      intro x hxT hxR
      have := hR hxR
      simp only [U, Finset.mem_sdiff, Finset.mem_univ, true_and] at this
      exact this hxT
    have hsdiff : Finset.univ \ (T ∪ R) = U \ R := by
      ext x
      simp [U]
    unfold prodWeight
    rw [Finset.prod_union hdisj, hsdiff, mul_assoc]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_prod_compl U p, mul_one]

private lemma sum_prodWeight_ite_subset {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (T : Finset ι) :
    ∑ S : Finset ι, prodWeight p S * (if T ⊆ S then (1 : ℝ) else 0) = ∏ i ∈ T, p i := by
  rw [← sum_prodWeight_subset p T]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun S _ => ?_)
  split_ifs <;> ring

private lemma sum_prodWeight_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (i : ι) :
    ∑ S : Finset ι, prodWeight p S * (if i ∈ S then (1 : ℝ) else 0) = p i := by
  have h := sum_prodWeight_ite_subset p {i}
  simpa [Finset.singleton_subset_iff] using h

private lemma sum_prodWeight_pair {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) {i j : ι} (hij : i ≠ j) :
    ∑ S : Finset ι, prodWeight p S * (if i ∈ S ∧ j ∈ S then (1 : ℝ) else 0) = p i * p j := by
  have h := sum_prodWeight_ite_subset p {i, j}
  have hprod : ∏ x ∈ ({i, j} : Finset ι), p x = p i * p j := Finset.prod_pair hij
  rw [hprod] at h
  rw [← h]
  refine Finset.sum_congr rfl (fun S _ => ?_)
  have hiff : ({i, j} : Finset ι) ⊆ S ↔ i ∈ S ∧ j ∈ S := by
    simp [Finset.insert_subset_iff]
  simp [hiff]

private lemma sum_prodWeight_card_inter {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (A : Finset ι) :
    ∑ S : Finset ι, prodWeight p S * ((A ∩ S).card : ℝ) = ∑ i ∈ A, p i := by
  have hcard : ∀ S : Finset ι, ((A ∩ S).card : ℝ) = ∑ i ∈ A, (if i ∈ S then (1 : ℝ) else 0) := by
    intro S
    rw [Finset.inter_comm, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    rw [← Finset.sum_filter]
    have : A.filter (fun i => i ∈ S) = S ∩ A := by
      ext x; simp [and_comm]
    rw [this]
  simp_rw [hcard, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ => sum_prodWeight_mem p i)

private lemma sum_prodWeight_card_inter_sq_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (A : Finset ι) :
    ∑ S : Finset ι, prodWeight p S * (((A ∩ S).card : ℝ) ^ 2) ≤
      (∑ i ∈ A, p i) ^ 2 + ∑ i ∈ A, p i := by
  have hcard : ∀ S : Finset ι, ((A ∩ S).card : ℝ) = ∑ i ∈ A, (if i ∈ S then (1 : ℝ) else 0) := by
    intro S
    rw [Finset.inter_comm, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    rw [← Finset.sum_filter]
    have : A.filter (fun i => i ∈ S) = S ∩ A := by
      ext x; simp [and_comm]
    rw [this]
  have hsq : ∀ S : Finset ι, (((A ∩ S).card : ℝ) ^ 2) =
      ∑ i ∈ A, ∑ j ∈ A, (if i ∈ S ∧ j ∈ S then (1 : ℝ) else 0) := by
    intro S
    rw [hcard S, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj]
  simp_rw [hsq, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∑ i ∈ A, ∑ S : Finset ι, ∑ j ∈ A,
        prodWeight p S * (if i ∈ S ∧ j ∈ S then (1 : ℝ) else 0) =
      ∑ i ∈ A, ∑ j ∈ A, (if i = j then p i else p i * p j) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    by_cases hij : i = j
    · subst hij
      simpa using sum_prodWeight_mem p i
    · simp only [hij, ↓reduceIte]
      exact sum_prodWeight_pair p hij
  rw [hinner]
  have hsplit : ∑ i ∈ A, ∑ j ∈ A, (if i = j then p i else p i * p j) ≤
      ∑ i ∈ A, (p i + ∑ j ∈ A, p i * p j) := by
    refine Finset.sum_le_sum (fun i hi => ?_)
    have h1 : ∑ j ∈ A, (if i = j then p i else p i * p j) =
        p i + ∑ j ∈ A.erase i, p i * p j := by
      rw [← Finset.add_sum_erase _ _ hi]
      simp only [↓reduceIte]
      congr 1
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      simp [hne]
    rw [h1]
    have h2 : ∑ j ∈ A.erase i, p i * p j ≤ ∑ j ∈ A, p i * p j := by
      rw [← Finset.add_sum_erase _ _ hi]
      have : 0 ≤ p i * p i := mul_nonneg (hp0 i) (hp0 i)
      linarith
    linarith
  calc
    ∑ i ∈ A, ∑ j ∈ A, (if i = j then p i else p i * p j)
      ≤ ∑ i ∈ A, (p i + ∑ j ∈ A, p i * p j) := hsplit
    _ = (∑ i ∈ A, p i) + ∑ i ∈ A, ∑ j ∈ A, p i * p j := Finset.sum_add_distrib
    _ = (∑ i ∈ A, p i) + (∑ i ∈ A, p i) ^ 2 := by
      congr 1
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum]
    _ = (∑ i ∈ A, p i) ^ 2 + ∑ i ∈ A, p i := add_comm _ _

private lemma sum_prodWeight_trunc_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    {M : ℝ} (hM : 0 < M) {X : Finset ι → ℝ} (_hX : ∀ S, 0 ≤ X S) :
    ∑ S : Finset ι, prodWeight p S * (if M < X S then X S else 0) ≤
      (∑ S : Finset ι, prodWeight p S * (X S) ^ 2) / M := by
  rw [Finset.sum_div]
  refine Finset.sum_le_sum (fun S _ => ?_)
  have hw : 0 ≤ prodWeight p S := prodWeight_nonneg hp0 hp1 S
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hw
  split_ifs with h
  · rw [le_div_iff₀ hM, sq]
    nlinarith [_hX S]
  · positivity

private lemma exists_of_sum_prodWeight_gt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    {f : Finset ι → ℝ} {a : ℝ} (h : a < ∑ S : Finset ι, prodWeight p S * f S) :
    ∃ S : Finset ι, a < f S := by
  by_contra hall
  push Not at hall
  have hle : ∑ S : Finset ι, prodWeight p S * f S ≤ a := by
    calc
      ∑ S : Finset ι, prodWeight p S * f S
        ≤ ∑ S : Finset ι, prodWeight p S * a :=
          Finset.sum_le_sum (fun S _ => mul_le_mul_of_nonneg_left (hall S) (prodWeight_nonneg hp0 hp1 S))
      _ = (∑ S : Finset ι, prodWeight p S) * a := (Finset.sum_mul ..).symm
      _ = a := by rw [sum_prodWeight p, one_mul]
  linarith

private lemma exists_of_sum_prodWeight_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    {f : Finset ι → ℝ} {a : ℝ} (h : a ≤ ∑ S : Finset ι, prodWeight p S * f S) :
    ∃ S : Finset ι, a ≤ f S := by
  by_contra hall
  push Not at hall
  have hlt : ∑ S : Finset ι, prodWeight p S * f S < a := by
    have hsum1 : ∑ S : Finset ι, prodWeight p S = 1 := sum_prodWeight p
    have hex : ∃ S : Finset ι, 0 < prodWeight p S := by
      by_contra h0
      push Not at h0
      have hz : ∑ S : Finset ι, prodWeight p S ≤ 0 :=
        Finset.sum_nonpos (fun S _ => h0 S)
      linarith
    obtain ⟨S₀, hS₀⟩ := hex
    have hstrict : ∑ S : Finset ι, prodWeight p S * f S < ∑ S : Finset ι, prodWeight p S * a :=
      Finset.sum_lt_sum
        (fun S _ => mul_le_mul_of_nonneg_left (hall S).le (prodWeight_nonneg hp0 hp1 S))
        ⟨S₀, Finset.mem_univ _, mul_lt_mul_of_pos_left (hall S₀) hS₀⟩
    rwa [← Finset.sum_mul, hsum1, one_mul] at hstrict
  linarith

/-! ### Section 2: Graph, Subgraph, and Bipartite Helpers -/

private def toSubgraph {n : ℕ} {G : SimpleGraph (Fin n)} (H' : SimpleGraph (Fin n))
    (hle : H' ≤ G) (S : Finset (Fin n)) : G.Subgraph where
  verts := (S : Set (Fin n))
  Adj u v := u ∈ S ∧ v ∈ S ∧ H'.Adj u v
  adj_sub h := hle h.2.2
  edge_vert h := h.1
  symm := ⟨fun _ _ h => ⟨h.2.1, h.1, H'.adj_symm h.2.2⟩⟩

private lemma toSubgraph_verts_ncard {n : ℕ} {G : SimpleGraph (Fin n)}
    (H' : SimpleGraph (Fin n)) (hle : H' ≤ G) (S : Finset (Fin n)) :
    (toSubgraph H' hle S).verts.ncard = S.card := by
  simp [toSubgraph, Set.ncard_coe_finset]

open scoped Classical in
private lemma toSubgraph_coe_degree {n : ℕ} {G : SimpleGraph (Fin n)}
    (H' : SimpleGraph (Fin n)) (hle : H' ≤ G) (S : Finset (Fin n))
    (v : (toSubgraph H' hle S).verts)
    {inst : Fintype ((toSubgraph H' hle S).coe.neighborSet v)} :
    @SimpleGraph.degree _ (toSubgraph H' hle S).coe v inst = (S.filter (H'.Adj v.1)).card := by
  have hvS : v.1 ∈ S := v.2
  rw [SimpleGraph.degree]
  refine Finset.card_nbij (fun w : (toSubgraph H' hle S).verts => w.1) ?_ ?_ ?_
  · intro w hw
    rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hw
    have hadj : v.1 ∈ S ∧ w.1 ∈ S ∧ H'.Adj v.1 w.1 := hw
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hadj.2.1, hadj.2.2⟩)
  · intro w₁ _ w₂ _ h
    exact Subtype.ext h
  · intro u hu
    simp only [Finset.mem_coe, Finset.mem_filter] at hu
    refine ⟨⟨u, hu.1⟩, ?_, rfl⟩
    rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset]
    exact ⟨hvS, hu.1, hu.2⟩

private lemma subgraph_coe_edgeSet_ncard {n : ℕ} {G : SimpleGraph (Fin n)}
    (H : G.Subgraph) :
    H.coe.edgeSet.ncard = H.edgeSet.ncard := by
  let f : Sym2 H.verts → Sym2 (Fin n) := Sym2.map Subtype.val
  have hinj : Function.Injective f := Sym2.map.injective Subtype.val_injective
  have himg : f '' H.coe.edgeSet = H.edgeSet := by
    ext e
    constructor
    · rintro ⟨e', he', rfl⟩
      induction e' using Sym2.ind with
      | _ u v =>
        simpa [f, SimpleGraph.mem_edgeSet, SimpleGraph.Subgraph.coe_adj] using he'
    · intro he
      induction e using Sym2.ind with
      | _ u v =>
        have huv : H.Adj u v := he
        refine ⟨s(⟨u, H.edge_vert huv⟩, ⟨v, H.edge_vert (H.adj_symm huv)⟩), ?_, rfl⟩
        simpa [SimpleGraph.mem_edgeSet, SimpleGraph.Subgraph.coe_adj] using huv
  rw [← himg, Set.ncard_image_of_injective _ hinj]

open scoped Classical in
private lemma subgraph_sum_degree_eq_twice_edges {n : ℕ} {G : SimpleGraph (Fin n)}
    (H : G.Subgraph) :
    ∑ v : H.verts, H.coe.degree v = 2 * H.edgeSet.ncard := by
  have h1 := H.coe.sum_degrees_eq_twice_card_edges
  have h2 : H.coe.edgeFinset.card = H.coe.edgeSet.ncard := by
    rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
  rw [h2, subgraph_coe_edgeSet_ncard] at h1
  convert h1

open scoped Classical in
private lemma toSubgraph_sum_degree_eq_twice_edges {n : ℕ} {G : SimpleGraph (Fin n)}
    (H' : SimpleGraph (Fin n)) (hle : H' ≤ G) (S : Finset (Fin n)) :
    ∑ v ∈ S, (S.filter (H'.Adj v)).card = 2 * (toSubgraph H' hle S).edgeSet.ncard := by
  rw [← subgraph_sum_degree_eq_twice_edges (toSubgraph H' hle S)]
  symm
  refine Finset.sum_nbij (fun v : (toSubgraph H' hle S).verts => v.1) ?_ ?_ ?_ ?_
  · intro v _
    exact v.2
  · intro v₁ _ v₂ _ h
    exact Subtype.ext h
  · intro u hu
    simp only [Finset.mem_coe] at hu
    exact ⟨⟨u, hu⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
  · intro v _
    exact toSubgraph_coe_degree H' hle S v

private lemma sum_filter_adj_erase {n : ℕ} (H' : SimpleGraph (Fin n)) [DecidableRel H'.Adj]
    (T : Finset (Fin n)) {v : Fin n} (hv : v ∈ T) :
    ∑ u ∈ T, (T.filter (H'.Adj u)).card =
      (∑ u ∈ T.erase v, ((T.erase v).filter (H'.Adj u)).card) +
        2 * (T.filter (H'.Adj v)).card := by
  rw [← Finset.add_sum_erase _ _ hv]
  have hdiff : ∀ u ∈ T.erase v,
      (T.filter (H'.Adj u)).card =
        ((T.erase v).filter (H'.Adj u)).card + (if H'.Adj u v then 1 else 0) := by
    intro u hu
    have hsplit : T.filter (H'.Adj u) =
        ((T.erase v).filter (H'.Adj u)) ∪ (if H'.Adj u v then {v} else ∅) := by
      ext w
      by_cases hwv : w = v
      · subst hwv
        by_cases hadj : H'.Adj u w <;> simp [hv, hadj]
      · by_cases hadj : H'.Adj u v <;> simp [hwv, hadj]
    rw [hsplit, Finset.card_union_of_disjoint]
    · split_ifs <;> simp
    · split_ifs <;> simp
  rw [Finset.sum_congr rfl hdiff, Finset.sum_add_distrib]
  have hcount : ∑ u ∈ T.erase v, (if H'.Adj u v then 1 else 0) =
      (T.filter (H'.Adj v)).card := by
    rw [← Finset.card_filter]
    congr 1
    ext u
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨_, huT⟩, hadj⟩
      exact ⟨huT, H'.adj_symm hadj⟩
    · rintro ⟨huT, hadj⟩
      exact ⟨⟨(H'.ne_of_adj hadj).symm, huT⟩, H'.adj_symm hadj⟩
  rw [hcount]
  omega

open scoped Classical in
/-- Core extraction: any graph with average degree ≥ d and max degree ≤ K * d contains a
    (4 * K)-balanced subgraph with minimum degree ≥ d / 4, at least d / 4 + 1 vertices,
    and at least (d / 8) * |V| edges. -/
private lemma exists_balanced_of_avgDeg_maxDeg {n : ℕ} {G : SimpleGraph (Fin n)}
    (H' : SimpleGraph (Fin n)) (hle : H' ≤ G) (S : Finset (Fin n))
    {d K : ℝ} (hd : 0 < d) (_hK : 0 ≤ K)
    (hS : S.Nonempty)
    (havg : d * (S.card : ℝ) ≤ ∑ v ∈ S, ((S.filter (H'.Adj v)).card : ℝ))
    (hmax : ∀ v ∈ S, ((S.filter (H'.Adj v)).card : ℝ) ≤ K * d) :
    ∃ H : G.Subgraph, IsBalanced H.coe (4 * K) ∧
      d / 4 + 1 ≤ (H.verts.ncard : ℝ) ∧
      (d / 8) * (H.verts.ncard : ℝ) ≤ (H.edgeSet.ncard : ℝ) := by
  let φ : Finset (Fin n) → ℝ := fun T =>
    (∑ v ∈ T, ((T.filter (H'.Adj v)).card : ℝ)) - (d / 2) * (T.card : ℝ)
  have hpow_ne : S.powerset.Nonempty := ⟨S, Finset.mem_powerset_self S⟩
  obtain ⟨T, hTmem, hTmax⟩ := Finset.exists_max_image S.powerset φ hpow_ne
  have hTS : T ⊆ S := Finset.mem_powerset.mp hTmem
  have hφS : 0 < φ S := by
    have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
    dsimp only [φ]
    nlinarith
  have hφT : 0 < φ T := lt_of_lt_of_le hφS (hTmax S (Finset.mem_powerset_self S))
  have hTne : T.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    subst h
    simp [φ] at hφT
  have hdeg_ge : ∀ v ∈ T, d / 4 ≤ ((T.filter (H'.Adj v)).card : ℝ) := by
    intro v hv
    have herase_mem : T.erase v ∈ S.powerset :=
      Finset.mem_powerset.mpr ((Finset.erase_subset v T).trans hTS)
    have hle_T := hTmax (T.erase v) herase_mem
    have hsum := sum_filter_adj_erase H' T hv
    have hsumR : (∑ u ∈ T, ((T.filter (H'.Adj u)).card : ℝ)) =
        (∑ u ∈ T.erase v, (((T.erase v).filter (H'.Adj u)).card : ℝ)) +
          2 * ((T.filter (H'.Adj v)).card : ℝ) := by
      exact_mod_cast hsum
    have hcardR : (T.card : ℝ) = ((T.erase v).card : ℝ) + 1 := by
      have := Finset.card_erase_add_one hv
      exact_mod_cast this.symm
    dsimp only [φ] at hle_T
    rw [hsumR, hcardR] at hle_T
    linarith
  have hdeg_le : ∀ v ∈ T, ((T.filter (H'.Adj v)).card : ℝ) ≤ K * d := by
    intro v hv
    have hsub : T.filter (H'.Adj v) ⊆ S.filter (H'.Adj v) :=
      Finset.filter_subset_filter _ hTS
    have hcard : ((T.filter (H'.Adj v)).card : ℝ) ≤ ((S.filter (H'.Adj v)).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub)
    exact hcard.trans (hmax v (hTS hv))
  let sub := toSubgraph H' hle T
  refine ⟨sub, ?_, ?_, ?_⟩
  · -- IsBalanced sub.coe (4 * K)
    unfold SimpleGraph.IsBalanced
    have hne_sub : Nonempty sub.verts := ⟨⟨hTne.choose, hTne.choose_spec⟩⟩
    obtain ⟨vmin, hvmin⟩ := sub.coe.exists_minimal_degree_vertex
    have hmin_ge : d / 4 ≤ (sub.coe.minDegree : ℝ) := by
      rw [hvmin]
      convert hdeg_ge vmin.1 vmin.2 using 2
      exact toSubgraph_coe_degree H' hle T vmin
    have hmax_le : (sub.coe.maxDegree : ℝ) ≤ K * d := by
      obtain ⟨vmax, hvmax⟩ := sub.coe.exists_maximal_degree_vertex
      rw [hvmax]
      convert hdeg_le vmax.1 vmax.2 using 2
      exact toSubgraph_coe_degree H' hle T vmax
    nlinarith
  · -- d / 4 + 1 ≤ sub.verts.ncard
    rw [toSubgraph_verts_ncard]
    obtain ⟨v, hv⟩ := hTne
    have hsub : T.filter (H'.Adj v) ⊆ T.erase v := by
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_erase] at hu ⊢
      exact ⟨(H'.ne_of_adj hu.2).symm, hu.1⟩
    have hle1 : (T.filter (H'.Adj v)).card + 1 ≤ T.card := by
      have := Finset.card_le_card hsub
      have hcard := Finset.card_erase_add_one hv
      omega
    have hle1R : ((T.filter (H'.Adj v)).card : ℝ) + 1 ≤ (T.card : ℝ) := by exact_mod_cast hle1
    linarith [hdeg_ge v hv]
  · -- (d / 8) * sub.verts.ncard ≤ sub.edgeSet.ncard
    rw [toSubgraph_verts_ncard]
    have htwice : (∑ v ∈ T, ((T.filter (H'.Adj v)).card : ℝ)) = 2 * (sub.edgeSet.ncard : ℝ) := by
      exact_mod_cast toSubgraph_sum_degree_eq_twice_edges H' hle T
    have hsum_ge : (d / 4) * (T.card : ℝ) ≤ ∑ v ∈ T, ((T.filter (H'.Adj v)).card : ℝ) := by
      calc
        (d / 4) * (T.card : ℝ) = ∑ _v ∈ T, (d / 4) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ v ∈ T, ((T.filter (H'.Adj v)).card : ℝ) := Finset.sum_le_sum (fun v hv => hdeg_ge v hv)
    linarith

/-! ### Section 3: Alon's Construction (`erdos_803.variants.alon`) -/

/-- Auxiliary: number of collisions bounds `d - |image g|`. -/
private lemma card_sub_card_image_le_collisions {α : Type*} [DecidableEq α] {d : ℕ}
    (g : Fin d → α) :
    d ≤ (Finset.univ.image g).card +
      ((Finset.univ ×ˢ Finset.univ).filter (fun p : Fin d × Fin d => p.1 < p.2 ∧ g p.1 = g p.2)).card := by
  have hfib : ∑ y ∈ Finset.univ.image g, (Finset.univ.filter (fun a : Fin d => g a = y)).card = d := by
    rw [← Finset.card_biUnion]
    · have hunion : (Finset.univ.image g).biUnion (fun y => Finset.univ.filter (fun a : Fin d => g a = y)) =
          Finset.univ := by
        ext a; simp
      rw [hunion, Finset.card_univ, Fintype.card_fin]
    · intro y₁ _ y₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro a ha1 ha2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha1 ha2
      exact hne (ha1.symm.trans ha2)
  have hcol : ∑ y ∈ Finset.univ.image g,
        ((Finset.univ.filter (fun a : Fin d => g a = y)).card - 1) ≤
      ((Finset.univ ×ˢ Finset.univ).filter (fun p : Fin d × Fin d => p.1 < p.2 ∧ g p.1 = g p.2)).card := by
    have hdisj : (Finset.univ.image g : Set α).PairwiseDisjoint (fun y =>
        (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin d × Fin d => p.1 < p.2 ∧ g p.1 = y ∧ g p.2 = y)) := by
      intro y₁ _ y₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp1 hp2
      exact hne (hp1.2.1.symm.trans hp2.2.1)
    have hsub : (Finset.univ.image g).biUnion (fun y =>
          (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin d × Fin d => p.1 < p.2 ∧ g p.1 = y ∧ g p.2 = y)) ⊆
        (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin d × Fin d => p.1 < p.2 ∧ g p.1 = g p.2) := by
      intro p hp
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and] at hp ⊢
      obtain ⟨y, _, hlt, h1, h2⟩ := hp
      exact ⟨hlt, h1.trans h2.symm⟩
    calc
      ∑ y ∈ Finset.univ.image g, ((Finset.univ.filter (fun a : Fin d => g a = y)).card - 1)
        ≤ ∑ y ∈ Finset.univ.image g,
            ((Finset.univ ×ˢ Finset.univ).filter (fun p : Fin d × Fin d => p.1 < p.2 ∧ g p.1 = y ∧ g p.2 = y)).card := by
          refine Finset.sum_le_sum (fun y hy => ?_)
          let F := Finset.univ.filter (fun a : Fin d => g a = y)
          by_cases hF : F.Nonempty
          · let m := F.min' hF
            have hm : m ∈ F := Finset.min'_mem F hF
            have hm_eq : g m = y := (Finset.mem_filter.mp hm).2
            have hle_card : (F.erase m).card ≤
                ((Finset.univ ×ˢ Finset.univ).filter (fun p : Fin d × Fin d =>
                  p.1 < p.2 ∧ g p.1 = y ∧ g p.2 = y)).card := by
              refine Finset.card_le_card_of_injOn (fun a => (m, a)) ?_ ?_
              · intro a ha
                simp only [Finset.mem_coe, Finset.mem_erase] at ha
                have hle_m : m ≤ a := Finset.min'_le F a ha.2
                have hlt_m : m < a := lt_of_le_of_ne hle_m ha.1.symm
                have ha_eq : g a = y := (Finset.mem_filter.mp ha.2).2
                simp [hlt_m, hm_eq, ha_eq]
              · intro a₁ _ a₂ _ heq
                exact (Prod.mk.inj heq).2
            have hcard_erase : (F.erase m).card = F.card - 1 := Finset.card_erase_of_mem hm
            change F.card - 1 ≤ _
            omega
          · rw [Finset.not_nonempty_iff_eq_empty] at hF
            simp [F, hF]
      _ = ((Finset.univ.image g).biUnion (fun y =>
            (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin d × Fin d => p.1 < p.2 ∧ g p.1 = y ∧ g p.2 = y))).card :=
          (Finset.card_biUnion hdisj).symm
      _ ≤ ((Finset.univ ×ˢ Finset.univ).filter (fun p : Fin d × Fin d => p.1 < p.2 ∧ g p.1 = g p.2)).card :=
          Finset.card_le_card hsub
  have hsum_sub : ∑ y ∈ Finset.univ.image g,
      (((Finset.univ.filter (fun a : Fin d => g a = y)).card - 1) + 1) = d := by
    calc
      ∑ y ∈ Finset.univ.image g, (((Finset.univ.filter (fun a : Fin d => g a = y)).card - 1) + 1)
        = ∑ y ∈ Finset.univ.image g, (Finset.univ.filter (fun a : Fin d => g a = y)).card := by
          refine Finset.sum_congr rfl (fun y hy => ?_)
          obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hy
          have hpos : 0 < (Finset.univ.filter (fun b : Fin d => g b = g a)).card :=
            Finset.card_pos.mpr ⟨a, by simp⟩
          omega
      _ = d := hfib
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hsum_sub
  omega

/-- Pi-space counting for a single collision `ω tr₁ = ω tr₂`. -/
private lemma card_filter_eq_mul_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ x, Fintype (α x)] [∀ x, DecidableEq (α x)]
    {x₁ x₂ : ι} (hne : x₁ ≠ x₂) (heq_type : α x₁ = α x₂) :
    (Finset.univ.filter (fun f : ∀ x, α x => cast heq_type (f x₁) = f x₂)).card * Fintype.card (α x₂) =
      Fintype.card (∀ x, α x) := by
  classical
  let S := Finset.univ.filter (fun f : ∀ x, α x => cast heq_type (f x₁) = f x₂)
  change S.card * Fintype.card (α x₂) = Fintype.card (∀ x, α x)
  rw [← Fintype.card_coe S, ← Fintype.card_prod]
  refine Fintype.card_congr ?_
  refine
    { toFun := fun p => Function.update p.1.1 x₂ p.2
      invFun := fun f =>
        (⟨Function.update f x₂ (cast heq_type (f x₁)), by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [Function.update_of_ne hne, Function.update_self]⟩, f x₂)
      left_inv := by
        rintro ⟨⟨f, hf⟩, y⟩
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hf
        apply Prod.ext
        · apply Subtype.ext
          ext x
          dsimp only
          by_cases hx : x = x₂
          · subst hx
            rw [Function.update_self, Function.update_of_ne hne, hf]
          · rw [Function.update_of_ne hx, Function.update_of_ne hx]
        · exact Function.update_self x₂ y f
      right_inv := by
        intro f
        ext x
        dsimp only
        by_cases hx : x = x₂
        · subst hx
          exact Function.update_self x _ _
        · rw [Function.update_of_ne hx, Function.update_of_ne hx] }

/-- Pi-space counting for a set `T` of coordinates landing in prescribed subsets `X x`. -/
private lemma card_filter_forall_mem_mul_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ x, Fintype (α x)] [∀ x, DecidableEq (α x)]
    (X : ∀ x, Finset (α x)) (T : Finset ι) :
    (Finset.univ.filter (fun f : ∀ x, α x => ∀ x ∈ T, f x ∈ X x)).card *
        (∏ x ∈ T, Fintype.card (α x)) =
      Fintype.card (∀ x, α x) * (∏ x ∈ T, (X x).card) := by
  classical
  induction T using Finset.induction with
  | empty =>
    simp
  | @insert x₀ T' hx₀ ih =>
    rw [Finset.prod_insert hx₀, Finset.prod_insert hx₀]
    let S₁ := Finset.univ.filter (fun f : ∀ x, α x => ∀ x ∈ insert x₀ T', f x ∈ X x)
    let S₂ := Finset.univ.filter (fun f : ∀ x, α x => ∀ x ∈ T', f x ∈ X x)
    have hstep : S₁.card * Fintype.card (α x₀) = S₂.card * (X x₀).card := by
      rw [← Fintype.card_coe S₁, ← Fintype.card_coe S₂, ← Fintype.card_coe (X x₀),
          ← Fintype.card_prod, ← Fintype.card_prod]
      refine Fintype.card_congr ?_
      refine
        { toFun := fun p =>
            (⟨Function.update p.1.1 x₀ p.2, by
              have hp := (Finset.mem_filter.mp p.1.2).2
              simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and]
              intro x hx
              have hne : x ≠ x₀ := fun h => hx₀ (h ▸ hx)
              rw [Function.update_of_ne hne]
              exact hp x (Finset.mem_insert_of_mem hx)⟩,
             ⟨p.1.1 x₀, (Finset.mem_filter.mp p.1.2).2 x₀ (Finset.mem_insert_self x₀ T')⟩)
          invFun := fun q =>
            (⟨Function.update q.1.1 x₀ q.2.1, by
              have hq := (Finset.mem_filter.mp q.1.2).2
              simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and]
              intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hx'
              · rw [Function.update_self]; exact q.2.2
              · have hne : x ≠ x₀ := fun h => hx₀ (h ▸ hx')
                rw [Function.update_of_ne hne]
                exact hq x hx'⟩,
             q.1.1 x₀)
          left_inv := by
            rintro ⟨⟨f, hf⟩, y⟩
            apply Prod.ext
            · apply Subtype.ext
              ext x
              dsimp only
              by_cases hx : x = x₀
              · subst hx; exact Function.update_self x _ _
              · rw [Function.update_of_ne hx, Function.update_of_ne hx]
            · exact Function.update_self x₀ y f
          right_inv := by
            rintro ⟨⟨f, hf⟩, ⟨y, hy⟩⟩
            apply Prod.ext
            · apply Subtype.ext
              ext x
              dsimp only
              by_cases hx : x = x₀
              · subst hx; exact Function.update_self x _ _
              · rw [Function.update_of_ne hx, Function.update_of_ne hx]
            · apply Subtype.ext
              exact Function.update_self x₀ y f }
    calc
      S₁.card * (Fintype.card (α x₀) * ∏ x ∈ T', Fintype.card (α x))
        = (S₁.card * Fintype.card (α x₀)) * ∏ x ∈ T', Fintype.card (α x) := by ring
      _ = (S₂.card * (X x₀).card) * ∏ x ∈ T', Fintype.card (α x) := by rw [hstep]
      _ = (S₂.card * ∏ x ∈ T', Fintype.card (α x)) * (X x₀).card := by ring
      _ = (Fintype.card (∀ x, α x) * ∏ x ∈ T', (X x).card) * (X x₀).card := by rw [ih]
      _ = Fintype.card (∀ x, α x) * ((X x₀).card * ∏ x ∈ T', (X x).card) := by ring

/-- Concrete layered partition of `Fin n` into `t` layers of sizes `s i` plus base `V₀`. -/
private def layerOff {t : ℕ} (s : Fin t → ℕ) (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin t => j.1 < k), s j

private lemma layerOff_mono {t : ℕ} (s : Fin t → ℕ) {a b : ℕ} (hab : a ≤ b) :
    layerOff s a ≤ layerOff s b := by
  apply Finset.sum_le_sum_of_subset
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact lt_of_lt_of_le hj hab

private lemma layerOff_succ {t : ℕ} (s : Fin t → ℕ) (i : Fin t) :
    layerOff s (i.1 + 1) = layerOff s i.1 + s i := by
  unfold layerOff
  have hset : Finset.univ.filter (fun j : Fin t => j.1 < i.1 + 1) =
      insert i (Finset.univ.filter (fun j : Fin t => j.1 < i.1)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | heq
      · exact Or.inr hlt
      · exact Or.inl (Fin.ext heq)
    · rintro (rfl | hlt) <;> omega
  have hnotmem : i ∉ Finset.univ.filter (fun j : Fin t => j.1 < i.1) := by simp
  rw [hset, Finset.sum_insert hnotmem, add_comm]

private lemma layerOff_top {t : ℕ} (s : Fin t → ℕ) :
    layerOff s t = ∑ j : Fin t, s j := by
  unfold layerOff
  congr 1
  ext j
  simp

private def layerSet {n t : ℕ} (s : Fin t → ℕ) (i : Fin t) : Finset (Fin n) :=
  Finset.univ.filter (fun v : Fin n => layerOff s i.1 ≤ v.1 ∧ v.1 < layerOff s i.1 + s i)

private def baseSet {n t : ℕ} (s : Fin t → ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun v : Fin n => layerOff s t ≤ v.1)

private lemma layerSet_disjoint {n t : ℕ} (s : Fin t → ℕ) {i j : Fin t} (hij : i ≠ j) :
    Disjoint (layerSet (n := n) s i) (layerSet (n := n) s j) := by
  rw [Finset.disjoint_left]
  intro v hvi hvj
  simp only [layerSet, Finset.mem_filter, Finset.mem_univ, true_and] at hvi hvj
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · have h1 : layerOff s i.1 + s i ≤ layerOff s j.1 := by
      rw [← layerOff_succ s i]
      exact layerOff_mono s hlt
    omega
  · have h1 : layerOff s j.1 + s j ≤ layerOff s i.1 := by
      rw [← layerOff_succ s j]
      exact layerOff_mono s hgt
    omega

private lemma baseSet_disjoint_layerSet {n t : ℕ} (s : Fin t → ℕ) (i : Fin t) :
    Disjoint (baseSet (n := n) s) (layerSet (n := n) s i) := by
  rw [Finset.disjoint_left]
  intro v hv0 hvi
  simp only [baseSet, layerSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv0 hvi
  have h1 : layerOff s i.1 + s i ≤ layerOff s t := by
    rw [← layerOff_succ s i]
    exact layerOff_mono s i.2
  omega

private lemma layerSet_card {n t : ℕ} (s : Fin t → ℕ) (hsum : ∑ j : Fin t, s j ≤ n) (i : Fin t) :
    (layerSet (n := n) s i).card = s i := by
  have hbound : layerOff s i.1 + s i ≤ n := by
    calc
      layerOff s i.1 + s i = layerOff s (i.1 + 1) := (layerOff_succ s i).symm
      _ ≤ layerOff s t := layerOff_mono s i.2
      _ = ∑ j : Fin t, s j := layerOff_top s
      _ ≤ n := hsum
  symm
  rw [← Finset.card_fin (s i)]
  refine Finset.card_nbij (fun a : Fin (s i) => (⟨layerOff s i.1 + a.1, by omega⟩ : Fin n)) ?_ ?_ ?_
  · intro a _
    simp only [Finset.mem_coe, layerSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left a.2 _⟩
  · intro a₁ _ a₂ _ heq
    have hval : layerOff s i.1 + a₁.1 = layerOff s i.1 + a₂.1 := congrArg Fin.val heq
    exact Fin.ext (by omega)
  · intro v hv
    simp only [Finset.mem_coe, layerSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    refine ⟨⟨v.1 - layerOff s i.1, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
    apply Fin.ext
    dsimp only
    omega

private lemma baseSet_card {n t : ℕ} (s : Fin t → ℕ) (hsum : ∑ j : Fin t, s j ≤ n) :
    (baseSet (n := n) s).card = n - ∑ j : Fin t, s j := by
  rw [← layerOff_top s]
  symm
  rw [← Finset.card_fin (n - layerOff s t)]
  refine Finset.card_nbij (fun a : Fin (n - layerOff s t) =>
      (⟨layerOff s t + a.1, by have := layerOff_top s; omega⟩ : Fin n)) ?_ ?_ ?_
  · intro a _
    simp only [Finset.mem_coe, baseSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Nat.le_add_right _ _
  · intro a₁ _ a₂ _ heq
    have hval : layerOff s t + a₁.1 = layerOff s t + a₂.1 := congrArg Fin.val heq
    exact Fin.ext (by omega)
  · intro v hv
    simp only [Finset.mem_coe, baseSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    refine ⟨⟨v.1 - layerOff s t, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
    apply Fin.ext
    dsimp only
    omega

/-- Coordinate index `(u, i, a)` for the random `d`-out layered graph. -/
private abbrev LayerIdx {n t : ℕ} (s : Fin t → ℕ) (d : ℕ) :=
  {v : Fin n // v ∈ baseSet (n := n) s} × Fin t × Fin d

/-- Target vertex type at coordinate `(u, i, a)`: a vertex in `layerSet s i`. -/
private abbrev LayerTarget {n t : ℕ} (s : Fin t → ℕ) (d : ℕ) (tr : LayerIdx (n := n) s d) :=
  {v : Fin n // v ∈ layerSet (n := n) s tr.2.1}

/-- Finite sample space for the random `d`-out layered graph. -/
private abbrev LayerOmega {n t : ℕ} (s : Fin t → ℕ) (d : ℕ) :=
  ∀ tr : LayerIdx (n := n) s d, LayerTarget (n := n) s d tr

/-- Graph induced by a realization `ω : LayerOmega s d`. -/
private def layeredGraph {n t d : ℕ} (s : Fin t → ℕ)
    (ω : LayerOmega (n := n) s d) : SimpleGraph (Fin n) where
  Adj u v :=
    (∃ (hu : u ∈ baseSet (n := n) s) (i : Fin t) (a : Fin d), (ω (⟨u, hu⟩, i, a)).1 = v) ∨
    (∃ (hv : v ∈ baseSet (n := n) s) (i : Fin t) (a : Fin d), (ω (⟨v, hv⟩, i, a)).1 = u)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨hu, i, a, heq⟩ | ⟨hu, i, a, heq⟩
    · have hmem : u ∈ layerSet (n := n) s i := heq ▸ (ω (⟨u, hu⟩, i, a)).2
      exact Finset.disjoint_left.mp (baseSet_disjoint_layerSet s i) hu hmem
    · have hmem : u ∈ layerSet (n := n) s i := heq ▸ (ω (⟨u, hu⟩, i, a)).2
      exact Finset.disjoint_left.mp (baseSet_disjoint_layerSet s i) hu hmem⟩

private lemma layeredGraph_adj_base_layer {n t d : ℕ} (s : Fin t → ℕ)
    (ω : LayerOmega (n := n) s d) {u : Fin n} (hu : u ∈ baseSet (n := n) s)
    {i : Fin t} {v : Fin n} (hv : v ∈ layerSet (n := n) s i) :
    (layeredGraph s ω).Adj u v ↔ ∃ a : Fin d, (ω (⟨u, hu⟩, i, a)).1 = v := by
  constructor
  · rintro (⟨hu', j, a, heq⟩ | ⟨hv0, _, _, _⟩)
    · have hvj : v ∈ layerSet (n := n) s j := heq ▸ (ω (⟨u, hu'⟩, j, a)).2
      have hij : j = i := by
        by_contra hne
        exact Finset.disjoint_left.mp (layerSet_disjoint s hne) hvj hv
      subst hij
      exact ⟨a, heq⟩
    · exact False.elim (Finset.disjoint_left.mp (baseSet_disjoint_layerSet s i) hv0 hv)
  · rintro ⟨a, heq⟩
    exact Or.inl ⟨hu, i, a, heq⟩

private lemma layeredGraph_adj_dichotomy {n t d : ℕ} (s : Fin t → ℕ)
    (ω : LayerOmega (n := n) s d) {u v : Fin n} (h : (layeredGraph s ω).Adj u v) :
    (u ∈ baseSet (n := n) s ∧ ∃ i : Fin t, v ∈ layerSet (n := n) s i) ∨
    (v ∈ baseSet (n := n) s ∧ ∃ i : Fin t, u ∈ layerSet (n := n) s i) := by
  rcases h with ⟨hu, i, a, rfl⟩ | ⟨hv, i, a, rfl⟩
  · exact Or.inl ⟨hu, i, (ω (⟨u, hu⟩, i, a)).2⟩
  · exact Or.inr ⟨hv, i, (ω (⟨v, hv⟩, i, a)).2⟩

open scoped Classical in
private lemma layeredGraph_edgeSet_ncard {n t d : ℕ} (s : Fin t → ℕ)
    (ω : LayerOmega (n := n) s d) :
    (layeredGraph s ω).edgeSet.ncard =
      ∑ u : {v : Fin n // v ∈ baseSet (n := n) s},
        ∑ i : Fin t, (Finset.univ.image (fun a : Fin d => (ω (u, i, a)).1)).card := by
  let G := layeredGraph s ω
  have hcard_eq : G.edgeSet.ncard =
      ((baseSet (n := n) s ×ˢ Finset.univ).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card := by
    have hfin : G.edgeFinset.card = G.edgeSet.ncard := by
      rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
    rw [← hfin]
    symm
    refine Finset.card_nbij (fun p : Fin n × Fin n => s(p.1, p.2)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        and_true] at hp
      exact Finset.mem_coe.mpr (SimpleGraph.mem_edgeFinset.mpr hp.2)
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        and_true] at hp₁ hp₂
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · rcases layeredGraph_adj_dichotomy s ω hp₁.2 with ⟨_, i, hv⟩ | ⟨_, i, hu⟩
        · exact False.elim (Finset.disjoint_left.mp (baseSet_disjoint_layerSet s i) (h2 ▸ hp₂.1) hv)
        · exact False.elim (Finset.disjoint_left.mp (baseSet_disjoint_layerSet s i) hp₁.1 hu)
    · intro e he
      rw [Finset.mem_coe, SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ u v =>
        have huv : G.Adj u v := he
        rcases layeredGraph_adj_dichotomy s ω huv with ⟨hu, _⟩ | ⟨hv, _⟩
        · exact ⟨(u, v), by simp [hu, huv], rfl⟩
        · exact ⟨(v, u), by simp [hv, G.adj_symm huv], Sym2.eq_swap⟩
  rw [hcard_eq]
  have hsum_base :
      ((baseSet (n := n) s ×ˢ Finset.univ).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card =
      ∑ u : {v : Fin n // v ∈ baseSet (n := n) s},
        (Finset.univ.filter (fun v : Fin n => G.Adj u.1 v)).card := by
    rw [Finset.card_filter, Finset.sum_product]
    have h1 : ∑ x ∈ baseSet (n := n) s, ∑ y : Fin n, (if G.Adj x y then 1 else 0) =
        ∑ x ∈ baseSet (n := n) s, (Finset.univ.filter (fun v : Fin n => G.Adj x v)).card := by
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.card_filter]
    rw [h1]
    symm
    refine Finset.sum_nbij (fun u : {v : Fin n // v ∈ baseSet (n := n) s} => u.1) ?_ ?_ ?_ ?_
    · intro u _; exact u.2
    · intro u₁ _ u₂ _ h; exact Subtype.ext h
    · intro x hx
      simp only [Finset.mem_coe] at hx
      exact ⟨⟨x, hx⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
    · intro u _; rfl
  rw [hsum_base]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  have hunion : Finset.univ.filter (fun v : Fin n => G.Adj u.1 v) =
      Finset.univ.biUnion (fun i : Fin t => Finset.univ.image (fun a : Fin d => (ω (u, i, a)).1)) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · intro h
      rcases layeredGraph_adj_dichotomy s ω h with ⟨_, i, hvi⟩ | ⟨_, i, hui⟩
      · obtain ⟨a, ha⟩ := (layeredGraph_adj_base_layer s ω u.2 hvi).mp h
        exact ⟨i, a, ha⟩
      · exact False.elim (Finset.disjoint_left.mp (baseSet_disjoint_layerSet s i) u.2 hui)
    · rintro ⟨i, a, rfl⟩
      exact (layeredGraph_adj_base_layer s ω u.2 (ω (u, i, a)).2).mpr ⟨a, rfl⟩
  rw [hunion, Finset.card_biUnion]
  intro i₁ _ i₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro v hv1 hv2
  simp only [Finset.mem_image, Finset.mem_univ, true_and] at hv1 hv2
  obtain ⟨a₁, rfl⟩ := hv1
  obtain ⟨a₂, heq⟩ := hv2
  have hm1 := (ω (u, i₁, a₁)).2
  have hm2 : (ω (u, i₁, a₁)).1 ∈ layerSet (n := n) s i₂ := heq ▸ (ω (u, i₂, a₂)).2
  exact Finset.disjoint_left.mp (layerSet_disjoint s hne) hm1 hm2

/-- Number of collisions in a realization `ω : LayerOmega s d`. -/
private def layerCollisions {n t d : ℕ} (s : Fin t → ℕ) (ω : LayerOmega (n := n) s d) : ℕ :=
  ∑ u : {v : Fin n // v ∈ baseSet (n := n) s},
    ∑ i : Fin t,
      ((Finset.univ ×ˢ Finset.univ).filter (fun p : Fin d × Fin d =>
        p.1 < p.2 ∧ (ω (u, i, p.1)).1 = (ω (u, i, p.2)).1)).card

open scoped Classical in
private lemma layeredGraph_edges_add_collisions {n t d : ℕ} (s : Fin t → ℕ)
    (ω : LayerOmega (n := n) s d) :
    (baseSet (n := n) s).card * t * d ≤
      (layeredGraph s ω).edgeSet.ncard + layerCollisions s ω := by
  rw [layeredGraph_edgeSet_ncard s ω, layerCollisions, ← Finset.sum_add_distrib]
  have h1 : ∀ u : {v : Fin n // v ∈ baseSet (n := n) s},
      t * d ≤
        (∑ i : Fin t, (Finset.univ.image (fun a : Fin d => (ω (u, i, a)).1)).card) +
        (∑ i : Fin t, ((Finset.univ ×ˢ Finset.univ).filter (fun p : Fin d × Fin d =>
          p.1 < p.2 ∧ (ω (u, i, p.1)).1 = (ω (u, i, p.2)).1)).card) := by
    intro u
    rw [← Finset.sum_add_distrib]
    calc
      t * d = ∑ _i : Fin t, d := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum (fun i _ => card_sub_card_image_le_collisions (fun a => (ω (u, i, a)).1))
  calc
    (baseSet (n := n) s).card * t * d
      = ∑ _u : {v : Fin n // v ∈ baseSet (n := n) s}, (t * d) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul, mul_assoc]
    _ ≤ _ := Finset.sum_le_sum (fun u _ => h1 u)

open scoped Classical in
/-- Sum of `layerCollisions` over the entire sample space `LayerOmega s d`. -/
private lemma sum_layerCollisions_le {n t d : ℕ} (s : Fin t → ℕ)
    (hsum : ∑ j : Fin t, s j ≤ n) {smin : ℕ} (hsmin : 0 < smin)
    (hs_ge : ∀ i : Fin t, smin ≤ s i) :
    (∑ ω : LayerOmega (n := n) s d, (layerCollisions s ω : ℝ)) ≤
      (Fintype.card (LayerOmega (n := n) s d) : ℝ) *
        (((baseSet (n := n) s).card : ℝ) * (t : ℝ) * (d : ℝ) ^ 2 / (smin : ℝ)) := by
  have hsmin_pos : (0 : ℝ) < (smin : ℝ) := Nat.cast_pos.mpr hsmin
  have hrewrite :
      (∑ ω : LayerOmega (n := n) s d, (layerCollisions s ω : ℝ)) =
      ∑ u : {v : Fin n // v ∈ baseSet (n := n) s},
        ∑ i : Fin t,
          ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin d × Fin d => p.1 < p.2),
            ((Finset.univ.filter (fun ω : LayerOmega (n := n) s d =>
              (ω (u, i, p.1)).1 = (ω (u, i, p.2)).1)).card : ℝ) := by
    simp_rw [layerCollisions, Nat.cast_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hcard : ∀ ω : LayerOmega (n := n) s d,
        (((Finset.univ ×ˢ Finset.univ).filter (fun p : Fin d × Fin d =>
          p.1 < p.2 ∧ (ω (u, i, p.1)).1 = (ω (u, i, p.2)).1)).card : ℝ) =
        ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin d × Fin d => p.1 < p.2),
          (if (ω (u, i, p.1)).1 = (ω (u, i, p.2)).1 then (1 : ℝ) else 0) := by
      intro ω
      rw [← Finset.sum_filter]
      have : ((Finset.univ ×ˢ Finset.univ).filter (fun p : Fin d × Fin d => p.1 < p.2)).filter
          (fun p => (ω (u, i, p.1)).1 = (ω (u, i, p.2)).1) =
        (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin d × Fin d =>
          p.1 < p.2 ∧ (ω (u, i, p.1)).1 = (ω (u, i, p.2)).1) := by
        ext p; simp
      rw [this, Finset.sum_const, nsmul_eq_mul, mul_one]
    simp_rw [hcard]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [Finset.card_filter, Nat.cast_sum]
    simp
  rw [hrewrite]
  have hterm : ∀ (u : {v : Fin n // v ∈ baseSet (n := n) s}) (i : Fin t) (p : Fin d × Fin d),
      p.1 < p.2 →
      ((Finset.univ.filter (fun ω : LayerOmega (n := n) s d =>
        (ω (u, i, p.1)).1 = (ω (u, i, p.2)).1)).card : ℝ) ≤
      (Fintype.card (LayerOmega (n := n) s d) : ℝ) / (smin : ℝ) := by
    intro u i p hlt
    have hne : ((u, i, p.1) : LayerIdx (n := n) s d) ≠ (u, i, p.2) := by
      intro heq
      have := congrArg (fun x : LayerIdx (n := n) s d => x.2.2) heq
      exact ne_of_lt hlt this
    have hmul := card_filter_eq_mul_card (α := LayerTarget (n := n) s d) hne rfl
    have hcard_t : Fintype.card (LayerTarget (n := n) s d (u, i, p.2)) = s i := by
      change Fintype.card {v : Fin n // v ∈ layerSet (n := n) s i} = s i
      rw [Fintype.card_coe, layerSet_card s hsum i]
    rw [hcard_t] at hmul
    have hfilt_eq : Finset.univ.filter (fun ω : LayerOmega (n := n) s d =>
        (ω (u, i, p.1)).1 = (ω (u, i, p.2)).1) =
      Finset.univ.filter (fun ω : LayerOmega (n := n) s d =>
        cast rfl (ω (u, i, p.1)) = ω (u, i, p.2)) := by
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, cast_eq, Subtype.ext_iff]
    rw [hfilt_eq]
    have hmulR : ((Finset.univ.filter (fun ω : LayerOmega (n := n) s d =>
        cast rfl (ω (u, i, p.1)) = ω (u, i, p.2))).card : ℝ) * (s i : ℝ) =
      (Fintype.card (LayerOmega (n := n) s d) : ℝ) := by exact_mod_cast hmul
    have hsi_ge : (smin : ℝ) ≤ (s i : ℝ) := by exact_mod_cast hs_ge i
    rw [le_div_iff₀ hsmin_pos]
    calc
      ((Finset.univ.filter (fun ω : LayerOmega (n := n) s d =>
          cast rfl (ω (u, i, p.1)) = ω (u, i, p.2))).card : ℝ) * (smin : ℝ)
        ≤ ((Finset.univ.filter (fun ω : LayerOmega (n := n) s d =>
            cast rfl (ω (u, i, p.1)) = ω (u, i, p.2))).card : ℝ) * (s i : ℝ) := by
          gcongr
      _ = (Fintype.card (LayerOmega (n := n) s d) : ℝ) := hmulR
  have hpairs : (((Finset.univ ×ˢ Finset.univ).filter (fun p : Fin d × Fin d => p.1 < p.2)).card : ℝ) ≤
      (d : ℝ) ^ 2 := by
    have hle : ((Finset.univ ×ˢ Finset.univ).filter (fun p : Fin d × Fin d => p.1 < p.2)).card ≤
        ((Finset.univ : Finset (Fin d)) ×ˢ (Finset.univ : Finset (Fin d))).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at hle
    have : (((Finset.univ ×ˢ Finset.univ).filter (fun p : Fin d × Fin d => p.1 < p.2)).card : ℝ) ≤
        (d : ℝ) * (d : ℝ) := by exact_mod_cast hle
    simpa [sq] using this
  calc
    ∑ u : {v : Fin n // v ∈ baseSet (n := n) s},
      ∑ i : Fin t,
        ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin d × Fin d => p.1 < p.2),
          ((Finset.univ.filter (fun ω : LayerOmega (n := n) s d =>
            (ω (u, i, p.1)).1 = (ω (u, i, p.2)).1)).card : ℝ)
      ≤ ∑ _u : {v : Fin n // v ∈ baseSet (n := n) s},
        ∑ _i : Fin t,
          ∑ _p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin d × Fin d => p.1 < p.2),
            ((Fintype.card (LayerOmega (n := n) s d) : ℝ) / (smin : ℝ)) := by
        refine Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun p hp => ?_)))
        exact hterm u i p (Finset.mem_filter.mp hp).2
    _ = ((baseSet (n := n) s).card : ℝ) * (t : ℝ) *
        (((Finset.univ ×ˢ Finset.univ).filter (fun p : Fin d × Fin d => p.1 < p.2)).card : ℝ) *
        ((Fintype.card (LayerOmega (n := n) s d) : ℝ) / (smin : ℝ)) := by
        simp [Finset.sum_const, Fintype.card_coe]
        ring
    _ ≤ ((baseSet (n := n) s).card : ℝ) * (t : ℝ) * (d : ℝ) ^ 2 *
        ((Fintype.card (LayerOmega (n := n) s d) : ℝ) / (smin : ℝ)) := by
        gcongr
    _ = (Fintype.card (LayerOmega (n := n) s d) : ℝ) *
        (((baseSet (n := n) s).card : ℝ) * (t : ℝ) * (d : ℝ) ^ 2 / (smin : ℝ)) := by ring

open scoped Classical in
/-- Number of edges of a subgraph `H` of `layeredGraph s ω` going between `baseSet s` and layers `I`. -/
private noncomputable def subLayerEdges {n t d : ℕ} (s : Fin t → ℕ) (ω : LayerOmega (n := n) s d)
    (H : (layeredGraph s ω).Subgraph) (I : Finset (Fin t)) : ℕ :=
  ∑ u ∈ H.verts.toFinset ∩ baseSet (n := n) s,
    ∑ i ∈ I, ((H.verts.toFinset ∩ layerSet (n := n) s i).filter (H.Adj u)).card

open scoped Classical in
private lemma subLayerEdges_univ {n t d : ℕ} (s : Fin t → ℕ) (ω : LayerOmega (n := n) s d)
    (H : (layeredGraph s ω).Subgraph) :
    subLayerEdges s ω H Finset.univ = H.edgeSet.ncard := by
  let S := H.verts.toFinset
  have hcard_eq : H.edgeSet.ncard =
      (((S ∩ baseSet (n := n) s) ×ˢ S).filter (fun p : Fin n × Fin n => H.Adj p.1 p.2)).card := by
    rw [Set.ncard_eq_toFinset_card']
    symm
    refine Finset.card_nbij (fun p : Fin n × Fin n => s(p.1, p.2)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
      rw [Finset.mem_coe, Set.mem_toFinset]
      exact hp.2
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_inter] at hp₁ hp₂
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · rcases layeredGraph_adj_dichotomy s ω (H.adj_sub hp₁.2) with ⟨_, i, hv⟩ | ⟨_, i, hu⟩
        · exact False.elim (Finset.disjoint_left.mp (baseSet_disjoint_layerSet s i) (h2 ▸ hp₂.1.1.2) hv)
        · exact False.elim (Finset.disjoint_left.mp (baseSet_disjoint_layerSet s i) hp₁.1.1.2 hu)
    · intro e he
      rw [Finset.mem_coe, Set.mem_toFinset] at he
      induction e using Sym2.ind with
      | _ u v =>
        have huv : H.Adj u v := he
        have huS : u ∈ S := Set.mem_toFinset.mpr (H.edge_vert huv)
        have hvS : v ∈ S := Set.mem_toFinset.mpr (H.edge_vert (H.adj_symm huv))
        rcases layeredGraph_adj_dichotomy s ω (H.adj_sub huv) with ⟨hu0, _⟩ | ⟨hv0, _⟩
        · exact ⟨(u, v), by simp [huS, hvS, hu0, huv], rfl⟩
        · exact ⟨(v, u), by simp [huS, hvS, hv0, H.adj_symm huv], Sym2.eq_swap⟩
  rw [hcard_eq, subLayerEdges, Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl (fun u hu => ?_)
  have hu0 : u ∈ baseSet (n := n) s := (Finset.mem_inter.mp hu).2
  have hunion : S.filter (H.Adj u) =
      Finset.univ.biUnion (fun i : Fin t => (S ∩ layerSet (n := n) s i).filter (H.Adj u)) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
    constructor
    · rintro ⟨hvS, huv⟩
      rcases layeredGraph_adj_dichotomy s ω (H.adj_sub huv) with ⟨_, i, hvi⟩ | ⟨_, i, hui⟩
      · exact ⟨i, ⟨hvS, hvi⟩, huv⟩
      · exact False.elim (Finset.disjoint_left.mp (baseSet_disjoint_layerSet s i) hu0 hui)
    · rintro ⟨_, ⟨hvS, _⟩, huv⟩
      exact ⟨hvS, huv⟩
  rw [← Finset.card_filter, hunion, Finset.card_biUnion]
  intro i₁ _ i₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro v hv1 hv2
  simp only [Finset.mem_filter, Finset.mem_inter] at hv1 hv2
  exact Finset.disjoint_left.mp (layerSet_disjoint s hne) hv1.1.2 hv2.1.2

open scoped Classical in
private lemma subLayerEdges_le_hits {n t d : ℕ} (s : Fin t → ℕ) (ω : LayerOmega (n := n) s d)
    (H : (layeredGraph s ω).Subgraph) (I : Finset (Fin t)) :
    subLayerEdges s ω H I ≤
      (Finset.univ.filter (fun tr : LayerIdx (n := n) s d =>
        tr.1.1 ∈ H.verts.toFinset ∧ tr.2.1 ∈ I ∧ (ω tr).1 ∈ H.verts.toFinset)).card := by
  let S := H.verts.toFinset
  have h1 : ∀ (u : {v : Fin n // v ∈ baseSet (n := n) s}), u.1 ∈ S → ∀ i ∈ I,
      ((S ∩ layerSet (n := n) s i).filter (H.Adj u.1)).card ≤
      (Finset.univ.filter (fun a : Fin d => (ω (u, i, a)).1 ∈ S)).card := by
    intro u _ i _
    have hsub : (S ∩ layerSet (n := n) s i).filter (H.Adj u.1) ⊆
        (Finset.univ.filter (fun a : Fin d => (ω (u, i, a)).1 ∈ S)).image
          (fun a : Fin d => (ω (u, i, a)).1) := by
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_inter] at hv
      have hadj : (layeredGraph s ω).Adj u.1 v := H.adj_sub hv.2
      obtain ⟨a, ha⟩ := (layeredGraph_adj_base_layer s ω u.2 hv.1.2).mp hadj
      exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha.symm ▸ hv.1.1⟩, ha⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hsum_eq : subLayerEdges s ω H I =
      ∑ u ∈ (Finset.univ : Finset {v : Fin n // v ∈ baseSet (n := n) s}).filter (fun u => u.1 ∈ S),
        ∑ i ∈ I, ((S ∩ layerSet (n := n) s i).filter (H.Adj u.1)).card := by
    unfold subLayerEdges
    symm
    refine Finset.sum_nbij (fun u : {v : Fin n // v ∈ baseSet (n := n) s} => u.1) ?_ ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      exact Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨hu, u.2⟩)
    · intro u₁ _ u₂ _ h; exact Subtype.ext h
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_inter] at hx
      exact ⟨⟨x, hx.2⟩, by simp [S, Set.mem_toFinset.mp hx.1], rfl⟩
    · intro u _; rfl
  rw [hsum_eq]
  calc
    ∑ u ∈ (Finset.univ : Finset {v : Fin n // v ∈ baseSet (n := n) s}).filter (fun u => u.1 ∈ S),
        ∑ i ∈ I, ((S ∩ layerSet (n := n) s i).filter (H.Adj u.1)).card
      ≤ ∑ u ∈ (Finset.univ : Finset {v : Fin n // v ∈ baseSet (n := n) s}).filter (fun u => u.1 ∈ S),
          ∑ i ∈ I, (Finset.univ.filter (fun a : Fin d => (ω (u, i, a)).1 ∈ S)).card := by
        refine Finset.sum_le_sum (fun u hu => Finset.sum_le_sum (fun i hi =>
          h1 u (Finset.mem_filter.mp hu).2 i hi))
    _ = (Finset.univ.filter (fun tr : LayerIdx (n := n) s d =>
          tr.1.1 ∈ S ∧ tr.2.1 ∈ I ∧ (ω tr).1 ∈ S)).card := by
        symm
        rw [Finset.card_filter]
        have hprod : ∑ tr : LayerIdx (n := n) s d,
              (if tr.1.1 ∈ S ∧ tr.2.1 ∈ I ∧ (ω tr).1 ∈ S then 1 else 0) =
            ∑ u : {v : Fin n // v ∈ baseSet (n := n) s},
              ∑ i : Fin t,
                ∑ a : Fin d, (if u.1 ∈ S ∧ i ∈ I ∧ (ω (u, i, a)).1 ∈ S then 1 else 0) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl (fun u _ => ?_)
          rw [Fintype.sum_prod_type]
        rw [hprod]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        by_cases huS : u.1 ∈ S
        · simp only [huS, true_and, ↓reduceIte]
          have hI : ∑ x : Fin t, ∑ x_1 : Fin d, (if x ∈ I ∧ (ω (u, x, x_1)).1 ∈ S then 1 else 0) =
              ∑ x ∈ Finset.univ.filter (fun x : Fin t => x ∈ I),
                (Finset.univ.filter (fun x_1 : Fin d => (ω (u, x, x_1)).1 ∈ S)).card := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl (fun x _ => ?_)
            by_cases hxI : x ∈ I
            · simp only [hxI, true_and, ↓reduceIte]
              rw [Finset.card_filter]
            · simp [hxI]
          rw [hI]
          congr 1
          ext x; simp
        · simp [huS]

open scoped Classical in
private lemma subLayerEdges_le_card_mul_d {n t d : ℕ} (s : Fin t → ℕ) (ω : LayerOmega (n := n) s d)
    (H : (layeredGraph s ω).Subgraph) (I : Finset (Fin t)) :
    subLayerEdges s ω H I ≤ H.verts.ncard * I.card * d := by
  let S := H.verts.toFinset
  have hS_eq : S.card = H.verts.ncard := (Set.ncard_eq_toFinset_card' H.verts).symm
  have h1 : ∀ u ∈ S ∩ baseSet (n := n) s, ∀ i ∈ I,
      ((S ∩ layerSet (n := n) s i).filter (H.Adj u)).card ≤ d := by
    intro u hu i _
    have hu0 : u ∈ baseSet (n := n) s := (Finset.mem_inter.mp hu).2
    have hsub : (S ∩ layerSet (n := n) s i).filter (H.Adj u) ⊆
        Finset.univ.image (fun a : Fin d => (ω (⟨u, hu0⟩, i, a)).1) := by
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_inter] at hv
      obtain ⟨a, ha⟩ := (layeredGraph_adj_base_layer s ω hu0 hv.1.2).mp (H.adj_sub hv.2)
      exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ha⟩
    calc
      ((S ∩ layerSet (n := n) s i).filter (H.Adj u)).card
        ≤ (Finset.univ.image (fun a : Fin d => (ω (⟨u, hu0⟩, i, a)).1)).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_image_le
      _ = d := by simp
  calc
    subLayerEdges s ω H I
      ≤ ∑ _u ∈ S ∩ baseSet (n := n) s, ∑ _i ∈ I, d :=
        Finset.sum_le_sum (fun u hu => Finset.sum_le_sum (fun i hi => h1 u hu i hi))
    _ = (S ∩ baseSet (n := n) s).card * (I.card * d) := by simp [Finset.sum_const, smul_eq_mul]
    _ ≤ S.card * (I.card * d) := by gcongr; exact Finset.inter_subset_left
    _ = H.verts.ncard * I.card * d := by rw [hS_eq]; ring

open scoped Classical in
private lemma subLayerEdges_le_sum_layer_mul_maxDeg {n t d : ℕ} (s : Fin t → ℕ)
    (hsum : ∑ j : Fin t, s j ≤ n) (ω : LayerOmega (n := n) s d)
    (H : (layeredGraph s ω).Subgraph) (I : Finset (Fin t)) :
    subLayerEdges s ω H I ≤ (∑ i ∈ I, s i) * H.coe.maxDegree := by
  let S := H.verts.toFinset
  rw [subLayerEdges, Finset.sum_comm]
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum (fun i _ => ?_)
  have hswap : ∑ u ∈ S ∩ baseSet (n := n) s, ((S ∩ layerSet (n := n) s i).filter (H.Adj u)).card =
      ∑ v ∈ S ∩ layerSet (n := n) s i, ((S ∩ baseSet (n := n) s).filter (H.Adj v)).card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun u _ => ?_))
    have hiff : H.Adj u v ↔ H.Adj v u := ⟨H.adj_symm, H.adj_symm⟩
    simp [hiff]
  rw [hswap]
  have hdeg : ∀ v ∈ S ∩ layerSet (n := n) s i,
      ((S ∩ baseSet (n := n) s).filter (H.Adj v)).card ≤ H.coe.maxDegree := by
    intro v hv
    have hvH : v ∈ H.verts := Set.mem_toFinset.mp (Finset.mem_inter.mp hv).1
    have hle_deg : ((S ∩ baseSet (n := n) s).filter (H.Adj v)).card ≤
        @SimpleGraph.degree _ H.coe ⟨v, hvH⟩ (Subtype.fintype (Membership.mem (H.coe.neighborSet ⟨v, hvH⟩))) := by
      rw [SimpleGraph.degree]
      have hsub : (S ∩ baseSet (n := n) s).filter (H.Adj v) ⊆
          (@SimpleGraph.neighborFinset _ H.coe ⟨v, hvH⟩
            (Subtype.fintype (Membership.mem (H.coe.neighborSet ⟨v, hvH⟩)))).image Subtype.val := by
        intro u hu
        simp only [Finset.mem_filter, Finset.mem_inter] at hu
        have huH : u ∈ H.verts := Set.mem_toFinset.mp hu.1.1
        refine Finset.mem_image.mpr ⟨⟨u, huH⟩, ?_, rfl⟩
        rw [SimpleGraph.mem_neighborFinset]
        exact hu.2
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    exact hle_deg.trans (H.coe.degree_le_maxDegree ⟨v, hvH⟩)
  calc
    ∑ v ∈ S ∩ layerSet (n := n) s i, ((S ∩ baseSet (n := n) s).filter (H.Adj v)).card
      ≤ ∑ _v ∈ S ∩ layerSet (n := n) s i, H.coe.maxDegree := Finset.sum_le_sum hdeg
    _ = (S ∩ layerSet (n := n) s i).card * H.coe.maxDegree := by simp
    _ ≤ (layerSet (n := n) s i).card * H.coe.maxDegree := by
        gcongr; exact Finset.inter_subset_right
    _ = s i * H.coe.maxDegree := by rw [layerSet_card s hsum i]

private lemma log_le_rpow_div_self {x ε : ℝ} (hx : 0 < x) (hε : 0 < ε) :
    Real.log x ≤ x ^ ε / ε := by
  have h1 : Real.log (x ^ ε) ≤ x ^ ε - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx ε)
  rw [Real.log_rpow hx] at h1
  rw [le_div_iff₀ hε]
  linarith

open scoped Classical in
/-- Union bound on the number of realizations `ω` where `S` receives at least `e₀` hits in `I`. -/
private lemma card_filter_hits_le {n t d : ℕ} (s : Fin t → ℕ)
    (hsum : ∑ j : Fin t, s j ≤ n) (hs_pos : ∀ i : Fin t, 0 < s i)
    (S : Finset (Fin n)) (I : Finset (Fin t)) (e₀ : ℕ) {q : ℝ} (hq : 0 ≤ q)
    (hratio : ∀ i ∈ I, ((S ∩ layerSet (n := n) s i).card : ℝ) / (s i : ℝ) ≤ q) :
    ((Finset.univ.filter (fun ω : LayerOmega (n := n) s d =>
        e₀ ≤ (Finset.univ.filter (fun tr : LayerIdx (n := n) s d =>
          tr.1.1 ∈ S ∧ tr.2.1 ∈ I ∧ (ω tr).1 ∈ S)).card)).card : ℝ) ≤
      (Fintype.card (LayerOmega (n := n) s d) : ℝ) *
        (((S.card * I.card * d).choose e₀ : ℕ) : ℝ) * q ^ e₀ := by
  let Dom : Finset (LayerIdx (n := n) s d) :=
    Finset.univ.filter (fun tr => tr.1.1 ∈ S ∧ tr.2.1 ∈ I)
  have hDom_card : Dom.card ≤ S.card * I.card * d := by
    have hsub : Dom ⊆
        (((Finset.univ : Finset {v : Fin n // v ∈ baseSet (n := n) s}).filter (fun u => u.1 ∈ S)) ×ˢ
          (I ×ˢ (Finset.univ : Finset (Fin d)))) := by
      intro tr htr
      simp only [Dom, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at htr ⊢
      exact ⟨htr.1, htr.2, trivial⟩
    have hcard_u : ((Finset.univ : Finset {v : Fin n // v ∈ baseSet (n := n) s}).filter
        (fun u => u.1 ∈ S)).card ≤ S.card := by
      refine Finset.card_le_card_of_injOn (fun u => u.1) ?_ ?_
      · intro u hu
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        exact Finset.mem_coe.mpr hu
      · intro u₁ _ u₂ _ h; exact Subtype.ext h
    calc
      Dom.card ≤ (((Finset.univ : Finset {v : Fin n // v ∈ baseSet (n := n) s}).filter
          (fun u => u.1 ∈ S)) ×ˢ (I ×ˢ (Finset.univ : Finset (Fin d)))).card := Finset.card_le_card hsub
      _ = ((Finset.univ : Finset {v : Fin n // v ∈ baseSet (n := n) s}).filter
          (fun u => u.1 ∈ S)).card * (I.card * d) := by
          rw [Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_fin]
      _ ≤ S.card * (I.card * d) := by gcongr
      _ = S.card * I.card * d := by ring
  let X : ∀ tr : LayerIdx (n := n) s d, Finset (LayerTarget (n := n) s d tr) :=
    fun tr => Finset.univ.filter (fun y => y.1 ∈ S)
  have hcover : Finset.univ.filter (fun ω : LayerOmega (n := n) s d =>
        e₀ ≤ (Finset.univ.filter (fun tr : LayerIdx (n := n) s d =>
          tr.1.1 ∈ S ∧ tr.2.1 ∈ I ∧ (ω tr).1 ∈ S)).card) ⊆
      (Dom.powersetCard e₀).biUnion (fun T =>
        Finset.univ.filter (fun ω : LayerOmega (n := n) s d => ∀ tr ∈ T, ω tr ∈ X tr)) := by
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hω
    refine Finset.mem_biUnion.mpr ⟨T, Finset.mem_powersetCard.mpr ⟨?_, hTcard⟩, ?_⟩
    · intro tr htr
      have := Finset.mem_filter.mp (hTsub htr)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, this.2.1, this.2.2.1⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, X]
      intro tr htr
      have := Finset.mem_filter.mp (hTsub htr)
      exact this.2.2.2
  have hterm : ∀ T ∈ Dom.powersetCard e₀,
      ((Finset.univ.filter (fun ω : LayerOmega (n := n) s d => ∀ tr ∈ T, ω tr ∈ X tr)).card : ℝ) ≤
      (Fintype.card (LayerOmega (n := n) s d) : ℝ) * q ^ e₀ := by
    intro T hT
    obtain ⟨hTDom, hTcard⟩ := Finset.mem_powersetCard.mp hT
    have hmul := card_filter_forall_mem_mul_prod (α := LayerTarget (n := n) s d) X T
    have hmulR :
        ((Finset.univ.filter (fun ω : LayerOmega (n := n) s d => ∀ tr ∈ T, ω tr ∈ X tr)).card : ℝ) *
          (∏ tr ∈ T, (Fintype.card (LayerTarget (n := n) s d tr) : ℝ)) =
        (Fintype.card (LayerOmega (n := n) s d) : ℝ) * (∏ tr ∈ T, ((X tr).card : ℝ)) := by
      exact_mod_cast hmul
    have hprod_pos : 0 < ∏ tr ∈ T, (Fintype.card (LayerTarget (n := n) s d tr) : ℝ) := by
      apply Finset.prod_pos
      intro tr _
      have hcard : Fintype.card (LayerTarget (n := n) s d tr) = s tr.2.1 := by
        change Fintype.card {v : Fin n // v ∈ layerSet (n := n) s tr.2.1} = s tr.2.1
        rw [Fintype.card_coe, layerSet_card s hsum tr.2.1]
      rw [hcard]
      exact Nat.cast_pos.mpr (hs_pos tr.2.1)
    have hXcard : ∀ tr ∈ T, ((X tr).card : ℝ) / (Fintype.card (LayerTarget (n := n) s d tr) : ℝ) ≤ q := by
      intro tr htr
      have htrI : tr.2.1 ∈ I := (Finset.mem_filter.mp (hTDom htr)).2.2
      have hcard_t : Fintype.card (LayerTarget (n := n) s d tr) = s tr.2.1 := by
        change Fintype.card {v : Fin n // v ∈ layerSet (n := n) s tr.2.1} = s tr.2.1
        rw [Fintype.card_coe, layerSet_card s hsum tr.2.1]
      have hcard_x : (X tr).card = (S ∩ layerSet (n := n) s tr.2.1).card := by
        refine Finset.card_nbij (fun y => y.1) ?_ ?_ ?_
        · intro y hy
          simp only [Finset.mem_coe, X, Finset.mem_filter, Finset.mem_univ, true_and] at hy
          exact Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨hy, y.2⟩)
        · intro y₁ _ y₂ _ h; exact Subtype.ext h
        · intro v hv
          simp only [Finset.mem_coe, Finset.mem_inter] at hv
          exact ⟨⟨v, hv.2⟩, by simp [X, hv.1], rfl⟩
      rw [hcard_t, hcard_x]
      exact hratio tr.2.1 htrI
    have hratio_prod :
        (∏ tr ∈ T, ((X tr).card : ℝ)) / (∏ tr ∈ T, (Fintype.card (LayerTarget (n := n) s d tr) : ℝ)) ≤
        q ^ e₀ := by
      rw [← Finset.prod_div_distrib]
      calc
        ∏ tr ∈ T, ((X tr).card : ℝ) / (Fintype.card (LayerTarget (n := n) s d tr) : ℝ)
          ≤ ∏ _tr ∈ T, q := by
            gcongr with tr htr
            exact hXcard tr htr
        _ = q ^ e₀ := by rw [Finset.prod_const, hTcard]
    have heq_div :
        ((Finset.univ.filter (fun ω : LayerOmega (n := n) s d => ∀ tr ∈ T, ω tr ∈ X tr)).card : ℝ) =
        (Fintype.card (LayerOmega (n := n) s d) : ℝ) *
          ((∏ tr ∈ T, ((X tr).card : ℝ)) / (∏ tr ∈ T, (Fintype.card (LayerTarget (n := n) s d tr) : ℝ))) := by
      rw [mul_div_assoc', eq_div_iff hprod_pos.ne']
      exact hmulR
    rw [heq_div]
    gcongr
  have hcard_union :
      ((Finset.univ.filter (fun ω : LayerOmega (n := n) s d =>
          e₀ ≤ (Finset.univ.filter (fun tr : LayerIdx (n := n) s d =>
            tr.1.1 ∈ S ∧ tr.2.1 ∈ I ∧ (ω tr).1 ∈ S)).card)).card : ℝ) ≤
      ∑ T ∈ Dom.powersetCard e₀,
        ((Finset.univ.filter (fun ω : LayerOmega (n := n) s d => ∀ tr ∈ T, ω tr ∈ X tr)).card : ℝ) := by
    have hnat := (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    exact_mod_cast hnat
  calc
    ((Finset.univ.filter (fun ω : LayerOmega (n := n) s d =>
        e₀ ≤ (Finset.univ.filter (fun tr : LayerIdx (n := n) s d =>
          tr.1.1 ∈ S ∧ tr.2.1 ∈ I ∧ (ω tr).1 ∈ S)).card)).card : ℝ)
      ≤ ∑ T ∈ Dom.powersetCard e₀,
          ((Finset.univ.filter (fun ω : LayerOmega (n := n) s d => ∀ tr ∈ T, ω tr ∈ X tr)).card : ℝ) := hcard_union
    _ ≤ ∑ _T ∈ Dom.powersetCard e₀, ((Fintype.card (LayerOmega (n := n) s d) : ℝ) * q ^ e₀) :=
        Finset.sum_le_sum hterm
    _ = ((Dom.card.choose e₀ : ℕ) : ℝ) * ((Fintype.card (LayerOmega (n := n) s d) : ℝ) * q ^ e₀) := by
        rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
    _ ≤ (((S.card * I.card * d).choose e₀ : ℕ) : ℝ) *
          ((Fintype.card (LayerOmega (n := n) s d) : ℝ) * q ^ e₀) := by
        gcongr
    _ = (Fintype.card (LayerOmega (n := n) s d) : ℝ) *
          (((S.card * I.card * d).choose e₀ : ℕ) : ℝ) * q ^ e₀ := by ring

open scoped Classical in
/-- Deterministic bound on `D`-balanced subgraphs of a good realization `ω`. -/
private lemma alon_balanced_bound {n t d R : ℕ} {D : ℝ} (hD : 1 < D)
    (s : Fin t → ℕ) (hsum : ∑ j : Fin t, s j ≤ n)
    (hR_gt : 32 * D < (R : ℝ)) (hR_ge4 : 4 ≤ R)
    (hdecay : ∀ i j : Fin t, i.1 < j.1 → ((R : ℝ) / 2) * (s j : ℝ) ≤ (s i : ℝ))
    (hd_le : (d : ℝ) ≤ 21 * √(Real.log n))
    (ω : LayerOmega (n := n) s d)
    (hgoodB : ∀ S : Finset (Fin n), 2 ≤ S.card → (S.card : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) →
      (Finset.univ.filter (fun tr : LayerIdx (n := n) s d =>
        tr.1.1 ∈ S ∧ (ω tr).1 ∈ S)).card < 20 * S.card)
    (hgoodC : ∀ S : Finset (Fin n), (n : ℝ) ^ (2 / 3 : ℝ) < (S.card : ℝ) →
      ((Finset.univ.filter (fun tr : LayerIdx (n := n) s d =>
        tr.1.1 ∈ S ∧ (S.card : ℝ) * (R : ℝ) < (s tr.2.1 : ℝ) ∧ (ω tr).1 ∈ S)).card : ℝ) <
      4 * (S.card : ℝ) * √(Real.log n) + 1)
    (hsq_ge1 : 1 ≤ √(Real.log n))
    (H : (layeredGraph s ω).Subgraph) (hbal : IsBalanced H.coe D) :
    (H.edgeSet.ncard : ℝ) ≤ 200 * (H.verts.ncard * √(Real.log H.verts.ncard) + Real.log D) := by
  have hlogD_pos : 0 < Real.log D := Real.log_pos hD
  set m : ℕ := H.verts.ncard
  set e : ℕ := H.edgeSet.ncard
  by_cases he0 : e = 0
  · rw [he0, Nat.cast_zero]
    positivity
  have he_pos : 0 < e := Nat.pos_of_ne_zero he0
  have hm_ge2 : 2 ≤ m := by
    have hne : H.edgeSet.Nonempty := Set.nonempty_of_ncard_ne_zero he0
    obtain ⟨ed, hed⟩ := hne
    induction ed using Sym2.ind with
    | _ u v =>
      have huv : H.Adj u v := hed
      have hu : u ∈ H.verts := H.edge_vert huv
      have hv : v ∈ H.verts := H.edge_vert (H.adj_symm huv)
      have hne_uv : u ≠ v := (layeredGraph s ω).ne_of_adj (H.adj_sub huv)
      have hsub : ({u, v} : Set (Fin n)) ⊆ H.verts := by
        intro x hx; rcases hx with rfl | rfl <;> assumption
      have hcard2 : ({u, v} : Set (Fin n)).ncard = 2 := Set.ncard_pair hne_uv
      calc
        2 = ({u, v} : Set (Fin n)).ncard := hcard2.symm
        _ ≤ H.verts.ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
  let S := H.verts.toFinset
  have hScard : S.card = m := (Set.ncard_eq_toFinset_card' H.verts).symm
  by_cases hm_small : (m : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ)
  · have hhits := subLayerEdges_le_hits s ω H Finset.univ
    rw [subLayerEdges_univ] at hhits
    have hlt := hgoodB S (hScard.symm ▸ hm_ge2) (hScard.symm ▸ hm_small)
    have hfilt_eq : Finset.univ.filter (fun tr : LayerIdx (n := n) s d =>
          tr.1.1 ∈ S ∧ tr.2.1 ∈ (Finset.univ : Finset (Fin t)) ∧ (ω tr).1 ∈ S) =
        Finset.univ.filter (fun tr : LayerIdx (n := n) s d => tr.1.1 ∈ S ∧ (ω tr).1 ∈ S) := by
      ext tr; simp
    rw [hfilt_eq] at hhits
    have he_lt : (e : ℝ) < 20 * (m : ℝ) := by
      have : e < 20 * m := by omega
      exact_mod_cast this
    have hsq := sqrt_log_ge_half hm_ge2
    nlinarith
  · push Not at hm_small
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    -- Split layers into I_small, I_med, I_big
    let I_small : Finset (Fin t) := Finset.univ.filter (fun i => (s i : ℝ) ≤ (m : ℝ) / (8 * D))
    let I_med : Finset (Fin t) := Finset.univ.filter (fun i =>
      (m : ℝ) / (8 * D) < (s i : ℝ) ∧ (s i : ℝ) ≤ (m : ℝ) * (R : ℝ))
    let I_big : Finset (Fin t) := Finset.univ.filter (fun i => (m : ℝ) * (R : ℝ) < (s i : ℝ))
    have hpart : subLayerEdges s ω H Finset.univ =
        subLayerEdges s ω H I_small + subLayerEdges s ω H I_med + subLayerEdges s ω H I_big := by
      unfold subLayerEdges
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      have hd1 : Disjoint I_small I_med := by
        rw [Finset.disjoint_left]; intro i h1 h2
        simp only [I_small, I_med, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        linarith
      have hd2 : Disjoint (I_small ∪ I_med) I_big := by
        rw [Finset.disjoint_left]; intro i h1 h2
        simp only [I_small, I_med, I_big, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and] at h1 h2
        have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (by omega : 1 ≤ R)
        have hR8D : (1 : ℝ) ≤ (R : ℝ) * (8 * D) := by nlinarith
        have : (m : ℝ) / (8 * D) ≤ (m : ℝ) * (R : ℝ) := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith [mul_le_mul_of_nonneg_left hR8D hm_pos.le]
        rcases h1 with h1 | h1 <;> linarith
      have hunion : I_small ∪ I_med ∪ I_big = Finset.univ := by
        ext i
        simp only [I_small, I_med, I_big, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true]
        rcases le_or_gt (s i : ℝ) ((m : ℝ) / (8 * D)) with h1 | h1
        · exact Or.inl (Or.inl h1)
        · rcases le_or_gt (s i : ℝ) ((m : ℝ) * (R : ℝ)) with h2 | h2
          · exact Or.inl (Or.inr ⟨h1, h2⟩)
          · exact Or.inr h2
      rw [← hunion, Finset.sum_union hd2, Finset.sum_union hd1]
    -- 1. Bound on I_small: sum of s i is ≤ 2 * (m / (8 D)) = m / (4 D)
    have hsum_small : (∑ i ∈ I_small, (s i : ℝ)) ≤ (m : ℝ) / (4 * D) := by
      by_cases hne : I_small.Nonempty
      · let i₀ := I_small.min' hne
        have hi₀_mem : i₀ ∈ I_small := Finset.min'_mem I_small hne
        have hi₀_le : (s i₀ : ℝ) ≤ (m : ℝ) / (8 * D) := (Finset.mem_filter.mp hi₀_mem).2
        have hgeom : ∀ i ∈ I_small, (s i : ℝ) ≤ (s i₀ : ℝ) * (1 / 2 : ℝ) ^ (i.1 - i₀.1) := by
          intro i hi
          have hle_idx : i₀.1 ≤ i.1 := Finset.min'_le I_small i hi
          suffices hpow : ∀ k : ℕ, ∀ j : Fin t, i₀.1 + k = j.1 →
              (s j : ℝ) ≤ (s i₀ : ℝ) * (1 / 2 : ℝ) ^ k by
            exact hpow (i.1 - i₀.1) i (by omega)
          intro k
          induction k with
          | zero =>
            intro j hj
            have : j = i₀ := Fin.ext (by omega)
            subst this; simp
          | succ k ih =>
            intro j hj
            have hprev_lt : i₀.1 + k < t := by omega
            let j' : Fin t := ⟨i₀.1 + k, hprev_lt⟩
            have hstep := hdecay j' j (by dsimp [j']; omega)
            have hR2 : (2 : ℝ) ≤ (R : ℝ) / 2 := by
              have : (4 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge4
              linarith
            have hhalf : (s j : ℝ) ≤ (s j' : ℝ) * (1 / 2 : ℝ) := by nlinarith
            have hih := ih j' rfl
            calc
              (s j : ℝ) ≤ (s j' : ℝ) * (1 / 2 : ℝ) := hhalf
              _ ≤ (s i₀ : ℝ) * (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) := by gcongr
              _ = (s i₀ : ℝ) * (1 / 2 : ℝ) ^ (k + 1) := by ring
        have hsum_pow : ∑ i ∈ I_small, ((1 / 2 : ℝ) ^ (i.1 - i₀.1)) ≤ 2 := by
          have hinj : ∀ a ∈ I_small, ∀ b ∈ I_small, a.1 - i₀.1 = b.1 - i₀.1 → a = b := by
            intro a ha b hb heq
            have ha' : i₀.1 ≤ a.1 := Finset.min'_le I_small a ha
            have hb' : i₀.1 ≤ b.1 := Finset.min'_le I_small b hb
            exact Fin.ext (by omega)
          have hsub_img : I_small.image (fun i => i.1 - i₀.1) ⊆ Finset.range t := by
            intro k hk
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk
            exact Finset.mem_range.mpr (by omega)
          calc
            ∑ i ∈ I_small, (1 / 2 : ℝ) ^ (i.1 - i₀.1)
              = ∑ k ∈ I_small.image (fun i => i.1 - i₀.1), (1 / 2 : ℝ) ^ k :=
                (Finset.sum_image (fun a ha b hb heq => hinj a ha b hb heq)).symm
            _ ≤ ∑ k ∈ Finset.range t, (1 / 2 : ℝ) ^ k :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub_img (fun _ _ _ => by positivity)
            _ = ((1 / 2 : ℝ) ^ t - 1) / ((1 / 2 : ℝ) - 1) := geom_sum_eq (by norm_num) t
            _ ≤ 2 := by
                have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ t := by positivity
                have hrew : ((1 / 2 : ℝ) ^ t - 1) / ((1 / 2 : ℝ) - 1) = 2 * (1 - (1 / 2 : ℝ) ^ t) := by ring
                linarith
        calc
          ∑ i ∈ I_small, (s i : ℝ)
            ≤ ∑ i ∈ I_small, ((s i₀ : ℝ) * (1 / 2 : ℝ) ^ (i.1 - i₀.1)) :=
              Finset.sum_le_sum hgeom
          _ = (s i₀ : ℝ) * ∑ i ∈ I_small, (1 / 2 : ℝ) ^ (i.1 - i₀.1) := (Finset.mul_sum ..).symm
          _ ≤ (s i₀ : ℝ) * 2 := by gcongr
          _ ≤ ((m : ℝ) / (8 * D)) * 2 := by gcongr
          _ = (m : ℝ) / (4 * D) := by ring
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        rw [hne, Finset.sum_empty]
        positivity
    -- Bound maxDegree via D-balancedness
    have hmax_deg : (H.coe.maxDegree : ℝ) ≤ 2 * D * (e : ℝ) / (m : ℝ) := by
      have hmin_le : (H.coe.minDegree : ℝ) * (m : ℝ) ≤ 2 * (e : ℝ) := by
        have hsum_deg := subgraph_sum_degree_eq_twice_edges H
        have hge : Fintype.card H.verts * H.coe.minDegree ≤ ∑ v : H.verts, H.coe.degree v := by
          calc
            Fintype.card H.verts * H.coe.minDegree
              = ∑ _v : H.verts, H.coe.minDegree := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
            _ ≤ ∑ v : H.verts, H.coe.degree v :=
              Finset.sum_le_sum (fun v _ => by convert H.coe.minDegree_le_degree v)
        have hcard_m : Fintype.card H.verts = m := by
          rw [← Set.toFinset_card H.verts, ← hScard]
        rw [hsum_deg, hcard_m] at hge
        have : (m : ℝ) * (H.coe.minDegree : ℝ) ≤ 2 * (e : ℝ) := by exact_mod_cast hge
        linarith
      have hbal' : (H.coe.maxDegree : ℝ) ≤ D * (H.coe.minDegree : ℝ) := hbal
      rw [le_div_iff₀ hm_pos]
      nlinarith
    have he_small : (subLayerEdges s ω H I_small : ℝ) ≤ (e : ℝ) / 2 := by
      have h1 : (subLayerEdges s ω H I_small : ℝ) ≤ (∑ i ∈ I_small, (s i : ℝ)) * (H.coe.maxDegree : ℝ) := by
        exact_mod_cast subLayerEdges_le_sum_layer_mul_maxDeg s hsum ω H I_small
      calc
        (subLayerEdges s ω H I_small : ℝ)
          ≤ (∑ i ∈ I_small, (s i : ℝ)) * (H.coe.maxDegree : ℝ) := h1
        _ ≤ ((m : ℝ) / (4 * D)) * (2 * D * (e : ℝ) / (m : ℝ)) := by gcongr
        _ = (e : ℝ) / 2 := by field_simp [hm_pos.ne', (show (0 : ℝ) < D by linarith).ne']; ring
    -- 2. Bound on I_med: |I_med| ≤ 2
    have hmed_card : I_med.card ≤ 2 := by
      by_contra hgt
      push Not at hgt
      have h3 : 3 ≤ I_med.card := hgt
      obtain ⟨T3, hT3sub, hT3card⟩ := Finset.exists_subset_card_eq h3
      have hne1 : T3.Nonempty := Finset.card_pos.mp (by omega)
      let i₁ := T3.min' hne1
      have hi₁ : i₁ ∈ T3 := Finset.min'_mem T3 hne1
      have hne2 : (T3.erase i₁).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hi₁]; omega
      let i₂ := (T3.erase i₁).min' hne2
      have hi₂_er : i₂ ∈ T3.erase i₁ := Finset.min'_mem _ hne2
      have hi₂ : i₂ ∈ T3 := Finset.mem_of_mem_erase hi₂_er
      have hne3 : ((T3.erase i₁).erase i₂).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hi₂_er, Finset.card_erase_of_mem hi₁]; omega
      let i₃ := ((T3.erase i₁).erase i₂).min' hne3
      have hi₃_er2 : i₃ ∈ (T3.erase i₁).erase i₂ := Finset.min'_mem _ hne3
      have hi₃_er1 : i₃ ∈ T3.erase i₁ := Finset.mem_of_mem_erase hi₃_er2
      have hi₃ : i₃ ∈ T3 := Finset.mem_of_mem_erase hi₃_er1
      have h12 : i₁.1 < i₂.1 := lt_of_le_of_ne (Finset.min'_le T3 i₂ hi₂)
        (Fin.val_ne_of_ne (Finset.ne_of_mem_erase hi₂_er).symm)
      have h23 : i₂.1 < i₃.1 := lt_of_le_of_ne (Finset.min'_le (T3.erase i₁) i₃ hi₃_er1)
        (Fin.val_ne_of_ne (Finset.ne_of_mem_erase hi₃_er2).symm)
      have hd12 := hdecay i₁ i₂ h12
      have hd23 := hdecay i₂ i₃ h23
      have hi₁_med := (Finset.mem_filter.mp (hT3sub hi₁)).2
      have hi₃_med := (Finset.mem_filter.mp (hT3sub hi₃)).2
      have hRpos : (0 : ℝ) < (R : ℝ) := by positivity
      have hprod : ((R : ℝ) / 2) * (((R : ℝ) / 2) * (s i₃ : ℝ)) ≤ (s i₁ : ℝ) :=
        (mul_le_mul_of_nonneg_left hd23 (by positivity)).trans hd12
      have hcontra : (m : ℝ) * (R : ℝ) < ((R : ℝ) / 2) * (((R : ℝ) / 2) * (s i₃ : ℝ)) := by
        have hstep1 : ((R : ℝ) / 2) * (((R : ℝ) / 2) * ((m : ℝ) / (8 * D))) <
            ((R : ℝ) / 2) * (((R : ℝ) / 2) * (s i₃ : ℝ)) := by
          gcongr
          exact hi₃_med.1
        have hstep2 : (m : ℝ) * (R : ℝ) < ((R : ℝ) / 2) * (((R : ℝ) / 2) * ((m : ℝ) / (8 * D))) := by
          have : ((R : ℝ) / 2) * (((R : ℝ) / 2) * ((m : ℝ) / (8 * D))) =
              (m : ℝ) * (R : ℝ) * ((R : ℝ) / (32 * D)) := by ring
          rw [this]
          have hgt1 : 1 < (R : ℝ) / (32 * D) := (one_lt_div (by positivity)).mpr hR_gt
          nlinarith [mul_pos hm_pos hRpos]
        exact hstep2.trans hstep1
      linarith [hi₁_med.2]
    have he_med : (subLayerEdges s ω H I_med : ℝ) ≤ 42 * (m : ℝ) * √(Real.log n) := by
      have h1 : (subLayerEdges s ω H I_med : ℝ) ≤ (m : ℝ) * (I_med.card : ℝ) * (d : ℝ) := by
        exact_mod_cast subLayerEdges_le_card_mul_d s ω H I_med
      have h2 : (I_med.card : ℝ) ≤ 2 := by exact_mod_cast hmed_card
      calc
        (subLayerEdges s ω H I_med : ℝ)
          ≤ (m : ℝ) * (I_med.card : ℝ) * (d : ℝ) := h1
        _ ≤ (m : ℝ) * 2 * (21 * √(Real.log n)) := by gcongr
        _ = 42 * (m : ℝ) * √(Real.log n) := by ring
    -- 3. Bound on I_big: < 4 m √(log n) + 1 ≤ 5 m √(log n)
    have he_big : (subLayerEdges s ω H I_big : ℝ) ≤ 5 * (m : ℝ) * √(Real.log n) := by
      have hhits : (subLayerEdges s ω H I_big : ℝ) ≤
          ((Finset.univ.filter (fun tr : LayerIdx (n := n) s d =>
            tr.1.1 ∈ S ∧ tr.2.1 ∈ I_big ∧ (ω tr).1 ∈ S)).card : ℝ) := by
        exact_mod_cast subLayerEdges_le_hits s ω H I_big
      have hfilt_eq : Finset.univ.filter (fun tr : LayerIdx (n := n) s d =>
            tr.1.1 ∈ S ∧ tr.2.1 ∈ I_big ∧ (ω tr).1 ∈ S) =
          Finset.univ.filter (fun tr : LayerIdx (n := n) s d =>
            tr.1.1 ∈ S ∧ (S.card : ℝ) * (R : ℝ) < (s tr.2.1 : ℝ) ∧ (ω tr).1 ∈ S) := by
        ext tr
        simp [I_big, hScard]
      rw [hfilt_eq, hScard] at hhits
      have hlt := hgoodC S (hScard.symm ▸ hm_small)
      rw [hScard] at hlt
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
      nlinarith
    -- Combine all three buckets
    have he_eq : (e : ℝ) = (subLayerEdges s ω H I_small : ℝ) +
        (subLayerEdges s ω H I_med : ℝ) + (subLayerEdges s ω H I_big : ℝ) := by
      have := subLayerEdges_univ s ω H
      rw [hpart] at this
      exact_mod_cast this.symm
    have he_le_logn : (e : ℝ) ≤ 94 * (m : ℝ) * √(Real.log n) := by linarith
    -- Convert √(log n) ≤ 2 √(log m) since m > n^(2/3)
    have hlog_cmp : √(Real.log n) ≤ 2 * √(Real.log m) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by
        by_contra h0
        push Not at h0
        have : n = 0 := by exact_mod_cast le_antisymm h0 (Nat.cast_nonneg n)
        subst this
        simp at hsq_ge1
        linarith
      have hlogm_gt : (2 / 3 : ℝ) * Real.log n < Real.log m := by
        have h1 := Real.log_lt_log (Real.rpow_pos_of_pos hn_pos _) hm_small
        rwa [Real.log_rpow hn_pos] at h1
      have hlogn_nn : 0 ≤ Real.log n := by
        by_contra hneg
        push Not at hneg
        have : √(Real.log n) = 0 := Real.sqrt_eq_zero_of_nonpos hneg.le
        linarith
      calc
        √(Real.log n) ≤ √(4 * Real.log m) := Real.sqrt_le_sqrt (by linarith)
        _ = 2 * √(Real.log m) := by
          rw [Real.sqrt_mul (by norm_num), show √(4 : ℝ) = 2 by norm_num]
    have he_final : (e : ℝ) ≤ 188 * (m : ℝ) * √(Real.log m) := by
      calc
        (e : ℝ) ≤ 94 * (m : ℝ) * √(Real.log n) := he_le_logn
        _ ≤ 94 * (m : ℝ) * (2 * √(Real.log m)) := by gcongr
        _ = 188 * (m : ℝ) * √(Real.log m) := by ring
    have hsq_nn : 0 ≤ (m : ℝ) * √(Real.log m) := by positivity
    linarith

open scoped Classical in
/-- Probability bound for `BadA` (too many collisions). -/
private lemma alon_badA_bound {n t d smin : ℕ} (s : Fin t → ℕ)
    (hsum_le : ∑ j : Fin t, s j ≤ n) (hsmin_pos : 0 < smin)
    (hs_ge_smin : ∀ i : Fin t, smin ≤ s i)
    (hn_pos : (0 : ℝ) < (n : ℝ)) (hlog_ge : (1600 : ℝ) ≤ Real.log (n : ℝ))
    (hn14 : (10 ^ 10 : ℝ) < (n : ℝ) ^ (1 / 4 : ℝ))
    (hsmin_ge_val : (n : ℝ) ^ (3 / 4 : ℝ) / 32 ≤ (smin : ℝ))
    (htd_le : (t : ℝ) * (d : ℝ) ≤ 6 * Real.log (n : ℝ))
    (hd_le : (d : ℝ) ≤ 21 * √(Real.log (n : ℝ)))
    (hOm_posR : (0 : ℝ) < (Fintype.card (LayerOmega (n := n) s d) : ℝ)) :
    ((Finset.univ.filter (fun ω : LayerOmega (n := n) s d => n ≤ layerCollisions s ω)).card : ℝ) <
      (1 / 4 : ℝ) * (Fintype.card (LayerOmega (n := n) s d) : ℝ) := by
  let BadA : Finset (LayerOmega (n := n) s d) :=
    Finset.univ.filter (fun ω => n ≤ layerCollisions s ω)
  change (BadA.card : ℝ) < _
  have hmarkov : (BadA.card : ℝ) * (n : ℝ) ≤ ∑ ω : LayerOmega (n := n) s d, (layerCollisions s ω : ℝ) := by
    calc
      (BadA.card : ℝ) * (n : ℝ) = ∑ _ω ∈ BadA, (n : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ ω ∈ BadA, (layerCollisions s ω : ℝ) :=
          Finset.sum_le_sum (fun ω hω => by exact_mod_cast (Finset.mem_filter.mp hω).2)
      _ ≤ ∑ ω : LayerOmega (n := n) s d, (layerCollisions s ω : ℝ) :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.cast_nonneg _)
  have hsum_col := sum_layerCollisions_le (d := d) s hsum_le hsmin_pos hs_ge_smin
  have hbase_le : ((baseSet (n := n) s).card : ℝ) ≤ (n : ℝ) := by
    have : (baseSet (n := n) s).card ≤ n := by
      rw [baseSet_card s hsum_le]; exact Nat.sub_le _ _
    exact_mod_cast this
  have hlog_bd : Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) * 4 := by
    have := log_le_rpow_div_self hn_pos (by norm_num : (0 : ℝ) < 1 / 4)
    linarith
  have htd2 : (t : ℝ) * (d : ℝ) ^ 2 ≤ 126 * (Real.log (n : ℝ)) ^ 2 := by
    have hsq_le : √(Real.log (n : ℝ)) ≤ Real.log (n : ℝ) := by
      have h1 : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
      calc
        √(Real.log (n : ℝ)) ≤ √((Real.log (n : ℝ)) ^ 2) := Real.sqrt_le_sqrt h1
        _ = Real.log (n : ℝ) := Real.sqrt_sq (by linarith)
    have h1 : (t : ℝ) * (d : ℝ) * (d : ℝ) ≤ (6 * Real.log (n : ℝ)) * (21 * √(Real.log (n : ℝ))) := by
      gcongr
    calc
      (t : ℝ) * (d : ℝ) ^ 2 = (t : ℝ) * (d : ℝ) * (d : ℝ) := by ring
      _ ≤ (6 * Real.log (n : ℝ)) * (21 * √(Real.log (n : ℝ))) := h1
      _ ≤ (6 * Real.log (n : ℝ)) * (21 * Real.log (n : ℝ)) := by gcongr
      _ = 126 * (Real.log (n : ℝ)) ^ 2 := by ring
  have hratio_lt : (t : ℝ) * (d : ℝ) ^ 2 / (smin : ℝ) < 1 / 4 := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hsmin_pos)]
    have hpow_id : (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) =
        (n : ℝ) ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; norm_num
    have hlog2 : (Real.log (n : ℝ)) ^ 2 ≤ 16 * ((n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) := by
      have h1 := mul_le_mul hlog_bd hlog_bd (by linarith) (by positivity)
      linarith [sq (Real.log (n : ℝ))]
    nlinarith [Real.rpow_pos_of_pos hn_pos (1 / 4 : ℝ)]
  have hprod_lt : (BadA.card : ℝ) * (n : ℝ) <
      ((1 / 4 : ℝ) * (Fintype.card (LayerOmega (n := n) s d) : ℝ)) * (n : ℝ) := by
    calc
      (BadA.card : ℝ) * (n : ℝ)
        ≤ (Fintype.card (LayerOmega (n := n) s d) : ℝ) *
            (((baseSet (n := n) s).card : ℝ) * (t : ℝ) * (d : ℝ) ^ 2 / (smin : ℝ)) := hmarkov.trans hsum_col
      _ ≤ (Fintype.card (LayerOmega (n := n) s d) : ℝ) *
            ((n : ℝ) * ((t : ℝ) * (d : ℝ) ^ 2 / (smin : ℝ))) := by
          have : ((baseSet (n := n) s).card : ℝ) * (t : ℝ) * (d : ℝ) ^ 2 / (smin : ℝ) =
              ((baseSet (n := n) s).card : ℝ) * ((t : ℝ) * (d : ℝ) ^ 2 / (smin : ℝ)) := by ring
          rw [this]; gcongr
      _ < (Fintype.card (LayerOmega (n := n) s d) : ℝ) * ((n : ℝ) * (1 / 4 : ℝ)) := by gcongr
      _ = ((1 / 4 : ℝ) * (Fintype.card (LayerOmega (n := n) s d) : ℝ)) * (n : ℝ) := by ring
  exact lt_of_mul_lt_mul_right hprod_lt hn_pos.le

open scoped Classical in
/-- Probability bound for `BadB` (dense small subsets `2 ≤ |S| ≤ n^(2/3)`). -/
private lemma alon_badB_bound {n t d smin : ℕ} (s : Fin t → ℕ)
    (hsum_le : ∑ j : Fin t, s j ≤ n) (hsmin_pos : 0 < smin)
    (hs_ge_smin : ∀ i : Fin t, smin ≤ s i) (hs_pos : ∀ i : Fin t, 0 < s i)
    (hn_pos : (0 : ℝ) < (n : ℝ)) (hn_ge_100 : (100 : ℝ) ≤ (n : ℝ))
    (hlog_ge : (1600 : ℝ) ≤ Real.log (n : ℝ))
    (hn10 : ((1000 : ℝ) ^ 20 * 10 ^ 40) < (n : ℝ) ^ (1 / 10 : ℝ))
    (hn13 : (64 : ℝ) < (n : ℝ) ^ (1 / 3 : ℝ))
    (hsmin_ge_val : (n : ℝ) ^ (3 / 4 : ℝ) / 32 ≤ (smin : ℝ))
    (htd_le : (t : ℝ) * (d : ℝ) ≤ 6 * Real.log (n : ℝ))
    (hOm_posR : (0 : ℝ) < (Fintype.card (LayerOmega (n := n) s d) : ℝ)) :
    ((Finset.univ.filter (fun ω : LayerOmega (n := n) s d => ∃ S : Finset (Fin n),
      2 ≤ S.card ∧ (S.card : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) ∧
      20 * S.card ≤ (Finset.univ.filter (fun tr : LayerIdx (n := n) s d =>
        tr.1.1 ∈ S ∧ (ω tr).1 ∈ S)).card)).card : ℝ) <
      (1 / 4 : ℝ) * (Fintype.card (LayerOmega (n := n) s d) : ℝ) := by
  let BadB : Finset (LayerOmega (n := n) s d) :=
    Finset.univ.filter (fun ω => ∃ S : Finset (Fin n),
      2 ≤ S.card ∧ (S.card : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) ∧
      20 * S.card ≤ (Finset.univ.filter (fun tr : LayerIdx (n := n) s d =>
        tr.1.1 ∈ S ∧ (ω tr).1 ∈ S)).card)
  change (BadB.card : ℝ) < _
  let Mmax : ℕ := Nat.floor ((n : ℝ) ^ (2 / 3 : ℝ))
  let Ms := Finset.Icc 2 Mmax
  have hcoverB : BadB ⊆ Ms.biUnion (fun m =>
      ((Finset.univ : Finset (Fin n)).powersetCard m).biUnion (fun S =>
        Finset.univ.filter (fun ω : LayerOmega (n := n) s d =>
          20 * m ≤ (Finset.univ.filter (fun tr : LayerIdx (n := n) s d =>
            tr.1.1 ∈ S ∧ tr.2.1 ∈ (Finset.univ : Finset (Fin t)) ∧ (ω tr).1 ∈ S)).card))) := by
    intro ω hω
    simp only [BadB, Finset.mem_filter, Finset.mem_univ, true_and] at hω
    obtain ⟨S, hS2, hSm, hhits⟩ := hω
    refine Finset.mem_biUnion.mpr ⟨S.card, Finset.mem_Icc.mpr ⟨hS2, Nat.le_floor hSm⟩, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, rfl⟩, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    convert hhits using 2
  have hbase_small : (n : ℝ) * (32 * Real.log (n : ℝ) * (n : ℝ) ^ (-(1 / 12 : ℝ))) ^ 20 ≤
      (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have hlog_tiny : Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 1000 : ℝ) * 1000 := by
      have := log_le_rpow_div_self hn_pos (by norm_num : (0 : ℝ) < 1 / 1000)
      linarith
    have h32 : 32 * Real.log (n : ℝ) * (n : ℝ) ^ (-(1 / 12 : ℝ)) ≤
        (32 * 1000) * (n : ℝ) ^ (1 / 1000 - 1 / 12 : ℝ) := by
      have hadd : (n : ℝ) ^ (1 / 1000 - 1 / 12 : ℝ) =
          (n : ℝ) ^ (1 / 1000 : ℝ) * (n : ℝ) ^ (-(1 / 12 : ℝ)) := by
        rw [← Real.rpow_add hn_pos]; ring_nf
      rw [hadd]
      calc
        32 * Real.log (n : ℝ) * (n : ℝ) ^ (-(1 / 12 : ℝ))
          ≤ 32 * ((n : ℝ) ^ (1 / 1000 : ℝ) * 1000) * (n : ℝ) ^ (-(1 / 12 : ℝ)) := by gcongr
        _ = (32 * 1000) * ((n : ℝ) ^ (1 / 1000 : ℝ) * (n : ℝ) ^ (-(1 / 12 : ℝ))) := by ring
    have hpow20 : (32 * Real.log (n : ℝ) * (n : ℝ) ^ (-(1 / 12 : ℝ))) ^ 20 ≤
        (32 * 1000 : ℝ) ^ 20 * (n : ℝ) ^ (20 * (1 / 1000 - 1 / 12 : ℝ)) := by
      calc
        _ ≤ ((32 * 1000) * (n : ℝ) ^ (1 / 1000 - 1 / 12 : ℝ)) ^ 20 :=
            pow_le_pow_left₀ (by positivity) h32 20
        _ = (32 * 1000 : ℝ) ^ 20 * ((n : ℝ) ^ (1 / 1000 - 1 / 12 : ℝ)) ^ 20 := mul_pow _ _ _
        _ = (32 * 1000 : ℝ) ^ 20 * (n : ℝ) ^ (20 * (1 / 1000 - 1 / 12 : ℝ)) := by
            rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le]; norm_num
    have hconst_le : (32 * 1000 : ℝ) ^ 20 ≤ (n : ℝ) ^ (1 / 10 : ℝ) := by
      have h1 : (32 * 1000 : ℝ) ^ 20 ≤ (1000 : ℝ) ^ 20 * 10 ^ 40 := by norm_num
      exact h1.trans hn10.le
    have hexp_le : (n : ℝ) * ((n : ℝ) ^ (1 / 10 : ℝ) * (n : ℝ) ^ (20 * (1 / 1000 - 1 / 12 : ℝ))) ≤
        (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      calc
        (n : ℝ) * ((n : ℝ) ^ (1 / 10 : ℝ) * (n : ℝ) ^ (20 * (1 / 1000 - 1 / 12 : ℝ)))
          = (n : ℝ) ^ (1 : ℝ) * ((n : ℝ) ^ (1 / 10 : ℝ) * (n : ℝ) ^ (20 * (1 / 1000 - 1 / 12 : ℝ))) := by
              rw [Real.rpow_one]
        _ = (n : ℝ) ^ ((1 : ℝ) + ((1 / 10 : ℝ) + 20 * (1 / 1000 - 1 / 12 : ℝ))) := by
              rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
        _ ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    calc
      (n : ℝ) * (32 * Real.log (n : ℝ) * (n : ℝ) ^ (-(1 / 12 : ℝ))) ^ 20
        ≤ (n : ℝ) * ((32 * 1000 : ℝ) ^ 20 * (n : ℝ) ^ (20 * (1 / 1000 - 1 / 12 : ℝ))) := by gcongr
      _ ≤ (n : ℝ) * ((n : ℝ) ^ (1 / 10 : ℝ) * (n : ℝ) ^ (20 * (1 / 1000 - 1 / 12 : ℝ))) := by gcongr
      _ ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := hexp_le
  have hterm_m : ∀ m ∈ Ms,
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
        ((Finset.univ.filter (fun ω : LayerOmega (n := n) s d =>
          20 * m ≤ (Finset.univ.filter (fun tr : LayerIdx (n := n) s d =>
            tr.1.1 ∈ S ∧ tr.2.1 ∈ (Finset.univ : Finset (Fin t)) ∧ (ω tr).1 ∈ S)).card)).card : ℝ) ≤
      (Fintype.card (LayerOmega (n := n) s d) : ℝ) * (n : ℝ) ^ (-(1 : ℝ)) := by
    intro m hm
    obtain ⟨hm2, hmM⟩ := Finset.mem_Icc.mp hm
    have hm_le_n23 : (m : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) :=
      (Nat.cast_le.mpr hmM).trans (Nat.floor_le (by positivity))
    have hS_bound : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
        ((Finset.univ.filter (fun ω : LayerOmega (n := n) s d =>
          20 * m ≤ (Finset.univ.filter (fun tr : LayerIdx (n := n) s d =>
            tr.1.1 ∈ S ∧ tr.2.1 ∈ (Finset.univ : Finset (Fin t)) ∧ (ω tr).1 ∈ S)).card)).card : ℝ) ≤
        (Fintype.card (LayerOmega (n := n) s d) : ℝ) *
          (((m * t * d).choose (20 * m) : ℕ) : ℝ) * ((m : ℝ) / (smin : ℝ)) ^ (20 * m) := by
      intro S hS
      have hScard : S.card = m := (Finset.mem_powersetCard.mp hS).2
      have h := card_filter_hits_le (d := d) s hsum_le hs_pos S Finset.univ (20 * m) (q := (m : ℝ) / (smin : ℝ))
        (by positivity) (fun i _ => by
          have h1 : ((S ∩ layerSet (n := n) s i).card : ℝ) ≤ (m : ℝ) := by
            rw [← hScard]; exact_mod_cast Finset.card_le_card Finset.inter_subset_left
          have h2 : (smin : ℝ) ≤ (s i : ℝ) := by exact_mod_cast hs_ge_smin i
          exact div_le_div₀ (by positivity) h1 (Nat.cast_pos.mpr hsmin_pos) h2)
      simpa [hScard] using h
    have hchoose_n : ((n.choose m : ℕ) : ℝ) ≤ (n : ℝ) ^ m := by
      have h1 : n.choose m ≤ n ^ m := (Nat.choose_le_descFactorial n m).trans (Nat.descFactorial_le_pow n m)
      exact_mod_cast h1
    have hchoose_20m : (((m * t * d).choose (20 * m) : ℕ) : ℝ) ≤ (Real.log (n : ℝ)) ^ (20 * m) := by
      have h1 := choose_le_exp_div_pow (m * t * d) (20 * m) (by omega)
      have hbase : Real.exp 1 * ((m * t * d : ℕ) : ℝ) / ((20 * m : ℕ) : ℝ) ≤ Real.log (n : ℝ) := by
        have he3 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
        have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
        push_cast
        rw [div_le_iff₀ (by positivity)]
        calc
          Real.exp 1 * ((m : ℝ) * (t : ℝ) * (d : ℝ))
            ≤ 3 * ((m : ℝ) * (6 * Real.log (n : ℝ))) := by
              have : (m : ℝ) * (t : ℝ) * (d : ℝ) = (m : ℝ) * ((t : ℝ) * (d : ℝ)) := by ring
              rw [this]; gcongr
          _ = 18 * (m : ℝ) * Real.log (n : ℝ) := by ring
          _ ≤ Real.log (n : ℝ) * (20 * (m : ℝ)) := by nlinarith
      exact h1.trans (pow_le_pow_left₀ (by positivity) hbase _)
    have hratio_n : (m : ℝ) / (smin : ℝ) ≤ 32 * (n : ℝ) ^ (-(1 / 12 : ℝ)) := by
      have h1 : (m : ℝ) / (smin : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) ^ (3 / 4 : ℝ) / 32) :=
        div_le_div₀ (by positivity) hm_le_n23 (by positivity) hsmin_ge_val
      have h2 : (n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) ^ (3 / 4 : ℝ) / 32) = 32 * (n : ℝ) ^ (-(1 / 12 : ℝ)) := by
        rw [div_div_eq_mul_div, mul_comm, mul_div_assoc, ← Real.rpow_sub hn_pos]; norm_num
      linarith
    have hpow_m : (n : ℝ) ^ m * (Real.log (n : ℝ)) ^ (20 * m) * ((m : ℝ) / (smin : ℝ)) ^ (20 * m) ≤
        (n : ℝ) ^ (-(1 : ℝ)) := by
      have hstep : (Real.log (n : ℝ)) ^ (20 * m) * ((m : ℝ) / (smin : ℝ)) ^ (20 * m) ≤
          (32 * Real.log (n : ℝ) * (n : ℝ) ^ (-(1 / 12 : ℝ))) ^ (20 * m) := by
        rw [← mul_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ _
        calc
          Real.log (n : ℝ) * ((m : ℝ) / (smin : ℝ))
            ≤ Real.log (n : ℝ) * (32 * (n : ℝ) ^ (-(1 / 12 : ℝ))) := by gcongr
          _ = 32 * Real.log (n : ℝ) * (n : ℝ) ^ (-(1 / 12 : ℝ)) := by ring
      have h1 : (n : ℝ) ^ m * (Real.log (n : ℝ)) ^ (20 * m) * ((m : ℝ) / (smin : ℝ)) ^ (20 * m) ≤
          ((n : ℝ) * (32 * Real.log (n : ℝ) * (n : ℝ) ^ (-(1 / 12 : ℝ))) ^ 20) ^ m := by
        calc
          (n : ℝ) ^ m * (Real.log (n : ℝ)) ^ (20 * m) * ((m : ℝ) / (smin : ℝ)) ^ (20 * m)
            = (n : ℝ) ^ m * ((Real.log (n : ℝ)) ^ (20 * m) * ((m : ℝ) / (smin : ℝ)) ^ (20 * m)) := by ring
          _ ≤ (n : ℝ) ^ m * (32 * Real.log (n : ℝ) * (n : ℝ) ^ (-(1 / 12 : ℝ))) ^ (20 * m) := by gcongr
          _ = ((n : ℝ) * (32 * Real.log (n : ℝ) * (n : ℝ) ^ (-(1 / 12 : ℝ))) ^ 20) ^ m := by
              rw [pow_mul, ← mul_pow]
      have h2 : ((n : ℝ) * (32 * Real.log (n : ℝ) * (n : ℝ) ^ (-(1 / 12 : ℝ))) ^ 20) ^ m ≤
          ((n : ℝ) ^ (-(1 / 2 : ℝ))) ^ m := pow_le_pow_left₀ (by positivity) hbase_small m
      have h3 : ((n : ℝ) ^ (-(1 / 2 : ℝ))) ^ m ≤ (n : ℝ) ^ (-(1 : ℝ)) := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le]
        apply Real.rpow_le_rpow_of_exponent_le (by linarith)
        have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
        linarith
      exact h1.trans (h2.trans h3)
    calc
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
          ((Finset.univ.filter (fun ω : LayerOmega (n := n) s d =>
            20 * m ≤ (Finset.univ.filter (fun tr : LayerIdx (n := n) s d =>
              tr.1.1 ∈ S ∧ tr.2.1 ∈ (Finset.univ : Finset (Fin t)) ∧ (ω tr).1 ∈ S)).card)).card : ℝ)
        ≤ ∑ _S ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
            ((Fintype.card (LayerOmega (n := n) s d) : ℝ) *
              (((m * t * d).choose (20 * m) : ℕ) : ℝ) * ((m : ℝ) / (smin : ℝ)) ^ (20 * m)) :=
          Finset.sum_le_sum hS_bound
      _ = (Fintype.card (LayerOmega (n := n) s d) : ℝ) *
            (((n.choose m : ℕ) : ℝ) * (((m * t * d).choose (20 * m) : ℕ) : ℝ) *
              ((m : ℝ) / (smin : ℝ)) ^ (20 * m)) := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ ≤ (Fintype.card (LayerOmega (n := n) s d) : ℝ) *
            ((n : ℝ) ^ m * (Real.log (n : ℝ)) ^ (20 * m) * ((m : ℝ) / (smin : ℝ)) ^ (20 * m)) := by gcongr
      _ ≤ (Fintype.card (LayerOmega (n := n) s d) : ℝ) * (n : ℝ) ^ (-(1 : ℝ)) := by gcongr
  have hBadB_sum : (BadB.card : ℝ) ≤
      ∑ _m ∈ Ms, ((Fintype.card (LayerOmega (n := n) s d) : ℝ) * (n : ℝ) ^ (-(1 : ℝ))) := by
    have h1 : BadB.card ≤ ∑ m ∈ Ms, ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
        (Finset.univ.filter (fun ω : LayerOmega (n := n) s d =>
          20 * m ≤ (Finset.univ.filter (fun tr : LayerIdx (n := n) s d =>
            tr.1.1 ∈ S ∧ tr.2.1 ∈ (Finset.univ : Finset (Fin t)) ∧ (ω tr).1 ∈ S)).card)).card := by
      calc
        BadB.card ≤ _ := (Finset.card_le_card hcoverB).trans Finset.card_biUnion_le
        _ ≤ _ := Finset.sum_le_sum (fun m _ => Finset.card_biUnion_le)
    have h1R : (BadB.card : ℝ) ≤ ∑ m ∈ Ms, ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
        ((Finset.univ.filter (fun ω : LayerOmega (n := n) s d =>
          20 * m ≤ (Finset.univ.filter (fun tr : LayerIdx (n := n) s d =>
            tr.1.1 ∈ S ∧ tr.2.1 ∈ (Finset.univ : Finset (Fin t)) ∧ (ω tr).1 ∈ S)).card)).card : ℝ) := by
      exact_mod_cast h1
    exact h1R.trans (Finset.sum_le_sum hterm_m)
  have hMs_card : (Ms.card : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by
    have hle : Ms.card ≤ Mmax := by rw [Nat.card_Icc]; omega
    exact (Nat.cast_le.mpr hle).trans (Nat.floor_le (by positivity))
  calc
    (BadB.card : ℝ) ≤ (Ms.card : ℝ) * ((Fintype.card (LayerOmega (n := n) s d) : ℝ) * (n : ℝ) ^ (-(1 : ℝ))) := by
      simpa [Finset.sum_const, nsmul_eq_mul] using hBadB_sum
    _ ≤ (n : ℝ) ^ (2 / 3 : ℝ) * ((Fintype.card (LayerOmega (n := n) s d) : ℝ) * (n : ℝ) ^ (-(1 : ℝ))) := by gcongr
    _ = ((n : ℝ) ^ (-(1 / 3 : ℝ))) * (Fintype.card (LayerOmega (n := n) s d) : ℝ) := by
      rw [mul_comm ((n : ℝ) ^ (2 / 3 : ℝ)), mul_assoc, ← Real.rpow_add hn_pos]; ring_nf
    _ < (1 / 4 : ℝ) * (Fintype.card (LayerOmega (n := n) s d) : ℝ) := by
      gcongr
      rw [Real.rpow_neg hn_pos.le, inv_lt_comm₀ (Real.rpow_pos_of_pos hn_pos _) (by norm_num)]
      linarith

open scoped Classical in
/-- Probability bound for `BadC` (large subsets hitting big layers too often). -/
private lemma alon_badC_bound {n t d R : ℕ} (s : Fin t → ℕ)
    (hsum_le : ∑ j : Fin t, s j ≤ n) (hs_pos : ∀ i : Fin t, 0 < s i)
    (hn_pos : (0 : ℝ) < (n : ℝ)) (hn_ge_100 : (100 : ℝ) ≤ (n : ℝ))
    (hsq40 : (40 : ℝ) ≤ √(Real.log (n : ℝ))) (hlog_ge : (1600 : ℝ) ≤ Real.log (n : ℝ))
    (hn13 : (64 : ℝ) < (n : ℝ) ^ (1 / 3 : ℝ))
    (hR_ge_exp : Real.exp √(Real.log (n : ℝ)) ≤ (R : ℝ)) (hR_gt8 : (8 : ℝ) < (R : ℝ))
    (htd_le : (t : ℝ) * (d : ℝ) ≤ 6 * Real.log (n : ℝ))
    (hOm_posR : (0 : ℝ) < (Fintype.card (LayerOmega (n := n) s d) : ℝ)) :
    ((Finset.univ.filter (fun ω : LayerOmega (n := n) s d => ∃ S : Finset (Fin n),
      (n : ℝ) ^ (2 / 3 : ℝ) < (S.card : ℝ) ∧
      4 * (S.card : ℝ) * √(Real.log n) + 1 ≤
        ((Finset.univ.filter (fun tr : LayerIdx (n := n) s d =>
          tr.1.1 ∈ S ∧ (S.card : ℝ) * (R : ℝ) < (s tr.2.1 : ℝ) ∧ (ω tr).1 ∈ S)).card : ℝ))).card : ℝ) <
      (1 / 4 : ℝ) * (Fintype.card (LayerOmega (n := n) s d) : ℝ) := by
  let BadC : Finset (LayerOmega (n := n) s d) :=
    Finset.univ.filter (fun ω => ∃ S : Finset (Fin n),
      (n : ℝ) ^ (2 / 3 : ℝ) < (S.card : ℝ) ∧
      4 * (S.card : ℝ) * √(Real.log n) + 1 ≤
        ((Finset.univ.filter (fun tr : LayerIdx (n := n) s d =>
          tr.1.1 ∈ S ∧ (S.card : ℝ) * (R : ℝ) < (s tr.2.1 : ℝ) ∧ (ω tr).1 ∈ S)).card : ℝ))
  change (BadC.card : ℝ) < _
  let Mmin : ℕ := Nat.floor ((n : ℝ) ^ (2 / 3 : ℝ)) + 1
  let Ms := Finset.Icc Mmin n
  have hcoverC : BadC ⊆ Ms.biUnion (fun m =>
      ((Finset.univ : Finset (Fin n)).powersetCard m).biUnion (fun S =>
        Finset.univ.filter (fun ω : LayerOmega (n := n) s d =>
          Nat.ceil (4 * (m : ℝ) * √(Real.log n)) ≤
            (Finset.univ.filter (fun tr : LayerIdx (n := n) s d =>
              tr.1.1 ∈ S ∧
              tr.2.1 ∈ (Finset.univ.filter (fun i : Fin t => (m : ℝ) * (R : ℝ) < (s i : ℝ))) ∧
              (ω tr).1 ∈ S)).card))) := by
    intro ω hω
    simp only [BadC, Finset.mem_filter, Finset.mem_univ, true_and] at hω
    obtain ⟨S, hSm, hhits⟩ := hω
    have hm_ge : Mmin ≤ S.card := by
      dsimp only [Mmin]
      have : Nat.floor ((n : ℝ) ^ (2 / 3 : ℝ)) < S.card := by
        rw [Nat.floor_lt (by positivity)]; exact hSm
      omega
    have hm_le : S.card ≤ n := by
      simpa [Fintype.card_fin] using Finset.card_le_univ S
    refine Finset.mem_biUnion.mpr ⟨S.card, Finset.mem_Icc.mpr ⟨hm_ge, hm_le⟩, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, rfl⟩, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hceil_le : (Nat.ceil (4 * (S.card : ℝ) * √(Real.log n)) : ℝ) ≤
        4 * (S.card : ℝ) * √(Real.log n) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    exact Nat.cast_le.mp (hceil_le.trans hhits)
  have h5sq : 5 * √(Real.log (n : ℝ)) ≤ Real.exp ((1 / 2 : ℝ) * √(Real.log (n : ℝ))) := by
    have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (1 / 2 : ℝ) * √(Real.log (n : ℝ)) by positivity) 3
    simp [Finset.sum_range_succ, Nat.factorial] at hsum
    nlinarith
  have hterm_m : ∀ m ∈ Ms,
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
        ((Finset.univ.filter (fun ω : LayerOmega (n := n) s d =>
          Nat.ceil (4 * (m : ℝ) * √(Real.log n)) ≤
            (Finset.univ.filter (fun tr : LayerIdx (n := n) s d =>
              tr.1.1 ∈ S ∧
              tr.2.1 ∈ (Finset.univ.filter (fun i : Fin t => (m : ℝ) * (R : ℝ) < (s i : ℝ))) ∧
              (ω tr).1 ∈ S)).card)).card : ℝ) ≤
      (Fintype.card (LayerOmega (n := n) s d) : ℝ) * (n : ℝ) ^ (-(2 : ℝ)) := by
    intro m hm
    obtain ⟨hm_ge, _⟩ := Finset.mem_Icc.mp hm
    have hm_ge2 : 2 ≤ m := by
      have h1 : (2 : ℝ) < (n : ℝ) ^ (2 / 3 : ℝ) := by
        have : (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) = (n : ℝ) ^ (2 / 3 : ℝ) := by
          rw [← Real.rpow_add hn_pos]; norm_num
        nlinarith
      have h2 : 2 ≤ Mmin := by
        dsimp only [Mmin]
        have : 2 ≤ Nat.floor ((n : ℝ) ^ (2 / 3 : ℝ)) := Nat.le_floor h1.le
        omega
      omega
    let I_big : Finset (Fin t) := Finset.univ.filter (fun i : Fin t => (m : ℝ) * (R : ℝ) < (s i : ℝ))
    let e₁ : ℕ := Nat.ceil (4 * (m : ℝ) * √(Real.log n))
    have he₁_ge : 4 * (m : ℝ) * √(Real.log n) ≤ (e₁ : ℝ) := Nat.le_ceil _
    have he₁_pos : 0 < e₁ := by
      have : (0 : ℝ) < (e₁ : ℝ) := by positivity
      exact_mod_cast this
    have hS_bound : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
        ((Finset.univ.filter (fun ω : LayerOmega (n := n) s d =>
          e₁ ≤ (Finset.univ.filter (fun tr : LayerIdx (n := n) s d =>
            tr.1.1 ∈ S ∧ tr.2.1 ∈ I_big ∧ (ω tr).1 ∈ S)).card)).card : ℝ) ≤
        (Fintype.card (LayerOmega (n := n) s d) : ℝ) *
          (((m * t * d).choose e₁ : ℕ) : ℝ) * (Real.exp (-√(Real.log n))) ^ e₁ := by
      intro S hS
      have hScard : S.card = m := (Finset.mem_powersetCard.mp hS).2
      have h := card_filter_hits_le (d := d) s hsum_le hs_pos S I_big e₁ (q := Real.exp (-√(Real.log n)))
        (Real.exp_pos _).le (fun i hi => by
          have hi_gt : (m : ℝ) * (R : ℝ) < (s i : ℝ) := (Finset.mem_filter.mp hi).2
          have h1 : ((S ∩ layerSet (n := n) s i).card : ℝ) ≤ (m : ℝ) := by
            rw [← hScard]; exact_mod_cast Finset.card_le_card Finset.inter_subset_left
          have h2 : (m : ℝ) / (s i : ℝ) ≤ 1 / (R : ℝ) := by
            rw [div_le_div_iff₀ (Nat.cast_pos.mpr (hs_pos i)) (by linarith)]
            linarith
          have h3 : 1 / (R : ℝ) ≤ Real.exp (-√(Real.log n)) := by
            rw [Real.exp_neg, one_div]
            exact inv_anti₀ (Real.exp_pos _) hR_ge_exp
          exact (div_le_div_of_nonneg_right h1 (Nat.cast_nonneg _)).trans (h2.trans h3))
      have hI_le : I_big.card ≤ t := by
        simpa [Fintype.card_fin] using Finset.card_le_univ I_big
      have hch : (S.card * I_big.card * d).choose e₁ ≤ (m * t * d).choose e₁ := by
        apply Nat.choose_le_choose
        rw [hScard]; gcongr
      calc
        _ ≤ (Fintype.card (LayerOmega (n := n) s d) : ℝ) *
              (((S.card * I_big.card * d).choose e₁ : ℕ) : ℝ) * (Real.exp (-√(Real.log n))) ^ e₁ := h
        _ ≤ (Fintype.card (LayerOmega (n := n) s d) : ℝ) *
              (((m * t * d).choose e₁ : ℕ) : ℝ) * (Real.exp (-√(Real.log n))) ^ e₁ := by gcongr
    have hchoose_e1 : (((m * t * d).choose e₁ : ℕ) : ℝ) ≤ (5 * √(Real.log (n : ℝ))) ^ e₁ := by
      have h1 := choose_le_exp_div_pow (m * t * d) e₁ he₁_pos
      have hbase : Real.exp 1 * ((m * t * d : ℕ) : ℝ) / (e₁ : ℝ) ≤ 5 * √(Real.log (n : ℝ)) := by
        have he3 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
        push_cast
        rw [div_le_iff₀ (Nat.cast_pos.mpr he₁_pos)]
        have hsq2 : √(Real.log (n : ℝ)) * √(Real.log (n : ℝ)) = Real.log (n : ℝ) :=
          Real.mul_self_sqrt (by linarith)
        calc
          Real.exp 1 * ((m : ℝ) * (t : ℝ) * (d : ℝ))
            ≤ 3 * ((m : ℝ) * (6 * Real.log (n : ℝ))) := by
              have : (m : ℝ) * (t : ℝ) * (d : ℝ) = (m : ℝ) * ((t : ℝ) * (d : ℝ)) := by ring
              rw [this]; gcongr
          _ = 18 * (m : ℝ) * (√(Real.log (n : ℝ)) * √(Real.log (n : ℝ))) := by rw [hsq2]; ring
          _ ≤ 5 * √(Real.log (n : ℝ)) * (4 * (m : ℝ) * √(Real.log (n : ℝ))) := by nlinarith
          _ ≤ 5 * √(Real.log (n : ℝ)) * (e₁ : ℝ) := by gcongr
      exact h1.trans (pow_le_pow_left₀ (by positivity) hbase _)
    have hchoose_n : ((n.choose m : ℕ) : ℝ) ≤ (n : ℝ) ^ m := by
      have h1 : n.choose m ≤ n ^ m := (Nat.choose_le_descFactorial n m).trans (Nat.descFactorial_le_pow n m)
      exact_mod_cast h1
    have hprod_e1 : (n : ℝ) ^ m * (5 * √(Real.log (n : ℝ))) ^ e₁ * (Real.exp (-√(Real.log n))) ^ e₁ ≤
        (n : ℝ) ^ (-(2 : ℝ)) := by
      have h1 : (5 * √(Real.log (n : ℝ))) * Real.exp (-√(Real.log n)) ≤
          Real.exp (-(1 / 2 : ℝ) * √(Real.log n)) := by
        calc
          5 * √(Real.log (n : ℝ)) * Real.exp (-√(Real.log n))
            ≤ Real.exp ((1 / 2 : ℝ) * √(Real.log n)) * Real.exp (-√(Real.log n)) := by gcongr
          _ = Real.exp (-(1 / 2 : ℝ) * √(Real.log n)) := by rw [← Real.exp_add]; ring_nf
      have h2 : (5 * √(Real.log (n : ℝ))) ^ e₁ * (Real.exp (-√(Real.log n))) ^ e₁ ≤
          Real.exp (-2 * (m : ℝ) * Real.log (n : ℝ)) := by
        rw [← mul_pow]
        calc
          (5 * √(Real.log (n : ℝ)) * Real.exp (-√(Real.log n))) ^ e₁
            ≤ (Real.exp (-(1 / 2 : ℝ) * √(Real.log n))) ^ e₁ := pow_le_pow_left₀ (by positivity) h1 e₁
          _ = Real.exp ((e₁ : ℝ) * (-(1 / 2 : ℝ) * √(Real.log n))) := (Real.exp_nat_mul _ e₁).symm
          _ ≤ Real.exp (-2 * (m : ℝ) * Real.log (n : ℝ)) := by
              apply Real.exp_le_exp.mpr
              have hsq2 : √(Real.log (n : ℝ)) * √(Real.log (n : ℝ)) = Real.log (n : ℝ) :=
                Real.mul_self_sqrt (by linarith)
              nlinarith
      have h3 : (n : ℝ) ^ m = Real.exp ((m : ℝ) * Real.log (n : ℝ)) := by
        rw [Real.exp_nat_mul, Real.exp_log hn_pos]
      calc
        (n : ℝ) ^ m * (5 * √(Real.log (n : ℝ))) ^ e₁ * (Real.exp (-√(Real.log n))) ^ e₁
          = (n : ℝ) ^ m * ((5 * √(Real.log (n : ℝ))) ^ e₁ * (Real.exp (-√(Real.log n))) ^ e₁) := by ring
        _ ≤ Real.exp ((m : ℝ) * Real.log (n : ℝ)) * Real.exp (-2 * (m : ℝ) * Real.log (n : ℝ)) := by
            rw [h3]; gcongr
        _ = Real.exp (-(m : ℝ) * Real.log (n : ℝ)) := by rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (-2 * Real.log (n : ℝ)) := by
            apply Real.exp_le_exp.mpr
            have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge2
            nlinarith
        _ = (n : ℝ) ^ (-(2 : ℝ)) := by
            rw [Real.rpow_def_of_pos hn_pos]; ring_nf
    calc
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
          ((Finset.univ.filter (fun ω : LayerOmega (n := n) s d =>
            e₁ ≤ (Finset.univ.filter (fun tr : LayerIdx (n := n) s d =>
              tr.1.1 ∈ S ∧ tr.2.1 ∈ I_big ∧ (ω tr).1 ∈ S)).card)).card : ℝ)
        ≤ ∑ _S ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
            ((Fintype.card (LayerOmega (n := n) s d) : ℝ) *
              (((m * t * d).choose e₁ : ℕ) : ℝ) * (Real.exp (-√(Real.log n))) ^ e₁) :=
          Finset.sum_le_sum hS_bound
      _ = (Fintype.card (LayerOmega (n := n) s d) : ℝ) *
            (((n.choose m : ℕ) : ℝ) * (((m * t * d).choose e₁ : ℕ) : ℝ) *
              (Real.exp (-√(Real.log n))) ^ e₁) := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ ≤ (Fintype.card (LayerOmega (n := n) s d) : ℝ) *
            ((n : ℝ) ^ m * (5 * √(Real.log (n : ℝ))) ^ e₁ * (Real.exp (-√(Real.log n))) ^ e₁) := by gcongr
      _ ≤ (Fintype.card (LayerOmega (n := n) s d) : ℝ) * (n : ℝ) ^ (-(2 : ℝ)) := by gcongr
  have hBadC_sum : (BadC.card : ℝ) ≤
      ∑ _m ∈ Ms, ((Fintype.card (LayerOmega (n := n) s d) : ℝ) * (n : ℝ) ^ (-(2 : ℝ))) := by
    have h1 : BadC.card ≤ ∑ m ∈ Ms, ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
        (Finset.univ.filter (fun ω : LayerOmega (n := n) s d =>
          Nat.ceil (4 * (m : ℝ) * √(Real.log n)) ≤
            (Finset.univ.filter (fun tr : LayerIdx (n := n) s d =>
              tr.1.1 ∈ S ∧
              tr.2.1 ∈ (Finset.univ.filter (fun i : Fin t => (m : ℝ) * (R : ℝ) < (s i : ℝ))) ∧
              (ω tr).1 ∈ S)).card)).card := by
      calc
        BadC.card ≤ _ := (Finset.card_le_card hcoverC).trans Finset.card_biUnion_le
        _ ≤ _ := Finset.sum_le_sum (fun m _ => Finset.card_biUnion_le)
    have h1R : (BadC.card : ℝ) ≤ ∑ m ∈ Ms, ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
        ((Finset.univ.filter (fun ω : LayerOmega (n := n) s d =>
          Nat.ceil (4 * (m : ℝ) * √(Real.log n)) ≤
            (Finset.univ.filter (fun tr : LayerIdx (n := n) s d =>
              tr.1.1 ∈ S ∧
              tr.2.1 ∈ (Finset.univ.filter (fun i : Fin t => (m : ℝ) * (R : ℝ) < (s i : ℝ))) ∧
              (ω tr).1 ∈ S)).card)).card : ℝ) := by
      exact_mod_cast h1
    exact h1R.trans (Finset.sum_le_sum hterm_m)
  have hMs_card : (Ms.card : ℝ) ≤ (n : ℝ) := by
    have hle : Ms.card ≤ n := by rw [Nat.card_Icc]; omega
    exact_mod_cast hle
  calc
    (BadC.card : ℝ) ≤ (Ms.card : ℝ) * ((Fintype.card (LayerOmega (n := n) s d) : ℝ) * (n : ℝ) ^ (-(2 : ℝ))) := by
      simpa [Finset.sum_const, nsmul_eq_mul] using hBadC_sum
    _ ≤ (n : ℝ) * ((Fintype.card (LayerOmega (n := n) s d) : ℝ) * (n : ℝ) ^ (-(2 : ℝ))) := by gcongr
    _ = ((n : ℝ) ^ (-(1 : ℝ))) * (Fintype.card (LayerOmega (n := n) s d) : ℝ) := by
      have hmul : (n : ℝ) * (n : ℝ) ^ (-(2 : ℝ)) = (n : ℝ) ^ (-(1 : ℝ)) := by
        calc
          (n : ℝ) * (n : ℝ) ^ (-(2 : ℝ))
            = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(2 : ℝ)) := by rw [Real.rpow_one]
          _ = (n : ℝ) ^ ((1 : ℝ) + -(2 : ℝ)) := (Real.rpow_add hn_pos _ _).symm
          _ = (n : ℝ) ^ (-(1 : ℝ)) := by norm_num
      calc
        (n : ℝ) * ((Fintype.card (LayerOmega (n := n) s d) : ℝ) * (n : ℝ) ^ (-(2 : ℝ)))
          = ((n : ℝ) * (n : ℝ) ^ (-(2 : ℝ))) * (Fintype.card (LayerOmega (n := n) s d) : ℝ) := by ring
        _ = ((n : ℝ) ^ (-(1 : ℝ))) * (Fintype.card (LayerOmega (n := n) s d) : ℝ) := by rw [hmul]
    _ < (1 / 4 : ℝ) * (Fintype.card (LayerOmega (n := n) s d) : ℝ) := by
      gcongr
      rw [Real.rpow_neg_one, inv_lt_comm₀ hn_pos (by norm_num)]
      linarith

open scoped Classical in
private lemma alon_exists_good_omega {n t d smin R : ℕ} (s : Fin t → ℕ)
    (hsum_le : ∑ j : Fin t, s j ≤ n)
    (hsmin_pos : 0 < smin)
    (hs_ge_smin : ∀ i : Fin t, smin ≤ s i)
    (hs_pos : ∀ i : Fin t, 0 < s i)
    (hn_pos : (0 : ℝ) < (n : ℝ))
    (hn_ge_100 : (100 : ℝ) ≤ (n : ℝ))
    (hsq40 : (40 : ℝ) ≤ √(Real.log (n : ℝ)))
    (hlog_ge : (1600 : ℝ) ≤ Real.log (n : ℝ))
    (hn14 : (10 ^ 10 : ℝ) < (n : ℝ) ^ (1 / 4 : ℝ))
    (hn10 : ((1000 : ℝ) ^ 20 * 10 ^ 40) < (n : ℝ) ^ (1 / 10 : ℝ))
    (hn13 : (64 : ℝ) < (n : ℝ) ^ (1 / 3 : ℝ))
    (hsmin_ge_val : (n : ℝ) ^ (3 / 4 : ℝ) / 32 ≤ (smin : ℝ))
    (hR_ge_exp : Real.exp √(Real.log (n : ℝ)) ≤ (R : ℝ))
    (hR_gt8 : (8 : ℝ) < (R : ℝ))
    (htd_le : (t : ℝ) * (d : ℝ) ≤ 6 * Real.log (n : ℝ))
    (hd_le : (d : ℝ) ≤ 21 * √(Real.log (n : ℝ))) :
    ∃ ω : LayerOmega (n := n) s d,
      layerCollisions s ω < n ∧
      (∀ S : Finset (Fin n), 2 ≤ S.card → (S.card : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) →
        (Finset.univ.filter (fun tr : LayerIdx (n := n) s d =>
          tr.1.1 ∈ S ∧ (ω tr).1 ∈ S)).card < 20 * S.card) ∧
      (∀ S : Finset (Fin n), (n : ℝ) ^ (2 / 3 : ℝ) < (S.card : ℝ) →
        ((Finset.univ.filter (fun tr : LayerIdx (n := n) s d =>
          tr.1.1 ∈ S ∧ (S.card : ℝ) * (R : ℝ) < (s tr.2.1 : ℝ) ∧ (ω tr).1 ∈ S)).card : ℝ) <
        4 * (S.card : ℝ) * √(Real.log n) + 1) := by
  have hOm_pos : 0 < Fintype.card (LayerOmega (n := n) s d) := by
    have : ∀ tr : LayerIdx (n := n) s d, Nonempty (LayerTarget (n := n) s d tr) := fun tr => by
      have hcard : 0 < (layerSet (n := n) s tr.2.1).card := by
        rw [layerSet_card s hsum_le tr.2.1]; exact hs_pos tr.2.1
      obtain ⟨v, hv⟩ := Finset.card_pos.mp hcard
      exact ⟨⟨v, hv⟩⟩
    exact Fintype.card_pos
  have hOm_posR : (0 : ℝ) < (Fintype.card (LayerOmega (n := n) s d) : ℝ) := Nat.cast_pos.mpr hOm_pos
  let BadA : Finset (LayerOmega (n := n) s d) :=
    Finset.univ.filter (fun ω => n ≤ layerCollisions s ω)
  let BadB : Finset (LayerOmega (n := n) s d) :=
    Finset.univ.filter (fun ω => ∃ S : Finset (Fin n),
      2 ≤ S.card ∧ (S.card : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) ∧
      20 * S.card ≤ (Finset.univ.filter (fun tr : LayerIdx (n := n) s d =>
        tr.1.1 ∈ S ∧ (ω tr).1 ∈ S)).card)
  let BadC : Finset (LayerOmega (n := n) s d) :=
    Finset.univ.filter (fun ω => ∃ S : Finset (Fin n),
      (n : ℝ) ^ (2 / 3 : ℝ) < (S.card : ℝ) ∧
      4 * (S.card : ℝ) * √(Real.log n) + 1 ≤
        ((Finset.univ.filter (fun tr : LayerIdx (n := n) s d =>
          tr.1.1 ∈ S ∧ (S.card : ℝ) * (R : ℝ) < (s tr.2.1 : ℝ) ∧ (ω tr).1 ∈ S)).card : ℝ))
  have hBadA : (BadA.card : ℝ) < (1 / 4 : ℝ) * (Fintype.card (LayerOmega (n := n) s d) : ℝ) :=
    alon_badA_bound s hsum_le hsmin_pos hs_ge_smin hn_pos hlog_ge hn14 hsmin_ge_val htd_le hd_le hOm_posR
  have hBadB : (BadB.card : ℝ) < (1 / 4 : ℝ) * (Fintype.card (LayerOmega (n := n) s d) : ℝ) :=
    alon_badB_bound s hsum_le hsmin_pos hs_ge_smin hs_pos hn_pos hn_ge_100 hlog_ge hn10 hn13
      hsmin_ge_val htd_le hOm_posR
  have hBadC : (BadC.card : ℝ) < (1 / 4 : ℝ) * (Fintype.card (LayerOmega (n := n) s d) : ℝ) :=
    alon_badC_bound s hsum_le hs_pos hn_pos hn_ge_100 hsq40 hlog_ge hn13 hR_ge_exp hR_gt8 htd_le hOm_posR
  have hbad_lt : ((BadA ∪ BadB ∪ BadC).card : ℝ) < (Fintype.card (LayerOmega (n := n) s d) : ℝ) := by
    have hunion : ((BadA ∪ BadB ∪ BadC).card : ℝ) ≤ (BadA.card : ℝ) + (BadB.card : ℝ) + (BadC.card : ℝ) := by
      have h1 := (Finset.card_union_le (BadA ∪ BadB) BadC).trans
        (Nat.add_le_add_right (Finset.card_union_le BadA BadB) _)
      exact_mod_cast h1
    linarith
  have hgood_ex : ∃ ω : LayerOmega (n := n) s d, ω ∉ BadA ∪ BadB ∪ BadC := by
    by_contra hall
    push Not at hall
    have heq : BadA ∪ BadB ∪ BadC = Finset.univ := by
      ext ω
      simp only [Finset.mem_univ, iff_true]
      exact hall ω
    rw [heq, Finset.card_univ] at hbad_lt
    exact lt_irrefl _ hbad_lt
  obtain ⟨ω, hω⟩ := hgood_ex
  simp only [Finset.mem_union, not_or] at hω
  obtain ⟨⟨hA, hB⟩, hC⟩ := hω
  refine ⟨ω, ?_, ?_, ?_⟩
  · simp only [BadA, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hA
    exact hA
  · intro S hS2 hSm
    simp only [BadB, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and, not_le] at hB
    exact hB S hS2 hSm
  · intro S hSm
    simp only [BadC, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and, not_le] at hC
    exact hC S hSm

open scoped Classical in
/-- Alon [Al08] proved that for every $D>1$ and large $n$ there is a graph $G$ with $n$ vertices
and $\geq n\log n$ edges such that if $H$ is a $D$-balanced subgraph on $m$ vertices then $H$ has
$\ll m\sqrt{\log m}+\log D$ many edges. -/
theorem erdos_803.variants.alon :
    ∃ C : ℝ, ∀ D : ℝ, 1 < D → ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n),
      (n : ℝ) * log n ≤ G.edgeSet.ncard ∧
      ∀ H : G.Subgraph, IsBalanced H.coe D →
        (H.edgeSet.ncard : ℝ) ≤ C * (H.verts.ncard * √(log H.verts.ncard) + log D) := by
  refine ⟨200, fun D hD => ?_⟩
  have h_tendsto_nat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h_tendsto_log : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp h_tendsto_nat
  have h_tendsto_sqlog : Tendsto (fun n : ℕ => √(Real.log (n : ℝ))) atTop atTop :=
    (tendsto_atTop.mpr fun b => by
      filter_upwards [h_tendsto_log.eventually_ge_atTop ((max b 0) ^ 2)] with n hn
      have h1 : max b 0 ≤ √(Real.log (n : ℝ)) := by
        rw [← Real.sqrt_sq (le_max_right b 0)]
        exact Real.sqrt_le_sqrt hn
      exact (le_max_left b 0).trans h1)
  have h_ev1 : ∀ᶠ n : ℕ in atTop, (40 : ℝ) ≤ √(Real.log (n : ℝ)) :=
    h_tendsto_sqlog.eventually_ge_atTop 40
  have h_ev2 : ∀ᶠ n : ℕ in atTop, max 8 (32 * D) < Real.exp √(Real.log (n : ℝ)) :=
    (Real.tendsto_exp_atTop.comp h_tendsto_sqlog).eventually_gt_atTop (max 8 (32 * D))
  have h_ev_pow : ∀ (a : ℝ), 0 < a → ∀ (B : ℝ), ∀ᶠ n : ℕ in atTop, B < (n : ℝ) ^ a := by
    intro a ha B
    exact ((tendsto_rpow_atTop ha).comp h_tendsto_nat).eventually_gt_atTop B
  have h_ev3 : ∀ᶠ n : ℕ in atTop, (1600 : ℝ) < (n : ℝ) ^ (3 / 4 : ℝ) := h_ev_pow (3 / 4) (by norm_num) 1600
  have h_ev4 : ∀ᶠ n : ℕ in atTop, (10 ^ 10 : ℝ) < (n : ℝ) ^ (1 / 4 : ℝ) := h_ev_pow (1 / 4) (by norm_num) (10 ^ 10)
  have h_ev5 : ∀ᶠ n : ℕ in atTop, ((1000 : ℝ) ^ 20 * 10 ^ 40) < (n : ℝ) ^ (1 / 10 : ℝ) :=
    h_ev_pow (1 / 10) (by norm_num) ((1000 : ℝ) ^ 20 * 10 ^ 40)
  have h_ev6 : ∀ᶠ n : ℕ in atTop, (64 : ℝ) < (n : ℝ) ^ (1 / 3 : ℝ) := h_ev_pow (1 / 3) (by norm_num) 64
  filter_upwards [h_ev1, h_ev2, h_ev3, h_ev4, h_ev5, h_ev6] with n hsq40 hR_exp hn34 hn14 hn10 hn13
  have hlog_ge : (1600 : ℝ) ≤ Real.log (n : ℝ) := by
    have := mul_le_mul hsq40 hsq40 (by norm_num) (by linarith)
    have hnn : 0 ≤ Real.log (n : ℝ) := by
      by_contra hneg; push Not at hneg
      rw [Real.sqrt_eq_zero_of_nonpos hneg.le] at hsq40; linarith
    rw [Real.mul_self_sqrt hnn] at this
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    by_contra h0; push Not at h0
    have : n = 0 := by exact_mod_cast le_antisymm h0 (Nat.cast_nonneg n)
    subst this; simp at hlog_ge; linarith
  have hn_ge_100 : (100 : ℝ) ≤ (n : ℝ) := by
    have h1 : Real.exp 1600 ≤ (n : ℝ) := by rwa [← Real.le_log_iff_exp_le hn_pos]
    have h2 : (100 : ℝ) ≤ Real.exp 1600 := by
      have := Real.add_one_le_exp (1600 : ℝ); linarith
    exact h2.trans h1
  let R : ℕ := Nat.ceil (Real.exp √(Real.log (n : ℝ)))
  let t : ℕ := Nat.floor ((1 / 4 : ℝ) * √(Real.log (n : ℝ)))
  let d : ℕ := Nat.ceil (20 * √(Real.log (n : ℝ)))
  let s : Fin t → ℕ := fun i => Nat.floor ((n : ℝ) / (4 * (R : ℝ) ^ (i.1 + 1)))
  have hR_ge_exp : Real.exp √(Real.log (n : ℝ)) ≤ (R : ℝ) := Nat.le_ceil _
  have hR_le_exp1 : (R : ℝ) ≤ Real.exp √(Real.log (n : ℝ)) + 1 := by
    have := Nat.ceil_lt_add_one (Real.exp_pos √(Real.log (n : ℝ))).le
    linarith
  have hR_gt32D : 32 * D < (R : ℝ) := lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hR_exp) hR_ge_exp
  have hR_gt8 : (8 : ℝ) < (R : ℝ) := lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) hR_exp) hR_ge_exp
  have hR_ge4 : 4 ≤ R := by
    have : (4 : ℝ) < (R : ℝ) := by linarith
    exact_mod_cast this.le
  have ht_le : (t : ℝ) ≤ (1 / 4 : ℝ) * √(Real.log (n : ℝ)) := Nat.floor_le (by positivity)
  have ht_ge : (1 / 5 : ℝ) * √(Real.log (n : ℝ)) ≤ (t : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((1 / 4 : ℝ) * √(Real.log (n : ℝ)))
    linarith
  have hd_ge : 20 * √(Real.log (n : ℝ)) ≤ (d : ℝ) := Nat.le_ceil _
  have hd_le : (d : ℝ) ≤ 21 * √(Real.log (n : ℝ)) := by
    have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 20 * √(Real.log (n : ℝ)) by positivity)
    linarith
  have htd_le : (t : ℝ) * (d : ℝ) ≤ 6 * Real.log (n : ℝ) := by
    have h1 : (t : ℝ) * (d : ℝ) ≤ ((1 / 4 : ℝ) * √(Real.log (n : ℝ))) * (21 * √(Real.log (n : ℝ))) := by
      gcongr
    have h2 : √(Real.log (n : ℝ)) * √(Real.log (n : ℝ)) = Real.log (n : ℝ) :=
      Real.mul_self_sqrt (by linarith)
    nlinarith
  have hsum_half : ∑ j : Fin t, s j ≤ n / 2 := by
    have hsumR : (∑ j : Fin t, (s j : ℝ)) ≤ (n : ℝ) / 12 := by
      have hle_j : ∀ j : Fin t, (s j : ℝ) ≤ (n : ℝ) / 4 * ((1 / (R : ℝ)) ^ (j.1 + 1)) := by
        intro j
        have hfl : (s j : ℝ) ≤ (n : ℝ) / (4 * (R : ℝ) ^ (j.1 + 1)) := Nat.floor_le (by positivity)
        have heq : (n : ℝ) / (4 * (R : ℝ) ^ (j.1 + 1)) = (n : ℝ) / 4 * ((1 / (R : ℝ)) ^ (j.1 + 1)) := by
          rw [one_div, inv_pow, div_eq_mul_inv, mul_inv, ← mul_assoc]; ring
        linarith
      have hgeom : ∑ j : Fin t, (1 / (R : ℝ)) ^ (j.1 + 1) ≤ 1 / 3 := by
        have h1 : ∑ j : Fin t, (1 / (R : ℝ)) ^ (j.1 + 1) =
            (1 / (R : ℝ)) * ∑ k ∈ Finset.range t, (1 / (R : ℝ)) ^ k := by
          rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl (fun j _ => by ring)
        rw [h1, geom_sum_eq (by
          have : (1 / (R : ℝ)) < 1 := by rw [div_lt_one (by linarith)]; linarith
          exact ne_of_lt this)]
        have hR1 : (0 : ℝ) < 1 - 1 / (R : ℝ) := by
          have : 1 / (R : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
          linarith
        have hnn : (0 : ℝ) ≤ (1 / (R : ℝ)) ^ t := by positivity
        have hnum : ((1 / (R : ℝ)) ^ t - 1) / ((1 / (R : ℝ)) - 1) ≤ 1 / (1 - 1 / (R : ℝ)) := by
          have heq : ((1 / (R : ℝ)) ^ t - 1) / ((1 / (R : ℝ)) - 1) =
              (1 - (1 / (R : ℝ)) ^ t) / (1 - 1 / (R : ℝ)) := by
            rw [← neg_div_neg_eq]; ring
          rw [heq]
          exact div_le_div_of_nonneg_right (by linarith) hR1.le
        have hprod : (1 / (R : ℝ)) * (1 / (1 - 1 / (R : ℝ))) = 1 / ((R : ℝ) - 1) := by
          field_simp [(show (0 : ℝ) < (R : ℝ) by linarith).ne', (show (R : ℝ) - 1 ≠ 0 by linarith)]
        calc
          (1 / (R : ℝ)) * (((1 / (R : ℝ)) ^ t - 1) / ((1 / (R : ℝ)) - 1))
            ≤ (1 / (R : ℝ)) * (1 / (1 - 1 / (R : ℝ))) := by gcongr
          _ = 1 / ((R : ℝ) - 1) := hprod
          _ ≤ 1 / 3 := by
              rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      calc
        ∑ j : Fin t, (s j : ℝ) ≤ ∑ j : Fin t, ((n : ℝ) / 4 * (1 / (R : ℝ)) ^ (j.1 + 1)) :=
          Finset.sum_le_sum (fun j _ => hle_j j)
        _ = (n : ℝ) / 4 * ∑ j : Fin t, (1 / (R : ℝ)) ^ (j.1 + 1) := (Finset.mul_sum ..).symm
        _ ≤ (n : ℝ) / 4 * (1 / 3) := by gcongr
        _ = (n : ℝ) / 12 := by ring
    have : ((∑ j : Fin t, s j : ℕ) : ℝ) ≤ (n : ℝ) / 12 := by exact_mod_cast hsumR
    have h2 : (2 * (∑ j : Fin t, s j) : ℝ) ≤ (n : ℝ) := by linarith
    have h3 : 2 * ∑ j : Fin t, s j ≤ n := by exact_mod_cast h2
    omega
  have hsum_le : ∑ j : Fin t, s j ≤ n := hsum_half.trans (Nat.div_le_self n 2)
  have hRt_le : (R : ℝ) ^ t ≤ 3 * (n : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : (R : ℝ) ≤ Real.exp √(Real.log (n : ℝ)) * (1 + Real.exp (-√(Real.log (n : ℝ)))) := by
      rw [mul_add, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
      exact hR_le_exp1
    have h2 : 1 + Real.exp (-√(Real.log (n : ℝ))) ≤ Real.exp (Real.exp (-√(Real.log (n : ℝ)))) := by
      have := Real.add_one_le_exp (Real.exp (-√(Real.log (n : ℝ)))); linarith
    have h3 : (R : ℝ) ≤ Real.exp (√(Real.log (n : ℝ)) + Real.exp (-√(Real.log (n : ℝ)))) := by
      rw [Real.exp_add]
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)
    have h4 : (R : ℝ) ^ t ≤ Real.exp ((t : ℝ) * (√(Real.log (n : ℝ)) + Real.exp (-√(Real.log (n : ℝ))))) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) h3 t
    have h5 : (t : ℝ) * Real.exp (-√(Real.log (n : ℝ))) ≤ 1 := by
      have hle_exp : √(Real.log (n : ℝ)) ≤ Real.exp √(Real.log (n : ℝ)) := by
        have := Real.add_one_le_exp √(Real.log (n : ℝ)); linarith
      have hinv : √(Real.log (n : ℝ)) * Real.exp (-√(Real.log (n : ℝ))) ≤ 1 := by
        rw [Real.exp_neg]
        exact (mul_le_mul_of_nonneg_right hle_exp (by positivity)).trans
          (by rw [mul_inv_cancel₀ (Real.exp_pos _).ne'])
      nlinarith [Real.exp_pos (-√(Real.log (n : ℝ)))]
    have h6 : (t : ℝ) * √(Real.log (n : ℝ)) ≤ (1 / 4 : ℝ) * Real.log (n : ℝ) := by
      have hmul : (t : ℝ) * √(Real.log (n : ℝ)) ≤
          ((1 / 4 : ℝ) * √(Real.log (n : ℝ))) * √(Real.log (n : ℝ)) := by gcongr
      rw [mul_assoc, Real.mul_self_sqrt (by linarith)] at hmul
      exact hmul
    have h7 : Real.exp ((1 / 4 : ℝ) * Real.log (n : ℝ) + 1) = Real.exp 1 * (n : ℝ) ^ (1 / 4 : ℝ) := by
      rw [Real.exp_add, mul_comm (Real.exp _), Real.rpow_def_of_pos hn_pos, mul_comm (Real.log _)]
    have he3 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
    calc
      (R : ℝ) ^ t ≤ Real.exp ((t : ℝ) * (√(Real.log (n : ℝ)) + Real.exp (-√(Real.log (n : ℝ))))) := h4
      _ ≤ Real.exp ((1 / 4 : ℝ) * Real.log (n : ℝ) + 1) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp 1 * (n : ℝ) ^ (1 / 4 : ℝ) := h7
      _ ≤ 3 * (n : ℝ) ^ (1 / 4 : ℝ) := by gcongr
  have hsi_ge : ∀ i : Fin t, (n : ℝ) ^ (3 / 4 : ℝ) / 16 ≤ (s i : ℝ) := by
    intro i
    have hRpow : (R : ℝ) ^ (i.1 + 1) ≤ (R : ℝ) ^ t := pow_le_pow_right₀ (by linarith) i.2
    have hdiv_ge : (n : ℝ) ^ (3 / 4 : ℝ) / 12 ≤ (n : ℝ) / (4 * (R : ℝ) ^ (i.1 + 1)) := by
      have h1 : (n : ℝ) / (4 * (3 * (n : ℝ) ^ (1 / 4 : ℝ))) ≤ (n : ℝ) / (4 * (R : ℝ) ^ (i.1 + 1)) := by
        gcongr; exact hRpow.trans hRt_le
      have h2 : (n : ℝ) / (4 * (3 * (n : ℝ) ^ (1 / 4 : ℝ))) = (n : ℝ) ^ (3 / 4 : ℝ) / 12 := by
        have hpow_eq : (n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) = (n : ℝ) := by
          rw [← Real.rpow_add hn_pos]; norm_num
        field_simp [(Real.rpow_pos_of_pos hn_pos (1 / 4 : ℝ)).ne']; linarith
      linarith
    have hfl := Nat.lt_floor_add_one ((n : ℝ) / (4 * (R : ℝ) ^ (i.1 + 1)))
    change _ < (s i : ℝ) + 1 at hfl
    linarith
  let smin : ℕ := Nat.floor ((n : ℝ) ^ (3 / 4 : ℝ) / 16)
  have hsmin_ge_val : (n : ℝ) ^ (3 / 4 : ℝ) / 32 ≤ (smin : ℝ) := by
    have := Nat.lt_floor_add_one ((n : ℝ) ^ (3 / 4 : ℝ) / 16)
    change _ < (smin : ℝ) + 1 at this
    linarith
  have hsmin_pos : 0 < smin := by
    have : (1 : ℝ) < (smin : ℝ) := by linarith
    exact_mod_cast (by linarith : (0 : ℝ) < (smin : ℝ))
  have hs_ge_smin : ∀ i : Fin t, smin ≤ s i := by
    intro i
    have h1 : (smin : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) / 16 := Nat.floor_le (by positivity)
    exact_mod_cast h1.trans (hsi_ge i)
  have hs_pos : ∀ i : Fin t, 0 < s i := fun i => lt_of_lt_of_le hsmin_pos (hs_ge_smin i)
  have hdecay : ∀ i j : Fin t, i.1 < j.1 → ((R : ℝ) / 2) * (s j : ℝ) ≤ (s i : ℝ) := by
    intro i j hij
    have hR1 : (1 : ℝ) ≤ (R : ℝ) := by linarith
    have hj_le : (s j : ℝ) ≤ (n : ℝ) / (4 * (R : ℝ) ^ (j.1 + 1)) := Nat.floor_le (by positivity)
    have hRpow : (R : ℝ) ^ (i.1 + 2) ≤ (R : ℝ) ^ (j.1 + 1) := pow_le_pow_right₀ hR1 (by omega)
    have hj_le2 : (s j : ℝ) ≤ (n : ℝ) / (4 * (R : ℝ) ^ (i.1 + 1)) / (R : ℝ) := by
      have h1 : (n : ℝ) / (4 * (R : ℝ) ^ (j.1 + 1)) ≤ (n : ℝ) / (4 * (R : ℝ) ^ (i.1 + 2)) := by gcongr
      have h2 : (n : ℝ) / (4 * (R : ℝ) ^ (i.1 + 2)) = (n : ℝ) / (4 * (R : ℝ) ^ (i.1 + 1)) / (R : ℝ) := by
        rw [pow_succ]; field_simp [(show (0 : ℝ) < (R : ℝ) by linarith).ne']
      linarith
    have hi_ge_raw : (n : ℝ) / (4 * (R : ℝ) ^ (i.1 + 1)) / 2 ≤ (s i : ℝ) := by
      have hfl := Nat.lt_floor_add_one ((n : ℝ) / (4 * (R : ℝ) ^ (i.1 + 1)))
      change _ < (s i : ℝ) + 1 at hfl
      have hge2 : 2 ≤ (n : ℝ) / (4 * (R : ℝ) ^ (i.1 + 1)) := by
        have := hsi_ge i
        have hle := Nat.floor_le (show (0 : ℝ) ≤ (n : ℝ) / (4 * (R : ℝ) ^ (i.1 + 1)) by positivity)
        change (s i : ℝ) ≤ _ at hle
        linarith
      linarith
    have hmul : ((R : ℝ) / 2) * ((n : ℝ) / (4 * (R : ℝ) ^ (i.1 + 1)) / (R : ℝ)) =
        (n : ℝ) / (4 * (R : ℝ) ^ (i.1 + 1)) / 2 := by
      field_simp [(show (0 : ℝ) < (R : ℝ) by linarith).ne']
    calc
      ((R : ℝ) / 2) * (s j : ℝ)
        ≤ ((R : ℝ) / 2) * ((n : ℝ) / (4 * (R : ℝ) ^ (i.1 + 1)) / (R : ℝ)) := by gcongr
      _ = (n : ℝ) / (4 * (R : ℝ) ^ (i.1 + 1)) / 2 := hmul
      _ ≤ (s i : ℝ) := hi_ge_raw
  obtain ⟨ω, hA, hB, hC⟩ :=
    alon_exists_good_omega s hsum_le hsmin_pos hs_ge_smin hs_pos hn_pos hn_ge_100 hsq40 hlog_ge
      hn14 hn10 hn13 hsmin_ge_val hR_ge_exp hR_gt8 htd_le hd_le
  refine ⟨layeredGraph s ω, ?_, ?_⟩
  · have hcoll_lt : (layerCollisions s ω : ℝ) < (n : ℝ) := by exact_mod_cast hA
    have hbase_ge : (n : ℝ) / 2 ≤ ((baseSet (n := n) s).card : ℝ) := by
      rw [baseSet_card s hsum_le]
      have h2 : n ≤ 2 * (n - ∑ j : Fin t, s j) := by omega
      have h2R : (n : ℝ) ≤ 2 * ((n - ∑ j : Fin t, s j : ℕ) : ℝ) := by exact_mod_cast h2
      linarith
    have hed := layeredGraph_edges_add_collisions s ω
    have hedR : ((baseSet (n := n) s).card : ℝ) * (t : ℝ) * (d : ℝ) ≤
        ((layeredGraph s ω).edgeSet.ncard : ℝ) + (layerCollisions s ω : ℝ) := by exact_mod_cast hed
    have hprod_ge : 2 * (n : ℝ) * Real.log (n : ℝ) ≤ ((baseSet (n := n) s).card : ℝ) * (t : ℝ) * (d : ℝ) := by
      have hsq2 : √(Real.log (n : ℝ)) * √(Real.log (n : ℝ)) = Real.log (n : ℝ) :=
        Real.mul_self_sqrt (by linarith)
      have heq : 2 * (n : ℝ) * Real.log (n : ℝ) =
          ((n : ℝ) / 2) * ((1 / 5 : ℝ) * √(Real.log (n : ℝ))) * (20 * √(Real.log (n : ℝ))) := by
        calc
          2 * (n : ℝ) * Real.log (n : ℝ)
            = 2 * (n : ℝ) * (√(Real.log (n : ℝ)) * √(Real.log (n : ℝ))) := by rw [hsq2]
          _ = ((n : ℝ) / 2) * ((1 / 5 : ℝ) * √(Real.log (n : ℝ))) * (20 * √(Real.log (n : ℝ))) := by ring
      rw [heq]
      gcongr
    have hn_le_nlog : (n : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by
      have h1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by linarith
      simpa using mul_le_mul_of_nonneg_left h1 hn_pos.le
    linarith
  · intro H hbal
    exact alon_balanced_bound hD s hsum_le hR_gt32D hR_ge4 hdecay hd_le ω hB hC (by linarith) H hbal

/-! ### Section 4: Bipartite Subgraphs, Polynomial Regularization, and KST Cleaning -/

private structure BipSub {n : ℕ} (G : SimpleGraph (Fin n)) where
  A : Finset (Fin n)
  B : Finset (Fin n)
  disj : Disjoint A B
  H : SimpleGraph (Fin n)
  le_G : H ≤ G
  bip : ∀ u v, H.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)

open scoped Classical in
private noncomputable def BipSub.degA {n : ℕ} {G : SimpleGraph (Fin n)} (bg : BipSub G) (u : Fin n) : ℕ :=
  (bg.B.filter (bg.H.Adj u)).card

open scoped Classical in
private noncomputable def BipSub.degB {n : ℕ} {G : SimpleGraph (Fin n)} (bg : BipSub G) (v : Fin n) : ℕ :=
  (bg.A.filter (bg.H.Adj v)).card

open scoped Classical in
private noncomputable def BipSub.edgeCount {n : ℕ} {G : SimpleGraph (Fin n)} (bg : BipSub G) : ℕ :=
  ∑ u ∈ bg.A, bg.degA u

open scoped Classical in
private lemma BipSub.edgeCount_eq_sum_B {n : ℕ} {G : SimpleGraph (Fin n)} (bg : BipSub G) :
    bg.edgeCount = ∑ v ∈ bg.B, bg.degB v := by
  unfold BipSub.edgeCount BipSub.degA BipSub.degB
  have hL : ∑ u ∈ bg.A, (bg.B.filter (bg.H.Adj u)).card =
      ∑ u ∈ bg.A, ∑ v ∈ bg.B, (if bg.H.Adj u v then 1 else 0) :=
    Finset.sum_congr rfl (fun u _ => by rw [Finset.card_filter])
  have hR : ∑ v ∈ bg.B, (bg.A.filter (bg.H.Adj v)).card =
      ∑ v ∈ bg.B, ∑ u ∈ bg.A, (if bg.H.Adj u v then 1 else 0) :=
    Finset.sum_congr rfl (fun v _ => by
      rw [Finset.card_filter]
      exact Finset.sum_congr rfl (fun u _ => by simp [bg.H.adj_comm]))
  rw [hL, hR, Finset.sum_comm]

open scoped Classical in
private lemma BipSub.filter_union_of_mem_A {n : ℕ} {G : SimpleGraph (Fin n)} (bg : BipSub G)
    {u : Fin n} (hu : u ∈ bg.A) :
    (bg.A ∪ bg.B).filter (bg.H.Adj u) = bg.B.filter (bg.H.Adj u) := by
  ext v
  simp only [Finset.mem_filter, Finset.mem_union]
  constructor
  · rintro ⟨_, hadj⟩
    rcases bg.bip u v hadj with ⟨_, hvB⟩ | ⟨huB, _⟩
    · exact ⟨hvB, hadj⟩
    · exact False.elim (Finset.disjoint_left.mp bg.disj hu huB)
  · rintro ⟨hvB, hadj⟩
    exact ⟨Or.inr hvB, hadj⟩

open scoped Classical in
private lemma BipSub.filter_union_of_mem_B {n : ℕ} {G : SimpleGraph (Fin n)} (bg : BipSub G)
    {v : Fin n} (hv : v ∈ bg.B) :
    (bg.A ∪ bg.B).filter (bg.H.Adj v) = bg.A.filter (bg.H.Adj v) := by
  ext u
  simp only [Finset.mem_filter, Finset.mem_union]
  constructor
  · rintro ⟨_, hadj⟩
    rcases bg.bip v u hadj with ⟨hvA, _⟩ | ⟨_, huA⟩
    · exact False.elim (Finset.disjoint_left.mp bg.disj hvA hv)
    · exact ⟨huA, hadj⟩
  · rintro ⟨huA, hadj⟩
    exact ⟨Or.inl huA, hadj⟩

open scoped Classical in
private lemma BipSub.sum_deg_union {n : ℕ} {G : SimpleGraph (Fin n)} (bg : BipSub G) :
    ∑ v ∈ bg.A ∪ bg.B, ((bg.A ∪ bg.B).filter (bg.H.Adj v)).card = 2 * bg.edgeCount := by
  rw [Finset.sum_union bg.disj]
  have hA : ∑ u ∈ bg.A, ((bg.A ∪ bg.B).filter (bg.H.Adj u)).card = bg.edgeCount := by
    unfold BipSub.edgeCount BipSub.degA
    exact Finset.sum_congr rfl (fun u hu => by rw [bg.filter_union_of_mem_A hu])
  have hB : ∑ v ∈ bg.B, ((bg.A ∪ bg.B).filter (bg.H.Adj v)).card = bg.edgeCount := by
    rw [bg.edgeCount_eq_sum_B]
    unfold BipSub.degB
    exact Finset.sum_congr rfl (fun v hv => by rw [bg.filter_union_of_mem_B hv])
  omega

private def BipSub.swap {n : ℕ} {G : SimpleGraph (Fin n)} (bg : BipSub G) : BipSub G where
  A := bg.B
  B := bg.A
  disj := bg.disj.symm
  H := bg.H
  le_G := bg.le_G
  bip := fun u v h => (bg.bip u v h).symm

open scoped Classical in
private lemma BipSub.swap_edgeCount {n : ℕ} {G : SimpleGraph (Fin n)} (bg : BipSub G) :
    bg.swap.edgeCount = bg.edgeCount := by
  rw [bg.edgeCount_eq_sum_B]
  rfl

private def BipSub.restrict {n : ℕ} {G : SimpleGraph (Fin n)} (bg : BipSub G)
    (A' B' : Finset (Fin n)) (hA : A' ⊆ bg.A) (hB : B' ⊆ bg.B) : BipSub G where
  A := A'
  B := B'
  disj := Disjoint.mono hA hB bg.disj
  H :=
    { Adj := fun u v => ((u ∈ A' ∧ v ∈ B') ∨ (u ∈ B' ∧ v ∈ A')) ∧ bg.H.Adj u v
      symm := ⟨fun _ _ h => ⟨h.1.symm.imp And.symm And.symm, bg.H.adj_symm h.2⟩⟩
      loopless := ⟨fun _ h => bg.H.loopless.irrefl _ h.2⟩ }
  le_G := fun _ _ h => bg.le_G h.2
  bip := fun _ _ h => h.1

open scoped Classical in
private lemma BipSub.restrict_degA {n : ℕ} {G : SimpleGraph (Fin n)} (bg : BipSub G)
    {A' B' : Finset (Fin n)} (hA : A' ⊆ bg.A) (hB : B' ⊆ bg.B) {u : Fin n} (hu : u ∈ A') :
    (bg.restrict A' B' hA hB).degA u = (B'.filter (bg.H.Adj u)).card := by
  unfold BipSub.degA BipSub.restrict
  congr 1
  ext v
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hv, _, hadj⟩; exact ⟨hv, hadj⟩
  · rintro ⟨hv, hadj⟩; exact ⟨hv, Or.inl ⟨hu, hv⟩, hadj⟩

open scoped Classical in
private lemma BipSub.restrict_degB {n : ℕ} {G : SimpleGraph (Fin n)} (bg : BipSub G)
    {A' B' : Finset (Fin n)} (hA : A' ⊆ bg.A) (hB : B' ⊆ bg.B) {v : Fin n} (hv : v ∈ B') :
    (bg.restrict A' B' hA hB).degB v = (A'.filter (bg.H.Adj v)).card := by
  unfold BipSub.degB BipSub.restrict
  congr 1
  ext u
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hu, _, hadj⟩; exact ⟨hu, hadj⟩
  · rintro ⟨hu, hadj⟩; exact ⟨hu, Or.inr ⟨hv, hu⟩, hadj⟩

private def BipSub.induced {n : ℕ} (G : SimpleGraph (Fin n)) (A B : Finset (Fin n))
    (hdisj : Disjoint A B) : BipSub G where
  A := A
  B := B
  disj := hdisj
  H :=
    { Adj := fun u v => ((u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) ∧ G.Adj u v
      symm := ⟨fun _ _ h => ⟨h.1.symm.imp And.symm And.symm, G.adj_symm h.2⟩⟩
      loopless := ⟨fun _ h => G.loopless.irrefl _ h.2⟩ }
  le_G := fun _ _ h => h.2
  bip := fun _ _ h => h.1

open scoped Classical in
private lemma BipSub.induced_degA {n : ℕ} (G : SimpleGraph (Fin n)) (A B : Finset (Fin n))
    (hdisj : Disjoint A B) {u : Fin n} (hu : u ∈ A) :
    (BipSub.induced G A B hdisj).degA u = (B.filter (G.Adj u)).card := by
  unfold BipSub.degA BipSub.induced
  congr 1; ext v; simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hv, _, hadj⟩; exact ⟨hv, hadj⟩
  · rintro ⟨hv, hadj⟩; exact ⟨hv, Or.inl ⟨hu, hv⟩, hadj⟩

open scoped Classical in
private lemma BipSub.induced_degB {n : ℕ} (G : SimpleGraph (Fin n)) (A B : Finset (Fin n))
    (hdisj : Disjoint A B) {v : Fin n} (hv : v ∈ B) :
    (BipSub.induced G A B hdisj).degB v = (A.filter (G.Adj v)).card := by
  unfold BipSub.degB BipSub.induced
  congr 1; ext u; simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hu, _, hadj⟩; exact ⟨hu, hadj⟩
  · rintro ⟨hu, hadj⟩; exact ⟨hu, Or.inr ⟨hv, hu⟩, hadj⟩

open scoped Classical in
private lemma BipSub.edgeCount_pos_iff {n : ℕ} {G : SimpleGraph (Fin n)} (bg : BipSub G) :
    0 < bg.edgeCount → bg.A.Nonempty ∧ bg.B.Nonempty ∧ ∃ u ∈ bg.A, ∃ v ∈ bg.B, bg.H.Adj u v := by
  intro hpos
  have hex : ∃ u ∈ bg.A, 0 < bg.degA u := by
    by_contra hall
    push Not at hall
    have hz : bg.edgeCount = 0 := Finset.sum_eq_zero (fun u hu => Nat.eq_zero_of_le_zero (hall u hu))
    omega
  obtain ⟨u, hu, hdu⟩ := hex
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hdu
  simp only [Finset.mem_filter] at hv
  exact ⟨⟨u, hu⟩, ⟨v, hv.1⟩, u, hu, v, hv.1, hv.2⟩

open scoped Classical in
/-- Max-cut bipartition: every induced vertex set `S` has a bipartition `(A, B)` of `S`
    capturing at least `1/4` of `∑_{v ∈ S} deg_S(v)` (i.e. half of the edges in `S`). -/
private lemma exists_max_cut_bipartite {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    ∃ bg : BipSub G, bg.A ⊆ S ∧ bg.B ⊆ S ∧ bg.A ∪ bg.B = S ∧
      (∀ u ∈ bg.A, bg.degA u ≤ (S.filter (G.Adj u)).card) ∧
      (∀ v ∈ bg.B, bg.degB v ≤ (S.filter (G.Adj v)).card) ∧
      ∑ u ∈ S, ((S.filter (G.Adj u)).card : ℝ) ≤ 4 * (bg.edgeCount : ℝ) := by
  let p : S → ℝ := fun _ => (1 / 2 : ℝ)
  let cutVal : Finset S → ℝ := fun T =>
    ∑ u : S, ∑ v : S,
      if G.Adj u.1 v.1 then (if u ∈ T ∧ v ∉ T then (1 : ℝ) else 0) else 0
  have hexp : ∑ T : Finset S, prodWeight p T * cutVal T =
      (1 / 4 : ℝ) * ∑ u ∈ S, ((S.filter (G.Adj u)).card : ℝ) := by
    have hinner : ∀ u v : S, G.Adj u.1 v.1 →
        ∑ T : Finset S, prodWeight p T * (if u ∈ T ∧ v ∉ T then (1 : ℝ) else 0) = (1 / 4 : ℝ) := by
      intro u v huv
      have hne : u ≠ v := fun h => G.ne_of_adj huv (congrArg Subtype.val h)
      have hsplit : ∀ T : Finset S,
          (if u ∈ T ∧ v ∉ T then (1 : ℝ) else 0) =
            (if u ∈ T then (1 : ℝ) else 0) - (if u ∈ T ∧ v ∈ T then (1 : ℝ) else 0) := by
        intro T; by_cases hu : u ∈ T <;> by_cases hv : v ∈ T <;> simp [hu, hv]
      simp_rw [hsplit, mul_sub, Finset.sum_sub_distrib]
      rw [sum_prodWeight_mem p u, sum_prodWeight_pair p hne]
      dsimp only [p]; norm_num
    dsimp only [cutVal]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      ∑ u : S, ∑ T : Finset S, ∑ v : S,
          prodWeight p T * (if G.Adj u.1 v.1 then (if u ∈ T ∧ v ∉ T then (1 : ℝ) else 0) else 0)
        = ∑ u : S, ∑ v : S,
            if G.Adj u.1 v.1 then (1 / 4 : ℝ) else 0 := by
          refine Finset.sum_congr rfl (fun u _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun v _ => ?_)
          by_cases huv : G.Adj u.1 v.1
          · simp only [huv, ↓reduceIte]; exact hinner u v huv
          · simp [huv]
      _ = ∑ u ∈ S, (1 / 4 : ℝ) * ((S.filter (G.Adj u)).card : ℝ) := by
          rw [← Finset.sum_coe_sort S (fun u => (1 / 4 : ℝ) * ((S.filter (G.Adj u)).card : ℝ))]
          refine Finset.sum_congr rfl (fun u _ => ?_)
          have hcard : ((S.filter (G.Adj u.1)).card : ℝ) = ∑ v : S, (if G.Adj u.1 v.1 then (1 : ℝ) else 0) := by
            rw [Finset.card_filter, Nat.cast_sum, ← Finset.sum_coe_sort S]
            exact Finset.sum_congr rfl (fun v _ => by split_ifs <;> simp)
          rw [hcard, Finset.mul_sum]
          exact Finset.sum_congr rfl (fun v _ => by split_ifs <;> ring)
  obtain ⟨T, hT⟩ := exists_of_sum_prodWeight_ge
    (p := p) (fun _ => by norm_num) (fun _ => by norm_num) (le_of_eq hexp.symm)
  let A : Finset (Fin n) := T.image Subtype.val
  let B : Finset (Fin n) := S \ A
  have hAS : A ⊆ S := by
    intro x hx
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
    exact u.2
  have hBS : B ⊆ S := Finset.sdiff_subset
  have hdisj : Disjoint A B := disjoint_sdiff_self_right
  have hunion : A ∪ B = S := Finset.union_sdiff_of_subset hAS
  let bg := BipSub.induced G A B hdisj
  have hcut_eq : cutVal T = (bg.edgeCount : ℝ) := by
    dsimp only [cutVal, bg]
    unfold BipSub.edgeCount
    have hsum_deg : (∑ u ∈ A, ((BipSub.induced G A B hdisj).degA u : ℝ)) =
        ∑ u ∈ S, ∑ v ∈ S, if G.Adj u v then (if u ∈ A ∧ v ∈ B then (1 : ℝ) else 0) else 0 := by
      have hA_eq : ∑ u ∈ A, ((BipSub.induced G A B hdisj).degA u : ℝ) =
          ∑ u ∈ A, ∑ v ∈ B, (if G.Adj u v then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl (fun u hu => ?_)
        rw [BipSub.induced_degA G A B hdisj hu, Finset.card_filter, Nat.cast_sum]
        exact Finset.sum_congr rfl (fun v _ => by split_ifs <;> simp)
      rw [hA_eq, ← hunion, Finset.sum_union hdisj]
      have hB0 : ∑ u ∈ B, ∑ v ∈ A ∪ B, (if G.Adj u v then (if u ∈ A ∧ v ∈ B then (1 : ℝ) else 0) else 0) = 0 := by
        refine Finset.sum_eq_zero (fun u hu => Finset.sum_eq_zero (fun v _ => ?_))
        have huA : u ∉ A := Finset.disjoint_right.mp hdisj hu
        simp [huA]
      rw [hB0, add_zero]
      refine Finset.sum_congr rfl (fun u hu => ?_)
      rw [Finset.sum_union hdisj]
      have hA0 : ∑ v ∈ A, (if G.Adj u v then (if u ∈ A ∧ v ∈ B then (1 : ℝ) else 0) else 0) = 0 := by
        refine Finset.sum_eq_zero (fun v hv => ?_)
        have hvB : v ∉ B := Finset.disjoint_left.mp hdisj hv
        simp [hvB]
      rw [hA0, zero_add]
      exact Finset.sum_congr rfl (fun v hv => by simp [hu, hv])
    rw [Nat.cast_sum]
    change _ = ∑ u ∈ A, ((BipSub.induced G A B hdisj).degA u : ℝ)
    rw [hsum_deg]
    rw [← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    have hu_iff : u.1 ∈ A ↔ u ∈ T := by
      simp only [A, Finset.mem_image]
      constructor
      · rintro ⟨w, hw, heq⟩; rwa [Subtype.ext heq] at hw
      · intro hu; exact ⟨u, hu, rfl⟩
    have hv_iff : v.1 ∈ B ↔ v ∉ T := by
      simp only [B, Finset.mem_sdiff, v.2, true_and]
      have : v.1 ∈ A ↔ v ∈ T := by
        simp only [A, Finset.mem_image]
        constructor
        · rintro ⟨w, hw, heq⟩; rwa [Subtype.ext heq] at hw
        · intro hv; exact ⟨v, hv, rfl⟩
      exact not_congr this
    simp [hu_iff, hv_iff]
  refine ⟨bg, hAS, hBS, hunion, ?_, ?_, ?_⟩
  · intro u hu
    rw [BipSub.induced_degA G A B hdisj hu]
    exact Finset.card_le_card (Finset.filter_subset_filter _ hBS)
  · intro v hv
    rw [BipSub.induced_degB G A B hdisj hv]
    exact Finset.card_le_card (Finset.filter_subset_filter _ hAS)
  · rw [hcut_eq] at hT
    linarith

private lemma exists_pow_two_gt {x : ℝ} (hx : 1 ≤ x) :
    ∃ q : ℕ, 1 ≤ q ∧ x < (2 : ℝ) ^ q ∧ (q : ℝ) ≤ Real.log x / Real.log 2 + 1 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx
  let q : ℕ := Nat.floor (Real.log x / Real.log 2) + 1
  refine ⟨q, by omega, ?_, ?_⟩
  · have hlt : Real.log x / Real.log 2 < (q : ℝ) := by
      dsimp only [q]; push_cast; exact Nat.lt_floor_add_one _
    have hmul : Real.log x < (q : ℝ) * Real.log 2 := (div_lt_iff₀ hlog2).mp hlt
    have hexp : Real.exp (Real.log x) < Real.exp ((q : ℝ) * Real.log 2) := Real.exp_lt_exp.mpr hmul
    rw [Real.exp_log (by linarith : (0 : ℝ) < x)] at hexp
    have hpow : Real.exp ((q : ℝ) * Real.log 2) = (2 : ℝ) ^ q := by
      rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
    rwa [hpow] at hexp
  · dsimp only [q]
    push_cast
    have := Nat.floor_le (div_nonneg hlogx hlog2.le)
    linarith

open scoped Classical in
/-- Dyadic bucketing on the right side `B` of a bipartite subgraph. -/
private lemma bipSub_dyadic_bucket_B {n : ℕ} {G : SimpleGraph (Fin n)} (bg : BipSub G)
    (he : 0 < bg.edgeCount) {ΔB : ℝ} (hΔB : ∀ v ∈ bg.B, (bg.degB v : ℝ) ≤ ΔB)
    {q : ℕ} (hq1 : 1 ≤ q)
    (hq : 2 * (ΔB / ((bg.edgeCount : ℝ) / (bg.B.card : ℝ))) < (2 : ℝ) ^ q) :
    ∃ (bg' : BipSub G) (s₀ : ℝ),
      bg'.A = bg.A ∧ bg'.B ⊆ bg.B ∧ bg'.B.Nonempty ∧
      0 < bg'.edgeCount ∧
      (bg.edgeCount : ℝ) / (2 * (q : ℝ)) ≤ (bg'.edgeCount : ℝ) ∧
      ((bg.edgeCount : ℝ) / (bg.B.card : ℝ)) / 2 ≤ s₀ ∧
      s₀ ≤ ΔB ∧
      (∀ v ∈ bg'.B, s₀ ≤ (bg'.degB v : ℝ) ∧ (bg'.degB v : ℝ) < 2 * s₀) ∧
      (∀ v ∈ bg'.B, bg'.degB v = bg.degB v) ∧
      (∀ u ∈ bg'.A, bg'.degA u ≤ bg.degA u) := by
  obtain ⟨hAne, hBne, _⟩ := bg.edgeCount_pos_iff he
  have heR : (0 : ℝ) < (bg.edgeCount : ℝ) := Nat.cast_pos.mpr he
  have hBR : (0 : ℝ) < (bg.B.card : ℝ) := Nat.cast_pos.mpr hBne.card_pos
  let dB : ℝ := (bg.edgeCount : ℝ) / (bg.B.card : ℝ)
  have hdB_pos : 0 < dB := div_pos heR hBR
  let B_hi : Finset (Fin n) := bg.B.filter (fun v => dB / 2 ≤ (bg.degB v : ℝ))
  have hBhi_sum : (bg.edgeCount : ℝ) / 2 ≤ ∑ v ∈ B_hi, (bg.degB v : ℝ) := by
    let B_lo : Finset (Fin n) := bg.B.filter (fun v => ¬(dB / 2 ≤ (bg.degB v : ℝ)))
    have hsplit : ∑ v ∈ bg.B, (bg.degB v : ℝ) =
        (∑ v ∈ B_hi, (bg.degB v : ℝ)) + ∑ v ∈ B_lo, (bg.degB v : ℝ) := by
      simpa [B_hi, B_lo] using (Finset.sum_filter_add_sum_filter_not bg.B
        (fun v => dB / 2 ≤ (bg.degB v : ℝ)) (fun v => (bg.degB v : ℝ))).symm
    have hlo_le : ∑ v ∈ B_lo, (bg.degB v : ℝ) ≤ (bg.edgeCount : ℝ) / 2 := by
      calc
        ∑ v ∈ B_lo, (bg.degB v : ℝ) ≤ ∑ _v ∈ B_lo, (dB / 2) := by
          refine Finset.sum_le_sum (fun v hv => ?_)
          have hlt := (Finset.mem_filter.mp hv).2
          push Not at hlt
          exact hlt.le
        _ = (B_lo.card : ℝ) * (dB / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (bg.B.card : ℝ) * (dB / 2) := by
          have hsub : B_lo ⊆ bg.B := Finset.filter_subset _ _
          have hc : (B_lo.card : ℝ) ≤ (bg.B.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
          gcongr
        _ = (bg.edgeCount : ℝ) / 2 := by
          dsimp only [dB]; field_simp [hBR.ne']
    have htot : ∑ v ∈ bg.B, (bg.degB v : ℝ) = (bg.edgeCount : ℝ) := by
      exact_mod_cast bg.edgeCount_eq_sum_B.symm
    linarith
  let bucket : Fin q → Finset (Fin n) := fun j =>
    B_hi.filter (fun v => (2 : ℝ) ^ j.1 * (dB / 2) ≤ (bg.degB v : ℝ) ∧
      (bg.degB v : ℝ) < (2 : ℝ) ^ (j.1 + 1) * (dB / 2))
  have hcover : ∀ v ∈ B_hi, ∃ j : Fin q, v ∈ bucket j := by
    intro v hv
    have hvB : v ∈ bg.B := (Finset.mem_filter.mp hv).1
    have hvlo : dB / 2 ≤ (bg.degB v : ℝ) := (Finset.mem_filter.mp hv).2
    have hvhi : (bg.degB v : ℝ) < (2 : ℝ) ^ q * (dB / 2) := by
      have h1 : (bg.degB v : ℝ) ≤ ΔB := hΔB v hvB
      have h2 : ΔB < (2 : ℝ) ^ q * (dB / 2) := by
        have hq' : 2 * (ΔB / dB) < (2 : ℝ) ^ q := hq
        have hmul : 2 * ΔB < (2 : ℝ) ^ q * dB := by
          have := (mul_lt_mul_of_pos_right hq' hdB_pos)
          have hlhs : 2 * (ΔB / dB) * dB = 2 * ΔB := by field_simp [hdB_pos.ne']
          linarith
        linarith
      exact lt_of_le_of_lt h1 h2
    let Jv : Finset (Fin q) := Finset.univ.filter (fun j : Fin q => (2 : ℝ) ^ j.1 * (dB / 2) ≤ (bg.degB v : ℝ))
    have hJv_ne : Jv.Nonempty := by
      refine ⟨⟨0, hq1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      simpa using hvlo
    let j0 : Fin q := Jv.max' hJv_ne
    have hj0_mem : j0 ∈ Jv := Finset.max'_mem Jv hJv_ne
    have hj0_lo : (2 : ℝ) ^ j0.1 * (dB / 2) ≤ (bg.degB v : ℝ) := (Finset.mem_filter.mp hj0_mem).2
    have hj0_hi : (bg.degB v : ℝ) < (2 : ℝ) ^ (j0.1 + 1) * (dB / 2) := by
      by_cases hlt : j0.1 + 1 < q
      · by_contra hge
        push Not at hge
        let j1 : Fin q := ⟨j0.1 + 1, hlt⟩
        have hj1_mem : j1 ∈ Jv := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩
        have hle := Finset.le_max' Jv j1 hj1_mem
        change j0.1 + 1 ≤ j0.1 at hle
        omega
      · have heq : j0.1 + 1 = q := by omega
        rw [heq]; exact hvhi
    exact ⟨j0, Finset.mem_filter.mpr ⟨hv, hj0_lo, hj0_hi⟩⟩
  have hsum_buckets : (bg.edgeCount : ℝ) / 2 ≤ ∑ j : Fin q, ∑ v ∈ bucket j, (bg.degB v : ℝ) := by
    have hle : ∑ v ∈ B_hi, (bg.degB v : ℝ) ≤ ∑ j : Fin q, ∑ v ∈ bucket j, (bg.degB v : ℝ) := by
      have hterm : ∀ j : Fin q, ∑ v ∈ bucket j, (bg.degB v : ℝ) =
          ∑ v ∈ B_hi, (if v ∈ bucket j then (bg.degB v : ℝ) else 0) := by
        intro j
        rw [← Finset.sum_filter]
        congr 1; ext v; simp only [Finset.mem_filter, bucket]; tauto
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum (fun v hv => ?_)
      obtain ⟨j0, hj0⟩ := hcover v hv
      calc
        (bg.degB v : ℝ) = (if v ∈ bucket j0 then (bg.degB v : ℝ) else 0) := by simp [hj0]
        _ ≤ ∑ j : Fin q, (if v ∈ bucket j then (bg.degB v : ℝ) else 0) :=
            Finset.single_le_sum (f := fun j => if v ∈ bucket j then (bg.degB v : ℝ) else 0)
              (fun j _ => by split_ifs <;> positivity) (Finset.mem_univ j0)
    exact hBhi_sum.trans hle
  have hq_ne : (Finset.univ : Finset (Fin q)).Nonempty := ⟨⟨0, hq1⟩, Finset.mem_univ _⟩
  obtain ⟨j, _, hjmax⟩ := Finset.exists_max_image Finset.univ
    (fun j : Fin q => ∑ v ∈ bucket j, (bg.degB v : ℝ)) hq_ne
  have hj_ge : (bg.edgeCount : ℝ) / (2 * (q : ℝ)) ≤ ∑ v ∈ bucket j, (bg.degB v : ℝ) := by
    have hsum_le : ∑ i : Fin q, ∑ v ∈ bucket i, (bg.degB v : ℝ) ≤
        (q : ℝ) * ∑ v ∈ bucket j, (bg.degB v : ℝ) := by
      calc
        ∑ i : Fin q, ∑ v ∈ bucket i, (bg.degB v : ℝ)
          ≤ ∑ _i : Fin q, ∑ v ∈ bucket j, (bg.degB v : ℝ) :=
            Finset.sum_le_sum (fun i _ => hjmax i (Finset.mem_univ i))
        _ = (q : ℝ) * ∑ v ∈ bucket j, (bg.degB v : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hbj_sub : bucket j ⊆ bg.B := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  let bg' := bg.restrict bg.A (bucket j) (Finset.Subset.refl bg.A) hbj_sub
  let s₀ : ℝ := (2 : ℝ) ^ j.1 * (dB / 2)
  have hedge' : (bg'.edgeCount : ℝ) = ∑ v ∈ bucket j, (bg.degB v : ℝ) := by
    rw [bg'.edgeCount_eq_sum_B, Nat.cast_sum]
    refine Finset.sum_congr rfl (fun v hv => ?_)
    have hv' : bg'.degB v = bg.degB v := by
      dsimp only [bg']
      rw [bg.restrict_degB (Finset.Subset.refl bg.A) hbj_sub hv]
      rfl
    rw [hv']
  have he'_posR : (0 : ℝ) < (bg'.edgeCount : ℝ) := by
    have hpos : (0 : ℝ) < (bg.edgeCount : ℝ) / (2 * (q : ℝ)) := by positivity
    linarith
  have he'_pos : 0 < bg'.edgeCount := by exact_mod_cast he'_posR
  have hB'_ne : (bucket j).Nonempty := (bg'.edgeCount_pos_iff he'_pos).2.1
  have hs0_lo : dB / 2 ≤ s₀ := by
    dsimp only [s₀]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j.1 := one_le_pow₀ (by norm_num)
    nlinarith
  have hs0_hi : s₀ ≤ ΔB := by
    obtain ⟨v0, hv0⟩ := hB'_ne
    have hv0_lo : s₀ ≤ (bg.degB v0 : ℝ) := (Finset.mem_filter.mp hv0).2.1
    exact hv0_lo.trans (hΔB v0 (hbj_sub hv0))
  refine ⟨bg', s₀, rfl, hbj_sub, hB'_ne, he'_pos, by linarith, hs0_lo, hs0_hi, ?_, ?_, ?_⟩
  · intro v hv
    have hv' : bg'.degB v = bg.degB v := by
      dsimp only [bg']
      rw [bg.restrict_degB (Finset.Subset.refl bg.A) hbj_sub hv]; rfl
    rw [hv']
    have hmem := (Finset.mem_filter.mp hv).2
    refine ⟨hmem.1, ?_⟩
    have hpow : (2 : ℝ) ^ (j.1 + 1) * (dB / 2) = 2 * s₀ := by
      dsimp only [s₀]; rw [pow_succ]; ring
    linarith [hmem.2]
  · intro v hv
    dsimp only [bg']
    rw [bg.restrict_degB (Finset.Subset.refl bg.A) hbj_sub hv]; rfl
  · intro u hu
    dsimp only [bg']
    rw [bg.restrict_degA (Finset.Subset.refl bg.A) hbj_sub hu]
    exact Finset.card_le_card (Finset.filter_subset_filter _ hbj_sub)

open scoped Classical in
/-- Base case of polynomial-loss regularization: when `dB ≤ dA`, `1 ≤ dB`, and both
    irregularity ratios are at most `C₀`, random subsampling of `B` yields a
    `(64 * C₀ ^ 2)`-balanced subgraph with at least `dB / 8 + 1` vertices and
    `(dB / 16) * |V|` edges. -/
private lemma bipSub_poly_reg_base {n : ℕ} {G : SimpleGraph (Fin n)} (bg : BipSub G)
    (he : 0 < bg.edgeCount) {C₀ : ℝ} (hC0 : 1 ≤ C₀)
    (hdB_le_dA : (bg.edgeCount : ℝ) / (bg.B.card : ℝ) ≤ (bg.edgeCount : ℝ) / (bg.A.card : ℝ))
    (hdB_ge1 : (1 : ℝ) ≤ (bg.edgeCount : ℝ) / (bg.B.card : ℝ))
    (hLA : ∀ u ∈ bg.A, (bg.degA u : ℝ) ≤ C₀ * ((bg.edgeCount : ℝ) / (bg.A.card : ℝ)))
    (hLB : ∀ v ∈ bg.B, (bg.degB v : ℝ) ≤ C₀ * ((bg.edgeCount : ℝ) / (bg.B.card : ℝ))) :
    ∃ H : G.Subgraph, IsBalanced H.coe (64 * C₀ ^ 2) ∧
      ((bg.edgeCount : ℝ) / (bg.B.card : ℝ)) / 8 + 1 ≤ (H.verts.ncard : ℝ) ∧
      (((bg.edgeCount : ℝ) / (bg.B.card : ℝ)) / 16) * (H.verts.ncard : ℝ) ≤ (H.edgeSet.ncard : ℝ) := by
  obtain ⟨hAne, hBne, _⟩ := bg.edgeCount_pos_iff he
  have hAR : (0 : ℝ) < (bg.A.card : ℝ) := Nat.cast_pos.mpr hAne.card_pos
  have hBR : (0 : ℝ) < (bg.B.card : ℝ) := Nat.cast_pos.mpr hBne.card_pos
  have heR : (0 : ℝ) < (bg.edgeCount : ℝ) := Nat.cast_pos.mpr he
  let dA : ℝ := (bg.edgeCount : ℝ) / (bg.A.card : ℝ)
  let dB : ℝ := (bg.edgeCount : ℝ) / (bg.B.card : ℝ)
  have hdB_pos : 0 < dB := by linarith
  have hA_le_B : (bg.A.card : ℝ) ≤ (bg.B.card : ℝ) := by
    have := (div_le_div_iff₀ hBR hAR).mp hdB_le_dA
    nlinarith
  let pval : ℝ := (bg.A.card : ℝ) / (bg.B.card : ℝ)
  have hp0 : 0 ≤ pval := by positivity
  have hp1 : pval ≤ 1 := (div_le_one hBR).mpr hA_le_B
  let p : bg.B → ℝ := fun _ => pval
  let M : ℝ := 8 * C₀ ^ 2 * dB
  have hM_pos : 0 < M := by positivity
  let Nu : Fin n → Finset bg.B := fun u => Finset.univ.filter (fun v : bg.B => bg.H.Adj u v.1)
  have hNu_card : ∀ u : Fin n, (Nu u).card = bg.degA u := by
    intro u
    unfold BipSub.degA
    refine Finset.card_nbij (fun v : bg.B => v.1) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_coe, Nu, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨v.2, hv⟩)
    · intro v₁ _ v₂ _ h; exact Subtype.ext h
    · intro v hv
      simp only [Finset.mem_coe, Finset.mem_filter] at hv
      exact ⟨⟨v, hv.1⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv.2⟩), rfl⟩
  let f : Finset bg.B → ℝ := fun S =>
    2 * (∑ u ∈ bg.A, (if ((Nu u ∩ S).card : ℝ) ≤ M then ((Nu u ∩ S).card : ℝ) else 0)) -
      (dB / 2) * ((bg.A.card : ℝ) + (S.card : ℝ))
  have hsum_f : (1 / 2 : ℝ) * dB * (bg.A.card : ℝ) ≤ ∑ S : Finset bg.B, prodWeight p S * f S := by
    have hterm_u : ∀ u ∈ bg.A,
        pval * (bg.degA u : ℝ) - dB / 4 ≤
          ∑ S : Finset bg.B, prodWeight p S *
            (if ((Nu u ∩ S).card : ℝ) ≤ M then ((Nu u ∩ S).card : ℝ) else 0) := by
      intro u hu
      have hsplit : ∀ S : Finset bg.B,
          (if ((Nu u ∩ S).card : ℝ) ≤ M then ((Nu u ∩ S).card : ℝ) else 0) =
            ((Nu u ∩ S).card : ℝ) - (if M < ((Nu u ∩ S).card : ℝ) then ((Nu u ∩ S).card : ℝ) else 0) := by
        intro S; by_cases h : ((Nu u ∩ S).card : ℝ) ≤ M <;> simp [h, not_lt.mpr, not_le.mp]
      simp_rw [hsplit, mul_sub, Finset.sum_sub_distrib]
      have hmean : ∑ S : Finset bg.B, prodWeight p S * ((Nu u ∩ S).card : ℝ) = pval * (bg.degA u : ℝ) := by
        rw [sum_prodWeight_card_inter p (Nu u)]
        simp [p, Finset.sum_const, nsmul_eq_mul, hNu_card u, mul_comm]
      have hmu_le : ∑ _v ∈ Nu u, pval ≤ C₀ * dB := by
        rw [Finset.sum_const, nsmul_eq_mul, hNu_card u]
        have h1 : (bg.degA u : ℝ) * pval ≤ (C₀ * dA) * pval := by
          gcongr; exact hLA u hu
        have h2 : (C₀ * dA) * pval = C₀ * dB := by
          dsimp only [dA, dB, pval]; field_simp [hAR.ne', hBR.ne']
        linarith
      have hsq : ∑ S : Finset bg.B, prodWeight p S * (((Nu u ∩ S).card : ℝ) ^ 2) ≤
          2 * C₀ ^ 2 * dB ^ 2 := by
        have h1 := sum_prodWeight_card_inter_sq_le (p := p) (fun _ => hp0) (Nu u)
        have hmu_nn : 0 ≤ ∑ _v ∈ Nu u, pval := Finset.sum_nonneg (fun _ _ => hp0)
        have h2 : (∑ _v ∈ Nu u, pval) ^ 2 ≤ (C₀ * dB) ^ 2 := by nlinarith
        have h3 : C₀ * dB ≤ C₀ ^ 2 * dB ^ 2 := by nlinarith
        dsimp only [p] at h1
        nlinarith
      have htrunc : ∑ S : Finset bg.B, prodWeight p S *
            (if M < ((Nu u ∩ S).card : ℝ) then ((Nu u ∩ S).card : ℝ) else 0) ≤ dB / 4 := by
        have h1 := sum_prodWeight_trunc_le (p := p) (fun _ => hp0) (fun _ => hp1) hM_pos
          (X := fun S => ((Nu u ∩ S).card : ℝ)) (fun _ => Nat.cast_nonneg _)
        have h2 : (2 * C₀ ^ 2 * dB ^ 2) / M = dB / 4 := by
          dsimp only [M]; field_simp [(show (0 : ℝ) < C₀ by linarith).ne', hdB_pos.ne']; ring
        exact h1.trans (by rw [← h2]; exact div_le_div_of_nonneg_right hsq hM_pos.le)
      linarith
    have hsum_good : (3 / 4 : ℝ) * dB * (bg.A.card : ℝ) ≤
        ∑ S : Finset bg.B, prodWeight p S *
          (∑ u ∈ bg.A, if ((Nu u ∩ S).card : ℝ) ≤ M then ((Nu u ∩ S).card : ℝ) else 0) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      calc
        (3 / 4 : ℝ) * dB * (bg.A.card : ℝ)
          = pval * (bg.edgeCount : ℝ) - (dB / 4) * (bg.A.card : ℝ) := by
            dsimp only [dB, pval]; field_simp [hBR.ne']; ring
        _ = ∑ u ∈ bg.A, (pval * (bg.degA u : ℝ) - dB / 4) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
            have he_eq : ∑ u ∈ bg.A, (bg.degA u : ℝ) = (bg.edgeCount : ℝ) := by
              exact_mod_cast rfl
            rw [he_eq]; ring
        _ ≤ ∑ u ∈ bg.A, ∑ S : Finset bg.B, prodWeight p S *
              (if ((Nu u ∩ S).card : ℝ) ≤ M then ((Nu u ∩ S).card : ℝ) else 0) :=
            Finset.sum_le_sum (fun u hu => hterm_u u hu)
    have hsum_card : ∑ S : Finset bg.B, prodWeight p S * ((bg.A.card : ℝ) + (S.card : ℝ)) =
        2 * (bg.A.card : ℝ) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      have h1 : ∑ S : Finset bg.B, prodWeight p S * (bg.A.card : ℝ) = (bg.A.card : ℝ) := by
        rw [← Finset.sum_mul, sum_prodWeight p, one_mul]
      have h2 : ∑ S : Finset bg.B, prodWeight p S * (S.card : ℝ) = (bg.A.card : ℝ) := by
        have hrew : ∑ S : Finset bg.B, prodWeight p S * (S.card : ℝ) =
            ∑ S : Finset bg.B, prodWeight p S * (((Finset.univ : Finset bg.B) ∩ S).card : ℝ) :=
          Finset.sum_congr rfl (fun S _ => by rw [Finset.univ_inter])
        rw [hrew, sum_prodWeight_card_inter p Finset.univ]
        dsimp only [p]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
        dsimp only [pval]; field_simp [hBR.ne']
      linarith
    have hdecomp : ∑ S : Finset bg.B, prodWeight p S * f S =
        2 * (∑ S : Finset bg.B, prodWeight p S *
          (∑ u ∈ bg.A, if ((Nu u ∩ S).card : ℝ) ≤ M then ((Nu u ∩ S).card : ℝ) else 0)) -
        (dB / 2) * (∑ S : Finset bg.B, prodWeight p S * ((bg.A.card : ℝ) + (S.card : ℝ))) := by
      dsimp only [f]
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      congr 1
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun S _ => by ring)
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun S _ => by ring)
    rw [hdecomp, hsum_card]
    linarith
  have hpos_f : 0 < ∑ S : Finset bg.B, prodWeight p S * f S := lt_of_lt_of_le (by positivity) hsum_f
  obtain ⟨S, hSf⟩ := exists_of_sum_prodWeight_gt (p := p) (fun _ => hp0) (fun _ => hp1) hpos_f
  let B' : Finset (Fin n) := S.image Subtype.val
  have hB'_sub : B' ⊆ bg.B := by
    intro x hx; obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx; exact v.2
  have hB'_card : B'.card = S.card :=
    Finset.card_image_of_injective S Subtype.val_injective
  have hNu_inter : ∀ u : Fin n, (Nu u ∩ S).card = (B'.filter (bg.H.Adj u)).card := by
    intro u
    refine Finset.card_nbij (fun v : bg.B => v.1) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_coe, Finset.mem_inter, Nu, Finset.mem_filter, Finset.mem_univ,
        true_and] at hv
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨v, hv.2, rfl⟩, hv.1⟩)
    · intro v₁ _ v₂ _ h; exact Subtype.ext h
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_filter, B', Finset.mem_image] at hx
      obtain ⟨⟨v, hvS, rfl⟩, hadj⟩ := hx
      exact ⟨v, Finset.mem_coe.mpr (Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, hvS⟩), rfl⟩
  let A' : Finset (Fin n) := bg.A.filter (fun u => ((B'.filter (bg.H.Adj u)).card : ℝ) ≤ M)
  have hA'_sub : A' ⊆ bg.A := Finset.filter_subset _ _
  let bg' := bg.restrict A' B' hA'_sub hB'_sub
  have hedge'_eq : (bg'.edgeCount : ℝ) =
      ∑ u ∈ bg.A, (if ((Nu u ∩ S).card : ℝ) ≤ M then ((Nu u ∩ S).card : ℝ) else 0) := by
    unfold BipSub.edgeCount
    rw [Nat.cast_sum]
    change ∑ u ∈ A', (bg'.degA u : ℝ) = _
    have h1 : ∑ u ∈ A', (bg'.degA u : ℝ) = ∑ u ∈ A', ((B'.filter (bg.H.Adj u)).card : ℝ) :=
      Finset.sum_congr rfl (fun u hu => by
        dsimp only [bg']; rw [bg.restrict_degA hA'_sub hB'_sub hu])
    rw [h1]
    dsimp only [A']
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl (fun u _ => by rw [hNu_inter u])
  have hA'_le : (A'.card : ℝ) ≤ (bg.A.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hA'_sub)
  have hunion_card : ((A' ∪ B').card : ℝ) ≤ (bg.A.card : ℝ) + (S.card : ℝ) := by
    have h1 : (A' ∪ B').card = A'.card + B'.card := Finset.card_union_of_disjoint bg'.disj
    rw [h1, hB'_card, Nat.cast_add]; linarith
  have havg_strict : (dB / 2) * ((A' ∪ B').card : ℝ) < 2 * (bg'.edgeCount : ℝ) := by
    dsimp only [f] at hSf
    rw [← hedge'_eq] at hSf
    nlinarith
  have hne_union : (A' ∪ B').Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hA0 : A' = ∅ := Finset.subset_empty.mp (hemp ▸ Finset.subset_union_left)
    have he0 : bg'.edgeCount = 0 := by
      change ∑ u ∈ A', bg'.degA u = 0
      rw [hA0]; simp
    simp [hemp, he0] at havg_strict
  have havg : (dB / 2) * ((A' ∪ B').card : ℝ) ≤
      ∑ v ∈ A' ∪ B', (((A' ∪ B').filter (bg'.H.Adj v)).card : ℝ) := by
    have hsum : (∑ v ∈ A' ∪ B', (((A' ∪ B').filter (bg'.H.Adj v)).card : ℝ)) = 2 * (bg'.edgeCount : ℝ) := by
      exact_mod_cast bg'.sum_deg_union
    linarith
  have hmax : ∀ v ∈ A' ∪ B', (((A' ∪ B').filter (bg'.H.Adj v)).card : ℝ) ≤ (16 * C₀ ^ 2) * (dB / 2) := by
    intro v hv
    have hKeq : (16 * C₀ ^ 2) * (dB / 2) = M := by dsimp only [M]; ring
    rw [hKeq]
    rcases Finset.mem_union.mp hv with hvA | hvB
    · have hflt := bg'.filter_union_of_mem_A hvA
      change ((A' ∪ B').filter (bg'.H.Adj v)) = B'.filter (bg'.H.Adj v) at hflt
      rw [hflt]
      have hdeg : (B'.filter (bg'.H.Adj v)).card = (B'.filter (bg.H.Adj v)).card :=
        bg.restrict_degA hA'_sub hB'_sub hvA
      rw [hdeg]
      exact (Finset.mem_filter.mp hvA).2
    · have hflt := bg'.filter_union_of_mem_B hvB
      change ((A' ∪ B').filter (bg'.H.Adj v)) = A'.filter (bg'.H.Adj v) at hflt
      rw [hflt]
      have hdeg : (A'.filter (bg'.H.Adj v)).card = (A'.filter (bg.H.Adj v)).card :=
        bg.restrict_degB hA'_sub hB'_sub hvB
      rw [hdeg]
      have hle1 : ((A'.filter (bg.H.Adj v)).card : ℝ) ≤ (bg.degB v : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _ hA'_sub))
      have hle2 : (bg.degB v : ℝ) ≤ C₀ * dB := hLB v (hB'_sub hvB)
      have hle3 : C₀ * dB ≤ M := by dsimp only [M]; nlinarith
      exact hle1.trans (hle2.trans hle3)
  obtain ⟨H, hbal, hverts, hedges⟩ :=
    exists_balanced_of_avgDeg_maxDeg bg'.H bg'.le_G (A' ∪ B') (d := dB / 2) (K := 16 * C₀ ^ 2)
      (by positivity) (by positivity) hne_union havg hmax
  refine ⟨H, ?_, ?_, ?_⟩
  · have hD : 4 * (16 * C₀ ^ 2) = 64 * C₀ ^ 2 := by ring
    rwa [hD] at hbal
  · linarith
  · linarith

open scoped Classical in
private noncomputable def BipSub.dOut {n : ℕ} {G : SimpleGraph (Fin n)} (bg : BipSub G) : ℝ :=
  let dA : ℝ := (bg.edgeCount : ℝ) / (bg.A.card : ℝ)
  let dB : ℝ := (bg.edgeCount : ℝ) / (bg.B.card : ℝ)
  let ΔA : ℝ := ((bg.A.sup bg.degA : ℕ) : ℝ)
  let ΔB : ℝ := ((bg.B.sup bg.degB : ℕ) : ℝ)
  min dA dB / ((ΔA / dA) * (ΔB / dB))

open scoped Classical in
private lemma BipSub.swap_dOut {n : ℕ} {G : SimpleGraph (Fin n)} (bg : BipSub G) :
    bg.swap.dOut = bg.dOut := by
  have h1 : bg.swap.degB = bg.degA := rfl
  have h2 : bg.swap.degA = bg.degB := rfl
  unfold BipSub.dOut
  rw [bg.swap_edgeCount, h1, h2]
  dsimp only [BipSub.swap]
  rw [min_comm, mul_comm]

open scoped Classical in
private lemma bipSub_poly_reg_step_B {n : ℕ} {G : SimpleGraph (Fin n)} (bg0 : BipSub G)
    (he0 : 0 < bg0.edgeCount)
    (hLB0_gt : (500000 : ℝ) <
      ((bg0.B.sup bg0.degB : ℕ) : ℝ) / ((bg0.edgeCount : ℝ) / (bg0.B.card : ℝ))) :
    ∃ bg' : BipSub G, 0 < bg'.edgeCount ∧
      bg'.A.card + bg'.B.card < bg0.A.card + bg0.B.card ∧
      bg0.dOut ≤ bg'.dOut := by
  obtain ⟨hA0ne, hB0ne, _⟩ := bg0.edgeCount_pos_iff he0
  have hA0R : (0 : ℝ) < (bg0.A.card : ℝ) := Nat.cast_pos.mpr hA0ne.card_pos
  have hB0R : (0 : ℝ) < (bg0.B.card : ℝ) := Nat.cast_pos.mpr hB0ne.card_pos
  have he0R : (0 : ℝ) < (bg0.edgeCount : ℝ) := Nat.cast_pos.mpr he0
  let dA0 : ℝ := (bg0.edgeCount : ℝ) / (bg0.A.card : ℝ)
  let dB0 : ℝ := (bg0.edgeCount : ℝ) / (bg0.B.card : ℝ)
  let ΔA0 : ℝ := ((bg0.A.sup bg0.degA : ℕ) : ℝ)
  let ΔB0 : ℝ := ((bg0.B.sup bg0.degB : ℕ) : ℝ)
  let LA0 : ℝ := ΔA0 / dA0
  let LB0 : ℝ := ΔB0 / dB0
  have hLB0 : (500000 : ℝ) < LB0 := hLB0_gt
  have hdA0_pos : 0 < dA0 := div_pos he0R hA0R
  have hdB0_pos : 0 < dB0 := div_pos he0R hB0R
  have hdegA0 : ∀ u ∈ bg0.A, (bg0.degA u : ℝ) ≤ ΔA0 :=
    fun u hu => Nat.cast_le.mpr (Finset.le_sup (f := bg0.degA) hu)
  have hdegB0 : ∀ v ∈ bg0.B, (bg0.degB v : ℝ) ≤ ΔB0 :=
    fun v hv => Nat.cast_le.mpr (Finset.le_sup (f := bg0.degB) hv)
  have hLA0_ge1 : 1 ≤ LA0 := by
    have hsum : (bg0.edgeCount : ℝ) ≤ (bg0.A.card : ℝ) * ΔA0 := by
      calc
        (bg0.edgeCount : ℝ) = ∑ u ∈ bg0.A, (bg0.degA u : ℝ) := by exact_mod_cast rfl
        _ ≤ ∑ _u ∈ bg0.A, ΔA0 := Finset.sum_le_sum (fun u hu => hdegA0 u hu)
        _ = (bg0.A.card : ℝ) * ΔA0 := by rw [Finset.sum_const, nsmul_eq_mul]
    exact (one_le_div hdA0_pos).mpr ((div_le_iff₀ hA0R).mpr (by linarith))
  obtain ⟨q, hq1, hq_gt, hq_le⟩ := exists_pow_two_gt (x := 2 * LB0) (by linarith)
  have h8q2_le : 8 * (q : ℝ) ^ 2 ≤ LB0 := by
    have hlog2 : (69 / 100 : ℝ) < Real.log 2 := by
      have := Real.log_two_gt_d9; linarith
    have hlog_bd : Real.log (2 * LB0) ≤ 4 * (2 * LB0) ^ (1 / 4 : ℝ) := by
      have := log_le_rpow_div_self (show (0 : ℝ) < 2 * LB0 by linarith) (by norm_num : (0 : ℝ) < 1 / 4)
      linarith
    have h1_le : (1 : ℝ) ≤ (2 * LB0) ^ (1 / 4 : ℝ) :=
      Real.one_le_rpow (by linarith) (by norm_num)
    have hq_rpow : (q : ℝ) ≤ 7 * (2 * LB0) ^ (1 / 4 : ℝ) := by
      have hdiv : Real.log (2 * LB0) / Real.log 2 ≤ 6 * (2 * LB0) ^ (1 / 4 : ℝ) := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      linarith
    have hsq : (q : ℝ) ^ 2 ≤ 49 * (2 * LB0) ^ (1 / 2 : ℝ) := by
      calc
        (q : ℝ) ^ 2 ≤ (7 * (2 * LB0) ^ (1 / 4 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hq_rpow 2
        _ = 49 * ((2 * LB0) ^ (1 / 4 : ℝ)) ^ 2 := by ring
        _ = 49 * (2 * LB0) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_natCast ((2 * LB0) ^ _), ← Real.rpow_mul (by linarith)]; norm_num
    have hsqrt : 392 * (2 * LB0) ^ (1 / 2 : ℝ) ≤ LB0 := by
      have hsq2 : (392 * (2 * LB0) ^ (1 / 2 : ℝ)) ^ 2 ≤ LB0 ^ 2 := by
        have hpow : ((2 * LB0) ^ (1 / 2 : ℝ)) ^ 2 = 2 * LB0 := by
          rw [← Real.rpow_natCast ((2 * LB0) ^ _), ← Real.rpow_mul (by linarith)]; norm_num
        nlinarith [show (392 * (2 * LB0) ^ (1 / 2 : ℝ)) ^ 2 = 392 ^ 2 * ((2 * LB0) ^ (1 / 2 : ℝ)) ^ 2 by ring]
      nlinarith [show (0 : ℝ) ≤ 392 * (2 * LB0) ^ (1 / 2 : ℝ) by positivity]
    linarith
  obtain ⟨bg', s₀, hA'_eq, hB'_sub, hB'_ne, he'_pos, he'_ge, hs0_lo, _, hdeg'_B, hdeg'_Beq, hdeg'_A⟩ :=
    bipSub_dyadic_bucket_B bg0 he0 hdegB0 hq1 hq_gt
  have hB'_strict : bg'.B.card < bg0.B.card := by
    have hne : bg'.B ≠ bg0.B := by
      intro heq
      have he'_eq : bg'.edgeCount = bg0.edgeCount := by
        rw [bg'.edgeCount_eq_sum_B, bg0.edgeCount_eq_sum_B]
        refine Finset.sum_congr heq (fun v hv => hdeg'_Beq v (heq.symm ▸ hv))
      have hs0_le_dB0 : s₀ ≤ dB0 := by
        have hsum : s₀ * (bg'.B.card : ℝ) ≤ (bg'.edgeCount : ℝ) := by
          calc
            s₀ * (bg'.B.card : ℝ) = ∑ _v ∈ bg'.B, s₀ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
            _ ≤ ∑ v ∈ bg'.B, (bg'.degB v : ℝ) := Finset.sum_le_sum (fun v hv => (hdeg'_B v hv).1)
            _ = (bg'.edgeCount : ℝ) := by exact_mod_cast bg'.edgeCount_eq_sum_B.symm
        rw [heq, he'_eq] at hsum
        exact (le_div_iff₀ hB0R).mpr hsum
      obtain ⟨vmax, hvmax_mem, hvmax_eq⟩ := Finset.exists_mem_eq_sup bg0.B hB0ne bg0.degB
      have hvmax_in : vmax ∈ bg'.B := heq.symm ▸ hvmax_mem
      have hlt2 : (bg0.degB vmax : ℝ) < 2 * s₀ := by
        rw [← hdeg'_Beq vmax hvmax_in]
        exact (hdeg'_B vmax hvmax_in).2
      have hΔeq : ΔB0 = (bg0.degB vmax : ℝ) := by dsimp only [ΔB0]; exact_mod_cast hvmax_eq
      have hΔgt : 500000 * dB0 < ΔB0 := by
        have := (lt_div_iff₀ hdB0_pos).mp hLB0
        linarith
      linarith
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hB'_sub, hne⟩)
  have hA'_card : bg'.A.card = bg0.A.card := congrArg Finset.card hA'_eq
  have hB'R : (0 : ℝ) < (bg'.B.card : ℝ) := Nat.cast_pos.mpr hB'_ne.card_pos
  have he'R : (0 : ℝ) < (bg'.edgeCount : ℝ) := Nat.cast_pos.mpr he'_pos
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  let dA' : ℝ := (bg'.edgeCount : ℝ) / (bg'.A.card : ℝ)
  let dB' : ℝ := (bg'.edgeCount : ℝ) / (bg'.B.card : ℝ)
  let ΔA' : ℝ := ((bg'.A.sup bg'.degA : ℕ) : ℝ)
  let ΔB' : ℝ := ((bg'.B.sup bg'.degB : ℕ) : ℝ)
  let LA' : ℝ := ΔA' / dA'
  let LB' : ℝ := ΔB' / dB'
  have hdA'_pos : 0 < dA' := div_pos he'R (by rw [hA'_card]; exact hA0R)
  have hdB'_pos : 0 < dB' := div_pos he'R hB'R
  have hdA'_ge : dA0 / (2 * (q : ℝ)) ≤ dA' := by
    dsimp only [dA0, dA']
    rw [hA'_card, div_div, mul_comm (bg0.A.card : ℝ), ← div_div]
    exact div_le_div_of_nonneg_right he'_ge hA0R.le
  have hdB'_ge_s0 : s₀ ≤ dB' := by
    have hsum : s₀ * (bg'.B.card : ℝ) ≤ (bg'.edgeCount : ℝ) := by
      calc
        s₀ * (bg'.B.card : ℝ) = ∑ _v ∈ bg'.B, s₀ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ v ∈ bg'.B, (bg'.degB v : ℝ) := Finset.sum_le_sum (fun v hv => (hdeg'_B v hv).1)
        _ = (bg'.edgeCount : ℝ) := by exact_mod_cast bg'.edgeCount_eq_sum_B.symm
    exact (le_div_iff₀ hB'R).mpr hsum
  have hdB'_ge : dB0 / 2 ≤ dB' := hs0_lo.trans hdB'_ge_s0
  have hΔA'_le : ΔA' ≤ ΔA0 := by
    dsimp only [ΔA', ΔA0]
    have hle : bg'.A.sup bg'.degA ≤ bg0.A.sup bg0.degA := by
      refine Finset.sup_le (fun u hu => ?_)
      have h1 : bg'.degA u ≤ bg0.degA u := hdeg'_A u hu
      have hu0 : u ∈ bg0.A := hA'_eq ▸ hu
      exact h1.trans (Finset.le_sup (f := bg0.degA) hu0)
    exact_mod_cast hle
  have hΔB'_le : ΔB' ≤ 2 * s₀ := by
    obtain ⟨v', hv'mem, hv'eq⟩ := Finset.exists_mem_eq_sup bg'.B hB'_ne bg'.degB
    have h1 : ΔB' = (bg'.degB v' : ℝ) := by dsimp only [ΔB']; exact_mod_cast hv'eq
    rw [h1]; exact (hdeg'_B v' hv'mem).2.le
  have hLA'_le : LA' ≤ 2 * (q : ℝ) * LA0 := by
    dsimp only [LA', LA0]
    have h1 : ΔA' / dA' ≤ ΔA0 / (dA0 / (2 * (q : ℝ))) :=
      div_le_div₀ (by positivity) hΔA'_le (by positivity) hdA'_ge
    have h2 : ΔA0 / (dA0 / (2 * (q : ℝ))) = 2 * (q : ℝ) * (ΔA0 / dA0) := by
      field_simp [hdA0_pos.ne', hqR.ne']
    linarith
  have hLB'_le : LB' ≤ 2 := by
    dsimp only [LB']
    rw [div_le_iff₀ hdB'_pos]
    linarith
  have hLA'_pos : 0 < LA' := by
    have hsum : (bg'.edgeCount : ℝ) ≤ (bg'.A.card : ℝ) * ΔA' := by
      calc
        (bg'.edgeCount : ℝ) = ∑ u ∈ bg'.A, (bg'.degA u : ℝ) := by exact_mod_cast rfl
        _ ≤ ∑ _u ∈ bg'.A, ΔA' := Finset.sum_le_sum (fun u hu => Nat.cast_le.mpr (Finset.le_sup (f := bg'.degA) hu))
        _ = (bg'.A.card : ℝ) * ΔA' := by rw [Finset.sum_const, nsmul_eq_mul]
    have hdA'_le : dA' ≤ ΔA' := (div_le_iff₀ (by rw [hA'_card]; exact hA0R)).mpr (by linarith)
    have : 1 ≤ LA' := (one_le_div hdA'_pos).mpr hdA'_le
    linarith
  have hLB'_pos : 0 < LB' := by
    have hsum : (bg'.edgeCount : ℝ) ≤ (bg'.B.card : ℝ) * ΔB' := by
      calc
        (bg'.edgeCount : ℝ) = ∑ v ∈ bg'.B, (bg'.degB v : ℝ) := by exact_mod_cast bg'.edgeCount_eq_sum_B
        _ ≤ ∑ _v ∈ bg'.B, ΔB' := Finset.sum_le_sum (fun v hv => Nat.cast_le.mpr (Finset.le_sup (f := bg'.degB) hv))
        _ = (bg'.B.card : ℝ) * ΔB' := by rw [Finset.sum_const, nsmul_eq_mul]
    have hdB'_le : dB' ≤ ΔB' := (div_le_iff₀ hB'R).mpr (by linarith)
    have : 1 ≤ LB' := (one_le_div hdB'_pos).mpr hdB'_le
    linarith
  have hmin_ge : min dA0 dB0 / (2 * (q : ℝ)) ≤ min dA' dB' := by
    apply le_min
    · exact (div_le_div_of_nonneg_right (min_le_left dA0 dB0) (by positivity)).trans hdA'_ge
    · have h1 : min dA0 dB0 / (2 * (q : ℝ)) ≤ dB0 / 2 := by
        have hq1R : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
        have h2 : dB0 / (2 * (q : ℝ)) ≤ dB0 / 2 :=
          div_le_div_of_nonneg_left hdB0_pos.le (by norm_num) (by linarith)
        exact (div_le_div_of_nonneg_right (min_le_right dA0 dB0) (by positivity)).trans h2
      exact h1.trans hdB'_ge
  have hprod_le : LA' * LB' ≤ 4 * (q : ℝ) * LA0 := by
    have := mul_le_mul hLA'_le hLB'_le hLB'_pos.le (by positivity)
    linarith
  refine ⟨bg', he'_pos, by omega, ?_⟩
  change min dA0 dB0 / (LA0 * LB0) ≤ min dA' dB' / (LA' * LB')
  have h1 : min dA0 dB0 / (2 * (q : ℝ)) / (4 * (q : ℝ) * LA0) ≤ min dA' dB' / (LA' * LB') :=
    div_le_div₀ (by positivity) hmin_ge (by positivity) hprod_le
  have h2 : min dA0 dB0 / (2 * (q : ℝ)) / (4 * (q : ℝ) * LA0) =
      min dA0 dB0 / (8 * (q : ℝ) ^ 2 * LA0) := by
    rw [div_div]; congr 1; ring
  have h3 : min dA0 dB0 / (LA0 * LB0) ≤ min dA0 dB0 / (8 * (q : ℝ) ^ 2 * LA0) := by
    apply div_le_div_of_nonneg_left (le_min hdA0_pos.le hdB0_pos.le) (by positivity)
    have hLA0_pos : 0 < LA0 := by linarith
    nlinarith
  exact h3.trans (by rwa [← h2])

open scoped Classical in
/-- Theorem A (Polynomial-loss regularization of bipartite graphs):
    Every nonempty bipartite subgraph contains a `(64 * 500000 ^ 2)`-balanced subgraph
    with at least `bg.dOut / 8 + 1` vertices and `(bg.dOut / 16) * |V|` edges. -/
private lemma bipSub_poly_reg {n : ℕ} {G : SimpleGraph (Fin n)} :
    ∀ (m : ℕ) (bg : BipSub G), bg.A.card + bg.B.card ≤ m →
      0 < bg.edgeCount →
      ∃ H : G.Subgraph, IsBalanced H.coe (64 * (500000 : ℝ) ^ 2) ∧
        bg.dOut / 8 + 1 ≤ (H.verts.ncard : ℝ) ∧
        (bg.dOut / 16) * (H.verts.ncard : ℝ) ≤ (H.edgeSet.ncard : ℝ) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro bg hcard he
    obtain ⟨hAne, hBne, u0, hu0, v0, hv0, huv0⟩ := bg.edgeCount_pos_iff he
    have hAR : (0 : ℝ) < (bg.A.card : ℝ) := Nat.cast_pos.mpr hAne.card_pos
    have hBR : (0 : ℝ) < (bg.B.card : ℝ) := Nat.cast_pos.mpr hBne.card_pos
    have heR : (0 : ℝ) < (bg.edgeCount : ℝ) := Nat.cast_pos.mpr he
    let dA : ℝ := (bg.edgeCount : ℝ) / (bg.A.card : ℝ)
    let dB : ℝ := (bg.edgeCount : ℝ) / (bg.B.card : ℝ)
    let ΔA : ℝ := ((bg.A.sup bg.degA : ℕ) : ℝ)
    let ΔB : ℝ := ((bg.B.sup bg.degB : ℕ) : ℝ)
    let LA : ℝ := ΔA / dA
    let LB : ℝ := ΔB / dB
    have hdA_pos : 0 < dA := div_pos heR hAR
    have hdB_pos : 0 < dB := div_pos heR hBR
    have hdegA_le : ∀ u ∈ bg.A, (bg.degA u : ℝ) ≤ ΔA :=
      fun u hu => Nat.cast_le.mpr (Finset.le_sup (f := bg.degA) hu)
    have hdegB_le : ∀ v ∈ bg.B, (bg.degB v : ℝ) ≤ ΔB :=
      fun v hv => Nat.cast_le.mpr (Finset.le_sup (f := bg.degB) hv)
    have hLA_ge1 : 1 ≤ LA := by
      have hsum : (bg.edgeCount : ℝ) ≤ (bg.A.card : ℝ) * ΔA := by
        calc
          (bg.edgeCount : ℝ) = ∑ u ∈ bg.A, (bg.degA u : ℝ) := by exact_mod_cast rfl
          _ ≤ ∑ _u ∈ bg.A, ΔA := Finset.sum_le_sum (fun u hu => hdegA_le u hu)
          _ = (bg.A.card : ℝ) * ΔA := by rw [Finset.sum_const, nsmul_eq_mul]
      exact (one_le_div hdA_pos).mpr ((div_le_iff₀ hAR).mpr (by linarith))
    have hLB_ge1 : 1 ≤ LB := by
      have hsum : (bg.edgeCount : ℝ) ≤ (bg.B.card : ℝ) * ΔB := by
        calc
          (bg.edgeCount : ℝ) = ∑ v ∈ bg.B, (bg.degB v : ℝ) := by exact_mod_cast bg.edgeCount_eq_sum_B
          _ ≤ ∑ _v ∈ bg.B, ΔB := Finset.sum_le_sum (fun v hv => hdegB_le v hv)
          _ = (bg.B.card : ℝ) * ΔB := by rw [Finset.sum_const, nsmul_eq_mul]
      exact (one_le_div hdB_pos).mpr ((div_le_iff₀ hBR).mpr (by linarith))
    have hdout_le_min : bg.dOut ≤ min dA dB := by
      change min dA dB / (LA * LB) ≤ min dA dB
      have hprod : 1 ≤ LA * LB := by nlinarith
      exact div_le_self (le_min hdA_pos.le hdB_pos.le) hprod
    -- Case 0: min(dA, dB) < 1 → a single edge K_2 works!
    by_cases hmin_lt : min dA dB < 1
    · have hne_uv : u0 ≠ v0 := bg.H.ne_of_adj huv0
      let sub := toSubgraph bg.H bg.le_G {u0, v0}
      have hverts : sub.verts.ncard = 2 := by
        rw [toSubgraph_verts_ncard, Finset.card_pair hne_uv]
      have hdeg_one : ∀ x ∈ ({u0, v0} : Finset (Fin n)),
          (({u0, v0} : Finset (Fin n)).filter (bg.H.Adj x)).card = 1 := by
        intro x hx
        rcases Finset.mem_insert.mp hx with hx_eq | hx'
        · subst x
          have hflt : ({u0, v0} : Finset (Fin n)).filter (bg.H.Adj u0) = {v0} := by
            ext w; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, hadj⟩
              · exact False.elim (bg.H.loopless.irrefl _ hadj)
              · rfl
            · rintro rfl; exact ⟨Or.inr rfl, huv0⟩
          rw [hflt, Finset.card_singleton]
        · have hx_eq : x = v0 := Finset.mem_singleton.mp hx'
          subst x
          have hflt : ({u0, v0} : Finset (Fin n)).filter (bg.H.Adj v0) = {u0} := by
            ext w; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, hadj⟩
              · rfl
              · exact False.elim (bg.H.loopless.irrefl _ hadj)
            · rintro rfl; exact ⟨Or.inl rfl, bg.H.adj_symm huv0⟩
          rw [hflt, Finset.card_singleton]
      have hedges : sub.edgeSet.ncard = 1 := by
        have htwice := toSubgraph_sum_degree_eq_twice_edges bg.H bg.le_G {u0, v0}
        have hsum2 : ∑ x ∈ ({u0, v0} : Finset (Fin n)), (({u0, v0} : Finset (Fin n)).filter (bg.H.Adj x)).card = 2 := by
          rw [Finset.sum_pair hne_uv, hdeg_one u0 (by simp), hdeg_one v0 (by simp)]
        dsimp only [sub]; omega
      refine ⟨sub, ?_, ?_, ?_⟩
      · unfold SimpleGraph.IsBalanced
        have hne_sub : Nonempty sub.verts := ⟨⟨u0, by simp [sub, toSubgraph]⟩⟩
        obtain ⟨vmin, hvmin⟩ := sub.coe.exists_minimal_degree_vertex
        obtain ⟨vmax, hvmax⟩ := sub.coe.exists_maximal_degree_vertex
        have hmin1 : sub.coe.minDegree = 1 := by
          rw [hvmin]
          have h1 := toSubgraph_coe_degree bg.H bg.le_G {u0, v0} vmin (inst := Subtype.fintype _)
          have h2 : vmin.1 ∈ ({u0, v0} : Finset (Fin n)) := vmin.2
          rw [hdeg_one vmin.1 h2] at h1
          exact h1
        have hmax1 : sub.coe.maxDegree = 1 := by
          rw [hvmax]
          have h1 := toSubgraph_coe_degree bg.H bg.le_G {u0, v0} vmax (inst := Subtype.fintype _)
          have h2 : vmax.1 ∈ ({u0, v0} : Finset (Fin n)) := vmax.2
          rw [hdeg_one vmax.1 h2] at h1
          exact h1
        rw [hmin1, hmax1]; norm_num
      · rw [hverts]; push_cast; linarith
      · rw [hverts, hedges]; push_cast; linarith
    push Not at hmin_lt
    -- Case 1: LB > 500000 → bucket B and apply IH
    by_cases hLB_gt : (500000 : ℝ) < LB
    · obtain ⟨bg', he', hlt', hdout'⟩ := bipSub_poly_reg_step_B bg he hLB_gt
      obtain ⟨H, hbal, hverts, hedges⟩ := ih (bg'.A.card + bg'.B.card) (by omega) bg' le_rfl he'
      refine ⟨H, hbal, by linarith, ?_⟩
      have hmul : (bg.dOut / 16) * (H.verts.ncard : ℝ) ≤ (bg'.dOut / 16) * (H.verts.ncard : ℝ) := by gcongr
      exact hmul.trans hedges
    · push Not at hLB_gt
      -- Case 2: LA > 500000 → swap, bucket B, and apply IH
      by_cases hLA_gt : (500000 : ℝ) < LA
      · have he_sw : 0 < bg.swap.edgeCount := by rw [bg.swap_edgeCount]; exact he
        have hLB_sw : (500000 : ℝ) <
            ((bg.swap.B.sup bg.swap.degB : ℕ) : ℝ) / ((bg.swap.edgeCount : ℝ) / (bg.swap.B.card : ℝ)) := by
          change (500000 : ℝ) < ((bg.A.sup bg.degA : ℕ) : ℝ) / ((bg.swap.edgeCount : ℝ) / (bg.A.card : ℝ))
          rw [bg.swap_edgeCount]; exact hLA_gt
        obtain ⟨bg', he', hlt', hdout'⟩ := bipSub_poly_reg_step_B bg.swap he_sw hLB_sw
        have hlt_m : bg'.A.card + bg'.B.card < m := by
          have : bg.swap.A.card + bg.swap.B.card = bg.A.card + bg.B.card := Nat.add_comm _ _
          omega
        obtain ⟨H, hbal, hverts, hedges⟩ := ih (bg'.A.card + bg'.B.card) hlt_m bg' le_rfl he'
        rw [bg.swap_dOut] at hdout'
        refine ⟨H, hbal, by linarith, ?_⟩
        have hmul : (bg.dOut / 16) * (H.verts.ncard : ℝ) ≤ (bg'.dOut / 16) * (H.verts.ncard : ℝ) := by gcongr
        exact hmul.trans hedges
      · push Not at hLA_gt
        -- Case 3 (Base case): LA ≤ 500000, LB ≤ 500000, 1 ≤ min dA dB
        have hbase_degA : ∀ u ∈ bg.A, (bg.degA u : ℝ) ≤ (500000 : ℝ) * dA := fun u hu =>
          (hdegA_le u hu).trans ((div_le_iff₀ hdA_pos).mp hLA_gt)
        have hbase_degB : ∀ v ∈ bg.B, (bg.degB v : ℝ) ≤ (500000 : ℝ) * dB := fun v hv =>
          (hdegB_le v hv).trans ((div_le_iff₀ hdB_pos).mp hLB_gt)
        by_cases hdle : dB ≤ dA
        · have hdB_ge1 : (1 : ℝ) ≤ dB := by linarith [min_le_right dA dB]
          obtain ⟨H, hbal, hverts, hedges⟩ :=
            bipSub_poly_reg_base bg he (C₀ := 500000) (by norm_num) hdle hdB_ge1 hbase_degA hbase_degB
          have hdout_le_dB : bg.dOut ≤ dB := hdout_le_min.trans (min_le_right dA dB)
          refine ⟨H, hbal, by linarith, ?_⟩
          have hmul : (bg.dOut / 16) * (H.verts.ncard : ℝ) ≤ (dB / 16) * (H.verts.ncard : ℝ) := by gcongr
          exact hmul.trans hedges
        · push Not at hdle
          have hdA_ge1 : (1 : ℝ) ≤ dA := by linarith [min_le_left dA dB]
          have he_sw : 0 < bg.swap.edgeCount := by rw [bg.swap_edgeCount]; exact he
          have h1 : (bg.swap.edgeCount : ℝ) / (bg.swap.B.card : ℝ) ≤ (bg.swap.edgeCount : ℝ) / (bg.swap.A.card : ℝ) := by
            change (bg.swap.edgeCount : ℝ) / (bg.A.card : ℝ) ≤ (bg.swap.edgeCount : ℝ) / (bg.B.card : ℝ)
            rw [bg.swap_edgeCount]; exact hdle.le
          have h2 : (1 : ℝ) ≤ (bg.swap.edgeCount : ℝ) / (bg.swap.B.card : ℝ) := by
            change (1 : ℝ) ≤ (bg.swap.edgeCount : ℝ) / (bg.A.card : ℝ)
            rw [bg.swap_edgeCount]; exact hdA_ge1
          have h3 : ∀ u ∈ bg.swap.A, (bg.swap.degA u : ℝ) ≤ 500000 * ((bg.swap.edgeCount : ℝ) / (bg.swap.A.card : ℝ)) := by
            intro u hu
            change (bg.degB u : ℝ) ≤ 500000 * ((bg.swap.edgeCount : ℝ) / (bg.B.card : ℝ))
            rw [bg.swap_edgeCount]; exact hbase_degB u hu
          have h4 : ∀ v ∈ bg.swap.B, (bg.swap.degB v : ℝ) ≤ 500000 * ((bg.swap.edgeCount : ℝ) / (bg.swap.B.card : ℝ)) := by
            intro v hv
            change (bg.degA v : ℝ) ≤ 500000 * ((bg.swap.edgeCount : ℝ) / (bg.A.card : ℝ))
            rw [bg.swap_edgeCount]; exact hbase_degA v hv
          obtain ⟨H, hbal, hverts, hedges⟩ :=
            bipSub_poly_reg_base bg.swap he_sw (C₀ := 500000) (by norm_num) h1 h2 h3 h4
          have hverts' : dA / 8 + 1 ≤ (H.verts.ncard : ℝ) := by
            change ((bg.swap.edgeCount : ℝ) / (bg.A.card : ℝ)) / 8 + 1 ≤ _ at hverts
            rwa [bg.swap_edgeCount] at hverts
          have hedges' : (dA / 16) * (H.verts.ncard : ℝ) ≤ (H.edgeSet.ncard : ℝ) := by
            change (((bg.swap.edgeCount : ℝ) / (bg.A.card : ℝ)) / 16) * _ ≤ _ at hedges
            rwa [bg.swap_edgeCount] at hedges
          have hdout_le_dA : bg.dOut ≤ dA := hdout_le_min.trans (min_le_left dA dB)
          refine ⟨H, hbal, by linarith, ?_⟩
          have hmul : (bg.dOut / 16) * (H.verts.ncard : ℝ) ≤ (dA / 16) * (H.verts.ncard : ℝ) := by gcongr
          exact hmul.trans hedges'

open scoped Classical in
/-- Convenient wrapper for Theorem A using any upper bounds `ΔA_ub, ΔB_ub` on the maximum degrees. -/
private lemma bipSub_poly_reg_ub {n : ℕ} {G : SimpleGraph (Fin n)} (bg : BipSub G)
    (he : 0 < bg.edgeCount) {ΔA_ub ΔB_ub : ℝ}
    (hΔA : ∀ u ∈ bg.A, (bg.degA u : ℝ) ≤ ΔA_ub)
    (hΔB : ∀ v ∈ bg.B, (bg.degB v : ℝ) ≤ ΔB_ub) :
    let dA : ℝ := (bg.edgeCount : ℝ) / (bg.A.card : ℝ)
    let dB : ℝ := (bg.edgeCount : ℝ) / (bg.B.card : ℝ)
    let d_out : ℝ := min dA dB / ((ΔA_ub / dA) * (ΔB_ub / dB))
    ∃ H : G.Subgraph, IsBalanced H.coe (64 * (500000 : ℝ) ^ 2) ∧
      d_out / 8 + 1 ≤ (H.verts.ncard : ℝ) ∧
      (d_out / 16) * (H.verts.ncard : ℝ) ≤ (H.edgeSet.ncard : ℝ) := by
  dsimp only
  obtain ⟨hAne, hBne, _⟩ := bg.edgeCount_pos_iff he
  have hAR : (0 : ℝ) < (bg.A.card : ℝ) := Nat.cast_pos.mpr hAne.card_pos
  have hBR : (0 : ℝ) < (bg.B.card : ℝ) := Nat.cast_pos.mpr hBne.card_pos
  have heR : (0 : ℝ) < (bg.edgeCount : ℝ) := Nat.cast_pos.mpr he
  let dA : ℝ := (bg.edgeCount : ℝ) / (bg.A.card : ℝ)
  let dB : ℝ := (bg.edgeCount : ℝ) / (bg.B.card : ℝ)
  let ΔA : ℝ := ((bg.A.sup bg.degA : ℕ) : ℝ)
  let ΔB : ℝ := ((bg.B.sup bg.degB : ℕ) : ℝ)
  have hdA_pos : 0 < dA := div_pos heR hAR
  have hdB_pos : 0 < dB := div_pos heR hBR
  have hΔA_le : ΔA ≤ ΔA_ub := by
    obtain ⟨u, hu, heq⟩ := Finset.exists_mem_eq_sup bg.A hAne bg.degA
    have : ΔA = (bg.degA u : ℝ) := by dsimp only [ΔA]; exact_mod_cast heq
    rw [this]; exact hΔA u hu
  have hΔB_le : ΔB ≤ ΔB_ub := by
    obtain ⟨v, hv, heq⟩ := Finset.exists_mem_eq_sup bg.B hBne bg.degB
    have : ΔB = (bg.degB v : ℝ) := by dsimp only [ΔB]; exact_mod_cast heq
    rw [this]; exact hΔB v hv
  have hLA_pos : 0 < ΔA / dA := by
    have hsum : (bg.edgeCount : ℝ) ≤ (bg.A.card : ℝ) * ΔA := by
      calc
        (bg.edgeCount : ℝ) = ∑ u ∈ bg.A, (bg.degA u : ℝ) := by exact_mod_cast rfl
        _ ≤ ∑ _u ∈ bg.A, ΔA := Finset.sum_le_sum (fun u hu => Nat.cast_le.mpr (Finset.le_sup (f := bg.degA) hu))
        _ = (bg.A.card : ℝ) * ΔA := by rw [Finset.sum_const, nsmul_eq_mul]
    have hdA_le : dA ≤ ΔA := (div_le_iff₀ hAR).mpr (by linarith)
    have : 1 ≤ ΔA / dA := (one_le_div hdA_pos).mpr hdA_le
    linarith
  have hLB_pos : 0 < ΔB / dB := by
    have hsum : (bg.edgeCount : ℝ) ≤ (bg.B.card : ℝ) * ΔB := by
      calc
        (bg.edgeCount : ℝ) = ∑ v ∈ bg.B, (bg.degB v : ℝ) := by exact_mod_cast bg.edgeCount_eq_sum_B
        _ ≤ ∑ _v ∈ bg.B, ΔB := Finset.sum_le_sum (fun v hv => Nat.cast_le.mpr (Finset.le_sup (f := bg.degB) hv))
        _ = (bg.B.card : ℝ) * ΔB := by rw [Finset.sum_const, nsmul_eq_mul]
    have hdB_le : dB ≤ ΔB := (div_le_iff₀ hBR).mpr (by linarith)
    have : 1 ≤ ΔB / dB := (one_le_div hdB_pos).mpr hdB_le
    linarith
  have hLA_ub_nn : 0 ≤ ΔA_ub / dA := le_trans hLA_pos.le (div_le_div_of_nonneg_right hΔA_le hdA_pos.le)
  obtain ⟨H, hbal, hverts, hedges⟩ := bipSub_poly_reg (bg.A.card + bg.B.card) bg le_rfl he
  have hle : min dA dB / ((ΔA_ub / dA) * (ΔB_ub / dB)) ≤ bg.dOut := by
    change min dA dB / ((ΔA_ub / dA) * (ΔB_ub / dB)) ≤ min dA dB / ((ΔA / dA) * (ΔB / dB))
    apply div_le_div_of_nonneg_left (le_min hdA_pos.le hdB_pos.le) (by positivity)
    exact mul_le_mul (div_le_div_of_nonneg_right hΔA_le hdA_pos.le)
      (div_le_div_of_nonneg_right hΔB_le hdB_pos.le) hLB_pos.le hLA_ub_nn
  refine ⟨H, hbal, ?_, ?_⟩
  · change min dA dB / ((ΔA_ub / dA) * (ΔB_ub / dB)) / 8 + 1 ≤ _; linarith
  · change (min dA dB / ((ΔA_ub / dA) * (ΔB_ub / dB)) / 16) * (H.verts.ncard : ℝ) ≤ _
    have hmul : (min dA dB / ((ΔA_ub / dA) * (ΔB_ub / dB)) / 16) * (H.verts.ncard : ℝ) ≤
        (bg.dOut / 16) * (H.verts.ncard : ℝ) := by gcongr
    exact hmul.trans hedges

/-! #### Lemma 3.1 (Kővári–Sós–Turán) & Lemma 3.2 (Greedy Codegree Cleaning) -/

private def HasKtt {n : ℕ} (G : SimpleGraph (Fin n)) (t : ℕ) : Prop :=
  ∃ U W : Finset (Fin n), Disjoint U W ∧ U.card = t ∧ W.card = t ∧
    ∀ u ∈ U, ∀ w ∈ W, G.Adj u w

private lemma sum_choose_ge_of_sum_ge {α : Type*} (T : Finset α) (d : α → ℕ)
    {t : ℕ} (ht : 2 ≤ t) (hT : T.Nonempty)
    (hsum : 2 * (t : ℝ) * (T.card : ℝ) ≤ ∑ v ∈ T, (d v : ℝ)) :
    (T.card : ℝ) * ((∑ v ∈ T, (d v : ℝ)) / (2 * (T.card : ℝ))) ^ t ≤
      (t.factorial : ℝ) * ∑ v ∈ T, ((d v).choose t : ℝ) := by
  have hTR : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr hT.card_pos
  let g : ℕ → ℝ := fun m => max ((m : ℝ) - (t : ℝ)) 0
  have hg_le : ∀ m : ℕ, (g m) ^ t ≤ (t.factorial : ℝ) * ((m.choose t : ℕ) : ℝ) := by
    intro m
    by_cases hmt : m ≤ t
    · have hg0 : g m = 0 := by
        dsimp only [g]
        have : (m : ℝ) ≤ (t : ℝ) := by exact_mod_cast hmt
        exact max_eq_right (by linarith)
      rw [hg0, zero_pow (by omega)]
      positivity
    · push Not at hmt
      have hg_eq : g m = ((m - t : ℕ) : ℝ) := by
        dsimp only [g]
        have h1 : (t : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmt.le
        rw [max_eq_left (by linarith), Nat.cast_sub hmt.le]
      rw [hg_eq]
      have hdesc : (m - t) ^ t ≤ m.descFactorial t := by
        rw [Nat.descFactorial_eq_prod_range]
        calc
          (m - t) ^ t = ∏ _i ∈ Finset.range t, (m - t) := by rw [Finset.prod_const, Finset.card_range]
          _ ≤ ∏ i ∈ Finset.range t, (m - i) := by
              gcongr with i hi
              have hi_lt : i < t := Finset.mem_range.mp hi
              omega
      have hfac : m.descFactorial t = t.factorial * m.choose t := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]
      rw [hfac] at hdesc
      exact_mod_cast hdesc
  have hg_sum : (∑ v ∈ T, (d v : ℝ)) / 2 ≤ ∑ v ∈ T, g (d v) := by
    have h1 : ∑ v ∈ T, ((d v : ℝ) - (t : ℝ)) ≤ ∑ v ∈ T, g (d v) :=
      Finset.sum_le_sum (fun v _ => le_max_left _ _)
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h1
    linarith
  have hconvex : ((∑ v ∈ T, g (d v)) / (T.card : ℝ)) ^ t ≤
      (∑ v ∈ T, (g (d v)) ^ t) / (T.card : ℝ) := by
    have hconv := (convexOn_pow t).map_sum_le (t := T)
      (w := fun _ => (1 : ℝ) / (T.card : ℝ)) (p := fun v => g (d v))
      (fun _ _ => by positivity)
      (by rw [Finset.sum_const, nsmul_eq_mul]; field_simp [hTR.ne'])
      (fun v _ => Set.mem_Ici.mpr (le_max_right _ _))
    simp only [smul_eq_mul] at hconv
    have hL : ∑ v ∈ T, (1 / (T.card : ℝ)) * g (d v) = (∑ v ∈ T, g (d v)) / (T.card : ℝ) := by
      rw [← Finset.mul_sum, one_div, inv_mul_eq_div]
    have hR : ∑ v ∈ T, (1 / (T.card : ℝ)) * (g (d v)) ^ t = (∑ v ∈ T, (g (d v)) ^ t) / (T.card : ℝ) := by
      rw [← Finset.mul_sum, one_div, inv_mul_eq_div]
    rwa [hL, hR] at hconv
  have hstep1 : ((∑ v ∈ T, (d v : ℝ)) / (2 * (T.card : ℝ))) ^ t ≤ ((∑ v ∈ T, g (d v)) / (T.card : ℝ)) ^ t := by
    refine pow_le_pow_left₀ (by positivity) ?_ t
    rw [div_mul_eq_div_div, div_le_div_iff_of_pos_right hTR]
    exact hg_sum
  have hstep2 : (T.card : ℝ) * ((∑ v ∈ T, (d v : ℝ)) / (2 * (T.card : ℝ))) ^ t ≤ ∑ v ∈ T, (g (d v)) ^ t := by
    have := mul_le_mul_of_nonneg_left (hstep1.trans hconvex) hTR.le
    rwa [mul_div_cancel₀ _ hTR.ne'] at this
  calc
    (T.card : ℝ) * ((∑ v ∈ T, (d v : ℝ)) / (2 * (T.card : ℝ))) ^ t
      ≤ ∑ v ∈ T, (g (d v)) ^ t := hstep2
    _ ≤ ∑ v ∈ T, (t.factorial : ℝ) * ((d v).choose t : ℝ) :=
        Finset.sum_le_sum (fun v _ => hg_le (d v))
    _ = (t.factorial : ℝ) * ∑ v ∈ T, ((d v).choose t : ℝ) := (Finset.mul_sum ..).symm

open scoped Classical in
/-- Lemma 3.1 (Kővári–Sós–Turán): if a bipartite subgraph `bg` of a `K_{t,t}`-free graph
    has left degrees all at least `2 t |B|^(1 - 1/t)`, then `e(bg) ≤ 2 t |B|`. -/
private lemma kst_bipartite_edges_le {n t : ℕ} {G : SimpleGraph (Fin n)} (ht : 2 ≤ t)
    (hfree : ¬ HasKtt G t) (bg : BipSub G)
    (hdeg : ∀ u ∈ bg.A, 2 * (t : ℝ) * (bg.B.card : ℝ) ^ (1 - 1 / (t : ℝ)) ≤ (bg.degA u : ℝ)) :
    (bg.edgeCount : ℝ) ≤ 2 * (t : ℝ) * (bg.B.card : ℝ) := by
  by_contra hgt
  push Not at hgt
  have he_posR : (0 : ℝ) < (bg.edgeCount : ℝ) := lt_of_le_of_lt (by positivity) hgt
  have he_pos : 0 < bg.edgeCount := by exact_mod_cast he_posR
  obtain ⟨hAne, hBne, _⟩ := bg.edgeCount_pos_iff he_pos
  have hBR : (0 : ℝ) < (bg.B.card : ℝ) := Nat.cast_pos.mpr hBne.card_pos
  have htR : (0 : ℝ) < (t : ℝ) := by positivity
  -- Double count t-stars centered in B
  have hdouble : ∑ v ∈ bg.B, (bg.degB v).choose t =
      ∑ U ∈ bg.A.powersetCard t, (bg.B.filter (fun v => ∀ u ∈ U, bg.H.Adj u v)).card := by
    have hL : ∀ v ∈ bg.B, (bg.degB v).choose t =
        ((bg.A.powersetCard t).filter (fun U => ∀ u ∈ U, bg.H.Adj u v)).card := by
      intro v _
      unfold BipSub.degB
      rw [← Finset.card_powersetCard]
      congr 1; ext U
      simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_iff]
      constructor
      · rintro ⟨hsub, hcard⟩
        refine ⟨⟨fun u hu => (hsub hu).1, hcard⟩, fun u hu => ?_⟩
        exact bg.H.adj_symm (hsub hu).2
      · rintro ⟨⟨hsub, hcard⟩, hadj⟩
        exact ⟨fun u hu => ⟨hsub hu, bg.H.adj_symm (hadj u hu)⟩, hcard⟩
    rw [Finset.sum_congr rfl hL]
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  have hcodeg_le : ∀ U ∈ bg.A.powersetCard t,
      (bg.B.filter (fun v => ∀ u ∈ U, bg.H.Adj u v)).card ≤ t - 1 := by
    intro U hU
    by_contra hge
    push Not at hge
    have ht_le : t ≤ (bg.B.filter (fun v => ∀ u ∈ U, bg.H.Adj u v)).card := by omega
    obtain ⟨W, hWsub, hWcard⟩ := Finset.exists_subset_card_eq ht_le
    obtain ⟨hUA, hUcard⟩ := Finset.mem_powersetCard.mp hU
    have hWB : W ⊆ bg.B := hWsub.trans (Finset.filter_subset _ _)
    refine hfree ⟨U, W, Disjoint.mono hUA hWB bg.disj, hUcard, hWcard, fun u hu w hw => ?_⟩
    exact bg.le_G ((Finset.mem_filter.mp (hWsub hw)).2 u hu)
  have hupper : (t.factorial : ℝ) * ∑ v ∈ bg.B, ((bg.degB v).choose t : ℝ) <
      (t : ℝ) * (bg.A.card : ℝ) ^ t := by
    have hsum_le : ∑ v ∈ bg.B, (bg.degB v).choose t ≤ (t - 1) * (bg.A.card.choose t) := by
      rw [hdouble]
      calc
        ∑ U ∈ bg.A.powersetCard t, (bg.B.filter (fun v => ∀ u ∈ U, bg.H.Adj u v)).card
          ≤ ∑ _U ∈ bg.A.powersetCard t, (t - 1) := Finset.sum_le_sum hcodeg_le
        _ = (bg.A.powersetCard t).card * (t - 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ = (t - 1) * bg.A.card.choose t := by rw [Finset.card_powersetCard, mul_comm]
    have hfac_le : t.factorial * ∑ v ∈ bg.B, (bg.degB v).choose t ≤ (t - 1) * bg.A.card ^ t := by
      calc
        t.factorial * ∑ v ∈ bg.B, (bg.degB v).choose t
          ≤ t.factorial * ((t - 1) * bg.A.card.choose t) := Nat.mul_le_mul_left _ hsum_le
        _ = (t - 1) * (t.factorial * bg.A.card.choose t) := by ring
        _ = (t - 1) * bg.A.card.descFactorial t := by rw [Nat.descFactorial_eq_factorial_mul_choose]
        _ ≤ (t - 1) * bg.A.card ^ t := Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _)
    have hfacR : (t.factorial : ℝ) * ∑ v ∈ bg.B, ((bg.degB v).choose t : ℝ) ≤
        ((t - 1 : ℕ) : ℝ) * (bg.A.card : ℝ) ^ t := by
      have := (Nat.cast_le (α := ℝ)).mpr hfac_le
      push_cast at this
      exact this
    have hApos : (0 : ℝ) < (bg.A.card : ℝ) ^ t := pow_pos (Nat.cast_pos.mpr hAne.card_pos) t
    have htm1 : ((t - 1 : ℕ) : ℝ) < (t : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ t)]; push_cast; linarith
    exact lt_of_le_of_lt hfacR (mul_lt_mul_of_pos_right htm1 hApos)
  have hlower : (bg.B.card : ℝ) * ((bg.edgeCount : ℝ) / (2 * (bg.B.card : ℝ))) ^ t ≤
      (t.factorial : ℝ) * ∑ v ∈ bg.B, ((bg.degB v).choose t : ℝ) := by
    have hsumB : ∑ v ∈ bg.B, (bg.degB v : ℝ) = (bg.edgeCount : ℝ) := by
      exact_mod_cast bg.edgeCount_eq_sum_B.symm
    have h := sum_choose_ge_of_sum_ge bg.B bg.degB ht hBne (by rw [hsumB]; exact hgt.le)
    rwa [hsumB] at h
  have hA_le : (bg.A.card : ℝ) ≤ (bg.edgeCount : ℝ) / (2 * (t : ℝ) * (bg.B.card : ℝ) ^ (1 - 1 / (t : ℝ))) := by
    have hsumA : (2 * (t : ℝ) * (bg.B.card : ℝ) ^ (1 - 1 / (t : ℝ))) * (bg.A.card : ℝ) ≤ (bg.edgeCount : ℝ) := by
      calc
        (2 * (t : ℝ) * (bg.B.card : ℝ) ^ (1 - 1 / (t : ℝ))) * (bg.A.card : ℝ)
          = ∑ _u ∈ bg.A, (2 * (t : ℝ) * (bg.B.card : ℝ) ^ (1 - 1 / (t : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ u ∈ bg.A, (bg.degA u : ℝ) := Finset.sum_le_sum hdeg
        _ = (bg.edgeCount : ℝ) := by exact_mod_cast rfl
    exact (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hBpow : ((bg.B.card : ℝ) ^ (1 - 1 / (t : ℝ))) ^ t = (bg.B.card : ℝ) ^ (t - 1) := by
    rw [← Real.rpow_natCast ((bg.B.card : ℝ) ^ _), ← Real.rpow_mul hBR.le]
    have hexp : (1 - 1 / (t : ℝ)) * (t : ℝ) = ((t - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
      field_simp [htR.ne']
    rw [hexp, Real.rpow_natCast]
  have hRHS_le : (t : ℝ) * (bg.A.card : ℝ) ^ t ≤
      (bg.B.card : ℝ) * ((bg.edgeCount : ℝ) / (2 * (bg.B.card : ℝ))) ^ t := by
    have h1 : (bg.A.card : ℝ) ^ t ≤
        ((bg.edgeCount : ℝ) / (2 * (t : ℝ) * (bg.B.card : ℝ) ^ (1 - 1 / (t : ℝ)))) ^ t :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hA_le t
    have h2 : ((bg.edgeCount : ℝ) / (2 * (t : ℝ) * (bg.B.card : ℝ) ^ (1 - 1 / (t : ℝ)))) ^ t =
        (bg.edgeCount : ℝ) ^ t / (2 ^ t * (t : ℝ) ^ t * (bg.B.card : ℝ) ^ (t - 1)) := by
      rw [div_pow, mul_pow, mul_pow, hBpow]
    have h3 : (bg.B.card : ℝ) * ((bg.edgeCount : ℝ) / (2 * (bg.B.card : ℝ))) ^ t =
        (bg.edgeCount : ℝ) ^ t / (2 ^ t * (bg.B.card : ℝ) ^ (t - 1)) := by
      have hBsplit : (bg.B.card : ℝ) ^ t = (bg.B.card : ℝ) * (bg.B.card : ℝ) ^ (t - 1) := by
        cases t with
        | zero => omega
        | succ k => simp [pow_succ']
      rw [div_pow, mul_pow, hBsplit]
      field_simp [hBR.ne']
    have ht_pow : (t : ℝ) ≤ (t : ℝ) ^ t := by
      have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (by omega : 1 ≤ t)
      calc (t : ℝ) = (t : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (t : ℝ) ^ t := pow_le_pow_right₀ ht1 (by omega)
    calc
      (t : ℝ) * (bg.A.card : ℝ) ^ t
        ≤ (t : ℝ) * ((bg.edgeCount : ℝ) ^ t / (2 ^ t * (t : ℝ) ^ t * (bg.B.card : ℝ) ^ (t - 1))) := by
            rw [← h2]; gcongr
      _ = ((t : ℝ) / (t : ℝ) ^ t) * ((bg.edgeCount : ℝ) ^ t / (2 ^ t * (bg.B.card : ℝ) ^ (t - 1))) := by
            field_simp [htR.ne', hBR.ne']
      _ ≤ 1 * ((bg.edgeCount : ℝ) ^ t / (2 ^ t * (bg.B.card : ℝ) ^ (t - 1))) := by
            gcongr
            exact (div_le_one (by positivity)).mpr ht_pow
      _ = (bg.B.card : ℝ) * ((bg.edgeCount : ℝ) / (2 * (bg.B.card : ℝ))) ^ t := by
            rw [one_mul, h3]
  linarith

open scoped Classical in
/-- Lemma 3.2 (Greedy codegree cleaning): in a `K_{t,t}`-free graph, any bipartite subgraph `bg`
    with left degrees bounded by `m > 0` has a spanning subgraph keeping at least `1/(2t+1)`
    of the edges whose distinct left vertices have pairwise codegree `< 2 t m^(1 - 1/t)`. -/
private lemma exists_bounded_codegree_subgraph {n t : ℕ} {G : SimpleGraph (Fin n)} (ht : 2 ≤ t)
    (hfree : ¬ HasKtt G t) {m : ℝ} (hm : 0 < m) :
    ∀ (k : ℕ) (bg : BipSub G), bg.A.card ≤ k →
      (∀ u ∈ bg.A, (bg.degA u : ℝ) ≤ m) →
      ∃ bg' : BipSub G, bg'.A = bg.A ∧ bg'.B = bg.B ∧ bg'.H ≤ bg.H ∧
        bg.edgeCount ≤ (2 * t + 1) * bg'.edgeCount ∧
        ∀ u ∈ bg.A, ∀ u' ∈ bg.A, u ≠ u' →
          ((bg.B.filter (fun v => bg'.H.Adj u v ∧ bg'.H.Adj u' v)).card : ℝ) <
            2 * (t : ℝ) * m ^ (1 - 1 / (t : ℝ)) := by
  intro k
  induction k with
  | zero =>
    intro bg hcard _
    have hA0 : bg.A = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    refine ⟨bg, rfl, rfl, le_rfl, ?_, fun u hu => by simp [hA0] at hu⟩
    unfold BipSub.edgeCount; simp [hA0]
  | succ k ih =>
    intro bg hcard hdeg
    by_cases hAne : bg.A = ∅
    · refine ⟨bg, rfl, rfl, le_rfl, ?_, fun u hu => by simp [hAne] at hu⟩
      unfold BipSub.edgeCount; simp [hAne]
    · obtain ⟨u0, hu0⟩ := Finset.nonempty_iff_ne_empty.mpr hAne
      let T : Finset (Fin n) := bg.B.filter (bg.H.Adj u0)
      have hTB : T ⊆ bg.B := Finset.filter_subset _ _
      have hTcard : T.card = bg.degA u0 := rfl
      let thresh : ℝ := 2 * (t : ℝ) * m ^ (1 - 1 / (t : ℝ))
      have hthresh_pos : 0 < thresh := by positivity
      let A1 : Finset (Fin n) := bg.A.erase u0
      have hA1_sub : A1 ⊆ bg.A := Finset.erase_subset u0 bg.A
      have hA1_card : A1.card ≤ k := by
        dsimp only [A1]
        have := Finset.card_erase_add_one hu0
        omega
      let S : Finset (Fin n) := A1.filter (fun w => thresh ≤ ((T.filter (bg.H.Adj w)).card : ℝ))
      have hSA : S ⊆ bg.A := (Finset.filter_subset _ _).trans hA1_sub
      -- Edges between S and T are bounded by 2 * t * T.card via Lemma 3.1
      let bgST := bg.restrict S T hSA hTB
      have hST_le : bgST.edgeCount ≤ 2 * t * T.card := by
        have hST_R : (bgST.edgeCount : ℝ) ≤ 2 * (t : ℝ) * (T.card : ℝ) := by
          apply kst_bipartite_edges_le ht hfree bgST
          intro w hw
          have hw_ge : thresh ≤ ((T.filter (bg.H.Adj w)).card : ℝ) := (Finset.mem_filter.mp hw).2
          have hdeg_eq : (bgST.degA w : ℝ) = ((T.filter (bg.H.Adj w)).card : ℝ) := by
            dsimp only [bgST]; rw [bg.restrict_degA hSA hTB hw]
          rw [hdeg_eq]
          have hT_le_m : (T.card : ℝ) ≤ m := by rw [hTcard]; exact hdeg u0 hu0
          have hexp_nn : (0 : ℝ) ≤ 1 - 1 / (t : ℝ) := by
            have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (by omega : 1 ≤ t)
            have : 1 / (t : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr ht1
            linarith
          have hrpow : (T.card : ℝ) ^ (1 - 1 / (t : ℝ)) ≤ m ^ (1 - 1 / (t : ℝ)) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hT_le_m hexp_nn
          have hmul : 2 * (t : ℝ) * (T.card : ℝ) ^ (1 - 1 / (t : ℝ)) ≤ thresh := by
            dsimp only [thresh]; gcongr
          exact hmul.trans hw_ge
        exact_mod_cast hST_R
      -- Define bg_sub on (A1, B) deleting all edges between S and T
      let bad : Fin n → Fin n → Prop := fun u v => (u ∈ S ∧ v ∈ T) ∨ (v ∈ S ∧ u ∈ T)
      let bg_sub : BipSub G :=
        { A := A1
          B := bg.B
          disj := Disjoint.mono_left hA1_sub bg.disj
          H :=
            { Adj := fun u v => ((u ∈ A1 ∧ v ∈ bg.B) ∨ (u ∈ bg.B ∧ v ∈ A1)) ∧ bg.H.Adj u v ∧ ¬ bad u v
              symm := ⟨fun _ _ h => ⟨h.1.symm.imp And.symm And.symm, bg.H.adj_symm h.2.1,
                fun hb => h.2.2 hb.symm⟩⟩
              loopless := ⟨fun _ h => bg.H.loopless.irrefl _ h.2.1⟩ }
          le_G := fun _ _ h => bg.le_G h.2.1
          bip := fun _ _ h => h.1 }
      have hsub_le_H : bg_sub.H ≤ bg.H := fun _ _ h => h.2.1
      have hsub_degA : ∀ w ∈ A1, bg_sub.degA w ≤ bg.degA w := by
        intro w _
        unfold BipSub.degA
        refine Finset.card_le_card (fun v hv => ?_)
        simp only [Finset.mem_filter] at hv ⊢
        exact ⟨hv.1, hsub_le_H hv.2⟩
      have hsub_deg_m : ∀ w ∈ bg_sub.A, (bg_sub.degA w : ℝ) ≤ m := fun w hw =>
        (Nat.cast_le.mpr (hsub_degA w hw)).trans (hdeg w (hA1_sub hw))
      -- Account for edges of bg vs bg_sub + bgST + degA(u0)
      have hedge_decomp : bg.edgeCount ≤ bg.degA u0 + bgST.edgeCount + bg_sub.edgeCount := by
        have hsplit_u0 : bg.edgeCount = bg.degA u0 + ∑ w ∈ A1, bg.degA w := by
          unfold BipSub.edgeCount
          exact (Finset.add_sum_erase bg.A bg.degA hu0).symm
        have hsplit_w : ∀ w ∈ A1, bg.degA w ≤
            (if w ∈ S then bgST.degA w else 0) + bg_sub.degA w := by
          intro w hw
          unfold BipSub.degA
          have hsub_union : bg.B.filter (bg.H.Adj w) ⊆
              (if w ∈ S then T.filter (bg.H.Adj w) else ∅) ∪ bg_sub.B.filter (bg_sub.H.Adj w) := by
            intro v hv
            simp only [Finset.mem_filter] at hv
            rw [Finset.mem_union]
            by_cases hbad : w ∈ S ∧ v ∈ T
            · left; simp only [hbad.1, ↓reduceIte, Finset.mem_filter]; exact ⟨hbad.2, hv.2⟩
            · right
              simp only [Finset.mem_filter]
              refine ⟨hv.1, Or.inl ⟨hw, hv.1⟩, hv.2, ?_⟩
              rintro (⟨hwS, hvT⟩ | ⟨hvS, _⟩)
              · exact hbad ⟨hwS, hvT⟩
              · exact Finset.disjoint_left.mp bg.disj (hSA hvS) hv.1
          have hcard_le := (Finset.card_le_card hsub_union).trans (Finset.card_union_le _ _)
          have hite : (if w ∈ S then T.filter (bg.H.Adj w) else ∅).card =
              if w ∈ S then (bgST.B.filter (bgST.H.Adj w)).card else 0 := by
            by_cases hwS : w ∈ S
            · simp only [hwS, ↓reduceIte]; exact (bg.restrict_degA hSA hTB hwS).symm
            · simp [hwS]
          rw [hite] at hcard_le
          convert hcard_le using 2
          congr 1; ext v; simp only [Finset.mem_filter]
        have hsum_A1 : ∑ w ∈ A1, bg.degA w ≤ bgST.edgeCount + bg_sub.edgeCount := by
          calc
            ∑ w ∈ A1, bg.degA w
              ≤ ∑ w ∈ A1, ((if w ∈ S then bgST.degA w else 0) + bg_sub.degA w) :=
                Finset.sum_le_sum hsplit_w
            _ = (∑ w ∈ A1, if w ∈ S then bgST.degA w else 0) + bg_sub.edgeCount :=
                Finset.sum_add_distrib
            _ = bgST.edgeCount + bg_sub.edgeCount := by
                congr 1
                rw [← Finset.sum_filter]
                have hfltS : A1.filter (fun a => a ∈ S) = S := by
                  ext a; simp only [Finset.mem_filter]
                  exact ⟨fun h => h.2, fun h => ⟨(Finset.filter_subset _ _) h, h⟩⟩
                rw [hfltS]; rfl
        omega
      -- Apply IH to bg_sub
      obtain ⟨bg_ih, hihA, hihB, hihH, hih_edges, hih_codeg⟩ := ih bg_sub hA1_card hsub_deg_m
      -- Add back u0 and all its edges to T
      let bg' : BipSub G :=
        { A := bg.A
          B := bg.B
          disj := bg.disj
          H :=
            { Adj := fun u v => bg_ih.H.Adj u v ∨ (u = u0 ∧ v ∈ T) ∨ (v = u0 ∧ u ∈ T)
              symm := ⟨fun _ _ h => by
                rcases h with h1 | ⟨rfl, hv⟩ | ⟨rfl, hu⟩
                · exact Or.inl (bg_ih.H.adj_symm h1)
                · exact Or.inr (Or.inr ⟨rfl, hv⟩)
                · exact Or.inr (Or.inl ⟨rfl, hu⟩)⟩
              loopless := ⟨fun u h => by
                rcases h with h1 | ⟨rfl, huT⟩ | ⟨rfl, huT⟩
                · exact bg_ih.H.loopless.irrefl _ h1
                · exact Finset.disjoint_left.mp bg.disj hu0 (hTB huT)
                · exact Finset.disjoint_left.mp bg.disj hu0 (hTB huT)⟩ }
          le_G := fun u v h => by
            rcases h with h1 | ⟨rfl, hvT⟩ | ⟨rfl, huT⟩
            · exact bg_ih.le_G h1
            · exact bg.le_G (Finset.mem_filter.mp hvT).2
            · exact bg.le_G (bg.H.adj_symm (Finset.mem_filter.mp huT).2)
          bip := fun u v h => by
            rcases h with h1 | ⟨rfl, hvT⟩ | ⟨rfl, huT⟩
            · rcases bg_ih.bip u v h1 with ⟨hu, hv⟩ | ⟨hu, hv⟩
              · rw [hihA] at hu; rw [hihB] at hv; exact Or.inl ⟨hA1_sub hu, hv⟩
              · rw [hihB] at hu; rw [hihA] at hv; exact Or.inr ⟨hu, hA1_sub hv⟩
            · exact Or.inl ⟨hu0, hTB hvT⟩
            · exact Or.inr ⟨hTB huT, hu0⟩ }
      have hbg'_le : bg'.H ≤ bg.H := by
        intro u v h
        rcases h with h1 | ⟨rfl, hvT⟩ | ⟨rfl, huT⟩
        · exact hsub_le_H (hihH h1)
        · exact (Finset.mem_filter.mp hvT).2
        · exact bg.H.adj_symm (Finset.mem_filter.mp huT).2
      have hdeg'_u0 : bg'.degA u0 = bg.degA u0 := by
        unfold BipSub.degA
        congr 1; ext v
        simp only [Finset.mem_filter, bg']
        constructor
        · rintro ⟨hvB, h1 | ⟨_, hvT⟩ | ⟨hv_eq, _⟩⟩
          · exfalso
            rcases bg_ih.bip u0 v h1 with ⟨hu1, _⟩ | ⟨huB, _⟩
            · rw [hihA] at hu1; exact (Finset.mem_erase.mp hu1).1 rfl
            · rw [hihB] at huB; exact Finset.disjoint_left.mp bg.disj hu0 huB
          · exact ⟨hvB, (Finset.mem_filter.mp hvT).2⟩
          · exact False.elim (Finset.disjoint_left.mp bg.disj hu0 (hv_eq ▸ hvB))
        · rintro ⟨hvB, hadj⟩
          exact ⟨hvB, Or.inr (Or.inl ⟨trivial, Finset.mem_filter.mpr ⟨hvB, hadj⟩⟩)⟩
      have hdeg'_other : ∀ w ∈ A1, bg'.degA w = bg_ih.degA w := by
        intro w hw
        have hne : w ≠ u0 := (Finset.mem_erase.mp hw).1
        unfold BipSub.degA
        rw [hihB]
        congr 1; ext v
        simp only [Finset.mem_filter, bg']
        constructor
        · rintro ⟨hvB, h1 | ⟨hw_eq, _⟩ | ⟨_, hwT⟩⟩
          · exact ⟨hvB, h1⟩
          · exact False.elim (hne hw_eq)
          · exact False.elim (Finset.disjoint_left.mp bg.disj (hA1_sub hw) (hTB hwT))
        · rintro ⟨hvB, h1⟩
          exact ⟨hvB, Or.inl h1⟩
      have hedge'_eq : bg'.edgeCount = bg.degA u0 + bg_ih.edgeCount := by
        unfold BipSub.edgeCount
        rw [← Finset.add_sum_erase bg.A bg'.degA hu0, hdeg'_u0]
        congr 1
        rw [hihA]
        exact Finset.sum_congr rfl hdeg'_other
      refine ⟨bg', rfl, rfl, hbg'_le, ?_, ?_⟩
      · rw [hedge'_eq, Nat.mul_add]
        have hST' : bgST.edgeCount ≤ 2 * t * bg.degA u0 := by rw [← hTcard]; exact hST_le
        have h1 : bg.degA u0 + bgST.edgeCount ≤ (2 * t + 1) * bg.degA u0 := by
          rw [Nat.add_mul, one_mul]; omega
        omega
      · intro u hu u' hu' hne
        by_cases hu_eq : u = u0
        · subst u
          have hu'1 : u' ∈ A1 := Finset.mem_erase.mpr ⟨hne.symm, hu'⟩
          by_cases hu'S : u' ∈ S
          · have hempty : ∀ v ∈ bg.B, ¬ (bg'.H.Adj u0 v ∧ bg'.H.Adj u' v) := by
              rintro v hvB ⟨h1, h2⟩
              have hvT : v ∈ T := Finset.mem_filter.mpr ⟨hvB, hbg'_le h1⟩
              rcases h2 with hih_adj | ⟨heq, _⟩ | ⟨_, hu'T⟩
              · have hsub_adj := hihH hih_adj
                exact hsub_adj.2.2 (Or.inl ⟨hu'S, hvT⟩)
              · exact hne heq.symm
              · exact Finset.disjoint_left.mp bg.disj hu' (hTB hu'T)
            have hcard0' : ∀ (inst : DecidablePred (fun v => bg'.H.Adj u0 v ∧ bg'.H.Adj u' v)),
                (@Finset.filter _ (fun v => bg'.H.Adj u0 v ∧ bg'.H.Adj u' v) inst bg.B).card = 0 := by
              intro inst
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              exact hempty
            rw [hcard0' _, Nat.cast_zero]
            exact hthresh_pos
          · have hlt_thresh : ((T.filter (bg.H.Adj u')).card : ℝ) < thresh := by
              by_contra hge; push Not at hge
              exact hu'S (Finset.mem_filter.mpr ⟨hu'1, hge⟩)
            have hcard_le : ∀ (inst : DecidablePred (fun v => bg'.H.Adj u0 v ∧ bg'.H.Adj u' v)),
                ((@Finset.filter _ (fun v => bg'.H.Adj u0 v ∧ bg'.H.Adj u' v) inst bg.B).card : ℝ) ≤
                  ((T.filter (bg.H.Adj u')).card : ℝ) := by
              intro inst
              apply Nat.cast_le.mpr
              apply Finset.card_le_card
              intro v hv
              simp only [Finset.mem_filter] at hv ⊢
              exact ⟨Finset.mem_filter.mpr ⟨hv.1, hbg'_le hv.2.1⟩, hbg'_le hv.2.2⟩
            exact lt_of_le_of_lt (hcard_le _) hlt_thresh
        · by_cases hu'_eq : u' = u0
          · subst u'
            have hu1 : u ∈ A1 := Finset.mem_erase.mpr ⟨hne, hu⟩
            by_cases huS : u ∈ S
            · have hempty : ∀ v ∈ bg.B, ¬ (bg'.H.Adj u v ∧ bg'.H.Adj u0 v) := by
                rintro v hvB ⟨h1, h2⟩
                have hvT : v ∈ T := Finset.mem_filter.mpr ⟨hvB, hbg'_le h2⟩
                rcases h1 with hih_adj | ⟨heq, _⟩ | ⟨_, huT⟩
                · have hsub_adj := hihH hih_adj
                  exact hsub_adj.2.2 (Or.inl ⟨huS, hvT⟩)
                · exact hne heq
                · exact Finset.disjoint_left.mp bg.disj hu (hTB huT)
              have hcard0' : ∀ (inst : DecidablePred (fun v => bg'.H.Adj u v ∧ bg'.H.Adj u0 v)),
                  (@Finset.filter _ (fun v => bg'.H.Adj u v ∧ bg'.H.Adj u0 v) inst bg.B).card = 0 := by
                intro inst
                rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                exact hempty
              rw [hcard0' _, Nat.cast_zero]
              exact hthresh_pos
            · have hlt_thresh : ((T.filter (bg.H.Adj u)).card : ℝ) < thresh := by
                by_contra hge; push Not at hge
                exact huS (Finset.mem_filter.mpr ⟨hu1, hge⟩)
              have hcard_le : ∀ (inst : DecidablePred (fun v => bg'.H.Adj u v ∧ bg'.H.Adj u0 v)),
                  ((@Finset.filter _ (fun v => bg'.H.Adj u v ∧ bg'.H.Adj u0 v) inst bg.B).card : ℝ) ≤
                    ((T.filter (bg.H.Adj u)).card : ℝ) := by
                intro inst
                apply Nat.cast_le.mpr
                apply Finset.card_le_card
                intro v hv
                simp only [Finset.mem_filter] at hv ⊢
                exact ⟨Finset.mem_filter.mpr ⟨hv.1, hbg'_le hv.2.2⟩, hbg'_le hv.2.1⟩
              exact lt_of_le_of_lt (hcard_le _) hlt_thresh
          · -- Neither u nor u' is u0 → identical to bg_ih
            have hu1 : u ∈ A1 := Finset.mem_erase.mpr ⟨hu_eq, hu⟩
            have hu'1 : u' ∈ A1 := Finset.mem_erase.mpr ⟨hu'_eq, hu'⟩
            have hcard_eq : ∀ (inst1 : DecidablePred (fun v => bg'.H.Adj u v ∧ bg'.H.Adj u' v))
                (inst2 : DecidablePred (fun v => bg_ih.H.Adj u v ∧ bg_ih.H.Adj u' v)),
                (@Finset.filter _ (fun v => bg'.H.Adj u v ∧ bg'.H.Adj u' v) inst1 bg.B).card =
                  (@Finset.filter _ (fun v => bg_ih.H.Adj u v ∧ bg_ih.H.Adj u' v) inst2 bg_sub.B).card := by
              intro inst1 inst2
              refine Finset.card_nbij id ?_ (fun _ _ _ _ h => h) ?_
              · intro v hv
                rw [Finset.mem_coe, Finset.mem_filter] at hv
                rw [Finset.mem_coe, Finset.mem_filter]
                rcases hv with ⟨hvB, h1 | ⟨heq, _⟩ | ⟨_, huT⟩, h2 | ⟨heq', _⟩ | ⟨_, hu'T⟩⟩
                · exact ⟨hvB, h1, h2⟩
                · exact False.elim (hu'_eq heq')
                · exact False.elim (Finset.disjoint_left.mp bg.disj hu' (hTB hu'T))
                · exact False.elim (hu_eq heq)
                · exact False.elim (hu_eq heq)
                · exact False.elim (hu_eq heq)
                · exact False.elim (Finset.disjoint_left.mp bg.disj hu (hTB huT))
                · exact False.elim (Finset.disjoint_left.mp bg.disj hu (hTB huT))
                · exact False.elim (Finset.disjoint_left.mp bg.disj hu (hTB huT))
              · intro v hv
                rw [Finset.mem_coe, Finset.mem_filter] at hv
                refine ⟨v, ?_, rfl⟩
                rw [Finset.mem_coe, Finset.mem_filter]
                exact ⟨hv.1, Or.inl hv.2.1, Or.inl hv.2.2⟩
            rw [hcard_eq _ _]
            exact hih_codeg u hu1 u' hu'1 hne

/-! ### Section 5: Janzer–Sudakov Theorem (`erdos_803.variants.janzer_sudakov`) -/

open scoped Classical in
/-- Case 1: if `G` contains `K_{t,t}` (`100 ≤ t`, `k ≤ t`), then `K_{t,t}` itself satisfies
    all conclusions of Janzer–Sudakov for any `D ≥ 1` and `c ≤ 1 / 2`. -/
private lemma janzer_ktt_case {n k t : ℕ} {G : SimpleGraph (Fin n)} {D c : ℝ}
    (ht : 100 ≤ t) (hkt : k ≤ t) (hD : 1 ≤ D) (_hc0 : 0 ≤ c) (hc : c ≤ 1 / 2)
    (hktt : HasKtt G t) :
    ∃ H : G.Subgraph, k ≤ H.verts.ncard ∧ IsBalanced H.coe D ∧
      c * (√(Real.log H.verts.ncard) / (Real.log (Real.log H.verts.ncard)) ^ (3 / 2 : ℝ)) *
        H.verts.ncard ≤ H.edgeSet.ncard := by
  obtain ⟨U, W, hdisj, hU, hW, hadj⟩ := hktt
  let bg := BipSub.induced G U W hdisj
  let sub := toSubgraph bg.H bg.le_G (U ∪ W)
  have hcard_union : (U ∪ W).card = 2 * t := by
    rw [Finset.card_union_of_disjoint hdisj, hU, hW]; omega
  have hverts : sub.verts.ncard = 2 * t := by
    rw [toSubgraph_verts_ncard, hcard_union]
  have hdeg_all : ∀ x ∈ U ∪ W, ((U ∪ W).filter (bg.H.Adj x)).card = t := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxU | hxW
    · have hflt : (U ∪ W).filter (bg.H.Adj x) = W := by
        change (bg.A ∪ bg.B).filter (bg.H.Adj x) = W
        rw [bg.filter_union_of_mem_A hxU]
        ext w; simp only [Finset.mem_filter, bg, BipSub.induced]
        constructor
        · rintro ⟨hwW, _⟩; exact hwW
        · intro hwW; exact ⟨hwW, Or.inl ⟨hxU, hwW⟩, hadj x hxU w hwW⟩
      rw [hflt, hW]
    · have hflt : (U ∪ W).filter (bg.H.Adj x) = U := by
        change (bg.A ∪ bg.B).filter (bg.H.Adj x) = U
        rw [bg.filter_union_of_mem_B hxW]
        ext u; simp only [Finset.mem_filter, bg, BipSub.induced]
        constructor
        · rintro ⟨huU, _⟩; exact huU
        · intro huU; exact ⟨huU, Or.inr ⟨hxW, huU⟩, G.adj_symm (hadj u huU x hxW)⟩
      rw [hflt, hU]
  have hedges : sub.edgeSet.ncard = t * t := by
    have htwice := toSubgraph_sum_degree_eq_twice_edges bg.H bg.le_G (U ∪ W)
    have hsum : ∑ x ∈ U ∪ W, ((U ∪ W).filter (bg.H.Adj x)).card = 2 * (t * t) := by
      calc
        ∑ x ∈ U ∪ W, ((U ∪ W).filter (bg.H.Adj x)).card
          = ∑ _x ∈ U ∪ W, t := Finset.sum_congr rfl hdeg_all
        _ = (U ∪ W).card * t := by rw [Finset.sum_const, smul_eq_mul]
        _ = 2 * (t * t) := by rw [hcard_union]; ring
    dsimp only [sub]; omega
  refine ⟨sub, by omega, ?_, ?_⟩
  · unfold SimpleGraph.IsBalanced
    obtain ⟨u0, hu0⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
    have hne_sub : Nonempty sub.verts := ⟨⟨u0, by simp [sub, toSubgraph, hu0]⟩⟩
    obtain ⟨vmin, hvmin⟩ := sub.coe.exists_minimal_degree_vertex
    obtain ⟨vmax, hvmax⟩ := sub.coe.exists_maximal_degree_vertex
    have hmin_eq : sub.coe.minDegree = t := by
      rw [hvmin]
      have h1 := toSubgraph_coe_degree bg.H bg.le_G (U ∪ W) vmin (inst := Subtype.fintype _)
      have h2 : vmin.1 ∈ U ∪ W := vmin.2
      rw [hdeg_all vmin.1 h2] at h1
      exact h1
    have hmax_eq : sub.coe.maxDegree = t := by
      rw [hvmax]
      have h1 := toSubgraph_coe_degree bg.H bg.le_G (U ∪ W) vmax (inst := Subtype.fintype _)
      have h2 : vmax.1 ∈ U ∪ W := vmax.2
      rw [hdeg_all vmax.1 h2] at h1
      exact h1
    rw [hmin_eq, hmax_eq]
    nlinarith [show (0 : ℝ) ≤ (t : ℝ) by positivity]
  · rw [hverts, hedges]
    have htR : (100 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    have h2t_ge : (200 : ℝ) ≤ ((2 * t : ℕ) : ℝ) := by push_cast; linarith
    have hexp5 : Real.exp 5 ≤ (200 : ℝ) := by
      have he3 : Real.exp 1 ≤ (272 / 100 : ℝ) := by have := Real.exp_one_lt_d9; linarith
      calc
        Real.exp 5 = Real.exp ((5 : ℕ) * (1 : ℝ)) := by norm_num
        _ = (Real.exp 1) ^ 5 := Real.exp_nat_mul 1 5
        _ ≤ (272 / 100 : ℝ) ^ 5 := pow_le_pow_left₀ (Real.exp_pos 1).le he3 5
        _ ≤ 200 := by norm_num
    have hlog_ge5 : (5 : ℝ) ≤ Real.log ((2 * t : ℕ) : ℝ) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      exact hexp5.trans h2t_ge
    have hloglog_ge1 : (1 : ℝ) ≤ Real.log (Real.log ((2 * t : ℕ) : ℝ)) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have := Real.exp_one_lt_d9; linarith
    have hden_ge1 : (1 : ℝ) ≤ (Real.log (Real.log ((2 * t : ℕ) : ℝ))) ^ (3 / 2 : ℝ) :=
      Real.one_le_rpow hloglog_ge1 (by norm_num)
    have hsqrt_le : √(Real.log ((2 * t : ℕ) : ℝ)) ≤ (t : ℝ) := by
      have hlog_le : Real.log ((2 * t : ℕ) : ℝ) ≤ ((2 * t : ℕ) : ℝ) := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((2 * t : ℕ) : ℝ) by linarith)
        linarith
      have h2t_le_t2 : ((2 * t : ℕ) : ℝ) ≤ (t : ℝ) ^ 2 := by push_cast; nlinarith
      calc
        √(Real.log ((2 * t : ℕ) : ℝ)) ≤ √((t : ℝ) ^ 2) := Real.sqrt_le_sqrt (hlog_le.trans h2t_le_t2)
        _ = (t : ℝ) := Real.sqrt_sq (by linarith)
    have hfrac_le : √(Real.log ((2 * t : ℕ) : ℝ)) / (Real.log (Real.log ((2 * t : ℕ) : ℝ))) ^ (3 / 2 : ℝ) ≤
        (t : ℝ) := by
      exact (div_le_self (Real.sqrt_nonneg _) hden_ge1).trans hsqrt_le
    have hmul1 : c * (√(Real.log ((2 * t : ℕ) : ℝ)) /
          (Real.log (Real.log ((2 * t : ℕ) : ℝ))) ^ (3 / 2 : ℝ)) * ((2 * t : ℕ) : ℝ) ≤
        (1 / 2 : ℝ) * (t : ℝ) * (2 * (t : ℝ)) := by
      push_cast
      have h1 : c * (√(Real.log (2 * (t : ℝ))) /
            (Real.log (Real.log (2 * (t : ℝ)))) ^ (3 / 2 : ℝ)) ≤ (1 / 2 : ℝ) * (t : ℝ) := by
        have hfrac' : √(Real.log (2 * (t : ℝ))) / (Real.log (Real.log (2 * (t : ℝ)))) ^ (3 / 2 : ℝ) ≤ (t : ℝ) := by
          simpa using hfrac_le
        exact mul_le_mul hc hfrac'
          (div_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (by linarith [show Real.log (Real.log (2 * (t : ℝ))) = Real.log (Real.log ((2 * t : ℕ) : ℝ)) by push_cast; rfl]) _))
          (by norm_num)
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    push_cast at hmul1 ⊢
    linarith

/-- Monotonicity of `m ↦ √(log m) / (log log m)^(3/2)` on `[100, n]` for large `n`. -/
private lemma janzer_f_le_of_le {m n : ℕ} (hm : 100 ≤ m) (hmn : m ≤ n)
    (hn : Real.exp (Real.exp 32) ≤ (n : ℝ)) :
    √(Real.log (m : ℝ)) / (Real.log (Real.log (m : ℝ))) ^ (3 / 2 : ℝ) ≤
      √(Real.log (n : ℝ)) / (Real.log (Real.log (n : ℝ))) ^ (3 / 2 : ℝ) := by
  have hmR : (100 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmnR : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
  set x : ℝ := Real.log (m : ℝ)
  set y : ℝ := Real.log (n : ℝ)
  have hxy : x ≤ y := Real.log_le_log (by linarith) hmnR
  have hexp4 : Real.exp 4 ≤ (100 : ℝ) := by
    have he3 : Real.exp 1 ≤ (272 / 100 : ℝ) := by have := Real.exp_one_lt_d9; linarith
    calc
      Real.exp 4 = Real.exp ((4 : ℕ) * (1 : ℝ)) := by norm_num
      _ = (Real.exp 1) ^ 4 := Real.exp_nat_mul 1 4
      _ ≤ (272 / 100 : ℝ) ^ 4 := pow_le_pow_left₀ (Real.exp_pos 1).le he3 4
      _ ≤ 100 := by norm_num
  have hx4 : (4 : ℝ) ≤ x := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    exact hexp4.trans hmR
  have hlogx1 : (1 : ℝ) ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9; linarith
  have hy32 : Real.exp 32 ≤ y := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    exact hn
  have hlogy32 : (32 : ℝ) ≤ Real.log y := by
    rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos 32) hy32)]
    exact hy32
  by_cases hx3 : x ≤ Real.exp 3
  · -- Small m: LHS ≤ 6, RHS ≥ y^(1/8) / 8 ≥ e^4 / 8 ≥ 6
    have hexp3_le : Real.exp 3 ≤ 36 := by
      have he3 : Real.exp 1 ≤ (3 : ℝ) := by have := Real.exp_one_lt_d9; linarith
      calc
        Real.exp 3 = Real.exp ((3 : ℕ) * (1 : ℝ)) := by norm_num
        _ = (Real.exp 1) ^ 3 := Real.exp_nat_mul 1 3
        _ ≤ 3 ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le he3 3
        _ ≤ 36 := by norm_num
    have hLHS : √x / (Real.log x) ^ (3 / 2 : ℝ) ≤ 6 := by
      have hden : (1 : ℝ) ≤ (Real.log x) ^ (3 / 2 : ℝ) := Real.one_le_rpow hlogx1 (by norm_num)
      have hsq : √x ≤ 6 := by
        calc √x ≤ √(6 ^ 2) := Real.sqrt_le_sqrt (by linarith)
          _ = 6 := Real.sqrt_sq (by norm_num)
      exact (div_le_self (Real.sqrt_nonneg _) hden).trans hsq
    have hy_pos : 0 < y := lt_of_lt_of_le (Real.exp_pos 32) hy32
    have hlogy_bd : Real.log y ≤ 4 * y ^ (1 / 4 : ℝ) := by
      have := log_le_rpow_div_self hy_pos (by norm_num : (0 : ℝ) < 1 / 4)
      linarith
    have hlogy32_bd : (Real.log y) ^ (3 / 2 : ℝ) ≤ 8 * y ^ (3 / 8 : ℝ) := by
      calc
        (Real.log y) ^ (3 / 2 : ℝ)
          ≤ (4 * y ^ (1 / 4 : ℝ)) ^ (3 / 2 : ℝ) :=
            Real.rpow_le_rpow (by linarith) hlogy_bd (by norm_num)
        _ = (4 : ℝ) ^ (3 / 2 : ℝ) * (y ^ (1 / 4 : ℝ)) ^ (3 / 2 : ℝ) :=
            Real.mul_rpow (by norm_num) (by positivity)
        _ = 8 * y ^ (3 / 8 : ℝ) := by
            have h4 : (4 : ℝ) ^ (3 / 2 : ℝ) = 8 := by
              have h2 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
              rw [h2, ← Real.rpow_mul (by norm_num)]; norm_num
            rw [h4, ← Real.rpow_mul hy_pos.le]; norm_num
    have hy18 : (48 : ℝ) ≤ y ^ (1 / 8 : ℝ) := by
      have h1 : Real.exp 4 ≤ y ^ (1 / 8 : ℝ) := by
        calc
          Real.exp 4 = (Real.exp 32) ^ (1 / 8 : ℝ) := by rw [← Real.exp_mul]; norm_num
          _ ≤ y ^ (1 / 8 : ℝ) := Real.rpow_le_rpow (Real.exp_pos 32).le hy32 (by norm_num)
      have h2 : (48 : ℝ) ≤ Real.exp 4 := by
        have he : (27 / 10 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
        calc
          (48 : ℝ) ≤ (27 / 10 : ℝ) ^ 4 := by norm_num
          _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) he 4
          _ = Real.exp ((4 : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul 1 4).symm
          _ = Real.exp 4 := by norm_num
      exact h2.trans h1
    have hRHS : (6 : ℝ) ≤ √y / (Real.log y) ^ (3 / 2 : ℝ) := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) _)]
      have hsqy : √y = y ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow y
      rw [hsqy]
      calc
        6 * (Real.log y) ^ (3 / 2 : ℝ) ≤ 6 * (8 * y ^ (3 / 8 : ℝ)) := by gcongr
        _ = 48 * y ^ (3 / 8 : ℝ) := by ring
        _ ≤ y ^ (1 / 8 : ℝ) * y ^ (3 / 8 : ℝ) := by gcongr
        _ = y ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hy_pos]; norm_num
    exact hLHS.trans hRHS
  · -- Large m: Real.exp 3 < x ≤ y; use elementary (v / u)^3 ≤ exp(v - u) for 3 ≤ u ≤ v
    push Not at hx3
    set u : ℝ := Real.log x
    set v : ℝ := Real.log y
    have hu3 : (3 : ℝ) ≤ u := by
      rw [Real.le_log_iff_exp_le (by linarith)]; exact hx3.le
    have huv : u ≤ v := Real.log_le_log (by linarith) hxy
    have hu_pos : 0 < u := by linarith
    have hv_pos : 0 < v := by linarith
    have hratio3 : (v / u) ^ 3 ≤ y / x := by
      set s : ℝ := (v - u) / u
      have hs_nn : 0 ≤ s := div_nonneg (by linarith) hu_pos.le
      have h1s : 1 + s = v / u := by dsimp only [s]; field_simp [hu_pos.ne']; ring
      have h3s : 3 * s ≤ v - u := by
        have hus : u * s = v - u := by dsimp only [s]; field_simp [hu_pos.ne']
        nlinarith
      calc
        (v / u) ^ 3 = (1 + s) ^ 3 := by rw [h1s]
        _ ≤ (Real.exp s) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp s]) 3
        _ = Real.exp ((3 : ℕ) * s) := (Real.exp_nat_mul s 3).symm
        _ ≤ Real.exp (v - u) := Real.exp_le_exp.mpr (by push_cast; linarith)
        _ = Real.exp v / Real.exp u := Real.exp_sub v u
        _ = y / x := by rw [Real.exp_log (by linarith), Real.exp_log (by linarith)]
    have hvu32 : (v / u) ^ (3 / 2 : ℝ) ≤ √y / √x := by
      have hsq : √((v / u) ^ 3) ≤ √(y / x) := Real.sqrt_le_sqrt hratio3
      rw [Real.sqrt_div (by linarith)] at hsq
      have hL : √((v / u) ^ 3) = (v / u) ^ (3 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (v / u) 3, ← Real.rpow_mul (by positivity)]
        norm_num
      rwa [hL] at hsq
    rw [Real.div_rpow hv_pos.le hu_pos.le] at hvu32
    rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hu_pos _) (Real.rpow_pos_of_pos hv_pos _)]
    have hcross := (div_le_div_iff₀ (Real.rpow_pos_of_pos hu_pos _) (Real.sqrt_pos.mpr (by linarith))).mp hvu32
    linarith

open scoped Classical in
/-- Core extraction: any `n`-vertex graph with `≥ n log n` edges (`n ≥ 2`) has a nonempty
    vertex subset `Sstar` with minimum induced degree `≥ log n / 2` and positive degree sum. -/
private lemma janzer_extract_core {n : ℕ} (G : SimpleGraph (Fin n))
    (hn_pos : (0 : ℝ) < (n : ℝ)) (hlog_pos : 0 < Real.log (n : ℝ))
    (hedges : (n : ℝ) * Real.log (n : ℝ) ≤ (G.edgeSet.ncard : ℝ)) :
    ∃ Sstar : Finset (Fin n), Sstar.Nonempty ∧
      0 < ∑ u ∈ Sstar, ((Sstar.filter (G.Adj u)).card : ℝ) ∧
      (∀ v ∈ Sstar, Real.log (n : ℝ) / 2 ≤ ((Sstar.filter (G.Adj v)).card : ℝ)) ∧
      (∀ v ∈ Sstar, ((Sstar.filter (G.Adj v)).card : ℝ) ≤ (n : ℝ)) := by
  let φ : Finset (Fin n) → ℝ := fun S =>
    (∑ v ∈ S, ((S.filter (G.Adj v)).card : ℝ)) - Real.log (n : ℝ) * (S.card : ℝ)
  have hpow_ne : (Finset.univ : Finset (Fin n)).powerset.Nonempty :=
    ⟨Finset.univ, Finset.mem_powerset_self _⟩
  obtain ⟨Sstar, _, hSstar_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n)).powerset φ hpow_ne
  have hφ_univ : 0 < φ Finset.univ := by
    dsimp only [φ]
    have htwice : (∑ v ∈ (Finset.univ : Finset (Fin n)), (((Finset.univ : Finset (Fin n)).filter (G.Adj v)).card : ℝ)) =
        2 * (G.edgeSet.ncard : ℝ) := by
      have h1 := toSubgraph_sum_degree_eq_twice_edges (G := G) G le_rfl Finset.univ
      have heq_edges : (toSubgraph (G := G) G le_rfl Finset.univ).edgeSet = G.edgeSet := by
        ext e; induction e using Sym2.ind with
        | _ u v => simp [toSubgraph, SimpleGraph.mem_edgeSet]
      rw [heq_edges] at h1
      exact_mod_cast h1
    rw [htwice, Finset.card_univ, Fintype.card_fin]
    have hpos : 0 < (n : ℝ) * Real.log (n : ℝ) := mul_pos hn_pos hlog_pos
    linarith
  have hφ_star : 0 < φ Sstar := lt_of_lt_of_le hφ_univ (hSstar_max Finset.univ (Finset.mem_powerset_self _))
  have hSstar_ne : Sstar.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    subst h; simp [φ] at hφ_star
  refine ⟨Sstar, hSstar_ne, ?_, ?_, ?_⟩
  · dsimp only [φ] at hφ_star
    have : 0 ≤ Real.log (n : ℝ) * (Sstar.card : ℝ) := by positivity
    linarith
  · intro v hv
    have hle := hSstar_max (Sstar.erase v) (Finset.mem_powerset.mpr (Finset.subset_univ _))
    have hsumR : (∑ u ∈ Sstar, ((Sstar.filter (G.Adj u)).card : ℝ)) =
        (∑ u ∈ Sstar.erase v, (((Sstar.erase v).filter (G.Adj u)).card : ℝ)) +
          2 * ((Sstar.filter (G.Adj v)).card : ℝ) := by
      exact_mod_cast sum_filter_adj_erase G Sstar hv
    have hcardR : (Sstar.card : ℝ) = ((Sstar.erase v).card : ℝ) + 1 := by
      exact_mod_cast (Finset.card_erase_add_one hv).symm
    dsimp only [φ] at hle
    rw [hsumR, hcardR] at hle
    linarith
  · intro v _
    have h1 : (Sstar.filter (G.Adj v)).card ≤ n := by
      simpa [Fintype.card_fin] using Finset.card_le_univ (Sstar.filter (G.Adj v))
    exact_mod_cast h1

open scoped Classical in
/-- Double-exponential bucketing + weighted pair averaging + max-cut on a core `Sstar`
    for an abstract bucket count `K : ℕ`. -/
private lemma janzer_double_exp_bucket {n K : ℕ} (G : SimpleGraph (Fin n))
    (Sstar : Finset (Fin n)) {M₀ ε : ℝ} (hK_pos : 0 < K) (hM0 : 1 ≤ M₀) (hε_pos : 0 < ε)
    (hsum_pos : 0 < ∑ u ∈ Sstar, ((Sstar.filter (G.Adj u)).card : ℝ))
    (hdeg_ge : ∀ v ∈ Sstar, M₀ ≤ ((Sstar.filter (G.Adj v)).card : ℝ))
    (hdeg_lt : ∀ v ∈ Sstar, ((Sstar.filter (G.Adj v)).card : ℝ) < M₀ ^ ((1 + ε) ^ K)) :
    ∃ bg : BipSub G, 0 < bg.edgeCount ∧
      (bg.edgeCount : ℝ) / (bg.B.card : ℝ) ≤ (bg.edgeCount : ℝ) / (bg.A.card : ℝ) ∧
      M₀ / (8 * (K : ℝ)) ≤ (bg.edgeCount : ℝ) / (bg.B.card : ℝ) ∧
      (∀ u ∈ bg.A, (bg.degA u : ℝ) ≤ (8 * (K : ℝ) * ((bg.edgeCount : ℝ) / (bg.A.card : ℝ))) ^ (1 + ε)) ∧
      (∀ v ∈ bg.B, (bg.degB v : ℝ) ≤ (8 * (K : ℝ) * ((bg.edgeCount : ℝ) / (bg.B.card : ℝ))) ^ (1 + ε)) := by
  have hKR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
  let M : ℕ → ℝ := fun j => M₀ ^ ((1 + ε) ^ j)
  have hM_nn : ∀ a : ℕ, 0 ≤ M a := fun a => by dsimp only [M]; positivity
  have hM_mono : ∀ a b : ℕ, a ≤ b → M a ≤ M b := fun a b hab =>
    Real.rpow_le_rpow_of_exponent_le hM0 (pow_le_pow_right₀ (by linarith) hab)
  have hM_succ : ∀ a : ℕ, M (a + 1) = (M a) ^ (1 + ε) := fun a => by
    dsimp only [M]; rw [← Real.rpow_mul (by linarith), pow_succ]
  let V : Fin K → Finset (Fin n) := fun j =>
    Sstar.filter (fun v => M j.1 ≤ ((Sstar.filter (G.Adj v)).card : ℝ) ∧
      ((Sstar.filter (G.Adj v)).card : ℝ) < M (j.1 + 1))
  have hV_disj : ((Finset.univ : Finset (Fin K)) : Set (Fin K)).PairwiseDisjoint V := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro v hvi hvj
    simp only [V, Finset.mem_filter] at hvi hvj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · have := hM_mono (i.1 + 1) j.1 (by omega); linarith
    · have := hM_mono (j.1 + 1) i.1 (by omega); linarith
  have hV_union : (Finset.univ : Finset (Fin K)).biUnion V = Sstar := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, V, Finset.mem_filter]
    constructor
    · rintro ⟨_, hvS, _⟩; exact hvS
    · intro hvS
      let Jv : Finset (Fin K) := Finset.univ.filter (fun j : Fin K => M j.1 ≤ ((Sstar.filter (G.Adj v)).card : ℝ))
      have hJv_ne : Jv.Nonempty := by
        refine ⟨⟨0, hK_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        have hM0_eq : M 0 = M₀ := by dsimp only [M]; simp
        rw [hM0_eq]; exact hdeg_ge v hvS
      let j0 : Fin K := Jv.max' hJv_ne
      have hj0_lo : M j0.1 ≤ ((Sstar.filter (G.Adj v)).card : ℝ) :=
        (Finset.mem_filter.mp (Finset.max'_mem Jv hJv_ne)).2
      have hj0_hi : ((Sstar.filter (G.Adj v)).card : ℝ) < M (j0.1 + 1) := by
        by_cases hlt : j0.1 + 1 < K
        · by_contra hge; push Not at hge
          let j1 : Fin K := ⟨j0.1 + 1, hlt⟩
          have hle := Finset.le_max' Jv j1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)
          change j0.1 + 1 ≤ j0.1 at hle; omega
        · have heq : j0.1 + 1 = K := by omega
          rw [heq]; exact hdeg_lt v hvS
      exact ⟨j0, hvS, hj0_lo, hj0_hi⟩
  let e_ord : Fin K → Fin K → ℝ := fun i j => ∑ u ∈ V i, (((V j).filter (G.Adj u)).card : ℝ)
  have hsum_eord : ∑ i : Fin K, ∑ j : Fin K, e_ord i j =
      ∑ u ∈ Sstar, ((Sstar.filter (G.Adj u)).card : ℝ) := by
    have hinner : ∀ i : Fin K, ∑ j : Fin K, e_ord i j = ∑ u ∈ V i, ((Sstar.filter (G.Adj u)).card : ℝ) := by
      intro i
      dsimp only [e_ord]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      have hpart : Sstar.filter (G.Adj u) = (Finset.univ : Finset (Fin K)).biUnion (fun j => (V j).filter (G.Adj u)) := by
        rw [← hV_union]; ext w; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨fun ⟨⟨j, hwj⟩, hadj⟩ => ⟨j, hwj, hadj⟩, fun ⟨j, hwj, hadj⟩ => ⟨⟨j, hwj⟩, hadj⟩⟩
      have hdisj' : ((Finset.univ : Finset (Fin K)) : Set (Fin K)).PairwiseDisjoint (fun j => (V j).filter (G.Adj u)) := by
        intro j1 hj1 j2 hj2 hne
        exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hV_disj hj1 hj2 hne)
      rw [hpart, Finset.card_biUnion hdisj', Nat.cast_sum]
    simp_rw [hinner]
    rw [← Finset.sum_biUnion hV_disj, hV_union]
  let w : Fin K → ℝ := fun i => M i.1 * ((V i).card : ℝ)
  have hsum_w : ∑ i : Fin K, w i ≤ ∑ u ∈ Sstar, ((Sstar.filter (G.Adj u)).card : ℝ) := by
    have hpart_sum : ∑ u ∈ Sstar, ((Sstar.filter (G.Adj u)).card : ℝ) =
        ∑ i : Fin K, ∑ u ∈ V i, ((Sstar.filter (G.Adj u)).card : ℝ) := by
      rw [← Finset.sum_biUnion hV_disj, hV_union]
    rw [hpart_sum]
    refine Finset.sum_le_sum (fun i _ => ?_)
    dsimp only [w]
    calc
      M i.1 * ((V i).card : ℝ) = ∑ _u ∈ V i, M i.1 := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ u ∈ V i, ((Sstar.filter (G.Adj u)).card : ℝ) :=
          Finset.sum_le_sum (fun u hu => (Finset.mem_filter.mp hu).2.1)
  have hpair_ex : ∃ i j : Fin K,
      (1 / (4 * (K : ℝ))) * w i + (1 / (4 * (K : ℝ))) * w j < e_ord i j := by
    by_contra hall
    push Not at hall
    have hsum_le : ∑ i : Fin K, ∑ j : Fin K, e_ord i j ≤
        ∑ i : Fin K, ∑ j : Fin K, ((1 / (4 * (K : ℝ))) * w i + (1 / (4 * (K : ℝ))) * w j) :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hall i j))
    have hRHS : ∑ i : Fin K, ∑ j : Fin K, ((1 / (4 * (K : ℝ))) * w i + (1 / (4 * (K : ℝ))) * w j) =
        (1 / 2 : ℝ) * ∑ i : Fin K, w i := by
      simp_rw [Finset.sum_add_distrib]
      have h1 : ∑ i : Fin K, ∑ _j : Fin K, (1 / (4 * (K : ℝ))) * w i = (1 / 4 : ℝ) * ∑ i : Fin K, w i := by
        simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        field_simp [hKR.ne']
      have h2 : ∑ _i : Fin K, ∑ j : Fin K, (1 / (4 * (K : ℝ))) * w j = (1 / 4 : ℝ) * ∑ j : Fin K, w j := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
        field_simp [hKR.ne']
      linarith
    rw [hsum_eord, hRHS] at hsum_le
    linarith
  obtain ⟨i, j, hij_gt⟩ := hpair_ex
  have hM0_le : ∀ a : Fin K, M₀ ≤ M a.1 := fun a => by
    have := hM_mono 0 a.1 (Nat.zero_le _)
    have h0 : M 0 = M₀ := by dsimp only [M]; simp
    rwa [h0] at this
  have hbg0_ex : ∃ bg0 : BipSub G, 0 < bg0.edgeCount ∧
      M₀ / (8 * (K : ℝ)) ≤ (bg0.edgeCount : ℝ) / (bg0.A.card : ℝ) ∧
      M₀ / (8 * (K : ℝ)) ≤ (bg0.edgeCount : ℝ) / (bg0.B.card : ℝ) ∧
      (∀ u ∈ bg0.A, (bg0.degA u : ℝ) ≤ (8 * (K : ℝ) * ((bg0.edgeCount : ℝ) / (bg0.A.card : ℝ))) ^ (1 + ε)) ∧
      (∀ v ∈ bg0.B, (bg0.degB v : ℝ) ≤ (8 * (K : ℝ) * ((bg0.edgeCount : ℝ) / (bg0.B.card : ℝ))) ^ (1 + ε)) := by
    by_cases hij_eq : i = j
    · subst j
      obtain ⟨bg0, hAS, hBS, _, hdegA_le, hdegB_le, hcut⟩ := exists_max_cut_bipartite G (V i)
      have he_gt : (1 / (8 * (K : ℝ))) * w i < (bg0.edgeCount : ℝ) := by
        have heq_cut : ∑ u ∈ V i, (((V i).filter (G.Adj u)).card : ℝ) = e_ord i i := rfl
        rw [heq_cut] at hcut
        have hhalf : 4 * ((1 / (8 * (K : ℝ))) * w i) = (1 / (4 * (K : ℝ))) * w i + (1 / (4 * (K : ℝ))) * w i := by ring
        linarith
      have hwi_nn : 0 ≤ w i := mul_nonneg (hM_nn i.1) (Nat.cast_nonneg _)
      have he_posR : (0 : ℝ) < (bg0.edgeCount : ℝ) := lt_of_le_of_lt (by positivity) he_gt
      have he_pos : 0 < bg0.edgeCount := by exact_mod_cast he_posR
      obtain ⟨hAne, hBne, _⟩ := bg0.edgeCount_pos_iff he_pos
      have hAR : (0 : ℝ) < (bg0.A.card : ℝ) := Nat.cast_pos.mpr hAne.card_pos
      have hBR : (0 : ℝ) < (bg0.B.card : ℝ) := Nat.cast_pos.mpr hBne.card_pos
      have hA_le_Vi : (bg0.A.card : ℝ) ≤ ((V i).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hAS)
      have hB_le_Vi : (bg0.B.card : ℝ) ≤ ((V i).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hBS)
      have hwi_le_8Ke : w i ≤ 8 * (K : ℝ) * (bg0.edgeCount : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left he_gt.le (show (0 : ℝ) ≤ 8 * (K : ℝ) by positivity)
        have hL : 8 * (K : ℝ) * ((1 / (8 * (K : ℝ))) * w i) = w i := by field_simp [hKR.ne']
        linarith
      have hMi_le_A : M i.1 ≤ 8 * (K : ℝ) * ((bg0.edgeCount : ℝ) / (bg0.A.card : ℝ)) := by
        have h1 : M i.1 * (bg0.A.card : ℝ) ≤ w i := mul_le_mul_of_nonneg_left hA_le_Vi (hM_nn i.1)
        rw [mul_div_assoc', le_div_iff₀ hAR]; linarith
      have hMi_le_B : M i.1 ≤ 8 * (K : ℝ) * ((bg0.edgeCount : ℝ) / (bg0.B.card : ℝ)) := by
        have h1 : M i.1 * (bg0.B.card : ℝ) ≤ w i := mul_le_mul_of_nonneg_left hB_le_Vi (hM_nn i.1)
        rw [mul_div_assoc', le_div_iff₀ hBR]; linarith
      refine ⟨bg0, he_pos, ?_, ?_, ?_, ?_⟩
      · rw [div_le_iff₀ (by positivity)]; linarith [hM0_le i]
      · rw [div_le_iff₀ (by positivity)]; linarith [hM0_le i]
      · intro u hu
        have huVi : u ∈ V i := hAS hu
        have h1 : (bg0.degA u : ℝ) ≤ (((V i).filter (G.Adj u)).card : ℝ) := Nat.cast_le.mpr (hdegA_le u hu)
        have h2 : (((V i).filter (G.Adj u)).card : ℝ) ≤ ((Sstar.filter (G.Adj u)).card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _)))
        have h3 : ((Sstar.filter (G.Adj u)).card : ℝ) ≤ M (i.1 + 1) := (Finset.mem_filter.mp huVi).2.2.le
        rw [hM_succ] at h3
        exact (h1.trans (h2.trans h3)).trans (Real.rpow_le_rpow (hM_nn i.1) hMi_le_A (by linarith))
      · intro v hv
        have hvVi : v ∈ V i := hBS hv
        have h1 : (bg0.degB v : ℝ) ≤ (((V i).filter (G.Adj v)).card : ℝ) := Nat.cast_le.mpr (hdegB_le v hv)
        have h2 : (((V i).filter (G.Adj v)).card : ℝ) ≤ ((Sstar.filter (G.Adj v)).card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _)))
        have h3 : ((Sstar.filter (G.Adj v)).card : ℝ) ≤ M (i.1 + 1) := (Finset.mem_filter.mp hvVi).2.2.le
        rw [hM_succ] at h3
        exact (h1.trans (h2.trans h3)).trans (Real.rpow_le_rpow (hM_nn i.1) hMi_le_B (by linarith))
    · have hdisj_ij : Disjoint (V i) (V j) := hV_disj (Finset.mem_univ i) (Finset.mem_univ j) hij_eq
      let bg0 := BipSub.induced G (V i) (V j) hdisj_ij
      have hedge_eq : (bg0.edgeCount : ℝ) = e_ord i j := by
        dsimp only [bg0, e_ord]
        unfold BipSub.edgeCount
        rw [Nat.cast_sum]
        exact Finset.sum_congr rfl (fun u hu => by rw [BipSub.induced_degA G (V i) (V j) hdisj_ij hu])
      have hwi_nn : 0 ≤ w i := mul_nonneg (hM_nn i.1) (Nat.cast_nonneg _)
      have hwj_nn : 0 ≤ w j := mul_nonneg (hM_nn j.1) (Nat.cast_nonneg _)
      have hwi4 : 0 ≤ (1 / (4 * (K : ℝ))) * w i := by positivity
      have hwj4 : 0 ≤ (1 / (4 * (K : ℝ))) * w j := by positivity
      have he_posR : (0 : ℝ) < (bg0.edgeCount : ℝ) := by rw [hedge_eq]; linarith
      have he_pos : 0 < bg0.edgeCount := by exact_mod_cast he_posR
      obtain ⟨hAne, hBne, _⟩ := bg0.edgeCount_pos_iff he_pos
      have hAR : (0 : ℝ) < (bg0.A.card : ℝ) := Nat.cast_pos.mpr hAne.card_pos
      have hBR : (0 : ℝ) < (bg0.B.card : ℝ) := Nat.cast_pos.mpr hBne.card_pos
      have hMi_le : M i.1 ≤ 8 * (K : ℝ) * ((bg0.edgeCount : ℝ) / (bg0.A.card : ℝ)) := by
        have h1 : (1 / (4 * (K : ℝ))) * w i ≤ (bg0.edgeCount : ℝ) := by rw [hedge_eq]; linarith
        have h2 : w i ≤ 4 * (K : ℝ) * (bg0.edgeCount : ℝ) := by
          have hmul := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 4 * (K : ℝ) by positivity)
          have hL : 4 * (K : ℝ) * ((1 / (4 * (K : ℝ))) * w i) = w i := by field_simp [hKR.ne']
          linarith
        change M i.1 ≤ 8 * (K : ℝ) * ((bg0.edgeCount : ℝ) / ((V i).card : ℝ))
        rw [mul_div_assoc', le_div_iff₀ (show (0 : ℝ) < ((V i).card : ℝ) from hAR)]
        dsimp only [w] at h2; linarith
      have hMj_le : M j.1 ≤ 8 * (K : ℝ) * ((bg0.edgeCount : ℝ) / (bg0.B.card : ℝ)) := by
        have h1 : (1 / (4 * (K : ℝ))) * w j ≤ (bg0.edgeCount : ℝ) := by rw [hedge_eq]; linarith
        have h2 : w j ≤ 4 * (K : ℝ) * (bg0.edgeCount : ℝ) := by
          have hmul := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 4 * (K : ℝ) by positivity)
          have hL : 4 * (K : ℝ) * ((1 / (4 * (K : ℝ))) * w j) = w j := by field_simp [hKR.ne']
          linarith
        change M j.1 ≤ 8 * (K : ℝ) * ((bg0.edgeCount : ℝ) / ((V j).card : ℝ))
        rw [mul_div_assoc', le_div_iff₀ (show (0 : ℝ) < ((V j).card : ℝ) from hBR)]
        dsimp only [w] at h2; linarith
      refine ⟨bg0, he_pos, ?_, ?_, ?_, ?_⟩
      · rw [div_le_iff₀ (by positivity)]; linarith [hM0_le i]
      · rw [div_le_iff₀ (by positivity)]; linarith [hM0_le j]
      · intro u hu
        have huVi : u ∈ V i := hu
        have h1 : (bg0.degA u : ℝ) = (((V j).filter (G.Adj u)).card : ℝ) := by
          dsimp only [bg0]; rw [BipSub.induced_degA G (V i) (V j) hdisj_ij huVi]
        have h2 : (((V j).filter (G.Adj u)).card : ℝ) ≤ ((Sstar.filter (G.Adj u)).card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _)))
        have h3 : ((Sstar.filter (G.Adj u)).card : ℝ) ≤ M (i.1 + 1) := (Finset.mem_filter.mp huVi).2.2.le
        rw [hM_succ] at h3
        have h123 : (bg0.degA u : ℝ) ≤ (M i.1) ^ (1 + ε) := by rw [h1]; exact h2.trans h3
        exact h123.trans (Real.rpow_le_rpow (hM_nn i.1) hMi_le (by linarith))
      · intro v hv
        have hvVj : v ∈ V j := hv
        have h1 : (bg0.degB v : ℝ) = (((V i).filter (G.Adj v)).card : ℝ) := by
          dsimp only [bg0]; rw [BipSub.induced_degB G (V i) (V j) hdisj_ij hvVj]
        have h2 : (((V i).filter (G.Adj v)).card : ℝ) ≤ ((Sstar.filter (G.Adj v)).card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _)))
        have h3 : ((Sstar.filter (G.Adj v)).card : ℝ) ≤ M (j.1 + 1) := (Finset.mem_filter.mp hvVj).2.2.le
        rw [hM_succ] at h3
        have h123 : (bg0.degB v : ℝ) ≤ (M j.1) ^ (1 + ε) := by rw [h1]; exact h2.trans h3
        exact h123.trans (Real.rpow_le_rpow (hM_nn j.1) hMj_le (by linarith))
  obtain ⟨bg0, he0, hdA_lo, hdB_lo, hdegA_ub, hdegB_ub⟩ := hbg0_ex
  by_cases hdle : (bg0.edgeCount : ℝ) / (bg0.B.card : ℝ) ≤ (bg0.edgeCount : ℝ) / (bg0.A.card : ℝ)
  · exact ⟨bg0, he0, hdle, hdB_lo, hdegA_ub, hdegB_ub⟩
  · push Not at hdle
    refine ⟨bg0.swap, by rw [bg0.swap_edgeCount]; exact he0, ?_, ?_, ?_, ?_⟩
    · change (bg0.swap.edgeCount : ℝ) / (bg0.A.card : ℝ) ≤ (bg0.swap.edgeCount : ℝ) / (bg0.B.card : ℝ)
      rw [bg0.swap_edgeCount]; exact hdle.le
    · change M₀ / (8 * (K : ℝ)) ≤ (bg0.swap.edgeCount : ℝ) / (bg0.A.card : ℝ)
      rw [bg0.swap_edgeCount]; exact hdA_lo
    · intro u hu
      change (bg0.degB u : ℝ) ≤ (8 * (K : ℝ) * ((bg0.swap.edgeCount : ℝ) / (bg0.B.card : ℝ))) ^ (1 + ε)
      rw [bg0.swap_edgeCount]; exact hdegB_ub u hu
    · intro v hv
      change (bg0.degA v : ℝ) ≤ (8 * (K : ℝ) * ((bg0.swap.edgeCount : ℝ) / (bg0.A.card : ℝ))) ^ (1 + ε)
      rw [bg0.swap_edgeCount]; exact hdegA_ub v hv

open scoped Classical in
/-- Core extraction + double-exponential degree bucketing wrapper for Janzer–Sudakov. -/
private lemma janzer_core_and_double_exp_bucket {n t r : ℕ} (G : SimpleGraph (Fin n))
    (ht : 2 ≤ t) (hr : 1 ≤ r)
    (hn : Real.exp (Real.exp 4) ≤ (n : ℝ))
    (hedges : (n : ℝ) * Real.log (n : ℝ) ≤ (G.edgeSet.ncard : ℝ)) :
    let ε : ℝ := 1 / (256 * (t : ℝ) * (r : ℝ))
    let K : ℕ := Nat.ceil ((4 / ε) * Real.log (Real.log (n : ℝ))) + 1
    ∃ bg : BipSub G, 0 < bg.edgeCount ∧
      (bg.edgeCount : ℝ) / (bg.B.card : ℝ) ≤ (bg.edgeCount : ℝ) / (bg.A.card : ℝ) ∧
      Real.log (n : ℝ) / (16 * (K : ℝ)) ≤ (bg.edgeCount : ℝ) / (bg.B.card : ℝ) ∧
      (∀ u ∈ bg.A, (bg.degA u : ℝ) ≤ (8 * (K : ℝ) * ((bg.edgeCount : ℝ) / (bg.A.card : ℝ))) ^ (1 + ε)) ∧
      (∀ v ∈ bg.B, (bg.degB v : ℝ) ≤ (8 * (K : ℝ) * ((bg.edgeCount : ℝ) / (bg.B.card : ℝ))) ^ (1 + ε)) := by
  dsimp only
  set ε : ℝ := 1 / (256 * (t : ℝ) * (r : ℝ))
  set K : ℕ := Nat.ceil ((4 / ε) * Real.log (Real.log (n : ℝ))) + 1
  have hε_pos : 0 < ε := by positivity
  have hε_le1 : ε ≤ 1 := by
    dsimp only [ε]; rw [div_le_one (by positivity)]
    have ht2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    nlinarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hn
  have hlog_ge_e4 : Real.exp 4 ≤ Real.log (n : ℝ) := (Real.le_log_iff_exp_le hn_pos).mpr hn
  have hlog_ge20 : (20 : ℝ) ≤ Real.log (n : ℝ) := by
    have h2 : (20 : ℝ) ≤ Real.exp 4 := by
      have he : (27 / 10 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
      calc (20 : ℝ) ≤ (27 / 10 : ℝ) ^ 4 := by norm_num
        _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) he 4
        _ = Real.exp ((4 : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul 1 4).symm
        _ = Real.exp 4 := by norm_num
    exact h2.trans hlog_ge_e4
  have hloglog_ge4 : (4 : ℝ) ≤ Real.log (Real.log (n : ℝ)) :=
    (Real.le_log_iff_exp_le (by linarith)).mpr hlog_ge_e4
  have hK_pos : 0 < K := by dsimp only [K]; omega
  obtain ⟨Sstar, _, hsum_pos, hdeg_ge, hdeg_le⟩ := janzer_extract_core G hn_pos (by linarith) hedges
  let M₀ : ℝ := Real.log (n : ℝ) / 2
  have hM0_ge10 : (10 : ℝ) ≤ M₀ := by dsimp only [M₀]; linarith
  have hMK_gt_n : (n : ℝ) < M₀ ^ ((1 + ε) ^ K) := by
    have h1e_K : Real.log (n : ℝ) ≤ (1 + ε) ^ K := by
      have hexp_half : Real.exp (ε / 2) ≤ 1 + ε := exp_half_le_one_add (by linarith) hε_le1
      have hK_ge : (4 / ε) * Real.log (Real.log (n : ℝ)) ≤ (K : ℝ) := by
        dsimp only [K]; push_cast
        linarith [Nat.le_ceil ((4 / ε) * Real.log (Real.log (n : ℝ)))]
      have hmul : 2 * Real.log (Real.log (n : ℝ)) ≤ (K : ℝ) * (ε / 2) := by
        have h1 := mul_le_mul_of_nonneg_right hK_ge (show (0 : ℝ) ≤ ε / 2 by positivity)
        have h2 : (4 / ε) * Real.log (Real.log (n : ℝ)) * (ε / 2) = 2 * Real.log (Real.log (n : ℝ)) := by
          field_simp [hε_pos.ne']; ring
        linarith
      calc
        Real.log (n : ℝ) = Real.exp (Real.log (Real.log (n : ℝ))) := (Real.exp_log (by linarith)).symm
        _ ≤ Real.exp (2 * Real.log (Real.log (n : ℝ))) := Real.exp_le_exp.mpr (by linarith)
        _ ≤ Real.exp ((K : ℝ) * (ε / 2)) := Real.exp_le_exp.mpr hmul
        _ = (Real.exp (ε / 2)) ^ K := by rw [Real.exp_nat_mul]
        _ ≤ (1 + ε) ^ K := pow_le_pow_left₀ (Real.exp_pos _).le hexp_half K
    have hlogM0 : (2 : ℝ) ≤ Real.log M₀ := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have he2 : Real.exp 2 ≤ 10 := by
        have he3 : Real.exp 1 ≤ (3 : ℝ) := by have := Real.exp_one_lt_d9; linarith
        calc Real.exp 2 = Real.exp ((2 : ℕ) * (1 : ℝ)) := by norm_num
          _ = (Real.exp 1) ^ 2 := Real.exp_nat_mul 1 2
          _ ≤ 3 ^ 2 := pow_le_pow_left₀ (Real.exp_pos 1).le he3 2
          _ ≤ 10 := by norm_num
      linarith
    have hlog_lt : Real.log (n : ℝ) < ((1 + ε) ^ K) * Real.log M₀ := by nlinarith
    calc
      (n : ℝ) = Real.exp (Real.log (n : ℝ)) := (Real.exp_log hn_pos).symm
      _ < Real.exp (((1 + ε) ^ K) * Real.log M₀) := Real.exp_lt_exp.mpr hlog_lt
      _ = M₀ ^ ((1 + ε) ^ K) := by rw [mul_comm, Real.rpow_def_of_pos (by linarith)]
  obtain ⟨bg, he, hdle, hdB_lo, hdegA, hdegB⟩ :=
    janzer_double_exp_bucket G Sstar hK_pos (by linarith) hε_pos hsum_pos hdeg_ge
      (fun v hv => lt_of_le_of_lt (hdeg_le v hv) hMK_gt_n)
  have hM0_div : Real.log (n : ℝ) / (16 * (K : ℝ)) = M₀ / (8 * (K : ℝ)) := by dsimp only [M₀]; ring
  exact ⟨bg, he, hdle, by rwa [hM0_div], hdegA, hdegB⟩

open scoped Classical in
/-- Double dyadic bucketing (first on `B`, then on `A`) followed by Theorem A:
    given `bg` with `dB ≤ dA` and degree bounds `ΔA, ΔB`, yields a `D_reg`-balanced subgraph
    with output degree at least `dB / (32 * qA * max qA qB)`. -/
private lemma janzer_double_bucket_reg {n : ℕ} {G : SimpleGraph (Fin n)} (bg : BipSub G)
    (he : 0 < bg.edgeCount)
    (hdle : (bg.edgeCount : ℝ) / (bg.B.card : ℝ) ≤ (bg.edgeCount : ℝ) / (bg.A.card : ℝ))
    {ΔA ΔB : ℝ}
    (hΔA : ∀ u ∈ bg.A, (bg.degA u : ℝ) ≤ ΔA)
    (hΔB : ∀ v ∈ bg.B, (bg.degB v : ℝ) ≤ ΔB)
    {qB qA : ℕ} (hqB1 : 1 ≤ qB) (hqA1 : 1 ≤ qA)
    (hqB : 2 * (ΔB / ((bg.edgeCount : ℝ) / (bg.B.card : ℝ))) < (2 : ℝ) ^ qB)
    (hqA : 4 * (qB : ℝ) * (ΔA / ((bg.edgeCount : ℝ) / (bg.A.card : ℝ))) < (2 : ℝ) ^ qA) :
    let dB : ℝ := (bg.edgeCount : ℝ) / (bg.B.card : ℝ)
    let d_out : ℝ := dB / (32 * (qA : ℝ) * max (qA : ℝ) (qB : ℝ))
    ∃ H : G.Subgraph, IsBalanced H.coe (64 * (500000 : ℝ) ^ 2) ∧
      d_out / 8 + 1 ≤ (H.verts.ncard : ℝ) ∧
      (d_out / 16) * (H.verts.ncard : ℝ) ≤ (H.edgeSet.ncard : ℝ) := by
  dsimp only
  obtain ⟨hAne, hBne, _⟩ := bg.edgeCount_pos_iff he
  have hAR : (0 : ℝ) < (bg.A.card : ℝ) := Nat.cast_pos.mpr hAne.card_pos
  have hBR : (0 : ℝ) < (bg.B.card : ℝ) := Nat.cast_pos.mpr hBne.card_pos
  have heR : (0 : ℝ) < (bg.edgeCount : ℝ) := Nat.cast_pos.mpr he
  let dA : ℝ := (bg.edgeCount : ℝ) / (bg.A.card : ℝ)
  let dB : ℝ := (bg.edgeCount : ℝ) / (bg.B.card : ℝ)
  have hdA_pos : 0 < dA := div_pos heR hAR
  have hdB_pos : 0 < dB := div_pos heR hBR
  have hqBR : (0 : ℝ) < (qB : ℝ) := Nat.cast_pos.mpr (by omega)
  have hqAR : (0 : ℝ) < (qA : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Step 1: bucket B with qB
  obtain ⟨bg2, s₀, hA2_eq, _, hB2_ne, he2_pos, he2_ge, hs0_lo, _, hdeg2_B, _, hdeg2_A⟩ :=
    bipSub_dyadic_bucket_B bg he hΔB hqB1 hqB
  have hB2R : (0 : ℝ) < (bg2.B.card : ℝ) := Nat.cast_pos.mpr hB2_ne.card_pos
  have he2R : (0 : ℝ) < (bg2.edgeCount : ℝ) := Nat.cast_pos.mpr he2_pos
  have hA2_card : bg2.A.card = bg.A.card := congrArg Finset.card hA2_eq
  let dA2 : ℝ := (bg2.edgeCount : ℝ) / (bg2.A.card : ℝ)
  let dB2 : ℝ := (bg2.edgeCount : ℝ) / (bg2.B.card : ℝ)
  have hdA2_ge : dA / (2 * (qB : ℝ)) ≤ dA2 := by
    dsimp only [dA, dA2]
    rw [hA2_card, div_div, mul_comm (bg.A.card : ℝ), ← div_div]
    exact div_le_div_of_nonneg_right he2_ge hAR.le
  have hdA2_pos : 0 < dA2 := lt_of_lt_of_le (by positivity) hdA2_ge
  have hdB2_ge_s0 : s₀ ≤ dB2 := by
    have hsum : s₀ * (bg2.B.card : ℝ) ≤ (bg2.edgeCount : ℝ) := by
      calc
        s₀ * (bg2.B.card : ℝ) = ∑ _v ∈ bg2.B, s₀ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ v ∈ bg2.B, (bg2.degB v : ℝ) := Finset.sum_le_sum (fun v hv => (hdeg2_B v hv).1)
        _ = (bg2.edgeCount : ℝ) := by exact_mod_cast bg2.edgeCount_eq_sum_B.symm
    exact (le_div_iff₀ hB2R).mpr hsum
  have hdB2_ge : dB / 2 ≤ dB2 := hs0_lo.trans hdB2_ge_s0
  have hdeg2_A_ΔA : ∀ u ∈ bg2.A, (bg2.degA u : ℝ) ≤ ΔA := fun u hu =>
    (Nat.cast_le.mpr (hdeg2_A u hu)).trans (hΔA u (hA2_eq ▸ hu))
  -- Step 2: bucket A (= bg2.swap.B) with qA
  have he2_sw : 0 < bg2.swap.edgeCount := by rw [bg2.swap_edgeCount]; exact he2_pos
  have hqA_sw : 2 * (ΔA / ((bg2.swap.edgeCount : ℝ) / (bg2.swap.B.card : ℝ))) < (2 : ℝ) ^ qA := by
    have hΔA_nn : 0 ≤ ΔA := by
      obtain ⟨u0, hu0⟩ := hAne
      exact (Nat.cast_nonneg _).trans (hΔA u0 hu0)
    have h1 : 2 * (ΔA / dA2) ≤ 4 * (qB : ℝ) * (ΔA / dA) := by
      have hdiv : ΔA / dA2 ≤ ΔA / (dA / (2 * (qB : ℝ))) :=
        div_le_div_of_nonneg_left hΔA_nn (by positivity) hdA2_ge
      have heq : 2 * (ΔA / (dA / (2 * (qB : ℝ)))) = 4 * (qB : ℝ) * (ΔA / dA) := by
        field_simp [hdA_pos.ne', hqBR.ne']; ring
      linarith
    have heq2 : (bg2.swap.edgeCount : ℝ) / (bg2.swap.B.card : ℝ) = dA2 := by
      change (bg2.swap.edgeCount : ℝ) / (bg2.A.card : ℝ) = dA2
      rw [bg2.swap_edgeCount]
    rw [heq2]
    exact lt_of_le_of_lt h1 hqA
  obtain ⟨bg3_sw, s₁, hA3sw_eq, _, hB3sw_ne, he3sw_pos, he3sw_ge, hs1_lo, _, hdeg3sw_B, _, hdeg3sw_A⟩ :=
    bipSub_dyadic_bucket_B bg2.swap he2_sw
      (fun u hu => hdeg2_A_ΔA u hu) hqA1 hqA_sw
  let bg3 := bg3_sw.swap
  have he3_pos : 0 < bg3.edgeCount := by rw [bg3_sw.swap_edgeCount]; exact he3sw_pos
  have he3_eq : bg3.edgeCount = bg3_sw.edgeCount := bg3_sw.swap_edgeCount
  have hB3_eq : bg3.B = bg2.B := hA3sw_eq
  have hA3_ne : bg3.A.Nonempty := hB3sw_ne
  have hA3R : (0 : ℝ) < (bg3.A.card : ℝ) := Nat.cast_pos.mpr hA3_ne.card_pos
  have hB3R : (0 : ℝ) < (bg3.B.card : ℝ) := by rw [hB3_eq]; exact hB2R
  have he3R : (0 : ℝ) < (bg3.edgeCount : ℝ) := Nat.cast_pos.mpr he3_pos
  let dA3 : ℝ := (bg3.edgeCount : ℝ) / (bg3.A.card : ℝ)
  let dB3 : ℝ := (bg3.edgeCount : ℝ) / (bg3.B.card : ℝ)
  have hdA3_pos : 0 < dA3 := div_pos he3R hA3R
  have hdB3_pos : 0 < dB3 := div_pos he3R hB3R
  have hdA3_ge_s1 : s₁ ≤ dA3 := by
    have hsum : s₁ * (bg3.A.card : ℝ) ≤ (bg3.edgeCount : ℝ) := by
      calc
        s₁ * (bg3.A.card : ℝ) = ∑ _u ∈ bg3.A, s₁ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ u ∈ bg3.A, (bg3.degA u : ℝ) := Finset.sum_le_sum (fun u hu => (hdeg3sw_B u hu).1)
        _ = (bg3.edgeCount : ℝ) := by exact_mod_cast rfl
    exact (le_div_iff₀ hA3R).mpr hsum
  have hdA3_ge : dA / (4 * (qB : ℝ)) ≤ dA3 := by
    have hs1' : dA2 / 2 ≤ s₁ := by
      change ((bg2.swap.edgeCount : ℝ) / (bg2.A.card : ℝ)) / 2 ≤ s₁ at hs1_lo
      rw [bg2.swap_edgeCount] at hs1_lo
      exact hs1_lo
    have h4 : dA / (4 * (qB : ℝ)) = (dA / (2 * (qB : ℝ))) / 2 := by ring
    linarith
  have hdB3_ge_dB2 : dB2 / (2 * (qA : ℝ)) ≤ dB3 := by
    dsimp only [dB2, dB3]
    rw [hB3_eq, he3_eq, div_div, mul_comm (bg2.B.card : ℝ), ← div_div]
    rw [bg2.swap_edgeCount] at he3sw_ge
    exact div_le_div_of_nonneg_right he3sw_ge hB2R.le
  have hdB3_ge : dB / (4 * (qA : ℝ)) ≤ dB3 := by
    have h1 : dB / (4 * (qA : ℝ)) ≤ dB2 / (2 * (qA : ℝ)) := by
      have : (dB / 2) / (2 * (qA : ℝ)) ≤ dB2 / (2 * (qA : ℝ)) :=
        div_le_div_of_nonneg_right hdB2_ge (by positivity)
      have heq : (dB / 2) / (2 * (qA : ℝ)) = dB / (4 * (qA : ℝ)) := by ring
      linarith
    exact h1.trans hdB3_ge_dB2
  have hΔA3 : ∀ u ∈ bg3.A, (bg3.degA u : ℝ) ≤ 2 * dA3 := fun u hu =>
    ((hdeg3sw_B u hu).2.le).trans (by linarith)
  have hΔB3 : ∀ v ∈ bg3.B, (bg3.degB v : ℝ) ≤ 4 * (qA : ℝ) * dB3 := fun v hv => by
    have h1 : (bg3.degB v : ℝ) ≤ (bg2.degB v : ℝ) := Nat.cast_le.mpr (hdeg3sw_A v hv)
    have h2 : (bg2.degB v : ℝ) ≤ 2 * s₀ := (hdeg2_B v (hB3_eq ▸ hv)).2.le
    have h3 : 2 * dB2 ≤ 4 * (qA : ℝ) * dB3 := by
      have := (div_le_iff₀ (show (0 : ℝ) < 2 * (qA : ℝ) by positivity)).mp hdB3_ge_dB2
      linarith
    linarith
  obtain ⟨H, hbal, hverts, hedges⟩ := bipSub_poly_reg_ub bg3 he3_pos hΔA3 hΔB3
  change min dA3 dB3 / ((2 * dA3 / dA3) * (4 * (qA : ℝ) * dB3 / dB3)) / 8 + 1 ≤ (H.verts.ncard : ℝ) at hverts
  change (min dA3 dB3 / ((2 * dA3 / dA3) * (4 * (qA : ℝ) * dB3 / dB3)) / 16) * (H.verts.ncard : ℝ) ≤
    (H.edgeSet.ncard : ℝ) at hedges
  have hmin_ge : dB / (4 * max (qA : ℝ) (qB : ℝ)) ≤ min dA3 dB3 := by
    apply le_min
    · have h1 : dB / (4 * max (qA : ℝ) (qB : ℝ)) ≤ dA / (4 * (qB : ℝ)) :=
        div_le_div₀ hdA_pos.le hdle (by positivity) (by gcongr; exact le_max_right _ _)
      exact h1.trans hdA3_ge
    · have h1 : dB / (4 * max (qA : ℝ) (qB : ℝ)) ≤ dB / (4 * (qA : ℝ)) :=
        div_le_div_of_nonneg_left hdB_pos.le (by positivity) (by gcongr; exact le_max_left _ _)
      exact h1.trans hdB3_ge
  have hratio_eq : (2 * dA3 / dA3) * (4 * (qA : ℝ) * dB3 / dB3) = 8 * (qA : ℝ) := by
    field_simp [hdA3_pos.ne', hdB3_pos.ne']; ring
  have hdout_le : dB / (32 * (qA : ℝ) * max (qA : ℝ) (qB : ℝ)) ≤
      min dA3 dB3 / ((2 * dA3 / dA3) * (4 * (qA : ℝ) * dB3 / dB3)) := by
    rw [hratio_eq]
    have h1 : (dB / (4 * max (qA : ℝ) (qB : ℝ))) / (8 * (qA : ℝ)) ≤ min dA3 dB3 / (8 * (qA : ℝ)) :=
      div_le_div_of_nonneg_right hmin_ge (by positivity)
    have h2 : (dB / (4 * max (qA : ℝ) (qB : ℝ))) / (8 * (qA : ℝ)) =
        dB / (32 * (qA : ℝ) * max (qA : ℝ) (qB : ℝ)) := by
      rw [div_div]; congr 1; ring
    linarith
  refine ⟨H, hbal, ?_, ?_⟩
  · change (dB / (32 * (qA : ℝ) * max (qA : ℝ) (qB : ℝ))) / 8 + 1 ≤ _
    linarith
  · change ((dB / (32 * (qA : ℝ) * max (qA : ℝ) (qB : ℝ))) / 16) * (H.verts.ncard : ℝ) ≤ _
    have hmul : ((dB / (32 * (qA : ℝ) * max (qA : ℝ) (qB : ℝ))) / 16) * (H.verts.ncard : ℝ) ≤
        ((min dA3 dB3 / ((2 * dA3 / dA3) * (4 * (qA : ℝ) * dB3 / dB3))) / 16) * (H.verts.ncard : ℝ) := by
      gcongr
    exact hmul.trans hedges

open scoped Classical in
/-- Case B2, Step 1 (`C_4`-free subsampling): given a cleaned bipartite subgraph `bg` with
    right degrees in `[s₀ / (5 t), 2 s₀)`, left degrees `≤ ΔA_ub`, and pairwise left codegrees
    `≤ M_codeg`, sampling `B` with probability `p = 1 / (64 s₀² M_codeg)` and discarding conflicts,
    over-degree left vertices, and low-degree right vertices produces a `C_4`-free subgraph. -/
private lemma janzer_c4_free_subsample {n t r : ℕ} {G : SimpleGraph (Fin n)} (bg : BipSub G)
    (he : 0 < bg.edgeCount) (ht : 2 ≤ t) (_hr : 1 ≤ r)
    {s₀ ΔA_ub M_codeg : ℝ} (hs0_pos : 0 < s₀) (hM_pos : 0 < M_codeg)
    (hdegA : ∀ u ∈ bg.A, (bg.degA u : ℝ) ≤ ΔA_ub)
    (hdegB_lo : ∀ v ∈ bg.B, s₀ / (5 * (t : ℝ)) ≤ (bg.degB v : ℝ))
    (hdegB_hi : ∀ v ∈ bg.B, (bg.degB v : ℝ) < 2 * s₀)
    (hcodeg : ∀ u ∈ bg.A, ∀ u' ∈ bg.A, u ≠ u' →
      ∀ (inst : DecidablePred (fun v => bg.H.Adj u v ∧ bg.H.Adj u' v)),
        ((@Finset.filter _ (fun v => bg.H.Adj u v ∧ bg.H.Adj u' v) inst bg.B).card : ℝ) ≤ M_codeg)
    (hp_le1 : 1 / (64 * s₀ ^ 2 * M_codeg) ≤ 1)
    (hpΔ_ge1 : 1 ≤ (1 / (64 * s₀ ^ 2 * M_codeg)) * ΔA_ub)
    (hs0_ge_r : 16 * (r : ℝ) ≤ s₀ / (20 * (t : ℝ))) :
    let pval : ℝ := 1 / (64 * s₀ ^ 2 * M_codeg)
    ∃ bg' : BipSub G, bg'.A ⊆ bg.A ∧ bg'.B ⊆ bg.B ∧ bg'.H ≤ bg.H ∧
      0 < bg'.edgeCount ∧
      (1 / 4 : ℝ) * pval * (bg.edgeCount : ℝ) ≤ (bg'.edgeCount : ℝ) ∧
      (∀ v₁ ∈ bg'.B, ∀ v₂ ∈ bg'.B, v₁ ≠ v₂ →
        ∀ (inst : DecidablePred (fun u => bg'.H.Adj u v₁ ∧ bg'.H.Adj u v₂)),
          (@Finset.filter _ (fun u => bg'.H.Adj u v₁ ∧ bg'.H.Adj u v₂) inst bg'.A).card ≤ 1) ∧
      (∀ u ∈ bg'.A, (bg'.degA u : ℝ) ≤ 8 * pval * ΔA_ub) ∧
      (∀ v ∈ bg'.B, 16 * (r : ℝ) ≤ (bg'.degB v : ℝ) ∧ (bg'.degB v : ℝ) < 2 * s₀) := by
  dsimp only
  set pval : ℝ := 1 / (64 * s₀ ^ 2 * M_codeg)
  have hp_pos : 0 < pval := by positivity
  have hp0 : 0 ≤ pval := hp_pos.le
  have htR : (0 : ℝ) < (t : ℝ) := by positivity
  let Δ₃ : ℝ := 8 * pval * ΔA_ub
  have hΔ3_pos : 0 < Δ₃ := by dsimp only [Δ₃]; linarith
  let p : bg.B → ℝ := fun _ => pval
  let Nu : Fin n → Finset bg.B := fun u => Finset.univ.filter (fun v : bg.B => bg.H.Adj u v.1)
  have hNu_card : ∀ u : Fin n, (Nu u).card = bg.degA u := by
    intro u; unfold BipSub.degA
    refine Finset.card_nbij (fun v : bg.B => v.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
    · intro v hv
      simp only [Finset.mem_coe, Nu, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨v.2, hv⟩)
    · intro v hv
      simp only [Finset.mem_coe, Finset.mem_filter] at hv
      exact ⟨⟨v, hv.1⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv.2⟩), rfl⟩
  let BadSub : bg.B → Finset bg.B := fun v =>
    (Finset.univ.erase v).filter (fun v' =>
      2 ≤ (bg.A.filter (fun u => bg.H.Adj u v.1 ∧ bg.H.Adj u v'.1)).card)
  have hBadSub_card : ∀ v : bg.B, ((BadSub v).card : ℝ) ≤ 4 * s₀ ^ 2 * M_codeg := by
    intro v
    let Nv : Finset (Fin n) := bg.A.filter (bg.H.Adj v.1)
    have hNv_card : (Nv.card : ℝ) < 2 * s₀ := hdegB_hi v.1 v.2
    have hsub : (BadSub v).image Subtype.val ⊆
        (Nv ×ˢ Nv).biUnion (fun pr =>
          if pr.1 ≠ pr.2 then bg.B.filter (fun w => bg.H.Adj pr.1 w ∧ bg.H.Adj pr.2 w) else ∅) := by
      intro w hw
      obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hw
      have hcard2 : 2 ≤ (bg.A.filter (fun u => bg.H.Adj u v.1 ∧ bg.H.Adj u v'.1)).card :=
        (Finset.mem_filter.mp hv').2
      obtain ⟨u1, hu1, u2, hu2, hne⟩ :=
        Finset.one_lt_card.mp (by omega : 1 < (bg.A.filter (fun u => bg.H.Adj u v.1 ∧ bg.H.Adj u v'.1)).card)
      simp only [Finset.mem_filter] at hu1 hu2
      refine Finset.mem_biUnion.mpr ⟨(u1, u2), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
      · exact Finset.mem_filter.mpr ⟨hu1.1, bg.H.adj_symm hu1.2.1⟩
      · exact Finset.mem_filter.mpr ⟨hu2.1, bg.H.adj_symm hu2.2.1⟩
      · dsimp only
        simp only [eq_true hne, ↓reduceIte, Finset.mem_filter]
        exact ⟨v'.2, hu1.2.2, hu2.2.2⟩
    have himg_card : ((BadSub v).image Subtype.val).card = (BadSub v).card :=
      Finset.card_image_of_injective _ Subtype.val_injective
    have hcard_le : ((BadSub v).card : ℝ) ≤
        ∑ pr ∈ Nv ×ˢ Nv,
          ((if pr.1 ≠ pr.2 then bg.B.filter (fun w => bg.H.Adj pr.1 w ∧ bg.H.Adj pr.2 w) else ∅).card : ℝ) := by
      rw [← himg_card]
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hterm_le : ∀ pr ∈ Nv ×ˢ Nv,
        ((if pr.1 ≠ pr.2 then bg.B.filter (fun w => bg.H.Adj pr.1 w ∧ bg.H.Adj pr.2 w) else ∅).card : ℝ) ≤
          M_codeg := by
      intro pr hpr
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpr
      by_cases hne : pr.1 ≠ pr.2
      · simp only [eq_true hne, ↓reduceIte]
        exact hcodeg pr.1 (Finset.mem_filter.mp hp1).1 pr.2 (Finset.mem_filter.mp hp2).1 hne _
      · simp only [hne, ↓reduceIte, Finset.card_empty, Nat.cast_zero]
        exact hM_pos.le
    calc
      ((BadSub v).card : ℝ) ≤ ∑ _pr ∈ Nv ×ˢ Nv, M_codeg := hcard_le.trans (Finset.sum_le_sum hterm_le)
      _ = ((Nv.card : ℝ) ^ 2) * M_codeg := by
          rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul, Nat.cast_mul, sq]
      _ ≤ (2 * s₀) ^ 2 * M_codeg := by gcongr
      _ = 4 * s₀ ^ 2 * M_codeg := by ring
  -- Define score f(S) = e(A, S) - Type1(S) - Type2(S) - (s₀ / (20 t)) * |S|
  let Type1 : Finset bg.B → ℝ := fun S =>
    ∑ v : bg.B, (bg.degB v.1 : ℝ) * (if v ∈ S ∧ ∃ v' ∈ BadSub v, v' ∈ S then (1 : ℝ) else 0)
  let Type2 : Finset bg.B → ℝ := fun S =>
    ∑ u ∈ bg.A, (if Δ₃ < ((Nu u ∩ S).card : ℝ) then ((Nu u ∩ S).card : ℝ) else 0)
  let eTot : Finset bg.B → ℝ := fun S => ∑ v : bg.B, (bg.degB v.1 : ℝ) * (if v ∈ S then (1 : ℝ) else 0)
  let f : Finset bg.B → ℝ := fun S =>
    eTot S - Type1 S - Type2 S - (s₀ / (20 * (t : ℝ))) * (S.card : ℝ)
  have hE_eTot : ∑ S : Finset bg.B, prodWeight p S * eTot S = pval * (bg.edgeCount : ℝ) := by
    dsimp only [eTot]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ v : bg.B, ∑ S : Finset bg.B, prodWeight p S * ((bg.degB v.1 : ℝ) * (if v ∈ S then 1 else 0)) =
        pval * (bg.degB v.1 : ℝ) := by
      intro v
      have hrew : ∑ S : Finset bg.B, prodWeight p S * ((bg.degB v.1 : ℝ) * (if v ∈ S then 1 else 0)) =
          (bg.degB v.1 : ℝ) * ∑ S : Finset bg.B, prodWeight p S * (if v ∈ S then 1 else 0) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun S _ => by ring)
      rw [hrew, sum_prodWeight_mem p v]; dsimp only [p]; ring
    simp_rw [hinner]
    rw [← Finset.mul_sum, Finset.sum_coe_sort bg.B (fun v => (bg.degB v : ℝ))]
    have hsumB : ∑ v ∈ bg.B, (bg.degB v : ℝ) = (bg.edgeCount : ℝ) := by
      exact_mod_cast bg.edgeCount_eq_sum_B.symm
    rw [hsumB]
  have hE_Type1 : ∑ S : Finset bg.B, prodWeight p S * Type1 S ≤ (1 / 16 : ℝ) * pval * (bg.edgeCount : ℝ) := by
    dsimp only [Type1]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ v : bg.B,
        ∑ S : Finset bg.B, prodWeight p S *
          ((bg.degB v.1 : ℝ) * (if v ∈ S ∧ ∃ v' ∈ BadSub v, v' ∈ S then (1 : ℝ) else 0)) ≤
        (1 / 16 : ℝ) * pval * (bg.degB v.1 : ℝ) := by
      intro v
      have hind : ∀ S : Finset bg.B,
          (if v ∈ S ∧ ∃ v' ∈ BadSub v, v' ∈ S then (1 : ℝ) else 0) ≤
            ∑ v' ∈ BadSub v, (if v ∈ S ∧ v' ∈ S then (1 : ℝ) else 0) := by
        intro S
        split_ifs with h
        · obtain ⟨hvS, v', hv'B, hv'S⟩ := h
          calc
            (1 : ℝ) = (if v ∈ S ∧ v' ∈ S then (1 : ℝ) else 0) := by simp [hvS, hv'S]
            _ ≤ ∑ w ∈ BadSub v, (if v ∈ S ∧ w ∈ S then (1 : ℝ) else 0) :=
                Finset.single_le_sum (f := fun w => if v ∈ S ∧ w ∈ S then (1 : ℝ) else 0)
                  (fun w _ => by split_ifs <;> norm_num) hv'B
        · exact Finset.sum_nonneg (fun w _ => by split_ifs <;> norm_num)
      have hprob : ∑ S : Finset bg.B, prodWeight p S *
            (if v ∈ S ∧ ∃ v' ∈ BadSub v, v' ∈ S then (1 : ℝ) else 0) ≤ (1 / 16 : ℝ) * pval := by
        calc
          ∑ S : Finset bg.B, prodWeight p S *
              (if v ∈ S ∧ ∃ v' ∈ BadSub v, v' ∈ S then (1 : ℝ) else 0)
            ≤ ∑ S : Finset bg.B, prodWeight p S *
                (∑ v' ∈ BadSub v, (if v ∈ S ∧ v' ∈ S then (1 : ℝ) else 0)) :=
              Finset.sum_le_sum (fun S _ =>
                mul_le_mul_of_nonneg_left (hind S) (prodWeight_nonneg (fun _ => hp0) (fun _ => hp_le1) S))
          _ = ∑ v' ∈ BadSub v, ∑ S : Finset bg.B, prodWeight p S * (if v ∈ S ∧ v' ∈ S then (1 : ℝ) else 0) := by
              simp_rw [Finset.mul_sum]; exact Finset.sum_comm
          _ = ∑ _v' ∈ BadSub v, pval * pval := by
              refine Finset.sum_congr rfl (fun v' hv' => ?_)
              have hne : v ≠ v' := (Finset.ne_of_mem_erase (Finset.mem_filter.mp hv').1).symm
              exact sum_prodWeight_pair p hne
          _ = ((BadSub v).card : ℝ) * (pval * pval) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (4 * s₀ ^ 2 * M_codeg) * (pval * pval) := by gcongr; exact hBadSub_card v
          _ = (1 / 16 : ℝ) * pval := by
              have hprod : (4 * s₀ ^ 2 * M_codeg) * pval = (1 / 16 : ℝ) := by
                dsimp only [pval]; field_simp [hs0_pos.ne', hM_pos.ne']; ring
              calc (4 * s₀ ^ 2 * M_codeg) * (pval * pval)
                  = ((4 * s₀ ^ 2 * M_codeg) * pval) * pval := by ring
                _ = (1 / 16 : ℝ) * pval := by rw [hprod]
      have hrew : ∑ S : Finset bg.B, prodWeight p S *
            ((bg.degB v.1 : ℝ) * (if v ∈ S ∧ ∃ v' ∈ BadSub v, v' ∈ S then (1 : ℝ) else 0)) =
          (bg.degB v.1 : ℝ) * ∑ S : Finset bg.B, prodWeight p S *
            (if v ∈ S ∧ ∃ v' ∈ BadSub v, v' ∈ S then (1 : ℝ) else 0) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun S _ => by ring)
      rw [hrew]
      have := mul_le_mul_of_nonneg_left hprob (Nat.cast_nonneg (bg.degB v.1))
      linarith
    calc
      ∑ v : bg.B, ∑ S : Finset bg.B, prodWeight p S *
          ((bg.degB v.1 : ℝ) * (if v ∈ S ∧ ∃ v' ∈ BadSub v, v' ∈ S then (1 : ℝ) else 0))
        ≤ ∑ v : bg.B, (1 / 16 : ℝ) * pval * (bg.degB v.1 : ℝ) := Finset.sum_le_sum (fun v _ => hterm v)
      _ = (1 / 16 : ℝ) * pval * (bg.edgeCount : ℝ) := by
          rw [← Finset.mul_sum, Finset.sum_coe_sort bg.B (fun v => (bg.degB v : ℝ))]
          have hsumB : ∑ v ∈ bg.B, (bg.degB v : ℝ) = (bg.edgeCount : ℝ) := by
            exact_mod_cast bg.edgeCount_eq_sum_B.symm
          rw [hsumB]
  have hE_Type2 : ∑ S : Finset bg.B, prodWeight p S * Type2 S ≤ (1 / 4 : ℝ) * pval * (bg.edgeCount : ℝ) := by
    dsimp only [Type2]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ u ∈ bg.A,
        ∑ S : Finset bg.B, prodWeight p S *
          (if Δ₃ < ((Nu u ∩ S).card : ℝ) then ((Nu u ∩ S).card : ℝ) else 0) ≤
        (1 / 4 : ℝ) * pval * (bg.degA u : ℝ) := by
      intro u hu
      have htrunc := sum_prodWeight_trunc_le (p := p) (fun _ => hp0) (fun _ => hp_le1) hΔ3_pos
        (X := fun S => ((Nu u ∩ S).card : ℝ)) (fun _ => Nat.cast_nonneg _)
      have hsq := sum_prodWeight_card_inter_sq_le (p := p) (fun _ => hp0) (Nu u)
      have hmu_eq : ∑ _v ∈ Nu u, pval = pval * (bg.degA u : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, hNu_card u, mul_comm]
      have hmu_le : pval * (bg.degA u : ℝ) ≤ pval * ΔA_ub := by gcongr; exact hdegA u hu
      have hsq_bd : (pval * (bg.degA u : ℝ)) ^ 2 + pval * (bg.degA u : ℝ) ≤
          2 * (pval * (bg.degA u : ℝ)) * (pval * ΔA_ub) := by
        have h1 : (pval * (bg.degA u : ℝ)) ^ 2 ≤ (pval * (bg.degA u : ℝ)) * (pval * ΔA_ub) := by
          rw [sq]; exact mul_le_mul_of_nonneg_left hmu_le (by positivity)
        have h2 : pval * (bg.degA u : ℝ) ≤ (pval * (bg.degA u : ℝ)) * (pval * ΔA_ub) := by
          simpa using mul_le_mul_of_nonneg_left hpΔ_ge1 (show (0 : ℝ) ≤ pval * (bg.degA u : ℝ) by positivity)
        linarith
      dsimp only [p] at hsq
      rw [hmu_eq] at hsq
      have hdiv : (2 * (pval * (bg.degA u : ℝ)) * (pval * ΔA_ub)) / Δ₃ = (1 / 4 : ℝ) * pval * (bg.degA u : ℝ) := by
        dsimp only [Δ₃]
        have hΔA_pos : 0 < ΔA_ub := by nlinarith
        field_simp [hp_pos.ne', hΔA_pos.ne']; ring
      exact htrunc.trans ((div_le_div_of_nonneg_right (hsq.trans hsq_bd) hΔ3_pos.le).trans hdiv.le)
    calc
      ∑ u ∈ bg.A, ∑ S : Finset bg.B, prodWeight p S *
          (if Δ₃ < ((Nu u ∩ S).card : ℝ) then ((Nu u ∩ S).card : ℝ) else 0)
        ≤ ∑ u ∈ bg.A, (1 / 4 : ℝ) * pval * (bg.degA u : ℝ) := Finset.sum_le_sum hterm
      _ = (1 / 4 : ℝ) * pval * (bg.edgeCount : ℝ) := by
          rw [← Finset.mul_sum]; congr 1; exact_mod_cast rfl
  have hE_card : ∑ S : Finset bg.B, prodWeight p S * ((s₀ / (20 * (t : ℝ))) * (S.card : ℝ)) ≤
      (1 / 4 : ℝ) * pval * (bg.edgeCount : ℝ) := by
    have hrew : ∑ S : Finset bg.B, prodWeight p S * ((s₀ / (20 * (t : ℝ))) * (S.card : ℝ)) =
        (s₀ / (20 * (t : ℝ))) * ∑ S : Finset bg.B, prodWeight p S * (((Finset.univ : Finset bg.B) ∩ S).card : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun S _ => by rw [Finset.univ_inter]; ring)
    rw [hrew, sum_prodWeight_card_inter p Finset.univ]
    dsimp only [p]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    have hB_le : (s₀ / (5 * (t : ℝ))) * (bg.B.card : ℝ) ≤ (bg.edgeCount : ℝ) := by
      calc
        (s₀ / (5 * (t : ℝ))) * (bg.B.card : ℝ) = ∑ _v ∈ bg.B, (s₀ / (5 * (t : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ v ∈ bg.B, (bg.degB v : ℝ) := Finset.sum_le_sum hdegB_lo
        _ = (bg.edgeCount : ℝ) := by exact_mod_cast bg.edgeCount_eq_sum_B.symm
    have hq : (s₀ / (20 * (t : ℝ))) * ((bg.B.card : ℝ) * pval) =
        (1 / 4 : ℝ) * pval * ((s₀ / (5 * (t : ℝ))) * (bg.B.card : ℝ)) := by ring
    rw [hq]; gcongr
  have hE_f : (1 / 4 : ℝ) * pval * (bg.edgeCount : ℝ) ≤ ∑ S : Finset bg.B, prodWeight p S * f S := by
    have hdecomp : ∑ S : Finset bg.B, prodWeight p S * f S =
        (∑ S : Finset bg.B, prodWeight p S * eTot S) -
        (∑ S : Finset bg.B, prodWeight p S * Type1 S) -
        (∑ S : Finset bg.B, prodWeight p S * Type2 S) -
        (∑ S : Finset bg.B, prodWeight p S * ((s₀ / (20 * (t : ℝ))) * (S.card : ℝ))) := by
      dsimp only [f]
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [hdecomp, hE_eTot]
    have heR : (0 : ℝ) < (bg.edgeCount : ℝ) := Nat.cast_pos.mpr he
    have hp_e : 0 ≤ pval * (bg.edgeCount : ℝ) := by positivity
    linarith
  obtain ⟨S, hSf⟩ := exists_of_sum_prodWeight_ge (p := p) (fun _ => hp0) (fun _ => hp_le1) hE_f
  -- Construct deterministic C_4-free subgraph from S
  let B' : Finset (Fin n) := S.image Subtype.val
  have hB'_sub : B' ⊆ bg.B := fun x hx => by obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx; exact v.2
  have hNu_inter : ∀ u : Fin n, (Nu u ∩ S).card = (B'.filter (bg.H.Adj u)).card := by
    intro u
    refine Finset.card_nbij (fun v : bg.B => v.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
    · intro v hv
      simp only [Finset.mem_coe, Finset.mem_inter, Nu, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨v, hv.2, rfl⟩, hv.1⟩)
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_filter, B', Finset.mem_image] at hx
      obtain ⟨⟨v, hvS, rfl⟩, hadj⟩ := hx
      exact ⟨v, Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, hvS⟩), rfl⟩
  let S_clean : Finset bg.B := S.filter (fun v => ¬ ∃ v' ∈ BadSub v, v' ∈ S)
  let B_clean : Finset (Fin n) := S_clean.image Subtype.val
  have hBc_sub_B' : B_clean ⊆ B' := Finset.image_subset_image (Finset.filter_subset _ _)
  have hBc_sub : B_clean ⊆ bg.B := hBc_sub_B'.trans hB'_sub
  let A_good : Finset (Fin n) := bg.A.filter (fun u => ((B'.filter (bg.H.Adj u)).card : ℝ) ≤ Δ₃)
  have hAg_sub : A_good ⊆ bg.A := Finset.filter_subset _ _
  -- Lower bound edges between A_good and B_clean by eTot S - Type1 S - Type2 S
  have he_clean : eTot S - Type1 S - Type2 S ≤ ∑ v ∈ B_clean, ((A_good.filter (bg.H.Adj v)).card : ℝ) := by
    have heTot_eq : eTot S = ∑ u ∈ bg.A, ((B'.filter (bg.H.Adj u)).card : ℝ) := by
      have h1 : eTot S = ∑ v ∈ B', (bg.degB v : ℝ) := by
        dsimp only [eTot]
        have hrew : ∑ v : bg.B, (bg.degB v.1 : ℝ) * (if v ∈ S then (1 : ℝ) else 0) =
            ∑ v ∈ S, (bg.degB v.1 : ℝ) := by
          have h0 : ∑ v : bg.B, (bg.degB v.1 : ℝ) * (if v ∈ S then (1 : ℝ) else 0) =
              ∑ v : bg.B, (if v ∈ S then (bg.degB v.1 : ℝ) else 0) :=
            Finset.sum_congr rfl (fun v _ => by split_ifs <;> ring)
          rw [h0, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        rw [hrew]
        refine Finset.sum_nbij (fun v : bg.B => v.1) (fun v hv => Finset.mem_image.mpr ⟨v, hv, rfl⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun x hx => by obtain ⟨v, hvS, rfl⟩ := Finset.mem_image.mp hx; exact ⟨v, hvS, rfl⟩)
          (fun _ _ => rfl)
      rw [h1]
      have hnat : ∑ v ∈ B', bg.degB v = ∑ u ∈ bg.A, (B'.filter (bg.H.Adj u)).card := by
        unfold BipSub.degB
        simp_rw [Finset.card_filter]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => by simp [bg.H.adj_comm]))
      exact_mod_cast hnat
    have hType1_eq : Type1 S = ∑ v ∈ B' \ B_clean, (bg.degB v : ℝ) := by
      dsimp only [Type1]
      have hflt : (Finset.univ : Finset bg.B).filter (fun v => v ∈ S ∧ ∃ v' ∈ BadSub v, v' ∈ S) = S \ S_clean := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, S_clean]
        by_cases h1 : v ∈ S <;> by_cases h2 : ∃ v' ∈ BadSub v, v' ∈ S <;> simp [h1, h2]
      have hrew : ∑ v : bg.B, (bg.degB v.1 : ℝ) * (if v ∈ S ∧ ∃ v' ∈ BadSub v, v' ∈ S then 1 else 0) =
          ∑ v ∈ S \ S_clean, (bg.degB v.1 : ℝ) := by
        rw [← hflt, Finset.sum_filter]
        exact Finset.sum_congr rfl (fun v _ => by split_ifs <;> ring)
      rw [hrew]
      refine Finset.sum_nbij (fun v : bg.B => v.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_ (fun _ _ => rfl)
      · intro v hv
        rw [Finset.mem_sdiff] at hv ⊢
        refine ⟨Finset.mem_image.mpr ⟨v, hv.1, rfl⟩, ?_⟩
        intro hmem; obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp hmem
        exact hv.2 (Subtype.ext heq ▸ hw)
      · intro x hx
        rw [Finset.mem_coe, Finset.mem_sdiff] at hx
        obtain ⟨v, hvS, rfl⟩ := Finset.mem_image.mp hx.1
        refine ⟨v, Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨hvS, fun hvc => hx.2 (Finset.mem_image.mpr ⟨v, hvc, rfl⟩)⟩), rfl⟩
    have hType2_eq : Type2 S = ∑ u ∈ bg.A \ A_good, ((B'.filter (bg.H.Adj u)).card : ℝ) := by
      dsimp only [Type2]
      have hflt : bg.A.filter (fun u => Δ₃ < ((Nu u ∩ S).card : ℝ)) = bg.A \ A_good := by
        ext u; simp only [Finset.mem_filter, Finset.mem_sdiff, A_good, hNu_inter u, not_and, not_le]
        tauto
      rw [← hflt, Finset.sum_filter]
      exact Finset.sum_congr rfl (fun u _ => by rw [hNu_inter u])
    -- Now e(A, B') ≤ e(A_good, B_clean) + e(A, B' \ B_clean) + e(A \ A_good, B')
    have hcount : ∑ u ∈ bg.A, ((B'.filter (bg.H.Adj u)).card : ℝ) ≤
        (∑ v ∈ B_clean, ((A_good.filter (bg.H.Adj v)).card : ℝ)) +
        (∑ v ∈ B' \ B_clean, (bg.degB v : ℝ)) +
        (∑ u ∈ bg.A \ A_good, ((B'.filter (bg.H.Adj u)).card : ℝ)) := by
      have hsplitA : ∑ u ∈ bg.A, ((B'.filter (bg.H.Adj u)).card : ℝ) =
          (∑ u ∈ A_good, ((B'.filter (bg.H.Adj u)).card : ℝ)) +
          (∑ u ∈ bg.A \ A_good, ((B'.filter (bg.H.Adj u)).card : ℝ)) := by
        rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hAg_sub]
      have hswap : ∑ u ∈ A_good, ((B'.filter (bg.H.Adj u)).card : ℝ) =
          ∑ v ∈ B', ((A_good.filter (bg.H.Adj v)).card : ℝ) := by
        have hnat : ∑ u ∈ A_good, (B'.filter (bg.H.Adj u)).card = ∑ v ∈ B', (A_good.filter (bg.H.Adj v)).card := by
          simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun u _ => by simp [bg.H.adj_comm]))
        exact_mod_cast hnat
      have hsplitB : ∑ v ∈ B', ((A_good.filter (bg.H.Adj v)).card : ℝ) =
          (∑ v ∈ B_clean, ((A_good.filter (bg.H.Adj v)).card : ℝ)) +
          (∑ v ∈ B' \ B_clean, ((A_good.filter (bg.H.Adj v)).card : ℝ)) := by
        rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hBc_sub_B']
      have hle_degB : ∑ v ∈ B' \ B_clean, ((A_good.filter (bg.H.Adj v)).card : ℝ) ≤
          ∑ v ∈ B' \ B_clean, (bg.degB v : ℝ) :=
        Finset.sum_le_sum (fun v _ => Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _ hAg_sub)))
      linarith
    rw [heTot_eq, hType1_eq, hType2_eq]; linarith
  -- Discard low-degree vertices in B_clean: B3 := {v ∈ B_clean | s₀ / (20 t) ≤ deg(v, A_good)}
  let B3 : Finset (Fin n) := B_clean.filter (fun v => s₀ / (20 * (t : ℝ)) ≤ ((A_good.filter (bg.H.Adj v)).card : ℝ))
  have hB3_sub_Bc : B3 ⊆ B_clean := Finset.filter_subset _ _
  have hB3_sub : B3 ⊆ bg.B := hB3_sub_Bc.trans hBc_sub
  let bg' := bg.restrict A_good B3 hAg_sub hB3_sub
  have he_bg' : (1 / 4 : ℝ) * pval * (bg.edgeCount : ℝ) ≤ (bg'.edgeCount : ℝ) := by
    have hbg'_eq : (bg'.edgeCount : ℝ) = ∑ v ∈ B3, ((A_good.filter (bg.H.Adj v)).card : ℝ) := by
      rw [bg'.edgeCount_eq_sum_B, Nat.cast_sum]
      exact Finset.sum_congr rfl (fun v hv => by
        dsimp only [bg']; rw [bg.restrict_degB hAg_sub hB3_sub hv])
    have hsplit : ∑ v ∈ B_clean, ((A_good.filter (bg.H.Adj v)).card : ℝ) =
        (∑ v ∈ B3, ((A_good.filter (bg.H.Adj v)).card : ℝ)) +
        (∑ v ∈ B_clean \ B3, ((A_good.filter (bg.H.Adj v)).card : ℝ)) := by
      rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hB3_sub_Bc]
    have hlow : ∑ v ∈ B_clean \ B3, ((A_good.filter (bg.H.Adj v)).card : ℝ) ≤
        (s₀ / (20 * (t : ℝ))) * (S.card : ℝ) := by
      have h1 : ∑ v ∈ B_clean \ B3, ((A_good.filter (bg.H.Adj v)).card : ℝ) ≤
          ∑ _v ∈ B_clean \ B3, (s₀ / (20 * (t : ℝ))) := by
        refine Finset.sum_le_sum (fun v hv => ?_)
        have hnot : ¬ (s₀ / (20 * (t : ℝ)) ≤ ((A_good.filter (bg.H.Adj v)).card : ℝ)) := by
          intro hge; exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hv).1, hge⟩)
        linarith
      have hcard_le : ((B_clean \ B3).card : ℝ) ≤ (S.card : ℝ) := by
        have hsub : B_clean \ B3 ⊆ B' := Finset.sdiff_subset.trans hBc_sub_B'
        have hB'card : B'.card = S.card := Finset.card_image_of_injective S Subtype.val_injective
        rw [← hB'card]; exact Nat.cast_le.mpr (Finset.card_le_card hsub)
      calc
        ∑ v ∈ B_clean \ B3, ((A_good.filter (bg.H.Adj v)).card : ℝ)
          ≤ ((B_clean \ B3).card : ℝ) * (s₀ / (20 * (t : ℝ))) := by
            simpa [Finset.sum_const, nsmul_eq_mul] using h1
        _ ≤ (S.card : ℝ) * (s₀ / (20 * (t : ℝ))) := by gcongr
        _ = (s₀ / (20 * (t : ℝ))) * (S.card : ℝ) := mul_comm _ _
    dsimp only [f] at hSf
    rw [hbg'_eq]; linarith
  have he'_posR : (0 : ℝ) < (bg'.edgeCount : ℝ) := by
    have heR : (0 : ℝ) < (bg.edgeCount : ℝ) := Nat.cast_pos.mpr he
    linarith [show (0 : ℝ) < (1 / 4 : ℝ) * pval * (bg.edgeCount : ℝ) by positivity]
  have he'_pos : 0 < bg'.edgeCount := by exact_mod_cast he'_posR
  refine ⟨bg', hAg_sub, hB3_sub, fun _ _ h => h.2, he'_pos, he_bg', ?_, ?_, ?_⟩
  · -- C_4-free property
    intro v1 hv1 v2 hv2 hne inst
    have hv1c : v1 ∈ B_clean := hB3_sub_Bc hv1
    have hv2c : v2 ∈ B_clean := hB3_sub_Bc hv2
    obtain ⟨w1, hw1c, rfl⟩ := Finset.mem_image.mp hv1c
    obtain ⟨w2, hw2c, rfl⟩ := Finset.mem_image.mp hv2c
    have hw1S : w1 ∈ S := (Finset.mem_filter.mp hw1c).1
    have hw2S : w2 ∈ S := (Finset.mem_filter.mp hw2c).1
    have hw1_clean : ¬ ∃ w' ∈ BadSub w1, w' ∈ S := (Finset.mem_filter.mp hw1c).2
    have hw_ne : w2 ≠ w1 := fun h => hne (congrArg Subtype.val h).symm
    have hlt2 : (bg.A.filter (fun u => bg.H.Adj u w1.1 ∧ bg.H.Adj u w2.1)).card < 2 := by
      by_contra hge; push Not at hge
      exact hw1_clean ⟨w2, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hw_ne, Finset.mem_univ _⟩, hge⟩, hw2S⟩
    have hsub : @Finset.filter _ (fun u => bg'.H.Adj u w1.1 ∧ bg'.H.Adj u w2.1) inst bg'.A ⊆
        bg.A.filter (fun u => bg.H.Adj u w1.1 ∧ bg.H.Adj u w2.1) := by
      intro u hu
      rw [Finset.mem_filter] at hu ⊢
      exact ⟨hAg_sub hu.1, hu.2.1.2, hu.2.2.2⟩
    have := Finset.card_le_card hsub
    omega
  · -- Max left degree ≤ 8 * pval * ΔA_ub
    intro u hu
    dsimp only [bg']
    rw [bg.restrict_degA hAg_sub hB3_sub hu]
    have h1 : ((B3.filter (bg.H.Adj u)).card : ℝ) ≤ ((B'.filter (bg.H.Adj u)).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _ (hB3_sub_Bc.trans hBc_sub_B')))
    exact h1.trans (Finset.mem_filter.mp hu).2
  · -- Right degrees in [16 r, 2 s₀)
    intro v hv
    dsimp only [bg']
    rw [bg.restrict_degB hAg_sub hB3_sub hv]
    have hlo : s₀ / (20 * (t : ℝ)) ≤ ((A_good.filter (bg.H.Adj v)).card : ℝ) := (Finset.mem_filter.mp hv).2
    have hhi : ((A_good.filter (bg.H.Adj v)).card : ℝ) ≤ (bg.degB v : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _ hAg_sub))
    exact ⟨hs0_ge_r.trans hlo, lt_of_le_of_lt hhi (hdegB_hi v (hB3_sub hv))⟩

open scoped Classical in
/-- Case B2, Step 2: trim every right vertex of a `C_4`-free bipartite subgraph to degree
    exactly `16 r`, then extract a bipartite core with left degrees in `[d₄ / 4, Δ₃]` and
    right degrees in `[8 r, 16 r]`. -/
private lemma janzer_trim_and_bip_core {n r : ℕ} {G : SimpleGraph (Fin n)} (bg : BipSub G)
    (he : 0 < bg.edgeCount) (hr : 1 ≤ r) {s₀ Δ₃ : ℝ} (hs0_pos : 0 < s₀)
    (hc4 : ∀ v₁ ∈ bg.B, ∀ v₂ ∈ bg.B, v₁ ≠ v₂ →
      ∀ (inst : DecidablePred (fun u => bg.H.Adj u v₁ ∧ bg.H.Adj u v₂)),
        (@Finset.filter _ (fun u => bg.H.Adj u v₁ ∧ bg.H.Adj u v₂) inst bg.A).card ≤ 1)
    (hdegA : ∀ u ∈ bg.A, (bg.degA u : ℝ) ≤ Δ₃)
    (hdegB_lo : ∀ v ∈ bg.B, 16 * (r : ℝ) ≤ (bg.degB v : ℝ))
    (hdegB_hi : ∀ v ∈ bg.B, (bg.degB v : ℝ) < 2 * s₀) :
    let d₄_lb : ℝ := (8 * (r : ℝ) / s₀) * ((bg.edgeCount : ℝ) / (bg.A.card : ℝ))
    ∃ bg' : BipSub G, bg'.A.Nonempty ∧ bg'.B.Nonempty ∧
      (∀ v₁ ∈ bg'.B, ∀ v₂ ∈ bg'.B, v₁ ≠ v₂ →
        ∀ (inst : DecidablePred (fun u => bg'.H.Adj u v₁ ∧ bg'.H.Adj u v₂)),
          (@Finset.filter _ (fun u => bg'.H.Adj u v₁ ∧ bg'.H.Adj u v₂) inst bg'.A).card ≤ 1) ∧
      (∀ u ∈ bg'.A, d₄_lb / 4 ≤ (bg'.degA u : ℝ) ∧ (bg'.degA u : ℝ) ≤ Δ₃) ∧
      (∀ v ∈ bg'.B, 8 * (r : ℝ) ≤ (bg'.degB v : ℝ) ∧ (bg'.degB v : ℝ) ≤ 16 * (r : ℝ)) := by
  dsimp only
  obtain ⟨hAne, hBne, _⟩ := bg.edgeCount_pos_iff he
  have hAR : (0 : ℝ) < (bg.A.card : ℝ) := Nat.cast_pos.mpr hAne.card_pos
  have heR : (0 : ℝ) < (bg.edgeCount : ℝ) := Nat.cast_pos.mpr he
  -- Trim every v ∈ bg.B to exactly 16 * r neighbors in bg.A
  have htrim_ex : ∀ v : Fin n, ∃ N : Finset (Fin n),
      N ⊆ bg.A.filter (bg.H.Adj v) ∧ (v ∈ bg.B → N.card = 16 * r) := by
    intro v
    by_cases hv : v ∈ bg.B
    · have hge : 16 * r ≤ (bg.A.filter (bg.H.Adj v)).card := by
        have := hdegB_lo v hv; exact_mod_cast this
      obtain ⟨N, hNsub, hNcard⟩ := Finset.exists_subset_card_eq hge
      exact ⟨N, hNsub, fun _ => hNcard⟩
    · exact ⟨∅, Finset.empty_subset _, fun h => False.elim (hv h)⟩
  choose Ntrim hNtrim_sub hNtrim_card using htrim_ex
  let bg5 : BipSub G :=
    { A := bg.A
      B := bg.B
      disj := bg.disj
      H :=
        { Adj := fun u v => (v ∈ bg.B ∧ u ∈ Ntrim v) ∨ (u ∈ bg.B ∧ v ∈ Ntrim u)
          symm := ⟨fun _ _ h => h.symm⟩
          loopless := ⟨fun u h => by
            rcases h with ⟨huB, huN⟩ | ⟨huB, huN⟩
            · exact Finset.disjoint_left.mp bg.disj (Finset.mem_filter.mp (hNtrim_sub u huN)).1 huB
            · exact Finset.disjoint_left.mp bg.disj (Finset.mem_filter.mp (hNtrim_sub u huN)).1 huB⟩ }
      le_G := fun u v h => by
        rcases h with ⟨_, huN⟩ | ⟨_, hvN⟩
        · exact bg.le_G (bg.H.adj_symm (Finset.mem_filter.mp (hNtrim_sub v huN)).2)
        · exact bg.le_G (Finset.mem_filter.mp (hNtrim_sub u hvN)).2
      bip := fun u v h => by
        rcases h with ⟨hvB, huN⟩ | ⟨huB, hvN⟩
        · exact Or.inl ⟨(Finset.mem_filter.mp (hNtrim_sub v huN)).1, hvB⟩
        · exact Or.inr ⟨huB, (Finset.mem_filter.mp (hNtrim_sub u hvN)).1⟩ }
  have hbg5_le : bg5.H ≤ bg.H := by
    intro u v h
    rcases h with ⟨_, huN⟩ | ⟨_, hvN⟩
    · exact bg.H.adj_symm (Finset.mem_filter.mp (hNtrim_sub v huN)).2
    · exact (Finset.mem_filter.mp (hNtrim_sub u hvN)).2
  have hflt5_card : ∀ (S : Finset (Fin n)) (x : Fin n) (inst1 inst2 : DecidablePred (bg5.H.Adj x)),
      (@Finset.filter _ (bg5.H.Adj x) inst1 S).card = (@Finset.filter _ (bg5.H.Adj x) inst2 S).card := by
    intro S x _ _; congr 1; ext w; simp only [Finset.mem_filter]
  have hbg5_degB : ∀ v ∈ bg.B, bg5.degB v = 16 * r := by
    intro v hv
    unfold BipSub.degB
    have hflt : bg5.A.filter (bg5.H.Adj v) = Ntrim v := by
      ext u
      simp only [Finset.mem_filter, bg5]
      constructor
      · rintro ⟨huA, ⟨huB, _⟩ | ⟨_, huN⟩⟩
        · exact False.elim (Finset.disjoint_left.mp bg.disj huA huB)
        · exact huN
      · intro huN
        exact ⟨(Finset.mem_filter.mp (hNtrim_sub v huN)).1, Or.inr ⟨hv, huN⟩⟩
    rw [hflt5_card bg5.A v _ _, hflt, hNtrim_card v hv]
  have hbg5_edges : bg5.edgeCount = 16 * r * bg.B.card := by
    rw [bg5.edgeCount_eq_sum_B]
    change ∑ v ∈ bg.B, bg5.degB v = 16 * r * bg.B.card
    rw [Finset.sum_congr rfl hbg5_degB, Finset.sum_const, smul_eq_mul, mul_comm]
  have hbg5_edges_ge : (8 * (r : ℝ) / s₀) * (bg.edgeCount : ℝ) ≤ (bg5.edgeCount : ℝ) := by
    have he_le : (bg.edgeCount : ℝ) ≤ 2 * s₀ * (bg.B.card : ℝ) := by
      calc
        (bg.edgeCount : ℝ) = ∑ v ∈ bg.B, (bg.degB v : ℝ) := by exact_mod_cast bg.edgeCount_eq_sum_B
        _ ≤ ∑ _v ∈ bg.B, (2 * s₀) := Finset.sum_le_sum (fun v hv => (hdegB_hi v hv).le)
        _ = 2 * s₀ * (bg.B.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hbg5_edges]; push_cast
    have hmul : (8 * (r : ℝ) / s₀) * (2 * s₀ * (bg.B.card : ℝ)) = 16 * (r : ℝ) * (bg.B.card : ℝ) := by
      field_simp [hs0_pos.ne']; ring
    have := mul_le_mul_of_nonneg_left he_le (show (0 : ℝ) ≤ 8 * (r : ℝ) / s₀ by positivity)
    linarith
  let d₄ : ℝ := (bg5.edgeCount : ℝ) / (bg.A.card : ℝ)
  have hd4_ge_lb : (8 * (r : ℝ) / s₀) * ((bg.edgeCount : ℝ) / (bg.A.card : ℝ)) ≤ d₄ := by
    dsimp only [d₄]
    calc
      (8 * (r : ℝ) / s₀) * ((bg.edgeCount : ℝ) / (bg.A.card : ℝ))
        = ((8 * (r : ℝ) / s₀) * (bg.edgeCount : ℝ)) / (bg.A.card : ℝ) := (mul_div_assoc _ _ _).symm
      _ ≤ (bg5.edgeCount : ℝ) / (bg.A.card : ℝ) := div_le_div_of_nonneg_right hbg5_edges_ge hAR.le
  -- Extract bipartite core maximizing ψ(X, Y) = e(X, Y) - (d₄ / 4) * |X| - 8 r * |Y|
  let eXY : Finset (Fin n) × Finset (Fin n) → ℝ := fun p =>
    ∑ u ∈ p.1, ((p.2.filter (bg5.H.Adj u)).card : ℝ)
  let ψ : Finset (Fin n) × Finset (Fin n) → ℝ := fun p =>
    eXY p - (d₄ / 4) * (p.1.card : ℝ) - 8 * (r : ℝ) * (p.2.card : ℝ)
  let dom : Finset (Finset (Fin n) × Finset (Fin n)) := bg.A.powerset ×ˢ bg.B.powerset
  have hdom_mem : (bg.A, bg.B) ∈ dom :=
    Finset.mem_product.mpr ⟨Finset.mem_powerset_self _, Finset.mem_powerset_self _⟩
  obtain ⟨⟨X, Y⟩, hXY_mem, hXY_max⟩ := Finset.exists_max_image dom ψ ⟨(bg.A, bg.B), hdom_mem⟩
  obtain ⟨hXA, hYB⟩ := Finset.mem_product.mp hXY_mem
  have hXA' : X ⊆ bg.A := Finset.mem_powerset.mp hXA
  have hYB' : Y ⊆ bg.B := Finset.mem_powerset.mp hYB
  have hψ_full : 0 < ψ (bg.A, bg.B) := by
    dsimp only [ψ, eXY]
    have heAB : ∑ u ∈ bg.A, ((bg.B.filter (bg5.H.Adj u)).card : ℝ) = (bg5.edgeCount : ℝ) := by
      unfold BipSub.edgeCount BipSub.degA
      rw [Nat.cast_sum]
      exact Finset.sum_congr rfl (fun u _ => by exact_mod_cast hflt5_card bg.B u _ _)
    have he5_pos : (0 : ℝ) < (bg5.edgeCount : ℝ) := by
      have : (0 : ℝ) < (8 * (r : ℝ) / s₀) * (bg.edgeCount : ℝ) := by positivity
      linarith
    have hd4A : (d₄ / 4) * (bg.A.card : ℝ) = (bg5.edgeCount : ℝ) / 4 := by
      dsimp only [d₄]; field_simp [hAR.ne']
    have h8rB : 8 * (r : ℝ) * (bg.B.card : ℝ) = (bg5.edgeCount : ℝ) / 2 := by
      rw [hbg5_edges]; push_cast; ring
    rw [heAB, hd4A, h8rB]; linarith
  have hψ_XY : 0 < ψ (X, Y) := lt_of_lt_of_le hψ_full (hXY_max (bg.A, bg.B) hdom_mem)
  have heXY_pos : 0 < eXY (X, Y) := by
    dsimp only [ψ] at hψ_XY
    have hd4_nn : 0 ≤ d₄ := by dsimp only [d₄]; positivity
    have h1 : 0 ≤ (d₄ / 4) * (X.card : ℝ) := by positivity
    have h2 : 0 ≤ 8 * (r : ℝ) * (Y.card : ℝ) := by positivity
    linarith
  let bg' := bg5.restrict X Y hXA' hYB'
  have hbg'_edges : (bg'.edgeCount : ℝ) = eXY (X, Y) := by
    dsimp only [eXY, bg']
    unfold BipSub.edgeCount
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl (fun u hu => by
      rw [bg5.restrict_degA hXA' hYB' hu]; exact_mod_cast hflt5_card Y u _ _)
  have he'_pos : 0 < bg'.edgeCount := by
    have : (0 : ℝ) < (bg'.edgeCount : ℝ) := by rw [hbg'_edges]; exact heXY_pos
    exact_mod_cast this
  obtain ⟨hXne, hYne, _⟩ := bg'.edgeCount_pos_iff he'_pos
  refine ⟨bg', hXne, hYne, ?_, ?_, ?_⟩
  · -- C_4-free inherited from bg
    intro v1 hv1 v2 hv2 hne inst
    have hsub : @Finset.filter _ (fun u => bg'.H.Adj u v1 ∧ bg'.H.Adj u v2) inst bg'.A ⊆
        bg.A.filter (fun u => bg.H.Adj u v1 ∧ bg.H.Adj u v2) := by
      intro u hu
      rw [Finset.mem_filter] at hu ⊢
      exact ⟨hXA' hu.1, hbg5_le hu.2.1.2, hbg5_le hu.2.2.2⟩
    exact (Finset.card_le_card hsub).trans (hc4 v1 (hYB' hv1) v2 (hYB' hv2) hne _)
  · -- Left degrees in [d₄_lb / 4, Δ₃]
    intro u hu
    have hle := hXY_max (X.erase u, Y)
      (Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr ((Finset.erase_subset u X).trans hXA'), hYB⟩)
    dsimp only [ψ, eXY] at hle
    have hsplit : ∑ x ∈ X, ((Y.filter (bg5.H.Adj x)).card : ℝ) =
        ((Y.filter (bg5.H.Adj u)).card : ℝ) + ∑ x ∈ X.erase u, ((Y.filter (bg5.H.Adj x)).card : ℝ) :=
      (Finset.add_sum_erase X (fun x => ((Y.filter (bg5.H.Adj x)).card : ℝ)) hu).symm
    have hcardX : (X.card : ℝ) = ((X.erase u).card : ℝ) + 1 := by
      exact_mod_cast (Finset.card_erase_add_one hu).symm
    have hdeg_eq : (bg'.degA u : ℝ) = ((Y.filter (bg5.H.Adj u)).card : ℝ) := by
      dsimp only [bg']; rw [bg5.restrict_degA hXA' hYB' hu]; exact_mod_cast hflt5_card Y u _ _
    rw [hsplit, hcardX] at hle
    refine ⟨by linarith, ?_⟩
    rw [hdeg_eq]
    have hsub : Y.filter (bg5.H.Adj u) ⊆ bg.B.filter (bg.H.Adj u) := fun v hv => by
      simp only [Finset.mem_filter] at hv ⊢; exact ⟨hYB' hv.1, hbg5_le hv.2⟩
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (hdegA u (hXA' hu))
  · -- Right degrees in [8 r, 16 r]
    intro v hv
    have hle := hXY_max (X, Y.erase v)
      (Finset.mem_product.mpr ⟨hXA, Finset.mem_powerset.mpr ((Finset.erase_subset v Y).trans hYB')⟩)
    dsimp only [ψ, eXY] at hle
    have hswap1 : ∑ x ∈ X, ((Y.filter (bg5.H.Adj x)).card : ℝ) =
        ∑ y ∈ Y, ((X.filter (bg5.H.Adj y)).card : ℝ) := by
      have hnat : ∑ x ∈ X, (Y.filter (bg5.H.Adj x)).card = ∑ y ∈ Y, (X.filter (bg5.H.Adj y)).card := by
        simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun x _ => by simp [bg5.H.adj_comm]))
      exact_mod_cast hnat
    have hswap2 : ∑ x ∈ X, (((Y.erase v).filter (bg5.H.Adj x)).card : ℝ) =
        ∑ y ∈ Y.erase v, ((X.filter (bg5.H.Adj y)).card : ℝ) := by
      have hnat : ∑ x ∈ X, ((Y.erase v).filter (bg5.H.Adj x)).card =
          ∑ y ∈ Y.erase v, (X.filter (bg5.H.Adj y)).card := by
        simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun x _ => by simp [bg5.H.adj_comm]))
      exact_mod_cast hnat
    have hsplit : ∑ y ∈ Y, ((X.filter (bg5.H.Adj y)).card : ℝ) =
        ((X.filter (bg5.H.Adj v)).card : ℝ) + ∑ y ∈ Y.erase v, ((X.filter (bg5.H.Adj y)).card : ℝ) :=
      (Finset.add_sum_erase Y (fun y => ((X.filter (bg5.H.Adj y)).card : ℝ)) hv).symm
    have hcardY : (Y.card : ℝ) = ((Y.erase v).card : ℝ) + 1 := by
      exact_mod_cast (Finset.card_erase_add_one hv).symm
    have hdeg_eq : (bg'.degB v : ℝ) = ((X.filter (bg5.H.Adj v)).card : ℝ) := by
      dsimp only [bg']; rw [bg5.restrict_degB hXA' hYB' hv]; exact_mod_cast hflt5_card X v _ _
    rw [hswap1, hswap2, hsplit, hcardY] at hle
    refine ⟨by linarith, ?_⟩
    rw [hdeg_eq]
    have hle5 : (X.filter (bg5.H.Adj v)).card ≤ bg5.degB v := by
      unfold BipSub.degB
      rw [hflt5_card bg5.A v _ _]
      exact Finset.card_le_card (Finset.filter_subset_filter _ hXA')
    have h16 : bg5.degB v = 16 * r := hbg5_degB v (hYB' hv)
    exact_mod_cast (hle5.trans h16.le)

open scoped Classical in
/-- Case B2, Step 3 (Non-uniform sampling on a `C_4`-free bipartite core):
    samples `u ∈ A` with probability `c_p * deg(u) / Δ₃` and keeps `v ∈ B` with probability
    `q(v) = Q / ∏_{u ∈ N(v)} p(u)` conditioned on `N(v) ⊆ A'`, yielding a `64`-balanced subgraph
    with at least `r + 1` vertices and `(r / 2) * |V|` edges. -/
private lemma janzer_c4_free_nonuniform_sample {n r : ℕ} {G : SimpleGraph (Fin n)} (bg : BipSub G)
    (hAne : bg.A.Nonempty) (_hBne : bg.B.Nonempty) (hr : 1 ≤ r)
    {d₄ Δ₃ : ℝ} (hd4_pos : 0 < d₄) (hΔ3_pos : 0 < Δ₃)
    (hc4 : ∀ v₁ ∈ bg.B, ∀ v₂ ∈ bg.B, v₁ ≠ v₂ →
      ∀ (inst : DecidablePred (fun u => bg.H.Adj u v₁ ∧ bg.H.Adj u v₂)),
        (@Finset.filter _ (fun u => bg.H.Adj u v₁ ∧ bg.H.Adj u v₂) inst bg.A).card ≤ 1)
    (hdegA_lo : ∀ u ∈ bg.A, d₄ / 4 ≤ (bg.degA u : ℝ))
    (hdegA_hi : ∀ u ∈ bg.A, (bg.degA u : ℝ) ≤ Δ₃)
    (hdegB_lo : ∀ v ∈ bg.B, 8 * (r : ℝ) ≤ (bg.degB v : ℝ))
    (hdegB_hi : ∀ v ∈ bg.B, (bg.degB v : ℝ) ≤ 16 * (r : ℝ))
    (hcp_le : 16 * (r : ℝ) * (4 : ℝ) ^ (16 * r) * Δ₃ ^ (16 * r - 1) ≤ d₄ ^ (16 * r)) :
    ∃ H : G.Subgraph, IsBalanced H.coe 64 ∧
      (r : ℝ) + 1 ≤ (H.verts.ncard : ℝ) ∧
      ((r : ℝ) / 2) * (H.verts.ncard : ℝ) ≤ (H.edgeSet.ncard : ℝ) := by
  have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have h16m1_pos : 0 < 16 * r - 1 := by omega
  have h16m1R : (0 : ℝ) < ((16 * r - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr h16m1_pos
  let ratio : ℝ := (16 * (r : ℝ) * (4 : ℝ) ^ (16 * r) * Δ₃ ^ (16 * r - 1)) / d₄ ^ (16 * r)
  have hratio_pos : 0 < ratio := by positivity
  have hratio_le1 : ratio ≤ 1 := (div_le_one (by positivity)).mpr hcp_le
  let c_p : ℝ := ratio ^ ((1 : ℝ) / ((16 * r - 1 : ℕ) : ℝ))
  have hcp_pos : 0 < c_p := Real.rpow_pos_of_pos hratio_pos _
  have hcp_le1 : c_p ≤ 1 := Real.rpow_le_one hratio_pos.le hratio_le1 (by positivity)
  have hcp_pow : c_p ^ (16 * r - 1) = ratio := by
    dsimp only [c_p]
    rw [← Real.rpow_natCast (ratio ^ _), ← Real.rpow_mul hratio_pos.le]
    have h1 : (1 : ℝ) / ((16 * r - 1 : ℕ) : ℝ) * ((16 * r - 1 : ℕ) : ℝ) = 1 :=
      div_mul_cancel₀ 1 h16m1R.ne'
    rw [h1, Real.rpow_one]
  let Q : ℝ := (c_p * d₄ / (4 * Δ₃)) ^ (16 * r)
  have hQ_eq : Q = 16 * (r : ℝ) * c_p / Δ₃ := by
    dsimp only [Q]
    have hsplit_c : c_p ^ (16 * r) = c_p * c_p ^ (16 * r - 1) := by
      have : 16 * r = (16 * r - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    have hsplit_Δ : Δ₃ ^ (16 * r) = Δ₃ * Δ₃ ^ (16 * r - 1) := by
      have : 16 * r = (16 * r - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    rw [div_pow, mul_pow, mul_pow, hsplit_c, hsplit_Δ, hcp_pow]
    dsimp only [ratio]
    have hΔ_pow_ne : Δ₃ ^ (16 * r - 1) ≠ 0 := pow_ne_zero _ hΔ3_pos.ne'
    have hd_pow_ne : d₄ ^ (16 * r) ≠ 0 := pow_ne_zero _ hd4_pos.ne'
    have h4_pow_ne : (4 : ℝ) ^ (16 * r) ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp [hΔ3_pos.ne', hΔ_pow_ne, hd_pow_ne, h4_pow_ne]
  have hbase_le1 : c_p * d₄ / (4 * Δ₃) ≤ 1 := by
    obtain ⟨u0, hu0⟩ := hAne
    have hd4_le_4Δ3 : d₄ / 4 ≤ Δ₃ := (hdegA_lo u0 hu0).trans (hdegA_hi u0 hu0)
    rw [div_le_one (by positivity)]
    nlinarith
  have hbase_pos : 0 < c_p * d₄ / (4 * Δ₃) := by positivity
  -- Product-Bernoulli space ι := bg.A ⊕ bg.B
  let pA : bg.A → ℝ := fun u => c_p * (bg.degA u.1 : ℝ) / Δ₃
  have hpA_lo : ∀ u : bg.A, c_p * d₄ / (4 * Δ₃) ≤ pA u := fun u => by
    dsimp only [pA]
    have h1 : c_p * (d₄ / 4) / Δ₃ ≤ c_p * (bg.degA u.1 : ℝ) / Δ₃ := by gcongr; exact hdegA_lo u.1 u.2
    have h2 : c_p * (d₄ / 4) / Δ₃ = c_p * d₄ / (4 * Δ₃) := by ring
    linarith
  have hpA_pos : ∀ u : bg.A, 0 < pA u := fun u => lt_of_lt_of_le hbase_pos (hpA_lo u)
  have hpA_le1 : ∀ u : bg.A, pA u ≤ 1 := fun u => by
    dsimp only [pA]
    rw [div_le_one hΔ3_pos]
    calc c_p * (bg.degA u.1 : ℝ) ≤ 1 * Δ₃ := mul_le_mul hcp_le1 (hdegA_hi u.1 u.2) (Nat.cast_nonneg _) (by norm_num)
      _ = Δ₃ := one_mul _
  let N_B : bg.B → Finset bg.A := fun v => Finset.univ.filter (fun u : bg.A => bg.H.Adj u.1 v.1)
  have hNB_card : ∀ v : bg.B, (N_B v).card = bg.degB v.1 := by
    intro v; unfold BipSub.degB
    refine Finset.card_nbij (fun u : bg.A => u.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
    · intro u hu
      simp only [Finset.mem_coe, N_B, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨u.2, bg.H.adj_symm hu⟩)
    · intro u hu
      simp only [Finset.mem_coe, Finset.mem_filter] at hu
      exact ⟨⟨u, hu.1⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, bg.H.adj_symm hu.2⟩), rfl⟩
  let p : (bg.A ⊕ bg.B) → ℝ := fun x =>
    match x with
    | Sum.inl u => pA u
    | Sum.inr v => Q / ∏ u ∈ N_B v, pA u
  have hprod_ge_Q : ∀ v : bg.B, Q ≤ ∏ u ∈ N_B v, pA u := by
    intro v
    have hdeg_le : (N_B v).card ≤ 16 * r := by
      rw [hNB_card v]; have := hdegB_hi v.1 v.2; exact_mod_cast this
    calc
      Q = (c_p * d₄ / (4 * Δ₃)) ^ (16 * r) := rfl
      _ ≤ (c_p * d₄ / (4 * Δ₃)) ^ (N_B v).card := pow_le_pow_of_le_one hbase_pos.le hbase_le1 hdeg_le
      _ = ∏ _u ∈ N_B v, (c_p * d₄ / (4 * Δ₃)) := (Finset.prod_const _).symm
      _ ≤ ∏ u ∈ N_B v, pA u := by gcongr with u _; exact hpA_lo u
  have hp0 : ∀ x : bg.A ⊕ bg.B, 0 ≤ p x := by
    rintro (u | v)
    · exact (hpA_pos u).le
    · dsimp only [p]
      exact div_nonneg (pow_nonneg hbase_pos.le _) (Finset.prod_nonneg (fun u _ => (hpA_pos u).le))
  have hp1 : ∀ x : bg.A ⊕ bg.B, p x ≤ 1 := by
    rintro (u | v)
    · exact hpA_le1 u
    · dsimp only [p]
      exact (div_le_one (Finset.prod_pos (fun u _ => hpA_pos u))).mpr (hprod_ge_Q v)
  -- For each v : bg.B, define T_v := {inr v} ∪ inl '' (N_B v)
  let Tv : bg.B → Finset (bg.A ⊕ bg.B) := fun v => insert (Sum.inr v) ((N_B v).image Sum.inl)
  have hprod_Tv : ∀ v : bg.B, ∏ x ∈ Tv v, p x = Q := by
    intro v
    have hnotin : Sum.inr v ∉ (N_B v).image Sum.inl := by simp
    dsimp only [Tv]
    rw [Finset.prod_insert hnotin, Finset.prod_image (fun _ _ _ _ h => Sum.inl.inj h)]
    have hprod_pos : 0 < ∏ u ∈ N_B v, pA u := Finset.prod_pos (fun u _ => hpA_pos u)
    dsimp only [p]
    exact div_mul_cancel₀ Q hprod_pos.ne'
  have hP_Tv : ∀ v : bg.B, ∑ S : Finset (bg.A ⊕ bg.B), prodWeight p S * (if Tv v ⊆ S then (1 : ℝ) else 0) = Q := by
    intro v
    rw [sum_prodWeight_ite_subset p (Tv v), hprod_Tv v]
  -- For each u : bg.A, define N_A u and Y u S := ∑ v ∈ N_A u, 1_{Tv v ⊆ S}
  let N_A : bg.A → Finset bg.B := fun u => Finset.univ.filter (fun v : bg.B => bg.H.Adj u.1 v.1)
  have hNA_card : ∀ u : bg.A, (N_A u).card = bg.degA u.1 := by
    intro u; unfold BipSub.degA
    refine Finset.card_nbij (fun v : bg.B => v.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
    · intro v hv
      simp only [Finset.mem_coe, N_A, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨v.2, hv⟩)
    · intro v hv
      simp only [Finset.mem_coe, Finset.mem_filter] at hv
      exact ⟨⟨v, hv.1⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv.2⟩), rfl⟩
  let Y : bg.A → Finset (bg.A ⊕ bg.B) → ℝ := fun u S =>
    ∑ v ∈ N_A u, (if Tv v ⊆ S then (1 : ℝ) else 0)
  have hE_Y : ∀ u : bg.A, ∑ S : Finset (bg.A ⊕ bg.B), prodWeight p S * Y u S = 16 * (r : ℝ) * pA u := by
    intro u
    dsimp only [Y]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [hP_Tv]
    rw [Finset.sum_const, nsmul_eq_mul, hNA_card u, hQ_eq]
    dsimp only [pA]; ring
  -- Second moment of Y u using C_4-freeness: T_{v1} ∩ T_{v2} = {inl u} for distinct v1, v2 ∈ N_A u
  have hE_Ysq : ∀ u : bg.A, ∑ S : Finset (bg.A ⊕ bg.B), prodWeight p S * (Y u S) ^ 2 ≤
      272 * (r : ℝ) ^ 2 * pA u := by
    intro u
    have hsq : ∀ S : Finset (bg.A ⊕ bg.B), (Y u S) ^ 2 =
        ∑ v1 ∈ N_A u, ∑ v2 ∈ N_A u, (if Tv v1 ∪ Tv v2 ⊆ S then (1 : ℝ) else 0) := by
      intro S
      dsimp only [Y]
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun v1 _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun v2 _ => ?_)
      by_cases h1 : Tv v1 ⊆ S <;> by_cases h2 : Tv v2 ⊆ S <;> simp [Finset.union_subset_iff, h1, h2]
    simp_rw [hsq, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ v1 ∈ N_A u, ∑ S : Finset (bg.A ⊕ bg.B), ∑ v2 ∈ N_A u,
          prodWeight p S * (if Tv v1 ∪ Tv v2 ⊆ S then (1 : ℝ) else 0) =
        ∑ v2 ∈ N_A u, ∏ x ∈ Tv v1 ∪ Tv v2, p x := by
      intro v1 _
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun v2 _ => sum_prodWeight_ite_subset p (Tv v1 ∪ Tv v2))
    rw [Finset.sum_congr rfl hinner]
    have hpair_prod : ∀ v1 ∈ N_A u, ∀ v2 ∈ N_A u, v1 ≠ v2 →
        ∏ x ∈ Tv v1 ∪ Tv v2, p x = Q * Q / pA u := by
      intro v1 hv1 v2 hv2 hne
      have hinter : Tv v1 ∩ Tv v2 = {Sum.inl u} := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_singleton, Tv, Finset.mem_insert, Finset.mem_image]
        constructor
        · rintro ⟨rfl | ⟨w1, hw1, rfl⟩, h2⟩
          · rcases h2 with heq | ⟨_, _, hcontra⟩
            · exact False.elim (hne (Sum.inr.inj heq))
            · exact False.elim (Sum.inl_ne_inr hcontra)
          · rcases h2 with hcontra | ⟨w2, hw2, heq⟩
            · exact False.elim (Sum.inl_ne_inr hcontra)
            · have hw_eq : w2 = w1 := Sum.inl.inj heq
              subst hw_eq
              have hle1 : (bg.A.filter (fun w => bg.H.Adj w v1.1 ∧ bg.H.Adj w v2.1)).card ≤ 1 :=
                hc4 v1.1 v1.2 v2.1 v2.2 (fun h => hne (Subtype.ext h)) _
              have hu_mem : u.1 ∈ bg.A.filter (fun w => bg.H.Adj w v1.1 ∧ bg.H.Adj w v2.1) :=
                Finset.mem_filter.mpr ⟨u.2, (Finset.mem_filter.mp hv1).2, (Finset.mem_filter.mp hv2).2⟩
              have hw_mem : w2.1 ∈ bg.A.filter (fun w => bg.H.Adj w v1.1 ∧ bg.H.Adj w v2.1) :=
                Finset.mem_filter.mpr ⟨w2.2, (Finset.mem_filter.mp hw1).2, (Finset.mem_filter.mp hw2).2⟩
              have hval_eq : w2.1 = u.1 := by
                by_contra hw_ne
                have h2card : 2 ≤ (bg.A.filter (fun w => bg.H.Adj w v1.1 ∧ bg.H.Adj w v2.1)).card :=
                  Finset.one_lt_card.mpr ⟨w2.1, hw_mem, u.1, hu_mem, hw_ne⟩
                omega
              exact congrArg Sum.inl (Subtype.ext hval_eq)
        · rintro rfl
          exact ⟨Or.inr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv1).2⟩, rfl⟩,
            Or.inr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv2).2⟩, rfl⟩⟩
      have hmul := Finset.prod_union_inter (s₁ := Tv v1) (s₂ := Tv v2) (f := p)
      rw [hinter, Finset.prod_singleton, hprod_Tv v1, hprod_Tv v2] at hmul
      exact (eq_div_iff (hpA_pos u).ne').mpr hmul
    have hsplit : ∑ v1 ∈ N_A u, ∑ v2 ∈ N_A u, ∏ x ∈ Tv v1 ∪ Tv v2, p x ≤
        ∑ v1 ∈ N_A u, (Q + ∑ _v2 ∈ N_A u, (Q * Q / pA u)) := by
      refine Finset.sum_le_sum (fun v1 hv1 => ?_)
      rw [← Finset.add_sum_erase _ _ hv1]
      have hdiag : ∏ x ∈ Tv v1 ∪ Tv v1, p x = Q := by rw [Finset.union_idempotent, hprod_Tv v1]
      rw [hdiag]
      have hoff : ∑ v2 ∈ (N_A u).erase v1, ∏ x ∈ Tv v1 ∪ Tv v2, p x ≤
          ∑ _v2 ∈ N_A u, (Q * Q / pA u) := by
        calc
          ∑ v2 ∈ (N_A u).erase v1, ∏ x ∈ Tv v1 ∪ Tv v2, p x
            = ∑ _v2 ∈ (N_A u).erase v1, (Q * Q / pA u) :=
              Finset.sum_congr rfl (fun v2 hv2 =>
                hpair_prod v1 hv1 v2 (Finset.mem_of_mem_erase hv2) (Finset.ne_of_mem_erase hv2).symm)
          _ ≤ ∑ _v2 ∈ N_A u, (Q * Q / pA u) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => by positivity)
      linarith
    have hcalc : ∑ v1 ∈ N_A u, (Q + ∑ _v2 ∈ N_A u, (Q * Q / pA u)) =
        16 * (r : ℝ) * pA u + 256 * (r : ℝ) ^ 2 * pA u := by
      rw [Finset.sum_add_distrib]
      have h1 : ∑ _v1 ∈ N_A u, Q = 16 * (r : ℝ) * pA u := by
        rw [Finset.sum_const, nsmul_eq_mul, hNA_card u, hQ_eq]; dsimp only [pA]; ring
      have h2 : ∑ _v1 ∈ N_A u, ∑ _v2 ∈ N_A u, (Q * Q / pA u) = 256 * (r : ℝ) ^ 2 * pA u := by
        simp_rw [Finset.sum_const, nsmul_eq_mul, hNA_card u]
        have hdegQ : (bg.degA u.1 : ℝ) * Q = 16 * (r : ℝ) * pA u := by
          rw [hQ_eq]; dsimp only [pA]; ring
        have hrew : (bg.degA u.1 : ℝ) * ((bg.degA u.1 : ℝ) * (Q * Q / pA u)) =
            ((bg.degA u.1 : ℝ) * Q) * ((bg.degA u.1 : ℝ) * Q) / pA u := by ring
        rw [hrew, hdegQ]
        field_simp [(hpA_pos u).ne']; ring
      rw [h1, h2]
    have h16_le : 16 * (r : ℝ) * pA u ≤ 16 * (r : ℝ) ^ 2 * pA u := by
      have : (r : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
      have hpa : 0 ≤ pA u := (hpA_pos u).le
      nlinarith
    linarith [hsplit.trans_eq hcalc]
  -- Combine into score f(S) := 2 * e(H0) - 4 r * (|A' S| + |B' S|)
  let M : ℝ := 64 * (r : ℝ)
  have hM_pos : 0 < M := by positivity
  let f : Finset (bg.A ⊕ bg.B) → ℝ := fun S =>
    2 * (∑ u : bg.A, (if Y u S ≤ M then Y u S else 0)) -
      4 * (r : ℝ) * ((∑ u : bg.A, (if Sum.inl u ∈ S then (1 : ℝ) else 0)) +
        (∑ v : bg.B, (if Tv v ⊆ S then (1 : ℝ) else 0)))
  let EA : ℝ := ∑ u : bg.A, pA u
  have hEA_pos : 0 < EA := by
    obtain ⟨u0, hu0⟩ := hAne
    exact lt_of_lt_of_le (hpA_pos ⟨u0, hu0⟩)
      (Finset.single_le_sum (f := pA) (fun u _ => (hpA_pos u).le) (Finset.mem_univ (⟨u0, hu0⟩ : bg.A)))
  have hE_good : (47 / 4 : ℝ) * (r : ℝ) * EA ≤
      ∑ S : Finset (bg.A ⊕ bg.B), prodWeight p S * (∑ u : bg.A, (if Y u S ≤ M then Y u S else 0)) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ u : bg.A, (47 / 4 : ℝ) * (r : ℝ) * pA u ≤
        ∑ S : Finset (bg.A ⊕ bg.B), prodWeight p S * (if Y u S ≤ M then Y u S else 0) := by
      intro u
      have hsplit : ∀ S : Finset (bg.A ⊕ bg.B),
          (if Y u S ≤ M then Y u S else 0) = Y u S - (if M < Y u S then Y u S else 0) := by
        intro S; by_cases h : Y u S ≤ M <;> simp [h, not_lt.mpr, not_le.mp]
      simp_rw [hsplit, mul_sub, Finset.sum_sub_distrib]
      have htrunc := sum_prodWeight_trunc_le (p := p) hp0 hp1 hM_pos
        (X := Y u) (fun S => Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num))
      have hbd : (272 * (r : ℝ) ^ 2 * pA u) / M = (17 / 4 : ℝ) * (r : ℝ) * pA u := by
        dsimp only [M]; field_simp [(show (0 : ℝ) < (r : ℝ) by linarith).ne']; ring
      have htrunc_le : ∑ S : Finset (bg.A ⊕ bg.B), prodWeight p S * (if M < Y u S then Y u S else 0) ≤
          (17 / 4 : ℝ) * (r : ℝ) * pA u :=
        htrunc.trans ((div_le_div_of_nonneg_right (hE_Ysq u) hM_pos.le).trans hbd.le)
      linarith [hE_Y u]
    calc
      (47 / 4 : ℝ) * (r : ℝ) * EA = ∑ u : bg.A, (47 / 4 : ℝ) * (r : ℝ) * pA u := by
        dsimp only [EA]; rw [Finset.mul_sum]
      _ ≤ ∑ u : bg.A, ∑ S : Finset (bg.A ⊕ bg.B), prodWeight p S * (if Y u S ≤ M then Y u S else 0) :=
        Finset.sum_le_sum (fun u _ => hterm u)
  have hE_B_le : ∑ S : Finset (bg.A ⊕ bg.B), prodWeight p S *
        (∑ v : bg.B, (if Tv v ⊆ S then (1 : ℝ) else 0)) ≤ 2 * EA := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [hP_Tv]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    have h8r : 8 * (r : ℝ) * (bg.B.card : ℝ) ≤ (bg.edgeCount : ℝ) := by
      calc
        8 * (r : ℝ) * (bg.B.card : ℝ) = ∑ _v ∈ bg.B, (8 * (r : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ v ∈ bg.B, (bg.degB v : ℝ) := Finset.sum_le_sum hdegB_lo
        _ = (bg.edgeCount : ℝ) := by exact_mod_cast bg.edgeCount_eq_sum_B.symm
    have heQ : (bg.edgeCount : ℝ) * Q = 16 * (r : ℝ) * EA := by
      have h1 : (bg.edgeCount : ℝ) = ∑ u : bg.A, (bg.degA u.1 : ℝ) := by
        rw [Finset.sum_coe_sort bg.A (fun u => (bg.degA u : ℝ))]; exact_mod_cast rfl
      rw [h1, Finset.sum_mul, hQ_eq]
      dsimp only [EA]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun u _ => by dsimp only [pA]; ring)
    have hmul : 8 * (r : ℝ) * ((bg.B.card : ℝ) * Q) ≤ 16 * (r : ℝ) * EA := by
      rw [← mul_assoc, ← heQ]
      exact mul_le_mul_of_nonneg_right h8r (pow_nonneg hbase_pos.le _)
    have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
    nlinarith
  have hE_A_eq : ∑ S : Finset (bg.A ⊕ bg.B), prodWeight p S *
        (∑ u : bg.A, (if Sum.inl u ∈ S then (1 : ℝ) else 0)) = EA := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun u _ => sum_prodWeight_mem p (Sum.inl u))
  have hE_f : 0 < ∑ S : Finset (bg.A ⊕ bg.B), prodWeight p S * f S := by
    have hdecomp : ∑ S : Finset (bg.A ⊕ bg.B), prodWeight p S * f S =
        2 * (∑ S : Finset (bg.A ⊕ bg.B), prodWeight p S * (∑ u : bg.A, (if Y u S ≤ M then Y u S else 0))) -
        4 * (r : ℝ) * ((∑ S : Finset (bg.A ⊕ bg.B), prodWeight p S * (∑ u : bg.A, (if Sum.inl u ∈ S then (1 : ℝ) else 0))) +
          (∑ S : Finset (bg.A ⊕ bg.B), prodWeight p S * (∑ v : bg.B, (if Tv v ⊆ S then (1 : ℝ) else 0)))) := by
      dsimp only [f]
      simp_rw [mul_sub, Finset.sum_sub_distrib, mul_add, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun S _ => by ring)
      · rw [Finset.mul_sum, Finset.mul_sum]
        congr 1
        · exact Finset.sum_congr rfl (fun S _ => by ring)
        · exact Finset.sum_congr rfl (fun S _ => by ring)
    rw [hdecomp, hE_A_eq]
    have hpos : 0 < (23 / 2 : ℝ) * (r : ℝ) * EA := by positivity
    nlinarith
  obtain ⟨S, hSf⟩ := exists_of_sum_prodWeight_gt (p := p) hp0 hp1 hE_f
  -- Extract deterministic subgraph H0 = bg.restrict A_good B'
  let A_sel : Finset (Fin n) := (Finset.univ.filter (fun u : bg.A => Sum.inl u ∈ S)).image Subtype.val
  let B_sel : Finset (Fin n) := (Finset.univ.filter (fun v : bg.B => Tv v ⊆ S)).image Subtype.val
  have hAsel_sub : A_sel ⊆ bg.A := fun x hx => by obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx; exact u.2
  have hBsel_sub : B_sel ⊆ bg.B := fun x hx => by obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx; exact v.2
  have hY_eq_deg : ∀ u : bg.A, Y u S = ((B_sel.filter (bg.H.Adj u.1)).card : ℝ) := by
    intro u
    dsimp only [Y]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    refine Finset.card_nbij (fun v : bg.B => v.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
    · intro v hv
      simp only [Finset.mem_coe, Finset.mem_filter, N_A, Finset.mem_univ, true_and] at hv
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv.2⟩, rfl⟩, hv.1⟩)
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_filter, B_sel, Finset.mem_image, Finset.mem_univ, true_and] at hx
      obtain ⟨⟨v, hvT, rfl⟩, hadj⟩ := hx
      exact ⟨v, Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, hvT⟩), rfl⟩
  have hY_zero_of_notin : ∀ u : bg.A, Sum.inl u ∉ S → Y u S = 0 := by
    intro u hnotin
    dsimp only [Y]
    refine Finset.sum_eq_zero (fun v hv => ?_)
    have hnot : ¬ (Tv v ⊆ S) := fun hsub =>
      hnotin (hsub (Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩, rfl⟩)))
    simp [hnot]
  let A_good : Finset (Fin n) := A_sel.filter (fun u => ((B_sel.filter (bg.H.Adj u)).card : ℝ) ≤ M)
  have hAg_sub_Asel : A_good ⊆ A_sel := Finset.filter_subset _ _
  have hAg_sub : A_good ⊆ bg.A := hAg_sub_Asel.trans hAsel_sub
  let bg' := bg.restrict A_good B_sel hAg_sub hBsel_sub
  have he_eq : (bg'.edgeCount : ℝ) = ∑ u : bg.A, (if Y u S ≤ M then Y u S else 0) := by
    unfold BipSub.edgeCount
    rw [Nat.cast_sum]
    change ∑ u ∈ A_good, (bg'.degA u : ℝ) = _
    have h1 : ∑ u ∈ A_good, (bg'.degA u : ℝ) = ∑ u ∈ A_good, ((B_sel.filter (bg.H.Adj u)).card : ℝ) :=
      Finset.sum_congr rfl (fun u hu => by dsimp only [bg']; rw [bg.restrict_degA hAg_sub hBsel_sub hu])
    rw [h1]
    have h2 : ∑ u ∈ A_good, ((B_sel.filter (bg.H.Adj u)).card : ℝ) =
        ∑ u : bg.A, (if Sum.inl u ∈ S ∧ Y u S ≤ M then Y u S else 0) := by
      have hflt : Finset.image Subtype.val ((Finset.univ : Finset bg.A).filter (fun u => Sum.inl u ∈ S ∧ Y u S ≤ M)) =
          A_good := by
        ext x
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, A_good, A_sel]
        constructor
        · rintro ⟨u, ⟨huS, huM⟩, rfl⟩
          rw [hY_eq_deg u] at huM
          exact ⟨⟨u, huS, rfl⟩, huM⟩
        · rintro ⟨⟨u, huS, rfl⟩, huM⟩
          exact ⟨u, ⟨huS, by rwa [hY_eq_deg u]⟩, rfl⟩
      rw [← hflt, Finset.sum_image (fun _ _ _ _ h => Subtype.ext h), Finset.sum_filter]
      exact Finset.sum_congr rfl (fun u _ => by rw [hY_eq_deg u])
    rw [h2]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    by_cases huS : Sum.inl u ∈ S
    · simp [huS]
    · simp [huS, hY_zero_of_notin u huS]
  have hcard_Asel : (A_sel.card : ℝ) = ∑ u : bg.A, (if Sum.inl u ∈ S then (1 : ℝ) else 0) := by
    rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl (fun u _ => by split_ifs <;> simp)
  have hcard_Bsel : (B_sel.card : ℝ) = ∑ v : bg.B, (if Tv v ⊆ S then (1 : ℝ) else 0) := by
    rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl (fun v _ => by split_ifs <;> simp)
  have hunion_card : ((A_good ∪ B_sel).card : ℝ) ≤ (A_sel.card : ℝ) + (B_sel.card : ℝ) := by
    have hdisj' : Disjoint A_good B_sel := bg'.disj
    rw [Finset.card_union_of_disjoint hdisj', Nat.cast_add]
    have : (A_good.card : ℝ) ≤ (A_sel.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hAg_sub_Asel)
    linarith
  have havg_strict : (4 * (r : ℝ)) * ((A_good ∪ B_sel).card : ℝ) < 2 * (bg'.edgeCount : ℝ) := by
    dsimp only [f] at hSf
    rw [← he_eq, ← hcard_Asel, ← hcard_Bsel] at hSf
    nlinarith
  have hne_union : (A_good ∪ B_sel).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hA0 : A_good = ∅ := Finset.subset_empty.mp (hemp ▸ Finset.subset_union_left)
    have he0 : bg'.edgeCount = 0 := by change ∑ u ∈ A_good, bg'.degA u = 0; rw [hA0]; simp
    simp [hemp, he0] at havg_strict
  have havg : (4 * (r : ℝ)) * ((A_good ∪ B_sel).card : ℝ) ≤
      ∑ v ∈ A_good ∪ B_sel, (((A_good ∪ B_sel).filter (bg'.H.Adj v)).card : ℝ) := by
    have hsum : (∑ v ∈ A_good ∪ B_sel, (((A_good ∪ B_sel).filter (bg'.H.Adj v)).card : ℝ)) =
        2 * (bg'.edgeCount : ℝ) := by exact_mod_cast bg'.sum_deg_union
    linarith
  have hmax : ∀ v ∈ A_good ∪ B_sel, (((A_good ∪ B_sel).filter (bg'.H.Adj v)).card : ℝ) ≤ 16 * (4 * (r : ℝ)) := by
    intro v hv
    have h64 : 16 * (4 * (r : ℝ)) = M := by dsimp only [M]; ring
    rw [h64]
    rcases Finset.mem_union.mp hv with hvA | hvB
    · have hflt := bg'.filter_union_of_mem_A hvA
      change (A_good ∪ B_sel).filter (bg'.H.Adj v) = B_sel.filter (bg'.H.Adj v) at hflt
      rw [hflt]
      have hdeg : (B_sel.filter (bg'.H.Adj v)).card = (B_sel.filter (bg.H.Adj v)).card :=
        bg.restrict_degA hAg_sub hBsel_sub hvA
      rw [hdeg]; exact (Finset.mem_filter.mp hvA).2
    · have hflt := bg'.filter_union_of_mem_B hvB
      change (A_good ∪ B_sel).filter (bg'.H.Adj v) = A_good.filter (bg'.H.Adj v) at hflt
      rw [hflt]
      have hdeg : (A_good.filter (bg'.H.Adj v)).card = (A_good.filter (bg.H.Adj v)).card :=
        bg.restrict_degB hAg_sub hBsel_sub hvB
      rw [hdeg]
      have h1 : ((A_good.filter (bg.H.Adj v)).card : ℝ) ≤ (bg.degB v : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _ hAg_sub))
      have h2 : (bg.degB v : ℝ) ≤ 16 * (r : ℝ) := hdegB_hi v (hBsel_sub hvB)
      dsimp only [M]; linarith
  obtain ⟨H, hbal, hverts, hedges⟩ :=
    exists_balanced_of_avgDeg_maxDeg bg'.H bg'.le_G (A_good ∪ B_sel) (d := 4 * (r : ℝ)) (K := 16)
      (by positivity) (by norm_num) hne_union havg hmax
  refine ⟨H, ?_, ?_, ?_⟩
  · have : (4 : ℝ) * 16 = 64 := by norm_num
    rwa [this] at hbal
  · linarith
  · linarith

/-- Pure real-algebra threshold `c_p ≤ 1` for Case B2 non-uniform sampling. -/
private lemma janzer_case_B2_cp_bound {t r K qB : ℕ} {L s₀ dA d₄ : ℝ}
    (ht : 100 ≤ t) (hr : 10000 ≤ r) (hK_pos : 0 < K) (hqB1 : 1 ≤ qB)
    (hL_ge_10e12 : (10 ^ 12 : ℝ) ≤ L)
    (hLL_ge32 : (32 : ℝ) ≤ Real.log L)
    (hLL_t2 : (10 ^ 8 : ℝ) * (t : ℝ) ^ 2 ≤ Real.log L)
    (h8K_le : 8 * (K : ℝ) ≤ √L)
    (hr_le_sqL : (r : ℝ) ≤ √L)
    (hqB_le_12LL : (qB : ℝ) ≤ 12 * Real.log L)
    (hs0_pos : 0 < s₀) (hs0_hi : s₀ ≤ L ^ 7)
    (hdA_ge1 : (1 : ℝ) ≤ dA)
    (hlog_dA_gt : 2000 * (t : ℝ) * (r : ℝ) * Real.log L < Real.log dA)
    (hd4_ge : (1 / (64 * s₀ ^ 2 * (2 * (t : ℝ) *
        ((8 * (K : ℝ) * dA) ^ (1 + 1 / (256 * (t : ℝ) * (r : ℝ)))) ^ (1 - 1 / (t : ℝ))))) *
        (r : ℝ) * dA / (5 * (t : ℝ) * (qB : ℝ) * s₀) ≤ d₄) :
    16 * (r : ℝ) * (4 : ℝ) ^ (16 * r) *
      (8 * (1 / (64 * s₀ ^ 2 * (2 * (t : ℝ) *
        ((8 * (K : ℝ) * dA) ^ (1 + 1 / (256 * (t : ℝ) * (r : ℝ)))) ^ (1 - 1 / (t : ℝ))))) *
        (8 * (K : ℝ) * dA) ^ (1 + 1 / (256 * (t : ℝ) * (r : ℝ)))) ^ (16 * r - 1) ≤
      d₄ ^ (16 * r) := by
  set LL : ℝ := Real.log L
  set ε : ℝ := 1 / (256 * (t : ℝ) * (r : ℝ))
  set ΔA_ub : ℝ := (8 * (K : ℝ) * dA) ^ (1 + ε)
  set M_codeg : ℝ := 2 * (t : ℝ) * ΔA_ub ^ (1 - 1 / (t : ℝ))
  set pval : ℝ := 1 / (64 * s₀ ^ 2 * M_codeg)
  set Δ₃ : ℝ := 8 * pval * ΔA_ub
  have htR : (100 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hrR : (10000 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hK1R : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_pos
  have hqB_pos : (0 : ℝ) < (qB : ℝ) := by positivity
  have hL_pos : 0 < L := by linarith only [hL_ge_10e12]
  have hLL_le_L : LL ≤ L := by have := Real.log_le_sub_one_of_pos hL_pos; linarith only [this]
  have hdA_pos : 0 < dA := by linarith only [hdA_ge1]
  have hε_pos : 0 < ε := by positivity
  have hε_le1 : ε ≤ 1 := by
    dsimp only [ε]; rw [div_le_one (by positivity)]; nlinarith only [htR, hrR]
  have hΔA_pos : 0 < ΔA_ub := by positivity
  have hM_pos : 0 < M_codeg := by positivity
  have hp_pos : 0 < pval := by positivity
  have hΔ3_pos : 0 < Δ₃ := by positivity
  have hd4_pos : 0 < d₄ := lt_of_lt_of_le (by positivity) hd4_ge
  have hlog_ratio : Real.log (Δ₃ / d₄) ≤ 10 * LL + ε * Real.log dA := by
    have hratio_le : Δ₃ / d₄ ≤ L ^ 10 * dA ^ ε := by
      have h1 : Δ₃ / d₄ ≤ (8 * pval * ΔA_ub) / (pval * (r : ℝ) * dA / (5 * (t : ℝ) * (qB : ℝ) * s₀)) :=
        div_le_div_of_nonneg_left hΔ3_pos.le (by positivity) hd4_ge
      have h2 : (8 * pval * ΔA_ub) / (pval * (r : ℝ) * dA / (5 * (t : ℝ) * (qB : ℝ) * s₀)) =
          (40 * (t : ℝ) * (qB : ℝ) * s₀ / (r : ℝ)) * (ΔA_ub / dA) := by
        rw [div_div_eq_mul_div, div_mul_div_comm,
          div_eq_div_iff (by positivity) (by positivity)]
        ring
      have hΔ_div : ΔA_ub / dA ≤ L * dA ^ ε := by
        dsimp only [ΔA_ub]
        rw [Real.mul_rpow (by positivity) hdA_pos.le]
        have h8K_pow : (8 * (K : ℝ)) ^ (1 + ε) ≤ L := by
          have hK1 : (1 : ℝ) ≤ 8 * (K : ℝ) := by linarith only [hK1R]
          calc (8 * (K : ℝ)) ^ (1 + ε) ≤ (8 * (K : ℝ)) ^ (2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hK1 (by linarith only [hε_le1])
            _ ≤ (√L) ^ (2 : ℝ) := Real.rpow_le_rpow (by linarith only [hK1]) h8K_le (by norm_num)
            _ = L := by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.sq_sqrt hL_pos.le]
        have hdA_div : dA ^ (1 + ε) / dA = dA ^ ε := by
          rw [Real.rpow_add hdA_pos, Real.rpow_one, mul_div_cancel_left₀ _ hdA_pos.ne']
        rw [mul_div_assoc, hdA_div]; gcongr
      have hcoef : 40 * (t : ℝ) * (qB : ℝ) * s₀ / (r : ℝ) ≤ L ^ 9 := by
        have h1' : 40 * (t : ℝ) * (qB : ℝ) * s₀ / (r : ℝ) ≤ 40 * (t : ℝ) * (qB : ℝ) * s₀ :=
          div_le_self (by positivity) (by linarith only [hrR])
        have h2' : 40 * (t : ℝ) * (qB : ℝ) ≤ L ^ 2 := by
          have h480 : 480 * (t : ℝ) ≤ L := by nlinarith only [htR, hLL_t2, hLL_le_L]
          have hmul : 480 * (t : ℝ) * LL ≤ L * L := mul_le_mul h480 hLL_le_L (by linarith only [hLL_ge32]) hL_pos.le
          have hq : 40 * (t : ℝ) * (qB : ℝ) ≤ 40 * (t : ℝ) * (12 * LL) := by gcongr
          have hsq : L * L = L ^ 2 := by ring
          have heq : 40 * (t : ℝ) * (12 * LL) = 480 * (t : ℝ) * LL := by ring
          linarith only [hq, heq, hmul, hsq]
        calc 40 * (t : ℝ) * (qB : ℝ) * s₀ / (r : ℝ) ≤ 40 * (t : ℝ) * (qB : ℝ) * s₀ := h1'
          _ ≤ L ^ 2 * L ^ 7 := mul_le_mul h2' hs0_hi hs0_pos.le (by positivity)
          _ = L ^ 9 := by ring
      calc
        Δ₃ / d₄ ≤ (40 * (t : ℝ) * (qB : ℝ) * s₀ / (r : ℝ)) * (ΔA_ub / dA) := by linarith only [h1, h2]
        _ ≤ L ^ 9 * (L * dA ^ ε) := mul_le_mul hcoef hΔ_div (by positivity) (by positivity)
        _ = L ^ 10 * dA ^ ε := by ring
    calc
      Real.log (Δ₃ / d₄) ≤ Real.log (L ^ 10 * dA ^ ε) := Real.log_le_log (by positivity) hratio_le
      _ = 10 * LL + ε * Real.log dA := by
          rw [Real.log_mul (pow_ne_zero 10 hL_pos.ne') (Real.rpow_pos_of_pos hdA_pos _).ne',
            Real.log_pow, Real.log_rpow hdA_pos]; dsimp only [LL]; ring
  have hlog_d4 : (1 / (2 * (t : ℝ))) * Real.log dA - 25 * LL ≤ Real.log d₄ := by
    have hd4_pow : dA ^ (1 / (2 * (t : ℝ))) / L ^ 25 ≤ d₄ := by
      have hΔ_pow : ΔA_ub ^ (1 - 1 / (t : ℝ)) ≤ L ^ 2 * dA ^ (1 - 1 / (2 * (t : ℝ))) := by
        dsimp only [ΔA_ub]
        rw [Real.mul_rpow (by positivity) hdA_pos.le, Real.mul_rpow (by positivity) (by positivity)]
        have hexp_nn : (0 : ℝ) ≤ 1 - 1 / (t : ℝ) := by
          have : 1 / (t : ℝ) ≤ 1 := (div_le_one (by linarith only [htR])).mpr (by linarith only [htR])
          linarith only [this]
        have h1mt : 1 - 1 / (t : ℝ) ≤ 1 := by
          have : (0 : ℝ) ≤ 1 / (t : ℝ) := by positivity
          linarith only [this]
        have h1 : ((8 * (K : ℝ)) ^ (1 + ε)) ^ (1 - 1 / (t : ℝ)) ≤ L ^ 2 := by
          have hK1 : (1 : ℝ) ≤ 8 * (K : ℝ) := by linarith only [hK1R]
          rw [← Real.rpow_mul (by linarith only [hK1])]
          calc (8 * (K : ℝ)) ^ ((1 + ε) * (1 - 1 / (t : ℝ))) ≤ (8 * (K : ℝ)) ^ (2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hK1 (by nlinarith only [hε_le1, hε_pos, hexp_nn, h1mt])
            _ ≤ (√L) ^ (2 : ℝ) := Real.rpow_le_rpow (by linarith only [hK1]) h8K_le (by norm_num)
            _ = L := by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.sq_sqrt hL_pos.le]
            _ ≤ L ^ 2 := by nlinarith only [hL_ge_10e12]
        have h2 : (dA ^ (1 + ε)) ^ (1 - 1 / (t : ℝ)) ≤ dA ^ (1 - 1 / (2 * (t : ℝ))) := by
          rw [← Real.rpow_mul hdA_pos.le]
          apply Real.rpow_le_rpow_of_exponent_le hdA_ge1
          have hε_le : ε ≤ 1 / (2 * (t : ℝ)) := by
            dsimp only [ε]; apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
            nlinarith only [htR, hrR]
          have hε_div_nn : 0 ≤ ε / (t : ℝ) := by positivity
          have hexp : (1 + ε) * (1 - 1 / (t : ℝ)) = 1 - 1 / (t : ℝ) + ε - ε / (t : ℝ) := by ring
          have hhalf : 1 / (t : ℝ) = 2 * (1 / (2 * (t : ℝ))) := by
            rw [mul_one_div, div_eq_div_iff (by positivity) (by positivity)]; ring
          linarith only [hε_le, hε_div_nn, hexp, hhalf]
        exact mul_le_mul h1 h2 (by positivity) (by positivity)
      have hden_le : 640 * (t : ℝ) ^ 2 * (qB : ℝ) * s₀ ^ 3 * ΔA_ub ^ (1 - 1 / (t : ℝ)) ≤
          L ^ 25 * dA ^ (1 - 1 / (2 * (t : ℝ))) := by
        have hcoef : 640 * (t : ℝ) ^ 2 * (qB : ℝ) * s₀ ^ 3 ≤ L ^ 23 := by
          have h1 : 640 * (t : ℝ) ^ 2 * (qB : ℝ) ≤ L ^ 2 := by
            have h640 : 640 * (t : ℝ) ^ 2 * 12 ≤ LL := by linarith only [hLL_t2, sq_nonneg (t : ℝ)]
            have hq : 640 * (t : ℝ) ^ 2 * (qB : ℝ) ≤ (640 * (t : ℝ) ^ 2 * 12) * LL := by
              have := mul_le_mul_of_nonneg_left hqB_le_12LL (show (0 : ℝ) ≤ 640 * (t : ℝ) ^ 2 by positivity)
              linarith only [this]
            have hq2 : (640 * (t : ℝ) ^ 2 * 12) * LL ≤ LL * LL :=
              mul_le_mul_of_nonneg_right h640 (by linarith only [hLL_ge32])
            have hLL2 : LL * LL ≤ L * L := mul_le_mul hLL_le_L hLL_le_L (by linarith only [hLL_ge32]) hL_pos.le
            have hsq : L * L = L ^ 2 := by ring
            linarith only [hq, hq2, hLL2, hsq]
          have h2 : s₀ ^ 3 ≤ L ^ 21 := by
            calc s₀ ^ 3 ≤ (L ^ 7) ^ 3 := pow_le_pow_left₀ hs0_pos.le hs0_hi 3
              _ = L ^ 21 := by ring
          calc 640 * (t : ℝ) ^ 2 * (qB : ℝ) * s₀ ^ 3 ≤ L ^ 2 * L ^ 21 := mul_le_mul h1 h2 (by positivity) (by positivity)
            _ = L ^ 23 := by ring
        calc
          640 * (t : ℝ) ^ 2 * (qB : ℝ) * s₀ ^ 3 * ΔA_ub ^ (1 - 1 / (t : ℝ))
            ≤ L ^ 23 * (L ^ 2 * dA ^ (1 - 1 / (2 * (t : ℝ)))) :=
              mul_le_mul hcoef hΔ_pow (by positivity) (by positivity)
          _ = L ^ 25 * dA ^ (1 - 1 / (2 * (t : ℝ))) := by ring
      have hrew : pval * (r : ℝ) * dA / (5 * (t : ℝ) * (qB : ℝ) * s₀) =
          (r : ℝ) * dA / (640 * (t : ℝ) ^ 2 * (qB : ℝ) * s₀ ^ 3 * ΔA_ub ^ (1 - 1 / (t : ℝ))) := by
        dsimp only [pval, M_codeg]
        rw [one_div_mul_eq_div, div_mul_eq_mul_div, div_div,
          div_eq_div_iff (by positivity) (by positivity)]
        ring
      have hdA_split : dA ^ (1 / (2 * (t : ℝ))) / L ^ 25 = dA / (L ^ 25 * dA ^ (1 - 1 / (2 * (t : ℝ)))) := by
        have h1 : dA ^ (1 / (2 * (t : ℝ))) * dA ^ (1 - 1 / (2 * (t : ℝ))) = dA := by
          rw [← Real.rpow_add hdA_pos]; norm_num
        rw [div_eq_div_iff (by positivity) (by positivity)]
        calc dA ^ (1 / (2 * (t : ℝ))) * (L ^ 25 * dA ^ (1 - 1 / (2 * (t : ℝ))))
            = L ^ 25 * (dA ^ (1 / (2 * (t : ℝ))) * dA ^ (1 - 1 / (2 * (t : ℝ)))) := by ring
          _ = L ^ 25 * dA := by rw [h1]
          _ = dA * L ^ 25 := by ring
      have h1 : dA / (L ^ 25 * dA ^ (1 - 1 / (2 * (t : ℝ)))) ≤
          (r : ℝ) * dA / (640 * (t : ℝ) ^ 2 * (qB : ℝ) * s₀ ^ 3 * ΔA_ub ^ (1 - 1 / (t : ℝ))) := by
        have hr_mul : dA ≤ (r : ℝ) * dA := by nlinarith only [hrR, hdA_ge1]
        exact div_le_div₀ (by positivity) hr_mul (by positivity) hden_le
      linarith only [hdA_split, h1, hrew, hd4_ge]
    calc
      (1 / (2 * (t : ℝ))) * Real.log dA - 25 * LL
        = Real.log (dA ^ (1 / (2 * (t : ℝ))) / L ^ 25) := by
            rw [Real.log_div (Real.rpow_pos_of_pos hdA_pos _).ne' (pow_ne_zero 25 hL_pos.ne'),
              Real.log_rpow hdA_pos, Real.log_pow]; dsimp only [LL]; ring
      _ ≤ Real.log d₄ := Real.log_le_log (by positivity) hd4_pow
  have hlog_lhs_le_rhs :
      Real.log (16 * (r : ℝ) * (4 : ℝ) ^ (16 * r) * Δ₃ ^ (16 * r - 1)) ≤ Real.log (d₄ ^ (16 * r)) := by
    have hL_exp : Real.log (16 * (r : ℝ) * (4 : ℝ) ^ (16 * r) * Δ₃ ^ (16 * r - 1)) =
        Real.log (16 * (r : ℝ)) + ((16 * r : ℕ) : ℝ) * Real.log 4 +
          ((16 * r - 1 : ℕ) : ℝ) * Real.log Δ₃ := by
      rw [Real.log_mul (by positivity) (pow_ne_zero _ hΔ3_pos.ne'),
        Real.log_mul (by positivity) (pow_ne_zero _ (by norm_num)),
        Real.log_pow, Real.log_pow]
    have hR_exp : Real.log (d₄ ^ (16 * r)) = ((16 * r : ℕ) : ℝ) * Real.log d₄ := Real.log_pow d₄ (16 * r)
    have hlog_div : Real.log Δ₃ - Real.log d₄ = Real.log (Δ₃ / d₄) :=
      (Real.log_div hΔ3_pos.ne' hd4_pos.ne').symm
    have hsub_cast : ((16 * r - 1 : ℕ) : ℝ) = 16 * (r : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 16 * r)]; push_cast; ring
    have h16_cast : ((16 * r : ℕ) : ℝ) = 16 * (r : ℝ) := by push_cast; ring
    rw [hL_exp, hR_exp, hsub_cast, h16_cast]
    have hlog16r : Real.log (16 * (r : ℝ)) ≤ LL := by
      have h16_le_L : 16 * (r : ℝ) ≤ L := by
        have hsq : (16 * √L) ^ 2 ≤ L ^ 2 := by rw [mul_pow, Real.sq_sqrt hL_pos.le]; nlinarith only [hL_ge_10e12]
        have h16sq : 16 * √L ≤ L := by nlinarith only [hsq, Real.sqrt_nonneg L, hL_pos]
        linarith only [hr_le_sqL, h16sq]
      exact Real.log_le_log (by positivity) h16_le_L
    have hlog4 : Real.log 4 ≤ 2 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have he : (27 / 10 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith only [this]
      calc (4 : ℝ) ≤ (27 / 10 : ℝ) ^ 2 := by norm_num
        _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) he 2
        _ = Real.exp ((2 : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul 1 2).symm
        _ = Real.exp 2 := by norm_num
    have hdiff_id : (16 * (r : ℝ) - 1) * Real.log Δ₃ - 16 * (r : ℝ) * Real.log d₄ =
        (16 * (r : ℝ) - 1) * Real.log (Δ₃ / d₄) - Real.log d₄ := by
      rw [← hlog_div]; ring
    have hprod_ratio : (16 * (r : ℝ) - 1) * Real.log (Δ₃ / d₄) ≤
        (16 * (r : ℝ)) * (10 * LL + ε * Real.log dA) := by
      have h1 : (16 * (r : ℝ) - 1) * Real.log (Δ₃ / d₄) ≤ (16 * (r : ℝ) - 1) * (10 * LL + ε * Real.log dA) :=
        mul_le_mul_of_nonneg_left hlog_ratio (by linarith only [hrR])
      have hpos_rhs : 0 ≤ 10 * LL + ε * Real.log dA := by
        have : 0 ≤ Real.log dA := Real.log_nonneg hdA_ge1; positivity
      linarith only [h1, hpos_rhs]
    have h16rε : 16 * (r : ℝ) * (ε * Real.log dA) = (1 / (16 * (t : ℝ))) * Real.log dA := by
      dsimp only [ε]
      rw [← mul_assoc]
      congr 1
      rw [mul_one_div, div_eq_div_iff (by positivity) (by positivity)]; ring
    have hmain_gap : 162 * (r : ℝ) * LL + 25 * LL ≤ (7 / (16 * (t : ℝ))) * Real.log dA := by
      have hmul := mul_le_mul_of_nonneg_left hlog_dA_gt.le (show (0 : ℝ) ≤ 7 / (16 * (t : ℝ)) by positivity)
      have hL_eq : (7 / (16 * (t : ℝ))) * (2000 * (t : ℝ) * (r : ℝ) * LL) = 875 * (r : ℝ) * LL := by
        rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]; ring
      have hle : 162 * (r : ℝ) * LL + 25 * LL ≤ 875 * (r : ℝ) * LL := by nlinarith only [hrR, hLL_ge32]
      linarith only [hmul, hL_eq, hle]
    have h32r : 16 * (r : ℝ) * Real.log 4 ≤ (r : ℝ) * LL := by
      have h1 : 16 * (r : ℝ) * Real.log 4 ≤ 32 * (r : ℝ) := by nlinarith only [hlog4, hrR]
      nlinarith only [h1, hrR, hLL_ge32]
    have h716 : (1 / (2 * (t : ℝ))) * Real.log dA - (1 / (16 * (t : ℝ))) * Real.log dA =
        (7 / (16 * (t : ℝ))) * Real.log dA := by
      rw [← sub_mul]
      congr 1
      rw [div_sub_div _ _ (by positivity) (by positivity), div_eq_div_iff (by positivity) (by positivity)]; ring
    have hLL_le_rLL : LL ≤ (r : ℝ) * LL := by nlinarith only [hrR, hLL_ge32]
    linarith only [hlog16r, h32r, hdiff_id, hprod_ratio, h16rε, hlog_d4, h716, hmain_gap, hLL_le_rLL]
  exact (Real.log_le_log_iff (by positivity) (pow_pos hd4_pos _)).mp hlog_lhs_le_rhs

open scoped Classical in
/-- Case B2 assembly: single bucketing of `B`, Lemma 3.2 codegree cleaning, low-degree pruning,
    `C_4`-free subsampling, trimming + bipartite core extraction, and non-uniform sampling. -/
private lemma janzer_case_B2 {n t r K : ℕ} {G : SimpleGraph (Fin n)} (bg : BipSub G)
    (he : 0 < bg.edgeCount) (ht : 100 ≤ t) (hr : 10000 ≤ r)
    (hfree : ¬ HasKtt G t)
    (hn : Real.exp (Real.exp 32) ≤ (n : ℝ))
    (hLL_t2 : (10 ^ 8 : ℝ) * (t : ℝ) ^ 2 ≤ Real.log (Real.log (n : ℝ)))
    (hK_pos : 0 < K)
    (h8K_le : 8 * (K : ℝ) ≤ √(Real.log (n : ℝ)))
    (hK_le : (K : ℝ) ≤ 1025 * (t : ℝ) * (r : ℝ) * Real.log (Real.log (n : ℝ)))
    (hr_ub : (r : ℝ) ≤ (1 / ((10 ^ 6 : ℝ) * (t : ℝ))) * √(Real.log (n : ℝ)) /
      (Real.log (Real.log (n : ℝ))) ^ (3 / 2 : ℝ))
    (hdle : (bg.edgeCount : ℝ) / (bg.B.card : ℝ) ≤ (bg.edgeCount : ℝ) / (bg.A.card : ℝ))
    (hdB_lo : Real.log (n : ℝ) / (16 * (K : ℝ)) ≤ (bg.edgeCount : ℝ) / (bg.B.card : ℝ))
    (hdB_hi : (bg.edgeCount : ℝ) / (bg.B.card : ℝ) ≤ 4 * 10 ^ 4 * (r : ℝ) * (Real.log (n : ℝ)) ^ 2)
    (hlog_dA_gt : 2000 * (t : ℝ) * (r : ℝ) * Real.log (Real.log (n : ℝ)) <
      Real.log ((bg.edgeCount : ℝ) / (bg.A.card : ℝ)))
    (hdegA : ∀ u ∈ bg.A, (bg.degA u : ℝ) ≤
      (8 * (K : ℝ) * ((bg.edgeCount : ℝ) / (bg.A.card : ℝ))) ^ (1 + 1 / (256 * (t : ℝ) * (r : ℝ))))
    (hdegB : ∀ v ∈ bg.B, (bg.degB v : ℝ) ≤
      (8 * (K : ℝ) * ((bg.edgeCount : ℝ) / (bg.B.card : ℝ))) ^ (1 + 1 / (256 * (t : ℝ) * (r : ℝ)))) :
    ∃ H : G.Subgraph, IsBalanced H.coe 64 ∧
      (r : ℝ) + 1 ≤ (H.verts.ncard : ℝ) ∧
      ((r : ℝ) / 2) * (H.verts.ncard : ℝ) ≤ (H.edgeSet.ncard : ℝ) := by
  set L : ℝ := Real.log (n : ℝ)
  set LL : ℝ := Real.log L
  set ε : ℝ := 1 / (256 * (t : ℝ) * (r : ℝ))
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hn
  have hL_e32 : Real.exp 32 ≤ L := (Real.le_log_iff_exp_le hn_pos).mpr hn
  have hL_pos : 0 < L := lt_of_lt_of_le (Real.exp_pos 32) hL_e32
  have hLL_ge32 : (32 : ℝ) ≤ LL := (Real.le_log_iff_exp_le hL_pos).mpr hL_e32
  have hL_ge_10e12 : (10 ^ 12 : ℝ) ≤ L := by
    have he1 : (27 / 10 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith only [this]
    have h1 : (10 ^ 12 : ℝ) ≤ (27 / 10 : ℝ) ^ 32 := by norm_num
    have h2 : (27 / 10 : ℝ) ^ 32 ≤ Real.exp 32 := by
      calc (27 / 10 : ℝ) ^ 32 ≤ (Real.exp 1) ^ 32 := pow_le_pow_left₀ (by norm_num) he1 32
        _ = Real.exp ((32 : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul 1 32).symm
        _ = Real.exp 32 := by norm_num
    exact h1.trans (h2.trans hL_e32)
  have hLL_le_L : LL ≤ L := by
    have := Real.log_le_sub_one_of_pos hL_pos; linarith only [this]
  have htR : (100 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hrR : (10000 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hK1R : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_pos
  have hε_pos : 0 < ε := by positivity
  have hε_le1 : ε ≤ 1 := by
    dsimp only [ε]; rw [div_le_one (by positivity)]; nlinarith only [htR, hrR]
  obtain ⟨hAne, hBne, _⟩ := bg.edgeCount_pos_iff he
  have hAR : (0 : ℝ) < (bg.A.card : ℝ) := Nat.cast_pos.mpr hAne.card_pos
  have heR : (0 : ℝ) < (bg.edgeCount : ℝ) := Nat.cast_pos.mpr he
  set dA : ℝ := (bg.edgeCount : ℝ) / (bg.A.card : ℝ)
  set dB : ℝ := (bg.edgeCount : ℝ) / (bg.B.card : ℝ)
  have hdB_ge1 : (1 : ℝ) ≤ dB := by
    have h16K : 16 * (K : ℝ) ≤ L := by
      have hsq : (2 * √L) ^ 2 ≤ L ^ 2 := by rw [mul_pow, Real.sq_sqrt hL_pos.le]; nlinarith only [hL_ge_10e12]
      have h2sq : 2 * √L ≤ L := by nlinarith only [hsq, Real.sqrt_nonneg L, hL_pos]
      linarith only [h8K_le, h2sq]
    exact ((one_le_div (by positivity)).mpr h16K).trans hdB_lo
  have hdA_ge1 : (1 : ℝ) ≤ dA := hdB_ge1.trans hdle
  have hdA_pos : 0 < dA := by linarith only [hdA_ge1]
  have hdB_pos : 0 < dB := by linarith only [hdB_ge1]
  have hr_le_sqL : (r : ℝ) ≤ √L := by
    have h1 : (1 : ℝ) ≤ LL ^ (3 / 2 : ℝ) := Real.one_le_rpow (by linarith only [hLL_ge32]) (by norm_num)
    have h2 : (1 / ((10 ^ 6 : ℝ) * (t : ℝ))) * √L / LL ^ (3 / 2 : ℝ) ≤ (1 / ((10 ^ 6 : ℝ) * (t : ℝ))) * √L :=
      div_le_self (by positivity) h1
    have h3 : (1 / ((10 ^ 6 : ℝ) * (t : ℝ))) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith only [htR])
    have h4 : (1 / ((10 ^ 6 : ℝ) * (t : ℝ))) * √L ≤ 1 * √L :=
      mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg L)
    linarith only [hr_ub, h2, h4]
  have hdB_le_L3 : dB ≤ L ^ 3 := by
    have hsq_ge : (4 * 10 ^ 4 : ℝ) ≤ √L := by
      rw [Real.le_sqrt (by norm_num) hL_pos.le]
      have hnum : (4 * 10 ^ 4 : ℝ) ^ 2 ≤ 10 ^ 12 := by norm_num
      linarith only [hnum, hL_ge_10e12]
    have h1 : 4 * 10 ^ 4 * (r : ℝ) * L ^ 2 ≤ (√L * √L) * L ^ 2 := by
      have hmul : 4 * 10 ^ 4 * (r : ℝ) ≤ √L * √L := mul_le_mul hsq_ge hr_le_sqL (by positivity) (Real.sqrt_nonneg L)
      exact mul_le_mul_of_nonneg_right hmul (by positivity)
    rw [Real.mul_self_sqrt hL_pos.le] at h1
    linarith only [hdB_hi, h1, show L * L ^ 2 = L ^ 3 by ring]
  have h8KdB_le : (8 * (K : ℝ) * dB) ^ (1 + ε) ≤ L ^ 7 := by
    have hsq_le : √L ≤ L ^ (1 / 2 : ℝ) := (Real.sqrt_eq_rpow L).le
    have hprod_le : 8 * (K : ℝ) * dB ≤ L ^ (7 / 2 : ℝ) := by
      calc
        8 * (K : ℝ) * dB ≤ L ^ (1 / 2 : ℝ) * L ^ 3 :=
          mul_le_mul (h8K_le.trans hsq_le) hdB_le_L3 hdB_pos.le (by positivity)
        _ = L ^ (1 / 2 : ℝ) * L ^ (3 : ℝ) := by rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        _ = L ^ (7 / 2 : ℝ) := by rw [← Real.rpow_add hL_pos]; norm_num
    have h1_le : (1 : ℝ) ≤ 8 * (K : ℝ) * dB := by nlinarith only [hK1R, hdB_ge1]
    calc
      (8 * (K : ℝ) * dB) ^ (1 + ε) ≤ (8 * (K : ℝ) * dB) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h1_le (by linarith only [hε_le1])
      _ ≤ (L ^ (7 / 2 : ℝ)) ^ (2 : ℝ) := Real.rpow_le_rpow (by linarith only [h1_le]) hprod_le (by norm_num)
      _ = L ^ (7 : ℝ) := by rw [← Real.rpow_mul hL_pos.le]; norm_num
      _ = L ^ 7 := by rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  -- Step 1: Single dyadic bucketing of B with qB ≤ 12 * LL
  obtain ⟨qB, hqB1, hqB_gt, hqB_le⟩ := exists_pow_two_gt (x := 2 * L ^ 7) (by
    have : (1 : ℝ) ≤ L ^ 7 := one_le_pow₀ (by linarith only [hL_ge_10e12]); linarith only [this])
  have hqB_le_12LL : (qB : ℝ) ≤ 12 * LL := by
    have hlog2 : (69 / 100 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith only [this]
    have hlog_eq : Real.log (2 * L ^ 7) = Real.log 2 + 7 * LL := by
      rw [Real.log_mul (by norm_num) (pow_ne_zero 7 hL_pos.ne'), Real.log_pow]; dsimp only [LL]; ring
    rw [hlog_eq] at hqB_le
    have hdiv : (Real.log 2 + 7 * LL) / Real.log 2 ≤ 1 + 11 * LL := by
      rw [add_div, div_self (by linarith only [hlog2] : Real.log 2 ≠ 0)]
      have h7 : 7 * LL / Real.log 2 ≤ 11 * LL := by
        rw [div_le_iff₀ (by linarith only [hlog2])]; nlinarith only [hlog2, hLL_ge32]
      linarith only [h7]
    linarith only [hqB_le, hdiv, hLL_ge32]
  have hqB_gt_ratio : 2 * (L ^ 7 / dB) < (2 : ℝ) ^ qB := by
    have : 2 * (L ^ 7 / dB) ≤ 2 * L ^ 7 := by gcongr; exact div_le_self (by positivity) hdB_ge1
    exact lt_of_le_of_lt this hqB_gt
  have hdegB_L7 : ∀ v ∈ bg.B, (bg.degB v : ℝ) ≤ L ^ 7 := fun v hv => (hdegB v hv).trans h8KdB_le
  obtain ⟨bg2, s₀, hA2_eq, _, _, _, he2_ge, hs0_lo, hs0_hi, hdeg2_B, _, hdeg2_A⟩ :=
    bipSub_dyadic_bucket_B bg he hdegB_L7 hqB1 hqB_gt_ratio
  have hs0_ge_320tr : 320 * (t : ℝ) * (r : ℝ) ≤ s₀ := by
    have hLL_r2 : (r : ℝ) ^ 2 * LL ^ 3 ≤ (1 / ((10 ^ 6 : ℝ) * (t : ℝ))) ^ 2 * L := by
      have h1 : (r : ℝ) * LL ^ (3 / 2 : ℝ) ≤ (1 / ((10 ^ 6 : ℝ) * (t : ℝ))) * √L :=
        (le_div_iff₀ (Real.rpow_pos_of_pos (by linarith only [hLL_ge32]) _)).mp hr_ub
      have hsq := pow_le_pow_left₀ (by positivity) h1 2
      rw [mul_pow, mul_pow, Real.sq_sqrt hL_pos.le, ← Real.rpow_natCast (LL ^ _),
        ← Real.rpow_mul (by linarith only [hLL_ge32])] at hsq
      have h3 : (3 / 2 : ℝ) * (2 : ℕ) = ((3 : ℕ) : ℝ) := by norm_num
      rw [h3, Real.rpow_natCast] at hsq
      exact hsq
    have hprod : 320 * (t : ℝ) * (r : ℝ) * (32 * (K : ℝ)) ≤ L := by
      have h1 : 320 * (t : ℝ) * (r : ℝ) * (32 * (K : ℝ)) ≤
          320 * (t : ℝ) * (r : ℝ) * (32 * (1025 * (t : ℝ) * (r : ℝ) * LL)) := by gcongr
      have h2 : 320 * (t : ℝ) * (r : ℝ) * (32 * (1025 * (t : ℝ) * (r : ℝ) * LL)) =
          10496000 * (t : ℝ) ^ 2 * ((r : ℝ) ^ 2 * LL) := by ring
      have h3 : (r : ℝ) ^ 2 * LL ≤ (r : ℝ) ^ 2 * LL ^ 3 := by
        have hLL1 : (1 : ℝ) ≤ LL ^ 2 := by nlinarith only [hLL_ge32]
        have hLL3 : LL ≤ LL ^ 3 := by
          calc LL = LL * 1 := (mul_one LL).symm
            _ ≤ LL * LL ^ 2 := mul_le_mul_of_nonneg_left hLL1 (by linarith only [hLL_ge32])
            _ = LL ^ 3 := by ring
        gcongr
      have h4 : 10496000 * (t : ℝ) ^ 2 * ((1 / ((10 ^ 6 : ℝ) * (t : ℝ))) ^ 2 * L) =
          (10496000 / 10 ^ 12 : ℝ) * L := by
        rw [div_pow, one_pow, mul_pow, ← mul_assoc, mul_div_assoc', mul_one,
          div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by norm_num)]
        ring
      have h5 : 10496000 * (t : ℝ) ^ 2 * ((r : ℝ) ^ 2 * LL) ≤ (10496000 / 10 ^ 12 : ℝ) * L := by
        rw [← h4]; exact mul_le_mul_of_nonneg_left (h3.trans hLL_r2) (by positivity)
      linarith only [h1, h2, h5, hL_pos]
    have hL_div : 320 * (t : ℝ) * (r : ℝ) ≤ L / (32 * (K : ℝ)) :=
      (le_div_iff₀ (by positivity)).mpr hprod
    have hdb2 : L / (32 * (K : ℝ)) ≤ dB / 2 := by
      have : L / (32 * (K : ℝ)) = (L / (16 * (K : ℝ))) / 2 := by ring
      linarith only [this, hdB_lo]
    exact hL_div.trans (hdb2.trans hs0_lo)
  have hs0_pos : 0 < s₀ := lt_of_lt_of_le (by positivity) hs0_ge_320tr
  -- Step 2: Lemma 3.2 greedy codegree cleaning on bg2 with ΔA_ub := (8 K dA)^(1 + ε)
  set ΔA_ub : ℝ := (8 * (K : ℝ) * dA) ^ (1 + ε)
  have h8KdA_ge1 : (1 : ℝ) ≤ 8 * (K : ℝ) * dA := by nlinarith only [hK1R, hdA_ge1]
  have hΔA_ge_dA : dA ≤ ΔA_ub := by
    calc
      dA = dA ^ (1 : ℝ) := (Real.rpow_one dA).symm
      _ ≤ (8 * (K : ℝ) * dA) ^ (1 : ℝ) := by rw [Real.rpow_one, Real.rpow_one]; nlinarith only [hK1R, hdA_ge1]
      _ ≤ (8 * (K : ℝ) * dA) ^ (1 + ε) := Real.rpow_le_rpow_of_exponent_le h8KdA_ge1 (by linarith only [hε_pos])
  have hΔA_pos : 0 < ΔA_ub := lt_of_lt_of_le hdA_pos hΔA_ge_dA
  have hdeg2_ΔA : ∀ u ∈ bg2.A, (bg2.degA u : ℝ) ≤ ΔA_ub := fun u hu =>
    (Nat.cast_le.mpr (hdeg2_A u hu)).trans (hdegA u (hA2_eq ▸ hu))
  obtain ⟨bg3, hA3_eq, hB3_eq, hH3_le, he3_ge, hcodeg3⟩ :=
    exists_bounded_codegree_subgraph (by omega : 2 ≤ t) hfree hΔA_pos bg2.A.card bg2 le_rfl hdeg2_ΔA
  -- Step 3: Discard right vertices in bg3 with degree < s₀ / (4 t + 2)
  let B4 : Finset (Fin n) := bg3.B.filter (fun v => s₀ / (4 * (t : ℝ) + 2) ≤ (bg3.degB v : ℝ))
  have hB4_sub : B4 ⊆ bg3.B := Finset.filter_subset _ _
  let bg4 := bg3.restrict bg3.A B4 (Finset.Subset.refl bg3.A) hB4_sub
  have he4_ge : (bg3.edgeCount : ℝ) / 2 ≤ (bg4.edgeCount : ℝ) := by
    have hB3_card_le : s₀ * (bg3.B.card : ℝ) ≤ (bg2.edgeCount : ℝ) := by
      rw [hB3_eq]
      calc
        s₀ * (bg2.B.card : ℝ) = ∑ _v ∈ bg2.B, s₀ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ v ∈ bg2.B, (bg2.degB v : ℝ) := Finset.sum_le_sum (fun v hv => (hdeg2_B v hv).1)
        _ = (bg2.edgeCount : ℝ) := by exact_mod_cast bg2.edgeCount_eq_sum_B.symm
    have he3_R : (bg2.edgeCount : ℝ) ≤ (2 * (t : ℝ) + 1) * (bg3.edgeCount : ℝ) := by exact_mod_cast he3_ge
    have hsplit : (bg3.edgeCount : ℝ) =
        (∑ v ∈ B4, (bg3.degB v : ℝ)) + ∑ v ∈ bg3.B \ B4, (bg3.degB v : ℝ) := by
      have htot : (bg3.edgeCount : ℝ) = ∑ v ∈ bg3.B, (bg3.degB v : ℝ) := by
        exact_mod_cast bg3.edgeCount_eq_sum_B
      rw [htot, ← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hB4_sub]
    have hlow : ∑ v ∈ bg3.B \ B4, (bg3.degB v : ℝ) ≤ (bg3.edgeCount : ℝ) / 2 := by
      have h1 : ∑ v ∈ bg3.B \ B4, (bg3.degB v : ℝ) ≤ ∑ _v ∈ bg3.B \ B4, (s₀ / (4 * (t : ℝ) + 2)) := by
        refine Finset.sum_le_sum (fun v hv => ?_)
        have hnot : ¬ (s₀ / (4 * (t : ℝ) + 2) ≤ (bg3.degB v : ℝ)) := fun hge =>
          (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hv).1, hge⟩)
        linarith only [hnot]
      have hcard_le : ((bg3.B \ B4).card : ℝ) ≤ (bg3.B.card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)
      calc
        ∑ v ∈ bg3.B \ B4, (bg3.degB v : ℝ)
          ≤ ((bg3.B \ B4).card : ℝ) * (s₀ / (4 * (t : ℝ) + 2)) := by
            simpa [Finset.sum_const, nsmul_eq_mul] using h1
        _ ≤ (bg3.B.card : ℝ) * (s₀ / (4 * (t : ℝ) + 2)) := by gcongr
        _ = (s₀ * (bg3.B.card : ℝ)) / (4 * (t : ℝ) + 2) := by ring
        _ ≤ ((2 * (t : ℝ) + 1) * (bg3.edgeCount : ℝ)) / (4 * (t : ℝ) + 2) :=
            div_le_div_of_nonneg_right (hB3_card_le.trans he3_R) (by positivity)
        _ = (bg3.edgeCount : ℝ) / 2 := by
            rw [div_eq_div_iff (by positivity) (by norm_num)]; ring
    have hbg4_eq : (bg4.edgeCount : ℝ) = ∑ v ∈ B4, (bg3.degB v : ℝ) := by
      rw [bg4.edgeCount_eq_sum_B, Nat.cast_sum]
      exact Finset.sum_congr rfl (fun v hv => by dsimp only [bg4]; rw [bg3.restrict_degB (Finset.Subset.refl _) hB4_sub hv]; rfl)
    linarith only [hsplit, hlow, hbg4_eq]
  have he4_ge_bg : (bg.edgeCount : ℝ) / (10 * (t : ℝ) * (qB : ℝ)) ≤ (bg4.edgeCount : ℝ) := by
    have he3_R : (bg2.edgeCount : ℝ) ≤ (2 * (t : ℝ) + 1) * (bg3.edgeCount : ℝ) := by exact_mod_cast he3_ge
    have h1 : (bg2.edgeCount : ℝ) / (2 * (t : ℝ) + 1) ≤ (bg3.edgeCount : ℝ) :=
      (div_le_iff₀ (by positivity)).mpr (by linarith only [he3_R])
    have h2 : (bg.edgeCount : ℝ) / (2 * (qB : ℝ)) / (2 * (t : ℝ) + 1) / 2 ≤ (bg4.edgeCount : ℝ) := by
      have hq : (bg.edgeCount : ℝ) / (2 * (qB : ℝ)) / (2 * (t : ℝ) + 1) ≤ (bg3.edgeCount : ℝ) :=
        (div_le_div_of_nonneg_right he2_ge (by positivity)).trans h1
      linarith only [hq, he4_ge]
    have hden : 2 * (qB : ℝ) * (2 * (t : ℝ) + 1) * 2 ≤ 10 * (t : ℝ) * (qB : ℝ) := by
      have hqR : (0 : ℝ) < (qB : ℝ) := Nat.cast_pos.mpr (by omega)
      nlinarith only [htR, hqR]
    have hrew : (bg.edgeCount : ℝ) / (2 * (qB : ℝ)) / (2 * (t : ℝ) + 1) / 2 =
        (bg.edgeCount : ℝ) / (2 * (qB : ℝ) * (2 * (t : ℝ) + 1) * 2) := by
      rw [div_div, div_div]; ring
    have h3 : (bg.edgeCount : ℝ) / (10 * (t : ℝ) * (qB : ℝ)) ≤
        (bg.edgeCount : ℝ) / (2 * (qB : ℝ) * (2 * (t : ℝ) + 1) * 2) :=
      div_le_div_of_nonneg_left heR.le (by positivity) hden
    linarith only [h2, hrew, h3]
  have he4_posR : (0 : ℝ) < (bg4.edgeCount : ℝ) := lt_of_lt_of_le (by positivity) he4_ge_bg
  have he4_pos : 0 < bg4.edgeCount := by exact_mod_cast he4_posR
  -- Step 4: C_4-free subsampling on bg4
  set M_codeg : ℝ := 2 * (t : ℝ) * ΔA_ub ^ (1 - 1 / (t : ℝ))
  have hM_pos : 0 < M_codeg := by positivity
  set pval : ℝ := 1 / (64 * s₀ ^ 2 * M_codeg)
  have hp_pos : 0 < pval := by positivity
  have hp_le1 : pval ≤ 1 := by
    dsimp only [pval]
    rw [div_le_one (by positivity)]
    have hs1 : (1 : ℝ) ≤ s₀ := by nlinarith only [hs0_ge_320tr, htR, hrR]
    have hs2 : (1 : ℝ) ≤ s₀ ^ 2 := by nlinarith only [hs1]
    have hM1 : (1 : ℝ) ≤ M_codeg := by
      have hΔ1 : (1 : ℝ) ≤ ΔA_ub ^ (1 - 1 / (t : ℝ)) :=
        Real.one_le_rpow (hdA_ge1.trans hΔA_ge_dA) (by
          have : 1 / (t : ℝ) ≤ 1 := (div_le_one (by linarith only [htR])).mpr (by linarith only [htR])
          linarith only [this])
      dsimp only [M_codeg]; nlinarith only [htR, hΔ1]
    nlinarith only [hs2, hM1]
  have hpΔ_ge1 : 1 ≤ pval * ΔA_ub := by
    have hprod : pval * ΔA_ub = ΔA_ub ^ (1 / (t : ℝ)) / (128 * (t : ℝ) * s₀ ^ 2) := by
      have hsplit : ΔA_ub ^ (1 - 1 / (t : ℝ)) * ΔA_ub ^ (1 / (t : ℝ)) = ΔA_ub := by
        rw [← Real.rpow_add hΔA_pos]; norm_num
      dsimp only [pval, M_codeg]
      rw [one_div_mul_eq_div, div_eq_div_iff (by positivity) (by positivity)]
      calc ΔA_ub * (128 * (t : ℝ) * s₀ ^ 2)
          = (ΔA_ub ^ (1 - 1 / (t : ℝ)) * ΔA_ub ^ (1 / (t : ℝ))) * (128 * (t : ℝ) * s₀ ^ 2) := by rw [hsplit]
        _ = ΔA_ub ^ (1 / (t : ℝ)) * (64 * s₀ ^ 2 * (2 * (t : ℝ) * ΔA_ub ^ (1 - 1 / (t : ℝ)))) := by ring
    rw [hprod, one_le_div (by positivity)]
    have hlog_lhs : Real.log (128 * (t : ℝ) * s₀ ^ 2) ≤ 15 * LL := by
      have h128 : 128 * (t : ℝ) * s₀ ^ 2 ≤ L ^ 15 := by
        have htL : 128 * (t : ℝ) ≤ L := by nlinarith only [htR, hLL_t2, hLL_le_L]
        have hsL : s₀ ^ 2 ≤ L ^ 14 := by
          calc s₀ ^ 2 ≤ (L ^ 7) ^ 2 := pow_le_pow_left₀ hs0_pos.le hs0_hi 2
            _ = L ^ 14 := by ring
        calc 128 * (t : ℝ) * s₀ ^ 2 ≤ L * L ^ 14 := mul_le_mul htL hsL (by positivity) hL_pos.le
          _ = L ^ 15 := by ring
      calc
        Real.log (128 * (t : ℝ) * s₀ ^ 2) ≤ Real.log (L ^ 15) := Real.log_le_log (by positivity) h128
        _ = 15 * LL := by rw [Real.log_pow]; dsimp only [LL]; ring
    have hlog_rhs : 2000 * (r : ℝ) * LL ≤ Real.log (ΔA_ub ^ (1 / (t : ℝ))) := by
      rw [Real.log_rpow hΔA_pos]
      have hlog_le : Real.log dA ≤ Real.log ΔA_ub := Real.log_le_log hdA_pos hΔA_ge_dA
      have h1 : 2000 * (t : ℝ) * (r : ℝ) * LL ≤ Real.log ΔA_ub := hlog_dA_gt.le.trans hlog_le
      have hmul := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 / (t : ℝ) by positivity)
      have hL_eq : (1 / (t : ℝ)) * (2000 * (t : ℝ) * (r : ℝ) * LL) = 2000 * (r : ℝ) * LL := by
        rw [one_div_mul_eq_div, div_eq_iff (by positivity)]; ring
      linarith only [hmul, hL_eq]
    have hlog_le : Real.log (128 * (t : ℝ) * s₀ ^ 2) ≤ Real.log (ΔA_ub ^ (1 / (t : ℝ))) := by
      have : 15 * LL ≤ 2000 * (r : ℝ) * LL := by nlinarith only [hrR, hLL_ge32]
      linarith only [hlog_lhs, hlog_rhs, this]
    exact (Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos hΔA_pos _)).mp hlog_le
  have hbg4_degA : ∀ u ∈ bg4.A, (bg4.degA u : ℝ) ≤ ΔA_ub := fun u hu => by
    have h1 : bg4.degA u ≤ bg3.degA u := by
      dsimp only [bg4]; rw [bg3.restrict_degA (Finset.Subset.refl _) hB4_sub hu]
      exact Finset.card_le_card (Finset.filter_subset_filter _ hB4_sub)
    have h2 : bg3.degA u ≤ bg2.degA u := by
      unfold BipSub.degA; rw [hB3_eq]
      exact Finset.card_le_card (fun v hv => by
        simp only [Finset.mem_filter] at hv ⊢; exact ⟨hv.1, hH3_le hv.2⟩)
    exact (Nat.cast_le.mpr (h1.trans h2)).trans (hdeg2_ΔA u (hA3_eq ▸ hu))
  have hbg4_degB_lo : ∀ v ∈ bg4.B, s₀ / (5 * (t : ℝ)) ≤ (bg4.degB v : ℝ) := fun v hv => by
    have h1 : bg4.degB v = bg3.degB v := by
      dsimp only [bg4]; rw [bg3.restrict_degB (Finset.Subset.refl _) hB4_sub hv]; rfl
    rw [h1]
    have h2 : s₀ / (4 * (t : ℝ) + 2) ≤ (bg3.degB v : ℝ) := (Finset.mem_filter.mp hv).2
    have h3 : s₀ / (5 * (t : ℝ)) ≤ s₀ / (4 * (t : ℝ) + 2) :=
      div_le_div_of_nonneg_left hs0_pos.le (by positivity) (by linarith only [htR])
    exact h3.trans h2
  have hbg4_degB_hi : ∀ v ∈ bg4.B, (bg4.degB v : ℝ) < 2 * s₀ := fun v hv => by
    have h1 : bg4.degB v = bg3.degB v := by
      dsimp only [bg4]; rw [bg3.restrict_degB (Finset.Subset.refl _) hB4_sub hv]; rfl
    have h2 : bg3.degB v ≤ bg2.degB v := by
      unfold BipSub.degB; rw [hA3_eq]
      exact Finset.card_le_card (fun u hu => by
        simp only [Finset.mem_filter] at hu ⊢; exact ⟨hu.1, hH3_le hu.2⟩)
    exact lt_of_le_of_lt (Nat.cast_le.mpr (h1 ▸ h2)) (hdeg2_B v (hB3_eq ▸ hB4_sub hv)).2
  have hbg4_codeg : ∀ u ∈ bg4.A, ∀ u' ∈ bg4.A, u ≠ u' →
      ∀ (inst : DecidablePred (fun v => bg4.H.Adj u v ∧ bg4.H.Adj u' v)),
        ((@Finset.filter _ (fun v => bg4.H.Adj u v ∧ bg4.H.Adj u' v) inst bg4.B).card : ℝ) ≤ M_codeg := by
    intro u hu u' hu' hne inst
    have hsub : @Finset.filter _ (fun v => bg4.H.Adj u v ∧ bg4.H.Adj u' v) inst bg4.B ⊆
        bg2.B.filter (fun v => bg3.H.Adj u v ∧ bg3.H.Adj u' v) := by
      intro v hv; rw [Finset.mem_filter] at hv ⊢
      exact ⟨hB3_eq ▸ hB4_sub hv.1, hv.2.1.2, hv.2.2.2⟩
    have h1 : ((@Finset.filter _ (fun v => bg4.H.Adj u v ∧ bg4.H.Adj u' v) inst bg4.B).card : ℝ) ≤
        ((bg2.B.filter (fun v => bg3.H.Adj u v ∧ bg3.H.Adj u' v)).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub)
    exact h1.trans (hcodeg3 u (hA3_eq ▸ hu) u' (hA3_eq ▸ hu') hne).le
  have hs0_ge_r : 16 * (r : ℝ) ≤ s₀ / (20 * (t : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    calc 16 * (r : ℝ) * (20 * (t : ℝ)) = 320 * (t : ℝ) * (r : ℝ) := by ring
      _ ≤ s₀ := hs0_ge_320tr
  obtain ⟨bg_c4, hAc4_sub, _, _, he_c4_pos, he_c4_ge, hc4, hdegA_c4, hdegB_c4⟩ :=
    janzer_c4_free_subsample bg4 he4_pos (by omega) (by omega) hs0_pos hM_pos
      hbg4_degA hbg4_degB_lo hbg4_degB_hi hbg4_codeg hp_le1 hpΔ_ge1 hs0_ge_r
  -- Step 5: Trimming + bipartite core extraction
  set Δ₃ : ℝ := 8 * pval * ΔA_ub
  have hΔ3_pos : 0 < Δ₃ := by positivity
  obtain ⟨bg6, hA6_ne, hB6_ne, hc4_6, hdegA_6, hdegB_6⟩ :=
    janzer_trim_and_bip_core bg_c4 he_c4_pos (by omega) hs0_pos hc4 hdegA_c4
      (fun v hv => (hdegB_c4 v hv).1) (fun v hv => (hdegB_c4 v hv).2)
  -- Step 6: Verify the c_p ≤ 1 threshold and apply non-uniform sampling
  set d₄ : ℝ := (8 * (r : ℝ) / s₀) * ((bg_c4.edgeCount : ℝ) / (bg_c4.A.card : ℝ))
  have hd4_ge_explicit : pval * (r : ℝ) * dA / (5 * (t : ℝ) * (qB : ℝ) * s₀) ≤ d₄ := by
    have hAc4_le : (bg_c4.A.card : ℝ) ≤ (bg.A.card : ℝ) := by
      have hA4_eq : bg4.A = bg.A := by change bg3.A = bg.A; rw [hA3_eq, hA2_eq]
      exact Nat.cast_le.mpr (Finset.card_le_card (hAc4_sub.trans hA4_eq.subset))
    have hAc4_pos : (0 : ℝ) < (bg_c4.A.card : ℝ) := Nat.cast_pos.mpr (bg_c4.edgeCount_pos_iff he_c4_pos).1.card_pos
    have hdiv1 : (1 / 4 : ℝ) * pval * ((bg.edgeCount : ℝ) / (10 * (t : ℝ) * (qB : ℝ))) ≤ (bg_c4.edgeCount : ℝ) :=
      (mul_le_mul_of_nonneg_left he4_ge_bg (by positivity)).trans he_c4_ge
    have hdiv2 : pval * dA / (40 * (t : ℝ) * (qB : ℝ)) ≤ (bg_c4.edgeCount : ℝ) / (bg_c4.A.card : ℝ) := by
      have hstep1 : pval * dA / (40 * (t : ℝ) * (qB : ℝ)) =
          ((1 / 4 : ℝ) * pval * ((bg.edgeCount : ℝ) / (10 * (t : ℝ) * (qB : ℝ)))) / (bg.A.card : ℝ) := by
        dsimp only [dA]
        rw [mul_div_assoc', div_div, mul_div_assoc', div_div,
          div_eq_div_iff (by positivity) (by positivity)]
        ring
      rw [hstep1]
      exact div_le_div₀ (by positivity) hdiv1 hAc4_pos hAc4_le
    have hmul := mul_le_mul_of_nonneg_left hdiv2 (show (0 : ℝ) ≤ 8 * (r : ℝ) / s₀ by positivity)
    have hL_eq : (8 * (r : ℝ) / s₀) * (pval * dA / (40 * (t : ℝ) * (qB : ℝ))) =
        pval * (r : ℝ) * dA / (5 * (t : ℝ) * (qB : ℝ) * s₀) := by
      rw [div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]; ring
    linarith only [hmul, hL_eq]
  have hd4_pos : 0 < d₄ := lt_of_lt_of_le (by positivity) hd4_ge_explicit
  have hcp_le : 16 * (r : ℝ) * (4 : ℝ) ^ (16 * r) * Δ₃ ^ (16 * r - 1) ≤ d₄ ^ (16 * r) :=
    janzer_case_B2_cp_bound ht hr hK_pos hqB1 hL_ge_10e12 hLL_ge32 hLL_t2 h8K_le hr_le_sqL
      hqB_le_12LL hs0_pos hs0_hi hdA_ge1 hlog_dA_gt hd4_ge_explicit
  exact janzer_c4_free_nonuniform_sample bg6 hA6_ne hB6_ne (by omega) hd4_pos hΔ3_pos hc4_6
    (fun u hu => (hdegA_6 u hu).1) (fun u hu => (hdegA_6 u hu).2)
    (fun v hv => (hdegB_6 v hv).1) (fun v hv => (hdegB_6 v hv).2) hcp_le

open scoped Classical in
/-- Case A assembly: when `log dA ≤ 2000 * t * r * LL`, double dyadic bucketing + Theorem A
    yields a `D_reg`-balanced subgraph with `≥ r + 1` vertices and `≥ (r / 2) * |V|` edges. -/
private lemma janzer_case_A {n t r K : ℕ} {G : SimpleGraph (Fin n)} (bg : BipSub G)
    (he : 0 < bg.edgeCount) (ht : 100 ≤ t) (hr : 10000 ≤ r) (hK_pos : 0 < K)
    (hL_ge_10e12 : (10 ^ 12 : ℝ) ≤ Real.log (n : ℝ))
    (hLL_ge32 : (32 : ℝ) ≤ Real.log (Real.log (n : ℝ)))
    (h8K_le : 8 * (K : ℝ) ≤ √(Real.log (n : ℝ)))
    (hK_le : (K : ℝ) ≤ 1025 * (t : ℝ) * (r : ℝ) * Real.log (Real.log (n : ℝ)))
    (hr_ub : (r : ℝ) ≤ (1 / ((10 ^ 6 : ℝ) * (t : ℝ))) * √(Real.log (n : ℝ)) /
      (Real.log (Real.log (n : ℝ))) ^ (3 / 2 : ℝ))
    (hdle : (bg.edgeCount : ℝ) / (bg.B.card : ℝ) ≤ (bg.edgeCount : ℝ) / (bg.A.card : ℝ))
    (hdB_lo : Real.log (n : ℝ) / (16 * (K : ℝ)) ≤ (bg.edgeCount : ℝ) / (bg.B.card : ℝ))
    (hdB_ge1 : (1 : ℝ) ≤ (bg.edgeCount : ℝ) / (bg.B.card : ℝ))
    (hCaseA : Real.log ((bg.edgeCount : ℝ) / (bg.A.card : ℝ)) ≤
      2000 * (t : ℝ) * (r : ℝ) * Real.log (Real.log (n : ℝ)))
    (hdegA : ∀ u ∈ bg.A, (bg.degA u : ℝ) ≤
      (8 * (K : ℝ) * ((bg.edgeCount : ℝ) / (bg.A.card : ℝ))) ^ (1 + 1 / (256 * (t : ℝ) * (r : ℝ))))
    (hdegB : ∀ v ∈ bg.B, (bg.degB v : ℝ) ≤
      (8 * (K : ℝ) * ((bg.edgeCount : ℝ) / (bg.B.card : ℝ))) ^ (1 + 1 / (256 * (t : ℝ) * (r : ℝ)))) :
    ∃ H : G.Subgraph, IsBalanced H.coe (64 * (500000 : ℝ) ^ 2) ∧
      (r : ℝ) + 1 ≤ (H.verts.ncard : ℝ) ∧
      ((r : ℝ) / 2) * (H.verts.ncard : ℝ) ≤ (H.edgeSet.ncard : ℝ) := by
  set L : ℝ := Real.log (n : ℝ)
  set LL : ℝ := Real.log L
  set ε : ℝ := 1 / (256 * (t : ℝ) * (r : ℝ))
  set dA : ℝ := (bg.edgeCount : ℝ) / (bg.A.card : ℝ)
  set dB : ℝ := (bg.edgeCount : ℝ) / (bg.B.card : ℝ)
  have htR : (100 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hrR : (10000 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hK1R : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_pos
  have hL_pos : 0 < L := by linarith only [hL_ge_10e12]
  have hdA_ge1 : (1 : ℝ) ≤ dA := hdB_ge1.trans hdle
  have hlog_dB : Real.log dB ≤ 2000 * (t : ℝ) * (r : ℝ) * LL :=
    (Real.log_le_log (by linarith only [hdB_ge1]) hdle).trans hCaseA
  have hε_le1 : ε ≤ 1 := by
    dsimp only [ε]; rw [div_le_one (by positivity)]; nlinarith only [htR, hrR]
  have hratio_ub : ∀ x : ℝ, 1 ≤ x → Real.log x ≤ 2000 * (t : ℝ) * (r : ℝ) * LL →
      (8 * (K : ℝ) * x) ^ (1 + ε) / x ≤ L ^ 9 := by
    intro x hx hlogx
    have hx_pos : 0 < x := by linarith only [hx]
    have hx_div : x ^ (1 + ε) / x = x ^ ε := by
      rw [Real.rpow_add hx_pos, Real.rpow_one, mul_div_cancel_left₀ _ hx_pos.ne']
    rw [Real.mul_rpow (by positivity) hx_pos.le, mul_div_assoc, hx_div]
    have h8K_pow : (8 * (K : ℝ)) ^ (1 + ε) ≤ L := by
      have hK1 : (1 : ℝ) ≤ 8 * (K : ℝ) := by linarith only [hK1R]
      calc (8 * (K : ℝ)) ^ (1 + ε) ≤ (8 * (K : ℝ)) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hK1 (by linarith only [hε_le1])
        _ ≤ (√L) ^ (2 : ℝ) := Real.rpow_le_rpow (by linarith only [hK1]) h8K_le (by norm_num)
        _ = L := by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.sq_sqrt hL_pos.le]
    have hx_pow : x ^ ε ≤ L ^ 8 := by
      have hmul : ε * Real.log x ≤ 8 * LL := by
        have h1 := mul_le_mul_of_nonneg_left hlogx (show (0 : ℝ) ≤ ε by positivity)
        have h2 : ε * (2000 * (t : ℝ) * (r : ℝ) * LL) = (2000 / 256 : ℝ) * LL := by
          dsimp only [ε]
          rw [one_div_mul_eq_div, div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by norm_num)]
          ring
        linarith only [h1, h2, hLL_ge32]
      calc x ^ ε = Real.exp (ε * Real.log x) := by rw [mul_comm, Real.rpow_def_of_pos hx_pos]
        _ ≤ Real.exp (8 * LL) := Real.exp_le_exp.mpr hmul
        _ = L ^ 8 := by rw [show (8 : ℝ) * LL = ((8 : ℕ) : ℝ) * Real.log L by dsimp only [LL]; norm_num,
              Real.exp_nat_mul, Real.exp_log hL_pos]
    calc (8 * (K : ℝ)) ^ (1 + ε) * x ^ ε ≤ L * L ^ 8 := mul_le_mul h8K_pow hx_pow (by positivity) hL_pos.le
      _ = L ^ 9 := by ring
  obtain ⟨qB, hqB1, hqB_gt, hqB_le⟩ := exists_pow_two_gt (x := 2 * L ^ 9) (by
    have : (1 : ℝ) ≤ L ^ 9 := one_le_pow₀ (by linarith only [hL_ge_10e12]); linarith only [this])
  have hlog2 : (69 / 100 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith only [this]
  have hqB_le_15LL : (qB : ℝ) ≤ 15 * LL := by
    have hlog_eq : Real.log (2 * L ^ 9) = Real.log 2 + 9 * LL := by
      rw [Real.log_mul (by norm_num) (pow_ne_zero 9 hL_pos.ne'), Real.log_pow]; dsimp only [LL]; ring
    rw [hlog_eq] at hqB_le
    have hdiv : (Real.log 2 + 9 * LL) / Real.log 2 ≤ 1 + 14 * LL := by
      rw [add_div, div_self (by linarith only [hlog2] : Real.log 2 ≠ 0)]
      have h9 : 9 * LL / Real.log 2 ≤ 14 * LL := by
        rw [div_le_iff₀ (by linarith only [hlog2])]; nlinarith only [hlog2, hLL_ge32]
      linarith only [h9]
    linarith only [hqB_le, hdiv, hLL_ge32]
  obtain ⟨qA, hqA1, hqA_gt, hqA_le⟩ := exists_pow_two_gt (x := 4 * (qB : ℝ) * L ^ 9) (by
    have hqB1R : (1 : ℝ) ≤ (qB : ℝ) := by exact_mod_cast hqB1
    have hL9 : (1 : ℝ) ≤ L ^ 9 := one_le_pow₀ (by linarith only [hL_ge_10e12])
    nlinarith only [hqB1R, hL9])
  have hqA_le_16LL : (qA : ℝ) ≤ 16 * LL := by
    have h4qB_le_L : 4 * (qB : ℝ) ≤ L := by
      have hLL_le_L4 : LL ≤ 4 * L ^ (1 / 4 : ℝ) := by
        have := log_le_rpow_div_self hL_pos (by norm_num : (0 : ℝ) < 1 / 4); linarith only [this]
      have hL14_ge : (240 : ℝ) ≤ L ^ (3 / 4 : ℝ) := by
        have h1 : (240 : ℝ) ≤ (10 ^ 12 : ℝ) ^ (3 / 4 : ℝ) := by
          have hpow : ((10 ^ 12 : ℝ) ^ (3 / 4 : ℝ)) ^ 4 = (10 ^ 12 : ℝ) ^ 3 := by
            rw [← Real.rpow_natCast ((10 ^ 12 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
            norm_num
          exact (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by norm_num : 4 ≠ 0)).mp
            (by rw [hpow]; norm_num)
        exact h1.trans (Real.rpow_le_rpow (by norm_num) hL_ge_10e12 (by norm_num))
      have h60 : 60 * LL ≤ L := by
        calc 60 * LL ≤ 60 * (4 * L ^ (1 / 4 : ℝ)) := by linarith only [hLL_le_L4]
          _ = 240 * L ^ (1 / 4 : ℝ) := by ring
          _ ≤ L ^ (3 / 4 : ℝ) * L ^ (1 / 4 : ℝ) := by gcongr
          _ = L := by rw [← Real.rpow_add hL_pos]; norm_num
      linarith only [hqB_le_15LL, h60]
    have hlog_le : Real.log (4 * (qB : ℝ) * L ^ 9) ≤ 10 * LL := by
      have h1 : 4 * (qB : ℝ) * L ^ 9 ≤ L ^ 10 := by
        calc 4 * (qB : ℝ) * L ^ 9 ≤ L * L ^ 9 := by gcongr
          _ = L ^ 10 := by ring
      calc Real.log (4 * (qB : ℝ) * L ^ 9) ≤ Real.log (L ^ 10) := Real.log_le_log (by positivity) h1
        _ = 10 * LL := by rw [Real.log_pow]; dsimp only [LL]; ring
    have hdiv : Real.log (4 * (qB : ℝ) * L ^ 9) / Real.log 2 ≤ 15 * LL := by
      rw [div_le_iff₀ (by linarith only [hlog2])]
      have h10 : 10 * LL ≤ 15 * LL * Real.log 2 := by nlinarith only [hlog2, hLL_ge32]
      linarith only [hlog_le, h10]
    linarith only [hqA_le, hdiv, hLL_ge32]
  have hqB_cond : 2 * ((8 * (K : ℝ) * dB) ^ (1 + ε) / dB) < (2 : ℝ) ^ qB :=
    lt_of_le_of_lt (by linarith only [hratio_ub dB hdB_ge1 hlog_dB]) hqB_gt
  have hqA_cond : 4 * (qB : ℝ) * ((8 * (K : ℝ) * dA) ^ (1 + ε) / dA) < (2 : ℝ) ^ qA :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hratio_ub dA hdA_ge1 hCaseA) (by positivity)) hqA_gt
  obtain ⟨H, hbal, hverts, hedgesH⟩ :=
    janzer_double_bucket_reg bg he hdle hdegA hdegB hqB1 hqA1 hqB_cond hqA_cond
  have hdout_ge : 16 * (r : ℝ) ≤ dB / (32 * (qA : ℝ) * max (qA : ℝ) (qB : ℝ)) := by
    have hmax_le : max (qA : ℝ) (qB : ℝ) ≤ 16 * LL := max_le hqA_le_16LL (by linarith only [hqB_le_15LL, hLL_ge32])
    have h32_le : 32 * (qA : ℝ) * max (qA : ℝ) (qB : ℝ) ≤ 8192 * LL ^ 2 := by
      have h1 : (qA : ℝ) * max (qA : ℝ) (qB : ℝ) ≤ (16 * LL) * (16 * LL) :=
        mul_le_mul hqA_le_16LL hmax_le (by positivity) (by positivity)
      linarith only [h1]
    have hLL_r2 : (r : ℝ) ^ 2 * LL ^ 3 ≤ (1 / ((10 ^ 6 : ℝ) * (t : ℝ))) ^ 2 * L := by
      have h1 : (r : ℝ) * LL ^ (3 / 2 : ℝ) ≤ (1 / ((10 ^ 6 : ℝ) * (t : ℝ))) * √L :=
        (le_div_iff₀ (Real.rpow_pos_of_pos (by linarith only [hLL_ge32]) _)).mp hr_ub
      have hsq := pow_le_pow_left₀ (by positivity) h1 2
      rw [mul_pow, mul_pow, Real.sq_sqrt hL_pos.le, ← Real.rpow_natCast (LL ^ _),
        ← Real.rpow_mul (by linarith only [hLL_ge32])] at hsq
      have h3 : (3 / 2 : ℝ) * (2 : ℕ) = ((3 : ℕ) : ℝ) := by norm_num
      rw [h3, Real.rpow_natCast] at hsq; exact hsq
    have hprod : 16 * (r : ℝ) * (8192 * LL ^ 2) * (16 * (K : ℝ)) ≤ L := by
      have h1 : 16 * (r : ℝ) * (8192 * LL ^ 2) * (16 * (K : ℝ)) ≤
          16 * (r : ℝ) * (8192 * LL ^ 2) * (16 * (1025 * (t : ℝ) * (r : ℝ) * LL)) := by gcongr
      have h2 : 16 * (r : ℝ) * (8192 * LL ^ 2) * (16 * (1025 * (t : ℝ) * (r : ℝ) * LL)) =
          2149580800 * (t : ℝ) * ((r : ℝ) ^ 2 * LL ^ 3) := by ring
      have h3 : 2149580800 * (t : ℝ) * ((1 / ((10 ^ 6 : ℝ) * (t : ℝ))) ^ 2 * L) =
          (2149580800 / (10 ^ 12 * (t : ℝ))) * L := by
        rw [div_pow, one_pow, mul_pow, ← mul_assoc, mul_div_assoc', mul_one,
          div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity)]
        ring
      have h4 : 2149580800 / (10 ^ 12 * (t : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith only [htR]
      have h5 : 2149580800 * (t : ℝ) * ((r : ℝ) ^ 2 * LL ^ 3) ≤
          2149580800 * (t : ℝ) * ((1 / ((10 ^ 6 : ℝ) * (t : ℝ))) ^ 2 * L) :=
        mul_le_mul_of_nonneg_left hLL_r2 (by positivity)
      have h6 : (2149580800 / (10 ^ 12 * (t : ℝ))) * L ≤ 1 * L := mul_le_mul_of_nonneg_right h4 hL_pos.le
      linarith only [h1, h2, h3, h5, h6]
    have h1 : 16 * (r : ℝ) * (8192 * LL ^ 2) ≤ dB :=
      ((le_div_iff₀ (by positivity)).mpr hprod).trans hdB_lo
    have h2 : 16 * (r : ℝ) * (32 * (qA : ℝ) * max (qA : ℝ) (qB : ℝ)) ≤ dB := by
      have := mul_le_mul_of_nonneg_left h32_le (show (0 : ℝ) ≤ 16 * (r : ℝ) by positivity)
      linarith only [this, h1]
    exact (le_div_iff₀ (by positivity)).mpr h2
  refine ⟨H, hbal, by linarith only [hdout_ge, hverts, hrR], ?_⟩
  exact (mul_le_mul_of_nonneg_right (by linarith only [hdout_ge]) (Nat.cast_nonneg _)).trans hedgesH

open scoped Classical in
/-- Case B1 assembly: when `dB ≥ 4 * 10^4 * r * L^2`, double dyadic bucketing with the trivial
    degree bound `n` + Theorem A yields a `D_reg`-balanced subgraph with `≥ r + 1` vertices
    and `≥ (r / 2) * |V|` edges. -/
private lemma janzer_case_B1 {n r : ℕ} {G : SimpleGraph (Fin n)} (bg : BipSub G)
    (he : 0 < bg.edgeCount) (hr : 10000 ≤ r)
    (hn : Real.exp (Real.exp 32) ≤ (n : ℝ))
    (hL_ge_10e12 : (10 ^ 12 : ℝ) ≤ Real.log (n : ℝ))
    (hdle : (bg.edgeCount : ℝ) / (bg.B.card : ℝ) ≤ (bg.edgeCount : ℝ) / (bg.A.card : ℝ))
    (hdB_ge1 : (1 : ℝ) ≤ (bg.edgeCount : ℝ) / (bg.B.card : ℝ))
    (hCaseB1 : 4 * 10 ^ 4 * (r : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ (bg.edgeCount : ℝ) / (bg.B.card : ℝ)) :
    ∃ H : G.Subgraph, IsBalanced H.coe (64 * (500000 : ℝ) ^ 2) ∧
      (r : ℝ) + 1 ≤ (H.verts.ncard : ℝ) ∧
      ((r : ℝ) / 2) * (H.verts.ncard : ℝ) ≤ (H.edgeSet.ncard : ℝ) := by
  set L : ℝ := Real.log (n : ℝ)
  set dA : ℝ := (bg.edgeCount : ℝ) / (bg.A.card : ℝ)
  set dB : ℝ := (bg.edgeCount : ℝ) / (bg.B.card : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hn
  have hL_pos : 0 < L := by linarith only [hL_ge_10e12]
  have hdA_ge1 : (1 : ℝ) ≤ dA := hdB_ge1.trans hdle
  have hrR : (10000 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hdegA_n : ∀ u ∈ bg.A, (bg.degA u : ℝ) ≤ (n : ℝ) := fun u _ => by
    unfold BipSub.degA
    exact_mod_cast (by simpa [Fintype.card_fin] using Finset.card_le_univ (bg.B.filter (bg.H.Adj u)))
  have hdegB_n : ∀ v ∈ bg.B, (bg.degB v : ℝ) ≤ (n : ℝ) := fun v _ => by
    unfold BipSub.degB
    exact_mod_cast (by simpa [Fintype.card_fin] using Finset.card_le_univ (bg.A.filter (bg.H.Adj v)))
  have h1_le_n : (1 : ℝ) ≤ (n : ℝ) := (Real.one_le_exp (Real.exp_pos 32).le).trans hn
  obtain ⟨qB, hqB1, hqB_gt, hqB_le⟩ := exists_pow_two_gt (x := 2 * (n : ℝ)) (by linarith only [h1_le_n])
  have hlog2 : (69 / 100 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith only [this]
  have hqB_le_3L : (qB : ℝ) ≤ 3 * L := by
    rw [Real.log_mul (by norm_num) hn_pos.ne'] at hqB_le
    have hdiv : (Real.log 2 + L) / Real.log 2 ≤ 1 + 2 * L := by
      rw [add_div, div_self (by linarith only [hlog2] : Real.log 2 ≠ 0)]
      have hL2 : L / Real.log 2 ≤ 2 * L := by
        rw [div_le_iff₀ (by linarith only [hlog2])]; nlinarith only [hlog2, hL_pos]
      linarith only [hL2]
    linarith only [hqB_le, hdiv, hL_ge_10e12]
  obtain ⟨qA, hqA1, hqA_gt, hqA_le⟩ := exists_pow_two_gt (x := 4 * (qB : ℝ) * (n : ℝ)) (by
    have hqB1R : (1 : ℝ) ≤ (qB : ℝ) := by exact_mod_cast hqB1
    nlinarith only [hqB1R, h1_le_n])
  have hqA_le_4L : (qA : ℝ) ≤ 4 * L := by
    have h12L_le_n : 12 * L ≤ (n : ℝ) := by
      have h1 : 12 * L ≤ Real.exp L := by
        have hsum := Real.sum_le_exp_of_nonneg hL_pos.le 3
        simp [Finset.sum_range_succ, Nat.factorial] at hsum
        nlinarith only [hsum, hL_ge_10e12]
      rwa [Real.exp_log hn_pos] at h1
    have hprod_le : 4 * (qB : ℝ) * (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      have h4q : 4 * (qB : ℝ) ≤ (n : ℝ) := by linarith only [hqB_le_3L, h12L_le_n]
      nlinarith only [h4q, hn_pos]
    have hlog_le : Real.log (4 * (qB : ℝ) * (n : ℝ)) ≤ 2 * L := by
      calc Real.log (4 * (qB : ℝ) * (n : ℝ)) ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log (by positivity) hprod_le
        _ = 2 * L := by rw [Real.log_pow]; dsimp only [L]; ring
    have hdiv : Real.log (4 * (qB : ℝ) * (n : ℝ)) / Real.log 2 ≤ 3 * L := by
      rw [div_le_iff₀ (by linarith only [hlog2])]
      have h2L : 2 * L ≤ 3 * L * Real.log 2 := by nlinarith only [hlog2, hL_pos]
      linarith only [hlog_le, h2L]
    linarith only [hqA_le, hdiv, hL_ge_10e12]
  have hqB_cond : 2 * ((n : ℝ) / dB) < (2 : ℝ) ^ qB :=
    lt_of_le_of_lt (by linarith only [div_le_self hn_pos.le hdB_ge1]) hqB_gt
  have hqA_cond : 4 * (qB : ℝ) * ((n : ℝ) / dA) < (2 : ℝ) ^ qA :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (div_le_self hn_pos.le hdA_ge1) (by positivity)) hqA_gt
  obtain ⟨H, hbal, hverts, hedgesH⟩ :=
    janzer_double_bucket_reg bg he hdle hdegA_n hdegB_n hqB1 hqA1 hqB_cond hqA_cond
  have hdout_ge : 16 * (r : ℝ) ≤ dB / (32 * (qA : ℝ) * max (qA : ℝ) (qB : ℝ)) := by
    have hmax_le : max (qA : ℝ) (qB : ℝ) ≤ 4 * L := max_le hqA_le_4L (by linarith only [hqB_le_3L, hL_pos])
    have h32_le : 32 * (qA : ℝ) * max (qA : ℝ) (qB : ℝ) ≤ 512 * L ^ 2 := by
      have h1 := mul_le_mul hqA_le_4L hmax_le (by positivity) (by positivity)
      linarith only [h1]
    have hmul : 16 * (r : ℝ) * (32 * (qA : ℝ) * max (qA : ℝ) (qB : ℝ)) ≤ dB := by
      have h1 := mul_le_mul_of_nonneg_left h32_le (show (0 : ℝ) ≤ 16 * (r : ℝ) by positivity)
      have h2 : 16 * (r : ℝ) * (512 * L ^ 2) = 8192 * (r : ℝ) * L ^ 2 := by ring
      have h3 : (0 : ℝ) ≤ (r : ℝ) * L ^ 2 := by positivity
      linarith only [h1, h2, h3, hCaseB1]
    exact (le_div_iff₀ (by positivity)).mpr hmul
  refine ⟨H, hbal, by linarith only [hdout_ge, hverts, hrR], ?_⟩
  exact (mul_le_mul_of_nonneg_right (by linarith only [hdout_ge]) (Nat.cast_nonneg _)).trans hedgesH

open scoped Classical in
/-- Janzer and Sudakov [JaSu23] have proved that, for any $k$, if $n$ is sufficiently large then
any graph on $n$ vertices with at least $n\log n$ edges contains a $O(1)$-balanced subgraph on
$m\geq k$ vertices with $\gg_k \frac{\sqrt{\log m}}{(\log\log m)^{3/2}}m$ many edges. -/
theorem erdos_803.variants.janzer_sudakov :
    ∃ D : ℝ, ∀ k : ℕ, ∃ c > 0, ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
      (n : ℝ) * log n ≤ G.edgeSet.ncard →
        ∃ H : G.Subgraph, k ≤ H.verts.ncard ∧ IsBalanced H.coe D ∧
          c * (√(log H.verts.ncard) / (log (log H.verts.ncard)) ^ (3 / 2 : ℝ)) *
            H.verts.ncard ≤ H.edgeSet.ncard := by
  refine ⟨64 * (500000 : ℝ) ^ 2, fun k => ?_⟩
  set t : ℕ := max k 100
  have ht100 : 100 ≤ t := le_max_right k 100
  have hkt : k ≤ t := le_max_left k 100
  have htR : (100 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht100
  set c1 : ℝ := 1 / ((10 ^ 6 : ℝ) * (t : ℝ))
  have hc1_pos : 0 < c1 := by positivity
  set c : ℝ := min (1 / 2 : ℝ) (c1 / 64)
  refine ⟨c, lt_min (by norm_num) (by positivity), ?_⟩
  have h_tendsto_nat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h_tendsto_log : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp h_tendsto_nat
  have h_tendsto_ll : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp h_tendsto_log
  have h_ev_n : ∀ᶠ n : ℕ in atTop, Real.exp (Real.exp 32) ≤ (n : ℝ) :=
    h_tendsto_nat.eventually_ge_atTop (Real.exp (Real.exp 32))
  have h_ev_ll : ∀ᶠ n : ℕ in atTop, (10 ^ 8 : ℝ) * (t : ℝ) ^ 2 ≤ Real.log (Real.log (n : ℝ)) :=
    h_tendsto_ll.eventually_ge_atTop ((10 ^ 8 : ℝ) * (t : ℝ) ^ 2)
  have h_ev_f : ∀ᶠ n : ℕ in atTop,
      max (1000 * (t : ℝ)) 10000 ≤
        c1 * √(Real.log (n : ℝ)) / (Real.log (Real.log (n : ℝ))) ^ (3 / 2 : ℝ) := by
    have h_l14 : Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ (1 / 4 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp h_tendsto_log
    have h_ev_l14 : ∀ᶠ n : ℕ in atTop,
        (15 / c1) * max (1000 * (t : ℝ)) 10000 ≤ (Real.log (n : ℝ)) ^ (1 / 4 : ℝ) :=
      h_l14.eventually_ge_atTop ((15 / c1) * max (1000 * (t : ℝ)) 10000)
    filter_upwards [h_ev_n, h_ev_l14] with n hn hl14
    have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hn
    have hL_e32 : Real.exp 32 ≤ Real.log (n : ℝ) := (Real.le_log_iff_exp_le hn_pos).mpr hn
    have hL_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le (Real.exp_pos 32) hL_e32
    have hLL_ge32 : (32 : ℝ) ≤ Real.log (Real.log (n : ℝ)) := (Real.le_log_iff_exp_le hL_pos).mpr hL_e32
    have hLL_bd : Real.log (Real.log (n : ℝ)) ≤ 6 * (Real.log (n : ℝ)) ^ (1 / 6 : ℝ) := by
      have := log_le_rpow_div_self hL_pos (by norm_num : (0 : ℝ) < 1 / 6)
      linarith only [this]
    have hLL32_bd : (Real.log (Real.log (n : ℝ))) ^ (3 / 2 : ℝ) ≤ 15 * (Real.log (n : ℝ)) ^ (1 / 4 : ℝ) := by
      calc
        (Real.log (Real.log (n : ℝ))) ^ (3 / 2 : ℝ)
          ≤ (6 * (Real.log (n : ℝ)) ^ (1 / 6 : ℝ)) ^ (3 / 2 : ℝ) :=
            Real.rpow_le_rpow (by linarith only [hLL_ge32]) hLL_bd (by norm_num)
        _ = (6 : ℝ) ^ (3 / 2 : ℝ) * ((Real.log (n : ℝ)) ^ (1 / 6 : ℝ)) ^ (3 / 2 : ℝ) :=
            Real.mul_rpow (by norm_num) (by positivity)
        _ ≤ 15 * (Real.log (n : ℝ)) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_mul hL_pos.le]
            have h6 : (6 : ℝ) ^ (3 / 2 : ℝ) ≤ 15 := by
              have hsq : ((6 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 ≤ 15 ^ 2 := by
                rw [← Real.rpow_natCast ((6 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
                norm_num
              nlinarith only [hsq, Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 6) (3 / 2 : ℝ)]
            have hexp : (1 / 6 : ℝ) * (3 / 2 : ℝ) = (1 / 4 : ℝ) := by norm_num
            rw [hexp]; gcongr
    rw [le_div_iff₀ (Real.rpow_pos_of_pos (by linarith only [hLL_ge32]) _)]
    have hsq_eq : √(Real.log (n : ℝ)) = (Real.log (n : ℝ)) ^ (1 / 4 : ℝ) * (Real.log (n : ℝ)) ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hL_pos]; norm_num
    have hmul : max (1000 * (t : ℝ)) 10000 * 15 ≤ c1 * (Real.log (n : ℝ)) ^ (1 / 4 : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hl14 hc1_pos.le
      have hL_eq : c1 * ((15 / c1) * max (1000 * (t : ℝ)) 10000) = max (1000 * (t : ℝ)) 10000 * 15 := by
        field_simp [hc1_pos.ne']
      linarith only [h1, hL_eq]
    calc
      max (1000 * (t : ℝ)) 10000 * (Real.log (Real.log (n : ℝ))) ^ (3 / 2 : ℝ)
        ≤ max (1000 * (t : ℝ)) 10000 * (15 * (Real.log (n : ℝ)) ^ (1 / 4 : ℝ)) := by gcongr
      _ = (max (1000 * (t : ℝ)) 10000 * 15) * (Real.log (n : ℝ)) ^ (1 / 4 : ℝ) := by ring
      _ ≤ (c1 * (Real.log (n : ℝ)) ^ (1 / 4 : ℝ)) * (Real.log (n : ℝ)) ^ (1 / 4 : ℝ) := by gcongr
      _ = c1 * √(Real.log (n : ℝ)) := by rw [hsq_eq]; ring
  filter_upwards [h_ev_n, h_ev_ll, h_ev_f] with n hn hLL_t2 hf_ge G hedges
  -- Case 1: G contains K_{t,t}
  by_cases hktt : HasKtt G t
  · exact janzer_ktt_case ht100 hkt (by norm_num) (le_min (by norm_num) (by positivity))
      (min_le_left _ _) hktt
  -- Case 2: G is K_{t,t}-free
  set L : ℝ := Real.log (n : ℝ)
  set LL : ℝ := Real.log L
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hn
  have hL_e32 : Real.exp 32 ≤ L := (Real.le_log_iff_exp_le hn_pos).mpr hn
  have hL_pos : 0 < L := lt_of_lt_of_le (Real.exp_pos 32) hL_e32
  have hLL_ge32 : (32 : ℝ) ≤ LL := (Real.le_log_iff_exp_le hL_pos).mpr hL_e32
  have hL_ge_10e12 : (10 ^ 12 : ℝ) ≤ L := by
    have he1 : (27 / 10 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith only [this]
    have h1 : (10 ^ 12 : ℝ) ≤ (27 / 10 : ℝ) ^ 32 := by norm_num
    have h2 : (27 / 10 : ℝ) ^ 32 ≤ Real.exp 32 := by
      calc (27 / 10 : ℝ) ^ 32 ≤ (Real.exp 1) ^ 32 := pow_le_pow_left₀ (by norm_num) he1 32
        _ = Real.exp ((32 : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul 1 32).symm
        _ = Real.exp 32 := by norm_num
    exact h1.trans (h2.trans hL_e32)
  set r : ℕ := Nat.floor (c1 * √L / LL ^ (3 / 2 : ℝ))
  have hr_le : (r : ℝ) ≤ c1 * √L / LL ^ (3 / 2 : ℝ) := Nat.floor_le (by positivity)
  have hr_ge_half : (c1 / 2) * (√L / LL ^ (3 / 2 : ℝ)) ≤ (r : ℝ) := by
    have hlt := Nat.lt_floor_add_one (c1 * √L / LL ^ (3 / 2 : ℝ))
    have hf10000 : (10000 : ℝ) ≤ c1 * √L / LL ^ (3 / 2 : ℝ) := (le_max_right _ _).trans hf_ge
    have h1 : (1 / 2 : ℝ) * (c1 * √L / LL ^ (3 / 2 : ℝ)) ≤ (r : ℝ) := by linarith only [hlt, hf10000]
    have h2 : (c1 / 2) * (√L / LL ^ (3 / 2 : ℝ)) = (1 / 2 : ℝ) * (c1 * √L / LL ^ (3 / 2 : ℝ)) := by ring
    linarith only [h1, h2]
  have hr10000 : 10000 ≤ r := Nat.le_floor ((le_max_right _ _).trans hf_ge)
  have hrR : (10000 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr10000
  have hkt_r : t ≤ r := by
    have h1 : (t : ℝ) ≤ c1 * √L / LL ^ (3 / 2 : ℝ) := by
      have := (le_max_left (1000 * (t : ℝ)) 10000).trans hf_ge; linarith only [this, htR]
    exact Nat.le_floor h1
  -- Helper: any D-balanced subgraph with ≥ r + 1 vertices and ≥ (r / 2) * |V| edges finishes!
  have hfinish : ∀ H : G.Subgraph, IsBalanced H.coe (64 * (500000 : ℝ) ^ 2) →
      (r : ℝ) + 1 ≤ (H.verts.ncard : ℝ) →
      ((r : ℝ) / 2) * (H.verts.ncard : ℝ) ≤ (H.edgeSet.ncard : ℝ) →
      ∃ H' : G.Subgraph, k ≤ H'.verts.ncard ∧ IsBalanced H'.coe (64 * (500000 : ℝ) ^ 2) ∧
        c * (√(Real.log H'.verts.ncard) / (Real.log (Real.log H'.verts.ncard)) ^ (3 / 2 : ℝ)) *
          H'.verts.ncard ≤ H'.edgeSet.ncard := by
    intro H hbal hverts hedgesH
    have hm_ge_r : r ≤ H.verts.ncard := by
      have : (r : ℝ) ≤ (H.verts.ncard : ℝ) := by linarith only [hverts]
      exact_mod_cast this
    have hm_ge_100 : 100 ≤ H.verts.ncard := by omega
    have hm_le_n : H.verts.ncard ≤ n := by
      have h1 : H.verts.ncard ≤ (Set.univ : Set (Fin n)).ncard := Set.ncard_le_ncard (Set.subset_univ _)
      simpa [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] using h1
    have hf_mono := janzer_f_le_of_le hm_ge_100 hm_le_n hn
    have hc_le : c ≤ c1 / 64 := min_le_right _ _
    have h1 : c * (√(Real.log (H.verts.ncard : ℝ)) / (Real.log (Real.log (H.verts.ncard : ℝ))) ^ (3 / 2 : ℝ)) ≤
        (r : ℝ) / 2 := by
      have h2 : c * (√L / LL ^ (3 / 2 : ℝ)) ≤ (r : ℝ) / 2 := by
        have h3 : c * (√L / LL ^ (3 / 2 : ℝ)) ≤ (c1 / 64) * (√L / LL ^ (3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right hc_le (div_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (by linarith only [hLL_ge32]) _))
        have h4 : (0 : ℝ) ≤ c1 * (√L / LL ^ (3 / 2 : ℝ)) := by positivity
        linarith only [h3, hr_ge_half, h4]
      have hc0 : 0 ≤ c := le_min (by norm_num) (by positivity)
      exact (mul_le_mul_of_nonneg_left hf_mono hc0).trans h2
    refine ⟨H, by omega, hbal, ?_⟩
    exact (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)).trans hedgesH
  -- Core + double-exponential bucketing
  have hn_e4 : Real.exp (Real.exp 4) ≤ (n : ℝ) :=
    (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (by norm_num))).trans hn
  set ε : ℝ := 1 / (256 * (t : ℝ) * (r : ℝ))
  set K : ℕ := Nat.ceil ((4 / ε) * LL) + 1
  obtain ⟨bg, he, hdle, hdB_lo, hdegA, hdegB⟩ :=
    janzer_core_and_double_exp_bucket G (by omega : 2 ≤ t) (by omega : 1 ≤ r) hn_e4 hedges
  have hK_pos : 0 < K := by dsimp only [K]; omega
  have hK_le : (K : ℝ) ≤ 1025 * (t : ℝ) * (r : ℝ) * LL := by
    have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (4 / ε) * LL by positivity)
    have h4ε : (4 / ε) * LL = 1024 * (t : ℝ) * (r : ℝ) * LL := by
      dsimp only [ε]; field_simp [(show (0 : ℝ) < (t : ℝ) by linarith only [htR]).ne',
        (show (0 : ℝ) < (r : ℝ) by linarith only [hrR]).ne']
      all_goals ring
    have htrLL : (2 : ℝ) ≤ (t : ℝ) * (r : ℝ) * LL := by
      have h1 : (1 : ℝ) ≤ (t : ℝ) * (r : ℝ) := by nlinarith only [htR, hrR]
      nlinarith only [h1, hLL_ge32]
    dsimp only [K]; push_cast; linarith only [hlt, h4ε, htrLL]
  have h8K_le : 8 * (K : ℝ) ≤ √L := by
    have h1 : 8 * (K : ℝ) ≤ 8200 * (t : ℝ) * (r : ℝ) * LL := by linarith only [hK_le]
    have h2 : (r : ℝ) * LL ≤ c1 * √L := by
      have hLL1 : (1 : ℝ) ≤ LL ^ (1 / 2 : ℝ) := Real.one_le_rpow (by linarith only [hLL_ge32]) (by norm_num)
      have hpow : LL ^ (3 / 2 : ℝ) = LL * LL ^ (1 / 2 : ℝ) := by
        conv_lhs => rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num]
        rw [Real.rpow_add (by linarith only [hLL_ge32]), Real.rpow_one]
      have h3 : (r : ℝ) * LL * LL ^ (1 / 2 : ℝ) ≤ c1 * √L := by
        have := (le_div_iff₀ (Real.rpow_pos_of_pos (by linarith only [hLL_ge32]) _)).mp hr_le
        rw [hpow] at this; linarith only [this]
      have h4 : (r : ℝ) * LL ≤ (r : ℝ) * LL * LL ^ (1 / 2 : ℝ) := by
        simpa using mul_le_mul_of_nonneg_left hLL1 (show (0 : ℝ) ≤ (r : ℝ) * LL by positivity)
      exact h4.trans h3
    have h3 : 8200 * (t : ℝ) * (c1 * √L) = (8200 / 10 ^ 6 : ℝ) * √L := by
      dsimp only [c1]; field_simp [(show (0 : ℝ) < (t : ℝ) by linarith only [htR]).ne']
    have h4 : 8200 * (t : ℝ) * ((r : ℝ) * LL) ≤ (8200 / 10 ^ 6 : ℝ) * √L := by
      rw [← h3]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
    have hassoc : 8200 * (t : ℝ) * (r : ℝ) * LL = 8200 * (t : ℝ) * ((r : ℝ) * LL) := by ring
    linarith only [h1, hassoc, h4, Real.sqrt_nonneg L]
  set dA : ℝ := (bg.edgeCount : ℝ) / (bg.A.card : ℝ)
  set dB : ℝ := (bg.edgeCount : ℝ) / (bg.B.card : ℝ)
  have hdB_ge1 : (1 : ℝ) ≤ dB := by
    have hsq : (2 * √L) ^ 2 ≤ L ^ 2 := by rw [mul_pow, Real.sq_sqrt hL_pos.le]; nlinarith only [hL_ge_10e12]
    have h2sq : 2 * √L ≤ L := by nlinarith only [hsq, Real.sqrt_nonneg L, hL_pos]
    have h16K : 16 * (K : ℝ) ≤ L := by linarith only [h8K_le, h2sq]
    exact ((one_le_div (by positivity)).mpr h16K).trans hdB_lo
  -- Split into Case A, Case B1, Case B2
  by_cases hCaseA : Real.log dA ≤ 2000 * (t : ℝ) * (r : ℝ) * LL
  · obtain ⟨H, hbal, hverts, hedgesH⟩ :=
      janzer_case_A bg he ht100 hr10000 hK_pos hL_ge_10e12 hLL_ge32 h8K_le hK_le hr_le
        hdle hdB_lo hdB_ge1 hCaseA hdegA hdegB
    exact hfinish H hbal hverts hedgesH
  · push Not at hCaseA
    by_cases hCaseB1 : 4 * 10 ^ 4 * (r : ℝ) * L ^ 2 ≤ dB
    · obtain ⟨H, hbal, hverts, hedgesH⟩ :=
        janzer_case_B1 bg he hr10000 hn hL_ge_10e12 hdle hdB_ge1 hCaseB1
      exact hfinish H hbal hverts hedgesH
    · push Not at hCaseB1
      obtain ⟨H, hbal64, hverts, hedgesH⟩ :=
        janzer_case_B2 bg he ht100 hr10000 hktt hn hLL_t2 hK_pos h8K_le hK_le hr_le
          hdle hdB_lo hCaseB1.le hCaseA hdegA hdegB
      have hbalD : IsBalanced H.coe (64 * (500000 : ℝ) ^ 2) := by
        unfold SimpleGraph.IsBalanced at hbal64 ⊢
        have hmin0 : (0 : ℝ) ≤ (H.coe.minDegree : ℝ) := Nat.cast_nonneg _
        linarith only [hbal64, hmin0]
      exact hfinish H hbalD hverts hedgesH

end Erdos803
