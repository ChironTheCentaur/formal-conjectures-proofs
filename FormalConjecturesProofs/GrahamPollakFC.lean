module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.Order.Lattice.Nat

@[expose] public section

set_option autoImplicit false

open SimpleGraph Finset

namespace AlonSaksSeymourConjecture

variable {V : Type*} [Fintype V] [DecidableEq V]

def InBiclique (A B : Finset V) (u v : V) : Prop :=
  (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)

structure IsBicliquePartition (G : SimpleGraph V) (k : ℕ) (A B : Fin k → Finset V) : Prop where
  disjoint : ∀ i, Disjoint (A i) (B i)
  adj_iff : ∀ u v, G.Adj u v ↔ ∃ i, InBiclique (A i) (B i) u v
  unique : ∀ u v i j, InBiclique (A i) (B i) u v → InBiclique (A j) (B j) u v → i = j

noncomputable def bicliquePartitionNumber (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ A B : Fin k → Finset V, IsBicliquePartition G k A B}

private lemma exists_star_biclique_partition (n : ℕ) :
    ∃ A B : Fin (n - 1) → Finset (Fin n),
      IsBicliquePartition (completeGraph (Fin n)) (n - 1) A B := by
  let A : Fin (n - 1) → Finset (Fin n) := fun i => {⟨i.val, by omega⟩}
  let B : Fin (n - 1) → Finset (Fin n) := fun i => Finset.univ.filter (fun j : Fin n => i.val < j.val)
  refine ⟨A, B, ?_, ?_, ?_⟩
  · intro i
    simp [A, B]
  · intro u v
    constructor
    · intro huv
      have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨⟨u.val, by omega⟩, Or.inl ⟨?_, ?_⟩⟩
        · simp [A]
        · exact mem_filter.mpr ⟨mem_univ _, hlt⟩
      · refine ⟨⟨v.val, by omega⟩, Or.inr ⟨?_, ?_⟩⟩
        · exact mem_filter.mpr ⟨mem_univ _, hgt⟩
        · simp [A]
    · rintro ⟨i, (⟨hu, hv⟩ | ⟨hu, hv⟩)⟩
      · simp [A, B, Fin.ext_iff] at hu hv
        intro h
        subst h
        omega
      · simp [A, B, Fin.ext_iff] at hu hv
        intro h
        subst h
        omega
  · intro u v i j hi hj
    simp only [InBiclique, A, B, mem_singleton, mem_filter, mem_univ, true_and, Fin.ext_iff] at hi hj
    exact Fin.ext (by omega)

private lemma graham_pollak_lower_bound {n k : ℕ} {A B : Fin k → Finset (Fin n)}
    (hP : IsBicliquePartition (completeGraph (Fin n)) k A B) : n - 1 ≤ k := by
  by_contra hlt
  have hkn : k + 1 < n := by omega
  let L : (Fin n → ℝ) →ₗ[ℝ] (ℝ × (Fin k → ℝ)) :=
    { toFun := fun x => (∑ v : Fin n, x v, fun i : Fin k => ∑ v ∈ A i, x v)
      map_add' := fun x y => by
        ext
        · simp [Finset.sum_add_distrib]
        · simp [Finset.sum_add_distrib]
      map_smul' := fun r x => by
        ext
        · simp [Finset.mul_sum]
        · simp [Finset.mul_sum] }
  have hnot_inj : ¬ Function.Injective L := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_prod, Module.finrank_self, Module.finrank_pi, Module.finrank_pi,
      Fintype.card_fin, Fintype.card_fin] at hle
    omega
  unfold Function.Injective at hnot_inj
  push Not at hnot_inj
  rcases hnot_inj with ⟨y, z, hLyz, hyz⟩
  let x : Fin n → ℝ := y - z
  have hx_ne : x ≠ 0 := sub_ne_zero.mpr hyz
  have hLx : L x = 0 := by
    show L (y - z) = 0
    rw [map_sub, hLyz, sub_self]
  have hsum_all : ∑ v : Fin n, x v = 0 := congrArg Prod.fst hLx
  have hsum_A : ∀ i : Fin k, ∑ v ∈ A i, x v = 0 := fun i => congrFun (congrArg Prod.snd hLx) i
  have hdiag_add_off :
      (∑ u : Fin n, x u * x u) +
        ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, x p.1 * x p.2 = 0 := by
    have h1 : (∑ u : Fin n, x u) * (∑ v : Fin n, x v) = 0 := by rw [hsum_all, zero_mul]
    have h2 : (∑ u : Fin n, x u) * (∑ v : Fin n, x v) =
        ∑ p ∈ (Finset.univ : Finset (Fin n)) ×ˢ Finset.univ, x p.1 * x p.2 := by
      rw [Finset.sum_product, Finset.sum_mul_sum]
    rw [h2, ← Finset.diag_union_offDiag, Finset.sum_union (Finset.disjoint_diag_offDiag _)] at h1
    have hdiag :
        ∑ p ∈ (Finset.univ : Finset (Fin n)).diag, x p.1 * x p.2 = ∑ u : Fin n, x u * x u := by
      simp [Finset.diag]
    rw [hdiag] at h1
    exact h1
  let S : Fin k → Finset (Fin n × Fin n) := fun i => (A i ×ˢ B i) ∪ (B i ×ˢ A i)
  have hmem_S : ∀ i (p : Fin n × Fin n), p ∈ S i ↔ InBiclique (A i) (B i) p.1 p.2 := by
    intro i p
    simp [S, InBiclique]
  have hoff_eq : (Finset.univ : Finset (Fin n)).offDiag = Finset.univ.biUnion S := by
    ext p
    simp only [mem_offDiag, mem_univ, true_and, mem_biUnion, hmem_S]
    exact hP.adj_iff p.1 p.2
  have hpw : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin k))) S := by
    intro i _ j _ hij
    change Disjoint (S i) (S j)
    rw [Finset.disjoint_left]
    intro p hpi hpj
    exact hij (hP.unique p.1 p.2 i j ((hmem_S i p).mp hpi) ((hmem_S j p).mp hpj))
  have hoff_zero : ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, x p.1 * x p.2 = 0 := by
    rw [hoff_eq, Finset.sum_biUnion hpw]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hdisj : Disjoint (A i ×ˢ B i) (B i ×ˢ A i) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [mem_product] at hp1 hp2
      exact Finset.disjoint_left.mp (hP.disjoint i) hp1.1 hp2.1
    rw [Finset.sum_union hdisj, Finset.sum_product, Finset.sum_product,
      ← Finset.sum_mul_sum, ← Finset.sum_mul_sum, hsum_A i, zero_mul, mul_zero, add_zero]
  rw [hoff_zero, add_zero] at hdiag_add_off
  have hx_zero : x = 0 := by
    funext u
    exact (Finset.sum_mul_self_eq_zero_iff Finset.univ x).mp hdiag_add_off u (Finset.mem_univ u)
  exact hx_ne hx_zero

theorem alon_saks_seymour_conjecture.variants.graham_pollak (n : ℕ) :
    bicliquePartitionNumber (completeGraph (Fin n)) = n - 1 := by
  apply le_antisymm
  · exact Nat.sInf_le (exists_star_biclique_partition n)
  · refine le_csInf ⟨n - 1, exists_star_biclique_partition n⟩ ?_
    rintro k ⟨A, B, hP⟩
    exact graham_pollak_lower_bound hP

end AlonSaksSeymourConjecture

