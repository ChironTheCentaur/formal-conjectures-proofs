module

public import Mathlib
public import FormalConjecturesProofs.AsymptoticsDefs

@[expose] public section

open Filter Asymptotics

namespace Erdos1028

def imbalance (f : ℕ → ℕ → ℤ) (X : Finset ℕ) : ℤ :=
  |∑ x ∈ X, ∑ y ∈ X.filter (fun y => x < y), f x y|

noncomputable def H (n : ℕ) : ℕ :=
  sInf {m | ∃ f : ℕ → ℕ → ℤ, (∀ x y, f x y = 1 ∨ f x y = -1) ∧
    ∀ X ⊆ Finset.Icc 1 n, imbalance f X ≤ (m : ℤ)}

section Helpers

private def boolSign (b : Bool) : ℝ :=
  if b then 1 else -1

private lemma boolSign_mul_self (b : Bool) : boolSign b * boolSign b = 1 := by
  cases b <;> norm_num [boolSign]

private lemma boolSign_not (b : Bool) : boolSign (!b) = -boolSign b := by
  cases b <;> norm_num [boolSign]

private lemma H_set_nonempty (n : ℕ) :
    {m : ℕ | ∃ f : ℕ → ℕ → ℤ, (∀ x y, f x y = 1 ∨ f x y = -1) ∧
      ∀ X ⊆ Finset.Icc 1 n, imbalance f X ≤ (m : ℤ)}.Nonempty := by
  refine ⟨n * n, fun _ _ => 1, fun _ _ => Or.inl rfl, fun X hX => ?_⟩
  unfold imbalance
  have hnonneg : (0 : ℤ) ≤ ∑ x ∈ X, ∑ y ∈ X.filter (fun y => x < y), (1 : ℤ) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by decide
  rw [abs_of_nonneg hnonneg]
  have hcard : X.card ≤ n := by
    have h1 := Finset.card_le_card hX
    simpa using h1
  calc
    ∑ x ∈ X, ∑ y ∈ X.filter (fun y => x < y), (1 : ℤ)
        = ∑ x ∈ X, ((X.filter (fun y => x < y)).card : ℤ) := by simp
    _ ≤ ∑ _x ∈ X, (n : ℤ) := by
        refine Finset.sum_le_sum fun x _ => ?_
        exact_mod_cast (Finset.card_filter_le X (fun y => x < y)).trans hcard
    _ = (X.card : ℤ) * (n : ℤ) := by simp
    _ ≤ (n : ℤ) * (n : ℤ) := by
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by omega)
    _ = ((n * n : ℕ) : ℤ) := by push_cast; ring

/-! ### Part 1: Erdős–Spencer Lower Bound -/

private def signMat (n : ℕ) (f : ℕ → ℕ → ℤ) (i j : Fin n) : ℝ :=
  if i < j then (f (i.1 + 1) (j.1 + 1) : ℝ)
  else if j < i then (f (j.1 + 1) (i.1 + 1) : ℝ)
  else 0

private lemma signMat_symm (n : ℕ) (f : ℕ → ℕ → ℤ) (i j : Fin n) :
    signMat n f i j = signMat n f j i := by
  unfold signMat
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, lt_asymm h]
  · simp
  · simp [h, lt_asymm h]

private lemma signMat_self (n : ℕ) (f : ℕ → ℕ → ℤ) (i : Fin n) :
    signMat n f i i = 0 := by
  simp [signMat]

private lemma signMat_sq_of_ne (n : ℕ) (f : ℕ → ℕ → ℤ)
    (hf : ∀ x y, f x y = 1 ∨ f x y = -1) {i j : Fin n} (hij : i ≠ j) :
    (signMat n f i j) ^ 2 = 1 := by
  unfold signMat
  rcases lt_trichotomy i j with h | rfl | h
  · simp only [h, ↓reduceIte]
    rcases hf (i.1 + 1) (j.1 + 1) with h1 | h1 <;> simp [h1]
  · exact absurd rfl hij
  · simp only [lt_asymm h, ↓reduceIte, h]
    rcases hf (j.1 + 1) (i.1 + 1) with h1 | h1 <;> simp [h1]

private lemma sum_signMat_sq (n : ℕ) (f : ℕ → ℕ → ℤ)
    (hf : ∀ x y, f x y = 1 ∨ f x y = -1) (i : Fin n) :
    ∑ j : Fin n, (signMat n f i j) ^ 2 = (n : ℝ) - 1 := by
  have h1 : ∑ j : Fin n, (signMat n f i j) ^ 2 =
      (signMat n f i i) ^ 2 + ∑ j ∈ Finset.univ.erase i, (signMat n f i j) ^ 2 :=
    (Finset.add_sum_erase Finset.univ (fun j => (signMat n f i j) ^ 2) (Finset.mem_univ i)).symm
  rw [h1, signMat_self, zero_pow two_ne_zero, zero_add]
  have h2 : ∑ j ∈ Finset.univ.erase i, (signMat n f i j) ^ 2 =
      ∑ _j ∈ Finset.univ.erase i, (1 : ℝ) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    exact signMat_sq_of_ne n f hf (Finset.ne_of_mem_erase hj).symm
  rw [h2, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin]
  have hn : 1 ≤ n := Nat.succ_le_of_lt i.pos
  rw [Nat.cast_sub hn, Nat.cast_one]

private lemma sum_signMat_eq_two_mul_lt (n : ℕ) (f : ℕ → ℕ → ℤ) (U : Finset (Fin n)) :
    ∑ i ∈ U, ∑ j ∈ U, signMat n f i j =
      2 * ∑ i ∈ U, ∑ j ∈ U.filter (fun j => i < j), (f (i.1 + 1) (j.1 + 1) : ℝ) := by
  have hrow : ∀ i ∈ U, ∑ j ∈ U, signMat n f i j =
      ∑ j ∈ U.filter (fun j => i < j), signMat n f i j +
      ∑ j ∈ U.filter (fun j => j < i), signMat n f i j := by
    intro i _
    rw [← Finset.sum_filter_add_sum_filter_not U (fun j => i < j)]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not (U.filter (fun j => ¬ i < j)) (fun j => j < i)]
    have hzero : ∑ j ∈ (U.filter (fun j => ¬ i < j)).filter (fun j => ¬ j < i),
        signMat n f i j = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      simp only [Finset.mem_filter] at hj
      have heq : i = j := le_antisymm (not_lt.mp hj.2) (not_lt.mp hj.1.2)
      rw [heq, signMat_self]
    rw [hzero, add_zero]
    congr 1
    ext j
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hjU, _⟩, hji⟩; exact ⟨hjU, hji⟩
    · rintro ⟨hjU, hji⟩; exact ⟨⟨hjU, lt_asymm hji⟩, hji⟩
  rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib]
  have hswap : ∑ i ∈ U, ∑ j ∈ U.filter (fun j => j < i), signMat n f i j =
      ∑ i ∈ U, ∑ j ∈ U.filter (fun j => i < j), signMat n f i j := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    by_cases h : j < i
    · simp [h, signMat_symm]
    · simp [h]
  rw [hswap, ← two_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
  simp only [Finset.mem_filter] at hj
  simp [signMat, hj.2]

private lemma abs_sum_signMat_diag_le (n : ℕ) (f : ℕ → ℕ → ℤ) (m : ℕ)
    (hm : ∀ X ⊆ Finset.Icc 1 n, imbalance f X ≤ (m : ℤ)) (U : Finset (Fin n)) :
    |∑ i ∈ U, ∑ j ∈ U, signMat n f i j| ≤ 2 * (m : ℝ) := by
  rw [sum_signMat_eq_two_mul_lt, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
  let φ : Fin n → ℕ := fun i => i.1 + 1
  have hφ_inj : Function.Injective φ := fun a b h => Fin.ext (Nat.succ.inj h)
  let X : Finset ℕ := U.image φ
  have hX : X ⊆ Finset.Icc 1 n := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    simp only [Finset.mem_Icc, φ]
    exact ⟨Nat.succ_le_succ (Nat.zero_le _), i.isLt⟩
  have hsum : ∑ i ∈ U, ∑ j ∈ U.filter (fun j => i < j), f (φ i) (φ j) =
      ∑ x ∈ X, ∑ y ∈ X.filter (fun y => x < y), f x y := by
    rw [Finset.sum_image (fun a _ b _ h => hφ_inj h)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hfilt : X.filter (fun y => φ i < y) = (U.filter (fun j => i < j)).image φ := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_image, X, φ]
      constructor
      · rintro ⟨⟨j, hjU, rfl⟩, hlt⟩
        exact ⟨j, ⟨hjU, Fin.lt_def.mpr (Nat.lt_of_succ_lt_succ hlt)⟩, rfl⟩
      · rintro ⟨j, ⟨hjU, hlt⟩, rfl⟩
        exact ⟨⟨j, hjU, rfl⟩, Nat.succ_lt_succ (Fin.lt_def.mp hlt)⟩
    rw [hfilt, Finset.sum_image (fun a _ b _ h => hφ_inj h)]
  have hcast : ∑ i ∈ U, ∑ j ∈ U.filter (fun j => i < j), (f (i.1 + 1) (j.1 + 1) : ℝ) =
      ((∑ x ∈ X, ∑ y ∈ X.filter (fun y => x < y), f x y : ℤ) : ℝ) := by
    rw [← hsum]
    push_cast
    rfl
  rw [hcast, ← Int.cast_abs]
  have himb : (imbalance f X : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast hm X hX
  unfold imbalance at himb
  linarith

private lemma abs_sum_signMat_disjoint_le (n : ℕ) (f : ℕ → ℕ → ℤ) (m : ℕ)
    (hm : ∀ X ⊆ Finset.Icc 1 n, imbalance f X ≤ (m : ℤ))
    {P R : Finset (Fin n)} (hPR : Disjoint P R) :
    |∑ i ∈ P, ∑ j ∈ R, signMat n f i j| ≤ 3 * (m : ℝ) := by
  have hunion : ∑ i ∈ P ∪ R, ∑ j ∈ P ∪ R, signMat n f i j =
      (∑ i ∈ P, ∑ j ∈ P, signMat n f i j) + (∑ i ∈ R, ∑ j ∈ R, signMat n f i j) +
      2 * (∑ i ∈ P, ∑ j ∈ R, signMat n f i j) := by
    rw [Finset.sum_union hPR]
    have h1 : ∀ i, ∑ j ∈ P ∪ R, signMat n f i j =
        (∑ j ∈ P, signMat n f i j) + (∑ j ∈ R, signMat n f i j) :=
      fun i => Finset.sum_union hPR
    simp_rw [h1, Finset.sum_add_distrib]
    have hsym : ∑ i ∈ R, ∑ j ∈ P, signMat n f i j = ∑ i ∈ P, ∑ j ∈ R, signMat n f i j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      exact signMat_symm n f j i
    rw [hsym]
    ring
  have h2B : 2 * (∑ i ∈ P, ∑ j ∈ R, signMat n f i j) =
      (∑ i ∈ P ∪ R, ∑ j ∈ P ∪ R, signMat n f i j) -
      (∑ i ∈ P, ∑ j ∈ P, signMat n f i j) -
      (∑ i ∈ R, ∑ j ∈ R, signMat n f i j) := by linarith
  have hP := abs_sum_signMat_diag_le n f m hm P
  have hR := abs_sum_signMat_diag_le n f m hm R
  have hU := abs_sum_signMat_diag_le n f m hm (P ∪ R)
  have hbound : |2 * (∑ i ∈ P, ∑ j ∈ R, signMat n f i j)| ≤ 6 * (m : ℝ) := by
    rw [h2B]
    calc
      |(∑ i ∈ P ∪ R, ∑ j ∈ P ∪ R, signMat n f i j) -
          (∑ i ∈ P, ∑ j ∈ P, signMat n f i j) -
          (∑ i ∈ R, ∑ j ∈ R, signMat n f i j)|
          ≤ |(∑ i ∈ P ∪ R, ∑ j ∈ P ∪ R, signMat n f i j) -
              (∑ i ∈ P, ∑ j ∈ P, signMat n f i j)| +
            |∑ i ∈ R, ∑ j ∈ R, signMat n f i j| := abs_sub _ _
      _ ≤ |∑ i ∈ P ∪ R, ∑ j ∈ P ∪ R, signMat n f i j| +
          |∑ i ∈ P, ∑ j ∈ P, signMat n f i j| +
          |∑ i ∈ R, ∑ j ∈ R, signMat n f i j| := by
            gcongr; exact abs_sub _ _
      _ ≤ 2 * (m : ℝ) + 2 * (m : ℝ) + 2 * (m : ℝ) := by linarith
      _ = 6 * (m : ℝ) := by ring
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)] at hbound
  linarith

private lemma abs_sum_signMat_bilinear_le (n : ℕ) (f : ℕ → ℕ → ℤ) (m : ℕ)
    (hm : ∀ X ⊆ Finset.Icc 1 n, imbalance f X ≤ (m : ℤ))
    (U V : Finset (Fin n)) :
    |∑ i ∈ U, ∑ j ∈ V, signMat n f i j| ≤ 11 * (m : ℝ) := by
  have hU : U = (U ∩ V) ∪ (U \ V) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hV : V = (U ∩ V) ∪ (V \ U) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hd1 : Disjoint (U ∩ V) (U \ V) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
  have hd2 : Disjoint (U ∩ V) (V \ U) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).1
  have hd3 : Disjoint (U \ V) (V \ U) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_sdiff.mp hx2).1
  have hexp : ∑ i ∈ U, ∑ j ∈ V, signMat n f i j =
      (∑ i ∈ U ∩ V, ∑ j ∈ U ∩ V, signMat n f i j) +
      (∑ i ∈ U ∩ V, ∑ j ∈ V \ U, signMat n f i j) +
      (∑ i ∈ U \ V, ∑ j ∈ U ∩ V, signMat n f i j) +
      (∑ i ∈ U \ V, ∑ j ∈ V \ U, signMat n f i j) := by
    have hv : ∀ i, ∑ j ∈ V, signMat n f i j =
        (∑ j ∈ U ∩ V, signMat n f i j) + (∑ j ∈ V \ U, signMat n f i j) := by
      intro i
      conv_lhs => rw [hV]
      exact Finset.sum_union hd2
    calc
      ∑ i ∈ U, ∑ j ∈ V, signMat n f i j
          = ∑ i ∈ (U ∩ V) ∪ (U \ V), ∑ j ∈ V, signMat n f i j := by rw [← hU]
      _ = (∑ i ∈ U ∩ V, ∑ j ∈ V, signMat n f i j) +
            (∑ i ∈ U \ V, ∑ j ∈ V, signMat n f i j) := Finset.sum_union hd1
      _ = (∑ i ∈ U ∩ V, ∑ j ∈ U ∩ V, signMat n f i j) +
          (∑ i ∈ U ∩ V, ∑ j ∈ V \ U, signMat n f i j) +
          (∑ i ∈ U \ V, ∑ j ∈ U ∩ V, signMat n f i j) +
          (∑ i ∈ U \ V, ∑ j ∈ V \ U, signMat n f i j) := by
            simp_rw [hv, Finset.sum_add_distrib]
            ring
  rw [hexp]
  set a := ∑ i ∈ U ∩ V, ∑ j ∈ U ∩ V, signMat n f i j
  set b := ∑ i ∈ U ∩ V, ∑ j ∈ V \ U, signMat n f i j
  set c := ∑ i ∈ U \ V, ∑ j ∈ U ∩ V, signMat n f i j
  set d := ∑ i ∈ U \ V, ∑ j ∈ V \ U, signMat n f i j
  have h1 : |a| ≤ 2 * (m : ℝ) := abs_sum_signMat_diag_le n f m hm (U ∩ V)
  have h2 : |b| ≤ 3 * (m : ℝ) := abs_sum_signMat_disjoint_le n f m hm hd2
  have h3 : |c| ≤ 3 * (m : ℝ) := abs_sum_signMat_disjoint_le n f m hm hd1.symm
  have h4 : |d| ≤ 3 * (m : ℝ) := abs_sum_signMat_disjoint_le n f m hm hd3
  calc
    |a + b + c + d| ≤ |a + b + c| + |d| := abs_add_le _ _
    _ ≤ (|a + b| + |c|) + |d| := by gcongr; exact abs_add_le _ _
    _ ≤ ((|a| + |b|) + |c|) + |d| := by gcongr; exact abs_add_le _ _
    _ ≤ 11 * (m : ℝ) := by linarith

private lemma abs_sum_signMat_signs_le (n : ℕ) (f : ℕ → ℕ → ℤ) (m : ℕ)
    (hm : ∀ X ⊆ Finset.Icc 1 n, imbalance f X ≤ (m : ℤ))
    (τ σ : Fin n → Bool) :
    |∑ i : Fin n, ∑ j : Fin n, boolSign (τ i) * signMat n f i j * boolSign (σ j)| ≤
      44 * (m : ℝ) := by
  let T₁ := Finset.univ.filter (fun i : Fin n => τ i = true)
  let T₀ := Finset.univ.filter (fun i : Fin n => ¬ τ i = true)
  let S₁ := Finset.univ.filter (fun j : Fin n => σ j = true)
  let S₀ := Finset.univ.filter (fun j : Fin n => ¬ σ j = true)
  have hinner : ∀ i : Fin n,
      ∑ j : Fin n, boolSign (τ i) * signMat n f i j * boolSign (σ j) =
      boolSign (τ i) * ((∑ j ∈ S₁, signMat n f i j) - (∑ j ∈ S₀, signMat n f i j)) := by
    intro i
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n => σ j = true)]
    have hs1 : ∑ j ∈ S₁, boolSign (τ i) * signMat n f i j * boolSign (σ j) =
        boolSign (τ i) * ∑ j ∈ S₁, signMat n f i j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have htj : σ j = true := (Finset.mem_filter.mp hj).2
      simp [boolSign, htj]
    have hs0 : ∑ j ∈ S₀, boolSign (τ i) * signMat n f i j * boolSign (σ j) =
        -(boolSign (τ i) * ∑ j ∈ S₀, signMat n f i j) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hfj : σ j = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hj).2
      simp [boolSign, hfj]
    change (∑ j ∈ S₁, _) + (∑ j ∈ S₀, _) = _
    rw [hs1, hs0]
    ring
  simp_rw [hinner]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => τ i = true)]
  have ht1 : ∑ i ∈ T₁, boolSign (τ i) * ((∑ j ∈ S₁, signMat n f i j) - (∑ j ∈ S₀, signMat n f i j)) =
      (∑ i ∈ T₁, ∑ j ∈ S₁, signMat n f i j) - (∑ i ∈ T₁, ∑ j ∈ S₀, signMat n f i j) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hti : τ i = true := (Finset.mem_filter.mp hi).2
    simp [boolSign, hti]
  have ht0 : ∑ i ∈ T₀, boolSign (τ i) * ((∑ j ∈ S₁, signMat n f i j) - (∑ j ∈ S₀, signMat n f i j)) =
      (∑ i ∈ T₀, ∑ j ∈ S₀, signMat n f i j) - (∑ i ∈ T₀, ∑ j ∈ S₁, signMat n f i j) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hfi : τ i = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hi).2
    simp [boolSign, hfi]
  change |(∑ i ∈ T₁, _) + (∑ i ∈ T₀, _)| ≤ _
  rw [ht1, ht0]
  have b1 := abs_sum_signMat_bilinear_le n f m hm T₁ S₁
  have b2 := abs_sum_signMat_bilinear_le n f m hm T₁ S₀
  have b3 := abs_sum_signMat_bilinear_le n f m hm T₀ S₀
  have b4 := abs_sum_signMat_bilinear_le n f m hm T₀ S₁
  calc
    |((∑ i ∈ T₁, ∑ j ∈ S₁, signMat n f i j) - (∑ i ∈ T₁, ∑ j ∈ S₀, signMat n f i j)) +
        ((∑ i ∈ T₀, ∑ j ∈ S₀, signMat n f i j) - (∑ i ∈ T₀, ∑ j ∈ S₁, signMat n f i j))|
        ≤ |(∑ i ∈ T₁, ∑ j ∈ S₁, signMat n f i j) - (∑ i ∈ T₁, ∑ j ∈ S₀, signMat n f i j)| +
          |(∑ i ∈ T₀, ∑ j ∈ S₀, signMat n f i j) - (∑ i ∈ T₀, ∑ j ∈ S₁, signMat n f i j)| :=
          abs_add_le _ _
    _ ≤ (|∑ i ∈ T₁, ∑ j ∈ S₁, signMat n f i j| + |∑ i ∈ T₁, ∑ j ∈ S₀, signMat n f i j|) +
        (|∑ i ∈ T₀, ∑ j ∈ S₀, signMat n f i j| + |∑ i ∈ T₀, ∑ j ∈ S₁, signMat n f i j|) := by
          gcongr <;> exact abs_sub _ _
    _ ≤ 44 * (m : ℝ) := by linarith

private lemma sum_abs_row_le (n : ℕ) (f : ℕ → ℕ → ℤ) (m : ℕ)
    (hm : ∀ X ⊆ Finset.Icc 1 n, imbalance f X ≤ (m : ℤ)) (σ : Fin n → Bool) :
    ∑ i : Fin n, |∑ j : Fin n, signMat n f i j * boolSign (σ j)| ≤ 44 * (m : ℝ) := by
  let τ : Fin n → Bool := fun i => decide (0 ≤ ∑ j : Fin n, signMat n f i j * boolSign (σ j))
  have hmatch : ∑ i : Fin n, |∑ j : Fin n, signMat n f i j * boolSign (σ j)| =
      ∑ i : Fin n, ∑ j : Fin n, boolSign (τ i) * signMat n f i j * boolSign (σ j) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hmul : ∑ j : Fin n, boolSign (τ i) * signMat n f i j * boolSign (σ j) =
        boolSign (τ i) * ∑ j : Fin n, signMat n f i j * boolSign (σ j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hmul]
    set z := ∑ j : Fin n, signMat n f i j * boolSign (σ j)
    dsimp only [τ]
    by_cases h : 0 ≤ z
    · rw [abs_of_nonneg h, decide_eq_true h]
      simp [boolSign]
    · have hlt : z < 0 := not_le.mp h
      rw [abs_of_neg hlt, decide_eq_false h]
      simp [boolSign]
  have hnonneg : (0 : ℝ) ≤ ∑ i : Fin n, |∑ j : Fin n, signMat n f i j * boolSign (σ j)| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  rw [← abs_of_nonneg hnonneg, hmatch]
  exact abs_sum_signMat_signs_le n f m hm τ σ

private lemma sum_boolSign_mul_eq_zero {n : ℕ} (k : Fin n) (h : (Fin n → Bool) → ℝ)
    (hh : ∀ σ : Fin n → Bool, h (Function.update σ k (!σ k)) = h σ) :
    ∑ σ : Fin n → Bool, boolSign (σ k) * h σ = 0 := by
  let flip : (Fin n → Bool) → (Fin n → Bool) := fun σ => Function.update σ k (!σ k)
  have hinv : Function.Involutive flip := by
    intro σ
    ext i
    by_cases hi : i = k
    · subst hi; simp [flip]
    · simp [flip, hi]
  have hsum : ∑ σ : Fin n → Bool, boolSign (σ k) * h σ =
      ∑ σ : Fin n → Bool, boolSign (flip σ k) * h (flip σ) := by
    exact (Equiv.sum_comp hinv.toPerm (fun σ => boolSign (σ k) * h σ)).symm
  have hneg : ∑ σ : Fin n → Bool, boolSign (flip σ k) * h (flip σ) =
      -(∑ σ : Fin n → Bool, boolSign (σ k) * h σ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [flip, Function.update_self, boolSign_not, hh σ]
    ring
  linarith

private lemma sum_boolSign_mul_boolSign {n : ℕ} (j₁ j₂ : Fin n) :
    ∑ σ : Fin n → Bool, boolSign (σ j₁) * boolSign (σ j₂) =
      if j₁ = j₂ then (2 : ℝ) ^ n else 0 := by
  by_cases h : j₁ = j₂
  · subst h
    simp only [↓reduceIte, boolSign_mul_self, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one,
      Nat.cast_pow, Nat.cast_ofNat]
  · simp only [h, ↓reduceIte]
    refine sum_boolSign_mul_eq_zero j₁ (fun σ => boolSign (σ j₂)) fun σ => ?_
    simp [Function.update_of_ne (Ne.symm h)]

private lemma sum_sq_linear_boolSign {n : ℕ} (a : Fin n → ℝ) :
    ∑ σ : Fin n → Bool, (∑ j : Fin n, a j * boolSign (σ j)) ^ 2 =
      (∑ j : Fin n, (a j) ^ 2) * (2 : ℝ) ^ n := by
  have hexp : ∀ σ : Fin n → Bool, (∑ j : Fin n, a j * boolSign (σ j)) ^ 2 =
      ∑ j₁ : Fin n, ∑ j₂ : Fin n, a j₁ * a j₂ * (boolSign (σ j₁) * boolSign (σ j₂)) := by
    intro σ
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => by ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext j₁
    rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_boolSign_mul_boolSign]
  simp [sq, Finset.sum_mul]

private lemma sum_four_boolSign_bound {n : ℕ} (a : Fin n → ℝ) (j₁ j₂ j₃ j₄ : Fin n) :
    a j₁ * a j₂ * a j₃ * a j₄ *
      (∑ σ : Fin n → Bool,
        boolSign (σ j₁) * boolSign (σ j₂) * boolSign (σ j₃) * boolSign (σ j₄)) ≤
      ((if j₁ = j₂ ∧ j₃ = j₄ then (a j₁) ^ 2 * (a j₃) ^ 2 else 0) +
       (if j₁ = j₃ ∧ j₂ = j₄ then (a j₁) ^ 2 * (a j₂) ^ 2 else 0) +
       (if j₁ = j₄ ∧ j₂ = j₃ then (a j₁) ^ 2 * (a j₂) ^ 2 else 0)) * (2 : ℝ) ^ n := by
  have h01 : (0 : ℝ) ≤ if j₁ = j₂ ∧ j₃ = j₄ then (a j₁) ^ 2 * (a j₃) ^ 2 else 0 := by
    split_ifs <;> positivity
  have h02 : (0 : ℝ) ≤ if j₁ = j₃ ∧ j₂ = j₄ then (a j₁) ^ 2 * (a j₂) ^ 2 else 0 := by
    split_ifs <;> positivity
  have h03 : (0 : ℝ) ≤ if j₁ = j₄ ∧ j₂ = j₃ then (a j₁) ^ 2 * (a j₂) ^ 2 else 0 := by
    split_ifs <;> positivity
  have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
  have hrhs_nonneg :
      (0 : ℝ) ≤ ((if j₁ = j₂ ∧ j₃ = j₄ then (a j₁) ^ 2 * (a j₃) ^ 2 else 0) +
       (if j₁ = j₃ ∧ j₂ = j₄ then (a j₁) ^ 2 * (a j₂) ^ 2 else 0) +
       (if j₁ = j₄ ∧ j₂ = j₃ then (a j₁) ^ 2 * (a j₂) ^ 2 else 0)) * (2 : ℝ) ^ n := by
    positivity
  by_cases h12 : j₁ = j₂
  · subst h12
    have hsimp : ∑ σ : Fin n → Bool,
        boolSign (σ j₁) * boolSign (σ j₁) * boolSign (σ j₃) * boolSign (σ j₄) =
        ∑ σ : Fin n → Bool, boolSign (σ j₃) * boolSign (σ j₄) := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [boolSign_mul_self, one_mul]
    rw [hsimp, sum_boolSign_mul_boolSign]
    by_cases h34 : j₃ = j₄
    · subst h34
      have hpos : (if j₁ = j₁ ∧ j₃ = j₃ then (a j₁) ^ 2 * (a j₃) ^ 2 else 0) =
          (a j₁) ^ 2 * (a j₃) ^ 2 := by simp
      rw [show (if j₃ = j₃ then (2 : ℝ) ^ n else 0) = (2 : ℝ) ^ n by simp, hpos]
      have hterm : a j₁ * a j₁ * a j₃ * a j₃ = (a j₁) ^ 2 * (a j₃) ^ 2 := by ring
      rw [hterm]
      nlinarith
    · rw [show (if j₃ = j₄ then (2 : ℝ) ^ n else 0) = 0 by simp [h34], mul_zero]
      exact hrhs_nonneg
  · by_cases h13 : j₁ = j₃
    · subst h13
      have hsimp : ∑ σ : Fin n → Bool,
          boolSign (σ j₁) * boolSign (σ j₂) * boolSign (σ j₁) * boolSign (σ j₄) =
          ∑ σ : Fin n → Bool, boolSign (σ j₂) * boolSign (σ j₄) := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        have hmul : boolSign (σ j₁) * boolSign (σ j₂) * boolSign (σ j₁) * boolSign (σ j₄) =
            (boolSign (σ j₁) * boolSign (σ j₁)) * (boolSign (σ j₂) * boolSign (σ j₄)) := by ring
        rw [hmul, boolSign_mul_self, one_mul]
      rw [hsimp, sum_boolSign_mul_boolSign]
      by_cases h24 : j₂ = j₄
      · subst h24
        have hpos : (if j₁ = j₁ ∧ j₂ = j₂ then (a j₁) ^ 2 * (a j₂) ^ 2 else 0) =
            (a j₁) ^ 2 * (a j₂) ^ 2 := by simp
        rw [show (if j₂ = j₂ then (2 : ℝ) ^ n else 0) = (2 : ℝ) ^ n by simp, hpos]
        have hterm : a j₁ * a j₂ * a j₁ * a j₂ = (a j₁) ^ 2 * (a j₂) ^ 2 := by ring
        rw [hterm]
        nlinarith
      · rw [show (if j₂ = j₄ then (2 : ℝ) ^ n else 0) = 0 by simp [h24], mul_zero]
        exact hrhs_nonneg
    · by_cases h14 : j₁ = j₄
      · subst h14
        have hsimp : ∑ σ : Fin n → Bool,
            boolSign (σ j₁) * boolSign (σ j₂) * boolSign (σ j₃) * boolSign (σ j₁) =
            ∑ σ : Fin n → Bool, boolSign (σ j₂) * boolSign (σ j₃) := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          have hmul : boolSign (σ j₁) * boolSign (σ j₂) * boolSign (σ j₃) * boolSign (σ j₁) =
              (boolSign (σ j₁) * boolSign (σ j₁)) * (boolSign (σ j₂) * boolSign (σ j₃)) := by ring
          rw [hmul, boolSign_mul_self, one_mul]
        rw [hsimp, sum_boolSign_mul_boolSign]
        by_cases h23 : j₂ = j₃
        · subst h23
          have hpos : (if j₁ = j₁ ∧ j₂ = j₂ then (a j₁) ^ 2 * (a j₂) ^ 2 else 0) =
              (a j₁) ^ 2 * (a j₂) ^ 2 := by simp
          rw [show (if j₂ = j₂ then (2 : ℝ) ^ n else 0) = (2 : ℝ) ^ n by simp, hpos]
          have hterm : a j₁ * a j₂ * a j₂ * a j₁ = (a j₁) ^ 2 * (a j₂) ^ 2 := by ring
          rw [hterm]
          nlinarith
        · rw [show (if j₂ = j₃ then (2 : ℝ) ^ n else 0) = 0 by simp [h23], mul_zero]
          exact hrhs_nonneg
      · have hzero : ∑ σ : Fin n → Bool,
            boolSign (σ j₁) * boolSign (σ j₂) * boolSign (σ j₃) * boolSign (σ j₄) = 0 := by
          have hre : ∀ σ : Fin n → Bool,
              boolSign (σ j₁) * boolSign (σ j₂) * boolSign (σ j₃) * boolSign (σ j₄) =
              boolSign (σ j₁) * (boolSign (σ j₂) * boolSign (σ j₃) * boolSign (σ j₄)) :=
            fun _ => by ring
          simp_rw [hre]
          refine sum_boolSign_mul_eq_zero j₁
            (fun σ => boolSign (σ j₂) * boolSign (σ j₃) * boolSign (σ j₄)) fun σ => ?_
          simp [Function.update_of_ne (Ne.symm h12), Function.update_of_ne (Ne.symm h13),
            Function.update_of_ne (Ne.symm h14)]
        rw [hzero, mul_zero]
        exact hrhs_nonneg

private lemma sum_pow_four_linear_boolSign_le {n : ℕ} (a : Fin n → ℝ) :
    ∑ σ : Fin n → Bool, (∑ j : Fin n, a j * boolSign (σ j)) ^ 4 ≤
      3 * (∑ j : Fin n, (a j) ^ 2) ^ 2 * (2 : ℝ) ^ n := by
  have hexp : ∀ σ : Fin n → Bool, (∑ j : Fin n, a j * boolSign (σ j)) ^ 4 =
      ∑ j₁ : Fin n, ∑ j₂ : Fin n, ∑ j₃ : Fin n, ∑ j₄ : Fin n,
        a j₁ * a j₂ * a j₃ * a j₄ *
          (boolSign (σ j₁) * boolSign (σ j₂) * boolSign (σ j₃) * boolSign (σ j₄)) := by
    intro σ
    have h4 : (∑ j : Fin n, a j * boolSign (σ j)) ^ 4 =
        ((∑ j : Fin n, a j * boolSign (σ j)) * (∑ j : Fin n, a j * boolSign (σ j))) *
        ((∑ j : Fin n, a j * boolSign (σ j)) * (∑ j : Fin n, a j * boolSign (σ j))) := by ring
    rw [h4, Finset.sum_mul_sum]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ =>
      Finset.sum_congr rfl fun j₃ _ => Finset.sum_congr rfl fun j₄ _ => by ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext j₁; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext j₁; arg 2; ext j₂; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext j₁; arg 2; ext j₂; arg 2; ext j₃; rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  calc
    ∑ j₁ : Fin n, ∑ j₂ : Fin n, ∑ j₃ : Fin n, ∑ j₄ : Fin n,
        a j₁ * a j₂ * a j₃ * a j₄ *
          (∑ σ : Fin n → Bool,
            boolSign (σ j₁) * boolSign (σ j₂) * boolSign (σ j₃) * boolSign (σ j₄))
        ≤ ∑ j₁ : Fin n, ∑ j₂ : Fin n, ∑ j₃ : Fin n, ∑ j₄ : Fin n,
          ((if j₁ = j₂ ∧ j₃ = j₄ then (a j₁) ^ 2 * (a j₃) ^ 2 else 0) +
           (if j₁ = j₃ ∧ j₂ = j₄ then (a j₁) ^ 2 * (a j₂) ^ 2 else 0) +
           (if j₁ = j₄ ∧ j₂ = j₃ then (a j₁) ^ 2 * (a j₂) ^ 2 else 0)) * (2 : ℝ) ^ n := by
          refine Finset.sum_le_sum fun j₁ _ => Finset.sum_le_sum fun j₂ _ =>
            Finset.sum_le_sum fun j₃ _ => Finset.sum_le_sum fun j₄ _ => ?_
          exact sum_four_boolSign_bound a j₁ j₂ j₃ j₄
    _ = 3 * (∑ j : Fin n, (a j) ^ 2) ^ 2 * (2 : ℝ) ^ n := by
          simp_rw [← Finset.sum_mul, Finset.sum_add_distrib]
          have hS1 : ∑ j₁ : Fin n, ∑ j₂ : Fin n, ∑ j₃ : Fin n, ∑ j₄ : Fin n,
              (if j₁ = j₂ ∧ j₃ = j₄ then (a j₁) ^ 2 * (a j₃) ^ 2 else 0) =
              (∑ j : Fin n, (a j) ^ 2) ^ 2 := by
            have hinner : ∀ j₁ j₂ : Fin n,
                ∑ j₃ : Fin n, ∑ j₄ : Fin n,
                  (if j₁ = j₂ ∧ j₃ = j₄ then (a j₁) ^ 2 * (a j₃) ^ 2 else 0) =
                  if j₁ = j₂ then (a j₁) ^ 2 * ∑ j₃ : Fin n, (a j₃) ^ 2 else 0 := by
              intro j₁ j₂
              by_cases h : j₁ = j₂
              · simp [h, Finset.mul_sum]
              · simp [h]
            simp_rw [hinner]
            simp [sq, Finset.sum_mul]
          have hS2 : ∑ j₁ : Fin n, ∑ j₂ : Fin n, ∑ j₃ : Fin n, ∑ j₄ : Fin n,
              (if j₁ = j₃ ∧ j₂ = j₄ then (a j₁) ^ 2 * (a j₂) ^ 2 else 0) =
              (∑ j : Fin n, (a j) ^ 2) ^ 2 := by
            conv_lhs => arg 2; ext j₁; rw [Finset.sum_comm]
            exact hS1
          have hS3 : ∑ j₁ : Fin n, ∑ j₂ : Fin n, ∑ j₃ : Fin n, ∑ j₄ : Fin n,
              (if j₁ = j₄ ∧ j₂ = j₃ then (a j₁) ^ 2 * (a j₂) ^ 2 else 0) =
              (∑ j : Fin n, (a j) ^ 2) ^ 2 := by
            conv_lhs => arg 2; ext j₁; arg 2; ext j₂; rw [Finset.sum_comm]
            exact hS2
          rw [hS1, hS2, hS3]
          ring

private lemma sum_sq_cube_le_sum_abs_sq_mul_sum_pow_four {ι : Type*}
    (s : Finset ι) (z : ι → ℝ) :
    (∑ x ∈ s, (z x) ^ 2) ^ 3 ≤ (∑ x ∈ s, |z x|) ^ 2 * (∑ x ∈ s, (z x) ^ 4) := by
  set S₁ := ∑ x ∈ s, |z x|
  set S₂ := ∑ x ∈ s, (z x) ^ 2
  set S₃ := ∑ x ∈ s, |z x| ^ 3
  set S₄ := ∑ x ∈ s, (z x) ^ 4
  have hS₁ : 0 ≤ S₁ := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hS₂ : 0 ≤ S₂ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hS₃ : 0 ≤ S₃ := Finset.sum_nonneg fun _ _ => by positivity
  have hS₄ : 0 ≤ S₄ := Finset.sum_nonneg fun _ _ => by positivity
  have hcs1 : S₂ ^ 2 ≤ S₁ * S₃ := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq s
      (fun x => Real.sqrt |z x|) (fun x => Real.sqrt |z x| * |z x|)
    have hL : ∑ x ∈ s, Real.sqrt |z x| * (Real.sqrt |z x| * |z x|) = S₂ := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← mul_assoc, Real.mul_self_sqrt (abs_nonneg _), ← sq, sq_abs]
    have hR1 : ∑ x ∈ s, (Real.sqrt |z x|) ^ 2 = S₁ := by
      refine Finset.sum_congr rfl fun x _ => Real.sq_sqrt (abs_nonneg _)
    have hR2 : ∑ x ∈ s, (Real.sqrt |z x| * |z x|) ^ 2 = S₃ := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]
      ring
    rwa [hL, hR1, hR2] at h
  have hcs2 : S₃ ^ 2 ≤ S₂ * S₄ := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun x => |z x|) (fun x => (z x) ^ 2)
    have hL : ∑ x ∈ s, |z x| * (z x) ^ 2 = S₃ := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← sq_abs (z x)]; ring
    have hR1 : ∑ x ∈ s, |z x| ^ 2 = S₂ := by
      refine Finset.sum_congr rfl fun x _ => sq_abs (z x)
    have hR2 : ∑ x ∈ s, ((z x) ^ 2) ^ 2 = S₄ := by
      refine Finset.sum_congr rfl fun x _ => by ring
    rwa [hL, hR1, hR2] at h
  rcases hS₂.eq_or_lt with hzero | hpos
  · rw [← hzero, zero_pow (by norm_num)]
    positivity
  · have h4 : S₂ ^ 4 ≤ S₁ ^ 2 * (S₂ * S₄) := by
      calc
        S₂ ^ 4 = (S₂ ^ 2) ^ 2 := by ring
        _ ≤ (S₁ * S₃) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hcs1 2
        _ = S₁ ^ 2 * S₃ ^ 2 := by ring
        _ ≤ S₁ ^ 2 * (S₂ * S₄) := mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
    have h4' : S₂ * S₂ ^ 3 ≤ S₂ * (S₁ ^ 2 * S₄) := by linarith
    exact le_of_mul_le_mul_left h4' hpos

private lemma cube_le_const_mul_H_sq (n : ℕ) (hn : 2 ≤ n) :
    (n : ℝ) ^ 3 ≤ (108 * (H n : ℝ)) ^ 2 := by
  have hmem := Nat.sInf_mem (H_set_nonempty n)
  rcases hmem with ⟨f, hf, hm⟩
  have hrow_lower : ∀ i : Fin n,
      Real.sqrt (((n : ℝ) - 1) / 3) * (2 : ℝ) ^ n ≤
        ∑ σ : Fin n → Bool, |∑ j : Fin n, signMat n f i j * boolSign (σ j)| := by
    intro i
    set S₁ := ∑ σ : Fin n → Bool, |∑ j : Fin n, signMat n f i j * boolSign (σ j)|
    have hS₁ : 0 ≤ S₁ := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h2 : ∑ σ : Fin n → Bool, (∑ j : Fin n, signMat n f i j * boolSign (σ j)) ^ 2 =
        ((n : ℝ) - 1) * (2 : ℝ) ^ n := by
      rw [sum_sq_linear_boolSign, sum_signMat_sq n f hf i]
    have h4 : ∑ σ : Fin n → Bool, (∑ j : Fin n, signMat n f i j * boolSign (σ j)) ^ 4 ≤
        3 * ((n : ℝ) - 1) ^ 2 * (2 : ℝ) ^ n := by
      simpa [sum_signMat_sq n f hf i] using
        sum_pow_four_linear_boolSign_le (fun j => signMat n f i j)
    have hcs := sum_sq_cube_le_sum_abs_sq_mul_sum_pow_four Finset.univ
      (fun σ : Fin n → Bool => ∑ j : Fin n, signMat n f i j * boolSign (σ j))
    rw [h2] at hcs
    have hnm1 : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hineq : (((n : ℝ) - 1) * (2 : ℝ) ^ n) ^ 3 ≤
        S₁ ^ 2 * (3 * ((n : ℝ) - 1) ^ 2 * (2 : ℝ) ^ n) :=
      hcs.trans (mul_le_mul_of_nonneg_left h4 (sq_nonneg _))
    have hfac : (0 : ℝ) < ((n : ℝ) - 1) ^ 2 * (2 : ℝ) ^ n := by positivity
    have hsq : (((n : ℝ) - 1) / 3) * ((2 : ℝ) ^ n) ^ 2 ≤ S₁ ^ 2 := by
      have hmul : (((n : ℝ) - 1) ^ 2 * (2 : ℝ) ^ n) * ((((n : ℝ) - 1) / 3) * ((2 : ℝ) ^ n) ^ 2) ≤
          (((n : ℝ) - 1) ^ 2 * (2 : ℝ) ^ n) * S₁ ^ 2 := by
        nlinarith
      exact le_of_mul_le_mul_left hmul hfac
    have hsq_lhs : (Real.sqrt (((n : ℝ) - 1) / 3) * (2 : ℝ) ^ n) ^ 2 =
        (((n : ℝ) - 1) / 3) * ((2 : ℝ) ^ n) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hnn : 0 ≤ Real.sqrt (((n : ℝ) - 1) / 3) * (2 : ℝ) ^ n := by positivity
    nlinarith
  have hsum_lower : (n : ℝ) * (Real.sqrt (((n : ℝ) - 1) / 3) * (2 : ℝ) ^ n) ≤
      ∑ i : Fin n, ∑ σ : Fin n → Bool, |∑ j : Fin n, signMat n f i j * boolSign (σ j)| := by
    calc
      (n : ℝ) * (Real.sqrt (((n : ℝ) - 1) / 3) * (2 : ℝ) ^ n)
          = ∑ _i : Fin n, (Real.sqrt (((n : ℝ) - 1) / 3) * (2 : ℝ) ^ n) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i : Fin n, ∑ σ : Fin n → Bool, |∑ j : Fin n, signMat n f i j * boolSign (σ j)| :=
            Finset.sum_le_sum fun i _ => hrow_lower i
  have hsum_upper :
      ∑ i : Fin n, ∑ σ : Fin n → Bool, |∑ j : Fin n, signMat n f i j * boolSign (σ j)| ≤
        44 * (H n : ℝ) * (2 : ℝ) ^ n := by
    rw [Finset.sum_comm]
    calc
      ∑ σ : Fin n → Bool, ∑ i : Fin n, |∑ j : Fin n, signMat n f i j * boolSign (σ j)|
          ≤ ∑ _σ : Fin n → Bool, (44 * (H n : ℝ)) :=
            Finset.sum_le_sum fun σ _ => sum_abs_row_le n f (H n) hm σ
      _ = 44 * (H n : ℝ) * (2 : ℝ) ^ n := by
            simp [Finset.sum_const, Fintype.card_bool, Fintype.card_fin,
              nsmul_eq_mul, mul_comm]
  have hcomb : (n : ℝ) * Real.sqrt (((n : ℝ) - 1) / 3) ≤ 44 * (H n : ℝ) := by
    have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hmul : ((n : ℝ) * Real.sqrt (((n : ℝ) - 1) / 3)) * (2 : ℝ) ^ n ≤
        (44 * (H n : ℝ)) * (2 : ℝ) ^ n := by linarith
    exact le_of_mul_le_mul_right hmul h2n
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsq_comb : ((n : ℝ) * Real.sqrt (((n : ℝ) - 1) / 3)) ^ 2 ≤ (44 * (H n : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hcomb 2
  rw [mul_pow, Real.sq_sqrt (by linarith)] at hsq_comb
  have hhalf : (n : ℝ) / 2 ≤ (n : ℝ) - 1 := by linarith
  have h3 : (n : ℝ) ^ 3 / 6 ≤ (n : ℝ) ^ 2 * (((n : ℝ) - 1) / 3) := by nlinarith
  nlinarith

/-! ### Part 3: Erdős Upper Bound -/

private lemma exp_add_exp_neg_le_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    Real.exp t + Real.exp (-t) ≤ 2 * Real.exp (t ^ 2 / 2) := by
  let ψ : ℝ → ℝ := fun x => (1 + x) - (1 - x) * Real.exp (2 * x)
  have hψ_deriv : ∀ x : ℝ, HasDerivAt ψ (1 - (1 - 2 * x) * Real.exp (2 * x)) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => 1 + y) 1 x := (hasDerivAt_id x).const_add 1
    have h2 : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := (hasDerivAt_id x).const_sub 1
    have hlin : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
      have h := (hasDerivAt_id x).const_mul (2 : ℝ)
      rw [mul_one] at h
      exact h
    have h3 : HasDerivAt (fun y : ℝ => Real.exp (2 * y)) (Real.exp (2 * x) * 2) x :=
      (Real.hasDerivAt_exp (2 * x)).comp x hlin
    have h23 := h2.mul h3
    convert h1.sub h23 using 1
    ring
  have hψ_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ ψ x := by
    intro x hx
    have hmono : MonotoneOn ψ (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun y _ => (hψ_deriv y).continuousAt.continuousWithinAt)
        (fun y _ => (hψ_deriv y).differentiableAt.differentiableWithinAt)
        fun y _ => ?_
      rw [(hψ_deriv y).deriv]
      have hexp : 1 - 2 * y ≤ Real.exp (-(2 * y)) := by
        have := Real.add_one_le_exp (-(2 * y))
        linarith
      have hmul := mul_le_mul_of_nonneg_right hexp (Real.exp_pos (2 * y)).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
      linarith
    have h0 : ψ 0 = 0 := by simp [ψ]
    rw [← h0]
    exact hmono (Set.mem_Ici.mpr le_rfl) hx hx
  let φ : ℝ → ℝ := fun x => Real.exp (-(x ^ 2 / 2)) * (Real.exp x + Real.exp (-x))
  have hφ_deriv : ∀ x : ℝ, HasDerivAt φ
      (Real.exp (-(x ^ 2 / 2)) * ((1 - x) * Real.exp x - (1 + x) * Real.exp (-x))) x := by
    intro x
    have hpoly : HasDerivAt (fun x : ℝ => -(x ^ 2 / 2)) (-x) x := by
      have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      have hp2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) ((2 * x) / 2) x := hp.div_const 2
      convert hp2.neg using 1
      ring
    have h1 : HasDerivAt (fun x : ℝ => Real.exp (-(x ^ 2 / 2)))
        (Real.exp (-(x ^ 2 / 2)) * (-x)) x :=
      (Real.hasDerivAt_exp _).comp x hpoly
    have h2 : HasDerivAt (fun x : ℝ => Real.exp x + Real.exp (-x))
        (Real.exp x + Real.exp (-x) * (-1)) x :=
      (Real.hasDerivAt_exp x).add ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg)
    convert h1.mul h2 using 1
    ring
  have hanti : AntitoneOn φ (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun y _ => (hφ_deriv y).continuousAt.continuousWithinAt)
      (fun y _ => (hφ_deriv y).differentiableAt.differentiableWithinAt)
      fun y hy => ?_
    rw [(hφ_deriv y).deriv]
    have hy0 : 0 ≤ y := le_of_lt (by simpa [interior_Ici] using hy)
    have hψy : (1 - y) * Real.exp (2 * y) ≤ 1 + y := by
      have := hψ_nonneg y hy0
      dsimp only [ψ] at this
      linarith
    have hmul := mul_le_mul_of_nonneg_right hψy (Real.exp_pos (-y)).le
    have hlhs : (1 - y) * Real.exp (2 * y) * Real.exp (-y) = (1 - y) * Real.exp y := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [hlhs] at hmul
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr hmul)
  have hφt : φ t ≤ φ 0 := hanti (Set.mem_Ici.mpr le_rfl) ht ht
  have hφ0 : φ 0 = 2 := by norm_num [φ]
  rw [hφ0] at hφt
  have hmul := mul_le_mul_of_nonneg_left hφt (Real.exp_pos (t ^ 2 / 2)).le
  dsimp only [φ] at hmul
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
  linarith

private lemma exp_add_exp_neg_le (t : ℝ) :
    Real.exp t + Real.exp (-t) ≤ 2 * Real.exp (t ^ 2 / 2) := by
  by_cases ht : 0 ≤ t
  · exact exp_add_exp_neg_le_of_nonneg ht
  · have h := exp_add_exp_neg_le_of_nonneg (show 0 ≤ -t by linarith)
    simpa [neg_neg, add_comm] using h

private abbrev Pair (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

private lemma two_mul_card_pair_le (n : ℕ) : 2 * Fintype.card (Pair n) ≤ n * n := by
  let U : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1 < p.2)
  let L : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.2 < p.1)
  have hcardU : Fintype.card (Pair n) = U.card := Fintype.card_subtype _
  have hdisj : Disjoint U L := by
    rw [Finset.disjoint_left]
    intro p hpU hpL
    exact lt_asymm (Finset.mem_filter.mp hpU).2 (Finset.mem_filter.mp hpL).2
  have hcardL : L.card = U.card := by
    refine Finset.card_bij (fun p _ => p.swap) ?_ ?_ ?_
    · intro p hp
      simp only [U, L, Finset.mem_filter, Finset.mem_univ, true_and, Prod.swap] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h
      exact Prod.swap_injective h
    · intro q hq
      refine ⟨q.swap, ?_, Prod.swap_swap q⟩
      simp only [U, L, Finset.mem_filter, Finset.mem_univ, true_and, Prod.swap] at hq ⊢
      exact hq
  calc
    2 * Fintype.card (Pair n) = U.card + L.card := by omega
    _ = (U ∪ L).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ (Finset.univ : Finset (Fin n × Fin n)).card := Finset.card_le_univ _
    _ = n * n := by simp

private def edgesIn (n : ℕ) (X : Finset (Fin n)) : Finset (Pair n) :=
  Finset.univ.filter (fun p : Pair n => p.1.1 ∈ X ∧ p.1.2 ∈ X)

private def edgeSum (n : ℕ) (X : Finset (Fin n)) (g : Pair n → Bool) : ℝ :=
  ∑ p ∈ edgesIn n X, boolSign (g p)

private lemma sum_exp_edgeSum_le (n : ℕ) (X : Finset (Fin n)) (t : ℝ) :
    ∑ g : Pair n → Bool, Real.exp (t * edgeSum n X g) ≤
      (2 : ℝ) ^ Fintype.card (Pair n) * Real.exp ((n : ℝ) ^ 2 * t ^ 2 / 4) := by
  let w : Pair n → Bool → ℝ := fun p b =>
    if p ∈ edgesIn n X then Real.exp (t * boolSign b) else 1
  have hprod : ∀ g : Pair n → Bool,
      Real.exp (t * edgeSum n X g) = ∏ p : Pair n, w p (g p) := by
    intro g
    have h1 : ∏ p : Pair n, w p (g p) =
        ∏ p ∈ edgesIn n X, Real.exp (t * boolSign (g p)) := by
      simp [w]
    rw [h1, ← Real.exp_sum, ← Finset.mul_sum]
    rfl
  simp_rw [hprod]
  rw [← Fintype.prod_sum]
  have hle : ∏ p : Pair n, ∑ b : Bool, w p b ≤
      ∏ p : Pair n, (if p ∈ edgesIn n X then 2 * Real.exp (t ^ 2 / 2) else (2 : ℝ)) := by
    refine Finset.prod_le_prod₀ (fun p _ => ?_) (fun p _ => ?_)
    · refine Finset.sum_nonneg fun b _ => ?_
      dsimp only [w]
      split_ifs <;> positivity
    · dsimp only [w]
      split_ifs with hp
      · rw [Fintype.sum_bool]
        simp only [boolSign, ↓reduceIte, Bool.false_eq_true, mul_one, mul_neg]
        exact exp_add_exp_neg_le t
      · rw [Fintype.sum_bool]
        norm_num
  have hrhs : ∏ p : Pair n, (if p ∈ edgesIn n X then 2 * Real.exp (t ^ 2 / 2) else (2 : ℝ)) =
      (2 : ℝ) ^ Fintype.card (Pair n) * Real.exp (((edgesIn n X).card : ℝ) * (t ^ 2 / 2)) := by
    have hsplit : ∀ p : Pair n,
        (if p ∈ edgesIn n X then 2 * Real.exp (t ^ 2 / 2) else (2 : ℝ)) =
          2 * (if p ∈ edgesIn n X then Real.exp (t ^ 2 / 2) else 1) := by
      intro p; split_ifs <;> ring
    simp_rw [hsplit, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
      Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [← Real.exp_nat_mul]
  calc
    ∏ p : Pair n, ∑ b : Bool, w p b
        ≤ (2 : ℝ) ^ Fintype.card (Pair n) * Real.exp (((edgesIn n X).card : ℝ) * (t ^ 2 / 2)) := by
          rwa [hrhs] at hle
    _ ≤ (2 : ℝ) ^ Fintype.card (Pair n) * Real.exp ((n : ℝ) ^ 2 * t ^ 2 / 4) := by
          gcongr
          have hcard : ((edgesIn n X).card : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
            have h1 : (edgesIn n X).card ≤ Fintype.card (Pair n) :=
              Finset.card_le_univ _
            have h2 := two_mul_card_pair_le n
            have h3 : (2 : ℝ) * ((edgesIn n X).card : ℝ) ≤ (n : ℝ) * (n : ℝ) := by
              exact_mod_cast (Nat.mul_le_mul_left 2 h1).trans h2
            nlinarith
          nlinarith [sq_nonneg t]

private lemma rpow_three_halves_eq {x : ℝ} (hx : 0 < x) :
    x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  rw [Real.sqrt_eq_rpow]
  have h : x ^ (1 : ℝ) * x ^ (1 / 2 : ℝ) = x ^ ((1 : ℝ) + 1 / 2) :=
    (Real.rpow_add hx 1 (1 / 2)).symm
  rw [Real.rpow_one] at h
  rw [h]
  norm_num

private lemma H_le_two_mul_rpow (n : ℕ) (hn : 1 ≤ n) :
    (H n : ℝ) ≤ 2 * (n : ℝ) ^ (3 / 2 : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let t : ℝ := 2 / Real.sqrt (n : ℝ)
  let B : ℝ := 2 * (n : ℝ) ^ (3 / 2 : ℝ)
  have ht_pos : 0 < t := by positivity
  have htB : t * B = 4 * (n : ℝ) := by
    dsimp only [t, B]
    rw [rpow_three_halves_eq hn_pos]
    have hsq : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    field_simp [hsq]
    ring
  have hnt2 : (n : ℝ) ^ 2 * t ^ 2 / 4 = (n : ℝ) := by
    dsimp only [t]
    rw [div_pow, Real.sq_sqrt hn_pos.le]
    field_simp [hn_pos.ne']
    ring
  set M := Fintype.card (Pair n)
  have hsum_lt :
      ∑ g : Pair n → Bool, ∑ X : Finset (Fin n), Real.exp (t * |edgeSum n X g|) <
        ∑ _g : Pair n → Bool, Real.exp (4 * (n : ℝ)) := by
    have hstep1 :
        ∑ g : Pair n → Bool, ∑ X : Finset (Fin n), Real.exp (t * |edgeSum n X g|) ≤
          ∑ X : Finset (Fin n), ∑ g : Pair n → Bool,
            (Real.exp (t * edgeSum n X g) + Real.exp ((-t) * edgeSum n X g)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun X _ => Finset.sum_le_sum fun g _ => ?_
      by_cases h : 0 ≤ edgeSum n X g
      · rw [abs_of_nonneg h]
        linarith [Real.exp_pos ((-t) * edgeSum n X g)]
      · rw [abs_of_neg (not_le.mp h)]
        have heq : t * -edgeSum n X g = (-t) * edgeSum n X g := by ring
        rw [heq]
        linarith [Real.exp_pos (t * edgeSum n X g)]
    have hstep2 :
        ∑ X : Finset (Fin n), ∑ g : Pair n → Bool,
            (Real.exp (t * edgeSum n X g) + Real.exp ((-t) * edgeSum n X g)) ≤
          (2 : ℝ) ^ M * (2 * (2 * Real.exp 1) ^ n) := by
      have hX : ∀ X : Finset (Fin n),
          ∑ g : Pair n → Bool,
            (Real.exp (t * edgeSum n X g) + Real.exp ((-t) * edgeSum n X g)) ≤
            2 * ((2 : ℝ) ^ M * Real.exp (n : ℝ)) := by
        intro X
        rw [Finset.sum_add_distrib]
        have hpos := sum_exp_edgeSum_le n X t
        have hneg := sum_exp_edgeSum_le n X (-t)
        rw [hnt2] at hpos
        have hnt2' : (n : ℝ) ^ 2 * (-t) ^ 2 / 4 = (n : ℝ) := by
          rw [neg_sq]; exact hnt2
        rw [hnt2'] at hneg
        linarith
      calc
        ∑ X : Finset (Fin n), ∑ g : Pair n → Bool,
            (Real.exp (t * edgeSum n X g) + Real.exp ((-t) * edgeSum n X g))
            ≤ ∑ _X : Finset (Fin n), (2 * ((2 : ℝ) ^ M * Real.exp (n : ℝ))) :=
              Finset.sum_le_sum fun X _ => hX X
        _ = (2 : ℝ) ^ n * (2 * ((2 : ℝ) ^ M * Real.exp (n : ℝ))) := by
              simp [Finset.sum_const, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]
        _ = (2 : ℝ) ^ M * (2 * (2 * Real.exp 1) ^ n) := by
              have hexpn : Real.exp (n : ℝ) = (Real.exp 1) ^ n := by
                rw [← Real.exp_nat_mul, mul_one]
              rw [hexpn, mul_pow]
              ring
    have hstep3 : (2 : ℝ) ^ M * (2 * (2 * Real.exp 1) ^ n) <
        (2 : ℝ) ^ M * Real.exp (4 * (n : ℝ)) := by
      have he_lt : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have he_gt : 2 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have h1 : (2 * Real.exp 1) ^ n ≤ (6 : ℝ) ^ n := by
        exact pow_le_pow_left₀ (by positivity) (by linarith) n
      have h2 : (2 : ℝ) * (6 : ℝ) ^ n < (16 : ℝ) ^ n := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
        have h616 : (6 : ℝ) ^ k ≤ (16 : ℝ) ^ k :=
          pow_le_pow_left₀ (by positivity) (by norm_num) k
        have h6pos : (0 : ℝ) < (6 : ℝ) ^ k := by positivity
        rw [pow_succ', pow_succ']
        nlinarith
      have h3 : (16 : ℝ) ^ n ≤ Real.exp (4 * (n : ℝ)) := by
        have hexp4n : Real.exp (4 * (n : ℝ)) = ((Real.exp 1) ^ 4) ^ n := by
          rw [← pow_mul, ← Real.exp_nat_mul]
          push_cast
          ring_nf
        rw [hexp4n]
        refine pow_le_pow_left₀ (by positivity) ?_ n
        have : (2 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 :=
          pow_le_pow_left₀ (by positivity) he_gt.le 4
        linarith [show (2 : ℝ) ^ 4 = 16 by norm_num]
      have hstrict : 2 * (2 * Real.exp 1) ^ n < Real.exp (4 * (n : ℝ)) := by linarith
      exact mul_lt_mul_of_pos_left hstrict (by positivity)
    have hconst : ∑ _g : Pair n → Bool, Real.exp (4 * (n : ℝ)) =
        (2 : ℝ) ^ M * Real.exp (4 * (n : ℝ)) := by
      simp [Finset.sum_const, Fintype.card_bool, nsmul_eq_mul, M]
    rw [hconst]
    linarith
  obtain ⟨g, _, hg⟩ := Finset.exists_lt_of_sum_lt hsum_lt
  have hg_bound : ∀ X : Finset (Fin n), |edgeSum n X g| < B := by
    intro X
    have hsingle : Real.exp (t * |edgeSum n X g|) ≤
        ∑ X' : Finset (Fin n), Real.exp (t * |edgeSum n X' g|) :=
      Finset.single_le_sum (f := fun X' : Finset (Fin n) => Real.exp (t * |edgeSum n X' g|))
        (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ X)
    have hexp_lt : Real.exp (t * |edgeSum n X g|) < Real.exp (t * B) := by
      rw [htB]
      exact lt_of_le_of_lt hsingle hg
    exact lt_of_mul_lt_mul_left (Real.exp_lt_exp.mp hexp_lt) ht_pos.le
  let f : ℕ → ℕ → ℤ := fun x y =>
    if h : 1 ≤ x ∧ x ≤ n ∧ 1 ≤ y ∧ y ≤ n ∧ x < y then
      if g ⟨(⟨x - 1, by omega⟩, ⟨y - 1, by omega⟩), by simp [Fin.lt_def]; omega⟩ then 1 else -1
    else 1
  have hf : ∀ x y, f x y = 1 ∨ f x y = -1 := by
    intro x y
    dsimp only [f]
    split_ifs <;> simp
  have hmem : Nat.floor B ∈ {m : ℕ | ∃ f : ℕ → ℕ → ℤ, (∀ x y, f x y = 1 ∨ f x y = -1) ∧
      ∀ Y ⊆ Finset.Icc 1 n, imbalance f Y ≤ (m : ℤ)} := by
    refine ⟨f, hf, fun Y hY => ?_⟩
    let X : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.1 + 1 ∈ Y)
    let φ : Fin n → ℕ := fun i => i.1 + 1
    have hφ_inj : Function.Injective φ := fun a b h => Fin.ext (Nat.succ.inj h)
    have hYX : Y = X.image φ := by
      ext y
      simp only [Finset.mem_image, X, Finset.mem_filter, Finset.mem_univ, true_and, φ]
      constructor
      · intro hy
        have hyI := Finset.mem_Icc.mp (hY hy)
        refine ⟨⟨y - 1, by omega⟩, ?_, by simp; omega⟩
        have : y - 1 + 1 = y := by omega
        simpa [this] using hy
      · rintro ⟨i, hi, rfl⟩
        exact hi
    have hsum_eq :
        ((∑ x ∈ Y, ∑ y ∈ Y.filter (fun y => x < y), f x y : ℤ) : ℝ) = edgeSum n X g := by
      have h1 : ∑ x ∈ Y, ∑ y ∈ Y.filter (fun y => x < y), f x y =
          ∑ i ∈ X, ∑ j ∈ X.filter (fun j => i < j), f (φ i) (φ j) := by
        rw [hYX, Finset.sum_image (fun a _ b _ h => hφ_inj h)]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hfilt : (X.image φ).filter (fun y => φ i < y) =
            (X.filter (fun j => i < j)).image φ := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_image, φ]
          constructor
          · rintro ⟨⟨j, hjX, rfl⟩, hlt⟩
            exact ⟨j, ⟨hjX, Fin.lt_def.mpr (Nat.lt_of_succ_lt_succ hlt)⟩, rfl⟩
          · rintro ⟨j, ⟨hjX, hlt⟩, rfl⟩
            exact ⟨⟨j, hjX, rfl⟩, Nat.succ_lt_succ (Fin.lt_def.mp hlt)⟩
        rw [hfilt, Finset.sum_image (fun a _ b _ h => hφ_inj h)]
      rw [h1]
      push_cast
      have h2 : ∑ i ∈ X, ∑ j ∈ X.filter (fun j => i < j), (f (φ i) (φ j) : ℝ) =
          ∑ q ∈ (X ×ˢ X).filter (fun q : Fin n × Fin n => q.1 < q.2),
            (f (φ q.1) (φ q.2) : ℝ) := by
        simp only [Finset.sum_filter]
        rw [Finset.sum_product]
      rw [h2]
      unfold edgeSum
      refine (Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_).symm
      · intro p hp
        simp only [edgesIn, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp only [Finset.mem_filter, Finset.mem_product]
        exact ⟨hp, p.2⟩
      · intro p₁ _ p₂ _ h
        exact Subtype.ext h
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_product] at hq
        refine ⟨⟨q, hq.2⟩, ?_, rfl⟩
        simp only [edgesIn, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hq.1
      · intro p _
        rcases p with ⟨⟨i, j⟩, hij⟩
        have hcond : 1 ≤ φ i ∧ φ i ≤ n ∧ 1 ≤ φ j ∧ φ j ≤ n ∧ φ i < φ j := by
          dsimp only [φ]
          have hi := i.isLt
          have hj := j.isLt
          have hlt : i.1 < j.1 := Fin.lt_def.mp hij
          omega
        have hsub : (⟨(⟨φ i - 1, by omega⟩, ⟨φ j - 1, by omega⟩),
            by simp [Fin.lt_def]; omega⟩ : Pair n) = ⟨(i, j), hij⟩ := by
          apply Subtype.ext
          apply Prod.ext <;> apply Fin.ext <;> simp [φ]
        dsimp only [f]
        split_ifs with h
        · rw [hsub] at h; simp [boolSign, h]
        · rw [hsub] at h; simp [boolSign, h]
    have himb_lt : ((imbalance f Y : ℤ) : ℝ) < B := by
      unfold imbalance
      rw [Int.cast_abs, hsum_eq]
      exact hg_bound X
    have hnonneg : (0 : ℤ) ≤ imbalance f Y := abs_nonneg _
    have hnat : ((imbalance f Y).toNat : ℝ) ≤ B := by
      have hcast : ((imbalance f Y).toNat : ℤ) = imbalance f Y := Int.toNat_of_nonneg hnonneg
      have hcastR : ((imbalance f Y).toNat : ℝ) = ((imbalance f Y : ℤ) : ℝ) := by
        exact_mod_cast hcast
      linarith
    have hfloor : (imbalance f Y).toNat ≤ Nat.floor B := Nat.le_floor hnat
    have hcast : ((imbalance f Y).toNat : ℤ) = imbalance f Y := Int.toNat_of_nonneg hnonneg
    omega
  have hH : H n ≤ Nat.floor B := Nat.sInf_le hmem
  have hB_nonneg : 0 ≤ B := by positivity
  calc
    (H n : ℝ) ≤ (Nat.floor B : ℝ) := by exact_mod_cast hH
    _ ≤ B := Nat.floor_le hB_nonneg

end Helpers

theorem erdos_1028.variants.lower_bound :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) / 4 ≤ (H n : ℝ) := by
  rw [Filter.eventually_atTop]
  refine ⟨729, fun n hn => ?_⟩
  have hcube := cube_le_const_mul_H_sq n (by omega)
  have hnR : (729 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hH0 : (0 : ℝ) ≤ (H n : ℝ) := Nat.cast_nonneg _
  have hsq : (27 * (n : ℝ)) ^ 2 ≤ (108 * (H n : ℝ)) ^ 2 := by nlinarith
  have hlin : 27 * (n : ℝ) ≤ 108 * (H n : ℝ) := by nlinarith
  linarith

theorem erdos_1028.variants.upper_bound :
    (fun n => (H n : ℝ)) ≪ (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨2, Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact H_le_two_mul_rpow n hn

theorem erdos_1028.variants.erdos_spencer :
    (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) ≪ (fun n => (H n : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨108, Filter.eventually_atTop.mpr ⟨2, fun n hn => ?_⟩⟩
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hcube := cube_le_const_mul_H_sq n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hrpow_sq : ((n : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (n : ℝ) ^ 3 := by
    rw [rpow_three_halves_eq hn_pos, mul_pow, Real.sq_sqrt hn_pos.le]
    ring
  have hnn1 : 0 ≤ (n : ℝ) ^ (3 / 2 : ℝ) := by positivity
  have hnn2 : 0 ≤ 108 * (H n : ℝ) := by positivity
  nlinarith

end Erdos1028
