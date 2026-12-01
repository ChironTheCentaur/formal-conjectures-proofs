module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

open Filter Topology

namespace Erdos186

/-- A finite set $A$ of natural numbers is *non-averaging* if no $a \in A$ is the arithmetic mean
of at least two other elements of $A$: there is no $S \subseteq A \setminus \{a\}$ with
$|S| \geq 2$ and $\sum_{x \in S} x = |S| \cdot a$. -/
def NonAveraging (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ S ⊆ A.erase a, 2 ≤ S.card → (∑ x ∈ S, x) ≠ S.card * a

instance (A : Finset ℕ) : Decidable (NonAveraging A) := by
  unfold NonAveraging; infer_instance

/-- $F(N)$ is the maximal size of a non-averaging subset of $\{1, \dots, N\}$. -/
def F (N : ℕ) : ℕ :=
  (((Finset.Icc 1 N).powerset).filter NonAveraging).sup Finset.card

private lemma card_le_F {N : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N) (hna : NonAveraging A) :
    A.card ≤ F N :=
  Finset.le_sup (f := Finset.card) (by simp [hA, hna])

private def bosznayMap (q k : ℕ) : ℕ := (q ^ 3 + 1) * k + k ^ 2

private def bosznaySet (q : ℕ) : Finset ℕ := (Finset.Icc 1 q).image (bosznayMap q)

private lemma bosznayMap_strictMono (q : ℕ) : StrictMono (bosznayMap q) := by
  intro a b hab
  have h1 : (q ^ 3 + 1) * a < (q ^ 3 + 1) * b :=
    Nat.mul_lt_mul_of_pos_left hab (Nat.succ_pos _)
  have h2 : a ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left hab.le 2
  exact Nat.add_lt_add_of_lt_of_le h1 h2

private lemma bosznaySet_card (q : ℕ) : (bosznaySet q).card = q := by
  rw [bosznaySet, Finset.card_image_of_injective _ (bosznayMap_strictMono q).injective,
    Nat.card_Icc]
  omega

private lemma bosznaySet_subset_Icc {q N : ℕ} (hq : 1 ≤ q) (hN : 3 * q ^ 4 ≤ N) :
    bosznaySet q ⊆ Finset.Icc 1 N := by
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
  rw [Finset.mem_Icc] at hk ⊢
  constructor
  · have h1 : 1 ≤ (q ^ 3 + 1) * k := Nat.mul_pos (Nat.succ_pos _) hk.1
    dsimp [bosznayMap]
    omega
  · have h1 : (q ^ 3 + 1) * k ≤ (q ^ 3 + 1) * q := Nat.mul_le_mul_left _ hk.2
    have h2 : k ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hk.2 2
    have hq1 : q ≤ q ^ 4 := by
      calc q = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ 4 := Nat.pow_le_pow_right hq (by decide)
    have hq2 : q ^ 2 ≤ q ^ 4 := Nat.pow_le_pow_right hq (by decide)
    have h3 : (q ^ 3 + 1) * q + q ^ 2 = q ^ 4 + q + q ^ 2 := by ring
    dsimp [bosznayMap]
    omega

private lemma bosznaySet_nonAveraging (q : ℕ) : NonAveraging (bosznaySet q) := by
  intro a ha S hS hScard hsum
  rcases Finset.mem_image.mp ha with ⟨j, hj, rfl⟩
  let T : Finset ℕ := (Finset.Icc 1 q).filter (fun k => bosznayMap q k ∈ S)
  have hT_sub_erase : T ⊆ (Finset.Icc 1 q).erase j := by
    intro k hk
    rw [Finset.mem_filter] at hk
    rw [Finset.mem_erase]
    refine ⟨?_, hk.1⟩
    intro hkj
    subst hkj
    exact (Finset.mem_erase.mp (hS hk.2)).1 rfl
  have hT_image : T.image (bosznayMap q) = S := by
    ext x
    simp only [T, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨k, ⟨_, hkx⟩, rfl⟩
      exact hkx
    · intro hx
      have hxA : x ∈ bosznaySet q := Finset.erase_subset _ _ (hS hx)
      rcases Finset.mem_image.mp hxA with ⟨k, hk, rfl⟩
      exact ⟨k, ⟨hk, hx⟩, rfl⟩
  have hinj := (bosznayMap_strictMono q).injective
  have hcard : S.card = T.card := by
    rw [← hT_image, Finset.card_image_of_injective _ hinj]
  have hsumT : ∑ k ∈ T, bosznayMap q k = T.card * bosznayMap q j := by
    rw [← hcard, ← hsum, ← hT_image, Finset.sum_image (fun _ _ _ _ hxy => hinj hxy)]
  have hsumZ :
      ∑ k ∈ T, (((q : ℤ) ^ 3 + 1) * (k : ℤ) + (k : ℤ) ^ 2) =
        (T.card : ℤ) * (((q : ℤ) ^ 3 + 1) * (j : ℤ) + (j : ℤ) ^ 2) := by
    have h := congrArg (Nat.cast (R := ℤ)) hsumT
    push_cast [bosznayMap] at h
    exact h
  set M : ℤ := (q : ℤ) ^ 3 + 1
  set S1 : ℤ := ∑ k ∈ T, (k : ℤ)
  set S2 : ℤ := ∑ k ∈ T, (k : ℤ) ^ 2
  have hsplit : M * S1 + S2 = (T.card : ℤ) * (M * (j : ℤ) + (j : ℤ) ^ 2) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsumZ
    exact hsumZ
  have hkey : M * ((T.card : ℤ) * (j : ℤ) - S1) = S2 - (T.card : ℤ) * (j : ℤ) ^ 2 := by
    linear_combination -hsplit
  have hT_card_le : T.card ≤ q := by
    calc T.card ≤ (Finset.Icc 1 q).card :=
          Finset.card_le_card (hT_sub_erase.trans (Finset.erase_subset _ _))
      _ = q := by rw [Nat.card_Icc]; omega
  have hT_card_leZ : (T.card : ℤ) ≤ (q : ℤ) := by exact_mod_cast hT_card_le
  have hj_le : (j : ℤ) ≤ (q : ℤ) := by exact_mod_cast (Finset.mem_Icc.mp hj).2
  have hS2_nonneg : 0 ≤ S2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hS2_le : S2 ≤ (T.card : ℤ) * (q : ℤ) ^ 2 := by
    calc S2 ≤ ∑ _k ∈ T, (q : ℤ) ^ 2 := by
          refine Finset.sum_le_sum (fun k hk => ?_)
          have hk_le : (k : ℤ) ≤ (q : ℤ) := by
            exact_mod_cast (Finset.mem_Icc.mp (Finset.erase_subset _ _ (hT_sub_erase hk))).2
          exact pow_le_pow_left₀ (Nat.cast_nonneg k) hk_le 2
      _ = (T.card : ℤ) * (q : ℤ) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hsq_j_le : (j : ℤ) ^ 2 ≤ (q : ℤ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg j) hj_le 2
  have hsj2_nonneg : 0 ≤ (T.card : ℤ) * (j : ℤ) ^ 2 := by positivity
  have hsj2_le : (T.card : ℤ) * (j : ℤ) ^ 2 ≤ (T.card : ℤ) * (q : ℤ) ^ 2 :=
    mul_le_mul_of_nonneg_left hsq_j_le (Nat.cast_nonneg _)
  have hsq_bound : (T.card : ℤ) * (q : ℤ) ^ 2 ≤ (q : ℤ) ^ 3 := by
    calc (T.card : ℤ) * (q : ℤ) ^ 2 ≤ (q : ℤ) * (q : ℤ) ^ 2 :=
          mul_le_mul_of_nonneg_right hT_card_leZ (sq_nonneg _)
      _ = (q : ℤ) ^ 3 := by ring
  have hM_pos : 0 < M := by positivity
  have hD_zero : (T.card : ℤ) * (j : ℤ) - S1 = 0 := by
    by_contra hD
    rcases lt_or_gt_of_ne hD with hlt | hgt
    · have hle : (T.card : ℤ) * (j : ℤ) - S1 ≤ -1 := by omega
      have hmul : M * ((T.card : ℤ) * (j : ℤ) - S1) ≤ M * (-1) :=
        mul_le_mul_of_nonneg_left hle hM_pos.le
      linarith
    · have hge : 1 ≤ (T.card : ℤ) * (j : ℤ) - S1 := by omega
      have hmul : M * 1 ≤ M * ((T.card : ℤ) * (j : ℤ) - S1) :=
        mul_le_mul_of_nonneg_left hge hM_pos.le
      linarith
  have hS1_eq : S1 = (T.card : ℤ) * (j : ℤ) := by linarith
  have hS2_eq : S2 = (T.card : ℤ) * (j : ℤ) ^ 2 := by
    rw [hD_zero, mul_zero] at hkey
    linarith
  have hvar : ∑ k ∈ T, ((k : ℤ) - (j : ℤ)) ^ 2 = 0 := by
    have hexp :
        ∑ k ∈ T, ((k : ℤ) - (j : ℤ)) ^ 2 =
          S2 - 2 * (j : ℤ) * S1 + (T.card : ℤ) * (j : ℤ) ^ 2 := by
      have h1 : ∀ k ∈ T, ((k : ℤ) - (j : ℤ)) ^ 2 =
          (k : ℤ) ^ 2 - 2 * (j : ℤ) * (k : ℤ) + (j : ℤ) ^ 2 := fun _ _ => by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    rw [hexp, hS1_eq, hS2_eq]
    ring
  have hT_nonempty : T.Nonempty := Finset.card_pos.mp (by omega)
  rcases hT_nonempty with ⟨k, hk⟩
  have hzero : ((k : ℤ) - (j : ℤ)) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hvar k hk
  have hkj : k = j := by
    have : (k : ℤ) = (j : ℤ) := sub_eq_zero.mp (sq_eq_zero_iff.mp hzero)
    exact_mod_cast this
  exact (Finset.mem_erase.mp (hT_sub_erase hk)).1 hkj

/-- The lower bound $N^{1/4}\ll F(N)$ is due to Bosznay [Bo89]. -/
theorem erdos_186.variants.bosznay :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, c * (N : ℝ) ^ ((1 : ℝ) / 4) ≤ F N := by
  refine ⟨1 / 4, by norm_num, Filter.eventually_atTop.mpr ⟨3, fun N hN => ?_⟩⟩
  let m : ℕ := Nat.sqrt (N / 3)
  let q : ℕ := Nat.sqrt m
  have hm_ge : 1 ≤ m := Nat.le_sqrt.mpr (by omega)
  have hq_ge : 1 ≤ q := Nat.le_sqrt.mpr (by omega)
  have hq_sq : q ^ 2 ≤ m := by
    simpa [sq] using Nat.sqrt_le m
  have hm_sq : m ^ 2 ≤ N / 3 := by
    simpa [sq] using Nat.sqrt_le (N / 3)
  have hq4_le : q ^ 4 ≤ N / 3 := by
    calc q ^ 4 = (q ^ 2) ^ 2 := by ring
      _ ≤ m ^ 2 := Nat.pow_le_pow_left hq_sq 2
      _ ≤ N / 3 := hm_sq
  have h3q4 : 3 * q ^ 4 ≤ N := by omega
  have hq_le_F : q ≤ F N := by
    calc q = (bosznaySet q).card := (bosznaySet_card q).symm
      _ ≤ F N := card_le_F (bosznaySet_subset_Icc hq_ge h3q4) (bosznaySet_nonAveraging q)
  have hm_lt : m < (q + 1) ^ 2 := by
    simpa [sq] using Nat.lt_succ_sqrt m
  have hN3_lt : N / 3 < (m + 1) ^ 2 := by
    simpa [sq] using Nat.lt_succ_sqrt (N / 3)
  have hN3_lt4 : N / 3 < (q + 1) ^ 4 := by
    calc N / 3 < (m + 1) ^ 2 := hN3_lt
      _ ≤ ((q + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left hm_lt 2
      _ = (q + 1) ^ 4 := by ring
  have hqp1_le : (q + 1) ^ 4 ≤ (2 * q) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have hN_le : N ≤ (4 * q) ^ 4 := by
    have h1 : N < 3 * (q + 1) ^ 4 := by omega
    have h2 : 3 * (2 * q) ^ 4 = 48 * q ^ 4 := by ring
    have h3 : (4 * q) ^ 4 = 256 * q ^ 4 := by ring
    omega
  have hN_leR : (N : ℝ) ≤ (4 * (q : ℝ)) ^ (4 : ℕ) := by
    exact_mod_cast hN_le
  have hrpow : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ 4 * (q : ℝ) := by
    calc (N : ℝ) ^ ((1 : ℝ) / 4)
        ≤ ((4 * (q : ℝ)) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) :=
          Real.rpow_le_rpow (Nat.cast_nonneg N) hN_leR (by norm_num)
      _ = ((4 * (q : ℝ)) ^ ((4 : ℕ) : ℝ)) ^ ((1 : ℝ) / 4) := by
          rw [Real.rpow_natCast]
      _ = (4 * (q : ℝ)) ^ (((4 : ℕ) : ℝ) * ((1 : ℝ) / 4)) := by
          rw [← Real.rpow_mul (by positivity)]
      _ = 4 * (q : ℝ) := by
          rw [show ((4 : ℕ) : ℝ) * ((1 : ℝ) / 4) = 1 by norm_num, Real.rpow_one]
  have hq_le_FR : (q : ℝ) ≤ (F N : ℝ) := by exact_mod_cast hq_le_F
  linarith

end Erdos186
