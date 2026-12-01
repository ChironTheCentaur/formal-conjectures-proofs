module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Int.Interval
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Topology.Instances.ENNReal.Lemmas

@[expose] public section

namespace Erdos264

open Filter

open scoped ENNReal Asymptotics

/--
A sequence $a_n$ of integers is called an irrationality sequence if for every bounded sequence of
integers $b_n$ with $a_n + b_n \neq 0$ and $b_n \neq 0$ for all $n$, the sum
$\sum \frac{1}{a_n + b_n}$ is irrational.
-/
def IsIrrationalitySequence (a : ℕ → ℕ) : Prop := ∀ b : ℕ → ℤ,
  BddAbove (Set.range b) → BddBelow (Set.range b) →
  0 ∉ Set.range (fun n ↦ (a n : ℤ) + b n) → 0 ∉ Set.range b →
  Irrational (∑' n, (1 : ℝ) / ((a n : ℤ) + b n))

private lemma step_cover {A L' U' r : ℝ} {B : ℕ}
    (hB : 1 ≤ B) (hA : (2 * B : ℝ) < A)
    (hW : 4 / A ^ 2 ≤ U' - L')
    (hrL : 1 / (A + B) + L' ≤ r)
    (hrU : r ≤ 1 / (A - B) + U') :
    ∃ b : ℤ, (-(B : ℤ) ≤ b ∧ b ≤ (B : ℤ) ∧ b ≠ 0) ∧
      (L' ≤ r - 1 / (A + b) ∧ r - 1 / (A + b) ≤ U') := by
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hA2 : (2 : ℝ) < A := by linarith
  have hA0 : (0 : ℝ) < A := by linarith
  let x : ℝ := r - U'
  let y : ℝ := r - L'
  let S : Finset ℤ := (Finset.Icc (-(B : ℤ)) (B : ℤ)).erase 0
  let T : Finset ℤ := S.filter (fun b => 1 / (A + (b : ℝ)) ≤ y)
  have hBT : (B : ℤ) ∈ T := by
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · refine Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩
    · show 1 / (A + ((B : ℤ) : ℝ)) ≤ r - L'
      push_cast
      linarith
  have hTne : T.Nonempty := ⟨(B : ℤ), hBT⟩
  let b : ℤ := T.min' hTne
  have hbT : b ∈ T := Finset.min'_mem T hTne
  have hbS : b ∈ S := (Finset.mem_filter.mp hbT).1
  have hby : 1 / (A + (b : ℝ)) ≤ y := (Finset.mem_filter.mp hbT).2
  have hb0 : b ≠ 0 := (Finset.mem_erase.mp hbS).1
  have hb_lo : -(B : ℤ) ≤ b := (Finset.mem_Icc.mp (Finset.mem_erase.mp hbS).2).1
  have hb_hi : b ≤ (B : ℤ) := (Finset.mem_Icc.mp (Finset.mem_erase.mp hbS).2).2
  have hxb : x ≤ 1 / (A + (b : ℝ)) := by
    by_cases hbe : b = -(B : ℤ)
    · rw [hbe]
      show r - U' ≤ 1 / (A + ((-(B : ℤ) : ℤ) : ℝ))
      simp only [Int.cast_neg, Int.cast_natCast, ← sub_eq_add_neg]
      linarith
    · let b' : ℤ := if b = 1 then -1 else b - 1
      have hb'S : b' ∈ S := by
        dsimp [b', S]
        split_ifs with hb1
        · exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
        · exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
      have hb'_lt : b' < b := by
        dsimp [b']
        split_ifs <;> omega
      have hb'nT : b' ∉ T := by
        intro hmem
        have hle : b ≤ b' := Finset.min'_le T b' hmem
        omega
      have hy_lt : y < 1 / (A + (b' : ℝ)) :=
        lt_of_not_ge fun hle => hb'nT (Finset.mem_filter.mpr ⟨hb'S, hle⟩)
      have hgap : 1 / (A + (b' : ℝ)) - 1 / (A + (b : ℝ)) ≤ 4 / A ^ 2 := by
        dsimp [b']
        split_ifs with hb1
        · rw [hb1]
          have h1 : (0 : ℝ) < A - 1 := by linarith
          have h2 : (0 : ℝ) < A + 1 := by linarith
          have h3 : (0 : ℝ) < A ^ 2 := sq_pos_of_pos hA0
          have heq : 1 / (A + ((-1 : ℤ) : ℝ)) - 1 / (A + ((1 : ℤ) : ℝ)) =
              2 / ((A - 1) * (A + 1)) := by
            rw [show A + ((-1 : ℤ) : ℝ) = A - 1 by push_cast; ring,
                show A + ((1 : ℤ) : ℝ) = A + 1 by push_cast; ring]
            field_simp
            ring
          rw [heq, div_le_div_iff₀ (mul_pos h1 h2) h3]
          nlinarith
        · have hb'lo : -(B : ℤ) ≤ b - 1 := by omega
          have hb'loR : -(B : ℝ) ≤ (b : ℝ) - 1 := by exact_mod_cast hb'lo
          have h1 : A / 2 < A + (b : ℝ) - 1 := by linarith
          have h2 : A / 2 < A + (b : ℝ) := by linarith
          have h1pos : (0 : ℝ) < A + (b : ℝ) - 1 := by linarith
          have h2pos : (0 : ℝ) < A + (b : ℝ) := by linarith
          have h3 : (0 : ℝ) < A ^ 2 := sq_pos_of_pos hA0
          have heq : 1 / (A + ((b - 1 : ℤ) : ℝ)) - 1 / (A + (b : ℝ)) =
              1 / ((A + (b : ℝ) - 1) * (A + (b : ℝ))) := by
            rw [show A + ((b - 1 : ℤ) : ℝ) = A + (b : ℝ) - 1 by push_cast; ring]
            have hne1 : A + (b : ℝ) - 1 ≠ 0 := ne_of_gt h1pos
            have hne2 : A + (b : ℝ) ≠ 0 := ne_of_gt h2pos
            field_simp
            ring
          rw [heq, div_le_div_iff₀ (mul_pos h1pos h2pos) h3]
          nlinarith
      dsimp [x, y] at hy_lt ⊢
      linarith
  exact ⟨b, ⟨hb_lo, hb_hi, hb0⟩, ⟨by dsimp [y] at hby; linarith, by dsimp [x] at hxb; linarith⟩⟩

private lemma tsum_Ioi_eq_tsum_nat_add (f : ℕ → ℝ) (m : ℕ) :
    (∑' k : Set.Ioi m, f k) = ∑' k : ℕ, f (k + (m + 1)) := by
  let e : ℕ ≃ Set.Ioi m :=
    { toFun := fun k => ⟨k + (m + 1), by simp only [Set.mem_Ioi]; omega⟩
      invFun := fun k => k.1 - (m + 1)
      left_inv := fun k => by dsimp; omega
      right_inv := fun k => by
        ext
        have hk : m < k.1 := k.2
        dsimp
        omega }
  exact (e.tsum_eq (fun k : Set.Ioi m => f k.1)).symm

/--
Kovač and Tao [KoTa24] generally proved that any strictly increasing sequence of positive integers
$a_n$ such that $\sum \frac{1}{a_n}$ converges and
$$
  \liminf_{n \to \infty} (a_n^2 \sum_{k > n} \frac{1}{a_k^2}) > 0
$$
is not an irrationality sequence.
-/
theorem erdos_264.variants.ko_tao_neg {a : ℕ → ℕ} (h₁ : StrictMono a) (h₂ : 0 ∉ Set.range a)
    (h₃ : Summable ((1 : ℝ) / a ·))
    (h₄ : ∃ C > 0, ∀ᶠ n in atTop, C ≤ a n ^ 2 * ∑' k : Set.Ioi n, (1 : ℝ) / a k ^ 2) :
    ¬IsIrrationalitySequence a := by
  intro his
  have ha_ge : ∀ n, n ≤ a n := h₁.id_le
  have ha_pos : ∀ n, 1 ≤ a n := by
    intro n
    have hne : a n ≠ 0 := fun h0 => h₂ ⟨n, h0⟩
    omega
  have ha_posR : ∀ n, (0 : ℝ) < a n := fun n => by exact_mod_cast ha_pos n
  rcases h₄ with ⟨C, hC_pos, hC_ev⟩
  rcases Filter.eventually_atTop.mp hC_ev with ⟨N₁, hN₁⟩
  let B : ℕ := max 1 (Nat.ceil (2 / C))
  have hB1 : 1 ≤ B := le_max_left 1 _
  have hB_ge_ceil : (2 : ℝ) / C ≤ (B : ℝ) :=
    le_trans (Nat.le_ceil (2 / C)) (by exact_mod_cast le_max_right 1 (Nat.ceil (2 / C)))
  have hBC : (4 : ℝ) ≤ (2 * (B : ℝ)) * C := by
    have h1 : (2 : ℝ) ≤ (B : ℝ) * C := (div_le_iff₀ hC_pos).mp hB_ge_ceil
    linarith
  let N₀ : ℕ := max N₁ (2 * B + 2)
  have hN₀_N₁ : N₁ ≤ N₀ := le_max_left _ _
  have hN₀_B : 2 * B + 2 ≤ N₀ := le_max_right _ _
  have ha_big : ∀ k, N₀ < k → (2 * (B : ℝ)) < (a k : ℝ) := by
    intro k hk
    have h1 : 2 * B + 2 < a k := lt_of_le_of_lt hN₀_B (lt_of_lt_of_le hk (ha_ge k))
    have h2 : (2 * B + 2 : ℝ) < (a k : ℝ) := by exact_mod_cast h1
    linarith
  let fL : ℕ → ℝ := fun k => if N₀ < k then 1 / ((a k : ℝ) + B) else 0
  let fU : ℕ → ℝ := fun k => if N₀ < k then 1 / ((a k : ℝ) - B) else 0
  let L : ℕ → ℝ := fun m => ∑' k : ℕ, fL (k + (m + 1))
  let U : ℕ → ℝ := fun m => ∑' k : ℕ, fU (k + (m + 1))
  have hfL_nonneg : ∀ k, 0 ≤ fL k := by
    intro k
    dsimp [fL]
    split_ifs
    · positivity
    · exact le_rfl
  have hfL_sum : Summable fL := by
    refine Summable.of_nonneg_of_le hfL_nonneg (fun k => ?_) h₃
    dsimp [fL]
    split_ifs with hk
    · have hpos : (0 : ℝ) < a k := ha_posR k
      have hle : (a k : ℝ) ≤ (a k : ℝ) + B := by linarith [show (0 : ℝ) ≤ B by positivity]
      exact one_div_le_one_div_of_le hpos hle
    · positivity
  have hfU_nonneg : ∀ k, 0 ≤ fU k := by
    intro k
    dsimp [fU]
    split_ifs with hk
    · have := ha_big k hk
      have hpos : (0 : ℝ) < (a k : ℝ) - B := by linarith [show (0 : ℝ) ≤ B by positivity]
      positivity
    · exact le_rfl
  have hfU_sum : Summable fU := by
    refine Summable.of_nonneg_of_le hfU_nonneg (fun k => ?_) (h₃.mul_left 2)
    dsimp [fU]
    split_ifs with hk
    · have hbig : (2 * (B : ℝ)) < (a k : ℝ) := ha_big k hk
      have hpos : (0 : ℝ) < (a k : ℝ) / 2 := by linarith [ha_posR k]
      have hle : (a k : ℝ) / 2 ≤ (a k : ℝ) - B := by linarith
      calc
        1 / ((a k : ℝ) - B) ≤ 1 / ((a k : ℝ) / 2) := one_div_le_one_div_of_le hpos hle
        _ = 2 * ((1 : ℝ) / (a k : ℝ)) := by ring
    · have hpos : (0 : ℝ) ≤ (1 : ℝ) / (a k : ℝ) := by positivity
      linarith
  have hsq_sum : Summable (fun k : ℕ => (1 : ℝ) / (a k : ℝ) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) h₃
    have h1 : (1 : ℝ) ≤ (a k : ℝ) := by exact_mod_cast ha_pos k
    have hpos : (0 : ℝ) < (a k : ℝ) := ha_posR k
    have hle : (a k : ℝ) ≤ (a k : ℝ) ^ 2 := by nlinarith
    exact one_div_le_one_div_of_le hpos hle
  have hL_nonneg : ∀ m, 0 ≤ L m := fun m => tsum_nonneg (fun k => hfL_nonneg _)
  have hL_rec : ∀ m, N₀ ≤ m → L m = 1 / ((a (m + 1) : ℝ) + B) + L (m + 1) := by
    intro m hm
    have hsum : Summable (fun k => fL (k + (m + 1))) :=
      (summable_nat_add_iff (m + 1)).mpr hfL_sum
    have h1 := hsum.tsum_eq_zero_add
    dsimp [L]
    rw [h1]
    have hlt : N₀ < m + 1 := by omega
    have h0 : fL (0 + (m + 1)) = 1 / ((a (m + 1) : ℝ) + B) := by
      simp [fL, hlt]
    rw [h0]
    congr 1
    refine tsum_congr (fun k => ?_)
    congr 1
    omega
  have hU_rec : ∀ m, N₀ ≤ m → U m = 1 / ((a (m + 1) : ℝ) - B) + U (m + 1) := by
    intro m hm
    have hsum : Summable (fun k => fU (k + (m + 1))) :=
      (summable_nat_add_iff (m + 1)).mpr hfU_sum
    have h1 := hsum.tsum_eq_zero_add
    dsimp [U]
    rw [h1]
    have hlt : N₀ < m + 1 := by omega
    have h0 : fU (0 + (m + 1)) = 1 / ((a (m + 1) : ℝ) - B) := by
      simp [fU, hlt]
    rw [h0]
    congr 1
    refine tsum_congr (fun k => ?_)
    congr 1
    omega
  have hwidth : ∀ m, N₀ ≤ m → 4 / (a m : ℝ) ^ 2 ≤ U m - L m := by
    intro m hm
    have hsumU : Summable (fun k => fU (k + (m + 1))) :=
      (summable_nat_add_iff (m + 1)).mpr hfU_sum
    have hsumL : Summable (fun k => fL (k + (m + 1))) :=
      (summable_nat_add_iff (m + 1)).mpr hfL_sum
    have hsumSq : Summable (fun k => (2 * (B : ℝ)) * ((1 : ℝ) / (a (k + (m + 1)) : ℝ) ^ 2)) :=
      ((summable_nat_add_iff (m + 1)).mpr hsq_sum).mul_left (2 * (B : ℝ))
    have hsub : U m - L m = ∑' k : ℕ, (fU (k + (m + 1)) - fL (k + (m + 1))) :=
      (hsumU.tsum_sub hsumL).symm
    have hle_tsum :
        (∑' k : ℕ, (2 * (B : ℝ)) * ((1 : ℝ) / (a (k + (m + 1)) : ℝ) ^ 2)) ≤ U m - L m := by
      rw [hsub]
      refine hsumSq.tsum_le_tsum (fun k => ?_) (hsumU.sub hsumL)
      have hk : N₀ < k + (m + 1) := by omega
      have hbig : (2 * (B : ℝ)) < (a (k + (m + 1)) : ℝ) := ha_big _ hk
      have hB0 : (0 : ℝ) ≤ (B : ℝ) := by positivity
      have hpos1 : (0 : ℝ) < (a (k + (m + 1)) : ℝ) - B := by linarith
      have hpos2 : (0 : ℝ) < (a (k + (m + 1)) : ℝ) + B := by linarith
      have hposA : (0 : ℝ) < (a (k + (m + 1)) : ℝ) := ha_posR _
      have hdiff : fU (k + (m + 1)) - fL (k + (m + 1)) =
          (2 * (B : ℝ)) / (((a (k + (m + 1)) : ℝ) - B) * ((a (k + (m + 1)) : ℝ) + B)) := by
        simp only [fU, fL, hk, ↓reduceIte]
        field_simp
        ring
      rw [hdiff]
      have hmul_le : ((a (k + (m + 1)) : ℝ) - B) * ((a (k + (m + 1)) : ℝ) + B) ≤
          (a (k + (m + 1)) : ℝ) ^ 2 := by
        nlinarith
      have hmul_pos : (0 : ℝ) < ((a (k + (m + 1)) : ℝ) - B) * ((a (k + (m + 1)) : ℝ) + B) :=
        mul_pos hpos1 hpos2
      have hinv := one_div_le_one_div_of_le hmul_pos hmul_le
      calc
        (2 * (B : ℝ)) * ((1 : ℝ) / (a (k + (m + 1)) : ℝ) ^ 2)
            ≤ (2 * (B : ℝ)) * (1 / (((a (k + (m + 1)) : ℝ) - B) * ((a (k + (m + 1)) : ℝ) + B))) :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = (2 * (B : ℝ)) / (((a (k + (m + 1)) : ℝ) - B) * ((a (k + (m + 1)) : ℝ) + B)) := by
          ring
    have hm1 : N₁ ≤ m := le_trans hN₀_N₁ hm
    have hCm : C ≤ (a m : ℝ) ^ 2 * ∑' k : Set.Ioi m, (1 : ℝ) / (a k : ℝ) ^ 2 := by
      have hraw := hN₁ m hm1
      simpa only [Nat.cast_pow] using hraw
    have htail_eq :
        (∑' k : Set.Ioi m, (1 : ℝ) / (a k : ℝ) ^ 2) =
          ∑' k : ℕ, (1 : ℝ) / (a (k + (m + 1)) : ℝ) ^ 2 :=
      tsum_Ioi_eq_tsum_nat_add (fun k => (1 : ℝ) / (a k : ℝ) ^ 2) m
    have hAm2_pos : (0 : ℝ) < (a m : ℝ) ^ 2 := sq_pos_of_pos (ha_posR m)
    have hCdiv : C / (a m : ℝ) ^ 2 ≤ ∑' k : ℕ, (1 : ℝ) / (a (k + (m + 1)) : ℝ) ^ 2 := by
      rw [← htail_eq, div_le_iff₀' hAm2_pos]
      exact hCm
    calc
      4 / (a m : ℝ) ^ 2 ≤ ((2 * (B : ℝ)) * C) / (a m : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right hBC (le_of_lt hAm2_pos)
      _ = (2 * (B : ℝ)) * (C / (a m : ℝ) ^ 2) := by ring
      _ ≤ (2 * (B : ℝ)) * ∑' k : ℕ, (1 : ℝ) / (a (k + (m + 1)) : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hCdiv (by positivity)
      _ = ∑' k : ℕ, (2 * (B : ℝ)) * ((1 : ℝ) / (a (k + (m + 1)) : ℝ) ^ 2) :=
        tsum_mul_left.symm
      _ ≤ U m - L m := hle_tsum
  let P : ℝ := ∑ k ∈ Finset.range (N₀ + 1), (1 : ℝ) / ((a k : ℝ) + 1)
  have hLU0 : L N₀ < U N₀ := by
    have hw := hwidth N₀ le_rfl
    have hpos : (0 : ℝ) < 4 / (a N₀ : ℝ) ^ 2 := by
      have := ha_posR N₀
      positivity
    linarith
  obtain ⟨q, hqL, hqU⟩ := exists_rat_btwn (show P + L N₀ < P + U N₀ by linarith)
  have hcover : ∀ (m : ℕ) (r : ℝ), L (N₀ + m) ≤ r → r ≤ U (N₀ + m) →
      ∃ b : ℤ, (-(B : ℤ) ≤ b ∧ b ≤ (B : ℤ) ∧ b ≠ 0) ∧
        (L (N₀ + (m + 1)) ≤ r - 1 / ((a (N₀ + m + 1) : ℝ) + b) ∧
          r - 1 / ((a (N₀ + m + 1) : ℝ) + b) ≤ U (N₀ + (m + 1))) := by
    intro m r hrL hrU
    have hLr : L (N₀ + m) = 1 / ((a (N₀ + m + 1) : ℝ) + B) + L (N₀ + m + 1) :=
      hL_rec (N₀ + m) (Nat.le_add_right N₀ m)
    have hUr : U (N₀ + m) = 1 / ((a (N₀ + m + 1) : ℝ) - B) + U (N₀ + m + 1) :=
      hU_rec (N₀ + m) (Nat.le_add_right N₀ m)
    have hwm : 4 / (a (N₀ + m + 1) : ℝ) ^ 2 ≤ U (N₀ + m + 1) - L (N₀ + m + 1) :=
      hwidth (N₀ + m + 1) (by omega)
    have hbig : (2 * (B : ℝ)) < (a (N₀ + m + 1) : ℝ) := ha_big _ (by omega)
    simpa only [Nat.add_assoc] using
      step_cover hB1 hbig hwm (by linarith) (by linarith)
  let state : (m : ℕ) → { r : ℝ // L (N₀ + m) ≤ r ∧ r ≤ U (N₀ + m) } :=
    Nat.rec ⟨(q : ℝ) - P, ⟨by linarith, by linarith⟩⟩ fun m s =>
      let b := Classical.choose (hcover m s.1 s.2.1 s.2.2)
      let hb := Classical.choose_spec (hcover m s.1 s.2.1 s.2.2)
      ⟨s.1 - 1 / ((a (N₀ + m + 1) : ℝ) + b), hb.2⟩
  let b_tail : ℕ → ℤ := fun m =>
    Classical.choose (hcover m (state m).1 (state m).2.1 (state m).2.2)
  have hb_tail_spec : ∀ m, -(B : ℤ) ≤ b_tail m ∧ b_tail m ≤ (B : ℤ) ∧ b_tail m ≠ 0 :=
    fun m => (Classical.choose_spec (hcover m (state m).1 (state m).2.1 (state m).2.2)).1
  have hstate_succ : ∀ m,
      (state (m + 1)).1 = (state m).1 - 1 / ((a (N₀ + m + 1) : ℝ) + (b_tail m : ℝ)) :=
    fun _ => rfl
  let b : ℕ → ℤ := fun k => if k ≤ N₀ then 1 else b_tail (k - (N₀ + 1))
  have hb_bddAbove : BddAbove (Set.range b) := by
    refine ⟨(B : ℤ), ?_⟩
    rintro _ ⟨k, rfl⟩
    dsimp [b]
    split_ifs
    · exact_mod_cast hB1
    · exact (hb_tail_spec _).2.1
  have hb_bddBelow : BddBelow (Set.range b) := by
    refine ⟨-(B : ℤ), ?_⟩
    rintro _ ⟨k, rfl⟩
    dsimp [b]
    split_ifs
    · omega
    · exact (hb_tail_spec _).1
  have hab_nz : 0 ∉ Set.range (fun n ↦ (a n : ℤ) + b n) := by
    rintro ⟨k, hk⟩
    dsimp [b] at hk
    split_ifs at hk with hkle
    · have := ha_pos k
      omega
    · have hlo := (hb_tail_spec (k - (N₀ + 1))).1
      have hge := ha_ge k
      omega
  have hb_nz : 0 ∉ Set.range b := by
    rintro ⟨k, hk⟩
    dsimp [b] at hk
    split_ifs at hk
    · omega
    · exact (hb_tail_spec _).2.2 hk
  have hirr : Irrational (∑' n, (1 : ℝ) / ((a n : ℤ) + b n)) :=
    his b hb_bddAbove hb_bddBelow hab_nz hb_nz
  let term : ℕ → ℝ := fun n => (1 : ℝ) / ((a n : ℤ) + b n)
  have hterm_sum : Summable term := by
    refine (summable_nat_add_iff (N₀ + 1)).mp ?_
    refine Summable.of_nonneg_of_le (fun m => ?_) (fun m => ?_)
      ((summable_nat_add_iff (N₀ + 1)).mpr hfU_sum)
    · have hk : N₀ < m + (N₀ + 1) := by omega
      have hnotle : ¬ (m + (N₀ + 1) ≤ N₀) := by omega
      have hlo : -(B : ℤ) ≤ b_tail (m + (N₀ + 1) - (N₀ + 1)) := (hb_tail_spec _).1
      have hloR : -(B : ℝ) ≤ (b_tail (m + (N₀ + 1) - (N₀ + 1)) : ℝ) := by exact_mod_cast hlo
      have hbig := ha_big (m + (N₀ + 1)) hk
      have hpos : (0 : ℝ) < (a (m + (N₀ + 1)) : ℝ) + (b_tail (m + (N₀ + 1) - (N₀ + 1)) : ℝ) := by
        linarith [show (0 : ℝ) ≤ (B : ℝ) by positivity]
      simp only [term, b, hnotle, ↓reduceIte, Int.cast_natCast]
      positivity
    · have hk : N₀ < m + (N₀ + 1) := by omega
      have hnotle : ¬ (m + (N₀ + 1) ≤ N₀) := by omega
      have hlo : -(B : ℤ) ≤ b_tail (m + (N₀ + 1) - (N₀ + 1)) := (hb_tail_spec _).1
      have hloR : -(B : ℝ) ≤ (b_tail (m + (N₀ + 1) - (N₀ + 1)) : ℝ) := by exact_mod_cast hlo
      have hbig := ha_big (m + (N₀ + 1)) hk
      have hpos : (0 : ℝ) < (a (m + (N₀ + 1)) : ℝ) - B := by
        linarith [show (0 : ℝ) ≤ (B : ℝ) by positivity]
      simp only [term, b, fU, hnotle, hk, ↓reduceIte, Int.cast_natCast]
      exact one_div_le_one_div_of_le hpos (by linarith)
  have hpsum : ∀ m : ℕ, (∑ k ∈ Finset.range (N₀ + 1 + m), term k) = (q : ℝ) - (state m).1 := by
    intro m
    induction m with
    | zero =>
      have hsumP : (∑ k ∈ Finset.range (N₀ + 1), term k) = P := by
        refine Finset.sum_congr rfl (fun k hk => ?_)
        have hkle : k ≤ N₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        simp only [term, b, hkle, ↓reduceIte, Int.cast_natCast, Int.cast_one]
      change (∑ k ∈ Finset.range (N₀ + 1), term k) = (q : ℝ) - ((q : ℝ) - P)
      rw [hsumP]
      ring
    | succ m ih =>
      rw [show N₀ + 1 + (m + 1) = (N₀ + 1 + m) + 1 by omega, Finset.sum_range_succ, ih,
        hstate_succ m]
      have hnotle : ¬ (N₀ + 1 + m ≤ N₀) := by omega
      have hsub : N₀ + 1 + m - (N₀ + 1) = m := by omega
      have hidx : N₀ + 1 + m = N₀ + m + 1 := by omega
      have hterm_eq : term (N₀ + 1 + m) = 1 / ((a (N₀ + m + 1) : ℝ) + (b_tail m : ℝ)) := by
        simp only [term, b, hnotle, ↓reduceIte, hsub, Int.cast_natCast]
        rw [hidx]
      rw [hterm_eq]
      ring
  have hU_tendsto : Tendsto (fun m => U (N₀ + m)) atTop (nhds 0) := by
    have heq : (fun m => U (N₀ + m)) =
        fun m => (∑' i, fU i) - ∑ i ∈ Finset.range (m + (N₀ + 1)), fU i := by
      funext m
      have h1 := hfU_sum.sum_add_tsum_nat_add (m + (N₀ + 1))
      have h2 : U (N₀ + m) = ∑' k : ℕ, fU (k + (m + (N₀ + 1))) := by
        dsimp [U]
        refine tsum_congr (fun k => ?_)
        congr 1
        omega
      linarith
    rw [heq]
    have hlim : Tendsto (fun m => ∑ i ∈ Finset.range (m + (N₀ + 1)), fU i) atTop
        (nhds (∑' i, fU i)) :=
      hfU_sum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat (N₀ + 1))
    simpa only [sub_self] using (tendsto_const_nhds (x := ∑' i, fU i)).sub hlim
  have hrem_tendsto : Tendsto (fun m => (state m).1) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hU_tendsto ?_ ?_
    · intro m
      exact le_trans (hL_nonneg (N₀ + m)) (state m).2.1
    · intro m
      exact (state m).2.2
  have hlim1 : Tendsto (fun m => ∑ k ∈ Finset.range (N₀ + 1 + m), term k) atTop (nhds (q : ℝ)) := by
    simp_rw [hpsum]
    simpa only [sub_zero] using (tendsto_const_nhds (x := (q : ℝ))).sub hrem_tendsto
  have hlim2 : Tendsto (fun m => ∑ k ∈ Finset.range (N₀ + 1 + m), term k) atTop
      (nhds (∑' n, term n)) := by
    have hcomp := hterm_sum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat (N₀ + 1))
    refine hcomp.congr (fun m => ?_)
    dsimp [Function.comp]
    rw [show m + (N₀ + 1) = N₀ + 1 + m by omega]
  have htsum_eq : (∑' n, term n) = (q : ℝ) := tendsto_nhds_unique hlim2 hlim1
  change Irrational (∑' n, term n) at hirr
  rw [htsum_eq] at hirr
  exact Rat.not_irrational q hirr

/--
$2^n$ is not an irrationality sequence, as proved by Kovač and Tao [KoTa24].
-/
theorem erdos_264.parts.i : ¬IsIrrationalitySequence (2 ^ ·) := by
  refine erdos_264.variants.ko_tao_neg ?_ ?_ ?_ ?_
  · refine strictMono_nat_of_lt_succ (fun n => ?_)
    have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
    calc
      2 ^ n < 2 ^ n + 2 ^ n := Nat.lt_add_of_pos_right hpos
      _ = 2 ^ (n + 1) := by ring
  · rintro ⟨n, hn⟩
    exact pow_ne_zero n (by norm_num) hn
  · have heq : (fun n : ℕ => (1 : ℝ) / ((2 ^ n : ℕ) : ℝ)) = fun n => (1 / 2 : ℝ) ^ n := by
      funext n
      push_cast
      rw [one_div_pow]
    rw [heq]
    exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  · refine ⟨1 / 4, by norm_num, Filter.Eventually.of_forall (fun n => ?_)⟩
    have hsum_nat : Summable (fun k : ℕ => (1 : ℝ) / ((2 ^ k : ℕ) : ℝ) ^ 2) := by
      have heq : (fun k : ℕ => (1 : ℝ) / ((2 ^ k : ℕ) : ℝ) ^ 2) = fun k => (1 / 4 : ℝ) ^ k := by
        funext k
        push_cast
        rw [one_div_pow, ← pow_mul, mul_comm, pow_mul]
        norm_num
      rw [heq]
      exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hsum_sub : Summable (fun k : Set.Ioi n => (1 : ℝ) / ((2 ^ (k : ℕ) : ℕ) : ℝ) ^ 2) :=
      hsum_nat.subtype (Set.Ioi n)
    have hle_first :
        (1 : ℝ) / ((2 ^ (n + 1) : ℕ) : ℝ) ^ 2 ≤
          ∑' k : Set.Ioi n, (1 : ℝ) / ((2 ^ (k : ℕ) : ℕ) : ℝ) ^ 2 := by
      have h := hsum_sub.le_tsum (⟨n + 1, Nat.lt_succ_self n⟩ : Set.Ioi n) (fun k _ => by positivity)
      exact h
    have hpow_pos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) ^ 2 := by positivity
    have hcalc : ((2 ^ n : ℕ) : ℝ) ^ 2 * ((1 : ℝ) / ((2 ^ (n + 1) : ℕ) : ℝ) ^ 2) = 1 / 4 := by
      push_cast
      rw [pow_succ]
      have hne : (2 : ℝ) ^ n ≠ 0 := by positivity
      field_simp
      ring
    have hmul := mul_le_mul_of_nonneg_left hle_first (le_of_lt hpow_pos)
    rw [hcalc] at hmul
    simpa only [Nat.cast_pow] using hmul

end Erdos264
