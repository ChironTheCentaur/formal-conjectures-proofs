module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic

@[expose] public section

open Filter Finset Real
namespace Erdos887

private def rosenfeldN (m : ℕ) : ℕ :=
  (m + 16) * (m + 17) * (m + 18) * (m + 19) * (m + 21) * (m + 22) * (m + 23) * (m + 24)

private def rosenfeldD1 (m : ℕ) : ℕ := (m + 21) * (m + 18) * (m + 17) * (m + 24)
private def rosenfeldD2 (m : ℕ) : ℕ := (m + 18) * (m + 22) * (m + 17) * (m + 23)
private def rosenfeldD3 (m : ℕ) : ℕ := (m + 19) * (m + 21) * (m + 17) * (m + 23)
private def rosenfeldD4 (m : ℕ) : ℕ := (m + 19) * (m + 21) * (m + 18) * (m + 22)

private lemma rosenfeldN_strictMono : StrictMono rosenfeldN := by
  intro a b hab
  dsimp only [rosenfeldN]
  gcongr

private lemma rosenfeldD1_dvd (m : ℕ) : rosenfeldD1 m ∣ rosenfeldN m :=
  ⟨(m + 19) * (m + 22) * (m + 23) * (m + 16), by dsimp only [rosenfeldN, rosenfeldD1]; ring⟩

private lemma rosenfeldD2_dvd (m : ℕ) : rosenfeldD2 m ∣ rosenfeldN m :=
  ⟨(m + 19) * (m + 21) * (m + 16) * (m + 24), by dsimp only [rosenfeldN, rosenfeldD2]; ring⟩

private lemma rosenfeldD3_dvd (m : ℕ) : rosenfeldD3 m ∣ rosenfeldN m :=
  ⟨(m + 18) * (m + 22) * (m + 16) * (m + 24), by dsimp only [rosenfeldN, rosenfeldD3]; ring⟩

private lemma rosenfeldD4_dvd (m : ℕ) : rosenfeldD4 m ∣ rosenfeldN m :=
  ⟨(m + 17) * (m + 23) * (m + 16) * (m + 24), by dsimp only [rosenfeldN, rosenfeldD4]; ring⟩

private lemma rosenfeldD1_lt_D2 (m : ℕ) : rosenfeldD1 m < rosenfeldD2 m := by
  have h : rosenfeldD2 m = rosenfeldD1 m + 2 * (m + 18) * (m + 17) := by
    dsimp only [rosenfeldD1, rosenfeldD2]; ring
  have hpos : 0 < 2 * (m + 18) * (m + 17) := by positivity
  omega

private lemma rosenfeldD2_lt_D3 (m : ℕ) : rosenfeldD2 m < rosenfeldD3 m := by
  have h : rosenfeldD3 m = rosenfeldD2 m + 3 * (m + 17) * (m + 23) := by
    dsimp only [rosenfeldD2, rosenfeldD3]; ring
  have hpos : 0 < 3 * (m + 17) * (m + 23) := by positivity
  omega

private lemma rosenfeldD3_lt_D4 (m : ℕ) : rosenfeldD3 m < rosenfeldD4 m := by
  have h : rosenfeldD4 m = rosenfeldD3 m + 5 * (m + 19) * (m + 21) := by
    dsimp only [rosenfeldD3, rosenfeldD4]; ring
  have hpos : 0 < 5 * (m + 19) * (m + 21) := by positivity
  omega

private lemma floor_sqrt_lt_rosenfeldD1 (m : ℕ) :
    ⌊√(rosenfeldN m : ℝ)⌋₊ < rosenfeldD1 m := by
  rw [Nat.floor_lt (Real.sqrt_nonneg _)]
  rw [Real.sqrt_lt' (Nat.cast_pos.mpr (by dsimp only [rosenfeldD1]; positivity))]
  have hc : rosenfeldD1 m = (m + 19) * (m + 22) * (m + 23) * (m + 16) + 20 * (m + 20) := by
    dsimp only [rosenfeldD1]; ring
  have hlt : (m + 19) * (m + 22) * (m + 23) * (m + 16) < rosenfeldD1 m := by omega
  have hN_eq : rosenfeldN m = rosenfeldD1 m * ((m + 19) * (m + 22) * (m + 23) * (m + 16)) := by
    dsimp only [rosenfeldN, rosenfeldD1]; ring
  have hN_lt : rosenfeldN m < rosenfeldD1 m ^ 2 := by
    rw [hN_eq, sq]
    exact Nat.mul_lt_mul_of_pos_left hlt (by dsimp only [rosenfeldD1]; positivity)
  exact_mod_cast hN_lt

private lemma rosenfeldD4_lt_ceil (m : ℕ) :
    rosenfeldD4 m < ⌈√(rosenfeldN m : ℝ) + 30 * (rosenfeldN m : ℝ) ^ ((1 : ℝ) / 4)⌉₊ := by
  rw [Nat.lt_ceil]
  set x : ℝ := (m : ℝ) + 20
  have hN_ge : (x ^ 4 - 16 * x ^ 2) ^ 2 ≤ (rosenfeldN m : ℝ) := by
    have hdiff : (rosenfeldN m : ℝ) - (x ^ 4 - 16 * x ^ 2) ^ 2 =
        2 * x ^ 6 + x ^ 2 * (17 * (m : ℝ) ^ 2 + 680 * (m : ℝ) + 5980) + 576 := by
      dsimp only [rosenfeldN, x]; push_cast; ring
    have hnonneg : 0 ≤ 2 * x ^ 6 + x ^ 2 * (17 * (m : ℝ) ^ 2 + 680 * (m : ℝ) + 5980) + 576 := by
      positivity
    linarith
  have hbase_nonneg : 0 ≤ x ^ 4 - 16 * x ^ 2 := by
    have hfac : x ^ 4 - 16 * x ^ 2 = x ^ 2 * ((m : ℝ) ^ 2 + 40 * (m : ℝ) + 384) := by
      dsimp only [x]; ring
    rw [hfac]; positivity
  have hsqrt : x ^ 4 - 16 * x ^ 2 ≤ √(rosenfeldN m : ℝ) :=
    (Real.le_sqrt hbase_nonneg (Nat.cast_nonneg _)).mpr hN_ge
  have hpow4 : (x ^ 2 / 2) ^ 4 ≤ (rosenfeldN m : ℝ) := by
    have hhalf : x ^ 4 / 2 ≤ x ^ 4 - 16 * x ^ 2 := by
      have hdiff : (x ^ 4 - 16 * x ^ 2) - x ^ 4 / 2 =
          x ^ 2 * ((m : ℝ) ^ 2 + 40 * (m : ℝ) + 368) / 2 := by
        dsimp only [x]; ring
      have hnonneg : 0 ≤ x ^ 2 * ((m : ℝ) ^ 2 + 40 * (m : ℝ) + 368) / 2 := by positivity
      linarith
    have hsq : (x ^ 4 / 2) ^ 2 ≤ (x ^ 4 - 16 * x ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hhalf 2
    have hstep : (x ^ 2 / 2) ^ 4 ≤ (x ^ 4 / 2) ^ 2 := by
      have hdiff : (x ^ 4 / 2) ^ 2 - (x ^ 2 / 2) ^ 4 = 3 / 16 * x ^ 8 := by ring
      have hnonneg : 0 ≤ 3 / 16 * x ^ 8 := by positivity
      linarith
    linarith
  have hrpow : x ^ 2 / 2 ≤ (rosenfeldN m : ℝ) ^ ((1 : ℝ) / 4) := by
    have hx2_nonneg : 0 ≤ x ^ 2 / 2 := by positivity
    have h1 : ((x ^ 2 / 2) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) ≤ (rosenfeldN m : ℝ) ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow (by positivity) hpow4 (by norm_num)
    rw [← Real.rpow_natCast (x ^ 2 / 2) 4, ← Real.rpow_mul hx2_nonneg] at h1
    norm_num at h1
    exact h1
  have hd4_lt : (rosenfeldD4 m : ℝ) < x ^ 4 - x ^ 2 := by
    have hdiff : (x ^ 4 - x ^ 2) - (rosenfeldD4 m : ℝ) =
        4 * ((m : ℝ) ^ 2 + 40 * (m : ℝ) + 399) := by
      dsimp only [rosenfeldD4, x]; push_cast; ring
    have hpos : 0 < 4 * ((m : ℝ) ^ 2 + 40 * (m : ℝ) + 399) := by positivity
    linarith
  linarith

/--
A question of Erdős and Rosenfeld, who proved that there are infinitely many $n$ with (at least)
$4$ divisors in $(n^{\frac{1}{2}}, n^{\frac{1}{2}} + cn^{\frac{1}{4}})$.
-/
theorem erdos_887.variants.rosenfeld_infinite : ∃ C > (0 : ℝ),
    Infinite {n : ℕ | 4 ≤ #{ d ∈ Ioo ⌊√n⌋₊ ⌈√n + C * n^((1 : ℝ) / 4)⌉₊ | d ∣ n }} := by
  refine ⟨30, by norm_num, Set.infinite_coe_iff.mpr ?_⟩
  refine Set.infinite_of_injective_forall_mem rosenfeldN_strictMono.injective fun m => ?_
  show 4 ≤ #{ d ∈ Ioo ⌊√(rosenfeldN m : ℝ)⌋₊
      ⌈√(rosenfeldN m : ℝ) + 30 * (rosenfeldN m : ℝ) ^ ((1 : ℝ) / 4)⌉₊ | d ∣ rosenfeldN m }
  have h12 := rosenfeldD1_lt_D2 m
  have h23 := rosenfeldD2_lt_D3 m
  have h34 := rosenfeldD3_lt_D4 m
  have hlo := floor_sqrt_lt_rosenfeldD1 m
  have hhi := rosenfeldD4_lt_ceil m
  have hcard : #({rosenfeldD1 m, rosenfeldD2 m, rosenfeldD3 m, rosenfeldD4 m} : Finset ℕ) = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton] <;>
      simp only [Finset.mem_insert, Finset.mem_singleton] <;> omega
  rw [← hcard]
  refine Finset.card_le_card fun d hd => ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  simp only [Finset.mem_filter, Finset.mem_Ioo]
  rcases hd with rfl | rfl | rfl | rfl
  · exact ⟨⟨hlo, lt_trans h12 (lt_trans h23 (lt_trans h34 hhi))⟩, rosenfeldD1_dvd m⟩
  · exact ⟨⟨lt_trans hlo h12, lt_trans h23 (lt_trans h34 hhi)⟩, rosenfeldD2_dvd m⟩
  · exact ⟨⟨lt_trans hlo (lt_trans h12 h23), lt_trans h34 hhi⟩, rosenfeldD3_dvd m⟩
  · exact ⟨⟨lt_trans hlo (lt_trans h12 (lt_trans h23 h34)), hhi⟩, rosenfeldD4_dvd m⟩

end Erdos887
