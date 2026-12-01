module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Basic
public import Mathlib.Tactic

@[expose] public section

open Filter
open scoped Topology

namespace Erdos297

private def yList : List ℕ :=
  [4, 18, 36, 51, 63, 73, 80, 86, 91, 95,
   99, 102, 104, 107, 109, 110, 112, 113, 115, 116,
   117, 118, 119, 119, 120, 121, 122, 122, 123, 123,
   124, 124, 125, 125, 125, 126, 126, 127, 127, 127]

private lemma yList_spec : ∀ k ∈ Finset.range 40,
    let j := k + 1
    let a := yList.getD k 0
    24 * j ^ 4 * (24 * 200 ^ 4) ≤
      (24 * j ^ 4 + 120 * j ^ 3 + 300 * j ^ 2 + 500 * j + 625) *
      (24 * 200 ^ 3 * a + 12 * 200 ^ 2 * a ^ 2 + 4 * 200 * a ^ 3 + a ^ 4) := by
  decide

private lemma yList_sum : ∑ k ∈ Finset.range 40, yList.getD k 0 = 4144 := by
  decide

private lemma poly4_le_exp {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 5
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
  norm_num [Nat.factorial] at h
  linarith

private lemma log_one_add_exp_neg_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : 1 ≤ (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24) *
      (y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24)) :
    Real.log (1 + Real.exp (-x)) ≤ y := by
  have hpx : 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 ≤ Real.exp x := poly4_le_exp hx
  have hpy : y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 ≤ Real.exp y - 1 := by
    linarith [poly4_le_exp hy]
  have hmul : 1 ≤ Real.exp x * (Real.exp y - 1) :=
    h.trans (mul_le_mul hpx hpy (by positivity) (Real.exp_nonneg x))
  have hexp : 1 + Real.exp (-x) ≤ Real.exp y := by
    have h1 := mul_le_mul_of_nonneg_left hmul (Real.exp_nonneg (-x))
    have hcancel : Real.exp (-x) * (Real.exp x * (Real.exp y - 1)) = Real.exp y - 1 := by
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    linarith
  calc Real.log (1 + Real.exp (-x))
      ≤ Real.log (Real.exp y) := Real.log_le_log (by positivity) hexp
    _ = y := Real.log_exp y

private lemma block_log_bound (k : ℕ) (hk : k ∈ Finset.range 40) :
    Real.log (1 + Real.exp (-(5 / ((k + 1 : ℕ) : ℝ)))) ≤ (yList.getD k 0 : ℝ) / 200 := by
  set j : ℕ := k + 1
  set a : ℕ := yList.getD k 0
  have hj : (0 : ℝ) < (j : ℝ) := by positivity
  refine log_one_add_exp_neg_le (by positivity) (by positivity) ?_
  have hnat := yList_spec k hk
  have hreal : (24 * (j : ℝ) ^ 4 * (24 * 200 ^ 4) : ℝ) ≤
      (24 * (j : ℝ) ^ 4 + 120 * (j : ℝ) ^ 3 + 300 * (j : ℝ) ^ 2 + 500 * (j : ℝ) + 625) *
      (24 * 200 ^ 3 * (a : ℝ) + 12 * 200 ^ 2 * (a : ℝ) ^ 2 +
        4 * 200 * (a : ℝ) ^ 3 + (a : ℝ) ^ 4) := by
    exact_mod_cast hnat
  have hpos : (0 : ℝ) < 24 * (j : ℝ) ^ 4 * (24 * 200 ^ 4) := by positivity
  have hdiv : (1 : ℝ) ≤
      ((24 * (j : ℝ) ^ 4 + 120 * (j : ℝ) ^ 3 + 300 * (j : ℝ) ^ 2 + 500 * (j : ℝ) + 625) *
       (24 * 200 ^ 3 * (a : ℝ) + 12 * 200 ^ 2 * (a : ℝ) ^ 2 +
         4 * 200 * (a : ℝ) ^ 3 + (a : ℝ) ^ 4)) /
      (24 * (j : ℝ) ^ 4 * (24 * 200 ^ 4)) := by
    rwa [le_div_iff₀ hpos, one_mul]
  convert hdiv using 1
  field_simp
  ring

private lemma chernoff_card_le (N : ℕ) :
    ({A ∈ (Finset.Icc 1 N).powerset | ∑ n ∈ A, (1 / (n : ℕ) : ℚ) ≤ 1}.card : ℝ) ≤
      Real.exp ((1 / 8 : ℝ) * N +
        ∑ n ∈ Finset.Icc 1 N, Real.log (1 + Real.exp (-((1 / 8 : ℝ) * N) / n))) := by
  set S := {A ∈ (Finset.Icc 1 N).powerset | ∑ n ∈ A, (1 / (n : ℕ) : ℚ) ≤ 1}
  set c : ℝ := 1 / 8
  have hterm : ∀ A ∈ S,
      (1 : ℝ) ≤ Real.exp (c * N) * ∏ n ∈ A, Real.exp (-(c * N) / n) := by
    intro A hA
    have hq : ∑ n ∈ A, (1 / (n : ℕ) : ℚ) ≤ 1 := (Finset.mem_filter.mp hA).2
    have hr : ∑ n ∈ A, (1 : ℝ) / (n : ℝ) ≤ 1 := by
      have hcast : ((∑ n ∈ A, (1 / (n : ℕ) : ℚ) : ℚ) : ℝ) ≤ ((1 : ℚ) : ℝ) := by
        exact_mod_cast hq
      simpa using hcast
    have hsum : ∑ n ∈ A, (c * N) / (n : ℝ) ≤ c * N := by
      have := mul_le_mul_of_nonneg_left hr (by positivity : (0 : ℝ) ≤ c * N)
      simpa [Finset.mul_sum, div_eq_mul_inv] using this
    have hexp_ge : (1 : ℝ) ≤ Real.exp (c * N + ∑ n ∈ A, -(c * N) / (n : ℝ)) := by
      apply Real.one_le_exp
      have : ∑ n ∈ A, -(c * N) / (n : ℝ) = -∑ n ∈ A, (c * N) / (n : ℝ) := by
        simp [neg_div, Finset.sum_neg_distrib]
      linarith
    rwa [Real.exp_add, Real.exp_sum] at hexp_ge
  have hS_le : (S.card : ℝ) ≤
      Real.exp (c * N) * ∑ A ∈ S, ∏ n ∈ A, Real.exp (-(c * N) / n) := by
    calc (S.card : ℝ) = ∑ _A ∈ S, (1 : ℝ) := by simp
      _ ≤ ∑ A ∈ S, (Real.exp (c * N) * ∏ n ∈ A, Real.exp (-(c * N) / n)) :=
          Finset.sum_le_sum hterm
      _ = Real.exp (c * N) * ∑ A ∈ S, ∏ n ∈ A, Real.exp (-(c * N) / n) := by
          rw [← Finset.mul_sum]
  have hsub_le : ∑ A ∈ S, ∏ n ∈ A, Real.exp (-(c * N) / n) ≤
      ∑ A ∈ (Finset.Icc 1 N).powerset, ∏ n ∈ A, Real.exp (-(c * N) / n) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro A _ _
    exact Finset.prod_nonneg (fun _ _ => Real.exp_nonneg _)
  have hprod : ∑ A ∈ (Finset.Icc 1 N).powerset, ∏ n ∈ A, Real.exp (-(c * N) / n) =
      ∏ n ∈ Finset.Icc 1 N, (1 + Real.exp (-(c * N) / n)) :=
    (Finset.prod_one_add (Finset.Icc 1 N)).symm
  have hprod_exp : ∏ n ∈ Finset.Icc 1 N, (1 + Real.exp (-(c * N) / n)) =
      Real.exp (∑ n ∈ Finset.Icc 1 N, Real.log (1 + Real.exp (-(c * N) / n))) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl (fun n _ => ?_)
    exact (Real.exp_log (by positivity)).symm
  calc (S.card : ℝ)
      ≤ Real.exp (c * N) * ∑ A ∈ S, ∏ n ∈ A, Real.exp (-(c * N) / n) := hS_le
    _ ≤ Real.exp (c * N) * ∑ A ∈ (Finset.Icc 1 N).powerset,
          ∏ n ∈ A, Real.exp (-(c * N) / n) :=
        mul_le_mul_of_nonneg_left hsub_le (Real.exp_nonneg _)
    _ = Real.exp (c * N) * ∏ n ∈ Finset.Icc 1 N, (1 + Real.exp (-(c * N) / n)) := by
        rw [hprod]
    _ = Real.exp (c * N + ∑ n ∈ Finset.Icc 1 N, Real.log (1 + Real.exp (-(c * N) / n))) := by
        rw [hprod_exp, ← Real.exp_add]

private lemma riemann_sum_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, Real.log (1 + Real.exp (-((1 / 8 : ℝ) * N) / n)) ≤
      ((N : ℝ) / 40 + 1) * (4144 / 200) := by
  have hmaps : ∀ n ∈ Finset.Icc 1 N, (40 * n - 1) / N ∈ Finset.range 40 := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    rw [Finset.mem_range, Nat.div_lt_iff_lt_mul (by omega : 0 < N)]
    have : 40 * n ≤ 40 * N := Nat.mul_le_mul_left 40 hn.2
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfiber : ∀ k ∈ Finset.range 40,
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n => (40 * n - 1) / N = k),
        Real.log (1 + Real.exp (-((1 / 8 : ℝ) * N) / n)) ≤
      ((N : ℝ) / 40 + 1) * ((yList.getD k 0 : ℝ) / 200) := by
    intro k hk
    set F := (Finset.Icc 1 N).filter (fun n => (40 * n - 1) / N = k)
    have hpt : ∀ n ∈ F,
        Real.log (1 + Real.exp (-((1 / 8 : ℝ) * N) / n)) ≤ (yList.getD k 0 : ℝ) / 200 := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnIcc, hdiv⟩
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnIcc).1
      have hlt : 40 * n - 1 < (k + 1) * N := by
        rw [← Nat.div_lt_iff_lt_mul (by omega : 0 < N)]
        omega
      have hle_nat : 40 * n ≤ (k + 1) * N := by omega
      have hle_real : (40 : ℝ) * (n : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * (N : ℝ) := by
        exact_mod_cast hle_nat
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hexp_arg : -((1 / 8 : ℝ) * N) / n ≤ -(5 / ((k + 1 : ℕ) : ℝ)) := by
        have h1 : (5 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ ((1 / 8 : ℝ) * N) / n := by
          rw [div_le_div_iff₀ hk_pos hn_pos]
          linarith
        simpa [neg_div] using neg_le_neg h1
      have hmono : Real.log (1 + Real.exp (-((1 / 8 : ℝ) * N) / n)) ≤
          Real.log (1 + Real.exp (-(5 / ((k + 1 : ℕ) : ℝ)))) := by
        apply Real.log_le_log (by positivity)
        linarith [Real.exp_le_exp.mpr hexp_arg]
      exact hmono.trans (block_log_bound k hk)
    have hF_sub : F ⊆ Finset.Ioc ((k * N) / 40) (((k + 1) * N) / 40) := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnIcc, hdiv⟩
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnIcc).1
      have hlo : k * N ≤ 40 * n - 1 := by
        rw [← Nat.le_div_iff_mul_le (by omega : 0 < N)]
        omega
      have hhi : 40 * n - 1 < (k + 1) * N := by
        rw [← Nat.div_lt_iff_lt_mul (by omega : 0 < N)]
        omega
      rw [Finset.mem_Ioc]
      have h1 : k * N < 40 * n := by omega
      have h2 : 40 * n ≤ (k + 1) * N := by omega
      constructor
      · set a := k * N
        omega
      · set b := (k + 1) * N
        omega
    have hcard_nat : F.card ≤ N / 40 + 1 := by
      have h1 : F.card ≤ (Finset.Ioc ((k * N) / 40) (((k + 1) * N) / 40)).card :=
        Finset.card_le_card hF_sub
      rw [Nat.card_Ioc] at h1
      have hmul : (k + 1) * N = k * N + N := by ring
      rw [hmul] at h1
      set a := k * N
      omega
    have hcard_real : (F.card : ℝ) ≤ (N : ℝ) / 40 + 1 := by
      have h1 : (F.card : ℝ) ≤ ((N / 40 : ℕ) : ℝ) + 1 := by exact_mod_cast hcard_nat
      have h2 : (40 : ℝ) * ((N / 40 : ℕ) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast Nat.mul_div_le N 40
      linarith
    calc ∑ n ∈ F, Real.log (1 + Real.exp (-((1 / 8 : ℝ) * N) / n))
        ≤ ∑ _n ∈ F, ((yList.getD k 0 : ℝ) / 200) := Finset.sum_le_sum hpt
      _ = (F.card : ℝ) * ((yList.getD k 0 : ℝ) / 200) := by simp
      _ ≤ ((N : ℝ) / 40 + 1) * ((yList.getD k 0 : ℝ) / 200) :=
          mul_le_mul_of_nonneg_right hcard_real (by positivity)
  calc ∑ k ∈ Finset.range 40,
        ∑ n ∈ (Finset.Icc 1 N).filter (fun n => (40 * n - 1) / N = k),
          Real.log (1 + Real.exp (-((1 / 8 : ℝ) * N) / n))
      ≤ ∑ k ∈ Finset.range 40, (((N : ℝ) / 40 + 1) * ((yList.getD k 0 : ℝ) / 200)) :=
        Finset.sum_le_sum hfiber
    _ = ((N : ℝ) / 40 + 1) * ((∑ k ∈ Finset.range 40, (yList.getD k 0 : ℝ)) / 200) := by
        rw [← Finset.mul_sum, ← Finset.sum_div]
    _ = ((N : ℝ) / 40 + 1) * (4144 / 200) := by
        have hsum : ∑ k ∈ Finset.range 40, (yList.getD k 0 : ℝ) = (4144 : ℝ) := by
          exact_mod_cast yList_sum
        rw [hsum]

theorem erdos_297.variants.steinerberger : ∀ᶠ N : ℕ in atTop,
    ({A ∈ (Finset.Icc 1 N).powerset | ∑ n ∈ A, (1 / (n : ℕ) : ℚ) ≤ 1}.card : ℝ) ≤
      2 ^ (0.93 * N : ℝ) := by
  rw [Filter.eventually_atTop]
  refine ⟨14000, fun N hN => ?_⟩
  have h1 := chernoff_card_le N
  have h2 := riemann_sum_le (by omega : 1 ≤ N)
  have hN_real : (14000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog2 : (0.693 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hexp_le : (1 / 8 : ℝ) * N +
      ∑ n ∈ Finset.Icc 1 N, Real.log (1 + Real.exp (-((1 / 8 : ℝ) * N) / n)) ≤
      Real.log 2 * (0.93 * N) := by
    have hlog2_mul : (0.693 : ℝ) * (0.93 * N) ≤ Real.log 2 * (0.93 * N) :=
      mul_le_mul_of_nonneg_right (le_of_lt hlog2) (by positivity)
    linarith
  calc ({A ∈ (Finset.Icc 1 N).powerset | ∑ n ∈ A, (1 / (n : ℕ) : ℚ) ≤ 1}.card : ℝ)
      ≤ Real.exp ((1 / 8 : ℝ) * N +
          ∑ n ∈ Finset.Icc 1 N, Real.log (1 + Real.exp (-((1 / 8 : ℝ) * N) / n))) := h1
    _ ≤ Real.exp (Real.log 2 * (0.93 * N)) := Real.exp_le_exp.mpr hexp_le
    _ = 2 ^ (0.93 * N : ℝ) := (Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2) _).symm

end Erdos297
