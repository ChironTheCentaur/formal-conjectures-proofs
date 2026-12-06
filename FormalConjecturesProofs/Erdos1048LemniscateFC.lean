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
# Erdős Problem 1048: Pommerenke's Lemniscate Component Diameter Theorems

Formalization of the solved variants of Erdős Problem 1048 (originally from Erdős, Herzog,
and Piranian 1958, and Pommerenke 1961, *On metric properties of complex polynomials*,
Michigan Math. J. 8, 97–115).
-/

namespace Erdos1043

open Polynomial

def levelSet (f : Polynomial ℂ) : Set ℂ :=
  {z : ℂ | ‖f.eval z‖ ≤ 1}

end Erdos1043

namespace Erdos1048

open Polynomial Erdos1043

def openLevelSet (f : Polynomial ℂ) : Set ℂ :=
  {z : ℂ | ‖f.eval z‖ < 1}

/-! ### Part 1: Pommerenke's counterexample `z^n - r^n` (`r > 1`) and `X^n` -/

private noncomputable def rootN (n : ℕ) (w : ℂ) : ℂ :=
  Complex.exp (Complex.log w / (n : ℂ))

private lemma rootN_pow {n : ℕ} (hn : 1 ≤ n) {w : ℂ} (hw : w ≠ 0) :
    (rootN n w) ^ n = w := by
  rw [rootN, ← Complex.exp_nat_mul]
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [mul_div_cancel₀ _ hn', Complex.exp_log hw]

private lemma rootN_ne_zero (n : ℕ) (w : ℂ) : rootN n w ≠ 0 :=
  Complex.exp_ne_zero _

private lemma continuousOn_rootN (n : ℕ) :
    ContinuousOn (rootN n) {w : ℂ | 0 < w.re} := by
  refine ContinuousOn.cexp (ContinuousOn.div_const ?_ _)
  intro w hw
  exact (Complex.differentiableAt_log (Or.inl hw)).continuousAt.continuousWithinAt

private noncomputable def rootOfUnity (n : ℕ) (k : Fin n) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ))

private lemma norm_rootOfUnity (n : ℕ) (k : Fin n) : ‖rootOfUnity n k‖ = 1 := by
  rw [rootOfUnity]
  have harg : (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (n : ℂ)) =
      (((2 * Real.pi * (k : ℝ) / (n : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma rootOfUnity_pow {n : ℕ} (hn : 1 ≤ n) (k : Fin n) :
    (rootOfUnity n k) ^ n = 1 := by
  rw [rootOfUnity, ← Complex.exp_nat_mul]
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [mul_div_cancel₀ _ hn']
  have h : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) = (k : ℕ) * (2 * Real.pi * Complex.I) := by
    ring
  rw [h, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]

private lemma rootOfUnity_injective {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (rootOfUnity n) := by
  intro j k hjk
  rw [rootOfUnity, rootOfUnity, Complex.exp_eq_exp_iff_exists_int] at hjk
  obtain ⟨m, hm⟩ := hjk
  have him := congrArg Complex.im hm
  have hre_div : ∀ a : ℕ,
      (2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) / (n : ℂ)).im = 2 * Real.pi * (a : ℝ) / (n : ℝ) := by
    intro a
    have : 2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) / (n : ℂ) =
        (((2 * Real.pi * (a : ℝ) / (n : ℝ)) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this]
    simp
  have him2 : ((m : ℂ) * (2 * Real.pi * Complex.I)).im = (m : ℝ) * (2 * Real.pi) := by
    have : (m : ℂ) * (2 * Real.pi * Complex.I) = (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this]; simp
  rw [Complex.add_im, hre_div j, hre_div k, him2] at him
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : (j : ℝ) / (n : ℝ) = (k : ℝ) / (n : ℝ) + (m : ℝ) := by
    have : 2 * Real.pi * ((j : ℝ) / (n : ℝ)) = 2 * Real.pi * ((k : ℝ) / (n : ℝ) + (m : ℝ)) := by
      calc 2 * Real.pi * ((j : ℝ) / (n : ℝ))
          = 2 * Real.pi * (j : ℝ) / (n : ℝ) := by ring
        _ = 2 * Real.pi * (k : ℝ) / (n : ℝ) + (m : ℝ) * (2 * Real.pi) := him
        _ = 2 * Real.pi * ((k : ℝ) / (n : ℝ) + (m : ℝ)) := by ring
    exact mul_left_cancel₀ hpi.ne' this
  have h2 : (j : ℝ) - (k : ℝ) = (m : ℝ) * (n : ℝ) := by
    field_simp [hnR.ne'] at h1
    linarith
  have h3 : (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) = ((m * (n : ℤ) : ℤ) : ℝ) := by
    push_cast; exact h2
  have h4 : (j : ℤ) - (k : ℤ) = m * (n : ℤ) := Int.cast_injective h3
  have hj : (j : ℤ) < (n : ℤ) := Int.ofNat_lt.mpr j.isLt
  have hk : (k : ℤ) < (n : ℤ) := Int.ofNat_lt.mpr k.isLt
  have hm0 : m = 0 := by nlinarith
  have hjk' : (j : ℤ) = (k : ℤ) := by rw [hm0, zero_mul] at h4; omega
  exact Fin.ext (Int.ofNat.inj hjk')

private lemma exists_rootOfUnity_of_pow_eq_one {n : ℕ} (hn : 1 ≤ n) {u : ℂ} (hu : u ^ n = 1) :
    ∃ k : Fin n, u = rootOfUnity n k := by
  have hne : u ≠ 0 := by
    intro h0; rw [h0, zero_pow (by omega)] at hu; exact zero_ne_one hu
  have hnorm_pow : ‖u‖ ^ n = 1 := by rw [← norm_pow, hu, norm_one]
  have hnorm : ‖u‖ = 1 := by
    by_contra h
    rcases lt_or_gt_of_ne h with hlt | hgt
    · have : ‖u‖ ^ n < 1 ^ n := pow_lt_pow_left₀ hlt (norm_nonneg u) (by omega)
      rw [one_pow] at this; linarith
    · have : 1 ^ n < ‖u‖ ^ n := pow_lt_pow_left₀ hgt zero_le_one (by omega)
      rw [one_pow] at this; linarith
  have hexp : Complex.exp ((Complex.arg u : ℂ) * Complex.I) = u := by
    have h := Complex.norm_mul_exp_arg_mul_I u
    rw [hnorm, Complex.ofReal_one, one_mul] at h
    exact h
  have hpow1 : Complex.exp ((n : ℂ) * ((Complex.arg u : ℂ) * Complex.I)) = 1 := by
    rw [Complex.exp_nat_mul, hexp, hu]
  rw [Complex.exp_eq_one_iff] at hpow1
  obtain ⟨m, hm⟩ := hpow1
  have him := congrArg Complex.im hm
  have h1 : (n : ℝ) * Complex.arg u = (m : ℝ) * (2 * Real.pi) := by
    have lhs_eq : ((n : ℂ) * ((Complex.arg u : ℂ) * Complex.I)).im = (n : ℝ) * Complex.arg u := by
      have : (n : ℂ) * ((Complex.arg u : ℂ) * Complex.I) =
          ((((n : ℝ) * Complex.arg u) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this]; simp
    have rhs_eq : ((m : ℂ) * (2 * Real.pi * Complex.I)).im = (m : ℝ) * (2 * Real.pi) := by
      have : (m : ℂ) * (2 * Real.pi * Complex.I) =
          ((((m : ℝ) * (2 * Real.pi)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this]; simp
    rw [lhs_eq, rhs_eq] at him
    exact him
  have hn_pos : (0 : ℤ) < (n : ℤ) := by omega
  have hmod_nn : 0 ≤ m % (n : ℤ) := Int.emod_nonneg m hn_pos.ne'
  have hmod_lt : m % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos m hn_pos
  let k : Fin n := ⟨(m % (n : ℤ)).toNat, by omega⟩
  refine ⟨k, ?_⟩
  rw [← hexp, rootOfUnity]
  have hdiv : m = (n : ℤ) * (m / (n : ℤ)) + (k : ℤ) := by
    have hk_eq : (k : ℤ) = m % (n : ℤ) := Int.toNat_of_nonneg hmod_nn
    rw [hk_eq, Int.mul_ediv_add_emod]
  have hdivR : (m : ℝ) = (n : ℝ) * ((m / (n : ℤ) : ℤ) : ℝ) + (k : ℝ) := by
    exact_mod_cast hdiv
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have harg : Complex.arg u =
      ((m / (n : ℤ) : ℤ) : ℝ) * (2 * Real.pi) + 2 * Real.pi * (k : ℝ) / (n : ℝ) := by
    have hmul : (n : ℝ) * Complex.arg u =
        (n : ℝ) * (((m / (n : ℤ) : ℤ) : ℝ) * (2 * Real.pi) + 2 * Real.pi * (k : ℝ) / (n : ℝ)) := by
      rw [h1, hdivR]
      field_simp [hnR.ne']
    exact mul_left_cancel₀ hnR.ne' hmul
  have hargC : (Complex.arg u : ℂ) * Complex.I =
      ((m / (n : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) +
        2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ) := by
    rw [harg]
    push_cast
    ring
  rw [hargC, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]

private noncomputable def selRoot (n : ℕ) (z : ℂ) : ℂ :=
  z / rootN n (z ^ n)

private lemma continuousOn_selRoot (n : ℕ) :
    ContinuousOn (selRoot n) {z : ℂ | 0 < (z ^ n).re} := by
  refine ContinuousOn.div continuousOn_id ?_ (fun z _ => rootN_ne_zero n (z ^ n))
  exact (continuousOn_rootN n).comp (continuous_pow n).continuousOn (fun _ hz => hz)

private lemma selRoot_pow_eq_one {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : 0 < (z ^ n).re) :
    (selRoot n z) ^ n = 1 := by
  have hne : z ^ n ≠ 0 := by
    intro h0; rw [h0, Complex.zero_re] at hz; exact lt_irrefl 0 hz
  rw [selRoot, div_pow, rootN_pow hn hne, div_self hne]

private lemma mem_levelSet_pow_sub_iff (r : ℝ) (n : ℕ) (z : ℂ) :
    z ∈ levelSet ((X : ℂ[X]) ^ n - C ((r : ℂ) ^ n)) ↔ ‖z ^ n - (r : ℂ) ^ n‖ ≤ 1 := by
  simp [levelSet]

private lemma pow_re_pos_of_mem_levelSet {r : ℝ} (hr : 1 < r) {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : z ∈ levelSet ((X : ℂ[X]) ^ n - C ((r : ℂ) ^ n))) :
    0 < (z ^ n).re := by
  rw [mem_levelSet_pow_sub_iff] at hz
  have hrn : 1 < r ^ n := one_lt_pow₀ hr (by omega)
  have hre : ((z ^ n - (r : ℂ) ^ n).re) ≥ -‖z ^ n - (r : ℂ) ^ n‖ :=
    neg_le_of_abs_le (Complex.abs_re_le_norm _)
  have hrc : (((r : ℂ) ^ n).re) = r ^ n := by
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  rw [Complex.sub_re, hrc] at hre
  linarith

private lemma selRoot_eq_of_mem_connected {n : ℕ} (hn : 1 ≤ n) {K : Set ℂ}
    (hK : IsPreconnected K) (hKre : ∀ z ∈ K, 0 < (z ^ n).re) {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ K) (hz₂ : z₂ ∈ K) :
    selRoot n z₁ = selRoot n z₂ := by
  let S : Set ℂ := Set.range (rootOfUnity n)
  have himg_sub : selRoot n '' K ⊆ S := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨k, hk⟩ := exists_rootOfUnity_of_pow_eq_one hn (selRoot_pow_eq_one hn (hKre z hz))
    exact ⟨k, hk.symm⟩
  have hconn : IsPreconnected (selRoot n '' K) :=
    hK.image (selRoot n) ((continuousOn_selRoot n).mono hKre)
  let u₁ := selRoot n z₁
  let U₁ : Set ℂ := (S \ {u₁})ᶜ
  let U₂ : Set ℂ := ({u₁} : Set ℂ)ᶜ
  have hU₁ : IsOpen U₁ := ((Set.finite_range _).sdiff).isClosed.isOpen_compl
  have hU₂ : IsOpen U₂ := isClosed_singleton.isOpen_compl
  by_contra hne
  have hinter := hconn U₁ U₂ hU₁ hU₂
    (fun u hu => by
      by_cases h : u = u₁
      · left; intro hx; exact hx.2 h
      · right; exact h)
    ⟨u₁, ⟨z₁, hz₁, rfl⟩, fun hx => hx.2 rfl⟩
    ⟨selRoot n z₂, ⟨z₂, hz₂, rfl⟩, Ne.symm hne⟩
  obtain ⟨u, huK, hu1, hu2⟩ := hinter
  exact hu1 ⟨himg_sub huK, hu2⟩

private noncomputable def petalMap (r : ℝ) (n : ℕ) (k : Fin n) (w : ℂ) : ℂ :=
  rootOfUnity n k * rootN n ((r : ℂ) ^ n + w)

private lemma petalMap_re_pos {r : ℝ} (hr : 1 < r) {n : ℕ} (hn : 1 ≤ n) {w : ℂ}
    (hw : w ∈ Metric.closedBall (0 : ℂ) 1) :
    0 < ((r : ℂ) ^ n + w).re := by
  have hrn : 1 < r ^ n := one_lt_pow₀ hr (by omega)
  have hw' : ‖w‖ ≤ 1 := by simpa using hw
  have hre : w.re ≥ -‖w‖ := neg_le_of_abs_le (Complex.abs_re_le_norm w)
  rw [Complex.add_re, ← Complex.ofReal_pow, Complex.ofReal_re]
  linarith

private lemma continuousOn_petalMap {r : ℝ} (hr : 1 < r) {n : ℕ} (hn : 1 ≤ n) (k : Fin n) :
    ContinuousOn (petalMap r n k) (Metric.closedBall (0 : ℂ) 1) := by
  refine ContinuousOn.mul continuousOn_const ?_
  exact (continuousOn_rootN n).comp (continuousOn_const.add continuousOn_id)
    (fun w hw => petalMap_re_pos hr hn hw)

private lemma petalMap_mem_levelSet {r : ℝ} (hr : 1 < r) {n : ℕ} (hn : 1 ≤ n) (k : Fin n)
    {w : ℂ} (hw : w ∈ Metric.closedBall (0 : ℂ) 1) :
    petalMap r n k w ∈ levelSet ((X : ℂ[X]) ^ n - C ((r : ℂ) ^ n)) := by
  rw [mem_levelSet_pow_sub_iff, petalMap, mul_pow, rootOfUnity_pow hn k, one_mul]
  have hpos := petalMap_re_pos hr hn hw
  have hne : (r : ℂ) ^ n + w ≠ 0 := by
    intro h0; rw [h0, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos
  rw [rootN_pow hn hne, add_sub_cancel_left]
  simpa using hw

private lemma selRoot_petalMap {r : ℝ} (hr : 1 < r) {n : ℕ} (hn : 1 ≤ n) (k : Fin n)
    {w : ℂ} (hw : w ∈ Metric.closedBall (0 : ℂ) 1) :
    selRoot n (petalMap r n k w) = rootOfUnity n k := by
  have hpos := petalMap_re_pos hr hn hw
  have hne : (r : ℂ) ^ n + w ≠ 0 := by
    intro h0; rw [h0, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos
  rw [selRoot, petalMap, mul_pow, rootOfUnity_pow hn k, one_mul, rootN_pow hn hne]
  exact mul_div_cancel_right₀ _ (rootN_ne_zero n _)

private lemma connectedComponentIn_pow_sub_eq_petal {r : ℝ} (hr : 1 < r) {n : ℕ} (hn : 1 ≤ n)
    {z : ℂ} (hz : z ∈ levelSet ((X : ℂ[X]) ^ n - C ((r : ℂ) ^ n))) :
    ∃ k : Fin n,
      connectedComponentIn (levelSet ((X : ℂ[X]) ^ n - C ((r : ℂ) ^ n))) z =
        petalMap r n k '' Metric.closedBall (0 : ℂ) 1 := by
  set S := levelSet ((X : ℂ[X]) ^ n - C ((r : ℂ) ^ n))
  obtain ⟨k, hk⟩ := exists_rootOfUnity_of_pow_eq_one hn
    (selRoot_pow_eq_one hn (pow_re_pos_of_mem_levelSet hr hn hz))
  refine ⟨k, Set.Subset.antisymm ?_ ?_⟩
  · intro y hy
    have hyS : y ∈ S := connectedComponentIn_subset S z hy
    have hsel_eq : selRoot n z = selRoot n y :=
      selRoot_eq_of_mem_connected hn isPreconnected_connectedComponentIn
        (fun x hx => pow_re_pos_of_mem_levelSet hr hn (connectedComponentIn_subset S z hx))
        (mem_connectedComponentIn hz) hy
    have hsel_y : selRoot n y = rootOfUnity n k := hsel_eq.symm.trans hk
    refine ⟨y ^ n - (r : ℂ) ^ n, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      exact (mem_levelSet_pow_sub_iff r n y).mp hyS
    · rw [petalMap, add_sub_cancel, ← hsel_y, selRoot]
      exact div_mul_cancel₀ y (rootN_ne_zero n (y ^ n))
  · have hz_mem : z ∈ petalMap r n k '' Metric.closedBall (0 : ℂ) 1 := by
      refine ⟨z ^ n - (r : ℂ) ^ n, ?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right]
        exact (mem_levelSet_pow_sub_iff r n z).mp hz
      · rw [petalMap, add_sub_cancel, ← hk, selRoot]
        exact div_mul_cancel₀ z (rootN_ne_zero n (z ^ n))
    have hconn : IsPreconnected (petalMap r n k '' Metric.closedBall (0 : ℂ) 1) :=
      (convex_closedBall (0 : ℂ) 1).isPreconnected.image _ (continuousOn_petalMap hr hn k)
    have hsub : petalMap r n k '' Metric.closedBall (0 : ℂ) 1 ⊆ S := by
      rintro _ ⟨w, hw, rfl⟩
      exact petalMap_mem_levelSet hr hn k hw
    exact hconn.subset_connectedComponentIn hz_mem hsub

theorem erdos_1048.variants.pommerenke_ncard_components (r : ℝ) (hr : 1 < r) (n : ℕ) (hn : 1 ≤ n)
    (f : ℂ[X]) (hf : f = (X : ℂ[X]) ^ n - C ((r : ℂ) ^ n)) :
    {C : Set ℂ | ∃ z ∈ levelSet f, C = connectedComponentIn (levelSet f) z}.ncard = n := by
  subst hf
  set S := levelSet ((X : ℂ[X]) ^ n - C ((r : ℂ) ^ n))
  let F : Fin n → Set ℂ := fun k => petalMap r n k '' Metric.closedBall (0 : ℂ) 1
  have hset : {C : Set ℂ | ∃ z ∈ S, C = connectedComponentIn S z} = Set.range F := by
    ext C
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨k, hk⟩ := connectedComponentIn_pow_sub_eq_petal hr hn hz
      exact ⟨k, hk.symm⟩
    · rintro ⟨k, rfl⟩
      have h0 : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by simp
      have hzS : petalMap r n k 0 ∈ S := petalMap_mem_levelSet hr hn k h0
      refine ⟨petalMap r n k 0, hzS, ?_⟩
      obtain ⟨j, hj⟩ := connectedComponentIn_pow_sub_eq_petal hr hn hzS
      have hmem : petalMap r n k 0 ∈ F j := by
        dsimp only [F]
        rw [← hj]
        exact mem_connectedComponentIn hzS
      obtain ⟨w, hw, hwk⟩ := hmem
      have hsel := congrArg (selRoot n) hwk
      rw [selRoot_petalMap hr hn j hw, selRoot_petalMap hr hn k h0] at hsel
      have hjk : j = k := rootOfUnity_injective hn hsel
      rw [hj, hjk]
  have hinj : Function.Injective F := by
    intro j k hjk
    have h0 : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by simp
    have hmem : petalMap r n j 0 ∈ F k := by
      rw [← hjk]; exact ⟨0, h0, rfl⟩
    obtain ⟨w, hw, hwk⟩ := hmem
    have hsel := congrArg (selRoot n) hwk
    rw [selRoot_petalMap hr hn k hw, selRoot_petalMap hr hn j h0] at hsel
    exact (rootOfUnity_injective hn hsel).symm
  rw [hset, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma norm_exp_sub_one_le_mul_exp (v : ℂ) :
    ‖Complex.exp v - 1‖ ≤ ‖v‖ * Real.exp ‖v‖ := by
  have hdiff : ∀ x ∈ segment ℝ (0 : ℂ) v, HasDerivAt Complex.exp (Complex.exp x) x :=
    fun x _ => Complex.hasDerivAt_exp x
  have hbound : ∀ x ∈ segment ℝ (0 : ℂ) v, ‖Complex.exp x‖ ≤ Real.exp ‖v‖ := by
    intro x hx
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hre : x.re ≤ ‖x‖ := Complex.re_le_norm x
    have hxnorm : ‖x‖ ≤ ‖v‖ := by
      rcases hx with ⟨a, b, ha, hb, hab, rfl⟩
      simp only [smul_zero, zero_add, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb]
      nlinarith [norm_nonneg v]
    linarith
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => (hdiff x hx).hasDerivWithinAt) hbound (convex_segment (0 : ℂ) v)
    (left_mem_segment ℝ (0 : ℂ) v) (right_mem_segment ℝ (0 : ℂ) v)
  rw [Complex.exp_zero, sub_zero, mul_comm] at h
  exact h

private lemma norm_log_one_add_le {u : ℂ} (hu : ‖u‖ ≤ 1 / 2) :
    ‖Complex.log (1 + u)‖ ≤ Real.log 2 + Real.pi := by
  have hnorm_lo : (1 / 2 : ℝ) ≤ ‖(1 : ℂ) + u‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-u)
    rw [sub_neg_eq_add, norm_one, norm_neg] at this
    linarith
  have hnorm_hi : ‖(1 : ℂ) + u‖ ≤ 2 := by
    calc ‖(1 : ℂ) + u‖ ≤ ‖(1 : ℂ)‖ + ‖u‖ := norm_add_le _ _
    _ ≤ 1 + 1 / 2 := by rw [norm_one]; linarith
    _ ≤ 2 := by norm_num
  have hlog_abs : |Real.log ‖(1 : ℂ) + u‖| ≤ Real.log 2 := by
    rw [abs_le]
    constructor
    · have : Real.log (1 / 2 : ℝ) ≤ Real.log ‖(1 : ℂ) + u‖ :=
        Real.log_le_log (by norm_num) hnorm_lo
      rw [one_div, Real.log_inv] at this
      exact this
    · exact Real.log_le_log (by linarith) hnorm_hi
  rw [Complex.log]
  calc ‖(Real.log ‖(1 : ℂ) + u‖ : ℂ) + (Complex.arg (1 + u) : ℂ) * Complex.I‖
      ≤ ‖(Real.log ‖(1 : ℂ) + u‖ : ℂ)‖ + ‖(Complex.arg (1 + u) : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = |Real.log ‖(1 : ℂ) + u‖| + |Complex.arg (1 + u)| := by
        rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
          Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ Real.log 2 + Real.pi := add_le_add hlog_abs (Complex.abs_arg_le_pi _)

private lemma petalMap_dist_le {r : ℝ} (hr : 1 < r) {n : ℕ} (hn : 1 ≤ n) (hrn : (r⁻¹) ^ n ≤ 1 / 2)
    (k : Fin n) {w : ℂ} (hw : w ∈ Metric.closedBall (0 : ℂ) 1) :
    ‖petalMap r n k w - rootOfUnity n k * (r : ℂ)‖ ≤
      r * ((Real.log 2 + Real.pi) / (n : ℝ)) * Real.exp ((Real.log 2 + Real.pi) / (n : ℝ)) := by
  have hr_pos : 0 < r := by linarith
  have hrn_pos : 0 < r ^ n := pow_pos hr_pos n
  let u : ℂ := w / (r : ℂ) ^ n
  have hu : ‖u‖ ≤ 1 / 2 := by
    have hw' : ‖w‖ ≤ 1 := by simpa using hw
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos,
      div_eq_mul_inv, ← inv_pow]
    calc ‖w‖ * (r⁻¹) ^ n ≤ 1 * (r⁻¹) ^ n := by gcongr
      _ ≤ 1 / 2 := by linarith
  have h1u_ne : (1 : ℂ) + u ≠ 0 := by
    intro h0
    have : ‖u‖ = 1 := by
      have : u = -1 := eq_neg_of_add_eq_zero_right h0
      rw [this, norm_neg, norm_one]
    linarith
  have hmul : (r : ℂ) ^ n + w = ((r ^ n : ℝ) : ℂ) * (1 + u) := by
    have hrnC : (r : ℂ) ^ n ≠ 0 := pow_ne_zero n (Complex.ofReal_ne_zero.mpr hr_pos.ne')
    push_cast
    simp only [u]
    field_simp [hrnC]
  have hlog : Complex.log ((r : ℂ) ^ n + w) =
      (Real.log (r ^ n) : ℂ) + Complex.log (1 + u) := by
    rw [hmul, Complex.log_ofReal_mul hrn_pos h1u_ne]
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hroot : rootN n ((r : ℂ) ^ n + w) = (r : ℂ) * Complex.exp (Complex.log (1 + u) / (n : ℂ)) := by
    rw [rootN, hlog, add_div, Complex.exp_add, Real.log_pow]
    have h1 : (((n : ℝ) * Real.log r : ℝ) : ℂ) / (n : ℂ) = (Real.log r : ℂ) := by
      push_cast
      have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact mul_div_cancel_left₀ _ hnC
    rw [h1, ← Complex.ofReal_exp, Real.exp_log hr_pos]
  rw [petalMap, hroot]
  have hfac : rootOfUnity n k * ((r : ℂ) * Complex.exp (Complex.log (1 + u) / (n : ℂ))) -
      rootOfUnity n k * (r : ℂ) =
      rootOfUnity n k * (r : ℂ) * (Complex.exp (Complex.log (1 + u) / (n : ℂ)) - 1) := by ring
  rw [hfac, norm_mul, norm_mul, norm_rootOfUnity, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hr_pos]
  let v : ℂ := Complex.log (1 + u) / (n : ℂ)
  have hv : ‖v‖ ≤ (Real.log 2 + Real.pi) / (n : ℝ) := by
    rw [norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (norm_log_one_add_le hu) (Nat.cast_nonneg n)
  calc r * ‖Complex.exp v - 1‖
      ≤ r * (‖v‖ * Real.exp ‖v‖) := by
        gcongr; exact norm_exp_sub_one_le_mul_exp v
    _ ≤ r * (((Real.log 2 + Real.pi) / (n : ℝ)) * Real.exp ((Real.log 2 + Real.pi) / (n : ℝ))) := by
        gcongr
    _ = r * ((Real.log 2 + Real.pi) / (n : ℝ)) * Real.exp ((Real.log 2 + Real.pi) / (n : ℝ)) := by
        ring

theorem erdos_1048.variants.pommerenke_diam_tendsto_zero (r : ℝ) (hr : 1 < r) (ε : ℝ)
    (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ f : ℂ[X], f = (X : ℂ[X]) ^ n - C ((r : ℂ) ^ n) →
      ∀ z ∈ levelSet f,
        Metric.ediam (connectedComponentIn (levelSet f) z) < ENNReal.ofReal ε := by
  have hr_pos : 0 < r := by linarith
  have hinv_lt : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr
  have hinv_nn : 0 ≤ r⁻¹ := inv_nonneg.mpr hr_pos.le
  have htend_pow : Filter.Tendsto (fun n : ℕ => (r⁻¹) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hinv_nn hinv_lt
  have hev_pow : ∀ᶠ n : ℕ in Filter.atTop, (r⁻¹) ^ n ≤ 1 / 2 :=
    htend_pow.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  let C0 : ℝ := Real.log 2 + Real.pi
  have hC0_pos : 0 < C0 := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have : 0 < Real.pi := Real.pi_pos
    linarith
  have htend_bound : Filter.Tendsto
      (fun n : ℕ => 2 * (r * (C0 / (n : ℝ)) * Real.exp (C0 / (n : ℝ)))) Filter.atTop (nhds 0) := by
    have hdiv : Filter.Tendsto (fun n : ℕ => C0 / (n : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hexp : Filter.Tendsto (fun n : ℕ => Real.exp (C0 / (n : ℝ))) Filter.atTop (nhds 1) := by
      simpa [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp hdiv
    have hmul : Filter.Tendsto
        (fun n : ℕ => 2 * (r * (C0 / (n : ℝ)) * Real.exp (C0 / (n : ℝ)))) Filter.atTop
        (nhds (2 * (r * 0 * 1))) :=
      tendsto_const_nhds.mul ((tendsto_const_nhds.mul hdiv).mul hexp)
    simpa using hmul
  have hev_eps : ∀ᶠ n : ℕ in Filter.atTop,
      2 * (r * (C0 / (n : ℝ)) * Real.exp (C0 / (n : ℝ))) < ε :=
    htend_bound.eventually (gt_mem_nhds hε)
  filter_upwards [Filter.eventually_ge_atTop 1, hev_pow, hev_eps] with n hn hrn hbound
  intro f hf z hz
  subst hf
  obtain ⟨k, hk⟩ := connectedComponentIn_pow_sub_eq_petal hr hn hz
  rw [hk]
  let B : ℝ := 2 * (r * (C0 / (n : ℝ)) * Real.exp (C0 / (n : ℝ)))
  have hdiam_le : Metric.ediam (petalMap r n k '' Metric.closedBall (0 : ℂ) 1) ≤ ENNReal.ofReal B := by
    refine Metric.ediam_le_of_forall_dist_le ?_
    rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩
    have h1 := petalMap_dist_le hr hn hrn k hw₁
    have h2 := petalMap_dist_le hr hn hrn k hw₂
    calc dist (petalMap r n k w₁) (petalMap r n k w₂)
        ≤ dist (petalMap r n k w₁) (rootOfUnity n k * (r : ℂ)) +
            dist (rootOfUnity n k * (r : ℂ)) (petalMap r n k w₂) := dist_triangle _ _ _
      _ = ‖petalMap r n k w₁ - rootOfUnity n k * (r : ℂ)‖ +
            ‖petalMap r n k w₂ - rootOfUnity n k * (r : ℂ)‖ := by
          rw [dist_eq_norm, dist_comm, dist_eq_norm]
      _ ≤ B := by dsimp [B, C0]; linarith
  exact lt_of_le_of_lt hdiam_le (ENNReal.ofReal_lt_ofReal_iff hε |>.mpr hbound)

theorem erdos_1048.variants.diam_ge_two_is_best (n : ℕ) (hn : 1 ≤ n) :
    Metric.ediam (connectedComponentIn (levelSet ((X : ℂ[X]) ^ n)) 0) = 2 := by
  have hS : levelSet ((X : ℂ[X]) ^ n) = Metric.closedBall (0 : ℂ) 1 := by
    ext z
    simp only [levelSet, Set.mem_ofPred_eq, eval_pow, eval_X, norm_pow, Metric.mem_closedBall,
      dist_zero_right]
    constructor
    · intro h
      by_contra hlt
      push Not at hlt
      have : (1 : ℝ) ^ n < ‖z‖ ^ n := pow_lt_pow_left₀ hlt zero_le_one (by omega)
      rw [one_pow] at this
      linarith
    · intro h
      calc ‖z‖ ^ n ≤ 1 ^ n := pow_le_pow_left₀ (norm_nonneg z) h n
        _ = 1 := one_pow n
  rw [hS]
  have h0 : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by simp
  have hconn : connectedComponentIn (Metric.closedBall (0 : ℂ) 1) 0 = Metric.closedBall (0 : ℂ) 1 := by
    refine Set.Subset.antisymm (connectedComponentIn_subset _ _) ?_
    exact (convex_closedBall (0 : ℂ) 1).isPreconnected.subset_connectedComponentIn h0 Set.Subset.rfl
  rw [hconn]
  refine le_antisymm ?_ ?_
  · have hle : Metric.ediam (Metric.closedBall (0 : ℂ) 1) ≤ ENNReal.ofReal 2 := by
      refine Metric.ediam_le_of_forall_dist_le ?_
      intro x hx y hy
      rw [Metric.mem_closedBall, dist_zero_right] at hx hy
      calc dist x y ≤ dist x 0 + dist 0 y := dist_triangle _ _ _
        _ = ‖x‖ + ‖y‖ := by rw [dist_zero_right, dist_zero_left]
        _ ≤ 2 := by linarith
    simpa using hle
  · have h1 : (1 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by simp
    have hm1 : (-1 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by simp
    have hdist : edist (1 : ℂ) (-1 : ℂ) ≤ Metric.ediam (Metric.closedBall (0 : ℂ) 1) :=
      Metric.edist_le_ediam_of_mem h1 hm1
    have hval : edist (1 : ℂ) (-1 : ℂ) = 2 := by
      rw [edist_dist, dist_eq_norm]
      have : (1 : ℂ) - (-1 : ℂ) = (2 : ℂ) := by ring
      rw [this]
      norm_num
    rw [← hval]
    exact hdist

/-! ### Part 2: General lemniscate component, Blaschke, Stewart, AM-GM disk, and Gauss–Lucas lemmas -/

private lemma openLevelSet_subset_levelSet (f : ℂ[X]) : openLevelSet f ⊆ levelSet f :=
  fun z h => show ‖f.eval z‖ ≤ 1 from le_of_lt h

private lemma multiset_prod_sub_zero_norm_le_one {s : Multiset ℂ} (hs : ∀ w ∈ s, ‖w‖ ≤ 1) :
    (s.map fun w => ‖(0 : ℂ) - w‖).prod ≤ 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have hmap : ((a ::ₘ t).map fun w => ‖(0 : ℂ) - w‖).prod =
        ‖a‖ * (t.map fun w => ‖(0 : ℂ) - w‖).prod := by
      rw [Multiset.map_cons, Multiset.prod_cons, zero_sub, norm_neg]
    rw [hmap]
    calc ‖a‖ * (t.map fun w => ‖(0 : ℂ) - w‖).prod
        ≤ 1 * 1 := mul_le_mul (hs a (Multiset.mem_cons_self a t))
          (ih fun w hw => hs w (Multiset.mem_cons_of_mem hw))
          (Multiset.prod_nonneg fun x hx => by
            obtain ⟨w, _, rfl⟩ := Multiset.mem_map.mp hx; exact norm_nonneg _)
          zero_le_one
      _ = 1 := one_mul 1

private lemma infinite_ball (a : ℂ) {ε : ℝ} (hε : 0 < ε) : (Metric.ball a ε).Infinite := by
  let g : ℕ → ℂ := fun n => a + (((ε / (n + 2 : ℝ) : ℝ) : ℂ))
  have hinj : Function.Injective g := by
    intro m k hmk
    have h1 : (((ε / (m + 2 : ℝ) : ℝ) : ℂ)) = (((ε / (k + 2 : ℝ) : ℝ) : ℂ)) :=
      add_left_cancel hmk
    have h2 : ε / (m + 2 : ℝ) = ε / (k + 2 : ℝ) := Complex.ofReal_injective h1
    have hm : (m : ℝ) + 2 ≠ 0 := by positivity
    have hk : (k : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hm, hk] at h2
    exact Nat.cast_injective (by linarith : (m : ℝ) = (k : ℝ))
  have hsub : Set.range g ⊆ Metric.ball a ε := by
    rintro _ ⟨n, rfl⟩
    rw [Metric.mem_ball, dist_eq_norm]
    simp only [g, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs]
    have hn2 : (0 : ℝ) < (n + 2 : ℝ) := by positivity
    rw [abs_of_pos (div_pos hε hn2)]
    exact div_lt_self hε (by linarith)
  exact (Set.infinite_range_of_injective hinj).mono hsub

private lemma closure_biUnion_finset {α : Type*} [DecidableEq α] (s : Finset α)
    (F : α → Set ℂ) :
    closure (⋃ a ∈ s, F a) = ⋃ a ∈ s, closure (F a) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    simp only [Finset.mem_insert, Set.iUnion_iUnion_eq_or_left, closure_union, ih]

private lemma isClosed_connectedComponentIn_of_isClosed {S : Set ℂ} (hS : IsClosed S) (a : ℂ) :
    IsClosed (connectedComponentIn S a) := by
  by_cases ha : a ∈ S
  · rw [← closure_subset_iff_isClosed]
    have hcl_sub : closure (connectedComponentIn S a) ⊆ S :=
      closure_minimal (connectedComponentIn_subset S a) hS
    exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn ha)) hcl_sub
  · rw [connectedComponentIn_eq_empty ha]
    exact isClosed_empty

private lemma monic_roots_card {f : ℂ[X]} :
    f.roots.card = f.natDegree :=
  (IsAlgClosed.splits f).natDegree_eq_card_roots.symm

private lemma monic_eq_prod_roots {f : ℂ[X]} (hmonic : f.Monic) :
    f = (f.roots.map fun w => X - C w).prod :=
  (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmonic monic_roots_card).symm

private lemma monic_eval_eq_prod_roots {f : ℂ[X]} (hmonic : f.Monic) (z : ℂ) :
    f.eval z = (f.roots.map fun w => z - w).prod := by
  conv_lhs => rw [monic_eq_prod_roots hmonic]
  rw [Polynomial.eval_multiset_prod, Multiset.map_map]
  congr 1
  ext w
  simp

private lemma monic_norm_eval_eq_prod_roots {f : ℂ[X]} (hmonic : f.Monic) (z : ℂ) :
    ‖f.eval z‖ = (f.roots.map fun w => ‖z - w‖).prod := by
  rw [monic_eval_eq_prod_roots hmonic z]
  induction f.roots using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

private lemma degree_pos_of_ge_one {f : ℂ[X]} (hdeg : f.degree ≥ 1) : 0 < f.degree :=
  lt_of_lt_of_le (by norm_num) hdeg

private lemma natDegree_pos_of_degree_ge_one {f : ℂ[X]} (hdeg : f.degree ≥ 1) :
    1 ≤ f.natDegree := by
  have hne : f ≠ 0 := by
    intro h0; rw [h0, Polynomial.degree_zero] at hdeg; exact not_le_of_gt (WithBot.bot_lt_coe 1) hdeg
  rw [Polynomial.degree_eq_natDegree hne] at hdeg
  exact_mod_cast hdeg

private lemma isBounded_levelSet {f : ℂ[X]} (hf : 0 < f.degree) :
    Bornology.IsBounded (levelSet f) := by
  have h : Filter.Tendsto (fun z : ℂ => ‖f.eval z‖) (Filter.cocompact ℂ) Filter.atTop :=
    f.tendsto_norm_atTop hf (z := id) (by simpa using tendsto_norm_cocompact_atTop)
  obtain ⟨K, hK, hKs⟩ := Filter.mem_cocompact.1 (h.eventually_gt_atTop 1)
  refine hK.isBounded.subset ?_
  intro z hz
  by_contra hzK
  have hgt := hKs hzK
  simp only [levelSet, Set.mem_ofPred_eq] at hz hgt
  linarith

private lemma isCompact_levelSet {f : ℂ[X]} (hf : 0 < f.degree) :
    IsCompact (levelSet f) :=
  Metric.isCompact_of_isClosed_isBounded
    (isClosed_le (Polynomial.continuous f).norm continuous_const)
    (isBounded_levelSet hf)

private lemma frontier_openComponent_norm_eq_one (f : ℂ[X]) {z : ℂ} (_hz : z ∈ openLevelSet f)
    {w : ℂ} (hw : w ∈ frontier (connectedComponentIn (openLevelSet f) z)) :
    ‖f.eval w‖ = 1 := by
  set U := connectedComponentIn (openLevelSet f) z
  have hopenS : IsOpen (openLevelSet f) := isOpen_lt (Polynomial.continuous f).norm continuous_const
  have hopenU : IsOpen U := hopenS.connectedComponentIn
  have hcl_sub : closure U ⊆ levelSet f :=
    closure_minimal ((connectedComponentIn_subset _ _).trans (openLevelSet_subset_levelSet f))
      (isClosed_le (Polynomial.continuous f).norm continuous_const)
  have hle : ‖f.eval w‖ ≤ 1 := hcl_sub (frontier_subset_closure hw)
  refine le_antisymm hle ?_
  by_contra hlt
  push Not at hlt
  have hwS : w ∈ openLevelSet f := hlt
  obtain ⟨v, hvW, hvU⟩ := mem_closure_iff.1 (frontier_subset_closure hw) _
    hopenS.connectedComponentIn (mem_connectedComponentIn hwS)
  have h1 : connectedComponentIn (openLevelSet f) w = connectedComponentIn (openLevelSet f) v :=
    connectedComponentIn_eq hvW
  have h2 : connectedComponentIn (openLevelSet f) z = connectedComponentIn (openLevelSet f) v :=
    connectedComponentIn_eq hvU
  have hwU : w ∈ U := by
    show w ∈ connectedComponentIn (openLevelSet f) z
    rw [h2, ← h1]
    exact mem_connectedComponentIn hwS
  rw [hopenU.frontier_eq] at hw
  exact hw.2 hwU

private lemma exists_root_mem_openComponent {f : ℂ[X]} (hf : 0 < f.degree) {z : ℂ}
    (hz : z ∈ openLevelSet f) :
    ∃ r ∈ connectedComponentIn (openLevelSet f) z, f.eval r = 0 := by
  set U := connectedComponentIn (openLevelSet f) z
  have hUb : Bornology.IsBounded U :=
    (isBounded_levelSet hf).subset ((connectedComponentIn_subset _ _).trans (openLevelSet_subset_levelSet f))
  by_contra hno
  push Not at hno
  have hne : ∀ w ∈ closure U, f.eval w ≠ 0 := by
    intro w hw
    rw [closure_eq_self_union_frontier] at hw
    rcases hw with hw | hw
    · exact hno w hw
    · intro h0
      have h1 := frontier_openComponent_norm_eq_one f hz hw
      rw [h0, norm_zero] at h1
      norm_num at h1
  have hd : DiffContOnCl ℂ (fun w => (f.eval w)⁻¹) U :=
    ⟨fun w hw => ((Polynomial.differentiable f w).inv (hne w (subset_closure hw))).differentiableWithinAt,
      (Polynomial.continuous f).continuousOn.inv₀ hne⟩
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le hUb hd (C := 1)
    (fun w hw => by rw [norm_inv, frontier_openComponent_norm_eq_one f hz hw, inv_one])
    (subset_closure (mem_connectedComponentIn hz))
  rw [norm_inv] at hmax
  have hpos : 0 < ‖f.eval z‖ := norm_pos_iff.2 (hno z (mem_connectedComponentIn hz))
  have hge : 1 ≤ ‖f.eval z‖ := by
    have := (inv_le_one₀ hpos).mp hmax
    exact this
  have hlt : ‖f.eval z‖ < 1 := hz
  linarith

private lemma levelSet_subset_closure_openLevelSet {f : ℂ[X]} (hf : 0 < f.degree) :
    levelSet f ⊆ closure (openLevelSet f) := by
  intro a ha
  by_cases hlt : ‖f.eval a‖ < 1
  · exact subset_closure hlt
  · have heq : ‖f.eval a‖ = 1 := le_antisymm ha (not_lt.mp hlt)
    rw [Metric.mem_closure_iff]
    intro ε hε
    by_contra hno
    push Not at hno
    have hge : ∀ w ∈ Metric.ball a ε, 1 ≤ ‖f.eval w‖ := by
      intro w hw
      by_contra hltw
      push Not at hltw
      have hdist := hno w hltw
      rw [Metric.mem_ball, dist_comm] at hw
      linarith
    have hne : ∀ w ∈ Metric.ball a ε, f.eval w ≠ 0 := by
      intro w hw h0
      have := hge w hw
      rw [h0, norm_zero] at this
      linarith
    have hdiff : DifferentiableOn ℂ (fun w => (f.eval w)⁻¹) (Metric.ball a ε) := fun w hw =>
      ((Polynomial.differentiable f w).inv (hne w hw)).differentiableWithinAt
    have hmax : IsMaxOn (norm ∘ fun w => (f.eval w)⁻¹) (Metric.ball a ε) a := by
      intro w hw
      simp only [Function.comp_apply, norm_inv, heq, inv_one]
      exact inv_le_one_of_one_le₀ (hge w hw)
    have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
      (convex_ball a ε).isPreconnected Metric.isOpen_ball hdiff (Metric.mem_ball_self hε) hmax
    have hconst_f : ∀ w ∈ Metric.ball a ε, (f - C (f.eval a)).eval w = 0 := by
      intro w hw
      have hinv : (f.eval w)⁻¹ = (f.eval a)⁻¹ := hconst hw
      have hfeq : f.eval w = f.eval a := inv_injective hinv
      simp [hfeq]
    have hsub : Metric.ball a ε ⊆ {w : ℂ | (f - C (f.eval a)).IsRoot w} := fun w hw =>
      hconst_f w hw
    have hpoly0 : f - C (f.eval a) = 0 :=
      Polynomial.eq_zero_of_infinite_isRoot _ ((infinite_ball a hε).mono hsub)
    have hfeqC : f = C (f.eval a) := sub_eq_zero.mp hpoly0
    rw [hfeqC] at hf
    exact not_lt_of_ge Polynomial.degree_C_le hf

private lemma exists_openComponent_closure_mem {f : ℂ[X]} (hf : 0 < f.degree) {a : ℂ}
    (ha : a ∈ levelSet f) :
    ∃ r ∈ f.roots, a ∈ closure (connectedComponentIn (openLevelSet f) r) := by
  classical
  have hf0 : f ≠ 0 := by
    intro h0; rw [h0, Polynomial.degree_zero] at hf; exact not_lt_of_ge bot_le hf
  have hcov : openLevelSet f ⊆ ⋃ r ∈ f.roots.toFinset, connectedComponentIn (openLevelSet f) r := by
    intro w hw
    obtain ⟨r, hrU, hr0⟩ := exists_root_mem_openComponent hf hw
    have hr_mem : r ∈ f.roots.toFinset := by
      simp [Multiset.mem_toFinset, Polynomial.mem_roots hf0, hr0]
    refine Set.mem_biUnion hr_mem ?_
    rw [← connectedComponentIn_eq hrU]
    exact mem_connectedComponentIn hw
  have ha_cl : a ∈ closure (openLevelSet f) := levelSet_subset_closure_openLevelSet hf ha
  have ha_cl2 : a ∈ closure (⋃ r ∈ f.roots.toFinset, connectedComponentIn (openLevelSet f) r) :=
    closure_mono hcov ha_cl
  rw [closure_biUnion_finset] at ha_cl2
  obtain ⟨r, hr_mem, har⟩ := Set.mem_iUnion₂.mp ha_cl2
  exact ⟨r, Multiset.mem_toFinset.mp hr_mem, har⟩

private lemma exists_root_mem_closedComponent {f : ℂ[X]} (hf : 0 < f.degree) {a : ℂ}
    (ha : a ∈ levelSet f) :
    ∃ r ∈ connectedComponentIn (levelSet f) a, f.eval r = 0 := by
  have hf0 : f ≠ 0 := by
    intro h0; rw [h0, Polynomial.degree_zero] at hf; exact not_lt_of_ge bot_le hf
  obtain ⟨r, hr_roots, har⟩ := exists_openComponent_closure_mem hf ha
  have hr0 : f.eval r = 0 := (Polynomial.mem_roots hf0).mp hr_roots
  have hr_open : r ∈ openLevelSet f := by
    show ‖f.eval r‖ < 1; rw [hr0, norm_zero]; norm_num
  set U := connectedComponentIn (openLevelSet f) r
  have hcl_conn : IsPreconnected (closure U) :=
    isPreconnected_connectedComponentIn.closure
  have hcl_sub : closure U ⊆ levelSet f :=
    closure_minimal ((connectedComponentIn_subset _ _).trans (openLevelSet_subset_levelSet f))
      (isClosed_le (Polynomial.continuous f).norm continuous_const)
  have hsub : closure U ⊆ connectedComponentIn (levelSet f) a :=
    hcl_conn.subset_connectedComponentIn har hcl_sub
  exact ⟨r, hsub (subset_closure (mem_connectedComponentIn hr_open)), hr0⟩

private lemma blaschke_norm_le {w z : ℂ} (hw : ‖w‖ ≤ 1) (hz : ‖z‖ ≤ 1) :
    ‖z - w‖ ≤ ‖1 - starRingEnd ℂ w * z‖ := by
  have hsq : ‖z - w‖ ^ 2 ≤ ‖1 - starRingEnd ℂ w * z‖ ^ 2 := by
    have h1 : ‖1 - starRingEnd ℂ w * z‖ ^ 2 - ‖z - w‖ ^ 2 =
        (1 - ‖w‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
      have hns : ∀ c : ℂ, ‖c‖ ^ 2 = Complex.normSq c := fun c => Complex.sq_norm c
      rw [hns, hns, hns, hns]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
        Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    have h2 : 0 ≤ (1 - ‖w‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
      have hw2 : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
      have hz2 : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
      nlinarith
    linarith
  nlinarith [norm_nonneg (z - w), norm_nonneg (1 - starRingEnd ℂ w * z)]

private lemma exists_norm_gt_one_in_openComponent_zero {f : ℂ[X]} (hmonic : f.Monic)
    (_hdeg : f.degree ≥ 1) (hroots : ∀ z ∈ f.roots, ‖z‖ ≤ 1)
    (h0_open : (0 : ℂ) ∈ openLevelSet f)
    (hU_roots : ∀ w ∈ f.roots, w ∈ connectedComponentIn (openLevelSet f) 0 → ‖w‖ < 1)
    (hne_pow : f ≠ (X : ℂ[X]) ^ f.natDegree) :
    ∃ ζ ∈ connectedComponentIn (openLevelSet f) 0, 1 < ‖ζ‖ := by
  classical
  set U := connectedComponentIn (openLevelSet f) 0
  have hopenS : IsOpen (openLevelSet f) := isOpen_lt (Polynomial.continuous f).norm continuous_const
  have hopenU : IsOpen U := hopenS.connectedComponentIn
  by_contra hno
  push Not at hno
  have hcl_ball : closure U ⊆ Metric.closedBall (0 : ℂ) 1 :=
    closure_minimal (fun z hz => by simpa using hno z hz) Metric.isClosed_closedBall
  let Rin : Multiset ℂ := f.roots.filter (· ∈ U)
  let Rout : Multiset ℂ := f.roots.filter (· ∉ U)
  have hroots_split : f.roots = Rin + Rout := (Multiset.filter_add_not (· ∈ U) f.roots).symm
  let P : ℂ[X] :=
    (Rin.map fun w => (1 : ℂ[X]) - C (starRingEnd ℂ w) * X).prod *
    (Rout.map fun w => X - C w).prod
  have hPeval : ∀ z : ℂ, P.eval z =
      (Rin.map fun w => 1 - starRingEnd ℂ w * z).prod * (Rout.map fun w => z - w).prod := by
    intro z
    simp only [P, Polynomial.eval_mul, Polynomial.eval_multiset_prod, Multiset.map_map]
    congr 1 <;> (congr 1; ext w; simp)
  have hPnorm : ∀ z : ℂ, ‖P.eval z‖ =
      (Rin.map fun w => ‖1 - starRingEnd ℂ w * z‖).prod * (Rout.map fun w => ‖z - w‖).prod := by
    intro z
    rw [hPeval z, norm_mul]
    congr 1
    · induction Rin using Multiset.induction_on with
      | empty => simp
      | cons a s ih => simp [ih]
    · induction Rout using Multiset.induction_on with
      | empty => simp
      | cons a s ih => simp [ih]
  have hPne : ∀ z ∈ closure U, P.eval z ≠ 0 := by
    intro z hz h0
    rw [hPeval z, mul_eq_zero] at h0
    rcases h0 with h1 | h2
    · rw [Multiset.prod_eq_zero_iff] at h1
      obtain ⟨w, hw, hzw⟩ := Multiset.mem_map.mp h1
      have hw_r : w ∈ f.roots := (Multiset.mem_filter.mp hw).1
      have hw_U : w ∈ U := (Multiset.mem_filter.mp hw).2
      have hwn : ‖w‖ < 1 := hU_roots w hw_r hw_U
      have hzn : ‖z‖ ≤ 1 := by simpa using hcl_ball hz
      have hmul_lt : ‖starRingEnd ℂ w * z‖ < 1 := by
        rw [norm_mul, Complex.norm_conj]
        nlinarith [norm_nonneg w, norm_nonneg z]
      have h1eq : starRingEnd ℂ w * z = 1 := (sub_eq_zero.mp hzw).symm
      rw [h1eq, norm_one] at hmul_lt
      exact lt_irrefl 1 hmul_lt
    · rw [Multiset.prod_eq_zero_iff] at h2
      obtain ⟨w, hw, hzw⟩ := Multiset.mem_map.mp h2
      have hw_r : w ∈ f.roots := (Multiset.mem_filter.mp hw).1
      have hw_notU : w ∉ U := (Multiset.mem_filter.mp hw).2
      have hzw_eq : z = w := sub_eq_zero.mp hzw
      subst hzw_eq
      have hfz0 : f.eval z = 0 := (Polynomial.mem_roots hmonic.ne_zero).mp hw_r
      rw [closure_eq_self_union_frontier] at hz
      rcases hz with hzU | hzfr
      · exact hw_notU hzU
      · have h1 := frontier_openComponent_norm_eq_one f h0_open hzfr
        rw [hfz0, norm_zero] at h1
        norm_num at h1
  have hPfr : ∀ z ∈ frontier U, 1 ≤ ‖P.eval z‖ := by
    intro z hz
    have hzn : ‖z‖ ≤ 1 := by simpa using hcl_ball (frontier_subset_closure hz)
    have hfz1 : ‖f.eval z‖ = 1 := frontier_openComponent_norm_eq_one f h0_open hz
    rw [← hfz1, monic_norm_eval_eq_prod_roots hmonic z, hroots_split, Multiset.map_add,
      Multiset.prod_add, hPnorm z]
    have hprod_le : ∀ s : Multiset ℂ, (∀ w ∈ s, ‖w‖ ≤ 1) →
        (s.map fun w => ‖z - w‖).prod ≤ (s.map fun w => ‖1 - starRingEnd ℂ w * z‖).prod := by
      intro s hs
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a t ih =>
        simp only [Multiset.map_cons, Multiset.prod_cons]
        have ha : ‖a‖ ≤ 1 := hs a (Multiset.mem_cons_self a t)
        have ht : ∀ w ∈ t, ‖w‖ ≤ 1 := fun w hw => hs w (Multiset.mem_cons_of_mem hw)
        exact mul_le_mul (blaschke_norm_le ha hzn) (ih ht)
          (Multiset.prod_nonneg fun x hx => by
            obtain ⟨w, _, rfl⟩ := Multiset.mem_map.mp hx; exact norm_nonneg _)
          (norm_nonneg _)
    exact mul_le_mul_of_nonneg_right
      (hprod_le Rin (fun w hw => hroots w (Multiset.mem_filter.mp hw).1))
      (Multiset.prod_nonneg fun x hx => by
        obtain ⟨w, _, rfl⟩ := Multiset.mem_map.mp hx; exact norm_nonneg _)
  have hP0_le : ‖P.eval 0‖ ≤ 1 := by
    rw [hPnorm 0]
    have h1 : (Rin.map fun w => ‖1 - starRingEnd ℂ w * 0‖).prod = 1 := by
      have : (Rin.map fun w => ‖1 - starRingEnd ℂ w * 0‖) = Rin.map fun _ => (1 : ℝ) := by
        congr 1; ext w; simp
      rw [this, Multiset.map_const', Multiset.prod_replicate, one_pow]
    rw [h1, one_mul]
    exact multiset_prod_sub_zero_norm_le_one (fun w hw => hroots w (Multiset.mem_filter.mp hw).1)
  have hUb : Bornology.IsBounded U := Metric.isBounded_closedBall.subset (subset_closure.trans hcl_ball)
  have hd : DiffContOnCl ℂ (fun z => (P.eval z)⁻¹) U :=
    ⟨fun z hz => ((Polynomial.differentiable P z).inv (hPne z (subset_closure hz))).differentiableWithinAt,
      (Polynomial.continuous P).continuousOn.inv₀ hPne⟩
  have hle1 : ∀ z ∈ closure U, ‖(P.eval z)⁻¹‖ ≤ 1 := fun z hz =>
    Complex.norm_le_of_forall_mem_frontier_norm_le hUb hd (C := 1)
      (fun w hw => by rw [norm_inv]; exact inv_le_one_of_one_le₀ (hPfr w hw)) hz
  have hP0_ge : 1 ≤ ‖P.eval 0‖ := by
    have h0le := hle1 0 (subset_closure (mem_connectedComponentIn h0_open))
    rw [norm_inv] at h0le
    have hpos : 0 < ‖P.eval 0‖ := norm_pos_iff.2 (hPne 0 (subset_closure (mem_connectedComponentIn h0_open)))
    exact (inv_le_one₀ hpos).mp h0le
  have hP0_eq : ‖P.eval 0‖ = 1 := le_antisymm hP0_le hP0_ge
  have hmax : IsMaxOn (norm ∘ fun z => (P.eval z)⁻¹) U 0 := by
    intro z hz
    simp only [Function.comp_apply, norm_inv, hP0_eq, inv_one]
    have := hle1 z (subset_closure hz)
    rwa [norm_inv] at this
  have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    isPreconnected_connectedComponentIn hopenU hd.differentiableOn (mem_connectedComponentIn h0_open) hmax
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hopenU 0 (mem_connectedComponentIn h0_open)
  have hPconst : P = C (P.eval 0) := by
    have hsub : Metric.ball (0 : ℂ) δ ⊆ {z : ℂ | (P - C (P.eval 0)).IsRoot z} := by
      intro z hz
      have hinv : (P.eval z)⁻¹ = (P.eval 0)⁻¹ := hconst (hδ_sub hz)
      have heq : P.eval z = P.eval 0 := inv_injective hinv
      simp [heq]
    exact sub_eq_zero.mp (Polynomial.eq_zero_of_infinite_isRoot _ ((infinite_ball 0 hδ_pos).mono hsub))
  have hP_all_ne : ∀ z : ℂ, P.eval z ≠ 0 := by
    intro z
    rw [hPconst, Polynomial.eval_C]
    exact hPne 0 (subset_closure (mem_connectedComponentIn h0_open))
  have hRout_empty : Rout = 0 := by
    by_contra hne
    obtain ⟨w, hw⟩ := Multiset.exists_mem_of_ne_zero hne
    have hPw : P.eval w = 0 := by
      rw [hPeval w, mul_eq_zero]
      right
      exact Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨w, hw, sub_self w⟩)
    exact hP_all_ne w hPw
  have hRin_zero : ∀ w ∈ Rin, w = 0 := by
    intro w hw
    by_contra hw0
    have hsw : starRingEnd ℂ w ≠ 0 := (_root_.map_ne_zero _).mpr hw0
    have hPinv : P.eval (starRingEnd ℂ w)⁻¹ = 0 := by
      rw [hPeval, mul_eq_zero]
      left
      refine Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨w, hw, ?_⟩)
      rw [mul_inv_cancel₀ hsw, sub_self]
    exact hP_all_ne _ hPinv
  have hall_zero : ∀ w ∈ f.roots, w = 0 := by
    intro w hw
    rw [hroots_split, hRout_empty, add_zero] at hw
    exact hRin_zero w hw
  have hfpow : f = (X : ℂ[X]) ^ f.natDegree := by
    conv_lhs => rw [monic_eq_prod_roots hmonic]
    have hmap : (f.roots.map fun w => (X : ℂ[X]) - C w) = Multiset.replicate f.roots.card (X : ℂ[X]) := by
      refine Multiset.eq_replicate.mpr ⟨by simp, fun p hp => ?_⟩
      obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hp
      rw [hall_zero w hw, map_zero, sub_zero]
    rw [hmap, Multiset.prod_replicate, monic_roots_card]
  exact hne_pow hfpow

private lemma exists_norm_gt_one_in_closedComponent_zero {r : ℝ} (hr₁ : r ≤ 1) {f : ℂ[X]}
    (hmonic : f.Monic) (hdeg : f.degree ≥ 1) (hroots : ∀ z ∈ f.roots, ‖z‖ ≤ r)
    (hne_pow : f ≠ (X : ℂ[X]) ^ f.natDegree) :
    ∃ ζ ∈ connectedComponentIn (levelSet f) 0, 1 < ‖ζ‖ := by
  have hroots1 : ∀ z ∈ f.roots, ‖z‖ ≤ 1 := fun z hz => (hroots z hz).trans hr₁
  have h0_mem : (0 : ℂ) ∈ levelSet f := by
    show ‖f.eval 0‖ ≤ 1
    rw [monic_norm_eval_eq_prod_roots hmonic 0]
    exact multiset_prod_sub_zero_norm_le_one hroots1
  set E0 := connectedComponentIn (levelSet f) 0
  by_cases h1 : ∃ w ∈ f.roots, w ∈ E0 ∧ ‖w‖ = 1
  · obtain ⟨w, hw_r, hw_E0, hwn⟩ := h1
    have hfw : f.eval w = 0 := (Polynomial.mem_roots hmonic.ne_zero).mp hw_r
    have hw_open : w ∈ openLevelSet f := by show ‖f.eval w‖ < 1; rw [hfw, norm_zero]; norm_num
    have hopenS : IsOpen (openLevelSet f) := isOpen_lt (Polynomial.continuous f).norm continuous_const
    obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hopenS w hw_open
    have hball_sub : Metric.ball w ε ⊆ E0 := by
      have hsub : Metric.ball w ε ⊆ connectedComponentIn (levelSet f) w :=
        (convex_ball w ε).isPreconnected.subset_connectedComponentIn (Metric.mem_ball_self hε_pos)
          (hε_sub.trans (openLevelSet_subset_levelSet f))
      have heq : connectedComponentIn (levelSet f) w = E0 := (connectedComponentIn_eq hw_E0).symm
      rwa [heq] at hsub
    let ζ : ℂ := ((1 + ε / 2 : ℝ) : ℂ) * w
    have hζ_ball : ζ ∈ Metric.ball w ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      have : ζ - w = ((ε / 2 : ℝ) : ℂ) * w := by dsimp [ζ]; push_cast; ring
      rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), hwn, mul_one]
      linarith
    have hζ_norm : 1 < ‖ζ‖ := by
      dsimp [ζ]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), hwn, mul_one]
      linarith
    exact ⟨ζ, hball_sub hζ_ball, hζ_norm⟩
  · push Not at h1
    have hlt_E0 : ∀ w ∈ f.roots, w ∈ E0 → ‖w‖ < 1 := fun w hw hwE =>
      lt_of_le_of_ne (hroots1 w hw) (h1 w hw hwE)
    obtain ⟨w₀, hw₀_E0, hw₀_eval⟩ := exists_root_mem_closedComponent (degree_pos_of_ge_one hdeg) h0_mem
    have hw₀_r : w₀ ∈ f.roots := (Polynomial.mem_roots hmonic.ne_zero).mpr hw₀_eval
    have hw₀_lt : ‖w₀‖ < 1 := hlt_E0 w₀ hw₀_r hw₀_E0
    have h0_open : (0 : ℂ) ∈ openLevelSet f := by
      show ‖f.eval 0‖ < 1
      rw [monic_norm_eval_eq_prod_roots hmonic 0]
      obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hw₀_r
      rw [hs, Multiset.map_cons, Multiset.prod_cons, zero_sub, norm_neg]
      have hs_le : (s.map fun w => ‖(0 : ℂ) - w‖).prod ≤ 1 :=
        multiset_prod_sub_zero_norm_le_one fun w hw =>
          hroots1 w (by rw [hs]; exact Multiset.mem_cons_of_mem hw)
      have hs_nn : 0 ≤ (s.map fun w => ‖(0 : ℂ) - w‖).prod :=
        Multiset.prod_nonneg fun x hx => by obtain ⟨w, _, rfl⟩ := Multiset.mem_map.mp hx; exact norm_nonneg _
      nlinarith [norm_nonneg w₀]
    have hU_sub_E0 : connectedComponentIn (openLevelSet f) 0 ⊆ E0 :=
      connectedComponentIn_mono 0 (openLevelSet_subset_levelSet f)
    obtain ⟨ζ, hζU, hζnorm⟩ := exists_norm_gt_one_in_openComponent_zero hmonic hdeg hroots1 h0_open
      (fun w hw hwU => hlt_E0 w hw (hU_sub_E0 hwU)) hne_pow
    exact ⟨ζ, hU_sub_E0 hζU, hζnorm⟩

private lemma stewart_identity (m s : ℝ) (hm : 0 < m) (hs : 0 ≤ s) (w : ℂ) :
    (s / (m + s)) * ‖(m : ℂ) - w‖ ^ 2 + (m / (m + s)) * ‖((-s : ℝ) : ℂ) - w‖ ^ 2 =
      m * s + ‖w‖ ^ 2 := by
  have hms : m + s ≠ 0 := by linarith
  have hns : ∀ c : ℂ, ‖c‖ ^ 2 = Complex.normSq c := fun c => Complex.sq_norm c
  rw [hns, hns, hns]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im]
  field_simp [hms]
  ring

private lemma stewart_mem_levelSet {r m s : ℝ} (hm : 0 < m) (hs : 0 < s) (hms : m * s + r ^ 2 ≤ 1)
    {f : ℂ[X]} (hmonic : f.Monic) (hroots : ∀ z ∈ f.roots, ‖z‖ ≤ r)
    {z₁ : ℂ} (hz₁_norm : ‖z₁‖ = m) (hz₁_eval : ‖f.eval z₁‖ = 1) :
    ((-s / m : ℝ) : ℂ) * z₁ ∈ levelSet f := by
  show ‖f.eval (((-s / m : ℝ) : ℂ) * z₁)‖ ≤ 1
  let u : ℂ := z₁ / (m : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_div, hz₁_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm, div_self hm.ne']
  have hz₁_eq : z₁ = (m : ℂ) * u := by
    dsimp [u]
    have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
    exact (mul_div_cancel₀ z₁ hmC).symm
  have hzs_eq : ((-s / m : ℝ) : ℂ) * z₁ = ((-s : ℝ) : ℂ) * u := by
    rw [hz₁_eq]
    have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
    push_cast
    field_simp [hmC]
  let p : ℝ := s / (m + s)
  let q : ℝ := m / (m + s)
  have hp_pos : 0 < p := div_pos hs (by linarith)
  have hq_pos : 0 < q := div_pos hm (by linarith)
  have hpq : p + q = 1 := by dsimp [p, q]; field_simp [(by linarith : m + s ≠ 0)]; ring
  have hterm : ∀ w ∈ f.roots,
      (‖z₁ - w‖ ^ 2) ^ p * (‖(((-s : ℝ) : ℂ) * u) - w‖ ^ 2) ^ q ≤ 1 := by
    intro w hw
    let w' : ℂ := w / u
    have hu_ne : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hu_norm; norm_num at hu_norm
    have hw'_norm : ‖w'‖ = ‖w‖ := by dsimp [w']; rw [norm_div, hu_norm, div_one]
    have h1 : ‖z₁ - w‖ = ‖(m : ℂ) - w'‖ := by
      have : z₁ - w = ((m : ℂ) - w') * u := by
        rw [hz₁_eq]; dsimp [w']; rw [sub_mul, div_mul_cancel₀ _ hu_ne]
      rw [this, norm_mul, hu_norm, mul_one]
    have h2 : ‖((-s : ℝ) : ℂ) * u - w‖ = ‖((-s : ℝ) : ℂ) - w'‖ := by
      have : ((-s : ℝ) : ℂ) * u - w = (((-s : ℝ) : ℂ) - w') * u := by
        dsimp [w']; rw [sub_mul, div_mul_cancel₀ _ hu_ne]
      rw [this, norm_mul, hu_norm, mul_one]
    rw [h1, h2]
    calc (‖(m : ℂ) - w'‖ ^ 2) ^ p * (‖((-s : ℝ) : ℂ) - w'‖ ^ 2) ^ q
        ≤ p * ‖(m : ℂ) - w'‖ ^ 2 + q * ‖((-s : ℝ) : ℂ) - w'‖ ^ 2 :=
          Real.geom_mean_le_arith_mean2_weighted hp_pos.le hq_pos.le (sq_nonneg _) (sq_nonneg _) hpq
      _ = m * s + ‖w'‖ ^ 2 := stewart_identity m s hm hs.le w'
      _ ≤ m * s + r ^ 2 := by
          rw [hw'_norm]
          have hr_nn : 0 ≤ r := le_trans (norm_nonneg w) (hroots w hw)
          nlinarith [norm_nonneg w, hroots w hw]
      _ ≤ 1 := hms
  have hprod_le : (‖f.eval z₁‖ ^ 2) ^ p * (‖f.eval (((-s : ℝ) : ℂ) * u)‖ ^ 2) ^ q ≤ 1 := by
    rw [monic_norm_eval_eq_prod_roots hmonic z₁,
      monic_norm_eval_eq_prod_roots hmonic (((-s : ℝ) : ℂ) * u)]
    have hrec : ∀ t : Multiset ℂ, (∀ w ∈ t, ‖w‖ ≤ r) →
        ((t.map fun w => ‖z₁ - w‖).prod ^ 2) ^ p *
          ((t.map fun w => ‖((-s : ℝ) : ℂ) * u - w‖).prod ^ 2) ^ q ≤ 1 := by
      intro t ht
      induction t using Multiset.induction_on with
      | empty => simp
      | cons a t ih =>
        simp only [Multiset.map_cons, Multiset.prod_cons, mul_pow]
        have ha_nn1 : 0 ≤ ‖z₁ - a‖ ^ 2 := sq_nonneg _
        have ha_nn2 : 0 ≤ ‖((-s : ℝ) : ℂ) * u - a‖ ^ 2 := sq_nonneg _
        have ht_nn1 : 0 ≤ (t.map fun w => ‖z₁ - w‖).prod ^ 2 := sq_nonneg _
        have ht_nn2 : 0 ≤ (t.map fun w => ‖((-s : ℝ) : ℂ) * u - w‖).prod ^ 2 := sq_nonneg _
        rw [Real.mul_rpow ha_nn1 ht_nn1, Real.mul_rpow ha_nn2 ht_nn2]
        have hrearr :
            (‖z₁ - a‖ ^ 2) ^ p * ((t.map fun w => ‖z₁ - w‖).prod ^ 2) ^ p *
              ((‖((-s : ℝ) : ℂ) * u - a‖ ^ 2) ^ q *
                ((t.map fun w => ‖((-s : ℝ) : ℂ) * u - w‖).prod ^ 2) ^ q) =
            ((‖z₁ - a‖ ^ 2) ^ p * (‖((-s : ℝ) : ℂ) * u - a‖ ^ 2) ^ q) *
              (((t.map fun w => ‖z₁ - w‖).prod ^ 2) ^ p *
                ((t.map fun w => ‖((-s : ℝ) : ℂ) * u - w‖).prod ^ 2) ^ q) := by ring
        rw [hrearr]
        have ha_le : (‖z₁ - a‖ ^ 2) ^ p * (‖((-s : ℝ) : ℂ) * u - a‖ ^ 2) ^ q ≤ 1 := by
          have ha_r := ht a (Multiset.mem_cons_self a t)
          let w' : ℂ := a / u
          have hu_ne : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hu_norm; norm_num at hu_norm
          have hw'_norm : ‖w'‖ = ‖a‖ := by dsimp [w']; rw [norm_div, hu_norm, div_one]
          have h1 : ‖z₁ - a‖ = ‖(m : ℂ) - w'‖ := by
            have : z₁ - a = ((m : ℂ) - w') * u := by
              rw [hz₁_eq]; dsimp [w']; rw [sub_mul, div_mul_cancel₀ _ hu_ne]
            rw [this, norm_mul, hu_norm, mul_one]
          have h2 : ‖((-s : ℝ) : ℂ) * u - a‖ = ‖((-s : ℝ) : ℂ) - w'‖ := by
            have : ((-s : ℝ) : ℂ) * u - a = (((-s : ℝ) : ℂ) - w') * u := by
              dsimp [w']; rw [sub_mul, div_mul_cancel₀ _ hu_ne]
            rw [this, norm_mul, hu_norm, mul_one]
          rw [h1, h2]
          calc (‖(m : ℂ) - w'‖ ^ 2) ^ p * (‖((-s : ℝ) : ℂ) - w'‖ ^ 2) ^ q
              ≤ p * ‖(m : ℂ) - w'‖ ^ 2 + q * ‖((-s : ℝ) : ℂ) - w'‖ ^ 2 :=
                Real.geom_mean_le_arith_mean2_weighted hp_pos.le hq_pos.le (sq_nonneg _) (sq_nonneg _) hpq
            _ = m * s + ‖w'‖ ^ 2 := stewart_identity m s hm hs.le w'
            _ ≤ m * s + r ^ 2 := by
                rw [hw'_norm]
                nlinarith [norm_nonneg a]
            _ ≤ 1 := hms
        calc ((‖z₁ - a‖ ^ 2) ^ p * (‖((-s : ℝ) : ℂ) * u - a‖ ^ 2) ^ q) *
              (((t.map fun w => ‖z₁ - w‖).prod ^ 2) ^ p *
                ((t.map fun w => ‖((-s : ℝ) : ℂ) * u - w‖).prod ^ 2) ^ q)
            ≤ 1 * 1 := mul_le_mul ha_le (ih fun w hw => ht w (Multiset.mem_cons_of_mem hw))
              (mul_nonneg (Real.rpow_nonneg ht_nn1 _) (Real.rpow_nonneg ht_nn2 _)) zero_le_one
          _ = 1 := one_mul 1
    exact hrec f.roots hroots
  rw [hzs_eq]
  rw [hz₁_eval, one_pow, Real.one_rpow, one_mul] at hprod_le
  by_contra hgt
  push Not at hgt
  have hsq_gt : 1 < ‖f.eval (((-s : ℝ) : ℂ) * u)‖ ^ 2 := by nlinarith [norm_nonneg (f.eval (((-s : ℝ) : ℂ) * u))]
  have hrpow_gt : 1 < (‖f.eval (((-s : ℝ) : ℂ) * u)‖ ^ 2) ^ q := Real.one_lt_rpow hsq_gt hq_pos
  linarith

/-! ### Theorem 6: `diam_gt_two_sub_sq` -/

theorem erdos_1048.variants.diam_gt_two_sub_sq (r : ℝ) (hr₀ : (Real.sqrt 5 - 1) / 2 ≤ r)
    (hr₁ : r ≤ 1) (f : ℂ[X]) (hmonic : f.Monic) (hdeg : f.degree ≥ 1)
    (hroots : ∀ z ∈ f.roots, ‖z‖ ≤ r) :
    ENNReal.ofReal (2 - r ^ 2) < Metric.ediam (connectedComponentIn (levelSet f) 0) := by
  have hr_pos : 0 < r := by
    have hsqrt5 : 1 < Real.sqrt 5 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  by_cases hfpow : f = (X : ℂ[X]) ^ f.natDegree
  · rw [hfpow, erdos_1048.variants.diam_ge_two_is_best f.natDegree (natDegree_pos_of_degree_ge_one hdeg)]
    have hlt : 2 - r ^ 2 < 2 := by nlinarith
    have h2eq : (2 : ENNReal) = ENNReal.ofReal 2 := by norm_num
    rw [h2eq]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 2)).mpr hlt
  · set E0 := connectedComponentIn (levelSet f) 0
    obtain ⟨ζ, hζ_E0, hζ_gt⟩ := exists_norm_gt_one_in_closedComponent_zero hr₁ hmonic hdeg hroots hfpow
    have h0_E0 : (0 : ℂ) ∈ E0 := by
      refine mem_connectedComponentIn ?_
      show ‖f.eval 0‖ ≤ 1
      rw [monic_norm_eval_eq_prod_roots hmonic 0]
      exact multiset_prod_sub_zero_norm_le_one (fun w hw => (hroots w hw).trans hr₁)
    have hE0_compact : IsCompact E0 := by
      have hcl : IsClosed E0 :=
        isClosed_connectedComponentIn_of_isClosed
          (isCompact_levelSet (degree_pos_of_ge_one hdeg)).isClosed 0
      exact (isCompact_levelSet (degree_pos_of_ge_one hdeg)).of_isClosed_subset hcl
        (connectedComponentIn_subset _ _)
    obtain ⟨z₁, hz₁_E0, hz₁_max⟩ :=
      hE0_compact.exists_isMaxOn ⟨0, h0_E0⟩ continuous_norm.continuousOn
    set m : ℝ := ‖z₁‖
    have hm_gt : 1 < m := lt_of_lt_of_le hζ_gt (hz₁_max hζ_E0)
    have hm_pos : 0 < m := by linarith
    have hz₁_eval : ‖f.eval z₁‖ = 1 := by
      have hle : ‖f.eval z₁‖ ≤ 1 := connectedComponentIn_subset (levelSet f) 0 hz₁_E0
      refine le_antisymm hle ?_
      by_contra hlt
      push Not at hlt
      have hopenS : IsOpen (openLevelSet f) := isOpen_lt (Polynomial.continuous f).norm continuous_const
      obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hopenS z₁ hlt
      have hball_E0 : Metric.ball z₁ ε ⊆ E0 := by
        have hsub : Metric.ball z₁ ε ⊆ connectedComponentIn (levelSet f) z₁ :=
          (convex_ball z₁ ε).isPreconnected.subset_connectedComponentIn
            (Metric.mem_ball_self hε_pos) (hε_sub.trans (openLevelSet_subset_levelSet f))
        rwa [(connectedComponentIn_eq hz₁_E0).symm] at hsub
      let z₂ : ℂ := ((1 + ε / (2 * m) : ℝ) : ℂ) * z₁
      have hz₂_ball : z₂ ∈ Metric.ball z₁ ε := by
        rw [Metric.mem_ball, dist_eq_norm]
        have : z₂ - z₁ = ((ε / (2 * m) : ℝ) : ℂ) * z₁ := by dsimp [z₂]; push_cast; ring
        rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
        have : ε / (2 * m) * m = ε / 2 := by field_simp [hm_pos.ne']
        rw [this]; linarith
      have hz₂_norm : m < ‖z₂‖ := by
        dsimp [z₂]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
        have : (1 + ε / (2 * m)) * m = m + ε / 2 := by field_simp [hm_pos.ne']
        rw [this]; linarith
      exact not_lt_of_ge (hz₁_max (hball_E0 hz₂_ball)) hz₂_norm
    rcases eq_or_lt_of_le hr₁ with rfl | hr_lt
    · have hdist : edist z₁ 0 ≤ Metric.ediam E0 := Metric.edist_le_ediam_of_mem hz₁_E0 h0_E0
      rw [edist_dist, dist_zero_right] at hdist
      have hlt : ENNReal.ofReal (2 - (1 : ℝ) ^ 2) < ENNReal.ofReal m :=
        (ENNReal.ofReal_lt_ofReal_iff hm_pos).mpr (by linarith)
      exact lt_of_lt_of_le hlt hdist
    · let T : ℝ := (1 - r ^ 2) / m
      have hT_pos : 0 < T := div_pos (by nlinarith) hm_pos
      let γ : ℝ → ℂ := fun s => ((-s / m : ℝ) : ℂ) * z₁
      have hγ_cont : Continuous γ :=
        (Complex.continuous_ofReal.comp (continuous_neg.div_const m)).mul continuous_const
      have hγ_sub : γ '' Set.Icc 0 T ⊆ levelSet f := by
        rintro _ ⟨s, hs, rfl⟩
        rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
        · simp only [γ, neg_zero, zero_div, Complex.ofReal_zero, zero_mul]
          exact connectedComponentIn_subset _ _ h0_E0
        · have hms : m * s + r ^ 2 ≤ 1 := by
            have h1 : m * s ≤ m * T := mul_le_mul_of_nonneg_left hs.2 hm_pos.le
            have h2 : m * T = 1 - r ^ 2 := mul_div_cancel₀ _ hm_pos.ne'
            linarith
          exact stewart_mem_levelSet hm_pos hs_pos hms hmonic hroots rfl hz₁_eval
      have hγ_E0 : γ '' Set.Icc 0 T ⊆ E0 := by
        have hconn : IsPreconnected (γ '' Set.Icc 0 T) :=
          isPreconnected_Icc.image γ hγ_cont.continuousOn
        have h0_in : (0 : ℂ) ∈ γ '' Set.Icc 0 T :=
          ⟨0, ⟨le_refl 0, hT_pos.le⟩, by simp [γ]⟩
        exact hconn.subset_connectedComponentIn h0_in hγ_sub
      have hzT_E0 : γ T ∈ E0 := hγ_E0 ⟨T, ⟨hT_pos.le, le_refl T⟩, rfl⟩
      have hdist_val : dist z₁ (γ T) = m + T := by
        rw [dist_eq_norm]
        have hsub : z₁ - γ T = ((1 + T / m : ℝ) : ℂ) * z₁ := by
          dsimp [γ]; push_cast; ring
        rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
        have : (1 + T / m) * m = m + T := by field_simp [hm_pos.ne']
        exact this
      have hlt_real : 2 - r ^ 2 < m + T := by
        have hdiff : m + T - (2 - r ^ 2) = (m - 1) * (m - (1 - r ^ 2)) / m := by
          dsimp [T]; field_simp [hm_pos.ne']; ring
        have hpos : 0 < (m - 1) * (m - (1 - r ^ 2)) / m := by
          have h1 : 0 < m - 1 := by linarith
          have h2 : 0 < m - (1 - r ^ 2) := by nlinarith
          exact div_pos (mul_pos h1 h2) hm_pos
        linarith
      have hdist : edist z₁ (γ T) ≤ Metric.ediam E0 := Metric.edist_le_ediam_of_mem hz₁_E0 hzT_E0
      rw [edist_dist, hdist_val] at hdist
      have hlt_enn : ENNReal.ofReal (2 - r ^ 2) < ENNReal.ofReal (m + T) :=
        (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hlt_real
      exact lt_of_lt_of_le hlt_enn hdist

/-! ### Theorem 7: `r_le_one` -/

theorem erdos_1048.variants.r_le_one (r : ℝ) (hr₀ : 0 < r) (hr₁ : r ≤ 1) (f : ℂ[X])
    (hmonic : f.Monic) (hdeg : f.degree ≥ 1) (hroots : ∀ z ∈ f.roots, ‖z‖ ≤ r) :
    ∃ z ∈ openLevelSet f, ENNReal.ofReal (2 - r) <
      Metric.ediam (connectedComponentIn (openLevelSet f) z) := by
  have hroots1 : ∀ w ∈ f.roots, ‖w‖ ≤ 1 := fun w hw => (hroots w hw).trans hr₁
  by_cases hfpow : f = (X : ℂ[X]) ^ f.natDegree
  · set n := f.natDegree
    have hn : 1 ≤ n := natDegree_pos_of_degree_ge_one hdeg
    have h0_open : (0 : ℂ) ∈ openLevelSet f := by
      show ‖f.eval 0‖ < 1
      rw [hfpow, eval_pow, eval_X, zero_pow (by omega), norm_zero]; norm_num
    refine ⟨0, h0_open, ?_⟩
    have hS : openLevelSet f = Metric.ball (0 : ℂ) 1 := by
      ext z
      rw [hfpow]
      simp only [openLevelSet, Set.mem_ofPred_eq, eval_pow, eval_X, norm_pow,
        Metric.mem_ball, dist_zero_right]
      constructor
      · intro h
        by_contra hge
        push Not at hge
        have : (1 : ℝ) ^ n ≤ ‖z‖ ^ n := pow_le_pow_left₀ zero_le_one hge _
        rw [one_pow] at this; linarith
      · intro h
        calc ‖z‖ ^ n < 1 ^ n := pow_lt_pow_left₀ h (norm_nonneg z) (by omega)
          _ = 1 := one_pow _
    rw [hS]
    have hU : connectedComponentIn (Metric.ball (0 : ℂ) 1) 0 = Metric.ball (0 : ℂ) 1 :=
      Set.Subset.antisymm (connectedComponentIn_subset _ _)
        ((convex_ball (0 : ℂ) 1).isPreconnected.subset_connectedComponentIn (by simp) Set.Subset.rfl)
    rw [hU]
    let t : ℝ := 1 - r / 4
    have ht_lt : t < 1 := by dsimp [t]; linarith
    have ht_pos : 0 < t := by dsimp [t]; linarith
    have h1 : (t : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht_pos]
      exact ht_lt
    have h2 : (-t : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos ht_pos]
      exact ht_lt
    have hdist := Metric.edist_le_ediam_of_mem h1 h2
    rw [edist_dist, dist_eq_norm] at hdist
    have hval : ‖(t : ℂ) - (-t : ℂ)‖ = 2 * t := by
      have : (t : ℂ) - (-t : ℂ) = ((2 * t : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    rw [hval] at hdist
    have hlt : 2 - r < 2 * t := by dsimp [t]; linarith
    exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hlt) hdist
  · rcases eq_or_lt_of_le hr₁ with rfl | hr_lt
    · -- Case r = 1: need diameter > 1
      by_cases hall1 : ∀ w ∈ f.roots, ‖w‖ = 1
      · have h0_level : (0 : ℂ) ∈ levelSet f := by
          show ‖f.eval 0‖ ≤ 1
          rw [monic_norm_eval_eq_prod_roots hmonic 0]
          have : (f.roots.map fun w => ‖(0 : ℂ) - w‖) = f.roots.map fun _ => (1 : ℝ) := by
            refine Multiset.map_congr rfl fun w hw => ?_
            rw [zero_sub, norm_neg, hall1 w hw]
          rw [this, Multiset.map_const', Multiset.prod_replicate, one_pow]
        obtain ⟨w, hw_r, h0_cl⟩ := exists_openComponent_closure_mem (degree_pos_of_ge_one hdeg) h0_level
        have hfw : f.eval w = 0 := (Polynomial.mem_roots hmonic.ne_zero).mp hw_r
        have hw_open : w ∈ openLevelSet f := by show ‖f.eval w‖ < 1; rw [hfw, norm_zero]; norm_num
        refine ⟨w, hw_open, ?_⟩
        set U := connectedComponentIn (openLevelSet f) w
        have hopenS : IsOpen (openLevelSet f) := isOpen_lt (Polynomial.continuous f).norm continuous_const
        have hopenU : IsOpen U := hopenS.connectedComponentIn
        obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hopenU w (mem_connectedComponentIn hw_open)
        let ζ : ℂ := ((1 + ε / 2 : ℝ) : ℂ) * w
        have hwn : ‖w‖ = 1 := hall1 w hw_r
        have hζ_U : ζ ∈ U := by
          apply hε_sub
          rw [Metric.mem_ball, dist_eq_norm]
          have : ζ - w = ((ε / 2 : ℝ) : ℂ) * w := by dsimp [ζ]; push_cast; ring
          rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), hwn, mul_one]
          linarith
        have hζ_norm : ‖ζ‖ = 1 + ε / 2 := by
          dsimp [ζ]
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), hwn, mul_one]
        obtain ⟨z', hz'_U, hz'_dist⟩ := Metric.mem_closure_iff.mp h0_cl (ε / 4) (by positivity)
        rw [dist_zero_left] at hz'_dist
        have hdist := Metric.edist_le_ediam_of_mem hζ_U hz'_U
        rw [edist_dist, dist_eq_norm] at hdist
        have htri : ‖ζ‖ - ‖z'‖ ≤ ‖ζ - z'‖ := norm_sub_norm_le ζ z'
        have hgt : (2 - 1 : ℝ) < ‖ζ - z'‖ := by linarith
        exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hgt) hdist
      · push Not at hall1
        obtain ⟨w₀, hw₀_r, hw₀_ne1⟩ := hall1
        have hw₀_lt : ‖w₀‖ < 1 := lt_of_le_of_ne (hroots1 w₀ hw₀_r) hw₀_ne1
        have h0_open : (0 : ℂ) ∈ openLevelSet f := by
          show ‖f.eval 0‖ < 1
          rw [monic_norm_eval_eq_prod_roots hmonic 0]
          obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hw₀_r
          rw [hs, Multiset.map_cons, Multiset.prod_cons, zero_sub, norm_neg]
          have hs_le : (s.map fun w => ‖(0 : ℂ) - w‖).prod ≤ 1 :=
            multiset_prod_sub_zero_norm_le_one fun w hw =>
              hroots1 w (by rw [hs]; exact Multiset.mem_cons_of_mem hw)
          have hs_nn : 0 ≤ (s.map fun w => ‖(0 : ℂ) - w‖).prod :=
            Multiset.prod_nonneg fun x hx => by obtain ⟨w, _, rfl⟩ := Multiset.mem_map.mp hx; exact norm_nonneg _
          nlinarith [norm_nonneg w₀]
        refine ⟨0, h0_open, ?_⟩
        set U := connectedComponentIn (openLevelSet f) 0
        have h0_U : (0 : ℂ) ∈ U := mem_connectedComponentIn h0_open
        by_cases h1U : ∃ w ∈ f.roots, w ∈ U ∧ ‖w‖ = 1
        · obtain ⟨w, _, hw_U, hwn⟩ := h1U
          have hopenS : IsOpen (openLevelSet f) := isOpen_lt (Polynomial.continuous f).norm continuous_const
          have hopenU : IsOpen U := hopenS.connectedComponentIn
          obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hopenU w hw_U
          let ζ : ℂ := ((1 + ε / 2 : ℝ) : ℂ) * w
          have hζ_U : ζ ∈ U := by
            apply hε_sub
            rw [Metric.mem_ball, dist_eq_norm]
            have : ζ - w = ((ε / 2 : ℝ) : ℂ) * w := by dsimp [ζ]; push_cast; ring
            rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), hwn, mul_one]
            linarith
          have hζ_norm : 1 < ‖ζ‖ := by
            dsimp [ζ]
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), hwn, mul_one]
            linarith
          have hdist := Metric.edist_le_ediam_of_mem hζ_U h0_U
          rw [edist_dist, dist_zero_right] at hdist
          exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)) hdist
        · push Not at h1U
          obtain ⟨ζ, hζ_U, hζ_gt⟩ := exists_norm_gt_one_in_openComponent_zero hmonic hdeg hroots1
            h0_open (fun w hw hwU => lt_of_le_of_ne (hroots1 w hw) (h1U w hw hwU)) hfpow
          have hdist := Metric.edist_le_ediam_of_mem hζ_U h0_U
          rw [edist_dist, dist_zero_right] at hdist
          exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)) hdist
    · -- Case 0 < r < 1
      have hball_sub : Metric.ball (0 : ℂ) (1 - r) ⊆ openLevelSet f := by
        intro z hz
        rw [Metric.mem_ball, dist_zero_right] at hz
        show ‖f.eval z‖ < 1
        rw [monic_norm_eval_eq_prod_roots hmonic z]
        have hcard : 0 < f.roots.card := by
          rw [monic_roots_card]; exact natDegree_pos_of_degree_ge_one hdeg
        have hlt_all : ∀ w ∈ f.roots, ‖z - w‖ < 1 := by
          intro w hw
          calc ‖z - w‖ ≤ ‖z‖ + ‖w‖ := norm_sub_le z w
            _ < (1 - r) + r := add_lt_add_of_lt_of_le hz (hroots w hw)
            _ = 1 := by ring
        obtain ⟨w₀, hw₀⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp hcard)
        obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hw₀
        rw [hs, Multiset.map_cons, Multiset.prod_cons]
        have hw₀_lt : ‖z - w₀‖ < 1 := hlt_all w₀ hw₀
        have hs_le : (s.map fun w => ‖z - w‖).prod ≤ 1 := by
          have hsr : ∀ w ∈ s, ‖z - w‖ ≤ 1 := fun w hw =>
            le_of_lt (hlt_all w (by rw [hs]; exact Multiset.mem_cons_of_mem hw))
          clear hs hw₀ hw₀_lt hlt_all
          induction s using Multiset.induction_on with
          | empty => simp
          | cons a t ih =>
            simp only [Multiset.map_cons, Multiset.prod_cons]
            calc ‖z - a‖ * (t.map fun w => ‖z - w‖).prod
                ≤ 1 * 1 := mul_le_mul (hsr a (Multiset.mem_cons_self a t))
                  (ih fun w hw => hsr w (Multiset.mem_cons_of_mem hw))
                  (Multiset.prod_nonneg fun x hx => by
                    obtain ⟨w, _, rfl⟩ := Multiset.mem_map.mp hx; exact norm_nonneg _)
                  zero_le_one
              _ = 1 := one_mul 1
        have hs_nn : 0 ≤ (s.map fun w => ‖z - w‖).prod :=
          Multiset.prod_nonneg fun x hx => by obtain ⟨w, _, rfl⟩ := Multiset.mem_map.mp hx; exact norm_nonneg _
        nlinarith [norm_nonneg (z - w₀)]
      have h0_open : (0 : ℂ) ∈ openLevelSet f :=
        hball_sub (Metric.mem_ball_self (by linarith))
      refine ⟨0, h0_open, ?_⟩
      set U := connectedComponentIn (openLevelSet f) 0
      have hball_U : Metric.ball (0 : ℂ) (1 - r) ⊆ U :=
        (convex_ball (0 : ℂ) (1 - r)).isPreconnected.subset_connectedComponentIn
          (Metric.mem_ball_self (by linarith)) hball_sub
      obtain ⟨ζ, hζ_U, hζ_gt⟩ := exists_norm_gt_one_in_openComponent_zero hmonic hdeg hroots1
        h0_open (fun w hw _ => lt_of_le_of_lt (hroots w hw) hr_lt) hfpow
      let ε : ℝ := min ((1 - r) / 2) ((‖ζ‖ - 1) / 2)
      have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
      have hζ_pos : 0 < ‖ζ‖ := by linarith
      let w : ℂ := ((-((1 - r) - ε) / ‖ζ‖ : ℝ) : ℂ) * ζ
      have hw_U : w ∈ U := by
        apply hball_U
        rw [Metric.mem_ball, dist_zero_right]
        dsimp [w]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hnum_pos : 0 < (1 - r) - ε := by
          have : ε ≤ (1 - r) / 2 := min_le_left _ _
          linarith
        rw [abs_of_neg (div_neg_of_neg_of_pos (by linarith) hζ_pos)]
        have : -(-((1 - r) - ε) / ‖ζ‖) * ‖ζ‖ = (1 - r) - ε := by
          field_simp [hζ_pos.ne']
        rw [this]
        linarith
      have hdist := Metric.edist_le_ediam_of_mem hζ_U hw_U
      rw [edist_dist, dist_eq_norm] at hdist
      have hval : ‖ζ - w‖ = ‖ζ‖ + ((1 - r) - ε) := by
        have hsub : ζ - w = ((1 + ((1 - r) - ε) / ‖ζ‖ : ℝ) : ℂ) * ζ := by
          dsimp [w]; push_cast; ring
        have hnum_pos : 0 < (1 - r) - ε := by
          have : ε ≤ (1 - r) / 2 := min_le_left _ _
          linarith
        rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
        field_simp [hζ_pos.ne']
      rw [hval] at hdist
      have hlt : 2 - r < ‖ζ‖ + ((1 - r) - ε) := by
        have : ε ≤ (‖ζ‖ - 1) / 2 := min_le_right _ _
        linarith
      exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hlt) hdist

/-! ### Part 3: AM–GM disk, Gauss–Lucas, and analytic continuation proof of `diam ≥ 2` -/

private lemma multiset_geom_mean_le_arith_mean {s : Multiset ℝ} (hs_ne : s ≠ 0)
    (hnn : ∀ x ∈ s, 0 ≤ x) :
    s.prod ≤ (s.sum / (s.card : ℝ)) ^ s.card := by
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr (Multiset.card_pos.mpr hs_ne)
  have hsum_nn : 0 ≤ s.sum := Multiset.sum_nonneg hnn
  set μ : ℝ := s.sum / (s.card : ℝ)
  have hμ_nn : 0 ≤ μ := div_nonneg hsum_nn hcard_pos.le
  rcases eq_or_lt_of_le hμ_nn with hμ0 | hμ_pos
  · have hsum0 : s.sum = 0 := by
      have : s.sum / (s.card : ℝ) = 0 := hμ0.symm
      exact (div_eq_zero_iff.mp this).resolve_right hcard_pos.ne'
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hs_ne
    have ha0 : a = 0 := by
      obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem ha
      rw [Multiset.sum_cons] at hsum0
      have ht_nn : 0 ≤ t.sum := Multiset.sum_nonneg fun x hx => hnn x (Multiset.mem_cons_of_mem hx)
      have ha_nn : 0 ≤ a := hnn a (Multiset.mem_cons_self a t)
      linarith
    have hprod0 : s.prod = 0 := Multiset.prod_eq_zero (ha0 ▸ ha)
    rw [hprod0]
    exact pow_nonneg hμ_nn _
  · have haux : ∀ t : Multiset ℝ, (∀ x ∈ t, 0 ≤ x) →
        (t.map fun x => x / μ).prod ≤ Real.exp ((t.map fun x => x / μ - 1).sum) := by
      intro t ht
      induction t using Multiset.induction_on with
      | empty => simp
      | cons a t ih =>
        simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, Real.exp_add]
        have ha : a / μ ≤ Real.exp (a / μ - 1) := by
          have := Real.add_one_le_exp (a / μ - 1)
          linarith
        have ha_nn : 0 ≤ a / μ := div_nonneg (ht a (Multiset.mem_cons_self a t)) hμ_pos.le
        have ht_nn : 0 ≤ (t.map fun x => x / μ).prod :=
          Multiset.prod_nonneg fun y hy => by
            obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
            exact div_nonneg (ht x (Multiset.mem_cons_of_mem hx)) hμ_pos.le
        exact mul_le_mul ha (ih fun x hx => ht x (Multiset.mem_cons_of_mem hx)) ht_nn
          (Real.exp_pos _).le
    have h1 := haux s hnn
    have hsum_sub : (s.map fun x => x / μ - 1).sum = 0 := by
      have hsub : ∀ t : Multiset ℝ, (t.map fun x => x / μ - 1).sum = t.sum / μ - (t.card : ℝ) := by
        intro t
        induction t using Multiset.induction_on with
        | empty => simp
        | cons a t ih =>
          simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
            Nat.cast_one, ih, add_div]
          ring
      rw [hsub s]
      have hsum_pos : 0 < s.sum := by
        have h : 0 < s.sum / (s.card : ℝ) := hμ_pos
        exact (div_pos_iff_of_pos_right hcard_pos).mp h
      dsimp [μ]
      field_simp [hsum_pos.ne', hcard_pos.ne']
      ring
    rw [hsum_sub, Real.exp_zero] at h1
    have hprod_div : ∀ (t : Multiset ℝ) (c : ℝ), c ≠ 0 →
        (t.map fun x => x / c).prod = t.prod / c ^ t.card := by
      intro t c hc
      induction t using Multiset.induction_on with
      | empty => simp
      | cons a t ih =>
        simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, ih, pow_succ]
        field_simp [hc]
    rw [hprod_div s μ hμ_pos.ne'] at h1
    exact (div_le_one (pow_pos hμ_pos _)).mp h1

private lemma multiset_sum_sq_norm_sub (s : Multiset ℂ) (z : ℂ) :
    (s.map fun w => ‖z - w‖ ^ 2).sum =
      (s.card : ℝ) * ‖z‖ ^ 2 - 2 * (z.re * s.sum.re + z.im * s.sum.im) +
        (s.map fun w => ‖w‖ ^ 2).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
      Nat.cast_one, Complex.add_re, Complex.add_im, ih]
    have hns : ∀ c : ℂ, ‖c‖ ^ 2 = Complex.normSq c := fun c => Complex.sq_norm c
    have hexp : ‖z - a‖ ^ 2 = ‖z‖ ^ 2 - 2 * (z.re * a.re + z.im * a.im) + ‖a‖ ^ 2 := by
      rw [hns, hns, hns]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
      ring
    linarith

private noncomputable def rootCentroid (f : ℂ[X]) : ℂ :=
  f.roots.sum / (f.natDegree : ℂ)

private noncomputable def rootMeanSq (f : ℂ[X]) : ℝ :=
  (f.roots.map fun w => ‖w‖ ^ 2).sum / (f.natDegree : ℝ)

private lemma norm_rootCentroid_le {r : ℝ} (_hr₀ : 0 ≤ r) {f : ℂ[X]} (hdeg : f.degree ≥ 1)
    (hroots : ∀ w ∈ f.roots, ‖w‖ ≤ r) :
    ‖rootCentroid f‖ ≤ r := by
  have hn : 1 ≤ f.natDegree := natDegree_pos_of_degree_ge_one hdeg
  have hnR : (0 : ℝ) < (f.natDegree : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [rootCentroid, norm_div, Complex.norm_natCast]
  have hsum : ‖f.roots.sum‖ ≤ (f.roots.card : ℝ) * r := by
    have haux : ∀ s : Multiset ℂ, (∀ w ∈ s, ‖w‖ ≤ r) → ‖s.sum‖ ≤ (s.card : ℝ) * r := by
      intro s hs
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a t ih =>
        simp only [Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
        calc ‖a + t.sum‖ ≤ ‖a‖ + ‖t.sum‖ := norm_add_le _ _
          _ ≤ r + (t.card : ℝ) * r := add_le_add (hs a (Multiset.mem_cons_self a t))
                (ih fun w hw => hs w (Multiset.mem_cons_of_mem hw))
          _ = ((t.card : ℝ) + 1) * r := by ring
    exact haux f.roots hroots
  rw [monic_roots_card] at hsum
  exact (div_le_iff₀ hnR).mpr (by linarith)

private lemma rootMeanSq_le {r : ℝ} (hr₀ : 0 ≤ r) {f : ℂ[X]} (hdeg : f.degree ≥ 1)
    (hroots : ∀ w ∈ f.roots, ‖w‖ ≤ r) :
    rootMeanSq f ≤ r ^ 2 := by
  have hn : 1 ≤ f.natDegree := natDegree_pos_of_degree_ge_one hdeg
  have hnR : (0 : ℝ) < (f.natDegree : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [rootMeanSq]
  have hsum : (f.roots.map fun w => ‖w‖ ^ 2).sum ≤ (f.roots.card : ℝ) * r ^ 2 := by
    have haux : ∀ s : Multiset ℂ, (∀ w ∈ s, ‖w‖ ≤ r) →
        (s.map fun w => ‖w‖ ^ 2).sum ≤ (s.card : ℝ) * r ^ 2 := by
      intro s hs
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a t ih =>
        simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
          Nat.cast_one]
        have ha : ‖a‖ ^ 2 ≤ r ^ 2 := by
          have := hs a (Multiset.mem_cons_self a t)
          nlinarith [norm_nonneg a]
        have ht := ih fun w hw => hs w (Multiset.mem_cons_of_mem hw)
        linarith
    exact haux f.roots hroots
  rw [monic_roots_card] at hsum
  exact (div_le_iff₀ hnR).mpr (by linarith)

private lemma closedBall_centroid_subset_levelSet {f : ℂ[X]} (hmonic : f.Monic)
    (hdeg : f.degree ≥ 1) (hσ : rootMeanSq f ≤ 1) :
    Metric.closedBall (rootCentroid f) (Real.sqrt (1 - rootMeanSq f + ‖rootCentroid f‖ ^ 2)) ⊆
      levelSet f := by
  have hn : 1 ≤ f.natDegree := natDegree_pos_of_degree_ge_one hdeg
  have hnR : (0 : ℝ) < (f.natDegree : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrad_nn : 0 ≤ 1 - rootMeanSq f + ‖rootCentroid f‖ ^ 2 := by nlinarith [sq_nonneg ‖rootCentroid f‖]
  intro z hz
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  show ‖f.eval z‖ ≤ 1
  have hsq_le : ‖z - rootCentroid f‖ ^ 2 ≤ 1 - rootMeanSq f + ‖rootCentroid f‖ ^ 2 := by
    have := mul_self_le_mul_self (norm_nonneg _) hz
    rw [← sq, Real.mul_self_sqrt hrad_nn] at this
    exact this
  have hmean_eq : (f.roots.map fun w => ‖z - w‖ ^ 2).sum / (f.natDegree : ℝ) =
      ‖z - rootCentroid f‖ ^ 2 + rootMeanSq f - ‖rootCentroid f‖ ^ 2 := by
    rw [multiset_sum_sq_norm_sub f.roots z, monic_roots_card]
    have hsum_eq : f.roots.sum = (f.natDegree : ℂ) * rootCentroid f := by
      rw [rootCentroid, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]
    have hre : f.roots.sum.re = (f.natDegree : ℝ) * (rootCentroid f).re := by
      rw [hsum_eq, Complex.mul_re, Complex.natCast_re, Complex.natCast_im]; ring
    have him : f.roots.sum.im = (f.natDegree : ℝ) * (rootCentroid f).im := by
      rw [hsum_eq, Complex.mul_im, Complex.natCast_re, Complex.natCast_im]; ring
    have hns : ∀ c : ℂ, ‖c‖ ^ 2 = Complex.normSq c := fun c => Complex.sq_norm c
    have hexp : ‖z - rootCentroid f‖ ^ 2 =
        ‖z‖ ^ 2 - 2 * (z.re * (rootCentroid f).re + z.im * (rootCentroid f).im) +
          ‖rootCentroid f‖ ^ 2 := by
      rw [hns, hns, hns]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
      ring
    rw [hre, him, hexp, rootMeanSq]
    field_simp [hnR.ne']
    ring
  have hmean_le : (f.roots.map fun w => ‖z - w‖ ^ 2).sum / (f.natDegree : ℝ) ≤ 1 := by
    rw [hmean_eq]; linarith
  let s : Multiset ℝ := f.roots.map fun w => ‖z - w‖ ^ 2
  have hs_ne : s ≠ 0 := by
    rw [← Multiset.card_pos, Multiset.card_map, monic_roots_card]; omega
  have hs_card : s.card = f.natDegree := by rw [Multiset.card_map, monic_roots_card]
  have hs_nn : ∀ x ∈ s, 0 ≤ x := by
    intro x hx; obtain ⟨w, _, rfl⟩ := Multiset.mem_map.mp hx; exact sq_nonneg _
  have hamgm := multiset_geom_mean_le_arith_mean hs_ne hs_nn
  rw [hs_card] at hamgm
  have hs_prod : s.prod = ‖f.eval z‖ ^ 2 := by
    rw [monic_norm_eval_eq_prod_roots hmonic z]
    dsimp [s]
    clear hamgm hmean_le hmean_eq hsq_le hz hrad_nn hs_ne hs_card hs_nn
    induction f.roots using Multiset.induction_on with
    | empty => simp
    | cons a t ih => simp only [Multiset.map_cons, Multiset.prod_cons, mul_pow, ih]
  rw [hs_prod] at hamgm
  have hpow_le : (s.sum / (f.natDegree : ℝ)) ^ f.natDegree ≤ 1 := by
    have hnn' : 0 ≤ s.sum / (f.natDegree : ℝ) :=
      div_nonneg (Multiset.sum_nonneg hs_nn) hnR.le
    calc (s.sum / (f.natDegree : ℝ)) ^ f.natDegree
        ≤ 1 ^ f.natDegree := pow_le_pow_left₀ hnn' hmean_le _
      _ = 1 := one_pow _
  have hnorm_sq : ‖f.eval z‖ ^ 2 ≤ 1 := le_trans hamgm hpow_le
  nlinarith [norm_nonneg (f.eval z)]

private lemma logDeriv_prod_multiset_eval (s : Multiset ℂ) (z : ℂ) (hz : ∀ w ∈ s, z ≠ w) :
    ((s.map fun w => (X : ℂ[X]) - C w).prod.derivative.eval z) /
      ((s.map fun w => (X : ℂ[X]) - C w).prod.eval z) =
      (s.map fun w => (z - w)⁻¹).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have hza : z - a ≠ 0 := sub_ne_zero.mpr (hz a (Multiset.mem_cons_self a t))
    have ht : ∀ w ∈ t, z ≠ w := fun w hw => hz w (Multiset.mem_cons_of_mem hw)
    have hqt : (t.map fun w => (X : ℂ[X]) - C w).prod.eval z ≠ 0 := by
      rw [Polynomial.eval_multiset_prod, Multiset.map_map]
      intro h0
      rw [Multiset.prod_eq_zero_iff] at h0
      obtain ⟨w, hw, hzw⟩ := Multiset.mem_map.mp h0
      simp only [Function.comp_apply, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hzw
      exact ht w hw (sub_eq_zero.mp hzw)
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons,
      Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [← ih ht]
    field_simp [hza, hqt]

private lemma gauss_lucas_closedBall {f : ℂ[X]} (hmonic : f.Monic) (hdeg : f.degree ≥ 1)
    {c : ℂ} {R : ℝ} (_hR : 0 ≤ R) (hroots_ball : ∀ w ∈ f.roots, w ∈ Metric.closedBall c R)
    {z : ℂ} (hcrit : f.derivative.eval z = 0) :
    z ∈ Metric.closedBall c R := by
  by_cases hfz : f.eval z = 0
  · exact hroots_ball z ((Polynomial.mem_roots hmonic.ne_zero).mpr hfz)
  · have hzne : ∀ w ∈ f.roots, z ≠ w := by
      intro w hw heq
      rw [heq] at hfz
      exact hfz ((Polynomial.mem_roots hmonic.ne_zero).mp hw)
    have hlog := logDeriv_prod_multiset_eval f.roots z hzne
    rw [← monic_eq_prod_roots hmonic, hcrit, zero_div] at hlog
    have hinv_eq : ∀ w ∈ f.roots,
        (z - w)⁻¹ = starRingEnd ℂ (z - w) / ((‖z - w‖ ^ 2 : ℝ) : ℂ) := by
      intro w hw
      have hne : z - w ≠ 0 := sub_ne_zero.mpr (hzne w hw)
      have hmul : (z - w) * starRingEnd ℂ (z - w) = ((‖z - w‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.sq_norm]
      have hden : ((‖z - w‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne))
      rw [eq_div_iff hden, inv_mul_eq_iff_eq_mul₀ hne]
      exact hmul.symm
    have hsum0 : (f.roots.map fun w =>
        (((‖z - w‖ ^ 2)⁻¹ : ℝ) : ℂ) * (z - w)).sum = 0 := by
      have h0 := congrArg (starRingEnd ℂ) hlog.symm
      rw [map_zero, map_multiset_sum, Multiset.map_map] at h0
      convert h0 using 2
      refine Multiset.map_congr rfl fun w hw => ?_
      simp only [Function.comp_apply]
      rw [hinv_eq w hw, map_div₀, Complex.conj_ofReal, Complex.conj_conj, div_eq_inv_mul]
      push_cast
      rfl
    let W : ℝ := (f.roots.map fun w => (‖z - w‖ ^ 2)⁻¹).sum
    have hW_pos : 0 < W := by
      have hcard : 0 < f.roots.card := by
        rw [monic_roots_card]; exact natDegree_pos_of_degree_ge_one hdeg
      obtain ⟨w₀, hw₀⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp hcard)
      obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hw₀
      dsimp [W]
      rw [ht, Multiset.map_cons, Multiset.sum_cons]
      have hw0_pos : 0 < (‖z - w₀‖ ^ 2)⁻¹ :=
        inv_pos.mpr (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hzne w₀ hw₀))) 2)
      have ht_nn : 0 ≤ (t.map fun w => (‖z - w‖ ^ 2)⁻¹).sum :=
        Multiset.sum_nonneg fun x hx => by
          obtain ⟨w, _, rfl⟩ := Multiset.mem_map.mp hx; exact inv_nonneg.mpr (sq_nonneg _)
      linarith
    have hsplit : (f.roots.map fun w => (((‖z - w‖ ^ 2)⁻¹ : ℝ) : ℂ) * (z - w)).sum =
        (W : ℂ) * (z - c) - (f.roots.map fun w => (((‖z - w‖ ^ 2)⁻¹ : ℝ) : ℂ) * (w - c)).sum := by
      dsimp [W]
      clear hsum0 hW_pos hlog hinv_eq hzne hfz hroots_ball hdeg hmonic
      induction f.roots using Multiset.induction_on with
      | empty => simp
      | cons a t ih =>
        simp only [Multiset.map_cons, Multiset.sum_cons, Complex.ofReal_add, ih]
        ring
    have heq_sub : (W : ℂ) * (z - c) =
        (f.roots.map fun w => (((‖z - w‖ ^ 2)⁻¹ : ℝ) : ℂ) * (w - c)).sum :=
      sub_eq_zero.mp (hsplit.symm.trans hsum0)
    have hnorm_le : W * ‖z - c‖ ≤ W * R := by
      have h1 : W * ‖z - c‖ = ‖(W : ℂ) * (z - c)‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hW_pos]
      rw [h1, heq_sub]
      have haux : ∀ s : Multiset ℂ, (∀ w ∈ s, ‖w - c‖ ≤ R) →
          ‖(s.map fun w => (((‖z - w‖ ^ 2)⁻¹ : ℝ) : ℂ) * (w - c)).sum‖ ≤
            (s.map fun w => (‖z - w‖ ^ 2)⁻¹).sum * R := by
        intro s hs
        induction s using Multiset.induction_on with
        | empty => simp
        | cons a t ih =>
          simp only [Multiset.map_cons, Multiset.sum_cons, add_mul]
          have ha_nn : 0 ≤ (‖z - a‖ ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
          have ha_le : ‖((((‖z - a‖ ^ 2)⁻¹ : ℝ) : ℂ)) * (a - c)‖ ≤ (‖z - a‖ ^ 2)⁻¹ * R := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha_nn]
            exact mul_le_mul_of_nonneg_left (hs a (Multiset.mem_cons_self a t)) ha_nn
          calc ‖(((‖z - a‖ ^ 2)⁻¹ : ℝ) : ℂ) * (a - c) +
                (t.map fun w => (((‖z - w‖ ^ 2)⁻¹ : ℝ) : ℂ) * (w - c)).sum‖
              ≤ ‖(((‖z - a‖ ^ 2)⁻¹ : ℝ) : ℂ) * (a - c)‖ +
                  ‖(t.map fun w => (((‖z - w‖ ^ 2)⁻¹ : ℝ) : ℂ) * (w - c)).sum‖ := norm_add_le _ _
            _ ≤ (‖z - a‖ ^ 2)⁻¹ * R + (t.map fun w => (‖z - w‖ ^ 2)⁻¹).sum * R :=
                add_le_add ha_le (ih fun w hw => hs w (Multiset.mem_cons_of_mem hw))
      exact haux f.roots fun w hw => by
        have := hroots_ball w hw; rwa [Metric.mem_closedBall, dist_eq_norm] at this
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact le_of_mul_le_mul_left hnorm_le hW_pos

/-! #### Analytic continuation of `g(u) = u · f⁻¹(1 / u^n)` on the open unit disk -/

private noncomputable def Qpoly (f : ℂ[X]) (u g : ℂ) : ℂ :=
  (∑ k ∈ Finset.range (f.natDegree + 1), f.coeff k * u ^ (f.natDegree - k) * g ^ k) - 1

private noncomputable def Qpoly_u (f : ℂ[X]) (u g : ℂ) : ℂ :=
  ∑ k ∈ Finset.range f.natDegree,
    ((f.natDegree - k : ℕ) : ℂ) * f.coeff k * u ^ (f.natDegree - k - 1) * g ^ k

private noncomputable def Qpoly_g (f : ℂ[X]) (u g : ℂ) : ℂ :=
  ∑ k ∈ Finset.range f.natDegree,
    ((k + 1 : ℕ) : ℂ) * f.coeff (k + 1) * u ^ (f.natDegree - 1 - k) * g ^ k

private lemma Qpoly_eq_eval {f : ℂ[X]} {u g : ℂ} (hu : u ≠ 0) :
    Qpoly f u g = u ^ f.natDegree * f.eval (g / u) - 1 := by
  rw [Qpoly, Polynomial.eval_eq_sum_range, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_le : k ≤ f.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [div_pow]
  have hpow : u ^ f.natDegree = u ^ (f.natDegree - k) * u ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hk_le]
  rw [hpow]
  field_simp [pow_ne_zero k hu]

private lemma Qpoly_zero_left {f : ℂ[X]} (hmonic : f.Monic) (g : ℂ) :
    Qpoly f 0 g = g ^ f.natDegree - 1 := by
  rw [Qpoly, Finset.sum_range_succ, Nat.sub_self, pow_zero, hmonic.coeff_natDegree, one_mul,
    one_mul]
  have h0 : ∑ k ∈ Finset.range f.natDegree, f.coeff k * (0 : ℂ) ^ (f.natDegree - k) * g ^ k = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have hlt : k < f.natDegree := Finset.mem_range.mp hk
    rw [zero_pow (by omega), mul_zero, zero_mul]
  rw [h0, zero_add]

private lemma Qpoly_g_eq_deriv_eval {f : ℂ[X]} {u g : ℂ} (hu : u ≠ 0) (hn : 1 ≤ f.natDegree) :
    Qpoly_g f u g = u ^ (f.natDegree - 1) * f.derivative.eval (g / u) := by
  rw [Qpoly_g]
  have hderiv_eval : f.derivative.eval (g / u) =
      ∑ k ∈ Finset.range f.natDegree, f.coeff (k + 1) * ((k + 1 : ℕ) : ℂ) * (g / u) ^ k := by
    rw [Polynomial.eval_eq_sum_range' (n := f.natDegree) (by
      calc f.derivative.natDegree ≤ f.natDegree - 1 := Polynomial.natDegree_derivative_le f
        _ < f.natDegree := by omega)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.coeff_derivative]
    push_cast
    rfl
  rw [hderiv_eval, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_lt : k < f.natDegree := Finset.mem_range.mp hk
  rw [div_pow]
  have hpow : u ^ (f.natDegree - 1) = u ^ (f.natDegree - 1 - k) * u ^ k := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  rw [hpow]
  field_simp [pow_ne_zero k hu]

private lemma Qpoly_g_zero_left {f : ℂ[X]} (hmonic : f.Monic) (hn : 1 ≤ f.natDegree) (g : ℂ) :
    Qpoly_g f 0 g = (f.natDegree : ℂ) * g ^ (f.natDegree - 1) := by
  rw [Qpoly_g]
  have hsplit : f.natDegree = (f.natDegree - 1) + 1 := by omega
  conv_lhs => rw [hsplit]
  rw [Finset.sum_range_succ]
  simp only [Nat.add_sub_cancel]
  have h0 : ∑ k ∈ Finset.range (f.natDegree - 1),
      ((k + 1 : ℕ) : ℂ) * f.coeff (k + 1) * (0 : ℂ) ^ (f.natDegree - 1 - k) * g ^ k = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have hlt : k < f.natDegree - 1 := Finset.mem_range.mp hk
    rw [zero_pow (by omega), mul_zero, zero_mul]
  rw [h0, zero_add, Nat.sub_self, pow_zero, mul_one, ← hsplit, hmonic.coeff_natDegree, mul_one]

private lemma Qpoly_g_ne_zero_of_root {f : ℂ[X]} (hmonic : f.Monic) (hn : 1 ≤ f.natDegree)
    (hcrit : ∀ c : ℂ, f.derivative.eval c = 0 → ‖f.eval c‖ ≤ 1)
    {u g : ℂ} (hu_lt : ‖u‖ < 1) (hQ : Qpoly f u g = 0) :
    Qpoly_g f u g ≠ 0 := by
  by_cases hu0 : u = 0
  · subst hu0
    rw [Qpoly_zero_left hmonic] at hQ
    have hgn : g ^ f.natDegree = 1 := sub_eq_zero.mp hQ
    have hg_ne : g ≠ 0 := by
      intro h0; rw [h0, zero_pow (by omega)] at hgn; exact zero_ne_one hgn
    rw [Qpoly_g_zero_left hmonic hn]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ hg_ne)
  · rw [Qpoly_eq_eval hu0] at hQ
    have hfeval : f.eval (g / u) = (u ^ f.natDegree)⁻¹ := by
      have h1 : u ^ f.natDegree * f.eval (g / u) = 1 := sub_eq_zero.mp hQ
      exact eq_inv_of_mul_eq_one_right h1
    have hnorm_gt : 1 < ‖f.eval (g / u)‖ := by
      rw [hfeval, norm_inv, norm_pow]
      have hun_lt : ‖u‖ ^ f.natDegree < 1 := by
        calc ‖u‖ ^ f.natDegree < 1 ^ f.natDegree := pow_lt_pow_left₀ hu_lt (norm_nonneg u) (by omega)
          _ = 1 := one_pow _
      exact one_lt_inv₀ (pow_pos (norm_pos_iff.mpr hu0) _) |>.mpr hun_lt
    have hderiv_ne : f.derivative.eval (g / u) ≠ 0 := fun h0 =>
      not_lt_of_ge (hcrit (g / u) h0) hnorm_gt
    rw [Qpoly_g_eq_deriv_eval hu0 hn]
    exact mul_ne_zero (pow_ne_zero _ hu0) hderiv_ne

private lemma continuous_Qpoly (f : ℂ[X]) : Continuous (fun p : ℂ × ℂ => Qpoly f p.1 p.2) := by
  unfold Qpoly
  refine Continuous.sub ?_ continuous_const
  exact continuous_finsetSum _ fun k _ =>
    (continuous_const.mul (continuous_fst.pow _)).mul (continuous_snd.pow _)

private lemma continuous_Qpoly_g (f : ℂ[X]) : Continuous (fun p : ℂ × ℂ => Qpoly_g f p.1 p.2) := by
  unfold Qpoly_g
  exact continuous_finsetSum _ fun k _ =>
    ((continuous_const.mul continuous_const).mul (continuous_fst.pow _)).mul (continuous_snd.pow _)

private lemma hasStrictFDerivAt_Qpoly (f : ℂ[X]) (p : ℂ × ℂ) :
    HasStrictFDerivAt (fun q : ℂ × ℂ => Qpoly f q.1 q.2)
      ((Qpoly_u f p.1 p.2 • ContinuousLinearMap.fst ℂ ℂ ℂ) +
        (Qpoly_g f p.1 p.2 • ContinuousLinearMap.snd ℂ ℂ ℂ)) p := by
  have hterm : ∀ k ∈ Finset.range (f.natDegree + 1),
      HasStrictFDerivAt (fun q : ℂ × ℂ => f.coeff k * q.1 ^ (f.natDegree - k) * q.2 ^ k)
        ((((f.natDegree - k : ℕ) : ℂ) * f.coeff k * p.1 ^ (f.natDegree - k - 1) * p.2 ^ k) •
            ContinuousLinearMap.fst ℂ ℂ ℂ +
          (((k : ℕ) : ℂ) * f.coeff k * p.1 ^ (f.natDegree - k) * p.2 ^ (k - 1)) •
            ContinuousLinearMap.snd ℂ ℂ ℂ) p := by
    intro k _
    have h1 : HasStrictFDerivAt (fun q : ℂ × ℂ => q.1 ^ (f.natDegree - k))
        ((((f.natDegree - k : ℕ) : ℂ) * p.1 ^ (f.natDegree - k - 1)) •
          ContinuousLinearMap.fst ℂ ℂ ℂ) p := by
      have hp := (hasStrictDerivAt_pow (f.natDegree - k) p.1).hasStrictFDerivAt.comp p
        (hasStrictFDerivAt_fst (𝕜 := ℂ) (E := ℂ) (F := ℂ))
      convert hp using 1
      exact ContinuousLinearMap.ext fun ⟨du, dg⟩ => by simp [smul_eq_mul, mul_comm]
    have h2 : HasStrictFDerivAt (fun q : ℂ × ℂ => q.2 ^ k)
        ((((k : ℕ) : ℂ) * p.2 ^ (k - 1)) • ContinuousLinearMap.snd ℂ ℂ ℂ) p := by
      have hp := (hasStrictDerivAt_pow k p.2).hasStrictFDerivAt.comp p
        (hasStrictFDerivAt_snd (𝕜 := ℂ) (E := ℂ) (F := ℂ))
      convert hp using 1
      exact ContinuousLinearMap.ext fun ⟨du, dg⟩ => by simp [smul_eq_mul, mul_comm]
    have h1' : HasStrictFDerivAt (fun q : ℂ × ℂ => f.coeff k * q.1 ^ (f.natDegree - k))
        (f.coeff k • ((((f.natDegree - k : ℕ) : ℂ) * p.1 ^ (f.natDegree - k - 1)) •
          ContinuousLinearMap.fst ℂ ℂ ℂ)) p :=
      h1.const_mul (f.coeff k)
    have hmul := h1'.mul h2
    convert hmul using 1
    exact ContinuousLinearMap.ext fun ⟨du, dg⟩ => by
      simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', add_apply, smul_apply,
        smul_eq_mul]
      ring
  have hsum : HasStrictFDerivAt
      (fun q : ℂ × ℂ => ∑ k ∈ Finset.range (f.natDegree + 1),
        f.coeff k * q.1 ^ (f.natDegree - k) * q.2 ^ k)
      ((Qpoly_u f p.1 p.2 • ContinuousLinearMap.fst ℂ ℂ ℂ) +
        (Qpoly_g f p.1 p.2 • ContinuousLinearMap.snd ℂ ℂ ℂ)) p := by
    have htot := HasStrictFDerivAt.fun_sum hterm
    convert htot using 1
    refine ContinuousLinearMap.ext fun ⟨du, dg⟩ => ?_
    simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, Finset.sum_add_distrib, ← Finset.sum_mul]
    congr 1
    · congr 1
      rw [Qpoly_u, Finset.sum_range_succ, Nat.sub_self, Nat.cast_zero, zero_mul, zero_mul,
        zero_mul, add_zero]
    · congr 1
      rw [Qpoly_g, Finset.sum_range_succ', Nat.cast_zero, zero_mul, zero_mul, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Nat.add_sub_cancel, Nat.sub_sub, add_comm 1 k]
  have hsub := hsum.sub (hasStrictFDerivAt_const (1 : ℂ) p)
  rw [sub_zero] at hsub
  exact hsub

private noncomputable def shearEquiv (a b : ℂ) (hb : b ≠ 0) : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) :=
  { toFun := fun v => (v.1, a * v.1 + b * v.2)
    invFun := fun v => (v.1, (v.2 - a * v.1) / b)
    map_add' := fun x y => by
      ext
      · simp
      · simp; ring
    map_smul' := fun c x => by
      ext
      · simp [smul_eq_mul]
      · simp [smul_eq_mul]; ring
    left_inv := fun ⟨x, y⟩ => by
      ext
      · rfl
      · dsimp; field_simp [hb]; ring
    right_inv := fun ⟨x, y⟩ => by
      ext
      · rfl
      · dsimp; field_simp [hb]; ring
    continuous_toFun := continuous_fst.prodMk
      ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))
    continuous_invFun := continuous_fst.prodMk
      (((continuous_snd.sub (continuous_const.mul continuous_fst)).div_const b)) }

private lemma local_holomorphic_root {f : ℂ[X]} {u₀ g₀ : ℂ}
    (hQ : Qpoly f u₀ g₀ = 0) (hQg : Qpoly_g f u₀ g₀ ≠ 0) :
    ∃ (δ η : ℝ) (h : ℂ → ℂ),
      0 < δ ∧ 0 < η ∧
      h u₀ = g₀ ∧
      DifferentiableOn ℂ h (Metric.ball u₀ δ) ∧
      (∀ u ∈ Metric.ball u₀ δ, Qpoly f u (h u) = 0) ∧
      (∀ u ∈ Metric.ball u₀ δ, ∀ g ∈ Metric.ball g₀ η, Qpoly f u g = 0 → g = h u) := by
  let Φ : ℂ × ℂ → ℂ × ℂ := fun q => (q.1, Qpoly f q.1 q.2)
  let e : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) := shearEquiv (Qpoly_u f u₀ g₀) (Qpoly_g f u₀ g₀) hQg
  have hΦ : HasStrictFDerivAt Φ (e : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (u₀, g₀) := by
    have h1 := hasStrictFDerivAt_fst (𝕜 := ℂ) (E := ℂ) (F := ℂ) (p := (u₀, g₀))
    have h2 := hasStrictFDerivAt_Qpoly f (u₀, g₀)
    have hpair := h1.prodMk h2
    convert hpair using 1
    exact ContinuousLinearMap.ext fun ⟨du, dg⟩ => by
      ext <;> simp [e, shearEquiv, smul_eq_mul]
  let H := hΦ.toOpenPartialHomeomorph Φ
  have hmem_src : (u₀, g₀) ∈ H.source := hΦ.mem_toOpenPartialHomeomorph_source
  have hH_val : H (u₀, g₀) = (u₀, 0) := by
    show Φ (u₀, g₀) = (u₀, 0)
    simp [Φ, hQ]
  have hmem_tgt : (u₀, (0 : ℂ)) ∈ H.target := hH_val ▸ H.map_source hmem_src
  have hsymm_val : H.symm (u₀, 0) = (u₀, g₀) := by
    rw [← hH_val, H.left_inv hmem_src]
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp H.open_source (u₀, g₀) hmem_src
  obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.isOpen_iff.mp H.open_target (u₀, (0 : ℂ)) hmem_tgt
  let h : ℂ → ℂ := fun u => (H.symm (u, 0)).2
  have hh_u0 : h u₀ = g₀ := by simp [h, hsymm_val]
  have hh_cont : ContinuousOn h (Metric.ball u₀ r₂) := by
    have hmap : ContinuousOn (fun u : ℂ => H.symm (u, (0 : ℂ))) (Metric.ball u₀ r₂) :=
      H.continuousOn_symm.comp (continuous_id.prodMk continuous_const).continuousOn
        fun u hu => hr₂_sub (by simpa [Prod.dist_eq, max_eq_left (dist_nonneg)] using hu)
    exact continuous_snd.continuousOn.comp hmap (fun _ _ => Set.mem_univ _)
  have hQg_cont_at : ContinuousAt (fun u => Qpoly_g f u (h u)) u₀ := by
    have h1 : ContinuousAt (fun u => (u, h u)) u₀ :=
      continuousAt_id.prodMk (hh_cont.continuousAt (Metric.ball_mem_nhds u₀ hr₂_pos))
    exact (continuous_Qpoly_g f).continuousAt.comp h1
  have hQg_ev : ∀ᶠ u in nhds u₀, Qpoly_g f u (h u) ≠ 0 :=
    hQg_cont_at.eventually_ne (by rw [hh_u0]; exact hQg)
  obtain ⟨r₃, hr₃_pos, hr₃_ne⟩ := Metric.eventually_nhds_iff.mp hQg_ev
  let δ : ℝ := min r₁ (min r₂ r₃)
  have hδ_pos : 0 < δ := lt_min hr₁_pos (lt_min hr₂_pos hr₃_pos)
  have hδ_le1 : δ ≤ r₁ := min_le_left _ _
  have hδ_le2 : δ ≤ r₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_le3 : δ ≤ r₃ := (min_le_right _ _).trans (min_le_right _ _)
  have hsymm_eq : ∀ u ∈ Metric.ball u₀ δ, H.symm (u, 0) = (u, h u) ∧ Qpoly f u (h u) = 0 := by
    intro u hu
    have hu_tgt : (u, (0 : ℂ)) ∈ H.target :=
      hr₂_sub (by
        rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
        exact (Metric.mem_ball.mp hu).trans_le hδ_le2)
    have hright : H (H.symm (u, 0)) = (u, 0) := H.right_inv hu_tgt
    have hΦeq : ((H.symm (u, 0)).1, Qpoly f (H.symm (u, 0)).1 (H.symm (u, 0)).2) = (u, 0) := hright
    have hfst : (H.symm (u, 0)).1 = u := congrArg Prod.fst hΦeq
    have hsnd : Qpoly f (H.symm (u, 0)).1 (H.symm (u, 0)).2 = 0 := congrArg Prod.snd hΦeq
    rw [hfst] at hsnd
    exact ⟨Prod.ext hfst rfl, hsnd⟩
  have hdiff : DifferentiableOn ℂ h (Metric.ball u₀ δ) := by
    intro u hu
    have hu_tgt : (u, (0 : ℂ)) ∈ H.target :=
      hr₂_sub (by
        rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
        exact (Metric.mem_ball.mp hu).trans_le hδ_le2)
    have hQgu : Qpoly_g f u (h u) ≠ 0 := hr₃_ne ((Metric.mem_ball.mp hu).trans_le hδ_le3)
    let eu : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) := shearEquiv (Qpoly_u f u (h u)) (Qpoly_g f u (h u)) hQgu
    have hΦu : HasStrictFDerivAt Φ (eu : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (u, h u) := by
      have h1 := hasStrictFDerivAt_fst (𝕜 := ℂ) (E := ℂ) (F := ℂ) (p := (u, h u))
      have h2 := hasStrictFDerivAt_Qpoly f (u, h u)
      have hpair := h1.prodMk h2
      convert hpair using 1
      exact ContinuousLinearMap.ext fun ⟨du, dg⟩ => by
        ext <;> simp [eu, shearEquiv, smul_eq_mul]
    have hleft_inv : ∀ᶠ y in nhds (u, (0 : ℂ)), Φ (H.symm y) = y :=
      Filter.eventually_of_mem (H.open_target.mem_nhds hu_tgt) fun y hy => H.right_inv hy
    have hcont_symm : ContinuousAt H.symm (u, (0 : ℂ)) :=
      H.continuousOn_symm.continuousAt (H.open_target.mem_nhds hu_tgt)
    have hderiv_symm : HasFDerivAt H.symm (eu.symm : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (u, (0 : ℂ)) := by
      have h' := hΦu.hasFDerivAt
      rw [← (hsymm_eq u hu).1] at h'
      exact h'.of_local_left_inverse hcont_symm hleft_inv
    have hcomp : DifferentiableAt ℂ (fun w : ℂ => (H.symm (w, (0 : ℂ))).2) u := by
      have h1 : DifferentiableAt ℂ (fun w : ℂ => (w, (0 : ℂ))) u :=
        differentiableAt_id.prodMk (differentiableAt_const (0 : ℂ))
      have h2 : DifferentiableAt ℂ (fun w : ℂ => H.symm (w, (0 : ℂ))) u :=
        hderiv_symm.differentiableAt.comp u h1
      exact differentiableAt_snd.comp u h2
    exact hcomp.differentiableWithinAt
  refine ⟨δ, r₁, h, hδ_pos, hr₁_pos, hh_u0, hdiff, fun u hu => (hsymm_eq u hu).2, ?_⟩
  intro u hu g hg hQug
  have h1 : (u, g) ∈ H.source :=
    hr₁_sub (by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨(Metric.mem_ball.mp hu).trans_le hδ_le1, Metric.mem_ball.mp hg⟩)
  have h2 : H (u, g) = (u, 0) := by show Φ (u, g) = (u, 0); simp [Φ, hQug]
  have h3 : (u, g) = H.symm (u, 0) := by rw [← h2, H.left_inv h1]
  exact congrArg Prod.snd h3

private lemma root_eqOn_of_connected {f : ℂ[X]} (hmonic : f.Monic) (hn : 1 ≤ f.natDegree)
    (hcrit : ∀ c : ℂ, f.derivative.eval c = 0 → ‖f.eval c‖ ≤ 1)
    {W : Set ℂ} (hW_open : IsOpen W) (hW_conn : IsPreconnected W)
    (hW_ball : W ⊆ Metric.ball (0 : ℂ) 1)
    {g₁ g₂ : ℂ → ℂ} (hg₁ : ContinuousOn g₁ W) (hg₂ : ContinuousOn g₂ W)
    (hQ₁ : ∀ u ∈ W, Qpoly f u (g₁ u) = 0) (hQ₂ : ∀ u ∈ W, Qpoly f u (g₂ u) = 0)
    {u₀ : ℂ} (hu₀ : u₀ ∈ W) (heq₀ : g₁ u₀ = g₂ u₀) :
    Set.EqOn g₁ g₂ W := by
  let U₁ : Set ℂ := {u ∈ W | g₁ u = g₂ u}
  let U₂ : Set ℂ := {u ∈ W | g₁ u ≠ g₂ u}
  have hU₁_open : IsOpen U₁ := by
    rw [Metric.isOpen_iff]
    intro u ⟨huW, hueq⟩
    have hu_lt : ‖u‖ < 1 := by simpa using hW_ball huW
    have hQg : Qpoly_g f u (g₁ u) ≠ 0 :=
      Qpoly_g_ne_zero_of_root hmonic hn hcrit hu_lt (hQ₁ u huW)
    obtain ⟨δ, η, h, hδ, hη, _, _, _, huniq⟩ := local_holomorphic_root (hQ₁ u huW) hQg
    obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.isOpen_iff.mp hW_open u huW
    have hcont1 : ContinuousAt g₁ u := hg₁.continuousAt (hW_open.mem_nhds huW)
    have hcont2 : ContinuousAt g₂ u := hg₂.continuousAt (hW_open.mem_nhds huW)
    obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.continuousAt_iff.mp hcont1 η hη
    obtain ⟨r₂, hr₂, hr₂_sub⟩ := Metric.continuousAt_iff.mp hcont2 η hη
    refine ⟨min (min r₀ δ) (min r₁ r₂), lt_min (lt_min hr₀ hδ) (lt_min hr₁ hr₂), fun v hv => ?_⟩
    have hvW : v ∈ W := hr₀_sub (Metric.mem_ball.mpr ((Metric.mem_ball.mp hv).trans_le
      ((min_le_left _ _).trans (min_le_left _ _))))
    have hvδ : v ∈ Metric.ball u δ := Metric.mem_ball.mpr ((Metric.mem_ball.mp hv).trans_le
      ((min_le_left _ _).trans (min_le_right _ _)))
    have hv1 : g₁ v ∈ Metric.ball (g₁ u) η := Metric.mem_ball.mpr (hr₁_sub
      ((Metric.mem_ball.mp hv).trans_le ((min_le_right _ _).trans (min_le_left _ _))))
    have hv2 : g₂ v ∈ Metric.ball (g₁ u) η := by
      rw [hueq]; exact Metric.mem_ball.mpr (hr₂_sub
        ((Metric.mem_ball.mp hv).trans_le ((min_le_right _ _).trans (min_le_right _ _))))
    exact ⟨hvW, (huniq v hvδ (g₁ v) hv1 (hQ₁ v hvW)).trans (huniq v hvδ (g₂ v) hv2 (hQ₂ v hvW)).symm⟩
  have hU₂_open : IsOpen U₂ := by
    rw [Metric.isOpen_iff]
    intro u ⟨huW, hune⟩
    have hcont : ContinuousAt (fun v => g₁ v - g₂ v) u :=
      (hg₁.continuousAt (hW_open.mem_nhds huW)).sub (hg₂.continuousAt (hW_open.mem_nhds huW))
    have hev : ∀ᶠ v in nhds u, g₁ v - g₂ v ≠ 0 :=
      hcont.eventually_ne (sub_ne_zero.mpr hune)
    obtain ⟨r₁, hr₁, hr₁_ne⟩ := Metric.eventually_nhds_iff.mp hev
    obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.isOpen_iff.mp hW_open u huW
    refine ⟨min r₀ r₁, lt_min hr₀ hr₁, fun v hv => ?_⟩
    exact ⟨hr₀_sub (Metric.mem_ball.mpr ((Metric.mem_ball.mp hv).trans_le (min_le_left _ _))),
      sub_ne_zero.mp (hr₁_ne ((Metric.mem_ball.mp hv).trans_le (min_le_right _ _)))⟩
  intro u hu
  by_contra hne
  obtain ⟨v, _, hv1, hv2⟩ := hW_conn U₁ U₂ hU₁_open hU₂_open
    (fun v hv => by by_cases h : g₁ v = g₂ v; exact Or.inl ⟨hv, h⟩; exact Or.inr ⟨hv, h⟩)
    ⟨u₀, hu₀, hu₀, heq₀⟩ ⟨u, hu, hu, hne⟩
  exact hv2.2 hv1.2

private lemma radial_shrink_mem_ball {r : ℝ} (hr : 0 < r) {u w : ℂ}
    (hu : ‖u‖ = r) (hw_ge : r ≤ ‖w‖) :
    ‖((r / ‖w‖ : ℝ) : ℂ) * w - u‖ ≤ ‖w - u‖ := by
  have hw_pos : 0 < ‖w‖ := by linarith
  let w' : ℂ := ((r / ‖w‖ : ℝ) : ℂ) * w
  let lam : ℝ := ‖w‖ / r
  have hlam_ge : 1 ≤ lam := (one_le_div hr).mpr hw_ge
  have hw'_norm : ‖w'‖ = r := by
    dsimp [w']
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos hr hw_pos),
      div_mul_cancel₀ _ hw_pos.ne']
  have hw_eq : w = (lam : ℂ) * w' := by
    dsimp [lam, w']
    push_cast
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have hwC : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw_pos.ne'
    field_simp [hrC, hwC]
  have hsq : ‖w' - u‖ ^ 2 ≤ ‖w - u‖ ^ 2 := by
    have hns : ∀ c : ℂ, ‖c‖ ^ 2 = Complex.normSq c := fun c => Complex.sq_norm c
    have hdiff : ‖w - u‖ ^ 2 - ‖w' - u‖ ^ 2 =
        (lam - 1) * ((lam + 1) * r ^ 2 - 2 * (w'.re * u.re + w'.im * u.im)) := by
      rw [hw_eq, hns, hns]
      have hw'sq : w'.re * w'.re + w'.im * w'.im = r ^ 2 := by
        have := (Complex.sq_norm w').symm; rw [hw'_norm, Complex.normSq_apply] at this; exact this
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      calc (lam * w'.re - u.re) * (lam * w'.re - u.re) +
            (lam * w'.im - u.im) * (lam * w'.im - u.im) -
            ((w'.re - u.re) * (w'.re - u.re) + (w'.im - u.im) * (w'.im - u.im))
          = (lam ^ 2 - 1) * (w'.re * w'.re + w'.im * w'.im) -
              2 * (lam - 1) * (w'.re * u.re + w'.im * u.im) := by ring
        _ = (lam - 1) * ((lam + 1) * r ^ 2 - 2 * (w'.re * u.re + w'.im * u.im)) := by
            rw [hw'sq]; ring
    have hcs : w'.re * u.re + w'.im * u.im ≤ r ^ 2 := by
      have hre : (w' * starRingEnd ℂ u).re = w'.re * u.re + w'.im * u.im := by
        simp [Complex.mul_re]
      rw [← hre]
      calc (w' * starRingEnd ℂ u).re ≤ ‖w' * starRingEnd ℂ u‖ := Complex.re_le_norm _
        _ = ‖w'‖ * ‖u‖ := by rw [norm_mul, Complex.norm_conj]
        _ = r ^ 2 := by rw [hw'_norm, hu, sq]
    have hnonneg : 0 ≤ (lam - 1) * ((lam + 1) * r ^ 2 - 2 * (w'.re * u.re + w'.im * u.im)) := by
      have h1 : 0 ≤ lam - 1 := by linarith
      have h2 : 0 ≤ (lam + 1) * r ^ 2 - 2 * (w'.re * u.re + w'.im * u.im) := by nlinarith
      exact mul_nonneg h1 h2
    linarith
  nlinarith [norm_nonneg (w' - u), norm_nonneg (w - u)]

private lemma exists_local_extension_at_sphere {f : ℂ[X]} (hmonic : f.Monic) (hn : 1 ≤ f.natDegree)
    (hcrit : ∀ c : ℂ, f.derivative.eval c = 0 → ‖f.eval c‖ ≤ 1)
    {R : ℝ} (hR_pos : 0 < R) (hR_lt : R < 1)
    {g : ℂ → ℂ} (hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) R))
    (hgQ : ∀ u ∈ Metric.ball (0 : ℂ) R, Qpoly f u (g u) = 0)
    {u₀ : ℂ} (hu₀ : u₀ ∈ Metric.sphere (0 : ℂ) R) :
    ∃ (δ : ℝ) (h : ℂ → ℂ),
      0 < δ ∧ δ < 1 - R ∧
      DifferentiableOn ℂ h (Metric.ball u₀ δ) ∧
      (∀ u ∈ Metric.ball u₀ δ, Qpoly f u (h u) = 0) ∧
      Set.EqOn h g (Metric.ball (0 : ℂ) R ∩ Metric.ball u₀ δ) := by
  have hf_deg : 0 < f.degree := by
    rw [Polynomial.degree_eq_natDegree hmonic.ne_zero]
    exact_mod_cast (by omega : 0 < f.natDegree)
  have htend : Filter.Tendsto (fun z : ℂ => ‖f.eval z‖) (Filter.cocompact ℂ) Filter.atTop :=
    f.tendsto_norm_atTop hf_deg (z := id) (by simpa using tendsto_norm_cocompact_atTop)
  obtain ⟨K, hK_cpt, hK_gt⟩ :=
    Filter.mem_cocompact.1 (htend.eventually_gt_atTop ((2 / R) ^ f.natDegree))
  obtain ⟨M, hM⟩ := hK_cpt.isBounded.subset_closedBall (0 : ℂ)
  let B : ℝ := max M 0 * R
  rw [Metric.mem_sphere, dist_zero_right] at hu₀
  let seq : ℕ → ℂ := fun k => (((1 - 1 / ((k : ℝ) + 2) : ℝ) : ℂ)) * u₀
  have hseq_mem : ∀ k, seq k ∈ Metric.ball (0 : ℂ) R := by
    intro k
    rw [Metric.mem_ball, dist_zero_right]
    dsimp [seq]
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have h1 : 0 < 1 - 1 / ((k : ℝ) + 2) := by
      have : 1 / ((k : ℝ) + 2) < 1 := (div_lt_one hk2).mpr (by linarith)
      linarith
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1, hu₀]
    have : 0 < 1 / ((k : ℝ) + 2) := div_pos zero_lt_one hk2
    nlinarith
  have hseq_ge : ∀ k, R / 2 ≤ ‖seq k‖ := by
    intro k
    dsimp [seq]
    have hk2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have h1 : 1 / 2 ≤ 1 - 1 / ((k : ℝ) + 2) := by
      have : 1 / ((k : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hk2
      linarith
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith), hu₀]
    nlinarith
  have hseq_bdd : ∀ k, g (seq k) ∈ Metric.closedBall (0 : ℂ) B := by
    intro k
    rw [Metric.mem_closedBall, dist_zero_right]
    have hne : seq k ≠ 0 := by
      intro h0; have := hseq_ge k; rw [h0, norm_zero] at this; linarith
    have hQk : Qpoly f (seq k) (g (seq k)) = 0 := hgQ (seq k) (hseq_mem k)
    rw [Qpoly_eq_eval hne] at hQk
    have hfeval : f.eval (g (seq k) / seq k) = ((seq k) ^ f.natDegree)⁻¹ :=
      eq_inv_of_mul_eq_one_right (sub_eq_zero.mp hQk)
    have hnorm_le : ‖f.eval (g (seq k) / seq k)‖ ≤ (2 / R) ^ f.natDegree := by
      rw [hfeval, norm_inv, norm_pow, ← inv_pow]
      have hinv : ‖seq k‖⁻¹ ≤ 2 / R := by
        have := inv_anti₀ (by linarith : (0 : ℝ) < R / 2) (hseq_ge k)
        rwa [inv_div] at this
      exact pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) hinv _
    have hmemK : g (seq k) / seq k ∈ K := by
      by_contra hnotK
      have hgt := hK_gt hnotK
      simp only [Set.mem_ofPred_eq] at hgt
      linarith
    have hdiv_le : ‖g (seq k) / seq k‖ ≤ max M 0 := by
      have := hM hmemK
      rw [Metric.mem_closedBall, dist_zero_right] at this
      exact this.trans (le_max_left M 0)
    have hseq_lt : ‖seq k‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hseq_mem k
    calc ‖g (seq k)‖ = ‖g (seq k) / seq k‖ * ‖seq k‖ := by
          rw [norm_div, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hne)]
      _ ≤ max M 0 * R := mul_le_mul hdiv_le hseq_lt.le (norm_nonneg _) (le_max_right M 0)
  obtain ⟨g₀, _, φ, hφ_mono, hφ_tend⟩ :=
    (isCompact_closedBall (0 : ℂ) B).tendsto_subseq hseq_bdd
  have hseq_tend : Filter.Tendsto seq Filter.atTop (nhds u₀) := by
    have h1 : Filter.Tendsto (fun k : ℕ => (1 : ℝ) - 1 / ((k : ℝ) + 2)) Filter.atTop (nhds 1) := by
      have hdiv : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
      simpa using tendsto_const_nhds.sub hdiv
    have h2 : Filter.Tendsto (fun k : ℕ => (((1 - 1 / ((k : ℝ) + 2) : ℝ) : ℂ)) * u₀)
        Filter.atTop (nhds ((1 : ℂ) * u₀)) :=
      (Complex.continuous_ofReal.tendsto 1 |>.comp h1).mul tendsto_const_nhds
    simpa [seq] using h2
  have hseq_sub_tend : Filter.Tendsto (seq ∘ φ) Filter.atTop (nhds u₀) :=
    hseq_tend.comp hφ_mono.tendsto_atTop
  have hQu0 : Qpoly f u₀ g₀ = 0 := by
    have hpair_tend : Filter.Tendsto (fun k => (seq (φ k), g (seq (φ k))))
        Filter.atTop (nhds (u₀, g₀)) := hseq_sub_tend.prodMk_nhds hφ_tend
    have hQ_tend : Filter.Tendsto
        ((fun p : ℂ × ℂ => Qpoly f p.1 p.2) ∘ fun k => (seq (φ k), g (seq (φ k))))
        Filter.atTop (nhds (Qpoly f u₀ g₀)) :=
      ((continuous_Qpoly f).tendsto (u₀, g₀)).comp hpair_tend
    have hQ_zero : ((fun p : ℂ × ℂ => Qpoly f p.1 p.2) ∘ fun k => (seq (φ k), g (seq (φ k)))) =
        fun _ => 0 :=
      funext fun k => hgQ (seq (φ k)) (hseq_mem (φ k))
    rw [hQ_zero] at hQ_tend
    exact tendsto_nhds_unique hQ_tend tendsto_const_nhds
  have hQgu0 : Qpoly_g f u₀ g₀ ≠ 0 :=
    Qpoly_g_ne_zero_of_root hmonic hn hcrit (by rw [hu₀]; exact hR_lt) hQu0
  obtain ⟨δ₀, η, h, hδ₀_pos, hη_pos, _, hh_diff, hh_Q, hh_uniq⟩ :=
    local_holomorphic_root hQu0 hQgu0
  let δ : ℝ := min δ₀ ((1 - R) / 2)
  have hδ_pos : 0 < δ := lt_min hδ₀_pos (by linarith)
  have hδ_lt : δ < 1 - R := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hδ_le : δ ≤ δ₀ := min_le_left _ _
  have hev1 : ∀ᶠ k in Filter.atTop, seq (φ k) ∈ Metric.ball u₀ δ :=
    hseq_sub_tend.eventually (Metric.ball_mem_nhds u₀ hδ_pos)
  have hev2 : ∀ᶠ k in Filter.atTop, g (seq (φ k)) ∈ Metric.ball g₀ η :=
    hφ_tend.eventually (Metric.ball_mem_nhds g₀ hη_pos)
  obtain ⟨k₀, hk1, hk2⟩ := (hev1.and hev2).exists
  have heq_k0 : h (seq (φ k₀)) = g (seq (φ k₀)) :=
    (hh_uniq (seq (φ k₀)) (Metric.ball_subset_ball hδ_le hk1) (g (seq (φ k₀))) hk2
      (hgQ _ (hseq_mem _))).symm
  have hball_sub1 : Metric.ball u₀ δ ⊆ Metric.ball (0 : ℂ) 1 := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right]
    rw [Metric.mem_ball, dist_eq_norm] at hw
    calc ‖w‖ = ‖(w - u₀) + u₀‖ := by ring_nf
      _ ≤ ‖w - u₀‖ + ‖u₀‖ := norm_add_le _ _
      _ < δ + R := by rw [hu₀]; linarith
      _ < 1 := by linarith
  have heq_on : Set.EqOn h g (Metric.ball (0 : ℂ) R ∩ Metric.ball u₀ δ) :=
    root_eqOn_of_connected hmonic hn hcrit
      (Metric.isOpen_ball.inter Metric.isOpen_ball)
      ((convex_ball (0 : ℂ) R).inter (convex_ball u₀ δ)).isPreconnected
      (Set.inter_subset_right.trans hball_sub1)
      ((hh_diff.mono (Metric.ball_subset_ball hδ_le)).continuousOn.mono Set.inter_subset_right)
      (hg_diff.continuousOn.mono Set.inter_subset_left)
      (fun u hu => hh_Q u (Metric.ball_subset_ball hδ_le hu.2))
      (fun u hu => hgQ u hu.1)
      ⟨hseq_mem (φ k₀), hk1⟩ heq_k0
  exact ⟨δ, h, hδ_pos, hδ_lt, hh_diff.mono (Metric.ball_subset_ball hδ_le),
    fun u hu => hh_Q u (Metric.ball_subset_ball hδ_le hu), heq_on⟩

private lemma local_extensions_agree_on_overlap {f : ℂ[X]} (hmonic : f.Monic) (hn : 1 ≤ f.natDegree)
    (hcrit : ∀ c : ℂ, f.derivative.eval c = 0 → ‖f.eval c‖ ≤ 1)
    {R : ℝ} (hR_pos : 0 < R) {g : ℂ → ℂ}
    {u₁ u₂ : ℂ} (hu₁ : u₁ ∈ Metric.sphere (0 : ℂ) R) (hu₂ : u₂ ∈ Metric.sphere (0 : ℂ) R)
    {δ₁ δ₂ : ℝ} (hδ₁_lt : δ₁ < 1 - R)
    {h₁ h₂ : ℂ → ℂ}
    (hh₁_diff : DifferentiableOn ℂ h₁ (Metric.ball u₁ δ₁))
    (hh₂_diff : DifferentiableOn ℂ h₂ (Metric.ball u₂ δ₂))
    (hh₁_Q : ∀ u ∈ Metric.ball u₁ δ₁, Qpoly f u (h₁ u) = 0)
    (hh₂_Q : ∀ u ∈ Metric.ball u₂ δ₂, Qpoly f u (h₂ u) = 0)
    (hh₁_eq : Set.EqOn h₁ g (Metric.ball (0 : ℂ) R ∩ Metric.ball u₁ δ₁))
    (hh₂_eq : Set.EqOn h₂ g (Metric.ball (0 : ℂ) R ∩ Metric.ball u₂ δ₂)) :
    Set.EqOn h₁ h₂ (Metric.ball u₁ δ₁ ∩ Metric.ball u₂ δ₂) := by
  intro w ⟨hw₁, hw₂⟩
  have hv_ex : ∃ v, v ∈ Metric.ball (0 : ℂ) R ∧ v ∈ Metric.ball u₁ δ₁ ∧ v ∈ Metric.ball u₂ δ₂ := by
    by_cases hwR : ‖w‖ < R
    · exact ⟨w, by simpa [Metric.mem_ball, dist_zero_right] using hwR, hw₁, hw₂⟩
    · push Not at hwR
      have hu₁n : ‖u₁‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hu₁
      have hu₂n : ‖u₂‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hu₂
      let w' : ℂ := ((R / ‖w‖ : ℝ) : ℂ) * w
      have hw'1 : w' ∈ Metric.ball u₁ δ₁ := by
        rw [Metric.mem_ball, dist_eq_norm] at hw₁ ⊢
        exact lt_of_le_of_lt (radial_shrink_mem_ball hR_pos hu₁n hwR) hw₁
      have hw'2 : w' ∈ Metric.ball u₂ δ₂ := by
        rw [Metric.mem_ball, dist_eq_norm] at hw₂ ⊢
        exact lt_of_le_of_lt (radial_shrink_mem_ball hR_pos hu₂n hwR) hw₂
      have hcont : Continuous (fun t : ℝ => (t : ℂ) * w') :=
        Complex.continuous_ofReal.mul continuous_const
      have htend1 : Filter.Tendsto (fun t : ℝ => (t : ℂ) * w') (nhds 1) (nhds w') := by
        simpa using hcont.tendsto 1
      have hev : ∀ᶠ (t : ℝ) in nhds (1 : ℝ), ((t : ℝ) : ℂ) * w' ∈ Metric.ball u₁ δ₁ ∩ Metric.ball u₂ δ₂ :=
        htend1.eventually ((Metric.isOpen_ball.inter Metric.isOpen_ball).mem_nhds ⟨hw'1, hw'2⟩)
      obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.eventually_nhds_iff.mp hev
      let t : ℝ := max (1 - ε / 2) (1 / 2)
      have ht_lt : t < 1 := max_lt (by linarith) (by norm_num)
      have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
      have ht_dist : dist t 1 < ε := by
        rw [Real.dist_eq, abs_of_neg (by linarith)]
        have : 1 - ε / 2 ≤ t := le_max_left _ _
        linarith
      have ht_mem := hε_sub ht_dist
      have hw'_norm : ‖w'‖ = R := by
        dsimp [w']
        have hw_pos : 0 < ‖w‖ := by linarith
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos hR_pos hw_pos),
          div_mul_cancel₀ _ hw_pos.ne']
      have htw_ball : (t : ℂ) * w' ∈ Metric.ball (0 : ℂ) R := by
        rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos ht_pos, hw'_norm]
        nlinarith
      exact ⟨(t : ℂ) * w', htw_ball, ht_mem.1, ht_mem.2⟩
  obtain ⟨v, hvR, hv1, hv2⟩ := hv_ex
  have hball1_sub : Metric.ball u₁ δ₁ ⊆ Metric.ball (0 : ℂ) 1 := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right]
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have hu₁n : ‖u₁‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hu₁
    calc ‖x‖ = ‖(x - u₁) + u₁‖ := by ring_nf
      _ ≤ ‖x - u₁‖ + ‖u₁‖ := norm_add_le _ _
      _ < δ₁ + R := by rw [hu₁n]; linarith
      _ < 1 := by linarith
  have hveq : h₁ v = h₂ v := (hh₁_eq ⟨hvR, hv1⟩).trans (hh₂_eq ⟨hvR, hv2⟩).symm
  exact root_eqOn_of_connected hmonic hn hcrit
    (Metric.isOpen_ball.inter Metric.isOpen_ball)
    ((convex_ball u₁ δ₁).inter (convex_ball u₂ δ₂)).isPreconnected
    (Set.inter_subset_left.trans hball1_sub)
    (hh₁_diff.continuousOn.mono Set.inter_subset_left)
    (hh₂_diff.continuousOn.mono Set.inter_subset_right)
    (fun x hx => hh₁_Q x hx.1)
    (fun x hx => hh₂_Q x hx.2)
    ⟨hv1, hv2⟩ hveq ⟨hw₁, hw₂⟩

private lemma exists_holomorphic_root_unitBall {f : ℂ[X]} (hmonic : f.Monic) (hn : 1 ≤ f.natDegree)
    (hcrit : ∀ c : ℂ, f.derivative.eval c = 0 → ‖f.eval c‖ ≤ 1) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) ∧ g 0 = 1 ∧
      ∀ u ∈ Metric.ball (0 : ℂ) 1, Qpoly f u (g u) = 0 := by
  classical
  let Good : Set ℝ := {r : ℝ | 0 < r ∧ r ≤ 1 ∧ ∃ g : ℂ → ℂ,
    DifferentiableOn ℂ g (Metric.ball (0 : ℂ) r) ∧ g 0 = 1 ∧
    ∀ u ∈ Metric.ball (0 : ℂ) r, Qpoly f u (g u) = 0}
  have hGood_nonempty : Good.Nonempty := by
    have hQ0 : Qpoly f 0 1 = 0 := by rw [Qpoly_zero_left hmonic, one_pow, sub_self]
    have hQg0 : Qpoly_g f 0 1 ≠ 0 := by
      rw [Qpoly_g_zero_left hmonic hn, one_pow, mul_one]; exact Nat.cast_ne_zero.mpr (by omega)
    obtain ⟨δ, _, h, hδ_pos, _, hh0, hh_diff, hh_Q, _⟩ := local_holomorphic_root hQ0 hQg0
    refine ⟨min δ 1, lt_min hδ_pos zero_lt_one, min_le_right _ _, h,
      hh_diff.mono (Metric.ball_subset_ball (min_le_left _ _)), hh0,
      fun u hu => hh_Q u (Metric.ball_subset_ball (min_le_left _ _) hu)⟩
  have hGood_bdd : BddAbove Good := ⟨1, fun r hr => hr.2.1⟩
  set R : ℝ := sSup Good
  have hR_pos : 0 < R := by
    obtain ⟨r₀, hr₀⟩ := hGood_nonempty
    exact lt_of_lt_of_le hr₀.1 (le_csSup hGood_bdd hr₀)
  have hR_le : R ≤ 1 := csSup_le hGood_nonempty fun r hr => hr.2.1
  have hex_at : ∀ u ∈ Metric.ball (0 : ℂ) R, ∃ r ∈ Good, u ∈ Metric.ball (0 : ℂ) r := by
    intro u hu
    rw [Metric.mem_ball, dist_zero_right] at hu
    obtain ⟨r, hrGood, hlt⟩ := exists_lt_of_lt_csSup hGood_nonempty hu
    exact ⟨r, hrGood, by simpa [Metric.mem_ball, dist_zero_right] using hlt⟩
  let g : ℂ → ℂ := fun u =>
    if hu : u ∈ Metric.ball (0 : ℂ) R then
      (hex_at u hu).choose_spec.1.2.2.choose u
    else 0
  have hg_eq : ∀ {r : ℝ} (hrGood : r ∈ Good) {h : ℂ → ℂ}
      (hh_diff : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) r))
      (hh0 : h 0 = 1) (hhQ : ∀ u ∈ Metric.ball (0 : ℂ) r, Qpoly f u (h u) = 0),
      Set.EqOn g h (Metric.ball (0 : ℂ) r) := by
    intro r hrGood h hh_diff hh0 hhQ u hu
    have hr_le_R : r ≤ R := le_csSup hGood_bdd hrGood
    have huR : u ∈ Metric.ball (0 : ℂ) R := Metric.ball_subset_ball hr_le_R hu
    simp only [g, huR, ↓reduceDIte]
    set r' := (hex_at u huR).choose
    have hr'Good : r' ∈ Good := (hex_at u huR).choose_spec.1
    have hur' : u ∈ Metric.ball (0 : ℂ) r' := (hex_at u huR).choose_spec.2
    set h' := hr'Good.2.2.choose
    have hh'_diff : DifferentiableOn ℂ h' (Metric.ball (0 : ℂ) r') := hr'Good.2.2.choose_spec.1
    have hh'0 : h' 0 = 1 := hr'Good.2.2.choose_spec.2.1
    have hh'Q : ∀ v ∈ Metric.ball (0 : ℂ) r', Qpoly f v (h' v) = 0 := hr'Good.2.2.choose_spec.2.2
    let m := min r r'
    have hm_pos : 0 < m := lt_min hrGood.1 hr'Good.1
    have hm_le1 : m ≤ 1 := (min_le_left _ _).trans hrGood.2.1
    have hu_m : u ∈ Metric.ball (0 : ℂ) m := by
      rw [Metric.mem_ball] at hu hur' ⊢; exact lt_min hu hur'
    exact root_eqOn_of_connected hmonic hn hcrit Metric.isOpen_ball
      (convex_ball (0 : ℂ) m).isPreconnected (Metric.ball_subset_ball hm_le1)
      (hh'_diff.continuousOn.mono (Metric.ball_subset_ball (min_le_right _ _)))
      (hh_diff.continuousOn.mono (Metric.ball_subset_ball (min_le_left _ _)))
      (fun v hv => hh'Q v (Metric.ball_subset_ball (min_le_right _ _) hv))
      (fun v hv => hhQ v (Metric.ball_subset_ball (min_le_left _ _) hv))
      (Metric.mem_ball_self hm_pos) (hh'0.trans hh0.symm) hu_m
  have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) R) := by
    intro u hu
    obtain ⟨r, hrGood, hur⟩ := hex_at u hu
    obtain ⟨h, hh_diff, hh0, hhQ⟩ := hrGood.2.2
    have heq := hg_eq hrGood hh_diff hh0 hhQ
    have hdiff_at : DifferentiableAt ℂ h u :=
      hh_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hur)
    have hfeq : g =ᶠ[nhds u] h :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hur) heq
    exact (hdiff_at.congr_of_eventuallyEq hfeq).differentiableWithinAt
  have hg0 : g 0 = 1 := by
    obtain ⟨r, hrGood⟩ := hGood_nonempty
    obtain ⟨h, hh_diff, hh0, hhQ⟩ := hrGood.2.2
    rw [hg_eq hrGood hh_diff hh0 hhQ (Metric.mem_ball_self hrGood.1), hh0]
  have hgQ : ∀ u ∈ Metric.ball (0 : ℂ) R, Qpoly f u (g u) = 0 := by
    intro u hu
    obtain ⟨r, hrGood, hur⟩ := hex_at u hu
    obtain ⟨h, hh_diff, hh0, hhQ⟩ := hrGood.2.2
    rw [hg_eq hrGood hh_diff hh0 hhQ hur]
    exact hhQ u hur
  have hR_eq : R = 1 := by
    by_contra hR_ne
    have hR_lt : R < 1 := lt_of_le_of_ne hR_le hR_ne
    let loc := fun (u₀ : ℂ) (hu₀ : u₀ ∈ Metric.sphere (0 : ℂ) R) =>
      exists_local_extension_at_sphere hmonic hn hcrit hR_pos hR_lt hg_diff hgQ hu₀
    let rad : ∀ u₀ ∈ Metric.sphere (0 : ℂ) R, ℝ := fun u₀ hu₀ => (loc u₀ hu₀).choose
    let fn : ∀ u₀ ∈ Metric.sphere (0 : ℂ) R, ℂ → ℂ := fun u₀ hu₀ =>
      (loc u₀ hu₀).choose_spec.choose
    have hspec : ∀ (u₀ : ℂ) (hu₀ : u₀ ∈ Metric.sphere (0 : ℂ) R),
        0 < rad u₀ hu₀ ∧ rad u₀ hu₀ < 1 - R ∧
        DifferentiableOn ℂ (fn u₀ hu₀) (Metric.ball u₀ (rad u₀ hu₀)) ∧
        (∀ u ∈ Metric.ball u₀ (rad u₀ hu₀), Qpoly f u (fn u₀ hu₀ u) = 0) ∧
        Set.EqOn (fn u₀ hu₀) g (Metric.ball (0 : ℂ) R ∩ Metric.ball u₀ (rad u₀ hu₀)) :=
      fun u₀ hu₀ => (loc u₀ hu₀).choose_spec.choose_spec
    let U : Set ℂ := Metric.ball (0 : ℂ) R ∪
      ⋃ (u₀ : ℂ) (hu₀ : u₀ ∈ Metric.sphere (0 : ℂ) R), Metric.ball u₀ (rad u₀ hu₀)
    have hU_open : IsOpen U :=
      Metric.isOpen_ball.union (isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball)
    have hcl_sub_U : Metric.closedBall (0 : ℂ) R ⊆ U := by
      intro w hw
      rw [Metric.mem_closedBall, dist_zero_right] at hw
      rcases lt_or_eq_of_le hw with hlt | heq
      · exact Or.inl (by simpa [Metric.mem_ball, dist_zero_right] using hlt)
      · right
        have hsph : w ∈ Metric.sphere (0 : ℂ) R := by simpa [Metric.mem_sphere, dist_zero_right] using heq
        exact Set.mem_iUnion.mpr ⟨w, Set.mem_iUnion.mpr ⟨hsph, Metric.mem_ball_self (hspec w hsph).1⟩⟩
    obtain ⟨ε, hε_pos, hε_sub⟩ :=
      (isCompact_closedBall (0 : ℂ) R).exists_thickening_subset_open hU_open hcl_sub_U
    let R' : ℝ := min (R + ε / 2) 1
    have hR'_gt : R < R' := lt_min (by linarith) hR_lt
    have hR'_le : R' ≤ 1 := min_le_right _ _
    have hballR'_sub : Metric.ball (0 : ℂ) R' ⊆ U := by
      intro w hw
      apply hε_sub
      rw [Metric.mem_thickening_iff]
      rw [Metric.mem_ball, dist_zero_right] at hw
      have hw_lt : ‖w‖ < R + ε / 2 := lt_of_lt_of_le hw (min_le_left _ _)
      by_cases hwR : ‖w‖ ≤ R
      · exact ⟨w, by simpa [Metric.mem_closedBall, dist_zero_right] using hwR, by simpa using hε_pos⟩
      · push Not at hwR
        let w' : ℂ := ((R / ‖w‖ : ℝ) : ℂ) * w
        have hw_pos : 0 < ‖w‖ := by linarith
        refine ⟨w', ?_, ?_⟩
        · rw [Metric.mem_closedBall, dist_zero_right]
          dsimp [w']
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos hR_pos hw_pos),
            div_mul_cancel₀ _ hw_pos.ne']
        · rw [dist_eq_norm]
          have hsub : w - w' = ((1 - R / ‖w‖ : ℝ) : ℂ) * w := by dsimp [w']; push_cast; ring
          have h1 : 0 < 1 - R / ‖w‖ := by
            have : R / ‖w‖ < 1 := (div_lt_one hw_pos).mpr hwR
            linarith
          rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1]
          have : (1 - R / ‖w‖) * ‖w‖ = ‖w‖ - R := by field_simp [hw_pos.ne']
          rw [this]; linarith
    let gExt : ℂ → ℂ := fun w =>
      if w ∈ Metric.ball (0 : ℂ) R then g w
      else if hw' : ∃ (u₀ : ℂ) (hu₀ : u₀ ∈ Metric.sphere (0 : ℂ) R), w ∈ Metric.ball u₀ (rad u₀ hu₀) then
        fn hw'.choose hw'.choose_spec.choose w
      else 0
    have hgExt_ball : Set.EqOn gExt g (Metric.ball (0 : ℂ) R) := fun w hw => by
      simp only [gExt, hw, ↓reduceIte]
    have hgExt_loc : ∀ (u₀ : ℂ) (hu₀ : u₀ ∈ Metric.sphere (0 : ℂ) R),
        Set.EqOn gExt (fn u₀ hu₀) (Metric.ball u₀ (rad u₀ hu₀)) := by
      intro u₀ hu₀ w hw
      by_cases hwR : w ∈ Metric.ball (0 : ℂ) R
      · simp only [gExt, hwR, ↓reduceIte]
        exact ((hspec u₀ hu₀).2.2.2.2 ⟨hwR, hw⟩).symm
      · have hex : ∃ (u : ℂ) (hu : u ∈ Metric.sphere (0 : ℂ) R), w ∈ Metric.ball u (rad u hu) :=
          ⟨u₀, hu₀, hw⟩
        simp only [gExt, hwR, ↓reduceIte, hex, ↓reduceDIte]
        set u₁ := hex.choose
        have hu₁ : u₁ ∈ Metric.sphere (0 : ℂ) R := hex.choose_spec.choose
        have hwu₁ : w ∈ Metric.ball u₁ (rad u₁ hu₁) := hex.choose_spec.choose_spec
        exact local_extensions_agree_on_overlap hmonic hn hcrit hR_pos hu₁ hu₀
          (hspec u₁ hu₁).2.1 (hspec u₁ hu₁).2.2.1 (hspec u₀ hu₀).2.2.1
          (hspec u₁ hu₁).2.2.2.1 (hspec u₀ hu₀).2.2.2.1
          (hspec u₁ hu₁).2.2.2.2 (hspec u₀ hu₀).2.2.2.2 ⟨hwu₁, hw⟩
    have hgExt_diff : DifferentiableOn ℂ gExt (Metric.ball (0 : ℂ) R') := by
      intro w hw
      rcases hballR'_sub hw with hwR | hwU
      · have hdiff_at : DifferentiableAt ℂ g w :=
          hg_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hwR)
        have hfeq : gExt =ᶠ[nhds w] g :=
          Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hwR) hgExt_ball
        exact (hdiff_at.congr_of_eventuallyEq hfeq).differentiableWithinAt
      · obtain ⟨u₀, hu₀, hwu₀⟩ := Set.mem_iUnion₂.mp hwU
        have hdiff_at : DifferentiableAt ℂ (fn u₀ hu₀) w :=
          (hspec u₀ hu₀).2.2.1.differentiableAt (Metric.isOpen_ball.mem_nhds hwu₀)
        have hfeq : gExt =ᶠ[nhds w] fn u₀ hu₀ :=
          Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hwu₀) (hgExt_loc u₀ hu₀)
        exact (hdiff_at.congr_of_eventuallyEq hfeq).differentiableWithinAt
    have hgExt0 : gExt 0 = 1 := by
      rw [hgExt_ball (Metric.mem_ball_self hR_pos), hg0]
    have hgExtQ : ∀ w ∈ Metric.ball (0 : ℂ) R', Qpoly f w (gExt w) = 0 := by
      intro w hw
      rcases hballR'_sub hw with hwR | hwU
      · rw [hgExt_ball hwR]; exact hgQ w hwR
      · obtain ⟨u₀, hu₀, hwu₀⟩ := Set.mem_iUnion₂.mp hwU
        rw [hgExt_loc u₀ hu₀ hwu₀]
        exact (hspec u₀ hu₀).2.2.2.1 w hwu₀
    have hR'_good : R' ∈ Good := ⟨lt_trans hR_pos hR'_gt, hR'_le, gExt, hgExt_diff, hgExt0, hgExtQ⟩
    exact not_lt_of_ge (le_csSup hGood_bdd hR'_good) hR'_gt
  rw [hR_eq] at hg_diff hgQ
  exact ⟨g, hg_diff, hg0, hgQ⟩

private lemma diam_ge_two_of_crit_in_levelSet {f : ℂ[X]} (hmonic : f.Monic) (hdeg : f.degree ≥ 1)
    (hcrit : ∀ c : ℂ, f.derivative.eval c = 0 → ‖f.eval c‖ ≤ 1) :
    2 ≤ Metric.ediam (levelSet f) := by
  have hn : 1 ≤ f.natDegree := natDegree_pos_of_degree_ge_one hdeg
  obtain ⟨g, hg_diff, hg0, hgQ⟩ := exists_holomorphic_root_unitBall hmonic hn hcrit
  let φ : ℂ → ℂ := fun u => g u + g (-u)
  have hφ_diff : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1) := by
    refine hg_diff.add ?_
    exact hg_diff.comp (differentiableOn_neg (Metric.ball (0 : ℂ) 1)) (fun u hu => by simpa using hu)
  have hφ0 : φ 0 = 2 := by dsimp [φ]; rw [neg_zero, hg0]; norm_num
  -- For every r ∈ (0, 1), find u with ‖u‖ = r and ‖φ u‖ ≥ 2
  have hex_r : ∀ r : ℝ, 0 < r → r < 1 →
      ∃ u : ℂ, ‖u‖ = r ∧ 2 ≤ ‖φ u‖ := by
    intro r hr_pos hr_lt
    have hcl_sub : Metric.closedBall (0 : ℂ) r ⊆ Metric.ball (0 : ℂ) 1 :=
      Metric.closedBall_subset_ball hr_lt
    have hcont : ContinuousOn φ (Metric.sphere (0 : ℂ) r) :=
      hφ_diff.continuousOn.mono (Metric.sphere_subset_closedBall.trans hcl_sub)
    obtain ⟨u, hu_sph, hu_max⟩ :=
      (isCompact_sphere (0 : ℂ) r).exists_isMaxOn
        ⟨(r : ℂ), by simp [abs_of_pos hr_pos]⟩
        hcont.norm
    refine ⟨u, by simpa [Metric.mem_sphere, dist_zero_right] using hu_sph, ?_⟩
    have hd : DiffContOnCl ℂ φ (Metric.ball (0 : ℂ) r) := by
      have hcl_eq : closure (Metric.ball (0 : ℂ) r) = Metric.closedBall (0 : ℂ) r :=
        closure_ball (0 : ℂ) hr_pos.ne'
      exact ⟨hφ_diff.mono (Metric.ball_subset_ball hr_lt.le),
        by rw [hcl_eq]; exact hφ_diff.continuousOn.mono hcl_sub⟩
    have hfr : frontier (Metric.ball (0 : ℂ) r) = Metric.sphere (0 : ℂ) r :=
      frontier_ball (0 : ℂ) hr_pos.ne'
    have hle := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hd
      (C := ‖φ u‖) (fun w hw => by rw [hfr] at hw; exact hu_max hw)
      (subset_closure (Metric.mem_ball_self hr_pos))
    rw [hφ0] at hle
    simpa using hle
  -- Take r_k = 1 - 1 / (k + 2) → 1⁻
  let rseq : ℕ → ℝ := fun k => 1 - 1 / ((k : ℝ) + 2)
  have hr_pos : ∀ k, 0 < rseq k := fun k => by
    dsimp [rseq]
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have : 1 / ((k : ℝ) + 2) < 1 := (div_lt_one hk2).mpr (by linarith)
    linarith
  have hr_lt : ∀ k, rseq k < 1 := fun k => by
    dsimp [rseq]
    have : 0 < 1 / ((k : ℝ) + 2) := by positivity
    linarith
  have hr_ge_half : ∀ k, (1 / 2 : ℝ) ≤ rseq k := fun k => by
    dsimp [rseq]
    have hk2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have : 1 / ((k : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hk2
    linarith
  choose useq huseq_norm huseq_ge using fun k => hex_r (rseq k) (hr_pos k) (hr_lt k)
  let z1 : ℕ → ℂ := fun k => g (useq k) / useq k
  let z2 : ℕ → ℂ := fun k => g (-(useq k)) / (-(useq k))
  have hz_eval1 : ∀ k, ‖f.eval (z1 k)‖ = (rseq k)⁻¹ ^ f.natDegree := by
    intro k
    have hu_ne : useq k ≠ 0 := norm_pos_iff.mp (by rw [huseq_norm k]; exact hr_pos k)
    have hQ := hgQ (useq k) (by rw [Metric.mem_ball, dist_zero_right, huseq_norm k]; exact hr_lt k)
    rw [Qpoly_eq_eval hu_ne] at hQ
    have h1 : f.eval (z1 k) = ((useq k) ^ f.natDegree)⁻¹ :=
      eq_inv_of_mul_eq_one_right (sub_eq_zero.mp hQ)
    rw [h1, norm_inv, norm_pow, huseq_norm k, inv_pow]
  have hz_eval2 : ∀ k, ‖f.eval (z2 k)‖ = (rseq k)⁻¹ ^ f.natDegree := by
    intro k
    have hu_ne : -(useq k) ≠ 0 := neg_ne_zero.mpr (norm_pos_iff.mp (by rw [huseq_norm k]; exact hr_pos k))
    have hQ := hgQ (-(useq k)) (by
      rw [Metric.mem_ball, dist_zero_right, norm_neg, huseq_norm k]; exact hr_lt k)
    rw [Qpoly_eq_eval hu_ne] at hQ
    have h1 : f.eval (z2 k) = ((-(useq k)) ^ f.natDegree)⁻¹ :=
      eq_inv_of_mul_eq_one_right (sub_eq_zero.mp hQ)
    rw [h1, norm_inv, norm_pow, norm_neg, huseq_norm k, inv_pow]
  have hz_dist : ∀ k, 2 / rseq k ≤ ‖z1 k - z2 k‖ := by
    intro k
    have hu_ne : useq k ≠ 0 := norm_pos_iff.mp (by rw [huseq_norm k]; exact hr_pos k)
    have hsub : z1 k - z2 k = φ (useq k) / useq k := by
      dsimp [z1, z2, φ]
      rw [div_neg, sub_neg_eq_add, add_div]
    rw [hsub, norm_div, huseq_norm k]
    exact div_le_div_of_nonneg_right (huseq_ge k) (hr_pos k).le
  -- Compactness of {z | ‖f.eval z‖ ≤ 2^n}
  have hS2_cpt : IsCompact {z : ℂ | ‖f.eval z‖ ≤ (2 : ℝ) ^ f.natDegree} := by
    have hclosed : IsClosed {z : ℂ | ‖f.eval z‖ ≤ (2 : ℝ) ^ f.natDegree} :=
      isClosed_le (Polynomial.continuous f).norm continuous_const
    have hbdd : Bornology.IsBounded {z : ℂ | ‖f.eval z‖ ≤ (2 : ℝ) ^ f.natDegree} := by
      have htend : Filter.Tendsto (fun z : ℂ => ‖f.eval z‖) (Filter.cocompact ℂ) Filter.atTop :=
        f.tendsto_norm_atTop (degree_pos_of_ge_one hdeg) (z := id)
          (by simpa using tendsto_norm_cocompact_atTop)
      obtain ⟨K, hK, hKs⟩ := Filter.mem_cocompact.1 (htend.eventually_gt_atTop ((2 : ℝ) ^ f.natDegree))
      refine hK.isBounded.subset fun z hz => ?_
      by_contra hzK
      have hgt := hKs hzK
      simp only [Set.mem_ofPred_eq] at hz hgt
      linarith
    exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  have hpair_mem : ∀ k, (z1 k, z2 k) ∈
      {z : ℂ | ‖f.eval z‖ ≤ (2 : ℝ) ^ f.natDegree} ×ˢ {z : ℂ | ‖f.eval z‖ ≤ (2 : ℝ) ^ f.natDegree} := by
    intro k
    have hinv_le : (rseq k)⁻¹ ≤ 2 := by
      have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) (hr_ge_half k)
      norm_num at this
      exact this
    have hpow : (rseq k)⁻¹ ^ f.natDegree ≤ (2 : ℝ) ^ f.natDegree :=
      pow_le_pow_left₀ (inv_nonneg.mpr (hr_pos k).le) hinv_le _
    exact ⟨by simp only [Set.mem_ofPred_eq, hz_eval1 k]; exact hpow,
      by simp only [Set.mem_ofPred_eq, hz_eval2 k]; exact hpow⟩
  obtain ⟨⟨a, b⟩, _, ψ, hψ_mono, hψ_tend⟩ := (hS2_cpt.prod hS2_cpt).tendsto_subseq hpair_mem
  have ha_tend : Filter.Tendsto (z1 ∘ ψ) Filter.atTop (nhds a) :=
    (continuous_fst.tendsto (a, b)).comp hψ_tend
  have hb_tend : Filter.Tendsto (z2 ∘ ψ) Filter.atTop (nhds b) :=
    (continuous_snd.tendsto (a, b)).comp hψ_tend
  have hr_tend : Filter.Tendsto (rseq ∘ ψ) Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto rseq Filter.atTop (nhds 1) := by
      have hdiv : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
      simpa [rseq] using tendsto_const_nhds.sub hdiv
    exact h1.comp hψ_mono.tendsto_atTop
  have hinv_pow_tend : Filter.Tendsto (fun k => (rseq (ψ k))⁻¹ ^ f.natDegree) Filter.atTop (nhds 1) := by
    have hinv : Filter.Tendsto (fun k => (rseq (ψ k))⁻¹) Filter.atTop (nhds 1) := by
      simpa using hr_tend.inv₀ one_ne_zero
    simpa using hinv.pow f.natDegree
  have ha_mem : a ∈ levelSet f := by
    show ‖f.eval a‖ ≤ 1
    have h1 : Filter.Tendsto (fun k => ‖f.eval (z1 (ψ k))‖) Filter.atTop (nhds ‖f.eval a‖) :=
      ((Polynomial.continuous f).norm.tendsto a).comp ha_tend
    have h2 : (fun k => ‖f.eval (z1 (ψ k))‖) = fun k => (rseq (ψ k))⁻¹ ^ f.natDegree := by
      ext k; exact hz_eval1 (ψ k)
    rw [h2] at h1
    exact le_of_eq (tendsto_nhds_unique h1 hinv_pow_tend)
  have hb_mem : b ∈ levelSet f := by
    show ‖f.eval b‖ ≤ 1
    have h1 : Filter.Tendsto (fun k => ‖f.eval (z2 (ψ k))‖) Filter.atTop (nhds ‖f.eval b‖) :=
      ((Polynomial.continuous f).norm.tendsto b).comp hb_tend
    have h2 : (fun k => ‖f.eval (z2 (ψ k))‖) = fun k => (rseq (ψ k))⁻¹ ^ f.natDegree := by
      ext k; exact hz_eval2 (ψ k)
    rw [h2] at h1
    exact le_of_eq (tendsto_nhds_unique h1 hinv_pow_tend)
  have hab_ge : 2 ≤ ‖a - b‖ := by
    have h1 : Filter.Tendsto (fun k => ‖z1 (ψ k) - z2 (ψ k)‖) Filter.atTop (nhds ‖a - b‖) :=
      (ha_tend.sub hb_tend).norm
    have h2 : Filter.Tendsto (fun k => (2 : ℝ) / rseq (ψ k)) Filter.atTop (nhds 2) := by
      have hdiv : Filter.Tendsto (fun k => (2 : ℝ) / (rseq ∘ ψ) k) Filter.atTop (nhds (2 / 1)) :=
        tendsto_const_nhds.div hr_tend one_ne_zero
      rwa [div_one] at hdiv
    exact le_of_tendsto_of_tendsto h2 h1 (Filter.Eventually.of_forall fun k => hz_dist (ψ k))
  have hdist := Metric.edist_le_ediam_of_mem ha_mem hb_mem
  rw [edist_dist, dist_eq_norm] at hdist
  have h2 : (2 : ENNReal) = ENNReal.ofReal 2 := by norm_num
  rw [h2]
  exact le_trans (ENNReal.ofReal_le_ofReal hab_ge) hdist

private lemma diam_ge_two_of_roots_in_centroid_ball {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    {f : ℂ[X]} (hmonic : f.Monic) (hdeg : f.degree ≥ 1) (hroots : ∀ w ∈ f.roots, ‖w‖ ≤ r)
    (hall_in : ∀ w ∈ f.roots,
      w ∈ Metric.closedBall (rootCentroid f) (Real.sqrt (1 - rootMeanSq f + ‖rootCentroid f‖ ^ 2))) :
    2 ≤ Metric.ediam (connectedComponentIn (levelSet f) 0) := by
  set z₀ := rootCentroid f
  set R₀ := Real.sqrt (1 - rootMeanSq f + ‖z₀‖ ^ 2)
  have hσ_le : rootMeanSq f ≤ 1 := by
    have := rootMeanSq_le hr₀ hdeg hroots
    nlinarith
  have hD_sub : Metric.closedBall z₀ R₀ ⊆ levelSet f :=
    closedBall_centroid_subset_levelSet hmonic hdeg hσ_le
  have h0_in_D : (0 : ℂ) ∈ Metric.closedBall z₀ R₀ := by
    rw [Metric.mem_closedBall, dist_zero_left]
    have hrad_nn : 0 ≤ 1 - rootMeanSq f + ‖z₀‖ ^ 2 := by nlinarith [sq_nonneg ‖z₀‖]
    rw [← Real.sqrt_sq (norm_nonneg z₀)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hD_sub_E0 : Metric.closedBall z₀ R₀ ⊆ connectedComponentIn (levelSet f) 0 :=
    (convex_closedBall z₀ R₀).isPreconnected.subset_connectedComponentIn h0_in_D hD_sub
  -- Every component of levelSet f contains a root, hence meets D ⊆ E₀, so E₀ = levelSet f
  have hE0_eq : connectedComponentIn (levelSet f) 0 = levelSet f := by
    refine Set.Subset.antisymm (connectedComponentIn_subset _ _) fun z hz => ?_
    obtain ⟨w, hwC, hw0⟩ := exists_root_mem_closedComponent (degree_pos_of_ge_one hdeg) hz
    have hw_r : w ∈ f.roots := (Polynomial.mem_roots hmonic.ne_zero).mpr hw0
    have hw_E0 : w ∈ connectedComponentIn (levelSet f) 0 := hD_sub_E0 (hall_in w hw_r)
    have h1 : connectedComponentIn (levelSet f) z = connectedComponentIn (levelSet f) w :=
      connectedComponentIn_eq hwC
    have h2 : connectedComponentIn (levelSet f) 0 = connectedComponentIn (levelSet f) w :=
      connectedComponentIn_eq hw_E0
    rw [h2, ← h1]
    exact mem_connectedComponentIn hz
  rw [hE0_eq]
  refine diam_ge_two_of_crit_in_levelSet hmonic hdeg fun c hc => ?_
  have hc_in : c ∈ Metric.closedBall z₀ R₀ :=
    gauss_lucas_closedBall hmonic hdeg (Real.sqrt_nonneg _) hall_in hc
  exact hD_sub hc_in

/-! ### Theorem 4: `diam_ge_two` -/

theorem erdos_1048.variants.diam_ge_two (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1 / 2) (f : ℂ[X])
    (hmonic : f.Monic) (hdeg : f.degree ≥ 1) (hroots : ∀ z ∈ f.roots, ‖z‖ ≤ r) :
    2 ≤ Metric.ediam (connectedComponentIn (levelSet f) 0) := by
  refine diam_ge_two_of_roots_in_centroid_ball hr₀ (by linarith) hmonic hdeg hroots fun w hw => ?_
  rw [Metric.mem_closedBall, dist_eq_norm]
  have hz0_le : ‖rootCentroid f‖ ≤ r := norm_rootCentroid_le hr₀ hdeg hroots
  have hσ_le : rootMeanSq f ≤ r ^ 2 := rootMeanSq_le hr₀ hdeg hroots
  have hw_le : ‖w‖ ≤ r := hroots w hw
  have htri : ‖w - rootCentroid f‖ ≤ r + ‖rootCentroid f‖ := by
    have := norm_sub_le w (rootCentroid f)
    linarith
  have hsq : ‖w - rootCentroid f‖ ^ 2 ≤ 1 - rootMeanSq f + ‖rootCentroid f‖ ^ 2 := by
    have h1 : ‖w - rootCentroid f‖ ^ 2 ≤ (r + ‖rootCentroid f‖) ^ 2 := by
      nlinarith [norm_nonneg (w - rootCentroid f), norm_nonneg (rootCentroid f)]
    nlinarith [norm_nonneg (rootCentroid f)]
  rw [← Real.sqrt_sq (norm_nonneg (w - rootCentroid f))]
  exact Real.sqrt_le_sqrt hsq

/-! ### Theorem 5: `diam_gt_inv_r` -/

theorem erdos_1048.variants.diam_gt_inv_r (r : ℝ) (hr₀ : 1 / 2 < r)
    (hr₁ : r ≤ (Real.sqrt 5 - 1) / 2) (f : ℂ[X]) (hmonic : f.Monic) (hdeg : f.degree ≥ 1)
    (hroots : ∀ z ∈ f.roots, ‖z‖ ≤ r) :
    ENNReal.ofReal (1 / r) < Metric.ediam (connectedComponentIn (levelSet f) 0) := by
  have hr_pos : 0 < r := by linarith
  have hr_le1 : r ≤ 1 := by
    have hsqrt5 : Real.sqrt 5 < 3 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  set z₀ := rootCentroid f
  set R₀ := Real.sqrt (1 - rootMeanSq f + ‖z₀‖ ^ 2)
  by_cases hall : ∀ w ∈ f.roots, w ∈ Metric.closedBall z₀ R₀
  · have hge2 := diam_ge_two_of_roots_in_centroid_ball hr_pos.le hr_le1 hmonic hdeg hroots hall
    have hlt : 1 / r < 2 := by
      rw [div_lt_iff₀ hr_pos]; linarith
    have h2 : (2 : ENNReal) = ENNReal.ofReal 2 := by norm_num
    exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 2)).mpr hlt)
      (h2 ▸ hge2)
  · push Not at hall
    obtain ⟨w, hw_r, hw_out⟩ := hall
    rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hw_out
    have hσ_le : rootMeanSq f ≤ r ^ 2 := rootMeanSq_le hr_pos.le hdeg hroots
    have hσ_le1 : rootMeanSq f ≤ 1 := by nlinarith
    have hrad_nn : 0 ≤ 1 - rootMeanSq f + ‖z₀‖ ^ 2 := by nlinarith [sq_nonneg ‖z₀‖]
    have hsq_gt : 1 - rootMeanSq f + ‖z₀‖ ^ 2 < ‖w - z₀‖ ^ 2 := by
      have := mul_self_lt_mul_self (Real.sqrt_nonneg _) hw_out
      rw [Real.mul_self_sqrt hrad_nn, ← sq] at this
      exact this
    have htri : ‖w - z₀‖ ≤ r + ‖z₀‖ := by
      have h1 := norm_sub_le w z₀
      have h2 := hroots w hw_r
      linarith
    have hsq_le : ‖w - z₀‖ ^ 2 ≤ (r + ‖z₀‖) ^ 2 := by
      nlinarith [norm_nonneg (w - z₀), norm_nonneg z₀]
    have h2rz : 1 - 2 * r ^ 2 < 2 * r * ‖z₀‖ := by nlinarith
    have h1sub_pos : 0 < 1 - 2 * r ^ 2 := by
      have hsqrt5_gt : (2 : ℝ) < Real.sqrt 5 := by
        rw [Real.lt_sqrt (by norm_num)]; norm_num
      have hsq_5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      have hr2_le : r ^ 2 ≤ ((Real.sqrt 5 - 1) / 2) ^ 2 := by
        nlinarith [hr_pos, hr₁]
      nlinarith [hsq_5, hsqrt5_gt]
    have hz0_gt : (1 - 2 * r ^ 2) / (2 * r) < ‖z₀‖ :=
      (div_lt_iff₀ (by linarith)).mpr (by linarith)
    have hdiv_pos : 0 < (1 - 2 * r ^ 2) / (2 * r) := div_pos h1sub_pos (by linarith)
    have hz0_sq_gt : ((1 - 2 * r ^ 2) / (2 * r)) ^ 2 < ‖z₀‖ ^ 2 := by nlinarith
    have hR0_sq_gt : (1 / (2 * r)) ^ 2 < 1 - rootMeanSq f + ‖z₀‖ ^ 2 := by
      have halg : 1 - r ^ 2 + ((1 - 2 * r ^ 2) / (2 * r)) ^ 2 = (1 / (2 * r)) ^ 2 := by
        field_simp [hr_pos.ne']; ring
      linarith
    have hR0_gt : 1 / (2 * r) < R₀ := by
      dsimp [R₀]
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 / (2 * r))]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hR0_sq_gt
    have hD_sub : Metric.closedBall z₀ R₀ ⊆ levelSet f :=
      closedBall_centroid_subset_levelSet hmonic hdeg hσ_le1
    have h0_in_D : (0 : ℂ) ∈ Metric.closedBall z₀ R₀ := by
      rw [Metric.mem_closedBall, dist_zero_left]
      rw [← Real.sqrt_sq (norm_nonneg z₀)]
      exact Real.sqrt_le_sqrt (by linarith)
    have hD_sub_E0 : Metric.closedBall z₀ R₀ ⊆ connectedComponentIn (levelSet f) 0 :=
      (convex_closedBall z₀ R₀).isPreconnected.subset_connectedComponentIn h0_in_D hD_sub
    have hp1 : z₀ + (R₀ : ℂ) ∈ connectedComponentIn (levelSet f) 0 := by
      apply hD_sub_E0
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hp2 : z₀ - (R₀ : ℂ) ∈ connectedComponentIn (levelSet f) 0 := by
      apply hD_sub_E0
      rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hdist := Metric.edist_le_ediam_of_mem hp1 hp2
    rw [edist_dist, dist_eq_norm] at hdist
    have hval : ‖z₀ + (R₀ : ℂ) - (z₀ - (R₀ : ℂ))‖ = 2 * R₀ := by
      have : z₀ + (R₀ : ℂ) - (z₀ - (R₀ : ℂ)) = ((2 * R₀ : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [hval] at hdist
    have h2R0_gt : 1 / r < 2 * R₀ := by
      have : 2 * (1 / (2 * r)) = 1 / r := by field_simp [hr_pos.ne']
      linarith
    have h2R0_pos : 0 < 2 * R₀ := by
      have : 0 < 1 / r := div_pos zero_lt_one hr_pos
      linarith
    exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff h2R0_pos).mpr h2R0_gt) hdist

end Erdos1048
