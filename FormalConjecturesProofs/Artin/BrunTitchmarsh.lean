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

public import FormalConjecturesProofs.Artin.Defs
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.SelbergSieve

/-!
# Target 1 Layer A (H5): Brun–Titchmarsh via Selberg Sieve and Hooley's Middle Range

Proves an unconditional Brun–Titchmarsh upper bound for primes `p < x` satisfying `p ≡ 1 (mod q)`
(for prime `q` with `2 * q ≤ x`) using Mathlib's `BoundingSieve`, and deduces Hooley's Range 3
estimate `middleRange_sum_tendsto_zero` on `(√x / (log x)², √x · log x]` via dyadic Chebyshev
bounds.
-/

@[expose] public section

set_option autoImplicit false

open Filter Topology
open scoped BigOperators ArithmeticFunction.Moebius

namespace ArtinLayerA

/-! ### Part 1: Selberg Λ² optimal weights on Mathlib's `BoundingSieve` -/

private noncomputable def selbergSum (s : BoundingSieve) (z : ℕ) : ℝ :=
  ∑ l ∈ s.prodPrimes.divisors.filter (· ≤ z), s.selbergTerms l

private noncomputable def selbergWeight (s : BoundingSieve) (z d : ℕ) : ℝ :=
  if d ∣ s.prodPrimes then
    ((μ d : ℝ) / (s.nu d * selbergSum s z)) *
      ∑ m ∈ s.prodPrimes.divisors.filter (fun m => d ∣ m ∧ m ≤ z), s.selbergTerms m
  else 0

private lemma one_le_selbergSum (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) :
    1 ≤ selbergSum s z := by
  rw [← s.selbergTerms_isMultiplicative.map_one, selbergSum]
  exact Finset.single_le_sum
    (fun l hl => (s.selbergTerms_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hl).1)).le)
    (by simp [s.prodPrimes_ne_zero, hz])

private lemma selbergWeight_one (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) :
    selbergWeight s z 1 = 1 := by
  simp only [selbergWeight, one_dvd, ↓reduceIte, ArithmeticFunction.moebius_apply_one,
    Int.cast_one, s.nu_mult.map_one, one_mul, one_div, true_and]
  exact inv_mul_cancel₀ (lt_of_lt_of_le zero_lt_one (one_le_selbergSum s hz)).ne'

private lemma selbergWeight_eq_zero_of_lt (s : BoundingSieve) {z d : ℕ} (h : z < d) :
    selbergWeight s z d = 0 := by
  rw [selbergWeight]
  split_ifs with hd
  · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun m hm => ?_)
    rcases Finset.mem_filter.mp hm with ⟨hmP, hdm, hmz⟩
    have := Nat.le_of_dvd (Nat.pos_of_mem_divisors hmP) hdm
    omega
  · rfl

private lemma sum_moebius_divisors_eq_ite {k : ℕ} (hk : k ≠ 0) :
    (∑ r ∈ k.divisors, (μ r : ℝ)) = if k = 1 then 1 else 0 := by
  have h0 := congr_arg (fun f : ArithmeticFunction ℤ => f k)
    ArithmeticFunction.moebius_mul_coe_zeta
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h0
  rw [Nat.sum_divisorsAntidiagonal
    (f := fun x y => ArithmeticFunction.moebius x *
      (↑ArithmeticFunction.zeta : ArithmeticFunction ℤ) y)] at h0
  have hZ : (∑ r ∈ k.divisors, (ArithmeticFunction.moebius r : ℤ)) = if k = 1 then 1 else 0 := by
    rw [← h0]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hne : k / r ≠ 0 := Nat.div_ne_zero_iff.mpr
      ⟨(Nat.pos_of_mem_divisors hr).ne',
        Nat.le_of_dvd (Nat.pos_of_ne_zero hk) (Nat.dvd_of_mem_divisors hr)⟩
    simp [ArithmeticFunction.zeta_apply, hne]
  simpa using congr_arg (Int.cast (R := ℝ)) hZ

private lemma sum_moebius_dvd_dvd {P l m : ℕ} (hP : Squarefree P) (hm : m ∈ P.divisors) :
    (∑ d ∈ P.divisors, if l ∣ d ∧ d ∣ m then (μ d : ℝ) else 0) =
      if m = l then (μ l : ℝ) else 0 := by
  by_cases hlm : l ∣ m
  · have hmP : m ∣ P := Nat.dvd_of_mem_divisors hm
    have hm_sq : Squarefree m := hP.squarefree_of_dvd hmP
    have hl0 : l ≠ 0 := ne_zero_of_dvd_ne_zero hm_sq.ne_zero hlm
    set k := m / l
    have hlk : l * k = m := Nat.mul_div_cancel' hlm
    have hk0 : k ≠ 0 := right_ne_zero_of_mul (hlk.symm ▸ hm_sq.ne_zero)
    have hcop : l.Coprime k := (Nat.squarefree_mul_iff.mp (hlk.symm ▸ hm_sq)).1
    have hfilt : P.divisors.filter (fun d => l ∣ d ∧ d ∣ m) = k.divisors.image (l * ·) := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image]
      constructor
      · rintro ⟨⟨_, _⟩, hld, hdm⟩
        refine ⟨d / l, ⟨?_, hk0⟩, Nat.mul_div_cancel' hld⟩
        exact (mul_dvd_mul_iff_left hl0).mp (by rw [Nat.mul_div_cancel' hld, hlk]; exact hdm)
      · rintro ⟨r, ⟨hrk, _⟩, rfl⟩
        have hlr_m : l * r ∣ m := hlk ▸ mul_dvd_mul_left l hrk
        exact ⟨⟨dvd_trans hlr_m hmP, hP.ne_zero⟩, dvd_mul_right l r, hlr_m⟩
    rw [← Finset.sum_filter, hfilt,
      Finset.sum_image (fun a _ b _ hab => mul_left_cancel₀ hl0 hab)]
    have hmul : ∀ r ∈ k.divisors, (μ (l * r) : ℝ) = (μ l : ℝ) * (μ r : ℝ) := by
      intro r hr
      have hcop_r : l.Coprime r := hcop.coprime_dvd_right (Nat.dvd_of_mem_divisors hr)
      have hZ := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_r
      exact_mod_cast hZ
    rw [Finset.sum_congr rfl hmul, ← Finset.mul_sum, sum_moebius_divisors_eq_ite hk0]
    by_cases hk1 : k = 1
    · have hml : m = l := by rw [← hlk, hk1, mul_one]
      simp [hk1, hml]
    · have hml : m ≠ l := by
        intro heq
        apply hk1
        have : l * k = l * 1 := by rw [hlk, mul_one, heq]
        exact mul_left_cancel₀ hl0 this
      simp [hk1, hml]
  · have hml : m ≠ l := fun heq => hlm (heq ▸ dvd_rfl)
    simp only [hml, ↓reduceIte]
    refine Finset.sum_eq_zero fun d _ => ?_
    have hnot : ¬(l ∣ d ∧ d ∣ m) := fun ⟨hld, hdm⟩ => hlm (dvd_trans hld hdm)
    simp [hnot]

private lemma sum_divisors_ite_dvd_nu_mul_selbergWeight (s : BoundingSieve) (z : ℕ) {l : ℕ}
    (hl : l ∈ s.prodPrimes.divisors) :
    (∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * selbergWeight s z d else 0) =
      if l ≤ z then (μ l : ℝ) * s.selbergTerms l / selbergSum s z else 0 := by
  have hrew : ∀ d ∈ s.prodPrimes.divisors,
      (if l ∣ d then s.nu d * selbergWeight s z d else 0) =
        ∑ m ∈ s.prodPrimes.divisors.filter (· ≤ z),
          if l ∣ d ∧ d ∣ m then (μ d : ℝ) * s.selbergTerms m / selbergSum s z else 0 := by
    intro d hd
    have hdP : d ∣ s.prodPrimes := Nat.dvd_of_mem_divisors hd
    have hnu : s.nu d ≠ 0 := s.nu_ne_zero hdP
    simp only [selbergWeight, hdP, ↓reduceIte]
    have hcancel : s.nu d * ((μ d : ℝ) / (s.nu d * selbergSum s z)) =
        (μ d : ℝ) / selbergSum s z := by field_simp
    rw [← mul_assoc, hcancel, Finset.mul_sum]
    by_cases hld : l ∣ d
    · simp only [hld, ↓reduceIte, Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hdm : d ∣ m <;> by_cases hmz : m ≤ z <;> simp [hdm, hmz]
      ring
    · simp [hld]
  rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
  have hinner : ∀ m ∈ s.prodPrimes.divisors.filter (· ≤ z),
      (∑ d ∈ s.prodPrimes.divisors,
        if l ∣ d ∧ d ∣ m then (μ d : ℝ) * s.selbergTerms m / selbergSum s z else 0) =
      if m = l then (μ l : ℝ) * s.selbergTerms l / selbergSum s z else 0 := by
    intro m hm
    have hfac : ∀ d ∈ s.prodPrimes.divisors,
        (if l ∣ d ∧ d ∣ m then (μ d : ℝ) * s.selbergTerms m / selbergSum s z else 0) =
          (if l ∣ d ∧ d ∣ m then (μ d : ℝ) else 0) * (s.selbergTerms m / selbergSum s z) :=
      fun _ _ => by split_ifs <;> ring
    rw [Finset.sum_congr rfl hfac, ← Finset.sum_mul,
      sum_moebius_dvd_dvd s.prodPrimes_squarefree (Finset.mem_filter.mp hm).1]
    split_ifs with hml
    · subst hml; ring
    · ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
  simp [hl]

private lemma mainSum_lambdaSquared_selbergWeight (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) :
    s.mainSum (BoundingSieve.lambdaSquared (selbergWeight s z)) = (selbergSum s z)⁻¹ := by
  rw [s.mainSum_lambdaSquared_eq_sum_mul_sum_sq]
  have hterm : ∀ l ∈ s.prodPrimes.divisors, (s.selbergTerms l)⁻¹ *
      (∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * selbergWeight s z d else 0) ^ 2 =
        if l ≤ z then s.selbergTerms l * ((selbergSum s z) ^ 2)⁻¹ else 0 := by
    intro l hl
    rw [sum_divisors_ite_dvd_nu_mul_selbergWeight s z hl]
    split_ifs with hlz
    · have hlP : l ∣ s.prodPrimes := Nat.dvd_of_mem_divisors hl
      have hmu : (μ l : ℝ) ^ 2 = 1 := by
        rw [← sq_abs, ← Int.cast_abs,
          ArithmeticFunction.abs_moebius_eq_one_of_squarefree (s.squarefree_of_dvd_prodPrimes hlP),
          Int.cast_one, one_pow]
      have hg : s.selbergTerms l ≠ 0 := (s.selbergTerms_pos hlP).ne'
      calc (s.selbergTerms l)⁻¹ * ((μ l : ℝ) * s.selbergTerms l / selbergSum s z) ^ 2
          = (s.selbergTerms l)⁻¹ * (1 * (s.selbergTerms l) ^ 2 / (selbergSum s z) ^ 2) := by
            rw [div_pow, mul_pow, hmu]
        _ = s.selbergTerms l * ((selbergSum s z) ^ 2)⁻¹ := by field_simp
    · simp
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, ← Finset.sum_mul, ← selbergSum]
  have hS : selbergSum s z ≠ 0 := (lt_of_lt_of_le zero_lt_one (one_le_selbergSum s hz)).ne'
  field_simp

private lemma abs_selbergWeight_le_one (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) (d : ℕ) :
    |selbergWeight s z d| ≤ 1 := by
  rw [selbergWeight]
  split_ifs with hd
  · have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hd
    let Q := s.prodPrimes / d
    have hQd : d * Q = s.prodPrimes := Nat.mul_div_cancel' hd
    have hcop_P : d.Coprime Q :=
      (Nat.squarefree_mul_iff.mp (hQd.symm ▸ s.prodPrimes_squarefree)).1
    have hsub : s.prodPrimes.divisors.filter (fun m => d ∣ m ∧ m ≤ z) =
        (Q.divisors.filter (fun r => d * r ≤ z)).image (d * ·) := by
      ext m
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image]
      constructor
      · rintro ⟨⟨hmP, hP0⟩, hdm, hmz⟩
        refine ⟨m / d, ⟨⟨(mul_dvd_mul_iff_left hd0).mp
          (by rwa [Nat.mul_div_cancel' hdm, hQd]), fun hr0 => hP0 (by rw [← hQd, hr0, mul_zero])⟩,
          by rwa [Nat.mul_div_cancel' hdm]⟩, Nat.mul_div_cancel' hdm⟩
      · rintro ⟨r, ⟨⟨hr, _⟩, hdr⟩, rfl⟩
        exact ⟨⟨hQd ▸ mul_dvd_mul_left d hr, s.prodPrimes_ne_zero⟩, dvd_mul_right d r, hdr⟩
    have hfac : (∑ m ∈ s.prodPrimes.divisors.filter (fun m => d ∣ m ∧ m ≤ z), s.selbergTerms m) =
        s.selbergTerms d * ∑ r ∈ Q.divisors.filter (fun r => d * r ≤ z), s.selbergTerms r := by
      rw [hsub, Finset.sum_image (fun a _ b _ hab => mul_left_cancel₀ hd0 hab), Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => s.selbergTerms_isMultiplicative.map_mul_of_coprime ?_
      exact (Nat.squarefree_mul_iff.mp (s.squarefree_of_dvd_prodPrimes
        (hQd ▸ mul_dvd_mul_left d (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hr).1)))).1
    have hpart : (∑ m ∈ s.prodPrimes.divisors.filter (fun m => d ∣ m ∧ m ≤ z), s.selbergTerms m) ≤
        s.nu d * selbergSum s z := by
      rw [← inv_mul_le_iff₀ (s.nu_pos_of_dvd_prodPrimes hd), hfac, ← mul_assoc,
        mul_comm (s.nu d)⁻¹, ← s.sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv hd,
        ← Finset.sum_filter, Nat.divisors_filter_dvd_of_dvd s.prodPrimes_ne_zero hd,
        Finset.sum_mul_sum, ← Finset.sum_product']
      have hinj : Set.InjOn (fun x : ℕ × ℕ => x.1 * x.2)
          ↑(d.divisors ×ˢ Q.divisors.filter (fun r => d * r ≤ z)) := by
        intro x hx y hy hxy
        dsimp only at hxy
        rcases Finset.mem_product.mp (Finset.mem_coe.mp hx) with ⟨hx1, hx2⟩
        rcases Finset.mem_product.mp (Finset.mem_coe.mp hy) with ⟨hy1, hy2⟩
        have hgcd : ∀ {u v : ℕ}, u ∈ d.divisors → v ∈ Q.divisors.filter (fun r => d * r ≤ z) →
            u = d.gcd (u * v) := fun hu hv => by
          rw [(hcop_P.coprime_dvd_right
            (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hv).1)).symm.gcd_mul_right_cancel_right,
            Nat.gcd_eq_right (Nat.dvd_of_mem_divisors hu)]
        have hx1_eq : x.1 = y.1 := by rw [hgcd hx1 hx2, hgcd hy1 hy2, hxy]
        exact Prod.ext hx1_eq (mul_left_cancel₀ (Nat.pos_of_mem_divisors hx1).ne' (hx1_eq ▸ hxy))
      rw [Finset.sum_congr rfl fun x hx => (s.selbergTerms_isMultiplicative.map_mul_of_coprime
        ((hcop_P.coprime_dvd_left
          (Nat.dvd_of_mem_divisors (Finset.mem_product.mp hx).1)).coprime_dvd_right
          (Nat.dvd_of_mem_divisors
            (Finset.mem_filter.mp (Finset.mem_product.mp hx).2).1))).symm,
        ← Finset.sum_image hinj, selbergSum]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun l hl => ?_) fun l hl _ =>
        (s.selbergTerms_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hl).1)).le
      rcases Finset.mem_image.mp hl with ⟨⟨k, r⟩, hkr, rfl⟩
      rcases Finset.mem_product.mp hkr with ⟨hk, hr⟩
      exact Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨hQd ▸ mul_dvd_mul (Nat.dvd_of_mem_divisors hk)
          (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hr).1), s.prodPrimes_ne_zero⟩,
        (Nat.mul_le_mul_right r (Nat.le_of_dvd (Nat.pos_of_ne_zero hd0)
          (Nat.dvd_of_mem_divisors hk))).trans (Finset.mem_filter.mp hr).2⟩
    have hnu : 0 < s.nu d := s.nu_pos_of_dvd_prodPrimes hd
    have hS : 0 < selbergSum s z := lt_of_lt_of_le zero_lt_one (one_le_selbergSum s hz)
    have hsum_nn : 0 ≤ ∑ m ∈ s.prodPrimes.divisors.filter (fun m => d ∣ m ∧ m ≤ z),
        s.selbergTerms m :=
      Finset.sum_nonneg fun m hm =>
        (s.selbergTerms_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hm).1)).le
    have hmu : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
    rw [abs_mul, abs_div, abs_of_pos (mul_pos hnu hS), abs_of_nonneg hsum_nn]
    calc |(μ d : ℝ)| / (s.nu d * selbergSum s z) *
            ∑ m ∈ s.prodPrimes.divisors.filter (fun m => d ∣ m ∧ m ≤ z), s.selbergTerms m
        ≤ 1 / (s.nu d * selbergSum s z) * (s.nu d * selbergSum s z) :=
          mul_le_mul (div_le_div_of_nonneg_right hmu (mul_pos hnu hS).le) hpart hsum_nn
            (by positivity)
      _ = 1 := one_div_mul_cancel (mul_pos hnu hS).ne'
  · simp

private lemma siftedSum_le_selberg_of_rem_le_one (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z)
    (hrem : ∀ d, d ∣ s.prodPrimes → |s.rem d| ≤ 1) :
    s.siftedSum ≤ s.totalMass / selbergSum s z + (z : ℝ) ^ 2 := by
  set w := selbergWeight s z
  have hup : BoundingSieve.IsUpperMoebius (BoundingSieve.lambdaSquared w) :=
    BoundingSieve.upperMoebius_lambdaSquared w (selbergWeight_one s hz)
  have hbase := s.siftedSum_le_mainSum_errSum_of_upperMoebius (BoundingSieve.lambdaSquared w) hup
  rw [mainSum_lambdaSquared_selbergWeight s hz, ← div_eq_mul_inv] at hbase
  have herr : s.errSum (BoundingSieve.lambdaSquared w) ≤ (z : ℝ) ^ 2 := by
    rw [BoundingSieve.errSum]
    set Dz := s.prodPrimes.divisors.filter (· ≤ z)
    have hterm : ∀ d ∈ s.prodPrimes.divisors,
        |BoundingSieve.lambdaSquared w d| * |s.rem d| ≤
          ∑ d1 ∈ Dz, ∑ d2 ∈ Dz, if d = Nat.lcm d1 d2 then (1 : ℝ) else 0 := by
      intro d hd
      have hdP : d ∣ s.prodPrimes := Nat.dvd_of_mem_divisors hd
      have h1 : |BoundingSieve.lambdaSquared w d| * |s.rem d| ≤
          |BoundingSieve.lambdaSquared w d| := by
        simpa using mul_le_mul_of_nonneg_left (hrem d hdP) (abs_nonneg _)
      have h2 : |BoundingSieve.lambdaSquared w d| ≤
          ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
            if d = Nat.lcm d1 d2 then |w d1| * |w d2| else 0 := by
        rw [BoundingSieve.lambdaSquared]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d1 _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d2 _ => ?_)
        split_ifs
        · rw [abs_mul]
        · simp
      have h3 : (∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
            if d = Nat.lcm d1 d2 then |w d1| * |w d2| else 0) ≤
          ∑ d1 ∈ Dz, ∑ d2 ∈ Dz, if d = Nat.lcm d1 d2 then (1 : ℝ) else 0 := by
        have hsub : d.divisors.filter (· ≤ z) ⊆ Dz := by
          intro k hk
          rcases Finset.mem_filter.mp hk with ⟨hkd, hkz⟩
          exact Finset.mem_filter.mpr
            ⟨Nat.mem_divisors.mpr ⟨dvd_trans (Nat.dvd_of_mem_divisors hkd) hdP,
              s.prodPrimes_ne_zero⟩, hkz⟩
        have hdrop1 : (∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
              if d = Nat.lcm d1 d2 then |w d1| * |w d2| else 0) =
            ∑ d1 ∈ d.divisors.filter (· ≤ z), ∑ d2 ∈ d.divisors.filter (· ≤ z),
              if d = Nat.lcm d1 d2 then |w d1| * |w d2| else 0 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun d1 _ => ?_
          by_cases h1z : d1 ≤ z
          · simp only [h1z, ↓reduceIte]
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun d2 _ => ?_
            by_cases h2z : d2 ≤ z
            · simp [h2z]
            · simp [h2z, w, selbergWeight_eq_zero_of_lt s (by omega : z < d2)]
          · simp only [h1z, ↓reduceIte]
            refine Finset.sum_eq_zero fun d2 _ => ?_
            simp [w, selbergWeight_eq_zero_of_lt s (by omega : z < d1)]
        rw [hdrop1]
        refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
          Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity).trans ?_
        refine Finset.sum_le_sum fun d1 _ => ?_
        refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
          by split_ifs <;> positivity).trans ?_
        refine Finset.sum_le_sum fun d2 _ => ?_
        split_ifs
        · have hw1 := abs_selbergWeight_le_one s hz d1
          have hw2 := abs_selbergWeight_le_one s hz d2
          nlinarith [abs_nonneg (w d1), abs_nonneg (w d2)]
        · exact le_rfl
      exact h1.trans (h2.trans h3)
    have hswap : (∑ d ∈ s.prodPrimes.divisors,
          ∑ d1 ∈ Dz, ∑ d2 ∈ Dz, if d = Nat.lcm d1 d2 then (1 : ℝ) else 0) ≤
        (Dz.card : ℝ) ^ 2 := by
      rw [Finset.sum_comm]
      have hinner : ∀ d1 ∈ Dz,
          (∑ d ∈ s.prodPrimes.divisors, ∑ d2 ∈ Dz, if d = Nat.lcm d1 d2 then (1 : ℝ) else 0) ≤
            (Dz.card : ℝ) := by
        intro d1 _
        rw [Finset.sum_comm]
        calc (∑ d2 ∈ Dz, ∑ d ∈ s.prodPrimes.divisors, if d = Nat.lcm d1 d2 then (1 : ℝ) else 0)
            ≤ ∑ _d2 ∈ Dz, (1 : ℝ) := by
              refine Finset.sum_le_sum fun d2 _ => ?_
              rw [Finset.sum_ite_eq']
              split_ifs <;> norm_num
          _ = (Dz.card : ℝ) := by simp
      calc (∑ d1 ∈ Dz, ∑ d ∈ s.prodPrimes.divisors,
              ∑ d2 ∈ Dz, if d = Nat.lcm d1 d2 then (1 : ℝ) else 0)
          ≤ ∑ _d1 ∈ Dz, (Dz.card : ℝ) := Finset.sum_le_sum hinner
        _ = (Dz.card : ℝ) ^ 2 := by simp [sq]
    have hcard : (Dz.card : ℝ) ≤ (z : ℝ) := by
      have hsub : Dz ⊆ Finset.Icc 1 z := fun k hk => by
        rcases Finset.mem_filter.mp hk with ⟨hkP, hkz⟩
        exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hkP, hkz⟩
      have hnat : Dz.card ≤ z := (Finset.card_le_card hsub).trans (by simp)
      exact_mod_cast hnat
    calc s.errSum (BoundingSieve.lambdaSquared w)
        ≤ ∑ d ∈ s.prodPrimes.divisors,
            ∑ d1 ∈ Dz, ∑ d2 ∈ Dz, if d = Nat.lcm d1 d2 then (1 : ℝ) else 0 :=
          Finset.sum_le_sum hterm
      _ ≤ (Dz.card : ℝ) ^ 2 := hswap
      _ ≤ (z : ℝ) ^ 2 := by gcongr
  linarith

/-! ### Part 2: Arithmetic-progression congruence counts and harmonic lower bound -/

private noncomputable def invArith : ArithmeticFunction ℝ where
  toFun n := if n = 0 then 0 else (n : ℝ)⁻¹
  map_zero' := by simp

private lemma invArith_isMultiplicative : invArith.IsMultiplicative := by
  constructor
  · simp [invArith]
  · intro m n _
    by_cases hm : m = 0
    · simp [invArith, hm]
    · by_cases hn : n = 0
      · simp [invArith, hn]
      · simp [invArith, hm, hn]; ring

private lemma card_Icc_mod_eq_bounds {N d r : ℕ} (hd : 1 ≤ d) (hr : r < d) :
    N / d ≤ ((Finset.Icc 1 N).filter (fun m => m % d = r)).card ∧
      ((Finset.Icc 1 N).filter (fun m => m % d = r)).card ≤ N / d + 1 := by
  let f : ℕ → ℕ := fun j => if r = 0 then d * (j + 1) else d * j + r
  have hf_inj : Function.Injective f := by
    intro a b hab
    dsimp only [f] at hab
    split_ifs at hab
    · have : a + 1 = b + 1 := Nat.eq_of_mul_eq_mul_left hd hab; omega
    · have : d * a = d * b := by omega
      exact Nat.eq_of_mul_eq_mul_left hd this
  constructor
  · have hsub : (Finset.range (N / d)).image f ⊆ (Finset.Icc 1 N).filter (fun m => m % d = r) := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
      have hjlt : j < N / d := Finset.mem_range.mp hj
      have hmul_le : d * (N / d) ≤ N := Nat.mul_div_le N d
      rw [Finset.mem_filter, Finset.mem_Icc]
      dsimp only [f]
      split_ifs with hr0
      · subst hr0
        refine ⟨⟨by nlinarith, ?_⟩, Nat.mul_mod_right d (j + 1)⟩
        have : d * (j + 1) ≤ d * (N / d) := Nat.mul_le_mul_left d (by omega)
        omega
      · refine ⟨⟨by omega, ?_⟩, ?_⟩
        · have : d * (j + 1) ≤ d * (N / d) := Nat.mul_le_mul_left d (by omega)
          nlinarith
        · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    calc N / d = ((Finset.range (N / d)).image f).card := by
          rw [Finset.card_image_of_injective _ hf_inj, Finset.card_range]
      _ ≤ ((Finset.Icc 1 N).filter (fun m => m % d = r)).card := Finset.card_le_card hsub
  · have hsub : (Finset.Icc 1 N).filter (fun m => m % d = r) ⊆
        (Finset.range (N / d + 1)).image f := by
      intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hmI, hmod⟩
      rcases Finset.mem_Icc.mp hmI with ⟨hm1, hmN⟩
      rw [Finset.mem_image]
      have hdm : m = d * (m / d) + r := by
        have := Nat.div_add_mod m d; omega
      have hqle : m / d ≤ N / d := Nat.div_le_div_right hmN
      by_cases hr0 : r = 0
      · subst hr0
        have hqpos : 1 ≤ m / d := by
          by_contra h0
          have h0' : m / d = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge h0)
          rw [h0', mul_zero, add_zero] at hdm
          omega
        refine ⟨m / d - 1, Finset.mem_range.mpr (by omega), ?_⟩
        simp only [f, ↓reduceIte]
        rw [Nat.sub_add_cancel hqpos]
        omega
      · refine ⟨m / d, Finset.mem_range.mpr (by omega), ?_⟩
        simp only [f, hr0, ↓reduceIte]
        exact hdm.symm
    calc ((Finset.Icc 1 N).filter (fun m => m % d = r)).card
        ≤ ((Finset.range (N / d + 1)).image f).card := Finset.card_le_card hsub
      _ ≤ (Finset.range (N / d + 1)).card := Finset.card_image_le
      _ = N / d + 1 := Finset.card_range _

private lemma abs_ap_mult_sub_le_one {q N d : ℕ} (hq : 1 ≤ q) (hd : 1 ≤ d) (hcop : q.Coprime d) :
    |((((Finset.Icc 1 N).image (fun m => q * m + 1)).filter (fun n => d ∣ n)).card : ℝ) -
      (N : ℝ) / (d : ℝ)| ≤ 1 := by
  have hinj : Function.Injective (fun m : ℕ => q * m + 1) := by
    intro a b hab
    dsimp only at hab
    have : q * a = q * b := by omega
    exact Nat.eq_of_mul_eq_mul_left hq this
  have hcard_eq : (((Finset.Icc 1 N).image (fun m => q * m + 1)).filter (fun n => d ∣ n)).card =
      ((Finset.Icc 1 N).filter (fun m => d ∣ q * m + 1)).card := by
    rw [Finset.filter_image, Finset.card_image_of_injective _ hinj]
  rw [hcard_eq]
  by_cases hd1 : d = 1
  · subst hd1
    have hfilt : (Finset.Icc 1 N).filter (fun m => 1 ∣ q * m + 1) = Finset.Icc 1 N := by
      simp
    rw [hfilt, Nat.card_Icc]
    simp
  · have : NeZero d := ⟨by omega⟩
    have hu : IsUnit (q : ZMod d) := (ZMod.isUnit_iff_coprime q d).mpr hcop
    obtain ⟨u, hu_eq⟩ := hu
    let uinv : ZMod d := ↑u⁻¹
    let r : ℕ := (-uinv).val
    have hr : r < d := ZMod.val_lt _
    have hiff : ∀ m : ℕ, d ∣ q * m + 1 ↔ m % d = r := by
      intro m
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      rw [← hu_eq]
      constructor
      · intro h0
        have hm : (m : ZMod d) = -uinv := by
          have h1 : (u : ZMod d) * (m : ZMod d) = -1 := eq_neg_of_add_eq_zero_left h0
          have h2 := congr_arg (uinv * ·) h1
          simpa [uinv, ← mul_assoc] using h2
        have hcast : (m : ZMod d) = (r : ZMod d) := by
          rw [hm, ZMod.natCast_zmod_val]
        have hmod : m ≡ r [MOD d] := (ZMod.natCast_eq_natCast_iff m r d).mp hcast
        rw [Nat.ModEq, Nat.mod_eq_of_lt hr] at hmod
        exact hmod
      · intro hmod
        have hmeq : m ≡ r [MOD d] := by rw [Nat.ModEq, hmod, Nat.mod_eq_of_lt hr]
        have hcast : (m : ZMod d) = (r : ZMod d) := (ZMod.natCast_eq_natCast_iff m r d).mpr hmeq
        rw [hcast, ZMod.natCast_zmod_val]
        simp [uinv]
    have hfilt_eq : (Finset.Icc 1 N).filter (fun m => d ∣ q * m + 1) =
        (Finset.Icc 1 N).filter (fun m => m % d = r) :=
      Finset.filter_congr fun m _ => hiff m
    rw [hfilt_eq]
    obtain ⟨hlo, hhi⟩ := card_Icc_mod_eq_bounds (N := N) hd hr
    have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hdiv_le : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
      rw [le_div_iff₀ hdR]
      exact_mod_cast Nat.div_mul_le_self N d
    have hdiv_gt : (N : ℝ) / (d : ℝ) - 1 < ((N / d : ℕ) : ℝ) := by
      have hdm : N < d * (N / d) + d := by
        have := Nat.div_add_mod N d
        have := Nat.mod_lt N (show 0 < d by omega)
        omega
      have hdmR : (N : ℝ) < (d : ℝ) * ((N / d : ℕ) : ℝ) + (d : ℝ) := by exact_mod_cast hdm
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hdR]
      linarith
    have hloR : ((N / d : ℕ) : ℝ) ≤ (((Finset.Icc 1 N).filter (fun m => m % d = r)).card : ℝ) := by
      exact_mod_cast hlo
    have hhiR : (((Finset.Icc 1 N).filter (fun m => m % d = r)).card : ℝ) ≤
        ((N / d : ℕ) : ℝ) + 1 := by
      exact_mod_cast hhi
    rw [abs_sub_le_iff]
    constructor <;> linarith

private lemma sum_inv_primeFactors_eq_le (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (z : ℕ) :
    (∑ n ∈ (Finset.Icc 1 z).filter (fun n => n.primeFactors = S), (1 / (n : ℝ))) ≤
      ∏ p ∈ S, (1 / ((p : ℝ) - 1)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    have hsub : (Finset.Icc 1 z).filter (fun n => n.primeFactors = ∅) ⊆ {1} := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnI, hpf⟩
      rcases Finset.mem_Icc.mp hnI with ⟨hn1, _⟩
      rw [Finset.mem_singleton]
      by_contra hne1
      obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hne1
      have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩
      rw [hpf] at hmem
      exact Finset.notMem_empty p hmem
    calc (∑ n ∈ (Finset.Icc 1 z).filter (fun n => n.primeFactors = ∅), (1 / (n : ℝ)))
        ≤ ∑ n ∈ ({1} : Finset ℕ), (1 / (n : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = 1 := by simp
  | @insert p S hpS ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ r ∈ S, r.Prime := fun r hr => hS r (Finset.mem_insert_of_mem hr)
    have hih := ih hS'
    set FS := (Finset.Icc 1 z).filter (fun m => m.primeFactors = S)
    let g : ℕ × ℕ → ℕ := fun x => p ^ x.1 * x.2
    have hsub : (Finset.Icc 1 z).filter (fun n => n.primeFactors = insert p S) ⊆
        ((Finset.Icc 1 z) ×ˢ FS).image g := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnI, hpf⟩
      rcases Finset.mem_Icc.mp hnI with ⟨hn1, hnz⟩
      have hp_mem : p ∈ n.primeFactors := by rw [hpf]; exact Finset.mem_insert_self p S
      have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hp_mem
      set e := n.factorization p
      have he1 : 1 ≤ e := hp.factorization_pos_of_dvd (by omega) hpn
      have hpe_dvd : p ^ e ∣ n := Nat.ordProj_dvd n p
      have hpe_le : p ^ e ≤ n := Nat.le_of_dvd (by omega) hpe_dvd
      have hez : e ≤ z := by
        have h2e : e < 2 ^ e := Nat.lt_two_pow_self
        have h2p : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp.two_le e
        omega
      set m := n / p ^ e
      have hnm : p ^ e * m = n := Nat.mul_div_cancel' hpe_dvd
      have hm1 : 1 ≤ m := Nat.div_pos hpe_le (pow_pos hp.pos e)
      have hmz : m ≤ z := (Nat.div_le_self n (p ^ e)).trans hnz
      have hnot_pm : ¬(p ∣ m) := by
        intro hpm
        have h1 : p ^ (e + 1) ∣ n := by
          rw [← hnm, pow_succ]; exact mul_dvd_mul_left (p ^ e) hpm
        have h2 : e + 1 ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization (by omega)).mp h1
        omega
      have hmpf : m.primeFactors = S := by
        ext r
        rw [Nat.mem_primeFactors]
        constructor
        · rintro ⟨hrp, hrm, _⟩
          have hrn : r ∈ n.primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hrp, dvd_trans hrm ⟨p ^ e, by rw [mul_comm, hnm]⟩, by omega⟩
          rw [hpf, Finset.mem_insert] at hrn
          rcases hrn with rfl | hrS
          · exact False.elim (hnot_pm hrm)
          · exact hrS
        · intro hrS
          have hrp : r.Prime := hS' r hrS
          have hrne : r ≠ p := fun h => hpS (h ▸ hrS)
          have hrn : r ∣ n := by
            have : r ∈ n.primeFactors := by rw [hpf]; exact Finset.mem_insert_of_mem hrS
            exact Nat.dvd_of_mem_primeFactors this
          have hcop : Nat.Coprime r (p ^ e) :=
            (hrp.coprime_iff_not_dvd.mpr fun hrp' =>
              hrne ((Nat.prime_dvd_prime_iff_eq hrp hp).mp hrp')).pow_right e
          rw [← hnm] at hrn
          exact ⟨hrp, hcop.dvd_of_dvd_mul_left hrn, by omega⟩
      rw [Finset.mem_image]
      exact ⟨(e, m), Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨he1, hez⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hmz⟩, hmpf⟩⟩,
        hnm⟩
    have hinj : Set.InjOn g ↑((Finset.Icc 1 z) ×ˢ FS) := by
      intro x hx y hy hxy
      dsimp only [g] at hxy
      rcases Finset.mem_product.mp (Finset.mem_coe.mp hx) with ⟨hx1, hx2⟩
      rcases Finset.mem_product.mp (Finset.mem_coe.mp hy) with ⟨hy1, hy2⟩
      rcases Finset.mem_filter.mp hx2 with ⟨hxI, hxpf⟩
      rcases Finset.mem_filter.mp hy2 with ⟨hyI, hypf⟩
      have hx2_ne : x.2 ≠ 0 := by have := (Finset.mem_Icc.mp hxI).1; omega
      have hy2_ne : y.2 ≠ 0 := by have := (Finset.mem_Icc.mp hyI).1; omega
      have hx_not : ¬(p ∣ x.2) := fun h => hpS (hxpf ▸ Nat.mem_primeFactors.mpr ⟨hp, h, hx2_ne⟩)
      have hy_not : ¬(p ∣ y.2) := fun h => hpS (hypf ▸ Nat.mem_primeFactors.mpr ⟨hp, h, hy2_ne⟩)
      have hfac_eq : (p ^ x.1 * x.2).factorization p = (p ^ y.1 * y.2).factorization p :=
        congr_arg (fun t => t.factorization p) hxy
      rw [Nat.factorization_mul (pow_pos hp.pos _).ne' hx2_ne,
        Nat.factorization_mul (pow_pos hp.pos _).ne' hy2_ne,
        Finsupp.add_apply, Finsupp.add_apply, Nat.Prime.factorization_pow hp,
        Nat.Prime.factorization_pow hp, Finsupp.single_eq_same, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd hx_not,
        Nat.factorization_eq_zero_of_not_dvd hy_not, add_zero, add_zero] at hfac_eq
      have hm_eq : x.2 = y.2 :=
        mul_left_cancel₀ (pow_pos hp.pos x.1).ne' (by rwa [← hfac_eq] at hxy)
      exact Prod.ext hfac_eq hm_eq
    have hgeom : (∑ e ∈ Finset.Icc 1 z, (1 / ((p ^ e : ℕ) : ℝ))) ≤ 1 / ((p : ℝ) - 1) := by
      have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
      have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      have hshift : (∑ e ∈ Finset.Icc 1 z, (1 / ((p ^ e : ℕ) : ℝ))) =
          ((p : ℝ)⁻¹) * ∑ k ∈ Finset.range z, ((p : ℝ)⁻¹) ^ k := by
        have hbij : Finset.Icc 1 z = (Finset.range z).image (· + 1) := by
          ext k
          simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
          constructor
          · intro ⟨h1, hz⟩; exact ⟨k - 1, by omega, by omega⟩
          · rintro ⟨j, hj, rfl⟩; omega
        rw [hbij, Finset.sum_image (fun _ _ _ _ h => by omega), Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Nat.cast_pow, one_div, inv_pow, pow_succ', mul_inv]
      rw [hshift, geom_sum_eq (show (p : ℝ)⁻¹ ≠ 1 by
        intro h; have := inv_eq_one.mp h; linarith)]
      have h1sub : (0 : ℝ) < 1 - (p : ℝ)⁻¹ := by
        have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
        linarith
      have hpow_nn : (0 : ℝ) ≤ ((p : ℝ)⁻¹) ^ z := by positivity
      have hdiv_le : (((p : ℝ)⁻¹) ^ z - 1) / ((p : ℝ)⁻¹ - 1) ≤ 1 / (1 - (p : ℝ)⁻¹) := by
        rw [show (((p : ℝ)⁻¹) ^ z - 1) / ((p : ℝ)⁻¹ - 1) =
            (1 - ((p : ℝ)⁻¹) ^ z) / (1 - (p : ℝ)⁻¹) by
          rw [← neg_sub (1 : ℝ), ← neg_sub (1 : ℝ), neg_div_neg_eq]]
        exact div_le_div_of_nonneg_right (by linarith) h1sub.le
      calc (p : ℝ)⁻¹ * ((((p : ℝ)⁻¹) ^ z - 1) / ((p : ℝ)⁻¹ - 1))
          ≤ (p : ℝ)⁻¹ * (1 / (1 - (p : ℝ)⁻¹)) :=
            mul_le_mul_of_nonneg_left hdiv_le (by positivity)
        _ = 1 / ((p : ℝ) - 1) := by field_simp
    rw [Finset.prod_insert hpS]
    calc (∑ n ∈ (Finset.Icc 1 z).filter (fun n => n.primeFactors = insert p S), (1 / (n : ℝ)))
        ≤ ∑ n ∈ ((Finset.Icc 1 z) ×ˢ FS).image g, (1 / (n : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = ∑ x ∈ (Finset.Icc 1 z) ×ˢ FS, (1 / ((p ^ x.1 * x.2 : ℕ) : ℝ)) :=
          Finset.sum_image hinj
      _ = (∑ e ∈ Finset.Icc 1 z, (1 / ((p ^ e : ℕ) : ℝ))) * ∑ m ∈ FS, (1 / (m : ℝ)) := by
          rw [Finset.sum_product, Finset.sum_mul]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          push_cast; ring
      _ ≤ (1 / ((p : ℝ) - 1)) * ∏ r ∈ S, (1 / ((r : ℝ) - 1)) := by
          refine mul_le_mul hgeom hih (Finset.sum_nonneg fun _ _ => by positivity) ?_
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
          have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
          positivity

private lemma log_succ_le_harmonic (z : ℕ) :
    Real.log ((z : ℝ) + 1) ≤ ∑ n ∈ Finset.Icc 1 z, (1 / (n : ℝ)) := by
  induction z with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.sum_insert hnot]
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hstep : Real.log (((k + 1 : ℕ) : ℝ) + 1) - Real.log ((k : ℝ) + 1) ≤
        1 / ((k + 1 : ℕ) : ℝ) := by
      push_cast
      rw [← Real.log_div (by positivity) hk1.ne']
      have h1 := Real.log_le_sub_one_of_pos
        (div_pos (show (0 : ℝ) < (k : ℝ) + 1 + 1 by positivity) hk1)
      have h2 : ((k : ℝ) + 1 + 1) / ((k : ℝ) + 1) - 1 = 1 / ((k : ℝ) + 1) := by
        field_simp; ring
      linarith
    linarith

private lemma harmonic_not_dvd_ge {q z : ℕ} (hq : 2 ≤ q) :
    ((q : ℝ) - 1) / (q : ℝ) * Real.log ((z : ℝ) + 1) ≤
      ∑ n ∈ (Finset.Icc 1 z).filter (fun n => ¬(q ∣ n)), (1 / (n : ℝ)) := by
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < (q : ℝ) := by linarith
  have hsplit : (∑ n ∈ Finset.Icc 1 z, (1 / (n : ℝ))) =
      (∑ n ∈ (Finset.Icc 1 z).filter (fun n => ¬(q ∣ n)), (1 / (n : ℝ))) +
      (∑ n ∈ (Finset.Icc 1 z).filter (fun n => q ∣ n), (1 / (n : ℝ))) := by
    rw [add_comm]
    exact (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 z) (fun n => q ∣ n) _).symm
  have hdvd_eq : (Finset.Icc 1 z).filter (fun n => q ∣ n) =
      (Finset.Icc 1 (z / q)).image (q * ·) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hn1, hnz⟩, ⟨m, rfl⟩⟩
      have hm1 : 1 ≤ m := by
        by_contra h0; push Not at h0
        have hm0 : m = 0 := by omega
        subst hm0; simp at hn1
      refine ⟨m, ⟨hm1, ?_⟩, rfl⟩
      exact (Nat.le_div_iff_mul_le (by omega : 0 < q)).mpr (by linarith)
    · rintro ⟨m, ⟨hm1, hmz⟩, rfl⟩
      have hle : q * m ≤ z := by
        calc q * m ≤ q * (z / q) := Nat.mul_le_mul_left q hmz
          _ ≤ z := Nat.mul_div_le z q
      exact ⟨⟨by nlinarith, hle⟩, dvd_mul_right q m⟩
  have hdvd_le : (∑ n ∈ (Finset.Icc 1 z).filter (fun n => q ∣ n), (1 / (n : ℝ))) ≤
      (1 / (q : ℝ)) * ∑ n ∈ Finset.Icc 1 z, (1 / (n : ℝ)) := by
    rw [hdvd_eq, Finset.sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left (by omega) h)]
    have hfactor : (∑ m ∈ Finset.Icc 1 (z / q), (1 / ((q * m : ℕ) : ℝ))) =
        (1 / (q : ℝ)) * ∑ m ∈ Finset.Icc 1 (z / q), (1 / (m : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      push_cast; ring
    rw [hfactor]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
    intro m hm
    rcases Finset.mem_Icc.mp hm with ⟨hm1, hmz⟩
    exact Finset.mem_Icc.mpr ⟨hm1, hmz.trans (Nat.div_le_self z q)⟩
  have hlog := log_succ_le_harmonic z
  have hcoeff : ((q : ℝ) - 1) / (q : ℝ) = 1 - 1 / (q : ℝ) := by field_simp
  have hpos_coeff : 0 ≤ 1 - 1 / (q : ℝ) := by
    rw [← hcoeff]
    have : (0 : ℝ) < (q : ℝ) - 1 := by linarith
    positivity
  rw [hcoeff]
  nlinarith

/-! ### Part 3: Unconditional Brun–Titchmarsh for primes `p ≡ 1 (mod q)` -/

set_option maxHeartbeats 600000 in
/-- **Unconditional Brun–Titchmarsh** (via Mathlib `BoundingSieve`) for primes `p < x`
satisfying `q ∣ p - 1` (`q` prime, `2 * q ≤ x`). -/
theorem brun_titchmarsh_prime_mod_one :
    ∃ C : ℝ, 0 < C ∧ ∀ q x : ℕ, q.Prime → 2 * q ≤ x →
      (((Finset.range x).filter fun p : ℕ => p.Prime ∧ q ∣ (p - 1)).card : ℝ) ≤
        C * (x : ℝ) / (((q : ℝ) - 1) * Real.log ((x : ℝ) / (q : ℝ))) := by
  refine ⟨18, by norm_num, fun q x hq hqx => ?_⟩
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.two_le
  have hqpos : (0 : ℝ) < (q : ℝ) := by linarith
  have hq1pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hxq2 : (2 : ℝ) ≤ (x : ℝ) / (q : ℝ) := by
    rw [le_div_iff₀ hqpos]; exact_mod_cast (show 2 * q ≤ x by omega)
  have hlogxq_pos : 0 < Real.log ((x : ℝ) / (q : ℝ)) := Real.log_pos (by linarith)
  set N := (x - 1) / q
  have hmap_sub : ((Finset.range x).filter fun p : ℕ => p.Prime ∧ q ∣ (p - 1)) ⊆
      (Finset.Icc 1 N).image (fun m => q * m + 1) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpx, hpp, hqp1⟩
    rw [Finset.mem_range] at hpx
    rw [Finset.mem_image]
    have hp2 : 2 ≤ p := hpp.two_le
    obtain ⟨m, hm⟩ := hqp1
    have hm1 : 1 ≤ m := by
      by_contra h0; push Not at h0
      have hm0 : m = 0 := by omega
      subst hm0; simp at hm; omega
    have hqm_le : q * m ≤ x - 1 := by omega
    have hmN : m ≤ N := (Nat.le_div_iff_mul_le hq.pos).mpr (by linarith)
    exact ⟨m, Finset.mem_Icc.mpr ⟨hm1, hmN⟩, by omega⟩
  have hN_le_xq : (N : ℝ) ≤ (x : ℝ) / (q : ℝ) := by
    rw [le_div_iff₀ hqpos]
    have h1 : N * q ≤ x - 1 := Nat.div_mul_le_self (x - 1) q
    exact_mod_cast (h1.trans (Nat.sub_le x 1))
  by_cases hN64 : N < 64
  · have hcard_le : (((Finset.range x).filter fun p : ℕ => p.Prime ∧ q ∣ (p - 1)).card : ℝ) ≤
        (N : ℝ) := by
      have h1 : ((Finset.range x).filter fun p : ℕ => p.Prime ∧ q ∣ (p - 1)).card ≤ N :=
        (Finset.card_le_card hmap_sub).trans
          (Finset.card_image_le.trans (by simp))
      exact_mod_cast h1
    have hxq_lt : (x : ℝ) / (q : ℝ) ≤ 65 := by
      have hdiv : q * N + (x - 1) % q = x - 1 := Nat.div_add_mod (x - 1) q
      have hmod : (x - 1) % q < q := Nat.mod_lt (x - 1) hq.pos
      have h1 : x - 1 < q * (N + 1) := by nlinarith
      have hx_le : x ≤ q * (N + 1) := by omega
      have hN64' : N + 1 ≤ 64 := by omega
      have h2 : x ≤ 65 * q := by nlinarith [hq.two_le]
      rw [div_le_iff₀ hqpos]
      exact_mod_cast h2
    have hlog_le : Real.log ((x : ℝ) / (q : ℝ)) ≤ 5 := by
      have h1 : Real.log ((x : ℝ) / (q : ℝ)) ≤ Real.log (2 ^ 7 : ℝ) :=
        Real.log_le_log (by linarith) (by norm_num; linarith)
      rw [Real.log_pow] at h1
      have hlog2 := Real.log_two_lt_d9
      norm_num at h1
      linarith
    have hstep1 : (N : ℝ) ≤ (x : ℝ) / ((q : ℝ) - 1) :=
      hN_le_xq.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg x) hq1pos (by linarith))
    have hstep2 : (x : ℝ) / ((q : ℝ) - 1) ≤
        18 * (x : ℝ) / (((q : ℝ) - 1) * Real.log ((x : ℝ) / (q : ℝ))) := by
      rw [le_div_iff₀ (mul_pos hq1pos hlogxq_pos), div_mul_eq_mul_div,
        div_le_iff₀ hq1pos]
      have hxq1_nn : 0 ≤ (x : ℝ) * ((q : ℝ) - 1) := by positivity
      have hmul_le := mul_le_mul_of_nonneg_left (show Real.log ((x : ℝ) / (q : ℝ)) ≤ 18 by linarith)
        hxq1_nn
      linarith
    exact hcard_le.trans (hstep1.trans hstep2)
  · push Not at hN64
    have hNR : (64 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN64
    have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
    set z := ⌊(N : ℝ) ^ (1 / 3 : ℝ)⌋₊
    have hz_ge4 : 4 ≤ z := by
      refine Nat.le_floor ?_
      have h4 : (4 : ℝ) ^ (3 : ℕ) = 64 := by norm_num
      have h1 : (4 : ℝ) = ((64 : ℝ)) ^ (1 / 3 : ℝ) := by
        rw [← h4, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
        norm_num
      push_cast
      rw [h1]
      exact Real.rpow_le_rpow (by norm_num) hNR (by norm_num)
    have hz1 : 1 ≤ z := by omega
    have hz_le : (z : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
    have hz_gt : (N : ℝ) ^ (1 / 3 : ℝ) < (z : ℝ) + 1 := Nat.lt_floor_add_one _
    set S_P := (Finset.Icc 2 z).filter (fun r => r.Prime ∧ r ≠ q)
    set P := ∏ r ∈ S_P, r
    have hP_sq : Squarefree P := by
      have haux : ∀ T : Finset ℕ, (∀ r ∈ T, r.Prime) → Squarefree (∏ r ∈ T, r) := by
        intro T
        induction T using Finset.induction_on with
        | empty => intro _; simp
        | @insert r T hrT ih =>
          intro hT
          rw [Finset.prod_insert hrT]
          have hrp : r.Prime := hT r (Finset.mem_insert_self r T)
          have hTsq : Squarefree (∏ t ∈ T, t) := ih fun t ht => hT t (Finset.mem_insert_of_mem ht)
          have hcop : r.Coprime (∏ t ∈ T, t) := by
            refine hrp.coprime_iff_not_dvd.mpr fun hdvd => ?_
            obtain ⟨t, htT, hrt⟩ := (hrp.prime.dvd_finsetProd_iff id).mp hdvd
            have htp : t.Prime := hT t (Finset.mem_insert_of_mem htT)
            exact hrT ((Nat.prime_dvd_prime_iff_eq hrp htp).mp hrt ▸ htT)
          exact Nat.squarefree_mul_iff.mpr ⟨hcop, hrp.squarefree, hTsq⟩
      exact haux S_P fun r hr => (Finset.mem_filter.mp hr).2.1
    have hq_cop_P : q.Coprime P := by
      refine hq.coprime_iff_not_dvd.mpr fun hdvd => ?_
      obtain ⟨r, hrS, hqr⟩ := (hq.prime.dvd_finsetProd_iff id).mp hdvd
      rcases Finset.mem_filter.mp hrS with ⟨_, hrp, hrneq⟩
      exact hrneq ((Nat.prime_dvd_prime_iff_eq hq hrp).mp hqr).symm
    let s : BoundingSieve := {
      support := (Finset.Icc 1 N).image (fun m => q * m + 1)
      prodPrimes := P
      prodPrimes_squarefree := hP_sq
      weights := fun _ => 1
      weights_nonneg := fun _ => zero_le_one
      totalMass := (N : ℝ)
      nu := invArith
      nu_mult := invArith_isMultiplicative
      nu_pos_of_prime := fun p hp _ => by
        simp only [invArith, ArithmeticFunction.coe_mk, hp.ne_zero, ↓reduceIte]
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
        positivity
      nu_lt_one_of_prime := fun p hp _ => by
        simp only [invArith, ArithmeticFunction.coe_mk, hp.ne_zero, ↓reduceIte]
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
        exact inv_lt_one_of_one_lt₀ (by linarith)
    }
    have hrem : ∀ d, d ∣ s.prodPrimes → |s.rem d| ≤ 1 := by
      intro d hd
      have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hd
      have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
      have hcop_d : q.Coprime d := hq_cop_P.coprime_dvd_right hd
      have hmult : s.multSum d =
          ((((Finset.Icc 1 N).image (fun m => q * m + 1)).filter (fun n => d ∣ n)).card : ℝ) := by
        simp [s, BoundingSieve.multSum]
      have hnuN : s.nu d * s.totalMass = (N : ℝ) / (d : ℝ) := by
        simp [s, invArith, hd0, div_eq_mul_inv, mul_comm]
      rw [BoundingSieve.rem, hmult, hnuN]
      exact abs_ap_mult_sub_le_one hq.pos hd1 hcop_d
    have hsift_le := siftedSum_le_selberg_of_rem_le_one s hz1 hrem
    have hselb_term :
        ∀ l, l ∣ P → s.selbergTerms l = ∏ p ∈ l.primeFactors, (1 / ((p : ℝ) - 1)) := by
      intro l hl
      have hlsq : Squarefree l := hP_sq.squarefree_of_dvd hl
      rw [s.selbergTerms_apply, ← s.prod_primeFactors_nu hl, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
      simp only [s, invArith, ArithmeticFunction.coe_mk, hpp.ne_zero, ↓reduceIte]
      have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
      have hp0 : (p : ℝ) ≠ 0 := by linarith
      field_simp
    have hselb_ge : ((q : ℝ) - 1) / (q : ℝ) * Real.log ((z : ℝ) + 1) ≤ selbergSum s z := by
      have hrad_part :
          (∑ n ∈ (Finset.Icc 1 z).filter (fun n => ¬(q ∣ n)), (1 / (n : ℝ))) ≤ selbergSum s z := by
        let rad : ℕ → ℕ := fun n => ∏ r ∈ n.primeFactors, r
        have hmaps : ∀ n ∈ (Finset.Icc 1 z).filter (fun n => ¬(q ∣ n)),
            rad n ∈ P.divisors.filter (· ≤ z) := by
          intro n hn
          rcases Finset.mem_filter.mp hn with ⟨hnI, hqn⟩
          rcases Finset.mem_Icc.mp hnI with ⟨hn1, hnz⟩
          have hsub_S : n.primeFactors ⊆ S_P := by
            intro r hr
            have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
            have hrn : r ∣ n := Nat.dvd_of_mem_primeFactors hr
            have hrle : r ≤ z := (Nat.le_of_dvd (by omega) hrn).trans hnz
            have hrneq : r ≠ q := fun h => hqn (h ▸ hrn)
            exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hrp.two_le, hrle⟩, hrp, hrneq⟩
          have hrad_dvd_P : rad n ∣ P := Finset.prod_dvd_prod_of_subset _ _ _ hsub_S
          have hrad_dvd_n : rad n ∣ n := Nat.prod_primeFactors_dvd n
          exact Finset.mem_filter.mpr
            ⟨Nat.mem_divisors.mpr ⟨hrad_dvd_P, hP_sq.ne_zero⟩,
              (Nat.le_of_dvd (by omega) hrad_dvd_n).trans hnz⟩
        have hfib : (∑ n ∈ (Finset.Icc 1 z).filter (fun n => ¬(q ∣ n)), (1 / (n : ℝ))) =
            ∑ l ∈ P.divisors.filter (· ≤ z),
              ∑ n ∈ ((Finset.Icc 1 z).filter (fun n => ¬(q ∣ n))).filter (fun n => rad n = l),
                (1 / (n : ℝ)) :=
          (Finset.sum_fiberwise_of_maps_to hmaps _).symm
        rw [hfib, selbergSum]
        refine Finset.sum_le_sum fun l hl => ?_
        have hlP : l ∣ P := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hl).1
        have hlsq : Squarefree l := hP_sq.squarefree_of_dvd hlP
        rw [hselb_term l hlP]
        have hsub_fib :
            ((Finset.Icc 1 z).filter (fun n => ¬(q ∣ n))).filter (fun n => rad n = l) ⊆
              (Finset.Icc 1 z).filter (fun n => n.primeFactors = l.primeFactors) := by
          intro n hn
          rcases Finset.mem_filter.mp hn with ⟨hn1, hrad⟩
          rcases Finset.mem_filter.mp hn1 with ⟨hnI, _⟩
          refine Finset.mem_filter.mpr ⟨hnI, ?_⟩
          have hrad_pf : (rad n).primeFactors = n.primeFactors := by
            ext r
            rw [Nat.mem_primeFactors, Nat.mem_primeFactors]
            have hrad0 : rad n ≠ 0 := by
              rw [hrad]; exact hlsq.ne_zero
            constructor
            · rintro ⟨hrp, hrr, _⟩
              obtain ⟨t, ht, hrt⟩ := (hrp.prime.dvd_finsetProd_iff id).mp hrr
              have htp : t.Prime := Nat.prime_of_mem_primeFactors ht
              have heq : r = t := (Nat.prime_dvd_prime_iff_eq hrp htp).mp hrt
              exact ⟨hrp, heq ▸ Nat.dvd_of_mem_primeFactors ht,
                by have := (Finset.mem_Icc.mp hnI).1; omega⟩
            · rintro ⟨hrp, hrn, hn0⟩
              exact ⟨hrp, Finset.dvd_prod_of_mem _
                (Nat.mem_primeFactors.mpr ⟨hrp, hrn, hn0⟩), hrad0⟩
          rw [← hrad_pf, hrad]
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub_fib fun _ _ _ => by positivity).trans
          (sum_inv_primeFactors_eq_le l.primeFactors
            (fun r hr => Nat.prime_of_mem_primeFactors hr) z)
      exact (harmonic_not_dvd_ge hq.two_le).trans hrad_part
    have hcard_split :
        (((Finset.range x).filter fun p : ℕ => p.Prime ∧ q ∣ (p - 1)).card : ℝ) ≤
          (z : ℝ) + s.siftedSum := by
      set B := (Finset.range x).filter fun p : ℕ => p.Prime ∧ q ∣ (p - 1)
      have hsub : B ⊆ Finset.Icc 1 z ∪ s.support.filter (fun n => P.Coprime n) := by
        intro p hp
        rw [Finset.mem_union]
        by_cases hpz : p ≤ z
        · left
          exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hp).2.1.pos, hpz⟩
        · right
          refine Finset.mem_filter.mpr ⟨hmap_sub hp, ?_⟩
          have hpp : p.Prime := (Finset.mem_filter.mp hp).2.1
          refine (hpp.coprime_iff_not_dvd.mpr fun hpdvd => ?_).symm
          obtain ⟨r, hrS, hpr⟩ := (hpp.prime.dvd_finsetProd_iff id).mp hpdvd
          rcases Finset.mem_filter.mp hrS with ⟨hrI, hrp, _⟩
          have heq : p = r := (Nat.prime_dvd_prime_iff_eq hpp hrp).mp hpr
          have := (Finset.mem_Icc.mp hrI).2
          omega
      have hsift_card : s.siftedSum = ((s.support.filter (fun n => P.Coprime n)).card : ℝ) := by
        simp [s, BoundingSieve.siftedSum]
      rw [hsift_card]
      have hnat : B.card ≤ z + (s.support.filter (fun n => P.Coprime n)).card := by
        calc B.card ≤ (Finset.Icc 1 z ∪ s.support.filter (fun n => P.Coprime n)).card :=
              Finset.card_le_card hsub
          _ ≤ (Finset.Icc 1 z).card + (s.support.filter (fun n => P.Coprime n)).card :=
              Finset.card_union_le _ _
          _ = z + (s.support.filter (fun n => P.Coprime n)).card := by simp
      exact_mod_cast hnat
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
    have hlogz : (1 / 3 : ℝ) * Real.log (N : ℝ) ≤ Real.log ((z : ℝ) + 1) := by
      have h1 : Real.log ((N : ℝ) ^ (1 / 3 : ℝ)) ≤ Real.log ((z : ℝ) + 1) :=
        Real.log_le_log (by positivity) hz_gt.le
      rw [Real.log_rpow hNpos] at h1
      linarith
    have hselb_logN : ((q : ℝ) - 1) / (3 * (q : ℝ)) * Real.log (N : ℝ) ≤ selbergSum s z := by
      calc ((q : ℝ) - 1) / (3 * (q : ℝ)) * Real.log (N : ℝ)
          = ((q : ℝ) - 1) / (q : ℝ) * ((1 / 3 : ℝ) * Real.log (N : ℝ)) := by ring
        _ ≤ ((q : ℝ) - 1) / (q : ℝ) * Real.log ((z : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left hlogz (by positivity)
        _ ≤ selbergSum s z := hselb_ge
    have hlogN_ge : (1 / 2 : ℝ) * Real.log ((x : ℝ) / (q : ℝ)) ≤ Real.log (N : ℝ) := by
      have hxq_le_N2 : (x : ℝ) / (q : ℝ) ≤ (N : ℝ) ^ 2 := by
        have hdiv : q * N + (x - 1) % q = x - 1 := Nat.div_add_mod (x - 1) q
        have hmod : (x - 1) % q < q := Nat.mod_lt (x - 1) hq.pos
        have h1 : x - 1 < q * (N + 1) := by nlinarith
        have hx_le : x ≤ q * (N + 1) := by omega
        have h2 : (x : ℝ) ≤ (q : ℝ) * ((N : ℝ) + 2) := by
          have : x ≤ q * (N + 2) := by nlinarith [hq.two_le]
          exact_mod_cast this
        rw [div_le_iff₀ hqpos]
        nlinarith
      have hlog := Real.log_le_log (by positivity) hxq_le_N2
      rw [Real.log_pow] at hlog
      push_cast at hlog
      linarith
    have hmain_le : (N : ℝ) / selbergSum s z ≤
        6 * (x : ℝ) / (((q : ℝ) - 1) * Real.log ((x : ℝ) / (q : ℝ))) := by
      have hden_pos : 0 < ((q : ℝ) - 1) / (3 * (q : ℝ)) * Real.log (N : ℝ) := by positivity
      calc (N : ℝ) / selbergSum s z
          ≤ (N : ℝ) / (((q : ℝ) - 1) / (3 * (q : ℝ)) * Real.log (N : ℝ)) :=
            div_le_div_of_nonneg_left hNpos.le hden_pos hselb_logN
        _ = 3 * ((N : ℝ) * (q : ℝ)) / (((q : ℝ) - 1) * Real.log (N : ℝ)) := by field_simp
        _ ≤ 3 * (x : ℝ) / (((q : ℝ) - 1) * ((1 / 2 : ℝ) * Real.log ((x : ℝ) / (q : ℝ)))) := by
            refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
            · have hNq : (N : ℝ) * (q : ℝ) ≤ (x : ℝ) := by
                have := (Nat.div_mul_le_self (x - 1) q).trans (Nat.sub_le x 1)
                exact_mod_cast this
              linarith
            · exact mul_le_mul_of_nonneg_left hlogN_ge hq1pos.le
        _ = 6 * (x : ℝ) / (((q : ℝ) - 1) * Real.log ((x : ℝ) / (q : ℝ))) := by field_simp; ring
    have herr_le : (z : ℝ) + (z : ℝ) ^ 2 ≤
        12 * (x : ℝ) / (((q : ℝ) - 1) * Real.log ((x : ℝ) / (q : ℝ))) := by
      have hz_sq_ge : (z : ℝ) ≤ (z : ℝ) ^ 2 := by
        have hzR : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz1
        nlinarith
      have hlog_le_rpow : Real.log (N : ℝ) ≤ 3 * (N : ℝ) ^ (1 / 3 : ℝ) := by
        have h1 : Real.log ((N : ℝ) ^ (1 / 3 : ℝ)) ≤ (N : ℝ) ^ (1 / 3 : ℝ) :=
          Real.log_le_self (by positivity)
        rw [Real.log_rpow hNpos] at h1
        linarith
      have hcube : (N : ℝ) ^ (1 / 3 : ℝ) * ((N : ℝ) ^ (1 / 3 : ℝ)) ^ 2 = (N : ℝ) := by
        rw [sq, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
        norm_num
      have hz2_le : (z : ℝ) ^ 2 ≤ 3 * (N : ℝ) / Real.log (N : ℝ) := by
        rw [le_div_iff₀ hlogN_pos]
        have hz2_r : (z : ℝ) ^ 2 ≤ ((N : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by gcongr
        calc (z : ℝ) ^ 2 * Real.log (N : ℝ)
            ≤ ((N : ℝ) ^ (1 / 3 : ℝ)) ^ 2 * (3 * (N : ℝ) ^ (1 / 3 : ℝ)) :=
              mul_le_mul hz2_r hlog_le_rpow hlogN_pos.le (by positivity)
          _ = 3 * ((N : ℝ) ^ (1 / 3 : ℝ) * ((N : ℝ) ^ (1 / 3 : ℝ)) ^ 2) := by ring
          _ = 3 * (N : ℝ) := by rw [hcube]
      have h6N : 6 * (N : ℝ) / Real.log (N : ℝ) ≤
          12 * (x : ℝ) / (((q : ℝ) - 1) * Real.log ((x : ℝ) / (q : ℝ))) := by
        have hN_le_xq1 : (N : ℝ) ≤ (x : ℝ) / ((q : ℝ) - 1) :=
          hN_le_xq.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg x) hq1pos (by linarith))
        calc 6 * (N : ℝ) / Real.log (N : ℝ)
            ≤ 6 * ((x : ℝ) / ((q : ℝ) - 1)) / ((1 / 2 : ℝ) * Real.log ((x : ℝ) / (q : ℝ))) :=
              div_le_div₀ (by positivity) (by linarith) (by positivity) hlogN_ge
          _ = 12 * (x : ℝ) / (((q : ℝ) - 1) * Real.log ((x : ℝ) / (q : ℝ))) := by field_simp; ring
      have h23 : 2 * (3 * (N : ℝ) / Real.log (N : ℝ)) = 6 * (N : ℝ) / Real.log (N : ℝ) := by ring
      linarith
    calc (((Finset.range x).filter fun p : ℕ => p.Prime ∧ q ∣ (p - 1)).card : ℝ)
        ≤ (z : ℝ) + s.siftedSum := hcard_split
      _ ≤ (z : ℝ) + ((N : ℝ) / selbergSum s z + (z : ℝ) ^ 2) := by
          have : s.totalMass = (N : ℝ) := rfl
          linarith
      _ = (N : ℝ) / selbergSum s z + ((z : ℝ) + (z : ℝ) ^ 2) := by ring
      _ ≤ 6 * (x : ℝ) / (((q : ℝ) - 1) * Real.log ((x : ℝ) / (q : ℝ))) +
          12 * (x : ℝ) / (((q : ℝ) - 1) * Real.log ((x : ℝ) / (q : ℝ))) :=
          add_le_add hmain_le herr_le
      _ = 18 * (x : ℝ) / (((q : ℝ) - 1) * Real.log ((x : ℝ) / (q : ℝ))) := by ring

/-! ### Part 4: Dyadic Chebyshev prime-reciprocal bound and Hooley's Range 3 (`middleRange`) -/

private lemma card_primes_Icc_le_five {M : ℕ} (hM : 4 ≤ M) :
    (((Finset.Icc 1 M).filter Nat.Prime).card : ℝ) ≤ 5 * (M : ℝ) / Real.log (M : ℝ) := by
  have hcard : ((Finset.Icc 1 M).filter Nat.Prime).card ≤ Nat.primeCounting M := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    refine Finset.card_le_card fun p hp => ?_
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hp ⊢
    exact ⟨by omega, hp.2⟩
  have hMR : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hlogM : 0 < Real.log (M : ℝ) := Real.log_pos (by linarith)
  have hle := Chebyshev.pi_le_log4_mul_div (x := (M : ℝ)) (by linarith)
  rw [Nat.floor_natCast, Real.log_sqrt (by linarith)] at hle
  have hlog4 : Real.log 4 < 1.4 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith [Real.log_two_lt_d9]
  have hsqrt_le : Real.sqrt (M : ℝ) ≤ 2 * (M : ℝ) / Real.log (M : ℝ) := by
    rw [le_div_iff₀ hlogM]
    have h1 : Real.log (Real.sqrt (M : ℝ)) ≤ Real.sqrt (M : ℝ) :=
      Real.log_le_self (Real.sqrt_nonneg _)
    rw [Real.log_sqrt (by linarith)] at h1
    have hsq : Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ) = (M : ℝ) := Real.mul_self_sqrt (by linarith)
    nlinarith [Real.sqrt_nonneg (M : ℝ)]
  have hmain : Real.log 4 * (M : ℝ) / (Real.log (M : ℝ) / 2) ≤ 3 * (M : ℝ) / Real.log (M : ℝ) := by
    rw [div_div_eq_mul_div, mul_comm (Real.log 4 * (M : ℝ)) 2, ← mul_assoc]
    exact div_le_div_of_nonneg_right (by nlinarith) hlogM.le
  calc (((Finset.Icc 1 M).filter Nat.Prime).card : ℝ)
      ≤ (Nat.primeCounting M : ℝ) := by exact_mod_cast hcard
    _ ≤ Real.log 4 * (M : ℝ) / (Real.log (M : ℝ) / 2) + Real.sqrt (M : ℝ) := hle
    _ ≤ 3 * (M : ℝ) / Real.log (M : ℝ) + 2 * (M : ℝ) / Real.log (M : ℝ) := add_le_add hmain hsqrt_le
    _ = 5 * (M : ℝ) / Real.log (M : ℝ) := by ring

private lemma sum_biUnion_le_sum_sum {α β : Type*} [DecidableEq β] (s : Finset α)
    (t : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    (∑ b ∈ s.biUnion t, f b) ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert has]
    have hunion : (∑ b ∈ t a ∪ s.biUnion t, f b) ≤
        (∑ b ∈ t a, f b) + ∑ b ∈ s.biUnion t, f b := by
      have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have hinter : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg fun b _ => hf b
      linarith
    linarith

private lemma sum_inv_primes_Ioc_dyadic_le {M N : ℕ} (hM : 4 ≤ M) (_hMN : M ≤ N) :
    (∑ q ∈ (Finset.Ioc M N).filter Nat.Prime, (1 / (q : ℝ))) ≤
      10 * ((Nat.log 2 (N / M) : ℝ) + 1) / Real.log (M : ℝ) := by
  set K := Nat.log 2 (N / M) + 1
  have hMR : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hlogM : 0 < Real.log (M : ℝ) := Real.log_pos (by linarith)
  have hcov : (Finset.Ioc M N).filter Nat.Prime ⊆
      (Finset.range K).biUnion
        (fun j => (Finset.Ioc (M * 2 ^ j) (M * 2 ^ (j + 1))).filter Nat.Prime) := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hqI, hqp⟩
    rcases Finset.mem_Ioc.mp hqI with ⟨hMq, hqN⟩
    have hqM_pos : 1 ≤ (q - 1) / M := (Nat.le_div_iff_mul_le (by omega : 0 < M)).mpr (by omega)
    set j := Nat.log 2 ((q - 1) / M)
    have hj_le : 2 ^ j ≤ (q - 1) / M := Nat.pow_log_le_self 2 (by omega)
    have hj_gt : (q - 1) / M < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have hj_lt_K : j < K := by
      have h1 : (q - 1) / M ≤ N / M := Nat.div_le_div_right (by omega)
      have h2 : j ≤ Nat.log 2 (N / M) := Nat.log_mono_right h1
      omega
    have hlo : M * 2 ^ j < q := by
      have h1 : M * ((q - 1) / M) ≤ q - 1 := Nat.mul_div_le (q - 1) M
      have h2 : M * 2 ^ j ≤ M * ((q - 1) / M) := Nat.mul_le_mul_left M hj_le
      omega
    have hhi : q ≤ M * 2 ^ (j + 1) := by
      have h1 : q - 1 < M * ((q - 1) / M + 1) := by
        have := Nat.div_add_mod (q - 1) M
        have := Nat.mod_lt (q - 1) (show 0 < M by omega)
        nlinarith
      have h2 : (q - 1) / M + 1 ≤ 2 ^ (j + 1) := by omega
      have h3 : M * ((q - 1) / M + 1) ≤ M * 2 ^ (j + 1) := Nat.mul_le_mul_left M h2
      omega
    rw [Finset.mem_biUnion]
    exact ⟨j, Finset.mem_range.mpr hj_lt_K,
      Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hlo, hhi⟩, hqp⟩⟩
  have hblock : ∀ j ∈ Finset.range K,
      (∑ q ∈ (Finset.Ioc (M * 2 ^ j) (M * 2 ^ (j + 1))).filter Nat.Prime, (1 / (q : ℝ))) ≤
        10 / Real.log (M : ℝ) := by
    intro j _
    set A := M * 2 ^ j
    have hA4 : 4 ≤ A := by
      calc 4 ≤ M := hM
        _ = M * 1 := (mul_one M).symm
        _ ≤ M * 2 ^ j := Nat.mul_le_mul_left M (Nat.one_le_pow j 2 (by norm_num))
    have hAR : (4 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA4
    have h2A4 : 4 ≤ 2 * A := by omega
    have hsub : (Finset.Ioc A (M * 2 ^ (j + 1))).filter Nat.Prime ⊆
        (Finset.Icc 1 (2 * A)).filter Nat.Prime := by
      intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hqI, hqp⟩
      rcases Finset.mem_Ioc.mp hqI with ⟨hAq, hq2A⟩
      have heq : M * 2 ^ (j + 1) = 2 * A := by dsimp only [A]; ring
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hqp.pos, by omega⟩, hqp⟩
    have hcard : (((Finset.Ioc A (M * 2 ^ (j + 1))).filter Nat.Prime).card : ℝ) ≤
        5 * ((2 * A : ℕ) : ℝ) / Real.log ((2 * A : ℕ) : ℝ) :=
      (show _ ≤ (((Finset.Icc 1 (2 * A)).filter Nat.Prime).card : ℝ) by
        exact_mod_cast Finset.card_le_card hsub).trans (card_primes_Icc_le_five h2A4)
    have hlog_ge : Real.log (M : ℝ) ≤ Real.log ((2 * A : ℕ) : ℝ) := by
      refine Real.log_le_log (by linarith) ?_
      have : M ≤ 2 * A := by
        calc M ≤ A := Nat.le_mul_of_pos_right M (pow_pos (by norm_num) j)
          _ ≤ 2 * A := by omega
      exact_mod_cast this
    calc (∑ q ∈ (Finset.Ioc A (M * 2 ^ (j + 1))).filter Nat.Prime, (1 / (q : ℝ)))
        ≤ ∑ _q ∈ (Finset.Ioc A (M * 2 ^ (j + 1))).filter Nat.Prime, (1 / (A : ℝ)) := by
          refine Finset.sum_le_sum fun q hq => ?_
          have hAq : A < q := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1
          exact one_div_le_one_div_of_le (by linarith) (by exact_mod_cast hAq.le)
      _ = (((Finset.Ioc A (M * 2 ^ (j + 1))).filter Nat.Prime).card : ℝ) * (1 / (A : ℝ)) := by simp
      _ ≤ (5 * ((2 * A : ℕ) : ℝ) / Real.log ((2 * A : ℕ) : ℝ)) * (1 / (A : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ (5 * ((2 * A : ℕ) : ℝ) / Real.log (M : ℝ)) * (1 / (A : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact div_le_div_of_nonneg_left (by positivity) hlogM hlog_ge
      _ = 10 / Real.log (M : ℝ) := by
          push_cast; field_simp; ring
  calc (∑ q ∈ (Finset.Ioc M N).filter Nat.Prime, (1 / (q : ℝ)))
      ≤ ∑ q ∈ (Finset.range K).biUnion
          (fun j => (Finset.Ioc (M * 2 ^ j) (M * 2 ^ (j + 1))).filter Nat.Prime), (1 / (q : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ => by positivity
    _ ≤ ∑ j ∈ Finset.range K,
          ∑ q ∈ (Finset.Ioc (M * 2 ^ j) (M * 2 ^ (j + 1))).filter Nat.Prime, (1 / (q : ℝ)) :=
        sum_biUnion_le_sum_sum _ _ _ (fun _ => by positivity)
    _ ≤ ∑ _j ∈ Finset.range K, (10 / Real.log (M : ℝ)) := Finset.sum_le_sum hblock
    _ = (K : ℝ) * (10 / Real.log (M : ℝ)) := by simp
    _ = 10 * ((Nat.log 2 (N / M) : ℝ) + 1) / Real.log (M : ℝ) := by
        simp only [K, Nat.cast_add, Nat.cast_one]; ring

private lemma primeCountLt_ge_chebyshev_bt :
    ∀ᶠ x : ℕ in atTop, (1 / 4 : ℝ) * (x : ℝ) / Real.log (x : ℝ) ≤ (primeCountLt x : ℝ) := by
  have hlog_div : Tendsto (fun x : ℕ => Real.log (x : ℝ) / (x : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => Real.log x / x ^ (1 : ℝ)) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
    simpa [Function.comp_def, Real.rpow_one] using h1.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 100,
    hlog_div.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 0.1))] with x hx hrat
  have hxR : (100 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hxm1 : (99 : ℝ) ≤ ((x - 1 : ℕ) : ℝ) := by exact_mod_cast (show 99 ≤ x - 1 by omega)
  have hlog_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by linarith)
  have hlogm_pos : 0 < Real.log ((x - 1 : ℕ) : ℝ) := Real.log_pos (by linarith)
  have hlog_le : Real.log ((x - 1 : ℕ) : ℝ) ≤ Real.log (x : ℝ) :=
    Real.log_le_log (by linarith) (by exact_mod_cast Nat.sub_le x 1)
  have hge := Chebyshev.pi_ge (x - 1)
  have hpi_eq : primeCountLt x = Nat.primeCounting (x - 1) := by
    unfold primeCountLt
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range,
      Nat.sub_add_cancel (by omega : 1 ≤ x)]
  rw [← hpi_eq] at hge
  have hsub_add : (((x - 1 : ℕ) : ℝ) + 1) = (x : ℝ) := by
    exact_mod_cast (show (x - 1) + 1 = x by omega)
  rw [hsub_add] at hge
  have hlogx_le : Real.log (x : ℝ) ≤ 0.1 * (x : ℝ) :=
    le_of_lt ((div_lt_iff₀ (by linarith : (0 : ℝ) < x)).mp hrat)
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hnum : (1 / 4 : ℝ) * (x : ℝ) ≤ ((x - 1 : ℕ) : ℝ) * Real.log 2 - Real.log (x : ℝ) := by
    have hx_sub : ((x - 1 : ℕ) : ℝ) = (x : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hx_sub]; nlinarith
  calc (1 / 4 : ℝ) * (x : ℝ) / Real.log (x : ℝ)
      ≤ (1 / 4 : ℝ) * (x : ℝ) / Real.log ((x - 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hlogm_pos hlog_le
    _ ≤ (((x - 1 : ℕ) : ℝ) * Real.log 2 - Real.log (x : ℝ)) / Real.log ((x - 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right hnum hlogm_pos.le
    _ ≤ (primeCountLt x : ℝ) := hge

/-- **Hooley Range 3 (`middleRange_sum_tendsto_zero`)**: the middle prime range
`(√x / (log x)², √x · log x]` contributes `o(π(x))` unconditionally via Brun–Titchmarsh. -/
theorem middleRange_sum_tendsto_zero (a : ℤ) :
    Tendsto (fun x : ℕ =>
      (∑ q ∈ (Finset.Ioc ⌊Real.sqrt (x : ℝ) / (Real.log (x : ℝ)) ^ 2⌋₊
        ⌊Real.sqrt (x : ℝ) * Real.log (x : ℝ)⌋₊).filter Nat.Prime,
        (splitCount a q x : ℝ)) / (primeCountLt x : ℝ))
      atTop (𝓝 0) := by
  obtain ⟨C, hC, hBT⟩ := brun_titchmarsh_prime_mod_one
  have hlog_inf : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinv_log : Tendsto (fun x : ℕ => (1 : ℝ) / Real.log (x : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog_inf
  have hloglog :
      Tendsto (fun x : ℕ => Real.log (Real.log (x : ℝ)) / Real.log (x : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun y : ℝ => Real.log y / y) atTop (𝓝 0) := by
      simpa [Real.rpow_one] using
        (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
    exact h1.comp hlog_inf
  have hlog_over_x14 :
      Tendsto (fun x : ℕ => Real.log (x : ℝ) / (x : ℝ) ^ (1 / 4 : ℝ)) atTop (𝓝 0) := by
    have h1 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero
    exact h1.comp tendsto_natCast_atTop_atTop
  have hlog2_over_x14 :
      Tendsto (fun x : ℕ => (Real.log (x : ℝ)) ^ 2 / (x : ℝ) ^ (1 / 4 : ℝ)) atTop (𝓝 0) := by
    have h1 := (isLittleO_log_rpow_rpow_atTop (2 : ℝ)
      (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero
    refine (h1.comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with x _
    simp
  have hdom : Tendsto (fun x : ℕ =>
      (1280 * C) * (6 * (Real.log (Real.log (x : ℝ)) / Real.log (x : ℝ)) +
        5 * (1 / Real.log (x : ℝ)))) atTop (𝓝 0) := by
    simpa using ((hloglog.const_mul 6).add (hinv_log.const_mul 5)).const_mul (1280 * C)
  refine squeeze_zero' ?_ ?_ hdom
  · filter_upwards [eventually_ge_atTop 2] with x _
    exact div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · filter_upwards [eventually_ge_atTop 1000, primeCountLt_ge_chebyshev_bt,
      hlog_inf.eventually_ge_atTop 8,
      hlog_over_x14.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      hlog2_over_x14.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
      with x hx hpi hlog8 hrat1 hrat2
    have hxR : (1000 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    have hxpos : (0 : ℝ) < (x : ℝ) := by linarith
    have hlog_pos : 0 < Real.log (x : ℝ) := by linarith
    set ξ₂ := Real.sqrt (x : ℝ) / (Real.log (x : ℝ)) ^ 2
    set ξ₃ := Real.sqrt (x : ℝ) * Real.log (x : ℝ)
    set m₂ := ⌊ξ₂⌋₊
    set m₃ := ⌊ξ₃⌋₊
    have hx14_pos : 0 < (x : ℝ) ^ (1 / 4 : ℝ) := by positivity
    have hx14_sq : (x : ℝ) ^ (1 / 4 : ℝ) * (x : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt (x : ℝ) := by
      rw [← Real.rpow_add hxpos, show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
    have hx14_ge : (5 : ℝ) ≤ (x : ℝ) ^ (1 / 4 : ℝ) := by
      have h5 : (5 : ℝ) ^ (4 : ℕ) = 625 := by norm_num
      have h1 : (5 : ℝ) = (625 : ℝ) ^ (1 / 4 : ℝ) := by
        rw [← h5, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5)]; norm_num
      rw [h1]
      exact Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
    have hxi2_ge : 2 * (x : ℝ) ^ (1 / 4 : ℝ) ≤ ξ₂ := by
      have h1 : (Real.log (x : ℝ)) ^ 2 < (1 / 2 : ℝ) * (x : ℝ) ^ (1 / 4 : ℝ) :=
        (div_lt_iff₀ hx14_pos).mp hrat2
      rw [show ξ₂ = Real.sqrt (x : ℝ) / (Real.log (x : ℝ)) ^ 2 from rfl,
        le_div_iff₀ (by positivity)]
      nlinarith [hx14_sq]
    have hm₂_ge_rpow : (x : ℝ) ^ (1 / 4 : ℝ) ≤ (m₂ : ℝ) := by
      have hfl : ξ₂ - 1 < (m₂ : ℝ) := Nat.sub_one_lt_floor ξ₂
      linarith
    have hm₂_ge4 : 4 ≤ m₂ := Nat.le_floor (by norm_num; linarith)
    have hxi3_le : ξ₃ ≤ (1 / 2 : ℝ) * ((x : ℝ) ^ (3 / 4 : ℝ)) := by
      have h1 : Real.log (x : ℝ) < (1 / 2 : ℝ) * (x : ℝ) ^ (1 / 4 : ℝ) :=
        (div_lt_iff₀ hx14_pos).mp hrat1
      have h34 : Real.sqrt (x : ℝ) * (x : ℝ) ^ (1 / 4 : ℝ) = (x : ℝ) ^ (3 / 4 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hxpos]; norm_num
      have : ξ₃ = Real.sqrt (x : ℝ) * Real.log (x : ℝ) := rfl
      nlinarith [Real.sqrt_nonneg (x : ℝ)]
    have hm₂_le_m₃ : m₂ ≤ m₃ := by
      refine Nat.floor_mono ?_
      have h1 : (1 : ℝ) ≤ (Real.log (x : ℝ)) ^ 2 := by nlinarith
      have h2 : ξ₂ ≤ Real.sqrt (x : ℝ) := div_le_self (Real.sqrt_nonneg _) h1
      have h3 : Real.sqrt (x : ℝ) ≤ ξ₃ := by
        have : ξ₃ = Real.sqrt (x : ℝ) * Real.log (x : ℝ) := rfl
        nlinarith [Real.sqrt_nonneg (x : ℝ)]
      linarith
    have hlog_m₂ : (1 / 4 : ℝ) * Real.log (x : ℝ) ≤ Real.log (m₂ : ℝ) := by
      have h1 := Real.log_le_log hx14_pos hm₂_ge_rpow
      rwa [Real.log_rpow hxpos] at h1
    have hsplit_le : ∀ q ∈ (Finset.Ioc m₂ m₃).filter Nat.Prime,
        (splitCount a q x : ℝ) ≤ (8 * C * (x : ℝ) / Real.log (x : ℝ)) * (1 / (q : ℝ)) := by
      intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hqI, hqp⟩
      rcases Finset.mem_Ioc.mp hqI with ⟨_, hqm₃⟩
      have hqR_le : (q : ℝ) ≤ (1 / 2 : ℝ) * (x : ℝ) ^ (3 / 4 : ℝ) :=
        (show (q : ℝ) ≤ (m₃ : ℝ) by exact_mod_cast hqm₃).trans
          ((Nat.floor_le (by positivity)).trans hxi3_le)
      have hx34_le_x : (x : ℝ) ^ (3 / 4 : ℝ) ≤ (x : ℝ) := by
        calc (x : ℝ) ^ (3 / 4 : ℝ) ≤ (x : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          _ = (x : ℝ) := Real.rpow_one _
      have h2qx : 2 * q ≤ x := by
        have : (2 * q : ℝ) ≤ (x : ℝ) := by linarith
        exact_mod_cast this
      have hcard_le : (splitCount a q x : ℝ) ≤
          (((Finset.range x).filter fun p : ℕ => p.Prime ∧ q ∣ (p - 1)).card : ℝ) := by
        classical
        unfold splitCount
        refine Nat.cast_le.mpr (Finset.card_le_card fun p hp => ?_)
        rcases Finset.mem_filter.mp hp with ⟨hpx, hpp, _, hqd, _⟩
        exact Finset.mem_filter.mpr ⟨hpx, hpp, hqd⟩
      have hbt := hBT q x hqp h2qx
      have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqp.two_le
      have hq1_ge : (q : ℝ) / 2 ≤ (q : ℝ) - 1 := by linarith
      have hxq_ge : (x : ℝ) ^ (1 / 4 : ℝ) ≤ (x : ℝ) / (q : ℝ) := by
        rw [le_div_iff₀ (by linarith : (0 : ℝ) < (q : ℝ))]
        have hmul : (x : ℝ) ^ (1 / 4 : ℝ) * (x : ℝ) ^ (3 / 4 : ℝ) = (x : ℝ) := by
          rw [← Real.rpow_add hxpos]; norm_num
        nlinarith [hx14_pos]
      have hlog_xq : (1 / 4 : ℝ) * Real.log (x : ℝ) ≤ Real.log ((x : ℝ) / (q : ℝ)) := by
        have h1 := Real.log_le_log hx14_pos hxq_ge
        rwa [Real.log_rpow hxpos] at h1
      have hden_le : (q : ℝ) / 2 * ((1 / 4 : ℝ) * Real.log (x : ℝ)) ≤
          ((q : ℝ) - 1) * Real.log ((x : ℝ) / (q : ℝ)) :=
        mul_le_mul hq1_ge hlog_xq (by positivity) (by linarith)
      calc (splitCount a q x : ℝ)
          ≤ C * (x : ℝ) / (((q : ℝ) - 1) * Real.log ((x : ℝ) / (q : ℝ))) := hcard_le.trans hbt
        _ ≤ C * (x : ℝ) / ((q : ℝ) / 2 * ((1 / 4 : ℝ) * Real.log (x : ℝ))) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
        _ = (8 * C * (x : ℝ) / Real.log (x : ℝ)) * (1 / (q : ℝ)) := by field_simp; ring
    have hsum_le :
        (∑ q ∈ (Finset.Ioc m₂ m₃).filter Nat.Prime, (splitCount a q x : ℝ)) ≤
          (8 * C * (x : ℝ) / Real.log (x : ℝ)) *
            (10 * ((Nat.log 2 (m₃ / m₂) : ℝ) + 1) / Real.log (m₂ : ℝ)) := by
      calc (∑ q ∈ (Finset.Ioc m₂ m₃).filter Nat.Prime, (splitCount a q x : ℝ))
          ≤ ∑ q ∈ (Finset.Ioc m₂ m₃).filter Nat.Prime,
              (8 * C * (x : ℝ) / Real.log (x : ℝ)) * (1 / (q : ℝ)) := Finset.sum_le_sum hsplit_le
        _ = (8 * C * (x : ℝ) / Real.log (x : ℝ)) *
              ∑ q ∈ (Finset.Ioc m₂ m₃).filter Nat.Prime, (1 / (q : ℝ)) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (8 * C * (x : ℝ) / Real.log (x : ℝ)) *
              (10 * ((Nat.log 2 (m₃ / m₂) : ℝ) + 1) / Real.log (m₂ : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_inv_primes_Ioc_dyadic_le hm₂_ge4 hm₂_le_m₃)
              (by positivity)
    have hnatlog_le : (Nat.log 2 (m₃ / m₂) : ℝ) + 1 ≤
        6 * Real.log (Real.log (x : ℝ)) + 5 := by
      have hratio_le : ((m₃ / m₂ : ℕ) : ℝ) ≤ 2 * (Real.log (x : ℝ)) ^ 3 := by
        have hm₂_ge_half : ξ₂ / 2 ≤ (m₂ : ℝ) := by
          have := Nat.sub_one_lt_floor ξ₂; linarith
        have hm₃_le : (m₃ : ℝ) ≤ ξ₃ := Nat.floor_le (by positivity)
        have hdiv : ((m₃ / m₂ : ℕ) : ℝ) ≤ (m₃ : ℝ) / (m₂ : ℝ) := by
          rw [le_div_iff₀ (by positivity)]
          exact_mod_cast Nat.div_mul_le_self m₃ m₂
        calc ((m₃ / m₂ : ℕ) : ℝ) ≤ (m₃ : ℝ) / (m₂ : ℝ) := hdiv
          _ ≤ ξ₃ / (ξ₂ / 2) := div_le_div₀ (by positivity) hm₃_le (by positivity) hm₂_ge_half
          _ = 2 * (Real.log (x : ℝ)) ^ 3 := by
              simp only [ξ₂, ξ₃]
              have hsq : Real.sqrt (x : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hxpos).ne'
              field_simp
      have h1 : (Nat.log 2 (m₃ / m₂) : ℝ) ≤ 2 * Real.log (2 * (Real.log (x : ℝ)) ^ 3) := by
        by_cases h0 : m₃ / m₂ = 0
        · rw [h0, Nat.log_zero_right, Nat.cast_zero]
          have : (1 : ℝ) ≤ 2 * (Real.log (x : ℝ)) ^ 3 := by nlinarith
          have := Real.log_nonneg this
          linarith
        · have hpow : (2 : ℝ) ^ (Nat.log 2 (m₃ / m₂)) ≤ 2 * (Real.log (x : ℝ)) ^ 3 :=
            (show (2 : ℝ) ^ (Nat.log 2 (m₃ / m₂)) ≤ ((m₃ / m₂ : ℕ) : ℝ) by
              exact_mod_cast Nat.pow_log_le_self 2 h0).trans hratio_le
          have hlog := Real.log_le_log (by positivity) hpow
          rw [Real.log_pow] at hlog
          have hlog2 : (0.5 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
          nlinarith
      have hlog_prod : Real.log (2 * (Real.log (x : ℝ)) ^ 3) =
          Real.log 2 + 3 * Real.log (Real.log (x : ℝ)) := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        push_cast; ring
      have hlog2_lt : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
      linarith
    have hdiv_step :
        (∑ q ∈ (Finset.Ioc m₂ m₃).filter Nat.Prime, (splitCount a q x : ℝ)) /
          (primeCountLt x : ℝ) ≤
        (8 * C * (x : ℝ) / Real.log (x : ℝ)) *
          (10 * ((Nat.log 2 (m₃ / m₂) : ℝ) + 1) / Real.log (m₂ : ℝ)) /
          ((1 / 4 : ℝ) * (x : ℝ) / Real.log (x : ℝ)) :=
      div_le_div₀ (by positivity) hsum_le (by positivity) hpi
    have hsimp : (8 * C * (x : ℝ) / Real.log (x : ℝ)) *
          (10 * ((Nat.log 2 (m₃ / m₂) : ℝ) + 1) / Real.log (m₂ : ℝ)) /
          ((1 / 4 : ℝ) * (x : ℝ) / Real.log (x : ℝ)) =
        320 * C * ((Nat.log 2 (m₃ / m₂) : ℝ) + 1) / Real.log (m₂ : ℝ) := by
      have hlogm₂_ne : Real.log (m₂ : ℝ) ≠ 0 := (lt_of_lt_of_le (by positivity) hlog_m₂).ne'
      field_simp; ring
    have hfinal : 320 * C * ((Nat.log 2 (m₃ / m₂) : ℝ) + 1) / Real.log (m₂ : ℝ) ≤
        1280 * C * (6 * (Real.log (Real.log (x : ℝ)) / Real.log (x : ℝ)) +
          5 * (1 / Real.log (x : ℝ))) := by
      have hll_nn : 0 ≤ Real.log (Real.log (x : ℝ)) := Real.log_nonneg (by linarith)
      calc 320 * C * ((Nat.log 2 (m₃ / m₂) : ℝ) + 1) / Real.log (m₂ : ℝ)
          ≤ 320 * C * (6 * Real.log (Real.log (x : ℝ)) + 5) / ((1 / 4 : ℝ) * Real.log (x : ℝ)) :=
            div_le_div₀ (by positivity) (by nlinarith) (by positivity) hlog_m₂
        _ = 1280 * C * (6 * (Real.log (Real.log (x : ℝ)) / Real.log (x : ℝ)) +
              5 * (1 / Real.log (x : ℝ))) := by field_simp; ring
    linarith

end ArtinLayerA
