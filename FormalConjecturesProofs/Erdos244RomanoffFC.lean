/-
Erdős Problem 244, variant `Romanoff`: for an integer `C > 1` the set of integers
`p + C ^ k` (`p` prime, `k ≥ 0`) has positive lower density.

Statement and the density definitions (`Set.partialDensity`, `Set.partialDensity_le_one`,
`Set.lowerDensity`) are copied verbatim from google-deepmind/formal-conjectures @ 5df6107b116f
(FormalConjectures/ErdosProblems/244.lean and FormalConjecturesForMathlib/Data/Set/Density.lean,
Apache-2.0, Copyright 2025 The Formal Conjectures Authors).

Part A is adapted from google-deepmind/formal-papers @ 642cfe61 (PaperLib/NumberTheory/Sieve/
Defs.lean, Basic.lean, LinearFormSieve.lean; Apache-2.0), trimmed to the declarations the proof
needs. It supplies the Selberg Λ² upper bound for sifted counts of integer linear forms. The names
it declares live under `BoundingSieve`, `Finset`, `Int`, `Nat`, `ArithmeticFunction`: an
integrator must deduplicate them if another module imports the same PaperLib files.
-/
module

public import Mathlib

/-!
# Romanoff's theorem (Erdős 244, integer case)

Romanoff (1934): for an integer `a ≥ 2`, the integers of the form `p + a ^ k` have positive lower
density. The proof here is the classical second-moment argument, written out from scratch (the
1934 paper was not consulted):

* Let `R = {(p, k) : p ≤ X prime, a ^ k ≤ X}`, so `#R ≍ X` and `p + a ^ k ≤ 2X`. By
  Cauchy–Schwarz, `#R ^ 2 ≤ #image · #collisions` (`card_sq_le_card_image_mul`).
* A collision with `k ≠ k'` is a prime pair `(q, q + a^min (a^d - 1))`; a Selberg Λ² sieve bound
  (`pairCount_le`, built on Part A) gives `≪ piH(h)^2 X / log^2 X` such pairs.
* `piH(a^m (a^d - 1))^2 ≤ piH(a)^2 ∏_{p ∣ a^d - 1} (1 + 8/p)`, and the average over `d ≤ K` of
  that product is bounded (`exists_sum_prod_le`, via the multiplicative order of `a` mod `p`).
* Hence `#collisions ≪ X`, so `#image ≫ X` (`exists_card_image_ge`), and the partial densities are
  eventually `≥ γ/4` (`Erdos244RomanoffFC.romanoff`).
-/

/-! ## Part A.1 (adapted from PaperLib.NumberTheory.Sieve.Defs): sifted sums, Selberg weights -/

@[expose] public section

namespace BoundingSieve

/-- Unfolding characterization of `BoundingSieve.IsUpperMoebius`. -/
@[simp, grind =]
lemma isUpperMoebius_iff {muPlus : ℕ → ℝ} :
    IsUpperMoebius muPlus ↔ ∀ n : ℕ, (if n = 1 then (1 : ℝ) else 0) ≤ ∑ d ∈ n.divisors, muPlus d :=
  Iff.rfl

end BoundingSieve

namespace Finset

section SiftedSumAndSelbergForms

variable {ι : Type*}

/-- The filtered sifted sum $S(I, a, g) := \sum_{i \in I,\, g(i) = 1} a(i)$ associated to a finite
index set $I$, real weights $a : \iota \to \mathbb{R}$, and arithmetic valuation
$g : \iota \to \mathbb{N}$. -/
def siftedSum (I : Finset ι) (a : ι → ℝ) (g : ι → ℕ) : ℝ :=
  ∑ i ∈ I with g i = 1, a i

/-- Definitional unfolding of `Finset.siftedSum` as a filtered sum. -/
lemma siftedSum_def (I : Finset ι) (a : ι → ℝ) (g : ι → ℕ) :
    I.siftedSum a g = ∑ i ∈ I with g i = 1, a i :=
  rfl

/-- Over the empty index set, `Finset.siftedSum` vanishes. -/
@[simp, grind =]
lemma siftedSum_empty (a : ι → ℝ) (g : ι → ℕ) : (∅ : Finset ι).siftedSum a g = 0 := by
  simp [siftedSum_def]

/-- At the zero weight vector `0 : ι → ℝ`, `Finset.siftedSum` vanishes. -/
@[simp, grind =]
lemma siftedSum_zero (I : Finset ι) (g : ι → ℕ) : I.siftedSum 0 g = 0 := by
  simp [siftedSum_def]

/-- For a constant weight $i \mapsto c$, `Finset.siftedSum` equals the sifted cardinality times
$c$. -/
@[simp]
lemma siftedSum_const (I : Finset ι) (c : ℝ) (g : ι → ℕ) :
    I.siftedSum (fun _ ↦ c) g = #{i ∈ I | g i = 1} * c := by
  simp [siftedSum_def]

end SiftedSumAndSelbergForms

end Finset

namespace BoundingSieve

/-- Bridge identifying `BoundingSieve.siftedSum` with `Finset.siftedSum` under the sifting valuation
$n \mapsto \gcd(P, n)$. -/
theorem siftedSum_eq_finset_siftedSum (s : BoundingSieve) :
    s.siftedSum = s.support.siftedSum s.weights (Nat.gcd s.prodPrimes) := by
  simp [BoundingSieve.siftedSum, Finset.siftedSum_def, Finset.sum_filter, Nat.Coprime]

end BoundingSieve

namespace Int

end Int

namespace Finset

section MajorMinorArcs

variable {Ω : Type*}

end MajorMinorArcs

end Finset

namespace Nat

end Nat

namespace Finset

section LargeSieveForms

variable {ι κ : Type*}

end LargeSieveForms

end Finset

end

/-! ## Part A.2 (adapted from PaperLib.NumberTheory.Sieve.Basic): the Selberg upper bound -/

@[expose] public section

namespace Nat

end Nat

namespace BoundingSieve

/-- Evaluation of `BoundingSieve.lambdaSquared` at $0$. -/
@[simp, grind =]
lemma lambdaSquared_zero (ρ : ℕ → ℝ) : lambdaSquared ρ 0 = 0 := by simp [lambdaSquared]

/-- Evaluation of `BoundingSieve.lambdaSquared` at $1$. -/
@[simp, grind =]
lemma lambdaSquared_one (ρ : ℕ → ℝ) : lambdaSquared ρ 1 = ρ 1 ^ 2 := by simp [lambdaSquared, sq]

end BoundingSieve

namespace Finset

section SiftedSumBounds

variable {ι : Type*}

end SiftedSumBounds

section SelbergQuadraticMinimization

variable {ι : Type*}

private lemma nonempty_of_sum_eq_one {D : Finset ι} {y : ι → ℝ} (hy : ∑ d ∈ D, y d = 1) :
    D.Nonempty :=
  Finset.nonempty_iff_ne_empty.mpr fun hD ↦ zero_ne_one ((hD ▸ Finset.sum_empty).symm.trans hy)

end SelbergQuadraticMinimization

end Finset

namespace ArithmeticFunction

open scoped Moebius

/-- Möbius orthogonality on divisor intervals of a squarefree integer $P$. -/
theorem sum_moebius_divisors_dvd_dvd {P l m : ℕ} (hP : Squarefree P) (hm : m ∈ P.divisors) :
    (∑ d ∈ P.divisors, if l ∣ d ∧ d ∣ m then (μ d : ℝ) else 0) =
      if m = l then (μ l : ℝ) else 0 := by
  rcases Nat.mem_divisors.mp hm with ⟨hmP, hP0⟩
  have hm0 : m ≠ 0 := ne_zero_of_dvd_ne_zero hP0 hmP
  by_cases hlm : l ∣ m
  · have hl0 : l ≠ 0 := ne_zero_of_dvd_ne_zero hm0 hlm
    let q := m / l
    have hmq : l * q = m := Nat.mul_div_cancel' hlm
    have hsub : P.divisors.filter (fun d ↦ l ∣ d ∧ d ∣ m) = q.divisors.image (l * ·) := by
      ext d; simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image]
      exact ⟨fun ⟨_, hld, hdm⟩ ↦ ⟨d / l, ⟨(mul_dvd_mul_iff_left hl0).mp
        (by rwa [Nat.mul_div_cancel' hld, hmq]), fun hq0 ↦ hm0 (by rw [← hmq, hq0, mul_zero])⟩,
        Nat.mul_div_cancel' hld⟩, fun ⟨k, ⟨hk, _⟩, hlk⟩ ↦ hlk ▸
          ⟨⟨(hmq ▸ mul_dvd_mul_left l hk).trans hmP, hP0⟩, dvd_mul_right l k,
            hmq ▸ mul_dvd_mul_left l hk⟩⟩
    have hmul : ∀ k ∈ q.divisors, (μ (l * k) : ℝ) = (μ l : ℝ) * (μ k : ℝ) := fun k hk ↦ by
      exact_mod_cast isMultiplicative_moebius.map_mul_of_coprime
        (Nat.squarefree_mul_iff.mp ((hP.squarefree_of_dvd hmP).squarefree_of_dvd
          (hmq ▸ mul_dvd_mul_left l (Nat.dvd_of_mem_divisors hk)))).1
    rw [← Finset.sum_filter, hsub, Finset.sum_image fun a _ b _ hab ↦ mul_left_cancel₀ hl0 hab,
      Finset.sum_congr rfl hmul, ← Finset.mul_sum]
    have hzeta : (∑ k ∈ q.divisors, (μ k : ℝ)) = if q = 1 then 1 else 0 := by
      have h1 : (∑ k ∈ q.divisors, μ k) = if q = 1 then 1 else 0 := by
        rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
      simpa only [Int.cast_sum, apply_ite (Int.cast (R := ℝ)), Int.cast_one, Int.cast_zero] using
        congrArg (Int.cast (R := ℝ)) h1
    rw [hzeta, mul_ite, mul_one, mul_zero]
    simp [q, Nat.div_eq_iff_eq_mul_left (Nat.pos_of_ne_zero hl0) hlm]
  · rw [ite_eq_right_iff.mpr (by rintro rfl; exact False.elim (hlm dvd_rfl))]
    exact Finset.sum_eq_zero fun _ _ ↦ by
      split_ifs with h
      · exact False.elim (hlm (h.1.trans h.2))
      · rfl

end ArithmeticFunction

namespace BoundingSieve

open scoped ArithmeticFunction.Moebius

/-- Truncated Selberg main-term denominator $S(z) := \sum_{l \mid P,\, l \le z} g(l)$. -/
noncomputable def selbergSum (s : BoundingSieve) (z : ℕ) : ℝ :=
  ∑ l ∈ s.prodPrimes.divisors with l ≤ z, s.selbergTerms l

/-- Definitional unfolding of `BoundingSieve.selbergSum`. -/
lemma selbergSum_def (s : BoundingSieve) (z : ℕ) :
    s.selbergSum z = ∑ l ∈ s.prodPrimes.divisors with l ≤ z, s.selbergTerms l := rfl

/-- At cutoff $z = 0$, `BoundingSieve.selbergSum` vanishes. -/
@[simp, grind =]
lemma selbergSum_zero (s : BoundingSieve) : s.selbergSum 0 = 0 := by
  rw [selbergSum_def]; refine Finset.sum_eq_zero fun l hl ↦ ?_
  rcases Finset.mem_filter.mp hl with ⟨hlP, hl0⟩
  exact False.elim ((Nat.pos_of_mem_divisors hlP).ne' (Nat.eq_zero_of_le_zero hl0))

/-- Optimal cutoff-$z$ Selberg $\Lambda^2$-sieve weight $w_z(d)$. -/
noncomputable def selbergWeight (s : BoundingSieve) (z d : ℕ) : ℝ :=
  if d ∣ s.prodPrimes then
    ((μ d : ℝ) / (s.nu d * s.selbergSum z)) *
      ∑ m ∈ s.prodPrimes.divisors with d ∣ m ∧ m ≤ z, s.selbergTerms m
  else 0

/-- Definitional unfolding of `BoundingSieve.selbergWeight`. -/
lemma selbergWeight_def (s : BoundingSieve) (z d : ℕ) :
    s.selbergWeight z d =
      if d ∣ s.prodPrimes then
        ((μ d : ℝ) / (s.nu d * s.selbergSum z)) *
          ∑ m ∈ s.prodPrimes.divisors with d ∣ m ∧ m ≤ z, s.selbergTerms m
      else 0 := rfl

/-- For any `BoundingSieve` $s$ and cutoff $z \ge 1$, $1 \le s.\mathrm{selbergSum}\,z$. -/
theorem one_le_selbergSum (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) : 1 ≤ s.selbergSum z := by
  rw [← s.selbergTerms_isMultiplicative.map_one, selbergSum_def]
  exact Finset.single_le_sum
    (fun l hl ↦ (s.selbergTerms_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hl).1)).le)
    (by simp [s.prodPrimes_ne_zero, hz])

/-- Normalization $w_z(1) = 1$ of `BoundingSieve.selbergWeight` for $z \ge 1$. -/
theorem selbergWeight_one (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) : s.selbergWeight z 1 = 1 := by
  simp only [selbergWeight_def, one_dvd, ↓reduceIte, ArithmeticFunction.moebius_apply_one,
    Int.cast_one, s.nu_mult.map_one, one_mul, one_div, true_and]
  exact inv_mul_cancel₀ (lt_of_lt_of_le zero_lt_one (s.one_le_selbergSum hz)).ne'

/-- Support cutoff property: `s.selbergWeight z d = 0` whenever $z < d$. -/
theorem selbergWeight_eq_zero_of_lt (s : BoundingSieve) {z d : ℕ} (h : z < d) :
    s.selbergWeight z d = 0 := by
  rw [selbergWeight_def]; split_ifs with hd
  · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun m hm ↦ ?_)
    rcases Finset.mem_filter.mp hm with ⟨hmP, hdm, _⟩
    have := Nat.le_of_dvd (Nat.pos_of_mem_divisors hmP) hdm; omega
  · rfl

/-- At divisor $d = 0$, `BoundingSieve.selbergWeight` vanishes. -/
@[simp, grind =]
lemma selbergWeight_zero_right (s : BoundingSieve) (z : ℕ) : s.selbergWeight z 0 = 0 := by
  simp [selbergWeight_def, s.prodPrimes_ne_zero]

/-- At cutoff $z = 0$, `BoundingSieve.selbergWeight` vanishes. -/
@[simp, grind =]
lemma selbergWeight_zero_left (s : BoundingSieve) (d : ℕ) : s.selbergWeight 0 d = 0 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact s.selbergWeight_zero_right 0
  · exact s.selbergWeight_eq_zero_of_lt hd

/-- Inner diagonalization identity for `BoundingSieve.selbergWeight` on divisors $l \mid P$. -/
theorem sum_divisors_ite_dvd_nu_mul_selbergWeight (s : BoundingSieve) (z : ℕ) {l : ℕ}
    (hl : l ∈ s.prodPrimes.divisors) :
    (∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * s.selbergWeight z d else 0) =
      if l ≤ z then (μ l : ℝ) * s.selbergTerms l / s.selbergSum z else 0 := by
  have hrew : ∀ d ∈ s.prodPrimes.divisors,
      (if l ∣ d then s.nu d * s.selbergWeight z d else 0) =
        ∑ m ∈ s.prodPrimes.divisors with m ≤ z,
          if l ∣ d ∧ d ∣ m then (μ d : ℝ) * s.selbergTerms m / s.selbergSum z else 0 :=
    fun d hd ↦ by
      have hdP : d ∣ s.prodPrimes := Nat.dvd_of_mem_divisors hd
      have hnu : s.nu d ≠ 0 := s.nu_ne_zero hdP
      simp only [selbergWeight_def, hdP, ↓reduceIte]
      have hcancel : s.nu d * ((μ d : ℝ) / (s.nu d * s.selbergSum z)) =
          (μ d : ℝ) / s.selbergSum z := by field_simp
      rw [← mul_assoc, hcancel, Finset.mul_sum]
      by_cases hld : l ∣ d
      · simp only [hld, ↓reduceIte, true_and, Finset.sum_filter]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        by_cases hdm : d ∣ m <;> by_cases hmz : m ≤ z <;>
          simp only [hdm, hmz, and_self, and_false, false_and, ↓reduceIte]; ring
      · simp [hld]
  rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
  have hinner : ∀ m ∈ s.prodPrimes.divisors.filter (fun m : ℕ ↦ m ≤ z),
      (∑ d ∈ s.prodPrimes.divisors,
        if l ∣ d ∧ d ∣ m then (μ d : ℝ) * s.selbergTerms m / s.selbergSum z else 0) =
      if m = l then (μ l : ℝ) * s.selbergTerms l / s.selbergSum z else 0 := fun m hm ↦ by
    have hfac : ∀ d ∈ s.prodPrimes.divisors,
        (if l ∣ d ∧ d ∣ m then (μ d : ℝ) * s.selbergTerms m / s.selbergSum z else 0) =
          (if l ∣ d ∧ d ∣ m then (μ d : ℝ) else 0) * (s.selbergTerms m / s.selbergSum z) :=
      fun _ _ ↦ by split_ifs <;> ring
    rw [Finset.sum_congr rfl hfac, ← Finset.sum_mul,
      ArithmeticFunction.sum_moebius_divisors_dvd_dvd s.prodPrimes_squarefree
        (Finset.mem_filter.mp hm).1]
    split_ifs with hml
    · subst hml; ring
    · ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']; simp [hl]

/-- Exact evaluation `s.mainSum (lambdaSquared (s.selbergWeight z)) = (s.selbergSum z)⁻¹` for
$z \ge 1$. -/
theorem mainSum_lambdaSquared_selbergWeight (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) :
    s.mainSum (lambdaSquared (s.selbergWeight z)) = (s.selbergSum z)⁻¹ := by
  rw [s.mainSum_lambdaSquared_eq_sum_mul_sum_sq]
  have hterm : ∀ l ∈ s.prodPrimes.divisors, (s.selbergTerms l)⁻¹ *
      (∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * s.selbergWeight z d else 0) ^ 2 =
        if l ≤ z then s.selbergTerms l * ((s.selbergSum z) ^ 2)⁻¹ else 0 := fun l hl ↦ by
    rw [s.sum_divisors_ite_dvd_nu_mul_selbergWeight z hl]
    split_ifs with hlz
    · have hlP : l ∣ s.prodPrimes := Nat.dvd_of_mem_divisors hl
      have hmu : (μ l : ℝ) ^ 2 = 1 := by
        rw [← sq_abs, ← Int.cast_abs,
          ArithmeticFunction.abs_moebius_eq_one_of_squarefree (s.squarefree_of_dvd_prodPrimes hlP),
          Int.cast_one, one_pow]
      have hg : s.selbergTerms l ≠ 0 := (s.selbergTerms_pos hlP).ne'
      calc (s.selbergTerms l)⁻¹ * ((μ l : ℝ) * s.selbergTerms l / s.selbergSum z) ^ 2
          = (s.selbergTerms l)⁻¹ * (1 * (s.selbergTerms l) ^ 2 / (s.selbergSum z) ^ 2) := by
            rw [div_pow, mul_pow, hmu]
        _ = s.selbergTerms l * ((s.selbergSum z) ^ 2)⁻¹ := by field_simp
    · simp
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, ← Finset.sum_mul, ← selbergSum_def]
  have hS : s.selbergSum z ≠ 0 := (lt_of_lt_of_le zero_lt_one (s.one_le_selbergSum hz)).ne'
  field_simp

/-- Multiplicative factorization bound for `BoundingSieve.selbergTerms` on $d \mid P$. -/
theorem sum_filter_dvd_selbergTerms_le_nu_mul_selbergSum (s : BoundingSieve) (z : ℕ) {d : ℕ}
    (hd : d ∣ s.prodPrimes) :
    (∑ m ∈ s.prodPrimes.divisors with d ∣ m ∧ m ≤ z, s.selbergTerms m) ≤
      s.nu d * s.selbergSum z := by
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hd
  let Q := s.prodPrimes / d
  have hQd : d * Q = s.prodPrimes := Nat.mul_div_cancel' hd
  have hcop_P : d.Coprime Q := (Nat.squarefree_mul_iff.mp (hQd.symm ▸ s.prodPrimes_squarefree)).1
  have hsub : s.prodPrimes.divisors.filter (fun m : ℕ ↦ d ∣ m ∧ m ≤ z) =
      (Q.divisors.filter (fun r : ℕ ↦ d * r ≤ z)).image (d * ·) := by
    ext m; simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image]
    exact ⟨fun ⟨⟨hmP, hP0⟩, hdm, hmz⟩ ↦ ⟨m / d, ⟨⟨(mul_dvd_mul_iff_left hd0).mp
      (by rwa [Nat.mul_div_cancel' hdm, hQd]), fun hr0 ↦ hP0 (by rw [← hQd, hr0, mul_zero])⟩,
      by rwa [Nat.mul_div_cancel' hdm]⟩, Nat.mul_div_cancel' hdm⟩, fun ⟨r, ⟨⟨hr, _⟩, hdr⟩, hrm⟩ ↦
        hrm ▸ ⟨⟨hQd ▸ mul_dvd_mul_left d hr, s.prodPrimes_ne_zero⟩, dvd_mul_right d r, hdr⟩⟩
  have hfac : (∑ m ∈ s.prodPrimes.divisors with d ∣ m ∧ m ≤ z, s.selbergTerms m) =
      s.selbergTerms d * ∑ r ∈ Q.divisors with d * r ≤ z, s.selbergTerms r := by
    rw [hsub, Finset.sum_image fun a _ b _ hab ↦ mul_left_cancel₀ hd0 hab, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r hr ↦ s.selbergTerms_isMultiplicative.map_mul_of_coprime
      (Nat.squarefree_mul_iff.mp (s.squarefree_of_dvd_prodPrimes
        (hQd ▸ mul_dvd_mul_left d (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hr).1)))).1
  rw [← inv_mul_le_iff₀ (s.nu_pos_of_dvd_prodPrimes hd), hfac, ← mul_assoc, mul_comm (s.nu d)⁻¹,
    ← s.sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv hd, ← Finset.sum_filter,
    Nat.divisors_filter_dvd_of_dvd s.prodPrimes_ne_zero hd, Finset.sum_mul_sum,
    ← Finset.sum_product']
  have hinj : Set.InjOn (fun x : ℕ × ℕ ↦ x.1 * x.2)
      ↑(d.divisors ×ˢ (Q.divisors.filter (fun r : ℕ ↦ d * r ≤ z))) := fun x hx y hy hxy ↦ by
    dsimp only at hxy
    rcases Finset.mem_product.mp (Finset.mem_coe.mp hx) with ⟨hx1, hx2⟩
    rcases Finset.mem_product.mp (Finset.mem_coe.mp hy) with ⟨hy1, hy2⟩
    have hgcd : ∀ {a b : ℕ}, a ∈ d.divisors → b ∈ Q.divisors.filter (fun r ↦ d * r ≤ z) →
        a = d.gcd (a * b) := fun ha hb ↦ by
      rw [(hcop_P.coprime_dvd_right
        (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hb).1)).symm.gcd_mul_right_cancel_right,
        Nat.gcd_eq_right (Nat.dvd_of_mem_divisors ha)]
    have hx1_eq : x.1 = y.1 := by rw [hgcd hx1 hx2, hgcd hy1 hy2, hxy]
    exact Prod.ext hx1_eq (mul_left_cancel₀ (Nat.pos_of_mem_divisors hx1).ne' (hx1_eq ▸ hxy))
  rw [Finset.sum_congr rfl fun x hx ↦ (s.selbergTerms_isMultiplicative.map_mul_of_coprime
    ((hcop_P.coprime_dvd_left
      (Nat.dvd_of_mem_divisors (Finset.mem_product.mp hx).1)).coprime_dvd_right
      (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_product.mp hx).2).1))).symm,
    ← Finset.sum_image hinj, selbergSum_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun l hl ↦ ?_) fun l hl _ ↦
    (s.selbergTerms_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hl).1)).le
  rcases Finset.mem_image.mp hl with ⟨⟨k, r⟩, hkr, rfl⟩
  rcases Finset.mem_product.mp hkr with ⟨hk, hr⟩
  exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hQd ▸ mul_dvd_mul (Nat.dvd_of_mem_divisors hk)
    (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hr).1), s.prodPrimes_ne_zero⟩,
    (Nat.mul_le_mul_right r (Nat.le_of_dvd (Nat.pos_of_ne_zero hd0)
      (Nat.dvd_of_mem_divisors hk))).trans (Finset.mem_filter.mp hr).2⟩

/-- Uniform bound $|w_z(d)| \le 1$ on `BoundingSieve.selbergWeight` for all $z, d$. -/
theorem abs_selbergWeight_le_one (s : BoundingSieve) (z d : ℕ) : |s.selbergWeight z d| ≤ 1 := by
  rcases eq_or_ne d 0 with rfl | hd0
  · simp
  rcases eq_or_ne z 0 with rfl | hz0
  · simp
  rw [selbergWeight_def]
  split_ifs with hd
  · have hnu : 0 < s.nu d := s.nu_pos_of_dvd_prodPrimes hd
    have hS : 0 < s.selbergSum z :=
      lt_of_lt_of_le zero_lt_one (s.one_le_selbergSum (Nat.one_le_iff_ne_zero.mpr hz0))
    have hsum_nn : 0 ≤ ∑ m ∈ s.prodPrimes.divisors with d ∣ m ∧ m ≤ z, s.selbergTerms m :=
      Finset.sum_nonneg fun m hm ↦
        (s.selbergTerms_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hm).1)).le
    rw [abs_mul, abs_div, abs_of_pos (mul_pos hnu hS), abs_of_nonneg hsum_nn]
    have hmu : |(μ d : ℝ)| ≤ 1 := by
      rw [← Int.cast_abs,
        ArithmeticFunction.abs_moebius_eq_one_of_squarefree (s.squarefree_of_dvd_prodPrimes hd),
        Int.cast_one]
    have hpart := s.sum_filter_dvd_selbergTerms_le_nu_mul_selbergSum z hd
    calc |(μ d : ℝ)| / (s.nu d * s.selbergSum z) *
          ∑ m ∈ s.prodPrimes.divisors with d ∣ m ∧ m ≤ z, s.selbergTerms m
        ≤ 1 / (s.nu d * s.selbergSum z) * (s.nu d * s.selbergSum z) := by gcongr
      _ = 1 := one_div_mul_cancel (mul_pos hnu hS).ne'
  · simp

/-- Fundamental Selberg $\Lambda^2$-sieve upper bound for any `BoundingSieve` $s$ and $z \ge 1$. -/
theorem siftedSum_le_div_selbergSum_add (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) :
    s.siftedSum ≤ s.totalMass / s.selbergSum z +
      ∑ d₁ ∈ s.prodPrimes.divisors with d₁ ≤ z,
        ∑ d₂ ∈ s.prodPrimes.divisors with d₂ ≤ z, |s.rem (d₁.lcm d₂)| := by
  have hmain := s.siftedSum_le_mainSum_errSum_of_upperMoebius _
    (upperMoebius_lambdaSquared _ (s.selbergWeight_one hz))
  rw [s.mainSum_lambdaSquared_selbergWeight hz, ← div_eq_mul_inv] at hmain
  refine hmain.trans (add_le_add_right ?_ _)
  rw [BoundingSieve.errSum]
  have herr_term : ∀ d ∈ s.prodPrimes.divisors,
      |lambdaSquared (s.selbergWeight z) d| * |s.rem d| ≤
        ∑ d₁ ∈ s.prodPrimes.divisors with d₁ ≤ z,
          ∑ d₂ ∈ s.prodPrimes.divisors with d₂ ≤ z,
            if d = d₁.lcm d₂ then |s.rem (d₁.lcm d₂)| else 0 := fun d hd ↦ by
    have htri : |lambdaSquared (s.selbergWeight z) d| ≤ ∑ d₁ ∈ d.divisors,
        ∑ d₂ ∈ d.divisors, if d₁ ≤ z ∧ d₂ ≤ z ∧ d = d₁.lcm d₂ then (1 : ℝ) else 0 := by
      rw [lambdaSquared]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d₁ _ ↦ ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d₂ _ ↦ ?_)
      by_cases hlcm : d = d₁.lcm d₂
      · by_cases h1 : d₁ ≤ z
        · by_cases h2 : d₂ ≤ z <;> simp only [hlcm, h1, h2, and_true, and_false, ↓reduceIte]
          · rw [abs_mul]
            nlinarith [s.abs_selbergWeight_le_one z d₁, s.abs_selbergWeight_le_one z d₂,
              abs_nonneg (s.selbergWeight z d₁)]
          · rw [s.selbergWeight_eq_zero_of_lt (not_le.mp h2), mul_zero, abs_zero]
        · simp only [hlcm, h1, false_and, ↓reduceIte]
          rw [s.selbergWeight_eq_zero_of_lt (not_le.mp h1), zero_mul, abs_zero]
      · simp [hlcm]
    refine (mul_le_mul_of_nonneg_right htri (abs_nonneg _)).trans ?_
    have hdP := Nat.mem_divisors.mp hd
    simp_rw [Finset.sum_mul, ite_mul, one_mul, zero_mul,
      ← Nat.divisors_filter_dvd_of_dvd hdP.2 hdP.1, Finset.sum_filter]
    refine le_of_eq (Finset.sum_congr rfl fun d₁ _ ↦ ?_)
    by_cases hd₁ : d₁ ∣ d <;> by_cases h1z : d₁ ≤ z <;> simp only [hd₁, h1z, ↓reduceIte]
    · exact Finset.sum_congr rfl fun d₂ _ ↦ by
        rcases eq_or_ne d (d₁.lcm d₂) with rfl | hlcm
        · simp [Nat.dvd_lcm_right]
        · simp [hlcm]
    · exact Finset.sum_eq_zero fun d₂ _ ↦ by
        rcases eq_or_ne d (d₁.lcm d₂) with rfl | hlcm <;> simp [*]
    · exact (Finset.sum_eq_zero fun d₂ _ ↦ by
        by_cases hlcm : d = d₁.lcm d₂
        · exact False.elim (hd₁ (hlcm ▸ Nat.dvd_lcm_left d₁ d₂))
        · simp [hlcm]).symm
  refine (Finset.sum_le_sum herr_term).trans (le_of_eq ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d₁ hd₁ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun d₂ hd₂ ↦ Finset.sum_ite_eq_of_mem' s.prodPrimes.divisors
    (d₁.lcm d₂) _ (Nat.mem_divisors.mpr ⟨Nat.lcm_dvd
      (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd₁).1)
      (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd₂).1), s.prodPrimes_ne_zero⟩)

end BoundingSieve

namespace Int.AreFareyNeighbors

end Int.AreFareyNeighbors

namespace Finset

section CircleMethodSplit

variable {Ω : Type*}

end CircleMethodSplit

end Finset

namespace CommRing

variable {R : Type*} [CommRing R]

end CommRing

namespace ArithmeticFunction

end ArithmeticFunction

namespace Nat

end Nat

namespace Finset

section LargeSieveDuality

variable {ι κ : Type*}

end LargeSieveDuality

end Finset

end

/-! ## Part A.3 (adapted from PaperLib.NumberTheory.Sieve.LinearFormSieve): sieving linear forms -/

@[expose] public section

namespace Int

/-- Local congruence solution count $\rho(m)$ in $[0, m)$ for $\prod_i (a_i n + b_i) \equiv 0$. -/
def linearFormSolutionCount (g : ℕ) (a b : Fin g → ℤ) (m : ℕ) : ℕ :=
  ((Finset.range m).filter fun n : ℕ ↦ (∏ i : Fin g, (a i * ↑n + b i)) % ↑m = 0).card

/-- Definitional unfolding of `Int.linearFormSolutionCount`. -/
lemma linearFormSolutionCount_def (g : ℕ) (a b : Fin g → ℤ) (m : ℕ) :
    linearFormSolutionCount g a b m =
      ((Finset.range m).filter fun n : ℕ ↦ (∏ i : Fin g, (a i * ↑n + b i)) % ↑m = 0).card := rfl

/-- At modulus $m = 0$, `Int.linearFormSolutionCount` vanishes. -/
@[simp, grind =] lemma linearFormSolutionCount_zero (g : ℕ) (a b : Fin g → ℤ) :
    linearFormSolutionCount g a b 0 = 0 := by simp [linearFormSolutionCount_def]

/-- Identification of `Int.linearFormSolutionCount` with the solution count in $\mathrm{ZMod}\,m$
for `[NeZero m]`. -/
lemma linearFormSolutionCount_eq_card_zmod (g : ℕ) (a b : Fin g → ℤ) (m : ℕ) [NeZero m] :
    linearFormSolutionCount g a b m = (Finset.univ.filter
      fun x : ZMod m ↦ ∏ i : Fin g, ((a i : ZMod m) * x + (b i : ZMod m)) = 0).card := by
  rw [linearFormSolutionCount_def]
  refine Finset.card_bij (fun n _ ↦ (n : ZMod m)) (fun n hn ↦ ?_) (fun n₁ hn₁ n₂ hn₂ heq ↦ ?_) ?_
  · simp only [Finset.mem_filter, Finset.mem_range, ← Int.dvd_iff_emod_eq_zero,
      ← ZMod.intCast_zmod_eq_zero_iff_dvd] at hn; simpa using hn.2
  · simp only [Finset.mem_filter, Finset.mem_range] at hn₁ hn₂
    have hval := congrArg ZMod.val heq
    rwa [ZMod.val_natCast_of_lt hn₁.1, ZMod.val_natCast_of_lt hn₂.1] at hval
  · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    refine ⟨x.val, ?_, ZMod.natCast_zmod_val x⟩
    simp only [Finset.mem_filter, Finset.mem_range, ZMod.val_lt, true_and,
      ← Int.dvd_iff_emod_eq_zero, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa [ZMod.natCast_zmod_val] using hx

/-- Chinese Remainder Theorem multiplicativity $\rho(m k) = \rho(m) \rho(k)$ for coprime $m, k$. -/
theorem linearFormSolutionCount_mul_of_coprime (g : ℕ) (a b : Fin g → ℤ) {m k : ℕ}
    (hcop : m.Coprime k) : linearFormSolutionCount g a b (m * k) =
      linearFormSolutionCount g a b m * linearFormSolutionCount g a b k := by
  rcases eq_or_ne m 0 with rfl | hm0; · simp
  rcases eq_or_ne k 0 with rfl | hk0; · simp
  have : NeZero m := ⟨hm0⟩; have : NeZero k := ⟨hk0⟩
  have : NeZero (m * k) := ⟨mul_ne_zero hm0 hk0⟩
  rw [linearFormSolutionCount_eq_card_zmod, linearFormSolutionCount_eq_card_zmod,
    linearFormSolutionCount_eq_card_zmod, ← Finset.card_product]
  let e := ZMod.chineseRemainder hcop
  have hiff : ∀ x : ZMod (m * k),
      (∏ i : Fin g, ((a i : ZMod (m * k)) * x + (b i : ZMod (m * k))) = 0) ↔
        (∏ i : Fin g, ((a i : ZMod m) * (e x).1 + (b i : ZMod m)) = 0) ∧
          (∏ i : Fin g, ((a i : ZMod k) * (e x).2 + (b i : ZMod k)) = 0) := fun x ↦ by
    let P0 := ∏ i : Fin g, ((a i : ZMod (m * k)) * x + (b i : ZMod (m * k)))
    have h0 : P0 = 0 ↔ ((RingHom.fst _ _).comp e.toRingHom) P0 = 0 ∧
        ((RingHom.snd _ _).comp e.toRingHom) P0 = 0 :=
      ⟨fun h ↦ by simp [h], fun ⟨h1, h2⟩ ↦ e.injective (by rw [map_zero]; exact Prod.ext h1 h2)⟩
    simpa [P0, e, map_prod] using h0
  refine Finset.card_bij (fun x _ ↦ e x) (fun x hx ↦ by simpa [hiff x] using hx)
    (fun _ _ _ _ h ↦ e.injective h) fun ⟨y, z⟩ hyz ↦ ⟨e.symm (y, z), ?_, e.apply_symm_apply _⟩
  simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hyz ⊢
  rwa [hiff, e.apply_symm_apply]

private lemma prod_subtype_lt_sub_eq_prod_ite {n : ℕ} (a b : Fin n → ℤ) :
    (∏ p : {p : Fin n × Fin n // p.1 < p.2}, (a p.1.1 * b p.1.2 - a p.1.2 * b p.1.1)) =
      ∏ r : Fin n, ∏ s : Fin n, if r < s then a r * b s - a s * b r else 1 := by
  rw [show (∏ p : {p : Fin n × Fin n // p.1 < p.2}, (a p.1.1 * b p.1.2 - a p.1.2 * b p.1.1)) =
      ∏ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2),
        (a p.1 * b p.2 - a p.2 * b p.1) by
      simpa using (Finset.prod_subtype (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2)
        (fun _ ↦ by simp) fun p ↦ a p.1 * b p.2 - a p.2 * b p.1).symm,
    Finset.prod_filter, Fintype.prod_prod_type]

end Int

namespace Nat

end Nat

private lemma one_sub_inv_pos {p : ℕ} (hp : 2 ≤ p) : 0 < 1 - 1 / (↑p : ℝ) :=
  sub_pos.mpr ((div_lt_one (by positivity)).mpr (by exact_mod_cast lt_of_lt_of_le one_lt_two hp))

namespace Finset
private lemma one_sub_inv_sq_pos {n : ℕ} (hn : 2 ≤ n) : 0 < 1 - 1 / (↑n : ℝ) ^ 2 := by
  have hn1 : (1 : ℝ) < ↑n := by exact_mod_cast lt_of_lt_of_le one_lt_two hn
  linarith [(div_lt_one (by positivity)).mpr (by nlinarith : (1 : ℝ) < (↑n : ℝ) ^ 2)]

end Finset

namespace Int
private lemma one_sub_solutionCount_div_nonneg (g : ℕ) (a b : Fin g → ℤ) {p : ℕ} (hp : 0 < p) :
    0 ≤ 1 - ↑(linearFormSolutionCount g a b p) / (↑p : ℝ) :=
  sub_nonneg.mpr ((div_le_one (by exact_mod_cast hp)).mpr (Nat.cast_le.mpr
    (by rw [linearFormSolutionCount_def]; exact (Finset.card_filter_le _ _).trans (by simp))))

private lemma one_sub_solutionCount_div_pos_iff (g : ℕ) (a b : Fin g → ℤ) {p : ℕ} (hp : 0 < p) :
    0 < 1 - ↑(linearFormSolutionCount g a b p) / (↑p : ℝ) ↔ linearFormSolutionCount g a b p < p :=
  by rw [sub_pos, div_lt_one (by exact_mod_cast hp)]; exact_mod_cast Iff.rfl

/-- Integers $n \in [1, \lfloor y \rfloor_+]$ where every $a_i n + b_i$ is a positive prime. -/
noncomputable def linearFormsPrimeFinset (g : ℕ) (a b : Fin g → ℤ) (y : ℝ) : Finset ℕ := by
  classical exact (Finset.Icc 1 ⌊y⌋₊).filter fun n : ℕ ↦ ∀ i, ∃ q : ℕ, q.Prime ∧ a i * ↑n + b i = ↑q

/-- Definitional unfolding of `Int.linearFormsPrimeFinset`. -/
lemma linearFormsPrimeFinset_def (g : ℕ) (a b : Fin g → ℤ) (y : ℝ) :
    linearFormsPrimeFinset g a b y = (by classical exact (Finset.Icc 1 ⌊y⌋₊).filter (fun n : ℕ ↦
      ∀ i, ∃ q : ℕ, q.Prime ∧ a i * ↑n + b i = ↑q)) := rfl

/-- Membership characterization for `Int.linearFormsPrimeFinset`. -/
@[simp, grind =] lemma mem_linearFormsPrimeFinset_iff {g : ℕ} {a b : Fin g → ℤ} {y : ℝ} {n : ℕ} :
    n ∈ linearFormsPrimeFinset g a b y ↔
      (1 ≤ n ∧ n ≤ ⌊y⌋₊) ∧ ∀ i : Fin g, ∃ q : ℕ, q.Prime ∧ a i * ↑n + b i = ↑q := by
  rw [linearFormsPrimeFinset_def]; classical simp

/-- Integer-argument simultaneous prime count $\mathcal{N}(g, a, b; y)$. -/
noncomputable def linearFormsPrimeCount (g : ℕ) (a b : Fin g → ℤ) (y : ℝ) : ℕ :=
  (linearFormsPrimeFinset g a b y).card

/-- Definitional unfolding of `Int.linearFormsPrimeCount`. -/
lemma linearFormsPrimeCount_def (g : ℕ) (a b : Fin g → ℤ) (y : ℝ) :
    linearFormsPrimeCount g a b y = (linearFormsPrimeFinset g a b y).card := rfl

/-- Primes $p \in [1, \lfloor y \rfloor_+]$ where every $a_i p + b_i$ is a positive prime. -/
noncomputable def primeLinearFormsFinset (g : ℕ) (a b : Fin g → ℤ) (y : ℝ) : Finset ℕ := by
  classical exact (Finset.Icc 1 ⌊y⌋₊).filter (fun p : ℕ ↦
    p.Prime ∧ ∀ i, ∃ q : ℕ, q.Prime ∧ a i * ↑p + b i = ↑q)

/-- Definitional unfolding of `Int.primeLinearFormsFinset`. -/
lemma primeLinearFormsFinset_def (g : ℕ) (a b : Fin g → ℤ) (y : ℝ) :
    primeLinearFormsFinset g a b y = (by classical exact (Finset.Icc 1 ⌊y⌋₊).filter (fun p : ℕ ↦
      p.Prime ∧ ∀ i, ∃ q : ℕ, q.Prime ∧ a i * ↑p + b i = ↑q)) := rfl

/-- Membership characterization for `Int.primeLinearFormsFinset`. -/
@[simp, grind =] lemma mem_primeLinearFormsFinset_iff {g : ℕ} {a b : Fin g → ℤ} {y : ℝ} {p : ℕ} :
    p ∈ primeLinearFormsFinset g a b y ↔ (1 ≤ p ∧ p ≤ ⌊y⌋₊) ∧ p.Prime ∧
      ∀ i : Fin g, ∃ q : ℕ, q.Prime ∧ a i * ↑p + b i = ↑q := by
  rw [primeLinearFormsFinset_def]; classical simp

/-- Prime-argument simultaneous prime count $\mathcal{M}(g, a, b; y)$. -/
noncomputable def primeLinearFormsCount (g : ℕ) (a b : Fin g → ℤ) (y : ℝ) : ℕ :=
  (primeLinearFormsFinset g a b y).card

/-- Definitional unfolding of `Int.primeLinearFormsCount`. -/
lemma primeLinearFormsCount_def (g : ℕ) (a b : Fin g → ℤ) (y : ℝ) :
    primeLinearFormsCount g a b y = (primeLinearFormsFinset g a b y).card := rfl

/-- Interval congruence count $\mathcal{A}_{a,b}(y; m)$ on $[1, \lfloor y \rfloor_+]$. -/
noncomputable def linearFormsCongruenceCount (g : ℕ) (a b : Fin g → ℤ) (y : ℝ) (m : ℕ) : ℕ :=
  ((Finset.Icc 1 ⌊y⌋₊).filter fun n : ℕ ↦ (∏ i : Fin g, (a i * ↑n + b i)) % ↑m = 0).card

/-- Definitional unfolding of `Int.linearFormsCongruenceCount`. -/
lemma linearFormsCongruenceCount_def (g : ℕ) (a b : Fin g → ℤ) (y : ℝ) (m : ℕ) :
    linearFormsCongruenceCount g a b y m =
      ((Finset.Icc 1 ⌊y⌋₊).filter fun n : ℕ ↦ (∏ i : Fin g, (a i * ↑n + b i)) % ↑m = 0).card :=
  rfl

/-- Sifted count $S(\mathcal{A}_{a,b}(y), P)$ on $[1, \lfloor y \rfloor_+]$. -/
noncomputable def linearFormsSiftedCount (g : ℕ) (a b : Fin g → ℤ) (y : ℝ) (P : ℕ) : ℕ :=
  ((Finset.Icc 1 ⌊y⌋₊).filter fun n : ℕ ↦ (∏ i : Fin g, (a i * ↑n + b i)).natAbs.gcd P = 1).card

/-- Definitional unfolding of `Int.linearFormsSiftedCount`. -/
lemma linearFormsSiftedCount_def (g : ℕ) (a b : Fin g → ℤ) (y : ℝ) (P : ℕ) :
    linearFormsSiftedCount g a b y P = ((Finset.Icc 1 ⌊y⌋₊).filter
      fun n : ℕ ↦ (∏ i : Fin g, (a i * ↑n + b i)).natAbs.gcd P = 1).card := rfl

/-- Reduction $\mathcal{M}(g, a, b; y) = \mathcal{N}(g + 1, (1, a), (0, b); y)$. -/
theorem primeLinearFormsCount_eq_linearFormsPrimeCount_cons (g : ℕ) (a b : Fin g → ℤ) (y : ℝ) :
    primeLinearFormsCount g a b y =
      linearFormsPrimeCount (g + 1) (Fin.cons 1 a) (Fin.cons 0 b) y := by
  rw [primeLinearFormsCount_def, linearFormsPrimeCount_def]; congr 1; ext n
  rw [mem_primeLinearFormsFinset_iff, mem_linearFormsPrimeFinset_iff, Fin.forall_fin_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, one_mul, add_zero]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ⟨fun hn ↦ ⟨n, hn, rfl⟩, ?_⟩
  rintro ⟨q, hq, hnq⟩; exact Int.ofNat.inj hnq ▸ hq

private lemma prod_emod_eq_zero_mod (g : ℕ) (a b : Fin g → ℤ) (m n : ℕ) :
    ((∏ i : Fin g, (a i * ↑(n % m) + b i)) % ↑m = 0) ↔
      ((∏ i : Fin g, (a i * ↑n + b i)) % ↑m = 0) := by
  simp only [← Int.dvd_iff_emod_eq_zero, ← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp

/-- Lower bound $(\lfloor y \rfloor_+ / m) \rho(m) \le \mathcal{A}_{a,b}(y; m)$ for $m \ge 1$. -/
theorem mul_linearFormSolutionCount_le_linearFormsCongruenceCount (g : ℕ) (a b : Fin g → ℤ)
    (y : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    (⌊y⌋₊ / m) * linearFormSolutionCount g a b m ≤ linearFormsCongruenceCount g a b y m := by
  rw [linearFormsCongruenceCount_def, linearFormSolutionCount_def,
    ← Finset.card_range (⌊y⌋₊ / m), ← Finset.card_product]
  have hmod : ∀ q r, r < m → (q * m + if r = 0 then m else r) % m = r := fun q r hr ↦ by
    rcases eq_or_ne r 0 with rfl | hr0 <;> simp [*, Nat.mod_eq_of_lt hr]
  refine Finset.card_le_card_of_injOn (fun p : ℕ × ℕ ↦ p.1 * m + if p.2 = 0 then m else p.2)
    (fun ⟨q, r⟩ hqr ↦ ?_) fun ⟨q₁, r₁⟩ h₁ ⟨q₂, r₂⟩ h₂ heq ↦ ?_
  · simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_filter,
      Finset.mem_Icc] at hqr ⊢
    have hqm := (Nat.mul_le_mul_right m hqr.1).trans (Nat.div_mul_le_self ⌊y⌋₊ m)
    have hr_le : (if r = 0 then m else r) ≤ m := by split_ifs <;> omega
    have hr_pos : 1 ≤ (if r = 0 then m else r) := by split_ifs <;> omega
    refine ⟨⟨by omega, by nlinarith⟩, (prod_emod_eq_zero_mod g a b m _).mp ?_⟩
    rw [hmod q r hqr.2.1]; exact hqr.2.2
  · simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_filter] at h₁ h₂
    dsimp only at heq
    have hr : r₁ = r₂ := by rw [← hmod q₁ r₁ h₁.2.1, heq, hmod q₂ r₂ h₂.2.1]
    subst hr; exact Prod.ext (Nat.eq_of_mul_eq_mul_right hm (Nat.add_right_cancel heq)) rfl

/-- Upper bound $\mathcal{A}_{a,b}(y; m) \le (\lfloor y \rfloor_+ / m + 1) \rho(m)$ ($m \ge 1$). -/
theorem linearFormsCongruenceCount_le_nat (g : ℕ) (a b : Fin g → ℤ) (y : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    linearFormsCongruenceCount g a b y m ≤ (⌊y⌋₊ / m + 1) * linearFormSolutionCount g a b m := by
  rw [linearFormsCongruenceCount_def, linearFormSolutionCount_def,
    ← Finset.card_range (⌊y⌋₊ / m + 1), ← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun n ↦ (n / m, n % m)) (fun n hn ↦ ?_)
    fun n₁ _ n₂ _ h ↦ ?_
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Finset.mem_product,
      Finset.mem_range] at hn ⊢
    exact ⟨Nat.lt_succ_of_le (Nat.div_le_div_right hn.1.2), Nat.mod_lt n hm,
      (prod_emod_eq_zero_mod g a b m n).mpr hn.2⟩
  · rw [Prod.mk.injEq] at h; rw [← Nat.div_add_mod n₁ m, h.1, h.2, Nat.div_add_mod n₂ m]

/-- Discrepancy bound $|\mathcal{A}_{a,b}(y; m) - (y / m) \rho(m)| \le \rho(m)$ ($y \ge 0$). -/
theorem abs_linearFormsCongruenceCount_sub_le (g : ℕ) (a b : Fin g → ℤ) {y : ℝ} (hy : 0 ≤ y)
    {m : ℕ} (hm : 1 ≤ m) : |(linearFormsCongruenceCount g a b y m : ℝ) -
      (y / (m : ℝ)) * (linearFormSolutionCount g a b m : ℝ)| ≤ linearFormSolutionCount g a b m := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hlow : ((⌊y⌋₊ / m : ℕ) : ℝ) * linearFormSolutionCount g a b m ≤
      linearFormsCongruenceCount g a b y m := by
    exact_mod_cast mul_linearFormSolutionCount_le_linearFormsCongruenceCount g a b y hm
  have hhigh : (linearFormsCongruenceCount g a b y m : ℝ) ≤
      (((⌊y⌋₊ / m : ℕ) : ℝ) + 1) * linearFormSolutionCount g a b m := by
    exact_mod_cast linearFormsCongruenceCount_le_nat g a b y hm
  have hy_low : ((⌊y⌋₊ / m : ℕ) : ℝ) ≤ y / m := (le_div_iff₀ hm_pos).mpr <|
    (by exact_mod_cast Nat.div_mul_le_self ⌊y⌋₊ m : ((⌊y⌋₊ / m : ℕ) : ℝ) * m ≤ ⌊y⌋₊).trans
      (Nat.floor_le hy)
  have hy_high : y / m ≤ ((⌊y⌋₊ / m : ℕ) : ℝ) + 1 := (div_le_iff₀ hm_pos).mpr <| by
    have hle_m : (⌊y⌋₊ : ℝ) + 1 ≤ (((⌊y⌋₊ / m + 1) * m : ℕ) : ℝ) := by
      exact_mod_cast (by rw [add_mul, one_mul, mul_comm]; exact Nat.lt_mul_div_succ ⌊y⌋₊ hm)
    push_cast at hle_m; linarith [Nat.lt_floor_add_one y]
  have hnn : (0 : ℝ) ≤ linearFormSolutionCount g a b m := Nat.cast_nonneg _
  rw [abs_le]; constructor <;>
    linarith [mul_le_mul_of_nonneg_right hy_low hnn, mul_le_mul_of_nonneg_right hy_high hnn]

/-- Multiplicative local-density arithmetic function $\nu(d) = \rho(d) / d$ ($0$ at $d = 0$). -/
noncomputable def linearFormNu (g : ℕ) (a b : Fin g → ℤ) : ArithmeticFunction ℝ where
  toFun d := if d = 0 then (0 : ℝ) else ↑(linearFormSolutionCount g a b d) / ↑d
  map_zero' := rfl

/-- Evaluation of `Int.linearFormNu` at $d \in \mathbb{N}$. -/
@[simp, grind =] lemma linearFormNu_apply (g : ℕ) (a b : Fin g → ℤ) (d : ℕ) :
    linearFormNu g a b d =
      if d = 0 then (0 : ℝ) else ↑(linearFormSolutionCount g a b d) / ↑d := rfl

/-- At modulus $m = 1$, `Int.linearFormSolutionCount` equals $1$. -/
@[simp, grind =] lemma linearFormSolutionCount_one (g : ℕ) (a b : Fin g → ℤ) :
    linearFormSolutionCount g a b 1 = 1 := by simp [linearFormSolutionCount_def]

/-- Multiplicativity of `Int.linearFormNu` via the Chinese Remainder Theorem. -/
theorem isMultiplicative_linearFormNu (g : ℕ) (a b : Fin g → ℤ) :
    (linearFormNu g a b).IsMultiplicative := by
  refine ⟨by simp, fun {m k} hcop ↦ ?_⟩
  rcases eq_or_ne m 0 with rfl | hm0; · simp
  rcases eq_or_ne k 0 with rfl | hk0; · simp
  simp only [linearFormNu_apply, hm0, hk0, mul_ne_zero hm0 hk0, ↓reduceIte,
    linearFormSolutionCount_mul_of_coprime g a b hcop, Nat.cast_mul]; field_simp

/-- Pushed-forward `BoundingSieve` for $g$ integer linear forms on $[1, \lfloor y \rfloor_+]$. -/
@[simps] noncomputable def linearFormsBoundingSieve (g : ℕ) (a b : Fin g → ℤ) (y : ℝ) (P : ℕ)
    (hP : Squarefree P) (hpos : ∀ p, p.Prime → p ∣ P → 0 < linearFormSolutionCount g a b p)
    (hlt : ∀ p, p.Prime → p ∣ P → linearFormSolutionCount g a b p < p) : BoundingSieve where
  support := (Finset.Icc 1 ⌊y⌋₊).image fun n : ℕ ↦ (∏ i, (a i * ↑n + b i)).natAbs
  prodPrimes := P
  prodPrimes_squarefree := hP
  weights m :=
    (((Finset.Icc 1 ⌊y⌋₊).filter fun n : ℕ ↦ (∏ i, (a i * ↑n + b i)).natAbs = m).card : ℝ)
  weights_nonneg _ := Nat.cast_nonneg _
  totalMass := max y 0
  nu := linearFormNu g a b
  nu_mult := isMultiplicative_linearFormNu g a b
  nu_pos_of_prime p hp hpP := by
    simp only [linearFormNu_apply, hp.ne_zero, ↓reduceIte]
    exact div_pos (by exact_mod_cast hpos p hp hpP) (by exact_mod_cast hp.pos)
  nu_lt_one_of_prime p hp hpP := by
    simp only [linearFormNu_apply, hp.ne_zero, ↓reduceIte]
    rw [div_lt_one (by exact_mod_cast hp.pos)]; exact_mod_cast hlt p hp hpP

private lemma sum_filter_image_card_eq (s : Finset ℕ) (F : ℕ → ℕ) (Q : ℕ → Prop)
    [DecidablePred Q] :
    ∑ m ∈ (s.image F).filter Q, ((s.filter fun n ↦ F n = m).card : ℝ) =
      ((s.filter fun n ↦ Q (F n)).card : ℝ) := by
  let A : Finset ℕ := s.filter fun n ↦ Q (F n)
  rw [Finset.card_eq_sum_card_image F A, Nat.cast_sum, show (s.image F).filter Q = A.image F by
    ext m; simp only [A, Finset.mem_filter, Finset.mem_image]
    exact ⟨fun ⟨⟨n, hn, hFn⟩, hQ⟩ ↦ ⟨n, ⟨hn, hFn ▸ hQ⟩, hFn⟩,
      fun ⟨n, ⟨hn, hQ⟩, hFn⟩ ↦ ⟨⟨n, hn, hFn⟩, hFn ▸ hQ⟩⟩]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  obtain ⟨n₀, hn₀, hFn₀⟩ := Finset.mem_image.mp hm
  have hQ₀ : Q (F n₀) := (Finset.mem_filter.mp hn₀).2
  congr 1; congr 1; ext n; simp only [A, Finset.mem_filter]
  exact ⟨fun ⟨hn, hFn⟩ ↦ ⟨⟨hn, hFn ▸ hFn₀ ▸ hQ₀⟩, hFn⟩, fun ⟨⟨hn, _⟩, hFn⟩ ↦ ⟨hn, hFn⟩⟩

/-- Sifted sum of `Int.linearFormsBoundingSieve` equals `Int.linearFormsSiftedCount`. -/
@[simp, grind =]
theorem linearFormsBoundingSieve_siftedSum (g : ℕ) (a b : Fin g → ℤ) (y : ℝ) (P : ℕ)
    (hP : Squarefree P) (hpos : ∀ p : ℕ, p.Prime → p ∣ P → 0 < linearFormSolutionCount g a b p)
    (hlt : ∀ p : ℕ, p.Prime → p ∣ P → linearFormSolutionCount g a b p < p) :
    (linearFormsBoundingSieve g a b y P hP hpos hlt).siftedSum =
      (linearFormsSiftedCount g a b y P : ℝ) := by
  rw [BoundingSieve.siftedSum_eq_finset_siftedSum, Finset.siftedSum_def,
    linearFormsBoundingSieve_support, linearFormsBoundingSieve_prodPrimes,
    linearFormsSiftedCount_def]
  simp_rw [linearFormsBoundingSieve_weights]; rw [sum_filter_image_card_eq]
  congr 2; ext n; simp [Nat.gcd_comm]

/-- Level-$d$ multiple sum of `Int.linearFormsBoundingSieve` equals congruence count. -/
@[grind =] theorem linearFormsBoundingSieve_multSum (g : ℕ) (a b : Fin g → ℤ) (y : ℝ) (P : ℕ)
    (hP : Squarefree P) (hpos : ∀ p : ℕ, p.Prime → p ∣ P → 0 < linearFormSolutionCount g a b p)
    (hlt : ∀ p : ℕ, p.Prime → p ∣ P → linearFormSolutionCount g a b p < p) (d : ℕ) :
    (linearFormsBoundingSieve g a b y P hP hpos hlt).multSum d =
      (linearFormsCongruenceCount g a b y d : ℝ) := by
  rw [BoundingSieve.multSum, ← Finset.sum_filter, linearFormsBoundingSieve_support,
    linearFormsCongruenceCount_def]
  simp_rw [linearFormsBoundingSieve_weights]; rw [sum_filter_image_card_eq]
  congr 2; ext n; simp [Int.natCast_dvd]

/-- Level-$d$ remainder bound $|R_d| \le \rho(d)$ for `Int.linearFormsBoundingSieve` ($d \ge 1$). -/
theorem abs_linearFormsBoundingSieve_rem_le (g : ℕ) (a b : Fin g → ℤ) (y : ℝ) (P : ℕ)
    (hP : Squarefree P) (hpos : ∀ p : ℕ, p.Prime → p ∣ P → 0 < linearFormSolutionCount g a b p)
    (hlt : ∀ p : ℕ, p.Prime → p ∣ P → linearFormSolutionCount g a b p < p) {d : ℕ} (hd : 1 ≤ d) :
    |(linearFormsBoundingSieve g a b y P hP hpos hlt).rem d| ≤
      (linearFormSolutionCount g a b d : ℝ) := by
  rw [BoundingSieve.rem, linearFormsBoundingSieve_multSum]
  simp only [linearFormsBoundingSieve, linearFormNu_apply, show d ≠ 0 by omega, ↓reduceIte]
  rw [show linearFormsCongruenceCount g a b y d = linearFormsCongruenceCount g a b (max y 0) d by
      rw [linearFormsCongruenceCount_def, linearFormsCongruenceCount_def]; by_cases hy : 0 ≤ y
      · rw [max_eq_left hy]
      · rw [max_eq_right (not_le.mp hy).le, Nat.floor_of_nonpos (not_le.mp hy).le, Nat.floor_zero],
    show ((linearFormSolutionCount g a b d : ℝ) / (d : ℝ)) * max y 0 =
      (max y 0 / (d : ℝ)) * (linearFormSolutionCount g a b d : ℝ) by ring]
  exact abs_linearFormsCongruenceCount_sub_le g a b (le_max_right y 0) hd

private lemma nat_prime_dvd_natAbs_prod {ι : Type*} {s : Finset ι} {f : ι → ℤ} {p : ℕ}
    (hp : p.Prime) (hdvd : p ∣ (∏ i ∈ s, f i).natAbs) : ∃ i ∈ s, p ∣ (f i).natAbs := by
  induction s using Finset.cons_induction with
  | empty => simp [hp.not_dvd_one] at hdvd
  | cons a t _ ih =>
    rw [Finset.prod_cons, Int.natAbs_mul] at hdvd
    exact (hp.dvd_mul.mp hdvd).elim (⟨a, Finset.mem_cons_self a t, ·⟩)
      fun h ↦ let ⟨b, hb, hbp⟩ := ih h; ⟨b, Finset.mem_cons_of_mem hb, hbp⟩

/-- Sifting reduction $\mathcal{N}(g, a, b; y) \le z + S(\mathcal{A}_{a,b}(y), P(z))$. -/
theorem linearFormsPrimeCount_le_add_siftedCount (g : ℕ) {a b : Fin g → ℤ}
    (ha : ∀ i : Fin g, 1 ≤ a i) (hb : ∀ i : Fin g, 0 ≤ b i) (y : ℝ) (z : ℕ) :
    linearFormsPrimeCount g a b y ≤ z + linearFormsSiftedCount g a b y (primorial z) := by
  classical
  refine (Finset.card_le_card (t := Finset.Icc 1 z ∪ (Finset.Icc 1 ⌊y⌋₊).filter
      fun n : ℕ ↦ (∏ i : Fin g, (a i * (n : ℤ) + b i)).natAbs.gcd (primorial z) = 1)
    fun n hn ↦ ?_).trans ((Finset.card_union_le _ _).trans (by simp [linearFormsSiftedCount_def]))
  rw [mem_linearFormsPrimeFinset_iff] at hn; simp only [Finset.mem_union, Finset.mem_Icc,
    Finset.mem_filter]
  by_cases hnz : n ≤ z; · exact Or.inl ⟨hn.1.1, hnz⟩
  refine Or.inr ⟨hn.1, Nat.coprime_of_dvd fun p hp hdvd_abs hdvd_prim ↦ ?_⟩
  obtain ⟨i, _, hi_dvd⟩ := nat_prime_dvd_natAbs_prod hp hdvd_abs
  obtain ⟨q, hq, hqi⟩ := hn.2 i; rw [hqi, Int.natAbs_natCast] at hi_dvd
  have hp_eq_q : p = q := ((hq.dvd_iff_eq hp.ne_one).mp hi_dvd).symm
  have hn_le_q : (n : ℤ) ≤ (q : ℤ) := by have := ha i; have := hb i; nlinarith
  exact hnz ((Int.ofNat_le.mp hn_le_q).trans (hp_eq_q ▸ hp.dvd_primorial_iff.mp hdvd_prim))

/-- Prime-argument sifting reduction $\mathcal{M}(g, a, b; y) \le z + S(\dots)$ ($a_i \ge 1$). -/
theorem primeLinearFormsCount_le_add_siftedCount (g : ℕ) {a b : Fin g → ℤ}
    (ha : ∀ i : Fin g, 1 ≤ a i) (hb : ∀ i : Fin g, 0 ≤ b i) (y : ℝ) (z : ℕ) :
    primeLinearFormsCount g a b y ≤
      z + linearFormsSiftedCount (g + 1) (Fin.cons 1 a) (Fin.cons 0 b) y (primorial z) := by
  rw [primeLinearFormsCount_eq_linearFormsPrimeCount_cons]
  exact linearFormsPrimeCount_le_add_siftedCount (g + 1)
    (Fin.forall_fin_succ.mpr ⟨le_rfl, ha⟩) (Fin.forall_fin_succ.mpr ⟨le_rfl, hb⟩) y z

/-- Unconditional Selberg $\Lambda^2$-sieve upper bound for $g$ integer linear forms ($z \ge 1$). -/
theorem linearFormsSiftedCount_le_div_selbergSum_add (g : ℕ) (a b : Fin g → ℤ) (y : ℝ) (P : ℕ)
    (hP : Squarefree P) (hpos : ∀ p : ℕ, p.Prime → p ∣ P → 0 < linearFormSolutionCount g a b p)
    (hlt : ∀ p : ℕ, p.Prime → p ∣ P → linearFormSolutionCount g a b p < p) {z : ℕ} (hz : 1 ≤ z) :
    (linearFormsSiftedCount g a b y P : ℝ) ≤
      max y 0 / (linearFormsBoundingSieve g a b y P hP hpos hlt).selbergSum z +
        ∑ d₁ ∈ P.divisors.filter (fun d : ℕ ↦ d ≤ z), ∑ d₂ ∈ P.divisors.filter (fun d : ℕ ↦ d ≤ z),
          (linearFormSolutionCount g a b (d₁.lcm d₂) : ℝ) := by
  have hmain := (linearFormsBoundingSieve g a b y P hP hpos hlt).siftedSum_le_div_selbergSum_add hz
  rw [linearFormsBoundingSieve_siftedSum, linearFormsBoundingSieve_prodPrimes,
    linearFormsBoundingSieve_totalMass] at hmain
  exact hmain.trans (add_le_add_right (Finset.sum_le_sum fun d₁ hd₁ ↦
    Finset.sum_le_sum fun d₂ hd₂ ↦ abs_linearFormsBoundingSieve_rem_le g a b y P hP hpos hlt
      (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP.ne_zero (Nat.lcm_dvd
        (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd₁).1)
        (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd₂).1))))) _)

private lemma prod_primeFactors_inv_one_sub_inv_eq_div_totient {q : ℕ} (hq : 1 ≤ q) :
    (∏ p ∈ q.primeFactors, ((1 : ℝ) - 1 / ↑p)⁻¹) = ↑q / ↑q.totient := by
  have htot : (q.totient : ℝ) = q * ∏ p ∈ q.primeFactors, ((1 : ℝ) - 1 / ↑p) := by
    simpa [one_div] using congrArg (Rat.cast : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors q)
  have htot_pos : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  rw [Finset.prod_inv_distrib, inv_eq_one_div, div_eq_div_iff
    (right_ne_zero_of_mul (htot ▸ htot_pos.ne')) htot_pos.ne', htot, one_mul, mul_comm]

end Int

end

/-! ## Part B.1: divisor-sum lower bounds used for the Selberg sum (own route) -/

@[expose] public section

open Finset

namespace Erdos244RomanoffFC

/-- Split `n ∈ [1, N]` as `n = q ^ k * m` with `q ∤ m`. -/
theorem sum_Icc_qadic {q : ℕ} (hq : q.Prime) (N : ℕ) (f : ℕ → ℝ) :
    ∑ n ∈ Icc 1 N, f n =
      ∑ k ∈ range (N + 1), ∑ m ∈ (Icc 1 (N / q ^ k)).filter (fun m ↦ ¬ q ∣ m), f (q ^ k * m) := by
  rw [Finset.sum_sigma']
  symm
  refine Finset.sum_bij' (fun x _ ↦ q ^ x.1 * x.2)
    (fun n _ ↦ ⟨n.factorization q, n / q ^ n.factorization q⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨k, m⟩ hx
    simp only [mem_sigma, mem_range, mem_filter, mem_Icc] at hx ⊢
    obtain ⟨_, ⟨hm1, hmN⟩, _⟩ := hx
    refine ⟨Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hq.ne_zero) (by omega)), ?_⟩
    have := (Nat.le_div_iff_mul_le (pow_pos hq.pos k)).mp hmN
    linarith [mul_comm m (q ^ k)]
  · intro n hn
    simp only [mem_Icc] at hn
    have hn0 : n ≠ 0 := by omega
    simp only [mem_sigma, mem_range, mem_filter, mem_Icc]
    have hpow : q ^ n.factorization q ≤ n := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n q)
    have hpos : 0 < q ^ n.factorization q := pow_pos hq.pos _
    refine ⟨?_, ⟨?_, ?_⟩, Nat.not_dvd_ordCompl hq hn0⟩
    · have : n.factorization q < q ^ n.factorization q := Nat.lt_pow_self hq.one_lt
      omega
    · exact Nat.div_pos hpow hpos
    · exact Nat.div_le_div_right hn.2
  · rintro ⟨k, m⟩ hx
    simp only [mem_sigma, mem_range, mem_filter, mem_Icc] at hx
    obtain ⟨_, ⟨hm1, _⟩, hqm⟩ := hx
    have hm0 : m ≠ 0 := by omega
    have hfac : (q ^ k * m).factorization q = k := by
      rw [Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) hm0, Finsupp.add_apply,
        Nat.Prime.factorization_pow hq, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd hqm, add_zero]
    simp only [hfac, Sigma.mk.injEq, heq_eq_eq, true_and]
    exact Nat.mul_div_cancel_left m (pow_pos hq.pos k)
  · intro n _
    exact Nat.ordProj_mul_ordCompl_eq_self n q
  · intro _ _
    rfl

/-- Partial sums of `∑ (k+1) / q^k` over `k ≥ 1`. -/
theorem sum_Ico_succ_div_pow_le {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    ∑ k ∈ Ico 1 n, ((k : ℝ) + 1) / (q : ℝ) ^ k ≤ (2 * q - 1) / ((q : ℝ) - 1) ^ 2 := by
  set r : ℝ := 1 / q with hr
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by rw [hr, div_lt_one (by linarith)]; linarith
  have hnorm : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  have hs : HasSum (fun k : ℕ ↦ ((k : ℝ) + 1) * r ^ k) (r / (1 - r) ^ 2 + (1 - r)⁻¹) := by
    have := (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).add (hasSum_geometric_of_lt_one hr0 hr1)
    simpa [add_mul] using this
  have hterm : ∀ k : ℕ, ((k : ℝ) + 1) / (q : ℝ) ^ k = ((k : ℝ) + 1) * r ^ k := by
    intro k; rw [hr, one_div, inv_pow, div_eq_mul_inv]
  have hle := sum_le_hasSum (range n) (fun k _ ↦ by positivity) hs
  have hsplit : ∑ k ∈ range n, ((k : ℝ) + 1) * r ^ k =
      ∑ k ∈ Ico 1 n, ((k : ℝ) + 1) * r ^ k + (if 0 < n then 1 else 0) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) hn]
      simp [hn, add_comm]
  rw [Finset.sum_congr rfl (fun k _ ↦ hterm k)]
  have hval : r / (1 - r) ^ 2 + (1 - r)⁻¹ - 1 = (2 * q - 1) / ((q : ℝ) - 1) ^ 2 := by
    have hq1 : (q : ℝ) - 1 ≠ 0 := by linarith
    have h1r : 1 - r = ((q : ℝ) - 1) / q := by rw [hr]; field_simp
    rw [h1r, hr]; field_simp; ring
  rw [← hval]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, hval]
    apply div_nonneg <;> nlinarith
  · rw [hsplit] at hle; simp only [hn, ↓reduceIte] at hle; linarith

/-- Truncated Selberg-type sum over squarefree products of primes from `S`. -/
noncomputable def lSum (w : ℕ → ℝ) (S : Finset ℕ) (N : ℕ) : ℝ :=
  ∑ T ∈ S.powerset, if (∏ p ∈ T, p) ≤ N then ∏ p ∈ T, w p else 0

/-- `∑ τ(n)/n` over `n ≤ N` whose prime factors lie in `S`. -/
noncomputable def rSum (S : Finset ℕ) (N : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 N, if n.primeFactors ⊆ S then (n.divisors.card : ℝ) / n else 0

theorem rSum_nonneg (S : Finset ℕ) (N : ℕ) : 0 ≤ rSum S N :=
  Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity

theorem rSum_mono (S : Finset ℕ) {M N : ℕ} (h : M ≤ N) : rSum S M ≤ rSum S N :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl h)
    fun _ _ _ ↦ by split_ifs <;> positivity

theorem lSum_insert (w : ℕ → ℝ) {S : Finset ℕ} {q : ℕ} (hqS : q ∉ S) (hq : 0 < q) (N : ℕ) :
    lSum w (insert q S) N = lSum w S N + w q * lSum w S (N / q) := by
  classical
  unfold lSum
  rw [Finset.sum_powerset_insert hqS, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  have hqT : q ∉ T := fun h ↦ hqS (Finset.mem_powerset.mp hT h)
  rw [Finset.prod_insert hqT, Finset.prod_insert hqT]
  by_cases h : ∏ p ∈ T, p ≤ N / q
  · have h' : q * ∏ p ∈ T, p ≤ N := by
      rw [mul_comm]; exact (Nat.le_div_iff_mul_le hq).mp h
    simp [h, h']
  · have h' : ¬ q * ∏ p ∈ T, p ≤ N := by
      rw [mul_comm]; exact fun h2 ↦ h ((Nat.le_div_iff_mul_le hq).mpr h2)
    simp [h, h']

theorem card_divisors_pow_mul {q : ℕ} (hq : q.Prime) (k : ℕ) {m : ℕ} (hqm : ¬ q ∣ m) :
    ((q ^ k * m).divisors.card : ℝ) = (k + 1) * (m.divisors.card : ℝ) := by
  have hcop : (q ^ k).Coprime m := Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hq).2 hqm)
  rw [Nat.Coprime.card_divisors_mul hcop, Nat.divisors_prime_pow hq k, Finset.card_map,
    Finset.card_range]
  push_cast; ring

/-- The key comparison `∑ τ(n)/n ≤ ∑_{d ≤ N} g(d)` when `g(p) ≥ ∑_{k≥1} (k+1)/p^k`. -/
theorem rSum_le_lSum (w : ℕ → ℝ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (hw : ∀ p ∈ S, (2 * (p : ℝ) - 1) / ((p : ℝ) - 1) ^ 2 ≤ w p) :
    ∀ N : ℕ, rSum S N ≤ lSum w S N := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro N
    unfold rSum lSum
    simp only [Finset.subset_empty, Nat.primeFactors_eq_empty, Finset.powerset_empty,
      Finset.sum_singleton, Finset.prod_empty]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · rw [Finset.sum_eq_single 1]
      · have h1 : 1 ≤ N := hN
        simp [h1]
      · intro n hn hn1
        simp only [Finset.mem_Icc] at hn
        simp only [ite_eq_right_iff]; intro h; omega
      · intro h; simp at h; omega
  | @insert q S' hqS ih =>
    intro N
    have hq : q.Prime := hS q (Finset.mem_insert_self _ _)
    have hS' : ∀ p ∈ S', p.Prime := fun p hp ↦ hS p (Finset.mem_insert_of_mem hp)
    have hw' : ∀ p ∈ S', (2 * (p : ℝ) - 1) / ((p : ℝ) - 1) ^ 2 ≤ w p :=
      fun p hp ↦ hw p (Finset.mem_insert_of_mem hp)
    have ih' := ih hS' hw'
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
    have hc0 : 0 ≤ (2 * (q : ℝ) - 1) / ((q : ℝ) - 1) ^ 2 := by
      apply div_nonneg <;> nlinarith
    have hwq : (2 * (q : ℝ) - 1) / ((q : ℝ) - 1) ^ 2 ≤ w q := hw q (Finset.mem_insert_self _ _)
    -- termwise bound after the q-adic split
    have hstep : rSum (insert q S') N ≤
        ∑ k ∈ range (N + 1), ((k : ℝ) + 1) / (q : ℝ) ^ k * rSum S' (N / q ^ k) := by
      unfold rSum
      rw [sum_Icc_qadic hq]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset (fun m ↦ ¬ q ∣ m) _) ?_).trans' ?_
      · intro m _ _; split_ifs <;> positivity
      refine Finset.sum_le_sum fun m hm ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm
      obtain ⟨⟨hm1, _⟩, hqm⟩ := hm
      have hm0 : m ≠ 0 := by omega
      have hqk0 : q ^ k ≠ 0 := pow_ne_zero _ hq.ne_zero
      split_ifs with h1 h2 h2
      · rw [card_divisors_pow_mul hq k hqm]
        push_cast
        have : (0 : ℝ) < q ^ k := by positivity
        field_simp
        rfl
      · exfalso; apply h2
        intro p hp
        have hp' : p ∈ (q ^ k * m).primeFactors :=
          Nat.primeFactors_mono (dvd_mul_left m _) (mul_ne_zero hqk0 hm0) hp
        rcases Finset.mem_insert.mp (h1 hp') with rfl | h
        · exact absurd (Nat.dvd_of_mem_primeFactors hp) hqm
        · exact h
      · positivity
      · simp
    refine hstep.trans ?_
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < N + 1)]
    simp only [CharP.cast_eq_zero, zero_add, pow_zero, div_one, one_mul, Nat.div_one]
    rw [lSum_insert w hqS hq.pos]
    have htail : ∑ k ∈ Ico 1 (N + 1), ((k : ℝ) + 1) / (q : ℝ) ^ k * rSum S' (N / q ^ k) ≤
        w q * lSum w S' (N / q) := by
      calc _ ≤ ∑ k ∈ Ico 1 (N + 1), ((k : ℝ) + 1) / (q : ℝ) ^ k * rSum S' (N / q) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
            gcongr
            apply rSum_mono
            exact Nat.div_le_div_left (by simpa using Nat.pow_le_pow_right hq.pos hk1) hq.pos
        _ = (∑ k ∈ Ico 1 (N + 1), ((k : ℝ) + 1) / (q : ℝ) ^ k) * rSum S' (N / q) := by
            rw [Finset.sum_mul]
        _ ≤ w q * rSum S' (N / q) := by
            gcongr
            · exact rSum_nonneg _ _
            · exact (sum_Ico_succ_div_pow_le hq.two_le _).trans hwq
        _ ≤ w q * lSum w S' (N / q) := by
            gcongr
            · exact hc0.trans hwq
            · exact ih' _
    linarith [ih' N]

/-- Pairing step: `(∑_{a ≤ M} 1/a)^2 ≤ ∑_{n ≤ M^2} τ(n)/n` over `S`-factored integers. -/
theorem sq_sum_inv_le_rSum (S : Finset ℕ) {M N : ℕ} (hMN : M * M ≤ N) :
    (∑ a ∈ (Icc 1 M).filter (fun a ↦ a.primeFactors ⊆ S), (1 : ℝ) / a) ^ 2 ≤ rSum S N := by
  classical
  set A := (Icc 1 M).filter (fun a ↦ a.primeFactors ⊆ S) with hA
  rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
  have hmaps : ∀ x ∈ A ×ˢ A, x.1 * x.2 ∈ Icc 1 N := by
    intro x hx
    simp only [hA, Finset.mem_product, Finset.mem_filter, Finset.mem_Icc] at hx
    simp only [Finset.mem_Icc]
    refine ⟨Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by omega) (by omega)), ?_⟩
    exact (Nat.mul_le_mul hx.1.1.2 hx.2.1.2).trans hMN
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  unfold rSum
  refine Finset.sum_le_sum fun n hn ↦ ?_
  have hfib : ∀ x ∈ (A ×ˢ A).filter (fun x ↦ x.1 * x.2 = n),
      (1 : ℝ) / x.1 * (1 / x.2) = 1 / n := by
    intro x hx
    simp only [Finset.mem_filter] at hx
    rw [← hx.2]; push_cast; ring
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, nsmul_eq_mul]
  by_cases hne : ((A ×ˢ A).filter (fun x ↦ x.1 * x.2 = n)).Nonempty
  · obtain ⟨x, hx⟩ := hne
    simp only [hA, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
    have hsub : n.primeFactors ⊆ S := by
      rw [← hx.2, Nat.primeFactors_mul (by omega) (by omega)]
      exact Finset.union_subset hx.1.1.2 hx.1.2.2
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hsub h), mul_one_div]
    gcongr
    refine Finset.card_le_card_of_injOn (fun x ↦ x.1) ?_ ?_
    · intro y hy
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product] at hy
      have : y.1 ∈ n.divisors := by
        rw [Nat.mem_divisors]
        refine ⟨⟨y.2, hy.2.symm⟩, ?_⟩
        simp only [Finset.mem_Icc] at hn; omega
      exact this
    · intro y hy z hz hyz
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product, hA,
        Finset.mem_filter, Finset.mem_Icc] at hy hz
      have hy1 : y.1 ≠ 0 := by omega
      have h2 : y.2 = z.2 := by
        have : y.1 * y.2 = y.1 * z.2 := by rw [hy.2, show y.1 = z.1 from hyz, hz.2]
        exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hy1) this
      exact Prod.ext hyz h2
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul]
    split_ifs <;> positivity

/-- `∑_{a ≤ M, (a, T) = 1} 1/a`. -/
noncomputable def hSum (T : Finset ℕ) (M : ℕ) : ℝ :=
  ∑ a ∈ Icc 1 M, if Disjoint a.primeFactors T then (1 : ℝ) / a else 0

theorem hSum_nonneg (T : Finset ℕ) (M : ℕ) : 0 ≤ hSum T M :=
  Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity

theorem hSum_mono (T : Finset ℕ) {M N : ℕ} (h : M ≤ N) : hSum T M ≤ hSum T N :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl h)
    fun _ _ _ ↦ by split_ifs <;> positivity

theorem sum_range_inv_pow_le {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    ∑ k ∈ range n, ((1 : ℝ) / q) ^ k ≤ (q : ℝ) / (q - 1) := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h0 : (0 : ℝ) ≤ 1 / q := by positivity
  have h1 : (1 : ℝ) / q < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hs := hasSum_geometric_of_lt_one h0 h1
  have hval : (1 - 1 / (q : ℝ))⁻¹ = q / (q - 1) := by
    have : (q : ℝ) - 1 ≠ 0 := by linarith
    field_simp
  rw [← hval]
  exact sum_le_hasSum (range n) (fun k _ ↦ by positivity) hs

/-- Coprime harmonic comparison: `H(M) ≤ ∏_{p ∈ T} p/(p-1) · ∑_{a ≤ M, (a,T)=1} 1/a`. -/
theorem harmonic_le_prod_mul_hSum (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) :
    ∀ M : ℕ, ∑ a ∈ Icc 1 M, (1 : ℝ) / a ≤ (∏ p ∈ T, (p : ℝ) / (p - 1)) * hSum T M := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    intro M
    simp [hSum]
  | @insert q T' hqT ih =>
    intro M
    have hq : q.Prime := hT q (Finset.mem_insert_self _ _)
    have ih' := ih (fun p hp ↦ hT p (Finset.mem_insert_of_mem hp)) M
    have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
    have hprod0 : 0 ≤ ∏ p ∈ T', (p : ℝ) / (p - 1) := by
      refine Finset.prod_nonneg fun p hp ↦ ?_
      have : (2 : ℝ) ≤ p := by exact_mod_cast (hT p (Finset.mem_insert_of_mem hp)).two_le
      apply div_nonneg <;> linarith
    have hstep : hSum T' M ≤ (q : ℝ) / (q - 1) * hSum (insert q T') M := by
      calc hSum T' M ≤ ∑ k ∈ range (M + 1), ((1 : ℝ) / q) ^ k * hSum (insert q T') M := by
            unfold hSum
            rw [sum_Icc_qadic hq]
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [Finset.mul_sum]
            calc _ ≤ ∑ m ∈ Icc 1 (M / q ^ k), ((1 : ℝ) / q) ^ k *
                  (if Disjoint m.primeFactors (insert q T') then (1 : ℝ) / m else 0) := by
                  refine (Finset.sum_le_sum_of_subset_of_nonneg
                    (Finset.filter_subset (fun m ↦ ¬ q ∣ m) _) ?_).trans' ?_
                  · intro m _ _; split_ifs <;> positivity
                  refine Finset.sum_le_sum fun m hm ↦ ?_
                  simp only [Finset.mem_filter, Finset.mem_Icc] at hm
                  obtain ⟨⟨hm1, _⟩, hqm⟩ := hm
                  have hm0 : m ≠ 0 := by omega
                  split_ifs with h1 h2 h2
                  · push_cast; rw [div_pow, one_pow]; field_simp; rfl
                  · exfalso; apply h2
                    rw [Finset.disjoint_insert_right]
                    refine ⟨fun h ↦ hqm (Nat.dvd_of_mem_primeFactors h), ?_⟩
                    exact Finset.disjoint_of_subset_left
                      (Nat.primeFactors_mono (dvd_mul_left m _)
                        (mul_ne_zero (pow_ne_zero _ hq.ne_zero) hm0)) h1
                  · positivity
                  · simp
              _ ≤ ∑ m ∈ Icc 1 M, ((1 : ℝ) / q) ^ k *
                  (if Disjoint m.primeFactors (insert q T') then (1 : ℝ) / m else 0) := by
                  refine Finset.sum_le_sum_of_subset_of_nonneg
                    (Finset.Icc_subset_Icc le_rfl (Nat.div_le_self _ _)) ?_
                  intro m _ _; split_ifs <;> positivity
        _ = (∑ k ∈ range (M + 1), ((1 : ℝ) / q) ^ k) * hSum (insert q T') M := by
            rw [Finset.sum_mul]
        _ ≤ (q : ℝ) / (q - 1) * hSum (insert q T') M := by
            gcongr
            · exact hSum_nonneg _ _
            · exact sum_range_inv_pow_le hq.two_le _
    rw [Finset.prod_insert hqT]
    calc _ ≤ _ := ih'
      _ ≤ (∏ p ∈ T', (p : ℝ) / (p - 1)) * ((q : ℝ) / (q - 1) * hSum (insert q T') M) := by
          gcongr
      _ = _ := by ring

end Erdos244RomanoffFC

end

/-! ## Part B.2: Selberg sum >= (log(M+1) / piH h)^2 and pairCount N h << piH(h)^2 N / log^2 N -/

@[expose] public section

open Finset Real

namespace Erdos244RomanoffFC

/-- Local solution count of `n (n + h) ≡ 0 (mod m)`. -/
noncomputable abbrev rho (h : ℕ) (m : ℕ) : ℕ :=
  Int.linearFormSolutionCount 2 (Fin.cons 1 ![1]) (Fin.cons 0 ![(h : ℤ)]) m

theorem rho_prime (h : ℕ) {p : ℕ} (hp : p.Prime) :
    rho h p = if p ∣ h then 1 else 2 := by
  have : Fact p.Prime := ⟨hp⟩
  unfold rho
  rw [Int.linearFormSolutionCount_eq_card_zmod]
  have hset : (Finset.univ.filter fun x : ZMod p ↦
      ∏ i : Fin 2, (((Fin.cons 1 ![1] : Fin 2 → ℤ) i : ZMod p) * x +
        ((Fin.cons 0 ![(h : ℤ)] : Fin 2 → ℤ) i : ZMod p)) = 0) = {0, -(h : ZMod p)} := by
    ext x
    simp [Fin.prod_univ_two, mul_eq_zero, add_eq_zero_iff_eq_neg]
  rw [hset]
  by_cases hph : p ∣ h
  · have : (h : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff h p).mpr hph
    simp [this, hph]
  · have : (0 : ZMod p) ≠ -(h : ZMod p) := by
      intro h0
      apply hph
      rw [← ZMod.natCast_eq_zero_iff]
      exact neg_eq_zero.mp h0.symm
    rw [Finset.card_pair this]
    simp [hph]

theorem rho_le (h m : ℕ) : rho h m ≤ m := by
  unfold rho Int.linearFormSolutionCount
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem rho_pos (h : ℕ) {p : ℕ} (hp : p.Prime) : 0 < rho h p := by
  rw [rho_prime h hp]; split_ifs <;> norm_num

theorem rho_lt (h : ℕ) (hh : Even h) {p : ℕ} (hp : p.Prime) : rho h p < p := by
  rw [rho_prime h hp]
  rcases hp.eq_two_or_odd' with rfl | hodd
  · simp [even_iff_two_dvd.mp hh]
  · have : 3 ≤ p := by
      rcases hodd with ⟨k, rfl⟩
      have := hp.two_le; omega
    split_ifs <;> omega

/-- `∏_{p | 2h} p / (p - 1)`. -/
noncomputable def piH (h : ℕ) : ℝ := ∏ p ∈ (2 * h).primeFactors, (p : ℝ) / (p - 1)

theorem one_le_piH (h : ℕ) : 1 ≤ piH h := by
  unfold piH
  refine Finset.one_le_prod₀ fun p hp ↦ ?_
  have : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  rw [le_div_iff₀ (by linarith)]; linarith

/-- The sifting primes coprime to `2h`. -/
noncomputable def siftS (h z : ℕ) : Finset ℕ :=
  ((range (z + 1)).filter Nat.Prime) \ (2 * h).primeFactors

theorem mem_siftS {h z p : ℕ} : p ∈ siftS h z ↔ (p ≤ z ∧ p.Prime) ∧ p ∉ (2 * h).primeFactors := by
  simp [siftS]

theorem three_le_of_mem_siftS {h z p : ℕ} (h0 : 0 < h) (hp : p ∈ siftS h z) : 3 ≤ p := by
  rw [mem_siftS] at hp
  obtain ⟨⟨_, hpp⟩, hpn⟩ := hp
  rcases hpp.eq_two_or_odd' with rfl | hodd
  · exfalso; apply hpn
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_mul_right 2 h, by omega⟩
  · rcases hodd with ⟨k, rfl⟩; have := hpp.two_le; omega

theorem lower_hSum_le (h : ℕ) {M z : ℕ} (hMz : M ≤ z) :
    hSum (2 * h).primeFactors M ≤
      ∑ a ∈ (Icc 1 M).filter (fun a ↦ a.primeFactors ⊆ siftS h z), (1 : ℝ) / a := by
  unfold hSum
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun a ha ↦ ?_
  simp only [Finset.mem_Icc] at ha
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exfalso; apply h2
    intro p hp
    rw [mem_siftS]
    refine ⟨⟨?_, Nat.prime_of_mem_primeFactors hp⟩, Finset.disjoint_left.mp h1 hp⟩
    exact (Nat.le_of_mem_primeFactors hp).trans (ha.2.trans hMz)
  · positivity
  · exact le_rfl

/-- Lower bound for the Selberg sum of the sieve for `n (n + h)`. -/
theorem selbergSum_ge (h : ℕ) (hh : Even h) (h0 : 0 < h) (N z M : ℕ) (hMz : M * M ≤ z) :
    (Real.log (M + 1) / piH h) ^ 2 ≤
      (Int.linearFormsBoundingSieve 2 (Fin.cons 1 ![1]) (Fin.cons 0 ![(h : ℤ)]) (N : ℝ)
        (primorial z) (squarefree_primorial z)
        (fun _ hp _ ↦ rho_pos h hp) (fun _ hp _ ↦ rho_lt h hh hp)).selbergSum z := by
  classical
  set s := Int.linearFormsBoundingSieve 2 (Fin.cons 1 ![1]) (Fin.cons 0 ![(h : ℤ)]) (N : ℝ)
        (primorial z) (squarefree_primorial z)
        (fun p hp _ ↦ rho_pos h hp) (fun p hp _ ↦ rho_lt h hh hp) with hs
  set S := siftS h z
  have hSprime : ∀ p ∈ S, p.Prime := fun p hp ↦ (mem_siftS.mp hp).1.2
  have hMle : M ≤ z := by
    rcases Nat.eq_zero_or_pos M with h0 | h0
    · omega
    · exact (Nat.le_mul_of_pos_right M h0).trans hMz
  -- value of the Selberg terms at primes of `S`
  have hterm : ∀ p ∈ S, s.selbergTerms p = 2 / ((p : ℝ) - 2) := by
    intro p hp
    have hp3 := three_le_of_mem_siftS h0 hp
    have hpp := hSprime p hp
    have hph : ¬ p ∣ h := by
      intro hd; apply (mem_siftS.mp hp).2
      exact Nat.mem_primeFactors.mpr ⟨hpp, dvd_mul_of_dvd_right hd 2, by omega⟩
    rw [BoundingSieve.selbergTerms_apply, Nat.Prime.primeFactors hpp, Finset.prod_singleton]
    simp only [hs, Int.linearFormsBoundingSieve_nu, Int.linearFormNu_apply, hpp.ne_zero,
      ↓reduceIte]
    rw [show Int.linearFormSolutionCount 2 (Fin.cons 1 ![1]) (Fin.cons 0 ![(h : ℤ)]) p = rho h p
      from rfl, rho_prime h hpp, ite_eq_right hph]
    have : (3 : ℝ) ≤ p := by exact_mod_cast hp3
    have h1 : (p : ℝ) - 2 ≠ 0 := by linarith
    have h2 : (p : ℝ) ≠ 0 := by linarith
    field_simp
    push_cast
    field_simp
  -- lSum ≤ selbergSum
  have hl : lSum (fun p ↦ 2 / ((p : ℝ) - 2)) S z ≤ s.selbergSum z := by
    unfold lSum
    rw [← Finset.sum_filter]
    have hinj : Set.InjOn (fun T : Finset ℕ ↦ ∏ p ∈ T, p)
        ((S.powerset.filter fun T ↦ ∏ p ∈ T, p ≤ z) : Set (Finset ℕ)) := by
      intro T hT T' hT' heq
      simp only [Finset.coe_filter, Finset.mem_powerset, Set.mem_ofPred_eq] at hT hT'
      have h1 := Nat.primeFactors_prod (s := T) fun p hp ↦ hSprime p (hT.1 hp)
      have h2 := Nat.primeFactors_prod (s := T') fun p hp ↦ hSprime p (hT'.1 hp)
      simp only at heq
      rw [← h1, ← h2, heq]
    calc _ ≤ ∑ T ∈ S.powerset.filter (fun T ↦ ∏ p ∈ T, p ≤ z), s.selbergTerms (∏ p ∈ T, p) := by
          refine Finset.sum_le_sum fun T hT ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_powerset] at hT
          rw [ArithmeticFunction.IsMultiplicative.map_prod_of_prime
            BoundingSieve.selbergTerms_isMultiplicative T (fun p hp ↦ hSprime p (hT.1 hp))]
          exact le_of_eq (Finset.prod_congr rfl fun p hp ↦ (hterm p (hT.1 hp)).symm)
      _ = ∑ l ∈ (S.powerset.filter (fun T ↦ ∏ p ∈ T, p ≤ z)).image (fun T ↦ ∏ p ∈ T, p),
            s.selbergTerms l := (Finset.sum_image hinj).symm
      _ ≤ s.selbergSum z := by
          rw [BoundingSieve.selbergSum_def]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
          · intro l hl
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_powerset] at hl
            obtain ⟨T, ⟨hTS, hTz⟩, rfl⟩ := hl
            simp only [Finset.mem_filter, Nat.mem_divisors]
            refine ⟨⟨?_, (Nat.pos_of_ne_zero (squarefree_primorial z).ne_zero).ne'⟩, hTz⟩
            simp only [hs, Int.linearFormsBoundingSieve_prodPrimes]
            rw [primorial]
            refine Finset.prod_dvd_prod_of_subset _ _ _ fun p hp ↦ ?_
            have := mem_siftS.mp (hTS hp)
            simp [this.1.1, this.1.2]
          · intro l hl _
            simp only [Finset.mem_filter, Nat.mem_divisors] at hl
            exact (BoundingSieve.selbergTerms_pos hl.1.1).le
  have hw : ∀ p ∈ S, (2 * (p : ℝ) - 1) / ((p : ℝ) - 1) ^ 2 ≤ 2 / ((p : ℝ) - 2) := by
    intro p hp
    have : (3 : ℝ) ≤ p := by exact_mod_cast three_le_of_mem_siftS h0 hp
    rw [div_le_div_iff₀ (by nlinarith) (by linarith)]
    nlinarith
  have hr := rSum_le_lSum _ S hSprime hw z
  have hq := sq_sum_inv_le_rSum S hMz
  have hlow := lower_hSum_le h (z := z) hMle
  have hharm := harmonic_le_prod_mul_hSum (2 * h).primeFactors
    (fun p hp ↦ Nat.prime_of_mem_primeFactors hp) M
  have hlog : Real.log (M + 1) ≤ ∑ a ∈ Icc 1 M, (1 : ℝ) / a := by
    have := log_add_one_le_harmonic M
    rw [harmonic_eq_sum_Icc] at this
    push_cast at this
    simp only [one_div]; exact this
  have hpi := one_le_piH h
  have h0 : 0 ≤ Real.log (M + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg M : (0:ℝ) ≤ M)])
  have key : Real.log (M + 1) / piH h ≤ hSum (2 * h).primeFactors M := by
    rw [div_le_iff₀ (by linarith), mul_comm]
    exact hlog.trans hharm
  have key2 : (Real.log (M + 1) / piH h) ^ 2 ≤
      (∑ a ∈ (Icc 1 M).filter (fun a ↦ a.primeFactors ⊆ S), (1 : ℝ) / a) ^ 2 := by
    exact pow_le_pow_left₀ (div_nonneg h0 (by linarith)) (key.trans hlow) 2
  linarith

/-- Primes `p ≤ N` with `p + h` prime. -/
noncomputable def pairCount (N h : ℕ) : ℕ :=
  ((Icc 1 N).filter (fun p ↦ p.Prime ∧ (p + h).Prime)).card

theorem pairCount_le_sieve (h : ℕ) (hh : Even h) (h0 : 0 < h) (N z M : ℕ) (hMz : M * M ≤ z)
    (hM : 0 < M) :
    (pairCount N h : ℝ) ≤ z + (z : ℝ) ^ 4 + N * (piH h / Real.log (M + 1)) ^ 2 := by
  classical
  have hz : 1 ≤ z := le_trans (Nat.one_le_iff_ne_zero.mpr (by positivity)) hMz
  have hcount : pairCount N h ≤ Int.primeLinearFormsCount 1 ![1] ![(h : ℤ)] (N : ℝ) := by
    unfold pairCount Int.primeLinearFormsCount
    refine Finset.card_le_card fun p hp ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp
    rw [Int.mem_primeLinearFormsFinset_iff, Nat.floor_natCast]
    refine ⟨hp.1, hp.2.1, fun i ↦ ⟨p + h, hp.2.2, ?_⟩⟩
    fin_cases i; simp
  have hred := Int.primeLinearFormsCount_le_add_siftedCount 1 (a := ![1]) (b := ![(h : ℤ)])
    (fun i ↦ by fin_cases i; simp) (fun i ↦ by fin_cases i; simp) (N : ℝ) z
  have hsel := Int.linearFormsSiftedCount_le_div_selbergSum_add 2 (Fin.cons 1 ![1])
    (Fin.cons 0 ![(h : ℤ)]) (N : ℝ) (primorial z) (squarefree_primorial z)
    (fun p hp _ ↦ rho_pos h hp) (fun p hp _ ↦ rho_lt h hh hp) hz
  have hG := selbergSum_ge h hh h0 N z M hMz
  have hlogpos : 0 < Real.log (M + 1) := Real.log_pos (by
    have : (1 : ℝ) ≤ M := by exact_mod_cast hM
    linarith)
  have hpi := one_le_piH h
  have hGpos : 0 < (Real.log (M + 1) / piH h) ^ 2 := by positivity
  -- main term
  have hmain : max (N : ℝ) 0 /
      (Int.linearFormsBoundingSieve 2 (Fin.cons 1 ![1]) (Fin.cons 0 ![(h : ℤ)]) (N : ℝ)
        (primorial z) (squarefree_primorial z)
        (fun p hp _ ↦ rho_pos h hp) (fun p hp _ ↦ rho_lt h hh hp)).selbergSum z ≤
      N * (piH h / Real.log (M + 1)) ^ 2 := by
    rw [max_eq_left (Nat.cast_nonneg N)]
    calc _ ≤ (N : ℝ) / (Real.log (M + 1) / piH h) ^ 2 :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg N) hGpos hG
      _ = _ := by rw [div_pow, div_pow, div_div_eq_mul_div, mul_div_assoc]
  -- error term
  have herr : ∑ d₁ ∈ (primorial z).divisors.filter (fun d : ℕ ↦ d ≤ z),
      ∑ d₂ ∈ (primorial z).divisors.filter (fun d : ℕ ↦ d ≤ z),
        (Int.linearFormSolutionCount 2 (Fin.cons 1 ![1]) (Fin.cons 0 ![(h : ℤ)])
          (d₁.lcm d₂) : ℝ) ≤ (z : ℝ) ^ 4 := by
    set D := (primorial z).divisors.filter (fun d : ℕ ↦ d ≤ z)
    have hD : D.card ≤ z := by
      calc D.card ≤ (Icc 1 z).card := Finset.card_le_card fun d hd ↦ by
            simp only [D, Finset.mem_filter, Nat.mem_divisors] at hd
            simp only [Finset.mem_Icc]
            exact ⟨Nat.pos_of_dvd_of_pos hd.1.1 (primorial_pos z), hd.2⟩
        _ = z := by simp
    have hterm : ∀ d₁ ∈ D, ∀ d₂ ∈ D,
        (Int.linearFormSolutionCount 2 (Fin.cons 1 ![1]) (Fin.cons 0 ![(h : ℤ)])
          (d₁.lcm d₂) : ℝ) ≤ (z : ℝ) * z := by
      intro d₁ h₁ d₂ h₂
      simp only [D, Finset.mem_filter] at h₁ h₂
      have h1 := rho_le h (d₁.lcm d₂)
      have h2 : d₁.lcm d₂ ≤ d₁ * d₂ := Nat.le_of_dvd
        (Nat.mul_pos (Nat.pos_of_mem_divisors h₁.1) (Nat.pos_of_mem_divisors h₂.1))
        (Nat.lcm_dvd_mul d₁ d₂)
      have h3 : d₁ * d₂ ≤ z * z := Nat.mul_le_mul h₁.2 h₂.2
      exact_mod_cast h1.trans (h2.trans h3)
    calc _ ≤ ∑ d₁ ∈ D, ∑ d₂ ∈ D, (z : ℝ) * z :=
          Finset.sum_le_sum fun d₁ h₁ ↦ Finset.sum_le_sum fun d₂ h₂ ↦ hterm d₁ h₁ d₂ h₂
      _ = (D.card : ℝ) * (D.card * (z * z)) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (z : ℝ) * (z * (z * z)) := by
          have : (D.card : ℝ) ≤ z := by exact_mod_cast hD
          gcongr
      _ = (z : ℝ) ^ 4 := by ring
  have h1 : (pairCount N h : ℝ) ≤ z +
      (Int.linearFormsSiftedCount (1 + 1) (Fin.cons 1 ![1]) (Fin.cons 0 ![(h : ℤ)]) (N : ℝ)
        (primorial z) : ℝ) := by
    exact_mod_cast hcount.trans hred
  have h2 : (Int.linearFormsSiftedCount (1 + 1) (Fin.cons 1 ![1]) (Fin.cons 0 ![(h : ℤ)]) (N : ℝ)
        (primorial z) : ℝ) ≤ N * (piH h / Real.log (M + 1)) ^ 2 + (z : ℝ) ^ 4 :=
    hsel.trans (add_le_add hmain herr)
  linarith

theorem pairCount_le_one_of_odd {h : ℕ} (hh : ¬ Even h) (N : ℕ) : pairCount N h ≤ 1 := by
  unfold pairCount
  refine (Finset.card_le_card (t := {2}) fun p hp ↦ ?_).trans (by simp)
  simp only [Finset.mem_filter] at hp
  obtain ⟨_, hp, hph⟩ := hp
  rcases hp.eq_two_or_odd' with rfl | hodd
  · simp
  · exfalso
    have heven : Even (p + h) := by
      rw [Nat.even_add]; exact ⟨fun h1 ↦ absurd h1 (Nat.not_even_iff_odd.mpr hodd),
        fun h2 ↦ absurd h2 hh⟩
    rcases hph.eq_two_or_odd' with h2 | h2
    · have := hp.two_le; have : 1 ≤ h := by
        rcases Nat.eq_zero_or_pos h with rfl | h0
        · exact absurd (by decide : Even 0) hh
        · exact h0
      omega
    · exact (Nat.not_even_iff_odd.mpr h2) heven

/-- **Prime-pair sieve bound.** For `h ≥ 1` and `N ≥ 2`,
`#{p ≤ N : p, p + h prime} ≤ 1 + 432 (∏_{p | 2h} p/(p-1))^2 N / log^2 N`. -/
theorem pairCount_le (h : ℕ) (h0 : 0 < h) {N : ℕ} (hN : 2 ≤ N) :
    (pairCount N h : ℝ) ≤ 1 + 432 * piH h ^ 2 * N / Real.log N ^ 2 := by
  have hpi := one_le_piH h
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlogN : 0 < Real.log N := Real.log_pos (by linarith)
  have hrest : 0 ≤ 432 * piH h ^ 2 * N / Real.log N ^ 2 := by positivity
  by_cases hh : Even h
  swap
  · have := pairCount_le_one_of_odd hh N
    have : (pairCount N h : ℝ) ≤ 1 := by exact_mod_cast this
    linarith
  set t : ℝ := (N : ℝ) ^ ((1 : ℝ) / 12) with ht
  have ht1 : 1 ≤ t := Real.one_le_rpow (by linarith) (by norm_num)
  have htN : t ^ 12 = N := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have ht1' : 1 < t := by
    by_contra hc
    have : t = 1 := le_antisymm (not_lt.mp hc) ht1
    rw [this] at htN; norm_num at htN; linarith
  set M := ⌊t⌋₊ with hM
  have hM1 : 1 ≤ M := Nat.le_floor (by simpa using ht1)
  have hMt : (M : ℝ) ≤ t := Nat.floor_le (by linarith)
  have htM : t < M + 1 := Nat.lt_floor_add_one t
  have hmain := pairCount_le_sieve h hh h0 N (M * M) M le_rfl hM1
  have hlogt : 0 < Real.log t := Real.log_pos ht1'
  have hlogN' : Real.log N = 12 * Real.log t := by
    rw [← htN, Real.log_pow]; norm_num
  have hlogM : Real.log t ≤ Real.log (M + 1) := Real.log_le_log (by linarith) htM.le
  have hlogt_le : Real.log t ≤ t := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  -- main term
  have hA : (N : ℝ) * (piH h / Real.log (M + 1)) ^ 2 ≤ 144 * piH h ^ 2 * N / Real.log N ^ 2 := by
    rw [hlogN', div_pow]
    have : piH h ^ 2 / Real.log (M + 1) ^ 2 ≤ piH h ^ 2 / Real.log t ^ 2 := by
      gcongr
    calc _ ≤ (N : ℝ) * (piH h ^ 2 / Real.log t ^ 2) := by gcongr
      _ = _ := by field_simp; ring
  -- small terms
  have hz : ((M * M : ℕ) : ℝ) + ((M * M : ℕ) : ℝ) ^ 4 ≤ 288 * N / Real.log N ^ 2 := by
    push_cast
    have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM1
    have h1 : (M : ℝ) * M + ((M : ℝ) * M) ^ 4 ≤ 2 * t ^ 8 := by
      have : (M : ℝ) * M ≤ t ^ 2 := by nlinarith
      have h8 : ((M : ℝ) * M) ^ 4 ≤ t ^ 8 := by
        calc ((M : ℝ) * M) ^ 4 ≤ (t ^ 2) ^ 4 := by gcongr
          _ = t ^ 8 := by ring
      have : t ^ 2 ≤ t ^ 8 := pow_le_pow_right₀ ht1 (by norm_num)
      nlinarith
    have h2 : 2 * t ^ 8 ≤ 288 * N / Real.log N ^ 2 := by
      rw [le_div_iff₀ (by positivity), hlogN', ← htN]
      have hl2 : Real.log t ^ 2 ≤ t ^ 2 := by
        exact pow_le_pow_left₀ hlogt.le hlogt_le 2
      have : t ^ 10 ≤ t ^ 12 := pow_le_pow_right₀ ht1 (by norm_num)
      nlinarith [pow_pos (by linarith : (0:ℝ) < t) 8]
    linarith
  have hfin : (288 : ℝ) * N / Real.log N ^ 2 ≤ 288 * piH h ^ 2 * N / Real.log N ^ 2 := by
    gcongr
    nlinarith
  calc (pairCount N h : ℝ) ≤ _ := hmain
    _ ≤ 288 * piH h ^ 2 * N / Real.log N ^ 2 + 144 * piH h ^ 2 * N / Real.log N ^ 2 := by
        linarith
    _ ≤ 1 + 432 * piH h ^ 2 * N / Real.log N ^ 2 := by
        have : 288 * piH h ^ 2 * N / Real.log N ^ 2 + 144 * piH h ^ 2 * N / Real.log N ^ 2 =
            432 * piH h ^ 2 * N / Real.log N ^ 2 := by ring
        linarith

end Erdos244RomanoffFC

end

/-! ## Part B.3: Chebyshev-type bounds, prod over p | Q_n of (1 + 8/p) << sqrt n -/

@[expose] public section

open Finset Real

namespace Erdos244RomanoffFC

theorem sq_le_four_mul_two_pow (m : ℕ) : m ^ 2 ≤ 4 * 2 ^ m := by
  induction m with
  | zero => norm_num
  | succ k ih =>
    rcases Nat.lt_or_ge k 3 with hk | hk
    · interval_cases k <;> norm_num
    · have : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by nlinarith
      calc (k + 1) ^ 2 ≤ 2 * k ^ 2 := this
        _ ≤ 2 * (4 * 2 ^ k) := by omega
        _ = 4 * 2 ^ (k + 1) := by ring

/-- Chebyshev at powers of two: `π(2^m) ≤ 6 · 2^m / m`. -/
theorem primeCounting_two_pow_le {m : ℕ} (hm : 1 ≤ m) :
    (Nat.primeCounting (2 ^ m) : ℝ) ≤ 6 * 2 ^ m / m := by
  have hx : (1 : ℝ) < 2 ^ m := one_lt_pow₀ (by norm_num) (by omega)
  have h := Chebyshev.pi_le_log4_mul_div hx
  have hfl : ⌊(2 : ℝ) ^ m⌋₊ = 2 ^ m := by exact_mod_cast Nat.floor_natCast (2 ^ m)
  rw [hfl] at h
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsq : Real.log √((2 : ℝ) ^ m) = m * Real.log 2 / 2 := by
    rw [Real.log_sqrt (by positivity), Real.log_pow]
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [hsq, h4] at h
  have hx0 : (0 : ℝ) < 2 ^ m := by positivity
  have hfirst : 2 * Real.log 2 * (2 : ℝ) ^ m / (m * Real.log 2 / 2) = 4 * 2 ^ m / m := by
    field_simp; ring
  have hsqrt : √((2 : ℝ) ^ m) ≤ 2 * 2 ^ m / m := by
    rw [le_div_iff₀ (by linarith)]
    have hs0 : 0 ≤ √((2 : ℝ) ^ m) := Real.sqrt_nonneg _
    have hss : √((2 : ℝ) ^ m) * √((2 : ℝ) ^ m) = 2 ^ m := Real.mul_self_sqrt hx0.le
    have hmsq : (m : ℝ) ^ 2 ≤ 4 * 2 ^ m := by exact_mod_cast sq_le_four_mul_two_pow m
    -- m ≤ 2 √x
    have hm2 : (m : ℝ) ≤ 2 * √((2 : ℝ) ^ m) := by
      nlinarith [sq_nonneg ((m : ℝ) - 2 * √((2 : ℝ) ^ m))]
    nlinarith
  rw [hfirst] at h
  calc _ ≤ 4 * 2 ^ m / m + √((2 : ℝ) ^ m) := h
    _ ≤ 4 * 2 ^ m / m + 2 * 2 ^ m / m := by linarith
    _ = 6 * 2 ^ m / m := by ring

/-- Dyadic Mertens-type bound `∑_{p ≤ L} 1/p ≤ 12 H(log₂ L + 1)`. -/
theorem sum_inv_primes_le (L : ℕ) :
    ∑ p ∈ (Icc 1 L).filter Nat.Prime, (1 : ℝ) / p ≤ 12 * (harmonic (Nat.log 2 L + 1) : ℝ) := by
  classical
  have hmaps : ∀ p ∈ (Icc 1 L).filter Nat.Prime, Nat.log 2 p ∈ range (Nat.log 2 L + 1) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp
    simp only [Finset.mem_range, Nat.lt_succ_iff]
    exact Nat.log_mono_right hp.1.2
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, harmonic]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  set B := ((Icc 1 L).filter Nat.Prime).filter (fun p ↦ Nat.log 2 p = k)
  have hcard : (B.card : ℝ) ≤ Nat.primeCounting (2 ^ (k + 1)) := by
    have : B ⊆ Nat.primesBelow (2 ^ (k + 1) + 1) := by
      intro p hp
      simp only [B, Finset.mem_filter, Finset.mem_Icc] at hp
      rw [Nat.mem_primesBelow]
      refine ⟨?_, hp.1.2⟩
      have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) p
      rw [hp.2] at this; omega
    have h2 := Finset.card_le_card this
    rw [Nat.primesBelow_card_eq_primeCounting'] at h2
    exact_mod_cast h2
  have hterm : ∀ p ∈ B, (1 : ℝ) / p ≤ 1 / 2 ^ k := by
    intro p hp
    simp only [B, Finset.mem_filter, Finset.mem_Icc] at hp
    have h1 := Nat.pow_log_le_self 2 (show p ≠ 0 by omega)
    rw [hp.2] at h1
    have : ((2 : ℕ) ^ k : ℝ) ≤ p := by exact_mod_cast h1
    gcongr
    simpa using this
  have hpi := primeCounting_two_pow_le (show 1 ≤ k + 1 by omega)
  calc ∑ p ∈ B, (1 : ℝ) / p ≤ ∑ _p ∈ B, (1 : ℝ) / 2 ^ k := Finset.sum_le_sum hterm
    _ = B.card * (1 / 2 ^ k) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (6 * 2 ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * (1 / 2 ^ k) := by
        gcongr; exact hcard.trans hpi
    _ = 12 * ((k : ℝ) + 1)⁻¹ := by
        push_cast; field_simp; ring

theorem card_primeFactors_le_log (N : ℕ) (hN : N ≠ 0) : N.primeFactors.card ≤ Nat.log 2 N := by
  apply Nat.le_log_of_pow_le (by norm_num)
  calc 2 ^ N.primeFactors.card ≤ ∏ p ∈ N.primeFactors, p :=
        Finset.pow_card_le_prod _ _ _ fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ N := Nat.le_of_dvd (Nat.pos_of_ne_zero hN) (Nat.prod_primeFactors_dvd N)

/-- `∑_{p | N} 1/p ≤ 1 + 12 H(log₂(log₂ N + 1) + 1)`. -/
theorem sum_inv_primeFactors_le (N : ℕ) (hN : N ≠ 0) :
    ∑ p ∈ N.primeFactors, (1 : ℝ) / p ≤
      1 + 12 * (harmonic (Nat.log 2 (Nat.log 2 N + 1) + 1) : ℝ) := by
  classical
  set L := Nat.log 2 N + 1
  rw [← Finset.sum_filter_add_sum_filter_not N.primeFactors (fun p ↦ p ≤ L)]
  have h1 : ∑ p ∈ N.primeFactors.filter (fun p ↦ p ≤ L), (1 : ℝ) / p ≤
      12 * (harmonic (Nat.log 2 L + 1) : ℝ) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)).trans
      (sum_inv_primes_le L)
    intro p hp
    simp only [Finset.mem_filter, Nat.mem_primeFactors] at hp
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hp.1.1.one_le, hp.2⟩, hp.1.1⟩
  have h2 : ∑ p ∈ N.primeFactors.filter (fun p ↦ ¬ p ≤ L), (1 : ℝ) / p ≤ 1 := by
    have hL : (0 : ℝ) < L := by positivity
    calc _ ≤ ∑ _p ∈ N.primeFactors.filter (fun p ↦ ¬ p ≤ L), (1 : ℝ) / L := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          simp only [Finset.mem_filter] at hp
          have : (L : ℝ) ≤ p := by exact_mod_cast (not_le.mp hp.2).le
          gcongr
      _ = (N.primeFactors.filter (fun p ↦ ¬ p ≤ L)).card / (L : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 1 := by
          rw [div_le_one hL]
          have := (Finset.card_filter_le N.primeFactors (fun p ↦ ¬ p ≤ L)).trans
            (card_primeFactors_le_log N hN)
          have : ((N.primeFactors.filter (fun p ↦ ¬ p ≤ L)).card : ℝ) ≤ Nat.log 2 N := by
            exact_mod_cast this
          simp only [L]; push_cast; linarith
  linarith

/-- `∏_{p | N} (1 + 8/p) ≤ e^{104} (log₂(log₂ N + 1) + 1)^{96}`. -/
theorem prod_one_add_le (N : ℕ) (hN : N ≠ 0) :
    ∏ p ∈ N.primeFactors, (1 + 8 / (p : ℝ)) ≤
      Real.exp 104 * ((Nat.log 2 (Nat.log 2 N + 1) + 1 : ℕ) : ℝ) ^ 96 := by
  set m := Nat.log 2 (Nat.log 2 N + 1) + 1
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast Nat.succ_pos _
  calc ∏ p ∈ N.primeFactors, (1 + 8 / (p : ℝ)) ≤ ∏ p ∈ N.primeFactors, Real.exp (8 * (1 / p)) :=
        Finset.prod_le_prod₀ (fun p _ ↦ by positivity) fun p _ ↦ by
          rw [add_comm]; convert Real.add_one_le_exp (8 / (p : ℝ)) using 2; ring
    _ = Real.exp (8 * ∑ p ∈ N.primeFactors, (1 : ℝ) / p) := by
        rw [Finset.mul_sum, Real.exp_sum]
    _ ≤ Real.exp (8 * (1 + 12 * (1 + Real.log m))) := by
        gcongr
        exact (sum_inv_primeFactors_le N hN).trans (by
          have := harmonic_le_one_add_log m
          linarith)
    _ = Real.exp 104 * Real.exp (Real.log m * 96) := by
        rw [← Real.exp_add]; ring_nf
    _ = Real.exp 104 * (m : ℝ) ^ 96 := by
        rw [Real.exp_mul, Real.exp_log (by linarith)]; norm_cast

/-- `Q_n = ∏_{j=1}^n (a^j - 1)`. -/
def bigQ (a n : ℕ) : ℕ := ∏ j ∈ Icc 1 n, (a ^ j - 1)

theorem bigQ_ne_zero {a : ℕ} (ha : 2 ≤ a) (n : ℕ) : bigQ a n ≠ 0 := by
  unfold bigQ
  rw [Finset.prod_ne_zero_iff]
  intro j hj
  simp only [Finset.mem_Icc] at hj
  have : a ^ 1 < a ^ j ∨ a ^ 1 = a ^ j := by
    rcases Nat.lt_or_ge 1 j with h | h
    · exact Or.inl (Nat.pow_lt_pow_right (by omega) h)
    · right; congr 1; omega
  have : 2 ≤ a ^ j := by rcases this with h | h <;> simp at h <;> omega
  omega

theorem bigQ_le {a : ℕ} (n : ℕ) : bigQ a n ≤ (a ^ n) ^ n := by
  unfold bigQ
  calc ∏ j ∈ Icc 1 n, (a ^ j - 1) ≤ ∏ _j ∈ Icc 1 n, a ^ n := by
        refine Finset.prod_le_prod fun j hj ↦ ?_
        simp only [Finset.mem_Icc] at hj
        rcases Nat.eq_zero_or_pos a with rfl | ha
        · rw [zero_pow (by omega)]; simp
        · exact (Nat.sub_le _ _).trans (Nat.pow_le_pow_right ha hj.2)
    _ = (a ^ n) ^ n := by simp

/-- `∏_{p | Q_n} (1 + 8/p) ≤ C √n`. -/
theorem exists_prod_bigQ_le {a : ℕ} (ha : 2 ≤ a) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ∏ p ∈ (bigQ a n).primeFactors, (1 + 8 / (p : ℝ)) ≤ C * √(n : ℝ) := by
  set c := Nat.log 2 a + 1 with hc
  set A : ℝ := 1 + (Real.log (c + 1) + 384) / Real.log 2 with hA
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc1 : (0 : ℝ) ≤ Real.log (c + 1) := Real.log_nonneg (by
    have : (0 : ℝ) ≤ c := by positivity
    linarith)
  have hA1 : 1 ≤ A := by
    have : 0 ≤ (Real.log (c + 1) + 384) / Real.log 2 := by positivity
    linarith
  refine ⟨Real.exp 104 * A ^ 96, by positivity, fun n hn ↦ ?_⟩
  have hQ := bigQ_ne_zero ha n
  refine (prod_one_add_le _ hQ).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  -- bound `m = log₂(log₂ Q + 1) + 1`
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogQ : Nat.log 2 (bigQ a n) ≤ c * (n * n) := by
    have ha2 : a ≤ 2 ^ c := (Nat.lt_pow_succ_log_self (by norm_num) a).le
    have : bigQ a n ≤ 2 ^ (c * (n * n)) := by
      calc bigQ a n ≤ (a ^ n) ^ n := bigQ_le n
        _ ≤ ((2 ^ c) ^ n) ^ n := by gcongr
        _ = 2 ^ (c * (n * n)) := by rw [← pow_mul, ← pow_mul]
    calc Nat.log 2 (bigQ a n) ≤ Nat.log 2 (2 ^ (c * (n * n))) := Nat.log_mono_right this
      _ = c * (n * n) := Nat.log_pow (by norm_num) _
  have hstep : Nat.log 2 (Nat.log 2 (bigQ a n) + 1) ≤ Nat.log 2 ((c + 1) * (n * n)) := by
    apply Nat.log_mono_right
    have : 1 ≤ n * n := Nat.one_le_iff_ne_zero.mpr (by positivity)
    nlinarith
  have hreal : ((Nat.log 2 (Nat.log 2 (bigQ a n) + 1) : ℕ) : ℝ) ≤
      (Real.log (c + 1) + 2 * Real.log n) / Real.log 2 := by
    calc ((Nat.log 2 (Nat.log 2 (bigQ a n) + 1) : ℕ) : ℝ) ≤
          ((Nat.log 2 ((c + 1) * (n * n)) : ℕ) : ℝ) := by exact_mod_cast hstep
      _ ≤ Real.logb 2 (((c + 1) * (n * n) : ℕ) : ℝ) := by
          exact_mod_cast Real.natLog_le_logb _ _
      _ = _ := by
          rw [Real.logb]; push_cast
          rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
            (by positivity)]
          ring_nf
  have hn192 : Real.log n ≤ 192 * (n : ℝ) ^ ((1 : ℝ) / 192) := by
    have := Real.log_le_rpow_div (x := n) (ε := 1 / 192) (by positivity) (by norm_num)
    linarith [show (n : ℝ) ^ ((1 : ℝ) / 192) / (1 / 192) = 192 * (n : ℝ) ^ ((1 : ℝ) / 192) by
      field_simp]
  have hr1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 192) := Real.one_le_rpow hnr (by norm_num)
  have hm : (((Nat.log 2 (Nat.log 2 (bigQ a n) + 1) + 1 : ℕ)) : ℝ) ≤
      A * (n : ℝ) ^ ((1 : ℝ) / 192) := by
    push_cast
    have h1 : (Real.log (c + 1) + 2 * Real.log n) / Real.log 2 ≤
        (Real.log (c + 1) + 384) / Real.log 2 * (n : ℝ) ^ ((1 : ℝ) / 192) := by
      rw [div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ hlog2.le
      nlinarith
    rw [hA]
    nlinarith
  calc ((((Nat.log 2 (Nat.log 2 (bigQ a n) + 1) + 1 : ℕ)) : ℝ)) ^ 96
        ≤ (A * (n : ℝ) ^ ((1 : ℝ) / 192)) ^ 96 := by gcongr
    _ = A ^ 96 * √(n : ℝ) := by
        rw [mul_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 192)),
          ← Real.rpow_mul (by positivity)]
        norm_num

end Erdos244RomanoffFC

end

/-! ## Part B.4: the order sum, sum_{j <= K} prod_{p | a^j - 1} (1 + 8/p) << K -/

@[expose] public section

open Finset Real

namespace Erdos244RomanoffFC

/-- Telescoping `∑_{n=o}^{K} 1/(n(n+1)) = 1/o - 1/(K+1)`. -/
theorem sum_Icc_inv_mul_succ {o : ℕ} (ho : 1 ≤ o) :
    ∀ K, o ≤ K → ∑ n ∈ Icc o K, (1 : ℝ) / (n * (n + 1)) = 1 / o - 1 / (K + 1) := by
  intro K hK
  induction K, hK using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.sum_singleton]
    have : (0 : ℝ) < o := by exact_mod_cast ho
    field_simp; ring
  | succ K hoK ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    have : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
    push_cast
    field_simp; ring

theorem prime_dvd_iff_subset {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) {m : ℕ} (hm : m ≠ 0) :
    T ⊆ m.primeFactors ↔ (∏ p ∈ T, p) ∣ m := by
  constructor
  · intro h
    exact Finset.prod_primes_dvd m (fun p hp ↦ (hT p hp).prime)
      (fun p hp ↦ Nat.dvd_of_mem_primeFactors (h hp))
  · intro h p hp
    exact Nat.mem_primeFactors.mpr ⟨hT p hp, (Finset.dvd_prod_of_mem _ hp).trans h, hm⟩

theorem dvd_pow_sub_one_iff {a d j : ℕ} (ha : 1 ≤ a) :
    d ∣ a ^ j - 1 ↔ ((a : ZMod d)) ^ j = 1 := by
  rw [← Nat.cast_pow, show (1 : ZMod d) = ((1 : ℕ) : ZMod d) by simp,
    ZMod.natCast_eq_natCast_iff, Nat.ModEq.comm, Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ ha)]

/-- `∏_{p ∈ P} (1 + 8/p) = ∑_{T ⊆ P} ∏_{p ∈ T} 8/p`. -/
theorem prod_one_add_eq_sum (P : Finset ℕ) :
    ∏ p ∈ P, (1 + 8 / (p : ℝ)) = ∑ T ∈ P.powerset, ∏ p ∈ T, (8 / (p : ℝ)) := by
  classical
  have := Finset.prod_add (fun p : ℕ ↦ 8 / (p : ℝ)) (fun _ ↦ (1 : ℝ)) P
  simp only [Finset.prod_const_one, mul_one] at this
  rw [← this]
  exact Finset.prod_congr rfl fun p _ ↦ add_comm _ _

theorem sum_powerset_le_of_subset {P U : Finset ℕ} (c : Finset ℕ → Prop)
    [DecidablePred c] (hc : ∀ T ∈ U.powerset, c T → T ⊆ P) :
    ∑ T ∈ U.powerset, (if c T then ∏ p ∈ T, (8 / (p : ℝ)) else 0) ≤
      ∏ p ∈ P, (1 + 8 / (p : ℝ)) := by
  classical
  rw [prod_one_add_eq_sum, ← Finset.sum_filter]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
  intro T hT
  simp only [Finset.mem_filter] at hT
  exact Finset.mem_powerset.mpr (hc T hT.1 hT.2)

theorem card_filter_subset_eq {a : ℕ} (ha : 2 ≤ a) (K : ℕ) {T : Finset ℕ}
    (hT : ∀ p ∈ T, p.Prime) :
    ((Icc 1 K).filter (fun j ↦ T ⊆ (a ^ j - 1).primeFactors)).card =
      K / orderOf ((a : ZMod (∏ p ∈ T, p))) := by
  classical
  rw [← Nat.Ioc_filter_dvd_card_eq_div]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨hj1, hjK⟩, hsub⟩
    refine ⟨⟨by omega, hjK⟩, ?_⟩
    have hne : a ^ j - 1 ≠ 0 := by
      have : 2 ≤ a ^ j := (Nat.le_self_pow (by omega) a).trans' ha
      omega
    rw [orderOf_dvd_iff_pow_eq_one, ← dvd_pow_sub_one_iff (by omega)]
    exact (prime_dvd_iff_subset hT hne).mp hsub
  · rintro ⟨⟨hj1, hjK⟩, hdvd⟩
    refine ⟨⟨by omega, hjK⟩, ?_⟩
    have hne : a ^ j - 1 ≠ 0 := by
      have : 2 ≤ a ^ j := (Nat.le_self_pow (by omega) a).trans' ha
      omega
    rw [orderOf_dvd_iff_pow_eq_one, ← dvd_pow_sub_one_iff (by omega)] at hdvd
    exact (prime_dvd_iff_subset hT hne).mpr hdvd

theorem subset_of_orderOf {a : ℕ} (ha : 2 ≤ a) {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime)
    (ho : 1 ≤ orderOf ((a : ZMod (∏ p ∈ T, p)))) :
    T ⊆ (a ^ orderOf ((a : ZMod (∏ p ∈ T, p))) - 1).primeFactors := by
  set o := orderOf ((a : ZMod (∏ p ∈ T, p)))
  have hne : a ^ o - 1 ≠ 0 := by
    have : 2 ≤ a ^ o := (Nat.le_self_pow (by omega) a).trans' ha
    omega
  rw [prime_dvd_iff_subset hT hne, dvd_pow_sub_one_iff (by omega)]
  exact pow_orderOf_eq_one _

/-- **Order sum.** `∑_{j ≤ K} ∏_{p | a^j - 1} (1 + 8/p) ≤ C K`. -/
theorem exists_sum_prod_le {a : ℕ} (ha : 2 ≤ a) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : ℕ,
      ∑ j ∈ Icc 1 K, ∏ p ∈ (a ^ j - 1).primeFactors, (1 + 8 / (p : ℝ)) ≤ C * K := by
  classical
  obtain ⟨C0, hC0, hW⟩ := exists_prod_bigQ_le ha
  have hsumm : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ ((3 : ℝ) / 2)) :=
    Real.summable_one_div_nat_rpow.mpr (by norm_num)
  set Z := ∑' n : ℕ, 1 / (n : ℝ) ^ ((3 : ℝ) / 2) with hZ
  have hZ0 : 0 ≤ Z := tsum_nonneg fun n ↦ by positivity
  refine ⟨C0 * (Z + 1), by positivity, fun K ↦ ?_⟩
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp
  set U := (bigQ a K).primeFactors with hU
  set w : Finset ℕ → ℝ := fun T ↦ ∏ p ∈ T, (8 / (p : ℝ)) with hw
  set o : Finset ℕ → ℕ := fun T ↦ orderOf ((a : ZMod (∏ p ∈ T, p))) with ho
  have hw0 : ∀ T, 0 ≤ w T := fun T ↦ Finset.prod_nonneg fun _ _ ↦ by positivity
  have hUprime : ∀ T ∈ U.powerset, ∀ p ∈ T, p.Prime := fun T hT p hp ↦
    Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hT hp)
  have hsubU : ∀ j ∈ Icc 1 K, (a ^ j - 1).primeFactors ⊆ U := by
    intro j hj
    exact Nat.primeFactors_mono (Finset.dvd_prod_of_mem _ hj) (bigQ_ne_zero ha K)
  -- Step 1: expand and swap
  have h1 : ∑ j ∈ Icc 1 K, ∏ p ∈ (a ^ j - 1).primeFactors, (1 + 8 / (p : ℝ)) =
      ∑ T ∈ U.powerset, ((K / o T : ℕ) : ℝ) * w T := by
    calc _ = ∑ j ∈ Icc 1 K, ∑ T ∈ U.powerset,
          (if T ⊆ (a ^ j - 1).primeFactors then w T else 0) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [prod_one_add_eq_sum, ← Finset.sum_filter]
          congr 1
          ext T
          simp only [Finset.mem_powerset, Finset.mem_filter]
          exact ⟨fun h ↦ ⟨h.trans (hsubU j hj), h⟩, fun h ↦ h.2⟩
      _ = ∑ T ∈ U.powerset, ∑ j ∈ Icc 1 K,
          (if T ⊆ (a ^ j - 1).primeFactors then w T else 0) := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun T hT ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
            card_filter_subset_eq ha K (hUprime T hT)]
  -- Step 2: per-`T` bound
  have h2 : ∀ T ∈ U.powerset, ((K / o T : ℕ) : ℝ) * w T ≤
      K * (∑ n ∈ Icc 1 K, (if 1 ≤ o T ∧ o T ≤ n then w T else 0) * (1 / (n * (n + 1))) +
        (if 1 ≤ o T ∧ o T ≤ K then w T else 0) * (1 / (K + 1))) := by
    intro T _
    by_cases hc : 1 ≤ o T ∧ o T ≤ K
    · have hfilter : (Icc 1 K).filter (fun n ↦ 1 ≤ o T ∧ o T ≤ n) = Icc (o T) K := by
        ext n; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      have hsum : ∑ n ∈ Icc 1 K, (if 1 ≤ o T ∧ o T ≤ n then w T else 0) * (1 / (n * (n + 1))) =
          w T * ∑ n ∈ Icc (o T) K, (1 : ℝ) / (n * (n + 1)) := by
        rw [Finset.mul_sum, ← hfilter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        split_ifs <;> simp
      rw [hsum, sum_Icc_inv_mul_succ hc.1 K hc.2, ite_eq_left hc]
      have hdiv : ((K / o T : ℕ) : ℝ) ≤ (K : ℝ) / (o T) := Nat.cast_div_le
      calc ((K / o T : ℕ) : ℝ) * w T ≤ (K : ℝ) / (o T) * w T := by
            exact mul_le_mul_of_nonneg_right hdiv (hw0 T)
        _ = _ := by ring
    · have h0 : K / o T = 0 := by
        rcases Nat.eq_zero_or_pos (o T) with h | h
        · rw [h, Nat.div_zero]
        · exact Nat.div_eq_of_lt (by omega)
      rw [h0, Nat.cast_zero, zero_mul]
      apply mul_nonneg (by positivity)
      apply add_nonneg
      · exact Finset.sum_nonneg fun n _ ↦ by split_ifs <;> positivity
      · split_ifs; positivity
  -- Step 3: the conditioned sums are bounded by `W(n)`
  have h3 : ∀ n ∈ Icc 1 K, ∑ T ∈ U.powerset, (if 1 ≤ o T ∧ o T ≤ n then w T else 0) ≤
      C0 * √(n : ℝ) := by
    intro n hn
    refine (sum_powerset_le_of_subset (P := (bigQ a n).primeFactors) (U := U) _ ?_).trans
      (hW n (Finset.mem_Icc.mp hn).1)
    intro T hT hc
    exact (subset_of_orderOf ha (hUprime T hT) hc.1).trans (Nat.primeFactors_mono
      (Finset.dvd_prod_of_mem _ (Finset.mem_Icc.mpr ⟨hc.1, hc.2⟩)) (bigQ_ne_zero ha n))
  have hKmem : K ∈ Icc 1 K := Finset.mem_Icc.mpr ⟨hK, le_rfl⟩
  -- Step 4: assemble
  have hnum : ∀ n : ℕ, 1 ≤ n → √(n : ℝ) * (1 / (n * (n + 1))) ≤ 1 / (n : ℝ) ^ ((3 : ℝ) / 2) := by
    intro n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h32 : (n : ℝ) ^ ((3 : ℝ) / 2) = n * √(n : ℝ) := by
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (by linarith), Real.rpow_one,
        Real.sqrt_eq_rpow]
    rw [h32]
    have hs : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (by linarith)
    have hss : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt (by linarith)
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  rw [h1]
  calc ∑ T ∈ U.powerset, ((K / o T : ℕ) : ℝ) * w T
      ≤ ∑ T ∈ U.powerset, K * (∑ n ∈ Icc 1 K,
          (if 1 ≤ o T ∧ o T ≤ n then w T else 0) * (1 / (n * (n + 1))) +
          (if 1 ≤ o T ∧ o T ≤ K then w T else 0) * (1 / (K + 1))) := Finset.sum_le_sum h2
    _ = K * (∑ n ∈ Icc 1 K, (∑ T ∈ U.powerset, (if 1 ≤ o T ∧ o T ≤ n then w T else 0)) *
          (1 / (n * (n + 1))) +
          (∑ T ∈ U.powerset, (if 1 ≤ o T ∧ o T ≤ K then w T else 0)) * (1 / (K + 1))) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_comm, ← Finset.sum_mul]
        congr 2
        exact Finset.sum_congr rfl fun n _ ↦ (Finset.sum_mul _ _ _).symm
    _ ≤ K * (∑ n ∈ Icc 1 K, C0 * (√(n : ℝ) * (1 / (n * (n + 1)))) +
          C0 * √(K : ℝ) * (1 / (K + 1))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply add_le_add
        · refine Finset.sum_le_sum fun n hn ↦ ?_
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (h3 n hn) (by positivity)
        · exact mul_le_mul_of_nonneg_right (h3 K hKmem) (by positivity)
    _ ≤ K * (C0 * Z + C0 * 1) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg K)
        apply add_le_add
        · rw [← Finset.mul_sum]
          apply mul_le_mul_of_nonneg_left _ hC0.le
          calc ∑ n ∈ Icc 1 K, √(n : ℝ) * (1 / (n * (n + 1)))
              ≤ ∑ n ∈ Icc 1 K, 1 / (n : ℝ) ^ ((3 : ℝ) / 2) :=
                Finset.sum_le_sum fun n hn ↦ hnum n (Finset.mem_Icc.mp hn).1
            _ ≤ Z := hsumm.sum_le_tsum _ (fun _ _ ↦ by positivity)
        · have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
          have hsK : √(K : ℝ) ≤ K := by
            rw [Real.sqrt_le_left (by linarith)]; nlinarith
          have : √(K : ℝ) * (1 / (K + 1)) ≤ 1 := by
            rw [mul_one_div, div_le_one (by linarith)]; linarith
          calc C0 * √(K : ℝ) * (1 / (K + 1)) = C0 * (√(K : ℝ) * (1 / (K + 1))) := by ring
            _ ≤ C0 * 1 := mul_le_mul_of_nonneg_left this hC0.le
    _ = C0 * (Z + 1) * K := by ring

end Erdos244RomanoffFC

end

/-! ## Part B.5: piH(a^m (a^j - 1))^2 <= piH(a)^2 prod_{p | a^j - 1} (1 + 8/p) -/

@[expose] public section

open Finset Real

namespace Erdos244RomanoffFC

theorem prod_le_prod_of_subset_one_le {S T : Finset ℕ} (h : S ⊆ T) (f : ℕ → ℝ)
    (hf : ∀ p ∈ T, 1 ≤ f p) : ∏ p ∈ S, f p ≤ ∏ p ∈ T, f p := by
  rw [← Finset.prod_sdiff h]
  have h0 : 0 ≤ ∏ p ∈ S, f p := Finset.prod_nonneg fun p hp ↦ by linarith [hf p (h hp)]
  have h1 : 1 ≤ ∏ p ∈ T \ S, f p :=
    Finset.one_le_prod₀ fun p hp ↦ hf p (Finset.mem_sdiff.mp hp).1
  nlinarith

theorem prod_union_le_mul {A B : Finset ℕ} (f : ℕ → ℝ) (hf : ∀ p ∈ A ∪ B, 1 ≤ f p) :
    ∏ p ∈ A ∪ B, f p ≤ (∏ p ∈ A, f p) * ∏ p ∈ B, f p := by
  classical
  rw [← Finset.union_sdiff_self_eq_union, Finset.prod_union Finset.disjoint_sdiff]
  have h0 : 0 ≤ ∏ p ∈ A, f p := Finset.prod_nonneg fun p hp ↦ by
    linarith [hf p (Finset.mem_union_left _ hp)]
  have : ∏ p ∈ B \ A, f p ≤ ∏ p ∈ B, f p :=
    prod_le_prod_of_subset_one_le Finset.sdiff_subset f fun p hp ↦ hf p (Finset.mem_union_right _ hp)
  exact mul_le_mul_of_nonneg_left this h0

theorem one_le_div_pred {p : ℕ} (hp : p.Prime) : (1 : ℝ) ≤ (p : ℝ) / (p - 1) := by
  have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  rw [le_div_iff₀ (by linarith)]; linarith

theorem div_pred_sq_le {p : ℕ} (hp : p.Prime) : ((p : ℝ) / (p - 1)) ^ 2 ≤ 1 + 8 / (p : ℝ) := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  rw [div_pow, div_le_iff₀ (by nlinarith)]
  rw [show (1 + 8 / (p : ℝ)) * ((p : ℝ) - 1) ^ 2 = ((p : ℝ) - 1) ^ 2 + 8 * ((p : ℝ) - 1) ^ 2 / p
    by ring]
  have : (p : ℝ) ^ 2 ≤ ((p : ℝ) - 1) ^ 2 + 8 * ((p : ℝ) - 1) ^ 2 / p := by
    rw [← sub_le_iff_le_add', le_div_iff₀ (by linarith)]
    nlinarith
  linarith

/-- `piH(a^m (a^j - 1))^2 ≤ piH(a)^2 ∏_{p | a^j - 1} (1 + 8/p)`. -/
theorem piH_sq_le {a : ℕ} (ha : 2 ≤ a) (m : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    piH (a ^ m * (a ^ j - 1)) ^ 2 ≤
      piH a ^ 2 * ∏ p ∈ (a ^ j - 1).primeFactors, (1 + 8 / (p : ℝ)) := by
  classical
  have hj0 : a ^ j - 1 ≠ 0 := by
    have : 2 ≤ a ^ j := (Nat.le_self_pow (by omega) a).trans' ha
    omega
  have hsub : (2 * (a ^ m * (a ^ j - 1))).primeFactors ⊆
      (2 * a).primeFactors ∪ (a ^ j - 1).primeFactors := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    rcases (Nat.Prime.dvd_mul hpp).mp hdvd with h2 | hrest
    · exact Finset.mem_union_left _ (Nat.mem_primeFactors.mpr
        ⟨hpp, h2.trans (dvd_mul_right 2 a), by omega⟩)
    rcases (Nat.Prime.dvd_mul hpp).mp hrest with hm | hq
    · exact Finset.mem_union_left _ (Nat.mem_primeFactors.mpr
        ⟨hpp, (hpp.dvd_of_dvd_pow hm).trans (dvd_mul_left a 2), by omega⟩)
    · exact Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hpp, hq, hj0⟩)
  have hf : ∀ p ∈ (2 * a).primeFactors ∪ (a ^ j - 1).primeFactors, (1 : ℝ) ≤ (p : ℝ) / (p - 1) :=
    fun p hp ↦ by
      rcases Finset.mem_union.mp hp with h | h <;>
        exact one_le_div_pred (Nat.prime_of_mem_primeFactors h)
  have h1 : piH (a ^ m * (a ^ j - 1)) ≤
      piH a * ∏ p ∈ (a ^ j - 1).primeFactors, (p : ℝ) / (p - 1) := by
    unfold piH
    exact (prod_le_prod_of_subset_one_le hsub _ hf).trans (prod_union_le_mul _ hf)
  have h0 : 0 ≤ piH (a ^ m * (a ^ j - 1)) := le_trans zero_le_one (one_le_piH _)
  have hsq : (∏ p ∈ (a ^ j - 1).primeFactors, (p : ℝ) / (p - 1)) ^ 2 ≤
      ∏ p ∈ (a ^ j - 1).primeFactors, (1 + 8 / (p : ℝ)) := by
    rw [← Finset.prod_pow]
    exact Finset.prod_le_prod₀ (fun p _ ↦ by positivity)
      fun p hp ↦ div_pred_sq_le (Nat.prime_of_mem_primeFactors hp)
  calc piH (a ^ m * (a ^ j - 1)) ^ 2
      ≤ (piH a * ∏ p ∈ (a ^ j - 1).primeFactors, (p : ℝ) / (p - 1)) ^ 2 := by gcongr
    _ = piH a ^ 2 * (∏ p ∈ (a ^ j - 1).primeFactors, (p : ℝ) / (p - 1)) ^ 2 := by ring
    _ ≤ _ := by gcongr

end Erdos244RomanoffFC

end

/-! ## Part C.1: Cauchy-Schwarz and the collision count -/

@[expose] public section

open Finset Real

namespace Erdos244RomanoffFC

/-- Cauchy–Schwarz for the image of a finite map. -/
theorem card_sq_le_card_image_mul {ι M : Type*} [DecidableEq ι] [DecidableEq M]
    (s : Finset ι) (f : ι → M) :
    (#s : ℝ) ^ 2 ≤ #(s.image f) * #((s ×ˢ s).filter (fun r ↦ f r.1 = f r.2)) := by
  have h1 : (#s : ℝ) = ∑ v ∈ s.image f, (#(s.filter (fun a ↦ f a = v)) : ℝ) := by
    exact_mod_cast card_eq_sum_card_image f s
  have h2 : (#((s ×ˢ s).filter (fun r ↦ f r.1 = f r.2)) : ℝ) =
      ∑ v ∈ s.image f, (#(s.filter (fun a ↦ f a = v)) : ℝ) ^ 2 := by
    have := card_eq_sum_card_fiberwise (f := fun r : ι × ι ↦ f r.1)
      (s := (s ×ˢ s).filter (fun r ↦ f r.1 = f r.2)) (t := s.image f)
      (fun r hr ↦ by
        simp only [mem_coe, mem_filter, mem_product] at hr
        exact mem_image_of_mem f hr.1.1)
    rw [this]; push_cast
    refine sum_congr rfl fun v _ ↦ ?_
    rw [sq, ← Nat.cast_mul, ← card_product]
    congr 2
    ext ⟨x, y⟩
    simp only [mem_filter, mem_product]
    constructor
    · rintro ⟨⟨⟨hx, hy⟩, hxy⟩, hv⟩; exact ⟨⟨hx, hv⟩, hy, hxy.symm.trans hv⟩
    · rintro ⟨⟨hx, hv⟩, hy, hv'⟩; exact ⟨⟨⟨hx, hy⟩, hv.trans hv'.symm⟩, hv⟩
  rw [h1, h2]
  exact sq_sum_le_card_mul_sum_sq

/-- The map `(p, k) ↦ p + a ^ k`. -/
def phi (a : ℕ) (r : ℕ × ℕ) : ℕ := r.1 + a ^ r.2

/-- Number of exponents used at height `X`. -/
def kk (a X : ℕ) : ℕ := Nat.log a X + 1

/-- The pairs `(p, k)` with `p ≤ X` prime and `a ^ k ≤ X`. -/
def RR (a X : ℕ) : Finset (ℕ × ℕ) := Nat.primesLE X ×ˢ range (kk a X)

/-- Collisions of `phi`. -/
def coll (a X : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (RR a X ×ˢ RR a X).filter (fun r ↦ phi a r.1 = phi a r.2)

theorem mem_coll {a X : ℕ} {r : (ℕ × ℕ) × (ℕ × ℕ)} : r ∈ coll a X ↔
    (r.1.1 ≤ X ∧ r.1.1.Prime) ∧ r.1.2 < kk a X ∧ (r.2.1 ≤ X ∧ r.2.1.Prime) ∧ r.2.2 < kk a X ∧
      r.1.1 + a ^ r.1.2 = r.2.1 + a ^ r.2.2 := by
  unfold coll RR phi
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product, Finset.mem_product,
    Nat.mem_primesLE, Nat.mem_primesLE, mem_range, mem_range]
  tauto

theorem card_fiber_diag (a X k : ℕ) :
    #((coll a X).filter (fun r ↦ (r.1.2, r.2.2) = (k, k))) ≤ #(Nat.primesLE X) := by
  refine card_le_card_of_injOn (fun r ↦ r.1.1) (fun r hr ↦ ?_) ?_
  · rw [mem_coe, mem_filter, mem_coll] at hr
    exact Nat.mem_primesLE.mpr hr.1.1
  · rintro ⟨⟨p, k1⟩, ⟨q, k2⟩⟩ hr ⟨⟨p', k1'⟩, ⟨q', k2'⟩⟩ hr' (he : p = p')
    rw [mem_coe, mem_filter, mem_coll] at hr hr'
    simp only [Prod.mk.injEq] at hr hr' ⊢
    obtain ⟨⟨-, -, -, -, h1⟩, rfl, rfl⟩ := hr
    obtain ⟨⟨-, -, -, -, h2⟩, rfl, rfl⟩ := hr'
    subst he
    refine ⟨⟨rfl, rfl⟩, ?_, rfl⟩
    omega

theorem card_fiber_lt (a X : ℕ) (ha : 1 ≤ a) {k k' : ℕ} (hk : k < k') :
    #((coll a X).filter (fun r ↦ (r.1.2, r.2.2) = (k, k'))) ≤ pairCount X (a ^ k' - a ^ k) := by
  have hpow : a ^ k ≤ a ^ k' := Nat.pow_le_pow_right ha hk.le
  refine card_le_card_of_injOn (fun r ↦ r.2.1) (fun r hr ↦ ?_) ?_
  · rw [mem_coe, mem_filter, mem_coll] at hr
    obtain ⟨⟨⟨-, hp⟩, -, ⟨hq, hq'⟩, -, he⟩, hkk⟩ := hr
    simp only [Prod.mk.injEq] at hkk
    obtain ⟨h1, h2⟩ := hkk
    rw [h1, h2] at he
    simp only [coe_filter, Set.mem_ofPred_eq, mem_Icc]
    refine ⟨⟨hq'.one_le, hq⟩, hq', ?_⟩
    have : r.2.1 + (a ^ k' - a ^ k) = r.1.1 := by omega
    rw [this]; exact hp
  · rintro ⟨⟨p, k1⟩, ⟨q, k2⟩⟩ hr ⟨⟨p', k1'⟩, ⟨q', k2'⟩⟩ hr' (he : q = q')
    rw [mem_coe, mem_filter, mem_coll] at hr hr'
    simp only [Prod.mk.injEq] at hr hr' ⊢
    obtain ⟨⟨-, -, -, -, h1⟩, rfl, rfl⟩ := hr
    obtain ⟨⟨-, -, -, -, h2⟩, rfl, rfl⟩ := hr'
    subst he
    refine ⟨⟨?_, rfl⟩, rfl, rfl⟩
    omega

theorem card_fiber_gt (a X : ℕ) (ha : 1 ≤ a) {k k' : ℕ} (hk : k' < k) :
    #((coll a X).filter (fun r ↦ (r.1.2, r.2.2) = (k, k'))) ≤ pairCount X (a ^ k - a ^ k') := by
  have hpow : a ^ k' ≤ a ^ k := Nat.pow_le_pow_right ha hk.le
  refine card_le_card_of_injOn (fun r ↦ r.1.1) (fun r hr ↦ ?_) ?_
  · rw [mem_coe, mem_filter, mem_coll] at hr
    obtain ⟨⟨⟨hp, hp'⟩, -, ⟨-, hq'⟩, -, he⟩, hkk⟩ := hr
    simp only [Prod.mk.injEq] at hkk
    obtain ⟨h1, h2⟩ := hkk
    rw [h1, h2] at he
    simp only [coe_filter, Set.mem_ofPred_eq, mem_Icc]
    refine ⟨⟨hp'.one_le, hp⟩, hp', ?_⟩
    have : r.1.1 + (a ^ k - a ^ k') = r.2.1 := by omega
    rw [this]; exact hq'
  · rintro ⟨⟨p, k1⟩, ⟨q, k2⟩⟩ hr ⟨⟨p', k1'⟩, ⟨q', k2'⟩⟩ hr' (he : p = p')
    rw [mem_coe, mem_filter, mem_coll] at hr hr'
    simp only [Prod.mk.injEq] at hr hr' ⊢
    obtain ⟨⟨-, -, -, -, h1⟩, rfl, rfl⟩ := hr
    obtain ⟨⟨-, -, -, -, h2⟩, rfl, rfl⟩ := hr'
    subst he
    refine ⟨⟨rfl, rfl⟩, ?_, rfl⟩
    omega

/-- The per-pair collision bound. -/
noncomputable def gg (a X k k' : ℕ) : ℕ :=
  if k = k' then #(Nat.primesLE X) else
    if k < k' then pairCount X (a ^ k' - a ^ k) else pairCount X (a ^ k - a ^ k')

theorem card_coll_le (a X : ℕ) (ha : 1 ≤ a) :
    #(coll a X) ≤ ∑ k ∈ range (kk a X), ∑ k' ∈ range (kk a X), gg a X k k' := by
  classical
  rw [card_eq_sum_card_fiberwise (f := fun r : (ℕ × ℕ) × (ℕ × ℕ) ↦ (r.1.2, r.2.2))
    (t := range (kk a X) ×ˢ range (kk a X)) (fun r hr ↦ by
      rw [mem_coe, mem_coll] at hr
      exact mem_product.mpr ⟨mem_range.mpr hr.2.1, mem_range.mpr hr.2.2.2.1⟩)]
  rw [sum_product]
  refine sum_le_sum fun k _ ↦ sum_le_sum fun k' _ ↦ ?_
  unfold gg
  by_cases h : k = k'
  · subst h; simp only [ite_true]; exact card_fiber_diag a X k
  by_cases h' : k < k'
  · simp only [h, h', ite_false, ite_true]; exact card_fiber_lt a X ha h'
  · simp only [h, h', ite_false]; exact card_fiber_gt a X ha (by omega)

end Erdos244RomanoffFC

end

/-! ## Part C.2: summing the collision bound -/

@[expose] public section

open Finset Real

namespace Erdos244RomanoffFC

/-- `∏_{p ∣ a^j - 1} (1 + 8/p)`. -/
noncomputable def EE (a j : ℕ) : ℝ := ∏ p ∈ (a ^ j - 1).primeFactors, (1 + 8 / (p : ℝ))

theorem EE_nonneg (a j : ℕ) : 0 ≤ EE a j := prod_nonneg fun p _ ↦ by positivity

/-- `432 piH(a)^2 X / log^2 X`. -/
noncomputable def DD (a X : ℕ) : ℝ := 432 * piH a ^ 2 * X / Real.log X ^ 2

theorem DD_nonneg (a X : ℕ) : 0 ≤ DD a X := by unfold DD; positivity

theorem pairCount_pow_sub_le {a : ℕ} (ha : 2 ≤ a) {X : ℕ} (hX : 2 ≤ X) {k k' : ℕ}
    (hk : k < k') : (pairCount X (a ^ k' - a ^ k) : ℝ) ≤ 1 + DD a X * EE a (k' - k) := by
  have hsplit : a ^ k' - a ^ k = a ^ k * (a ^ (k' - k) - 1) := by
    rw [Nat.mul_sub_one, ← pow_add, Nat.add_sub_cancel' hk.le]
  have hpos : 0 < a ^ (k' - k) - 1 := by
    have : 2 ≤ a ^ (k' - k) := (Nat.le_self_pow (by omega) a).trans' ha
    omega
  rw [hsplit]
  refine (pairCount_le _ (Nat.mul_pos (pow_pos (by omega) _) hpos) hX).trans ?_
  have := piH_sq_le ha k (j := k' - k) (by omega)
  have hL : 0 ≤ (X : ℝ) / Real.log X ^ 2 := by positivity
  unfold DD EE
  calc 1 + 432 * piH (a ^ k * (a ^ (k' - k) - 1)) ^ 2 * X / Real.log X ^ 2
      = 1 + 432 * (X / Real.log X ^ 2) * piH (a ^ k * (a ^ (k' - k) - 1)) ^ 2 := by ring
    _ ≤ 1 + 432 * (X / Real.log X ^ 2) *
        (piH a ^ 2 * ∏ p ∈ (a ^ (k' - k) - 1).primeFactors, (1 + 8 / (p : ℝ))) := by gcongr
    _ = _ := by ring

theorem sum_inj_le {s : Finset ℕ} {K : ℕ} (f : ℕ → ℕ) (F : ℕ → ℝ) (hF : ∀ j, 0 ≤ F j)
    (hmap : ∀ x ∈ s, f x ∈ Icc 1 K) (hinj : Set.InjOn f s) :
    ∑ x ∈ s, F (f x) ≤ ∑ j ∈ Icc 1 K, F j := by
  rw [← sum_image hinj]
  exact sum_le_sum_of_subset_of_nonneg (fun y hy ↦ by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy; exact hmap x hx) (fun j _ _ ↦ hF j)

theorem row_le {a X : ℕ} (ha : 2 ≤ a) (hX : 2 ≤ X) (K k : ℕ) (hk : k ∈ range K) :
    ∑ k' ∈ range K, (gg a X k k' : ℝ) ≤
      #(Nat.primesLE X) + 2 * ∑ j ∈ Icc 1 K, (1 + DD a X * EE a j) := by
  set F : ℕ → ℝ := fun j ↦ 1 + DD a X * EE a j with hFdef
  have hF : ∀ j, 0 ≤ F j := fun j ↦ by
    have := DD_nonneg a X; have := EE_nonneg a j; simp only [hFdef]; positivity
  have hpt : ∀ k' ∈ range K, (gg a X k k' : ℝ) ≤
      (if k = k' then (#(Nat.primesLE X) : ℝ) else 0) +
        ((if k < k' then F (k' - k) else 0) + (if k' < k then F (k - k') else 0)) := by
    intro k' _
    unfold gg
    by_cases h : k = k'
    · subst h; simp
    by_cases h' : k < k'
    · have h'' : ¬ k' < k := by omega
      simp only [h, h', h'', ite_true, ite_false, add_zero, zero_add]
      exact pairCount_pow_sub_le ha hX h'
    · have h'' : k' < k := by omega
      simp only [h, h', h'', ite_true, ite_false, zero_add]
      exact pairCount_pow_sub_le ha hX h''
  refine (sum_le_sum hpt).trans ?_
  rw [sum_add_distrib, sum_add_distrib, sum_ite_eq, ite_eq_left hk, ← sum_filter, ← sum_filter,
    two_mul]
  gcongr
  · exact sum_inj_le (fun k' ↦ k' - k) F hF
      (fun x hx ↦ by simp only [mem_filter, mem_range] at hx; simp only [mem_Icc]; omega)
      (fun x hx y hy h ↦ by
        simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hx hy
        simp only at h; omega)
  · exact sum_inj_le (fun k' ↦ k - k') F hF
      (fun x hx ↦ by
        simp only [mem_filter, mem_range] at hx hk; simp only [mem_Icc]; omega)
      (fun x hx y hy h ↦ by
        simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hx hy
        simp only at h; omega)

theorem card_coll_real_le {a X : ℕ} (ha : 2 ≤ a) (hX : 2 ≤ X) {C : ℝ}
    (hC : ∀ K : ℕ, ∑ j ∈ Icc 1 K, EE a j ≤ C * K) :
    (#(coll a X) : ℝ) ≤ kk a X * #(Nat.primesLE X) +
      (2 * kk a X ^ 2 + 2 * DD a X * C * kk a X ^ 2) := by
  have h0 := card_coll_le a X (by omega)
  have hrow : ∑ j ∈ Icc 1 (kk a X), (1 + DD a X * EE a j) ≤
      kk a X + DD a X * (C * kk a X) := by
    rw [sum_add_distrib, ← mul_sum]
    simp only [sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul, mul_one]
    gcongr
    · exact DD_nonneg a X
    · exact hC _
  calc (#(coll a X) : ℝ)
      ≤ ∑ k ∈ range (kk a X), ∑ k' ∈ range (kk a X), (gg a X k k' : ℝ) := by exact_mod_cast h0
    _ ≤ ∑ k ∈ range (kk a X), ((#(Nat.primesLE X) : ℝ) +
          2 * ∑ j ∈ Icc 1 (kk a X), (1 + DD a X * EE a j)) :=
        sum_le_sum fun k hk ↦ row_le ha hX _ k hk
    _ = kk a X * (#(Nat.primesLE X) + 2 * ∑ j ∈ Icc 1 (kk a X), (1 + DD a X * EE a j)) := by
        rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ kk a X * (#(Nat.primesLE X) + 2 * (kk a X + DD a X * (C * kk a X))) := by gcongr
    _ = _ := by ring

end Erdos244RomanoffFC

end

/-! ## Part C.3: the count #{p + a^k <= 2X} >> X -/

@[expose] public section

open Finset Real

namespace Erdos244RomanoffFC

theorem log_le_two_sqrt {x : ℝ} (hx : 0 ≤ x) : Real.log x ≤ 2 * √x := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
  rw [Real.log_sqrt hx.le] at h
  linarith

theorem log_sq_le {x : ℝ} (hx : 1 ≤ x) : Real.log x ^ 2 ≤ 4 * x := by
  have h0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have h := log_le_two_sqrt (by linarith : (0 : ℝ) ≤ x)
  have hs := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ x)
  nlinarith

theorem one_le_log_of_ge {X : ℕ} (hX : 100 ≤ X) : 1 ≤ Real.log X := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have := Real.exp_one_lt_d9
  have : (100 : ℝ) ≤ X := by exact_mod_cast hX
  linarith

theorem log_two_le_log {a : ℕ} (ha : 2 ≤ a) : Real.log 2 ≤ Real.log a :=
  Real.log_le_log (by norm_num) (by exact_mod_cast ha)

theorem natLog_mul_log_le {a X : ℕ} (hX : X ≠ 0) :
    (Nat.log a X : ℝ) * Real.log a ≤ Real.log X := by
  have h := Nat.pow_log_le_self a hX
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp only [CharP.cast_eq_zero, Real.log_zero, mul_zero]
    exact Real.log_natCast_nonneg X
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) (by exact_mod_cast h)

theorem log_le_kk_mul_log {a X : ℕ} (ha : 2 ≤ a) (hX : X ≠ 0) :
    Real.log X ≤ kk a X * Real.log a := by
  have h := Nat.lt_pow_succ_log_self (by omega : 1 < a) X
  unfold kk
  rw [← Real.log_pow]
  refine (Real.log_lt_log (by positivity) ?_).le
  exact_mod_cast h

theorem kk_le {a X : ℕ} (ha : 2 ≤ a) (hX : 100 ≤ X) : (kk a X : ℝ) ≤ 3 * Real.log X := by
  have h1 := natLog_mul_log_le (a := a) (X := X) (by omega)
  have h2 := log_two_le_log ha
  have h3 := Real.log_two_gt_d9
  have h4 := one_le_log_of_ge hX
  have h5 : (0 : ℝ) ≤ Nat.log a X := by positivity
  unfold kk; push_cast
  nlinarith

theorem primeCounting_ge {X : ℕ} (hX : 100 ≤ X) :
    X * Real.log 2 / 2 ≤ (#(Nat.primesLE X) : ℝ) * Real.log X := by
  rw [Nat.primesLE_card_eq_primeCounting]
  have hlog := one_le_log_of_ge hX
  have h := Chebyshev.pi_ge X
  rw [div_le_iff₀ (by linarith)] at h
  have hX' : (100 : ℝ) ≤ X := by exact_mod_cast hX
  have hs := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ X + 1)
  have hs10 : (10 : ℝ) ≤ √((X : ℝ) + 1) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hl := log_le_two_sqrt (by linarith : (0 : ℝ) ≤ X + 1)
  have h3 := Real.log_two_gt_d9
  nlinarith

/-- The main count: the sumset `{p + a^k}` meets `[1, 2X]` in `≫ X` points. -/
theorem exists_card_image_ge {a : ℕ} (ha : 2 ≤ a) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ X : ℕ, 100 ≤ X → γ * X ≤ #((RR a X).image (phi a)) := by
  obtain ⟨C, hC0, hC⟩ := exists_sum_prod_le ha
  have hC' : ∀ K : ℕ, ∑ j ∈ Icc 1 K, EE a j ≤ C * K := hC
  have hla : 0 < Real.log a := Real.log_pos (by exact_mod_cast (by omega : 1 < a))
  set lam : ℝ := Real.log 2 / (2 * Real.log a) with hlam
  have hlam0 : 0 < lam := by have := Real.log_two_gt_d9; positivity
  set β : ℝ := 72 + 7776 * piH a ^ 2 * C with hβ
  have hβ0 : 0 < β := by positivity
  refine ⟨lam ^ 2 / (lam + β), by positivity, fun X hX ↦ ?_⟩
  have hX2 : 2 ≤ X := by omega
  have hXr : (100 : ℝ) ≤ X := by exact_mod_cast hX
  have hlog := one_le_log_of_ge hX
  set K : ℝ := (kk a X : ℝ) with hK
  set P : ℝ := (#(Nat.primesLE X) : ℝ) with hP
  set img : ℝ := (#((RR a X).image (phi a)) : ℝ) with himg
  set t : ℝ := K * P with ht
  have hK0 : 0 ≤ K := by positivity
  have hP0 : 0 ≤ P := by positivity
  -- Cauchy–Schwarz
  have hCS : t ^ 2 ≤ img * #(coll a X) := by
    have := card_sq_le_card_image_mul (RR a X) (phi a)
    have hR : (#(RR a X) : ℝ) = t := by
      simp only [ht, hK, hP, RR, card_product, card_range]; push_cast; ring
    rw [hR] at this
    exact this
  -- collisions
  have hcoll := card_coll_real_le ha hX2 hC'
  rw [← hK, ← hP, ← ht] at hcoll
  have hKle := kk_le ha hX
  rw [← hK] at hKle
  have hlsq := log_sq_le (by linarith : (1 : ℝ) ≤ X)
  have hB : 2 * K ^ 2 + 2 * DD a X * C * K ^ 2 ≤ β * X := by
    have hK2 : K ^ 2 ≤ 9 * Real.log X ^ 2 := by nlinarith
    have hD : DD a X * K ^ 2 ≤ 3888 * piH a ^ 2 * X := by
      unfold DD
      have hl2 : 0 < Real.log X ^ 2 := by positivity
      rw [div_mul_eq_mul_div, div_le_iff₀ hl2]
      have : 0 ≤ 432 * piH a ^ 2 * (X : ℝ) := by positivity
      nlinarith
    have : 2 * DD a X * C * K ^ 2 ≤ 7776 * piH a ^ 2 * C * X := by nlinarith
    rw [hβ]; nlinarith
  have hcoll' : (#(coll a X) : ℝ) ≤ t + β * X := by linarith
  -- lower bound on t
  have ht0 : lam * X ≤ t := by
    have h1 := log_le_kk_mul_log ha (by omega : X ≠ 0)
    rw [← hK] at h1
    have h2 := primeCounting_ge hX
    rw [← hP] at h2
    rw [hlam, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left h1 hP0
    nlinarith
  have htpos : 0 < t := lt_of_lt_of_le (by positivity) ht0
  -- conclude
  have hden : 0 < t + β * X := by positivity
  have himg0 : 0 ≤ img := by positivity
  have key : lam ^ 2 / (lam + β) * X * (t + β * X) ≤ t ^ 2 := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have hX0 : (0 : ℝ) ≤ X := by positivity
    have e1 : lam * X * t ≤ t * t := mul_le_mul_of_nonneg_right ht0 htpos.le
    have e2 : (lam * X) * (lam * X) ≤ t * t := mul_le_mul ht0 ht0 (by positivity) htpos.le
    nlinarith [mul_le_mul_of_nonneg_left e1 hlam0.le, mul_le_mul_of_nonneg_left e2 hβ0.le]
  have : lam ^ 2 / (lam + β) * X * (t + β * X) ≤ img * (t + β * X) :=
    key.trans (hCS.trans (mul_le_mul_of_nonneg_left hcoll' himg0))
  exact le_of_mul_le_mul_right this hden

end Erdos244RomanoffFC

end

/-! ## Part D: lower density and the main theorem -/

@[expose] public section

open Filter

namespace Set

/--
Given a set `S` and an element `b` in an order `β`, where all intervals bounded above are finite,
we define the partial density of `S` (relative to a set `A`) to be the proportion of elements in
`{x ∈ A | x < b}` that lie in `S ∩ A`.

This definition was inspired from https://github.com/b-mehta/unit-fractions
-/
@[inline]
noncomputable abbrev partialDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : ℝ :=
  ((S ∩ A) ∩ Iio b).ncard / (A ∩ Iio b).ncard

theorem partialDensity_le_one {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : S.partialDensity A b ≤ 1 := by
  apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
  exact mod_cast Set.ncard_le_ncard <| Set.inter_subset_inter_left _ inter_subset_right

/--
Given a set `S` in an order `β`, where all intervals bounded above are finite, we define the lower
density of `S` (relative to a set `A`) to be the liminf of the partial densities of `S`
(relative to `A`) for `b → ∞`.
-/
noncomputable def lowerDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) : ℝ :=
  atTop.liminf fun (b : β) ↦ S.partialDensity A b

end Set

namespace Erdos244RomanoffFC

open Finset

theorem image_subset {a X b : ℕ} (ha : 2 ≤ a) (hb : 2 * X < b) :
    (((RR a X).image (phi a) : Finset ℕ) : Set ℕ) ⊆
      ({ p + ⌊a ^ k⌋₊ | (p) (k) (_ : p.Prime) } ∩ Set.univ) ∩ Set.Iio b := by
  intro x hx
  rw [mem_coe, mem_image] at hx
  obtain ⟨⟨p, k⟩, hr, rfl⟩ := hx
  simp only [RR, kk, mem_product, Nat.mem_primesLE, mem_range] at hr
  obtain ⟨⟨hpX, hp⟩, hk⟩ := hr
  have hpow : a ^ k ≤ X := by
    have hX : X ≠ 0 := by have := hp.two_le; omega
    exact (Nat.pow_le_pow_right (by omega) (by omega)).trans (Nat.pow_log_le_self a hX)
  refine ⟨⟨⟨p, k, hp, ?_⟩, Set.mem_univ _⟩, ?_⟩
  · simp [phi]
  · simp only [phi, Set.mem_Iio]; omega

theorem partialDensity_ge {a X b : ℕ} (ha : 2 ≤ a) (hb : 2 * X < b) :
    (#((RR a X).image (phi a)) : ℝ) / b ≤
      { p + ⌊a ^ k⌋₊ | (p) (k) (_ : p.Prime) }.partialDensity Set.univ b := by
  have hden : (Set.univ ∩ Set.Iio b : Set ℕ) = ((range b : Finset ℕ) : Set ℕ) := by
    ext n; simp
  unfold Set.partialDensity
  rw [hden, Set.ncard_coe_finset, card_range]
  gcongr
  rw [← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard (image_subset ha hb) ((Set.finite_Iio b).subset Set.inter_subset_right)

theorem romanoff {a : ℕ} (ha : 1 < a) :
    0 < { p + ⌊a ^ k⌋₊ | (p) (k) (_ : p.Prime) }.lowerDensity := by
  obtain ⟨γ, hγ, hcount⟩ := exists_card_image_ge (a := a) (by omega)
  have hev : ∀ᶠ b : ℕ in atTop, γ / 4 ≤
      { p + ⌊a ^ k⌋₊ | (p) (k) (_ : p.Prime) }.partialDensity Set.univ b := by
    filter_upwards [eventually_ge_atTop 201] with b hb
    set X := (b - 1) / 2 with hX
    have h2X : 2 * X < b := by omega
    have hX100 : 100 ≤ X := by omega
    have hbX : (b : ℝ) ≤ 2 * X + 2 := by exact_mod_cast (by omega : b ≤ 2 * X + 2)
    have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
    have hb4 : (201 : ℝ) ≤ b := by exact_mod_cast hb
    refine le_trans ?_ (partialDensity_ge (by omega) h2X)
    rw [le_div_iff₀ hb0]
    have := hcount X hX100
    nlinarith
  have hcob : IsCoboundedUnder (· ≥ ·) atTop
      (fun b : ℕ ↦ { p + ⌊a ^ k⌋₊ | (p) (k) (_ : p.Prime) }.partialDensity Set.univ b) :=
    isCoboundedUnder_ge_of_le atTop (x := 1) (fun b ↦ Set.partialDensity_le_one _ _ b)
  exact lt_of_lt_of_le (by positivity) (le_liminf_of_le hcob hev)

end Erdos244RomanoffFC

namespace Erdos244

/-- Romanoff [Ro34] proved that the answer is yes if $C$ is an integer.

[Ro34] Romanoff, N. P., _Über einige Sätze der additiven Zahlentheorie_.
Math. Ann. (1934), 668-678. -/
theorem erdos_244.variants.Romanoff {C : ℕ} (hC : 1 < C) :
    0 < { p + ⌊C ^ k⌋₊ | (p) (k) (_ : p.Prime) }.lowerDensity := by
  exact Erdos244RomanoffFC.romanoff hC

end Erdos244

end
