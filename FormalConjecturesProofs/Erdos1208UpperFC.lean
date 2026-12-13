/-
Copyright 2026 The Formal Conjectures Authors.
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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Erdős Problem 1208: General and Planar Landau Grid Upper Bounds

Proves `Erdos1208.erdos_1208.upper_bound_plane`: the number of integers in `[1, X]` representable
as a sum of two squares is `O(X / √(log X))` (Landau's upper bound, proved completely elementarily
via the multiplicative divisor sum `r₄(n) = ∑_{d ∣ n} χ₄(d)` and Chebyshev's bound `ψ(x) ≪ x`),
so an `n`-point subset of the `⌈√n⌉ × ⌈√n⌉` integer grid in `ℝ²` determines `O(n / √(log n))`
distinct distances, bounding any pairwise-distinct-distance subset by `O(n^(1/2) / (log n)^(1/4))`.
-/

@[expose] public section

open Filter
open scoped Asymptotics ArithmeticFunction.vonMangoldt

/-- A set `A` in a metric space has *pairwise distinct distances* if any two pairs of distinct
points of `A` realising the same distance are equal as unordered pairs. -/
def PairwiseDistinctDistances {X : Type*} [MetricSpace X] (A : Set X) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, ∀ w ∈ A,
    x ≠ y → z ≠ w → dist x y = dist z w → (x = z ∧ y = w) ∨ (x = w ∧ y = z)

namespace Erdos1208

/-- A finite set has distinct distances if equal distances between pairs of distinct points
determine the same unordered pair. -/
def HasDistinctDistances {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d))) : Prop :=
  PairwiseDistinctDistances (S : Set (EuclideanSpace ℝ (Fin d)))

/-- Largest cardinality of a distinct-distance subset of `P`. -/
noncomputable def maxDistinctDistanceSubset {d : ℕ}
    (P : Finset (EuclideanSpace ℝ (Fin d))) : ℕ :=
  sSup {m | ∃ S ⊆ P, HasDistinctDistances S ∧ S.card = m}

/-- Minimum, over all `n`-point sets in `ℝ^d`, of the largest cardinality of a
distinct-distance subset. -/
noncomputable def F (d n : ℕ) : ℕ :=
  sInf {m | ∃ P : Finset (EuclideanSpace ℝ (Fin d)), P.card = n ∧ maxDistinctDistanceSubset P = m}

section TwoSquaresBound

open scoped Classical

/-- Positive integers with no prime factor `p ≡ 3 (mod 4)`. -/
private def NoMod4Three (m : ℕ) : Prop :=
  0 < m ∧ ∀ p : ℕ, p.Prime → p ∣ m → p % 4 ≠ 3

/-- Positive integers all of whose prime factors satisfy `p ≡ 1 (mod 4)`. -/
private def OddMod4One (m : ℕ) : Prop :=
  0 < m ∧ ∀ p : ℕ, p.Prime → p ∣ m → p % 4 = 1

private lemma noMod4Three_of_dvd {d m : ℕ} (hd : d ∣ m) (hm : NoMod4Three m) : NoMod4Three d := by
  refine ⟨Nat.pos_of_dvd_of_pos hd hm.1, fun p hp hpd => hm.2 p hp (dvd_trans hpd hd)⟩

private lemma oddMod4One_of_dvd {d m : ℕ} (hd : d ∣ m) (hm : OddMod4One m) : OddMod4One d := by
  refine ⟨Nat.pos_of_dvd_of_pos hd hm.1, fun p hp hpd => hm.2 p hp (dvd_trans hpd hd)⟩

private lemma oddMod4One_mul {a b : ℕ} (ha : OddMod4One a) (hb : OddMod4One b) :
    OddMod4One (a * b) := by
  refine ⟨Nat.mul_pos ha.1 hb.1, fun p hp hpd => ?_⟩
  rcases hp.dvd_mul.mp hpd with h | h
  · exact ha.2 p hp h
  · exact hb.2 p hp h

private lemma mod_four_eq_one_of_oddMod4One {m : ℕ} (hm : OddMod4One m) : m % 4 = 1 := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases eq_or_ne m 1 with rfl | hm1
    · rfl
    · obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm1
      obtain ⟨q, rfl⟩ := hpm
      have hq_pos : 0 < q := by
        rcases Nat.eq_zero_or_pos q with rfl | hpos
        · simp at hm; exact absurd hm.1 (lt_irrefl 0)
        · exact hpos
      have hq_lt : q < p * q := lt_mul_of_one_lt_left hq_pos hp.one_lt
      have hq_odd : OddMod4One q := oddMod4One_of_dvd (dvd_mul_left q p) hm
      have hp1 : p % 4 = 1 := hm.2 p hp (dvd_mul_right p q)
      have hq1 : q % 4 = 1 := ih q hq_lt hq_odd
      rw [Nat.mul_mod, hp1, hq1]

/-- Any prime `p ≡ 3 (mod 4)` dividing `a^2 + b^2` divides both `a` and `b`. -/
private lemma prime_dvd_both_of_sq_add_sq {p a b : ℕ} (hp : p.Prime) (hp3 : p % 4 = 3)
    (hdvd : p ∣ a ^ 2 + b ^ 2) : p ∣ a ∧ p ∣ b := by
  have : Fact p.Prime := ⟨hp⟩
  have h0 : ((a : ZMod p) ^ 2 + (b : ZMod p) ^ 2) = 0 := by
    have := (ZMod.natCast_eq_zero_iff (a ^ 2 + b ^ 2) p).mpr hdvd
    simpa [Nat.cast_add, Nat.cast_pow] using this
  have hnb : (b : ZMod p) = 0 := by
    by_contra hb
    have ha2 : (a : ZMod p) ^ 2 = -((b : ZMod p) ^ 2) := eq_neg_iff_add_eq_zero.mpr h0
    have hsq : ((a : ZMod p) * (b : ZMod p)⁻¹) ^ 2 = -1 := by
      rw [mul_pow, ha2, neg_mul, ← mul_pow, mul_inv_cancel₀ hb, one_pow]
    have hex : IsSquare (-1 : ZMod p) := ⟨(a : ZMod p) * (b : ZMod p)⁻¹, by rw [← sq, hsq]⟩
    rw [ZMod.exists_sq_eq_neg_one_iff] at hex
    exact hex hp3
  have hna : (a : ZMod p) = 0 := by
    rw [hnb, zero_pow two_ne_zero, add_zero, sq] at h0
    exact mul_self_eq_zero.mp h0
  exact ⟨(ZMod.natCast_eq_zero_iff a p).mp hna, (ZMod.natCast_eq_zero_iff b p).mp hnb⟩

/-- Every positive sum of two squares writes as `s^2 * m` with `s ≥ 1` and `NoMod4Three m`. -/
private lemma sq_add_sq_decomp {k : ℕ} (hk : 0 < k) (hsq : ∃ a b : ℕ, k = a ^ 2 + b ^ 2) :
    ∃ s m : ℕ, 0 < s ∧ NoMod4Three m ∧ k = s ^ 2 * m := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases h3 : ∃ p : ℕ, p.Prime ∧ p ∣ k ∧ p % 4 = 3
    · obtain ⟨p, hp, hpk, hp3⟩ := h3
      obtain ⟨a, b, rfl⟩ := hsq
      have ⟨hpa, hpb⟩ := prime_dvd_both_of_sq_add_sq hp hp3 hpk
      obtain ⟨a', rfl⟩ := hpa
      obtain ⟨b', rfl⟩ := hpb
      have hfactor : (p * a') ^ 2 + (p * b') ^ 2 = p ^ 2 * (a' ^ 2 + b' ^ 2) := by ring
      have hk'_pos : 0 < a' ^ 2 + b' ^ 2 := by
        rcases Nat.eq_zero_or_pos (a' ^ 2 + b' ^ 2) with h0 | hpos
        · rw [hfactor, h0, mul_zero] at hk; exact absurd hk (lt_irrefl 0)
        · exact hpos
      have hp2 : 1 < p ^ 2 := by nlinarith [hp.two_le]
      have hk'_lt : a' ^ 2 + b' ^ 2 < (p * a') ^ 2 + (p * b') ^ 2 := by
        rw [hfactor]; exact lt_mul_of_one_lt_left hk'_pos hp2
      obtain ⟨s', m, hs', hm, heq⟩ := ih (a' ^ 2 + b' ^ 2) hk'_lt hk'_pos ⟨a', b', rfl⟩
      refine ⟨p * s', m, Nat.mul_pos hp.pos hs', hm, ?_⟩
      rw [hfactor, heq]; ring
    · push Not at h3
      exact ⟨1, k, Nat.one_pos, ⟨hk, h3⟩, by ring⟩

/-- The non-principal Dirichlet character mod 4 as a real-valued function. -/
private def chi4 (n : ℕ) : ℝ :=
  if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0

private lemma chi4_mul (a b : ℕ) : chi4 (a * b) = chi4 a * chi4 b := by
  unfold chi4
  rw [Nat.mul_mod]
  have ha : a % 4 < 4 := Nat.mod_lt a (by norm_num)
  have hb : b % 4 < 4 := Nat.mod_lt b (by norm_num)
  interval_cases (a % 4) <;> interval_cases (b % 4) <;> norm_num

private lemma chi4_sum_le_one (M : ℕ) :
    ∑ a ∈ Finset.Icc 1 M, chi4 a / (a : ℝ) ≤ 1 := by
  -- Prove by induction on `k` that the partial sum at `4*k + 1` is `≤ 1`.
  have h4k1 : ∀ k : ℕ, ∑ a ∈ Finset.Icc 1 (4 * k + 1), chi4 a / (a : ℝ) ≤ 1 := by
    intro k
    induction k with
    | zero =>
      simp [chi4]
    | succ k ih =>
      have hstep : ∑ a ∈ Finset.Icc 1 (4 * (k + 1) + 1), chi4 a / (a : ℝ) =
          (∑ a ∈ Finset.Icc 1 (4 * k + 1), chi4 a / (a : ℝ)) +
          chi4 (4 * k + 2) / (4 * k + 2 : ℕ) +
          chi4 (4 * k + 3) / (4 * k + 3 : ℕ) +
          chi4 (4 * k + 4) / (4 * k + 4 : ℕ) +
          chi4 (4 * k + 5) / (4 * k + 5 : ℕ) := by
        have h1 : 4 * (k + 1) + 1 = 4 * k + 5 := by omega
        rw [h1]
        have hsplit : ∀ m : ℕ, 1 ≤ m →
            ∑ a ∈ Finset.Icc 1 (m + 1), chi4 a / (a : ℝ) =
              (∑ a ∈ Finset.Icc 1 m, chi4 a / (a : ℝ)) + chi4 (m + 1) / (m + 1 : ℕ) := by
          intro m hm
          have hsub : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsub, Finset.sum_insert (by simp)]
          ring
        rw [hsplit (4 * k + 4) (by omega), hsplit (4 * k + 3) (by omega),
          hsplit (4 * k + 2) (by omega), hsplit (4 * k + 1) (by omega)]
      rw [hstep]
      have hm2 : (4 * k + 2) % 4 = 2 := by omega
      have hm3 : (4 * k + 3) % 4 = 3 := by omega
      have hm4 : (4 * k + 4) % 4 = 0 := by omega
      have hm5 : (4 * k + 5) % 4 = 1 := by omega
      have hc2 : chi4 (4 * k + 2) = 0 := by simp [chi4, hm2]
      have hc3 : chi4 (4 * k + 3) = -1 := by simp [chi4, hm3]
      have hc4 : chi4 (4 * k + 4) = 0 := by simp [chi4, hm4]
      have hc5 : chi4 (4 * k + 5) = 1 := by simp [chi4, hm5]
      rw [hc2, hc3, hc4, hc5, zero_div, zero_div, add_zero, add_zero]
      have hcmp : (-1 : ℝ) / ((4 * k + 3 : ℕ) : ℝ) + 1 / ((4 * k + 5 : ℕ) : ℝ) ≤ 0 := by
        have hpos3 : (0 : ℝ) < ((4 * k + 3 : ℕ) : ℝ) := by positivity
        have hpos5 : (0 : ℝ) < ((4 * k + 5 : ℕ) : ℝ) := by positivity
        have hle : ((4 * k + 3 : ℕ) : ℝ) ≤ ((4 * k + 5 : ℕ) : ℝ) := by
          exact_mod_cast (show 4 * k + 3 ≤ 4 * k + 5 by omega)
        have hinv := one_div_le_one_div_of_le hpos3 hle
        linarith [show (-1 : ℝ) / ((4 * k + 3 : ℕ) : ℝ) = -(1 / ((4 * k + 3 : ℕ) : ℝ)) by ring]
      linarith
  rcases Nat.eq_zero_or_pos M with rfl | hMpos
  · simp
  · have hsplit : ∀ m : ℕ, 1 ≤ m →
        ∑ a ∈ Finset.Icc 1 (m + 1), chi4 a / (a : ℝ) =
          (∑ a ∈ Finset.Icc 1 m, chi4 a / (a : ℝ)) + chi4 (m + 1) / (m + 1 : ℕ) := by
      intro m hm
      have hsub : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsub, Finset.sum_insert (by simp)]
      ring
    have hrem : ∃ q : ℕ, M = 4 * q + 1 ∨ M = 4 * q + 2 ∨ M = 4 * q + 3 ∨ M = 4 * q + 4 :=
      ⟨(M - 1) / 4, by omega⟩
    rcases hrem with ⟨q, rfl | rfl | rfl | rfl⟩
    · exact h4k1 q
    · rw [show 4 * q + 2 = (4 * q + 1) + 1 by omega, hsplit _ (by omega)]
      have hm2 : (4 * q + 2) % 4 = 2 := by omega
      have hc : chi4 (4 * q + 2) = 0 := by simp [chi4, hm2]
      rw [hc, zero_div, add_zero]
      exact h4k1 q
    · rw [show 4 * q + 3 = (4 * q + 2) + 1 by omega, hsplit _ (by omega),
        show 4 * q + 2 = (4 * q + 1) + 1 by omega, hsplit _ (by omega)]
      have hm2 : (4 * q + 2) % 4 = 2 := by omega
      have hm3 : (4 * q + 3) % 4 = 3 := by omega
      have hc2 : chi4 (4 * q + 2) = 0 := by simp [chi4, hm2]
      have hc3 : chi4 (4 * q + 3) = -1 := by simp [chi4, hm3]
      rw [hc2, hc3, zero_div, add_zero]
      have hneg : (-1 : ℝ) / ((4 * q + 3 : ℕ) : ℝ) ≤ 0 := by
        have : (0 : ℝ) < ((4 * q + 3 : ℕ) : ℝ) := by positivity
        linarith [div_nonneg (show (0 : ℝ) ≤ 1 by norm_num) this.le,
          show (-1 : ℝ) / ((4 * q + 3 : ℕ) : ℝ) = -(1 / ((4 * q + 3 : ℕ) : ℝ)) by ring]
      linarith [h4k1 q]
    · rw [show 4 * q + 4 = (4 * q + 3) + 1 by omega, hsplit _ (by omega),
        show 4 * q + 3 = (4 * q + 2) + 1 by omega, hsplit _ (by omega),
        show 4 * q + 2 = (4 * q + 1) + 1 by omega, hsplit _ (by omega)]
      have hm2 : (4 * q + 2) % 4 = 2 := by omega
      have hm3 : (4 * q + 3) % 4 = 3 := by omega
      have hm4 : (4 * q + 4) % 4 = 0 := by omega
      have hc2 : chi4 (4 * q + 2) = 0 := by simp [chi4, hm2]
      have hc3 : chi4 (4 * q + 3) = -1 := by simp [chi4, hm3]
      have hc4 : chi4 (4 * q + 4) = 0 := by simp [chi4, hm4]
      rw [hc2, hc3, hc4, zero_div, zero_div, add_zero, add_zero]
      have hneg : (-1 : ℝ) / ((4 * q + 3 : ℕ) : ℝ) ≤ 0 := by
        have : (0 : ℝ) < ((4 * q + 3 : ℕ) : ℝ) := by positivity
        linarith [div_nonneg (show (0 : ℝ) ≤ 1 by norm_num) this.le,
          show (-1 : ℝ) / ((4 * q + 3 : ℕ) : ℝ) = -(1 / ((4 * q + 3 : ℕ) : ℝ)) by ring]
      linarith [h4k1 q]

/-- The multiplicative divisor sum `r₄(n) = ∑_{d ∣ n} χ₄(d)`. -/
private def r4 (n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors, chi4 d

private lemma r4_mul_of_coprime {a b : ℕ} (h : a.Coprime b) : r4 (a * b) = r4 a * r4 b := by
  unfold r4
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine (Finset.sum_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_ ?_).symm
  · intro p hp
    have h1 := Finset.mem_product.mp hp
    have ha := Nat.mem_divisors.mp h1.1
    have hb := Nat.mem_divisors.mp h1.2
    exact Nat.mem_divisors.mpr ⟨mul_dvd_mul ha.1 hb.1, mul_ne_zero ha.2 hb.2⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    have h1 := Finset.mem_product.mp hp₁
    have h2 := Finset.mem_product.mp hp₂
    have ha1 : p₁.1 ∣ a := Nat.dvd_of_mem_divisors h1.1
    have hb1 : p₁.2 ∣ b := Nat.dvd_of_mem_divisors h1.2
    have ha2 : p₂.1 ∣ a := Nat.dvd_of_mem_divisors h2.1
    have hb2 : p₂.2 ∣ b := Nat.dvd_of_mem_divisors h2.2
    have hd1 : p₁.1 ∣ p₂.1 := (h.coprime_dvd_left ha1 |>.coprime_dvd_right hb2).dvd_of_dvd_mul_right
      ⟨p₁.2, heq.symm⟩
    have hd2 : p₂.1 ∣ p₁.1 := (h.coprime_dvd_left ha2 |>.coprime_dvd_right hb1).dvd_of_dvd_mul_right
      ⟨p₂.2, heq⟩
    have hfst : p₁.1 = p₂.1 := Nat.dvd_antisymm hd1 hd2
    have hp1_pos : 0 < p₁.1 := Nat.pos_of_mem_divisors h1.1
    have hsnd : p₁.2 = p₂.2 := Nat.eq_of_mul_eq_mul_left hp1_pos (hfst ▸ heq)
    exact Prod.ext hfst hsnd
  · intro x hx
    have hx' := Nat.mem_divisors.mp hx
    have ha0 : a ≠ 0 := left_ne_zero_of_mul hx'.2
    have hb0 : b ≠ 0 := right_ne_zero_of_mul hx'.2
    let u := Nat.gcd x a
    let v := Nat.gcd x b
    have huv_cop : u.Coprime v :=
      (h.coprime_dvd_left (Nat.gcd_dvd_right x a)).coprime_dvd_right (Nat.gcd_dvd_right x b)
    have hmul_dvd : u * v ∣ x :=
      huv_cop.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left x a) (Nat.gcd_dvd_left x b)
    have hx_dvd : x ∣ u * v := by
      have h1 : x ∣ Nat.gcd (x * x) (Nat.gcd (x * b) (Nat.gcd (a * x) (a * b))) :=
        Nat.dvd_gcd (dvd_mul_right x x) (Nat.dvd_gcd (dvd_mul_right x b)
          (Nat.dvd_gcd (dvd_mul_left x a) hx'.1))
      have h2 : u * v = Nat.gcd (x * x) (Nat.gcd (x * b) (Nat.gcd (a * x) (a * b))) := by
        calc u * v = Nat.gcd x a * Nat.gcd x b := rfl
          _ = Nat.gcd (x * Nat.gcd x b) (a * Nat.gcd x b) := (Nat.gcd_mul_right x (Nat.gcd x b) a).symm
          _ = Nat.gcd (Nat.gcd (x * x) (x * b)) (Nat.gcd (a * x) (a * b)) := by
              rw [Nat.gcd_mul_left, Nat.gcd_mul_left]
          _ = Nat.gcd (x * x) (Nat.gcd (x * b) (Nat.gcd (a * x) (a * b))) := Nat.gcd_assoc ..
      rw [h2]; exact h1
    refine ⟨(u, v), Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right x a, ha0⟩,
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right x b, hb0⟩⟩, Nat.dvd_antisymm hmul_dvd hx_dvd⟩
  · intro p _
    exact (chi4_mul p.1 p.2).symm

private lemma r4_prime_pow_nonneg {p : ℕ} (hp : p.Prime) (k : ℕ) : 0 ≤ r4 (p ^ k) := by
  unfold r4
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  have hp4 : p % 4 = 2 ∨ p % 4 = 1 ∨ p % 4 = 3 := by
    have hmod := Nat.mod_lt p (by norm_num : 0 < 4)
    have hne0 : p % 4 ≠ 0 := by
      intro h0
      have hdvd : 2 ∣ p := by omega
      rcases hp.eq_one_or_self_of_dvd 2 hdvd with h2 | h2
      · omega
      · omega
    omega
  rcases hp4 with h2 | h1 | h3
  · -- `p = 2` (since `p % 4 = 2` and `p` prime)
    have hp2 : p = 2 := by
      have hdvd : 2 ∣ p := by omega
      exact (hp.eq_one_or_self_of_dvd 2 hdvd).resolve_left (by norm_num) |>.symm
    subst hp2
    have hterm : ∀ j ∈ Finset.range (k + 1), chi4 (2 ^ j) = if j = 0 then 1 else 0 := by
      intro j _
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp [chi4]
      · simp only [hj.ne', ↓reduceIte]
        have h2j : 2 ^ j % 4 = 0 ∨ 2 ^ j % 4 = 2 := by
          cases j with
          | zero => omega
          | succ j' =>
            cases j' with
            | zero => right; norm_num
            | succ j'' =>
              left
              have hd : 4 ∣ 2 ^ (j'' + 2) := ⟨2 ^ j'', by ring⟩
              omega
        rcases h2j with h | h <;> simp [chi4, h]
    rw [Finset.sum_congr rfl hterm]
    simp
  · -- `p % 4 = 1`
    have hterm : ∀ j ∈ Finset.range (k + 1), chi4 (p ^ j) = 1 := by
      intro j _
      have hpow : p ^ j % 4 = 1 := by rw [Nat.pow_mod, h1, one_pow]; norm_num
      simp [chi4, hpow]
    rw [Finset.sum_congr rfl hterm]
    simp; positivity
  · -- `p % 4 = 3`
    have hterm_all : ∀ j : ℕ, chi4 (p ^ j) = (-1 : ℝ) ^ j := by
      intro j
      induction j with
      | zero => simp [chi4]
      | succ j ih =>
        rw [pow_succ, chi4_mul, ih, pow_succ]
        have hc : chi4 p = -1 := by simp [chi4, h3]
        rw [hc]
    rw [Finset.sum_congr rfl fun j _ => hterm_all j]
    clear hterm_all
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · -- `k = 2m`: sum up to `2m` is `1`, next term is `-1`, total `0`!
        have hev : ∑ j ∈ Finset.range (m + m + 1), (-1 : ℝ) ^ j = 1 := by
          clear ih
          induction m with
          | zero => simp
          | succ m ihm =>
            rw [show m + 1 + (m + 1) + 1 = (m + m + 1) + 2 by omega,
              Finset.sum_range_succ, Finset.sum_range_succ, ihm]
            have h1 : (-1 : ℝ) ^ (m + m + 1) = -1 := by
              rw [show m + m + 1 = 2 * m + 1 by omega, pow_add, pow_mul]; norm_num
            have h2 : (-1 : ℝ) ^ (m + m + 2) = 1 := by
              rw [show m + m + 2 = 2 * (m + 1) by omega, pow_mul]; norm_num
            linarith
        rw [hev]
        have h1 : (-1 : ℝ) ^ (m + m + 1) = -1 := by
          rw [show m + m + 1 = 2 * m + 1 by omega, pow_add, pow_mul]; norm_num
        linarith
      · -- `k = 2m + 1`: next term is `(-1)^(2m+2) = 1`, so sum ≥ 0 + 1 ≥ 0
        have h2 : (-1 : ℝ) ^ (2 * m + 1 + 1) = 1 := by
          rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, pow_mul]; norm_num
        linarith

private lemma r4_nonneg (n : ℕ) : 0 ≤ r4 n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [r4]
    · rcases eq_or_ne n 1 with rfl | hn1
      · simp [r4, chi4]
      · obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn1
        let e := n.factorization p
        let m := n / p ^ e
        have he_pos : 0 < e := Nat.Prime.factorization_pos_of_dvd hp hn0 hpn
        have hpe_dvd : p ^ e ∣ n := Nat.ordProj_dvd n p
        have hcop : (p ^ e).Coprime m := (Nat.coprime_ordCompl hp hn0).pow_left e
        have hmul : p ^ e * m = n := Nat.mul_div_cancel' hpe_dvd
        have hm_lt : m < n := by
          have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hpe_dvd)
            (pow_pos hp.pos e)
          have hpe_gt : 1 < p ^ e := one_lt_pow₀ hp.one_lt he_pos.ne'
          calc m < p ^ e * m := lt_mul_of_one_lt_left hm_pos hpe_gt
            _ = n := hmul
        rw [← hmul, r4_mul_of_coprime hcop]
        exact mul_nonneg (r4_prime_pow_nonneg hp e) (ih m hm_lt)

private lemma r4_eq_card_divisors_of_oddMod4One {n : ℕ} (hn : OddMod4One n) :
    r4 n = (n.divisors.card : ℝ) := by
  unfold r4
  have hterm : ∀ d ∈ n.divisors, chi4 d = 1 := by
    intro d hd
    have hodd : OddMod4One d := oddMod4One_of_dvd (Nat.dvd_of_mem_divisors hd) hn
    have hm : d % 4 = 1 := mod_four_eq_one_of_oddMod4One hodd
    unfold chi4
    simp [hm]
  rw [Finset.sum_congr rfl hterm]
  simp

/-- Elementary harmonic sum upper bound: `∑_{b=1}^Z 1/b ≤ 1 + log Z` for `Z ≥ 1`. -/
private lemma harmonic_le_one_add_log {Z : ℕ} (hZ : 1 ≤ Z) :
    ∑ b ∈ Finset.Icc 1 Z, (1 : ℝ) / (b : ℝ) ≤ 1 + Real.log (Z : ℝ) := by
  induction Z with
  | zero => omega
  | succ Z ih =>
    rcases Nat.eq_zero_or_pos Z with rfl | hZpos
    · simp
    · have hsub : Finset.Icc 1 (Z + 1) = insert (Z + 1) (Finset.Icc 1 Z) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsub, Finset.sum_insert (by simp)]
      have hih := ih hZpos
      have hZ_pos : (0 : ℝ) < (Z : ℝ) := by positivity
      have hZ1_pos : (0 : ℝ) < ((Z + 1 : ℕ) : ℝ) := by positivity
      have hstep : (1 : ℝ) / ((Z + 1 : ℕ) : ℝ) ≤
          Real.log ((Z + 1 : ℕ) : ℝ) - Real.log (Z : ℝ) := by
        have hlog := Real.log_le_sub_one_of_pos (div_pos hZ_pos hZ1_pos)
        rw [Real.log_div hZ_pos.ne' hZ1_pos.ne'] at hlog
        have heq : (Z : ℝ) / ((Z + 1 : ℕ) : ℝ) - 1 = -(1 / ((Z + 1 : ℕ) : ℝ)) := by
          push_cast; field_simp; ring
        linarith
      linarith

/-- Key double-sum bound: `∑_{n=1}^Z r₄(n)/n ≤ 1 + log Z` for `Z ≥ 1`. -/
private lemma sum_r4_div_le {Z : ℕ} (hZ : 1 ≤ Z) :
    ∑ n ∈ Finset.Icc 1 Z, r4 n / (n : ℝ) ≤ 1 + Real.log (Z : ℝ) := by
  classical
  -- Rewrite LHS as a double sum over `{(b, a) | 1 ≤ b ≤ Z, 1 ≤ a ≤ Z / b}` via `n = a * b`.
  have hdouble : ∑ n ∈ Finset.Icc 1 Z, r4 n / (n : ℝ) =
      ∑ b ∈ Finset.Icc 1 Z, (1 / (b : ℝ)) * ∑ a ∈ Finset.Icc 1 (Z / b), chi4 a / (a : ℝ) := by
    have h1 : ∑ n ∈ Finset.Icc 1 Z, r4 n / (n : ℝ) =
        ∑ n ∈ Finset.Icc 1 Z, ∑ d ∈ n.divisors, chi4 d / (n : ℝ) := by
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [r4, Finset.sum_div]
    rw [h1, Finset.sum_sigma']
    have h2 : ∑ b ∈ Finset.Icc 1 Z, (1 / (b : ℝ)) * ∑ a ∈ Finset.Icc 1 (Z / b), chi4 a / (a : ℝ) =
        ∑ p ∈ (Finset.Icc 1 Z).sigma (fun b => Finset.Icc 1 (Z / b)),
          chi4 p.2 / ((p.2 * p.1 : ℕ) : ℝ) := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      push_cast; ring
    rw [h2]
    refine Finset.sum_bij (fun (p : Σ n : ℕ, ℕ) _ => (⟨p.1 / p.2, p.2⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
    · rintro ⟨n, d⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hp.2.1 (by omega)
      have hq_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hp.2.1) hd_pos
      have hq_le : n / d ≤ Z := le_trans (Nat.div_le_self n d) hp.1.2
      have hd_le : d ≤ Z / (n / d) := by
        rw [Nat.le_div_iff_mul_le hq_pos, Nat.mul_div_cancel' hp.2.1]
        exact hp.1.2
      exact ⟨⟨hq_pos, hq_le⟩, ⟨hd_pos, hd_le⟩⟩
    · rintro ⟨n₁, d₁⟩ hp₁ ⟨n₂, d₂⟩ hp₂ heq
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp₁ hp₂
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      rcases heq with ⟨hq, rfl⟩
      have hn : n₁ = n₂ := by
        rw [← Nat.mul_div_cancel' hp₁.2.1, ← Nat.mul_div_cancel' hp₂.2.1, hq]
      subst hn; rfl
    · rintro ⟨b, a⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
      have hab_pos : 1 ≤ a * b := Nat.mul_pos hp.2.1 hp.1.1
      have hab_le : a * b ≤ Z := by
        have := (Nat.le_div_iff_mul_le hp.1.1).mp hp.2.2
        exact this
      refine ⟨⟨a * b, a⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
        exact ⟨⟨hab_pos, hab_le⟩, dvd_mul_right a b, by omega⟩
      · simp [Nat.mul_div_cancel_left b hp.2.1]
    · rintro ⟨n, d⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp
      rw [Nat.mul_div_cancel' hp.2.1]
  rw [hdouble]
  calc ∑ b ∈ Finset.Icc 1 Z, (1 / (b : ℝ)) * ∑ a ∈ Finset.Icc 1 (Z / b), chi4 a / (a : ℝ)
      ≤ ∑ b ∈ Finset.Icc 1 Z, (1 / (b : ℝ)) * 1 := by
        refine Finset.sum_le_sum fun b _ => ?_
        exact mul_le_mul_of_nonneg_left (chi4_sum_le_one (Z / b)) (by positivity)
    _ = ∑ b ∈ Finset.Icc 1 Z, (1 : ℝ) / (b : ℝ) := by simp
    _ ≤ 1 + Real.log (Z : ℝ) := harmonic_le_one_add_log hZ

/-- Reciprocal sum over `OddMod4One` integers up to `Y` is `≤ √(1 + 2 * log Y)`. -/
private lemma sum_inv_oddMod4One_le {Y : ℕ} (hY : 1 ≤ Y) :
    ∑ m ∈ (Finset.Icc 1 Y).filter OddMod4One, (1 : ℝ) / (m : ℝ) ≤
      Real.sqrt (1 + 2 * Real.log (Y : ℝ)) := by
  classical
  set S := (Finset.Icc 1 Y).filter OddMod4One
  have hsum_nonneg : 0 ≤ ∑ m ∈ S, (1 : ℝ) / (m : ℝ) :=
    Finset.sum_nonneg fun m _ => by positivity
  have hsq : (∑ m ∈ S, (1 : ℝ) / (m : ℝ)) ^ 2 ≤ 1 + 2 * Real.log (Y : ℝ) := by
    have hmul : (∑ m ∈ S, (1 : ℝ) / (m : ℝ)) ^ 2 =
        ∑ p ∈ S ×ˢ S, (1 : ℝ) / ((p.1 * p.2 : ℕ) : ℝ) := by
      rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_congr rfl fun p _ => ?_
      push_cast; ring
    rw [hmul]
    set T := (Finset.Icc 1 (Y ^ 2)).filter OddMod4One
    have hmaps : ∀ p ∈ S ×ˢ S, p.1 * p.2 ∈ T := by
      intro p hp
      have h1 := Finset.mem_filter.mp (Finset.mem_product.mp hp).1
      have h2 := Finset.mem_filter.mp (Finset.mem_product.mp hp).2
      have h1I := Finset.mem_Icc.mp h1.1
      have h2I := Finset.mem_Icc.mp h2.1
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos h1I.1 h2I.1, ?_⟩,
        oddMod4One_mul h1.2 h2.2⟩
      rw [sq]; exact Nat.mul_le_mul h1I.2 h2I.2
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hfiber : ∀ n ∈ T,
        ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 * p.2 = n), (1 : ℝ) / ((p.1 * p.2 : ℕ) : ℝ) ≤
          r4 n / (n : ℝ) := by
      intro n hn
      have hnT := Finset.mem_filter.mp hn
      have hconst : ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 * p.2 = n), (1 : ℝ) / ((p.1 * p.2 : ℕ) : ℝ) =
          (((S ×ˢ S).filter (fun p => p.1 * p.2 = n)).card : ℝ) / (n : ℝ) := by
        rw [Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2]),
          Finset.sum_const, nsmul_eq_mul, mul_one_div]
      rw [hconst, r4_eq_card_divisors_of_oddMod4One hnT.2]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
      have hcard : ((S ×ˢ S).filter (fun p => p.1 * p.2 = n)).card ≤ n.divisors.card := by
        refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
        · intro p hp
          have hpF := Finset.mem_filter.mp hp
          have hnI := Finset.mem_Icc.mp hnT.1
          exact Finset.mem_coe.mpr (Nat.mem_divisors.mpr ⟨⟨p.2, hpF.2.symm⟩, by omega⟩)
        · intro p₁ hp₁ p₂ hp₂ heq
          have h1 := (Finset.mem_filter.mp hp₁).2
          have h2 := (Finset.mem_filter.mp hp₂).2
          have hp1_pos : 0 < p₁.1 := (Finset.mem_filter.mp (Finset.mem_product.mp
            (Finset.mem_filter.mp hp₁).1).1).2.1
          have hsnd : p₁.2 = p₂.2 := Nat.eq_of_mul_eq_mul_left hp1_pos (by rw [h1, ← h2, heq])
          exact Prod.ext heq hsnd
      exact_mod_cast hcard
    calc ∑ n ∈ T, ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 * p.2 = n), (1 : ℝ) / ((p.1 * p.2 : ℕ) : ℝ)
        ≤ ∑ n ∈ T, r4 n / (n : ℝ) := Finset.sum_le_sum hfiber
      _ ≤ ∑ n ∈ Finset.Icc 1 (Y ^ 2), r4 n / (n : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
          intro n _ _
          exact div_nonneg (r4_nonneg n) (Nat.cast_nonneg n)
      _ ≤ 1 + Real.log ((Y ^ 2 : ℕ) : ℝ) := sum_r4_div_le (by nlinarith)
      _ = 1 + 2 * Real.log (Y : ℝ) := by
          rw [Nat.cast_pow, Real.log_pow]; ring
  rw [← Real.sqrt_sq hsum_nonneg]
  exact Real.sqrt_le_sqrt hsq

/-- Reciprocal sum over `NoMod4Three` integers up to `Y` is `≤ 2 * √(1 + 2 * log Y)`. -/
private lemma sum_inv_noMod4Three_le {Y : ℕ} (hY : 1 ≤ Y) :
    ∑ d ∈ (Finset.Icc 1 Y).filter NoMod4Three, (1 : ℝ) / (d : ℝ) ≤
      2 * Real.sqrt (1 + 2 * Real.log (Y : ℝ)) := by
  classical
  set S_M := (Finset.Icc 1 Y).filter NoMod4Three
  set S_odd := (Finset.Icc 1 Y).filter OddMod4One
  -- Map each `d ∈ S_M` injectively to `(d.factorization 2, d / 2^(d.factorization 2)) ∈ range (Y+1) × S_odd`.
  let f : ℕ → ℕ × ℕ := fun d => (d.factorization 2, d / 2 ^ (d.factorization 2))
  have hf_mem : ∀ d ∈ S_M, f d ∈ Finset.range (Y + 1) ×ˢ S_odd := by
    intro d hd
    have hdF := Finset.mem_filter.mp hd
    have hdI := Finset.mem_Icc.mp hdF.1
    set a := d.factorization 2
    set m := d / 2 ^ a
    have ha_dvd : 2 ^ a ∣ d := Nat.ordProj_dvd d 2
    have hmul : 2 ^ a * m = d := Nat.mul_div_cancel' ha_dvd
    have ha_le : a ≤ Y := by
      have h2a_le : 2 ^ a ≤ d := Nat.le_of_dvd (by omega) ha_dvd
      have hlt : a < 2 ^ a := Nat.lt_two_pow_self
      omega
    have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd (by omega) ha_dvd) (by positivity)
    have hm_le : m ≤ Y := le_trans (Nat.div_le_self d _) hdI.2
    have hm_odd : OddMod4One m := by
      refine ⟨hm_pos, fun p hp hpm => ?_⟩
      have hpd : p ∣ d := dvd_trans hpm (Nat.div_dvd_of_dvd ha_dvd)
      have hp_ne3 : p % 4 ≠ 3 := hdF.2.2 p hp hpd
      have hp_ne2 : p ≠ 2 := by
        intro hp2
        subst hp2
        have hd0 : d ≠ 0 := by omega
        have hcop : Nat.Coprime 2 m := Nat.coprime_ordCompl Nat.prime_two hd0
        have h2g : 2 ∣ Nat.gcd 2 m := Nat.dvd_gcd dvd_rfl hpm
        rw [hcop.gcd_eq_one] at h2g
        omega
      have hodd_p : p % 2 = 1 := by
        rcases hp.eq_two_or_odd with h2 | hodd
        · exact absurd h2 hp_ne2
        · exact hodd
      omega
    dsimp only [f]
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩, hm_odd⟩⟩
  have hf_inj : Set.InjOn f (S_M : Set ℕ) := by
    intro d₁ hd₁ d₂ hd₂ heq
    have ha : d₁.factorization 2 = d₂.factorization 2 := congrArg Prod.fst heq
    have hm : d₁ / 2 ^ d₁.factorization 2 = d₂ / 2 ^ d₂.factorization 2 := congrArg Prod.snd heq
    rw [← Nat.mul_div_cancel' (Nat.ordProj_dvd d₁ 2),
      ← Nat.mul_div_cancel' (Nat.ordProj_dvd d₂ 2), ha, ← hm, ha]
  have hsum_le : ∑ d ∈ S_M, (1 : ℝ) / (d : ℝ) ≤
      ∑ p ∈ Finset.range (Y + 1) ×ˢ S_odd, (1 / (2 : ℝ) ^ p.1) * (1 / (p.2 : ℝ)) := by
    have hrewrite : ∑ d ∈ S_M, (1 : ℝ) / (d : ℝ) =
        ∑ d ∈ S_M, (1 / (2 : ℝ) ^ (f d).1) * (1 / ((f d).2 : ℝ)) := by
      refine Finset.sum_congr rfl fun d _ => ?_
      have hmul : (2 ^ (d.factorization 2) * (d / 2 ^ d.factorization 2) : ℕ) = d :=
        Nat.mul_div_cancel' (Nat.ordProj_dvd d 2)
      have hcast : ((2 : ℝ) ^ (d.factorization 2)) * ((d / 2 ^ d.factorization 2 : ℕ) : ℝ) = (d : ℝ) := by
        exact_mod_cast hmul
      dsimp only [f]
      rw [one_div_mul_one_div, hcast]
    rw [hrewrite]
    have hsum_img : ∑ d ∈ S_M, (1 / (2 : ℝ) ^ (f d).1) * (1 / ((f d).2 : ℝ)) =
        ∑ p ∈ S_M.image f, (1 / (2 : ℝ) ^ p.1) * (1 / (p.2 : ℝ)) :=
      (Finset.sum_image (f := fun p : ℕ × ℕ => (1 / (2 : ℝ) ^ p.1) * (1 / (p.2 : ℝ)))
        (fun x hx y hy hxy => hf_inj hx hy hxy)).symm
    rw [hsum_img]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => by positivity)
    intro x hx
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
    exact hf_mem d hd
  have hprod : ∑ p ∈ Finset.range (Y + 1) ×ˢ S_odd, (1 / (2 : ℝ) ^ p.1) * (1 / (p.2 : ℝ)) =
      (∑ a ∈ Finset.range (Y + 1), (1 / 2 : ℝ) ^ a) * ∑ m ∈ S_odd, (1 : ℝ) / (m : ℝ) := by
    rw [Finset.sum_product]
    simp only [← Finset.mul_sum, ← Finset.sum_mul, one_div_pow]
  have hgeom : ∑ a ∈ Finset.range (Y + 1), (1 / 2 : ℝ) ^ a ≤ 2 := by
    rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    have hpow_nonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (Y + 1) := by positivity
    have hnum : ((1 / 2 : ℝ) ^ (Y + 1) - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ (Y + 1) := by
      ring
    linarith
  calc ∑ d ∈ S_M, (1 : ℝ) / (d : ℝ)
      ≤ (∑ a ∈ Finset.range (Y + 1), (1 / 2 : ℝ) ^ a) * ∑ m ∈ S_odd, (1 : ℝ) / (m : ℝ) :=
        hsum_le.trans_eq hprod
    _ ≤ 2 * Real.sqrt (1 + 2 * Real.log (Y : ℝ)) :=
        mul_le_mul hgeom (sum_inv_oddMod4One_le hY)
          (Finset.sum_nonneg fun m _ => by positivity) (by norm_num)

/-- Landau-style elementary upper bound on `M(Y) = #{m ∈ [1, Y] | NoMod4Three m}`:
for all `Y ≥ 3`, `M(Y) ≤ 60 * Y / √(log Y)`. -/
private lemma card_noMod4Three_le {Y : ℕ} (hY : 3 ≤ Y) :
    (((Finset.Icc 1 Y).filter NoMod4Three).card : ℝ) ≤
      60 * (Y : ℝ) / Real.sqrt (Real.log (Y : ℝ)) := by
  classical
  set S_M := (Finset.Icc 1 Y).filter NoMod4Three
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by positivity
  have hlogY_ge1 : (1 : ℝ) ≤ Real.log (Y : ℝ) := by
    have he : Real.exp 1 ≤ (Y : ℝ) := by
      have := Real.exp_one_lt_d9
      have h3 : (3 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (Y : ℝ) := Real.log_le_log (Real.exp_pos 1) he
  have hlogY_pos : (0 : ℝ) < Real.log (Y : ℝ) := by linarith
  -- Upper bound `∑_{m ∈ S_M} log m ≤ ∑_{d ∈ S_M} ψ(Y / d) ≤ 6 * Y * ∑_{d ∈ S_M} 1 / d`.
  have hsum_log_le : ∑ m ∈ S_M, Real.log (m : ℝ) ≤
      12 * (Y : ℝ) * Real.sqrt (1 + 2 * Real.log (Y : ℝ)) := by
    have hvon : ∑ m ∈ S_M, Real.log (m : ℝ) =
        ∑ m ∈ S_M, ∑ k ∈ m.divisors, Λ k := by
      refine Finset.sum_congr rfl fun m _ => ?_
      exact (ArithmeticFunction.vonMangoldt_sum).symm
    rw [hvon, Finset.sum_sigma']
    -- Map `(m, k) ↦ (m / k, k)` injectively into `Σ d ∈ S_M, Ioc 0 (Y / d)`.
    let T := S_M.sigma (fun d => Finset.Ioc 0 (Y / d))
    let g : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun p => ⟨p.1 / p.2, p.2⟩
    have hg_maps : ∀ p ∈ S_M.sigma Nat.divisors, g p ∈ T := by
      rintro ⟨m, k⟩ hp
      simp only [Finset.mem_sigma, S_M, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors] at hp
      have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos hp.2.1 (by omega)
      have hq_pos : 0 < m / k := Nat.div_pos (Nat.le_of_dvd (by omega) hp.2.1) hk_pos
      have hq_le : m / k ≤ Y := le_trans (Nat.div_le_self m k) hp.1.1.2
      have hq_M : NoMod4Three (m / k) := noMod4Three_of_dvd (Nat.div_dvd_of_dvd hp.2.1) hp.1.2
      have hk_le : k ≤ Y / (m / k) := by
        rw [Nat.le_div_iff_mul_le hq_pos, Nat.mul_div_cancel' hp.2.1]
        exact hp.1.1.2
      simp only [T, g, Finset.mem_sigma, S_M, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      exact ⟨⟨⟨hq_pos, hq_le⟩, hq_M⟩, ⟨hk_pos, hk_le⟩⟩
    have hg_inj : Set.InjOn g ((S_M.sigma Nat.divisors : Finset (Σ _ : ℕ, ℕ)) : Set (Σ _ : ℕ, ℕ)) := by
      rintro ⟨m₁, k₁⟩ hp₁ ⟨m₂, k₂⟩ hp₂ heq
      simp only [Finset.mem_coe, Finset.mem_sigma, Nat.mem_divisors] at hp₁ hp₂
      simp only [g, Sigma.mk.inj_iff, heq_eq_eq] at heq
      rcases heq with ⟨hq, rfl⟩
      have hm : m₁ = m₂ := by
        rw [← Nat.mul_div_cancel' hp₁.2.1, ← Nat.mul_div_cancel' hp₂.2.1, hq]
      subst hm; rfl
    have hle_T : ∑ p ∈ S_M.sigma Nat.divisors, Λ p.2 ≤ ∑ q ∈ T, Λ q.2 := by
      have h1 : ∑ p ∈ S_M.sigma Nat.divisors, Λ p.2 =
          ∑ q ∈ (S_M.sigma Nat.divisors).image g, Λ q.2 :=
        (Finset.sum_image (f := fun q : (Σ _ : ℕ, ℕ) => Λ q.2)
          (fun x hx y hy hxy => hg_inj hx hy hxy)).symm
      rw [h1]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun q _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      exact hg_maps p hp
    have hT_eq : ∑ q ∈ T, Λ q.2 = ∑ d ∈ S_M, Chebyshev.psi ((Y / d : ℕ) : ℝ) := by
      dsimp only [T]
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Chebyshev.psi, Nat.floor_natCast]
    have hlog4_lt : Real.log 4 + 4 ≤ 6 := by
      have h4 : (4 : ℝ) ≤ Real.exp 2 := by
        have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)]
        have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith
      have hlog4 : Real.log 4 ≤ 2 := by
        calc Real.log 4 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) h4
          _ = 2 := Real.log_exp 2
      linarith
    calc ∑ p ∈ S_M.sigma Nat.divisors, Λ p.2
        ≤ ∑ d ∈ S_M, Chebyshev.psi ((Y / d : ℕ) : ℝ) := hle_T.trans_eq hT_eq
      _ ≤ ∑ d ∈ S_M, 6 * ((Y : ℝ) / (d : ℝ)) := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hpsi := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg (Y / d))
          have hdiv_le : ((Y / d : ℕ) : ℝ) ≤ (Y : ℝ) / (d : ℝ) := Nat.cast_div_le
          have h0 : 0 ≤ ((Y / d : ℕ) : ℝ) := Nat.cast_nonneg _
          nlinarith
      _ = 6 * (Y : ℝ) * ∑ d ∈ S_M, (1 : ℝ) / (d : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ => by ring
      _ ≤ 6 * (Y : ℝ) * (2 * Real.sqrt (1 + 2 * Real.log (Y : ℝ))) :=
          mul_le_mul_of_nonneg_left (sum_inv_noMod4Three_le (by omega)) (by positivity)
      _ = 12 * (Y : ℝ) * Real.sqrt (1 + 2 * Real.log (Y : ℝ)) := by ring
  -- Lower bound `∑_{m ∈ S_M} log m ≥ (|S_M| - √Y) * (1/2) * log Y`.
  let sY := Nat.sqrt Y
  have hlow : ((S_M.card : ℝ) - (sY : ℝ)) * ((1 / 2 : ℝ) * Real.log (Y : ℝ)) ≤
      ∑ m ∈ S_M, Real.log (m : ℝ) := by
    let S_big := S_M.filter (fun m => sY < m)
    let S_small := S_M.filter (fun m => m ≤ sY)
    have hcard_small : S_small.card ≤ sY := by
      have hsub : S_small ⊆ Finset.Icc 1 sY := by
        intro m hm
        have hmF := Finset.mem_filter.mp hm
        have hmI := Finset.mem_Icc.mp (Finset.mem_filter.mp hmF.1).1
        exact Finset.mem_Icc.mpr ⟨hmI.1, hmF.2⟩
      exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
    have hcard_split : S_M.card = S_big.card + S_small.card := by
      have := Finset.card_filter_add_card_filter_not (s := S_M) (p := fun m => sY < m)
      have heq : S_M.filter (fun m => ¬ sY < m) = S_small := by
        ext m; simp only [S_small, Finset.mem_filter, not_lt]
      rw [heq] at this
      exact this.symm
    have hcard_ge : (S_M.card : ℝ) - (sY : ℝ) ≤ (S_big.card : ℝ) := by
      have h1 : (S_M.card : ℝ) = (S_big.card : ℝ) + (S_small.card : ℝ) := by exact_mod_cast hcard_split
      have h2 : (S_small.card : ℝ) ≤ (sY : ℝ) := by exact_mod_cast hcard_small
      linarith
    have hbig_log : ∀ m ∈ S_big, (1 / 2 : ℝ) * Real.log (Y : ℝ) ≤ Real.log (m : ℝ) := by
      intro m hm
      have hlt : sY < m := (Finset.mem_filter.mp hm).2
      have hY_lt : Y < m ^ 2 := by
        have h1 : Y < (sY + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt Y
        have h2 : sY + 1 ≤ m := hlt
        nlinarith
      have hY_le_real : (Y : ℝ) ≤ (m : ℝ) ^ 2 := by exact_mod_cast hY_lt.le
      have hlog := Real.log_le_log hY_pos hY_le_real
      rw [Real.log_pow] at hlog
      push_cast at hlog
      linarith
    calc ((S_M.card : ℝ) - (sY : ℝ)) * ((1 / 2 : ℝ) * Real.log (Y : ℝ))
        ≤ (S_big.card : ℝ) * ((1 / 2 : ℝ) * Real.log (Y : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard_ge (by positivity)
      _ = ∑ _m ∈ S_big, (1 / 2 : ℝ) * Real.log (Y : ℝ) := by simp
      _ ≤ ∑ m ∈ S_big, Real.log (m : ℝ) := Finset.sum_le_sum hbig_log
      _ ≤ ∑ m ∈ S_M, Real.log (m : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
          intro m hm _
          have hm1 : (1 : ℝ) ≤ (m : ℝ) := by
            exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
          exact Real.log_nonneg hm1
  -- Combine lower and upper bounds!
  have hsqrt12 : Real.sqrt (1 + 2 * Real.log (Y : ℝ)) ≤ 2 * Real.sqrt (Real.log (Y : ℝ)) := by
    have h1 : 1 + 2 * Real.log (Y : ℝ) ≤ 4 * Real.log (Y : ℝ) := by linarith
    calc Real.sqrt (1 + 2 * Real.log (Y : ℝ))
        ≤ Real.sqrt (4 * Real.log (Y : ℝ)) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt (2 ^ 2 * Real.log (Y : ℝ)) := by norm_num
      _ = 2 * Real.sqrt (Real.log (Y : ℝ)) := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hstep1 : ((S_M.card : ℝ) - (sY : ℝ)) * ((1 / 2 : ℝ) * Real.log (Y : ℝ)) ≤
      24 * (Y : ℝ) * Real.sqrt (Real.log (Y : ℝ)) := by
    have htmp := hlow.trans hsum_log_le
    nlinarith
  have hsY_le : (sY : ℝ) ≤ Real.sqrt (Y : ℝ) := by
    have h1 : (sY : ℝ) ^ 2 ≤ (Y : ℝ) := by
      have hnat : sY ^ 2 ≤ Y := by rw [sq]; exact Nat.sqrt_le Y
      exact_mod_cast hnat
    rw [← Real.sqrt_sq (Nat.cast_nonneg sY)]
    exact Real.sqrt_le_sqrt h1
  have hsqrt_log_le : Real.sqrt (Real.log (Y : ℝ)) ≤ Real.sqrt (Y : ℝ) := by
    refine Real.sqrt_le_sqrt ?_
    have := Real.log_le_sub_one_of_pos hY_pos
    linarith
  have hdiv_sqrt : Real.sqrt (Y : ℝ) ≤ (Y : ℝ) / Real.sqrt (Real.log (Y : ℝ)) := by
    rw [le_div_iff₀ (Real.sqrt_pos.mpr hlogY_pos)]
    calc Real.sqrt (Y : ℝ) * Real.sqrt (Real.log (Y : ℝ))
        ≤ Real.sqrt (Y : ℝ) * Real.sqrt (Y : ℝ) :=
          mul_le_mul_of_nonneg_left hsqrt_log_le (Real.sqrt_nonneg _)
      _ = (Y : ℝ) := Real.mul_self_sqrt hY_pos.le
  have hS_sub : (S_M.card : ℝ) - (sY : ℝ) ≤ 48 * (Y : ℝ) / Real.sqrt (Real.log (Y : ℝ)) := by
    have hmul_log : 48 * (Y : ℝ) / Real.sqrt (Real.log (Y : ℝ)) * ((1 / 2 : ℝ) * Real.log (Y : ℝ)) =
        24 * (Y : ℝ) * Real.sqrt (Real.log (Y : ℝ)) := by
      have hsq : Real.sqrt (Real.log (Y : ℝ)) * Real.sqrt (Real.log (Y : ℝ)) = Real.log (Y : ℝ) :=
        Real.mul_self_sqrt hlogY_pos.le
      have hne : Real.sqrt (Real.log (Y : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hlogY_pos).ne'
      field_simp [hne]
      linarith [hsq]
    nlinarith
  have h48_60 : 48 * (Y : ℝ) / Real.sqrt (Real.log (Y : ℝ)) +
      (Y : ℝ) / Real.sqrt (Real.log (Y : ℝ)) ≤ 60 * (Y : ℝ) / Real.sqrt (Real.log (Y : ℝ)) := by
    have hpos_q : (0 : ℝ) ≤ (Y : ℝ) / Real.sqrt (Real.log (Y : ℝ)) := by positivity
    have h48 : 48 * (Y : ℝ) / Real.sqrt (Real.log (Y : ℝ)) =
        48 * ((Y : ℝ) / Real.sqrt (Real.log (Y : ℝ))) := by ring
    have h60 : 60 * (Y : ℝ) / Real.sqrt (Real.log (Y : ℝ)) =
        60 * ((Y : ℝ) / Real.sqrt (Real.log (Y : ℝ))) := by ring
    linarith
  linarith

/-- Telescoping tail bound `∑_{s = a + 1}^b 1 / s^2 ≤ 1 / a` for `a ≥ 1`. -/
private lemma sum_inv_sq_tail_le {a b : ℕ} (ha : 1 ≤ a) :
    ∑ s ∈ Finset.Icc (a + 1) b, (1 : ℝ) / ((s : ℝ) ^ 2) ≤ 1 / (a : ℝ) := by
  have hterm : ∀ s ∈ Finset.Icc (a + 1) b,
      (1 : ℝ) / ((s : ℝ) ^ 2) ≤ 1 / ((s - 1 : ℕ) : ℝ) - 1 / (s : ℝ) := by
    intro s hs
    have hs2 : 2 ≤ s := by have := (Finset.mem_Icc.mp hs).1; omega
    have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
    have hs1_pos : (0 : ℝ) < ((s - 1 : ℕ) : ℝ) := by
      have : 1 ≤ s - 1 := by omega
      positivity
    have hcast : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [hcast]
    have hsub_pos : (0 : ℝ) < (s : ℝ) - 1 := by linarith
    rw [div_sub_div _ _ hsub_pos.ne' hs_pos.ne']
    have hnum : 1 * (s : ℝ) - ((s : ℝ) - 1) * 1 = 1 := by ring
    rw [hnum]
    refine div_le_div_of_nonneg_left (by norm_num) (mul_pos hsub_pos hs_pos) ?_
    nlinarith
  calc ∑ s ∈ Finset.Icc (a + 1) b, (1 : ℝ) / ((s : ℝ) ^ 2)
      ≤ ∑ s ∈ Finset.Icc (a + 1) b, (1 / ((s - 1 : ℕ) : ℝ) - 1 / (s : ℝ)) :=
        Finset.sum_le_sum hterm
    _ ≤ 1 / (a : ℝ) := by
        induction b with
        | zero =>
          have : Finset.Icc (a + 1) 0 = ∅ := Finset.Icc_eq_empty (by omega)
          rw [this, Finset.sum_empty]; positivity
        | succ b ih =>
          by_cases hle : a + 1 ≤ b + 1
          · have hsub : Finset.Icc (a + 1) (b + 1) =
                insert (b + 1) (Finset.Icc (a + 1) b) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            -- Easier: direct telescoping equality `= 1/a - 1/b` for `b ≥ a`!
            have htelesc : ∀ c : ℕ, a ≤ c →
                ∑ s ∈ Finset.Icc (a + 1) c, (1 / ((s - 1 : ℕ) : ℝ) - 1 / (s : ℝ)) =
                  1 / (a : ℝ) - 1 / (c : ℝ) := by
              intro c hac
              induction c with
              | zero => omega
              | succ c ihc =>
                rcases eq_or_lt_of_le hac with rfl | hlt
                · simp
                · have hsub' : Finset.Icc (a + 1) (c + 1) =
                      insert (c + 1) (Finset.Icc (a + 1) c) := by
                    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                  rw [hsub', Finset.sum_insert (by simp), ihc (by omega)]
                  simp only [Nat.add_sub_cancel]
                  ring
            rw [htelesc (b + 1) (by omega)]
            have : (0 : ℝ) ≤ 1 / ((b + 1 : ℕ) : ℝ) := by positivity
            linarith
          · have : Finset.Icc (a + 1) (b + 1) = ∅ := Finset.Icc_eq_empty hle
            rw [this, Finset.sum_empty]; positivity

/-- Landau's upper bound: the number of sums of two squares in `[1, X]` is `≤ 260 * X / √(log X)`
for all `X ≥ 16`. -/
private lemma card_two_squares_le {X : ℕ} (hX : 16 ≤ X) :
    (((Finset.Icc 1 X).filter fun k => ∃ a b : ℕ, k = a ^ 2 + b ^ 2).card : ℝ) ≤
      260 * (X : ℝ) / Real.sqrt (Real.log (X : ℝ)) := by
  classical
  set B := (Finset.Icc 1 X).filter fun k => ∃ a b : ℕ, k = a ^ 2 + b ^ 2
  have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
  have hlogX_pos : (0 : ℝ) < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  -- Cover `B` by `⋃_{s=1}^X {s^2 * m | m ∈ (Icc 1 (X / s^2)).filter NoMod4Three}`.
  have hcover : B ⊆ (Finset.Icc 1 X).biUnion (fun s =>
      ((Finset.Icc 1 (X / s ^ 2)).filter NoMod4Three).image (fun m => s ^ 2 * m)) := by
    intro k hk
    have hkF := Finset.mem_filter.mp hk
    have hkI := Finset.mem_Icc.mp hkF.1
    obtain ⟨s, m, hs, hm, rfl⟩ := sq_add_sq_decomp hkI.1 hkF.2
    refine Finset.mem_biUnion.mpr ⟨s, Finset.mem_Icc.mpr ⟨hs, ?_⟩, ?_⟩
    · have hs_le_sq : s ≤ s ^ 2 := by rw [sq]; exact Nat.le_mul_self s
      have hsq_le : s ^ 2 ≤ s ^ 2 * m := Nat.le_mul_of_pos_right _ hm.1
      omega
    · refine Finset.mem_image.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm.1, ?_⟩, hm⟩, rfl⟩
      rw [Nat.le_div_iff_mul_le (pow_pos hs 2), mul_comm]
      exact hkI.2
  have hcard_le : (B.card : ℝ) ≤
      ∑ s ∈ Finset.Icc 1 X, (((Finset.Icc 1 (X / s ^ 2)).filter NoMod4Three).card : ℝ) := by
    have hnat : B.card ≤ ∑ s ∈ Finset.Icc 1 X,
        ((Finset.Icc 1 (X / s ^ 2)).filter NoMod4Three).card := by
      calc B.card
          ≤ ((Finset.Icc 1 X).biUnion fun s =>
              ((Finset.Icc 1 (X / s ^ 2)).filter NoMod4Three).image (fun m => s ^ 2 * m)).card :=
            Finset.card_le_card hcover
        _ ≤ ∑ s ∈ Finset.Icc 1 X,
              (((Finset.Icc 1 (X / s ^ 2)).filter NoMod4Three).image (fun m => s ^ 2 * m)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ s ∈ Finset.Icc 1 X, ((Finset.Icc 1 (X / s ^ 2)).filter NoMod4Three).card :=
            Finset.sum_le_sum fun s _ => Finset.card_image_le
    exact_mod_cast hnat
  -- Split the sum at `S₀ := Nat.sqrt (Nat.sqrt X)` (note `S₀ ≥ 2` since `X ≥ 16`, and `S₀^2 ≤ √X`).
  let S₀ := Nat.sqrt (Nat.sqrt X)
  have hS0_ge2 : 2 ≤ S₀ := by
    have h1 : 4 ≤ Nat.sqrt X := Nat.le_sqrt.mpr (by omega)
    exact Nat.le_sqrt.mpr (by omega)
  have hS0_le : S₀ ≤ X := le_trans (Nat.sqrt_le_self _) (Nat.sqrt_le_self _)
  have hsplit : ∑ s ∈ Finset.Icc 1 X, (((Finset.Icc 1 (X / s ^ 2)).filter NoMod4Three).card : ℝ) =
      (∑ s ∈ Finset.Icc 1 S₀, (((Finset.Icc 1 (X / s ^ 2)).filter NoMod4Three).card : ℝ)) +
      (∑ s ∈ Finset.Icc (S₀ + 1) X, (((Finset.Icc 1 (X / s ^ 2)).filter NoMod4Three).card : ℝ)) := by
    have hunion : Finset.Icc 1 X = Finset.Icc 1 S₀ ∪ Finset.Icc (S₀ + 1) X := by
      ext s; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 S₀) (Finset.Icc (S₀ + 1) X) := by
      rw [Finset.disjoint_left]
      intro s hs1 hs2
      have := (Finset.mem_Icc.mp hs1).2
      have := (Finset.mem_Icc.mp hs2).1
      omega
    rw [hunion, Finset.sum_union hdisj]
  -- Part 1 (`1 ≤ s ≤ S₀`): `X / s^2 ≥ Nat.sqrt X ≥ 4 ≥ 3`, and `log (X / s^2) ≥ (1/3) * log X`.
  have hpart1 : ∑ s ∈ Finset.Icc 1 S₀,
      (((Finset.Icc 1 (X / s ^ 2)).filter NoMod4Three).card : ℝ) ≤
      240 * (X : ℝ) / Real.sqrt (Real.log (X : ℝ)) := by
    have hterm : ∀ s ∈ Finset.Icc 1 S₀,
        (((Finset.Icc 1 (X / s ^ 2)).filter NoMod4Three).card : ℝ) ≤
          120 * (X : ℝ) / Real.sqrt (Real.log (X : ℝ)) * (1 / ((s : ℝ) ^ 2)) := by
      intro s hs
      have hsI := Finset.mem_Icc.mp hs
      have hs2_le : s ^ 2 ≤ Nat.sqrt X := by
        calc s ^ 2 ≤ S₀ ^ 2 := Nat.pow_le_pow_left hsI.2 2
          _ ≤ Nat.sqrt X := by rw [sq]; exact Nat.sqrt_le (Nat.sqrt X)
      have hY_ge4 : 4 ≤ X / s ^ 2 := by
        have hsqX : 4 ≤ Nat.sqrt X := Nat.le_sqrt.mpr (by omega)
        have hprod : 4 * s ^ 2 ≤ X := by
          calc 4 * s ^ 2 ≤ Nat.sqrt X * Nat.sqrt X := Nat.mul_le_mul hsqX hs2_le
            _ ≤ X := Nat.sqrt_le X
        exact (Nat.le_div_iff_mul_le (pow_pos hsI.1 2)).mpr hprod
      have hM := card_noMod4Three_le (Y := X / s ^ 2) (by omega)
      have hX_le_cube : X ≤ (X / s ^ 2) ^ 3 := by
        have hdiv : Nat.sqrt X ≤ X / s ^ 2 := by
          rw [Nat.le_div_iff_mul_le (pow_pos hsI.1 2)]
          calc Nat.sqrt X * s ^ 2 ≤ Nat.sqrt X * Nat.sqrt X := Nat.mul_le_mul_left _ hs2_le
            _ ≤ X := Nat.sqrt_le X
        have hsqrt_gt : X < (Nat.sqrt X + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt X
        have h4 : 4 ≤ Nat.sqrt X := Nat.le_sqrt.mpr (by omega)
        have hcub : (Nat.sqrt X + 1) ^ 2 ≤ (Nat.sqrt X) ^ 3 := by nlinarith
        have hpow : (Nat.sqrt X) ^ 3 ≤ (X / s ^ 2) ^ 3 := Nat.pow_le_pow_left hdiv 3
        omega
      have hlog_ge : (1 / 3 : ℝ) * Real.log (X : ℝ) ≤ Real.log ((X / s ^ 2 : ℕ) : ℝ) := by
        have hreal : (X : ℝ) ≤ ((X / s ^ 2 : ℕ) : ℝ) ^ 3 := by exact_mod_cast hX_le_cube
        have hlog := Real.log_le_log hX_pos hreal
        rw [Real.log_pow] at hlog
        push_cast at hlog
        linarith
      have hsqrt_ge : Real.sqrt (Real.log (X : ℝ)) / 2 ≤
          Real.sqrt (Real.log ((X / s ^ 2 : ℕ) : ℝ)) := by
        have h1 : Real.log (X : ℝ) / 4 ≤ Real.log ((X / s ^ 2 : ℕ) : ℝ) := by linarith
        calc Real.sqrt (Real.log (X : ℝ)) / 2
            = Real.sqrt (Real.log (X : ℝ)) / Real.sqrt 4 := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          _ = Real.sqrt (Real.log (X : ℝ) / 4) := (Real.sqrt_div hlogX_pos.le 4).symm
          _ ≤ Real.sqrt (Real.log ((X / s ^ 2 : ℕ) : ℝ)) := Real.sqrt_le_sqrt h1
      have hdiv_le : ((X / s ^ 2 : ℕ) : ℝ) ≤ (X : ℝ) / ((s : ℝ) ^ 2) := by
        have := Nat.cast_div_le (m := X) (n := s ^ 2) (α := ℝ)
        simpa [Nat.cast_pow] using this
      have hpos_sqrt : (0 : ℝ) < Real.sqrt (Real.log (X : ℝ)) / 2 :=
        div_pos (Real.sqrt_pos.mpr hlogX_pos) (by norm_num)
      calc (((Finset.Icc 1 (X / s ^ 2)).filter NoMod4Three).card : ℝ)
          ≤ 60 * ((X / s ^ 2 : ℕ) : ℝ) / Real.sqrt (Real.log ((X / s ^ 2 : ℕ) : ℝ)) := hM
        _ ≤ 60 * ((X : ℝ) / ((s : ℝ) ^ 2)) / (Real.sqrt (Real.log (X : ℝ)) / 2) := by
            refine div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left hdiv_le (by norm_num)) hpos_sqrt hsqrt_ge
        _ = 120 * (X : ℝ) / Real.sqrt (Real.log (X : ℝ)) * (1 / ((s : ℝ) ^ 2)) := by ring
    have hsum_inv2 : ∑ s ∈ Finset.Icc 1 S₀, (1 : ℝ) / ((s : ℝ) ^ 2) ≤ 2 := by
      have hunion : Finset.Icc 1 S₀ = insert 1 (Finset.Icc 2 S₀) := by
        ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hunion, Finset.sum_insert (by simp)]
      have htail := sum_inv_sq_tail_le (a := 1) (b := S₀) le_rfl
      norm_num at htail ⊢
      linarith
    calc ∑ s ∈ Finset.Icc 1 S₀, (((Finset.Icc 1 (X / s ^ 2)).filter NoMod4Three).card : ℝ)
        ≤ ∑ s ∈ Finset.Icc 1 S₀,
            120 * (X : ℝ) / Real.sqrt (Real.log (X : ℝ)) * (1 / ((s : ℝ) ^ 2)) :=
          Finset.sum_le_sum hterm
      _ = 120 * (X : ℝ) / Real.sqrt (Real.log (X : ℝ)) *
            ∑ s ∈ Finset.Icc 1 S₀, (1 : ℝ) / ((s : ℝ) ^ 2) := (Finset.mul_sum ..).symm
      _ ≤ 120 * (X : ℝ) / Real.sqrt (Real.log (X : ℝ)) * 2 :=
          mul_le_mul_of_nonneg_left hsum_inv2 (by positivity)
      _ = 240 * (X : ℝ) / Real.sqrt (Real.log (X : ℝ)) := by ring
  -- Part 2 (`S₀ + 1 ≤ s ≤ X`): bound each card by `X / s^2`, sum `≤ X / S₀ ≤ 20 * X / √(log X)`.
  have hpart2 : ∑ s ∈ Finset.Icc (S₀ + 1) X,
      (((Finset.Icc 1 (X / s ^ 2)).filter NoMod4Three).card : ℝ) ≤
      20 * (X : ℝ) / Real.sqrt (Real.log (X : ℝ)) := by
    have hterm : ∀ s ∈ Finset.Icc (S₀ + 1) X,
        (((Finset.Icc 1 (X / s ^ 2)).filter NoMod4Three).card : ℝ) ≤
          (X : ℝ) * (1 / ((s : ℝ) ^ 2)) := by
      intro s _
      have hcard : ((Finset.Icc 1 (X / s ^ 2)).filter NoMod4Three).card ≤ X / s ^ 2 := by
        calc ((Finset.Icc 1 (X / s ^ 2)).filter NoMod4Three).card
            ≤ (Finset.Icc 1 (X / s ^ 2)).card := Finset.card_filter_le _ _
          _ = X / s ^ 2 := by simp only [Nat.card_Icc, Nat.add_sub_cancel]
      have hcast : (((Finset.Icc 1 (X / s ^ 2)).filter NoMod4Three).card : ℝ) ≤
          ((X / s ^ 2 : ℕ) : ℝ) := by exact_mod_cast hcard
      have hdiv : ((X / s ^ 2 : ℕ) : ℝ) ≤ (X : ℝ) / ((s : ℝ) ^ 2) := by
        have := Nat.cast_div_le (m := X) (n := s ^ 2) (α := ℝ)
        simpa [Nat.cast_pow] using this
      linarith [show (X : ℝ) / ((s : ℝ) ^ 2) = (X : ℝ) * (1 / ((s : ℝ) ^ 2)) by ring]
    -- Show `√(log X) ≤ 20 * S₀` (in fact `log X ≤ 400 * S₀^2`, since `X ≤ (S₀ + 1)^4` and `log t ≤ t`!).
    have hlog_le_S0 : Real.sqrt (Real.log (X : ℝ)) ≤ 20 * (S₀ : ℝ) := by
      have hX_le_pow4 : (X : ℝ) ≤ ((S₀ + 1 : ℕ) : ℝ) ^ 4 := by
        have h1 : Nat.sqrt X < (S₀ + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt (Nat.sqrt X)
        have h2 : X < (Nat.sqrt X + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt X
        have h3 : Nat.sqrt X + 1 ≤ (S₀ + 1) ^ 2 := h1
        have h4 : X ≤ ((S₀ + 1) ^ 2) ^ 2 := by
          have : (Nat.sqrt X + 1) ^ 2 ≤ ((S₀ + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left h3 2
          omega
        have h5 : X ≤ (S₀ + 1) ^ 4 := by
          calc X ≤ ((S₀ + 1) ^ 2) ^ 2 := h4
            _ = (S₀ + 1) ^ 4 := by ring
        exact_mod_cast h5
      have hlog_bound : Real.log (X : ℝ) ≤ 4 * ((S₀ + 1 : ℕ) : ℝ) := by
        have h1 := Real.log_le_log hX_pos hX_le_pow4
        rw [Real.log_pow] at h1
        have h2 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((S₀ + 1 : ℕ) : ℝ))
        push_cast at h1 h2 ⊢
        linarith
      have hS0_real : (2 : ℝ) ≤ (S₀ : ℝ) := by exact_mod_cast hS0_ge2
      have hsq : Real.log (X : ℝ) ≤ (20 * (S₀ : ℝ)) ^ 2 := by
        have hcast : ((S₀ + 1 : ℕ) : ℝ) = (S₀ : ℝ) + 1 := by push_cast; rfl
        rw [hcast] at hlog_bound
        nlinarith
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 20 * (S₀ : ℝ))]
      exact Real.sqrt_le_sqrt hsq
    have hS0_pos : (0 : ℝ) < (S₀ : ℝ) := by positivity
    have hinv_le : 1 / (S₀ : ℝ) ≤ 20 / Real.sqrt (Real.log (X : ℝ)) := by
      rw [div_le_div_iff₀ hS0_pos (Real.sqrt_pos.mpr hlogX_pos)]
      linarith
    calc ∑ s ∈ Finset.Icc (S₀ + 1) X, (((Finset.Icc 1 (X / s ^ 2)).filter NoMod4Three).card : ℝ)
        ≤ ∑ s ∈ Finset.Icc (S₀ + 1) X, (X : ℝ) * (1 / ((s : ℝ) ^ 2)) := Finset.sum_le_sum hterm
      _ = (X : ℝ) * ∑ s ∈ Finset.Icc (S₀ + 1) X, (1 : ℝ) / ((s : ℝ) ^ 2) := (Finset.mul_sum ..).symm
      _ ≤ (X : ℝ) * (1 / (S₀ : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_sq_tail_le (by omega)) hX_pos.le
      _ ≤ (X : ℝ) * (20 / Real.sqrt (Real.log (X : ℝ))) :=
          mul_le_mul_of_nonneg_left hinv_le hX_pos.le
      _ = 20 * (X : ℝ) / Real.sqrt (Real.log (X : ℝ)) := by ring
  have hsum260 : 240 * (X : ℝ) / Real.sqrt (Real.log (X : ℝ)) +
      20 * (X : ℝ) / Real.sqrt (Real.log (X : ℝ)) =
      260 * (X : ℝ) / Real.sqrt (Real.log (X : ℝ)) := by ring
  linarith

end TwoSquaresBound

section PlanarGrid

open scoped Classical

/-- Embedding of the 2D integer grid `(Fin m)^2` into `EuclideanSpace ℝ (Fin 2)`. -/
private def gridPt2 {m : ℕ} (v : Fin 2 → Fin m) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm (fun i => (v i : ℝ))

private lemma gridPt2_injective {m : ℕ} : Function.Injective (@gridPt2 m) := by
  intro u v huv
  have h1 := congrArg (WithLp.equiv 2 (Fin 2 → ℝ)) huv
  simp only [gridPt2, Equiv.apply_symm_apply] at h1
  ext i
  have hi : ((u i : ℕ) : ℝ) = ((v i : ℕ) : ℝ) := congrFun h1 i
  exact Nat.cast_injective hi

private def gridSqDist2 {m : ℕ} (u v : Fin 2 → Fin m) : ℕ :=
  ((u 0 : ℕ) - (v 0 : ℕ) + ((v 0 : ℕ) - (u 0 : ℕ))) ^ 2 +
  ((u 1 : ℕ) - (v 1 : ℕ) + ((v 1 : ℕ) - (u 1 : ℕ))) ^ 2

private lemma sq_nat_abs_diff2 (a b : ℕ) :
    (((a - b + (b - a)) ^ 2 : ℕ) : ℝ) = ((a : ℝ) - (b : ℝ)) ^ 2 := by
  rcases le_total a b with h | h
  · have h1 : a - b = 0 := Nat.sub_eq_zero_of_le h
    rw [h1, zero_add]; push_cast [Nat.cast_sub h]; ring
  · have h1 : b - a = 0 := Nat.sub_eq_zero_of_le h
    rw [h1, add_zero]; push_cast [Nat.cast_sub h]; ring

private lemma dist_gridPt2_sq {m : ℕ} (u v : Fin 2 → Fin m) :
    dist (gridPt2 u) (gridPt2 v) ^ 2 = (gridSqDist2 u v : ℝ) := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp only [gridSqDist2, gridPt2, Nat.cast_add]
  change ‖(u 0 : ℝ) - (v 0 : ℝ)‖ ^ 2 + ‖(u 1 : ℝ) - (v 1 : ℝ)‖ ^ 2 = _
  rw [Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs, sq_nat_abs_diff2, sq_nat_abs_diff2]

private lemma gridSqDist2_le {m : ℕ} (u v : Fin 2 → Fin m) :
    gridSqDist2 u v ≤ 2 * m ^ 2 := by
  unfold gridSqDist2
  have h0 : (u 0 : ℕ) - (v 0 : ℕ) + ((v 0 : ℕ) - (u 0 : ℕ)) ≤ m := by
    have := (u 0).isLt; have := (v 0).isLt; omega
  have h1 : (u 1 : ℕ) - (v 1 : ℕ) + ((v 1 : ℕ) - (u 1 : ℕ)) ≤ m := by
    have := (u 1).isLt; have := (v 1).isLt; omega
  have hp0 := Nat.pow_le_pow_left h0 2
  have hp1 := Nat.pow_le_pow_left h1 2
  omega

private lemma gridSqDist2_pos_of_ne {m : ℕ} {u v : Fin 2 → Fin m} (h : u ≠ v) :
    0 < gridSqDist2 u v := by
  have hdist : 0 < dist (gridPt2 u) (gridPt2 v) :=
    dist_pos.mpr fun heq => h (gridPt2_injective heq)
  have hsq : (0 : ℝ) < (gridSqDist2 u v : ℝ) := by
    rw [← dist_gridPt2_sq]; positivity
  exact_mod_cast hsq

/-- Any distinct-distance subset `S` of the `m × m` integer grid satisfies
`|S| * (|S| - 1) ≤ 2 * #{k ∈ [1, 2 m^2] | k = a^2 + b^2}`. -/
private lemma card_distinct_subset_grid2 {m : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hsub : ∀ x ∈ S, ∃ u : Fin 2 → Fin m, gridPt2 u = x)
    (hdist : HasDistinctDistances S) :
    S.card * (S.card - 1) ≤
      2 * ((Finset.Icc 1 (2 * m ^ 2)).filter fun k => ∃ a b : ℕ, k = a ^ 2 + b ^ 2).card := by
  classical
  set B := (Finset.Icc 1 (2 * m ^ 2)).filter fun k => ∃ a b : ℕ, k = a ^ 2 + b ^ 2
  let sqD : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℕ := fun p =>
    if hx : p.1 ∈ S then
      if hy : p.2 ∈ S then
        gridSqDist2 (Classical.choose (hsub p.1 hx)) (Classical.choose (hsub p.2 hy))
      else 0
    else 0
  have hsqD_eq : ∀ p ∈ S.offDiag, (sqD p : ℝ) = dist p.1 p.2 ^ 2 := by
    intro p hp
    have hx : p.1 ∈ S := (Finset.mem_offDiag.mp hp).1
    have hy : p.2 ∈ S := (Finset.mem_offDiag.mp hp).2.1
    simp only [sqD, hx, hy, ↓reduceDIte]
    rw [← dist_gridPt2_sq, Classical.choose_spec (hsub p.1 hx),
      Classical.choose_spec (hsub p.2 hy)]
  have hmaps : ∀ p ∈ S.offDiag, sqD p ∈ B := by
    intro p hp
    have hx : p.1 ∈ S := (Finset.mem_offDiag.mp hp).1
    have hy : p.2 ∈ S := (Finset.mem_offDiag.mp hp).2.1
    have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
    simp only [B, sqD, hx, hy, ↓reduceDIte, Finset.mem_filter, Finset.mem_Icc]
    have hu_ne : Classical.choose (hsub p.1 hx) ≠ Classical.choose (hsub p.2 hy) := by
      intro heq
      apply hne
      rw [← Classical.choose_spec (hsub p.1 hx), ← Classical.choose_spec (hsub p.2 hy), heq]
    exact ⟨⟨gridSqDist2_pos_of_ne hu_ne, gridSqDist2_le _ _⟩, ⟨_, _, rfl⟩⟩
  have hfiber : ∀ k ∈ B, (S.offDiag.filter fun p => sqD p = k).card ≤ 2 := by
    intro k _
    set Fk := S.offDiag.filter fun p => sqD p = k
    rcases Fk.eq_empty_or_nonempty with hEmpty | ⟨p₀, hp₀⟩
    · simp [hEmpty]
    · have hsub2 : Fk ⊆ {p₀, (p₀.2, p₀.1)} := by
        intro p hp
        have hp_off : p ∈ S.offDiag := (Finset.mem_filter.mp hp).1
        have hp0_off : p₀ ∈ S.offDiag := (Finset.mem_filter.mp hp₀).1
        have hsq_eq : dist p.1 p.2 ^ 2 = dist p₀.1 p₀.2 ^ 2 := by
          rw [← hsqD_eq p hp_off, ← hsqD_eq p₀ hp0_off,
            (Finset.mem_filter.mp hp).2, (Finset.mem_filter.mp hp₀).2]
        have hd_eq : dist p.1 p.2 = dist p₀.1 p₀.2 := by
          nlinarith [dist_nonneg (x := p.1) (y := p.2), dist_nonneg (x := p₀.1) (y := p₀.2)]
        have hp_mem := Finset.mem_offDiag.mp hp_off
        have hp0_mem := Finset.mem_offDiag.mp hp0_off
        have hor := hdist p.1 (Finset.mem_coe.mpr hp_mem.1) p.2 (Finset.mem_coe.mpr hp_mem.2.1)
          p₀.1 (Finset.mem_coe.mpr hp0_mem.1) p₀.2 (Finset.mem_coe.mpr hp0_mem.2.1)
          hp_mem.2.2 hp0_mem.2.2 hd_eq
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (Prod.ext h1 h2)
        · exact Or.inr (Prod.ext h1 h2)
      exact (Finset.card_le_card hsub2).trans Finset.card_le_two
  calc S.card * (S.card - 1)
      = S.offDiag.card := by
        rw [Finset.offDiag_card]
        rcases Nat.eq_zero_or_pos S.card with h0 | hpos
        · simp [h0]
        · rw [Nat.mul_sub_one]
    _ = ∑ k ∈ B, (S.offDiag.filter fun p => sqD p = k).card :=
        Finset.card_eq_sum_card_fiberwise hmaps
    _ ≤ ∑ _k ∈ B, 2 := Finset.sum_le_sum hfiber
    _ = 2 * B.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

end PlanarGrid

/--
The planar grid construction gives `F_2(n) ≪ n^(1/2) / (log n)^(1/4)`.
-/
theorem erdos_1208.upper_bound_plane :
    (fun n => (F 2 n : ℝ)) =O[atTop]
      fun n => (n : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (n : ℝ)) ^ ((1 : ℝ) / 4) := by
  classical
  refine Asymptotics.IsBigO.of_bound 100 ?_
  filter_upwards [Filter.eventually_ge_atTop 16] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogn_pos : (0 : ℝ) < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  set m : ℕ := Nat.ceil (Real.sqrt (n : ℝ))
  have hm_ge : Real.sqrt (n : ℝ) ≤ (m : ℝ) := Nat.le_ceil _
  have hm_le : (m : ℝ) ≤ Real.sqrt (n : ℝ) + 1 := by
    have := Nat.ceil_lt_add_one (Real.sqrt_nonneg (n : ℝ))
    linarith
  have hm_sq_ge : n ≤ m ^ 2 := by
    have h1 : (n : ℝ) ≤ ((m ^ 2 : ℕ) : ℝ) := by
      rw [Nat.cast_pow, ← Real.sq_sqrt hn_pos.le]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hm_ge 2
    exact_mod_cast h1
  have hm_ge4 : 4 ≤ m := by
    have h4 : (4 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
      exact Real.sqrt_le_sqrt (by exact_mod_cast (show 16 ≤ n by omega))
    have : (4 : ℝ) ≤ (m : ℝ) := h4.trans hm_ge
    exact_mod_cast this
  have h2m2_ge16 : 16 ≤ 2 * m ^ 2 := by nlinarith
  -- Build the `m × m` grid in `ℝ²` and extract an `n`-point subset `P`.
  let G : Finset (EuclideanSpace ℝ (Fin 2)) :=
    (Finset.univ : Finset (Fin 2 → Fin m)).image gridPt2
  have hG_card : G.card = m ^ 2 := by
    rw [Finset.card_image_of_injective _ gridPt2_injective, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  obtain ⟨P, hPG, hPcard⟩ := Finset.exists_subset_card_eq (hG_card ▸ hm_sq_ge)
  have hF_le : F 2 n ≤ maxDistinctDistanceSubset P :=
    Nat.sInf_le ⟨P, hPcard, rfl⟩
  -- Target bound `R := 100 * n^(1/2) / (log n)^(1/4)`.
  set R : ℝ := (n : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (n : ℝ)) ^ ((1 : ℝ) / 4)
  have hR_pos : 0 < R := by positivity
  -- Show `(maxDistinctDistanceSubset P : ℝ) ≤ 100 * R`!
  have hmax_le : (maxDistinctDistanceSubset P : ℝ) ≤ 100 * R := by
    -- Every distinct-distance `S ⊆ P` satisfies `(S.card : ℝ) ≤ 100 * R`.
    have hall : ∀ S ⊆ P, HasDistinctDistances S → (S.card : ℝ) ≤ 100 * R := by
      intro S hSP hSdist
      have hSgrid : ∀ x ∈ S, ∃ u : Fin 2 → Fin m, gridPt2 u = x := by
        intro x hx
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (hPG (hSP hx))
        exact ⟨u, rfl⟩
      have hquad_nat := card_distinct_subset_grid2 hSgrid hSdist
      have hB := card_two_squares_le h2m2_ge16
      have hquad : ((S.card : ℝ)) * ((S.card : ℝ) - 1) ≤
          520 * ((2 * m ^ 2 : ℕ) : ℝ) / Real.sqrt (Real.log ((2 * m ^ 2 : ℕ) : ℝ)) := by
        rcases Nat.eq_zero_or_pos S.card with h0 | hpos
        · simp [h0]; positivity
        · have h1 : ((S.card * (S.card - 1) : ℕ) : ℝ) ≤
              2 * (((Finset.Icc 1 (2 * m ^ 2)).filter fun k => ∃ a b : ℕ, k = a ^ 2 + b ^ 2).card : ℝ) := by
            exact_mod_cast hquad_nat
          rw [Nat.cast_mul, Nat.cast_sub hpos, Nat.cast_one] at h1
          linarith [show 2 * (260 * ((2 * m ^ 2 : ℕ) : ℝ) / Real.sqrt (Real.log ((2 * m ^ 2 : ℕ) : ℝ))) =
            520 * ((2 * m ^ 2 : ℕ) : ℝ) / Real.sqrt (Real.log ((2 * m ^ 2 : ℕ) : ℝ)) by ring]
      -- Compare `2 * m^2` with `n`: `n ≤ 2 * m^2` and `2 * m^2 ≤ 8 * n` (since `m ≤ √n + 1 ≤ 2 * √n`).
      have hm_le2 : (m : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
        have h1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (show 1 ≤ n by omega))
        linarith
      have h2m2_le : ((2 * m ^ 2 : ℕ) : ℝ) ≤ 8 * (n : ℝ) := by
        push_cast
        have hsq : (m : ℝ) ^ 2 ≤ 4 * (n : ℝ) := by
          calc (m : ℝ) ^ 2 ≤ (2 * Real.sqrt (n : ℝ)) ^ 2 :=
                pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le2 2
            _ = 4 * Real.sqrt (n : ℝ) ^ 2 := by ring
            _ = 4 * (n : ℝ) := by rw [Real.sq_sqrt hn_pos.le]
        linarith
      have hlog_ge : Real.log (n : ℝ) ≤ Real.log ((2 * m ^ 2 : ℕ) : ℝ) := by
        refine Real.log_le_log hn_pos ?_
        exact_mod_cast (show n ≤ 2 * m ^ 2 by omega)
      have hquad2 : (S.card : ℝ) * ((S.card : ℝ) - 1) ≤
          4160 * (n : ℝ) / Real.sqrt (Real.log (n : ℝ)) := by
        have hsqrt_le := Real.sqrt_le_sqrt hlog_ge
        calc (S.card : ℝ) * ((S.card : ℝ) - 1)
            ≤ 520 * ((2 * m ^ 2 : ℕ) : ℝ) / Real.sqrt (Real.log ((2 * m ^ 2 : ℕ) : ℝ)) := hquad
          _ ≤ 520 * (8 * (n : ℝ)) / Real.sqrt (Real.log (n : ℝ)) :=
              div_le_div₀ (by positivity) (by linarith) (Real.sqrt_pos.mpr hlogn_pos) hsqrt_le
          _ = 4160 * (n : ℝ) / Real.sqrt (Real.log (n : ℝ)) := by ring
      -- Note `R^2 = n / √(log n)`!
      have hR_sq : R ^ 2 = (n : ℝ) / Real.sqrt (Real.log (n : ℝ)) := by
        dsimp only [R]
        rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le,
          ← Real.rpow_natCast, ← Real.rpow_mul hlogn_pos.le]
        norm_num
        rw [Real.sqrt_eq_rpow]
      -- Also `1 ≤ R` (since `n ≥ 16 ⇒ (log n)^(1/4) ≤ log n ≤ √n`? Check `log n ≤ n^(1/2)`!).
      have hR_ge1 : (1 : ℝ) ≤ R := by
        have hlog_le_n : Real.log (n : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) := by
          have h1 := Real.log_le_sub_one_of_pos hn_pos
          have h2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
            have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
            nlinarith
          rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
          linarith
        have hrpow : (Real.log (n : ℝ)) ^ ((1 : ℝ) / 4) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
          calc (Real.log (n : ℝ)) ^ ((1 : ℝ) / 4)
              ≤ ((n : ℝ) ^ (2 : ℝ)) ^ ((1 : ℝ) / 4) :=
                Real.rpow_le_rpow hlogn_pos.le hlog_le_n (by norm_num)
            _ = (n : ℝ) ^ ((2 : ℝ) * ((1 : ℝ) / 4)) := (Real.rpow_mul hn_pos.le _ _).symm
            _ = (n : ℝ) ^ ((1 : ℝ) / 2) := by norm_num
        dsimp only [R]
        exact (one_le_div (by positivity)).mpr hrpow
      -- Now if `(S.card : ℝ) > 100 * R`, then `S.card * (S.card - 1) > 100 R * 99 R = 9900 R^2 > 4160 R^2`!
      by_contra hgt
      push Not at hgt
      have h1 : 99 * R < (S.card : ℝ) - 1 := by linarith
      have h2 : 9900 * R ^ 2 < (S.card : ℝ) * ((S.card : ℝ) - 1) := by nlinarith
      rw [hR_sq] at h2
      have h9900 : 9900 * ((n : ℝ) / Real.sqrt (Real.log (n : ℝ))) =
          9900 * (n : ℝ) / Real.sqrt (Real.log (n : ℝ)) := by ring
      have hpos_div : (0 : ℝ) < (n : ℝ) / Real.sqrt (Real.log (n : ℝ)) := by positivity
      have hcmp : 4160 * (n : ℝ) / Real.sqrt (Real.log (n : ℝ)) <
          9900 * (n : ℝ) / Real.sqrt (Real.log (n : ℝ)) := by
        have : 4160 * ((n : ℝ) / Real.sqrt (Real.log (n : ℝ))) <
            9900 * ((n : ℝ) / Real.sqrt (Real.log (n : ℝ))) := by linarith
        linarith [show 4160 * (n : ℝ) / Real.sqrt (Real.log (n : ℝ)) =
          4160 * ((n : ℝ) / Real.sqrt (Real.log (n : ℝ))) by ring]
      linarith
    -- Convert `maxDistinctDistanceSubset P = sSup ...` to `≤ 100 * R` via `Nat.floor (100 * R)`.
    have hnat_le : maxDistinctDistanceSubset P ≤ Nat.floor (100 * R) := by
      apply csSup_le
      · refine ⟨0, ∅, Finset.empty_subset _, ?_, rfl⟩
        intro x hx; simp at hx
      · rintro k ⟨S, hSP, hSdist, rfl⟩
        exact Nat.le_floor (hall S hSP hSdist)
    calc (maxDistinctDistanceSubset P : ℝ)
        ≤ (Nat.floor (100 * R) : ℝ) := by exact_mod_cast hnat_le
      _ ≤ 100 * R := Nat.floor_le (by positivity)
  have hF_real : (F 2 n : ℝ) ≤ 100 * R :=
    le_trans (by exact_mod_cast hF_le) hmax_le
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
    Real.norm_eq_abs, abs_of_nonneg hR_pos.le]
  exact hF_real


section GeneralGridUpperBound

/-- Embedding of the integer grid `(Fin m)^d` into `EuclideanSpace ℝ (Fin d)`. -/
private def gridPt {d m : ℕ} (v : Fin d → Fin m) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm (fun i => (v i : ℝ))

private lemma gridPt_injective {d m : ℕ} : Function.Injective (@gridPt d m) := by
  intro u v huv
  have h1 := congrArg (WithLp.equiv 2 (Fin d → ℝ)) huv
  simp only [gridPt, Equiv.apply_symm_apply] at h1
  ext i
  have hi : ((u i : ℕ) : ℝ) = ((v i : ℕ) : ℝ) := congrFun h1 i
  exact Nat.cast_injective hi

/-- Integer squared Euclidean distance between two grid points. -/
private def gridSqDist {d m : ℕ} (u v : Fin d → Fin m) : ℕ :=
  ∑ i : Fin d, ((u i : ℕ) - (v i : ℕ) + ((v i : ℕ) - (u i : ℕ))) ^ 2

private lemma sq_nat_abs_diff (a b : ℕ) :
    (((a - b + (b - a)) ^ 2 : ℕ) : ℝ) = ((a : ℝ) - (b : ℝ)) ^ 2 := by
  rcases le_total a b with h | h
  · have h1 : a - b = 0 := Nat.sub_eq_zero_of_le h
    rw [h1, zero_add]
    push_cast [Nat.cast_sub h]
    ring
  · have h1 : b - a = 0 := Nat.sub_eq_zero_of_le h
    rw [h1, add_zero]
    push_cast [Nat.cast_sub h]
    ring

private lemma dist_gridPt_sq {d m : ℕ} (u v : Fin d → Fin m) :
    dist (gridPt u) (gridPt v) ^ 2 = (gridSqDist u v : ℝ) := by
  rw [EuclideanSpace.dist_sq_eq]
  simp only [gridSqDist, gridPt, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ‖(u i : ℝ) - (v i : ℝ)‖ ^ 2 = _
  rw [Real.norm_eq_abs, sq_abs, sq_nat_abs_diff]

private lemma gridSqDist_le {d m : ℕ} (u v : Fin d → Fin m) :
    gridSqDist u v ≤ d * m ^ 2 := by
  unfold gridSqDist
  calc ∑ i : Fin d, ((u i : ℕ) - (v i : ℕ) + ((v i : ℕ) - (u i : ℕ))) ^ 2
      ≤ ∑ _i : Fin d, m ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hu : (u i : ℕ) < m := (u i).isLt
        have hv : (v i : ℕ) < m := (v i).isLt
        have hdiff : (u i : ℕ) - (v i : ℕ) + ((v i : ℕ) - (u i : ℕ)) ≤ m := by omega
        exact Nat.pow_le_pow_left hdiff 2
    _ = d * m ^ 2 := by simp

private lemma gridSqDist_pos_of_ne {d m : ℕ} {u v : Fin d → Fin m} (h : u ≠ v) :
    0 < gridSqDist u v := by
  have hdist : 0 < dist (gridPt u) (gridPt v) :=
    dist_pos.mpr fun heq => h (gridPt_injective heq)
  have hsq : (0 : ℝ) < (gridSqDist u v : ℝ) := by
    rw [← dist_gridPt_sq]
    positivity
  exact_mod_cast hsq

/-- Any distinct-distance subset of the `m`-grid in `ℝ^d` satisfies `|S|*(|S|-1) ≤ 2 * d * m^2`. -/
private lemma card_distinct_subset_grid {d m : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin d))}
    (hsub : ∀ x ∈ S, ∃ u : Fin d → Fin m, gridPt u = x)
    (hdist : HasDistinctDistances S) :
    S.card * (S.card - 1) ≤ 2 * (d * m ^ 2) := by
  classical
  -- Map each ordered pair `(x, y) ∈ S.offDiag` to its integer squared distance `k ∈ Icc 1 (d * m^2)`.
  let sqD : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℕ := fun p =>
    if hx : p.1 ∈ S then
      if hy : p.2 ∈ S then
        gridSqDist (Classical.choose (hsub p.1 hx)) (Classical.choose (hsub p.2 hy))
      else 0
    else 0
  have hsqD_eq : ∀ p ∈ S.offDiag, (sqD p : ℝ) = dist p.1 p.2 ^ 2 := by
    intro p hp
    have hx : p.1 ∈ S := (Finset.mem_offDiag.mp hp).1
    have hy : p.2 ∈ S := (Finset.mem_offDiag.mp hp).2.1
    simp only [sqD, hx, hy, ↓reduceDIte]
    rw [← dist_gridPt_sq, Classical.choose_spec (hsub p.1 hx),
      Classical.choose_spec (hsub p.2 hy)]
  have hmaps : ∀ p ∈ S.offDiag, sqD p ∈ Finset.Icc 1 (d * m ^ 2) := by
    intro p hp
    have hx : p.1 ∈ S := (Finset.mem_offDiag.mp hp).1
    have hy : p.2 ∈ S := (Finset.mem_offDiag.mp hp).2.1
    have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
    simp only [sqD, hx, hy, ↓reduceDIte, Finset.mem_Icc]
    have hu_ne : Classical.choose (hsub p.1 hx) ≠ Classical.choose (hsub p.2 hy) := by
      intro heq
      apply hne
      rw [← Classical.choose_spec (hsub p.1 hx), ← Classical.choose_spec (hsub p.2 hy), heq]
    exact ⟨gridSqDist_pos_of_ne hu_ne, gridSqDist_le _ _⟩
  have hfiber : ∀ k ∈ Finset.Icc 1 (d * m ^ 2),
      (S.offDiag.filter fun p => sqD p = k).card ≤ 2 := by
    intro k _
    set Fk := S.offDiag.filter fun p => sqD p = k
    rcases Fk.eq_empty_or_nonempty with hEmpty | ⟨p₀, hp₀⟩
    · simp [hEmpty]
    · have hsub2 : Fk ⊆ {p₀, (p₀.2, p₀.1)} := by
        intro p hp
        have hp_off : p ∈ S.offDiag := (Finset.mem_filter.mp hp).1
        have hp0_off : p₀ ∈ S.offDiag := (Finset.mem_filter.mp hp₀).1
        have hsq_eq : dist p.1 p.2 ^ 2 = dist p₀.1 p₀.2 ^ 2 := by
          rw [← hsqD_eq p hp_off, ← hsqD_eq p₀ hp0_off,
            (Finset.mem_filter.mp hp).2, (Finset.mem_filter.mp hp₀).2]
        have hd_eq : dist p.1 p.2 = dist p₀.1 p₀.2 := by
          nlinarith [dist_nonneg (x := p.1) (y := p.2), dist_nonneg (x := p₀.1) (y := p₀.2)]
        have hp_mem := Finset.mem_offDiag.mp hp_off
        have hp0_mem := Finset.mem_offDiag.mp hp0_off
        have hor := hdist p.1 (Finset.mem_coe.mpr hp_mem.1) p.2 (Finset.mem_coe.mpr hp_mem.2.1)
          p₀.1 (Finset.mem_coe.mpr hp0_mem.1) p₀.2 (Finset.mem_coe.mpr hp0_mem.2.1)
          hp_mem.2.2 hp0_mem.2.2 hd_eq
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (Prod.ext h1 h2)
        · exact Or.inr (Prod.ext h1 h2)
      exact (Finset.card_le_card hsub2).trans Finset.card_le_two
  calc S.card * (S.card - 1)
      = S.offDiag.card := by
        rw [Finset.offDiag_card]
        rcases Nat.eq_zero_or_pos S.card with h0 | hpos
        · simp [h0]
        · rw [Nat.mul_sub_one]
    _ = ∑ k ∈ Finset.Icc 1 (d * m ^ 2), (S.offDiag.filter fun p => sqD p = k).card :=
        Finset.card_eq_sum_card_fiberwise hmaps
    _ ≤ ∑ _k ∈ Finset.Icc 1 (d * m ^ 2), 2 := Finset.sum_le_sum hfiber
    _ = 2 * (d * m ^ 2) := by
        rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]
        omega

/--
The integer grid gives `F_d(n) ≪ n^(1/d)` for `d ≥ 2`.
-/
theorem erdos_1208.upper_bound (d : ℕ) (hd : 2 ≤ d) :
    (fun n => (F d n : ℝ)) =O[atTop] fun n => (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := by
  classical
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  -- Constant `C = 2 * (√(2 * d) + 2) + 1` works for all `n ≥ 1`.
  refine Asymptotics.IsBigO.of_bound (4 * (d : ℝ) + 4) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  set r : ℝ := (n : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  have hr_ge1 : (1 : ℝ) ≤ r := Real.one_le_rpow (by exact_mod_cast hn) (by positivity)
  set m : ℕ := Nat.ceil r
  have hm_ge : r ≤ (m : ℝ) := Nat.le_ceil r
  have hm_le : (m : ℝ) ≤ r + 1 := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ r)
    linarith
  have hm_pow_ge : n ≤ m ^ d := by
    have hr_pow : r ^ d = (n : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, one_div_mul_cancel hd_pos.ne',
        Real.rpow_one]
    have hle : (n : ℝ) ≤ ((m ^ d : ℕ) : ℝ) := by
      rw [Nat.cast_pow, ← hr_pow]
      exact pow_le_pow_left₀ (by linarith) hm_ge d
    exact_mod_cast hle
  -- Build the full grid `G` of size `m^d` in `ℝ^d`, then take an `n`-element subset `P`.
  let G : Finset (EuclideanSpace ℝ (Fin d)) :=
    (Finset.univ : Finset (Fin d → Fin m)).image gridPt
  have hG_card : G.card = m ^ d := by
    rw [Finset.card_image_of_injective _ gridPt_injective, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  obtain ⟨P, hPG, hPcard⟩ := Finset.exists_subset_card_eq (hG_card ▸ hm_pow_ge)
  have hF_le : F d n ≤ maxDistinctDistanceSubset P :=
    Nat.sInf_le ⟨P, hPcard, rfl⟩
  have hmax_le : maxDistinctDistanceSubset P ≤ 2 * d * m + 1 := by
    apply csSup_le
    · refine ⟨0, ∅, Finset.empty_subset _, ?_, rfl⟩
      intro x hx; simp at hx
    · rintro k ⟨S, hSP, hSdist, rfl⟩
      have hSgrid : ∀ x ∈ S, ∃ u : Fin d → Fin m, gridPt u = x := by
        intro x hx
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (hPG (hSP hx))
        exact ⟨u, rfl⟩
      have hquad := card_distinct_subset_grid hSgrid hSdist
      by_contra hgt
      push Not at hgt
      have h1 : 2 * d * m + 2 ≤ S.card := hgt
      have h2 : 2 * d * m + 1 ≤ S.card - 1 := by omega
      have h3 : (2 * d * m + 2) * (2 * d * m + 1) ≤ S.card * (S.card - 1) :=
        Nat.mul_le_mul h1 h2
      have h4 : 2 * (d * m ^ 2) < (2 * d * m + 2) * (2 * d * m + 1) := by
        have hdd : d ≤ d * d := Nat.le_mul_self d
        have hdm : d * m ^ 2 ≤ d * d * m ^ 2 := Nat.mul_le_mul_right (m ^ 2) hdd
        have hexp : (2 * d * m + 2) * (2 * d * m + 1) = 4 * (d * d * m ^ 2) + 6 * d * m + 2 := by
          ring
        omega
      omega
  have hF_real : (F d n : ℝ) ≤ (2 * d * m + 1 : ℕ) := by
    exact_mod_cast hF_le.trans hmax_le
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
    Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ r)]
  have hbound : ((2 * d * m + 1 : ℕ) : ℝ) ≤ (4 * (d : ℝ) + 4) * r := by
    push_cast
    nlinarith
  exact hF_real.trans hbound


end GeneralGridUpperBound


end Erdos1208
