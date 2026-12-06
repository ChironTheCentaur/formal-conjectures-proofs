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

set_option autoImplicit false

@[expose] public section

namespace Set

variable {α R : Type*} [One R] [Zero R] (A : Set α)

/-- A polymorphic indicator function `𝟙_A` which is `1` on `A` and `0` outside. -/
noncomputable def indicatorOne : α → R := indicator A (fun _ ↦ 1)

scoped notation "𝟙_" A:max => indicatorOne A

end Set

namespace AdditiveCombinatorics

open Finset Set

variable {R : Type*} [Semiring R]

/-- The sum convolution of two functions `f, g : ℕ → R`, also known as the Cauchy product.
`(f ∗ g) n = ∑_{a+b=n} f(a)g(b)`. -/
def sumConv (f g : ℕ → R) (n : ℕ) : R := ∑ p ∈ antidiagonal n, f p.1 * g p.2

infixl:70 " ∗ " => sumConv

/-- The number of sum representations is the sum convolution of `A`'s indicator
function with itself: $1_A\ast 1_A(n)$. -/
noncomputable def sumRep (A : Set ℕ) : ℕ → ℕ := (𝟙_A ∗ 𝟙_A)

end AdditiveCombinatorics

open AdditiveCombinatorics Asymptotics Filter

namespace Erdos829

/-- The set of perfect cubes in $\mathbb{N}$. -/
def cubes : Set ℕ := {n | ∃ k, k ^ 3 = n}

namespace CubeSums

/-! ### Section 1: The elliptic curve `E : y² = x³ - 48` over `ℚ` -/

/-- The short Weierstrass curve `y² = x³ - 48` over `ℚ`, birationally equivalent to `u³ + v³ = 9`. -/
def E : WeierstrassCurve.Affine ℚ :=
  ⟨0, 0, 0, 0, -48⟩

lemma E_equation_iff (x y : ℚ) : E.Equation x y ↔ y ^ 2 = x ^ 3 - 48 := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [E]
  constructor <;> intro h <;> linarith

lemma E_nonsingular_iff (x y : ℚ) : E.Nonsingular x y ↔ y ^ 2 = x ^ 3 - 48 := by
  rw [WeierstrassCurve.Affine.nonsingular_iff, E_equation_iff]
  simp only [E]
  constructor
  · exact And.left
  · intro h
    refine ⟨h, ?_⟩
    by_contra h'
    push Not at h'
    have hx : x = 0 := by
      have h1 : x ^ 2 = 0 := by linarith [h'.1]
      exact sq_eq_zero_iff.mp h1
    have hy : y = 0 := by linarith [h'.2]
    rw [hx, hy] at h
    norm_num at h

lemma E_negY (x y : ℚ) : E.negY x y = -y := by
  simp [E, WeierstrassCurve.Affine.negY]

lemma E_addX (x₁ x₂ ℓ : ℚ) : E.addX x₁ x₂ ℓ = ℓ ^ 2 - x₁ - x₂ := by
  simp [E, WeierstrassCurve.Affine.addX]

lemma E_addY (x₁ x₂ y₁ ℓ : ℚ) :
    E.addY x₁ x₂ y₁ ℓ = -(ℓ * (ℓ ^ 2 - x₁ - x₂ - x₁) + y₁) := by
  simp [E, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY]

lemma E_slope_ne {x₁ x₂ y₁ y₂ : ℚ} (hx : x₁ ≠ x₂) :
    E.slope x₁ x₂ y₁ y₂ = (y₁ - y₂) / (x₁ - x₂) :=
  WeierstrassCurve.Affine.slope_of_X_ne hx

lemma E_slope_eq {x y : ℚ} (hy : y ≠ 0) :
    E.slope x x y y = (3 * x ^ 2) / (2 * y) := by
  have hy' : y ≠ E.negY x y := by
    rw [E_negY]
    intro h
    apply hy
    linarith
  rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy', E_negY]
  simp only [E]
  ring

lemma E_neg_some {x y : ℚ} (h : E.Nonsingular x y) :
    -WeierstrassCurve.Affine.Point.some x y h =
      WeierstrassCurve.Affine.Point.some x (-y)
        ((E_nonsingular_iff x (-y)).mpr (by have := (E_nonsingular_iff x y).mp h; linarith)) := by
  rw [WeierstrassCurve.Affine.Point.neg_some]
  congr 1
  exact E_negY x y

lemma E_add_coords {x₁ y₁ x₂ y₂ x₃ y₃ : ℚ}
    {h₁ : E.Nonsingular x₁ y₁} {h₂ : E.Nonsingular x₂ y₂} {h₃ : E.Nonsingular x₃ y₃}
    (hadd : WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
      WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ =
      WeierstrassCurve.Affine.Point.some x₃ y₃ h₃) :
    ¬ (x₁ = x₂ ∧ y₁ = -y₂) ∧
    x₃ = (E.slope x₁ x₂ y₁ y₂) ^ 2 - x₁ - x₂ ∧
    y₃ = -((E.slope x₁ x₂ y₁ y₂) * (x₃ - x₁) + y₁) := by
  have hxy : ¬ (x₁ = x₂ ∧ y₁ = E.negY x₂ y₂) := by
    intro hbad
    rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hbad.1 hbad.2] at hadd
    exact WeierstrassCurve.Affine.Point.some_ne_zero h₃ hadd.symm
  rw [WeierstrassCurve.Affine.Point.add_some hxy,
    WeierstrassCurve.Affine.Point.some.injEq] at hadd
  have hx3 : x₃ = (E.slope x₁ x₂ y₁ y₂) ^ 2 - x₁ - x₂ := by
    rw [← hadd.1, E_addX]
  have hy3 : y₃ = -((E.slope x₁ x₂ y₁ y₂) * (x₃ - x₁) + y₁) := by
    rw [← hadd.2, E_addY, hx3]
  rw [E_negY] at hxy
  exact ⟨hxy, hx3, hy3⟩

/-- `48` is not the cube of a rational number, so every affine rational point on `E` has `y ≠ 0`. -/
lemma cube_ne_48 (x : ℚ) : x ^ 3 ≠ 48 := by
  intro h
  have h1 : (x.num : ℚ) ^ 3 = 48 * (x.den : ℚ) ^ 3 := by
    have hden : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
    have hx : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
    rw [hx, div_pow] at h
    exact (div_eq_iff (pow_ne_zero 3 hden)).mp h
  have h2 : x.num ^ 3 = 48 * (x.den : ℤ) ^ 3 := by exact_mod_cast h1
  have hcop : IsCoprime (x.num ^ 3) ((x.den : ℤ) ^ 3) := by
    have hc : IsCoprime x.num (x.den : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      simpa [Int.gcd] using x.reduced
    exact hc.pow
  have hdvd : (x.den : ℤ) ^ 3 ∣ x.num ^ 3 := ⟨48, by linarith⟩
  have hunit : IsUnit ((x.den : ℤ) ^ 3) := hcop.symm.isUnit_of_dvd hdvd
  have hden1 : x.den = 1 := by
    have hpos : (0 : ℤ) < (x.den : ℤ) ^ 3 := pow_pos (Nat.cast_pos.mpr x.den_pos) 3
    have heq1 : (x.den : ℤ) ^ 3 = 1 := by
      rcases Int.isUnit_iff.mp hunit with h' | h'
      · exact h'
      · linarith
    have hnat : x.den ^ 3 = 1 := by exact_mod_cast heq1
    have hle1 : x.den ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have h8 : 2 ^ 3 ≤ x.den ^ 3 := Nat.pow_le_pow_left hgt 3
      omega
    have hpos' : 0 < x.den := x.den_pos
    omega
  rw [hden1] at h2
  norm_num at h2
  have hnonneg : 0 ≤ x.num := by
    by_contra hneg
    push Not at hneg
    have : x.num ^ 3 ≤ 0 := by nlinarith [sq_nonneg x.num]
    linarith
  have hle3 : x.num ≤ 3 ∨ 4 ≤ x.num := by omega
  rcases hle3 with h3 | h4
  · have : x.num ^ 3 ≤ 27 := by nlinarith [sq_nonneg x.num]
    linarith
  · have : 64 ≤ x.num ^ 3 := by nlinarith [sq_nonneg x.num]
    linarith

lemma y_ne_zero_of_eq {x y : ℚ} (h : y ^ 2 = x ^ 3 - 48) : y ≠ 0 := by
  intro hy
  apply cube_ne_48 x
  rw [hy] at h
  linarith

lemma x_pos_of_eq {x y : ℚ} (h : y ^ 2 = x ^ 3 - 48) : 0 < x := by
  have hx3 : 0 < x ^ 3 := by nlinarith [sq_nonneg y]
  by_contra hx
  push Not at hx
  have : x ^ 3 ≤ 0 := by nlinarith [sq_nonneg x]
  linarith

/-- Base point `Q0 = (28, 148)` on `E(ℚ)`. -/
def Q0 : E.Point :=
  .some 28 148 ((E_nonsingular_iff 28 148).mpr (by norm_num))

lemma two_Q0_eq :
    2 • Q0 = .some (9772 / 1369) (899996 / 50653)
      ((E_nonsingular_iff _ _).mpr (by norm_num)) := by
  rw [two_smul, Q0]
  have hxy : ¬ ((28 : ℚ) = 28 ∧ (148 : ℚ) = E.negY 28 148) := by
    rw [E_negY]; norm_num
  rw [WeierstrassCurve.Affine.Point.add_some hxy]
  congr 1
  · rw [E_addX, E_slope_eq (by norm_num)]; norm_num
  · rw [E_addY, E_slope_eq (by norm_num)]; norm_num

lemma three_Q0_eq :
    3 • Q0 = .some (48833569 / 12744900) (130710951503 / 45499293000)
      ((E_nonsingular_iff _ _).mpr (by norm_num)) := by
  have h3 : (3 : ℕ) • Q0 = 2 • Q0 + Q0 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, one_nsmul]
  rw [h3, two_Q0_eq, Q0]
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne (by norm_num)]
  congr 1
  · rw [E_addX, E_slope_ne (by norm_num)]; norm_num
  · rw [E_addY, E_slope_ne (by norm_num)]; norm_num

/-- Birational map from `E : y² = x³ - 48` to `u³ + v³ = 9`. -/
def uCoord (x y : ℚ) : ℚ := (12 + y) / (2 * x)
def vCoord (x y : ℚ) : ℚ := (12 - y) / (2 * x)

lemma uCoord_cube_add_vCoord_cube {x y : ℚ} (h : y ^ 2 = x ^ 3 - 48) :
    uCoord x y ^ 3 + vCoord x y ^ 3 = 9 := by
  have hx : x ≠ 0 := (x_pos_of_eq h).ne'
  unfold uCoord vCoord
  field_simp
  nlinarith [h]

lemma coords_inj {x₁ y₁ x₂ y₂ : ℚ} (h₁ : y₁ ^ 2 = x₁ ^ 3 - 48) (h₂ : y₂ ^ 2 = x₂ ^ 3 - 48)
    (hu : uCoord x₁ y₁ = uCoord x₂ y₂) (hv : vCoord x₁ y₁ = vCoord x₂ y₂) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  have hx₁ : x₁ ≠ 0 := (x_pos_of_eq h₁).ne'
  have hx₂ : x₂ ≠ 0 := (x_pos_of_eq h₂).ne'
  unfold uCoord at hu
  unfold vCoord at hv
  have hsum : 12 / x₁ = 12 / x₂ := by
    have s1 : (12 + y₁) / (2 * x₁) + (12 - y₁) / (2 * x₁) = 12 / x₁ := by field_simp; ring
    have s2 : (12 + y₂) / (2 * x₂) + (12 - y₂) / (2 * x₂) = 12 / x₂ := by field_simp; ring
    linarith
  have hx : x₁ = x₂ := by
    have := (div_eq_div_iff hx₁ hx₂).mp hsum
    linarith
  rw [hx] at hu
  have hy : y₁ = y₂ := by
    have hmul := (div_eq_div_iff (mul_ne_zero two_ne_zero hx₂) (mul_ne_zero two_ne_zero hx₂)).mp hu
    have hcancel := mul_right_cancel₀ (mul_ne_zero two_ne_zero hx₂) hmul
    linarith
  exact ⟨hx, hy⟩

/-- Shared Vieta relations for three collinear points `(x₁, y₁)`, `(x₂, y₂)`, `(x₃, -y₃)`
on `y² = x³ - 48` lying on the line `y = m * x + c`. -/
lemma vieta_of_collinear {x₁ y₁ x₂ y₂ x₃ y₃ m c : ℚ}
    (h₁ : y₁ ^ 2 = x₁ ^ 3 - 48) (h₂ : y₂ ^ 2 = x₂ ^ 3 - 48)
    (hl₁ : y₁ = m * x₁ + c) (hl₂ : y₂ = m * x₂ + c)
    (hx₃ : x₃ = m ^ 2 - x₁ - x₂) (_hy₃ : y₃ = -(m * x₃ + c))
    (hcase : x₁ ≠ x₂ ∨ (x₁ = x₂ ∧ y₁ = y₂ ∧ 2 * y₁ * m = 3 * x₁ ^ 2)) :
    x₁ + x₂ + x₃ = m ^ 2 ∧
    x₁ * x₂ + x₂ * x₃ + x₃ * x₁ = -2 * m * c ∧
    x₁ * x₂ * x₃ = c ^ 2 + 48 := by
  have he1 : x₁ + x₂ + x₃ = m ^ 2 := by linarith
  have he2 : x₁ * x₂ + x₂ * x₃ + x₃ * x₁ = -2 * m * c := by
    rcases hcase with hne | ⟨rfl, rfl, htan⟩
    · have hsub : (x₁ - x₂) * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 - m * (y₁ + y₂)) = 0 := by
        linear_combination (h₂ - h₁) + (y₁ + y₂) * (hl₁ - hl₂)
      have hfac : x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 = m * (y₁ + y₂) := by
        rcases mul_eq_zero.mp hsub with h0 | h0
        · exact absurd (sub_eq_zero.mp h0) hne
        · linarith
      linear_combination (x₁ + x₂) * hx₃ - hfac - m * (hl₁ + hl₂)
    · linear_combination (2 * x₁) * hx₃ + htan - (2 * m) * hl₁
  have he3 : x₁ * x₂ * x₃ = c ^ 2 + 48 := by
    have hpoly : x₁ ^ 3 - m ^ 2 * x₁ ^ 2 - 2 * m * c * x₁ - (c ^ 2 + 48) = 0 := by
      linear_combination -h₁ + (y₁ + m * x₁ + c) * hl₁
    have hfact : x₁ ^ 3 - (x₁ + x₂ + x₃) * x₁ ^ 2 +
        (x₁ * x₂ + x₂ * x₃ + x₃ * x₁) * x₁ - x₁ * x₂ * x₃ = 0 := by ring
    linear_combination -hfact + hpoly - x₁ ^ 2 * he1 + x₁ * he2
  exact ⟨he1, he2, he3⟩

/-! ### Section 2: Infinite order of `Q0` via the 37-adic formal group -/

/-- `ValGe r q` asserts that `v_{37}(q) ≥ r` in `ℚ`. -/
def ValGe (r : ℕ) (q : ℚ) : Prop :=
  ∃ a b : ℤ, ¬ ((37 : ℤ) ∣ b) ∧ q * (b : ℚ) = (37 : ℚ) ^ r * (a : ℚ)

lemma prime_37_nat : Nat.Prime 37 := by norm_num

lemma prime_37_int : Prime (37 : ℤ) :=
  Int.prime_iff_natAbs_prime.mpr prime_37_nat

lemma not_dvd_37_ne_zero {b : ℤ} (hb : ¬ ((37 : ℤ) ∣ b)) : b ≠ 0 := by
  intro h; rw [h] at hb; exact hb (dvd_zero _)

lemma ValGe.zero (r : ℕ) : ValGe r 0 :=
  ⟨0, 1, by norm_num, by ring⟩

lemma ValGe.mono {r₁ r₂ : ℕ} {q : ℚ} (hr : r₁ ≤ r₂) (hq : ValGe r₂ q) : ValGe r₁ q := by
  rcases hq with ⟨a, b, hb, heq⟩
  refine ⟨(37 : ℤ) ^ (r₂ - r₁) * a, b, hb, ?_⟩
  rw [heq]
  push_cast
  rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hr]

lemma ValGe.add {r : ℕ} {q₁ q₂ : ℚ} (h₁ : ValGe r q₁) (h₂ : ValGe r q₂) :
    ValGe r (q₁ + q₂) := by
  rcases h₁ with ⟨a₁, b₁, hb₁, heq₁⟩
  rcases h₂ with ⟨a₂, b₂, hb₂, heq₂⟩
  refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, ?_, ?_⟩
  · intro hd
    rcases prime_37_int.dvd_mul.mp hd with h | h
    · exact hb₁ h
    · exact hb₂ h
  · push_cast
    linear_combination (b₂ : ℚ) * heq₁ + (b₁ : ℚ) * heq₂

lemma ValGe.neg {r : ℕ} {q : ℚ} (h : ValGe r q) : ValGe r (-q) := by
  rcases h with ⟨a, b, hb, heq⟩
  exact ⟨-a, b, hb, by push_cast; linear_combination -heq⟩

lemma ValGe.sub {r : ℕ} {q₁ q₂ : ℚ} (h₁ : ValGe r q₁) (h₂ : ValGe r q₂) :
    ValGe r (q₁ - q₂) := by
  rw [sub_eq_add_neg]
  exact h₁.add h₂.neg

lemma ValGe.mul {r₁ r₂ : ℕ} {q₁ q₂ : ℚ} (h₁ : ValGe r₁ q₁) (h₂ : ValGe r₂ q₂) :
    ValGe (r₁ + r₂) (q₁ * q₂) := by
  rcases h₁ with ⟨a₁, b₁, hb₁, heq₁⟩
  rcases h₂ with ⟨a₂, b₂, hb₂, heq₂⟩
  refine ⟨a₁ * a₂, b₁ * b₂, ?_, ?_⟩
  · intro hd
    rcases prime_37_int.dvd_mul.mp hd with h | h
    · exact hb₁ h
    · exact hb₂ h
  · push_cast
    rw [pow_add]
    calc (q₁ * q₂) * ((b₁ : ℚ) * (b₂ : ℚ))
        = (q₁ * (b₁ : ℚ)) * (q₂ * (b₂ : ℚ)) := by ring
      _ = ((37 : ℚ) ^ r₁ * (a₁ : ℚ)) * ((37 : ℚ) ^ r₂ * (a₂ : ℚ)) := by rw [heq₁, heq₂]
      _ = (37 : ℚ) ^ r₁ * (37 : ℚ) ^ r₂ * ((a₁ : ℚ) * (a₂ : ℚ)) := by ring

lemma ValGe.int_mul {r : ℕ} {q : ℚ} (c : ℤ) (h : ValGe r q) : ValGe r ((c : ℚ) * q) := by
  rcases h with ⟨a, b, hb, heq⟩
  exact ⟨c * a, b, hb, by push_cast; linear_combination (c : ℚ) * heq⟩

lemma ValGe.pow {r : ℕ} {q : ℚ} (h : ValGe r q) (k : ℕ) : ValGe (k * r) (q ^ k) := by
  induction k with
  | zero =>
    simp only [zero_mul, pow_zero]
    exact ⟨1, 1, by norm_num, by norm_num⟩
  | succ k ih =>
    rw [Nat.succ_mul, pow_succ]
    exact ih.mul h

lemma ValGe.one_add_unit {x : ℚ} (hx : ValGe 1 x) :
    1 + x ≠ 0 ∧ ValGe 0 (1 + x)⁻¹ := by
  rcases hx with ⟨a, b, hb, heq⟩
  have hnotdvd : ¬ ((37 : ℤ) ∣ b + 37 * a) := by
    intro hd
    apply hb
    have h37 : (37 : ℤ) ∣ 37 * a := dvd_mul_right 37 a
    exact (dvd_add_left h37).mp hd
  have hne0_int : b + 37 * a ≠ 0 := not_dvd_37_ne_zero hnotdvd
  have hne0 : (b : ℚ) + 37 * (a : ℚ) ≠ 0 := by exact_mod_cast hne0_int
  have hmul : (1 + x) * (b : ℚ) = (b : ℚ) + 37 * (a : ℚ) := by
    have : x * (b : ℚ) = 37 * (a : ℚ) := by simpa using heq
    linarith
  have h1x : 1 + x ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hmul
    exact hne0 hmul.symm
  refine ⟨h1x, b, b + 37 * a, hnotdvd, ?_⟩
  push_cast
  simp only [pow_zero, one_mul]
  rw [← hmul, inv_mul_cancel_left₀ h1x]

lemma ValGe.of_mul_37 {r : ℕ} {q : ℚ} (h : ValGe (r + 1) (37 * q)) : ValGe r q := by
  rcases h with ⟨a, b, hb, heq⟩
  refine ⟨a, b, hb, ?_⟩
  have h37 : (37 : ℚ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ h37
  calc (37 : ℚ) * (q * (b : ℚ)) = (37 * q) * (b : ℚ) := by ring
    _ = (37 : ℚ) ^ (r + 1) * (a : ℚ) := heq
    _ = (37 : ℚ) * ((37 : ℚ) ^ r * (a : ℚ)) := by rw [pow_succ]; ring

lemma ValGe.of_mul_nat {r k : ℕ} {q : ℚ} (hk : ¬ (37 ∣ k))
    (h : ValGe r ((k : ℚ) * q)) : ValGe r q := by
  rcases h with ⟨a, b, hb, heq⟩
  have hk_int : ¬ ((37 : ℤ) ∣ (k : ℤ)) := by
    intro hd
    exact hk (Int.natCast_dvd_natCast.mp hd)
  refine ⟨a, (k : ℤ) * b, ?_, ?_⟩
  · intro hd
    rcases prime_37_int.dvd_mul.mp hd with h' | h'
    · exact hk_int h'
    · exact hb h'
  · push_cast
    linear_combination heq

lemma ValGe.dvd_num {r : ℕ} {q : ℚ} (h : ValGe r q) : (37 : ℤ) ^ r ∣ q.num := by
  rcases h with ⟨a, b, hb, heq⟩
  have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
  rw [hq] at heq
  have hmul : (q.num : ℚ) * (b : ℚ) = (37 : ℚ) ^ r * (a : ℚ) * (q.den : ℚ) := by
    field_simp [hden] at heq
    linarith
  have hint : q.num * b = (37 : ℤ) ^ r * (a * (q.den : ℤ)) := by
    have : (q.num : ℚ) * (b : ℚ) = ((37 : ℤ) ^ r * (a * (q.den : ℤ)) : ℤ) := by
      push_cast; linarith
    exact_mod_cast this
  have hdvd : (37 : ℤ) ^ r ∣ q.num * b := ⟨a * (q.den : ℤ), hint⟩
  have hcop1 : IsCoprime (37 : ℤ) b := prime_37_int.coprime_iff_not_dvd.mpr hb
  exact (hcop1.pow_left).dvd_of_dvd_mul_right hdvd

lemma ValGe.exists_exact {q : ℚ} (hq0 : q ≠ 0) (hq1 : ValGe 1 q) :
    ∃ r : ℕ, 1 ≤ r ∧ ValGe r q ∧ ¬ ValGe (r + 1) q := by
  have hnum0 : q.num ≠ 0 := Rat.num_ne_zero.mpr hq0
  have hnat0 : 0 < q.num.natAbs := Int.natAbs_pos.mpr hnum0
  have hex : ∃ m : ℕ, ¬ ValGe m q := by
    refine ⟨q.num.natAbs + 1, fun hm => ?_⟩
    have hd : (37 : ℤ) ^ (q.num.natAbs + 1) ∣ q.num := hm.dvd_num
    have hdnat : 37 ^ (q.num.natAbs + 1) ∣ q.num.natAbs := by
      have := Int.natAbs_dvd_natAbs.mpr hd
      simpa using this
    have hle : 37 ^ (q.num.natAbs + 1) ≤ q.num.natAbs := Nat.le_of_dvd hnat0 hdnat
    have hlt : q.num.natAbs + 1 < 2 ^ (q.num.natAbs + 1) := Nat.lt_two_pow_self
    have hpow : 2 ^ (q.num.natAbs + 1) ≤ 37 ^ (q.num.natAbs + 1) :=
      Nat.pow_le_pow_left (by norm_num) _
    omega
  classical
  let m := Nat.find hex
  have hm_not : ¬ ValGe m q := Nat.find_spec hex
  have hm_ge2 : 2 ≤ m := by
    by_contra hlt
    push Not at hlt
    have : m = 0 ∨ m = 1 := by omega
    rcases this with h0 | h1
    · rw [h0] at hm_not; exact hm_not (hq1.mono (by omega))
    · rw [h1] at hm_not; exact hm_not hq1
  refine ⟨m - 1, by omega, ?_, ?_⟩
  · by_contra hnot
    exact Nat.find_min hex (show m - 1 < m by omega) hnot
  · rwa [Nat.sub_add_cancel (by omega)]

/-- Kernel of reduction modulo 37 (level `r`): `v_{37}(x/y) ≥ r` and `v_{37}(1/y) ≥ 3r`. -/
def InE (r : ℕ) (P : E.Point) : Prop :=
  ∃ x y h, P = .some x y h ∧ ValGe r (x / y) ∧ ValGe (3 * r) (1 / y)

lemma InE_upgrade {r : ℕ} {x y : ℚ} (h : E.Nonsingular x y)
    (hw1 : ValGe 1 (1 / y)) (hz : ValGe r (x / y)) :
    ValGe (3 * r) (1 / y) := by
  have heq : y ^ 2 = x ^ 3 - 48 := (E_nonsingular_iff x y).mp h
  have hy : y ≠ 0 := y_ne_zero_of_eq heq
  have hw2 : ValGe 1 (48 * (1 / y) ^ 2) := by
    have hsq : ValGe (2 * 1) ((1 / y) ^ 2) := hw1.pow 2
    exact (hsq.int_mul 48).mono (by omega)
  obtain ⟨hu_ne, hu_inv⟩ := hw2.one_add_unit
  have hid : (1 / y) * (1 + 48 * (1 / y) ^ 2) = (x / y) ^ 3 := by
    field_simp [hy]
    linear_combination heq
  have hw_eq : 1 / y = (x / y) ^ 3 * (1 + 48 * (1 / y) ^ 2)⁻¹ := by
    rw [← hid, mul_inv_cancel_right₀ hu_ne]
  rw [hw_eq]
  have hpow : ValGe (3 * r) ((x / y) ^ 3) := hz.pow 3
  simpa using hpow.mul hu_inv

/-- Explicit 37-adic formal group addition law on `E : y² = x³ - 48`. -/
lemma formal_group_add {r : ℕ} (hr : 1 ≤ r)
    {x₁ y₁ x₂ y₂ x₃ y₃ : ℚ}
    {h₁ : E.Nonsingular x₁ y₁} {h₂ : E.Nonsingular x₂ y₂} {h₃ : E.Nonsingular x₃ y₃}
    (hadd : WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
      WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ =
      WeierstrassCurve.Affine.Point.some x₃ y₃ h₃)
    (hz₁ : ValGe r (x₁ / y₁)) (hw₁ : ValGe (3 * r) (1 / y₁))
    (hz₂ : ValGe r (x₂ / y₂)) (hw₂ : ValGe (3 * r) (1 / y₂)) :
    ValGe (7 * r) (x₃ / y₃ - (x₁ / y₁ + x₂ / y₂)) ∧
    ValGe r (x₃ / y₃) ∧ ValGe (3 * r) (1 / y₃) := by
  have heq₁ : y₁ ^ 2 = x₁ ^ 3 - 48 := (E_nonsingular_iff x₁ y₁).mp h₁
  have heq₂ : y₂ ^ 2 = x₂ ^ 3 - 48 := (E_nonsingular_iff x₂ y₂).mp h₂
  have heq₃ : y₃ ^ 2 = x₃ ^ 3 - 48 := (E_nonsingular_iff x₃ y₃).mp h₃
  have hy₁ : y₁ ≠ 0 := y_ne_zero_of_eq heq₁
  have hy₂ : y₂ ≠ 0 := y_ne_zero_of_eq heq₂
  have hy₃ : y₃ ≠ 0 := y_ne_zero_of_eq heq₃
  set z₁ := x₁ / y₁
  set w₁ := 1 / y₁
  set z₂ := x₂ / y₂
  set w₂ := 1 / y₂
  have hw₁_eq : w₁ + 48 * w₁ ^ 3 = z₁ ^ 3 := by
    simp only [z₁, w₁]; field_simp [hy₁]; linear_combination heq₁
  have hw₂_eq : w₂ + 48 * w₂ ^ 3 = z₂ ^ 3 := by
    simp only [z₂, w₂]; field_simp [hy₂]; linear_combination heq₂
  set D := 1 + 48 * (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2)
  have hD_term : ValGe 1 (48 * (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2)) := by
    have hw₁1 : ValGe 1 w₁ := hw₁.mono (by omega)
    have hw₂1 : ValGe 1 w₂ := hw₂.mono (by omega)
    have hsq1 : ValGe 2 (w₁ ^ 2) := by simpa using hw₁1.pow 2
    have hmul12 : ValGe 2 (w₁ * w₂) := hw₁1.mul hw₂1
    have hsq2 : ValGe 2 (w₂ ^ 2) := by simpa using hw₂1.pow 2
    exact (((hsq1.add hmul12).add hsq2).int_mul 48).mono (by omega)
  obtain ⟨hD_ne, hD_inv⟩ := hD_term.one_add_unit
  set lam := (z₁ ^ 2 + z₁ * z₂ + z₂ ^ 2) / D
  set nu := w₁ - lam * z₁
  have hlam_val : ValGe (2 * r) lam := by
    have hnum : ValGe (2 * r) (z₁ ^ 2 + z₁ * z₂ + z₂ ^ 2) := by
      have h1 : ValGe (2 * r) (z₁ ^ 2) := hz₁.pow 2
      have h12 : ValGe (2 * r) (z₁ * z₂) := by simpa [two_mul] using hz₁.mul hz₂
      have h2 : ValGe (2 * r) (z₂ ^ 2) := hz₂.pow 2
      exact (h1.add h12).add h2
    rw [show lam = (z₁ ^ 2 + z₁ * z₂ + z₂ ^ 2) * D⁻¹ from rfl]
    simpa using hnum.mul hD_inv
  have hnu_val : ValGe (3 * r) nu := by
    have hprod : ValGe (3 * r) (lam * z₁) := by
      have := hlam_val.mul hz₁
      rwa [show 2 * r + r = 3 * r by omega] at this
    exact hw₁.sub hprod
  have hlam_diff : w₂ - w₁ = lam * (z₂ - z₁) := by
    have hD_eq : (w₂ - w₁) * D = (z₂ - z₁) * (z₁ ^ 2 + z₁ * z₂ + z₂ ^ 2) := by
      simp only [D]
      linear_combination hw₂_eq - hw₁_eq
    have hmul : (w₂ - w₁) * D = lam * (z₂ - z₁) * D := by
      calc (w₂ - w₁) * D = (z₂ - z₁) * (z₁ ^ 2 + z₁ * z₂ + z₂ ^ 2) := hD_eq
        _ = (z₁ ^ 2 + z₁ * z₂ + z₂ ^ 2) / D * (z₂ - z₁) * D := by
          rw [mul_right_comm, div_mul_cancel₀ _ hD_ne, mul_comm]
        _ = lam * (z₂ - z₁) * D := rfl
    exact mul_right_cancel₀ hD_ne hmul
  obtain ⟨hxy, hx₃_eq, hy₃_raw⟩ := E_add_coords hadd
  set m := E.slope x₁ x₂ y₁ y₂
  set c := y₁ - m * x₁
  have hl₁ : y₁ = m * x₁ + c := by simp only [c]; ring
  have hy₃_eq : y₃ = -(m * x₃ + c) := by
    simp only [c]; linear_combination hy₃_raw
  have hkey : (y₂ = m * x₂ + c) ∧
      (x₁ ≠ x₂ ∨ (x₁ = x₂ ∧ y₁ = y₂ ∧ 2 * y₁ * m = 3 * x₁ ^ 2)) ∧
      nu ≠ 0 ∧ m * nu = -lam := by
    by_cases hx : x₁ = x₂
    · have hy_eq : y₁ = y₂ := by
        have hsq : (y₁ - y₂) * (y₁ + y₂) = 0 := by
          rw [hx] at heq₁; linear_combination heq₁ - heq₂
        rcases mul_eq_zero.mp hsq with h0 | h0
        · linarith
        · exfalso; exact hxy ⟨hx, by linarith⟩
      have hz_eq : z₂ = z₁ := by simp only [z₁, z₂, hx, hy_eq]
      have hw_eq : w₂ = w₁ := by simp only [w₁, w₂, hy_eq]
      have hm_eq : m = (3 * x₁ ^ 2) / (2 * y₁) := by
        simp only [m, hx, hy_eq]; exact E_slope_eq hy₂
      have htan : 2 * y₁ * m = 3 * x₁ ^ 2 := by
        rw [hm_eq]; field_simp [hy₁]
      have hD_eq1 : D = 1 + 144 * w₁ ^ 2 := by
        simp only [D, hw_eq]; ring
      have hlam_eq1 : lam = (3 * z₁ ^ 2) / D := by
        simp only [lam, hz_eq]; ring
      have hnu_eq : nu = -(2 * w₁) / D := by
        simp only [nu, hlam_eq1]
        have h1 : (w₁ - 3 * z₁ ^ 2 / D * z₁) * D = -(2 * w₁) := by
          rw [sub_mul, mul_right_comm (3 * z₁ ^ 2 / D), div_mul_cancel₀ _ hD_ne, hD_eq1]
          linear_combination 3 * hw₁_eq
        exact eq_div_of_mul_eq hD_ne h1
      have hw₁_ne : w₁ ≠ 0 := one_div_ne_zero hy₁
      have hnu_ne : nu ≠ 0 := by
        rw [hnu_eq]
        exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero two_ne_zero hw₁_ne)) hD_ne
      have hmnu : m * nu = -lam := by
        rw [hm_eq, hnu_eq, hlam_eq1]
        simp only [z₁, w₁]
        field_simp [hy₁, hD_ne]
      have hl₂ : y₂ = m * x₂ + c := by rw [← hx, ← hy_eq]; exact hl₁
      exact ⟨hl₂, Or.inr ⟨hx, hy_eq, htan⟩, hnu_ne, hmnu⟩
    · have hm_eq : m = (y₁ - y₂) / (x₁ - x₂) := E_slope_ne hx
      have hl₂ : y₂ = m * x₂ + c := by
        simp only [c, hm_eq]
        have hx' : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
        field_simp [hx']
        ring
      have hz_ne : z₂ - z₁ ≠ 0 := by
        intro hz0
        have hz_eq : z₂ = z₁ := sub_eq_zero.mp hz0
        have hw_eq : w₂ = w₁ := by
          have : w₂ - w₁ = 0 := by rw [hlam_diff, hz0, mul_zero]
          linarith
        have hy_eq : y₁ = y₂ := by
          simp only [w₁, w₂, one_div] at hw_eq
          exact (inv_inj.mp hw_eq).symm
        apply hx
        simp only [z₁, z₂] at hz_eq
        rw [hy_eq] at hz_eq
        exact (div_left_inj' hy₂).mp hz_eq.symm
      have hnu_z : nu * (z₂ - z₁) = (x₂ - x₁) / (y₁ * y₂) := by
        have h1 : nu * (z₂ - z₁) = w₁ * z₂ - w₂ * z₁ := by
          simp only [nu]
          linear_combination z₁ * hlam_diff
        rw [h1]
        simp only [z₁, z₂, w₁, w₂]
        field_simp [hy₁, hy₂]
      have hnu_ne : nu ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hnu_z
        have : (x₂ - x₁) / (y₁ * y₂) ≠ 0 :=
          div_ne_zero (sub_ne_zero.mpr (Ne.symm hx)) (mul_ne_zero hy₁ hy₂)
        exact this hnu_z.symm
      have hmnu : m * nu = -lam := by
        apply mul_right_cancel₀ hz_ne
        calc m * nu * (z₂ - z₁) = m * (nu * (z₂ - z₁)) := by ring
          _ = ((y₁ - y₂) / (x₁ - x₂)) * ((x₂ - x₁) / (y₁ * y₂)) := by rw [hm_eq, hnu_z]
          _ = -((1 / y₂) - (1 / y₁)) := by
              have hx' : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
              field_simp [hx', hy₁, hy₂]; ring
          _ = -(w₂ - w₁) := rfl
          _ = -lam * (z₂ - z₁) := by rw [hlam_diff]; ring
      exact ⟨hl₂, Or.inl hx, hnu_ne, hmnu⟩
  obtain ⟨hl₂, hcase, hnu_ne, hmnu⟩ := hkey
  have hcnu : c * nu = 1 := by
    have h1 : c * nu = y₁ * nu - (m * nu) * x₁ := by simp only [c]; ring
    rw [h1, hmnu]
    simp only [nu, z₁, w₁]
    field_simp [hy₁]
    ring
  have hm_div : m = -lam / nu := eq_div_of_mul_eq hnu_ne hmnu
  have hc_div : c = 1 / nu := eq_div_of_mul_eq hnu_ne hcnu
  obtain ⟨he1, he2, he3⟩ := vieta_of_collinear heq₁ heq₂ hl₁ hl₂ hx₃_eq hy₃_eq hcase
  set U := 1 - 48 * lam ^ 3
  have hU_term : ValGe 1 (-(48 * lam ^ 3)) := by
    have h3 : ValGe (3 * (2 * r)) (lam ^ 3) := hlam_val.pow 3
    exact ((h3.int_mul 48).neg).mono (by omega)
  obtain ⟨hU_ne', hU_inv'⟩ := hU_term.one_add_unit
  have hU_eq : 1 + -(48 * lam ^ 3) = U := by simp only [U]; ring
  have hU_ne : U ≠ 0 := by rwa [← hU_eq]
  have hU_inv : ValGe 0 U⁻¹ := by rwa [← hU_eq]
  have hprod_y : y₁ * y₂ * (-y₃) = 48 * m ^ 3 + c ^ 3 := by
    have hl₃ : -y₃ = m * x₃ + c := by linarith
    rw [hl₁, hl₂, hl₃]
    linear_combination (m ^ 3) * he3 + (m ^ 2 * c) * he2 + (m * c ^ 2) * he1
  have hnum_z : x₁ * y₂ * (-y₃) + x₂ * y₁ * (-y₃) + x₃ * y₁ * y₂ = 144 * m ^ 2 := by
    have hl₃ : -y₃ = m * x₃ + c := by linarith
    rw [hl₁, hl₂, hl₃]
    linear_combination (3 * m ^ 2) * he3 + (2 * m * c) * he2 + (c ^ 2) * he1
  have hden_eq : 48 * m ^ 3 + c ^ 3 = U / nu ^ 3 := by
    rw [hm_div, hc_div]
    simp only [U]
    field_simp [hnu_ne]
    ring
  have hz_sum : x₁ / y₁ + x₂ / y₂ + x₃ / (-y₃) = 144 * lam ^ 2 * nu / U := by
    have h1 : x₁ / y₁ + x₂ / y₂ + x₃ / (-y₃) =
        (x₁ * y₂ * (-y₃) + x₂ * y₁ * (-y₃) + x₃ * y₁ * y₂) / (y₁ * y₂ * (-y₃)) := by
      have hy₃' : -y₃ ≠ 0 := neg_ne_zero.mpr hy₃
      field_simp [hy₁, hy₂, hy₃']
      ring
    rw [h1, hnum_z, hprod_y, hden_eq, hm_div]
    field_simp [hnu_ne, hU_ne]
  have hz3_diff : x₃ / y₃ - (x₁ / y₁ + x₂ / y₂) = -(144 * lam ^ 2 * nu) * U⁻¹ := by
    rw [div_neg] at hz_sum
    have hdiv : 144 * lam ^ 2 * nu / U = (144 * lam ^ 2 * nu) * U⁻¹ := div_eq_mul_inv _ _
    rw [hdiv] at hz_sum
    linarith
  have hdiff_val : ValGe (7 * r) (x₃ / y₃ - (x₁ / y₁ + x₂ / y₂)) := by
    rw [hz3_diff]
    have hlam2 : ValGe (4 * r) (lam ^ 2) := by
      have := hlam_val.pow 2
      rwa [show 2 * (2 * r) = 4 * r by omega] at this
    have h7 : ValGe (7 * r) (lam ^ 2 * nu) := by
      have := hlam2.mul hnu_val
      rwa [show 4 * r + 3 * r = 7 * r by omega] at this
    have h7' : ValGe (7 * r) (-(144 * lam ^ 2 * nu)) := by
      have := (h7.int_mul 144).neg
      simpa [mul_assoc] using this
    simpa using h7'.mul hU_inv
  have hz3_val : ValGe r (x₃ / y₃) := by
    have hsum_val : ValGe r (x₁ / y₁ + x₂ / y₂) := hz₁.add hz₂
    have heq : x₃ / y₃ = (x₃ / y₃ - (x₁ / y₁ + x₂ / y₂)) + (x₁ / y₁ + x₂ / y₂) := by ring
    rw [heq]
    exact (hdiff_val.mono (by omega)).add hsum_val
  have hw3_eq : 1 / y₃ = lam * (x₃ / y₃) - nu := by
    have h1 : -y₃ * nu = -lam * x₃ + 1 := by
      rw [hy₃_eq, hm_div, hc_div]
      field_simp [hnu_ne]
    field_simp [hy₃]
    linarith
  have hw3_val : ValGe (3 * r) (1 / y₃) := by
    rw [hw3_eq]
    have hprod : ValGe (3 * r) (lam * (x₃ / y₃)) := by
      have := hlam_val.mul hz3_val
      rwa [show 2 * r + r = 3 * r by omega] at this
    exact hprod.sub hnu_val
  exact ⟨hdiff_val, hz3_val, hw3_val⟩

/-- Every nonzero point in `E₁(ℚ₃₇)` has infinite order. -/
lemma infinite_order_of_InE {R : E.Point} (hR : InE 1 R) :
    ∀ n : ℕ, 0 < n → n • R ≠ 0 := by
  by_contra hcon
  push Not at hcon
  classical
  let n := Nat.find hcon
  have hn_spec : 0 < n ∧ n • R = 0 := Nat.find_spec hcon
  have hn_min : ∀ m : ℕ, m < n → 0 < m → m • R ≠ 0 := by
    intro m hlt hpos
    exact fun h0 => Nat.find_min hcon hlt ⟨hpos, h0⟩
  have hR_ne : R ≠ 0 := by
    rcases hR with ⟨x, y, h, rfl, _, _⟩
    exact WeierstrassCurve.Affine.Point.some_ne_zero h
  have hn_ge2 : 2 ≤ n := by
    by_contra hlt
    push Not at hlt
    have hn1 : n = 1 := by omega
    rw [hn1, one_nsmul] at hn_spec
    exact hR_ne hn_spec.2
  have hInE_lt : ∀ k : ℕ, 1 ≤ k → k < n → InE 1 (k • R) := by
    intro k hk1 hkn
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0; simpa using hR
      · have ih' := ih (by omega) (by omega)
        have hne : (k + 1) • R ≠ 0 := hn_min (k + 1) hkn (by omega)
        rcases ih' with ⟨x₁, y₁, h₁, hP₁, hz₁, hw₁⟩
        rcases hR with ⟨x₂, y₂, h₂, hP₂, hz₂, hw₂⟩
        cases hP₃ : (k + 1) • R with
        | zero => exact absurd hP₃ hne
        | some x₃ y₃ h₃ =>
          have hadd : WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
              WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ =
              WeierstrassCurve.Affine.Point.some x₃ y₃ h₃ := by
            rw [← hP₁, ← hP₂, ← hP₃, succ_nsmul]
          obtain ⟨_, hz₃, hw₃⟩ := formal_group_add (le_refl 1) hadd hz₁ hw₁ hz₂ hw₂
          exact ⟨x₃, y₃, h₃, rfl, hz₃, hw₃⟩
  obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
  let d := n / q
  have hd_mul : q * d = n := Nat.mul_div_cancel' hq_dvd
  have hq_ge2 : 2 ≤ q := hq_prime.two_le
  have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, mul_zero] at hd_mul
    exact absurd hd_mul.symm hn_spec.1.ne'
  have hd_lt : d < n := by nlinarith
  set S := d • R
  have hS_InE1 : InE 1 S := hInE_lt d hd_pos hd_lt
  rcases hS_InE1 with ⟨xS, yS, hS_ns, hS_eq, hzS1, hwS1⟩
  have hxS_pos : 0 < xS := x_pos_of_eq ((E_nonsingular_iff xS yS).mp hS_ns)
  have hyS_ne : yS ≠ 0 := y_ne_zero_of_eq ((E_nonsingular_iff xS yS).mp hS_ns)
  have hzS_ne : xS / yS ≠ 0 := div_ne_zero hxS_pos.ne' hyS_ne
  obtain ⟨r, hr1, hzSr, hzS_not⟩ := ValGe.exists_exact hzS_ne hzS1
  have hwSr : ValGe (3 * r) (1 / yS) := InE_upgrade hS_ns (hwS1.mono (by omega)) hzSr
  have hqS : q • S = 0 := by
    simp only [S, ← mul_nsmul]
    rw [mul_comm d q, hd_mul]
    exact hn_spec.2
  have hkS_ne : ∀ k : ℕ, 1 ≤ k → k < q → k • S ≠ 0 := by
    intro k hk1 hkq
    simp only [S, ← mul_nsmul]
    rw [mul_comm d k]
    apply hn_min (k * d)
    · calc k * d < q * d := Nat.mul_lt_mul_of_pos_right hkq (by omega)
        _ = n := hd_mul
    · exact Nat.mul_pos (by omega) (by omega)
  have hlin : ∀ k : ℕ, 1 ≤ k → k < q →
      ∃ xk yk hk, k • S = .some xk yk hk ∧
        ValGe r (xk / yk) ∧ ValGe (3 * r) (1 / yk) ∧
        ValGe (7 * r) (xk / yk - (k : ℚ) * (xS / yS)) := by
    intro k hk1 hkq
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        refine ⟨xS, yS, hS_ns, by simpa using hS_eq, hzSr, hwSr, ?_⟩
        simpa using ValGe.zero (7 * r)
      · obtain ⟨xk, yk, hk, hPk, hzk, hwk, hdiffk⟩ := ih (by omega) (by omega)
        have hne : (k + 1) • S ≠ 0 := hkS_ne (k + 1) (by omega) hkq
        cases hPnext : (k + 1) • S with
        | zero => exact absurd hPnext hne
        | some xn yn hn =>
          have hadd : WeierstrassCurve.Affine.Point.some xk yk hk +
              WeierstrassCurve.Affine.Point.some xS yS hS_ns =
              WeierstrassCurve.Affine.Point.some xn yn hn := by
            rw [← hPk, ← hS_eq, ← hPnext, succ_nsmul]
          obtain ⟨hstep, hzn, hwn⟩ := formal_group_add hr1 hadd hzk hwk hzSr hwSr
          refine ⟨xn, yn, hn, rfl, hzn, hwn, ?_⟩
          have hrew : xn / yn - ((k + 1 : ℕ) : ℚ) * (xS / yS) =
              (xn / yn - (xk / yk + xS / yS)) + (xk / yk - (k : ℚ) * (xS / yS)) := by
            push_cast; ring
          rw [hrew]
          exact hstep.add hdiffk
  obtain ⟨xm, ym, hm, hPm, _, _, hdiffm⟩ := hlin (q - 1) (by omega) (by omega)
  have hPm_neg : (q - 1) • S = -S := by
    apply add_right_cancel (b := S)
    rw [neg_add_cancel, ← succ_nsmul, Nat.sub_add_cancel (by omega)]
    exact hqS
  rw [hPm_neg, hS_eq, E_neg_some, WeierstrassCurve.Affine.Point.some.injEq] at hPm
  have hxm : xm = xS := hPm.1.symm
  have hym : ym = -yS := hPm.2.symm
  rw [hxm, hym, div_neg] at hdiffm
  have hq_val : ValGe (7 * r) ((q : ℚ) * (xS / yS)) := by
    have h1 : (q : ℚ) * (xS / yS) = -(-(xS / yS) - ((q - 1 : ℕ) : ℚ) * (xS / yS)) := by
      rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]; ring
    rw [h1]
    exact hdiffm.neg
  by_cases hq37 : q = 37
  · subst hq37
    have hval1 : ValGe (7 * r - 1) (xS / yS) := by
      have : ValGe ((7 * r - 1) + 1) (37 * (xS / yS)) := by
        simpa [Nat.sub_add_cancel (show 1 ≤ 7 * r by omega)] using hq_val
      exact this.of_mul_37
    exact hzS_not (hval1.mono (by omega))
  · have hndvd : ¬ (37 ∣ q) := by
      intro hd
      have := (Nat.prime_dvd_prime_iff_eq prime_37_nat hq_prime).mp hd
      exact hq37 this.symm
    have hval1 : ValGe (7 * r) (xS / yS) := hq_val.of_mul_nat hndvd
    exact hzS_not (hval1.mono (by omega))

lemma two_Q0_InE : InE 1 (2 • Q0) := by
  refine ⟨9772 / 1369, 899996 / 50653, (E_nonsingular_iff _ _).mpr (by norm_num),
    two_Q0_eq, ?_, ?_⟩
  · refine ⟨2443, 224999, by norm_num, by norm_num⟩
  · refine ⟨1, 899996, by norm_num, by norm_num⟩

lemma nsmul_Q0_ne_zero {k : ℕ} (hk : 0 < k) : k • Q0 ≠ 0 := by
  intro h0
  have h2 : k • (2 • Q0) = 0 := by
    rw [← mul_nsmul, mul_comm, mul_nsmul, h0, nsmul_zero]
  exact infinite_order_of_InE two_Q0_InE k hk h2

lemma nsmul_Q0_injective : Function.Injective (fun k : ℕ => k • Q0) := by
  intro j k hjk
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h0 : (k - j) • Q0 = 0 := by
      apply add_right_cancel (b := j • Q0)
      rw [zero_add, ← add_nsmul, Nat.sub_add_cancel hlt.le]
      exact hjk.symm
    exact nsmul_Q0_ne_zero (Nat.sub_pos_of_lt hlt) h0
  · have h0 : (j - k) • Q0 = 0 := by
      apply add_right_cancel (b := k • Q0)
      rw [zero_add, ← add_nsmul, Nat.sub_add_cancel hgt.le]
      exact hjk
    exact nsmul_Q0_ne_zero (Nat.sub_pos_of_lt hgt) h0

/-! ### Section 3: Every-7-steps positive cube density (pure algebra over `ℚ`) -/

/-- The positive-cube arc `|y| < 12` on `E(ℚ)`. -/
def InA (P : E.Point) : Prop :=
  ∃ x y h, P = .some x y h ∧ -12 < y ∧ y < 12

/-- The upper outer arc `y ≥ 12` on `E(ℚ)`. -/
def Bpos (P : E.Point) : Prop :=
  ∃ x y h, P = .some x y h ∧ 12 ≤ y

/-- The lower outer arc `y ≤ -12` on `E(ℚ)`. -/
def Bneg (P : E.Point) : Prop :=
  ∃ x y h, P = .some x y h ∧ y ≤ -12

lemma partition_E (P : E.Point) : P = 0 ∨ InA P ∨ Bpos P ∨ Bneg P := by
  cases P with
  | zero => exact Or.inl rfl
  | some x y h =>
    by_cases h1 : 12 ≤ y
    · exact Or.inr (Or.inr (Or.inl ⟨x, y, h, rfl, h1⟩))
    · by_cases h2 : y ≤ -12
      · exact Or.inr (Or.inr (Or.inr ⟨x, y, h, rfl, h2⟩))
      · exact Or.inr (Or.inl ⟨x, y, h, rfl, by linarith, by linarith⟩)

lemma Bneg_iff_neg_Bpos (P : E.Point) : Bneg P ↔ Bpos (-P) := by
  constructor
  · rintro ⟨x, y, h, rfl, hy⟩
    refine ⟨x, -y, (E_nonsingular_iff x (-y)).mpr (by have := (E_nonsingular_iff x y).mp h; linarith),
      E_neg_some h, by linarith⟩
  · rintro ⟨x, y, h, hP, hy⟩
    have hP' : P = -WeierstrassCurve.Affine.Point.some x y h := by
      rw [← hP, neg_neg]
    refine ⟨x, -y, (E_nonsingular_iff x (-y)).mpr (by have := (E_nonsingular_iff x y).mp h; linarith),
      by rw [hP', E_neg_some h], by linarith⟩

/-- No-Jump Lemma: adding `Q0 = (28, 148)` to a point in `Bpos` cannot jump directly to `Bneg`. -/
lemma not_Bneg_add_Q0 {R : E.Point} (hR : Bpos R) : ¬ Bneg (R + Q0) := by
  rintro ⟨x₃, y₃, h₃, hadd, hy₃⟩
  rcases hR with ⟨x₁, y₁, h₁, rfl, hy₁⟩
  by_cases hx : x₁ = 28
  · have hy_eq : y₁ = 148 := by
      have heq₁ : y₁ ^ 2 = x₁ ^ 3 - 48 := (E_nonsingular_iff x₁ y₁).mp h₁
      rw [hx] at heq₁
      have : (y₁ - 148) * (y₁ + 148) = 0 := by linarith
      rcases mul_eq_zero.mp this with h0 | h0 <;> linarith
    have hRQ : WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ = Q0 := by
      subst hx; subst hy_eq; rfl
    rw [hRQ, ← two_smul ℕ, two_Q0_eq, WeierstrassCurve.Affine.Point.some.injEq] at hadd
    rw [← hadd.2] at hy₃
    norm_num at hy₃
  · have h1_eq : y₁ ^ 2 = x₁ ^ 3 - 48 := (E_nonsingular_iff x₁ y₁).mp h₁
    have h2_eq : (148 : ℚ) ^ 2 = (28 : ℚ) ^ 3 - 48 := by norm_num
    have h3_eq : y₃ ^ 2 = x₃ ^ 3 - 48 := (E_nonsingular_iff x₃ y₃).mp h₃
    rw [Q0] at hadd
    obtain ⟨_, hx₃_eq, hy₃_raw⟩ := E_add_coords hadd
    set m := E.slope x₁ 28 y₁ 148
    set c := y₁ - m * x₁
    have hm_eq : m = (y₁ - 148) / (x₁ - 28) := E_slope_ne hx
    have hl₁ : y₁ = m * x₁ + c := by simp only [c]; ring
    have hl₂ : (148 : ℚ) = m * 28 + c := by
      simp only [c, hm_eq]
      have hx' : x₁ - 28 ≠ 0 := sub_ne_zero.mpr hx
      field_simp [hx']
      ring
    have hy₃_eq : y₃ = -(m * x₃ + c) := by
      simp only [c]; linear_combination hy₃_raw
    obtain ⟨he1, he2, he3⟩ :=
      vieta_of_collinear h1_eq h2_eq hl₁ hl₂ hx₃_eq hy₃_eq (Or.inl hx)
    have hx₁_pos : 0 < x₁ := x_pos_of_eq h1_eq
    have hx₃_pos : 0 < x₃ := x_pos_of_eq h3_eq
    have he2_pos : 0 < -2 * m * c := by
      rw [← he2]; positivity
    have hm_ne : m ≠ 0 := by
      intro hm0; rw [hm0] at he2_pos; norm_num at he2_pos
    have hdisc : 0 ≤ (x₁ * 28 - 28 * x₃) ^ 2 + (28 * x₃ - x₃ * x₁) ^ 2 +
        (x₃ * x₁ - x₁ * 28) ^ 2 := by positivity
    have hdisc_eq : (x₁ * 28 - 28 * x₃) ^ 2 + (28 * x₃ - x₃ * x₁) ^ 2 +
        (x₃ * x₁ - x₁ * 28) ^ 2 = 2 * m ^ 2 * (c ^ 2 - 144) := by
      have hid : (x₁ * 28 - 28 * x₃) ^ 2 + (28 * x₃ - x₃ * x₁) ^ 2 +
          (x₃ * x₁ - x₁ * 28) ^ 2 =
          2 * ((x₁ * 28 + 28 * x₃ + x₃ * x₁) ^ 2 -
            3 * (x₁ + 28 + x₃) * (x₁ * 28 * x₃)) := by ring
      rw [hid, he1, he2, he3]; ring
    have hc2 : 144 ≤ c ^ 2 := by
      have hprod_nn : 0 ≤ (2 * m ^ 2) * (c ^ 2 - 144) := by linarith
      have hm2_pos : 0 < 2 * m ^ 2 := by positivity
      have : 0 ≤ c ^ 2 - 144 := nonneg_of_mul_nonneg_right hprod_nn hm2_pos
      linarith
    have hc_cases : 12 ≤ c ∨ c ≤ -12 := by
      have habs : 12 ≤ |c| := by
        by_contra hlt
        push Not at hlt
        have hsq : |c| ^ 2 < 12 ^ 2 := sq_lt_sq' (by linarith [abs_nonneg c]) hlt
        rw [sq_abs] at hsq
        linarith
      rcases le_abs.mp habs with h | h
      · exact Or.inl h
      · exact Or.inr (by linarith)
    rcases hc_cases with hc_pos | hc_neg
    · -- Case `c ≥ 12`: forces `m < 0`, then `y₁ + 148 + (-y₃) = m³ + 3c ≤ -3c < 0`.
      have hm_neg : m < 0 := by
        have hmc : m * c < 0 := by linarith
        by_contra hge
        push Not at hge
        have : 0 ≤ m * c := mul_nonneg hge (by linarith)
        linarith
      have hdisc1 : 0 ≤ (x₁ - 28) ^ 2 + (28 - x₃) ^ 2 + (x₃ - x₁) ^ 2 := by positivity
      have hdisc1_eq : (x₁ - 28) ^ 2 + (28 - x₃) ^ 2 + (x₃ - x₁) ^ 2 =
          2 * m * (m ^ 3 + 6 * c) := by
        have hid : (x₁ - 28) ^ 2 + (28 - x₃) ^ 2 + (x₃ - x₁) ^ 2 =
            2 * ((x₁ + 28 + x₃) ^ 2 - 3 * (x₁ * 28 + 28 * x₃ + x₃ * x₁)) := by ring
        rw [hid, he1, he2]; ring
      have hm3 : m ^ 3 + 6 * c ≤ 0 := by
        have hnn : 0 ≤ (-2 * m) * (-(m ^ 3 + 6 * c)) := by linarith
        have : 0 ≤ -(m ^ 3 + 6 * c) := nonneg_of_mul_nonneg_right hnn (by linarith)
        linarith
      have hsum_y : y₁ + 148 + (-y₃) = m ^ 3 + 3 * c := by
        have hl₃ : -y₃ = m * x₃ + c := by linarith
        rw [hl₁, hl₂, hl₃]
        linear_combination m * he1
      linarith
    · -- Case `c ≤ -12`: `S = 24 * m² * (c + 12) ≤ 0` while `S ≥ 0`, forcing `c = -12` and `x₁ = 28`.
      have hS_nonneg : 0 ≤ (y₁ - 12) * (148 - 12) * x₃ +
          (148 - 12) * (-y₃ - 12) * x₁ + (-y₃ - 12) * (y₁ - 12) * 28 := by
        have h1' : 0 ≤ y₁ - 12 := by linarith
        have h2' : 0 ≤ (148 : ℚ) - 12 := by norm_num
        have h3' : 0 ≤ -y₃ - 12 := by linarith
        positivity
      have hS_eq : (y₁ - 12) * (148 - 12) * x₃ +
          (148 - 12) * (-y₃ - 12) * x₁ + (-y₃ - 12) * (y₁ - 12) * 28 =
          24 * m ^ 2 * (c + 12) := by
        have hl₃ : -y₃ = m * x₃ + c := by linarith
        rw [hl₁, hl₂, hl₃]
        linear_combination (3 * m ^ 2) * he3 + (2 * m * (c - 12)) * he2 + (c - 12) ^ 2 * he1
      have hc_eq : c = -12 := by
        have hge0 : 0 ≤ (24 * m ^ 2) * (c + 12) := by linarith
        have hm2_pos : 0 < 24 * m ^ 2 := by positivity
        have : 0 ≤ c + 12 := nonneg_of_mul_nonneg_right hge0 hm2_pos
        linarith
      rw [hc_eq] at hdisc_eq
      norm_num at hdisc_eq
      have hs1 : 0 ≤ (x₁ * 28 - 28 * x₃) ^ 2 := sq_nonneg _
      have hs2 : 0 ≤ (28 * x₃ - x₃ * x₁) ^ 2 := sq_nonneg _
      have hs3 : 0 ≤ (x₃ * x₁ - x₁ * 28) ^ 2 := sq_nonneg _
      have h23_sq : (28 * x₃ - x₃ * x₁) ^ 2 = 0 := by linarith
      have h23 : 28 * x₃ - x₃ * x₁ = 0 := sq_eq_zero_iff.mp h23_sq
      have hx_eq : x₁ = 28 := by
        have : x₃ * (28 - x₁) = 0 := by linarith
        rcases mul_eq_zero.mp this with h0 | h0 <;> linarith
      exact hx hx_eq

/-- Adding `3 • Q0` (which lies in `InA` with `y > 0`) cannot carry `Bpos` back into `Bpos`. -/
lemma not_both_Bpos_add_three_Q0 {R : E.Point} (hR : Bpos R) : ¬ Bpos (R + 3 • Q0) := by
  rintro ⟨x₃, y₃, h₃, hadd, hy₃⟩
  rcases hR with ⟨x₁, y₁, h₁, rfl, hy₁⟩
  set xT : ℚ := 48833569 / 12744900
  set yT : ℚ := 130710951503 / 45499293000
  have h1_eq : y₁ ^ 2 = x₁ ^ 3 - 48 := (E_nonsingular_iff x₁ y₁).mp h₁
  have h3_eq : y₃ ^ 2 = x₃ ^ 3 - 48 := (E_nonsingular_iff x₃ y₃).mp h₃
  have hxT_cube : xT ^ 3 < 192 := by simp only [xT]; norm_num
  have hx₁_gt : xT < x₁ := by
    have h192 : 192 ≤ x₁ ^ 3 := by nlinarith
    have hx₁_pos : 0 < x₁ := x_pos_of_eq h1_eq
    by_contra hle
    push Not at hle
    have : x₁ ^ 3 ≤ xT ^ 3 := pow_le_pow_left₀ hx₁_pos.le hle 3
    linarith
  have hx₃_gt : xT < x₃ := by
    have h192 : 192 ≤ x₃ ^ 3 := by nlinarith
    have hx₃_pos : 0 < x₃ := x_pos_of_eq h3_eq
    by_contra hle
    push Not at hle
    have : x₃ ^ 3 ≤ xT ^ 3 := pow_le_pow_left₀ hx₃_pos.le hle 3
    linarith
  have hne : x₁ ≠ xT := hx₁_gt.ne'
  rw [three_Q0_eq] at hadd
  obtain ⟨_, hx₃_eq, hy₃_raw⟩ := E_add_coords hadd
  set m := E.slope x₁ xT y₁ yT
  have hm_eq : m = (y₁ - yT) / (x₁ - xT) := E_slope_ne hne
  have hyT_pos : 0 < yT := by simp only [yT]; norm_num
  have hyT_lt : yT < 12 := by simp only [yT]; norm_num
  have hm_pos : 0 < m := by
    rw [hm_eq]
    exact div_pos (by linarith) (by linarith)
  have hy₃_eq : y₃ = -(m * (x₃ - xT) + yT) := by
    have hlin : m * (x₁ - xT) = y₁ - yT := by
      rw [hm_eq]; field_simp [sub_ne_zero.mpr hne]
    linear_combination hy₃_raw + hlin
  have : 0 < m * (x₃ - xT) := mul_pos hm_pos (by linarith)
  linarith

lemma Bpos_step_or_InA {R : E.Point} (hR : Bpos R) : InA (R + Q0) ∨ Bpos (R + Q0) := by
  rcases partition_E (R + Q0) with h0 | hA | hBp | hBn
  · exfalso
    have hRneg : R = -Q0 := eq_neg_of_add_eq_zero_left h0
    rcases hR with ⟨x, y, h, hEq, hy⟩
    rw [hRneg, Q0, E_neg_some, WeierstrassCurve.Affine.Point.some.injEq] at hEq
    linarith
  · exact Or.inl hA
  · exact Or.inr hBp
  · exact absurd hBn (not_Bneg_add_Q0 hR)

lemma exists_inA_of_Bpos {R : E.Point} (hR : Bpos R) :
    ∃ j < 4, InA (R + j • Q0) := by
  rcases Bpos_step_or_InA hR with h1 | h1
  · exact ⟨1, by omega, by simpa using h1⟩
  · rcases Bpos_step_or_InA h1 with h2 | h2
    · refine ⟨2, by omega, ?_⟩
      simpa [add_assoc, two_smul] using h2
    · rcases Bpos_step_or_InA h2 with h3 | h3
      · refine ⟨3, by omega, ?_⟩
        have heq : R + 3 • Q0 = R + Q0 + Q0 + Q0 := by
          rw [show (3 : ℕ) = 1 + 1 + 1 from rfl, add_nsmul, add_nsmul, one_nsmul,
            ← add_assoc, ← add_assoc]
        rwa [heq]
      · exfalso
        have heq : R + 3 • Q0 = R + Q0 + Q0 + Q0 := by
          rw [show (3 : ℕ) = 1 + 1 + 1 from rfl, add_nsmul, add_nsmul, one_nsmul,
            ← add_assoc, ← add_assoc]
        rw [← heq] at h3
        exact not_both_Bpos_add_three_Q0 hR h3

lemma three_Q0_InA : InA (3 • Q0) :=
  ⟨48833569 / 12744900, 130710951503 / 45499293000,
    (E_nonsingular_iff _ _).mpr (by norm_num), three_Q0_eq, by norm_num, by norm_num⟩

/-- Every block of 7 consecutive multiples of `Q0` hits the positive-cube arc `InA`. -/
lemma exists_inA_of_seven (R : E.Point) : ∃ j < 7, InA (R + j • Q0) := by
  rcases partition_E R with rfl | hA | hBp | hBn
  · exact ⟨3, by omega, by simpa using three_Q0_InA⟩
  · exact ⟨0, by omega, by simpa using hA⟩
  · obtain ⟨j, hj, hInA⟩ := exists_inA_of_Bpos hBp
    exact ⟨j, by omega, hInA⟩
  · have hnegR : Bpos (-R) := (Bneg_iff_neg_Bpos R).mp hBn
    rcases partition_E (R + 3 • Q0) with h0 | hA | hBp | hBn'
    · refine ⟨6, by omega, ?_⟩
      have heq : R + 6 • Q0 = (R + 3 • Q0) + 3 • Q0 := by
        rw [show (6 : ℕ) = 3 + 3 from rfl, add_nsmul, add_assoc]
      rw [heq, h0, zero_add]
      exact three_Q0_InA
    · exact ⟨3, by omega, hA⟩
    · obtain ⟨j, hj, hInA⟩ := exists_inA_of_Bpos hBp
      refine ⟨3 + j, by omega, ?_⟩
      rwa [add_nsmul, ← add_assoc]
    · exfalso
      have hnegR' : Bpos (-(R + 3 • Q0)) := (Bneg_iff_neg_Bpos _).mp hBn'
      have hsum : -(R + 3 • Q0) + 3 • Q0 = -R := by rw [neg_add, add_assoc, neg_add_cancel, add_zero]
      rw [← hsum] at hnegR
      exact not_both_Bpos_add_three_Q0 hnegR' hnegR

/-- At least `K / 7` values `k ∈ {1, ..., K}` have `k • Q0 ∈ InA`. -/
lemma card_inA_ge (K : ℕ) :
    K / 7 ≤ ((Finset.Icc 1 K).filter (fun k => @decide (InA (k • Q0)) (Classical.propDecidable _))).card := by
  classical
  let S := (Finset.Icc 1 K).filter (fun k => InA (k • Q0))
  have hS_eq : ((Finset.Icc 1 K).filter
      (fun k => @decide (InA (k • Q0)) (Classical.propDecidable _))) = S := by
    ext k; simp [S]
  rw [hS_eq]
  let jOf : ℕ → ℕ := fun b => (exists_inA_of_seven ((7 * b + 1) • Q0)).choose
  have hj_lt : ∀ b, jOf b < 7 := fun b => (exists_inA_of_seven ((7 * b + 1) • Q0)).choose_spec.1
  have hj_inA : ∀ b, InA ((7 * b + 1 + jOf b) • Q0) := fun b => by
    have h := (exists_inA_of_seven ((7 * b + 1) • Q0)).choose_spec.2
    rwa [← add_nsmul] at h
  let f : ℕ → ℕ := fun b => 7 * b + 1 + jOf b
  have hf_maps : Set.MapsTo f (Finset.range (K / 7)) S := by
    intro b hb
    have hb' : b < K / 7 := Finset.mem_range.mp hb
    have hj : jOf b < 7 := hj_lt b
    simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_Icc, f]
    refine ⟨⟨by omega, ?_⟩, hj_inA b⟩
    have h1 : 7 * (b + 1) ≤ 7 * (K / 7) := Nat.mul_le_mul_left 7 hb'
    have h2 : 7 * (K / 7) ≤ K := Nat.mul_div_le K 7
    omega
  have hf_inj : Set.InjOn f (Finset.range (K / 7)) := by
    intro b₁ _ b₂ _ heq
    have h1 : jOf b₁ < 7 := hj_lt b₁
    have h2 : jOf b₂ < 7 := hj_lt b₂
    dsimp only [f] at heq
    omega
  simpa using Finset.card_le_card_of_injOn f hf_maps hf_inj

/-! ### Section 4: Quadratic naive height bound via the parallelogram law -/

/-- Naive multiplicative height of a rational number `p / q` in lowest terms. -/
def ratHeight (q : ℚ) : ℕ := max q.num.natAbs q.den

lemma ratHeight_pos (q : ℚ) : 1 ≤ ratHeight q :=
  le_trans q.den_pos (le_max_right _ _)

/-- Naive multiplicative height of a point on `E(ℚ)`. -/
def ptHeight : E.Point → ℕ
  | .zero => 1
  | .some x _ _ => ratHeight x

lemma ptHeight_pos (P : E.Point) : 1 ≤ ptHeight P := by
  cases P with
  | zero => exact le_refl 1
  | some x _ _ => exact ratHeight_pos x

/-- Elementary quadratic height bound (Gauss's lemma for degree-2 polynomials). -/
lemma ratHeight_mul_le_of_quadratic {r₁ r₂ : ℚ} {A B C : ℤ} (hA : A ≠ 0)
    (hsum : (r₁ + r₂) * (A : ℚ) = (B : ℚ))
    (hprod : (r₁ * r₂) * (A : ℚ) = (C : ℚ)) :
    (ratHeight r₁ : ℤ) * (ratHeight r₂ : ℤ) ≤ |A| + |B| + |C| := by
  set p₁ : ℤ := r₁.num
  set q₁ : ℤ := (r₁.den : ℤ)
  set p₂ : ℤ := r₂.num
  set q₂ : ℤ := (r₂.den : ℤ)
  have hq₁_pos : 0 < q₁ := Nat.cast_pos.mpr r₁.den_pos
  have hq₂_pos : 0 < q₂ := Nat.cast_pos.mpr r₂.den_pos
  have hq₁_ne : (q₁ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hq₁_pos.ne'
  have hq₂_ne : (q₂ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hq₂_pos.ne'
  set U : ℤ := q₁ * q₂
  set V : ℤ := p₁ * q₂ + p₂ * q₁
  set W : ℤ := p₁ * p₂
  have hU_pos : 0 < U := mul_pos hq₁_pos hq₂_pos
  have hr₁ : r₁ = (p₁ : ℚ) / (q₁ : ℚ) := by
    simpa [p₁, q₁] using (Rat.num_div_den r₁).symm
  have hr₂ : r₂ = (p₂ : ℚ) / (q₂ : ℚ) := by
    simpa [p₂, q₂] using (Rat.num_div_den r₂).symm
  have hVA : V * A = B * U := by
    have hq : ((V * A : ℤ) : ℚ) = ((B * U : ℤ) : ℚ) := by
      rw [hr₁, hr₂] at hsum
      have h1 : ((p₁ : ℚ) / (q₁ : ℚ) + (p₂ : ℚ) / (q₂ : ℚ)) * (A : ℚ) *
          ((q₁ : ℚ) * (q₂ : ℚ)) = (B : ℚ) * ((q₁ : ℚ) * (q₂ : ℚ)) := by
        rw [hsum]
      simp only [V, U]
      push_cast
      have h2 : ((p₁ : ℚ) / (q₁ : ℚ) + (p₂ : ℚ) / (q₂ : ℚ)) * (A : ℚ) *
          ((q₁ : ℚ) * (q₂ : ℚ)) = ((p₁ : ℚ) * (q₂ : ℚ) + (p₂ : ℚ) * (q₁ : ℚ)) * (A : ℚ) := by
        field_simp [hq₁_ne, hq₂_ne]
      linarith
    exact_mod_cast hq
  have hWA : W * A = C * U := by
    have hq : ((W * A : ℤ) : ℚ) = ((C * U : ℤ) : ℚ) := by
      rw [hr₁, hr₂] at hprod
      have h1 : ((p₁ : ℚ) / (q₁ : ℚ) * ((p₂ : ℚ) / (q₂ : ℚ))) * (A : ℚ) *
          ((q₁ : ℚ) * (q₂ : ℚ)) = (C : ℚ) * ((q₁ : ℚ) * (q₂ : ℚ)) := by
        rw [hprod]
      simp only [W, U]
      push_cast
      have h2 : ((p₁ : ℚ) / (q₁ : ℚ) * ((p₂ : ℚ) / (q₂ : ℚ))) * (A : ℚ) *
          ((q₁ : ℚ) * (q₂ : ℚ)) = (p₁ : ℚ) * (p₂ : ℚ) * (A : ℚ) := by
        field_simp [hq₁_ne, hq₂_ne]
      linarith
    exact_mod_cast hq
  have hcop : IsCoprime U (Int.gcd V W : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra hne1
    obtain ⟨ℓ, hℓ_prime, hℓ_dvd⟩ := Nat.exists_prime_and_dvd hne1
    have hℓ_int : Prime (ℓ : ℤ) := Int.prime_iff_natAbs_prime.mpr hℓ_prime
    have hℓU : (ℓ : ℤ) ∣ U := dvd_trans (Int.natCast_dvd_natCast.mpr hℓ_dvd) (Int.gcd_dvd_left _ _)
    have hℓg : (ℓ : ℤ) ∣ (Int.gcd V W : ℤ) :=
      dvd_trans (Int.natCast_dvd_natCast.mpr hℓ_dvd) (Int.gcd_dvd_right _ _)
    have hℓV : (ℓ : ℤ) ∣ V := dvd_trans hℓg (Int.gcd_dvd_left V W)
    have hℓW : (ℓ : ℤ) ∣ W := dvd_trans hℓg (Int.gcd_dvd_right V W)
    have hcop1 : IsCoprime p₁ q₁ := by
      rw [Int.isCoprime_iff_gcd_eq_one]; simpa [p₁, q₁, Int.gcd] using r₁.reduced
    have hcop2 : IsCoprime p₂ q₂ := by
      rw [Int.isCoprime_iff_gcd_eq_one]; simpa [p₂, q₂, Int.gcd] using r₂.reduced
    have hnot_both : ∀ (a b : ℤ), IsCoprime a b → (ℓ : ℤ) ∣ a → (ℓ : ℤ) ∣ b → False := by
      intro a b hab ha hb
      exact hℓ_int.not_isUnit (hab.isUnit_of_dvd' ha hb)
    rcases hℓ_int.dvd_mul.mp hℓU with hq1 | hq2
    · have hp1 : ¬ ((ℓ : ℤ) ∣ p₁) := fun h => hnot_both p₁ q₁ hcop1 h hq1
      have hp2 : (ℓ : ℤ) ∣ p₂ := (hℓ_int.dvd_mul.mp hℓW).resolve_left hp1
      have hq2' : ¬ ((ℓ : ℤ) ∣ q₂) := fun h => hnot_both p₂ q₂ hcop2 hp2 h
      have hp1q2 : (ℓ : ℤ) ∣ p₁ * q₂ := by
        have h1 : (ℓ : ℤ) ∣ p₂ * q₁ := dvd_mul_of_dvd_right hq1 p₂
        have : p₁ * q₂ = V - p₂ * q₁ := by simp only [V]; ring
        rw [this]
        exact dvd_sub hℓV h1
      rcases hℓ_int.dvd_mul.mp hp1q2 with h | h
      · exact hp1 h
      · exact hq2' h
    · have hp2 : ¬ ((ℓ : ℤ) ∣ p₂) := fun h => hnot_both p₂ q₂ hcop2 h hq2
      have hp1 : (ℓ : ℤ) ∣ p₁ := (hℓ_int.dvd_mul.mp hℓW).resolve_right hp2
      have hq1' : ¬ ((ℓ : ℤ) ∣ q₁) := fun h => hnot_both p₁ q₁ hcop1 hp1 h
      have hp2q1 : (ℓ : ℤ) ∣ p₂ * q₁ := by
        have h1 : (ℓ : ℤ) ∣ p₁ * q₂ := dvd_mul_of_dvd_right hq2 p₁
        have : p₂ * q₁ = V - p₁ * q₂ := by simp only [V]; ring
        rw [this]
        exact dvd_sub hℓV h1
      rcases hℓ_int.dvd_mul.mp hp2q1 with h | h
      · exact hp2 h
      · exact hq1' h
  have hUdvd : U ∣ A := by
    have hUV : U ∣ V * A := ⟨B, by linarith⟩
    have hUW : U ∣ W * A := ⟨C, by linarith⟩
    have hUg : U ∣ (Int.gcd V W : ℤ) * A := by
      have hbez : (Int.gcd V W : ℤ) = V * Int.gcdA V W + W * Int.gcdB V W :=
        Int.gcd_eq_gcd_ab V W
      rw [hbez, add_mul]
      exact dvd_add
        (by rw [mul_right_comm]; exact dvd_mul_of_dvd_left hUV _)
        (by rw [mul_right_comm]; exact dvd_mul_of_dvd_left hUW _)
    exact hcop.dvd_of_dvd_mul_left hUg
  obtain ⟨k, hk⟩ := hUdvd
  have hk_ne : k ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hk; exact hA hk
  have hk_abs : 1 ≤ |k| := Int.one_le_abs hk_ne
  have hBk : B = V * k := by
    have : V * (U * k) = B * U := by rw [← hk]; exact hVA
    have : (B - V * k) * U = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h0 <;> linarith
  have hCk : C = W * k := by
    have : W * (U * k) = C * U := by rw [← hk]; exact hWA
    have : (C - W * k) * U = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h0 <;> linarith
  have hUA : q₁ * q₂ ≤ |A| := by
    have : |U| ≤ |A| := by
      calc |U| ≤ |U| * |k| := le_mul_of_one_le_right (abs_nonneg U) hk_abs
        _ = |U * k| := (abs_mul U k).symm
        _ = |A| := by rw [hk]
    rwa [abs_of_pos hU_pos] at this
  have hVB : |V| ≤ |B| := by
    calc |V| ≤ |V| * |k| := le_mul_of_one_le_right (abs_nonneg V) hk_abs
      _ = |V * k| := (abs_mul V k).symm
      _ = |B| := by rw [hBk]
  have hWC : |p₁| * |p₂| ≤ |C| := by
    have : |W| ≤ |C| := by
      calc |W| ≤ |W| * |k| := le_mul_of_one_le_right (abs_nonneg W) hk_abs
        _ = |W * k| := (abs_mul W k).symm
        _ = |C| := by rw [hCk]
    rwa [show |W| = |p₁| * |p₂| from abs_mul p₁ p₂] at this
  have h1 : (ratHeight r₁ : ℤ) = max |p₁| q₁ := by
    simp only [ratHeight, p₁, q₁]
    rw [Nat.cast_max, Int.natCast_natAbs]
  have h2 : (ratHeight r₂ : ℤ) = max |p₂| q₂ := by
    simp only [ratHeight, p₂, q₂]
    rw [Nat.cast_max, Int.natCast_natAbs]
  rw [h1, h2]
  have hA0 : 0 ≤ |A| := abs_nonneg A
  have hB0 : 0 ≤ |B| := abs_nonneg B
  have hC0 : 0 ≤ |C| := abs_nonneg C
  rcases le_total |p₁| q₁ with hpq₁ | hqp₁ <;> rcases le_total |p₂| q₂ with hpq₂ | hqp₂
  · rw [max_eq_right hpq₁, max_eq_right hpq₂]; linarith
  · rw [max_eq_right hpq₁, max_eq_left hqp₂]
    have htri : |p₂ * q₁| ≤ |V| + |p₁ * q₂| := by
      have : p₂ * q₁ = V - p₁ * q₂ := by simp only [V]; ring
      rw [this]
      exact abs_sub V (p₁ * q₂)
    rw [abs_mul, abs_mul, abs_of_pos hq₁_pos, abs_of_pos hq₂_pos] at htri
    have hsm : |p₁| * q₂ ≤ q₁ * q₂ := mul_le_mul_of_nonneg_right hpq₁ hq₂_pos.le
    have hcomm : q₁ * |p₂| = |p₂| * q₁ := mul_comm _ _
    linarith
  · rw [max_eq_left hqp₁, max_eq_right hpq₂]
    have htri : |p₁ * q₂| ≤ |V| + |p₂ * q₁| := by
      have : p₁ * q₂ = V - p₂ * q₁ := by simp only [V]; ring
      rw [this]
      exact abs_sub V (p₂ * q₁)
    rw [abs_mul, abs_mul, abs_of_pos hq₁_pos, abs_of_pos hq₂_pos] at htri
    have hsm : |p₂| * q₁ ≤ q₂ * q₁ := mul_le_mul_of_nonneg_right hpq₂ hq₁_pos.le
    have hcomm : q₂ * q₁ = q₁ * q₂ := mul_comm _ _
    linarith
  · rw [max_eq_left hqp₁, max_eq_left hqp₂]; linarith

/-- Parallelogram height bound on `E : y² = x³ - 48` for points with distinct `x`-coordinates. -/
lemma ptHeight_parallelogram {x₁ y₁ x₂ y₂ : ℚ}
    {h₁ : E.Nonsingular x₁ y₁} {h₂ : E.Nonsingular x₂ y₂} (hx : x₁ ≠ x₂) :
    ptHeight (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
        WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) *
      ptHeight (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ -
        WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) ≤
      600 * (ptHeight (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁)) ^ 2 *
        (ptHeight (WeierstrassCurve.Affine.Point.some x₂ y₂ h₂)) ^ 2 := by
  have heq₁ : y₁ ^ 2 = x₁ ^ 3 - 48 := (E_nonsingular_iff x₁ y₁).mp h₁
  have heq₂ : y₂ ^ 2 = x₂ ^ 3 - 48 := (E_nonsingular_iff x₂ y₂).mp h₂
  rw [sub_eq_add_neg, E_neg_some h₂]
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx,
    WeierstrassCurve.Affine.Point.add_of_X_ne hx]
  simp only [ptHeight, E_addX, E_slope_ne hx]
  set xp := ((y₁ - y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂
  set xm := ((y₁ - -y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂
  have hdx : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
  have hsum_q : (xp + xm) * (x₁ - x₂) ^ 2 = 2 * x₁ * x₂ * (x₁ + x₂) - 192 := by
    simp only [xp, xm]
    field_simp [hdx]
    linear_combination 2 * heq₁ + 2 * heq₂
  have hprod_q : (xp * xm) * (x₁ - x₂) ^ 2 = x₁ ^ 2 * x₂ ^ 2 + 192 * (x₁ + x₂) := by
    have h4 : (xp * xm) * (x₁ - x₂) ^ 4 =
        (x₁ ^ 2 * x₂ ^ 2 + 192 * (x₁ + x₂)) * (x₁ - x₂) ^ 2 := by
      simp only [xp, xm]
      field_simp [hdx]
      linear_combination
        (y₁ ^ 2 - y₂ ^ 2 + x₁ ^ 3 - x₂ ^ 3 - 2 * (x₁ + x₂) * (x₁ - x₂) ^ 2) * heq₁ +
        (-(y₁ ^ 2 - y₂ ^ 2 + x₁ ^ 3 - x₂ ^ 3) - 2 * (x₁ + x₂) * (x₁ - x₂) ^ 2) * heq₂
    have hdx2 : (x₁ - x₂) ^ 2 ≠ 0 := pow_ne_zero 2 hdx
    apply mul_right_cancel₀ hdx2
    linear_combination h4
  set a₁ : ℤ := x₁.num
  set e₁ : ℤ := (x₁.den : ℤ)
  set a₂ : ℤ := x₂.num
  set e₂ : ℤ := (x₂.den : ℤ)
  have he₁_pos : 0 < e₁ := Nat.cast_pos.mpr x₁.den_pos
  have he₂_pos : 0 < e₂ := Nat.cast_pos.mpr x₂.den_pos
  have he₁_ne : (e₁ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr he₁_pos.ne'
  have he₂_ne : (e₂ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr he₂_pos.ne'
  have hx₁_rat : x₁ = (a₁ : ℚ) / (e₁ : ℚ) := by
    simpa [a₁, e₁] using (Rat.num_div_den x₁).symm
  have hx₂_rat : x₂ = (a₂ : ℚ) / (e₂ : ℚ) := by
    simpa [a₂, e₂] using (Rat.num_div_den x₂).symm
  set A : ℤ := (a₁ * e₂ - a₂ * e₁) ^ 2
  set B : ℤ := 2 * a₁ * a₂ * (a₁ * e₂ + a₂ * e₁) - 192 * e₁ ^ 2 * e₂ ^ 2
  set C : ℤ := a₁ ^ 2 * a₂ ^ 2 + 192 * e₁ * e₂ * (a₁ * e₂ + a₂ * e₁)
  have hA_ne : A ≠ 0 := by
    simp only [A]
    apply pow_ne_zero 2
    intro h0
    apply hx
    rw [hx₁_rat, hx₂_rat, div_eq_div_iff he₁_ne he₂_ne]
    have : (a₁ : ℚ) * (e₂ : ℚ) - (a₂ : ℚ) * (e₁ : ℚ) = 0 := by exact_mod_cast h0
    linarith
  have hA_eq : (A : ℚ) = (x₁ - x₂) ^ 2 * ((e₁ : ℚ) ^ 2 * (e₂ : ℚ) ^ 2) := by
    simp only [A]; rw [hx₁_rat, hx₂_rat]; push_cast; field_simp [he₁_ne, he₂_ne]
  have hsum_int : (xp + xm) * (A : ℚ) = (B : ℚ) := by
    rw [hA_eq, ← mul_assoc, hsum_q]
    simp only [B]; rw [hx₁_rat, hx₂_rat]; push_cast; field_simp [he₁_ne, he₂_ne]
  have hprod_int : (xp * xm) * (A : ℚ) = (C : ℚ) := by
    rw [hA_eq, ← mul_assoc, hprod_q]
    simp only [C]; rw [hx₁_rat, hx₂_rat]; push_cast; field_simp [he₁_ne, he₂_ne]
  have hquad := ratHeight_mul_le_of_quadratic hA_ne hsum_int hprod_int
  set H₁ : ℤ := (ratHeight x₁ : ℤ)
  set H₂ : ℤ := (ratHeight x₂ : ℤ)
  have hH₁_pos : 0 ≤ H₁ := Int.natCast_nonneg _
  have hH₂_pos : 0 ≤ H₂ := Int.natCast_nonneg _
  have ha₁_le : |a₁| ≤ H₁ := by
    simp only [H₁, ratHeight, a₁]
    rw [← Int.natCast_natAbs]
    exact_mod_cast le_max_left x₁.num.natAbs x₁.den
  have he₁_le : |e₁| ≤ H₁ := by
    rw [abs_of_pos he₁_pos]
    simp only [H₁, ratHeight, e₁]
    exact_mod_cast le_max_right x₁.num.natAbs x₁.den
  have ha₂_le : |a₂| ≤ H₂ := by
    simp only [H₂, ratHeight, a₂]
    rw [← Int.natCast_natAbs]
    exact_mod_cast le_max_left x₂.num.natAbs x₂.den
  have he₂_le : |e₂| ≤ H₂ := by
    rw [abs_of_pos he₂_pos]
    simp only [H₂, ratHeight, e₂]
    exact_mod_cast le_max_right x₂.num.natAbs x₂.den
  have hprod_bound : ∀ u v : ℤ, |u| ≤ H₁ → |v| ≤ H₂ → |u * v| ≤ H₁ * H₂ := by
    intro u v hu hv
    rw [abs_mul]
    exact mul_le_mul hu hv (abs_nonneg v) hH₁_pos
  have ha₁e₂ : |a₁ * e₂| ≤ H₁ * H₂ := hprod_bound a₁ e₂ ha₁_le he₂_le
  have ha₂e₁ : |a₂ * e₁| ≤ H₁ * H₂ := by
    rw [mul_comm]; exact hprod_bound e₁ a₂ he₁_le ha₂_le
  have ha₁a₂ : |a₁ * a₂| ≤ H₁ * H₂ := hprod_bound a₁ a₂ ha₁_le ha₂_le
  have he₁e₂ : |e₁ * e₂| ≤ H₁ * H₂ := hprod_bound e₁ e₂ he₁_le he₂_le
  have hA_le : |A| ≤ 4 * H₁ ^ 2 * H₂ ^ 2 := by
    simp only [A, abs_pow]
    have hdiff : |a₁ * e₂ - a₂ * e₁| ≤ 2 * (H₁ * H₂) := by
      have := abs_sub (a₁ * e₂) (a₂ * e₁)
      linarith
    have h0 : 0 ≤ |a₁ * e₂ - a₂ * e₁| := abs_nonneg _
    nlinarith
  have hB_le : |B| ≤ 196 * H₁ ^ 2 * H₂ ^ 2 := by
    simp only [B]
    have hsub := abs_sub (2 * a₁ * a₂ * (a₁ * e₂ + a₂ * e₁)) (192 * e₁ ^ 2 * e₂ ^ 2)
    have h1 : |2 * a₁ * a₂ * (a₁ * e₂ + a₂ * e₁)| ≤ 4 * H₁ ^ 2 * H₂ ^ 2 := by
      have hsum_le : |a₁ * e₂ + a₂ * e₁| ≤ 2 * (H₁ * H₂) := by
        have := abs_add_le (a₁ * e₂) (a₂ * e₁); linarith
      have h2a : |2 * a₁ * a₂| = 2 * |a₁ * a₂| := by
        rw [show 2 * a₁ * a₂ = 2 * (a₁ * a₂) by ring, abs_mul]; norm_num
      rw [abs_mul, h2a]
      have h0 : 0 ≤ H₁ * H₂ := mul_nonneg hH₁_pos hH₂_pos
      nlinarith [abs_nonneg (a₁ * a₂), abs_nonneg (a₁ * e₂ + a₂ * e₁)]
    have h2 : |192 * e₁ ^ 2 * e₂ ^ 2| ≤ 192 * H₁ ^ 2 * H₂ ^ 2 := by
      have hrew : |192 * e₁ ^ 2 * e₂ ^ 2| = 192 * |e₁ * e₂| ^ 2 := by
        rw [show 192 * e₁ ^ 2 * e₂ ^ 2 = 192 * (e₁ * e₂) ^ 2 by ring, abs_mul, abs_pow]
        norm_num
      rw [hrew]
      nlinarith [abs_nonneg (e₁ * e₂)]
    linarith
  have hC_le : |C| ≤ 385 * H₁ ^ 2 * H₂ ^ 2 := by
    simp only [C]
    have hadd := abs_add_le (a₁ ^ 2 * a₂ ^ 2) (192 * e₁ * e₂ * (a₁ * e₂ + a₂ * e₁))
    have h1 : |a₁ ^ 2 * a₂ ^ 2| ≤ H₁ ^ 2 * H₂ ^ 2 := by
      rw [show a₁ ^ 2 * a₂ ^ 2 = (a₁ * a₂) ^ 2 by ring, abs_pow]
      nlinarith [abs_nonneg (a₁ * a₂)]
    have h2 : |192 * e₁ * e₂ * (a₁ * e₂ + a₂ * e₁)| ≤ 384 * H₁ ^ 2 * H₂ ^ 2 := by
      have hsum_le : |a₁ * e₂ + a₂ * e₁| ≤ 2 * (H₁ * H₂) := by
        have := abs_add_le (a₁ * e₂) (a₂ * e₁); linarith
      have h192 : |192 * e₁ * e₂| = 192 * |e₁ * e₂| := by
        rw [show 192 * e₁ * e₂ = 192 * (e₁ * e₂) by ring, abs_mul]; norm_num
      rw [abs_mul, h192]
      have h0 : 0 ≤ H₁ * H₂ := mul_nonneg hH₁_pos hH₂_pos
      nlinarith [abs_nonneg (e₁ * e₂), abs_nonneg (a₁ * e₂ + a₂ * e₁)]
    linarith
  have htot : (ratHeight xp : ℤ) * (ratHeight xm : ℤ) ≤ 600 * H₁ ^ 2 * H₂ ^ 2 := by
    have : 0 ≤ H₁ ^ 2 * H₂ ^ 2 := by positivity
    linarith
  simp only [H₁, H₂] at htot
  exact_mod_cast htot

/-- Quadratic upper bound on the logarithmic height `log H(k • Q0) ≤ (log 500000) * k²`. -/
lemma log_ptHeight_le (k : ℕ) (hk : 1 ≤ k) :
    Real.log (ptHeight (k • Q0) : ℝ) ≤ Real.log 500000 * (k : ℝ) ^ 2 := by
  have hM_pos : 0 < Real.log (500000 : ℝ) := Real.log_pos (by norm_num)
  have hQ0_H : ptHeight Q0 = 28 := by
    simp only [Q0, ptHeight, ratHeight]; norm_num
  have h2Q0_H : ptHeight (2 • Q0) = 9772 := by
    rw [two_Q0_eq]; simp only [ptHeight, ratHeight]; norm_num
  have hstep : ∀ m : ℕ, 2 ≤ m →
      Real.log (ptHeight ((m + 1) • Q0) : ℝ) + Real.log (ptHeight ((m - 1) • Q0) : ℝ) ≤
        2 * Real.log (ptHeight (m • Q0) : ℝ) + Real.log 500000 := by
    intro m hm
    have hm_ne : m • Q0 ≠ 0 := nsmul_Q0_ne_zero (by omega)
    cases hPm : m • Q0 with
    | zero => exact absurd hPm hm_ne
    | some x₁ y₁ h₁ =>
      have hx_ne : x₁ ≠ 28 := by
        intro hx
        have heq₁ : y₁ ^ 2 = x₁ ^ 3 - 48 := (E_nonsingular_iff x₁ y₁).mp h₁
        rw [hx] at heq₁
        have hsq : (y₁ - 148) * (y₁ + 148) = 0 := by linarith
        rcases mul_eq_zero.mp hsq with h0 | h0
        · have hy : y₁ = 148 := by linarith
          have hmeq : m • Q0 = 1 • Q0 := by
            rw [hPm, one_nsmul, Q0]; subst hx; subst hy; rfl
          have := nsmul_Q0_injective hmeq
          omega
        · have hy : y₁ = -148 := by linarith
          have h0' : (m + 1) • Q0 = 0 := by
            rw [succ_nsmul, hPm, Q0]
            apply WeierstrassCurve.Affine.Point.add_of_Y_eq hx
            rw [E_negY]; exact hy
          exact nsmul_Q0_ne_zero (by omega) h0'
      have hpar := ptHeight_parallelogram (h₁ := h₁)
        (h₂ := (E_nonsingular_iff 28 148).mpr (by norm_num)) hx_ne
      have hplus : WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
          WeierstrassCurve.Affine.Point.some 28 148 ((E_nonsingular_iff 28 148).mpr (by norm_num)) =
          (m + 1) • Q0 := by
        rw [← hPm, ← Q0, succ_nsmul]
      have hminus : WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ -
          WeierstrassCurve.Affine.Point.some 28 148 ((E_nonsingular_iff 28 148).mpr (by norm_num)) =
          (m - 1) • Q0 := by
        rw [← hPm, ← Q0]
        apply add_right_cancel (b := Q0)
        rw [sub_add_cancel, ← succ_nsmul, Nat.sub_add_cancel (by omega)]
      rw [hplus, hminus, ← hPm, ← Q0, hQ0_H] at hpar
      have hpar_r : ((ptHeight ((m + 1) • Q0) : ℝ) * (ptHeight ((m - 1) • Q0) : ℝ)) ≤
          (500000 : ℝ) * (ptHeight (m • Q0) : ℝ) ^ 2 := by
        have hnat : ptHeight ((m + 1) • Q0) * ptHeight ((m - 1) • Q0) ≤
            500000 * (ptHeight (m • Q0)) ^ 2 := by
          calc ptHeight ((m + 1) • Q0) * ptHeight ((m - 1) • Q0)
              ≤ 600 * (ptHeight (m • Q0)) ^ 2 * 28 ^ 2 := hpar
            _ = 470400 * (ptHeight (m • Q0)) ^ 2 := by ring
            _ ≤ 500000 * (ptHeight (m • Q0)) ^ 2 := by nlinarith
        exact_mod_cast hnat
      have hp1 : (0 : ℝ) < ptHeight ((m + 1) • Q0) := Nat.cast_pos.mpr (ptHeight_pos _)
      have hp2 : (0 : ℝ) < ptHeight ((m - 1) • Q0) := Nat.cast_pos.mpr (ptHeight_pos _)
      have hpm : (0 : ℝ) < ptHeight (m • Q0) := Nat.cast_pos.mpr (ptHeight_pos _)
      have hlog := Real.log_le_log (mul_pos hp1 hp2) hpar_r
      rw [Real.log_mul hp1.ne' hp2.ne', Real.log_mul (by norm_num) (pow_ne_zero 2 hpm.ne'),
        Real.log_pow] at hlog
      norm_num at hlog
      rw [← hPm]
      linarith
  have hdiff : ∀ j : ℕ, 1 ≤ j →
      Real.log (ptHeight ((j + 1) • Q0) : ℝ) - Real.log (ptHeight (j • Q0) : ℝ) ≤
        (j : ℝ) * Real.log 500000 := by
    intro j hj
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases hj0 : j = 0
      · subst hj0
        simp only [Nat.zero_add, one_nsmul, hQ0_H, h2Q0_H, Nat.cast_one, one_mul]
        norm_num
        have h1 : Real.log (9772 : ℝ) ≤ Real.log 500000 :=
          Real.log_le_log (by norm_num) (by norm_num)
        have h2 : (0 : ℝ) ≤ Real.log (28 : ℝ) := Real.log_nonneg (by norm_num)
        linarith
      · have ih' := ih (by omega)
        have hs := hstep (j + 1) (by omega)
        simp only [Nat.add_sub_cancel] at hs
        push_cast
        linarith
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      simp only [Nat.zero_add, one_nsmul, hQ0_H, Nat.cast_one, one_pow, mul_one]
      norm_num
      exact Real.log_le_log (by norm_num) (by norm_num)
    · have ih' := ih (by omega)
      have hd := hdiff k (by omega)
      push_cast
      nlinarith

/-! ### Section 5: Clearing denominators, Mahler's theorem, and Mordell's theorem -/

/-- Bundled cleared-denominator data for a point `k • Q0 ∈ InA`. -/
structure InAData (k : ℕ) where
  x : ℚ
  y : ℚ
  h : E.Nonsingular x y
  hP : k • Q0 = .some x y h
  D : ℕ
  a : ℕ
  b : ℕ
  hD2 : 2 ≤ D
  hDle : D ≤ 2 * (ratHeight x) ^ 3
  ha : 0 < a
  hb : 0 < b
  hau : (a : ℚ) = (D : ℚ) * uCoord x y
  hbv : (b : ℚ) = (D : ℚ) * vCoord x y

/-- Clear denominators of `(uCoord x y, vCoord x y)` with a denominator `D` bounded by `2 * H(x)³`. -/
lemma clear_denom_inA {x y : ℚ} (heq : y ^ 2 = x ^ 3 - 48) (hy1 : -12 < y) (hy2 : y < 12) :
    ∃ (D a b : ℕ), 2 ≤ D ∧ D ≤ 2 * (ratHeight x) ^ 3 ∧ 0 < a ∧ 0 < b ∧
      (a : ℚ) = (D : ℚ) * uCoord x y ∧ (b : ℚ) = (D : ℚ) * vCoord x y := by
  have hx_pos : 0 < x := x_pos_of_eq heq
  have hxnum_pos : 0 < x.num := Rat.num_pos.mpr hx_pos
  have hxden_pos : 0 < x.den := x.den_pos
  have hyden_pos : 0 < y.den := y.den_pos
  have hdvd : y.den ^ 2 ∣ x.den ^ 3 := by
    have hq : ((y.num : ℚ) / (y.den : ℚ)) ^ 2 = ((x.num : ℚ) / (x.den : ℚ)) ^ 3 - 48 := by
      rwa [Rat.num_div_den, Rat.num_div_den]
    have hx0 : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
    have hy0 : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_nz
    have hmul : (y.num : ℚ) ^ 2 * (x.den : ℚ) ^ 3 =
        ((x.num : ℚ) ^ 3 - 48 * (x.den : ℚ) ^ 3) * (y.den : ℚ) ^ 2 := by
      field_simp [hx0, hy0] at hq
      linarith
    have hint : y.num ^ 2 * (x.den : ℤ) ^ 3 =
        (x.num ^ 3 - 48 * (x.den : ℤ) ^ 3) * (y.den : ℤ) ^ 2 := by exact_mod_cast hmul
    have hdvd_int : (y.den : ℤ) ^ 2 ∣ y.num ^ 2 * (x.den : ℤ) ^ 3 :=
      ⟨x.num ^ 3 - 48 * (x.den : ℤ) ^ 3, by linarith⟩
    have hcop : IsCoprime ((y.den : ℤ) ^ 2) (y.num ^ 2) := by
      have hc : IsCoprime (y.den : ℤ) y.num := by
        rw [Int.isCoprime_iff_gcd_eq_one]
        simpa [Int.gcd] using y.reduced.symm
      exact hc.pow
    have hd_int : (y.den : ℤ) ^ 2 ∣ (x.den : ℤ) ^ 3 := hcop.dvd_of_dvd_mul_left hdvd_int
    exact_mod_cast hd_int
  have hyden_le : y.den ≤ (ratHeight x) ^ 2 := by
    have hle : y.den ^ 2 ≤ x.den ^ 3 := Nat.le_of_dvd (pow_pos hxden_pos 3) hdvd
    have hx_le : x.den ≤ ratHeight x := le_max_right _ _
    have hH : 1 ≤ ratHeight x := ratHeight_pos x
    have h34 : x.den ^ 3 ≤ (ratHeight x) ^ 4 := by
      calc x.den ^ 3 ≤ (ratHeight x) ^ 3 := Nat.pow_le_pow_left hx_le 3
        _ ≤ (ratHeight x) ^ 4 := Nat.pow_le_pow_right hH (by omega)
    have hsq : y.den ^ 2 ≤ ((ratHeight x) ^ 2) ^ 2 := by
      calc y.den ^ 2 ≤ (ratHeight x) ^ 4 := le_trans hle h34
        _ = ((ratHeight x) ^ 2) ^ 2 := by ring
    nlinarith
  set D : ℕ := 2 * x.num.natAbs * y.den
  have hD_ge2 : 2 ≤ D := by
    have h1 : 1 ≤ x.num.natAbs := Int.natAbs_pos.mpr hxnum_pos.ne'
    have hprod : 1 ≤ x.num.natAbs * y.den := Nat.mul_pos h1 hyden_pos
    calc 2 = 2 * 1 := by ring
      _ ≤ 2 * (x.num.natAbs * y.den) := Nat.mul_le_mul_left 2 hprod
      _ = D := by simp only [D]; ring
  have hD_le : D ≤ 2 * (ratHeight x) ^ 3 := by
    have h1 : x.num.natAbs ≤ ratHeight x := le_max_left _ _
    simp only [D]
    calc 2 * x.num.natAbs * y.den
        ≤ 2 * ratHeight x * (ratHeight x) ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2 h1) hyden_le
      _ = 2 * (ratHeight x) ^ 3 := by ring
  have hy_rat : y = (y.num : ℚ) / (y.den : ℚ) := (Rat.num_div_den y).symm
  have hx_rat : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
  have hpos_a_int : 0 < (12 * (y.den : ℤ) + y.num) * (x.den : ℤ) := by
    have hyq : -12 * (y.den : ℚ) < (y.num : ℚ) := by
      rw [hy_rat] at hy1
      exact (lt_div_iff₀ (Nat.cast_pos.mpr hyden_pos)).mp hy1
    have hyi : -12 * (y.den : ℤ) < y.num := by exact_mod_cast hyq
    exact mul_pos (by linarith) (Nat.cast_pos.mpr hxden_pos)
  have hpos_b_int : 0 < (12 * (y.den : ℤ) - y.num) * (x.den : ℤ) := by
    have hyq : (y.num : ℚ) < 12 * (y.den : ℚ) := by
      rw [hy_rat] at hy2
      exact (div_lt_iff₀ (Nat.cast_pos.mpr hyden_pos)).mp hy2
    have hyi : y.num < 12 * (y.den : ℤ) := by exact_mod_cast hyq
    exact mul_pos (by linarith) (Nat.cast_pos.mpr hxden_pos)
  set a : ℕ := ((12 * (y.den : ℤ) + y.num) * (x.den : ℤ)).toNat
  set b : ℕ := ((12 * (y.den : ℤ) - y.num) * (x.den : ℤ)).toNat
  have ha_int : (a : ℤ) = (12 * (y.den : ℤ) + y.num) * (x.den : ℤ) :=
    Int.toNat_of_nonneg hpos_a_int.le
  have hb_int : (b : ℤ) = (12 * (y.den : ℤ) - y.num) * (x.den : ℤ) :=
    Int.toNat_of_nonneg hpos_b_int.le
  have ha_pos : 0 < a := by
    have : (0 : ℤ) < (a : ℤ) := by rw [ha_int]; exact hpos_a_int
    exact_mod_cast this
  have hb_pos : 0 < b := by
    have : (0 : ℤ) < (b : ℤ) := by rw [hb_int]; exact hpos_b_int
    exact_mod_cast this
  have ha_cast : (a : ℚ) = (12 * (y.den : ℚ) + (y.num : ℚ)) * (x.den : ℚ) := by
    exact_mod_cast ha_int
  have hb_cast : (b : ℚ) = (12 * (y.den : ℚ) - (y.num : ℚ)) * (x.den : ℚ) := by
    exact_mod_cast hb_int
  have hD_cast : (D : ℚ) = 2 * (x.num : ℚ) * (y.den : ℚ) := by
    have hnat : (x.num.natAbs : ℤ) = x.num := Int.natAbs_of_nonneg hxnum_pos.le
    have hnat_q : (x.num.natAbs : ℚ) = (x.num : ℚ) := by
      rw [← Int.cast_natCast, hnat]
    simp only [D]
    push_cast
    rw [hnat_q]
  have hxnum_ne : (x.num : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hxnum_pos.ne'
  have hxden_ne : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
  have hyden_ne : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_nz
  have hu_eq : uCoord x y = (12 + (y.num : ℚ) / (y.den : ℚ)) / (2 * ((x.num : ℚ) / (x.den : ℚ))) := by
    simp only [uCoord, Rat.num_div_den]
  have hv_eq : vCoord x y = (12 - (y.num : ℚ) / (y.den : ℚ)) / (2 * ((x.num : ℚ) / (x.den : ℚ))) := by
    simp only [vCoord, Rat.num_div_den]
  refine ⟨D, a, b, hD_ge2, hD_le, ha_pos, hb_pos, ?_, ?_⟩
  · rw [ha_cast, hD_cast, hu_eq]
    field_simp [hxnum_ne, hxden_ne, hyden_ne]
  · rw [hb_cast, hD_cast, hv_eq]
    field_simp [hxnum_ne, hxden_ne, hyden_ne]

lemma exists_InAData {k : ℕ} (hk : InA (k • Q0)) : Nonempty (InAData k) := by
  rcases hk with ⟨x, y, h, hP, hy1, hy2⟩
  have heq : y ^ 2 = x ^ 3 - 48 := (E_nonsingular_iff x y).mp h
  obtain ⟨D, a, b, hD2, hDle, ha, hb, hau, hbv⟩ := clear_denom_inA heq hy1 hy2
  exact ⟨⟨x, y, h, hP, D, a, b, hD2, hDle, ha, hb, hau, hbv⟩⟩

/-- Lower bound on `sumRep cubes n` from an injective family of cube-sum representations. -/
lemma card_le_sumRep_cubes {ι : Type*} (S : Finset ι) (n : ℕ) (A B : ι → ℕ)
    (hsum : ∀ i ∈ S, A i ^ 3 + B i ^ 3 = n)
    (hinj : Set.InjOn (fun i => (A i ^ 3, B i ^ 3)) S) :
    S.card ≤ sumRep cubes n := by
  classical
  let f : ι → ℕ × ℕ := fun i => (A i ^ 3, B i ^ 3)
  have hsub : S.image f ⊆ Finset.HasAntidiagonal.antidiagonal n := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
    exact Finset.HasAntidiagonal.mem_antidiagonal.mpr (hsum i hi)
  have hcard : S.card = (S.image f).card := (Finset.card_image_of_injOn hinj).symm
  rw [hcard]
  unfold sumRep sumConv
  calc (S.image f).card
      = ∑ _p ∈ S.image f, (1 : ℕ) := by simp
    _ = ∑ p ∈ S.image f, (Set.indicatorOne cubes p.1 * Set.indicatorOne cubes p.2) := by
        apply Finset.sum_congr rfl
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
        have h1 : A i ^ 3 ∈ cubes := ⟨A i, rfl⟩
        have h2 : B i ^ 3 ∈ cubes := ⟨B i, rfl⟩
        simp [f, Set.indicatorOne, Set.indicator_of_mem h1, Set.indicator_of_mem h2]
    _ ≤ ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
          (Set.indicatorOne cubes p.1 * Set.indicatorOne cubes p.2) :=
        Finset.sum_le_sum_of_subset hsub

/-- Construct `n_K` with at least `K / 7` cube-sum representations and `log n_K ≤ C₄ * K³`. -/
lemma exists_large_cube_rep (K : ℕ) (hK : 14 ≤ K) :
    ∃ n : ℕ, 2 ^ (K / 7) ≤ n ∧
      (K / 7 : ℕ) ≤ sumRep cubes n ∧
      Real.log (n : ℝ) ≤ (Real.log 9 + 3 * Real.log 2 + 9 * Real.log 500000) * (K : ℝ) ^ 3 := by
  classical
  let S := (Finset.Icc 1 K).filter (fun k => InA (k • Q0))
  have hScard : K / 7 ≤ S.card := by
    simpa [S] using card_inA_ge K
  let data : (k : {k // k ∈ S}) → InAData k.1 :=
    fun k => Classical.choice (exists_InAData (Finset.mem_filter.mp k.2).2)
  let L : ℕ := ∏ k ∈ S.attach, (data k).D
  have hL_ge : 2 ^ S.card ≤ L := by
    calc 2 ^ S.card
        = ∏ _k ∈ S.attach, (2 : ℕ) := by simp
      _ ≤ ∏ k ∈ S.attach, (data k).D := Finset.prod_le_prod (fun k _ => (data k).hD2)
  have hL_pos : 0 < L := lt_of_lt_of_le (pow_pos (by norm_num) S.card) hL_ge
  let n : ℕ := 9 * L ^ 3
  have hD_dvd_L : ∀ k ∈ S.attach, (data k).D ∣ L :=
    fun k hk => Finset.dvd_prod_of_mem (fun j => (data j).D) hk
  let Afn : {k // k ∈ S} → ℕ := fun k => (L / (data k).D) * (data k).a
  let Bfn : {k // k ∈ S} → ℕ := fun k => (L / (data k).D) * (data k).b
  have hAq : ∀ k ∈ S.attach, (Afn k : ℚ) = (L : ℚ) * uCoord (data k).x (data k).y := by
    intro k hk
    have hdiv : ((L / (data k).D : ℕ) : ℚ) * ((data k).D : ℚ) = (L : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel (hD_dvd_L k hk)
    simp only [Afn]
    push_cast
    rw [(data k).hau, ← mul_assoc, hdiv]
  have hBq : ∀ k ∈ S.attach, (Bfn k : ℚ) = (L : ℚ) * vCoord (data k).x (data k).y := by
    intro k hk
    have hdiv : ((L / (data k).D : ℕ) : ℚ) * ((data k).D : ℚ) = (L : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel (hD_dvd_L k hk)
    simp only [Bfn]
    push_cast
    rw [(data k).hbv, ← mul_assoc, hdiv]
  have hAB_sum : ∀ k ∈ S.attach, Afn k ^ 3 + Bfn k ^ 3 = n := by
    intro k hk
    have heq : (data k).y ^ 2 = (data k).x ^ 3 - 48 := (E_nonsingular_iff _ _).mp (data k).h
    have hq_sum : (Afn k : ℚ) ^ 3 + (Bfn k : ℚ) ^ 3 = (n : ℚ) := by
      rw [hAq k hk, hBq k hk, mul_pow, mul_pow, ← mul_add, uCoord_cube_add_vCoord_cube heq]
      simp only [n]; push_cast; ring
    exact_mod_cast hq_sum
  have hAB_inj : Set.InjOn (fun k => (Afn k ^ 3, Bfn k ^ 3)) S.attach := by
    intro k₁ hk₁ k₂ hk₂ heq_pair
    have hA3 : Afn k₁ ^ 3 = Afn k₂ ^ 3 := (Prod.mk.inj heq_pair).1
    have hB3 : Bfn k₁ ^ 3 = Bfn k₂ ^ 3 := (Prod.mk.inj heq_pair).2
    have hcube_inj : ∀ u v : ℕ, u ^ 3 = v ^ 3 → u = v := by
      intro u v huv
      rcases lt_trichotomy u v with hlt | rfl | hgt
      · exfalso; exact (Nat.pow_lt_pow_left hlt (by norm_num)).ne huv
      · rfl
      · exfalso; exact (Nat.pow_lt_pow_left hgt (by norm_num)).ne' huv
    have hA_eq : Afn k₁ = Afn k₂ := hcube_inj _ _ hA3
    have hB_eq : Bfn k₁ = Bfn k₂ := hcube_inj _ _ hB3
    have hL_ne : (L : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hL_pos.ne'
    have hu_eq : uCoord (data k₁).x (data k₁).y = uCoord (data k₂).x (data k₂).y := by
      apply mul_left_cancel₀ hL_ne
      rw [← hAq k₁ hk₁, ← hAq k₂ hk₂, hA_eq]
    have hv_eq : vCoord (data k₁).x (data k₁).y = vCoord (data k₂).x (data k₂).y := by
      apply mul_left_cancel₀ hL_ne
      rw [← hBq k₁ hk₁, ← hBq k₂ hk₂, hB_eq]
    obtain ⟨hx_eq, hy_eq⟩ := coords_inj ((E_nonsingular_iff _ _).mp (data k₁).h)
      ((E_nonsingular_iff _ _).mp (data k₂).h) hu_eq hv_eq
    have hP_eq : k₁.1 • Q0 = k₂.1 • Q0 := by
      rw [(data k₁).hP, (data k₂).hP]
      congr 1
    exact Subtype.ext (nsmul_Q0_injective hP_eq)
  have hrep : (K / 7 : ℕ) ≤ sumRep cubes n := by
    have h1 := card_le_sumRep_cubes S.attach n Afn Bfn hAB_sum hAB_inj
    rw [Finset.card_attach] at h1
    exact le_trans hScard h1
  have hn_ge : 2 ^ (K / 7) ≤ n := by
    have h1 : 2 ^ (K / 7) ≤ 2 ^ S.card := Nat.pow_le_pow_right (by norm_num) hScard
    have h2 : L ≤ L ^ 3 := le_self_pow₀ hL_pos (by norm_num)
    simp only [n]
    omega
  have hlogD : ∀ k ∈ S.attach,
      Real.log ((data k).D : ℝ) ≤ Real.log 2 + 3 * Real.log 500000 * (K : ℝ) ^ 2 := by
    intro k _
    have hk_mem : k.1 ∈ Finset.Icc 1 K := (Finset.mem_filter.mp k.2).1
    have hk1 : 1 ≤ k.1 := (Finset.mem_Icc.mp hk_mem).1
    have hkK : k.1 ≤ K := (Finset.mem_Icc.mp hk_mem).2
    have hpt_eq : ptHeight (k.1 • Q0) = ratHeight (data k).x := by
      rw [(data k).hP]; rfl
    have hD_pos_r : (0 : ℝ) < ((data k).D : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) (data k).hD2)
    have hH_pos_r : (0 : ℝ) < (ratHeight (data k).x : ℝ) :=
      Nat.cast_pos.mpr (ratHeight_pos (data k).x)
    have hlog1 : Real.log ((data k).D : ℝ) ≤ Real.log (2 * (ratHeight (data k).x : ℝ) ^ 3) := by
      apply Real.log_le_log hD_pos_r
      exact_mod_cast (data k).hDle
    rw [Real.log_mul (by norm_num) (pow_ne_zero 3 hH_pos_r.ne'), Real.log_pow] at hlog1
    have hlogH := log_ptHeight_le k.1 hk1
    rw [hpt_eq] at hlogH
    have hM_pos : 0 ≤ Real.log 500000 := Real.log_nonneg (by norm_num)
    have hk_le_r : (k.1 : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 := by
      have : (k.1 : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hkK
      nlinarith
    push_cast at hlog1
    nlinarith
  have hlogL : Real.log (L : ℝ) ≤ (K : ℝ) * (Real.log 2 + 3 * Real.log 500000 * (K : ℝ) ^ 2) := by
    have hcast : (L : ℝ) = ∏ k ∈ S.attach, ((data k).D : ℝ) := by simp [L]
    rw [hcast, Real.log_prod (fun k _ =>
      Nat.cast_ne_zero.mpr (lt_of_lt_of_le (by norm_num) (data k).hD2).ne')]
    calc ∑ k ∈ S.attach, Real.log ((data k).D : ℝ)
        ≤ ∑ _k ∈ S.attach, (Real.log 2 + 3 * Real.log 500000 * (K : ℝ) ^ 2) :=
          Finset.sum_le_sum hlogD
      _ = (S.card : ℝ) * (Real.log 2 + 3 * Real.log 500000 * (K : ℝ) ^ 2) := by
          simp only [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
      _ ≤ (K : ℝ) * (Real.log 2 + 3 * Real.log 500000 * (K : ℝ) ^ 2) := by
          have hS_le : S.card ≤ K := by
            calc S.card ≤ (Finset.Icc 1 K).card := Finset.card_filter_le _ _
              _ = K := by simp
          have hpos : 0 ≤ Real.log 2 + 3 * Real.log 500000 * (K : ℝ) ^ 2 := by
            have h1 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
            have h2 : 0 ≤ Real.log 500000 := Real.log_nonneg (by norm_num)
            positivity
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hS_le) hpos
  have hlogn : Real.log (n : ℝ) ≤
      (Real.log 9 + 3 * Real.log 2 + 9 * Real.log 500000) * (K : ℝ) ^ 3 := by
    have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL_pos.ne'
    have hn_cast : (n : ℝ) = 9 * (L : ℝ) ^ 3 := by simp [n]
    rw [hn_cast, Real.log_mul (by norm_num) (pow_ne_zero 3 hL_ne), Real.log_pow]
    push_cast
    have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show 1 ≤ K by omega)
    have hK_le_K3 : (K : ℝ) ≤ (K : ℝ) ^ 3 := by nlinarith
    have h1_le_K3 : (1 : ℝ) ≤ (K : ℝ) ^ 3 := by nlinarith
    have hlog9 : 0 ≤ Real.log 9 := Real.log_nonneg (by norm_num)
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    nlinarith
  exact ⟨n, hn_ge, hrep, hlogn⟩

end CubeSums

namespace variants

open CubeSums

theorem mahler : ∃ C > (0 : ℝ),
    ∃ᶠ (n : ℕ) in atTop, C * (Real.log n) ^ ((1 : ℝ) / 4) ≤ (sumRep cubes n : ℝ) := by
  set C₄ : ℝ := Real.log 9 + 3 * Real.log 2 + 9 * Real.log 500000
  have hC₄_pos : 0 < C₄ := by
    have h1 : 0 < Real.log 9 := Real.log_pos (by norm_num)
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h3 : 0 < Real.log 500000 := Real.log_pos (by norm_num)
    linarith
  set C : ℝ := 1 / (14 * C₄ ^ ((1 : ℝ) / 3))
  have hC_pos : 0 < C := by
    have : 0 < C₄ ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hC₄_pos _
    positivity
  refine ⟨C, hC_pos, ?_⟩
  rw [Filter.frequently_atTop]
  intro N
  let K := max 14 (7 * N)
  have hK14 : 14 ≤ K := le_max_left _ _
  have hKN : N ≤ K / 7 := by
    have : 7 * N ≤ K := le_max_right _ _
    omega
  obtain ⟨n, hn_ge, hrep, hlogn⟩ := exists_large_cube_rep K hK14
  have hn_ge_N : N ≤ n := by
    have h1 : N < 2 ^ N := Nat.lt_two_pow_self
    have h2 : 2 ^ N ≤ 2 ^ (K / 7) := Nat.pow_le_pow_right (by norm_num) hKN
    omega
  have hn_ge_4 : 4 ≤ n := by
    have h2 : 2 ≤ K / 7 := by omega
    have h4 : 2 ^ 2 ≤ 2 ^ (K / 7) := Nat.pow_le_pow_right (by norm_num) h2
    omega
  have hlog_ge1 : 1 ≤ Real.log (n : ℝ) := by
    have he : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hle : Real.exp 1 ≤ (n : ℝ) := le_trans he.le (by exact_mod_cast hn_ge_4)
    have := Real.log_le_log (Real.exp_pos 1) hle
    rwa [Real.log_exp] at this
  have hrpow1 : (Real.log (n : ℝ)) ^ ((1 : ℝ) / 4) ≤ (Real.log (n : ℝ)) ^ ((1 : ℝ) / 3) :=
    Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by norm_num)
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrpow2 : (Real.log (n : ℝ)) ^ ((1 : ℝ) / 3) ≤ C₄ ^ ((1 : ℝ) / 3) * (K : ℝ) := by
    calc (Real.log (n : ℝ)) ^ ((1 : ℝ) / 3)
        ≤ (C₄ * (K : ℝ) ^ 3) ^ ((1 : ℝ) / 3) :=
          Real.rpow_le_rpow (by linarith) hlogn (by norm_num)
      _ = C₄ ^ ((1 : ℝ) / 3) * ((K : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) :=
          Real.mul_rpow hC₄_pos.le (by positivity)
      _ = C₄ ^ ((1 : ℝ) / 3) * (K : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hK_pos.le]
          norm_num
  have hK14_div : (K : ℝ) / 14 ≤ ((K / 7 : ℕ) : ℝ) := by
    have hdiv : K ≤ 7 * (K / 7) + 6 := by omega
    have hdiv_r : (K : ℝ) ≤ 7 * ((K / 7 : ℕ) : ℝ) + 6 := by exact_mod_cast hdiv
    have h14_r : (14 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK14
    linarith
  have hmain : C * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 4) ≤ (sumRep cubes n : ℝ) := by
    have hCr : 0 < C₄ ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hC₄_pos _
    have hmul : C * (C₄ ^ ((1 : ℝ) / 3) * (K : ℝ)) = (K : ℝ) / 14 := by
      simp only [C]
      field_simp [hCr.ne']
    calc C * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 4)
        ≤ C * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 3) :=
          mul_le_mul_of_nonneg_left hrpow1 hC_pos.le
      _ ≤ C * (C₄ ^ ((1 : ℝ) / 3) * (K : ℝ)) :=
          mul_le_mul_of_nonneg_left hrpow2 hC_pos.le
      _ = (K : ℝ) / 14 := hmul
      _ ≤ ((K / 7 : ℕ) : ℝ) := hK14_div
      _ ≤ (sumRep cubes n : ℝ) := by exact_mod_cast hrep
  exact ⟨n, hn_ge_N, hmain⟩

theorem mordell : limsup (fun n : ℕ => (sumRep cubes n : ℕ∞)) atTop = (⊤ : ℕ∞) := by
  obtain ⟨C, hC_pos, hfreq⟩ := mahler
  rw [eq_top_iff]
  refine le_of_forall_lt fun b hb => ?_
  lift b to ℕ using hb.ne_top
  rw [lt_iff_not_ge]
  intro hle
  have hfreq_b : ∃ᶠ (n : ℕ) in atTop, ((b + 1 : ℕ) : ℕ∞) ≤ (sumRep cubes n : ℕ∞) := by
    rw [Filter.frequently_atTop] at hfreq ⊢
    intro N
    let M : ℕ := max N (Nat.ceil (Real.exp (((b + 1 : ℝ) / C) ^ 4)) + 1)
    obtain ⟨n, hnM, hbound⟩ := hfreq M
    refine ⟨n, le_trans (le_max_left _ _) hnM, ?_⟩
    have hn_exp : Real.exp (((b + 1 : ℝ) / C) ^ 4) ≤ (n : ℝ) := by
      have h1 : Nat.ceil (Real.exp (((b + 1 : ℝ) / C) ^ 4)) ≤ n :=
        le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hnM)
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
    have hlog_ge : ((b + 1 : ℝ) / C) ^ 4 ≤ Real.log (n : ℝ) := by
      have := Real.log_le_log (Real.exp_pos _) hn_exp
      rwa [Real.log_exp] at this
    have hbc_nonneg : 0 ≤ (b + 1 : ℝ) / C := by positivity
    have hrpow_ge : (b + 1 : ℝ) / C ≤ (Real.log (n : ℝ)) ^ ((1 : ℝ) / 4) := by
      calc (b + 1 : ℝ) / C
          = (((b + 1 : ℝ) / C) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hbc_nonneg]; norm_num
        _ ≤ (Real.log (n : ℝ)) ^ ((1 : ℝ) / 4) :=
            Real.rpow_le_rpow (by positivity) hlog_ge (by norm_num)
    have hreal : ((b + 1 : ℕ) : ℝ) ≤ (sumRep cubes n : ℝ) := by
      have h1 : (b + 1 : ℝ) = C * ((b + 1 : ℝ) / C) := by field_simp [hC_pos.ne']
      have h2 : (b + 1 : ℝ) ≤ C * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 4) := by
        rw [h1]; exact mul_le_mul_of_nonneg_left hrpow_ge hC_pos.le
      have h3 : (b + 1 : ℝ) ≤ (sumRep cubes n : ℝ) := le_trans h2 hbound
      simpa using h3
    have hnat : b + 1 ≤ sumRep cubes n := by exact_mod_cast hreal
    exact_mod_cast hnat
  have hge : ((b + 1 : ℕ) : ℕ∞) ≤ limsup (fun n : ℕ => (sumRep cubes n : ℕ∞)) atTop :=
    Filter.le_limsup_of_frequently_le hfreq_b
  have hlt : (b : ℕ∞) < ((b + 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.lt_succ_self b
  exact not_lt_of_ge (le_trans hge hle) hlt

end variants

end Erdos829
