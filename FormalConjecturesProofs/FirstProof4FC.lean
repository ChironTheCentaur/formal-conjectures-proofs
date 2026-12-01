module

public import Mathlib.Algebra.Order.Antidiag.Nat
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

set_option autoImplicit false

open Polynomial Finset ENNReal
open scoped Nat

namespace Arxiv.«2602.05192»

variable {F : Type} [Field F]

noncomputable def finiteAdditiveConvolution (n : ℕ) (p q : F[X]) : F[X] :=
  let c := fun k => ∑ ij ∈ antidiagonal (k : ℕ),
      ((n - ij.1)! * (n - ij.2)! : F) / (n ! * (n - k)! : F) *
      p.coeff (n - ij.1) * q.coeff (n - ij.2)
  ∑ k ∈ range (n + 1), c k • X^(n - k)

local notation p " (⊞_"n ")" q:65  => finiteAdditiveConvolution n p q

noncomputable def Φ (p : ℝ[X]) : ℝ≥0∞ :=
  if p.roots.Nodup then
    let roots := p.roots.toFinset
    (∑ i ∈ roots, (∑ j ∈ roots.erase i, 1 / (i - j)) ^ 2).toNNReal
  else
    ⊤

def FourProp (p q : ℝ[X]) (n : ℕ) : Prop :=
    p.degree = n → p.roots.card = n → q.degree = n  → q.roots.card = n → p.Monic → q.Monic →
    1 / Φ p + 1 / Φ q ≤ 1 / Φ (p (⊞_n) q)

/-! ### Helper lemmas for antidiagonals, factoring, and roots -/

private lemma antidiag_0 : antidiagonal (0 : ℕ) = {(0, 0)} := by decide
private lemma antidiag_1 : antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := by decide
private lemma antidiag_2 : antidiagonal (2 : ℕ) = {(0, 2), (1, 1), (2, 0)} := by decide
private lemma antidiag_3 : antidiagonal (3 : ℕ) = {(0, 3), (1, 2), (2, 1), (3, 0)} := by decide

private lemma roots_quadratic_factor (r₁ r₂ : ℝ) :
    ((X - C r₁) * (X - C r₂)).roots = {r₁, r₂} := by
  have h1 : (X - C r₁ : ℝ[X]) ≠ 0 := X_sub_C_ne_zero r₁
  have h2 : (X - C r₂ : ℝ[X]) ≠ 0 := X_sub_C_ne_zero r₂
  rw [roots_mul (mul_ne_zero h1 h2), roots_X_sub_C, roots_X_sub_C]
  rfl

private lemma roots_cubic_factor (r₁ r₂ r₃ : ℝ) :
    ((X - C r₁) * (X - C r₂) * (X - C r₃)).roots = {r₁, r₂, r₃} := by
  have h1 : (X - C r₁ : ℝ[X]) ≠ 0 := X_sub_C_ne_zero r₁
  have h2 : (X - C r₂ : ℝ[X]) ≠ 0 := X_sub_C_ne_zero r₂
  have h3 : (X - C r₃ : ℝ[X]) ≠ 0 := X_sub_C_ne_zero r₃
  rw [roots_mul (mul_ne_zero (mul_ne_zero h1 h2) h3),
      roots_mul (mul_ne_zero h1 h2), roots_X_sub_C, roots_X_sub_C, roots_X_sub_C]
  ext x
  simp

private lemma monic_deg_two_factor {p : ℝ[X]} (hdeg : p.degree = 2)
    (hcard : p.roots.card = 2) (hmonic : p.Monic) :
    ∃ r₁ r₂ : ℝ, p = (X - C r₁) * (X - C r₂) := by
  have hnat : p.natDegree = 2 := natDegree_eq_of_degree_eq_some hdeg
  obtain ⟨r₁, r₂, hr⟩ := Multiset.card_eq_two.mp hcard
  have hp := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmonic (by rw [hcard, hnat])
  rw [hr] at hp
  refine ⟨r₁, r₂, ?_⟩
  simpa using hp.symm

private lemma monic_deg_three_factor {p : ℝ[X]} (hdeg : p.degree = 3)
    (hcard : p.roots.card = 3) (hmonic : p.Monic) :
    ∃ r₁ r₂ r₃ : ℝ, p = (X - C r₁) * (X - C r₂) * (X - C r₃) := by
  have hnat : p.natDegree = 3 := natDegree_eq_of_degree_eq_some hdeg
  obtain ⟨r₁, r₂, r₃, hr⟩ := Multiset.card_eq_three.mp hcard
  have hp := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmonic (by rw [hcard, hnat])
  rw [hr] at hp
  refine ⟨r₁, r₂, r₃, ?_⟩
  simpa [mul_assoc] using hp.symm

/-! ### Degree 2 (`four_2`) -/

private lemma inv_Phi_quadratic (r₁ r₂ : ℝ) :
    1 / Φ ((X - C r₁) * (X - C r₂)) = ENNReal.ofReal ((r₁ - r₂) ^ 2 / 2) := by
  set p : ℝ[X] := (X - C r₁) * (X - C r₂)
  have hroots : p.roots = {r₁, r₂} := roots_quadratic_factor r₁ r₂
  by_cases h : r₁ = r₂
  · subst h
    have hnd : ¬ p.roots.Nodup := by
      rw [hroots]
      simp
    simp [Φ, hnd]
  · have hnd : p.roots.Nodup := by
      rw [hroots]
      simp [h]
    have hfin : p.roots.toFinset = {r₁, r₂} := by
      rw [hroots]
      ext x
      simp
    have h12 : r₁ - r₂ ≠ 0 := sub_ne_zero.mpr h
    have h21 : r₂ - r₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    have hsum :
        ∑ i ∈ p.roots.toFinset, (∑ j ∈ p.roots.toFinset.erase i, 1 / (i - j)) ^ 2 =
          2 / (r₁ - r₂) ^ 2 := by
      rw [hfin, Finset.sum_pair h]
      have he1 : ({r₁, r₂} : Finset ℝ).erase r₁ = {r₂} := by
        ext x
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨hx1, hx⟩ => hx.resolve_left hx1, fun hx => ⟨hx ▸ Ne.symm h, Or.inr hx⟩⟩
      have he2 : ({r₁, r₂} : Finset ℝ).erase r₂ = {r₁} := by
        ext x
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨hx2, hx⟩ => hx.resolve_right hx2, fun hx => ⟨hx ▸ h, Or.inl hx⟩⟩
      rw [he1, he2, Finset.sum_singleton, Finset.sum_singleton]
      field_simp
      ring
    have hpos : 0 < 2 / (r₁ - r₂) ^ 2 := by positivity
    have hPhi : Φ p = ENNReal.ofReal (2 / (r₁ - r₂) ^ 2) := by
      simp only [Φ, hnd, ↓reduceIte, hsum]
      rfl
    rw [hPhi, one_div, ← ENNReal.ofReal_inv_of_pos hpos]
    congr 1
    field_simp

private lemma coeff_quad (b c : ℝ) :
    (X ^ 2 + C b * X + C c : ℝ[X]).coeff 2 = 1 ∧
    (X ^ 2 + C b * X + C c : ℝ[X]).coeff 1 = b ∧
    (X ^ 2 + C b * X + C c : ℝ[X]).coeff 0 = c := by
  refine ⟨?_, ?_, ?_⟩ <;> simp

private lemma conv2_quadratic (b₁ c₁ b₂ c₂ : ℝ) :
    (X ^ 2 + C b₁ * X + C c₁) (⊞_2) (X ^ 2 + C b₂ * X + C c₂) =
      X ^ 2 + C (b₁ + b₂) * X + C (c₁ + b₁ * b₂ / 2 + c₂) := by
  obtain ⟨hp2, hp1, hp0⟩ := coeff_quad b₁ c₁
  obtain ⟨hq2, hq1, hq0⟩ := coeff_quad b₂ c₂
  unfold finiteAdditiveConvolution
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add]
  simp only [antidiag_0, antidiag_1, antidiag_2, smul_eq_C_mul]
  rw [Finset.sum_singleton,
      Finset.sum_pair (by decide : (0, 1) ≠ (1, 0)),
      Finset.sum_insert (by decide : (0, 2) ∉ ({(1, 1), (2, 0)} : Finset (ℕ × ℕ))),
      Finset.sum_pair (by decide : (1, 1) ≠ (2, 0))]
  simp only [Nat.sub_zero, Nat.sub_self, Nat.reduceSub, hp2, hp1, hp0, hq2, hq1, hq0,
    pow_zero, pow_one, mul_one]
  congr 1
  · congr 1
    · have h0 : ((2 ! : ℝ) * (2 ! : ℝ) / ((2 ! : ℝ) * (2 ! : ℝ))) = 1 := by
        norm_num [Nat.factorial]
      rw [h0, map_one, one_mul]
    · congr 2
      norm_num [Nat.factorial]
      ring
  · congr 1
    norm_num [Nat.factorial]
    ring

theorem four_2 : ∀ (p q : ℝ[X]), FourProp p q 2 := by
  intro p q hpdeg hproots hqdeg hqroots hpmonic hqmonic
  obtain ⟨r₁, r₂, hp⟩ := monic_deg_two_factor hpdeg hproots hpmonic
  obtain ⟨s₁, s₂, hq⟩ := monic_deg_two_factor hqdeg hqroots hqmonic
  have hp_exp : p = X ^ 2 + C (-(r₁ + r₂)) * X + C (r₁ * r₂) := by
    rw [hp]
    simp only [C_neg, C_add, C_mul]
    ring
  have hq_exp : q = X ^ 2 + C (-(s₁ + s₂)) * X + C (s₁ * s₂) := by
    rw [hq]
    simp only [C_neg, C_add, C_mul]
    ring
  set B : ℝ := -(r₁ + r₂) + -(s₁ + s₂)
  set C' : ℝ := r₁ * r₂ + -(r₁ + r₂) * -(s₁ + s₂) / 2 + s₁ * s₂
  have hconv : p (⊞_2) q = X ^ 2 + C B * X + C C' := by
    rw [hp_exp, hq_exp]
    exact conv2_quadratic (-(r₁ + r₂)) (r₁ * r₂) (-(s₁ + s₂)) (s₁ * s₂)
  set Δ : ℝ := (r₁ - r₂) ^ 2 + (s₁ - s₂) ^ 2
  have hΔ_nonneg : 0 ≤ Δ := by positivity
  have hΔ_eq : B ^ 2 - 4 * C' = Δ := by
    simp only [B, C', Δ]
    ring
  set t₁ : ℝ := (-B + Real.sqrt Δ) / 2
  set t₂ : ℝ := (-B - Real.sqrt Δ) / 2
  have hconv_fac : p (⊞_2) q = (X - C t₁) * (X - C t₂) := by
    rw [hconv]
    have hsq : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔ_nonneg
    have hsum : -(t₁ + t₂) = B := by simp only [t₁, t₂]; ring
    have hprod : t₁ * t₂ = C' := by
      have : t₁ * t₂ = (B ^ 2 - Real.sqrt Δ ^ 2) / 4 := by simp only [t₁, t₂]; ring
      rw [this, hsq]
      linarith [hΔ_eq]
    rw [← hsum, ← hprod]
    simp only [C_neg, C_add, C_mul]
    ring
  have ht_sq : (t₁ - t₂) ^ 2 = Δ := by
    have : t₁ - t₂ = Real.sqrt Δ := by simp only [t₁, t₂]; ring
    rw [this, Real.sq_sqrt hΔ_nonneg]
  rw [hconv_fac, hp, hq, inv_Phi_quadratic, inv_Phi_quadratic, inv_Phi_quadratic, ht_sq]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply le_of_eq
  congr 1
  simp only [Δ]
  ring

/-! ### Degree 3 (`four_3`) -/

private lemma Phi_cubic_of_not_pairwise_ne {r₁ r₂ r₃ : ℝ}
    (h : r₁ = r₂ ∨ r₂ = r₃ ∨ r₃ = r₁) :
    Φ ((X - C r₁) * (X - C r₂) * (X - C r₃)) = ⊤ := by
  have hnd : ¬ ((X - C r₁) * (X - C r₂) * (X - C r₃)).roots.Nodup := by
    rw [roots_cubic_factor]
    rcases h with rfl | rfl | rfl <;> simp
  simp [Φ, hnd]

private lemma Phi_cubic_of_pairwise_ne {r₁ r₂ r₃ : ℝ}
    (h12 : r₁ ≠ r₂) (h23 : r₂ ≠ r₃) (h31 : r₃ ≠ r₁) :
    Φ ((X - C r₁) * (X - C r₂) * (X - C r₃)) =
      ENNReal.ofReal
        ((1 / (r₁ - r₂) + 1 / (r₁ - r₃)) ^ 2 +
         (1 / (r₂ - r₁) + 1 / (r₂ - r₃)) ^ 2 +
         (1 / (r₃ - r₁) + 1 / (r₃ - r₂)) ^ 2) := by
  set p : ℝ[X] := (X - C r₁) * (X - C r₂) * (X - C r₃)
  have hroots : p.roots = {r₁, r₂, r₃} := roots_cubic_factor r₁ r₂ r₃
  have h13 : r₁ ≠ r₃ := Ne.symm h31
  have hnd : p.roots.Nodup := by
    rw [hroots]
    simp [h12, h23, h13]
  have hfin : p.roots.toFinset = {r₁, r₂, r₃} := by
    rw [hroots]
    ext x
    simp
  have he1 : ({r₁, r₂, r₃} : Finset ℝ).erase r₁ = {r₂, r₃} := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hx1, hx⟩ => hx.resolve_left hx1, fun hx => ⟨?_, Or.inr hx⟩⟩
    rintro rfl
    rcases hx with h | h
    · exact h12 h
    · exact h13 h
  have he2 : ({r₁, r₂, r₃} : Finset ℝ).erase r₂ = {r₁, r₃} := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨hx2, rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact (hx2 rfl).elim
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨h12, Or.inl rfl⟩
      · exact ⟨Ne.symm h23, Or.inr (Or.inr rfl)⟩
  have he3 : ({r₁, r₂, r₃} : Finset ℝ).erase r₃ = {r₁, r₂} := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨hx3, rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (hx3 rfl).elim
    · rintro (rfl | rfl)
      · exact ⟨h13, Or.inl rfl⟩
      · exact ⟨h23, Or.inr (Or.inl rfl)⟩
  have hsum :
      ∑ i ∈ p.roots.toFinset, (∑ j ∈ p.roots.toFinset.erase i, 1 / (i - j)) ^ 2 =
        (1 / (r₁ - r₂) + 1 / (r₁ - r₃)) ^ 2 +
        (1 / (r₂ - r₁) + 1 / (r₂ - r₃)) ^ 2 +
        (1 / (r₃ - r₁) + 1 / (r₃ - r₂)) ^ 2 := by
    rw [hfin]
    have hnot1 : r₁ ∉ ({r₂, r₃} : Finset ℝ) := by simp [h12, h13]
    rw [Finset.sum_insert hnot1, Finset.sum_pair h23, he1, he2, he3,
        Finset.sum_pair h23, Finset.sum_pair h13, Finset.sum_pair h12]
    ring
  simp only [Φ, hnd, ↓reduceIte, hsum]
  rfl

private lemma Phi_cubic_translate (r₁ r₂ r₃ a : ℝ) :
    Φ ((X - C (r₁ - a)) * (X - C (r₂ - a)) * (X - C (r₃ - a))) =
      Φ ((X - C r₁) * (X - C r₂) * (X - C r₃)) := by
  by_cases h : r₁ = r₂ ∨ r₂ = r₃ ∨ r₃ = r₁
  · have h' : r₁ - a = r₂ - a ∨ r₂ - a = r₃ - a ∨ r₃ - a = r₁ - a := by
      rcases h with h | h | h
      · exact Or.inl (by rw [h])
      · exact Or.inr (Or.inl (by rw [h]))
      · exact Or.inr (Or.inr (by rw [h]))
    rw [Phi_cubic_of_not_pairwise_ne h', Phi_cubic_of_not_pairwise_ne h]
  · push Not at h
    rcases h with ⟨h12, h23, h31⟩
    have h12' : r₁ - a ≠ r₂ - a := by intro he; exact h12 (by linarith)
    have h23' : r₂ - a ≠ r₃ - a := by intro he; exact h23 (by linarith)
    have h31' : r₃ - a ≠ r₁ - a := by intro he; exact h31 (by linarith)
    rw [Phi_cubic_of_pairwise_ne h12' h23' h31', Phi_cubic_of_pairwise_ne h12 h23 h31]
    congr 1
    ring

private lemma inv_Phi_centered_cubic {r₁ r₂ r₃ A B : ℝ}
    (hsum : r₁ + r₂ + r₃ = 0)
    (hA : A = -(r₁ * r₂ + r₂ * r₃ + r₃ * r₁))
    (hB : B = -(r₁ * r₂ * r₃)) :
    1 / Φ ((X - C r₁) * (X - C r₂) * (X - C r₃)) =
      ENNReal.ofReal ((4 * A ^ 3 - 27 * B ^ 2) / (18 * A ^ 2)) := by
  have hr3 : r₃ = -(r₁ + r₂) := by linarith
  have hΔ : (r₁ - r₂) ^ 2 * (r₂ - r₃) ^ 2 * (r₃ - r₁) ^ 2 = 4 * A ^ 3 - 27 * B ^ 2 := by
    rw [hA, hB, hr3]
    ring
  by_cases h : r₁ = r₂ ∨ r₂ = r₃ ∨ r₃ = r₁
  · rw [Phi_cubic_of_not_pairwise_ne h]
    have hΔ0 : 4 * A ^ 3 - 27 * B ^ 2 = 0 := by
      rw [← hΔ]
      rcases h with rfl | rfl | rfl <;> ring
    simp [hΔ0]
  · push Not at h
    rcases h with ⟨h12, h23, h31⟩
    have h12' : r₁ - r₂ ≠ 0 := sub_ne_zero.mpr h12
    have h21' : r₂ - r₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm h12)
    have h23' : r₂ - r₃ ≠ 0 := sub_ne_zero.mpr h23
    have h32' : r₃ - r₂ ≠ 0 := sub_ne_zero.mpr (Ne.symm h23)
    have h31' : r₃ - r₁ ≠ 0 := sub_ne_zero.mpr h31
    have h13' : r₁ - r₃ ≠ 0 := sub_ne_zero.mpr (Ne.symm h31)
    have hΔ_pos : 0 < 4 * A ^ 3 - 27 * B ^ 2 := by
      rw [← hΔ]
      positivity
    have hA_eq : A = (r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2) / 2 := by
      rw [hA, hr3]
      ring
    have hA_pos : 0 < A := by
      rw [hA_eq]
      nlinarith [sq_pos_of_ne_zero h12', sq_nonneg r₃]
    have halg :
        (1 / (r₁ - r₂) + 1 / (r₁ - r₃)) ^ 2 +
        (1 / (r₂ - r₁) + 1 / (r₂ - r₃)) ^ 2 +
        (1 / (r₃ - r₁) + 1 / (r₃ - r₂)) ^ 2 =
          18 * A ^ 2 / (4 * A ^ 3 - 27 * B ^ 2) := by
      rw [← hΔ]
      field_simp
      rw [hA, hr3]
      ring
    rw [Phi_cubic_of_pairwise_ne h12 h23 h31, halg]
    have hpos : 0 < 18 * A ^ 2 / (4 * A ^ 3 - 27 * B ^ 2) := by positivity
    rw [one_div, ← ENNReal.ofReal_inv_of_pos hpos]
    congr 1
    field_simp

private lemma coeff_cubic (p₂ p₁ p₀ : ℝ) :
    (X ^ 3 + C p₂ * X ^ 2 + C p₁ * X + C p₀ : ℝ[X]).coeff 3 = 1 ∧
    (X ^ 3 + C p₂ * X ^ 2 + C p₁ * X + C p₀ : ℝ[X]).coeff 2 = p₂ ∧
    (X ^ 3 + C p₂ * X ^ 2 + C p₁ * X + C p₀ : ℝ[X]).coeff 1 = p₁ ∧
    (X ^ 3 + C p₂ * X ^ 2 + C p₁ * X + C p₀ : ℝ[X]).coeff 0 = p₀ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp

private lemma conv3_cubic (p₂ p₁ p₀ q₂ q₁ q₀ : ℝ) :
    (X ^ 3 + C p₂ * X ^ 2 + C p₁ * X + C p₀) (⊞_3)
      (X ^ 3 + C q₂ * X ^ 2 + C q₁ * X + C q₀) =
      X ^ 3 + C (p₂ + q₂) * X ^ 2 + C (p₁ + 2 / 3 * p₂ * q₂ + q₁) * X +
        C (p₀ + 1 / 3 * p₂ * q₁ + 1 / 3 * p₁ * q₂ + q₀) := by
  obtain ⟨hp3, hp2, hp1, hp0⟩ := coeff_cubic p₂ p₁ p₀
  obtain ⟨hq3, hq2, hq1, hq0⟩ := coeff_cubic q₂ q₁ q₀
  unfold finiteAdditiveConvolution
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  simp only [antidiag_0, antidiag_1, antidiag_2, antidiag_3, smul_eq_C_mul]
  rw [Finset.sum_singleton,
      Finset.sum_pair (by decide : (0, 1) ≠ (1, 0)),
      Finset.sum_insert (by decide : (0, 2) ∉ ({(1, 1), (2, 0)} : Finset (ℕ × ℕ))),
      Finset.sum_pair (by decide : (1, 1) ≠ (2, 0)),
      Finset.sum_insert (by decide : (0, 3) ∉ ({(1, 2), (2, 1), (3, 0)} : Finset (ℕ × ℕ))),
      Finset.sum_insert (by decide : (1, 2) ∉ ({(2, 1), (3, 0)} : Finset (ℕ × ℕ))),
      Finset.sum_pair (by decide : (2, 1) ≠ (3, 0))]
  simp only [Nat.sub_zero, Nat.sub_self, Nat.reduceSub, hp3, hp2, hp1, hp0, hq3, hq2, hq1, hq0,
    pow_zero, pow_one, mul_one]
  congr 1
  · congr 1
    · congr 1
      · have h0 : ((3 ! : ℝ) * (3 ! : ℝ) / ((3 ! : ℝ) * (3 ! : ℝ))) = 1 := by
          norm_num [Nat.factorial]
        rw [h0, map_one, one_mul]
      · congr 2
        norm_num [Nat.factorial]
        ring
    · congr 2
      norm_num [Nat.factorial]
      ring
  · congr 1
    norm_num [Nat.factorial]
    ring

private lemma cubic_comp_X_add_C (p₂ p₁ p₀ a : ℝ) :
    (X ^ 3 + C p₂ * X ^ 2 + C p₁ * X + C p₀).comp (X + C a) =
      X ^ 3 + C (p₂ + 3 * a) * X ^ 2 + C (p₁ + 2 * p₂ * a + 3 * a ^ 2) * X +
        C (p₀ + p₁ * a + p₂ * a ^ 2 + a ^ 3) := by
  simp only [add_comp, mul_comp, pow_comp, X_comp, C_comp, C_add, C_mul, C_pow, C_ofNat]
  ring

private lemma conv3_comp_translate (p₂ p₁ p₀ q₂ q₁ q₀ a b : ℝ) :
    ((X ^ 3 + C p₂ * X ^ 2 + C p₁ * X + C p₀) (⊞_3)
      (X ^ 3 + C q₂ * X ^ 2 + C q₁ * X + C q₀)).comp (X + C (a + b)) =
      ((X ^ 3 + C p₂ * X ^ 2 + C p₁ * X + C p₀).comp (X + C a)) (⊞_3)
        ((X ^ 3 + C q₂ * X ^ 2 + C q₁ * X + C q₀).comp (X + C b)) := by
  rw [conv3_cubic, cubic_comp_X_add_C, cubic_comp_X_add_C, cubic_comp_X_add_C, conv3_cubic]
  congr 1
  · congr 1
    · congr 1
      congr 1
      congr 1
      ring
    · congr 1
      congr 1
      ring
  · congr 1
    ring

private lemma centered_cubic_coeffs {M N u₁ u₂ u₃ : ℝ}
    (h : X ^ 3 - C M * X + C N = (X - C u₁) * (X - C u₂) * (X - C u₃)) :
    u₁ + u₂ + u₃ = 0 ∧ M = -(u₁ * u₂ + u₂ * u₃ + u₃ * u₁) ∧ N = -(u₁ * u₂ * u₃) := by
  have h_lhs : X ^ 3 - C M * X + C N = X ^ 3 + C 0 * X ^ 2 + C (-M) * X + C N := by
    simp only [C_0, zero_mul, add_zero, C_neg]
    ring
  have h_rhs :
      (X - C u₁) * (X - C u₂) * (X - C u₃) =
        X ^ 3 + C (-(u₁ + u₂ + u₃)) * X ^ 2 +
          C (u₁ * u₂ + u₂ * u₃ + u₃ * u₁) * X + C (-(u₁ * u₂ * u₃)) := by
    simp only [C_neg, C_add, C_mul]
    ring
  rw [h_lhs, h_rhs] at h
  have h2 := congr_arg (fun f : ℝ[X] => f.coeff 2) h
  have h1 := congr_arg (fun f : ℝ[X] => f.coeff 1) h
  have h0 := congr_arg (fun f : ℝ[X] => f.coeff 0) h
  rw [(coeff_cubic 0 (-M) N).2.1, (coeff_cubic _ _ _).2.1] at h2
  rw [(coeff_cubic 0 (-M) N).2.2.1, (coeff_cubic _ _ _).2.2.1] at h1
  rw [(coeff_cubic 0 (-M) N).2.2.2, (coeff_cubic _ _ _).2.2.2] at h0
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma centered_cubic_three_roots {M N : ℝ}
    (hM : 0 < M) (hΔ : 0 < 4 * M ^ 3 - 27 * N ^ 2) :
    ∃ u₁ u₂ u₃ : ℝ, u₁ < u₂ ∧ u₂ < u₃ ∧
      X ^ 3 - C M * X + C N = (X - C u₁) * (X - C u₂) * (X - C u₃) := by
  set R : ℝ[X] := X ^ 3 - C M * X + C N
  set t : ℝ := Real.sqrt (M / 3)
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (by linarith)
  have ht_sq : t ^ 2 = M / 3 := Real.sq_sqrt (by linarith)
  have hMt_pos : 0 < 2 / 3 * M * t := by positivity
  have hN_bound : N ^ 2 < (2 / 3 * M * t) ^ 2 := by
    have : (2 / 3 * M * t) ^ 2 = 4 / 9 * M ^ 2 * t ^ 2 := by ring
    rw [this, ht_sq]
    linarith
  have hR_neg_t : 0 < R.eval (-t) := by
    have heval : R.eval (-t) = 2 / 3 * M * t + N := by
      simp only [R, eval_add, eval_sub, eval_pow, eval_mul, eval_X, eval_C]
      have : (-t) ^ 3 = -(t * t ^ 2) := by ring
      rw [this, ht_sq]
      ring
    rw [heval]
    nlinarith
  have hR_t : R.eval t < 0 := by
    have heval : R.eval t = -(2 / 3 * M * t) + N := by
      simp only [R, eval_add, eval_sub, eval_pow, eval_mul, eval_X, eval_C]
      have : t ^ 3 = t * t ^ 2 := by ring
      rw [this, ht_sq]
      ring
    rw [heval]
    nlinarith
  set L : ℝ := M + |N| + t + 2
  have hL_gt_t : t < L := by
    have : 0 ≤ |N| := abs_nonneg N
    linarith
  have hL_gt_M : M < L := by
    have : 0 ≤ |N| := abs_nonneg N
    linarith
  have hL_gt_2 : 2 < L := by
    have : 0 ≤ |N| := abs_nonneg N
    linarith
  have hL_gt_absN : |N| < L := by linarith
  have hR_L : 0 < R.eval L := by
    have heval : R.eval L = L * (L ^ 2 - M) + N := by
      simp only [R, eval_add, eval_sub, eval_pow, eval_mul, eval_X, eval_C]
      ring
    rw [heval]
    have h1 : 1 < L ^ 2 - M := by nlinarith
    have h2 : -|N| ≤ N := neg_abs_le N
    nlinarith
  have hR_neg_L : R.eval (-L) < 0 := by
    have heval : R.eval (-L) = -(L * (L ^ 2 - M)) + N := by
      simp only [R, eval_add, eval_sub, eval_pow, eval_mul, eval_X, eval_C]
      ring
    rw [heval]
    have h1 : 1 < L ^ 2 - M := by nlinarith
    have h2 : N ≤ |N| := le_abs_self N
    nlinarith
  have hcont : Continuous (fun x : ℝ => R.eval x) := R.continuous
  obtain ⟨u₁, hu₁_mem, hu₁_root⟩ :=
    intermediate_value_Ioo (by linarith : -L ≤ -t) hcont.continuousOn ⟨hR_neg_L, hR_neg_t⟩
  obtain ⟨u₂, hu₂_mem, hu₂_root⟩ :=
    intermediate_value_Ioo' (by linarith : -t ≤ t) hcont.continuousOn ⟨hR_t, hR_neg_t⟩
  obtain ⟨u₃, hu₃_mem, hu₃_root⟩ :=
    intermediate_value_Ioo (by linarith : t ≤ L) hcont.continuousOn ⟨hR_t, hR_L⟩
  have hu12 : u₁ < u₂ := lt_trans hu₁_mem.2 hu₂_mem.1
  have hu23 : u₂ < u₃ := lt_trans hu₂_mem.2 hu₃_mem.1
  have hu13 : u₁ < u₃ := lt_trans hu12 hu23
  have hR_natDeg : R.natDegree = 3 := by
    have hsub : (X ^ 3 - C M * X : ℝ[X]).natDegree = 3 := by
      have h1 : (X ^ 3 : ℝ[X]).natDegree = 3 := natDegree_X_pow 3
      have h2 : (C M * X : ℝ[X]).natDegree ≤ 1 := by
        calc (C M * X : ℝ[X]).natDegree
            ≤ (C M : ℝ[X]).natDegree + (X : ℝ[X]).natDegree := natDegree_mul_le
          _ = 0 + 1 := by simp
          _ = 1 := by norm_num
      rw [natDegree_sub_eq_left_of_natDegree_lt (by omega)]
      exact h1
    rw [show R = (X ^ 3 - C M * X) + C N from rfl]
    rw [natDegree_add_eq_left_of_natDegree_lt (by simp [hsub])]
    exact hsub
  have hR_monic : R.Monic := by
    have hsub : (X ^ 3 - C M * X : ℝ[X]).Monic := by
      have h1 : (X ^ 3 : ℝ[X]).Monic := monic_X_pow 3
      have h2 : (C M * X : ℝ[X]).degree < (X ^ 3 : ℝ[X]).degree := by
        calc (C M * X : ℝ[X]).degree
            ≤ (C M : ℝ[X]).degree + (X : ℝ[X]).degree := degree_mul_le _ _
          _ ≤ 0 + 1 := add_le_add degree_C_le (by simp)
          _ < 3 := by decide
          _ = (X ^ 3 : ℝ[X]).degree := by simp
      exact h1.sub_of_left h2
    have hdeg_C : (C N : ℝ[X]).degree < (X ^ 3 - C M * X : ℝ[X]).degree := by
      have hdeg_sub : (X ^ 3 - C M * X : ℝ[X]).degree = 3 := by
        rw [degree_eq_natDegree hsub.ne_zero]
        have h1 : (X ^ 3 : ℝ[X]).natDegree = 3 := natDegree_X_pow 3
        have h2 : (C M * X : ℝ[X]).natDegree ≤ 1 := by
          calc (C M * X : ℝ[X]).natDegree
              ≤ (C M : ℝ[X]).natDegree + (X : ℝ[X]).natDegree := natDegree_mul_le
            _ = 0 + 1 := by simp
            _ = 1 := by norm_num
        rw [natDegree_sub_eq_left_of_natDegree_lt (by omega), h1]
        rfl
      calc (C N : ℝ[X]).degree ≤ 0 := degree_C_le
        _ < 3 := by decide
        _ = (X ^ 3 - C M * X : ℝ[X]).degree := hdeg_sub.symm
    exact hsub.add_of_left hdeg_C
  have hR_ne : R ≠ 0 := hR_monic.ne_zero
  set S : Finset ℝ := {u₁, u₂, u₃}
  have hS_card : S.card = 3 := by
    simp only [S]
    rw [Finset.card_insert_of_notMem, Finset.card_pair (ne_of_lt hu23)]
    simp [ne_of_lt hu12, ne_of_lt hu13]
  have hS_le : S.val ≤ R.roots := by
    rw [Multiset.le_iff_subset S.nodup]
    intro x hx
    simp only [Finset.mem_val, S, Finset.mem_insert, Finset.mem_singleton] at hx
    rw [mem_roots hR_ne, IsRoot]
    rcases hx with rfl | rfl | rfl
    · exact hu₁_root
    · exact hu₂_root
    · exact hu₃_root
  have hcard_le : R.roots.card ≤ 3 := by
    calc R.roots.card ≤ R.natDegree := card_roots' R
      _ = 3 := hR_natDeg
  have hroots_eq : R.roots = S.val :=
    (Multiset.eq_of_le_of_card_le hS_le (by simpa [hS_card] using hcard_le)).symm
  have hcard_eq : R.roots.card = R.natDegree := by
    rw [hroots_eq, hR_natDeg]
    exact hS_card
  have hfac := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hR_monic hcard_eq
  rw [hroots_eq] at hfac
  have hS_val : S.val = {u₁, u₂, u₃} := by
    simp only [S]
    rw [Finset.insert_val_of_notMem (by simp [ne_of_lt hu12, ne_of_lt hu13]),
        Finset.insert_val_of_notMem (by simp [ne_of_lt hu23])]
    rfl
  rw [hS_val] at hfac
  refine ⟨u₁, u₂, u₃, hu12, hu23, ?_⟩
  simpa [R, mul_assoc] using hfac.symm

private lemma cubic_rational_ineq {A B C_q D : ℝ} (hA : 0 < A) (hC : 0 < C_q) :
    (4 * A ^ 3 - 27 * B ^ 2) / (18 * A ^ 2) + (4 * C_q ^ 3 - 27 * D ^ 2) / (18 * C_q ^ 2) ≤
      (4 * (A + C_q) ^ 3 - 27 * (B + D) ^ 2) / (18 * (A + C_q) ^ 2) := by
  rw [← sub_nonneg]
  have hAC : 0 < A + C_q := by linarith
  have hdiff :
      (4 * (A + C_q) ^ 3 - 27 * (B + D) ^ 2) / (18 * (A + C_q) ^ 2) -
        ((4 * A ^ 3 - 27 * B ^ 2) / (18 * A ^ 2) +
          (4 * C_q ^ 3 - 27 * D ^ 2) / (18 * C_q ^ 2)) =
        27 * (C_q ^ 2 * (B * C_q) ^ 2 + A ^ 2 * (D * A) ^ 2 +
          A * C_q * ((B * C_q) ^ 2 + (D * A) ^ 2 + (B * C_q - D * A) ^ 2)) /
          (18 * A ^ 2 * C_q ^ 2 * (A + C_q) ^ 2) := by
    field_simp
    ring
  rw [hdiff]
  positivity

theorem four_3 : ∀ (p q : ℝ[X]), FourProp p q 3 := by
  intro p q hpdeg hproots hqdeg hqroots hpmonic hqmonic
  obtain ⟨r₁, r₂, r₃, hp⟩ := monic_deg_three_factor hpdeg hproots hpmonic
  obtain ⟨s₁, s₂, s₃, hq⟩ := monic_deg_three_factor hqdeg hqroots hqmonic
  set a : ℝ := (r₁ + r₂ + r₃) / 3
  set b : ℝ := (s₁ + s₂ + s₃) / 3
  set x₁ : ℝ := r₁ - a
  set x₂ : ℝ := r₂ - a
  set x₃ : ℝ := r₃ - a
  set y₁ : ℝ := s₁ - b
  set y₂ : ℝ := s₂ - b
  set y₃ : ℝ := s₃ - b
  have hx_sum : x₁ + x₂ + x₃ = 0 := by simp only [x₁, x₂, x₃, a]; ring
  have hy_sum : y₁ + y₂ + y₃ = 0 := by simp only [y₁, y₂, y₃, b]; ring
  set A : ℝ := -(x₁ * x₂ + x₂ * x₃ + x₃ * x₁)
  set B : ℝ := -(x₁ * x₂ * x₃)
  set C_q : ℝ := -(y₁ * y₂ + y₂ * y₃ + y₃ * y₁)
  set D : ℝ := -(y₁ * y₂ * y₃)
  set P : ℝ[X] := (X - C x₁) * (X - C x₂) * (X - C x₃)
  set Q : ℝ[X] := (X - C y₁) * (X - C y₂) * (X - C y₃)
  have hP_std : P = X ^ 3 + C 0 * X ^ 2 + C (-A) * X + C B := by
    have hx3 : x₃ = -(x₁ + x₂) := by linarith
    simp only [P, A, B, hx3, C_0, zero_mul, add_zero, C_neg, C_add, C_mul]
    ring
  have hQ_std : Q = X ^ 3 + C 0 * X ^ 2 + C (-C_q) * X + C D := by
    have hy3 : y₃ = -(y₁ + y₂) := by linarith
    simp only [Q, C_q, D, hy3, C_0, zero_mul, add_zero, C_neg, C_add, C_mul]
    ring
  have hp_std :
      p = X ^ 3 + C (-(r₁ + r₂ + r₃)) * X ^ 2 + C (r₁ * r₂ + r₂ * r₃ + r₃ * r₁) * X +
        C (-(r₁ * r₂ * r₃)) := by
    rw [hp]
    simp only [C_neg, C_add, C_mul]
    ring
  have hq_std :
      q = X ^ 3 + C (-(s₁ + s₂ + s₃)) * X ^ 2 + C (s₁ * s₂ + s₂ * s₃ + s₃ * s₁) * X +
        C (-(s₁ * s₂ * s₃)) := by
    rw [hq]
    simp only [C_neg, C_add, C_mul]
    ring
  have hp_comp : p.comp (X + C a) = P := by
    rw [hp]
    simp only [mul_comp, sub_comp, X_comp, C_comp, P, x₁, x₂, x₃, C_sub]
    ring
  have hq_comp : q.comp (X + C b) = Q := by
    rw [hq]
    simp only [mul_comp, sub_comp, X_comp, C_comp, Q, y₁, y₂, y₃, C_sub]
    ring
  have hr_comp : (p (⊞_3) q).comp (X + C (a + b)) = P (⊞_3) Q := by
    rw [← hp_comp, ← hq_comp, hp_std, hq_std]
    exact conv3_comp_translate _ _ _ _ _ _ a b
  have hPQ_conv : P (⊞_3) Q = X ^ 3 - C (A + C_q) * X + C (B + D) := by
    rw [hP_std, hQ_std, conv3_cubic]
    simp only [add_zero, mul_zero, zero_mul, C_0, C_add, C_neg]
    ring
  have hPhi_p : Φ p = Φ P := by
    rw [hp]
    exact (Phi_cubic_translate r₁ r₂ r₃ a).symm
  have hPhi_q : Φ q = Φ Q := by
    rw [hq]
    exact (Phi_cubic_translate s₁ s₂ s₃ b).symm
  have hinv_P : 1 / Φ P = ENNReal.ofReal ((4 * A ^ 3 - 27 * B ^ 2) / (18 * A ^ 2)) :=
    inv_Phi_centered_cubic hx_sum rfl rfl
  have hinv_Q : 1 / Φ Q = ENNReal.ofReal ((4 * C_q ^ 3 - 27 * D ^ 2) / (18 * C_q ^ 2)) :=
    inv_Phi_centered_cubic hy_sum rfl rfl
  have hA_nonneg : 0 ≤ A := by
    have hx3 : x₃ = -(x₁ + x₂) := by linarith
    have : A = (x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2) / 2 := by
      rw [show A = -(x₁ * x₂ + x₂ * x₃ + x₃ * x₁) from rfl, hx3]
      ring
    rw [this]
    positivity
  have hC_nonneg : 0 ≤ C_q := by
    have hy3 : y₃ = -(y₁ + y₂) := by linarith
    have : C_q = (y₁ ^ 2 + y₂ ^ 2 + y₃ ^ 2) / 2 := by
      rw [show C_q = -(y₁ * y₂ + y₂ * y₃ + y₃ * y₁) from rfl, hy3]
      ring
    rw [this]
    positivity
  have hΔP_nonneg : 0 ≤ 4 * A ^ 3 - 27 * B ^ 2 := by
    have hx3 : x₃ = -(x₁ + x₂) := by linarith
    have : 4 * A ^ 3 - 27 * B ^ 2 = (x₁ - x₂) ^ 2 * (x₂ - x₃) ^ 2 * (x₃ - x₁) ^ 2 := by
      simp only [A, B, hx3]
      ring
    rw [this]
    positivity
  have hΔQ_nonneg : 0 ≤ 4 * C_q ^ 3 - 27 * D ^ 2 := by
    have hy3 : y₃ = -(y₁ + y₂) := by linarith
    have : 4 * C_q ^ 3 - 27 * D ^ 2 = (y₁ - y₂) ^ 2 * (y₂ - y₃) ^ 2 * (y₃ - y₁) ^ 2 := by
      simp only [C_q, D, hy3]
      ring
    rw [this]
    positivity
  have hr_from_comp : p (⊞_3) q = (P (⊞_3) Q).comp (X - C (a + b)) := by
    rw [← hr_comp, comp_assoc]
    have : (X + C (a + b)).comp (X - C (a + b)) = X := by
      simp only [add_comp, X_comp, C_comp]
      ring
    rw [this, comp_X]
  by_cases hA0 : A = 0
  · have hB0 : B = 0 := by
      rw [hA0] at hΔP_nonneg
      nlinarith
    have hP0 : 1 / Φ p = 0 := by rw [hPhi_p, hinv_P, hA0, hB0]; simp
    have hPQ_eq : P (⊞_3) Q = Q := by
      rw [hPQ_conv, hQ_std, hA0, hB0]
      simp only [zero_add, C_0, zero_mul, add_zero, C_neg]
      ring
    have hr_fac :
        p (⊞_3) q = (X - C (y₁ + (a + b))) * (X - C (y₂ + (a + b))) * (X - C (y₃ + (a + b))) := by
      rw [hr_from_comp, hPQ_eq]
      simp only [Q, mul_comp, sub_comp, X_comp, C_comp, C_add]
      ring
    have hPhi_r : Φ (p (⊞_3) q) = Φ Q := by
      rw [hr_fac]
      have htr := Phi_cubic_translate (y₁ + (a + b)) (y₂ + (a + b)) (y₃ + (a + b)) (a + b)
      simpa [Q] using htr.symm
    rw [hP0, zero_add, hPhi_q, hPhi_r]
  · by_cases hC0 : C_q = 0
    · have hD0 : D = 0 := by
        rw [hC0] at hΔQ_nonneg
        nlinarith
      have hQ0 : 1 / Φ q = 0 := by rw [hPhi_q, hinv_Q, hC0, hD0]; simp
      have hPQ_eq : P (⊞_3) Q = P := by
        rw [hPQ_conv, hP_std, hC0, hD0]
        simp only [add_zero, C_0, zero_mul, C_neg]
        ring
      have hr_fac :
          p (⊞_3) q = (X - C (x₁ + (a + b))) * (X - C (x₂ + (a + b))) * (X - C (x₃ + (a + b))) := by
        rw [hr_from_comp, hPQ_eq]
        simp only [P, mul_comp, sub_comp, X_comp, C_comp, C_add]
        ring
      have hPhi_r : Φ (p (⊞_3) q) = Φ P := by
        rw [hr_fac]
        have htr := Phi_cubic_translate (x₁ + (a + b)) (x₂ + (a + b)) (x₃ + (a + b)) (a + b)
        simpa [P] using htr.symm
      rw [hQ0, add_zero, hPhi_p, hPhi_r]
    · have hA_pos : 0 < A := lt_of_le_of_ne hA_nonneg (Ne.symm hA0)
      have hC_pos : 0 < C_q := lt_of_le_of_ne hC_nonneg (Ne.symm hC0)
      by_cases hboth0 : 4 * A ^ 3 - 27 * B ^ 2 = 0 ∧ 4 * C_q ^ 3 - 27 * D ^ 2 = 0
      · rw [hPhi_p, hPhi_q, hinv_P, hinv_Q, hboth0.1, hboth0.2]
        simp
      · have hsum_pos :
            0 < (4 * A ^ 3 - 27 * B ^ 2) / (18 * A ^ 2) +
                (4 * C_q ^ 3 - 27 * D ^ 2) / (18 * C_q ^ 2) := by
          have h1 : 0 ≤ (4 * A ^ 3 - 27 * B ^ 2) / (18 * A ^ 2) := by positivity
          have h2 : 0 ≤ (4 * C_q ^ 3 - 27 * D ^ 2) / (18 * C_q ^ 2) := by positivity
          by_cases hP0 : 4 * A ^ 3 - 27 * B ^ 2 = 0
          · have hQ_pos : 0 < 4 * C_q ^ 3 - 27 * D ^ 2 :=
              lt_of_le_of_ne hΔQ_nonneg (fun h => hboth0 ⟨hP0, h.symm⟩)
            have : 0 < (4 * C_q ^ 3 - 27 * D ^ 2) / (18 * C_q ^ 2) := by positivity
            linarith
          · have hP_pos : 0 < 4 * A ^ 3 - 27 * B ^ 2 :=
              lt_of_le_of_ne hΔP_nonneg (Ne.symm hP0)
            have : 0 < (4 * A ^ 3 - 27 * B ^ 2) / (18 * A ^ 2) := by positivity
            linarith
        have hineq := cubic_rational_ineq (B := B) (D := D) hA_pos hC_pos
        have hR_val_pos : 0 < (4 * (A + C_q) ^ 3 - 27 * (B + D) ^ 2) / (18 * (A + C_q) ^ 2) :=
          lt_of_lt_of_le hsum_pos hineq
        have hAC_pos : 0 < A + C_q := by linarith
        have hΔR_pos : 0 < 4 * (A + C_q) ^ 3 - 27 * (B + D) ^ 2 := by
          have hden : 0 < 18 * (A + C_q) ^ 2 := by positivity
          exact (div_pos_iff_of_pos_right hden).mp hR_val_pos
        obtain ⟨u₁, u₂, u₃, _, _, hR_fac⟩ := centered_cubic_three_roots hAC_pos hΔR_pos
        obtain ⟨hu_sum, hu_A, hu_B⟩ := centered_cubic_coeffs hR_fac
        have hr_fac :
            p (⊞_3) q =
              (X - C (u₁ + (a + b))) * (X - C (u₂ + (a + b))) * (X - C (u₃ + (a + b))) := by
          rw [hr_from_comp, hPQ_conv, hR_fac]
          simp only [mul_comp, sub_comp, X_comp, C_comp, C_add]
          ring
        have hPhi_r : Φ (p (⊞_3) q) = Φ ((X - C u₁) * (X - C u₂) * (X - C u₃)) := by
          rw [hr_fac]
          have htr := Phi_cubic_translate (u₁ + (a + b)) (u₂ + (a + b)) (u₃ + (a + b)) (a + b)
          simpa using htr.symm
        have hinv_r :
            1 / Φ (p (⊞_3) q) =
              ENNReal.ofReal ((4 * (A + C_q) ^ 3 - 27 * (B + D) ^ 2) / (18 * (A + C_q) ^ 2)) := by
          rw [hPhi_r]
          exact inv_Phi_centered_cubic hu_sum hu_A hu_B
        rw [hPhi_p, hPhi_q, hinv_P, hinv_Q, hinv_r]
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal hineq

end Arxiv.«2602.05192»

