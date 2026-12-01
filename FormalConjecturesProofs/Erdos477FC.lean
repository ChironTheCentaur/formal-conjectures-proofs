module

public import Mathlib.Algebra.Polynomial.Eval.SMul
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

open Polynomial Set

namespace Erdos477

private lemma erdos_477_quad_dvd {a b c : ℤ} (ha : a ≠ 0) (hab : a ∣ b) :
    let f : ℤ[X] := a • X ^ 2 + b • X + C c
    ∀ A : Set ℤ, ∃ z, ¬ ∃! p ∈ A ×ˢ (Set.range f.eval), z = p.1 + p.2 := by
  intro f A
  by_contra h
  simp only [not_exists, not_not] at h
  have heval : ∀ n : ℤ, f.eval n = a * n ^ 2 + b * n + c := by
    intro n
    simp [f]
  have huniq : ∀ x₁ ∈ A, ∀ x₂ ∈ A, ∀ m n : ℤ,
      x₁ - x₂ = f.eval m - f.eval n → x₁ = x₂ := by
    intro x₁ hx₁ x₂ hx₂ m n hdiff
    have h1 : (x₁, f.eval n) ∈ A ×ˢ Set.range f.eval ∧
        x₁ + f.eval n = (x₁, f.eval n).1 + (x₁, f.eval n).2 :=
      ⟨⟨hx₁, ⟨n, rfl⟩⟩, rfl⟩
    have h2 : (x₂, f.eval m) ∈ A ×ˢ Set.range f.eval ∧
        x₁ + f.eval n = (x₂, f.eval m).1 + (x₂, f.eval m).2 :=
      ⟨⟨hx₂, ⟨m, rfl⟩⟩, by linarith⟩
    have heq := (h (x₁ + f.eval n)).unique h1 h2
    exact congrArg Prod.fst heq
  rcases hab with ⟨k, hk⟩
  have hdiff4 : ∀ t : ℤ, ∃ m n : ℤ, f.eval m - f.eval n = 4 * a * t := by
    intro t
    rcases Int.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
    · refine ⟨t - r + 1, t - r - 1, ?_⟩
      rw [heval, heval, hk, hr]
      ring
    · refine ⟨2 * t - r, 2 * t - r - 1, ?_⟩
      rw [heval, heval, hk, hr]
      ring
  let M : ℤ := 4 * |a|
  have hM_pos : 0 < M := by
    dsimp [M]
    have : 0 < |a| := abs_pos.mpr ha
    linarith
  have hinj : Set.InjOn (fun x : ℤ => x % M) A := by
    intro x₁ hx₁ x₂ hx₂ hmod
    set q : ℤ := x₁ / M - x₂ / M
    have hsub : x₁ - x₂ = M * q := by
      have h1 := Int.mul_ediv_add_emod x₁ M
      have h2 := Int.mul_ediv_add_emod x₂ M
      dsimp only [q]
      linarith
    have h4a : ∃ t : ℤ, x₁ - x₂ = 4 * a * t := by
      rcases abs_cases a with ⟨habs, _⟩ | ⟨habs, _⟩
      · refine ⟨q, ?_⟩
        dsimp [M] at hsub
        rw [habs] at hsub
        linarith
      · refine ⟨-q, ?_⟩
        dsimp [M] at hsub
        rw [habs] at hsub
        linarith
    rcases h4a with ⟨t, ht⟩
    rcases hdiff4 t with ⟨m, n, hmn⟩
    exact huniq x₁ hx₁ x₂ hx₂ m n (ht.trans hmn.symm)
  have himg_sub : (fun x : ℤ => x % M) '' A ⊆ Set.Ico 0 M := by
    rintro _ ⟨x, _, rfl⟩
    exact ⟨Int.emod_nonneg x (ne_of_gt hM_pos), Int.emod_lt_of_pos x hM_pos⟩
  have hA_fin : A.Finite :=
    Set.Finite.of_finite_image ((Set.finite_Ico 0 M).subset himg_sub) hinj
  rcases lt_or_gt_of_ne ha with ha_neg | ha_pos
  · rcases hA_fin.bddAbove with ⟨U, hU⟩
    rcases (h (U + (c + b ^ 2) + 1)).exists with ⟨p, ⟨hpA, ⟨n, hn⟩⟩, hp_eq⟩
    have hp1 : p.1 ≤ U := hU hpA
    have hp2 : p.2 ≤ c + b ^ 2 := by
      dsimp only at hn
      rw [← hn, heval]
      have hsq1 : 0 ≤ (2 * a * n + b) ^ 2 := sq_nonneg _
      have hsq2 : 0 ≤ b ^ 2 := sq_nonneg _
      have hmul : (-4 * a) * ((c + b ^ 2) - (a * n ^ 2 + b * n + c)) =
          (2 * a * n + b) ^ 2 + (-4 * a - 1) * b ^ 2 := by ring
      nlinarith
    linarith
  · rcases hA_fin.bddBelow with ⟨L, hL⟩
    rcases (h (L + (c - b ^ 2) - 1)).exists with ⟨p, ⟨hpA, ⟨n, hn⟩⟩, hp_eq⟩
    have hp1 : L ≤ p.1 := hL hpA
    have hp2 : c - b ^ 2 ≤ p.2 := by
      dsimp only at hn
      rw [← hn, heval]
      have hsq1 : 0 ≤ (2 * a * n + b) ^ 2 := sq_nonneg _
      have hsq2 : 0 ≤ b ^ 2 := sq_nonneg _
      have hmul : (4 * a) * ((a * n ^ 2 + b * n + c) - (c - b ^ 2)) =
          (2 * a * n + b) ^ 2 + (4 * a - 1) * b ^ 2 := by ring
      nlinarith
    linarith

theorem erdos_477.variants.S_sq :
    letI f := X ^ 2
    ∀ A : Set ℤ, ∃ z, ¬ ∃! a ∈ A ×ˢ (Set.range f.eval), z = a.1 + a.2 := by
  have hf : (1 : ℤ) • (X : ℤ[X]) ^ 2 + (0 : ℤ) • X + C 0 = X ^ 2 := by simp
  have h := erdos_477_quad_dvd (a := 1) (b := 0) (c := 0) one_ne_zero (dvd_zero 1)
  dsimp only at h ⊢
  rwa [hf] at h

theorem erdos_477.variants.degree_two_dvd_condition_b_ne_zero {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a ∣ b) :
    let f := a • X ^ 2 + b • X + C c
    ∀ A : Set ℤ, ∃ z, ¬ ∃! a ∈ A ×ˢ (Set.range f.eval), z = a.1 + a.2 := by
  have _ := hb
  exact erdos_477_quad_dvd ha hab

end Erdos477
