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
public import FormalConjecturesProofs.Green31FC

set_option autoImplicit false

/-!
# Erdős Problem 707: Embedding Sidon Sets in Perfect Difference Sets

Clean-room Lean 4 proofs of all five remaining solved statements from
`FormalConjectures/ErdosProblems/707.lean`:
- `Erdos707.erdos_707.variants.counterexample_prime`
- `Erdos707.erdos_707.variants.counterexample_mian_chowla`
- `Erdos707.erdos_707.variants.counterexample_hall`
- `Erdos707.erdos_707.variants.prime_power`
- `Erdos707.erdos_707.variants.prime`

## Mathematical Overview

Let `B ⊆ ℕ` be a perfect difference set modulo `n > 0`. Then `B` is finite, injects into `ZMod n`
as a finite perfect difference set `D` of size `q + 1` with `n = q ^ 2 + q + 1` (hence `n` is odd).
We establish two elementary structural constraints on `D`:

1. **Odd-order polarity / oval bound**: When `q` is odd, the canonical polarity `x ↦ L_x`
   (`y ∈ L_x ↔ x + y ∈ D`) has absolute point set `O = {x | 2 * x ∈ D}` of size `q + 1`.
   Every absolute line intersects `O` in `1` point, while every non-absolute line carries a
   natural involution whose fixed points are `O ∩ L_k`, forcing `|O ∩ L_k|` to be even.
   Double counting `∑ |O ∩ L_k|` and `∑ |O ∩ L_k|(|O ∩ L_k| - 1)` forces `|O ∩ L_k| ≤ 2` for all
   `k`, hence `|{y ∈ D | 2 * y + s ∈ D}| ≤ 2` for every shift `s : ZMod n`.
2. **Even-order multiplier `2` (Hall 1947)**: When `q ≥ 2` is even, counting triples
   `(a, b, c) ∈ D^3` with `a + b - c = s` in two ways shows `h(s) = |{a ∈ D | 2 * a - s ∈ D}|`
   is odd for every `s : ZMod n`. Double counting `∑ h(s)` and `∑ h(s)^2` forces a unique
   `s₀ : ZMod n` with `h(s₀) = q + 1`, i.e., `2 • D = D + s₀`.

Each of `{1, 2, 4, 8}` (for prime `p`), `{1, 2, 4, 8, 13}`, and `{1, 3, 9, 10, 13}` contains a
3-element subset `T` with `2 • T + s ⊆ A`, contradicting (1) for odd `q`, while for even `q`,
(2) forces impossible divisibilities (`n ∣ 12` or `n ∣ 24`) for `n = q ^ 2 + q + 1 ≥ 21`.
-/

@[expose] public section

/--
A perfect difference set modulo `n` is a set `D` such that the map `(a, b) ↦ a - b` from
`D.offDiag` to `{x : ZMod n | x ≠ 0}` is a bijection.
-/
def IsPerfectDifferenceSet (D : Set ℕ) (n : ℕ) : Prop :=
  D.offDiag.BijOn (fun (a, b) => (a - b : ZMod n)) {x : ZMod n | x ≠ 0}

open Function Set

namespace Erdos707

/-! ### Part 1: Reduction from `IsPerfectDifferenceSet B n` to `Finset (ZMod n)` -/

private def IsFinsetPDS {n : ℕ} [NeZero n] (D : Finset (ZMod n)) : Prop :=
  (∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, ∀ d ∈ D, a ≠ b → a - b = c - d → a = c ∧ b = d) ∧
  (∀ x : ZMod n, x ≠ 0 → ∃ a ∈ D, ∃ b ∈ D, a ≠ b ∧ a - b = x)

private lemma pds_cast_injOn {B : Set ℕ} {n : ℕ} (hB : IsPerfectDifferenceSet B n) :
    B.InjOn (fun a : ℕ => (a : ZMod n)) := by
  intro a ha b hb hab
  by_contra hne
  have hmem : (a, b) ∈ B.offDiag := ⟨ha, hb, hne⟩
  have hnz : ((a : ZMod n) - (b : ZMod n)) ≠ 0 := hB.mapsTo hmem
  exact hnz (sub_eq_zero.mpr hab)

private lemma pds_finite {B : Set ℕ} {n : ℕ} (hn : 0 < n) (hB : IsPerfectDifferenceSet B n) :
    B.Finite := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  exact Set.Finite.of_finite_image (Set.toFinite _) (pds_cast_injOn hB)

private lemma pds_to_finset {B : Set ℕ} {n : ℕ} (hn : 0 < n) (hB : IsPerfectDifferenceSet B n) :
    letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
    ∃ D : Finset (ZMod n),
      IsFinsetPDS D ∧
      (∀ a ∈ B, (a : ZMod n) ∈ D) ∧
      (∀ x ∈ D, ∃ a ∈ B, (a : ZMod n) = x) := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have hfin : B.Finite := pds_finite hn hB
  refine ⟨hfin.toFinset.image (Nat.cast : ℕ → ZMod n), ?_, ?_, ?_⟩
  · constructor
    · intro a ha b hb c hc d hd hab heq
      rw [Finset.mem_image] at ha hb hc hd
      rcases ha with ⟨a', ha', rfl⟩
      rcases hb with ⟨b', hb', rfl⟩
      rcases hc with ⟨c', hc', rfl⟩
      rcases hd with ⟨d', hd', rfl⟩
      rw [Set.Finite.mem_toFinset] at ha' hb' hc' hd'
      have hab' : a' ≠ b' := fun h => hab (by rw [h])
      have hcd' : c' ≠ d' := by
        intro h
        have hsub : (a' : ZMod n) - (b' : ZMod n) = 0 := by rw [heq, h, sub_self]
        exact hab (sub_eq_zero.mp hsub)
      have hpair : (a', b') = (c', d') :=
        hB.injOn ⟨ha', hb', hab'⟩ ⟨hc', hd', hcd'⟩ heq
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩
    · intro x hx
      obtain ⟨⟨a', b'⟩, hab', heq⟩ := hB.surjOn hx
      rcases hab' with ⟨ha', hb', _⟩
      refine ⟨(a' : ZMod n), ?_, (b' : ZMod n), ?_, ?_, heq⟩
      · exact Finset.mem_image.mpr ⟨a', hfin.mem_toFinset.mpr ha', rfl⟩
      · exact Finset.mem_image.mpr ⟨b', hfin.mem_toFinset.mpr hb', rfl⟩
      · intro h
        dsimp only at heq
        exact hx (by rw [← heq, h, sub_self])
  · intro a ha
    exact Finset.mem_image.mpr ⟨a, hfin.mem_toFinset.mpr ha, rfl⟩
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
    exact ⟨a, hfin.mem_toFinset.mp ha, rfl⟩

private lemma offDiag_card_eq_mul_pred {α : Type*} [DecidableEq α] (S : Finset α) :
    S.offDiag.card = S.card * (S.card - 1) := by
  rw [Finset.offDiag_card]
  rcases h : S.card with _ | k
  · simp
  · simp only [Nat.add_sub_cancel]
    ring_nf
    omega

private lemma pds_card_mul_pred {n : ℕ} [NeZero n] {D : Finset (ZMod n)} (hD : IsFinsetPDS D) :
    D.card * (D.card - 1) = n - 1 := by
  have hbij : D.offDiag.card = (Finset.univ.erase (0 : ZMod n)).card := by
    refine Finset.card_bij (fun p _ => p.1 - p.2) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_offDiag] at hp
      rw [Finset.mem_erase]
      exact ⟨sub_ne_zero.mpr hp.2.2, Finset.mem_univ _⟩
    · intro p hp q hq heq
      rw [Finset.mem_offDiag] at hp hq
      have h := hD.1 p.1 hp.1 p.2 hp.2.1 q.1 hq.1 q.2 hq.2.1 hp.2.2 heq
      exact Prod.ext h.1 h.2
    · intro x hx
      rw [Finset.mem_erase] at hx
      obtain ⟨a, ha, b, hb, hab, rfl⟩ := hD.2 x hx.1
      exact ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩, rfl⟩
  rw [offDiag_card_eq_mul_pred] at hbij
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card] at hbij
  exact hbij

private lemma pds_modulus_eq {n : ℕ} [NeZero n] {D : Finset (ZMod n)}
    (hD : IsFinsetPDS D) (hcard : 1 ≤ D.card) :
    n = (D.card - 1) ^ 2 + (D.card - 1) + 1 := by
  have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hmul := pds_card_mul_pred hD
  set q := D.card - 1
  have hDq : D.card = q + 1 := by omega
  rw [hDq] at hmul
  rw [← Nat.sub_add_cancel hn_pos, ← hmul]
  ring

private lemma pds_modulus_odd {n : ℕ} [NeZero n] {D : Finset (ZMod n)}
    (hD : IsFinsetPDS D) (hcard : 1 ≤ D.card) : Odd n := by
  have hn := pds_modulus_eq hD hcard
  set q := D.card - 1
  rcases Nat.even_or_odd q with ⟨k, hk⟩ | ⟨k, hk⟩
  · refine ⟨2 * k ^ 2 + k, ?_⟩
    nlinarith
  · refine ⟨2 * k ^ 2 + 3 * k + 1, ?_⟩
    nlinarith

private lemma two_mul_inv2 {n : ℕ} (hn : Odd n) :
    (2 : ZMod n) * (((n + 1) / 2 : ℕ) : ZMod n) = 1 := by
  rcases hn with ⟨m, rfl⟩
  have hdiv : (2 * m + 1 + 1) / 2 = m + 1 := by omega
  rw [hdiv]
  have hcast : (2 : ZMod (2 * m + 1)) * ((m + 1 : ℕ) : ZMod (2 * m + 1)) =
      (((2 * m + 1) + 1 : ℕ) : ZMod (2 * m + 1)) := by
    push_cast
    ring
  rw [hcast, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]

private lemma two_mul_cancel {n : ℕ} (hn : Odd n) {x y : ZMod n}
    (h : (2 : ZMod n) * x = (2 : ZMod n) * y) : x = y := by
  have hinv := two_mul_inv2 hn
  calc x = 1 * x := (one_mul x).symm
    _ = (((n + 1) / 2 : ℕ) : ZMod n) * ((2 : ZMod n) * x) := by
        rw [← mul_assoc, mul_comm _ (2 : ZMod n), hinv]
    _ = (((n + 1) / 2 : ℕ) : ZMod n) * ((2 : ZMod n) * y) := by rw [h]
    _ = 1 * y := by rw [← mul_assoc, mul_comm _ (2 : ZMod n), hinv]
    _ = y := one_mul y

/-! ### Part 2: Involution Parity Lemma -/

private lemma card_mod_two_eq_fixed_of_invol {α : Type*} [DecidableEq α]
    (S : Finset α) (f : α → α)
    (hmaps : ∀ x ∈ S, f x ∈ S) (hinvol : ∀ x ∈ S, f (f x) = x) :
    (S.filter (fun x => f x = x)).card % 2 = S.card % 2 := by
  induction hk : S.card using Nat.strong_induction_on generalizing S with
  | h k ih =>
    by_cases hall : ∀ x ∈ S, f x = x
    · have hfilt : S.filter (fun x => f x = x) = S := Finset.filter_true_of_mem hall
      rw [hfilt, hk]
    · push Not at hall
      obtain ⟨a, ha, hfa⟩ := hall
      set b := f a
      have hb : b ∈ S := hmaps a ha
      have hba : b ≠ a := hfa
      have hfb : f b = a := hinvol a ha
      set S' := (S.erase a).erase b
      have hb_er : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hba, hb⟩
      have hcard' : S'.card + 2 = S.card := by
        have h1 : (S.erase a).card + 1 = S.card := Finset.card_erase_add_one ha
        have h2 : S'.card + 1 = (S.erase a).card := Finset.card_erase_add_one hb_er
        omega
      have hmaps' : ∀ x ∈ S', f x ∈ S' := by
        intro x hx
        have hx1 : x ≠ b := (Finset.mem_erase.mp hx).1
        have hx2 : x ∈ S.erase a := (Finset.mem_erase.mp hx).2
        have hx3 : x ≠ a := (Finset.mem_erase.mp hx2).1
        have hxS : x ∈ S := (Finset.mem_erase.mp hx2).2
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hmaps x hxS⟩⟩
        · intro hfx
          exact hx3 (by rw [← hinvol x hxS, hfx, hfb])
        · intro hfx
          exact hx1 (by rw [← hinvol x hxS, hfx])
      have hinvol' : ∀ x ∈ S', f (f x) = x := by
        intro x hx
        exact hinvol x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
      have hfilt_eq : S'.filter (fun x => f x = x) = S.filter (fun x => f x = x) := by
        ext x
        simp only [Finset.mem_filter, S', Finset.mem_erase]
        constructor
        · rintro ⟨⟨_, _, hxS⟩, hfx⟩
          exact ⟨hxS, hfx⟩
        · rintro ⟨hxS, hfx⟩
          refine ⟨⟨?_, ?_, hxS⟩, hfx⟩
          · intro rfl
            exact hba (by rw [← hfb, hfx])
          · intro rfl
            exact hba hfx
      have hlt : S'.card < k := by omega
      have hrec := ih S'.card hlt S' hmaps' hinvol' rfl
      rw [hfilt_eq] at hrec
      omega

/-! ### Part 3: Odd-Order Polarity / Oval Bound -/

private def pdsAbs {n : ℕ} [NeZero n] (D : Finset (ZMod n)) : Finset (ZMod n) :=
  Finset.univ.filter (fun x => (2 : ZMod n) * x ∈ D)

private def pdsLine {n : ℕ} [NeZero n] (D : Finset (ZMod n)) (k : ZMod n) : Finset (ZMod n) :=
  Finset.univ.filter (fun x => x + k ∈ D)

private lemma mem_pdsAbs {n : ℕ} [NeZero n] {D : Finset (ZMod n)} {x : ZMod n} :
    x ∈ pdsAbs D ↔ (2 : ZMod n) * x ∈ D := by
  simp [pdsAbs]

private lemma mem_pdsLine {n : ℕ} [NeZero n] {D : Finset (ZMod n)} {k x : ZMod n} :
    x ∈ pdsLine D k ↔ x + k ∈ D := by
  simp [pdsLine]

private lemma mem_pdsLine_comm {n : ℕ} [NeZero n] {D : Finset (ZMod n)} {k x : ZMod n} :
    x ∈ pdsLine D k ↔ k ∈ pdsLine D x := by
  simp only [mem_pdsLine, add_comm]

private lemma card_pdsLine {n : ℕ} [NeZero n] (D : Finset (ZMod n)) (k : ZMod n) :
    (pdsLine D k).card = D.card := by
  refine Finset.card_bij (fun x _ => x + k) ?_ ?_ ?_
  · intro x hx
    exact mem_pdsLine.mp hx
  · intro x _ y _ h
    exact add_right_cancel h
  · intro d hd
    refine ⟨d - k, mem_pdsLine.mpr ?_, sub_add_cancel d k⟩
    rwa [sub_add_cancel]

private lemma card_pdsAbs {n : ℕ} [NeZero n] (hn : Odd n) (D : Finset (ZMod n)) :
    (pdsAbs D).card = D.card := by
  refine Finset.card_bij (fun x _ => (2 : ZMod n) * x) ?_ ?_ ?_
  · intro x hx
    exact mem_pdsAbs.mp hx
  · intro x _ y _ h
    exact two_mul_cancel hn h
  · intro d hd
    refine ⟨(((n + 1) / 2 : ℕ) : ZMod n) * d, mem_pdsAbs.mpr ?_, ?_⟩
    · rw [← mul_assoc, two_mul_inv2 hn, one_mul]
      exact hd
    · rw [← mul_assoc, two_mul_inv2 hn, one_mul]

private lemma unique_pdsLine_through {n : ℕ} [NeZero n] {D : Finset (ZMod n)}
    (hD : IsFinsetPDS D) {x y : ZMod n} (hxy : x ≠ y) :
    ∃! k : ZMod n, x ∈ pdsLine D k ∧ y ∈ pdsLine D k := by
  obtain ⟨a, ha, b, hb, _, hab⟩ := hD.2 (x - y) (sub_ne_zero.mpr hxy)
  refine ⟨a - x, ⟨?_, ?_⟩, ?_⟩
  · rw [mem_pdsLine, add_sub_cancel]
    exact ha
  · rw [mem_pdsLine]
    have hEq : y + (a - x) = b := by
      linear_combination hab
    rw [hEq]
    exact hb
  · intro k ⟨hxk, hyk⟩
    rw [mem_pdsLine] at hxk hyk
    have hne : x + k ≠ y + k := fun h => hxy (add_right_cancel h)
    have hdiff : (x + k) - (y + k) = a - b := by
      rw [hab]
      ring
    have hEq := (hD.1 (x + k) hxk (y + k) hyk a ha b hb hne hdiff).1
    linear_combination hEq

private lemma unique_pdsLine_inter {n : ℕ} [NeZero n] {D : Finset (ZMod n)}
    (hD : IsFinsetPDS D) {k₁ k₂ : ZMod n} (hk : k₁ ≠ k₂) :
    ∃! x : ZMod n, x ∈ pdsLine D k₁ ∧ x ∈ pdsLine D k₂ := by
  obtain ⟨x, ⟨hx1, hx2⟩, huniq⟩ := unique_pdsLine_through hD hk
  refine ⟨x, ⟨mem_pdsLine_comm.mp hx1, mem_pdsLine_comm.mp hx2⟩, ?_⟩
  intro y ⟨hy1, hy2⟩
  exact huniq y ⟨mem_pdsLine_comm.mpr hy1, mem_pdsLine_comm.mpr hy2⟩

private lemma pdsAbs_inter_line_of_mem {n : ℕ} [NeZero n] {D : Finset (ZMod n)}
    (hD : IsFinsetPDS D) {k : ZMod n} (hk : k ∈ pdsAbs D) :
    (pdsAbs D ∩ pdsLine D k).card = 1 := by
  have heq : pdsAbs D ∩ pdsLine D k = {k} := by
    ext x
    simp only [Finset.mem_inter, mem_pdsAbs, mem_pdsLine, Finset.mem_singleton]
    constructor
    · rintro ⟨hx2, hxk⟩
      by_contra hne
      have hk2 : (2 : ZMod n) * k ∈ D := mem_pdsAbs.mp hk
      have hne1 : (2 : ZMod n) * x ≠ x + k := by
        intro h
        apply hne
        linear_combination h
      have hdiff : (2 : ZMod n) * x - (x + k) = (x + k) - (2 : ZMod n) * k := by ring
      have h1 := (hD.1 _ hx2 _ hxk _ hxk _ hk2 hne1 hdiff).1
      exact hne (by linear_combination h1)
    · rintro rfl
      have hx2 : (2 : ZMod n) * x ∈ D := mem_pdsAbs.mp hk
      exact ⟨hx2, by rwa [← two_mul]⟩
  rw [heq, Finset.card_singleton]

private lemma even_card_pdsAbs_inter_line_of_not_mem {n : ℕ} [NeZero n] {D : Finset (ZMod n)}
    (hD : IsFinsetPDS D) (hcard_even : Even D.card) {k : ZMod n} (hk : k ∉ pdsAbs D) :
    Even (pdsAbs D ∩ pdsLine D k).card := by
  have hk_not_line : k ∉ pdsLine D k := by
    rw [mem_pdsLine, ← two_mul]
    exact fun h => hk (mem_pdsAbs.mpr h)
  let τ : ZMod n → ZMod n := fun x =>
    if hx : x ∈ pdsLine D k then
      (unique_pdsLine_inter hD (ne_of_mem_of_not_mem hx hk_not_line)).choose
    else x
  have hτ_spec : ∀ x (hx : x ∈ pdsLine D k),
      τ x ∈ pdsLine D x ∧ τ x ∈ pdsLine D k ∧
      ∀ y, y ∈ pdsLine D x ∧ y ∈ pdsLine D k → y = τ x := by
    intro x hx
    simp only [τ, dite_eq_left hx]
    have h := (unique_pdsLine_inter hD (ne_of_mem_of_not_mem hx hk_not_line)).choose_spec
    exact ⟨h.1.1, h.1.2, h.2⟩
  have hmaps : ∀ x ∈ pdsLine D k, τ x ∈ pdsLine D k := fun x hx => (hτ_spec x hx).2.1
  have hinvol : ∀ x ∈ pdsLine D k, τ (τ x) = x := by
    intro x hx
    have hyk : τ x ∈ pdsLine D k := (hτ_spec x hx).2.1
    have hyx : τ x ∈ pdsLine D x := (hτ_spec x hx).1
    have hxy : x ∈ pdsLine D (τ x) := mem_pdsLine_comm.mp hyx
    exact ((hτ_spec (τ x) hyk).2.2 x ⟨hxy, hx⟩).symm
  have hfilt : (pdsLine D k).filter (fun x => τ x = x) = pdsAbs D ∩ pdsLine D k := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_inter, mem_pdsAbs]
    constructor
    · rintro ⟨hxk, hfix⟩
      have hxx : x ∈ pdsLine D x := by
        have h := (hτ_spec x hxk).1
        rwa [hfix] at h
      rw [mem_pdsLine, ← two_mul] at hxx
      exact ⟨hxx, hxk⟩
    · rintro ⟨hx2, hxk⟩
      refine ⟨hxk, ?_⟩
      have hxx : x ∈ pdsLine D x := by
        rw [mem_pdsLine, ← two_mul]
        exact hx2
      exact ((hτ_spec x hxk).2.2 x ⟨hxx, hxk⟩).symm
  have hmod := card_mod_two_eq_fixed_of_invol (pdsLine D k) τ hmaps hinvol
  rw [hfilt, card_pdsLine] at hmod
  rw [Nat.even_iff]
  rw [Nat.even_iff] at hcard_even
  omega

private lemma sum_pdsAbs_inter_line {n : ℕ} [NeZero n] (hn : Odd n) (D : Finset (ZMod n)) :
    ∑ k : ZMod n, (pdsAbs D ∩ pdsLine D k).card = D.card * D.card := by
  have h1 : ∀ k : ZMod n,
      (pdsAbs D ∩ pdsLine D k).card = ∑ x ∈ pdsAbs D, if x ∈ pdsLine D k then 1 else 0 := by
    intro k
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ x : ZMod n,
      (∑ k : ZMod n, if x ∈ pdsLine D k then (1 : ℕ) else 0) = D.card := by
    intro x
    rw [← Finset.card_filter]
    have hset : Finset.univ.filter (fun k => x ∈ pdsLine D k) = pdsLine D x := by
      ext k
      simp [mem_pdsLine_comm]
    rw [hset, card_pdsLine]
  simp_rw [h2]
  rw [Finset.sum_const, smul_eq_mul, card_pdsAbs hn]

private lemma sum_pdsAbs_inter_line_mul_pred {n : ℕ} [NeZero n] (hn : Odd n)
    {D : Finset (ZMod n)} (hD : IsFinsetPDS D) :
    ∑ k : ZMod n, (pdsAbs D ∩ pdsLine D k).card * ((pdsAbs D ∩ pdsLine D k).card - 1) =
      D.card * (D.card - 1) := by
  have h1 : ∀ k : ZMod n,
      (pdsAbs D ∩ pdsLine D k).card * ((pdsAbs D ∩ pdsLine D k).card - 1) =
        ∑ p ∈ (pdsAbs D).offDiag, if p.1 ∈ pdsLine D k ∧ p.2 ∈ pdsLine D k then 1 else 0 := by
    intro k
    rw [← offDiag_card_eq_mul_pred, ← Finset.card_filter]
    congr 1
    ext p
    simp only [Finset.mem_offDiag, Finset.mem_inter, Finset.mem_filter]
    tauto
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ p ∈ (pdsAbs D).offDiag,
      (∑ k : ZMod n, if p.1 ∈ pdsLine D k ∧ p.2 ∈ pdsLine D k then (1 : ℕ) else 0) = 1 := by
    intro p hp
    rw [Finset.mem_offDiag] at hp
    rw [← Finset.card_filter]
    obtain ⟨k₀, hk₀, huniq⟩ := unique_pdsLine_through hD hp.2.2
    have hset : Finset.univ.filter (fun k => p.1 ∈ pdsLine D k ∧ p.2 ∈ pdsLine D k) = {k₀} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hk => huniq k hk, fun hk => hk ▸ hk₀⟩
    rw [hset, Finset.card_singleton]
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_one,
    offDiag_card_eq_mul_pred, card_pdsAbs hn]

private lemma odd_order_pdsAbs_inter_line_le_two {n : ℕ} [NeZero n]
    {D : Finset (ZMod n)} (hD : IsFinsetPDS D) (hcard : 1 ≤ D.card)
    (hodd : Odd (D.card - 1)) :
    ∀ k : ZMod n, (pdsAbs D ∩ pdsLine D k).card ≤ 2 := by
  have hn_odd : Odd n := pds_modulus_odd hD hcard
  have hcard_even : Even D.card := by
    rcases hodd with ⟨m, hm⟩
    exact ⟨m + 1, by omega⟩
  set O := pdsAbs D
  set c : ZMod n → ℕ := fun k => (O ∩ pdsLine D k).card
  have hO_card : O.card = D.card := card_pdsAbs hn_odd D
  have hsum1 : ∑ k : ZMod n, c k = D.card * D.card := sum_pdsAbs_inter_line hn_odd D
  have hsum2 : ∑ k : ZMod n, c k * (c k - 1) = D.card * (D.card - 1) :=
    sum_pdsAbs_inter_line_mul_pred hn_odd hD
  have hO_c : ∀ k ∈ O, c k = 1 := fun k hk => pdsAbs_inter_line_of_mem hD hk
  have hsplit1 : ∑ k ∈ Finset.univ \ O, c k + ∑ k ∈ O, c k = D.card * D.card := by
    rw [Finset.sum_sdiff (Finset.subset_univ O)]
    exact hsum1
  have hsplit2 : ∑ k ∈ Finset.univ \ O, c k * (c k - 1) + ∑ k ∈ O, c k * (c k - 1) =
      D.card * (D.card - 1) := by
    rw [Finset.sum_sdiff (Finset.subset_univ O)]
    exact hsum2
  have hO_sum1 : ∑ k ∈ O, c k = D.card := by
    rw [Finset.sum_congr rfl hO_c, Finset.sum_const, smul_eq_mul, mul_one, hO_card]
  have hO_sum2 : ∑ k ∈ O, c k * (c k - 1) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro k hk
    rw [hO_c k hk]
    rfl
  have hcompl_eq : ∑ k ∈ Finset.univ \ O, c k = ∑ k ∈ Finset.univ \ O, c k * (c k - 1) := by
    rw [hO_sum1] at hsplit1
    rw [hO_sum2, add_zero] at hsplit2
    have hmul : D.card * D.card = D.card * (D.card - 1) + D.card := by
      rcases h : D.card with _ | m
      · simp
      · simp only [Nat.add_sub_cancel]
        ring
    omega
  have hle : ∀ k ∈ Finset.univ \ O, c k ≤ c k * (c k - 1) := by
    intro k hk
    have hk_not : k ∉ O := (Finset.mem_sdiff.mp hk).2
    have hev : Even (c k) := even_card_pdsAbs_inter_line_of_not_mem hD hcard_even hk_not
    rcases hev with ⟨m, hm⟩
    rcases m with _ | m
    · simp [hm]
    · have hge : 1 ≤ c k - 1 := by omega
      calc c k = c k * 1 := (mul_one _).symm
        _ ≤ c k * (c k - 1) := Nat.mul_le_mul_left _ hge
  have heq_all : ∀ k ∈ Finset.univ \ O, c k = c k * (c k - 1) :=
    (Finset.sum_eq_sum_iff_of_le hle).mp hcompl_eq
  intro k
  change c k ≤ 2
  by_cases hk : k ∈ O
  · rw [hO_c k hk]
    omega
  · have hck := heq_all k (Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk⟩)
    by_contra hgt
    push Not at hgt
    have hge2 : 2 ≤ c k - 1 := by omega
    have hstrict : c k < c k * (c k - 1) := by nlinarith
    omega

private lemma odd_order_two_mul_shift_le_two {n : ℕ} [NeZero n]
    {D : Finset (ZMod n)} (hD : IsFinsetPDS D) (hcard : 1 ≤ D.card)
    (hodd : Odd (D.card - 1)) (s : ZMod n) :
    (D.filter (fun y => (2 : ZMod n) * y + s ∈ D)).card ≤ 2 := by
  have hn_odd : Odd n := pds_modulus_odd hD hcard
  set t : ZMod n := (((n + 1) / 2 : ℕ) : ZMod n) * s
  have h2t : (2 : ZMod n) * t = s := by
    simp only [t]
    rw [← mul_assoc, two_mul_inv2 hn_odd, one_mul]
  have hle : (D.filter (fun y => (2 : ZMod n) * y + s ∈ D)).card ≤
      (pdsAbs D ∩ pdsLine D (-t)).card := by
    refine Finset.card_le_card_of_injOn (fun y => y + t) ?_ ?_
    · intro y hy
      rw [Finset.mem_coe, Finset.mem_filter] at hy
      rw [Finset.mem_coe, Finset.mem_inter, mem_pdsAbs, mem_pdsLine]
      constructor
      · have hmul : (2 : ZMod n) * (y + t) = (2 : ZMod n) * y + s := by
          rw [mul_add, h2t]
        rw [hmul]
        exact hy.2
      · rw [add_neg_cancel_right]
        exact hy.1
    · intro x _ y _ h
      exact add_right_cancel h
  exact le_trans hle (odd_order_pdsAbs_inter_line_le_two hD hcard hodd (-t))

/-! ### Part 4: Hall's Multiplier Theorem for `p = 2` (Even Order `q ≥ 2`) -/

private def multCount {n : ℕ} [NeZero n] (D : Finset (ZMod n)) (s : ZMod n) : ℕ :=
  (D.filter (fun a => (2 : ZMod n) * a - s ∈ D)).card

private lemma multCount_mod_two {n : ℕ} [NeZero n] {D : Finset (ZMod n)}
    (hD : IsFinsetPDS D) (hcard : 1 ≤ D.card) (heven : Even (D.card - 1)) (s : ZMod n) :
    multCount D s % 2 = 1 := by
  set S : Finset (ZMod n × ZMod n × ZMod n) :=
    (D ×ˢ (D ×ˢ D)).filter (fun t => t.1 + t.2.1 - t.2.2 = s)
  let swap : ZMod n × ZMod n × ZMod n → ZMod n × ZMod n × ZMod n :=
    fun t => (t.2.1, t.1, t.2.2)
  have hmaps : ∀ t ∈ S, swap t ∈ S := by
    intro t ht
    simp only [S, Finset.mem_filter, Finset.mem_product, swap] at ht ⊢
    refine ⟨⟨ht.1.2.1, ht.1.1, ht.1.2.2⟩, ?_⟩
    rw [add_comm]
    exact ht.2
  have hinvol : ∀ t ∈ S, swap (swap t) = t := by
    intro ⟨a, b, c⟩ _
    rfl
  have hmod := card_mod_two_eq_fixed_of_invol S swap hmaps hinvol
  have hfix : (S.filter (fun t => swap t = t)).card = multCount D s := by
    refine Finset.card_bij (fun t _ => t.1) ?_ ?_ ?_
    · intro ⟨a, b, c⟩ ht
      simp only [S, swap, Finset.mem_filter, Finset.mem_product, Prod.mk.injEq] at ht
      rcases ht with ⟨⟨⟨ha, _, hc⟩, heq⟩, hba, _⟩
      rw [hba] at heq
      rw [Finset.mem_filter]
      refine ⟨ha, ?_⟩
      have hc_eq : (2 : ZMod n) * a - s = c := by linear_combination heq
      rw [hc_eq]
      exact hc
    · intro ⟨a₁, b₁, c₁⟩ h1 ⟨a₂, b₂, c₂⟩ h2 ha
      simp only [S, swap, Finset.mem_filter, Finset.mem_product, Prod.mk.injEq] at h1 h2
      rcases h1 with ⟨⟨_, heq1⟩, hba1, _⟩
      rcases h2 with ⟨⟨_, heq2⟩, hba2, _⟩
      simp only at ha
      subst ha
      rw [hba1] at heq1
      rw [hba2] at heq2
      have hc : c₁ = c₂ := by linear_combination heq2 - heq1
      rw [hba1, hba2, hc]
    · intro a ha
      rw [Finset.mem_filter] at ha
      refine ⟨(a, a, (2 : ZMod n) * a - s), ?_, rfl⟩
      simp only [S, swap, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨⟨ha.1, ha.1, ha.2⟩, by ring⟩, trivial⟩
  have hScard : S.card =
      ∑ a ∈ D, ((D ×ˢ D).filter (fun p => p.1 - p.2 = s - a)).card := by
    have h1 : S.card = ∑ a ∈ D, ∑ b ∈ D, ∑ c ∈ D, if a + b - c = s then 1 else 0 := by
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_product]
    rw [h1]
    refine Finset.sum_congr rfl ?_
    intro a _
    rw [← Finset.sum_product', ← Finset.card_filter]
    congr 1
    ext ⟨b, c⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨hmem, heq⟩
      exact ⟨hmem, by linear_combination heq⟩
    · rintro ⟨hmem, heq⟩
      exact ⟨hmem, by linear_combination heq⟩
  have hinner : ∀ a ∈ D,
      ((D ×ˢ D).filter (fun p => p.1 - p.2 = s - a)).card =
        if a = s then D.card else 1 := by
    intro a _
    split_ifs with has
    · subst has
      rw [sub_self]
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p hp
        exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
      · intro p hp q hq h1
        have hp' := (Finset.mem_filter.mp hp).2
        have hq' := (Finset.mem_filter.mp hq).2
        exact Prod.ext h1 (by linear_combination -hp' + hq' + h1)
      · intro b hb
        refine ⟨(b, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, hb⟩, sub_self b⟩, rfl⟩
    · have hnz : s - a ≠ 0 := sub_ne_zero.mpr (Ne.symm has)
      obtain ⟨b₀, hb₀, c₀, hc₀, hbc, heq₀⟩ := hD.2 (s - a) hnz
      have hset : (D ×ˢ D).filter (fun p => p.1 - p.2 = s - a) = {(b₀, c₀)} := by
        ext ⟨b, c⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hb, hc⟩, heq⟩
          have h1 := hD.1 b₀ hb₀ c₀ hc₀ b hb c hc hbc (heq₀.trans heq.symm)
          exact ⟨h1.1.symm, h1.2.symm⟩
        · rintro ⟨rfl, rfl⟩
          exact ⟨⟨hb₀, hc₀⟩, heq₀⟩
      rw [hset, Finset.card_singleton]
  rw [Finset.sum_congr rfl hinner] at hScard
  rw [hfix] at hmod
  rw [hmod, hScard]
  rcases heven with ⟨m, hm⟩
  by_cases hs : s ∈ D
  · have hsum : (∑ a ∈ D, if a = s then D.card else 1) = D.card + (D.card - 1) := by
      rw [← Finset.add_sum_erase D (fun a => if a = s then D.card else 1) hs]
      simp only [ite_true]
      congr 1
      have hcongr : ∀ a ∈ D.erase s, (if a = s then D.card else 1) = 1 := by
        intro a ha
        exact ite_eq_right_iff.mpr fun h => absurd h (Finset.mem_erase.mp ha).1
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.card_erase_of_mem hs]
    rw [hsum]
    omega
  · have hsum : (∑ a ∈ D, if a = s then D.card else 1) = D.card := by
      have hcongr : ∀ a ∈ D, (if a = s then D.card else 1) = 1 := by
        intro a ha
        exact ite_eq_right_iff.mpr fun h => absurd (h ▸ ha) hs
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul, mul_one]
    rw [hsum]
    omega

private lemma sum_multCount {n : ℕ} [NeZero n] (D : Finset (ZMod n)) :
    ∑ s : ZMod n, multCount D s = D.card * D.card := by
  have h1 : ∀ s : ZMod n,
      multCount D s = ∑ a ∈ D, if (2 : ZMod n) * a - s ∈ D then 1 else 0 := by
    intro s
    rw [multCount, Finset.card_filter]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ a : ZMod n,
      (∑ s : ZMod n, if (2 : ZMod n) * a - s ∈ D then (1 : ℕ) else 0) = D.card := by
    intro a
    rw [← Finset.card_filter]
    refine Finset.card_bij (fun s _ => (2 : ZMod n) * a - s) ?_ ?_ ?_
    · intro s hs
      exact (Finset.mem_filter.mp hs).2
    · intro s₁ _ s₂ _ h
      linear_combination -h
    · intro d hd
      refine ⟨(2 : ZMod n) * a - d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have hEq : (2 : ZMod n) * a - ((2 : ZMod n) * a - d) = d := by ring
        rw [hEq]
        exact hd
      · ring
  simp_rw [h2]
  rw [Finset.sum_const, smul_eq_mul]

private lemma sum_multCount_sq {n : ℕ} [NeZero n] {D : Finset (ZMod n)}
    (hD : IsFinsetPDS D) (hcard : 1 ≤ D.card) :
    ∑ s : ZMod n, multCount D s * multCount D s = D.card * (2 * D.card - 1) := by
  have hn_odd : Odd n := pds_modulus_odd hD hcard
  have h1 : ∀ s : ZMod n,
      multCount D s * multCount D s =
        ∑ a₁ ∈ D, ∑ a₂ ∈ D,
          if (2 : ZMod n) * a₁ - s ∈ D ∧ (2 : ZMod n) * a₂ - s ∈ D then 1 else 0 := by
    intro s
    have hmc : multCount D s = ∑ a ∈ D, if (2 : ZMod n) * a - s ∈ D then 1 else 0 := by
      rw [multCount, Finset.card_filter]
    rw [hmc, Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro a₁ _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro a₂ _
    by_cases h1 : (2 : ZMod n) * a₁ - s ∈ D <;> by_cases h2 : (2 : ZMod n) * a₂ - s ∈ D <;>
      simp [h1, h2]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have hswap : ∀ a₁ ∈ D,
      (∑ s : ZMod n, ∑ a₂ ∈ D,
          if (2 : ZMod n) * a₁ - s ∈ D ∧ (2 : ZMod n) * a₂ - s ∈ D then (1 : ℕ) else 0) =
      ∑ a₂ ∈ D, ∑ s : ZMod n,
          if (2 : ZMod n) * a₁ - s ∈ D ∧ (2 : ZMod n) * a₂ - s ∈ D then (1 : ℕ) else 0 :=
    fun _ _ => Finset.sum_comm
  rw [Finset.sum_congr rfl hswap]
  have hinner : ∀ a₁ ∈ D, ∀ a₂ ∈ D,
      (∑ s : ZMod n,
          if (2 : ZMod n) * a₁ - s ∈ D ∧ (2 : ZMod n) * a₂ - s ∈ D then (1 : ℕ) else 0) =
        if a₁ = a₂ then D.card else 1 := by
    intro a₁ _ a₂ _
    rw [← Finset.card_filter]
    split_ifs with ha
    · subst ha
      refine Finset.card_bij (fun s _ => (2 : ZMod n) * a₁ - s) ?_ ?_ ?_
      · intro s hs
        exact (Finset.mem_filter.mp hs).2.1
      · intro s₁ _ s₂ _ h
        linear_combination -h
      · intro d hd
        refine ⟨(2 : ZMod n) * a₁ - d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
        · have hEq : (2 : ZMod n) * a₁ - ((2 : ZMod n) * a₁ - d) = d := by ring
          rw [hEq]; exact hd
        · have hEq : (2 : ZMod n) * a₁ - ((2 : ZMod n) * a₁ - d) = d := by ring
          rw [hEq]; exact hd
        · ring
    · have hnz : (2 : ZMod n) * (a₁ - a₂) ≠ 0 := by
        intro h
        have h0 : (2 : ZMod n) * (a₁ - a₂) = (2 : ZMod n) * 0 := by rw [h, mul_zero]
        exact ha (sub_eq_zero.mp (two_mul_cancel hn_odd h0))
      obtain ⟨b₁, hb₁, b₂, hb₂, hbne, hbeq⟩ := hD.2 ((2 : ZMod n) * (a₁ - a₂)) hnz
      have hset : Finset.univ.filter
          (fun s : ZMod n => (2 : ZMod n) * a₁ - s ∈ D ∧ (2 : ZMod n) * a₂ - s ∈ D) =
          {(2 : ZMod n) * a₁ - b₁} := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hs1, hs2⟩
          have hdiff : b₁ - b₂ = ((2 : ZMod n) * a₁ - s) - ((2 : ZMod n) * a₂ - s) := by
            rw [hbeq]; ring
          have hEq := (hD.1 b₁ hb₁ b₂ hb₂ _ hs1 _ hs2 hbne hdiff).1
          linear_combination hEq
        · rintro rfl
          refine ⟨?_, ?_⟩
          · have hEq : (2 : ZMod n) * a₁ - ((2 : ZMod n) * a₁ - b₁) = b₁ := by ring
            rw [hEq]; exact hb₁
          · have hEq : (2 : ZMod n) * a₂ - ((2 : ZMod n) * a₁ - b₁) = b₂ := by
              linear_combination hbeq
            rw [hEq]; exact hb₂
      rw [hset, Finset.card_singleton]
  have houter : ∀ a₁ ∈ D,
      (∑ a₂ ∈ D, ∑ s : ZMod n,
          if (2 : ZMod n) * a₁ - s ∈ D ∧ (2 : ZMod n) * a₂ - s ∈ D then (1 : ℕ) else 0) =
        2 * D.card - 1 := by
    intro a₁ ha₁
    rw [Finset.sum_congr rfl (hinner a₁ ha₁)]
    rw [← Finset.add_sum_erase D (fun a₂ => if a₁ = a₂ then D.card else 1) ha₁]
    simp only [ite_true]
    have her : ∑ a₂ ∈ D.erase a₁, (if a₁ = a₂ then D.card else 1) = D.card - 1 := by
      have hcongr : ∀ a₂ ∈ D.erase a₁, (if a₁ = a₂ then D.card else 1) = 1 := by
        intro a₂ ha₂
        exact ite_eq_right_iff.mpr fun h => absurd h.symm (Finset.mem_erase.mp ha₂).1
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.card_erase_of_mem ha₁]
    rw [her]
    omega
  rw [Finset.sum_congr rfl houter, Finset.sum_const, smul_eq_mul]

private lemma hall_multiplier_two {n : ℕ} [NeZero n] {D : Finset (ZMod n)}
    (hD : IsFinsetPDS D) (hq_ge : 2 ≤ D.card - 1) (hq_even : Even (D.card - 1)) :
    ∃ s : ZMod n, ∀ a ∈ D, (2 : ZMod n) * a - s ∈ D := by
  have hcard : 1 ≤ D.card := by omega
  have hn_eq : n = (D.card - 1) ^ 2 + (D.card - 1) + 1 := pds_modulus_eq hD hcard
  rcases hq_even with ⟨m, hm⟩
  have hm_pos : 1 ≤ m := by omega
  have hD_eq : D.card = 2 * m + 1 := by omega
  have hn_m : n = 4 * m ^ 2 + 2 * m + 1 := by
    have hq : D.card - 1 = 2 * m := by omega
    rw [hq] at hn_eq
    nlinarith
  set d : ZMod n → ℕ := fun s => (multCount D s - 1) / 2
  have hh_eq : ∀ s : ZMod n, multCount D s = 2 * d s + 1 := by
    intro s
    have hmod := multCount_mod_two hD hcard ⟨m, hm⟩ s
    simp only [d]
    omega
  have hsum_h : ∑ s : ZMod n, multCount D s = (2 * m + 1) * (2 * m + 1) := by
    rw [sum_multCount, hD_eq]
  have hsum_h_sq : ∑ s : ZMod n, multCount D s * multCount D s = (2 * m + 1) * (4 * m + 1) := by
    rw [sum_multCount_sq hD hcard, hD_eq]
    congr 1
    omega
  have hsum_d : ∑ s : ZMod n, d s = m := by
    have h1 : ∑ s : ZMod n, multCount D s = 2 * (∑ s : ZMod n, d s) + n := by
      simp_rw [hh_eq]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        ZMod.card, smul_eq_mul, mul_one]
    nlinarith
  have hsum_d_sq : ∑ s : ZMod n, d s * d s = m * m := by
    have h1 : ∑ s : ZMod n, multCount D s * multCount D s =
        4 * (∑ s : ZMod n, d s * d s) + 4 * (∑ s : ZMod n, d s) + n := by
      have hexp : ∀ s : ZMod n,
          multCount D s * multCount D s = 4 * (d s * d s) + 4 * d s + 1 := by
        intro s
        rw [hh_eq s]
        ring
      simp_rw [hexp]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul, mul_one]
    nlinarith
  have hle : ∀ s ∈ (Finset.univ : Finset (ZMod n)), d s * d s ≤ d s * m := by
    intro s hs
    have hds_le : d s ≤ m := by
      rw [← hsum_d]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hs
    exact Nat.mul_le_mul_left (d s) hds_le
  have hsum_eq : ∑ s : ZMod n, d s * d s = ∑ s : ZMod n, d s * m := by
    rw [hsum_d_sq, ← Finset.sum_mul, hsum_d]
  have hall_eq : ∀ s ∈ (Finset.univ : Finset (ZMod n)), d s * d s = d s * m :=
    (Finset.sum_eq_sum_iff_of_le hle).mp hsum_eq
  have hex : ∃ s : ZMod n, d s ≠ 0 := by
    by_contra h
    push Not at h
    have h0 : ∑ s : ZMod n, d s = 0 := Finset.sum_eq_zero (fun s _ => h s)
    omega
  obtain ⟨s₀, hs₀⟩ := hex
  have hds₀ : d s₀ = m := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hs₀)
    (hall_eq s₀ (Finset.mem_univ s₀))
  have hmc_eq : multCount D s₀ = D.card := by
    rw [hh_eq s₀, hds₀, hD_eq]
  have hfilt_eq : D.filter (fun a => (2 : ZMod n) * a - s₀ ∈ D) = D :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (le_of_eq hmc_eq.symm)
  refine ⟨s₀, ?_⟩
  intro a ha
  rw [← hfilt_eq] at ha
  exact (Finset.mem_filter.mp ha).2

/-! ### Part 5: Helper Lemmas for Finite Sidon Sets and 3-Element Lower Bounds -/

private lemma card_ge_three_of_triple {α : Type*} [DecidableEq α] {S : Finset α}
    {x y z : α} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    3 ≤ S.card := by
  have hsub : ({x, y, z} : Finset α) ⊆ S := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> assumption
  have hcard : ({x, y, z} : Finset α).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hyz]
    · simp [hxy, hxz]
  exact hcard ▸ Finset.card_le_card hsub

private lemma card_ge_four_of_quad {α : Type*} [DecidableEq α] {S : Finset α}
    {a b c d : α} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    4 ≤ S.card := by
  have hsub : ({a, b, c, d} : Finset α) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hcard : ({a, b, c, d} : Finset α).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hcd]
    · simp [hbc, hbd]
    · simp [hab, hac, had]
  exact hcard ▸ Finset.card_le_card hsub

private lemma card_ge_five_of_quint {α : Type*} [DecidableEq α] {S : Finset α}
    {a b c d e : α} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) (he : e ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) :
    5 ≤ S.card := by
  have hsub : ({a, b, c, d, e} : Finset α) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
  have hcard : ({a, b, c, d, e} : Finset α).card = 5 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hde]
    · simp [hcd, hce]
    · simp [hbc, hbd, hbe]
    · simp [hab, hac, had, hae]
  exact hcard ▸ Finset.card_le_card hsub

private lemma pds_cast_ne {B : Set ℕ} {n : ℕ} (hB : IsPerfectDifferenceSet B n)
    {a b : ℕ} (ha : a ∈ B) (hb : b ∈ B) (hne : a ≠ b) :
    (a : ZMod n) ≠ (b : ZMod n) :=
  fun h => hne (pds_cast_injOn hB ha hb h)

private def listIsSidon (L : List ℕ) : Bool :=
  L.all fun i₁ =>
    L.all fun i₂ =>
      if i₁ ≤ i₂ then
        L.all fun j₁ =>
          if i₁ < j₁ then
            L.all fun j₂ =>
              if j₁ ≤ j₂ then i₁ + i₂ != j₁ + j₂ else true
          else true
      else true

private lemma isSidon_of_list {L : List ℕ} (h : listIsSidon L = true) :
    IsSidon ({x : ℕ | x ∈ L}) := by
  have hall : ∀ i₁ ∈ L, ∀ i₂ ∈ L, i₁ ≤ i₂ → ∀ j₁ ∈ L, i₁ < j₁ → ∀ j₂ ∈ L, j₁ ≤ j₂ →
      i₁ + i₂ ≠ j₁ + j₂ := by
    intro i₁ hi₁ i₂ hi₂ hle1 j₁ hj₁ hlt j₂ hj₂ hle2 heq
    have h1 := List.all_eq_true.mp h i₁ hi₁
    have h2 := List.all_eq_true.mp h1 i₂ hi₂
    simp only [hle1, ↓reduceIte] at h2
    have h3 := List.all_eq_true.mp h2 j₁ hj₁
    simp only [hlt, ↓reduceIte] at h3
    have h4 := List.all_eq_true.mp h3 j₂ hj₂
    simp only [hle2, ↓reduceIte, bne_iff_ne, ne_eq] at h4
    exact h4 heq
  intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ hsum
  simp only [Set.mem_ofPred_eq] at hi₁ hj₁ hi₂ hj₂
  by_cases h1 : i₁ ≤ i₂ <;> by_cases h2 : j₁ ≤ j₂
  · rcases lt_trichotomy i₁ j₁ with hlt | heq | hgt
    · exact absurd hsum (hall i₁ hi₁ i₂ hi₂ h1 j₁ hj₁ hlt j₂ hj₂ h2)
    · left; omega
    · exact absurd hsum.symm (hall j₁ hj₁ j₂ hj₂ h2 i₁ hi₁ hgt i₂ hi₂ h1)
  · rcases lt_trichotomy i₁ j₂ with hlt | heq | hgt
    · exact absurd (by omega) (hall i₁ hi₁ i₂ hi₂ h1 j₂ hj₂ hlt j₁ hj₁ (by omega))
    · right; omega
    · exact absurd (by omega) (hall j₂ hj₂ j₁ hj₁ (by omega) i₁ hi₁ hgt i₂ hi₂ h1)
  · rcases lt_trichotomy i₂ j₁ with hlt | heq | hgt
    · exact absurd (by omega) (hall i₂ hi₂ i₁ hi₁ (by omega) j₁ hj₁ hlt j₂ hj₂ h2)
    · right; omega
    · exact absurd (by omega) (hall j₁ hj₁ j₂ hj₂ h2 i₂ hi₂ hgt i₁ hi₁ (by omega))
  · rcases lt_trichotomy i₂ j₂ with hlt | heq | hgt
    · exact absurd (by omega) (hall i₂ hi₂ i₁ hi₁ (by omega) j₂ hj₂ hlt j₁ hj₁ (by omega))
    · left; omega
    · exact absurd (by omega) (hall j₂ hj₂ j₁ hj₁ (by omega) i₂ hi₂ hgt i₁ hi₁ (by omega))

private lemma isSidon_1248 : IsSidon ({1, 2, 4, 8} : Set ℕ) := by
  have hset : ({1, 2, 4, 8} : Set ℕ) = {x : ℕ | x ∈ ([1, 2, 4, 8] : List ℕ)} := by
    ext x
    simp
  exact hset ▸ isSidon_of_list rfl

private lemma isSidon_124813 : IsSidon ({1, 2, 4, 8, 13} : Set ℕ) := by
  have hset : ({1, 2, 4, 8, 13} : Set ℕ) = {x : ℕ | x ∈ ([1, 2, 4, 8, 13] : List ℕ)} := by
    ext x
    simp
  exact hset ▸ isSidon_of_list rfl

private lemma isSidon_1391013 : IsSidon ({1, 3, 9, 10, 13} : Set ℕ) := by
  have hset : ({1, 3, 9, 10, 13} : Set ℕ) = {x : ℕ | x ∈ ([1, 3, 9, 10, 13] : List ℕ)} := by
    ext x
    simp
  exact hset ▸ isSidon_of_list rfl

/-! ### Part 6: The Five Main Theorems -/

/--
Alexeev and Mixon [arxiv/2510.19804] have disproved this conjecture, proving that $\{1,2,4,8\}$
cannot be extended to a perfect difference set modulo $p^2+p+1$
for any prime $p$.
-/
theorem erdos_707.variants.counterexample_prime (A : Set ℕ) (hA : A = {1, 2, 4, 8}) :
   Finite A ∧ IsSidon A ∧
   ∀ (B : Set ℕ) (p : ℕ),
    Prime p → A ⊆ B → ¬IsPerfectDifferenceSet B (p ^ 2 + p + 1) := by
  subst hA
  refine ⟨(Set.toFinite _).to_subtype, isSidon_1248, ?_⟩
  intro B p hp hAB hB
  have hp' : p.Prime := Nat.prime_iff.mpr hp
  have h1B : 1 ∈ B := hAB (by simp)
  have h2B : 2 ∈ B := hAB (by simp)
  have h4B : 4 ∈ B := hAB (by simp)
  have h8B : 8 ∈ B := hAB (by simp)
  by_cases hp2 : p = 2
  · subst hp2
    have hne : ((8 : ℕ) : ZMod (2 ^ 2 + 2 + 1)) ≠ ((1 : ℕ) : ZMod (2 ^ 2 + 2 + 1)) :=
      pds_cast_ne hB h8B h1B (by omega)
    exact hne (by decide)
  · have hodd_p : Odd p := hp'.odd_of_ne_two hp2
    set n := p ^ 2 + p + 1
    have hn : 0 < n := by omega
    have : NeZero n := ⟨Nat.ne_of_gt hn⟩
    obtain ⟨D, hD, hBD, _⟩ := pds_to_finset hn hB
    have h1D : ((1 : ℕ) : ZMod n) ∈ D := hBD 1 h1B
    have h2D : ((2 : ℕ) : ZMod n) ∈ D := hBD 2 h2B
    have h4D : ((4 : ℕ) : ZMod n) ∈ D := hBD 4 h4B
    have h8D : ((8 : ℕ) : ZMod n) ∈ D := hBD 8 h8B
    have h12 : ((1 : ℕ) : ZMod n) ≠ ((2 : ℕ) : ZMod n) := pds_cast_ne hB h1B h2B (by omega)
    have h14 : ((1 : ℕ) : ZMod n) ≠ ((4 : ℕ) : ZMod n) := pds_cast_ne hB h1B h4B (by omega)
    have h18 : ((1 : ℕ) : ZMod n) ≠ ((8 : ℕ) : ZMod n) := pds_cast_ne hB h1B h8B (by omega)
    have h24 : ((2 : ℕ) : ZMod n) ≠ ((4 : ℕ) : ZMod n) := pds_cast_ne hB h2B h4B (by omega)
    have h28 : ((2 : ℕ) : ZMod n) ≠ ((8 : ℕ) : ZMod n) := pds_cast_ne hB h2B h8B (by omega)
    have h48 : ((4 : ℕ) : ZMod n) ≠ ((8 : ℕ) : ZMod n) := pds_cast_ne hB h4B h8B (by omega)
    have hD_ge4 : 4 ≤ D.card :=
      card_ge_four_of_quad h1D h2D h4D h8D h12 h14 h18 h24 h28 h48
    have hq_eq : D.card - 1 = p := by
      have hmod : p ^ 2 + p + 1 = (D.card - 1) ^ 2 + (D.card - 1) + 1 := pds_modulus_eq hD (by omega)
      nlinarith
    have hodd_q : Odd (D.card - 1) := hq_eq ▸ hodd_p
    have hle2 := odd_order_two_mul_shift_le_two hD (by omega) hodd_q 0
    have hge3 : 3 ≤ (D.filter (fun y => (2 : ZMod n) * y + 0 ∈ D)).card := by
      refine card_ge_three_of_triple ?_ ?_ ?_ h12 h14 h24
      · rw [Finset.mem_filter]
        refine ⟨h1D, ?_⟩
        have hEq : (2 : ZMod n) * ((1 : ℕ) : ZMod n) + 0 = ((2 : ℕ) : ZMod n) := by
          push_cast; ring
        rw [hEq]; exact h2D
      · rw [Finset.mem_filter]
        refine ⟨h2D, ?_⟩
        have hEq : (2 : ZMod n) * ((2 : ℕ) : ZMod n) + 0 = ((4 : ℕ) : ZMod n) := by
          push_cast; ring
        rw [hEq]; exact h4D
      · rw [Finset.mem_filter]
        refine ⟨h4D, ?_⟩
        have hEq : (2 : ZMod n) * ((4 : ℕ) : ZMod n) + 0 = ((8 : ℕ) : ZMod n) := by
          push_cast; ring
        rw [hEq]; exact h8D
    omega

/--
Alexeev and Mixon [arxiv/2510.19804] have disproved this conjecture,
showing that $\{1, 2, 4, 8, 13\}$ cannot be extended to any perfect difference set modulo a
positive integer. The modulus `0` is excluded, as in `erdos_707`: `IsPerfectDifferenceSet B 0`
describes an infinite perfect difference set in `ℤ`, and every finite Sidon set extends to one.
-/
theorem erdos_707.variants.counterexample_mian_chowla (A : Set ℕ) (hA : A = {1, 2, 4, 8, 13}) :
   Finite A ∧ IsSidon A ∧
   ∀ (B : Set ℕ) (n : ℕ), 0 < n → A ⊆ B → ¬IsPerfectDifferenceSet B n := by
  subst hA
  refine ⟨(Set.toFinite _).to_subtype, isSidon_124813, ?_⟩
  intro B n hn hAB hB
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  obtain ⟨D, hD, hBD, _⟩ := pds_to_finset hn hB
  have h1B : 1 ∈ B := hAB (by simp)
  have h2B : 2 ∈ B := hAB (by simp)
  have h4B : 4 ∈ B := hAB (by simp)
  have h8B : 8 ∈ B := hAB (by simp)
  have h13B : 13 ∈ B := hAB (by simp)
  have h1D : ((1 : ℕ) : ZMod n) ∈ D := hBD 1 h1B
  have h2D : ((2 : ℕ) : ZMod n) ∈ D := hBD 2 h2B
  have h4D : ((4 : ℕ) : ZMod n) ∈ D := hBD 4 h4B
  have h8D : ((8 : ℕ) : ZMod n) ∈ D := hBD 8 h8B
  have h13D : ((13 : ℕ) : ZMod n) ∈ D := hBD 13 h13B
  have h12 : ((1 : ℕ) : ZMod n) ≠ ((2 : ℕ) : ZMod n) := pds_cast_ne hB h1B h2B (by omega)
  have h14 : ((1 : ℕ) : ZMod n) ≠ ((4 : ℕ) : ZMod n) := pds_cast_ne hB h1B h4B (by omega)
  have h18 : ((1 : ℕ) : ZMod n) ≠ ((8 : ℕ) : ZMod n) := pds_cast_ne hB h1B h8B (by omega)
  have h113 : ((1 : ℕ) : ZMod n) ≠ ((13 : ℕ) : ZMod n) := pds_cast_ne hB h1B h13B (by omega)
  have h24 : ((2 : ℕ) : ZMod n) ≠ ((4 : ℕ) : ZMod n) := pds_cast_ne hB h2B h4B (by omega)
  have h28 : ((2 : ℕ) : ZMod n) ≠ ((8 : ℕ) : ZMod n) := pds_cast_ne hB h2B h8B (by omega)
  have h213 : ((2 : ℕ) : ZMod n) ≠ ((13 : ℕ) : ZMod n) := pds_cast_ne hB h2B h13B (by omega)
  have h48 : ((4 : ℕ) : ZMod n) ≠ ((8 : ℕ) : ZMod n) := pds_cast_ne hB h4B h8B (by omega)
  have h413 : ((4 : ℕ) : ZMod n) ≠ ((13 : ℕ) : ZMod n) := pds_cast_ne hB h4B h13B (by omega)
  have h813 : ((8 : ℕ) : ZMod n) ≠ ((13 : ℕ) : ZMod n) := pds_cast_ne hB h8B h13B (by omega)
  have hD_ge5 : 5 ≤ D.card :=
    card_ge_five_of_quint h1D h2D h4D h8D h13D h12 h14 h18 h113 h24 h28 h213 h48 h413 h813
  have hn_ge21 : 21 ≤ n := by
    have hmod := pds_modulus_eq hD (by omega)
    have hq_ge4 : 4 ≤ D.card - 1 := by omega
    nlinarith
  rcases Nat.even_or_odd (D.card - 1) with hq_even | hq_odd
  · obtain ⟨s, hs⟩ := hall_multiplier_two hD (by omega) hq_even
    have hm2 : (2 : ZMod n) * ((2 : ℕ) : ZMod n) - s ∈ D := hs _ h2D
    have hm1 : (2 : ZMod n) * ((1 : ℕ) : ZMod n) - s ∈ D := hs _ h1D
    have hdiff1 : ((4 : ℕ) : ZMod n) - ((2 : ℕ) : ZMod n) =
        ((2 : ZMod n) * ((2 : ℕ) : ZMod n) - s) - ((2 : ZMod n) * ((1 : ℕ) : ZMod n) - s) := by
      push_cast; ring
    have hs0 : s = 0 := by
      have h1 := (hD.1 _ h4D _ h2D _ hm2 _ hm1 h24.symm hdiff1).1
      push_cast at h1
      linear_combination h1
    have h16D : ((16 : ℕ) : ZMod n) ∈ D := by
      have h := hs _ h8D
      rw [hs0, sub_zero] at h
      have hEq : (2 : ZMod n) * ((8 : ℕ) : ZMod n) = ((16 : ℕ) : ZMod n) := by push_cast; ring
      rwa [hEq] at h
    have hdiff2 : ((4 : ℕ) : ZMod n) - ((1 : ℕ) : ZMod n) =
        ((16 : ℕ) : ZMod n) - ((13 : ℕ) : ZMod n) := by
      push_cast; ring
    have h4_eq_16 : ((4 : ℕ) : ZMod n) = ((16 : ℕ) : ZMod n) :=
      (hD.1 _ h4D _ h1D _ h16D _ h13D h14.symm hdiff2).1
    have h12_zero : ((12 : ℕ) : ZMod n) = 0 := by
      push_cast at h4_eq_16 ⊢
      linear_combination -h4_eq_16
    have hdvd : n ∣ 12 := (ZMod.natCast_eq_zero_iff 12 n).mp h12_zero
    have hle12 : n ≤ 12 := Nat.le_of_dvd (by omega) hdvd
    omega
  · have hle2 := odd_order_two_mul_shift_le_two hD (by omega) hq_odd 0
    have hge3 : 3 ≤ (D.filter (fun y => (2 : ZMod n) * y + 0 ∈ D)).card := by
      refine card_ge_three_of_triple ?_ ?_ ?_ h12 h14 h24
      · rw [Finset.mem_filter]
        refine ⟨h1D, ?_⟩
        have hEq : (2 : ZMod n) * ((1 : ℕ) : ZMod n) + 0 = ((2 : ℕ) : ZMod n) := by
          push_cast; ring
        rw [hEq]; exact h2D
      · rw [Finset.mem_filter]
        refine ⟨h2D, ?_⟩
        have hEq : (2 : ZMod n) * ((2 : ℕ) : ZMod n) + 0 = ((4 : ℕ) : ZMod n) := by
          push_cast; ring
        rw [hEq]; exact h4D
      · rw [Finset.mem_filter]
        refine ⟨h4D, ?_⟩
        have hEq : (2 : ZMod n) * ((4 : ℕ) : ZMod n) + 0 = ((8 : ℕ) : ZMod n) := by
          push_cast; ring
        rw [hEq]; exact h8D
    omega

/--
This conjecture was actually first disproved by Hall in 1947 [Ha47], long before Erdős asked
this question.
A counterexample for any modulus from from [Ha47] in the paragraph following Theorem 4.3, where it
was given as $\{-8, -6, 0, 1, 4\}$, but this can be shifted to natural numbers
as pointed out in [arxiv/2510.19804].
-/
theorem erdos_707.variants.counterexample_hall (A : Set ℕ) (hA : A = {1, 3, 9, 10, 13}) :
   Finite A ∧ IsSidon A ∧
   ∀ (B : Set ℕ) (n : ℕ), 0 < n → A ⊆ B → ¬IsPerfectDifferenceSet B n := by
  subst hA
  refine ⟨(Set.toFinite _).to_subtype, isSidon_1391013, ?_⟩
  intro B n hn hAB hB
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  obtain ⟨D, hD, hBD, _⟩ := pds_to_finset hn hB
  have h1B : 1 ∈ B := hAB (by simp)
  have h3B : 3 ∈ B := hAB (by simp)
  have h9B : 9 ∈ B := hAB (by simp)
  have h10B : 10 ∈ B := hAB (by simp)
  have h13B : 13 ∈ B := hAB (by simp)
  have h1D : ((1 : ℕ) : ZMod n) ∈ D := hBD 1 h1B
  have h3D : ((3 : ℕ) : ZMod n) ∈ D := hBD 3 h3B
  have h9D : ((9 : ℕ) : ZMod n) ∈ D := hBD 9 h9B
  have h10D : ((10 : ℕ) : ZMod n) ∈ D := hBD 10 h10B
  have h13D : ((13 : ℕ) : ZMod n) ∈ D := hBD 13 h13B
  have h13 : ((1 : ℕ) : ZMod n) ≠ ((3 : ℕ) : ZMod n) := pds_cast_ne hB h1B h3B (by omega)
  have h19 : ((1 : ℕ) : ZMod n) ≠ ((9 : ℕ) : ZMod n) := pds_cast_ne hB h1B h9B (by omega)
  have h110 : ((1 : ℕ) : ZMod n) ≠ ((10 : ℕ) : ZMod n) := pds_cast_ne hB h1B h10B (by omega)
  have h113 : ((1 : ℕ) : ZMod n) ≠ ((13 : ℕ) : ZMod n) := pds_cast_ne hB h1B h13B (by omega)
  have h39 : ((3 : ℕ) : ZMod n) ≠ ((9 : ℕ) : ZMod n) := pds_cast_ne hB h3B h9B (by omega)
  have h310 : ((3 : ℕ) : ZMod n) ≠ ((10 : ℕ) : ZMod n) := pds_cast_ne hB h3B h10B (by omega)
  have h313 : ((3 : ℕ) : ZMod n) ≠ ((13 : ℕ) : ZMod n) := pds_cast_ne hB h3B h13B (by omega)
  have h910 : ((9 : ℕ) : ZMod n) ≠ ((10 : ℕ) : ZMod n) := pds_cast_ne hB h9B h10B (by omega)
  have h913 : ((9 : ℕ) : ZMod n) ≠ ((13 : ℕ) : ZMod n) := pds_cast_ne hB h9B h13B (by omega)
  have h1013 : ((10 : ℕ) : ZMod n) ≠ ((13 : ℕ) : ZMod n) := pds_cast_ne hB h10B h13B (by omega)
  have hD_ge5 : 5 ≤ D.card :=
    card_ge_five_of_quint h1D h3D h9D h10D h13D h13 h19 h110 h113 h39 h310 h313 h910 h913 h1013
  have hn_ge21 : 21 ≤ n := by
    have hmod := pds_modulus_eq hD (by omega)
    have hq_ge4 : 4 ≤ D.card - 1 := by omega
    nlinarith
  have hn_odd : Odd n := pds_modulus_odd hD (by omega)
  rcases Nat.even_or_odd (D.card - 1) with hq_even | hq_odd
  · obtain ⟨s, hs⟩ := hall_multiplier_two hD (by omega) hq_even
    have hm10 : (2 : ZMod n) * ((10 : ℕ) : ZMod n) - s ∈ D := hs _ h10D
    have hm9 : (2 : ZMod n) * ((9 : ℕ) : ZMod n) - s ∈ D := hs _ h9D
    have hm3 : (2 : ZMod n) * ((3 : ℕ) : ZMod n) - s ∈ D := hs _ h3D
    have hm1 : (2 : ZMod n) * ((1 : ℕ) : ZMod n) - s ∈ D := hs _ h1D
    have hdiff1 : ((3 : ℕ) : ZMod n) - ((1 : ℕ) : ZMod n) =
        ((2 : ZMod n) * ((10 : ℕ) : ZMod n) - s) - ((2 : ZMod n) * ((9 : ℕ) : ZMod n) - s) := by
      push_cast; ring
    have hs1 : s = (17 : ZMod n) := by
      have h1 := (hD.1 _ h3D _ h1D _ hm10 _ hm9 h13.symm hdiff1).1
      push_cast at h1
      linear_combination h1
    have hdiff2 : ((13 : ℕ) : ZMod n) - ((9 : ℕ) : ZMod n) =
        ((2 : ZMod n) * ((3 : ℕ) : ZMod n) - s) - ((2 : ZMod n) * ((1 : ℕ) : ZMod n) - s) := by
      push_cast; ring
    have hs2 : s = -(7 : ZMod n) := by
      have h2 := (hD.1 _ h13D _ h9D _ hm3 _ hm1 h913.symm hdiff2).1
      push_cast at h2
      linear_combination h2
    have h24_zero : ((24 : ℕ) : ZMod n) = 0 := by
      have heq : (17 : ZMod n) = -(7 : ZMod n) := hs1.symm.trans hs2
      push_cast
      linear_combination heq
    have hdvd : n ∣ 24 := (ZMod.natCast_eq_zero_iff 24 n).mp h24_zero
    rcases hdvd with ⟨k, hk⟩
    rcases hn_odd with ⟨m, hm⟩
    have hk1 : k = 1 := by nlinarith
    rw [hk1, mul_one] at hk
    omega
  · have hle2 := odd_order_two_mul_shift_le_two hD (by omega) hq_odd (-(17 : ZMod n))
    have hge3 : 3 ≤ (D.filter (fun y => (2 : ZMod n) * y + (-(17 : ZMod n)) ∈ D)).card := by
      refine card_ge_three_of_triple ?_ ?_ ?_ h910 h913 h1013
      · rw [Finset.mem_filter]
        refine ⟨h9D, ?_⟩
        have hEq : (2 : ZMod n) * ((9 : ℕ) : ZMod n) + (-(17 : ZMod n)) = ((1 : ℕ) : ZMod n) := by
          push_cast; ring
        rw [hEq]; exact h1D
      · rw [Finset.mem_filter]
        refine ⟨h10D, ?_⟩
        have hEq : (2 : ZMod n) * ((10 : ℕ) : ZMod n) + (-(17 : ZMod n)) = ((3 : ℕ) : ZMod n) := by
          push_cast; ring
        rw [hEq]; exact h3D
      · rw [Finset.mem_filter]
        refine ⟨h13D, ?_⟩
        have hEq : (2 : ZMod n) * ((13 : ℕ) : ZMod n) + (-(17 : ZMod n)) = ((9 : ℕ) : ZMod n) := by
          push_cast; ring
        rw [hEq]; exact h9D
    omega

set_option linter.unusedVariables false in
/--
It is false that any finite Sidon set can be embedded in a perfect
difference set modulo `p^2 + p + 1` for some prime power `p`.

As described in [arxiv/2510.19804], a counterexample is provided in [Ha47], see below.
The proof of this has been formalized.
--/
theorem erdos_707.variants.prime_power : (∀ (A : Set ℕ) (h : A.Finite), IsSidon A →
    ∃ (B : Set ℕ) (p : ℕ), IsPrimePow p ∧ A ⊆ B ∧
    IsPerfectDifferenceSet B (p^2 + p + 1)) ↔ False := by
  simp only [iff_false, not_forall]
  have hHall := erdos_707.variants.counterexample_hall {1, 3, 9, 10, 13} rfl
  refine ⟨{1, 3, 9, 10, 13}, Set.toFinite _, hHall.2.1, ?_⟩
  rintro ⟨B, p, _, hAB, hB⟩
  exact hHall.2.2 B (p ^ 2 + p + 1) (by omega) hAB hB

set_option linter.unusedVariables false in
/--
It is false that any finite Sidon set can be embedded in a perfect
difference set modulo `p^2 + p + 1` for some prime `p`.

As described in [arxiv/2510.19804], a counterexample is provided in [Ha47], see below.
The proof of this has been formalized.
-/
theorem erdos_707.variants.prime : (∀ (A : Set ℕ) (h : A.Finite), IsSidon A →
    ∃ᵉ (B : Set ℕ) (p : ℕ), p.Prime ∧ A ⊆ B ∧ IsPerfectDifferenceSet B (p^2 + p + 1)) ↔ False := by
  simp only [iff_false, not_forall]
  have hP := erdos_707.variants.counterexample_prime {1, 2, 4, 8} rfl
  refine ⟨{1, 2, 4, 8}, Set.toFinite _, hP.2.1, ?_⟩
  rintro ⟨B, p, hp, hAB, hB⟩
  exact hP.2.2 B p (Nat.prime_iff.mp hp) hAB hB

end Erdos707
