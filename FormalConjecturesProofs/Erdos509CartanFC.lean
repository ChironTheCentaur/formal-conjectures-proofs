/-
Copyright 2025 The Formal Conjectures Authors.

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
# Erdős Problem 509: Cartan's bound `2e` (FC-P49)

Proof of `Erdos509.erdos_509.variants.Cartan_bound`: for every monic non-constant
`f : ℂ[X]`, the sublevel set `{z | ‖f.eval z‖ ≤ 1}` is covered by closed discs whose radii
sum to at most `2e`. The definitions and the statement are copied verbatim from
`google-deepmind/formal-conjectures@5df6107b116f`, `FormalConjectures/ErdosProblems/509.lean`
(the `category`/`AMS` attributes are dropped, since this repository does not import
`FormalConjecturesUtil`).

*References:*
- [erdosproblems.com/509](https://www.erdosproblems.com/509)
- H. Cartan, *Sur les systèmes de fonctions holomorphes à variétés linéaires lacunaires et
  leurs applications*, Ann. Sci. ÉNS (1928), 255-346.

Method (Cartan's lemma; own write-up). Let `n = deg f`, `h = e / n`, and let `S` be the
multiset of roots. By strong induction on `S`: take the largest `λ` such that some closed disc
of radius `λ h` holds at least `λ` points of `S`, remove the points of that disc and recurse.
The doubled discs (radius `2 λ h`) have total radius `≤ 2 h n = 2 e`. Outside all of them,
every closed disc `B(z, k h)` holds fewer than `k` points of `S`: for `k > λ` by maximality,
and for `k ≤ λ` because `B(z, k h)` misses the removed disc, so the recursion applies. Hence
the `k`-th nearest root is at distance `> k h`, so `|f(z)| > n! hⁿ = n! (e/n)ⁿ ≥ 1`.
-/

set_option autoImplicit false

namespace Erdos509

open Polynomial
open scoped Real

section BoundedDiscCover

universe u v

variable {M : Type u} [MetricSpace M]

/-- An $r$-bounded disc cover of a subset of a metric space $M$
is an indexed family of closed discs whose radii sum to at most $r$. -/
structure BoundedDiscCover (S : Set M) (r : ℝ) (ι : Type v) where
  (C : ι → M)
  (R : ι → ℝ)
  (h_cover : S ⊆ ⋃ (i : ι), Metric.closedBall (C i) (R i))
  (h_summable : Summable (fun i : ι => R i))
  (h_bdd : ∑' i, R i ≤ r)
  (h_pos : ∀ i, 0 < R i)

end BoundedDiscCover

namespace Cartan

open scoped Classical

/-- Greedy step of Cartan's lemma. For a multiset `S` of points and a scale `h > 0` there are
finitely many discs `(c i, lam i)` with `lam i ≥ 1` and `∑ lam i ≤ |S|`, such that for every
`z` outside all the doubled discs `closedBall (c i) (2 lam i h)`, every closed disc
`closedBall z (k h)` with `k ≥ 1` holds fewer than `k` points of `S`. -/
theorem greedy (h : ℝ) (hh : 0 < h) : ∀ (n : ℕ) (S : Multiset ℂ), Multiset.card S ≤ n →
    ∃ (N : ℕ) (c : Fin N → ℂ) (lam : Fin N → ℕ), (∀ i, 1 ≤ lam i) ∧
      (∑ i, lam i) ≤ Multiset.card S ∧
      ∀ z : ℂ, (∀ i, 2 * (lam i : ℝ) * h < dist z (c i)) →
        ∀ k : ℕ, 1 ≤ k → Multiset.card (S.filter (fun a => dist z a ≤ k * h)) < k := by
  intro n
  induction n with
  | zero =>
    intro S hS
    have hS0 : S = 0 := Multiset.card_eq_zero.mp (Nat.le_zero.mp hS)
    subst hS0
    refine ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, by simp, ?_⟩
    intro z _ k hk
    simp only [Multiset.filter_zero, Multiset.card_zero]
    omega
  | succ n ih =>
    intro S hS
    by_cases hS0 : S = 0
    · subst hS0
      refine ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, by simp, ?_⟩
      intro z _ k hk
      simp only [Multiset.filter_zero, Multiset.card_zero]
      omega
    -- the predicate "some closed disc of radius `l h` holds at least `l` points"
    set P : ℕ → Prop :=
      fun l => ∃ c : ℂ, l ≤ Multiset.card (S.filter (fun a => dist c a ≤ l * h)) with hPdef
    obtain ⟨a0, ha0⟩ := Multiset.exists_mem_of_ne_zero hS0
    have hcard1 : 1 ≤ Multiset.card S := Multiset.card_pos.mpr hS0
    have hP1 : P 1 := by
      refine ⟨a0, ?_⟩
      apply Multiset.card_pos_iff_exists_mem.mpr
      refine ⟨a0, ?_⟩
      rw [Multiset.mem_filter]
      refine ⟨ha0, ?_⟩
      simp [hh.le]
    set l1 := Nat.findGreatest P (Multiset.card S) with hl1
    have hl1P : P l1 := Nat.findGreatest_spec hcard1 hP1
    have hl1pos : 1 ≤ l1 := Nat.le_findGreatest hcard1 hP1
    have hl1max : ∀ k : ℕ, l1 < k → ∀ c : ℂ,
        Multiset.card (S.filter (fun a => dist c a ≤ k * h)) < k := by
      intro k hk c
      by_contra hcon
      push Not at hcon
      by_cases hkS : k ≤ Multiset.card S
      · exact Nat.findGreatest_is_greatest hk hkS ⟨c, hcon⟩
      · push Not at hkS
        have := Multiset.card_le_card (Multiset.filter_le (fun a => dist c a ≤ k * h) S)
        omega
    obtain ⟨c1, hc1⟩ := hl1P
    set S' := S.filter (fun a => ¬ dist c1 a ≤ l1 * h) with hS'
    have hsplit := Multiset.filter_add_not (fun a => dist c1 a ≤ l1 * h) S
    have hcardS' : Multiset.card S' + l1 ≤ Multiset.card S := by
      have h1 := congrArg Multiset.card hsplit
      rw [Multiset.card_add] at h1
      have h2 : Multiset.card S' =
          Multiset.card (S.filter (fun a => ¬ dist c1 a ≤ l1 * h)) := by rw [hS']
      omega
    obtain ⟨N, c, lam, hlam1, hlamsum, hcov⟩ := ih S' (by omega)
    refine ⟨N + 1, Fin.cons c1 c, Fin.cons l1 lam, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hl1pos
      · simpa using hlam1 j
    · rw [Fin.sum_cons]
      omega
    · intro z hz k hk
      have hz0 : 2 * (l1 : ℝ) * h < dist z c1 := by simpa using hz 0
      have hzs : ∀ i, 2 * (lam i : ℝ) * h < dist z (c i) := fun i => by
        simpa using hz i.succ
      by_cases hkl : l1 < k
      · exact hl1max k hkl z
      · push Not at hkl
        have heq : S.filter (fun a => dist z a ≤ k * h) =
            S'.filter (fun a => dist z a ≤ k * h) := by
          rw [hS', Multiset.filter_filter]
          apply Multiset.filter_congr
          intro a _
          constructor
          · intro hza
            refine ⟨hza, ?_⟩
            intro hca
            have htri : dist z c1 ≤ dist z a + dist a c1 := dist_triangle z a c1
            have hkl' : (k : ℝ) ≤ l1 := by exact_mod_cast hkl
            rw [dist_comm a c1] at htri
            nlinarith
          · exact fun h' => h'.1
        rw [heq]
        exact hcov z hzs k hk

/-- One step of the product bound: if `D` has `n + 1` elements and every `[0, k h]`-window
holds fewer than `k` of them, the largest element exceeds `(n + 1) h` and the rest still
satisfy the hypothesis. -/
theorem decomp (h : ℝ) (n : ℕ) (D : Multiset ℝ) (hD : Multiset.card D = n + 1)
    (hcnt : ∀ k : ℕ, 1 ≤ k → Multiset.card (D.filter (fun d => d ≤ k * h)) < k) :
    ∃ m D', D = m ::ₘ D' ∧ Multiset.card D' = n ∧ ((n : ℝ) + 1) * h < m ∧
      ∀ k : ℕ, 1 ≤ k → Multiset.card (D'.filter (fun d => d ≤ k * h)) < k := by
  have hD0 : D ≠ 0 := by
    intro h0
    rw [h0] at hD
    simp at hD
  obtain ⟨m, hm, hmax⟩ := Multiset.exists_max_image (fun x : ℝ => x) hD0
  obtain ⟨D', rfl⟩ := Multiset.exists_cons_of_mem hm
  refine ⟨m, D', rfl, by simpa using hD, ?_, ?_⟩
  · by_contra hcon
    push Not at hcon
    have hall : (m ::ₘ D').filter (fun d => d ≤ ((n + 1 : ℕ) : ℝ) * h) = m ::ₘ D' := by
      rw [Multiset.filter_eq_self]
      intro x hx
      have := hmax x hx
      push_cast
      linarith
    have := hcnt (n + 1) (by omega)
    rw [hall, hD] at this
    exact lt_irrefl _ this
  · intro k hk
    have h1 := hcnt k hk
    have h2 : Multiset.card (D'.filter (fun d => d ≤ k * h)) ≤
        Multiset.card ((m ::ₘ D').filter (fun d => d ≤ k * h)) :=
      Multiset.card_le_card (Multiset.filter_le_filter _ (Multiset.le_cons_self D' m))
    omega

/-- If every window `[·, k h]` (`k ≥ 1`) holds fewer than `k` elements of `D`, then
`∏ D ≥ |D|! h^|D|`. -/
theorem prod_lower (h : ℝ) (hh : 0 < h) : ∀ (n : ℕ) (D : Multiset ℝ), Multiset.card D = n →
    (∀ k : ℕ, 1 ≤ k → Multiset.card (D.filter (fun d => d ≤ k * h)) < k) →
    (n.factorial : ℝ) * h ^ n ≤ D.prod := by
  intro n
  induction n with
  | zero =>
    intro D hD _
    rw [Multiset.card_eq_zero.mp hD]
    simp
  | succ n ih =>
    intro D hD hcnt
    obtain ⟨m, D', rfl, hD', hm, hcnt'⟩ := decomp h n D hD hcnt
    have hP := ih D' hD' hcnt'
    have hX : 0 ≤ (n.factorial : ℝ) * h ^ n := by positivity
    rw [Multiset.prod_cons, Nat.factorial_succ]
    push_cast
    calc ((n : ℝ) + 1) * (n.factorial : ℝ) * h ^ (n + 1)
        = (((n : ℝ) + 1) * h) * ((n.factorial : ℝ) * h ^ n) := by ring
      _ ≤ m * D'.prod := by
        apply mul_le_mul hm.le hP hX
        have : 0 < ((n : ℝ) + 1) * h := by positivity
        linarith

/-- Strict form of `prod_lower` for a nonempty multiset. -/
theorem prod_lower_strict (h : ℝ) (hh : 0 < h) (n : ℕ) (D : Multiset ℝ)
    (hD : Multiset.card D = n + 1)
    (hcnt : ∀ k : ℕ, 1 ≤ k → Multiset.card (D.filter (fun d => d ≤ k * h)) < k) :
    ((n + 1).factorial : ℝ) * h ^ (n + 1) < D.prod := by
  obtain ⟨m, D', rfl, hD', hm, hcnt'⟩ := decomp h n D hD hcnt
  have hP := prod_lower h hh n D' hD' hcnt'
  have hX : 0 < (n.factorial : ℝ) * h ^ n := by positivity
  rw [Multiset.prod_cons, Nat.factorial_succ]
  push_cast
  calc ((n : ℝ) + 1) * (n.factorial : ℝ) * h ^ (n + 1)
      = (((n : ℝ) + 1) * h) * ((n.factorial : ℝ) * h ^ n) := by ring
    _ < m * ((n.factorial : ℝ) * h ^ n) := mul_lt_mul_of_pos_right hm hX
    _ ≤ m * D'.prod := by
      apply mul_le_mul_of_nonneg_left hP
      have : 0 < ((n : ℝ) + 1) * h := by positivity
      linarith

/-- `n! (e/n)ⁿ ≥ 1`, i.e. `nⁿ / n! ≤ eⁿ`. -/
theorem factorial_mul_pow_ge_one (n : ℕ) (hn : n ≠ 0) :
    1 ≤ (n.factorial : ℝ) * (rexp 1 / n) ^ n := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have key : (n : ℝ) ^ n / n.factorial ≤ rexp n := Real.pow_div_factorial_le_exp _ hnpos.le n
  have hexp : rexp (n : ℝ) = rexp 1 ^ n := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [hexp, div_le_iff₀ hf] at key
  rw [div_pow]
  have hpow : (0 : ℝ) < (n : ℝ) ^ n := by positivity
  rw [mul_div_assoc', le_div_iff₀ hpow, one_mul]
  linarith

/-- `‖∏ (z - a)‖ = ∏ ‖z - a‖` over a multiset. -/
theorem norm_prod_sub (z : ℂ) (S : Multiset ℂ) :
    ‖(S.map (fun a => z - a)).prod‖ = (S.map (fun a => dist z a)).prod := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, ih, Multiset.map_cons,
      Multiset.prod_cons, dist_eq_norm]

end Cartan

/--
Let $f(z) ∈ ℂ[z]$ be a monic non-constant polynomial. Can the set
$\{z ∈ ℂ : |f(z)| ≤ 1\}$
be covered by a set of closed discs the sum of whose radii is $≤ 2e$?
Solution: True. This is due to Cartan.
See *Sur les systèmes de fonctions holomorphes à variétés linéaires
lacunaires et leurs applications*, Henri Cartan,
http://www.numdam.org/article/ASENS_1928_3_45__255_0.pdf
-/
theorem erdos_509.variants.Cartan_bound : ∀ (f : ℂ[X]), f.Monic → f.natDegree ≠ 0 →
    ∃ (ι : Type), Nonempty (BoundedDiscCover {z | ‖f.eval z‖ ≤ 1} (2*rexp 1) ι) := by
  intro f hf hdeg
  classical
  set n := f.natDegree with hn
  set h : ℝ := rexp 1 / n with hhdef
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hdeg
  have hh : 0 < h := div_pos (Real.exp_pos 1) hnpos
  have hcardS : Multiset.card f.roots = n := IsAlgClosed.card_roots_eq_natDegree
  obtain ⟨N, c, lam, hlam1, hlamsum, hcov⟩ := Cartan.greedy h hh n f.roots hcardS.le
  have hfeq : (f.roots.map fun a => X - C a).prod = f :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq hf hcardS
  refine ⟨Fin N, ⟨{
    C := c
    R := fun i => 2 * (lam i : ℝ) * h
    h_cover := ?_
    h_summable := (hasSum_fintype _).summable
    h_bdd := ?_
    h_pos := ?_ }⟩⟩
  · intro z hz
    simp only [Set.mem_ofPred_eq] at hz
    by_contra hcon
    simp only [Set.mem_iUnion, Metric.mem_closedBall, not_exists, not_le] at hcon
    have hcnt := hcov z hcon
    -- the distances from `z` to the roots
    set D := f.roots.map (fun a => dist z a) with hD
    have hDcard : Multiset.card D = n := by rw [hD, Multiset.card_map, hcardS]
    have hDcnt : ∀ k : ℕ, 1 ≤ k → Multiset.card (D.filter (fun d => d ≤ k * h)) < k := by
      intro k hk
      rw [hD, Multiset.filter_map, Multiset.card_map]
      exact hcnt k hk
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hdeg
    have hstrict := Cartan.prod_lower_strict h hh m D (by rw [hDcard, hm]) hDcnt
    have hone := Cartan.factorial_mul_pow_ge_one n hdeg
    rw [← hhdef, hm] at hone
    have heval : ‖f.eval z‖ = D.prod := by
      rw [← hfeq, eval_multiset_prod, Multiset.map_map, hD, ← Cartan.norm_prod_sub]
      congr 2
      ext a
      simp
    have : 1 < ‖f.eval z‖ := by
      rw [heval]
      exact lt_of_le_of_lt hone hstrict
    exact (not_le.mpr this) hz
  · rw [tsum_fintype, ← Finset.sum_mul, ← Finset.mul_sum]
    have hsum : ((∑ i, lam i : ℕ) : ℝ) ≤ n := by exact_mod_cast hcardS ▸ hlamsum
    push_cast at hsum
    calc 2 * (∑ i, (lam i : ℝ)) * h ≤ 2 * (n : ℝ) * h := by gcongr
      _ = 2 * rexp 1 := by rw [hhdef]; field_simp
  · intro i
    have : (1 : ℝ) ≤ lam i := by exact_mod_cast hlam1 i
    positivity

end Erdos509
