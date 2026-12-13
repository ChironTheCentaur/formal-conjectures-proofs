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

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Erdős Problem 1194: `limsup a_n / n = ∞` for Perfect Difference Sets over `ℤ`

Proves `Erdos1194.erdos_1194.variants.limsup_eq_top`: for every perfect difference set `A ⊆ ℕ`
over `ℤ` and every `C : ℝ`, there are infinitely many `n` whose representation `n = a_n - b_n`
satisfies `C * n ≤ a_n`.

Proof combines the Sidon property of `A` with Erdős's block-bound / Abel-summation argument
showing no Sidon set satisfies `|A ∩ [0, 4^j)| / 2^j > 10 / r` across `r^2 < j ≤ 2 r^2`.
-/

@[expose] public section

open Filter Finset

/--
A perfect difference set modulo `n` is a set `D` such that the map `(a, b) ↦ a - b` from
`D.offDiag` to `{x : ZMod n | x ≠ 0}` is a bijection.
-/
def IsPerfectDifferenceSet (D : Set ℕ) (n : ℕ) : Prop :=
  D.offDiag.BijOn (fun (a, b) => (a - b : ZMod n)) {x : ZMod n | x ≠ 0}

namespace Erdos1194

/-- `IsPerfectDifferenceSetInt A` says that `A` is a set of positive integers such that every
nonzero integer is `a - b` for exactly one pair `(a, b)` of distinct elements of `A`. -/
def IsPerfectDifferenceSetInt (A : Set ℕ) : Prop :=
  0 ∉ A ∧ IsPerfectDifferenceSet A 0

/-- `IsLargerElement A n a` says that `a` is the larger element of a representation
`n = a - b` with `a, b ∈ A`. -/
def IsLargerElement (A : Set ℕ) (n a : ℕ) : Prop :=
  a ∈ A ∧ ∃ b ∈ A, a = b + n

/-- `HasLargeElement A f` says that `a_n ≥ f(n)` for infinitely many `n`. -/
def HasLargeElement (A : Set ℕ) (f : ℕ → ℝ) : Prop :=
  ∃ᶠ n in atTop, ∃ a, IsLargerElement A n a ∧ f n ≤ a

private def IsSidonLoc (A : Set ℕ) : Prop :=
  ∀ a₁ ∈ A, ∀ a₂ ∈ A, ∀ b₁ ∈ A, ∀ b₂ ∈ A,
    a₁ + b₁ = a₂ + b₂ → (a₁ = a₂ ∧ b₁ = b₂) ∨ (a₁ = b₂ ∧ b₁ = a₂)

private lemma isSidonLoc_of_perfectDiff {A : Set ℕ} (hA : IsPerfectDifferenceSetInt A) :
    IsSidonLoc A := by
  intro a₁ ha₁ a₂ ha₂ b₁ hb₁ b₂ hb₂ hsum
  by_cases h12 : a₁ = a₂
  · left; exact ⟨h12, by omega⟩
  · right
    have h21 : b₂ ≠ b₁ := by omega
    have hmem1 : (a₁, a₂) ∈ A.offDiag := Set.mem_offDiag.mpr ⟨ha₁, ha₂, h12⟩
    have hmem2 : (b₂, b₁) ∈ A.offDiag := Set.mem_offDiag.mpr ⟨hb₂, hb₁, h21⟩
    have heqZ : ((a₁ : ZMod 0) - (a₂ : ZMod 0)) = ((b₂ : ZMod 0) - (b₁ : ZMod 0)) := by
      change ((a₁ : ℤ) - (a₂ : ℤ)) = ((b₂ : ℤ) - (b₁ : ℤ))
      omega
    have hpair := hA.2.injOn hmem1 hmem2 heqZ
    exact ⟨congrArg Prod.fst hpair, (congrArg Prod.snd hpair).symm⟩

open scoped Classical in
private noncomputable def cnt (A : Set ℕ) (s e : ℕ) : ℕ := ((Finset.Ico s e).filter (· ∈ A)).card

private lemma cnt_add (A : Set ℕ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    cnt A a c = cnt A a b + cnt A b c := by
  classical
  unfold cnt
  rw [← Finset.Ico_union_Ico_eq_Ico hab hbc, Finset.filter_union,
    Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive a b c)

private lemma cnt_mono_left (A : Set ℕ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    cnt A b c ≤ cnt A a c := by
  rw [cnt_add A hab hbc]; omega

private lemma cnt_blocks (A : Set ℕ) (s u : ℕ) (q : ℕ) :
    cnt A s (s + q * u) = ∑ i ∈ Finset.range q, cnt A (s + i * u) (s + i * u + u) := by
  induction q with
  | zero => simp [cnt]
  | succ q ih =>
    rw [Finset.sum_range_succ, ← ih, show s + (q + 1) * u = s + q * u + u by ring,
      cnt_add A (b := s + q * u) (Nat.le_add_right _ _) (Nat.le_add_right _ _)]

private lemma block_bound {A : Set ℕ} (hA : IsSidonLoc A) {ι : Type*} (I : Finset ι)
    (st : ι → ℕ) (u : ℕ)
    (hdisj : ∀ x ∈ I, ∀ y ∈ I, ∀ a, st x ≤ a → a < st x + u → st y ≤ a → a < st y + u → x = y) :
    ∑ x ∈ I, (cnt A (st x) (st x + u) * cnt A (st x) (st x + u) - cnt A (st x) (st x + u))
      ≤ 2 * u := by
  classical
  set S : ι → Finset ℕ := fun x => (Finset.Ico (st x) (st x + u)).filter (· ∈ A) with hS
  have hcnt : ∀ x, cnt A (st x) (st x + u) = (S x).card := fun x => by simp only [cnt, hS]
  simp_rw [hcnt, ← Finset.offDiag_card, ← Finset.card_sigma]
  let f : (Σ _ : ι, ℕ × ℕ) → ℤ := fun p => (p.2.2 : ℤ) - p.2.1
  have hmaps : ∀ p ∈ I.sigma (fun x => (S x).offDiag), f p ∈ Finset.Ioo (-(u : ℤ)) u := by
    rintro ⟨x, a, a'⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_offDiag, hS, Finset.mem_filter, Finset.mem_Ico] at hp
    simp only [f, Finset.mem_Ioo]
    omega
  have hinj : Set.InjOn f (I.sigma (fun x => (S x).offDiag)) := by
    rintro ⟨x, a, a'⟩ hp ⟨y, c, c'⟩ hq hf
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_offDiag, hS,
      Finset.mem_filter, Finset.mem_Ico] at hp hq
    simp only [f] at hf
    have hsum : a' + c = c' + a := by omega
    rcases hA a' hp.2.2.1.2 c' hq.2.2.1.2 c hq.2.1.2 a hp.2.1.2 hsum with h | h
    · obtain ⟨h1, h2⟩ := h
      have hxy := hdisj x hp.1 y hq.1 a hp.2.1.1.1 hp.2.1.1.2 (h2 ▸ hq.2.1.1.1)
        (h2 ▸ hq.2.1.1.2)
      subst hxy; subst h1; subst h2; rfl
    · exact absurd h.1.symm hp.2.2.2
  calc (I.sigma (fun x => (S x).offDiag)).card ≤ (Finset.Ioo (-(u : ℤ)) u).card :=
        Finset.card_le_card_of_injOn f hmaps hinj
    _ ≤ 2 * u := by simp; omega

private lemma cnt_sq_le {A : Set ℕ} (hA : IsSidonLoc A) (R : ℕ) : cnt A 0 (R * R) ≤ 2 * R := by
  have h := block_bound hA (I := ({()} : Finset Unit)) (fun _ => 0) (R * R) (by intros; rfl)
  simp only [Finset.sum_singleton, zero_add] at h
  set X := cnt A 0 (R * R)
  by_contra hX
  push Not at hX
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp [X, cnt] at hX
  have h1 : X * X - X = X * (X - 1) := by rw [Nat.mul_sub_one]
  rw [h1] at h
  have : 2 * R * (2 * R) ≤ X * (X - 1) := Nat.mul_le_mul (by omega) (by omega)
  have : 0 < R * R := Nat.mul_pos hR hR
  nlinarith

private lemma cnt_telescope (A : Set ℕ) (f : ℕ → ℕ) (hf : Monotone f) {k n : ℕ} (hkn : k ≤ n) :
    ∑ j ∈ Finset.Ico k n, cnt A (f j) (f (j + 1)) = cnt A (f k) (f n) := by
  induction n, hkn using Nat.le_induction with
  | base => simp [cnt]
  | succ n hkn ih =>
    rw [Finset.sum_Ico_succ_top hkn, ih, ← cnt_add A (hf hkn) (hf (Nat.le_succ n))]

private lemma abel (a : ℕ → ℝ) {k n : ℕ} (hkn : k ≤ n) :
    ∑ j ∈ Finset.Ico k n, (a (j + 1) - a j) / 2 ^ j
      = ∑ j ∈ Finset.Ico (k + 1) (n + 1), a j / 2 ^ j + a n / 2 ^ n - a k / 2 ^ k := by
  induction n, hkn using Nat.le_induction with
  | base => simp
  | succ n hkn ih =>
    rw [Finset.sum_Ico_succ_top hkn, ih, Finset.sum_Ico_succ_top (by omega : k + 1 ≤ n + 1),
      pow_succ]
    field_simp
    ring

private lemma four_pow_eq (k j : ℕ) (hkj : k ≤ j) : 4 ^ (j - k) * 4 ^ k = 4 ^ j := by
  rw [← pow_add, Nat.sub_add_cancel hkj]

private lemma range_blocks (A : Set ℕ) (k j : ℕ) (hkj : k ≤ j) :
    cnt A (4 ^ j) (4 ^ (j + 1)) = ∑ i ∈ Finset.range (3 * 4 ^ (j - k)),
      cnt A (4 ^ j + i * 4 ^ k) (4 ^ j + i * 4 ^ k + 4 ^ k) := by
  rw [← cnt_blocks]
  congr 1
  rw [mul_assoc, four_pow_eq k j hkj, pow_succ]; ring

private lemma range_sum {A : Set ℕ} (hA : IsSidonLoc A) (k : ℕ) :
    ∑ j ∈ Finset.Ico k (2 * k), ((cnt A (4 ^ j) (4 ^ (j + 1)) : ℝ)) ^ 2 / 4 ^ j ≤ 12 := by
  set u := 4 ^ k with hu
  set X : ℕ → ℕ → ℕ := fun j i => cnt A (4 ^ j + i * u) (4 ^ j + i * u + u) with hX
  set I := (Finset.Ico k (2 * k)).sigma (fun j => Finset.range (3 * 4 ^ (j - k))) with hI
  have hwin : ∀ j ∈ Finset.Ico k (2 * k), ∀ i ∈ Finset.range (3 * 4 ^ (j - k)),
      4 ^ j + i * u + u ≤ 4 ^ (j + 1) := by
    intro j hj i hi
    simp only [Finset.mem_Ico, Finset.mem_range] at hj hi
    have h1 : (i + 1) * u ≤ 3 * 4 ^ (j - k) * u := Nat.mul_le_mul_right _ hi
    have h2 : 3 * 4 ^ (j - k) * u = 3 * 4 ^ j := by
      rw [hu, mul_assoc, four_pow_eq k j hj.1]
    rw [pow_succ]; nlinarith
  have hblock := block_bound hA I (fun p => 4 ^ p.1 + p.2 * u) u (by
    rintro ⟨j, i⟩ hp ⟨j', i'⟩ hq a h1 h2 h3 h4
    simp only [hI, Finset.mem_sigma] at hp hq
    have w1 := hwin j hp.1 i hp.2
    have w2 := hwin j' hq.1 i' hq.2
    simp only at h1 h2 h3 h4
    have hjj : j = j' := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · have : 4 ^ (j + 1) ≤ 4 ^ j' := Nat.pow_le_pow_right (by norm_num) h
        omega
      · have : 4 ^ (j' + 1) ≤ 4 ^ j := Nat.pow_le_pow_right (by norm_num) h
        omega
    subst hjj
    have hu0 : 0 < u := by positivity
    have hii : i = i' := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · have : (i + 1) * u ≤ i' * u := Nat.mul_le_mul_right _ h
        nlinarith
      · have : (i' + 1) * u ≤ i * u := Nat.mul_le_mul_right _ h
        nlinarith
    subst hii; rfl)
  rw [Finset.sum_sigma] at hblock
  change ∑ j ∈ _, ∑ i ∈ _, (X j i * X j i - X j i) ≤ 2 * u at hblock
  have htot : ∑ j ∈ Finset.Ico k (2 * k), ∑ i ∈ Finset.range (3 * 4 ^ (j - k)), X j i ≤ 2 * u := by
    have : ∑ j ∈ Finset.Ico k (2 * k), ∑ i ∈ Finset.range (3 * 4 ^ (j - k)), X j i
        = cnt A (4 ^ k) (4 ^ (2 * k)) := by
      rw [← cnt_telescope A (fun j => 4 ^ j) (pow_right_mono₀ (by norm_num)) (by omega :
        k ≤ 2 * k)]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [range_blocks A k j (Finset.mem_Ico.1 hj).1]
    rw [this]
    calc cnt A (4 ^ k) (4 ^ (2 * k)) ≤ cnt A 0 (4 ^ (2 * k)) :=
          cnt_mono_left A (Nat.zero_le _) (Nat.pow_le_pow_right (by norm_num) (by omega))
      _ = cnt A 0 (u * u) := by rw [hu, ← pow_add, two_mul]
      _ ≤ 2 * u := cnt_sq_le hA u
  have hsq : ∑ j ∈ Finset.Ico k (2 * k), ∑ i ∈ Finset.range (3 * 4 ^ (j - k)), X j i ^ 2 ≤ 4 * u := by
    have : ∀ j i, X j i ^ 2 = (X j i * X j i - X j i) + X j i := fun j i => by
      rw [sq, Nat.sub_add_cancel (Nat.le_mul_self _)]
    simp_rw [this, Finset.sum_add_distrib]
    omega
  have hcs : ∀ j ∈ Finset.Ico k (2 * k), ((cnt A (4 ^ j) (4 ^ (j + 1)) : ℝ)) ^ 2 / 4 ^ j
      ≤ 3 * (∑ i ∈ Finset.range (3 * 4 ^ (j - k)), (X j i : ℝ) ^ 2) / u := by
    intro j hj
    have hkj := (Finset.mem_Ico.1 hj).1
    rw [range_blocks A k j hkj]
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.range (3 * 4 ^ (j - k)))
      (f := fun i => (X j i : ℝ))
    simp only [Finset.card_range] at h
    push_cast
    have h4 : (4 : ℝ) ^ j = 4 ^ (j - k) * u := by
      rw [hu]; exact_mod_cast (four_pow_eq k j hkj).symm
    have hu0 : (0 : ℝ) < u := by positivity
    rw [h4, div_le_div_iff₀ (by positivity) hu0]
    calc (∑ i ∈ Finset.range (3 * 4 ^ (j - k)), (X j i : ℝ)) ^ 2 * u
        ≤ ((3 * 4 ^ (j - k) : ℕ) : ℝ) * (∑ i ∈ Finset.range (3 * 4 ^ (j - k)),
            (X j i : ℝ) ^ 2) * u := by gcongr
      _ = _ := by push_cast; ring
  calc ∑ j ∈ Finset.Ico k (2 * k), ((cnt A (4 ^ j) (4 ^ (j + 1)) : ℝ)) ^ 2 / 4 ^ j
      ≤ ∑ j ∈ Finset.Ico k (2 * k),
          3 * (∑ i ∈ Finset.range (3 * 4 ^ (j - k)), (X j i : ℝ) ^ 2) / u :=
        Finset.sum_le_sum hcs
    _ = 3 * (∑ j ∈ Finset.Ico k (2 * k), ∑ i ∈ Finset.range (3 * 4 ^ (j - k)),
          (X j i : ℝ) ^ 2) / u := by rw [← Finset.sum_div, Finset.mul_sum]
    _ ≤ 3 * (4 * u) / u := by
        gcongr
        exact_mod_cast hsq
    _ = 12 := by
        have : (u : ℝ) ≠ 0 := by positivity
        field_simp; ring

private lemma sidon_key {A : Set ℕ} (hA : IsSidonLoc A) (r : ℕ) (hr : 1 ≤ r)
    (h : ∀ j ∈ Finset.Ico (r ^ 2 + 1) (2 * r ^ 2 + 1),
      (10 : ℝ) / r < (cnt A 0 (4 ^ j) : ℝ) / 2 ^ j) : False := by
  set k := r ^ 2 with hk
  set a : ℕ → ℝ := fun j => (cnt A 0 (4 ^ j) : ℝ) with ha
  have hn : ∀ j, (cnt A (4 ^ j) (4 ^ (j + 1)) : ℝ) = a (j + 1) - a j := fun j => by
    simp only [ha]
    rw [cnt_add A (Nat.zero_le (4 ^ j)) (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ j))]
    push_cast; ring
  set L := ∑ j ∈ Finset.Ico k (2 * k), (a (j + 1) - a j) / 2 ^ j with hL
  have hup : L ^ 2 ≤ 12 * k := by
    have h1 := sq_sum_le_card_mul_sum_sq (s := Finset.Ico k (2 * k))
      (f := fun j => (a (j + 1) - a j) / 2 ^ j)
    have h2 := range_sum hA k
    simp only [Nat.card_Ico, show 2 * k - k = k by omega] at h1
    have h3 : ∑ i ∈ Finset.Ico k (2 * k), ((a (i + 1) - a i) / 2 ^ i) ^ 2
        = ∑ j ∈ Finset.Ico k (2 * k), ((cnt A (4 ^ j) (4 ^ (j + 1)) : ℝ)) ^ 2 / 4 ^ j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hn, div_pow, ← pow_mul, pow_mul']; norm_num
    rw [h3] at h1
    calc L ^ 2 ≤ (k : ℝ) * _ := h1
      _ ≤ k * 12 := by gcongr
      _ = 12 * k := by ring
  have hak : a k / 2 ^ k ≤ 2 := by
    have : cnt A 0 (4 ^ k) ≤ 2 * 2 ^ k := by
      have := cnt_sq_le hA (2 ^ k)
      rwa [← mul_pow, show 2 * 2 = 4 by norm_num] at this
    rw [div_le_iff₀ (by positivity)]
    simp only [ha]; exact_mod_cast this
  have hsum : (10 : ℝ) * r ≤ ∑ j ∈ Finset.Ico (k + 1) (2 * k + 1), a j / 2 ^ j := by
    calc (10 : ℝ) * r = ∑ _j ∈ Finset.Ico (k + 1) (2 * k + 1), (10 : ℝ) / r := by
          rw [Finset.sum_const, Nat.card_Ico, show 2 * k + 1 - (k + 1) = k by omega, hk]
          have : (r : ℝ) ≠ 0 := by positivity
          simp only [nsmul_eq_mul]; push_cast; field_simp
      _ ≤ _ := Finset.sum_le_sum fun j hj => (h j hj).le
  have hlow : 10 * r - 2 ≤ L := by
    rw [hL, abel a (by omega : k ≤ 2 * k)]
    have : 0 ≤ a (2 * k) / 2 ^ (2 * k) := by simp only [ha]; positivity
    linarith
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hk' : (k : ℝ) = (r : ℝ) ^ 2 := by simp [hk]
  rw [hk'] at hup
  nlinarith

private lemma exists_isLargerElement {A : Set ℕ} (hA : IsPerfectDifferenceSetInt A)
    {n : ℕ} (hn : 0 < n) : ∃ a, IsLargerElement A n a := by
  have hn' : (n : ZMod 0) ∈ {x : ZMod 0 | x ≠ 0} := by
    simpa [ZMod.natCast_eq_zero_iff] using hn.ne'
  obtain ⟨⟨a, b⟩, ⟨ha, hb, -⟩, hab⟩ := hA.2.surjOn hn'
  refine ⟨a, ha, b, hb, ?_⟩
  have h : ((a : ℤ) - b : ℤ) = n := hab
  omega

/--
For every perfect difference set `A` over `ℤ` and every `C : ℝ`, `a_n ≥ C * n` holds for
infinitely many `n` (Erdős [Er80, p. 100]).
-/
theorem erdos_1194.variants.limsup_eq_top :
    ∀ A : Set ℕ, IsPerfectDifferenceSetInt A → ∀ C : ℝ, HasLargeElement A (fun n ↦ C * n) := by
  classical
  intro A hA C
  by_contra hnot
  unfold HasLargeElement at hnot
  rw [Filter.not_frequently, Filter.eventually_atTop] at hnot
  obtain ⟨N₀, hN₀⟩ := hnot
  obtain ⟨M, hM⟩ := exists_nat_gt (max C 1)
  have hM_pos : 1 ≤ M := by
    have : (1 : ℝ) < (M : ℝ) := lt_of_le_of_lt (le_max_right C 1) hM
    exact_mod_cast this.le
  have hCM : C < (M : ℝ) := lt_of_le_of_lt (le_max_left C 1) hM
  -- Every `n ≥ max N₀ 1` has `a_n < M * n`.
  set N₁ := max N₀ 1
  have hbound : ∀ n, N₁ ≤ n → ∃ a b, a ∈ A ∧ b ∈ A ∧ a = b + n ∧ a < M * n := by
    intro n hn
    have hn_pos_nat : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right N₀ 1) hn)
    obtain ⟨a, ha, b, hb, hab⟩ := exists_isLargerElement hA hn_pos_nat
    have hlt : ¬ (C * (n : ℝ) ≤ (a : ℝ)) := fun hle =>
      hN₀ n (le_trans (le_max_left _ _) hn) ⟨a, ⟨ha, b, hb, hab⟩, hle⟩
    have ha_lt_R : (a : ℝ) < (M : ℝ) * (n : ℝ) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos_nat
      linarith [mul_lt_mul_of_pos_right hCM hn_pos]
    have ha_lt : a < M * n := by exact_mod_cast ha_lt_R
    exact ⟨a, b, ha, hb, hab, ha_lt⟩
  -- Hence for any `X`, every `n ∈ Icc N₁ (X / M)` is a difference `a - b` of elements in `A ∩ Ico 0 X`.
  have hcnt_sq : ∀ X : ℕ, X / M - N₁ ≤ cnt A 0 X * cnt A 0 X := by
    intro X
    set S := (Finset.Ico 0 X).filter (· ∈ A)
    have hS : S.card = cnt A 0 X := rfl
    rw [← hS, ← Finset.card_product]
    let g : ℕ → ℕ × ℕ := fun n =>
      if h : N₁ ≤ n then
        let a := Classical.choose (hbound n h)
        let b := Classical.choose (Classical.choose_spec (hbound n h))
        (a, b)
      else (0, 0)
    have hmaps : ∀ n ∈ Finset.Ico N₁ (X / M), g n ∈ S ×ˢ S := by
      intro n hn
      have hn1 : N₁ ≤ n := (Finset.mem_Ico.mp hn).1
      have hn2 : n < X / M := (Finset.mem_Ico.mp hn).2
      simp only [g, hn1, ↓reduceDIte, Finset.mem_product]
      have hspec := Classical.choose_spec (Classical.choose_spec (hbound n hn1))
      have ha_lt : Classical.choose (hbound n hn1) < X := by
        have hmul : M * n < X := by
          have : M * n + M ≤ M * (X / M) := by
            have : n + 1 ≤ X / M := hn2
            calc M * n + M = M * (n + 1) := by ring
              _ ≤ M * (X / M) := Nat.mul_le_mul_left M this
          have hdiv : M * (X / M) ≤ X := Nat.mul_div_le X M
          omega
        omega
      have hb_lt : Classical.choose (Classical.choose_spec (hbound n hn1)) < X := by omega
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le _, ha_lt⟩, hspec.1⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le _, hb_lt⟩, hspec.2.1⟩⟩
    have hinj : Set.InjOn g (Finset.Ico N₁ (X / M)) := by
      intro n₁ hn₁ n₂ hn₂ heq
      have h1 : N₁ ≤ n₁ := (Finset.mem_Ico.mp hn₁).1
      have h2 : N₁ ≤ n₂ := (Finset.mem_Ico.mp hn₂).1
      simp only [g, h1, h2, ↓reduceDIte, Prod.mk.injEq] at heq
      have hs1 := Classical.choose_spec (Classical.choose_spec (hbound n₁ h1))
      have hs2 := Classical.choose_spec (Classical.choose_spec (hbound n₂ h2))
      omega
    have hcard := Finset.card_le_card_of_injOn g hmaps hinj
    simpa [Nat.card_Ico] using hcard
  -- Pick `r = 20 * M + N₁ + 2` so `r^2 > 200 * M` and `4 ^ (r^2 + 1) / M ≥ 2 * N₁`.
  let r : ℕ := 20 * M + N₁ + 2
  have hSid := isSidonLoc_of_perfectDiff hA
  apply sidon_key hSid r (by omega)
  intro j hj
  have hj1 : r ^ 2 + 1 ≤ j := (Finset.mem_Ico.mp hj).1
  have hpow_ge : 4 * M * N₁ + 4 * M ≤ 4 ^ j := by
    have hpow_j : j < 4 ^ j := Nat.lt_pow_self (by norm_num)
    have hr2 : 4 * M * N₁ + 4 * M ≤ r ^ 2 := by
      dsimp only [r]; nlinarith
    omega
  have hdiv_ge : 4 ^ j / (2 * M) ≤ 4 ^ j / M - N₁ := by
    have h1 : 2 * M * (4 ^ j / (2 * M)) ≤ 4 ^ j := Nat.mul_div_le (4 ^ j) (2 * M)
    have h2 : 4 ^ j < M * (4 ^ j / M + 1) := Nat.lt_mul_div_succ (4 ^ j) (by omega)
    have h3 : 4 ^ j / M ≥ 2 * (4 ^ j / (2 * M)) := by
      have : M * (2 * (4 ^ j / (2 * M))) ≤ 4 ^ j := by nlinarith
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
    have h4 : N₁ ≤ 4 ^ j / (2 * M) := (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
    omega
  have hcnt2 : 4 ^ j / (2 * M) ≤ cnt A 0 (4 ^ j) * cnt A 0 (4 ^ j) :=
    hdiv_ge.trans (hcnt_sq (4 ^ j))
  have hcnt_real : ((4 ^ j : ℕ) : ℝ) / (3 * (M : ℝ)) ≤ (cnt A 0 (4 ^ j) : ℝ) ^ 2 := by
    have h3 : 4 ^ j ≤ 3 * M * (4 ^ j / (2 * M)) := by
      have hrem : 4 ^ j < 2 * M * (4 ^ j / (2 * M) + 1) := Nat.lt_mul_div_succ (4 ^ j) (by omega)
      have hge2 : 2 ≤ 4 ^ j / (2 * M) := (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
      nlinarith
    have h3R : ((4 ^ j : ℕ) : ℝ) ≤ 3 * (M : ℝ) * ((cnt A 0 (4 ^ j) : ℝ) ^ 2) := by
      have hnat : 4 ^ j ≤ 3 * M * (cnt A 0 (4 ^ j) * cnt A 0 (4 ^ j)) :=
        h3.trans (Nat.mul_le_mul_left (3 * M) hcnt2)
      have hcast : ((4 ^ j : ℕ) : ℝ) ≤ ((3 * M * (cnt A 0 (4 ^ j) * cnt A 0 (4 ^ j)) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at hcast ⊢
      rw [sq]
      linarith
    rw [div_le_iff₀ (by positivity)]
    linarith
  -- Since `r ≥ 20 * M + 2`, `100 * 3 * M = 300 * M < 400 * M^2 < r^2`, so `(10 / r)^2 < 1 / (3 * M)`.
  have h100 : (100 : ℝ) * (3 * (M : ℝ)) < (r : ℝ) ^ 2 := by
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
    have hr_ge : 20 * (M : ℝ) + 2 ≤ (r : ℝ) := by
      dsimp only [r]; push_cast; linarith
    nlinarith
  have hsq_lt : ((10 : ℝ) / (r : ℝ)) ^ 2 < ((cnt A 0 (4 ^ j) : ℝ) / (2 : ℝ) ^ j) ^ 2 := by
    have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
    have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    have h4j : ((4 ^ j : ℕ) : ℝ) = ((2 : ℝ) ^ j) ^ 2 := by
      push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [div_pow, div_pow, ← h4j]
    have h1 : (10 : ℝ) ^ 2 / (r : ℝ) ^ 2 < 1 / (3 * (M : ℝ)) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith
    have h2 : 1 / (3 * (M : ℝ)) ≤ (cnt A 0 (4 ^ j) : ℝ) ^ 2 / ((4 ^ j : ℕ) : ℝ) := by
      rw [le_div_iff₀ (by positivity), one_div_mul_eq_div]
      exact hcnt_real
    exact lt_of_lt_of_le h1 h2
  nlinarith [div_nonneg (Nat.cast_nonneg (cnt A 0 (4 ^ j))) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ j),
    div_nonneg (by norm_num : (0 : ℝ) ≤ 10) (by positivity : (0 : ℝ) ≤ (r : ℝ))]


end Erdos1194
