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

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Suffix-prefix avoidance bound (Zakharov 2026)

Formal proof of `SuffixPrefixAvoidance.suffix_prefix_avoidance_bound`:
if $A, B \subseteq [q]^n$ ($q, n \ge 1$) have no nonempty suffix of a word in $A$ matching a
prefix of a word in $B$, then $|A| \cdot |B| \le q^{2n} / (e n)$.
-/

@[expose] public section

open Finset Real

namespace SuffixPrefixAvoidance

variable {n q : ℕ}

/-- The suffix of a word `w : Fin n → Fin q` of length `k + 1` (the last `k + 1` characters). -/
def wordSuffix (w : Fin n → Fin q) (k : Fin n) : Fin (k + 1) → Fin q :=
  fun i => w ⟨n - k - 1 + i,
    Nat.lt_of_lt_of_eq (Nat.add_lt_add_left i.isLt _)
      ((congrArg (· + (k.val + 1)) (Nat.sub_sub n k.val 1)).trans (Nat.sub_add_cancel k.isLt))⟩

/-- The prefix of a word `w : Fin n → Fin q` of length `k + 1` (the first `k + 1` characters). -/
def wordPrefix (w : Fin n → Fin q) (k : Fin n) : Fin (k + 1) → Fin q :=
  fun i => w ⟨i, Nat.lt_of_lt_of_le i.isLt k.isLt⟩

/-- Two sets of words $A, B$ over `Fin q` of length `n` are suffix-prefix avoiding if no
nonempty suffix of any word in $A$ equals any prefix of any word in $B$ of the same length. -/
def IsSuffixPrefixAvoiding (A B : Finset (Fin n → Fin q)) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ∀ k : Fin n, wordSuffix a k ≠ wordPrefix b k

section Helpers

/-- Take the prefix of length `k` of a word of length `m` (`k ≤ m`). -/
private def takePrefix {m k q : ℕ} (h : k ≤ m) (w : Fin m → Fin q) : Fin k → Fin q :=
  fun i => w ⟨i.val, by omega⟩

/-- Take the suffix of length `k` of a word of length `m` (`k ≤ m`). -/
private def takeSuffix {m k q : ℕ} (h : k ≤ m) (w : Fin m → Fin q) : Fin k → Fin q :=
  fun i => w ⟨m - k + i.val, by omega⟩

/-- Set of length-`m` suffixes of words in `A` (`m ≤ n`). -/
private def suffixSet {n q : ℕ} (A : Finset (Fin n → Fin q)) (m : ℕ) (hm : m ≤ n) :
    Finset (Fin m → Fin q) :=
  A.image (takeSuffix hm)

/-- Set of length-`m` words avoiding every nonempty prefix in `suffixSet A k` (`1 ≤ k ≤ m`). -/
private noncomputable def safeSet {n q : ℕ} (A : Finset (Fin n → Fin q)) (m : ℕ) (hm : m ≤ n) :
    Finset (Fin m → Fin q) :=
  open scoped Classical in
  Finset.univ.filter fun w =>
    ∀ (k : ℕ) (_ : 1 ≤ k) (hkm : k ≤ m),
      takePrefix hkm w ∉ suffixSet A k (le_trans hkm hm)

/-- Set of length-`m` words in `suffixSet A m` whose `(m - 1)`-prefix is safe (`m ≤ n`). -/
private noncomputable def firstHitSet {n q : ℕ} (A : Finset (Fin n → Fin q)) (m : ℕ)
    (hm : m ≤ n) : Finset (Fin m → Fin q) :=
  open scoped Classical in
  Finset.univ.filter fun w =>
    takePrefix (Nat.sub_le m 1) w ∈ safeSet A (m - 1) (le_trans (Nat.sub_le m 1) hm) ∧
      w ∈ suffixSet A m hm

private lemma mem_safeSet_iff {n q : ℕ} {A : Finset (Fin n → Fin q)} {m : ℕ} {hm : m ≤ n}
    {w : Fin m → Fin q} :
    w ∈ safeSet A m hm ↔
      ∀ (k : ℕ) (_ : 1 ≤ k) (hkm : k ≤ m),
        takePrefix hkm w ∉ suffixSet A k (le_trans hkm hm) := by
  unfold safeSet
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private lemma mem_firstHitSet_iff {n q : ℕ} {A : Finset (Fin n → Fin q)} {m : ℕ} {hm : m ≤ n}
    {w : Fin m → Fin q} :
    w ∈ firstHitSet A m hm ↔
      takePrefix (Nat.sub_le m 1) w ∈ safeSet A (m - 1) (le_trans (Nat.sub_le m 1) hm) ∧
        w ∈ suffixSet A m hm := by
  unfold firstHitSet
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private lemma takeSuffix_trans {n m k q : ℕ} (hkm : k ≤ m) (hmn : m ≤ n)
    (a : Fin n → Fin q) :
    takeSuffix hkm (takeSuffix hmn a) = takeSuffix (le_trans hkm hmn) a := by
  funext i
  simp only [takeSuffix]
  congr 1
  exact Fin.ext (by simp only; omega)

private lemma takePrefix_trans {m k j q : ℕ} (hjk : j ≤ k) (hkm : k ≤ m)
    (w : Fin m → Fin q) :
    takePrefix hjk (takePrefix hkm w) = takePrefix (le_trans hjk hkm) w := by
  funext i
  rfl

private lemma suffixSet_zero_card {n q : ℕ} {A : Finset (Fin n → Fin q)} (hA : A.Nonempty) :
    (suffixSet A 0 (Nat.zero_le n)).card = 1 := by
  have heq : suffixSet A 0 (Nat.zero_le n) = {Fin.elim0} := by
    ext w
    simp only [suffixSet, Finset.mem_image, Finset.mem_singleton]
    constructor
    · rintro ⟨_, _, rfl⟩
      funext i
      exact Fin.elim0 i
    · intro hw
      obtain ⟨a, ha⟩ := hA
      refine ⟨a, ha, ?_⟩
      rw [hw]
      funext i
      exact Fin.elim0 i
  rw [heq, Finset.card_singleton]

private lemma suffixSet_n_card {n q : ℕ} (A : Finset (Fin n → Fin q)) :
    (suffixSet A n (le_refl n)).card = A.card := by
  have heq : suffixSet A n (le_refl n) = A := by
    ext w
    simp only [suffixSet, Finset.mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩
      have : takeSuffix (le_refl n) a = a := by
        funext i; simp only [takeSuffix]; congr 1; exact Fin.ext (by simp only; omega)
      rwa [this]
    · intro hw
      refine ⟨w, hw, ?_⟩
      funext i; simp only [takeSuffix]; congr 1; exact Fin.ext (by simp only; omega)
  rw [heq]

private lemma safeSet_zero_card {n q : ℕ} (A : Finset (Fin n → Fin q)) :
    (safeSet A 0 (Nat.zero_le n)).card = 1 := by
  have heq : safeSet A 0 (Nat.zero_le n) = Finset.univ := by
    ext w
    simp only [mem_safeSet_iff, Finset.mem_univ, iff_true]
    intro k hk1 hk0
    omega
  rw [heq, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_zero]

private lemma card_le_suffixSet_mul_pow {n q : ℕ} (A : Finset (Fin n → Fin q))
    (m : ℕ) (hm : m ≤ n) :
    A.card ≤ q ^ (n - m) * (suffixSet A m hm).card := by
  let f : (Fin n → Fin q) → (Fin (n - m) → Fin q) × (Fin m → Fin q) :=
    fun w => (takePrefix (Nat.sub_le n m) w, takeSuffix hm w)
  have hinj : Function.Injective f := by
    intro w1 w2 h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    funext i
    by_cases hi : i.val < n - m
    · exact congrFun h1 ⟨i.val, hi⟩
    · have hi' : i.val - (n - m) < m := by omega
      have hval := congrFun h2 ⟨i.val - (n - m), hi'⟩
      dsimp only [f, takeSuffix] at hval
      have hidx : (⟨n - m + (i.val - (n - m)), by omega⟩ : Fin n) = i :=
        Fin.ext (by simp only; omega)
      rwa [hidx] at hval
  have hsub : A.image f ⊆ (Finset.univ : Finset (Fin (n - m) → Fin q)) ×ˢ suffixSet A m hm := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨a, ha, rfl⟩⟩
  calc A.card = (A.image f).card := (Finset.card_image_of_injective A hinj).symm
    _ ≤ ((Finset.univ : Finset (Fin (n - m) → Fin q)) ×ˢ suffixSet A m hm).card :=
        Finset.card_le_card hsub
    _ = q ^ (n - m) * (suffixSet A m hm).card := by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin]

private lemma subset_safeSet_of_avoiding {n q : ℕ} {A B : Finset (Fin n → Fin q)}
    (h : IsSuffixPrefixAvoiding A B) :
    B ⊆ safeSet A n (le_refl n) := by
  intro b hb
  rw [mem_safeSet_iff]
  intro k hk1 hkn hmem
  rcases Finset.mem_image.mp hmem with ⟨a, ha, heq⟩
  let k' : Fin n := ⟨k - 1, by omega⟩
  apply h a ha b hb k'
  funext i
  have hi : i.val < k := by
    have := i.isLt
    dsimp only [k'] at this
    omega
  have hfun := congrFun heq ⟨i.val, hi⟩
  simp only [wordSuffix, wordPrefix, takeSuffix, takePrefix] at hfun ⊢
  have hidx : (⟨n - k' - 1 + i, by omega⟩ : Fin n) = ⟨n - k + i.val, by omega⟩ :=
    Fin.ext (by dsimp [k']; omega)
  rw [hidx]
  exact hfun

/-- Exact partition: `|U_m| + |D_m| = |U_{m-1}| * q` for `1 ≤ m ≤ n`. -/
private lemma card_safeSet_add_firstHitSet {n q : ℕ} (A : Finset (Fin n → Fin q))
    (m : ℕ) (hm1 : 1 ≤ m) (hm : m ≤ n) :
    (safeSet A m hm).card + (firstHitSet A m hm).card =
      (safeSet A (m - 1) (le_trans (Nat.sub_le m 1) hm)).card * q := by
  let P : Finset (Fin m → Fin q) := Finset.univ.filter fun w =>
    takePrefix (Nat.sub_le m 1) w ∈ safeSet A (m - 1) (le_trans (Nat.sub_le m 1) hm)
  have hdisj : Disjoint (safeSet A m hm) (firstHitSet A m hm) := by
    rw [Finset.disjoint_left]
    intro w hwU hwD
    have hnot := (mem_safeSet_iff.mp hwU) m hm1 (le_refl m)
    have hmem := (mem_firstHitSet_iff.mp hwD).2
    have hpre : takePrefix (le_refl m) w = w := by funext i; rfl
    rw [hpre] at hnot
    exact hnot hmem
  have hunion : safeSet A m hm ∪ firstHitSet A m hm = P := by
    ext w
    simp only [Finset.mem_union, mem_safeSet_iff, mem_firstHitSet_iff, P, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro (hU | ⟨hpre, _⟩)
      · intro k hk1 hk
        have hkm : k ≤ m := le_trans hk (Nat.sub_le m 1)
        rw [takePrefix_trans hk (Nat.sub_le m 1)]
        exact hU k hk1 hkm
      · exact hpre
    · intro hpre
      by_cases hmem : w ∈ suffixSet A m hm
      · exact Or.inr ⟨hpre, hmem⟩
      · left
        intro k hk1 hkm
        by_cases hkm' : k = m
        · subst hkm'
          have htriv : takePrefix (le_refl k) w = w := by funext i; rfl
          rwa [htriv]
        · have hk : k ≤ m - 1 := by omega
          have := hpre k hk1 hk
          rwa [takePrefix_trans hk (Nat.sub_le m 1)] at this
  have hPcard : P.card = (safeSet A (m - 1) (le_trans (Nat.sub_le m 1) hm)).card * q := by
    let g : (Fin m → Fin q) → (Fin (m - 1) → Fin q) × Fin q :=
      fun w => (takePrefix (Nat.sub_le m 1) w, w ⟨m - 1, by omega⟩)
    have hinj : Function.Injective g := by
      intro w1 w2 h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      funext i
      by_cases hi : i.val < m - 1
      · exact congrFun h1 ⟨i.val, hi⟩
      · have hi' : i = ⟨m - 1, by omega⟩ := Fin.ext (by simp only; omega)
        rw [hi']
        exact h2
    have himg : P.image g =
        safeSet A (m - 1) (le_trans (Nat.sub_le m 1) hm) ×ˢ (Finset.univ : Finset (Fin q)) := by
      ext ⟨u, c⟩
      simp only [Finset.mem_image, P, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_product, and_true]
      constructor
      · rintro ⟨w, hw, hgw⟩
        have : u = takePrefix (Nat.sub_le m 1) w := (congrArg Prod.fst hgw).symm
        rwa [this]
      · intro hu
        let w : Fin m → Fin q := fun i =>
          if hi : i.val < m - 1 then u ⟨i.val, hi⟩ else c
        have hwpre : takePrefix (Nat.sub_le m 1) w = u := by
          funext i
          simp only [takePrefix, w, i.isLt, ↓reduceDIte]
        refine ⟨w, ?_, ?_⟩
        · rwa [hwpre]
        · apply Prod.ext hwpre
          simp [g, w]
    rw [← Finset.card_image_of_injective P hinj, himg, Finset.card_product,
      Finset.card_univ, Fintype.card_fin]
  rw [← Finset.card_union_of_disjoint hdisj, hunion, hPcard]

/-- Convolution bound: `|S_m| ≤ ∑_{k=1}^m |D_k| * |S_{m-k}|` for `1 ≤ m ≤ n`. -/
private lemma card_suffixSet_le_conv {n q : ℕ} (A : Finset (Fin n → Fin q))
    (m : ℕ) (hm1 : 1 ≤ m) (hm : m ≤ n) :
    (suffixSet A m hm).card ≤
      ∑ k ∈ Finset.Icc 1 m,
        if hk : 1 ≤ k ∧ k ≤ m then
          (firstHitSet A k (le_trans hk.2 hm)).card *
            (suffixSet A (m - k) (le_trans (Nat.sub_le m k) hm)).card
        else 0 := by
  classical
  have hex_hit : ∀ (w : Fin m → Fin q), w ∈ suffixSet A m hm →
      ∃ k, 1 ≤ k ∧ ∃ hkm : k ≤ m, takePrefix hkm w ∈ suffixSet A k (le_trans hkm hm) := by
    intro w hw
    exact ⟨m, hm1, le_refl m, by
      have : takePrefix (le_refl m) w = w := by funext i; rfl
      rwa [this]⟩
  let minHit (w : Fin m → Fin q) (hw : w ∈ suffixSet A m hm) : ℕ :=
    Nat.find (hex_hit w hw)
  have hmin_spec : ∀ (w : Fin m → Fin q) (hw : w ∈ suffixSet A m hm),
      1 ≤ minHit w hw ∧ ∃ hkm : minHit w hw ≤ m,
        takePrefix hkm w ∈ firstHitSet A (minHit w hw) (le_trans hkm hm) := by
    intro w hw
    obtain ⟨hk1, hkm, hmem⟩ := Nat.find_spec (hex_hit w hw)
    refine ⟨hk1, hkm, ?_⟩
    rw [mem_firstHitSet_iff]
    refine ⟨?_, hmem⟩
    rw [mem_safeSet_iff]
    intro j hj1 hjk hmemj
    have hlt : j < minHit w hw := by omega
    apply Nat.find_min (hex_hit w hw) hlt
    refine ⟨hj1, le_trans (le_trans hjk (Nat.sub_le _ 1)) hkm, ?_⟩
    have htr : takePrefix (le_trans (le_trans hjk (Nat.sub_le _ 1)) hkm) w =
        takePrefix hjk (takePrefix (Nat.sub_le _ 1) (takePrefix hkm w)) := by
      funext i; rfl
    rw [htr]
    exact hmemj
  let F (k : ℕ) : Finset (Fin m → Fin q) :=
    (suffixSet A m hm).filter fun w =>
      if hw : w ∈ suffixSet A m hm then minHit w hw = k else False
  have hS_eq : suffixSet A m hm = (Finset.Icc 1 m).biUnion F := by
    ext w
    simp only [Finset.mem_biUnion, Finset.mem_Icc, F, Finset.mem_filter]
    constructor
    · intro hw
      obtain ⟨hk1, hkm, _⟩ := hmin_spec w hw
      exact ⟨minHit w hw, ⟨hk1, hkm⟩, hw, by simp [hw]⟩
    · rintro ⟨_, _, hw, _⟩
      exact hw
  have hF_le : ∀ k ∈ Finset.Icc 1 m,
      (F k).card ≤
        if hk : 1 ≤ k ∧ k ≤ m then
          (firstHitSet A k (le_trans hk.2 hm)).card *
            (suffixSet A (m - k) (le_trans (Nat.sub_le m k) hm)).card
        else 0 := by
    intro k hkmem
    have hk : 1 ≤ k ∧ k ≤ m := Finset.mem_Icc.mp hkmem
    simp only [hk, and_self, ↓reduceDIte]
    let g : (Fin m → Fin q) → (Fin k → Fin q) × (Fin (m - k) → Fin q) :=
      fun w => (takePrefix hk.2 w, takeSuffix (Nat.sub_le m k) w)
    have hinj : Function.Injective g := by
      intro w1 w2 h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      funext i
      by_cases hi : i.val < k
      · exact congrFun h1 ⟨i.val, hi⟩
      · have hi' : i.val - k < m - k := by omega
        have hval := congrFun h2 ⟨i.val - k, hi'⟩
        dsimp only [g, takeSuffix] at hval
        have hidx : (⟨m - (m - k) + (i.val - k), by omega⟩ : Fin m) = i :=
          Fin.ext (by simp only; omega)
        rwa [hidx] at hval
    have hsub : (F k).image g ⊆
        firstHitSet A k (le_trans hk.2 hm) ×ˢ
          suffixSet A (m - k) (le_trans (Nat.sub_le m k) hm) := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨w, hwF, rfl⟩
      obtain ⟨hwS, hwmin⟩ := Finset.mem_filter.mp hwF
      simp only [hwS, ↓reduceDIte] at hwmin
      obtain ⟨_, hkm, hD⟩ := hmin_spec w hwS
      apply Finset.mem_product.mpr
      refine ⟨?_, ?_⟩
      · subst hwmin
        exact hD
      · rcases Finset.mem_image.mp hwS with ⟨a, ha, rfl⟩
        dsimp only [g]
        rw [takeSuffix_trans]
        exact Finset.mem_image.mpr ⟨a, ha, rfl⟩
    calc (F k).card = ((F k).image g).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (firstHitSet A k (le_trans hk.2 hm) ×ˢ
            suffixSet A (m - k) (le_trans (Nat.sub_le m k) hm)).card := Finset.card_le_card hsub
      _ = _ := Finset.card_product _ _
  calc (suffixSet A m hm).card
      = ((Finset.Icc 1 m).biUnion F).card := by rw [hS_eq]
    _ ≤ ∑ k ∈ Finset.Icc 1 m, (F k).card := Finset.card_biUnion_le
    _ ≤ _ := Finset.sum_le_sum hF_le

/-- Core renewal inequality: if `1 ≤ n`, `d : ℕ → ℝ` is nonnegative on `1..n` with sum `1 - β`,
`a 0 = 1`, `a m ≥ α` for `1 ≤ m ≤ n`, and `a m ≤ ∑_{k=1}^m d k * a (m - k)`, then
`α * β ≤ 1 / (exp 1 * n)`. -/
private lemma renewal_product_bound {n : ℕ} (hn : 1 ≤ n)
    (a d : ℕ → ℝ) (α β : ℝ)
    (hα0 : 0 ≤ α) (hβ0 : 0 ≤ β)
    (ha0 : a 0 = 1)
    (ha_ge : ∀ m, 1 ≤ m → m ≤ n → α ≤ a m)
    (hd_nonneg : ∀ k, 1 ≤ k → k ≤ n → 0 ≤ d k)
    (hd_sum : ∑ k ∈ Finset.Icc 1 n, d k = 1 - β)
    (hconv : ∀ m, 1 ≤ m → m ≤ n → a m ≤ ∑ k ∈ Finset.Icc 1 m, d k * a (m - k)) :
    α * β ≤ 1 / (Real.exp 1 * n) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hden_pos : 0 < Real.exp 1 * n := mul_pos (Real.exp_pos 1) hn_pos
  by_cases hα_zero : α = 0
  · rw [hα_zero, zero_mul]; positivity
  by_cases hβ_zero : β = 0
  · rw [hβ_zero, mul_zero]; positivity
  have hα_pos : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hα_zero)
  have hβ_pos : 0 < β := lt_of_le_of_ne hβ0 (Ne.symm hβ_zero)
  have hS_pos : 0 < 1 - β := by
    have h1 : α ≤ d 1 := by
      have h1a := ha_ge 1 (le_refl 1) hn
      have h1c := hconv 1 (le_refl 1) hn
      simp only [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, ha0, mul_one] at h1c
      linarith
    have hd1_le : d 1 ≤ ∑ k ∈ Finset.Icc 1 n, d k :=
      Finset.single_le_sum (fun k hk => hd_nonneg k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2)
        (Finset.mem_Icc.mpr ⟨le_refl 1, hn⟩)
    linarith
  -- Step 1: Find r > 1 such that D(r) = ∑_{k=1}^n d k * r^k = 1
  let D : ℝ → ℝ := fun r => ∑ k ∈ Finset.Icc 1 n, d k * r ^ k
  have hD_cont : Continuous D :=
    continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_pow k)
  have hD1 : D 1 = 1 - β := by
    simp [D, hd_sum]
  let R : ℝ := 1 + 1 / (1 - β)
  have hR_gt : 1 < R := by
    dsimp [R]
    have : 0 < 1 / (1 - β) := one_div_pos.mpr hS_pos
    linarith
  have hDR : 1 ≤ D R := by
    have hge : ∀ k ∈ Finset.Icc 1 n, d k * R ≤ d k * R ^ k := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hdk : 0 ≤ d k := hd_nonneg k hk1 (Finset.mem_Icc.mp hk).2
      have hpow : R ^ 1 ≤ R ^ k := pow_le_pow_right₀ (le_of_lt hR_gt) hk1
      rw [pow_one] at hpow
      exact mul_le_mul_of_nonneg_left hpow hdk
    have hsum : (1 - β) * R ≤ D R := by
      calc (1 - β) * R = (∑ k ∈ Finset.Icc 1 n, d k) * R := by rw [hd_sum]
        _ = ∑ k ∈ Finset.Icc 1 n, d k * R := Finset.sum_mul ..
        _ ≤ D R := Finset.sum_le_sum hge
    have hprod : (1 - β) * R = (1 - β) + 1 := by
      dsimp [R]
      have hne : (1 - β) ≠ 0 := ne_of_gt hS_pos
      field_simp
    linarith
  have hmem : (1 : ℝ) ∈ Set.Icc (D 1) (D R) := ⟨by linarith, hDR⟩
  obtain ⟨r, hr_mem, hDr⟩ := intermediate_value_Icc (le_of_lt hR_gt) hD_cont.continuousOn hmem
  have hr_gt : 1 < r := by
    rcases lt_or_eq_of_le hr_mem.1 with hlt | heq
    · exact hlt
    · exfalso
      rw [← heq, hD1] at hDr
      linarith
  have hr_pos : 0 < r := lt_trans zero_lt_one hr_gt
  -- Step 2: Construct exact renewal sequence b on 0..n
  have hex_b : ∃ b : ℕ → ℝ, b 0 = 1 ∧
      ∀ m, 1 ≤ m → m ≤ n → b m = ∑ k ∈ Finset.Icc 1 m, d k * b (m - k) := by
    suffices ∀ N : ℕ, ∃ b : ℕ → ℝ, b 0 = 1 ∧
        ∀ m, 1 ≤ m → m ≤ N → b m = ∑ k ∈ Finset.Icc 1 m, d k * b (m - k) from this n
    intro N
    induction N with
    | zero => exact ⟨fun _ => 1, rfl, fun m hm1 hm0 => by omega⟩
    | succ M ih =>
      obtain ⟨b, hb0, hbrec⟩ := ih
      let b' : ℕ → ℝ := fun m =>
        if m ≤ M then b m else ∑ k ∈ Finset.Icc 1 (M + 1), d k * b (M + 1 - k)
      refine ⟨b', by simp [b', hb0], fun m hm1 hmM => ?_⟩
      by_cases hm : m ≤ M
      · simp only [b', hm, ↓reduceIte]
        rw [hbrec m hm1 hm]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hsub : m - k ≤ M := by omega
        simp [hsub]
      · have hmeq : m = M + 1 := by omega
        subst hmeq
        have hnot : ¬ (M + 1 ≤ M) := by omega
        simp only [b', hnot, ↓reduceIte]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hsub : M + 1 - k ≤ M := by omega
        simp [hsub]
  obtain ⟨b, hb0, hbrec⟩ := hex_b
  have ha_le_b : ∀ m, m ≤ n → a m ≤ b m := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hmn
      by_cases hm0 : m = 0
      · subst hm0; rw [ha0, hb0]
      · have hm1 : 1 ≤ m := by omega
        rw [hbrec m hm1 hmn]
        calc a m ≤ ∑ k ∈ Finset.Icc 1 m, d k * a (m - k) := hconv m hm1 hmn
          _ ≤ ∑ k ∈ Finset.Icc 1 m, d k * b (m - k) := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
              have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
              exact mul_le_mul_of_nonneg_left (ih (m - k) (by omega) (by omega))
                (hd_nonneg k hk1 (le_trans hkm hmn))
  let p : ℕ → ℝ := fun k => d k * r ^ k
  let c : ℕ → ℝ := fun m => r ^ m * b m
  have hp_nonneg : ∀ k, 1 ≤ k → k ≤ n → 0 ≤ p k := fun k hk1 hkn =>
    mul_nonneg (hd_nonneg k hk1 hkn) (pow_nonneg (le_of_lt hr_pos) k)
  have hp_sum : ∑ k ∈ Finset.Icc 1 n, p k = 1 := hDr
  have hc0 : c 0 = 1 := by simp [c, hb0]
  have hcrec : ∀ m, 1 ≤ m → m ≤ n → c m = ∑ k ∈ Finset.Icc 1 m, p k * c (m - k) := by
    intro m hm1 hmn
    simp only [c, p, hbrec m hm1 hmn, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
    have hpow : r ^ m = r ^ k * r ^ (m - k) := by
      rw [← pow_add, Nat.add_sub_of_le hkm]
    rw [hpow]
    ring
  -- Step 3: Renewal invariant I(m) = ∑_{j=0}^m (∑_{k=j+1}^n p k) * c (m - j) = 1
  let I : ℕ → ℝ := fun m =>
    ∑ j ∈ Finset.range (m + 1), (∑ k ∈ Finset.Icc (j + 1) n, p k) * c (m - j)
  have hI_eq : ∀ m, m ≤ n → I m = 1 := by
    intro m
    induction m with
    | zero =>
      intro _
      simp [I, hc0, hp_sum]
    | succ m ih =>
      intro hmn
      have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
      have hstep : I (m + 1) - I m = 0 := by
        dsimp only [I]
        rw [Finset.sum_range_succ']
        have hhead : (∑ k ∈ Finset.Icc (0 + 1) n, p k) * c (m + 1 - 0) = c (m + 1) := by
          simp [hp_sum]
        rw [hhead, add_comm, add_sub_assoc, ← Finset.sum_sub_distrib]
        have hterm : ∀ j ∈ Finset.range (m + 1),
            (∑ k ∈ Finset.Icc (j + 1 + 1) n, p k) * c (m + 1 - (j + 1)) -
              (∑ k ∈ Finset.Icc (j + 1) n, p k) * c (m - j) =
            -(p (j + 1) * c (m - j)) := by
          intro j hj
          have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hsub : m + 1 - (j + 1) = m - j := by omega
          rw [hsub, ← sub_mul]
          have hsplit : ∑ k ∈ Finset.Icc (j + 1) n, p k =
              p (j + 1) + ∑ k ∈ Finset.Icc (j + 1 + 1) n, p k := by
            have hj1n : j + 1 ≤ n := by omega
            have hIcc : Finset.Icc (j + 1) n =
                insert (j + 1) (Finset.Icc (j + 1 + 1) n) := by
              ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            have hnotmem : j + 1 ∉ Finset.Icc (j + 1 + 1) n := by
              simp only [Finset.mem_Icc]; omega
            rw [hIcc, Finset.sum_insert hnotmem]
          rw [hsplit]
          ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib, ← sub_eq_add_neg]
        have hreindex : ∑ j ∈ Finset.range (m + 1), p (j + 1) * c (m - j) =
            ∑ k ∈ Finset.Icc 1 (m + 1), p k * c (m + 1 - k) := by
          refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
          · intro j hj
            have := Finset.mem_range.mp hj
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          · intro j1 _ j2 _ h; omega
          · intro k hk
            obtain ⟨hk1, hkm⟩ := Finset.mem_Icc.mp hk
            exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
          · intro j _
            have : m + 1 - (j + 1) = m - j := by omega
            rw [this]
        rw [hreindex, hcrec (m + 1) hm1 hmn, sub_self]
      linarith [ih (by omega)]
  -- Step 4: Lower bound I(n) using c(n - j) ≥ α * r^(n - j)
  have hIn : 1 = ∑ j ∈ Finset.range n, (∑ k ∈ Finset.Icc (j + 1) n, p k) * c (n - j) := by
    have h1 := hI_eq n (le_refl n)
    dsimp only [I] at h1
    rw [Finset.sum_range_succ] at h1
    have hlast : Finset.Icc (n + 1) n = ∅ := Finset.Icc_eq_empty (by omega)
    simp only [hlast, Finset.sum_empty, zero_mul, add_zero] at h1
    exact h1.symm
  have hI_ge : α * ∑ j ∈ Finset.range n, (∑ k ∈ Finset.Icc (j + 1) n, p k) * r ^ (n - j) ≤ 1 := by
    rw [hIn, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hjn : j < n := Finset.mem_range.mp hj
    have hq_nonneg : 0 ≤ ∑ k ∈ Finset.Icc (j + 1) n, p k :=
      Finset.sum_nonneg fun k hk => hp_nonneg k (by have := (Finset.mem_Icc.mp hk).1; omega)
        (Finset.mem_Icc.mp hk).2
    have hcj : α * r ^ (n - j) ≤ c (n - j) := by
      have hab : α ≤ b (n - j) := le_trans (ha_ge (n - j) (by omega) (by omega))
        (ha_le_b (n - j) (by omega))
      dsimp only [c]
      calc α * r ^ (n - j) = r ^ (n - j) * α := mul_comm _ _
        _ ≤ r ^ (n - j) * b (n - j) :=
            mul_le_mul_of_nonneg_left hab (pow_nonneg (le_of_lt hr_pos) _)
    calc α * ((∑ k ∈ Finset.Icc (j + 1) n, p k) * r ^ (n - j))
        = (∑ k ∈ Finset.Icc (j + 1) n, p k) * (α * r ^ (n - j)) := by ring
      _ ≤ (∑ k ∈ Finset.Icc (j + 1) n, p k) * c (n - j) :=
          mul_le_mul_of_nonneg_left hcj hq_nonneg
  have hswap :
      (r - 1) * ∑ j ∈ Finset.range n, (∑ k ∈ Finset.Icc (j + 1) n, p k) * r ^ (n - j) =
        β * r ^ (n + 1) := by
    have h1 :
        ∑ j ∈ Finset.range n, (∑ k ∈ Finset.Icc (j + 1) n, p k) * r ^ (n - j) =
          ∑ k ∈ Finset.Icc 1 n, p k * ∑ j ∈ Finset.range k, r ^ (n - j) := by
      calc ∑ j ∈ Finset.range n, (∑ k ∈ Finset.Icc (j + 1) n, p k) * r ^ (n - j)
          = ∑ j ∈ Finset.range n, ∑ k ∈ Finset.Icc 1 n,
              if j + 1 ≤ k then p k * r ^ (n - j) else 0 := by
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [Finset.sum_mul, ← Finset.sum_filter]
            congr 1
            ext k
            have := Finset.mem_range.mp hj
            simp only [Finset.mem_Icc, Finset.mem_filter]
            omega
        _ = ∑ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.range n,
              if j + 1 ≤ k then p k * r ^ (n - j) else 0 := Finset.sum_comm
        _ = ∑ k ∈ Finset.Icc 1 n, p k * ∑ j ∈ Finset.range k, r ^ (n - j) := by
            refine Finset.sum_congr rfl fun k hk => ?_
            obtain ⟨_, hkn⟩ := Finset.mem_Icc.mp hk
            rw [Finset.mul_sum, ← Finset.sum_filter]
            congr 1
            ext j
            simp only [Finset.mem_filter, Finset.mem_range]
            omega
    rw [h1, Finset.mul_sum]
    have hgeom : ∀ k ∈ Finset.Icc 1 n,
        (r - 1) * (p k * ∑ j ∈ Finset.range k, r ^ (n - j)) =
          r ^ (n + 1) * (p k - d k) := by
      intro k hk
      obtain ⟨_, hkn⟩ := Finset.mem_Icc.mp hk
      have htel : ∀ m, m ≤ n → (r - 1) * ∑ j ∈ Finset.range m, r ^ (n - j) =
          r ^ (n + 1) - r ^ (n + 1 - m) := by
        intro m
        induction m with
        | zero => intro _; simp
        | succ m ih =>
          intro hm
          rw [Finset.sum_range_succ, mul_add, ih (by omega)]
          have hpow : r ^ (n + 1 - m) = r * r ^ (n - m) := by
            have hsub1 : n + 1 - m = (n - m) + 1 := by omega
            rw [hsub1, pow_succ']
          have hsub2 : n + 1 - (m + 1) = n - m := by omega
          rw [hsub2, hpow]
          ring
      have hmul : (r - 1) * (p k * ∑ j ∈ Finset.range k, r ^ (n - j)) =
          p k * ((r - 1) * ∑ j ∈ Finset.range k, r ^ (n - j)) := by ring
      rw [hmul, htel k hkn]
      dsimp only [p]
      have hpow2 : r ^ k * r ^ (n + 1 - k) = r ^ (n + 1) := by
        rw [← pow_add, Nat.add_sub_of_le (by omega)]
      calc d k * r ^ k * (r ^ (n + 1) - r ^ (n + 1 - k))
          = r ^ (n + 1) * (d k * r ^ k) - d k * (r ^ k * r ^ (n + 1 - k)) := by ring
        _ = r ^ (n + 1) * (d k * r ^ k - d k) := by rw [hpow2]; ring
    rw [Finset.sum_congr rfl hgeom, ← Finset.mul_sum, Finset.sum_sub_distrib, hp_sum, hd_sum]
    ring
  have hmain : α * β * r ^ (n + 1) ≤ r - 1 := by
    have hr1_pos : 0 < r - 1 := sub_pos.mpr hr_gt
    have hmul := mul_le_mul_of_nonneg_left hI_ge (le_of_lt hr1_pos)
    calc α * β * r ^ (n + 1)
        = α * (β * r ^ (n + 1)) := by ring
      _ = α * ((r - 1) * ∑ j ∈ Finset.range n, (∑ k ∈ Finset.Icc (j + 1) n, p k) * r ^ (n - j)) := by
          rw [hswap]
      _ = (r - 1) * (α * ∑ j ∈ Finset.range n, (∑ k ∈ Finset.Icc (j + 1) n, p k) * r ^ (n - j)) := by
          ring
      _ ≤ (r - 1) * 1 := hmul
      _ = r - 1 := mul_one _
  -- Step 5: Show (r - 1) / r^(n+1) ≤ 1 / (exp 1 * n) via Real.add_one_le_exp twice
  have hexp_bound : Real.exp 1 * (n : ℝ) * (r - 1) ≤ r ^ (n + 1) := by
    let u : ℝ := (n : ℝ) * ((r - 1) / r)
    have hu_pos : 0 < u := mul_pos hn_pos (div_pos (sub_pos.mpr hr_gt) hr_pos)
    have hstep1 : r⁻¹ ≤ Real.exp (-((r - 1) / r)) := by
      have h := Real.add_one_le_exp (-((r - 1) / r))
      have heq : -((r - 1) / r) + 1 = r⁻¹ := by
        have hrne : r ≠ 0 := ne_of_gt hr_pos
        field_simp
        ring
      rwa [heq] at h
    have hstep2 : (r⁻¹) ^ n ≤ Real.exp (-u) := by
      calc (r⁻¹) ^ n ≤ (Real.exp (-((r - 1) / r))) ^ n :=
            pow_le_pow_left₀ (inv_nonneg.mpr (le_of_lt hr_pos)) hstep1 n
        _ = Real.exp ((n : ℝ) * (-((r - 1) / r))) := (Real.exp_nat_mul _ n).symm
        _ = Real.exp (-u) := by dsimp [u]; ring_nf
    have hstep3 : u ≤ Real.exp (u - 1) := by
      have h := Real.add_one_le_exp (u - 1)
      linarith
    have hstep4 : Real.exp 1 * u * (r⁻¹) ^ n ≤ 1 := by
      calc Real.exp 1 * u * (r⁻¹) ^ n
          ≤ Real.exp 1 * u * Real.exp (-u) :=
            mul_le_mul_of_nonneg_left hstep2 (mul_nonneg (le_of_lt (Real.exp_pos 1)) (le_of_lt hu_pos))
        _ ≤ Real.exp 1 * Real.exp (u - 1) * Real.exp (-u) := by
            have := mul_le_mul_of_nonneg_left hstep3 (le_of_lt (Real.exp_pos 1))
            exact mul_le_mul_of_nonneg_right this (le_of_lt (Real.exp_pos (-u)))
        _ = Real.exp (1 + (u - 1) + (-u)) := by rw [← Real.exp_add, ← Real.exp_add]
        _ = 1 := by simp
    have hpow_pos : 0 < r ^ (n + 1) := pow_pos hr_pos (n + 1)
    have hrne : r ≠ 0 := ne_of_gt hr_pos
    have hmul := mul_le_mul_of_nonneg_right hstep4 (le_of_lt hpow_pos)
    have hsimp : Real.exp 1 * u * (r⁻¹) ^ n * r ^ (n + 1) =
        Real.exp 1 * (n : ℝ) * (r - 1) := by
      dsimp only [u]
      rw [inv_pow, pow_succ]
      field_simp
    linarith
  have hpow_pos : 0 < r ^ (n + 1) := pow_pos hr_pos (n + 1)
  rw [le_div_iff₀ hden_pos]
  have h1 : α * β * (Real.exp 1 * (n : ℝ)) * r ^ (n + 1) ≤ 1 * r ^ (n + 1) := by
    calc α * β * (Real.exp 1 * (n : ℝ)) * r ^ (n + 1)
        = (α * β * r ^ (n + 1)) * (Real.exp 1 * (n : ℝ)) := by ring
      _ ≤ (r - 1) * (Real.exp 1 * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hmain (le_of_lt hden_pos)
      _ = Real.exp 1 * (n : ℝ) * (r - 1) := by ring
      _ ≤ r ^ (n + 1) := hexp_bound
      _ = 1 * r ^ (n + 1) := (one_mul _).symm
  exact le_of_mul_le_mul_right h1 hpow_pos

private lemma div_mul_div_cancel_sq {x y z : ℝ} (hz : z ≠ 0) :
    (x / z) * (y / z) * (z * z) = x * y := by
  field_simp

end Helpers

/--
$A$ and $B$ are sets of words of length $n$ over alphabet with $q \geq 1$ letters.
No suffix of a word in $A$ coincides with a prefix of a word in $B$.
Then $|A| \cdot |B|$ is at most $\frac{q^{2n}}{en}$.

This problem is from *Maximal sets of strings with no prefix-suffix overlap* and was proved in
*An isoperimetric inequality for word overlap*.
-/
theorem suffix_prefix_avoidance_bound
    (A B : Finset (Fin n → Fin q))
    (hq : 0 < q) (hn : 0 < n)
    (h : IsSuffixPrefixAvoiding A B) :
    (A.card : ℝ) * B.card ≤ (q : ℝ) ^ (2 * n) / (exp 1 * n) := by
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hqn_pos : (0 : ℝ) < (q : ℝ) ^ n := pow_pos hq_pos n
  by_cases hA : A.Nonempty
  · let a : ℕ → ℝ := fun m =>
      if hm : m ≤ n then ((suffixSet A m hm).card : ℝ) / (q : ℝ) ^ m else 0
    let u : ℕ → ℝ := fun m =>
      if hm : m ≤ n then ((safeSet A m hm).card : ℝ) / (q : ℝ) ^ m else 0
    let d : ℕ → ℝ := fun m =>
      if hm : 1 ≤ m ∧ m ≤ n then
        ((firstHitSet A m hm.2).card : ℝ) / (q : ℝ) ^ m
      else 0
    have ha0 : a 0 = 1 := by
      simp [a, suffixSet_zero_card hA]
    have hu0 : u 0 = 1 := by
      simp [u, safeSet_zero_card A]
    have han : a n = (A.card : ℝ) / (q : ℝ) ^ n := by
      simp [a, suffixSet_n_card A]
    have hBn : (B.card : ℝ) / (q : ℝ) ^ n ≤ u n := by
      dsimp only [u]
      simp only [le_refl, ↓reduceDIte]
      exact div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (Finset.card_le_card (subset_safeSet_of_avoiding h)))
        (le_of_lt hqn_pos)
    have ha_ge : ∀ m, 1 ≤ m → m ≤ n → a n ≤ a m := by
      intro m _ hm
      rw [han]
      dsimp only [a]
      simp only [hm, ↓reduceDIte]
      rw [div_le_div_iff₀ hqn_pos (pow_pos hq_pos m)]
      have hcard : (A.card : ℝ) ≤ (q : ℝ) ^ (n - m) * ((suffixSet A m hm).card : ℝ) := by
        exact_mod_cast card_le_suffixSet_mul_pow A m hm
      have hpow : (q : ℝ) ^ n = (q : ℝ) ^ (n - m) * (q : ℝ) ^ m := by
        rw [← pow_add, Nat.sub_add_cancel hm]
      calc (A.card : ℝ) * (q : ℝ) ^ m
          ≤ (q : ℝ) ^ (n - m) * ((suffixSet A m hm).card : ℝ) * (q : ℝ) ^ m :=
            mul_le_mul_of_nonneg_right hcard (pow_nonneg (le_of_lt hq_pos) m)
        _ = ((suffixSet A m hm).card : ℝ) * ((q : ℝ) ^ (n - m) * (q : ℝ) ^ m) := by ring
        _ = ((suffixSet A m hm).card : ℝ) * (q : ℝ) ^ n := by rw [← hpow]
    have hd_nonneg : ∀ k, 1 ≤ k → k ≤ n → 0 ≤ d k := by
      intro k hk1 hkn
      dsimp only [d]
      simp only [hk1, hkn, and_self, ↓reduceDIte]
      positivity
    have hd_diff : ∀ k, 1 ≤ k → k ≤ n → d k = u (k - 1) - u k := by
      intro k hk1 hkn
      have hkm : k - 1 ≤ n := le_trans (Nat.sub_le k 1) hkn
      dsimp only [d, u]
      simp only [hk1, hkn, hkm, and_self, ↓reduceDIte]
      have hpart : ((safeSet A k hkn).card : ℝ) +
          ((firstHitSet A k hkn).card : ℝ) =
          ((safeSet A (k - 1) hkm).card : ℝ) * (q : ℝ) := by
        exact_mod_cast card_safeSet_add_firstHitSet A k hk1 hkn
      have hpow : (q : ℝ) ^ k = (q : ℝ) ^ (k - 1) * (q : ℝ) := by
        rw [← pow_succ, Nat.sub_add_cancel hk1]
      have hqne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
      have hqk : (q : ℝ) ^ (k - 1) ≠ 0 := ne_of_gt (pow_pos hq_pos (k - 1))
      rw [hpow]
      set x := ((safeSet A k hkn).card : ℝ)
      set y := ((firstHitSet A k hkn).card : ℝ)
      set z := ((safeSet A (k - 1) hkm).card : ℝ)
      field_simp
      linarith
    have hd_sum : ∑ k ∈ Finset.Icc 1 n, d k = 1 - u n := by
      have htel : ∀ m, m ≤ n → ∑ k ∈ Finset.Icc 1 m, d k = 1 - u m := by
        intro m
        induction m with
        | zero =>
          intro _
          simp [hu0]
        | succ m ih =>
          intro hmn
          have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnot : m + 1 ∉ Finset.Icc 1 m := by simp only [Finset.mem_Icc]; omega
          rw [hIcc, Finset.sum_insert hnot, ih (by omega), hd_diff (m + 1) (Nat.succ_pos m) hmn]
          simp only [Nat.add_sub_cancel]
          ring
      exact htel n (le_refl n)
    have hconv : ∀ m, 1 ≤ m → m ≤ n → a m ≤ ∑ k ∈ Finset.Icc 1 m, d k * a (m - k) := by
      intro m hm1 hmn
      dsimp only [a]
      simp only [hmn, ↓reduceDIte]
      have hcard : ((suffixSet A m hmn).card : ℝ) ≤
          ∑ k ∈ Finset.Icc 1 m,
            if hk : 1 ≤ k ∧ k ≤ m then
              ((firstHitSet A k (le_trans hk.2 hmn)).card : ℝ) *
                ((suffixSet A (m - k) (le_trans (Nat.sub_le m k) hmn)).card : ℝ)
            else 0 := by
        have hnat := card_suffixSet_le_conv A m hm1 hmn
        have hcast : ((suffixSet A m hmn).card : ℝ) ≤
            ((∑ k ∈ Finset.Icc 1 m,
              if hk : 1 ≤ k ∧ k ≤ m then
                (firstHitSet A k (le_trans hk.2 hmn)).card *
                  (suffixSet A (m - k) (le_trans (Nat.sub_le m k) hmn)).card
              else 0 : ℕ) : ℝ) := by exact_mod_cast hnat
        refine le_trans hcast (le_of_eq ?_)
        rw [Nat.cast_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        split_ifs <;> simp
      have hqm_pos : (0 : ℝ) < (q : ℝ) ^ m := pow_pos hq_pos m
      rw [div_le_iff₀ hqm_pos, Finset.sum_mul]
      refine le_trans hcard (le_of_eq ?_)
      refine Finset.sum_congr rfl fun k hkmem => ?_
      have hk : 1 ≤ k ∧ k ≤ m := Finset.mem_Icc.mp hkmem
      have hkn : k ≤ n := le_trans hk.2 hmn
      have hmk : m - k ≤ n := le_trans (Nat.sub_le m k) hmn
      dsimp only [d]
      simp only [hk, hkn, hmk, and_self, ↓reduceDIte]
      have hpow : (q : ℝ) ^ m = (q : ℝ) ^ k * (q : ℝ) ^ (m - k) := by
        rw [← pow_add, Nat.add_sub_of_le hk.2]
      have hqk : (q : ℝ) ^ k ≠ 0 := ne_of_gt (pow_pos hq_pos k)
      have hqmk : (q : ℝ) ^ (m - k) ≠ 0 := ne_of_gt (pow_pos hq_pos (m - k))
      rw [hpow]
      set x := ((firstHitSet A k hkn).card : ℝ)
      set y := ((suffixSet A (m - k) hmk).card : ℝ)
      field_simp
    have han_nonneg : 0 ≤ a n := by rw [han]; positivity
    have hun_nonneg : 0 ≤ u n := by dsimp only [u]; simp only [le_refl, ↓reduceDIte]; positivity
    have hbound := renewal_product_bound hn a d (a n) (u n) han_nonneg hun_nonneg ha0 ha_ge
      hd_nonneg hd_sum hconv
    have hprod : ((A.card : ℝ) / (q : ℝ) ^ n) * ((B.card : ℝ) / (q : ℝ) ^ n) ≤
        1 / (Real.exp 1 * n) := by
      calc ((A.card : ℝ) / (q : ℝ) ^ n) * ((B.card : ℝ) / (q : ℝ) ^ n)
          = a n * ((B.card : ℝ) / (q : ℝ) ^ n) := by rw [han]
        _ ≤ a n * u n := mul_le_mul_of_nonneg_left hBn han_nonneg
        _ ≤ 1 / (Real.exp 1 * n) := hbound
    have hq2n : (q : ℝ) ^ (2 * n) = (q : ℝ) ^ n * (q : ℝ) ^ n := by
      rw [two_mul, pow_add]
    have hq2n_pos : (0 : ℝ) < (q : ℝ) ^ (2 * n) := pow_pos hq_pos (2 * n)
    have hmul := mul_le_mul_of_nonneg_right hprod (le_of_lt hq2n_pos)
    have hL : ((A.card : ℝ) / (q : ℝ) ^ n) * ((B.card : ℝ) / (q : ℝ) ^ n) * (q : ℝ) ^ (2 * n) =
        (A.card : ℝ) * (B.card : ℝ) := by
      rw [hq2n]
      exact div_mul_div_cancel_sq (ne_of_gt hqn_pos)
    have hR : 1 / (Real.exp 1 * n) * (q : ℝ) ^ (2 * n) =
        (q : ℝ) ^ (2 * n) / (Real.exp 1 * n) := by ring
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hA
    rw [hA, Finset.card_empty, Nat.cast_zero, zero_mul]
    positivity

end SuffixPrefixAvoidance
