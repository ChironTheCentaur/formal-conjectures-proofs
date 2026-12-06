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

/-!
# Erdős Problem 590: Specker's Ordinal Ramsey Theorems

Statements matching `google-deepmind/formal-conjectures` @ `3c015386985e`
(`FormalConjecturesForMathlib/SetTheory/Cardinal/SimpleGraph.lean` and
`FormalConjectures/ErdosProblems/590.lean`):

* `Erdos590.erdos_590.variants.two` (Specker [Sp57]): `ω ^ 2 → (ω ^ 2, 3)²`.
* `Erdos590.erdos_590.variants.ge_three_false` (Specker [Sp57]):
  `¬ (ω ^ n → (ω ^ n, 3)²)` for all `3 ≤ n < ω`.

*References:*
- [erdosproblems.com/590](https://www.erdosproblems.com/590)
- [Sp57] Specker, Ernst, *Teilmengen von Mengen mit Relationen*. Comment. Math. Helv. 31 (1957),
  302–314.

## Proof outline

* **Negative theorem (`ω ^ n`, `3 ≤ n`)**: Model `ω ^ (m + 3)` as the lexicographic product
  `ℕ ×ₗ (ℕ ×ₗ (ℕ ×ₗ LexNat m))`. Define strictly increasing coordinates
  `p₀ = d₀ < p₁ = d₀ + d₁ + 1 < p₂ = d₀ + d₁ + d₂ + 2`, and color an edge `x < y` blue iff
  `p₁ x < p₀ y < p₂ x < p₁ y`.
  - Any blue triangle `x < y < z` forces `p₂ x < p₁ y < p₀ z < p₂ x`, a contradiction.
  - Any subset `S` of order type `ω ^ (m + 3)` satisfies an elementary slice-pigeonhole lemma
    at each coordinate, yielding `x < y` in `S` with `p₁ x < p₀ y < p₂ x < p₁ y`, so no red
    clique has order type `ω ^ (m + 3)`.
* **Positive theorem (`ω ^ 2`)**: Model `ω ^ 2` as `ℕ ×ₗ ℕ`. Assuming no blue triangle:
  - By `ω → (ω, 3)²`, thin each column to an infinite red clique so all columns are blue-independent.
  - Fix a nonprincipal ultrafilter `𝒰 = Filter.hyperfilter ℕ`. For each column `c`, the set `H c`
    of vertices whose blue neighborhood in column `c` lies in `𝒰` is blue-independent, as is each
    single-vertex blue neighborhood `N x`. If any `H c` or `N x` has order type `ω ^ 2`, we are
    done.
  - Otherwise every `H c` and every `N x` intersects all sufficiently late columns finitely.
    Pass to a sequence of columns `d` where later columns avoid `H (d a)` cofinally, define a
    triangle-free auxiliary graph on columns capturing when `𝒰`-many rows of column `d a` lie in
    `H (d b)`, and apply `ω → (ω, 3)²` to extract an independent sequence of columns `c`.
  - Recursively build an increasing chain of finite blue-independent subsets spanning arbitrarily
    many columns `c (cols a)` and arbitrarily many rows per column while keeping every selected
    vertex non-heavy on all active other columns. The union is a red clique of order type `ω ^ 2`.
-/

@[expose] public section

open Cardinal Ordinal

universe u

/--
This proposition asserts the ordinal Ramsey property `α → (β, c)²`.

It states that for any 2-coloring of the complete graph on the ordinal `α`,
one of the following must hold:
* There is a red clique which is order-isomorphic to `β`.
* There is a blue clique of cardinality `c`.
-/
def OrdinalCardinalRamsey (α β : Ordinal.{u}) (c : Cardinal.{u}) : Prop :=
  -- For any 2-coloring of `α`,
  ∀ red blue : SimpleGraph α.ToType, IsCompl red blue →
    -- either there is a red `K_β`
    (∃ s, red.IsClique s ∧ typeLT s = β) ∨
   -- or there is a blue `K_c`.
    ∃ s, blue.IsClique s ∧ #s = c

namespace Erdos590

/-! ### Section 1: Graph Complements, Universe Reduction, and `ω → (ω, 3)²` -/

private lemma isCompl_adj_iff {α : Type*} {red blue : SimpleGraph α}
    (h : IsCompl red blue) {x y : α} (hne : x ≠ y) :
    red.Adj x y ↔ ¬ blue.Adj x y := by
  constructor
  · intro hr hb
    have hbot : (red ⊓ blue).Adj x y := ⟨hr, hb⟩
    rw [h.inf_eq_bot] at hbot
    exact hbot
  · intro hnb
    have htop : (red ⊔ blue).Adj x y := by
      rw [h.sup_eq_top]
      exact hne
    exact htop.resolve_right hnb

private lemma isCompl_comap {α β : Type*} {red blue : SimpleGraph β}
    (h : IsCompl red blue) (f : α ↪ β) :
    IsCompl (red.comap f) (blue.comap f) := by
  rw [isCompl_iff]
  constructor
  · rw [disjoint_iff]
    ext x y
    simp only [SimpleGraph.inf_adj, SimpleGraph.comap_adj, SimpleGraph.bot_adj, iff_false, not_and]
    intro hr hb
    exact (isCompl_adj_iff h (red.ne_of_adj hr)).mp hr hb
  · rw [codisjoint_iff]
    ext x y
    simp only [SimpleGraph.sup_adj, SimpleGraph.comap_adj, SimpleGraph.top_adj]
    constructor
    · rintro (hr | hb)
      · exact fun hxy => red.ne_of_adj hr (congrArg f hxy)
      · exact fun hxy => blue.ne_of_adj hb (congrArg f hxy)
    · intro hne
      by_cases hb : blue.Adj (f x) (f y)
      · exact Or.inr hb
      · exact Or.inl ((isCompl_adj_iff h (f.injective.ne hne)).mpr hb)

private lemma typeLT_image_relIso {α : Type 0} {β : Type u}
    [LinearOrder α] [WellFoundedLT α] [LinearOrder β] [WellFoundedLT β]
    (e : ((· < ·) : α → α → Prop) ≃r ((· < ·) : β → β → Prop)) (s : Set α) :
    typeLT (e '' s : Set β) = Ordinal.lift.{u, 0} (typeLT s) := by
  let iso : ((· < ·) : s → s → Prop) ≃r ((· < ·) : (e '' s : Set β) → _ → Prop) :=
    { toEquiv := Equiv.Set.image e s e.injective
      map_rel_iff' := fun {a b} => e.map_rel_iff }
  have h := iso.ordinal_lift_type_eq
  simpa [Ordinal.lift_id'] using h.symm

private lemma mk_image_relIso {α : Type 0} {β : Type u}
    {r : α → α → Prop} {t : β → β → Prop}
    (e : r ≃r t) (s : Set α) :
    #(e '' s : Set β) = Cardinal.lift.{u, 0} #s := by
  have h := Cardinal.lift_mk_eq'.mpr ⟨(Equiv.Set.image e s e.injective).symm⟩
  simpa [Cardinal.lift_id'] using h

private lemma ordinalCardinalRamsey_iff_of_lift_type_eq
    {α β : Ordinal.{u}} {c : Cardinal.{u}}
    {W : Type 0} [LinearOrder W] [WellFoundedLT W]
    (hα : Ordinal.lift.{u, 0} (typeLT W) = α)
    {β₀ : Ordinal.{0}} (hβ : Ordinal.lift.{u, 0} β₀ = β)
    {c₀ : Cardinal.{0}} (hc : Cardinal.lift.{u, 0} c₀ = c) :
    OrdinalCardinalRamsey α β c ↔
      ∀ red blue : SimpleGraph W, IsCompl red blue →
        (∃ s, red.IsClique s ∧ typeLT s = β₀) ∨
        ∃ s, blue.IsClique s ∧ #s = c₀ := by
  have he_ex : Nonempty (((· < ·) : W → W → Prop) ≃r ((· < ·) : α.ToType → α.ToType → Prop)) := by
    rw [← Ordinal.lift_type_eq.{0, u, 0}]
    simpa [Ordinal.type_toType, Ordinal.lift_id'] using hα
  obtain ⟨e⟩ := he_ex
  constructor
  · intro hRam red blue hcompl
    let red' : SimpleGraph α.ToType := red.comap e.symm
    let blue' : SimpleGraph α.ToType := blue.comap e.symm
    have hcompl' : IsCompl red' blue' := isCompl_comap hcompl e.symm.toEmbedding
    rcases hRam red' blue' hcompl' with ⟨t, hcl, ht⟩ | ⟨t, hcl, ht⟩
    · left
      refine ⟨e ⁻¹' t, ?_, ?_⟩
      · intro x hx y hy hne
        have hxy := hcl hx hy (e.injective.ne hne)
        simpa [red'] using hxy
      · have himg : e '' (e ⁻¹' t) = t := Set.image_preimage_eq t e.surjective
        have h1 := typeLT_image_relIso e (e ⁻¹' t)
        rw [himg, ht, ← hβ] at h1
        exact Ordinal.lift_inj.mp h1.symm
    · right
      refine ⟨e ⁻¹' t, ?_, ?_⟩
      · intro x hx y hy hne
        have hxy := hcl hx hy (e.injective.ne hne)
        simpa [blue'] using hxy
      · have himg : e '' (e ⁻¹' t) = t := Set.image_preimage_eq t e.surjective
        have h1 := mk_image_relIso e (e ⁻¹' t)
        rw [himg, ht, ← hc] at h1
        exact Cardinal.lift_inj.mp h1.symm
  · intro hW red blue hcompl
    let red' : SimpleGraph W := red.comap e
    let blue' : SimpleGraph W := blue.comap e
    have hcompl' : IsCompl red' blue' := isCompl_comap hcompl e.toEquiv.toEmbedding
    rcases hW red' blue' hcompl' with ⟨s, hcl, hs⟩ | ⟨s, hcl, hs⟩
    · left
      refine ⟨e '' s, ?_, ?_⟩
      · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
        exact hcl hx hy (fun hxy => hne (congrArg e hxy))
      · rw [typeLT_image_relIso e s, hs, hβ]
    · right
      refine ⟨e '' s, ?_, ?_⟩
      · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
        exact hcl hx hy (fun hxy => hne (congrArg e hxy))
      · rw [mk_image_relIso e s, hs, hc]

private lemma exists_three_of_mk_eq_three {α : Type 0} {s : Set α} (hs : #s = 3) :
    ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  have hfin : #s = #(Fin 3) := by simpa using hs
  obtain ⟨e⟩ := Cardinal.eq.mp hfin
  refine ⟨(e.symm 0).1, (e.symm 0).2, (e.symm 1).1, (e.symm 1).2,
    (e.symm 2).1, (e.symm 2).2, ?_, ?_, ?_⟩
  · intro h; exact absurd (e.symm.injective (Subtype.ext h)) (by decide)
  · intro h; exact absurd (e.symm.injective (Subtype.ext h)) (by decide)
  · intro h; exact absurd (e.symm.injective (Subtype.ext h)) (by decide)

private lemma mk_triple {α : Type 0} {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    #({a, b, c} : Set α) = 3 := by
  classical
  have hcard : ({a, b, c} : Finset α).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simpa using hbc
    · simp [hab, hac]
  have hset : ({a, b, c} : Set α) = (({a, b, c} : Finset α) : Set α) := by simp
  rw [hset]
  simp [Cardinal.mk_fintype, hcard]

private lemma triangleFree_of_no_blue_three {α : Type 0} {blue : SimpleGraph α}
    (h : ¬ ∃ s, blue.IsClique s ∧ #s = 3) :
    ∀ x y z : α, blue.Adj x y → blue.Adj y z → ¬ blue.Adj x z := by
  intro x y z hxy hyz hxz
  apply h
  refine ⟨{x, y, z}, ?_, mk_triple (blue.ne_of_adj hxy) (blue.ne_of_adj hxz) (blue.ne_of_adj hyz)⟩
  intro u hu v hv huv
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
  · exact absurd rfl huv
  · exact hxy
  · exact hxz
  · exact hxy.symm
  · exact absurd rfl huv
  · exact hyz
  · exact hxz.symm
  · exact hyz.symm
  · exact absurd rfl huv

private lemma ramsey_omega_three (G : SimpleGraph ℕ)
    (hTri : ∀ a b c : ℕ, G.Adj a b → G.Adj b c → ¬ G.Adj a c) :
    ∃ S : Set ℕ, S.Infinite ∧ ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b := by
  classical
  by_cases hInf : ∃ x : ℕ, { y : ℕ | G.Adj x y }.Infinite
  · obtain ⟨x, hx⟩ := hInf
    refine ⟨{ y : ℕ | G.Adj x y }, hx, fun a ha b hb hab => ?_⟩
    exact hTri x a b ha hab hb
  · push Not at hInf
    have hStep : ∀ (n : ℕ) (f : Fin n → ℕ),
        ∃ m : ℕ, (∀ i : Fin n, f i < m) ∧ ∀ i : Fin n, ¬ G.Adj (f i) m := by
      intro n f
      let bad : Set ℕ :=
        (⋃ i : Fin n, Set.Iic (f i)) ∪ (⋃ i : Fin n, { y : ℕ | G.Adj (f i) y })
      have hbad : bad.Finite :=
        (Set.finite_iUnion fun i => Set.finite_Iic (f i)).union
          (Set.finite_iUnion fun i => hInf (f i))
      obtain ⟨m, -, hm⟩ := (Set.infinite_univ.sdiff hbad).nonempty
      refine ⟨m, fun i => ?_, fun i hAdj => ?_⟩
      · by_contra hle
        exact hm (Or.inl (Set.mem_iUnion.mpr ⟨i, not_lt.mp hle⟩))
      · exact hm (Or.inr (Set.mem_iUnion.mpr ⟨i, hAdj⟩))
    let buildStep : ∀ {n : ℕ},
        { f : Fin n → ℕ // StrictMono f ∧ ∀ i j : Fin n, ¬ G.Adj (f i) (f j) } →
        { f : Fin (n + 1) → ℕ // StrictMono f ∧ ∀ i j : Fin (n + 1), ¬ G.Adj (f i) (f j) } := by
      intro n prev
      let m := Classical.choose (hStep n prev.1)
      have hm := Classical.choose_spec (hStep n prev.1)
      let f' : Fin (n + 1) → ℕ := Fin.snoc prev.1 m
      refine ⟨f', ?_, ?_⟩
      · intro i j hij
        revert hij
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · intro hij
          exact absurd hij (not_lt.mpr (Fin.le_last j))
        · refine Fin.lastCases ?_ (fun j' => ?_) j
          · intro _
            simpa [f'] using hm.1 i'
          · intro hij
            simp only [f', Fin.snoc_castSucc]
            exact prev.2.1 (Fin.castSucc_lt_castSucc_iff.mp hij)
      · intro i j
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · refine Fin.lastCases ?_ (fun j' => ?_) j
          · simp [f']
          · simp only [f', Fin.snoc_last, Fin.snoc_castSucc]
            intro hAdj
            exact hm.2 j' hAdj.symm
        · refine Fin.lastCases ?_ (fun j' => ?_) j
          · simpa [f'] using hm.2 i'
          · simp only [f', Fin.snoc_castSucc]
            exact prev.2.2 i' j'
    let build0 : { f : Fin 0 → ℕ // StrictMono f ∧ ∀ i j : Fin 0, ¬ G.Adj (f i) (f j) } :=
      ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
    let build : (n : ℕ) → { f : Fin n → ℕ // StrictMono f ∧ ∀ i j : Fin n, ¬ G.Adj (f i) (f j) } :=
      Nat.rec build0 (fun _ prev => buildStep prev)
    have hBuild_succ : ∀ (n : ℕ) (i : Fin n),
        (build (n + 1)).1 i.castSucc = (build n).1 i := by
      intro n i
      dsimp only [build, buildStep]
      exact Fin.snoc_castSucc _ _ i
    have hBuild_mono : ∀ {n m : ℕ} (hnm : n ≤ m) (k : ℕ) (hk : k < n),
        (build m).1 ⟨k, lt_of_lt_of_le hk hnm⟩ = (build n).1 ⟨k, hk⟩ := by
      intro n m hnm
      induction m with
      | zero => intro k hk; omega
      | succ m ih =>
        intro k hk
        by_cases h : n = m + 1
        · subst h; rfl
        · have hnm' : n ≤ m := by omega
          have h1 := hBuild_succ m ⟨k, lt_of_lt_of_le hk hnm'⟩
          exact h1.trans (ih hnm' k hk)
    let seq : ℕ → ℕ := fun k => (build (k + 1)).1 (Fin.last k)
    have hSeq_mono : StrictMono seq := by
      intro a b hab
      have ha : seq a = (build (b + 1)).1 ⟨a, by omega⟩ := by
        symm
        exact hBuild_mono (by omega) a (Nat.lt_succ_self a)
      rw [ha]
      exact (build (b + 1)).2.1 (show (⟨a, by omega⟩ : Fin (b + 1)) < Fin.last b from hab)
    refine ⟨Set.range seq, Set.infinite_range_of_injective hSeq_mono.injective, ?_⟩
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    let N := max a b + 1
    have ha : seq a = (build N).1 ⟨a, by omega⟩ :=
      (hBuild_mono (by omega : a + 1 ≤ N) a (Nat.lt_succ_self a)).symm
    have hb : seq b = (build N).1 ⟨b, by omega⟩ :=
      (hBuild_mono (by omega : b + 1 ≤ N) b (Nat.lt_succ_self b)).symm
    rw [ha, hb]
    exact (build N).2.2 ⟨a, by omega⟩ ⟨b, by omega⟩

/-! ### Section 2: Lexicographic Powers `LexNat` and Slice Lemmas -/

private abbrev LexNat (k : ℕ) : Type :=
  Nat.rec PUnit.{1} (fun _ prev => ℕ ×ₗ prev) k

private local instance instLinearOrderLexNat (k : ℕ) : LinearOrder (LexNat k) :=
  Nat.rec (motive := fun k => LinearOrder (LexNat k))
    (inferInstanceAs (LinearOrder PUnit.{1}))
    (fun _ inst =>
      letI := inst
      inferInstanceAs (LinearOrder (ℕ ×ₗ _)))
    k

private local instance instWellFoundedLTLexNat (k : ℕ) : WellFoundedLT (LexNat k) :=
  Nat.rec (motive := fun k => WellFoundedLT (LexNat k))
    (inferInstanceAs (WellFoundedLT PUnit.{1}))
    (fun _ inst =>
      letI := inst
      inferInstanceAs (WellFoundedLT (ℕ ×ₗ _)))
    k

private lemma typeLT_lexNat (k : ℕ) : typeLT (LexNat k) = (ω : Ordinal.{0}) ^ k := by
  induction k with
  | zero =>
    rw [pow_zero]
    change typeLT PUnit.{1} = 1
    exact Ordinal.type_eq_one_of_unique (· < ·)
  | succ k ih =>
    have h1 : typeLT (LexNat (k + 1)) = (typeLT (LexNat k)) * (typeLT ℕ) :=
      Ordinal.type_lt_prod_lex
    rw [h1, ih, Ordinal.type_nat_lt, pow_succ]

private lemma typeLT_nat_lex_nat : typeLT (ℕ ×ₗ ℕ) = (ω : Ordinal.{0}) ^ (2 : ℕ) := by
  rw [Ordinal.type_lt_prod_lex, Ordinal.type_nat_lt, sq]

private lemma lift_omega0_pow (k : ℕ) :
    Ordinal.lift.{u, 0} ((ω : Ordinal.{0}) ^ k) = (ω : Ordinal.{u}) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, Ordinal.lift_mul, ih, Ordinal.lift_omega0]

private lemma omega0_pow_pos (k : ℕ) : (0 : Ordinal.{0}) < (ω : Ordinal.{0}) ^ k :=
  pos_iff_ne_zero.mpr (pow_ne_zero k Ordinal.omega0_ne_zero)

private lemma orderEmbedding_typeLT_le {α β : Type 0} [LinearOrder α] [WellFoundedLT α]
    [LinearOrder β] [WellFoundedLT β] (f : α ↪o β) :
    typeLT α ≤ typeLT β :=
  RelEmbedding.ordinal_type_le
    ({ toEmbedding := f.toEmbedding
       map_rel_iff' := fun {_ _} => f.lt_iff_lt } : ((· < ·) : α → α → Prop) ↪r (· < ·))

private lemma slice_exists_eq_pow {k : ℕ} (S : Set (LexNat (k + 1)))
    (hS : typeLT S = (ω : Ordinal.{0}) ^ (k + 1)) (B : ℕ) :
    ∃ a ≥ B, typeLT ({ b : LexNat k | (toLex (a, b) : LexNat (k + 1)) ∈ S } : Set (LexNat k)) =
      (ω : Ordinal.{0}) ^ k := by
  by_contra hAll
  push Not at hAll
  have hLt : ∀ a ≥ B,
      typeLT ({ b : LexNat k | (toLex (a, b) : LexNat (k + 1)) ∈ S } : Set (LexNat k)) <
        (ω : Ordinal.{0}) ^ k := by
    intro a ha
    have hle : typeLT ({ b : LexNat k | (toLex (a, b) : LexNat (k + 1)) ∈ S } : Set (LexNat k)) ≤
        (ω : Ordinal.{0}) ^ k := by
      rw [← typeLT_lexNat k]
      exact Ordinal.type_set_le _
    exact lt_of_le_of_ne hle (hAll a ha)
  let Slo : Set (LexNat (k + 1)) := { x ∈ S | (ofLex x).1 < B }
  let Shi : Set (LexNat (k + 1)) := { x ∈ S | B ≤ (ofLex x).1 }
  have hSplit : typeLT S = typeLT Slo + typeLT Shi := by
    let e : (Slo ⊕ₗ Shi) ≃o S :=
      { toFun := fun z => match ofLex z with
          | Sum.inl x => ⟨x.1, x.2.1⟩
          | Sum.inr y => ⟨y.1, y.2.1⟩
        invFun := fun x =>
          if h : (ofLex x.1).1 < B then toLex (Sum.inl ⟨x.1, x.2, h⟩)
          else toLex (Sum.inr ⟨x.1, x.2, not_lt.mp h⟩)
        left_inv := fun z => by
          rcases hz : ofLex z with ⟨x, hxS, hxlt⟩ | ⟨y, hyS, hyle⟩
          · have hz' : z = toLex (Sum.inl ⟨x, hxS, hxlt⟩) := by rw [← hz, toLex_ofLex]
            subst hz'
            simp [hxlt]
          · have hz' : z = toLex (Sum.inr ⟨y, hyS, hyle⟩) := by rw [← hz, toLex_ofLex]
            subst hz'
            simp [not_lt.mpr hyle]
        right_inv := fun ⟨x, hx⟩ => by
          by_cases h : (ofLex x).1 < B <;> simp [h]
        map_rel_iff' := fun {z₁ z₂} => by
          rcases hz₁ : ofLex z₁ with ⟨x₁, hx₁S, hx₁lt⟩ | ⟨y₁, hy₁S, hy₁le⟩ <;>
          rcases hz₂ : ofLex z₂ with ⟨x₂, hx₂S, hx₂lt⟩ | ⟨y₂, hy₂S, hy₂le⟩
          · have h1 : z₁ = toLex (Sum.inl ⟨x₁, hx₁S, hx₁lt⟩) := by rw [← hz₁, toLex_ofLex]
            have h2 : z₂ = toLex (Sum.inl ⟨x₂, hx₂S, hx₂lt⟩) := by rw [← hz₂, toLex_ofLex]
            subst h1 h2
            simp [Sum.Lex.toLex_le_toLex]
          · have h1 : z₁ = toLex (Sum.inl ⟨x₁, hx₁S, hx₁lt⟩) := by rw [← hz₁, toLex_ofLex]
            have h2 : z₂ = toLex (Sum.inr ⟨y₂, hy₂S, hy₂le⟩) := by rw [← hz₂, toLex_ofLex]
            subst h1 h2
            simp only [Sum.Lex.toLex_le_toLex]
            constructor
            · intro _; exact Sum.Lex.sep _ _
            · intro _
              exact le_of_lt (Prod.Lex.toLex_lt_toLex.mpr (Or.inl (lt_of_lt_of_le hx₁lt hy₂le)))
          · have h1 : z₁ = toLex (Sum.inr ⟨y₁, hy₁S, hy₁le⟩) := by rw [← hz₁, toLex_ofLex]
            have h2 : z₂ = toLex (Sum.inl ⟨x₂, hx₂S, hx₂lt⟩) := by rw [← hz₂, toLex_ofLex]
            subst h1 h2
            simp only [Sum.Lex.toLex_le_toLex]
            constructor
            · intro hle
              exfalso
              have hlt : x₂ < y₁ :=
                Prod.Lex.toLex_lt_toLex.mpr (Or.inl (lt_of_lt_of_le hx₂lt hy₁le))
              exact not_lt_of_ge hle hlt
            · intro hle
              cases hle
          · have h1 : z₁ = toLex (Sum.inr ⟨y₁, hy₁S, hy₁le⟩) := by rw [← hz₁, toLex_ofLex]
            have h2 : z₂ = toLex (Sum.inr ⟨y₂, hy₂S, hy₂le⟩) := by rw [← hz₂, toLex_ofLex]
            subst h1 h2
            simp [Sum.Lex.toLex_le_toLex] }
    rw [← e.ordinalType_congr, Ordinal.type_lt_sum_lex]
  have hLo : typeLT Slo ≤ (ω : Ordinal.{0}) ^ k * (B : Ordinal.{0}) := by
    let emb : Slo ↪o (Fin B ×ₗ LexNat k) :=
      OrderEmbedding.ofStrictMono
        (fun x => toLex (⟨(ofLex x.1).1, x.2.2⟩, (ofLex x.1).2))
        (fun x y hxy => by
          have hxy' := Prod.Lex.toLex_lt_toLex.mp
            (show (toLex (ofLex x.1) : ℕ ×ₗ LexNat k) < toLex (ofLex y.1) from hxy)
          apply Prod.Lex.toLex_lt_toLex.mpr
          rcases hxy' with h1 | ⟨h1, h2⟩
          · exact Or.inl h1
          · exact Or.inr ⟨Fin.ext h1, h2⟩)
    calc typeLT Slo
        ≤ typeLT (Fin B ×ₗ LexNat k) := orderEmbedding_typeLT_le emb
      _ = (typeLT (LexNat k)) * (typeLT (Fin B)) := Ordinal.type_lt_prod_lex
      _ = (ω : Ordinal.{0}) ^ k * (B : Ordinal.{0}) := by
          rw [typeLT_lexNat k, Ordinal.type_fin]
  cases k with
  | zero =>
    have hEmpty : IsEmpty Shi := by
      refine ⟨fun ⟨x, hxS, hxge⟩ => ?_⟩
      have h0 : typeLT ({ b : LexNat 0 | (toLex ((ofLex x).1, b) : LexNat 1) ∈ S } :
          Set (LexNat 0)) = 0 := by
        have hlt1 := hLt (ofLex x).1 hxge
        rw [pow_zero] at hlt1
        have hlt_succ : typeLT ({ b : LexNat 0 | (toLex ((ofLex x).1, b) : LexNat 1) ∈ S } :
            Set (LexNat 0)) < Order.succ 0 :=
          lt_of_lt_of_eq hlt1 (by simp)
        exact le_antisymm (Order.lt_succ_iff.mp hlt_succ) zero_le
      have hE := (Ordinal.type_eq_zero_iff_isEmpty).mp h0
      exact hE.false ⟨(ofLex x).2, by simpa using hxS⟩
    have hHi : typeLT Shi = 0 := Ordinal.type_eq_zero_of_empty (· < ·)
    have hBound : (ω : Ordinal.{0}) ^ (1 : ℕ) ≤ (B : Ordinal.{0}) := by
      calc (ω : Ordinal.{0}) ^ (1 : ℕ)
          = typeLT S := hS.symm
        _ = typeLT Slo + typeLT Shi := hSplit
        _ ≤ (ω : Ordinal.{0}) ^ (0 : ℕ) * (B : Ordinal.{0}) + 0 := by rw [hHi]; gcongr
        _ = (B : Ordinal.{0}) := by simp
    exact not_lt_of_ge hBound (by simp [Ordinal.natCast_lt_omega0])
  | succ m =>
    have hSeg : ∀ a ≥ B, Nonempty (PrincipalSeg
        ((· < ·) : ({ b : LexNat (m + 1) | (toLex (a, b) : LexNat (m + 2)) ∈ S } :
          Set (LexNat (m + 1))) → _ → Prop)
        ((· < ·) : LexNat (m + 1) → LexNat (m + 1) → Prop)) := by
      intro a ha
      rw [← Ordinal.type_lt_iff]
      have h1 := hLt a ha
      rwa [← typeLT_lexNat (m + 1)] at h1
    let seg : ∀ a : ℕ, B ≤ a → PrincipalSeg
        ((· < ·) : ({ b : LexNat (m + 1) | (toLex (a, b) : LexNat (m + 2)) ∈ S } :
          Set (LexNat (m + 1))) → _ → Prop)
        ((· < ·) : LexNat (m + 1) → LexNat (m + 1) → Prop) :=
      fun a ha => Classical.choice (hSeg a ha)
    let r : ℕ → ℕ := fun a => if h : B ≤ a then (ofLex (seg a h).top).1 + 1 else 0
    have hr_bound : ∀ (a : ℕ) (ha : B ≤ a)
        (b : { b : LexNat (m + 1) | (toLex (a, b) : LexNat (m + 2)) ∈ S }),
        (ofLex (seg a ha b)).1 < r a := by
      intro a ha b
      simp only [r, ha, ↓reduceDIte]
      have hlt : seg a ha b < (seg a ha).top := (seg a ha).lt_top b
      have hle : (ofLex (seg a ha b)).1 ≤ (ofLex (seg a ha).top).1 := by
        rcases Prod.Lex.toLex_lt_toLex.mp
            (show (toLex (ofLex (seg a ha b)) : ℕ ×ₗ LexNat m) <
              toLex (ofLex (seg a ha).top) from hlt) with h1 | ⟨h1, _⟩
        · exact le_of_lt h1
        · exact le_of_eq h1
      omega
    let F : Shi → LexNat (m + 1) := fun x =>
      let a := (ofLex x.1).1
      let b : { b : LexNat (m + 1) | (toLex (a, b) : LexNat (m + 2)) ∈ S } :=
        ⟨(ofLex x.1).2, by simpa [a] using x.2.1⟩
      let y := seg a x.2.2 b
      toLex ((∑ j ∈ Finset.range a, r j) + (ofLex y).1, (ofLex y).2)
    have hsum_mono : ∀ {a₁ a₂ : ℕ}, a₁ ≤ a₂ →
        ∑ j ∈ Finset.range a₁, r j ≤ ∑ j ∈ Finset.range a₂, r j := by
      intro a₁ a₂ hle
      induction a₂ with
      | zero =>
        have : a₁ = 0 := Nat.eq_zero_of_le_zero hle
        subst this; exact le_refl _
      | succ k ih =>
        by_cases h : a₁ = k + 1
        · subst h; exact le_refl _
        · rw [Finset.sum_range_succ]
          exact le_trans (ih (by omega)) (Nat.le_add_right _ _)
    have hF_mono : StrictMono F := by
      rintro ⟨v₁, hv₁S, hv₁ge⟩ ⟨v₂, hv₂S, hv₂ge⟩ hx
      obtain ⟨a₁, b₁, rfl⟩ : ∃ a b, v₁ = toLex (a, b) := ⟨(ofLex v₁).1, (ofLex v₁).2, rfl⟩
      obtain ⟨a₂, b₂, rfl⟩ : ∃ a b, v₂ = toLex (a, b) := ⟨(ofLex v₂).1, (ofLex v₂).2, rfl⟩
      have hx' : a₁ < a₂ ∨ a₁ = a₂ ∧ b₁ < b₂ :=
        Prod.Lex.toLex_lt_toLex.mp (show (toLex (a₁, b₁) : ℕ ×ₗ LexNat (m + 1)) < toLex (a₂, b₂) from hx)
      dsimp only [F, ofLex_toLex]
      apply Prod.Lex.toLex_lt_toLex.mpr
      rcases hx' with ha_lt | ⟨rfl, hb_lt⟩
      · left
        have hlt1 := hr_bound a₁ hv₁ge ⟨b₁, hv₁S⟩
        have hsum : (∑ j ∈ Finset.range a₁, r j) + r a₁ ≤ ∑ j ∈ Finset.range a₂, r j := by
          rw [← Finset.sum_range_succ]
          exact hsum_mono (Nat.succ_le_of_lt ha_lt)
        omega
      · have hseg_lt : seg a₁ hv₁ge ⟨b₁, hv₁S⟩ < seg a₁ hv₂ge ⟨b₂, hv₂S⟩ :=
          (seg a₁ hv₁ge).map_rel_iff.mpr hb_lt
        have hseg' := Prod.Lex.toLex_lt_toLex.mp
          (show (toLex (ofLex (seg a₁ hv₁ge ⟨b₁, hv₁S⟩)) : ℕ ×ₗ LexNat m) <
            toLex (ofLex (seg a₁ hv₂ge ⟨b₂, hv₂S⟩)) from hseg_lt)
        rcases hseg' with h1 | ⟨h1, h2⟩
        · left; omega
        · right; exact ⟨by omega, h2⟩
    have hHi : typeLT Shi ≤ (ω : Ordinal.{0}) ^ (m + 1) := by
      calc typeLT Shi
          ≤ typeLT (LexNat (m + 1)) := orderEmbedding_typeLT_le (OrderEmbedding.ofStrictMono F hF_mono)
        _ = (ω : Ordinal.{0}) ^ (m + 1) := typeLT_lexNat (m + 1)
    have hBound : (ω : Ordinal.{0}) ^ (m + 2) < (ω : Ordinal.{0}) ^ (m + 2) := by
      calc (ω : Ordinal.{0}) ^ (m + 2)
          = typeLT S := hS.symm
        _ = typeLT Slo + typeLT Shi := hSplit
        _ ≤ (ω : Ordinal.{0}) ^ (m + 1) * (B : Ordinal.{0}) + (ω : Ordinal.{0}) ^ (m + 1) :=
            add_le_add hLo hHi
        _ = (ω : Ordinal.{0}) ^ (m + 1) * ((B : Ordinal.{0}) + 1) := by rw [mul_add_one]
        _ = (ω : Ordinal.{0}) ^ (m + 1) * ((B + 1 : ℕ) : Ordinal.{0}) := by push_cast; rfl
        _ < (ω : Ordinal.{0}) ^ (m + 1) * ω :=
            mul_lt_mul_of_pos_left (Ordinal.natCast_lt_omega0 (B + 1)) (omega0_pow_pos (m + 1))
        _ = (ω : Ordinal.{0}) ^ (m + 2) := (pow_succ ω (m + 1)).symm
    exact lt_irrefl _ hBound

private lemma typeLT_eq_omega_sq_of_inf_cols (S : Set (ℕ ×ₗ ℕ))
    (h : { c : ℕ | { j : ℕ | toLex (c, j) ∈ S }.Infinite }.Infinite) :
    typeLT S = (ω : Ordinal.{0}) ^ (2 : ℕ) := by
  let C : Set ℕ := { c : ℕ | { j : ℕ | toLex (c, j) ∈ S }.Infinite }
  let col : ℕ → ℕ := Nat.nth (· ∈ C)
  have hcol_mono : StrictMono col := Nat.nth_strictMono h
  have hcol_mem : ∀ i, col i ∈ C := fun i => Nat.nth_mem_of_infinite h i
  let row : ℕ → ℕ → ℕ := fun i j => Nat.nth (· ∈ { r : ℕ | toLex (col i, r) ∈ S }) j
  have hrow_mono : ∀ i, StrictMono (row i) := fun i => Nat.nth_strictMono (hcol_mem i)
  have hrow_mem : ∀ i j, toLex (col i, row i j) ∈ S :=
    fun i j => Nat.nth_mem_of_infinite (hcol_mem i) j
  let emb : (ℕ ×ₗ ℕ) ↪o S :=
    OrderEmbedding.ofStrictMono
      (fun p => ⟨toLex (col (ofLex p).1, row (ofLex p).1 (ofLex p).2),
        hrow_mem (ofLex p).1 (ofLex p).2⟩)
      (fun p q hpq => by
        have hpq' := Prod.Lex.toLex_lt_toLex.mp (show toLex (ofLex p) < toLex (ofLex q) from hpq)
        change toLex (col (ofLex p).1, row (ofLex p).1 (ofLex p).2) <
          toLex (col (ofLex q).1, row (ofLex q).1 (ofLex q).2)
        apply Prod.Lex.toLex_lt_toLex.mpr
        rcases hpq' with h1 | ⟨h1, h2⟩
        · exact Or.inl (hcol_mono h1)
        · rw [h1]
          exact Or.inr ⟨rfl, hrow_mono _ h2⟩)
  apply le_antisymm
  · rw [← typeLT_nat_lex_nat]
    exact Ordinal.type_set_le S
  · rw [← typeLT_nat_lex_nat]
    exact orderEmbedding_typeLT_le emb

private lemma exists_bound_finite_slices (S : Set (ℕ ×ₗ ℕ))
    (h : typeLT S ≠ (ω : Ordinal.{0}) ^ (2 : ℕ)) :
    ∃ K : ℕ, ∀ c ≥ K, { j : ℕ | toLex (c, j) ∈ S }.Finite := by
  have hFin : { c : ℕ | { j : ℕ | toLex (c, j) ∈ S }.Infinite }.Finite := by
    by_contra hInf
    exact h (typeLT_eq_omega_sq_of_inf_cols S hInf)
  obtain ⟨K, hK⟩ := hFin.bddAbove
  refine ⟨K + 1, fun c hc => ?_⟩
  by_contra hInf
  have hle : c ≤ K := hK hInf
  omega

/-! ### Section 3: Negative Theorem (`ω ^ n`, `3 ≤ n`) -/

private def coordD0 {m : ℕ} (x : LexNat (m + 3)) : ℕ := (ofLex x).1
private def coordD1 {m : ℕ} (x : LexNat (m + 3)) : ℕ := (ofLex (ofLex x).2).1
private def coordD2 {m : ℕ} (x : LexNat (m + 3)) : ℕ := (ofLex (ofLex (ofLex x).2).2).1

private def coordP0 {m : ℕ} (x : LexNat (m + 3)) : ℕ := coordD0 x
private def coordP1 {m : ℕ} (x : LexNat (m + 3)) : ℕ := coordD0 x + coordD1 x + 1
private def coordP2 {m : ℕ} (x : LexNat (m + 3)) : ℕ := coordD0 x + coordD1 x + coordD2 x + 2

private def speckerBlueDir {m : ℕ} (x y : LexNat (m + 3)) : Prop :=
  x < y ∧ coordP1 x < coordP0 y ∧ coordP0 y < coordP2 x ∧ coordP2 x < coordP1 y

private def speckerBlue (m : ℕ) : SimpleGraph (LexNat (m + 3)) where
  Adj x y := speckerBlueDir x y ∨ speckerBlueDir y x
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x h => by rcases h with ⟨hlt, _⟩ | ⟨hlt, _⟩ <;> exact lt_irrefl x hlt⟩

private lemma nonempty_of_typeLT_eq_pow {k : ℕ} {S : Set (LexNat k)}
    (hS : typeLT S = (ω : Ordinal.{0}) ^ k) : S.Nonempty := by
  by_contra hEmp
  rw [Set.not_nonempty_iff_eq_empty] at hEmp
  have hE : IsEmpty S := by rw [hEmp]; infer_instance
  have h0 : typeLT S = 0 := @Ordinal.type_eq_zero_of_empty S (· < ·) _ hE
  rw [h0] at hS
  exact (ne_of_lt (omega0_pow_pos k)) hS

private lemma not_ramsey_lexNat_add_three (m : ℕ) :
    ¬ (∀ red blue : SimpleGraph (LexNat (m + 3)), IsCompl red blue →
        (∃ s, red.IsClique s ∧ typeLT s = (ω : Ordinal.{0}) ^ (m + 3)) ∨
        ∃ s, blue.IsClique s ∧ #s = 3) := by
  intro hRam
  let blue := speckerBlue m
  let red := blueᶜ
  rcases hRam red blue isCompl_compl.symm with ⟨s, hred, hs⟩ | ⟨s, hblue, hs⟩
  · -- Extract `x, y ∈ s` with `speckerBlueDir x y` via 5 applications of the slice lemma.
    obtain ⟨a₀, -, ha₀⟩ := slice_exists_eq_pow (k := m + 2) s hs 0
    let S₁ : Set (LexNat (m + 2)) := { u | (toLex (a₀, u) : LexNat (m + 3)) ∈ s }
    obtain ⟨a₁, -, ha₁⟩ := slice_exists_eq_pow (k := m + 1) S₁ ha₀ 0
    let S₂ : Set (LexNat (m + 1)) := { v | (toLex (a₁, v) : LexNat (m + 2)) ∈ S₁ }
    obtain ⟨b₀, hb₀_ge, hb₀⟩ := slice_exists_eq_pow (k := m + 2) s hs (a₀ + a₁ + 2)
    let T₁ : Set (LexNat (m + 2)) := { u | (toLex (b₀, u) : LexNat (m + 3)) ∈ s }
    obtain ⟨a₂, ha₂_ge, ha₂⟩ := slice_exists_eq_pow (k := m) S₂ ha₁ b₀
    obtain ⟨w₀, hw₀⟩ := nonempty_of_typeLT_eq_pow ha₂
    let x : LexNat (m + 3) := toLex (a₀, toLex (a₁, toLex (a₂, w₀)))
    have hx_mem : x ∈ s := hw₀
    obtain ⟨b₁, hb₁_ge, hb₁⟩ := slice_exists_eq_pow (k := m + 1) T₁ hb₀ (a₀ + a₁ + a₂ + 2)
    obtain ⟨v₀, hv₀⟩ := nonempty_of_typeLT_eq_pow hb₁
    let y : LexNat (m + 3) := toLex (b₀, toLex (b₁, v₀))
    have hy_mem : y ∈ s := hv₀
    have hxy_lt : x < y := by
      change (toLex (a₀, _) : ℕ ×ₗ LexNat (m + 2)) < toLex (b₀, _)
      exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl (by omega))
    have hdir : speckerBlueDir x y := by
      refine ⟨hxy_lt, ?_, ?_, ?_⟩ <;>
        simp only [coordP0, coordP1, coordP2, coordD0, coordD1, coordD2, x, y, ofLex_toLex] <;>
        omega
    have hred_xy : red.Adj x y := hred hx_mem hy_mem (ne_of_lt hxy_lt)
    exact hred_xy.2 (Or.inl hdir)
  · -- No blue triangle: sort 3 distinct vertices `x < y < z` and derive `p₂ x < p₁ y < p₀ z < p₂ x`.
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := exists_three_of_mk_eq_three hs
    have hNoTri : ∀ x y z : LexNat (m + 3),
        x ∈ s → y ∈ s → z ∈ s → x < y → y < z → False := by
      intro x y z hx hy hz hxy hyz
      have hxz : x < z := lt_trans hxy hyz
      have bxy : blue.Adj x y := hblue hx hy (ne_of_lt hxy)
      have byz : blue.Adj y z := hblue hy hz (ne_of_lt hyz)
      have bxz : blue.Adj x z := hblue hx hz (ne_of_lt hxz)
      have dxy : speckerBlueDir x y := bxy.resolve_right (fun h => not_lt_of_gt hxy h.1)
      have dyz : speckerBlueDir y z := byz.resolve_right (fun h => not_lt_of_gt hyz h.1)
      have dxz : speckerBlueDir x z := bxz.resolve_right (fun h => not_lt_of_gt hxz h.1)
      have h1 := dxy.2.2.2
      have h2 := dyz.2.1
      have h3 := dxz.2.2.1
      omega
    rcases lt_or_gt_of_ne hab with h1 | h1 <;>
    rcases lt_or_gt_of_ne hbc with h2 | h2 <;>
    rcases lt_or_gt_of_ne hac with h3 | h3
    · exact hNoTri a b c ha hb hc h1 h2
    · exact lt_irrefl a (lt_trans (lt_trans h1 h2) h3)
    · exact hNoTri a c b ha hc hb h3 h2
    · exact hNoTri c a b hc ha hb h3 h1
    · exact hNoTri b a c hb ha hc h1 h3
    · exact hNoTri b c a hb hc ha h2 h3
    · exact lt_irrefl a (lt_trans h3 (lt_trans h2 h1))
    · exact hNoTri c b a hc hb ha h2 h1

/-! ### Section 4: Positive Theorem (`ω ^ 2`) via Ultrafilters -/

private noncomputable def natUF : Ultrafilter ℕ := Filter.hyperfilter ℕ

private def colNbhd (B : SimpleGraph (ℕ ×ₗ ℕ)) (x : ℕ ×ₗ ℕ) (col : ℕ) : Set ℕ :=
  { i : ℕ | B.Adj x (toLex (col, i)) }

private def isHeavyCol (B : SimpleGraph (ℕ ×ₗ ℕ)) (col : ℕ) (x : ℕ ×ₗ ℕ) : Prop :=
  colNbhd B x col ∈ natUF

private def fastGrow (L : ℕ → ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, L 0)
  | n + 1 =>
    let p := fastGrow L n
    let next := max (p.1 + 1) p.2
    (next, max p.2 (L next))

private lemma fastGrow_fst_strictMono (L : ℕ → ℕ) : StrictMono (fun n => (fastGrow L n).1) := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  change (fastGrow L n).1 < max ((fastGrow L n).1 + 1) (fastGrow L n).2
  exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)

private lemma fastGrow_snd_ge (L : ℕ → ℕ) : ∀ {a n : ℕ}, a ≤ n → L (fastGrow L a).1 ≤ (fastGrow L n).2 := by
  intro a n
  induction n with
  | zero =>
    intro h
    have ha : a = 0 := Nat.eq_zero_of_le_zero h
    subst ha
    exact le_refl _
  | succ n ih =>
    intro h
    by_cases ha : a = n + 1
    · subst ha
      exact le_max_right _ _
    · exact le_trans (ih (by omega)) (le_max_left _ _)

private lemma fastGrow_bound (L : ℕ → ℕ) {a b : ℕ} (hab : a < b) :
    L (fastGrow L a).1 ≤ (fastGrow L b).1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
  exact le_trans (fastGrow_snd_ge L (by omega)) (le_max_right _ _)

private structure Stage (B : SimpleGraph (ℕ ×ₗ ℕ)) (c : ℕ → ℕ) (n : ℕ) where
  cols : Fin n → ℕ
  rows : Fin n → Finset ℕ
  cols_strictMono : StrictMono cols
  card_rows : ∀ a : Fin n, n - a.val ≤ (rows a).card
  indep : ∀ a b : Fin n, a ≠ b → ∀ i ∈ rows a, ∀ j ∈ rows b,
    ¬ B.Adj (toLex (c (cols a), i)) (toLex (c (cols b), j))
  not_heavy : ∀ a b : Fin n, a ≠ b → ∀ i ∈ rows a,
    ¬ isHeavyCol B (c (cols b)) (toLex (c (cols a), i))

private structure PartialRows (B : SimpleGraph (ℕ ×ₗ ℕ)) (c : ℕ → ℕ)
    {n : ℕ} (cols : Fin n → ℕ) where
  rows : Fin n → Finset ℕ
  indep : ∀ a b : Fin n, a ≠ b → ∀ i ∈ rows a, ∀ j ∈ rows b,
    ¬ B.Adj (toLex (c (cols a), i)) (toLex (c (cols b), j))
  not_heavy : ∀ a b : Fin n, a ≠ b → ∀ i ∈ rows a,
    ¬ isHeavyCol B (c (cols b)) (toLex (c (cols a), i))

private noncomputable def addOneRow (B : SimpleGraph (ℕ ×ₗ ℕ)) (c : ℕ → ℕ)
    (hGood : ∀ p q : ℕ, p ≠ q → { i : ℕ | ¬ isHeavyCol B (c q) (toLex (c p, i)) } ∈ natUF)
    {n : ℕ} {cols : Fin n → ℕ} (hCols : StrictMono cols)
    (P : PartialRows B c cols) (a₀ : Fin n) :
    { P' : PartialRows B c cols //
      (∀ a, P.rows a ⊆ P'.rows a) ∧ (P.rows a₀).card + 1 ≤ (P'.rows a₀).card } := by
  classical
  let U : Set ℕ :=
    ((P.rows a₀ : Set ℕ)ᶜ) ∩
    (⋂ b ∈ (Finset.univ.erase a₀),
      { i : ℕ | ¬ isHeavyCol B (c (cols b)) (toLex (c (cols a₀), i)) } ∩
      (⋂ j ∈ P.rows b, (colNbhd B (toLex (c (cols b), j)) (c (cols a₀)))ᶜ))
  have hU : U ∈ natUF := by
    refine Filter.inter_mem ?_ ?_
    · exact (P.rows a₀).finite_toSet.compl_mem_hyperfilter
    · rw [Filter.biInter_finset_mem]
      intro b hb
      have hba : b ≠ a₀ := (Finset.mem_erase.mp hb).1
      refine Filter.inter_mem ?_ ?_
      · exact hGood (cols a₀) (cols b) (hCols.injective.ne hba.symm)
      · rw [Filter.biInter_finset_mem]
        intro j hj
        exact Ultrafilter.compl_mem_iff_notMem.mpr (P.not_heavy b a₀ hba j hj)
  have hNe : U.Nonempty := Ultrafilter.nonempty_of_mem hU
  let iNew : ℕ := Classical.choose hNe
  have hiNew : iNew ∈ U := Classical.choose_spec hNe
  have hiNotMem : iNew ∉ P.rows a₀ := by
    simpa [U] using hiNew.1
  have hiGood : ∀ b : Fin n, b ≠ a₀ →
      ¬ isHeavyCol B (c (cols b)) (toLex (c (cols a₀), iNew)) := by
    intro b hba
    exact (Set.mem_iInter₂.mp hiNew.2 b (Finset.mem_erase.mpr ⟨hba, Finset.mem_univ b⟩)).1
  have hiIndep : ∀ b : Fin n, b ≠ a₀ → ∀ j ∈ P.rows b,
      ¬ B.Adj (toLex (c (cols b), j)) (toLex (c (cols a₀), iNew)) := by
    intro b hba j hj
    have h1 := (Set.mem_iInter₂.mp hiNew.2 b (Finset.mem_erase.mpr ⟨hba, Finset.mem_univ b⟩)).2
    exact Set.mem_iInter₂.mp h1 j hj
  let rows' : Fin n → Finset ℕ := Function.update P.rows a₀ (insert iNew (P.rows a₀))
  refine ⟨⟨rows', ?_, ?_⟩, ?_, ?_⟩
  · intro a b hab i hi j hj
    by_cases ha : a = a₀
    · subst ha
      have hba : b ≠ a := hab.symm
      rw [show rows' a = insert iNew (P.rows a) by simp [rows']] at hi
      rw [show rows' b = P.rows b by simp [rows', hba]] at hj
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · intro hAdj
        exact hiIndep b hba j hj hAdj.symm
      · exact P.indep a b hab i hi' j hj
    · by_cases hb : b = a₀
      · subst hb
        rw [show rows' a = P.rows a by simp [rows', ha]] at hi
        rw [show rows' b = insert iNew (P.rows b) by simp [rows']] at hj
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · exact hiIndep a ha i hi
        · exact P.indep a b hab i hi j hj'
      · rw [show rows' a = P.rows a by simp [rows', ha]] at hi
        rw [show rows' b = P.rows b by simp [rows', hb]] at hj
        exact P.indep a b hab i hi j hj
  · intro a b hab i hi
    by_cases ha : a = a₀
    · subst ha
      rw [show rows' a = insert iNew (P.rows a) by simp [rows']] at hi
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact hiGood b hab.symm
      · exact P.not_heavy a b hab i hi'
    · rw [show rows' a = P.rows a by simp [rows', ha]] at hi
      exact P.not_heavy a b hab i hi
  · intro a
    by_cases ha : a = a₀
    · subst ha
      simp only [rows', Function.update_self]
      exact Finset.subset_insert iNew (P.rows a)
    · simp [rows', ha]
  · simp only [rows', Function.update_self, Finset.card_insert_of_notMem hiNotMem, le_refl]

private noncomputable def addRowsPrefix (B : SimpleGraph (ℕ ×ₗ ℕ)) (c : ℕ → ℕ)
    (hGood : ∀ p q : ℕ, p ≠ q → { i : ℕ | ¬ isHeavyCol B (c q) (toLex (c p, i)) } ∈ natUF)
    {n : ℕ} {cols : Fin n → ℕ} (hCols : StrictMono cols)
    (P₀ : PartialRows B c cols) :
    (k : ℕ) → k ≤ n →
    { P : PartialRows B c cols //
      (∀ a, P₀.rows a ⊆ P.rows a) ∧
      ∀ a : Fin n, a.val < k → (P₀.rows a).card + 1 ≤ (P.rows a).card }
  | 0, _ => ⟨P₀, fun _ => Finset.Subset.refl _, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | k + 1, hk =>
    let prev := addRowsPrefix B c hGood hCols P₀ k (Nat.le_of_succ_le hk)
    let a₀ : Fin n := ⟨k, hk⟩
    let next := addOneRow B c hGood hCols prev.1 a₀
    ⟨next.1,
      fun a => Finset.Subset.trans (prev.2.1 a) (next.2.1 a),
      fun a ha => by
        by_cases hlt : a.val < k
        · exact le_trans (prev.2.2 a hlt) (Finset.card_le_card (next.2.1 a))
        · have heq : a = a₀ := Fin.ext (show a.val = k by omega)
          subst heq
          exact le_trans (Nat.add_le_add_right (Finset.card_le_card (prev.2.1 a₀)) 1) next.2.2⟩

private noncomputable def stepStage (B : SimpleGraph (ℕ ×ₗ ℕ)) (c : ℕ → ℕ)
    (hc : StrictMono c)
    (hGood : ∀ p q : ℕ, p ≠ q → { i : ℕ | ¬ isHeavyCol B (c q) (toLex (c p, i)) } ∈ natUF)
    (K : (ℕ ×ₗ ℕ) → ℕ)
    (hK : ∀ x : ℕ ×ₗ ℕ, ∀ col ≥ K x, ¬ isHeavyCol B col x)
    {n : ℕ} (s : Stage B c n) :
    { s' : Stage B c (n + 1) //
      (∀ a : Fin n, s'.cols a.castSucc = s.cols a) ∧
      (∀ a : Fin n, s.rows a ⊆ s'.rows a.castSucc) } := by
  let mNew : ℕ :=
    1 + (Finset.univ.sup s.cols) +
      Finset.univ.sup (fun a : Fin n => (s.rows a).sup (fun i => K (toLex (c (s.cols a), i))))
  let cols' : Fin (n + 1) → ℕ := Fin.snoc s.cols mNew
  have hCols' : StrictMono cols' := by
    intro a b hab
    revert hab
    refine Fin.lastCases ?_ (fun a' => ?_) a
    · intro hab
      exact absurd hab (not_lt.mpr (Fin.le_last b))
    · refine Fin.lastCases ?_ (fun b' => ?_) b
      · intro _
        simp only [cols', Fin.snoc_castSucc, Fin.snoc_last]
        have hle : s.cols a' ≤ Finset.univ.sup s.cols :=
          Finset.le_sup (f := s.cols) (Finset.mem_univ a')
        omega
      · intro hab
        simp only [cols', Fin.snoc_castSucc]
        exact s.cols_strictMono (Fin.castSucc_lt_castSucc_iff.mp hab)
  let rows₀ : Fin (n + 1) → Finset ℕ := Fin.snoc s.rows ∅
  let P₀ : PartialRows B c cols' :=
    { rows := rows₀
      indep := by
        intro a b hab i hi j hj
        revert hab hi hj
        refine Fin.lastCases ?_ (fun a' => ?_) a
        · intro _ hi _
          simp [rows₀] at hi
        · refine Fin.lastCases ?_ (fun b' => ?_) b
          · intro _ _ hj
            simp [rows₀] at hj
          · intro hab hi hj
            simp only [cols', rows₀, Fin.snoc_castSucc] at hi hj ⊢
            exact s.indep a' b' (fun h => hab (congrArg Fin.castSucc h)) i hi j hj
      not_heavy := by
        intro a b hab i hi
        revert hab hi
        refine Fin.lastCases ?_ (fun a' => ?_) a
        · intro _ hi
          simp [rows₀] at hi
        · refine Fin.lastCases ?_ (fun b' => ?_) b
          · intro _ hi
            simp only [cols', rows₀, Fin.snoc_castSucc, Fin.snoc_last] at hi ⊢
            apply hK (toLex (c (s.cols a'), i)) (c mNew)
            have h1 : K (toLex (c (s.cols a'), i)) ≤
                (s.rows a').sup (fun j => K (toLex (c (s.cols a'), j))) :=
              Finset.le_sup (f := fun j => K (toLex (c (s.cols a'), j))) hi
            have h2 : (s.rows a').sup (fun j => K (toLex (c (s.cols a'), j))) ≤
                Finset.univ.sup (fun a : Fin n =>
                  (s.rows a).sup (fun j => K (toLex (c (s.cols a), j)))) :=
              Finset.le_sup
                (f := fun a : Fin n => (s.rows a).sup (fun j => K (toLex (c (s.cols a), j))))
                (Finset.mem_univ a')
            have h3 : mNew ≤ c mNew := hc.id_le mNew
            omega
          · intro hab hi
            simp only [cols', rows₀, Fin.snoc_castSucc] at hi ⊢
            exact s.not_heavy a' b' (fun h => hab (congrArg Fin.castSucc h)) i hi }
  let res := addRowsPrefix B c hGood hCols' P₀ (n + 1) (le_refl _)
  refine ⟨⟨cols', res.1.rows, hCols', ?_, res.1.indep, res.1.not_heavy⟩, ?_, ?_⟩
  · intro a
    refine Fin.lastCases ?_ (fun a' => ?_) a
    · have h1 := res.2.2 (Fin.last n) (Nat.lt_succ_self n)
      simpa [P₀, rows₀] using h1
    · have h1 := res.2.2 a'.castSucc a'.castSucc.isLt
      have h2 := s.card_rows a'
      simp only [P₀, rows₀, Fin.snoc_castSucc] at h1
      have hlt : a'.val < n := a'.isLt
      change n + 1 - a'.val ≤ (res.1.rows a'.castSucc).card
      omega
  · intro a
    simp [cols']
  · intro a
    simpa [P₀, rows₀] using res.2.1 a.castSucc

private lemma indep_omega_sq_of_col_indep (B : SimpleGraph (ℕ ×ₗ ℕ))
    (hTri : ∀ x y z : ℕ ×ₗ ℕ, B.Adj x y → B.Adj y z → ¬ B.Adj x z)
    (hCol : ∀ c i j : ℕ, ¬ B.Adj (toLex (c, i)) (toLex (c, j))) :
    ∃ S : Set (ℕ ×ₗ ℕ), (∀ p ∈ S, ∀ q ∈ S, ¬ B.Adj p q) ∧
      typeLT S = (ω : Ordinal.{0}) ^ (2 : ℕ) := by
  classical
  -- Escape 1: some column's heavy set has order type `ω ^ 2`.
  by_cases hH : ∃ col : ℕ, typeLT ({ x : ℕ ×ₗ ℕ | isHeavyCol B col x } : Set (ℕ ×ₗ ℕ)) =
      (ω : Ordinal.{0}) ^ (2 : ℕ)
  · obtain ⟨col, hcol⟩ := hH
    refine ⟨{ x | isHeavyCol B col x }, ?_, hcol⟩
    intro x hx y hy hxy
    have hInter : (colNbhd B x col ∩ colNbhd B y col) ∈ natUF := Filter.inter_mem hx hy
    obtain ⟨i, hxi, hyi⟩ := Ultrafilter.nonempty_of_mem hInter
    exact hTri x (toLex (col, i)) y hxi hyi.symm hxy
  -- Escape 2: some single vertex's blue neighborhood has order type `ω ^ 2`.
  by_cases hN : ∃ x : ℕ ×ₗ ℕ, typeLT ({ y : ℕ ×ₗ ℕ | B.Adj x y } : Set (ℕ ×ₗ ℕ)) =
      (ω : Ordinal.{0}) ^ (2 : ℕ)
  · obtain ⟨x, hx⟩ := hN
    refine ⟨{ y | B.Adj x y }, ?_, hx⟩
    intro y hy z hz hyz
    exact hTri x y z hy hyz hz
  push Not at hH hN
  -- Extract finiteness bounds `L col` and `K x`.
  let L : ℕ → ℕ := fun col =>
    Classical.choose (exists_bound_finite_slices { x | isHeavyCol B col x } (hH col))
  have hL : ∀ col : ℕ, ∀ col' ≥ L col, { j : ℕ | isHeavyCol B col (toLex (col', j)) }.Finite :=
    fun col => Classical.choose_spec (exists_bound_finite_slices { x | isHeavyCol B col x } (hH col))
  let K : (ℕ ×ₗ ℕ) → ℕ := fun x =>
    Classical.choose (exists_bound_finite_slices { y | B.Adj x y } (hN x))
  have hK_fin : ∀ x : ℕ ×ₗ ℕ, ∀ col ≥ K x, (colNbhd B x col).Finite :=
    fun x => Classical.choose_spec (exists_bound_finite_slices { y | B.Adj x y } (hN x))
  have hK : ∀ x : ℕ ×ₗ ℕ, ∀ col ≥ K x, ¬ isHeavyCol B col x :=
    fun x col hcol => (hK_fin x col hcol).notMem_hyperfilter
  -- Build a strictly increasing column sequence `d` such that `a < b → L (d a) ≤ d b`.
  let d : ℕ → ℕ := fun n => (fastGrow L n).1
  have hd_mono : StrictMono d := fastGrow_fst_strictMono L
  have hd_L : ∀ {a b : ℕ}, a < b → L (d a) ≤ d b := fun hab => fastGrow_bound L hab
  -- Auxiliary Green graph `G` on column indices.
  let greenDir : ℕ → ℕ → Prop := fun a b =>
    a < b ∧ { i : ℕ | isHeavyCol B (d b) (toLex (d a, i)) } ∈ natUF
  let G : SimpleGraph ℕ :=
    { Adj := fun a b => greenDir a b ∨ greenDir b a
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun a h => by rcases h with ⟨hlt, _⟩ | ⟨hlt, _⟩ <;> exact lt_irrefl a hlt⟩ }
  have hG_tri : ∀ a b c : ℕ, G.Adj a b → G.Adj b c → ¬ G.Adj a c := by
    have hOrd : ∀ a b c : ℕ, a < b → b < c → G.Adj a b → G.Adj b c → G.Adj a c → False := by
      intro a b c hab hbc g1 g2 g3
      have hac : a < c := lt_trans hab hbc
      have h1 := (g1.resolve_right (fun h => not_lt_of_gt hab h.1)).2
      have h2 := (g2.resolve_right (fun h => not_lt_of_gt hbc h.1)).2
      have h3 := (g3.resolve_right (fun h => not_lt_of_gt hac h.1)).2
      obtain ⟨i, hi_b, hi_c⟩ := Ultrafilter.nonempty_of_mem (Filter.inter_mem h1 h3)
      let x : ℕ ×ₗ ℕ := toLex (d a, i)
      obtain ⟨j, hxj, hj_c⟩ := Ultrafilter.nonempty_of_mem (Filter.inter_mem hi_b h2)
      let y : ℕ ×ₗ ℕ := toLex (d b, j)
      obtain ⟨k, hxk, hyk⟩ := Ultrafilter.nonempty_of_mem (Filter.inter_mem hi_c hj_c)
      let z : ℕ ×ₗ ℕ := toLex (d c, k)
      exact hTri x y z hxj hyk hxk
    intro a b c g1 g2 g3
    rcases lt_or_gt_of_ne (G.ne_of_adj g1) with hab | hab <;>
    rcases lt_or_gt_of_ne (G.ne_of_adj g2) with hbc | hbc <;>
    rcases lt_or_gt_of_ne (G.ne_of_adj g3) with hac | hac
    · exact hOrd a b c hab hbc g1 g2 g3
    · exact lt_irrefl a (lt_trans (lt_trans hab hbc) hac)
    · exact hOrd a c b hac hbc g3 g2.symm g1
    · exact hOrd c a b hac hab g3.symm g1 g2.symm
    · exact hOrd b a c hab hac g1.symm g3 g2
    · exact hOrd b c a hbc hac g2 g3.symm g1.symm
    · exact lt_irrefl a (lt_trans hac (lt_trans hbc hab))
    · exact hOrd c b a hbc hab g2.symm g1.symm g3.symm
  -- Apply `ω → (ω, 3)²` to `G` to get an infinite independent set `Y` of column indices.
  obtain ⟨Y, hY_inf, hY_indep⟩ := ramsey_omega_three G hG_tri
  let yNth : ℕ → ℕ := Nat.nth (· ∈ Y)
  have hyNth_mono : StrictMono yNth := Nat.nth_strictMono hY_inf
  have hyNth_mem : ∀ m, yNth m ∈ Y := fun m => Nat.nth_mem_of_infinite hY_inf m
  let c : ℕ → ℕ := fun m => d (yNth m)
  have hc_mono : StrictMono c := hd_mono.comp hyNth_mono
  have hGood : ∀ p q : ℕ, p ≠ q → { i : ℕ | ¬ isHeavyCol B (c q) (toLex (c p, i)) } ∈ natUF := by
    intro p q hpq
    rcases lt_or_gt_of_ne hpq with hlt | hlt
    · have hnotG : ¬ G.Adj (yNth p) (yNth q) := hY_indep (yNth p) (hyNth_mem p) (yNth q) (hyNth_mem q)
      have hnotMem : { i : ℕ | isHeavyCol B (c q) (toLex (c p, i)) } ∉ natUF := by
        intro hmem
        exact hnotG (Or.inl ⟨hyNth_mono hlt, hmem⟩)
      exact Ultrafilter.compl_mem_iff_notMem.mpr hnotMem
    · have hFin : { i : ℕ | isHeavyCol B (c q) (toLex (c p, i)) }.Finite :=
        hL (c q) (c p) (hd_L (hyNth_mono hlt))
      exact hFin.compl_mem_hyperfilter
  -- Build the chain of stages `st n : Stage B c n`.
  let st0 : Stage B c 0 :=
    { cols := Fin.elim0
      rows := Fin.elim0
      cols_strictMono := fun a => a.elim0
      card_rows := fun a => a.elim0
      indep := fun a => a.elim0
      not_heavy := fun a => a.elim0 }
  let st : (n : ℕ) → Stage B c n :=
    Nat.rec st0 (fun _ prev => (stepStage B c hc_mono hGood K hK prev).1)
  have hSt_cols_succ : ∀ (n : ℕ) (a : Fin n), (st (n + 1)).cols a.castSucc = (st n).cols a :=
    fun n a => (stepStage B c hc_mono hGood K hK (st n)).2.1 a
  have hSt_rows_succ : ∀ (n : ℕ) (a : Fin n), (st n).rows a ⊆ (st (n + 1)).rows a.castSucc :=
    fun n a => (stepStage B c hc_mono hGood K hK (st n)).2.2 a
  have hSt_cols_mono : ∀ {n m : ℕ} (hnm : n ≤ m) (k : ℕ) (hk : k < n),
      (st m).cols ⟨k, lt_of_lt_of_le hk hnm⟩ = (st n).cols ⟨k, hk⟩ := by
    intro n m hnm
    induction m with
    | zero =>
      intro k hk; omega
    | succ m ih =>
      intro k hk
      by_cases h : n = m + 1
      · subst h; rfl
      · have hnm' : n ≤ m := by omega
        have h1 := hSt_cols_succ m ⟨k, lt_of_lt_of_le hk hnm'⟩
        exact h1.trans (ih hnm' k hk)
  have hSt_rows_mono : ∀ {n m : ℕ} (hnm : n ≤ m) (k : ℕ) (hk : k < n),
      (st n).rows ⟨k, hk⟩ ⊆ (st m).rows ⟨k, lt_of_lt_of_le hk hnm⟩ := by
    intro n m hnm
    induction m with
    | zero =>
      intro k hk; omega
    | succ m ih =>
      intro k hk
      by_cases h : n = m + 1
      · subst h; exact Finset.Subset.refl _
      · have hnm' : n ≤ m := by omega
        exact Finset.Subset.trans (ih hnm' k hk) (hSt_rows_succ m ⟨k, lt_of_lt_of_le hk hnm'⟩)
  -- Final `B`-independent set `S` of order type `ω ^ 2`.
  let S : Set (ℕ ×ₗ ℕ) :=
    { p | ∃ (n : ℕ) (a : Fin n), (ofLex p).1 = c ((st n).cols a) ∧ (ofLex p).2 ∈ (st n).rows a }
  refine ⟨S, ?_, ?_⟩
  · -- `S` is `B`-independent.
    rintro p ⟨n₁, a₁, hp₁, hp₂⟩ q ⟨n₂, a₂, hq₁, hq₂⟩
    let N := max n₁ n₂
    have ha₁_lt : a₁.val < N := lt_of_lt_of_le a₁.isLt (le_max_left _ _)
    have ha₂_lt : a₂.val < N := lt_of_lt_of_le a₂.isLt (le_max_right _ _)
    have hp₁' : (ofLex p).1 = c ((st N).cols ⟨a₁.val, ha₁_lt⟩) := by
      rw [hSt_cols_mono (le_max_left n₁ n₂) a₁.val a₁.isLt]; exact hp₁
    have hq₁' : (ofLex q).1 = c ((st N).cols ⟨a₂.val, ha₂_lt⟩) := by
      rw [hSt_cols_mono (le_max_right n₁ n₂) a₂.val a₂.isLt]; exact hq₁
    have hp₂' : (ofLex p).2 ∈ (st N).rows ⟨a₁.val, ha₁_lt⟩ :=
      hSt_rows_mono (le_max_left n₁ n₂) a₁.val a₁.isLt hp₂
    have hq₂' : (ofLex q).2 ∈ (st N).rows ⟨a₂.val, ha₂_lt⟩ :=
      hSt_rows_mono (le_max_right n₁ n₂) a₂.val a₂.isLt hq₂
    have hp_eq : p = toLex (c ((st N).cols ⟨a₁.val, ha₁_lt⟩), (ofLex p).2) := by
      rw [← hp₁']; rfl
    have hq_eq : q = toLex (c ((st N).cols ⟨a₂.val, ha₂_lt⟩), (ofLex q).2) := by
      rw [← hq₁']; rfl
    rw [hp_eq, hq_eq]
    by_cases hIdx : a₁.val = a₂.val
    · have hfin : (⟨a₁.val, ha₁_lt⟩ : Fin N) = ⟨a₂.val, ha₂_lt⟩ := Fin.ext hIdx
      rw [hfin]
      exact hCol _ _ _
    · exact (st N).indep ⟨a₁.val, ha₁_lt⟩ ⟨a₂.val, ha₂_lt⟩
        (fun h => hIdx (congrArg Fin.val h)) _ hp₂' _ hq₂'
  · -- `typeLT S = ω ^ 2` via infinitely many columns with infinitely many rows.
    apply typeLT_eq_omega_sq_of_inf_cols
    let M : ℕ → ℕ := fun k => (st (k + 1)).cols (Fin.last k)
    have hM_mono : StrictMono M := by
      intro a b hab
      have ha : M a = (st (b + 1)).cols ⟨a, by omega⟩ := by
        symm
        exact hSt_cols_mono (by omega) a (Nat.lt_succ_self a)
      rw [ha]
      exact (st (b + 1)).cols_strictMono (show (⟨a, by omega⟩ : Fin (b + 1)) < Fin.last b from hab)
    have hRange_inf : (Set.range (fun k => c (M k))).Infinite :=
      Set.infinite_range_of_injective (hc_mono.comp hM_mono).injective
    refine hRange_inf.mono ?_
    rintro _ ⟨k, rfl⟩
    change { j : ℕ | toLex (c (M k), j) ∈ S }.Infinite
    by_contra hFin
    have hFin' : { j : ℕ | toLex (c (M k), j) ∈ S }.Finite := Set.not_infinite.mp hFin
    let n := k + 1 + hFin'.toFinset.card
    let F : Finset ℕ := (st n).rows ⟨k, by omega⟩
    have hSub : F ⊆ hFin'.toFinset := by
      intro j hj
      rw [Set.Finite.mem_toFinset]
      refine ⟨n, ⟨k, by omega⟩, ?_, hj⟩
      simp only [ofLex_toLex]
      congr 1
      exact (hSt_cols_mono (by omega : k + 1 ≤ n) k (Nat.lt_succ_self k)).symm
    have hCard1 : F.card ≤ hFin'.toFinset.card := Finset.card_le_card hSub
    have hCard2 : n - k ≤ F.card := (st n).card_rows ⟨k, by omega⟩
    omega

private lemma ramsey_nat_lex_nat :
    ∀ red blue : SimpleGraph (ℕ ×ₗ ℕ), IsCompl red blue →
      (∃ s, red.IsClique s ∧ typeLT s = (ω : Ordinal.{0}) ^ (2 : ℕ)) ∨
      ∃ s, blue.IsClique s ∧ #s = 3 := by
  intro red blue hcompl
  by_cases hTri : ∃ s, blue.IsClique s ∧ #s = 3
  · exact Or.inr hTri
  · left
    have hNoTri := triangleFree_of_no_blue_three hTri
    have hColSlice : ∀ c : ℕ, ∃ A : Set ℕ, A.Infinite ∧
        ∀ i ∈ A, ∀ j ∈ A, ¬ blue.Adj (toLex (c, i)) (toLex (c, j)) := by
      intro c
      let Gc : SimpleGraph ℕ :=
        { Adj := fun i j => blue.Adj (toLex (c, i)) (toLex (c, j))
          symm := ⟨fun _ _ h => h.symm⟩
          loopless := ⟨fun i h => blue.loopless.irrefl _ h⟩ }
      exact ramsey_omega_three Gc (fun a b d h1 h2 h3 => hNoTri _ _ _ h1 h2 h3)
    let A : ℕ → Set ℕ := fun c => Classical.choose (hColSlice c)
    have hA_inf : ∀ c, (A c).Infinite := fun c => (Classical.choose_spec (hColSlice c)).1
    have hA_indep : ∀ c, ∀ i ∈ A c, ∀ j ∈ A c, ¬ blue.Adj (toLex (c, i)) (toLex (c, j)) :=
      fun c => (Classical.choose_spec (hColSlice c)).2
    let emb : (ℕ ×ₗ ℕ) ↪o (ℕ ×ₗ ℕ) :=
      OrderEmbedding.ofStrictMono
        (fun p => toLex ((ofLex p).1, Nat.nth (· ∈ A (ofLex p).1) (ofLex p).2))
        (fun p q hpq => by
          have hpq' := Prod.Lex.toLex_lt_toLex.mp (show toLex (ofLex p) < toLex (ofLex q) from hpq)
          apply Prod.Lex.toLex_lt_toLex.mpr
          rcases hpq' with h1 | ⟨h1, h2⟩
          · exact Or.inl h1
          · rw [h1]
            exact Or.inr ⟨rfl, Nat.nth_strictMono (hA_inf (ofLex q).1) h2⟩)
    let B : SimpleGraph (ℕ ×ₗ ℕ) := blue.comap emb
    have hB_tri : ∀ x y z : ℕ ×ₗ ℕ, B.Adj x y → B.Adj y z → ¬ B.Adj x z :=
      fun x y z h1 h2 h3 => hNoTri (emb x) (emb y) (emb z) h1 h2 h3
    have hB_col : ∀ c i j : ℕ, ¬ B.Adj (toLex (c, i)) (toLex (c, j)) := fun c i j =>
      hA_indep c _ (Nat.nth_mem_of_infinite (hA_inf c) i) _ (Nat.nth_mem_of_infinite (hA_inf c) j)
    obtain ⟨S, hS_indep, hS_type⟩ := indep_omega_sq_of_col_indep B hB_tri hB_col
    refine ⟨emb '' S, ?_, ?_⟩
    · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hne
      exact (isCompl_adj_iff hcompl hne).mpr (hS_indep p hp q hq)
    · let iso : S ≃o (emb '' S : Set (ℕ ×ₗ ℕ)) :=
        { toEquiv := Equiv.Set.image emb S emb.injective
          map_rel_iff' := fun {a b} => emb.map_rel_iff }
      rw [← iso.ordinalType_congr, hS_type]

/-! ### Section 5: Main Theorems -/

/--
Specker [Sp57] proved that when $α=ω^2$ any red/blue
colouring of the edges of $K_α$ there is either a red $K_α$ or a blue $K_3$.
-/
theorem erdos_590.variants.two : OrdinalCardinalRamsey (ω ^ 2) (ω ^ 2) 3 := by
  have hα : Ordinal.lift.{_, 0} (typeLT (ℕ ×ₗ ℕ)) = ω ^ 2 := by
    rw [typeLT_nat_lex_nat]
    exact lift_omega0_pow 2
  have hβ : Ordinal.lift.{_, 0} ((ω : Ordinal.{0}) ^ (2 : ℕ)) = ω ^ 2 := lift_omega0_pow 2
  have hc : Cardinal.lift.{_, 0} (3 : Cardinal.{0}) = 3 := by simp
  rw [ordinalCardinalRamsey_iff_of_lift_type_eq hα hβ hc]
  exact ramsey_nat_lex_nat

/--
Specker [Sp57] proved that when $α=ω^n$ for $3≤ n < \omega$ then it is not the case that any
red/blue colouring of the edges of $K_α$ there is either a red $K_α$ or a blue $K_3$.
-/
theorem erdos_590.variants.ge_three_false {n : ℕ} (h : 3 ≤ n) :
    ¬ OrdinalCardinalRamsey (ω ^ n) (ω ^ n) 3 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
  have hα : Ordinal.lift.{_, 0} (typeLT (LexNat (m + 3))) = ω ^ (m + 3) := by
    rw [typeLT_lexNat]
    exact lift_omega0_pow (m + 3)
  have hβ : Ordinal.lift.{_, 0} ((ω : Ordinal.{0}) ^ (m + 3)) = ω ^ (m + 3) :=
    lift_omega0_pow (m + 3)
  have hc : Cardinal.lift.{_, 0} (3 : Cardinal.{0}) = 3 := by simp
  rw [ordinalCardinalRamsey_iff_of_lift_type_eq hα hβ hc]
  exact not_ramsey_lexNat_add_three m

end Erdos590
