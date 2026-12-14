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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Tactic.Linarith

/-!
# Tuza's Conjecture — Haxell's Bound (`τ(G) ≤ (66/23) ν(G)`)

Formal proof of `TuzaConjecture.tuza_conjecture.variants.haxell`:
for every finite simple graph $G$, $\tau(G) \le \frac{66}{23} \nu(G)$ (in fact we prove
the tighter elementary integer inequality $265\,\tau(G) \le 759\,\nu(G)$, i.e.
$\tau(G) \le \frac{759}{265}\nu(G) < \frac{66}{23}\nu(G)$).

The proof combines:
1. A finite Max-Cut triangle-cover lemma: any edge set $H$ has a subset $M \subseteq H$
   of size $\le |H|/2$ meeting every triangle contained in $H$.
2. A two-layer exchange cover theorem (`3m - q - q'`) for lexicographically maximal
   triangle packings.
3. A refined one-step `T₁`-packing cover theorem (`3n - q₁ - w_out`) using opposite-edge
   elimination and maximal `W₁` closure.
4. Max-Cut covers keeping `E_red(Q)` and eliminating `T₁`-triangles via `W_out`, combined
   linearly to yield $265\,\tau(G) \le 759\,\nu(G)$.
-/

@[expose] public section

namespace TuzaConjecture

variable {V : Type*}

/-- `C` is a **triangle cover** of `G`: a set of edges of `G` meeting every triangle of `G`.
Removing the edges of `C` from `G` leaves a triangle-free graph. -/
def IsTriangleCover (G : SimpleGraph V) (C : Set (Sym2 V)) : Prop :=
  C ⊆ G.edgeSet ∧ ∀ t : Finset V, G.IsNClique 3 t → ∃ e ∈ C, ∀ x ∈ e, x ∈ t

/-- `T` is a **triangle packing** of `G`: a set of pairwise edge-disjoint triangles of `G`.
Two distinct triangles are edge-disjoint exactly when they share at most one vertex. -/
def IsTrianglePacking (G : SimpleGraph V) (T : Set (Finset V)) : Prop :=
  (∀ t ∈ T, G.IsNClique 3 t) ∧
    ∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ → ((t₁ : Set V) ∩ (t₂ : Set V)).ncard ≤ 1

/-- The **triangle covering number** `τ(G)`: the least number of edges meeting every triangle
of `G`. -/
noncomputable def triangleCoverNumber (G : SimpleGraph V) : ℕ :=
  sInf {n | ∃ C : Set (Sym2 V), IsTriangleCover G C ∧ C.ncard = n}

/-- The **triangle packing number** `ν(G)`: the greatest number of pairwise edge-disjoint
triangles of `G`. -/
noncomputable def trianglePackingNumber (G : SimpleGraph V) : ℕ :=
  sSup {n | ∃ T : Set (Finset V), IsTrianglePacking G T ∧ T.ncard = n}

section Helpers

/-! ### Part 1: Triangle edges, packings, covers, and opposite-edge geometry -/

/-- The finite set of unordered pairs of distinct vertices in a finset `t`. -/
def triEdges [DecidableEq V] (t : Finset V) : Finset (Sym2 V) :=
  t.offDiag.image (fun p => s(p.1, p.2))

lemma mem_triEdges [DecidableEq V] {t : Finset V} {e : Sym2 V} :
    e ∈ triEdges t ↔ ∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ e = s(a, b) := by
  simp only [triEdges, Finset.mem_image, Finset.mem_offDiag, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨ha, hb, hab⟩, rfl⟩
    exact ⟨a, ha, b, hb, hab, rfl⟩
  · rintro ⟨a, ha, b, hb, hab, rfl⟩
    exact ⟨a, b, ⟨ha, hb, hab⟩, rfl⟩

lemma pair_mem_triEdges [DecidableEq V] {t : Finset V} {a b : V} :
    s(a, b) ∈ triEdges t ↔ a ∈ t ∧ b ∈ t ∧ a ≠ b := by
  rw [mem_triEdges]
  constructor
  · rintro ⟨x, hx, y, hy, hxy, h⟩
    rw [Sym2.eq_iff] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hx, hy, hxy⟩
    · exact ⟨hy, hx, hxy.symm⟩
  · rintro ⟨ha, hb, hab⟩
    exact ⟨a, ha, b, hb, hab, rfl⟩

lemma not_isDiag_of_mem_triEdges [DecidableEq V] {t : Finset V} {e : Sym2 V}
    (he : e ∈ triEdges t) : ¬ e.IsDiag := by
  rcases mem_triEdges.mp he with ⟨a, _, b, _, hab, rfl⟩
  exact Sym2.mk_isDiag_iff.not.mpr hab

lemma mem_of_mem_triEdges [DecidableEq V] {t : Finset V} {e : Sym2 V}
    (he : e ∈ triEdges t) {x : V} (hx : x ∈ e) : x ∈ t := by
  rcases mem_triEdges.mp he with ⟨a, ha, b, hb, _, rfl⟩
  rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption

lemma mem_edgeSet_of_mem_triEdges [DecidableEq V] {G : SimpleGraph V} {t : Finset V}
    (ht : G.IsNClique 3 t) {e : Sym2 V} (he : e ∈ triEdges t) : e ∈ G.edgeSet := by
  rcases mem_triEdges.mp he with ⟨a, ha, b, hb, hab, rfl⟩
  exact ht.1 ha hb hab

lemma isNClique_three_iff [DecidableEq V] {G : SimpleGraph V} {t : Finset V} :
    G.IsNClique 3 t ↔
      ∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ t = {a, b, c} ∧ G.Adj a b ∧ G.Adj a c ∧ G.Adj b c := by
  constructor
  · intro ht
    rcases Finset.card_eq_three.mp ht.2 with ⟨a, b, c, hab, hac, hbc, rfl⟩
    refine ⟨a, b, c, hab, hac, hbc, rfl, ?_, ?_, ?_⟩
    · exact ht.1 (by simp) (by simp) hab
    · exact ht.1 (by simp) (by simp) hac
    · exact ht.1 (by simp) (by simp) hbc
  · rintro ⟨a, b, c, hab, hac, hbc, rfl, h1, h2, h3⟩
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact absurd rfl hxy
      · exact h1
      · exact h2
      · exact (G.adj_comm _ _).mp h1
      · exact absurd rfl hxy
      · exact h3
      · exact (G.adj_comm _ _).mp h2
      · exact (G.adj_comm _ _).mp h3
      · exact absurd rfl hxy
    · exact Finset.card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩

lemma triEdges_triple [DecidableEq V] {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    triEdges ({a, b, c} : Finset V) = {s(a, b), s(a, c), s(b, c)} := by
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    rw [pair_mem_triEdges]
    simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
    constructor
    · rintro ⟨hx, hy, hxy⟩
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact absurd rfl hxy
      · left; left; exact ⟨rfl, rfl⟩
      · right; left; left; exact ⟨rfl, rfl⟩
      · left; right; exact ⟨rfl, rfl⟩
      · exact absurd rfl hxy
      · right; right; left; exact ⟨rfl, rfl⟩
      · right; left; right; exact ⟨rfl, rfl⟩
      · right; right; right; exact ⟨rfl, rfl⟩
      · exact absurd rfl hxy
    · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩))
      · exact ⟨Or.inl rfl, Or.inr (Or.inl rfl), hab⟩
      · exact ⟨Or.inr (Or.inl rfl), Or.inl rfl, hab.symm⟩
      · exact ⟨Or.inl rfl, Or.inr (Or.inr rfl), hac⟩
      · exact ⟨Or.inr (Or.inr rfl), Or.inl rfl, hac.symm⟩
      · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), hbc⟩
      · exact ⟨Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), hbc.symm⟩

lemma card_triEdges_of_isNClique [DecidableEq V] {G : SimpleGraph V} {t : Finset V}
    (ht : G.IsNClique 3 t) : (triEdges t).card = 3 := by
  rcases isNClique_three_iff.mp ht with ⟨a, b, c, hab, hac, hbc, rfl, _, _, _⟩
  rw [triEdges_triple hab hac hbc]
  have h1 : s(a, b) ≠ s(a, c) := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨_, hbc'⟩ | ⟨hac', _⟩
    · exact hbc hbc'
    · exact hac hac'
  have h2 : s(a, b) ≠ s(b, c) := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨hab', _⟩ | ⟨hac', _⟩
    · exact hab hab'
    · exact hac hac'
  have h3 : s(a, c) ≠ s(b, c) := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨hab', _⟩ | ⟨_, hbc'⟩
    · exact hab hab'
    · exact hbc hbc'.symm
  exact Finset.card_eq_three.mpr ⟨s(a, b), s(a, c), s(b, c), h1, h2, h3, rfl⟩

lemma disjoint_triEdges_iff [DecidableEq V] (t₁ t₂ : Finset V) :
    Disjoint (triEdges t₁) (triEdges t₂) ↔ (t₁ ∩ t₂).card ≤ 1 := by
  constructor
  · intro hd
    by_contra h
    push Not at h
    rcases Finset.one_lt_card.mp h with ⟨a, ha, b, hb, hab⟩
    rw [Finset.mem_inter] at ha hb
    have h1 : s(a, b) ∈ triEdges t₁ := pair_mem_triEdges.mpr ⟨ha.1, hb.1, hab⟩
    have h2 : s(a, b) ∈ triEdges t₂ := pair_mem_triEdges.mpr ⟨ha.2, hb.2, hab⟩
    exact Finset.disjoint_left.mp hd h1 h2
  · intro hcard
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases mem_triEdges.mp he1 with ⟨a, ha1, b, hb1, hab, rfl⟩
    rcases pair_mem_triEdges.mp he2 with ⟨ha2, hb2, _⟩
    have hlt : 1 < (t₁ ∩ t₂).card :=
      Finset.one_lt_card.mpr ⟨a, Finset.mem_inter.mpr ⟨ha1, ha2⟩, b,
        Finset.mem_inter.mpr ⟨hb1, hb2⟩, hab⟩
    omega

/-- Two distinct triangles that share an edge have a unique shared edge and four distinct vertices. -/
lemma shared_edge_of_not_disjoint [DecidableEq V] {t₁ t₂ : Finset V}
    (hc1 : t₁.card = 3) (hc2 : t₂.card = 3) (hne : t₁ ≠ t₂)
    (hnd : ¬ Disjoint (triEdges t₁) (triEdges t₂)) :
    ∃ u v w x : V, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ x ≠ u ∧ x ≠ v ∧ x ≠ w ∧
      t₁ = {u, v, w} ∧ t₂ = {x, v, w} ∧ triEdges t₁ ∩ triEdges t₂ = {s(v, w)} := by
  have hinter_gt : 1 < (t₁ ∩ t₂).card := by
    by_contra h
    exact hnd ((disjoint_triEdges_iff t₁ t₂).mpr (by omega))
  have hinter_lt : (t₁ ∩ t₂).card < 3 := by
    have hle : (t₁ ∩ t₂).card ≤ 3 := hc1 ▸ Finset.card_le_card Finset.inter_subset_left
    by_contra h
    have heq : (t₁ ∩ t₂).card = 3 := by omega
    have hsub1 : t₁ ∩ t₂ = t₁ := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have hsub2 : t₁ ∩ t₂ = t₂ := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    exact hne (hsub1.symm.trans hsub2)
  have hinter_eq : (t₁ ∩ t₂).card = 2 := by omega
  rcases Finset.card_eq_two.mp hinter_eq with ⟨v, w, hvw, hvw_eq⟩
  have hv_inter : v ∈ t₁ ∩ t₂ := by rw [hvw_eq]; simp
  have hw_inter : w ∈ t₁ ∩ t₂ := by rw [hvw_eq]; simp
  have hv1 : v ∈ t₁ := (Finset.mem_inter.mp hv_inter).1
  have hv2 : v ∈ t₂ := (Finset.mem_inter.mp hv_inter).2
  have hw1 : w ∈ t₁ := (Finset.mem_inter.mp hw_inter).1
  have hw2 : w ∈ t₂ := (Finset.mem_inter.mp hw_inter).2
  have hs1 : (t₁ \ {v, w}).card = 1 := by
    rw [Finset.card_sdiff]
    have hsub : ({v, w} : Finset V) ⊆ t₁ := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    rw [Finset.inter_eq_left.mpr hsub, Finset.card_pair hvw, hc1]
  have hs2 : (t₂ \ {v, w}).card = 1 := by
    rw [Finset.card_sdiff]
    have hsub : ({v, w} : Finset V) ⊆ t₂ := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    rw [Finset.inter_eq_left.mpr hsub, Finset.card_pair hvw, hc2]
  rcases Finset.card_eq_one.mp hs1 with ⟨u, hu_eq⟩
  rcases Finset.card_eq_one.mp hs2 with ⟨x, hx_eq⟩
  have hu_mem : u ∈ t₁ \ {v, w} := hu_eq ▸ Finset.mem_singleton_self u
  have hx_mem : x ∈ t₂ \ {v, w} := hx_eq ▸ Finset.mem_singleton_self x
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hu_mem hx_mem
  push Not at hu_mem hx_mem
  have huv : u ≠ v := hu_mem.2.1
  have huw : u ≠ w := hu_mem.2.2
  have hxv : x ≠ v := hx_mem.2.1
  have hxw : x ≠ w := hx_mem.2.2
  have hxu : x ≠ u := by
    intro h
    subst h
    have hx_inter : x ∈ t₁ ∩ t₂ := Finset.mem_inter.mpr ⟨hu_mem.1, hx_mem.1⟩
    rw [hvw_eq, Finset.mem_insert, Finset.mem_singleton] at hx_inter
    rcases hx_inter with rfl | rfl
    · exact hxv rfl
    · exact hxw rfl
  have ht1 : t₁ = {u, v, w} := by
    ext z
    constructor
    · intro hz
      by_cases hzv : z = v
      · simp [hzv]
      · by_cases hzw : z = w
        · simp [hzw]
        · have : z ∈ t₁ \ {v, w} := by simp [hz, hzv, hzw]
          rw [hu_eq, Finset.mem_singleton] at this
          simp [this]
    · intro hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact hu_mem.1
      · exact hv1
      · exact hw1
  have ht2 : t₂ = {x, v, w} := by
    ext z
    constructor
    · intro hz
      by_cases hzv : z = v
      · simp [hzv]
      · by_cases hzw : z = w
        · simp [hzw]
        · have : z ∈ t₂ \ {v, w} := by simp [hz, hzv, hzw]
          rw [hx_eq, Finset.mem_singleton] at this
          simp [this]
    · intro hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact hx_mem.1
      · exact hv2
      · exact hw2
  refine ⟨u, v, w, x, huv, huw, hvw, hxu, hxv, hxw, ht1, ht2, ?_⟩
  ext e
  rw [Finset.mem_inter, Finset.mem_singleton, ht1, ht2,
    triEdges_triple huv huw hvw, triEdges_triple hxv hxw hvw]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2⟩
    rcases h1 with rfl | rfl | rfl
    · rcases h2 with h | h | h
      · exfalso; rw [Sym2.eq_iff] at h; rcases h with ⟨h', _⟩ | ⟨h', _⟩
        · exact hxu h'.symm
        · exact huv h'
      · exfalso; rw [Sym2.eq_iff] at h; rcases h with ⟨h', _⟩ | ⟨h', _⟩
        · exact hxu h'.symm
        · exact huw h'
      · exfalso; rw [Sym2.eq_iff] at h; rcases h with ⟨h', _⟩ | ⟨h', _⟩
        · exact huv h'
        · exact huw h'
    · rcases h2 with h | h | h
      · exfalso; rw [Sym2.eq_iff] at h; rcases h with ⟨h', _⟩ | ⟨h', _⟩
        · exact hxu h'.symm
        · exact huv h'
      · exfalso; rw [Sym2.eq_iff] at h; rcases h with ⟨h', _⟩ | ⟨h', _⟩
        · exact hxu h'.symm
        · exact huw h'
      · exfalso; rw [Sym2.eq_iff] at h; rcases h with ⟨h', _⟩ | ⟨h', _⟩
        · exact huv h'
        · exact huw h'
    · rfl
  · rintro rfl
    exact ⟨Or.inr (Or.inr rfl), Or.inr (Or.inr rfl)⟩

/-- Opposite-edge elimination lemma: if `t₁ = {u, v, w}` and `t₂ = {x, v, w}` share edge `s(v, w)`
and a triangle `z` avoids `s(v, w)` while hitting both `{s(u, v), s(u, w)}` and `{s(x, v), s(x, w)}`,
then `z` contains the opposite edge `s(u, x)`. -/
lemma opposite_edge_of_hits_both [DecidableEq V] {u v w x : V}
    (hxu : x ≠ u) {z : Finset V}
    (he1 : ∃ e ∈ ({s(u, v), s(u, w)} : Finset (Sym2 V)), e ∈ triEdges z)
    (he2 : ∃ e ∈ ({s(x, v), s(x, w)} : Finset (Sym2 V)), e ∈ triEdges z) :
    s(u, x) ∈ triEdges z := by
  rcases he1 with ⟨e1, he1_mem, he1_z⟩
  rcases he2 with ⟨e2, he2_mem, he2_z⟩
  have hu_z : u ∈ z := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at he1_mem
    rcases he1_mem with rfl | rfl
    · exact mem_of_mem_triEdges he1_z (by simp)
    · exact mem_of_mem_triEdges he1_z (by simp)
  have hx_z : x ∈ z := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at he2_mem
    rcases he2_mem with rfl | rfl
    · exact mem_of_mem_triEdges he2_z (by simp)
    · exact mem_of_mem_triEdges he2_z (by simp)
  exact pair_mem_triEdges.mpr ⟨hu_z, hx_z, hxu.symm⟩

/-- Stronger form: if `z` hits `{s(u,v), s(u,w)}` and `{s(x,v), s(x,w)}`, then `z` is either
`{u, x, v}` or `{u, x, w}` (so `triEdges z` is determined). -/
lemma eq_triple_of_hits_both [DecidableEq V] {u v w x : V}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (hxu : x ≠ u) (hxv : x ≠ v) (hxw : x ≠ w)
    {z : Finset V} (hz3 : z.card = 3)
    (he1 : ∃ e ∈ ({s(u, v), s(u, w)} : Finset (Sym2 V)), e ∈ triEdges z)
    (he2 : ∃ e ∈ ({s(x, v), s(x, w)} : Finset (Sym2 V)), e ∈ triEdges z) :
    z = {u, x, v} ∨ z = {u, x, w} := by
  rcases he1 with ⟨e1, he1_mem, he1_z⟩
  rcases he2 with ⟨e2, he2_mem, he2_z⟩
  have hu_z : u ∈ z := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at he1_mem
    rcases he1_mem with rfl | rfl <;> exact mem_of_mem_triEdges he1_z (by simp)
  have hx_z : x ∈ z := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at he2_mem
    rcases he2_mem with rfl | rfl <;> exact mem_of_mem_triEdges he2_z (by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at he1_mem
  rcases he1_mem with rfl | rfl
  · left
    have hv_z : v ∈ z := mem_of_mem_triEdges he1_z (by simp)
    have hsub : ({u, x, v} : Finset V) ⊆ z := by
      intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl <;> assumption
    have hc : ({u, x, v} : Finset V).card = 3 :=
      Finset.card_eq_three.mpr ⟨u, x, v, hxu.symm, huv, hxv, rfl⟩
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  · right
    have hw_z : w ∈ z := mem_of_mem_triEdges he1_z (by simp)
    have hsub : ({u, x, w} : Finset V) ⊆ z := by
      intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl <;> assumption
    have hc : ({u, x, w} : Finset V).card = 3 :=
      Finset.card_eq_three.mpr ⟨u, x, w, hxu.symm, huw, hxw, rfl⟩
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm

/-- A Finset triangle packing of `G`. -/
def IsFinPacking [DecidableEq V] (G : SimpleGraph V) (T : Finset (Finset V)) : Prop :=
  (∀ t ∈ T, G.IsNClique 3 t) ∧
    (T : Set (Finset V)).Pairwise (fun t₁ t₂ => Disjoint (triEdges t₁) (triEdges t₂))

/-- The union of all triangle edges in a Finset of triangles `T`. -/
def packEdges [DecidableEq V] (T : Finset (Finset V)) : Finset (Sym2 V) :=
  T.biUnion triEdges

lemma mem_packEdges [DecidableEq V] {T : Finset (Finset V)} {e : Sym2 V} :
    e ∈ packEdges T ↔ ∃ t ∈ T, e ∈ triEdges t :=
  Finset.mem_biUnion

lemma packEdges_subset_edgeSet [DecidableEq V] {G : SimpleGraph V} {T : Finset (Finset V)}
    (hT : ∀ t ∈ T, G.IsNClique 3 t) : ∀ e ∈ packEdges T, e ∈ G.edgeSet := by
  intro e he
  rcases mem_packEdges.mp he with ⟨t, ht, het⟩
  exact mem_edgeSet_of_mem_triEdges (hT t ht) het

lemma card_packEdges [DecidableEq V] {G : SimpleGraph V} {T : Finset (Finset V)}
    (hT : IsFinPacking G T) : (packEdges T).card = 3 * T.card := by
  rw [packEdges, Finset.card_biUnion]
  · calc
      ∑ t ∈ T, (triEdges t).card = ∑ t ∈ T, 3 :=
        Finset.sum_congr rfl (fun t ht => card_triEdges_of_isNClique (hT.1 t ht))
      _ = T.card * 3 := by rw [Finset.sum_const, smul_eq_mul]
      _ = 3 * T.card := Nat.mul_comm _ _
  · intro t₁ ht₁ t₂ ht₂ hne
    exact hT.2 ht₁ ht₂ hne

lemma isFinPacking_subset [DecidableEq V] {G : SimpleGraph V} {T S : Finset (Finset V)}
    (hT : IsFinPacking G T) (hST : S ⊆ T) : IsFinPacking G S :=
  ⟨fun t ht => hT.1 t (hST ht), hT.2.mono (Finset.coe_subset.mpr hST)⟩

lemma isFinPacking_insert [DecidableEq V] {G : SimpleGraph V} {T : Finset (Finset V)}
    {t : Finset V} (hT : IsFinPacking G T) (ht : G.IsNClique 3 t)
    (hd : Disjoint (triEdges t) (packEdges T)) : IsFinPacking G (insert t T) := by
  refine ⟨?_, ?_⟩
  · intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact ht
    · exact hT.1 s hs
  · rw [Finset.coe_insert]
    refine hT.2.insert (fun s hs _ => ?_)
    have hsT : s ∈ T := hs
    have h1 : Disjoint (triEdges t) (triEdges s) :=
      hd.mono_right (Finset.subset_biUnion_of_mem triEdges hsT)
    exact ⟨h1, h1.symm⟩

lemma not_mem_of_disjoint_packEdges [DecidableEq V] {G : SimpleGraph V} {T : Finset (Finset V)}
    {t : Finset V} (ht : G.IsNClique 3 t) (hd : Disjoint (triEdges t) (packEdges T)) :
    t ∉ T := by
  intro htT
  have hsub : triEdges t ⊆ packEdges T := Finset.subset_biUnion_of_mem triEdges htT
  have hne : (triEdges t).Nonempty := Finset.card_pos.mp (by rw [card_triEdges_of_isNClique ht]; omega)
  rcases hne with ⟨e, he⟩
  exact Finset.disjoint_left.mp hd he (hsub he)

/-- Bridge: any Finset triangle cover bounds `triangleCoverNumber G`. -/
lemma triangleCoverNumber_le_of_finset [DecidableEq V] {G : SimpleGraph V}
    (C : Finset (Sym2 V)) (hsub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hcov : ∀ t : Finset V, G.IsNClique 3 t → ∃ e ∈ C, e ∈ triEdges t) :
    triangleCoverNumber G ≤ C.card := by
  apply Nat.sInf_le
  refine ⟨(C : Set (Sym2 V)), ⟨fun e he => hsub e he, fun t ht => ?_⟩, Set.ncard_coe_finset C⟩
  rcases hcov t ht with ⟨e, heC, het⟩
  exact ⟨e, heC, fun x hx => mem_of_mem_triEdges het hx⟩

/-- Bridge: any Finset triangle packing is bounded by `trianglePackingNumber G`. -/
lemma card_le_trianglePackingNumber [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {T : Finset (Finset V)} (hT : IsFinPacking G T) :
    T.card ≤ trianglePackingNumber G := by
  have hbdd : BddAbove {n | ∃ S : Set (Finset V), IsTrianglePacking G S ∧ S.ncard = n} := by
    refine ⟨Fintype.card (Finset V), ?_⟩
    rintro n ⟨S, _, rfl⟩
    calc
      S.ncard ≤ (Set.univ : Set (Finset V)).ncard := Set.ncard_le_ncard (Set.subset_univ S)
      _ = Fintype.card (Finset V) := (Set.ncard_univ (Finset V)).trans Nat.card_eq_fintype_card
  refine le_csSup hbdd ⟨(T : Set (Finset V)), ⟨hT.1, ?_⟩, Set.ncard_coe_finset T⟩
  intro t₁ ht₁ t₂ ht₂ hne
  have hd : Disjoint (triEdges t₁) (triEdges t₂) := hT.2 ht₁ ht₂ hne
  have hcard : (t₁ ∩ t₂).card ≤ 1 := (disjoint_triEdges_iff t₁ t₂).mp hd
  simpa only [← Finset.coe_inter, Set.ncard_coe_finset] using hcard

/-- Existence of a Finset triangle packing attaining `trianglePackingNumber G`. -/
lemma exists_max_finPacking [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    ∃ T : Finset (Finset V), IsFinPacking G T ∧ T.card = trianglePackingNumber G := by
  classical
  let packings : Finset (Finset (Finset V)) := Finset.univ.filter (IsFinPacking G)
  have hne : packings.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨by simp, by simp⟩⟩⟩
  rcases Finset.exists_max_image packings Finset.card hne with ⟨T, hT_mem, hT_max⟩
  have hT : IsFinPacking G T := (Finset.mem_filter.mp hT_mem).2
  refine ⟨T, hT, le_antisymm (card_le_trianglePackingNumber hT) ?_⟩
  apply csSup_le
  · exact ⟨0, ∅, ⟨by simp, by simp⟩, Set.ncard_empty _⟩
  · rintro n ⟨S, hS, rfl⟩
    let Sf : Finset (Finset V) := S.toFinite.toFinset
    have hSf_eq : (Sf : Set (Finset V)) = S := Set.Finite.coe_toFinset _
    have hSf_pack : IsFinPacking G Sf := by
      refine ⟨fun t ht => hS.1 t (hSf_eq ▸ ht), fun t₁ ht₁ t₂ ht₂ hne => ?_⟩
      have h1 : ((t₁ : Set V) ∩ (t₂ : Set V)).ncard ≤ 1 :=
        hS.2 t₁ (hSf_eq ▸ ht₁) t₂ (hSf_eq ▸ ht₂) hne
      rw [← Finset.coe_inter, Set.ncard_coe_finset] at h1
      exact (disjoint_triEdges_iff t₁ t₂).mpr h1
    have hSf_mem : Sf ∈ packings := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSf_pack⟩
    have hle : Sf.card ≤ T.card := hT_max Sf hSf_mem
    rwa [← Set.ncard_coe_finset Sf, hSf_eq] at hle

/-! ### Part 2: The finite Max-Cut triangle-cover lemma -/

/-- Every finite loopless edge set `H` has a subset `M ⊆ H` of size `≤ |H|/2` that meets every
triangle whose edges all lie in `H`. -/
lemma exists_maxCut_cover [Fintype V] [DecidableEq V] (H : Finset (Sym2 V))
    (hloopless : ∀ e ∈ H, ¬ e.IsDiag) :
    ∃ M : Finset (Sym2 V), M ⊆ H ∧ 2 * M.card ≤ H.card ∧
      ∀ t : Finset V, t.card = 3 → triEdges t ⊆ H → ∃ e ∈ M, e ∈ triEdges t := by
  classical
  let mono (f : V → Bool) : Finset (Sym2 V) :=
    H.filter (fun e => Sym2.lift ⟨fun a b => decide (f a = f b), fun a b => by
      simp [eq_comm]⟩ e)
  have hmem_mono : ∀ (f : V → Bool) (a b : V),
      s(a, b) ∈ mono f ↔ s(a, b) ∈ H ∧ f a = f b := by
    intro f a b
    simp [mono]
  have hsum : 2 * ∑ f : V → Bool, (mono f).card = H.card * Fintype.card (V → Bool) := by
    have hswap : ∑ f : V → Bool, (mono f).card =
        ∑ e ∈ H, (Finset.univ.filter (fun f : V → Bool => e ∈ mono f)).card := by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun f _ => ?_)
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun e heH => ?_)
      have hiff : e ∈ mono f ↔ Sym2.lift ⟨fun a b => decide (f a = f b), fun a b => by
          simp [eq_comm]⟩ e = true := by
        simp [mono, heH]
      simp [hiff]
    rw [hswap, Finset.mul_sum]
    have heach : ∀ e ∈ H,
        2 * (Finset.univ.filter (fun f : V → Bool => e ∈ mono f)).card = Fintype.card (V → Bool) := by
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp (hloopless s(a, b) he)
        let S := Finset.univ.filter (fun f : V → Bool => s(a, b) ∈ mono f)
        let T := Finset.univ.filter (fun f : V → Bool => s(a, b) ∉ mono f)
        have hdisj : Disjoint S T := by
          rw [Finset.disjoint_left]
          intro f hf1 hf2
          exact (Finset.mem_filter.mp hf2).2 (Finset.mem_filter.mp hf1).2
        have hunion : S ∪ T = Finset.univ := by
          ext f; simp [S, T, em]
        have hcard_eq : S.card = T.card := by
          refine Finset.card_bij (fun f _ => Function.update f a (!f a)) ?_ ?_ ?_
          · intro f hf
            have hfab : f a = f b := ((hmem_mono f a b).mp (Finset.mem_filter.mp hf).2).2
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            rw [hmem_mono]
            rintro ⟨_, heq⟩
            rw [Function.update_self, Function.update_of_ne hab.symm, hfab] at heq
            cases hb : f b <;> simp [hb] at heq
          · intro f₁ _ f₂ _ hupd
            funext v
            by_cases hva : v = a
            · subst hva
              have := congrFun hupd v
              simp only [Function.update_self, Bool.not_inj_iff] at this
              exact this
            · have := congrFun hupd v
              simpa [Function.update_of_ne hva] using this
          · intro g hg
            have hgab : g a ≠ g b := by
              intro heq
              exact (Finset.mem_filter.mp hg).2 ((hmem_mono g a b).mpr ⟨he, heq⟩)
            refine ⟨Function.update g a (!g a), ?_, ?_⟩
            · rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _, (hmem_mono _ a b).mpr ⟨he, ?_⟩⟩
              rw [Function.update_self, Function.update_of_ne hab.symm]
              cases ha : g a <;> cases hb : g b <;> simp_all
            · funext v
              by_cases hva : v = a
              · subst hva; simp
              · simp [Function.update_of_ne hva]
        have htot : S.card + T.card = Fintype.card (V → Bool) := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
        change 2 * S.card = Fintype.card (V → Bool)
        omega
    calc
      ∑ e ∈ H, 2 * (Finset.univ.filter (fun f : V → Bool => e ∈ mono f)).card
          = ∑ _e ∈ H, Fintype.card (V → Bool) := Finset.sum_congr rfl heach
      _ = H.card * Fintype.card (V → Bool) := by rw [Finset.sum_const, smul_eq_mul]
  have hne : (Finset.univ : Finset (V → Bool)).Nonempty := ⟨fun _ => false, Finset.mem_univ _⟩
  rcases Finset.exists_min_image Finset.univ (fun f => (mono f).card) hne with ⟨f₀, _, hf₀_min⟩
  refine ⟨mono f₀, Finset.filter_subset _ H, ?_, ?_⟩
  · have hle_sum : Fintype.card (V → Bool) * (mono f₀).card ≤ ∑ f : V → Bool, (mono f).card := by
      calc
        Fintype.card (V → Bool) * (mono f₀).card
            = ∑ _f : V → Bool, (mono f₀).card := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        _ ≤ ∑ f : V → Bool, (mono f).card :=
          Finset.sum_le_sum (fun f _ => hf₀_min f (Finset.mem_univ f))
    have hpos : 0 < Fintype.card (V → Bool) := Fintype.card_pos_iff.mpr ⟨fun _ => false⟩
    have hmul : 2 * (mono f₀).card * Fintype.card (V → Bool) ≤ H.card * Fintype.card (V → Bool) := by
      calc
        2 * (mono f₀).card * Fintype.card (V → Bool)
            = 2 * (Fintype.card (V → Bool) * (mono f₀).card) := by
          rw [Nat.mul_assoc, Nat.mul_comm (mono f₀).card]
        _ ≤ 2 * ∑ f : V → Bool, (mono f).card := Nat.mul_le_mul_left 2 hle_sum
        _ = H.card * Fintype.card (V → Bool) := hsum
    exact Nat.le_of_mul_le_mul_right hmul hpos
  · intro t ht3 htH
    rcases Finset.card_eq_three.mp ht3 with ⟨a, b, c, hab, hac, hbc, rfl⟩
    have h1 : s(a, b) ∈ H := htH (by rw [triEdges_triple hab hac hbc]; simp)
    have h2 : s(a, c) ∈ H := htH (by rw [triEdges_triple hab hac hbc]; simp)
    have h3 : s(b, c) ∈ H := htH (by rw [triEdges_triple hab hac hbc]; simp)
    cases ha : f₀ a <;> cases hb : f₀ b <;> cases hc : f₀ c
    · exact ⟨s(a, b), (hmem_mono f₀ a b).mpr ⟨h1, by rw [ha, hb]⟩, by rw [triEdges_triple hab hac hbc]; simp⟩
    · exact ⟨s(a, b), (hmem_mono f₀ a b).mpr ⟨h1, by rw [ha, hb]⟩, by rw [triEdges_triple hab hac hbc]; simp⟩
    · exact ⟨s(a, c), (hmem_mono f₀ a c).mpr ⟨h2, by rw [ha, hc]⟩, by rw [triEdges_triple hab hac hbc]; simp⟩
    · exact ⟨s(b, c), (hmem_mono f₀ b c).mpr ⟨h3, by rw [hb, hc]⟩, by rw [triEdges_triple hab hac hbc]; simp⟩
    · exact ⟨s(b, c), (hmem_mono f₀ b c).mpr ⟨h3, by rw [hb, hc]⟩, by rw [triEdges_triple hab hac hbc]; simp⟩
    · exact ⟨s(a, c), (hmem_mono f₀ a c).mpr ⟨h2, by rw [ha, hc]⟩, by rw [triEdges_triple hab hac hbc]; simp⟩
    · exact ⟨s(a, b), (hmem_mono f₀ a b).mpr ⟨h1, by rw [ha, hb]⟩, by rw [triEdges_triple hab hac hbc]; simp⟩
    · exact ⟨s(a, b), (hmem_mono f₀ a b).mpr ⟨h1, by rw [ha, hb]⟩, by rw [triEdges_triple hab hac hbc]; simp⟩

/-- Combined deletion + Max-Cut bound on `2 * triangleCoverNumber G`. -/
lemma two_mul_cover_le_of_del_maxCut [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (D H : Finset (Sym2 V))
    (hD : ∀ e ∈ D, e ∈ G.edgeSet) (hH : ∀ e ∈ H, e ∈ G.edgeSet)
    (hcov : ∀ t : Finset V, G.IsNClique 3 t → (∃ e ∈ D, e ∈ triEdges t) ∨ triEdges t ⊆ H) :
    2 * triangleCoverNumber G ≤ 2 * D.card + H.card := by
  have hloopless : ∀ e ∈ H, ¬ e.IsDiag := by
    intro e he
    have heG := hH e he
    induction e using Sym2.ind with
    | _ a b => exact Sym2.mk_isDiag_iff.not.mpr (G.ne_of_adj heG)
  rcases exists_maxCut_cover H hloopless with ⟨M, hMH, hMcard, hMcov⟩
  have hcov_DM : triangleCoverNumber G ≤ (D ∪ M).card := by
    refine triangleCoverNumber_le_of_finset (D ∪ M) ?_ ?_
    · intro e he
      rcases Finset.mem_union.mp he with he | he
      · exact hD e he
      · exact hH e (hMH he)
    · intro t ht
      rcases hcov t ht with ⟨e, heD, het⟩ | htH
      · exact ⟨e, Finset.mem_union_left M heD, het⟩
      · rcases hMcov t ht.2 htH with ⟨e, heM, het⟩
        exact ⟨e, Finset.mem_union_right D heM, het⟩
  have hcard_DM : (D ∪ M).card ≤ D.card + M.card := Finset.card_union_le D M
  omega

/-! ### Part 3: The Universal Two-Layer Exchange Cover Theorem (`3m - q - q'`) -/

/-- Lexicographically maximal packing cover with two layers of single-edge replacements.
Applied to `G₁ = G \ E(Q)` with `M = P ∪ R` maximizing `(|P|, |M|)` and `Q₂, Q₃` on `P`,
this yields `BC: τ(G) + q₂ + q₃ ≤ 3 q₁ + 3 p + 3 r`. -/
lemma universal_two_layer_cover [DecidableEq V] {G : SimpleGraph V}
    (F : Finset V → Prop) (IsP : Finset V → Prop) [DecidablePred IsP]
    (hF_tri : ∀ t, F t → G.IsNClique 3 t)
    (M : Finset (Finset V)) (hM_pack : IsFinPacking G M) (hM_F : ∀ t ∈ M, F t)
    (hM_lex : ∀ M' : Finset (Finset V), IsFinPacking G M' → (∀ t ∈ M', F t) →
      (M'.filter IsP).card < (M.filter IsP).card ∨
      ((M'.filter IsP).card = (M.filter IsP).card ∧ M'.card ≤ M.card))
    (Q2 : Finset (Finset V)) (hQ2_pack : IsFinPacking G Q2)
    (hQ2_F : ∀ y ∈ Q2, F y) (hQ2_P : ∀ y ∈ Q2, IsP y)
    (tOf : Finset V → Finset V) (eOf : Finset V → Sym2 V)
    (htOf_mem : ∀ y ∈ Q2, tOf y ∈ M ∧ IsP (tOf y))
    (hQ2_inter : ∀ y ∈ Q2, ∀ t ∈ M,
      (t = tOf y ∧ triEdges y ∩ triEdges t = {eOf y}) ∨
      (t ≠ tOf y ∧ Disjoint (triEdges y) (triEdges t)))
    (Q3 : Finset (Finset V)) (hQ3_pack : IsFinPacking G Q3)
    (hQ3_F : ∀ w ∈ Q3, F w) (hQ3_P : ∀ w ∈ Q3, IsP w)
    (yOf : Finset V → Finset V)
    (hyOf_mem : ∀ w ∈ Q3, yOf w ∈ Q2)
    (hQ3_interM : ∀ w ∈ Q3, ∀ t ∈ M,
      (t = tOf (yOf w) ∧ triEdges w ∩ triEdges t = {eOf (yOf w)}) ∨
      (t ≠ tOf (yOf w) ∧ Disjoint (triEdges w) (triEdges t)))
    (hQ3_interQ2 : ∀ w ∈ Q3, ∀ y ∈ Q2,
      (y = yOf w ∧ triEdges w ∩ triEdges y = {eOf (yOf w)}) ∨
      (y ≠ yOf w ∧ Disjoint (triEdges w) (triEdges y))) :
    ∃ C : Finset (Sym2 V), (∀ e ∈ C, e ∈ G.edgeSet) ∧
      C.card + Q2.card + Q3.card ≤ 3 * M.card ∧
      ∀ z : Finset V, F z → ∃ e ∈ C, e ∈ triEdges z := by
  classical
  -- Step 1: `tOf` is injective on `Q2` and `yOf` is injective on `Q3` by lex-maximality.
  have htOf_inj : ∀ y₁ ∈ Q2, ∀ y₂ ∈ Q2, tOf y₁ = tOf y₂ → y₁ = y₂ := by
    intro y₁ hy1 y₂ hy2 heq
    by_contra hne
    let t := tOf y₁
    have htM : t ∈ M := (htOf_mem y₁ hy1).1
    have htP : IsP t := (htOf_mem y₁ hy1).2
    have hdisj1 : Disjoint (triEdges y₁) (packEdges (M.erase t)) := by
      rw [Finset.disjoint_right]
      intro e heM hey1
      rcases mem_packEdges.mp heM with ⟨s, hs, hes⟩
      rcases Finset.mem_erase.mp hs with ⟨hst, hsM⟩
      rcases hQ2_inter y₁ hy1 s hsM with ⟨rfl, _⟩ | ⟨_, hds⟩
      · exact hst rfl
      · exact Finset.disjoint_left.mp hds hey1 hes
    have hdisj2 : Disjoint (triEdges y₂) (packEdges (insert y₁ (M.erase t))) := by
      rw [Finset.disjoint_right]
      intro e heM hey2
      rcases mem_packEdges.mp heM with ⟨s, hs, hes⟩
      rcases Finset.mem_insert.mp hs with rfl | hs
      · exact Finset.disjoint_left.mp (hQ2_pack.2 hy2 hy1 (Ne.symm hne)) hey2 hes
      · rcases Finset.mem_erase.mp hs with ⟨hst, hsM⟩
        rcases hQ2_inter y₂ hy2 s hsM with ⟨h, _⟩ | ⟨_, hds⟩
        · exact hst (h.trans heq.symm)
        · exact Finset.disjoint_left.mp hds hey2 hes
    let M' := insert y₂ (insert y₁ (M.erase t))
    have hM'1 : IsFinPacking G (insert y₁ (M.erase t)) :=
      isFinPacking_insert (isFinPacking_subset hM_pack (Finset.erase_subset t M))
        (hQ2_pack.1 y₁ hy1) hdisj1
    have hM'2 : IsFinPacking G M' :=
      isFinPacking_insert hM'1 (hQ2_pack.1 y₂ hy2) hdisj2
    have hM'_F : ∀ s ∈ M', F s := by
      intro s hs
      rcases Finset.mem_insert.mp hs with h | hs
      · rw [h]; exact hQ2_F y₂ hy2
      · rcases Finset.mem_insert.mp hs with h | hs
        · rw [h]; exact hQ2_F y₁ hy1
        · exact hM_F s (Finset.mem_of_mem_erase hs)
    have hy1_nmem : y₁ ∉ M.erase t :=
      not_mem_of_disjoint_packEdges (hQ2_pack.1 y₁ hy1) hdisj1
    have hy2_nmem : y₂ ∉ insert y₁ (M.erase t) :=
      not_mem_of_disjoint_packEdges (hQ2_pack.1 y₂ hy2) hdisj2
    have hP_gt : (M.filter IsP).card < (M'.filter IsP).card := by
      have h1 : (M.erase t).filter IsP = (M.filter IsP).erase t := by
        ext s; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
      have ht_fil : t ∈ M.filter IsP := Finset.mem_filter.mpr ⟨htM, htP⟩
      have h2 : (M'.filter IsP).card = ((M.erase t).filter IsP).card + 2 := by
        have hfy1 : y₁ ∉ (M.erase t).filter IsP := fun h => hy1_nmem (Finset.mem_filter.mp h).1
        have hfy2 : y₂ ∉ insert y₁ ((M.erase t).filter IsP) := fun h => by
          rcases Finset.mem_insert.mp h with rfl | h
          · exact hy2_nmem (Finset.mem_insert_self _ _)
          · exact hy2_nmem (Finset.mem_insert_of_mem (Finset.mem_filter.mp h).1)
        have hf_eq : M'.filter IsP = insert y₂ (insert y₁ ((M.erase t).filter IsP)) := by
          ext s
          simp only [M', Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | rfl | hs, hP⟩
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr ⟨hs, hP⟩)
          · rintro (h | h | ⟨hs, hP⟩)
            · rw [h]; exact ⟨Or.inl rfl, hQ2_P y₂ hy2⟩
            · rw [h]; exact ⟨Or.inr (Or.inl rfl), hQ2_P y₁ hy1⟩
            · exact ⟨Or.inr (Or.inr hs), hP⟩
        rw [hf_eq, Finset.card_insert_of_notMem hfy2, Finset.card_insert_of_notMem hfy1]
      rw [h2, h1, Finset.card_erase_of_mem ht_fil]
      have hpos : 1 ≤ (M.filter IsP).card := Finset.card_pos.mpr ⟨t, ht_fil⟩
      omega
    rcases hM_lex M' hM'2 hM'_F with hlt | ⟨heqP, _⟩ <;> omega
  have hyOf_inj : ∀ w₁ ∈ Q3, ∀ w₂ ∈ Q3, yOf w₁ = yOf w₂ → w₁ = w₂ := by
    intro w₁ hw1 w₂ hw2 heq
    by_contra hne
    let y := yOf w₁
    let t := tOf y
    have hyQ2 : y ∈ Q2 := hyOf_mem w₁ hw1
    have htM : t ∈ M := (htOf_mem y hyQ2).1
    have htP : IsP t := (htOf_mem y hyQ2).2
    have hdisj1 : Disjoint (triEdges w₁) (packEdges (M.erase t)) := by
      rw [Finset.disjoint_right]
      intro e heM hew1
      rcases mem_packEdges.mp heM with ⟨s, hs, hes⟩
      rcases Finset.mem_erase.mp hs with ⟨hst, hsM⟩
      rcases hQ3_interM w₁ hw1 s hsM with ⟨rfl, _⟩ | ⟨_, hds⟩
      · exact hst rfl
      · exact Finset.disjoint_left.mp hds hew1 hes
    have hdisj2 : Disjoint (triEdges w₂) (packEdges (insert w₁ (M.erase t))) := by
      rw [Finset.disjoint_right]
      intro e heM hew2
      rcases mem_packEdges.mp heM with ⟨s, hs, hes⟩
      rcases Finset.mem_insert.mp hs with rfl | hs
      · exact Finset.disjoint_left.mp (hQ3_pack.2 hw2 hw1 (Ne.symm hne)) hew2 hes
      · rcases Finset.mem_erase.mp hs with ⟨hst, hsM⟩
        rcases hQ3_interM w₂ hw2 s hsM with ⟨h, _⟩ | ⟨_, hds⟩
        · exact hst (by simpa [t, y, heq] using h)
        · exact Finset.disjoint_left.mp hds hew2 hes
    let M' := insert w₂ (insert w₁ (M.erase t))
    have hM'1 : IsFinPacking G (insert w₁ (M.erase t)) :=
      isFinPacking_insert (isFinPacking_subset hM_pack (Finset.erase_subset t M))
        (hQ3_pack.1 w₁ hw1) hdisj1
    have hM'2 : IsFinPacking G M' :=
      isFinPacking_insert hM'1 (hQ3_pack.1 w₂ hw2) hdisj2
    have hM'_F : ∀ s ∈ M', F s := by
      intro s hs
      rcases Finset.mem_insert.mp hs with h | hs
      · rw [h]; exact hQ3_F w₂ hw2
      · rcases Finset.mem_insert.mp hs with h | hs
        · rw [h]; exact hQ3_F w₁ hw1
        · exact hM_F s (Finset.mem_of_mem_erase hs)
    have hw1_nmem : w₁ ∉ M.erase t :=
      not_mem_of_disjoint_packEdges (hQ3_pack.1 w₁ hw1) hdisj1
    have hw2_nmem : w₂ ∉ insert w₁ (M.erase t) :=
      not_mem_of_disjoint_packEdges (hQ3_pack.1 w₂ hw2) hdisj2
    have hP_gt : (M.filter IsP).card < (M'.filter IsP).card := by
      have h1 : (M.erase t).filter IsP = (M.filter IsP).erase t := by
        ext s; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
      have ht_fil : t ∈ M.filter IsP := Finset.mem_filter.mpr ⟨htM, htP⟩
      have h2 : (M'.filter IsP).card = ((M.erase t).filter IsP).card + 2 := by
        have hfw1 : w₁ ∉ (M.erase t).filter IsP := fun h => hw1_nmem (Finset.mem_filter.mp h).1
        have hfw2 : w₂ ∉ insert w₁ ((M.erase t).filter IsP) := fun h => by
          rcases Finset.mem_insert.mp h with rfl | h
          · exact hw2_nmem (Finset.mem_insert_self _ _)
          · exact hw2_nmem (Finset.mem_insert_of_mem (Finset.mem_filter.mp h).1)
        have hf_eq : M'.filter IsP = insert w₂ (insert w₁ ((M.erase t).filter IsP)) := by
          ext s
          simp only [M', Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | rfl | hs, hP⟩
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr ⟨hs, hP⟩)
          · rintro (h | h | ⟨hs, hP⟩)
            · rw [h]; exact ⟨Or.inl rfl, hQ3_P w₂ hw2⟩
            · rw [h]; exact ⟨Or.inr (Or.inl rfl), hQ3_P w₁ hw1⟩
            · exact ⟨Or.inr (Or.inr hs), hP⟩
        rw [hf_eq, Finset.card_insert_of_notMem hfw2, Finset.card_insert_of_notMem hfw1]
      rw [h2, h1, Finset.card_erase_of_mem ht_fil]
      have hpos : 1 ≤ (M.filter IsP).card := Finset.card_pos.mpr ⟨t, ht_fil⟩
      omega
    rcases hM_lex M' hM'2 hM'_F with hlt | ⟨heqP, _⟩ <;> omega
  -- Step 2: `y ≠ tOf y` for `y ∈ Q2`, and `w ≠ tOf (yOf w)`, `w ≠ yOf w` for `w ∈ Q3`.
  have hy_ne_t : ∀ y ∈ Q2, y ≠ tOf y := by
    intro y hy heq
    rcases hQ2_inter y hy (tOf y) (htOf_mem y hy).1 with ⟨_, hinter⟩ | ⟨hne, _⟩
    · rw [← heq, Finset.inter_self] at hinter
      have hc := card_triEdges_of_isNClique (hQ2_pack.1 y hy)
      rw [hinter, Finset.card_singleton] at hc
      omega
    · exact hne rfl
  have hw_ne_t : ∀ w ∈ Q3, w ≠ tOf (yOf w) := by
    intro w hw heq
    rcases hQ3_interM w hw (tOf (yOf w)) (htOf_mem (yOf w) (hyOf_mem w hw)).1 with ⟨_, hinter⟩ | ⟨hne, _⟩
    · rw [← heq, Finset.inter_self] at hinter
      have hc := card_triEdges_of_isNClique (hQ3_pack.1 w hw)
      rw [hinter, Finset.card_singleton] at hc
      omega
    · exact hne rfl
  have hw_ne_y : ∀ w ∈ Q3, w ≠ yOf w := by
    intro w hw heq
    rcases hQ3_interQ2 w hw (yOf w) (hyOf_mem w hw) with ⟨_, hinter⟩ | ⟨hne, _⟩
    · rw [← heq, Finset.inter_self] at hinter
      have hc := card_triEdges_of_isNClique (hQ3_pack.1 w hw)
      rw [hinter, Finset.card_singleton] at hc
      omega
    · exact hne rfl
  -- Step 3: For each `y ∈ Q2`, extract the opposite edge `fOf y = s(u, x)` of `tOf y ∪ y`.
  have hex_quad : ∀ y ∈ Q2, ∃ u v w x : V,
      u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ x ≠ u ∧ x ≠ v ∧ x ≠ w ∧
      tOf y = {u, v, w} ∧ y = {x, v, w} ∧ eOf y = s(v, w) := by
    intro y hy
    have hnd : ¬ Disjoint (triEdges (tOf y)) (triEdges y) := by
      rcases hQ2_inter y hy (tOf y) (htOf_mem y hy).1 with ⟨_, hinter⟩ | ⟨hne, _⟩
      · intro hd
        have : triEdges y ∩ triEdges (tOf y) = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hd.symm
        rw [hinter] at this
        exact Finset.singleton_ne_empty _ this
      · exact absurd rfl hne
    rcases shared_edge_of_not_disjoint (hM_pack.1 (tOf y) (htOf_mem y hy).1).2
        (hQ2_pack.1 y hy).2 (Ne.symm (hy_ne_t y hy)) hnd with
      ⟨u, v, w, x, huv, huw, hvw, hxu, hxv, hxw, ht_eq, hy_eq, hinter_eq⟩
    have he_eq : eOf y = s(v, w) := by
      rcases hQ2_inter y hy (tOf y) (htOf_mem y hy).1 with ⟨_, h2⟩ | ⟨hne, _⟩
      · rw [Finset.inter_comm] at h2
        rw [hinter_eq] at h2
        exact (Finset.singleton_injective h2).symm
      · exact absurd rfl hne
    exact ⟨u, v, w, x, huv, huw, hvw, hxu, hxv, hxw, ht_eq, hy_eq, he_eq⟩
  let MQ : Finset (Finset V) := Q2.image tOf
  let Q2' : Finset (Finset V) := Q3.image yOf
  have hMQ_sub : MQ ⊆ M := by
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨y, hy, rfl⟩
    exact (htOf_mem y hy).1
  have hMQ_card : MQ.card = Q2.card := Finset.card_image_of_injOn (fun y₁ hy1 y₂ hy2 h => htOf_inj y₁ hy1 y₂ hy2 h)
  have hQ2'_sub : Q2' ⊆ Q2 := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨w, hw, rfl⟩
    exact hyOf_mem w hw
  have hQ2'_card : Q2'.card = Q3.card := Finset.card_image_of_injOn (fun w₁ hw1 w₂ hw2 h => hyOf_inj w₁ hw1 w₂ hw2 h)
  -- Opposite edge function on `Q2` (choice-free via symmetric difference `(tOf y \ y) ∪ (y \ tOf y)`):
  let fOf (y : Finset V) : Finset (Sym2 V) :=
    (triEdges ((tOf y \ y) ∪ (y \ tOf y))).filter (fun e => e ∈ G.edgeSet)
  have hfOf_sub : ∀ y, ∀ e ∈ fOf y, e ∈ G.edgeSet := fun _ _ he => (Finset.mem_filter.mp he).2
  have hfOf_eq_pair : ∀ y ∈ Q2, ∀ u v w x : V,
      u ≠ v → u ≠ w → v ≠ w → x ≠ u → x ≠ v → x ≠ w →
      tOf y = {u, v, w} → y = {x, v, w} →
      triEdges ((tOf y \ y) ∪ (y \ tOf y)) = {s(u, x)} := by
    intro y _ u v w x huv huw _ hxu hxv hxw ht_eq hy_eq
    have hsd : (tOf y \ y) ∪ (y \ tOf y) = ({u, x} : Finset V) := by
      rw [ht_eq, hy_eq]
      ext a
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (⟨rfl | rfl | rfl, hna⟩ | ⟨rfl | rfl | rfl, hna⟩)
        · left; rfl
        · exfalso; exact hna (Or.inr (Or.inl rfl))
        · exfalso; exact hna (Or.inr (Or.inr rfl))
        · right; rfl
        · exfalso; exact hna (Or.inr (Or.inl rfl))
        · exfalso; exact hna (Or.inr (Or.inr rfl))
      · rintro (rfl | rfl)
        · left; refine ⟨Or.inl rfl, ?_⟩
          rintro (h | h | h)
          · exact hxu h.symm
          · exact huv h
          · exact huw h
        · right; refine ⟨Or.inl rfl, ?_⟩
          rintro (h | h | h)
          · exact hxu h
          · exact hxv h
          · exact hxw h
    rw [hsd]
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      rw [pair_mem_triEdges, Finset.mem_singleton, Sym2.eq_iff]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, rfl | rfl, hab⟩
        · exact absurd rfl hab
        · left; exact ⟨rfl, rfl⟩
        · right; exact ⟨rfl, rfl⟩
        · exact absurd rfl hab
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨Or.inl rfl, Or.inr rfl, hxu.symm⟩
        · exact ⟨Or.inr rfl, Or.inl rfl, hxu⟩
  have hfOf_card : ∀ y ∈ Q2, (fOf y).card ≤ 1 := by
    intro y hy
    rcases hex_quad y hy with ⟨u, v, w, x, huv, huw, hvw, hxu, hxv, hxw, ht_eq, hy_eq, _⟩
    calc
      (fOf y).card ≤ (triEdges ((tOf y \ y) ∪ (y \ tOf y))).card := Finset.card_filter_le _ _
      _ = ({s(u, x)} : Finset (Sym2 V)).card := by
        rw [hfOf_eq_pair y hy u v w x huv huw hvw hxu hxv hxw ht_eq hy_eq]
      _ = 1 := Finset.card_singleton _
  have hfOf_mem : ∀ y ∈ Q2, ∀ u v w x : V,
      u ≠ v → u ≠ w → v ≠ w → x ≠ u → x ≠ v → x ≠ w →
      tOf y = {u, v, w} → y = {x, v, w} →
      s(u, x) ∈ G.edgeSet → s(u, x) ∈ fOf y := by
    intro y hy u v w x huv huw hvw hxu hxv hxw ht_eq hy_eq huxG
    refine Finset.mem_filter.mpr ⟨?_, huxG⟩
    rw [hfOf_eq_pair y hy u v w x huv huw hvw hxu hxv hxw ht_eq hy_eq]
    exact Finset.mem_singleton_self _
  -- Define cover C:
  let C : Finset (Sym2 V) :=
    packEdges (M \ MQ) ∪ Q2.image eOf ∪ (Q2 \ Q2').biUnion fOf
  refine ⟨C, ?_, ?_, ?_⟩
  · -- C ⊆ G.edgeSet
    intro e he
    rcases Finset.mem_union.mp he with he | he
    · rcases Finset.mem_union.mp he with he | he
      · exact packEdges_subset_edgeSet (fun t ht => hM_pack.1 t (Finset.sdiff_subset ht)) e he
      · rcases Finset.mem_image.mp he with ⟨y, hy, rfl⟩
        rcases hQ2_inter y hy (tOf y) (htOf_mem y hy).1 with ⟨_, hinter⟩ | ⟨hne, _⟩
        · have he_in : eOf y ∈ triEdges y :=
            (Finset.mem_inter.mp (hinter.symm ▸ Finset.mem_singleton_self _)).1
          exact mem_edgeSet_of_mem_triEdges (hQ2_pack.1 y hy) he_in
        · exact absurd rfl hne
    · rcases Finset.mem_biUnion.mp he with ⟨y, _, hey⟩
      exact hfOf_sub y e hey
  · -- Cardinality bound: C.card + Q2.card + Q3.card ≤ 3 * M.card
    have h1 : C.card ≤ (packEdges (M \ MQ)).card + (Q2.image eOf).card + ((Q2 \ Q2').biUnion fOf).card := by
      calc
        C.card ≤ (packEdges (M \ MQ) ∪ Q2.image eOf).card + ((Q2 \ Q2').biUnion fOf).card :=
          Finset.card_union_le _ _
        _ ≤ (packEdges (M \ MQ)).card + (Q2.image eOf).card + ((Q2 \ Q2').biUnion fOf).card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
    have h2 : (packEdges (M \ MQ)).card = 3 * (M \ MQ).card :=
      card_packEdges (isFinPacking_subset hM_pack Finset.sdiff_subset)
    have h3 : (M \ MQ).card = M.card - Q2.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hMQ_sub, hMQ_card]
    have h4 : (Q2.image eOf).card ≤ Q2.card := Finset.card_image_le
    have h5 : ((Q2 \ Q2').biUnion fOf).card ≤ (Q2 \ Q2').card := by
      calc
        ((Q2 \ Q2').biUnion fOf).card ≤ ∑ y ∈ Q2 \ Q2', (fOf y).card := Finset.card_biUnion_le
        _ ≤ ∑ _y ∈ Q2 \ Q2', 1 := Finset.sum_le_sum (fun y hy => hfOf_card y (Finset.sdiff_subset hy))
        _ = (Q2 \ Q2').card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
    have h6 : (Q2 \ Q2').card = Q2.card - Q3.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hQ2'_sub, hQ2'_card]
    have hQ2_le_M : Q2.card ≤ M.card := hMQ_card ▸ Finset.card_le_card hMQ_sub
    have hQ3_le_Q2 : Q3.card ≤ Q2.card := hQ2'_card ▸ Finset.card_le_card hQ2'_sub
    omega
  · -- Coverage: every F-triangle z hits C!
    intro z hzF
    by_contra hmiss
    push Not at hmiss
    have hz_tri : G.IsNClique 3 z := hF_tri z hzF
    -- Build the alternative packing M' = (M \ MQ) ∪ Q2
    have hdisj_MQ_Q2 : Disjoint (packEdges (M \ MQ)) (packEdges Q2) := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      rcases mem_packEdges.mp he1 with ⟨t, ht, het⟩
      rcases mem_packEdges.mp he2 with ⟨y, hy, hey⟩
      rcases Finset.mem_sdiff.mp ht with ⟨htM, ht_nMQ⟩
      rcases hQ2_inter y hy t htM with ⟨rfl, _⟩ | ⟨_, hd⟩
      · exact ht_nMQ (Finset.mem_image_of_mem tOf hy)
      · exact Finset.disjoint_left.mp hd hey het
    let M' : Finset (Finset V) := (M \ MQ) ∪ Q2
    have hdisj_sets : Disjoint (M \ MQ) Q2 := by
      rw [Finset.disjoint_left]
      intro s hs1 hs2
      have hne : (triEdges s).Nonempty :=
        Finset.card_pos.mp (by rw [card_triEdges_of_isNClique (hQ2_pack.1 s hs2)]; omega)
      rcases hne with ⟨e, he⟩
      exact Finset.disjoint_left.mp hdisj_MQ_Q2
        (mem_packEdges.mpr ⟨s, hs1, he⟩) (mem_packEdges.mpr ⟨s, hs2, he⟩)
    have hM'_pack : IsFinPacking G M' := by
      refine ⟨?_, ?_⟩
      · intro s hs
        rcases Finset.mem_union.mp hs with hs | hs
        · exact hM_pack.1 s (Finset.sdiff_subset hs)
        · exact hQ2_pack.1 s hs
      · intro s₁ hs1 s₂ hs2 hne
        have hs1' : s₁ ∈ M \ MQ ∨ s₁ ∈ Q2 := Finset.mem_union.mp hs1
        have hs2' : s₂ ∈ M \ MQ ∨ s₂ ∈ Q2 := Finset.mem_union.mp hs2
        rcases hs1' with h1 | h1 <;> rcases hs2' with h2 | h2
        · exact hM_pack.2 (Finset.sdiff_subset h1) (Finset.sdiff_subset h2) hne
        · exact hdisj_MQ_Q2.mono (Finset.subset_biUnion_of_mem triEdges h1)
            (Finset.subset_biUnion_of_mem triEdges h2)
        · exact (hdisj_MQ_Q2.mono (Finset.subset_biUnion_of_mem triEdges h2)
            (Finset.subset_biUnion_of_mem triEdges h1)).symm
        · exact hQ2_pack.2 h1 h2 hne
    have hM'_F : ∀ s ∈ M', F s := by
      intro s hs
      rcases Finset.mem_union.mp hs with hs | hs
      · exact hM_F s (Finset.sdiff_subset hs)
      · exact hQ2_F s hs
    -- M' has the exact same (|filter IsP|, card) as M!
    have hM'_card : M'.card = M.card := by
      rw [Finset.card_union_of_disjoint hdisj_sets, Finset.card_sdiff,
        Finset.inter_eq_left.mpr hMQ_sub, hMQ_card]
      have : Q2.card ≤ M.card := hMQ_card ▸ Finset.card_le_card hMQ_sub
      omega
    have hM'_Pcard : (M'.filter IsP).card = (M.filter IsP).card := by
      have hMQ_P : MQ ⊆ M.filter IsP := by
        intro t ht
        rcases Finset.mem_image.mp ht with ⟨y, hy, rfl⟩
        exact Finset.mem_filter.mpr (htOf_mem y hy)
      have h1 : M'.filter IsP = ((M.filter IsP) \ MQ) ∪ Q2 := by
        ext s
        simp only [M', Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro ⟨hs | hs, hP⟩
          · left; exact ⟨⟨hs.1, hP⟩, hs.2⟩
          · right; exact hs
        · rintro (⟨⟨hsM, hP⟩, hs_nMQ⟩ | hsQ2)
          · exact ⟨Or.inl ⟨hsM, hs_nMQ⟩, hP⟩
          · exact ⟨Or.inr hsQ2, hQ2_P s hsQ2⟩
      have hdP : Disjoint ((M.filter IsP) \ MQ) Q2 :=
        hdisj_sets.mono_left (fun s hs => Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp hs).1).1, (Finset.mem_sdiff.mp hs).2⟩)
      rw [h1, Finset.card_union_of_disjoint hdP, Finset.card_sdiff,
        Finset.inter_eq_left.mpr hMQ_P, hMQ_card]
      have : Q2.card ≤ (M.filter IsP).card := hMQ_card ▸ Finset.card_le_card hMQ_P
      omega
    -- Helper: adding any triangle `z` to ANY packing `N` with same `(|P|, card)` as `M` contradicts `hM_lex`!
    have hno_add : ∀ N : Finset (Finset V), IsFinPacking G N → (∀ s ∈ N, F s) →
        (N.filter IsP).card = (M.filter IsP).card → N.card = M.card →
        ¬ Disjoint (triEdges z) (packEdges N) := by
      intro N hN_pack hN_F hNP hNcard hdz
      have hz_nmem : z ∉ N := not_mem_of_disjoint_packEdges hz_tri hdz
      have hN1_pack : IsFinPacking G (insert z N) := isFinPacking_insert hN_pack hz_tri hdz
      have hN1_F : ∀ s ∈ insert z N, F s := by
        intro s hs
        rcases Finset.mem_insert.mp hs with rfl | hs
        · exact hzF
        · exact hN_F s hs
      have hN1_card : (insert z N).card = M.card + 1 := by
        rw [Finset.card_insert_of_notMem hz_nmem, hNcard]
      have hN1_Pge : (M.filter IsP).card ≤ ((insert z N).filter IsP).card := by
        rw [← hNP]
        exact Finset.card_le_card (Finset.filter_subset_filter IsP (Finset.subset_insert z N))
      rcases hM_lex (insert z N) hN1_pack hN1_F with hlt | ⟨_, hle⟩ <;> omega
    -- `z` avoids `packEdges (M \ MQ)` and `Q2.image eOf`
    have hz_nC : ∀ e ∈ triEdges z, e ∉ C := fun e he heC => hmiss e heC he
    -- Define A_y = triEdges (tOf y) \ {eOf y}, B_y = triEdges y \ {eOf y}
    let Aset : Finset (Sym2 V) := Q2.biUnion (fun y => (triEdges (tOf y)).erase (eOf y))
    let Bset : Finset (Sym2 V) := Q2.biUnion (fun y => (triEdges y).erase (eOf y))
    have hAB_disj : Disjoint Aset Bset := by
      rw [Finset.disjoint_left]
      intro e heA heB
      rcases Finset.mem_biUnion.mp heA with ⟨y₁, hy1, he1⟩
      rcases Finset.mem_biUnion.mp heB with ⟨y₂, hy2, he2⟩
      rcases Finset.mem_erase.mp he1 with ⟨hne1, het1⟩
      rcases Finset.mem_erase.mp he2 with ⟨_, hey2⟩
      rcases hQ2_inter y₂ hy2 (tOf y₁) (htOf_mem y₁ hy1).1 with ⟨heq, hinter⟩ | ⟨_, hd⟩
      · have hy_eq : y₂ = y₁ := htOf_inj y₂ hy2 y₁ hy1 heq.symm
        subst hy_eq
        have : e ∈ ({eOf y₂} : Finset (Sym2 V)) := hinter ▸ Finset.mem_inter.mpr ⟨hey2, het1⟩
        exact hne1 (Finset.mem_singleton.mp this)
      · exact Finset.disjoint_left.mp hd hey2 het1
    -- `z` must hit `Aset` (using `M`) and `Bset` (using `M'`)!
    have hz_hitA : (triEdges z ∩ Aset).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty] at hempty
      apply hno_add M hM_pack hM_F rfl rfl
      rw [Finset.disjoint_left]
      intro e hez heM
      rcases mem_packEdges.mp heM with ⟨t, htM, het⟩
      by_cases htMQ : t ∈ MQ
      · rcases Finset.mem_image.mp htMQ with ⟨y, hy, rfl⟩
        by_cases he_e : e = eOf y
        · subst he_e
          exact hz_nC _ hez (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem eOf hy)))
        · exact Finset.disjoint_left.mp hempty hez
            (Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_erase.mpr ⟨he_e, het⟩⟩)
      · exact hz_nC e hez (Finset.mem_union_left _ (Finset.mem_union_left _
          (mem_packEdges.mpr ⟨t, Finset.mem_sdiff.mpr ⟨htM, htMQ⟩, het⟩)))
    have hz_hitB : (triEdges z ∩ Bset).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty] at hempty
      apply hno_add M' hM'_pack hM'_F hM'_Pcard hM'_card
      rw [Finset.disjoint_left]
      intro e hez heM'
      rcases mem_packEdges.mp heM' with ⟨s, hsM', hes⟩
      rcases Finset.mem_union.mp hsM' with hs1 | hs2
      · exact hz_nC e hez (Finset.mem_union_left _ (Finset.mem_union_left _
          (mem_packEdges.mpr ⟨s, hs1, hes⟩)))
      · by_cases he_e : e = eOf s
        · subst he_e
          exact hz_nC _ hez (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem eOf hs2)))
        · exact Finset.disjoint_left.mp hempty hez
            (Finset.mem_biUnion.mpr ⟨s, hs2, Finset.mem_erase.mpr ⟨he_e, hes⟩⟩)
    -- Case split: does there exist y ∈ Q2 where z hits BOTH A_y and B_y?
    by_cases hsame : ∃ y ∈ Q2,
        (∃ e1 ∈ (triEdges (tOf y)).erase (eOf y), e1 ∈ triEdges z) ∧
        (∃ e2 ∈ (triEdges y).erase (eOf y), e2 ∈ triEdges z)
    · -- Same index `y ∈ Q2`: `z` contains the opposite edge `s(u, x)`!
      rcases hsame with ⟨y, hyQ2, ⟨e1, he1A, he1z⟩, ⟨e2, he2B, he2z⟩⟩
      rcases hex_quad y hyQ2 with ⟨u, v, w, x, huv, huw, hvw, hxu, hxv, hxw, ht_eq, hy_eq, he_eq⟩
      have hA_eq : (triEdges (tOf y)).erase (eOf y) = {s(u, v), s(u, w)} := by
        rw [he_eq, ht_eq, triEdges_triple huv huw hvw]
        ext e; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hne, rfl | rfl | rfl⟩
          · left; rfl
          · right; rfl
          · exact absurd rfl hne
        · rintro (rfl | rfl)
          · refine ⟨?_, Or.inl rfl⟩
            intro h; rw [Sym2.eq_iff] at h
            rcases h with ⟨h', _⟩ | ⟨h', _⟩ <;> [exact huv h'; exact huw h']
          · refine ⟨?_, Or.inr (Or.inl rfl)⟩
            intro h; rw [Sym2.eq_iff] at h
            rcases h with ⟨h', _⟩ | ⟨h', _⟩ <;> [exact huv h'; exact huw h']
      have hB_eq : (triEdges y).erase (eOf y) = {s(x, v), s(x, w)} := by
        rw [he_eq, hy_eq, triEdges_triple hxv hxw hvw]
        ext e; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hne, rfl | rfl | rfl⟩
          · left; rfl
          · right; rfl
          · exact absurd rfl hne
        · rintro (rfl | rfl)
          · refine ⟨?_, Or.inl rfl⟩
            intro h; rw [Sym2.eq_iff] at h
            rcases h with ⟨h', _⟩ | ⟨h', _⟩ <;> [exact hxv h'; exact hxw h']
          · refine ⟨?_, Or.inr (Or.inl rfl)⟩
            intro h; rw [Sym2.eq_iff] at h
            rcases h with ⟨h', _⟩ | ⟨h', _⟩ <;> [exact hxv h'; exact hxw h']
      have hux_z : s(u, x) ∈ triEdges z :=
        opposite_edge_of_hits_both hxu
          ⟨e1, hA_eq ▸ he1A, he1z⟩ ⟨e2, hB_eq ▸ he2B, he2z⟩
      have hz_eq : z = {u, x, v} ∨ z = {u, x, w} :=
        eq_triple_of_hits_both huv huw hvw hxu hxv hxw hz_tri.2
          ⟨e1, hA_eq ▸ he1A, he1z⟩ ⟨e2, hB_eq ▸ he2B, he2z⟩
      have hux_G : s(u, x) ∈ G.edgeSet := mem_edgeSet_of_mem_triEdges hz_tri hux_z
      -- Therefore `y` MUST be in `Q2'` (else `s(u, x) ∈ fOf y ⊆ C`, contradiction!)
      have hy_Q2' : y ∈ Q2' := by
        by_contra hy_nQ2'
        have hf_in : s(u, x) ∈ fOf y :=
          hfOf_mem y hyQ2 u v w x huv huw hvw hxu hxv hxw ht_eq hy_eq hux_G
        exact hz_nC _ hux_z (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨y, Finset.mem_sdiff.mpr ⟨hyQ2, hy_nQ2'⟩, hf_in⟩))
      rcases Finset.mem_image.mp hy_Q2' with ⟨w₃, hw3Q3, hy_eq_w3⟩
      -- Every edge of `z` is either in `A_y`, in `B_y`, or `s(u, x)`.
      have hz_edges_sub : ∀ e ∈ triEdges z,
          e ∈ (triEdges (tOf y)).erase (eOf y) ∨ e ∈ (triEdges y).erase (eOf y) ∨ e = s(u, x) := by
        intro e he
        rcases hz_eq with rfl | rfl
        · rw [triEdges_triple hxu.symm huv hxv] at he
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl
          · right; right; rfl
          · left; rw [hA_eq]; simp
          · right; left; rw [hB_eq]; simp
        · rw [triEdges_triple hxu.symm huw hxw] at he
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl
          · right; right; rfl
          · left; rw [hA_eq]; simp
          · right; left; rw [hB_eq]; simp
      -- Check `w₃` is disjoint from `z`!
      have hdisj_w3_z : Disjoint (triEdges z) (triEdges w₃) := by
        rw [Finset.disjoint_left]
        intro e hez hew3
        rcases hz_edges_sub e hez with heA | heB | rfl
        · rcases hQ3_interM w₃ hw3Q3 (tOf y) (htOf_mem y hyQ2).1 with ⟨_, hinter⟩ | ⟨hne, _⟩
          · rw [hy_eq_w3] at hinter
            have : e ∈ ({eOf y} : Finset (Sym2 V)) :=
              hinter ▸ Finset.mem_inter.mpr ⟨hew3, Finset.mem_of_mem_erase heA⟩
            exact (Finset.mem_erase.mp heA).1 (Finset.mem_singleton.mp this)
          · exact hne (by rw [hy_eq_w3])
        · rcases hQ3_interQ2 w₃ hw3Q3 y hyQ2 with ⟨_, hinter⟩ | ⟨hne, _⟩
          · rw [hy_eq_w3] at hinter
            have : e ∈ ({eOf y} : Finset (Sym2 V)) :=
              hinter ▸ Finset.mem_inter.mpr ⟨hew3, Finset.mem_of_mem_erase heB⟩
            exact (Finset.mem_erase.mp heB).1 (Finset.mem_singleton.mp this)
          · exact hne hy_eq_w3.symm
        · -- `s(u, x) ∈ triEdges w₃` is impossible since `w₃` shares `s(v, w)` with `tOf y` and `y`
          -- and `w₃` has 3 vertices `{z₃, v, w}` where `u, x ∉ {v, w}`, so `s(u, x)` cannot lie in `triEdges w₃`!
          have hv_w3 : v ∈ w₃ := by
            rcases hQ3_interQ2 w₃ hw3Q3 y hyQ2 with ⟨_, hinter⟩ | ⟨hne, _⟩
            · rw [hy_eq_w3] at hinter
              have he_w3 : s(v, w) ∈ triEdges w₃ :=
                he_eq ▸ (Finset.mem_inter.mp (hinter.symm ▸ Finset.mem_singleton_self _)).1
              exact mem_of_mem_triEdges he_w3 (by simp)
            · exact absurd hy_eq_w3.symm hne
          have hw_w3 : w ∈ w₃ := by
            rcases hQ3_interQ2 w₃ hw3Q3 y hyQ2 with ⟨_, hinter⟩ | ⟨hne, _⟩
            · rw [hy_eq_w3] at hinter
              have he_w3 : s(v, w) ∈ triEdges w₃ :=
                he_eq ▸ (Finset.mem_inter.mp (hinter.symm ▸ Finset.mem_singleton_self _)).1
              exact mem_of_mem_triEdges he_w3 (by simp)
            · exact absurd hy_eq_w3.symm hne
          have hu_w3 : u ∈ w₃ := mem_of_mem_triEdges hew3 (by simp)
          have hx_w3 : x ∈ w₃ := mem_of_mem_triEdges hew3 (by simp)
          have hsub4 : ({u, x, v, w} : Finset V) ⊆ w₃ := by
            intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
            rcases ha with rfl | rfl | rfl | rfl <;> assumption
          have hc4 : ({u, x, v, w} : Finset V).card = 4 := by
            rw [Finset.card_insert_of_notMem (by simp [hxu.symm, huv, huw]),
                Finset.card_insert_of_notMem (by simp [hxv, hxw]),
                Finset.card_pair hvw]
          have hle3 : ({u, x, v, w} : Finset V).card ≤ w₃.card := Finset.card_le_card hsub4
          have hw3_c : w₃.card = 3 := (hQ3_pack.1 w₃ hw3Q3).2
          omega
      -- Now check whether `s(u, x) ∈ packEdges (M.erase (tOf y))`!
      by_cases hux_M : s(u, x) ∈ packEdges (M.erase (tOf y))
      · -- Then `s(u, x) ∈ A_k` for some `k ≠ y`, so `s(u, x) ∉ packEdges (M'.erase y)`!
        -- Form `N := insert w₃ (M'.erase y)` and add `z`!
        have hdisj_w3_M' : Disjoint (triEdges w₃) (packEdges (M'.erase y)) := by
          rw [Finset.disjoint_right]
          intro e heM' hew3
          rcases mem_packEdges.mp heM' with ⟨s, hs, hes⟩
          rcases Finset.mem_erase.mp hs with ⟨hsy, hsM'⟩
          rcases Finset.mem_union.mp hsM' with hs1 | hs2
          · rcases Finset.mem_sdiff.mp hs1 with ⟨hsM, hs_nMQ⟩
            rcases hQ3_interM w₃ hw3Q3 s hsM with ⟨rfl, _⟩ | ⟨_, hd⟩
            · exact hs_nMQ (Finset.mem_image_of_mem tOf (hyOf_mem w₃ hw3Q3))
            · exact Finset.disjoint_left.mp hd hew3 hes
          · rcases hQ3_interQ2 w₃ hw3Q3 s hs2 with ⟨rfl, _⟩ | ⟨_, hd⟩
            · exact hsy hy_eq_w3
            · exact Finset.disjoint_left.mp hd hew3 hes
        have hN_pack : IsFinPacking G (insert w₃ (M'.erase y)) :=
          isFinPacking_insert (isFinPacking_subset hM'_pack (Finset.erase_subset y M'))
            (hQ3_pack.1 w₃ hw3Q3) hdisj_w3_M'
        have hN_F : ∀ s ∈ insert w₃ (M'.erase y), F s := by
          intro s hs
          rcases Finset.mem_insert.mp hs with h | hs
          · rw [h]; exact hQ3_F w₃ hw3Q3
          · exact hM'_F s (Finset.mem_of_mem_erase hs)
        have hw3_nmem : w₃ ∉ M'.erase y :=
          not_mem_of_disjoint_packEdges (hQ3_pack.1 w₃ hw3Q3) hdisj_w3_M'
        have hy_M' : y ∈ M' := Finset.mem_union_right _ hyQ2
        have hN_card : (insert w₃ (M'.erase y)).card = M.card := by
          rw [Finset.card_insert_of_notMem hw3_nmem, Finset.card_erase_of_mem hy_M', hM'_card]
          have hpos : 1 ≤ M.card := Finset.card_pos.mpr ⟨tOf y, (htOf_mem y hyQ2).1⟩
          omega
        have hN_Pcard : ((insert w₃ (M'.erase y)).filter IsP).card = (M.filter IsP).card := by
          have hy_fil : y ∈ M'.filter IsP := Finset.mem_filter.mpr ⟨hy_M', hQ2_P y hyQ2⟩
          have hw3_nfil : w₃ ∉ (M'.filter IsP).erase y := fun h =>
            hw3_nmem (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp h).1, (Finset.mem_filter.mp (Finset.mem_erase.mp h).2).1⟩)
          have hfeq : (insert w₃ (M'.erase y)).filter IsP = insert w₃ ((M'.filter IsP).erase y) := by
            ext s
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
            constructor
            · rintro ⟨rfl | ⟨hne, hs⟩, hP⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hne, hs, hP⟩
            · rintro (h | ⟨hne, hs, hP⟩)
              · rw [h]; exact ⟨Or.inl rfl, hQ3_P w₃ hw3Q3⟩
              · exact ⟨Or.inr ⟨hne, hs⟩, hP⟩
          rw [hfeq, Finset.card_insert_of_notMem hw3_nfil, Finset.card_erase_of_mem hy_fil, hM'_Pcard]
          have hpos : 1 ≤ (M.filter IsP).card := Finset.card_pos.mpr ⟨tOf y, Finset.mem_filter.mpr (htOf_mem y hyQ2)⟩
          omega
        apply hno_add (insert w₃ (M'.erase y)) hN_pack hN_F hN_Pcard hN_card
        rw [Finset.disjoint_left]
        intro e hez heN
        rcases mem_packEdges.mp heN with ⟨s, hsN, hes⟩
        rcases Finset.mem_insert.mp hsN with rfl | hsN
        · exact Finset.disjoint_left.mp hdisj_w3_z hez hes
        · rcases Finset.mem_erase.mp hsN with ⟨hsy, hsM'⟩
          rcases Finset.mem_union.mp hsM' with hs1 | hs2
          · exact hz_nC e hez (Finset.mem_union_left _ (Finset.mem_union_left _
              (mem_packEdges.mpr ⟨s, hs1, hes⟩)))
          · rcases hz_edges_sub e hez with heA | heB | rfl
            · rcases hQ2_inter s hs2 (tOf y) (htOf_mem y hyQ2).1 with ⟨heq, _⟩ | ⟨_, hd⟩
              · exact hsy (htOf_inj s hs2 y hyQ2 heq.symm)
              · exact Finset.disjoint_left.mp hd hes (Finset.mem_of_mem_erase heA)
            · exact Finset.disjoint_left.mp (hQ2_pack.2 hs2 hyQ2 hsy) hes (Finset.mem_of_mem_erase heB)
            · -- `s(u, x) ∈ triEdges s` (for `s ∈ Q2 \ {y}`) AND `s(u, x) ∈ packEdges (M.erase (tOf y))`!
              rcases mem_packEdges.mp hux_M with ⟨t', ht', huxt'⟩
              rcases Finset.mem_erase.mp ht' with ⟨ht'ne, ht'M⟩
              rcases hQ2_inter s hs2 t' ht'M with ⟨rfl, hinter⟩ | ⟨_, hd⟩
              · have : s(u, x) ∈ ({eOf s} : Finset (Sym2 V)) :=
                  hinter ▸ Finset.mem_inter.mpr ⟨hes, huxt'⟩
                have heq : s(u, x) = eOf s := Finset.mem_singleton.mp this
                exact hz_nC _ hux_z (Finset.mem_union_left _ (Finset.mem_union_right _
                  (heq ▸ Finset.mem_image_of_mem eOf hs2)))
              · exact Finset.disjoint_left.mp hd hes huxt'
      · -- `s(u, x) ∉ packEdges (M.erase (tOf y))`: form `N := insert w₃ (M.erase (tOf y))` and add `z`!
        have hdisj_w3_M : Disjoint (triEdges w₃) (packEdges (M.erase (tOf y))) := by
          rw [Finset.disjoint_right]
          intro e heM hew3
          rcases mem_packEdges.mp heM with ⟨s, hs, hes⟩
          rcases Finset.mem_erase.mp hs with ⟨hst, hsM⟩
          rcases hQ3_interM w₃ hw3Q3 s hsM with ⟨rfl, _⟩ | ⟨_, hd⟩
          · exact hst (by rw [hy_eq_w3])
          · exact Finset.disjoint_left.mp hd hew3 hes
        have hN_pack : IsFinPacking G (insert w₃ (M.erase (tOf y))) :=
          isFinPacking_insert (isFinPacking_subset hM_pack (Finset.erase_subset (tOf y) M))
            (hQ3_pack.1 w₃ hw3Q3) hdisj_w3_M
        have hN_F : ∀ s ∈ insert w₃ (M.erase (tOf y)), F s := by
          intro s hs
          rcases Finset.mem_insert.mp hs with h | hs
          · rw [h]; exact hQ3_F w₃ hw3Q3
          · exact hM_F s (Finset.mem_of_mem_erase hs)
        have hw3_nmem : w₃ ∉ M.erase (tOf y) :=
          not_mem_of_disjoint_packEdges (hQ3_pack.1 w₃ hw3Q3) hdisj_w3_M
        have ht_M : tOf y ∈ M := (htOf_mem y hyQ2).1
        have hN_card : (insert w₃ (M.erase (tOf y))).card = M.card := by
          rw [Finset.card_insert_of_notMem hw3_nmem, Finset.card_erase_of_mem ht_M]
          have hpos : 1 ≤ M.card := Finset.card_pos.mpr ⟨tOf y, ht_M⟩
          omega
        have hN_Pcard : ((insert w₃ (M.erase (tOf y))).filter IsP).card = (M.filter IsP).card := by
          have ht_fil : tOf y ∈ M.filter IsP := Finset.mem_filter.mpr (htOf_mem y hyQ2)
          have hw3_nfil : w₃ ∉ (M.filter IsP).erase (tOf y) := fun h =>
            hw3_nmem (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp h).1, (Finset.mem_filter.mp (Finset.mem_erase.mp h).2).1⟩)
          have hfeq : (insert w₃ (M.erase (tOf y))).filter IsP = insert w₃ ((M.filter IsP).erase (tOf y)) := by
            ext s
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
            constructor
            · rintro ⟨rfl | ⟨hne, hs⟩, hP⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hne, hs, hP⟩
            · rintro (h | ⟨hne, hs, hP⟩)
              · rw [h]; exact ⟨Or.inl rfl, hQ3_P w₃ hw3Q3⟩
              · exact ⟨Or.inr ⟨hne, hs⟩, hP⟩
          rw [hfeq, Finset.card_insert_of_notMem hw3_nfil, Finset.card_erase_of_mem ht_fil]
          have hpos : 1 ≤ (M.filter IsP).card := Finset.card_pos.mpr ⟨tOf y, ht_fil⟩
          omega
        apply hno_add (insert w₃ (M.erase (tOf y))) hN_pack hN_F hN_Pcard hN_card
        rw [Finset.disjoint_left]
        intro e hez heN
        rcases mem_packEdges.mp heN with ⟨s, hsN, hes⟩
        rcases Finset.mem_insert.mp hsN with rfl | hsN
        · exact Finset.disjoint_left.mp hdisj_w3_z hez hes
        · rcases Finset.mem_erase.mp hsN with ⟨hst, hsM⟩
          rcases hz_edges_sub e hez with heA | heB | rfl
          · exact Finset.disjoint_left.mp (hM_pack.2 hsM ht_M hst) hes (Finset.mem_of_mem_erase heA)
          · rcases hQ2_inter y hyQ2 s hsM with ⟨rfl, _⟩ | ⟨_, hd⟩
            · exact hst rfl
            · exact Finset.disjoint_left.mp hd (Finset.mem_of_mem_erase heB) hes
          · exact hux_M (mem_packEdges.mpr ⟨s, Finset.mem_erase.mpr ⟨hst, hsM⟩, hes⟩)
    · -- No single `y ∈ Q2` has `z` hitting both `A_y` and `B_y`!
      push Not at hsame
      have hcard_sum : (triEdges z ∩ Aset).card + (triEdges z ∩ Bset).card ≤ 3 := by
        have hd : Disjoint (triEdges z ∩ Aset) (triEdges z ∩ Bset) :=
          hAB_disj.mono Finset.inter_subset_right Finset.inter_subset_right
        rw [← Finset.card_union_of_disjoint hd]
        calc
          ((triEdges z ∩ Aset) ∪ (triEdges z ∩ Bset)).card ≤ (triEdges z).card :=
            Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
          _ = 3 := card_triEdges_of_isNClique hz_tri
      have hposA : 1 ≤ (triEdges z ∩ Aset).card := Finset.card_pos.mpr hz_hitA
      have hposB : 1 ≤ (triEdges z ∩ Bset).card := Finset.card_pos.mpr hz_hitB
      by_cases h1A : (triEdges z ∩ Aset).card = 1
      · -- `z` hits `Aset` in a SINGLE edge `e ∈ A_y`: replace `tOf y` by `y` in `M` and add `z`!
        rcases Finset.card_eq_one.mp h1A with ⟨eA, heA_eq⟩
        have heA_mem : eA ∈ triEdges z ∩ Aset := heA_eq ▸ Finset.mem_singleton_self eA
        rcases Finset.mem_inter.mp heA_mem with ⟨heAz, heAA⟩
        rcases Finset.mem_biUnion.mp heAA with ⟨y, hyQ2, heAy⟩
        -- Build `N := insert y (M.erase (tOf y))`
        have hdisj_y_M : Disjoint (triEdges y) (packEdges (M.erase (tOf y))) := by
          rw [Finset.disjoint_right]
          intro e heM hey
          rcases mem_packEdges.mp heM with ⟨s, hs, hes⟩
          rcases Finset.mem_erase.mp hs with ⟨hst, hsM⟩
          rcases hQ2_inter y hyQ2 s hsM with ⟨rfl, _⟩ | ⟨_, hd⟩
          · exact hst rfl
          · exact Finset.disjoint_left.mp hd hey hes
        have hN_pack : IsFinPacking G (insert y (M.erase (tOf y))) :=
          isFinPacking_insert (isFinPacking_subset hM_pack (Finset.erase_subset (tOf y) M))
            (hQ2_pack.1 y hyQ2) hdisj_y_M
        have hN_F : ∀ s ∈ insert y (M.erase (tOf y)), F s := by
          intro s hs
          rcases Finset.mem_insert.mp hs with h | hs
          · rw [h]; exact hQ2_F y hyQ2
          · exact hM_F s (Finset.mem_of_mem_erase hs)
        have hy_nmem : y ∉ M.erase (tOf y) :=
          not_mem_of_disjoint_packEdges (hQ2_pack.1 y hyQ2) hdisj_y_M
        have ht_M : tOf y ∈ M := (htOf_mem y hyQ2).1
        have hN_card : (insert y (M.erase (tOf y))).card = M.card := by
          rw [Finset.card_insert_of_notMem hy_nmem, Finset.card_erase_of_mem ht_M]
          have hpos : 1 ≤ M.card := Finset.card_pos.mpr ⟨tOf y, ht_M⟩
          omega
        have hN_Pcard : ((insert y (M.erase (tOf y))).filter IsP).card = (M.filter IsP).card := by
          have ht_fil : tOf y ∈ M.filter IsP := Finset.mem_filter.mpr (htOf_mem y hyQ2)
          have hy_nfil : y ∉ (M.filter IsP).erase (tOf y) := fun h =>
            hy_nmem (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp h).1, (Finset.mem_filter.mp (Finset.mem_erase.mp h).2).1⟩)
          have hfeq : (insert y (M.erase (tOf y))).filter IsP = insert y ((M.filter IsP).erase (tOf y)) := by
            ext s
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
            constructor
            · rintro ⟨rfl | ⟨hne, hs⟩, hP⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hne, hs, hP⟩
            · rintro (h | ⟨hne, hs, hP⟩)
              · rw [h]; exact ⟨Or.inl rfl, hQ2_P y hyQ2⟩
              · exact ⟨Or.inr ⟨hne, hs⟩, hP⟩
          rw [hfeq, Finset.card_insert_of_notMem hy_nfil, Finset.card_erase_of_mem ht_fil]
          have hpos : 1 ≤ (M.filter IsP).card := Finset.card_pos.mpr ⟨tOf y, ht_fil⟩
          omega
        apply hno_add (insert y (M.erase (tOf y))) hN_pack hN_F hN_Pcard hN_card
        rw [Finset.disjoint_left]
        intro e hez heN
        rcases mem_packEdges.mp heN with ⟨s, hsN, hes⟩
        rcases Finset.mem_insert.mp hsN with h | hsN
        · rw [h] at hes
          by_cases hee : e = eOf y
          · subst hee
            exact hz_nC _ hez (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem eOf hyQ2)))
          · exact hsame y hyQ2 ⟨eA, heAy, heAz⟩ e (Finset.mem_erase.mpr ⟨hee, hes⟩) hez
        · rcases Finset.mem_erase.mp hsN with ⟨hst, hsM⟩
          by_cases hsMQ : s ∈ MQ
          · rcases Finset.mem_image.mp hsMQ with ⟨y', hy', rfl⟩
            by_cases hee : e = eOf y'
            · subst hee
              exact hz_nC _ hez (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem eOf hy')))
            · have he_in : e ∈ triEdges z ∩ Aset :=
                Finset.mem_inter.mpr ⟨hez, Finset.mem_biUnion.mpr ⟨y', hy', Finset.mem_erase.mpr ⟨hee, hes⟩⟩⟩
              rw [heA_eq, Finset.mem_singleton] at he_in
              subst he_in
              exact Finset.disjoint_left.mp (hM_pack.2 hsM ht_M hst) hes (Finset.mem_of_mem_erase heAy)
          · exact hz_nC e hez (Finset.mem_union_left _ (Finset.mem_union_left _
              (mem_packEdges.mpr ⟨s, Finset.mem_sdiff.mpr ⟨hsM, hsMQ⟩, hes⟩)))
      · -- Otherwise `(triEdges z ∩ Bset).card = 1`: replace `y` by `tOf y` in `M'` and add `z`!
        have h1B : (triEdges z ∩ Bset).card = 1 := by omega
        rcases Finset.card_eq_one.mp h1B with ⟨eB, heB_eq⟩
        have heB_mem : eB ∈ triEdges z ∩ Bset := heB_eq ▸ Finset.mem_singleton_self eB
        rcases Finset.mem_inter.mp heB_mem with ⟨heBz, heBB⟩
        rcases Finset.mem_biUnion.mp heBB with ⟨y, hyQ2, heBy⟩
        -- Build `N := insert (tOf y) (M'.erase y)`
        have hdisj_t_M' : Disjoint (triEdges (tOf y)) (packEdges (M'.erase y)) := by
          rw [Finset.disjoint_right]
          intro e heM' het
          rcases mem_packEdges.mp heM' with ⟨s, hs, hes⟩
          rcases Finset.mem_erase.mp hs with ⟨hsy, hsM'⟩
          rcases Finset.mem_union.mp hsM' with hs1 | hs2
          · rcases Finset.mem_sdiff.mp hs1 with ⟨hsM, hs_nMQ⟩
            have hne : s ≠ tOf y := fun h => hs_nMQ (h ▸ Finset.mem_image_of_mem tOf hyQ2)
            exact Finset.disjoint_left.mp (hM_pack.2 (htOf_mem y hyQ2).1 hsM hne.symm) het hes
          · rcases hQ2_inter s hs2 (tOf y) (htOf_mem y hyQ2).1 with ⟨heq, _⟩ | ⟨_, hd⟩
            · exact hsy (htOf_inj s hs2 y hyQ2 heq.symm)
            · exact Finset.disjoint_left.mp hd hes het
        have hN_pack : IsFinPacking G (insert (tOf y) (M'.erase y)) :=
          isFinPacking_insert (isFinPacking_subset hM'_pack (Finset.erase_subset y M'))
            (hM_pack.1 (tOf y) (htOf_mem y hyQ2).1) hdisj_t_M'
        have hN_F : ∀ s ∈ insert (tOf y) (M'.erase y), F s := by
          intro s hs
          rcases Finset.mem_insert.mp hs with h | hs
          · rw [h]; exact hM_F (tOf y) (htOf_mem y hyQ2).1
          · exact hM'_F s (Finset.mem_of_mem_erase hs)
        have ht_nmem : tOf y ∉ M'.erase y :=
          not_mem_of_disjoint_packEdges (hM_pack.1 (tOf y) (htOf_mem y hyQ2).1) hdisj_t_M'
        have hy_M' : y ∈ M' := Finset.mem_union_right _ hyQ2
        have hN_card : (insert (tOf y) (M'.erase y)).card = M.card := by
          rw [Finset.card_insert_of_notMem ht_nmem, Finset.card_erase_of_mem hy_M', hM'_card]
          have hpos : 1 ≤ M.card := Finset.card_pos.mpr ⟨tOf y, (htOf_mem y hyQ2).1⟩
          omega
        have hN_Pcard : ((insert (tOf y) (M'.erase y)).filter IsP).card = (M.filter IsP).card := by
          have hy_fil : y ∈ M'.filter IsP := Finset.mem_filter.mpr ⟨hy_M', hQ2_P y hyQ2⟩
          have ht_nfil : tOf y ∉ (M'.filter IsP).erase y := fun h =>
            ht_nmem (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp h).1, (Finset.mem_filter.mp (Finset.mem_erase.mp h).2).1⟩)
          have hfeq : (insert (tOf y) (M'.erase y)).filter IsP = insert (tOf y) ((M'.filter IsP).erase y) := by
            ext s
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
            constructor
            · rintro ⟨rfl | ⟨hne, hs⟩, hP⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hne, hs, hP⟩
            · rintro (h | ⟨hne, hs, hP⟩)
              · rw [h]; exact ⟨Or.inl rfl, (htOf_mem y hyQ2).2⟩
              · exact ⟨Or.inr ⟨hne, hs⟩, hP⟩
          rw [hfeq, Finset.card_insert_of_notMem ht_nfil, Finset.card_erase_of_mem hy_fil, hM'_Pcard]
          have hpos : 1 ≤ (M.filter IsP).card := Finset.card_pos.mpr ⟨tOf y, Finset.mem_filter.mpr (htOf_mem y hyQ2)⟩
          omega
        apply hno_add (insert (tOf y) (M'.erase y)) hN_pack hN_F hN_Pcard hN_card
        rw [Finset.disjoint_left]
        intro e hez heN
        rcases mem_packEdges.mp heN with ⟨s, hsN, hes⟩
        rcases Finset.mem_insert.mp hsN with rfl | hsN
        · by_cases hee : e = eOf y
          · subst hee
            exact hz_nC _ hez (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem eOf hyQ2)))
          · exact hsame y hyQ2 ⟨e, Finset.mem_erase.mpr ⟨hee, hes⟩, hez⟩ eB heBy heBz
        · rcases Finset.mem_erase.mp hsN with ⟨hsy, hsM'⟩
          rcases Finset.mem_union.mp hsM' with hs1 | hs2
          · exact hz_nC e hez (Finset.mem_union_left _ (Finset.mem_union_left _
              (mem_packEdges.mpr ⟨s, hs1, hes⟩)))
          · by_cases hee : e = eOf s
            · subst hee
              exact hz_nC _ hez (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem eOf hs2)))
            · have he_in : e ∈ triEdges z ∩ Bset :=
                Finset.mem_inter.mpr ⟨hez, Finset.mem_biUnion.mpr ⟨s, hs2, Finset.mem_erase.mpr ⟨hee, hes⟩⟩⟩
              rw [heB_eq, Finset.mem_singleton] at he_in
              subst he_in
              exact Finset.disjoint_left.mp (hQ2_pack.2 hs2 hyQ2 hsy) hes (Finset.mem_of_mem_erase heBy)

/-! ### Part 4: Choice-free Geometry, `TuzaConfig`, and the `3n - q₁ - w_out` Cover (`bound_B1`) -/

/-- Choice-free opposite edge set of two triangles sharing an edge: `triEdges ((t₁ \ t₂) ∪ (t₂ \ t₁))`. -/
def oppEdgeSet [DecidableEq V] (t₁ t₂ : Finset V) : Finset (Sym2 V) :=
  triEdges ((t₁ \ t₂) ∪ (t₂ \ t₁))

/-- Opposite edge(s) of `t₁, t₂` that belong to `G.edgeSet`. -/
def oppEdgeG [DecidableEq V] (G : SimpleGraph V) [DecidablePred (· ∈ G.edgeSet)]
    (t₁ t₂ : Finset V) : Finset (Sym2 V) :=
  (oppEdgeSet t₁ t₂).filter (fun e => e ∈ G.edgeSet)

lemma oppEdgeSet_quad [DecidableEq V] {u v w x : V}
    (huv : u ≠ v) (huw : u ≠ w) (hxu : x ≠ u) (hxv : x ≠ v) (hxw : x ≠ w) :
    oppEdgeSet ({u, v, w} : Finset V) {x, v, w} = {s(u, x)} := by
  have hsd : (({u, v, w} : Finset V) \ {x, v, w}) ∪ (({x, v, w} : Finset V) \ {u, v, w}) = {u, x} := by
    ext a
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (⟨rfl | rfl | rfl, hna⟩ | ⟨rfl | rfl | rfl, hna⟩)
      · left; rfl
      · exfalso; exact hna (Or.inr (Or.inl rfl))
      · exfalso; exact hna (Or.inr (Or.inr rfl))
      · right; rfl
      · exfalso; exact hna (Or.inr (Or.inl rfl))
      · exfalso; exact hna (Or.inr (Or.inr rfl))
    · rintro (rfl | rfl)
      · left; refine ⟨Or.inl rfl, ?_⟩
        rintro (h | h | h)
        · exact hxu h.symm
        · exact huv h
        · exact huw h
      · right; refine ⟨Or.inl rfl, ?_⟩
        rintro (h | h | h)
        · exact hxu h
        · exact hxv h
        · exact hxw h
  rw [oppEdgeSet, hsd]
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    rw [pair_mem_triEdges, Finset.mem_singleton, Sym2.eq_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, rfl | rfl, hab⟩
      · exact absurd rfl hab
      · left; exact ⟨rfl, rfl⟩
      · right; exact ⟨rfl, rfl⟩
      · exact absurd rfl hab
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨Or.inl rfl, Or.inr rfl, hxu.symm⟩
      · exact ⟨Or.inr rfl, Or.inl rfl, hxu⟩

/-- Choice-free edge `{s(u, v)}` where `t = {u, v, w}`, `y = {x, v, w}`, `v ∈ z`, `w ∉ z`. -/
def uvEdge [DecidableEq V] (t y z : Finset V) : Finset (Sym2 V) :=
  triEdges ((t \ y) ∪ (t ∩ y ∩ z))

lemma uvEdge_subset_triEdges [DecidableEq V] (t y z : Finset V) :
    uvEdge t y z ⊆ triEdges t := by
  intro e he
  rcases mem_triEdges.mp he with ⟨a, ha, b, hb, hab, rfl⟩
  have ha' : a ∈ t := by
    rcases Finset.mem_union.mp ha with h | h
    · exact (Finset.mem_sdiff.mp h).1
    · exact (Finset.mem_inter.mp (Finset.mem_inter.mp h).1).1
  have hb' : b ∈ t := by
    rcases Finset.mem_union.mp hb with h | h
    · exact (Finset.mem_sdiff.mp h).1
    · exact (Finset.mem_inter.mp (Finset.mem_inter.mp h).1).1
  exact pair_mem_triEdges.mpr ⟨ha', hb', hab⟩

lemma uvEdge_eq [DecidableEq V] {u v w x : V} {z : Finset V}
    (huv : u ≠ v) (huw : u ≠ w) (hxu : x ≠ u) (hvz : v ∈ z) (hwz : w ∉ z) :
    uvEdge ({u, v, w} : Finset V) {x, v, w} z = {s(u, v)} := by
  have hset : (({u, v, w} : Finset V) \ {x, v, w}) ∪ (({u, v, w} : Finset V) ∩ {x, v, w} ∩ z) = {u, v} := by
    ext a
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (⟨rfl | rfl | rfl, hna⟩ | ⟨⟨rfl | rfl | rfl, hax⟩, haz⟩)
      · left; rfl
      · exfalso; exact hna (Or.inr (Or.inl rfl))
      · exfalso; exact hna (Or.inr (Or.inr rfl))
      · exfalso
        rcases hax with h | h | h
        · exact hxu h.symm
        · exact huv h
        · exact huw h
      · right; rfl
      · exfalso; exact hwz haz
    · rintro (rfl | rfl)
      · left; refine ⟨Or.inl rfl, ?_⟩
        rintro (h | h | h)
        · exact hxu h.symm
        · exact huv h
        · exact huw h
      · right; exact ⟨⟨Or.inr (Or.inl rfl), Or.inr (Or.inl rfl)⟩, hvz⟩
  rw [uvEdge, hset]
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    rw [pair_mem_triEdges, Finset.mem_singleton, Sym2.eq_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, rfl | rfl, hab⟩
      · exact absurd rfl hab
      · left; exact ⟨rfl, rfl⟩
      · right; exact ⟨rfl, rfl⟩
      · exact absurd rfl hab
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨Or.inl rfl, Or.inr rfl, huv⟩
      · exact ⟨Or.inr rfl, Or.inl rfl, huv.symm⟩

lemma isNClique_three_of_adj [DecidableEq V] {G : SimpleGraph V} {a b c : V}
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) :
    G.IsNClique 3 ({a, b, c} : Finset V) :=
  isNClique_three_iff.mpr ⟨a, b, c, G.ne_of_adj hab, G.ne_of_adj hac, G.ne_of_adj hbc, rfl,
    hab, hac, hbc⟩

lemma adj_of_pair_mem_triEdges [DecidableEq V] {G : SimpleGraph V} {t : Finset V}
    (ht : G.IsNClique 3 t) {a b : V} (he : s(a, b) ∈ triEdges t) : G.Adj a b :=
  mem_edgeSet_of_mem_triEdges ht he

/-- Swap-packing contradiction helper: if `H` is a packing disjoint from `T \ S` with `S ⊆ T`
and `S.card < H.card`, this contradicts maximality of `T`. -/
lemma not_swap_packing_of_max [DecidableEq V] {G : SimpleGraph V}
    {T S H : Finset (Finset V)} (hT : IsFinPacking G T)
    (hT_max : ∀ T' : Finset (Finset V), IsFinPacking G T' → T'.card ≤ T.card)
    (hS_sub : S ⊆ T) (hH_pack : IsFinPacking G H)
    (hH_disj : Disjoint (packEdges H) (packEdges (T \ S)))
    (hgt : S.card < H.card) : False := by
  have hdisj_sets : Disjoint (T \ S) H := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    have hne : (triEdges t).Nonempty :=
      Finset.card_pos.mp (by rw [card_triEdges_of_isNClique (hH_pack.1 t ht2)]; omega)
    rcases hne with ⟨e, he⟩
    exact Finset.disjoint_left.mp hH_disj
      (mem_packEdges.mpr ⟨t, ht2, he⟩) (mem_packEdges.mpr ⟨t, ht1, he⟩)
  have hpack : IsFinPacking G ((T \ S) ∪ H) := by
    refine ⟨?_, ?_⟩
    · intro t ht
      rcases Finset.mem_union.mp ht with ht | ht
      · exact hT.1 t (Finset.sdiff_subset ht)
      · exact hH_pack.1 t ht
    · intro t₁ ht1 t₂ ht2 hne
      rcases Finset.mem_union.mp ht1 with h1 | h1 <;> rcases Finset.mem_union.mp ht2 with h2 | h2
      · exact hT.2 (Finset.sdiff_subset h1) (Finset.sdiff_subset h2) hne
      · exact (hH_disj.mono (Finset.subset_biUnion_of_mem triEdges h2)
          (Finset.subset_biUnion_of_mem triEdges h1)).symm
      · exact hH_disj.mono (Finset.subset_biUnion_of_mem triEdges h1)
          (Finset.subset_biUnion_of_mem triEdges h2)
      · exact hH_pack.2 h1 h2 hne
  have hcard : ((T \ S) ∪ H).card = T.card - S.card + H.card := by
    rw [Finset.card_union_of_disjoint hdisj_sets, Finset.card_sdiff,
      Finset.inter_eq_left.mpr hS_sub]
  have hS_le : S.card ≤ T.card := Finset.card_le_card hS_sub
  have hle := hT_max ((T \ S) ∪ H) hpack
  omega

/-- Bundled `(T, Q, W)` configuration for Parts 4 and 5:
`T` is a maximum triangle packing, `Q` is a maximum packing of `T₁`-triangles,
and `W` is a packing of `W_out` `T₁`-triangles. -/
structure TuzaConfig [DecidableEq V] (G : SimpleGraph V) where
  T : Finset (Finset V)
  hT_pack : IsFinPacking G T
  hT_max : ∀ T' : Finset (Finset V), IsFinPacking G T' → T'.card ≤ T.card
  Q : Finset (Finset V)
  hQ_pack : IsFinPacking G Q
  hQ_T1 : ∀ y ∈ Q, (triEdges y ∩ packEdges T).card = 1
  hQ_max : ∀ Q' : Finset (Finset V), IsFinPacking G Q' →
    (∀ y ∈ Q', (triEdges y ∩ packEdges T).card = 1) → Q'.card ≤ Q.card
  tQ : Finset V → Finset V
  eQ : Finset V → Sym2 V
  htQ_mem : ∀ y ∈ Q, tQ y ∈ T
  heQ_mem : ∀ y ∈ Q, triEdges y ∩ packEdges T = {eQ y} ∧ eQ y ∈ triEdges (tQ y)
  W : Finset (Finset V)
  hW_pack : IsFinPacking G W
  hW_T1 : ∀ z ∈ W, (triEdges z ∩ packEdges T).card = 1
  hW_disj_blueQ : ∀ z ∈ W, Disjoint (triEdges z) (packEdges Q ∩ packEdges T)
  hW_redQ_card : ∀ z ∈ W, (triEdges z ∩ (packEdges Q \ packEdges T)).card = 1
  yW : Finset V → Finset V
  rW : Finset V → Sym2 V
  tW : Finset V → Finset V
  eW : Finset V → Sym2 V
  hyW_mem : ∀ z ∈ W, yW z ∈ Q
  hrW_mem : ∀ z ∈ W, triEdges z ∩ (packEdges Q \ packEdges T) = {rW z} ∧ rW z ∈ triEdges (yW z)
  htW_mem : ∀ z ∈ W, tW z ∈ T
  heW_mem : ∀ z ∈ W, triEdges z ∩ packEdges T = {eW z} ∧ eW z ∈ triEdges (tW z)
  htW_ne_yW : ∀ z ∈ W, tW z ≠ tQ (yW z)

namespace TuzaConfig

variable [DecidableEq V] {G : SimpleGraph V} (cfg : TuzaConfig G)

def B : Finset (Sym2 V) := packEdges cfg.T
def EblueQ : Finset (Sym2 V) := packEdges cfg.Q ∩ packEdges cfg.T
def EredQ : Finset (Sym2 V) := packEdges cfg.Q \ packEdges cfg.T
def TQ : Finset (Finset V) := cfg.Q.image cfg.tQ
def TW : Finset (Finset V) := cfg.W.image cfg.tW
def QW : Finset (Finset V) := cfg.W.image cfg.yW

lemma Q_inter_T {y : Finset V} (hy : y ∈ cfg.Q) {t : Finset V} (ht : t ∈ cfg.T) :
    (t = cfg.tQ y ∧ triEdges y ∩ triEdges t = {cfg.eQ y}) ∨
    (t ≠ cfg.tQ y ∧ Disjoint (triEdges y) (triEdges t)) := by
  by_cases h : t = cfg.tQ y
  · left; refine ⟨h, ?_⟩
    subst h
    ext e; simp only [Finset.mem_inter, Finset.mem_singleton]
    constructor
    · rintro ⟨hey, het⟩
      have : e ∈ triEdges y ∩ packEdges cfg.T :=
        Finset.mem_inter.mpr ⟨hey, mem_packEdges.mpr ⟨cfg.tQ y, cfg.htQ_mem y hy, het⟩⟩
      rw [(cfg.heQ_mem y hy).1, Finset.mem_singleton] at this
      exact this
    · rintro rfl
      have : cfg.eQ y ∈ triEdges y ∩ packEdges cfg.T := by
        rw [(cfg.heQ_mem y hy).1]; exact Finset.mem_singleton_self _
      exact ⟨(Finset.mem_inter.mp this).1, (cfg.heQ_mem y hy).2⟩
  · right; refine ⟨h, ?_⟩
    rw [Finset.disjoint_left]
    intro e hey het
    have heB : e ∈ triEdges y ∩ packEdges cfg.T :=
      Finset.mem_inter.mpr ⟨hey, mem_packEdges.mpr ⟨t, ht, het⟩⟩
    rw [(cfg.heQ_mem y hy).1, Finset.mem_singleton] at heB
    subst heB
    exact Finset.disjoint_left.mp (cfg.hT_pack.2 ht (cfg.htQ_mem y hy) h) het (cfg.heQ_mem y hy).2

lemma W_inter_T {z : Finset V} (hz : z ∈ cfg.W) {t : Finset V} (ht : t ∈ cfg.T) :
    (t = cfg.tW z ∧ triEdges z ∩ triEdges t = {cfg.eW z}) ∨
    (t ≠ cfg.tW z ∧ Disjoint (triEdges z) (triEdges t)) := by
  by_cases h : t = cfg.tW z
  · left; refine ⟨h, ?_⟩
    subst h
    ext e; simp only [Finset.mem_inter, Finset.mem_singleton]
    constructor
    · rintro ⟨hez, het⟩
      have : e ∈ triEdges z ∩ packEdges cfg.T :=
        Finset.mem_inter.mpr ⟨hez, mem_packEdges.mpr ⟨cfg.tW z, cfg.htW_mem z hz, het⟩⟩
      rw [(cfg.heW_mem z hz).1, Finset.mem_singleton] at this
      exact this
    · rintro rfl
      have : cfg.eW z ∈ triEdges z ∩ packEdges cfg.T := by
        rw [(cfg.heW_mem z hz).1]; exact Finset.mem_singleton_self _
      exact ⟨(Finset.mem_inter.mp this).1, (cfg.heW_mem z hz).2⟩
  · right; refine ⟨h, ?_⟩
    rw [Finset.disjoint_left]
    intro e hez het
    have heB : e ∈ triEdges z ∩ packEdges cfg.T :=
      Finset.mem_inter.mpr ⟨hez, mem_packEdges.mpr ⟨t, ht, het⟩⟩
    rw [(cfg.heW_mem z hz).1, Finset.mem_singleton] at heB
    subst heB
    exact Finset.disjoint_left.mp (cfg.hT_pack.2 ht (cfg.htW_mem z hz) h) het (cfg.heW_mem z hz).2

lemma W_inter_Q {z : Finset V} (hz : z ∈ cfg.W) {y : Finset V} (hy : y ∈ cfg.Q) :
    (y = cfg.yW z ∧ triEdges z ∩ triEdges y = {cfg.rW z}) ∨
    (y ≠ cfg.yW z ∧ Disjoint (triEdges z) (triEdges y)) := by
  by_cases h : y = cfg.yW z
  · left; refine ⟨h, ?_⟩
    subst h
    ext e; simp only [Finset.mem_inter, Finset.mem_singleton]
    constructor
    · rintro ⟨hez, hey⟩
      have he_nB : e ∉ packEdges cfg.T := fun heB =>
        Finset.disjoint_left.mp (cfg.hW_disj_blueQ z hz) hez
          (Finset.mem_inter.mpr ⟨mem_packEdges.mpr ⟨cfg.yW z, cfg.hyW_mem z hz, hey⟩, heB⟩)
      have heR : e ∈ triEdges z ∩ (packEdges cfg.Q \ packEdges cfg.T) :=
        Finset.mem_inter.mpr ⟨hez, Finset.mem_sdiff.mpr
          ⟨mem_packEdges.mpr ⟨cfg.yW z, cfg.hyW_mem z hz, hey⟩, he_nB⟩⟩
      rw [(cfg.hrW_mem z hz).1, Finset.mem_singleton] at heR
      exact heR
    · rintro rfl
      have : cfg.rW z ∈ triEdges z ∩ (packEdges cfg.Q \ packEdges cfg.T) := by
        rw [(cfg.hrW_mem z hz).1]; exact Finset.mem_singleton_self _
      exact ⟨(Finset.mem_inter.mp this).1, (cfg.hrW_mem z hz).2⟩
  · right; refine ⟨h, ?_⟩
    rw [Finset.disjoint_left]
    intro e hez hey
    have he_nB : e ∉ packEdges cfg.T := fun heB =>
      Finset.disjoint_left.mp (cfg.hW_disj_blueQ z hz) hez
        (Finset.mem_inter.mpr ⟨mem_packEdges.mpr ⟨y, hy, hey⟩, heB⟩)
    have heR : e ∈ triEdges z ∩ (packEdges cfg.Q \ packEdges cfg.T) :=
      Finset.mem_inter.mpr ⟨hez, Finset.mem_sdiff.mpr ⟨mem_packEdges.mpr ⟨y, hy, hey⟩, he_nB⟩⟩
    rw [(cfg.hrW_mem z hz).1, Finset.mem_singleton] at heR
    subst heR
    exact Finset.disjoint_left.mp (cfg.hQ_pack.2 hy (cfg.hyW_mem z hz) h) hey (cfg.hrW_mem z hz).2

lemma tQ_inj : ∀ y₁ ∈ cfg.Q, ∀ y₂ ∈ cfg.Q, cfg.tQ y₁ = cfg.tQ y₂ → y₁ = y₂ := by
  intro y₁ hy1 y₂ hy2 heq
  by_contra hne
  let t := cfg.tQ y₁
  have hH_pack : IsFinPacking G {y₁, y₂} := by
    refine ⟨?_, ?_⟩
    · intro s hs; rcases Finset.mem_insert.mp hs with h | h
      · rw [h]; exact cfg.hQ_pack.1 y₁ hy1
      · rw [Finset.mem_singleton.mp h]; exact cfg.hQ_pack.1 y₂ hy2
    · intro s₁ hs1 s₂ hs2 hne'
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hs1 hs2
      rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl
      · exact absurd rfl hne'
      · exact cfg.hQ_pack.2 hy1 hy2 hne
      · exact cfg.hQ_pack.2 hy2 hy1 (Ne.symm hne)
      · exact absurd rfl hne'
  have hH_disj : Disjoint (packEdges ({y₁, y₂} : Finset (Finset V))) (packEdges (cfg.T \ {t})) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases mem_packEdges.mp he1 with ⟨y, hy, hey⟩
    rcases mem_packEdges.mp he2 with ⟨s, hs, hes⟩
    rcases Finset.mem_sdiff.mp hs with ⟨hsT, hst⟩
    have hst' : s ≠ t := fun h => hst (Finset.mem_singleton.mpr h)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · rcases cfg.Q_inter_T hy1 hsT with ⟨rfl, _⟩ | ⟨_, hd⟩
      · exact hst' rfl
      · exact Finset.disjoint_left.mp hd hey hes
    · rcases cfg.Q_inter_T hy2 hsT with ⟨h, _⟩ | ⟨_, hd⟩
      · exact hst' (h.trans heq.symm)
      · exact Finset.disjoint_left.mp hd hey hes
  have hgt : ({t} : Finset (Finset V)).card < ({y₁, y₂} : Finset (Finset V)).card := by
    rw [Finset.card_singleton, Finset.card_pair hne]; omega
  exact not_swap_packing_of_max cfg.hT_pack cfg.hT_max
    (Finset.singleton_subset_iff.mpr (cfg.htQ_mem y₁ hy1)) hH_pack hH_disj hgt

lemma yW_inj : ∀ z₁ ∈ cfg.W, ∀ z₂ ∈ cfg.W, cfg.yW z₁ = cfg.yW z₂ → z₁ = z₂ := by
  intro z₁ hz1 z₂ hz2 heq
  by_contra hne
  let y := cfg.yW z₁
  have hH_pack : IsFinPacking G {z₁, z₂} := by
    refine ⟨?_, ?_⟩
    · intro s hs; rcases Finset.mem_insert.mp hs with h | h
      · rw [h]; exact cfg.hW_pack.1 z₁ hz1
      · rw [Finset.mem_singleton.mp h]; exact cfg.hW_pack.1 z₂ hz2
    · intro s₁ hs1 s₂ hs2 hne'
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hs1 hs2
      rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl
      · exact absurd rfl hne'
      · exact cfg.hW_pack.2 hz1 hz2 hne
      · exact cfg.hW_pack.2 hz2 hz1 (Ne.symm hne)
      · exact absurd rfl hne'
  have hH_disj : Disjoint (packEdges ({z₁, z₂} : Finset (Finset V))) (packEdges (cfg.Q \ {y})) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases mem_packEdges.mp he1 with ⟨z, hz, hez⟩
    rcases mem_packEdges.mp he2 with ⟨q, hq, heq'⟩
    rcases Finset.mem_sdiff.mp hq with ⟨hqQ, hqy⟩
    have hqy' : q ≠ y := fun h => hqy (Finset.mem_singleton.mpr h)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · rcases cfg.W_inter_Q hz1 hqQ with ⟨rfl, _⟩ | ⟨_, hd⟩
      · exact hqy' rfl
      · exact Finset.disjoint_left.mp hd hez heq'
    · rcases cfg.W_inter_Q hz2 hqQ with ⟨h, _⟩ | ⟨_, hd⟩
      · exact hqy' (h.trans heq.symm)
      · exact Finset.disjoint_left.mp hd hez heq'
  have hQ'_T1 : ∀ s ∈ (cfg.Q \ {y}) ∪ {z₁, z₂}, (triEdges s ∩ packEdges cfg.T).card = 1 := by
    intro s hs
    rcases Finset.mem_union.mp hs with hs | hs
    · exact cfg.hQ_T1 s (Finset.sdiff_subset hs)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with h | h
      · rw [h]; exact cfg.hW_T1 z₁ hz1
      · rw [h]; exact cfg.hW_T1 z₂ hz2
  have hdisj_sets : Disjoint (cfg.Q \ {y}) {z₁, z₂} := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    have hne' : (triEdges s).Nonempty :=
      Finset.card_pos.mp (by rw [card_triEdges_of_isNClique (hH_pack.1 s hs2)]; omega)
    rcases hne' with ⟨e, he⟩
    exact Finset.disjoint_left.mp hH_disj (mem_packEdges.mpr ⟨s, hs2, he⟩)
      (mem_packEdges.mpr ⟨s, hs1, he⟩)
  have hpack : IsFinPacking G ((cfg.Q \ {y}) ∪ {z₁, z₂}) := by
    refine ⟨?_, ?_⟩
    · intro s hs; rcases Finset.mem_union.mp hs with hs | hs
      · exact cfg.hQ_pack.1 s (Finset.sdiff_subset hs)
      · exact hH_pack.1 s hs
    · intro s₁ hs1 s₂ hs2 hne'
      rcases Finset.mem_union.mp hs1 with h1 | h1 <;> rcases Finset.mem_union.mp hs2 with h2 | h2
      · exact cfg.hQ_pack.2 (Finset.sdiff_subset h1) (Finset.sdiff_subset h2) hne'
      · exact (hH_disj.mono (Finset.subset_biUnion_of_mem triEdges h2)
          (Finset.subset_biUnion_of_mem triEdges h1)).symm
      · exact hH_disj.mono (Finset.subset_biUnion_of_mem triEdges h1)
          (Finset.subset_biUnion_of_mem triEdges h2)
      · exact hH_pack.2 h1 h2 hne'
  have hcard : ((cfg.Q \ {y}) ∪ {z₁, z₂}).card = cfg.Q.card - 1 + 2 := by
    rw [Finset.card_union_of_disjoint hdisj_sets, Finset.card_sdiff,
      Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr (cfg.hyW_mem z₁ hz1)),
      Finset.card_singleton, Finset.card_pair hne]
  have hpos : 1 ≤ cfg.Q.card := Finset.card_pos.mpr ⟨y, cfg.hyW_mem z₁ hz1⟩
  have hle := cfg.hQ_max _ hpack hQ'_T1
  omega

lemma tW_inj : ∀ z₁ ∈ cfg.W, ∀ z₂ ∈ cfg.W, cfg.tW z₁ = cfg.tW z₂ → z₁ = z₂ := by
  intro z₁ hz1 z₂ hz2 heq
  by_contra hne
  let t := cfg.tW z₁
  have hH_pack : IsFinPacking G {z₁, z₂} := by
    refine ⟨?_, ?_⟩
    · intro s hs; rcases Finset.mem_insert.mp hs with h | h
      · rw [h]; exact cfg.hW_pack.1 z₁ hz1
      · rw [Finset.mem_singleton.mp h]; exact cfg.hW_pack.1 z₂ hz2
    · intro s₁ hs1 s₂ hs2 hne'
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hs1 hs2
      rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl
      · exact absurd rfl hne'
      · exact cfg.hW_pack.2 hz1 hz2 hne
      · exact cfg.hW_pack.2 hz2 hz1 (Ne.symm hne)
      · exact absurd rfl hne'
  have hH_disj : Disjoint (packEdges ({z₁, z₂} : Finset (Finset V))) (packEdges (cfg.T \ {t})) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases mem_packEdges.mp he1 with ⟨z, hz, hez⟩
    rcases mem_packEdges.mp he2 with ⟨s, hs, hes⟩
    rcases Finset.mem_sdiff.mp hs with ⟨hsT, hst⟩
    have hst' : s ≠ t := fun h => hst (Finset.mem_singleton.mpr h)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · rcases cfg.W_inter_T hz1 hsT with ⟨rfl, _⟩ | ⟨_, hd⟩
      · exact hst' rfl
      · exact Finset.disjoint_left.mp hd hez hes
    · rcases cfg.W_inter_T hz2 hsT with ⟨h, _⟩ | ⟨_, hd⟩
      · exact hst' (h.trans heq.symm)
      · exact Finset.disjoint_left.mp hd hez hes
  have hgt : ({t} : Finset (Finset V)).card < ({z₁, z₂} : Finset (Finset V)).card := by
    rw [Finset.card_singleton, Finset.card_pair hne]; omega
  exact not_swap_packing_of_max cfg.hT_pack cfg.hT_max
    (Finset.singleton_subset_iff.mpr (cfg.htW_mem z₁ hz1)) hH_pack hH_disj hgt

lemma tW_ne_tQ {z : Finset V} (hz : z ∈ cfg.W) {y : Finset V} (hy : y ∈ cfg.Q) :
    cfg.tW z ≠ cfg.tQ y := by
  intro heq
  have hy_ne : y ≠ cfg.yW z := by
    intro h; subst h; exact cfg.htW_ne_yW z hz heq
  have hd_zy : Disjoint (triEdges z) (triEdges y) := by
    rcases cfg.W_inter_Q hz hy with ⟨h, _⟩ | ⟨_, hd⟩
    · exact absurd h hy_ne
    · exact hd
  have hzy_ne : z ≠ y := by
    intro h; subst h
    have hne : (triEdges z).Nonempty :=
      Finset.card_pos.mp (by rw [card_triEdges_of_isNClique (cfg.hW_pack.1 z hz)]; omega)
    rcases hne with ⟨e, he⟩
    exact Finset.disjoint_left.mp hd_zy he he
  let t := cfg.tW z
  have hH_pack : IsFinPacking G {z, y} := by
    refine ⟨?_, ?_⟩
    · intro s hs; rcases Finset.mem_insert.mp hs with h | h
      · rw [h]; exact cfg.hW_pack.1 z hz
      · rw [Finset.mem_singleton.mp h]; exact cfg.hQ_pack.1 y hy
    · intro s₁ hs1 s₂ hs2 hne'
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hs1 hs2
      rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl
      · exact absurd rfl hne'
      · exact hd_zy
      · exact hd_zy.symm
      · exact absurd rfl hne'
  have hH_disj : Disjoint (packEdges ({z, y} : Finset (Finset V))) (packEdges (cfg.T \ {t})) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases mem_packEdges.mp he1 with ⟨w, hw, hew⟩
    rcases mem_packEdges.mp he2 with ⟨s, hs, hes⟩
    rcases Finset.mem_sdiff.mp hs with ⟨hsT, hst⟩
    have hst' : s ≠ t := fun h => hst (Finset.mem_singleton.mpr h)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · rcases cfg.W_inter_T hz hsT with ⟨rfl, _⟩ | ⟨_, hd⟩
      · exact hst' rfl
      · exact Finset.disjoint_left.mp hd hew hes
    · rcases cfg.Q_inter_T hy hsT with ⟨h, _⟩ | ⟨_, hd⟩
      · exact hst' (h.trans heq.symm)
      · exact Finset.disjoint_left.mp hd hew hes
  have hgt : ({t} : Finset (Finset V)).card < ({z, y} : Finset (Finset V)).card := by
    rw [Finset.card_singleton, Finset.card_pair hzy_ne]; omega
  exact not_swap_packing_of_max cfg.hT_pack cfg.hT_max
    (Finset.singleton_subset_iff.mpr (cfg.htW_mem z hz)) hH_pack hH_disj hgt

lemma disj_TQ_TW : Disjoint cfg.TQ cfg.TW := by
  rw [Finset.disjoint_left]
  intro t ht1 ht2
  rcases Finset.mem_image.mp ht1 with ⟨y, hy, rfl⟩
  rcases Finset.mem_image.mp ht2 with ⟨z, hz, heq⟩
  exact cfg.tW_ne_tQ hz hy heq

lemma TQ_subset_T : cfg.TQ ⊆ cfg.T := by
  intro t ht; rcases Finset.mem_image.mp ht with ⟨y, hy, rfl⟩; exact cfg.htQ_mem y hy

lemma TW_subset_T : cfg.TW ⊆ cfg.T := by
  intro t ht; rcases Finset.mem_image.mp ht with ⟨z, hz, rfl⟩; exact cfg.htW_mem z hz

lemma QW_subset_Q : cfg.QW ⊆ cfg.Q := by
  intro y hy; rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩; exact cfg.hyW_mem z hz

lemma card_TQ : cfg.TQ.card = cfg.Q.card :=
  Finset.card_image_of_injOn (fun y₁ hy1 y₂ hy2 h => cfg.tQ_inj y₁ hy1 y₂ hy2 h)

lemma card_TW : cfg.TW.card = cfg.W.card :=
  Finset.card_image_of_injOn (fun z₁ hz1 z₂ hz2 h => cfg.tW_inj z₁ hz1 z₂ hz2 h)

lemma card_QW : cfg.QW.card = cfg.W.card :=
  Finset.card_image_of_injOn (fun z₁ hz1 z₂ hz2 h => cfg.yW_inj z₁ hz1 z₂ hz2 h)

lemma y_ne_tQ {y : Finset V} (hy : y ∈ cfg.Q) : y ≠ cfg.tQ y := by
  intro h
  have hc1 := cfg.hQ_T1 y hy
  have hc3 : (triEdges (cfg.tQ y) ∩ packEdges cfg.T).card = 3 := by
    have hsub : triEdges (cfg.tQ y) ⊆ packEdges cfg.T :=
      Finset.subset_biUnion_of_mem triEdges (cfg.htQ_mem y hy)
    rw [Finset.inter_eq_left.mpr hsub]
    exact card_triEdges_of_isNClique (cfg.hT_pack.1 _ (cfg.htQ_mem y hy))
  rw [h] at hc1
  omega

lemma z_ne_tW {z : Finset V} (hz : z ∈ cfg.W) : z ≠ cfg.tW z := by
  intro h
  have hc1 := cfg.hW_T1 z hz
  have hc3 : (triEdges (cfg.tW z) ∩ packEdges cfg.T).card = 3 := by
    have hsub : triEdges (cfg.tW z) ⊆ packEdges cfg.T :=
      Finset.subset_biUnion_of_mem triEdges (cfg.htW_mem z hz)
    rw [Finset.inter_eq_left.mpr hsub]
    exact card_triEdges_of_isNClique (cfg.hT_pack.1 _ (cfg.htW_mem z hz))
  rw [h] at hc1
  omega

lemma quad_Q {y : Finset V} (hy : y ∈ cfg.Q) :
    ∃ u v w x : V, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ x ≠ u ∧ x ≠ v ∧ x ≠ w ∧
      cfg.tQ y = {u, v, w} ∧ y = {x, v, w} ∧ cfg.eQ y = s(v, w) := by
  have hnd : ¬ Disjoint (triEdges (cfg.tQ y)) (triEdges y) := by
    rcases cfg.Q_inter_T hy (cfg.htQ_mem y hy) with ⟨_, hinter⟩ | ⟨hne, _⟩
    · intro hd
      have : triEdges y ∩ triEdges (cfg.tQ y) = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hd.symm
      rw [hinter] at this
      exact Finset.singleton_ne_empty _ this
    · exact absurd rfl hne
  rcases shared_edge_of_not_disjoint (cfg.hT_pack.1 _ (cfg.htQ_mem y hy)).2
      (cfg.hQ_pack.1 y hy).2 (Ne.symm (cfg.y_ne_tQ hy)) hnd with
    ⟨u, v, w, x, huv, huw, hvw, hxu, hxv, hxw, ht_eq, hy_eq, hinter⟩
  have he_eq : cfg.eQ y = s(v, w) := by
    rcases cfg.Q_inter_T hy (cfg.htQ_mem y hy) with ⟨_, h2⟩ | ⟨hne, _⟩
    · rw [Finset.inter_comm, hinter] at h2
      exact (Finset.singleton_injective h2).symm
    · exact absurd rfl hne
  exact ⟨u, v, w, x, huv, huw, hvw, hxu, hxv, hxw, ht_eq, hy_eq, he_eq⟩

lemma quad_W_local {z : Finset V} (hz : z ∈ cfg.W) :
    ∃ u' q' a' p' : V, u' ≠ q' ∧ u' ≠ a' ∧ q' ≠ a' ∧ p' ≠ u' ∧ p' ≠ q' ∧ p' ≠ a' ∧
      cfg.tW z = {u', q', a'} ∧ z = {p', q', a'} ∧ cfg.eW z = s(q', a') := by
  have hnd : ¬ Disjoint (triEdges (cfg.tW z)) (triEdges z) := by
    rcases cfg.W_inter_T hz (cfg.htW_mem z hz) with ⟨_, hinter⟩ | ⟨hne, _⟩
    · intro hd
      have : triEdges z ∩ triEdges (cfg.tW z) = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hd.symm
      rw [hinter] at this
      exact Finset.singleton_ne_empty _ this
    · exact absurd rfl hne
  rcases shared_edge_of_not_disjoint (cfg.hT_pack.1 _ (cfg.htW_mem z hz)).2
      (cfg.hW_pack.1 z hz).2 (Ne.symm (cfg.z_ne_tW hz)) hnd with
    ⟨u', q', a', p', huq, hua, hqa, hpu, hpq, hpa, ht_eq, hz_eq, hinter⟩
  have he_eq : cfg.eW z = s(q', a') := by
    rcases cfg.W_inter_T hz (cfg.htW_mem z hz) with ⟨_, h2⟩ | ⟨hne, _⟩
    · rw [Finset.inter_comm, hinter] at h2
      exact (Finset.singleton_injective h2).symm
    · exact absurd rfl hne
  exact ⟨u', q', a', p', huq, hua, hqa, hpu, hpq, hpa, ht_eq, hz_eq, he_eq⟩

/-- Full joint geometry of `z ∈ W` together with `y = yW z`, `t = tQ y`, `t' = tW z`:
fixes vertex labels so that `rW z = s(x, v)` (`v ∈ t ∩ y ∩ z`, `w ∉ z`, `a' ≠ u`, `a' ≠ w`). -/
lemma quad_W_full {z : Finset V} (hz : z ∈ cfg.W) :
    ∃ u v w x u' p' q' a' : V,
      u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ x ≠ u ∧ x ≠ v ∧ x ≠ w ∧
      u' ≠ q' ∧ u' ≠ a' ∧ q' ≠ a' ∧ p' ≠ u' ∧ p' ≠ q' ∧ p' ≠ a' ∧
      cfg.tQ (cfg.yW z) = {u, v, w} ∧ cfg.yW z = {x, v, w} ∧ cfg.eQ (cfg.yW z) = s(v, w) ∧
      cfg.rW z = s(x, v) ∧
      cfg.tW z = {u', q', a'} ∧ z = {p', q', a'} ∧ cfg.eW z = s(q', a') ∧
      ((p' = x ∧ q' = v) ∨ (p' = v ∧ q' = x)) ∧
      w ∉ z ∧ a' ≠ u ∧ a' ≠ w := by
  have hyQ : cfg.yW z ∈ cfg.Q := cfg.hyW_mem z hz
  rcases cfg.quad_Q hyQ with ⟨u, v₀, w₀, x, huv₀, huw₀, hv₀w₀, hxu, hxv₀, hxw₀, ht_eq, hy_eq, he_eq⟩
  have hr_in_y : cfg.rW z ∈ triEdges (cfg.yW z) := (cfg.hrW_mem z hz).2
  have hr_nB : cfg.rW z ∉ packEdges cfg.T := by
    have h1 : cfg.rW z ∈ triEdges z ∩ (packEdges cfg.Q \ packEdges cfg.T) := by
      rw [(cfg.hrW_mem z hz).1]; exact Finset.mem_singleton_self _
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).2
  have hr_in_z : cfg.rW z ∈ triEdges z := by
    have h1 : cfg.rW z ∈ triEdges z ∩ (packEdges cfg.Q \ packEdges cfg.T) := by
      rw [(cfg.hrW_mem z hz).1]; exact Finset.mem_singleton_self _
    exact (Finset.mem_inter.mp h1).1
  have hr_ne_eQ : cfg.rW z ≠ s(v₀, w₀) := by
    intro h; rw [h, ← he_eq] at hr_nB
    exact hr_nB (mem_packEdges.mpr ⟨cfg.tQ (cfg.yW z), cfg.htQ_mem _ hyQ, (cfg.heQ_mem _ hyQ).2⟩)
  rw [hy_eq, triEdges_triple hxv₀ hxw₀ hv₀w₀] at hr_in_y
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr_in_y
  -- Orient `(v, w)` so `rW z = s(x, v)`
  have horient : ∃ v w : V,
      u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ x ≠ v ∧ x ≠ w ∧
      cfg.tQ (cfg.yW z) = {u, v, w} ∧ cfg.yW z = {x, v, w} ∧
      cfg.eQ (cfg.yW z) = s(v, w) ∧ cfg.rW z = s(x, v) := by
    rcases hr_in_y with hr | hr | hr
    · exact ⟨v₀, w₀, huv₀, huw₀, hv₀w₀, hxv₀, hxw₀, ht_eq, hy_eq, he_eq, hr⟩
    · refine ⟨w₀, v₀, huw₀, huv₀, hv₀w₀.symm, hxw₀, hxv₀, ?_, ?_, ?_, hr⟩
      · rw [ht_eq]; ext c; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      · rw [hy_eq]; ext c; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      · rw [he_eq, Sym2.eq_swap]
    · exact absurd hr hr_ne_eQ
  rcases horient with ⟨v, w, huv, huw, hvw, hxv, hxw, ht_eq', hy_eq', he_eq', hr_eq⟩
  rcases cfg.quad_W_local hz with ⟨u', q₀, a₀, p', hu'q₀, hu'a₀, hq₀a₀, hp'u', hp'q₀, hp'a₀, ht'_eq, hz_eq, he'_eq⟩
  have hr_in_z' : s(x, v) ∈ triEdges z := hr_eq ▸ hr_in_z
  have hr_ne_eW : s(x, v) ≠ s(q₀, a₀) := by
    intro h; rw [← hr_eq] at h; rw [h, ← he'_eq] at hr_nB
    exact hr_nB (mem_packEdges.mpr ⟨cfg.tW z, cfg.htW_mem z hz, (cfg.heW_mem z hz).2⟩)
  rw [hz_eq, triEdges_triple hp'q₀ hp'a₀ hq₀a₀] at hr_in_z'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr_in_z'
  have horient' : ∃ q' a' : V,
      u' ≠ q' ∧ u' ≠ a' ∧ q' ≠ a' ∧ p' ≠ q' ∧ p' ≠ a' ∧
      cfg.tW z = {u', q', a'} ∧ z = {p', q', a'} ∧ cfg.eW z = s(q', a') ∧
      s(x, v) = s(p', q') := by
    rcases hr_in_z' with h | h | h
    · exact ⟨q₀, a₀, hu'q₀, hu'a₀, hq₀a₀, hp'q₀, hp'a₀, ht'_eq, hz_eq, he'_eq, h⟩
    · refine ⟨a₀, q₀, hu'a₀, hu'q₀, hq₀a₀.symm, hp'a₀, hp'q₀, ?_, ?_, ?_, h⟩
      · rw [ht'_eq]; ext c; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      · rw [hz_eq]; ext c; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      · rw [he'_eq, Sym2.eq_swap]
    · exact absurd h hr_ne_eW
  rcases horient' with ⟨q', a', hu'q', hu'a', hq'a', hp'q', hp'a', ht'_eq', hz_eq', he'_eq', hxv_pq⟩
  have hpq_or : (p' = x ∧ q' = v) ∨ (p' = v ∧ q' = x) := by
    rw [Sym2.eq_iff] at hxv_pq
    rcases hxv_pq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left; exact ⟨rfl, rfl⟩
    · right; exact ⟨rfl, rfl⟩
  have hw_nz : w ∉ z := by
    intro hwz
    have h1 : s(v, w) ∈ triEdges z := by
      refine pair_mem_triEdges.mpr ⟨?_, hwz, hvw⟩
      rcases hpq_or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rw [hz_eq']; rw [hz_eq']] <;> simp
    have h2 : s(v, w) ∈ packEdges cfg.Q ∩ packEdges cfg.T := by
      refine Finset.mem_inter.mpr ⟨mem_packEdges.mpr ⟨cfg.yW z, hyQ, ?_⟩,
        mem_packEdges.mpr ⟨cfg.tQ (cfg.yW z), cfg.htQ_mem _ hyQ, ?_⟩⟩
      · rw [hy_eq', triEdges_triple hxv hxw hvw]; simp
      · rw [ht_eq', triEdges_triple huv huw hvw]; simp
    exact Finset.disjoint_left.mp (cfg.hW_disj_blueQ z hz) h1 h2
  have ha'_ne_w : a' ≠ w := fun h => hw_nz (by rw [hz_eq', ← h]; simp)
  have ha'_ne_u : a' ≠ u := by
    intro h
    have hv_z : v ∈ z := by
      rcases hpq_or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [hz_eq'] <;> simp
    have hu_z : u ∈ z := by rw [hz_eq', ← h]; simp
    have huv_z : s(u, v) ∈ triEdges z := pair_mem_triEdges.mpr ⟨hu_z, hv_z, huv⟩
    have huv_t : s(u, v) ∈ triEdges (cfg.tQ (cfg.yW z)) := by
      rw [ht_eq', triEdges_triple huv huw hvw]; simp
    rcases cfg.W_inter_T hz (cfg.htQ_mem _ hyQ) with ⟨heq, _⟩ | ⟨_, hd⟩
    · exact cfg.htW_ne_yW z hz heq.symm
    · exact Finset.disjoint_left.mp hd huv_z huv_t
  exact ⟨u, v, w, x, u', p', q', a', huv, huw, hvw, hxu, hxv, hxw,
    hu'q', hu'a', hq'a', hp'u', hp'q', hp'a', ht_eq', hy_eq', he_eq', hr_eq,
    ht'_eq', hz_eq', he'_eq', hpq_or, hw_nz, ha'_ne_u, ha'_ne_w⟩

/-- Key `k_y` maximality lemma: for `z ∈ W` with `y = yW z`, `t = tQ y = {u, v, w}`, `y = {x, v, w}`,
`rW z = s(x, v)`, the triangle `k_y = {u, w, x}` cannot be a `T₁`-triangle with `s(u, x) ∉ EredQ`. -/
lemma k_y_not_T1_fresh {z : Finset V} (hz : z ∈ cfg.W) {u v w x : V}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (hxu : x ≠ u) (hxv : x ≠ v) (hxw : x ≠ w)
    (ht_eq : cfg.tQ (cfg.yW z) = {u, v, w}) (hy_eq : cfg.yW z = {x, v, w})
    (hr_eq : cfg.rW z = s(x, v))
    (hk_tri : G.IsNClique 3 ({u, w, x} : Finset V))
    (hk_T1 : (triEdges ({u, w, x} : Finset V) ∩ packEdges cfg.T).card = 1)
    (hux_nEredQ : s(u, x) ∉ cfg.EredQ) : False := by
  let y := cfg.yW z
  have hyQ : y ∈ cfg.Q := cfg.hyW_mem z hz
  -- `s(u, w)` is the unique blue edge of `k_y`, so `s(u, x) ∉ B` and `s(w, x) ∉ B`!
  have huw_B : s(u, w) ∈ packEdges cfg.T :=
    mem_packEdges.mpr ⟨cfg.tQ y, cfg.htQ_mem y hyQ, by rw [ht_eq, triEdges_triple huv huw hvw]; simp⟩
  have hk_edges : triEdges ({u, w, x} : Finset V) = {s(u, w), s(u, x), s(w, x)} :=
    triEdges_triple huw hxu.symm hxw.symm
  have huw_in_inter : s(u, w) ∈ triEdges ({u, w, x} : Finset V) ∩ packEdges cfg.T :=
    Finset.mem_inter.mpr ⟨by rw [hk_edges]; simp, huw_B⟩
  have hinter_eq : triEdges ({u, w, x} : Finset V) ∩ packEdges cfg.T = {s(u, w)} := by
    rcases Finset.card_eq_one.mp hk_T1 with ⟨e0, he0⟩
    rw [he0, Finset.mem_singleton] at huw_in_inter
    rw [he0, huw_in_inter]
  have hux_nB : s(u, x) ∉ packEdges cfg.T := by
    intro h
    have h1 : s(u, x) ∈ triEdges ({u, w, x} : Finset V) ∩ packEdges cfg.T :=
      Finset.mem_inter.mpr ⟨by rw [hk_edges]; simp, h⟩
    rw [hinter_eq, Finset.mem_singleton, Sym2.eq_iff] at h1
    rcases h1 with ⟨_, h'⟩ | ⟨h', _⟩
    · exact hxw h'
    · exact huw h'
  have hwx_nB : s(w, x) ∉ packEdges cfg.T := by
    intro h
    have h1 : s(w, x) ∈ triEdges ({u, w, x} : Finset V) ∩ packEdges cfg.T :=
      Finset.mem_inter.mpr ⟨by rw [hk_edges]; simp, h⟩
    rw [hinter_eq, Finset.mem_singleton, Sym2.eq_iff] at h1
    rcases h1 with ⟨h', _⟩ | ⟨_, h'⟩
    · exact huw h'.symm
    · exact hxu h'
  -- Check `k_y` and `z` are edge-disjoint!
  have hd_kz : Disjoint (triEdges ({u, w, x} : Finset V)) (triEdges z) := by
    rcases cfg.quad_W_full hz with ⟨u₀, v₀, w₀, x₀, u', p', q', a',
      _, _, _, _, _, _, _, _, _, _, _, _, ht₀, hy₀, he₀, hr₀, ht'₀, hz₀, he'₀, hpq, hw₀_nz, ha'_nu, _⟩
    -- Notice `w ∉ z` and `u ∉ z`! Wait: check directly on the 3 edges of `k_y`:
    rw [Finset.disjoint_left]
    intro e hek hez
    rw [hk_edges] at hek
    simp only [Finset.mem_insert, Finset.mem_singleton] at hek
    rcases hek with rfl | rfl | rfl
    · -- `s(u, w) ∈ triEdges z`: then `z` hits `tQ y`, impossible!
      rcases cfg.W_inter_T hz (cfg.htQ_mem y hyQ) with ⟨heq, _⟩ | ⟨_, hd⟩
      · exact cfg.htW_ne_yW z hz heq.symm
      · exact Finset.disjoint_left.mp hd hez (by rw [ht_eq, triEdges_triple huv huw hvw]; simp)
    · -- `s(u, x) ∈ triEdges z`: since `s(x, v) = rW z ∈ triEdges z` and `u ∉ {x, v}`, `z = {x, v, u}`!
      -- Then `s(u, v) ∈ triEdges z ∩ triEdges (tQ y)`, impossible!
      have hv_z : v ∈ z := by
        have h1 : cfg.rW z ∈ triEdges z := (Finset.mem_inter.mp
          (by rw [(cfg.hrW_mem z hz).1]; exact Finset.mem_singleton_self _)).1
        rw [hr_eq] at h1
        exact mem_of_mem_triEdges h1 (by simp)
      have hu_z : u ∈ z := mem_of_mem_triEdges hez (by simp)
      have huv_z : s(u, v) ∈ triEdges z := pair_mem_triEdges.mpr ⟨hu_z, hv_z, huv⟩
      rcases cfg.W_inter_T hz (cfg.htQ_mem y hyQ) with ⟨heq, _⟩ | ⟨_, hd⟩
      · exact cfg.htW_ne_yW z hz heq.symm
      · exact Finset.disjoint_left.mp hd huv_z (by rw [ht_eq, triEdges_triple huv huw hvw]; simp)
    · -- `s(w, x) ∈ triEdges z`: since `s(w, x) ∈ triEdges y`, `s(w, x) = rW z = s(x, v)`, impossible!
      have hwx_y : s(w, x) ∈ triEdges y := by
        change s(w, x) ∈ triEdges (cfg.yW z)
        rw [hy_eq, triEdges_triple hxv hxw hvw]; simp [Sym2.eq_swap]
      rcases cfg.W_inter_Q hz hyQ with ⟨_, hinter⟩ | ⟨hne, _⟩
      · have : s(w, x) ∈ ({cfg.rW z} : Finset (Sym2 V)) :=
          hinter ▸ Finset.mem_inter.mpr ⟨hez, hwx_y⟩
        rw [Finset.mem_singleton, hr_eq, Sym2.eq_iff] at this
        rcases this with ⟨h', _⟩ | ⟨h', _⟩
        · exact hxw h'.symm
        · exact hvw h'.symm
      · exact hne rfl
  -- Check `k_y` is disjoint from `packEdges (cfg.Q \ {y})`!
  have hd_kQ : Disjoint (triEdges ({u, w, x} : Finset V)) (packEdges (cfg.Q \ {y})) := by
    rw [Finset.disjoint_left]
    intro e hek heQ
    rcases mem_packEdges.mp heQ with ⟨q, hq, heq'⟩
    rcases Finset.mem_sdiff.mp hq with ⟨hqQ, hqy⟩
    have hqy_ne : q ≠ y := fun h => hqy (Finset.mem_singleton.mpr h)
    rw [hk_edges] at hek
    simp only [Finset.mem_insert, Finset.mem_singleton] at hek
    rcases hek with rfl | rfl | rfl
    · rcases cfg.Q_inter_T hqQ (cfg.htQ_mem y hyQ) with ⟨heq, _⟩ | ⟨_, hd⟩
      · exact hqy_ne (cfg.tQ_inj q hqQ y hyQ heq.symm)
      · exact Finset.disjoint_left.mp hd heq' (by rw [ht_eq, triEdges_triple huv huw hvw]; simp)
    · exact hux_nEredQ (Finset.mem_sdiff.mpr ⟨mem_packEdges.mpr ⟨q, hqQ, heq'⟩, hux_nB⟩)
    · have hwx_y : s(w, x) ∈ triEdges y := by
        change s(w, x) ∈ triEdges (cfg.yW z)
        rw [hy_eq, triEdges_triple hxv hxw hvw]; simp [Sym2.eq_swap]
      exact Finset.disjoint_left.mp (cfg.hQ_pack.2 hqQ hyQ hqy_ne) heq' hwx_y
  -- Check `z` is disjoint from `packEdges (cfg.Q \ {y})`!
  have hd_zQ : Disjoint (triEdges z) (packEdges (cfg.Q \ {y})) := by
    rw [Finset.disjoint_left]
    intro e hez heQ
    rcases mem_packEdges.mp heQ with ⟨q, hq, heq'⟩
    rcases Finset.mem_sdiff.mp hq with ⟨hqQ, hqy⟩
    have hqy_ne : q ≠ y := fun h => hqy (Finset.mem_singleton.mpr h)
    rcases cfg.W_inter_Q hz hqQ with ⟨h, _⟩ | ⟨_, hd⟩
    · exact hqy_ne h
    · exact Finset.disjoint_left.mp hd hez heq'
  -- Build `Q' = (Q \ {y}) ∪ {{u, w, x}, z}` of size `Q.card + 1`!
  let k : Finset V := {u, w, x}
  have hQ1 : IsFinPacking G (insert k (cfg.Q \ {y})) :=
    isFinPacking_insert (isFinPacking_subset cfg.hQ_pack Finset.sdiff_subset) hk_tri hd_kQ
  have hdisj_z_Q1 : Disjoint (triEdges z) (packEdges (insert k (cfg.Q \ {y}))) := by
    rw [Finset.disjoint_left]
    intro e hez he1
    rcases mem_packEdges.mp he1 with ⟨s, hs, hes⟩
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact Finset.disjoint_left.mp hd_kz hes hez
    · exact Finset.disjoint_left.mp hd_zQ hez (mem_packEdges.mpr ⟨s, hs, hes⟩)
  have hQ2 : IsFinPacking G (insert z (insert k (cfg.Q \ {y}))) :=
    isFinPacking_insert hQ1 (cfg.hW_pack.1 z hz) hdisj_z_Q1
  have hQ2_T1 : ∀ s ∈ insert z (insert k (cfg.Q \ {y})), (triEdges s ∩ packEdges cfg.T).card = 1 := by
    intro s hs
    rcases Finset.mem_insert.mp hs with h | hs
    · rw [h]; exact cfg.hW_T1 z hz
    · rcases Finset.mem_insert.mp hs with h | hs
      · rw [h]; exact hk_T1
      · exact cfg.hQ_T1 s (Finset.sdiff_subset hs)
  have hk_nmem : k ∉ cfg.Q \ {y} := not_mem_of_disjoint_packEdges hk_tri hd_kQ
  have hz_nmem : z ∉ insert k (cfg.Q \ {y}) := not_mem_of_disjoint_packEdges (cfg.hW_pack.1 z hz) hdisj_z_Q1
  have hcard : (insert z (insert k (cfg.Q \ {y}))).card = cfg.Q.card - 1 + 2 := by
    rw [Finset.card_insert_of_notMem hz_nmem, Finset.card_insert_of_notMem hk_nmem,
      Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hyQ),
      Finset.card_singleton]
  have hpos : 1 ≤ cfg.Q.card := Finset.card_pos.mpr ⟨y, hyQ⟩
  have hle := cfg.hQ_max _ hQ2 hQ2_T1
  omega

/-- The unique helper `h(t)` for `t ∈ TQ ∪ TW`: `y` if `t = tQ y`, or `z` if `t = tW z`. -/
noncomputable def helperOf (t : Finset V) : Finset V :=
  if h1 : ∃ y ∈ cfg.Q, cfg.tQ y = t then Classical.choose h1
  else if h2 : ∃ z ∈ cfg.W, cfg.tW z = t then Classical.choose h2
  else ∅

lemma helperOf_tQ {y : Finset V} (hy : y ∈ cfg.Q) : cfg.helperOf (cfg.tQ y) = y := by
  have h1 : ∃ y' ∈ cfg.Q, cfg.tQ y' = cfg.tQ y := ⟨y, hy, rfl⟩
  dsimp only [helperOf]
  simp only [h1, ↓reduceDIte]
  have hspec := Classical.choose_spec h1
  exact cfg.tQ_inj _ hspec.1 y hy hspec.2

lemma helperOf_tW {z : Finset V} (hz : z ∈ cfg.W) : cfg.helperOf (cfg.tW z) = z := by
  have h1 : ¬ ∃ y ∈ cfg.Q, cfg.tQ y = cfg.tW z := by
    rintro ⟨y, hy, heq⟩; exact cfg.tW_ne_tQ hz hy heq.symm
  have h2 : ∃ z' ∈ cfg.W, cfg.tW z' = cfg.tW z := ⟨z, hz, rfl⟩
  dsimp only [helperOf]
  simp only [h1, h2, ↓reduceDIte]
  have hspec := Classical.choose_spec h2
  exact cfg.tW_inj _ hspec.1 z hz hspec.2

lemma helperOf_isNClique {t : Finset V} (ht : t ∈ cfg.TQ ∪ cfg.TW) :
    G.IsNClique 3 (cfg.helperOf t) := by
  rcases Finset.mem_union.mp ht with ht | ht
  · rcases Finset.mem_image.mp ht with ⟨y, hy, rfl⟩
    rw [cfg.helperOf_tQ hy]; exact cfg.hQ_pack.1 y hy
  · rcases Finset.mem_image.mp ht with ⟨z, hz, rfl⟩
    rw [cfg.helperOf_tW hz]; exact cfg.hW_pack.1 z hz

lemma helperOf_T1 {t : Finset V} (ht : t ∈ cfg.TQ ∪ cfg.TW) :
    (triEdges (cfg.helperOf t) ∩ packEdges cfg.T).card = 1 := by
  rcases Finset.mem_union.mp ht with ht | ht
  · rcases Finset.mem_image.mp ht with ⟨y, hy, rfl⟩
    rw [cfg.helperOf_tQ hy]; exact cfg.hQ_T1 y hy
  · rcases Finset.mem_image.mp ht with ⟨z, hz, rfl⟩
    rw [cfg.helperOf_tW hz]; exact cfg.hW_T1 z hz

lemma helperOf_inter_T {t : Finset V} (ht : t ∈ cfg.TQ ∪ cfg.TW) {s : Finset V} (hs : s ∈ cfg.T) :
    s ≠ t → Disjoint (triEdges (cfg.helperOf t)) (triEdges s) := by
  intro hne
  rcases Finset.mem_union.mp ht with ht | ht
  · rcases Finset.mem_image.mp ht with ⟨y, hy, rfl⟩
    rw [cfg.helperOf_tQ hy]
    rcases cfg.Q_inter_T hy hs with ⟨rfl, _⟩ | ⟨_, hd⟩
    · exact absurd rfl hne
    · exact hd
  · rcases Finset.mem_image.mp ht with ⟨z, hz, rfl⟩
    rw [cfg.helperOf_tW hz]
    rcases cfg.W_inter_T hz hs with ⟨rfl, _⟩ | ⟨_, hd⟩
    · exact absurd rfl hne
    · exact hd

lemma helperOf_quad {t : Finset V} (ht : t ∈ cfg.TQ ∪ cfg.TW) :
    ∃ u v w x : V, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ x ≠ u ∧ x ≠ v ∧ x ≠ w ∧
      t = {u, v, w} ∧ cfg.helperOf t = {x, v, w} ∧
      triEdges t ∩ triEdges (cfg.helperOf t) = {s(v, w)} ∧
      s(v, w) ∈ cfg.Q.image cfg.eQ ∪ cfg.W.image cfg.eW := by
  rcases Finset.mem_union.mp ht with ht | ht
  · rcases Finset.mem_image.mp ht with ⟨y, hy, rfl⟩
    rw [cfg.helperOf_tQ hy]
    rcases cfg.quad_Q hy with ⟨u, v, w, x, huv, huw, hvw, hxu, hxv, hxw, ht_eq, hy_eq, he_eq⟩
    refine ⟨u, v, w, x, huv, huw, hvw, hxu, hxv, hxw, ht_eq, hy_eq, ?_, ?_⟩
    · rcases cfg.Q_inter_T hy (cfg.htQ_mem y hy) with ⟨_, hinter⟩ | ⟨hne, _⟩
      · rw [Finset.inter_comm, hinter, he_eq]
      · exact absurd rfl hne
    · exact Finset.mem_union_left _ (he_eq ▸ Finset.mem_image_of_mem cfg.eQ hy)
  · rcases Finset.mem_image.mp ht with ⟨z, hz, rfl⟩
    rw [cfg.helperOf_tW hz]
    rcases cfg.quad_W_local hz with ⟨u', q', a', p', huq, hua, hqa, hpu, hpq, hpa, ht_eq, hz_eq, he_eq⟩
    refine ⟨u', q', a', p', huq, hua, hqa, hpu, hpq, hpa, ht_eq, hz_eq, ?_, ?_⟩
    · rcases cfg.W_inter_T hz (cfg.htW_mem z hz) with ⟨_, hinter⟩ | ⟨hne, _⟩
      · rw [Finset.inter_comm, hinter, he_eq]
      · exact absurd rfl hne
    · exact Finset.mem_union_right _ (he_eq ▸ Finset.mem_image_of_mem cfg.eW hz)

/-- Two helpers `helperOf t₁, helperOf t₂` for distinct `t₁, t₂ ∈ TQ ∪ TW` can share an edge
ONLY when `{t₁, t₂} = {tQ (yW z), tW z}` for some `z ∈ W`! -/
lemma helperOf_not_disjoint_iff {t₁ t₂ : Finset V}
    (ht1 : t₁ ∈ cfg.TQ ∪ cfg.TW) (ht2 : t₂ ∈ cfg.TQ ∪ cfg.TW) (hne : t₁ ≠ t₂)
    (hnd : ¬ Disjoint (triEdges (cfg.helperOf t₁)) (triEdges (cfg.helperOf t₂))) :
    ∃ z ∈ cfg.W, (t₁ = cfg.tQ (cfg.yW z) ∧ t₂ = cfg.tW z) ∨
      (t₁ = cfg.tW z ∧ t₂ = cfg.tQ (cfg.yW z)) := by
  rcases Finset.mem_union.mp ht1 with h1 | h1 <;> rcases Finset.mem_union.mp ht2 with h2 | h2
  · rcases Finset.mem_image.mp h1 with ⟨y₁, hy1, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨y₂, hy2, rfl⟩
    rw [cfg.helperOf_tQ hy1, cfg.helperOf_tQ hy2] at hnd
    have hyne : y₁ ≠ y₂ := fun h => hne (by rw [h])
    exact absurd (cfg.hQ_pack.2 hy1 hy2 hyne) hnd
  · rcases Finset.mem_image.mp h1 with ⟨y, hy, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨z, hz, rfl⟩
    rw [cfg.helperOf_tQ hy, cfg.helperOf_tW hz] at hnd
    rcases cfg.W_inter_Q hz hy with ⟨rfl, _⟩ | ⟨_, hd⟩
    · exact ⟨z, hz, Or.inl ⟨rfl, rfl⟩⟩
    · exact absurd hd.symm hnd
  · rcases Finset.mem_image.mp h1 with ⟨z, hz, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨y, hy, rfl⟩
    rw [cfg.helperOf_tW hz, cfg.helperOf_tQ hy] at hnd
    rcases cfg.W_inter_Q hz hy with ⟨rfl, _⟩ | ⟨_, hd⟩
    · exact ⟨z, hz, Or.inr ⟨rfl, rfl⟩⟩
    · exact absurd hd hnd
  · rcases Finset.mem_image.mp h1 with ⟨z₁, hz1, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨z₂, hz2, rfl⟩
    rw [cfg.helperOf_tW hz1, cfg.helperOf_tW hz2] at hnd
    have hzne : z₁ ≠ z₂ := fun h => hne (by rw [h])
    exact absurd (cfg.hW_pack.2 hz1 hz2 hzne) hnd

/-- Reusable `W₁`-closure geometric lemma (used in both B2 and B3c):
If `z₁ ∈ W` has `y₁ = yW z₁`, and `{(t_a, h_a), (t_b, h_b)} = {(tQ y₁, y₁), (tW z₁, z₁)}`,
and the opposite edge `f_a` of `(t_a, h_a)` belongs to `triEdges t_b \ triEdges h_b`,
then the opposite edge of `(tW z₁, z₁)` belongs to `triEdges (tQ y₁)`! -/
lemma paired_oppEdge_in_tQ {z₁ : Finset V} (hz1 : z₁ ∈ cfg.W)
    {t_a t_b : Finset V} {f_a : Sym2 V}
    (hpair : (t_a = cfg.tQ (cfg.yW z₁) ∧ t_b = cfg.tW z₁) ∨
             (t_a = cfg.tW z₁ ∧ t_b = cfg.tQ (cfg.yW z₁)))
    (hfa_opp : f_a ∈ oppEdgeSet t_a (cfg.helperOf t_a))
    (hfa_tb : f_a ∈ triEdges t_b) (hfa_nhb : f_a ∉ triEdges (cfg.helperOf t_b)) :
    ∃ f' ∈ oppEdgeSet (cfg.tW z₁) z₁, f' ∈ triEdges (cfg.tQ (cfg.yW z₁)) := by
  have hy1Q : cfg.yW z₁ ∈ cfg.Q := cfg.hyW_mem z₁ hz1
  rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- `t_a = tQ y₁`, `t_b = tW z₁`: `f_a = s(U, X) ∈ triEdges (tW z₁) \ triEdges z₁`
    rcases cfg.quad_W_full hz1 with ⟨U, V₀, W₀, X, u', p', q', a',
      hUV, hUW, hVW, hXU, hXV, hXW, hu'q', hu'a', hq'a', hp'u', hp'q', hp'a',
      ht_eq, hy_eq, _, hr_eq, ht'_eq, hz_eq, he'_eq, hpq, _, _, _⟩
    rw [cfg.helperOf_tQ hy1Q, ht_eq, hy_eq, oppEdgeSet_quad hUV hUW hXU hXV hXW,
      Finset.mem_singleton] at hfa_opp
    subst hfa_opp
    rw [cfg.helperOf_tW hz1] at hfa_nhb
    -- `s(U, X) ∈ triEdges (tW z₁)` and `s(U, X) ∉ triEdges z₁`!
    -- Since `rW z₁ = s(X, V₀) ∈ triEdges z₁`, we have `X ∈ {p', q'} ⊆ z₁`, and `V₀ ∈ {p', q'} ⊆ z₁`.
    have hU_t' : U ∈ cfg.tW z₁ := mem_of_mem_triEdges hfa_tb (by simp)
    have hX_t' : X ∈ cfg.tW z₁ := mem_of_mem_triEdges hfa_tb (by simp)
    -- `U ∉ z₁` (since `X ∈ z₁` and `s(U, X) ∉ triEdges z₁`, and `U ≠ X`!)
    have hX_z1 : X ∈ z₁ := by
      rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [hz_eq] <;> simp
    have hU_nz1 : U ∉ z₁ := fun hU_z1 =>
      hfa_nhb (pair_mem_triEdges.mpr ⟨hU_z1, hX_z1, hXU.symm⟩)
    -- Since `U ∈ tW z₁ = {u', q', a'}` and `U ∉ z₁ = {p', q', a'}`, `U = u'`!
    have hU_eq_u' : U = u' := by
      rw [ht'_eq] at hU_t'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hU_t'
      rcases hU_t' with rfl | rfl | rfl
      · rfl
      · exfalso; exact hU_nz1 (by rw [hz_eq]; simp)
      · exfalso; exact hU_nz1 (by rw [hz_eq]; simp)
    -- Also `X ∈ tW z₁ = {u', q', a'}` and `X ≠ u'` (since `U = u'` and `X ≠ U`), and `X ∈ {p', q'}`!
    -- Since `p' ≠ q'` and `p' ≠ a'` and `p' ≠ u'`, `p' ∉ tW z₁`, so `X ≠ p'`, hence `p' = V₀` and `q' = X`!
    have hp'_eq_V0 : p' = V₀ := by
      rcases hpq with ⟨hpx, hqv⟩ | ⟨hpv, hqx⟩
      · exfalso
        rw [hpx] at hp'u' hp'q' hp'a'
        rw [ht'_eq] at hX_t'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hX_t'
        rcases hX_t' with h | h | h
        · exact hp'u' h
        · exact hp'q' h
        · exact hp'a' h
      · exact hpv
    -- Now `oppEdgeSet (tW z₁) z₁ = {s(u', p')} = {s(U, V₀)} ⊆ triEdges (tQ y₁)`!
    refine ⟨s(u', p'), ?_, ?_⟩
    · rw [ht'_eq, hz_eq, oppEdgeSet_quad hu'q' hu'a' hp'u' hp'q' hp'a']
      exact Finset.mem_singleton_self _
    · rw [← hU_eq_u', hp'_eq_V0, ht_eq, triEdges_triple hUV hUW hVW]; simp
  · -- `t_a = tW z₁`, `t_b = tQ y₁`: directly `f_a ∈ oppEdgeSet (tW z₁) z₁` and `f_a ∈ triEdges (tQ y₁)`!
    rw [cfg.helperOf_tW hz1] at hfa_opp
    exact ⟨f_a, hfa_opp, hfa_tb⟩

/-- Helper: if `e ∈ triEdges t` (`t ∈ T`) and `e ∉ C1` where `C1` covers `T \ (TQ ∪ TW)` and all
shared blue edges `eQ, eW`, then `t ∈ TQ ∪ TW` and `e ∉ triEdges (helperOf t)`. -/
lemma mem_TQ_TW_and_not_helper_of_not_C1 {C1 : Finset (Sym2 V)}
    (hC1_base : packEdges (cfg.T \ (cfg.TQ ∪ cfg.TW)) ∪ cfg.Q.image cfg.eQ ∪ cfg.W.image cfg.eW ⊆ C1)
    {t : Finset V} (htT : t ∈ cfg.T) {e : Sym2 V} (het : e ∈ triEdges t) (he_nC1 : e ∉ C1) :
    t ∈ cfg.TQ ∪ cfg.TW ∧ e ∉ triEdges (cfg.helperOf t) := by
  have ht_mem : t ∈ cfg.TQ ∪ cfg.TW := by
    by_contra hnt
    exact he_nC1 (hC1_base (Finset.mem_union_left _ (Finset.mem_union_left _
      (mem_packEdges.mpr ⟨t, Finset.mem_sdiff.mpr ⟨htT, hnt⟩, het⟩))))
  refine ⟨ht_mem, fun heh => ?_⟩
  rcases cfg.helperOf_quad ht_mem with ⟨u, v, w, x, _, _, _, _, _, _, _, _, hinter, hvw_base⟩
  have h1 : e ∈ ({s(v, w)} : Finset (Sym2 V)) := hinter ▸ Finset.mem_inter.mpr ⟨het, heh⟩
  rw [Finset.mem_singleton] at h1
  subst h1
  rcases Finset.mem_union.mp hvw_base with h | h
  · exact he_nC1 (hC1_base (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
  · exact he_nC1 (hC1_base (Finset.mem_union_right _ h))

/-- Key geometric lemma for `z ∈ W \ W1`: `u, w ∉ tW z`, so `s(u, w)` and `A(tW z)` are vertex-disjoint,
and any `C1`-avoiding triangle `m` hitting both `tQ (yW z)` and `tW z` forces `s(u, v) ∈ triEdges m`,
`p' = x`, `q' = v`, and `m = {u, v, u'}`! -/
lemma B1_disjoint_uw_tW {W1 : Finset (Finset V)} {C1 : Finset (Sym2 V)}
    (hC1_base : packEdges (cfg.T \ (cfg.TQ ∪ cfg.TW)) ∪ cfg.Q.image cfg.eQ ∪ cfg.W.image cfg.eW ⊆ C1)
    (hW1_max : ∀ z ∈ cfg.W \ W1, ∃ f' ∈ oppEdgeSet (cfg.tW z) z,
      f' ∈ G.edgeSet ∧ f' ∉ C1 ∧ f' ∉ triEdges (cfg.tQ (cfg.yW z)))
    {z : Finset V} (hz_sdiff : z ∈ cfg.W \ W1)
    {u v w x u' p' q' a' : V}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (hxu : x ≠ u) (hxv : x ≠ v) (hxw : x ≠ w)
    (hu'q' : u' ≠ q') (hu'a' : u' ≠ a') (hq'a' : q' ≠ a')
    (hp'u' : p' ≠ u') (hp'q' : p' ≠ q') (hp'a' : p' ≠ a')
    (ht_eq : cfg.tQ (cfg.yW z) = {u, v, w}) (hy_eq : cfg.yW z = {x, v, w})
    (he_eq : cfg.eQ (cfg.yW z) = s(v, w))
    (ht'_eq : cfg.tW z = {u', q', a'}) (hz_eq : z = {p', q', a'}) (he'_eq : cfg.eW z = s(q', a'))
    (hpq : (p' = x ∧ q' = v) ∨ (p' = v ∧ q' = x))
    (hw_nz : w ∉ z) (ha'_nu : a' ≠ u) (ha'_nw : a' ≠ w) :
    u' ≠ w ∧ u' ≠ u ∧ s(u', p') ∈ G.edgeSet ∧ s(u', p') ∉ C1 ∧
    (∀ m : Finset V, G.IsNClique 3 m → (∀ e ∈ triEdges m, e ∉ C1) →
      s(u, w) ∈ triEdges m → Disjoint (triEdges m) (triEdges (cfg.tW z))) ∧
    (∀ m : Finset V, G.IsNClique 3 m → (∀ e ∈ triEdges m, e ∉ C1) →
      ¬ Disjoint (triEdges m) (triEdges (cfg.tQ (cfg.yW z))) →
      ¬ Disjoint (triEdges m) (triEdges (cfg.tW z)) →
      s(u, v) ∈ triEdges m ∧ p' = x ∧ q' = v ∧ m = {u, v, u'}) := by
  have hzW : z ∈ cfg.W := (Finset.mem_sdiff.mp hz_sdiff).1
  have hyQ : cfg.yW z ∈ cfg.Q := cfg.hyW_mem z hzW
  -- Extract `f' = s(u', p') ∈ G.edgeSet`, `∉ C1`, `∉ triEdges t`
  rcases hW1_max z hz_sdiff with ⟨f', hf'_opp, hf'_G, hf'_nC1, hf'_nt⟩
  rw [ht'_eq, hz_eq, oppEdgeSet_quad hu'q' hu'a' hp'u' hp'q' hp'a', Finset.mem_singleton] at hf'_opp
  subst hf'_opp
  have hu'_ne_w : u' ≠ w := by
    intro h; subst h
    rcases hpq with ⟨hpx, hqv⟩ | ⟨hpv, hqx⟩
    · -- `t' = {u', v, a'}` and `t = {u, v, u'}` share edge `s(v, u')`!
      have h1 : s(v, u') ∈ triEdges (cfg.tQ (cfg.yW z)) := by
        rw [ht_eq, triEdges_triple huv huw hvw]; simp
      have h2 : s(v, u') ∈ triEdges (cfg.tW z) := by
        rw [ht'_eq, hqv, triEdges_triple (hqv ▸ hu'q') hu'a' (hqv ▸ hq'a')]; simp [Sym2.eq_swap]
      exact Finset.disjoint_left.mp
        (cfg.hT_pack.2 (cfg.htQ_mem _ hyQ) (cfg.htW_mem z hzW) (Ne.symm (cfg.htW_ne_yW z hzW))) h1 h2
    · -- `s(u', v) = eQ (yW z) ∈ C1`, contradicting `s(u', p') ∉ C1`!
      have h1 : s(u', p') = cfg.eQ (cfg.yW z) := by rw [hpv, he_eq, Sym2.eq_swap]
      exact hf'_nC1 (hC1_base (Finset.mem_union_left _ (Finset.mem_union_right _
        (h1 ▸ Finset.mem_image_of_mem cfg.eQ hyQ))))
  have hu'_ne_u : u' ≠ u := by
    intro h; subst h
    rcases hpq with ⟨hpx, hqv⟩ | ⟨hpv, hqx⟩
    · -- `t' = {u', v, a'}` and `t = {u', v, w}` share edge `s(u', v)`!
      have h1 : s(u', v) ∈ triEdges (cfg.tQ (cfg.yW z)) := by
        rw [ht_eq, triEdges_triple huv huw hvw]; simp
      have h2 : s(u', v) ∈ triEdges (cfg.tW z) := by
        rw [ht'_eq, hqv, triEdges_triple (hqv ▸ hu'q') hu'a' (hqv ▸ hq'a')]; simp
      exact Finset.disjoint_left.mp
        (cfg.hT_pack.2 (cfg.htQ_mem _ hyQ) (cfg.htW_mem z hzW) (Ne.symm (cfg.htW_ne_yW z hzW))) h1 h2
    · -- `s(u', v) ∈ triEdges t`, contradicting `s(u', p') ∉ triEdges t`!
      exact hf'_nt (by rw [hpv, ht_eq, triEdges_triple huv huw hvw]; simp)
  have hu_nt' : u ∉ cfg.tW z := by
    rw [ht'_eq]; simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h)
    · exact hu'_ne_u h.symm
    · rcases hpq with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact huv h
      · exact hxu h.symm
    · exact ha'_nu h.symm
  have hw_nt' : w ∉ cfg.tW z := by
    rw [ht'_eq]; simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h)
    · exact hu'_ne_w h.symm
    · rcases hpq with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact hvw h.symm
      · exact hxw h.symm
    · exact ha'_nw h.symm
  have hno_uw_Ap : ∀ m : Finset V, G.IsNClique 3 m → (∀ e ∈ triEdges m, e ∉ C1) →
      s(u, w) ∈ triEdges m → Disjoint (triEdges m) (triEdges (cfg.tW z)) := by
    intro m hm hm_nC1 huw_m
    rw [Finset.disjoint_left]
    intro e hem het'
    have hu_m : u ∈ m := mem_of_mem_triEdges huw_m (by simp)
    have hw_m : w ∈ m := mem_of_mem_triEdges huw_m (by simp)
    rcases mem_triEdges.mp het' with ⟨c, hct', d, hdt', hcd, rfl⟩
    have hc_m : c ∈ m := mem_of_mem_triEdges hem (by simp)
    have hd_m : d ∈ m := mem_of_mem_triEdges hem (by simp)
    have hcu : c ≠ u := fun h => hu_nt' (h ▸ hct')
    have hcw : c ≠ w := fun h => hw_nt' (h ▸ hct')
    have hdu : d ≠ u := fun h => hu_nt' (h ▸ hdt')
    have hdw : d ≠ w := fun h => hw_nt' (h ▸ hdt')
    have hsub4 : ({u, w, c, d} : Finset V) ⊆ m := by
      intro b hb; simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl | rfl | rfl <;> assumption
    have hc4 : ({u, w, c, d} : Finset V).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [huw, hcu.symm, hdu.symm]),
          Finset.card_insert_of_notMem (by simp [hcw.symm, hdw.symm]),
          Finset.card_pair hcd]
    have hle : ({u, w, c, d} : Finset V).card ≤ m.card := Finset.card_le_card hsub4
    have hm3 : m.card = 3 := hm.2
    omega
  refine ⟨hu'_ne_w, hu'_ne_u, hf'_G, hf'_nC1, hno_uw_Ap, ?_⟩
  intro m hm hm_nC1 hnd_t hnd_t'
  -- `m` hits `t` in an edge `e1 ∈ triEdges t`, and `e1 ≠ s(v, w) = eQ (yW z) ∈ C1`,
  -- and `e1 ≠ s(u, w)` (by `hno_uw_Ap`!), so `e1 = s(u, v)`!
  rw [Finset.not_disjoint_iff] at hnd_t hnd_t'
  rcases hnd_t with ⟨e1, he1m, he1t⟩
  rcases hnd_t' with ⟨e2, he2m, he2t'⟩
  have he1_eq : e1 = s(u, v) := by
    rw [ht_eq, triEdges_triple huv huw hvw] at he1t
    simp only [Finset.mem_insert, Finset.mem_singleton] at he1t
    rcases he1t with rfl | rfl | rfl
    · rfl
    · exfalso
      exact Finset.disjoint_left.mp (hno_uw_Ap m hm hm_nC1 he1m) he2m he2t'
    · exfalso
      exact hm_nC1 _ he1m (hC1_base (Finset.mem_union_left _ (Finset.mem_union_right _
        (he_eq ▸ Finset.mem_image_of_mem cfg.eQ hyQ))))
  subst he1_eq
  -- `e2 ∈ triEdges t'`, and `e2 ≠ eW z = s(q', a') ∈ C1`, so `e2 ∈ {s(u', q'), s(u', a')}`!
  have he2_or : e2 = s(u', q') ∨ e2 = s(u', a') := by
    rw [ht'_eq, triEdges_triple hu'q' hu'a' hq'a'] at he2t'
    simp only [Finset.mem_insert, Finset.mem_singleton] at he2t'
    rcases he2t' with rfl | rfl | rfl
    · left; rfl
    · right; rfl
    · exfalso
      exact hm_nC1 _ he2m (hC1_base (Finset.mem_union_right _
        (he'_eq ▸ Finset.mem_image_of_mem cfg.eW hzW)))
  have hu_m : u ∈ m := mem_of_mem_triEdges he1m (by simp)
  have hv_m : v ∈ m := mem_of_mem_triEdges he1m (by simp)
  have hu'_m : u' ∈ m := by
    rcases he2_or with rfl | rfl <;> exact mem_of_mem_triEdges he2m (by simp)
  -- Since `u, v, u' ∈ m` and `m.card = 3`, `u ≠ v`, `u' ≠ u`: check `u' ≠ v`!
  have hu'_ne_v : u' ≠ v := by
    rcases hpq with ⟨_, rfl⟩ | ⟨rfl, _⟩
    · exact hu'q'
    · exact hp'u'.symm
  have hm_eq : m = {u, v, u'} := by
    have hsub : ({u, v, u'} : Finset V) ⊆ m := by
      intro b hb; simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl | rfl <;> assumption
    have hc3 : ({u, v, u'} : Finset V).card = 3 :=
      Finset.card_eq_three.mpr ⟨u, v, u', huv, hu'_ne_u.symm, hu'_ne_v.symm, rfl⟩
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [hm.2, hc3])).symm
  -- The other endpoint of `e2` (`q'` or `a'`) must lie in `m = {u, v, u'}`, hence must equal `v`!
  have hv_eq_q' : v = q' := by
    rcases he2_or with rfl | rfl
    · have hq'_m : q' ∈ ({u, v, u'} : Finset V) := hm_eq ▸ mem_of_mem_triEdges he2m (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq'_m
      rcases hq'_m with h | h | h
      · exfalso; exact hu_nt' (by rw [ht'_eq, ← h]; simp)
      · exact h.symm
      · exfalso; exact hu'q' h.symm
    · have ha'_m : a' ∈ ({u, v, u'} : Finset V) := hm_eq ▸ mem_of_mem_triEdges he2m (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha'_m
      rcases ha'_m with h | h | h
      · exfalso; exact ha'_nu h
      · exfalso
        rcases hpq with ⟨_, rfl⟩ | ⟨rfl, _⟩
        · exact hq'a' h.symm
        · exact hp'a' h.symm
      · exfalso; exact hu'a' h.symm
  have hpq' : p' = x ∧ q' = v := by
    rcases hpq with ⟨hpx, hqv⟩ | ⟨hpv, hqx⟩
    · exact ⟨hpx, hqv⟩
    · exfalso; rw [← hpv] at hv_eq_q'; exact hp'q' hv_eq_q'
  exact ⟨he1m, hpq'.1, hpq'.2, hm_eq⟩

/-- For any `t₀ ∈ (TQ ∪ TW) \ {t, t'}` in Case B, `helperOf t₀` is disjoint from `y`,
and can only meet `g' ∪ m` inside `{s(u', x), s(u, u')}`! -/
lemma B1_helper_disj_ygm {z : Finset V} (hzW : z ∈ cfg.W)
    {u v w x u' a' : V}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (hxv : x ≠ v)
    (hu'v : u' ≠ v) (hu'a' : u' ≠ a') (hva' : v ≠ a') (hxu' : x ≠ u') (hxa' : x ≠ a')
    (hu'u : u' ≠ u)
    (ht_eq : cfg.tQ (cfg.yW z) = {u, v, w})
    (hr_eq : cfg.rW z = s(x, v))
    (ht'_eq : cfg.tW z = {u', v, a'}) (hz_eq : z = {x, v, a'}) (he'_eq : cfg.eW z = s(v, a'))
    {t₀ : Finset V} (ht0_mem : t₀ ∈ cfg.TQ ∪ cfg.TW)
    (ht0_nt : t₀ ≠ cfg.tQ (cfg.yW z)) (ht0_nt' : t₀ ≠ cfg.tW z) :
    Disjoint (triEdges (cfg.helperOf t₀)) (triEdges (cfg.yW z)) ∧
    s(x, a') ∉ triEdges (cfg.helperOf t₀) ∧
    (∀ e ∈ triEdges (cfg.helperOf t₀),
      e ∈ triEdges ({u', x, a'} : Finset V) ∪ triEdges ({u, v, u'} : Finset V) →
      e = s(u', x) ∨ e = s(u, u')) := by
  have hyQ : cfg.yW z ∈ cfg.Q := cfg.hyW_mem z hzW
  have hxa'_nEredQ : s(x, a') ∉ cfg.EredQ := by
    intro h
    have h1 : s(x, a') ∈ triEdges z ∩ (packEdges cfg.Q \ packEdges cfg.T) :=
      Finset.mem_inter.mpr ⟨by rw [hz_eq, triEdges_triple hxv hxa' hva']; simp, h⟩
    rw [(cfg.hrW_mem z hzW).1, Finset.mem_singleton, hr_eq, Sym2.eq_iff] at h1
    rcases h1 with ⟨_, h'⟩ | ⟨h', _⟩
    · exact hva' h'.symm
    · exact hxv h'
  have hxa'_nB : s(x, a') ∉ packEdges cfg.T := by
    intro h
    have h1 : s(x, a') ∈ triEdges z ∩ packEdges cfg.T :=
      Finset.mem_inter.mpr ⟨by rw [hz_eq, triEdges_triple hxv hxa' hva']; simp, h⟩
    rw [(cfg.heW_mem z hzW).1, Finset.mem_singleton, he'_eq, Sym2.eq_iff] at h1
    rcases h1 with ⟨h', _⟩ | ⟨h', _⟩
    · exact hxv h'
    · exact hxa' h'
  have hd_y : Disjoint (triEdges (cfg.helperOf t₀)) (triEdges (cfg.yW z)) := by
    rcases Finset.mem_union.mp ht0_mem with h0 | h0
    · rcases Finset.mem_image.mp h0 with ⟨y₀, hy0, rfl⟩
      rw [cfg.helperOf_tQ hy0]
      have hne : y₀ ≠ cfg.yW z := fun h => ht0_nt (by rw [h])
      exact cfg.hQ_pack.2 hy0 hyQ hne
    · rcases Finset.mem_image.mp h0 with ⟨z₀, hz0, rfl⟩
      rw [cfg.helperOf_tW hz0]
      have hzne : z₀ ≠ z := fun h => ht0_nt' (by rw [h])
      have hyne : cfg.yW z₀ ≠ cfg.yW z := fun h => hzne (cfg.yW_inj z₀ hz0 z hzW h)
      rcases cfg.W_inter_Q hz0 hyQ with ⟨heq, _⟩ | ⟨_, hd⟩
      · exact absurd heq.symm hyne
      · exact hd
  have hxa'_nh0 : s(x, a') ∉ triEdges (cfg.helperOf t₀) := by
    rcases Finset.mem_union.mp ht0_mem with h0 | h0
    · rcases Finset.mem_image.mp h0 with ⟨y₀, hy0, rfl⟩
      rw [cfg.helperOf_tQ hy0]
      intro h
      exact hxa'_nEredQ (Finset.mem_sdiff.mpr ⟨mem_packEdges.mpr ⟨y₀, hy0, h⟩, hxa'_nB⟩)
    · rcases Finset.mem_image.mp h0 with ⟨z₀, hz0, rfl⟩
      rw [cfg.helperOf_tW hz0]
      have hzne : z₀ ≠ z := fun h => ht0_nt' (by rw [h])
      intro h
      exact Finset.disjoint_left.mp (cfg.hW_pack.2 hz0 hzW hzne) h
        (by rw [hz_eq, triEdges_triple hxv hxa' hva']; simp)
  refine ⟨hd_y, hxa'_nh0, ?_⟩
  intro e heh0 hegm
  rw [triEdges_triple hxu'.symm hu'a' hxa', triEdges_triple huv hu'u.symm hu'v.symm] at hegm
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hegm
  rcases hegm with (rfl | rfl | rfl) | (rfl | rfl | rfl)
  · left; rfl
  · exfalso
    exact Finset.disjoint_left.mp (cfg.helperOf_inter_T ht0_mem (cfg.htW_mem z hzW) ht0_nt'.symm)
      heh0 (by rw [ht'_eq, triEdges_triple hu'v hu'a' hva']; simp)
  · exfalso; exact hxa'_nh0 heh0
  · exfalso
    exact Finset.disjoint_left.mp (cfg.helperOf_inter_T ht0_mem (cfg.htQ_mem _ hyQ) ht0_nt.symm)
      heh0 (by rw [ht_eq, triEdges_triple huv huw hvw]; simp)
  · right; rfl
  · exfalso
    exact Finset.disjoint_left.mp (cfg.helperOf_inter_T ht0_mem (cfg.htW_mem z hzW) ht0_nt'.symm)
      heh0 (by rw [ht'_eq, triEdges_triple hu'v hu'a' hva']; simp [Sym2.eq_swap])

/-- Case B2 of `bound_B1`: when `{e₁, e₂} = {s(u', x), s(u, u')}` has `e₁ ∈ triEdges t₁`
(`t₁ ∈ T \ {t, t'}`) and `e₂ ∉ packEdges T`. Handles both symmetric cases in one proof! -/
lemma B1_caseB_one_hit {W1 : Finset (Finset V)} {C1 : Finset (Sym2 V)}
    (hC1_base : packEdges (cfg.T \ (cfg.TQ ∪ cfg.TW)) ∪ cfg.Q.image cfg.eQ ∪ cfg.W.image cfg.eW ⊆ C1)
    (hC1_W1 : ∀ z' ∈ W1, triEdges (cfg.tQ (cfg.yW z')) ⊆ C1)
    (hW1_max : ∀ z' ∈ cfg.W \ W1, ∃ f' ∈ oppEdgeSet (cfg.tW z') z',
      f' ∈ G.edgeSet ∧ f' ∉ C1 ∧ f' ∉ triEdges (cfg.tQ (cfg.yW z')))
    {z : Finset V} (hzW : z ∈ cfg.W)
    {u v w x u' a' : V}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (hxu : x ≠ u) (hxv : x ≠ v) (hxw : x ≠ w)
    (hu'v : u' ≠ v) (hu'a' : u' ≠ a') (hva' : v ≠ a') (hxu' : x ≠ u') (hxa' : x ≠ a')
    (hu'u : u' ≠ u) (hu'w : u' ≠ w) (ha'_nu : a' ≠ u) (ha'_nw : a' ≠ w)
    (ht_eq : cfg.tQ (cfg.yW z) = {u, v, w}) (hy_eq : cfg.yW z = {x, v, w})
    (hr_eq : cfg.rW z = s(x, v))
    (ht'_eq : cfg.tW z = {u', v, a'}) (hz_eq : z = {x, v, a'}) (he'_eq : cfg.eW z = s(v, a'))
    (hm_tri : G.IsNClique 3 ({u, v, u'} : Finset V))
    (hg'_tri : G.IsNClique 3 ({u', x, a'} : Finset V))
    (heg_nC1 : s(u', x) ∉ C1) (hem_nC1 : s(u, u') ∉ C1)
    (hfy_G : s(u, x) ∈ G.edgeSet) (hfy_nC1 : s(u, x) ∉ C1)
    {e₁ e₂ : Sym2 V} (he12 : (e₁ = s(u', x) ∧ e₂ = s(u, u')) ∨ (e₁ = s(u, u') ∧ e₂ = s(u', x)))
    {t₁ : Finset V} (ht1T : t₁ ∈ cfg.T)
    (ht1_nt : t₁ ≠ cfg.tQ (cfg.yW z)) (ht1_nt' : t₁ ≠ cfg.tW z)
    (he1_t1 : e₁ ∈ triEdges t₁) (he2_nB : e₂ ∉ packEdges cfg.T) : False := by
  let t := cfg.tQ (cfg.yW z)
  let y := cfg.yW z
  let t' := cfg.tW z
  let m : Finset V := {u, v, u'}
  let g' : Finset V := {u', x, a'}
  have hyQ : y ∈ cfg.Q := cfg.hyW_mem z hzW
  have htT : t ∈ cfg.T := cfg.htQ_mem y hyQ
  have ht'T : t' ∈ cfg.T := cfg.htW_mem z hzW
  have ht_ne_t' : t ≠ t' := (cfg.htW_ne_yW z hzW).symm
  -- Pairwise edge-disjointness of `y, g', m`
  have ht_eqL : t = {u, v, w} := ht_eq
  have hy_eqL : y = {x, v, w} := hy_eq
  have ht'_eqL : t' = {u', v, a'} := ht'_eq
  have hd_yg' : Disjoint (triEdges y) (triEdges g') := by
    rw [disjoint_triEdges_iff, hy_eqL]
    have hsub : ({x, v, w} : Finset V) ∩ g' ⊆ {x} := by
      intro c hc; rw [Finset.mem_inter] at hc
      simp only [g', Finset.mem_insert, Finset.mem_singleton] at hc ⊢
      rcases hc.1 with rfl | rfl | rfl <;> rcases hc.2 with h | h | h
      · rfl
      · rfl
      · rfl
      · exact absurd h.symm hu'v
      · exact absurd h.symm hxv
      · exact absurd h hva'
      · exact absurd h.symm hu'w
      · exact absurd h.symm hxw
      · exact absurd h.symm ha'_nw
    exact (Finset.card_le_card hsub).trans (by rw [Finset.card_singleton])
  have hd_ym : Disjoint (triEdges y) (triEdges m) := by
    rw [disjoint_triEdges_iff, hy_eqL]
    have hsub : ({x, v, w} : Finset V) ∩ m ⊆ {v} := by
      intro c hc; rw [Finset.mem_inter] at hc
      simp only [m, Finset.mem_insert, Finset.mem_singleton] at hc ⊢
      rcases hc.1 with rfl | rfl | rfl <;> rcases hc.2 with h | h | h
      · exact absurd h hxu
      · exact absurd h hxv
      · exact absurd h hxu'
      · exact absurd h.symm huv
      · rfl
      · exact absurd h.symm hu'v
      · exact absurd h.symm huw
      · exact absurd h.symm hvw
      · exact absurd h.symm hu'w
    exact (Finset.card_le_card hsub).trans (by rw [Finset.card_singleton])
  have hd_g'm : Disjoint (triEdges g') (triEdges m) := by
    rw [disjoint_triEdges_iff]
    have hsub : g' ∩ m ⊆ {u'} := by
      intro c hc; rw [Finset.mem_inter] at hc
      simp only [g', m, Finset.mem_insert, Finset.mem_singleton] at hc ⊢
      rcases hc.1 with rfl | rfl | rfl <;> rcases hc.2 with h | h | h
      · rfl
      · rfl
      · rfl
      · exact absurd h hxu
      · exact absurd h hxv
      · exact absurd h hxu'
      · exact absurd h ha'_nu
      · exact absurd h.symm hva'
      · exact absurd h.symm hu'a'
    exact (Finset.card_le_card hsub).trans (by rw [Finset.card_singleton])
  -- Helper: `y, g', m` avoid `T \ {t, t', t₁}`!
  have hygm_disj_rest : Disjoint (packEdges ({y, g', m} : Finset (Finset V)))
      (packEdges (cfg.T \ {t, t', t₁})) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases mem_packEdges.mp he1 with ⟨s, hs, hes⟩
    rcases mem_packEdges.mp he2 with ⟨q, hq, heq⟩
    rcases Finset.mem_sdiff.mp hq with ⟨hqT, hqn⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hqn
    push Not at hqn
    rcases hqn with ⟨hqt, hqt', hqt1⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · rcases cfg.Q_inter_T hyQ hqT with ⟨h, _⟩ | ⟨_, hd⟩
      · exact hqt h
      · exact Finset.disjoint_left.mp hd hes heq
    · dsimp only [g'] at hes; rw [triEdges_triple hxu'.symm hu'a' hxa'] at hes
      simp only [Finset.mem_insert, Finset.mem_singleton] at hes
      rcases hes with rfl | rfl | rfl
      · rcases he12 with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact Finset.disjoint_left.mp (cfg.hT_pack.2 ht1T hqT hqt1.symm) he1_t1 heq
        · exact he2_nB (mem_packEdges.mpr ⟨q, hqT, heq⟩)
      · exact Finset.disjoint_left.mp (cfg.hT_pack.2 ht'T hqT hqt'.symm)
          (by rw [ht'_eqL, triEdges_triple hu'v hu'a' hva']; simp) heq
      · have h1 : s(x, a') ∈ triEdges z ∩ packEdges cfg.T :=
          Finset.mem_inter.mpr ⟨by rw [hz_eq, triEdges_triple hxv hxa' hva']; simp,
            mem_packEdges.mpr ⟨q, hqT, heq⟩⟩
        rw [(cfg.heW_mem z hzW).1, Finset.mem_singleton, he'_eq, Sym2.eq_iff] at h1
        rcases h1 with ⟨h', _⟩ | ⟨h', _⟩
        · exact hxv h'
        · exact hxa' h'
    · dsimp only [m] at hes; rw [triEdges_triple huv hu'u.symm hu'v.symm] at hes
      simp only [Finset.mem_insert, Finset.mem_singleton] at hes
      rcases hes with rfl | rfl | rfl
      · exact Finset.disjoint_left.mp (cfg.hT_pack.2 htT hqT hqt.symm)
          (by rw [ht_eqL, triEdges_triple huv huw hvw]; simp) heq
      · rcases he12 with ⟨_, rfl⟩ | ⟨rfl, _⟩
        · exact he2_nB (mem_packEdges.mpr ⟨q, hqT, heq⟩)
        · exact Finset.disjoint_left.mp (cfg.hT_pack.2 ht1T hqT hqt1.symm) he1_t1 heq
      · exact Finset.disjoint_left.mp (cfg.hT_pack.2 ht'T hqT hqt'.symm)
          (by rw [ht'_eqL, triEdges_triple hu'v hu'a' hva']; simp [Sym2.eq_swap]) heq
  -- Pack `{y, g', m}` of size 3
  have hpack_m : IsFinPacking G ({m} : Finset (Finset V)) :=
    ⟨fun s hs => by rw [Finset.mem_singleton.mp hs]; exact hm_tri, by simp⟩
  have hd_g'm_p : Disjoint (triEdges g') (packEdges ({m} : Finset (Finset V))) := by
    simpa [packEdges] using hd_g'm
  have hpack_g'm : IsFinPacking G ({g', m} : Finset (Finset V)) :=
    isFinPacking_insert hpack_m hg'_tri hd_g'm_p
  have hd_y_g'm : Disjoint (triEdges y) (packEdges ({g', m} : Finset (Finset V))) := by
    rw [Finset.disjoint_right]
    intro e he hey
    rcases mem_packEdges.mp he with ⟨s, hs, hes⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact Finset.disjoint_left.mp hd_yg' hey hes
    · exact Finset.disjoint_left.mp hd_ym hey hes
  have hpack_yg'm : IsFinPacking G ({y, g', m} : Finset (Finset V)) :=
    isFinPacking_insert hpack_g'm (cfg.hQ_pack.1 y hyQ) hd_y_g'm
  have hcard_yg'm : ({y, g', m} : Finset (Finset V)).card = 3 := by
    have h1 : g' ∉ ({m} : Finset (Finset V)) := not_mem_of_disjoint_packEdges hg'_tri hd_g'm_p
    have h2 : y ∉ ({g', m} : Finset (Finset V)) := not_mem_of_disjoint_packEdges (cfg.hQ_pack.1 y hyQ) hd_y_g'm
    rw [Finset.card_insert_of_notMem h2, Finset.card_insert_of_notMem h1, Finset.card_singleton]
  -- Extract `t₁ ∈ TQ ∪ TW` and `e₁ ∉ triEdges h₁`
  have he1_nC1 : e₁ ∉ C1 := by rcases he12 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
  rcases cfg.mem_TQ_TW_and_not_helper_of_not_C1 hC1_base ht1T he1_t1 he1_nC1 with ⟨ht1_mem, he1_nh1⟩
  let h₁ := cfg.helperOf t₁
  have hdisj1 := cfg.B1_helper_disj_ygm hzW huv huw hvw hxv hu'v hu'a' hva' hxu' hxa' hu'u
    ht_eq hr_eq ht'_eq hz_eq he'_eq ht1_mem ht1_nt ht1_nt'
  -- Split: does `e₂ ∈ triEdges h₁`?
  by_cases he2_h1 : e₂ ∈ triEdges h₁
  · -- `e₁ ∈ A(t₁)` and `e₂ ∈ B(h₁)`! Extract `t₁ = {U₁, u', W₁}`, `h₁ = {X₁, u', W₁}` with `{U₁, X₁} = {x, u}`!
    rcases cfg.helperOf_quad ht1_mem with ⟨U₁, V₁, W₁₀, X₁, hU1V1, hU1W10, hV1W10,
      hX1U1, hX1V1, hX1W10, ht1_eq, hh1_eq, _, _⟩
    have hh1_eqL : h₁ = {X₁, V₁, W₁₀} := hh1_eq
    have hU1_in_e1 : U₁ ∈ e₁ := by
      have he1_t1' := he1_t1
      rw [ht1_eq, triEdges_triple hU1V1 hU1W10 hV1W10] at he1_t1'
      simp only [Finset.mem_insert, Finset.mem_singleton] at he1_t1'
      rcases he1_t1' with rfl | rfl | rfl
      · simp
      · simp
      · exfalso; exact he1_nh1 (by rw [hh1_eq, triEdges_triple hX1V1 hX1W10 hV1W10]; simp)
    have hX1_in_e2 : X₁ ∈ e₂ := by
      have he2_h1' := he2_h1
      rw [hh1_eqL, triEdges_triple hX1V1 hX1W10 hV1W10] at he2_h1'
      simp only [Finset.mem_insert, Finset.mem_singleton] at he2_h1'
      rcases he2_h1' with rfl | rfl | rfl
      · simp
      · simp
      · exfalso
        exact he2_nB (mem_packEdges.mpr ⟨t₁, ht1T, by rw [ht1_eq, triEdges_triple hU1V1 hU1W10 hV1W10]; simp⟩)
    -- `u' ∈ e₁` and `u' ∈ e₂`, so `u' ∈ t₁ ∩ h₁ = {V₁, W₁₀}`!
    have hu'_e1 : u' ∈ e₁ := by rcases he12 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
    have hu'_e2 : u' ∈ e₂ := by rcases he12 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
    have hu'_t1 : u' ∈ t₁ := mem_of_mem_triEdges he1_t1 hu'_e1
    have hu'_h1 : u' ∈ h₁ := mem_of_mem_triEdges he2_h1 hu'_e2
    have hU1_ne_u' : U₁ ≠ u' := by
      intro h; subst h
      rw [hh1_eqL] at hu'_h1; simp only [Finset.mem_insert, Finset.mem_singleton] at hu'_h1
      rcases hu'_h1 with h' | h' | h'
      · exact hX1U1 h'.symm
      · exact hU1V1 h'
      · exact hU1W10 h'
    have hX1_ne_u' : X₁ ≠ u' := by
      intro h; subst h
      rw [ht1_eq] at hu'_t1; simp only [Finset.mem_insert, Finset.mem_singleton] at hu'_t1
      rcases hu'_t1 with h' | h' | h'
      · exact hX1U1 h'
      · exact hX1V1 h'
      · exact hX1W10 h'
    -- Therefore `{U₁, X₁} = {x, u}`!
    have hUX_eq : (U₁ = x ∧ X₁ = u) ∨ (U₁ = u ∧ X₁ = x) := by
      rcases he12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have h1 : U₁ = x := by
          rcases Sym2.mem_iff.mp hU1_in_e1 with h | h
          · exact absurd h hU1_ne_u'
          · exact h
        have h2 : X₁ = u := by
          rcases Sym2.mem_iff.mp hX1_in_e2 with h | h
          · exact h
          · exact absurd h hX1_ne_u'
        exact Or.inl ⟨h1, h2⟩
      · have h1 : U₁ = u := by
          rcases Sym2.mem_iff.mp hU1_in_e1 with h | h
          · exact h
          · exact absurd h hU1_ne_u'
        have h2 : X₁ = x := by
          rcases Sym2.mem_iff.mp hX1_in_e2 with h | h
          · exact absurd h hX1_ne_u'
          · exact h
        exact Or.inr ⟨h1, h2⟩
    -- Orient `{V₁, W₁₀}` so `u'` is first and `W₁` is the other vertex!
    have horient_W1 : ∃ W₁ : V,
        U₁ ≠ u' ∧ U₁ ≠ W₁ ∧ u' ≠ W₁ ∧ X₁ ≠ u' ∧ X₁ ≠ W₁ ∧
        t₁ = {U₁, u', W₁} ∧ h₁ = {X₁, u', W₁} := by
      rw [ht1_eq] at hu'_t1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu'_t1
      rcases hu'_t1 with h | rfl | rfl
      · exact absurd h.symm hU1_ne_u'
      · exact ⟨W₁₀, hU1V1, hU1W10, hV1W10, hX1V1, hX1W10, ht1_eq, hh1_eqL⟩
      · refine ⟨V₁, hU1W10, hU1V1, hV1W10.symm, hX1W10, hX1V1, ?_, ?_⟩
        · rw [ht1_eq]; ext c; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor <;> (rintro (rfl | rfl | rfl) <;> simp)
        · rw [hh1_eqL]; ext c; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor <;> (rintro (rfl | rfl | rfl) <;> simp)
    rcases horient_W1 with ⟨W₁, _, hU1W1, hu'W1, _, hX1W1, ht1_eq', hh1_eq'⟩
    -- Define `g₁ := {U₁, X₁, W₁}` (a triangle of `G` with opposite edge `s(U₁, X₁) = s(u, x) = f_y`)!
    have hsUX_eq : s(U₁, X₁) = s(u, x) := by
      rcases hUX_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Sym2.eq_swap
      · rfl
    have hg1_tri : G.IsNClique 3 ({U₁, X₁, W₁} : Finset V) := by
      apply isNClique_three_of_adj
      · exact (show s(U₁, X₁) ∈ G.edgeSet from hsUX_eq ▸ hfy_G)
      · exact adj_of_pair_mem_triEdges (cfg.hT_pack.1 t₁ ht1T)
          (by rw [ht1_eq', triEdges_triple hU1_ne_u' hU1W1 hu'W1]; simp)
      · exact adj_of_pair_mem_triEdges (cfg.helperOf_isNClique ht1_mem)
          (by change s(X₁, W₁) ∈ triEdges h₁; rw [hh1_eq', triEdges_triple hX1_ne_u' hX1W1 hu'W1]; simp)
    let g₁ : Finset V := {U₁, X₁, W₁}
    have hg1_edges : triEdges g₁ = {s(U₁, X₁), s(U₁, W₁), s(X₁, W₁)} :=
      triEdges_triple hX1U1.symm hU1W1 hX1W1
    -- Check `g₁` is edge-disjoint from `y, g', m`!
    have hd_g1_yg'm : Disjoint (triEdges g₁) (packEdges ({y, g', m} : Finset (Finset V))) := by
      rw [Finset.disjoint_left]
      intro e heg1 heygm
      rcases mem_packEdges.mp heygm with ⟨s, hs, hes⟩
      rw [hg1_edges] at heg1
      simp only [Finset.mem_insert, Finset.mem_singleton] at heg1 hs
      rcases heg1 with rfl | rfl | rfl
      · -- `s(U₁, X₁) = s(u, x)` is not in `y`, `g'`, or `m`!
        rw [hsUX_eq] at hes
        rcases hs with rfl | rfl | rfl
        · have hu_y : u ∈ ({x, v, w} : Finset V) := hy_eq ▸ mem_of_mem_triEdges hes (by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu_y
          rcases hu_y with h | h | h <;> [exact hxu h.symm; exact huv h; exact huw h]
        · have hu_g' : u ∈ g' := mem_of_mem_triEdges hes (by simp)
          simp only [g', Finset.mem_insert, Finset.mem_singleton] at hu_g'
          rcases hu_g' with h | h | h <;> [exact hu'u h.symm; exact hxu h.symm; exact ha'_nu h.symm]
        · have hx_m : x ∈ m := mem_of_mem_triEdges hes (by simp)
          simp only [m, Finset.mem_insert, Finset.mem_singleton] at hx_m
          rcases hx_m with h | h | h <;> [exact hxu h; exact hxv h; exact hxu' h]
      · -- `s(U₁, W₁) ∈ triEdges t₁`: not in `y`, `g'`, or `m` (since `W₁ ≠ u'` so `s(U₁, W₁) ≠ e₁`!)
        have hUW_t1 : s(U₁, W₁) ∈ triEdges t₁ := by rw [ht1_eq', triEdges_triple hU1_ne_u' hU1W1 hu'W1]; simp
        have hUW_ne_e1 : s(U₁, W₁) ≠ e₁ := by
          intro h
          have hu'_in : u' ∈ s(U₁, W₁) := h ▸ hu'_e1
          rcases Sym2.mem_iff.mp hu'_in with h' | h'
          · exact hU1_ne_u' h'.symm
          · exact hu'W1 h'
        rcases hs with rfl | rfl | rfl
        · rcases cfg.Q_inter_T hyQ ht1T with ⟨h, _⟩ | ⟨_, hd⟩
          · exact ht1_nt h
          · exact Finset.disjoint_left.mp hd hes hUW_t1
        · dsimp only [g'] at hes; rw [triEdges_triple hxu'.symm hu'a' hxa'] at hes
          simp only [Finset.mem_insert, Finset.mem_singleton] at hes
          rcases hes with h | h | h
          · rcases he12 with ⟨rfl, _⟩ | ⟨_, rfl⟩
            · exact hUW_ne_e1 h
            · exact he2_nB (h ▸ mem_packEdges.mpr ⟨t₁, ht1T, hUW_t1⟩)
          · exact Finset.disjoint_left.mp (cfg.hT_pack.2 ht1T ht'T ht1_nt') hUW_t1
              (h ▸ by rw [ht'_eqL, triEdges_triple hu'v hu'a' hva']; simp)
          · have h1 : s(x, a') ∈ triEdges z ∩ packEdges cfg.T :=
              Finset.mem_inter.mpr ⟨by rw [hz_eq, triEdges_triple hxv hxa' hva']; simp,
                h ▸ mem_packEdges.mpr ⟨t₁, ht1T, hUW_t1⟩⟩
            rw [(cfg.heW_mem z hzW).1, Finset.mem_singleton, he'_eq, Sym2.eq_iff] at h1
            rcases h1 with ⟨h', _⟩ | ⟨h', _⟩ <;> [exact hxv h'; exact hxa' h']
        · dsimp only [m] at hes; rw [triEdges_triple huv hu'u.symm hu'v.symm] at hes
          simp only [Finset.mem_insert, Finset.mem_singleton] at hes
          rcases hes with h | h | h
          · exact Finset.disjoint_left.mp (cfg.hT_pack.2 ht1T htT ht1_nt) hUW_t1
              (h ▸ by rw [ht_eqL, triEdges_triple huv huw hvw]; simp)
          · rcases he12 with ⟨_, rfl⟩ | ⟨rfl, _⟩
            · exact he2_nB (h ▸ mem_packEdges.mpr ⟨t₁, ht1T, hUW_t1⟩)
            · exact hUW_ne_e1 h
          · exact Finset.disjoint_left.mp (cfg.hT_pack.2 ht1T ht'T ht1_nt') hUW_t1
              (h ▸ by rw [ht'_eqL, triEdges_triple hu'v hu'a' hva']; simp [Sym2.eq_swap])
      · -- `s(X₁, W₁) ∈ triEdges h₁`: disjoint from `y`, and if in `g' ∪ m` then `= s(u', x)` or `= s(u, u')`,
        -- impossible because `u' ∉ s(X₁, W₁)`!
        have hXW_h1 : s(X₁, W₁) ∈ triEdges h₁ := by rw [hh1_eq', triEdges_triple hX1_ne_u' hX1W1 hu'W1]; simp
        rcases hs with rfl | rfl | rfl
        · exact Finset.disjoint_left.mp hdisj1.1 hXW_h1 hes
        · have h_or := hdisj1.2.2 _ hXW_h1 (Finset.mem_union_left _ hes)
          have hu'_in : u' ∈ s(X₁, W₁) := by rcases h_or with h | h <;> rw [h] <;> simp
          rcases Sym2.mem_iff.mp hu'_in with h' | h' <;> [exact hX1_ne_u' h'.symm; exact hu'W1 h']
        · have h_or := hdisj1.2.2 _ hXW_h1 (Finset.mem_union_right _ hes)
          have hu'_in : u' ∈ s(X₁, W₁) := by rcases h_or with h | h <;> rw [h] <;> simp
          rcases Sym2.mem_iff.mp hu'_in with h' | h' <;> [exact hX1_ne_u' h'.symm; exact hu'W1 h']
    -- Check `s(X₁, W₁) ∉ packEdges (cfg.T \ {t, t', t₁})` (in fact `s(X₁, W₁) ∉ packEdges (cfg.T \ {t₁})`)!
    have hXW_nB_rest : ∀ q ∈ cfg.T, q ≠ t₁ → s(X₁, W₁) ∉ triEdges q := fun q hqT hqne h =>
      Finset.disjoint_left.mp (cfg.helperOf_inter_T ht1_mem hqT hqne)
        (by change s(X₁, W₁) ∈ triEdges h₁; rw [hh1_eq', triEdges_triple hX1_ne_u' hX1W1 hu'W1]; simp) h
    -- Split: does `s(u, x) ∈ packEdges (cfg.T \ {t, t', t₁})`?
    by_cases hfy_rest : s(u, x) ∈ packEdges (cfg.T \ {t, t', t₁})
    · -- `s(u, x) ∈ triEdges t₃` for some `t₃ ∈ T \ {t, t', t₁}`!
      rcases mem_packEdges.mp hfy_rest with ⟨t₃, ht3_sdiff, hfy_t3⟩
      rcases Finset.mem_sdiff.mp ht3_sdiff with ⟨ht3T, ht3n⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht3n
      push Not at ht3n
      rcases ht3n with ⟨ht3_nt, ht3_nt', ht3_nt1⟩
      rcases cfg.mem_TQ_TW_and_not_helper_of_not_C1 hC1_base ht3T hfy_t3 hfy_nC1 with ⟨ht3_mem, hfy_nh3⟩
      let h₃ := cfg.helperOf t₃
      -- Check `h₃` is disjoint from `h₁`! (Else `{t₁, t₃} = {tQ (yW z₁), tW z₁}`, contradicting `W1`-maximality!)
      have hd_h3_h1 : Disjoint (triEdges h₃) (triEdges h₁) := by
        by_contra hnd
        rcases cfg.helperOf_not_disjoint_iff ht3_mem ht1_mem ht3_nt1 hnd with ⟨z₁, hz1W, hpair⟩
        have hpair' : (t₁ = cfg.tQ (cfg.yW z₁) ∧ t₃ = cfg.tW z₁) ∨
                      (t₁ = cfg.tW z₁ ∧ t₃ = cfg.tQ (cfg.yW z₁)) := by
          rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr ⟨h2, h1⟩
          · exact Or.inl ⟨h2, h1⟩
        have hfa_opp : s(u, x) ∈ oppEdgeSet t₁ h₁ := by
          rw [ht1_eq', hh1_eq', oppEdgeSet_quad hU1_ne_u' hU1W1 hX1U1 hX1_ne_u' hX1W1, ← hsUX_eq]
          exact Finset.mem_singleton_self _
        rcases cfg.paired_oppEdge_in_tQ hz1W hpair' hfa_opp hfy_t3 hfy_nh3 with ⟨f', hf'_opp, hf'_tQ⟩
        -- Thus `z₁ ∈ W1` (else `hW1_max` contradicts `hf'_tQ`)!
        have hz1_W1 : z₁ ∈ W1 := by
          by_contra hz1_nW1
          rcases hW1_max z₁ (Finset.mem_sdiff.mpr ⟨hz1W, hz1_nW1⟩) with ⟨f'', hf''_opp, _, _, hf''_ntQ⟩
          rcases cfg.quad_W_local hz1W with ⟨u₁', q₁', a₁', p₁', huq, hua, _, hpu, hpq, hpa, ht1'e, hz1e, _⟩
          rw [ht1'e, hz1e, oppEdgeSet_quad huq hua hpu hpq hpa, Finset.mem_singleton] at hf'_opp hf''_opp
          rw [hf'_opp, ← hf''_opp] at hf'_tQ
          exact hf''_ntQ hf'_tQ
        -- Since `z₁ ∈ W1`, `triEdges (tQ (yW z₁)) ⊆ C1`, contradicting `e₁ ∉ C1` or `s(u, x) ∉ C1`!
        rcases hpair' with ⟨ht1_eq_z1, _⟩ | ⟨_, ht3_eq_z1⟩
        · exact he1_nC1 (hC1_W1 z₁ hz1_W1 (ht1_eq_z1 ▸ he1_t1))
        · exact hfy_nC1 (hC1_W1 z₁ hz1_W1 (ht3_eq_z1 ▸ hfy_t3))
      -- Now check `h₃` is disjoint from `{g₁, y, g', m}`!
      have hdisj3 := cfg.B1_helper_disj_ygm hzW huv huw hvw hxv hu'v hu'a' hva' hxu' hxa' hu'u
        ht_eq hr_eq ht'_eq hz_eq he'_eq ht3_mem ht3_nt ht3_nt'
      have hd_h3_H : Disjoint (triEdges h₃) (packEdges ({g₁, y, g', m} : Finset (Finset V))) := by
        rw [Finset.disjoint_left]
        intro e heh3 heH
        rcases mem_packEdges.mp heH with ⟨s, hs, hes⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl | rfl | rfl
        · rw [hg1_edges] at hes
          simp only [Finset.mem_insert, Finset.mem_singleton] at hes
          rcases hes with rfl | rfl | rfl
          · exact hfy_nh3 (hsUX_eq ▸ heh3)
          · exact Finset.disjoint_left.mp (cfg.helperOf_inter_T ht3_mem ht1T ht3_nt1.symm) heh3
              (by rw [ht1_eq', triEdges_triple hU1_ne_u' hU1W1 hu'W1]; simp)
          · exact Finset.disjoint_left.mp hd_h3_h1 heh3
              (by rw [hh1_eq', triEdges_triple hX1_ne_u' hX1W1 hu'W1]; simp)
        · exact Finset.disjoint_left.mp hdisj3.1 heh3 hes
        · have h_or := hdisj3.2.2 e heh3 (Finset.mem_union_left _ hes)
          have h12 : e = e₁ ∨ e = e₂ := by
            rcases he12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact h_or
            · exact h_or.symm
          rcases h12 with rfl | rfl
          · exact Finset.disjoint_left.mp (cfg.helperOf_inter_T ht3_mem ht1T ht3_nt1.symm) heh3 he1_t1
          · exact Finset.disjoint_left.mp hd_h3_h1 heh3 he2_h1
        · have h_or := hdisj3.2.2 e heh3 (Finset.mem_union_right _ hes)
          have h12 : e = e₁ ∨ e = e₂ := by
            rcases he12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact h_or
            · exact h_or.symm
          rcases h12 with rfl | rfl
          · exact Finset.disjoint_left.mp (cfg.helperOf_inter_T ht3_mem ht1T ht3_nt1.symm) heh3 he1_t1
          · exact Finset.disjoint_left.mp hd_h3_h1 heh3 he2_h1
      -- Swap `{t, t', t₁, t₃}` (size 4) for `{h₃, g₁, y, g', m}` (size 5)!
      have hpack4 : IsFinPacking G ({g₁, y, g', m} : Finset (Finset V)) :=
        isFinPacking_insert hpack_yg'm hg1_tri hd_g1_yg'm
      have hpack5 : IsFinPacking G ({h₃, g₁, y, g', m} : Finset (Finset V)) :=
        isFinPacking_insert hpack4 (cfg.helperOf_isNClique ht3_mem) hd_h3_H
      have hcard5 : ({h₃, g₁, y, g', m} : Finset (Finset V)).card = 5 := by
        have h1 : g₁ ∉ ({y, g', m} : Finset (Finset V)) := not_mem_of_disjoint_packEdges hg1_tri hd_g1_yg'm
        have h2 : h₃ ∉ ({g₁, y, g', m} : Finset (Finset V)) :=
          not_mem_of_disjoint_packEdges (cfg.helperOf_isNClique ht3_mem) hd_h3_H
        rw [Finset.card_insert_of_notMem h2, Finset.card_insert_of_notMem h1, hcard_yg'm]
      have hS_sub : ({t, t', t₁, t₃} : Finset (Finset V)) ⊆ cfg.T := by
        intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl | rfl | rfl <;> assumption
      have hS_card : ({t, t', t₁, t₃} : Finset (Finset V)).card ≤ 4 := by
        calc
          ({t, t', t₁, t₃} : Finset (Finset V)).card ≤ 1 + ({t', t₁, t₃} : Finset (Finset V)).card :=
            by simpa [Nat.add_comm] using Finset.card_insert_le t {t', t₁, t₃}
          _ ≤ 1 + (1 + ({t₁, t₃} : Finset (Finset V)).card) :=
            Nat.add_le_add_left (by simpa [Nat.add_comm] using Finset.card_insert_le t' {t₁, t₃}) 1
          _ ≤ 1 + (1 + (1 + ({t₃} : Finset (Finset V)).card)) :=
            Nat.add_le_add_left (Nat.add_le_add_left
              (by simpa [Nat.add_comm] using Finset.card_insert_le t₁ {t₃}) 1) 1
          _ = 4 := by rw [Finset.card_singleton]
      have hH_disj : Disjoint (packEdges ({h₃, g₁, y, g', m} : Finset (Finset V)))
          (packEdges (cfg.T \ {t, t', t₁, t₃})) := by
        rw [Finset.disjoint_left]
        intro e he1 he2
        rcases mem_packEdges.mp he1 with ⟨s, hs, hes⟩
        rcases mem_packEdges.mp he2 with ⟨q, hq, heq⟩
        rcases Finset.mem_sdiff.mp hq with ⟨hqT, hqn⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hqn hs
        push Not at hqn
        rcases hqn with ⟨hqt, hqt', hqt1, hqt3⟩
        rcases hs with rfl | rfl | rfl | rfl | rfl
        · exact Finset.disjoint_left.mp (cfg.helperOf_inter_T ht3_mem hqT hqt3) hes heq
        · rw [hg1_edges] at hes
          simp only [Finset.mem_insert, Finset.mem_singleton] at hes
          rcases hes with rfl | rfl | rfl
          · exact Finset.disjoint_left.mp (cfg.hT_pack.2 ht3T hqT hqt3.symm) hfy_t3 (hsUX_eq ▸ heq)
          · exact Finset.disjoint_left.mp (cfg.hT_pack.2 ht1T hqT hqt1.symm)
              (by rw [ht1_eq', triEdges_triple hU1_ne_u' hU1W1 hu'W1]; simp) heq
          · exact hXW_nB_rest q hqT hqt1 heq
        · exact Finset.disjoint_left.mp hygm_disj_rest
            (mem_packEdges.mpr ⟨y, by simp, hes⟩)
            (mem_packEdges.mpr ⟨q, Finset.mem_sdiff.mpr ⟨hqT, by simp [hqt, hqt', hqt1]⟩, heq⟩)
        · exact Finset.disjoint_left.mp hygm_disj_rest
            (mem_packEdges.mpr ⟨g', by simp, hes⟩)
            (mem_packEdges.mpr ⟨q, Finset.mem_sdiff.mpr ⟨hqT, by simp [hqt, hqt', hqt1]⟩, heq⟩)
        · exact Finset.disjoint_left.mp hygm_disj_rest
            (mem_packEdges.mpr ⟨m, by simp, hes⟩)
            (mem_packEdges.mpr ⟨q, Finset.mem_sdiff.mpr ⟨hqT, by simp [hqt, hqt', hqt1]⟩, heq⟩)
      exact not_swap_packing_of_max cfg.hT_pack cfg.hT_max hS_sub hpack5 hH_disj (by omega)
    · -- `s(u, x) ∉ packEdges (T \ {t, t', t₁})`: swap `{t, t', t₁}` (size 3) for `{g₁, y, g', m}` (size 4)!
      have hpack4 : IsFinPacking G ({g₁, y, g', m} : Finset (Finset V)) :=
        isFinPacking_insert hpack_yg'm hg1_tri hd_g1_yg'm
      have hcard4 : ({g₁, y, g', m} : Finset (Finset V)).card = 4 := by
        have h1 : g₁ ∉ ({y, g', m} : Finset (Finset V)) := not_mem_of_disjoint_packEdges hg1_tri hd_g1_yg'm
        rw [Finset.card_insert_of_notMem h1, hcard_yg'm]
      have hS_sub : ({t, t', t₁} : Finset (Finset V)) ⊆ cfg.T := by
        intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl | rfl <;> assumption
      have hS_card : ({t, t', t₁} : Finset (Finset V)).card ≤ 3 := by
        calc
          ({t, t', t₁} : Finset (Finset V)).card ≤ 1 + ({t', t₁} : Finset (Finset V)).card :=
            by simpa [Nat.add_comm] using Finset.card_insert_le t {t', t₁}
          _ ≤ 1 + (1 + ({t₁} : Finset (Finset V)).card) :=
            Nat.add_le_add_left (by simpa [Nat.add_comm] using Finset.card_insert_le t' {t₁}) 1
          _ = 3 := by rw [Finset.card_singleton]
      have hH_disj : Disjoint (packEdges ({g₁, y, g', m} : Finset (Finset V)))
          (packEdges (cfg.T \ {t, t', t₁})) := by
        rw [Finset.disjoint_left]
        intro e he1 he2
        rcases mem_packEdges.mp he1 with ⟨s, hs, hes⟩
        rcases mem_packEdges.mp he2 with ⟨q, hq, heq⟩
        rcases Finset.mem_sdiff.mp hq with ⟨hqT, hqn⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hqn hs
        push Not at hqn
        rcases hqn with ⟨hqt, hqt', hqt1⟩
        rcases hs with rfl | rfl | rfl | rfl
        · rw [hg1_edges] at hes
          simp only [Finset.mem_insert, Finset.mem_singleton] at hes
          rcases hes with rfl | rfl | rfl
          · exact hfy_rest (mem_packEdges.mpr ⟨q, hq, hsUX_eq ▸ heq⟩)
          · exact Finset.disjoint_left.mp (cfg.hT_pack.2 ht1T hqT hqt1.symm)
              (by rw [ht1_eq', triEdges_triple hU1_ne_u' hU1W1 hu'W1]; simp) heq
          · exact hXW_nB_rest q hqT hqt1 heq
        · exact Finset.disjoint_left.mp hygm_disj_rest
            (mem_packEdges.mpr ⟨y, by simp, hes⟩) (mem_packEdges.mpr ⟨q, hq, heq⟩)
        · exact Finset.disjoint_left.mp hygm_disj_rest
            (mem_packEdges.mpr ⟨g', by simp, hes⟩) (mem_packEdges.mpr ⟨q, hq, heq⟩)
        · exact Finset.disjoint_left.mp hygm_disj_rest
            (mem_packEdges.mpr ⟨m, by simp, hes⟩) (mem_packEdges.mpr ⟨q, hq, heq⟩)
      exact not_swap_packing_of_max cfg.hT_pack cfg.hT_max hS_sub hpack4 hH_disj (by omega)
  · -- `e₂ ∉ triEdges h₁`: swap `{t, t', t₁}` (size 3) for `{h₁, y, g', m}` (size 4)!
    have hd_h1_yg'm : Disjoint (triEdges h₁) (packEdges ({y, g', m} : Finset (Finset V))) := by
      rw [Finset.disjoint_left]
      intro e heh1 heygm
      rcases mem_packEdges.mp heygm with ⟨s, hs, hes⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl
      · exact Finset.disjoint_left.mp hdisj1.1 heh1 hes
      · have h_or := hdisj1.2.2 e heh1 (Finset.mem_union_left _ hes)
        have h12 : e = e₁ ∨ e = e₂ := by
          rcases he12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact h_or
          · exact h_or.symm
        rcases h12 with rfl | rfl
        · exact he1_nh1 heh1
        · exact he2_h1 heh1
      · have h_or := hdisj1.2.2 e heh1 (Finset.mem_union_right _ hes)
        have h12 : e = e₁ ∨ e = e₂ := by
          rcases he12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact h_or
          · exact h_or.symm
        rcases h12 with rfl | rfl
        · exact he1_nh1 heh1
        · exact he2_h1 heh1
    have hpack4 : IsFinPacking G ({h₁, y, g', m} : Finset (Finset V)) :=
      isFinPacking_insert hpack_yg'm (cfg.helperOf_isNClique ht1_mem) hd_h1_yg'm
    have hcard4 : ({h₁, y, g', m} : Finset (Finset V)).card = 4 := by
      have h1 : h₁ ∉ ({y, g', m} : Finset (Finset V)) :=
        not_mem_of_disjoint_packEdges (cfg.helperOf_isNClique ht1_mem) hd_h1_yg'm
      rw [Finset.card_insert_of_notMem h1, hcard_yg'm]
    have hS_sub : ({t, t', t₁} : Finset (Finset V)) ⊆ cfg.T := by
      intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl <;> assumption
    have hS_card : ({t, t', t₁} : Finset (Finset V)).card ≤ 3 := by
      calc
        ({t, t', t₁} : Finset (Finset V)).card ≤ 1 + ({t', t₁} : Finset (Finset V)).card :=
          by simpa [Nat.add_comm] using Finset.card_insert_le t {t', t₁}
        _ ≤ 1 + (1 + ({t₁} : Finset (Finset V)).card) :=
          Nat.add_le_add_left (by simpa [Nat.add_comm] using Finset.card_insert_le t' {t₁}) 1
        _ = 3 := by rw [Finset.card_singleton]
    have hH_disj : Disjoint (packEdges ({h₁, y, g', m} : Finset (Finset V)))
        (packEdges (cfg.T \ {t, t', t₁})) := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      rcases mem_packEdges.mp he1 with ⟨s, hs, hes⟩
      rcases mem_packEdges.mp he2 with ⟨q, hq, heq⟩
      rcases Finset.mem_sdiff.mp hq with ⟨hqT, hqn⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hqn hs
      push Not at hqn
      rcases hqn with ⟨hqt, hqt', hqt1⟩
      rcases hs with rfl | rfl | rfl | rfl
      · exact Finset.disjoint_left.mp (cfg.helperOf_inter_T ht1_mem hqT hqt1) hes heq
      · exact Finset.disjoint_left.mp hygm_disj_rest
          (mem_packEdges.mpr ⟨y, by simp, hes⟩) (mem_packEdges.mpr ⟨q, hq, heq⟩)
      · exact Finset.disjoint_left.mp hygm_disj_rest
          (mem_packEdges.mpr ⟨g', by simp, hes⟩) (mem_packEdges.mpr ⟨q, hq, heq⟩)
      · exact Finset.disjoint_left.mp hygm_disj_rest
          (mem_packEdges.mpr ⟨m, by simp, hes⟩) (mem_packEdges.mpr ⟨q, hq, heq⟩)
    exact not_swap_packing_of_max cfg.hT_pack cfg.hT_max hS_sub hpack4 hH_disj (by omega)

/-- Case B3 of `bound_B1`: when both `s(u', x) ∈ triEdges t₁` and `s(u, u') ∈ triEdges t₂`
for `t₁, t₂ ∈ T \ {t, t'}` (covers B3a, B3b, B3c). -/
lemma B1_caseB_two_hits {W1 : Finset (Finset V)} {C1 : Finset (Sym2 V)}
    (hC1_base : packEdges (cfg.T \ (cfg.TQ ∪ cfg.TW)) ∪ cfg.Q.image cfg.eQ ∪ cfg.W.image cfg.eW ⊆ C1)
    (hC1_W1 : ∀ z' ∈ W1, triEdges (cfg.tQ (cfg.yW z')) ⊆ C1)
    (hW1_max : ∀ z' ∈ cfg.W \ W1, ∃ f' ∈ oppEdgeSet (cfg.tW z') z',
      f' ∈ G.edgeSet ∧ f' ∉ C1 ∧ f' ∉ triEdges (cfg.tQ (cfg.yW z')))
    {z : Finset V} (hzW : z ∈ cfg.W)
    {u v w x u' a' : V}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (hxu : x ≠ u) (hxv : x ≠ v) (hxw : x ≠ w)
    (hu'v : u' ≠ v) (hu'a' : u' ≠ a') (hva' : v ≠ a') (hxu' : x ≠ u') (hxa' : x ≠ a')
    (hu'u : u' ≠ u) (hu'w : u' ≠ w) (ha'_nu : a' ≠ u) (ha'_nw : a' ≠ w)
    (ht_eq : cfg.tQ (cfg.yW z) = {u, v, w}) (hy_eq : cfg.yW z = {x, v, w})
    (hr_eq : cfg.rW z = s(x, v))
    (ht'_eq : cfg.tW z = {u', v, a'}) (hz_eq : z = {x, v, a'}) (he'_eq : cfg.eW z = s(v, a'))
    (hm_tri : G.IsNClique 3 ({u, v, u'} : Finset V))
    (hg'_tri : G.IsNClique 3 ({u', x, a'} : Finset V))
    (heg_nC1 : s(u', x) ∉ C1) (hem_nC1 : s(u, u') ∉ C1)
    (hfy_G : s(u, x) ∈ G.edgeSet) (hfy_nC1 : s(u, x) ∉ C1)
    {t₁ t₂ : Finset V} (ht1T : t₁ ∈ cfg.T) (ht2T : t₂ ∈ cfg.T)
    (ht1_nt : t₁ ≠ cfg.tQ (cfg.yW z)) (ht1_nt' : t₁ ≠ cfg.tW z)
    (ht2_nt : t₂ ≠ cfg.tQ (cfg.yW z)) (ht2_nt' : t₂ ≠ cfg.tW z)
    (heg_t1 : s(u', x) ∈ triEdges t₁) (hem_t2 : s(u, u') ∈ triEdges t₂) : False := by
  let t := cfg.tQ (cfg.yW z)
  let y := cfg.yW z
  let t' := cfg.tW z
  let m : Finset V := {u, v, u'}
  let g' : Finset V := {u', x, a'}
  have hyQ : y ∈ cfg.Q := cfg.hyW_mem z hzW
  have htT : t ∈ cfg.T := cfg.htQ_mem y hyQ
  have ht'T : t' ∈ cfg.T := cfg.htW_mem z hzW
  rcases cfg.mem_TQ_TW_and_not_helper_of_not_C1 hC1_base ht1T heg_t1 heg_nC1 with ⟨ht1_mem, heg_nh1⟩
  rcases cfg.mem_TQ_TW_and_not_helper_of_not_C1 hC1_base ht2T hem_t2 hem_nC1 with ⟨ht2_mem, hem_nh2⟩
  let h₁ := cfg.helperOf t₁
  let h₂ := cfg.helperOf t₂
  by_cases ht12 : t₁ = t₂
  · -- Subcase B3a (`t₁ = t₂`): `t₁ = {u', x, u}` and its shared blue edge must be `s(u, x) ∈ C1`!
    subst ht12
    have hu'_t1 : u' ∈ t₁ := mem_of_mem_triEdges heg_t1 (by simp)
    have hx_t1 : x ∈ t₁ := mem_of_mem_triEdges heg_t1 (by simp)
    have hu_t1 : u ∈ t₁ := mem_of_mem_triEdges hem_t2 (by simp)
    have ht1_eq_ux : t₁ = {u', x, u} := by
      have hsub : ({u', x, u} : Finset V) ⊆ t₁ := by
        intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl | rfl <;> assumption
      have hc3 : ({u', x, u} : Finset V).card = 3 :=
        Finset.card_eq_three.mpr ⟨u', x, u, hxu'.symm, hu'u, hxu, rfl⟩
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [(cfg.hT_pack.1 t₁ ht1T).2, hc3])).symm
    rcases cfg.helperOf_quad ht1_mem with ⟨U₁, V₁, W₁, _, _, _, _, _, _, _,
      _, _, hinter1, he1_base⟩
    have he1_inter : s(V₁, W₁) ∈ triEdges t₁ ∩ triEdges h₁ := by
      change s(V₁, W₁) ∈ triEdges t₁ ∩ triEdges (cfg.helperOf t₁)
      rw [hinter1]; exact Finset.mem_singleton_self _
    have he1_in_t1 : s(V₁, W₁) ∈ triEdges t₁ := (Finset.mem_inter.mp he1_inter).1
    have he1_in_h1 : s(V₁, W₁) ∈ triEdges h₁ := (Finset.mem_inter.mp he1_inter).2
    have he1_C1 : s(V₁, W₁) ∈ C1 := by
      rcases Finset.mem_union.mp he1_base with h | h
      · exact hC1_base (Finset.mem_union_left _ (Finset.mem_union_right _ h))
      · exact hC1_base (Finset.mem_union_right _ h)
    rw [ht1_eq_ux, triEdges_triple hxu'.symm hu'u hxu] at he1_in_t1
    simp only [Finset.mem_insert, Finset.mem_singleton] at he1_in_t1
    rcases he1_in_t1 with h | h | h
    · exact heg_nh1 (h ▸ he1_in_h1)
    · exact hem_nh2 (by rw [Sym2.eq_swap, ← h]; exact he1_in_h1)
    · exact hfy_nC1 (by rw [Sym2.eq_swap, ← h]; exact he1_C1)
  · -- `t₁ ≠ t₂`! Split on `Disjoint (triEdges h₁) (triEdges h₂)`!
    have ht_eqL : t = {u, v, w} := ht_eq
    have hy_eqL : y = {x, v, w} := hy_eq
    have ht'_eqL : t' = {u', v, a'} := ht'_eq
    have hdisj1 := cfg.B1_helper_disj_ygm hzW huv huw hvw hxv hu'v hu'a' hva' hxu' hxa' hu'u
      ht_eq hr_eq ht'_eq hz_eq he'_eq ht1_mem ht1_nt ht1_nt'
    have hdisj2 := cfg.B1_helper_disj_ygm hzW huv huw hvw hxv hu'v hu'a' hva' hxu' hxa' hu'u
      ht_eq hr_eq ht'_eq hz_eq he'_eq ht2_mem ht2_nt ht2_nt'
    by_cases hd12 : Disjoint (triEdges h₁) (triEdges h₂)
    · -- Subcase B3b: swap `{t, t', t₁, t₂}` (size ≤ 4) for `{h₂, h₁, y, g', m}` (size 5)!
      have hd_yg' : Disjoint (triEdges y) (triEdges g') := by
        rw [disjoint_triEdges_iff, hy_eqL]
        have hsub : ({x, v, w} : Finset V) ∩ g' ⊆ {x} := by
          intro c hc; rw [Finset.mem_inter] at hc
          simp only [g', Finset.mem_insert, Finset.mem_singleton] at hc ⊢
          rcases hc.1 with rfl | rfl | rfl <;> rcases hc.2 with h | h | h
          · rfl
          · rfl
          · rfl
          · exact absurd h.symm hu'v
          · exact absurd h.symm hxv
          · exact absurd h hva'
          · exact absurd h.symm hu'w
          · exact absurd h.symm hxw
          · exact absurd h.symm ha'_nw
        exact (Finset.card_le_card hsub).trans (by rw [Finset.card_singleton])
      have hd_ym : Disjoint (triEdges y) (triEdges m) := by
        rw [disjoint_triEdges_iff, hy_eqL]
        have hsub : ({x, v, w} : Finset V) ∩ m ⊆ {v} := by
          intro c hc; rw [Finset.mem_inter] at hc
          simp only [m, Finset.mem_insert, Finset.mem_singleton] at hc ⊢
          rcases hc.1 with rfl | rfl | rfl <;> rcases hc.2 with h | h | h
          · exact absurd h hxu
          · exact absurd h hxv
          · exact absurd h hxu'
          · exact absurd h.symm huv
          · rfl
          · exact absurd h.symm hu'v
          · exact absurd h.symm huw
          · exact absurd h.symm hvw
          · exact absurd h.symm hu'w
        exact (Finset.card_le_card hsub).trans (by rw [Finset.card_singleton])
      have hd_g'm : Disjoint (triEdges g') (triEdges m) := by
        rw [disjoint_triEdges_iff]
        have hsub : g' ∩ m ⊆ {u'} := by
          intro c hc; rw [Finset.mem_inter] at hc
          simp only [g', m, Finset.mem_insert, Finset.mem_singleton] at hc ⊢
          rcases hc.1 with rfl | rfl | rfl <;> rcases hc.2 with h | h | h
          · rfl
          · rfl
          · rfl
          · exact absurd h hxu
          · exact absurd h hxv
          · exact absurd h hxu'
          · exact absurd h ha'_nu
          · exact absurd h.symm hva'
          · exact absurd h.symm hu'a'
        exact (Finset.card_le_card hsub).trans (by rw [Finset.card_singleton])
      have hpack_m : IsFinPacking G ({m} : Finset (Finset V)) :=
        ⟨fun s hs => by rw [Finset.mem_singleton.mp hs]; exact hm_tri, by simp⟩
      have hd_g'm_p : Disjoint (triEdges g') (packEdges ({m} : Finset (Finset V))) := by
        simpa [packEdges] using hd_g'm
      have hpack_g'm : IsFinPacking G ({g', m} : Finset (Finset V)) :=
        isFinPacking_insert hpack_m hg'_tri hd_g'm_p
      have hd_y_g'm : Disjoint (triEdges y) (packEdges ({g', m} : Finset (Finset V))) := by
        rw [Finset.disjoint_right]
        intro e he hey
        rcases mem_packEdges.mp he with ⟨s, hs, hes⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl
        · exact Finset.disjoint_left.mp hd_yg' hey hes
        · exact Finset.disjoint_left.mp hd_ym hey hes
      have hpack_yg'm : IsFinPacking G ({y, g', m} : Finset (Finset V)) :=
        isFinPacking_insert hpack_g'm (cfg.hQ_pack.1 y hyQ) hd_y_g'm
      have hcard_yg'm : ({y, g', m} : Finset (Finset V)).card = 3 := by
        have h1 : g' ∉ ({m} : Finset (Finset V)) := not_mem_of_disjoint_packEdges hg'_tri hd_g'm_p
        have h2 : y ∉ ({g', m} : Finset (Finset V)) := not_mem_of_disjoint_packEdges (cfg.hQ_pack.1 y hyQ) hd_y_g'm
        rw [Finset.card_insert_of_notMem h2, Finset.card_insert_of_notMem h1, Finset.card_singleton]
      have hd_h1_yg'm : Disjoint (triEdges h₁) (packEdges ({y, g', m} : Finset (Finset V))) := by
        rw [Finset.disjoint_left]
        intro e heh1 heH
        rcases mem_packEdges.mp heH with ⟨s, hs, hes⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl | rfl
        · exact Finset.disjoint_left.mp hdisj1.1 heh1 hes
        · rcases hdisj1.2.2 e heh1 (Finset.mem_union_left _ hes) with rfl | rfl
          · exact heg_nh1 heh1
          · exact Finset.disjoint_left.mp (cfg.helperOf_inter_T ht1_mem ht2T (Ne.symm ht12)) heh1 hem_t2
        · rcases hdisj1.2.2 e heh1 (Finset.mem_union_right _ hes) with rfl | rfl
          · exact heg_nh1 heh1
          · exact Finset.disjoint_left.mp (cfg.helperOf_inter_T ht1_mem ht2T (Ne.symm ht12)) heh1 hem_t2
      have hd_h2_4 : Disjoint (triEdges h₂) (packEdges ({h₁, y, g', m} : Finset (Finset V))) := by
        rw [Finset.disjoint_left]
        intro e heh2 heH
        rcases mem_packEdges.mp heH with ⟨s, hs, hes⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl | rfl | rfl
        · exact Finset.disjoint_left.mp hd12 hes heh2
        · exact Finset.disjoint_left.mp hdisj2.1 heh2 hes
        · rcases hdisj2.2.2 e heh2 (Finset.mem_union_left _ hes) with rfl | rfl
          · exact Finset.disjoint_left.mp (cfg.helperOf_inter_T ht2_mem ht1T ht12) heh2 heg_t1
          · exact hem_nh2 heh2
        · rcases hdisj2.2.2 e heh2 (Finset.mem_union_right _ hes) with rfl | rfl
          · exact Finset.disjoint_left.mp (cfg.helperOf_inter_T ht2_mem ht1T ht12) heh2 heg_t1
          · exact hem_nh2 heh2
      have hpack4 : IsFinPacking G ({h₁, y, g', m} : Finset (Finset V)) :=
        isFinPacking_insert hpack_yg'm (cfg.helperOf_isNClique ht1_mem) hd_h1_yg'm
      have hpack5 : IsFinPacking G ({h₂, h₁, y, g', m} : Finset (Finset V)) :=
        isFinPacking_insert hpack4 (cfg.helperOf_isNClique ht2_mem) hd_h2_4
      have hcard5 : ({h₂, h₁, y, g', m} : Finset (Finset V)).card = 5 := by
        have h1 : h₁ ∉ ({y, g', m} : Finset (Finset V)) :=
          not_mem_of_disjoint_packEdges (cfg.helperOf_isNClique ht1_mem) hd_h1_yg'm
        have h2 : h₂ ∉ ({h₁, y, g', m} : Finset (Finset V)) :=
          not_mem_of_disjoint_packEdges (cfg.helperOf_isNClique ht2_mem) hd_h2_4
        rw [Finset.card_insert_of_notMem h2, Finset.card_insert_of_notMem h1, hcard_yg'm]
      have hS_sub : ({t, t', t₁, t₂} : Finset (Finset V)) ⊆ cfg.T := by
        intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl | rfl | rfl <;> assumption
      have hS_card : ({t, t', t₁, t₂} : Finset (Finset V)).card ≤ 4 := by
        calc
          ({t, t', t₁, t₂} : Finset (Finset V)).card ≤ 1 + ({t', t₁, t₂} : Finset (Finset V)).card :=
            by simpa [Nat.add_comm] using Finset.card_insert_le t {t', t₁, t₂}
          _ ≤ 1 + (1 + ({t₁, t₂} : Finset (Finset V)).card) :=
            Nat.add_le_add_left (by simpa [Nat.add_comm] using Finset.card_insert_le t' {t₁, t₂}) 1
          _ ≤ 1 + (1 + (1 + ({t₂} : Finset (Finset V)).card)) :=
            Nat.add_le_add_left (Nat.add_le_add_left
              (by simpa [Nat.add_comm] using Finset.card_insert_le t₁ {t₂}) 1) 1
          _ = 4 := by rw [Finset.card_singleton]
      have hH_disj : Disjoint (packEdges ({h₂, h₁, y, g', m} : Finset (Finset V)))
          (packEdges (cfg.T \ {t, t', t₁, t₂})) := by
        rw [Finset.disjoint_left]
        intro e he1 he2
        rcases mem_packEdges.mp he1 with ⟨s, hs, hes⟩
        rcases mem_packEdges.mp he2 with ⟨q, hq, heq⟩
        rcases Finset.mem_sdiff.mp hq with ⟨hqT, hqn⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hqn hs
        push Not at hqn
        rcases hqn with ⟨hqt, hqt', hqt1, hqt2⟩
        rcases hs with rfl | rfl | rfl | rfl | rfl
        · exact Finset.disjoint_left.mp (cfg.helperOf_inter_T ht2_mem hqT hqt2) hes heq
        · exact Finset.disjoint_left.mp (cfg.helperOf_inter_T ht1_mem hqT hqt1) hes heq
        · rcases cfg.Q_inter_T hyQ hqT with ⟨h, _⟩ | ⟨_, hd⟩
          · exact hqt h
          · exact Finset.disjoint_left.mp hd hes heq
        · dsimp only [g'] at hes; rw [triEdges_triple hxu'.symm hu'a' hxa'] at hes
          simp only [Finset.mem_insert, Finset.mem_singleton] at hes
          rcases hes with rfl | rfl | rfl
          · exact Finset.disjoint_left.mp (cfg.hT_pack.2 ht1T hqT hqt1.symm) heg_t1 heq
          · exact Finset.disjoint_left.mp (cfg.hT_pack.2 ht'T hqT hqt'.symm)
              (by rw [ht'_eqL, triEdges_triple hu'v hu'a' hva']; simp) heq
          · have h1 : s(x, a') ∈ triEdges z ∩ packEdges cfg.T :=
              Finset.mem_inter.mpr ⟨by rw [hz_eq, triEdges_triple hxv hxa' hva']; simp,
                mem_packEdges.mpr ⟨q, hqT, heq⟩⟩
            rw [(cfg.heW_mem z hzW).1, Finset.mem_singleton, he'_eq, Sym2.eq_iff] at h1
            rcases h1 with ⟨h', _⟩ | ⟨h', _⟩ <;> [exact hxv h'; exact hxa' h']
        · dsimp only [m] at hes; rw [triEdges_triple huv hu'u.symm hu'v.symm] at hes
          simp only [Finset.mem_insert, Finset.mem_singleton] at hes
          rcases hes with rfl | rfl | rfl
          · exact Finset.disjoint_left.mp (cfg.hT_pack.2 htT hqT hqt.symm)
              (by rw [ht_eqL, triEdges_triple huv huw hvw]; simp) heq
          · exact Finset.disjoint_left.mp (cfg.hT_pack.2 ht2T hqT hqt2.symm) hem_t2 heq
          · exact Finset.disjoint_left.mp (cfg.hT_pack.2 ht'T hqT hqt'.symm)
              (by rw [ht'_eqL, triEdges_triple hu'v hu'a' hva']; simp [Sym2.eq_swap]) heq
      exact not_swap_packing_of_max cfg.hT_pack cfg.hT_max hS_sub hpack5 hH_disj (by omega)
    · -- Subcase B3c (`¬ Disjoint (triEdges h₁) (triEdges h₂)`):
      -- `{t₁, t₂} = {tQ (yW z₁), tW z₁}` for some `z₁ ∈ W`! Use `{k_y, z, m, h₂}` (+ `h₃` if needed)!
      rcases cfg.helperOf_not_disjoint_iff ht1_mem ht2_mem ht12 hd12 with ⟨z₁, hz1W, hpair12⟩
      -- Build `k := {u, w, x}`
      have hk_tri : G.IsNClique 3 ({u, w, x} : Finset V) := by
        apply isNClique_three_of_adj
        · exact adj_of_pair_mem_triEdges (cfg.hT_pack.1 t htT)
            (by rw [ht_eqL, triEdges_triple huv huw hvw]; simp)
        · exact hfy_G
        · exact (G.adj_comm _ _).mp (adj_of_pair_mem_triEdges (cfg.hQ_pack.1 y hyQ)
            (by rw [hy_eqL, triEdges_triple hxv hxw hvw]; simp))
      let k : Finset V := {u, w, x}
      have hk_edges : triEdges k = {s(u, w), s(u, x), s(w, x)} := triEdges_triple huw hxu.symm hxw.symm
      -- Pairwise edge-disjointness of `k, z, m`
      have hd_kz : Disjoint (triEdges k) (triEdges z) := by
        rw [disjoint_triEdges_iff, hz_eq]
        have hsub : k ∩ ({x, v, a'} : Finset V) ⊆ {x} := by
          intro c hc; rw [Finset.mem_inter] at hc
          simp only [k, Finset.mem_insert, Finset.mem_singleton] at hc ⊢
          rcases hc.1 with rfl | rfl | rfl <;> rcases hc.2 with h | h | h
          · exact absurd h.symm hxu
          · exact absurd h huv
          · exact absurd h.symm ha'_nu
          · exact absurd h.symm hxw
          · exact absurd h.symm hvw
          · exact absurd h.symm ha'_nw
          · rfl
          · rfl
          · rfl
        exact (Finset.card_le_card hsub).trans (by rw [Finset.card_singleton])
      have hd_km : Disjoint (triEdges k) (triEdges m) := by
        rw [disjoint_triEdges_iff]
        have hsub : k ∩ m ⊆ {u} := by
          intro c hc; rw [Finset.mem_inter] at hc
          simp only [k, m, Finset.mem_insert, Finset.mem_singleton] at hc ⊢
          rcases hc.1 with rfl | rfl | rfl <;> rcases hc.2 with h | h | h
          · rfl
          · rfl
          · rfl
          · exact absurd h.symm huw
          · exact absurd h.symm hvw
          · exact absurd h.symm hu'w
          · exact absurd h hxu
          · exact absurd h hxv
          · exact absurd h hxu'
        exact (Finset.card_le_card hsub).trans (by rw [Finset.card_singleton])
      have hd_zm : Disjoint (triEdges z) (triEdges m) := by
        rw [disjoint_triEdges_iff, hz_eq]
        have hsub : ({x, v, a'} : Finset V) ∩ m ⊆ {v} := by
          intro c hc; rw [Finset.mem_inter] at hc
          simp only [m, Finset.mem_insert, Finset.mem_singleton] at hc ⊢
          rcases hc.1 with rfl | rfl | rfl <;> rcases hc.2 with h | h | h
          · exact absurd h hxu
          · exact absurd h hxv
          · exact absurd h hxu'
          · exact absurd h.symm huv
          · rfl
          · exact absurd h.symm hu'v
          · exact absurd h ha'_nu
          · exact absurd h.symm hva'
          · exact absurd h.symm hu'a'
        exact (Finset.card_le_card hsub).trans (by rw [Finset.card_singleton])
      -- Prove `s(u, x) ∉ triEdges h₂` (using `paired_oppEdge_in_tQ` on `(t₂, t₁)`!)
      have hfy_nh2 : s(u, x) ∉ triEdges h₂ := by
        intro hfy_h2
        rcases cfg.helperOf_quad ht2_mem with ⟨U₂, V₂, W₂₀, X₂, hU2V2, hU2W20, hV2W20,
          hX2U2, hX2V2, hX2W20, ht2_eq, hh2_eq, _, _⟩
        have hh2_eqL : h₂ = {X₂, V₂, W₂₀} := hh2_eq
        have hU2_in : U₂ ∈ s(u, u') := by
          have h' := hem_t2
          rw [ht2_eq, triEdges_triple hU2V2 hU2W20 hV2W20] at h'
          simp only [Finset.mem_insert, Finset.mem_singleton] at h'
          rcases h' with h | h | h
          · rw [h]; simp
          · rw [h]; simp
          · exfalso; exact hem_nh2 (by rw [hh2_eq, triEdges_triple hX2V2 hX2W20 hV2W20, h]; simp)
        have hX2_in : X₂ ∈ s(u, x) := by
          have h' := hfy_h2
          rw [hh2_eqL, triEdges_triple hX2V2 hX2W20 hV2W20] at h'
          simp only [Finset.mem_insert, Finset.mem_singleton] at h'
          rcases h' with h | h | h
          · rw [h]; simp
          · rw [h]; simp
          · exfalso
            -- `s(u, x) = s(V₂, W₂₀) ∈ triEdges t₂`, so `t₂ = {u, u', x}` → `s(u', x) ∈ triEdges t₂`, contradicting `t₁ ≠ t₂`!
            have hux_t2 : s(u, x) ∈ triEdges t₂ := by
              rw [ht2_eq, triEdges_triple hU2V2 hU2W20 hV2W20, h]; simp
            have hx_t2 : x ∈ t₂ := mem_of_mem_triEdges hux_t2 (by simp)
            have hu'_t2 : u' ∈ t₂ := mem_of_mem_triEdges hem_t2 (by simp)
            exact Finset.disjoint_left.mp (cfg.hT_pack.2 ht1T ht2T ht12) heg_t1
              (pair_mem_triEdges.mpr ⟨hu'_t2, hx_t2, hxu'.symm⟩)
        have hu_t2 : u ∈ t₂ := mem_of_mem_triEdges hem_t2 (by simp)
        have hu_h2 : u ∈ h₂ := mem_of_mem_triEdges hfy_h2 (by simp)
        have hU2_ne_u : U₂ ≠ u := by
          intro h; subst h
          rw [hh2_eqL] at hu_h2; simp only [Finset.mem_insert, Finset.mem_singleton] at hu_h2
          rcases hu_h2 with h' | h' | h' <;> [exact hX2U2 h'.symm; exact hU2V2 h'; exact hU2W20 h']
        have hX2_ne_u : X₂ ≠ u := by
          intro h; subst h
          rw [ht2_eq] at hu_t2; simp only [Finset.mem_insert, Finset.mem_singleton] at hu_t2
          rcases hu_t2 with h' | h' | h' <;> [exact hX2U2 h'; exact hX2V2 h'; exact hX2W20 h']
        have hU2_eq : U₂ = u' := by
          rcases Sym2.mem_iff.mp hU2_in with h | h <;> [exact absurd h hU2_ne_u; exact h]
        have hX2_eq : X₂ = x := by
          rcases Sym2.mem_iff.mp hX2_in with h | h <;> [exact absurd h hX2_ne_u; exact h]
        have hpair21 : (t₂ = cfg.tQ (cfg.yW z₁) ∧ t₁ = cfg.tW z₁) ∨
                       (t₂ = cfg.tW z₁ ∧ t₁ = cfg.tQ (cfg.yW z₁)) := by
          rcases hpair12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr ⟨h2, h1⟩
          · exact Or.inl ⟨h2, h1⟩
        have hfa_opp : s(u', x) ∈ oppEdgeSet t₂ (cfg.helperOf t₂) := by
          rw [hh2_eq, ht2_eq, oppEdgeSet_quad hU2V2 hU2W20 hX2U2 hX2V2 hX2W20, hU2_eq, hX2_eq]
          exact Finset.mem_singleton_self _
        rcases cfg.paired_oppEdge_in_tQ hz1W hpair21 hfa_opp heg_t1 heg_nh1 with ⟨f', hf'_opp, hf'_tQ⟩
        have hz1_W1 : z₁ ∈ W1 := by
          by_contra hz1_nW1
          rcases hW1_max z₁ (Finset.mem_sdiff.mpr ⟨hz1W, hz1_nW1⟩) with ⟨f'', hf''_opp, _, _, hf''_ntQ⟩
          rcases cfg.quad_W_local hz1W with ⟨u₁', q₁', a₁', p₁', huq, hua, _, hpu, hpq, hpa, ht1'e, hz1e, _⟩
          rw [ht1'e, hz1e, oppEdgeSet_quad huq hua hpu hpq hpa, Finset.mem_singleton] at hf'_opp hf''_opp
          rw [hf'_opp, ← hf''_opp] at hf'_tQ
          exact hf''_ntQ hf'_tQ
        rcases hpair21 with ⟨ht2_eq_z1, _⟩ | ⟨_, ht1_eq_z1⟩
        · exact hem_nC1 (hC1_W1 z₁ hz1_W1 (ht2_eq_z1 ▸ hem_t2))
        · exact heg_nC1 (hC1_W1 z₁ hz1_W1 (ht1_eq_z1 ▸ heg_t1))
      -- Also `s(u, x) ∉ triEdges t₁` and `s(u, x) ∉ triEdges t₂`!
      have hfy_nt1 : s(u, x) ∉ triEdges t₁ := by
        intro h
        have hu_t1 : u ∈ t₁ := mem_of_mem_triEdges h (by simp)
        have hu'_t1 : u' ∈ t₁ := mem_of_mem_triEdges heg_t1 (by simp)
        exact Finset.disjoint_left.mp (cfg.hT_pack.2 ht1T ht2T ht12)
          (pair_mem_triEdges.mpr ⟨hu_t1, hu'_t1, hu'u.symm⟩) hem_t2
      -- Pack `{h₂, k, z, m}` of size 4!
      have hpack_m : IsFinPacking G ({m} : Finset (Finset V)) :=
        ⟨fun s hs => by rw [Finset.mem_singleton.mp hs]; exact hm_tri, by simp⟩
      have hd_zm_p : Disjoint (triEdges z) (packEdges ({m} : Finset (Finset V))) := by
        simpa [packEdges] using hd_zm
      have hpack_zm : IsFinPacking G ({z, m} : Finset (Finset V)) :=
        isFinPacking_insert hpack_m (cfg.hW_pack.1 z hzW) hd_zm_p
      have hd_k_zm : Disjoint (triEdges k) (packEdges ({z, m} : Finset (Finset V))) := by
        rw [Finset.disjoint_right]
        intro e he hek
        rcases mem_packEdges.mp he with ⟨s, hs, hes⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl
        · exact Finset.disjoint_left.mp hd_kz hek hes
        · exact Finset.disjoint_left.mp hd_km hek hes
      have hpack_kzm : IsFinPacking G ({k, z, m} : Finset (Finset V)) :=
        isFinPacking_insert hpack_zm hk_tri hd_k_zm
      have hcard_kzm : ({k, z, m} : Finset (Finset V)).card = 3 := by
        have h1 : z ∉ ({m} : Finset (Finset V)) := not_mem_of_disjoint_packEdges (cfg.hW_pack.1 z hzW) hd_zm_p
        have h2 : k ∉ ({z, m} : Finset (Finset V)) := not_mem_of_disjoint_packEdges hk_tri hd_k_zm
        rw [Finset.card_insert_of_notMem h2, Finset.card_insert_of_notMem h1, Finset.card_singleton]
      -- Helper: for ANY `t₀ ∈ (TQ ∪ TW) \ {t, t'}` with `t₀ ≠ t₂`, check `helperOf t₀` vs `{k, z, m}`!
      have hd_h2_kzm : Disjoint (triEdges h₂) (packEdges ({k, z, m} : Finset (Finset V))) := by
        rw [Finset.disjoint_left]
        intro e heh2 heH
        rcases mem_packEdges.mp heH with ⟨s, hs, hes⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl | rfl
        · rw [hk_edges] at hes
          simp only [Finset.mem_insert, Finset.mem_singleton] at hes
          rcases hes with rfl | rfl | rfl
          · exact Finset.disjoint_left.mp (cfg.helperOf_inter_T ht2_mem htT ht2_nt.symm) heh2
              (by rw [ht_eqL, triEdges_triple huv huw hvw]; simp)
          · exact hfy_nh2 heh2
          · exact Finset.disjoint_left.mp hdisj2.1 heh2
              (by rw [hy_eq, triEdges_triple hxv hxw hvw]; simp [Sym2.eq_swap])
        · rw [hz_eq, triEdges_triple hxv hxa' hva'] at hes
          simp only [Finset.mem_insert, Finset.mem_singleton] at hes
          rcases hes with rfl | rfl | rfl
          · exact Finset.disjoint_left.mp hdisj2.1 heh2
              (by rw [hy_eq, triEdges_triple hxv hxw hvw]; simp)
          · exact hdisj2.2.1 heh2
          · exact Finset.disjoint_left.mp (cfg.helperOf_inter_T ht2_mem ht'T ht2_nt'.symm) heh2
              (by rw [ht'_eqL, triEdges_triple hu'v hu'a' hva']; simp)
        · rcases hdisj2.2.2 e heh2 (Finset.mem_union_right _ hes) with rfl | rfl
          · exact Finset.disjoint_left.mp (cfg.helperOf_inter_T ht2_mem ht1T ht12) heh2 heg_t1
          · exact hem_nh2 heh2
      have hpack4 : IsFinPacking G ({h₂, k, z, m} : Finset (Finset V)) :=
        isFinPacking_insert hpack_kzm (cfg.helperOf_isNClique ht2_mem) hd_h2_kzm
      have hcard4 : ({h₂, k, z, m} : Finset (Finset V)).card = 4 := by
        have h1 : h₂ ∉ ({k, z, m} : Finset (Finset V)) :=
          not_mem_of_disjoint_packEdges (cfg.helperOf_isNClique ht2_mem) hd_h2_kzm
        rw [Finset.card_insert_of_notMem h1, hcard_kzm]
      -- Split on whether `s(u, x) ∈ packEdges (cfg.T \ {t, t', t₂})`!
      by_cases hfy_rest : s(u, x) ∈ packEdges (cfg.T \ {t, t', t₂})
      · -- `s(u, x) ∈ triEdges t₃` (`t₃ ∈ T \ {t, t', t₂}`, automatically `t₃ ≠ t₁`!):
        -- Swap `{t, t', t₂, t₃}` (size ≤ 4) for `{h₃, h₂, k, z, m}` (size 5)!
        rcases mem_packEdges.mp hfy_rest with ⟨t₃, ht3_sdiff, hfy_t3⟩
        rcases Finset.mem_sdiff.mp ht3_sdiff with ⟨ht3T, ht3n⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht3n
        push Not at ht3n
        rcases ht3n with ⟨ht3_nt, ht3_nt', ht3_nt2⟩
        have ht3_nt1 : t₃ ≠ t₁ := fun h => hfy_nt1 (h ▸ hfy_t3)
        rcases cfg.mem_TQ_TW_and_not_helper_of_not_C1 hC1_base ht3T hfy_t3 hfy_nC1 with ⟨ht3_mem, hfy_nh3⟩
        let h₃ := cfg.helperOf t₃
        -- `h₃` is disjoint from `h₂` (since `h₂` is already paired with `h₁` via `z₁`, and `t₃ ≠ t₁`!)
        have hd_h3_h2 : Disjoint (triEdges h₃) (triEdges h₂) := by
          by_contra hnd
          rcases cfg.helperOf_not_disjoint_iff ht3_mem ht2_mem ht3_nt2 hnd with ⟨z₀, hz0W, hpair32⟩
          rcases hpair12 with ⟨ht1_eq_z1, ht2_eq_z1⟩ | ⟨ht1_eq_z1, ht2_eq_z1⟩
          · rcases hpair32 with ⟨ht3_eq_z0, ht2_eq_z0⟩ | ⟨ht3_eq_z0, ht2_eq_z0⟩
            · have hz_eq' : z₀ = z₁ := cfg.tW_inj z₀ hz0W z₁ hz1W (ht2_eq_z0.symm.trans ht2_eq_z1)
              exact ht3_nt1 (ht3_eq_z0.trans (by rw [hz_eq', ← ht1_eq_z1]))
            · exact cfg.tW_ne_tQ hz1W (cfg.hyW_mem z₀ hz0W) (ht2_eq_z1.symm.trans ht2_eq_z0)
          · rcases hpair32 with ⟨ht3_eq_z0, ht2_eq_z0⟩ | ⟨ht3_eq_z0, ht2_eq_z0⟩
            · exact cfg.tW_ne_tQ hz0W (cfg.hyW_mem z₁ hz1W) (ht2_eq_z0.symm.trans ht2_eq_z1)
            · have hy_eq' : cfg.yW z₀ = cfg.yW z₁ :=
                cfg.tQ_inj _ (cfg.hyW_mem z₀ hz0W) _ (cfg.hyW_mem z₁ hz1W) (ht2_eq_z0.symm.trans ht2_eq_z1)
              have hz_eq' : z₀ = z₁ := cfg.yW_inj z₀ hz0W z₁ hz1W hy_eq'
              exact ht3_nt1 (ht3_eq_z0.trans (by rw [hz_eq', ← ht1_eq_z1]))
        have hdisj3 := cfg.B1_helper_disj_ygm hzW huv huw hvw hxv hu'v hu'a' hva' hxu' hxa' hu'u
          ht_eq hr_eq ht'_eq hz_eq he'_eq ht3_mem ht3_nt ht3_nt'
        have hd_h3_4 : Disjoint (triEdges h₃) (packEdges ({h₂, k, z, m} : Finset (Finset V))) := by
          rw [Finset.disjoint_left]
          intro e heh3 heH
          rcases mem_packEdges.mp heH with ⟨s, hs, hes⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hs
          rcases hs with rfl | rfl | rfl | rfl
          · exact Finset.disjoint_left.mp hd_h3_h2 heh3 hes
          · rw [hk_edges] at hes
            simp only [Finset.mem_insert, Finset.mem_singleton] at hes
            rcases hes with rfl | rfl | rfl
            · exact Finset.disjoint_left.mp (cfg.helperOf_inter_T ht3_mem htT ht3_nt.symm) heh3
                (by rw [ht_eqL, triEdges_triple huv huw hvw]; simp)
            · exact hfy_nh3 heh3
            · exact Finset.disjoint_left.mp hdisj3.1 heh3
                (by rw [hy_eq, triEdges_triple hxv hxw hvw]; simp [Sym2.eq_swap])
          · rw [hz_eq, triEdges_triple hxv hxa' hva'] at hes
            simp only [Finset.mem_insert, Finset.mem_singleton] at hes
            rcases hes with rfl | rfl | rfl
            · exact Finset.disjoint_left.mp hdisj3.1 heh3
                (by rw [hy_eq, triEdges_triple hxv hxw hvw]; simp)
            · exact hdisj3.2.1 heh3
            · exact Finset.disjoint_left.mp (cfg.helperOf_inter_T ht3_mem ht'T ht3_nt'.symm) heh3
                (by rw [ht'_eqL, triEdges_triple hu'v hu'a' hva']; simp)
          · rcases hdisj3.2.2 e heh3 (Finset.mem_union_right _ hes) with rfl | rfl
            · exact Finset.disjoint_left.mp (cfg.helperOf_inter_T ht3_mem ht1T ht3_nt1.symm) heh3 heg_t1
            · exact Finset.disjoint_left.mp (cfg.helperOf_inter_T ht3_mem ht2T ht3_nt2.symm) heh3 hem_t2
        have hpack5 : IsFinPacking G ({h₃, h₂, k, z, m} : Finset (Finset V)) :=
          isFinPacking_insert hpack4 (cfg.helperOf_isNClique ht3_mem) hd_h3_4
        have hcard5 : ({h₃, h₂, k, z, m} : Finset (Finset V)).card = 5 := by
          have h1 : h₃ ∉ ({h₂, k, z, m} : Finset (Finset V)) :=
            not_mem_of_disjoint_packEdges (cfg.helperOf_isNClique ht3_mem) hd_h3_4
          rw [Finset.card_insert_of_notMem h1, hcard4]
        have hS_sub : ({t, t', t₂, t₃} : Finset (Finset V)) ⊆ cfg.T := by
          intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
          rcases hs with rfl | rfl | rfl | rfl <;> assumption
        have hS_card : ({t, t', t₂, t₃} : Finset (Finset V)).card ≤ 4 := by
          calc
            ({t, t', t₂, t₃} : Finset (Finset V)).card ≤ 1 + ({t', t₂, t₃} : Finset (Finset V)).card :=
              by simpa [Nat.add_comm] using Finset.card_insert_le t {t', t₂, t₃}
            _ ≤ 1 + (1 + ({t₂, t₃} : Finset (Finset V)).card) :=
              Nat.add_le_add_left (by simpa [Nat.add_comm] using Finset.card_insert_le t' {t₂, t₃}) 1
            _ ≤ 1 + (1 + (1 + ({t₃} : Finset (Finset V)).card)) :=
              Nat.add_le_add_left (Nat.add_le_add_left
                (by simpa [Nat.add_comm] using Finset.card_insert_le t₂ {t₃}) 1) 1
            _ = 4 := by rw [Finset.card_singleton]
        have hH_disj : Disjoint (packEdges ({h₃, h₂, k, z, m} : Finset (Finset V)))
            (packEdges (cfg.T \ {t, t', t₂, t₃})) := by
          rw [Finset.disjoint_left]
          intro e he1 he2
          rcases mem_packEdges.mp he1 with ⟨s, hs, hes⟩
          rcases mem_packEdges.mp he2 with ⟨q, hq, heq⟩
          rcases Finset.mem_sdiff.mp hq with ⟨hqT, hqn⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hqn hs
          push Not at hqn
          rcases hqn with ⟨hqt, hqt', hqt2, hqt3⟩
          rcases hs with rfl | rfl | rfl | rfl | rfl
          · exact Finset.disjoint_left.mp (cfg.helperOf_inter_T ht3_mem hqT hqt3) hes heq
          · exact Finset.disjoint_left.mp (cfg.helperOf_inter_T ht2_mem hqT hqt2) hes heq
          · rw [hk_edges] at hes
            simp only [Finset.mem_insert, Finset.mem_singleton] at hes
            rcases hes with rfl | rfl | rfl
            · exact Finset.disjoint_left.mp (cfg.hT_pack.2 htT hqT hqt.symm)
                (by rw [ht_eqL, triEdges_triple huv huw hvw]; simp) heq
            · exact Finset.disjoint_left.mp (cfg.hT_pack.2 ht3T hqT hqt3.symm) hfy_t3 heq
            · rcases cfg.Q_inter_T hyQ hqT with ⟨h, _⟩ | ⟨_, hd⟩
              · exact hqt h
              · exact Finset.disjoint_left.mp hd
                  (by rw [hy_eqL, triEdges_triple hxv hxw hvw]; simp [Sym2.eq_swap]) heq
          · rcases cfg.W_inter_T hzW hqT with ⟨h, _⟩ | ⟨_, hd⟩
            · exact hqt' h
            · exact Finset.disjoint_left.mp hd hes heq
          · dsimp only [m] at hes; rw [triEdges_triple huv hu'u.symm hu'v.symm] at hes
            simp only [Finset.mem_insert, Finset.mem_singleton] at hes
            rcases hes with rfl | rfl | rfl
            · exact Finset.disjoint_left.mp (cfg.hT_pack.2 htT hqT hqt.symm)
                (by rw [ht_eqL, triEdges_triple huv huw hvw]; simp) heq
            · exact Finset.disjoint_left.mp (cfg.hT_pack.2 ht2T hqT hqt2.symm) hem_t2 heq
            · exact Finset.disjoint_left.mp (cfg.hT_pack.2 ht'T hqT hqt'.symm)
                (by rw [ht'_eqL, triEdges_triple hu'v hu'a' hva']; simp [Sym2.eq_swap]) heq
        exact not_swap_packing_of_max cfg.hT_pack cfg.hT_max hS_sub hpack5 hH_disj (by omega)
      · -- `s(u, x) ∉ packEdges (T \ {t, t', t₂})`: swap `{t, t', t₂}` (size ≤ 3) for `{h₂, k, z, m}` (size 4)!
        have hS_sub : ({t, t', t₂} : Finset (Finset V)) ⊆ cfg.T := by
          intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
          rcases hs with rfl | rfl | rfl <;> assumption
        have hS_card : ({t, t', t₂} : Finset (Finset V)).card ≤ 3 := by
          calc
            ({t, t', t₂} : Finset (Finset V)).card ≤ 1 + ({t', t₂} : Finset (Finset V)).card :=
              by simpa [Nat.add_comm] using Finset.card_insert_le t {t', t₂}
            _ ≤ 1 + (1 + ({t₂} : Finset (Finset V)).card) :=
              Nat.add_le_add_left (by simpa [Nat.add_comm] using Finset.card_insert_le t' {t₂}) 1
            _ = 3 := by rw [Finset.card_singleton]
        have hH_disj : Disjoint (packEdges ({h₂, k, z, m} : Finset (Finset V)))
            (packEdges (cfg.T \ {t, t', t₂})) := by
          rw [Finset.disjoint_left]
          intro e he1 he2
          rcases mem_packEdges.mp he1 with ⟨s, hs, hes⟩
          rcases mem_packEdges.mp he2 with ⟨q, hq, heq⟩
          rcases Finset.mem_sdiff.mp hq with ⟨hqT, hqn⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hqn hs
          push Not at hqn
          rcases hqn with ⟨hqt, hqt', hqt2⟩
          rcases hs with rfl | rfl | rfl | rfl
          · exact Finset.disjoint_left.mp (cfg.helperOf_inter_T ht2_mem hqT hqt2) hes heq
          · rw [hk_edges] at hes
            simp only [Finset.mem_insert, Finset.mem_singleton] at hes
            rcases hes with rfl | rfl | rfl
            · exact Finset.disjoint_left.mp (cfg.hT_pack.2 htT hqT hqt.symm)
                (by rw [ht_eqL, triEdges_triple huv huw hvw]; simp) heq
            · exact hfy_rest (mem_packEdges.mpr ⟨q, hq, heq⟩)
            · rcases cfg.Q_inter_T hyQ hqT with ⟨h, _⟩ | ⟨_, hd⟩
              · exact hqt h
              · exact Finset.disjoint_left.mp hd
                  (by rw [hy_eqL, triEdges_triple hxv hxw hvw]; simp [Sym2.eq_swap]) heq
          · rcases cfg.W_inter_T hzW hqT with ⟨h, _⟩ | ⟨_, hd⟩
            · exact hqt' h
            · exact Finset.disjoint_left.mp hd hes heq
          · dsimp only [m] at hes; rw [triEdges_triple huv hu'u.symm hu'v.symm] at hes
            simp only [Finset.mem_insert, Finset.mem_singleton] at hes
            rcases hes with rfl | rfl | rfl
            · exact Finset.disjoint_left.mp (cfg.hT_pack.2 htT hqT hqt.symm)
                (by rw [ht_eqL, triEdges_triple huv huw hvw]; simp) heq
            · exact Finset.disjoint_left.mp (cfg.hT_pack.2 ht2T hqT hqt2.symm) hem_t2 heq
            · exact Finset.disjoint_left.mp (cfg.hT_pack.2 ht'T hqT hqt'.symm)
                (by rw [ht'_eqL, triEdges_triple hu'v hu'a' hva']; simp [Sym2.eq_swap]) heq
        exact not_swap_packing_of_max cfg.hT_pack cfg.hT_max hS_sub hpack4 hH_disj (by omega)

/-- Case A of `bound_B1`: if a triangle `m` avoids `C` (which covers `T \ (TQ ∪ TW)`, all shared blue
edges `eQ, eW`, and every existing opposite edge of every hit `t ∈ S_m`), and the helpers of `S_m`
are pairwise edge-disjoint, then `(T \ S_m) ∪ helperOf(S_m) ∪ {m}` contradicts maximality of `T`! -/
lemma B1_caseA {C : Finset (Sym2 V)}
    (hC_base : packEdges (cfg.T \ (cfg.TQ ∪ cfg.TW)) ∪ cfg.Q.image cfg.eQ ∪ cfg.W.image cfg.eW ⊆ C)
    {m : Finset V} (hm : G.IsNClique 3 m) (hm_nC : ∀ e ∈ triEdges m, e ∉ C)
    (hC_opp : ∀ t ∈ cfg.T, ¬ Disjoint (triEdges m) (triEdges t) →
      ∀ f ∈ oppEdgeSet t (cfg.helperOf t), f ∈ G.edgeSet → f ∈ C)
    (hpair_disj : ∀ t₁ ∈ cfg.T, ¬ Disjoint (triEdges m) (triEdges t₁) →
      ∀ t₂ ∈ cfg.T, ¬ Disjoint (triEdges m) (triEdges t₂) → t₁ ≠ t₂ →
      Disjoint (triEdges (cfg.helperOf t₁)) (triEdges (cfg.helperOf t₂))) : False := by
  classical
  let Sm : Finset (Finset V) := cfg.T.filter (fun t => ¬ Disjoint (triEdges m) (triEdges t))
  have hSm_sub_T : Sm ⊆ cfg.T := Finset.filter_subset _ _
  have hSm_sub_TQW : Sm ⊆ cfg.TQ ∪ cfg.TW := by
    intro t ht
    rcases Finset.mem_filter.mp ht with ⟨htT, hnd⟩
    rcases Finset.not_disjoint_iff.mp hnd with ⟨e, hem, het⟩
    exact (cfg.mem_TQ_TW_and_not_helper_of_not_C1 hC_base htT het (hm_nC e hem)).1
  -- `helperOf` is injective on `Sm` (since distinct elements of `Sm` have edge-disjoint helpers!)
  have hinj : Set.InjOn cfg.helperOf (Sm : Set (Finset V)) := by
    intro t₁ ht1 t₂ ht2 heq
    by_contra hne
    rcases Finset.mem_filter.mp ht1 with ⟨ht1T, hnd1⟩
    rcases Finset.mem_filter.mp ht2 with ⟨ht2T, hnd2⟩
    have hd := hpair_disj t₁ ht1T hnd1 t₂ ht2T hnd2 hne
    rw [heq] at hd
    have hne_e : (triEdges (cfg.helperOf t₂)).Nonempty :=
      Finset.card_pos.mp (by rw [card_triEdges_of_isNClique (cfg.helperOf_isNClique (hSm_sub_TQW ht2))]; omega)
    rcases hne_e with ⟨e, he⟩
    exact Finset.disjoint_left.mp hd he he
  let H0 : Finset (Finset V) := Sm.image cfg.helperOf
  have hH0_card : H0.card = Sm.card := Finset.card_image_of_injOn hinj
  have hH0_pack : IsFinPacking G H0 := by
    refine ⟨?_, ?_⟩
    · intro h hh
      rcases Finset.mem_image.mp hh with ⟨t, ht, rfl⟩
      exact cfg.helperOf_isNClique (hSm_sub_TQW ht)
    · intro h₁ hh1 h₂ hh2 hne
      rcases Finset.mem_image.mp hh1 with ⟨t₁, ht1, rfl⟩
      rcases Finset.mem_image.mp hh2 with ⟨t₂, ht2, rfl⟩
      have htne : t₁ ≠ t₂ := fun h => hne (by rw [h])
      rcases Finset.mem_filter.mp ht1 with ⟨ht1T, hnd1⟩
      rcases Finset.mem_filter.mp ht2 with ⟨ht2T, hnd2⟩
      exact hpair_disj t₁ ht1T hnd1 t₂ ht2T hnd2 htne
  -- `m` is edge-disjoint from `packEdges H0`! (Else opposite edge of `(t, helperOf t)` lies in `m ∩ C`!)
  have hd_m_H0 : Disjoint (triEdges m) (packEdges H0) := by
    rw [Finset.disjoint_left]
    intro e hem heH0
    rcases mem_packEdges.mp heH0 with ⟨h, hh, heh⟩
    rcases Finset.mem_image.mp hh with ⟨t, htSm, rfl⟩
    rcases Finset.mem_filter.mp htSm with ⟨htT, hnd⟩
    rcases Finset.not_disjoint_iff.mp hnd with ⟨e₁, he1m, he1t⟩
    have ht_mem := hSm_sub_TQW htSm
    rcases cfg.helperOf_quad ht_mem with ⟨u, v, w, x, huv, huw, hvw, hxu, hxv, hxw,
      ht_eq, hh_eq, _, hvw_base⟩
    have hvw_C : s(v, w) ∈ C := by
      rcases Finset.mem_union.mp hvw_base with h' | h'
      · exact hC_base (Finset.mem_union_left _ (Finset.mem_union_right _ h'))
      · exact hC_base (Finset.mem_union_right _ h')
    have he1_A : e₁ ∈ ({s(u, v), s(u, w)} : Finset (Sym2 V)) := by
      rw [ht_eq, triEdges_triple huv huw hvw] at he1t
      simp only [Finset.mem_insert, Finset.mem_singleton] at he1t ⊢
      rcases he1t with rfl | rfl | rfl
      · left; rfl
      · right; rfl
      · exact absurd hvw_C (hm_nC _ he1m)
    have he_B : e ∈ ({s(x, v), s(x, w)} : Finset (Sym2 V)) := by
      rw [hh_eq, triEdges_triple hxv hxw hvw] at heh
      simp only [Finset.mem_insert, Finset.mem_singleton] at heh ⊢
      rcases heh with rfl | rfl | rfl
      · left; rfl
      · right; rfl
      · exact absurd hvw_C (hm_nC _ hem)
    have hux_m : s(u, x) ∈ triEdges m := opposite_edge_of_hits_both hxu ⟨e₁, he1_A, he1m⟩ ⟨e, he_B, hem⟩
    have hux_opp : s(u, x) ∈ oppEdgeSet t (cfg.helperOf t) := by
      rw [hh_eq, ht_eq, oppEdgeSet_quad huv huw hxu hxv hxw]; exact Finset.mem_singleton_self _
    have hux_C : s(u, x) ∈ C := hC_opp t htT hnd _ hux_opp (mem_edgeSet_of_mem_triEdges hm hux_m)
    exact hm_nC _ hux_m hux_C
  -- Build `H := insert m H0` of size `Sm.card + 1`, disjoint from `T \ Sm`!
  have hH_pack : IsFinPacking G (insert m H0) := isFinPacking_insert hH0_pack hm hd_m_H0
  have hm_nmem : m ∉ H0 := not_mem_of_disjoint_packEdges hm hd_m_H0
  have hH_card : (insert m H0).card = Sm.card + 1 := by
    rw [Finset.card_insert_of_notMem hm_nmem, hH0_card]
  have hH_disj : Disjoint (packEdges (insert m H0)) (packEdges (cfg.T \ Sm)) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases mem_packEdges.mp he1 with ⟨s, hs, hes⟩
    rcases mem_packEdges.mp he2 with ⟨q, hq, heq⟩
    rcases Finset.mem_sdiff.mp hq with ⟨hqT, hq_nSm⟩
    rcases Finset.mem_insert.mp hs with rfl | hsH0
    · apply hq_nSm
      exact Finset.mem_filter.mpr ⟨hqT, Finset.not_disjoint_iff.mpr ⟨e, hes, heq⟩⟩
    · rcases Finset.mem_image.mp hsH0 with ⟨t, htSm, rfl⟩
      have hqt : q ≠ t := fun h => hq_nSm (h ▸ htSm)
      exact Finset.disjoint_left.mp (cfg.helperOf_inter_T (hSm_sub_TQW htSm) hqT hqt) hes heq
  exact not_swap_packing_of_max cfg.hT_pack cfg.hT_max hSm_sub_T hH_pack hH_disj (by omega)

/-- Part 4 Main Theorem (`bound_B1`): `triangleCoverNumber G + cfg.Q.card + cfg.W.card ≤ 3 * cfg.T.card`. -/
lemma bound_B1 : triangleCoverNumber G + cfg.Q.card + cfg.W.card ≤ 3 * cfg.T.card := by
  classical
  let Cbase : Finset (Sym2 V) :=
    packEdges (cfg.T \ (cfg.TQ ∪ cfg.TW)) ∪ cfg.Q.image cfg.eQ ∪ cfg.W.image cfg.eW
  let GoodW1 (S : Finset (Finset V)) : Prop :=
    ∀ z ∈ S, ∀ f ∈ oppEdgeG G (cfg.tW z) z, f ∈ Cbase ∪ S.biUnion (fun z' => triEdges (cfg.tQ (cfg.yW z')))
  let validW1 : Finset (Finset (Finset V)) := cfg.W.powerset.filter GoodW1
  have hne_valid : validW1.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, by simp [GoodW1]⟩⟩
  rcases Finset.exists_max_image validW1 Finset.card hne_valid with ⟨W1, hW1_mem, hW1_card_max⟩
  have hW1_sub : W1 ⊆ cfg.W := Finset.mem_powerset.mp (Finset.mem_filter.mp hW1_mem).1
  have hW1_good : GoodW1 W1 := (Finset.mem_filter.mp hW1_mem).2
  let C1 : Finset (Sym2 V) := Cbase ∪ W1.biUnion (fun z => triEdges (cfg.tQ (cfg.yW z)))
  have hC1_base : Cbase ⊆ C1 := Finset.subset_union_left
  have hC1_W1 : ∀ z ∈ W1, triEdges (cfg.tQ (cfg.yW z)) ⊆ C1 := fun z hz =>
    (Finset.subset_biUnion_of_mem (fun z' => triEdges (cfg.tQ (cfg.yW z'))) hz).trans Finset.subset_union_right
  have hW1_max : ∀ z ∈ cfg.W \ W1, ∃ f' ∈ oppEdgeSet (cfg.tW z) z,
      f' ∈ G.edgeSet ∧ f' ∉ C1 ∧ f' ∉ triEdges (cfg.tQ (cfg.yW z)) := by
    intro z hz
    rcases Finset.mem_sdiff.mp hz with ⟨hzW, hz_nW1⟩
    have hnot_good : ¬ GoodW1 (insert z W1) := by
      intro hgood
      have hsub : insert z W1 ⊆ cfg.W := Finset.insert_subset hzW hW1_sub
      have hmem : insert z W1 ∈ validW1 := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hgood⟩
      have hle := hW1_card_max (insert z W1) hmem
      rw [Finset.card_insert_of_notMem hz_nW1] at hle
      omega
    dsimp only [GoodW1] at hnot_good
    push Not at hnot_good
    rcases hnot_good with ⟨z₀, hz0_ins, f', hf'_G_mem, hf'_n⟩
    rcases Finset.mem_insert.mp hz0_ins with rfl | hz0_W1
    · rcases Finset.mem_filter.mp hf'_G_mem with ⟨hf'_opp, hf'_G⟩
      refine ⟨f', hf'_opp, hf'_G, ?_, ?_⟩
      · intro hC1
        apply hf'_n
        rcases Finset.mem_union.mp hC1 with hb | hw
        · exact Finset.mem_union_left _ hb
        · rcases Finset.mem_biUnion.mp hw with ⟨z', hz', hfz'⟩
          exact Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨z', Finset.mem_insert_of_mem hz', hfz'⟩)
      · intro htz
        apply hf'_n
        exact Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨z₀, Finset.mem_insert_self _ _, htz⟩)
    · exfalso
      have h1 := hW1_good z₀ hz0_W1 f' hf'_G_mem
      apply hf'_n
      rcases Finset.mem_union.mp h1 with hb | hw
      · exact Finset.mem_union_left _ hb
      · rcases Finset.mem_biUnion.mp hw with ⟨z', hz', hfz'⟩
        exact Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨z', Finset.mem_insert_of_mem hz', hfz'⟩)
  -- Define `W2`, `W3`, and the cover `C`
  let W2 : Finset (Finset V) :=
    (cfg.W \ W1).filter (fun z => ∃ f ∈ oppEdgeG G (cfg.tQ (cfg.yW z)) (cfg.yW z), f ∉ C1)
  let W3 : Finset (Finset V) := (cfg.W \ W1) \ W2
  let C : Finset (Sym2 V) :=
    C1 ∪ (cfg.Q \ cfg.QW).biUnion (fun y => oppEdgeG G (cfg.tQ y) y)
      ∪ W2.biUnion (fun z => oppEdgeG G (cfg.tQ (cfg.yW z)) (cfg.yW z) ∪ oppEdgeG G (cfg.tW z) z)
      ∪ W3.biUnion (fun z => uvEdge (cfg.tQ (cfg.yW z)) (cfg.yW z) z ∪ oppEdgeG G (cfg.tW z) z)
  have hC1_sub_C : C1 ⊆ C :=
    Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  -- Step 1: `C ⊆ G.edgeSet`
  have hC_sub_G : ∀ e ∈ C, e ∈ G.edgeSet := by
    intro e he
    rcases Finset.mem_union.mp he with he | he
    · rcases Finset.mem_union.mp he with he | he
      · rcases Finset.mem_union.mp he with he | he
        · rcases Finset.mem_union.mp he with he | he
          · rcases Finset.mem_union.mp he with he | he
            · rcases Finset.mem_union.mp he with he | he
              · exact packEdges_subset_edgeSet (fun t ht => cfg.hT_pack.1 t (Finset.sdiff_subset ht)) e he
              · rcases Finset.mem_image.mp he with ⟨y, hy, rfl⟩
                exact mem_edgeSet_of_mem_triEdges (cfg.hT_pack.1 _ (cfg.htQ_mem y hy)) (cfg.heQ_mem y hy).2
            · rcases Finset.mem_image.mp he with ⟨z, hz, rfl⟩
              exact mem_edgeSet_of_mem_triEdges (cfg.hT_pack.1 _ (cfg.htW_mem z hz)) (cfg.heW_mem z hz).2
          · rcases Finset.mem_biUnion.mp he with ⟨z, hz, het⟩
            exact mem_edgeSet_of_mem_triEdges
              (cfg.hT_pack.1 _ (cfg.htQ_mem _ (cfg.hyW_mem z (hW1_sub hz)))) het
        · rcases Finset.mem_biUnion.mp he with ⟨y, _, hf⟩
          exact (Finset.mem_filter.mp hf).2
      · rcases Finset.mem_biUnion.mp he with ⟨z, _, hf⟩
        rcases Finset.mem_union.mp hf with hf | hf <;> exact (Finset.mem_filter.mp hf).2
    · rcases Finset.mem_biUnion.mp he with ⟨z, hz, hf⟩
      rcases Finset.mem_union.mp hf with hf | hf
      · have hzW : z ∈ cfg.W := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hz).1).1
        exact mem_edgeSet_of_mem_triEdges
          (cfg.hT_pack.1 _ (cfg.htQ_mem _ (cfg.hyW_mem z hzW)))
          (uvEdge_subset_triEdges _ _ _ hf)
      · exact (Finset.mem_filter.mp hf).2
  -- Step 2: Cardinality bound `C.card + cfg.Q.card + cfg.W.card ≤ 3 * cfg.T.card`
  have hC_card : C.card + cfg.Q.card + cfg.W.card ≤ 3 * cfg.T.card := by
    have hTQW_sub : cfg.TQ ∪ cfg.TW ⊆ cfg.T := Finset.union_subset cfg.TQ_subset_T cfg.TW_subset_T
    have hTQW_card : (cfg.TQ ∪ cfg.TW).card = cfg.Q.card + cfg.W.card := by
      rw [Finset.card_union_of_disjoint cfg.disj_TQ_TW, cfg.card_TQ, cfg.card_TW]
    have hCbase_card : Cbase.card ≤ 3 * (cfg.T.card - (cfg.Q.card + cfg.W.card)) + cfg.Q.card + cfg.W.card := by
      have h1 : Cbase.card ≤ (packEdges (cfg.T \ (cfg.TQ ∪ cfg.TW))).card +
          (cfg.Q.image cfg.eQ).card + (cfg.W.image cfg.eW).card := by
        calc
          Cbase.card ≤ (packEdges (cfg.T \ (cfg.TQ ∪ cfg.TW)) ∪ cfg.Q.image cfg.eQ).card +
              (cfg.W.image cfg.eW).card := Finset.card_union_le _ _
          _ ≤ (packEdges (cfg.T \ (cfg.TQ ∪ cfg.TW))).card + (cfg.Q.image cfg.eQ).card +
              (cfg.W.image cfg.eW).card := Nat.add_le_add_right (Finset.card_union_le _ _) _
      have h2 : (packEdges (cfg.T \ (cfg.TQ ∪ cfg.TW))).card = 3 * (cfg.T.card - (cfg.Q.card + cfg.W.card)) := by
        rw [card_packEdges (isFinPacking_subset cfg.hT_pack Finset.sdiff_subset),
          Finset.card_sdiff, Finset.inter_eq_left.mpr hTQW_sub, hTQW_card]
      have h3 : (cfg.Q.image cfg.eQ).card ≤ cfg.Q.card := Finset.card_image_le
      have h4 : (cfg.W.image cfg.eW).card ≤ cfg.W.card := Finset.card_image_le
      omega
    have hC1_card : C1.card ≤ Cbase.card + 2 * W1.card := by
      have hC1_eq : C1 = Cbase ∪ W1.biUnion (fun z => (triEdges (cfg.tQ (cfg.yW z))).erase (cfg.eQ (cfg.yW z))) := by
        ext e
        simp only [C1, Finset.mem_union, Finset.mem_biUnion, Finset.mem_erase]
        constructor
        · rintro (hb | ⟨z, hz, het⟩)
          · exact Or.inl hb
          · by_cases hee : e = cfg.eQ (cfg.yW z)
            · left; subst hee
              exact Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_image_of_mem cfg.eQ (cfg.hyW_mem z (hW1_sub hz))))
            · exact Or.inr ⟨z, hz, hee, het⟩
        · rintro (hb | ⟨z, hz, _, het⟩)
          · exact Or.inl hb
          · exact Or.inr ⟨z, hz, het⟩
      rw [hC1_eq]
      have hbi : (W1.biUnion (fun z => (triEdges (cfg.tQ (cfg.yW z))).erase (cfg.eQ (cfg.yW z)))).card ≤ 2 * W1.card := by
        calc
          _ ≤ ∑ z ∈ W1, ((triEdges (cfg.tQ (cfg.yW z))).erase (cfg.eQ (cfg.yW z))).card := Finset.card_biUnion_le
          _ ≤ ∑ _z ∈ W1, 2 := by
            refine Finset.sum_le_sum (fun z hz => ?_)
            have hyQ := cfg.hyW_mem z (hW1_sub hz)
            rw [Finset.card_erase_of_mem (cfg.heQ_mem _ hyQ).2,
              card_triEdges_of_isNClique (cfg.hT_pack.1 _ (cfg.htQ_mem _ hyQ))]
          _ = 2 * W1.card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left hbi _)
    have hoppQ_le : ∀ y ∈ cfg.Q, (oppEdgeG G (cfg.tQ y) y).card ≤ 1 := by
      intro y hy
      rcases cfg.quad_Q hy with ⟨u, v, w, x, huv, huw, _, hxu, hxv, hxw, ht_eq, hy_eq, _⟩
      calc
        (oppEdgeG G (cfg.tQ y) y).card ≤ (oppEdgeSet (cfg.tQ y) y).card := Finset.card_filter_le _ _
        _ = 1 := by rw [ht_eq, hy_eq, oppEdgeSet_quad huv huw hxu hxv hxw, Finset.card_singleton]
    have hoppW_le : ∀ z ∈ cfg.W, (oppEdgeG G (cfg.tW z) z).card ≤ 1 := by
      intro z hz
      rcases cfg.quad_W_local hz with ⟨u', q', a', p', huq, hua, _, hpu, hpq, hpa, ht'_eq, hz_eq, _⟩
      calc
        (oppEdgeG G (cfg.tW z) z).card ≤ (oppEdgeSet (cfg.tW z) z).card := Finset.card_filter_le _ _
        _ = 1 := by rw [ht'_eq, hz_eq, oppEdgeSet_quad huq hua hpu hpq hpa, Finset.card_singleton]
    have huvW_le : ∀ z ∈ cfg.W, (uvEdge (cfg.tQ (cfg.yW z)) (cfg.yW z) z).card ≤ 1 := by
      intro z hz
      rcases cfg.quad_W_full hz with ⟨u, v, w, x, _, p', q', _, huv, huw, _, hxu, _, _,
        _, _, _, _, _, _, ht_eq, hy_eq, _, _, _, hz_eq, _, hpq, hw_nz, _, _⟩
      have hv_z : v ∈ z := by rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [hz_eq] <;> simp
      rw [ht_eq, hy_eq, uvEdge_eq huv huw hxu hv_z hw_nz, Finset.card_singleton]
    have hQrest_card : ((cfg.Q \ cfg.QW).biUnion (fun y => oppEdgeG G (cfg.tQ y) y)).card ≤ cfg.Q.card - cfg.W.card := by
      calc
        _ ≤ ∑ y ∈ cfg.Q \ cfg.QW, (oppEdgeG G (cfg.tQ y) y).card := Finset.card_biUnion_le
        _ ≤ ∑ _y ∈ cfg.Q \ cfg.QW, 1 := Finset.sum_le_sum (fun y hy => hoppQ_le y (Finset.sdiff_subset hy))
        _ = (cfg.Q \ cfg.QW).card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
        _ = cfg.Q.card - cfg.W.card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr cfg.QW_subset_Q, cfg.card_QW]
    have hW2_card : (W2.biUnion (fun z => oppEdgeG G (cfg.tQ (cfg.yW z)) (cfg.yW z) ∪ oppEdgeG G (cfg.tW z) z)).card ≤ 2 * W2.card := by
      calc
        _ ≤ ∑ z ∈ W2, (oppEdgeG G (cfg.tQ (cfg.yW z)) (cfg.yW z) ∪ oppEdgeG G (cfg.tW z) z).card := Finset.card_biUnion_le
        _ ≤ ∑ _z ∈ W2, 2 := by
          refine Finset.sum_le_sum (fun z hz => ?_)
          have hzW : z ∈ cfg.W := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).1
          exact (Finset.card_union_le _ _).trans
            (Nat.add_le_add (hoppQ_le _ (cfg.hyW_mem z hzW)) (hoppW_le z hzW))
        _ = 2 * W2.card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    have hW3_card : (W3.biUnion (fun z => uvEdge (cfg.tQ (cfg.yW z)) (cfg.yW z) z ∪ oppEdgeG G (cfg.tW z) z)).card ≤ 2 * W3.card := by
      calc
        _ ≤ ∑ z ∈ W3, (uvEdge (cfg.tQ (cfg.yW z)) (cfg.yW z) z ∪ oppEdgeG G (cfg.tW z) z).card := Finset.card_biUnion_le
        _ ≤ ∑ _z ∈ W3, 2 := by
          refine Finset.sum_le_sum (fun z hz => ?_)
          have hzW : z ∈ cfg.W := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hz).1).1
          exact (Finset.card_union_le _ _).trans (Nat.add_le_add (huvW_le z hzW) (hoppW_le z hzW))
        _ = 2 * W3.card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    have hW_part : W1.card + W2.card + W3.card = cfg.W.card := by
      have hW2_sub : W2 ⊆ cfg.W \ W1 := Finset.filter_subset _ _
      have h1 : W2.card + W3.card = (cfg.W \ W1).card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hW2_sub]
        have hle := Finset.card_le_card hW2_sub
        omega
      have h2 : W1.card + (cfg.W \ W1).card = cfg.W.card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hW1_sub]
        have hle := Finset.card_le_card hW1_sub
        omega
      omega
    have hC_sum : C.card ≤ C1.card + ((cfg.Q \ cfg.QW).biUnion (fun y => oppEdgeG G (cfg.tQ y) y)).card +
        (W2.biUnion (fun z => oppEdgeG G (cfg.tQ (cfg.yW z)) (cfg.yW z) ∪ oppEdgeG G (cfg.tW z) z)).card +
        (W3.biUnion (fun z => uvEdge (cfg.tQ (cfg.yW z)) (cfg.yW z) z ∪ oppEdgeG G (cfg.tW z) z)).card := by
      calc
        C.card ≤ _ + _ := Finset.card_union_le _ _
        _ ≤ (_ + _) + _ := Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ ((_ + _) + _) + _ := Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
    have hQW_le_Q : cfg.W.card ≤ cfg.Q.card := cfg.card_QW ▸ Finset.card_le_card cfg.QW_subset_Q
    have hTQW_le_T : cfg.Q.card + cfg.W.card ≤ cfg.T.card := hTQW_card ▸ Finset.card_le_card hTQW_sub
    omega
  -- Step 3: Coverage proof via `triangleCoverNumber_le_of_finset`
  suffices hcov : ∀ m : Finset V, G.IsNClique 3 m → ∃ e ∈ C, e ∈ triEdges m by
    have hle := triangleCoverNumber_le_of_finset C hC_sub_G hcov
    omega
  intro m hm
  by_contra hmiss
  push Not at hmiss
  have hm_nC : ∀ e ∈ triEdges m, e ∉ C := fun e hem heC => hmiss e heC hem
  have hm_nC1 : ∀ e ∈ triEdges m, e ∉ C1 := fun e hem heC1 => hm_nC e hem (hC1_sub_C heC1)
  -- Check Case A vs Case B: does there exist `z ∈ W2` where `m` hits both `tQ (yW z)` and `tW z`?
  by_cases hcaseB : ∃ z ∈ W2,
      ¬ Disjoint (triEdges m) (triEdges (cfg.tQ (cfg.yW z))) ∧
      ¬ Disjoint (triEdges m) (triEdges (cfg.tW z))
  · -- Case B!
    rcases hcaseB with ⟨z, hzW2, hnd_t, hnd_t'⟩
    have hz_sdiff : z ∈ cfg.W \ W1 := (Finset.mem_filter.mp hzW2).1
    have hzW : z ∈ cfg.W := (Finset.mem_sdiff.mp hz_sdiff).1
    have hyQ : cfg.yW z ∈ cfg.Q := cfg.hyW_mem z hzW
    rcases cfg.quad_W_full hzW with ⟨u, v, w, x, u', p', q', a',
      huv, huw, hvw, hxu, hxv, hxw, hu'q', hu'a', hq'a', hp'u', hp'q', hp'a',
      ht_eq, hy_eq, he_eq, hr_eq, ht'_eq, hz_eq, he'_eq, hpq, hw_nz, ha'_nu, ha'_nw⟩
    rcases cfg.B1_disjoint_uw_tW hC1_base hW1_max hz_sdiff huv huw hvw hxu hxv hxw
        hu'q' hu'a' hq'a' hp'u' hp'q' hp'a' ht_eq hy_eq he_eq ht'_eq hz_eq he'_eq hpq hw_nz ha'_nu ha'_nw with
      ⟨hu'_nw, hu'_nu, hf'_G, hf'_nC1, _, hstruct⟩
    rcases hstruct m hm hm_nC1 hnd_t hnd_t' with ⟨_, hp'x, hq'v, hm_eq⟩
    subst p'; subst q'
    -- Extract `f_y = s(u, x) ∈ G.edgeSet` and `s(u, x) ∉ C1` from `z ∈ W2`
    rcases (Finset.mem_filter.mp hzW2).2 with ⟨fy, hfy_mem, hfy_nC1⟩
    rcases Finset.mem_filter.mp hfy_mem with ⟨hfy_opp, hfy_G⟩
    rw [ht_eq, hy_eq, oppEdgeSet_quad huv huw hxu hxv hxw, Finset.mem_singleton] at hfy_opp
    subst hfy_opp
    have hm_tri' : G.IsNClique 3 ({u, v, u'} : Finset V) := hm_eq ▸ hm
    have hg'_tri : G.IsNClique 3 ({u', x, a'} : Finset V) := by
      apply isNClique_three_of_adj
      · exact hf'_G
      · exact adj_of_pair_mem_triEdges (cfg.hT_pack.1 _ (cfg.htW_mem z hzW))
          (by rw [ht'_eq, triEdges_triple hu'q' hu'a' hq'a']; simp)
      · exact adj_of_pair_mem_triEdges (cfg.hW_pack.1 z hzW)
          (by rw [hz_eq, triEdges_triple hp'q' hp'a' hq'a']; simp)
    have hem_nC1 : s(u, u') ∉ C1 := hm_nC1 _ (by rw [hm_eq, triEdges_triple huv hu'_nu.symm hu'q'.symm]; simp)
    -- Neither `s(u', x)` nor `s(u, u')` lies in `triEdges (tQ (yW z))` or `triEdges (tW z)`!
    have heg_nt : s(u', x) ∉ triEdges (cfg.tQ (cfg.yW z)) := by
      intro h; have hx_t : x ∈ ({u, v, w} : Finset V) := ht_eq ▸ mem_of_mem_triEdges h (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx_t
      rcases hx_t with h' | h' | h' <;> [exact hxu h'; exact hxv h'; exact hxw h']
    have heg_nt' : s(u', x) ∉ triEdges (cfg.tW z) := by
      intro h; have hx_t' : x ∈ ({u', v, a'} : Finset V) := ht'_eq ▸ mem_of_mem_triEdges h (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx_t'
      rcases hx_t' with h' | h' | h' <;> [exact hp'u' h'; exact hp'q' h'; exact hp'a' h']
    have hem_nt : s(u, u') ∉ triEdges (cfg.tQ (cfg.yW z)) := by
      intro h; have hu'_t : u' ∈ ({u, v, w} : Finset V) := ht_eq ▸ mem_of_mem_triEdges h (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu'_t
      rcases hu'_t with h' | h' | h' <;> [exact hu'_nu h'; exact hu'q' h'; exact hu'_nw h']
    have hem_nt' : s(u, u') ∉ triEdges (cfg.tW z) := by
      intro h; have hu_t' : u ∈ ({u', v, a'} : Finset V) := ht'_eq ▸ mem_of_mem_triEdges h (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu_t'
      rcases hu_t' with h' | h' | h' <;> [exact hu'_nu h'.symm; exact huv h'; exact ha'_nu h'.symm]
    -- Split on whether `s(u', x) ∈ packEdges T` and `s(u, u') ∈ packEdges T` (B1, B2, B3)!
    by_cases heg_B : s(u', x) ∈ packEdges cfg.T
    · rcases mem_packEdges.mp heg_B with ⟨t₁, ht1T, heg_t1⟩
      have ht1_nt : t₁ ≠ cfg.tQ (cfg.yW z) := fun h => heg_nt (h ▸ heg_t1)
      have ht1_nt' : t₁ ≠ cfg.tW z := fun h => heg_nt' (h ▸ heg_t1)
      by_cases hem_B : s(u, u') ∈ packEdges cfg.T
      · rcases mem_packEdges.mp hem_B with ⟨t₂, ht2T, hem_t2⟩
        have ht2_nt : t₂ ≠ cfg.tQ (cfg.yW z) := fun h => hem_nt (h ▸ hem_t2)
        have ht2_nt' : t₂ ≠ cfg.tW z := fun h => hem_nt' (h ▸ hem_t2)
        exact cfg.B1_caseB_two_hits hC1_base hC1_W1 hW1_max hzW
          huv huw hvw hxu hxv hxw hu'q' hu'a' hq'a' hp'u' hp'a' hu'_nu hu'_nw ha'_nu ha'_nw
          ht_eq hy_eq hr_eq ht'_eq hz_eq he'_eq hm_tri' hg'_tri
          hf'_nC1 hem_nC1 hfy_G hfy_nC1 ht1T ht2T ht1_nt ht1_nt' ht2_nt ht2_nt' heg_t1 hem_t2
      · exact cfg.B1_caseB_one_hit hC1_base hC1_W1 hW1_max hzW
          huv huw hvw hxu hxv hxw hu'q' hu'a' hq'a' hp'u' hp'a' hu'_nu hu'_nw ha'_nu ha'_nw
          ht_eq hy_eq hr_eq ht'_eq hz_eq he'_eq hm_tri' hg'_tri
          hf'_nC1 hem_nC1 hfy_G hfy_nC1 (Or.inl ⟨rfl, rfl⟩) ht1T ht1_nt ht1_nt' heg_t1 hem_B
    · by_cases hem_B : s(u, u') ∈ packEdges cfg.T
      · rcases mem_packEdges.mp hem_B with ⟨t₂, ht2T, hem_t2⟩
        have ht2_nt : t₂ ≠ cfg.tQ (cfg.yW z) := fun h => hem_nt (h ▸ hem_t2)
        have ht2_nt' : t₂ ≠ cfg.tW z := fun h => hem_nt' (h ▸ hem_t2)
        exact cfg.B1_caseB_one_hit hC1_base hC1_W1 hW1_max hzW
          huv huw hvw hxu hxv hxw hu'q' hu'a' hq'a' hp'u' hp'a' hu'_nu hu'_nw ha'_nu ha'_nw
          ht_eq hy_eq hr_eq ht'_eq hz_eq he'_eq hm_tri' hg'_tri
          hf'_nC1 hem_nC1 hfy_G hfy_nC1 (Or.inr ⟨rfl, rfl⟩) ht2T ht2_nt ht2_nt' hem_t2 heg_B
      · -- Subcase B1: neither `s(u', x)` nor `s(u, u')` is in `packEdges T`!
        -- Swap `{t, t'}` (size 2) for `{y, g', m}` (size 3)!
        let t := cfg.tQ (cfg.yW z)
        let y := cfg.yW z
        let t' := cfg.tW z
        let g' : Finset V := {u', x, a'}
        have hy_eqL : y = {x, v, w} := hy_eq
        have hd_yg' : Disjoint (triEdges y) (triEdges g') := by
          rw [disjoint_triEdges_iff, hy_eqL]
          have hsub : ({x, v, w} : Finset V) ∩ g' ⊆ {x} := by
            intro c hc; rw [Finset.mem_inter] at hc
            simp only [g', Finset.mem_insert, Finset.mem_singleton] at hc ⊢
            rcases hc.1 with rfl | rfl | rfl <;> rcases hc.2 with h | h | h
            · rfl
            · rfl
            · rfl
            · exact absurd h.symm hu'q'
            · exact absurd h.symm hxv
            · exact absurd h hq'a'
            · exact absurd h.symm hu'_nw
            · exact absurd h.symm hxw
            · exact absurd h.symm ha'_nw
          exact (Finset.card_le_card hsub).trans (by rw [Finset.card_singleton])
        have hd_ym : Disjoint (triEdges y) (triEdges m) := by
          rw [disjoint_triEdges_iff, hy_eqL, hm_eq]
          have hsub : ({x, v, w} : Finset V) ∩ ({u, v, u'} : Finset V) ⊆ {v} := by
            intro c hc; rw [Finset.mem_inter] at hc
            simp only [Finset.mem_insert, Finset.mem_singleton] at hc ⊢
            rcases hc.1 with rfl | rfl | rfl <;> rcases hc.2 with h | h | h
            · exact absurd h hxu
            · exact absurd h hxv
            · exact absurd h hp'u'
            · exact absurd h.symm huv
            · rfl
            · exact absurd h.symm hu'q'
            · exact absurd h.symm huw
            · exact absurd h.symm hvw
            · exact absurd h.symm hu'_nw
          exact (Finset.card_le_card hsub).trans (by rw [Finset.card_singleton])
        have hd_g'm : Disjoint (triEdges g') (triEdges m) := by
          rw [disjoint_triEdges_iff, hm_eq]
          have hsub : g' ∩ ({u, v, u'} : Finset V) ⊆ {u'} := by
            intro c hc; rw [Finset.mem_inter] at hc
            simp only [g', Finset.mem_insert, Finset.mem_singleton] at hc ⊢
            rcases hc.1 with rfl | rfl | rfl <;> rcases hc.2 with h | h | h
            · rfl
            · rfl
            · rfl
            · exact absurd h hxu
            · exact absurd h hxv
            · exact absurd h hp'u'
            · exact absurd h ha'_nu
            · exact absurd h.symm hq'a'
            · exact absurd h.symm hu'a'
          exact (Finset.card_le_card hsub).trans (by rw [Finset.card_singleton])
        have hpack_m : IsFinPacking G ({m} : Finset (Finset V)) :=
          ⟨fun s hs => by rw [Finset.mem_singleton.mp hs]; exact hm, by simp⟩
        have hd_g'm_p : Disjoint (triEdges g') (packEdges ({m} : Finset (Finset V))) := by
          simpa [packEdges] using hd_g'm
        have hpack_g'm : IsFinPacking G ({g', m} : Finset (Finset V)) :=
          isFinPacking_insert hpack_m hg'_tri hd_g'm_p
        have hd_y_g'm : Disjoint (triEdges y) (packEdges ({g', m} : Finset (Finset V))) := by
          rw [Finset.disjoint_right]
          intro e he hey
          rcases mem_packEdges.mp he with ⟨s, hs, hes⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hs
          rcases hs with rfl | rfl
          · exact Finset.disjoint_left.mp hd_yg' hey hes
          · exact Finset.disjoint_left.mp hd_ym hey hes
        have hpack3 : IsFinPacking G ({y, g', m} : Finset (Finset V)) :=
          isFinPacking_insert hpack_g'm (cfg.hQ_pack.1 y hyQ) hd_y_g'm
        have hcard3 : ({y, g', m} : Finset (Finset V)).card = 3 := by
          have h1 : g' ∉ ({m} : Finset (Finset V)) := not_mem_of_disjoint_packEdges hg'_tri hd_g'm_p
          have h2 : y ∉ ({g', m} : Finset (Finset V)) := not_mem_of_disjoint_packEdges (cfg.hQ_pack.1 y hyQ) hd_y_g'm
          rw [Finset.card_insert_of_notMem h2, Finset.card_insert_of_notMem h1, Finset.card_singleton]
        have hS_sub : ({t, t'} : Finset (Finset V)) ⊆ cfg.T := by
          intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
          rcases hs with rfl | rfl
          · exact cfg.htQ_mem y hyQ
          · exact cfg.htW_mem z hzW
        have hS_card : ({t, t'} : Finset (Finset V)).card ≤ 2 := by
          calc
            ({t, t'} : Finset (Finset V)).card ≤ 1 + ({t'} : Finset (Finset V)).card :=
              by simpa [Nat.add_comm] using Finset.card_insert_le t {t'}
            _ = 2 := by rw [Finset.card_singleton]
        have hH_disj : Disjoint (packEdges ({y, g', m} : Finset (Finset V)))
            (packEdges (cfg.T \ {t, t'})) := by
          rw [Finset.disjoint_left]
          intro e he1 he2
          rcases mem_packEdges.mp he1 with ⟨s, hs, hes⟩
          rcases mem_packEdges.mp he2 with ⟨q, hq, heq⟩
          rcases Finset.mem_sdiff.mp hq with ⟨hqT, hqn⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hqn hs
          push Not at hqn
          rcases hqn with ⟨hqt, hqt'⟩
          rcases hs with rfl | rfl | rfl
          · rcases cfg.Q_inter_T hyQ hqT with ⟨h, _⟩ | ⟨_, hd⟩
            · exact hqt h
            · exact Finset.disjoint_left.mp hd hes heq
          · dsimp only [g'] at hes; rw [triEdges_triple hp'u'.symm hu'a' hp'a'] at hes
            simp only [Finset.mem_insert, Finset.mem_singleton] at hes
            rcases hes with rfl | rfl | rfl
            · exact heg_B (mem_packEdges.mpr ⟨q, hqT, heq⟩)
            · exact Finset.disjoint_left.mp (cfg.hT_pack.2 (cfg.htW_mem z hzW) hqT hqt'.symm)
                (by rw [ht'_eq, triEdges_triple hu'q' hu'a' hq'a']; simp) heq
            · have h1 : s(x, a') ∈ triEdges z ∩ packEdges cfg.T :=
                Finset.mem_inter.mpr ⟨by rw [hz_eq, triEdges_triple hp'q' hp'a' hq'a']; simp,
                  mem_packEdges.mpr ⟨q, hqT, heq⟩⟩
              rw [(cfg.heW_mem z hzW).1, Finset.mem_singleton, he'_eq, Sym2.eq_iff] at h1
              rcases h1 with ⟨h', _⟩ | ⟨h', _⟩ <;> [exact hp'q' h'; exact hp'a' h']
          · rw [hm_eq, triEdges_triple huv hu'_nu.symm hu'q'.symm] at hes
            simp only [Finset.mem_insert, Finset.mem_singleton] at hes
            rcases hes with rfl | rfl | rfl
            · exact Finset.disjoint_left.mp (cfg.hT_pack.2 (cfg.htQ_mem y hyQ) hqT hqt.symm)
                (by rw [ht_eq, triEdges_triple huv huw hvw]; simp) heq
            · exact hem_B (mem_packEdges.mpr ⟨q, hqT, heq⟩)
            · exact Finset.disjoint_left.mp (cfg.hT_pack.2 (cfg.htW_mem z hzW) hqT hqt'.symm)
                (by rw [ht'_eq, triEdges_triple hu'q' hu'a' hq'a']; simp [Sym2.eq_swap]) heq
        exact not_swap_packing_of_max cfg.hT_pack cfg.hT_max hS_sub hpack3 hH_disj (by omega)
  · -- Case A! No `z ∈ W2` has `m` hitting both `tQ (yW z)` and `tW z`.
    have hcaseB' : ∀ z ∈ W2,
        ¬ Disjoint (triEdges m) (triEdges (cfg.tQ (cfg.yW z))) →
        ¬ Disjoint (triEdges m) (triEdges (cfg.tW z)) → False :=
      fun z hz h1 h2 => hcaseB ⟨z, hz, h1, h2⟩
    apply cfg.B1_caseA (hC1_base.trans hC1_sub_C) hm hm_nC
    · -- Every hit `t ∈ T` has all its existing opposite edges in `C`!
      intro t htT hnd f hf_opp hf_G
      rcases Finset.not_disjoint_iff.mp hnd with ⟨e, hem, het⟩
      have ht_mem := (cfg.mem_TQ_TW_and_not_helper_of_not_C1 hC1_base htT het (hm_nC1 e hem)).1
      rcases Finset.mem_union.mp ht_mem with htQ | htW
      · rcases Finset.mem_image.mp htQ with ⟨y, hyQ, rfl⟩
        rw [cfg.helperOf_tQ hyQ] at hf_opp
        have hf_G_mem : f ∈ oppEdgeG G (cfg.tQ y) y := Finset.mem_filter.mpr ⟨hf_opp, hf_G⟩
        by_cases hyQW : y ∈ cfg.QW
        · rcases Finset.mem_image.mp hyQW with ⟨z, hzW, rfl⟩
          by_cases hzW1 : z ∈ W1
          · exact absurd (hC1_W1 z hzW1 het) (hm_nC1 e hem)
          · have hz_sdiff : z ∈ cfg.W \ W1 := Finset.mem_sdiff.mpr ⟨hzW, hzW1⟩
            by_cases hzW2 : z ∈ W2
            · exact Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_biUnion.mpr ⟨z, hzW2, Finset.mem_union_left _ hf_G_mem⟩))
            · have hf_C1 : f ∈ C1 := by
                by_contra hf_nC1
                exact hzW2 (Finset.mem_filter.mpr ⟨hz_sdiff, ⟨f, hf_G_mem, hf_nC1⟩⟩)
              exact hC1_sub_C hf_C1
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨y, Finset.mem_sdiff.mpr ⟨hyQ, hyQW⟩, hf_G_mem⟩)))
      · rcases Finset.mem_image.mp htW with ⟨z, hzW, rfl⟩
        rw [cfg.helperOf_tW hzW] at hf_opp
        have hf_G_mem : f ∈ oppEdgeG G (cfg.tW z) z := Finset.mem_filter.mpr ⟨hf_opp, hf_G⟩
        by_cases hzW1 : z ∈ W1
        · exact hC1_sub_C (hW1_good z hzW1 f hf_G_mem)
        · have hz_sdiff : z ∈ cfg.W \ W1 := Finset.mem_sdiff.mpr ⟨hzW, hzW1⟩
          by_cases hzW2 : z ∈ W2
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨z, hzW2, Finset.mem_union_right _ hf_G_mem⟩))
          · have hzW3 : z ∈ W3 := Finset.mem_sdiff.mpr ⟨hz_sdiff, hzW2⟩
            exact Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨z, hzW3, Finset.mem_union_right _ hf_G_mem⟩)
    · -- Helpers of any two distinct hit `t₁, t₂ ∈ T` are pairwise edge-disjoint!
      intro t₁ ht1T hnd1 t₂ ht2T hnd2 hne
      rcases Finset.not_disjoint_iff.mp hnd1 with ⟨e₁, he1m, he1t1⟩
      rcases Finset.not_disjoint_iff.mp hnd2 with ⟨e₂, he2m, he2t2⟩
      have ht1_mem := (cfg.mem_TQ_TW_and_not_helper_of_not_C1 hC1_base ht1T he1t1 (hm_nC1 e₁ he1m)).1
      have ht2_mem := (cfg.mem_TQ_TW_and_not_helper_of_not_C1 hC1_base ht2T he2t2 (hm_nC1 e₂ he2m)).1
      by_contra hnd_h
      rcases cfg.helperOf_not_disjoint_iff ht1_mem ht2_mem hne hnd_h with ⟨z, hzW, hpair⟩
      have hboth : ¬ Disjoint (triEdges m) (triEdges (cfg.tQ (cfg.yW z))) ∧
          ¬ Disjoint (triEdges m) (triEdges (cfg.tW z)) := by
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hnd1, hnd2⟩
        · exact ⟨hnd2, hnd1⟩
      by_cases hzW1 : z ∈ W1
      · rcases Finset.not_disjoint_iff.mp hboth.1 with ⟨e, hem, het⟩
        exact hm_nC1 e hem (hC1_W1 z hzW1 het)
      · have hz_sdiff : z ∈ cfg.W \ W1 := Finset.mem_sdiff.mpr ⟨hzW, hzW1⟩
        by_cases hzW2 : z ∈ W2
        · exact hcaseB' z hzW2 hboth.1 hboth.2
        · -- `z ∈ W3`: `s(u, v) ∈ uvEdge ⊆ C`, contradicting `B1_disjoint_uw_tW`!
          have hzW3 : z ∈ W3 := Finset.mem_sdiff.mpr ⟨hz_sdiff, hzW2⟩
          rcases cfg.quad_W_full hzW with ⟨u, v, w, x, u', p', q', a',
            huv, huw, hvw, hxu, hxv, hxw, hu'q', hu'a', hq'a', hp'u', hp'q', hp'a',
            ht_eq, hy_eq, he_eq, _, ht'_eq, hz_eq, he'_eq, hpq, hw_nz, ha'_nu, ha'_nw⟩
          rcases cfg.B1_disjoint_uw_tW hC1_base hW1_max hz_sdiff huv huw hvw hxu hxv hxw
              hu'q' hu'a' hq'a' hp'u' hp'q' hp'a' ht_eq hy_eq he_eq ht'_eq hz_eq he'_eq hpq hw_nz ha'_nu ha'_nw with
            ⟨_, _, _, _, _, hstruct⟩
          rcases hstruct m hm hm_nC1 hboth.1 hboth.2 with ⟨huv_m, _, _, _⟩
          have hv_z : v ∈ z := by rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [hz_eq] <;> simp
          have huv_uv : s(u, v) ∈ uvEdge (cfg.tQ (cfg.yW z)) (cfg.yW z) z := by
            rw [ht_eq, hy_eq, uvEdge_eq huv huw hxu hv_z hw_nz]; exact Finset.mem_singleton_self _
          exact hm_nC _ huv_m (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨z, hzW3, Finset.mem_union_left _ huv_uv⟩))

/-! ### Part 5: `W_out`-maximality, Max-Cut keep-bounds, `BC`, and `tuza_conjecture.variants.haxell` -/

/-- Candidate predicate for `W_out` triangles relative to `(T, Q, tQ)`. -/
def IsWOutCand (z : Finset V) : Prop :=
  G.IsNClique 3 z ∧
  (triEdges z ∩ packEdges cfg.T).card = 1 ∧
  Disjoint (triEdges z) (packEdges cfg.Q ∩ packEdges cfg.T) ∧
  (triEdges z ∩ (packEdges cfg.Q \ packEdges cfg.T)).card = 1 ∧
  ∀ y ∈ cfg.Q, ∀ e ∈ triEdges z ∩ (packEdges cfg.Q \ packEdges cfg.T),
    e ∈ triEdges y → Disjoint (triEdges z) (triEdges (cfg.tQ y))

lemma card_EblueQ : cfg.EblueQ.card = cfg.Q.card := by
  have heq : cfg.EblueQ = cfg.Q.image cfg.eQ := by
    ext e
    simp only [EblueQ, Finset.mem_inter, Finset.mem_image]
    constructor
    · rintro ⟨heQ, heB⟩
      rcases mem_packEdges.mp heQ with ⟨y, hyQ, hey⟩
      have h1 : e ∈ triEdges y ∩ packEdges cfg.T := Finset.mem_inter.mpr ⟨hey, heB⟩
      rw [(cfg.heQ_mem y hyQ).1, Finset.mem_singleton] at h1
      exact ⟨y, hyQ, h1.symm⟩
    · rintro ⟨y, hyQ, rfl⟩
      have h1 : cfg.eQ y ∈ triEdges y ∩ packEdges cfg.T := by
        rw [(cfg.heQ_mem y hyQ).1]; exact Finset.mem_singleton_self _
      rcases Finset.mem_inter.mp h1 with ⟨hey, heB⟩
      exact ⟨mem_packEdges.mpr ⟨y, hyQ, hey⟩, heB⟩
  rw [heq]
  refine Finset.card_image_of_injOn (fun y₁ hy1 y₂ hy2 h => ?_)
  by_contra hne
  have h1 : cfg.eQ y₁ ∈ triEdges y₁ :=
    (Finset.mem_inter.mp (by rw [(cfg.heQ_mem y₁ hy1).1]; exact Finset.mem_singleton_self _)).1
  have h2 : cfg.eQ y₁ ∈ triEdges y₂ := h ▸
    (Finset.mem_inter.mp (by rw [(cfg.heQ_mem y₂ hy2).1]; exact Finset.mem_singleton_self _)).1
  exact Finset.disjoint_left.mp (cfg.hQ_pack.2 hy1 hy2 hne) h1 h2

lemma card_EredQ : cfg.EredQ.card = 2 * cfg.Q.card := by
  have hsub : cfg.EblueQ ⊆ packEdges cfg.Q := Finset.inter_subset_left
  have hdiff : cfg.EredQ = packEdges cfg.Q \ cfg.EblueQ := by
    ext e; simp only [EredQ, EblueQ, Finset.mem_sdiff, Finset.mem_inter]; tauto
  rw [hdiff, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, card_packEdges cfg.hQ_pack, cfg.card_EblueQ]
  omega

lemma card_B1 : (packEdges cfg.T \ cfg.EblueQ).card = 3 * cfg.T.card - cfg.Q.card := by
  have hsub : cfg.EblueQ ⊆ packEdges cfg.T := Finset.inter_subset_right
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, card_packEdges cfg.hT_pack, cfg.card_EblueQ]

/-- Reusable `T₁`-triangle coverage lemma for all three keep-bounds (`BA_keep`, `BB1_keep`, `BB2_keep`):
when `W` is maximal for `IsWOutCand`, any `T₁`-triangle avoiding `EblueQ ∪ U ∪ EredW` (with `EblueW ⊆ U`)
has all 3 of its edges inside `(B₁ \ U) ∪ (EredQ \ EredW) ∪ EoutW ∪ Frest`. -/
lemma T1_edges_in_Hkeep [DecidablePred (· ∈ G.edgeSet)]
    (hW_max : ∀ z : Finset V, cfg.IsWOutCand z → ¬ Disjoint (triEdges z) (packEdges cfg.W))
    {U : Finset (Sym2 V)}
    (hEblueW_sub_U : packEdges cfg.W ∩ packEdges cfg.T ⊆ U)
    {t : Finset V} (ht : G.IsNClique 3 t) (ht_T1 : (triEdges t ∩ packEdges cfg.T).card = 1)
    (ht_avoid : Disjoint (triEdges t) (cfg.EblueQ ∪ U ∪ (packEdges cfg.W ∩ cfg.EredQ))) :
    triEdges t ⊆
      ((packEdges cfg.T \ cfg.EblueQ) \ U) ∪
      (cfg.EredQ \ (packEdges cfg.W ∩ cfg.EredQ)) ∪
      ((packEdges cfg.W \ packEdges cfg.T) \ cfg.EredQ) ∪
      (cfg.Q \ cfg.QW).biUnion (fun y => oppEdgeG G (cfg.tQ y) y) := by
  classical
  let EblueW := packEdges cfg.W ∩ packEdges cfg.T
  let EredW := packEdges cfg.W ∩ cfg.EredQ
  let EoutW := (packEdges cfg.W \ packEdges cfg.T) \ cfg.EredQ
  let Frest := (cfg.Q \ cfg.QW).biUnion (fun y => oppEdgeG G (cfg.tQ y) y)
  let Hk := ((packEdges cfg.T \ cfg.EblueQ) \ U) ∪ (cfg.EredQ \ EredW) ∪ EoutW ∪ Frest
  have havoid : ∀ e ∈ triEdges t, e ∉ cfg.EblueQ ∧ e ∉ U ∧ e ∉ EredW := by
    intro e het
    have hn := Finset.disjoint_left.mp ht_avoid het
    simp only [Finset.mem_union] at hn
    push Not at hn
    exact ⟨hn.1.1, hn.1.2, hn.2⟩
  -- Extract the unique blue edge `b` of `t`
  rcases Finset.card_eq_one.mp ht_T1 with ⟨b, hb_eq⟩
  have hb_mem : b ∈ triEdges t ∩ packEdges cfg.T := hb_eq ▸ Finset.mem_singleton_self b
  rcases Finset.mem_inter.mp hb_mem with ⟨hb_t, hb_B⟩
  have hb_Hk : b ∈ Hk := by
    have ha := havoid b hb_t
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hb_B, ha.1⟩, ha.2.1⟩)))
  -- Look at the two red edges `triEdges t \ {b}` (`card = 2`)
  have hred_card : (triEdges t \ {b}).card = 2 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hb_t),
      Finset.card_singleton, card_triEdges_of_isNClique ht]
  have hred_nB : ∀ e ∈ triEdges t \ {b}, e ∉ packEdges cfg.T := by
    intro e he heB
    rcases Finset.mem_sdiff.mp he with ⟨het, hne⟩
    have h1 : e ∈ triEdges t ∩ packEdges cfg.T := Finset.mem_inter.mpr ⟨het, heB⟩
    rw [hb_eq] at h1
    exact hne h1
  -- Split on `(triEdges t ∩ cfg.EredQ).card` (0, 1, or 2)!
  have hsub_red : triEdges t ∩ cfg.EredQ ⊆ triEdges t \ {b} := by
    intro e he
    rcases Finset.mem_inter.mp he with ⟨het, heR⟩
    refine Finset.mem_sdiff.mpr ⟨het, fun h => ?_⟩
    rw [Finset.mem_singleton.mp h] at heR
    exact (Finset.mem_sdiff.mp heR).2 hb_B
  have hle2 : (triEdges t ∩ cfg.EredQ).card ≤ 2 :=
    (Finset.card_le_card hsub_red).trans (by omega)
  by_cases h0 : (triEdges t ∩ cfg.EredQ).card = 0
  · -- Subcase 0: `Disjoint (triEdges t) (packEdges Q)` → contradicts `cfg.hQ_max`!
    exfalso
    have hd_tQ : Disjoint (triEdges t) (packEdges cfg.Q) := by
      rw [Finset.disjoint_left]
      intro e het heQ
      by_cases heB : e ∈ packEdges cfg.T
      · exact (havoid e het).1 (Finset.mem_inter.mpr ⟨heQ, heB⟩)
      · have he_in : e ∈ triEdges t ∩ cfg.EredQ :=
          Finset.mem_inter.mpr ⟨het, Finset.mem_sdiff.mpr ⟨heQ, heB⟩⟩
        rw [Finset.card_eq_zero] at h0
        rw [h0] at he_in; exact Finset.notMem_empty e he_in
    have hQ' := isFinPacking_insert cfg.hQ_pack ht hd_tQ
    have hQ'_T1 : ∀ s ∈ insert t cfg.Q, (triEdges s ∩ packEdges cfg.T).card = 1 := by
      intro s hs; rcases Finset.mem_insert.mp hs with h | hs
      · rw [h]; exact ht_T1
      · exact cfg.hQ_T1 s hs
    have ht_nmem : t ∉ cfg.Q := not_mem_of_disjoint_packEdges ht hd_tQ
    have hle := cfg.hQ_max (insert t cfg.Q) hQ' hQ'_T1
    rw [Finset.card_insert_of_notMem ht_nmem] at hle
    omega
  · by_cases h2 : (triEdges t ∩ cfg.EredQ).card = 2
    · -- Subcase 2: both red edges lie in `EredQ \ EredW ⊆ Hk`!
      have heq_red : triEdges t ∩ cfg.EredQ = triEdges t \ {b} :=
        Finset.eq_of_subset_of_card_le hsub_red (by omega)
      intro e het
      by_cases heb : e = b
      · rw [heb]; exact hb_Hk
      · have he_in : e ∈ triEdges t ∩ cfg.EredQ :=
          heq_red.symm ▸ Finset.mem_sdiff.mpr ⟨het, Finset.notMem_singleton.mpr heb⟩
        have ha := havoid e het
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp he_in).2, ha.2.2⟩)))
    · -- Subcase 1: `(triEdges t ∩ cfg.EredQ).card = 1`!
      have h1 : (triEdges t ∩ cfg.EredQ).card = 1 := by omega
      rcases Finset.card_eq_one.mp h1 with ⟨r₁, hr1_eq⟩
      have hr1_mem : r₁ ∈ triEdges t ∩ cfg.EredQ := hr1_eq ▸ Finset.mem_singleton_self r₁
      rcases Finset.mem_inter.mp hr1_mem with ⟨hr1_t, hr1_R⟩
      rcases mem_packEdges.mp (Finset.mem_sdiff.mp hr1_R).1 with ⟨y, hyQ, hr1_y⟩
      have hr1_nB : r₁ ∉ packEdges cfg.T := (Finset.mem_sdiff.mp hr1_R).2
      have hr1_Hk : r₁ ∈ Hk :=
        Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_sdiff.mpr ⟨hr1_R, (havoid r₁ hr1_t).2.2⟩)))
      -- Let `r₂` be the remaining red edge of `t` (outside `B` and outside `EredQ`)!
      have hrem_card : ((triEdges t \ {b}) \ {r₁}).card = 1 := by
        have hr1_in_sdiff : r₁ ∈ triEdges t \ {b} := hsub_red hr1_mem
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hr1_in_sdiff),
          Finset.card_singleton, hred_card]
      rcases Finset.card_eq_one.mp hrem_card with ⟨r₂, hr2_eq⟩
      have hr2_mem : r₂ ∈ (triEdges t \ {b}) \ {r₁} := hr2_eq ▸ Finset.mem_singleton_self r₂
      rcases Finset.mem_sdiff.mp hr2_mem with ⟨hr2_nb, hr2_nr1⟩
      rcases Finset.mem_sdiff.mp hr2_nb with ⟨hr2_t, hr2_neb⟩
      have hr2_nB : r₂ ∉ packEdges cfg.T := hred_nB r₂ hr2_nb
      have hr2_nR : r₂ ∉ cfg.EredQ := by
        intro h
        have h' : r₂ ∈ triEdges t ∩ cfg.EredQ := Finset.mem_inter.mpr ⟨hr2_t, h⟩
        rw [hr1_eq] at h'; exact hr2_nr1 h'
      -- Suffices to show `r₂ ∈ Hk`!
      suffices hr2_Hk : r₂ ∈ Hk by
        intro e het
        by_cases heb : e = b
        · rw [heb]; exact hb_Hk
        · by_cases her1 : e = r₁
          · rw [her1]; exact hr1_Hk
          · have he_in : e ∈ (triEdges t \ {b}) \ {r₁} :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨het, Finset.notMem_singleton.mpr heb⟩,
                Finset.notMem_singleton.mpr her1⟩
            rw [hr2_eq, Finset.mem_singleton] at he_in
            rw [he_in]; exact hr2_Hk
      -- Split on whether `b ∈ triEdges (cfg.tQ y)` (`W_in` vs `W_out`)!
      by_cases hb_tQ : b ∈ triEdges (cfg.tQ y)
      · -- `W_in` case: `t` hits `A(tQ y)` in `b` and `B(y)` in `r₁`, so `r₂` is the opposite edge `s(u, x)`!
        rcases cfg.quad_Q hyQ with ⟨u, v, w, x, huv, huw, hvw, hxu, hxv, hxw, htQ_eq, hy_eq, heQ_eq⟩
        have hb_A : b ∈ ({s(u, v), s(u, w)} : Finset (Sym2 V)) := by
          rw [htQ_eq, triEdges_triple huv huw hvw] at hb_tQ
          simp only [Finset.mem_insert, Finset.mem_singleton] at hb_tQ ⊢
          rcases hb_tQ with rfl | rfl | rfl
          · left; rfl
          · right; rfl
          · exfalso
            exact (havoid _ hb_t).1 (Finset.mem_inter.mpr
              ⟨mem_packEdges.mpr ⟨y, hyQ, by rw [hy_eq, triEdges_triple hxv hxw hvw]; simp⟩, hb_B⟩)
        have hr1_B : r₁ ∈ ({s(x, v), s(x, w)} : Finset (Sym2 V)) := by
          rw [hy_eq, triEdges_triple hxv hxw hvw] at hr1_y
          simp only [Finset.mem_insert, Finset.mem_singleton] at hr1_y ⊢
          rcases hr1_y with rfl | rfl | rfl
          · left; rfl
          · right; rfl
          · exfalso
            exact hr1_nB (mem_packEdges.mpr ⟨cfg.tQ y, cfg.htQ_mem y hyQ,
              by rw [htQ_eq, triEdges_triple huv huw hvw]; simp⟩)
        have hux_t : s(u, x) ∈ triEdges t :=
          opposite_edge_of_hits_both hxu ⟨b, hb_A, hb_t⟩ ⟨r₁, hr1_B, hr1_t⟩
        have hux_ne_b : s(u, x) ≠ b := by
          intro h; rw [← h] at hb_A
          simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hb_A
          rcases hb_A with (⟨_, h'⟩ | ⟨h', _⟩) | (⟨_, h'⟩ | ⟨h', _⟩)
          · exact hxv h'
          · exact huv h'
          · exact hxw h'
          · exact huw h'
        have hux_ne_r1 : s(u, x) ≠ r₁ := by
          intro h; rw [← h] at hr1_B
          simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hr1_B
          rcases hr1_B with (⟨h', _⟩ | ⟨h', _⟩) | (⟨h', _⟩ | ⟨h', _⟩)
          · exact hxu h'.symm
          · exact huv h'
          · exact hxu h'.symm
          · exact huw h'
        have hr2_eq_ux : r₂ = s(u, x) := by
          have h' : s(u, x) ∈ (triEdges t \ {b}) \ {r₁} :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hux_t, Finset.notMem_singleton.mpr hux_ne_b⟩,
              Finset.notMem_singleton.mpr hux_ne_r1⟩
          rw [hr2_eq, Finset.mem_singleton] at h'; exact h'.symm
        by_cases hyQW : y ∈ cfg.QW
        · -- `y = yW z` for `z ∈ W`: since `r₁ ∉ EredW`, `t = k_y`, contradicting `k_y_not_T1_fresh`!
          exfalso
          rcases Finset.mem_image.mp hyQW with ⟨z, hzW, hy_eq_z⟩
          rcases cfg.quad_W_full hzW with ⟨u₀, v₀, w₀, x₀, _, _, _, _,
            huv₀, huw₀, hv₀w₀, hxu₀, hxv₀, hxw₀, _, _, _, _, _, _,
            ht0_eq, hy0_eq, _, hr0_eq, _, _, _, _, _, _, _⟩
          -- Re-derive `t = {u₀, w₀, x₀}` from `r₁ ∈ triEdges y` and `r₁ ≠ rW z = s(x₀, v₀)`!
          have hr1_ne_rW : r₁ ≠ cfg.rW z := by
            intro h
            have hrW_in_W : cfg.rW z ∈ packEdges cfg.W :=
              mem_packEdges.mpr ⟨z, hzW, (Finset.mem_inter.mp
                (by rw [(cfg.hrW_mem z hzW).1]; exact Finset.mem_singleton_self _)).1⟩
            exact (havoid r₁ hr1_t).2.2 (Finset.mem_inter.mpr ⟨h ▸ hrW_in_W, hr1_R⟩)
          have hr1_eq_xw0 : r₁ = s(x₀, w₀) := by
            have hr1_y0 : r₁ ∈ triEdges (cfg.yW z) := hy_eq_z ▸ hr1_y
            rw [hy0_eq, triEdges_triple hxv₀ hxw₀ hv₀w₀] at hr1_y0
            simp only [Finset.mem_insert, Finset.mem_singleton] at hr1_y0
            rcases hr1_y0 with rfl | rfl | rfl
            · exact absurd hr0_eq.symm hr1_ne_rW
            · rfl
            · exfalso
              exact hr1_nB (mem_packEdges.mpr ⟨cfg.tQ (cfg.yW z), cfg.htQ_mem _ (cfg.hyW_mem z hzW),
                by rw [ht0_eq, triEdges_triple huv₀ huw₀ hv₀w₀]; simp⟩)
          have hb_A0 : b ∈ ({s(u₀, v₀), s(u₀, w₀)} : Finset (Sym2 V)) := by
            have hb_t0 : b ∈ triEdges (cfg.tQ (cfg.yW z)) := hy_eq_z ▸ hb_tQ
            rw [ht0_eq, triEdges_triple huv₀ huw₀ hv₀w₀] at hb_t0
            simp only [Finset.mem_insert, Finset.mem_singleton] at hb_t0 ⊢
            rcases hb_t0 with rfl | rfl | rfl
            · left; rfl
            · right; rfl
            · exfalso
              exact (havoid _ hb_t).1 (Finset.mem_inter.mpr
                ⟨mem_packEdges.mpr ⟨cfg.yW z, cfg.hyW_mem z hzW,
                  by rw [hy0_eq, triEdges_triple hxv₀ hxw₀ hv₀w₀]; simp⟩, hb_B⟩)
          have hux0_t : s(u₀, x₀) ∈ triEdges t :=
            opposite_edge_of_hits_both hxu₀ ⟨b, hb_A0, hb_t⟩
              ⟨r₁, by rw [hr1_eq_xw0]; simp, hr1_t⟩
          have ht_eq_k : t = {u₀, w₀, x₀} := by
            have hu0_t : u₀ ∈ t := mem_of_mem_triEdges hux0_t (by simp)
            have hx0_t : x₀ ∈ t := mem_of_mem_triEdges hux0_t (by simp)
            have hw0_t : w₀ ∈ t := mem_of_mem_triEdges (hr1_eq_xw0 ▸ hr1_t) (by simp)
            have hsub : ({u₀, w₀, x₀} : Finset V) ⊆ t := by
              intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
              rcases hc with rfl | rfl | rfl <;> assumption
            have hc3 : ({u₀, w₀, x₀} : Finset V).card = 3 :=
              Finset.card_eq_three.mpr ⟨u₀, w₀, x₀, huw₀, hxu₀.symm, hxw₀.symm, rfl⟩
            exact (Finset.eq_of_subset_of_card_le hsub (by rw [ht.2, hc3])).symm
          have hux0_nR : s(u₀, x₀) ∉ cfg.EredQ := by
            have hux0_eq_r2 : s(u₀, x₀) = r₂ := by
              have hne_b : s(u₀, x₀) ≠ b := by
                intro h; rw [← h] at hb_A0
                simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hb_A0
                rcases hb_A0 with (⟨_, h'⟩ | ⟨h', _⟩) | (⟨_, h'⟩ | ⟨h', _⟩)
                · exact hxv₀ h'
                · exact huv₀ h'
                · exact hxw₀ h'
                · exact huw₀ h'
              have hne_r1 : s(u₀, x₀) ≠ r₁ := by
                rw [hr1_eq_xw0]; intro h; rw [Sym2.eq_iff] at h
                rcases h with ⟨h', _⟩ | ⟨h', _⟩ <;> [exact hxu₀ h'.symm; exact huw₀ h']
              have h' : s(u₀, x₀) ∈ (triEdges t \ {b}) \ {r₁} :=
                Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hux0_t, Finset.notMem_singleton.mpr hne_b⟩,
                  Finset.notMem_singleton.mpr hne_r1⟩
              rw [hr2_eq, Finset.mem_singleton] at h'; exact h'
            rw [hux0_eq_r2]; exact hr2_nR
          exact cfg.k_y_not_T1_fresh hzW huv₀ huw₀ hv₀w₀ hxu₀ hxv₀ hxw₀ ht0_eq hy0_eq hr0_eq
            (ht_eq_k ▸ ht) (ht_eq_k ▸ ht_T1) hux0_nR
        · -- `y ∈ Q \ QW`: `r₂ = s(u, x) ∈ oppEdgeG G (tQ y) y ⊆ Frest ⊆ Hk`!
          refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y, Finset.mem_sdiff.mpr ⟨hyQ, hyQW⟩, ?_⟩)
          refine Finset.mem_filter.mpr ⟨?_, mem_edgeSet_of_mem_triEdges ht hr2_t⟩
          rw [hr2_eq_ux, htQ_eq, hy_eq, oppEdgeSet_quad huv huw hxu hxv hxw]
          exact Finset.mem_singleton_self _
      · -- `W_out` case (`b ∉ triEdges (tQ y)`): `t` is a valid `W_out` candidate, so `t` hits `packEdges W`!
        have hcand : cfg.IsWOutCand t := by
          refine ⟨ht, ht_T1, ?_, h1, ?_⟩
          · rw [Finset.disjoint_left]; intro e het he; exact (havoid e het).1 he
          · intro y' hy' e he_in hey'
            change e ∈ triEdges t ∩ cfg.EredQ at he_in
            rw [hr1_eq, Finset.mem_singleton] at he_in; subst he_in
            have hy_eq' : y' = y := by
              by_contra hne
              exact Finset.disjoint_left.mp (cfg.hQ_pack.2 hy' hyQ hne) hey' hr1_y
            subst hy_eq'
            rw [Finset.disjoint_left]
            intro e' he't he'tQ
            have he'B : e' ∈ triEdges t ∩ packEdges cfg.T :=
              Finset.mem_inter.mpr ⟨he't, mem_packEdges.mpr ⟨cfg.tQ y', cfg.htQ_mem y' hy', he'tQ⟩⟩
            rw [hb_eq, Finset.mem_singleton] at he'B
            subst he'B
            exact hb_tQ he'tQ
        have hnd := hW_max t hcand
        rcases Finset.not_disjoint_iff.mp hnd with ⟨e, het, heW⟩
        have ha := havoid e het
        have he_nB : e ∉ packEdges cfg.T := fun heB =>
          ha.2.1 (hEblueW_sub_U (Finset.mem_inter.mpr ⟨heW, heB⟩))
        have he_nR : e ∉ cfg.EredQ := fun heR =>
          ha.2.2 (Finset.mem_inter.mpr ⟨heW, heR⟩)
        have he_ne_b : e ≠ b := fun h => he_nB (h ▸ hb_B)
        have he_ne_r1 : e ≠ r₁ := fun h => he_nR (h ▸ hr1_R)
        have he_eq_r2 : e = r₂ := by
          have h' : e ∈ (triEdges t \ {b}) \ {r₁} :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨het, Finset.notMem_singleton.mpr he_ne_b⟩,
              Finset.notMem_singleton.mpr he_ne_r1⟩
          rw [hr2_eq, Finset.mem_singleton] at h'; exact h'
        rw [← he_eq_r2]
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨heW, he_nB⟩, he_nR⟩))

/-- Cardinality helper for the keep-bound sets (`EblueW`, `EredW`, `EoutW`, `Frest`). -/
lemma keep_sets_card_le [DecidablePred (· ∈ G.edgeSet)] :
    (packEdges cfg.W ∩ packEdges cfg.T).card ≤ cfg.W.card ∧
    (packEdges cfg.W ∩ cfg.EredQ).card ≤ cfg.W.card ∧
    ((packEdges cfg.W \ packEdges cfg.T) \ cfg.EredQ).card ≤ cfg.W.card ∧
    ((cfg.Q \ cfg.QW).biUnion (fun y => oppEdgeG G (cfg.tQ y) y)).card ≤ cfg.Q.card - cfg.W.card := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hsub : packEdges cfg.W ∩ packEdges cfg.T ⊆ cfg.W.image cfg.eW := by
      intro e he
      rcases Finset.mem_inter.mp he with ⟨heW, heB⟩
      rcases mem_packEdges.mp heW with ⟨z, hzW, hez⟩
      have h1 : e ∈ triEdges z ∩ packEdges cfg.T := Finset.mem_inter.mpr ⟨hez, heB⟩
      rw [(cfg.heW_mem z hzW).1, Finset.mem_singleton] at h1
      exact h1 ▸ Finset.mem_image_of_mem cfg.eW hzW
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  · have hsub : packEdges cfg.W ∩ cfg.EredQ ⊆ cfg.W.image cfg.rW := by
      intro e he
      rcases Finset.mem_inter.mp he with ⟨heW, heR⟩
      rcases mem_packEdges.mp heW with ⟨z, hzW, hez⟩
      have h1 : e ∈ triEdges z ∩ (packEdges cfg.Q \ packEdges cfg.T) := Finset.mem_inter.mpr ⟨hez, heR⟩
      rw [(cfg.hrW_mem z hzW).1, Finset.mem_singleton] at h1
      exact h1 ▸ Finset.mem_image_of_mem cfg.rW hzW
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  · have hsub : (packEdges cfg.W \ packEdges cfg.T) \ cfg.EredQ ⊆
        cfg.W.biUnion (fun z => (triEdges z \ packEdges cfg.T) \ cfg.EredQ) := by
      intro e he
      rcases Finset.mem_sdiff.mp he with ⟨he1, he_nR⟩
      rcases Finset.mem_sdiff.mp he1 with ⟨heW, he_nB⟩
      rcases mem_packEdges.mp heW with ⟨z, hzW, hez⟩
      exact Finset.mem_biUnion.mpr ⟨z, hzW, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hez, he_nB⟩, he_nR⟩⟩
    calc
      ((packEdges cfg.W \ packEdges cfg.T) \ cfg.EredQ).card
          ≤ (cfg.W.biUnion (fun z => (triEdges z \ packEdges cfg.T) \ cfg.EredQ)).card := Finset.card_le_card hsub
      _ ≤ ∑ z ∈ cfg.W, ((triEdges z \ packEdges cfg.T) \ cfg.EredQ).card := Finset.card_biUnion_le
      _ ≤ ∑ _z ∈ cfg.W, 1 := by
        refine Finset.sum_le_sum (fun z hzW => ?_)
        have he1 : cfg.eW z ∈ triEdges z :=
          (Finset.mem_inter.mp (by rw [(cfg.heW_mem z hzW).1]; exact Finset.mem_singleton_self _)).1
        have he1_B : cfg.eW z ∈ packEdges cfg.T :=
          mem_packEdges.mpr ⟨cfg.tW z, cfg.htW_mem z hzW, (cfg.heW_mem z hzW).2⟩
        have hr1_inter : cfg.rW z ∈ triEdges z ∩ (packEdges cfg.Q \ packEdges cfg.T) := by
          rw [(cfg.hrW_mem z hzW).1]; exact Finset.mem_singleton_self _
        have hr1 : cfg.rW z ∈ triEdges z := (Finset.mem_inter.mp hr1_inter).1
        have hr1_R : cfg.rW z ∈ cfg.EredQ := (Finset.mem_inter.mp hr1_inter).2
        have hne : cfg.eW z ≠ cfg.rW z := fun h => (Finset.mem_sdiff.mp hr1_R).2 (h ▸ he1_B)
        have hsub2 : (triEdges z \ packEdges cfg.T) \ cfg.EredQ ⊆ triEdges z \ {cfg.eW z, cfg.rW z} := by
          intro e he
          rcases Finset.mem_sdiff.mp he with ⟨he1', he_nR⟩
          rcases Finset.mem_sdiff.mp he1' with ⟨hez, he_nB⟩
          refine Finset.mem_sdiff.mpr ⟨hez, ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (rfl | rfl)
          · exact he_nB he1_B
          · exact he_nR hr1_R
        calc
          ((triEdges z \ packEdges cfg.T) \ cfg.EredQ).card
              ≤ (triEdges z \ {cfg.eW z, cfg.rW z}).card := Finset.card_le_card hsub2
          _ = 1 := by
            have hp : ({cfg.eW z, cfg.rW z} : Finset (Sym2 V)) ⊆ triEdges z := by
              intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
              rcases he with rfl | rfl <;> assumption
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hp, Finset.card_pair hne,
              card_triEdges_of_isNClique (cfg.hW_pack.1 z hzW)]
      _ = cfg.W.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
  · calc
      ((cfg.Q \ cfg.QW).biUnion (fun y => oppEdgeG G (cfg.tQ y) y)).card
          ≤ ∑ y ∈ cfg.Q \ cfg.QW, (oppEdgeG G (cfg.tQ y) y).card := Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ cfg.Q \ cfg.QW, 1 := by
        refine Finset.sum_le_sum (fun y hy => ?_)
        rcases cfg.quad_Q (Finset.sdiff_subset hy) with ⟨u, v, w, x, huv, huw, _, hxu, hxv, hxw, ht_eq, hy_eq, _⟩
        calc
          (oppEdgeG G (cfg.tQ y) y).card ≤ (oppEdgeSet (cfg.tQ y) y).card := Finset.card_filter_le _ _
          _ = 1 := by rw [ht_eq, hy_eq, oppEdgeSet_quad huv huw hxu hxv hxw, Finset.card_singleton]
      _ = (cfg.Q \ cfg.QW).card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
      _ = cfg.Q.card - cfg.W.card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr cfg.QW_subset_Q, cfg.card_QW]

/-- Complete Part 5 theorem: given a maximal `TuzaConfig` on a finite `V`, deduce `265 * τ ≤ 759 * ν`! -/
lemma main_265_759 [Fintype V] [Nonempty V]
    (hW_max : ∀ z : Finset V, cfg.IsWOutCand z → ¬ Disjoint (triEdges z) (packEdges cfg.W)) :
    265 * triangleCoverNumber G ≤ 759 * cfg.T.card := by
  classical
  let B := packEdges cfg.T
  let B1 := B \ cfg.EblueQ
  let EblueW := packEdges cfg.W ∩ B
  let EredW := packEdges cfg.W ∩ cfg.EredQ
  let EoutW := (packEdges cfg.W \ B) \ cfg.EredQ
  let Frest := (cfg.Q \ cfg.QW).biUnion (fun y => oppEdgeG G (cfg.tQ y) y)
  have hB1_card : B1.card = 3 * cfg.T.card - cfg.Q.card := cfg.card_B1
  have hEblueQ_card : cfg.EblueQ.card = cfg.Q.card := cfg.card_EblueQ
  have hEredQ_card : cfg.EredQ.card = 2 * cfg.Q.card := cfg.card_EredQ
  rcases cfg.keep_sets_card_le with ⟨hEblueW_c, hEredW_c, hEoutW_c, hFrest_c⟩
  change EblueW.card ≤ cfg.W.card at hEblueW_c
  change EredW.card ≤ cfg.W.card at hEredW_c
  change EoutW.card ≤ cfg.W.card at hEoutW_c
  change Frest.card ≤ cfg.Q.card - cfg.W.card at hFrest_c
  have hEblueW_sub_B1 : EblueW ⊆ B1 := by
    intro e he
    rcases Finset.mem_inter.mp he with ⟨heW, heB⟩
    rcases mem_packEdges.mp heW with ⟨z, hzW, hez⟩
    exact Finset.mem_sdiff.mpr ⟨heB, fun h => Finset.disjoint_left.mp (cfg.hW_disj_blueQ z hzW) hez h⟩
  have hEredW_sub_EredQ : EredW ⊆ cfg.EredQ := Finset.inter_subset_right
  have hQW_le_Q : cfg.W.card ≤ cfg.Q.card := cfg.card_QW ▸ Finset.card_le_card cfg.QW_subset_Q
  have hTQW_le_T : cfg.Q.card + cfg.W.card ≤ cfg.T.card := by
    have hsub : cfg.TQ ∪ cfg.TW ⊆ cfg.T := Finset.union_subset cfg.TQ_subset_T cfg.TW_subset_T
    have hc : (cfg.TQ ∪ cfg.TW).card = cfg.Q.card + cfg.W.card := by
      rw [Finset.card_union_of_disjoint cfg.disj_TQ_TW, cfg.card_TQ, cfg.card_TW]
    exact hc ▸ Finset.card_le_card hsub
  -- Every triangle of `G` has `1, 2,` or `3` edges in `B` (since `T` is maximal)
  have htri_hit_B : ∀ t : Finset V, G.IsNClique 3 t → 1 ≤ (triEdges t ∩ B).card := by
    intro t ht
    by_contra h0
    have hdisj : Disjoint (triEdges t) B :=
      Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by omega))
    have hT' := isFinPacking_insert cfg.hT_pack ht hdisj
    have ht_nmem := not_mem_of_disjoint_packEdges ht hdisj
    have hle := cfg.hT_max (insert t cfg.T) hT'
    rw [Finset.card_insert_of_notMem ht_nmem] at hle
    omega
  -- Define `F1` (triangles avoiding `packEdges Q`) and `IsT2` (`T₂`-triangles)
  let F1 (t : Finset V) : Prop := G.IsNClique 3 t ∧ Disjoint (triEdges t) (packEdges cfg.Q)
  let IsT2 (t : Finset V) : Prop := (triEdges t ∩ B).card = 2
  have hF1_T2_or_T3 : ∀ t : Finset V, F1 t → IsT2 t ∨ triEdges t ⊆ B1 := by
    intro t ⟨ht, hdQ⟩
    have hge1 := htri_hit_B t ht
    have hle3 : (triEdges t ∩ B).card ≤ 3 :=
      (Finset.card_le_card Finset.inter_subset_left).trans (by rw [card_triEdges_of_isNClique ht])
    have hne1 : (triEdges t ∩ B).card ≠ 1 := by
      intro h1
      have hQ' := isFinPacking_insert cfg.hQ_pack ht hdQ
      have hQ'_T1 : ∀ s ∈ insert t cfg.Q, (triEdges s ∩ B).card = 1 := by
        intro s hs; rcases Finset.mem_insert.mp hs with h | hs
        · rw [h]; exact h1
        · exact cfg.hQ_T1 s hs
      have ht_nmem := not_mem_of_disjoint_packEdges ht hdQ
      have hle := cfg.hQ_max (insert t cfg.Q) hQ' hQ'_T1
      rw [Finset.card_insert_of_notMem ht_nmem] at hle
      omega
    by_cases h2 : (triEdges t ∩ B).card = 2
    · left; exact h2
    · right
      have h3 : (triEdges t ∩ B).card = 3 := by omega
      have hsub_B : triEdges t ⊆ B := by
        have heq : triEdges t ∩ B = triEdges t :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_left
            (by rw [card_triEdges_of_isNClique ht, h3])
        intro e het; exact (Finset.mem_inter.mp (heq.symm ▸ het)).2
      intro e het
      exact Finset.mem_sdiff.mpr ⟨hsub_B het, fun h => Finset.disjoint_left.mp hdQ het (Finset.mem_inter.mp h).1⟩
  -- Construct lexicographically maximal `F1`-packing `M = P ∪ R`
  let K : ℕ := Fintype.card (Finset V) + 1
  let validM : Finset (Finset (Finset V)) :=
    Finset.univ.filter (fun M' => IsFinPacking G M' ∧ ∀ t ∈ M', F1 t)
  have hneM : validM.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨by simp, by simp⟩, by simp⟩⟩
  rcases Finset.exists_max_image validM (fun M' => (M'.filter IsT2).card * K + M'.card) hneM with
    ⟨M, hM_mem, hM_max⟩
  rcases (Finset.mem_filter.mp hM_mem).2 with ⟨hM_pack, hM_F1⟩
  have hM_lex : ∀ M' : Finset (Finset V), IsFinPacking G M' → (∀ t ∈ M', F1 t) →
      (M'.filter IsT2).card < (M.filter IsT2).card ∨
      ((M'.filter IsT2).card = (M.filter IsT2).card ∧ M'.card ≤ M.card) := by
    intro M' hM'p hM'F
    have hle := hM_max M' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM'p, hM'F⟩)
    have hK1 : M.card < K := Nat.lt_succ_of_le (Finset.card_le_univ M)
    have hK2 : M'.card < K := Nat.lt_succ_of_le (Finset.card_le_univ M')
    by_cases hlt : (M'.filter IsT2).card < (M.filter IsT2).card
    · left; exact hlt
    · right
      by_cases hgt : (M.filter IsT2).card < (M'.filter IsT2).card
      · exfalso
        have hstep : ((M.filter IsT2).card + 1) * K ≤ (M'.filter IsT2).card * K :=
          Nat.mul_le_mul_right K hgt
        rw [Nat.add_mul, Nat.one_mul] at hstep
        omega
      · have heq : (M'.filter IsT2).card = (M.filter IsT2).card := by omega
        rw [heq] at hle
        exact ⟨heq, by omega⟩
  let P := M.filter IsT2
  let R := M.filter (fun t => ¬ IsT2 t)
  have hPR_card : P.card + R.card = M.card := by
    have hd : Disjoint P R := by
      rw [Finset.disjoint_left]; intro s hs1 hs2
      exact (Finset.mem_filter.mp hs2).2 (Finset.mem_filter.mp hs1).2
    have hu : P ∪ R = M := by
      ext s; simp only [P, R, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; by_cases ht2 : IsT2 s
        · exact Or.inl ⟨h, ht2⟩
        · exact Or.inr ⟨h, ht2⟩
    rw [← Finset.card_union_of_disjoint hd, hu]
  have hpack : cfg.Q.card + P.card + R.card ≤ cfg.T.card := by
    have hdQM : Disjoint (packEdges cfg.Q) (packEdges M) := by
      rw [Finset.disjoint_right]
      intro e heM heQ
      rcases mem_packEdges.mp heM with ⟨t, htM, het⟩
      exact Finset.disjoint_left.mp (hM_F1 t htM).2 het heQ
    have hdQM_sets : Disjoint cfg.Q M := by
      rw [Finset.disjoint_left]
      intro s hs1 hs2
      rcases Finset.card_pos.mp (by rw [card_triEdges_of_isNClique (hM_pack.1 s hs2)]; omega) with ⟨e, he⟩
      exact Finset.disjoint_left.mp hdQM (mem_packEdges.mpr ⟨s, hs1, he⟩) (mem_packEdges.mpr ⟨s, hs2, he⟩)
    have hQM_pack : IsFinPacking G (cfg.Q ∪ M) := by
      refine ⟨?_, ?_⟩
      · intro s hs; rcases Finset.mem_union.mp hs with hs | hs
        · exact cfg.hQ_pack.1 s hs
        · exact hM_pack.1 s hs
      · intro s₁ hs1 s₂ hs2 hne
        rcases Finset.mem_union.mp hs1 with h1 | h1 <;> rcases Finset.mem_union.mp hs2 with h2 | h2
        · exact cfg.hQ_pack.2 h1 h2 hne
        · exact hdQM.mono (Finset.subset_biUnion_of_mem triEdges h1) (Finset.subset_biUnion_of_mem triEdges h2)
        · exact (hdQM.mono (Finset.subset_biUnion_of_mem triEdges h2) (Finset.subset_biUnion_of_mem triEdges h1)).symm
        · exact hM_pack.2 h1 h2 hne
    have hle := cfg.hT_max (cfg.Q ∪ M) hQM_pack
    rw [Finset.card_union_of_disjoint hdQM_sets] at hle
    omega
  -- Helper for `Eblue`/`Ered` cardinality of any `IsT2`-packing
  have hT2_pack_cards : ∀ (S : Finset (Finset V)), IsFinPacking G S → (∀ t ∈ S, F1 t ∧ IsT2 t) →
      (packEdges S ∩ B) ⊆ B1 ∧ (packEdges S ∩ B).card ≤ 2 * S.card ∧ (packEdges S \ B).card ≤ S.card := by
    intro S hSp hSF
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      rcases Finset.mem_inter.mp he with ⟨heS, heB⟩
      rcases mem_packEdges.mp heS with ⟨t, htS, het⟩
      exact Finset.mem_sdiff.mpr ⟨heB, fun h =>
        Finset.disjoint_left.mp (hSF t htS).1.2 het (Finset.mem_inter.mp h).1⟩
    · have hsub : packEdges S ∩ B ⊆ S.biUnion (fun t => triEdges t ∩ B) := by
        intro e he; rcases Finset.mem_inter.mp he with ⟨heS, heB⟩
        rcases mem_packEdges.mp heS with ⟨t, htS, het⟩
        exact Finset.mem_biUnion.mpr ⟨t, htS, Finset.mem_inter.mpr ⟨het, heB⟩⟩
      calc
        (packEdges S ∩ B).card ≤ (S.biUnion (fun t => triEdges t ∩ B)).card := Finset.card_le_card hsub
        _ ≤ ∑ t ∈ S, (triEdges t ∩ B).card := Finset.card_biUnion_le
        _ = ∑ _t ∈ S, 2 := Finset.sum_congr rfl (fun t ht => (hSF t ht).2)
        _ = 2 * S.card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    · have hsub : packEdges S \ B ⊆ S.biUnion (fun t => triEdges t \ B) := by
        intro e he; rcases Finset.mem_sdiff.mp he with ⟨heS, he_nB⟩
        rcases mem_packEdges.mp heS with ⟨t, htS, het⟩
        exact Finset.mem_biUnion.mpr ⟨t, htS, Finset.mem_sdiff.mpr ⟨het, he_nB⟩⟩
      calc
        (packEdges S \ B).card ≤ (S.biUnion (fun t => triEdges t \ B)).card := Finset.card_le_card hsub
        _ ≤ ∑ t ∈ S, (triEdges t \ B).card := Finset.card_biUnion_le
        _ ≤ ∑ _t ∈ S, 1 := by
          refine Finset.sum_le_sum (fun t ht => ?_)
          rw [Finset.card_sdiff, card_triEdges_of_isNClique (hSp.1 t ht),
            Finset.inter_comm, (hSF t ht).2]
        _ = S.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
  let EblueP := packEdges P ∩ B
  let EredP := packEdges P \ B
  have hP_pack : IsFinPacking G P := isFinPacking_subset hM_pack (Finset.filter_subset _ _)
  have hP_F : ∀ t ∈ P, F1 t ∧ IsT2 t := fun t ht => ⟨hM_F1 t (Finset.mem_filter.mp ht).1, (Finset.mem_filter.mp ht).2⟩
  rcases hT2_pack_cards P hP_pack hP_F with ⟨hEblueP_B1, hEblueP_c, hEredP_c⟩
  change EblueP.card ≤ 2 * P.card at hEblueP_c
  change EredP.card ≤ P.card at hEredP_c
  have hR_pack : IsFinPacking G R := isFinPacking_subset hM_pack (Finset.filter_subset _ _)
  have hR_sub_B1 : packEdges R ⊆ B1 := by
    intro e he
    rcases mem_packEdges.mp he with ⟨t, htR, het⟩
    rcases Finset.mem_filter.mp htR with ⟨htM, hnotT2⟩
    rcases hF1_T2_or_T3 t (hM_F1 t htM) with hT2 | hsub
    · exact absurd hT2 hnotT2
    · exact hsub het
  have hR_c : (packEdges R).card = 3 * R.card := card_packEdges hR_pack
  -- Every `F1 ∧ IsT2` triangle MUST hit `packEdges P` (by `hM_lex`!)
  have hT2_hits_P : ∀ t : Finset V, F1 t → IsT2 t → ¬ Disjoint (triEdges t) (packEdges P) := by
    intro t htF ht2 hdP
    have hP' := isFinPacking_insert hP_pack htF.1 hdP
    have hP'_F : ∀ s ∈ insert t P, F1 s := by
      intro s hs; rcases Finset.mem_insert.mp hs with h | hs
      · rw [h]; exact htF
      · exact (hP_F s hs).1
    have ht_nmem := not_mem_of_disjoint_packEdges htF.1 hdP
    have hfil : (insert t P).filter IsT2 = insert t P :=
      Finset.filter_true_of_mem (fun s hs => by
        rcases Finset.mem_insert.mp hs with h | hs
        · rw [h]; exact ht2
        · exact (hP_F s hs).2)
    have hcard : ((insert t P).filter IsT2).card = (M.filter IsT2).card + 1 := by
      rw [hfil, Finset.card_insert_of_notMem ht_nmem]
    rcases hM_lex (insert t P) hP' hP'_F with hlt | ⟨heq, _⟩ <;> omega
  -- Construct `Q2`: maximal `F1 ∧ IsT2` packing avoiding `EblueP ∪ packEdges R`
  let validQ2 : Finset (Finset (Finset V)) :=
    Finset.univ.filter (fun Q' => IsFinPacking G Q' ∧
      ∀ y ∈ Q', F1 y ∧ IsT2 y ∧ Disjoint (triEdges y) (EblueP ∪ packEdges R))
  have hneQ2 : validQ2.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨by simp, by simp⟩, by simp⟩⟩
  rcases Finset.exists_max_image validQ2 Finset.card hneQ2 with ⟨Q2, hQ2_mem, hQ2_max⟩
  rcases (Finset.mem_filter.mp hQ2_mem).2 with ⟨hQ2_pack, hQ2_prop⟩
  let EblueQ2 := packEdges Q2 ∩ B
  let EredQ2 := packEdges Q2 \ B
  rcases hT2_pack_cards Q2 hQ2_pack (fun y hy => ⟨(hQ2_prop y hy).1, (hQ2_prop y hy).2.1⟩) with
    ⟨hEblueQ2_B1, hEblueQ2_c, hEredQ2_c⟩
  change EblueQ2.card ≤ 2 * Q2.card at hEblueQ2_c
  change EredQ2.card ≤ Q2.card at hEredQ2_c
  have hQ2_hits_max : ∀ y : Finset V, F1 y → IsT2 y → Disjoint (triEdges y) (EblueP ∪ packEdges R) →
      ¬ Disjoint (triEdges y) (packEdges Q2) := by
    intro y hyF hy2 hd1 hdQ2
    have hQ' := isFinPacking_insert hQ2_pack hyF.1 hdQ2
    have hy_nmem := not_mem_of_disjoint_packEdges hyF.1 hdQ2
    have hmem : insert y Q2 ∈ validQ2 := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQ', fun s hs => ?_⟩
      rcases Finset.mem_insert.mp hs with h | hs
      · rw [h]; exact ⟨hyF, hy2, hd1⟩
      · exact hQ2_prop s hs
    have hle := hQ2_max (insert y Q2) hmem
    rw [Finset.card_insert_of_notMem hy_nmem] at hle
    omega
  -- Construct `Q3`: maximal `F1 ∧ IsT2` packing avoiding `EblueP ∪ packEdges R ∪ EblueQ2` and hitting `EredQ2`
  let validQ3 : Finset (Finset (Finset V)) :=
    Finset.univ.filter (fun Q' => IsFinPacking G Q' ∧
      ∀ w ∈ Q', F1 w ∧ IsT2 w ∧ Disjoint (triEdges w) (EblueP ∪ packEdges R ∪ EblueQ2) ∧
        ¬ Disjoint (triEdges w) EredQ2)
  have hneQ3 : validQ3.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨by simp, by simp⟩, by simp⟩⟩
  rcases Finset.exists_max_image validQ3 Finset.card hneQ3 with ⟨Q3, hQ3_mem, hQ3_max⟩
  rcases (Finset.mem_filter.mp hQ3_mem).2 with ⟨hQ3_pack, hQ3_prop⟩
  let EblueQ3 := packEdges Q3 ∩ B
  let EredQ3 := packEdges Q3 \ B
  rcases hT2_pack_cards Q3 hQ3_pack (fun w hw => ⟨(hQ3_prop w hw).1, (hQ3_prop w hw).2.1⟩) with
    ⟨hEblueQ3_B1, hEblueQ3_c, hEredQ3_c⟩
  change EblueQ3.card ≤ 2 * Q3.card at hEblueQ3_c
  change EredQ3.card ≤ Q3.card at hEredQ3_c
  have hQ3_hits_max : ∀ w : Finset V, F1 w → IsT2 w →
      Disjoint (triEdges w) (EblueP ∪ packEdges R ∪ EblueQ2) → ¬ Disjoint (triEdges w) EredQ2 →
      ¬ Disjoint (triEdges w) (packEdges Q3) := by
    intro w hwF hw2 hd1 hhit hdQ3
    have hQ' := isFinPacking_insert hQ3_pack hwF.1 hdQ3
    have hw_nmem := not_mem_of_disjoint_packEdges hwF.1 hdQ3
    have hmem : insert w Q3 ∈ validQ3 := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQ', fun s hs => ?_⟩
      rcases Finset.mem_insert.mp hs with h | hs
      · rw [h]; exact ⟨hwF, hw2, hd1, hhit⟩
      · exact hQ3_prop s hs
    have hle := hQ3_max (insert w Q3) hmem
    rw [Finset.card_insert_of_notMem hw_nmem] at hle
    omega
  -- Common `⊆ G.edgeSet` facts for Max-Cut bounds
  have hB_sub_G : ∀ e ∈ B, e ∈ G.edgeSet := packEdges_subset_edgeSet cfg.hT_pack.1
  have hQ_sub_G : ∀ e ∈ packEdges cfg.Q, e ∈ G.edgeSet := packEdges_subset_edgeSet cfg.hQ_pack.1
  have hW_sub_G : ∀ e ∈ packEdges cfg.W, e ∈ G.edgeSet := packEdges_subset_edgeSet cfg.hW_pack.1
  have hP_sub_G : ∀ e ∈ packEdges P, e ∈ G.edgeSet := packEdges_subset_edgeSet hP_pack.1
  have hR_sub_G : ∀ e ∈ packEdges R, e ∈ G.edgeSet := packEdges_subset_edgeSet hR_pack.1
  have hQ2_sub_G : ∀ e ∈ packEdges Q2, e ∈ G.edgeSet := packEdges_subset_edgeSet hQ2_pack.1
  have hQ3_sub_G : ∀ e ∈ packEdges Q3, e ∈ G.edgeSet := packEdges_subset_edgeSet hQ3_pack.1
  have hFrest_sub_G : ∀ e ∈ Frest, e ∈ G.edgeSet := fun e he => by
    rcases Finset.mem_biUnion.mp he with ⟨y, _, hf⟩; exact (Finset.mem_filter.mp hf).2
  -- Generic Max-Cut cardinality helper for keep-bounds:
  -- For `U ⊆ B1` and extra edge set `X`, `2 * |EblueQ ∪ U ∪ EredW| + |(B1 \ U) ∪ (EredQ \ EredW) ∪ X ∪ EoutW ∪ Frest|`
  -- is at most `3 * T.card + 4 * Q.card + W.card + U.card + X.card`!
  have hkeep_arith : ∀ (U X : Finset (Sym2 V)), U ⊆ B1 →
      2 * (cfg.EblueQ ∪ U ∪ EredW).card +
      ((B1 \ U) ∪ (cfg.EredQ \ EredW) ∪ X ∪ EoutW ∪ Frest).card ≤
      3 * cfg.T.card + 4 * cfg.Q.card + cfg.W.card + U.card + X.card := by
    intro U X hU_B1
    have hD_le : (cfg.EblueQ ∪ U ∪ EredW).card ≤ cfg.Q.card + U.card + EredW.card := by
      calc
        _ ≤ (cfg.EblueQ ∪ U).card + EredW.card := Finset.card_union_le _ _
        _ ≤ cfg.EblueQ.card + U.card + EredW.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ = cfg.Q.card + U.card + EredW.card := by rw [hEblueQ_card]
    have hH_le : ((B1 \ U) ∪ (cfg.EredQ \ EredW) ∪ X ∪ EoutW ∪ Frest).card ≤
        (B1 \ U).card + (cfg.EredQ \ EredW).card + X.card + EoutW.card + Frest.card := by
      calc
        _ ≤ _ + Frest.card := Finset.card_union_le _ _
        _ ≤ (_ + EoutW.card) + Frest.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ ((_ + X.card) + EoutW.card) + Frest.card :=
          Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
        _ ≤ (((B1 \ U).card + (cfg.EredQ \ EredW).card) + X.card) + EoutW.card + Frest.card :=
          Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _) _
    have hB1U : (B1 \ U).card = B1.card - U.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hU_B1]
    have hER : (cfg.EredQ \ EredW).card = cfg.EredQ.card - EredW.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hEredW_sub_EredQ]
    have hU_le_B1 : U.card ≤ B1.card := Finset.card_le_card hU_B1
    have hER_le : EredW.card ≤ cfg.EredQ.card := Finset.card_le_card hEredW_sub_EredQ
    omega
  -- Common `T₁ / T₂ / T₃` dispatch for keep-bounds:
  -- Given `U ⊆ B1` (`EblueW ⊆ U`) and `X`, if every `F1 ∧ IsT2` triangle avoiding `U` has its red edge in `X`,
  -- then `2 * τ ≤ 3n + 4q₁ + w + |U| + |X|`!
  have hkeep_bound : ∀ (U X : Finset (Sym2 V)), U ⊆ B1 → EblueW ⊆ U →
      (∀ e ∈ X, e ∈ G.edgeSet) →
      (∀ t : Finset V, F1 t → IsT2 t → Disjoint (triEdges t) U → ∀ e ∈ triEdges t, e ∉ B → e ∈ X) →
      2 * triangleCoverNumber G ≤ 3 * cfg.T.card + 4 * cfg.Q.card + cfg.W.card + U.card + X.card := by
    intro U X hU_B1 hEW_U hX_G hT2_X
    let D := cfg.EblueQ ∪ U ∪ EredW
    let H := (B1 \ U) ∪ (cfg.EredQ \ EredW) ∪ X ∪ EoutW ∪ Frest
    have hD_G : ∀ e ∈ D, e ∈ G.edgeSet := by
      intro e he
      rcases Finset.mem_union.mp he with he | he
      · rcases Finset.mem_union.mp he with he | he
        · exact hB_sub_G e (Finset.mem_inter.mp he).2
        · exact hB_sub_G e (Finset.mem_sdiff.mp (hU_B1 he)).1
      · exact hQ_sub_G e (Finset.mem_sdiff.mp (Finset.mem_inter.mp he).2).1
    have hH_G : ∀ e ∈ H, e ∈ G.edgeSet := by
      intro e he
      rcases Finset.mem_union.mp he with he | he
      · rcases Finset.mem_union.mp he with he | he
        · rcases Finset.mem_union.mp he with he | he
          · rcases Finset.mem_union.mp he with he | he
            · exact hB_sub_G e (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp he).1).1
            · exact hQ_sub_G e (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp he).1).1
          · exact hX_G e he
        · exact hW_sub_G e (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp he).1).1
      · exact hFrest_sub_G e he
    have hcov : ∀ t : Finset V, G.IsNClique 3 t → (∃ e ∈ D, e ∈ triEdges t) ∨ triEdges t ⊆ H := by
      intro t ht
      by_cases hhit : ∃ e ∈ D, e ∈ triEdges t
      · left; exact hhit
      · right
        push Not at hhit
        have hdisjD : Disjoint (triEdges t) D := by
          rw [Finset.disjoint_left]; intro e het heD; exact hhit e heD het
        have hge1 := htri_hit_B t ht
        have hle3 : (triEdges t ∩ B).card ≤ 3 :=
          (Finset.card_le_card Finset.inter_subset_left).trans (by rw [card_triEdges_of_isNClique ht])
        by_cases h1 : (triEdges t ∩ B).card = 1
        · have hsub := cfg.T1_edges_in_Hkeep hW_max hEW_U ht h1 hdisjD
          intro e het
          have h' := hsub het
          simp only [H, Finset.mem_union] at h' ⊢
          rcases h' with ((h' | h') | h') | h'
          · left; left; left; left; exact h'
          · left; left; left; right; exact h'
          · left; right; exact h'
          · right; exact h'
        · -- `(triEdges t ∩ B).card ∈ {2, 3}`
          intro e het
          by_cases heB : e ∈ B
          · have he_nEQ : e ∉ cfg.EblueQ := fun h => hhit e (Finset.mem_union_left _ (Finset.mem_union_left _ h)) het
            have he_nU : e ∉ U := fun h => hhit e (Finset.mem_union_left _ (Finset.mem_union_right _ h)) het
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨heB, he_nEQ⟩, he_nU⟩))))
          · -- `e ∉ B`, so `(triEdges t ∩ B).card` cannot be 3, hence `IsT2 t`!
            have hT2 : IsT2 t := by
              have hlt3 : (triEdges t ∩ B).card < 3 := by
                have hne : triEdges t ∩ B ≠ triEdges t := fun h => heB (Finset.mem_inter.mp (h.symm ▸ het)).2
                have hss : triEdges t ∩ B ⊂ triEdges t :=
                  Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, hne⟩
                calc
                  (triEdges t ∩ B).card < (triEdges t).card := Finset.card_lt_card hss
                  _ = 3 := card_triEdges_of_isNClique ht
              omega
            by_cases heR : e ∈ cfg.EredQ
            · have he_nEW : e ∉ EredW := fun h => hhit e (Finset.mem_union_right _ h) het
              exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_sdiff.mpr ⟨heR, he_nEW⟩))))
            · -- `t` has 1 red edge `e ∉ EredQ` and avoids `EblueQ`, so `F1 t`!
              have hdQ : Disjoint (triEdges t) (packEdges cfg.Q) := by
                rw [Finset.disjoint_left]
                intro e' he't he'Q
                by_cases he'B : e' ∈ B
                · exact hhit e' (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨he'Q, he'B⟩))) he't
                · have h1r : (triEdges t \ B).card = 1 := by
                    rw [Finset.card_sdiff, card_triEdges_of_isNClique ht, Finset.inter_comm, hT2]
                  rcases Finset.card_eq_one.mp h1r with ⟨r0, hr0⟩
                  have h1' : e ∈ triEdges t \ B := Finset.mem_sdiff.mpr ⟨het, heB⟩
                  have h2' : e' ∈ triEdges t \ B := Finset.mem_sdiff.mpr ⟨he't, he'B⟩
                  rw [hr0, Finset.mem_singleton] at h1' h2'
                  exact heR (Finset.mem_sdiff.mpr ⟨(h1'.trans h2'.symm) ▸ he'Q, heB⟩)
              have hdU : Disjoint (triEdges t) U :=
                hdisjD.mono_right (Finset.subset_union_right.trans Finset.subset_union_left)
              exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
                (hT2_X t ⟨ht, hdQ⟩ hT2 hdU e het heB)))
    exact (two_mul_cover_le_of_del_maxCut D H hD_G hH_G hcov).trans (hkeep_arith U X hU_B1)
  -- Bound 1 (`hB1`): `τ + q₁ + w_out ≤ 3 n`
  have hB1 : triangleCoverNumber G + cfg.Q.card + cfg.W.card ≤ 3 * cfg.T.card := cfg.bound_B1
  -- Bound 2 (`hBAk`): `2 * τ ≤ 3 * n + 4 * q₁ + 2 * w_out + 3 * p`
  have hBAk : 2 * triangleCoverNumber G ≤ 3 * cfg.T.card + 4 * cfg.Q.card + 2 * cfg.W.card + 3 * P.card := by
    let UA := EblueP ∪ EblueW
    have hUA_B1 : UA ⊆ B1 := Finset.union_subset hEblueP_B1 hEblueW_sub_B1
    have hUA_c : UA.card ≤ 2 * P.card + cfg.W.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add hEblueP_c hEblueW_c)
    have h1 := hkeep_bound UA EredP hUA_B1 Finset.subset_union_right
      (fun e he => hP_sub_G e (Finset.mem_sdiff.mp he).1) (by
        intro t htF ht2 hdUA e het he_nB
        have hhitP := hT2_hits_P t htF ht2
        rcases Finset.not_disjoint_iff.mp hhitP with ⟨e', he't, he'P⟩
        have he'_nB : e' ∉ B := fun he'B =>
          Finset.disjoint_left.mp hdUA he't (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨he'P, he'B⟩))
        have h1r : (triEdges t \ B).card = 1 := by
          rw [Finset.card_sdiff, card_triEdges_of_isNClique htF.1, Finset.inter_comm, ht2]
        rcases Finset.card_eq_one.mp h1r with ⟨r0, hr0⟩
        have h1' : e ∈ triEdges t \ B := Finset.mem_sdiff.mpr ⟨het, he_nB⟩
        have h2' : e' ∈ triEdges t \ B := Finset.mem_sdiff.mpr ⟨he't, he'_nB⟩
        rw [hr0, Finset.mem_singleton] at h1' h2'
        exact (h1'.trans h2'.symm) ▸ Finset.mem_sdiff.mpr ⟨he'P, he'_nB⟩)
    omega
  -- Bound 3 (`hBB1`): `2 * τ ≤ 3 * n + 5 * q₁ + 2 * p + 3 * r + 3 * q₂`
  have hBB1 : 2 * triangleCoverNumber G ≤
      3 * cfg.T.card + 5 * cfg.Q.card + 2 * P.card + 3 * R.card + 3 * Q2.card := by
    let U1 := EblueP ∪ packEdges R ∪ EblueQ2
    have hU1_B1 : U1 ⊆ B1 := Finset.union_subset (Finset.union_subset hEblueP_B1 hR_sub_B1) hEblueQ2_B1
    have hU1_c : U1.card ≤ 2 * P.card + 3 * R.card + 2 * Q2.card := by
      calc
        U1.card ≤ (EblueP ∪ packEdges R).card + EblueQ2.card := Finset.card_union_le _ _
        _ ≤ EblueP.card + (packEdges R).card + EblueQ2.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ 2 * P.card + 3 * R.card + 2 * Q2.card := by omega
    let D := packEdges cfg.Q ∪ U1
    let H := (B1 \ U1) ∪ EredQ2
    have hD_G : ∀ e ∈ D, e ∈ G.edgeSet := by
      intro e he; rcases Finset.mem_union.mp he with he | he
      · exact hQ_sub_G e he
      · exact hB_sub_G e (Finset.mem_sdiff.mp (hU1_B1 he)).1
    have hH_G : ∀ e ∈ H, e ∈ G.edgeSet := by
      intro e he; rcases Finset.mem_union.mp he with he | he
      · exact hB_sub_G e (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp he).1).1
      · exact hQ2_sub_G e (Finset.mem_sdiff.mp he).1
    have hcov : ∀ t : Finset V, G.IsNClique 3 t → (∃ e ∈ D, e ∈ triEdges t) ∨ triEdges t ⊆ H := by
      intro t ht
      by_cases hhit : ∃ e ∈ D, e ∈ triEdges t
      · left; exact hhit
      · right
        push Not at hhit
        have hdQ : Disjoint (triEdges t) (packEdges cfg.Q) := by
          rw [Finset.disjoint_left]; intro e het heQ; exact hhit e (Finset.mem_union_left _ heQ) het
        have hdU1 : Disjoint (triEdges t) U1 := by
          rw [Finset.disjoint_left]; intro e het heU; exact hhit e (Finset.mem_union_right _ heU) het
        rcases hF1_T2_or_T3 t ⟨ht, hdQ⟩ with hT2 | hsubB1
        · intro e het
          by_cases heB : e ∈ B
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
              ⟨Finset.mem_sdiff.mpr ⟨heB, fun h => Finset.disjoint_left.mp hdQ het (Finset.mem_inter.mp h).1⟩,
                fun h => Finset.disjoint_left.mp hdU1 het h⟩)
          · have hhitQ2 := hQ2_hits_max t ⟨ht, hdQ⟩ hT2 (hdU1.mono_right Finset.subset_union_left)
            rcases Finset.not_disjoint_iff.mp hhitQ2 with ⟨e', he't, he'Q2⟩
            have he'_nB : e' ∉ B := fun he'B =>
              Finset.disjoint_left.mp hdU1 he't (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨he'Q2, he'B⟩))
            have h1r : (triEdges t \ B).card = 1 := by
              rw [Finset.card_sdiff, card_triEdges_of_isNClique ht, Finset.inter_comm, hT2]
            rcases Finset.card_eq_one.mp h1r with ⟨r0, hr0⟩
            have h1' : e ∈ triEdges t \ B := Finset.mem_sdiff.mpr ⟨het, heB⟩
            have h2' : e' ∈ triEdges t \ B := Finset.mem_sdiff.mpr ⟨he't, he'_nB⟩
            rw [hr0, Finset.mem_singleton] at h1' h2'
            exact Finset.mem_union_right _ ((h1'.trans h2'.symm) ▸ Finset.mem_sdiff.mpr ⟨he'Q2, he'_nB⟩)
        · intro e het
          exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hsubB1 het, fun h => Finset.disjoint_left.mp hdU1 het h⟩)
    have hmc := two_mul_cover_le_of_del_maxCut D H hD_G hH_G hcov
    have hD_c : D.card ≤ 3 * cfg.Q.card + U1.card := by
      calc D.card ≤ (packEdges cfg.Q).card + U1.card := Finset.card_union_le _ _
      _ = 3 * cfg.Q.card + U1.card := by rw [card_packEdges cfg.hQ_pack]
    have hH_c : H.card ≤ B1.card - U1.card + EredQ2.card := by
      calc H.card ≤ (B1 \ U1).card + EredQ2.card := Finset.card_union_le _ _
      _ = B1.card - U1.card + EredQ2.card := by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hU1_B1]
    have hU1_le_B1 : U1.card ≤ B1.card := Finset.card_le_card hU1_B1
    omega
  -- Bound 4 (`hBB1k`): `2 * τ ≤ 3 * n + 4 * q₁ + 2 * w_out + 2 * p + 3 * r + 3 * q₂`
  have hBB1k : 2 * triangleCoverNumber G ≤
      3 * cfg.T.card + 4 * cfg.Q.card + 2 * cfg.W.card + 2 * P.card + 3 * R.card + 3 * Q2.card := by
    let U1' := EblueP ∪ packEdges R ∪ EblueQ2 ∪ EblueW
    have hU1'_B1 : U1' ⊆ B1 :=
      Finset.union_subset (Finset.union_subset (Finset.union_subset hEblueP_B1 hR_sub_B1) hEblueQ2_B1) hEblueW_sub_B1
    have hU1'_c : U1'.card ≤ 2 * P.card + 3 * R.card + 2 * Q2.card + cfg.W.card := by
      calc
        U1'.card ≤ (EblueP ∪ packEdges R ∪ EblueQ2).card + EblueW.card := Finset.card_union_le _ _
        _ ≤ ((EblueP ∪ packEdges R).card + EblueQ2.card) + EblueW.card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ ((EblueP.card + (packEdges R).card) + EblueQ2.card) + EblueW.card :=
          Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
        _ ≤ 2 * P.card + 3 * R.card + 2 * Q2.card + cfg.W.card := by omega
    have h1 := hkeep_bound U1' EredQ2 hU1'_B1 Finset.subset_union_right
      (fun e he => hQ2_sub_G e (Finset.mem_sdiff.mp he).1) (by
        intro t htF ht2 hdU e het he_nB
        have hhitQ2 := hQ2_hits_max t htF ht2
          (hdU.mono_right (Finset.subset_union_left.trans Finset.subset_union_left))
        rcases Finset.not_disjoint_iff.mp hhitQ2 with ⟨e', he't, he'Q2⟩
        have he'_nB : e' ∉ B := fun he'B =>
          Finset.disjoint_left.mp hdU he't
            (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨he'Q2, he'B⟩)))
        have h1r : (triEdges t \ B).card = 1 := by
          rw [Finset.card_sdiff, card_triEdges_of_isNClique htF.1, Finset.inter_comm, ht2]
        rcases Finset.card_eq_one.mp h1r with ⟨r0, hr0⟩
        have h1' : e ∈ triEdges t \ B := Finset.mem_sdiff.mpr ⟨het, he_nB⟩
        have h2' : e' ∈ triEdges t \ B := Finset.mem_sdiff.mpr ⟨he't, he'_nB⟩
        rw [hr0, Finset.mem_singleton] at h1' h2'
        exact (h1'.trans h2'.symm) ▸ Finset.mem_sdiff.mpr ⟨he'Q2, he'_nB⟩)
    omega
  -- Bound 5 (`hBB2k`): `2 * τ ≤ 3 * n + 4 * q₁ + 2 * w_out + 2 * p + 3 * r + 2 * q₂ + 3 * q₃`
  have hBB2k : 2 * triangleCoverNumber G ≤
      3 * cfg.T.card + 4 * cfg.Q.card + 2 * cfg.W.card + 2 * P.card + 3 * R.card + 2 * Q2.card + 3 * Q3.card := by
    let U2' := EblueP ∪ packEdges R ∪ EblueQ2 ∪ EblueQ3 ∪ EblueW
    have hU2'_B1 : U2' ⊆ B1 :=
      Finset.union_subset (Finset.union_subset
        (Finset.union_subset (Finset.union_subset hEblueP_B1 hR_sub_B1) hEblueQ2_B1) hEblueQ3_B1) hEblueW_sub_B1
    have hU2'_c : U2'.card ≤ 2 * P.card + 3 * R.card + 2 * Q2.card + 2 * Q3.card + cfg.W.card := by
      calc
        U2'.card ≤ (EblueP ∪ packEdges R ∪ EblueQ2 ∪ EblueQ3).card + EblueW.card := Finset.card_union_le _ _
        _ ≤ ((EblueP ∪ packEdges R ∪ EblueQ2).card + EblueQ3.card) + EblueW.card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ (((EblueP ∪ packEdges R).card + EblueQ2.card) + EblueQ3.card) + EblueW.card :=
          Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
        _ ≤ (((EblueP.card + (packEdges R).card) + EblueQ2.card) + EblueQ3.card) + EblueW.card :=
          Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _) _
        _ ≤ 2 * P.card + 3 * R.card + 2 * Q2.card + 2 * Q3.card + cfg.W.card := by omega
    have h1 := hkeep_bound U2' EredQ3 hU2'_B1 Finset.subset_union_right
      (fun e he => hQ3_sub_G e (Finset.mem_sdiff.mp he).1) (by
        intro t htF ht2 hdU e het he_nB
        have hd_PRQ2 : Disjoint (triEdges t) (EblueP ∪ packEdges R ∪ EblueQ2) :=
          hdU.mono_right (Finset.subset_union_left.trans Finset.subset_union_left)
        have hhitQ2 := hQ2_hits_max t htF ht2 (hd_PRQ2.mono_right Finset.subset_union_left)
        have hhit_EredQ2 : ¬ Disjoint (triEdges t) EredQ2 := by
          rcases Finset.not_disjoint_iff.mp hhitQ2 with ⟨e', he't, he'Q2⟩
          have he'_nB : e' ∉ B := fun he'B =>
            Finset.disjoint_left.mp hd_PRQ2 he't (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨he'Q2, he'B⟩))
          exact Finset.not_disjoint_iff.mpr ⟨e', he't, Finset.mem_sdiff.mpr ⟨he'Q2, he'_nB⟩⟩
        have hhitQ3 := hQ3_hits_max t htF ht2 hd_PRQ2 hhit_EredQ2
        rcases Finset.not_disjoint_iff.mp hhitQ3 with ⟨e', he't, he'Q3⟩
        have he'_nB : e' ∉ B := fun he'B =>
          Finset.disjoint_left.mp hdU he't
            (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨he'Q3, he'B⟩)))
        have h1r : (triEdges t \ B).card = 1 := by
          rw [Finset.card_sdiff, card_triEdges_of_isNClique htF.1, Finset.inter_comm, ht2]
        rcases Finset.card_eq_one.mp h1r with ⟨r0, hr0⟩
        have h1' : e ∈ triEdges t \ B := Finset.mem_sdiff.mpr ⟨het, he_nB⟩
        have h2' : e' ∈ triEdges t \ B := Finset.mem_sdiff.mpr ⟨he't, he'_nB⟩
        rw [hr0, Finset.mem_singleton] at h1' h2'
        exact (h1'.trans h2'.symm) ▸ Finset.mem_sdiff.mpr ⟨he'Q3, he'_nB⟩)
    omega
  -- Bound 6 (`hBC`): `τ + q₂ + q₃ ≤ 3 * q₁ + 3 * p + 3 * r` via `universal_two_layer_cover`!
  have hBC : triangleCoverNumber G + Q2.card + Q3.card ≤ 3 * cfg.Q.card + 3 * P.card + 3 * R.card := by
    -- Extract `tOf, eOf` for `Q2` and `yOf` for `Q3`
    have hex_Q2 : ∀ y ∈ Q2, ∃ t ∈ P, ∃ e : Sym2 V,
        triEdges y \ B = {e} ∧ e ∈ triEdges t := by
      intro y hy
      rcases hQ2_prop y hy with ⟨hyF, hy2, hd1⟩
      have hhitP := hT2_hits_P y hyF hy2
      rcases Finset.not_disjoint_iff.mp hhitP with ⟨e, hey, heP⟩
      rcases mem_packEdges.mp heP with ⟨t, htP, het⟩
      have he_nB : e ∉ B := fun heB =>
        Finset.disjoint_left.mp hd1 hey (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨heP, heB⟩))
      have h1r : (triEdges y \ B).card = 1 := by
        rw [Finset.card_sdiff, card_triEdges_of_isNClique hyF.1, Finset.inter_comm, hy2]
      rcases Finset.card_eq_one.mp h1r with ⟨e0, he0⟩
      have he_in : e ∈ triEdges y \ B := Finset.mem_sdiff.mpr ⟨hey, he_nB⟩
      rw [he0, Finset.mem_singleton] at he_in
      exact ⟨t, htP, e, by rw [he0, he_in], het⟩
    let tOf (y : Finset V) : Finset V := if hy : y ∈ Q2 then Classical.choose (hex_Q2 y hy) else ∅
    let eOf (y : Finset V) : Sym2 V :=
      if hy : y ∈ Q2 then Classical.choose (Classical.choose_spec (hex_Q2 y hy)).2
      else s(Classical.arbitrary V, Classical.arbitrary V)
    have htOf_mem : ∀ y ∈ Q2, tOf y ∈ M ∧ IsT2 (tOf y) := by
      intro y hy
      have hspec := Classical.choose_spec (hex_Q2 y hy)
      have hP : tOf y ∈ P := by dsimp only [tOf]; simp only [hy, ↓reduceDIte]; exact hspec.1
      exact Finset.mem_filter.mp hP
    have heOf_spec : ∀ y ∈ Q2, triEdges y \ B = {eOf y} ∧ eOf y ∈ triEdges (tOf y) := by
      intro y hy
      dsimp only [tOf, eOf]; simp only [hy, ↓reduceDIte]
      exact Classical.choose_spec (Classical.choose_spec (hex_Q2 y hy)).2
    have hQ2_inter : ∀ y ∈ Q2, ∀ t ∈ M,
        (t = tOf y ∧ triEdges y ∩ triEdges t = {eOf y}) ∨
        (t ≠ tOf y ∧ Disjoint (triEdges y) (triEdges t)) := by
      intro y hy t htM
      rcases hQ2_prop y hy with ⟨_, _, hd1⟩
      rcases heOf_spec y hy with ⟨hred_eq, he_tOf⟩
      have he_y : eOf y ∈ triEdges y :=
        (Finset.mem_sdiff.mp (by rw [hred_eq]; exact Finset.mem_singleton_self _)).1
      have hsub_e : ∀ e ∈ triEdges y ∩ triEdges t, e = eOf y := by
        intro e he
        rcases Finset.mem_inter.mp he with ⟨hey, het⟩
        have he_nB : e ∉ B := by
          intro heB
          by_cases ht2 : IsT2 t
          · exact Finset.disjoint_left.mp hd1 hey (Finset.mem_union_left _
              (Finset.mem_inter.mpr ⟨mem_packEdges.mpr ⟨t, Finset.mem_filter.mpr ⟨htM, ht2⟩, het⟩, heB⟩))
          · exact Finset.disjoint_left.mp hd1 hey (Finset.mem_union_right _
              (mem_packEdges.mpr ⟨t, Finset.mem_filter.mpr ⟨htM, ht2⟩, het⟩))
        have he_in : e ∈ triEdges y \ B := Finset.mem_sdiff.mpr ⟨hey, he_nB⟩
        rw [hred_eq, Finset.mem_singleton] at he_in; exact he_in
      by_cases ht_eq : t = tOf y
      · left; refine ⟨ht_eq, ?_⟩
        ext e; simp only [Finset.mem_singleton]
        constructor
        · exact hsub_e e
        · rintro rfl; exact Finset.mem_inter.mpr ⟨he_y, ht_eq ▸ he_tOf⟩
      · right; refine ⟨ht_eq, ?_⟩
        rw [Finset.disjoint_left]
        intro e hey het
        have he_eq := hsub_e e (Finset.mem_inter.mpr ⟨hey, het⟩)
        subst he_eq
        exact Finset.disjoint_left.mp (hM_pack.2 htM (htOf_mem y hy).1 ht_eq) het he_tOf
    -- Extract `yOf` for `Q3`
    have hex_Q3 : ∀ w ∈ Q3, ∃ y ∈ Q2, triEdges w \ B = {eOf y} := by
      intro w hw
      rcases hQ3_prop w hw with ⟨hwF, hw2, _, hhitR⟩
      rcases Finset.not_disjoint_iff.mp hhitR with ⟨e, hew, heR2⟩
      rcases Finset.mem_sdiff.mp heR2 with ⟨heQ2, he_nB⟩
      rcases mem_packEdges.mp heQ2 with ⟨y, hyQ2, hey⟩
      have he_eq_eOf : e = eOf y := by
        have h1 : e ∈ triEdges y \ B := Finset.mem_sdiff.mpr ⟨hey, he_nB⟩
        rw [(heOf_spec y hyQ2).1, Finset.mem_singleton] at h1; exact h1
      have h1r : (triEdges w \ B).card = 1 := by
        rw [Finset.card_sdiff, card_triEdges_of_isNClique hwF.1, Finset.inter_comm, hw2]
      rcases Finset.card_eq_one.mp h1r with ⟨e0, he0⟩
      have he_in : e ∈ triEdges w \ B := Finset.mem_sdiff.mpr ⟨hew, he_nB⟩
      rw [he0, Finset.mem_singleton] at he_in
      exact ⟨y, hyQ2, by rw [he0, ← he_in, he_eq_eOf]⟩
    let yOf (w : Finset V) : Finset V := if hw : w ∈ Q3 then Classical.choose (hex_Q3 w hw) else ∅
    have hyOf_mem : ∀ w ∈ Q3, yOf w ∈ Q2 := by
      intro w hw; dsimp only [yOf]; simp only [hw, ↓reduceDIte]; exact (Classical.choose_spec (hex_Q3 w hw)).1
    have hw_red : ∀ w ∈ Q3, triEdges w \ B = {eOf (yOf w)} := by
      intro w hw; dsimp only [yOf]; simp only [hw, ↓reduceDIte]; exact (Classical.choose_spec (hex_Q3 w hw)).2
    have hQ3_interM : ∀ w ∈ Q3, ∀ t ∈ M,
        (t = tOf (yOf w) ∧ triEdges w ∩ triEdges t = {eOf (yOf w)}) ∨
        (t ≠ tOf (yOf w) ∧ Disjoint (triEdges w) (triEdges t)) := by
      intro w hw t htM
      rcases hQ3_prop w hw with ⟨_, _, hd1, _⟩
      have hyQ2 := hyOf_mem w hw
      have hred_w := hw_red w hw
      have he_w : eOf (yOf w) ∈ triEdges w :=
        (Finset.mem_sdiff.mp (by rw [hred_w]; exact Finset.mem_singleton_self _)).1
      have he_tOf : eOf (yOf w) ∈ triEdges (tOf (yOf w)) := (heOf_spec _ hyQ2).2
      have hsub_e : ∀ e ∈ triEdges w ∩ triEdges t, e = eOf (yOf w) := by
        intro e he; rcases Finset.mem_inter.mp he with ⟨hew, het⟩
        have he_nB : e ∉ B := by
          intro heB
          by_cases ht2 : IsT2 t
          · exact Finset.disjoint_left.mp hd1 hew (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_inter.mpr ⟨mem_packEdges.mpr ⟨t, Finset.mem_filter.mpr ⟨htM, ht2⟩, het⟩, heB⟩)))
          · exact Finset.disjoint_left.mp hd1 hew (Finset.mem_union_left _ (Finset.mem_union_right _
              (mem_packEdges.mpr ⟨t, Finset.mem_filter.mpr ⟨htM, ht2⟩, het⟩)))
        have h1 : e ∈ triEdges w \ B := Finset.mem_sdiff.mpr ⟨hew, he_nB⟩
        rw [hred_w, Finset.mem_singleton] at h1; exact h1
      by_cases ht_eq : t = tOf (yOf w)
      · left; refine ⟨ht_eq, ?_⟩
        ext e; simp only [Finset.mem_singleton]
        constructor
        · exact hsub_e e
        · rintro rfl; exact Finset.mem_inter.mpr ⟨he_w, ht_eq ▸ he_tOf⟩
      · right; refine ⟨ht_eq, ?_⟩
        rw [Finset.disjoint_left]; intro e hew het
        have he_eq := hsub_e e (Finset.mem_inter.mpr ⟨hew, het⟩)
        subst he_eq
        exact Finset.disjoint_left.mp (hM_pack.2 htM (htOf_mem _ hyQ2).1 ht_eq) het he_tOf
    have hQ3_interQ2 : ∀ w ∈ Q3, ∀ y ∈ Q2,
        (y = yOf w ∧ triEdges w ∩ triEdges y = {eOf (yOf w)}) ∨
        (y ≠ yOf w ∧ Disjoint (triEdges w) (triEdges y)) := by
      intro w hw y hy
      rcases hQ3_prop w hw with ⟨_, _, hd1, _⟩
      have hy0 := hyOf_mem w hw
      have hred_w := hw_red w hw
      have he_w : eOf (yOf w) ∈ triEdges w :=
        (Finset.mem_sdiff.mp (by rw [hred_w]; exact Finset.mem_singleton_self _)).1
      have he_y0 : eOf (yOf w) ∈ triEdges (yOf w) :=
        (Finset.mem_sdiff.mp (by rw [(heOf_spec _ hy0).1]; exact Finset.mem_singleton_self _)).1
      have hsub_e : ∀ e ∈ triEdges w ∩ triEdges y, e = eOf (yOf w) := by
        intro e he; rcases Finset.mem_inter.mp he with ⟨hew, hey⟩
        have he_nB : e ∉ B := fun heB =>
          Finset.disjoint_left.mp hd1 hew (Finset.mem_union_right _
            (Finset.mem_inter.mpr ⟨mem_packEdges.mpr ⟨y, hy, hey⟩, heB⟩))
        have h1 : e ∈ triEdges w \ B := Finset.mem_sdiff.mpr ⟨hew, he_nB⟩
        rw [hred_w, Finset.mem_singleton] at h1; exact h1
      by_cases hy_eq : y = yOf w
      · left; refine ⟨hy_eq, ?_⟩
        ext e; simp only [Finset.mem_singleton]
        constructor
        · exact hsub_e e
        · rintro rfl; exact Finset.mem_inter.mpr ⟨he_w, hy_eq ▸ he_y0⟩
      · right; refine ⟨hy_eq, ?_⟩
        rw [Finset.disjoint_left]; intro e hew hey
        have he_eq := hsub_e e (Finset.mem_inter.mpr ⟨hew, hey⟩)
        subst he_eq
        exact Finset.disjoint_left.mp (hQ2_pack.2 hy hy0 hy_eq) hey he_y0
    -- Apply `universal_two_layer_cover`!
    rcases universal_two_layer_cover F1 IsT2 (fun _ ht => ht.1) M hM_pack hM_F1 hM_lex
        Q2 hQ2_pack (fun y hy => (hQ2_prop y hy).1) (fun y hy => (hQ2_prop y hy).2.1)
        tOf eOf htOf_mem hQ2_inter
        Q3 hQ3_pack (fun w hw => (hQ3_prop w hw).1) (fun w hw => (hQ3_prop w hw).2.1)
        yOf hyOf_mem hQ3_interM hQ3_interQ2 with ⟨CM, hCM_G, hCM_c, hCM_cov⟩
    have hcov_all : triangleCoverNumber G ≤ (packEdges cfg.Q ∪ CM).card := by
      refine triangleCoverNumber_le_of_finset (packEdges cfg.Q ∪ CM) ?_ ?_
      · intro e he; rcases Finset.mem_union.mp he with he | he
        · exact hQ_sub_G e he
        · exact hCM_G e he
      · intro t ht
        by_cases hdQ : Disjoint (triEdges t) (packEdges cfg.Q)
        · rcases hCM_cov t ⟨ht, hdQ⟩ with ⟨e, heC, het⟩
          exact ⟨e, Finset.mem_union_right _ heC, het⟩
        · rcases Finset.not_disjoint_iff.mp hdQ with ⟨e, het, heQ⟩
          exact ⟨e, Finset.mem_union_left _ heQ, het⟩
    have hunion_c : (packEdges cfg.Q ∪ CM).card ≤ 3 * cfg.Q.card + CM.card := by
      calc (packEdges cfg.Q ∪ CM).card ≤ (packEdges cfg.Q).card + CM.card := Finset.card_union_le _ _
      _ = 3 * cfg.Q.card + CM.card := by rw [card_packEdges cfg.hQ_pack]
    omega
  -- Final exact LP linear combination (`351*hpack + 88*hB1 + 12*hBAk + 4*hBB1 + 5*hBB1k + 27*hBB2k + 81*hBC`):
  omega

end TuzaConfig

/-- Existence of a maximal `TuzaConfig G` on any finite nonempty vertex set `V`. -/
lemma exists_max_tuzaConfig [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) :
    ∃ cfg : TuzaConfig G, cfg.T.card = trianglePackingNumber G ∧
      ∀ z : Finset V, cfg.IsWOutCand z → ¬ Disjoint (triEdges z) (packEdges cfg.W) := by
  classical
  rcases exists_max_finPacking G with ⟨T, hT_pack, hT_card⟩
  have hT_max : ∀ T' : Finset (Finset V), IsFinPacking G T' → T'.card ≤ T.card :=
    fun T' hT' => hT_card ▸ card_le_trianglePackingNumber hT'
  -- Construct maximum `T₁`-packing `Q`
  let validQ : Finset (Finset (Finset V)) :=
    Finset.univ.filter (fun Q' => IsFinPacking G Q' ∧ ∀ y ∈ Q', (triEdges y ∩ packEdges T).card = 1)
  have hneQ : validQ.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨by simp, by simp⟩, by simp⟩⟩
  rcases Finset.exists_max_image validQ Finset.card hneQ with ⟨Q, hQ_mem, hQ_max0⟩
  rcases (Finset.mem_filter.mp hQ_mem).2 with ⟨hQ_pack, hQ_T1⟩
  have hQ_max : ∀ Q' : Finset (Finset V), IsFinPacking G Q' →
      (∀ y ∈ Q', (triEdges y ∩ packEdges T).card = 1) → Q'.card ≤ Q.card :=
    fun Q' h1 h2 => hQ_max0 Q' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩)
  -- Extract `tQ, eQ` for `Q`
  have hex_Q : ∀ y ∈ Q, ∃ t ∈ T, ∃ e : Sym2 V, triEdges y ∩ packEdges T = {e} ∧ e ∈ triEdges t := by
    intro y hy
    rcases Finset.card_eq_one.mp (hQ_T1 y hy) with ⟨e, he_eq⟩
    have he_B : e ∈ packEdges T := (Finset.mem_inter.mp (he_eq ▸ Finset.mem_singleton_self e)).2
    rcases mem_packEdges.mp he_B with ⟨t, htT, het⟩
    exact ⟨t, htT, e, he_eq, het⟩
  let tQ (y : Finset V) : Finset V := if hy : y ∈ Q then Classical.choose (hex_Q y hy) else ∅
  let eQ (y : Finset V) : Sym2 V :=
    if hy : y ∈ Q then Classical.choose (Classical.choose_spec (hex_Q y hy)).2
    else s(Classical.arbitrary V, Classical.arbitrary V)
  have htQ_mem : ∀ y ∈ Q, tQ y ∈ T := fun y hy => by
    dsimp only [tQ]; simp only [hy, ↓reduceDIte]; exact (Classical.choose_spec (hex_Q y hy)).1
  have heQ_mem : ∀ y ∈ Q, triEdges y ∩ packEdges T = {eQ y} ∧ eQ y ∈ triEdges (tQ y) := fun y hy => by
    dsimp only [tQ, eQ]; simp only [hy, ↓reduceDIte]
    exact Classical.choose_spec (Classical.choose_spec (hex_Q y hy)).2
  -- Construct maximal `W_out`-packing `W`
  let IsCand (z : Finset V) : Prop :=
    G.IsNClique 3 z ∧
    (triEdges z ∩ packEdges T).card = 1 ∧
    Disjoint (triEdges z) (packEdges Q ∩ packEdges T) ∧
    (triEdges z ∩ (packEdges Q \ packEdges T)).card = 1 ∧
    ∀ y ∈ Q, ∀ e ∈ triEdges z ∩ (packEdges Q \ packEdges T),
      e ∈ triEdges y → Disjoint (triEdges z) (triEdges (tQ y))
  let validW : Finset (Finset (Finset V)) :=
    Finset.univ.filter (fun W' => IsFinPacking G W' ∧ ∀ z ∈ W', IsCand z)
  have hneW : validW.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨by simp, by simp⟩, by simp⟩⟩
  rcases Finset.exists_max_image validW Finset.card hneW with ⟨W, hW_mem, hW_max0⟩
  rcases (Finset.mem_filter.mp hW_mem).2 with ⟨hW_pack, hW_cand⟩
  -- Extract `yW, rW, tW, eW` for `W`
  have hex_Wr : ∀ z ∈ W, ∃ y ∈ Q, ∃ r : Sym2 V,
      triEdges z ∩ (packEdges Q \ packEdges T) = {r} ∧ r ∈ triEdges y := by
    intro z hz
    rcases Finset.card_eq_one.mp (hW_cand z hz).2.2.2.1 with ⟨r, hr_eq⟩
    have hr_Q : r ∈ packEdges Q :=
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp (hr_eq ▸ Finset.mem_singleton_self r)).2).1
    rcases mem_packEdges.mp hr_Q with ⟨y, hyQ, hry⟩
    exact ⟨y, hyQ, r, hr_eq, hry⟩
  have hex_We : ∀ z ∈ W, ∃ t ∈ T, ∃ e : Sym2 V,
      triEdges z ∩ packEdges T = {e} ∧ e ∈ triEdges t := by
    intro z hz
    rcases Finset.card_eq_one.mp (hW_cand z hz).2.1 with ⟨e, he_eq⟩
    have he_B : e ∈ packEdges T := (Finset.mem_inter.mp (he_eq ▸ Finset.mem_singleton_self e)).2
    rcases mem_packEdges.mp he_B with ⟨t, htT, het⟩
    exact ⟨t, htT, e, he_eq, het⟩
  let yW (z : Finset V) : Finset V := if hz : z ∈ W then Classical.choose (hex_Wr z hz) else ∅
  let rW (z : Finset V) : Sym2 V :=
    if hz : z ∈ W then Classical.choose (Classical.choose_spec (hex_Wr z hz)).2
    else s(Classical.arbitrary V, Classical.arbitrary V)
  let tW (z : Finset V) : Finset V := if hz : z ∈ W then Classical.choose (hex_We z hz) else ∅
  let eW (z : Finset V) : Sym2 V :=
    if hz : z ∈ W then Classical.choose (Classical.choose_spec (hex_We z hz)).2
    else s(Classical.arbitrary V, Classical.arbitrary V)
  have hyW_mem : ∀ z ∈ W, yW z ∈ Q := fun z hz => by
    dsimp only [yW]; simp only [hz, ↓reduceDIte]; exact (Classical.choose_spec (hex_Wr z hz)).1
  have hrW_mem : ∀ z ∈ W, triEdges z ∩ (packEdges Q \ packEdges T) = {rW z} ∧ rW z ∈ triEdges (yW z) :=
    fun z hz => by
      dsimp only [yW, rW]; simp only [hz, ↓reduceDIte]
      exact Classical.choose_spec (Classical.choose_spec (hex_Wr z hz)).2
  have htW_mem : ∀ z ∈ W, tW z ∈ T := fun z hz => by
    dsimp only [tW]; simp only [hz, ↓reduceDIte]; exact (Classical.choose_spec (hex_We z hz)).1
  have heW_mem : ∀ z ∈ W, triEdges z ∩ packEdges T = {eW z} ∧ eW z ∈ triEdges (tW z) := fun z hz => by
    dsimp only [tW, eW]; simp only [hz, ↓reduceDIte]
    exact Classical.choose_spec (Classical.choose_spec (hex_We z hz)).2
  have htW_ne_yW : ∀ z ∈ W, tW z ≠ tQ (yW z) := by
    intro z hz heq
    have hdisj := (hW_cand z hz).2.2.2.2 (yW z) (hyW_mem z hz) (rW z)
      (by rw [(hrW_mem z hz).1]; exact Finset.mem_singleton_self _) (hrW_mem z hz).2
    have he_z : eW z ∈ triEdges z :=
      (Finset.mem_inter.mp (by rw [(heW_mem z hz).1]; exact Finset.mem_singleton_self _)).1
    exact Finset.disjoint_left.mp hdisj he_z (heq ▸ (heW_mem z hz).2)
  let cfg : TuzaConfig G :=
    { T := T, hT_pack := hT_pack, hT_max := hT_max,
      Q := Q, hQ_pack := hQ_pack, hQ_T1 := hQ_T1, hQ_max := hQ_max,
      tQ := tQ, eQ := eQ, htQ_mem := htQ_mem, heQ_mem := heQ_mem,
      W := W, hW_pack := hW_pack, hW_T1 := fun z hz => (hW_cand z hz).2.1,
      hW_disj_blueQ := fun z hz => (hW_cand z hz).2.2.1,
      hW_redQ_card := fun z hz => (hW_cand z hz).2.2.2.1,
      yW := yW, rW := rW, tW := tW, eW := eW,
      hyW_mem := hyW_mem, hrW_mem := hrW_mem, htW_mem := htW_mem,
      heW_mem := heW_mem, htW_ne_yW := htW_ne_yW }
  refine ⟨cfg, hT_card, ?_⟩
  intro z hz_cand hdW
  change Disjoint (triEdges z) (packEdges W) at hdW
  have hW' := isFinPacking_insert hW_pack hz_cand.1 hdW
  have hz_nmem := not_mem_of_disjoint_packEdges hz_cand.1 hdW
  have hmem : insert z W ∈ validW := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hW', fun s hs => ?_⟩
    rcases Finset.mem_insert.mp hs with h | hs
    · rw [h]; exact hz_cand
    · exact hW_cand s hs
  have hle := hW_max0 (insert z W) hmem
  rw [Finset.card_insert_of_notMem hz_nmem] at hle
  omega

end Helpers

/-- Haxell's (1999) bound for Tuza's Conjecture:
for every finite simple graph $G$, $\tau(G) \le \frac{66}{23}\nu(G)$.
Proved via the stronger integer inequality $265\,\tau(G) \le 759\,\nu(G)$. -/
theorem tuza_conjecture.variants.haxell {V : Type} [Fintype V] (G : SimpleGraph V) :
    (triangleCoverNumber G : ℝ) ≤ 66 / 23 * trianglePackingNumber G := by
  classical
  have h23 : 23 * triangleCoverNumber G ≤ 66 * trianglePackingNumber G := by
    by_cases hV : Nonempty V
    · rcases exists_max_tuzaConfig G with ⟨cfg, hT_card, hW_max⟩
      have h265 := cfg.main_265_759 hW_max
      rw [hT_card] at h265
      omega
    · have h0 : triangleCoverNumber G ≤ 0 := by
        refine triangleCoverNumber_le_of_finset ∅ (by simp) (fun t ht => ?_)
        exfalso
        rcases isNClique_three_iff.mp ht with ⟨a, _, _, _, _, _, _, _, _, _⟩
        exact hV ⟨a⟩
      omega
  have hR : (23 : ℝ) * (triangleCoverNumber G : ℝ) ≤ 66 * (trianglePackingNumber G : ℝ) := by
    exact_mod_cast h23
  linarith

end TuzaConjecture
