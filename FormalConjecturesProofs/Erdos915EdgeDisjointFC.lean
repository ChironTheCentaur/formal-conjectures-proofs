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

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Erdős Problem 915 (Edge-Disjoint Variant — Mader 1973)

Formal proof of `Erdos915.erdos_915.variants.edge_disjoint`:
any finite simple graph with $1 + n(m - 1)$ vertices and $1 + n\binom{m}{2}$ edges
($m \ge 2$, $n \ge 1$) contains two distinct vertices connected by $m$ pairwise
edge-disjoint simple paths.

The proof consists of two self-contained components:
1. The finite edge-version of Menger's theorem via Ford–Fulkerson augmenting paths
   on unit-capacity undirected graphs.
2. Mader's (1973) local edge-connectivity excess inequality:
   if $|V| \ge m \ge 1$ and every pair of distinct vertices is separated by an edge-cut
   of size $< m$, then $\sum_{v \in V} (\deg(v) - (m - 1))^+ \le |V| - m$,
   proved via Gomory–Hu submodular minimum cuts and vertex-splitting.
-/

@[expose] public section

open SimpleGraph

namespace Erdos915

section MengerAndMader

/-! ### Part 1: Directed edge lists of walks and path extraction -/

/-- The list of directed edges traversed by a walk. -/
def walkDirEdges {V : Type*} {G : SimpleGraph V} : ∀ {u v : V}, G.Walk u v → List (V × V)
  | _, _, .nil => []
  | u, _, .cons (v := w) _ p => (u, w) :: walkDirEdges p

lemma mem_walkDirEdges_adj {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) {a b : V} (h : (a, b) ∈ walkDirEdges p) : G.Adj a b := by
  induction p with
  | nil => simp [walkDirEdges] at h
  | cons hadj p ih =>
    simp only [walkDirEdges, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · exact hadj
    · exact ih h

lemma mem_walkDirEdges_support {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) {a b : V} (h : (a, b) ∈ walkDirEdges p) :
    a ∈ p.support ∧ b ∈ p.support := by
  induction p with
  | nil => simp [walkDirEdges] at h
  | cons hadj p ih =>
    simp only [walkDirEdges, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · exact ⟨by simp, by simp [Walk.start_mem_support]⟩
    · obtain ⟨ha, hb⟩ := ih h
      exact ⟨by simp [ha], by simp [hb]⟩

lemma walkDirEdges_edges {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) : p.edges = (walkDirEdges p).map (fun e => s(e.1, e.2)) := by
  induction p with
  | nil => rfl
  | cons hadj p ih =>
    simp [walkDirEdges, ih]

lemma mem_edges_iff_mem_walkDirEdges {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (e : Sym2 V) :
    e ∈ p.edges ↔ ∃ a b, (a, b) ∈ walkDirEdges p ∧ s(a, b) = e := by
  rw [walkDirEdges_edges, List.mem_map]
  constructor
  · rintro ⟨⟨a, b⟩, hab, rfl⟩; exact ⟨a, b, hab, rfl⟩
  · rintro ⟨a, b, hab, rfl⟩; exact ⟨(a, b), hab, rfl⟩

lemma isPath_walkDirEdges_antisymm {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : p.IsPath) {a b : V} (h : (a, b) ∈ walkDirEdges p) :
    (b, a) ∉ walkDirEdges p := by
  induction p with
  | nil => simp [walkDirEdges] at h
  | @cons x y z hadj p ih =>
    have hp_nodup := hp.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at hp_nodup
    obtain ⟨hx_not_mem, hp'_nodup⟩ := hp_nodup
    have hp' : p.IsPath := (Walk.isPath_def p).mpr hp'_nodup
    simp only [walkDirEdges, List.mem_cons, Prod.mk.injEq] at h ⊢
    rintro (⟨hbx, hay⟩ | hba)
    · rcases h with ⟨hax, hby⟩ | hab
      · subst hax hby
        exact G.loopless.irrefl a (hbx ▸ hadj)
      · subst hbx
        exact hx_not_mem (mem_walkDirEdges_support p hab).2
    · rcases h with ⟨rfl, rfl⟩ | hab
      · exact hx_not_mem (mem_walkDirEdges_support p hba).2
      · exact ih hp' hab hba

lemma isPath_walkDirEdges_balance {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {u v : V} (p : G.Walk u v) (hp : p.IsPath) (x : V) :
    ((Finset.univ.filter fun y => (x, y) ∈ walkDirEdges p).card : ℤ) -
      ((Finset.univ.filter fun y => (y, x) ∈ walkDirEdges p).card : ℤ) =
    (if x = u then 1 else 0) - (if x = v then 1 else 0) := by
  induction p with
  | nil =>
    simp [walkDirEdges]
  | @cons a b c hadj p ih =>
    have hp_nodup := hp.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at hp_nodup
    obtain ⟨ha_not_mem, hp'_nodup⟩ := hp_nodup
    have hp' : p.IsPath := (Walk.isPath_def p).mpr hp'_nodup
    have hih := ih hp'
    have hnot_out : ∀ y, (a, y) ∉ walkDirEdges p := fun y h =>
      ha_not_mem (mem_walkDirEdges_support p h).1
    have hnot_in : ∀ y, (y, a) ∉ walkDirEdges p := fun y h =>
      ha_not_mem (mem_walkDirEdges_support p h).2
    have hba_ne : a ≠ b := G.ne_of_adj hadj
    have hac_ne : a ≠ c := fun h => ha_not_mem (h ▸ Walk.end_mem_support p)
    have hout : (Finset.univ.filter fun y => (x, y) ∈ walkDirEdges (.cons hadj p)).card =
        (Finset.univ.filter fun y => (x, y) ∈ walkDirEdges p).card + (if x = a then 1 else 0) := by
      by_cases hxa : x = a
      · subst hxa
        simp only [walkDirEdges, List.mem_cons, Prod.mk.injEq, true_and, ite_true]
        have h1 : (Finset.univ.filter fun y => y = b ∨ (x, y) ∈ walkDirEdges p) = {b} := by
          ext y; simp [hnot_out y]
        have h2 : (Finset.univ.filter fun y => (x, y) ∈ walkDirEdges p) = ∅ := by
          ext y; simp [hnot_out y]
        rw [h1, h2]; simp
      · simp only [walkDirEdges, List.mem_cons, Prod.mk.injEq, hxa, false_and, false_or, ite_false,
          add_zero]
    have hin : (Finset.univ.filter fun y => (y, x) ∈ walkDirEdges (.cons hadj p)).card =
        (Finset.univ.filter fun y => (y, x) ∈ walkDirEdges p).card + (if x = b then 1 else 0) := by
      by_cases hxb : x = b
      · subst hxb
        simp only [walkDirEdges, List.mem_cons, Prod.mk.injEq, and_true, ite_true]
        have h1 : (Finset.univ.filter fun y => y = a ∨ (y, x) ∈ walkDirEdges p) =
            insert a (Finset.univ.filter fun y => (y, x) ∈ walkDirEdges p) := by
          ext y; simp
        rw [h1, Finset.card_insert_of_notMem]
        simp [hnot_out x]
      · simp only [walkDirEdges, List.mem_cons, Prod.mk.injEq, hxb, and_false, false_or, ite_false,
          add_zero]
    rw [hout, hin]
    push_cast
    by_cases hxa : x = a <;> by_cases hxb : x = b <;> by_cases hxc : x = c
    all_goals
      simp only [hxa, hxb, hxc, ite_true, ite_false] at hih ⊢
      omega

/-- Extract a suffix walk starting at a vertex `a` appearing in `p.support`,
preserving `IsPath` and `walkDirEdges` membership. -/
lemma walk_dropFrom {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : p.IsPath) {a : V} (ha : a ∈ p.support) :
    ∃ q : G.Walk a v, q.IsPath ∧ ∀ e ∈ walkDirEdges q, e ∈ walkDirEdges p := by
  induction p with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at ha
    subst ha
    exact ⟨.nil, Walk.IsPath.nil, fun _ h => h⟩
  | @cons x y z hadj p ih =>
    have hp_nodup := hp.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at hp_nodup
    obtain ⟨_, hp'_nodup⟩ := hp_nodup
    have hp' : p.IsPath := (Walk.isPath_def p).mpr hp'_nodup
    rw [Walk.support_cons, List.mem_cons] at ha
    rcases ha with rfl | ha'
    · exact ⟨.cons hadj p, hp, fun _ h => h⟩
    · obtain ⟨q, hq, hsub⟩ := ih hp' ha'
      exact ⟨q, hq, fun e he => List.mem_cons_of_mem _ (hsub e he)⟩

/-- Any walk using only directed edges from `R` can be shortened to a simple path using only `R`. -/
lemma dirWalk_to_isPath {V : Type*} {G : SimpleGraph V} {R : V → V → Prop}
    {u v : V} (w : G.Walk u v) (hw : ∀ e ∈ walkDirEdges w, R e.1 e.2) :
    ∃ p : G.Walk u v, p.IsPath ∧ ∀ e ∈ walkDirEdges p, R e.1 e.2 := by
  induction w with
  | nil => exact ⟨.nil, Walk.IsPath.nil, by simp [walkDirEdges]⟩
  | @cons a b c hadj w ih =>
    have hab : R a b := hw (a, b) (by simp [walkDirEdges])
    have hw' : ∀ e ∈ walkDirEdges w, R e.1 e.2 := fun e he =>
      hw e (List.mem_cons_of_mem _ he)
    obtain ⟨p, hp, hpR⟩ := ih hw'
    classical
    by_cases ha : a ∈ p.support
    · obtain ⟨q, hq, hsub⟩ := walk_dropFrom p hp ha
      exact ⟨q, hq, fun e he => hpR e (hsub e he)⟩
    · refine ⟨.cons hadj p, ?_, ?_⟩
      · rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
        exact ⟨ha, hp.support_nodup⟩
      · intro e he
        simp only [walkDirEdges, List.mem_cons] at he
        rcases he with rfl | he'
        · exact hab
        · exact hpR e he'

/-- Reachability via a directed relation `R` that implies `G.Adj` yields a `G.Walk` using `R`. -/
lemma reflTransGen_to_dirWalk {V : Type*} {G : SimpleGraph V} {R : V → V → Prop}
    (hRG : ∀ a b, R a b → G.Adj a b) {u v : V} (h : Relation.ReflTransGen R u v) :
    ∃ w : G.Walk u v, ∀ e ∈ walkDirEdges w, R e.1 e.2 := by
  induction h with
  | refl => exact ⟨.nil, by simp [walkDirEdges]⟩
  | @tail b c _ hbc ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨w.append (.cons (hRG b c hbc) .nil), ?_⟩
    have hdir : ∀ {x y z : V} (p : G.Walk x y) (q : G.Walk y z),
        walkDirEdges (p.append q) = walkDirEdges p ++ walkDirEdges q := by
      intro x y z p q
      induction p with
      | nil => rfl
      | cons _ _ ihp => simp [walkDirEdges, ihp]
    rw [hdir]
    intro e he
    rw [List.mem_append] at he
    rcases he with he | he
    · exact hw e he
    · simp only [walkDirEdges, List.mem_singleton] at he
      subst he
      exact hbc

/-! ### Part 2: Cuts, Flows, and Finite Edge-Menger's Theorem -/

/-- Number of edges of `G` with one endpoint in `S` and the other outside `S`. -/
def cutSize {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℕ :=
  (Finset.univ.filter fun p : V × V => G.Adj p.1 p.2 ∧ p.1 ∈ S ∧ p.2 ∉ S).card

lemma cutSize_compl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    cutSize G Sᶜ = cutSize G S := by
  unfold cutSize
  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro ⟨a, b⟩ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, not_not] at h ⊢
    exact ⟨(G.adj_comm a b).mp h.1, h.2.2, h.2.1⟩
  · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.2 h.1
  · intro ⟨a, b⟩ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
    refine ⟨(b, a), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, not_not]
    exact ⟨(G.adj_comm a b).mp h.1, h.2.2, h.2.1⟩

lemma cutSize_singleton {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    cutSize G {v} = G.degree v := by
  unfold cutSize
  rw [← G.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
  · intro ⟨a, b⟩ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at h
    rw [h.2.1] at h
    exact (G.mem_neighborFinset v b).mpr h.1
  · intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at h₁ h₂
    exact Prod.ext (h₁.2.1.trans h₂.2.1.symm) hb
  · intro b hb
    rw [G.mem_neighborFinset] at hb
    refine ⟨(v, b), ?_, rfl⟩
    simp [hb, (G.ne_of_adj hb).symm]

/-- Submodularity of the edge-cut function `cutSize`. -/
lemma cutSize_submodular {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A X : Finset V) :
    cutSize G (A ∩ X) + cutSize G (A ∪ X) ≤ cutSize G A + cutSize G X := by
  unfold cutSize
  have hcard : ∀ P : V × V → Prop, [DecidablePred P] →
      (Finset.univ.filter P).card = ∑ p : V × V, if P p then 1 else 0 := fun P _ => by
    simp [Finset.sum_boole]
  rw [hcard, hcard, hcard, hcard, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ⟨a, b⟩ _ => ?_
  by_cases hadj : G.Adj a b <;>
    by_cases haA : a ∈ A <;> by_cases haX : a ∈ X <;>
    by_cases hbA : b ∈ A <;> by_cases hbX : b ∈ X <;>
    simp [hadj, haA, haX, hbA, hbX]

/-- Out-degree of a directed relation `f`. -/
def dirOut {V : Type*} [Fintype V] (f : V → V → Prop) [DecidableRel f] (x : V) : ℕ :=
  (Finset.univ.filter fun y => f x y).card

/-- In-degree of a directed relation `f`. -/
def dirIn {V : Type*} [Fintype V] (f : V → V → Prop) [DecidableRel f] (x : V) : ℕ :=
  (Finset.univ.filter fun y => f y x).card

/-- Net-flow cut identity: summing `dirOut - dirIn` over `S` equals edges leaving `S` minus
edges entering `S`. -/
lemma sum_dirOut_sub_dirIn {V : Type*} [Fintype V] [DecidableEq V]
    (f : V → V → Prop) [DecidableRel f] (S : Finset V) :
    ∑ x ∈ S, ((dirOut f x : ℤ) - (dirIn f x : ℤ)) =
      ((Finset.univ.filter fun p : V × V => f p.1 p.2 ∧ p.1 ∈ S ∧ p.2 ∉ S).card : ℤ) -
      ((Finset.univ.filter fun p : V × V => f p.1 p.2 ∧ p.1 ∉ S ∧ p.2 ∈ S).card : ℤ) := by
  have hout : ∑ x ∈ S, dirOut f x =
      (Finset.univ.filter fun p : V × V => f p.1 p.2 ∧ p.1 ∈ S ∧ p.2 ∈ S).card +
      (Finset.univ.filter fun p : V × V => f p.1 p.2 ∧ p.1 ∈ S ∧ p.2 ∉ S).card := by
    have h1 : ∑ x ∈ S, dirOut f x =
        (Finset.univ.filter fun p : V × V => f p.1 p.2 ∧ p.1 ∈ S).card := by
      have himg : ∑ x ∈ S, dirOut f x =
          ∑ x ∈ S, ((Finset.univ.filter fun y => f x y).image fun y => (x, y)).card := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]; rfl
      rw [himg, ← Finset.card_biUnion]
      · congr 1; ext ⟨a, b⟩
        simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and, Prod.mk.injEq]
        constructor
        · rintro ⟨x, hxS, y, hxy, rfl, rfl⟩; exact ⟨hxy, hxS⟩
        · rintro ⟨hab, haS⟩; exact ⟨a, haS, b, hab, rfl, rfl⟩
      · intro x _ y _ hxy
        simp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro ⟨a, b⟩ hx hy
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
        rcases hx with ⟨_, _, hx⟩
        rcases hy with ⟨_, _, hy⟩
        exact hxy ((Prod.mk.inj hx).1.trans (Prod.mk.inj hy).1.symm)
    rw [h1, ← Finset.card_union_of_disjoint]
    · congr 1; ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union]; tauto
    · rw [Finset.disjoint_left]; intro ⟨a, b⟩ h₁ h₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      exact h₂.2.2 h₁.2.2
  have hin : ∑ x ∈ S, dirIn f x =
      (Finset.univ.filter fun p : V × V => f p.1 p.2 ∧ p.1 ∈ S ∧ p.2 ∈ S).card +
      (Finset.univ.filter fun p : V × V => f p.1 p.2 ∧ p.1 ∉ S ∧ p.2 ∈ S).card := by
    have h1 : ∑ x ∈ S, dirIn f x =
        (Finset.univ.filter fun p : V × V => f p.1 p.2 ∧ p.2 ∈ S).card := by
      have himg : ∑ x ∈ S, dirIn f x =
          ∑ x ∈ S, ((Finset.univ.filter fun y => f y x).image fun y => (y, x)).card := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]; rfl
      rw [himg, ← Finset.card_biUnion]
      · congr 1; ext ⟨a, b⟩
        simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and, Prod.mk.injEq]
        constructor
        · rintro ⟨x, hxS, y, hyx, rfl, rfl⟩; exact ⟨hyx, hxS⟩
        · rintro ⟨hab, hbS⟩; exact ⟨b, hbS, a, hab, rfl, rfl⟩
      · intro x _ y _ hxy
        simp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro ⟨a, b⟩ hx hy
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
        rcases hx with ⟨_, _, hx⟩
        rcases hy with ⟨_, _, hy⟩
        exact hxy ((Prod.mk.inj hx).2.trans (Prod.mk.inj hy).2.symm)
    rw [h1, ← Finset.card_union_of_disjoint]
    · congr 1; ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union]; tauto
    · rw [Finset.disjoint_left]; intro ⟨a, b⟩ h₁ h₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      exact h₂.2.1 h₁.2.1
  rw [Finset.sum_sub_distrib]
  have houtZ : (∑ x ∈ S, (dirOut f x : ℤ)) = (∑ x ∈ S, dirOut f x : ℕ) := by push_cast; rfl
  have hinZ : (∑ x ∈ S, (dirIn f x : ℤ)) = (∑ x ∈ S, dirIn f x : ℕ) := by push_cast; rfl
  rw [houtZ, hinZ, hout, hin]
  push_cast
  ring

/-- A unit-capacity `u`-`v` flow on `G` represented as an antisymmetric orientation of a subset
of edges of `G`. -/
structure UnitFlow {V : Type*} [Fintype V] (G : SimpleGraph V) (u v : V) where
  rel : V → V → Prop
  dec : DecidableRel rel
  sub : ∀ a b, rel a b → G.Adj a b
  antisymm : ∀ a b, rel a b → ¬ rel b a
  bal : ∀ x, x ≠ u → x ≠ v →
    (@dirOut V _ rel dec x : ℤ) - (@dirIn V _ rel dec x : ℤ) = 0

attribute [instance] UnitFlow.dec

/-- The net flow value out of `u`. -/
def UnitFlow.val {V : Type*} [Fintype V] {G : SimpleGraph V} {u v : V}
    (F : UnitFlow G u v) : ℤ :=
  (dirOut F.rel u : ℤ) - (dirIn F.rel u : ℤ)

/-- Ford–Fulkerson existence of a unit flow of value at least `m` whenever every `u`-`v` cut
has size at least `m`. -/
lemma exists_unitFlow_of_cut_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : u ≠ v) (m : ℕ)
    (hcut : ∀ S : Finset V, u ∈ S → v ∉ S → m ≤ cutSize G S) :
    ∃ F : UnitFlow G u v, (m : ℤ) ≤ F.val := by
  classical
  suffices h : ∀ k : ℕ, k ≤ m → ∃ F : UnitFlow G u v, (k : ℤ) ≤ F.val from h m le_rfl
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨⟨fun _ _ => False, inferInstance, fun _ _ h => False.elim h,
      fun _ _ h => False.elim h, fun x _ _ => by simp [dirOut, dirIn]⟩, ?_⟩
    simp [UnitFlow.val, dirOut, dirIn]
  | succ k ih =>
    intro hkm
    obtain ⟨F, hFval⟩ := ih (Nat.le_of_succ_le hkm)
    by_cases halready : ((k + 1 : ℕ) : ℤ) ≤ F.val
    · exact ⟨F, halready⟩
    let R : V → V → Prop := fun a b => G.Adj a b ∧ ¬ F.rel a b
    by_cases hreach : Relation.ReflTransGen R u v
    · obtain ⟨w, hw⟩ := reflTransGen_to_dirWalk (G := G) (fun _ _ h => h.1) hreach
      obtain ⟨p, hp, hpR⟩ := dirWalk_to_isPath w hw
      let E := walkDirEdges p
      let f' : V → V → Prop := fun a b =>
        (F.rel a b ∧ (b, a) ∉ E) ∨ ((a, b) ∈ E ∧ ¬ F.rel b a)
      have hE_sub : ∀ a b, (a, b) ∈ E → G.Adj a b ∧ ¬ F.rel a b := fun a b hab => hpR (a, b) hab
      have hE_anti : ∀ a b, (a, b) ∈ E → (b, a) ∉ E := fun a b hab =>
        isPath_walkDirEdges_antisymm p hp hab
      have hf'_sub : ∀ a b, f' a b → G.Adj a b := by
        rintro a b (⟨h1, _⟩ | ⟨h1, _⟩)
        · exact F.sub a b h1
        · exact (hE_sub a b h1).1
      have hf'_anti : ∀ a b, f' a b → ¬ f' b a := by
        intro a b hab hba
        rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hba with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · exact F.antisymm a b h1 h3
        · exact h2 h3
        · exact h2 h3
        · exact hE_anti a b h1 h3
      have hf'_bal : ∀ x,
          ((@dirOut V _ f' (Classical.decRel f') x : ℤ) -
            (@dirIn V _ f' (Classical.decRel f') x : ℤ)) =
          ((dirOut F.rel x : ℤ) - (dirIn F.rel x : ℤ)) +
          ((if x = u then 1 else 0) - (if x = v then 1 else 0)) := by
        intro x
        rw [← isPath_walkDirEdges_balance p hp x]
        have hsum : ∀ (P : V → Prop) [DecidablePred P],
            ((Finset.univ.filter P).card : ℤ) = ∑ y : V, if P y then (1 : ℤ) else 0 := by
          intro P _; simp [Finset.sum_boole]
        unfold dirOut dirIn
        rw [hsum, hsum, hsum, hsum, hsum, hsum,
          ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        have h1 : ¬ (F.rel x y ∧ F.rel y x) := fun h => F.antisymm x y h.1 h.2
        have h2 : ¬ ((x, y) ∈ E ∧ (y, x) ∈ E) := fun h => hE_anti x y h.1 h.2
        have h3 : (x, y) ∈ E → ¬ F.rel x y := fun h => (hE_sub x y h).2
        have h4 : (y, x) ∈ E → ¬ F.rel y x := fun h => (hE_sub y x h).2
        have hE_eq : ∀ a b, (a, b) ∈ walkDirEdges p ↔ (a, b) ∈ E := fun _ _ => Iff.rfl
        simp only [hE_eq, f']
        by_cases hFxy : F.rel x y
        · have hFyx : ¬ F.rel y x := fun h => h1 ⟨hFxy, h⟩
          have hExy : (x, y) ∉ E := fun h => h3 h hFxy
          by_cases hEyx : (y, x) ∈ E
          · simp [hFxy, hFyx, hExy, hEyx]
          · simp [hFxy, hFyx, hExy, hEyx]
        · by_cases hFyx : F.rel y x
          · have hEyx : (y, x) ∉ E := fun h => h4 h hFyx
            by_cases hExy : (x, y) ∈ E
            · simp [hFxy, hFyx, hExy, hEyx]
            · simp [hFxy, hFyx, hExy, hEyx]
          · by_cases hExy : (x, y) ∈ E
            · have hEyx : (y, x) ∉ E := fun h => h2 ⟨hExy, h⟩
              simp [hFxy, hFyx, hExy, hEyx]
            · by_cases hEyx : (y, x) ∈ E <;> simp [hFxy, hFyx, hExy, hEyx]
      refine ⟨⟨f', Classical.decRel f', hf'_sub, hf'_anti, ?_⟩, ?_⟩
      · intro x hxu hxv
        rw [hf'_bal x, F.bal x hxu hxv]
        simp [hxu, hxv]
      · dsimp [UnitFlow.val]
        rw [hf'_bal u]
        simp only [ite_true, huv, ite_false, sub_zero]
        have : F.val = (dirOut F.rel u : ℤ) - (dirIn F.rel u : ℤ) := rfl
        omega
    · let S : Finset V := Finset.univ.filter fun x => Relation.ReflTransGen R u x
      have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ u, Relation.ReflTransGen.refl⟩
      have hvS : v ∉ S := by simp [S, hreach]
      have hsumS : ∑ x ∈ S, ((dirOut F.rel x : ℤ) - (dirIn F.rel x : ℤ)) = F.val := by
        rw [← Finset.add_sum_erase _ _ huS]
        have hzero : ∑ x ∈ S.erase u, ((dirOut F.rel x : ℤ) - (dirIn F.rel x : ℤ)) = 0 := by
          refine Finset.sum_eq_zero fun x hx => ?_
          rw [Finset.mem_erase] at hx
          exact F.bal x hx.1 (fun hxv => hvS (hxv ▸ hx.2))
        rw [hzero, add_zero]
        rfl
      have hcut_eq :
          (Finset.univ.filter fun p : V × V => F.rel p.1 p.2 ∧ p.1 ∈ S ∧ p.2 ∉ S) =
          (Finset.univ.filter fun p : V × V => G.Adj p.1 p.2 ∧ p.1 ∈ S ∧ p.2 ∉ S) := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hF, haS, hbS⟩; exact ⟨F.sub a b hF, haS, hbS⟩
        · rintro ⟨hadj, haS, hbS⟩
          refine ⟨?_, haS, hbS⟩
          by_contra hnotF
          have hRa : Relation.ReflTransGen R u a := (Finset.mem_filter.mp haS).2
          have hRb : Relation.ReflTransGen R u b := hRa.tail ⟨hadj, hnotF⟩
          exact hbS (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hRb⟩)
      have hin_empty :
          (Finset.univ.filter fun p : V × V => F.rel p.1 p.2 ∧ p.1 ∉ S ∧ p.2 ∈ S) = ∅ := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨hF, haS, hbS⟩
        have hRb : Relation.ReflTransGen R u b := (Finset.mem_filter.mp hbS).2
        have hba : R b a := ⟨(G.adj_comm a b).mp (F.sub a b hF), fun hba => F.antisymm a b hF hba⟩
        exact haS (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hRb.tail hba⟩)
      have hval_eq : F.val = (cutSize G S : ℤ) := by
        rw [← hsumS, sum_dirOut_sub_dirIn, hcut_eq, hin_empty]
        simp [cutSize]
      have hge := hcut S huS hvS
      exact False.elim (halready (by omega))

/-- Decompose a unit flow of value at least `k` into `k` pairwise edge-disjoint simple paths. -/
lemma decompose_unitFlow {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {u v : V} (huv : u ≠ v) :
    ∀ (k : ℕ) (F : UnitFlow G u v), (k : ℤ) ≤ F.val →
      ∃ P : Finset (G.Walk u v), P.card = k ∧ (∀ p ∈ P, p.IsPath) ∧
        (∀ p ∈ P, ∀ e ∈ walkDirEdges p, F.rel e.1 e.2) ∧
        (P : Set (G.Walk u v)).Pairwise fun p q => List.Disjoint p.edges q.edges := by
  classical
  intro k
  induction k with
  | zero =>
    intro _ _
    exact ⟨∅, rfl, by simp, by simp, by simp⟩
  | succ k ih =>
    intro F hFval
    have hreach : Relation.ReflTransGen F.rel u v := by
      by_contra hnot
      let T : Finset V := Finset.univ.filter fun x => Relation.ReflTransGen F.rel u x
      have huT : u ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ u, Relation.ReflTransGen.refl⟩
      have hvT : v ∉ T := by simp [T, hnot]
      have hsumT : ∑ x ∈ T, ((dirOut F.rel x : ℤ) - (dirIn F.rel x : ℤ)) = F.val := by
        rw [← Finset.add_sum_erase _ _ huT]
        have hzero : ∑ x ∈ T.erase u, ((dirOut F.rel x : ℤ) - (dirIn F.rel x : ℤ)) = 0 := by
          refine Finset.sum_eq_zero fun x hx => ?_
          rw [Finset.mem_erase] at hx
          exact F.bal x hx.1 (fun hxv => hvT (hxv ▸ hx.2))
        rw [hzero, add_zero]; rfl
      have hout_empty :
          (Finset.univ.filter fun p : V × V => F.rel p.1 p.2 ∧ p.1 ∈ T ∧ p.2 ∉ T) = ∅ := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨hF, haT, hbT⟩
        have hRa : Relation.ReflTransGen F.rel u a := (Finset.mem_filter.mp haT).2
        exact hbT (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hRa.tail hF⟩)
      rw [← hsumT, sum_dirOut_sub_dirIn, hout_empty] at hFval
      simp only [Finset.card_empty, Nat.cast_zero, zero_sub] at hFval
      omega
    obtain ⟨w, hw⟩ := reflTransGen_to_dirWalk (G := G) F.sub hreach
    obtain ⟨p, hp, hpF⟩ := dirWalk_to_isPath w hw
    let E := walkDirEdges p
    let f' : V → V → Prop := fun a b => F.rel a b ∧ (a, b) ∉ E
    have hf'_bal : ∀ x,
        ((@dirOut V _ f' (Classical.decRel f') x : ℤ) -
          (@dirIn V _ f' (Classical.decRel f') x : ℤ)) =
        ((dirOut F.rel x : ℤ) - (dirIn F.rel x : ℤ)) -
        ((if x = u then 1 else 0) - (if x = v then 1 else 0)) := by
      intro x
      rw [← isPath_walkDirEdges_balance p hp x]
      have hsum : ∀ (P : V → Prop) [DecidablePred P],
          ((Finset.univ.filter P).card : ℤ) = ∑ y : V, if P y then (1 : ℤ) else 0 := by
        intro P _; simp [Finset.sum_boole]
      unfold dirOut dirIn
      rw [hsum, hsum, hsum, hsum, hsum, hsum,
        ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      have h1 : (x, y) ∈ E → F.rel x y := fun h => hpF (x, y) h
      have h2 : (y, x) ∈ E → F.rel y x := fun h => hpF (y, x) h
      by_cases hFxy : F.rel x y <;> by_cases hFyx : F.rel y x <;>
        by_cases hExy : (x, y) ∈ E <;> by_cases hEyx : (y, x) ∈ E <;>
        simp_all [f', E]
    let F' : UnitFlow G u v :=
      ⟨f', Classical.decRel f', fun a b h => F.sub a b h.1,
        fun a b h1 h2 => F.antisymm a b h1.1 h2.1, fun x hxu hxv => by
          rw [hf'_bal x, F.bal x hxu hxv]; simp [hxu, hxv]⟩
    have hF'val : (k : ℤ) ≤ F'.val := by
      dsimp [UnitFlow.val, F']
      rw [hf'_bal u]
      simp only [ite_true, huv, ite_false, sub_zero]
      have : F.val = (dirOut F.rel u : ℤ) - (dirIn F.rel u : ℤ) := rfl
      omega
    obtain ⟨P', hP'card, hP'path, hP'rel, hP'disj⟩ := ih F' hF'val
    have hp_disj : ∀ q ∈ P', List.Disjoint p.edges q.edges := by
      intro q hq e hep heq
      rw [mem_edges_iff_mem_walkDirEdges] at hep heq
      rcases hep with ⟨a, b, habp, rfl⟩
      rcases heq with ⟨c, d, hcdq, heq⟩
      have hcdF' : f' c d := hP'rel q hq (c, d) hcdq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hcdF'.2 habp
      · exact F.antisymm d c (hpF (d, c) habp) hcdF'.1
    have hp_not_mem : p ∉ P' := by
      intro hpP'
      have hne : p.edges ≠ [] := by
        cases p with
        | nil => exact absurd rfl huv
        | cons _ _ => simp
      obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil p.edges hne
      exact hp_disj p hpP' he he
    refine ⟨insert p P', ?_, ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hp_not_mem, hP'card]
    · intro q hq
      rw [Finset.mem_insert] at hq
      rcases hq with rfl | hq
      · exact hp
      · exact hP'path q hq
    · intro q hq e he
      rw [Finset.mem_insert] at hq
      rcases hq with rfl | hq
      · exact hpF e he
      · exact (hP'rel q hq e he).1
    · rw [Finset.coe_insert, Set.pairwise_insert]
      refine ⟨hP'disj, fun q hq _ => ⟨hp_disj q hq, (hp_disj q hq).symm⟩⟩

/-- Finite edge-version of Menger's theorem. -/
lemma edge_menger {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : u ≠ v) (m : ℕ)
    (hcut : ∀ S : Finset V, u ∈ S → v ∉ S → m ≤ cutSize G S) :
    ∃ P : Finset (G.Walk u v), P.card = m ∧ (∀ p ∈ P, p.IsPath) ∧
      (P : Set (G.Walk u v)).Pairwise fun p q => List.Disjoint p.edges q.edges := by
  obtain ⟨F, hF⟩ := exists_unitFlow_of_cut_ge G huv m hcut
  obtain ⟨P, hcard, hpath, _, hdisj⟩ := decompose_unitFlow G huv m F hF
  exact ⟨P, hcard, hpath, hdisj⟩

/-! ### Part 3: Mader's (1973) Local Edge-Connectivity Excess Inequality -/

/-- Number of edges from a vertex `v` into a set `B`. -/
def degTo {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (B : Finset V) : ℕ :=
  (B.filter fun w => G.Adj v w).card

lemma sum_degTo_eq_cutSize {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    ∑ v ∈ A, degTo G v Aᶜ = cutSize G A := by
  have himg : ∑ v ∈ A, degTo G v Aᶜ =
      ∑ v ∈ A, ((Aᶜ.filter fun w => G.Adj v w).image fun w => (v, w)).card := by
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]; rfl
  rw [himg, ← Finset.card_biUnion]
  · unfold cutSize
    congr 1; ext ⟨a, b⟩
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
      Finset.mem_compl, Finset.mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨v, hvA, w, ⟨hwA, hvw⟩, rfl, rfl⟩; exact ⟨hvw, hvA, hwA⟩
    · rintro ⟨hab, haA, hbA⟩; exact ⟨a, haA, b, ⟨hbA, hab⟩, rfl, rfl⟩
  · intro x _ y _ hxy
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro ⟨a, b⟩ hx hy
    simp only [Finset.mem_image, Finset.mem_filter] at hx hy
    rcases hx with ⟨_, _, hx⟩
    rcases hy with ⟨_, _, hy⟩
    exact hxy ((Prod.mk.inj hx).1.trans (Prod.mk.inj hy).1.symm)

lemma degree_eq_degTo_add_degTo_compl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (A : Finset V) :
    G.degree v = degTo G v A + degTo G v Aᶜ := by
  rw [← G.card_neighborFinset_eq_degree]
  unfold degTo
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext w
    simp [SimpleGraph.mem_neighborFinset]
    tauto
  · rw [Finset.disjoint_left]; intro w h1 h2
    simp only [Finset.mem_filter, Finset.mem_compl] at h1 h2
    exact h2.1 h1.1

lemma degTo_self_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v : V} {A : Finset V} (hv : v ∈ A) :
    degTo G v A ≤ A.card - 1 := by
  unfold degTo
  have hsub : (A.filter fun w => G.Adj v w) ⊆ A.erase v := by
    intro w hw
    simp only [Finset.mem_filter] at hw
    exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hw.2).symm, hw.1⟩
  calc (A.filter fun w => G.Adj v w).card ≤ (A.erase v).card := Finset.card_le_card hsub
    _ = A.card - 1 := Finset.card_erase_of_mem hv

/-- Splitting a side `A` of a cut `(A, Aᶜ)` into a simple graph on `Subtype (· ∈ A) ⊕ Fin r`,
where `r ≥ max_{v ∈ A} degTo G v Aᶜ`. -/
def splitGraph {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (r : ℕ) :
    SimpleGraph ({v : V // v ∈ A} ⊕ Fin r) where
  Adj x y := match x, y with
    | .inl u, .inl v => G.Adj u.1 v.1
    | .inl u, .inr j => j.val < degTo G u.1 Aᶜ
    | .inr j, .inl u => j.val < degTo G u.1 Aᶜ
    | .inr _, .inr _ => False
  symm := ⟨fun x y h => by
    cases x <;> cases y <;> simp_all [G.adj_comm]⟩
  loopless := ⟨fun x h => by
    cases x with
    | inl u => exact G.loopless.irrefl u.1 h
    | inr j => exact h⟩

/-- Key Gomory–Hu contraction + vertex-splitting properties of `splitGraph`. -/
lemma splitGraph_props {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ}
    {s t : V} {A : Finset V}
    (hsA : s ∈ A) (htA : t ∉ A)
    (hmin : ∀ S : Finset V, s ∈ S → t ∉ S → cutSize G A ≤ cutSize G S)
    (hk : cutSize G A < m)
    (hcut : ∀ u v : V, u ≠ v → ∃ S : Finset V, u ∈ S ∧ v ∉ S ∧ cutSize G S < m)
    (r : ℕ) (hr : ∀ v ∈ A, degTo G v Aᶜ ≤ r) :
    let G₁ := splitGraph G A r
    ∀ [DecidableRel G₁.Adj],
    (∀ u : {v : V // v ∈ A}, G₁.degree (Sum.inl u) = G.degree u.1) ∧
    (∀ j : Fin r, G₁.degree (Sum.inr j) < m) ∧
    (∀ x y : {v : V // v ∈ A} ⊕ Fin r, x ≠ y →
      ∃ S : Finset ({v : V // v ∈ A} ⊕ Fin r), x ∈ S ∧ y ∉ S ∧ cutSize G₁ S < m) := by
  intro G₁ _
  have hdeg_inl : ∀ u : {v : V // v ∈ A}, G₁.degree (Sum.inl u) = G.degree u.1 := by
    intro u
    rw [← SimpleGraph.card_neighborFinset_eq_degree, degree_eq_degTo_add_degTo_compl G u.1 A]
    have hdisj : Disjoint
        ((Finset.univ.filter fun w : {v : V // v ∈ A} => G.Adj u.1 w.1).map
          ⟨Sum.inl, Sum.inl_injective⟩)
        ((Finset.univ.filter fun j : Fin r => j.val < degTo G u.1 Aᶜ).map
          ⟨Sum.inr, Sum.inr_injective⟩) := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hz1 hz2
      rcases hz1 with ⟨_, _, rfl⟩; rcases hz2 with ⟨_, _, h⟩; cases h
    have hsplit : (G₁.neighborFinset (Sum.inl u)).card =
        ((Finset.univ.filter fun w : {v : V // v ∈ A} => G.Adj u.1 w.1).card) +
        ((Finset.univ.filter fun j : Fin r => j.val < degTo G u.1 Aᶜ).card) := by
      calc (G₁.neighborFinset (Sum.inl u)).card
          = (((Finset.univ.filter fun w : {v : V // v ∈ A} => G.Adj u.1 w.1).map
              ⟨Sum.inl, Sum.inl_injective⟩) ∪
            ((Finset.univ.filter fun j : Fin r => j.val < degTo G u.1 Aᶜ).map
              ⟨Sum.inr, Sum.inr_injective⟩)).card := by
            congr 1; ext z
            rw [SimpleGraph.mem_neighborFinset]
            cases z with
            | inl w => simp [G₁, splitGraph]
            | inr j => simp [G₁, splitGraph]
        _ = ((Finset.univ.filter fun w : {v : V // v ∈ A} => G.Adj u.1 w.1).map
              ⟨Sum.inl, Sum.inl_injective⟩).card +
            ((Finset.univ.filter fun j : Fin r => j.val < degTo G u.1 Aᶜ).map
              ⟨Sum.inr, Sum.inr_injective⟩).card := Finset.card_union_of_disjoint hdisj
        _ = (Finset.univ.filter fun w : {v : V // v ∈ A} => G.Adj u.1 w.1).card +
            (Finset.univ.filter fun j : Fin r => j.val < degTo G u.1 Aᶜ).card := by
            rw [Finset.card_map, Finset.card_map]
    rw [hsplit]
    have h1 : (Finset.univ.filter fun w : {v : V // v ∈ A} => G.Adj u.1 w.1).card =
        degTo G u.1 A := by
      unfold degTo
      refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
      · intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        exact ⟨w.2, hw⟩
      · intro w₁ _ w₂ _ h; exact Subtype.ext h
      · intro w hw; simp only [Finset.mem_filter] at hw
        exact ⟨⟨w, hw.1⟩, by simp [hw.2], rfl⟩
    have h2 : (Finset.univ.filter fun j : Fin r => j.val < degTo G u.1 Aᶜ).card =
        degTo G u.1 Aᶜ := by
      have hle := hr u.1 u.2
      conv_rhs => rw [← Finset.card_range (degTo G u.1 Aᶜ)]
      refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Finset.mem_range.mpr hj
      · intro j₁ _ j₂ _ h; exact Fin.ext h
      · intro n hn
        rw [Finset.mem_range] at hn
        exact ⟨⟨n, lt_of_lt_of_le hn hle⟩, by simp [hn], rfl⟩
    rw [h1, h2]
  have hdeg_inr : ∀ j : Fin r, G₁.degree (Sum.inr j) < m := by
    intro j
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hle : (G₁.neighborFinset (Sum.inr j)).card ≤ cutSize G A := by
      rw [← sum_degTo_eq_cutSize G A]
      have hcard_eq : (G₁.neighborFinset (Sum.inr j)).card =
          (A.filter fun v => j.val < degTo G v Aᶜ).card := by
        refine Finset.card_bij (fun x _ => match x with
            | .inl u => u.1
            | .inr _ => s) ?_ ?_ ?_
        · intro x hx
          rw [SimpleGraph.mem_neighborFinset] at hx
          cases x with
          | inl u =>
            exact Finset.mem_filter.mpr ⟨u.2, hx⟩
          | inr _ => exact False.elim hx
        · intro x₁ hx₁ x₂ hx₂ heq
          rw [SimpleGraph.mem_neighborFinset] at hx₁ hx₂
          cases x₁ with
          | inr _ => exact False.elim hx₁
          | inl u₁ =>
            cases x₂ with
            | inr _ => exact False.elim hx₂
            | inl u₂ => exact congrArg Sum.inl (Subtype.ext heq)
        · intro v hv
          rw [Finset.mem_filter] at hv
          refine ⟨Sum.inl ⟨v, hv.1⟩, ?_, rfl⟩
          rw [SimpleGraph.mem_neighborFinset]
          exact hv.2
      rw [hcard_eq, Finset.card_filter]
      refine Finset.sum_le_sum fun v _ => ?_
      by_cases h : j.val < degTo G v Aᶜ
      · simp only [h, ite_true]; omega
      · simp [h]
    exact lt_of_le_of_lt hle hk
  refine ⟨hdeg_inl, hdeg_inr, ?_⟩
  intro x y hxy
  cases x with
  | inr j =>
    refine ⟨{Sum.inr j}, Finset.mem_singleton_self _, by simp [hxy.symm], ?_⟩
    rw [cutSize_singleton]
    exact hdeg_inr j
  | inl u =>
    cases y with
    | inr j =>
      refine ⟨({Sum.inr j} : Finset _)ᶜ, by simp [hxy], by simp, ?_⟩
      rw [cutSize_compl, cutSize_singleton]
      exact hdeg_inr j
    | inl v =>
      have huv : u.1 ≠ v.1 := fun h => hxy (congrArg Sum.inl (Subtype.ext h))
      obtain ⟨X₀, huX₀, hvX₀, hX₀cut⟩ := hcut u.1 v.1 huv
      have hex : ∃ X : Finset V, t ∉ X ∧ cutSize G X < m ∧
          ((u.1 ∈ X ∧ v.1 ∉ X) ∨ (v.1 ∈ X ∧ u.1 ∉ X)) := by
        by_cases htX₀ : t ∈ X₀
        · refine ⟨X₀ᶜ, by simp [htX₀], ?_, Or.inr ⟨by simp [hvX₀], by simp [huX₀]⟩⟩
          rw [cutSize_compl]; exact hX₀cut
        · exact ⟨X₀, htX₀, hX₀cut, Or.inl ⟨huX₀, hvX₀⟩⟩
      obtain ⟨X, htX, hXcut, hsep⟩ := hex
      have hAU_ge : cutSize G A ≤ cutSize G (A ∪ X) :=
        hmin (A ∪ X) (Finset.mem_union_left X hsA) (by simp [htA, htX])
      have hsub := cutSize_submodular G A X
      have hUcut : cutSize G (A ∩ X) < m := by omega
      let S₁ : Finset ({v : V // v ∈ A} ⊕ Fin r) :=
        (Finset.univ.filter fun w : {v : V // v ∈ A} => w.1 ∈ X).map ⟨Sum.inl, Sum.inl_injective⟩
      have hS₁_cut : cutSize G₁ S₁ = cutSize G (A ∩ X) := by
        unfold cutSize
        have hpart1 :
            (Finset.univ.filter fun p : ({v : V // v ∈ A} ⊕ Fin r) × ({v : V // v ∈ A} ⊕ Fin r) =>
              G₁.Adj p.1 p.2 ∧ p.1 ∈ S₁ ∧ p.2 ∉ S₁).card =
            (Finset.univ.filter fun p : V × V =>
              G.Adj p.1 p.2 ∧ p.1 ∈ A ∩ X ∧ p.2 ∈ A \ X).card +
            ∑ w ∈ A ∩ X, degTo G w Aᶜ := by
          have hdisj : Disjoint
              (Finset.univ.filter fun p : ({v : V // v ∈ A} ⊕ Fin r) × ({v : V // v ∈ A} ⊕ Fin r) =>
                G₁.Adj p.1 p.2 ∧ p.1 ∈ S₁ ∧ p.2 ∉ S₁ ∧ p.2.isLeft)
              (Finset.univ.filter fun p : ({v : V // v ∈ A} ⊕ Fin r) × ({v : V // v ∈ A} ⊕ Fin r) =>
                G₁.Adj p.1 p.2 ∧ p.1 ∈ S₁ ∧ p.2 ∉ S₁ ∧ p.2.isRight) := by
            rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
            cases b <;> simp_all
          have hunion :
              (Finset.univ.filter fun p : ({v : V // v ∈ A} ⊕ Fin r) × ({v : V // v ∈ A} ⊕ Fin r) =>
                G₁.Adj p.1 p.2 ∧ p.1 ∈ S₁ ∧ p.2 ∉ S₁) =
              (Finset.univ.filter fun p : ({v : V // v ∈ A} ⊕ Fin r) × ({v : V // v ∈ A} ⊕ Fin r) =>
                G₁.Adj p.1 p.2 ∧ p.1 ∈ S₁ ∧ p.2 ∉ S₁ ∧ p.2.isLeft) ∪
              (Finset.univ.filter fun p : ({v : V // v ∈ A} ⊕ Fin r) × ({v : V // v ∈ A} ⊕ Fin r) =>
                G₁.Adj p.1 p.2 ∧ p.1 ∈ S₁ ∧ p.2 ∉ S₁ ∧ p.2.isRight) := by
            ext ⟨a, b⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
            cases b <;> simp
          rw [hunion, Finset.card_union_of_disjoint hdisj]
          congr 1
          · refine Finset.card_bij (fun p _ => match p.1, p.2 with
                | .inl a, .inl b => (a.1, b.1)
                | _, _ => (s, s)) ?_ ?_ ?_
            · intro ⟨a, b⟩ h
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
              cases a with
              | inr _ => simp [S₁] at h
              | inl a =>
                cases b with
                | inr _ => simp at h
                | inl b =>
                  simp only [S₁, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
                    Function.Embedding.coeFn_mk, Sum.inl.injEq, exists_eq_right,
                    Finset.mem_inter, Finset.mem_sdiff] at h ⊢
                  exact ⟨h.1, ⟨a.2, h.2.1⟩, ⟨b.2, h.2.2.1⟩⟩
            · intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
              cases a₁ with
              | inr _ => simp [S₁] at h₁
              | inl a₁ =>
                cases b₁ with
                | inr _ => simp at h₁
                | inl b₁ =>
                  cases a₂ with
                  | inr _ => simp [S₁] at h₂
                  | inl a₂ =>
                    cases b₂ with
                    | inr _ => simp at h₂
                    | inl b₂ =>
                      rcases Prod.mk.inj heq with ⟨ha, hb⟩
                      exact Prod.ext (congrArg Sum.inl (Subtype.ext ha))
                        (congrArg Sum.inl (Subtype.ext hb))
            · intro ⟨a, b⟩ h
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter,
                Finset.mem_sdiff] at h
              refine ⟨(Sum.inl ⟨a, h.2.1.1⟩, Sum.inl ⟨b, h.2.2.1⟩), ?_, rfl⟩
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _, h.1, ?_, ?_, rfl⟩
              · simp [S₁, h.2.1.2]
              · simp [S₁, h.2.2.2]
          · have hbi : (Finset.univ.filter fun p :
                ({v : V // v ∈ A} ⊕ Fin r) × ({v : V // v ∈ A} ⊕ Fin r) =>
                G₁.Adj p.1 p.2 ∧ p.1 ∈ S₁ ∧ p.2 ∉ S₁ ∧ p.2.isRight).card =
              ((A ∩ X).biUnion fun w =>
                (Finset.range (degTo G w Aᶜ)).image fun n => (w, n)).card := by
              refine Finset.card_bij (fun p _ => match p.1, p.2 with
                  | .inl a, .inr j => (a.1, j.val)
                  | _, _ => (s, 0)) ?_ ?_ ?_
              · intro ⟨a, b⟩ h
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
                cases a with
                | inr _ => simp [S₁] at h
                | inl a =>
                  cases b with
                  | inl _ => simp at h
                  | inr j =>
                    simp only [S₁, G₁, splitGraph, Finset.mem_map, Finset.mem_filter,
                      Finset.mem_univ, true_and, Function.Embedding.coeFn_mk, Sum.inl.injEq,
                      exists_eq_right] at h
                    simp only [Finset.mem_biUnion, Finset.mem_inter, Finset.mem_image,
                      Finset.mem_range]
                    exact ⟨a.1, ⟨a.2, h.2.1⟩, j.val, h.1, rfl⟩
              · intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
                cases a₁ with
                | inr _ => simp [S₁] at h₁
                | inl a₁ =>
                  cases b₁ with
                  | inl _ => simp at h₁
                  | inr j₁ =>
                    cases a₂ with
                    | inr _ => simp [S₁] at h₂
                    | inl a₂ =>
                      cases b₂ with
                      | inl _ => simp at h₂
                      | inr j₂ =>
                        rcases Prod.mk.inj heq with ⟨ha, hj⟩
                        exact Prod.ext (congrArg Sum.inl (Subtype.ext ha))
                          (congrArg Sum.inr (Fin.ext hj))
              · intro ⟨w, n⟩ h
                simp only [Finset.mem_biUnion, Finset.mem_inter, Finset.mem_image,
                  Finset.mem_range, Prod.mk.injEq] at h
                rcases h with ⟨w', ⟨hw'A, hw'X⟩, n', hn', rfl, rfl⟩
                have hnlt : n' < r := lt_of_lt_of_le hn' (hr w' hw'A)
                refine ⟨(Sum.inl ⟨w', hw'A⟩, Sum.inr ⟨n', hnlt⟩), ?_, rfl⟩
                rw [Finset.mem_filter]
                refine ⟨Finset.mem_univ _, hn', ?_, ?_, rfl⟩
                · simp [S₁, hw'X]
                · simp [S₁]
            rw [hbi, Finset.card_biUnion]
            · refine Finset.sum_congr rfl fun w _ => ?_
              rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
                Finset.card_range]
            · intro w₁ _ w₂ _ hne
              simp only [Function.onFun]
              rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2
              simp only [Finset.mem_image] at h1 h2
              rcases h1 with ⟨_, _, h1⟩; rcases h2 with ⟨_, _, h2⟩
              exact hne ((Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm)
        rw [hpart1]
        have hpart2 : ∑ w ∈ A ∩ X, degTo G w Aᶜ =
            (Finset.univ.filter fun p : V × V =>
              G.Adj p.1 p.2 ∧ p.1 ∈ A ∩ X ∧ p.2 ∉ A).card := by
          have himg : ∑ w ∈ A ∩ X, degTo G w Aᶜ =
              ∑ w ∈ A ∩ X, ((Aᶜ.filter fun z => G.Adj w z).image fun z => (w, z)).card := by
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]; rfl
          rw [himg, ← Finset.card_biUnion]
          · congr 1; ext ⟨a, b⟩
            simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
              Finset.mem_compl, Finset.mem_univ, true_and, Prod.mk.injEq]
            constructor
            · rintro ⟨w, hw, z, ⟨hz, hadj⟩, rfl, rfl⟩; exact ⟨hadj, hw, hz⟩
            · rintro ⟨hadj, ha, hb⟩; exact ⟨a, ha, b, ⟨hb, hadj⟩, rfl, rfl⟩
          · intro w₁ _ w₂ _ hne
            simp only [Function.onFun]
            rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2
            simp only [Finset.mem_image] at h1 h2
            rcases h1 with ⟨_, _, h1⟩; rcases h2 with ⟨_, _, h2⟩
            exact hne ((Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm)
        rw [hpart2, ← Finset.card_union_of_disjoint]
        · congr 1; ext ⟨a, b⟩
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_inter, Finset.mem_sdiff]
          tauto
        · rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff] at h1 h2
          exact h2.2.2 h1.2.2.1
      rcases hsep with ⟨huX, hvX⟩ | ⟨hvX, huX⟩
      · refine ⟨S₁, ?_, ?_, hS₁_cut.trans_lt hUcut⟩
        · simp [S₁, huX]
        · simp [S₁, hvX]
      · refine ⟨S₁ᶜ, ?_, ?_, ?_⟩
        · simp [S₁, huX]
        · simp [S₁, hvX]
        · rw [cutSize_compl, hS₁_cut]; exact hUcut

/-- Mader's (1973) excess-degree inequality:
if `|V| ≥ m ≥ 1` and every pair of distinct vertices is separated by an edge-cut of size `< m`,
then `∑ v, (deg v - (m - 1)) ≤ |V| - m`. -/
lemma mader_excess_le :
    ∀ (N : ℕ) (V : Type) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ),
      Fintype.card V = N → 1 ≤ m → m ≤ N →
      (∀ u v : V, u ≠ v → ∃ S : Finset V, u ∈ S ∧ v ∉ S ∧ cutSize G S < m) →
      ∑ v : V, (G.degree v - (m - 1)) ≤ N - m := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro V _ _ G _ m hcard hm hmN hcut
    classical
    let H : Finset V := Finset.univ.filter fun v => m ≤ G.degree v
    by_cases hH : H.card ≤ 1
    · by_cases hH0 : H = ∅
      · have hzero : ∑ v : V, (G.degree v - (m - 1)) = 0 := by
          refine Finset.sum_eq_zero fun v _ => ?_
          have hv : v ∉ H := hH0 ▸ Finset.notMem_empty v
          simp only [H, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hv
          omega
        omega
      · obtain ⟨v₀, hv₀⟩ := Finset.nonempty_iff_ne_empty.mpr hH0
        have hH_eq : H = {v₀} := by
          have hcard1 : H.card = 1 := by
            have := Finset.card_pos.mpr ⟨v₀, hv₀⟩
            omega
          exact Finset.card_eq_one.mp hcard1 |>.imp (fun w hw => by
            have : v₀ = w := Finset.mem_singleton.mp (hw ▸ hv₀)
            exact this ▸ hw) |>.elim fun _ h => h
        have hsum_eq : ∑ v : V, (G.degree v - (m - 1)) = G.degree v₀ - (m - 1) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₀)]
          have hrest : ∑ v ∈ Finset.univ.erase v₀, (G.degree v - (m - 1)) = 0 := by
            refine Finset.sum_eq_zero fun v hv => ?_
            have hne : v ≠ v₀ := (Finset.mem_erase.mp hv).1
            have hnotH : v ∉ H := by rw [hH_eq, Finset.mem_singleton]; exact hne
            simp only [H, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnotH
            omega
          rw [hrest, add_zero]
        have hdeg_lt : G.degree v₀ < N := hcard ▸ G.degree_lt_card_verts v₀
        rw [hsum_eq]
        omega
    · have hH2 : 1 < H.card := by omega
      obtain ⟨s, hsH, t, htH, hst⟩ := Finset.one_lt_card.mp hH2
      have hds : m ≤ G.degree s := (Finset.mem_filter.mp hsH).2
      have hdt : m ≤ G.degree t := (Finset.mem_filter.mp htH).2
      let cuts : Finset (Finset V) := Finset.univ.filter fun S => s ∈ S ∧ t ∉ S
      have hcuts_ne : cuts.Nonempty := ⟨{s}, by simp [cuts, hst.symm]⟩
      obtain ⟨A, hAcuts, hAmin⟩ := cuts.exists_min_image (cutSize G) hcuts_ne
      have hsA : s ∈ A := (Finset.mem_filter.mp hAcuts).2.1
      have htA : t ∉ A := (Finset.mem_filter.mp hAcuts).2.2
      have hminA : ∀ S : Finset V, s ∈ S → t ∉ S → cutSize G A ≤ cutSize G S := fun S hsS htS =>
        hAmin S (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hsS, htS⟩)
      have hk : cutSize G A < m := by
        obtain ⟨S₀, hs₀, ht₀, hS₀⟩ := hcut s t hst
        exact lt_of_le_of_lt (hminA S₀ hs₀ ht₀) hS₀
      let B : Finset V := Aᶜ
      have htB : t ∈ B := Finset.mem_compl.mpr htA
      have hsB : s ∉ B := by simp [B, hsA]
      have hminB : ∀ S : Finset V, t ∈ S → s ∉ S → cutSize G B ≤ cutSize G S := by
        intro S htS hsS
        rw [show cutSize G B = cutSize G A from cutSize_compl G A, ← cutSize_compl G S]
        exact hminA Sᶜ (Finset.mem_compl.mpr hsS) (by simp [htS])
      have hkB : cutSize G B < m := by
        rw [show cutSize G B = cutSize G A from cutSize_compl G A]; exact hk
      obtain ⟨vA, hvAA, hvA_max⟩ := A.exists_max_image (fun v => degTo G v B) ⟨s, hsA⟩
      obtain ⟨wB, hwBB, hwB_max⟩ := B.exists_max_image (fun w => degTo G w A) ⟨t, htB⟩
      let rA := degTo G vA B
      let rB := degTo G wB A
      have hrAB : rA + rB ≤ m := by
        let E1 : Finset (V × V) :=
          (B.filter fun w => G.Adj vA w).image fun w => (vA, w)
        let E2 : Finset (V × V) :=
          (A.filter fun v => G.Adj wB v).image fun v => (v, wB)
        have hE1_card : E1.card = rA := by
          rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]; rfl
        have hE2_card : E2.card = rB := by
          rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]; rfl
        have hunion_sub : E1 ∪ E2 ⊆
            Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2 ∧ p.1 ∈ A ∧ p.2 ∉ A) := by
          intro ⟨a, b⟩ h
          rw [Finset.mem_union] at h
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases h with h1 | h2
          · simp only [E1, Finset.mem_image, Finset.mem_filter, B, Finset.mem_compl] at h1
            rcases h1 with ⟨w, ⟨hwA, hadj⟩, heq⟩
            rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
            exact ⟨hadj, hvAA, hwA⟩
          · simp only [E2, Finset.mem_image, Finset.mem_filter] at h2
            rcases h2 with ⟨v, ⟨hvA, hadj⟩, heq⟩
            rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
            exact ⟨(G.adj_comm wB v).mp hadj, hvA, Finset.mem_compl.mp hwBB⟩
        have hinter_sub : E1 ∩ E2 ⊆ {(vA, wB)} := by
          intro ⟨a, b⟩ h
          rw [Finset.mem_inter] at h
          simp only [E1, E2, Finset.mem_image] at h
          rcases h.1 with ⟨_, _, h1⟩
          rcases h.2 with ⟨_, _, h2⟩
          simp only [Finset.mem_singleton, Prod.mk.injEq]
          exact ⟨(Prod.mk.inj h1).1.symm, (Prod.mk.inj h2).2.symm⟩
        have h1 := Finset.card_union_add_card_inter E1 E2
        have h2 : (E1 ∪ E2).card ≤ cutSize G A := Finset.card_le_card hunion_sub
        have h3 : (E1 ∩ E2).card ≤ 1 := Finset.card_le_card hinter_sub
        omega
      have hArA_ge : m + 1 ≤ A.card + rA := by
        have h1 := degree_eq_degTo_add_degTo_compl G s A
        have h2 := degTo_self_le G hsA
        have h3 : degTo G s Aᶜ ≤ rA := hvA_max s hsA
        have hApos : 1 ≤ A.card := Finset.card_pos.mpr ⟨s, hsA⟩
        omega
      have hBrB_ge : m + 1 ≤ B.card + rB := by
        have h1 := degree_eq_degTo_add_degTo_compl G t B
        have h2 := degTo_self_le G htB
        have hBc : Bᶜ = A := compl_compl A
        have h3 : degTo G t Bᶜ ≤ rB := hBc ▸ hwB_max t htB
        have hBpos : 1 ≤ B.card := Finset.card_pos.mpr ⟨t, htB⟩
        omega
      have hAB_card : A.card + B.card = N := by
        rw [← hcard]; exact Finset.card_add_card_compl A
      have hArA_lt : A.card + rA < N := by omega
      have hBrB_lt : B.card + rB < N := by omega
      let G₁ := splitGraph G A rA
      obtain ⟨h1deg_inl, h1deg_inr, h1cut⟩ :=
        splitGraph_props G hsA htA hminA hk hcut rA (fun v hv => hvA_max v hv)
      have hcard1 : Fintype.card ({v : V // v ∈ A} ⊕ Fin rA) = A.card + rA := by
        simp [Fintype.card_sum, Fintype.card_coe]
      have hIH1 := ih (A.card + rA) hArA_lt ({v : V // v ∈ A} ⊕ Fin rA) G₁ m
        hcard1 hm (by omega) h1cut
      let G₂ := splitGraph G B rB
      have hBc : Bᶜ = A := compl_compl A
      obtain ⟨h2deg_inl, h2deg_inr, h2cut⟩ :=
        splitGraph_props G htB hsB hminB hkB hcut rB (fun w hw => hBc ▸ hwB_max w hw)
      have hcard2 : Fintype.card ({v : V // v ∈ B} ⊕ Fin rB) = B.card + rB := by
        simp [Fintype.card_sum, Fintype.card_coe]
      have hIH2 := ih (B.card + rB) hBrB_lt ({v : V // v ∈ B} ⊕ Fin rB) G₂ m
        hcard2 hm (by omega) h2cut
      have hsumA : ∑ v ∈ A, (G.degree v - (m - 1)) ≤ A.card + rA - m := by
        have heq : ∑ x : {v : V // v ∈ A} ⊕ Fin rA, (G₁.degree x - (m - 1)) =
            ∑ v ∈ A, (G.degree v - (m - 1)) := by
          rw [Fintype.sum_sum_type]
          have hright : ∑ j : Fin rA, (G₁.degree (Sum.inr j) - (m - 1)) = 0 := by
            refine Finset.sum_eq_zero fun j _ => ?_
            have hj : G₁.degree (Sum.inr j) < m := h1deg_inr j
            omega
          rw [hright, add_zero]
          have hleft : ∑ u : {v : V // v ∈ A}, (G₁.degree (Sum.inl u) - (m - 1)) =
              ∑ u : {v : V // v ∈ A}, (G.degree u.1 - (m - 1)) := by
            refine Finset.sum_congr rfl fun u _ => by rw [h1deg_inl u]
          rw [hleft, Finset.sum_coe_sort A (fun v => G.degree v - (m - 1))]
        exact heq ▸ hIH1
      have hsumB : ∑ v ∈ B, (G.degree v - (m - 1)) ≤ B.card + rB - m := by
        have heq : ∑ x : {v : V // v ∈ B} ⊕ Fin rB, (G₂.degree x - (m - 1)) =
            ∑ v ∈ B, (G.degree v - (m - 1)) := by
          rw [Fintype.sum_sum_type]
          have hright : ∑ j : Fin rB, (G₂.degree (Sum.inr j) - (m - 1)) = 0 := by
            refine Finset.sum_eq_zero fun j _ => ?_
            have hj : G₂.degree (Sum.inr j) < m := h2deg_inr j
            omega
          rw [hright, add_zero]
          have hleft : ∑ u : {v : V // v ∈ B}, (G₂.degree (Sum.inl u) - (m - 1)) =
              ∑ u : {v : V // v ∈ B}, (G.degree u.1 - (m - 1)) := by
            refine Finset.sum_congr rfl fun u _ => by rw [h2deg_inl u]
          rw [hleft, Finset.sum_coe_sort B (fun v => G.degree v - (m - 1))]
        exact heq ▸ hIH2
      have htotal : ∑ v : V, (G.degree v - (m - 1)) =
          ∑ v ∈ A, (G.degree v - (m - 1)) + ∑ v ∈ B, (G.degree v - (m - 1)) := by
        rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
      omega

end MengerAndMader

/--
The edge-disjoint reading of Erdős Problem 915 (Mader 1973):
every finite simple graph with $1 + n(m - 1)$ vertices and $1 + n\binom{m}{2}$ edges
($m \ge 2$, $n \ge 1$) contains two distinct vertices connected by $m$ pairwise
edge-disjoint simple paths.
-/
theorem erdos_915.variants.edge_disjoint :
    ∀ m n : ℕ, 2 ≤ m → 1 ≤ n → ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      Fintype.card V = 1 + n * (m - 1) → G.edgeSet.ncard = 1 + n * m.choose 2 →
        ∃ u v : V, u ≠ v ∧ ∃ P : Finset (G.Walk u v), P.card = m ∧ (∀ p ∈ P, p.IsPath) ∧
          (P : Set (G.Walk u v)).Pairwise fun p q => List.Disjoint p.edges q.edges := by
  intro m n hm hn V _ G hV hE
  classical
  have hmV : m ≤ Fintype.card V := by
    rw [hV]
    have : 1 * (m - 1) ≤ n * (m - 1) := Nat.mul_le_mul_right (m - 1) hn
    omega
  have hex : ∃ u v : V, u ≠ v ∧ ∀ S : Finset V, u ∈ S → v ∉ S → m ≤ cutSize G S := by
    by_contra hno
    push Not at hno
    have hexcess := mader_excess_le (Fintype.card V) V G m rfl (by omega) hmV hno
    have hdeg_le : ∑ v : V, G.degree v ≤
        Fintype.card V * (m - 1) + ∑ v : V, (G.degree v - (m - 1)) := by
      have h1 : Fintype.card V * (m - 1) = ∑ _v : V, (m - 1) := by simp
      rw [h1, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun v _ => by omega
    have hhand : ∑ v : V, G.degree v = 2 * G.edgeFinset.card :=
      G.sum_degrees_eq_twice_card_edges
    have hedge : G.edgeSet.ncard = G.edgeFinset.card := by
      rw [← Set.ncard_coe_finset G.edgeFinset, coe_edgeFinset]
    have hchoose : 2 * m.choose 2 = m * (m - 1) := Nat.choose_two_right m ▸ by
      have heven : Even (m * (m - 1)) := Nat.even_mul_pred_self m
      obtain ⟨k, hk⟩ := heven
      omega
    have hbound : 2 * G.edgeFinset.card ≤ m * (Fintype.card V - 1) := by
      have h1 : Fintype.card V * (m - 1) + (Fintype.card V - m) = m * (Fintype.card V - 1) := by
        have hm1 : 1 ≤ m := by omega
        have hV1 : 1 ≤ Fintype.card V := by omega
        zify [hm1, hmV, hV1]
        ring
      omega
    have h2E : 2 * G.edgeFinset.card = 2 + m * (Fintype.card V - 1) := by
      have hVsub : Fintype.card V - 1 = n * (m - 1) := by omega
      rw [← hedge, hE, hVsub]
      have hmul : 2 * (n * m.choose 2) = m * (n * (m - 1)) := by
        calc 2 * (n * m.choose 2) = n * (2 * m.choose 2) := by ring
          _ = n * (m * (m - 1)) := by rw [hchoose]
          _ = m * (n * (m - 1)) := by ring
      omega
    omega
  obtain ⟨u, v, huv, hcut⟩ := hex
  exact ⟨u, v, huv, edge_menger G huv m hcut⟩

end Erdos915
