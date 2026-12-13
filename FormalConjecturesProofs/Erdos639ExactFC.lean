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
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Erdős Problem 639 — Exact Threshold (Keevash–Sudakov 2004, Theorem 1.1)

Formal proof of `Erdos639.erdos_639.variants.exact`:
the maximum number of edges in a 2-colouring of $K_n$ that lie in no monochromatic triangle is
- $\binom{n}{2}$ for $n \le 5$,
- $10$ for $n = 6$,
- $\lfloor n^2 / 4 \rfloor$ for $n \ge 7$.
-/

@[expose] public section

namespace Erdos639

open SimpleGraph

/-- The edges of a two-coloured complete graph that lie in no monochromatic triangle. -/
def uncoveredEdges {n : ℕ} (C : Sym2 (Fin n) → Fin 2) : Set (Sym2 (Fin n)) :=
  {e | ¬e.IsDiag ∧ ∀ x y : Fin n, e = s(x, y) →
    ¬∃ z, z ≠ x ∧ z ≠ y ∧ C s(x, z) = C e ∧ C s(y, z) = C e}

section Helpers

private lemma card_filter_add_card_filter_not {α : Type*} [DecidableEq α]
    (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬p x)).card = s.card := by
  rw [← Finset.card_union_of_disjoint, Finset.filter_union_filter_not_eq]
  rw [Finset.disjoint_left]
  intro x h1 h2
  exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2

private lemma sym2_ne_left {V : Type*} {a b c d : V} (h1 : a ≠ c) (h2 : a ≠ d) :
    s(a, b) ≠ s(c, d) := by
  intro h
  rw [Sym2.eq_iff] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact h1 rfl
  · exact h2 rfl

private lemma sym2_ne_right {V : Type*} {a b c d : V} (h1 : b ≠ c) (h2 : b ≠ d) :
    s(a, b) ≠ s(c, d) := by
  rw [Sym2.eq_swap (a := a) (b := b)]
  exact sym2_ne_left h1 h2

private lemma sym2_ne_same_left {V : Type*} {a b c : V} (hbc : b ≠ c) :
    s(a, b) ≠ s(a, c) := by
  intro h
  rw [Sym2.eq_iff] at h
  rcases h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
  · exact hbc rfl
  · exact hbc rfl

private lemma card_finset_six {α : Type*} [DecidableEq α] {e1 e2 e3 e4 e5 e6 : α}
    (h12 : e1 ≠ e2) (h13 : e1 ≠ e3) (h14 : e1 ≠ e4) (h15 : e1 ≠ e5) (h16 : e1 ≠ e6)
    (h23 : e2 ≠ e3) (h24 : e2 ≠ e4) (h25 : e2 ≠ e5) (h26 : e2 ≠ e6)
    (h34 : e3 ≠ e4) (h35 : e3 ≠ e5) (h36 : e3 ≠ e6)
    (h45 : e4 ≠ e5) (h46 : e4 ≠ e6) (h56 : e5 ≠ e6) :
    ({e1, e2, e3, e4, e5, e6} : Finset α).card = 6 := by
  simp [h12, h13, h14, h15, h16, h23, h24, h25, h26, h34, h35, h36, h45, h46, h56]

/-- The simple graph of uncovered edges of a 2-colouring of the complete graph on `V`. -/
private def uncoveredGraph {V : Type*} (C : Sym2 V → Fin 2) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ¬∃ z : V, z ≠ u ∧ z ≠ v ∧ C s(u, z) = C s(u, v) ∧ C s(v, z) = C s(u, v)
  symm := ⟨fun u v ⟨hne, hno⟩ => ⟨hne.symm, fun ⟨z, hzv, hzu, h1, h2⟩ =>
    hno ⟨z, hzu, hzv, by simpa [Sym2.eq_swap] using h2, by simpa [Sym2.eq_swap] using h1⟩⟩⟩
  loopless := ⟨fun u ⟨hne, _⟩ => hne rfl⟩

private lemma mem_uncoveredGraph_edgeSet_iff {n : ℕ} (C : Sym2 (Fin n) → Fin 2)
    (e : Sym2 (Fin n)) :
    e ∈ (uncoveredGraph C).edgeSet ↔ e ∈ uncoveredEdges C := by
  induction e using Sym2.ind with
  | _ x y =>
    simp only [mem_edgeSet, uncoveredGraph, uncoveredEdges, Set.mem_ofPred_eq, Sym2.mk_isDiag_iff]
    constructor
    · rintro ⟨hne, hno⟩
      refine ⟨hne, fun x' y' heq => ?_⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hno
      · rintro ⟨z, hzy, hzx, h1, h2⟩
        exact hno ⟨z, hzx, hzy, by simpa [Sym2.eq_swap] using h2, by simpa [Sym2.eq_swap] using h1⟩
    · rintro ⟨hne, hall⟩
      exact ⟨hne, hall x y rfl⟩

private lemma uncoveredEdges_ncard_eq {n : ℕ} (C : Sym2 (Fin n) → Fin 2) :
    letI := Classical.decRel (uncoveredGraph C).Adj
    (uncoveredEdges C).ncard = (uncoveredGraph C).edgeFinset.card := by
  classical
  have hset : uncoveredEdges C = (uncoveredGraph C).edgeSet := by
    ext e
    exact (mem_uncoveredGraph_edgeSet_iff C e).symm
  rw [hset, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]

private lemma card_top_edgeFinset {V : Type*} [Fintype V] [DecidableEq V] :
    ((⊤ : SimpleGraph V).edgeFinset).card = (Fintype.card V).choose 2 := by
  have hhand := (⊤ : SimpleGraph V).sum_degrees_eq_twice_card_edges
  have hdeg : ∀ v : V, (⊤ : SimpleGraph V).degree v = Fintype.card V - 1 := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hnb : (⊤ : SimpleGraph V).neighborFinset v = Finset.univ.erase v := by
      ext w
      simp [ne_comm]
    rw [hnb, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
  simp only [hdeg, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hhand
  have hchoose : 2 * (Fintype.card V).choose 2 = Fintype.card V * (Fintype.card V - 1) := by
    rw [Nat.choose_two_right]
    obtain ⟨k, hk⟩ := Nat.even_mul_pred_self (Fintype.card V)
    omega
  omega

private lemma fin2_ne_cases {a b x : Fin 2} (hab : a ≠ b) : x = a ∨ x = b := by
  fin_cases a <;> fin_cases b <;> fin_cases x <;> simp_all

/-- Cauchy–Schwarz inequality for finite sums of natural numbers. -/
private lemma sq_sum_le_card_mul_sum_sq {V : Type*} [Fintype V] (f : V → ℕ) :
    (∑ v : V, f v) ^ 2 ≤ Fintype.card V * ∑ v : V, (f v) ^ 2 := by
  have hnonneg : (0 : ℤ) ≤ ∑ u : V, ∑ v : V, ((f u : ℤ) - (f v : ℤ)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcross : ∑ u : V, ∑ v : V, 2 * (f u : ℤ) * (f v : ℤ) =
      2 * (∑ u : V, (f u : ℤ)) ^ 2 := by
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => by ring
  have hexpand :
      ∑ u : V, ∑ v : V, ((f u : ℤ) - (f v : ℤ)) ^ 2 =
        2 * (Fintype.card V : ℤ) * (∑ u : V, (f u : ℤ) ^ 2) -
          2 * (∑ u : V, (f u : ℤ)) ^ 2 := by
    have h1 : ∀ u v : V, ((f u : ℤ) - (f v : ℤ)) ^ 2 =
        (f u : ℤ) ^ 2 - 2 * (f u : ℤ) * (f v : ℤ) + (f v : ℤ) ^ 2 := fun _ _ => by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    rw [hcross, ← Finset.mul_sum]
    ring
  have hZ : (∑ u : V, (f u : ℤ)) ^ 2 ≤ (Fintype.card V : ℤ) * ∑ u : V, (f u : ℤ) ^ 2 := by
    linarith
  exact_mod_cast hZ

/-- Mantel's theorem: any triangle-free graph on `V` has at most `|V|² / 4` edges. -/
private lemma mantel_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (htf : ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj a c) :
    G.edgeFinset.card ≤ (Fintype.card V) ^ 2 / 4 := by
  have hadj_deg : ∀ u v : V, G.Adj u v → G.degree u + G.degree v ≤ Fintype.card V := by
    intro u v huv
    rw [← G.card_neighborFinset_eq_degree u, ← G.card_neighborFinset_eq_degree v]
    have hdisj : Disjoint (G.neighborFinset u) (G.neighborFinset v) := by
      rw [Finset.disjoint_left]
      intro w hwu hwv
      rw [SimpleGraph.mem_neighborFinset] at hwu hwv
      exact htf u v w huv hwv hwu
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_univ _
  have hsum_le :
      ∑ u : V, ∑ v ∈ G.neighborFinset u, (G.degree u + G.degree v) ≤
        ∑ u : V, ∑ _v ∈ G.neighborFinset u, Fintype.card V := by
    refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v hv => ?_
    exact hadj_deg u v ((SimpleGraph.mem_neighborFinset G u v).mp hv)
  have hrhs : ∑ u : V, ∑ _v ∈ G.neighborFinset u, Fintype.card V =
      2 * (G.edgeFinset.card * Fintype.card V) := by
    simp only [Finset.sum_const, smul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree,
      ← Finset.sum_mul, G.sum_degrees_eq_twice_card_edges]
    ring
  have hlhs1 : ∑ u : V, ∑ _v ∈ G.neighborFinset u, G.degree u = ∑ u : V, (G.degree u) ^ 2 := by
    refine Finset.sum_congr rfl fun u _ => ?_
    simp [SimpleGraph.card_neighborFinset_eq_degree, sq]
  have hlhs2 : ∑ u : V, ∑ v ∈ G.neighborFinset u, G.degree v = ∑ v : V, (G.degree v) ^ 2 := by
    calc ∑ u : V, ∑ v ∈ G.neighborFinset u, G.degree v
        = ∑ u : V, ∑ v : V, if G.Adj u v then G.degree v else 0 := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.sum_filter]
          congr 1
          ext v
          simp [SimpleGraph.mem_neighborFinset]
      _ = ∑ v : V, ∑ u : V, if G.Adj v u then G.degree v else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
          simp [G.adj_comm]
      _ = ∑ v : V, ∑ _u ∈ G.neighborFinset v, G.degree v := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [← Finset.sum_filter]
          congr 1
          ext u
          simp [SimpleGraph.mem_neighborFinset]
      _ = ∑ v : V, (G.degree v) ^ 2 := by
          refine Finset.sum_congr rfl fun v _ => ?_
          simp [SimpleGraph.card_neighborFinset_eq_degree, sq]
  have hsum_sq : ∑ u : V, (G.degree u) ^ 2 ≤ G.edgeFinset.card * Fintype.card V := by
    have hsplit : ∑ u : V, ∑ v ∈ G.neighborFinset u, (G.degree u + G.degree v) =
        (∑ u : V, ∑ _v ∈ G.neighborFinset u, G.degree u) +
        (∑ u : V, ∑ v ∈ G.neighborFinset u, G.degree v) := by
      simp_rw [Finset.sum_add_distrib]
    rw [hsplit, hlhs1, hlhs2, hrhs] at hsum_le
    omega
  have hcs := sq_sum_le_card_mul_sum_sq (fun v => G.degree v)
  rw [G.sum_degrees_eq_twice_card_edges] at hcs
  have h4 : 4 * G.edgeFinset.card * G.edgeFinset.card ≤
      (Fintype.card V) ^ 2 * G.edgeFinset.card := by
    have hmul : Fintype.card V * ∑ u : V, (G.degree u) ^ 2 ≤
        Fintype.card V * (G.edgeFinset.card * Fintype.card V) :=
      Nat.mul_le_mul_left _ hsum_sq
    nlinarith
  by_cases hE : G.edgeFinset.card = 0
  · rw [hE]; exact Nat.zero_le _
  · have h4le : 4 * G.edgeFinset.card ≤ (Fintype.card V) ^ 2 := by
      have hpos : 0 < G.edgeFinset.card := Nat.pos_of_ne_zero hE
      exact Nat.le_of_mul_le_mul_right h4 hpos
    omega

/-- Deleting a vertex `x` drops at most `deg_U(x)` uncovered edges. -/
private lemma uncovered_delete_vertex {V : Type*} [Fintype V] [DecidableEq V]
    (C : Sym2 V → Fin 2) (x : V) :
    letI := Classical.decRel (uncoveredGraph C).Adj
    let C' : Sym2 {v : V // v ≠ x} → Fin 2 := fun e => C (e.map Subtype.val)
    letI := Classical.decRel (uncoveredGraph C').Adj
    (uncoveredGraph C).edgeFinset.card ≤
      (uncoveredGraph C').edgeFinset.card + (uncoveredGraph C).degree x := by
  classical
  dsimp only
  let C' : Sym2 {v : V // v ≠ x} → Fin 2 := fun e => C (e.map Subtype.val)
  change (uncoveredGraph C).edgeFinset.card ≤
    (uncoveredGraph C').edgeFinset.card + (uncoveredGraph C).degree x
  have hsplit :
      ((uncoveredGraph C).edgeFinset.filter (fun e => x ∈ e)).card +
        ((uncoveredGraph C).edgeFinset.filter (fun e => x ∉ e)).card =
      (uncoveredGraph C).edgeFinset.card :=
    card_filter_add_card_filter_not (uncoveredGraph C).edgeFinset (fun e => x ∈ e)
  have hinc : (uncoveredGraph C).edgeFinset.filter (fun e => x ∈ e) =
      (uncoveredGraph C).incidenceFinset x := by
    ext e
    simp [SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet, SimpleGraph.mem_edgeFinset,
      and_comm]
  have hinc_card : ((uncoveredGraph C).edgeFinset.filter (fun e => x ∈ e)).card =
      (uncoveredGraph C).degree x := by
    rw [hinc, SimpleGraph.card_incidenceFinset_eq_degree]
  have hsub : (uncoveredGraph C).edgeFinset.filter (fun e => x ∉ e) ⊆
      (uncoveredGraph C').edgeFinset.image (Sym2.map Subtype.val) := by
    intro e he
    rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
    obtain ⟨hedge, hnotx⟩ := he
    induction e using Sym2.ind with
    | _ u v =>
      have hu : u ≠ x := fun h => hnotx (h ▸ Sym2.mem_mk_left u v)
      have hv : v ≠ x := fun h => hnotx (h ▸ Sym2.mem_mk_right u v)
      rw [Finset.mem_image]
      refine ⟨s(⟨u, hu⟩, ⟨v, hv⟩), ?_, by simp⟩
      rw [SimpleGraph.mem_edgeFinset]
      change (uncoveredGraph C').Adj ⟨u, hu⟩ ⟨v, hv⟩
      rcases hedge with ⟨huv, hno⟩
      refine ⟨fun h => huv (congrArg Subtype.val h), fun ⟨z, hzu, hzv, h1, h2⟩ => ?_⟩
      exact hno ⟨z.val, fun h => hzu (Subtype.ext h), fun h => hzv (Subtype.ext h),
        by simpa [C'] using h1, by simpa [C'] using h2⟩
  have hle : ((uncoveredGraph C).edgeFinset.filter (fun e => x ∉ e)).card ≤
      (uncoveredGraph C').edgeFinset.card :=
    le_trans (Finset.card_le_card hsub) Finset.card_image_le
  omega

/-- Goodman's bound at `n = 6`: every 2-colouring of `K_6` leaves at most 10 uncovered edges. -/
private lemma uncovered_card_eq_six {V : Type*} [Fintype V] [DecidableEq V]
    (hcard : Fintype.card V = 6) (C : Sym2 V → Fin 2) :
    letI := Classical.decRel (uncoveredGraph C).Adj
    (uncoveredGraph C).edgeFinset.card ≤ 10 := by
  classical
  let A : Finset (V × V × V) :=
    (Finset.univ ×ˢ (Finset.univ ×ˢ Finset.univ)).filter
      (fun t => t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2)
  let M : Finset (V × V × V) :=
    A.filter (fun t => C s(t.1, t.2.1) = C s(t.2.1, t.2.2) ∧ C s(t.1, t.2.1) = C s(t.1, t.2.2))
  let B : Finset (V × V × V) :=
    A.filter (fun t => C s(t.1, t.2.1) ≠ C s(t.1, t.2.2))
  have hAcard : A.card = 120 := by
    have hsum : A.card = ∑ x : V, ∑ y ∈ Finset.univ.erase x,
        ((Finset.univ.erase x).erase y).card := by
      have h1 : A = Finset.univ.biUnion (fun x =>
          (Finset.univ.erase x).biUnion (fun y =>
            ((Finset.univ.erase x).erase y).image (fun z => (x, y, z)))) := by
        ext ⟨x, y, z⟩
        simp only [A, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
          Finset.mem_biUnion, Finset.mem_erase, Finset.mem_image, Prod.mk.injEq, and_true]
        constructor
        · rintro ⟨hxy, hyz, hxz⟩
          exact ⟨x, y, hxy.symm, z, ⟨hyz.symm, hxz.symm⟩, rfl, rfl, rfl⟩
        · rintro ⟨x', y', hxy, z', ⟨hyz, hxz⟩, rfl, rfl, rfl⟩
          exact ⟨hxy.symm, hyz.symm, hxz.symm⟩
      rw [h1, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.card_image_of_injective]
          intro z1 z2 h
          simpa using h
        · intro y1 _ y2 _ hne
          exact Finset.disjoint_left.mpr fun p hp1 hp2 => by
            simp only [Finset.mem_image] at hp1 hp2
            rcases hp1 with ⟨_, _, rfl⟩
            rcases hp2 with ⟨_, _, h⟩
            simp only [Prod.mk.injEq] at h
            exact hne h.2.1.symm
      · intro x1 _ x2 _ hne
        exact Finset.disjoint_left.mpr fun p hp1 hp2 => by
          simp only [Finset.mem_biUnion, Finset.mem_image] at hp1 hp2
          rcases hp1 with ⟨_, _, _, _, rfl⟩
          rcases hp2 with ⟨_, _, _, _, h⟩
          simp only [Prod.mk.injEq] at h
          exact hne h.1.symm
    rw [hsum]
    have hinner : ∀ x : V, ∀ y ∈ Finset.univ.erase x,
        ((Finset.univ.erase x).erase y).card = 4 := by
      intro x y hy
      rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem (Finset.mem_univ x),
        Finset.card_univ, hcard]
    have hmid : ∀ x : V, ∑ y ∈ Finset.univ.erase x, ((Finset.univ.erase x).erase y).card = 20 := by
      intro x
      rw [Finset.sum_congr rfl (hinner x), Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, hcard, smul_eq_mul]
    rw [Finset.sum_congr rfl fun x _ => hmid x, Finset.sum_const, Finset.card_univ, hcard,
      smul_eq_mul]
  have hB_le : B.card ≤ 72 := by
    let Bx (x : V) : Finset (V × V) :=
      ((Finset.univ.erase x) ×ˢ (Finset.univ.erase x)).filter
        (fun p => p.1 ≠ p.2 ∧ C s(x, p.1) ≠ C s(x, p.2))
    have hB_eq : B = Finset.univ.biUnion (fun x => (Bx x).image (fun p => (x, p.1, p.2))) := by
      ext ⟨x, y, z⟩
      simp only [B, A, Bx, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
        Finset.mem_biUnion, Finset.mem_image, Finset.mem_erase, Prod.mk.injEq, and_true]
      constructor
      · rintro ⟨⟨hxy, hyz, hxz⟩, hcol⟩
        exact ⟨x, (y, z), ⟨⟨hxy.symm, hxz.symm⟩, hyz, hcol⟩, rfl, rfl, rfl⟩
      · rintro ⟨x', ⟨y', z'⟩, ⟨⟨hxy, hxz⟩, hyz, hcol⟩, rfl, rfl, rfl⟩
        exact ⟨⟨hxy.symm, hyz, hxz.symm⟩, hcol⟩
    have hBx_le : ∀ x : V, (Bx x).card ≤ 12 := by
      intro x
      let S0 := (Finset.univ.erase x).filter (fun y => C s(x, y) = 0)
      let S1 := (Finset.univ.erase x).filter (fun y => C s(x, y) = 1)
      have hsub : Bx x ⊆ (S0 ×ˢ S1) ∪ (S1 ×ˢ S0) := by
        rintro ⟨y, z⟩ hp
        simp only [Bx, Finset.mem_filter, Finset.mem_product, Finset.mem_erase] at hp
        simp only [S0, S1, Finset.mem_union, Finset.mem_product, Finset.mem_filter, Finset.mem_erase]
        have hy := hp.1.1
        have hz := hp.1.2
        have hcol := hp.2.2
        rcases fin2_ne_cases (a := (0 : Fin 2)) (b := 1) (by decide) (x := C s(x, y)) with hc1 | hc1 <;>
        rcases fin2_ne_cases (a := (0 : Fin 2)) (b := 1) (by decide) (x := C s(x, z)) with hc2 | hc2
        · exact absurd (hc1.trans hc2.symm) hcol
        · exact Or.inl ⟨⟨hy, hc1⟩, ⟨hz, hc2⟩⟩
        · exact Or.inr ⟨⟨hy, hc1⟩, ⟨hz, hc2⟩⟩
        · exact absurd (hc1.trans hc2.symm) hcol
      have hsum5 : S0.card + S1.card = 5 := by
        have hunion : S0 ∪ S1 = Finset.univ.erase x := by
          ext y
          simp only [S0, S1, Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro h
            rcases fin2_ne_cases (a := (0 : Fin 2)) (b := 1) (by decide) (x := C s(x, y)) with
              hc | hc
            · exact Or.inl ⟨h, hc⟩
            · exact Or.inr ⟨h, hc⟩
        have hdisj : Disjoint S0 S1 := by
          rw [Finset.disjoint_left]
          intro y h0 h1
          simp only [S0, S1, Finset.mem_filter] at h0 h1
          exact absurd (h0.2.symm.trans h1.2) (by decide)
        rw [← Finset.card_union_of_disjoint hdisj, hunion,
          Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, hcard]
      have hprod : S0.card * S1.card ≤ 6 := by
        have hcases : S0.card ≤ 2 ∨ 3 ≤ S0.card := by omega
        rcases hcases with h | h <;> nlinarith
      calc (Bx x).card ≤ ((S0 ×ˢ S1) ∪ (S1 ×ˢ S0)).card := Finset.card_le_card hsub
        _ ≤ (S0 ×ˢ S1).card + (S1 ×ˢ S0).card := Finset.card_union_le _ _
        _ = 2 * (S0.card * S1.card) := by simp [Finset.card_product]; ring
        _ ≤ 12 := by omega
    rw [hB_eq, Finset.card_biUnion]
    · calc ∑ x : V, ((Bx x).image (fun p => (x, p.1, p.2))).card
          ≤ ∑ x : V, (Bx x).card := Finset.sum_le_sum fun x _ => Finset.card_image_le
        _ ≤ ∑ _x : V, 12 := Finset.sum_le_sum fun x _ => hBx_le x
        _ = 72 := by simp [hcard]
    · intro x1 _ x2 _ hne
      exact Finset.disjoint_left.mpr fun p hp1 hp2 => by
        simp only [Finset.mem_image] at hp1 hp2
        rcases hp1 with ⟨_, _, rfl⟩
        rcases hp2 with ⟨_, _, h⟩
        simp only [Prod.mk.injEq] at h
        exact hne h.1.symm
  -- Cyclic double counting: 3 * B.card = 2 * (A.card - M.card)
  let f1 (t : V × V × V) : ℕ := if C s(t.1, t.2.1) ≠ C s(t.1, t.2.2) then 1 else 0
  let f2 (t : V × V × V) : ℕ := if C s(t.2.1, t.2.2) ≠ C s(t.2.1, t.1) then 1 else 0
  let f3 (t : V × V × V) : ℕ := if C s(t.2.2, t.1) ≠ C s(t.2.2, t.2.1) then 1 else 0
  have hf1 : ∑ t ∈ A, f1 t = B.card := (Finset.card_filter _ _).symm
  have hf2 : ∑ t ∈ A, f2 t = B.card := by
    rw [← hf1]
    refine Finset.sum_bij (fun t _ => (t.2.1, t.2.2, t.1)) ?_ ?_ ?_ ?_
    · intro t ht
      simp only [A, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at ht ⊢
      exact ⟨ht.2.1, ht.2.2.symm, ht.1.symm⟩
    · rintro ⟨a1, b1, c1⟩ _ ⟨a2, b2, c2⟩ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2.2 (Prod.ext h.1 h.2.1)
    · rintro ⟨a, b, c⟩ ht
      simp only [A, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at ht
      refine ⟨(c, a, b), ?_, rfl⟩
      simp only [A, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      exact ⟨ht.2.2.symm, ht.1, ht.2.1.symm⟩
    · intro t _
      rfl
  have hf3 : ∑ t ∈ A, f3 t = B.card := by
    rw [← hf1]
    refine Finset.sum_bij (fun t _ => (t.2.2, t.1, t.2.1)) ?_ ?_ ?_ ?_
    · intro t ht
      simp only [A, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at ht ⊢
      exact ⟨ht.2.2.symm, ht.1, ht.2.1.symm⟩
    · rintro ⟨a1, b1, c1⟩ _ ⟨a2, b2, c2⟩ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2.1 (Prod.ext h.2.2 h.1)
    · rintro ⟨a, b, c⟩ ht
      simp only [A, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at ht
      refine ⟨(b, c, a), ?_, rfl⟩
      simp only [A, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      exact ⟨ht.2.1, ht.2.2.symm, ht.1.symm⟩
    · intro t _
      rfl
  have hsum3 : ∑ t ∈ A, (f1 t + f2 t + f3 t) = 2 * (A.card - M.card) := by
    have hpt : ∀ t ∈ A, f1 t + f2 t + f3 t = if t ∈ M then 0 else 2 := by
      intro t ht
      simp only [f1, f2, f3, M, Finset.mem_filter, ht, true_and]
      rw [Sym2.eq_swap (a := t.2.1) (b := t.1),
        Sym2.eq_swap (a := t.2.2) (b := t.1),
        Sym2.eq_swap (a := t.2.2) (b := t.2.1)]
      generalize C s(t.1, t.2.1) = c1
      generalize C s(t.2.1, t.2.2) = c2
      generalize C s(t.1, t.2.2) = c3
      fin_cases c1 <;> fin_cases c2 <;> fin_cases c3 <;> decide
    rw [Finset.sum_congr rfl hpt]
    have hsplit : ∑ t ∈ A, (if t ∈ M then 0 else 2) = 2 * (A.filter (fun t => t ∉ M)).card := by
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hsplit]
    have hMsub : M ⊆ A := Finset.filter_subset _ _
    have hfilt : A.filter (fun t => t ∉ M) = A \ M := by
      ext t; simp [Finset.mem_sdiff]
    rw [hfilt, Finset.card_sdiff_of_subset hMsub]
  have hMcard : 12 ≤ M.card := by
    have h3B : 3 * B.card = 2 * (A.card - M.card) := by
      rw [← hsum3, Finset.sum_add_distrib, Finset.sum_add_distrib, hf1, hf2, hf3]
      ring
    have hMle : M.card ≤ A.card := Finset.card_le_card (Finset.filter_subset _ _)
    omega
  -- Extract two distinct monochromatic triangles
  have hMne : M.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨⟨a1, b1, c1⟩, h1⟩ := hMne
  let T1 : Finset (V × V × V) :=
    {(a1, b1, c1), (a1, c1, b1), (b1, a1, c1), (b1, c1, a1), (c1, a1, b1), (c1, b1, a1)}
  have hT1_card : T1.card ≤ 6 := by
    refine le_trans (Finset.card_insert_le _ _) ?_
    refine le_trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) ?_
    refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1) ?_
    refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
      (Finset.card_insert_le _ _) 1) 1) 1) ?_
    refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1) 1) 1) ?_
    simp
  have hex2 : ∃ t2 ∈ M, t2 ∉ T1 := by
    by_contra hall
    push Not at hall
    have hsub : M ⊆ T1 := fun t ht => hall t ht
    have := Finset.card_le_card hsub
    omega
  obtain ⟨⟨a2, b2, c2⟩, h2, h2not⟩ := hex2
  have h1A : a1 ≠ b1 ∧ b1 ≠ c1 ∧ a1 ≠ c1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
  have h1col : C s(a1, b1) = C s(b1, c1) ∧ C s(a1, b1) = C s(a1, c1) := (Finset.mem_filter.mp h1).2
  have h2A : a2 ≠ b2 ∧ b2 ≠ c2 ∧ a2 ≠ c2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
  have h2col : C s(a2, b2) = C s(b2, c2) ∧ C s(a2, b2) = C s(a2, c2) := (Finset.mem_filter.mp h2).2
  -- Some vertex w of (a2, b2, c2) lies outside {a1, b1, c1}
  have hex_w : ∃ w p q : V,
      w ∉ ({a1, b1, c1} : Finset V) ∧
      w ≠ p ∧ p ≠ q ∧ w ≠ q ∧
      C s(w, p) = C s(p, q) ∧ C s(w, p) = C s(w, q) := by
    by_cases ha : a2 ∉ ({a1, b1, c1} : Finset V)
    · exact ⟨a2, b2, c2, ha, h2A.1, h2A.2.1, h2A.2.2, h2col.1, h2col.2⟩
    · by_cases hb : b2 ∉ ({a1, b1, c1} : Finset V)
      · exact ⟨b2, a2, c2, hb, h2A.1.symm, h2A.2.2, h2A.2.1,
          by simpa [Sym2.eq_swap] using h2col.2, by simpa [Sym2.eq_swap] using h2col.1⟩
      · by_cases hc : c2 ∉ ({a1, b1, c1} : Finset V)
        · exact ⟨c2, a2, b2, hc, h2A.2.2.symm, h2A.1, h2A.2.1.symm,
            by simpa [Sym2.eq_swap] using h2col.2.symm,
            by simpa [Sym2.eq_swap] using h2col.2.symm.trans h2col.1⟩
        · exfalso
          push Not at ha hb hc
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
          apply h2not
          simp only [T1, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
            rcases hc with rfl | rfl | rfl <;> simp_all
  obtain ⟨w, p, q, hw, hwp, hpq, hwq, hwcol1, hwcol2⟩ := hex_w
  have hwa : w ≠ a1 := fun h => hw (by simp [h])
  have hwb : w ≠ b1 := fun h => hw (by simp [h])
  have hwc : w ≠ c1 := fun h => hw (by simp [h])
  let Ecov : Finset (Sym2 V) := {s(a1, b1), s(b1, c1), s(a1, c1), s(w, p), s(w, q)}
  have hEcov_card : Ecov.card = 5 := by
    have h12 : s(a1, b1) ≠ s(b1, c1) := sym2_ne_left h1A.1 h1A.2.2
    have h13 : s(a1, b1) ≠ s(a1, c1) := sym2_ne_same_left h1A.2.1
    have h14 : s(a1, b1) ≠ s(w, p) := (sym2_ne_left hwa hwb).symm
    have h15 : s(a1, b1) ≠ s(w, q) := (sym2_ne_left hwa hwb).symm
    have h23 : s(b1, c1) ≠ s(a1, c1) := sym2_ne_left h1A.1.symm h1A.2.1
    have h24 : s(b1, c1) ≠ s(w, p) := (sym2_ne_left hwb hwc).symm
    have h25 : s(b1, c1) ≠ s(w, q) := (sym2_ne_left hwb hwc).symm
    have h34 : s(a1, c1) ≠ s(w, p) := (sym2_ne_left hwa hwc).symm
    have h35 : s(a1, c1) ≠ s(w, q) := (sym2_ne_left hwa hwc).symm
    have h45 : s(w, p) ≠ s(w, q) := sym2_ne_same_left hpq
    simp [Ecov, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45]
  have hEcov_top : Ecov ⊆ (⊤ : SimpleGraph V).edgeFinset := by
    intro e he
    simp only [Ecov, Finset.mem_insert, Finset.mem_singleton] at he
    rw [SimpleGraph.mem_edgeFinset]
    rcases he with rfl | rfl | rfl | rfl | rfl <;> simp [h1A.1, h1A.2.1, h1A.2.2, hwp, hwq]
  have hdisj : Disjoint (uncoveredGraph C).edgeFinset Ecov := by
    rw [Finset.disjoint_right]
    intro e he hmem
    rw [SimpleGraph.mem_edgeFinset] at hmem
    simp only [Ecov, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl
    · exact hmem.2 ⟨c1, h1A.2.2.symm, h1A.2.1.symm, h1col.2.symm, h1col.1.symm⟩
    · exact hmem.2 ⟨a1, h1A.1, h1A.2.2, by simpa [Sym2.eq_swap] using h1col.1,
        by simpa [Sym2.eq_swap] using h1col.2.symm.trans h1col.1⟩
    · exact hmem.2 ⟨b1, h1A.1.symm, h1A.2.1, h1col.2,
        by simpa [Sym2.eq_swap] using h1col.1.symm.trans h1col.2⟩
    · exact hmem.2 ⟨q, hwq.symm, hpq.symm, hwcol2.symm, hwcol1.symm⟩
    · exact hmem.2 ⟨p, hwp.symm, hpq, hwcol2,
        by simpa [Sym2.eq_swap] using hwcol1.symm.trans hwcol2⟩
  have hunion : (uncoveredGraph C).edgeFinset ∪ Ecov ⊆ (⊤ : SimpleGraph V).edgeFinset :=
    Finset.union_subset (SimpleGraph.edgeFinset_mono le_top) hEcov_top
  have hle := Finset.card_le_card hunion
  rw [Finset.card_union_of_disjoint hdisj, hEcov_card, card_top_edgeFinset, hcard] at hle
  have h62 : (6 : ℕ).choose 2 = 15 := by decide
  omega

/-- Reorient any triangle in `uncoveredGraph C` so that `s(a, b)` and `s(a, c)` share one colour
and `s(b, c)` has the opposite colour. -/
private lemma triangle_reorient {V : Type*} (C : Sym2 V → Fin 2)
    {x y z : V} (hxy : (uncoveredGraph C).Adj x y)
    (hyz : (uncoveredGraph C).Adj y z) (hxz : (uncoveredGraph C).Adj x z) :
    ∃ a b c : V, ∃ col col' : Fin 2,
      col ≠ col' ∧
      (uncoveredGraph C).Adj a b ∧ (uncoveredGraph C).Adj a c ∧ (uncoveredGraph C).Adj b c ∧
      C s(a, b) = col ∧ C s(a, c) = col ∧ C s(b, c) = col' := by
  have hnotmono : ¬(C s(x, z) = C s(x, y) ∧ C s(y, z) = C s(x, y)) := fun h =>
    hxy.2 ⟨z, hxz.1.symm, hyz.1.symm, h.1, h.2⟩
  by_cases h1 : C s(x, y) = C s(x, z)
  · refine ⟨x, y, z, C s(x, y), C s(y, z), ?_, hxy, hxz, hyz, rfl, h1.symm, rfl⟩
    intro heq
    exact hnotmono ⟨h1.symm, heq.symm⟩
  · by_cases h2 : C s(x, y) = C s(y, z)
    · refine ⟨y, x, z, C s(x, y), C s(x, z), h1, hxy.symm, hyz, hxz,
        by rw [Sym2.eq_swap], h2.symm, rfl⟩
    · have h3 : C s(x, z) = C s(y, z) := by
        generalize C s(x, y) = c1 at h1 h2
        generalize C s(x, z) = c2 at h1
        generalize C s(y, z) = c3 at h2
        fin_cases c1 <;> fin_cases c2 <;> fin_cases c3 <;> simp_all
      refine ⟨z, x, y, C s(x, z), C s(x, y), Ne.symm h1, hxz.symm, hyz.symm, hxy,
        by rw [Sym2.eq_swap], by rw [Sym2.eq_swap, h3], rfl⟩

/-- Every vertex `v ∉ {a, b, c}` has colour `col'` to the apex `a`. -/
private lemma apex_opp_color {V : Type*} (C : Sym2 V → Fin 2)
    {a b c : V} {col col' : Fin 2} (hne : col ≠ col')
    (hab : (uncoveredGraph C).Adj a b) (hac : (uncoveredGraph C).Adj a c)
    (hbc : (uncoveredGraph C).Adj b c)
    (hCab : C s(a, b) = col) (hCac : C s(a, c) = col) (hCbc : C s(b, c) = col')
    {v : V} (hva : v ≠ a) (hvb : v ≠ b) (hvc : v ≠ c) :
    C s(a, v) = col' := by
  rcases fin2_ne_cases hne (x := C s(a, v)) with hv0 | hv1
  · exfalso
    have hbv : C s(b, v) = col' := by
      rcases fin2_ne_cases hne (x := C s(b, v)) with h | h
      · exact absurd ⟨v, hva, hvb, by rw [hv0, hCab], by rw [h, hCab]⟩ hab.2
      · exact h
    have hcv : C s(c, v) = col' := by
      rcases fin2_ne_cases hne (x := C s(c, v)) with h | h
      · exact absurd ⟨v, hva, hvc, by rw [hv0, hCac], by rw [h, hCac]⟩ hac.2
      · exact h
    exact hbc.2 ⟨v, hvb, hvc, by rw [hbv, hCbc], by rw [hcv, hCbc]⟩
  · exact hv1

/-- Every vertex `u ∈ W_0` has colour `col` to every other vertex of `W = V \ {a, b, c}`. -/
private lemma w0_same_color {V : Type*} (C : Sym2 V → Fin 2)
    {a b c : V} {col col' : Fin 2} (hne : col ≠ col')
    (hab : (uncoveredGraph C).Adj a b) (hac : (uncoveredGraph C).Adj a c)
    (hbc : (uncoveredGraph C).Adj b c)
    (hCab : C s(a, b) = col) (hCac : C s(a, c) = col) (hCbc : C s(b, c) = col')
    {u v : V} (hua : u ≠ a) (hub : u ≠ b) (huc : u ≠ c)
    (hva : v ≠ a) (hvb : v ≠ b) (hvc : v ≠ c)
    (hvu : v ≠ u) (hau : (uncoveredGraph C).Adj a u) :
    C s(u, v) = col := by
  have hCau := apex_opp_color C hne hab hac hbc hCab hCac hCbc hua hub huc
  have hCav := apex_opp_color C hne hab hac hbc hCab hCac hCbc hva hvb hvc
  rcases fin2_ne_cases hne (x := C s(u, v)) with h0 | h1
  · exact h0
  · exfalso
    exact hau.2 ⟨v, hva, hvu, by rw [hCav, hCau], by rw [h1, hCau]⟩

/-- When `|W_0| ≥ 2` and `|V| ≥ 6`, every vertex in `W_0` has no `U`-neighbours in `W`. -/
private lemma w0_not_adj_in_W {V : Type*} [Fintype V] [DecidableEq V]
    (C : Sym2 V → Fin 2) [DecidableRel (uncoveredGraph C).Adj]
    {a b c : V} {col col' : Fin 2} (hne : col ≠ col')
    (hab : (uncoveredGraph C).Adj a b) (hac : (uncoveredGraph C).Adj a c)
    (hbc : (uncoveredGraph C).Adj b c)
    (hCab : C s(a, b) = col) (hCac : C s(a, c) = col) (hCbc : C s(b, c) = col')
    (hcard : 6 ≤ Fintype.card V)
    (hW0 : 2 ≤ ((Finset.univ.filter fun v : V => v ≠ a ∧ v ≠ b ∧ v ≠ c).filter
      fun v => (uncoveredGraph C).Adj a v).card) :
    let W := Finset.univ.filter fun v : V => v ≠ a ∧ v ≠ b ∧ v ≠ c
    let W0 := W.filter fun v => (uncoveredGraph C).Adj a v
    ∀ u ∈ W0, ∀ v ∈ W, ¬ (uncoveredGraph C).Adj u v := by
  intro W W0 u hu v hv huv
  have huW : u ∈ W := (Finset.mem_filter.mp hu).1
  have hau : (uncoveredGraph C).Adj a u := (Finset.mem_filter.mp hu).2
  have hu_ne : u ≠ a ∧ u ≠ b ∧ u ≠ c := (Finset.mem_filter.mp huW).2
  have hv_ne : v ≠ a ∧ v ≠ b ∧ v ≠ c := (Finset.mem_filter.mp hv).2
  have hvu : v ≠ u := huv.1.symm
  have hCuv : C s(u, v) = col :=
    w0_same_color C hne hab hac hbc hCab hCac hCbc hu_ne.1 hu_ne.2.1 hu_ne.2.2
      hv_ne.1 hv_ne.2.1 hv_ne.2.2 hvu hau
  by_cases hv0 : v ∈ W0
  · have hav : (uncoveredGraph C).Adj a v := (Finset.mem_filter.mp hv0).2
    have hWcard : 3 ≤ W.card := by
      have hsub : Finset.univ \ ({a, b, c} : Finset V) ⊆ W := by
        intro x hx
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
          Finset.mem_singleton, true_and, not_or] at hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx.1, hx.2.1, hx.2.2⟩
      have hle := Finset.card_le_card hsub
      have hsdiff : (Finset.univ \ ({a, b, c} : Finset V)).card ≥ Fintype.card V - 3 := by
        have h1 := Finset.le_card_sdiff ({a, b, c} : Finset V) Finset.univ
        have h2 : ({a, b, c} : Finset V).card ≤ 3 :=
          le_trans (Finset.card_insert_le _ _)
            (Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _) (by simp)) 1)
        rw [Finset.card_univ] at h1
        omega
      omega
    have hexw : ((W.erase u).erase v).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hvu, hv⟩),
        Finset.card_erase_of_mem huW]
      omega
    obtain ⟨w, hw⟩ := hexw
    have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
    have hwu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
    have hwW : w ∈ W := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).2
    have hw_ne : w ≠ a ∧ w ≠ b ∧ w ≠ c := (Finset.mem_filter.mp hwW).2
    have hCuw := w0_same_color C hne hab hac hbc hCab hCac hCbc hu_ne.1 hu_ne.2.1 hu_ne.2.2
      hw_ne.1 hw_ne.2.1 hw_ne.2.2 hwu hau
    have hCvw := w0_same_color C hne hab hac hbc hCab hCac hCbc hv_ne.1 hv_ne.2.1 hv_ne.2.2
      hw_ne.1 hw_ne.2.1 hw_ne.2.2 hwv hav
    exact huv.2 ⟨w, hwu, hwv, by rw [hCuw, hCuv], by rw [hCvw, hCuv]⟩
  · have hW0' : 2 ≤ W0.card := hW0
    have hexw : (W0.erase u).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hu]
      omega
    obtain ⟨w, hw⟩ := hexw
    have hwu : w ≠ u := (Finset.mem_erase.mp hw).1
    have hw0 : w ∈ W0 := (Finset.mem_erase.mp hw).2
    have hwv : w ≠ v := fun h => hv0 (h ▸ hw0)
    have hwW : w ∈ W := (Finset.mem_filter.mp hw0).1
    have haw : (uncoveredGraph C).Adj a w := (Finset.mem_filter.mp hw0).2
    have hw_ne : w ≠ a ∧ w ≠ b ∧ w ≠ c := (Finset.mem_filter.mp hwW).2
    have hCuw := w0_same_color C hne hab hac hbc hCab hCac hCbc hu_ne.1 hu_ne.2.1 hu_ne.2.2
      hw_ne.1 hw_ne.2.1 hw_ne.2.2 hwu hau
    have hCwv := w0_same_color C hne hab hac hbc hCab hCac hCbc hw_ne.1 hw_ne.2.1 hw_ne.2.2
      hv_ne.1 hv_ne.2.1 hv_ne.2.2 hwv.symm haw
    exact huv.2 ⟨w, hwu, hwv, by rw [hCuw, hCuv], by rw [Sym2.eq_swap, hCwv, hCuv]⟩

/-- Magic lemma: if `|V| ≥ 6` and `uncoveredGraph C` contains a triangle, then some vertex has
uncovered degree at most `3`. -/
private lemma exists_deg_le_three_of_triangle {V : Type*} [Fintype V] [DecidableEq V]
    (hcard : 6 ≤ Fintype.card V) (C : Sym2 V → Fin 2)
    {x y z : V} (hxy : (uncoveredGraph C).Adj x y)
    (hyz : (uncoveredGraph C).Adj y z) (hxz : (uncoveredGraph C).Adj x z) :
    letI := Classical.decRel (uncoveredGraph C).Adj
    ∃ v : V, (uncoveredGraph C).degree v ≤ 3 := by
  classical
  obtain ⟨a, b, c, col, col', hne, hab, hac, hbc, hCab, hCac, hCbc⟩ :=
    triangle_reorient C hxy hyz hxz
  let W := Finset.univ.filter fun v : V => v ≠ a ∧ v ≠ b ∧ v ≠ c
  let W0 := W.filter fun v => (uncoveredGraph C).Adj a v
  by_cases hW0 : W0.card ≤ 1
  · refine ⟨a, ?_⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hsub : (uncoveredGraph C).neighborFinset a ⊆ ({b, c} : Finset V) ∪ W0 := by
      intro v hv
      rw [SimpleGraph.mem_neighborFinset] at hv
      by_cases hvb : v = b
      · simp [hvb]
      · by_cases hvc : v = c
        · simp [hvc]
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv.1.symm, hvb, hvc⟩, hv⟩)
    calc ((uncoveredGraph C).neighborFinset a).card
        ≤ (({b, c} : Finset V) ∪ W0).card := Finset.card_le_card hsub
      _ ≤ ({b, c} : Finset V).card + W0.card := Finset.card_union_le _ _
      _ ≤ 2 + 1 := Nat.add_le_add (le_trans (Finset.card_insert_le _ _) (by simp)) hW0
      _ = 3 := rfl
  · have hW0_ge2 : 2 ≤ W0.card := by omega
    have hnoW := w0_not_adj_in_W C hne hab hac hbc hCab hCac hCbc hcard hW0_ge2
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < W0.card)
    refine ⟨u, ?_⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hsub : (uncoveredGraph C).neighborFinset u ⊆ ({a, b, c} : Finset V) := by
      intro v hv
      rw [SimpleGraph.mem_neighborFinset] at hv
      by_contra hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      exact hnoW u hu v (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hnot.1, hnot.2.1, hnot.2.2⟩) hv
    calc ((uncoveredGraph C).neighborFinset u).card
        ≤ ({a, b, c} : Finset V).card := Finset.card_le_card hsub
      _ ≤ 3 := le_trans (Finset.card_insert_le _ _)
          (Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _) (by simp)) 1)

/-- Helper for the `n = 7, |W_0| = 1` case: produces 6 distinct covered edges not incident to `a`. -/
private lemma six_covered_edges_w0_one {V : Type*} [Fintype V] [DecidableEq V]
    (C : Sym2 V → Fin 2)
    {a p u w1 w2 w3 : V} {col col' : Fin 2} (hne : col ≠ col')
    (hpa : p ≠ a) (hua : u ≠ a) (hw1a : w1 ≠ a) (hw2a : w2 ≠ a) (hw3a : w3 ≠ a)
    (hup : u ≠ p) (hw1p : w1 ≠ p) (hw2p : w2 ≠ p) (hw3p : w3 ≠ p)
    (hw1u : w1 ≠ u) (hw2u : w2 ≠ u) (hw3u : w3 ≠ u)
    (hw12 : w1 ≠ w2) (hw23 : w2 ≠ w3) (hw13 : w1 ≠ w3)
    (hCaw1 : C s(a, w1) = col') (hCaw2 : C s(a, w2) = col') (hCaw3 : C s(a, w3) = col')
    (hCuw1 : C s(u, w1) = col) (hCuw2 : C s(u, w2) = col) (hCuw3 : C s(u, w3) = col)
    (hCup : C s(u, p) = col)
    (hCw12 : C s(w1, w2) = col') (hCw23 : C s(w2, w3) = col') :
    letI := Classical.decRel (uncoveredGraph C).Adj
    ∃ S : Finset (Sym2 V), S.card = 6 ∧
      (∀ e ∈ S, e ∈ (⊤ : SimpleGraph V).edgeFinset ∧ a ∉ e ∧ e ∉ (uncoveredGraph C).edgeFinset) := by
  classical
  have hcov : ∀ {x y z : V}, x ≠ y → z ≠ x → z ≠ y →
      C s(x, z) = C s(x, y) → C s(y, z) = C s(x, y) →
      s(x, y) ∉ (uncoveredGraph C).edgeFinset := by
    intro x y z _ hzx hzy h1 h2 hmem
    rw [SimpleGraph.mem_edgeFinset] at hmem
    exact hmem.2 ⟨z, hzx, hzy, h1, h2⟩
  have hcov_w12 : s(w1, w2) ∉ (uncoveredGraph C).edgeFinset :=
    hcov hw12 hw1a.symm hw2a.symm (by rw [Sym2.eq_swap, hCaw1, hCw12])
      (by rw [Sym2.eq_swap, hCaw2, hCw12])
  have hcov_w23 : s(w2, w3) ∉ (uncoveredGraph C).edgeFinset :=
    hcov hw23 hw2a.symm hw3a.symm (by rw [Sym2.eq_swap, hCaw2, hCw23])
      (by rw [Sym2.eq_swap, hCaw3, hCw23])
  have h12_23 : s(w1, w2) ≠ s(w2, w3) := sym2_ne_left hw12 hw13
  have h12_13 : s(w1, w2) ≠ s(w1, w3) := sym2_ne_same_left hw23
  have h23_13 : s(w2, w3) ≠ s(w1, w3) := sym2_ne_left hw12.symm hw23
  rcases fin2_ne_cases hne (x := C s(w1, w3)) with hCw13_0 | hCw13_1
  · -- Subcase A: C s(w1, w3) = col; {u, w1, w3} is a col-triangle
    have hcov_w13 : s(w1, w3) ∉ (uncoveredGraph C).edgeFinset :=
      hcov hw13 hw1u.symm hw3u.symm (by rw [Sym2.eq_swap, hCuw1, hCw13_0])
        (by rw [Sym2.eq_swap, hCuw3, hCw13_0])
    have hcov_uw1 : s(u, w1) ∉ (uncoveredGraph C).edgeFinset :=
      hcov hw1u.symm hw3u hw13.symm (by rw [hCuw3, hCuw1]) (by rw [hCw13_0, hCuw1])
    have hcov_uw3 : s(u, w3) ∉ (uncoveredGraph C).edgeFinset :=
      hcov hw3u.symm hw1u hw13 (by rw [hCuw1, hCuw3]) (by rw [Sym2.eq_swap, hCw13_0, hCuw3])
    have hpack5 : ∀ {x y : V}, x ≠ y → x ≠ a → y ≠ a →
        (x = p ∨ y = p) → s(x, y) ∉ (uncoveredGraph C).edgeFinset →
        ∃ S : Finset (Sym2 V), S.card = 6 ∧
          (∀ e ∈ S, e ∈ (⊤ : SimpleGraph V).edgeFinset ∧ a ∉ e ∧ e ∉ (uncoveredGraph C).edgeFinset) := by
      intro x y hxy hxa hya hp hcovxy
      have hne_p : ∀ {c d : V}, c ≠ p → d ≠ p → s(c, d) ≠ s(x, y) := by
        intro c d hcp hdp
        rcases hp with rfl | rfl
        · exact (sym2_ne_left hcp.symm hdp.symm).symm
        · exact (sym2_ne_right hcp.symm hdp.symm).symm
      refine ⟨{s(w1, w2), s(w2, w3), s(w1, w3), s(u, w1), s(u, w3), s(x, y)}, ?_, ?_⟩
      · exact card_finset_six h12_23 h12_13
          (sym2_ne_left hw1u.symm hw2u.symm).symm (sym2_ne_left hw1u.symm hw2u.symm).symm
          (hne_p hw1p hw2p)
          h23_13 (sym2_ne_left hw2u.symm hw3u.symm).symm (sym2_ne_left hw2u.symm hw3u.symm).symm
          (hne_p hw2p hw3p)
          (sym2_ne_left hw1u.symm hw3u.symm).symm (sym2_ne_left hw1u.symm hw3u.symm).symm
          (hne_p hw1p hw3p)
          (sym2_ne_same_left hw13) (hne_p hup hw1p) (hne_p hup hw3p)
      · intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨by simp [hw12], by simp [hw1a.symm, hw2a.symm], hcov_w12⟩
        · exact ⟨by simp [hw23], by simp [hw2a.symm, hw3a.symm], hcov_w23⟩
        · exact ⟨by simp [hw13], by simp [hw1a.symm, hw3a.symm], hcov_w13⟩
        · exact ⟨by simp [hw1u.symm], by simp [hua.symm, hw1a.symm], hcov_uw1⟩
        · exact ⟨by simp [hw3u.symm], by simp [hua.symm, hw3a.symm], hcov_uw3⟩
        · exact ⟨by simp [hxy], by simp [hxa.symm, hya.symm], hcovxy⟩
    rcases fin2_ne_cases hne (x := C s(p, w1)) with hCpw1 | hCpw1
    · exact hpack5 hup hua hpa (Or.inr rfl)
        (hcov hup hw1u hw1p (by rw [hCuw1, hCup]) (by rw [hCpw1, hCup]))
    · rcases fin2_ne_cases hne (x := C s(p, w2)) with hCpw2 | hCpw2
      · exact hpack5 hup hua hpa (Or.inr rfl)
          (hcov hup hw2u hw2p (by rw [hCuw2, hCup]) (by rw [hCpw2, hCup]))
      · exact hpack5 hw1p.symm hpa hw1a (Or.inl rfl)
          (hcov hw1p.symm hw2p hw12.symm (by rw [hCpw2, hCpw1]) (by rw [hCw12, hCpw1]))
  · -- Subcase B: C s(w1, w3) = col'; all 3 edges in {w1, w2, w3} are covered by a
    have hcov_w13 : s(w1, w3) ∉ (uncoveredGraph C).edgeFinset :=
      hcov hw13 hw1a.symm hw3a.symm (by rw [Sym2.eq_swap, hCaw1, hCw13_1])
        (by rw [Sym2.eq_swap, hCaw3, hCw13_1])
    have htri_col : ∀ {w : V}, w ∈ ({w1, w2, w3} : Finset V) → C s(p, w) = col →
        ∃ S : Finset (Sym2 V), S.card = 6 ∧
          (∀ e ∈ S, e ∈ (⊤ : SimpleGraph V).edgeFinset ∧ a ∉ e ∧ e ∉ (uncoveredGraph C).edgeFinset) := by
      intro w hw hCpw
      have hwa : w ≠ a := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;> assumption
      have hwp : w ≠ p := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;> assumption
      have hwu : w ≠ u := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;> assumption
      have hCuw : C s(u, w) = col := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;> assumption
      have hcov_up : s(u, p) ∉ (uncoveredGraph C).edgeFinset :=
        hcov hup hwu hwp (by rw [hCuw, hCup]) (by rw [hCpw, hCup])
      have hcov_pw : s(p, w) ∉ (uncoveredGraph C).edgeFinset :=
        hcov hwp.symm hup hwu.symm (by rw [Sym2.eq_swap, hCup, hCpw])
          (by rw [Sym2.eq_swap, hCuw, hCpw])
      have hcov_uw : s(u, w) ∉ (uncoveredGraph C).edgeFinset :=
        hcov hwu.symm hup.symm hwp.symm (by rw [hCup, hCuw])
          (by rw [Sym2.eq_swap, hCpw, hCuw])
      refine ⟨{s(w1, w2), s(w2, w3), s(w1, w3), s(u, p), s(p, w), s(u, w)}, ?_, ?_⟩
      · exact card_finset_six h12_23 h12_13
          (sym2_ne_left hw1u.symm hw2u.symm).symm (sym2_ne_left hw1p.symm hw2p.symm).symm
          (sym2_ne_left hw1u.symm hw2u.symm).symm
          h23_13 (sym2_ne_left hw2u.symm hw3u.symm).symm (sym2_ne_left hw2p.symm hw3p.symm).symm
          (sym2_ne_left hw2u.symm hw3u.symm).symm
          (sym2_ne_left hw1u.symm hw3u.symm).symm (sym2_ne_left hw1p.symm hw3p.symm).symm
          (sym2_ne_left hw1u.symm hw3u.symm).symm
          (sym2_ne_left hup hwu.symm) (sym2_ne_same_left hwp.symm) (sym2_ne_left hup.symm hwp.symm)
      · intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨by simp [hw12], by simp [hw1a.symm, hw2a.symm], hcov_w12⟩
        · exact ⟨by simp [hw23], by simp [hw2a.symm, hw3a.symm], hcov_w23⟩
        · exact ⟨by simp [hw13], by simp [hw1a.symm, hw3a.symm], hcov_w13⟩
        · exact ⟨by simp [hup], by simp [hua.symm, hpa.symm], hcov_up⟩
        · exact ⟨by simp [hwp.symm], by simp [hpa.symm, hwa.symm], hcov_pw⟩
        · exact ⟨by simp [hwu.symm], by simp [hua.symm, hwa.symm], hcov_uw⟩
    rcases fin2_ne_cases hne (x := C s(p, w1)) with h1 | h1
    · exact htri_col (by simp) h1
    · rcases fin2_ne_cases hne (x := C s(p, w2)) with h2 | h2
      · exact htri_col (by simp) h2
      · rcases fin2_ne_cases hne (x := C s(p, w3)) with h3 | h3
        · exact htri_col (by simp) h3
        · -- All three edges s(p, w_i) have colour col', covered by {p, w1, w2, w3}
          have hcov_pw1 : s(p, w1) ∉ (uncoveredGraph C).edgeFinset :=
            hcov hw1p.symm hw2p hw12.symm (by rw [h2, h1]) (by rw [hCw12, h1])
          have hcov_pw2 : s(p, w2) ∉ (uncoveredGraph C).edgeFinset :=
            hcov hw2p.symm hw1p hw12 (by rw [h1, h2]) (by rw [Sym2.eq_swap, hCw12, h2])
          have hcov_pw3 : s(p, w3) ∉ (uncoveredGraph C).edgeFinset :=
            hcov hw3p.symm hw2p hw23 (by rw [h2, h3]) (by rw [Sym2.eq_swap, hCw23, h3])
          refine ⟨{s(w1, w2), s(w2, w3), s(w1, w3), s(p, w1), s(p, w2), s(p, w3)}, ?_, ?_⟩
          · exact card_finset_six h12_23 h12_13
              (sym2_ne_left hw1p.symm hw2p.symm).symm (sym2_ne_left hw1p.symm hw2p.symm).symm
              (sym2_ne_left hw1p.symm hw2p.symm).symm
              h23_13 (sym2_ne_left hw2p.symm hw3p.symm).symm (sym2_ne_left hw2p.symm hw3p.symm).symm
              (sym2_ne_left hw2p.symm hw3p.symm).symm
              (sym2_ne_left hw1p.symm hw3p.symm).symm (sym2_ne_left hw1p.symm hw3p.symm).symm
              (sym2_ne_left hw1p.symm hw3p.symm).symm
              (sym2_ne_same_left hw12) (sym2_ne_same_left hw13) (sym2_ne_same_left hw23)
          · intro e he
            simp only [Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨by simp [hw12], by simp [hw1a.symm, hw2a.symm], hcov_w12⟩
            · exact ⟨by simp [hw23], by simp [hw2a.symm, hw3a.symm], hcov_w23⟩
            · exact ⟨by simp [hw13], by simp [hw1a.symm, hw3a.symm], hcov_w13⟩
            · exact ⟨by simp [hw1p.symm], by simp [hpa.symm, hw1a.symm], hcov_pw1⟩
            · exact ⟨by simp [hw2p.symm], by simp [hpa.symm, hw2a.symm], hcov_pw2⟩
            · exact ⟨by simp [hw3p.symm], by simp [hpa.symm, hw3a.symm], hcov_pw3⟩

/-- Base case `n = 7`: every 2-colouring of `K_7` leaves at most `12 = ⌊7²/4⌋` uncovered edges. -/
private lemma uncovered_card_eq_seven {V : Type*} [Fintype V] [DecidableEq V]
    (hcard : Fintype.card V = 7) (C : Sym2 V → Fin 2) :
    letI := Classical.decRel (uncoveredGraph C).Adj
    (uncoveredGraph C).edgeFinset.card ≤ 12 := by
  classical
  by_cases htf : ∀ a b c : V,
      (uncoveredGraph C).Adj a b → (uncoveredGraph C).Adj b c → ¬ (uncoveredGraph C).Adj a c
  · have h := mantel_bound (uncoveredGraph C) htf
    rw [hcard] at h
    exact h
  · push Not at htf
    obtain ⟨x, y, z, hxy, hyz, hxz⟩ := htf
    obtain ⟨a, b, c, col, col', hne, hab, hac, hbc, hCab, hCac, hCbc⟩ :=
      triangle_reorient C hxy hyz hxz
    let W := Finset.univ.filter fun v : V => v ≠ a ∧ v ≠ b ∧ v ≠ c
    let W0 := W.filter fun v => (uncoveredGraph C).Adj a v
    have hWcard : W.card = 4 := by
      have hWeq : W = Finset.univ \ ({a, b, c} : Finset V) := by
        ext v
        simp [W, not_or]
      have h3 : ({a, b, c} : Finset V).card = 3 := by
        have h1 : a ∉ ({b, c} : Finset V) := by simp [hab.1, hac.1]
        have h2 : b ∉ ({c} : Finset V) := by simp [hbc.1]
        simp [h1, h2]
      rw [hWeq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard, h3]
    have hdel_le : ∀ v : V, (uncoveredGraph C).degree v ≤ 2 →
        (uncoveredGraph C).edgeFinset.card ≤ 12 := by
      intro v hv
      have hdel := uncovered_delete_vertex C v
      dsimp only at hdel
      have h6 : Fintype.card {w : V // w ≠ v} = 6 := by
        rw [Fintype.card_subtype_compl, hcard, Fintype.card_subtype_eq]
      have hsub := uncovered_card_eq_six h6 (fun e => C (e.map Subtype.val))
      omega
    by_cases hW0_0 : W0.card = 0
    · apply hdel_le a
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hsub : (uncoveredGraph C).neighborFinset a ⊆ ({b, c} : Finset V) := by
        intro v hv
        rw [SimpleGraph.mem_neighborFinset] at hv
        by_contra hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        have hvW0 : v ∈ W0 := Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv.1.symm, hnot.1, hnot.2⟩, hv⟩
        have := Finset.card_pos.mpr ⟨v, hvW0⟩
        omega
      calc ((uncoveredGraph C).neighborFinset a).card
          ≤ ({b, c} : Finset V).card := Finset.card_le_card hsub
        _ ≤ 2 := le_trans (Finset.card_insert_le _ _) (by simp)
    · by_cases hW0_2 : 2 ≤ W0.card
      · -- Show some u ∈ W0 has degree ≤ 2
        have hnoW := w0_not_adj_in_W C hne hab hac hbc hCab hCac hCbc (by omega) hW0_2
        have hdeg_sub : ∀ u ∈ W0, (uncoveredGraph C).neighborFinset u ⊆ ({a, b, c} : Finset V) := by
          intro u hu v hv
          rw [SimpleGraph.mem_neighborFinset] at hv
          by_contra hnot
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          exact hnoW u hu v
            (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hnot.1, hnot.2.1, hnot.2.2⟩) hv
        obtain ⟨u1, hu1, u2, hu2, hu12⟩ := Finset.one_lt_card.mp (by omega : 1 < W0.card)
        by_cases hd1 : (uncoveredGraph C).degree u1 ≤ 2
        · exact hdel_le u1 hd1
        · by_cases hd2 : (uncoveredGraph C).degree u2 ≤ 2
          · exact hdel_le u2 hd2
          · exfalso
            have hall_adj : ∀ u ∈ W0, ¬ (uncoveredGraph C).degree u ≤ 2 →
                (uncoveredGraph C).Adj u b ∧ (uncoveredGraph C).Adj u c := by
              intro u hu hdeg
              have hcard3 : ({a, b, c} : Finset V).card = 3 := by
                have h1 : a ∉ ({b, c} : Finset V) := by simp [hab.1, hac.1]
                have h2 : b ∉ ({c} : Finset V) := by simp [hbc.1]
                simp [h1, h2]
              have heq : (uncoveredGraph C).neighborFinset u = {a, b, c} := by
                refine Finset.eq_of_subset_of_card_le (hdeg_sub u hu) ?_
                rw [SimpleGraph.card_neighborFinset_eq_degree, hcard3]
                omega
              have hb' : b ∈ (uncoveredGraph C).neighborFinset u := by rw [heq]; simp
              have hc' : c ∈ (uncoveredGraph C).neighborFinset u := by rw [heq]; simp
              exact ⟨(SimpleGraph.mem_neighborFinset _ _ _).mp hb',
                (SimpleGraph.mem_neighborFinset _ _ _).mp hc'⟩
            obtain ⟨hu1b, hu1c⟩ := hall_adj u1 hu1 hd1
            obtain ⟨hu2b, hu2c⟩ := hall_adj u2 hu2 hd2
            have hu1W : u1 ∈ W := (Finset.mem_filter.mp hu1).1
            have hu2W : u2 ∈ W := (Finset.mem_filter.mp hu2).1
            have hau1 : (uncoveredGraph C).Adj a u1 := (Finset.mem_filter.mp hu1).2
            have hau2 : (uncoveredGraph C).Adj a u2 := (Finset.mem_filter.mp hu2).2
            have hu1_ne : u1 ≠ a ∧ u1 ≠ b ∧ u1 ≠ c := (Finset.mem_filter.mp hu1W).2
            have hu2_ne : u2 ≠ a ∧ u2 ≠ b ∧ u2 ≠ c := (Finset.mem_filter.mp hu2W).2
            have hcontra : ∀ p q : V,
                ({p, q} : Finset V) = {b, c} →
                (uncoveredGraph C).Adj p q → C s(p, q) = col' →
                (uncoveredGraph C).Adj u1 p → C s(u1, p) = col →
                (uncoveredGraph C).Adj u2 q → False := by
              intro p q hpqset hpq hCpq hu1p hCu1p hu2q
              have hwp : ∀ w ∈ W, w ≠ u1 → C s(w, p) = col' := by
                intro w hw hwu1
                have hw_ne : w ≠ a ∧ w ≠ b ∧ w ≠ c := (Finset.mem_filter.mp hw).2
                have hCu1w : C s(u1, w) = col :=
                  w0_same_color C hne hab hac hbc hCab hCac hCbc hu1_ne.1 hu1_ne.2.1 hu1_ne.2.2
                    hw_ne.1 hw_ne.2.1 hw_ne.2.2 hwu1 hau1
                have hwp_ne : w ≠ p := by
                  have : p ∈ ({b, c} : Finset V) := by rw [← hpqset]; simp
                  simp only [Finset.mem_insert, Finset.mem_singleton] at this
                  rcases this with rfl | rfl <;> tauto
                rcases fin2_ne_cases hne (x := C s(w, p)) with h0 | h1
                · exfalso
                  exact hu1p.2 ⟨w, hwu1, hwp_ne, by rw [hCu1w, hCu1p],
                    by rw [Sym2.eq_swap, h0, hCu1p]⟩
                · exact h1
              have hwq : ∀ w ∈ W, w ≠ u1 → C s(w, q) = col := by
                intro w hw hwu1
                have hw_ne : w ≠ a ∧ w ≠ b ∧ w ≠ c := (Finset.mem_filter.mp hw).2
                have hwp_ne : w ≠ p := by
                  have : p ∈ ({b, c} : Finset V) := by rw [← hpqset]; simp
                  simp only [Finset.mem_insert, Finset.mem_singleton] at this
                  rcases this with rfl | rfl <;> tauto
                have hwq_ne : w ≠ q := by
                  have : q ∈ ({b, c} : Finset V) := by rw [← hpqset]; simp
                  simp only [Finset.mem_insert, Finset.mem_singleton] at this
                  rcases this with rfl | rfl <;> tauto
                rcases fin2_ne_cases hne (x := C s(w, q)) with h0 | h1
                · exact h0
                · exfalso
                  exact hpq.2 ⟨w, hwp_ne, hwq_ne,
                    by rw [Sym2.eq_swap, hwp w hw hwu1, hCpq],
                    by rw [Sym2.eq_swap, h1, hCpq]⟩
              have hexw : ((W.erase u1).erase u2).Nonempty := by
                rw [← Finset.card_pos,
                  Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hu12.symm, hu2W⟩),
                  Finset.card_erase_of_mem hu1W, hWcard]
                omega
              obtain ⟨w, hw⟩ := hexw
              have hwu2 : w ≠ u2 := (Finset.mem_erase.mp hw).1
              have hwu1 : w ≠ u1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
              have hwW : w ∈ W := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).2
              have hw_ne : w ≠ a ∧ w ≠ b ∧ w ≠ c := (Finset.mem_filter.mp hwW).2
              have hwq_ne : w ≠ q := by
                have : q ∈ ({b, c} : Finset V) := by rw [← hpqset]; simp
                simp only [Finset.mem_insert, Finset.mem_singleton] at this
                rcases this with rfl | rfl <;> tauto
              have hCu2q := hwq u2 hu2W hu12.symm
              have hCwq := hwq w hwW hwu1
              have hCu2w := w0_same_color C hne hab hac hbc hCab hCac hCbc hu2_ne.1 hu2_ne.2.1
                hu2_ne.2.2 hw_ne.1 hw_ne.2.1 hw_ne.2.2 hwu2 hau2
              exact hu2q.2 ⟨w, hwu2, hwq_ne, by rw [hCu2w, hCu2q],
                by rw [Sym2.eq_swap, hCwq, hCu2q]⟩
            rcases fin2_ne_cases hne (x := C s(u1, b)) with h0 | h1
            · exact hcontra b c rfl hbc hCbc hu1b h0 hu2c
            · rcases fin2_ne_cases hne (x := C s(u1, c)) with hc0 | hc1
              · exact hcontra c b (Finset.pair_comm c b) hbc.symm
                  (by rw [Sym2.eq_swap, hCbc]) hu1c hc0 hu2b
              · exact hbc.2 ⟨u1, hu1_ne.2.1, hu1_ne.2.2,
                  by rw [Sym2.eq_swap, h1, hCbc], by rw [Sym2.eq_swap, hc1, hCbc]⟩
      · -- Case |W_0| = 1
        have hW0_1 : W0.card = 1 := by omega
        obtain ⟨u, hW0_eq⟩ := Finset.card_eq_one.mp hW0_1
        have huW0 : u ∈ W0 := by rw [hW0_eq]; simp
        have huW : u ∈ W := (Finset.mem_filter.mp huW0).1
        have hau : (uncoveredGraph C).Adj a u := (Finset.mem_filter.mp huW0).2
        have hu_ne : u ≠ a ∧ u ≠ b ∧ u ≠ c := (Finset.mem_filter.mp huW).2
        have hdega : (uncoveredGraph C).degree a = 3 := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          have hnb : (uncoveredGraph C).neighborFinset a = {b, c, u} := by
            ext v
            simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · intro hav
              by_cases hvb : v = b
              · exact Or.inl hvb
              · by_cases hvc : v = c
                · exact Or.inr (Or.inl hvc)
                · have hvW0 : v ∈ W0 := Finset.mem_filter.mpr
                    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v, hav.1.symm, hvb, hvc⟩, hav⟩
                  rw [hW0_eq, Finset.mem_singleton] at hvW0
                  exact Or.inr (Or.inr hvW0)
            · rintro (rfl | rfl | rfl)
              · exact hab
              · exact hac
              · exact hau
          rw [hnb]
          have h1 : b ∉ ({c, u} : Finset V) := by simp [hbc.1, hu_ne.2.1.symm]
          have h2 : c ∉ ({u} : Finset V) := by simp [hu_ne.2.2.symm]
          simp [h1, h2]
        let W1 := W.erase u
        have hW1card : W1.card = 3 := by
          rw [Finset.card_erase_of_mem huW, hWcard]
        obtain ⟨w1, w2, w3, hw12, hw13, hw23, hW1eq⟩ := Finset.card_eq_three.mp hW1card
        have hw_mem : ∀ w ∈ ({w1, w2, w3} : Finset V),
            w ≠ a ∧ w ≠ b ∧ w ≠ c ∧ w ≠ u ∧ C s(a, w) = col' ∧ C s(u, w) = col ∧
              ∃ w' ∈ ({w1, w2, w3} : Finset V), w' ≠ w ∧ C s(w, w') = col' := by
          intro w hw
          have hwW1 : w ∈ W1 := by rw [hW1eq]; exact hw
          have hwu : w ≠ u := (Finset.mem_erase.mp hwW1).1
          have hwW : w ∈ W := (Finset.mem_erase.mp hwW1).2
          have hw_ne : w ≠ a ∧ w ≠ b ∧ w ≠ c := (Finset.mem_filter.mp hwW).2
          have hCaw := apex_opp_color C hne hab hac hbc hCab hCac hCbc hw_ne.1 hw_ne.2.1 hw_ne.2.2
          have hCuw := w0_same_color C hne hab hac hbc hCab hCac hCbc hu_ne.1 hu_ne.2.1 hu_ne.2.2
            hw_ne.1 hw_ne.2.1 hw_ne.2.2 hwu hau
          have hnot_adj : ¬ (uncoveredGraph C).Adj a w := by
            intro haw
            have hwW0 : w ∈ W0 := Finset.mem_filter.mpr ⟨hwW, haw⟩
            rw [hW0_eq, Finset.mem_singleton] at hwW0
            exact hwu hwW0
          have hexz : ∃ z : V, z ≠ a ∧ z ≠ w ∧ C s(a, z) = C s(a, w) ∧ C s(w, z) = C s(a, w) := by
            by_contra hno
            exact hnot_adj ⟨hw_ne.1.symm, hno⟩
          obtain ⟨z, hza, hzw, hCaz, hCwz⟩ := hexz
          rw [hCaw] at hCaz hCwz
          have hzb : z ≠ b := fun h => hne (by rw [← hCab, ← h, hCaz])
          have hzc : z ≠ c := fun h => hne (by rw [← hCac, ← h, hCaz])
          have hzu : z ≠ u := fun h => hne (by rw [← hCuw, Sym2.eq_swap, ← h, hCwz])
          have hzW1 : z ∈ ({w1, w2, w3} : Finset V) := by
            rw [← hW1eq]
            exact Finset.mem_erase.mpr ⟨hzu, Finset.mem_filter.mpr ⟨Finset.mem_univ z, hza, hzb, hzc⟩⟩
          exact ⟨hw_ne.1, hw_ne.2.1, hw_ne.2.2, hwu, hCaw, hCuw, z, hzW1, hzw, hCwz⟩
        -- Choose p ∈ {b, c} with C s(u, p) = col
        have hex_p : ∃ p : V, p ∈ ({b, c} : Finset V) ∧ C s(u, p) = col := by
          rcases fin2_ne_cases hne (x := C s(u, b)) with h0 | h1
          · exact ⟨b, by simp, h0⟩
          · rcases fin2_ne_cases hne (x := C s(u, c)) with hc0 | hc1
            · exact ⟨c, by simp, hc0⟩
            · exfalso
              exact hbc.2 ⟨u, hu_ne.2.1, hu_ne.2.2,
                by rw [Sym2.eq_swap, h1, hCbc], by rw [Sym2.eq_swap, hc1, hCbc]⟩
        obtain ⟨p, hp_bc, hCup⟩ := hex_p
        have hpa : p ≠ a := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp_bc
          rcases hp_bc with rfl | rfl
          · exact hab.1.symm
          · exact hac.1.symm
        have hup : u ≠ p := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp_bc
          rcases hp_bc with rfl | rfl
          · exact hu_ne.2.1
          · exact hu_ne.2.2
        -- Permute (w1, w2, w3) to (v1, v2, v3) so C s(v1, v2) = col' and C s(v2, v3) = col'
        have hperm : ∃ v1 v2 v3 : V,
            v1 ∈ ({w1, w2, w3} : Finset V) ∧ v2 ∈ ({w1, w2, w3} : Finset V) ∧
            v3 ∈ ({w1, w2, w3} : Finset V) ∧
            v1 ≠ v2 ∧ v2 ≠ v3 ∧ v1 ≠ v3 ∧
            C s(v1, v2) = col' ∧ C s(v2, v3) = col' := by
          obtain ⟨_, _, _, _, _, _, z1, hz1, hz1ne, hCz1⟩ := hw_mem w1 (by simp)
          obtain ⟨_, _, _, _, _, _, z2, hz2, hz2ne, hCz2⟩ := hw_mem w2 (by simp)
          obtain ⟨_, _, _, _, _, _, z3, hz3, hz3ne, hCz3⟩ := hw_mem w3 (by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2 hz3
          rcases hz1 with hz1 | hz1 | hz1
          · exact absurd hz1 hz1ne
          · -- z1 = w2, so C s(w1, w2) = col'
            rw [hz1] at hCz1
            rcases hz3 with hz3 | hz3 | hz3
            · rw [hz3] at hCz3
              exact ⟨w2, w1, w3, by simp, by simp, by simp, hw12.symm, hw13, hw23,
                by rw [Sym2.eq_swap, hCz1], by rw [Sym2.eq_swap, hCz3]⟩
            · rw [hz3] at hCz3
              exact ⟨w1, w2, w3, by simp, by simp, by simp, hw12, hw23, hw13,
                hCz1, by rw [Sym2.eq_swap, hCz3]⟩
            · exact absurd hz3 hz3ne
          · -- z1 = w3, so C s(w1, w3) = col'
            rw [hz1] at hCz1
            rcases hz2 with hz2 | hz2 | hz2
            · rw [hz2] at hCz2
              exact ⟨w2, w1, w3, by simp, by simp, by simp, hw12.symm, hw13, hw23,
                hCz2, hCz1⟩
            · exact absurd hz2 hz2ne
            · rw [hz2] at hCz2
              exact ⟨w1, w3, w2, by simp, by simp, by simp, hw13, hw23.symm, hw12,
                hCz1, by rw [Sym2.eq_swap, hCz2]⟩
        obtain ⟨v1, v2, v3, hv1m, hv2m, hv3m, hv12, hv23, hv13, hCv12, hCv23⟩ := hperm
        obtain ⟨hv1a, hv1b, hv1c, hv1u, hCav1, hCuv1, _⟩ := hw_mem v1 hv1m
        obtain ⟨hv2a, hv2b, hv2c, hv2u, hCav2, hCuv2, _⟩ := hw_mem v2 hv2m
        obtain ⟨hv3a, hv3b, hv3c, hv3u, hCav3, hCuv3, _⟩ := hw_mem v3 hv3m
        have hv1p : v1 ≠ p := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp_bc
          rcases hp_bc with rfl | rfl <;> assumption
        have hv2p : v2 ≠ p := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp_bc
          rcases hp_bc with rfl | rfl <;> assumption
        have hv3p : v3 ≠ p := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp_bc
          rcases hp_bc with rfl | rfl <;> assumption
        obtain ⟨S, hScard, hSprop⟩ := six_covered_edges_w0_one C hne
          hpa hu_ne.1 hv1a hv2a hv3a hup hv1p hv2p hv3p hv1u hv2u hv3u hv12 hv23 hv13
          hCav1 hCav2 hCav3 hCuv1 hCuv2 hCuv3 hCup hCv12 hCv23
        have hsplit :
            ((uncoveredGraph C).edgeFinset.filter (fun e => a ∈ e)).card +
              ((uncoveredGraph C).edgeFinset.filter (fun e => a ∉ e)).card =
            (uncoveredGraph C).edgeFinset.card :=
          card_filter_add_card_filter_not (uncoveredGraph C).edgeFinset (fun e => a ∈ e)
        have hinc : ((uncoveredGraph C).edgeFinset.filter (fun e => a ∈ e)).card = 3 := by
          have heq : (uncoveredGraph C).edgeFinset.filter (fun e => a ∈ e) =
              (uncoveredGraph C).incidenceFinset a := by
            ext e
            simp [SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet,
              SimpleGraph.mem_edgeFinset, and_comm]
          rw [heq, SimpleGraph.card_incidenceFinset_eq_degree, hdega]
        have htop_other : ((⊤ : SimpleGraph V).edgeFinset.filter (fun e => a ∉ e)).card = 15 := by
          have hs := card_filter_add_card_filter_not (⊤ : SimpleGraph V).edgeFinset (fun e => a ∈ e)
          have hi : ((⊤ : SimpleGraph V).edgeFinset.filter (fun e => a ∈ e)).card = 6 := by
            have heq : (⊤ : SimpleGraph V).edgeFinset.filter (fun e => a ∈ e) =
                (⊤ : SimpleGraph V).incidenceFinset a := by
              ext e
              simp [SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet]
            rw [heq, SimpleGraph.card_incidenceFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
            have hnb : (⊤ : SimpleGraph V).neighborFinset a = Finset.univ.erase a := by
              ext v; simp [ne_comm]
            rw [hnb, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, hcard]
          rw [card_top_edgeFinset, hcard] at hs
          have h72 : (7 : ℕ).choose 2 = 21 := by decide
          omega
        have hdisj : Disjoint ((uncoveredGraph C).edgeFinset.filter (fun e => a ∉ e)) S := by
          rw [Finset.disjoint_right]
          intro e he hmem
          exact (hSprop e he).2.2 (Finset.mem_filter.mp hmem).1
        have hunion : ((uncoveredGraph C).edgeFinset.filter (fun e => a ∉ e)) ∪ S ⊆
            (⊤ : SimpleGraph V).edgeFinset.filter (fun e => a ∉ e) := by
          refine Finset.union_subset ?_ ?_
          · intro e he
            obtain ⟨hm, hna⟩ := Finset.mem_filter.mp he
            exact Finset.mem_filter.mpr ⟨SimpleGraph.edgeFinset_mono le_top hm, hna⟩
          · intro e he
            exact Finset.mem_filter.mpr ⟨(hSprop e he).1, (hSprop e he).2.1⟩
        have hle := Finset.card_le_card hunion
        rw [Finset.card_union_of_disjoint hdisj, hScard, htop_other] at hle
        omega

/-- Induction for all `n ≥ 7`: every 2-colouring of `K_n` leaves at most `⌊n²/4⌋` uncovered edges. -/
private lemma uncovered_card_ge_seven :
    ∀ n : ℕ, 7 ≤ n →
      ∀ (V : Type*) [Fintype V] [DecidableEq V], Fintype.card V = n →
        ∀ C : Sym2 V → Fin 2,
          letI := Classical.decRel (uncoveredGraph C).Adj
          (uncoveredGraph C).edgeFinset.card ≤ n ^ 2 / 4 := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ k ih =>
    intro hk V _ _ hcard C
    classical
    by_cases hk7 : k = 6
    · subst hk7
      simpa using uncovered_card_eq_seven hcard C
    · have hk_ge7 : 7 ≤ k := by omega
      by_cases htf : ∀ a b c : V,
          (uncoveredGraph C).Adj a b → (uncoveredGraph C).Adj b c → ¬ (uncoveredGraph C).Adj a c
      · have h := mantel_bound (uncoveredGraph C) htf
        rwa [hcard] at h
      · push Not at htf
        obtain ⟨x, y, z, hxy, hyz, hxz⟩ := htf
        obtain ⟨v, hv⟩ := exists_deg_le_three_of_triangle (by omega) C hxy hyz hxz
        have hdel := uncovered_delete_vertex C v
        dsimp only at hdel
        have hsub_card : Fintype.card {w : V // w ≠ v} = k := by
          rw [Fintype.card_subtype_compl, hcard, Fintype.card_subtype_eq]
          omega
        have hih := ih hk_ge7 {w : V // w ≠ v} hsub_card (fun e => C (e.map Subtype.val))
        have hstep : k ^ 2 / 4 + 3 ≤ (k + 1) ^ 2 / 4 := by
          have hmod : k % 2 = 0 ∨ k % 2 = 1 := by omega
          rcases hmod with hm | hm
          · set q := k / 2
            have hk_eq : k = 2 * q := by omega
            have hq_ge : 3 ≤ q := by omega
            have h1 : k ^ 2 / 4 = q ^ 2 := by
              rw [hk_eq]
              have : (2 * q) ^ 2 = 4 * q ^ 2 := by ring
              rw [this, Nat.mul_div_right _ (by decide)]
            have h2 : (k + 1) ^ 2 / 4 = q ^ 2 + q := by
              rw [hk_eq]
              have : (2 * q + 1) ^ 2 = 1 + 4 * (q ^ 2 + q) := by ring
              rw [this, Nat.add_mul_div_left _ _ (by decide)]
              simp
            omega
          · set q := k / 2
            have hk_eq : k = 2 * q + 1 := by omega
            have hq_ge : 3 ≤ q := by omega
            have h1 : k ^ 2 / 4 = q ^ 2 + q := by
              rw [hk_eq]
              have : (2 * q + 1) ^ 2 = 1 + 4 * (q ^ 2 + q) := by ring
              rw [this, Nat.add_mul_div_left _ _ (by decide)]
              simp
            have h2 : (k + 1) ^ 2 / 4 = (q + 1) ^ 2 := by
              rw [hk_eq]
              have : (2 * q + 1 + 1) ^ 2 = 4 * (q + 1) ^ 2 := by ring
              rw [this, Nat.mul_div_right _ (by decide)]
            have hsq : (q + 1) ^ 2 = q ^ 2 + 2 * q + 1 := by ring
            omega
        omega

/-! ### Lower-bound (attainment) constructions -/

/-- A triangle-free 2-colouring of `K_5` (the 5-cycle and its complement). -/
private def c5Color (e : Sym2 (Fin 5)) : Fin 2 :=
  if e ∈ ({s(0, 1), s(1, 2), s(2, 3), s(3, 4), s(4, 0)} : Finset (Sym2 (Fin 5))) then 0 else 1

private lemma c5Color_no_mono_tri :
    ∀ x y z : Fin 5, x ≠ y → z ≠ x → z ≠ y →
      ¬(c5Color s(x, z) = c5Color s(x, y) ∧ c5Color s(y, z) = c5Color s(x, y)) := by
  decide

private lemma attain_le_five {n : ℕ} (hn : n ≤ 5) :
    ∃ C : Sym2 (Fin n) → Fin 2, (uncoveredEdges C).ncard = n.choose 2 := by
  classical
  let C : Sym2 (Fin n) → Fin 2 := fun e => c5Color (e.map (Fin.castLE hn))
  refine ⟨C, ?_⟩
  rw [uncoveredEdges_ncard_eq]
  have htop : (uncoveredGraph C).edgeFinset = (⊤ : SimpleGraph (Fin n)).edgeFinset := by
    ext e
    simp only [SimpleGraph.mem_edgeFinset]
    induction e using Sym2.ind with
    | _ x y =>
      simp only [mem_edgeSet, top_adj, uncoveredGraph]
      constructor
      · exact And.left
      · intro hxy
        refine ⟨hxy, fun ⟨z, hzx, hzy, h1, h2⟩ => ?_⟩
        exact c5Color_no_mono_tri (Fin.castLE hn x) (Fin.castLE hn y) (Fin.castLE hn z)
          (fun h => hxy (Fin.castLE_injective hn h))
          (fun h => hzx (Fin.castLE_injective hn h))
          (fun h => hzy (Fin.castLE_injective hn h))
          ⟨by simpa [C] using h1, by simpa [C] using h2⟩
  rw [htop, card_top_edgeFinset, Fintype.card_fin]

/-- A colouring of `K_6` with exactly ten uncovered edges. -/
private def sixColoring (e : Sym2 (Fin 6)) : Fin 2 :=
  if e ∈ ({s(0, 1), s(1, 2), s(2, 3), s(3, 4), s(4, 0),
      s(5, 1), s(5, 4), s(0, 5)} : Finset (Sym2 (Fin 6))) then 0 else 1

private def sixUncovered : Finset (Sym2 (Fin 6)) :=
  {s(0, 2), s(0, 3), s(1, 2), s(1, 3), s(1, 4),
    s(2, 3), s(2, 4), s(2, 5), s(3, 4), s(3, 5)}

private lemma attain_eq_six :
    ∃ C : Sym2 (Fin 6) → Fin 2, (uncoveredEdges C).ncard = 10 := by
  refine ⟨sixColoring, ?_⟩
  have hs : uncoveredEdges sixColoring = (sixUncovered : Set (Sym2 (Fin 6))) := by
    unfold uncoveredEdges
    apply Set.ext
    simp only [Set.mem_ofPred_eq]
    decide
  rw [hs, Set.ncard_coe_finset]
  decide

/-- Balanced bipartite colouring of `K_n`: edges within `{i < n/2}` or `{i ≥ n/2}` get colour `0`,
and crossing edges get colour `1`. -/
private def bipartiteColor (n : ℕ) (e : Sym2 (Fin n)) : Fin 2 :=
  e.lift ⟨fun x y => if (x.val < n / 2 ↔ y.val < n / 2) then 0 else 1,
    fun x y => by simp [iff_comm]⟩

private lemma bipartiteColor_mk (n : ℕ) (x y : Fin n) :
    bipartiteColor n s(x, y) = if (x.val < n / 2 ↔ y.val < n / 2) then 0 else 1 := rfl

private lemma attain_ge_seven {n : ℕ} (hn : 7 ≤ n) :
    ∃ C : Sym2 (Fin n) → Fin 2, (uncoveredEdges C).ncard = n ^ 2 / 4 := by
  classical
  refine ⟨bipartiteColor n, ?_⟩
  rw [uncoveredEdges_ncard_eq]
  let A : Finset (Fin n) := Finset.univ.filter (fun x => x.val < n / 2)
  let B : Finset (Fin n) := Finset.univ.filter (fun x => n / 2 ≤ x.val)
  have hEdgeEq : (uncoveredGraph (bipartiteColor n)).edgeFinset =
      (A ×ˢ B).image (fun p => s(p.1, p.2)) := by
    ext e
    rw [SimpleGraph.mem_edgeFinset]
    induction e using Sym2.ind with
    | _ x y =>
      rw [SimpleGraph.mem_edgeSet]
      simp only [uncoveredGraph, Finset.mem_image, Finset.mem_product, A, B, Finset.mem_filter,
        Finset.mem_univ, true_and, Sym2.eq_iff]
      constructor
      · rintro ⟨hxy, hno⟩
        by_cases hx : x.val < n / 2
        · by_cases hy : y.val < n / 2
          · exfalso
            have hA3 : 3 ≤ A.card := by
              have hsub : ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin n)) ⊆ A := by
                intro z hz
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
                rcases hz with rfl | rfl | rfl <;> dsimp <;> omega
              have h3 : ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin n)).card = 3 := by
                have h01 : (⟨0, by omega⟩ : Fin n) ∉ ({⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin n)) := by
                  simp [Fin.ext_iff]
                have h12 : (⟨1, by omega⟩ : Fin n) ∉ ({⟨2, by omega⟩} : Finset (Fin n)) := by
                  simp [Fin.ext_iff]
                simp [h01, h12]
              exact h3 ▸ Finset.card_le_card hsub
            have hxA : x ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
            have hyA : y ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩
            have hexz : ((A.erase x).erase y).Nonempty := by
              rw [← Finset.card_pos,
                Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, hyA⟩),
                Finset.card_erase_of_mem hxA]
              omega
            obtain ⟨z, hz⟩ := hexz
            have hzy : z ≠ y := (Finset.mem_erase.mp hz).1
            have hzx : z ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
            have hzA : z.val < n / 2 := (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2).2
            exact hno ⟨z, hzx, hzy, by simp [bipartiteColor_mk, hx, hy, hzA],
              by simp [bipartiteColor_mk, hx, hy, hzA]⟩
          · exact ⟨(x, y), ⟨hx, by dsimp; omega⟩, Or.inl ⟨rfl, rfl⟩⟩
        · by_cases hy : y.val < n / 2
          · exact ⟨(y, x), ⟨hy, by dsimp; omega⟩, Or.inr ⟨rfl, rfl⟩⟩
          · exfalso
            have hB3 : 3 ≤ B.card := by
              have hsub : ({⟨n / 2, by omega⟩, ⟨n / 2 + 1, by omega⟩, ⟨n / 2 + 2, by omega⟩} : Finset (Fin n)) ⊆ B := by
                intro z hz
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
                rcases hz with rfl | rfl | rfl <;> dsimp <;> omega
              have h3 : ({⟨n / 2, by omega⟩, ⟨n / 2 + 1, by omega⟩, ⟨n / 2 + 2, by omega⟩} : Finset (Fin n)).card = 3 := by
                have h01 : (⟨n / 2, by omega⟩ : Fin n) ∉ ({⟨n / 2 + 1, by omega⟩, ⟨n / 2 + 2, by omega⟩} : Finset (Fin n)) := by
                  simp [Fin.ext_iff]
                have h12 : (⟨n / 2 + 1, by omega⟩ : Fin n) ∉ ({⟨n / 2 + 2, by omega⟩} : Finset (Fin n)) := by
                  simp [Fin.ext_iff]
                simp [h01, h12]
              exact h3 ▸ Finset.card_le_card hsub
            have hxB : x ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ x, by omega⟩
            have hyB : y ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ y, by omega⟩
            have hexz : ((B.erase x).erase y).Nonempty := by
              rw [← Finset.card_pos,
                Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, hyB⟩),
                Finset.card_erase_of_mem hxB]
              omega
            obtain ⟨z, hz⟩ := hexz
            have hzy : z ≠ y := (Finset.mem_erase.mp hz).1
            have hzx : z ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
            have hzB : ¬ z.val < n / 2 := by
              have := (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2).2
              omega
            exact hno ⟨z, hzx, hzy, by simp [bipartiteColor_mk, hx, hy, hzB],
              by simp [bipartiteColor_mk, hx, hy, hzB]⟩
      · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · dsimp only at ha hb
          refine ⟨fun h => by have := congrArg Fin.val h; dsimp only at this; omega,
            fun ⟨z, _, _, h1, h2⟩ => ?_⟩
          have hnotb : ¬ b.val < n / 2 := by omega
          simp only [bipartiteColor_mk, ha, hnotb, iff_false, true_iff, false_iff] at h1 h2
          by_cases hz : z.val < n / 2
          · simp [hz] at h1
          · simp [hz] at h2
        · dsimp only at ha hb
          refine ⟨fun h => by have := congrArg Fin.val h; dsimp only at this; omega,
            fun ⟨z, _, _, h1, h2⟩ => ?_⟩
          have hnotb : ¬ b.val < n / 2 := by omega
          simp only [bipartiteColor_mk, ha, hnotb, iff_true, true_iff, false_iff] at h1 h2
          by_cases hz : z.val < n / 2
          · simp [hz] at h2
          · simp [hz] at h1
  rw [hEdgeEq, Finset.card_image_of_injOn]
  · rw [Finset.card_product]
    have hAcard : A.card = n / 2 := by
      have hbij : A = (Finset.range (n / 2)).attach.image
          (fun i => (⟨i.val, lt_of_lt_of_le (Finset.mem_range.mp i.prop) (Nat.div_le_self n 2)⟩ : Fin n)) := by
        ext x
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
        constructor
        · intro hx; exact ⟨x.val, hx, Fin.ext rfl⟩
        · rintro ⟨i, hi, rfl⟩; exact hi
      rw [hbij, Finset.card_image_of_injective]
      · simp
      · intro i j h
        exact Subtype.ext (congrArg Fin.val h)
    have hBcard : B.card = n - n / 2 := by
      have hsum : A.card + B.card = n := by
        have hdisj : Disjoint A B := by
          rw [Finset.disjoint_left]
          intro x hxA hxB
          simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hxA hxB
          omega
        have hunion : A ∪ B = Finset.univ := by
          ext x
          simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          omega
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
      omega
    rw [hAcard, hBcard]
    have hmod : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hmod with hm | hm
    · set q := n / 2
      have hne : n = 2 * q := by omega
      have hsub : n - q = q := by omega
      rw [hsub, hne]
      have : (2 * q) ^ 2 = 4 * (q * q) := by ring
      rw [this, Nat.mul_div_right _ (by decide)]
    · set q := n / 2
      have hne : n = 2 * q + 1 := by omega
      have hsub : n - q = q + 1 := by omega
      rw [hsub, hne]
      have : (2 * q + 1) ^ 2 = 1 + 4 * (q * (q + 1)) := by ring
      rw [this, Nat.add_mul_div_left _ _ (by decide)]
      simp
  · rintro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq
    simp only [Finset.mem_coe, Finset.mem_product, A, B, Finset.mem_filter,
      Finset.mem_univ, true_and] at h1 h2
    dsimp only at heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · omega

end Helpers

/--
The exact maximum number of uncovered edges is $\binom{n}{2}$ for $n\leq 5$, $10$ for
$n=6$, and $\lfloor n^2/4\rfloor$ for $n\geq 7$ [KeSu04, Theorem 1.1].
`IsGreatest` states both the upper bound and its attainment by a colouring.
-/
theorem erdos_639.variants.exact :
    ∀ n : ℕ, IsGreatest
      (Set.range fun C : Sym2 (Fin n) → Fin 2 => (uncoveredEdges C).ncard)
      (if n ≤ 5 then n.choose 2 else if n = 6 then 10 else n ^ 2 / 4) := by
  intro n
  classical
  split_ifs with h5 h6
  · refine ⟨attain_le_five h5, ?_⟩
    rintro _ ⟨C, rfl⟩
    dsimp only
    rw [uncoveredEdges_ncard_eq]
    have hsub : (uncoveredGraph C).edgeFinset ⊆ (⊤ : SimpleGraph (Fin n)).edgeFinset :=
      SimpleGraph.edgeFinset_mono le_top
    calc (uncoveredGraph C).edgeFinset.card
        ≤ (⊤ : SimpleGraph (Fin n)).edgeFinset.card := Finset.card_le_card hsub
      _ = n.choose 2 := by rw [card_top_edgeFinset, Fintype.card_fin]
  · subst h6
    refine ⟨attain_eq_six, ?_⟩
    rintro _ ⟨C, rfl⟩
    dsimp only
    rw [uncoveredEdges_ncard_eq]
    exact uncovered_card_eq_six (Fintype.card_fin 6) C
  · have h7 : 7 ≤ n := by omega
    refine ⟨attain_ge_seven h7, ?_⟩
    rintro _ ⟨C, rfl⟩
    dsimp only
    rw [uncoveredEdges_ncard_eq]
    exact uncovered_card_ge_seven n h7 (Fin n) (Fintype.card_fin n) C

end Erdos639
