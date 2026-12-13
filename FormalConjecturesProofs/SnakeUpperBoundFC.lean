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

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# Danzer–Klee Upper Bound on the Snake-in-the-Box Problem

Proves `SnakeInBox.snake_upper_bound` (Danzer–Klee 1967, Theorem B):
for every $n \ge 1$, the length of the longest induced path (snake) in the $n$-dimensional
hypercube $Q_n$ is at most $2^{n-1}$.

## Proof outline

Every vertex set $U$ of an induced path $P$ of length $k$ in $Q_n$ has $|U| = k + 1$ and satisfies
two hereditary properties:
1. Every vertex $x \in U$ has at most $2$ neighbors in $U$.
2. Every nonempty subset $C \subseteq U$ contains a vertex (the earliest along $P$) with at most
   $1$ neighbor in $C$.

- For $n = 1$: $|U| \le 2 \implies k \le 1$.
- For $n = 2$: $Q_2$ is $2$-regular on $4$ vertices, so Property 2 forbids $U = Q_2$, giving $k \le 2$.
- For $n = 3$: $|U| \le 5$ (hence $k \le 4$) by counting boundary edges of $U$ in $3$-regular $Q_3$.
- For $n \ge 4$: Partition $Q_n$ into $2^{n-4}$ disjoint copies of $Q_4$ by fixing coordinates
  $4, \dots, n - 1$. In any $Q_4$, every subset $S$ satisfying Properties 1 and 2 has $|S| \le 8$:
  after flipping coordinate $0$ if needed so $|S \cap E| \ge 5$, let $A' = E \setminus (S \cap E)$
  ($|A'| \le 3$); every $w \in S \cap O$ satisfies $\deg_{A'}(w) \ge 2$.
  - If $|A'| \le 1$: no $w \in O$ has $\deg_{A'}(w) \ge 2$, so $|S| \le 8$.
  - If $|A'| = 2$: any two distinct vertices of $E$ share at most $2$ common neighbors in $O$,
    so $|S| \le 6 + 2 = 8$.
  - If $|A'| = 3$: for each of the $\binom{8}{3} = 56$ triples $A' \subseteq E$, the set
    $B_{\mathrm{avail}} = \{w \in O \mid \deg_{A'}(w) \ge 2\}$ has $|B_{\mathrm{avail}}| = 4$,
    and either some vertex of $E \setminus A'$ has $\ge 3$ neighbors in $B_{\mathrm{avail}}$
    (violating Property 1) or the degree-$2$ core of $(E \setminus A') \cup B_{\mathrm{avail}}$
    is a nonempty $2$-regular subset (an $8$-cycle, violating Property 2).
  Summing over all $2^{n-4}$ fibers yields $k + 1 = |U| \le 8 \cdot 2^{n-4} = 2^{n-1}$.
-/

@[expose] public section

universe u

namespace SnakeInBox

open SimpleGraph symmDiff

/--
A graph on the power set of `Fin n`, where two sets are adjacent if they differ by a single element.
-/
def Hypercube (n : ℕ) : SimpleGraph (Finset (Fin n)) := fromRel fun a b => (a ∆ b).card = 1

/--
A subgraph `G'` is a 'snake' of length `k` in graph `G` if it is an induced path of length `k`.
-/
def IsSnakeInGraphOfLength {V : Type u} [DecidableEq V] (G : SimpleGraph V) (G' : Subgraph G)
    (k : ℕ) : Prop :=
  G'.IsInduced ∧ ∃ u v : V, ∃ (P : G.Walk u v), P.IsPath ∧ G' = P.toSubgraph ∧ P.length = k

/--
The length of the longest induced path (or 'snake') in a graph `G`.
-/
noncomputable def LongestSnakeInGraph {V : Type u} [DecidableEq V] (G : SimpleGraph V) : ℕ :=
  sSup {k | ∃ (S : Subgraph G), IsSnakeInGraphOfLength G S k}

/--
The length of the longest snake for the `Hypercube n` graph.
-/
noncomputable def LongestSnakeInTheBox (n : ℕ) : ℕ := LongestSnakeInGraph <| Hypercube n

section DanzerKleeProof

open Finset
open scoped Classical

private lemma hypercube_adj_iff {n : ℕ} (a b : Finset (Fin n)) :
    (Hypercube n).Adj a b ↔ (a ∆ b).card = 1 := by
  unfold Hypercube
  simp only [SimpleGraph.fromRel_adj, symmDiff_comm b a, or_self]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    intro hab; subst hab; simp at h

/-- Adjacency in `Q_4` encoded on `Fin 16` via XOR with powers of 2. -/
private def q4Adj (x y : Fin 16) : Bool :=
  let d := x.1 ^^^ y.1
  d == 1 || d == 2 || d == 4 || d == 8

/-- The four `Q_4` neighbors of `v : Fin 16`, computed in $O(1)$ arithmetic. -/
private def q4Nbr0 (v : Fin 16) : Fin 16 :=
  ⟨if v.1 % 2 = 0 then v.1 + 1 else v.1 - 1, by split_ifs <;> omega⟩

private def q4Nbr1 (v : Fin 16) : Fin 16 :=
  ⟨if (v.1 / 2) % 2 = 0 then v.1 + 2 else v.1 - 2, by split_ifs <;> omega⟩

private def q4Nbr2 (v : Fin 16) : Fin 16 :=
  ⟨if (v.1 / 4) % 2 = 0 then v.1 + 4 else v.1 - 4, by split_ifs <;> omega⟩

private def q4Nbr3 (v : Fin 16) : Fin 16 :=
  ⟨if v.1 < 8 then v.1 + 8 else v.1 - 8, by split_ifs <;> omega⟩

/-- Parity of `x : Fin 16` (`true` iff even Hamming weight). -/
private def q4Even (x : Fin 16) : Bool :=
  match x.1 with
  | 0 | 3 | 5 | 6 | 9 | 10 | 12 | 15 => true
  | _ => false

/-- The 8 even-weight vertices of `Q_4`, indexed by `Fin 8`. -/
private def q4EvenVert (i : Fin 8) : Fin 16 :=
  match i.1 with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨3, by decide⟩
  | 2 => ⟨5, by decide⟩
  | 3 => ⟨6, by decide⟩
  | 4 => ⟨9, by decide⟩
  | 5 => ⟨10, by decide⟩
  | 6 => ⟨12, by decide⟩
  | _ => ⟨15, by decide⟩

/-- $O(1)$ degree of `v : Fin 16` inside the predicate `p : Fin 16 → Bool`. -/
private def deg4 (p : Fin 16 → Bool) (v : Fin 16) : ℕ :=
  (if p (q4Nbr0 v) then 1 else 0) + (if p (q4Nbr1 v) then 1 else 0) +
  (if p (q4Nbr2 v) then 1 else 0) + (if p (q4Nbr3 v) then 1 else 0)

private def count16 (f : Fin 16 → Bool) : ℕ :=
  (if f 0 then 1 else 0) + (if f 1 then 1 else 0) + (if f 2 then 1 else 0) +
  (if f 3 then 1 else 0) + (if f 4 then 1 else 0) + (if f 5 then 1 else 0) +
  (if f 6 then 1 else 0) + (if f 7 then 1 else 0) + (if f 8 then 1 else 0) +
  (if f 9 then 1 else 0) + (if f 10 then 1 else 0) + (if f 11 then 1 else 0) +
  (if f 12 then 1 else 0) + (if f 13 then 1 else 0) + (if f 14 then 1 else 0) +
  (if f 15 then 1 else 0)

private def any16 (f : Fin 16 → Bool) : Bool :=
  f 0 || f 1 || f 2 || f 3 || f 4 || f 5 || f 6 || f 7 ||
  f 8 || f 9 || f 10 || f 11 || f 12 || f 13 || f 14 || f 15

private def all16 (f : Fin 16 → Bool) : Bool :=
  f 0 && f 1 && f 2 && f 3 && f 4 && f 5 && f 6 && f 7 &&
  f 8 && f 9 && f 10 && f 11 && f 12 && f 13 && f 14 && f 15

/-- Membership in `A = E \ {x, y, z}` for a triple `(x, y, z)` in `E`. -/
private def inA3 (x y z v : Fin 16) : Bool :=
  q4Even v && v != x && v != y && v != z

/-- Membership in `B_avail = {w ∈ O | deg_{A'}(w) ≥ 2}` for `A' = {x, y, z}`. -/
private def inB3 (x y z w : Fin 16) : Bool :=
  !q4Even w &&
    2 ≤ ((if q4Adj w x then 1 else 0) + (if q4Adj w y then 1 else 0) + (if q4Adj w z then 1 else 0))

private def inS3 (x y z v : Fin 16) : Bool :=
  inA3 x y z v || inB3 x y z v

private def inC3 (x y z v : Fin 16) : Bool :=
  inS3 x y z v && deg4 (inS3 x y z) v == 2

/-- Check on the $\binom{8}{3} = 56$ triples `(i < j < k)` in `Fin 8`. -/
private def checkTriple (i j k : Fin 8) : Bool :=
  if !(i.1 < j.1 && j.1 < k.1) then true
  else
    let x := q4EvenVert i
    let y := q4EvenVert j
    let z := q4EvenVert k
    count16 (inB3 x y z) == 4 &&
      (any16 (fun v => inA3 x y z v && 3 ≤ deg4 (inB3 x y z) v) ||
        (any16 (inC3 x y z) && all16 (fun v => !inC3 x y z v || 2 ≤ deg4 (inC3 x y z) v)))

private lemma q4_pair_common_le_two :
    ∀ i j : Fin 8, i ≠ j →
      count16 (fun w => !q4Even w && q4Adj w (q4EvenVert i) && q4Adj w (q4EvenVert j)) ≤ 2 := by
  decide

private lemma q4_checkTriple_all :
    ∀ i j k : Fin 8, checkTriple i j k = true := by decide

private lemma q4Even_card : count16 q4Even = 8 := by decide
private lemma q4Even_evenVert : ∀ i : Fin 8, q4Even (q4EvenVert i) = true := by decide
private lemma q4EvenVert_inj : ∀ i j : Fin 8, q4EvenVert i = q4EvenVert j → i = j := by decide
private lemma q4Even_exists_vert : ∀ v : Fin 16, q4Even v = true → ∃ i : Fin 8, q4EvenVert i = v := by
  decide
private lemma q4Adj_even_flip : ∀ u v : Fin 16, q4Adj u v = true → q4Even u ≠ q4Even v := by decide
private lemma q4Adj_nbr0 : ∀ u v : Fin 16, q4Adj (q4Nbr0 u) (q4Nbr0 v) = q4Adj u v := by decide
private lemma q4Even_nbr0 : ∀ v : Fin 16, q4Even (q4Nbr0 v) = !q4Even v := by decide
private lemma q4Nbr0_invol : ∀ v : Fin 16, q4Nbr0 (q4Nbr0 v) = v := by decide

private lemma q4_nbrs_distinct (v : Fin 16) :
    q4Nbr0 v ≠ q4Nbr1 v ∧ q4Nbr0 v ≠ q4Nbr2 v ∧ q4Nbr0 v ≠ q4Nbr3 v ∧
    q4Nbr1 v ≠ q4Nbr2 v ∧ q4Nbr1 v ≠ q4Nbr3 v ∧ q4Nbr2 v ≠ q4Nbr3 v := by
  revert v; decide

private lemma q4Adj_iff_nbr (v u : Fin 16) :
    q4Adj v u = true ↔ u = q4Nbr0 v ∨ u = q4Nbr1 v ∨ u = q4Nbr2 v ∨ u = q4Nbr3 v := by
  revert v u; decide

private lemma q4_deg_in_even (w : Fin 16) (hw : q4Even w = false) :
    (Finset.univ.filter fun u : Fin 16 => q4Even u = true ∧ q4Adj w u = true).card = 4 := by
  revert w hw; decide

private lemma card_filter_four {α : Type*} [DecidableEq α] (a b c d : α) (p : α → Prop)
    [DecidablePred p] (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (({a, b, c, d} : Finset α).filter p).card =
      (if p a then 1 else 0) + (if p b then 1 else 0) +
      (if p c then 1 else 0) + (if p d then 1 else 0) := by
  rw [Finset.card_filter]
  rw [Finset.sum_insert (by simp [hab, hac, had])]
  rw [Finset.sum_insert (by simp [hbc, hbd])]
  rw [Finset.sum_insert (by simp [hcd])]
  rw [Finset.sum_singleton]
  omega

private lemma card_filter_three {α : Type*} [DecidableEq α] (a b c : α) (p : α → Prop)
    [DecidablePred p] (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (({a, b, c} : Finset α).filter p).card =
      (if p a then 1 else 0) + (if p b then 1 else 0) + (if p c then 1 else 0) := by
  rw [Finset.card_filter]
  rw [Finset.sum_insert (by simp [hab, hac])]
  rw [Finset.sum_insert (by simp [hbc])]
  rw [Finset.sum_singleton]
  omega

private lemma deg4_eq_card_filter (p : Fin 16 → Bool) (U : Finset (Fin 16))
    (hp : ∀ u, p u = true ↔ u ∈ U) (v : Fin 16) :
    deg4 p v = (U.filter fun u => q4Adj v u = true).card := by
  have hset : (U.filter fun u => q4Adj v u = true) =
      ({q4Nbr0 v, q4Nbr1 v, q4Nbr2 v, q4Nbr3 v} : Finset (Fin 16)).filter (fun u => p u = true) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, hp, q4Adj_iff_nbr]
    tauto
  rw [hset]
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := q4_nbrs_distinct v
  rw [card_filter_four _ _ _ _ _ h01 h02 h03 h12 h13 h23]
  rfl

private lemma count16_eq_card (f : Fin 16 → Bool) :
    count16 f = (Finset.univ.filter fun i : Fin 16 => f i = true).card := by
  have hsum : (Finset.univ.filter fun i : Fin 16 => f i = true).card =
      ∑ i : Fin 16, if f i = true then 1 else 0 := by
    rw [Finset.card_filter]
  rw [hsum]
  have h16 : ∀ g : Fin 16 → ℕ, (∑ i : Fin 16, g i) =
      g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 +
      g 8 + g 9 + g 10 + g 11 + g 12 + g 13 + g 14 + g 15 := by
    intro g
    simp [Fin.sum_univ_succ, add_assoc]
  rw [h16]
  rfl

private lemma fin16_cases (v : Fin 16) :
    v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 ∨
    v = 8 ∨ v = 9 ∨ v = 10 ∨ v = 11 ∨ v = 12 ∨ v = 13 ∨ v = 14 ∨ v = 15 := by
  revert v; decide

private lemma any16_eq_true (f : Fin 16 → Bool) :
    any16 f = true ↔ ∃ v : Fin 16, f v = true := by
  unfold any16
  simp only [Bool.or_eq_true, or_assoc]
  constructor
  · intro h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals exact ⟨_, h⟩
  · rintro ⟨v, hv⟩
    rcases fin16_cases v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hv]

private lemma all16_eq_true (f : Fin 16 → Bool) :
    all16 f = true ↔ ∀ v : Fin 16, f v = true := by
  unfold all16
  simp only [Bool.and_eq_true, and_assoc]
  constructor
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ v
    rcases fin16_cases v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · intro h
    exact ⟨h 0, h 1, h 2, h 3, h 4, h 5, h 6, h 7, h 8, h 9, h 10, h 11, h 12, h 13, h 14, h 15⟩

private lemma sort3_fin8 (a b c : Fin 8) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ i j k : Fin 8, i.1 < j.1 ∧ j.1 < k.1 ∧
      ({a, b, c} : Finset (Fin 8)) = {i, j, k} := by
  have hab' : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
  have hac' : a.1 ≠ c.1 := fun h => hac (Fin.ext h)
  have hbc' : b.1 ≠ c.1 := fun h => hbc (Fin.ext h)
  by_cases h1 : a.1 < b.1
  · by_cases h2 : b.1 < c.1
    · exact ⟨a, b, c, h1, h2, rfl⟩
    · by_cases h3 : a.1 < c.1
      · exact ⟨a, c, b, h3, by omega, by ext t; simp; tauto⟩
      · exact ⟨c, a, b, by omega, h1, by ext t; simp; tauto⟩
  · by_cases h2 : a.1 < c.1
    · exact ⟨b, a, c, by omega, h2, by ext t; simp; tauto⟩
    · by_cases h3 : b.1 < c.1
      · exact ⟨b, c, a, h3, by omega, by ext t; simp; tauto⟩
      · exact ⟨c, b, a, by omega, by omega, by ext t; simp; tauto⟩

/-- Key $Q_4$ linear-forest bound: any subset `S ⊆ Fin 16` with max degree $\le 2$ and no
nonempty subset of minimum degree $\ge 2$ has cardinality at most $8$. -/
private lemma q4_linear_forest_le_eight (S : Finset (Fin 16))
    (hdeg : ∀ v ∈ S, (S.filter fun u => q4Adj v u = true).card ≤ 2)
    (hacyc : ∀ C : Finset (Fin 16), C ⊆ S → C.Nonempty →
      ∃ v ∈ C, (C.filter fun u => q4Adj v u = true).card ≤ 1) :
    S.card ≤ 8 := by
  let E : Finset (Fin 16) := Finset.univ.filter fun v => q4Even v = true
  have hEcard : E.card = 8 := by rw [← count16_eq_card]; exact q4Even_card
  have hhalf : ∀ T : Finset (Fin 16),
      (∀ v ∈ T, (T.filter fun u => q4Adj v u = true).card ≤ 2) →
      (∀ C : Finset (Fin 16), C ⊆ T → C.Nonempty →
        ∃ v ∈ C, (C.filter fun u => q4Adj v u = true).card ≤ 1) →
      5 ≤ (T.filter fun v => q4Even v = true).card →
      T.card ≤ 8 := by
    intro T hTdeg hTacyc hTeven
    set A : Finset (Fin 16) := T.filter fun v => q4Even v = true
    let B : Finset (Fin 16) := T.filter fun v => q4Even v = false
    let A' : Finset (Fin 16) := E \ A
    have hA_sub : A ⊆ E := fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩
    have hT_split : T.card = A.card + B.card := by
      have hunion : T = A ∪ B := by
        ext v; simp only [A, B, Finset.mem_union, Finset.mem_filter]
        cases h : q4Even v <;> simp
      have hdisj : Disjoint A B := by
        rw [Finset.disjoint_left]; intro v h1 h2
        simp only [A, B, Finset.mem_filter] at h1 h2
        rw [h1.2] at h2; exact Bool.noConfusion h2.2
      rw [hunion, Finset.card_union_of_disjoint hdisj]
    have hA'_card : A'.card + A.card = 8 := by
      rw [Finset.card_sdiff_add_card_eq_card hA_sub, hEcard]
    -- Every `w ∈ B` has `deg_{A'}(w) ≥ 2` (since `deg_E(w) = 4` and `deg_A(w) ≤ deg_T(w) ≤ 2`).
    have hB_degA' : ∀ w ∈ B, 2 ≤ (A'.filter fun u => q4Adj w u = true).card := by
      intro w hw
      have hwT : w ∈ T := (Finset.mem_filter.mp hw).1
      have hwO : q4Even w = false := (Finset.mem_filter.mp hw).2
      have hdegE : (E.filter fun u => q4Adj w u = true).card = 4 := by
        have heq : (E.filter fun u => q4Adj w u = true) =
            (Finset.univ.filter fun u : Fin 16 => q4Even u = true ∧ q4Adj w u = true) := by
          ext u; simp [E]
        rw [heq]
        exact q4_deg_in_even w hwO
      have hsplitE : (E.filter fun u => q4Adj w u = true) =
          (A.filter fun u => q4Adj w u = true) ∪ (A'.filter fun u => q4Adj w u = true) := by
        ext u; simp only [A', Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
        by_cases huA : u ∈ A
        · have huE := hA_sub huA; simp [huA, huE]
        · simp [huA]
      have hdisjE : Disjoint (A.filter fun u => q4Adj w u = true)
          (A'.filter fun u => q4Adj w u = true) := by
        rw [Finset.disjoint_left]; intro u h1 h2
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1
      rw [hsplitE, Finset.card_union_of_disjoint hdisjE] at hdegE
      have hAle2 : (A.filter fun u => q4Adj w u = true).card ≤ 2 := by
        have hsub : (A.filter fun u => q4Adj w u = true) ⊆ (T.filter fun u => q4Adj w u = true) :=
          fun u hu => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1,
            (Finset.mem_filter.mp hu).2⟩
        exact (Finset.card_le_card hsub).trans (hTdeg w hwT)
      omega
    have hA'_cases : A'.card ≤ 1 ∨ A'.card = 2 ∨ A'.card = 3 := by omega
    rcases hA'_cases with h01 | h2 | h3
    · -- `|A'| ≤ 1`: `B` must be empty!
      have hB0 : B.card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro w hw
        have h2le := hB_degA' w hw
        have hle := Finset.card_le_card (Finset.filter_subset (fun u => q4Adj w u = true) A')
        omega
      omega
    · -- `|A'| = 2`: `B` is contained in the common odd neighbors of the 2 elements of `A'`.
      obtain ⟨x, y, hxy, hA'eq⟩ := Finset.card_eq_two.mp h2
      have hxE : x ∈ E := (Finset.mem_sdiff.mp (hA'eq ▸ Finset.mem_insert_self x {y})).1
      have hyE : y ∈ E := (Finset.mem_sdiff.mp (hA'eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))).1
      obtain ⟨i, rfl⟩ := q4Even_exists_vert x (Finset.mem_filter.mp hxE).2
      obtain ⟨j, rfl⟩ := q4Even_exists_vert y (Finset.mem_filter.mp hyE).2
      have hij : i ≠ j := fun h => hxy (congrArg q4EvenVert h)
      have hB_sub : B ⊆ Finset.univ.filter fun w =>
          !q4Even w && q4Adj w (q4EvenVert i) && q4Adj w (q4EvenVert j) := by
        intro w hw
        have h2le := hB_degA' w hw
        have hsubA' : (A'.filter fun u => q4Adj w u = true) = A' :=
          Finset.eq_of_subset_of_card_le (Finset.filter_subset _ A') (by omega)
        have hwx : q4Adj w (q4EvenVert i) = true := by
          have : q4EvenVert i ∈ A'.filter fun u => q4Adj w u = true := by
            rw [hsubA', hA'eq]; simp
          exact (Finset.mem_filter.mp this).2
        have hwy : q4Adj w (q4EvenVert j) = true := by
          have : q4EvenVert j ∈ A'.filter fun u => q4Adj w u = true := by
            rw [hsubA', hA'eq]; simp
          exact (Finset.mem_filter.mp this).2
        have hwO : q4Even w = false := (Finset.mem_filter.mp hw).2
        simp [hwO, hwx, hwy]
      have hBle2 : B.card ≤ 2 := by
        calc B.card ≤ (Finset.univ.filter fun w =>
              (!q4Even w && q4Adj w (q4EvenVert i) && q4Adj w (q4EvenVert j)) = true).card :=
              Finset.card_le_card hB_sub
          _ = count16 (fun w => !q4Even w && q4Adj w (q4EvenVert i) && q4Adj w (q4EvenVert j)) :=
              (count16_eq_card _).symm
          _ ≤ 2 := q4_pair_common_le_two i j hij
      omega
    · -- `|A'| = 3`, so `|A| = 5`: extract the 3 distinct indices `i < j < k` in `Fin 8`!
      by_contra hTgt8
      let Idx : Finset (Fin 8) := Finset.univ.filter fun i => q4EvenVert i ∈ A'
      have hIdx_card : Idx.card = 3 := by
        have hbij : Idx.card = A'.card := by
          refine Finset.card_bij (fun i _ => q4EvenVert i)
            (fun i hi => (Finset.mem_filter.mp hi).2)
            (fun a _ b _ h => q4EvenVert_inj a b h)
            (fun v hv => ?_)
          have hvE : v ∈ E := (Finset.mem_sdiff.mp hv).1
          obtain ⟨i, rfl⟩ := q4Even_exists_vert v (Finset.mem_filter.mp hvE).2
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
        omega
      obtain ⟨a0, b0, c0, hab0, hac0, hbc0, hIdx_abc⟩ := Finset.card_eq_three.mp hIdx_card
      obtain ⟨i, j, k, hij, hjk, hsort⟩ := sort3_fin8 a0 b0 c0 hab0 hac0 hbc0
      have hik : i.1 < k.1 := lt_trans hij hjk
      have hIdx_eq : Idx = {i, j, k} := hIdx_abc.trans hsort
      let x := q4EvenVert i
      let y := q4EvenVert j
      let z := q4EvenVert k
      have hxy : x ≠ y := fun h => ne_of_lt hij (congrArg Fin.val (q4EvenVert_inj i j h))
      have hxz : x ≠ z := fun h => ne_of_lt hik (congrArg Fin.val (q4EvenVert_inj i k h))
      have hyz : y ≠ z := fun h => ne_of_lt hjk (congrArg Fin.val (q4EvenVert_inj j k h))
      have hA'_eq : A' = {x, y, z} := by
        ext v
        constructor
        · intro hv
          have hvE : v ∈ E := (Finset.mem_sdiff.mp hv).1
          obtain ⟨t, rfl⟩ := q4Even_exists_vert v (Finset.mem_filter.mp hvE).2
          have ht : t ∈ Idx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
          rw [hIdx_eq] at ht
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht ⊢
          rcases ht with rfl | rfl | rfl <;> simp [x, y, z]
        · intro hv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          have hiA' : x ∈ A' := (Finset.mem_filter.mp (hIdx_eq ▸ by simp : i ∈ Idx)).2
          have hjA' : y ∈ A' := (Finset.mem_filter.mp (hIdx_eq ▸ by simp : j ∈ Idx)).2
          have hkA' : z ∈ A' := (Finset.mem_filter.mp (hIdx_eq ▸ by simp : k ∈ Idx)).2
          rcases hv with rfl | rfl | rfl <;> assumption
      have hinA3 : ∀ v : Fin 16, inA3 x y z v = true ↔ v ∈ A := by
        intro v
        simp only [inA3, Bool.and_eq_true, bne_iff_ne]
        constructor
        · rintro ⟨⟨⟨hvE, hvx⟩, hvy⟩, hvz⟩
          have hv_in_E : v ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvE⟩
          have hv_not_A' : v ∉ A' := by rw [hA'_eq]; simp [hvx, hvy, hvz]
          by_contra hv_not_A
          exact hv_not_A' (Finset.mem_sdiff.mpr ⟨hv_in_E, hv_not_A⟩)
        · intro hvA
          have hvE : q4Even v = true := (Finset.mem_filter.mp hvA).2
          have hv_not_A' : v ∉ A' := fun h => (Finset.mem_sdiff.mp h).2 hvA
          rw [hA'_eq] at hv_not_A'
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv_not_A'
          exact ⟨⟨⟨hvE, hv_not_A'.1⟩, hv_not_A'.2.1⟩, hv_not_A'.2.2⟩
      let Bavail : Finset (Fin 16) := Finset.univ.filter fun w => inB3 x y z w = true
      have hB_sub : B ⊆ Bavail := by
        intro w hw
        have hwO : q4Even w = false := (Finset.mem_filter.mp hw).2
        have h2le := hB_degA' w hw
        have hcnt : (A'.filter fun u => q4Adj w u = true).card =
            (if q4Adj w x then 1 else 0) + (if q4Adj w y then 1 else 0) + (if q4Adj w z then 1 else 0) := by
          rw [hA'_eq, card_filter_three _ _ _ _ hxy hxz hyz]
        simp only [Bavail, inB3, Finset.mem_filter, Finset.mem_univ, true_and,
          Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, hwO, true_and]
        omega
      have hchk := q4_checkTriple_all i j k
      unfold checkTriple at hchk
      have hord : (i.1 < j.1 && j.1 < k.1) = true := by simp [hij, hjk]
      simp only [hord, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
        beq_iff_eq, Bool.or_eq_true, any16_eq_true, all16_eq_true, decide_eq_true_eq,
        Bool.not_eq_true'] at hchk
      rcases hchk with ⟨hB4, hdeg3 | ⟨⟨v0, hv0C⟩, hCall⟩⟩
      · have hBcard : Bavail.card = 4 := by rw [← count16_eq_card]; exact hB4
        have hB_eq : B = Bavail := Finset.eq_of_subset_of_card_le hB_sub (by omega)
        rcases hdeg3 with ⟨v, hvA, hv3⟩
        have hvT : v ∈ T := (Finset.mem_filter.mp ((hinA3 v).mp hvA)).1
        rw [deg4_eq_card_filter (inB3 x y z) Bavail (fun u => by simp [Bavail]) v, ← hB_eq] at hv3
        have hsub : (B.filter fun u => q4Adj v u = true) ⊆ (T.filter fun u => q4Adj v u = true) :=
          fun u hu => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1,
            (Finset.mem_filter.mp hu).2⟩
        have hle2 := hTdeg v hvT
        have := Finset.card_le_card hsub
        omega
      · have hBcard : Bavail.card = 4 := by rw [← count16_eq_card]; exact hB4
        have hB_eq : B = Bavail := Finset.eq_of_subset_of_card_le hB_sub (by omega)
        have hT_eq_S : ∀ v : Fin 16, inS3 x y z v = true ↔ v ∈ T := by
          intro v
          simp only [inS3, Bool.or_eq_true, hinA3]
          constructor
          · rintro (hvA | hvB)
            · exact (Finset.mem_filter.mp hvA).1
            · have : v ∈ B := hB_eq ▸ (by simp [Bavail, hvB])
              exact (Finset.mem_filter.mp this).1
          · intro hvT
            cases hev : q4Even v
            · right
              have : v ∈ Bavail := hB_eq ▸ Finset.mem_filter.mpr ⟨hvT, hev⟩
              exact (Finset.mem_filter.mp this).2
            · left; exact Finset.mem_filter.mpr ⟨hvT, hev⟩
        let C : Finset (Fin 16) := Finset.univ.filter fun v => inC3 x y z v = true
        have hC_sub : C ⊆ T := by
          intro v hv
          simp only [C, inC3, Finset.mem_filter, Finset.mem_univ, true_and,
            Bool.and_eq_true] at hv
          exact (hT_eq_S v).mp hv.1
        have hC_ne : C.Nonempty := ⟨v0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0C⟩⟩
        obtain ⟨v, hvC, hv1⟩ := hTacyc C hC_sub hC_ne
        have hvC_true : inC3 x y z v = true := (Finset.mem_filter.mp hvC).2
        have hv2 : 2 ≤ deg4 (inC3 x y z) v := by
          rcases hCall v with hfalse | h2
          · rw [hvC_true] at hfalse; exact Bool.noConfusion hfalse
          · exact h2
        rw [deg4_eq_card_filter (inC3 x y z) C (fun u => by simp [C]) v] at hv2
        omega
  by_contra hSgt8
  let Se := S.filter fun v => q4Even v = true
  let So := S.filter fun v => q4Even v = false
  have hS_split : S.card = Se.card + So.card := by
    have hunion : S = Se ∪ So := by
      ext v; simp only [Se, So, Finset.mem_union, Finset.mem_filter]
      cases h : q4Even v <;> simp
    have hdisj : Disjoint Se So := by
      rw [Finset.disjoint_left]; intro v h1 h2
      simp only [Se, So, Finset.mem_filter] at h1 h2
      rw [h1.2] at h2; exact Bool.noConfusion h2.2
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  by_cases h5 : 5 ≤ Se.card
  · exact hSgt8 (hhalf S hdeg hacyc h5)
  · have h5o : 5 ≤ So.card := by omega
    have hflip_invol : Function.Involutive q4Nbr0 := q4Nbr0_invol
    have hflip_inj : Function.Injective q4Nbr0 := hflip_invol.injective
    let S' : Finset (Fin 16) := S.image q4Nbr0
    have hS'_card : S'.card = S.card := Finset.card_image_of_injective S hflip_inj
    have hS'_deg : ∀ v ∈ S', (S'.filter fun u => q4Adj v u = true).card ≤ 2 := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
      have hbij : (S'.filter fun u => q4Adj (q4Nbr0 x) u = true).card =
          (S.filter fun u => q4Adj x u = true).card := by
        refine Finset.card_bij (fun u _ => q4Nbr0 u) ?_ ?_ ?_
        · intro u hu
          simp only [S', Finset.mem_filter, Finset.mem_image] at hu ⊢
          rcases hu with ⟨⟨y, hy, rfl⟩, hadj⟩
          rw [hflip_invol y]
          exact ⟨hy, by rwa [q4Adj_nbr0] at hadj⟩
        · intro a _ b _ h; exact hflip_inj h
        · intro y hy
          simp only [Finset.mem_filter] at hy
          refine ⟨q4Nbr0 y, ?_, hflip_invol y⟩
          simp only [S', Finset.mem_filter, Finset.mem_image]
          exact ⟨⟨y, hy.1, rfl⟩, by simpa [q4Adj_nbr0] using hy.2⟩
      rw [hbij]
      exact hdeg x hx
    have hS'_acyc : ∀ C : Finset (Fin 16), C ⊆ S' → C.Nonempty →
        ∃ v ∈ C, (C.filter fun u => q4Adj v u = true).card ≤ 1 := by
      intro C hCS' hCne
      let C0 : Finset (Fin 16) := C.image q4Nbr0
      have hC0_sub : C0 ⊆ S := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
        rcases Finset.mem_image.mp (hCS' hu) with ⟨y, hy, hyu⟩
        rw [← hyu, hflip_invol]
        exact hy
      obtain ⟨x, hxC0, hx1⟩ := hacyc C0 hC0_sub (hCne.image q4Nbr0)
      rcases Finset.mem_image.mp hxC0 with ⟨v, hvC, rfl⟩
      refine ⟨v, hvC, ?_⟩
      have hbij : (C.filter fun u => q4Adj v u = true).card =
          (C0.filter fun u => q4Adj (q4Nbr0 v) u = true).card := by
        refine Finset.card_bij (fun u _ => q4Nbr0 u) ?_ ?_ ?_
        · intro u hu
          simp only [C0, Finset.mem_filter, Finset.mem_image] at hu ⊢
          exact ⟨⟨u, hu.1, rfl⟩, by simpa [q4Adj_nbr0] using hu.2⟩
        · intro a _ b _ h; exact hflip_inj h
        · intro y hy
          simp only [C0, Finset.mem_filter, Finset.mem_image] at hy
          rcases hy with ⟨⟨u, huC, rfl⟩, hadj⟩
          refine ⟨u, ?_, rfl⟩
          simp only [Finset.mem_filter]
          exact ⟨huC, by rwa [q4Adj_nbr0] at hadj⟩
      rw [hbij]
      exact hx1
    have hS'_even : 5 ≤ (S'.filter fun v => q4Even v = true).card := by
      have hbij : So.card = (S'.filter fun v => q4Even v = true).card := by
        refine Finset.card_bij (fun x _ => q4Nbr0 x) ?_ ?_ ?_
        · intro x hx
          simp only [So, S', Finset.mem_filter, Finset.mem_image] at hx ⊢
          exact ⟨⟨x, hx.1, rfl⟩, by simp [q4Even_nbr0, hx.2]⟩
        · intro a _ b _ h; exact hflip_inj h
        · intro v hv
          simp only [S', Finset.mem_filter, Finset.mem_image] at hv
          rcases hv with ⟨⟨x, hx, rfl⟩, hev⟩
          refine ⟨x, ?_, rfl⟩
          simp only [So, Finset.mem_filter]
          have : q4Even x = false := by
            have h0 := q4Even_nbr0 x
            rw [hev] at h0
            cases h : q4Even x
            · rfl
            · rw [h] at h0; cases h0
          exact ⟨hx, this⟩
      omega
    have hle := hhalf S' hS'_deg hS'_acyc hS'_even
    omega

/-- In an induced path `P` of length `k`, every adjacent pair in `P.support` consists of
consecutive vertices along `P`. -/
private lemma induced_path_adj_consecutive {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u v : V} {P : G.Walk u v} (hPath : P.IsPath) (hInd : P.toSubgraph.IsInduced)
    {i j : ℕ} (hi : i ≤ P.length) (hj : j ≤ P.length)
    (hadj : G.Adj (P.getVert i) (P.getVert j)) :
    i + 1 = j ∨ j + 1 = i := by
  have hi_mem : P.getVert i ∈ P.toSubgraph.verts := by
    simp [SimpleGraph.Walk.getVert_mem_support]
  have hj_mem : P.getVert j ∈ P.toSubgraph.verts := by
    simp [SimpleGraph.Walk.getVert_mem_support]
  have hsub_adj : P.toSubgraph.Adj (P.getVert i) (P.getVert j) :=
    hInd hi_mem hj_mem hadj
  have hedge : s(P.getVert i, P.getVert j) ∈ P.edges :=
    SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mp hsub_adj
  have haux : ∀ {a b : V} (Q : G.Walk a b), Q.IsPath →
      ∀ {p q : ℕ}, p ≤ Q.length → q ≤ Q.length →
      s(Q.getVert p, Q.getVert q) ∈ Q.edges → p + 1 = q ∨ q + 1 = p := by
    intro a b Q
    induction Q with
    | nil =>
      intro _ _ _ _ _ he; simp at he
    | @cons a c b hac Q' ih =>
      intro hQ p q hp hq he
      have hQ' : Q'.IsPath := hQ.of_cons
      have ha_not : a ∉ Q'.support := by
        have hnd := hQ.support_nodup
        simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1
      simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
      rcases he with heq | hmem
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hp0 : p = 0 := by
            cases p with
            | zero => rfl
            | succ p' =>
              simp only [SimpleGraph.Walk.getVert_cons_succ] at h1
              exact absurd (h1 ▸ SimpleGraph.Walk.getVert_mem_support Q' p') ha_not
          have hq1 : q = 1 := by
            cases q with
            | zero =>
              simp only [SimpleGraph.Walk.getVert_zero] at h2
              exact absurd h2 hac.ne
            | succ q' =>
              simp only [SimpleGraph.Walk.length_cons] at hq
              simp only [SimpleGraph.Walk.getVert_cons_succ] at h2
              have hq'0 : q' = 0 := by
                have hnd := hQ'.support_nodup
                have hlen : Q'.support.length = Q'.length + 1 := SimpleGraph.Walk.length_support Q'
                have hget : Q'.support[q']'(by omega) = Q'.support[0]'(by omega) := by
                  rw [← SimpleGraph.Walk.getVert_eq_support_getElem Q' (by omega),
                    ← SimpleGraph.Walk.getVert_eq_support_getElem Q' (by omega), h2,
                    SimpleGraph.Walk.getVert_zero]
                exact (List.Nodup.getElem_inj_iff hnd).mp hget
              omega
          omega
        · have hq0 : q = 0 := by
            cases q with
            | zero => rfl
            | succ q' =>
              simp only [SimpleGraph.Walk.getVert_cons_succ] at h2
              exact absurd (h2 ▸ SimpleGraph.Walk.getVert_mem_support Q' q') ha_not
          have hp1 : p = 1 := by
            cases p with
            | zero =>
              simp only [SimpleGraph.Walk.getVert_zero] at h1
              exact absurd h1 hac.ne
            | succ p' =>
              simp only [SimpleGraph.Walk.length_cons] at hp
              simp only [SimpleGraph.Walk.getVert_cons_succ] at h1
              have hp'0 : p' = 0 := by
                have hnd := hQ'.support_nodup
                have hlen : Q'.support.length = Q'.length + 1 := SimpleGraph.Walk.length_support Q'
                have hget : Q'.support[p']'(by omega) = Q'.support[0]'(by omega) := by
                  rw [← SimpleGraph.Walk.getVert_eq_support_getElem Q' (by omega),
                    ← SimpleGraph.Walk.getVert_eq_support_getElem Q' (by omega), h1,
                    SimpleGraph.Walk.getVert_zero]
                exact (List.Nodup.getElem_inj_iff hnd).mp hget
              omega
          omega
      · have hp_ne0 : p ≠ 0 := by
          rintro rfl
          have ha_in : a ∈ Q'.support :=
            SimpleGraph.Walk.fst_mem_support_of_mem_edges Q' hmem
          exact ha_not ha_in
        have hq_ne0 : q ≠ 0 := by
          rintro rfl
          have ha_in : a ∈ Q'.support :=
            SimpleGraph.Walk.snd_mem_support_of_mem_edges Q' hmem
          exact ha_not ha_in
        obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp_ne0
        obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq_ne0
        simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.getVert_cons_succ] at hp hq hmem
        rcases ih hQ' (by omega) (by omega) hmem with h | h <;> omega
  exact haux P hPath hi hj hedge

private lemma snake_path_properties {n : ℕ} {u v : Finset (Fin n)}
    {P : (Hypercube n).Walk u v} (hPath : P.IsPath) (hInd : P.toSubgraph.IsInduced) :
    let U : Finset (Finset (Fin n)) := P.support.toFinset
    U.card = P.length + 1 ∧
    (∀ x ∈ U, (U.filter fun y => (Hypercube n).Adj x y).card ≤ 2) ∧
    (∀ C : Finset (Finset (Fin n)), C ⊆ U → C.Nonempty →
      ∃ x ∈ C, (C.filter fun y => (Hypercube n).Adj x y).card ≤ 1) := by
  intro U
  have hU_card : U.card = P.length + 1 := by
    rw [List.toFinset_card_of_nodup hPath.support_nodup, SimpleGraph.Walk.length_support]
  have hidx_of_mem : ∀ x ∈ U, ∃ i ≤ P.length, P.getVert i = x := by
    intro x hx
    have hmem : x ∈ P.support := List.mem_toFinset.mp hx
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
    rw [SimpleGraph.Walk.length_support] at hi
    refine ⟨i, by omega, ?_⟩
    rw [SimpleGraph.Walk.getVert_eq_support_getElem P (by omega)]
    exact hget
  refine ⟨hU_card, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := hidx_of_mem x hx
    have hsub : (U.filter fun y => (Hypercube n).Adj (P.getVert i) y) ⊆
        ({P.getVert (i - 1), P.getVert (i + 1)} : Finset (Finset (Fin n))) := by
      intro y hy
      simp only [Finset.mem_filter] at hy
      obtain ⟨j, hj, rfl⟩ := hidx_of_mem y hy.1
      rcases induced_path_adj_consecutive hPath hInd hi hj hy.2 with h1 | h2
      · simp [← h1]
      · have : j = i - 1 := by omega
        simp [this]
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · intro C hCU hCne
    let Idx : Finset ℕ := (Finset.range (P.length + 1)).filter fun i => P.getVert i ∈ C
    have hIdx_ne : Idx.Nonempty := by
      rcases hCne with ⟨x, hxC⟩
      obtain ⟨i, hi, rfl⟩ := hidx_of_mem x (hCU hxC)
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hxC⟩⟩
    let i0 : ℕ := Idx.min' hIdx_ne
    have hi0_mem : i0 ∈ Idx := Finset.min'_mem Idx hIdx_ne
    have hi0_le : i0 ≤ P.length := by
      have := Finset.mem_range.mp (Finset.mem_filter.mp hi0_mem).1; omega
    have hi0_C : P.getVert i0 ∈ C := (Finset.mem_filter.mp hi0_mem).2
    refine ⟨P.getVert i0, hi0_C, ?_⟩
    have hsub : (C.filter fun y => (Hypercube n).Adj (P.getVert i0) y) ⊆ {P.getVert (i0 + 1)} := by
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_singleton] at hy ⊢
      obtain ⟨j, hj, rfl⟩ := hidx_of_mem y (hCU hy.1)
      have hj_Idx : j ∈ Idx := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hy.1⟩
      have hi0_le_j : i0 ≤ j := Finset.min'_le Idx j hj_Idx
      rcases induced_path_adj_consecutive hPath hInd hi0_le hj hy.2 with h1 | h2
      · rw [h1]
      · omega
    exact (Finset.card_le_card hsub).trans (by simp)

/-- Encoding the first 4 bits of `s : Finset (Fin n)` into `Fin 16` when `4 ≤ n`. -/
private def lowBits {n : ℕ} (hn : 4 ≤ n) (s : Finset (Fin n)) : Fin 16 :=
  ⟨(if (⟨0, by omega⟩ : Fin n) ∈ s then 1 else 0) +
   (if (⟨1, by omega⟩ : Fin n) ∈ s then 2 else 0) +
   (if (⟨2, by omega⟩ : Fin n) ∈ s then 4 else 0) +
   (if (⟨3, by omega⟩ : Fin n) ∈ s then 8 else 0), by split_ifs <;> omega⟩

/-- The upper bits (coordinates `≥ 4`) of `s : Finset (Fin n)`. -/
private def highBits {n : ℕ} (s : Finset (Fin n)) : Finset (Fin n) :=
  s.filter fun i => 4 ≤ i.1

private lemma lowBits_eq_and_highBits_eq_imp_eq {n : ℕ} (hn : 4 ≤ n) {a b : Finset (Fin n)}
    (hl : lowBits hn a = lowBits hn b) (hh : highBits a = highBits b) : a = b := by
  have h0lt : 0 < n := by omega
  have h1lt : 1 < n := by omega
  have h2lt : 2 < n := by omega
  have h3lt : 3 < n := by omega
  have hv := congrArg Fin.val hl
  simp only [lowBits] at hv
  have hbit0 : (⟨0, h0lt⟩ : Fin n) ∈ a ↔ (⟨0, h0lt⟩ : Fin n) ∈ b := by
    split_ifs at hv <;> simp_all
  have hbit1 : (⟨1, h1lt⟩ : Fin n) ∈ a ↔ (⟨1, h1lt⟩ : Fin n) ∈ b := by
    split_ifs at hv <;> simp_all
  have hbit2 : (⟨2, h2lt⟩ : Fin n) ∈ a ↔ (⟨2, h2lt⟩ : Fin n) ∈ b := by
    split_ifs at hv <;> simp_all
  have hbit3 : (⟨3, h3lt⟩ : Fin n) ∈ a ↔ (⟨3, h3lt⟩ : Fin n) ∈ b := by
    split_ifs at hv <;> simp_all
  ext i
  by_cases hi : 4 ≤ i.1
  · have hmem : i ∈ highBits a ↔ i ∈ highBits b := by rw [hh]
    simpa [highBits, hi] using hmem
  · have hi4 : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3 := by omega
    rcases hi4 with h0 | h1 | h2 | h3
    · rw [show i = ⟨0, h0lt⟩ from Fin.ext h0]; exact hbit0
    · rw [show i = ⟨1, h1lt⟩ from Fin.ext h1]; exact hbit1
    · rw [show i = ⟨2, h2lt⟩ from Fin.ext h2]; exact hbit2
    · rw [show i = ⟨3, h3lt⟩ from Fin.ext h3]; exact hbit3

private lemma q4Adj_lowBits_iff {n : ℕ} (hn : 4 ≤ n) {a b : Finset (Fin n)}
    (hh : highBits a = highBits b) :
    q4Adj (lowBits hn a) (lowBits hn b) = true ↔ (Hypercube n).Adj a b := by
  rw [hypercube_adj_iff]
  have hsd_sub : a ∆ b ⊆ {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩} := by
    intro i hi
    by_contra hnot
    have hi4 : 4 ≤ i.1 := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff] at hnot
      omega
    have heq : i ∈ a ↔ i ∈ b := by
      have : i ∈ highBits a ↔ i ∈ highBits b := by rw [hh]
      simpa [highBits, hi4] using this
    rw [Finset.mem_symmDiff] at hi
    tauto
  have hsd_card : (a ∆ b).card =
      (if decide ((⟨0, by omega⟩ : Fin n) ∈ a) ≠ decide ((⟨0, by omega⟩ : Fin n) ∈ b) then 1 else 0) +
      (if decide ((⟨1, by omega⟩ : Fin n) ∈ a) ≠ decide ((⟨1, by omega⟩ : Fin n) ∈ b) then 1 else 0) +
      (if decide ((⟨2, by omega⟩ : Fin n) ∈ a) ≠ decide ((⟨2, by omega⟩ : Fin n) ∈ b) then 1 else 0) +
      (if decide ((⟨3, by omega⟩ : Fin n) ∈ a) ≠ decide ((⟨3, by omega⟩ : Fin n) ∈ b) then 1 else 0) := by
    let idx4 : Finset (Fin n) := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩}
    have heq : a ∆ b = idx4.filter fun i => i ∈ a ∆ b := by
      ext i
      simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨hsd_sub h, h⟩, fun h => h.2⟩
    rw [heq]
    have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    have h02 : (⟨0, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
    have h03 : (⟨0, by omega⟩ : Fin n) ≠ ⟨3, by omega⟩ := by simp [Fin.ext_iff]
    have h12 : (⟨1, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
    have h13 : (⟨1, by omega⟩ : Fin n) ≠ ⟨3, by omega⟩ := by simp [Fin.ext_iff]
    have h23 : (⟨2, by omega⟩ : Fin n) ≠ ⟨3, by omega⟩ := by simp [Fin.ext_iff]
    have hmem_iff : ∀ i : Fin n, (i ∈ a ∆ b) ↔ (decide (i ∈ a) ≠ decide (i ∈ b)) := by
      intro i; rw [Finset.mem_symmDiff]
      by_cases ha : i ∈ a <;> by_cases hb : i ∈ b <;> simp [ha, hb]
    dsimp only [idx4]
    rw [card_filter_four _ _ _ _ _ h01 h02 h03 h12 h13 h23]
    simp only [hmem_iff]
  rw [hsd_card]
  have hdec : ∀ (a0 a1 a2 a3 b0 b1 b2 b3 : Bool),
      q4Adj
        ⟨(if a0 then 1 else 0) + (if a1 then 2 else 0) + (if a2 then 4 else 0) + (if a3 then 8 else 0),
          by cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> decide⟩
        ⟨(if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) + (if b3 then 8 else 0),
          by cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide⟩ = true ↔
      ((if a0 ≠ b0 then 1 else 0) + (if a1 ≠ b1 then 1 else 0) +
       (if a2 ≠ b2 then 1 else 0) + (if a3 ≠ b3 then 1 else 0) = 1) := by decide
  simpa [lowBits] using hdec
    (decide ((⟨0, by omega⟩ : Fin n) ∈ a)) (decide ((⟨1, by omega⟩ : Fin n) ∈ a))
    (decide ((⟨2, by omega⟩ : Fin n) ∈ a)) (decide ((⟨3, by omega⟩ : Fin n) ∈ a))
    (decide ((⟨0, by omega⟩ : Fin n) ∈ b)) (decide ((⟨1, by omega⟩ : Fin n) ∈ b))
    (decide ((⟨2, by omega⟩ : Fin n) ∈ b)) (decide ((⟨3, by omega⟩ : Fin n) ∈ b))

private lemma snake_length_le {n : ℕ} (hn : 1 ≤ n) {S : Subgraph (Hypercube n)} {k : ℕ}
    (hS : IsSnakeInGraphOfLength (Hypercube n) S k) :
    k ≤ 2 ^ (n - 1) := by
  rcases hS with ⟨hInd, u, v, P, hPath, rfl, rfl⟩
  have hprops := snake_path_properties hPath hInd
  dsimp only at hprops
  set U : Finset (Finset (Fin n)) := P.support.toFinset
  obtain ⟨hUcard, hUdeg, hUacyc⟩ := hprops
  by_cases hn4 : 4 ≤ n
  · let HiSpace : Finset (Finset (Fin n)) :=
      (Finset.univ.filter fun i : Fin n => 4 ≤ i.1).powerset
    have hHi_card : HiSpace.card = 2 ^ (n - 4) := by
      rw [Finset.card_powerset]
      congr 1
      have hbij : (Finset.univ.filter fun i : Fin n => 4 ≤ i.1).card = n - 4 := by
        refine (Finset.card_bij
          (fun i hi => (⟨i.1 - 4, by have := (Finset.mem_filter.mp hi).2; omega⟩ : Fin (n - 4)))
          (fun _ _ => Finset.mem_univ _)
          (fun a ha b hb h => by
            have ha' := (Finset.mem_filter.mp ha).2
            have hb' := (Finset.mem_filter.mp hb).2
            have hv := congrArg Fin.val h; dsimp at hv
            exact Fin.ext (by omega))
          (fun j _ => ⟨⟨j.1 + 4, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by ext; dsimp; omega⟩)).trans
          (by simp)
      exact hbij
    have hmaps : ∀ a ∈ U, highBits a ∈ HiSpace := fun a _ =>
      Finset.mem_powerset.mpr fun i hi =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
    have hsum := Finset.card_eq_sum_card_fiberwise (f := highBits) (s := U) (t := HiSpace) hmaps
    have hfiber : ∀ h ∈ HiSpace, (U.filter fun a => highBits a = h).card ≤ 8 := by
      intro h _
      let F := U.filter fun a => highBits a = h
      let S4 : Finset (Fin 16) := F.image (lowBits hn4)
      have hinj : Set.InjOn (lowBits hn4) (F : Set (Finset (Fin n))) := by
        intro a ha b hb hl
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        exact lowBits_eq_and_highBits_eq_imp_eq hn4 hl (ha'.trans hb'.symm)
      have hF_eq : F.card = S4.card := (Finset.card_image_of_injOn hinj).symm
      rw [hF_eq]
      apply q4_linear_forest_le_eight S4
      · intro x hx
        rcases Finset.mem_image.mp hx with ⟨a, haF, rfl⟩
        have hbij : (S4.filter fun y => q4Adj (lowBits hn4 a) y = true).card =
            (F.filter fun b => (Hypercube n).Adj a b).card := by
          refine (Finset.card_bij (fun b _ => lowBits hn4 b) ?_ ?_ ?_).symm
          · intro b hb
            simp only [Finset.mem_filter] at hb ⊢
            have ha_h := (Finset.mem_filter.mp haF).2
            have hb_h := (Finset.mem_filter.mp hb.1).2
            exact ⟨Finset.mem_image_of_mem _ hb.1, (q4Adj_lowBits_iff hn4 (ha_h.trans hb_h.symm)).mpr hb.2⟩
          · intro b₁ hb₁ b₂ hb₂ heq
            exact hinj (Finset.mem_filter.mp hb₁).1 (Finset.mem_filter.mp hb₂).1 heq
          · intro y hy
            simp only [Finset.mem_filter] at hy
            rcases Finset.mem_image.mp hy.1 with ⟨b, hbF, rfl⟩
            have ha_h := (Finset.mem_filter.mp haF).2
            have hb_h := (Finset.mem_filter.mp hbF).2
            exact ⟨b, Finset.mem_filter.mpr ⟨hbF, (q4Adj_lowBits_iff hn4 (ha_h.trans hb_h.symm)).mp hy.2⟩, rfl⟩
        rw [hbij]
        have hsub : (F.filter fun b => (Hypercube n).Adj a b) ⊆
            (U.filter fun b => (Hypercube n).Adj a b) :=
          fun b hb => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1,
            (Finset.mem_filter.mp hb).2⟩
        exact (Finset.card_le_card hsub).trans (hUdeg a (Finset.mem_filter.mp haF).1)
      · intro C hCS4 hCne
        let Cpre : Finset (Finset (Fin n)) := F.filter fun a => lowBits hn4 a ∈ C
        have hCpre_sub : Cpre ⊆ U := fun a ha =>
          (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
        have hCpre_ne : Cpre.Nonempty := by
          rcases hCne with ⟨x, hxC⟩
          rcases Finset.mem_image.mp (hCS4 hxC) with ⟨a, haF, rfl⟩
          exact ⟨a, Finset.mem_filter.mpr ⟨haF, hxC⟩⟩
        obtain ⟨a, haCpre, ha1⟩ := hUacyc Cpre hCpre_sub hCpre_ne
        have haF : a ∈ F := (Finset.mem_filter.mp haCpre).1
        have haC : lowBits hn4 a ∈ C := (Finset.mem_filter.mp haCpre).2
        refine ⟨lowBits hn4 a, haC, ?_⟩
        have hbij : (C.filter fun y => q4Adj (lowBits hn4 a) y = true).card =
            (Cpre.filter fun b => (Hypercube n).Adj a b).card := by
          refine (Finset.card_bij (fun b _ => lowBits hn4 b) ?_ ?_ ?_).symm
          · intro b hb
            simp only [Cpre, Finset.mem_filter] at hb ⊢
            have ha_h := (Finset.mem_filter.mp haF).2
            have hb_h := (Finset.mem_filter.mp hb.1.1).2
            exact ⟨hb.1.2, (q4Adj_lowBits_iff hn4 (ha_h.trans hb_h.symm)).mpr hb.2⟩
          · intro b₁ hb₁ b₂ hb₂ heq
            exact hinj (Finset.mem_filter.mp (Finset.mem_filter.mp hb₁).1).1
              (Finset.mem_filter.mp (Finset.mem_filter.mp hb₂).1).1 heq
          · intro y hy
            simp only [Finset.mem_filter] at hy
            rcases Finset.mem_image.mp (hCS4 hy.1) with ⟨b, hbF, rfl⟩
            have ha_h := (Finset.mem_filter.mp haF).2
            have hb_h := (Finset.mem_filter.mp hbF).2
            exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hbF, hy.1⟩,
              (q4Adj_lowBits_iff hn4 (ha_h.trans hb_h.symm)).mp hy.2⟩, rfl⟩
        rw [hbij]
        exact ha1
    have hbd : U.card ≤ 8 * 2 ^ (n - 4) := by
      calc U.card = ∑ h ∈ HiSpace, (U.filter fun a => highBits a = h).card := hsum
        _ ≤ ∑ _h ∈ HiSpace, 8 := Finset.sum_le_sum hfiber
        _ = 8 * 2 ^ (n - 4) := by rw [Finset.sum_const, smul_eq_mul, mul_comm, hHi_card]
    have hpow : 8 * 2 ^ (n - 4) = 2 ^ (n - 1) := by
      have : n - 1 = (n - 4) + 3 := by omega
      rw [this, pow_add, mul_comm]
      norm_num
    omega
  · have hn_cases : n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases hn_cases with rfl | rfl | rfl
    · have hcard : U.card ≤ 2 := by
        calc U.card ≤ Fintype.card (Finset (Fin 1)) := Finset.card_le_univ _
          _ = 2 := by decide
      omega
    · have hcard : U.card ≤ 3 := by
        by_contra h4
        have hle4 : U.card ≤ 4 := by
          calc U.card ≤ Fintype.card (Finset (Fin 2)) := Finset.card_le_univ _
            _ = 4 := by decide
        have hUuniv : U = Finset.univ := Finset.eq_univ_of_card U (by
          rw [show Fintype.card (Finset (Fin 2)) = 4 by decide]; omega)
        obtain ⟨x, _, hx1⟩ := hUacyc Finset.univ (by rw [hUuniv]) Finset.univ_nonempty
        have h2 : ∀ a : Finset (Fin 2), (Finset.univ.filter fun b => (a ∆ b).card = 1).card = 2 := by
          decide
        have heq : (Finset.univ.filter fun y => (Hypercube 2).Adj x y).card = 2 := by
          have hfeq : (Finset.univ.filter fun y => (Hypercube 2).Adj x y) =
              (Finset.univ.filter fun b => (x ∆ b).card = 1) := by
            ext y; simp [hypercube_adj_iff]
          rw [hfeq]
          exact h2 x
        omega
      omega
    · have h3reg : ∀ a : Finset (Fin 3),
          (Finset.univ.filter fun b => (Hypercube 3).Adj a b).card = 3 := by
        have h3 : ∀ a : Finset (Fin 3), (Finset.univ.filter fun b => (a ∆ b).card = 1).card = 3 := by
          decide
        intro a
        have hfeq : (Finset.univ.filter fun b => (Hypercube 3).Adj a b) =
            (Finset.univ.filter fun b => (a ∆ b).card = 1) := by
          ext b; simp [hypercube_adj_iff]
        rw [hfeq]
        exact h3 a
      let Eout := (U ×ˢ (Finset.univ \ U)).filter fun p => (Hypercube 3).Adj p.1 p.2
      have hlower : ∑ a ∈ U, (3 - (U.filter fun b => (Hypercube 3).Adj a b).card) ≤ Eout.card := by
        have hcard_eq : Eout.card =
            ∑ a ∈ U, ((Finset.univ \ U).filter fun b => (Hypercube 3).Adj a b).card := by
          rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := Eout) (t := U)
            (fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)]
          refine Finset.sum_congr rfl fun a ha => ?_
          refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
          · intro p hp
            simp only [Eout, Finset.mem_filter, Finset.mem_product] at hp ⊢
            exact ⟨hp.1.1.2, hp.2 ▸ hp.1.2⟩
          · intro p₁ hp₁ p₂ hp₂ h2
            exact Prod.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) h2
          · intro b hb
            simp only [Finset.mem_filter] at hb
            exact ⟨(a, b), by simp [Eout, ha, hb.1, hb.2], rfl⟩
        rw [hcard_eq]
        refine Finset.sum_le_sum fun a _ => ?_
        have hsplit : (Finset.univ.filter fun b => (Hypercube 3).Adj a b) =
            (U.filter fun b => (Hypercube 3).Adj a b) ∪
            ((Finset.univ \ U).filter fun b => (Hypercube 3).Adj a b) := by
          ext b; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
            true_and]
          by_cases hb : b ∈ U <;> simp [hb]
        have hdisj : Disjoint (U.filter fun b => (Hypercube 3).Adj a b)
            ((Finset.univ \ U).filter fun b => (Hypercube 3).Adj a b) := by
          rw [Finset.disjoint_left]; intro b h1 h2
          exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1
        have htot := h3reg a
        rw [hsplit, Finset.card_union_of_disjoint hdisj] at htot
        omega
      have hupper : Eout.card ≤ 3 * (8 - U.card) := by
        have hcard_eq : Eout.card =
            ∑ b ∈ Finset.univ \ U, (U.filter fun a => (Hypercube 3).Adj a b).card := by
          rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (s := Eout) (t := Finset.univ \ U)
            (fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2)]
          refine Finset.sum_congr rfl fun b hb => ?_
          refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
          · intro p hp
            simp only [Eout, Finset.mem_filter, Finset.mem_product] at hp ⊢
            exact ⟨hp.1.1.1, hp.2 ▸ hp.1.2⟩
          · intro p₁ hp₁ p₂ hp₂ h1
            exact Prod.ext h1 ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm)
          · intro a ha
            simp only [Finset.mem_filter] at ha
            exact ⟨(a, b), by simp [Eout, ha.1, hb, ha.2], rfl⟩
        rw [hcard_eq]
        have hle3 : ∀ b ∈ Finset.univ \ U, (U.filter fun a => (Hypercube 3).Adj a b).card ≤ 3 := by
          intro b _
          calc (U.filter fun a => (Hypercube 3).Adj a b).card
              ≤ (Finset.univ.filter fun a => (Hypercube 3).Adj b a).card :=
                Finset.card_le_card fun a ha => by
                  have hadj : (Hypercube 3).Adj a b := (Finset.mem_filter.mp ha).2
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.symm⟩
            _ = 3 := h3reg b
        have hUle8 : U.card ≤ 8 := by
          calc U.card ≤ Fintype.card (Finset (Fin 3)) := Finset.card_le_univ _
            _ = 8 := by decide
        have hsdiff : (Finset.univ \ U).card = 8 - U.card := by
          have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U)
          have h2 : (Finset.univ : Finset (Finset (Fin 3))).card = 8 := by decide
          omega
        calc (∑ b ∈ Finset.univ \ U, (U.filter fun a => (Hypercube 3).Adj a b).card)
            ≤ ∑ _b ∈ Finset.univ \ U, 3 := Finset.sum_le_sum hle3
          _ = 3 * (8 - U.card) := by rw [Finset.sum_const, smul_eq_mul, hsdiff, mul_comm]
      have hUne : U.Nonempty := ⟨u, List.mem_toFinset.mpr P.start_mem_support⟩
      obtain ⟨a0, ha0U, ha01⟩ := hUacyc U (Finset.Subset.refl U) hUne
      have hsum_lb : U.card + 1 ≤ ∑ a ∈ U, (3 - (U.filter fun b => (Hypercube 3).Adj a b).card) := by
        rw [← Finset.add_sum_erase _ _ ha0U]
        have hrest : (U.erase a0).card ≤
            ∑ a ∈ U.erase a0, (3 - (U.filter fun b => (Hypercube 3).Adj a b).card) := by
          calc (U.erase a0).card = ∑ _a ∈ U.erase a0, 1 := by simp
            _ ≤ ∑ a ∈ U.erase a0, (3 - (U.filter fun b => (Hypercube 3).Adj a b).card) :=
                Finset.sum_le_sum fun a ha => by
                  have h2 := hUdeg a (Finset.mem_of_mem_erase ha)
                  omega
        have herase : (U.erase a0).card + 1 = U.card :=
          Finset.card_erase_add_one ha0U
        omega
      omega

end DanzerKleeProof

/--
For $n \geq 1$, an upper bound on the length of the longest snake in a box is $2^{n-1}$
(see Danzer–Klee 1967, Theorem B).
-/
theorem snake_upper_bound (n : ℕ) (hn : 1 ≤ n) : LongestSnakeInTheBox n ≤ 2 ^ (n - 1) := by
  unfold LongestSnakeInTheBox LongestSnakeInGraph
  exact csSup_le' fun k hk => by
    rcases hk with ⟨S, hS⟩
    exact snake_length_le hn hS

end SnakeInBox
