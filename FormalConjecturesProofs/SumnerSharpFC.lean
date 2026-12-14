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

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.Linarith

/-!
# Sharpness of Sumner's Universal Tournament Conjecture

Proves `SumnerUniversalTournamentConjecture.sumner_conjecture.variants.sharp`:
for every $n \ge 2$, there exist an $n$-vertex oriented tree $D$ (the out-star $K_{1, n-1}$) and a
$(2n - 3)$-vertex tournament $G$ (the regular circulant tournament on $\mathrm{Fin}(2n - 3)$) such
that $D$ does not embed into $G$, because every vertex of $G$ has out-degree $n - 2 < n - 1$.
-/

@[expose] public section

namespace Digraph

variable {V W : Type*}

/--
A **tournament** is a directed graph in which every pair of distinct vertices is connected
by exactly one directed edge.
-/
def IsTournament (G : Digraph V) : Prop :=
  (∀ v, ¬ G.Adj v v) ∧ (∀ u v, u ≠ v → (G.Adj u v ↔ ¬ G.Adj v u))

/--
An **orientation** of an undirected simple graph `H` is a digraph `D` whose edges
are obtained by directing each edge of `H` in exactly one direction.
-/
def IsOrientation (D : Digraph V) (H : SimpleGraph V) : Prop :=
  (∀ u v, D.Adj u v → H.Adj u v) ∧ (∀ u v, H.Adj u v → (D.Adj u v ↔ ¬ D.Adj v u))

variable [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/--
The type of digraph homomorphisms `D →g D'`.
A function `f : V → W` is a digraph homomorphism if `D.Adj u v → D'.Adj (f u) (f v)`.
Note that `f` is a general mapping and is not required to be injective.
-/
structure Hom (D : Digraph V) (D' : Digraph W) where
  toFun : V → W
  map_adj' : ∀ {u v : V}, D.Adj u v → D'.Adj (toFun u) (toFun v)

infixl:50 " →g " => Digraph.Hom

instance (D : Digraph V) (D' : Digraph W) : CoeFun (D →g D') (fun _ => V → W) :=
  ⟨Digraph.Hom.toFun⟩

end Digraph

namespace SumnerUniversalTournamentConjecture

/-- An **oriented tree**: a digraph that is an orientation of a tree. -/
def IsOrientedTree {W : Type*} (D : Digraph W) : Prop :=
  ∃ T : SimpleGraph W, T.IsTree ∧ D.IsOrientation T

/-- The digraph `D` **embeds** in `D'`: there is an injective digraph homomorphism `D →g D'`. -/
def Embeds {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    (D : Digraph W) (D' : Digraph V) : Prop :=
  ∃ f : D →g D', Function.Injective f

section SharpProof

/-- The undirected star graph on `Fin n` centered at `0`. -/
private def starGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := (u.1 = 0 ∧ v.1 ≠ 0) ∨ (v.1 = 0 ∧ u.1 ≠ 0)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1⟩

/-- The out-star digraph on `Fin n` with arcs from `0` to every nonzero vertex. -/
private def outStarDigraph (n : ℕ) : Digraph (Fin n) where
  Adj u v := u.1 = 0 ∧ v.1 ≠ 0

private instance (n : ℕ) : DecidableRel (outStarDigraph n).Adj :=
  fun u v => inferInstanceAs (Decidable (u.1 = 0 ∧ v.1 ≠ 0))

private lemma starGraph_isTree {n : ℕ} (hn : 2 ≤ n) : (starGraph n).IsTree := by
  let z : Fin n := ⟨0, by omega⟩
  have : Nonempty (Fin n) := ⟨z⟩
  have hconn : (starGraph n).Connected := by
    refine ⟨fun u v => ?_⟩
    have hreach : ∀ x : Fin n, (starGraph n).Reachable z x := fun x => by
      by_cases hx : x.1 = 0
      · have : x = z := Fin.ext hx
        subst this; exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable (Or.inl ⟨rfl, hx⟩)
    exact (hreach u).symm.trans (hreach v)
  have hacyc : (starGraph n).IsAcyclic := by
    intro u c hc
    have h3 : 3 ≤ c.length := hc.three_le_length
    have hget0 : c.getVert 0 = u := SimpleGraph.Walk.getVert_zero c
    have hadj01 : (starGraph n).Adj (c.getVert 0) (c.getVert 1) :=
      SimpleGraph.Walk.adj_getVert_succ c (by omega)
    have hadj12 : (starGraph n).Adj (c.getVert 1) (c.getVert 2) :=
      SimpleGraph.Walk.adj_getVert_succ c (by omega)
    have hadj23 : (starGraph n).Adj (c.getVert 2) (c.getVert 3) :=
      SimpleGraph.Walk.adj_getVert_succ c (by omega)
    have hnodup : c.support.tail.Nodup := hc.support_nodup
    have hlen_sup : c.support.length = c.length + 1 := SimpleGraph.Walk.length_support c
    have hlen_tail : c.support.tail.length = c.length := by
      rw [List.length_tail, hlen_sup]; omega
    have htail_get : ∀ i (hi : i < c.length),
        c.support.tail[i]'(by omega) = c.getVert (i + 1) := by
      intro i hi
      rw [List.getElem_tail, SimpleGraph.Walk.getVert_eq_support_getElem c (by omega)]
    by_cases hu0 : u.1 = 0
    · have h1ne : (c.getVert 1).1 ≠ 0 := by
        rw [hget0] at hadj01
        rcases hadj01 with ⟨_, h⟩ | ⟨_, h⟩
        · exact h
        · exact absurd hu0 h
      have h2eq : (c.getVert 2).1 = 0 := by
        rcases hadj12 with ⟨h, _⟩ | ⟨h, _⟩
        · exact absurd h h1ne
        · exact h
      have hne_end : c.getVert 2 ≠ c.getVert c.length := by
        intro heq
        have h1_eq : c.support.tail[1]'(by omega) = c.support.tail[c.length - 1]'(by omega) := by
          rw [htail_get 1 (by omega), htail_get (c.length - 1) (by omega),
            show c.length - 1 + 1 = c.length by omega]
          exact heq
        have hidx := (List.Nodup.getElem_inj_iff hnodup).mp h1_eq
        omega
      have hcend : c.getVert c.length = u := SimpleGraph.Walk.getVert_length c
      exact hne_end (Fin.ext (by rw [h2eq, hcend, hu0]))
    · have h1eq : (c.getVert 1).1 = 0 := by
        rw [hget0] at hadj01
        rcases hadj01 with ⟨h, _⟩ | ⟨h, _⟩
        · exact absurd h hu0
        · exact h
      have h2ne : (c.getVert 2).1 ≠ 0 := by
        rcases hadj12 with ⟨_, h⟩ | ⟨_, h⟩
        · exact h
        · exact absurd h1eq h
      have h3eq : (c.getVert 3).1 = 0 := by
        rcases hadj23 with ⟨h, _⟩ | ⟨h, _⟩
        · exact absurd h h2ne
        · exact h
      have h13 : c.support.tail[0]'(by omega) = c.support.tail[2]'(by omega) := by
        rw [htail_get 0 (by omega), htail_get 2 (by omega)]
        exact Fin.ext (by rw [h1eq, h3eq])
      have hidx := (List.Nodup.getElem_inj_iff hnodup).mp h13
      omega
  exact ⟨hconn, hacyc⟩

private lemma outStarDigraph_isOrientedTree {n : ℕ} (hn : 2 ≤ n) :
    IsOrientedTree (outStarDigraph n) := by
  refine ⟨starGraph n, starGraph_isTree hn, ?_, ?_⟩
  · intro u v h; exact Or.inl h
  · intro u v h
    rcases h with ⟨hu0, hv0⟩ | ⟨hv0, hu0⟩
    · simp [outStarDigraph, hu0, hv0]
    · simp [outStarDigraph, hu0, hv0]

/-- The regular circulant tournament on `Fin (2 * n - 3)`: `u → v` iff
`0 < (v + m - u) % m ≤ n - 2` where `m = 2 * n - 3`. -/
private def circulantTournament (n : ℕ) : Digraph (Fin (2 * n - 3)) where
  Adj u v :=
    let m := 2 * n - 3
    let d := (v.1 + m - u.1) % m
    0 < d ∧ d ≤ n - 2

private instance (n : ℕ) : DecidableRel (circulantTournament n).Adj :=
  fun u v => inferInstanceAs (Decidable
    (0 < (v.1 + (2 * n - 3) - u.1) % (2 * n - 3) ∧
      (v.1 + (2 * n - 3) - u.1) % (2 * n - 3) ≤ n - 2))

private lemma circulantTournament_isTournament {n : ℕ} (hn : 2 ≤ n) :
    (circulantTournament n).IsTournament := by
  set m := 2 * n - 3
  have hm : m = 2 * (n - 2) + 1 := by omega
  constructor
  · intro v h
    dsimp only [circulantTournament] at h
    have h0 : (v.1 + (2 * n - 3) - v.1) % (2 * n - 3) = 0 := by
      rw [Nat.add_sub_cancel_left]; exact Nat.mod_self _
    omega
  · intro u v huv
    have huv' : u.1 ≠ v.1 := fun h => huv (Fin.ext h)
    dsimp only [circulantTournament]
    set d1 := (v.1 + m - u.1) % m
    set d2 := (u.1 + m - v.1) % m
    have hsum : d1 + d2 = m := by
      have hu : u.1 < m := u.2
      have hv : v.1 < m := v.2
      by_cases hlt : u.1 < v.1
      · have hd1 : d1 = v.1 - u.1 := by
          change (v.1 + m - u.1) % m = v.1 - u.1
          rw [show v.1 + m - u.1 = (v.1 - u.1) + m by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        have hd2 : d2 = u.1 + m - v.1 := by
          change (u.1 + m - v.1) % m = u.1 + m - v.1
          exact Nat.mod_eq_of_lt (by omega)
        omega
      · have hgt : v.1 < u.1 := by omega
        have hd1 : d1 = v.1 + m - u.1 := by
          change (v.1 + m - u.1) % m = v.1 + m - u.1
          exact Nat.mod_eq_of_lt (by omega)
        have hd2 : d2 = u.1 - v.1 := by
          change (u.1 + m - v.1) % m = u.1 - v.1
          rw [show u.1 + m - v.1 = (u.1 - v.1) + m by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        omega
    have hd1_pos : 0 < d1 := by
      by_contra h0
      have hd1_eq : d1 = 0 := by omega
      have hd2_eq : d2 = m := by omega
      have hd2_lt : d2 < m := Nat.mod_lt _ (by omega)
      omega
    have hd2_pos : 0 < d2 := by
      by_contra h0
      have hd2_eq : d2 = 0 := by omega
      have hd1_eq : d1 = m := by omega
      have hd1_lt : d1 < m := Nat.mod_lt _ (by omega)
      omega
    omega

private lemma outStar_not_embeds_circulant {n : ℕ} (hn : 2 ≤ n) :
    ¬ Embeds (outStarDigraph n) (circulantTournament n) := by
  rintro ⟨f, hfinj⟩
  set m := 2 * n - 3
  let z : Fin n := ⟨0, by omega⟩
  let S : Finset (Fin n) := Finset.univ.erase z
  have hScard : S.card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ, Fintype.card_fin]
  by_cases hn2 : n = 2
  · subst hn2
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have hcard1 : Fintype.card (Fin (2 * 2 - 3)) = 1 := by decide
    have hsub : Subsingleton (Fin (2 * 2 - 3)) := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    exact h01 (hfinj (Subsingleton.elim (f 0) (f 1)))
  · have hn3 : 3 ≤ n := by omega
    let g' : S → Fin (n - 2) := fun ⟨i, hi⟩ =>
      have hadj : (circulantTournament n).Adj (f z) (f i) :=
        f.map_adj' ⟨rfl, fun h0 => (Finset.mem_erase.mp hi).1 (Fin.ext h0)⟩
      ⟨((f i).1 + (2 * n - 3) - (f z).1) % (2 * n - 3) - 1, by
        dsimp only [circulantTournament] at hadj; omega⟩
    have hg'_inj : Function.Injective g' := by
      rintro ⟨i, hi⟩ ⟨j, hj⟩ heq
      have hadj_i : (circulantTournament n).Adj (f z) (f i) :=
        f.map_adj' ⟨rfl, fun h0 => (Finset.mem_erase.mp hi).1 (Fin.ext h0)⟩
      have hadj_j : (circulantTournament n).Adj (f z) (f j) :=
        f.map_adj' ⟨rfl, fun h0 => (Finset.mem_erase.mp hj).1 (Fin.ext h0)⟩
      dsimp only [circulantTournament] at hadj_i hadj_j
      have hval : ((f i).1 + (2 * n - 3) - (f z).1) % (2 * n - 3) - 1 =
          ((f j).1 + (2 * n - 3) - (f z).1) % (2 * n - 3) - 1 := congrArg Fin.val heq
      have hmod_eq : ((f i).1 + m - (f z).1) % m = ((f j).1 + m - (f z).1) % m := by
        change ((f i).1 + (2 * n - 3) - (f z).1) % (2 * n - 3) =
          ((f j).1 + (2 * n - 3) - (f z).1) % (2 * n - 3)
        omega
      have hfi_eq : (f i).1 = (f j).1 := by
        have h1 : (f i).1 < m := (f i).2
        have h2 : (f j).1 < m := (f j).2
        have h3 : (f z).1 < m := (f z).2
        have hstep : ∀ a : ℕ, a < m →
            ((a + m - (f z).1) % m) = if (f z).1 ≤ a then a - (f z).1 else a + m - (f z).1 := by
          intro a ha
          split_ifs with hle
          · rw [show a + m - (f z).1 = (a - (f z).1) + m by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          · exact Nat.mod_eq_of_lt (by omega)
        rw [hstep (f i).1 h1, hstep (f j).1 h2] at hmod_eq
        split_ifs at hmod_eq <;> omega
      exact Subtype.ext (hfinj (Fin.ext hfi_eq))
    have hle := Fintype.card_le_of_injective g' hg'_inj
    rw [Fintype.card_coe, hScard, Fintype.card_fin] at hle
    omega

end SharpProof

/--
**The bound $2n - 2$ would be sharp.**

For every $n \ge 2$ there is an oriented tree on $n$ vertices — the out-star, with arcs from a
centre to the $n - 1$ other vertices — that embeds in no regular tournament on $2n - 3$ vertices:
every vertex of such a tournament has out-degree $n - 2 < n - 1$.
-/
theorem sumner_conjecture.variants.sharp (n : ℕ) (hn : 2 ≤ n) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (D : Digraph W) (_ : DecidableRel D.Adj),
      Fintype.card W = n ∧ IsOrientedTree D ∧
      ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : Digraph V) (_ : DecidableRel G.Adj),
        Fintype.card V = 2 * n - 3 ∧ G.IsTournament ∧ ¬ Embeds D G := by
  exact ⟨Fin n, inferInstance, inferInstance, outStarDigraph n, inferInstance,
    Fintype.card_fin n, outStarDigraph_isOrientedTree hn,
    Fin (2 * n - 3), inferInstance, inferInstance, circulantTournament n, inferInstance,
    Fintype.card_fin (2 * n - 3), circulantTournament_isTournament hn,
    outStar_not_embeds_circulant hn⟩

end SumnerUniversalTournamentConjecture
