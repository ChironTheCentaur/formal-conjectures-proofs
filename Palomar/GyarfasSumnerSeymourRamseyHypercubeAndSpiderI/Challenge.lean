/-
Copyright 2025-2026 The Formal Conjectures Authors.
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

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Order.Lattice.Nat

/-!
# Challenge: Gyárfás–Sumner (Radius 2), Seymour SNC, Small Ramsey, Hypercube EV, Spider, WOWII 16

Statement-only module reproducing verbatim 10 theorems and their supporting definitions from
`google-deepmind/formal-conjectures` @ `81d5b5b`:
- `GyarfasSumnerConjecture.gyarfas_sumner_conjecture.variants.radius_two` (Kierstead–Penrice 1994)
- `WrittenOnTheWallII.GraphConjecture16.conjecture16` (WOWII Conjecture 16)
- `Mathoverflow508539.mathoverflow_508539` (Durcik–Ivanisvili–Roos–Xie 2026, `EV ≥ 4^(n-1)`)
- `SidorenkoConjecture.tournament_anti_sidorenko_spider234` (Chen–Clemen–Noel 2026)
- `SeymourSecondNeighborhoodConjecture` (`chen_shen_yuster`, Chen–Shen–Yuster 2003;
  `min_outdegree_le_six`, Kaneko–Locke 2001)
- `RamseyNumbers.ramsey_number_three_three` (`R(3, 3) = 6`)
- `RamseyNumbers.ramsey_number_three_four` (`R(3, 4) = 9`)
- `RamseyNumbers.ramsey_number_three_five` (`R(3, 5) = 14`)
- `RamseyNumbers.ramsey_number_four_four` (`R(4, 4) = 18`)
-/

@[expose] public section

namespace GyarfasSumnerConjecture

/-- A class of graphs given by a forbidden induced subgraph `T` is **χ-bounded by `f`** if every
finite graph `G` with no induced copy of `T` satisfies `χ(G) ≤ f(ω(G))`. -/
def IsChiBoundedBy {W : Type} (T : SimpleGraph W) (f : ℕ → ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ¬ SimpleGraph.IsIndContained T G → G.chromaticNumber ≤ f G.cliqueNum

/-- Kierstead–Penrice (1994): every finite tree of radius at most `2` is `χ`-bounding. -/
theorem gyarfas_sumner_conjecture.variants.radius_two
    {W : Type} [Fintype W] [DecidableEq W] (T : SimpleGraph W) [DecidableRel T.Adj]
    (hT : T.IsTree) (hrad : ∃ c : W, ∀ w : W, T.dist c w ≤ 2) :
    ∃ f : ℕ → ℕ, IsChiBoundedBy T f := by
  sorry

end GyarfasSumnerConjecture

namespace SimpleGraph

open scoped Finset

section Wow16Defs

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Independence number of the neighbourhood of `v`. -/
noncomputable def indepNeighborsCard (G : SimpleGraph α) (v : α) : ℕ :=
  (G.induce (G.neighborSet v)).indepNum

/-- Size of a largest induced bipartite subgraph of `G`. -/
noncomputable def largestInducedBipartiteSubgraphSize (G : SimpleGraph α) : ℕ :=
  sSup { n | ∃ s : Finset α, (G.induce s).IsBipartite ∧ s.card = n }

/-- Size of a largest induced bipartite subgraph of `G`, cast to `ℝ`. -/
noncomputable def b (G : SimpleGraph α) : ℝ :=
  (largestInducedBipartiteSubgraphSize G : ℝ)

end Wow16Defs

section BoundaryDefs

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The edge boundary of `A`, with each crossing edge oriented from `A` to its complement. -/
def edgeBoundary (A : Finset V) : Finset (V × V) :=
  {p ∈ A ×ˢ Aᶜ | G.Adj p.1 p.2}

/-- The inner vertex boundary of `A`: vertices in `A` with a neighbor outside `A`. -/
def innerVertexBoundary (A : Finset V) : Finset V :=
  {v ∈ A | ∃ w ∉ A, G.Adj v w}

end BoundaryDefs

/-- The `n`-dimensional hypercube graph `Qₙ` on `Fin n → Bool`. -/
def hypercube (n : ℕ) : SimpleGraph (Fin n → Bool) where
  Adj u v := #{i | u i ≠ v i} = 1
  symm := ⟨fun _ _ h ↦ (congrArg Finset.card (Finset.filter_congr fun _ _ ↦ ne_comm)).trans h⟩
  loopless := ⟨fun _ h ↦ Nat.zero_ne_one
    ((Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun _ _ ↦ not_not.mpr rfl)).symm.trans
      h)⟩

instance (n : ℕ) : DecidableRel (hypercube n).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (#{i | u i ≠ v i} = 1))

/-- The two-color Ramsey number `R(G, H)`. -/
noncomputable def graphRamsey {α β : Type*} [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β) : ℕ :=
  sInf { n : ℕ | ∀ (C : SimpleGraph (Fin n)), G.IsContained C ∨ H.IsContained Cᶜ }

/-- The classical two-color Ramsey number `R(k, l) = R(K_k, K_l)`. -/
noncomputable def classicalRamsey (k l : ℕ) : ℕ :=
  graphRamsey (completeGraph (Fin k)) (completeGraph (Fin l))

end SimpleGraph

namespace WrittenOnTheWallII.GraphConjecture16

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

/-- WOWII Conjecture 16: `2 * (rad(G) - 1) + max_{v} α(N(v)) ≤ b(G)`. -/
theorem conjecture16 (G : SimpleGraph α) (h : G.Connected) :
    let maxL := (Finset.univ.image (fun v => indepNeighborsCard G v)).max' (by simp)
    let r := G.radius.toNat
    2 * ((r : ℝ) - 1) + (maxL : ℝ) ≤ b G := by
  sorry

end WrittenOnTheWallII.GraphConjecture16

namespace Mathoverflow508539

open SimpleGraph
open scoped Finset

/-- Durcik–Ivanisvili–Roos–Xie (2026): `EV ≥ 4^(n-1)` for half-size subsets of `Qₙ`. -/
theorem mathoverflow_508539 {n : ℕ} (A : Finset (Fin n → Bool))
    (hA : #A = 2 ^ (n - 1)) (hn : 0 < n) :
    4 ^ (n - 1) ≤ #((hypercube n).edgeBoundary A) *
      #((hypercube n).innerVertexBoundary A) := by
  sorry

end Mathoverflow508539

namespace Digraph

variable {V W : Type*}

/-- A tournament is a digraph in which every pair of distinct vertices has a unique arc. -/
def IsTournament (G : Digraph V) : Prop :=
  (∀ v, ¬ G.Adj v v) ∧ (∀ u v, u ≠ v → (G.Adj u v ↔ ¬ G.Adj v u))

/-- An orientation of an undirected simple graph `H`. -/
def IsOrientation (D : Digraph V) (H : SimpleGraph V) : Prop :=
  (∀ u v, D.Adj u v → H.Adj u v) ∧ (∀ u v, H.Adj u v → (D.Adj u v ↔ ¬ D.Adj v u))

variable [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- The type of digraph homomorphisms `D →g D'`. -/
structure Hom (D : Digraph V) (D' : Digraph W) where
  toFun : V → W
  map_adj' : ∀ {u v : V}, D.Adj u v → D'.Adj (toFun u) (toFun v)

infixl:50 " →g " => Digraph.Hom

instance (D : Digraph V) (D' : Digraph W) : CoeFun (D →g D') (fun _ => V → W) :=
  ⟨Digraph.Hom.toFun⟩

noncomputable instance (D : Digraph V) (D' : Digraph W) [DecidableRel D.Adj] [DecidableRel D'.Adj] :
    Fintype (D →g D') :=
  Fintype.ofInjective (fun f => f.toFun) (fun f g h => by cases f; cases g; congr)

/-- The number of homomorphisms from `D` to `D'`. -/
noncomputable def homCount (D : Digraph V) (D' : Digraph W)
    [DecidableRel D.Adj] [DecidableRel D'.Adj] : ℕ :=
  Fintype.card (D →g D')

/-- The homomorphism density $t_D(D') = \#\mathrm{Hom}(D, D') / |W|^{|V|}$. -/
noncomputable def homDensity (D : Digraph V) (D' : Digraph W)
    [DecidableRel D.Adj] [DecidableRel D'.Adj] : ℝ :=
  (homCount D D' : ℝ) / (Fintype.card W : ℝ) ^ (Fintype.card V)

end Digraph

namespace SidorenkoConjecture

open Finset SimpleGraph

open scoped Classical in
/-- The `(2,3,4)`-spider tree on 10 vertices. -/
def IsSpider234 {V : Type*} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj] :
    Prop :=
  T.IsTree ∧ Fintype.card V = 10 ∧
  ∃ (center l₁ l₂ l₃ : V),
    T.degree center = 3 ∧
    (∀ v, v ≠ center → T.degree v ≤ 2) ∧
    l₁ ≠ l₂ ∧ l₁ ≠ l₃ ∧ l₂ ≠ l₃ ∧
    T.degree l₁ = 1 ∧ T.degree l₂ = 1 ∧ T.degree l₃ = 1 ∧
    ({T.dist center l₁, T.dist center l₂, T.dist center l₃} : Multiset ℕ) = {2, 3, 4}

open scoped Classical in
/-- The `(2,3,4)`-spider tree admits a tournament anti-Sidorenko orientation. -/
theorem tournament_anti_sidorenko_spider234 {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hSpider : IsSpider234 T) :
    ∃ (D : Digraph V),
      D.IsOrientation T ∧
      ∀ {W : Type*} [Fintype W] [DecidableEq W] [Nonempty W]
        (G : Digraph W) [DecidableRel G.Adj],
        G.IsTournament →
        Digraph.homDensity D G ≤ (1 / 2 : ℝ) ^ T.edgeFinset.card := by
  sorry

end SidorenkoConjecture

namespace SeymourSecondNeighborhoodConjecture

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A digraph is an **oriented graph** if it has no loops and no pair of opposite arcs. -/
def IsOriented (D : Digraph V) : Prop :=
  (∀ v, ¬ D.Adj v v) ∧ ∀ u v, D.Adj u v → ¬ D.Adj v u

/-- The (first) out-neighbourhood `N⁺(v)` of `v`. -/
def outNeighbors (D : Digraph V) [DecidableRel D.Adj] (v : V) : Finset V :=
  univ.filter fun w => D.Adj v w

/-- The second out-neighbourhood `N⁺⁺(v)` of `v`. -/
def secondOutNeighbors (D : Digraph V) [DecidableRel D.Adj] (v : V) : Finset V :=
  univ.filter fun w => w ≠ v ∧ ¬ D.Adj v w ∧ ∃ u, D.Adj v u ∧ D.Adj u w

/-- Chen–Shen–Yuster (2003): every finite nonempty oriented graph has a vertex with
`|N⁺⁺(v)| ≥ γ |N⁺(v)|` where `2 γ³ + γ² = 1`, `γ > 0`. -/
theorem seymour_second_neighborhood_conjecture.variants.chen_shen_yuster
    {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] (D : Digraph V) [DecidableRel D.Adj]
    (hD : IsOriented D) (γ : ℝ) (hγ : 2 * γ ^ 3 + γ ^ 2 - 1 = 0) (hγ₀ : 0 < γ) :
    ∃ v, γ * (outNeighbors D v).card ≤ (secondOutNeighbors D v).card := by
  sorry

/-- Kaneko–Locke (2001): Seymour's second neighborhood conjecture holds for oriented graphs of
minimum out-degree at most `6`. -/
theorem seymour_second_neighborhood_conjecture.variants.min_outdegree_le_six
    {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] (D : Digraph V) [DecidableRel D.Adj]
    (hD : IsOriented D) (hdeg : ∃ v, (outNeighbors D v).card ≤ 6) :
    ∃ v, (outNeighbors D v).card ≤ (secondOutNeighbors D v).card := by
  sorry

end SeymourSecondNeighborhoodConjecture

namespace RamseyNumbers

local notation "R(" k ", " l ")" => SimpleGraph.classicalRamsey k l

/-- `R(3, 3) = 6`. -/
theorem ramsey_number_three_three : R(3, 3) = 6 := by
  sorry

/-- `R(3, 4) = 9`. -/
theorem ramsey_number_three_four : R(3, 4) = 9 := by
  sorry

/-- `R(3, 5) = 14`. -/
theorem ramsey_number_three_five : R(3, 5) = 14 := by
  sorry

/-- `R(4, 4) = 18`. -/
theorem ramsey_number_four_four : R(4, 4) = 18 := by
  sorry

end RamseyNumbers
