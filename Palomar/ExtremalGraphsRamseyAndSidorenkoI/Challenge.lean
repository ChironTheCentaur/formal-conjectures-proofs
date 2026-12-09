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

public import Mathlib

/-!
# Challenge: Extremal Graphs, Ramsey Bounds, Sidorenko Graphons, and Additive Bases

Consolidated statement-only umbrella module combining 31 theorems
across 4 disjoint sub-bundle challenges:
- `Palomar.NearlyBipartiteGraphsWellDistributionAndErdosFuchs.Challenge`
- `Palomar.BalancedSubgraphsAlonAndJanzerSudakov.Challenge`
- `Palomar.SidorenkoGraphonsLebesgueNodesAndGirthChromatic.Challenge`
- `Palomar.RamseyWittPolynomialsAndGaps.Challenge`

See `Palomar/ExtremalGraphsRamseyAndSidorenkoI/README.md` and
`Palomar/ExtremalGraphsRamseyAndSidorenkoI/formalization.yaml`
for the full per-theorem inventory.
-/

@[expose] public section

/-! ### Inlined from `Palomar.NearlyBipartiteGraphsWellDistributionAndErdosFuchs.Challenge` -/
section Sub_Palomar_NearlyBipartiteGraphsWellDistributionAndErdosFuchs_Challenge

/-!
# Challenge: Nearly Bipartite Graphs, Well-Distribution Modulo One, and the Erdős–Fuchs / Montgomery–Vaughan Theorem

Statement-only module reproducing verbatim six `category research solved` theorems from
`google-deepmind/formal-conjectures` at commit `3c015386985e74819d9e30929dda3ed181f2d08e`:
- `Erdos1092.f_asymptotic_2`, `Erdos1092.f_asymptotic_general`
- `Erdos997.erdos_997.variants.lacunary`, `Erdos997.erdos_997.variants.irrational`
- `Erdos763.erdos_763.variants.montgomery_vaughan`, `Erdos763.erdos_763.variants.erdos_fuchs`

All definitions use only standard Mathlib primitives.
-/


section LacunaryDef

open Filter

def IsLacunary (n : ℕ → ℕ) : Prop := ∃ c > (1 : ℝ), ∀ᶠ k in atTop, c * n k < n (k + 1)

end LacunaryDef

namespace Set

section IndicatorOne

variable {α R : Type*} [One R] [Zero R] (A : Set α)

noncomputable def indicatorOne : α → R := indicator A (fun _ ↦ 1)

end IndicatorOne

end Set

namespace AdditiveCombinatorics

section SumConv

open Finset Set

variable {R : Type*} [Semiring R]

def sumConv (f g : ℕ → R) (n : ℕ) : R := ∑ p ∈ antidiagonal n, f p.1 * g p.2

noncomputable def sumRep (A : Set ℕ) : ℕ → ℕ := sumConv (indicatorOne A) (indicatorOne A)

end SumConv

end AdditiveCombinatorics

namespace Erdos1092

open SimpleGraph Finset Asymptotics Filter

open scoped Classical in
def IsAdmissible (r : ℕ) (g : ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    (∀ H : Subgraph G,
      ∃ E : Finset (Sym2 H.verts),
        E ⊆ H.coe.edgeFinset ∧ E.card ≤ g (Fintype.card H.verts) ∧
        chromaticNumber (H.coe.deleteEdges E) ≤ (r : ℕ∞)) →
    chromaticNumber G ≤ (r + 1 : ℕ∞)

open scoped Classical in
theorem f_asymptotic_2 :
    ¬ ∃ g : ℕ → ℕ, IsAdmissible 2 g ∧
      (fun n : ℕ => (n : ℝ)) =O[atTop] (fun n : ℕ => (g n : ℝ)) := by
  sorry

theorem f_asymptotic_general :
    ¬ ∀ r : ℕ, 2 ≤ r → ∃ g : ℕ → ℕ, IsAdmissible r g ∧
      (fun n : ℕ => (n : ℝ)) =O[atTop] (fun n : ℕ => (g n : ℝ)) := by
  sorry

end Erdos1092

namespace Erdos997

open Set MeasureTheory Filter

def IsWellDistributed (x : ℕ → ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ k in Filter.atTop, ∀ n : ℕ,
  ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 →
    letI I := Ico a b
    let count := (Finset.Ioc n (n + k)).filter (fun m ↦ x m ∈ I)
    abs ((count.card : ℝ) - (b - a) * k) < ε * k

theorem erdos_997.variants.lacunary (n : ℕ → ℕ) (h : IsLacunary n) :
    ∀ᵐ α, ¬ IsWellDistributed (fun k ↦ Int.fract (α * (n k : ℝ))) := by
  sorry

theorem erdos_997.variants.irrational :
    ∃ α : ℝ, Irrational α ∧
      ¬ IsWellDistributed (fun n ↦ Int.fract (α * (n.nth Nat.Prime))) := by
  sorry

end Erdos997

namespace Erdos763

open Filter Asymptotics AdditiveCombinatorics

theorem erdos_763.variants.montgomery_vaughan : ¬ ∃ (A : Set ℕ) (c : ℝ), 0 < c ∧
    (fun N : ℕ ↦ (∑ n ∈ Finset.range (N + 1), sumRep A n : ℝ) - c * N) =o[atTop]
      fun N ↦ (N : ℝ) ^ (1 / 4 : ℝ) := by
  sorry

theorem erdos_763.variants.erdos_fuchs : ¬ ∃ (A : Set ℕ) (c : ℝ), 0 < c ∧
    (fun N : ℕ ↦ (∑ n ∈ Finset.range (N + 1), sumRep A n : ℝ) - c * N) =o[atTop]
      fun N ↦ (N : ℝ) ^ (1 / 4 : ℝ) / √(Real.log N) := by
  sorry

end Erdos763
end Sub_Palomar_NearlyBipartiteGraphsWellDistributionAndErdosFuchs_Challenge

/-! ### Inlined from `Palomar.BalancedSubgraphsAlonAndJanzerSudakov.Challenge` -/
section Sub_Palomar_BalancedSubgraphsAlonAndJanzerSudakov_Challenge

/-!
# Challenge: Balanced Subgraphs of Dense Graphs — Alon (2008) & Janzer–Sudakov (2023) (Erdős #803)

Statement-only module reproducing verbatim both remaining `category research solved` theorems from
`google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/803.lean`) at commit
`3c015386985e74819d9e30929dda3ed181f2d08e`:
- `Erdos803.erdos_803.variants.alon` (Alon 2008)
- `Erdos803.erdos_803.variants.janzer_sudakov` (Janzer–Sudakov 2023)

All definitions use only standard Mathlib primitives.
-/


namespace SimpleGraph

variable {V : Type*} [Fintype V]

def IsBalanced (G : SimpleGraph V) (D : ℝ) [DecidableRel G.Adj] : Prop :=
    G.maxDegree <= D * G.minDegree

end SimpleGraph

open Filter Real SimpleGraph

namespace Erdos803

open scoped Classical in
theorem erdos_803.variants.alon :
    ∃ C : ℝ, ∀ D : ℝ, 1 < D → ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n),
      (n : ℝ) * log n ≤ G.edgeSet.ncard ∧
      ∀ H : G.Subgraph, IsBalanced H.coe D →
        (H.edgeSet.ncard : ℝ) ≤ C * (H.verts.ncard * √(log H.verts.ncard) + log D) := by
  sorry

open scoped Classical in
theorem erdos_803.variants.janzer_sudakov :
    ∃ D : ℝ, ∀ k : ℕ, ∃ c > 0, ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
      (n : ℝ) * log n ≤ G.edgeSet.ncard →
        ∃ H : G.Subgraph, k ≤ H.verts.ncard ∧ IsBalanced H.coe D ∧
          c * (√(log H.verts.ncard) / (log (log H.verts.ncard)) ^ (3 / 2 : ℝ)) *
            H.verts.ncard ≤ H.edgeSet.ncard := by
  sorry

end Erdos803
end Sub_Palomar_BalancedSubgraphsAlonAndJanzerSudakov_Challenge

/-! ### Inlined from `Palomar.SidorenkoGraphonsLebesgueNodesAndGirthChromatic.Challenge` -/
section Sub_Palomar_SidorenkoGraphonsLebesgueNodesAndGirthChromatic_Challenge

/-!
# Challenge: Sidorenko's Inequality (Finite Graphs and Graphons), Optimal Interpolation Nodes, and Girth vs. Chromatic Number

Statement-only module reproducing verbatim thirteen `category research solved` theorems from
`google-deepmind/formal-conjectures` at commit `3c015386985e74819d9e30929dda3ed181f2d08e`:
- `SidorenkoConjecture.sidorenko_conjecture.variants.{complete_bipartite, even_cycle, path_blakley_roy}`
- `SidorenkoConjecture.{sidorenko_completeBipartiteGraph_graphon, sidorenko_tree_graphon, sidorenko_even_cycle_graphon}`
- `Erdos1129.erdos_1129.variants.{three_nodes, four_nodes, chebyshev_upper_bound, free_nodes_not_unique}`
- `Erdos626.erdos_626.variants.{kostochka, h_lower, h_upper_odd}`

All definitions use only standard Mathlib primitives.
-/


section SharedDefs

namespace SimpleGraph

variable {V W : Type*}

noncomputable def homCount [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (G : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel G.Adj] : ℕ :=
  Fintype.card (H →g G)

noncomputable def homDensity [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (G : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel G.Adj] : ℝ :=
  (homCount H G : ℝ) / (Fintype.card W : ℝ) ^ (Fintype.card V)

end SimpleGraph

section LimitObjectsDefs

open MeasureTheory MeasureTheory.Measure Finset SimpleGraph

namespace LimitObjects

abbrev UnitInterval : Type := Set.Icc (0 : ℝ) 1

structure Graphon where
  toFun : UnitInterval × UnitInterval → UnitInterval
  measurable : Measurable toFun
  symmetric : ∀ x y : UnitInterval, toFun (x, y) = toFun (y, x)

instance : CoeFun Graphon (fun _ => UnitInterval × UnitInterval → UnitInterval) := ⟨Graphon.toFun⟩

namespace Graphon

def evalEdge {V : Type*} (W : Graphon) (x : V → UnitInterval) (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun u v => (W (x u, x v) : ℝ), fun u v => by simp [W.symmetric]⟩ e

end Graphon

variable {V : Type*} [Fintype V] [DecidableEq V]

def graphonHomIntegrand (H : SimpleGraph V) [DecidableRel H.Adj]
    (W : Graphon) (x : V → UnitInterval) : ℝ :=
  ∏ e ∈ H.edgeFinset, W.evalEdge x e

noncomputable def graphonHomDensity (H : SimpleGraph V) [DecidableRel H.Adj]
    (W : Graphon) : ℝ :=
  ∫ x : V → UnitInterval, graphonHomIntegrand H W x ∂(Measure.pi fun _ => volume)

noncomputable def graphonEdgeDensity (W : Graphon) : ℝ :=
  ∫ p : UnitInterval × UnitInterval, (W p : ℝ) ∂(volume.prod volume)

end LimitObjects

end LimitObjectsDefs

end SharedDefs

namespace SidorenkoConjecture

open Finset SimpleGraph LimitObjects

theorem sidorenko_tree_graphon {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hTree : H.IsTree)
    (W : LimitObjects.Graphon) :
    (graphonEdgeDensity W) ^ H.edgeFinset.card ≤ graphonHomDensity H W := by
  sorry

theorem sidorenko_even_cycle_graphon (k : ℕ) (hk : 1 ≤ k)
    (W : LimitObjects.Graphon) :
    (graphonEdgeDensity W) ^ (cycleGraph (2 * k)).edgeFinset.card ≤
      graphonHomDensity (cycleGraph (2 * k)) W := by
  sorry

open scoped Classical in
theorem sidorenko_completeBipartiteGraph_graphon {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (W : LimitObjects.Graphon) :
    (graphonEdgeDensity W) ^ (completeBipartiteGraph A B).edgeFinset.card ≤
      graphonHomDensity (completeBipartiteGraph A B) W := by
  sorry

theorem sidorenko_conjecture.variants.complete_bipartite (s t : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin s) (Fin t)).Adj]
    {W : Type} [Fintype W] [DecidableEq W] [Nonempty W]
    (G : SimpleGraph W) [DecidableRel G.Adj] :
    homDensity (completeGraph (Fin 2)) G ^
        ((completeBipartiteGraph (Fin s) (Fin t)).edgeFinset.card) ≤
      homDensity (completeBipartiteGraph (Fin s) (Fin t)) G := by
  sorry

theorem sidorenko_conjecture.variants.even_cycle (k : ℕ) (hk : 2 ≤ k)
    {W : Type} [Fintype W] [DecidableEq W] [Nonempty W]
    (G : SimpleGraph W) [DecidableRel G.Adj] :
    homDensity (completeGraph (Fin 2)) G ^
        ((cycleGraph (2 * k)).edgeFinset.card) ≤
      homDensity (cycleGraph (2 * k)) G := by
  sorry

theorem sidorenko_conjecture.variants.path_blakley_roy (n : ℕ)
    [DecidableRel (pathGraph n).Adj]
    {W : Type} [Fintype W] [DecidableEq W] [Nonempty W]
    (G : SimpleGraph W) [DecidableRel G.Adj] :
    homDensity (completeGraph (Fin 2)) G ^ ((pathGraph n).edgeFinset.card) ≤
      homDensity (pathGraph n) G := by
  sorry

end SidorenkoConjecture

namespace Erdos1129

def IsNodeSet {n : ℕ} (x : Fin n → ℝ) : Prop :=
  StrictMono x ∧ ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1

noncomputable def lebesgueFunction {n : ℕ} (x : Fin n → ℝ) (t : ℝ) : ℝ :=
  ∑ k, |(Lagrange.basis Finset.univ x k).eval t|

noncomputable def lebesgueConstant {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  sSup (lebesgueFunction x '' Set.Icc (-1 : ℝ) 1)

def IsCanonical {n : ℕ} (x : Fin n → ℝ) : Prop :=
  IsNodeSet x ∧ (-1 : ℝ) ∈ Set.range x ∧ (1 : ℝ) ∈ Set.range x

def IsMinimiser {n : ℕ} (x : Fin n → ℝ) : Prop :=
  IsNodeSet x ∧ ∀ y : Fin n → ℝ, IsNodeSet y → lebesgueConstant x ≤ lebesgueConstant y

def IsChebyshevNodes {n : ℕ} (x : Fin n → ℝ) : Prop :=
  IsNodeSet x ∧ ∀ j, (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval (x j) = 0

theorem erdos_1129.variants.free_nodes_not_unique (n : ℕ) (hn : 3 ≤ n) :
    ¬ {x : Fin n → ℝ | IsMinimiser x}.Countable := by
  sorry

theorem erdos_1129.variants.three_nodes :
    {x : Fin 3 → ℝ | IsCanonical x ∧ IsMinimiser x} = ({![(-1 : ℝ), 0, 1]} : Set (Fin 3 → ℝ)) ∧
      lebesgueConstant (![(-1 : ℝ), 0, 1] : Fin 3 → ℝ) = 5 / 4 := by
  sorry

theorem erdos_1129.variants.four_nodes (t : ℝ) (ht : 0 < t)
    (hroot : 25 * t ^ 6 + 17 * t ^ 4 + 2 * t ^ 2 - 1 = 0) :
    {x : Fin 4 → ℝ | IsCanonical x ∧ IsMinimiser x} =
        ({![(-1 : ℝ), -t, t, 1]} : Set (Fin 4 → ℝ)) ∧
      lebesgueConstant (![(-1 : ℝ), -t, t, 1] : Fin 4 → ℝ) = (1 + t ^ 2) / (1 - t ^ 2) := by
  sorry

theorem erdos_1129.variants.chebyshev_upper_bound :
    ∃ C : ℝ, ∀ (n : ℕ) (x : Fin n → ℝ), 1 ≤ n → IsChebyshevNodes x →
      lebesgueConstant x < 2 / Real.pi * Real.log n + C := by
  sorry

end Erdos1129

namespace Erdos626

open Filter
open scoped Topology

noncomputable def g (k n : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ G : SimpleGraph (Fin n), G.chromaticNumber = k ∧ (m : ℕ∞) < G.egirth}

noncomputable def h (m n : ℕ) : ℕ :=
  sSup {c : ℕ | ∃ G : SimpleGraph (Fin n), (m : ℕ∞) < G.egirth ∧ G.chromaticNumber = c}

theorem erdos_626.variants.kostochka :
    ∀ k : ℕ, 4 ≤ k → ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      (1 / (4 * Real.log k) - ε) * Real.log n ≤ (g k n : ℝ) := by
  sorry

theorem erdos_626.variants.h_lower :
    ∃ c > (0 : ℝ), ∀ m : ℕ, 1 ≤ m → ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (c / (m : ℝ) - ε) ≤ (h m n : ℝ) := by
  sorry

theorem erdos_626.variants.h_upper_odd :
    ∀ m : ℕ, Odd m → ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      (h m n : ℝ) ≤ (n : ℝ) ^ (2 / ((m : ℝ) + 1) + ε) := by
  sorry

end Erdos626
end Sub_Palomar_SidorenkoGraphonsLebesgueNodesAndGirthChromatic_Challenge

/-! ### Inlined from `Palomar.RamseyWittPolynomialsAndGaps.Challenge` -/
section Sub_Palomar_RamseyWittPolynomialsAndGaps_Challenge

/-!
# Palomar Challenge Specification: RamseyWittPolynomialsAndGaps

Canonical standalone theorem statements for ten solved problems across combinatorial designs,
Ramsey theory, dilate gaps in finite fields, polynomial root angles, and strongly complete
rational sequences, matching `google-deepmind/formal-conjectures` at commit
`5df6107b116f0228108cccd7ef0a8158c8aa7234`:
- Large Witt design (`SteinerSystems.steiner_system_5_8_24`)
- Green #32 (`Green32.green_32.variants.{sh20_general, sh20_sqrt, finite_field}`)
- Erdős #351 (`Erdos351.erdos_351.variants.{X, X_sq}`)
- Small & Paley Ramsey numbers (`RamseyNumbers.{ramsey_number_three_six, ramsey_number_six_six_lower_bound}`)
- Erdős #990 (`Erdos990.erdos_990.variants.{hayman, counterexample}`)
-/


abbrev 𝔽 (p n : ℕ) := Fin n → ZMod p
abbrev 𝔽₂ (n : ℕ) := 𝔽 2 n

namespace SimpleGraph

noncomputable def graphRamsey {α β : Type*} [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β) : ℕ :=
  sInf { n : ℕ | ∀ (C : SimpleGraph (Fin n)), G.IsContained C ∨ H.IsContained Cᶜ }

noncomputable def classicalRamsey (k l : ℕ) : ℕ :=
  graphRamsey (completeGraph (Fin k)) (completeGraph (Fin l))

end SimpleGraph

namespace SteinerSystems

structure SteinerSystem (t k n : ℕ) where
  blocks : Finset (Finset (Fin n))
  block_card : ∀ B ∈ blocks, B.card = k
  cover_unique : ∀ R : Finset (Fin n), R.card = t → (blocks.filter (R ⊆ ·)).card = 1

scoped notation "S(" t ", " k ", " n ")" => SteinerSystem t k n

theorem steiner_system_5_8_24 : Nonempty S(5, 8, 24) := by
  sorry

end SteinerSystems

namespace Green32

open Asymptotics Filter
open scoped Pointwise

def HasGap {p : ℕ} (A : Finset (ZMod p)) (L : ℕ) : Prop :=
  ∃ x : ZMod p, ∀ (i : ℕ), i < L → x + (i : ZMod p) ∉ A

theorem green_32.variants.sh20_general :
    ∀ (p : ℕ), p.Prime →
      ∀ A : Finset (ZMod p), 1 < A.card →
      ∃ c : (ZMod p)ˣ, HasGap (c • A) ⌊2 * (p : ℝ) / A.card - 2⌋₊ := by
  sorry

theorem green_32.variants.sh20_sqrt :
    ∀ᶠ p in atTop, p.Prime →
      ∀ A : Finset (ZMod p), A.card = ⌊Real.sqrt p⌋₊ →
      ∃ c : (ZMod p)ˣ, HasGap (c • A) (⌊2 * Real.sqrt p⌋₊ - 2) := by
  sorry

def HasCosetHole {n : ℕ} (A : Finset (𝔽₂ n)) (L : ℕ) : Prop :=
  ∃ W : Submodule (ZMod 2) (𝔽₂ n), ∃ v : 𝔽₂ n,
    L ≤ Nat.card W ∧ ∀ w : W, v + (w : 𝔽₂ n) ∉ A

theorem green_32.variants.finite_field :
    ∀ᶠ n in atTop,
      ∀ A : Finset (𝔽₂ n), A.card = ⌊Real.sqrt (2^n : ℝ)⌋₊ →
      HasCosetHole A ⌊100 * Real.sqrt (2^n : ℝ)⌋₊ := by
  sorry

end Green32

namespace Erdos351

open Polynomial

def imageSet {α : Type*} [Semifield α] (P : α[X]) : Set α :=
  Set.range (fun (n : ℕ) ↦ P.eval ↑n + 1 / n)

def IsStronglyComplete {α : Type*} [Semiring α] (A : Set α) : Prop :=
  ∀ B : Finset α,
    ∀ᶠ (m : ℕ) in Filter.atTop,
      ↑m ∈ { ∑ n ∈ X, n | (X : Finset α) (_ : ↑X ⊆ A \ B) }

def HasCompleteImage (P : ℚ[X]) : Prop := IsStronglyComplete (imageSet P)

protected theorem erdos_351.variants.X : HasCompleteImage X := by
  sorry

theorem erdos_351.variants.X_sq : HasCompleteImage (X ^ 2) := by
  sorry

end Erdos351

namespace RamseyNumbers

local notation "R(" k ", " l ")" => SimpleGraph.classicalRamsey k l

theorem ramsey_number_three_six : R(3, 6) = 18 := by
  sorry

theorem ramsey_number_six_six_lower_bound :
    ∃ G : SimpleGraph (Fin 101), G.CliqueFree 6 ∧ (Gᶜ).CliqueFree 6 := by
  sorry

end RamseyNumbers

namespace Erdos990

open Polynomial
open scoped Real

open scoped Classical in
noncomputable def rootArgCount (f : ℂ[X]) (I : Set ℝ) : ℕ :=
  f.roots.countP fun z =>
    (if Complex.arg z < 0 then Complex.arg z + 2 * π else Complex.arg z) ∈ I

noncomputable def M (f : ℂ[X]) : ℝ :=
  (∑ i ∈ Finset.range (f.natDegree + 1), ‖f.coeff i‖) /
    Real.sqrt (‖f.coeff 0‖ * ‖f.leadingCoeff‖)

theorem erdos_990.variants.hayman :
    ∀ f : ℂ[X], f.coeff 0 ≠ 0 → ∀ α β : ℝ, 0 ≤ α → α ≤ β → β ≤ 2 * π →
      |(rootArgCount f (Set.Icc α β) : ℝ) - (β - α) / (2 * π) * (f.natDegree : ℝ)| ≤
        (f.support.card : ℝ) - 1 := by
  sorry

theorem erdos_990.variants.counterexample :
    ∀ n : ℕ, 1 ≤ n → ∃ f : ℂ[X], f.coeff 0 ≠ 0 ∧ f.support.card = n ∧ M f < 3 ∧
      ∃ x : ℝ, 0 < x ∧ f.rootMultiplicity (x : ℂ) = n - 1 := by
  sorry

end Erdos990
end Sub_Palomar_RamseyWittPolynomialsAndGaps_Challenge
