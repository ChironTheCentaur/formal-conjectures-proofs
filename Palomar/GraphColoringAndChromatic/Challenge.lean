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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Logic.Relation
public import Mathlib.SetTheory.Cardinal.Basic

/-!
# Challenge: Graph Coloring, Chromatic Number, Cochromatic Number, and Hall Ratio
(Erdős #627, #739, #761, #762; Gyárfás–Sumner for Paths; Hall Ratio)

Statement-only module reproducing verbatim nine `category research solved` theorems from
`google-deepmind/formal-conjectures` at commit `c6192bc255fb052e82491bcd884b5a4018d0002a`.
All definitions use only standard Mathlib primitives.
-/

@[expose] public section

namespace Digraph

def IsOrientation {V : Type*} (D : Digraph V) (H : SimpleGraph V) : Prop :=
  (∀ u v, D.Adj u v → H.Adj u v) ∧ (∀ u v, H.Adj u v → (D.Adj u v ↔ ¬ D.Adj v u))

end Digraph

namespace SimpleGraph

noncomputable def chromaticCardinal.{u} {V : Type u} (G : SimpleGraph V) : Cardinal :=
  sInf {κ : Cardinal | ∃ (C : Type u) (_ : Cardinal.mk C = κ), Nonempty (G.Coloring C)}

def Cocolorable {V : Type*} (G : SimpleGraph V) (n : ℕ) : Prop := ∃ coloring : V → Fin n,
  ∀ i, G.induce {v | coloring v = i} = ⊥ ∨ G.induce {v | coloring v = i} = ⊤

noncomputable def cochromaticNumber {V : Type*} (G : SimpleGraph V) : ℕ∞ :=
  ⨅ n ∈ Set.ofPred G.Cocolorable, (n : ℕ∞)

section FractionalColoring

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

structure IsFractionalColoring (w : Finset V → ℝ) : Prop where
  nonneg : ∀ S, 0 ≤ w S
  indep : ∀ S, w S ≠ 0 → G.IsIndepSet (S : Set V)
  cover : ∀ v, 1 ≤ ∑ S ∈ (Finset.univ : Finset (Finset V)).filter (fun S => v ∈ S), w S

def fractionalColoringWeights : Set ℝ :=
  {t | ∃ w : Finset V → ℝ, G.IsFractionalColoring w ∧ ∑ S, w S = t}

noncomputable def fractionalChromaticNumber : ℝ :=
  sInf (fractionalColoringWeights G)

end FractionalColoring

end SimpleGraph

namespace Erdos627

open Filter SimpleGraph
open scoped Topology Asymptotics

noncomputable def maxChromaticCliqueRatio (n : ℕ) : ℝ :=
  ⨆ G : SimpleGraph (Fin n), (G.chromaticNumber.toNat : ℝ) / (G.cliqueNum : ℝ)

theorem erdos_627.variants.lower :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      (1 / 4 - ε) * ((n : ℝ) / Real.logb 2 n ^ 2) ≤ maxChromaticCliqueRatio n := by
  sorry

theorem erdos_627.variants.upper :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      maxChromaticCliqueRatio n ≤ (4 + ε) * ((n : ℝ) / Real.logb 2 n ^ 2) := by
  sorry

theorem erdos_627.variants.theta :
    (fun n : ℕ ↦ maxChromaticCliqueRatio n) =Θ[atTop]
      (fun n : ℕ ↦ (n : ℝ) / Real.logb 2 n ^ 2) := by
  sorry

theorem erdos_627.variants.limit_bounds :
    ∀ L : ℝ, Tendsto (fun n : ℕ ↦ maxChromaticCliqueRatio n / ((n : ℝ) / Real.logb 2 n ^ 2))
      atTop (𝓝 L) → 1 / 4 ≤ L ∧ L ≤ 4 := by
  sorry

end Erdos627

namespace Erdos739

open Cardinal SimpleGraph

universe u

/-- de Bruijn–Erdős (1951): every graph of chromatic cardinal `> ℵ₀` has a subgraph of chromatic cardinal `ℵ₀`. -/
theorem erdos_739.variants.aleph_zero :
    ∀ (V : Type u) (G : SimpleGraph V), ℵ₀ < G.chromaticCardinal →
      ∃ H : G.Subgraph, H.coe.chromaticCardinal = ℵ₀ := by
  sorry

end Erdos739

namespace Erdos761

universe u

def IsAcyclicOn {V : Type*} (D : Digraph V) (S : Set V) : Prop :=
  ∀ v : V, ¬ Relation.TransGen (fun a b : V ↦ a ∈ S ∧ b ∈ S ∧ D.Adj a b) v v

def Dicolorable {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ D : Digraph V, D.IsOrientation G →
    ∃ c : V → Fin k, ∀ i : Fin k, IsAcyclicOn D {v | c v = i}

noncomputable def dichromaticNumber {V : Type*} (G : SimpleGraph V) : ℕ∞ :=
  ⨅ (k : ℕ) (_ : Dicolorable G k), (k : ℕ∞)

/-- Erdős–Gimbel (1993): implication from cochromatic-number dichotomy to chromatic-number dichotomy. -/
theorem erdos_761.variants.parts_ii_imp_i :
    (∀ k : ℕ, ∃ m : ℕ, ∀ (V : Type u) [Finite V] (G : SimpleGraph V),
      (m : ℕ∞) ≤ G.cochromaticNumber →
        ∃ H : G.Subgraph, (k : ℕ∞) ≤ dichromaticNumber H.coe) →
    ∀ k : ℕ, ∃ m : ℕ, ∀ (V : Type u) [Finite V] (G : SimpleGraph V),
      (m : ℕ∞) ≤ G.chromaticNumber → (k : ℕ∞) ≤ dichromaticNumber G := by
  sorry

end Erdos761

namespace Erdos762

/-- Erdős–Gimbel–Straight (1990): for `n > 2`, `χ(G) ≤ ζ(G) + f(n)` for `K_n`-free finite graphs. -/
theorem erdos_762.variants.bounded_clique_number (n : ℕ) (hn : 2 < n) :
    ∃ f : ℕ, ∀ (V : Type*) [Fintype V] (G : SimpleGraph V),
      G.CliqueFree n → G.chromaticNumber ≤ G.cochromaticNumber + f := by
  sorry

end Erdos762

namespace GyarfasSumnerConjecture

open SimpleGraph

def IsChiBoundedBy {W : Type} (T : SimpleGraph W) (f : ℕ → ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ¬ SimpleGraph.IsIndContained T G → G.chromaticNumber ≤ f G.cliqueNum

/-- Gyárfás (1975): paths are χ-bounded. -/
theorem gyarfas_sumner_conjecture.variants.path (n : ℕ) :
    ∃ f : ℕ → ℕ, IsChiBoundedBy (pathGraph n) f := by
  sorry

end GyarfasSumnerConjecture

namespace HallRatioConjecture

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def hallRatio (G : SimpleGraph V) : ℝ :=
  sSup {r | ∃ S : Finset V, S.Nonempty ∧
    r = (S.card : ℝ) / ((G.induce (S : Set V)).indepNum : ℝ)}

/-- The Hall ratio is bounded above by the fractional chromatic number. -/
theorem hall_ratio_conjecture.variants.hallRatio_le_fractionalChromaticNumber
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    hallRatio G ≤ G.fractionalChromaticNumber := by
  sorry

end HallRatioConjecture

end
