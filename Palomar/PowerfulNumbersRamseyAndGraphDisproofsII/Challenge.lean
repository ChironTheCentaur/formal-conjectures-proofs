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
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Multiset.Sum
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Prime.Nth
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Challenge: Powerful Numbers, Greatest Prime Factors, Ramsey Partitioning, and WOWII Disproofs

Statement-only module reproducing verbatim 10 theorems and their supporting definitions from
`google-deepmind/formal-conjectures` @ `81d5b5b`:
- `Erdos977.erdos_977.variants.schinzel` (Schinzel 1962)
- `Erdos940.erdos_940.variants.two` (Baker–Brüdern 1994)
- `Erdos983.erdos_983.parts.i` (Pomerance 1979 / Erdős–Straus disproof)
- `Erdos1015.erdos_1015.variants.{upper, linear, root}` (Burr–Erdős–Spencer / Moon)
- `Erdos1208.erdos_1208.upper_bound` and `Erdos1208.erdos_1208.upper_bound_plane`
  (paired general `d`-dimensional grid bound and sharper Landau planar sum-of-two-squares bound)
- `WrittenOnTheWallII.GraphConjecture269.conjecture269` (Zhu–Wang 2026 170v refutation)
- `WrittenOnTheWallII.GraphConjecture422c.conjecture422c` (Zixuan He 2026 162v refutation)
-/

@[expose] public section

namespace Nat

/-- The greatest prime factor of a natural number `n`, with `maxPrimeFac 0 = 0` and
`maxPrimeFac 1 = 1`. -/
def maxPrimeFac (n : ℕ) : ℕ :=
  if n = 1 then 1 else n.primeFactorsList.getLastI

/-- A natural number `n` is `k`-full (`k`-powerful) if every prime `p ∣ n` satisfies `p^k ∣ n`. -/
def Full (k : ℕ) (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p ^ k ∣ n

end Nat

namespace Set

open Filter
open scoped Topology

/-- The partial density of `S` (relative to `A`) below `b`. -/
@[inline]
noncomputable abbrev partialDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : ℝ :=
  ((S ∩ A) ∩ Iio b).ncard / (A ∩ Iio b).ncard

/-- `S` has natural density `α` relative to `A`. -/
def HasDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (α : ℝ) (A : Set β := Set.univ) : Prop :=
  Tendsto (fun (b : β) => S.partialDensity A b) atTop (𝓝 α)

end Set

/-- A set `A` in a metric space has pairwise distinct distances if equal distances between
distinct pairs determine the same unordered pair. -/
def PairwiseDistinctDistances {X : Type*} [MetricSpace X] (A : Set X) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, ∀ w ∈ A,
    x ≠ y → z ≠ w → dist x y = dist z w → (x = z ∧ y = w) ∨ (x = w ∧ y = z)

namespace SimpleGraph

variable {α : Type*} {G : SimpleGraph α} [Fintype α] [DecidableEq α]

/-- A set `D` of vertices is dominating if every vertex is in `D` or has a neighbor in `D`. -/
def IsDominating (G : SimpleGraph α) (D : Set α) : Prop :=
  ∀ v, v ∈ D ∨ ∃ w ∈ D, G.Adj v w

/-- An `n`-element independent dominating set of `G`. -/
@[mk_iff]
structure IsNIndepDominatingSet (G : SimpleGraph α) (n : ℕ) (D : Finset α) : Prop where
  isIndep : G.IsIndepSet D
  isDominating : G.IsDominating D
  card_eq : D.card = n

/-- The independent domination number `i(G)`. -/
noncomputable def indepDominationNumber (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ D : Finset α, G.IsNIndepDominatingSet n D}

/-- A set `D` is a total dominating set if every vertex is adjacent to a vertex in `D`. -/
def IsTotalDominating (G : SimpleGraph α) (D : Set α) : Prop :=
  ∀ v, ∃ w ∈ D, G.Adj v w

/-- An `n`-total dominating set is a total dominating set with `n` vertices. -/
@[mk_iff]
structure IsTotalNDominatingSet (n : ℕ) (D : Finset α) : Prop where
  isTotalDominating : G.IsTotalDominating D
  card_eq : D.card = n

/-- The total domination number of `G`. -/
noncomputable def totalDominationNumber (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ D : Finset α, G.IsTotalNDominatingSet n D}

/-- Average distance between distinct vertices of a set `S` (`0` when `|S| ≤ 1`). -/
noncomputable def distAvgSet (G : SimpleGraph α) (S : Set α) : ℝ :=
  open scoped Classical in
  let pairs := (S.toFinset ×ˢ S.toFinset).filter (fun p => p.1 ≠ p.2)
  if pairs.Nonempty then
    (∑ p ∈ pairs, (G.dist p.1 p.2 : ℝ)) / (pairs.card : ℝ)
  else 0

end SimpleGraph

namespace Erdos977

/-- **Schinzel (1962):** For all `n > 12`, `P(2^n - 1) > 2n`. -/
theorem erdos_977.variants.schinzel :
    ∀ n : ℕ, 12 < n → 2 * n < Nat.maxPrimeFac (2 ^ n - 1) := by
  sorry

end Erdos977

namespace Erdos940

/-- **Baker–Brüdern (1994):** Sums of at most two `2`-powerful numbers have density `0`. -/
theorem erdos_940.variants.two :
    {n : ℕ | ∃ (S : Multiset ℕ),
      S.card ≤ 2 ∧ (∀ s ∈ S, (2).Full s) ∧ n = S.sum}.HasDensity 0 := by
  sorry

end Erdos940

namespace Erdos983

open Filter

/-- Number of elements of `A` all of whose prime factors lie in `S`. -/
def numSmooth (A S : Finset ℕ) : ℕ :=
  (A.filter fun a => ∀ p ∈ a.primeFactors, p ∈ S).card

/-- Least `r` such that every `k`-subset `A ⊆ {1, …, n}` has `r` primes generating `> r`
smooth elements of `A`. -/
noncomputable def f (k n : ℕ) : ℕ :=
  sInf {r : ℕ | ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 n → A.card = k →
    ∃ S : Finset ℕ, S.card = r ∧ (∀ p ∈ S, p.Prime) ∧ r < numSmooth A S}

/-- **Disproof of Erdős–Straus (1970):** `2 π(√n) - f(π(n) + 1, n)` does not tend to `∞`. -/
theorem erdos_983.parts.i :
    ¬ Tendsto (fun n : ℕ ↦ 2 * (Nat.primeCounting (Nat.sqrt n) : ℤ) -
      (f (Nat.primeCounting n + 1) n : ℤ)) atTop atTop := by
  sorry

end Erdos983

namespace Erdos1015

open Filter

/-- `CanLeave t n b` means any 2-edge-colouring of `K_n` admits vertex-disjoint monochromatic
copies of `K_t` leaving at most `b` vertices uncovered. -/
def CanLeave (t n b : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n), ∃ P : Finset (Finset (Fin n)),
    (P : Set (Finset (Fin n))).PairwiseDisjoint id ∧
    (∀ K ∈ P, G.IsNClique t K ∨ Gᶜ.IsNClique t K) ∧
    n - (P.biUnion id).card ≤ b

/-- Minimal `b` such that `CanLeave t n b`. -/
noncomputable def f (t n : ℕ) : ℕ :=
  sInf {b | CanLeave t n b}

/-- `f(t, n) ≤ C · 4^t` eventually in `n`. -/
theorem erdos_1015.variants.upper :
    ∃ C : ℝ, ∀ t ≥ 1, ∀ᶠ n in atTop, (f t n : ℝ) ≤ C * 4 ^ t := by
  sorry

/-- `f(t, n)` is not bounded by `C · t` uniformly for `t ≥ 1`. -/
theorem erdos_1015.variants.linear :
    ¬ ∃ C : ℝ, ∀ t ≥ 1, ∀ᶠ n in atTop, (f t n : ℝ) ≤ C * t := by
  sorry

/-- `f(t, n)^(1/t)` does not tend to `1`. -/
theorem erdos_1015.variants.root :
    ¬ ∀ ε > (0 : ℝ), ∀ᶠ t : ℕ in atTop, ∀ᶠ n in atTop,
      (f t n : ℝ) ^ (1 / (t : ℝ)) ≤ 1 + ε := by
  sorry

end Erdos1015

namespace Erdos1208

open Filter
open scoped Asymptotics

/-- A finite subset of `ℝ^d` has pairwise distinct distances. -/
def HasDistinctDistances {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d))) : Prop :=
  PairwiseDistinctDistances (S : Set (EuclideanSpace ℝ (Fin d)))

/-- Largest cardinality of a distinct-distance subset of `P`. -/
noncomputable def maxDistinctDistanceSubset {d : ℕ}
    (P : Finset (EuclideanSpace ℝ (Fin d))) : ℕ :=
  sSup {m | ∃ S ⊆ P, HasDistinctDistances S ∧ S.card = m}

/-- Minimum over all `n`-point sets in `ℝ^d` of `maxDistinctDistanceSubset P`. -/
noncomputable def F (d n : ℕ) : ℕ :=
  sInf {m | ∃ P : Finset (EuclideanSpace ℝ (Fin d)),
    P.card = n ∧ maxDistinctDistanceSubset P = m}

/-- Integer-grid upper bound: `F_d(n) = O(n^(1/d))` for `d ≥ 2`. -/
theorem erdos_1208.upper_bound (d : ℕ) (hd : 2 ≤ d) :
    (fun n => (F d n : ℝ)) =O[atTop] fun n => (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := by
  sorry

/-- Sharper planar bound via Landau's sum-of-two-squares theorem:
`F_2(n) = O(n^(1/2) / (log n)^(1/4))`. -/
theorem erdos_1208.upper_bound_plane :
    (fun n => (F 2 n : ℝ)) =O[atTop]
      fun n => (n : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (n : ℝ)) ^ ((1 : ℝ) / 4) := by
  sorry

end Erdos1208

namespace WrittenOnTheWallII.GraphConjecture269

open SimpleGraph

/-- Refutation of WOWII Conjecture 269 (Zhu–Wang 2026). -/
theorem conjecture269 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α),
      G.Connected →
      (¬ ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
      ⌈1 + distAvgSet G G.center⌉ ≤ (G.totalDominationNumber : ℤ) := by
  sorry

end WrittenOnTheWallII.GraphConjecture269

namespace WrittenOnTheWallII.GraphConjecture422c

open SimpleGraph

open scoped Classical in
/-- Refutation of WOWII Conjecture 422c (Zixuan He 2026). -/
theorem conjecture422c :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 3 < Fintype.card α →
      let A := Finset.univ.filter fun v => 2 * G.degree v ≤ Fintype.card α
      G.indepDominationNumber ≤
        (G.induce (↑A : Set α)).indepNum + 2 * ((G.induce (↑Aᶜ : Set α)).maxDegree / 3) := by
  sorry

end WrittenOnTheWallII.GraphConjecture422c
