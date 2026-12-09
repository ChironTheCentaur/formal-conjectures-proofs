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
# Challenge: Analytic Number Theory, Domination, Equidistribution, and Lp Rogers-Shephard

Consolidated statement-only umbrella module combining 27 theorems
across 3 disjoint sub-bundle challenges:
- `Palomar.AnalyticAndSieveNT.Challenge`
- `Palomar.FarEdgesDominationQuadraticDivisorsAndRichDistances.Challenge`
- `Palomar.EgyptianFractionsSeparatedDistancesEquidistributionAndLpRogersShephard.Challenge`

See `Palomar/AnalyticSieveDominationAndGeometryI/README.md` and
`Palomar/AnalyticSieveDominationAndGeometryI/formalization.yaml`
for the full per-theorem inventory.
-/

@[expose] public section

/-! ### Inlined from `Palomar.AnalyticAndSieveNT.Challenge` -/
section Sub_Palomar_AnalyticAndSieveNT_Challenge

/-!
# Challenge: Analytic Number Theory, Transcendence, and Sieve Bounds
(Erdős Problems #121, #244, #247, #267, #418, #1204)

Statement-only module reproducing verbatim seven `category research solved` theorems from
`google-deepmind/formal-conjectures` at commit `5df6107b116f0228108cccd7ef0a8158c8aa7234`.
-/


open Filter Asymptotics

namespace Nat

/-- A natural number `m` is untouchable when no `n : ℕ` has proper-divisor sum `m`. -/
def IsUntouchable (m : ℕ) : Prop :=
  ¬ ∃ n : ℕ, ∑ d ∈ n.properDivisors, d = m

end Nat

namespace Set

@[inline]
noncomputable abbrev partialDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : ℝ :=
  ((S ∩ A) ∩ Iio b).ncard / (A ∩ Iio b).ncard

noncomputable def lowerDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) : ℝ :=
  atTop.liminf fun (b : β) ↦ S.partialDensity A b

end Set

namespace Erdos247

/-- Erdős (1957): if `n : ℕ → ℕ` is strictly increasing with `limsup n_k / (k+1)^t = ⊤` for all
`t ≥ 1`, then `∑' k, 1 / 2^(n k)` is transcendental over `ℚ`. -/
theorem erdos_247.variants.strong_condition (n : ℕ → ℕ)
    (hn : StrictMono n)
    (h : ∀ t ≥ (1 : ℝ),
      atTop.limsup (fun k => n k / (k.succ : ℝ) ^ t |>.toEReal) = ⊤) :
    Transcendental ℚ (∑' k, (1 : ℝ) / 2 ^ n k) := by
  sorry

end Erdos247

namespace Erdos418

/-- Erdős (1973): the set of untouchable (nonaliquot) natural numbers has positive lower density. -/
theorem erdos_418.variants.sigma :
    0 < {n : ℕ | n.IsUntouchable}.lowerDensity := by
  sorry

/-- Browkin and Schinzel (1995): every integer of the form `2^(k + 1) * 509203` is a non-cototient. -/
theorem erdos_418.variants.soln :
    { 2 ^ (k + 1) * 509203 | k } ⊆ { (n - n.totient : ℕ) | n }ᶜ := by
  sorry

end Erdos418

namespace Erdos267

/-- André-Jeannin (1989): the reciprocal Fibonacci sum `∑' k, 1 / Nat.fib k` is irrational. -/
theorem erdos_267.variants.fibonacci_inverse_sum :
    Irrational <| ∑' k, 1 / (Nat.fib k) := by
  sorry

end Erdos267

namespace Erdos121

/-- `F k N` is the maximum cardinality of `A ⊆ {1, ..., N}` with no `k`-element subset whose
product is a square. -/
noncomputable def F (k N : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧
    (∀ S ⊆ A, S.card = k → ¬ IsSquare (∏ n ∈ S, n)) ∧ A.card = m}

/-- Erdős, Sós, and Sárközy (1995): `F 2 N ~ (6 / π^2) * N`. -/
theorem erdos_121.variants.two :
    (fun N : ℕ => (F 2 N : ℝ)) ~[atTop] fun N : ℕ => 6 / Real.pi ^ 2 * N := by
  sorry

end Erdos121

namespace Erdos244

/-- Romanoff (1934): for every integer `C > 1`, the set `{p + C^k | p prime, k ≥ 0}` has positive
lower density. -/
theorem erdos_244.variants.Romanoff {C : ℕ} (hC : 1 < C) :
    0 < { p + ⌊C ^ k⌋₊ | (p) (k) (_ : p.Prime) }.lowerDensity := by
  sorry

end Erdos244

namespace Erdos1204

/-- A finite set `S ⊆ ℕ` is admissible if it omits at least one residue class mod every prime. -/
def IsAdmissible (S : Finset ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ r : ZMod p, ∀ a ∈ S, (a : ZMod p) ≠ r

/-- `A k` is the minimum largest element of an admissible `k`-element subset of `ℕ`. -/
noncomputable def A (k : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ S : Finset ℕ, S.card = k ∧ IsAdmissible S ∧ ∀ a ∈ S, a ≤ m}

/-- Elliott (1965) / Polymath (2014): `(1/2 - o(1)) k log k ≤ A k`. -/
theorem erdos_1204.variants.A_lower :
    ∀ ε > (0 : ℝ), ∀ᶠ k : ℕ in atTop, (1 / 2 - ε) * k * Real.log k ≤ (A k : ℝ) := by
  sorry

end Erdos1204
end Sub_Palomar_AnalyticAndSieveNT_Challenge

/-! ### Inlined from `Palomar.FarEdgesDominationQuadraticDivisorsAndRichDistances.Challenge` -/
section Sub_Palomar_FarEdgesDominationQuadraticDivisorsAndRichDistances_Challenge

/-!
# Challenge: Far Edges in Bounded-Degree Graphs, Independent Domination, Quadratic Divisor Sums, and Planar Rich Distances

Statement-only module reproducing verbatim twelve `category research solved` theorems from
`google-deepmind/formal-conjectures` at commit `3c015386985e74819d9e30929dda3ed181f2d08e`:
- `Erdos934.erdos_934.variants.{h_one, upper, ccjk_conjecture_false, kmp_liminf, lower_liminf, lower_large_t}`
- `Arxiv2107_00295.{independentDominationEven, independentDominationOdd}`
- `Erdos975.erdos_975.variants.{n2_plus_1_strong, n2_plus_1}`
- `Erdos756.erdos_756`, `Erdos756.erdos_756.variants.bhowmick_general`

All definitions use only standard Mathlib primitives.
-/


section SharedDefs

section MetricDefs

open scoped Finset

variable {X : Type*} [MetricSpace X]

noncomputable def distanceSet (points : Finset X) : Finset ℝ :=
  points.offDiag.image fun (pair : X × X) => dist pair.1 pair.2

noncomputable def distanceMultiplicity (points : Finset X) (d : ℝ) : ℕ :=
  #(points.offDiag.filter fun (pair : X × X) => dist pair.1 pair.2 = d) / 2

end MetricDefs

namespace SimpleGraph

variable {α : Type*} {G : SimpleGraph α} [Fintype α] [DecidableEq α]

def IsDominating (G : SimpleGraph α) (D : Set α) : Prop :=
  ∀ v, v ∈ D ∨ ∃ w ∈ D, G.Adj v w

@[mk_iff]
structure IsNIndepDominatingSet (n : ℕ) (D : Finset α) : Prop where
  isIndep : G.IsIndepSet D
  isDominating : G.IsDominating D
  card_eq : D.card = n

noncomputable def indepDominationNumber (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ D : Finset α, G.IsNIndepDominatingSet n D}

end SimpleGraph

end SharedDefs

namespace Erdos934

open Filter

def HasFarEdges {V : Type*} (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∃ u v w x : V, G.Adj u v ∧ G.Adj w x ∧
    ∀ a ∈ ({u, v} : Set V), ∀ b ∈ ({w, x} : Set V), (t : ℕ∞) ≤ G.edist a b

noncomputable def h (t d : ℕ) : ℕ :=
  sInf {m : ℕ | ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    (∀ v, (G.neighborSet v).ncard ≤ d) → m ≤ G.edgeSet.ncard → HasFarEdges G t}

theorem erdos_934.variants.h_one : ∀ d : ℕ, d ≠ 2 → h 1 d = d + 1 := by
  sorry

theorem erdos_934.variants.upper :
    ∀ t d : ℕ, 1 ≤ t → 2 * h t d ≤ 3 * d ^ t + 2 := by
  sorry

theorem erdos_934.variants.ccjk_conjecture_false :
    ¬ ∀ d : ℕ, h 3 d + d ^ 2 ≤ d ^ 3 + d + 2 := by
  sorry

theorem erdos_934.variants.kmp_liminf :
    ∀ ε > (0 : ℝ), ∀ᶠ d : ℕ in atTop, (253 / 225 - ε) * (d : ℝ) ^ 3 ≤ (h 3 d : ℝ) := by
  sorry

theorem erdos_934.variants.lower_liminf :
    ∀ t : ℕ, 2 ≤ t → ∀ ε > (0 : ℝ), ∀ᶠ d : ℕ in atTop,
      (1 - ε) * (d : ℝ) ^ t ≤ (h t d : ℝ) := by
  sorry

theorem erdos_934.variants.lower_large_t :
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
      ∃ᶠ d : ℕ in atTop, ((629 : ℝ) / 1000) ^ t * (d : ℝ) ^ t ≤ (h t d : ℝ) := by
  sorry

end Erdos934

namespace Arxiv2107_00295

section
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem independentDominationEven (hIso : 0 < G.minDegree) (hEven : Even G.maxDegree) :
    let D := G.maxDegree
    let i := G.indepDominationNumber
    let n := Fintype.card V
    (D + 2)^2 * i ≤ (D^2 + 4) * n := by
  sorry

theorem independentDominationOdd (hIso : 0 < G.minDegree) (hOdd : Odd G.maxDegree) :
    let D := G.maxDegree
    let i := G.indepDominationNumber
    let n := Fintype.card V
    (D + 1) * (D + 3) * i ≤ (D^2 + 3) * n := by
  sorry

end

end Arxiv2107_00295

namespace Erdos975

open Filter Real Polynomial
open scoped ArithmeticFunction.sigma Topology

noncomputable def Erdos975Sum (f : ℤ[X]) (x : ℝ) : ℝ :=
  ∑ n ≤ ⌊x⌋₊, σ 0 ⌊f.eval ↑n⌋₊

theorem erdos_975.variants.n2_plus_1_strong :
    (fun x ↦ Erdos975Sum (X ^ 2 + 1) x - (3 / π) * x * log x) =O[atTop] id := by
  sorry

theorem erdos_975.variants.n2_plus_1 :
    ∃ c > (0 : ℝ), Tendsto (fun x ↦ Erdos975Sum (X ^ 2 + 1) x / (x * log x)) atTop (𝓝 c) := by
  sorry

end Erdos975

namespace Erdos756

open Filter
open scoped Asymptotics

noncomputable def richDistances (A : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ) : Finset ℝ :=
  (distanceSet A).filter fun d => k ≤ distanceMultiplicity A d

noncomputable def maxRichDistances (n : ℕ) : ℕ :=
  sSup {(richDistances A (n + 1)).card | (A : Finset (EuclideanSpace ℝ (Fin 2))) (_ : A.card = n)}

theorem erdos_756.variants.bhowmick_general (m : ℕ) (hm : 1 ≤ m) :
    ∀ᶠ n : ℕ in atTop, ∃ A : Finset (EuclideanSpace ℝ (Fin 2)), A.card = n ∧
      n / (2 * (m + 1)) ≤ (richDistances A (n + m)).card := by
  sorry

theorem erdos_756 :
    (fun n : ℕ => (n : ℝ)) =O[atTop] (fun n : ℕ => (maxRichDistances n : ℝ)) := by
  sorry

end Erdos756
end Sub_Palomar_FarEdgesDominationQuadraticDivisorsAndRichDistances_Challenge

/-! ### Inlined from `Palomar.EgyptianFractionsSeparatedDistancesEquidistributionAndLpRogersShephard.Challenge` -/
section Sub_Palomar_EgyptianFractionsSeparatedDistancesEquidistributionAndLpRogersShephard_Challenge

/-!
# Challenge: Short Egyptian Fractions, Separated Distances, Equidistribution of `(3/2)^n`, and Planar `L_p` Rogers–Shephard

Statement-only module reproducing verbatim eight `category research solved` theorems from
`google-deepmind/formal-conjectures` at commit `3c015386985e74819d9e30929dda3ed181f2d08e`:
- `Erdos304.erdos_304.variants.{upper_1950, upper_1985}`
- `Erdos670.erdos_670.variants.{dim_one, uniform_in_dim}`
- `Equidistribution.{isEquidistributedModuloOne_transcendental_three_halves_pow, isAccumulationPoint_three_halves_pow_infinite}`
- `Arxiv2607_03582.{volume_lpSum_le, volume_lpSum_eq_of_isParallelogramAtOrigin}` (canonical ASCII alias for `Arxiv.«2607.03582»`)

All definitions use only standard Mathlib primitives.
-/


section SharedDefs

open scoped Topology

def IsEquidistributed (a b : ℝ) (s : ℕ → ℝ) : Prop :=
  ∀ c d, c ≤ d → Set.Icc c d ⊆ Set.Icc a b →
  Filter.atTop.Tendsto (fun n => ((Finset.range n).filter
    fun m => s m ∈ Set.Icc c d).card / (n : ℝ)) (𝓝 <| (d - c) / (b - a))

def IsEquidistributedModuloOne (s : ℕ → ℝ) : Prop :=
  IsEquidistributed 0 1 (fun n => Int.fract (s n))

end SharedDefs

namespace Erdos304

open Asymptotics Filter

def unitFractionExpressible (a b : ℕ) : Set ℕ :=
  {k | ∃ s : Finset ℕ, s.card = k ∧ (∀ n ∈ s, n > 1) ∧ (a / b : ℚ) = ∑ n ∈ s, (n : ℚ)⁻¹}

noncomputable def smallestCollection (a b : ℕ) : ℕ := sInf (unitFractionExpressible a b)

noncomputable def smallestCollectionTo (b : ℕ) : ℕ :=
  sSup {smallestCollection a b | a ∈ Finset.Ico 1 b}

theorem erdos_304.variants.upper_1950 :
    (fun b => (smallestCollectionTo b : ℝ)) =O[atTop]
      (fun b => Real.log b / Real.log (Real.log b)) := by
  sorry

theorem erdos_304.variants.upper_1985 :
    (fun b => (smallestCollectionTo b : ℝ)) =O[atTop]
      (fun b => Real.sqrt (Real.log b)) := by
  sorry

end Erdos304

namespace Erdos670

open Filter

def HasSeparatedDistances {X : Type*} [MetricSpace X] (A : Finset X) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ e ∈ A, a ≠ b → c ≠ e → s(a, b) ≠ s(c, e) →
    1 ≤ |dist a b - dist c e|

theorem erdos_670.variants.dim_one :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      ∀ A : Finset (EuclideanSpace ℝ (Fin 1)), A.card = n → HasSeparatedDistances A →
        (1 - ε) * (n : ℝ) ^ 2 ≤ Metric.diam (A : Set (EuclideanSpace ℝ (Fin 1))) := by
  sorry

theorem erdos_670.variants.uniform_in_dim :
    ¬ ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ d : ℕ,
      ∀ A : Finset (EuclideanSpace ℝ (Fin d)), A.card = n → HasSeparatedDistances A →
        (1 - ε) * (n : ℝ) ^ 2 ≤ Metric.diam (A : Set (EuclideanSpace ℝ (Fin d))) := by
  sorry

end Erdos670

namespace Equidistribution

def IsAccumulationPoint (x : ℝ) (s : ℕ → ℝ) : Prop :=
  x ∈ closure (Set.range s \ {x})

theorem isEquidistributedModuloOne_transcendental_three_halves_pow :
    ¬ ∀ x : ℝ, Transcendental ℚ x →
      IsEquidistributedModuloOne (fun n ↦ x * (3 / 2 : ℝ) ^ n) := by
  sorry

theorem isAccumulationPoint_three_halves_pow_infinite :
    {x | IsAccumulationPoint x (fun n => Int.fract <| (3 / 2 : ℝ)^n)}.Infinite := by
  sorry

end Equidistribution

namespace Arxiv.«2607.03582»

open MeasureTheory Real

noncomputable def supportFunction (K : Set (EuclideanSpace ℝ (Fin 2))) (u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ⨆ x : K, inner ℝ (x : EuclideanSpace ℝ (Fin 2)) u

noncomputable def lpSum (p : ℝ) (K L : Set (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∀ u : EuclideanSpace ℝ (Fin 2), inner ℝ x u ≤ (supportFunction K u ^ p + supportFunction L u ^ p) ^ (1 / p)}

def HasCentreOfSymmetry (K : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ c : EuclideanSpace ℝ (Fin 2), ∀ x, x ∈ K ↔ (2 • c - x) ∈ K

noncomputable def rsConstant (q : ℝ) : ℝ :=
  2 * Real.Gamma (1 + 1 / q) ^ 2 / Real.Gamma (1 + 2 / q) + 2

def IsParallelogramAtOrigin (K : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ a b : EuclideanSpace ℝ (Fin 2), LinearIndependent ℝ ![a, b] ∧ K = convexHull ℝ {0, a, b, a + b}

end Arxiv.«2607.03582»

namespace Arxiv2607_03582

open MeasureTheory Real Arxiv.«2607.03582»

theorem volume_lpSum_le (K : Set (EuclideanSpace ℝ (Fin 2))) (hK : Convex ℝ K) (hKc : IsCompact K)
    (hKi : (interior K).Nonempty) (hsym : HasCentreOfSymmetry K) (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ K)
    (p q : ℝ) (hp : 1 < p) (hq : 1 / p + 1 / q = 1) :
    volume (lpSum p K (-K)) ≤ ENNReal.ofReal (rsConstant q) * volume K := by
  sorry

theorem volume_lpSum_eq_of_isParallelogramAtOrigin (K : Set (EuclideanSpace ℝ (Fin 2)))
    (hpar : IsParallelogramAtOrigin K) (p q : ℝ) (hp : 1 < p) (hq : 1 / p + 1 / q = 1) :
    volume (lpSum p K (-K)) = ENNReal.ofReal (rsConstant q) * volume K := by
  sorry

end Arxiv2607_03582
end Sub_Palomar_EgyptianFractionsSeparatedDistancesEquidistributionAndLpRogersShephard_Challenge
