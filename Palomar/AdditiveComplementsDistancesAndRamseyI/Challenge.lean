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
# Challenge: Additive Complements, Planar Distinct Distances, Cube Sums, and Ramsey Theory

Consolidated statement-only umbrella module combining 33 theorems
across 3 disjoint sub-bundle challenges:
- `Palomar.AdditiveComplementsCubesDivisorsAndColoring.Challenge`
- `Palomar.Erdos652PlanarDistinctDistancesAndCrossingLemma.Challenge`
- `Palomar.DiscreteGeometryAndRamseyIII.Challenge`

See `Palomar/AdditiveComplementsDistancesAndRamseyI/README.md` and
`Palomar/AdditiveComplementsDistancesAndRamseyI/formalization.yaml`
for the full per-theorem inventory.
-/

@[expose] public section

/-! ### Inlined from `Palomar.AdditiveComplementsCubesDivisorsAndColoring.Challenge` -/
section Sub_Palomar_AdditiveComplementsCubesDivisorsAndColoring_Challenge

/-!
# Challenge: The 1-2-3 Conjecture, Tenenbaum Divisor Ratios, Consecutive-Sum-Free Sets, Sums of Two Cubes, Additive Complements, and Prime Multiples

Statement-only module reproducing verbatim seventeen `category research solved` theorems from
`google-deepmind/formal-conjectures` at commit `3c015386985e74819d9e30929dda3ed181f2d08e`:
- `OneTwoThreeConjecture.one_two_three_conjecture`
- `Erdos1099.erdos_1099.variants.{factorial, lcm, ratio_sum}`
- `Erdos867.erdos_867.variants.{coppersmith_phillips_lower_bound, freud}`
- `Erdos829.variants.{mahler, mordell}`
- `Erdos785.erdos_785` and `Erdos785.erdos_785.variants.{narkiewicz, ruzsa_lower_bound, chen_fang, sarkozy_szemeredi, ruzsa_upper_bound}`
- `Erdos860.erdos_860.variants.{erdos_pomerance_upper, ruzsa, erdos_selfridge_lower}`

All definitions use only standard Mathlib primitives.
-/


section IndicatorAndConv

namespace Set

variable {α R : Type*} [One R] [Zero R] (A : Set α)

/-- A polymorphic indicator function `𝟙_A` which is `1` on `A` and `0` outside. -/
noncomputable def indicatorOne : α → R := indicator A (fun _ ↦ 1)

end Set

namespace AdditiveCombinatorics

open Finset Set

variable {R : Type*} [Semiring R]

/-- The sum convolution `(f ∗ g) n = ∑_{a+b=n} f(a)g(b)`. -/
def sumConv (f g : ℕ → R) (n : ℕ) : R := ∑ p ∈ antidiagonal n, f p.1 * g p.2

/-- The number of sum representations `1_A ∗ 1_A(n)`. -/
noncomputable def sumRep (A : Set ℕ) : ℕ → ℕ := sumConv (Set.indicatorOne A) (Set.indicatorOne A)

end AdditiveCombinatorics

end IndicatorAndConv

section AdditiveComplementDef

open Filter
open scoped Pointwise

/-- `A` and `B` are *additive complements* if `A + B` contains all large integers. -/
def IsAdditiveComplement (A B : Set ℕ) : Prop :=
  ∀ᶠ n : ℕ in atTop, n ∈ A + B

end AdditiveComplementDef

namespace OneTwoThreeConjecture

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The weighted degree of `v` under the edge weighting `w`. -/
def weightedDegree (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℕ) (v : V) : ℕ :=
  ∑ e ∈ G.incidenceFinset v, w e

/-- An edge weighting `w` is vertex-colouring if adjacent vertices get different weighted degrees. -/
def IsVertexColouringWeighting (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℕ) : Prop :=
  ∀ u v, G.Adj u v → weightedDegree G w u ≠ weightedDegree G w v

/-- `G` has no isolated edge. -/
def NoIsolatedEdge (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ u v, G.Adj u v → 2 ≤ G.degree u ∨ 2 ≤ G.degree v

/-- **The 1-2-3 conjecture** (Karoński–Łuczak–Thomason 2004; proved by Keusch 2024). -/
theorem one_two_three_conjecture :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      NoIsolatedEdge G →
      ∃ w : Sym2 V → ℕ, (∀ e ∈ G.edgeFinset, 1 ≤ w e ∧ w e ≤ 3) ∧
        IsVertexColouringWeighting G w := by
  sorry

end OneTwoThreeConjecture

namespace Erdos1099

open Filter

/-- Sum of `((d_{i+1} / d_i) - 1)^α` over consecutive divisors of `n`. -/
noncomputable def h (α : ℝ) (n : ℕ) : ℝ :=
  ∑ i : Fin (n.divisors.card - 1),
    ((Nat.nth (· ∣ n) (i + 1) : ℝ) / Nat.nth (· ∣ n) i - 1) ^ α

/-- Tenenbaum [Te87, Théorème 1]: `h_α(n!)` is bounded for every `α > 1`. -/
theorem erdos_1099.variants.factorial : ∀ α : ℝ, 1 < α →
    ∃ C : ℝ, ∀ n : ℕ, h α n.factorial ≤ C := by
  sorry

/-- Tenenbaum [Te87, Théorème 1]: `h_α(lcm(1, ..., n))` is bounded for every `α > 1`. -/
theorem erdos_1099.variants.lcm : ∀ α : ℝ, 1 < α →
    ∃ C : ℝ, ∀ n : ℕ, h α ((Finset.Icc 1 n).lcm id) ≤ C := by
  sorry

/-- Erdős–Tenenbaum consecutive divisor ratio sum bound. -/
theorem erdos_1099.variants.ratio_sum : ∃ C : ℝ, ∃ᶠ n : ℕ in atTop,
    ∑ i : Fin (n.divisors.card - 1), ((Nat.nth (· ∣ n) (i + 1) : ℝ) / Nat.nth (· ∣ n) i) -
      n.divisors.card - Real.log n ≤ C := by
  sorry

end Erdos1099

namespace Erdos867

open Filter

/-- A finite set `A` is consecutive-sum-free if no sum of `≥ 2` consecutive elements of `A` lies in `A`. -/
def ConsecutiveSumFree (A : Finset ℕ) : Prop :=
  ∀ m n : ℕ, 2 ≤ (Finset.Icc m n ∩ A).card → (∑ a ∈ Finset.Icc m n ∩ A, a) ∉ A

/-- Freud [Fr93]: density `≥ 19/36`. -/
theorem erdos_867.variants.freud :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∃ A ⊆ Finset.Icc 1 N, ConsecutiveSumFree A ∧
      (((19 / 36 : ℝ) - ε) * (N : ℝ) ≤ (A.card : ℝ)) := by
  sorry

/-- Coppersmith–Phillips [CoPh96]: `(13/24) N - O(1)` lower bound. -/
theorem erdos_867.variants.coppersmith_phillips_lower_bound :
    ∃ C : ℝ, ∀ N : ℕ, ∃ A ⊆ Finset.Icc 1 N, ConsecutiveSumFree A ∧
      ((13 / 24 : ℝ) * (N : ℝ) - C ≤ (A.card : ℝ)) := by
  sorry

end Erdos867

namespace Erdos829

open AdditiveCombinatorics Asymptotics Filter

/-- The set of perfect cubes in `ℕ`. -/
def cubes : Set ℕ := {n | ∃ k, k ^ 3 = n}

namespace variants

/-- Mordell: `limsup (1_cubes ∗ 1_cubes)(n) = ∞`. -/
theorem mordell : limsup (fun n : ℕ => (sumRep cubes n : ℕ∞)) atTop = (⊤ : ℕ∞) := by
  sorry

/-- Mahler [Ma35b]: `(1_cubes ∗ 1_cubes)(n) ≫ (log n)^(1/4)` infinitely often. -/
theorem mahler : ∃ C > (0 : ℝ),
    ∃ᶠ (n : ℕ) in atTop, C * (Real.log n) ^ ((1 : ℝ) / 4) ≤ (sumRep cubes n : ℝ) := by
  sorry

end variants

end Erdos829

namespace Erdos785

open Filter Pointwise
open scoped Topology

/-- The counting function `A(x) = |A ∩ [1, x]|`. -/
noncomputable def counting (A : Set ℕ) (x : ℕ) : ℕ :=
  (A ∩ Set.Icc 1 x).ncard

/-- The largest element of `A` in `[1, x]`. -/
noncomputable def aStar (A : Set ℕ) (x : ℕ) : ℕ :=
  sSup (A ∩ Set.Icc 1 x)

/-- Exact additive complements: `A + B` covers all large integers and `A(x)B(x) ~ x`. -/
def IsExactAdditiveComplement (A B : Set ℕ) : Prop :=
  IsAdditiveComplement A B ∧
    Tendsto (fun x : ℕ => (counting A x * counting B x : ℝ) / (x : ℝ)) atTop (𝓝 1)

/-- Sárközy–Szemerédi [SaSz94]: `A(x)B(x) - x → ∞`. -/
theorem erdos_785 :
    ∀ A B : Set ℕ, A.Infinite → B.Infinite → 0 ∉ A → 0 ∉ B → IsExactAdditiveComplement A B →
      Tendsto (fun x : ℕ => (counting A x * counting B x : ℝ) - (x : ℝ)) atTop atTop := by
  sorry

/-- Eventual linear lower bound `A(x)B(x) - x ≥ c min(A(x), B(x))`: strengthens Sárközy–Szemerédi [SaSz94] (which ruled out global `o(min(A(x), B(x)))`) and follows in Lean from Chen–Fang [ChFa15, Theorem 0.2] with `M = 2`. -/
theorem erdos_785.variants.sarkozy_szemeredi (A B : Set ℕ) (hA : A.Infinite) (hB : B.Infinite)
    (hA₀ : 0 ∉ A) (hB₀ : 0 ∉ B) (h : IsExactAdditiveComplement A B) :
    ∃ c > (0 : ℝ), ∀ᶠ x : ℕ in atTop,
      c * (min (counting A x) (counting B x) : ℝ) ≤
        (counting A x * counting B x : ℝ) - (x : ℝ) := by
  sorry

/-- Chen–Fang [ChFa15, Theorem 0.2]: `A(x)B(x) - x ≥ min(A(x), B(x))^M` for any `M > 1`. -/
theorem erdos_785.variants.chen_fang (A B : Set ℕ) (hA : A.Infinite) (hB : B.Infinite)
    (hA₀ : 0 ∉ A) (hB₀ : 0 ∉ B) (h : IsExactAdditiveComplement A B) (M : ℝ) (hM : 1 < M) :
    ∀ᶠ x : ℕ in atTop,
      (min (counting A x) (counting B x) : ℝ) ^ M ≤
        (counting A x * counting B x : ℝ) - (x : ℝ) := by
  sorry

/-- Narkiewicz [Na59]: `A(2x)/A(x) → 1` and `B(2x)/B(x) → 2` (up to swapping `A, B`). -/
theorem erdos_785.variants.narkiewicz (A B : Set ℕ) (hA : A.Infinite) (hB : B.Infinite)
    (hA₀ : 0 ∉ A) (hB₀ : 0 ∉ B) (h : IsExactAdditiveComplement A B) :
    (Tendsto (fun x : ℕ => (counting A (2 * x) : ℝ) / (counting A x : ℝ)) atTop (𝓝 1) ∧
      Tendsto (fun x : ℕ => (counting B (2 * x) : ℝ) / (counting B x : ℝ)) atTop (𝓝 2)) ∨
    (Tendsto (fun x : ℕ => (counting B (2 * x) : ℝ) / (counting B x : ℝ)) atTop (𝓝 1) ∧
      Tendsto (fun x : ℕ => (counting A (2 * x) : ℝ) / (counting A x : ℝ))
        atTop (𝓝 2)) := by
  sorry

/-- Ruzsa [Ru17, Theorem 1.1]: exact additive complements with `A(x)B(x) - x < w(x)` infinitely often. -/
theorem erdos_785.variants.ruzsa_upper_bound (w : ℕ → ℝ) (hw : Tendsto w atTop atTop) :
    ∃ A B : Set ℕ, A.Infinite ∧ B.Infinite ∧ 0 ∉ A ∧ 0 ∉ B ∧ IsExactAdditiveComplement A B ∧
      ∃ᶠ x : ℕ in atTop, (counting A x * counting B x : ℝ) - (x : ℝ) < w x := by
  sorry

/-- Ruzsa [Ru17, Theorem 1.2]: `A(x)B(x) - x > (1 - ε) a*(x) / A(x)`. -/
theorem erdos_785.variants.ruzsa_lower_bound (A B : Set ℕ) (hA : A.Infinite) (hB : B.Infinite)
    (hA₀ : 0 ∉ A) (hB₀ : 0 ∉ B) (h : IsExactAdditiveComplement A B)
    (hsmall : Tendsto (fun x : ℕ => (counting A (2 * x) : ℝ) / (counting A x : ℝ)) atTop (𝓝 1)) :
    ∀ ε > (0 : ℝ), ∀ᶠ x : ℕ in atTop,
      (1 - ε) * (aStar A x : ℝ) / (counting A x : ℝ)
        < (counting A x * counting B x : ℝ) - (x : ℝ) := by
  sorry

end Erdos785

namespace Erdos860

open Filter Asymptotics

/-- Distinct integers in `(m, m + L)` divisible by the first `π(n)` primes. -/
def HasPrimeMultiples (n m L : ℕ) : Prop :=
  ∃ a : Fin (Nat.primeCounting n) → ℕ,
    Function.Injective a ∧ ∀ i, m < a i ∧ a i < m + L ∧ Nat.nth Nat.Prime i.val ∣ a i

/-- Least `L` working for every `m ≥ 1`. -/
noncomputable def h (n : ℕ) : ℕ :=
  sInf {L : ℕ | ∀ m, 1 ≤ m → HasPrimeMultiples n m L}

/-- Erdős–Pomerance [ErPo80]: `h(n) = O(n^(3/2) / √(log n))`. -/
theorem erdos_860.variants.erdos_pomerance_upper :
    (fun n : ℕ ↦ (h n : ℝ)) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt (Real.log n) := by
  sorry

/-- Erdős–Selfridge [ErPo80]: `h(n) ≥ (3 - ε) n` infinitely often. -/
theorem erdos_860.variants.erdos_selfridge_lower :
    ∀ ε > (0 : ℝ), ∃ᶠ n : ℕ in atTop, (3 - ε) * n ≤ (h n : ℝ) := by
  sorry

/-- Ruzsa [Er92c]: `h(n) / n → ∞`. -/
theorem erdos_860.variants.ruzsa :
    Tendsto (fun n : ℕ ↦ (h n : ℝ) / n) atTop atTop := by
  sorry

end Erdos860
end Sub_Palomar_AdditiveComplementsCubesDivisorsAndColoring_Challenge

/-! ### Inlined from `Palomar.Erdos652PlanarDistinctDistancesAndCrossingLemma.Challenge` -/
section Sub_Palomar_Erdos652PlanarDistinctDistancesAndCrossingLemma_Challenge

/-!
# Challenge: Erdős Problem 652 — Bipartite Planar Distinct Distances and the Crossing Lemma

Statement-only module reproducing verbatim all seven `category research solved` theorems from
`google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/652.lean`) at commit
`3c015386985e74819d9e30929dda3ed181f2d08e`:
- `Erdos652.erdos_652.variants.first`
- `Erdos652.erdos_652.variants.product`
- `Erdos652.erdos_652.variants.elekes`
- `Erdos652.erdos_652.variants.mathialagan`
- `Erdos652.erdos_652.variants.kth_lower_bound`
- `Erdos652.erdos_652.variants.order_sqrt`
- `Erdos652.erdos_652`

All definitions use only standard Mathlib primitives (`EuclideanSpace ℝ (Fin 2)` expanded directly).
-/


open scoped Finset

section MetricDefs

variable {X : Type*} [MetricSpace X]

open Classical in
noncomputable def distinctDistancesFrom (points : Finset X) (pt : X) : ℕ :=
  #((points.erase pt).image fun x => dist x pt)

end MetricDefs

namespace Erdos652

open Filter

open scoped Classical in
def AdmissibleConstant (k : ℕ) (a : ℝ) : Prop :=
  0 < a ∧ ∀ᶠ n : ℕ in atTop, ∃ points : Finset (EuclideanSpace ℝ (Fin 2)),
    points.card = n ∧
      k ≤ (points.filter fun point => (distinctDistancesFrom points point : ℝ) <
        a * Real.sqrt n).card

noncomputable def alpha (k : ℕ) : ℝ :=
  sInf {a | AdmissibleConstant k a}

theorem erdos_652.variants.first (n : ℕ) (hn : 2 ≤ n) :
    ∃ points : Finset (EuclideanSpace ℝ (Fin 2)), points.card = n ∧
      ∃ point ∈ points, distinctDistancesFrom points point = 1 := by
  sorry

theorem erdos_652.variants.product :
    ∃ c : ℝ, 0 < c ∧ ∀ points : Finset (EuclideanSpace ℝ (Fin 2)),
      ∀ p ∈ points, ∀ q ∈ points, p ≠ q →
        c * points.card ≤
          (distinctDistancesFrom points p : ℝ) * distinctDistancesFrom points q := by
  sorry

theorem erdos_652.variants.elekes :
    ∀ k : ℕ, ∃ a : ℝ, AdmissibleConstant k a := by
  sorry

open scoped Classical in
theorem erdos_652.variants.mathialagan :
    ∃ c : ℝ, 0 < c ∧ ∀ P Q : Finset (EuclideanSpace ℝ (Fin 2)),
      2 ≤ P.card → P.card ^ 3 ≤ Q.card →
        ∃ p ∈ P, c * Real.sqrt ((P.card : ℝ) * Q.card) ≤
          (Q.image fun q => dist p q).card := by
  sorry

open scoped Classical in
theorem erdos_652.variants.kth_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ points : Finset (EuclideanSpace ℝ (Fin 2)), ∀ k : ℕ,
      2 ≤ k → k ^ 3 ≤ points.card →
        (points.filter fun point => (distinctDistancesFrom points point : ℝ) <
          c * Real.sqrt ((k : ℝ) * points.card)).card < k := by
  sorry

theorem erdos_652.variants.order_sqrt :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ k : ℕ in atTop,
      c * Real.sqrt k ≤ alpha k ∧ alpha k ≤ C * Real.sqrt k := by
  sorry

theorem erdos_652 : Tendsto alpha atTop atTop := by
  sorry

end Erdos652
end Sub_Palomar_Erdos652PlanarDistinctDistancesAndCrossingLemma_Challenge

/-! ### Inlined from `Palomar.DiscreteGeometryAndRamseyIII.Challenge` -/
section Sub_Palomar_DiscreteGeometryAndRamseyIII_Challenge

/-!
# Challenge: Discrete Geometry, Graph Decompositions, and Ramsey Theory III
(Erdős Problems #184, #193, #195, #198, #232, #1121)

Statement-only module reproducing verbatim nine `category research solved` theorems from
`google-deepmind/formal-conjectures` at commit `5df6107b116f0228108cccd7ef0a8158c8aa7234`.
-/


open Filter SimpleGraph Set MeasureTheory
open scoped EuclideanGeometry
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace SimpleGraph

/-- `D` is an edge-disjoint decomposition of `G` into subgraphs. -/
def IsDecomposition {V : Type*} (G : SimpleGraph V) (D : Finset G.Subgraph) : Prop :=
  Set.PairwiseDisjoint (D : Set G.Subgraph) (fun H ↦ H.edgeSet) ∧
  (⋃ H ∈ D, H.edgeSet) = G.edgeSet

end SimpleGraph

namespace Erdos184

/-- A graph `H` is a cycle or an edge if it is connected and 2-regular, or has exactly one edge. -/
def IsCycleOrEdge {U : Type*} [Fintype U] (H : SimpleGraph U) : Prop :=
  open scoped Classical in
  (H.Connected ∧ H.IsRegularOfDegree 2) ∨ H.edgeFinset.card = 1

open scoped Classical in
/-- Erdős and Gallai (1966): every `n`-vertex graph decomposes into `O(n log n)` edge-disjoint
cycles and single edges. -/
theorem erdos_184.variants.n_log_n :
    ∃ f : ℕ → ℝ,
      (f =O[atTop] fun n : ℕ ↦ (n : ℝ) * Real.log (n : ℝ)) ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      ∃ (D : Finset G.Subgraph),
        (∀ H ∈ D, IsCycleOrEdge H.coe) ∧
        IsDecomposition G D ∧
        (D.card : ℝ) ≤ f (Fintype.card V) := by
  sorry

end Erdos184

namespace Erdos193

/-- An `S`-walk is a sequence whose consecutive differences lie in `S`. -/
def IsSWalk {V : Type*} [AddCommGroup V] (S : Set V) (a : ℕ → V) : Prop :=
  ∀ n, a (n + 1) - a n ∈ S

/-- True if `A` contains three distinct collinear points over `R`. -/
def HasCollinearTriple (R) {V : Type*} [DivisionRing R] [AddCommGroup V] [Module R V] (A : Set V) : Prop :=
  ∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ Collinear R ({x, y, z} : Set V)

/-- Gerver and Ramsey (1979): every infinite-range finite-step walk in `ℤ²` contains three
distinct collinear points. -/
theorem erdos_193_z2 :
    ∀ S : Set (Fin 2 → ℤ), S.Finite →
      ∀ a : ℕ → Fin 2 → ℤ, IsSWalk S a → (range a).Infinite →
      HasCollinearTriple ℚ (range (fun n ↦ (↑) ∘ a n : ℕ → Fin 2 → ℚ)) := by
  sorry

end Erdos193

section APDefs

variable {α : Type*} [AddCommMonoid α]

def List.IsAPOfLengthWith (s : List α) (l : ℕ) (a d : α) : Prop :=
  s = (List.range l).map (fun n ↦ a + n • d) ∨ s = (List.range l).reverse.map (fun n ↦ a + n • d)

def List.IsAPOfLength (s : List α) (l : ℕ) : Prop :=
  ∃ a d : α, s.IsAPOfLengthWith l a d

def HasMonotoneAP {β : Type*} [Preorder β] (f : β → α) (k : ℕ) : Prop :=
  ∃ l : List β, (l.map f).IsAPOfLength k ∧ l.Pairwise (· < ·)

def Set.IsAPOfLengthWith (s : Set α) (l : ℕ∞) (a d : α) : Prop :=
  ENat.card s = l ∧ s = {a + n • d | (n : ℕ) (_ : n < l)}

def Set.IsAPOfLength (s : Set α) (l : ℕ∞) : Prop :=
  ∃ a d : α, s.IsAPOfLengthWith l a d

end APDefs

namespace Erdos195

/-- Geneson (2019): `sSup {k | ∀ f : ℕ ≃ ℤ, HasMonotoneAP f k} ≤ 5`. -/
theorem erdos_195.variants.leq_5_bound :
    5 ≥ sSup {k : ℕ | ∀ f : ℕ ≃ ℤ, HasMonotoneAP f k} := by
  sorry

/-- Adenwalla (2022): `sSup {k | ∀ f : ℕ ≃ ℤ, HasMonotoneAP f k} ≤ 4`. -/
theorem erdos_195.variants.leq_4_bound :
    4 ≥ sSup {k : ℕ | ∀ f : ℕ ≃ ℤ, HasMonotoneAP f k} := by
  sorry

end Erdos195

namespace Erdos198

open Function Set Nat

/-- Baumgartner (1975): every `ℚ`-vector space `V` has a subset `X` meeting every infinite
arithmetic progression while intersecting every `k`-term arithmetic progression in at most two
points. -/
lemma baumgartner_strong (V : Type*) [AddCommGroup V] [Module ℚ V] (k : ℕ) :
    ∃ X : Set V,
      (∀ Y, Y.IsAPOfLength ⊤ → (X ∩ Y).Nonempty) ∧
      (∀ Y, IsAPOfLength Y k → (X ∩ Y).ncard ≤ 2) := by
  sorry

/-- Baumgartner (1975) headline case `k = 3`. -/
lemma baumgartner_headline (V : Type*) [AddCommGroup V] [Module ℚ V] :
    ∃ X : Set V,
      (∀ Y, IsAPOfLength Y ⊤ → (X ∩ Y).Nonempty) ∧
      (∀ Y, IsAPOfLength Y 3 → (X ∩ Y).ncard ≤ 2) := by
  sorry

end Erdos198

namespace Erdos214

/-- A planar set avoids unit distances if no two points lie at distance `1`. -/
def UnitDistanceAvoiding (S : Set ℝ²) : Prop := ∀ x ∈ S, ∀ y ∈ S, dist x y ≠ 1

end Erdos214

namespace Erdos232

noncomputable def ballDensity (A : Set ℝ²) (R : ℝ) : ℝ :=
  (volume (A ∩ Metric.ball 0 R)).toReal / (volume (Metric.ball (0 : ℝ²) R)).toReal

noncomputable def upperDensity (A : Set ℝ²) : ℝ :=
  limsup (ballDensity A) atTop

noncomputable def m₁ : ℝ :=
  sSup {d : ℝ | ∃ A : Set ℝ², NullMeasurableSet A volume ∧
    Erdos214.UnitDistanceAvoiding A ∧ upperDensity A = d}

/-- Hexagonal disc-packing lower bound `π / (8 √3) ≤ m₁`. -/
theorem erdos_232.variants.hexagonal_lower_bound :
    Real.pi / (8 * Real.sqrt 3) ≤ m₁ := by
  sorry

/-- Croft (1967) tortoise construction lower bound `0.22936 ≤ m₁`. -/
theorem erdos_232.variants.croft_lower_bound : 0.22936 ≤ m₁ := by
  sorry

end Erdos232

namespace Erdos1121

/-- Goodman and Goodman (1945) in `ℝ^d`: a non-separable finite family of closed balls of positive
radii `r_1, ..., r_n` can be covered by a single closed ball of radius `∑ r_i`. -/
theorem erdos_1121.variants.higher_dimension {d n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin d))
    (r : Fin n → ℝ) (hr : ∀ i, 0 < r i)
    (hsep : ∀ (v : EuclideanSpace ℝ (Fin d)) (t : ℝ), v ≠ 0 →
      (∀ i, ∀ p ∈ Metric.closedBall (c i) (r i), inner ℝ v p ≠ t) →
      (∀ i, inner ℝ v (c i) < t) ∨ (∀ i, t < inner ℝ v (c i))) :
    ∃ z : EuclideanSpace ℝ (Fin d),
      (⋃ i, Metric.closedBall (c i) (r i)) ⊆ Metric.closedBall z (∑ i, r i) := by
  sorry

end Erdos1121
end Sub_Palomar_DiscreteGeometryAndRamseyIII_Challenge
