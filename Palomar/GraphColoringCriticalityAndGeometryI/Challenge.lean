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
# Challenge: List Chromatic Number, Critical Graphs, Perfect Rulers (Restricted Difference Bases), and Discrete Geometry

Consolidated statement-only umbrella module combining 25 theorems
across 2 disjoint sub-bundle challenges:
- `Palomar.ListChromaticSubsetSumFreeAndCriticalGraphs.Challenge`
- `Palomar.GeometryGraphsRulersAndSeries.Challenge`

See `Palomar/GraphColoringCriticalityAndGeometryI/README.md` and
`Palomar/GraphColoringCriticalityAndGeometryI/formalization.yaml`
for the full per-theorem inventory.
-/

@[expose] public section

/-! ### Inlined from `Palomar.ListChromaticSubsetSumFreeAndCriticalGraphs.Challenge` -/
section Sub_Palomar_ListChromaticSubsetSumFreeAndCriticalGraphs_Challenge

/-!
# Challenge: Bipartite List Chromatic Numbers, Subset-Sum-Free Sequences, and Edges in Critical Graphs

Statement-only module reproducing verbatim fifteen `category research solved` theorems from
`google-deepmind/formal-conjectures` at commit `3c015386985e74819d9e30929dda3ed181f2d08e`:
- `Erdos629.erdos_629.variants.{property_b, ert_bounds, hmt_recursion, radhakrishnan_srinivasan, n_three}`
- `Erdos876.erdos_876.variants.{density_zero, recip_sum_lt, recip_sum_bounds, dem_ratio, dem_polynomial}`
- `Erdos917.erdos_917.{parts.i, variants.lower_construction, variants.not_asymptotic, parts.iii, variants.stiebitz_upper}`

All definitions use only standard Mathlib primitives.
-/


section SharedDefs

open Filter
open scoped Topology

namespace Set

@[inline]
noncomputable abbrev partialDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : ℝ :=
  ((S ∩ A) ∩ Iio b).ncard / (A ∩ Iio b).ncard

def HasDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (α : ℝ) (A : Set β := Set.univ) : Prop :=
  Tendsto (fun (b : β) => S.partialDensity A b) atTop (𝓝 α)

end Set

section SubsetSumsDef

variable {M : Type*} [AddCommMonoid M]

def subsetSums (A : Set M) : Set M :=
  {n | ∃ B : Finset M, ↑B ⊆ A ∧ n = ∑ i ∈ B, i}

end SubsetSumsDef

namespace SimpleGraph

def IsKChoosable {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ L : V → Finset ℕ, (∀ v, (L v).card = k) → ∃ C : G.Coloring ℕ, ∀ v, C v ∈ L v

noncomputable def listChromaticNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | IsKChoosable G k}

variable {V : Type*} {G : SimpleGraph V}

variable (G) in
def IsCriticalEdges (edges : Set (Sym2 V)) : Prop :=
  (G.deleteEdges edges).chromaticNumber < G.chromaticNumber

variable (G) in
def IsCriticalEdge (e : Sym2 V) : Prop := G.IsCriticalEdges ({e} : Set (Sym2 V))

def Subgraph.IsCriticalVerts (verts : Set V) (G' : G.Subgraph) : Prop :=
  (G'.deleteVerts verts).coe.chromaticNumber < G'.coe.chromaticNumber

def Subgraph.IsCriticalVertex (v : V) (G' : G.Subgraph) : Prop := G'.IsCriticalVerts {v}

variable (G) in
def IsCritical (k : ℕ) : Prop := G.chromaticNumber = k ∧ ∀ v, (⊤ : G.Subgraph).IsCriticalVertex v

end SimpleGraph

namespace Finset

variable {V : Type*} [DecidableEq V]

def IsUniform (H : Finset (Finset V)) (r : ℕ) : Prop := ∀ e ∈ H, e.card = r

def IsProperHypergraphColoring (H : Finset (Finset V)) {C : Type*} (c : V → C) : Prop :=
  ∀ e ∈ H, ∃ x ∈ e, ∃ y ∈ e, c x ≠ c y

def HypergraphColorable (H : Finset (Finset V)) (k : ℕ) : Prop :=
  ∃ c : V → Fin k, H.IsProperHypergraphColoring c

def HasHypergraphChromaticNumber (H : Finset (Finset V)) (k : ℕ) : Prop :=
  H.HypergraphColorable k ∧ ∀ j < k, ¬ H.HypergraphColorable j

end Finset

namespace Hypergraph

noncomputable def minChromaticEdges (r k : ℕ) : ℕ∞ :=
  ⨅ (n : ℕ) (H : Finset (Finset (Fin n))) (_ : H.IsUniform r)
    (_ : H.HasHypergraphChromaticNumber k), (H.card : ℕ∞)

end Hypergraph

end SharedDefs

namespace Erdos629

open Filter SimpleGraph

noncomputable def n (k : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ G : SimpleGraph (Fin m), G.Colorable 2 ∧ k < G.listChromaticNumber}

theorem erdos_629.variants.property_b (k : ℕ) (hk : 2 ≤ k) :
    (Hypergraph.minChromaticEdges k 3).toNat ≤ n k ∧
      n k ≤ 2 * (Hypergraph.minChromaticEdges k 3).toNat := by
  sorry

theorem erdos_629.variants.ert_bounds (k : ℕ) (hk : 1 ≤ k) :
    2 ^ (k - 1) < n k ∧ n k < k ^ 2 * 2 ^ (k + 2) := by
  sorry

theorem erdos_629.variants.hmt_recursion (k : ℕ) (hk : 2 ≤ k) :
    n k ≤ k * n (k - 2) + 2 ^ k := by
  sorry

theorem erdos_629.variants.radhakrishnan_srinivasan :
    ∃ c > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
      c * 2 ^ k * Real.sqrt (k / Real.log k) ≤ (n k : ℝ) := by
  sorry

theorem erdos_629.variants.n_three : n 3 = 14 := by
  sorry

end Erdos629

namespace Erdos876

open Filter

def IsSubsetSumFree (A : Set ℕ) : Prop :=
  ∀ a ∈ A, 0 < a ∧ a ∉ subsetSums (A ∩ Set.Iio a)

noncomputable def maxRecipSum : ℝ :=
  sSup {s : ℝ | ∃ A : Set ℕ, A.Infinite ∧ IsSubsetSumFree A ∧
    HasSum (fun a : A ↦ (1 : ℝ) / (a : ℕ)) s}

theorem erdos_876.variants.density_zero (A : Set ℕ) (hA : A.Infinite) (hs : IsSubsetSumFree A) :
    A.HasDensity 0 := by
  sorry

theorem erdos_876.variants.recip_sum_lt (A : Set ℕ) (hA : A.Infinite) (hs : IsSubsetSumFree A) :
    ∃ s : ℝ, s < 103 ∧ HasSum (fun a : A ↦ (1 : ℝ) / (a : ℕ)) s := by
  sorry

theorem erdos_876.variants.recip_sum_bounds : 2.064 < maxRecipSum ∧ maxRecipSum < 4 := by
  sorry

theorem erdos_876.variants.dem_ratio :
    ∃ A : Set ℕ, A.Infinite ∧ IsSubsetSumFree A ∧
      Tendsto (fun k : ℕ ↦ (Nat.nth (· ∈ A) (k + 1) : ℝ) / (Nat.nth (· ∈ A) k : ℝ))
        atTop (nhds 1) := by
  sorry

theorem erdos_876.variants.dem_polynomial (δ : ℝ) (hδ : 0 < δ) :
    ∃ A : Set ℕ, A.Infinite ∧ IsSubsetSumFree A ∧
      ∃ C : ℝ, ∀ k : ℕ, (Nat.nth (· ∈ A) k : ℝ) ≤ C * ((k : ℝ) + 1) ^ (3 + δ) := by
  sorry

end Erdos876

namespace Erdos917

open Filter Asymptotics

def IsKCritical {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  G.IsCritical k ∧ ∀ e ∈ G.edgeSet, G.IsCriticalEdge e

noncomputable def f (k n : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ G : SimpleGraph (Fin n), IsKCritical G k ∧ G.edgeSet.ncard = m}

noncomputable def conjecturedValue (k n : ℕ) : ℝ :=
  1 / 2 * (1 - 1 / ((k / 3 : ℕ) : ℝ)) * (n : ℝ) ^ 2

noncomputable def delta (k : ℕ) : ℝ :=
  if k % 3 = 0 then 0 else if k % 3 = 1 then 1 / 7 else 24 / 69

theorem erdos_917.parts.i :
    ∀ k : ℕ, 4 ≤ k → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ 2 ≤ (f k n : ℝ) := by
  sorry

theorem erdos_917.variants.lower_construction (k : ℕ) (hk : 6 ≤ k) :
    ∃ᶠ n : ℕ in atTop,
      1 / 2 * (1 - 1 / (((k / 3 : ℕ) : ℝ) + delta k)) * (n : ℝ) ^ 2 ≤ (f k n : ℝ) := by
  sorry

theorem erdos_917.variants.not_asymptotic (k : ℕ) (hk : 6 ≤ k) (h3 : ¬ 3 ∣ k) :
    ¬ (fun n : ℕ ↦ (f k n : ℝ)) ~[atTop] conjecturedValue k := by
  sorry

theorem erdos_917.parts.iii :
    ¬ ∀ k : ℕ, 6 ≤ k → (fun n : ℕ ↦ (f k n : ℝ)) ~[atTop] conjecturedValue k := by
  sorry

theorem erdos_917.variants.stiebitz_upper (k : ℕ) (hk : 4 ≤ k) :
    ∀ᶠ n : ℕ in atTop,
      f k n < SimpleGraph.extremalNumber n (SimpleGraph.completeGraph (Fin (k - 1))) := by
  sorry

end Erdos917
end Sub_Palomar_ListChromaticSubsetSumFreeAndCriticalGraphs_Challenge

/-! ### Inlined from `Palomar.GeometryGraphsRulersAndSeries.Challenge` -/
section Sub_Palomar_GeometryGraphsRulersAndSeries_Challenge

/-!
# Challenge: Planar Geometry, Triangle-Free Graphs, Perfect Rulers, Lemniscates, and Ahmes Series

Statement-only module reproducing verbatim ten `category research solved` theorems from
`google-deepmind/formal-conjectures` at commit `3c015386985e74819d9e30929dda3ed181f2d08e`:
- `Green70.green_70.variants.empty_pentagon`
- `Green70.green_70.variants.five_visible`
- `Erdos1041.exists_connected_component_contains_two_roots`
- `Erdos1010.erdos_1010.variants.erdos`
- `SimpleGraph.theorem1`
- `SimpleGraph.theorem2`
- `Erdos170.erdos170.existing_bounds`
- `Erdos188.erdos_188.variants.nonempty`
- `Erdos188.erdos_188.variants.estimate`
- `Erdos263.erdos_263.variants.sub_doubly_exponential`

All definitions use only standard Mathlib primitives.
-/


section APDefs

variable {α : Type*} [AddCommMonoid α]

/--
A set $S$ is an arithmetic progression of length $l$ with first term $a$ and difference $d$
if $S = \{a, a + d, ..., a + (l - 1)d\}$, if $l$ is finite, else $S = \{a, a + d, a + 2d, ...\}$.
-/
def Set.IsAPOfLengthWith (s : Set α) (l : ℕ∞) (a d : α) : Prop :=
  ENat.card s = l ∧ s = {a + n • d | (n : ℕ) (_ : n < l)}

end APDefs

namespace Green70

open scoped Finset

/-- `HasCollinear k P` says that some $k$ points of `P` lie on a line. -/
def HasCollinear (k : ℕ) (P : Finset (ℝ × ℝ)) : Prop :=
  ∃ S ⊆ P, #S = k ∧ Collinear ℝ (S : Set (ℝ × ℝ))

/-- `Visible P u v` says that the open segment between `u` and `v` contains no point of `P`. -/
def Visible (P : Finset (ℝ × ℝ)) (u v : ℝ × ℝ) : Prop :=
  ∀ w ∈ P, w ∉ openSegment ℝ u v

/-- `HasMutuallyVisible ℓ P` says that `P` contains $\ell$ mutually visible points. -/
def HasMutuallyVisible (ℓ : ℕ) (P : Finset (ℝ × ℝ)) : Prop :=
  ∃ S ⊆ P, #S = ℓ ∧ (S : Set (ℝ × ℝ)).Pairwise (Visible P)

/-- `HasEmptyPentagon P` says that `P` contains an empty pentagon (a $5$-hole). -/
def HasEmptyPentagon (P : Finset (ℝ × ℝ)) : Prop :=
  ∃ S ⊆ P, #S = 5 ∧ ConvexIndependent ℝ ((↑) : ↥(S : Set (ℝ × ℝ)) → ℝ × ℝ) ∧
    ∀ p ∈ P, p ∈ convexHull ℝ (S : Set (ℝ × ℝ)) → p ∈ S

/-- Generalised empty pentagon theorem [ABBCDHKLPW11, Theorem 3]. -/
theorem green_70.variants.empty_pentagon :
    ∀ k : ℕ, 2 ≤ k → ∃ n₀ : ℕ, ∀ P : Finset (ℝ × ℝ),
      n₀ ≤ #P → HasCollinear k P ∨ HasEmptyPentagon P := by
  sorry

/-- For every $k$, every sufficiently large planar set contains $k$ collinear points or $5$ mutually visible points. -/
theorem green_70.variants.five_visible :
    ∀ k : ℕ, ∃ n₀ : ℕ, ∀ P : Finset (ℝ × ℝ),
      n₀ ≤ #P → HasCollinear k P ∨ HasMutuallyVisible 5 P := by
  sorry

end Green70

namespace Erdos1041

open Polynomial MeasureTheory ENNReal

section ComponentLemma

variable (n : ℕ) (f : ℂ[X]) (hn : n ≥ 2) (hnum : f.natDegree = n)
variable (h_monic : f.Monic)
variable (h : f.rootSet ℂ ⊆ Metric.ball 0 1)
include hn hnum h h_monic

open scoped Classical in
/-- **Erdős–Herzog–Piranian Component Lemma** (1958). -/
theorem exists_connected_component_contains_two_roots :
    ∃ C, C ⊆ {z | ‖f.eval z‖ < 1} ∧ IsConnected C ∧
      2 ≤ (f.roots.filter (· ∈ C)).card := by
  sorry

end ComponentLemma

end Erdos1041

namespace Erdos1010

open SimpleGraph

open scoped Classical in
/-- Erdős [Er62d] triangle supersaturation for $t < c n$. -/
theorem erdos_1010.variants.erdos : ∃ c : ℝ, 0 < c ∧ ∀ n t : ℕ, t < c * n →
    ∀ G : SimpleGraph (Fin n), G.edgeFinset.card = n ^ 2 / 4 + t →
      t * (n / 2) ≤ (G.cliqueFinset 3).card := by
  sorry

end Erdos1010

namespace DegreeSequencesTriangleFree

/-- A sequence of natural numbers is **compact** on a set `S` if consecutive terms at distance `2` differ by `1`. -/
def IsCompactSequenceOn (d : ℕ → ℕ) (S : Set ℕ) : Prop :=
  ∀ k ∈ S, d (k + 2) = d k + 1

end DegreeSequencesTriangleFree

namespace SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The degree sequence of a graph, sorted in nondecreasing order. -/
noncomputable def degreeSequence (G : SimpleGraph α) [DecidableRel G.Adj] : List ℕ :=
  (Finset.univ.val.map fun v : α => G.degree v).sort (· ≤ ·)

/-- The maximum number of occurrences of any term of the degree sequence of `G`. -/
noncomputable def degreeSequenceMultiplicity (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ :=
  letI degs := degreeSequence G
  (List.max? (degs.map (fun d => degs.count d))).getD 0

/-- The degree sequence of `G` is **compact** if it satisfies `IsCompactSequenceOn` for all `k + 2 < |α|`. -/
def HasCompactdegreeSequence (G : SimpleGraph α) [DecidableRel G.Adj] : Prop :=
  DegreeSequencesTriangleFree.IsCompactSequenceOn (fun k => (degreeSequence G).getD k 0) {k | k + 2 < Fintype.card α}

omit [DecidableEq α] in
/-- **Theorem 1.** If a connected triangle-free graph has `f = 2`, then it is bipartite, has minimum degree `1`, and its degree sequence is compact. -/
theorem theorem1 (G : SimpleGraph α) (h_conn: G.Connected) [DecidableRel G.Adj]
    (h₁ : G.CliqueFree 3) (h₂ : degreeSequenceMultiplicity G = 2) :
    G.IsBipartite ∧ G.minDegree = 1 ∧ HasCompactdegreeSequence G := by
  sorry

omit [DecidableEq α] in
/-- **Theorem 2.** Every connected triangle-free graph is an induced subgraph of one with `f = 3`. -/
theorem theorem2 (G : SimpleGraph α) [DecidableRel G.Adj] (h_conn: G.Connected)
    (h : G.CliqueFree 3) :
    ∃ (β : Type*) (_ : Fintype β) (H : SimpleGraph β) (_ : DecidableRel H.Adj) (i : G ↪g H),
      H.CliqueFree 3 ∧ degreeSequenceMultiplicity H = 3 := by
  sorry

end SimpleGraph

namespace Erdos170

open scoped Topology

/-- An $N$-perfect ruler (difference basis w.r.t. $N$). -/
@[reducible]
def PerfectRuler (N : ℕ) (A : Finset ℕ) : Prop :=
  ∀ k ∈ Finset.range (N + 1), ∃ᵉ (a₀ ∈ A) (a₁ ∈ A), k = a₁ - a₀

/-- The set of all $N$-perfect rulers of length $N$. -/
def PerfectRulersLengthN (N : ℕ) :
    Finset (Finset ℕ) := (Finset.range (N + 1)).powerset.filter (PerfectRuler N)

/-- The trivial ruler with all marks $\{0, \dots, N\}$. -/
abbrev TrivialRuler (N : ℕ) : Finset ℕ := Finset.range (N+1)

/-- The trivial ruler is an $N$-perfect ruler. -/
lemma trivial_ruler_is_perfect (N : ℕ) : TrivialRuler N ∈ PerfectRulersLengthN N :=
  Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl,
    fun k hk => ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N), k, hk, (Nat.sub_zero k).symm⟩⟩

/-- Minimum cardinality of an $N$-perfect ruler of length $N$. -/
def F (N : ℕ) : ℕ :=
    Finset.min' (Finset.image Finset.card (PerfectRulersLengthN N))
                (Finset.image_nonempty.mpr ⟨TrivialRuler N, trivial_ruler_is_perfect N⟩)

/-- Leech's lower bound [Le56]. -/
noncomputable abbrev lower_bound := √(sSup {2 * (1 - Real.sin θ / θ) | θ ≠ 0})

/-- Wichmann's upper bound [Wi63]. -/
noncomputable abbrev upper_bound := √3

/-- Existence and Leech–Wichmann bounds for $\lim F(N) / \sqrt{N}$. -/
lemma erdos170.existing_bounds :
  ∃ x ∈ Set.Icc lower_bound upper_bound,
    Filter.Tendsto (fun N => F N / √N) Filter.atTop (𝓝 x) := by
  sorry

end Erdos170

namespace Erdos188

/-- The set of $k$ admitting a red/blue colouring of $\mathbb{R}^2$ with no red unit distance and no blue unit-step $k$-AP. -/
def s := { k : ℕ | ∃ blue : Set ℂ,
  (Set.univ \ blue).Pairwise (fun c₁ c₂ => dist c₁ c₂ ≠ 1) ∧
    ¬ (∃ᵉ (bs ⊆ blue) (z) (d), ‖d‖ = 1 ∧ bs.IsAPOfLengthWith k z d) }

/-- Existence of a finite $M$ in `s` (Erdős–Graham–Montgomery–Rothschild–Spencer–Straus 1975). -/
theorem erdos_188.variants.nonempty : s.Nonempty := by
  sorry

/-- Juhász's lower bound $M \ge 5$ and the EGMRSS upper bound $M \le 10^7$. -/
theorem erdos_188.variants.estimate : (∀ k, k ∈ s → 5 ≤ k) ∧ (∃ k ∈ s, k ≤ 10000000) := by
  sorry

end Erdos188

namespace Erdos263

open Filter
open scoped Topology

/-- Strictly increasing irrationality sequence definition. -/
def IsIrrationalitySequence (a : ℕ → ℕ) : Prop :=
  (∀ n : ℕ, a n > 0) ∧
    StrictMono a ∧
    (∀ b : ℕ → ℕ, (∀ n : ℕ, b n > 0) ∧
      atTop.Tendsto (fun n : ℕ => (a n : ℝ) / (b n : ℝ)) (𝓝 1) →
      Irrational (∑' n, 1 / (b n : ℝ)))

/-- Kovač–Tao [KoTa24] sub-doubly-exponential non-irrationality criterion. -/
theorem erdos_263.variants.sub_doubly_exponential (a: ℕ -> ℕ)
    (ha' : StrictMono a)
    (ha'' : Summable (fun n : ℕ => 1 / (a n : ℝ)))
    (ha''' : atTop.Tendsto (fun n : ℕ => (a (n + 1) : ℝ) / a n ^ 2) (𝓝 0)) :
    ¬ IsIrrationalitySequence a := by
  sorry

end Erdos263
end Sub_Palomar_GeometryGraphsRulersAndSeries_Challenge
