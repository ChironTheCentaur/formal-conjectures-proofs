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
# Challenge: Asymptotic Density, Ramsey Theory, Bondy Longest Cycles, and Catalytic Majorization

Consolidated statement-only umbrella module combining 29 theorems
across 3 disjoint sub-bundle challenges:
- `Palomar.NumberTheoryDensityRamseyAndAnalysis.Challenge`
- `Palomar.CatalyticMajorizationAndMaximalSumFreeSets.Challenge`
- `Palomar.GraphTheoryAndRamseyIII.Challenge`

See `Palomar/DensityRamseyQuantumAndCyclesI/README.md` and
`Palomar/DensityRamseyQuantumAndCyclesI/formalization.yaml`
for the full per-theorem inventory.
-/

@[expose] public section

/-! ### Inlined from `Palomar.NumberTheoryDensityRamseyAndAnalysis.Challenge` -/
section Sub_Palomar_NumberTheoryDensityRamseyAndAnalysis_Challenge

/-!
# Challenge: Power-of-Two Avoidance, Ordinal Ramsey, Factorial Divisors, Entire Functions, Hypergraphs, and Powerful Sums

Statement-only module reproducing verbatim fifteen `category research solved` theorems from
`google-deepmind/formal-conjectures` at commit `3c015386985e74819d9e30929dda3ed181f2d08e`:
- `Erdos1136.erdos_1136.variants.multiples_of_three`, `mueller`, `upper_bound`
- `Erdos590.erdos_590.variants.two`, `ge_three_false`
- `Erdos420.erdos_420.variants.log_frequently_lt_two`, `rankin_frequently_lt_two`
- `Erdos1119.erdos_1119.variants.erdos_wetzel`, `erdos_wetzel_ch`
- `Erdos1022.erdos_1022.variants.lt_two`
- `Erdos939.erdos_939.variants.infinite_of_six_le`, `finite`, `seven`, `eight`, `triples`

All definitions use only standard Mathlib primitives.
-/


namespace Set

open Filter
open scoped Topology

/-- Partial density of `S` relative to `A` below `b`. -/
@[inline]
noncomputable abbrev partialDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : ℝ :=
  ((S ∩ A) ∩ Iio b).ncard / (A ∩ Iio b).ncard

/-- Lower density of `S` relative to `A`. -/
noncomputable def lowerDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) : ℝ :=
  atTop.liminf fun (b : β) ↦ S.partialDensity A b

/-- Natural density `α` of `S` relative to `A`. -/
def HasDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (α : ℝ) (A : Set β := Set.univ) : Prop :=
  Tendsto (fun (b : β) => S.partialDensity A b) atTop (𝓝 α)

end Set

noncomputable section
open scoped Classical

namespace Finset

/-- Property B (2-colorability) of a finite hypergraph. -/
def HasPropertyB {α : Type*} (F : Finset (Finset α)) : Prop :=
  ∃ f : α → Fin 2, ∀ A ∈ F, ∃ x ∈ A, ∃ y ∈ A, f x ≠ f y

/-- Subhypergraph induced on vertex set `S`. -/
def hypergraphInduce {V : Type*} (H : Finset (Finset V)) (S : Finset V) : Finset (Finset V) :=
  H.filter (· ⊆ S)

end Finset

end

namespace Nat

/-- A natural number $n$ is $k$-full ($k$-powerful) if $p^k \mid n$ for every prime $p \mid n$. -/
def Full (k : ℕ) (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p^k ∣ n

end Nat

/-- A Finset of numbers is coprime if its `gcd` is 1. -/
@[reducible] def Finset.Coprime (S : Finset ℕ) : Prop := S.gcd id = 1

section OrdinalRamsey

open Cardinal Ordinal

universe u

/-- Ordinal–cardinal Ramsey partition relation $\alpha \to (\beta, c)^2$. -/
def OrdinalCardinalRamsey (α β : Ordinal.{u}) (c : Cardinal.{u}) : Prop :=
  ∀ red blue : SimpleGraph α.ToType, IsCompl red blue →
    (∃ s, red.IsClique s ∧ typeLT s = β) ∨
    ∃ s, blue.IsClique s ∧ #s = c

end OrdinalRamsey

namespace Erdos1136

/-- No two elements of `A` sum to a power of two. -/
def AvoidsPowersOfTwo (A : Set ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ k : ℕ, a + b ≠ 2 ^ k

/-- Müller's set of integers congruent to $3 \cdot 2^i \pmod{2^{i+2}}$. -/
def muellerSet : Set ℕ := {n | ∃ i : ℕ, n ≡ 3 * 2 ^ i [MOD 2 ^ (i + 2)]}

/-- Multiples of $3$ avoid powers of two and have density $1/3$. -/
theorem erdos_1136.variants.multiples_of_three :
    AvoidsPowersOfTwo {n : ℕ | 3 ∣ n} ∧ Set.HasDensity {n : ℕ | 3 ∣ n} (1 / 3) := by
  sorry

/-- Müller [Mu11]: `muellerSet` avoids powers of two and has density $1/2$. -/
theorem erdos_1136.variants.mueller :
    AvoidsPowersOfTwo muellerSet ∧ muellerSet.HasDensity (1 / 2) := by
  sorry

/-- Müller [Mu11]: any set avoiding powers of two has lower density at most $1/2$. -/
theorem erdos_1136.variants.upper_bound (A : Set ℕ) (hA : AvoidsPowersOfTwo A) :
    A.lowerDensity ≤ 1 / 2 := by
  sorry

end Erdos1136

namespace Erdos590

open Cardinal Ordinal

universe u

/-- Specker [Sp57]: $\omega^2 \to (\omega^2, 3)^2$. -/
theorem erdos_590.variants.two : OrdinalCardinalRamsey (ω ^ 2) (ω ^ 2) 3 := by
  sorry

/-- Specker [Sp57]: $\omega^n \nrightarrow (\omega^n, 3)^2$ for $n \ge 3$. -/
theorem erdos_590.variants.ge_three_false {n : ℕ} (h : 3 ≤ n) :
    ¬ OrdinalCardinalRamsey (ω ^ n) (ω ^ n) 3 := by
  sorry

end Erdos590

namespace Erdos420

open Filter
open scoped ArithmeticFunction.sigma

/-- Ratio $\tau((n + \lfloor f(n) \rfloor)!) / \tau(n!)$. -/
noncomputable def F (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  (σ 0 (n + ⌊f n⌋₊).factorial : ℝ) / (σ 0 n.factorial : ℝ)

/-- EGIP [EGIP96, Corollary 2]: for every $c > 0$, $F(c \log n, n) < 2$ infinitely often. -/
theorem erdos_420.variants.log_frequently_lt_two :
    ∀ c > (0 : ℝ), ∃ᶠ n : ℕ in atTop, F (fun m ↦ c * Real.log m) n < 2 := by
  sorry

/-- EGIP [EGIP96, Corollary 2]: iterated-logarithm Rankin bound $F(f, n) < 2$ infinitely often. -/
theorem erdos_420.variants.rankin_frequently_lt_two :
    ∃ᶠ n : ℕ in atTop, F (fun m ↦ Real.log m * Real.log (Real.log m) *
      Real.log (Real.log (Real.log (Real.log m))) /
        (9 * Real.log (Real.log (Real.log m)) ^ 3)) n < 2 := by
  sorry

end Erdos420

namespace Erdos1119

open Cardinal Order
open scoped Cardinal

/-- Erdős [Er64g]: if $\mathfrak{c} > \aleph_1$, a pointwise-countable family of entire functions is countable. -/
theorem erdos_1119.variants.erdos_wetzel (h : ℵ_ 1 < 𝔠) (F : Set (ℂ → ℂ))
    (hF : ∀ f ∈ F, Differentiable ℂ f)
    (hval : ∀ z₀ : ℂ, {y : ℂ | ∃ f ∈ F, f z₀ = y}.Countable) :
    F.Countable := by
  sorry

/-- Erdős [Er64g]: under CH ($\mathfrak{c} = \aleph_1$), an uncountable pointwise-countable family of entire functions exists. -/
theorem erdos_1119.variants.erdos_wetzel_ch (h : 𝔠 = ℵ_ 1) :
    ∃ F : Set (ℂ → ℂ), (∀ f ∈ F, Differentiable ℂ f) ∧
      (∀ z₀ : ℂ, {y : ℂ | ∃ f ∈ F, f z₀ = y}.Countable) ∧
      ¬ F.Countable := by
  sorry

end Erdos1119

namespace Erdos1022

/-- Sparsity threshold for Property B of $t$-bounded hypergraphs. -/
def SparseImpliesPropertyB (t : ℕ) (c : ℝ) : Prop :=
  ∀ F : Finset (Finset ℕ), (∀ A ∈ F, t ≤ A.card) →
    (∀ X : Finset ℕ, X.Nonempty → ((F.hypergraphInduce X).card : ℝ) < c * (X.card : ℝ)) →
    F.HasPropertyB

/-- Wood [Wo13b]: $c_t < 2$ for every $t$. -/
theorem erdos_1022.variants.lt_two :
    ∀ (t : ℕ) (c : ℝ), SparseImpliesPropertyB t c → c < 2 := by
  sorry

end Erdos1022

namespace Erdos939

open Nat

/-- Sets of $r - 2$ coprime positive $r$-powerful numbers whose sum is $r$-powerful. -/
def Erdos939Sums (r : ℕ) :=
    {S : Finset ℕ | S.card = r - 2 ∧ S.Coprime ∧ r.Full (∑ s ∈ S, s) ∧
      ∀ s ∈ S, 0 < s ∧ r.Full s}

/-- There are not at most finitely many solutions for every $r \ge 4$. -/
theorem erdos_939.variants.finite : ¬ ∀ r ≥ 4, (Erdos939Sums r).Finite := by
  sorry

/-- For every $r \ge 6$, `Erdos939Sums r` is infinite. -/
theorem erdos_939.variants.infinite_of_six_le : ∀ r ≥ 6, (Erdos939Sums r).Infinite := by
  sorry

/-- Nitaj [Ni95]: infinitely many coprime $3$-powerful triples with $a + b = c$. -/
theorem erdos_939.variants.triples :
    {(a,b,c) | ({a, b, c} : Finset ℕ).Coprime ∧
      0 < a ∧ 0 < b ∧
      (3).Full a ∧ (3).Full b ∧ (3).Full c ∧
      a + b = c}.Infinite := by
  sorry

/-- Existence of a solution when $r = 7$. -/
theorem erdos_939.variants.seven : (Erdos939Sums 7).Nonempty := by
  sorry

/-- Existence of a solution when $r = 8$. -/
theorem erdos_939.variants.eight : (Erdos939Sums 8).Nonempty := by
  sorry

end Erdos939
end Sub_Palomar_NumberTheoryDensityRamseyAndAnalysis_Challenge

/-! ### Inlined from `Palomar.CatalyticMajorizationAndMaximalSumFreeSets.Challenge` -/
section Sub_Palomar_CatalyticMajorizationAndMaximalSumFreeSets_Challenge

/-!
# Challenge: Catalytic Majorization (Open Quantum Problem #4) and Maximal Sum-Free Sets (Erdős #877)

Statement-only module reproducing verbatim six `category research solved` theorems from
`google-deepmind/formal-conjectures` at commit `3c015386985e74819d9e30929dda3ed181f2d08e`:
- `OpenQuantumProblem4.catalytic_majorization_positive`
- `OpenQuantumProblem4.catalytic_majorization`
- `OpenQuantumProblem4.catalytic_majorization.variants.approximate`
- `OpenQuantumProblem4.catalytic_majorization.variants.approximate_majorizing`
- `Erdos877.erdos_877.variants.cameron_erdos`
- `Erdos877.erdos_877.variants.balogh_liu_sharifzadeh_treglown`

All definitions use only standard Mathlib primitives.
-/


section AdditiveDefs

open scoped Pointwise

def IsSumFree {M : Type*} [Add M] (S : Set M) : Prop :=
  @Disjoint (Set M)
    (@ChainCompletePartialOrder.toPartialOrder (Set M)
      (@ChainCompletePartialOrder.instOfCompleteLattice (Set M)
        (@CompleteBooleanAlgebra.toCompleteLattice (Set M)
          (@CompleteAtomicBooleanAlgebra.toCompleteBooleanAlgebra (Set M)
            Set.instCompleteAtomicBooleanAlgebra))))
    (@HeytingAlgebra.toOrderBot (Set M)
      (@Order.Frame.toHeytingAlgebra (Set M)
        (@CompleteDistribLattice.toFrame (Set M)
          (@CompleteBooleanAlgebra.toCompleteDistribLattice (Set M)
            (@CompleteAtomicBooleanAlgebra.toCompleteBooleanAlgebra (Set M)
              Set.instCompleteAtomicBooleanAlgebra)))))
    (S + S) S

end AdditiveDefs

namespace OpenQuantumProblem4

open scoped BigOperators Matrix

def IsProbabilityVector {ι : Type*} [Fintype ι] (p : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

def tensorProd {ι κ : Type*} (p : ι → ℝ) (r : κ → ℝ) : ι × κ → ℝ :=
  fun x => p x.1 * r x.2

def Majorized {ι : Type*} [Fintype ι] [DecidableEq ι] (p q : ι → ℝ) : Prop :=
  ∃ D ∈ doublyStochastic ℝ ι, D *ᵥ q = p

def CatalyticallyMajorized {ι : Type*} [Fintype ι] [DecidableEq ι] (p q : ι → ℝ) : Prop :=
  ∃ (c : ℕ) (r : Fin c → ℝ), IsProbabilityVector r ∧ Majorized (tensorProd p r) (tensorProd q r)

def IsPermEquivalent {ι : Type*} (p q : ι → ℝ) : Prop :=
  ∃ σ : Equiv.Perm ι, p = q ∘ σ

noncomputable def klimeshFn {d : ℕ} (r : ℝ) (p : Fin d → ℝ) : ℝ :=
  if 1 < r then
    Real.log (∑ i, p i ^ r)
  else if r = 1 then
    ∑ i, p i * Real.log (p i)
  else if 0 < r then
    -Real.log (∑ i, p i ^ r)
  else if r = 0 then
    -(∑ i, Real.log (p i)) / (d : ℝ)
  else
    Real.log (∑ i, p i ^ r)

noncomputable def klimeshFnEReal {d : ℕ} (r : ℝ) (p : Fin d → ℝ) : EReal :=
  if 0 < r then
    (klimeshFn r p : EReal)
  else if ∃ i, p i = 0 then
    ⊤
  else
    (klimeshFn r p : EReal)

theorem catalytic_majorization_positive {d : ℕ} {p q : Fin d → ℝ}
    (hp : IsProbabilityVector p) (hq : IsProbabilityVector q)
    (hp_pos : ∀ i, 0 < p i) (hq_pos : ∀ i, 0 < q i)
    (hneq : ¬ IsPermEquivalent p q) :
    CatalyticallyMajorized p q ↔ ∀ r : ℝ, klimeshFn r p < klimeshFn r q := by
  sorry

theorem catalytic_majorization {d : ℕ} {p q : Fin d → ℝ}
    (hp : IsProbabilityVector p) (hq : IsProbabilityVector q)
    (hzero : ¬ ((∃ i, p i = 0) ∧ (∃ i, q i = 0)))
    (hneq : ¬ IsPermEquivalent p q) :
    CatalyticallyMajorized p q ↔ ∀ r : ℝ, klimeshFnEReal r p < klimeshFnEReal r q := by
  sorry

theorem catalytic_majorization.variants.approximate {d : ℕ} {p q : Fin d → ℝ}
    (hp : IsProbabilityVector p) (hq : IsProbabilityVector q) :
    (∀ ε : ℝ, 0 < ε → ∃ p' : Fin d → ℝ, IsProbabilityVector p' ∧
      (∑ i, |p' i - p i|) < ε ∧ CatalyticallyMajorized p' q) ↔
      ∀ r : ℝ, klimeshFnEReal r p ≤ klimeshFnEReal r q := by
  sorry

theorem catalytic_majorization.variants.approximate_majorizing {d : ℕ} {p q : Fin d → ℝ}
    (hp : IsProbabilityVector p) (hq : IsProbabilityVector q)
    (hzero : ¬ ((∃ i, p i = 0) ∧ (∃ i, q i = 0))) :
    (∀ ε : ℝ, 0 < ε → ∃ q' : Fin d → ℝ, IsProbabilityVector q' ∧
      (∑ i, |q' i - q i|) < ε ∧ CatalyticallyMajorized p q') ↔
      ∀ r : ℝ, klimeshFnEReal r p ≤ klimeshFnEReal r q := by
  sorry

end OpenQuantumProblem4

namespace Erdos877

open Filter Asymptotics Real

def IsMaximalSumFree (n : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ Finset.Icc 1 n ∧ IsSumFree (A : Set ℕ) ∧
    ∀ B ⊆ Finset.Icc 1 n, IsSumFree (B : Set ℕ) → A ⊆ B → A = B

open scoped Classical in
noncomputable def fm (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).powerset.filter fun A : Finset ℕ ↦ IsMaximalSumFree n A).card

theorem erdos_877.variants.cameron_erdos :
    ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ ((n : ℝ) / 4) < fm n := by
  sorry

theorem erdos_877.variants.balogh_liu_sharifzadeh_treglown :
    Tendsto (fun n : ℕ ↦ logb 2 (fm n) / n) atTop (nhds (1 / 4)) := by
  sorry

end Erdos877
end Sub_Palomar_CatalyticMajorizationAndMaximalSumFreeSets_Challenge

/-! ### Inlined from `Palomar.GraphTheoryAndRamseyIII.Challenge` -/
section Sub_Palomar_GraphTheoryAndRamseyIII_Challenge

/-!
# Challenge: Extremal Graph Theory, Longest Cycles, and Ramsey Bounds III
(Lovász/Babai, Dirac/Nash-Williams, Erdős #78, #1013, #1034)

Statement-only module reproducing verbatim eight `category research solved` theorems from
`google-deepmind/formal-conjectures` at commit `5df6107b116f0228108cccd7ef0a8158c8aa7234`.
-/


namespace SimpleGraph

def IsKConnected {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  k < Fintype.card V ∧ ∀ S : Finset V, S.card < k → (G.induce ((S : Set V)ᶜ)).Connected

def cycleLengths {α : Type*} (G : SimpleGraph α) : Set ℕ :=
  {m | ∃ (a : α) (w : G.Walk a a), w.IsCycle ∧ w.length = m}

noncomputable def circumference {α : Type*}
    (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ :=
  sSup G.cycleLengths

noncomputable def graphRamsey {α β : Type*} [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β) : ℕ :=
  sInf { n : ℕ | ∀ (C : SimpleGraph (Fin n)), G.IsContained C ∨ H.IsContained Cᶜ }

noncomputable def classicalRamsey (k l : ℕ) : ℕ :=
  graphRamsey (completeGraph (Fin k)) (completeGraph (Fin l))

noncomputable def diagonalRamsey (k : ℕ) : ℕ :=
  classicalRamsey k k

end SimpleGraph

namespace LovaszConjecture
open SimpleGraph

variable {V : Type*}

def IsVertexTransitive (G : SimpleGraph V) : Prop :=
  ∀ u v : V, ∃ φ : G ≃g G, φ u = v

theorem lovasz_conjecture.variants.babai
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (htrans : IsVertexTransitive G) (hcard : 3 ≤ Fintype.card V) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧
      Real.sqrt (3 * Fintype.card V) ≤ (c.length : ℝ) := by
  sorry

end LovaszConjecture

namespace Arxiv2606_03696
open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

def offWalk {a b : V} {G : SimpleGraph V} (w : G.Walk a b) : Set V :=
  {v | v ∉ w.support}

theorem bondy_conjecture.variants.one {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsKConnected G 1) (hd : ((Fintype.card V : ℝ)) / 2 ≤ G.minDegree)
    {a : V} (C : G.Walk a a) (hC : C.IsCycle) (hlong : C.length = G.circumference)
    (u v : offWalk C) (P : (G.induce (offWalk C)).Walk u v) (hP : P.IsPath) :
    P.support.length + 1 ≤ 1 := by
  sorry

theorem bondy_conjecture.variants.two {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsKConnected G 2) (hd : ((Fintype.card V : ℝ) + 2) / 3 ≤ G.minDegree)
    {a : V} (C : G.Walk a a) (hC : C.IsCycle) (hlong : C.length = G.circumference)
    (u v : offWalk C) (P : (G.induce (offWalk C)).Walk u v) (hP : P.IsPath) :
    P.support.length + 1 ≤ 2 := by
  sorry

end Arxiv2606_03696

namespace Erdos78
open Filter

theorem erdos_78.variants.nonconstructive :
    ∃ C > (1 : ℝ), ∀ᶠ k in atTop, C ^ k < (SimpleGraph.diagonalRamsey k : ℝ) := by
  sorry

end Erdos78

namespace Erdos1013
open SimpleGraph Filter

noncomputable def h3 (k : ℕ) : ℕ :=
  sInf {n : ℕ | ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧ G.chromaticNumber = k}

theorem erdos_1013.variants.graver_yackel :
    ∃ c > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
      c * (Real.log k / Real.log (Real.log k)) * k ^ 2 ≤ (h3 k : ℝ) := by
  sorry

end Erdos1013

namespace Erdos1034
open Filter

def JoinedToTwo {V : Type*} (G : SimpleGraph V) (T Y : Finset V) : Prop :=
  ∀ y ∈ Y, ∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧ G.Adj y u ∧ G.Adj y v

theorem erdos_1034.variants.lower_bound (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ (n : ℕ) in atTop, ∀ G : SimpleGraph (Fin n),
      (n : ℝ) ^ 2 / 4 < (G.edgeSet.ncard : ℝ) →
        ∃ T : Finset (Fin n), G.IsNClique 3 T ∧ ∃ Y : Finset (Fin n),
          JoinedToTwo G T Y ∧ (1 / 6 - ε) * (n : ℝ) ≤ (Y.card : ℝ) := by
  sorry

theorem erdos_1034.variants.upper_bound (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ (n : ℕ) in atTop, ∃ G : SimpleGraph (Fin n),
      (n : ℝ) ^ 2 / 4 < (G.edgeSet.ncard : ℝ) ∧
        ∀ T : Finset (Fin n), G.IsNClique 3 T → ∀ Y : Finset (Fin n),
          JoinedToTwo G T Y → (Y.card : ℝ) ≤ (2 - Real.sqrt (5 / 2) + ε) * (n : ℝ) := by
  sorry

theorem erdos_1034.variants.k4_free (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ (n : ℕ) in atTop, ∃ G : SimpleGraph (Fin n), G.CliqueFree 4 ∧
      (n : ℝ) ^ 2 / 4 < (G.edgeSet.ncard : ℝ) ∧
        ∀ T : Finset (Fin n), G.IsNClique 3 T → ∀ Y : Finset (Fin n),
          JoinedToTwo G T Y → (Y.card : ℝ) ≤ (2 * Real.sqrt 3 - 3 + ε) * (n : ℝ) := by
  sorry

end Erdos1034
end Sub_Palomar_GraphTheoryAndRamseyIII_Challenge
