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
# Challenge: Zero-Sum Sequences, Sidon Bases, Power Residues, and Minimally Tough Graphs

Consolidated statement-only umbrella module combining 28 theorems
across 3 disjoint sub-bundle challenges:
- `Palomar.SidonSubsetsSmallBasesTotientsAndPowerResidues.Challenge`
- `Palomar.MinimallyToughGraphsCameronErdosAndChungGraham.Challenge`
- `Palomar.NumberTheoryZeroSumsAndGroups.Challenge`

See `Palomar/ZeroSumsSidonBasesAndGraphToughnessI/README.md` and
`Palomar/ZeroSumsSidonBasesAndGraphToughnessI/formalization.yaml`
for the full per-theorem inventory.
-/

@[expose] public section

/-! ### Inlined from `Palomar.SidonSubsetsSmallBasesTotientsAndPowerResidues.Challenge` -/
section Sub_Palomar_SidonSubsetsSmallBasesTotientsAndPowerResidues_Challenge

/-!
# Challenge: Sidon Subsets, Small Additive Bases, Euler Totient Inequalities, and Consecutive Power Residues

Statement-only module reproducing verbatim eleven `category research solved` theorems from
`google-deepmind/formal-conjectures` at commit `3c015386985e74819d9e30929dda3ed181f2d08e`:
- `Erdos772.erdos_772.variants.{alon_erdos, upper_bound}`
- `Erdos806.erdos_806.variants.{alon_bukh_sudakov, erdos_newman}`
- `Erdos1064.erdos_1064`, `Erdos1064.erdos_1064.variants.general_function`
- `Erdos436.erdos_436.parts.i`, `Erdos436.erdos_436.variants.{two_two, three_two, even_three, ge_four}`

All definitions use only standard Mathlib primitives.
-/


section SharedDefs

section DensityDefs

namespace Set

open Filter
open scoped Topology

@[inline]
noncomputable abbrev partialDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : ℝ :=
  ((S ∩ A) ∩ Iio b).ncard / (A ∩ Iio b).ncard

def HasDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (α : ℝ) (A : Set β := Set.univ) : Prop :=
  Tendsto (fun (b : β) => S.partialDensity A b) atTop (𝓝 α)

end Set

end DensityDefs

section AdditiveDefs

namespace Set

variable {α R : Type*} [One R] [Zero R] (A : Set α)

noncomputable def indicatorOne : α → R := indicator A (fun _ ↦ 1)

end Set

namespace AdditiveCombinatorics

open Finset Set

variable {R : Type*} [Semiring R]

def sumConv (f g : ℕ → R) (n : ℕ) : R := ∑ p ∈ antidiagonal n, f p.1 * g p.2

noncomputable def sumRep (A : Set ℕ) : ℕ → ℕ := sumConv (indicatorOne A) (indicatorOne A)

end AdditiveCombinatorics

end AdditiveDefs

def IsSidon {α : Type*} [AddCommMonoid α] (A : Set α) : Prop :=
  ∀ᵉ (i₁ ∈ A) (j₁ ∈ A) (i₂ ∈ A) (j₂ ∈ A),
    i₁ + i₂ = j₁ + j₂ → (i₁ = j₁ ∧ i₂ = j₂) ∨ (i₁ = j₂ ∧ i₂ = j₁)

end SharedDefs

namespace Erdos772

open Filter Real AdditiveCombinatorics

noncomputable def H (k n : ℕ) : ℕ :=
  sSup {r | r ≤ n ∧ ∀ A : Finset ℕ, A.card = n → (∀ m, sumRep A m ≤ k) →
    ∃ S ⊆ A, IsSidon (S : Set ℕ) ∧ r ≤ S.card}

theorem erdos_772.variants.alon_erdos (k : ℕ) (hk : 1 ≤ k) :
    ∃ c > 0, ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ (2 / 3 : ℝ) ≤ H k n := by
  sorry

theorem erdos_772.variants.upper_bound :
    ∃ C : ℝ, ∀ k ≥ 4, ∀ᶠ n : ℕ in atTop,
      (H k n : ℝ) ≤ C * (n : ℝ) ^ (2 / 3 : ℝ) := by
  sorry

end Erdos772

namespace Erdos806

open Filter
open scoped Pointwise

theorem erdos_806.variants.alon_bukh_sudakov : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 n → (A.card : ℝ) ≤ √n →
      ∃ B : Finset ℤ, A.map Nat.castEmbedding ⊆ B + B ∧
        (B.card : ℝ) ≤ C * Real.log (Real.log n) / Real.log n * √n := by
  sorry

theorem erdos_806.variants.erdos_newman : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 n ∧ c * √n ≤ A.card ∧ (A.card : ℝ) ≤ √n ∧
      ∀ B : Finset ℤ, A.map Nat.castEmbedding ⊆ B + B →
        c * Real.log (Real.log n) / Real.log n * √n ≤ B.card := by
  sorry

end Erdos806

namespace Erdos1064

open Nat Filter Topology

theorem erdos_1064 : {n | φ n > φ (n - φ n)}.HasDensity 1 := by
  sorry

open Asymptotics Filter

theorem erdos_1064.variants.general_function (f : ℕ → ℕ)
    (hf : (fun n ↦ (f n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ))) :
    {n : ℕ | φ (n - φ n) + f n < φ n}.HasDensity 1 := by
  sorry

end Erdos1064

namespace Erdos436

open Filter

def IsPowerResidue (k p a : ℕ) : Prop :=
  (a : ZMod p) ≠ 0 ∧ ∃ x : ZMod p, x ^ k = a

noncomputable def r (k m p : ℕ) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : 1 ≤ n ∧ ∀ i < m, IsPowerResidue k p (n + i)), (n : ℕ∞)

noncomputable def runLimsup (k m : ℕ) : ℕ∞ :=
  limsup (r k m) (atTop ⊓ 𝓟 {p | p.Prime})

theorem erdos_436.parts.i : ∀ k ≥ 2, runLimsup k 2 < ⊤ := by
  sorry

theorem erdos_436.variants.two_two : runLimsup 2 2 = 9 := by
  sorry

theorem erdos_436.variants.three_two : runLimsup 3 2 = 77 := by
  sorry

theorem erdos_436.variants.even_three : ∀ k ≥ 2, Even k → runLimsup k 3 = ⊤ := by
  sorry

theorem erdos_436.variants.ge_four : ∀ k ≥ 2, ∀ l ≥ 4, runLimsup k l = ⊤ := by
  sorry

end Erdos436
end Sub_Palomar_SidonSubsetsSmallBasesTotientsAndPowerResidues_Challenge

/-! ### Inlined from `Palomar.MinimallyToughGraphsCameronErdosAndChungGraham.Challenge` -/
section Sub_Palomar_MinimallyToughGraphsCameronErdosAndChungGraham_Challenge

/-!
# Challenge: Minimally Tough Graphs, the Cameron–Erdős Conjecture, and Chung–Graham Sequence Irregularities

Statement-only module reproducing verbatim six `category research solved` theorems from
`google-deepmind/formal-conjectures` at commit `3c015386985e74819d9e30929dda3ed181f2d08e`:
- `Mathoverflow210811.kriesell_conjecture.variants.katona_soltesz_varga`
- `Mathoverflow210811.generalized_kriesell_conjecture_false`
- `Erdos748.erdos_748.variants.{green_sapozhenko, asymptotic}`
- `Erdos480.erdos_480.variants.{chung_graham, chung_graham_best_possible}`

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

namespace Mathoverflow210811

open SimpleGraph

variable {V : Type*}

noncomputable def numComponents (G : SimpleGraph V) (S : Set V) : ℕ :=
  Nat.card (G.induce Sᶜ).ConnectedComponent

def IsTough (G : SimpleGraph V) (t : ℝ) : Prop :=
  ∀ S : Set V, 1 < numComponents G S → t * numComponents G S ≤ S.ncard

def HasToughness (G : SimpleGraph V) (t : ℝ) : Prop :=
  IsTough G t ∧ ∀ t' > t, ¬ IsTough G t'

def IsMinimallyTough (G : SimpleGraph V) (t : ℝ) : Prop :=
  HasToughness G t ∧ ∀ e ∈ G.edgeSet, ¬ IsTough (G.deleteEdges {e}) t

theorem kriesell_conjecture.variants.katona_soltesz_varga (V : Type) [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : IsMinimallyTough G 1) :
    ∃ v, (G.degree v : ℝ) ≤ (Fintype.card V : ℝ) / 3 + 1 := by
  sorry

theorem generalized_kriesell_conjecture_false :
    ¬ ∀ t : ℝ, 0 < t → ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      IsMinimallyTough G t → ∃ v, G.degree v = ⌈2 * t⌉₊ := by
  sorry

end Mathoverflow210811

namespace Erdos748

open Filter Real

open scoped Classical in
noncomputable def f (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).powerset.filter fun A : Finset ℕ ↦ IsSumFree (A : Set ℕ)).card

theorem erdos_748.variants.green_sapozhenko :
    ∃ C : ℝ, ∀ n : ℕ, (f n : ℝ) ≤ C * 2 ^ ((n : ℝ) / 2) := by
  sorry

theorem erdos_748.variants.asymptotic :
    ∃ c₀ c₁ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧
      Tendsto (fun m : ℕ ↦ (f (2 * m) : ℝ) / 2 ^ m) atTop (nhds c₀) ∧
      Tendsto (fun m : ℕ ↦ (f (2 * m + 1) : ℝ) / 2 ^ ((2 * m + 1 : ℝ) / 2)) atTop
        (nhds c₁) := by
  sorry

end Erdos748

namespace Erdos480

open Filter

theorem erdos_480.variants.chung_graham :
    let c : ℝ := 1 + ∑' (k : ℕ+), (1 : ℝ) / (2*k : ℕ).fib
    ∀ (x : ℕ → ℝ), (∀ n, x n ∈ Set.Icc 0 1) →
    ⨅ (n : ℕ+), atTop.liminf (fun m => (n : ℕ) * |x (m + (n : ℕ)) - x m|) ≤ 1 / c := by
  sorry

theorem erdos_480.variants.chung_graham_best_possible :
    let c : ℝ := 1 + ∑' (k : ℕ+), (1 : ℝ) / (2*k : ℕ).fib
    ∀ ε > (0 : ℝ), ¬ (∀ (x : ℕ → ℝ), (∀ n, x n ∈ Set.Icc 0 1) →
    ⨅ (n : ℕ+), atTop.liminf (fun m => (n : ℕ) * |x (m + (n : ℕ)) - x m|) ≤ 1 / c - ε) := by
  sorry

end Erdos480
end Sub_Palomar_MinimallyToughGraphsCameronErdosAndChungGraham_Challenge

/-! ### Inlined from `Palomar.NumberTheoryZeroSumsAndGroups.Challenge` -/
section Sub_Palomar_NumberTheoryZeroSumsAndGroups_Challenge

/-!
# Challenge: Number Theory, Zero-Sums, Unique Sums, and Quasirandom Groups

Statement-only module reproducing verbatim eleven `category research solved` theorems from
`google-deepmind/formal-conjectures` at commit `3c015386985e74819d9e30929dda3ed181f2d08e`:
- `Green5.green_5.variants.gowers_sl_two`
- `Erdos455.erdos_455.variants.liminf`
- `Erdos489.erdos_489.variants.squarefree`
- `Erdos145.erdos_145.variants.le_two`
- `Erdos541.erdos_541.variants.general_moduli`
- `Erdos541.erdos_541.variants.large_primes`
- `Green27.green_27.variants.previous_lower`
- `Green27.green_27.variants.previous_upper`
- `Erdos373.erdos_373.variants.of_lower_bound`
- `Erdos373.erdos_373.variants.of_limit`
- `Erdos263.erdos_263.parts.ii`

All definitions use only standard Mathlib primitives.
-/


section SharedDefs

open scoped Pointwise

/--
A set $S$ is said to be product-free if the product set $S \cdot S$ is disjoint from $S$,
i.e. if the equation $x \cdot y = z$ has no solution with $x, y, z \in S$.
-/
def IsProductFree {M : Type*} [Mul M] (S : Set M) : Prop :=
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
    (S * S) S

/--
`allUniqueSums A` is the set of elements in `α` that can be written as the sum of exactly one
unordered pair of elements from `A`.
-/
def allUniqueSums {α : Type*} [AddCommMonoid α] (A : Set α) : Set α :=
  { n | ∃ p : α × α, p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 + p.2 = n ∧
      ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ + a₂ = n → (a₁ = p.1 ∧ a₂ = p.2) ∨ (a₁ = p.2 ∧ a₂ = p.1) }

/--
A set `A` has no unique representation in its sumset `A + A` if for every pair of elements
`a₁, a₂ ∈ A`, there exist another pair of elements `b₁, b₂ ∈ A` such that `a₁ + a₂ = b₁ + b₂`
and `{a₁, a₂} ≠ {b₁, b₂}`.
-/
def HasNoUniqueRepresentation {α : Type*} [AddCommMonoid α] (A : Finset α) : Prop :=
  allUniqueSums (A : Set α) = ∅

/-- There are infinitely many squarefree natural numbers. -/
theorem Nat.squarefree_infinite : Set.Infinite { n : ℕ | Squarefree n } :=
  Set.Infinite.mono (fun _ hp ↦ hp.squarefree) Nat.infinite_setOfPred_prime

end SharedDefs

namespace Green5

open scoped MatrixGroups

local notation "SL₂" p => SL(2, ZMod p)

/--
For the largest product-free subsets of $\mathrm{SL}_2(\mathbb{F}_p)$ of order $n$, the
best-known upper bound is $O(n^{8/9})$, due to Gowers [Go08].
-/
theorem green_5.variants.gowers_sl_two :
    ∃ C > (0 : ℝ), ∀ (p : ℕ) [Fact p.Prime], ∀ S : Finset (SL₂ p),
      IsProductFree (S : Set (SL₂ p)) →
      (S.card : ℝ) ≤ C * (Fintype.card (SL₂ p) : ℝ) ^ ((8 : ℝ) / 9) := by
  sorry

end Green5

namespace Erdos455

open Filter ENNReal

/-- Let `q : ℕ → ℕ` be a strictly increasing sequence of primes such that
`q (n + 2) - q (n + 1) ≥ q (n + 1) - q n`. Then `liminf q n / (n ^ 2) > 0.352`, and this is proved in
[Ri76]. -/
theorem erdos_455.variants.liminf : ∀ q : ℕ → ℕ, StrictMono q →
    (∀ n, (q n).Prime ∧ q (n + 2) - q (n + 1) ≥ q (n + 1) - q n) →
    liminf (fun n : ℕ => (q n : ℝ≥0∞) / n ^ 2) atTop > 0.352 := by
  sorry

end Erdos455

namespace Erdos489

open Filter
open scoped Topology

/-- The set of positive integers not divisible by any element of `A`. -/
def sievedSet (A : Set ℕ) : Set ℕ := {n : ℕ | 0 < n ∧ ∀ a ∈ A, ¬(a ∣ n)}

/-- The squared-gap sum `∑_{b_i < x} (b_{i+1} - b_i)²`, where `b_i` enumerates the positive
integers not divisible by any element of `A`. -/
noncomputable def GapSumSq (A : Set ℕ) (x : ℕ) : ℝ :=
  open scoped Classical in
  letI B := sievedSet A
  let b := Nat.nth (· ∈ B)
  ∑ i < Nat.count (· ∈ B) x, ((b (i + 1) : ℝ) - b i) ^ 2

/-- When $A = \{p^2 : p \textrm{ prime}\}, B$ is the set of squarefree numbers, and the
existence of this limit was proved by Erdős. This is the $\alpha = 2$ case of Erdős Problem 145. -/
theorem erdos_489.variants.squarefree :
    ∃ L : ℝ, Tendsto
      (fun x : ℕ => GapSumSq {n | ∃ p, Nat.Prime p ∧ n = p ^ 2} x / (x : ℝ))
      atTop (𝓝 L) := by
  sorry

end Erdos489

namespace Erdos145

open Filter
open scoped Topology

/-- Let $s_1 < s_2 < \cdots$ be the sequence of squarefree numbers. -/
noncomputable abbrev s (n : ℕ) : ℕ := Nat.nth Squarefree n

/-- Let $A(x)$ denote the set of indices $n$ for which $s_n \leq x$. -/
noncomputable abbrev A (x : ℝ) : Finset ℕ :=
  (Finset.Icc 0 ⌊x⌋₊).preimage s (Nat.nth_injective Nat.squarefree_infinite).injOn

/--
Erdős [Er51] proved this for all $0\leq \alpha\leq 2$.
-/
theorem erdos_145.variants.le_two {α : ℝ} (hα : α ∈ Set.Icc 0 2) :
    ∃ β : ℝ,
      atTop.Tendsto (fun x : ℝ ↦ 1 / x * ∑ n ∈ A x, (s (n + 1) - s n : ℝ) ^ α) (𝓝 β) := by
  sorry

end Erdos145

namespace Erdos541

open Filter

/-- Gao, Hamidoune, and Wang [GHW10] solved this for all moduli `p` (not necessarily prime). -/
theorem erdos_541.variants.general_moduli (p : ℕ) (a : Fin p → ZMod p)
    (ha₀ : ∃ r, ∀ (S : Finset (Fin p)), S ≠ ∅ → ∑ i ∈ S, a i = 0 → S.card = r) :
      (Set.range a).ncard ≤ 2 := by
  sorry

/-- This was proved by Erdős and Szemerédi [ErSz76] for p sufficiently large. -/
theorem erdos_541.variants.large_primes : ∀ᶠ p in atTop, p.Prime → ∀ a : Fin p → ZMod p,
    (∃ r, ∀ (S : Finset (Fin p)), S ≠ ∅ → ∑ i ∈ S, a i = 0 → S.card = r) →
      (Set.range a).ncard ≤ 2 := by
  sorry

end Erdos541

namespace Green27

open Asymptotics Filter
open scoped Filter

/--
This is $m(p)$ in [Be23]: the size of the smallest set $A \subset \mathbb{Z} / p\mathbb{Z}$ (with
at least two elements) for which no element in the sumset $A + A$ has a unique representation.
-/
noncomputable def m (p : ℕ) : ℝ :=
  (sInf { (A.card) | (A : Finset (ZMod p)) (_ : 2 ≤ A.card) (_ : HasNoUniqueRepresentation A) } : ℝ)

/-- `atTop` restricted to prime numbers. -/
def primesAtTop : Filter ℕ := atTop ⊓ 𝓟 {p : ℕ | p.Prime}

/-- Previous best-known lower bound $\log p \ll m(p)$ from [St76]. -/
theorem green_27.variants.previous_lower :
  (fun p ↦ Real.log (p : ℝ)) =O[primesAtTop] m := by
  sorry

/-- Previous best-known upper bound $m(p) \ll \sqrt{p}$ from [Be23]. -/
theorem green_27.variants.previous_upper :
  m =O[primesAtTop] (fun p ↦ Real.sqrt (p : ℝ)) := by
  sorry

end Green27

namespace Erdos373

open scoped Nat

/--
Let `S` be the set of non-trivial solutions to the equation `n! = a₁! ··· aₖ!`
such that `n - 1 > a₁ ≥ ... ≥ aₖ ≥ 2`.
-/
abbrev S : Set (ℕ × List ℕ) :=
  {(n, l) | n ! = (l.map Nat.factorial).prod ∧ l.Pairwise (· ≥ ·)
    ∧ l.headI < (n - 1 : ℕ) ∧ ∀ a ∈ l, 1 < a }

/--
Show that if `P(n(n−1)) > 4 log n` for large enough `n`, where `P(m)` denotes the
largest prime factor of `m`, then the equation `n!=a_1!a_2!···a_k!`, with
`n−1 > a_1 ≥ a_2 ≥ ··· ≥ a_k ≥ 2`, has only finitely many solutions.
-/
theorem erdos_373.variants.of_lower_bound
    (H : ∀ᶠ (n : ℕ) in Filter.atTop, 4*(n : ℝ).log < (n*(n-1 : ℕ)).maxPrimeFac) :
    S.Finite := by
  sorry

/--
Show that if `P(n(n+1)) / log n → ∞` where `P(m)` denotes the largest prime factor of `m`, then
the equation `n!=a_1!a_2!···a_k!`, with `n−1 > a_1 ≥ a_2 ≥ ··· ≥ a_k ≥ 2`, has only
finitely many solutions.
-/
theorem erdos_373.variants.of_limit
    (H : Filter.atTop.Tendsto (fun (n : ℕ) => (n*(n+1)).maxPrimeFac / (n : ℝ).log) Filter.atTop) :
    S.Finite := by
  sorry

end Erdos373

namespace Erdos263

open Filter
open scoped Topology

/--
We call a **strictly increasing** sequence $a_n$ of positive integers an
_irrationality sequence_ if for any sequence $b_n$ of positive integers with
$\frac{a_n}{b_n} \to 1$ as $n \to \infty$,
the sum $\sum \frac{1}{b_n}$ converges to an irrational number.
-/
def IsIrrationalitySequence (a : ℕ → ℕ) : Prop :=
  (∀ n : ℕ, a n > 0) ∧
    StrictMono a ∧
    (∀ b : ℕ → ℕ, (∀ n : ℕ, b n > 0) ∧
      atTop.Tendsto (fun n : ℕ => (a n : ℝ) / (b n : ℝ)) (𝓝 1) →
      Irrational (∑' n, 1 / (b n : ℝ)))

/--
Must every irrationality sequence $a_n$ in the above sense
satisfy $a_n^{1/n} \to \infty$ as $n \to \infty$?
-/
theorem erdos_263.parts.ii :
    ¬ (∀ a : ℕ → ℕ,
      IsIrrationalitySequence a →
        atTop.Tendsto (fun n : ℕ => (a n : ℝ) ^ (1 / (n : ℝ))) atTop) := by
  sorry

end Erdos263
end Sub_Palomar_NumberTheoryZeroSumsAndGroups_Challenge
