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

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.LiminfLimsup

/-!
# Challenge: Euler Totient and Divisor Structure (Erdős #408, #821, #823, #878, #887, #1100)

Statement-only module reproducing verbatim six `category research solved` theorems from
`google-deepmind/formal-conjectures` at commit `c6192bc255fb052e82491bcd884b5a4018d0002a`.
All definitions use only standard Mathlib primitives.
-/

@[expose] public section

namespace Erdos408

/-- Number of iterations of Euler's totient needed to reach `1`. -/
noncomputable def f (n : ℕ) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ Nat.totient^[k] n = 1}

/-- Pillai (1929) bounds on iterated totients. -/
theorem erdos_408.variants.pillai (n : ℕ) (hn : 2 ≤ n) :
    ⌊(Real.log n - Real.log 2) / Real.log 3⌋₊ + 1 ≤ f n ∧
      f n ≤ ⌊Real.log n / Real.log 2⌋₊ + 1 := by
  sorry

end Erdos408

namespace Erdos821

open Nat Filter

/-- Multiplicity of `n` as a value of Euler's totient function. -/
noncomputable def g (n : ℕ) : ℕ :=
  { m : ℕ | totient m = n }.ncard

/-- Pillai (1929): totient fibers are arbitrarily large. -/
theorem erdos_821.variants.pillai :
    atTop.limsup (fun n : ℕ ↦ (g n : EReal)) = ⊤ := by
  sorry

end Erdos821

namespace Erdos823

open Filter Topology
open scoped ArithmeticFunction.sigma Nat

/-- Pollack (2015) / Erdős (1974): ratios of integers with equal totient are dense in `[1, ∞)`. -/
theorem erdos_823.variants.totient : ∀ α : ℝ, 1 ≤ α →
    ∃ n m : ℕ → ℕ, (∀ k, 0 < n k) ∧ (∀ k, 0 < m k) ∧ (∀ k, φ (n k) = φ (m k)) ∧
      Tendsto (fun k ↦ (n k : ℝ) / m k) atTop (𝓝 α) := by
  sorry

end Erdos823

namespace Erdos878

/-- The function `f(n) = ∑_{p ∣ n} p^(⌊log_p n⌋)`. -/
noncomputable def f (n : ℕ) : ℕ :=
  ∑ p ∈ n.primeFactors, p ^ Nat.log p n

open scoped Classical in
/-- The function `F(n)` maximizing pairwise coprime sums supported on prime divisors of `n`. -/
noncomputable def F (n : ℕ) : ℕ :=
  ((Finset.Icc 2 n).powerset.filter fun A ↦
    A ⊆ Finset.Icc 2 n ∧
      (A : Set ℕ).Pairwise (fun a b ↦ Nat.Coprime a b) ∧
      ∀ a ∈ A, ∀ p, p.Prime → p ∣ a → p ∣ n).sup fun A ↦ ∑ a ∈ A, a

/-- Maximum of `g` on `{0, ..., x}`. -/
noncomputable def maxUpTo (g : ℕ → ℕ) (x : ℕ) : ℕ :=
  (Finset.range (x + 1)).sup g

/-- Disproof of `∀ x, max_{n ≤ x} f(n) = max_{n ≤ x} F(n)`. -/
theorem erdos_878.parts.iii_all :
    ¬ ∀ x : ℕ, maxUpTo f x = maxUpTo F x := by
  sorry

end Erdos878

namespace Erdos887

open Filter Finset Real

/-- Erdős–Rosenfeld (1997): infinitely many `n` have at least 4 divisors in `(√n, √n + C n^(1/4))`. -/
theorem erdos_887.variants.rosenfeld_infinite : ∃ C > (0 : ℝ),
    Infinite {n : ℕ | 5 ≤ #{ d ∈ Ioo ⌊√n⌋₊ ⌈√n + C * n^((1 : ℝ) / 4)⌉₊ | d ∣ n }} := by
  sorry

end Erdos887

namespace Erdos1100

open scoped ArithmeticFunction.omega

/-- Number of coprime consecutive divisor pairs of `n`. -/
noncomputable def tauPerp (n : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin (n.divisors.card - 1) ↦
    Nat.Coprime (Nat.nth (· ∣ n) i) (Nat.nth (· ∣ n) ((i : ℕ) + 1))).card

/-- For every `k`, there is a squarefree `n` with `ω(n) = τ_⊥(n) = k`. -/
theorem erdos_1100.variants.eq_omega (k : ℕ) :
    ∃ n : ℕ, Squarefree n ∧ ω n = k ∧ tauPerp n = k := by
  sorry

end Erdos1100

end
