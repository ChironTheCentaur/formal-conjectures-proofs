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
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.MaxPrimeFac
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.LiminfLimsup

/-!
# Challenge: Prime Factors, Binomial Coefficients, and Divisibility Matchings (Erdős #205, #368, #384, #454, #650, #683)

Statement-only module reproducing verbatim eight `category research solved` theorems from
`google-deepmind/formal-conjectures` at commit `c6192bc255fb052e82491bcd884b5a4018d0002a`.
All definitions use only standard Mathlib primitives.
-/

@[expose] public section

namespace Erdos205

open Asymptotics Filter
open scoped ArithmeticFunction.Omega

/-- `n` is representable as `2^k + m` with `Ω(m) < f(m)`. -/
def IsRepresentable (f : ℕ → ℝ) (n : ℕ) : Prop :=
  ∃ k m : ℕ, n = 2 ^ k + m ∧ (Ω m : ℝ) < f m

/-- Disproof of representability with `Ω(m) < log log m`. -/
theorem erdos_205.parts.i :
    ¬ ∀ᶠ n : ℕ in atTop, IsRepresentable (fun m => Real.log (Real.log m)) n := by
  sorry

/-- Negation of the universal claim that for every `ε > 0`, all sufficiently large `n` are
representable as `2^k + m` with `Ω(m) < ε log log m` (establishes that at least one `ε > 0` fails). -/
theorem erdos_205.parts.ii :
    ¬ ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      IsRepresentable (fun m => ε * Real.log (Real.log m)) n := by
  sorry

/-- Disproof of representability with `Ω(m) < o(log log m)`. -/
theorem erdos_205.parts.iii :
    ¬ ∃ f : ℕ → ℝ, f =o[atTop] (fun m : ℕ => Real.log (Real.log m)) ∧
      ∀ᶠ n : ℕ in atTop, IsRepresentable f n := by
  sorry

end Erdos205

namespace Erdos368

open Filter

/-- Largest prime factor of `n (n + 1)`. -/
def F (n : ℕ) : ℕ := (n * (n + 1)).maxPrimeFac

/-- For every `δ > 0`, infinitely many `n` satisfy `P^+(n(n+1)) ≤ n^δ`. -/
theorem erdos_368.variants.subpower :
    ∀ δ : ℝ, 0 < δ → ∃ᶠ n : ℕ in atTop, (F n : ℝ) ≤ (n : ℝ) ^ δ := by
  sorry

end Erdos368

namespace Erdos384

/-- Ecklund (1969): for `1 < k < n - 1` and `(n, k) ∉ {(7, 3), (7, 4)}`, `n.choose k` has a prime
divisor `p ≤ n / 2`. -/
theorem erdos_384 (n k : ℕ) (hk : 1 < k) (hkn : k < n - 1) (h₃ : (n, k) ≠ (7, 3))
    (h₄ : (n, k) ≠ (7, 4)) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n.choose k ∧ 2 * p ≤ n := by
  sorry

end Erdos384

namespace Erdos454

open Filter

/-- Minimum of `p_{n+i} + p_{n-i}` over `0 < i < n`. -/
noncomputable def f (n : ℕ) : ℕ :=
  if n ≤ 1 then 0 else ⨅ i : {i : Fin n // 0 < (i : ℕ)}, (n + i).nth Prime + (n - i).nth Prime

/-- `limsup (f(n) - 2 p_n) ≥ 2`. -/
theorem erdos_454.variants.two_le_limsup :
    2 ≤ limsup (fun n => (f n - 2 * n.nth Prime : ℕ∞)) atTop := by
  sorry

end Erdos454

namespace Erdos650

/-- Largest guaranteed divisibility matching size into any interval `(x, x + 2N)`. -/
noncomputable def f (m : ℕ) : ℕ :=
  sSup {r : ℕ | ∀ N : ℕ, ∀ A ⊆ Finset.Icc 1 N, A.card = m → ∀ x : ℝ, 1 ≤ x →
    ∃ a b : Fin r → ℕ, (Function.Injective a) ∧ (Function.Injective b) ∧
      (∀ i, a i ∈ A) ∧ (∀ i, (b i : ℝ) ∈ Set.Ioo x (x + 2 * (N : ℝ))) ∧ (∀ i, a i ∣ b i)}

/-- Erdős–Surányi (1959): `√m ≤ f(m)`. -/
theorem erdos_650.variants.erdos_suranyi (m : ℕ) : Real.sqrt m ≤ (f m : ℝ) := by
  sorry

end Erdos650

namespace Erdos683

/-- Largest prime factor of `n.choose k`. -/
def P (n k : ℕ) : ℕ := (n.choose k).primeFactors.sup id

/-- Sylvester–Schur theorem (Erdős 1934): for `0 < k ≤ n / 2`, `P(n, k) > k`. -/
theorem erdos_683.variant.sylvester_schur :
    ∀ n k : ℕ, 0 < k ∧ k ≤ n / 2 → P n k > k := by
  sorry

end Erdos683

end
