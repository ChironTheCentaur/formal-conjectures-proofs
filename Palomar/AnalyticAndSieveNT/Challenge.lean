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
# Challenge: Analytic Number Theory, Transcendence, and Sieve Bounds
(Erdős Problems #121, #244, #247, #267, #418, #1204)

Statement-only module reproducing verbatim seven `category research solved` theorems from
`google-deepmind/formal-conjectures` at commit `5df6107b116f0228108cccd7ef0a8158c8aa7234`.
-/

@[expose] public section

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
