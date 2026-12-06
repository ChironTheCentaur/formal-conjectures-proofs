/-
Copyright 2025 The Formal Conjectures Authors.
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
# Challenge: Erdős–Selfridge Theorem on Consecutive Integer Powers (Erdős #930)

Statement-only module reproducing verbatim both `category research solved` theorems from
`google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/930.lean`) at commit
`3c015386985e74819d9e30929dda3ed181f2d08e`:
- `Erdos930.erdos_930.variants.consecutive_strong` (Erdős–Selfridge 1975, Theorem 2)
- `Erdos930.erdos_930.variants.consecutive_integers` (Erdős–Selfridge 1975, Theorem 1)

All definitions use only standard Mathlib primitives.
-/

@[expose] public section

open Finset

namespace Erdos930

def IsPower (n : ℕ) : Prop :=
  ∃ m l, 1 < l ∧ m^l = n

def nextPrime (k : ℕ) : ℕ :=
  Nat.find (Nat.exists_infinite_primes k)

theorem erdos_930.variants.consecutive_strong :
    ∀ k l n, 3 ≤ k → 2 ≤ l → nextPrime k ≤ n + k →
      ∃ p, k ≤ p ∧ p.Prime ∧
        ¬ (l ∣ Nat.factorization (∏ m ∈ Icc (n + 1) (n + k), m) p) := by
  sorry

theorem erdos_930.variants.consecutive_integers :
    ∀ n k, 0 ≤ n → 2 ≤ k →
      ¬ IsPower (∏ m ∈ Icc (n + 1) (n + k), m) := by
  sorry

end Erdos930
