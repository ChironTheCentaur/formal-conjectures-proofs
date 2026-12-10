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
# Challenge: Conditional Reductions for Erdős–Ulam, Ringel–Kotzig, and Mills Irrationality

Explicitly conditional reduction theorems reducing three landmark results to named unproved
hypotheses (`FaltingsThreeSquares`, `RainbowTreeLarge`, `ShortIntervalPrimes`,
`MahlerRationalPowers`). None of the unconditional parent conjectures is claimed here.
-/

@[expose] public section

/-! ### Inlined from `Palomar.ConditionalReductionsBatchI.ErdosUlamCondChallenge` -/
section Sub_Palomar_ConditionalReductionsBatchI_ErdosUlamCondChallenge

namespace ErdosUlamProblem

/-- Pairwise rational distances in `ℝ²`. -/
def PairwiseRationalDistances (S : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∃ r : ℚ, dist p q = (r : ℝ)

/-- Named unproved Faltings genus-5 hypothesis for three shifted squares. -/
def FaltingsThreeSquares : Prop :=
  ∀ (a c : Fin 3 → ℚ), (∀ i, 0 < c i) → Function.Injective (fun i => (a i, c i)) →
    {x : ℚ | ∀ i, ∃ y : ℚ, y ^ 2 = (x - a i) ^ 2 + c i}.Finite

/-- Conditional reduction of Solymosi–de Zeeuw (2010) from named hypothesis `FaltingsThreeSquares`. -/
theorem erdos_ulam_problem.variants.solymosi_de_zeeuw_of_faltingsThreeSquares
    (hF : FaltingsThreeSquares)
    (S : Set (EuclideanSpace ℝ (Fin 2))) (hd : PairwiseRationalDistances S)
    (hstructure :
      (∃ a b : EuclideanSpace ℝ (Fin 2), a ≠ b ∧
        {x ∈ S | ∃ t : ℝ, x = a + t • (b - a)}.Infinite) ∨
      (∃ (c : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ), 0 < ρ ∧
        {x ∈ S | dist x c = ρ}.Infinite)) :
    (∃ a b : EuclideanSpace ℝ (Fin 2), a ≠ b ∧
        {x ∈ S | ¬ ∃ t : ℝ, x = a + t • (b - a)}.Finite) ∨
    (∃ (c : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ), 0 < ρ ∧
        {x ∈ S | dist x c ≠ ρ}.Finite) := by
  sorry

end ErdosUlamProblem
end Sub_Palomar_ConditionalReductionsBatchI_ErdosUlamCondChallenge

/-! ### Inlined from `Palomar.ConditionalReductionsBatchI.RingelCondChallenge` -/
section Sub_Palomar_ConditionalReductionsBatchI_RingelCondChallenge

namespace Arxiv2001_02665

open SimpleGraph

def IsRainbowLabelling {V : Type} (T : SimpleGraph V) (n : ℕ) (g : V ↪ Fin (2 * n + 1)) :
    Prop :=
  ∀ u v x y, T.Adj u v → T.Adj x y → g u - g v = g x - g y → u = x ∧ v = y

/-- Named unproved MPS rainbow-tree hypothesis for large `n`. -/
def RainbowTreeLarge : Prop :=
  ∀ᶠ (n : ℕ) in Filter.atTop, ∀ {V : Type} [Finite V] (T : SimpleGraph V),
    T.IsTree → T.edgeSet.ncard = n → ∃ g : V ↪ Fin (2 * n + 1), IsRainbowLabelling T n g

theorem kotzig_conjecture_large_of_rainbowTreeLarge (hR : RainbowTreeLarge) :
    ∀ᶠ (n : ℕ) in Filter.atTop, ∀ {V : Type} [Finite V] (T : SimpleGraph V),
      T.IsTree → T.edgeSet.ncard = n →
      ∃ f : Fin (2 * n + 1) → (V ↪ Fin (2 * n + 1)),
        (∀ i v, f i v = f 0 v + i) ∧
        Pairwise (fun i j => Disjoint (T.map (f i)).edgeSet (T.map (f j)).edgeSet) ∧
        ⨆ i, T.map (f i) = (⊤ : SimpleGraph (Fin (2 * n + 1))) := by
  sorry

theorem ringel_conjecture_large_of_rainbowTreeLarge (hR : RainbowTreeLarge) :
    ∀ᶠ (n : ℕ) in Filter.atTop, ∀ {V : Type} [Finite V] (T : SimpleGraph V),
      T.IsTree → T.edgeSet.ncard = n →
      ∃ f : Fin (2 * n + 1) → (V ↪ Fin (2 * n + 1)),
        Pairwise (fun i j => Disjoint (T.map (f i)).edgeSet (T.map (f j)).edgeSet) ∧
        ⨆ i, T.map (f i) = (⊤ : SimpleGraph (Fin (2 * n + 1))) := by
  sorry

end Arxiv2001_02665
end Sub_Palomar_ConditionalReductionsBatchI_RingelCondChallenge

/-! ### Inlined from `Palomar.ConditionalReductionsBatchI.MillsIrrationalCondChallenge` -/
section Sub_Palomar_ConditionalReductionsBatchI_MillsIrrationalCondChallenge

open Filter

namespace Mills

abbrev IsMills (A : ℝ) : Prop := ∀ (n : ℕ+), Prime ⌊A ^ (3 ^ (n : ℕ))⌋₊

abbrev IsMinMills (A : ℝ) : Prop := IsLeast {x | x > 1 ∧ IsMills x} A

/-- Named unproved short-interval prime hypothesis with exponent `θ`. -/
def ShortIntervalPrimes (θ : ℝ) : Prop :=
  ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x → ∃ p : ℕ, p.Prime ∧ x - x ^ θ ≤ p ∧ (p : ℝ) ≤ x

/-- Named unproved Mahler (1957) rational-powers hypothesis. -/
def MahlerRationalPowers : Prop :=
  ∀ r : ℚ, 1 < r → (∀ m : ℤ, (m : ℚ) ≠ r) → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in atTop, Real.exp (-ε * n) < |(r : ℝ) ^ n - round ((r : ℝ) ^ n)|

/-- Conditional reduction of Saito's irrationality of Mills' constant from `ShortIntervalPrimes θ`
(`θ < 2/3`) and `MahlerRationalPowers`. -/
theorem irrational_of_shortIntervalPrimes_mahler {θ : ℝ} (hθ : θ < 2 / 3)
    (hS : ShortIntervalPrimes θ) (hM : MahlerRationalPowers) {A} (hA : IsMinMills A) :
    Irrational A := by
  sorry

end Mills
end Sub_Palomar_ConditionalReductionsBatchI_MillsIrrationalCondChallenge
