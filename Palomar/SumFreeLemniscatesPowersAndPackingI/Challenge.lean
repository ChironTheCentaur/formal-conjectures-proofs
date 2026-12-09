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
# Challenge: Sum-Free Sets, Lemniscates, Consecutive Powers, Tree Packing, and Unit Distances

Consolidated statement-only umbrella module combining 33 theorems
across 3 disjoint sub-bundle challenges:
- `Palomar.SumFreeLemniscatesAndRestrictedBases.Challenge`
- `Palomar.UnitDistanceQuadraticFormsTreePackingRamseyAndLcm.Challenge`
- `Palomar.ErdosSelfridgeConsecutivePowers.Challenge`

See `Palomar/SumFreeLemniscatesPowersAndPackingI/README.md` and
`Palomar/SumFreeLemniscatesPowersAndPackingI/formalization.yaml`
for the full per-theorem inventory.
-/

@[expose] public section

/-! ### Inlined from `Palomar.SumFreeLemniscatesAndRestrictedBases.Challenge` -/
section Sub_Palomar_SumFreeLemniscatesAndRestrictedBases_Challenge

/-!
# Challenge: Sum-Free Subsets, Polynomial Lemniscate Components, and Restricted Additive Bases

Statement-only module reproducing verbatim sixteen `category research solved` theorems from
`google-deepmind/formal-conjectures` at commit `3c015386985e74819d9e30929dda3ed181f2d08e`:
- `Erdos787.erdos_787.variants.{integers, klarner, choi, ruzsa}`
- `Erdos1048.erdos_1048.variants.{pommerenke_ncard_components, pommerenke_diam_tendsto_zero, r_le_one, diam_ge_two, diam_ge_two_is_best, diam_gt_inv_r, diam_gt_two_sub_sq}`
- `Erdos338.erdos_338.variants.{bateman, kelly, kelly_lowerDensity, squares, hegyvari_hennecart_plagne}`

All definitions use only standard Mathlib primitives.
-/


section SharedDefs

open Filter

namespace Finset

variable {α : Type*} [Add α] [DecidableEq α]

def restrictedSumset (S : Finset α) : Finset α :=
  S.offDiag.image (fun p => p.1 + p.2)

end Finset

namespace Set

@[inline]
noncomputable abbrev partialDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : ℝ :=
  ((S ∩ A) ∩ Iio b).ncard / (A ∩ Iio b).ncard

noncomputable def lowerDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) : ℝ :=
  atTop.liminf fun (b : β) ↦ S.partialDensity A b

end Set

end SharedDefs

namespace Erdos787

open Filter Asymptotics

noncomputable def g (G : Type*) [Add G] [DecidableEq G] (n : ℕ) : ℕ :=
  sSup {m : ℕ | ∀ A : Finset G, A.card = n →
    ∃ B ⊆ A, m ≤ B.card ∧ Disjoint B.restrictedSumset A}

theorem erdos_787.variants.integers (n : ℕ) : g ℤ n = g ℝ n := by
  sorry

theorem erdos_787.variants.klarner :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, c * Real.log n ≤ (g ℝ n : ℝ) := by
  sorry

theorem erdos_787.variants.choi :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, (g ℝ n : ℝ) ≤ (n : ℝ) ^ (2 / 5 + ε) := by
  sorry

theorem erdos_787.variants.ruzsa :
    ∃ C > (0 : ℝ), ∀ᶠ n : ℕ in atTop, (g ℝ n : ℝ) ≤ Real.exp (C * Real.sqrt (Real.log n)) := by
  sorry

end Erdos787

namespace Erdos1043

def levelSet (f : Polynomial ℂ) : Set ℂ :=
  {z : ℂ | ‖f.eval z‖ ≤ 1}

end Erdos1043

namespace Erdos1048

open Polynomial Erdos1043

def openLevelSet (f : Polynomial ℂ) : Set ℂ :=
  {z : ℂ | ‖f.eval z‖ < 1}

theorem erdos_1048.variants.pommerenke_ncard_components (r : ℝ) (hr : 1 < r) (n : ℕ) (hn : 1 ≤ n)
    (f : ℂ[X]) (hf : f = (X : ℂ[X]) ^ n - C ((r : ℂ) ^ n)) :
    {C : Set ℂ | ∃ z ∈ levelSet f, C = connectedComponentIn (levelSet f) z}.ncard = n := by
  sorry

theorem erdos_1048.variants.pommerenke_diam_tendsto_zero (r : ℝ) (hr : 1 < r) (ε : ℝ)
    (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ f : ℂ[X], f = (X : ℂ[X]) ^ n - C ((r : ℂ) ^ n) →
      ∀ z ∈ levelSet f,
        Metric.ediam (connectedComponentIn (levelSet f) z) < ENNReal.ofReal ε := by
  sorry

theorem erdos_1048.variants.r_le_one (r : ℝ) (hr₀ : 0 < r) (hr₁ : r ≤ 1) (f : ℂ[X])
    (hmonic : f.Monic) (hdeg : f.degree ≥ 1) (hroots : ∀ z ∈ f.roots, ‖z‖ ≤ r) :
    ∃ z ∈ openLevelSet f, ENNReal.ofReal (2 - r) <
      Metric.ediam (connectedComponentIn (openLevelSet f) z) := by
  sorry

theorem erdos_1048.variants.diam_ge_two (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1 / 2) (f : ℂ[X])
    (hmonic : f.Monic) (hdeg : f.degree ≥ 1) (hroots : ∀ z ∈ f.roots, ‖z‖ ≤ r) :
    2 ≤ Metric.ediam (connectedComponentIn (levelSet f) 0) := by
  sorry

theorem erdos_1048.variants.diam_ge_two_is_best (n : ℕ) (hn : 1 ≤ n) :
    Metric.ediam (connectedComponentIn (levelSet ((X : ℂ[X]) ^ n)) 0) = 2 := by
  sorry

theorem erdos_1048.variants.diam_gt_inv_r (r : ℝ) (hr₀ : 1 / 2 < r)
    (hr₁ : r ≤ (Real.sqrt 5 - 1) / 2) (f : ℂ[X]) (hmonic : f.Monic) (hdeg : f.degree ≥ 1)
    (hroots : ∀ z ∈ f.roots, ‖z‖ ≤ r) :
    ENNReal.ofReal (1 / r) < Metric.ediam (connectedComponentIn (levelSet f) 0) := by
  sorry

theorem erdos_1048.variants.diam_gt_two_sub_sq (r : ℝ) (hr₀ : (Real.sqrt 5 - 1) / 2 ≤ r)
    (hr₁ : r ≤ 1) (f : ℂ[X]) (hmonic : f.Monic) (hdeg : f.degree ≥ 1)
    (hroots : ∀ z ∈ f.roots, ‖z‖ ≤ r) :
    ENNReal.ofReal (2 - r ^ 2) < Metric.ediam (connectedComponentIn (levelSet f) 0) := by
  sorry

end Erdos1048

namespace Erdos338

open Filter

def HasOrder (A : Set ℕ) (h : ℕ) : Prop :=
  ∀ᶠ m in atTop, ∃ S : Multiset ℕ, (∀ x ∈ S, x ∈ A) ∧ S.card ≤ h ∧ S.sum = m

def HasRestrictedOrder (A : Set ℕ) (t : ℕ) : Prop :=
  ∀ᶠ m in atTop, ∃ S : Finset ℕ, (∀ x ∈ S, x ∈ A) ∧ S.card ≤ t ∧ ∑ x ∈ S, x = m

noncomputable def basisOrder (A : Set ℕ) : ℕ∞ :=
  ⨅ (h : ℕ) (_ : HasOrder A h), (h : ℕ∞)

noncomputable def restrictedOrder (A : Set ℕ) : ℕ∞ :=
  ⨅ (t : ℕ) (_ : HasRestrictedOrder A t), (t : ℕ∞)

theorem erdos_338.variants.bateman (h : ℕ) (hh : 3 ≤ h) :
    basisOrder (insert 1 {x : ℕ | 0 < x ∧ h ∣ x}) = h ∧
      ¬ ∃ t, HasRestrictedOrder (insert 1 {x : ℕ | 0 < x ∧ h ∣ x}) t := by
  sorry

theorem erdos_338.variants.kelly (A : Set ℕ) (hA : HasOrder A 2) : HasRestrictedOrder A 4 := by
  sorry

theorem erdos_338.variants.kelly_lowerDensity (A : Set ℕ) (hA : HasOrder A 2)
    (hd : 0 < A.lowerDensity) : HasRestrictedOrder A 3 := by
  sorry

theorem erdos_338.variants.squares :
    basisOrder (Set.range fun k : ℕ ↦ k ^ 2) = 4 ∧
      restrictedOrder (Set.range fun k : ℕ ↦ k ^ 2) = 5 := by
  sorry

theorem erdos_338.variants.hegyvari_hennecart_plagne :
    ∀ k : ℕ, 2 ≤ k → ∃ A : Set ℕ,
      basisOrder A = k ∧ restrictedOrder A = (2 ^ (k - 2) + k - 1 : ℕ) := by
  sorry

end Erdos338
end Sub_Palomar_SumFreeLemniscatesAndRestrictedBases_Challenge

/-! ### Inlined from `Palomar.UnitDistanceQuadraticFormsTreePackingRamseyAndLcm.Challenge` -/
section Sub_Palomar_UnitDistanceQuadraticFormsTreePackingRamseyAndLcm_Challenge

/-!
# Challenge: Unit-Distance Chromatic Numbers, Kaplansky's u-Invariant, Tree Packings, Odd-Cycle Ramsey Numbers, and Pairwise LCM Sets

Statement-only module reproducing verbatim fifteen `category research solved` theorems from
`google-deepmind/formal-conjectures` at commit `3c015386985e74819d9e30929dda3ed181f2d08e`:
- `Erdos704.erdos_704.{variants.frankl_wilson, parts.i}`
- `KaplanskyUInvariant.u_invariant_values.variants.{not_three, not_five, not_seven}`
- `Erdos743.erdos_743.variants.{stars_or_paths, all_but_two_stars}`
- `Erdos554.erdos_554.variants.{lower_bound, upper_bound, acjmr, day_johnson}`
- `Erdos441.erdos_441.variants.{lower_bound, erdos_upper_bound, chen_dai_upper_bound, chen}`

All definitions use only standard Mathlib primitives.
-/


namespace Erdos704

open Filter SimpleGraph

def unitDistanceGraph (n : ℕ) : SimpleGraph (EuclideanSpace ℝ (Fin n)) where
  Adj x y := dist x y = 1
  symm := ⟨fun x y h => (dist_comm x y).symm.trans h⟩
  loopless := ⟨fun x h => one_ne_zero (h.symm.trans (dist_self x))⟩

theorem erdos_704.variants.frankl_wilson :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      ∀ k : ℕ, (unitDistanceGraph n).Colorable k → (1 - ε) * 1.2 ^ n ≤ (k : ℝ) := by
  sorry

theorem erdos_704.parts.i :
    (∃ c > (1 : ℝ), ∀ᶠ n : ℕ in atTop,
      ∀ k : ℕ, (unitDistanceGraph n).Colorable k → c ^ n ≤ (k : ℝ)) ∧
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      ∃ k : ℕ, (unitDistanceGraph n).Colorable k ∧ (k : ℝ) ≤ C ^ n := by
  sorry

end Erdos704

namespace QuadraticForm

variable (F : Type*) [Field F]

def anisotropicDims : Set ℕ :=
  {n | ∃ Q : QuadraticForm F (Fin n → F), Q.Anisotropic ∧ Q.Nondegenerate}

end QuadraticForm

namespace KaplanskyUInvariant

open QuadraticForm

def IsUInvariant (n : ℕ) : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : NeZero (2 : F)), IsGreatest (anisotropicDims F) n

theorem u_invariant_values.variants.not_three : ¬ IsUInvariant 3 := by
  sorry

theorem u_invariant_values.variants.not_five : ¬ IsUInvariant 5 := by
  sorry

theorem u_invariant_values.variants.not_seven : ¬ IsUInvariant 7 := by
  sorry

end KaplanskyUInvariant

namespace Erdos743

open SimpleGraph

def IsPacking (n : ℕ) (S : Set ℕ) (T : (k : ℕ) → SimpleGraph (Fin k)) : Prop :=
  ∃ f : (k : S) → Fin k → Fin n, (∀ k : S, Function.Injective (f k)) ∧
    ∀ k l : S, (k : ℕ) < (l : ℕ) →
      Disjoint ((T k).map (f k)).edgeSet ((T l).map (f l)).edgeSet

theorem erdos_743.variants.stars_or_paths (n : ℕ) (T : (k : ℕ) → SimpleGraph (Fin k))
    (hT : ∀ k ∈ Set.Icc 2 n, (T k).IsTree ∧
      ((∃ c : Fin k, T k = starGraph c) ∨ Nonempty (T k ≃g pathGraph k))) :
    IsPacking n (Set.Icc 2 n) T := by
  sorry

theorem erdos_743.variants.all_but_two_stars (n : ℕ) (T : (k : ℕ) → SimpleGraph (Fin k))
    (hT : ∀ k ∈ Set.Icc 2 n, (T k).IsTree)
    (hstar : ∃ a b : ℕ, ∀ k ∈ Set.Icc 2 n, k ≠ a → k ≠ b → ∃ c : Fin k, T k = starGraph c) :
    IsPacking n (Set.Icc 2 n) T := by
  sorry

end Erdos743

namespace SimpleGraph

noncomputable def multicolourGraphRamsey {α : Type*} [Fintype α] (k : ℕ) (G : SimpleGraph α) : ℕ :=
  sInf {n : ℕ | ∀ C : TopEdgeLabeling (Fin n) (Fin k), ∃ i, G.IsContained (C.labelGraph i)}

end SimpleGraph

namespace Erdos554

open Filter SimpleGraph

theorem erdos_554.variants.lower_bound :
    ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, 1 ≤ k →
      n * 2 ^ k + 1 ≤ multicolourGraphRamsey k (cycleGraph (2 * n + 1)) := by
  sorry

theorem erdos_554.variants.upper_bound :
    ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, 1 ≤ k →
      multicolourGraphRamsey k (cycleGraph (2 * n + 1)) ≤ 2 * n * (k + 2).factorial := by
  sorry

theorem erdos_554.variants.acjmr :
    ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, 1 ≤ k →
      (multicolourGraphRamsey k (cycleGraph (2 * n + 1)) : ℝ) ≤
        (4 * n - 2 : ℝ) ^ k * (k : ℝ) ^ ((k : ℝ) / n) + 1 := by
  sorry

theorem erdos_554.variants.day_johnson :
    ∀ n : ℕ, 1 ≤ n → ∃ c > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
      (2 * n : ℝ) * (2 + c) ^ (k - 1) <
        (multicolourGraphRamsey k (cycleGraph (2 * n + 1)) : ℝ) := by
  sorry

end Erdos554

namespace Erdos441

open Filter Asymptotics

noncomputable def g (N : ℕ) : ℕ :=
  sSup {k | ∃ A : Finset ℕ,
    A ⊆ Finset.Icc 1 N ∧ (∀ a ∈ A, ∀ b ∈ A, Nat.lcm a b ≤ N) ∧ A.card = k}

theorem erdos_441.variants.lower_bound :
    ∃ C : ℝ, ∀ N : ℕ, √(9 / 8 * N) - C ≤ g N := by
  sorry

theorem erdos_441.variants.erdos_upper_bound :
    ∃ C : ℝ, ∀ N : ℕ, (g N : ℝ) ≤ √(4 * N) + C := by
  sorry

theorem erdos_441.variants.chen :
    (fun N : ℕ ↦ (g N : ℝ)) ~[atTop] fun N ↦ √(9 / 8 * N) := by
  sorry

theorem erdos_441.variants.chen_dai_upper_bound :
    (fun N : ℕ ↦ (g N : ℝ) - √(9 / 8 * N)) =O[atTop]
      fun N ↦ √(N / Real.log N) * Real.log (Real.log N) := by
  sorry

end Erdos441
end Sub_Palomar_UnitDistanceQuadraticFormsTreePackingRamseyAndLcm_Challenge

/-! ### Inlined from `Palomar.ErdosSelfridgeConsecutivePowers.Challenge` -/
section Sub_Palomar_ErdosSelfridgeConsecutivePowers_Challenge

/-!
# Challenge: Erdős–Selfridge Theorem on Consecutive Integer Powers (Erdős #930)

Statement-only module reproducing verbatim both `category research solved` theorems from
`google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/930.lean`) at commit
`3c015386985e74819d9e30929dda3ed181f2d08e`:
- `Erdos930.erdos_930.variants.consecutive_strong` (Erdős–Selfridge 1975, Theorem 2)
- `Erdos930.erdos_930.variants.consecutive_integers` (Erdős–Selfridge 1975, Theorem 1)

All definitions use only standard Mathlib primitives.
-/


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
end Sub_Palomar_ErdosSelfridgeConsecutivePowers_Challenge
