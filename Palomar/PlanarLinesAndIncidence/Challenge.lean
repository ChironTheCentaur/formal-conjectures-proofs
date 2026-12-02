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
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.TwoDim
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Orientation

/-!
# Challenge: Planar Lines, Ordinary Lines, and Incidence Geometry (Erdős #210, #211, #588, #669, #798)

Statement-only module reproducing verbatim nine `category research solved` theorems from
`google-deepmind/formal-conjectures` at commit `c6192bc255fb052e82491bcd884b5a4018d0002a`.
All definitions use only standard Mathlib primitives.
-/

@[expose] public section

scoped[EuclideanGeometry] notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open scoped EuclideanGeometry

namespace EuclideanGeometry

section OrdinaryLines
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Ordinary lines (containing exactly 2 points of `s`) determined by pairs in `s`. -/
noncomputable def ordinaryLines (s : Finset V) : Finset (AffineSubspace ℝ V) := by
  classical
  exact (((s ×ˢ s).filter fun p => p.1 ≠ p.2).image
    fun p => line[ℝ, p.1, p.2]).filter fun L => (s.filter fun p => p ∈ L).card = 2
end OrdinaryLines

/-- An affine subspace of `ℝ²` is a line if its direction has dimension `1`. -/
def IsLine (L : AffineSubspace ℝ ℝ²) : Prop :=
  Module.finrank ℝ L.direction = 1

/-- Lines determined by pairs in `S` containing exactly `k` points of `S`. -/
noncomputable def linesWithPointsFor (k : ℕ) (S : Set ℝ²) : Set (AffineSubspace ℝ ℝ²) :=
  let determined_lines := { affineSpan ℝ {p, q} | (p ∈ S) (q ∈ S) (_ : p ≠ q) }
  { L ∈ determined_lines | (↑L ∩ S).ncard = k }

/-- No `n` points of `S` are collinear. -/
def NonCollinearFor {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (n : ℕ) (S : Set P) : Prop :=
  ∀ (A : Set P), A ⊆ S → A.Finite → A.ncard = n → ¬ Collinear ℝ A

end EuclideanGeometry

namespace Erdos210

open EuclideanGeometry Filter

/-- Minimal number of ordinary lines determined by `n` non-collinear points in `ℝ²`. -/
noncomputable def f (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ s : Finset ℝ²,
    s.card = n ∧ ¬ Collinear ℝ (s : Set ℝ²) ∧ (ordinaryLines s).card = m}

/-- Böröczky's upper bound `f(n) ≤ n / 2` for sufficiently large even `n`. -/
theorem erdos_210.variants.even_upper_bound :
    ∀ᶠ n : ℕ in atTop, Even n → 2 * f n ≤ n := by
  sorry

end Erdos210

namespace Erdos211

open EuclideanGeometry Filter

open scoped Classical in
/-- All lines determined by pairs of distinct points in `s`. -/
noncomputable def determinedLines (s : Finset ℝ²) : Finset (AffineSubspace ℝ ℝ²) :=
  s.offDiag.image fun p => line[ℝ, p.1, p.2]

open scoped Classical in
/-- Sylvester–Burr–Grünbaum–Sloane sharpness: arbitrarily large planar sets with no 4 collinear
and `(1/6 + o(1)) n^2` 3-point lines. -/
theorem erdos_211.variants.sharpness :
  ∃ s : ℕ → Finset ℝ²,
    Tendsto (fun i => (s i).card) atTop atTop ∧
    (∀ (i : ℕ) (L : AffineSubspace ℝ ℝ²), IsLine L →
      ((s i).filter fun p => p ∈ L).card ≤ 3) ∧
    Tendsto (fun i =>
      (((determinedLines (s i)).filter fun L => ((s i).filter fun p => p ∈ L).card = 3).card : ℝ) /
        ((s i).card : ℝ) ^ 2) atTop (nhds (1 / 6 : ℝ)) := by
  sorry

end Erdos211

namespace Erdos588

open EuclideanGeometry Filter Asymptotics

/-- Maximal number of `k`-point lines determined by `n` points with no `k + 1` collinear. -/
noncomputable def numLinesWithPointsMax (k n : ℕ) : ℕ :=
  sSup {((linesWithPointsFor k S).ncard) | (S : Set ℝ²)
    (_ : S.ncard = n) (_ : S.Finite) (_ : NonCollinearFor (k + 1) S)}

/-- Sylvester / BGS asymptotic `numLinesWithPointsMax 3 n = n^2 / 6 + O(n)`. -/
theorem erdos_588.variants.sylvester :
    (fun n : ℕ ↦ (numLinesWithPointsMax 3 n : ℝ) - (n : ℝ) ^ 2 / 6) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)) := by
  sorry

/-- Lower bound `(1/6 - ε) n^2 ≤ numLinesWithPointsMax 3 n` eventually. -/
theorem erdos_588.variants.three_lower :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      (1 / 6 - ε) * (n : ℝ) ^ 2 ≤ (numLinesWithPointsMax 3 n : ℝ) := by
  sorry

/-- `numLinesWithPointsMax 3 n` is not `o(n^2)`. -/
theorem erdos_588.variants.three_not_isLittleO :
    ¬ (fun n : ℕ ↦ (numLinesWithPointsMax 3 n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  sorry

end Erdos588

namespace Erdos669

open Filter
open scoped Topology EuclideanGeometry

/-- Lines determined by pairs in `S` containing at least `k` points of `S`. -/
noncomputable def linesWithAtLeastPointsFor (k : ℕ) (S : Set ℝ²) : Set (AffineSubspace ℝ ℝ²) :=
  let determined_lines := { affineSpan ℝ {p, q} | (p ∈ S) (q ∈ S) (_ : p ≠ q) }
  { L ∈ determined_lines | k ≤ (↑L ∩ S).ncard }

noncomputable def lineCountsAtLeast (k n : ℕ) : Set ℕ :=
  {m | ∃ S : Finset ℝ², S.card = n ∧ (linesWithAtLeastPointsFor k (S : Set ℝ²)).ncard = m}

noncomputable def lineCountsExactly (k n : ℕ) : Set ℕ :=
  {m | ∃ S : Finset ℝ², S.card = n ∧
    (EuclideanGeometry.linesWithPointsFor k (S : Set ℝ²)).ncard = m}

noncomputable def maxLinesAtLeast (k n : ℕ) : ℕ :=
  sSup (lineCountsAtLeast k n)

noncomputable def maxLinesExactly (k n : ℕ) : ℕ :=
  sSup (lineCountsExactly k n)

/-- Pair-counting upper bound `maxLinesAtLeast k n ≤ C(n, 2) / C(k, 2)`. -/
theorem erdos_669.variants.upper_bound (k n : ℕ) (hk : 2 ≤ k) :
    (maxLinesAtLeast k n : ℝ) ≤ (n.choose 2 : ℝ) / (k.choose 2 : ℝ) := by
  sorry

/-- Exact value for `k = 2`. -/
theorem erdos_669.variants.k_two (n : ℕ) :
    maxLinesExactly 2 n = n.choose 2 ∧ maxLinesAtLeast 2 n = n.choose 2 := by
  sorry

/-- Limit upper bound `L ≤ 1 / (k (k - 1))`. -/
theorem erdos_669.variants.limit_le (k : ℕ) (hk : 2 ≤ k) (L : ℝ)
    (hL : Tendsto (fun n : ℕ => (maxLinesAtLeast k n : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 L)) :
    L ≤ 1 / ((k : ℝ) * ((k : ℝ) - 1)) := by
  sorry

end Erdos669

namespace Erdos798

open Filter Asymptotics

/-- Grid points `{1, ..., n}^2` in `ℝ × ℝ`. -/
def gridPoints (n : ℕ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | ∃ i j : ℕ, 1 ≤ i ∧ i ≤ n ∧ 1 ≤ j ∧ j ≤ n ∧ p = ((i : ℝ), (j : ℝ))}

/-- `S ⊆ {1, ..., n}^2` is a line cover of `{1, ..., n}^2`. -/
def IsLineCover (n : ℕ) (S : Set (ℝ × ℝ)) : Prop :=
  S ⊆ gridPoints n ∧
    ∀ x ∈ gridPoints n, ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ Collinear ℝ ({p, q, x} : Set (ℝ × ℝ))

/-- Minimum size of a line cover of `{1, ..., n}^2`. -/
noncomputable def t (n : ℕ) : ℕ :=
  sInf {k | ∃ S : Set (ℝ × ℝ), IsLineCover n S ∧ S.ncard = k}

/-- Erdős–Purdy lower bound `t(n) ≫ n^(2/3)`. -/
theorem erdos_798.variants.lower_bound :
    (fun n : ℕ => (n : ℝ) ^ (2 / 3 : ℝ)) =O[atTop] (fun n : ℕ => (t n : ℝ)) := by
  sorry

end Erdos798

end
