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
# Challenge: Ohba's Conjecture, Shitov's Černý Bound, Alspach (n ≤ 11), Lonely Runner Prop 1.1, and Ringel–Kotzig Reductions

Consolidated statement-only umbrella module combining 10 unconditional theorems from
`google-deepmind/formal-conjectures` @ `5df6107b116f`.
-/

@[expose] public section

/-! ### Inlined from `Palomar.OhbaCernyAlspachUnconditional.OhbaChallenge` -/
section Sub_Palomar_OhbaCernyAlspachUnconditional_OhbaChallenge

namespace OhbaConjecture

open SimpleGraph

variable {V : Type*}

/-- `G` is **`k`-choosable** if for every assignment `L` of a list of `k` colours to each
vertex there is a proper colouring `c` with `c v ∈ L v` for all `v`. -/
def Choosable (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ L : V → Finset ℕ, (∀ v, (L v).card = k) →
    ∃ c : V → ℕ, (∀ v, c v ∈ L v) ∧ ∀ u v, G.Adj u v → c u ≠ c v

/-- The **choice number** (list chromatic number) `ch(G)`: the least `k` for which `G` is
`k`-choosable. -/
noncomputable def choiceNumber (G : SimpleGraph V) : ℕ :=
  sInf {k | Choosable G k}

/-- **Ohba's conjecture (2002), proved by Noel, Reed and Wu (2015).** -/
theorem ohba_conjecture :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (Fintype.card V : ℕ∞) ≤ 2 * G.chromaticNumber + 1 →
      Choosable G G.chromaticNumber.toNat := by
  sorry

end OhbaConjecture
end Sub_Palomar_OhbaCernyAlspachUnconditional_OhbaChallenge

/-! ### Inlined from `Palomar.OhbaCernyAlspachUnconditional.CernyChallenge` -/
section Sub_Palomar_OhbaCernyAlspachUnconditional_CernyChallenge

namespace DFA

variable {α : Type*} {σ : Type*}

/-- A word `w` is a **synchronizing word** (or reset word) for a DFA `M` if reading `w` from
any state leads to the same single state. -/
def IsSynchronizingWord (M : DFA α σ) (w : List α) : Prop :=
  ∃ p : σ, ∀ q : σ, M.evalFrom q w = p

/-- A DFA `M` is **synchronizing** if it has at least one synchronizing word. -/
def IsSynchronizing (M : DFA α σ) : Prop :=
  ∃ w : List α, M.IsSynchronizingWord w

end DFA

namespace CernyConjecture

open Filter

set_option linter.unusedVariables false in
/-- **Shitov's bound (2019)**: Every synchronizing DFA with `n` states admits a synchronizing
word of length at most `(7/48 + 2*15625/1597536) n^3 + o(n^3)`. -/
theorem shitov_upper_bound :
    ∃ f : ℝ → ℝ, f =o[atTop] (fun n : ℝ => n ^ 3) ∧
    ∀ {α : Type*} {σ : Type*} [Fintype σ] (M : DFA α σ) (hM : M.IsSynchronizing) ,
    ∃ w : List α, M.IsSynchronizingWord w ∧
    (w.length : ℝ) ≤ (7 / 48 + 2 * 15625 / 1597536) * (Fintype.card σ : ℝ) ^ 3
      + f (Fintype.card σ : ℝ) := by
  sorry

end CernyConjecture
end Sub_Palomar_OhbaCernyAlspachUnconditional_CernyChallenge

/-! ### Inlined from `Palomar.OhbaCernyAlspachUnconditional.AlspachChallenge` -/
section Sub_Palomar_OhbaCernyAlspachUnconditional_AlspachChallenge

namespace SimpleGraph

variable {V : Type*}

/-- A cycle of `G`, carrying its basepoint. -/
structure Cycle (G : SimpleGraph V) where
  /-- The vertex the cycle starts and ends at. -/
  base : V
  /-- The closed walk tracing the cycle. -/
  walk : G.Walk base base
  /-- That walk is a cycle. -/
  isCycle : walk.IsCycle

/-- The edges a cycle traverses. -/
def Cycle.edges {G : SimpleGraph V} (c : Cycle G) : List (Sym2 V) := c.walk.edges

/-- The length of a cycle, its number of edges. -/
def Cycle.length {G : SimpleGraph V} (c : Cycle G) : ℕ := c.walk.length

end SimpleGraph

open SimpleGraph Finset

namespace AlspachConjecture

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
/-- A multiset of cycles `C` is a **cycle decomposition** of `G` if every edge of `G` lies on
exactly one cycle of `C`. -/
def IsCycleDecomposition (G : SimpleGraph V) [DecidableRel G.Adj] (C : Multiset (Cycle G)) :
    Prop :=
  ∀ e ∈ G.edgeFinset, (C.filter fun c => e ∈ c.edges).card = 1

/-- The multiset of cycle lengths of a family of cycles. -/
def lengths {G : SimpleGraph V} (C : Multiset (Cycle G)) : Multiset ℕ :=
  C.map SimpleGraph.Cycle.length

/-- **The case `n = 1`** (upstream statement verbatim). -/
theorem alspach_conjecture.variants.one (m : Multiset ℕ) (hm : ∀ x ∈ m, 3 ≤ x ∧ x ≤ 1)
    (hsum : m.sum = Nat.choose 1 2) :
    ∃ C : Multiset (Cycle (completeGraph (Fin 1))),
      IsCycleDecomposition (completeGraph (Fin 1)) C ∧ lengths C = m := by
  sorry

/-- **The case `n = 3`** (upstream statement verbatim). -/
theorem alspach_conjecture.variants.three (m : Multiset ℕ) (hm : ∀ x ∈ m, 3 ≤ x ∧ x ≤ 3)
    (hsum : m.sum = Nat.choose 3 2) :
    ∃ C : Multiset (Cycle (completeGraph (Fin 3))),
      IsCycleDecomposition (completeGraph (Fin 3)) C ∧ lengths C = m := by
  sorry

/-- `alspach_conjecture` for every odd `n ≤ 11` (all 3,573 admissible lists kernel-checked). -/
theorem alspach_conjecture_of_le_eleven :
    ∀ (n : ℕ), Odd n → n ≤ 11 → ∀ m : Multiset ℕ, (∀ x ∈ m, 3 ≤ x ∧ x ≤ n) →
      m.sum = n.choose 2 →
      ∃ C : Multiset (Cycle (completeGraph (Fin n))),
        IsCycleDecomposition (completeGraph (Fin n)) C ∧ lengths C = m := by
  sorry

/-- `alspach_conjecture.variants.long_cycles` for every odd `n ≤ 11`. -/
theorem alspach_conjecture.variants.long_cycles_of_le_eleven (n : ℕ) (hn : Odd n)
    (hn11 : n ≤ 11) (m : Multiset ℕ) (hm : ∀ x ∈ m, (n + 5) / 2 ≤ x ∧ x ≤ n)
    (hsum : m.sum = n.choose 2) :
    ∃ C : Multiset (Cycle (completeGraph (Fin n))),
      IsCycleDecomposition (completeGraph (Fin n)) C ∧ lengths C = m := by
  sorry

end AlspachConjecture
end Sub_Palomar_OhbaCernyAlspachUnconditional_AlspachChallenge

/-! ### Inlined from `Palomar.OhbaCernyAlspachUnconditional.LonelyRunnerProp11Challenge` -/
section Sub_Palomar_OhbaCernyAlspachUnconditional_LonelyRunnerProp11Challenge

namespace LonelyRunnerConjecture

/-- For an `n`-tuple of integer velocities `v`, `deltaTuple v` is the maximal value of
`min_i ‖t v_i‖_{ℝ/ℤ}` over time `t ∈ ℝ/ℤ`. -/
noncomputable def deltaTuple {n : ℕ} (v : Fin n → ℤ) : ℝ :=
  sSup { δ : ℝ | ∃ t : AddCircle (1 : ℝ), ∀ i : Fin n, δ ≤ dist (v i • t : AddCircle (1 : ℝ)) 0 }

/-- The `n`th gap of loneliness `δ_n`: the infimum of `deltaTuple` over all `n`-tuples of
distinct nonzero integer velocities. -/
noncomputable def deltaGap (n : ℕ) : ℝ :=
  sInf { d : ℝ | ∃ v : Fin n ↪ ℤ, (∀ i : Fin n, v i ≠ 0) ∧ d = deltaTuple v }

namespace Tao2017

/-- **Tao (2017), Proposition 1.1**: unconditionally, `1 / (2n) ≤ δ_n` for all `n > 0`. -/
theorem deltaGap_ge_half {n : ℕ} (hn : 0 < n) : 1 / (2 * (n : ℝ)) ≤ deltaGap n := by
  sorry

end Tao2017

end LonelyRunnerConjecture
end Sub_Palomar_OhbaCernyAlspachUnconditional_LonelyRunnerProp11Challenge

/-! ### Inlined from `Palomar.OhbaCernyAlspachUnconditional.RingelUncondChallenge` -/
section Sub_Palomar_OhbaCernyAlspachUnconditional_RingelUncondChallenge

namespace Arxiv2001_02665

open SimpleGraph

/-- A rainbow labelling of `T` in `ℤ/(2n+1)`. -/
def IsRainbowLabelling {V : Type} (T : SimpleGraph V) (n : ℕ) (g : V ↪ Fin (2 * n + 1)) :
    Prop :=
  ∀ u v x y, T.Adj u v → T.Adj x y → g u - g v = g x - g y → u = x ∧ v = y

/-- A graceful labelling of a graph with `n` edges. -/
def IsGraceful {V : Type} (T : SimpleGraph V) (n : ℕ) (g : V → ℕ) : Prop :=
  Function.Injective g ∧ (∀ v, g v ≤ n) ∧
    ∀ u v x y, T.Adj u v → T.Adj x y →
      ((g u : ℤ) - g v = (g x : ℤ) - g y ∨ (g u : ℤ) - g v = (g y : ℤ) - g x) →
      s(u, v) = s(x, y)

/-- Kotzig's rotation: a rainbow labelling yields a cyclic decomposition of `K_{2n+1}`. -/
theorem kotzig_of_rainbow {V : Type} {T : SimpleGraph V} {n : ℕ} [Finite V]
    (g : V ↪ Fin (2 * n + 1)) (hg : IsRainbowLabelling T n g)
    (hn : T.edgeSet.ncard = n) :
    ∃ f : Fin (2 * n + 1) → (V ↪ Fin (2 * n + 1)),
      (∀ i v, f i v = f 0 v + i) ∧
      Pairwise (fun i j => Disjoint (T.map (f i)).edgeSet (T.map (f j)).edgeSet) ∧
      ⨆ i, T.map (f i) = (⊤ : SimpleGraph (Fin (2 * n + 1))) := by
  sorry

/-- Every graceful graph with `n` edges admits a cyclic decomposition of `K_{2n+1}`. -/
theorem kotzig_of_graceful {V : Type} [Finite V] {T : SimpleGraph V} {n : ℕ} {g : V → ℕ}
    (hg : IsGraceful T n g) (hn : T.edgeSet.ncard = n) :
    ∃ f : Fin (2 * n + 1) → (V ↪ Fin (2 * n + 1)),
      (∀ i v, f i v = f 0 v + i) ∧
      Pairwise (fun i j => Disjoint (T.map (f i)).edgeSet (T.map (f j)).edgeSet) ∧
      ⨆ i, T.map (f i) = (⊤ : SimpleGraph (Fin (2 * n + 1))) := by
  sorry

/-- Upstream `ringel_conjecture_large` follows from upstream `kotzig_conjecture_large`. -/
theorem ringel_large_of_kotzig_large
    (hK : ∀ᶠ (n : ℕ) in Filter.atTop, ∀ {V : Type} [Finite V] (T : SimpleGraph V),
      T.IsTree → T.edgeSet.ncard = n →
      ∃ f : Fin (2 * n + 1) → (V ↪ Fin (2 * n + 1)),
        (∀ i v, f i v = f 0 v + i) ∧
        Pairwise (fun i j => Disjoint (T.map (f i)).edgeSet (T.map (f j)).edgeSet) ∧
        ⨆ i, T.map (f i) = (⊤ : SimpleGraph (Fin (2 * n + 1)))) :
    ∀ᶠ (n : ℕ) in Filter.atTop, ∀ {V : Type} [Finite V] (T : SimpleGraph V),
      T.IsTree → T.edgeSet.ncard = n →
      ∃ f : Fin (2 * n + 1) → (V ↪ Fin (2 * n + 1)),
        Pairwise (fun i j => Disjoint (T.map (f i)).edgeSet (T.map (f j)).edgeSet) ∧
        ⨆ i, T.map (f i) = (⊤ : SimpleGraph (Fin (2 * n + 1))) := by
  sorry

end Arxiv2001_02665
end Sub_Palomar_OhbaCernyAlspachUnconditional_RingelUncondChallenge
