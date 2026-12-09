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

@[expose] public section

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
