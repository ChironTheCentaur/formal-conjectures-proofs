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

public import FormalConjecturesProofs.LonelyRunnerTao2017FC
public import FormalConjecturesProofs.ErdosUlamSdZFC
public import FormalConjecturesProofs.RingelLargeFC
public import FormalConjecturesProofs.MillsIrrationalFC

/-!
# Solution: Conditional Reductions for Lonely Runner (Tao 2017), Erdős–Ulam, Ringel–Kotzig, and Mills Irrationality

Re-exports sorry-free Lean 4.35.0 proofs of all 5 explicitly conditional reduction theorems.
-/

@[expose] public section

namespace Arxiv2001_02665

open SimpleGraph

def IsRainbowLabelling {V : Type} (T : SimpleGraph V) (n : ℕ) (g : V ↪ Fin (2 * n + 1)) :
    Prop :=
  ∀ u v x y, T.Adj u v → T.Adj x y → g u - g v = g x - g y → u = x ∧ v = y

def RainbowTreeLarge : Prop :=
  ∀ᶠ (n : ℕ) in Filter.atTop, ∀ {V : Type} [Finite V] (T : SimpleGraph V),
    T.IsTree → T.edgeSet.ncard = n → ∃ g : V ↪ Fin (2 * n + 1), IsRainbowLabelling T n g

theorem kotzig_conjecture_large_of_rainbowTreeLarge (hR : RainbowTreeLarge) :
    ∀ᶠ (n : ℕ) in Filter.atTop, ∀ {V : Type} [Finite V] (T : SimpleGraph V),
      T.IsTree → T.edgeSet.ncard = n →
      ∃ f : Fin (2 * n + 1) → (V ↪ Fin (2 * n + 1)),
        (∀ i v, f i v = f 0 v + i) ∧
        Pairwise (fun i j => Disjoint (T.map (f i)).edgeSet (T.map (f j)).edgeSet) ∧
        ⨆ i, T.map (f i) = (⊤ : SimpleGraph (Fin (2 * n + 1))) :=
  Arxiv.«2001.02665».kotzig_conjecture_large_of_rainbowTreeLarge hR

theorem ringel_conjecture_large_of_rainbowTreeLarge (hR : RainbowTreeLarge) :
    ∀ᶠ (n : ℕ) in Filter.atTop, ∀ {V : Type} [Finite V] (T : SimpleGraph V),
      T.IsTree → T.edgeSet.ncard = n →
      ∃ f : Fin (2 * n + 1) → (V ↪ Fin (2 * n + 1)),
        Pairwise (fun i j => Disjoint (T.map (f i)).edgeSet (T.map (f j)).edgeSet) ∧
        ⨆ i, T.map (f i) = (⊤ : SimpleGraph (Fin (2 * n + 1))) :=
  Arxiv.«2001.02665».ringel_conjecture_large_of_rainbowTreeLarge hR

end Arxiv2001_02665
