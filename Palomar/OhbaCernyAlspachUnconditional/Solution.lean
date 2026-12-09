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

public import FormalConjecturesProofs.OhbaConjectureFC
public import FormalConjecturesProofs.CernyShitovFC
public import FormalConjecturesProofs.AlspachCyclesFC
public import FormalConjecturesProofs.LonelyRunnerTao2017FC
public import FormalConjecturesProofs.RingelLargeFC

/-!
# Solution: Ohba's Conjecture, Shitov's Černý Bound, Alspach (n ≤ 11), Lonely Runner Prop 1.1, and Ringel–Kotzig Reductions

Re-exports complete, unconditional, sorry-free Lean 4.35.0 proofs of all 10 compared theorems.
The three `Arxiv.«2001.02665»` theorems are re-exported under the ASCII namespace
`Arxiv2001_02665` for Palomar comparator identifier compatibility.
-/

@[expose] public section

namespace Arxiv2001_02665

open SimpleGraph

def IsRainbowLabelling {V : Type} (T : SimpleGraph V) (n : ℕ) (g : V ↪ Fin (2 * n + 1)) :
    Prop :=
  ∀ u v x y, T.Adj u v → T.Adj x y → g u - g v = g x - g y → u = x ∧ v = y

def IsGraceful {V : Type} (T : SimpleGraph V) (n : ℕ) (g : V → ℕ) : Prop :=
  Function.Injective g ∧ (∀ v, g v ≤ n) ∧
    ∀ u v x y, T.Adj u v → T.Adj x y →
      ((g u : ℤ) - g v = (g x : ℤ) - g y ∨ (g u : ℤ) - g v = (g y : ℤ) - g x) →
      s(u, v) = s(x, y)

theorem kotzig_of_rainbow {V : Type} {T : SimpleGraph V} {n : ℕ} [Finite V]
    (g : V ↪ Fin (2 * n + 1)) (hg : IsRainbowLabelling T n g)
    (hn : T.edgeSet.ncard = n) :
    ∃ f : Fin (2 * n + 1) → (V ↪ Fin (2 * n + 1)),
      (∀ i v, f i v = f 0 v + i) ∧
      Pairwise (fun i j => Disjoint (T.map (f i)).edgeSet (T.map (f j)).edgeSet) ∧
      ⨆ i, T.map (f i) = (⊤ : SimpleGraph (Fin (2 * n + 1))) :=
  Arxiv.«2001.02665».kotzig_of_rainbow g hg hn

theorem kotzig_of_graceful {V : Type} [Finite V] {T : SimpleGraph V} {n : ℕ} {g : V → ℕ}
    (hg : IsGraceful T n g) (hn : T.edgeSet.ncard = n) :
    ∃ f : Fin (2 * n + 1) → (V ↪ Fin (2 * n + 1)),
      (∀ i v, f i v = f 0 v + i) ∧
      Pairwise (fun i j => Disjoint (T.map (f i)).edgeSet (T.map (f j)).edgeSet) ∧
      ⨆ i, T.map (f i) = (⊤ : SimpleGraph (Fin (2 * n + 1))) :=
  Arxiv.«2001.02665».kotzig_of_graceful hg hn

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
        ⨆ i, T.map (f i) = (⊤ : SimpleGraph (Fin (2 * n + 1))) :=
  Arxiv.«2001.02665».ringel_large_of_kotzig_large hK

end Arxiv2001_02665
