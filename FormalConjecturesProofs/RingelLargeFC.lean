/-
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

/-!
# Ringel's and Kotzig's conjectures for large `n`: the rotation layer (PARTIAL)

Statements of `ringel_conjecture_large` and `kotzig_conjecture_large` from
`google-deepmind/formal-conjectures` (`FormalConjectures/Arxiv/2001.02665/RingelConjecture.lean`
@ `5df6107b116f`), copied verbatim as the conclusions of the theorems below.

What is proved here, with no hypotheses:

* `kotzig_of_rainbow`: for EVERY `n` and every graph `T` with `n` edges, a *rainbow labelling*
  `g : V ↪ Fin (2n+1)` (the `2n` oriented edge differences `g u - g v` are pairwise distinct)
  yields the cyclic decomposition of `K_{2n+1}` by the shifts `g + i` (Kotzig's rotation).
  Rainbow labellings are exactly rainbow copies of `T` in the near-distance colouring of
  `K_{2n+1}` used by Montgomery–Pokrovskiy–Sudakov.
* `rainbow_of_graceful`: a graceful labelling of a graph with `n` edges is a rainbow labelling,
  so every graceful tree satisfies Kotzig's (hence Ringel's) conjecture, for every `n`.
* `ringel_large_of_kotzig_large`: the verbatim Ringel statement from the verbatim Kotzig one.

What is NOT proved: `RainbowTreeLarge`, the main theorem of Montgomery–Pokrovskiy–Sudakov
(arXiv 2001.02665): for all large `n`, every tree with `n` edges has a rainbow labelling.
`kotzig_conjecture_large_of_rainbowTreeLarge` and `ringel_conjecture_large_of_rainbowTreeLarge`
derive the two upstream statements from it.

*Reference:* R. Montgomery, A. Pokrovskiy, B. Sudakov, *A proof of Ringel's Conjecture*,
Geom. Funct. Anal. 31 (2021), arXiv:2001.02665. Own Lean, Mathlib only.
-/

set_option autoImplicit false

namespace Arxiv.«2001.02665»

open SimpleGraph

/-- A rainbow labelling of `T` in `ℤ/(2n+1)`: an embedding whose oriented edge differences are
pairwise distinct. Equivalently a rainbow copy of `T` in the near-distance colouring
`{a, b} ↦ ±(a - b)` of `K_{2n+1}`. -/
def IsRainbowLabelling {V : Type} (T : SimpleGraph V) (n : ℕ) (g : V ↪ Fin (2 * n + 1)) :
    Prop :=
  ∀ u v x y, T.Adj u v → T.Adj x y → g u - g v = g x - g y → u = x ∧ v = y

/-- The main theorem of Montgomery–Pokrovskiy–Sudakov (named, not proved here): for all large
`n`, every tree with `n` edges has a rainbow labelling in `ℤ/(2n+1)`. -/
def RainbowTreeLarge : Prop :=
  ∀ᶠ (n : ℕ) in Filter.atTop, ∀ {V : Type} [Finite V] (T : SimpleGraph V),
    T.IsTree → T.edgeSet.ncard = n → ∃ g : V ↪ Fin (2 * n + 1), IsRainbowLabelling T n g

section rotation

variable {V : Type} {T : SimpleGraph V} {n : ℕ}

/-- The `i`-th rotation of `g`. -/
def rot (g : V ↪ Fin (2 * n + 1)) (i : Fin (2 * n + 1)) : V ↪ Fin (2 * n + 1) :=
  ⟨fun v => g v + i, fun _ _ h => g.injective (add_right_cancel h)⟩

@[simp] lemma rot_apply (g : V ↪ Fin (2 * n + 1)) (i : Fin (2 * n + 1)) (v : V) :
    rot g i v = g v + i := rfl

lemma rot_disjoint (g : V ↪ Fin (2 * n + 1)) (hg : IsRainbowLabelling T n g)
    {i j : Fin (2 * n + 1)} (hij : i ≠ j) :
    Disjoint (T.map (rot g i)).edgeSet (T.map (rot g j)).edgeSet := by
  rw [Set.disjoint_left]
  intro e he he'
  induction e using Sym2.ind with
  | _ a b =>
  rw [mem_edgeSet, map_adj] at he he'
  obtain ⟨u, v, huv, rfl, rfl⟩ := he
  obtain ⟨x, y, hxy, h1, h2⟩ := he'
  simp only [rot_apply] at h1 h2
  apply hij
  -- `g x + j = g u + i` and `g y + j = g v + i`
  have hd : g u - g v = g x - g y := by
    have : g u = g x + j - i := by rw [h1]; abel
    have h' : g v = g y + j - i := by rw [h2]; abel
    rw [this, h']; abel
  obtain ⟨rfl, -⟩ := hg u v x y huv hxy hd
  exact (add_left_cancel h1).symm

lemma card_darts (hn : T.edgeSet.ncard = n) [Fintype V] [DecidableRel T.Adj] :
    Fintype.card T.Dart = 2 * n := by
  rw [dart_card_eq_twice_card_edges, ← hn, Set.ncard_eq_toFinset_card', Set.toFinset_card,
    ← edgeFinset_card]

lemma rot_cover [Finite V] (g : V ↪ Fin (2 * n + 1)) (hg : IsRainbowLabelling T n g)
    (hn : T.edgeSet.ncard = n) :
    ⨆ i, T.map (rot g i) = (⊤ : SimpleGraph (Fin (2 * n + 1))) := by
  classical
  have := Fintype.ofFinite V
  refine eq_top_iff.2 fun a b hab => ?_
  have hab' : a ≠ b := hab
  -- the difference map on darts
  let D : T.Dart → Fin (2 * n + 1) := fun d => g d.fst - g d.snd
  have hDinj : Function.Injective D := by
    intro d e h
    obtain ⟨h1, h2⟩ := hg _ _ _ _ d.adj e.adj h
    exact Dart.ext _ _ (Prod.ext h1 h2)
  have hDne : ∀ d, D d ≠ 0 := fun d h =>
    d.adj.ne (g.injective (sub_eq_zero.1 h))
  -- `D` is onto the nonzero residues, by counting
  have hsurj : ∀ c : Fin (2 * n + 1), c ≠ 0 → ∃ d, D d = c := by
    have hsub : Finset.univ.image D ⊆ Finset.univ.erase 0 := by
      intro c hc
      obtain ⟨d, -, rfl⟩ := Finset.mem_image.1 hc
      exact Finset.mem_erase.2 ⟨hDne d, Finset.mem_univ _⟩
    have hcard : (Finset.univ.image D).card = (Finset.univ.erase (0 : Fin (2 * n + 1))).card := by
      rw [Finset.card_image_of_injective _ hDinj, Finset.card_univ, card_darts hn,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    have heq := Finset.eq_of_subset_of_card_le hsub hcard.ge
    intro c hc
    have : c ∈ Finset.univ.image D := heq ▸ Finset.mem_erase.2 ⟨hc, Finset.mem_univ _⟩
    obtain ⟨d, -, hd⟩ := Finset.mem_image.1 this
    exact ⟨d, hd⟩
  obtain ⟨d, hd⟩ := hsurj (a - b) (sub_ne_zero.2 hab')
  rw [iSup_adj]
  refine ⟨a - g d.fst, ?_⟩
  rw [map_adj]
  refine ⟨d.fst, d.snd, d.adj, ?_, ?_⟩
  · simp
  · simp only [rot_apply]
    have : g d.fst - g d.snd = a - b := hd
    calc g d.snd + (a - g d.fst) = a - (g d.fst - g d.snd) := by abel
      _ = b := by rw [this]; abel

/-- Kotzig's rotation: a rainbow labelling gives the cyclic decomposition, for every `n`. -/
theorem kotzig_of_rainbow [Finite V] (g : V ↪ Fin (2 * n + 1)) (hg : IsRainbowLabelling T n g)
    (hn : T.edgeSet.ncard = n) :
    ∃ f : Fin (2 * n + 1) → (V ↪ Fin (2 * n + 1)),
      (∀ i v, f i v = f 0 v + i) ∧
      Pairwise (fun i j => Disjoint (T.map (f i)).edgeSet (T.map (f j)).edgeSet) ∧
      ⨆ i, T.map (f i) = (⊤ : SimpleGraph (Fin (2 * n + 1))) :=
  ⟨rot g, fun i v => by simp, fun _ _ hij => rot_disjoint g hg hij, rot_cover g hg hn⟩

end rotation

section graceful

/-- A graceful labelling of a graph with `n` edges: an injection into `{0, …, n}` whose edge
differences `|g u - g v|` are pairwise distinct on distinct edges. -/
def IsGraceful {V : Type} (T : SimpleGraph V) (n : ℕ) (g : V → ℕ) : Prop :=
  Function.Injective g ∧ (∀ v, g v ≤ n) ∧
    ∀ u v x y, T.Adj u v → T.Adj x y →
      ((g u : ℤ) - g v = (g x : ℤ) - g y ∨ (g u : ℤ) - g v = (g y : ℤ) - g x) →
      s(u, v) = s(x, y)

/-- The labelling `g` read in `Fin (2n+1)`. -/
def gracefulEmb {V : Type} {T : SimpleGraph V} {n : ℕ} {g : V → ℕ} (hg : IsGraceful T n g) :
    V ↪ Fin (2 * n + 1) :=
  ⟨fun v => ⟨g v, by have := hg.2.1 v; omega⟩, fun a b h => hg.1 (by simpa using h)⟩

/-- Value of a difference of two labels in `[0, n]`, read in `Fin (2n+1)`. -/
lemma val_sub_small {n a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) :
    ((⟨a, by omega⟩ - ⟨b, by omega⟩ : Fin (2 * n + 1)) : ℕ)
      = if b ≤ a then a - b else 2 * n + 1 + a - b := by
  rw [Fin.sub_def]
  simp only
  split_ifs with h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

/-- Every graceful labelling is a rainbow labelling: differences in `[-n, n]` agree mod `2n+1`
only if they agree in `ℤ`. -/
theorem rainbow_of_graceful {V : Type} {T : SimpleGraph V} {n : ℕ} {g : V → ℕ}
    (hg : IsGraceful T n g) : IsRainbowLabelling T n (gracefulEmb hg) := by
  intro u v x y huv hxy h
  have hle := hg.2.1
  -- read the equation in `Fin (2n+1)` on values: differences in `[-n, n]` do not wrap twice
  have hz : (g u : ℤ) - g v = (g x : ℤ) - g y := by
    have e : ∀ w, gracefulEmb hg w = ⟨g w, by have := hle w; omega⟩ := fun _ => rfl
    have h' := congrArg Fin.val h
    rw [e u, e v, e x, e y] at h'
    rw [val_sub_small (hle u) (hle v), val_sub_small (hle x) (hle y)] at h'
    have := hle u; have := hle v; have := hle x; have := hle y
    split_ifs at h' <;> omega
  have hs := hg.2.2 u v x y huv hxy (Or.inl hz)
  rcases Sym2.eq_iff.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨h1, h2⟩
  · -- `u = y`, `v = x`: then `g u - g v = g v - g u`, so `g u = g v`, contradicting `u ≠ v`
    subst h1; subst h2
    exfalso
    have : (g u : ℤ) = g v := by linarith
    exact huv.ne (hg.1 (by exact_mod_cast this))

/-- Every graceful graph with `n` edges satisfies Kotzig's conclusion, for every `n`. -/
theorem kotzig_of_graceful {V : Type} [Finite V] {T : SimpleGraph V} {n : ℕ} {g : V → ℕ}
    (hg : IsGraceful T n g) (hn : T.edgeSet.ncard = n) :
    ∃ f : Fin (2 * n + 1) → (V ↪ Fin (2 * n + 1)),
      (∀ i v, f i v = f 0 v + i) ∧
      Pairwise (fun i j => Disjoint (T.map (f i)).edgeSet (T.map (f j)).edgeSet) ∧
      ⨆ i, T.map (f i) = (⊤ : SimpleGraph (Fin (2 * n + 1))) :=
  kotzig_of_rainbow (gracefulEmb hg) (rainbow_of_graceful hg) hn

end graceful

/-- Upstream `ringel_conjecture_large`, verbatim, from upstream `kotzig_conjecture_large`. -/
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
  filter_upwards [hK] with n hn V _ T hT hc
  obtain ⟨f, -, h⟩ := hn T hT hc
  exact ⟨f, h⟩

/-- Upstream `kotzig_conjecture_large` (conclusion verbatim) from the MPS rainbow theorem. -/
theorem kotzig_conjecture_large_of_rainbowTreeLarge (hR : RainbowTreeLarge) :
    ∀ᶠ (n : ℕ) in Filter.atTop, ∀ {V : Type} [Finite V] (T : SimpleGraph V),
      T.IsTree → T.edgeSet.ncard = n →
      ∃ f : Fin (2 * n + 1) → (V ↪ Fin (2 * n + 1)),
        (∀ i v, f i v = f 0 v + i) ∧
        Pairwise (fun i j => Disjoint (T.map (f i)).edgeSet (T.map (f j)).edgeSet) ∧
        ⨆ i, T.map (f i) = (⊤ : SimpleGraph (Fin (2 * n + 1))) := by
  filter_upwards [hR] with n hn V _ T hT hc
  obtain ⟨g, hg⟩ := hn T hT hc
  exact kotzig_of_rainbow g hg hc

/-- Upstream `ringel_conjecture_large` (conclusion verbatim) from the MPS rainbow theorem. -/
theorem ringel_conjecture_large_of_rainbowTreeLarge (hR : RainbowTreeLarge) :
    ∀ᶠ (n : ℕ) in Filter.atTop, ∀ {V : Type} [Finite V] (T : SimpleGraph V),
      T.IsTree → T.edgeSet.ncard = n →
      ∃ f : Fin (2 * n + 1) → (V ↪ Fin (2 * n + 1)),
        Pairwise (fun i j => Disjoint (T.map (f i)).edgeSet (T.map (f j)).edgeSet) ∧
        ⨆ i, T.map (f i) = (⊤ : SimpleGraph (Fin (2 * n + 1))) :=
  ringel_large_of_kotzig_large (kotzig_conjecture_large_of_rainbowTreeLarge hR)

end Arxiv.«2001.02665»
