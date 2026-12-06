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
public import FormalConjecturesProofs.Erdos743FC

/-!
# Erdős Problem 743: Gyárfás–Lehel Tree Packing Theorems

We prove the two tree packing theorems of Gyárfás and Lehel (1978):
- `Erdos743.erdos_743.variants.stars_or_paths`: any collection of trees $T_2, \ldots, T_n$ in
  which every tree is a star or a path packs into $K_n$.
- `Erdos743.erdos_743.variants.all_but_two_stars`: any collection of trees $T_2, \ldots, T_n$ in
  which all but at most two trees are stars packs into $K_n$.

*Reference:*
- [GyLe78] Gyárfás, A. and Lehel, J., *Packing trees of different order into $K_n$*.
  Combinatorics (Proc. Fifth Hungarian Colloq., Keszthely, 1976), Colloq. Math. Soc. János Bolyai
  18 (1978), 463-469.
-/

@[expose] public section

open Filter SimpleGraph

namespace Erdos743

/-! ### Common Packing Helpers -/

private lemma disjoint_map_edgeSet_of_forall_adj {α β γ : Type*}
    {G : SimpleGraph α} {H : SimpleGraph β} {f : α → γ} {g : β → γ}
    (h : ∀ x y, (G.map f).Adj x y → ¬ (H.map g).Adj x y) :
    Disjoint (G.map f).edgeSet (H.map g).edgeSet := by
  rw [Set.disjoint_left]
  intro e he he'
  induction e using Sym2.ind with
  | h x y =>
    rw [mem_edgeSet] at he he'
    exact h x y he he'

private lemma isPacking_of_iso {n : ℕ} {S : Set ℕ}
    {T T' : (k : ℕ) → SimpleGraph (Fin k)}
    (hiso : ∀ k ∈ S, Nonempty (T k ≃g T' k)) (h : IsPacking n S T') :
    IsPacking n S T := by
  obtain ⟨f, hinj, hdisj⟩ := h
  let e : ∀ k : S, T k.1 ≃g T' k.1 := fun k => Classical.choice (hiso k.1 k.2)
  refine ⟨fun k => f k ∘ e k, fun k => (hinj k).comp (e k).injective, ?_⟩
  intro k l hkl
  have hmap : ∀ m : S, ((T m).map (f m ∘ e m)).edgeSet = ((T' m).map (f m)).edgeSet := by
    intro m
    ext s
    induction s using Sym2.ind with
    | h x y =>
      simp only [mem_edgeSet, map_adj', Function.comp_apply]
      constructor
      · rintro ⟨hne, a, b, hab, rfl, rfl⟩
        exact ⟨hne, e m a, e m b, (e m).map_adj_iff.mpr hab, rfl, rfl⟩
      · rintro ⟨hne, a, b, hab, rfl, rfl⟩
        exact ⟨hne, (e m).symm a, (e m).symm b,
          (e m).map_adj_iff.mp (by simpa using hab), by simp, by simp⟩
  rw [hmap k, hmap l]
  exact hdisj k l hkl

private def starGraphIsoZero {k : ℕ} (hk : 0 < k) (c : Fin k) :
    starGraph c ≃g starGraph (⟨0, hk⟩ : Fin k) where
  toEquiv := Equiv.swap c ⟨0, hk⟩
  map_rel_iff' := by
    intro a b
    simp only [starGraph_adj, ne_eq, Equiv.apply_eq_iff_eq]
    constructor
    · rintro ⟨hne, ha | hb⟩
      · refine ⟨hne, Or.inl ?_⟩
        have := congrArg (Equiv.swap c ⟨0, hk⟩) ha
        simpa using this
      · refine ⟨hne, Or.inr ?_⟩
        have := congrArg (Equiv.swap c ⟨0, hk⟩) hb
        simpa using this
    · rintro ⟨hne, rfl | rfl⟩
      · exact ⟨hne, Or.inl (Equiv.swap_apply_left _ _)⟩
      · exact ⟨hne, Or.inr (Equiv.swap_apply_left _ _)⟩

private lemma starGraph_two_eq_pathGraph_two :
    starGraph (0 : Fin 2) = pathGraph 2 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [starGraph_adj, pathGraph_adj]

private lemma map_comp_adj_of_inj {α β γ : Type*} {G : SimpleGraph α} {f : α → β} {ι : β → γ}
    (hι : Function.Injective ι) {x y : γ} :
    (G.map (ι ∘ f)).Adj x y ↔ ∃ x' y', ι x' = x ∧ ι y' = y ∧ (G.map f).Adj x' y' := by
  simp only [map_adj', Function.comp_apply]
  constructor
  · rintro ⟨hne, a, b, hab, rfl, rfl⟩
    exact ⟨f a, f b, rfl, rfl, fun heq => hne (congrArg ι heq), a, b, hab, rfl, rfl⟩
  · rintro ⟨x', y', rfl, rfl, hne, a, b, hab, rfl, rfl⟩
    exact ⟨fun heq => hne (hι heq), a, b, hab, rfl, rfl⟩

/-! ### Part 1: Stars or Paths (`erdos_743.variants.stars_or_paths`) -/

/-- Canonical tree of order `k`: `pathGraph k` if `isPath k = true`, `starGraph 0` otherwise. -/
private def canonTree (isPath : ℕ → Bool) (k : ℕ) : SimpleGraph (Fin k) :=
  if isPath k then pathGraph k
  else if h : 0 < k then starGraph ⟨0, h⟩
  else ⊥

/-- Strengthened Gyárfás–Lehel packing invariant for stars and paths:
the trees `canonTree isPath k` (`2 ≤ k ≤ N`) pack into `K_N`, and for every `k` in the top
block of consecutive paths (`∀ j, k ≤ j → j ≤ N → isPath j = true`), even `k` lives on the suffix
`{N - k, ..., N - 1}` with `f k 0 = N - k`, and odd `k` lives on the prefix `{0, ..., k - 1}`
with `f k 0 = k - 1`. -/
private def GLPack (N : ℕ) (isPath : ℕ → Bool) : Prop :=
  ∃ f : (k : ℕ) → Fin k → Fin N,
    (∀ k, 2 ≤ k → k ≤ N → Function.Injective (f k)) ∧
    (∀ k l, 2 ≤ k → k < l → l ≤ N →
      ∀ x y, ((canonTree isPath k).map (f k)).Adj x y →
        ¬ ((canonTree isPath l).map (f l)).Adj x y) ∧
    (∀ k, (hk1 : 2 ≤ k) → k ≤ N → (∀ j, k ≤ j → j ≤ N → isPath j = true) →
      if Even k then
        (∀ x : Fin k, N - k ≤ (f k x).val) ∧ (f k ⟨0, by omega⟩).val = N - k
      else
        (∀ x : Fin k, (f k x).val < k) ∧ (f k ⟨0, by omega⟩).val = k - 1)

/-- Helper: prepend one vertex `v` to a path embedding `g : Fin (k - 1) → Fin M`. -/
private def prepend1 {k M : ℕ} (v : Fin M) (g : Fin (k - 1) → Fin M) : Fin k → Fin M :=
  fun i => if h : i.val = 0 then v else g ⟨i.val - 1, by omega⟩

/-- Helper: prepend two vertices `z, v` to a path embedding `g : Fin (k - 2) → Fin M`. -/
private def prepend2 {k M : ℕ} (z v : Fin M) (g : Fin (k - 2) → Fin M) : Fin k → Fin M :=
  fun i =>
    if h0 : i.val = 0 then z
    else if h1 : i.val = 1 then v
    else g ⟨i.val - 2, by omega⟩

private lemma prepend1_injective {k M : ℕ} {v : Fin M} {g : Fin (k - 1) → Fin M}
    (hg : Function.Injective g) (hv : ∀ i, g i ≠ v) :
    Function.Injective (prepend1 (k := k) v g) := by
  intro a b hab
  simp only [prepend1] at hab
  split_ifs at hab with ha hb hb
  · exact Fin.ext (by omega)
  · exact absurd hab.symm (hv _)
  · exact absurd hab (hv _)
  · have := congrArg Fin.val (hg hab)
    dsimp at this
    exact Fin.ext (by omega)

private lemma prepend2_injective {k M : ℕ} {z v : Fin M} {g : Fin (k - 2) → Fin M}
    (hg : Function.Injective g) (hzv : z ≠ v) (hz : ∀ i, g i ≠ z) (hv : ∀ i, g i ≠ v) :
    Function.Injective (prepend2 (k := k) z v g) := by
  intro a b hab
  simp only [prepend2] at hab
  split_ifs at hab with ha0 hb0 hb1 ha1 hb0 hb1 hb0 hb1
  · exact Fin.ext (by omega)
  · exact absurd hab hzv
  · exact absurd hab.symm (hz _)
  · exact absurd hab.symm hzv
  · exact Fin.ext (by omega)
  · exact absurd hab.symm (hv _)
  · exact absurd hab (hz _)
  · exact absurd hab (hv _)
  · have := congrArg Fin.val (hg hab)
    dsimp at this
    exact Fin.ext (by omega)

private lemma prepend1_path_adj {k M : ℕ} (hk : 2 ≤ k) {v : Fin M} {g : Fin (k - 1) → Fin M}
    (hv : ∀ i, g i ≠ v) {x y : Fin M}
    (h : ((pathGraph k).map (prepend1 v g)).Adj x y) :
    (x ≠ v ∧ y ≠ v ∧ ((pathGraph (k - 1)).map g).Adj x y) ∨
    (x = v ∧ y = g ⟨0, by omega⟩) ∨
    (y = v ∧ x = g ⟨0, by omega⟩) := by
  rw [map_adj'] at h
  obtain ⟨hne, a, b, hab, rfl, rfl⟩ := h
  rw [pathGraph_adj] at hab
  simp only [prepend1]
  by_cases ha : a.val = 0
  · have hb : b.val = 1 := by omega
    right; left
    simp [ha, hb]
  · by_cases hb : b.val = 0
    · have ha1 : a.val = 1 := by omega
      right; right
      simp [hb, ha1]
    · left
      simp only [ha, hb, dite_false]
      refine ⟨hv _, hv _, ?_⟩
      rw [map_adj']
      refine ⟨?_, ⟨a.val - 1, by omega⟩, ⟨b.val - 1, by omega⟩, ?_, rfl, rfl⟩
      · simpa [prepend1, ha, hb] using hne
      · rw [pathGraph_adj]; dsimp; omega

private lemma prepend2_path_adj {k M : ℕ} (hk : 3 ≤ k) {z v : Fin M} {g : Fin (k - 2) → Fin M}
    (hv : ∀ i, g i ≠ v) {x y : Fin M}
    (h : ((pathGraph k).map (prepend2 z v g)).Adj x y) :
    (x ≠ v ∧ y ≠ v ∧ ((pathGraph (k - 2)).map g).Adj x y) ∨
    (x = v ∧ (y = z ∨ y = g ⟨0, by omega⟩)) ∨
    (y = v ∧ (x = z ∨ x = g ⟨0, by omega⟩)) := by
  rw [map_adj'] at h
  obtain ⟨hne, a, b, hab, rfl, rfl⟩ := h
  rw [pathGraph_adj] at hab
  simp only [prepend2]
  by_cases ha0 : a.val = 0
  · have hb1 : b.val = 1 := by omega
    right; right
    simp [ha0, hb1]
  · by_cases ha1 : a.val = 1
    · rcases (by omega : b.val = 0 ∨ b.val = 2) with hb0 | hb2
      · right; left
        simp [ha1, hb0]
      · right; left
        simp [ha1, hb2]
    · by_cases hb0 : b.val = 0
      · omega
      · by_cases hb1 : b.val = 1
        · have ha2 : a.val = 2 := by omega
          right; right
          simp [hb1, ha2]
        · left
          simp only [ha0, ha1, hb0, hb1, dite_false]
          refine ⟨hv _, hv _, ?_⟩
          rw [map_adj']
          refine ⟨?_, ⟨a.val - 2, by omega⟩, ⟨b.val - 2, by omega⟩, ?_, rfl, rfl⟩
          · simpa [prepend2, ha0, ha1, hb0, hb1] using hne
          · rw [pathGraph_adj]; dsimp; omega

private lemma glPack_step_top_star {N : ℕ} (hN : 2 ≤ N) {isPath : ℕ → Bool}
    (hstar : isPath (N + 1) = false) (ih : GLPack N isPath) :
    GLPack (N + 1) isPath := by
  obtain ⟨f', hf'inj, hf'disj, _⟩ := ih
  let v : Fin (N + 1) := ⟨N, by omega⟩
  let f : (k : ℕ) → Fin k → Fin (N + 1) := fun k =>
    if h : k = N + 1 then
      fun x => if x.val = 0 then v else ⟨x.val - 1, by omega⟩
    else fun x => Fin.castSucc (f' k x)
  refine ⟨f, ?_, ?_, ?_⟩
  · intro k hk1 hk2
    by_cases hkeq : k = N + 1
    · subst k
      intro a b hab
      simp only [f, dite_true] at hab
      split_ifs at hab with ha hb hb
      · exact Fin.ext (by omega)
      · have := congrArg Fin.val hab; dsimp [v] at this; omega
      · have := congrArg Fin.val hab; dsimp [v] at this; omega
      · have := congrArg Fin.val hab; dsimp at this; exact Fin.ext (by omega)
    · simp only [f, hkeq, dite_false]
      exact (Fin.castSucc_injective _).comp (hf'inj k hk1 (by omega))
  · intro k l hk1 hkl hl2 x y hx hy
    have hkN : k ≠ N + 1 := by omega
    by_cases hlN : l = N + 1
    · subst l
      simp only [f, hkN, dite_false] at hx
      rw [map_adj'] at hx
      obtain ⟨_, a, b, _, rfl, rfl⟩ := hx
      simp only [f, dite_true, canonTree, hstar, Bool.false_eq_true, ↓reduceIte,
        show 0 < N + 1 by omega] at hy
      rw [map_adj'] at hy
      obtain ⟨_, c, d, hcd, hc, hd⟩ := hy
      rw [starGraph_adj] at hcd
      rcases hcd.2 with rfl | rfl
      · have := congrArg Fin.val hc; simp [v] at this; omega
      · have := congrArg Fin.val hd; simp [v] at this; omega
    · simp only [f, hkN, hlN, dite_false] at hx hy
      rw [show (fun x => Fin.castSucc (f' k x)) = Fin.castSucc ∘ f' k from rfl,
          map_comp_adj_of_inj (Fin.castSucc_injective _)] at hx
      rw [show (fun x => Fin.castSucc (f' l x)) = Fin.castSucc ∘ f' l from rfl,
          map_comp_adj_of_inj (Fin.castSucc_injective _)] at hy
      obtain ⟨x1, y1, rfl, rfl, hx'⟩ := hx
      obtain ⟨x2, y2, hx2, hy2, hy'⟩ := hy
      have hx2' := Fin.castSucc_injective _ hx2
      have hy2' := Fin.castSucc_injective _ hy2
      subst hx2'; subst hy2'
      exact hf'disj k l hk1 hkl (by omega) x2 y2 hx' hy'
  · intro k hk1 hk2 hall
    have := hall (N + 1) hk2 le_rfl
    simp [hstar] at this

private lemma glPack_step_even_m {N m : ℕ} (hN : 2 ≤ N) (hm2 : 2 ≤ m) (hmN : m ≤ N)
    (hmEven : Even m) {isPath : ℕ → Bool}
    (htop : ∀ j, m + 1 ≤ j → j ≤ N + 1 → isPath j = true)
    (hmCase : isPath m = false ∨ (m = 2 ∧ isPath 2 = true))
    (ih : GLPack N (fun k => if m ≤ k then true else isPath k)) :
    GLPack (N + 1) isPath := by
  let ip' : ℕ → Bool := fun k => if m ≤ k then true else isPath k
  obtain ⟨f', hf'inj, hf'disj, hf'inv⟩ := ih
  have hf'top : ∀ k, (hk1 : m ≤ k) → k ≤ N →
      if Even k then
        (∀ x : Fin k, N - k ≤ (f' k x).val) ∧ (f' k ⟨0, by omega⟩).val = N - k
      else
        (∀ x : Fin k, (f' k x).val < k) ∧ (f' k ⟨0, by omega⟩).val = k - 1 := by
    intro k hk1 hk2
    exact hf'inv k (by omega) hk2 (fun j hj1 _ => by simp [show m ≤ j by omega])
  let v : Fin (N + 1) := ⟨N, by omega⟩
  let f : (k : ℕ) → Fin k → Fin (N + 1) := fun k =>
    if hlt : k < m then
      Fin.castSucc ∘ f' k
    else if heq : k = m then
      if hm2eq : m = 2 then
        fun x => if x.val = 0 then ⟨N - 1, by omega⟩ else v
      else
        fun x => if x.val = 0 then v else ⟨N - m + x.val, by omega⟩
    else if hke : Even k then
      if hkN : k ≤ N + 1 then
        prepend2 ⟨N + 1 - k, by omega⟩ v (Fin.castSucc ∘ f' (k - 2))
      else fun _ => v
    else if hkN : k = N + 1 then
      prepend1 v (Fin.castSucc ∘ f' (k - 1))
    else
      Fin.castSucc ∘ f' k
  have hcanon_lt : ∀ k < m, canonTree isPath k = canonTree ip' k := by
    intro k hk; simp [canonTree, ip', show ¬ m ≤ k by omega]
  have hcanon_gt : ∀ k, m + 1 ≤ k → k ≤ N + 1 → canonTree isPath k = pathGraph k := by
    intro k hk1 hk2; simp [canonTree, htop k hk1 hk2]
  have hcanon_ip'_ge : ∀ k ≥ m, canonTree ip' k = pathGraph k := by
    intro k hk; simp [canonTree, ip', hk]
  let src : ℕ → ℕ := fun k =>
    if k < m then k
    else if Even k then k - 2
    else if k = N + 1 then N
    else k
  have hsrc_mem : ∀ k, 2 ≤ k → k ≤ N + 1 → k ≠ m → 2 ≤ src k ∧ src k ≤ N := by
    intro k hk1 hk2 hkm
    simp only [src]
    by_cases h1 : k < m
    · simp only [h1, ↓reduceIte]; omega
    · simp only [h1, ↓reduceIte]
      by_cases h2 : Even k
      · simp only [h2, ↓reduceIte]; rcases hmEven with ⟨a, ha⟩; rcases h2 with ⟨b, hb⟩; omega
      · simp only [h2, ↓reduceIte]
        by_cases h3 : k = N + 1
        · simp only [h3, ↓reduceIte]; omega
        · simp only [h3, ↓reduceIte]; omega
  have hsrc_inj : ∀ k l, 2 ≤ k → k < l → l ≤ N + 1 → k ≠ m → l ≠ m → src k ≠ src l := by
    intro k l hk1 hkl hl2 hkm hlm
    simp only [src]
    rcases hmEven with ⟨a, ha⟩
    by_cases h1 : k < m <;> by_cases h2 : l < m
    · simp only [h1, h2, ↓reduceIte]; omega
    · simp only [h1, h2, ↓reduceIte]
      by_cases hle : Even l
      · simp only [hle, ↓reduceIte]; rcases hle with ⟨b, hb⟩; omega
      · simp only [hle, ↓reduceIte]
        by_cases hlN : l = N + 1
        · simp only [hlN, ↓reduceIte]; omega
        · simp only [hlN, ↓reduceIte]; omega
    · omega
    · simp only [h1, h2, ↓reduceIte]
      by_cases hke : Even k <;> by_cases hle : Even l
      · simp only [hke, hle, ↓reduceIte]; rcases hke with ⟨b, hb⟩; rcases hle with ⟨c, hc⟩; omega
      · simp only [hke, hle, ↓reduceIte]
        rcases hke with ⟨b, hb⟩
        have hlMod : l % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hle)
        by_cases hlN : l = N + 1
        · simp only [hlN, ↓reduceIte]; omega
        · simp only [hlN, ↓reduceIte]; omega
      · simp only [hke, hle, ↓reduceIte]
        rcases hle with ⟨c, hc⟩
        have hkMod : k % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hke)
        by_cases hkN : k = N + 1
        · simp only [hkN, ↓reduceIte]; omega
        · simp only [hkN, ↓reduceIte]; omega
      · simp only [hke, hle, ↓reduceIte]
        have hkMod : k % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hke)
        have hlMod : l % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hle)
        by_cases hkN : k = N + 1 <;> by_cases hlN : l = N + 1 <;>
          simp only [hkN, hlN, ↓reduceIte] <;> omega
  have hedge : ∀ k, 2 ≤ k → k ≤ N + 1 → ∀ x y : Fin (N + 1),
      ((canonTree isPath k).map (f k)).Adj x y →
      (k ≠ m ∧ x ≠ v ∧ y ≠ v ∧
        ((canonTree ip' (src k)).map (Fin.castSucc ∘ f' (src k))).Adj x y) ∨
      (∃ u : Fin (N + 1), ((x = v ∧ y = u) ∨ (y = v ∧ x = u)) ∧
        ((k = m ∧ N + 1 - m ≤ u.val) ∨
         (m < k ∧ Even k ∧ (u.val = N + 1 - k ∨ u.val = N + 2 - k)) ∨
         (k = N + 1 ∧ ¬ Even (N + 1) ∧ u.val = 0))) := by
    intro k hk1 hk2 x y hadj
    by_cases hlt : k < m
    · have hsrc : src k = k := by simp [src, hlt]
      left
      refine ⟨by omega, ?_, ?_, ?_⟩
      · rw [map_adj'] at hadj; obtain ⟨_, a, _, _, rfl, _⟩ := hadj
        intro h; have := congrArg Fin.val h; simp [f, hlt, v] at this; omega
      · rw [map_adj'] at hadj; obtain ⟨_, _, b, _, _, rfl⟩ := hadj
        intro h; have := congrArg Fin.val h; simp [f, hlt, v] at this; omega
      · rw [hsrc]
        simp only [f, hlt, dite_true] at hadj
        rwa [← hcanon_lt k hlt]
    · by_cases heq : k = m
      · subst k
        right
        simp only [f, hlt, dite_false, dite_true] at hadj
        by_cases hm2eq : m = 2
        · subst m
          have hcm : canonTree isPath 2 = pathGraph 2 := by
            rcases hmCase with h | ⟨_, h⟩
            · simp [canonTree, h, starGraph_two_eq_pathGraph_two]
            · simp [canonTree, h]
          rw [hcm] at hadj
          simp only [dite_true] at hadj
          rw [map_adj'] at hadj
          obtain ⟨_, a, b, hab, rfl, rfl⟩ := hadj
          rw [pathGraph_adj] at hab
          fin_cases a <;> fin_cases b <;> simp at hab
          · exact ⟨⟨N - 1, by omega⟩, Or.inr ⟨rfl, rfl⟩, Or.inl ⟨rfl, by dsimp; omega⟩⟩
          · exact ⟨⟨N - 1, by omega⟩, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, by dsimp; omega⟩⟩
        · have hisf : isPath m = false := hmCase.resolve_right (fun h => hm2eq h.1)
          have hcm : canonTree isPath m = starGraph ⟨0, by omega⟩ := by
            simp [canonTree, hisf, show 0 < m by omega]
          rw [hcm] at hadj
          simp only [hm2eq, dite_false] at hadj
          rw [map_adj'] at hadj
          obtain ⟨_, a, b, hab, rfl, rfl⟩ := hadj
          rw [starGraph_adj] at hab
          rcases hab.2 with rfl | rfl
          · have hb0 : b.val ≠ 0 := fun h => hab.1 (Fin.ext (by simp [h]))
            exact ⟨⟨N - m + b.val, by omega⟩, Or.inl ⟨by simp, by simp [hb0]⟩,
              Or.inl ⟨rfl, by dsimp; omega⟩⟩
          · have ha0 : a.val ≠ 0 := fun h => hab.1 (Fin.ext (by simp [h]))
            exact ⟨⟨N - m + a.val, by omega⟩, Or.inr ⟨by simp, by simp [ha0]⟩,
              Or.inl ⟨rfl, by dsimp; omega⟩⟩
      · have hgt : m < k := by omega
        have hcm : canonTree isPath k = pathGraph k := hcanon_gt k (by omega) hk2
        rw [hcm] at hadj
        by_cases hke : Even k
        · have hk3 : 3 ≤ k := by rcases hmEven with ⟨a, ha⟩; rcases hke with ⟨b, hb⟩; omega
          have hkm2 : m ≤ k - 2 := by rcases hmEven with ⟨a, ha⟩; rcases hke with ⟨b, hb⟩; omega
          have hke2 : Even (k - 2) := by rcases hke with ⟨b, hb⟩; exact ⟨b - 1, by omega⟩
          have hinv := hf'top (k - 2) hkm2 (by omega)
          simp only [hke2, ↓reduceIte] at hinv
          simp only [f, hlt, heq, hke, hk2, dite_false, dite_true] at hadj
          have hgv : ∀ i, (Fin.castSucc ∘ f' (k - 2)) i ≠ v := by
            intro i h; have := congrArg Fin.val h; dsimp [v] at this; omega
          rcases prepend2_path_adj hk3 hgv hadj with
            ⟨hxv, hyv, hold⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
          · have hsrc : src k = k - 2 := by simp [src, hlt, hke]
            left
            refine ⟨heq, hxv, hyv, ?_⟩
            rw [hsrc, hcanon_ip'_ge (k - 2) hkm2]
            exact hold
          · right
            exact ⟨⟨N + 1 - k, by omega⟩, Or.inl ⟨rfl, rfl⟩,
              Or.inr (Or.inl ⟨hgt, hke, Or.inl rfl⟩)⟩
          · right
            refine ⟨(Fin.castSucc ∘ f' (k - 2)) ⟨0, by omega⟩, Or.inl ⟨rfl, rfl⟩,
              Or.inr (Or.inl ⟨hgt, hke, Or.inr ?_⟩)⟩
            simp only [Function.comp_apply, Fin.val_castSucc, hinv.2]; omega
          · right
            exact ⟨⟨N + 1 - k, by omega⟩, Or.inr ⟨rfl, rfl⟩,
              Or.inr (Or.inl ⟨hgt, hke, Or.inl rfl⟩)⟩
          · right
            refine ⟨(Fin.castSucc ∘ f' (k - 2)) ⟨0, by omega⟩, Or.inr ⟨rfl, rfl⟩,
              Or.inr (Or.inl ⟨hgt, hke, Or.inr ?_⟩)⟩
            simp only [Function.comp_apply, Fin.val_castSucc, hinv.2]; omega
        · by_cases hkN : k = N + 1
          · subst k
            have hEvenN : Even N := by
              have := Nat.not_even_iff_odd.mp hke
              rcases this with ⟨b, hb⟩; exact ⟨b, by omega⟩
            have hinv := hf'top N hmN le_rfl
            simp only [hEvenN, ↓reduceIte] at hinv
            simp only [f, hlt, heq, hke, dite_false, dite_true] at hadj
            have hgv : ∀ i, (Fin.castSucc ∘ f' N) i ≠ v := by
              intro i h; have := congrArg Fin.val h; dsimp [v] at this; omega
            rcases prepend1_path_adj hk1 hgv hadj with
              ⟨hxv, hyv, hold⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · have hsrc : src (N + 1) = N := by simp [src, hlt, hke]
              left
              refine ⟨heq, hxv, hyv, ?_⟩
              rw [hsrc, hcanon_ip'_ge N hmN]
              exact hold
            · right
              refine ⟨(Fin.castSucc ∘ f' N) ⟨0, by omega⟩, Or.inl ⟨rfl, rfl⟩,
                Or.inr (Or.inr ⟨rfl, hke, ?_⟩)⟩
              simp only [Function.comp_apply, Fin.val_castSucc, hinv.2]; omega
            · right
              refine ⟨(Fin.castSucc ∘ f' N) ⟨0, by omega⟩, Or.inr ⟨rfl, rfl⟩,
                Or.inr (Or.inr ⟨rfl, hke, ?_⟩)⟩
              simp only [Function.comp_apply, Fin.val_castSucc, hinv.2]; omega
          · have hsrc : src k = k := by simp [src, hlt, hke, hkN]
            left
            simp only [f, hlt, heq, hke, hkN, dite_false] at hadj
            refine ⟨heq, ?_, ?_, ?_⟩
            · rw [map_adj'] at hadj; obtain ⟨_, a, _, _, rfl, _⟩ := hadj
              intro h; have := congrArg Fin.val h; dsimp [v] at this; omega
            · rw [map_adj'] at hadj; obtain ⟨_, _, b, _, _, rfl⟩ := hadj
              intro h; have := congrArg Fin.val h; dsimp [v] at this; omega
            · rw [hsrc, hcanon_ip'_ge k (by omega)]
              exact hadj
  refine ⟨f, ?_, ?_, ?_⟩
  · intro k hk1 hk2
    by_cases hlt : k < m
    · simp only [f, hlt, dite_true]
      exact (Fin.castSucc_injective _).comp (hf'inj k hk1 (by omega))
    · by_cases heq : k = m
      · subst k
        simp only [f, hlt, dite_false, dite_true]
        by_cases hm2eq : m = 2
        · subst m; simp only [dite_true]
          intro a b hab; fin_cases a <;> fin_cases b <;> simp [v] at hab ⊢ <;> omega
        · simp only [hm2eq, dite_false]
          intro a b hab
          dsimp only at hab
          split_ifs at hab with ha hb hb
          · exact Fin.ext (by omega)
          · have := congrArg Fin.val hab; dsimp [v] at this; omega
          · have := congrArg Fin.val hab; dsimp [v] at this; omega
          · have := congrArg Fin.val hab; dsimp at this; exact Fin.ext (by omega)
      · by_cases hke : Even k
        · have hkm2 : m ≤ k - 2 := by rcases hmEven with ⟨a, ha⟩; rcases hke with ⟨b, hb⟩; omega
          have hke2 : Even (k - 2) := by rcases hke with ⟨b, hb⟩; exact ⟨b - 1, by omega⟩
          have hinv := hf'top (k - 2) hkm2 (by omega)
          simp only [hke2, ↓reduceIte] at hinv
          simp only [f, hlt, heq, hke, hk2, dite_false, dite_true]
          apply prepend2_injective
            ((Fin.castSucc_injective _).comp (hf'inj (k - 2) (by omega) (by omega)))
          · intro h; have := congrArg Fin.val h; dsimp [v] at this; omega
          · intro i h; have := congrArg Fin.val h
            simp only [Function.comp_apply, Fin.val_castSucc] at this
            have hi := hinv.1 i; omega
          · intro i h; have := congrArg Fin.val h
            simp only [Function.comp_apply, Fin.val_castSucc, v] at this; omega
        · by_cases hkN : k = N + 1
          · subst k
            simp only [f, hlt, heq, hke, dite_false, dite_true]
            apply prepend1_injective
              ((Fin.castSucc_injective _).comp (hf'inj N (by omega) le_rfl))
            intro i h; have := congrArg Fin.val h
            simp only [Function.comp_apply, Fin.val_castSucc, v] at this; omega
          · simp only [f, hlt, heq, hke, hkN, dite_false]
            exact (Fin.castSucc_injective _).comp (hf'inj k hk1 (by omega))
  · intro k l hk1 hkl hl2 x y hx hy
    rcases hedge k hk1 (by omega) x y hx with ⟨hkm, hxv, hyv, hxold⟩ | ⟨u1, hu1, hc1⟩
    · rcases hedge l (by omega) hl2 x y hy with ⟨hlm, _, _, hyold⟩ | ⟨u2, hu2, _⟩
      · rw [map_comp_adj_of_inj (Fin.castSucc_injective _)] at hxold hyold
        obtain ⟨x1, y1, rfl, rfl, hx'⟩ := hxold
        obtain ⟨x2, y2, hx2, hy2, hy'⟩ := hyold
        have hx2' := Fin.castSucc_injective _ hx2
        have hy2' := Fin.castSucc_injective _ hy2
        subst hx2'; subst hy2'
        have hne := hsrc_inj k l hk1 hkl hl2 hkm hlm
        have hmk := hsrc_mem k hk1 (by omega) hkm
        have hml := hsrc_mem l (by omega) hl2 hlm
        rcases lt_or_gt_of_ne hne with hlt' | hgt'
        · exact hf'disj (src k) (src l) hmk.1 hlt' hml.2 x2 y2 hx' hy'
        · exact hf'disj (src l) (src k) hml.1 hgt' hmk.2 x2 y2 hy' hx'
      · rcases hu2 with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hxv rfl
        · exact hyv rfl
    · rcases hedge l (by omega) hl2 x y hy with ⟨_, hxv, hyv, _⟩ | ⟨u2, hu2, hc2⟩
      · rcases hu1 with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hxv rfl
        · exact hyv rfl
      · have hne : x ≠ y := hx.ne
        have hu : u1 = u2 := by
          rcases hu1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hu2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact h2
          · exact absurd h1.symm hne
          · exact absurd h1 hne
          · exact h2
        subst hu
        rcases hmEven with ⟨a, ha⟩
        rcases hc1 with ⟨hkEq, h1⟩ | ⟨h1m, ⟨b, hb⟩, h1⟩ | ⟨hkEq, h1, h10⟩ <;>
        rcases hc2 with ⟨hlEq, h2⟩ | ⟨h2m, ⟨c, hc⟩, h2⟩ | ⟨hlEq, h2, h20⟩
        all_goals
          try (have : (N + 1) % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp h1))
          try (have : (N + 1) % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp h2))
          omega
  · intro k hk1 hk2 hall
    have hkge : m ≤ k := by
      by_contra hlt
      push Not at hlt
      rcases hmCase with hisf | ⟨rfl, _⟩
      · have := hall m (by omega) (by omega); simp [hisf] at this
      · omega
    have hlt : ¬ k < m := by omega
    by_cases heq : k = m
    · subst k
      have hm2eq : m = 2 := by
        rcases hmCase with hisf | ⟨h, _⟩
        · have := hall m le_rfl (by omega); simp [hisf] at this
        · exact h
      subst m
      simp only [show Even 2 from ⟨1, rfl⟩, ↓reduceIte, f, hlt, dite_false, dite_true]
      refine ⟨fun x => ?_, by simp⟩
      fin_cases x <;> simp [v]
    · by_cases hke : Even k
      · have hkm2 : m ≤ k - 2 := by rcases hmEven with ⟨a, ha⟩; rcases hke with ⟨b, hb⟩; omega
        have hke2 : Even (k - 2) := by rcases hke with ⟨b, hb⟩; exact ⟨b - 1, by omega⟩
        have hinv := hf'top (k - 2) hkm2 (by omega)
        simp only [hke2, ↓reduceIte] at hinv
        simp only [hke, ↓reduceIte, f, hlt, heq, hk2, dite_false, dite_true, prepend2]
        refine ⟨fun x => ?_, by simp⟩
        split_ifs with h0 h1
        · dsimp; omega
        · dsimp [v]; omega
        · simp only [Function.comp_apply, Fin.val_castSucc]
          have := hinv.1 ⟨x.val - 2, by omega⟩; omega
      · simp only [hke, ↓reduceIte]
        by_cases hkN : k = N + 1
        · subst k
          simp only [f, hlt, heq, hke, dite_false, dite_true, prepend1]
          refine ⟨fun x =>
            (if h : x.val = 0 then v else (Fin.castSucc ∘ f' N) ⟨x.val - 1, by omega⟩).isLt, ?_⟩
          simp [v]
        · simp only [f, hlt, heq, hke, hkN, dite_false, Function.comp_apply, Fin.val_castSucc]
          have hinv := hf'top k hkge (by omega)
          simp only [hke, ↓reduceIte] at hinv
          exact hinv

private lemma glPack_step_odd_m {N m : ℕ} (hN : 2 ≤ N) (hm2 : 2 ≤ m) (hmN : m ≤ N)
    (hmOdd : ¬ Even m) {isPath : ℕ → Bool}
    (htop : ∀ j, m + 1 ≤ j → j ≤ N + 1 → isPath j = true)
    (hisf : isPath m = false)
    (ih : GLPack N (fun k => if m ≤ k then true else isPath k)) :
    GLPack (N + 1) isPath := by
  let ip' : ℕ → Bool := fun k => if m ≤ k then true else isPath k
  obtain ⟨f', hf'inj, hf'disj, hf'inv⟩ := ih
  have hmMod : m % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hmOdd)
  have hf'top : ∀ k, (hk1 : m ≤ k) → k ≤ N →
      if Even k then
        (∀ x : Fin k, N - k ≤ (f' k x).val) ∧ (f' k ⟨0, by omega⟩).val = N - k
      else
        (∀ x : Fin k, (f' k x).val < k) ∧ (f' k ⟨0, by omega⟩).val = k - 1 := by
    intro k hk1 hk2
    exact hf'inv k (by omega) hk2 (fun j hj1 _ => by simp [show m ≤ j by omega])
  let v : Fin (N + 1) := ⟨0, by omega⟩
  let f : (k : ℕ) → Fin k → Fin (N + 1) := fun k =>
    if hlt : k < m then
      Fin.succ ∘ f' k
    else if heq : k = m then
      fun x => ⟨x.val, by omega⟩
    else if hke : ¬ Even k then
      if hkN : k ≤ N + 1 then
        prepend2 ⟨k - 1, by omega⟩ v (Fin.succ ∘ f' (k - 2))
      else fun _ => v
    else if hkN : k = N + 1 then
      prepend1 v (Fin.succ ∘ f' (k - 1))
    else
      Fin.succ ∘ f' k
  have hcanon_lt : ∀ k < m, canonTree isPath k = canonTree ip' k := by
    intro k hk; simp [canonTree, ip', show ¬ m ≤ k by omega]
  have hcanon_gt : ∀ k, m + 1 ≤ k → k ≤ N + 1 → canonTree isPath k = pathGraph k := by
    intro k hk1 hk2; simp [canonTree, htop k hk1 hk2]
  have hcanon_ip'_ge : ∀ k ≥ m, canonTree ip' k = pathGraph k := by
    intro k hk; simp [canonTree, ip', hk]
  let src : ℕ → ℕ := fun k =>
    if k < m then k
    else if ¬ Even k then k - 2
    else if k = N + 1 then N
    else k
  have hsrc_mem : ∀ k, 2 ≤ k → k ≤ N + 1 → k ≠ m → 2 ≤ src k ∧ src k ≤ N := by
    intro k hk1 hk2 hkm
    simp only [src]
    by_cases h1 : k < m
    · simp only [h1, ↓reduceIte]; omega
    · simp only [h1, ↓reduceIte]
      by_cases h2 : ¬ Even k
      · simp only [h2, not_false_eq_true, ↓reduceIte]
        have : k % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp h2)
        omega
      · simp only [h2, ↓reduceIte]
        by_cases h3 : k = N + 1
        · simp only [h3, ↓reduceIte]; omega
        · simp only [h3, ↓reduceIte]; omega
  have hsrc_inj : ∀ k l, 2 ≤ k → k < l → l ≤ N + 1 → k ≠ m → l ≠ m → src k ≠ src l := by
    intro k l hk1 hkl hl2 hkm hlm
    simp only [src]
    by_cases h1 : k < m <;> by_cases h2 : l < m
    · simp only [h1, h2, ↓reduceIte]; omega
    · simp only [h1, h2, ↓reduceIte]
      by_cases hlo : ¬ Even l
      · simp only [hlo, not_false_eq_true, ↓reduceIte]
        have : l % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hlo); omega
      · simp only [hlo, ↓reduceIte]
        by_cases hlN : l = N + 1
        · simp only [hlN, ↓reduceIte]; omega
        · simp only [hlN, ↓reduceIte]; omega
    · omega
    · simp only [h1, h2, ↓reduceIte]
      by_cases hko : ¬ Even k <;> by_cases hlo : ¬ Even l
      · simp only [hko, hlo, not_false_eq_true, ↓reduceIte]
        have hkMod : k % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hko)
        have hlMod : l % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hlo)
        omega
      · simp only [hko, hlo, not_false_eq_true, ↓reduceIte]
        have hkMod : k % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hko)
        rcases not_not.mp hlo with ⟨c, hc⟩
        by_cases hlN : l = N + 1
        · simp only [hlN, ↓reduceIte]; omega
        · simp only [hlN, ↓reduceIte]; omega
      · simp only [hko, hlo, not_false_eq_true, ↓reduceIte]
        have hlMod : l % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hlo)
        rcases not_not.mp hko with ⟨b, hb⟩
        by_cases hkN : k = N + 1
        · simp only [hkN, ↓reduceIte]; omega
        · simp only [hkN, ↓reduceIte]; omega
      · simp only [hko, hlo, ↓reduceIte]
        rcases not_not.mp hko with ⟨b, hb⟩
        rcases not_not.mp hlo with ⟨c, hc⟩
        by_cases hkN : k = N + 1 <;> by_cases hlN : l = N + 1 <;>
          simp only [hkN, hlN, ↓reduceIte] <;> omega
  have hedge : ∀ k, 2 ≤ k → k ≤ N + 1 → ∀ x y : Fin (N + 1),
      ((canonTree isPath k).map (f k)).Adj x y →
      (k ≠ m ∧ x ≠ v ∧ y ≠ v ∧
        ((canonTree ip' (src k)).map (Fin.succ ∘ f' (src k))).Adj x y) ∨
      (∃ u : Fin (N + 1), ((x = v ∧ y = u) ∨ (y = v ∧ x = u)) ∧
        ((k = m ∧ 1 ≤ u.val ∧ u.val ≤ m - 1) ∨
         (m < k ∧ ¬ Even k ∧ (u.val = k - 1 ∨ u.val = k - 2)) ∨
         (k = N + 1 ∧ Even (N + 1) ∧ u.val = N))) := by
    intro k hk1 hk2 x y hadj
    by_cases hlt : k < m
    · have hsrc : src k = k := by simp [src, hlt]
      left
      refine ⟨by omega, ?_, ?_, ?_⟩
      · rw [map_adj'] at hadj; obtain ⟨_, a, _, _, rfl, _⟩ := hadj
        intro h; have := congrArg Fin.val h; simp [f, hlt, v] at this
      · rw [map_adj'] at hadj; obtain ⟨_, _, b, _, _, rfl⟩ := hadj
        intro h; have := congrArg Fin.val h; simp [f, hlt, v] at this
      · rw [hsrc]
        simp only [f, hlt, dite_true] at hadj
        rwa [← hcanon_lt k hlt]
    · by_cases heq : k = m
      · subst k
        right
        have hcm : canonTree isPath m = starGraph ⟨0, by omega⟩ := by
          simp [canonTree, hisf, show 0 < m by omega]
        rw [hcm] at hadj
        simp only [f, hlt, dite_false, dite_true] at hadj
        rw [map_adj'] at hadj
        obtain ⟨_, a, b, hab, rfl, rfl⟩ := hadj
        rw [starGraph_adj] at hab
        rcases hab.2 with rfl | rfl
        · have hb0 : b.val ≠ 0 := fun h => hab.1 (Fin.ext (by simp [h]))
          exact ⟨⟨b.val, by omega⟩, Or.inl ⟨rfl, rfl⟩,
            Or.inl ⟨rfl, by dsimp; omega, by dsimp; omega⟩⟩
        · have ha0 : a.val ≠ 0 := fun h => hab.1 (Fin.ext (by simp [h]))
          exact ⟨⟨a.val, by omega⟩, Or.inr ⟨rfl, rfl⟩,
            Or.inl ⟨rfl, by dsimp; omega, by dsimp; omega⟩⟩
      · have hgt : m < k := by omega
        have hcm : canonTree isPath k = pathGraph k := hcanon_gt k (by omega) hk2
        rw [hcm] at hadj
        by_cases hko : ¬ Even k
        · have hkMod : k % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hko)
          have hk3 : 3 ≤ k := by omega
          have hkm2 : m ≤ k - 2 := by omega
          have hko2 : ¬ Even (k - 2) := by intro ⟨b, hb⟩; omega
          have hinv := hf'top (k - 2) hkm2 (by omega)
          simp only [hko2, ↓reduceIte] at hinv
          simp only [f, hlt, heq, hko, hk2, dite_false, dite_true] at hadj
          have hgv : ∀ i, (Fin.succ ∘ f' (k - 2)) i ≠ v := by
            intro i h; have := congrArg Fin.val h; simp [v] at this
          rcases prepend2_path_adj hk3 hgv hadj with
            ⟨hxv, hyv, hold⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
          · have hsrc : src k = k - 2 := by simp [src, hlt, hko]
            left
            refine ⟨heq, hxv, hyv, ?_⟩
            rw [hsrc, hcanon_ip'_ge (k - 2) hkm2]
            exact hold
          · right
            exact ⟨⟨k - 1, by omega⟩, Or.inl ⟨rfl, rfl⟩,
              Or.inr (Or.inl ⟨hgt, hko, Or.inl rfl⟩)⟩
          · right
            refine ⟨(Fin.succ ∘ f' (k - 2)) ⟨0, by omega⟩, Or.inl ⟨rfl, rfl⟩,
              Or.inr (Or.inl ⟨hgt, hko, Or.inr ?_⟩)⟩
            simp only [Function.comp_apply, Fin.val_succ, hinv.2]; omega
          · right
            exact ⟨⟨k - 1, by omega⟩, Or.inr ⟨rfl, rfl⟩,
              Or.inr (Or.inl ⟨hgt, hko, Or.inl rfl⟩)⟩
          · right
            refine ⟨(Fin.succ ∘ f' (k - 2)) ⟨0, by omega⟩, Or.inr ⟨rfl, rfl⟩,
              Or.inr (Or.inl ⟨hgt, hko, Or.inr ?_⟩)⟩
            simp only [Function.comp_apply, Fin.val_succ, hinv.2]; omega
        · have hke : Even k := not_not.mp hko
          by_cases hkN : k = N + 1
          · subst k
            have hOddN : ¬ Even N := by
              rcases hke with ⟨b, hb⟩; intro ⟨c, hc⟩; omega
            have hinv := hf'top N hmN le_rfl
            simp only [hOddN, ↓reduceIte] at hinv
            simp only [f, hlt, heq, hko, dite_false, dite_true] at hadj
            have hgv : ∀ i, (Fin.succ ∘ f' N) i ≠ v := by
              intro i h; have := congrArg Fin.val h; simp [v] at this
            rcases prepend1_path_adj hk1 hgv hadj with
              ⟨hxv, hyv, hold⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · have hsrc : src (N + 1) = N := by simp only [src, hlt, hko, ↓reduceIte]
              left
              refine ⟨heq, hxv, hyv, ?_⟩
              rw [hsrc, hcanon_ip'_ge N hmN]
              exact hold
            · right
              refine ⟨(Fin.succ ∘ f' N) ⟨0, by omega⟩, Or.inl ⟨rfl, rfl⟩,
                Or.inr (Or.inr ⟨rfl, hke, ?_⟩)⟩
              simp only [Function.comp_apply, Fin.val_succ, hinv.2]; omega
            · right
              refine ⟨(Fin.succ ∘ f' N) ⟨0, by omega⟩, Or.inr ⟨rfl, rfl⟩,
                Or.inr (Or.inr ⟨rfl, hke, ?_⟩)⟩
              simp only [Function.comp_apply, Fin.val_succ, hinv.2]; omega
          · have hsrc : src k = k := by simp only [src, hlt, hko, hkN, ↓reduceIte]
            left
            simp only [f, hlt, heq, hko, hkN, dite_false] at hadj
            refine ⟨heq, ?_, ?_, ?_⟩
            · rw [map_adj'] at hadj; obtain ⟨_, a, _, _, rfl, _⟩ := hadj
              intro h; have := congrArg Fin.val h; simp [v] at this
            · rw [map_adj'] at hadj; obtain ⟨_, _, b, _, _, rfl⟩ := hadj
              intro h; have := congrArg Fin.val h; simp [v] at this
            · rw [hsrc, hcanon_ip'_ge k (by omega)]
              exact hadj
  refine ⟨f, ?_, ?_, ?_⟩
  · intro k hk1 hk2
    by_cases hlt : k < m
    · simp only [f, hlt, dite_true]
      exact (Fin.succ_injective _).comp (hf'inj k hk1 (by omega))
    · by_cases heq : k = m
      · subst k; simp only [f, hlt, dite_false, dite_true]
        intro a b hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
      · by_cases hko : ¬ Even k
        · have hkMod : k % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hko)
          have hkm2 : m ≤ k - 2 := by omega
          have hko2 : ¬ Even (k - 2) := by intro ⟨b, hb⟩; omega
          have hinv := hf'top (k - 2) hkm2 (by omega)
          simp only [hko2, ↓reduceIte] at hinv
          simp only [f, hlt, heq, hko, hk2, dite_false, dite_true]
          apply prepend2_injective
            ((Fin.succ_injective _).comp (hf'inj (k - 2) (by omega) (by omega)))
          · intro h; have := congrArg Fin.val h; dsimp [v] at this; omega
          · intro i h; have := congrArg Fin.val h
            simp only [Function.comp_apply, Fin.val_succ] at this
            have hi := hinv.1 i; omega
          · intro i h; have := congrArg Fin.val h; simp [v] at this
        · by_cases hkN : k = N + 1
          · subst k
            simp only [f, hlt, heq, hko, dite_false, dite_true]
            apply prepend1_injective
              ((Fin.succ_injective _).comp (hf'inj N (by omega) le_rfl))
            intro i h; have := congrArg Fin.val h; simp [v] at this
          · simp only [f, hlt, heq, hko, hkN, dite_false]
            exact (Fin.succ_injective _).comp (hf'inj k hk1 (by omega))
  · intro k l hk1 hkl hl2 x y hx hy
    rcases hedge k hk1 (by omega) x y hx with ⟨hkm, hxv, hyv, hxold⟩ | ⟨u1, hu1, hc1⟩
    · rcases hedge l (by omega) hl2 x y hy with ⟨hlm, _, _, hyold⟩ | ⟨u2, hu2, _⟩
      · rw [map_comp_adj_of_inj (Fin.succ_injective _)] at hxold hyold
        obtain ⟨x1, y1, rfl, rfl, hx'⟩ := hxold
        obtain ⟨x2, y2, hx2, hy2, hy'⟩ := hyold
        have hx2' := Fin.succ_injective _ hx2
        have hy2' := Fin.succ_injective _ hy2
        subst hx2'; subst hy2'
        have hne := hsrc_inj k l hk1 hkl hl2 hkm hlm
        have hmk := hsrc_mem k hk1 (by omega) hkm
        have hml := hsrc_mem l (by omega) hl2 hlm
        rcases lt_or_gt_of_ne hne with hlt' | hgt'
        · exact hf'disj (src k) (src l) hmk.1 hlt' hml.2 x2 y2 hx' hy'
        · exact hf'disj (src l) (src k) hml.1 hgt' hmk.2 x2 y2 hy' hx'
      · rcases hu2 with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hxv rfl
        · exact hyv rfl
    · rcases hedge l (by omega) hl2 x y hy with ⟨_, hxv, hyv, _⟩ | ⟨u2, hu2, hc2⟩
      · rcases hu1 with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hxv rfl
        · exact hyv rfl
      · have hne : x ≠ y := hx.ne
        have hu : u1 = u2 := by
          rcases hu1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hu2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact h2
          · exact absurd h1.symm hne
          · exact absurd h1 hne
          · exact h2
        subst hu
        rcases hc1 with ⟨hkEq, h1a, h1b⟩ | ⟨h1m, h1o, h1⟩ | ⟨hkEq, ⟨b, hb⟩, h10⟩ <;>
        rcases hc2 with ⟨hlEq, h2a, h2b⟩ | ⟨h2m, h2o, h2⟩ | ⟨hlEq, ⟨c, hc⟩, h20⟩
        all_goals
          try (have : k % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp h1o))
          try (have : l % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp h2o))
          omega
  · intro k hk1 hk2 hall
    have hgt : m < k := by
      by_contra hle; push Not at hle
      have := hall m hle (by omega); simp [hisf] at this
    have hlt : ¬ k < m := by omega
    have heq : k ≠ m := by omega
    by_cases hko : ¬ Even k
    · have hkMod : k % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hko)
      have hkm2 : m ≤ k - 2 := by omega
      have hko2 : ¬ Even (k - 2) := by intro ⟨b, hb⟩; omega
      have hinv := hf'top (k - 2) hkm2 (by omega)
      simp only [hko2, ↓reduceIte] at hinv
      simp only [hko, not_false_eq_true, ↓reduceIte, f, hlt, heq, hk2, dite_false, dite_true]
      refine ⟨fun x => ?_, by simp [prepend2]⟩
      dsimp only [prepend2]
      split_ifs with h0 h1
      · dsimp; omega
      · dsimp [v]; omega
      · simp only [Function.comp_apply, Fin.val_succ]
        have := hinv.1 ⟨x.val - 2, by omega⟩; omega
    · have hke : Even k := not_not.mp hko
      simp only [hke, ↓reduceIte]
      by_cases hkN : k = N + 1
      · subst k
        simp only [f, hlt, heq, hko, dite_false, dite_true, prepend1]
        refine ⟨fun _ => by omega, by simp [v]⟩
      · simp only [f, hlt, heq, hko, hkN, dite_false, Function.comp_apply, Fin.val_succ]
        have hinv := hf'top k (by omega) (by omega)
        simp only [hke, ↓reduceIte] at hinv
        exact ⟨fun x => by have := hinv.1 x; omega, by have := hinv.2; omega⟩

private lemma glPack_pos (N : ℕ) (hN : 1 ≤ N) : ∀ isPath : ℕ → Bool, GLPack N isPath := by
  induction N with
  | zero => omega
  | succ N ih =>
    intro isPath
    rcases lt_or_ge N 2 with hN2 | hN2
    · interval_cases N
      · refine ⟨fun _ _ => ⟨0, by omega⟩, ?_, ?_, ?_⟩
        · intro k hk1 hk2; omega
        · intro k l hk1 hkl hl2; omega
        · intro k hk1 hk2; omega
      · refine ⟨fun k x => if h : k = 2 then ⟨x.val, by omega⟩ else ⟨0, by omega⟩, ?_, ?_, ?_⟩
        · intro k hk1 hk2
          have hk2eq : k = 2 := by omega
          subst k
          intro a b hab
          simp only [dite_true] at hab
          exact Fin.ext (by simpa using congrArg Fin.val hab)
        · intro k l hk1 hkl hl2; omega
        · intro k hk1 hk2 _
          have hk2eq : k = 2 := by omega
          subst k
          simp [show Even 2 from ⟨1, rfl⟩]
    · let S := (Finset.Icc 2 (N + 1)).filter (fun k => isPath k = false)
      by_cases hS : S.Nonempty
      · let m := S.max' hS
        have hmMem : m ∈ S := Finset.max'_mem S hS
        simp only [S, Finset.mem_filter, Finset.mem_Icc] at hmMem
        have htop : ∀ j, m + 1 ≤ j → j ≤ N + 1 → isPath j = true := by
          intro j hj1 hj2
          by_contra hne
          have hfalse : isPath j = false := Bool.eq_false_iff.mpr hne
          have hjS : j ∈ S := Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨by omega, hj2⟩, hfalse⟩
          have := Finset.le_max' S j hjS
          omega
        by_cases hmTop : m = N + 1
        · exact glPack_step_top_star hN2 (hmTop ▸ hmMem.2) (ih (by omega) isPath)
        · by_cases hmEven : Even m
          · exact glPack_step_even_m hN2 hmMem.1.1 (by omega) hmEven htop
              (Or.inl hmMem.2) (ih (by omega) _)
          · exact glPack_step_odd_m hN2 hmMem.1.1 (by omega) hmEven htop
              hmMem.2 (ih (by omega) _)
      · rw [Finset.not_nonempty_iff_eq_empty] at hS
        have hall : ∀ j, 2 ≤ j → j ≤ N + 1 → isPath j = true := by
          intro j hj1 hj2
          by_contra hne
          have hjS : j ∈ S := Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨hj1, hj2⟩, Bool.eq_false_iff.mpr hne⟩
          rw [hS] at hjS
          exact Finset.notMem_empty j hjS
        exact glPack_step_even_m hN2 le_rfl hN2 ⟨1, rfl⟩
          (fun j hj1 hj2 => hall j (by omega) hj2)
          (Or.inr ⟨rfl, hall 2 le_rfl (by omega)⟩) (ih (by omega) _)

/--
Gyárfás and Lehel (1978): any collection of trees $T_2, \ldots, T_n$ in which each tree is a star
or a path packs into $K_n$.
-/
theorem erdos_743.variants.stars_or_paths (n : ℕ) (T : (k : ℕ) → SimpleGraph (Fin k))
    (hT : ∀ k ∈ Set.Icc 2 n, (T k).IsTree ∧
      ((∃ c : Fin k, T k = starGraph c) ∨ Nonempty (T k ≃g pathGraph k))) :
    IsPacking n (Set.Icc 2 n) T := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨fun k => (by have := k.2; simp only [Set.mem_Icc] at this; omega : False).elim,
      fun k => (by have := k.2; simp only [Set.mem_Icc] at this; omega : False).elim,
      fun k => (by have := k.2; simp only [Set.mem_Icc] at this; omega : False).elim⟩
  · let isPath : ℕ → Bool := fun k =>
      decide (k ∈ Set.Icc 2 n ∧ ¬ ∃ c : Fin k, T k = starGraph c)
    have hiso : ∀ k ∈ Set.Icc 2 n, Nonempty (T k ≃g canonTree isPath k) := by
      intro k hk
      obtain ⟨hk1, hk2⟩ := Set.mem_Icc.mp hk
      by_cases hs : ∃ c : Fin k, T k = starGraph c
      · obtain ⟨c, hc⟩ := hs
        have hip : isPath k = false := by simp [isPath, hc]
        simp only [canonTree, hip, Bool.false_eq_true, ↓reduceIte, show 0 < k by omega]
        rw [hc]
        exact ⟨starGraphIsoZero (by omega) c⟩
      · have hip : isPath k = true := by
          simp only [isPath, decide_eq_true_eq]
          exact ⟨hk, hs⟩
        simp only [canonTree, hip, ↓reduceIte]
        exact (hT k hk).2.resolve_left hs
    apply isPacking_of_iso hiso
    obtain ⟨f, hfinj, hfdisj, _⟩ := glPack_pos n hn isPath
    refine ⟨fun k => f k.1, fun k => hfinj k.1 k.2.1 k.2.2, ?_⟩
    intro k l hkl
    exact disjoint_map_edgeSet_of_forall_adj (hfdisj k.1 l.1 k.2.1 hkl l.2.2)

/-! ### Part 2: All But At Most Two Trees Are Stars (`erdos_743.variants.all_but_two_stars`) -/

private def equivComapIso {α β : Type*} (G : SimpleGraph α) (e : α ≃ β) :
    G ≃g G.comap e.symm where
  toEquiv := e
  map_rel_iff' := by
    intro a b
    simp [comap_adj]

private lemma star_embedding_of_finset {k M : ℕ} (hk : 2 ≤ k) (center : Fin M)
    (L : Finset (Fin M)) (hcenter : center ∉ L) (hcard : L.card = k - 1) :
    ∃ g : Fin k → Fin M, Function.Injective g ∧
      ∀ x y : Fin M, ((starGraph (⟨0, by omega⟩ : Fin k)).map g).Adj x y ↔
        (x = center ∧ y ∈ L) ∨ (y = center ∧ x ∈ L) := by
  classical
  have hcard' : Fintype.card L = k - 1 := by simp [hcard]
  let e : Fin (k - 1) ≃ L := (Fintype.equivFinOfCardEq hcard').symm
  let g : Fin k → Fin M := fun i =>
    if h : i.val = 0 then center else (e ⟨i.val - 1, by omega⟩).val
  have hginj : Function.Injective g := by
    intro a b hab
    simp only [g] at hab
    split_ifs at hab with ha hb hb
    · exact Fin.ext (by omega)
    · exact absurd (hab ▸ (e ⟨b.val - 1, by omega⟩).2) hcenter
    · exact absurd (hab.symm ▸ (e ⟨a.val - 1, by omega⟩).2) hcenter
    · have heq := congrArg Fin.val (e.injective (Subtype.ext hab))
      dsimp at heq
      exact Fin.ext (by omega)
  refine ⟨g, hginj, fun x y => ?_⟩
  constructor
  · intro h
    rw [map_adj'] at h
    obtain ⟨_, a, b, hab, rfl, rfl⟩ := h
    rw [starGraph_adj] at hab
    rcases hab.2 with rfl | rfl
    · have hb0 : b.val ≠ 0 := fun h0 => hab.1 (Fin.ext (by simp [h0]))
      left
      simp only [g, ↓reduceDIte, hb0]
      exact ⟨trivial, (e ⟨b.val - 1, by omega⟩).2⟩
    · have ha0 : a.val ≠ 0 := fun h0 => hab.1 (Fin.ext (by simp [h0]))
      right
      simp only [g, ↓reduceDIte, ha0]
      exact ⟨trivial, (e ⟨a.val - 1, by omega⟩).2⟩
  · rintro (⟨hx, hy⟩ | ⟨hy, hx⟩)
    · subst x
      let j : Fin (k - 1) := e.symm ⟨y, hy⟩
      let b : Fin k := ⟨j.val + 1, by omega⟩
      have hgb : g b = y := by
        simp only [g, b, show j.val + 1 ≠ 0 by omega, dite_false]
        have : (⟨j.val + 1 - 1, by omega⟩ : Fin (k - 1)) = j := Fin.ext rfl
        rw [this]
        exact congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)
      have hne : center ≠ y := fun h => hcenter (h ▸ hy)
      rw [map_adj']
      refine ⟨hne, ⟨0, by omega⟩, b, ?_, by simp [g], hgb⟩
      rw [starGraph_adj]
      exact ⟨fun h => by have := congrArg Fin.val h; dsimp [b] at this; omega, Or.inl rfl⟩
    · subst y
      let j : Fin (k - 1) := e.symm ⟨x, hx⟩
      let a : Fin k := ⟨j.val + 1, by omega⟩
      have hga : g a = x := by
        simp only [g, a, show j.val + 1 ≠ 0 by omega, dite_false]
        have : (⟨j.val + 1 - 1, by omega⟩ : Fin (k - 1)) = j := Fin.ext rfl
        rw [this]
        exact congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
      have hne : x ≠ center := fun h => hcenter (h ▸ hx)
      rw [map_adj']
      refine ⟨hne, a, ⟨0, by omega⟩, ?_, hga, by simp [g]⟩
      rw [starGraph_adj]
      exact ⟨fun h => by have := congrArg Fin.val h; dsimp [a] at this; omega, Or.inr rfl⟩

/-- Packing one arbitrary tree `A` on `Fin n` together with canonical stars `S_2, ..., S_{n-1}`
into `K_n`. -/
private lemma pack_one : ∀ n, 2 ≤ n → ∀ (A : SimpleGraph (Fin n)), A.IsTree →
    ∃ (fA : Fin n → Fin n) (fS : (k : ℕ) → Fin k → Fin n),
      Function.Injective fA ∧
      (∀ k, 2 ≤ k → k ≤ n - 1 → Function.Injective (fS k)) ∧
      (∀ k, (hk1 : 2 ≤ k) → k ≤ n - 1 → ∀ x y,
        (A.map fA).Adj x y → ¬ ((starGraph (⟨0, by omega⟩ : Fin k)).map (fS k)).Adj x y) ∧
      (∀ k l, (hk1 : 2 ≤ k) → (hkl : k < l) → l ≤ n - 1 → ∀ x y,
        ((starGraph (⟨0, by omega⟩ : Fin k)).map (fS k)).Adj x y →
        ¬ ((starGraph (⟨0, by omega⟩ : Fin l)).map (fS l)).Adj x y) := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro hn A hA
    rcases lt_or_ge n 2 with hn2 | hn2
    · have hn1 : n = 1 := by omega
      subst n
      refine ⟨id, fun _ _ => ⟨0, by omega⟩, Function.injective_id, ?_, ?_, ?_⟩
      · intro k hk1 hk2; omega
      · intro k hk1 hk2; omega
      · intro k l hk1 hkl hl2; omega
    · classical
      have : Nontrivial (Fin (n + 1)) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
      obtain ⟨u, hu⟩ := hA.exists_vert_degree_one_of_nontrivial
      obtain ⟨w, huw, hwuniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hu
      have hwu : w ≠ u := huw.ne.symm
      have hIndTree : (A.induce ({u}ᶜ : Set (Fin (n + 1)))).IsTree :=
        ⟨hA.connected.induce_compl_singleton_of_degree_eq_one hu, hA.isAcyclic.induce _⟩
      have hcard : Fintype.card ({u}ᶜ : Set (Fin (n + 1))) = n := by
        rw [Fintype.card_compl_set]; simp
      let e : ({u}ᶜ : Set (Fin (n + 1))) ≃ Fin n := Fintype.equivFinOfCardEq hcard
      let A' : SimpleGraph (Fin n) := (A.induce ({u}ᶜ : Set (Fin (n + 1)))).comap e.symm
      have hA' : A'.IsTree := (equivComapIso _ e).isTree_iff.mp hIndTree
      obtain ⟨fA', fS', hfA'inj, hfS'inj, hAS', hSS'⟩ := ih hn2 A' hA'
      let topV : Fin (n + 1) := ⟨n, by omega⟩
      let fA : Fin (n + 1) → Fin (n + 1) := fun x =>
        if hx : x = u then topV else Fin.castSucc (fA' (e ⟨x, hx⟩))
      let fw : Fin (n + 1) := Fin.castSucc (fA' (e ⟨w, hwu⟩))
      let L : Finset (Fin (n + 1)) := (Finset.univ.image Fin.castSucc).erase fw
      have hfwMem : fw ∈ Finset.univ.image Fin.castSucc :=
        Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have htopNotL : topV ∉ L := by
        intro hmem
        have h1 := Finset.mem_of_mem_erase hmem
        rw [Finset.mem_image] at h1
        obtain ⟨z, _, hz⟩ := h1
        have := congrArg Fin.val hz
        simp only [Fin.val_castSucc, topV] at this
        exact absurd this (Nat.ne_of_lt z.isLt)
      have hLcard : L.card = n - 1 := by
        rw [Finset.card_erase_of_mem hfwMem,
          Finset.card_image_of_injective _ (Fin.castSucc_injective _),
          Finset.card_univ, Fintype.card_fin]
      obtain ⟨gTop, hgTopInj, hgTopAdj⟩ := star_embedding_of_finset hn2 topV L htopNotL hLcard
      let fS : (k : ℕ) → Fin k → Fin (n + 1) := fun k =>
        if hk : k = n then hk ▸ gTop else Fin.castSucc ∘ fS' k
      have hfAinj : Function.Injective fA := by
        intro a b hab
        simp only [fA] at hab
        split_ifs at hab with ha hb hb
        · exact ha.trans hb.symm
        · have := congrArg Fin.val hab; simp [topV] at this; omega
        · have := congrArg Fin.val hab; simp [topV] at this; omega
        · exact congrArg Subtype.val (e.injective (hfA'inj (Fin.castSucc_injective _ hab)))
      have hfAedge : ∀ x y : Fin (n + 1), (A.map fA).Adj x y →
          (x ≠ topV ∧ y ≠ topV ∧ (A'.map (Fin.castSucc ∘ fA')).Adj x y) ∨
          (x = topV ∧ y = fw) ∨ (y = topV ∧ x = fw) := by
        intro x y hxy
        rw [map_adj'] at hxy
        obtain ⟨hne, a, b, hab, rfl, rfl⟩ := hxy
        by_cases ha : a = u
        · subst ha
          have hb : b = w := hwuniq b hab
          subst hb
          right; left
          simp [fA, hwu, fw]
        · by_cases hb : b = u
          · subst hb
            have ha' : a = w := hwuniq a hab.symm
            subst ha'
            right; right
            simp [fA, hwu, fw]
          · left
            simp only [fA, ha, hb, dite_false]
            refine ⟨?_, ?_, ?_⟩
            · intro h; have := congrArg Fin.val h; simp [topV] at this; omega
            · intro h; have := congrArg Fin.val h; simp [topV] at this; omega
            · rw [map_adj']
              refine ⟨?_, e ⟨a, ha⟩, e ⟨b, hb⟩, ?_, rfl, rfl⟩
              · simpa [fA, ha, hb] using hne
              · simp only [A', comap_adj, Equiv.symm_apply_apply]; exact hab
      refine ⟨fA, fS, hfAinj, ?_, ?_, ?_⟩
      · intro k hk1 hk2
        by_cases hkn : k = n
        · subst k; simpa [fS] using hgTopInj
        · simp only [fS, hkn, dite_false]
          exact (Fin.castSucc_injective _).comp (hfS'inj k hk1 (by omega))
      · intro k hk1 hk2 x y hx hy
        by_cases hkn : k = n
        · subst k
          simp only [fS, dite_true] at hy
          rw [hgTopAdj] at hy
          rcases hfAedge x y hx with ⟨hxt, hyt, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rcases hy with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · exact hxt rfl
            · exact hyt rfl
          · rcases hy with ⟨_, hmem⟩ | ⟨hEq, _⟩
            · exact (Finset.mem_erase.mp hmem).1 rfl
            · have := congrArg Fin.val hEq; simp [fw, topV] at this; omega
          · rcases hy with ⟨hEq, _⟩ | ⟨_, hmem⟩
            · have := congrArg Fin.val hEq; simp [fw, topV] at this; omega
            · exact (Finset.mem_erase.mp hmem).1 rfl
        · simp only [fS, hkn, dite_false] at hy
          rw [map_comp_adj_of_inj (Fin.castSucc_injective _)] at hy
          obtain ⟨x1, y1, rfl, rfl, hy'⟩ := hy
          rcases hfAedge _ _ hx with ⟨_, _, hxold⟩ | ⟨hEq, _⟩ | ⟨hEq, _⟩
          · rw [map_comp_adj_of_inj (Fin.castSucc_injective _)] at hxold
            obtain ⟨x2, y2, hx2, hy2, hx'⟩ := hxold
            have hx2' := Fin.castSucc_injective _ hx2
            have hy2' := Fin.castSucc_injective _ hy2
            subst hx2'; subst hy2'
            exact hAS' k hk1 (by omega) x2 y2 hx' hy'
          · have := congrArg Fin.val hEq; simp [topV] at this; omega
          · have := congrArg Fin.val hEq; simp [topV] at this; omega
      · intro k l hk1 hkl hl2 x y hx hy
        have hkn : k ≠ n := by omega
        simp only [fS, hkn, dite_false] at hx
        rw [map_comp_adj_of_inj (Fin.castSucc_injective _)] at hx
        obtain ⟨x1, y1, rfl, rfl, hx'⟩ := hx
        by_cases hln : l = n
        · subst l
          simp only [fS, dite_true] at hy
          rw [hgTopAdj] at hy
          rcases hy with ⟨hEq, _⟩ | ⟨hEq, _⟩ <;>
            (have := congrArg Fin.val hEq; simp [topV] at this; omega)
        · simp only [fS, hln, dite_false] at hy
          rw [map_comp_adj_of_inj (Fin.castSucc_injective _)] at hy
          obtain ⟨x2, y2, hx2, hy2, hy'⟩ := hy
          have hx2' := Fin.castSucc_injective _ hx2
          have hy2' := Fin.castSucc_injective _ hy2
          subst hx2'; subst hy2'
          exact hSS' k l hk1 hkl (by omega) x2 y2 hx' hy'

/-! ### Structural Tree Lemmas for `all_but_two_stars` -/

private lemma walk_length_one_adj {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) (h : w.length = 1) : G.Adj u v := by
  cases w with
  | nil => simp at h
  | cons hadj w' =>
    cases w' with
    | nil => exact hadj
    | cons _ _ => simp at h

private lemma walk_length_two_split {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) (hw : w.IsPath) (h : w.length = 2) :
    ∃ m : V, G.Adj u m ∧ G.Adj m v ∧ u ≠ v := by
  cases w with
  | nil => simp at h
  | cons h01 w1 =>
    cases w1 with
    | nil => simp at h
    | cons h12 w2 =>
      cases w2 with
      | cons _ _ => simp at h
      | nil =>
        have hnd := hw.support_nodup
        simp only [Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
          not_or] at hnd
        exact ⟨_, h01, h12, hnd.1.2.1⟩

private lemma walk_length_ge_two_split {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) (hw : w.IsPath) (h : 2 ≤ w.length) :
    ∃ u₁ u₂ : V, G.Adj u u₁ ∧ G.Adj u₁ u₂ ∧ u ≠ u₂ := by
  cases w with
  | nil => simp at h
  | cons h01 w1 =>
    cases w1 with
    | nil => simp at h
    | cons h12 w2 =>
      have hnd := hw.support_nodup
      simp only [Walk.support_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
      exact ⟨_, _, h01, h12, fun heq => hnd.1.2 (heq ▸ w2.start_mem_support)⟩

private lemma walk_length_ge_three_split {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) (hw : w.IsPath) (h : 3 ≤ w.length) :
    ∃ (v₁ v₂ v₃ : V) (p3 : G.Walk v₃ v) (h01 : G.Adj u v₁) (h12 : G.Adj v₁ v₂)
      (h23 : G.Adj v₂ v₃),
      (Walk.cons h01 (Walk.cons h12 (Walk.cons h23 p3))).IsPath ∧ w.length = p3.length + 3 := by
  cases w with
  | nil => simp at h
  | cons h01 w1 =>
    cases w1 with
    | nil => simp at h
    | cons h12 w2 =>
      cases w2 with
      | nil => simp at h
      | cons h23 p3 =>
        exact ⟨_, _, _, p3, h01, h12, h23, hw, by simp⟩

private lemma internal_mem_support_exists_two_adj {V : Type*} {G : SimpleGraph V}
    {a b x : V} {q : G.Walk a b} (hq : q.IsPath)
    (hx : x ∈ q.support) (hxa : x ≠ a) (hxb : x ≠ b) :
    ∃ u₁ u₂ : V, u₁ ∈ q.support ∧ u₂ ∈ q.support ∧ u₁ ≠ u₂ ∧ G.Adj x u₁ ∧ G.Adj x u₂ := by
  induction q with
  | nil =>
    simp at hx
    exact absurd hx hxa
  | @cons a c b hac q' ih =>
    have hnodup : (a :: q'.support).Nodup := hq.support_nodup
    rw [List.nodup_cons] at hnodup
    have hx' : x ∈ q'.support := by
      simp only [Walk.support_cons, List.mem_cons] at hx
      exact hx.resolve_left hxa
    by_cases hxc : x = c
    · subst hxc
      cases q' with
      | nil => exact absurd rfl hxb
      | @cons _ d _ hcd q'' =>
        refine ⟨a, d, ?_, ?_, ?_, hac.symm, hcd⟩
        · simp
        · simp
        · intro had
          subst had
          exact hnodup.1 (by simp)
    · obtain ⟨u₁, u₂, hu₁, hu₂, hne, h1, h2⟩ := ih hq.of_cons hx' hxc hxb
      exact ⟨u₁, u₂, List.mem_cons_of_mem _ hu₁, List.mem_cons_of_mem _ hu₂, hne, h1, h2⟩

private lemma reachable_induce_of_support_subset {V : Type*} {G : SimpleGraph V} {R : Set V}
    {u v : V} (q : G.Walk u v) (hq : ∀ x ∈ q.support, x ∈ R) :
    (G.induce R).Reachable ⟨u, hq u q.start_mem_support⟩ ⟨v, hq v q.end_mem_support⟩ := by
  induction q with
  | nil => exact Reachable.refl _
  | @cons u' v' w' huv q' ih =>
    have h1 : (G.induce R).Adj ⟨u', hq u' (by simp)⟩ ⟨v', hq v' (by simp)⟩ := huv
    exact h1.reachable.trans (ih (fun x hx => hq x (List.mem_cons_of_mem _ hx)))

/-- Every tree `A` on `Fin N` that is not a star has a vertex `v₁` and a neighbor `v₂` such that
every other neighbor of `v₁` is a leaf of `A`, `v₁` has at least one leaf neighbor, and removing
`v₁` together with its leaf neighbors leaves a tree on at least 2 vertices containing `v₂`. -/
private lemma exists_penultimate_star {N : ℕ} (A : SimpleGraph (Fin N)) [DecidableRel A.Adj]
    (hA : A.IsTree) (hns : ¬ ∃ c : Fin N, A = starGraph c) :
    ∃ (v₁ v₂ : Fin N),
      A.Adj v₁ v₂ ∧
      ((A.neighborFinset v₁).erase v₂).Nonempty ∧
      (∀ y ∈ (A.neighborFinset v₁).erase v₂, A.degree y = 1) ∧
      let R : Set (Fin N) := ({v₁} ∪ (((A.neighborFinset v₁).erase v₂ : Finset (Fin N)) : Set (Fin N)))ᶜ
      v₂ ∈ R ∧ (A.induce R).IsTree ∧ 2 ≤ Fintype.card R := by
  classical
  have hneN : Nonempty (Fin N) := hA.connected.nonempty
  let pathOf : ∀ a b : Fin N, A.Walk a b := fun a b => (hA.existsUnique_path a b).choose
  have hpathOf_isPath : ∀ a b : Fin N, (pathOf a b).IsPath :=
    fun a b => (hA.existsUnique_path a b).choose_spec.1
  have hpathOf_eq : ∀ {a b : Fin N} (w : A.Walk a b), w.IsPath → w = pathOf a b :=
    fun w hw => (hA.existsUnique_path _ _).choose_spec.2 w hw
  have hU : (Finset.univ : Finset (Fin N × Fin N)).Nonempty := by
    obtain ⟨x⟩ := hneN; exact ⟨(x, x), Finset.mem_univ _⟩
  obtain ⟨⟨a₀, b₀⟩, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun p : Fin N × Fin N => (pathOf p.1 p.2).length) hU
  let p := pathOf a₀ b₀
  have hp : p.IsPath := hpathOf_isPath a₀ b₀
  have hlen_le : ∀ {a b : Fin N} (w : A.Walk a b), w.IsPath → w.length ≤ p.length := by
    intro a b w hw
    rw [hpathOf_eq w hw]
    exact hmax (a, b) (Finset.mem_univ _)
  have hd3 : 3 ≤ p.length := by
    by_contra hlt
    push Not at hlt
    have hlt2 : p.length ≤ 2 := by omega
    rcases Nat.eq_zero_or_pos p.length with h0 | hpos
    · obtain ⟨c⟩ := hneN
      apply hns
      refine ⟨c, ?_⟩
      ext x y
      have hsub : ∀ u v : Fin N, u = v := by
        intro u v
        have hlen0 : (pathOf u v).length = 0 := by
          have := hlen_le (pathOf u v) (hpathOf_isPath u v); omega
        exact Walk.eq_of_length_eq_zero hlen0
      simp [hsub x y]
    · rcases lt_or_eq_of_le hlt2 with h1 | h2
      · obtain ⟨c⟩ := hneN
        apply hns
        refine ⟨c, eq_starGraph_of_isUniversal_of_cliqueFree_three ?_ hA.isAcyclic.cliqueFree_three⟩
        intro x hcx
        have hle1 : (pathOf c x).length ≤ 1 := by
          have := hlen_le (pathOf c x) (hpathOf_isPath c x); omega
        have hne0 : (pathOf c x).length ≠ 0 := fun h0 => hcx (Walk.eq_of_length_eq_zero h0)
        exact walk_length_one_adj (pathOf c x) (by omega)
      · obtain ⟨v₁, h01, h12, hv02⟩ := walk_length_two_split p hp h2
        apply hns
        refine ⟨v₁, eq_starGraph_of_isUniversal_of_cliqueFree_three ?_ hA.isAcyclic.cliqueFree_three⟩
        intro x hx
        have hne0 : (pathOf v₁ x).length ≠ 0 := fun h0 => hx (Walk.eq_of_length_eq_zero h0)
        by_cases hlen1 : (pathOf v₁ x).length = 1
        · exact walk_length_one_adj (pathOf v₁ x) hlen1
        · obtain ⟨u₁, u₂, hqu1, hqu2, hne_v1_u2⟩ :=
            walk_length_ge_two_split (pathOf v₁ x) (hpathOf_isPath v₁ x) (by omega)
          have hex : ∃ e : Fin N, A.Adj e v₁ ∧ e ≠ u₁ := by
            by_cases h : a₀ = u₁
            · exact ⟨b₀, h12.symm, fun h' => hv02 (h.trans h'.symm)⟩
            · exact ⟨a₀, h01, h⟩
          obtain ⟨e, hev1, heu1⟩ := hex
          let r : A.Walk e u₂ := Walk.cons hev1 (Walk.cons hqu1 (Walk.cons hqu2 Walk.nil))
          have hr : r.IsPath := by
            rw [hA.isAcyclic.isPath_iff_isChain]
            simp only [r, Walk.edges_cons, Walk.edges_nil, List.isChain_cons_cons,
              List.isChain_singleton, and_true]
            refine ⟨?_, ?_⟩
            · intro hsym
              rw [Sym2.eq_iff] at hsym
              rcases hsym with ⟨h0, _⟩ | ⟨h1, _⟩
              · exact hev1.ne h0
              · exact heu1 h1
            · intro hsym
              rw [Sym2.eq_iff] at hsym
              rcases hsym with ⟨h0, _⟩ | ⟨h1, _⟩
              · exact hqu1.ne h0
              · exact hne_v1_u2 h1
          have hle := hlen_le r hr
          simp [r] at hle
          omega
  obtain ⟨v₁, v₂, v₃, p3, h01, h12, h23, hp', hlen_p⟩ := walk_length_ge_three_split p hp hd3
  have hp1_isPath : (Walk.cons h12 (Walk.cons h23 p3)).IsPath := hp'.of_cons
  let L : Finset (Fin N) := (A.neighborFinset v₁).erase v₂
  have hv0_ne_v2 : a₀ ≠ v₂ := by
    have := hp'.support_nodup
    simp only [Walk.support_cons, List.nodup_cons, List.mem_cons, not_or] at this
    exact this.1.2.1
  have hLne : L.Nonempty :=
    ⟨a₀, Finset.mem_erase.mpr ⟨hv0_ne_v2, by rw [mem_neighborFinset]; exact h01.symm⟩⟩
  have hLdeg : ∀ y ∈ L, A.degree y = 1 := by
    intro y hy
    rw [Finset.mem_erase, mem_neighborFinset] at hy
    rw [degree_eq_one_iff_existsUnique_adj]
    refine ⟨v₁, hy.2.symm, fun z hyz => ?_⟩
    by_contra hzv1
    let r : A.Walk z b₀ :=
      Walk.cons hyz.symm (Walk.cons hy.2.symm (Walk.cons h12 (Walk.cons h23 p3)))
    have hr : r.IsPath := by
      rw [hA.isAcyclic.isPath_iff_isChain]
      have hch1 : (Walk.cons h12 (Walk.cons h23 p3)).edges.IsChain (· ≠ ·) :=
        (hA.isAcyclic.isPath_iff_isChain _).mp hp1_isPath
      simp only [r, Walk.edges_cons, List.isChain_cons_cons] at hch1 ⊢
      refine ⟨?_, ?_, hch1⟩
      · intro hsym
        rw [Sym2.eq_iff] at hsym
        rcases hsym with ⟨h0, _⟩ | ⟨h1, _⟩
        · exact hyz.ne.symm h0
        · exact hzv1 h1
      · intro hsym
        rw [Sym2.eq_iff] at hsym
        rcases hsym with ⟨h0, _⟩ | ⟨h1, _⟩
        · exact hy.2.ne.symm h0
        · exact hy.1 h1
    have hle := hlen_le r hr
    simp [r] at hle
    omega
  let R : Set (Fin N) := ({v₁} ∪ (L : Set (Fin N)))ᶜ
  have hv2R : v₂ ∈ R := by
    simp only [R, Set.mem_compl_iff, Set.mem_union, Set.mem_singleton_iff, Finset.mem_coe,
      L, Finset.mem_erase, not_or]
    exact ⟨h12.ne.symm, fun h => h.1 rfl⟩
  have hv3R : v₃ ∈ R := by
    have hv3_ne_v1 : v₃ ≠ v₁ := by
      have := hp1_isPath.support_nodup
      simp only [Walk.support_cons, List.nodup_cons, List.mem_cons, not_or] at this
      exact fun h => this.1.2 (h.symm ▸ p3.start_mem_support)
    have hv3_not_adj_v1 : ¬ A.Adj v₁ v₃ := by
      intro h13
      have h3 := hA.isAcyclic.cliqueFree_three {v₁, v₂, v₃}
      exact h3 (is3Clique_triple_iff.mpr ⟨h12, h13, h23⟩)
    simp only [R, Set.mem_compl_iff, Set.mem_union, Set.mem_singleton_iff, Finset.mem_coe,
      L, Finset.mem_erase, mem_neighborFinset, not_or]
    exact ⟨hv3_ne_v1, fun h => hv3_not_adj_v1 h.2⟩
  have hRcard : 2 ≤ Fintype.card R := by
    have hne : (⟨v₂, hv2R⟩ : R) ≠ ⟨v₃, hv3R⟩ := fun h => h23.ne (congrArg Subtype.val h)
    exact Nat.succ_le_of_lt (Fintype.one_lt_card_iff.mpr ⟨⟨v₂, hv2R⟩, ⟨v₃, hv3R⟩, hne⟩)
  have hRtree : (A.induce R).IsTree := by
    have : Nonempty R := ⟨⟨v₂, hv2R⟩⟩
    refine ⟨Connected.mk ?_, hA.isAcyclic.induce R⟩
    intro x y
    let q := pathOf x.1 y.1
    have hq : q.IsPath := hpathOf_isPath x.1 y.1
    have hqR : ∀ z ∈ q.support, z ∈ R := by
      intro z hz
      have hz_notL : ∀ u ∈ L, u ∉ q.support := by
        intro u hu huq
        have hux : u ≠ x.1 := fun h => x.2 (Or.inr (h ▸ hu))
        have huy : u ≠ y.1 := fun h => y.2 (Or.inr (h ▸ hu))
        obtain ⟨w₁, w₂, _, _, hne, h1, h2⟩ :=
          internal_mem_support_exists_two_adj hq huq hux huy
        obtain ⟨w₀, _, hw0uniq⟩ := degree_eq_one_iff_existsUnique_adj.mp (hLdeg u hu)
        exact hne ((hw0uniq w₁ h1).trans (hw0uniq w₂ h2).symm)
      simp only [R, Set.mem_compl_iff, Set.mem_union, Set.mem_singleton_iff, Finset.mem_coe,
        not_or]
      refine ⟨?_, fun hzL => hz_notL z hzL hz⟩
      intro hzv1
      subst z
      have hv1x : v₁ ≠ x.1 := fun h => x.2 (Or.inl h.symm)
      have hv1y : v₁ ≠ y.1 := fun h => y.2 (Or.inl h.symm)
      obtain ⟨w₁, w₂, hw₁, hw₂, hne, h1, h2⟩ :=
        internal_mem_support_exists_two_adj hq hz hv1x hv1y
      by_cases hw1v2 : w₁ = v₂
      · have hw2L : w₂ ∈ L := Finset.mem_erase.mpr
          ⟨fun h => hne (hw1v2.trans h.symm), by rw [mem_neighborFinset]; exact h2⟩
        exact hz_notL w₂ hw2L hw₂
      · have hw1L : w₁ ∈ L := Finset.mem_erase.mpr
          ⟨hw1v2, by rw [mem_neighborFinset]; exact h1⟩
        exact hz_notL w₁ hw1L hw₁
    exact reachable_induce_of_support_subset q hqR
  exact ⟨v₁, v₂, h12, hLne, hLdeg, hv2R, hRtree, hRcard⟩

/-- Peel `s` leaves from a tree `B` on `Fin m` (`s < m`), producing a relabeling `π : Fin m ≃ Fin m`
such that the first `m - s` vertices induce a tree and every vertex `i ≥ m - s` has a unique
neighbor `< i`. -/
private lemma peel_leaves {m : ℕ} (B : SimpleGraph (Fin m)) (hB : B.IsTree) :
    ∀ s, s < m →
      ∃ π : Fin m ≃ Fin m,
        ((B.comap π).induce {x : Fin m | x.val < m - s}).IsTree ∧
        (∀ i : Fin m, m - s ≤ i.val →
          ∃! j : Fin m, j.val < i.val ∧ (B.comap π).Adj i j) := by
  intro s
  induction s with
  | zero =>
    intro hm
    refine ⟨Equiv.refl _, ?_, ?_⟩
    · let e : {x : Fin m | x.val < m - 0} ≃ Fin m :=
        { toFun := Subtype.val
          invFun := fun x => ⟨x, by show x.val < m - 0; have := x.isLt; omega⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have hiso : (B.comap (Equiv.refl _)).induce {x : Fin m | x.val < m - 0} ≃g B :=
        { toEquiv := e
          map_rel_iff' := by intro a b; rfl }
      exact hiso.isTree_iff.mpr hB
    · intro i hi; omega
  | succ s ih =>
    intro hsm
    classical
    obtain ⟨π₀, hH, huniq₀⟩ := ih (by omega)
    let B₀ := B.comap π₀
    let Q₀ : Set (Fin m) := {x : Fin m | x.val < m - s}
    let H := B₀.induce Q₀
    have hQ₀card : Fintype.card Q₀ = m - s := by
      rw [Fintype.card_of_subtype ((Finset.univ : Finset (Fin m)).filter (fun x => x.val < m - s))
        (fun x => by simp [Q₀])]
      let f : Fin (m - s) → Fin m := fun x => ⟨x.val, by omega⟩
      have hfinj : Function.Injective f := fun a b h => Fin.ext (by simpa [f] using congrArg Fin.val h)
      have hsub : (Finset.univ : Finset (Fin m)).filter (fun x => x.val < m - s) =
          Finset.univ.image f := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
        constructor
        · intro hx; exact ⟨⟨x.val, hx⟩, rfl⟩
        · rintro ⟨a, rfl⟩; exact a.isLt
      rw [hsub, Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
    have : Nontrivial Q₀ := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨u, hu⟩ := hH.exists_vert_degree_one_of_nontrivial
    obtain ⟨w, huw, hwuniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hu
    let lastV : Fin m := ⟨m - s - 1, by omega⟩
    let τ : Fin m ≃ Fin m := Equiv.swap u.1 lastV
    have hu_lt : u.1.val < m - s := u.2
    have hτ_lt : ∀ x : Fin m, x.val < m - s → (τ x).val < m - s := by
      intro x hx
      by_cases h1 : x = u.1
      · rw [h1, Equiv.swap_apply_left]; dsimp [lastV]; omega
      · by_cases h2 : x = lastV
        · rw [h2, Equiv.swap_apply_right]; exact hu_lt
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hx
    have hτ_ge : ∀ x : Fin m, m - s ≤ x.val → τ x = x := by
      intro x hx
      apply Equiv.swap_apply_of_ne_of_ne
      · intro h; rw [← h] at hu_lt; omega
      · intro h; have := congrArg Fin.val h; dsimp [lastV] at this; omega
    let π : Fin m ≃ Fin m := τ.trans π₀
    have hBπ_adj : ∀ x y : Fin m, (B.comap π).Adj x y ↔ B₀.Adj (τ x) (τ y) := by
      intro x y; rfl
    refine ⟨π, ?_, ?_⟩
    · have hH' : (H.induce ({u}ᶜ : Set Q₀)).IsTree :=
        ⟨hH.connected.induce_compl_singleton_of_degree_eq_one hu, hH.isAcyclic.induce _⟩
      let e : {x : Fin m | x.val < m - (s + 1)} ≃ ({u}ᶜ : Set Q₀) :=
        { toFun := fun x =>
            ⟨⟨τ x.1, hτ_lt x.1 (by have hx : x.1.val < m - (s + 1) := x.2; omega)⟩, by
              intro heq
              have hval : τ x.1 = u.1 := congrArg Subtype.val heq
              have hxlast : x.1 = lastV := by
                have := congrArg τ hval
                simpa [τ] using this
              have hxlt : x.1.val < m - (s + 1) := x.2
              rw [hxlast] at hxlt; dsimp [lastV] at hxlt; omega⟩
          invFun := fun y =>
            ⟨τ y.1.1, by
              have hlt : (τ y.1.1).val < m - s := hτ_lt y.1.1 y.1.2
              have hne : τ y.1.1 ≠ lastV := by
                intro heq
                have : y.1.1 = u.1 := by simpa [τ] using congrArg τ heq
                exact y.2 (Subtype.ext this)
              have hneVal : (τ y.1.1).val ≠ m - s - 1 := fun h => hne (Fin.ext h)
              change (τ y.1.1).val < m - (s + 1)
              omega⟩
          left_inv := fun x => Subtype.ext (Equiv.swap_apply_self u.1 lastV x.1)
          right_inv := fun y => Subtype.ext (Subtype.ext (Equiv.swap_apply_self u.1 lastV y.1.1)) }
      have hiso : (B.comap π).induce {x : Fin m | x.val < m - (s + 1)} ≃g H.induce ({u}ᶜ : Set Q₀) :=
        { toEquiv := e
          map_rel_iff' := by intro a b; rfl }
      exact hiso.isTree_iff.mpr hH'
    · intro i hi
      by_cases hilast : i.val = m - s - 1
      · have hi_eq : i = lastV := Fin.ext hilast
        subst i
        have hτw_lt : (τ w.1).val < m - s - 1 := by
          have h1 : (τ w.1).val < m - s := hτ_lt w.1 w.2
          have h2 : τ w.1 ≠ lastV := by
            intro heq
            have : w.1 = u.1 := by simpa [τ] using congrArg τ heq
            exact huw.ne.symm (Subtype.ext this)
          have h3 : (τ w.1).val ≠ m - s - 1 := fun h => h2 (Fin.ext h)
          omega
        refine ⟨τ w.1, ⟨hτw_lt, ?_⟩, ?_⟩
        · rw [hBπ_adj, Equiv.swap_apply_right, Equiv.swap_apply_self]
          exact huw
        · intro j ⟨hjlt, hjadj⟩
          rw [hBπ_adj, Equiv.swap_apply_right] at hjadj
          have hτj_lt : (τ j).val < m - s := hτ_lt j (by omega)
          have hτj_eq : (⟨τ j, hτj_lt⟩ : Q₀) = w := hwuniq ⟨τ j, hτj_lt⟩ hjadj
          have hτj_val : τ j = w.1 := congrArg Subtype.val hτj_eq
          have := congrArg τ hτj_val
          simpa [τ] using this
      · have hige : m - s ≤ i.val := by omega
        obtain ⟨j₀, ⟨hj₀lt, hj₀adj⟩, hj₀uniq⟩ := huniq₀ i hige
        have hτj₀_lt : (τ j₀).val < i.val := by
          by_cases hlt : j₀.val < m - s
          · have := hτ_lt j₀ hlt; omega
          · rw [hτ_ge j₀ (by omega)]; exact hj₀lt
        refine ⟨τ j₀, ⟨hτj₀_lt, ?_⟩, ?_⟩
        · rw [hBπ_adj, hτ_ge i hige, Equiv.swap_apply_self]
          exact hj₀adj
        · intro j ⟨hjlt, hjadj⟩
          rw [hBπ_adj, hτ_ge i hige] at hjadj
          have hτj_lt : (τ j).val < i.val := by
            by_cases hlt : j.val < m - s
            · have := hτ_lt j hlt; omega
            · rw [hτ_ge j (by omega)]; exact hjlt
          have hτj_eq : τ j = j₀ := hj₀uniq (τ j) ⟨hτj_lt, hjadj⟩
          have := congrArg τ hτj_eq
          simpa [τ] using this

private lemma map_comp_equiv_symm_adj {α β γ : Type*} (G : SimpleGraph α) (π : β ≃ α)
    (g : β → γ) (x y : γ) :
    (G.map (g ∘ π.symm)).Adj x y ↔ ((G.comap π).map g).Adj x y := by
  simp only [map_adj', comap_adj, Function.comp_apply]
  constructor
  · rintro ⟨hne, a, b, hab, rfl, rfl⟩
    refine ⟨hne, π.symm a, π.symm b, ?_, rfl, rfl⟩
    simpa using hab
  · rintro ⟨hne, a, b, hab, rfl, rfl⟩
    refine ⟨hne, π a, π b, hab, by simp, by simp⟩

private lemma pack_two_high_star {m k t : ℕ} (hk2 : 2 ≤ k) (ht1 : k < t) (ht2 : t ≤ m - 1)
    (p parV : Fin (m + 1)) (hp : p.val = k + 1) (hpar_lt : parV.val < t + 1) (hpar_ne : parV ≠ p) :
    ∃ g : Fin t → Fin (m + 1), Function.Injective g ∧
      ∀ x y : Fin (m + 1), ((starGraph (⟨0, by omega⟩ : Fin t)).map g).Adj x y ↔
        (x = ⟨t + 1, by omega⟩ ∧ y.val < t + 1 ∧ y ≠ p ∧ y ≠ parV) ∨
        (y = ⟨t + 1, by omega⟩ ∧ x.val < t + 1 ∧ x ≠ p ∧ x ≠ parV) := by
  classical
  let qt : Fin (m + 1) := ⟨t + 1, by omega⟩
  let baseSet : Finset (Fin (m + 1)) :=
    Finset.univ.filter (fun x : Fin (m + 1) => x.val < t + 1)
  let Lt : Finset (Fin (m + 1)) := (baseSet.erase p).erase parV
  have hbaseCard : baseSet.card = t + 1 := by
    let emb : Fin (t + 1) → Fin (m + 1) := fun x => ⟨x.val, by omega⟩
    have hembinj : Function.Injective emb := fun a b h =>
      Fin.ext (by simpa [emb] using congrArg Fin.val h)
    have heq : baseSet = Finset.univ.image emb := by
      ext x; simp only [baseSet, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image, emb]
      constructor
      · intro hx; exact ⟨⟨x.val, hx⟩, rfl⟩
      · rintro ⟨a, rfl⟩; exact a.isLt
    rw [heq, Finset.card_image_of_injective _ hembinj, Finset.card_univ, Fintype.card_fin]
  have hpMem : p ∈ baseSet := by simp only [baseSet, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hparMem : parV ∈ baseSet.erase p :=
    Finset.mem_erase.mpr ⟨hpar_ne, by simp only [baseSet, Finset.mem_filter, Finset.mem_univ, true_and]; exact hpar_lt⟩
  have hqtNotLt : qt ∉ Lt := by
    intro hmem
    have h1 := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hmem)
    simp only [baseSet, Finset.mem_filter, Finset.mem_univ, true_and, qt] at h1
    omega
  have hLtcard : Lt.card = t - 1 := by
    rw [Finset.card_erase_of_mem hparMem, Finset.card_erase_of_mem hpMem, hbaseCard]
    omega
  obtain ⟨g, hginj, hgadj⟩ := star_embedding_of_finset (by omega) qt Lt hqtNotLt hLtcard
  refine ⟨g, hginj, fun x y => ?_⟩
  rw [hgadj]
  have hmemLt : ∀ z : Fin (m + 1), z ∈ Lt ↔ z.val < t + 1 ∧ z ≠ p ∧ z ≠ parV := by
    intro z
    simp only [Lt, baseSet, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h3, h2, h1⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h3, h2, h1⟩
  simp only [hmemLt, qt]

/-- Packing two arbitrary trees `A` (order `m + 1`) and `B` (order `m`) together with
canonical stars `S_2, ..., S_{m-1}` into `K_{m+1}` (`m ≥ 2`). -/
private lemma pack_two : ∀ m, 2 ≤ m →
    ∀ (A : SimpleGraph (Fin (m + 1))) (B : SimpleGraph (Fin m)),
      A.IsTree → B.IsTree →
      ∃ (fA : Fin (m + 1) → Fin (m + 1)) (fB : Fin m → Fin (m + 1))
        (fS : (k : ℕ) → Fin k → Fin (m + 1)),
        Function.Injective fA ∧
        Function.Injective fB ∧
        (∀ k, 2 ≤ k → k ≤ m - 1 → Function.Injective (fS k)) ∧
        (∀ x y, (A.map fA).Adj x y → ¬ (B.map fB).Adj x y) ∧
        (∀ k, (hk1 : 2 ≤ k) → k ≤ m - 1 → ∀ x y,
          (A.map fA).Adj x y → ¬ ((starGraph (⟨0, by omega⟩ : Fin k)).map (fS k)).Adj x y) ∧
        (∀ k, (hk1 : 2 ≤ k) → k ≤ m - 1 → ∀ x y,
          (B.map fB).Adj x y → ¬ ((starGraph (⟨0, by omega⟩ : Fin k)).map (fS k)).Adj x y) ∧
        (∀ k l, (hk1 : 2 ≤ k) → (hkl : k < l) → l ≤ m - 1 → ∀ x y,
          ((starGraph (⟨0, by omega⟩ : Fin k)).map (fS k)).Adj x y →
          ¬ ((starGraph (⟨0, by omega⟩ : Fin l)).map (fS l)).Adj x y) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm A B hA hB
    classical
    by_cases hstar : ∃ c : Fin (m + 1), A = starGraph c
    · obtain ⟨c, rfl⟩ := hstar
      obtain ⟨fB', fS', hfB'inj, hfS'inj, hBS', hSS'⟩ := pack_one m hm B hB
      let topV : Fin (m + 1) := ⟨m, by omega⟩
      have hcardC : Fintype.card ({c}ᶜ : Set (Fin (m + 1))) = m := by
        rw [Fintype.card_compl_set]; simp
      let eC : ({c}ᶜ : Set (Fin (m + 1))) ≃ Fin m := Fintype.equivFinOfCardEq hcardC
      let fA : Fin (m + 1) → Fin (m + 1) := fun x =>
        if hx : x = c then topV else Fin.castSucc (eC ⟨x, hx⟩)
      have hfAinj : Function.Injective fA := by
        intro a b hab
        simp only [fA] at hab
        split_ifs at hab with ha hb hb
        · exact ha.trans hb.symm
        · have := congrArg Fin.val hab; simp [topV] at this; omega
        · have := congrArg Fin.val hab; simp [topV] at this; omega
        · exact congrArg Subtype.val (eC.injective (Fin.castSucc_injective _ hab))
      have hfA_top : ∀ x y, ((starGraph c).map fA).Adj x y → x = topV ∨ y = topV := by
        intro x y hxy
        rw [map_adj'] at hxy
        obtain ⟨_, a, b, hab, rfl, rfl⟩ := hxy
        rw [starGraph_adj] at hab
        rcases hab.2 with rfl | rfl
        · left; simp [fA]
        · right; simp [fA]
      refine ⟨fA, Fin.castSucc ∘ fB', fun k => Fin.castSucc ∘ fS' k,
        hfAinj, (Fin.castSucc_injective _).comp hfB'inj,
        fun k hk1 hk2 => (Fin.castSucc_injective _).comp (hfS'inj k hk1 hk2), ?_, ?_, ?_, ?_⟩
      · intro x y hx hy
        rw [map_comp_adj_of_inj (Fin.castSucc_injective _)] at hy
        obtain ⟨x1, y1, rfl, rfl, _⟩ := hy
        rcases hfA_top _ _ hx with h | h <;>
          (have := congrArg Fin.val h; simp [topV] at this; omega)
      · intro k hk1 hk2 x y hx hy
        rw [map_comp_adj_of_inj (Fin.castSucc_injective _)] at hy
        obtain ⟨x1, y1, rfl, rfl, _⟩ := hy
        rcases hfA_top _ _ hx with h | h <;>
          (have := congrArg Fin.val h; simp [topV] at this; omega)
      · intro k hk1 hk2 x y hx hy
        rw [map_comp_adj_of_inj (Fin.castSucc_injective _)] at hx hy
        obtain ⟨x1, y1, rfl, rfl, hx'⟩ := hx
        obtain ⟨x2, y2, hx2, hy2, hy'⟩ := hy
        have hx2' := Fin.castSucc_injective _ hx2
        have hy2' := Fin.castSucc_injective _ hy2
        subst hx2'; subst hy2'
        exact hBS' k hk1 hk2 x2 y2 hx' hy'
      · intro k l hk1 hkl hl2 x y hx hy
        rw [map_comp_adj_of_inj (Fin.castSucc_injective _)] at hx hy
        obtain ⟨x1, y1, rfl, rfl, hx'⟩ := hx
        obtain ⟨x2, y2, hx2, hy2, hy'⟩ := hy
        have hx2' := Fin.castSucc_injective _ hx2
        have hy2' := Fin.castSucc_injective _ hy2
        subst hx2'; subst hy2'
        exact hSS' k l hk1 hkl hl2 x2 y2 hx' hy'
    · obtain ⟨v₁, v₂, h12, hLne, hLdeg, hv2R, hRtree, hRcard⟩ :=
        exists_penultimate_star A hA hstar
      let L : Finset (Fin (m + 1)) := (A.neighborFinset v₁).erase v₂
      let r : ℕ := L.card
      have hr1 : 1 ≤ r := Finset.one_le_card.mpr hLne
      let R : Set (Fin (m + 1)) := ({v₁} ∪ (L : Set (Fin (m + 1))))ᶜ
      let k : ℕ := Fintype.card R
      have hv1NotL : v₁ ∉ L := by
        intro hmem
        have hadj := Finset.mem_of_mem_erase hmem
        rw [mem_neighborFinset] at hadj
        exact A.loopless.irrefl v₁ hadj
      have hkr : k + r = m := by
        have hsum : k + (insert v₁ L).card = m + 1 := by
          change Fintype.card R + (insert v₁ L).card = m + 1
          rw [Fintype.card_of_subtype (Finset.univ \ insert v₁ L) (fun x => by simp [R]),
            Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ,
            Fintype.card_fin]
        rw [Finset.card_insert_of_notMem hv1NotL] at hsum
        omega
      have hk2 : 2 ≤ k := hRcard
      have hkm : k < m := by omega
      let eR : R ≃ Fin k := Fintype.equivFinOfCardEq rfl
      let A' : SimpleGraph (Fin k) := (A.induce R).comap eR.symm
      have hA' : A'.IsTree := (equivComapIso _ eR).isTree_iff.mp hRtree
      let eL : Fin r ≃ L := (Fintype.equivFinOfCardEq (by simp [r])).symm
      obtain ⟨π, hB'ind, hBuniq⟩ := peel_leaves B hB (r - 1) (by omega)
      have hms : m - (r - 1) = k + 1 := by omega
      rw [hms] at hB'ind hBuniq
      let Bπ : SimpleGraph (Fin m) := B.comap π
      let Q : Set (Fin m) := {x : Fin m | x.val < k + 1}
      let eQ : Q ≃ Fin (k + 1) :=
        { toFun := fun x => ⟨x.1.val, x.2⟩
          invFun := fun y => ⟨⟨y.val, by omega⟩, y.isLt⟩
          left_inv := fun _ => Subtype.ext (Fin.ext rfl)
          right_inv := fun _ => Fin.ext rfl }
      let B' : SimpleGraph (Fin (k + 1)) := (Bπ.induce Q).comap eQ.symm
      have hB' : B'.IsTree := (equivComapIso _ eQ).isTree_iff.mp hB'ind
      obtain ⟨fB', fA', fS', hfB'inj, hfA'inj, hfS'inj, hB'A', hB'S', hA'S', hS'S'⟩ :=
        ih k hkm hk2 B' A' hB' hA'
      have hzEx : ∃ z : Fin (k + 1), z ∉ Finset.univ.image fA' := by
        have hlt : (Finset.univ.image fA').card < (Finset.univ : Finset (Fin (k + 1))).card := by
          calc (Finset.univ.image fA').card
              ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
            _ = k := Fintype.card_fin k
            _ < k + 1 := by omega
            _ = (Finset.univ : Finset (Fin (k + 1))).card := (Fintype.card_fin (k + 1)).symm
        obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        exact ⟨z, hz⟩
      obtain ⟨zStar, hzStar⟩ := hzEx
      have hzNotRange : ∀ a : Fin k, fA' a ≠ zStar := fun a h =>
        hzStar (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
      let ι : Fin (k + 1) → Fin (m + 1) := fun x => ⟨x.val, by omega⟩
      have hιinj : Function.Injective ι := fun a b h => Fin.ext (by simpa [ι] using congrArg Fin.val h)
      let p : Fin (m + 1) := ⟨k + 1, by omega⟩
      have hmemL : ∀ a : Fin (m + 1), a ∉ R → a ≠ v₁ → a ∈ L := by
        intro a haR hav1
        simp only [R, Set.mem_compl_iff, Set.mem_union, Set.mem_singleton_iff, Finset.mem_coe,
          not_not] at haR
        exact haR.resolve_left hav1
      let fA : Fin (m + 1) → Fin (m + 1) := fun a =>
        if haR : a ∈ R then ι (fA' (eR ⟨a, haR⟩))
        else if hav1 : a = v₁ then p
        else
          let idx := (eL.symm ⟨a, hmemL a haR hav1⟩).val
          if idx = 0 then ι zStar
          else ⟨k + 1 + idx, by omega⟩
      let fBπ : Fin m → Fin (m + 1) := fun i =>
        if hi : i.val < k + 1 then ι (fB' ⟨i.val, hi⟩)
        else ⟨i.val + 1, by omega⟩
      let fB : Fin m → Fin (m + 1) := fBπ ∘ π.symm
      have hfBπ_ne_p : ∀ i : Fin m, fBπ i ≠ p := by
        intro i h
        simp only [fBπ] at h
        split_ifs at h with hi
        · have := congrArg Fin.val h; simp [ι, p] at this; omega
        · have := congrArg Fin.val h; simp [p] at this; omega
      have hfBπ_lt : ∀ i j : Fin m, k + 1 ≤ i.val → j.val < i.val →
          (fBπ j).val < i.val + 1 := by
        intro i j hi hji
        simp only [fBπ]
        split_ifs with hj
        · dsimp [ι]; omega
        · dsimp; omega
      let par : ∀ i : Fin m, k + 1 ≤ i.val → Fin m :=
        fun i hi => (hBuniq i hi).choose
      have hpar_spec : ∀ (i : Fin m) (hi : k + 1 ≤ i.val),
          (par i hi).val < i.val ∧ Bπ.Adj i (par i hi) :=
        fun i hi => (hBuniq i hi).choose_spec.1
      have hpar_uniq : ∀ (i : Fin m) (hi : k + 1 ≤ i.val) (j : Fin m),
          j.val < i.val → Bπ.Adj i j → j = par i hi :=
        fun i hi j hjlt hjadj => (hBuniq i hi).choose_spec.2 j ⟨hjlt, hjadj⟩
      have hpar_congr : ∀ {i₁ i₂ : Fin m} (h1 : k + 1 ≤ i₁.val) (h2 : k + 1 ≤ i₂.val),
          i₁ = i₂ → par i₁ h1 = par i₂ h2 := by
        intro i₁ i₂ h1 h2 heq; subst heq; rfl
      let fv2 : Fin (m + 1) := ι (fA' (eR ⟨v₂, hv2R⟩))
      let Lk : Finset (Fin (m + 1)) :=
        ((Finset.univ.image ι).erase (ι zStar)).erase fv2
      have hpNotLk : p ∉ Lk := by
        intro hmem
        have h1 := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hmem)
        rw [Finset.mem_image] at h1
        obtain ⟨z, _, hz⟩ := h1
        have := congrArg Fin.val hz; simp [ι, p] at this; omega
      have hLkcard : Lk.card = k - 1 := by
        have hfv2_ne_z : fv2 ≠ ι zStar := fun h => hzNotRange _ (hιinj h)
        have hzMem : ι zStar ∈ Finset.univ.image ι :=
          Finset.mem_image_of_mem _ (Finset.mem_univ _)
        have hfv2Mem : fv2 ∈ (Finset.univ.image ι).erase (ι zStar) :=
          Finset.mem_erase.mpr ⟨hfv2_ne_z, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
        rw [Finset.card_erase_of_mem hfv2Mem, Finset.card_erase_of_mem hzMem,
          Finset.card_image_of_injective _ hιinj, Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨gk, hgkInj, hgkAdj⟩ := star_embedding_of_finset hk2 p Lk hpNotLk hLkcard
      have hgHigh_ex : ∀ t : ℕ, (ht : k < t ∧ t ≤ m - 1) →
          ∃ g : Fin t → Fin (m + 1), Function.Injective g ∧
            ∀ x y : Fin (m + 1), ((starGraph (⟨0, by omega⟩ : Fin t)).map g).Adj x y ↔
              (x = ⟨t + 1, by omega⟩ ∧ y.val < t + 1 ∧ y ≠ p ∧
                y ≠ fBπ (par ⟨t, by omega⟩ (by dsimp; omega))) ∨
              (y = ⟨t + 1, by omega⟩ ∧ x.val < t + 1 ∧ x ≠ p ∧
                x ≠ fBπ (par ⟨t, by omega⟩ (by dsimp; omega))) := by
        intro t ht
        exact pack_two_high_star hk2 ht.1 ht.2 p (fBπ (par ⟨t, by omega⟩ (by dsimp; omega))) rfl
          (hfBπ_lt ⟨t, by omega⟩ (par ⟨t, by omega⟩ (by dsimp; omega)) (by dsimp; omega)
            (hpar_spec ⟨t, by omega⟩ (by dsimp; omega)).1)
          (hfBπ_ne_p _)
      let fS : (t : ℕ) → Fin t → Fin (m + 1) := fun t =>
        if hlt : t < k then ι ∘ fS' t
        else if heq : t = k then heq ▸ gk
        else if hhi : k < t ∧ t ≤ m - 1 then (hgHigh_ex t hhi).choose
        else fun _ => p
      have hfA_R : ∀ a (ha : a ∈ R), fA a = ι (fA' (eR ⟨a, ha⟩)) := fun a ha => by
        simp only [fA, ha, dite_true]
      have hfA_v1 : fA v₁ = p := by
        have hv1R : v₁ ∉ R := by simp [R]
        simp only [fA, hv1R, dite_false, dite_true]
      have hfA_L : ∀ a (haR : a ∉ R) (hav1 : a ≠ v₁),
          fA a = if (eL.symm ⟨a, hmemL a haR hav1⟩).val = 0 then ι zStar
                 else ⟨k + 1 + (eL.symm ⟨a, hmemL a haR hav1⟩).val, by omega⟩ := fun a haR hav1 => by
        simp only [fA, haR, hav1, dite_false]
      have hfAinj : Function.Injective fA := by
        intro a b hab
        by_cases haR : a ∈ R <;> by_cases hbR : b ∈ R
        · rw [hfA_R a haR, hfA_R b hbR] at hab
          exact congrArg Subtype.val (eR.injective (hfA'inj (hιinj hab)))
        · rw [hfA_R a haR] at hab
          by_cases hbv1 : b = v₁
          · rw [hbv1, hfA_v1] at hab
            have := congrArg Fin.val hab; dsimp [ι, p] at this; omega
          · rw [hfA_L b hbR hbv1] at hab
            by_cases hb0 : (eL.symm ⟨b, hmemL b hbR hbv1⟩).val = 0
            · simp only [hb0, ↓reduceIte] at hab
              exact absurd (hιinj hab) (hzNotRange _)
            · simp only [hb0, ↓reduceIte] at hab
              have := congrArg Fin.val hab; dsimp [ι] at this; omega
        · rw [hfA_R b hbR] at hab
          by_cases hav1 : a = v₁
          · rw [hav1, hfA_v1] at hab
            have := congrArg Fin.val hab; dsimp [ι, p] at this; omega
          · rw [hfA_L a haR hav1] at hab
            by_cases ha0 : (eL.symm ⟨a, hmemL a haR hav1⟩).val = 0
            · simp only [ha0, ↓reduceIte] at hab
              exact absurd (hιinj hab).symm (hzNotRange _)
            · simp only [ha0, ↓reduceIte] at hab
              have := congrArg Fin.val hab; dsimp [ι] at this; omega
        · by_cases hav1 : a = v₁ <;> by_cases hbv1 : b = v₁
          · exact hav1.trans hbv1.symm
          · rw [hav1, hfA_v1, hfA_L b hbR hbv1] at hab
            by_cases hb0 : (eL.symm ⟨b, hmemL b hbR hbv1⟩).val = 0
            · simp only [hb0, ↓reduceIte] at hab
              have := congrArg Fin.val hab; dsimp [ι, p] at this; omega
            · simp only [hb0, ↓reduceIte] at hab
              have := congrArg Fin.val hab; dsimp [p] at this; omega
          · rw [hbv1, hfA_v1, hfA_L a haR hav1] at hab
            by_cases ha0 : (eL.symm ⟨a, hmemL a haR hav1⟩).val = 0
            · simp only [ha0, ↓reduceIte] at hab
              have := congrArg Fin.val hab; dsimp [ι, p] at this; omega
            · simp only [ha0, ↓reduceIte] at hab
              have := congrArg Fin.val hab; dsimp [p] at this; omega
          · rw [hfA_L a haR hav1, hfA_L b hbR hbv1] at hab
            by_cases ha0 : (eL.symm ⟨a, hmemL a haR hav1⟩).val = 0 <;>
            by_cases hb0 : (eL.symm ⟨b, hmemL b hbR hbv1⟩).val = 0
            · exact congrArg Subtype.val (eL.symm.injective (Fin.ext (ha0.trans hb0.symm)))
            · simp only [ha0, hb0, ↓reduceIte] at hab
              have := congrArg Fin.val hab; dsimp [ι] at this; omega
            · simp only [ha0, hb0, ↓reduceIte] at hab
              have := congrArg Fin.val hab; dsimp [ι] at this; omega
            · simp only [ha0, hb0, ↓reduceIte] at hab
              have hval := congrArg Fin.val hab; dsimp at hval
              have heq_idx : eL.symm ⟨a, hmemL a haR hav1⟩ = eL.symm ⟨b, hmemL b hbR hbv1⟩ :=
                Fin.ext (by omega)
              exact congrArg Subtype.val (eL.symm.injective heq_idx)
      have hfBπinj : Function.Injective fBπ := by
        intro a b hab
        simp only [fBπ] at hab
        split_ifs at hab with ha hb hb
        · have := congrArg Fin.val (hfB'inj (hιinj hab))
          exact Fin.ext this
        · have := congrArg Fin.val hab; simp [ι] at this; omega
        · have := congrArg Fin.val hab; simp [ι] at this; omega
        · have := congrArg Fin.val hab; dsimp at this; exact Fin.ext (by omega)
      have hfBinj : Function.Injective fB := hfBπinj.comp π.symm.injective
      have hfA_edge : ∀ x y : Fin (m + 1), x.val < y.val → (A.map fA).Adj x y →
          (y.val < k + 1 ∧ (A'.map (ι ∘ fA')).Adj x y) ∨
          (y = p ∧ (x = ι zStar ∨ x = fv2)) ∨
          (k + 1 < y.val ∧ x = p) := by
        intro x y hxy hadj
        rw [map_adj'] at hadj
        obtain ⟨hne, a, b, hab, rfl, rfl⟩ := hadj
        have hLadj : ∀ u ∈ L, ∀ w, A.Adj u w → w = v₁ := by
          intro u hu w huw
          obtain ⟨w₀, _, hw₀u⟩ := degree_eq_one_iff_existsUnique_adj.mp (hLdeg u hu)
          have hu1 : A.Adj u v₁ := by
            have h1 := Finset.mem_of_mem_erase hu
            rw [mem_neighborFinset] at h1
            exact h1.symm
          exact (hw₀u w huw).trans (hw₀u v₁ hu1).symm
        have hv1Radj : ∀ w ∈ R, A.Adj v₁ w → w = v₂ := by
          intro w hwR h1w
          by_contra hwne
          have hwL : w ∈ L := Finset.mem_erase.mpr ⟨hwne, by rw [mem_neighborFinset]; exact h1w⟩
          exact hwR (Or.inr hwL)
        by_cases haR : a ∈ R
        · by_cases hbR : b ∈ R
          · left
            refine ⟨?_, ?_⟩
            · rw [hfA_R b hbR]; exact (fA' _).isLt
            · rw [hfA_R a haR, hfA_R b hbR, map_adj']
              refine ⟨by rwa [hfA_R a haR, hfA_R b hbR] at hne, eR ⟨a, haR⟩, eR ⟨b, hbR⟩, ?_, rfl, rfl⟩
              simp only [A', comap_adj, Equiv.symm_apply_apply]; exact hab
          · by_cases hbv1 : b = v₁
            · subst b
              have ha2 : a = v₂ := hv1Radj a haR hab.symm
              subst a
              right; left
              exact ⟨hfA_v1, Or.inr (by rw [hfA_R v₂ haR])⟩
            · exact absurd (hLadj b (hmemL b hbR hbv1) a hab.symm)
                (fun h => haR (Or.inl h))
        · by_cases hav1 : a = v₁
          · subst a
            by_cases hbR : b ∈ R
            · have hb2 : b = v₂ := hv1Radj b hbR hab
              subst b
              exfalso
              rw [hfA_v1, hfA_R v₂ hbR] at hxy
              have := (fA' (eR ⟨v₂, hbR⟩)).isLt
              dsimp [p, ι] at hxy; omega
            · have hbv1 : b ≠ v₁ := hab.ne.symm
              have hbL : b ∈ L := hmemL b hbR hbv1
              by_cases hb0 : (eL.symm ⟨b, hbL⟩).val = 0
              · exfalso
                rw [hfA_v1, hfA_L b hbR hbv1] at hxy
                simp only [hb0, ↓reduceIte] at hxy
                have := zStar.isLt
                dsimp [p, ι] at hxy; omega
              · right; right
                rw [hfA_v1, hfA_L b hbR hbv1]
                simp only [hb0, ↓reduceIte]
                exact ⟨by omega, trivial⟩
          · have haL : a ∈ L := hmemL a haR hav1
            have hbv1 : b = v₁ := hLadj a haL b hab
            subst b
            by_cases ha0 : (eL.symm ⟨a, haL⟩).val = 0
            · right; left
              rw [hfA_v1, hfA_L a haR hav1]
              simp only [ha0, ↓reduceIte]
              exact ⟨trivial, Or.inl trivial⟩
            · exfalso
              rw [hfA_v1, hfA_L a haR hav1] at hxy
              simp only [ha0, ↓reduceIte] at hxy
              dsimp [p] at hxy; omega
      have hfB_edge : ∀ x y : Fin (m + 1), x.val < y.val → (B.map fB).Adj x y →
          (y.val < k + 1 ∧ (B'.map (ι ∘ fB')).Adj x y) ∨
          (∃ hy : k + 1 < y.val, x = fBπ (par ⟨y.val - 1, by omega⟩ (by dsimp; omega))) := by
        intro x y hxy hadj
        rw [map_comp_equiv_symm_adj] at hadj
        rw [map_adj'] at hadj
        obtain ⟨hne, a, b, hab, rfl, rfl⟩ := hadj
        by_cases hblt : b.val < k + 1
        · have halt : a.val < k + 1 := by
            by_contra hage
            simp only [fBπ, hblt, hage, dite_true, dite_false, ι] at hxy
            have := (fB' ⟨b.val, hblt⟩).isLt
            omega
          left
          refine ⟨by simp only [fBπ, hblt, dite_true, ι]; exact (fB' _).isLt, ?_⟩
          simp only [fBπ, halt, hblt, dite_true] at hne ⊢
          rw [map_adj']
          refine ⟨hne, ⟨a.val, halt⟩, ⟨b.val, hblt⟩, ?_, rfl, rfl⟩
          simp only [B', comap_adj, eQ, Equiv.coe_fn_symm_mk]
          exact hab
        · have hby : (fBπ b).val = b.val + 1 := by simp only [fBπ, hblt, dite_false]
          have hylt : k + 1 < (fBπ b).val := by omega
          have hab_lt : a.val < b.val := by
            by_contra hge
            have hage : ¬ a.val < k + 1 := by omega
            simp only [fBπ, hage, hblt, dite_false] at hxy
            omega
          have ha_eq : a = par b (by omega) := hpar_uniq b (by omega) a hab_lt hab.symm
          have hb_eq : b = ⟨(fBπ b).val - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          right
          refine ⟨hylt, ?_⟩
          rw [ha_eq, hpar_congr (by omega) (by dsimp; omega) hb_eq]
      have hfS_edge : ∀ t, (ht1 : 2 ≤ t) → (ht2 : t ≤ m - 1) → ∀ x y : Fin (m + 1), x.val < y.val →
          ((starGraph (⟨0, by omega⟩ : Fin t)).map (fS t)).Adj x y →
          (t < k ∧ y.val < k + 1 ∧ ((starGraph (⟨0, by omega⟩ : Fin t)).map (ι ∘ fS' t)).Adj x y) ∨
          (t = k ∧ y = p ∧ x.val < k + 1 ∧ x ≠ ι zStar ∧ x ≠ fv2) ∨
          (∃ hkt : k < t, y.val = t + 1 ∧ x ≠ p ∧
            x ≠ fBπ (par ⟨t, by omega⟩ (by dsimp; omega))) := by
        intro t ht1 ht2 x y hxy hadj
        by_cases hlt : t < k
        · left
          simp only [fS, hlt, dite_true] at hadj
          refine ⟨hlt, ?_, hadj⟩
          rw [map_adj'] at hadj; obtain ⟨_, _, b, _, _, rfl⟩ := hadj
          simp only [Function.comp_apply, ι]; exact (fS' t b).isLt
        · by_cases heq : t = k
          · subst t
            right; left
            simp only [fS, hlt, dite_false, dite_true] at hadj
            rw [hgkAdj] at hadj
            rcases hadj with ⟨hxEq, hyL⟩ | ⟨hyEq, hxL⟩
            · subst x
              exfalso
              have h1 := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hyL)
              rw [Finset.mem_image] at h1
              obtain ⟨z, _, rfl⟩ := h1
              simp only [p, ι] at hxy; omega
            · subst y
              have h1 := Finset.mem_erase.mp hxL
              have h2 := Finset.mem_erase.mp h1.2
              rw [Finset.mem_image] at h2
              obtain ⟨z, _, rfl⟩ := h2.2
              exact ⟨rfl, rfl, z.isLt, h2.1, h1.1⟩
          · have hhi : k < t ∧ t ≤ m - 1 := ⟨by omega, ht2⟩
            right; right
            simp only [fS, hlt, heq, hhi, and_self, dite_false, dite_true] at hadj
            rw [(hgHigh_ex t hhi).choose_spec.2] at hadj
            rcases hadj with ⟨hxEq, hy1, _, _⟩ | ⟨hyEq, _, hx2, hx3⟩
            · subst x; dsimp at hxy; omega
            · subst y; exact ⟨hhi.1, rfl, hx2, hx3⟩
      refine ⟨fA, fB, fS, hfAinj, hfBinj, ?_, ?_, ?_, ?_, ?_⟩
      · intro t ht1 ht2
        by_cases hlt : t < k
        · simp only [fS, hlt, dite_true]
          exact hιinj.comp (hfS'inj t ht1 (by omega))
        · by_cases heq : t = k
          · subst t; simpa [fS] using hgkInj
          · have hhi : k < t ∧ t ≤ m - 1 := ⟨by omega, ht2⟩
            simp only [fS, hlt, heq, hhi, and_self, dite_false, dite_true]
            exact (hgHigh_ex t hhi).choose_spec.1
      · intro x y hx hy
        wlog hxy : x.val < y.val generalizing x y
        · have hne : x.val ≠ y.val := fun h => hx.ne (Fin.ext h)
          exact this y x hx.symm hy.symm (by omega)
        rcases hfA_edge x y hxy hx with ⟨hy1, hxA'⟩ | ⟨rfl, _⟩ | ⟨hy1, rfl⟩
        · rcases hfB_edge x y hxy hy with ⟨_, hyB'⟩ | ⟨hy2, _⟩
          · rw [map_comp_adj_of_inj hιinj] at hxA' hyB'
            obtain ⟨x1, y1, rfl, rfl, hx'⟩ := hxA'
            obtain ⟨x2, y2, hx2, hy2, hy'⟩ := hyB'
            have hx2' := hιinj hx2; have hy2' := hιinj hy2
            subst hx2'; subst hy2'
            exact hB'A' x2 y2 hy' hx'
          · omega
        · rcases hfB_edge x p hxy hy with ⟨hy2, _⟩ | ⟨hy2, _⟩ <;> (dsimp [p] at hy2; omega)
        · rcases hfB_edge p y hxy hy with ⟨hy2, _⟩ | ⟨_, hpEq⟩
          · omega
          · exact hfBπ_ne_p _ hpEq.symm
      · intro t ht1 ht2 x y hx hy
        wlog hxy : x.val < y.val generalizing x y
        · have hne : x.val ≠ y.val := fun h => hx.ne (Fin.ext h)
          exact this y x hx.symm hy.symm (by omega)
        rcases hfA_edge x y hxy hx with ⟨hy1, hxA'⟩ | ⟨rfl, hx1⟩ | ⟨hy1, rfl⟩
        · rcases hfS_edge t ht1 ht2 x y hxy hy with ⟨htk, _, hyS'⟩ | ⟨_, rfl, _⟩ | ⟨htk, hy2, _⟩
          · rw [map_comp_adj_of_inj hιinj] at hxA' hyS'
            obtain ⟨x1, y1, rfl, rfl, hx'⟩ := hxA'
            obtain ⟨x2, y2, hx2, hy2, hy'⟩ := hyS'
            have hx2' := hιinj hx2; have hy2' := hιinj hy2
            subst hx2'; subst hy2'
            exact hA'S' t ht1 (by omega) x2 y2 hx' hy'
          · dsimp [p] at hy1; omega
          · omega
        · rcases hfS_edge t ht1 ht2 x p hxy hy with
            ⟨_, hy2, _⟩ | ⟨_, _, _, hxz, hxv2⟩ | ⟨htk, hy2, _⟩
          · dsimp [p] at hy2; omega
          · rcases hx1 with rfl | rfl
            · exact hxz rfl
            · exact hxv2 rfl
          · dsimp [p] at hy2; omega
        · rcases hfS_edge t ht1 ht2 p y hxy hy with ⟨_, hy2, _⟩ | ⟨_, rfl, _⟩ | ⟨_, _, hxp, _⟩
          · omega
          · dsimp [p] at hy1; omega
          · exact hxp rfl
      · intro t ht1 ht2 x y hx hy
        wlog hxy : x.val < y.val generalizing x y
        · have hne : x.val ≠ y.val := fun h => hx.ne (Fin.ext h)
          exact this y x hx.symm hy.symm (by omega)
        rcases hfB_edge x y hxy hx with ⟨hy1, hxB'⟩ | ⟨hy1, hxPar⟩
        · rcases hfS_edge t ht1 ht2 x y hxy hy with ⟨htk, _, hyS'⟩ | ⟨_, rfl, _⟩ | ⟨htk, hy2, _⟩
          · rw [map_comp_adj_of_inj hιinj] at hxB' hyS'
            obtain ⟨x1, y1, rfl, rfl, hx'⟩ := hxB'
            obtain ⟨x2, y2, hx2, hy2, hy'⟩ := hyS'
            have hx2' := hιinj hx2; have hy2' := hιinj hy2
            subst hx2'; subst hy2'
            exact hB'S' t ht1 (by omega) x2 y2 hx' hy'
          · dsimp [p] at hy1; omega
          · omega
        · rcases hfS_edge t ht1 ht2 x y hxy hy with
            ⟨_, hy2, _⟩ | ⟨_, rfl, _⟩ | ⟨_, hy2, _, hxne⟩
          · omega
          · dsimp [p] at hy1; omega
          · apply hxne
            rw [hxPar]
            exact congrArg fBπ (hpar_congr (i₁ := ⟨y.val - 1, by omega⟩) (i₂ := ⟨t, by omega⟩)
              (by dsimp; omega) (by dsimp; omega) (Fin.ext (by dsimp; omega)))
      · intro t₁ t₂ ht1 hlt12 ht2 x y hx hy
        wlog hxy : x.val < y.val generalizing x y
        · have hne : x.val ≠ y.val := fun h => hx.ne (Fin.ext h)
          exact this y x hx.symm hy.symm (by omega)
        rcases hfS_edge t₁ ht1 (by omega) x y hxy hx with
          ⟨ht1k, hy1, hxS'⟩ | ⟨ht1eq, rfl, _⟩ | ⟨ht1k, hy1, _⟩
        · rcases hfS_edge t₂ (by omega) ht2 x y hxy hy with
            ⟨ht2k, _, hyS'⟩ | ⟨_, rfl, _⟩ | ⟨ht2k, hy2, _⟩
          · rw [map_comp_adj_of_inj hιinj] at hxS' hyS'
            obtain ⟨x1, y1, rfl, rfl, hx'⟩ := hxS'
            obtain ⟨x2, y2, hx2, hy2, hy'⟩ := hyS'
            have hx2' := hιinj hx2; have hy2' := hιinj hy2
            subst hx2'; subst hy2'
            exact hS'S' t₁ t₂ ht1 hlt12 (by omega) x2 y2 hx' hy'
          · dsimp [p] at hy1; omega
          · omega
        · rcases hfS_edge t₂ (by omega) ht2 x p hxy hy with
            ⟨_, hy2, _⟩ | ⟨ht2eq, _⟩ | ⟨ht2k, hy2, _⟩
          · dsimp [p] at hy2; omega
          · omega
          · dsimp [p] at hy2; omega
        · rcases hfS_edge t₂ (by omega) ht2 x y hxy hy with
            ⟨_, hy2, _⟩ | ⟨_, rfl, _⟩ | ⟨_, hy2, _⟩
          · omega
          · dsimp [p] at hy1; omega
          · omega

/-- Packing two arbitrary trees `A` (order `n`) and `B` (order `b`, `2 ≤ b < n`) together with
canonical stars `S_k` for `k ∈ [2, n - 1] \ {b}` into `K_n`. -/
private lemma pack_two_gap (b : ℕ) (hb : 2 ≤ b) (B : SimpleGraph (Fin b)) (hB : B.IsTree) :
    ∀ n, b + 1 ≤ n → ∀ (A : SimpleGraph (Fin n)), A.IsTree →
      ∃ (fA : Fin n → Fin n) (fB : Fin b → Fin n) (fS : (k : ℕ) → Fin k → Fin n),
        Function.Injective fA ∧
        Function.Injective fB ∧
        (∀ k, 2 ≤ k → k ≤ n - 1 → k ≠ b → Function.Injective (fS k)) ∧
        (∀ x y, (A.map fA).Adj x y → ¬ (B.map fB).Adj x y) ∧
        (∀ k, (hk1 : 2 ≤ k) → k ≤ n - 1 → k ≠ b → ∀ x y,
          (A.map fA).Adj x y → ¬ ((starGraph (⟨0, by omega⟩ : Fin k)).map (fS k)).Adj x y) ∧
        (∀ k, (hk1 : 2 ≤ k) → k ≤ n - 1 → k ≠ b → ∀ x y,
          (B.map fB).Adj x y → ¬ ((starGraph (⟨0, by omega⟩ : Fin k)).map (fS k)).Adj x y) ∧
        (∀ k l, (hk1 : 2 ≤ k) → (hkl : k < l) → l ≤ n - 1 → k ≠ b → l ≠ b → ∀ x y,
          ((starGraph (⟨0, by omega⟩ : Fin k)).map (fS k)).Adj x y →
          ¬ ((starGraph (⟨0, by omega⟩ : Fin l)).map (fS l)).Adj x y) := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro hbn A hA
    by_cases hbase : n = b
    · subst n
      obtain ⟨fA, fB, fS, hfA, hfB, hfS, hAB, hAS, hBS, hSS⟩ := pack_two b hb A B hA hB
      refine ⟨fA, fB, fS, hfA, hfB, ?_, hAB, ?_, ?_, ?_⟩
      · intro k hk1 hk2 hkb; exact hfS k hk1 (by omega)
      · intro k hk1 hk2 hkb; exact hAS k hk1 (by omega)
      · intro k hk1 hk2 hkb; exact hBS k hk1 (by omega)
      · intro k l hk1 hkl hl2 hkb hlb; exact hSS k l hk1 hkl (by omega)
    · classical
      have hbn' : b + 1 ≤ n := by omega
      have : Nontrivial (Fin (n + 1)) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
      obtain ⟨u, hu⟩ := hA.exists_vert_degree_one_of_nontrivial
      obtain ⟨w, huw, hwuniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hu
      have hwu : w ≠ u := huw.ne.symm
      have hIndTree : (A.induce ({u}ᶜ : Set (Fin (n + 1)))).IsTree :=
        ⟨hA.connected.induce_compl_singleton_of_degree_eq_one hu, hA.isAcyclic.induce _⟩
      have hcard : Fintype.card ({u}ᶜ : Set (Fin (n + 1))) = n := by
        rw [Fintype.card_compl_set]; simp
      let e : ({u}ᶜ : Set (Fin (n + 1))) ≃ Fin n := Fintype.equivFinOfCardEq hcard
      let A' : SimpleGraph (Fin n) := (A.induce ({u}ᶜ : Set (Fin (n + 1)))).comap e.symm
      have hA' : A'.IsTree := (equivComapIso _ e).isTree_iff.mp hIndTree
      obtain ⟨fA', fB', fS', hfA'inj, hfB'inj, hfS'inj, hA'B', hA'S', hB'S', hS'S'⟩ :=
        ih hbn' A' hA'
      let topV : Fin (n + 1) := ⟨n, by omega⟩
      let fA : Fin (n + 1) → Fin (n + 1) := fun x =>
        if hx : x = u then topV else Fin.castSucc (fA' (e ⟨x, hx⟩))
      let fw : Fin (n + 1) := Fin.castSucc (fA' (e ⟨w, hwu⟩))
      let L : Finset (Fin (n + 1)) := (Finset.univ.image Fin.castSucc).erase fw
      have hfwMem : fw ∈ Finset.univ.image Fin.castSucc :=
        Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have htopNotL : topV ∉ L := by
        intro hmem
        have h1 := Finset.mem_of_mem_erase hmem
        rw [Finset.mem_image] at h1
        obtain ⟨z, _, hz⟩ := h1
        have := congrArg Fin.val hz; simp [topV] at this; omega
      have hLcard : L.card = n - 1 := by
        rw [Finset.card_erase_of_mem hfwMem,
          Finset.card_image_of_injective _ (Fin.castSucc_injective _),
          Finset.card_univ, Fintype.card_fin]
      obtain ⟨gTop, hgTopInj, hgTopAdj⟩ :=
        star_embedding_of_finset (by omega) topV L htopNotL hLcard
      let fS : (k : ℕ) → Fin k → Fin (n + 1) := fun k =>
        if hk : k = n then hk ▸ gTop else Fin.castSucc ∘ fS' k
      have hfAinj : Function.Injective fA := by
        intro a b hab
        simp only [fA] at hab
        split_ifs at hab with ha hb hb
        · exact ha.trans hb.symm
        · have := congrArg Fin.val hab; simp [topV] at this; omega
        · have := congrArg Fin.val hab; simp [topV] at this; omega
        · exact congrArg Subtype.val (e.injective (hfA'inj (Fin.castSucc_injective _ hab)))
      have hfAedge : ∀ x y : Fin (n + 1), (A.map fA).Adj x y →
          (x ≠ topV ∧ y ≠ topV ∧ (A'.map (Fin.castSucc ∘ fA')).Adj x y) ∨
          (x = topV ∧ y = fw) ∨ (y = topV ∧ x = fw) := by
        intro x y hxy
        rw [map_adj'] at hxy
        obtain ⟨hne, a, b, hab, rfl, rfl⟩ := hxy
        by_cases ha : a = u
        · subst ha; have hb : b = w := hwuniq b hab; subst hb
          right; left; simp [fA, hwu, fw]
        · by_cases hb : b = u
          · subst hb; have ha' : a = w := hwuniq a hab.symm; subst ha'
            right; right; simp [fA, hwu, fw]
          · left; simp only [fA, ha, hb, dite_false]
            refine ⟨?_, ?_, ?_⟩
            · intro h; have := congrArg Fin.val h; simp [topV] at this; omega
            · intro h; have := congrArg Fin.val h; simp [topV] at this; omega
            · rw [map_adj']
              refine ⟨?_, e ⟨a, ha⟩, e ⟨b, hb⟩, ?_, rfl, rfl⟩
              · simpa [fA, ha, hb] using hne
              · simp only [A', comap_adj, Equiv.symm_apply_apply]; exact hab
      refine ⟨fA, Fin.castSucc ∘ fB', fS, hfAinj, (Fin.castSucc_injective _).comp hfB'inj,
        ?_, ?_, ?_, ?_, ?_⟩
      · intro k hk1 hk2 hkb
        by_cases hkn : k = n
        · subst k; simpa [fS] using hgTopInj
        · simp only [fS, hkn, dite_false]
          exact (Fin.castSucc_injective _).comp (hfS'inj k hk1 (by omega) hkb)
      · intro x y hx hy
        rw [map_comp_adj_of_inj (Fin.castSucc_injective _)] at hy
        obtain ⟨x1, y1, rfl, rfl, hy'⟩ := hy
        rcases hfAedge _ _ hx with ⟨_, _, hxold⟩ | ⟨hEq, _⟩ | ⟨hEq, _⟩
        · rw [map_comp_adj_of_inj (Fin.castSucc_injective _)] at hxold
          obtain ⟨x2, y2, hx2, hy2, hx'⟩ := hxold
          have hx2' := Fin.castSucc_injective _ hx2
          have hy2' := Fin.castSucc_injective _ hy2
          subst hx2'; subst hy2'
          exact hA'B' x2 y2 hx' hy'
        · have := congrArg Fin.val hEq; simp [topV] at this; omega
        · have := congrArg Fin.val hEq; simp [topV] at this; omega
      · intro k hk1 hk2 hkb x y hx hy
        by_cases hkn : k = n
        · subst k
          simp only [fS, dite_true] at hy; rw [hgTopAdj] at hy
          rcases hfAedge x y hx with ⟨hxt, hyt, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rcases hy with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · exact hxt rfl
            · exact hyt rfl
          · rcases hy with ⟨_, hmem⟩ | ⟨hEq, _⟩
            · exact (Finset.mem_erase.mp hmem).1 rfl
            · have := congrArg Fin.val hEq; simp [fw, topV] at this; omega
          · rcases hy with ⟨hEq, _⟩ | ⟨_, hmem⟩
            · have := congrArg Fin.val hEq; simp [fw, topV] at this; omega
            · exact (Finset.mem_erase.mp hmem).1 rfl
        · simp only [fS, hkn, dite_false] at hy
          rw [map_comp_adj_of_inj (Fin.castSucc_injective _)] at hy
          obtain ⟨x1, y1, rfl, rfl, hy'⟩ := hy
          rcases hfAedge _ _ hx with ⟨_, _, hxold⟩ | ⟨hEq, _⟩ | ⟨hEq, _⟩
          · rw [map_comp_adj_of_inj (Fin.castSucc_injective _)] at hxold
            obtain ⟨x2, y2, hx2, hy2, hx'⟩ := hxold
            have hx2' := Fin.castSucc_injective _ hx2
            have hy2' := Fin.castSucc_injective _ hy2
            subst hx2'; subst hy2'
            exact hA'S' k hk1 (by omega) hkb x2 y2 hx' hy'
          · have := congrArg Fin.val hEq; simp [topV] at this; omega
          · have := congrArg Fin.val hEq; simp [topV] at this; omega
      · intro k hk1 hk2 hkb x y hx hy
        rw [map_comp_adj_of_inj (Fin.castSucc_injective _)] at hx
        obtain ⟨x1, y1, rfl, rfl, hx'⟩ := hx
        by_cases hkn : k = n
        · subst k
          simp only [fS, dite_true] at hy; rw [hgTopAdj] at hy
          rcases hy with ⟨hEq, _⟩ | ⟨hEq, _⟩ <;>
            (have := congrArg Fin.val hEq; simp [topV] at this; omega)
        · simp only [fS, hkn, dite_false] at hy
          rw [map_comp_adj_of_inj (Fin.castSucc_injective _)] at hy
          obtain ⟨x2, y2, hx2, hy2, hy'⟩ := hy
          have hx2' := Fin.castSucc_injective _ hx2
          have hy2' := Fin.castSucc_injective _ hy2
          subst hx2'; subst hy2'
          exact hB'S' k hk1 (by omega) hkb x2 y2 hx' hy'
      · intro k l hk1 hkl hl2 hkb hlb x y hx hy
        have hkn : k ≠ n := by omega
        simp only [fS, hkn, dite_false] at hx
        rw [map_comp_adj_of_inj (Fin.castSucc_injective _)] at hx
        obtain ⟨x1, y1, rfl, rfl, hx'⟩ := hx
        by_cases hln : l = n
        · subst l
          simp only [fS, dite_true] at hy; rw [hgTopAdj] at hy
          rcases hy with ⟨hEq, _⟩ | ⟨hEq, _⟩ <;>
            (have := congrArg Fin.val hEq; simp [topV] at this; omega)
        · simp only [fS, hln, dite_false] at hy
          rw [map_comp_adj_of_inj (Fin.castSucc_injective _)] at hy
          obtain ⟨x2, y2, hx2, hy2, hy'⟩ := hy
          have hx2' := Fin.castSucc_injective _ hx2
          have hy2' := Fin.castSucc_injective _ hy2
          subst hx2'; subst hy2'
          exact hS'S' k l hk1 hkl (by omega) hkb hlb x2 y2 hx' hy'

private lemma pack_star_top {n : ℕ} (hn : 2 ≤ n) (T : (k : ℕ) → SimpleGraph (Fin k))
    (c : Fin n) (hTn : T n = starGraph c)
    (hprev : IsPacking (n - 1) (Set.Icc 2 (n - 1)) T) :
    IsPacking n (Set.Icc 2 n) T := by
  classical
  obtain ⟨f', hf'inj, hf'disj⟩ := hprev
  let topV : Fin n := ⟨n - 1, by omega⟩
  have hcardC : Fintype.card ({c}ᶜ : Set (Fin n)) = n - 1 := by
    rw [Fintype.card_compl_set]; simp
  let eC : ({c}ᶜ : Set (Fin n)) ≃ Fin (n - 1) := Fintype.equivFinOfCardEq hcardC
  let ι : Fin (n - 1) → Fin n := fun x => ⟨x.val, by omega⟩
  have hιinj : Function.Injective ι := fun a b h => Fin.ext (by simpa [ι] using congrArg Fin.val h)
  let fTop : Fin n → Fin n := fun x =>
    if hx : x = c then topV else ι (eC ⟨x, hx⟩)
  have hfTopInj : Function.Injective fTop := by
    intro a b hab
    simp only [fTop] at hab
    split_ifs at hab with ha hb hb
    · exact ha.trans hb.symm
    · have := congrArg Fin.val hab; simp [ι, topV] at this; omega
    · have := congrArg Fin.val hab; simp [ι, topV] at this; omega
    · exact congrArg Subtype.val (eC.injective (hιinj hab))
  let f : (k : Set.Icc 2 n) → Fin k → Fin n := fun k =>
    if hk : k.1 = n then fun x => fTop ⟨x.val, by omega⟩
    else ι ∘ f' ⟨k.1, ⟨k.2.1, by have := k.2.2; omega⟩⟩
  refine ⟨f, ?_, ?_⟩
  · intro k
    by_cases hkn : k.1 = n
    · rcases k with ⟨k, hk⟩; dsimp at hkn; subst k
      intro a b hab
      simp only [f, dite_true] at hab
      exact Fin.ext (by simpa using congrArg Fin.val (hfTopInj hab))
    · simp only [f, hkn, dite_false]
      exact hιinj.comp (hf'inj ⟨k.1, ⟨k.2.1, by have := k.2.2; omega⟩⟩)
  · intro k l hkl
    have hk1 : 2 ≤ k.1 := k.2.1
    have hl2 : l.1 ≤ n := l.2.2
    have hkl' : k.1 < l.1 := hkl
    apply disjoint_map_edgeSet_of_forall_adj
    intro x y hx hy
    have hkn : k.1 ≠ n := by omega
    simp only [f, hkn, dite_false] at hx
    rw [map_comp_adj_of_inj hιinj] at hx
    obtain ⟨x1, y1, rfl, rfl, hx'⟩ := hx
    by_cases hln : l.1 = n
    · rcases l with ⟨l, hl⟩; dsimp at hln; subst l
      simp only [f, dite_true, hTn] at hy
      rw [map_adj'] at hy
      obtain ⟨_, a, b, hab, ha, hb⟩ := hy
      rw [starGraph_adj] at hab
      rcases hab.2 with hac | hbc
      · have ha' : fTop c = ι x1 := by simpa [hac] using ha
        have hval := congrArg Fin.val ha'
        simp only [fTop, ↓reduceDIte, topV, ι] at hval; omega
      · have hb' : fTop c = ι y1 := by simpa [hbc] using hb
        have hval := congrArg Fin.val hb'
        simp only [fTop, ↓reduceDIte, topV, ι] at hval; omega
    · simp only [f, hln, dite_false] at hy
      rw [map_comp_adj_of_inj hιinj] at hy
      obtain ⟨x2, y2, hx2, hy2, hy'⟩ := hy
      have hx2' := hιinj hx2; have hy2' := hιinj hy2
      subst hx2'; subst hy2'
      have hdis := hf'disj ⟨k.1, ⟨hk1, by omega⟩⟩
        ⟨l.1, ⟨l.2.1, by omega⟩⟩ hkl'
      rw [Set.disjoint_left] at hdis
      exact hdis (by rw [mem_edgeSet]; exact hx') (by rw [mem_edgeSet]; exact hy')

/--
Gyárfás and Lehel (1978): any collection of trees $T_2, \ldots, T_n$ in which all but at most two
trees are stars packs into $K_n$.
-/
theorem erdos_743.variants.all_but_two_stars (n : ℕ) (T : (k : ℕ) → SimpleGraph (Fin k))
    (hT : ∀ k ∈ Set.Icc 2 n, (T k).IsTree)
    (hstar : ∃ a b : ℕ, ∀ k ∈ Set.Icc 2 n, k ≠ a → k ≠ b → ∃ c : Fin k, T k = starGraph c) :
    IsPacking n (Set.Icc 2 n) T := by
  classical
  induction n with
  | zero =>
    refine ⟨fun k => (by have := k.2; simp only [Set.mem_Icc] at this; omega : False).elim,
      fun k => (by have := k.2; simp only [Set.mem_Icc] at this; omega : False).elim,
      fun k => (by have := k.2; simp only [Set.mem_Icc] at this; omega : False).elim⟩
  | succ n ih =>
    rcases lt_or_ge (n + 1) 2 with hn2 | hn2
    · refine ⟨fun k => (by have := k.2; simp only [Set.mem_Icc] at this; omega : False).elim,
        fun k => (by have := k.2; simp only [Set.mem_Icc] at this; omega : False).elim,
        fun k => (by have := k.2; simp only [Set.mem_Icc] at this; omega : False).elim⟩
    · by_cases htop : ∃ c : Fin (n + 1), T (n + 1) = starGraph c
      · obtain ⟨c, hc⟩ := htop
        apply pack_star_top hn2 T c hc
        simp only [Nat.add_sub_cancel]
        obtain ⟨a, b, hab⟩ := hstar
        exact ih (fun k hk => hT k ⟨hk.1, by have := hk.2; omega⟩)
          ⟨a, b, fun k hk hka hkb => hab k ⟨hk.1, by have := hk.2; omega⟩ hka hkb⟩
      · obtain ⟨a, b, hab⟩ := hstar
        have hex : ∃ b' : ℕ, ∀ k, 2 ≤ k → k ≤ n → k ≠ b' → ∃ c : Fin k, T k = starGraph c := by
          by_cases hna : n + 1 = a
          · exact ⟨b, fun k hk1 hk2 hkb => hab k ⟨hk1, by omega⟩ (by omega) hkb⟩
          · have hnb : n + 1 = b := by
              by_contra hnb
              exact htop (hab (n + 1) ⟨hn2, le_rfl⟩ hna hnb)
            exact ⟨a, fun k hk1 hk2 hka => hab k ⟨hk1, by omega⟩ hka (by omega)⟩
        obtain ⟨b', hb'⟩ := hex
        by_cases hbmem : 2 ≤ b' ∧ b' ≤ n
        · obtain ⟨fA, fB, fS, hfA, hfB, hfS, hAB, hAS, hBS, hSS⟩ :=
            pack_two_gap b' hbmem.1 (T b') (hT b' ⟨hbmem.1, by omega⟩)
              (n + 1) (by omega) (T (n + 1)) (hT (n + 1) ⟨hn2, le_rfl⟩)
          let T' : (k : ℕ) → SimpleGraph (Fin k) := fun k =>
            if hk : k = n + 1 then hk ▸ T (n + 1)
            else if hkb : k = b' then hkb ▸ T b'
            else if h0 : 0 < k then starGraph ⟨0, h0⟩
            else ⊥
          have hiso : ∀ k ∈ Set.Icc 2 (n + 1), Nonempty (T k ≃g T' k) := by
            intro k hk
            obtain ⟨hk1, hk2⟩ := Set.mem_Icc.mp hk
            by_cases hkn : k = n + 1
            · subst k; simp only [T', dite_true]; exact ⟨Iso.refl⟩
            · by_cases hkb : k = b'
              · subst k; simp only [T', hkn, dite_false, dite_true]; exact ⟨Iso.refl⟩
              · obtain ⟨c, hc⟩ := hb' k hk1 (by omega) hkb
                simp only [T', hkn, hkb, show 0 < k by omega, dite_false, dite_true]
                rw [hc]
                exact ⟨starGraphIsoZero (by omega) c⟩
          apply isPacking_of_iso hiso
          let f : (k : Set.Icc 2 (n + 1)) → Fin k → Fin (n + 1) := fun k =>
            if hk : k.1 = n + 1 then fun x => fA ⟨x.val, by omega⟩
            else if hkb : k.1 = b' then fun x => fB ⟨x.val, by omega⟩
            else fS k.1
          refine ⟨f, ?_, ?_⟩
          · intro ⟨k, hk⟩
            obtain ⟨hk1, hk2⟩ := Set.mem_Icc.mp hk
            by_cases hkn : k = n + 1
            · subst k
              intro a b hab; simp only [f, dite_true] at hab
              exact Fin.ext (by simpa using congrArg Fin.val (hfA hab))
            · by_cases hkb : k = b'
              · subst k
                intro a b hab; simp only [f, hkn, dite_false, dite_true] at hab
                exact Fin.ext (by simpa using congrArg Fin.val (hfB hab))
              · simpa [f, hkn, hkb] using hfS k hk1 (by omega) hkb
          · intro ⟨k, hk⟩ ⟨l, hl⟩ hkl
            obtain ⟨hk1, hk2⟩ := Set.mem_Icc.mp hk
            obtain ⟨hl1, hl2⟩ := Set.mem_Icc.mp hl
            dsimp only at hkl
            apply disjoint_map_edgeSet_of_forall_adj
            intro x y hx hy
            have hkn : k ≠ n + 1 := by omega
            by_cases hln : l = n + 1
            · subst l
              have hy' : (T (n + 1)).map fA |>.Adj x y := by
                simpa [T', f] using hy
              by_cases hkb : k = b'
              · subst k
                have hx' : (T b').map fB |>.Adj x y := by
                  simpa [T', f, hkn] using hx
                exact hAB x y hy' hx'
              · simp only [T', f, hkn, hkb, show 0 < k by omega, dite_false, dite_true] at hx
                exact hAS k hk1 (by omega) hkb x y hy' hx
            · by_cases hkb : k = b'
              · subst k
                have hlb : l ≠ b' := by omega
                have hx' : (T b').map fB |>.Adj x y := by
                  simpa [T', f, hkn] using hx
                simp only [T', f, hln, hlb, show 0 < l by omega, dite_false, dite_true] at hy
                exact hBS l hl1 (by omega) hlb x y hx' hy
              · by_cases hlb : l = b'
                · subst l
                  simp only [T', f, hkn, hkb, show 0 < k by omega, dite_false, dite_true] at hx
                  have hy' : (T b').map fB |>.Adj x y := by
                    simpa [T', f, hln] using hy
                  exact hBS k hk1 (by omega) hkb x y hy' hx
                · simp only [T', f, hkn, hkb, show 0 < k by omega, dite_false, dite_true] at hx
                  simp only [T', f, hln, hlb, show 0 < l by omega, dite_false, dite_true] at hy
                  exact hSS k l hk1 hkl (by omega) hkb hlb x y hx hy
        · obtain ⟨fA, fS, hfA, hfS, hAS, hSS⟩ :=
            pack_one (n + 1) hn2 (T (n + 1)) (hT (n + 1) ⟨hn2, le_rfl⟩)
          let T' : (k : ℕ) → SimpleGraph (Fin k) := fun k =>
            if hk : k = n + 1 then hk ▸ T (n + 1)
            else if h0 : 0 < k then starGraph ⟨0, h0⟩
            else ⊥
          have hiso : ∀ k ∈ Set.Icc 2 (n + 1), Nonempty (T k ≃g T' k) := by
            intro k hk
            obtain ⟨hk1, hk2⟩ := Set.mem_Icc.mp hk
            by_cases hkn : k = n + 1
            · subst k; simp only [T', dite_true]; exact ⟨Iso.refl⟩
            · have hkb : k ≠ b' := fun h => hbmem (h ▸ ⟨hk1, by omega⟩)
              obtain ⟨c, hc⟩ := hb' k hk1 (by omega) hkb
              simp only [T', hkn, show 0 < k by omega, dite_false, dite_true]
              rw [hc]
              exact ⟨starGraphIsoZero (by omega) c⟩
          apply isPacking_of_iso hiso
          let f : (k : Set.Icc 2 (n + 1)) → Fin k → Fin (n + 1) := fun k =>
            if hk : k.1 = n + 1 then fun x => fA ⟨x.val, by omega⟩ else fS k.1
          refine ⟨f, ?_, ?_⟩
          · intro ⟨k, hk⟩
            obtain ⟨hk1, hk2⟩ := Set.mem_Icc.mp hk
            by_cases hkn : k = n + 1
            · subst k
              intro a b hab; simp only [f, dite_true] at hab
              exact Fin.ext (by simpa using congrArg Fin.val (hfA hab))
            · simpa [f, hkn] using hfS k hk1 (by omega)
          · intro ⟨k, hk⟩ ⟨l, hl⟩ hkl
            obtain ⟨hk1, hk2⟩ := Set.mem_Icc.mp hk
            obtain ⟨hl1, hl2⟩ := Set.mem_Icc.mp hl
            dsimp only at hkl
            apply disjoint_map_edgeSet_of_forall_adj
            intro x y hx hy
            have hkn : k ≠ n + 1 := by omega
            simp only [T', f, hkn, show 0 < k by omega, dite_false, dite_true] at hx
            by_cases hln : l = n + 1
            · subst l
              have hy' : (T (n + 1)).map fA |>.Adj x y := by
                simpa [T', f] using hy
              exact hAS k hk1 (by omega) x y hy' hx
            · simp only [T', f, hln, show 0 < l by omega, dite_false, dite_true] at hy
              exact hSS k l hk1 hkl (by omega) x y hx hy

end Erdos743
