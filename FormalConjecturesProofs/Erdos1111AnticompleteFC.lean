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

namespace Erdos1111

/-- Two sets `A` and `B` of vertices of `G` are *anticomplete* if they are disjoint and `G` has
no edge between `A` and `B`. -/
def Anticomplete {V : Type*} (G : SimpleGraph V) (A B : Set V) : Prop :=
  Disjoint A B ∧ ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b

section Helpers

/-- Subadditivity of colorability for a covering of the vertex set by two subsets. -/
private lemma colorable_of_union_cover {V : Type*} {G : SimpleGraph V} {U B : Set V} {m n : ℕ}
    (hcov : ∀ v : V, v ∈ U ∨ v ∈ B)
    (hU : (G.induce U).Colorable m) (hB : (G.induce B).Colorable n) :
    G.Colorable (m + n) := by
  classical
  obtain ⟨cU⟩ := hU
  obtain ⟨cB⟩ := hB
  refine ⟨SimpleGraph.Coloring.mk
    (fun v => if hv : v ∈ U
      then ⟨(cU ⟨v, hv⟩).val, by omega⟩
      else ⟨m + (cB ⟨v, (hcov v).resolve_left hv⟩).val, by omega⟩) ?_⟩
  intro v w hvw
  by_cases hv : v ∈ U <;> by_cases hw : w ∈ U
  · simp only [hv, hw, ↓reduceDIte, ne_eq, Fin.mk.injEq]
    have hvalid := cU.valid (v := ⟨v, hv⟩) (w := ⟨w, hw⟩) hvw
    exact fun h => hvalid (Fin.ext h)
  · simp only [hv, hw, ↓reduceDIte, ne_eq, Fin.mk.injEq]
    omega
  · simp only [hv, hw, ↓reduceDIte, ne_eq, Fin.mk.injEq]
    omega
  · simp only [hv, hw, ↓reduceDIte, ne_eq, Fin.mk.injEq]
    have hvalid := cB.valid
      (v := ⟨v, (hcov v).resolve_left hv⟩) (w := ⟨w, (hcov w).resolve_left hw⟩) hvw
    intro h
    apply hvalid
    exact Fin.ext (by omega)

/-- Subadditivity of colorability on induced subgraphs of a union. -/
private lemma colorable_induce_union {V : Type*} {G : SimpleGraph V} {S T : Set V} {m n : ℕ}
    (hS : (G.induce S).Colorable m) (hT : (G.induce T).Colorable n) :
    (G.induce (S ∪ T)).Colorable (m + n) := by
  classical
  obtain ⟨cS⟩ := hS
  obtain ⟨cT⟩ := hT
  refine ⟨SimpleGraph.Coloring.mk
    (fun v => if hv : v.1 ∈ S
      then ⟨(cS ⟨v.1, hv⟩).val, by omega⟩
      else ⟨m + (cT ⟨v.1, v.2.resolve_left hv⟩).val, by omega⟩) ?_⟩
  intro v w hvw
  by_cases hv : v.1 ∈ S <;> by_cases hw : w.1 ∈ S
  · simp only [hv, hw, ↓reduceDIte, ne_eq, Fin.mk.injEq]
    have hvalid := cS.valid (v := ⟨v.1, hv⟩) (w := ⟨w.1, hw⟩) hvw
    exact fun h => hvalid (Fin.ext h)
  · simp only [hv, hw, ↓reduceDIte, ne_eq, Fin.mk.injEq]
    omega
  · simp only [hv, hw, ↓reduceDIte, ne_eq, Fin.mk.injEq]
    omega
  · simp only [hv, hw, ↓reduceDIte, ne_eq, Fin.mk.injEq]
    have hvalid := cT.valid
      (v := ⟨v.1, v.2.resolve_left hv⟩) (w := ⟨w.1, w.2.resolve_left hw⟩) hvw
    intro h
    apply hvalid
    exact Fin.ext (by omega)

/-- If a graph is not `n`-colorable, its chromatic number is at least `n + 1`. -/
private lemma le_chromaticNumber_of_not_colorable {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (h : ¬ G.Colorable n) : ((n + 1 : ℕ) : ℕ∞) ≤ G.chromaticNumber := by
  rw [SimpleGraph.le_chromaticNumber_iff_colorable]
  intro m hm
  by_contra hlt
  exact h (hm.mono (by omega))

/-- Nested induced subgraph is isomorphic to the induced subgraph on the image subset. -/
private noncomputable def induceInduceIso {V : Type*} (G : SimpleGraph V) (S : Set V) (A : Set S) :
    ((G.induce S).induce A) ≃g G.induce (Subtype.val '' A) where
  toFun x := ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
  invFun y := ⟨y.2.choose, y.2.choose_spec.1⟩
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    exact (⟨x.1, x.2, rfl⟩ : ∃ a ∈ A, a.1 = x.1.1).choose_spec.2
  right_inv y := by
    apply Subtype.ext
    exact y.2.choose_spec.2
  map_rel_iff' := by
    intro a b
    rfl

/-- Anticompleteness lifts from an induced subgraph back to the ambient graph. -/
private lemma anticomplete_image_val {V : Type*} {G : SimpleGraph V} {S : Set V} {A B : Set S}
    (h : Anticomplete (G.induce S) A B) :
    Anticomplete G (Subtype.val '' A) (Subtype.val '' B) := by
  refine ⟨Set.disjoint_image_of_injective Subtype.val_injective h.1, ?_⟩
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
  exact h.2 a ha b hb hab

/-- A periodic closed walk of positive period `L` in `G`. -/
private def IsPeriodicWalk {V : Type*} (G : SimpleGraph V) (L : ℕ) (v : ℕ → V) : Prop :=
  0 < L ∧ (∀ i, v (i + L) = v i) ∧ (∀ i, G.Adj (v i) (v (i + 1)))

/-- Construct a periodic closed walk of period `L` from a closed walk segment on `[0, L]`. -/
private lemma isPeriodicWalk_of_segment {V : Type*} {G : SimpleGraph V} {L : ℕ} {u : ℕ → V}
    (hL : 0 < L) (hclosed : u L = u 0) (hadj : ∀ i < L, G.Adj (u i) (u (i + 1))) :
    IsPeriodicWalk G L (fun i => u (i % L)) := by
  refine ⟨hL, fun i => by dsimp only; rw [Nat.add_mod_right], fun i => ?_⟩
  dsimp only
  have hlt : i % L < L := Nat.mod_lt i hL
  have hdiv := Nat.div_add_mod i L
  by_cases hlast : i % L + 1 < L
  · have hi1 : i + 1 = L * (i / L) + (i % L + 1) := by omega
    have hmod : (i + 1) % L = i % L + 1 := by
      rw [hi1, Nat.mul_add_mod, Nat.mod_eq_of_lt hlast]
    rw [hmod]
    exact hadj (i % L) hlt
  · have hEq : i % L + 1 = L := by omega
    have hi1 : i + 1 = L * (i / L + 1) := by rw [Nat.mul_succ]; omega
    have hmod : (i + 1) % L = 0 := by rw [hi1, Nat.mul_mod_right]
    have h0 : u 0 = u (i % L + 1) := by rw [hEq, hclosed]
    rw [hmod, h0]
    exact hadj (i % L) hlt

/-- Any periodic walk of period `L` satisfies `v (i % L) = v i`. -/
private lemma IsPeriodicWalk.apply_mod {V : Type*} {G : SimpleGraph V} {L : ℕ} {v : ℕ → V}
    (hv : IsPeriodicWalk G L v) (i : ℕ) : v (i % L) = v i := by
  have hmul : ∀ q r, v (r + L * q) = v r := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, hv.2.1, ih]
  have hdiv : i % L + L * (i / L) = i := by
    rw [Nat.add_comm, Nat.div_add_mod]
  simpa [hdiv] using (hmul (i / L) (i % L)).symm

/-- A graph containing an odd periodic closed walk is not 2-colorable. -/
private lemma not_colorable_two_of_odd_walk {V : Type*} {G : SimpleGraph V} {L : ℕ} {v : ℕ → V}
    (hOdd : Odd L) (hv : IsPeriodicWalk G L v) : ¬ G.Colorable 2 := by
  rintro ⟨c⟩
  have hpar : ∀ n : ℕ, ((c (v n)).val + n) % 2 = (c (v 0)).val % 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hne : (c (v n)).val ≠ (c (v (n + 1))).val := fun h =>
        c.valid (hv.2.2 n) (Fin.ext h)
      have h1 : (c (v n)).val < 2 := (c (v n)).isLt
      have h2 : (c (v (n + 1))).val < 2 := (c (v (n + 1))).isLt
      omega
  have hL := hpar L
  have hper : v L = v 0 := by simpa using hv.2.1 0
  rw [hper] at hL
  obtain ⟨k, rfl⟩ := hOdd
  omega

/-- Every non-2-colorable graph contains an odd periodic closed walk. -/
private lemma exists_odd_periodicWalk_of_not_colorable_two {V : Type*} {G : SimpleGraph V}
    (h : ¬ G.Colorable 2) : ∃ L : ℕ, Odd L ∧ ∃ v : ℕ → V, IsPeriodicWalk G L v := by
  classical
  by_contra hno
  push Not at hno
  have heven : ∀ {u : V} (p : G.Walk u u), Even p.length := by
    intro u p
    rw [← Nat.not_odd_iff_even]
    intro hOdd
    have hpos : 0 < p.length := by obtain ⟨k, hk⟩ := hOdd; omega
    have hw : IsPeriodicWalk G p.length (fun i => p.getVert (i % p.length)) := by
      refine isPeriodicWalk_of_segment hpos ?_ ?_
      · rw [p.getVert_length, p.getVert_zero]
      · intro i hi
        exact p.adj_getVert_succ hi
    exact hno p.length hOdd _ hw
  let rep : G.ConnectedComponent → V := fun c => c.exists_rep.choose
  have hrep : ∀ c : G.ConnectedComponent, G.connectedComponentMk (rep c) = c :=
    fun c => c.exists_rep.choose_spec
  have hreach : ∀ x : V, G.Reachable (rep (G.connectedComponentMk x)) x := fun x =>
    SimpleGraph.ConnectedComponent.exact (hrep (G.connectedComponentMk x))
  let walk : ∀ x : V, G.Walk (rep (G.connectedComponentMk x)) x := fun x => (hreach x).some
  apply h
  refine ⟨SimpleGraph.Coloring.mk
    (fun x => ⟨(walk x).length % 2, Nat.mod_lt _ (by omega)⟩) ?_⟩
  intro x y hxy
  have hc : G.connectedComponentMk x = G.connectedComponentMk y :=
    SimpleGraph.ConnectedComponent.sound hxy.reachable
  have hr : rep (G.connectedComponentMk x) = rep (G.connectedComponentMk y) :=
    congrArg rep hc
  let py : G.Walk (rep (G.connectedComponentMk x)) y := (walk y).copy hr.symm rfl
  let q : G.Walk (rep (G.connectedComponentMk x)) (rep (G.connectedComponentMk x)) :=
    (walk x).append (.cons hxy py.reverse)
  have hq : Even q.length := heven q
  have hqlen : q.length = (walk x).length + ((walk y).length + 1) := by
    simp [q, py]
  obtain ⟨k, hk⟩ := hq
  intro heq
  have hval : (walk x).length % 2 = (walk y).length % 2 := congrArg Fin.val heq
  omega

/-- Cyclic distance modulo `L` for `a, b < L`. -/
private def cdist (L a b : ℕ) : ℕ :=
  min (if a ≤ b then b - a else a - b) (L - (if a ≤ b then b - a else a - b))

private lemma cdist_symm (L a b : ℕ) : cdist L a b = cdist L b a := by
  unfold cdist
  split_ifs <;> omega

/-- Shortcut walk of length `m + 1` from a chord `G.Adj (v a) (v (a + m))`. -/
private lemma exists_periodicWalk_add_one {V : Type*} {G : SimpleGraph V} {L : ℕ} {v : ℕ → V}
    (hv : IsPeriodicWalk G L v) {a m : ℕ} (hm : 0 < m) (hadj : G.Adj (v a) (v (a + m))) :
    ∃ u : ℕ → V, IsPeriodicWalk G (m + 1) u := by
  let seg : ℕ → V := fun t => if t ≤ m then v (a + t) else v a
  refine ⟨fun i => seg (i % (m + 1)), isPeriodicWalk_of_segment (by omega) ?_ ?_⟩
  · simp [seg]
  · intro i hi
    by_cases hlt : i < m
    · have h1 : i ≤ m := by omega
      have h2 : i + 1 ≤ m := by omega
      simp only [seg, h1, h2, ↓reduceIte]
      simpa [Nat.add_assoc] using hv.2.2 (a + i)
    · have heq : i = m := by omega
      subst heq
      simp only [seg, le_refl, ↓reduceIte, show ¬ i + 1 ≤ i by omega]
      exact hadj.symm

/-- Shortcut walk of length `m + 2` from a common neighbor `w` of `v a` and `v (a + m)`. -/
private lemma exists_periodicWalk_add_two {V : Type*} {G : SimpleGraph V} {L : ℕ} {v : ℕ → V}
    (hv : IsPeriodicWalk G L v) {a m : ℕ} {w : V}
    (h1 : G.Adj w (v a)) (h2 : G.Adj w (v (a + m))) :
    ∃ u : ℕ → V, IsPeriodicWalk G (m + 2) u := by
  let seg : ℕ → V := fun t => if t = 0 then w else if t ≤ m + 1 then v (a + (t - 1)) else w
  refine ⟨fun i => seg (i % (m + 2)), isPeriodicWalk_of_segment (by omega) ?_ ?_⟩
  · simp [seg]
  · intro i hi
    by_cases h0 : i = 0
    · subst h0
      simp [seg, h1]
    · by_cases hlt : i < m + 1
      · have hi1 : i ≤ m + 1 := by omega
        have hi2 : i + 1 ≤ m + 1 := by omega
        have hi0 : i + 1 ≠ 0 := by omega
        simp only [seg, h0, hi1, hi0, hi2, ↓reduceIte, Nat.add_sub_cancel]
        have hstep : a + (i - 1) + 1 = a + i := by omega
        rw [← hstep]
        exact hv.2.2 (a + (i - 1))
      · have heq : i = m + 1 := by omega
        subst heq
        simp only [seg, show m + 1 ≠ 0 by omega, le_refl, show m + 1 + 1 ≠ 0 by omega,
          show ¬ m + 1 + 1 ≤ m + 1 by omega, ↓reduceIte, Nat.add_sub_cancel]
        exact h2.symm

/-- Shortcut walk of length `m + 3` from an edge `w₁ ~ w₂` with `w₁ ~ v a` and `w₂ ~ v (a + m)`. -/
private lemma exists_periodicWalk_add_three {V : Type*} {G : SimpleGraph V} {L : ℕ} {v : ℕ → V}
    (hv : IsPeriodicWalk G L v) {a m : ℕ} {w₁ w₂ : V}
    (h12 : G.Adj w₁ w₂) (h1 : G.Adj w₁ (v a)) (h2 : G.Adj w₂ (v (a + m))) :
    ∃ u : ℕ → V, IsPeriodicWalk G (m + 3) u := by
  let seg : ℕ → V := fun t =>
    if t = 0 then w₁
    else if t ≤ m + 1 then v (a + (t - 1))
    else if t = m + 2 then w₂
    else w₁
  refine ⟨fun i => seg (i % (m + 3)), isPeriodicWalk_of_segment (by omega) ?_ ?_⟩
  · simp [seg]
  · intro i hi
    by_cases h0 : i = 0
    · subst h0
      simp [seg, h1]
    · by_cases hlt : i < m + 1
      · have hi1 : i ≤ m + 1 := by omega
        have hi2 : i + 1 ≤ m + 1 := by omega
        have hi0 : i + 1 ≠ 0 := by omega
        simp only [seg, h0, hi1, hi0, hi2, ↓reduceIte, Nat.add_sub_cancel]
        have hstep : a + (i - 1) + 1 = a + i := by omega
        rw [← hstep]
        exact hv.2.2 (a + (i - 1))
      · by_cases hm1 : i = m + 1
        · subst hm1
          simp only [seg, show m + 1 ≠ 0 by omega, le_refl, show m + 1 + 1 ≠ 0 by omega,
            show ¬ m + 1 + 1 ≤ m + 1 by omega, ↓reduceIte, Nat.add_sub_cancel]
          exact h2.symm
        · have heq : i = m + 2 := by omega
          subst heq
          simp only [seg, show m + 2 ≠ 0 by omega, show ¬ m + 2 ≤ m + 1 by omega,
            show m + 2 + 1 ≠ 0 by omega, show ¬ m + 2 + 1 ≤ m + 1 by omega,
            show m + 2 + 1 ≠ m + 2 by omega, ↓reduceIte]
          exact h12.symm

/-- Shortest odd closed walk is chordless: adjacent walk vertices are at cyclic distance `1`. -/
private lemma cdist_eq_one_of_adj {V : Type*} {G : SimpleGraph V} {k : ℕ} {v : ℕ → V}
    (hv : IsPeriodicWalk G (2 * k + 1) v)
    (hmin : ∀ m < 2 * k + 1, Odd m → ¬ ∃ u : ℕ → V, IsPeriodicWalk G m u)
    {a b : ℕ} (ha : a < 2 * k + 1) (hb : b < 2 * k + 1) (hadj : G.Adj (v a) (v b)) :
    cdist (2 * k + 1) a b = 1 := by
  suffices hle : ∀ x y : ℕ, x < 2 * k + 1 → y < 2 * k + 1 → x ≤ y →
      G.Adj (v x) (v y) → cdist (2 * k + 1) x y = 1 by
    rcases le_total a b with hab | hba
    · exact hle a b ha hb hab hadj
    · rw [cdist_symm]; exact hle b a hb ha hba hadj.symm
  intro x y hx hy hxy h
  have hne : x ≠ y := by
    rintro rfl
    exact G.irrefl h
  set d := y - x
  have hd_pos : 0 < d := by omega
  have hxd : x + d = y := by omega
  have h1 : G.Adj (v x) (v (x + d)) := by rwa [hxd]
  have h2 : G.Adj (v y) (v (y + (2 * k + 1 - d))) := by
    have heq : y + (2 * k + 1 - d) = x + (2 * k + 1) := by omega
    rw [heq, hv.2.1]
    exact h.symm
  by_cases hpar : d % 2 = 0
  · have hodd : Odd (d + 1) := ⟨d / 2, by omega⟩
    have hwalk := exists_periodicWalk_add_one hv hd_pos h1
    have hge : 2 * k + 1 ≤ d + 1 := by
      by_contra hlt
      exact hmin (d + 1) (by omega) hodd hwalk
    unfold cdist
    simp only [hxy, ↓reduceIte]
    omega
  · have hodd : Odd (2 * k + 1 - d + 1) := ⟨(2 * k + 1 - d) / 2, by omega⟩
    have hwalk := exists_periodicWalk_add_one hv (by omega : 0 < 2 * k + 1 - d) h2
    have hge : 2 * k + 1 ≤ 2 * k + 1 - d + 1 := by
      by_contra hlt
      exact hmin (2 * k + 1 - d + 1) (by omega) hodd hwalk
    unfold cdist
    simp only [hxy, ↓reduceIte]
    omega

/-- Shortest odd closed walk constraint 1: any vertex adjacent to `v a` and `v b` has
`cdist a b ∈ {0, 2}` (when `L = 2 * k + 1 ≥ 5`). -/
private lemma cdist_eq_zero_or_two_of_common_neighbor {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {v : ℕ → V} (hk : 2 ≤ k) (hv : IsPeriodicWalk G (2 * k + 1) v)
    (hmin : ∀ m < 2 * k + 1, Odd m → ¬ ∃ u : ℕ → V, IsPeriodicWalk G m u)
    {w : V} {a b : ℕ} (ha : a < 2 * k + 1) (hb : b < 2 * k + 1)
    (hwa : G.Adj w (v a)) (hwb : G.Adj w (v b)) :
    cdist (2 * k + 1) a b = 0 ∨ cdist (2 * k + 1) a b = 2 := by
  suffices hle : ∀ x y : ℕ, x < 2 * k + 1 → y < 2 * k + 1 → x ≤ y →
      G.Adj w (v x) → G.Adj w (v y) →
      cdist (2 * k + 1) x y = 0 ∨ cdist (2 * k + 1) x y = 2 by
    rcases le_total a b with hab | hba
    · exact hle a b ha hb hab hwa hwb
    · rw [cdist_symm]; exact hle b a hb ha hba hwb hwa
  intro x y hx hy hxy hwx hwy
  by_cases heq : x = y
  · left
    subst heq
    unfold cdist
    simp
  · right
    set d := y - x
    have hxd : x + d = y := by omega
    have h1 : G.Adj w (v (x + d)) := by rwa [hxd]
    have h2 : G.Adj w (v (y + (2 * k + 1 - d))) := by
      have heq' : y + (2 * k + 1 - d) = x + (2 * k + 1) := by omega
      rw [heq', hv.2.1]
      exact hwx
    by_cases hpar : d % 2 = 1
    · have hodd : Odd (d + 2) := ⟨(d + 1) / 2, by omega⟩
      have hwalk := exists_periodicWalk_add_two hv hwx h1
      have hge : 2 * k + 1 ≤ d + 2 := by
        by_contra hlt
        exact hmin (d + 2) (by omega) hodd hwalk
      unfold cdist
      simp only [hxy, ↓reduceIte]
      omega
    · have hodd : Odd (2 * k + 1 - d + 2) := ⟨(2 * k + 2 - d) / 2, by omega⟩
      have hwalk := exists_periodicWalk_add_two hv hwy h2
      have hge : 2 * k + 1 ≤ 2 * k + 1 - d + 2 := by
        by_contra hlt
        exact hmin (2 * k + 1 - d + 2) (by omega) hodd hwalk
      unfold cdist
      simp only [hxy, ↓reduceIte]
      omega

/-- Shortest odd closed walk constraint 2: adjacent vertices `w₁ ~ w₂` adjacent to `v a` and `v b`
satisfy `cdist a b ∈ {1, 3}` (when `L = 2 * k + 1 ≥ 7`). -/
private lemma cdist_eq_one_or_three_of_adj_neighbors {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {v : ℕ → V} (hk : 3 ≤ k) (hv : IsPeriodicWalk G (2 * k + 1) v)
    (hmin : ∀ m < 2 * k + 1, Odd m → ¬ ∃ u : ℕ → V, IsPeriodicWalk G m u)
    {w₁ w₂ : V} {a b : ℕ} (ha : a < 2 * k + 1) (hb : b < 2 * k + 1)
    (h12 : G.Adj w₁ w₂) (hw1 : G.Adj w₁ (v a)) (hw2 : G.Adj w₂ (v b)) :
    cdist (2 * k + 1) a b = 1 ∨ cdist (2 * k + 1) a b = 3 := by
  suffices hle : ∀ (u₁ u₂ : V) (x y : ℕ), x < 2 * k + 1 → y < 2 * k + 1 → x ≤ y →
      G.Adj u₁ u₂ → G.Adj u₁ (v x) → G.Adj u₂ (v y) →
      cdist (2 * k + 1) x y = 1 ∨ cdist (2 * k + 1) x y = 3 by
    rcases le_total a b with hab | hba
    · exact hle w₁ w₂ a b ha hb hab h12 hw1 hw2
    · rw [cdist_symm]; exact hle w₂ w₁ b a hb ha hba h12.symm hw2 hw1
  intro u₁ u₂ x y hx hy hxy hu12 hu1 hu2
  by_cases heq : x = y
  · subst heq
    exfalso
    have hwalk := exists_periodicWalk_add_three hv (a := x) (m := 0) hu12 hu1 (by simpa using hu2)
    exact hmin 3 (by omega) ⟨1, by omega⟩ hwalk
  · set d := y - x
    have hxd : x + d = y := by omega
    have h1 : G.Adj u₂ (v (x + d)) := by rwa [hxd]
    have h2 : G.Adj u₁ (v (y + (2 * k + 1 - d))) := by
      have heq' : y + (2 * k + 1 - d) = x + (2 * k + 1) := by omega
      rw [heq', hv.2.1]
      exact hu1
    by_cases hpar : d % 2 = 0
    · have hodd : Odd (d + 3) := ⟨(d + 2) / 2, by omega⟩
      have hwalk := exists_periodicWalk_add_three hv hu12 hu1 h1
      have hge : 2 * k + 1 ≤ d + 3 := by
        by_contra hlt
        exact hmin (d + 3) (by omega) hodd hwalk
      unfold cdist
      simp only [hxy, ↓reduceIte]
      omega
    · have hodd : Odd (2 * k + 1 - d + 3) := ⟨(2 * k + 3 - d) / 2, by omega⟩
      have hwalk := exists_periodicWalk_add_three hv hu12.symm hu2 h2
      have hge : 2 * k + 1 ≤ 2 * k + 1 - d + 3 := by
        by_contra hlt
        exact hmin (2 * k + 1 - d + 3) (by omega) hodd hwalk
      unfold cdist
      simp only [hxy, ↓reduceIte]
      omega

/-- Color assignment on cycle vertices for `L = 2 * k + 1 ≥ 7`. -/
private def colorA (k j : ℕ) : Fin 5 :=
  if j = 0 then 4
  else if j = 2 * k - 1 then 2
  else if j = 2 * k then 3
  else if j % 2 = 1 then 0
  else 1

/-- Color assignment on neighbor-set vertices for `L = 2 * k + 1 ≥ 7`. -/
private def colorN (k i : ℕ) : Fin 5 :=
  if i = 2 * k - 2 ∨ i = 2 * k then 2
  else if i = 2 * k - 1 then 3
  else if i % 2 = 0 then 0
  else 1

private lemma colorA_ne_of_cdist_eq_one {k j₁ j₂ : ℕ} (hk : 3 ≤ k)
    (hj₁ : j₁ < 2 * k + 1) (hj₂ : j₂ < 2 * k + 1) (hd : cdist (2 * k + 1) j₁ j₂ = 1) :
    colorA k j₁ ≠ colorA k j₂ := by
  unfold colorA cdist at *
  split_ifs at * <;> intro h <;> simp_all <;> omega

private lemma colorA_ne_colorN_of_cdist_zero_or_two {k j i : ℕ} (hk : 3 ≤ k)
    (hj : j < 2 * k + 1) (hi : i < 2 * k + 1)
    (hd : cdist (2 * k + 1) j i = 0 ∨ cdist (2 * k + 1) j i = 2) :
    colorA k j ≠ colorN k i := by
  unfold colorA colorN cdist at *
  split_ifs at * <;> intro h <;> simp_all <;> omega

private lemma colorN_ne_of_cdist_one_or_three {k i₁ i₂ : ℕ} (hk : 3 ≤ k)
    (hi₁ : i₁ < 2 * k + 1) (hi₂ : i₂ < 2 * k + 1)
    (hd : cdist (2 * k + 1) i₁ i₂ = 1 ∨ cdist (2 * k + 1) i₁ i₂ = 3) :
    colorN k i₁ ≠ colorN k i₂ := by
  unfold colorN cdist at *
  split_ifs at * <;> intro h <;> simp_all <;> omega

/-- Triangle-free graph cannot have three pairwise adjacent vertices. -/
private lemma not_triangle_of_cliqueFree_three {V : Type*} {G : SimpleGraph V}
    (hcf : G.CliqueFree 3) {a b c : V}
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) : False := by
  classical
  exact hcf {a, b, c} (SimpleGraph.is3Clique_triple_iff.2 ⟨hab, hac, hbc⟩)

/-- Neighborhood of a vertex in a `(t + 1)`-clique-free graph is `t`-clique-free. -/
private lemma cliqueFree_induce_neighborSet {V : Type*} {G : SimpleGraph V} {t : ℕ}
    (hcf : G.CliqueFree (t + 1)) (u : V) :
    (G.induce (G.neighborSet u)).CliqueFree t := by
  classical
  intro s hs
  let s' : Finset V := s.map (.subtype _)
  have hu : u ∉ s' := by
    simp only [s', Finset.mem_map, Function.Embedding.coe_subtype, not_exists, not_and]
    rintro ⟨x, hx⟩ _ hxu
    exact G.irrefl (hxu ▸ hx)
  have hs' : G.IsNClique t s' := (SimpleGraph.isNClique_induce_iff _ _ _).1 hs
  have hins : G.IsNClique (t + 1) (insert u s') := by
    rw [SimpleGraph.isNClique_iff, Finset.coe_insert, SimpleGraph.isClique_insert_of_notMem hu,
      Finset.card_insert_of_notMem hu]
    refine ⟨⟨hs'.1, ?_⟩, by rw [hs'.2]⟩
    intro b hb
    simp only [s', Finset.coe_map, Function.Embedding.coe_subtype, Set.mem_image,
      Finset.mem_coe] at hb
    obtain ⟨⟨x, hx⟩, _, rfl⟩ := hb
    exact hx
  exact hcf (insert u s') hins

/-- Recursive chromatic bound `d(t, 3)` from El-Zahar and Erdős (1985). -/
private def dRec : ℕ → ℕ
  | 0 => 2
  | 1 => 2
  | 2 => 2
  | 3 => 8
  | t + 4 => 3 * dRec (t + 3) + 3

private lemma dRec_pos (t : ℕ) : 1 ≤ dRec t := by
  match t with
  | 0 | 1 | 2 | 3 => decide
  | t + 4 => unfold dRec; omega

private lemma eight_le_dRec {t : ℕ} (ht : 3 ≤ t) : 8 ≤ dRec t := by
  match t with
  | 3 => decide
  | t + 4 =>
    have ih := eight_le_dRec (t := t + 3) (by omega)
    simp only [dRec]
    omega

end Helpers

/--
El-Zahar and Erdős [ElEr85] proved $d(3,3)\leq 8$.
-/
theorem erdos_1111.variants.three_three :
    ∀ (V : Type*) [Finite V] (G : SimpleGraph V),
      8 ≤ G.chromaticNumber → G.CliqueFree 3 →
        ∃ A B : Set V, Anticomplete G A B ∧
          3 ≤ (G.induce A).chromaticNumber ∧ 3 ≤ (G.induce B).chromaticNumber := by
  classical
  intro V _ G hchi hcf
  have hnot2 : ¬ G.Colorable 2 := by
    intro h2
    have hle : G.chromaticNumber ≤ 2 := h2.chromaticNumber_le
    have : (8 : ℕ∞) ≤ 2 := hchi.trans hle
    norm_cast at this
  have hex : ∃ L : ℕ, Odd L ∧ ∃ v : ℕ → V, IsPeriodicWalk G L v :=
    exists_odd_periodicWalk_of_not_colorable_two hnot2
  let L : ℕ := Nat.find hex
  have hL_spec : Odd L ∧ ∃ v : ℕ → V, IsPeriodicWalk G L v := Nat.find_spec hex
  have hL_min : ∀ m < L, Odd m → ¬ ∃ u : ℕ → V, IsPeriodicWalk G m u := by
    intro m hm hOdd
    have h := Nat.find_min hex hm
    exact fun hu => h ⟨hOdd, hu⟩
  obtain ⟨hOddL, v, hv⟩ := hL_spec
  have hL_ne1 : L ≠ 1 := by
    intro h1
    have h01 : G.Adj (v 0) (v 1) := hv.2.2 0
    have h10 : v 1 = v 0 := by simpa [h1] using hv.2.1 0
    rw [h10] at h01
    exact G.irrefl h01
  have hL_ne3 : L ≠ 3 := by
    intro h3
    have h01 : G.Adj (v 0) (v 1) := hv.2.2 0
    have h12 : G.Adj (v 1) (v 2) := hv.2.2 1
    have h23 : G.Adj (v 2) (v 3) := hv.2.2 2
    have h30 : v 3 = v 0 := by simpa [h3] using hv.2.1 0
    rw [h30] at h23
    exact not_triangle_of_cliqueFree_three hcf h01 h23.symm h12
  obtain ⟨k, hL_eq⟩ := hOddL
  have hk2 : 2 ≤ k := by omega
  have hv_k : IsPeriodicWalk G (2 * k + 1) v := by rwa [← hL_eq]
  have hmin_k : ∀ m < 2 * k + 1, Odd m → ¬ ∃ u : ℕ → V, IsPeriodicWalk G m u := by
    rwa [← hL_eq]
  let A : Set V := {x : V | ∃ i < 2 * k + 1, v i = x}
  let NA : Set V := {w : V | w ∉ A ∧ ∃ i < 2 * k + 1, G.Adj w (v i)}
  let U : Set V := A ∪ NA
  let B : Set V := Uᶜ
  have hAnti : Anticomplete G A B := by
    refine ⟨disjoint_compl_right.mono_left Set.subset_union_left, ?_⟩
    rintro a ⟨i, hi, rfl⟩ b hb hab
    have hbA : b ∉ A := fun h => hb (Or.inl h)
    have hbNA : b ∈ NA := ⟨hbA, i, hi, hab.symm⟩
    exact hb (Or.inr hbNA)
  have hchiA : 3 ≤ (G.induce A).chromaticNumber := by
    have hwalkA : IsPeriodicWalk (G.induce A) (2 * k + 1)
        (fun i => ⟨v i, ⟨i % (2 * k + 1), Nat.mod_lt _ (by omega), hv_k.apply_mod i⟩⟩) := by
      refine ⟨by omega, ?_, ?_⟩
      · intro i
        apply Subtype.ext
        exact hv_k.2.1 i
      · intro i
        exact hv_k.2.2 i
    exact le_chromaticNumber_of_not_colorable (not_colorable_two_of_odd_walk ⟨k, rfl⟩ hwalkA)
  have hU5 : (G.induce U).Colorable 5 := by
    by_cases hk : k = 2
    · subst hk
      let col : U → Fin 5 := fun x =>
        if hx : x.1 ∈ A then ⟨hx.choose, hx.choose_spec.1⟩
        else ⟨((x.2.resolve_left hx).2.choose + 4) % 5, Nat.mod_lt _ (by omega)⟩
      refine ⟨SimpleGraph.Coloring.mk col ?_⟩
      intro x y hxy hcol
      by_cases hx : x.1 ∈ A <;> by_cases hy : y.1 ∈ A
      · simp only [col, hx, hy, ↓reduceDIte, Fin.mk.injEq] at hcol
        have hxe : v hx.choose = x.1 := hx.choose_spec.2
        have hye : v hy.choose = y.1 := hy.choose_spec.2
        have hEq : x.1 = y.1 := by rw [← hxe, ← hye, hcol]
        have hxy' : G.Adj x.1 y.1 := hxy
        exact G.irrefl (hEq ▸ hxy')
      · simp only [col, hx, hy, ↓reduceDIte, Fin.mk.injEq] at hcol
        set i := hx.choose
        set j := (y.2.resolve_left hy).2.choose
        have hi : i < 5 := hx.choose_spec.1
        have hxe : v i = x.1 := hx.choose_spec.2
        have hj : j < 5 := (y.2.resolve_left hy).2.choose_spec.1
        have hyj : G.Adj y.1 (v j) := (y.2.resolve_left hy).2.choose_spec.2
        have hji : v (i + 1) = v j := by
          have hmod : (i + 1) % 5 = j := by omega
          rw [← hv_k.apply_mod (i + 1), hmod]
        have hvivj : G.Adj (v i) (v j) := by rw [← hji]; exact hv_k.2.2 i
        exact not_triangle_of_cliqueFree_three hcf (hxe ▸ hxy) hvivj hyj
      · simp only [col, hx, hy, ↓reduceDIte, Fin.mk.injEq] at hcol
        set i := hy.choose
        set j := (x.2.resolve_left hx).2.choose
        have hi : i < 5 := hy.choose_spec.1
        have hye : v i = y.1 := hy.choose_spec.2
        have hj : j < 5 := (x.2.resolve_left hx).2.choose_spec.1
        have hxj : G.Adj x.1 (v j) := (x.2.resolve_left hx).2.choose_spec.2
        have hji : v (i + 1) = v j := by
          have hmod : (i + 1) % 5 = j := by omega
          rw [← hv_k.apply_mod (i + 1), hmod]
        have hvivj : G.Adj (v i) (v j) := by rw [← hji]; exact hv_k.2.2 i
        exact not_triangle_of_cliqueFree_three hcf (hye ▸ hxy.symm) hvivj hxj
      · simp only [col, hx, hy, ↓reduceDIte, Fin.mk.injEq] at hcol
        set ix := (x.2.resolve_left hx).2.choose
        set iy := (y.2.resolve_left hy).2.choose
        have hix : ix < 5 := (x.2.resolve_left hx).2.choose_spec.1
        have hiy : iy < 5 := (y.2.resolve_left hy).2.choose_spec.1
        have hxj : G.Adj x.1 (v ix) := (x.2.resolve_left hx).2.choose_spec.2
        have hyj : G.Adj y.1 (v iy) := (y.2.resolve_left hy).2.choose_spec.2
        have heq : ix = iy := by omega
        rw [heq] at hxj
        exact not_triangle_of_cliqueFree_three hcf hxy hxj hyj
    · have hk3 : 3 ≤ k := by omega
      let col : U → Fin 5 := fun x =>
        if hx : x.1 ∈ A then colorA k hx.choose
        else colorN k (x.2.resolve_left hx).2.choose
      refine ⟨SimpleGraph.Coloring.mk col ?_⟩
      intro x y hxy
      by_cases hx : x.1 ∈ A <;> by_cases hy : y.1 ∈ A
      · simp only [col, hx, hy, ↓reduceDIte]
        have hd := cdist_eq_one_of_adj hv_k hmin_k hx.choose_spec.1 hy.choose_spec.1
          (by rw [hx.choose_spec.2, hy.choose_spec.2]; exact hxy)
        exact colorA_ne_of_cdist_eq_one hk3 hx.choose_spec.1 hy.choose_spec.1 hd
      · simp only [col, hx, hy, ↓reduceDIte]
        have hwy : G.Adj y.1 (v hx.choose) := by rw [hx.choose_spec.2]; exact hxy.symm
        have hd := cdist_eq_zero_or_two_of_common_neighbor hk2 hv_k hmin_k
          hx.choose_spec.1 (y.2.resolve_left hy).2.choose_spec.1
          hwy (y.2.resolve_left hy).2.choose_spec.2
        exact colorA_ne_colorN_of_cdist_zero_or_two hk3
          hx.choose_spec.1 (y.2.resolve_left hy).2.choose_spec.1 hd
      · simp only [col, hx, hy, ↓reduceDIte]
        have hwx : G.Adj x.1 (v hy.choose) := by rw [hy.choose_spec.2]; exact hxy
        have hd := cdist_eq_zero_or_two_of_common_neighbor hk2 hv_k hmin_k
          hy.choose_spec.1 (x.2.resolve_left hx).2.choose_spec.1
          hwx (x.2.resolve_left hx).2.choose_spec.2
        exact (colorA_ne_colorN_of_cdist_zero_or_two hk3
          hy.choose_spec.1 (x.2.resolve_left hx).2.choose_spec.1 hd).symm
      · simp only [col, hx, hy, ↓reduceDIte]
        have hd := cdist_eq_one_or_three_of_adj_neighbors hk3 hv_k hmin_k
          (x.2.resolve_left hx).2.choose_spec.1 (y.2.resolve_left hy).2.choose_spec.1
          hxy (x.2.resolve_left hx).2.choose_spec.2 (y.2.resolve_left hy).2.choose_spec.2
        exact colorN_ne_of_cdist_one_or_three hk3
          (x.2.resolve_left hx).2.choose_spec.1 (y.2.resolve_left hy).2.choose_spec.1 hd
  have hchiB : 3 ≤ (G.induce B).chromaticNumber := by
    apply le_chromaticNumber_of_not_colorable
    intro hB2
    have hG7 : G.Colorable 7 := colorable_of_union_cover (fun x => Classical.em (x ∈ U)) hU5 hB2
    have hle : G.chromaticNumber ≤ 7 := hG7.chromaticNumber_le
    have : (8 : ℕ∞) ≤ 7 := hchi.trans hle
    norm_cast at this
  exact ⟨A, B, hAnti, hchiA, hchiB⟩

/--
El-Zahar and Erdős [ElEr85] proved the case $c = 3$: $d(t,3)$ exists for every $t$.
-/
theorem erdos_1111.variants.el_zahar_erdos :
    ∀ t : ℕ, 1 ≤ t → ∃ d : ℕ, 1 ≤ d ∧
      ∀ (V : Type*) [Finite V] (G : SimpleGraph V),
        (d : ℕ∞) ≤ G.chromaticNumber → G.CliqueFree t →
          ∃ A B : Set V, Anticomplete G A B ∧
            3 ≤ (G.induce A).chromaticNumber ∧ 3 ≤ (G.induce B).chromaticNumber := by
  intro t ht
  clear ht
  refine ⟨dRec t, dRec_pos t, ?_⟩
  induction t with
  | zero =>
    intro V _ G _ hcf
    exfalso
    exact hcf ∅ (SimpleGraph.isNClique_zero.2 rfl)
  | succ t ih =>
    match t with
    | 0 =>
      intro V _ G hchi hcf
      exfalso
      have hemp : IsEmpty V := ⟨fun v => hcf {v} (SimpleGraph.isNClique_singleton.2 rfl)⟩
      have h0 : G.chromaticNumber = 0 := SimpleGraph.chromaticNumber_eq_zero_of_isEmpty
      rw [h0] at hchi
      simp [dRec] at hchi
    | 1 =>
      intro V _ G hchi hcf
      exfalso
      have hbot : G = ⊥ := by
        ext u v
        simp only [SimpleGraph.bot_adj, iff_false]
        intro huv
        classical
        have h2 : G.IsNClique 2 ({u, v} : Finset V) := by
          rw [SimpleGraph.isNClique_iff, Finset.coe_pair, SimpleGraph.isClique_pair,
            Finset.card_pair huv.ne]
          exact ⟨fun _ => huv, rfl⟩
        exact hcf {u, v} h2
      have h1 : G.Colorable 1 := SimpleGraph.colorable_one_iff.2 hbot
      have hle : G.chromaticNumber ≤ 1 := h1.chromaticNumber_le
      have : (2 : ℕ∞) ≤ 1 := by simpa [dRec] using hchi.trans hle
      norm_cast at this
    | 2 =>
      intro V _ G hchi hcf
      exact erdos_1111.variants.three_three V G (by simpa [dRec] using hchi) hcf
    | t + 3 =>
      classical
      intro V _ G hchi hcf
      by_cases hcf3 : G.CliqueFree 3
      · have h8 : (8 : ℕ∞) ≤ G.chromaticNumber := by
          have h8d : 8 ≤ dRec (t + 4) := eight_le_dRec (by omega)
          exact le_trans (by exact_mod_cast h8d) hchi
        exact erdos_1111.variants.three_three V G h8 hcf3
      · unfold SimpleGraph.CliqueFree at hcf3
        push Not at hcf3
        obtain ⟨s, hs⟩ := hcf3
        obtain ⟨v₀, v₁, v₂, h01, h02, h12, _⟩ := SimpleGraph.is3Clique_iff.1 hs
        have lift_nb : ∀ u : V, (dRec (t + 3) : ℕ∞) ≤ (G.induce (G.neighborSet u)).chromaticNumber →
            ∃ A B : Set V, Anticomplete G A B ∧
              3 ≤ (G.induce A).chromaticNumber ∧ 3 ≤ (G.induce B).chromaticNumber := by
          intro u hu
          have hcfu : (G.induce (G.neighborSet u)).CliqueFree (t + 3) :=
            cliqueFree_induce_neighborSet hcf u
          obtain ⟨A', B', hAnti', hA', hB'⟩ := ih (G.neighborSet u) (G.induce (G.neighborSet u)) hu hcfu
          refine ⟨Subtype.val '' A', Subtype.val '' B', anticomplete_image_val hAnti', ?_, ?_⟩
          · rw [← SimpleGraph.chromaticNumber_congr (induceInduceIso G (G.neighborSet u) A')]
            exact hA'
          · rw [← SimpleGraph.chromaticNumber_congr (induceInduceIso G (G.neighborSet u) B')]
            exact hB'
        by_cases hN0 : (dRec (t + 3) : ℕ∞) ≤ (G.induce (G.neighborSet v₀)).chromaticNumber
        · exact lift_nb v₀ hN0
        by_cases hN1 : (dRec (t + 3) : ℕ∞) ≤ (G.induce (G.neighborSet v₁)).chromaticNumber
        · exact lift_nb v₁ hN1
        by_cases hN2 : (dRec (t + 3) : ℕ∞) ≤ (G.induce (G.neighborSet v₂)).chromaticNumber
        · exact lift_nb v₂ hN2
        have hpos : 1 ≤ dRec (t + 3) := dRec_pos (t + 3)
        have hcol_of_lt : ∀ u : V, ¬ (dRec (t + 3) : ℕ∞) ≤ (G.induce (G.neighborSet u)).chromaticNumber →
            (G.induce (G.neighborSet u)).Colorable (dRec (t + 3) - 1) := by
          intro u hnot
          rw [← SimpleGraph.chromaticNumber_le_iff_colorable]
          have hlt : (G.induce (G.neighborSet u)).chromaticNumber < (dRec (t + 3) : ℕ∞) :=
            lt_of_not_ge hnot
          have hne : (G.induce (G.neighborSet u)).chromaticNumber ≠ ⊤ := ne_top_of_lt hlt
          have hfin : (G.induce (G.neighborSet u)).chromaticNumber =
              ((G.induce (G.neighborSet u)).chromaticNumber.toNat : ℕ∞) :=
            (ENat.natCast_toNat hne).symm
          rw [hfin] at hlt ⊢
          have hlt' : (G.induce (G.neighborSet u)).chromaticNumber.toNat < dRec (t + 3) := by
            exact_mod_cast hlt
          exact_mod_cast (by omega : (G.induce (G.neighborSet u)).chromaticNumber.toNat ≤ dRec (t + 3) - 1)
        have hC0 := hcol_of_lt v₀ hN0
        have hC1 := hcol_of_lt v₁ hN1
        have hC2 := hcol_of_lt v₂ hN2
        let A : Set V := {v₀, v₁, v₂}
        let U : Set V := A ∪ G.neighborSet v₀ ∪ G.neighborSet v₁ ∪ G.neighborSet v₂
        let B : Set V := Uᶜ
        have hAnti : Anticomplete G A B := by
          refine ⟨disjoint_compl_right.mono_left (by intro x hx; exact Or.inl (Or.inl (Or.inl hx))), ?_⟩
          intro a ha b hb hab
          rcases ha with rfl | rfl | rfl
          · exact hb (Or.inl (Or.inl (Or.inr hab)))
          · exact hb (Or.inl (Or.inr hab))
          · exact hb (Or.inr hab)
        have hchiA : 3 ≤ (G.induce A).chromaticNumber := by
          let a₀ : A := ⟨v₀, Or.inl rfl⟩
          let a₁ : A := ⟨v₁, Or.inr (Or.inl rfl)⟩
          let a₂ : A := ⟨v₂, Or.inr (Or.inr rfl)⟩
          have hcl : (G.induce A).IsNClique 3 ({a₀, a₁, a₂} : Finset A) :=
            SimpleGraph.is3Clique_triple_iff.2 ⟨h01, h02, h12⟩
          have hle := hcl.1.card_le_chromaticNumber
          rw [hcl.2] at hle
          exact_mod_cast hle
        have hA3 : (G.induce A).Colorable 3 := by
          refine ⟨SimpleGraph.Coloring.mk
            (fun x => if x.1 = v₀ then (0 : Fin 3) else if x.1 = v₁ then 1 else 2) ?_⟩
          intro x y hxy
          have hx : x.1 = v₀ ∨ x.1 = v₁ ∨ x.1 = v₂ := x.2
          have hy : y.1 = v₀ ∨ y.1 = v₁ ∨ y.1 = v₂ := y.2
          have hne : x.1 ≠ y.1 := G.ne_of_adj hxy
          have h01' : v₀ ≠ v₁ := h01.ne
          have h02' : v₀ ≠ v₂ := h02.ne
          have h12' : v₁ ≠ v₂ := h12.ne
          rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;>
            simp [hx, hy, h01', h01'.symm, h02', h02'.symm, h12', h12'.symm] at hne ⊢
        have hUcol : (G.induce U).Colorable (3 * dRec (t + 3)) := by
          have h1 := colorable_induce_union hA3 hC0
          have h2 := colorable_induce_union h1 hC1
          have h3 := colorable_induce_union h2 hC2
          exact h3.mono (by omega)
        have hchiB : 3 ≤ (G.induce B).chromaticNumber := by
          apply le_chromaticNumber_of_not_colorable
          intro hB2
          have hGcol : G.Colorable (3 * dRec (t + 3) + 2) :=
            colorable_of_union_cover (fun x => Classical.em (x ∈ U)) hUcol hB2
          have hle : G.chromaticNumber ≤ ((3 * dRec (t + 3) + 2 : ℕ) : ℕ∞) :=
            hGcol.chromaticNumber_le
          have hcmp : ((3 * dRec (t + 3) + 3 : ℕ) : ℕ∞) ≤ ((3 * dRec (t + 3) + 2 : ℕ) : ℕ∞) := by
            simpa [dRec] using hchi.trans hle
          have : 3 * dRec (t + 3) + 3 ≤ 3 * dRec (t + 3) + 2 := by exact_mod_cast hcmp
          omega
        exact ⟨A, B, hAnti, hchiA, hchiB⟩

end Erdos1111
