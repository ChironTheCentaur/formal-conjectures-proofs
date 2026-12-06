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
public import FormalConjecturesProofs.BondyLongestCyclesFC

@[expose] public section

set_option autoImplicit false

/-!
# Erdős Problem 751: Bondy–Vince Theorem and 4-Chromatic Graphs

This file proves the three remaining theorems for Erdős Problem 751:
- `Erdos751.erdos_751.variants.bondy_vince` (Bondy–Vince 1998): every finite graph with minimum
  degree at least `3` has two cycles whose lengths differ by `1` or `2`.
- `Erdos751.erdos_751.parts.i`: no graph family of chromatic number `4` can have arbitrarily large
  gaps between consecutive cycle lengths (for arbitrary vertex types `V : Type`, via de Bruijn–Erdős
  compactness and Bondy–Vince).
- `Erdos751.erdos_751.parts.ii`: the girth variant of `erdos_751.parts.i`.
-/

namespace Erdos751

open SimpleGraph

/-! ### Section 1: List-based simple paths, cycles, and splicing -/

private structure IsSimplePath {W : Type*} (G : SimpleGraph W) (l : List W) : Prop where
  nodup : l.Nodup
  chain : l.IsChain G.Adj
  nonempty : l ≠ []

private def IsUVPath {W : Type*} (G : SimpleGraph W) (u v : W) (l : List W) : Prop :=
  IsSimplePath G l ∧ l.head? = some u ∧ l.getLast? = some v

private structure IsSimpleCycle {W : Type*} (G : SimpleGraph W) (l : List W) : Prop where
  three_le : 3 ≤ l.length
  nodup : l.Nodup
  chain : l.IsChain G.Adj
  close : G.Adj (l.getLast (by intro h; simp [h] at three_le))
    (l.head (by intro h; simp [h] at three_le))

private def HasCloseCycles {W : Type*} (G : SimpleGraph W) : Prop :=
  ∃ m ∈ G.cycleLengths, ∃ m' ∈ G.cycleLengths, m < m' ∧ m' ≤ m + 2

private def HasClosePaths {W : Type*} (G : SimpleGraph W) (x y : W) : Prop :=
  ∃ p₁ p₂ : List W, IsUVPath G x y p₁ ∧ IsUVPath G x y p₂ ∧
    p₁.length < p₂.length ∧ p₂.length ≤ p₁.length + 2

private lemma IsSimplePath.length_pos {W : Type*} {G : SimpleGraph W} {l : List W}
    (hp : IsSimplePath G l) : 0 < l.length :=
  List.length_pos_of_ne_nil hp.nonempty

private lemma IsSimplePath.length_le_card {W : Type*} [Fintype W] {G : SimpleGraph W} {l : List W}
    (hp : IsSimplePath G l) : l.length ≤ Fintype.card W := by
  simpa using hp.nodup.length_le_card

private lemma IsSimplePath.adj_getElem {W : Type*} {G : SimpleGraph W} {l : List W}
    (hp : IsSimplePath G l) {i : ℕ} (hi : i + 1 < l.length) :
    G.Adj l[i] l[i + 1] :=
  (List.isChain_iff_getElem.mp hp.chain) i hi

private lemma IsSimplePath.of_le {W : Type*} {G H : SimpleGraph W} (hle : G ≤ H)
    {l : List W} (hp : IsSimplePath G l) : IsSimplePath H l where
  nodup := hp.nodup
  chain := List.isChain_iff_getElem.mpr fun _ hi => hle (hp.adj_getElem hi)
  nonempty := hp.nonempty

private lemma IsUVPath.of_le {W : Type*} {G H : SimpleGraph W} (hle : G ≤ H)
    {u v : W} {l : List W} (hp : IsUVPath G u v l) : IsUVPath H u v l :=
  ⟨hp.1.of_le hle, hp.2.1, hp.2.2⟩

private lemma IsSimplePath.reverse {W : Type*} {G : SimpleGraph W} {l : List W}
    (hp : IsSimplePath G l) : IsSimplePath G l.reverse where
  nodup := List.nodup_reverse.mpr hp.nodup
  chain := by
    rw [List.isChain_iff_getElem]
    intro i hi
    rw [List.length_reverse] at hi
    rw [List.getElem_reverse, List.getElem_reverse]
    have hlt : l.length - 1 - (i + 1) + 1 < l.length := by omega
    have hadj := hp.adj_getElem hlt
    have heq : l[l.length - 1 - (i + 1) + 1]'hlt = l[l.length - 1 - i]'(by omega) := by
      congr 1; omega
    rw [heq] at hadj
    exact hadj.symm
  nonempty := by simpa using hp.nonempty

private lemma IsUVPath.reverse {W : Type*} {G : SimpleGraph W} {u v : W} {l : List W}
    (hp : IsUVPath G u v l) : IsUVPath G v u l.reverse :=
  ⟨hp.1.reverse, by simpa using hp.2.2, by simpa using hp.2.1⟩

private lemma IsSimplePath.take {W : Type*} {G : SimpleGraph W} {l : List W}
    (hp : IsSimplePath G l) {k : ℕ} (hk : 0 < k) : IsSimplePath G (l.take k) where
  nodup := hp.nodup.take
  chain := by
    rw [List.isChain_iff_getElem]
    intro i hi
    have hik : i + 1 < k ∧ i + 1 < l.length := by
      rw [List.length_take] at hi; omega
    simp only [List.getElem_take]
    exact hp.adj_getElem hik.2
  nonempty := by
    intro h
    have := congrArg List.length h
    simp only [List.length_take, List.length_nil] at this
    have := hp.length_pos
    omega

private lemma IsSimplePath.drop {W : Type*} {G : SimpleGraph W} {l : List W}
    (hp : IsSimplePath G l) {k : ℕ} (hk : k < l.length) : IsSimplePath G (l.drop k) where
  nodup := hp.nodup.drop
  chain := by
    rw [List.isChain_iff_getElem]
    intro i hi
    rw [List.length_drop] at hi
    simp only [List.getElem_drop]
    have hlt : k + i + 1 < l.length := by omega
    simpa [Nat.add_assoc] using hp.adj_getElem hlt
  nonempty := by
    intro h
    have := congrArg List.length h
    simp only [List.length_drop, List.length_nil] at this
    omega

private lemma IsSimplePath.cons {W : Type*} {G : SimpleGraph W} {l : List W} {x : W}
    (hp : IsSimplePath G l) (hx : x ∉ l) (hadj : G.Adj x (l.head hp.nonempty)) :
    IsSimplePath G (x :: l) where
  nodup := List.nodup_cons.mpr ⟨hx, hp.nodup⟩
  chain := by
    cases l with
    | nil => exact absurd rfl hp.nonempty
    | cons a t =>
      exact List.IsChain.cons_cons hadj hp.chain
  nonempty := List.cons_ne_nil _ _

private lemma IsSimplePath.concat {W : Type*} {G : SimpleGraph W} {l : List W} {x : W}
    (hp : IsSimplePath G l) (hx : x ∉ l) (hadj : G.Adj (l.getLast hp.nonempty) x) :
    IsSimplePath G (l ++ [x]) := by
  have hrev : IsSimplePath G (x :: l.reverse) := by
    refine hp.reverse.cons (by simpa using hx) ?_
    rw [List.head_reverse]
    exact hadj.symm
  simpa [List.reverse_cons] using hrev.reverse

private lemma IsSimplePath.map {W W' : Type*} {G : SimpleGraph W} {H : SimpleGraph W'}
    (f : G →g H) (hf : Function.Injective f) {l : List W} (hp : IsSimplePath G l) :
    IsSimplePath H (l.map f) where
  nodup := hp.nodup.map hf
  chain := by
    rw [List.isChain_iff_getElem]
    intro i hi
    rw [List.length_map] at hi
    simp only [List.getElem_map]
    exact f.map_rel (hp.adj_getElem hi)
  nonempty := by simpa using hp.nonempty

private lemma IsUVPath.map {W W' : Type*} {G : SimpleGraph W} {H : SimpleGraph W'}
    (f : G →g H) (hf : Function.Injective f) {u v : W} {l : List W} (hp : IsUVPath G u v l) :
    IsUVPath H (f u) (f v) (l.map f) :=
  ⟨hp.1.map f hf, by simp [List.head?_map, hp.2.1], by simp [List.getLast?_map, hp.2.2]⟩

private lemma head?_eq_some_iff_getElem {W : Type*} {l : List W} {u : W} (hne : l ≠ []) :
    l.head? = some u ↔ l[0]'(List.length_pos_of_ne_nil hne) = u := by
  cases l with
  | nil => exact absurd rfl hne
  | cons a t => simp

private lemma getLast?_eq_some_iff_getElem {W : Type*} {l : List W} {v : W} (hne : l ≠ []) :
    l.getLast? = some v ↔ l[l.length - 1]'(by have := List.length_pos_of_ne_nil hne; omega) = v := by
  rw [List.getLast?_eq_some_getLast hne, Option.some.injEq, List.getLast_eq_getElem]

private lemma IsUVPath.mem_left {W : Type*} {G : SimpleGraph W} {u v : W} {l : List W}
    (hp : IsUVPath G u v l) : u ∈ l :=
  List.mem_of_head? hp.2.1

private lemma IsUVPath.mem_right {W : Type*} {G : SimpleGraph W} {u v : W} {l : List W}
    (hp : IsUVPath G u v l) : v ∈ l :=
  List.mem_of_getLast? hp.2.2

private lemma IsUVPath.two_le_length {W : Type*} {G : SimpleGraph W} {u v : W} {l : List W}
    (hp : IsUVPath G u v l) (huv : u ≠ v) : 2 ≤ l.length := by
  match l, hp with
  | [], ⟨h, _, _⟩ => exact absurd rfl h.nonempty
  | [a], ⟨_, h1, h2⟩ =>
    simp at h1 h2
    exact absurd (h1.symm.trans h2) huv
  | a :: b :: t, _ => simp

private lemma IsUVPath.append_at_shared {W : Type*} {G : SimpleGraph W} {a b c : W}
    {l₁ l₂ : List W} (h₁ : IsUVPath G a b l₁) (h₂ : IsUVPath G b c l₂)
    (hdisj : ∀ z ∈ l₁, z ∈ l₂ → z = b) :
    IsUVPath G a c (l₁ ++ l₂.tail) := by
  cases l₂ with
  | nil => exact absurd rfl h₂.1.nonempty
  | cons x t =>
    have hxb : x = b := by simpa using h₂.2.1
    subst hxb
    simp only [List.tail_cons]
    have hnodup : (l₁ ++ t).Nodup := by
      rw [List.nodup_append]
      refine ⟨h₁.1.nodup, (List.nodup_cons.mp h₂.1.nodup).2, ?_⟩
      intro z₁ hz₁ z₂ hz₂ heq
      subst heq
      have hzb : z₁ = x := hdisj z₁ hz₁ (List.mem_cons_of_mem _ hz₂)
      subst hzb
      exact (List.nodup_cons.mp h₂.1.nodup).1 hz₂
    have hchain : (l₁ ++ t).IsChain G.Adj := by
      cases t with
      | nil => simpa using h₁.1.chain
      | cons y s =>
        have hxy : G.Adj x y := (List.isChain_cons_cons.mp h₂.1.chain).1
        have hys : (y :: s).IsChain G.Adj := (List.isChain_cons_cons.mp h₂.1.chain).2
        rw [List.isChain_append]
        refine ⟨h₁.1.chain, hys, ?_⟩
        intro z hz w hw
        have hzx : z = x := by
          rw [h₁.2.2] at hz; exact Option.some.inj hz.symm
        have hwy : w = y := by
          simpa using hw.symm
        subst hzx; subst hwy; exact hxy
    refine ⟨⟨hnodup, hchain, by simp [h₁.1.nonempty]⟩, ?_, ?_⟩
    · rw [List.head?_append_of_ne_nil _ h₁.1.nonempty]
      exact h₁.2.1
    · cases t with
      | nil =>
        have hxc : x = c := by simpa using h₂.2.2
        subst hxc
        simpa using h₁.2.2
      | cons y s =>
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
        simpa using h₂.2.2

private lemma exists_isUVPath_of_reachable {W : Type*} [DecidableEq W] {G : SimpleGraph W}
    {u v : W} (h : G.Reachable u v) : ∃ l : List W, IsUVPath G u v l := by
  obtain ⟨w⟩ := h
  let p := w.toPath
  refine ⟨p.1.support, ⟨p.2.support_nodup, p.1.isChain_adj_support, p.1.support_ne_nil⟩, ?_, ?_⟩
  · rw [List.head?_eq_some_head p.1.support_ne_nil, SimpleGraph.Walk.head_support]
  · rw [List.getLast?_eq_some_getLast p.1.support_ne_nil, SimpleGraph.Walk.getLast_support]

private lemma simplePath_to_walk {W : Type*} {G : SimpleGraph W} :
    ∀ (l : List W) (hp : IsSimplePath G l),
      ∃ (w : G.Walk (l.head hp.nonempty) (l.getLast hp.nonempty)),
        w.support = l ∧ w.length = l.length - 1
  | [], hp => absurd rfl hp.nonempty
  | [a], _ => ⟨SimpleGraph.Walk.nil, rfl, rfl⟩
  | a :: b :: t, hp => by
    have hadj : G.Adj a b := (List.isChain_cons_cons.mp hp.chain).1
    have hp' : IsSimplePath G (b :: t) :=
      ⟨(List.nodup_cons.mp hp.nodup).2, (List.isChain_cons_cons.mp hp.chain).2, List.cons_ne_nil _ _⟩
    obtain ⟨w, hsupp, hlen⟩ := simplePath_to_walk (b :: t) hp'
    refine ⟨SimpleGraph.Walk.cons hadj w, ?_, ?_⟩
    · change a :: w.support = a :: b :: t
      rw [hsupp]
    · change w.length + 1 = (a :: b :: t).length - 1
      rw [hlen]
      simp only [List.length_cons]
      omega

private lemma walk_mem_edges_iff {W : Type*} {G : SimpleGraph W} {u v : W}
    (w : G.Walk u v) (e : Sym2 W) :
    e ∈ w.edges →
      ∃ (i : ℕ) (hi : i + 1 < w.support.length), e = s(w.support[i], w.support[i + 1]) := by
  induction w with
  | nil => simp
  | @cons a b c hadj w ih =>
    intro hmem
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem
    rcases hmem with rfl | htail
    · refine ⟨0, by simp [SimpleGraph.Walk.length_support], ?_⟩
      simp [SimpleGraph.Walk.support_cons]
    · obtain ⟨i, hi, heq⟩ := ih htail
      refine ⟨i + 1, by simp only [SimpleGraph.Walk.support_cons, List.length_cons]; omega, ?_⟩
      simpa [SimpleGraph.Walk.support_cons] using heq

private lemma isSimpleCycle_to_cycleLengths {W : Type*} {G : SimpleGraph W} {l : List W}
    (hc : IsSimpleCycle G l) : l.length ∈ G.cycleLengths := by
  have h3 := hc.three_le
  have hne : l ≠ [] := by intro h; simp [h] at h3
  have hp : IsSimplePath G l := ⟨hc.nodup, hc.chain, hne⟩
  obtain ⟨w, hsupp, hlen⟩ := simplePath_to_walk l hp
  let cyc : G.Walk (l.getLast hne) (l.getLast hne) := SimpleGraph.Walk.cons hc.close w
  refine ⟨l.getLast hne, cyc, ?_, ?_⟩
  · rw [SimpleGraph.Walk.isCycle_def]
    have hpath : w.IsPath := SimpleGraph.Walk.IsPath.mk' (by rw [hsupp]; exact hc.nodup)
    have hnotmem : s(l.getLast hne, l.head hne) ∉ w.edges := by
      intro hmem
      obtain ⟨i, hi, heq⟩ := walk_mem_edges_iff w _ hmem
      have hi' : i + 1 < l.length := by rwa [hsupp] at hi
      have heq' : s(l.getLast hne, l.head hne) = s(l[i], l[i + 1]) := by
        simpa [hsupp] using heq
      have hhead : l.head hne = l[0]'(by omega) := List.head_eq_getElem_zero hne
      have hlast : l.getLast hne = l[l.length - 1]'(by omega) := List.getLast_eq_getElem hne
      rw [hhead, hlast, Sym2.eq_iff] at heq'
      rcases heq' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hi1 := (List.Nodup.getElem_inj_iff hc.nodup).mp h1
        have hi2 := (List.Nodup.getElem_inj_iff hc.nodup).mp h2
        omega
      · have hi1 := (List.Nodup.getElem_inj_iff hc.nodup).mp h1
        have hi2 := (List.Nodup.getElem_inj_iff hc.nodup).mp h2
        omega
    refine ⟨?_, (by intro h; simp [cyc] at h), ?_⟩
    · rw [SimpleGraph.Walk.isTrail_def, SimpleGraph.Walk.edges_cons, List.nodup_cons]
      exact ⟨hnotmem, hpath.isTrail.edges_nodup⟩
    · simp [cyc, hsupp, hc.nodup]
  · simp only [cyc, SimpleGraph.Walk.length_cons, hlen]
    omega

private lemma cycle_of_two_disjoint_uvPaths {W : Type*} {G : SimpleGraph W} {u v : W}
    {p₁ p₂ : List W} (h₁ : IsUVPath G u v p₁) (h₂ : IsUVPath G u v p₂)
    (hdisj : ∀ z ∈ p₁, z ∈ p₂ → z = u ∨ z = v)
    (hlen : 5 ≤ p₁.length + p₂.length) :
    ∃ cyc : List W, IsSimpleCycle G cyc ∧ cyc.length = p₁.length + p₂.length - 2 ∧
      (∀ z, z ∈ cyc ↔ z ∈ p₁ ∨ z ∈ p₂) := by
  have huv : u ≠ v := by
    intro heq; subst heq
    have hp1 : p₁.length = 1 := by
      cases p₁ with
      | nil => exact absurd rfl h₁.1.nonempty
      | cons a t =>
        cases t with
        | nil => rfl
        | cons b s =>
          have ha : a = u := by simpa using h₁.2.1
          have hl : (a :: b :: s).getLast (List.cons_ne_nil _ _) = u := by
            simpa [List.getLast?_eq_some_getLast] using h₁.2.2
          have hmem : (a :: b :: s).getLast (List.cons_ne_nil _ _) ∈ b :: s := by
            simp [List.getLast_mem]
          rw [hl, ← ha] at hmem
          exact absurd hmem (List.nodup_cons.mp h₁.1.nodup).1
    have hp2 : p₂.length = 1 := by
      cases p₂ with
      | nil => exact absurd rfl h₂.1.nonempty
      | cons a t =>
        cases t with
        | nil => rfl
        | cons b s =>
          have ha : a = u := by simpa using h₂.2.1
          have hl : (a :: b :: s).getLast (List.cons_ne_nil _ _) = u := by
            simpa [List.getLast?_eq_some_getLast] using h₂.2.2
          have hmem : (a :: b :: s).getLast (List.cons_ne_nil _ _) ∈ b :: s := by
            simp [List.getLast_mem]
          rw [hl, ← ha] at hmem
          exact absurd hmem (List.nodup_cons.mp h₂.1.nodup).1
    omega
  have h1_ge : 2 ≤ p₁.length := h₁.two_le_length huv
  have h2_ge : 2 ≤ p₂.length := h₂.two_le_length huv
  let q := p₂.reverse.tail.dropLast
  have hq_len : q.length = p₂.length - 2 := by
    simp only [q, List.length_dropLast, List.length_tail, List.length_reverse]
    omega
  have hrev_nodup : p₂.reverse.Nodup := List.nodup_reverse.mpr h₂.1.nodup
  have hq_sub : ∀ z ∈ q, z ∈ p₂ ∧ z ≠ u ∧ z ≠ v := by
    intro z hz
    have hz_tail : z ∈ p₂.reverse.tail := List.mem_of_mem_dropLast hz
    have hz_rev : z ∈ p₂.reverse := List.mem_of_mem_tail hz_tail
    have hz_p2 : z ∈ p₂ := List.mem_reverse.mp hz_rev
    have hzv : z ≠ v := by
      intro heq; subst z
      cases hpr : p₂.reverse with
      | nil => exact absurd hpr (by simpa using h₂.1.nonempty)
      | cons a t =>
        have hav : a = v := by
          have := h₂.2.2
          rw [← List.head?_reverse, hpr] at this
          simpa using this
        subst a
        rw [hpr] at hz_tail hrev_nodup
        exact (List.nodup_cons.mp hrev_nodup).1 hz_tail
    have hzu : z ≠ u := by
      intro heq; subst z
      have hlast : p₂.reverse.tail.getLast? = some u := by
        cases hpr : p₂.reverse with
        | nil => exact absurd hpr (by simpa using h₂.1.nonempty)
        | cons a t =>
          cases t with
          | nil =>
            have := congrArg List.length hpr
            simp at this; omega
          | cons b s =>
            have := h₂.2.1
            rw [← List.getLast?_reverse, hpr] at this
            simpa using this
      have hne_t : p₂.reverse.tail ≠ [] := by
        intro h; rw [h] at hlast; simp at hlast
      have h_eq : p₂.reverse.tail = q ++ [u] := by
        have := List.dropLast_append_getLast hne_t
        have hgl : p₂.reverse.tail.getLast hne_t = u := by
          rw [List.getLast?_eq_some_getLast hne_t] at hlast
          exact Option.some.inj hlast
        rw [hgl] at this
        exact this.symm
      have hnd : p₂.reverse.tail.Nodup := hrev_nodup.tail
      rw [h_eq, List.nodup_append] at hnd
      exact hnd.2.2 u hz u (by simp) rfl
    exact ⟨hz_p2, hzu, hzv⟩
  have hmem_p2 : ∀ z ∈ p₂, z = u ∨ z = v ∨ z ∈ q := by
    intro z hz
    by_cases hzu : z = u
    · exact Or.inl hzu
    by_cases hzv : z = v
    · exact Or.inr (Or.inl hzv)
    right; right
    have hz_rev : z ∈ p₂.reverse := List.mem_reverse.mpr hz
    have hz_tail : z ∈ p₂.reverse.tail := by
      cases hpr : p₂.reverse with
      | nil => rw [hpr] at hz_rev; simp at hz_rev
      | cons a t =>
        have hav : a = v := by
          have := h₂.2.2
          rw [← List.head?_reverse, hpr] at this
          simpa using this
        rw [hpr] at hz_rev
        rcases List.mem_cons.mp hz_rev with rfl | ht
        · exact absurd hav hzv
        · exact ht
    have hne_t : p₂.reverse.tail ≠ [] := by
      intro h; rw [h] at hz_tail; simp at hz_tail
    have h_eq : p₂.reverse.tail = q ++ [p₂.reverse.tail.getLast hne_t] :=
      (List.dropLast_append_getLast hne_t).symm
    have hgl : p₂.reverse.tail.getLast hne_t = u := by
      have h1 : p₂.reverse.tail.getLast? = some u := by
        cases hpr : p₂.reverse with
        | nil => exact absurd hpr (by simpa using h₂.1.nonempty)
        | cons a t =>
          cases t with
          | nil =>
            have := congrArg List.length hpr
            simp at this; omega
          | cons b s =>
            have := h₂.2.1
            rw [← List.getLast?_reverse, hpr] at this
            simpa using this
      rw [List.getLast?_eq_some_getLast hne_t] at h1
      exact Option.some.inj h1
    rw [h_eq, hgl] at hz_tail
    rcases List.mem_append.mp hz_tail with hq' | hu'
    · exact hq'
    · simp at hu'; exact absurd hu' hzu
  have hc_len : (p₁ ++ q).length = p₁.length + p₂.length - 2 := by
    simp [hq_len]; omega
  have hc_nodup : (p₁ ++ q).Nodup := by
    rw [List.nodup_append]
    refine ⟨h₁.1.nodup, hrev_nodup.tail.sublist (List.dropLast_sublist _), ?_⟩
    intro z₁ hz₁ z₂ hz₂ heq
    subst heq
    obtain ⟨hz_p2, hzu, hzv⟩ := hq_sub z₁ hz₂
    rcases hdisj z₁ hz₁ hz_p2 with rfl | rfl
    · exact hzu rfl
    · exact hzv rfl
  have hp2_rev_eq : p₂.reverse = v :: (q ++ [u]) := by
    cases hpr : p₂.reverse with
    | nil => exact absurd hpr (by simpa using h₂.1.nonempty)
    | cons a t =>
      have hav : a = v := by
        have := h₂.2.2
        rw [← List.head?_reverse, hpr] at this
        simpa using this
      subst a
      have hne_t : t ≠ [] := by
        intro h; subst h
        have := congrArg List.length hpr
        simp at this; omega
      have hgl : t.getLast hne_t = u := by
        have h1 := h₂.2.1
        rw [← List.getLast?_reverse, hpr] at h1
        cases t with
        | nil => exact absurd rfl hne_t
        | cons b s =>
          simp only [List.getLast?_cons_cons] at h1
          rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at h1
          exact Option.some.inj h1
      have hqt : q = t.dropLast := by simp [q, hpr]
      rw [hqt, ← hgl, List.dropLast_append_getLast hne_t]
  have hp2_rev_chain : (v :: (q ++ [u])).IsChain G.Adj := by
    rw [← hp2_rev_eq]; exact h₂.1.reverse.chain
  have hc_chain : (p₁ ++ q).IsChain G.Adj := by
    by_cases hq_nil : q = []
    · simpa [hq_nil] using h₁.1.chain
    · obtain ⟨b, s, hq⟩ := List.exists_cons_of_ne_nil hq_nil
      rw [hq] at hp2_rev_chain ⊢
      have hvb : G.Adj v b := (List.isChain_cons_cons.mp hp2_rev_chain).1
      have hbs : (b :: s).IsChain G.Adj := by
        have h1 := (List.isChain_cons_cons.mp hp2_rev_chain).2
        have h2 : ((b :: s) ++ [u]).IsChain G.Adj := by simpa using h1
        exact (List.isChain_append.mp h2).1
      rw [List.isChain_append]
      refine ⟨h₁.1.chain, hbs, ?_⟩
      intro z hz w hw
      have hzv : z = v := by
        rw [h₁.2.2] at hz; exact Option.some.inj hz.symm
      have hwb : w = b := by simpa using hw.symm
      subst hzv; subst hwb; exact hvb
  have hne_pq : p₁ ++ q ≠ [] := by simp [h₁.1.nonempty]
  have hc_close : G.Adj ((p₁ ++ q).getLast (by intro h; simp [h] at hc_len; omega))
      ((p₁ ++ q).head (by intro h; simp [h] at hc_len; omega)) := by
    have hhead : (p₁ ++ q).head hne_pq = u := by
      have h1 : (p₁ ++ q).head? = some u := by
        rw [List.head?_append_of_ne_nil _ h₁.1.nonempty]; exact h₁.2.1
      rw [List.head?_eq_some_head hne_pq] at h1; exact Option.some.inj h1
    rw [hhead]
    by_cases hq_nil : q = []
    · have hchain0 : ([v, u]).IsChain G.Adj := by simpa [hq_nil] using hp2_rev_chain
      have hvu : G.Adj v u := (List.isChain_cons_cons.mp hchain0).1
      have hlast : (p₁ ++ q).getLast hne_pq = v := by
        have h1 : (p₁ ++ q).getLast? = some v := by simpa [hq_nil] using h₁.2.2
        rw [List.getLast?_eq_some_getLast hne_pq] at h1; exact Option.some.inj h1
      rw [hlast]; exact hvu
    · obtain ⟨b, s, hq⟩ := List.exists_cons_of_ne_nil hq_nil
      have hchain_q : (v :: ((b :: s) ++ [u])).IsChain G.Adj := by simpa [hq] using hp2_rev_chain
      have h2 : ((b :: s) ++ [u]).IsChain G.Adj := (List.isChain_cons_cons.mp hchain_q).2
      have hlast_adj : G.Adj ((b :: s).getLast (List.cons_ne_nil _ _)) u := by
        have hrel := (List.isChain_append.mp h2).2.2
        exact hrel _ (List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)) u (by simp)
      have hlast_eq : (p₁ ++ q).getLast hne_pq = (b :: s).getLast (List.cons_ne_nil _ _) := by
        have h1 : (p₁ ++ q).getLast? = (b :: s).getLast? := by
          rw [hq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
        rw [List.getLast?_eq_some_getLast hne_pq, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at h1
        exact Option.some.inj h1
      rw [hlast_eq]; exact hlast_adj
  refine ⟨p₁ ++ q, ⟨by omega, hc_nodup, hc_chain, hc_close⟩, hc_len, ?_⟩
  intro z
  constructor
  · intro hz
    rcases List.mem_append.mp hz with h | h
    · exact Or.inl h
    · exact Or.inr (hq_sub z h).1
  · intro hz
    rcases hz with h | h
    · exact List.mem_append_left _ h
    · rcases hmem_p2 z h with rfl | rfl | hq'
      · exact List.mem_append_left _ h₁.mem_left
      · exact List.mem_append_left _ h₁.mem_right
      · exact List.mem_append_right _ hq'

private lemma hasCloseCycles_of_injective_hom {W W' : Type*} {G : SimpleGraph W}
    {H : SimpleGraph W'} (f : G →g H) (hf : Function.Injective f)
    (hc : HasCloseCycles G) : HasCloseCycles H := by
  obtain ⟨m, ⟨a, w, hw, rfl⟩, m', ⟨a', w', hw', rfl⟩, hlt, hle⟩ := hc
  refine ⟨(w.map f).length, ⟨f a, w.map f, hw.map hf, rfl⟩,
    (w'.map f).length, ⟨f a', w'.map f, hw'.map hf, rfl⟩, ?_, ?_⟩
  · simpa using hlt
  · simpa using hle

/-- Universal splicing lemma: given two `u`–`v` paths `A₁, A₂` in `G - xy` whose lengths differ
by `1` or `2`, and a `u`–`v` path `P` in `G` of length ≥ 2 (≥ 3 vertices) internally disjoint
from `A₁ ∪ A₂`, either `G - xy` has two cycles differing by `1` or `2` (if `P` avoids `xy`),
or `G - xy` has two `x`–`y` paths differing by `1` or `2` (if `P` uses `xy`). -/
private lemma splice_paths_or_cycles {W : Type*} {G : SimpleGraph W} {x y u v : W}
    {A₁ A₂ P : List W}
    (hA₁ : IsUVPath (G.deleteEdges {s(x, y)}) u v A₁)
    (hA₂ : IsUVPath (G.deleteEdges {s(x, y)}) u v A₂)
    (hAlen : A₁.length < A₂.length ∧ A₂.length ≤ A₁.length + 2)
    (hP : IsUVPath G u v P)
    (hP3 : 3 ≤ P.length)
    (hdisj : ∀ z ∈ P, (z ∈ A₁ ∨ z ∈ A₂) → z = u ∨ z = v) :
    HasCloseCycles (G.deleteEdges {s(x, y)}) ∨ HasClosePaths (G.deleteEdges {s(x, y)}) x y := by
  set H' := G.deleteEdges {s(x, y)}
  have huv : u ≠ v := by
    intro heq; subst heq
    have h1 : A₁.length = 1 := by
      cases A₁ with
      | nil => exact absurd rfl hA₁.1.nonempty
      | cons a t =>
        cases t with
        | nil => rfl
        | cons b s =>
          have ha : a = u := by simpa using hA₁.2.1
          have hl : (a :: b :: s).getLast (List.cons_ne_nil _ _) = u := by
            simpa [List.getLast?_eq_some_getLast] using hA₁.2.2
          have hm : (a :: b :: s).getLast (List.cons_ne_nil _ _) ∈ b :: s := by simp [List.getLast_mem]
          rw [hl, ← ha] at hm
          exact absurd hm (List.nodup_cons.mp hA₁.1.nodup).1
    have h2 : A₂.length = 1 := by
      cases A₂ with
      | nil => exact absurd rfl hA₂.1.nonempty
      | cons a t =>
        cases t with
        | nil => rfl
        | cons b s =>
          have ha : a = u := by simpa using hA₂.2.1
          have hl : (a :: b :: s).getLast (List.cons_ne_nil _ _) = u := by
            simpa [List.getLast?_eq_some_getLast] using hA₂.2.2
          have hm : (a :: b :: s).getLast (List.cons_ne_nil _ _) ∈ b :: s := by simp [List.getLast_mem]
          rw [hl, ← ha] at hm
          exact absurd hm (List.nodup_cons.mp hA₂.1.nodup).1
    omega
  have hA1_ge : 2 ≤ A₁.length := hA₁.two_le_length huv
  by_cases huse : ∃ (i : ℕ) (hi : i + 1 < P.length), s(P[i], P[i + 1]) = s(x, y)
  · right
    obtain ⟨i, hi, hxy_eq⟩ := huse
    have hP0 : P[0]'(by omega) = u := (head?_eq_some_iff_getElem hP.1.nonempty).mp hP.2.1
    have hPlast : P[P.length - 1]'(by omega) = v := (getLast?_eq_some_iff_getElem hP.1.nonempty).mp hP.2.2
    have take_in_H' : ∀ {k : ℕ} (hk : 0 < k) (hk' : k ≤ P.length),
        (∀ j, (hj : j + 1 < k) → s(P[j]'(by omega), P[j + 1]'(by omega)) ≠ s(x, y)) →
        IsSimplePath H' (P.take k) := by
      intro k hk hk' hno
      refine ⟨(hP.1.take hk).nodup, ?_, (hP.1.take hk).nonempty⟩
      rw [List.isChain_iff_getElem]
      intro j hj
      rw [List.length_take] at hj
      have hjk : j + 1 < k := by omega
      have hjp : j + 1 < P.length := by omega
      simp only [List.getElem_take]
      rw [SimpleGraph.deleteEdges_adj]
      exact ⟨hP.1.adj_getElem hjp, by simpa using hno j hjk⟩
    have drop_in_H' : ∀ {k : ℕ} (hk : k < P.length),
        (∀ j, (hj : k + j + 1 < P.length) → s(P[k + j]'(by omega), P[k + j + 1]) ≠ s(x, y)) →
        IsSimplePath H' (P.drop k) := by
      intro k hk hno
      refine ⟨(hP.1.drop hk).nodup, ?_, (hP.1.drop hk).nonempty⟩
      rw [List.isChain_iff_getElem]
      intro j hj
      rw [List.length_drop] at hj
      have hjp : k + j + 1 < P.length := by omega
      simp only [List.getElem_drop]
      rw [SimpleGraph.deleteEdges_adj]
      refine ⟨?_, ?_⟩
      · simpa [Nat.add_assoc] using hP.1.adj_getElem hjp
      · simpa [Nat.add_assoc] using hno j hjp
    have hP_take_H' : IsSimplePath H' (P.take (i + 1)) := by
      refine take_in_H' (by omega) (by omega) ?_
      intro j hj heq
      rw [← hxy_eq, Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have := (List.Nodup.getElem_inj_iff hP.1.nodup).mp h2; omega
      · have := (List.Nodup.getElem_inj_iff hP.1.nodup).mp h1; omega
    have hP_drop_H' : IsSimplePath H' (P.drop (i + 1)) := by
      refine drop_in_H' hi ?_
      intro j hj heq
      rw [← hxy_eq, Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have := (List.Nodup.getElem_inj_iff hP.1.nodup).mp h1; omega
      · have := (List.Nodup.getElem_inj_iff hP.1.nodup).mp h2; omega
    have htake_head : (P.take (i + 1)).head? = some u := by
      rw [head?_eq_some_iff_getElem (hP.1.take (by omega)).nonempty]
      simp [hP0]
    have htake_last : (P.take (i + 1)).getLast? = some P[i] := by
      rw [getLast?_eq_some_iff_getElem (hP.1.take (by omega)).nonempty]
      simp only [List.getElem_take, List.length_take]
      congr 1; omega
    have hdrop_head : (P.drop (i + 1)).head? = some P[i + 1] := by
      rw [head?_eq_some_iff_getElem (hP.1.drop hi).nonempty]
      simp
    have hdrop_last : (P.drop (i + 1)).getLast? = some v := by
      rw [getLast?_eq_some_iff_getElem (hP.1.drop hi).nonempty]
      trans P[P.length - 1]'(by omega)
      · simp only [List.getElem_drop, List.length_drop]; congr 1; omega
      · exact hPlast
    have htake_disj_drop : ∀ z ∈ P.take (i + 1), z ∉ P.drop (i + 1) := by
      intro z hz1 hz2
      have hnd := hP.1.nodup
      rw [← List.take_append_drop (i + 1) P, List.nodup_append] at hnd
      exact hnd.2.2 z hz1 z hz2 rfl
    have hv_notin_take : v ∉ P.take (i + 1) := by
      intro hv
      have : v ∈ P.drop (i + 1) := List.mem_of_getLast? hdrop_last
      exact htake_disj_drop v hv this
    have hu_notin_drop : u ∉ P.drop (i + 1) := by
      intro hu
      have : u ∈ P.take (i + 1) := List.mem_of_head? htake_head
      exact htake_disj_drop u this hu
    have htake_sub : ∀ z ∈ P.take (i + 1), z ∈ P := fun z hz => List.mem_of_mem_take hz
    have hdrop_sub : ∀ z ∈ P.drop (i + 1), z ∈ P := fun z hz => List.mem_of_mem_drop hz
    rw [Sym2.eq_iff] at hxy_eq
    rcases hxy_eq with ⟨hx_eq, hy_eq⟩ | ⟨hy_eq, hx_eq⟩
    · let L := (P.take (i + 1)).reverse
      let R := (P.drop (i + 1)).reverse
      have hL : IsUVPath H' x u L := by
        have h1 : IsUVPath H' u x (P.take (i + 1)) :=
          ⟨hP_take_H', htake_head, by rw [htake_last, hx_eq]⟩
        exact h1.reverse
      have hR : IsUVPath H' v y R := by
        have h1 : IsUVPath H' y v (P.drop (i + 1)) :=
          ⟨hP_drop_H', by rw [hdrop_head, hy_eq], hdrop_last⟩
        exact h1.reverse
      have build : ∀ {A : List W}, IsUVPath H' u v A →
          (∀ z ∈ P, z ∈ A → z = u ∨ z = v) →
          ∃ Q : List W, IsUVPath H' x y Q ∧ Q.length = L.length + A.length + R.length - 2 := by
        intro A hA hdA
        have hLA : IsUVPath H' x v (L ++ A.tail) := by
          refine hL.append_at_shared hA ?_
          intro z hzL hzA
          have hzT : z ∈ P.take (i + 1) := List.mem_reverse.mp hzL
          rcases hdA z (htake_sub z hzT) hzA with rfl | rfl
          · rfl
          · exact absurd hzT hv_notin_take
        have hLAR : IsUVPath H' x y ((L ++ A.tail) ++ R.tail) := by
          refine hLA.append_at_shared hR ?_
          intro z hzLA hzR
          have hzD : z ∈ P.drop (i + 1) := List.mem_reverse.mp hzR
          rcases List.mem_append.mp hzLA with hzL | hzAt
          · exact absurd hzD (htake_disj_drop z (List.mem_reverse.mp hzL))
          · rcases hdA z (hdrop_sub z hzD) (List.mem_of_mem_tail hzAt) with rfl | rfl
            · exact absurd hzD hu_notin_drop
            · rfl
        refine ⟨(L ++ A.tail) ++ R.tail, hLAR, ?_⟩
        have hA_pos : 1 ≤ A.length := hA.1.length_pos
        have hR_pos : 1 ≤ R.length := hR.1.length_pos
        simp only [List.length_append, List.length_tail]
        omega
      obtain ⟨Q₁, hQ₁, hQ₁len⟩ := build hA₁ (fun z hz h => hdisj z hz (Or.inl h))
      obtain ⟨Q₂, hQ₂, hQ₂len⟩ := build hA₂ (fun z hz h => hdisj z hz (Or.inr h))
      refine ⟨Q₁, Q₂, hQ₁, hQ₂, ?_, ?_⟩
      · have := hL.1.length_pos; have := hR.1.length_pos; omega
      · have := hL.1.length_pos; have := hR.1.length_pos; omega
    · let L := P.drop (i + 1)
      let R := P.take (i + 1)
      have hL : IsUVPath H' x v L := ⟨hP_drop_H', by rw [hdrop_head, hx_eq], hdrop_last⟩
      have hR : IsUVPath H' u y R := ⟨hP_take_H', htake_head, by rw [htake_last, hy_eq]⟩
      have build : ∀ {A : List W}, IsUVPath H' u v A →
          (∀ z ∈ P, z ∈ A → z = u ∨ z = v) →
          ∃ Q : List W, IsUVPath H' x y Q ∧ Q.length = L.length + A.length + R.length - 2 := by
        intro A hA hdA
        have hLA : IsUVPath H' x u (L ++ A.reverse.tail) := by
          refine hL.append_at_shared hA.reverse ?_
          intro z hzL hzA
          rcases hdA z (hdrop_sub z hzL) (List.mem_reverse.mp hzA) with rfl | rfl
          · exact absurd hzL hu_notin_drop
          · rfl
        have hLAR : IsUVPath H' x y ((L ++ A.reverse.tail) ++ R.tail) := by
          refine hLA.append_at_shared hR ?_
          intro z hzLA hzR
          rcases List.mem_append.mp hzLA with hzL | hzAt
          · exact absurd hzL (htake_disj_drop z hzR)
          · rcases hdA z (htake_sub z hzR) (List.mem_reverse.mp (List.mem_of_mem_tail hzAt)) with rfl | rfl
            · rfl
            · exact absurd hzR hv_notin_take
        refine ⟨(L ++ A.reverse.tail) ++ R.tail, hLAR, ?_⟩
        have hA_pos : 1 ≤ A.length := hA.1.length_pos
        have hR_pos : 1 ≤ R.length := hR.1.length_pos
        simp only [List.length_append, List.length_tail, List.length_reverse]
        omega
      obtain ⟨Q₁, hQ₁, hQ₁len⟩ := build hA₁ (fun z hz h => hdisj z hz (Or.inl h))
      obtain ⟨Q₂, hQ₂, hQ₂len⟩ := build hA₂ (fun z hz h => hdisj z hz (Or.inr h))
      refine ⟨Q₁, Q₂, hQ₁, hQ₂, ?_, ?_⟩
      · have := hL.1.length_pos; have := hR.1.length_pos; omega
      · have := hL.1.length_pos; have := hR.1.length_pos; omega
  · left
    have hP_H' : IsUVPath H' u v P := by
      refine ⟨⟨hP.1.nodup, ?_, hP.1.nonempty⟩, hP.2.1, hP.2.2⟩
      rw [List.isChain_iff_getElem]
      intro i hi
      rw [SimpleGraph.deleteEdges_adj]
      refine ⟨hP.1.adj_getElem hi, ?_⟩
      intro hmem
      simp only [Set.mem_singleton_iff] at hmem
      exact huse ⟨i, hi, hmem⟩
    obtain ⟨c₁, hc₁, hc₁_len, _⟩ := cycle_of_two_disjoint_uvPaths hA₁ hP_H'
      (fun z hz1 hz2 => hdisj z hz2 (Or.inl hz1)) (by omega)
    obtain ⟨c₂, hc₂, hc₂_len, _⟩ := cycle_of_two_disjoint_uvPaths hA₂ hP_H'
      (fun z hz1 hz2 => hdisj z hz2 (Or.inr hz1)) (by omega)
    exact ⟨c₁.length, isSimpleCycle_to_cycleLengths hc₁,
      c₂.length, isSimpleCycle_to_cycleLengths hc₂, by omega, by omega⟩

/-! ### Section 2: Connectivity, cycle splitting, and non-separating induced cycles -/

private lemma exists_first_exit_edge {W : Type*} {G : SimpleGraph W} {S : Set W}
    {a b : W} {p : List W} (hp : IsUVPath G a b p) (ha : a ∈ S) (hb : b ∉ S) :
    ∃ (i : ℕ) (hi : i + 1 < p.length),
      p[i] ∈ S ∧ p[i + 1] ∉ S ∧ G.Adj p[i] p[i + 1] ∧
      ∀ j, (hj : j ≤ i) → p[j]'(by omega) ∈ S := by
  classical
  have hne := hp.1.nonempty
  have hp0 : p[0]'(hp.1.length_pos) = a := (head?_eq_some_iff_getElem hne).mp hp.2.1
  have hplast : p[p.length - 1]'(by have := hp.1.length_pos; omega) = b :=
    (getLast?_eq_some_iff_getElem hne).mp hp.2.2
  have hex : ∃ k : ℕ, ∃ hk : k < p.length, p[k] ∉ S :=
    ⟨p.length - 1, by have := hp.1.length_pos; omega, by rwa [hplast]⟩
  let k := Nat.find hex
  have hk_spec : ∃ hk : k < p.length, p[k] ∉ S := Nat.find_spec hex
  obtain ⟨hk_lt, hk_nmem⟩ := hk_spec
  have hk_pos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    have hmem0 : p[k]'hk_lt = a := by
      rw [← hp0]; congr 1
    exact hk_nmem (hmem0.symm ▸ ha)
  have hmin : ∀ j < k, ∀ hj : j < p.length, p[j] ∈ S := by
    intro j hj hj_lt
    by_contra hnmem
    exact Nat.find_min hex hj ⟨hj_lt, hnmem⟩
  have hidx_eq : p[k - 1 + 1]'(by omega) = p[k]'hk_lt := by congr 1; omega
  refine ⟨k - 1, by omega, ?_, ?_, ?_, ?_⟩
  · exact hmin (k - 1) (by omega) (by omega)
  · rw [hidx_eq]; exact hk_nmem
  · exact hp.1.adj_getElem (i := k - 1) (by omega)
  · intro j hj
    exact hmin j (by omega) (by omega)

private lemma isKConnected_three_minDegree {W : Type*} [Fintype W] {G : SimpleGraph W}
    [DecidableRel G.Adj] (h3 : IsKConnected G 3) (v : W) : 3 ≤ G.degree v := by
  classical
  by_contra hlt
  push Not at hlt
  let S : Finset W := G.neighborFinset v
  have hScard : S.card < 3 := by simpa [S, SimpleGraph.card_neighborFinset_eq_degree] using hlt
  have hconn := h3.2 S hScard
  have hcard : 3 < Fintype.card W := h3.1
  have hv_nmem : v ∉ S := by simp [S]
  have hex_other : ∃ w : W, w ∉ S ∧ w ≠ v := by
    have hlt' : (insert v S).card < (Finset.univ : Finset W).card := by
      rw [Finset.card_insert_of_notMem hv_nmem, Finset.card_univ]; omega
    obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt'
    exact ⟨w, fun h => hw (Finset.mem_insert_of_mem h), fun h => hw (h ▸ Finset.mem_insert_self v S)⟩
  obtain ⟨w, hw_nmem, hw_ne⟩ := hex_other
  have hreach := hconn ⟨v, hv_nmem⟩ ⟨w, hw_nmem⟩
  obtain ⟨walk⟩ := hreach
  cases walk with
  | nil => exact hw_ne rfl
  | @cons _ b _ hadj _ =>
    have hb_mem : b.1 ∈ S := by simpa [S] using hadj
    exact b.2 hb_mem

private lemma exists_cycle_of_minDegree_two {W : Type*} [Fintype W] {G : SimpleGraph W}
    [DecidableRel G.Adj] (hne : Nonempty W) (hdeg : ∀ v : W, 2 ≤ G.degree v) :
    ∃ cyc : List W, IsSimpleCycle G cyc := by
  classical
  let P : ℕ → Prop := fun k => ∃ p : List W, IsSimplePath G p ∧ p.length = k
  have hP1 : P 1 := by
    obtain ⟨v⟩ := hne
    exact ⟨[v], ⟨List.nodup_singleton v, List.isChain_singleton v, List.cons_ne_nil _ _⟩, rfl⟩
  let m := Nat.findGreatest P (Fintype.card W)
  have hmP : P m := Nat.findGreatest_spec (m := 1) (by
    have := Fintype.card_pos_iff.mpr hne; omega) hP1
  obtain ⟨p, hp, hplen⟩ := hmP
  let v := p.getLast hp.nonempty
  have hnbr_mem : ∀ w : W, G.Adj v w → w ∈ p := by
    intro w hadj
    by_contra hwn
    have hp' : IsSimplePath G (p ++ [w]) := hp.concat hwn hadj
    have hlen' : (p ++ [w]).length = m + 1 := by simp [hplen]
    have hle_card : m + 1 ≤ Fintype.card W := hlen' ▸ hp'.length_le_card
    have hPm1 : P (m + 1) := ⟨p ++ [w], hp', hlen'⟩
    have := Nat.le_findGreatest (P := P) hle_card hPm1
    omega
  have hcard_nbr : 2 ≤ (G.neighborFinset v).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg v
  have hm_ge3 : 3 ≤ m := by
    have hsub : G.neighborFinset v ⊆ p.toFinset.erase v := by
      intro w hw
      rw [Finset.mem_erase, List.mem_toFinset]
      have hadj : G.Adj v w := (SimpleGraph.mem_neighborFinset G v w).mp hw
      exact ⟨hadj.ne.symm, hnbr_mem w hadj⟩
    have hv_in : v ∈ p.toFinset := List.mem_toFinset.mpr (List.getLast_mem hp.nonempty)
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hv_in, List.toFinset_card_of_nodup hp.nodup, hplen] at h1
    omega
  have hprev_in : ∃ w ∈ G.neighborFinset v, w ≠ p[m - 2]'(by omega) := by
    by_contra hall
    push Not at hall
    have hsub : G.neighborFinset v ⊆ {p[m - 2]'(by omega)} := by
      intro w hw; simp [hall w hw]
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_singleton] at h1
    omega
  obtain ⟨w, hw_nbr, hw_ne_prev⟩ := hprev_in
  have hadj_vw : G.Adj v w := (SimpleGraph.mem_neighborFinset G v w).mp hw_nbr
  have hw_mem : w ∈ p := hnbr_mem w hadj_vw
  obtain ⟨i, hi, hpi⟩ := List.mem_iff_getElem.mp hw_mem
  have hv_eq : v = p[m - 1]'(by omega) := by
    simp only [v, List.getLast_eq_getElem, hplen]
  have hi_ne_last : i ≠ m - 1 := by
    intro h; subst h
    rw [hpi] at hv_eq
    exact hadj_vw.ne hv_eq
  have hi_ne_prev : i ≠ m - 2 := by
    intro h; subst h
    exact hw_ne_prev hpi.symm
  let cyc := p.drop i
  have hcp : IsSimplePath G cyc := hp.drop (by omega)
  refine ⟨cyc, ⟨by simp [cyc]; omega, hcp.nodup, hcp.chain, ?_⟩⟩
  have hclast : cyc.getLast hcp.nonempty = v := by
    simp only [cyc, v]
    rw [List.getLast_drop]
  have hchead : cyc.head hcp.nonempty = w := by
    simp only [cyc, List.head_eq_getElem_zero, List.getElem_drop, Nat.add_zero]
    exact hpi
  rw [hclast, hchead]
  exact hadj_vw

/-- Splitting a simple cycle `cyc` at two indices `i < j < cyc.length` into two internally disjoint
simple `cyc[i]`–`cyc[j]` paths covering `cyc`. -/
private lemma cycle_split_arcs {W : Type*} {G : SimpleGraph W} {cyc : List W}
    (hc : IsSimpleCycle G cyc) {i j : ℕ} (hij : i < j) (hj : j < cyc.length) :
    ∃ (A₁ A₂ : List W),
      IsUVPath G cyc[i] cyc[j] A₁ ∧
      IsUVPath G cyc[i] cyc[j] A₂ ∧
      A₁.length = j - i + 1 ∧
      A₂.length = cyc.length - (j - i) + 1 ∧
      (∀ z, z ∈ A₁ ↔ ∃ (t : ℕ) (ht : t < cyc.length), i ≤ t ∧ t ≤ j ∧ cyc[t] = z) ∧
      (∀ z, z ∈ A₂ ↔ ∃ (t : ℕ) (ht : t < cyc.length), (t ≤ i ∨ j ≤ t) ∧ cyc[t] = z) ∧
      (∀ z ∈ A₁, z ∈ A₂ → z = cyc[i] ∨ z = cyc[j]) := by
  have h3 := hc.three_le
  have hne : cyc ≠ [] := by intro h; simp [h] at h3
  have hcp : IsSimplePath G cyc := ⟨hc.nodup, hc.chain, hne⟩
  let A₁ := (cyc.drop i).take (j - i + 1)
  let B₂ := cyc.drop j ++ cyc.take (i + 1)
  let A₂ := B₂.reverse
  have hA1_len : A₁.length = j - i + 1 := by
    simp only [A₁, List.length_take, List.length_drop]; omega
  have hB2_len : B₂.length = cyc.length - (j - i) + 1 := by
    simp only [B₂, List.length_append, List.length_drop, List.length_take]; omega
  have hA2_len : A₂.length = cyc.length - (j - i) + 1 := by
    simp [A₂, hB2_len]
  have hA1_path : IsSimplePath G A₁ := (hcp.drop (by omega)).take (by omega)
  have hA1_head : A₁.head? = some cyc[i] := by
    rw [head?_eq_some_iff_getElem hA1_path.nonempty]
    simp [A₁]
  have hA1_last : A₁.getLast? = some cyc[j] := by
    rw [getLast?_eq_some_iff_getElem hA1_path.nonempty]
    have hidx : A₁.length - 1 = j - i := by omega
    simp only [A₁, List.getElem_take, List.getElem_drop, List.length_take, List.length_drop]
    congr 1; omega
  have hB2_nodup : B₂.Nodup := by
    rw [List.nodup_append]
    refine ⟨hc.nodup.drop, hc.nodup.take, ?_⟩
    intro z₁ hz₁ z₂ hz₂ heq
    subst heq
    obtain ⟨t1, ht1, h1⟩ := List.mem_iff_getElem.mp hz₁
    obtain ⟨t2, ht2, h2⟩ := List.mem_iff_getElem.mp hz₂
    rw [List.length_drop] at ht1
    rw [List.length_take] at ht2
    simp only [List.getElem_drop] at h1
    simp only [List.getElem_take] at h2
    have hteq := (List.Nodup.getElem_inj_iff hc.nodup).mp (h1.trans h2.symm)
    omega
  have hB2_chain : B₂.IsChain G.Adj := by
    rw [List.isChain_append]
    refine ⟨(hcp.drop hj).chain, (hcp.take (by omega)).chain, ?_⟩
    intro z hz w hw
    have hz_eq : z = cyc.getLast hne := by
      have hne_d : cyc.drop j ≠ [] := (hcp.drop hj).nonempty
      rw [List.getLast?_eq_some_getLast hne_d] at hz
      have h1 := Option.some.inj hz.symm
      simpa [List.getLast_drop] using h1
    have hw_eq : w = cyc.head hne := by
      have hne_t : cyc.take (i + 1) ≠ [] := (hcp.take (by omega)).nonempty
      rw [List.head?_eq_some_head hne_t] at hw
      have h1 := Option.some.inj hw.symm
      rw [List.head_eq_getElem_zero, List.getElem_take] at h1
      simpa [List.head_eq_getElem_zero] using h1
    rw [hz_eq, hw_eq]
    exact hc.close
  have hB2_path : IsUVPath G cyc[j] cyc[i] B₂ := by
    refine ⟨⟨hB2_nodup, hB2_chain, by intro h; simp [h] at hB2_len⟩, ?_, ?_⟩
    · rw [List.head?_append_of_ne_nil _ (hcp.drop hj).nonempty]
      rw [head?_eq_some_iff_getElem (hcp.drop hj).nonempty]
      simp
    · rw [List.getLast?_append_of_ne_nil _ (hcp.take (by omega)).nonempty]
      rw [getLast?_eq_some_iff_getElem (hcp.take (by omega)).nonempty]
      simp only [List.getElem_take, List.length_take]
      congr 1; omega
  have hA2_path : IsUVPath G cyc[i] cyc[j] A₂ := hB2_path.reverse
  have hA1_mem : ∀ z, z ∈ A₁ ↔ ∃ (t : ℕ) (ht : t < cyc.length), i ≤ t ∧ t ≤ j ∧ cyc[t] = z := by
    intro z
    rw [List.mem_iff_getElem]
    constructor
    · rintro ⟨k, hk, hzk⟩
      rw [hA1_len] at hk
      refine ⟨i + k, by omega, by omega, by omega, ?_⟩
      simpa [A₁] using hzk
    · rintro ⟨t, ht, h1, h2, rfl⟩
      refine ⟨t - i, by omega, ?_⟩
      simp only [A₁, List.getElem_take, List.getElem_drop]
      congr 1; omega
  have hA2_mem : ∀ z, z ∈ A₂ ↔ ∃ (t : ℕ) (ht : t < cyc.length), (t ≤ i ∨ j ≤ t) ∧ cyc[t] = z := by
    intro z
    simp only [A₂, List.mem_reverse, B₂, List.mem_append]
    constructor
    · rintro (hd | ht)
      · obtain ⟨k, hk, hzk⟩ := List.mem_iff_getElem.mp hd
        rw [List.length_drop] at hk
        refine ⟨j + k, by omega, Or.inr (by omega), ?_⟩
        simpa using hzk
      · obtain ⟨k, hk, hzk⟩ := List.mem_iff_getElem.mp ht
        rw [List.length_take] at hk
        refine ⟨k, by omega, Or.inl (by omega), ?_⟩
        simpa using hzk
    · rintro ⟨t, ht, hord | hord, rfl⟩
      · right
        rw [List.mem_iff_getElem]
        exact ⟨t, by rw [List.length_take]; omega, by simp⟩
      · left
        rw [List.mem_iff_getElem]
        refine ⟨t - j, by rw [List.length_drop]; omega, ?_⟩
        simp only [List.getElem_drop]; congr 1; omega
  have hdisj : ∀ z ∈ A₁, z ∈ A₂ → z = cyc[i] ∨ z = cyc[j] := by
    intro z hz1 hz2
    obtain ⟨t1, ht1, h1a, h1b, rfl⟩ := (hA1_mem z).mp hz1
    obtain ⟨t2, ht2, h2, heq⟩ := (hA2_mem _).mp hz2
    have hteq : t2 = t1 := (List.Nodup.getElem_inj_iff hc.nodup).mp heq
    subst hteq
    rcases h2 with h2a | h2b
    · left; congr 1; omega
    · right; congr 1; omega
  exact ⟨A₁, A₂, ⟨hA1_path, hA1_head, hA1_last⟩, hA2_path, hA1_len, hA2_len,
    hA1_mem, hA2_mem, hdisj⟩

/-- Thomassen's non-separating induced cycle lemma: in every finite 3-connected graph `H`
and for any vertex `x₀`, there is an induced cycle `cyc` avoiding `x₀` such that `H - V(cyc)`
is connected. -/
private lemma exists_nonseparating_induced_cycle {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (h3 : IsKConnected H 3) (x₀ : W) :
    ∃ cyc : List W, IsSimpleCycle H cyc ∧ x₀ ∉ cyc ∧
      (∀ (i j : ℕ) (hi : i < cyc.length) (hj : j < cyc.length),
        H.Adj cyc[i] cyc[j] →
        (i + 1 = j ∨ j + 1 = i ∨ (i = 0 ∧ j = cyc.length - 1) ∨ (j = 0 ∧ i = cyc.length - 1))) ∧
      (H.induce {w : W | w ∉ cyc}).Connected := by
  classical
  have hex_init : ∃ cyc : List W, IsSimpleCycle H cyc ∧ x₀ ∉ cyc := by
    let Hx := H.induce {w : W | w ≠ x₀}
    have hne : Nonempty {w : W // w ≠ x₀} := by
      have hcard : 3 < Fintype.card W := h3.1
      have hlt : ({x₀} : Finset W).card < (Finset.univ : Finset W).card := by
        rw [Finset.card_singleton, Finset.card_univ]; omega
      obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      exact ⟨⟨w, by simpa using hw⟩⟩
    have hdeg2 : ∀ v : {w : W // w ≠ x₀}, 2 ≤ Hx.degree v := by
      intro v
      have h3v : 3 ≤ H.degree v.1 := isKConnected_three_minDegree h3 v.1
      have hsub : (H.neighborFinset v.1).erase x₀ ⊆
          (Hx.neighborFinset v).image Subtype.val := by
        intro w hw
        rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hw
        rw [Finset.mem_image]
        exact ⟨⟨w, hw.1⟩, (SimpleGraph.mem_neighborFinset Hx v ⟨w, hw.1⟩).mpr hw.2, rfl⟩
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_image_le (f := Subtype.val) (s := Hx.neighborFinset v)
      have h3e := Finset.pred_card_le_card_erase (s := H.neighborFinset v.1) (a := x₀)
      rw [SimpleGraph.card_neighborFinset_eq_degree] at h2 h3e
      omega
    obtain ⟨c₀, hc₀⟩ := exists_cycle_of_minDegree_two hne hdeg2
    have h30 := hc₀.three_le
    let cyc := c₀.map Subtype.val
    have hne0 : c₀ ≠ [] := by intro h; simp [h] at h30
    have hnec : cyc ≠ [] := fun h => hne0 (List.map_eq_nil_iff.mp h)
    have hc_path : IsSimplePath H cyc :=
      (⟨hc₀.nodup, hc₀.chain, hne0⟩ : IsSimplePath Hx c₀).map
        (SimpleGraph.Embedding.induce {w : W | w ≠ x₀}).toHom Subtype.val_injective
    refine ⟨cyc, ⟨by simpa [cyc] using hc₀.three_le, hc_path.nodup, hc_path.chain, ?_⟩, ?_⟩
    · have hl : cyc.getLast hnec = (c₀.getLast hne0).1 := List.getLast_map _
      have hh : cyc.head hnec = (c₀.head hne0).1 := List.head_map _
      rw [hl, hh]; exact hc₀.close
    · simp only [cyc, List.mem_map, not_exists, not_and]
      intro a _ ha
      exact a.2 ha
  let K : List W → Finset W := fun cyc =>
    Finset.univ.filter (fun w => ∃ (h1 : x₀ ∉ cyc) (h2 : w ∉ cyc),
      (H.induce {z : W | z ∉ cyc}).Reachable ⟨x₀, h1⟩ ⟨w, h2⟩)
  let Pmax : ℕ → Prop := fun k => ∃ cyc : List W, IsSimpleCycle H cyc ∧ x₀ ∉ cyc ∧ (K cyc).card = k
  obtain ⟨c_init, hc_init, hx_init⟩ := hex_init
  have hPinit : Pmax (K c_init).card := ⟨c_init, hc_init, hx_init, rfl⟩
  let kMax := Nat.findGreatest Pmax (Fintype.card W)
  have hkMax_spec : Pmax kMax :=
    Nat.findGreatest_spec (m := (K c_init).card) (Finset.card_le_univ _) hPinit
  have hkMax_le : ∀ cyc : List W, IsSimpleCycle H cyc → x₀ ∉ cyc → (K cyc).card ≤ kMax := by
    intro cyc hc hx
    exact Nat.le_findGreatest (P := Pmax) (Finset.card_le_univ _) ⟨cyc, hc, hx, rfl⟩
  let Pmin : ℕ → Prop := fun len =>
    ∃ cyc : List W, IsSimpleCycle H cyc ∧ x₀ ∉ cyc ∧ (K cyc).card = kMax ∧ cyc.length = len
  have hPmin_ex : ∃ len, Pmin len := by
    obtain ⟨cyc, hc, hx, hcard⟩ := hkMax_spec
    exact ⟨cyc.length, cyc, hc, hx, hcard, rfl⟩
  obtain ⟨cyc, hc, hx₀, hKc_card, hclen⟩ := Nat.find_spec hPmin_ex
  have hlMin_le : ∀ cyc' : List W, IsSimpleCycle H cyc' → x₀ ∉ cyc' → (K cyc').card = kMax →
      cyc.length ≤ cyc'.length := by
    intro cyc' hc' hx' hcard'
    rw [hclen]
    exact Nat.find_min' hPmin_ex ⟨cyc', hc', hx', hcard', rfl⟩
  have hx₀_K : x₀ ∈ K cyc := by
    simp only [K, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hx₀, hx₀, SimpleGraph.Reachable.refl _⟩
  -- Claim 1: cyc is induced
  have hind : ∀ (i j : ℕ) (hi : i < cyc.length) (hj : j < cyc.length),
      H.Adj cyc[i] cyc[j] →
      (i + 1 = j ∨ j + 1 = i ∨ (i = 0 ∧ j = cyc.length - 1) ∨ (j = 0 ∧ i = cyc.length - 1)) := by
    intro i j hi hj hadj
    by_contra hnot
    push Not at hnot
    have hne_ij : i ≠ j := fun h => hadj.ne (by subst h; rfl)
    wlog hij : i < j generalizing i j
    · exact this j i hj hi hadj.symm
        ⟨hnot.2.1, hnot.1, hnot.2.2.2, hnot.2.2.1⟩ hne_ij.symm (by omega)
    obtain ⟨A₁, _, hA₁, _, hA1_len, _, hA1_mem, _, _⟩ :=
      cycle_split_arcs hc hij hj
    have hA1_ge3 : 3 ≤ A₁.length := by omega
    have hA1_lt : A₁.length < cyc.length := by omega
    have hne1 : A₁ ≠ [] := hA₁.1.nonempty
    have hA1_close : H.Adj (A₁.getLast hne1) (A₁.head hne1) := by
      have hl : A₁.getLast hne1 = cyc[j] := by
        have h := hA₁.2.2; rw [List.getLast?_eq_some_getLast hne1] at h; exact Option.some.inj h
      have hh : A₁.head hne1 = cyc[i] := by
        have h := hA₁.2.1; rw [List.head?_eq_some_head hne1] at h; exact Option.some.inj h
      rw [hl, hh]; exact hadj.symm
    have hc' : IsSimpleCycle H A₁ := ⟨hA1_ge3, hA₁.1.nodup, hA₁.1.chain, hA1_close⟩
    have hA1_sub : ∀ z ∈ A₁, z ∈ cyc := by
      intro z hz
      obtain ⟨t, ht, _, _, rfl⟩ := (hA1_mem z).mp hz
      exact List.getElem_mem ht
    have hx₀' : x₀ ∉ A₁ := fun h => hx₀ (hA1_sub x₀ h)
    have hK_sub : K cyc ⊆ K A₁ := by
      intro w hw
      simp only [K, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      obtain ⟨_, hw_nmem, hreach⟩ := hw
      refine ⟨hx₀', fun h => hw_nmem (hA1_sub w h), ?_⟩
      let incl : H.induce {z | z ∉ cyc} →g H.induce {z | z ∉ A₁} :=
        { toFun := fun z => ⟨z.1, fun h => z.2 (hA1_sub z.1 h)⟩
          map_rel' := fun h => h }
      exact hreach.map incl
    have hK_card_ge : kMax ≤ (K A₁).card := hKc_card ▸ Finset.card_le_card hK_sub
    have hK_card_eq : (K A₁).card = kMax := le_antisymm (hkMax_le A₁ hc' hx₀') hK_card_ge
    have := hlMin_le A₁ hc' hx₀' hK_card_eq
    omega
  -- Claim 2: Any component K' of H - V(cyc) has ≥ 3 attachments on cyc
  have hattach_ge3 : ∀ (z₀ : W) (hz₀ : z₀ ∉ cyc),
      let K' := Finset.univ.filter (fun w => ∃ hw : w ∉ cyc,
        (H.induce {z : W | z ∉ cyc}).Reachable ⟨z₀, hz₀⟩ ⟨w, hw⟩)
      let A' := cyc.toFinset.filter (fun v => ∃ w ∈ K', H.Adj v w)
      3 ≤ A'.card := by
    intro z₀ hz₀ K' A'
    by_contra hlt
    push Not at hlt
    have hconn := h3.2 A' hlt
    have hex_u : ∃ u ∈ cyc, u ∉ A' := by
      have hcard_c : 3 ≤ cyc.toFinset.card := by
        rw [List.toFinset_card_of_nodup hc.nodup]; exact hc.three_le
      have hlt' : A'.card < cyc.toFinset.card := by omega
      obtain ⟨u, hu_c, hu_nA⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt'
      exact ⟨u, List.mem_toFinset.mp hu_c, hu_nA⟩
    obtain ⟨u, hu_c, hu_nA⟩ := hex_u
    have hz₀_nA : z₀ ∉ A' := by
      intro h; exact hz₀ (List.mem_toFinset.mp (Finset.mem_filter.mp h).1)
    have hreach := hconn ⟨z₀, hz₀_nA⟩ ⟨u, hu_nA⟩
    obtain ⟨p, hp⟩ := exists_isUVPath_of_reachable hreach
    let S : Set {w : W // w ∉ A'} := {w | w.1 ∉ cyc}
    have hstart : (⟨z₀, hz₀_nA⟩ : {w : W // w ∉ A'}) ∈ S := hz₀
    have hend : (⟨u, hu_nA⟩ : {w : W // w ∉ A'}) ∉ S := not_not.mpr hu_c
    obtain ⟨i, hi, hpi_S, hpi1_nS, hadj_i, hpref_S⟩ := exists_first_exit_edge hp hstart hend
    have hpi_K' : p[i].1 ∈ K' := by
      simp only [K', Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hpi_S, ?_⟩
      have hreach_ind : ∀ k, (hk : k ≤ i) →
          (H.induce {z : W | z ∉ cyc}).Reachable ⟨z₀, hz₀⟩ ⟨p[k].1, hpref_S k hk⟩ := by
        intro k
        induction k with
        | zero =>
          intro _
          have hp0 : p[0]'(hp.1.length_pos) = ⟨z₀, hz₀_nA⟩ :=
            (head?_eq_some_iff_getElem hp.1.nonempty).mp hp.2.1
          have hval : (p[0]'(hp.1.length_pos)).1 = z₀ := congrArg Subtype.val hp0
          have heq : (⟨(p[0]'(hp.1.length_pos)).1, hpref_S 0 (Nat.zero_le i)⟩ :
              {z : W // z ∉ cyc}) = ⟨z₀, hz₀⟩ := Subtype.ext hval
          rw [heq]
        | succ k ih =>
          intro hk
          have hprev := ih (by omega)
          have hadj_k : H.Adj p[k].1 p[k + 1].1 := hp.1.adj_getElem (by omega)
          exact hprev.trans (SimpleGraph.Adj.reachable hadj_k)
      exact hreach_ind i (le_refl i)
    have hpi1_c : p[i + 1].1 ∈ cyc := by
      by_contra hnc; exact hpi1_nS hnc
    have hpi1_A' : p[i + 1].1 ∈ A' := by
      simp only [A', Finset.mem_filter, List.mem_toFinset]
      exact ⟨hpi1_c, p[i].1, hpi_K', hadj_i.symm⟩
    exact p[i + 1].2 hpi1_A'
  -- Claim 3: H - V(cyc) is connected
  have hconn_comp : (H.induce {w : W | w ∉ cyc}).Connected := by
    refine { preconnected := ?_, nonempty := ⟨⟨x₀, hx₀⟩⟩ }
    intro ⟨a, ha⟩ ⟨b, hb⟩
    suffices hreach_x₀ : ∀ (z : W) (hz : z ∉ cyc),
        (H.induce {w : W | w ∉ cyc}).Reachable ⟨x₀, hx₀⟩ ⟨z, hz⟩ by
      exact (hreach_x₀ a ha).symm.trans (hreach_x₀ b hb)
    intro z₀ hz₀
    by_contra hnot_reach
    let K' := Finset.univ.filter (fun w => ∃ hw : w ∉ cyc,
      (H.induce {z : W | z ∉ cyc}).Reachable ⟨z₀, hz₀⟩ ⟨w, hw⟩)
    let A := cyc.toFinset.filter (fun v => ∃ w ∈ K cyc, H.Adj v w)
    let A' := cyc.toFinset.filter (fun v => ∃ w ∈ K', H.Adj v w)
    have hA_ge3 : 3 ≤ A.card := by
      have h1 := hattach_ge3 x₀ hx₀
      convert h1 using 2
      ext v
      simp only [A, K, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hv, w, ⟨_, hw, hr⟩, hadj⟩; exact ⟨hv, w, ⟨hw, hr⟩, hadj⟩
      · rintro ⟨hv, w, ⟨hw, hr⟩, hadj⟩; exact ⟨hv, w, ⟨hx₀, hw, hr⟩, hadj⟩
    have hA'_ge3 : 3 ≤ A'.card := hattach_ge3 z₀ hz₀
    obtain ⟨a', ha'⟩ := Finset.card_pos.mp (by omega : 0 < A'.card)
    have hA'_erase_pos : 0 < (A'.erase a').card := by
      rw [Finset.card_erase_of_mem ha']; omega
    obtain ⟨b', hb'_e⟩ := Finset.card_pos.mp hA'_erase_pos
    have hba' : b' ≠ a' := (Finset.mem_erase.mp hb'_e).1
    have hb' : b' ∈ A' := (Finset.mem_erase.mp hb'_e).2
    have hex_u : ∃ u ∈ A, u ≠ a' ∧ u ≠ b' := by
      have hlt : ({a', b'} : Finset W).card < A.card := by
        have : ({a', b'} : Finset W).card ≤ 2 := Finset.card_le_two
        omega
      obtain ⟨u, huA, hun⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      exact ⟨u, huA, fun h => hun (by simp [h]), fun h => hun (by simp [h])⟩
    obtain ⟨u, huA, hua', hub'⟩ := hex_u
    have ha'_c : a' ∈ cyc := List.mem_toFinset.mp (Finset.mem_filter.mp ha').1
    have hb'_c : b' ∈ cyc := List.mem_toFinset.mp (Finset.mem_filter.mp hb').1
    obtain ⟨ia, hia, hcia⟩ := List.mem_iff_getElem.mp ha'_c
    obtain ⟨ib, hib, hcib⟩ := List.mem_iff_getElem.mp hb'_c
    have hiab : ia ≠ ib := fun h => hba' (hcib.symm.trans (h ▸ hcia))
    let i := min ia ib
    let j := max ia ib
    have hij : i < j := by omega
    have hj : j < cyc.length := by omega
    have hci_A' : cyc[i] ∈ A' := by
      by_cases h : ia ≤ ib
      · have hi_eq : i = ia := min_eq_left h
        have hget : cyc[i]'(by omega) = cyc[ia]'hia := by congr 1
        rw [hget, hcia]; exact ha'
      · have hi_eq : i = ib := min_eq_right (by omega)
        have hget : cyc[i]'(by omega) = cyc[ib]'hib := by congr 1
        rw [hget, hcib]; exact hb'
    have hcj_A' : cyc[j] ∈ A' := by
      by_cases h : ia ≤ ib
      · have hj_eq : j = ib := max_eq_right h
        have hget : cyc[j]'hj = cyc[ib]'hib := by congr 1
        rw [hget, hcib]; exact hb'
      · have hj_eq : j = ia := max_eq_left (by omega)
        have hget : cyc[j]'hj = cyc[ia]'hia := by congr 1
        rw [hget, hcia]; exact ha'
    have hu_ne_i : u ≠ cyc[i] := by
      by_cases h : ia ≤ ib
      · have hi_eq : i = ia := min_eq_left h
        have hget : cyc[i]'(by omega) = cyc[ia]'hia := by congr 1
        rw [hget, hcia]; exact hua'
      · have hi_eq : i = ib := min_eq_right (by omega)
        have hget : cyc[i]'(by omega) = cyc[ib]'hib := by congr 1
        rw [hget, hcib]; exact hub'
    have hu_ne_j : u ≠ cyc[j] := by
      by_cases h : ia ≤ ib
      · have hj_eq : j = ib := max_eq_right h
        have hget : cyc[j]'hj = cyc[ib]'hib := by congr 1
        rw [hget, hcib]; exact hub'
      · have hj_eq : j = ia := max_eq_left (by omega)
        have hget : cyc[j]'hj = cyc[ia]'hia := by congr 1
        rw [hget, hcia]; exact hua'
    obtain ⟨A₁, A₂, hA₁, hA₂, _, _, hA1_mem, hA2_mem, hA12_disj⟩ :=
      cycle_split_arcs hc hij hj
    have hu_c : u ∈ cyc := List.mem_toFinset.mp (Finset.mem_filter.mp huA).1
    have hu_not_both : ¬ (u ∈ A₁ ∧ u ∈ A₂) := by
      rintro ⟨h1, h2⟩
      rcases hA12_disj u h1 h2 with h | h
      · exact hu_ne_i h
      · exact hu_ne_j h
    have hex_arc : ∃ J : List W, IsUVPath H cyc[i] cyc[j] J ∧ (∀ z ∈ J, z ∈ cyc) ∧ u ∉ J := by
      by_cases h1 : u ∈ A₁
      · refine ⟨A₂, hA₂, ?_, fun h2 => hu_not_both ⟨h1, h2⟩⟩
        intro z hz; obtain ⟨t, ht, _, rfl⟩ := (hA2_mem z).mp hz; exact List.getElem_mem ht
      · refine ⟨A₁, hA₁, ?_, h1⟩
        intro z hz; obtain ⟨t, ht, _, _, rfl⟩ := (hA1_mem z).mp hz; exact List.getElem_mem ht
    obtain ⟨J, hJ, hJ_sub, hu_nJ⟩ := hex_arc
    obtain ⟨wi, hwi_K', hadj_i⟩ := (Finset.mem_filter.mp hci_A').2
    obtain ⟨wj, hwj_K', hadj_j⟩ := (Finset.mem_filter.mp hcj_A').2
    obtain ⟨hwi_nc, hri⟩ := (Finset.mem_filter.mp hwi_K').2
    obtain ⟨hwj_nc, hrj⟩ := (Finset.mem_filter.mp hwj_K').2
    have hreach_ij : (H.induce {z : W | z ∉ cyc}).Reachable ⟨wi, hwi_nc⟩ ⟨wj, hwj_nc⟩ :=
      hri.symm.trans hrj
    obtain ⟨q₀, hq₀⟩ := exists_isUVPath_of_reachable hreach_ij
    let q := q₀.map Subtype.val
    have hq_path : IsUVPath H wi wj q :=
      hq₀.map (SimpleGraph.Embedding.induce {z : W | z ∉ cyc}).toHom Subtype.val_injective
    have hq_in_K' : ∀ w ∈ q, w ∈ K' := by
      intro w hw
      obtain ⟨⟨w', hw'_nc⟩, hw'_q₀, rfl⟩ := List.mem_map.mp hw
      simp only [K', Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hw'_nc, ?_⟩
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hw'_q₀
      have hreach_idx : ∀ t, (ht : t < q₀.length) →
          (H.induce {z : W | z ∉ cyc}).Reachable ⟨wi, hwi_nc⟩ q₀[t] := by
        intro t
        induction t with
        | zero =>
          intro ht
          have h0 : q₀[0]'(hq₀.1.length_pos) = ⟨wi, hwi_nc⟩ :=
            (head?_eq_some_iff_getElem hq₀.1.nonempty).mp hq₀.2.1
          rw [h0]
        | succ t ih =>
          intro ht
          exact (ih (by omega)).trans (SimpleGraph.Adj.reachable (hq₀.1.adj_getElem ht))
      have hstep := hreach_idx idx hidx
      rw [hget] at hstep
      exact hri.trans hstep
    have hq_nc : ∀ w ∈ q, w ∉ cyc := by
      intro w hw
      exact (Finset.mem_filter.mp (hq_in_K' w hw)).2.1
    have hci_nq : cyc[i] ∉ q := fun h => hq_nc _ h (List.getElem_mem (by omega))
    have hcj_nq : cyc[j] ∉ q := fun h => hq_nc _ h (List.getElem_mem hj)
    have hci_ne_cj : cyc[i] ≠ cyc[j] := by
      intro h; have := (List.Nodup.getElem_inj_iff hc.nodup).mp h; omega
    let P' := (cyc[i] :: q) ++ [cyc[j]]
    have hP'_path : IsUVPath H cyc[i] cyc[j] P' := by
      have h1 : IsSimplePath H (cyc[i] :: q) := by
        refine hq_path.1.cons hci_nq ?_
        have hhd : q.head hq_path.1.nonempty = wi := by
          have := hq_path.2.1; rw [List.head?_eq_some_head hq_path.1.nonempty] at this
          exact Option.some.inj this
        rw [hhd]; exact hadj_i
      have h2 : IsSimplePath H P' := by
        refine h1.concat ?_ ?_
        · simp [hci_ne_cj.symm, hcj_nq]
        · have hgl : (cyc[i] :: q).getLast h1.nonempty = wj := by
            rw [List.getLast_cons hq_path.1.nonempty]
            have := hq_path.2.2; rw [List.getLast?_eq_some_getLast hq_path.1.nonempty] at this
            exact Option.some.inj this
          rw [hgl]; exact hadj_j.symm
      refine ⟨h2, by simp [P'], by rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl⟩
    have hP'_len : 3 ≤ P'.length := by
      have := hq_path.1.length_pos
      simp [P']; omega
    have hJ_len : 2 ≤ J.length := hJ.two_le_length hci_ne_cj
    have hdisj_JP : ∀ w ∈ J, w ∈ P' → w = cyc[i] ∨ w = cyc[j] := by
      intro w hwJ hwP
      have hwc : w ∈ cyc := hJ_sub w hwJ
      simp only [P', List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hwP
      rcases hwP with (rfl | hwq) | rfl
      · exact Or.inl rfl
      · exact absurd hwc (hq_nc w hwq)
      · exact Or.inr rfl
    obtain ⟨cyc', hc', _, hc'_mem⟩ :=
      cycle_of_two_disjoint_uvPaths hJ hP'_path hdisj_JP (by omega)
    have hK'_disj_K : ∀ w ∈ K cyc, w ∉ K' := by
      intro w hwK hwK'
      obtain ⟨_, hw_nc, hrx⟩ := (Finset.mem_filter.mp hwK).2
      obtain ⟨_, hrz⟩ := (Finset.mem_filter.mp hwK').2
      exact hnot_reach (hrx.trans hrz.symm)
    have hK_notin_c' : ∀ w ∈ K cyc, w ∉ cyc' := by
      intro w hwK hwc'
      have hw_nc : w ∉ cyc := (Finset.mem_filter.mp hwK).2.2.1
      rcases (hc'_mem w).mp hwc' with hwJ | hwP
      · exact hw_nc (hJ_sub w hwJ)
      · simp only [P', List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hwP
        rcases hwP with (rfl | hwq) | rfl
        · exact hw_nc (List.getElem_mem (by omega))
        · exact hK'_disj_K w hwK (hq_in_K' w hwq)
        · exact hw_nc (List.getElem_mem hj)
    have hx₀_nc' : x₀ ∉ cyc' := hK_notin_c' x₀ hx₀_K
    have hu_nc' : u ∉ cyc' := by
      intro huc'
      rcases (hc'_mem u).mp huc' with huJ | huP
      · exact hu_nJ huJ
      · simp only [P', List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at huP
        rcases huP with (h | huq) | h
        · exact hu_ne_i h
        · exact hq_nc u huq hu_c
        · exact hu_ne_j h
    have hK_sub_c' : K cyc ⊆ K cyc' := by
      intro w hwK
      simp only [K, Finset.mem_filter, Finset.mem_univ, true_and] at hwK ⊢
      obtain ⟨_, hw_nc, hreach⟩ := hwK
      have hw_nc' : w ∉ cyc' := hK_notin_c' w (by
        simp only [K, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hx₀, hw_nc, hreach⟩)
      refine ⟨hx₀_nc', hw_nc', ?_⟩
      obtain ⟨r, hr⟩ := exists_isUVPath_of_reachable hreach
      have hr_reach : ∀ t, (ht : t < r.length) →
          (H.induce {z : W | z ∉ cyc'}).Reachable ⟨x₀, hx₀_nc'⟩
            ⟨r[t].1, hK_notin_c' r[t].1 (by
              simp only [K, Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨hx₀, r[t].2, ?_⟩
              have hstep : ∀ s, (hs : s < r.length) →
                  (H.induce {z : W | z ∉ cyc}).Reachable ⟨x₀, hx₀⟩ r[s] := by
                intro s
                induction s with
                | zero =>
                  intro hs
                  have h0 : r[0]'(hr.1.length_pos) = ⟨x₀, hx₀⟩ :=
                    (head?_eq_some_iff_getElem hr.1.nonempty).mp hr.2.1
                  rw [h0]
                | succ s ih =>
                  intro hs
                  exact (ih (by omega)).trans (SimpleGraph.Adj.reachable (hr.1.adj_getElem hs))
              exact hstep t ht)⟩ := by
        intro t
        induction t with
        | zero =>
          intro ht
          have h0 : r[0]'(hr.1.length_pos) = ⟨x₀, hx₀⟩ :=
            (head?_eq_some_iff_getElem hr.1.nonempty).mp hr.2.1
          have hval : (r[0]'(hr.1.length_pos)).1 = x₀ := congrArg Subtype.val h0
          have heq : ∀ (hp0 : (r[0]'(hr.1.length_pos)).1 ∉ cyc'),
              (⟨(r[0]'(hr.1.length_pos)).1, hp0⟩ : {z : W // z ∉ cyc'}) = ⟨x₀, hx₀_nc'⟩ :=
            fun _ => Subtype.ext hval
          rw [heq]
        | succ t ih =>
          intro ht
          exact (ih (by omega)).trans (SimpleGraph.Adj.reachable (hr.1.adj_getElem ht))
      have hlast_idx : r.length - 1 < r.length := by have := hr.1.length_pos; omega
      have hlast := hr_reach (r.length - 1) hlast_idx
      have hrlast : r[r.length - 1]'hlast_idx = ⟨w, hw_nc⟩ :=
        (getLast?_eq_some_iff_getElem hr.1.nonempty).mp hr.2.2
      have hval_last : (r[r.length - 1]'hlast_idx).1 = w := congrArg Subtype.val hrlast
      have heq : ∀ (hpl : (r[r.length - 1]'hlast_idx).1 ∉ cyc'),
          (⟨(r[r.length - 1]'hlast_idx).1, hpl⟩ : {z : W // z ∉ cyc'}) = ⟨w, hw_nc'⟩ :=
        fun _ => Subtype.ext hval_last
      rw [heq] at hlast
      exact hlast
    have hu_in_Kc' : u ∈ K cyc' := by
      obtain ⟨wu, hwu_K, hadj_u⟩ := (Finset.mem_filter.mp huA).2
      have hwu_Kc' : wu ∈ K cyc' := hK_sub_c' hwu_K
      obtain ⟨_, hwu_nc', hr_wu⟩ := (Finset.mem_filter.mp hwu_Kc').2
      simp only [K, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hx₀_nc', hu_nc', hr_wu.trans (SimpleGraph.Adj.reachable hadj_u.symm)⟩
    have hu_nK : u ∉ K cyc := fun h => (Finset.mem_filter.mp h).2.2.1 hu_c
    have hsub_ins : insert u (K cyc) ⊆ K cyc' := Finset.insert_subset hu_in_Kc' hK_sub_c'
    have hcard_gt : kMax < (K cyc').card := by
      have h1 := Finset.card_le_card hsub_ins
      rw [Finset.card_insert_of_notMem hu_nK, hKc_card] at h1
      omega
    have := hkMax_le cyc' hc' hx₀_nc'
    omega
  exact ⟨cyc, hc, hx₀, hind, hconn_comp⟩

/-! ### Section 3: Bondy–Vince Theorem -/

private lemma antipodal_arcs {W : Type*} {G : SimpleGraph W} {cyc : List W}
    (hc : IsSimpleCycle G cyc) :
    ∃ (i j : ℕ) (hi : i < cyc.length) (hj : j < cyc.length) (A₁ A₂ : List W),
      IsUVPath G cyc[i] cyc[j] A₁ ∧
      IsUVPath G cyc[i] cyc[j] A₂ ∧
      A₁.length < A₂.length ∧
      A₂.length ≤ A₁.length + 2 ∧
      (∀ z ∈ A₁, z ∈ cyc) ∧
      (∀ z ∈ A₂, z ∈ cyc) := by
  have h3 := hc.three_le
  by_cases hodd : cyc.length % 2 = 1
  · let j := cyc.length / 2
    have hij : 0 < j := by omega
    have hj : j < cyc.length := by omega
    obtain ⟨A₁, A₂, hA₁, hA₂, hlen1, hlen2, hmem1, hmem2, _⟩ :=
      cycle_split_arcs hc hij hj
    refine ⟨0, j, by omega, hj, A₁, A₂, hA₁, hA₂, by omega, by omega, ?_, ?_⟩
    · intro z hz; obtain ⟨t, ht, _, _, rfl⟩ := (hmem1 z).mp hz; exact List.getElem_mem ht
    · intro z hz; obtain ⟨t, ht, _, rfl⟩ := (hmem2 z).mp hz; exact List.getElem_mem ht
  · let j := cyc.length / 2 - 1
    have hij : 0 < j := by omega
    have hj : j < cyc.length := by omega
    obtain ⟨A₁, A₂, hA₁, hA₂, hlen1, hlen2, hmem1, hmem2, _⟩ :=
      cycle_split_arcs hc hij hj
    refine ⟨0, j, by omega, hj, A₁, A₂, hA₁, hA₂, by omega, by omega, ?_, ?_⟩
    · intro z hz; obtain ⟨t, ht, _, _, rfl⟩ := (hmem1 z).mp hz; exact List.getElem_mem ht
    · intro z hz; obtain ⟨t, ht, _, rfl⟩ := (hmem2 z).mp hz; exact List.getElem_mem ht

universe u

/-- 3-connected case of Bondy–Vince: using Thomassen's non-separating induced cycle avoiding `x`
and the antipodal arcs lemma, spliced through the connected complement `H - V(cyc)`. -/
private lemma bondy_vince_three_conn_edge {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (x y : W) (h3 : IsKConnected H 3) :
    HasCloseCycles (H.deleteEdges {s(x, y)}) ∨ HasClosePaths (H.deleteEdges {s(x, y)}) x y := by
  classical
  obtain ⟨cyc, hc, hx_nc, hind, hconn⟩ := exists_nonseparating_induced_cycle h3 x
  obtain ⟨i, j, hi, hj, A₁, A₂, hA₁, hA₂, hlt, hle, hA₁_sub, hA₂_sub⟩ := antipodal_arcs hc
  set H' := H.deleteEdges {s(x, y)}
  have in_H' : ∀ {u v : W} {p : List W}, IsUVPath H u v p → (∀ z ∈ p, z ∈ cyc) →
      IsUVPath H' u v p := by
    intro u v p hp hsub
    refine ⟨⟨hp.1.nodup, ?_, hp.1.nonempty⟩, hp.2.1, hp.2.2⟩
    rw [List.isChain_iff_getElem]
    intro k hk
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨hp.1.adj_getElem hk, ?_⟩
    intro hmem
    simp only [Set.mem_singleton_iff, Sym2.eq_iff] at hmem
    rcases hmem with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hx_nc (h1 ▸ hsub _ (List.getElem_mem (by omega)))
    · exact hx_nc (h2 ▸ hsub _ (List.getElem_mem hk))
  have hA₁' : IsUVPath H' cyc[i] cyc[j] A₁ := in_H' hA₁ hA₁_sub
  have hA₂' : IsUVPath H' cyc[i] cyc[j] A₂ := in_H' hA₂ hA₂_sub
  have hex_out : ∀ (k : ℕ) (hk : k < cyc.length), ∃ w : W, w ∉ cyc ∧ H.Adj cyc[k] w := by
    intro k hk
    have h3k : 3 ≤ (H.neighborFinset cyc[k]).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]
      exact isKConnected_three_minDegree h3 cyc[k]
    have hL3 := hc.three_le
    let L := cyc.length
    let v1 := cyc[(k + 1) % L]'(Nat.mod_lt _ (by omega))
    let v2 := cyc[(k + L - 1) % L]'(Nat.mod_lt _ (by omega))
    have hlt2 : ({v1, v2} : Finset W).card < (H.neighborFinset cyc[k]).card := by
      have : ({v1, v2} : Finset W).card ≤ 2 := Finset.card_le_two
      omega
    obtain ⟨w, hw_nbr, hw_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt2
    have hadj : H.Adj cyc[k] w := (SimpleGraph.mem_neighborFinset H _ _).mp hw_nbr
    refine ⟨w, ?_, hadj⟩
    intro hwc
    obtain ⟨t, ht, hct⟩ := List.mem_iff_getElem.mp hwc
    have hadj' : H.Adj cyc[k] cyc[t] := hct.symm ▸ hadj
    have hor := hind k t hk ht hadj'
    have hmem_pair : w ∈ ({v1, v2} : Finset W) := by
      rw [Finset.mem_insert, Finset.mem_singleton]
      rcases hor with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left
        have hm : (k + 1) % L = t := by rw [h]; exact Nat.mod_eq_of_lt ht
        rw [← hct]; simp only [v1]; congr 1; exact hm.symm
      · right
        have hm : (k + L - 1) % L = t := by
          have h1 : k + L - 1 = t + L := by omega
          rw [h1, Nat.add_mod_right]; exact Nat.mod_eq_of_lt ht
        rw [← hct]; simp only [v2]; congr 1; exact hm.symm
      · right
        have hm : (k + L - 1) % L = t := by
          have h1 : k + L - 1 = t := by omega
          rw [h1]; exact Nat.mod_eq_of_lt ht
        rw [← hct]; simp only [v2]; congr 1; exact hm.symm
      · left
        have hm : (k + 1) % L = t := by
          have hk1 : k + 1 = L := by omega
          rw [hk1, Nat.mod_self, h1]
        rw [← hct]; simp only [v1]; congr 1; exact hm.symm
    exact hw_not hmem_pair
  obtain ⟨wi, hwi_nc, hadj_i⟩ := hex_out i hi
  obtain ⟨wj, hwj_nc, hadj_j⟩ := hex_out j hj
  have hreach_ij : (H.induce {w : W | w ∉ cyc}).Reachable ⟨wi, hwi_nc⟩ ⟨wj, hwj_nc⟩ :=
    hconn ⟨wi, hwi_nc⟩ ⟨wj, hwj_nc⟩
  obtain ⟨q₀, hq₀⟩ := exists_isUVPath_of_reachable hreach_ij
  let q := q₀.map Subtype.val
  have hq_path : IsUVPath H wi wj q :=
    hq₀.map (SimpleGraph.Embedding.induce {w : W | w ∉ cyc}).toHom Subtype.val_injective
  have hq_nc : ∀ w ∈ q, w ∉ cyc := by
    intro w hw
    obtain ⟨⟨w', hw'⟩, _, rfl⟩ := List.mem_map.mp hw
    exact hw'
  have hci_ne_cj : cyc[i] ≠ cyc[j] := by
    intro heq
    have hlen1 : A₁.length = 1 := by
      cases hA1 : A₁ with
      | nil => exact absurd hA1 hA₁.1.nonempty
      | cons a t =>
        cases t with
        | nil => rfl
        | cons b s =>
          have ha : a = cyc[i] := by rw [hA1] at hA₁; simpa using hA₁.2.1
          have hl : (a :: b :: s).getLast (List.cons_ne_nil _ _) = cyc[j] := by
            rw [hA1] at hA₁; simpa [List.getLast?_eq_some_getLast] using hA₁.2.2
          have hm : (a :: b :: s).getLast (List.cons_ne_nil _ _) ∈ b :: s := by
            simp [List.getLast_mem]
          rw [hl, ← heq, ← ha] at hm
          rw [hA1] at hA₁
          exact absurd hm (List.nodup_cons.mp hA₁.1.nodup).1
    have hlen2 : A₂.length = 1 := by
      cases hA2 : A₂ with
      | nil => exact absurd hA2 hA₂.1.nonempty
      | cons a t =>
        cases t with
        | nil => rfl
        | cons b s =>
          have ha : a = cyc[i] := by rw [hA2] at hA₂; simpa using hA₂.2.1
          have hl : (a :: b :: s).getLast (List.cons_ne_nil _ _) = cyc[j] := by
            rw [hA2] at hA₂; simpa [List.getLast?_eq_some_getLast] using hA₂.2.2
          have hm : (a :: b :: s).getLast (List.cons_ne_nil _ _) ∈ b :: s := by
            simp [List.getLast_mem]
          rw [hl, ← heq, ← ha] at hm
          rw [hA2] at hA₂
          exact absurd hm (List.nodup_cons.mp hA₂.1.nodup).1
    omega
  let P := (cyc[i] :: q) ++ [cyc[j]]
  have hP : IsUVPath H cyc[i] cyc[j] P := by
    have h1 : IsSimplePath H (cyc[i] :: q) := by
      refine hq_path.1.cons (fun h => hq_nc _ h (List.getElem_mem hi)) ?_
      have hhd : q.head hq_path.1.nonempty = wi := by
        have := hq_path.2.1; rw [List.head?_eq_some_head hq_path.1.nonempty] at this
        exact Option.some.inj this
      rw [hhd]; exact hadj_i
    have h2 : IsSimplePath H P := by
      refine h1.concat ?_ ?_
      · intro hmem
        rcases List.mem_cons.mp hmem with h1 | h2
        · exact hci_ne_cj h1.symm
        · exact hq_nc _ h2 (List.getElem_mem hj)
      · have hgl : (cyc[i] :: q).getLast h1.nonempty = wj := by
          rw [List.getLast_cons hq_path.1.nonempty]
          have := hq_path.2.2; rw [List.getLast?_eq_some_getLast hq_path.1.nonempty] at this
          exact Option.some.inj this
        rw [hgl]; exact hadj_j.symm
    exact ⟨h2, by simp [P], by rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl⟩
  have hP3 : 3 ≤ P.length := by
    have := hq_path.1.length_pos
    simp [P]; omega
  have hdisj : ∀ z ∈ P, (z ∈ A₁ ∨ z ∈ A₂) → z = cyc[i] ∨ z = cyc[j] := by
    intro z hzP hzA
    have hzc : z ∈ cyc := hzA.elim (hA₁_sub z) (hA₂_sub z)
    simp only [P, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hzP
    rcases hzP with (rfl | hzq) | rfl
    · exact Or.inl rfl
    · exact absurd hzc (hq_nc z hzq)
    · exact Or.inr rfl
  exact splice_paths_or_cycles hA₁' hA₂' ⟨hlt, hle⟩ hP hP3 hdisj

/-- Graph obtained from a component `C` of `H - {a, b}` by adding `{a, b}` and the edge `ab`. -/
private def twoCutGraph {W : Type*} (H : SimpleGraph W) (C : Finset W) (a b : W) (hab : a ≠ b) :
    SimpleGraph {w : W // w ∈ C ∨ w = a ∨ w = b} where
  Adj u v := H.Adj u.1 v.1 ∨ (u.1 = a ∧ v.1 = b) ∨ (u.1 = b ∧ v.1 = a)
  symm := ⟨fun _ _ huv => by
    rcases huv with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr ⟨h2, h1⟩)
    · exact Or.inr (Or.inl ⟨h2, h1⟩)⟩
  loopless := ⟨fun u hu => by
    rcases hu with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact H.ne_of_adj h rfl
    · exact hab (h1.symm.trans h2)
    · exact hab (h2.symm.trans h1)⟩

/-- `twoCutGraph H C a b hab` is 2-connected whenever `H` is 2-connected and `C` is a connected
component of `H - {a, b}` separated from some `d₀ ∉ C ∪ {a, b}` with attachments at both `a, b`. -/
private lemma twoCutGraph_isKConnected {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (S C : Finset W) (a b c₀ d₀ ca cb : W)
    (hab : a ≠ b) (hS_eq : S = {a, b}) (h2 : IsKConnected H 2)
    (hc₀ : c₀ ∉ S) (hc₀_C : c₀ ∈ C) (hd₀_nC : d₀ ∉ C)
    (hC_nS : ∀ w ∈ C, w ∉ S)
    (hC_conn : ∀ (w : W) (hw : w ∈ C), (H.induce ((S : Set W)ᶜ)).Reachable ⟨c₀, hc₀⟩ ⟨w, hC_nS w hw⟩)
    (hC_closed : ∀ w ∈ C, ∀ z : W, H.Adj w z → z ∈ C ∨ z = a ∨ z = b)
    (hca_C : ca ∈ C) (hadj_ca : H.Adj a ca) (hcb_C : cb ∈ C) (hadj_cb : H.Adj b cb) :
    IsKConnected (twoCutGraph H C a b hab) 2 := by
  classical
  let W₁ := {w : W // w ∈ C ∨ w = a ∨ w = b}
  let H₁ := twoCutGraph H C a b hab
  let a₁ : W₁ := ⟨a, Or.inr (Or.inl rfl)⟩
  let b₁ : W₁ := ⟨b, Or.inr (Or.inr rfl)⟩
  refine ⟨?_, ?_⟩
  · let c₁ : W₁ := ⟨c₀, Or.inl hc₀_C⟩
    have h1 : a₁ ≠ b₁ := fun h => hab (congrArg Subtype.val h)
    have h2' : a₁ ≠ c₁ := fun h => hc₀ (by
      have hv : a = c₀ := congrArg Subtype.val h; rw [← hv, hS_eq]; simp)
    have h3' : b₁ ≠ c₁ := fun h => hc₀ (by
      have hv : b = c₀ := congrArg Subtype.val h; rw [← hv, hS_eq]; simp)
    have hsub : ({a₁, b₁, c₁} : Finset W₁) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [h1, h2']),
      Finset.card_pair h3', Finset.card_univ] at hle
    change 2 < Fintype.card W₁
    omega
  · intro T hT
    have hex_avoid : ∀ (s : W₁), (H₁.induce {w : W₁ | w ≠ s}).Connected := by
      intro s
      have hC_in_H₁_s : ∀ (hs : s.1 ∉ C) (u v : W₁) (hu : u.1 ∈ C) (hv : v.1 ∈ C),
          (H₁.induce {w : W₁ | w ≠ s}).Reachable
            ⟨u, fun h => hs (h ▸ hu)⟩ ⟨v, fun h => hs (h ▸ hv)⟩ := by
        intro hs u v hu hv
        have hruv := (hC_conn u.1 hu).symm.trans (hC_conn v.1 hv)
        obtain ⟨r, hr⟩ := exists_isUVPath_of_reachable hruv
        have hr_C : ∀ k, (hk : k < r.length) → r[k].1 ∈ C := by
          intro k
          induction k with
          | zero =>
            intro hk
            have h0 : r[0]'(hr.1.length_pos) = ⟨u.1, hC_nS u.1 hu⟩ :=
              (head?_eq_some_iff_getElem hr.1.nonempty).mp hr.2.1
            have hv0 : r[0].1 = u.1 := congrArg Subtype.val h0
            rwa [hv0]
          | succ k ihk =>
            intro hk
            have hprev := ihk (by omega)
            have hadj_k : H.Adj r[k].1 r[k + 1].1 := hr.1.adj_getElem hk
            rcases hC_closed r[k].1 hprev r[k + 1].1 hadj_k with h | h | h
            · exact h
            · exact absurd (by simp [hS_eq, h]) r[k + 1].2
            · exact absurd (by simp [hS_eq, h]) r[k + 1].2
        have hstep : ∀ k, (hk : k < r.length) →
            (H₁.induce {w : W₁ | w ≠ s}).Reachable
              ⟨u, fun h => hs (h ▸ hu)⟩
              ⟨⟨r[k].1, Or.inl (hr_C k hk)⟩, fun h => hs (h ▸ hr_C k hk)⟩ := by
          intro k
          induction k with
          | zero =>
            intro hk
            have h0 : r[0]'(hr.1.length_pos) = ⟨u.1, hC_nS u.1 hu⟩ :=
              (head?_eq_some_iff_getElem hr.1.nonempty).mp hr.2.1
            have hval0 : (r[0]'(hr.1.length_pos)).1 = u.1 := congrArg Subtype.val h0
            have heq : ∀ (hp0 : (⟨(r[0]'(hr.1.length_pos)).1, Or.inl (hr_C 0 hk)⟩ : W₁) ≠ s),
                (⟨⟨(r[0]'(hr.1.length_pos)).1, Or.inl (hr_C 0 hk)⟩, hp0⟩ : {w : W₁ // w ≠ s}) =
                ⟨u, fun h => hs (h ▸ hu)⟩ :=
              fun _ => Subtype.ext (Subtype.ext hval0)
            rw [heq]
          | succ k ihk =>
            intro hk
            exact (ihk (by omega)).trans
              (SimpleGraph.Adj.reachable (Or.inl (hr.1.adj_getElem hk)))
        have hlast_idx : r.length - 1 < r.length := by have := hr.1.length_pos; omega
        have hlast := hstep (r.length - 1) hlast_idx
        have hrl : r[r.length - 1]'hlast_idx = ⟨v.1, hC_nS v.1 hv⟩ :=
          (getLast?_eq_some_iff_getElem hr.1.nonempty).mp hr.2.2
        have hvall : (r[r.length - 1]'hlast_idx).1 = v.1 := congrArg Subtype.val hrl
        have heq : ∀ (hpl : (⟨(r[r.length - 1]'hlast_idx).1, Or.inl (hr_C (r.length - 1) hlast_idx)⟩ : W₁) ≠ s),
            (⟨⟨(r[r.length - 1]'hlast_idx).1, Or.inl (hr_C (r.length - 1) hlast_idx)⟩, hpl⟩ :
              {w : W₁ // w ≠ s}) = ⟨v, fun h => hs (h ▸ hv)⟩ :=
          fun _ => Subtype.ext (Subtype.ext hvall)
        rwa [heq] at hlast
      rcases s.2 with hsC | hsa | hsb
      · have ha_ne_s : a₁ ≠ s := fun h => hC_nS s.1 hsC (by rw [← congrArg Subtype.val h]; simp [a₁, hS_eq])
        have hb_ne_s : b₁ ≠ s := fun h => hC_nS s.1 hsC (by rw [← congrArg Subtype.val h]; simp [b₁, hS_eq])
        refine { preconnected := ?_, nonempty := ⟨⟨a₁, ha_ne_s⟩⟩ }
        suffices hall : ∀ (u : W₁) (hu : u ≠ s),
            (H₁.induce {w : W₁ | w ≠ s}).Reachable ⟨a₁, ha_ne_s⟩ ⟨u, hu⟩ by
          intro u v; exact (hall u.1 u.2).symm.trans (hall v.1 v.2)
        intro u hu
        have hab_reach : (H₁.induce {w : W₁ | w ≠ s}).Reachable ⟨a₁, ha_ne_s⟩ ⟨b₁, hb_ne_s⟩ :=
          SimpleGraph.Adj.reachable (Or.inr (Or.inl ⟨rfl, rfl⟩))
        rcases u.2 with huC | hua | hub
        · have hd₀_ne_s : d₀ ≠ s.1 := fun h => hd₀_nC (h ▸ hsC)
          have hu_ne_s1 : u.1 ≠ s.1 := fun h => hu (Subtype.ext h)
          have hconn_s := h2.2 ({s.1} : Finset W) (by simp)
          have hreach := hconn_s ⟨u.1, by simpa using hu_ne_s1⟩ ⟨d₀, by simpa using hd₀_ne_s⟩
          obtain ⟨r, hr⟩ := exists_isUVPath_of_reachable hreach
          let SetC : Set {w : W // w ∉ ({s.1} : Finset W)} := {w | w.1 ∈ C}
          have hd₀_nC' : (⟨d₀, by simpa using hd₀_ne_s⟩ : {w : W // w ∉ ({s.1} : Finset W)}) ∉ SetC :=
            hd₀_nC
          obtain ⟨idx, hidx, hri_C, hri1_nC, hadj_idx, hpref_C⟩ :=
            exists_first_exit_edge (S := SetC) hr huC hd₀_nC'
          have hr_to_idx : ∀ k, (hk : k ≤ idx) →
              (H₁.induce {w : W₁ | w ≠ s}).Reachable ⟨u, hu⟩
                ⟨⟨r[k].1, Or.inl (hpref_C k hk)⟩, fun h => by
                  have hval : r[k].1 = s.1 := congrArg Subtype.val h
                  exact r[k].2 (by simp [hval])⟩ := by
            intro k
            induction k with
            | zero =>
              intro hk
              have h0 : r[0]'(hr.1.length_pos) = ⟨u.1, by simpa using hu_ne_s1⟩ :=
                (head?_eq_some_iff_getElem hr.1.nonempty).mp hr.2.1
              have hval0 : (r[0]'(hr.1.length_pos)).1 = u.1 := congrArg Subtype.val h0
              have heq : ∀ (hp0 : (⟨(r[0]'(hr.1.length_pos)).1, Or.inl (hpref_C 0 hk)⟩ : W₁) ≠ s),
                  (⟨⟨(r[0]'(hr.1.length_pos)).1, Or.inl (hpref_C 0 hk)⟩, hp0⟩ :
                    {w : W₁ // w ≠ s}) = ⟨u, hu⟩ :=
                fun _ => Subtype.ext (Subtype.ext hval0)
              rw [heq]
            | succ k ihk =>
              intro hk
              exact (ihk (by omega)).trans
                (SimpleGraph.Adj.reachable (Or.inl (hr.1.adj_getElem (by omega))))
          have hreach_idx := hr_to_idx idx (le_refl idx)
          rcases hC_closed r[idx].1 hri_C r[idx + 1].1 hadj_idx with h | h | h
          · exact absurd h hri1_nC
          · have hstep : (H₁.induce {w : W₁ | w ≠ s}).Adj
                ⟨⟨r[idx].1, Or.inl hri_C⟩, fun hh =>
                  r[idx].2 (by have hv : r[idx].1 = s.1 := congrArg Subtype.val hh; simp [hv])⟩
                ⟨a₁, ha_ne_s⟩ := Or.inl (by
                  have hadj' : H.Adj r[idx].1 r[idx + 1].1 := hadj_idx
                  rw [h] at hadj'; exact hadj')
            exact (hreach_idx.trans (SimpleGraph.Adj.reachable hstep)).symm
          · have hstep : (H₁.induce {w : W₁ | w ≠ s}).Adj
                ⟨⟨r[idx].1, Or.inl hri_C⟩, fun hh =>
                  r[idx].2 (by have hv : r[idx].1 = s.1 := congrArg Subtype.val hh; simp [hv])⟩
                ⟨b₁, hb_ne_s⟩ := Or.inl (by
                  have hadj' : H.Adj r[idx].1 r[idx + 1].1 := hadj_idx
                  rw [h] at hadj'; exact hadj')
            exact hab_reach.trans (hreach_idx.trans (SimpleGraph.Adj.reachable hstep)).symm
        · have heq : (⟨u, hu⟩ : {w : W₁ // w ≠ s}) = ⟨a₁, ha_ne_s⟩ :=
            Subtype.ext (Subtype.ext hua)
          rw [heq]
        · have heq : (⟨u, hu⟩ : {w : W₁ // w ≠ s}) = ⟨b₁, hb_ne_s⟩ :=
            Subtype.ext (Subtype.ext hub)
          rw [heq]; exact hab_reach
      · have hs_nC : s.1 ∉ C := fun h => hC_nS s.1 h (by rw [hsa, hS_eq]; simp)
        let cb₁ : W₁ := ⟨cb, Or.inl hcb_C⟩
        have hcb_ne : cb₁ ≠ s := fun h => hs_nC (h ▸ hcb_C)
        refine { preconnected := ?_, nonempty := ⟨⟨cb₁, hcb_ne⟩⟩ }
        suffices hall : ∀ (u : W₁) (hu : u ≠ s),
            (H₁.induce {w : W₁ | w ≠ s}).Reachable ⟨cb₁, hcb_ne⟩ ⟨u, hu⟩ by
          intro u v; exact (hall u.1 u.2).symm.trans (hall v.1 v.2)
        intro u hu
        rcases u.2 with huC | hua | hub
        · exact hC_in_H₁_s hs_nC cb₁ u hcb_C huC
        · exact absurd (Subtype.ext (hua.trans hsa.symm)) hu
        · have hadj' : (H₁.induce {w : W₁ | w ≠ s}).Adj ⟨cb₁, hcb_ne⟩ ⟨u, hu⟩ :=
            Or.inl (by change H.Adj cb u.1; rw [hub]; exact hadj_cb.symm)
          exact SimpleGraph.Adj.reachable hadj'
      · have hs_nC : s.1 ∉ C := fun h => hC_nS s.1 h (by rw [hsb, hS_eq]; simp)
        let ca₁ : W₁ := ⟨ca, Or.inl hca_C⟩
        have hca_ne : ca₁ ≠ s := fun h => hs_nC (h ▸ hca_C)
        refine { preconnected := ?_, nonempty := ⟨⟨ca₁, hca_ne⟩⟩ }
        suffices hall : ∀ (u : W₁) (hu : u ≠ s),
            (H₁.induce {w : W₁ | w ≠ s}).Reachable ⟨ca₁, hca_ne⟩ ⟨u, hu⟩ by
          intro u v; exact (hall u.1 u.2).symm.trans (hall v.1 v.2)
        intro u hu
        rcases u.2 with huC | hua | hub
        · exact hC_in_H₁_s hs_nC ca₁ u hca_C huC
        · have hadj' : (H₁.induce {w : W₁ | w ≠ s}).Adj ⟨ca₁, hca_ne⟩ ⟨u, hu⟩ :=
            Or.inl (by change H.Adj ca u.1; rw [hua]; exact hadj_ca.symm)
          exact SimpleGraph.Adj.reachable hadj'
        · exact absurd (Subtype.ext (hub.trans hsb.symm)) hu
    by_cases hT0 : T = ∅
    · subst hT0
      have hca := hex_avoid a₁
      have hcb := hex_avoid b₁
      let c₁ : W₁ := ⟨c₀, Or.inl hc₀_C⟩
      have hc_ne_a : c₁ ≠ a₁ := fun h => hc₀ (by
        have hv : c₀ = a := congrArg Subtype.val h; rw [hv, hS_eq]; simp)
      have hc_ne_b : c₁ ≠ b₁ := fun h => hc₀ (by
        have hv : c₀ = b := congrArg Subtype.val h; rw [hv, hS_eq]; simp)
      refine { preconnected := ?_, nonempty := ⟨⟨a₁, by simp⟩⟩ }
      suffices hall : ∀ u : W₁,
          (H₁.induce ((∅ : Finset W₁) : Set W₁)ᶜ).Reachable ⟨c₁, by simp⟩ ⟨u, by simp⟩ by
        intro u v; exact (hall u.1).symm.trans (hall v.1)
      intro u
      by_cases hua : u = a₁
      · subst hua
        have hr := hcb ⟨c₁, hc_ne_b⟩ ⟨a₁, fun h => hab (congrArg Subtype.val h)⟩
        let f : H₁.induce {w : W₁ | w ≠ b₁} →g H₁.induce ((∅ : Finset W₁) : Set W₁)ᶜ :=
          { toFun := fun z => ⟨z.1, by simp⟩, map_rel' := fun h => h }
        exact hr.map f
      · have hr := hca ⟨c₁, hc_ne_a⟩ ⟨u, hua⟩
        let f : H₁.induce {w : W₁ | w ≠ a₁} →g H₁.induce ((∅ : Finset W₁) : Set W₁)ᶜ :=
          { toFun := fun z => ⟨z.1, by simp⟩, map_rel' := fun h => h }
        exact hr.map f
    · have hT1 : T.card = 1 := by
        have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hT0)
        omega
      obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp hT1
      have hcs := hex_avoid s
      let f : H₁.induce {w : W₁ | w ≠ s} →g H₁.induce (({s} : Finset W₁) : Set W₁)ᶜ :=
        { toFun := fun z => ⟨z.1, fun h => z.2 (by simpa using h)⟩, map_rel' := fun h => h }
      refine { preconnected := ?_, nonempty := ⟨f hcs.nonempty.some⟩ }
      intro ⟨u, hu⟩ ⟨v, hv⟩
      have hu' : u ≠ s := by simpa using hu
      have hv' : v ≠ s := by simpa using hv
      exact (hcs ⟨u, hu'⟩ ⟨v, hv'⟩).map f

/-- Core Bondy–Vince inductive theorem: if `H` is 2-connected, `H.Adj x y`, and every vertex
other than `x, y` has degree at least `3`, then `H - xy` contains either two cycles whose
lengths differ by `1` or `2`, or two `x`–`y` paths whose lengths differ by `1` or `2`. -/
private lemma bondy_vince_two_conn_edge :
    ∀ (n : ℕ) (W : Type u) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
      (x y : W),
      Fintype.card W = n →
      IsKConnected H 2 →
      H.Adj x y →
      (∀ v : W, v ≠ x → v ≠ y → 3 ≤ H.degree v) →
      HasCloseCycles (H.deleteEdges {s(x, y)}) ∨ HasClosePaths (H.deleteEdges {s(x, y)}) x y := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro W _ _ H _ x y hcard h2 hxy hdeg
    classical
    have hxy_ne : x ≠ y := hxy.ne
    -- First show 4 ≤ Fintype.card W
    have h4 : 4 ≤ Fintype.card W := by
      have hgt2 : 2 < Fintype.card W := h2.1
      have hlt : ({x, y} : Finset W).card < (Finset.univ : Finset W).card := by
        rw [Finset.card_pair hxy_ne, Finset.card_univ]; omega
      obtain ⟨v, _, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      have hvx : v ≠ x := fun h => hv (by simp [h])
      have hvy : v ≠ y := fun h => hv (by simp [h])
      have hdv : 3 ≤ H.degree v := hdeg v hvx hvy
      have hsub : insert v (H.neighborFinset v) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp), SimpleGraph.card_neighborFinset_eq_degree,
        Finset.card_univ] at hle
      omega
    by_cases h3 : IsKConnected H 3
    · exact bondy_vince_three_conn_edge H x y h3
    · -- Case 2: H is NOT 3-connected -> 2-vertex cut {a, b}
      have hex_cut : ∃ S : Finset W, S.card = 2 ∧ ¬ (H.induce ((S : Set W)ᶜ)).Connected := by
        unfold IsKConnected at h3
        push Not at h3
        obtain ⟨S, hSc, hnot⟩ := h3 (by omega)
        have hge2 : 2 ≤ S.card := by
          by_contra hlt2
          exact hnot (h2.2 S (by omega))
        exact ⟨S, by omega, hnot⟩
      obtain ⟨S, hScard, hnot_conn⟩ := hex_cut
      obtain ⟨a, b, hab, hS_eq⟩ := Finset.card_eq_two.mp hScard
      -- H - S is nonempty (since |W| ≥ 4 > 2 = |S|) and not connected
      have hne_compl : Nonempty ((S : Set W)ᶜ : Set W) := by
        have hlt : S.card < (Finset.univ : Finset W).card := by rw [Finset.card_univ]; omega
        obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        exact ⟨⟨w, hw⟩⟩
      have hex_unreach : ∃ (u₀ v₀ : W) (hu₀ : u₀ ∉ S) (hv₀ : v₀ ∉ S),
          ¬ (H.induce ((S : Set W)ᶜ)).Reachable ⟨u₀, hu₀⟩ ⟨v₀, hv₀⟩ := by
        by_contra hall
        push Not at hall
        apply hnot_conn
        refine { preconnected := ?_, nonempty := hne_compl }
        intro ⟨u, hu⟩ ⟨v, hv⟩
        exact hall u v hu hv
      obtain ⟨u₀, v₀, hu₀, hv₀, hunreach⟩ := hex_unreach
      let C₁ : Finset W := Finset.univ.filter (fun w => ∃ hw : w ∉ S,
        (H.induce ((S : Set W)ᶜ)).Reachable ⟨u₀, hu₀⟩ ⟨w, hw⟩)
      let C₂ : Finset W := Finset.univ.filter (fun w => ∃ hw : w ∉ S,
        (H.induce ((S : Set W)ᶜ)).Reachable ⟨v₀, hv₀⟩ ⟨w, hw⟩)
      have hC₁_ne : C₁.Nonempty := ⟨u₀, by simp [C₁, hu₀]⟩
      have hC₂_ne : C₂.Nonempty := ⟨v₀, by simp [C₂, hv₀]⟩
      have hC12_disj : ∀ w ∈ C₁, w ∉ C₂ := by
        intro w hw1 hw2
        obtain ⟨hw, hr1⟩ := (Finset.mem_filter.mp hw1).2
        obtain ⟨_, hr2⟩ := (Finset.mem_filter.mp hw2).2
        exact hunreach (hr1.trans hr2.symm)
      -- Because H.Adj x y, {x, y} cannot meet both C₁ and C₂
      have hnot_both_xy : ¬ ((x ∈ C₁ ∨ y ∈ C₁) ∧ (x ∈ C₂ ∨ y ∈ C₂)) := by
        rintro ⟨hx1 | hy1, hx2 | hy2⟩
        · exact hC12_disj x hx1 hx2
        · obtain ⟨hxS, hr1⟩ := (Finset.mem_filter.mp hx1).2
          obtain ⟨hyS, hr2⟩ := (Finset.mem_filter.mp hy2).2
          have hadj_xy : (H.induce ((S : Set W)ᶜ)).Adj ⟨x, hxS⟩ ⟨y, hyS⟩ := hxy
          exact hunreach ((hr1.trans hadj_xy.reachable).trans hr2.symm)
        · obtain ⟨hyS, hr1⟩ := (Finset.mem_filter.mp hy1).2
          obtain ⟨hxS, hr2⟩ := (Finset.mem_filter.mp hx2).2
          have hadj_yx : (H.induce ((S : Set W)ᶜ)).Adj ⟨y, hyS⟩ ⟨x, hxS⟩ := hxy.symm
          exact hunreach ((hr1.trans hadj_yx.reachable).trans hr2.symm)
        · exact hC12_disj y hy1 hy2
      -- Choose component C (disjoint from {x, y}) and another component D (disjoint from C)
      have hex_CD : ∃ (c₀ d₀ : W) (hc₀ : c₀ ∉ S) (hd₀ : d₀ ∉ S),
          ¬ (H.induce ((S : Set W)ᶜ)).Reachable ⟨c₀, hc₀⟩ ⟨d₀, hd₀⟩ ∧
          (∀ w : W, ∀ hw : w ∉ S, (H.induce ((S : Set W)ᶜ)).Reachable ⟨c₀, hc₀⟩ ⟨w, hw⟩ →
            w ≠ x ∧ w ≠ y) := by
        by_cases h1 : x ∈ C₁ ∨ y ∈ C₁
        · refine ⟨v₀, u₀, hv₀, hu₀, fun h => hunreach h.symm, ?_⟩
          intro w hw hreach
          have hw2 : w ∈ C₂ := by simp only [C₂, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hw, hreach⟩
          exact ⟨fun h => hnot_both_xy ⟨h1, Or.inl (h ▸ hw2)⟩,
            fun h => hnot_both_xy ⟨h1, Or.inr (h ▸ hw2)⟩⟩
        · refine ⟨u₀, v₀, hu₀, hv₀, hunreach, ?_⟩
          intro w hw hreach
          have hw1 : w ∈ C₁ := by simp only [C₁, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hw, hreach⟩
          exact ⟨fun h => h1 (Or.inl (h ▸ hw1)), fun h => h1 (Or.inr (h ▸ hw1))⟩
      obtain ⟨c₀, d₀, hc₀, hd₀, hcd_unreach, hC_no_xy⟩ := hex_CD
      let C : Finset W := Finset.univ.filter (fun w => ∃ hw : w ∉ S,
        (H.induce ((S : Set W)ᶜ)).Reachable ⟨c₀, hc₀⟩ ⟨w, hw⟩)
      let D : Finset W := Finset.univ.filter (fun w => ∃ hw : w ∉ S,
        (H.induce ((S : Set W)ᶜ)).Reachable ⟨d₀, hd₀⟩ ⟨w, hw⟩)
      have hc₀_C : c₀ ∈ C := by simp [C, hc₀]
      have hd₀_D : d₀ ∈ D := by simp [D, hd₀]
      have hC_nS : ∀ w ∈ C, w ∉ S := fun w hw => (Finset.mem_filter.mp hw).2.1
      have hD_nS : ∀ w ∈ D, w ∉ S := fun w hw => (Finset.mem_filter.mp hw).2.1
      have hCD_disj : ∀ w ∈ C, w ∉ D := by
        intro w hwC hwD
        obtain ⟨_, hrC⟩ := (Finset.mem_filter.mp hwC).2
        obtain ⟨_, hrD⟩ := (Finset.mem_filter.mp hwD).2
        exact hcd_unreach (hrC.trans hrD.symm)
      -- Helper: any neighbor of w ∈ C in H lies in C ∪ S
      have hC_closed : ∀ w ∈ C, ∀ z : W, H.Adj w z → z ∈ C ∨ z = a ∨ z = b := by
        intro w hwC z hadj
        by_cases hzS : z ∈ S
        · rw [hS_eq, Finset.mem_insert, Finset.mem_singleton] at hzS
          exact Or.inr hzS
        · left
          obtain ⟨hwS, hr⟩ := (Finset.mem_filter.mp hwC).2
          simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hzS, hr.trans (SimpleGraph.Adj.reachable hadj)⟩
      have hD_closed : ∀ w ∈ D, ∀ z : W, H.Adj w z → z ∈ D ∨ z = a ∨ z = b := by
        intro w hwD z hadj
        by_cases hzS : z ∈ S
        · rw [hS_eq, Finset.mem_insert, Finset.mem_singleton] at hzS
          exact Or.inr hzS
        · left
          obtain ⟨hwS, hr⟩ := (Finset.mem_filter.mp hwD).2
          simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hzS, hr.trans (SimpleGraph.Adj.reachable hadj)⟩
      -- Helper: both a and b have neighbors in C and in D (by 2-connectivity of H)
      have attach_in : ∀ (K : Finset W) (k₀ o₀ : W),
          k₀ ∈ K → o₀ ∉ K → o₀ ∉ S →
          (∀ w ∈ K, w ∉ S) →
          (∀ w ∈ K, ∀ z : W, H.Adj w z → z ∈ K ∨ z = a ∨ z = b) →
          (∃ w ∈ K, H.Adj a w) ∧ (∃ w ∈ K, H.Adj b w) := by
        intro K k₀ o₀ hk₀ ho₀_nK ho₀_nS hK_nS hK_closed
        have one_side : ∀ (p q : W), (p = a ∧ q = b) ∨ (p = b ∧ q = a) →
            ∃ w ∈ K, H.Adj p w := by
          intro p q hpq
          have hp_nK : p ∉ K := fun h => hK_nS p h (by
            rw [hS_eq]; rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp)
          have hq_nK : q ∉ K := fun h => hK_nS q h (by
            rw [hS_eq]; rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp)
          have hq_ne_k₀ : k₀ ≠ q := fun h => hq_nK (h ▸ hk₀)
          have hq_ne_o₀ : o₀ ≠ q := fun h => ho₀_nS (by
            rw [h, hS_eq]; rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp)
          have hconn_q := h2.2 ({q} : Finset W) (by simp)
          have hreach := hconn_q ⟨k₀, by simpa using hq_ne_k₀⟩ ⟨o₀, by simpa using hq_ne_o₀⟩
          obtain ⟨r, hr⟩ := exists_isUVPath_of_reachable hreach
          let SetK : Set {w : W // w ∉ ({q} : Finset W)} := {w | w.1 ∈ K}
          obtain ⟨idx, hidx, hri_K, hri1_nK, hadj_idx, _⟩ :=
            exists_first_exit_edge (S := SetK) hr hk₀ ho₀_nK
          rcases hK_closed r[idx].1 hri_K r[idx + 1].1 hadj_idx with h | h | h
          · exact absurd h hri1_nK
          · rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨r[idx].1, hri_K, by have hadj' : H.Adj r[idx].1 r[idx + 1].1 := hadj_idx; rw [h] at hadj'; exact hadj'.symm⟩
            · exact absurd (by simpa [h] using r[idx + 1].2) (by trivial)
          · rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact absurd (by simpa [h] using r[idx + 1].2) (by trivial)
            · exact ⟨r[idx].1, hri_K, by have hadj' : H.Adj r[idx].1 r[idx + 1].1 := hadj_idx; rw [h] at hadj'; exact hadj'.symm⟩
        exact ⟨one_side a b (Or.inl ⟨rfl, rfl⟩), one_side b a (Or.inr ⟨rfl, rfl⟩)⟩
      obtain ⟨⟨ca, hca_C, hadj_ca⟩, ⟨cb, hcb_C, hadj_cb⟩⟩ :=
        attach_in C c₀ d₀ hc₀_C (fun h => hCD_disj d₀ h hd₀_D) hd₀ hC_nS hC_closed
      obtain ⟨⟨da, hda_D, hadj_da⟩, ⟨db, hdb_D, hadj_db⟩⟩ :=
        attach_in D d₀ c₀ hd₀_D (hCD_disj c₀ hc₀_C) hc₀ hD_nS hD_closed
      -- Define smaller graph H₁ on W₁ = C ∪ {a, b} with edge a-b added
      let W₁ := {w : W // w ∈ C ∨ w = a ∨ w = b}
      let H₁ : SimpleGraph W₁ := twoCutGraph H C a b hab
      let a₁ : W₁ := ⟨a, Or.inr (Or.inl rfl)⟩
      let b₁ : W₁ := ⟨b, Or.inr (Or.inr rfl)⟩
      have hcard_lt : Fintype.card W₁ < n := by
        rw [← hcard]
        let S₁ : Finset W := Finset.univ.filter (fun w => w ∈ C ∨ w = a ∨ w = b)
        have hcard1 : Fintype.card W₁ = S₁.card := by
          simpa [W₁, S₁] using Fintype.card_subtype (fun w : W => w ∈ C ∨ w = a ∨ w = b)
        rw [hcard1]
        have hd₀_not : d₀ ∉ S₁ := by
          simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and]
          rintro (h | rfl | rfl)
          · exact hCD_disj d₀ h hd₀_D
          · exact hd₀ (by simp [hS_eq])
          · exact hd₀ (by simp [hS_eq])
        have hss : S₁ ⊂ Finset.univ := by
          rw [Finset.ssubset_iff_subset_ne]
          exact ⟨Finset.subset_univ _, fun h => hd₀_not (h ▸ Finset.mem_univ d₀)⟩
        simpa [Finset.card_univ] using Finset.card_lt_card hss
      have hH₁_2conn : IsKConnected H₁ 2 :=
        twoCutGraph_isKConnected H S C a b c₀ d₀ ca cb hab hS_eq h2 hc₀ hc₀_C
          (fun h => hCD_disj d₀ h hd₀_D) hC_nS
          (fun w hw => (Finset.mem_filter.mp hw).2.2) hC_closed hca_C hadj_ca hcb_C hadj_cb
      -- Verify degree ≥ 3 for all v ∈ W₁ \ {a₁, b₁}
      have hH₁_deg : ∀ v : W₁, v ≠ a₁ → v ≠ b₁ → 3 ≤ H₁.degree v := by
        intro v hva hvb
        have hvC : v.1 ∈ C := by
          rcases v.2 with h | h | h
          · exact h
          · exact absurd (Subtype.ext h) hva
          · exact absurd (Subtype.ext h) hvb
        obtain ⟨hv_nS, hrv⟩ := (Finset.mem_filter.mp hvC).2
        obtain ⟨hvx, hvy⟩ := hC_no_xy v.1 hv_nS hrv
        have h3v : 3 ≤ H.degree v.1 := hdeg v.1 hvx hvy
        have hsub : H.neighborFinset v.1 ⊆ (H₁.neighborFinset v).image Subtype.val := by
          intro w hw
          have hadj : H.Adj v.1 w := (SimpleGraph.mem_neighborFinset H v.1 w).mp hw
          have hw_mem : w ∈ C ∨ w = a ∨ w = b := hC_closed v.1 hvC w hadj
          rw [Finset.mem_image]
          exact ⟨⟨w, hw_mem⟩, (SimpleGraph.mem_neighborFinset H₁ v ⟨w, hw_mem⟩).mpr (Or.inl hadj), rfl⟩
        have h1 := Finset.card_le_card hsub
        have h2' := Finset.card_image_le (f := Subtype.val) (s := H₁.neighborFinset v)
        rw [SimpleGraph.card_neighborFinset_eq_degree] at h1 h2'
        omega
      -- Apply induction hypothesis to (H₁, a₁, b₁)
      have hH₁_ab : H₁.Adj a₁ b₁ := Or.inr (Or.inl ⟨rfl, rfl⟩)
      have hIH := ih (Fintype.card W₁) hcard_lt W₁ H₁ a₁ b₁ rfl hH₁_2conn hH₁_ab hH₁_deg
      -- Construct injective hom emb : H₁ - a₁b₁ →g H - xy
      let emb : H₁.deleteEdges {s(a₁, b₁)} →g H.deleteEdges {s(x, y)} :=
        { toFun := Subtype.val
          map_rel' := by
            intro u v huv
            rw [SimpleGraph.deleteEdges_adj] at huv ⊢
            obtain ⟨hadj1, hne_ab⟩ := huv
            simp only [Set.mem_singleton_iff] at hne_ab ⊢
            have hne_ab_val : s(u.1, v.1) ≠ s(a, b) := by
              intro h; apply hne_ab
              rw [Sym2.eq_iff] at h ⊢
              rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
              · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
            have hadjH : H.Adj u.1 v.1 := by
              rcases hadj1 with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact h
              · exact absurd (Sym2.eq_iff.mpr (Or.inl ⟨h1, h2⟩)) hne_ab_val
              · exact absurd (Sym2.eq_iff.mpr (Or.inr ⟨h1, h2⟩)) hne_ab_val
            refine ⟨hadjH, ?_⟩
            intro hxy_eq
            apply hne_ab_val
            rw [Sym2.eq_iff] at hxy_eq ⊢
            have hx_nC : x ∉ C := fun hxC => by
              obtain ⟨hxS, hrx⟩ := (Finset.mem_filter.mp hxC).2
              exact (hC_no_xy x hxS hrx).1 rfl
            have hy_nC : y ∉ C := fun hyC => by
              obtain ⟨hyS, hry⟩ := (Finset.mem_filter.mp hyC).2
              exact (hC_no_xy y hyS hry).2 rfl
            have hu_ab : u.1 = a ∨ u.1 = b := by
              rcases u.2 with huC | hua | hub
              · rcases hxy_eq with ⟨h1, _⟩ | ⟨h1, _⟩
                · exact absurd (h1 ▸ huC) hx_nC
                · exact absurd (h1 ▸ huC) hy_nC
              · exact Or.inl hua
              · exact Or.inr hub
            have hv_ab : v.1 = a ∨ v.1 = b := by
              rcases v.2 with hvC | hva | hvb
              · rcases hxy_eq with ⟨_, h2⟩ | ⟨_, h2⟩
                · exact absurd (h2 ▸ hvC) hy_nC
                · exact absurd (h2 ▸ hvC) hx_nC
              · exact Or.inl hva
              · exact Or.inr hvb
            rcases hu_ab with hua | hub <;> rcases hv_ab with hva | hvb
            · exact absurd (hua.trans hva.symm) hadjH.ne
            · exact Or.inl ⟨hua, hvb⟩
            · exact Or.inr ⟨hub, hva⟩
            · exact absurd (hub.trans hvb.symm) hadjH.ne }
      rcases hIH with hcyc | hpaths
      · exact Or.inl (hasCloseCycles_of_injective_hom emb Subtype.val_injective hcyc)
      · -- Two a₁-b₁ paths in H₁ - a₁b₁ -> splice with an a-b path Q through D!
        obtain ⟨p₁, p₂, hp₁, hp₂, hlt, hle⟩ := hpaths
        let A₁ := p₁.map Subtype.val
        let A₂ := p₂.map Subtype.val
        have hA₁ : IsUVPath (H.deleteEdges {s(x, y)}) a b A₁ := hp₁.map emb Subtype.val_injective
        have hA₂ : IsUVPath (H.deleteEdges {s(x, y)}) a b A₂ := hp₂.map emb Subtype.val_injective
        -- Build simple a-b path Q through D (internal vertices in D, disjoint from C ∪ {a, b})
        obtain ⟨hda_nS, hr_da⟩ := (Finset.mem_filter.mp hda_D).2
        obtain ⟨hdb_nS, hr_db⟩ := (Finset.mem_filter.mp hdb_D).2
        obtain ⟨q₀, hq₀⟩ := exists_isUVPath_of_reachable (hr_da.symm.trans hr_db)
        have hq₀_D : ∀ k, (hk : k < q₀.length) → q₀[k].1 ∈ D := by
          intro k
          induction k with
          | zero =>
            intro hk
            have h0 : q₀[0]'(hq₀.1.length_pos) = ⟨da, hda_nS⟩ :=
              (head?_eq_some_iff_getElem hq₀.1.nonempty).mp hq₀.2.1
            have hv0 : q₀[0].1 = da := congrArg Subtype.val h0
            rwa [hv0]
          | succ k ihk =>
            intro hk
            have hprev := ihk (by omega)
            have hadj_k : H.Adj q₀[k].1 q₀[k + 1].1 := hq₀.1.adj_getElem hk
            rcases hD_closed q₀[k].1 hprev q₀[k + 1].1 hadj_k with h | h | h
            · exact h
            · exact absurd (by simp [hS_eq, h]) q₀[k + 1].2
            · exact absurd (by simp [hS_eq, h]) q₀[k + 1].2
        let q := q₀.map Subtype.val
        have hq_path : IsUVPath H da db q :=
          hq₀.map (SimpleGraph.Embedding.induce ((S : Set W)ᶜ)).toHom Subtype.val_injective
        have hq_in_D : ∀ w ∈ q, w ∈ D := by
          intro w hw
          obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hw
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hz
          exact hq₀_D k hk
        have ha_nq : a ∉ q := fun h => hD_nS a (hq_in_D a h) (by simp [hS_eq])
        have hb_nq : b ∉ q := fun h => hD_nS b (hq_in_D b h) (by simp [hS_eq])
        let Q := (a :: q) ++ [b]
        have hQ : IsUVPath H a b Q := by
          have h1 : IsSimplePath H (a :: q) := by
            refine hq_path.1.cons ha_nq ?_
            have hhd : q.head hq_path.1.nonempty = da := by
              have := hq_path.2.1; rw [List.head?_eq_some_head hq_path.1.nonempty] at this
              exact Option.some.inj this
            rw [hhd]; exact hadj_da
          have h2 : IsSimplePath H Q := by
            refine h1.concat ?_ ?_
            · simp [hab.symm, hb_nq]
            · have hgl : (a :: q).getLast h1.nonempty = db := by
                rw [List.getLast_cons hq_path.1.nonempty]
                have := hq_path.2.2; rw [List.getLast?_eq_some_getLast hq_path.1.nonempty] at this
                exact Option.some.inj this
              rw [hgl]; exact hadj_db.symm
          exact ⟨h2, by simp [Q], by rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl⟩
        have hQ3 : 3 ≤ Q.length := by
          have := hq_path.1.length_pos
          simp [Q]; omega
        have hdisj : ∀ z ∈ Q, (z ∈ A₁ ∨ z ∈ A₂) → z = a ∨ z = b := by
          intro z hzQ hzA
          have hz_W₁ : z ∈ C ∨ z = a ∨ z = b := by
            rcases hzA with h1 | h2
            · obtain ⟨w, _, rfl⟩ := List.mem_map.mp h1; exact w.2
            · obtain ⟨w, _, rfl⟩ := List.mem_map.mp h2; exact w.2
          simp only [Q, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hzQ
          rcases hzQ with (rfl | hzq) | rfl
          · exact Or.inl rfl
          · have hzD : z ∈ D := hq_in_D z hzq
            rcases hz_W₁ with hzC | rfl | rfl
            · exact absurd hzD (hCD_disj z hzC)
            · exact Or.inl rfl
            · exact Or.inr rfl
          · exact Or.inr rfl
        exact splice_paths_or_cycles hA₁ hA₂
          ⟨by simpa [A₁, A₂] using hlt, by simpa [A₁, A₂] using hle⟩ hQ hQ3 hdisj

/-- End-block lemma: every finite connected graph with at least `2` vertices and at most one
vertex `x₀` of degree `< 3` contains an induced 2-connected subgraph with at most one vertex
of degree `< 3`. -/
private lemma exists_two_conn_end_block :
    ∀ (n : ℕ) (W : Type u) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
      (x₀ : W),
      Fintype.card W = n →
      H.Connected →
      2 ≤ Fintype.card W →
      (∀ v : W, v ≠ x₀ → 3 ≤ H.degree v) →
      ∃ (S : Finset W) (r : {w : W // w ∈ S}),
        IsKConnected (H.induce (S : Set W)) 2 ∧
        (∀ v : {w : W // w ∈ S}, v ≠ r → 3 ≤ (H.induce (S : Set W)).degree v) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro W _ _ H _ x₀ hcard hconn hge2 hdeg
    classical
    have h4 : 4 ≤ Fintype.card W := by
      have hlt : ({x₀} : Finset W).card < (Finset.univ : Finset W).card := by
        rw [Finset.card_singleton, Finset.card_univ]; omega
      obtain ⟨v, _, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      have hvx : v ≠ x₀ := by simpa using hv
      have hdv : 3 ≤ H.degree v := hdeg v hvx
      have hle := Finset.card_le_card (Finset.subset_univ (insert v (H.neighborFinset v)))
      rw [Finset.card_insert_of_notMem (by simp), SimpleGraph.card_neighborFinset_eq_degree,
        Finset.card_univ] at hle
      omega
    by_cases h2 : IsKConnected H 2
    · refine ⟨Finset.univ, ⟨x₀, Finset.mem_univ x₀⟩, ?_, ?_⟩
      · -- H.induce univ is isomorphic to H
        refine ⟨by simpa using h2.1, ?_⟩
        intro T hT
        let T' : Finset W := T.image Subtype.val
        have hT' : T'.card < 2 := lt_of_le_of_lt Finset.card_image_le hT
        have hconn' := h2.2 T' hT'
        let f : H.induce ((T' : Set W)ᶜ) →g
            (H.induce ((Finset.univ : Finset W) : Set W)).induce ((T : Set _)ᶜ) :=
          { toFun := fun z =>
              ⟨⟨z.1, Finset.mem_univ _⟩,
                fun h => z.2 (Finset.mem_coe.mpr (Finset.mem_image_of_mem Subtype.val (Finset.mem_coe.mp h)))⟩
            map_rel' := fun h => h }
        refine { preconnected := ?_, nonempty := ⟨f hconn'.nonempty.some⟩ }
        intro ⟨⟨u, hu⟩, huT⟩ ⟨⟨v, hv⟩, hvT⟩
        have hu' : u ∉ T' := by
          intro h; obtain ⟨⟨w, hw⟩, hwT, rfl⟩ := Finset.mem_image.mp h
          exact huT hwT
        have hv' : v ∉ T' := by
          intro h; obtain ⟨⟨w, hw⟩, hwT, rfl⟩ := Finset.mem_image.mp h
          exact hvT hwT
        exact (hconn' ⟨u, hu'⟩ ⟨v, hv'⟩).map f
      · intro v hv
        have hvx : v.1 ≠ x₀ := fun h => hv (Subtype.ext h)
        have hdv : 3 ≤ H.degree v.1 := hdeg v.1 hvx
        have hsub : H.neighborFinset v.1 ⊆
            ((H.induce ((Finset.univ : Finset W) : Set W)).neighborFinset v).image Subtype.val := by
          intro w hw
          have hadj := (SimpleGraph.mem_neighborFinset H v.1 w).mp hw
          rw [Finset.mem_image]
          exact ⟨⟨w, Finset.mem_univ _⟩,
            (SimpleGraph.mem_neighborFinset _ v ⟨w, Finset.mem_univ _⟩).mpr hadj, rfl⟩
        have h1 := Finset.card_le_card hsub
        have h2' := Finset.card_image_le (f := Subtype.val)
          (s := (H.induce ((Finset.univ : Finset W) : Set W)).neighborFinset v)
        rw [SimpleGraph.card_neighborFinset_eq_degree] at h1 h2'
        omega
    · -- H is not 2-connected -> has a cut-vertex c
      have hex_cut : ∃ c : W, ¬ (H.induce (({c} : Finset W) : Set W)ᶜ).Connected := by
        unfold IsKConnected at h2
        push Not at h2
        obtain ⟨T, hTc, hnot⟩ := h2 (by omega)
        by_cases hT0 : T = ∅
        · subst hT0
          exfalso; apply hnot
          let f : H →g H.induce ((∅ : Finset W) : Set W)ᶜ :=
            { toFun := fun z => ⟨z, by simp⟩, map_rel' := fun h => h }
          refine { preconnected := ?_, nonempty := ⟨f x₀⟩ }
          intro ⟨u, _⟩ ⟨v, _⟩
          exact (hconn u v).map f
        · have hT1 : T.card = 1 := by
            have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hT0)
            omega
          obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp hT1
          exact ⟨c, hnot⟩
      obtain ⟨c, hnot_conn⟩ := hex_cut
      have hne_c : Nonempty ((({c} : Finset W) : Set W)ᶜ : Set W) := by
        have hlt : ({c} : Finset W).card < (Finset.univ : Finset W).card := by
          rw [Finset.card_singleton, Finset.card_univ]; omega
        obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        exact ⟨⟨w, hw⟩⟩
      have hex_unreach : ∃ (u₀ v₀ : W) (hu₀ : u₀ ≠ c) (hv₀ : v₀ ≠ c),
          ¬ (H.induce (({c} : Finset W) : Set W)ᶜ).Reachable
            ⟨u₀, by simpa using hu₀⟩ ⟨v₀, by simpa using hv₀⟩ := by
        by_contra hall
        push Not at hall
        apply hnot_conn
        refine { preconnected := ?_, nonempty := hne_c }
        intro ⟨u, hu⟩ ⟨v, hv⟩
        exact hall u v (by simpa using hu) (by simpa using hv)
      obtain ⟨u₀, v₀, hu₀, hv₀, hunreach⟩ := hex_unreach
      -- Choose a component D of H - c NOT containing x₀, with another vertex o₀ ≠ c outside D
      have hex_D : ∃ (d₀ o₀ : W) (hd₀ : d₀ ≠ c) (ho₀ : o₀ ≠ c),
          ¬ (H.induce (({c} : Finset W) : Set W)ᶜ).Reachable
            ⟨d₀, by simpa using hd₀⟩ ⟨o₀, by simpa using ho₀⟩ ∧
          (∀ w : W, ∀ hw : w ≠ c,
            (H.induce (({c} : Finset W) : Set W)ᶜ).Reachable
              ⟨d₀, by simpa using hd₀⟩ ⟨w, by simpa using hw⟩ → w ≠ x₀) := by
        by_cases hxc : x₀ = c
        · refine ⟨u₀, v₀, hu₀, hv₀, hunreach, fun w hw _ => hxc.symm ▸ hw⟩
        · by_cases hrx : (H.induce (({c} : Finset W) : Set W)ᶜ).Reachable
              ⟨u₀, by simpa using hu₀⟩ ⟨x₀, by simpa using hxc⟩
          · refine ⟨v₀, u₀, hv₀, hu₀, fun h => hunreach h.symm, fun w hw hrw hwx => ?_⟩
            subst hwx
            exact hunreach (hrx.trans hrw.symm)
          · refine ⟨u₀, v₀, hu₀, hv₀, hunreach, fun w hw hrw hwx => ?_⟩
            subst hwx
            exact hrx hrw
      obtain ⟨d₀, o₀, hd₀, ho₀, hdo_unreach, hD_nox₀⟩ := hex_D
      let D : Finset W := Finset.univ.filter (fun w => ∃ hw : w ≠ c,
        (H.induce (({c} : Finset W) : Set W)ᶜ).Reachable
          ⟨d₀, by simpa using hd₀⟩ ⟨w, by simpa using hw⟩)
      have hd₀_D : d₀ ∈ D := by simp [D, hd₀]
      have hc_nD : c ∉ D := fun h => (Finset.mem_filter.mp h).2.1 rfl
      have ho₀_nD : o₀ ∉ D := fun h => hdo_unreach (Finset.mem_filter.mp h).2.2
      have hD_closed : ∀ w ∈ D, ∀ z : W, H.Adj w z → z ∈ D ∨ z = c := by
        intro w hwD z hadj
        by_cases hzc : z = c
        · exact Or.inr hzc
        · left
          obtain ⟨hwc, hr⟩ := (Finset.mem_filter.mp hwD).2
          simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hzc, hr.trans (SimpleGraph.Adj.reachable hadj)⟩
      let S' : Finset W := insert c D
      let W' := {w : W // w ∈ S'}
      let H' := H.induce (S' : Set W)
      have hcard_lt : Fintype.card W' < n := by
        rw [← hcard, Fintype.card_coe]
        have ho₀_nS' : o₀ ∉ S' := by simp [S', ho₀, ho₀_nD]
        have hss : S' ⊂ Finset.univ := by
          rw [Finset.ssubset_iff_subset_ne]
          exact ⟨Finset.subset_univ _, fun h => ho₀_nS' (h ▸ Finset.mem_univ o₀)⟩
        simpa [Finset.card_univ] using Finset.card_lt_card hss
      have hge2' : 2 ≤ Fintype.card W' := by
        rw [Fintype.card_coe]
        have hsub : ({c, d₀} : Finset W) ⊆ S' := by
          intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with hwc | hwd
          · rw [hwc]; exact Finset.mem_insert_self c D
          · rw [hwd]; exact Finset.mem_insert_of_mem hd₀_D
        have hle := Finset.card_le_card hsub
        rw [Finset.card_pair hd₀.symm] at hle
        exact hle
      -- c has a neighbor in D (since H is connected)
      have hex_cd : ∃ w ∈ D, H.Adj c w := by
        obtain ⟨r, hr⟩ := exists_isUVPath_of_reachable (hconn d₀ c)
        let SetD : Set W := (D : Set W)
        obtain ⟨idx, hidx, hri_D, hri1_nD, hadj_idx, _⟩ :=
          exists_first_exit_edge hr hd₀_D hc_nD
        rcases hD_closed r[idx] hri_D r[idx + 1] hadj_idx with h | h
        · exact absurd h hri1_nD
        · exact ⟨r[idx], hri_D, h ▸ hadj_idx.symm⟩
      obtain ⟨dc, hdc_D, hadj_dc⟩ := hex_cd
      -- H' is connected
      have hconn' : H'.Connected := by
        let c' : W' := ⟨c, Finset.mem_insert_self c D⟩
        let dc' : W' := ⟨dc, Finset.mem_insert_of_mem hdc_D⟩
        refine { preconnected := ?_, nonempty := ⟨c'⟩ }
        suffices hall : ∀ u : W', H'.Reachable dc' u by
          intro u v; exact (hall u).symm.trans (hall v)
        intro u
        by_cases huc : u.1 = c
        · have heq : u = c' := Subtype.ext huc
          rw [heq]; exact SimpleGraph.Adj.reachable hadj_dc.symm
        · have huD : u.1 ∈ D := by
            have := u.2; simp only [S', Finset.mem_insert] at this
            exact this.resolve_left huc
          obtain ⟨hdc_ne, hr_dc⟩ := (Finset.mem_filter.mp hdc_D).2
          obtain ⟨hu_ne, hr_u⟩ := (Finset.mem_filter.mp huD).2
          obtain ⟨r, hr⟩ := exists_isUVPath_of_reachable (hr_dc.symm.trans hr_u)
          have hr_D : ∀ k, (hk : k < r.length) → r[k].1 ∈ D := by
            intro k
            induction k with
            | zero =>
              intro hk
              have h0 : r[0]'(hr.1.length_pos) = ⟨dc, by simpa using hdc_ne⟩ :=
                (head?_eq_some_iff_getElem hr.1.nonempty).mp hr.2.1
              have hv0 : r[0].1 = dc := congrArg Subtype.val h0
              rwa [hv0]
            | succ k ihk =>
              intro hk
              have hprev := ihk (by omega)
              rcases hD_closed r[k].1 hprev r[k + 1].1 (hr.1.adj_getElem hk) with h | h
              · exact h
              · exact absurd (by simp [h]) r[k + 1].2
          have hstep : ∀ k, (hk : k < r.length) →
              H'.Reachable dc' ⟨r[k].1, Finset.mem_insert_of_mem (hr_D k hk)⟩ := by
            intro k
            induction k with
            | zero =>
              intro hk
              have h0 : r[0]'(hr.1.length_pos) = ⟨dc, by simpa using hdc_ne⟩ :=
                (head?_eq_some_iff_getElem hr.1.nonempty).mp hr.2.1
              have hval0 : (r[0]'(hr.1.length_pos)).1 = dc := congrArg Subtype.val h0
              have heq : (⟨(r[0]'(hr.1.length_pos)).1, Finset.mem_insert_of_mem (hr_D 0 hk)⟩ : W') = dc' :=
                Subtype.ext hval0
              rw [heq]
            | succ k ihk =>
              intro hk
              exact (ihk (by omega)).trans (SimpleGraph.Adj.reachable (hr.1.adj_getElem hk))
          have hlast_idx : r.length - 1 < r.length := by have := hr.1.length_pos; omega
          have hlast := hstep (r.length - 1) hlast_idx
          have hrl : r[r.length - 1]'hlast_idx = ⟨u.1, by simpa using hu_ne⟩ :=
            (getLast?_eq_some_iff_getElem hr.1.nonempty).mp hr.2.2
          have hvall : (r[r.length - 1]'hlast_idx).1 = u.1 := congrArg Subtype.val hrl
          have heq : (⟨(r[r.length - 1]'hlast_idx).1,
              Finset.mem_insert_of_mem (hr_D (r.length - 1) hlast_idx)⟩ : W') = u :=
            Subtype.ext hvall
          rwa [heq] at hlast
      -- Every vertex of W' \ {c'} has degree ≥ 3 in H'
      let c' : W' := ⟨c, Finset.mem_insert_self c D⟩
      have hdeg' : ∀ v : W', v ≠ c' → 3 ≤ H'.degree v := by
        intro v hvc
        have hvD : v.1 ∈ D := by
          have := v.2; simp only [S', Finset.mem_insert] at this
          exact this.resolve_left (fun h => hvc (Subtype.ext h))
        obtain ⟨hvc1, hrv⟩ := (Finset.mem_filter.mp hvD).2
        have hvx₀ : v.1 ≠ x₀ := hD_nox₀ v.1 hvc1 hrv
        have h3v : 3 ≤ H.degree v.1 := hdeg v.1 hvx₀
        have hsub : H.neighborFinset v.1 ⊆ (H'.neighborFinset v).image Subtype.val := by
          intro w hw
          have hadj := (SimpleGraph.mem_neighborFinset H v.1 w).mp hw
          have hw_S' : w ∈ S' := by
            rcases hD_closed v.1 hvD w hadj with h | hwc
            · exact Finset.mem_insert_of_mem h
            · rw [hwc]; exact Finset.mem_insert_self c D
          rw [Finset.mem_image]
          exact ⟨⟨w, hw_S'⟩, (SimpleGraph.mem_neighborFinset H' v ⟨w, hw_S'⟩).mpr hadj, rfl⟩
        have h1 := Finset.card_le_card hsub
        have h2' := Finset.card_image_le (f := Subtype.val) (s := H'.neighborFinset v)
        rw [SimpleGraph.card_neighborFinset_eq_degree] at h1 h2'
        omega
      -- Recurse on (W', H', c')
      obtain ⟨S₂, r₂, h2₂, hdeg₂⟩ := ih (Fintype.card W') hcard_lt W' H' c' rfl hconn' hge2' hdeg'
      -- Map S₂ ⊆ W' back to S_out ⊆ W
      let S_out : Finset W := S₂.image Subtype.val
      let e_iso : H'.induce (S₂ : Set W') ≃g H.induce (S_out : Set W) :=
        { toFun := fun z => ⟨z.1.1, Finset.mem_image_of_mem _ z.2⟩
          invFun := fun z =>
            let h := Finset.mem_image.mp z.2
            have hzS' : z.1 ∈ S' := h.choose_spec.2 ▸ h.choose.2
            ⟨⟨z.1, hzS'⟩, by
              have hc_eq : h.choose = ⟨z.1, hzS'⟩ := Subtype.ext h.choose_spec.2
              exact hc_eq ▸ h.choose_spec.1⟩
          left_inv := by intro ⟨⟨z, hz1⟩, hz2⟩; rfl
          right_inv := by intro ⟨z, hz⟩; rfl
          map_rel_iff' := by intro u v; rfl }
      refine ⟨S_out, e_iso r₂, ?_, ?_⟩
      · refine ⟨by rw [← Fintype.card_congr e_iso.toEquiv]; exact h2₂.1, ?_⟩
        intro T hT
        let T' : Finset {w : W' // w ∈ S₂} := T.image e_iso.symm
        have hT' : T'.card < 2 := lt_of_le_of_lt Finset.card_image_le hT
        have hconnT := h2₂.2 T' hT'
        let f : (H'.induce (S₂ : Set W')).induce ((T' : Set _)ᶜ) →g
            (H.induce (S_out : Set W)).induce ((T : Set _)ᶜ) :=
          { toFun := fun z => ⟨e_iso z.1, fun h => z.2 (Finset.mem_coe.mpr
              (Finset.mem_image.mpr ⟨e_iso z.1, Finset.mem_coe.mp h, e_iso.symm_apply_apply z.1⟩))⟩
            map_rel' := fun h => (e_iso.map_rel_iff).mpr h }
        refine { preconnected := ?_, nonempty := ⟨f hconnT.nonempty.some⟩ }
        intro ⟨u, hu⟩ ⟨v, hv⟩
        have hu' : e_iso.symm u ∉ T' := by
          intro h
          obtain ⟨w, hwT, heqw⟩ := Finset.mem_image.mp h
          have : w = u := e_iso.symm.injective heqw
          exact hu (this ▸ hwT)
        have hv' : e_iso.symm v ∉ T' := by
          intro h
          obtain ⟨w, hwT, heqw⟩ := Finset.mem_image.mp h
          have : w = v := e_iso.symm.injective heqw
          exact hv (this ▸ hwT)
        have hr := (hconnT ⟨e_iso.symm u, hu'⟩ ⟨e_iso.symm v, hv'⟩).map f
        have hequ : f ⟨e_iso.symm u, hu'⟩ = ⟨u, hu⟩ := Subtype.ext (e_iso.apply_symm_apply u)
        have heqv : f ⟨e_iso.symm v, hv'⟩ = ⟨v, hv⟩ := Subtype.ext (e_iso.apply_symm_apply v)
        rwa [hequ, heqv] at hr
      · intro v hv
        have hv' : e_iso.symm v ≠ r₂ := fun h => hv (by rw [← h, e_iso.apply_symm_apply])
        have h3v := hdeg₂ (e_iso.symm v) hv'
        have hdeg_eq : (H.induce (S_out : Set W)).degree v =
            (H'.induce (S₂ : Set W')).degree (e_iso.symm v) := by
          rw [← e_iso.degree_eq (e_iso.symm v), e_iso.apply_symm_apply]
        omega

/--
Bondy and Vince (1998): every finite graph with minimum degree at least `3` has two cycles
whose lengths differ by `1` or `2`.
-/
theorem erdos_751.variants.bondy_vince {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : 3 ≤ G.minDegree) :
    ∃ m ∈ G.cycleLengths, ∃ m' ∈ G.cycleLengths, m < m' ∧ m' ≤ m + 2 := by
  classical
  -- First, V must be nonempty (otherwise minDegree = 0)
  have hneV : Nonempty V := by
    by_contra h
    have : IsEmpty V := not_nonempty_iff.mp h
    have h0 : G.minDegree = 0 := by
      simp [SimpleGraph.minDegree]
    omega
  obtain ⟨v₀⟩ := hneV
  have hdeg_all : ∀ v : V, 3 ≤ G.degree v := fun v => le_trans hG (G.minDegree_le_degree v)
  -- Pass to the connected component of v₀
  let C₀ : Finset V := Finset.univ.filter (fun w => G.Reachable v₀ w)
  let W₀ := {w : V // w ∈ C₀}
  let H₀ := G.induce (C₀ : Set V)
  have hv₀_C₀ : v₀ ∈ C₀ := by simp [C₀]
  have hconn₀ : H₀.Connected := by
    let r₀ : W₀ := ⟨v₀, hv₀_C₀⟩
    refine { preconnected := ?_, nonempty := ⟨r₀⟩ }
    suffices hall : ∀ u : W₀, H₀.Reachable r₀ u by
      intro u v; exact (hall u).symm.trans (hall v)
    intro u
    have hru : G.Reachable v₀ u.1 := (Finset.mem_filter.mp u.2).2
    obtain ⟨p, hp⟩ := exists_isUVPath_of_reachable hru
    have hp_C₀ : ∀ k, (hk : k < p.length) → p[k] ∈ C₀ := by
      intro k
      induction k with
      | zero =>
        intro hk
        have h0 : p[0]'(hp.1.length_pos) = v₀ :=
          (head?_eq_some_iff_getElem hp.1.nonempty).mp hp.2.1
        rw [h0]; exact hv₀_C₀
      | succ k ihk =>
        intro hk
        have hprev := (Finset.mem_filter.mp (ihk (by omega))).2
        simp only [C₀, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hprev.trans (SimpleGraph.Adj.reachable (hp.1.adj_getElem hk))
    have hstep : ∀ k, (hk : k < p.length) → H₀.Reachable r₀ ⟨p[k], hp_C₀ k hk⟩ := by
      intro k
      induction k with
      | zero =>
        intro hk
        have h0 : p[0]'(hp.1.length_pos) = v₀ :=
          (head?_eq_some_iff_getElem hp.1.nonempty).mp hp.2.1
        have heq : (⟨p[0], hp_C₀ 0 hk⟩ : W₀) = r₀ := Subtype.ext h0
        rw [heq]
      | succ k ihk =>
        intro hk
        exact (ihk (by omega)).trans (SimpleGraph.Adj.reachable (hp.1.adj_getElem hk))
    have hlast_idx : p.length - 1 < p.length := by have := hp.1.length_pos; omega
    have hlast := hstep (p.length - 1) hlast_idx
    have hpl : p[p.length - 1]'hlast_idx = u.1 :=
      (getLast?_eq_some_iff_getElem hp.1.nonempty).mp hp.2.2
    have heq : (⟨p[p.length - 1]'hlast_idx, hp_C₀ (p.length - 1) hlast_idx⟩ : W₀) = u :=
      Subtype.ext hpl
    rwa [heq] at hlast
  have hdeg₀ : ∀ v : W₀, 3 ≤ H₀.degree v := by
    intro v
    have h3v : 3 ≤ G.degree v.1 := hdeg_all v.1
    have hsub : G.neighborFinset v.1 ⊆ (H₀.neighborFinset v).image Subtype.val := by
      intro w hw
      have hadj := (SimpleGraph.mem_neighborFinset G v.1 w).mp hw
      have hw_C₀ : w ∈ C₀ := by
        simp only [C₀, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (Finset.mem_filter.mp v.2).2.trans (SimpleGraph.Adj.reachable hadj)
      rw [Finset.mem_image]
      exact ⟨⟨w, hw_C₀⟩, (SimpleGraph.mem_neighborFinset H₀ v ⟨w, hw_C₀⟩).mpr hadj, rfl⟩
    have h1 := Finset.card_le_card hsub
    have h2' := Finset.card_image_le (f := Subtype.val) (s := H₀.neighborFinset v)
    rw [SimpleGraph.card_neighborFinset_eq_degree] at h1 h2'
    omega
  have hge2₀ : 2 ≤ Fintype.card W₀ := by
    have h3v : 3 ≤ H₀.degree ⟨v₀, hv₀_C₀⟩ := hdeg₀ ⟨v₀, hv₀_C₀⟩
    have hle : H₀.degree ⟨v₀, hv₀_C₀⟩ ≤ Fintype.card W₀ := by
      have h1 := Finset.card_le_card (Finset.subset_univ (H₀.neighborFinset ⟨v₀, hv₀_C₀⟩))
      rwa [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_univ] at h1
    omega
  -- Extract 2-connected end-block B of H₀
  obtain ⟨S, r, h2B, hdegB⟩ := exists_two_conn_end_block (Fintype.card W₀) W₀ H₀ ⟨v₀, hv₀_C₀⟩
    rfl hconn₀ hge2₀ (fun v _ => hdeg₀ v)
  let B := H₀.induce (S : Set W₀)
  -- Pick any neighbor y₀ of r in B (exists since B is 2-connected)
  have hex_y₀ : ∃ y₀ : {w : W₀ // w ∈ S}, B.Adj r y₀ := by
    have hlt : ({r} : Finset {w : W₀ // w ∈ S}).card <
        (Finset.univ : Finset {w : W₀ // w ∈ S}).card := by
      rw [Finset.card_singleton, Finset.card_univ]
      have hcard_gt : 2 < Fintype.card {w : W₀ // w ∈ S} := h2B.1
      omega
    obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hwr : w ≠ r := by simpa using hw
    have hconnB := h2B.2 ∅ (by simp)
    obtain ⟨walk⟩ := hconnB ⟨r, by simp⟩ ⟨w, by simp⟩
    cases walk with
    | nil => exact absurd rfl hwr
    | @cons _ b _ hadj _ => exact ⟨b.1, hadj⟩
  obtain ⟨y₀, hry₀⟩ := hex_y₀
  -- Apply Bondy–Vince inductive theorem to (B, r, y₀)
  have hBV := bondy_vince_two_conn_edge (Fintype.card {w : W₀ // w ∈ S}) {w : W₀ // w ∈ S}
    B r y₀ rfl h2B hry₀ (fun v hv _ => hdegB v hv)
  have hB_close : HasCloseCycles B := by
    rcases hBV with hcyc | hpaths
    · exact hasCloseCycles_of_injective_hom
        (SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_le _)) Function.injective_id hcyc
    · obtain ⟨p₁, p₂, hp₁, hp₂, hlt, hle⟩ := hpaths
      have mk_cyc : ∀ {p : List {w : W₀ // w ∈ S}},
          IsUVPath (B.deleteEdges {s(r, y₀)}) r y₀ p →
          p.length ∈ B.cycleLengths := by
        intro p hp
        have hpB : IsUVPath B r y₀ p := hp.of_le (SimpleGraph.deleteEdges_le _)
        have hlen3 : 3 ≤ p.length := by
          have hne_ry : r ≠ y₀ := hry₀.ne
          have h2p := hp.two_le_length hne_ry
          by_contra hlt3
          have heq2 : p.length = 2 := by omega
          rcases p with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp at heq2
          have ha : a = r := by simpa using hp.2.1
          have hb : b = y₀ := by simpa using hp.2.2
          subst a; subst b
          have hadj_del : (B.deleteEdges {s(r, y₀)}).Adj r y₀ :=
            (List.isChain_cons_cons.mp hp.1.chain).1
          rw [SimpleGraph.deleteEdges_adj] at hadj_del
          exact hadj_del.2 (by simp)
        have hne := hpB.1.nonempty
        have hclose : B.Adj (p.getLast hne) (p.head hne) := by
          have hl : p.getLast hne = y₀ := by
            have h := hpB.2.2; rw [List.getLast?_eq_some_getLast hne] at h; exact Option.some.inj h
          have hh : p.head hne = r := by
            have h := hpB.2.1; rw [List.head?_eq_some_head hne] at h; exact Option.some.inj h
          rw [hl, hh]; exact hry₀.symm
        exact isSimpleCycle_to_cycleLengths ⟨hlen3, hpB.1.nodup, hpB.1.chain, hclose⟩
      exact ⟨p₁.length, mk_cyc hp₁, p₂.length, mk_cyc hp₂, hlt, hle⟩
  have hH₀_close : HasCloseCycles H₀ :=
    hasCloseCycles_of_injective_hom (SimpleGraph.Embedding.induce (S : Set W₀)).toHom
      Subtype.val_injective hB_close
  exact hasCloseCycles_of_injective_hom (SimpleGraph.Embedding.induce (C₀ : Set V)).toHom
    Subtype.val_injective hH₀_close

/-! ### Section 4: De Bruijn–Erdős compactness and Erdős Problem 751 parts (i) and (ii) -/

/-- De Bruijn–Erdős compactness for 3-colorability: if every finite induced subgraph of `G` is
3-colorable, then `G` is 3-colorable. -/
private lemma de_bruijn_erdos_colorable_three {V : Type*} (G : SimpleGraph V)
    (hfin : ∀ S : Finset V, (G.induce (S : Set V)).Colorable 3) :
    G.Colorable 3 := by
  classical
  let ι := {p : V × V // G.Adj p.1 p.2}
  let F : ι → Set (V → Fin 3) := fun e => {f | f e.1.1 ≠ f e.1.2}
  have hclosed : ∀ e : ι, IsClosed (F e) := by
    intro e
    have hcont : Continuous (fun f : V → Fin 3 => (f e.1.1, f e.1.2)) :=
      (continuous_apply e.1.1).prodMk (continuous_apply e.1.2)
    exact (isClosed_discrete {p : Fin 3 × Fin 3 | p.1 ≠ p.2}).preimage hcont
  have hne_inter : (⋂ e : ι, F e).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hdisj : Disjoint (Set.univ : Set (V → Fin 3)) (⋂ e : ι, F e) := by
      rw [hempty]; exact Set.disjoint_empty _
    obtain ⟨u, hu_disj⟩ := isCompact_univ.elim_finite_subfamily_closed F hclosed hdisj
    let S : Finset V := u.biUnion (fun e => {e.1.1, e.1.2})
    obtain ⟨col⟩ := hfin S
    let f : V → Fin 3 := fun v => if hv : v ∈ S then col ⟨v, hv⟩ else 0
    have hf_mem : f ∈ ⋂ e ∈ u, F e := by
      simp only [Set.mem_iInter, F, Set.mem_ofPred_eq]
      intro e he
      have h1 : e.1.1 ∈ S := Finset.mem_biUnion.mpr ⟨e, he, by simp⟩
      have h2 : e.1.2 ∈ S := Finset.mem_biUnion.mpr ⟨e, he, by simp⟩
      simp only [f, dite_eq_left, h1, h2]
      exact col.valid e.2
    exact Set.disjoint_left.mp hu_disj (Set.mem_univ f) hf_mem
  obtain ⟨f, hf⟩ := hne_inter
  refine ⟨SimpleGraph.Coloring.mk f ?_⟩
  intro u v huv
  have hmem := Set.mem_iInter.mp hf ⟨(u, v), huv⟩
  exact hmem

/-- Every graph that is not 3-colorable has a finite induced subgraph with minimum degree
at least `3`. -/
private lemma exists_minDegree_three_subgraph_of_not_colorable_three {V : Type*}
    (G : SimpleGraph V) (hnc : ¬ G.Colorable 3) :
    ∃ (S : Finset V),
      letI : DecidableRel (G.induce (S : Set V)).Adj := Classical.decRel _
      3 ≤ (G.induce (S : Set V)).minDegree := by
  classical
  have hex_fin : ∃ n : ℕ, ∃ S : Finset V, S.card = n ∧ ¬ (G.induce (S : Set V)).Colorable 3 := by
    by_contra hall
    push Not at hall
    exact hnc (de_bruijn_erdos_colorable_three G (fun S => hall S.card S rfl))
  let n₀ := Nat.find hex_fin
  obtain ⟨S, hScard, hS_nc⟩ := Nat.find_spec hex_fin
  have hmin : ∀ T : Finset V, T.card < S.card → (G.induce (T : Set V)).Colorable 3 := by
    intro T hT
    by_contra hTnc
    exact Nat.find_min hex_fin (hScard ▸ hT) ⟨T, rfl, hTnc⟩
  have hSne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    subst h
    apply hS_nc
    exact ⟨SimpleGraph.Coloring.mk (fun v => absurd v.2 (Finset.notMem_empty v.1))
      (fun {v _} _ => absurd v.2 (Finset.notMem_empty v.1))⟩
  let H := G.induce (S : Set V)
  have hdeg3 : ∀ v : {w : V // w ∈ S}, 3 ≤ H.degree v := by
    intro v
    by_contra hlt
    push Not at hlt
    let T := S.erase v.1
    have hTlt : T.card < S.card := Finset.card_erase_lt_of_mem v.2
    obtain ⟨col⟩ := hmin T hTlt
    let used : Finset (Fin 3) :=
      (H.neighborFinset v).image (fun w =>
        if hw : w.1 ∈ T then col ⟨w.1, hw⟩ else 0)
    have hused_lt : used.card < (Finset.univ : Finset (Fin 3)).card := by
      have h1 : used.card ≤ (H.neighborFinset v).card := Finset.card_image_le
      rw [SimpleGraph.card_neighborFinset_eq_degree] at h1
      simp only [Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨c_free, _, hc_free⟩ := Finset.exists_mem_notMem_of_card_lt_card hused_lt
    let f : {w : V // w ∈ S} → Fin 3 := fun w =>
      if hw : w.1 = v.1 then c_free else col ⟨w.1, Finset.mem_erase.mpr ⟨hw, w.2⟩⟩
    apply hS_nc
    refine ⟨SimpleGraph.Coloring.mk f ?_⟩
    intro a b hab
    have hab_ne : a.1 ≠ b.1 := fun h => hab.ne (Subtype.ext h)
    by_cases ha : a.1 = v.1
    · have hb : b.1 ≠ v.1 := fun h => hab_ne (ha.trans h.symm)
      simp only [f, ha, hb, ↓reduceDIte]
      intro heq
      apply hc_free
      rw [Finset.mem_image]
      have ha_eq : a = v := Subtype.ext ha
      have hb_nbr : b ∈ H.neighborFinset v :=
        (SimpleGraph.mem_neighborFinset H v b).mpr (ha_eq ▸ hab)
      have hb_T : b.1 ∈ T := Finset.mem_erase.mpr ⟨hb, b.2⟩
      exact ⟨b, hb_nbr, by simp [hb_T, heq]⟩
    · by_cases hb : b.1 = v.1
      · simp only [f, ha, hb, ↓reduceDIte]
        intro heq
        apply hc_free
        rw [Finset.mem_image]
        have hb_eq : b = v := Subtype.ext hb
        have ha_nbr : a ∈ H.neighborFinset v :=
          (SimpleGraph.mem_neighborFinset H v a).mpr (hb_eq ▸ hab.symm)
        have ha_T : a.1 ∈ T := Finset.mem_erase.mpr ⟨ha, a.2⟩
        exact ⟨a, ha_nbr, by simp [ha_T, heq]⟩
      · simp only [f, ha, hb, ↓reduceDIte]
        exact col.valid hab
  refine ⟨S, ?_⟩
  obtain ⟨v_init, hv_init⟩ := hSne
  have : Nonempty {w : V // w ∈ S} := ⟨⟨v_init, hv_init⟩⟩
  obtain ⟨v, hv⟩ := H.exists_minimal_degree_vertex
  change 3 ≤ H.minDegree
  rw [hv]
  exact hdeg3 v

/--
Let $G$ be a graph with chromatic number $\chi(G)=4$. If $m_1<m_2<\cdots$ are the lengths of the
cycles in $G$ then can $\min(m_{i+1}-m_i)$ be arbitrarily large?

The answer is no: by de Bruijn–Erdős compactness, every graph with $\chi(G) = 4$ contains a finite
subgraph of minimum degree at least $3$, which by Bondy–Vince (1998) contains two cycles whose
lengths differ by $1$ or $2$.
-/
theorem erdos_751.parts.i :
    ¬ ∀ k : ℕ, ∃ (V : Type) (G : SimpleGraph V), G.chromaticNumber = 4 ∧
      ∀ m ∈ G.cycleLengths, ∀ m' ∈ G.cycleLengths, m < m' → m + k ≤ m' := by
  intro h
  obtain ⟨V, G, hchi, hgap⟩ := h 3
  have hnc : ¬ G.Colorable 3 := by
    intro hcol
    have hle : G.chromaticNumber ≤ (3 : ℕ∞) := hcol.chromaticNumber_le
    rw [hchi] at hle
    norm_num at hle
  obtain ⟨S, hmin3⟩ := exists_minDegree_three_subgraph_of_not_colorable_three G hnc
  let _ : DecidableRel (G.induce (S : Set V)).Adj := Classical.decRel _
  have hclose_S : HasCloseCycles (G.induce (S : Set V)) :=
    erdos_751.variants.bondy_vince (G.induce (S : Set V)) hmin3
  have hclose_G : HasCloseCycles G :=
    hasCloseCycles_of_injective_hom (SimpleGraph.Embedding.induce (S : Set V)).toHom
      Subtype.val_injective hclose_S
  obtain ⟨m, hm, m', hm', hlt, hle⟩ := hclose_G
  have := hgap m hm m' hm' hlt
  omega

/--
Let $G$ be a graph with chromatic number $\chi(G)=4$. If $m_1<m_2<\cdots$ are the lengths of the
cycles in $G$ then can $\min(m_{i+1}-m_i)$ be arbitrarily large? Can this happen if the girth of
$G$ is large?

The answer is no (immediate corollary of `erdos_751.parts.i` at `g = 0`).
-/
theorem erdos_751.parts.ii :
    ¬ ∀ k g : ℕ, ∃ (V : Type) (G : SimpleGraph V), G.chromaticNumber = 4 ∧ g ≤ G.girth ∧
      ∀ m ∈ G.cycleLengths, ∀ m' ∈ G.cycleLengths, m < m' → m + k ≤ m' := by
  intro h
  apply erdos_751.parts.i
  intro k
  obtain ⟨V, G, hchi, _, hgap⟩ := h k 0
  exact ⟨V, G, hchi, hgap⟩

end Erdos751
