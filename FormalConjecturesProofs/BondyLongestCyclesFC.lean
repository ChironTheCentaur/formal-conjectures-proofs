module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

/-!
# Bondy's Conjecture on Longest Cycles (Cases `k = 1` and `k = 2`)

Proofs of:
- `Arxiv.«2606.03696».bondy_conjecture.variants.one` (Dirac's theorem, `k = 1`)
- `Arxiv.«2606.03696».bondy_conjecture.variants.two` (Nash-Williams's theorem, `k = 2`)
-/

namespace SimpleGraph

/-- `G` is `k`-connected: it has more than `k` vertices, and it stays connected after the
removal of any set of fewer than `k` vertices. -/
def IsKConnected {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  k < Fintype.card V ∧ ∀ S : Finset V, S.card < k → (G.induce ((S : Set V)ᶜ)).Connected

/-- `G.cycleLengths` is the set of lengths of the cycles in `G`. -/
def cycleLengths {α : Type*} (G : SimpleGraph α) : Set ℕ :=
  {m | ∃ (a : α) (w : G.Walk a a), w.IsCycle ∧ w.length = m}

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `circumference G` is the length of the longest cycle in `G`.
    It is `0` when `G` is acyclic. -/
noncomputable def circumference (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ :=
  sSup G.cycleLengths

end SimpleGraph

namespace Arxiv.«2606.03696»

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The set of vertices that a walk does not touch. For a longest cycle `C` this set carries
the graph `G - V(C)` of the conjecture. -/
def offWalk {a b : V} {G : SimpleGraph V} (w : G.Walk a b) : Set V :=
  {v | v ∉ w.support}

/-! ### Section 1: List-based simple paths and cycles -/

private structure IsSimplePath {W : Type*} (G : SimpleGraph W) (l : List W) : Prop where
  nodup : l.Nodup
  chain : l.IsChain G.Adj
  nonempty : l ≠ []

private lemma IsSimplePath.length_pos {W : Type*} {G : SimpleGraph W} {l : List W}
    (hl : IsSimplePath G l) : 0 < l.length :=
  List.length_pos_iff.mpr hl.nonempty

private lemma IsSimplePath.length_le_card {G : SimpleGraph V} {l : List V}
    (hl : IsSimplePath G l) : l.length ≤ Fintype.card V := by
  have h1 := List.toFinset_card_of_nodup hl.nodup
  have h2 := Finset.card_le_univ l.toFinset
  omega

private lemma IsSimplePath.adj_getElem {W : Type*} {G : SimpleGraph W} {l : List W}
    (hl : IsSimplePath G l) {i : ℕ} (hi : i + 1 < l.length) :
    G.Adj l[i] l[i + 1] :=
  (List.isChain_iff_getElem.mp hl.chain) i hi

private lemma IsSimplePath.inj_getElem {W : Type*} {G : SimpleGraph W} {l : List W}
    (hl : IsSimplePath G l) {i j : ℕ} (hi : i < l.length) (hj : j < l.length)
    (heq : l[i] = l[j]) : i = j := by
  have h : (⟨i, hi⟩ : Fin l.length) = ⟨j, hj⟩ := (List.nodup_iff_injective_getElem.mp hl.nodup) heq
  exact congrArg Fin.val h

private lemma IsSimplePath.reverse {W : Type*} {G : SimpleGraph W} {l : List W}
    (hl : IsSimplePath G l) : IsSimplePath G l.reverse where
  nodup := List.nodup_reverse.mpr hl.nodup
  chain := by
    rw [List.isChain_iff_getElem]
    intro i hi
    rw [List.length_reverse] at hi
    rw [List.getElem_reverse, List.getElem_reverse]
    have hidx : l.length - 1 - (i + 1) + 1 = l.length - 1 - i := by omega
    have hlt : l.length - 1 - (i + 1) + 1 < l.length := by omega
    have hadj := hl.adj_getElem hlt
    simpa [hidx] using hadj.symm
  nonempty := by simp [hl.nonempty]

private lemma IsSimplePath.cons {W : Type*} {G : SimpleGraph W} {l : List W} {x : W}
    (hl : IsSimplePath G l) (hx : x ∉ l) (hadj : G.Adj x (l.head hl.nonempty)) :
    IsSimplePath G (x :: l) where
  nodup := List.nodup_cons.mpr ⟨hx, hl.nodup⟩
  chain := by
    cases l with
    | nil => exact (hl.nonempty rfl).elim
    | cons y ys =>
      simp only [List.head_cons] at hadj
      exact List.IsChain.cons_cons hadj hl.chain
  nonempty := List.cons_ne_nil x l

private lemma IsSimplePath.concat {W : Type*} {G : SimpleGraph W} {l : List W} {x : W}
    (hl : IsSimplePath G l) (hx : x ∉ l) (hadj : G.Adj (l.getLast hl.nonempty) x) :
    IsSimplePath G (l ++ [x]) := by
  have hrev := hl.reverse
  have hne : l.reverse ≠ [] := hrev.nonempty
  have hhead : l.reverse.head hne = l.getLast hl.nonempty := List.head_reverse hne
  have hcons := hrev.cons (by simpa using hx) (by rw [hhead]; exact hadj.symm)
  have h := hcons.reverse
  simpa using h

private lemma IsSimplePath.take {W : Type*} {G : SimpleGraph W} {l : List W}
    (hl : IsSimplePath G l) {k : ℕ} (hk : 0 < k) :
    IsSimplePath G (l.take k) where
  nodup := hl.nodup.take
  chain := hl.chain.take k
  nonempty := by
    intro h
    have := congrArg List.length h
    simp only [List.length_take, List.length_nil] at this
    have := hl.length_pos
    omega

private lemma IsSimplePath.drop {W : Type*} {G : SimpleGraph W} {l : List W}
    (hl : IsSimplePath G l) {k : ℕ} (hk : k < l.length) :
    IsSimplePath G (l.drop k) where
  nodup := hl.nodup.drop
  chain := hl.chain.drop k
  nonempty := by
    intro h
    have := congrArg List.length h
    simp only [List.length_drop, List.length_nil] at this
    omega

private lemma IsSimplePath.tail {W : Type*} {G : SimpleGraph W} {l : List W}
    (hl : IsSimplePath G l) (h2 : 2 ≤ l.length) :
    IsSimplePath G l.tail := by
  simpa [List.drop_one] using hl.drop (k := 1) (by omega)

private lemma IsSimplePath.dropLast {W : Type*} {G : SimpleGraph W} {l : List W}
    (hl : IsSimplePath G l) (h2 : 2 ≤ l.length) :
    IsSimplePath G l.dropLast := by
  rw [List.dropLast_eq_take]
  exact hl.take (by omega)

private lemma IsSimplePath.append_disjoint {W : Type*} {G : SimpleGraph W} {l₁ l₂ : List W}
    (h₁ : IsSimplePath G l₁) (h₂ : IsSimplePath G l₂) (hdisj : l₁.Disjoint l₂)
    (hadj : G.Adj (l₁.getLast h₁.nonempty) (l₂.head h₂.nonempty)) :
    IsSimplePath G (l₁ ++ l₂) where
  nodup := List.nodup_append.mpr ⟨h₁.nodup, h₂.nodup, List.disjoint_iff_ne.mp hdisj⟩
  chain := by
    rw [List.isChain_iff_getElem]
    intro i hi
    rw [List.length_append] at hi
    by_cases hlt : i + 1 < l₁.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
      exact h₁.adj_getElem hlt
    · by_cases heq : i + 1 = l₁.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
        have hi1 : l₁[i] = l₁.getLast h₁.nonempty := by
          rw [List.getLast_eq_getElem]
          congr 1; omega
        have hi2 : l₂[i + 1 - l₁.length] = l₂.head h₂.nonempty := by
          rw [List.head_eq_getElem]
          congr 1; omega
        rw [hi1, hi2]
        exact hadj
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        have hidx : i - l₁.length + 1 = i + 1 - l₁.length := by omega
        have hlt2 : i - l₁.length + 1 < l₂.length := by omega
        have h := h₂.adj_getElem hlt2
        simpa [hidx] using h
  nonempty := List.append_ne_nil_of_left_ne_nil h₁.nonempty l₂

private lemma IsSimplePath.append_at_shared {W : Type*} {G : SimpleGraph W} {l₁ l₂ : List W}
    (h₁ : IsSimplePath G l₁) (h₂ : IsSimplePath G l₂)
    (hjoin : l₁.getLast h₁.nonempty = l₂.head h₂.nonempty)
    (hdisj : ∀ z ∈ l₁, z ∈ l₂ → z = l₂.head h₂.nonempty) :
    IsSimplePath G (l₁ ++ l₂.tail) := by
  cases l₂ with
  | nil => exact (h₂.nonempty rfl).elim
  | cons y ys =>
    cases ys with
    | nil => simpa using h₁
    | cons z zs =>
      simp only [List.tail_cons]
      have h₂' : IsSimplePath G (z :: zs) := h₂.tail (by simp)
      have hdisj' : l₁.Disjoint (z :: zs) := by
        intro w hw₁ hw₂
        have hw_mem : w ∈ y :: z :: zs := List.mem_cons_of_mem y hw₂
        have hwy : w = y := hdisj w hw₁ hw_mem
        subst hwy
        exact (List.nodup_cons.mp h₂.nodup).1 hw₂
      have hadj : G.Adj (l₁.getLast h₁.nonempty) ((z :: zs).head h₂'.nonempty) := by
        simp only [List.head_cons] at hjoin ⊢
        rw [hjoin]
        exact (List.isChain_cons_cons.mp h₂.chain).1
      exact h₁.append_disjoint h₂' hdisj' hadj

private lemma append_tail_head {W : Type*} {l₁ l₂ : List W} (h₁ : l₁ ≠ []) :
    (l₁ ++ l₂.tail).head (List.append_ne_nil_of_left_ne_nil h₁ _) = l₁.head h₁ :=
  List.head_append_of_ne_nil h₁

private lemma append_tail_getLast {W : Type*} {l₁ l₂ : List W} (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ [])
    (hjoin : l₁.getLast h₁ = l₂.head h₂) :
    (l₁ ++ l₂.tail).getLast (List.append_ne_nil_of_left_ne_nil h₁ _) = l₂.getLast h₂ := by
  cases l₂ with
  | nil => exact (h₂ rfl).elim
  | cons y ys =>
    cases ys with
    | nil =>
      simp only [List.tail_cons, List.append_nil, List.getLast_singleton]
      simpa using hjoin
    | cons z zs =>
      simp only [List.tail_cons, List.getLast_append_of_ne_nil _ (List.cons_ne_nil z zs),
        List.getLast_cons (List.cons_ne_nil z zs)]

private lemma mem_append_tail_iff {W : Type*} {l₁ l₂ : List W} (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ [])
    (hjoin : l₁.getLast h₁ = l₂.head h₂) {w : W} :
    w ∈ l₁ ++ l₂.tail ↔ w ∈ l₁ ∨ w ∈ l₂ := by
  cases l₂ with
  | nil => exact (h₂ rfl).elim
  | cons y ys =>
    simp only [List.tail_cons, List.mem_append, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    · rintro (h | hwy | h)
      · exact Or.inl h
      · left
        rw [hwy, ← (by simpa using hjoin : l₁.getLast h₁ = y)]
        exact List.getLast_mem h₁
      · exact Or.inr h

private lemma slice_isSimplePath {W : Type*} {G : SimpleGraph W} {p : List W}
    (hp : IsSimplePath G p) {i j : ℕ} (hij : i ≤ j) (hj : j < p.length) :
    IsSimplePath G ((p.drop i).take (j - i + 1)) :=
  (hp.drop (by omega)).take (by omega)

private lemma slice_head {W : Type*} {p : List W} {i j : ℕ} (hij : i ≤ j) (hj : j < p.length)
    (hne : ((p.drop i).take (j - i + 1)) ≠ []) :
    ((p.drop i).take (j - i + 1)).head hne = p[i]'(by omega) := by
  rw [List.head_eq_getElem]
  simp

private lemma slice_getLast {W : Type*} {p : List W} {i j : ℕ} (hij : i ≤ j) (hj : j < p.length)
    (hne : ((p.drop i).take (j - i + 1)) ≠ []) :
    ((p.drop i).take (j - i + 1)).getLast hne = p[j] := by
  rw [List.getLast_eq_getElem]
  have hlen : ((p.drop i).take (j - i + 1)).length = j - i + 1 := by simp; omega
  simp only [hlen, List.getElem_take, List.getElem_drop]
  congr 1; omega

private lemma mem_slice_iff {W : Type*} {p : List W} {i j : ℕ} (hij : i ≤ j) (hj : j < p.length)
    {w : W} :
    w ∈ (p.drop i).take (j - i + 1) ↔ ∃ t : ℕ, i ≤ t ∧ t ≤ j ∧ ∃ ht : t < p.length, p[t] = w := by
  have hlen : ((p.drop i).take (j - i + 1)).length = j - i + 1 := by simp; omega
  constructor
  · intro hw
    obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hw
    rw [List.getElem_take, List.getElem_drop] at hget
    exact ⟨i + k, by omega, by omega, by omega, hget⟩
  · rintro ⟨t, hti, htj, ht, rfl⟩
    have hk : t - i < ((p.drop i).take (j - i + 1)).length := by omega
    have hget : ((p.drop i).take (j - i + 1))[t - i] = p[t] := by
      rw [List.getElem_take, List.getElem_drop]
      congr 1; omega
    rw [← hget]
    exact List.getElem_mem hk

private lemma isCycle_length_le_card {G : SimpleGraph V} {a : V} {w : G.Walk a a}
    (hw : w.IsCycle) : w.length ≤ Fintype.card V := by
  have hnd : w.support.tail.Nodup := by
    rw [← Walk.support_tail_of_not_nil w hw.not_nil]
    exact hw.isPath_tail.support_nodup
  have hlen : w.support.tail.length = w.length := by
    rw [List.length_tail, Walk.length_support]
    omega
  have hcard : w.support.tail.toFinset.card ≤ Fintype.card V := Finset.card_le_univ _
  rw [List.toFinset_card_of_nodup hnd, hlen] at hcard
  exact hcard

private lemma bddAbove_cycleLengths (G : SimpleGraph V) :
    BddAbove G.cycleLengths := by
  refine ⟨Fintype.card V, ?_⟩
  rintro m ⟨a, w, hw, rfl⟩
  exact isCycle_length_le_card hw

omit [Fintype V] [DecidableEq V] in
private lemma cycleLengths_of_list {G : SimpleGraph V} {l : List V}
    (hl : IsSimplePath G l) (h3 : 3 ≤ l.length)
    (hclose : G.Adj (l.getLast hl.nonempty) (l.head hl.nonempty)) :
    l.length ∈ G.cycleLengths := by
  have h2 : 2 < l.length := by omega
  have hcont : cycleGraph l.length ⊑ G := by
    refine ⟨⟨fun i : Fin l.length => l[i.val], ?_⟩, ?_⟩
    · intro i j hij
      rw [cycleGraph_adj'] at hij
      rcases hij with h | h
      · by_cases hji : j ≤ i
        · have hsub : i.val - j.val = 1 := by
            rwa [Fin.coe_sub_iff_le.mpr hji] at h
          have hi : i.val = j.val + 1 := by omega
          have hj : j.val + 1 < l.length := by omega
          simpa [hi] using (hl.adj_getElem hj).symm
        · have hlt : i < j := lt_of_not_ge hji
          have hsub : l.length + i.val - j.val = 1 := by
            rwa [Fin.coe_sub_iff_lt.mpr hlt] at h
          have hjlast : j.val = l.length - 1 := by omega
          have hi0 : i.val = 0 := by omega
          have h1 : l[j.val] = l.getLast hl.nonempty := by
            rw [List.getLast_eq_getElem]; congr 1
          have h2 : l[i.val] = l.head hl.nonempty := by
            rw [List.head_eq_getElem]; congr 1
          rw [h1, h2]
          exact hclose.symm
      · by_cases hij' : i ≤ j
        · have hsub : j.val - i.val = 1 := by
            rwa [Fin.coe_sub_iff_le.mpr hij'] at h
          have hj : j.val = i.val + 1 := by omega
          have hi : i.val + 1 < l.length := by omega
          simpa [hj] using hl.adj_getElem hi
        · have hlt : j < i := lt_of_not_ge hij'
          have hsub : l.length + j.val - i.val = 1 := by
            rwa [Fin.coe_sub_iff_lt.mpr hlt] at h
          have hilast : i.val = l.length - 1 := by omega
          have hj0 : j.val = 0 := by omega
          have h1 : l[i.val] = l.getLast hl.nonempty := by
            rw [List.getLast_eq_getElem]; congr 1
          have h2 : l[j.val] = l.head hl.nonempty := by
            rw [List.head_eq_getElem]; congr 1
          rw [h1, h2]
          exact hclose
    · intro i j hij
      exact (List.nodup_iff_injective_getElem.mp hl.nodup) hij
  exact (cycleGraph_isContained_iff h2).mp hcont

private lemma le_circumference_of_list {G : SimpleGraph V} [DecidableRel G.Adj] {l : List V}
    (hl : IsSimplePath G l) (h3 : 3 ≤ l.length)
    (hclose : G.Adj (l.getLast hl.nonempty) (l.head hl.nonempty)) :
    l.length ≤ G.circumference :=
  le_csSup (bddAbove_cycleLengths G) (cycleLengths_of_list hl h3 hclose)

/-- Two simple paths `p₁, p₂` with the same endpoints `u ≠ v` and sharing no other vertices
form a simple cycle whose vertex set is `p₁ ∪ p₂`, provided `p₁.length + p₂.length ≥ 5`. -/
private lemma cycle_of_two_disjoint_paths {W : Type*} {G : SimpleGraph W}
    {p₁ p₂ : List W} (h₁ : IsSimplePath G p₁) (h₂ : IsSimplePath G p₂)
    {u v : W} (huv : u ≠ v)
    (hhead₁ : p₁.head h₁.nonempty = u) (hlast₁ : p₁.getLast h₁.nonempty = v)
    (hhead₂ : p₂.head h₂.nonempty = u) (hlast₂ : p₂.getLast h₂.nonempty = v)
    (hdisj : ∀ z ∈ p₁, z ∈ p₂ → z = u ∨ z = v)
    (hsum : 5 ≤ p₁.length + p₂.length) :
    ∃ (cyc : List W) (hcyc : IsSimplePath G cyc), 3 ≤ cyc.length ∧
      G.Adj (cyc.getLast hcyc.nonempty) (cyc.head hcyc.nonempty) ∧
      (∀ z, z ∈ cyc ↔ z ∈ p₁ ∨ z ∈ p₂) := by
  have h1_ge : 2 ≤ p₁.length := by
    by_contra hlt
    have hlen1 : p₁.length = 1 := by have := h₁.length_pos; omega
    have h1 : p₁.head h₁.nonempty = p₁.getLast h₁.nonempty := by
      rw [List.head_eq_getElem, List.getLast_eq_getElem]; congr 1; omega
    exact huv (hhead₁.symm.trans (h1.trans hlast₁))
  have h2_ge : 2 ≤ p₂.length := by
    by_contra hlt
    have hlen2 : p₂.length = 1 := by have := h₂.length_pos; omega
    have h1 : p₂.head h₂.nonempty = p₂.getLast h₂.nonempty := by
      rw [List.head_eq_getElem, List.getLast_eq_getElem]; congr 1; omega
    exact huv (hhead₂.symm.trans (h1.trans hlast₂))
  let a₁ := p₁.dropLast
  let a₂ := p₂.reverse.dropLast
  have ha₁ : IsSimplePath G a₁ := h₁.dropLast h1_ge
  have ha₂ : IsSimplePath G a₂ := h₂.reverse.dropLast (by simpa using h2_ge)
  have hmem_a₁ : ∀ z, z ∈ a₁ ↔ z ∈ p₁ ∧ z ≠ v := by
    intro z
    have heq : p₁ = a₁ ++ [v] := by
      rw [← hlast₁]
      exact (List.dropLast_append_getLast h₁.nonempty).symm
    have hnd := h₁.nodup
    rw [heq, List.nodup_append] at hnd
    constructor
    · intro hz
      refine ⟨by rw [heq]; exact List.mem_append_left _ hz, ?_⟩
      intro rfl
      exact hnd.2.2 z hz z (List.mem_singleton_self _) rfl
    · rintro ⟨hz, hzv⟩
      rw [heq, List.mem_append, List.mem_singleton] at hz
      exact hz.resolve_right hzv
  have hmem_a₂ : ∀ z, z ∈ a₂ ↔ z ∈ p₂ ∧ z ≠ u := by
    intro z
    have hrev_last : p₂.reverse.getLast h₂.reverse.nonempty = u := by
      rw [List.getLast_reverse]; exact hhead₂
    have heq : p₂.reverse = a₂ ++ [u] := by
      rw [← hrev_last]
      exact (List.dropLast_append_getLast h₂.reverse.nonempty).symm
    have hnd := h₂.reverse.nodup
    rw [heq, List.nodup_append] at hnd
    constructor
    · intro hz
      refine ⟨by rw [← List.mem_reverse, heq]; exact List.mem_append_left _ hz, ?_⟩
      intro rfl
      exact hnd.2.2 z hz z (List.mem_singleton_self _) rfl
    · rintro ⟨hz, hzu⟩
      rw [← List.mem_reverse, heq, List.mem_append, List.mem_singleton] at hz
      exact hz.resolve_right hzu
  have ha_disj : a₁.Disjoint a₂ := by
    intro z hz₁ hz₂
    rw [hmem_a₁] at hz₁
    rw [hmem_a₂] at hz₂
    rcases hdisj z hz₁.1 hz₂.1 with rfl | rfl
    · exact hz₂.2 rfl
    · exact hz₁.2 rfl
  have hjoin_adj : G.Adj (a₁.getLast ha₁.nonempty) (a₂.head ha₂.nonempty) := by
    have h1 : a₁.getLast ha₁.nonempty = p₁[p₁.length - 2]'(by omega) := by
      rw [List.getLast_eq_getElem]
      simp only [a₁, List.dropLast_eq_take, List.getElem_take, List.length_take]
      congr 1; omega
    have h2 : a₂.head ha₂.nonempty = v := by
      rw [List.head_eq_getElem]
      simp [a₂, List.dropLast_eq_take]
      rw [← List.getLast_eq_getElem h₂.nonempty]
      exact hlast₂
    rw [h1, h2, ← hlast₁, List.getLast_eq_getElem]
    have hadj := h₁.adj_getElem (i := p₁.length - 2) (by omega)
    simpa [show p₁.length - 2 + 1 = p₁.length - 1 by omega] using hadj
  have hcyc : IsSimplePath G (a₁ ++ a₂) := ha₁.append_disjoint ha₂ ha_disj hjoin_adj
  have hclose_adj : G.Adj ((a₁ ++ a₂).getLast hcyc.nonempty) ((a₁ ++ a₂).head hcyc.nonempty) := by
    rw [List.getLast_append_of_ne_nil _ ha₂.nonempty, List.head_append_of_ne_nil ha₁.nonempty]
    have h1 : a₁.head ha₁.nonempty = u := by
      rw [List.head_eq_getElem]
      simp [a₁, List.dropLast_eq_take]
      rw [← List.head_eq_getElem h₁.nonempty]
      exact hhead₁
    have h2 : a₂.getLast ha₂.nonempty = p₂[1]'(by omega) := by
      rw [List.getLast_eq_getElem]
      simp only [a₂, List.dropLast_eq_take, List.getElem_take, List.getElem_reverse, List.length_take,
        List.length_reverse]
      congr 1; omega
    rw [h1, h2, ← hhead₂, List.head_eq_getElem]
    exact (h₂.adj_getElem (i := 0) (by omega)).symm
  have hlen_cyc : 3 ≤ (a₁ ++ a₂).length := by
    simp only [List.length_append, a₁, a₂, List.length_dropLast, List.length_reverse]
    omega
  refine ⟨a₁ ++ a₂, hcyc, hlen_cyc, hclose_adj, fun z => ?_⟩
  rw [List.mem_append, hmem_a₁, hmem_a₂]
  constructor
  · rintro (⟨hz, _⟩ | ⟨hz, _⟩)
    · exact Or.inl hz
    · exact Or.inr hz
  · rintro (hz | hz)
    · by_cases hzv : z = v
      · right
        exact ⟨hzv ▸ (hlast₂ ▸ List.getLast_mem h₂.nonempty), hzv ▸ huv.symm⟩
      · exact Or.inl ⟨hz, hzv⟩
    · by_cases hzu : z = u
      · left
        exact ⟨hzu ▸ (hhead₁ ▸ List.head_mem h₁.nonempty), hzu ▸ huv⟩
      · exact Or.inr ⟨hz, hzu⟩

private lemma exists_longest_simplePath_in {G : SimpleGraph V} (S : Set V)
    (hne : ∃ l : List V, IsSimplePath G l ∧ ∀ x ∈ l, x ∈ S) :
    ∃ l : List V, IsSimplePath G l ∧ (∀ x ∈ l, x ∈ S) ∧
      ∀ l' : List V, IsSimplePath G l' → (∀ x ∈ l', x ∈ S) → l'.length ≤ l.length := by
  classical
  let T : Set ℕ := {k | ∃ l : List V, IsSimplePath G l ∧ (∀ x ∈ l, x ∈ S) ∧ l.length = k}
  have hTne : T.Nonempty := by
    rcases hne with ⟨l, hl, hS⟩
    exact ⟨l.length, l, hl, hS, rfl⟩
  have hTbdd : BddAbove T := by
    refine ⟨Fintype.card V, ?_⟩
    rintro k ⟨l, hl, _, rfl⟩
    exact hl.length_le_card
  have hmem : sSup T ∈ T := Nat.sSup_mem hTne hTbdd
  rcases hmem with ⟨l, hl, hS, hlen⟩
  refine ⟨l, hl, hS, fun l' hl' hS' => ?_⟩
  rw [hlen]
  exact le_csSup hTbdd ⟨l', hl', hS', rfl⟩

omit [DecidableEq V] in
private lemma isKConnected_one_connected {G : SimpleGraph V} (hG : IsKConnected G 1) :
    G.Connected := by
  have h0 := hG.2 ∅ (by simp)
  have heq : ((∅ : Finset V) : Set V)ᶜ = Set.univ := by simp
  rw [heq] at h0
  exact {
    preconnected := fun u v => by
      obtain ⟨w⟩ := h0.preconnected ⟨u, trivial⟩ ⟨v, trivial⟩
      exact ⟨w.map (Embedding.induce Set.univ).toHom⟩
    nonempty := by
      obtain ⟨⟨u, _⟩⟩ := h0.nonempty
      exact ⟨u⟩
  }

omit [DecidableEq V] in
private lemma isKConnected_mono {G : SimpleGraph V} {j k : ℕ} (hjk : j ≤ k)
    (hG : IsKConnected G k) : IsKConnected G j :=
  ⟨lt_of_le_of_lt hjk hG.1, fun S hS => hG.2 S (lt_of_lt_of_le hS hjk)⟩

omit [DecidableEq V] in
private lemma isKConnected_two_connected_erase {G : SimpleGraph V} (hG : IsKConnected G 2) (s : V) :
    (G.induce ({s}ᶜ : Set V)).Connected := by
  have h := hG.2 {s} (by simp)
  have heq : (({s} : Finset V) : Set V) = {s} := Finset.coe_singleton s
  rwa [heq] at h

private lemma isKConnected_two_minDegree {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsKConnected G 2) : 2 ≤ G.minDegree := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by have := hG.1; omega)
  apply G.le_minDegree_of_forall_le_degree
  intro v
  by_contra hlt
  have hconn := isKConnected_one_connected (isKConnected_mono (by omega) hG)
  have hdeg_pos : 0 < G.degree v := by
    have hcard : 1 < Fintype.card V := by have := hG.1; omega
    obtain ⟨w, hw⟩ : ∃ w : V, w ≠ v := by
      by_contra h; push Not at h
      have hsub : Subsingleton V := ⟨fun x y => (h x).trans (h y).symm⟩
      have := Fintype.card_le_one_iff_subsingleton.mpr hsub
      omega
    obtain ⟨p⟩ := hconn.preconnected v w
    cases p with
    | nil => exact (hw rfl).elim
    | cons hadj _ => exact hadj.degree_pos_left
  have hdeg1 : G.degree v = 1 := by omega
  rw [← card_neighborFinset_eq_degree, Finset.card_eq_one] at hdeg1
  obtain ⟨u, hu⟩ := hdeg1
  have huv : v ≠ u := by
    have : u ∈ G.neighborFinset v := by rw [hu]; exact Finset.mem_singleton_self u
    exact ((mem_neighborFinset G v u).mp this).ne
  have hex_w : ∃ w : V, w ≠ v ∧ w ≠ u := by
    have hcard : ({v, u} : Finset V).card < Fintype.card V := by
      have h1 : ({v, u} : Finset V).card ≤ 2 := Finset.card_le_two
      have := hG.1; omega
    have hne_univ : ({v, u} : Finset V) ≠ Finset.univ := by
      intro h; rw [h, Finset.card_univ] at hcard; omega
    have : ∃ w, w ∉ ({v, u} : Finset V) := by
      by_contra h; push Not at h; exact hne_univ (Finset.eq_univ_iff_forall.mpr h)
    obtain ⟨w, hw⟩ := this
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
    exact ⟨w, hw.1, hw.2⟩
  obtain ⟨w, hwv, hwu⟩ := hex_w
  have hcu := isKConnected_two_connected_erase hG u
  obtain ⟨q⟩ := hcu.preconnected ⟨v, huv⟩ ⟨w, hwu⟩
  cases q with
  | nil => exact hwv rfl
  | @cons _ z _ hadj _ =>
    have hz_mem : z.val ∈ G.neighborFinset v := (mem_neighborFinset G v z.val).mpr hadj
    rw [hu, Finset.mem_singleton] at hz_mem
    exact z.property hz_mem

private lemma exists_edge_leaving {G : SimpleGraph V} (hconn : G.Connected)
    (S : Finset V) (hS : S.Nonempty) (hSc : S ≠ Finset.univ) :
    ∃ x ∈ S, ∃ y ∉ S, G.Adj x y := by
  have hnotall : ∃ z, z ∉ S := by
    by_contra h
    push Not at h
    exact hSc (Finset.eq_univ_iff_forall.mpr h)
  rcases hS with ⟨u, hu⟩
  rcases hnotall with ⟨z, hz⟩
  obtain ⟨w⟩ := hconn.preconnected u z
  induction w with
  | nil => exact (hz hu).elim
  | @cons a b c hab w ih =>
    by_cases hb : b ∈ S
    · exact ih hb hz
    · exact ⟨a, hu, b, hb, hab⟩

/-! ### Section 2: Longest path properties & Dirac's theorem (`variants.one`) -/

private lemma longest_path_neighbors_head {W : Type*} {G : SimpleGraph W} {p : List W}
    (hp : IsSimplePath G p)
    (hmax : ∀ q : List W, IsSimplePath G q → q.length ≤ p.length)
    {w : W} (hadj : G.Adj (p.head hp.nonempty) w) : w ∈ p := by
  by_contra hw
  have hcons := hp.cons hw hadj.symm
  have := hmax (w :: p) hcons
  simp at this

private lemma longest_path_neighbors_last {W : Type*} {G : SimpleGraph W} {p : List W}
    (hp : IsSimplePath G p)
    (hmax : ∀ q : List W, IsSimplePath G q → q.length ≤ p.length)
    {w : W} (hadj : G.Adj (p.getLast hp.nonempty) w) : w ∈ p := by
  by_contra hw
  have hcat := hp.concat hw hadj
  have := hmax (p ++ [w]) hcat
  simp at this

/-- Pósa crossover: if `p` is a longest path of length `m + 1 ≥ 3` in a connected graph `G`,
and there is an index `i < m` with `p[0] ~ p[i+1]` and `p[m] ~ p[i]`, then `G` has a
Hamiltonian cycle (length `Fintype.card V`). -/
private lemma posa_crossover_hamiltonian {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {p : List V}
    (hp : IsSimplePath G p)
    (hmax : ∀ q : List V, IsSimplePath G q → q.length ≤ p.length)
    (h3 : 3 ≤ p.length)
    {i : ℕ} (hi : i + 1 < p.length)
    (ha : G.Adj (p[0]'(by omega)) p[i + 1])
    (hb : G.Adj (p[p.length - 1]'(by omega)) (p[i]'(by omega))) :
    G.circumference = Fintype.card V := by
  let l₁ := p.take (i + 1)
  let l₂ := (p.drop (i + 1)).reverse
  have h₁ : IsSimplePath G l₁ := hp.take (by omega)
  have h₂ : IsSimplePath G l₂ := (hp.drop hi).reverse
  have hdisj : l₁.Disjoint l₂ := by
    intro x hx₁ hx₂
    rw [List.mem_reverse] at hx₂
    have hsplit : p = p.take (i + 1) ++ p.drop (i + 1) := (List.take_append_drop (i + 1) p).symm
    have hnd := hp.nodup
    rw [hsplit, List.nodup_append] at hnd
    exact hnd.2.2 x hx₁ x hx₂ rfl
  have hlast₁ : l₁.getLast h₁.nonempty = p[i]'(by omega) := by
    rw [List.getLast_eq_getElem]
    have hlen : l₁.length = i + 1 := by simp [l₁]; omega
    simp [l₁, hlen]
  have hhead₂ : l₂.head h₂.nonempty = p[p.length - 1]'(by omega) := by
    rw [List.head_reverse]
    rw [List.getLast_eq_getElem]
    have hlen : (p.drop (i + 1)).length = p.length - (i + 1) := List.length_drop
    simp [hlen]
    congr 1; omega
  have hcyc_path : IsSimplePath G (l₁ ++ l₂) :=
    h₁.append_disjoint h₂ hdisj (by rw [hlast₁, hhead₂]; exact hb.symm)
  have hlen_cyc : (l₁ ++ l₂).length = p.length := by
    simp [l₁, l₂]; omega
  have hhead_cyc : (l₁ ++ l₂).head hcyc_path.nonempty = p[0]'(by omega) := by
    rw [List.head_append_of_ne_nil h₁.nonempty, List.head_eq_getElem]
    simp [l₁]
  have hlast_cyc : (l₁ ++ l₂).getLast hcyc_path.nonempty = p[i + 1] := by
    rw [List.getLast_append_of_ne_nil _ h₂.nonempty, List.getLast_reverse]
    rw [List.head_eq_getElem]
    simp
  have hclose : G.Adj ((l₁ ++ l₂).getLast hcyc_path.nonempty)
      ((l₁ ++ l₂).head hcyc_path.nonempty) := by
    rw [hlast_cyc, hhead_cyc]
    exact ha.symm
  have hfull : (l₁ ++ l₂).length = Fintype.card V := by
    by_contra hne
    have hlt : (l₁ ++ l₂).length < Fintype.card V := lt_of_le_of_ne hcyc_path.length_le_card hne
    have hS : (l₁ ++ l₂).toFinset.Nonempty := by
      refine ⟨(l₁ ++ l₂).head hcyc_path.nonempty, List.mem_toFinset.mpr (List.head_mem _)⟩
    have hSc : (l₁ ++ l₂).toFinset ≠ Finset.univ := by
      intro huniv
      have hcard := congrArg Finset.card huniv
      rw [List.toFinset_card_of_nodup hcyc_path.nodup, Finset.card_univ] at hcard
      omega
    obtain ⟨x, hx, y, hy, hxy⟩ := exists_edge_leaving hconn (l₁ ++ l₂).toFinset hS hSc
    rw [List.mem_toFinset] at hx hy
    set c := l₁ ++ l₂
    have hclen : c.length = p.length := hlen_cyc
    obtain ⟨k, hk, hck⟩ := List.getElem_of_mem hx
    let rot := c.drop k ++ c.take k
    have hrot_len : rot.length = c.length := by simp [rot]; omega
    have hrot_perm : rot.Perm c := List.perm_append_comm.trans (by simp [List.take_append_drop])
    have hrot_nd : rot.Nodup := hrot_perm.nodup_iff.mpr hcyc_path.nodup
    have hrot_ne : rot ≠ [] := by
      intro h; have h0 : rot.length = 0 := by simp [h]
      omega
    have hrot_chain : rot.IsChain G.Adj := by
      rw [List.isChain_iff_getElem]
      intro j hj
      have hj' : j + 1 < c.length := by omega
      have hget : ∀ (t : ℕ) (ht : t < rot.length),
          rot[t] = c[(k + t) % c.length]'(Nat.mod_lt _ (by omega)) := by
        intro t ht
        by_cases htk : t < (c.drop k).length
        · rw [List.getElem_append_left htk, List.getElem_drop]
          congr 1
          have : k + t < c.length := by simp at htk; omega
          exact (Nat.mod_eq_of_lt this).symm
        · rw [List.getElem_append_right (by omega), List.getElem_take]
          congr 1
          have hdrop : (c.drop k).length = c.length - k := List.length_drop
          have h1 : k + t = c.length + (t - (c.length - k)) := by omega
          have h2 : t - (c.length - k) < c.length := by omega
          rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt h2, hdrop]
      rw [hget j (by omega), hget (j + 1) hj]
      set a := (k + j) % c.length
      have ha_lt : a < c.length := Nat.mod_lt _ (by omega)
      have hnext : (k + (j + 1)) % c.length = (a + 1) % c.length := by
        rw [show k + (j + 1) = (k + j) + 1 by omega]
        simp [a, Nat.add_mod]
      simp only [hnext]
      by_cases ha1 : a + 1 < c.length
      · simp only [Nat.mod_eq_of_lt ha1]
        exact hcyc_path.adj_getElem ha1
      · have halast : a = c.length - 1 := by omega
        have hmod0 : (a + 1) % c.length = 0 := by
          rw [show a + 1 = c.length by omega, Nat.mod_self]
        simp only [hmod0]
        have h1 : c[a] = c.getLast hcyc_path.nonempty := by
          rw [List.getLast_eq_getElem]; congr 1
        have h2 : c[0] = c.head hcyc_path.nonempty := by
          rw [List.head_eq_getElem]
        rw [h1, h2]
        exact hclose
    have hrot_path : IsSimplePath G rot := ⟨hrot_nd, hrot_chain, hrot_ne⟩
    have hrot_head : rot.head hrot_path.nonempty = x := by
      have hd_ne : c.drop k ≠ [] := by
        intro h; have := congrArg List.length h; simp at this; omega
      rw [List.head_append_of_ne_nil hd_ne, List.head_eq_getElem, List.getElem_drop]
      simpa using hck
    have hy_rot : y ∉ rot := fun h => hy (hrot_perm.subset h)
    have hbig := hrot_path.cons hy_rot (by rw [hrot_head]; exact hxy.symm)
    have hle := hmax (y :: rot) hbig
    simp only [List.length_cons, hrot_len] at hle
    omega
  have hle_circ := le_circumference_of_list hcyc_path (by omega) hclose
  rw [hfull] at hle_circ
  have hge_circ : G.circumference ≤ Fintype.card V := by
    apply csSup_le
    · exact ⟨(l₁ ++ l₂).length, cycleLengths_of_list hcyc_path (by omega) hclose⟩
    · rintro m ⟨a, w, hw, rfl⟩
      exact isCycle_length_le_card hw
  omega

/-- Dirac's theorem: if `G` is connected on `n ≥ 3` vertices with `n ≤ 2 * δ(G)`,
then `G.circumference = n`. -/
private theorem dirac_circumference_eq_card {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hn : 3 ≤ Fintype.card V)
    (hd : Fintype.card V ≤ 2 * G.minDegree) :
    G.circumference = Fintype.card V := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v₀⟩ := hne
  obtain ⟨p, hp, _, hmax_s⟩ := exists_longest_simplePath_in (G := G) Set.univ
    ⟨[v₀], ⟨by simp, by simp, by simp⟩, by simp⟩
  have hmax : ∀ q : List V, IsSimplePath G q → q.length ≤ p.length :=
    fun q hq => hmax_s q hq (fun _ _ => trivial)
  have hd_pos : 2 ≤ G.minDegree := by omega
  have hdeg0 : G.minDegree ≤ G.degree (p.head hp.nonempty) := G.minDegree_le_degree _
  have hsub0 : G.neighborFinset (p.head hp.nonempty) ⊆ p.toFinset.erase (p.head hp.nonempty) := by
    intro w hw
    rw [mem_neighborFinset] at hw
    exact Finset.mem_erase.mpr ⟨hw.ne.symm, List.mem_toFinset.mpr (longest_path_neighbors_head hp hmax hw)⟩
  have hlen_ge : G.minDegree + 1 ≤ p.length := by
    have hcard := Finset.card_le_card hsub0
    rw [card_neighborFinset_eq_degree, Finset.card_erase_of_mem (List.mem_toFinset.mpr (List.head_mem _)),
      List.toFinset_card_of_nodup hp.nodup] at hcard
    have := hp.length_pos
    omega
  have h3 : 3 ≤ p.length := by omega
  set m := p.length - 1
  have hm_eq : m + 1 = p.length := by omega
  have hp0 : p.head hp.nonempty = p[0]'(by omega) := List.head_eq_getElem _
  have hpm : p.getLast hp.nonempty = p[m]'(by omega) := List.getLast_eq_getElem _
  let A : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => G.Adj (p[0]'(by omega)) (p[i.val + 1]'(by omega)))
  let B : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => G.Adj (p[m]'(by omega)) (p[i.val]'(by omega)))
  have hA : G.minDegree ≤ A.card := by
    have hsub : G.neighborFinset (p[0]'(by omega)) ⊆ A.image (fun i : Fin m => p[i.val + 1]'(by omega)) := by
      intro w hw
      rw [mem_neighborFinset] at hw
      have hwmem : w ∈ p := longest_path_neighbors_head hp hmax (by rw [hp0]; exact hw)
      obtain ⟨j, hj, hjp⟩ := List.getElem_of_mem hwmem
      have hj0 : j ≠ 0 := fun h0 => hw.ne (by subst h0; exact hjp)
      rw [Finset.mem_image]
      refine ⟨⟨j - 1, by omega⟩, ?_, by simpa [show j - 1 + 1 = j by omega] using hjp⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by simpa [show j - 1 + 1 = j by omega, hjp] using hw⟩
    have h1 := Finset.card_le_card hsub
    rw [card_neighborFinset_eq_degree] at h1
    exact le_trans (G.minDegree_le_degree _) (le_trans h1 Finset.card_image_le)
  have hB : G.minDegree ≤ B.card := by
    have hsub : G.neighborFinset (p[m]'(by omega)) ⊆ B.image (fun i : Fin m => p[i.val]'(by omega)) := by
      intro w hw
      rw [mem_neighborFinset] at hw
      have hwmem : w ∈ p := longest_path_neighbors_last hp hmax (by rw [hpm]; exact hw)
      obtain ⟨j, hj, hjp⟩ := List.getElem_of_mem hwmem
      have hjm : j ≠ m := fun hm' => hw.ne (by subst hm'; exact hjp)
      rw [Finset.mem_image]
      refine ⟨⟨j, by omega⟩, ?_, hjp⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by simpa [hjp] using hw⟩
    have h1 := Finset.card_le_card hsub
    rw [card_neighborFinset_eq_degree] at h1
    exact le_trans (G.minDegree_le_degree _) (le_trans h1 Finset.card_image_le)
  have hm_lt : m < Fintype.card V := by
    have := hp.length_le_card; omega
  have hinter : (A ∩ B).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    have hsum := Finset.card_union_add_card_inter A B
    rw [hempty, Finset.card_empty, add_zero] at hsum
    have hle : (A ∪ B).card ≤ m := by
      have := Finset.card_le_univ (A ∪ B)
      simpa using this
    omega
  obtain ⟨i, hi⟩ := hinter
  rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_filter] at hi
  exact posa_crossover_hamiltonian hconn hp hmax h3 (by omega) hi.1.2 hi.2.2

/--
The case $k = 1$ is Dirac's theorem. The condition reads $\delta(G) \geq n/2$, and no path in
$G - V(C)$ can hold a vertex, so a longest cycle covers every vertex.
-/
theorem bondy_conjecture.variants.one {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsKConnected G 1) (hd : ((Fintype.card V : ℝ)) / 2 ≤ G.minDegree)
    {a : V} (C : G.Walk a a) (hC : C.IsCycle) (hlong : C.length = G.circumference)
    (u v : offWalk C) (P : (G.induce (offWalk C)).Walk u v) (hP : P.IsPath) :
    P.support.length + 1 ≤ 1 := by
  let _ := hP
  exfalso
  have h3 : 3 ≤ C.length := hC.three_le_length
  have hC_le : C.length ≤ Fintype.card V := isCycle_length_le_card hC
  have hn3 : 3 ≤ Fintype.card V := by omega
  have hd_nat : Fintype.card V ≤ 2 * G.minDegree := by
    have h1 : (Fintype.card V : ℝ) ≤ 2 * (G.minDegree : ℝ) := by linarith
    exact_mod_cast h1
  have hcirc : G.circumference = Fintype.card V :=
    dirac_circumference_eq_card (isKConnected_one_connected hG) hn3 hd_nat
  have hClen : C.length = Fintype.card V := hlong.trans hcirc
  have hnd : C.support.tail.Nodup := by
    rw [← Walk.support_tail_of_not_nil C hC.not_nil]
    exact hC.isPath_tail.support_nodup
  have hlen : C.support.tail.length = Fintype.card V := by
    rw [List.length_tail, Walk.length_support]; omega
  have huniv : C.support.tail.toFinset = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [List.toFinset_card_of_nodup hnd, hlen]
  have hu_tail : u.val ∈ C.support.tail := by
    rw [← List.mem_toFinset, huniv]
    exact Finset.mem_univ u.val
  exact u.property (List.mem_of_mem_tail hu_tail)

/-! ### Section 3: Dirac's Circumference Theorem (`2 * δ ≤ circumference` for 2-connected graphs) -/

/-- A `P`-path on a simple path `p` is a simple path `q` from `p[a]` to `p[b]` (`a < b`)
whose internal vertices are disjoint from `p`. -/
private structure PPath {W : Type*} (G : SimpleGraph W) (p : List W) where
  a : ℕ
  b : ℕ
  ha : a < p.length
  hb : b < p.length
  hab : a < b
  q : List W
  hq : IsSimplePath G q
  hq_len : 2 ≤ q.length
  hq_head : q.head hq.nonempty = p[a]
  hq_last : q.getLast hq.nonempty = p[b]
  hq_intern : ∀ t : ℕ, 0 < t → (ht : t + 1 < q.length) → q[t] ∉ p

private lemma PPath.mem_p_iff {W : Type*} {G : SimpleGraph W} {p : List W}
    (R : PPath G p) {z : W} (hzq : z ∈ R.q) (hzp : z ∈ p) :
    z = p[R.a]'R.ha ∨ z = p[R.b]'R.hb := by
  obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hzq
  by_cases ht0 : t = 0
  · left
    subst ht0
    rw [← List.head_eq_getElem R.hq.nonempty]
    exact R.hq_head
  · by_cases htl : t + 1 = R.q.length
    · right
      have : t = R.q.length - 1 := by omega
      subst this
      rw [← List.getLast_eq_getElem R.hq.nonempty]
      exact R.hq_last
    · exact (R.hq_intern t (by omega) (by omega) hzp).elim

private lemma exists_pPath_crossing {G : SimpleGraph V}
    (hG : IsKConnected G 2) {p : List V} (hp : IsSimplePath G p)
    {r : ℕ} (hr0 : 0 < r) (hrm : r + 1 < p.length) :
    ∃ R : PPath G p, R.a < r ∧ r < R.b := by
  have hcr := isKConnected_two_connected_erase hG (p[r]'(by omega))
  have h0ne : p[0]'(by omega) ≠ p[r]'(by omega) := fun heq => by
    have := hp.inj_getElem (by omega) (by omega) heq; omega
  have hmne : p[p.length - 1]'(by omega) ≠ p[r]'(by omega) := fun heq => by
    have := hp.inj_getElem (by omega) (by omega) heq; omega
  obtain ⟨w0⟩ := hcr.preconnected ⟨p[0]'(by omega), h0ne⟩ ⟨p[p.length - 1]'(by omega), hmne⟩
  let wp := w0.toPath
  let u : List V := wp.1.support.map Subtype.val
  have hu_nd : u.Nodup := wp.2.support_nodup.map Subtype.val_injective
  have hu_chain : u.IsChain G.Adj := by
    rw [List.isChain_iff_getElem]
    intro i hi
    simp only [u, List.length_map] at hi
    simp only [u, List.getElem_map]
    exact (List.isChain_iff_getElem.mp wp.1.isChain_adj_support) i hi
  have hu_ne : u ≠ [] := fun h => Walk.support_ne_nil wp.1 (List.map_eq_nil_iff.mp h)
  have hu : IsSimplePath G u := ⟨hu_nd, hu_chain, hu_ne⟩
  have hu_head : u[0]'(hu.length_pos) = p[0]'(by omega) := by simp [u]
  have hu_last : u[u.length - 1]'(by have := hu.length_pos; omega) = p[p.length - 1]'(by omega) := by
    rw [← List.getLast_eq_getElem hu.nonempty]
    have hmap : (wp.1.support.map Subtype.val).getLast hu.nonempty =
        (wp.1.support.getLast (Walk.support_ne_nil wp.1)).val :=
      List.getLast_map (f := Subtype.val) hu.nonempty
    simpa [u] using hmap
  have hu_no_r : p[r]'(by omega) ∉ u := by
    intro hmem
    rw [List.mem_map] at hmem
    obtain ⟨⟨x, hx⟩, _, rfl⟩ := hmem
    exact hx rfl
  let S₁ : Finset ℕ := (Finset.range u.length).filter (fun i =>
    ∃ hi : i < u.length, ∃ a : ℕ, a < r ∧ ∃ ha : a < p.length, u[i] = p[a])
  have hS₁ : S₁.Nonempty := ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr hu.length_pos, hu.length_pos, 0, hr0, by omega, hu_head⟩⟩
  set i₁ := S₁.max' hS₁
  have hi₁_mem := Finset.mem_filter.mp (Finset.max'_mem S₁ hS₁)
  obtain ⟨hi₁_lt, a, ha_lt_r, ha_lt_p, hui₁⟩ := hi₁_mem.2
  have hi₁_lt_last : i₁ < u.length - 1 := by
    by_contra hge
    have heq : i₁ = u.length - 1 := by omega
    have hpeq : p[a] = p[p.length - 1]'(by omega) := by rw [← hui₁, ← hu_last]; congr 1
    have := hp.inj_getElem ha_lt_p (by omega) hpeq
    omega
  let S₂ : Finset ℕ := (Finset.range u.length).filter (fun i =>
    i₁ < i ∧ ∃ hi : i < u.length, u[i] ∈ p)
  have hS₂ : S₂.Nonempty := ⟨u.length - 1, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by have := hu.length_pos; omega), hi₁_lt_last,
      by have := hu.length_pos; omega, by rw [hu_last]; exact List.getElem_mem _⟩⟩
  set i₂ := S₂.min' hS₂
  have hi₂_mem := Finset.mem_filter.mp (Finset.min'_mem S₂ hS₂)
  obtain ⟨hi₁₂, hi₂_lt, hui₂_mem⟩ := hi₂_mem.2
  obtain ⟨b, hb_lt_p, hpb⟩ := List.getElem_of_mem hui₂_mem
  have hr_lt_b : r < b := by
    by_contra hle
    by_cases hbr : b = r
    · subst hbr; exact hu_no_r (hpb ▸ List.getElem_mem hi₂_lt)
    · have hi₂_in_S₁ : i₂ ∈ S₁ := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hi₂_lt, hi₂_lt, b, by omega, hb_lt_p, hpb.symm⟩
      have := Finset.le_max' S₁ i₂ hi₂_in_S₁
      omega
  let q := (u.drop i₁).take (i₂ - i₁ + 1)
  have hq : IsSimplePath G q := slice_isSimplePath hu (by omega) hi₂_lt
  have hq_len : q.length = i₂ - i₁ + 1 := by simp [q]; omega
  refine ⟨⟨a, b, ha_lt_p, hb_lt_p, by omega, q, hq, by omega, ?_, ?_, ?_⟩, ha_lt_r, hr_lt_b⟩
  · rw [slice_head (by omega) hi₂_lt hq.nonempty]; exact hui₁
  · rw [slice_getLast (by omega) hi₂_lt hq.nonempty]; exact hpb.symm
  · intro t ht0 ht_lt hmem
    have hget : q[t] = u[i₁ + t]'(by omega) := by simp only [q, List.getElem_take, List.getElem_drop]
    rw [hget] at hmem
    have hin : i₁ + t ∈ S₂ := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), by omega, by omega, hmem⟩
    have := Finset.min'_le S₂ (i₁ + t) hin
    omega

/-- A valid chain of `P`-paths bridging `(0, k)` to `(l, m)`. -/
private def IsValidChain {W : Type*} {G : SimpleGraph W} {p : List W} (k l : ℕ)
    (L : List (PPath G p)) : Prop :=
  ∃ hL : L ≠ [],
    (L.head hL).a < k ∧
    l < (L.getLast hL).b ∧
    ∀ (j : ℕ) (hj : j + 1 < L.length), L[j + 1].a < L[j].b

private lemma exists_validChain {G : SimpleGraph V}
    (hG : IsKConnected G 2) {p : List V} (hp : IsSimplePath G p)
    {k l : ℕ} (hk0 : 0 < k) (hkl : k ≤ l) (hlm : l + 1 < p.length) :
    ∃ L : List (PPath G p), IsValidChain k l L := by
  suffices h : ∀ (d : ℕ) (L : List (PPath G p)) (hL : L ≠ []),
      (L.head hL).a < k →
      (∀ (j : ℕ) (hj : j + 1 < L.length), L[j + 1].a < L[j].b) →
      (l + 1) - (L.getLast hL).b ≤ d →
      ∃ L' : List (PPath G p), IsValidChain k l L' by
    obtain ⟨R₁, hR₁a, _⟩ := exists_pPath_crossing hG hp hk0 (by omega)
    exact h (l + 1) [R₁] (List.cons_ne_nil _ _) (by simpa using hR₁a)
      (fun j hj => by simp at hj) (by omega)
  intro d
  induction d with
  | zero =>
    intro L hL hhead hstep hle
    exact ⟨L, hL, hhead, by omega, hstep⟩
  | succ d ih =>
    intro L hL hhead hstep hle
    by_cases hdone : l < (L.getLast hL).b
    · exact ⟨L, hL, hhead, hdone, hstep⟩
    · set r := (L.getLast hL).b
      have hr0 : 0 < r := by have := (L.getLast hL).hab; omega
      obtain ⟨R, hRa, hRb⟩ := exists_pPath_crossing hG hp hr0 (by omega)
      refine ih (L ++ [R]) (List.append_ne_nil_of_left_ne_nil hL _) ?_ ?_ ?_
      · rwa [List.head_append_of_ne_nil hL]
      · intro j hj
        rw [List.length_append, List.length_singleton] at hj
        by_cases hj1 : j + 1 < L.length
        · rw [List.getElem_append_left hj1, List.getElem_append_left (by omega)]
          exact hstep j hj1
        · have hj_eq : j = L.length - 1 := by omega
          rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
          have h1 : (L[j]'(by omega)).b = r := by
            simp only [r, List.getLast_eq_getElem]; congr 2
          have h2 : ([R][j + 1 - L.length]'(by simp; omega)).a = R.a := by
            simp [show j + 1 - L.length = 0 by omega]
          rw [h1, h2]; exact hRa
      · simp only [List.getLast_append_singleton]; omega

/-! #### Modular helpers for minimum-length valid chains -/

private lemma minChain_a0_pos {W : Type*} {G : SimpleGraph W} {p : List W}
    (hp : IsSimplePath G p)
    (hmax : ∀ q : List W, IsSimplePath G q → q.length ≤ p.length)
    {k l : ℕ} (hkl : k ≤ l)
    (hk_max : ∀ (i : ℕ) (hi : i < p.length), G.Adj (p.head hp.nonempty) p[i] → i ≤ k)
    {L : List (PPath G p)} (hL : IsValidChain k l L)
    (hmin : ∀ L' : List (PPath G p), IsValidChain k l L' → L.length ≤ L'.length) :
    0 < (L[0]'(List.length_pos_iff.mpr hL.1)).a := by
  obtain ⟨hLne, hLhead, hLlast, hLstep⟩ := hL
  have hpos : 0 < L.length := List.length_pos_iff.mpr hLne
  by_contra h0
  set R0 := L[0]'hpos
  have ha0 : R0.a = 0 := by omega
  have h1lt : 1 < R0.q.length := by have := R0.hq_len; omega
  have hq0 : R0.q[0]'R0.hq.length_pos = p.head hp.nonempty := by
    rw [← List.head_eq_getElem R0.hq.nonempty, R0.hq_head, List.head_eq_getElem]
    congr 1
  have hadj01 : G.Adj (p.head hp.nonempty) R0.q[1] := by
    simpa [hq0] using R0.hq.adj_getElem (i := 0) h1lt
  have hq1_mem : R0.q[1] ∈ p := longest_path_neighbors_head hp hmax hadj01
  have hlen2 : R0.q.length = 2 := by
    by_contra hne2
    exact R0.hq_intern 1 (by omega) (by omega) hq1_mem
  have hq1_eq : R0.q[1] = p[R0.b]'R0.hb := by
    have := R0.hq_last; rw [List.getLast_eq_getElem] at this; simpa [hlen2] using this
  have hb0_le_k : R0.b ≤ k := hk_max R0.b R0.hb (by rwa [← hq1_eq])
  by_cases hs1 : L.length = 1
  · have hlast_eq : (L.getLast hLne).b = R0.b := by
      simp only [List.getLast_eq_getElem, R0]; congr 2; omega
    omega
  · have htail_ne : L.tail ≠ [] := by
      intro h; have := congrArg List.length h; simp at this; omega
    have htail_valid : IsValidChain k l L.tail := by
      refine ⟨htail_ne, ?_, ?_, ?_⟩
      · rw [List.head_eq_getElem, List.getElem_tail]
        simp only [Nat.zero_add]
        have hst0 := hLstep 0 (by omega)
        simp only [Nat.zero_add] at hst0
        have : R0.b = L[0].b := rfl
        omega
      · rwa [List.getLast_tail htail_ne]
      · intro j hj; rw [List.length_tail] at hj; simp only [List.getElem_tail]
        exact hLstep (j + 1) (by omega)
    have := hmin L.tail htail_valid
    rw [List.length_tail] at this; omega

private lemma minChain_bs_lt_m {W : Type*} {G : SimpleGraph W} {p : List W}
    (hp : IsSimplePath G p)
    (hmax : ∀ q : List W, IsSimplePath G q → q.length ≤ p.length)
    {k l : ℕ} (hkl : k ≤ l)
    (hl_min : ∀ (i : ℕ) (hi : i < p.length), G.Adj (p.getLast hp.nonempty) p[i] → l ≤ i)
    {L : List (PPath G p)} (hL : IsValidChain k l L)
    (hmin : ∀ L' : List (PPath G p), IsValidChain k l L' → L.length ≤ L'.length) :
    (L[L.length - 1]'(by have := List.length_pos_iff.mpr hL.1; omega)).b < p.length - 1 := by
  obtain ⟨hLne, hLhead, hLlast, hLstep⟩ := hL
  have hpos : 0 < L.length := List.length_pos_iff.mpr hLne
  by_contra hge
  set Rs := L[L.length - 1]'(by omega)
  have hbs : Rs.b = p.length - 1 := by have := Rs.hb; omega
  have h2le := Rs.hq_len
  have hqlast : Rs.q[Rs.q.length - 1]'(by omega) = p.getLast hp.nonempty := by
    rw [← List.getLast_eq_getElem Rs.hq.nonempty, Rs.hq_last, List.getLast_eq_getElem]
    congr 1
  have hadj_last : G.Adj (p.getLast hp.nonempty) (Rs.q[Rs.q.length - 2]'(by omega)) := by
    have h := Rs.hq.adj_getElem (i := Rs.q.length - 2) (by omega)
    have hidx : Rs.q.length - 2 + 1 = Rs.q.length - 1 := by omega
    simpa [hidx, hqlast] using h.symm
  have hpen_mem : Rs.q[Rs.q.length - 2]'(by omega) ∈ p := longest_path_neighbors_last hp hmax hadj_last
  have hlen2 : Rs.q.length = 2 := by
    by_contra hne2
    exact Rs.hq_intern (Rs.q.length - 2) (by omega) (by omega) hpen_mem
  have hpen_eq : Rs.q[Rs.q.length - 2]'(by omega) = p[Rs.a]'Rs.ha := by
    have := Rs.hq_head; rw [List.head_eq_getElem] at this; simpa [hlen2] using this
  have has_ge_l : l ≤ Rs.a := hl_min Rs.a Rs.ha (by rwa [← hpen_eq])
  by_cases hs1 : L.length = 1
  · have hhead_eq : (L.head hLne).a = Rs.a := by
      simp only [List.head_eq_getElem, Rs]; congr 2; omega
    omega
  · have hdl_ne : L.dropLast ≠ [] := by
      intro h; have := congrArg List.length h; simp at this; omega
    have hdl_valid : IsValidChain k l L.dropLast := by
      refine ⟨hdl_ne, ?_, ?_, ?_⟩
      · simp only [List.head_eq_getElem, List.dropLast_eq_take, List.getElem_take]
        rwa [← List.head_eq_getElem hLne]
      · simp only [List.getLast_eq_getElem, List.dropLast_eq_take, List.getElem_take]
        have hstep_last := hLstep (L.length - 2) (by omega)
        have hidx : (L.take (L.length - 1)).length - 1 = L.length - 2 := by simp; omega
        have hidx2 : L.length - 2 + 1 = L.length - 1 := by omega
        have hRs : L[L.length - 2 + 1]'(by omega) = Rs := by simp [Rs, hidx2]
        rw [hRs] at hstep_last
        have hget : L[(L.take (L.length - 1)).length - 1]'(by omega) = L[L.length - 2]'(by omega) := by
          congr 1
        rw [hget]; omega
      · intro j hj; rw [List.length_dropLast] at hj
        simp only [List.dropLast_eq_take, List.getElem_take]
        exact hLstep j (by omega)
    have := hmin L.dropLast hdl_valid
    rw [List.length_dropLast] at this; omega

private lemma minChain_k_le_a1 {W : Type*} {G : SimpleGraph W} {p : List W} {k l : ℕ}
    {L : List (PPath G p)} (hL : IsValidChain k l L)
    (hmin : ∀ L' : List (PPath G p), IsValidChain k l L' → L.length ≤ L'.length)
    (h2 : 1 < L.length) : k ≤ L[1].a := by
  obtain ⟨hLne, _, hLlast, hLstep⟩ := hL
  by_contra hlt1
  have htail_ne : L.tail ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  have htail_valid : IsValidChain k l L.tail := by
    refine ⟨htail_ne, ?_, ?_, ?_⟩
    · rw [List.head_eq_getElem, List.getElem_tail]; simp only [Nat.zero_add]; omega
    · rwa [List.getLast_tail htail_ne]
    · intro j hj; rw [List.length_tail] at hj; simp only [List.getElem_tail]
      exact hLstep (j + 1) (by omega)
  have := hmin L.tail htail_valid
  rw [List.length_tail] at this; omega

private lemma minChain_bs2_le_l {W : Type*} {G : SimpleGraph W} {p : List W} {k l : ℕ}
    {L : List (PPath G p)} (hL : IsValidChain k l L)
    (hmin : ∀ L' : List (PPath G p), IsValidChain k l L' → L.length ≤ L'.length)
    (h2 : 1 < L.length) : (L[L.length - 2]'(by omega)).b ≤ l := by
  obtain ⟨hLne, hLhead, _, hLstep⟩ := hL
  by_contra hgt
  have hdl_ne : L.dropLast ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  have hdl_valid : IsValidChain k l L.dropLast := by
    refine ⟨hdl_ne, ?_, ?_, ?_⟩
    · simp only [List.head_eq_getElem, List.dropLast_eq_take, List.getElem_take]
      rwa [← List.head_eq_getElem hLne]
    · simp only [List.getLast_eq_getElem, List.dropLast_eq_take, List.getElem_take]
      have hget : L[(L.take (L.length - 1)).length - 1]'(by simp; omega) =
          L[L.length - 2]'(by omega) := by
        congr 1; simp; omega
      rw [hget]; omega
    · intro j hj; rw [List.length_dropLast] at hj
      simp only [List.dropLast_eq_take, List.getElem_take]
      exact hLstep j (by omega)
  have := hmin L.dropLast hdl_valid
  rw [List.length_dropLast] at this; omega

private lemma minChain_bj_le_aj2 {W : Type*} {G : SimpleGraph W} {p : List W} {k l : ℕ}
    {L : List (PPath G p)} (hL : IsValidChain k l L)
    (hmin : ∀ L' : List (PPath G p), IsValidChain k l L' → L.length ≤ L'.length)
    {j : ℕ} (hj : j + 2 < L.length) : (L[j]'(by omega)).b ≤ L[j + 2].a := by
  obtain ⟨hLne, hLhead, hLlast, hLstep⟩ := hL
  by_contra hlt2
  let L' := L.take (j + 1) ++ L.drop (j + 2)
  have hL'len : L'.length = L.length - 1 := by simp [L']; omega
  have hL'ne : L' ≠ [] := by
    intro h
    have h0 : L'.length = 0 := by simp [h]
    omega
  have hL'valid : IsValidChain k l L' := by
    refine ⟨hL'ne, ?_, ?_, ?_⟩
    · have ht_ne : L.take (j + 1) ≠ [] := by
        intro h
        have hlen : (L.take (j + 1)).length = j + 1 := by simp; omega
        rw [h] at hlen; simp at hlen
      rw [List.head_append_of_ne_nil ht_ne, List.head_eq_getElem, List.getElem_take]
      rwa [← List.head_eq_getElem hLne]
    · have hd_ne : L.drop (j + 2) ≠ [] := by
        intro h
        have hlen : (L.drop (j + 2)).length = L.length - (j + 2) := List.length_drop
        rw [h] at hlen; simp at hlen; omega
      rw [List.getLast_append_of_ne_nil _ hd_ne, List.getLast_eq_getElem, List.getElem_drop]
      have hlast_eq : L[j + 2 + ((L.drop (j + 2)).length - 1)]'(by simp; omega) = L.getLast hLne := by
        rw [List.getLast_eq_getElem]; congr 1; simp; omega
      rw [hlast_eq]; exact hLlast
    · intro t ht
      have hlen_t : (L.take (j + 1)).length = j + 1 := by simp; omega
      by_cases ht1 : t + 1 < j + 1
      · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
          List.getElem_take, List.getElem_take]
        exact hLstep t (by omega)
      · by_cases hteq : t = j
        · subst hteq
          rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega),
            List.getElem_drop, List.getElem_take]
          simp only [hlen_t, Nat.sub_self, add_zero]
          omega
        · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
            List.getElem_drop, List.getElem_drop]
          have hi1 : j + 2 + (t + 1 - (L.take (j + 1)).length) = t + 2 := by omega
          have hi2 : j + 2 + (t - (L.take (j + 1)).length) = t + 1 := by omega
          have hst := hLstep (t + 1) (by omega)
          simp only [hi1, hi2]
          exact hst
  have := hmin L' hL'valid
  omega

private lemma minChain_intern_disj {W : Type*} [DecidableEq W] {G : SimpleGraph W} {p : List W}
    (hp : IsSimplePath G p) {k l : ℕ}
    {L : List (PPath G p)} (hL : IsValidChain k l L)
    (hmin : ∀ L' : List (PPath G p), IsValidChain k l L' → L.length ≤ L'.length)
    (ha_lt : ∀ {i j : ℕ} (hi : i < L.length) (hj : j < L.length), i < j → L[i].a < L[j].a)
    {i j : ℕ} (hi : i < L.length) (hj : j < L.length) (hij : i < j)
    {z : W} (hzi : z ∈ L[i].q) (hzj : z ∈ L[j].q) : z ∈ p := by
  obtain ⟨hLne, hLhead, hLlast, hLstep⟩ := hL
  by_contra hzp
  set Ri := L[i]
  set Rj := L[j]
  obtain ⟨ti, hti, hgeti⟩ := List.getElem_of_mem hzi
  have hti_pos : 0 < ti := by
    by_contra h0
    have hti0 : ti = 0 := by omega
    subst hti0
    rw [← List.head_eq_getElem Ri.hq.nonempty, Ri.hq_head] at hgeti
    exact hzp (hgeti ▸ List.getElem_mem Ri.ha)
  let T : Finset ℕ := (Finset.range Ri.q.length).filter (fun t =>
    0 < t ∧ ∃ ht : t < Ri.q.length, Ri.q[t] ∈ Rj.q ∧ Ri.q[t] ∉ p)
  have hTne : T.Nonempty := ⟨ti, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr hti, hti_pos, hti, hgeti.symm ▸ hzj, hgeti.symm ▸ hzp⟩⟩
  set t₁ := T.min' hTne
  have ht₁_mem := Finset.mem_filter.mp (Finset.min'_mem T hTne)
  obtain ⟨ht₁_pos, ht₁_lt, hq₁_in_Rj, hq₁_notp⟩ := ht₁_mem.2
  have ht₁_lt_last : t₁ + 1 < Ri.q.length := by
    by_contra hge
    have ht1_eq : t₁ = Ri.q.length - 1 := by omega
    have hlast_eq : Ri.q[t₁] = p[Ri.b]'Ri.hb := by
      rw [← Ri.hq_last, List.getLast_eq_getElem]; congr 1
    exact hq₁_notp (hlast_eq ▸ List.getElem_mem Ri.hb)
  obtain ⟨t₂, ht₂_lt, hget₂⟩ := List.getElem_of_mem hq₁_in_Rj
  have ht₂_pos : 0 < t₂ := by
    by_contra h0
    have ht20 : t₂ = 0 := by omega
    subst ht20
    rw [← List.head_eq_getElem Rj.hq.nonempty, Rj.hq_head] at hget₂
    exact hq₁_notp (hget₂ ▸ List.getElem_mem Rj.ha)
  have ht₂_lt_last : t₂ + 1 < Rj.q.length := by
    by_contra hge
    have ht2_eq : t₂ = Rj.q.length - 1 := by omega
    have hlast_eq : Rj.q[t₂] = p[Rj.b]'Rj.hb := by
      rw [← Rj.hq_last, List.getLast_eq_getElem]; congr 1
    exact hq₁_notp (hget₂ ▸ hlast_eq ▸ List.getElem_mem Rj.hb)
  let pref := Ri.q.take (t₁ + 1)
  let suff := Rj.q.drop t₂
  have hpref : IsSimplePath G pref := Ri.hq.take (by omega)
  have hsuff : IsSimplePath G suff := Rj.hq.drop ht₂_lt
  have hpref_last : pref.getLast hpref.nonempty = Ri.q[t₁] := by
    rw [List.getLast_eq_getElem]
    simp only [pref, List.getElem_take, List.length_take]
    congr 1; omega
  have hsuff_head : suff.head hsuff.nonempty = Ri.q[t₁] := by
    rw [List.head_eq_getElem]; simp only [suff, List.getElem_drop, add_zero]; exact hget₂
  have hpref_disj : ∀ w ∈ pref, w ∈ suff → w = suff.head hsuff.nonempty := by
    intro w hwp hws
    rw [hsuff_head]
    obtain ⟨u₁, hu₁, hgu₁⟩ := List.getElem_of_mem hwp
    simp only [pref, List.length_take, List.getElem_take] at hu₁ hgu₁
    have hw_Rj : w ∈ Rj.q := List.mem_of_mem_drop hws
    by_cases hu₁0 : u₁ = 0
    · subst hu₁0
      rw [← List.head_eq_getElem Ri.hq.nonempty, Ri.hq_head] at hgu₁
      have hwp_mem : w ∈ p := hgu₁ ▸ List.getElem_mem Ri.ha
      have hlt_a : Ri.a < Rj.a := ha_lt hi hj hij
      rcases Rj.mem_p_iff hw_Rj hwp_mem with heq | heq
      · have := hp.inj_getElem Ri.ha Rj.ha (hgu₁.trans heq); omega
      · have := hp.inj_getElem Ri.ha Rj.hb (hgu₁.trans heq); have := Rj.hab; omega
    · have hw_notp : w ∉ p := hgu₁ ▸ Ri.hq_intern u₁ (by omega) (by omega)
      have hu₁_in_T : u₁ ∈ T := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), by omega, by omega, hgu₁.symm ▸ hw_Rj, hgu₁.symm ▸ hw_notp⟩
      have hle := Finset.min'_le T u₁ hu₁_in_T
      have heq : u₁ = t₁ := by omega
      subst heq; exact hgu₁.symm
  let q' := pref ++ suff.tail
  have hq' : IsSimplePath G q' :=
    hpref.append_at_shared hsuff (hpref_last.trans hsuff_head.symm) hpref_disj
  have hq'_len : 2 ≤ q'.length := by
    simp only [q', List.length_append, List.length_tail, pref, suff, List.length_take, List.length_drop]
    omega
  have hq'_head : q'.head hq'.nonempty = p[Ri.a]'Ri.ha := by
    rw [append_tail_head hpref.nonempty, List.head_eq_getElem]
    simp only [pref, List.getElem_take]
    rw [← List.head_eq_getElem Ri.hq.nonempty]; exact Ri.hq_head
  have hq'_last : q'.getLast hq'.nonempty = p[Rj.b]'Rj.hb := by
    rw [append_tail_getLast hpref.nonempty hsuff.nonempty (hpref_last.trans hsuff_head.symm),
      List.getLast_drop hsuff.nonempty]
    exact Rj.hq_last
  have hq'_intern : ∀ t : ℕ, 0 < t → (ht : t + 1 < q'.length) → q'[t] ∉ p := by
    intro t ht0 ht hmp
    have hmem_q' : q'[t] ∈ q' := List.getElem_mem _
    rw [mem_append_tail_iff hpref.nonempty hsuff.nonempty (hpref_last.trans hsuff_head.symm)] at hmem_q'
    have hne_head : q'[t] ≠ p[Ri.a]'Ri.ha := by
      rw [← hq'_head, List.head_eq_getElem]
      intro heq; have := hq'.inj_getElem (by omega) hq'.length_pos heq; omega
    have hne_last : q'[t] ≠ p[Rj.b]'Rj.hb := by
      rw [← hq'_last, List.getLast_eq_getElem]
      intro heq; have := hq'.inj_getElem (by omega) (by omega) heq; omega
    rcases hmem_q' with h1 | h2
    · rcases Ri.mem_p_iff (List.mem_of_mem_take h1) hmp with heq | heq
      · exact hne_head heq
      · obtain ⟨u₁, hu₁, hgu₁⟩ := List.getElem_of_mem h1
        simp only [pref, List.length_take, List.getElem_take] at hu₁ hgu₁
        have hgetlast : Ri.q[Ri.q.length - 1]'(by omega) = p[Ri.b]'Ri.hb := by
          rw [← List.getLast_eq_getElem Ri.hq.nonempty]; exact Ri.hq_last
        have := Ri.hq.inj_getElem (by omega) (by omega) (hgu₁.trans (heq.trans hgetlast.symm))
        omega
    · rcases Rj.mem_p_iff (List.mem_of_mem_drop h2) hmp with heq | heq
      · obtain ⟨u₂, hu₂, hgu₂⟩ := List.getElem_of_mem h2
        simp only [suff, List.length_drop, List.getElem_drop] at hu₂ hgu₂
        have hget0 : Rj.q[0]'Rj.hq.length_pos = p[Rj.a]'Rj.ha := by
          rw [← List.head_eq_getElem Rj.hq.nonempty]; exact Rj.hq_head
        have := Rj.hq.inj_getElem (by omega) Rj.hq.length_pos (hgu₂.trans (heq.trans hget0.symm))
        omega
      · exact hne_last heq
  let R' : PPath G p :=
    ⟨Ri.a, Rj.b, Ri.ha, Rj.hb, lt_trans (ha_lt hi hj hij) Rj.hab,
      q', hq', hq'_len, hq'_head, hq'_last, hq'_intern⟩
  let L' := L.take i ++ [R'] ++ L.drop (j + 1)
  have hL'len : L'.length = L.length - (j - i) := by simp [L']; omega
  have hL'ne : L' ≠ [] := by
    intro h
    have h0 : L'.length = 0 := by simp [h]
    omega
  have hL'valid : IsValidChain k l L' := by
    refine ⟨hL'ne, ?_, ?_, ?_⟩
    · by_cases hi0 : i = 0
      · subst hi0
        simp only [L', List.take_zero, List.nil_append, List.singleton_append, List.head_cons]
        have : (L.head hLne).a = Ri.a := by simp [List.head_eq_getElem, Ri]
        simpa [R', ← this] using hLhead
      · rw [List.head_eq_getElem]
        simp only [L']
        have hlen_ti : (L.take i).length = i := by simp; omega
        have hlen_left : (L.take i ++ [R']).length = i + 1 := by simp; omega
        rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
          List.getElem_take]
        rwa [← List.head_eq_getElem hLne]
    · by_cases hjs : j + 1 = L.length
      · have hdnil : L.drop (j + 1) = [] := List.drop_eq_nil_of_le (by omega)
        simp only [L', hdnil, List.append_nil, List.getLast_append_singleton]
        have : (L.getLast hLne).b = Rj.b := by
          simp only [List.getLast_eq_getElem, Rj]; congr 2; omega
        simpa [R', ← this] using hLlast
      · have hd_ne : L.drop (j + 1) ≠ [] := by
          intro h
          have h0 : (L.drop (j + 1)).length = 0 := by simp [h]
          simp at h0; omega
        rw [List.getLast_append_of_ne_nil _ hd_ne, List.getLast_eq_getElem, List.getElem_drop]
        have hlast_eq : L[j + 1 + ((L.drop (j + 1)).length - 1)]'(by simp; omega) = L.getLast hLne := by
          rw [List.getLast_eq_getElem]; congr 1; simp; omega
        rw [hlast_eq]; exact hLlast
    · intro t ht
      have hlen_ti : (L.take i).length = i := by simp; omega
      have hlen_left : (L.take i ++ [R']).length = i + 1 := by simp; omega
      by_cases ht1 : t + 1 < i
      · simp only [L']
        rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
          List.getElem_append_left (by omega), List.getElem_append_left (by omega),
          List.getElem_take, List.getElem_take]
        exact hLstep t (by omega)
      · by_cases hteq1 : t + 1 = i
        · simp only [L']
          rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega),
            List.getElem_append_left (by omega), List.getElem_append_left (by omega),
            List.getElem_take]
          simp only [hlen_ti, show t + 1 - i = 0 by omega, List.getElem_cons_zero]
          have := hLstep t (by omega)
          simpa [hteq1, R', Ri] using this
        · by_cases hteq2 : t = i
          · subst hteq2
            simp only [L']
            rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega),
              List.getElem_append_right (by omega), List.getElem_drop]
            simp only [hlen_left, hlen_ti, Nat.sub_self, add_zero, List.getElem_cons_zero]
            have := hLstep j (by omega)
            simpa [R', Rj] using this
          · simp only [L']
            rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
              List.getElem_drop, List.getElem_drop]
            have hi1 : j + 1 + (t + 1 - (L.take i ++ [R']).length) = j + (t - i) + 1 := by omega
            have hi2 : j + 1 + (t - (L.take i ++ [R']).length) = j + (t - i) := by omega
            have hst := hLstep (j + (t - i)) (by omega)
            simp only [hi1, hi2]
            exact hst
  have := hmin L' hL'valid
  omega

/-! #### Modular Vine State & Induction -/

private structure VineState {W : Type*} (G : SimpleGraph W) (p : List W)
    (L : List (PPath G p)) (a₀ x k : ℕ) (r : ℕ) (hr : r < L.length) (p_end : ℕ) : Prop where
  ex : ∃ (P_prev P_cur : List W) (hp1 : IsSimplePath G P_prev) (hp2 : IsSimplePath G P_cur),
    ∃ (h0 : 0 < p.length) (hpe : p_end < p.length),
      P_prev.head hp1.nonempty = p[0]'h0 ∧
      P_cur.head hp2.nonempty = p[0]'h0 ∧
      P_prev.getLast hp1.nonempty = p[p_end]'hpe ∧
      P_cur.getLast hp2.nonempty = p[L[r].b]'(L[r].hb) ∧
      (∀ z ∈ P_prev, z ∈ P_cur → z = p[0]'h0) ∧
      (∀ (t : ℕ) (ht : t < p.length), p[t] ∈ P_prev → t ≤ p_end) ∧
      (∀ (t : ℕ) (ht : t < p.length), p[t] ∈ P_cur → t < p_end ∨ t = L[r].b) ∧
      (∀ z, z ∈ P_prev ∨ z ∈ P_cur → z ∉ p → ∃ j ≤ r, ∃ hj : j < L.length, z ∈ L[j].q) ∧
      (∀ (t : ℕ) (ht : t < p.length), t ≤ a₀ → p[t] ∈ P_prev ∨ p[t] ∈ P_cur) ∧
      (1 ≤ r → ∀ (t : ℕ) (ht : t < p.length), x ≤ t → t ≤ k → p[t] ∈ P_prev ∨ p[t] ∈ P_cur)

private lemma vine_base {W : Type*} {G : SimpleGraph W} {p : List W} (hp : IsSimplePath G p)
    {L : List (PPath G p)} (hpos : 0 < L.length) {x k : ℕ}
    (hx_lt : x < p.length) (h0_lt : 0 < p.length)
    (ha0_lt_x : L[0].a < x) (hx_lt_b0 : x < L[0].b)
    (hx_adj : G.Adj (p[0]'h0_lt) (p[x]'hx_lt)) :
    VineState G p L L[0].a x k 0 hpos x := by
  set R0 := L[0]'hpos
  let P_prev : List W := [p[0]'h0_lt, p[x]'hx_lt]
  have hp1 : IsSimplePath G P_prev := by
    refine ⟨?_, List.IsChain.cons_cons hx_adj (List.isChain_singleton _), List.cons_ne_nil _ _⟩
    simp only [P_prev, List.nodup_cons, List.mem_singleton, List.nodup_nil, and_true,
      List.not_mem_nil, not_false_eq_true]
    exact hx_adj.ne
  let sl0 := (p.drop 0).take (R0.a - 0 + 1)
  have hsl0 : IsSimplePath G sl0 := slice_isSimplePath hp (Nat.zero_le _) R0.ha
  have hsl0_last : sl0.getLast hsl0.nonempty = R0.q.head R0.hq.nonempty := by
    rw [slice_getLast (Nat.zero_le _) R0.ha hsl0.nonempty, R0.hq_head]
  have hsl0_disj : ∀ z ∈ sl0, z ∈ R0.q → z = R0.q.head R0.hq.nonempty := by
    intro z hzs hzq
    rw [R0.hq_head]
    rw [mem_slice_iff (Nat.zero_le _) R0.ha] at hzs
    obtain ⟨t, _, hta, ht, rfl⟩ := hzs
    rcases R0.mem_p_iff hzq (List.getElem_mem ht) with heq | heq
    · exact heq
    · have := hp.inj_getElem ht R0.hb heq; have := R0.hab; omega
  let P_cur := sl0 ++ R0.q.tail
  have hp2 : IsSimplePath G P_cur := hsl0.append_at_shared R0.hq hsl0_last hsl0_disj
  refine ⟨⟨P_prev, P_cur, hp1, hp2, h0_lt, hx_lt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun h => by omega⟩⟩
  · simp [P_prev]
  · rw [append_tail_head hsl0.nonempty, slice_head (Nat.zero_le _) R0.ha hsl0.nonempty]
  · simp [P_prev]
  · rw [append_tail_getLast hsl0.nonempty R0.hq.nonempty hsl0_last, R0.hq_last]
  · intro z hz1 hz2
    simp only [P_prev, List.mem_cons, List.not_mem_nil, or_false] at hz1
    rcases hz1 with rfl | rfl
    · rfl
    · exfalso
      rw [mem_append_tail_iff hsl0.nonempty R0.hq.nonempty hsl0_last] at hz2
      rcases hz2 with h1 | h2
      · rw [mem_slice_iff (Nat.zero_le _) R0.ha] at h1
        obtain ⟨t, _, hta, ht, heq⟩ := h1
        have := hp.inj_getElem ht hx_lt heq; omega
      · rcases R0.mem_p_iff h2 (List.getElem_mem hx_lt) with heq | heq
        · have := hp.inj_getElem hx_lt R0.ha heq; omega
        · have := hp.inj_getElem hx_lt R0.hb heq; omega
  · intro t ht hmem
    simp only [P_prev, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with heq | heq
    · have := hp.inj_getElem ht h0_lt heq; omega
    · have := hp.inj_getElem ht hx_lt heq; omega
  · intro t ht hmem
    rw [mem_append_tail_iff hsl0.nonempty R0.hq.nonempty hsl0_last] at hmem
    rcases hmem with h1 | h2
    · left
      rw [mem_slice_iff (Nat.zero_le _) R0.ha] at h1
      obtain ⟨t', _, ht'a, ht', heq⟩ := h1
      have := hp.inj_getElem ht' ht heq; omega
    · rcases R0.mem_p_iff h2 (List.getElem_mem ht) with heq | heq
      · left; have := hp.inj_getElem ht R0.ha heq; omega
      · right; exact hp.inj_getElem ht R0.hb heq
  · intro z hz hzp
    rcases hz with h1 | h2
    · simp only [P_prev, List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl <;> exact (hzp (List.getElem_mem _)).elim
    · rw [mem_append_tail_iff hsl0.nonempty R0.hq.nonempty hsl0_last] at h2
      rcases h2 with h2a | h2b
      · rw [mem_slice_iff (Nat.zero_le _) R0.ha] at h2a
        obtain ⟨t, _, _, ht, rfl⟩ := h2a
        exact (hzp (List.getElem_mem ht)).elim
      · exact ⟨0, le_rfl, hpos, h2b⟩
  · intro t ht hta
    right
    rw [mem_append_tail_iff hsl0.nonempty R0.hq.nonempty hsl0_last]
    left
    rw [mem_slice_iff (Nat.zero_le _) R0.ha]
    exact ⟨t, Nat.zero_le _, hta, ht, rfl⟩

private lemma vine_step {W : Type*} {G : SimpleGraph W} {p : List W} (hp : IsSimplePath G p)
    {L : List (PPath G p)} {a₀ x k r p_end : ℕ}
    (hr1 : r + 1 < L.length)
    (hst : VineState G p L a₀ x k r (by omega) p_end)
    (hpe_le_an : p_end ≤ L[r + 1].a)
    (han_lt_br : L[r + 1].a < (L[r]'(by omega)).b)
    (hbr_lt_bn : (L[r]'(by omega)).b < L[r + 1].b)
    (hr0_cov : r = 0 → p_end = x ∧ k ≤ L[r + 1].a)
    (hintern : ∀ {i j : ℕ} (hi : i < L.length) (hj : j < L.length), i < j →
      ∀ z ∈ L[i].q, z ∈ L[j].q → z ∈ p) :
    VineState G p L a₀ x k (r + 1) hr1 (L[r]'(by omega)).b := by
  obtain ⟨P_prev, P_cur, hp1, hp2, h0, hpe, hh1, hh2, hl1, hl2, hdisj, hbd1, hbd2, hnonp, hcov0, hcovk⟩ := hst.ex
  set Rr := L[r]'(by omega)
  set Rn := L[r + 1]'hr1
  let sl := (p.drop p_end).take (Rn.a - p_end + 1)
  have hsl : IsSimplePath G sl := slice_isSimplePath hp hpe_le_an Rn.ha
  have hjoin1 : P_prev.getLast hp1.nonempty = sl.head hsl.nonempty := by
    rw [slice_head hpe_le_an Rn.ha hsl.nonempty]; exact hl1
  have hdisj1 : ∀ z ∈ P_prev, z ∈ sl → z = sl.head hsl.nonempty := by
    intro z hz1 hzs
    rw [slice_head hpe_le_an Rn.ha hsl.nonempty]
    rw [mem_slice_iff hpe_le_an Rn.ha] at hzs
    obtain ⟨t, ht1, _, ht, rfl⟩ := hzs
    have htle := hbd1 t ht hz1
    have : t = p_end := by omega
    subst this; rfl
  let P_ext := P_prev ++ sl.tail
  have hp_ext : IsSimplePath G P_ext := hp1.append_at_shared hsl hjoin1 hdisj1
  have hpe_last : P_ext.getLast hp_ext.nonempty = Rn.q.head Rn.hq.nonempty := by
    rw [append_tail_getLast hp1.nonempty hsl.nonempty hjoin1,
      slice_getLast hpe_le_an Rn.ha hsl.nonempty, Rn.hq_head]
  have hdisj2 : ∀ z ∈ P_ext, z ∈ Rn.q → z = Rn.q.head Rn.hq.nonempty := by
    intro z hze hzq
    rw [Rn.hq_head]
    by_cases hzp : z ∈ p
    · rcases Rn.mem_p_iff hzq hzp with heq | heq
      · exact heq
      · exfalso
        rw [mem_append_tail_iff hp1.nonempty hsl.nonempty hjoin1] at hze
        rcases hze with h1 | h2
        · have := hbd1 Rn.b Rn.hb (heq ▸ h1); omega
        · rw [mem_slice_iff hpe_le_an Rn.ha] at h2
          obtain ⟨t, _, htan, ht, hget⟩ := h2
          have := hp.inj_getElem ht Rn.hb (hget.trans heq)
          have := Rn.hab; omega
    · exfalso
      rw [mem_append_tail_iff hp1.nonempty hsl.nonempty hjoin1] at hze
      rcases hze with h1 | h2
      · obtain ⟨j, hjr, hjs, hzj⟩ := hnonp z (Or.inl h1) hzp
        exact hzp (hintern hjs hr1 (by omega) z hzj hzq)
      · rw [mem_slice_iff hpe_le_an Rn.ha] at h2
        obtain ⟨t, _, _, ht, rfl⟩ := h2
        exact hzp (List.getElem_mem ht)
  let P_new := P_ext ++ Rn.q.tail
  have hp_new : IsSimplePath G P_new := hp_ext.append_at_shared Rn.hq hpe_last hdisj2
  have hmem_new : ∀ z, z ∈ P_new ↔ z ∈ P_prev ∨ z ∈ sl ∨ z ∈ Rn.q := by
    intro z
    rw [mem_append_tail_iff hp_ext.nonempty Rn.hq.nonempty hpe_last,
      mem_append_tail_iff hp1.nonempty hsl.nonempty hjoin1, or_assoc]
  refine ⟨⟨P_cur, P_new, hp2, hp_new, h0, Rr.hb, hh2, ?_, hl2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [append_tail_head hp_ext.nonempty, append_tail_head hp1.nonempty]; exact hh1
  · rw [append_tail_getLast hp_ext.nonempty Rn.hq.nonempty hpe_last, Rn.hq_last]
  · intro z hzc hzn
    rw [hmem_new] at hzn
    rcases hzn with h1 | h2 | h3
    · exact hdisj z h1 hzc
    · exfalso
      rw [mem_slice_iff hpe_le_an Rn.ha] at h2
      obtain ⟨t, ht1, ht2, ht, rfl⟩ := h2
      rcases hbd2 t ht hzc with hlt' | heq' <;> omega
    · exfalso
      by_cases hzp : z ∈ p
      · rcases Rn.mem_p_iff h3 hzp with rfl | rfl
        · rcases hbd2 Rn.a Rn.ha hzc with hlt' | heq' <;> omega
        · rcases hbd2 Rn.b Rn.hb hzc with hlt' | heq' <;> omega
      · obtain ⟨j, hjr, hjs, hzj⟩ := hnonp z (Or.inr hzc) hzp
        exact hzp (hintern hjs hr1 (by omega) z hzj h3)
  · intro t ht hmem
    rcases hbd2 t ht hmem with hlt' | heq' <;> omega
  · intro t ht hmem
    rw [hmem_new] at hmem
    rcases hmem with h1 | h2 | h3
    · left; have := hbd1 t ht h1; omega
    · left
      rw [mem_slice_iff hpe_le_an Rn.ha] at h2
      obtain ⟨t', _, ht'2, ht', heq⟩ := h2
      have := hp.inj_getElem ht' ht heq; omega
    · rcases Rn.mem_p_iff h3 (List.getElem_mem ht) with heq | heq
      · left; have := hp.inj_getElem ht Rn.ha heq; omega
      · right; exact hp.inj_getElem ht Rn.hb heq
  · intro z hz hzp
    rcases hz with h1 | h2
    · obtain ⟨j, hjr, hjs, hzj⟩ := hnonp z (Or.inr h1) hzp
      exact ⟨j, by omega, hjs, hzj⟩
    · rw [hmem_new] at h2
      rcases h2 with h2a | h2b | h2c
      · obtain ⟨j, hjr, hjs, hzj⟩ := hnonp z (Or.inl h2a) hzp
        exact ⟨j, by omega, hjs, hzj⟩
      · rw [mem_slice_iff hpe_le_an Rn.ha] at h2b
        obtain ⟨t, _, _, ht, rfl⟩ := h2b
        exact (hzp (List.getElem_mem ht)).elim
      · exact ⟨r + 1, le_rfl, hr1, h2c⟩
  · intro t ht hta
    rcases hcov0 t ht hta with h1 | h2
    · right; rw [hmem_new]; exact Or.inl h1
    · left; exact h2
  · intro _ t ht hxt htk
    by_cases hr0 : r = 0
    · obtain ⟨hpx, hka⟩ := hr0_cov hr0
      right
      rw [hmem_new]; right; left
      rw [mem_slice_iff hpe_le_an Rn.ha]
      exact ⟨t, by omega, by omega, ht, rfl⟩
    · rcases hcovk (by omega) t ht hxt htk with h1 | h2
      · right; rw [hmem_new]; exact Or.inl h1
      · left; exact h2

/-- Case 1 of Dirac's Circumference Theorem (`l < k`). -/
private lemma dirac_circumference_overlap {G : SimpleGraph V} [DecidableRel G.Adj]
    {p : List V} (hp : IsSimplePath G p) (h3 : 3 ≤ p.length)
    {m : ℕ} (hm_eq : m + 1 = p.length)
    (hno_cross : ∀ (i : ℕ) (hi : i + 1 < p.length),
      ¬ (G.Adj (p[0]'(by omega)) p[i + 1] ∧ G.Adj (p[m]'(by omega)) (p[i]'(by omega))))
    (h0m_nadj : ¬ G.Adj (p[0]'(by omega)) (p[m]'(by omega)))
    (N₀ Nₘ : Finset ℕ)
    (hN₀_def : N₀ = (Finset.range p.length).filter (fun i =>
      ∃ hi : i < p.length, G.Adj (p[0]'(by omega)) p[i]))
    (hNₘ_def : Nₘ = (Finset.range p.length).filter (fun i =>
      ∃ hi : i < p.length, G.Adj (p[m]'(by omega)) p[i]))
    (hN₀_card : G.minDegree ≤ N₀.card) (hNₘ_card : G.minDegree ≤ Nₘ.card)
    (hδ2 : 2 ≤ G.minDegree)
    {k l : ℕ} (hk : k ∈ N₀) (hl : l ∈ Nₘ) (hlk : l < k) :
    2 * G.minDegree ≤ G.circumference := by
  let Pset : Finset (ℕ × ℕ) := (Nₘ ×ˢ N₀).filter (fun ij => ij.1 < ij.2)
  have hPne : Pset.Nonempty := ⟨(l, k), Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨hl, hk⟩, hlk⟩⟩
  obtain ⟨⟨i, j⟩, hij_mem, hij_min⟩ := Finset.exists_min_image Pset (fun ij => ij.2 - ij.1) hPne
  rw [Finset.mem_filter, Finset.mem_product] at hij_mem
  have hi_mem := Finset.mem_filter.mp (hNₘ_def ▸ hij_mem.1.1)
  have hj_mem := Finset.mem_filter.mp (hN₀_def ▸ hij_mem.1.2)
  have hi_lt : i < p.length := Finset.mem_range.mp hi_mem.1
  have hj_lt : j < p.length := Finset.mem_range.mp hj_mem.1
  have hi_adj : G.Adj (p[m]'(by omega)) p[i] := hi_mem.2.2
  have hj_adj : G.Adj (p[0]'(by omega)) p[j] := hj_mem.2.2
  have hij : i < j := hij_mem.2
  have hi_pos : 0 < i := by
    by_contra h0
    have hi0 : i = 0 := by omega
    subst hi0
    exact h0m_nadj hi_adj.symm
  have hj_lt_m : j < m := by
    by_contra hge
    have hjm : j = m := by omega
    subst hjm
    exact h0m_nadj hj_adj
  have hgap2 : i + 2 ≤ j := by
    by_contra hlt2
    have hji : j = i + 1 := by omega
    subst hji
    exact hno_cross i (by omega) ⟨hj_adj, hi_adj⟩
  have hno0_mid : ∀ r ∈ N₀, ¬ (i < r ∧ r < j) := by
    intro r hr ⟨hir, hrj⟩
    have hmem : (i, r) ∈ Pset := Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hij_mem.1.1, hr⟩, hir⟩
    have := hij_min (i, r) hmem; dsimp at this; omega
  have hnom_mid : ∀ r ∈ Nₘ, ¬ (i < r ∧ r < j) := by
    intro r hr ⟨hir, hrj⟩
    have hmem : (r, j) ∈ Pset := Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hr, hij_mem.1.2⟩, hrj⟩
    have := hij_min (r, j) hmem; dsimp at this; omega
  let l₁ := p.take (i + 1)
  let l₂ := (p.drop j).reverse
  have h₁ : IsSimplePath G l₁ := hp.take (by omega)
  have h₂ : IsSimplePath G l₂ := (hp.drop hj_lt).reverse
  have hdisj : l₁.Disjoint l₂ := by
    intro z hz₁ hz₂
    rw [List.mem_reverse] at hz₂
    obtain ⟨t₁, ht₁, hget₁⟩ := List.getElem_of_mem hz₁
    obtain ⟨t₂, ht₂, hget₂⟩ := List.getElem_of_mem hz₂
    simp only [l₁, List.length_take, List.getElem_take] at ht₁ hget₁
    simp only [List.length_drop, List.getElem_drop] at ht₂ hget₂
    have := hp.inj_getElem (by omega) (by omega) (hget₁.trans hget₂.symm)
    omega
  have hlast₁ : l₁.getLast h₁.nonempty = p[i] := by
    rw [List.getLast_eq_getElem]
    have hlen : l₁.length = i + 1 := by simp [l₁]; omega
    simp [l₁, hlen]
  have hhead₂ : l₂.head h₂.nonempty = p[m]'(by omega) := by
    rw [List.head_reverse, List.getLast_eq_getElem]
    have hlen : (p.drop j).length = p.length - j := List.length_drop
    simp only [hlen, List.getElem_drop]; congr 1; omega
  have hcyc : IsSimplePath G (l₁ ++ l₂) :=
    h₁.append_disjoint h₂ hdisj (by rw [hlast₁, hhead₂]; exact hi_adj.symm)
  have hhead_cyc : (l₁ ++ l₂).head hcyc.nonempty = p[0]'(by omega) := by
    rw [List.head_append_of_ne_nil h₁.nonempty, List.head_eq_getElem]; simp [l₁]
  have hlast_cyc : (l₁ ++ l₂).getLast hcyc.nonempty = p[j] := by
    rw [List.getLast_append_of_ne_nil _ h₂.nonempty, List.getLast_reverse, List.head_eq_getElem]
    simp
  have hclose : G.Adj ((l₁ ++ l₂).getLast hcyc.nonempty) ((l₁ ++ l₂).head hcyc.nonempty) := by
    rw [hlast_cyc, hhead_cyc]; exact hj_adj.symm
  have hlen_cyc : (l₁ ++ l₂).length = (i + 1) + (m - j + 1) := by simp [l₁, l₂]; omega
  let I : Finset ℕ := Finset.Ico 0 i ∪ Finset.Ico j m
  let A : Finset ℕ := I.filter (fun r => ∃ hr : r + 1 < p.length, G.Adj (p[0]'(by omega)) p[r + 1])
  let B : Finset ℕ := I.filter (fun r => ∃ hr : r < p.length, G.Adj (p[m]'(by omega)) p[r])
  have hA_card : N₀.card - 1 ≤ A.card := by
    have hsub : N₀.erase j ⊆ A.image (· + 1) := by
      intro s hs
      rw [Finset.mem_erase] at hs
      obtain ⟨hsj, hsN⟩ := hs
      have hsf := Finset.mem_filter.mp (hN₀_def ▸ hsN)
      have hs_lt : s < p.length := Finset.mem_range.mp hsf.1
      have hs0 : 0 < s := by
        by_contra h0
        have hs_eq : s = 0 := by omega
        subst hs_eq
        exact hsf.2.2.ne rfl
      have hsm : s < m := by
        by_contra hge
        have hs_eq : s = m := by omega
        subst hs_eq
        exact h0m_nadj hsf.2.2
      have hnotmid := hno0_mid s hsN
      rw [Finset.mem_image]
      refine ⟨s - 1, Finset.mem_filter.mpr ⟨?_, by omega,
        by simpa [show s - 1 + 1 = s by omega] using hsf.2.2⟩, by omega⟩
      rw [Finset.mem_union, Finset.mem_Ico, Finset.mem_Ico]; omega
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hij_mem.1.2] at h1
    exact le_trans h1 Finset.card_image_le
  have hB_card : Nₘ.card - 1 ≤ B.card := by
    have hsub : Nₘ.erase i ⊆ B := by
      intro r hr
      rw [Finset.mem_erase] at hr
      obtain ⟨hri, hrN⟩ := hr
      have hrf := Finset.mem_filter.mp (hNₘ_def ▸ hrN)
      have hr_lt : r < p.length := Finset.mem_range.mp hrf.1
      have hrm : r < m := by
        by_contra hge
        have hr_eq : r = m := by omega
        subst hr_eq
        exact hrf.2.2.ne rfl
      have hnotmid := hnom_mid r hrN
      refine Finset.mem_filter.mpr ⟨?_, hr_lt, hrf.2.2⟩
      rw [Finset.mem_union, Finset.mem_Ico, Finset.mem_Ico]; omega
    have h1 := Finset.card_le_card hsub
    rwa [Finset.card_erase_of_mem hij_mem.1.1] at h1
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro r hrA hrB
    rw [Finset.mem_filter] at hrA hrB
    exact hno_cross r hrA.2.1 ⟨hrA.2.2, hrB.2.2⟩
  have hI_ge : A.card + B.card ≤ I.card := by
    rw [← Finset.card_union_of_disjoint hAB_disj]
    exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have hI_card : I.card = i + (m - j) := by
    rw [Finset.card_union_of_disjoint]
    · simp
    · rw [Finset.disjoint_left]; intro r hr₁ hr₂; rw [Finset.mem_Ico] at hr₁ hr₂; omega
  have hle_circ := le_circumference_of_list hcyc (by omega) hclose
  omega

/-- Dirac's Circumference Theorem (1952): every 2-connected graph `G` with
`G.circumference < Fintype.card V` satisfies `2 * G.minDegree ≤ G.circumference`. -/
private theorem dirac_two_connected_circumference {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsKConnected G 2) (hlt : G.circumference < Fintype.card V) :
    2 * G.minDegree ≤ G.circumference := by
  have hconn := isKConnected_one_connected (isKConnected_mono (by omega) hG)
  have hδ2 : 2 ≤ G.minDegree := isKConnected_two_minDegree hG
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by have := hG.1; omega)
  obtain ⟨v₀⟩ := hne
  obtain ⟨p, hp, _, hmax_s⟩ := exists_longest_simplePath_in (G := G) Set.univ
    ⟨[v₀], ⟨by simp, by simp, by simp⟩, by simp⟩
  have hmax : ∀ q : List V, IsSimplePath G q → q.length ≤ p.length :=
    fun q hq => hmax_s q hq (fun _ _ => trivial)
  have hsub0 : G.neighborFinset (p.head hp.nonempty) ⊆ p.toFinset.erase (p.head hp.nonempty) := by
    intro w hw
    rw [mem_neighborFinset] at hw
    exact Finset.mem_erase.mpr ⟨hw.ne.symm, List.mem_toFinset.mpr (longest_path_neighbors_head hp hmax hw)⟩
  have hlen_ge : G.minDegree + 1 ≤ p.length := by
    have hdeg0 : G.minDegree ≤ G.degree (p.head hp.nonempty) := G.minDegree_le_degree _
    have hcard := Finset.card_le_card hsub0
    rw [card_neighborFinset_eq_degree,
      Finset.card_erase_of_mem (List.mem_toFinset.mpr (List.head_mem _)),
      List.toFinset_card_of_nodup hp.nodup] at hcard
    have := hp.length_pos
    omega
  have h3 : 3 ≤ p.length := by omega
  set m := p.length - 1
  have hm_eq : m + 1 = p.length := by omega
  have hp0 : p.head hp.nonempty = p[0]'(by omega) := List.head_eq_getElem _
  have hpm : p.getLast hp.nonempty = p[m]'(by omega) := List.getLast_eq_getElem _
  have hno_cross : ∀ (i : ℕ) (hi : i + 1 < p.length),
      ¬ (G.Adj (p[0]'(by omega)) p[i + 1] ∧ G.Adj (p[m]'(by omega)) (p[i]'(by omega))) := by
    intro i hi ⟨ha, hb⟩
    have hfull := posa_crossover_hamiltonian hconn hp hmax h3 hi ha hb
    omega
  have h0m_nadj : ¬ G.Adj (p[0]'(by omega)) (p[m]'(by omega)) := fun hadj =>
    hno_cross 0 (by omega) ⟨hp.adj_getElem (i := 0) (by omega), hadj.symm⟩
  let N₀ : Finset ℕ := (Finset.range p.length).filter (fun i =>
    ∃ hi : i < p.length, G.Adj (p[0]'(by omega)) p[i])
  let Nₘ : Finset ℕ := (Finset.range p.length).filter (fun i =>
    ∃ hi : i < p.length, G.Adj (p[m]'(by omega)) p[i])
  have hN₀_card : G.minDegree ≤ N₀.card := by
    have hsub : G.neighborFinset (p[0]'(by omega)) ⊆
        N₀.image (fun i => if hi : i < p.length then p[i] else p[0]'(by omega)) := by
      intro w hw
      rw [mem_neighborFinset] at hw
      obtain ⟨j, hj, hjp⟩ := List.getElem_of_mem (longest_path_neighbors_head hp hmax (by rw [hp0]; exact hw))
      rw [Finset.mem_image]
      refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hj, by rwa [hjp]⟩, ?_⟩
      simp [hj, hjp]
    have h1 := Finset.card_le_card hsub
    rw [card_neighborFinset_eq_degree] at h1
    exact le_trans (G.minDegree_le_degree _) (le_trans h1 Finset.card_image_le)
  have hNₘ_card : G.minDegree ≤ Nₘ.card := by
    have hsub : G.neighborFinset (p[m]'(by omega)) ⊆
        Nₘ.image (fun i => if hi : i < p.length then p[i] else p[0]'(by omega)) := by
      intro w hw
      rw [mem_neighborFinset] at hw
      obtain ⟨j, hj, hjp⟩ := List.getElem_of_mem (longest_path_neighbors_last hp hmax (by rw [hpm]; exact hw))
      rw [Finset.mem_image]
      refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hj, by rwa [hjp]⟩, ?_⟩
      simp [hj, hjp]
    have h1 := Finset.card_le_card hsub
    rw [card_neighborFinset_eq_degree] at h1
    exact le_trans (G.minDegree_le_degree _) (le_trans h1 Finset.card_image_le)
  have hN₀_ne : N₀.Nonempty := Finset.card_pos.mp (by omega)
  have hNₘ_ne : Nₘ.Nonempty := Finset.card_pos.mp (by omega)
  set k := N₀.max' hN₀_ne
  set l := Nₘ.min' hNₘ_ne
  have hk_mem := Finset.mem_filter.mp (Finset.max'_mem N₀ hN₀_ne)
  have hl_mem := Finset.mem_filter.mp (Finset.min'_mem Nₘ hNₘ_ne)
  have hk_lt : k < p.length := Finset.mem_range.mp hk_mem.1
  have hl_lt : l < p.length := Finset.mem_range.mp hl_mem.1
  have hk_adj : G.Adj (p[0]'(by omega)) p[k] := hk_mem.2.2
  have hl_adj : G.Adj (p[m]'(by omega)) p[l] := hl_mem.2.2
  have hk_pos : 0 < k := by
    by_contra h0
    have hk0 : p[0]'(by omega) = p[k] := by congr 1; omega
    exact hk_adj.ne hk0
  have hk_lt_m : k < m := by
    by_contra hge
    have hkm : p[k] = p[m]'(by omega) := by congr 1; omega
    exact h0m_nadj (hkm ▸ hk_adj)
  have hl_pos : 0 < l := by
    by_contra h0
    have hl0 : p[l] = p[0]'(by omega) := by congr 1; omega
    exact h0m_nadj (hl0 ▸ hl_adj).symm
  have hl_lt_m : l < m := by
    by_contra hge
    have hlm : p[m]'(by omega) = p[l] := by congr 1; omega
    exact hl_adj.ne hlm
  by_cases hlk : l < k
  · exact dirac_circumference_overlap hp h3 hm_eq hno_cross h0m_nadj N₀ Nₘ rfl rfl
      hN₀_card hNₘ_card hδ2 (Finset.max'_mem N₀ hN₀_ne) (Finset.min'_mem Nₘ hNₘ_ne) hlk
  · -- CASE 2: `k ≤ l`
    classical
    have hkl : k ≤ l := le_of_not_gt hlk
    have hex_chain : ∃ s : ℕ, ∃ L : List (PPath G p), IsValidChain k l L ∧ L.length = s := by
      obtain ⟨L, hL⟩ := exists_validChain hG hp hk_pos hkl (by omega)
      exact ⟨L.length, L, hL, rfl⟩
    obtain ⟨L, hLvalid, hLlen⟩ := Nat.find_spec hex_chain
    have hLmin : ∀ L' : List (PPath G p), IsValidChain k l L' → L.length ≤ L'.length := by
      intro L' hL'
      rw [hLlen]
      exact Nat.find_min' hex_chain ⟨L', hL', rfl⟩
    have hs_pos : 0 < L.length := List.length_pos_iff.mpr hLvalid.1
    have ha0_pos : 0 < L[0].a := minChain_a0_pos hp hmax hkl
      (fun i hi hadj => Finset.le_max' N₀ i
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hi, by rwa [← hp0]⟩))
      hLvalid hLmin
    have hbs_lt_m : (L[L.length - 1]'(by omega)).b < m := minChain_bs_lt_m hp hmax hkl
      (fun i hi hadj => Finset.min'_le Nₘ i
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hi, by rwa [← hpm]⟩))
      hLvalid hLmin
    have hk_le_a1 : ∀ (h2 : 1 < L.length), k ≤ L[1].a := fun h2 => minChain_k_le_a1 hLvalid hLmin h2
    have hbs2_le_l : ∀ (h2 : 1 < L.length), (L[L.length - 2]'(by omega)).b ≤ l :=
      fun h2 => minChain_bs2_le_l hLvalid hLmin h2
    have hbj_le_aj2 : ∀ (j : ℕ) (hj : j + 2 < L.length), (L[j]'(by omega)).b ≤ L[j + 2].a :=
      fun j hj => minChain_bj_le_aj2 hLvalid hLmin hj
    have hb_strict : ∀ (j : ℕ) (hj : j + 1 < L.length), (L[j]'(by omega)).b < L[j + 1].b := by
      intro j hj
      by_cases hlast2 : j + 2 < L.length
      · have h1 := hbj_le_aj2 j hlast2
        have h2 := hLvalid.2.2.2 (j + 1) hlast2
        have hidx : j + 1 + 1 = j + 2 := by omega
        simp only [hidx] at h2
        omega
      · have h1 := hbs2_le_l (by omega)
        have hlast_eq : (L.getLast hLvalid.1).b = L[j + 1].b := by
          simp only [List.getLast_eq_getElem]; congr 2; omega
        have h2 : (L[j]'(by omega)).b = (L[L.length - 2]'(by omega)).b := by congr 2; omega
        have := hLvalid.2.2.1; omega
    have ha_strict : ∀ (j : ℕ) (hj : j + 1 < L.length), (L[j]'(by omega)).a < L[j + 1].a := by
      intro j hj
      by_cases hj0 : j = 0
      · subst hj0
        have h1 := hk_le_a1 hj
        have h2 : (L.head hLvalid.1).a = L[0].a := by simp [List.head_eq_getElem]
        have := hLvalid.2.1
        simp only [Nat.zero_add]; omega
      · have h1 := hbj_le_aj2 (j - 1) (by omega)
        have h2 := hLvalid.2.2.2 (j - 1) (by omega)
        have hi1 : j - 1 + 1 = j := by omega
        have hi2 : j - 1 + 2 = j + 1 := by omega
        simp only [hi1] at h2; simp only [hi2] at h1; omega
    have ha_lt_of_lt : ∀ {i j : ℕ} (hi : i < L.length) (hj : j < L.length), i < j → L[i].a < L[j].a := by
      intro i j hi hj hij
      induction j with
      | zero => omega
      | succ j ih =>
        by_cases heq : i = j
        · subst heq; exact ha_strict i hj
        · exact lt_trans (ih (by omega) (by omega)) (ha_strict j hj)
    have hintern_disj : ∀ {i j : ℕ} (hi : i < L.length) (hj : j < L.length), i < j →
        ∀ z ∈ L[i].q, z ∈ L[j].q → z ∈ p :=
      fun hi hj hij z hzi hzj => minChain_intern_disj hp hLvalid hLmin ha_lt_of_lt hi hj hij hzi hzj
    -- Choose `x` and `y`
    set a₀ := L[0].a
    set bs := (L[L.length - 1]'(by omega)).b
    have ha0_lt_k : a₀ < k := by
      have : (L.head hLvalid.1).a = a₀ := by simp [List.head_eq_getElem, a₀]
      have := hLvalid.2.1; omega
    have hl_lt_bs : l < bs := by
      have : (L.getLast hLvalid.1).b = bs := by simp only [List.getLast_eq_getElem, bs]
      have := hLvalid.2.2.1; omega
    let Nx : Finset ℕ := N₀.filter (fun i => a₀ < i)
    have hNx_ne : Nx.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.max'_mem N₀ hN₀_ne, ha0_lt_k⟩⟩
    set x := Nx.min' hNx_ne
    have hx_mem := Finset.mem_filter.mp (Finset.min'_mem Nx hNx_ne)
    have ha0_lt_x : a₀ < x := hx_mem.2
    have hx_le_k : x ≤ k := Finset.le_max' N₀ x hx_mem.1
    have hx_adj : G.Adj (p[0]'(by omega)) (p[x]'(by omega)) := (Finset.mem_filter.mp hx_mem.1).2.2
    let Ny : Finset ℕ := Nₘ.filter (fun i => i < bs)
    have hNy_ne : Ny.Nonempty := ⟨l, Finset.mem_filter.mpr ⟨Finset.min'_mem Nₘ hNₘ_ne, hl_lt_bs⟩⟩
    set y := Ny.max' hNy_ne
    have hy_mem := Finset.mem_filter.mp (Finset.max'_mem Ny hNy_ne)
    have hy_lt_bs : y < bs := hy_mem.2
    have hl_le_y : l ≤ y := Finset.min'_le Nₘ y hy_mem.1
    have hy_adj : G.Adj (p[m]'(by omega)) (p[y]'(by omega)) := (Finset.mem_filter.mp hy_mem.1).2.2
    have hx_lt_b0 : x < L[0].b := by
      by_cases hs1 : L.length = 1
      · have : bs = L[0].b := by simp only [bs]; congr 2; omega
        omega
      · have h1 := hk_le_a1 (by omega)
        have h2 := hLvalid.2.2.2 0 (by omega)
        simp only [Nat.zero_add] at h2; omega
    -- Run vine induction up to `r = L.length - 1`
    have hvine : ∀ (r : ℕ) (hr : r < L.length),
        ∃ p_end : ℕ, VineState G p L a₀ x k r hr p_end ∧
          (r = 0 → p_end = x) ∧
          (∀ hr0 : 0 < r, p_end = (L[r - 1]'(by omega)).b) := by
      intro r
      induction r with
      | zero =>
        intro hr
        exact ⟨x, vine_base hp hr (by omega) (by omega) ha0_lt_x hx_lt_b0 hx_adj, fun _ => rfl, fun h => by omega⟩
      | succ r ih =>
        intro hr
        obtain ⟨p_end, hst, h0eq, hpos_eq⟩ := ih (by omega)
        have hpe_le_an : p_end ≤ L[r + 1].a := by
          by_cases hr0 : r = 0
          · rw [h0eq hr0]; subst hr0; exact le_trans hx_le_k (hk_le_a1 hr)
          · rw [hpos_eq (by omega)]
            have h1 := hbj_le_aj2 (r - 1) (by omega)
            have hidx : r - 1 + 2 = r + 1 := by omega
            simpa [hidx] using h1
        have hst' := vine_step hp hr hst hpe_le_an (hLvalid.2.2.2 r hr) (hb_strict r hr)
          (fun hr0 => ⟨h0eq hr0, by subst hr0; exact hk_le_a1 hr⟩) hintern_disj
        exact ⟨(L[r]'(by omega)).b, hst', fun h => by omega, fun _ => by simp⟩
    obtain ⟨p_last, hst_last, hp_last0, hp_last_pos⟩ := hvine (L.length - 1) (by omega)
    obtain ⟨P_prev, P_cur, hp1, hp2, h0, hpl, hh1, hh2, hl1, hl2, hdisj, hbd1, hbd2, _, hcov0, hcovk⟩ :=
      hst_last.ex
    have hpl_le_l : p_last ≤ l := by
      by_cases hs1 : L.length = 1
      · rw [hp_last0 (by omega)]; omega
      · rw [hp_last_pos (by omega)]
        have h1 := hbs2_le_l (by omega)
        have hidx : L.length - 1 - 1 = L.length - 2 := by omega
        simpa [hidx] using h1
    have hpl_le_y : p_last ≤ y := le_trans hpl_le_l hl_le_y
    -- Finish `P₁` and `P₂` to `p[m]`
    let sl_y := (p.drop p_last).take (y - p_last + 1)
    have hsl_y : IsSimplePath G sl_y := slice_isSimplePath hp hpl_le_y (by omega)
    have hjoin_y : P_prev.getLast hp1.nonempty = sl_y.head hsl_y.nonempty := by
      rw [slice_head hpl_le_y (by omega) hsl_y.nonempty]; exact hl1
    have hdisj_y : ∀ z ∈ P_prev, z ∈ sl_y → z = sl_y.head hsl_y.nonempty := by
      intro z hz1 hzs
      rw [slice_head hpl_le_y (by omega) hsl_y.nonempty]
      rw [mem_slice_iff hpl_le_y (by omega)] at hzs
      obtain ⟨t, ht1, _, ht, rfl⟩ := hzs
      have := hbd1 t ht hz1
      have ht_eq : t = p_last := by omega
      subst ht_eq; rfl
    let P₁_mid := P_prev ++ sl_y.tail
    have hp₁_mid : IsSimplePath G P₁_mid := hp1.append_at_shared hsl_y hjoin_y hdisj_y
    have hpm_not_mid : p[m]'(by omega) ∉ P₁_mid := by
      intro hmem
      rw [mem_append_tail_iff hp1.nonempty hsl_y.nonempty hjoin_y] at hmem
      rcases hmem with h1 | h2
      · have := hbd1 m (by omega) h1; omega
      · rw [mem_slice_iff hpl_le_y (by omega)] at h2
        obtain ⟨t, _, hty, ht, heq⟩ := h2
        have := hp.inj_getElem ht (by omega) heq; omega
    have hp₁_mid_last : P₁_mid.getLast hp₁_mid.nonempty = p[y]'(by omega) := by
      rw [append_tail_getLast hp1.nonempty hsl_y.nonempty hjoin_y,
        slice_getLast hpl_le_y (by omega) hsl_y.nonempty]
    let P₁ := P₁_mid ++ [p[m]'(by omega)]
    have hp₁ : IsSimplePath G P₁ :=
      hp₁_mid.concat hpm_not_mid (by rw [hp₁_mid_last]; exact hy_adj.symm)
    let sl_m := (p.drop bs).take (m - bs + 1)
    have hsl_m : IsSimplePath G sl_m := slice_isSimplePath hp (by omega) (by omega)
    have hjoin_m : P_cur.getLast hp2.nonempty = sl_m.head hsl_m.nonempty := by
      rw [slice_head (by omega) (by omega) hsl_m.nonempty]; exact hl2
    have hdisj_m : ∀ z ∈ P_cur, z ∈ sl_m → z = sl_m.head hsl_m.nonempty := by
      intro z hz2 hzs
      rw [slice_head (by omega) (by omega) hsl_m.nonempty]
      rw [mem_slice_iff (by omega) (by omega)] at hzs
      obtain ⟨t, ht1, _, ht, rfl⟩ := hzs
      rcases hbd2 t ht hz2 with hlt' | heq'
      · omega
      · have : t = bs := heq'; subst this; rfl
    let P₂ := P_cur ++ sl_m.tail
    have hp₂ : IsSimplePath G P₂ := hp2.append_at_shared hsl_m hjoin_m hdisj_m
    have hmem_P₁ : ∀ z, z ∈ P₁ ↔ z ∈ P_prev ∨ z ∈ sl_y ∨ z = p[m]'(by omega) := by
      intro z
      simp only [P₁, P₁_mid, List.mem_append, List.mem_singleton,
        mem_append_tail_iff hp1.nonempty hsl_y.nonempty hjoin_y, or_assoc]
    have hmem_P₂ : ∀ z, z ∈ P₂ ↔ z ∈ P_cur ∨ z ∈ sl_m :=
      fun _ => mem_append_tail_iff hp2.nonempty hsl_m.nonempty hjoin_m
    have hP₁₂_disj : ∀ z ∈ P₁, z ∈ P₂ → z = p[0]'(by omega) ∨ z = p[m]'(by omega) := by
      intro z hz1 hz2
      rw [hmem_P₁] at hz1; rw [hmem_P₂] at hz2
      rcases hz1 with h1 | h2 | rfl
      · rcases hz2 with h2a | h2b
        · exact Or.inl (hdisj z h1 h2a)
        · exfalso
          rw [mem_slice_iff (by omega) (by omega)] at h2b
          obtain ⟨t, ht1, _, ht, rfl⟩ := h2b
          have := hbd1 t ht h1; omega
      · rcases hz2 with h2a | h2b
        · exfalso
          rw [mem_slice_iff hpl_le_y (by omega)] at h2
          obtain ⟨t, ht1, ht2, ht, rfl⟩ := h2
          rcases hbd2 t ht h2a with hlt' | heq' <;> omega
        · exfalso
          rw [mem_slice_iff hpl_le_y (by omega)] at h2
          rw [mem_slice_iff (by omega) (by omega)] at h2b
          obtain ⟨t₁, _, ht₁2, ht₁, hget₁⟩ := h2
          obtain ⟨t₂, ht₂1, _, ht₂, hget₂⟩ := h2b
          have := hp.inj_getElem ht₁ ht₂ (hget₁.trans hget₂.symm); omega
      · exact Or.inr rfl
    have hP₁_head : P₁.head hp₁.nonempty = p[0]'(by omega) := by
      rw [List.head_append_of_ne_nil hp₁_mid.nonempty, append_tail_head hp1.nonempty]; exact hh1
    have hP₁_last : P₁.getLast hp₁.nonempty = p[m]'(by omega) := List.getLast_append_singleton P₁_mid
    have hP₂_head : P₂.head hp₂.nonempty = p[0]'(by omega) := by
      rw [append_tail_head hp2.nonempty]; exact hh2
    have hP₂_last : P₂.getLast hp₂.nonempty = p[m]'(by omega) := by
      rw [append_tail_getLast hp2.nonempty hsl_m.nonempty hjoin_m,
        slice_getLast (by omega) (by omega) hsl_m.nonempty]
    have h0ne_m : p[0]'(by omega) ≠ p[m]'(by omega) := fun heq => by
      have := hp.inj_getElem (by omega) (by omega) heq; omega
    have hP₁_ge3 : 3 ≤ P₁.length := by
      have hy_in_P₁ : p[y]'(by omega) ∈ P₁ := by
        rw [hmem_P₁]; right; left
        rw [mem_slice_iff hpl_le_y (by omega)]
        exact ⟨y, hpl_le_y, le_rfl, by omega, rfl⟩
      have hsub : ({p[0]'(by omega), p[y]'(by omega), p[m]'(by omega)} : Finset V) ⊆ P₁.toFinset := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [List.mem_toFinset]
        rcases hz with rfl | rfl | rfl
        · rw [← hP₁_head]; exact List.head_mem _
        · exact hy_in_P₁
        · rw [← hP₁_last]; exact List.getLast_mem _
      have hcard3 : ({p[0]'(by omega), p[y]'(by omega), p[m]'(by omega)} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair]
        · intro heq; have := hp.inj_getElem (by omega) (by omega) heq; omega
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun heq => by have := hp.inj_getElem (by omega) (by omega) heq; omega, h0ne_m⟩
      have hle := Finset.card_le_card hsub
      rw [hcard3, List.toFinset_card_of_nodup hp₁.nodup] at hle
      exact hle
    have hP₂_ge2 : 2 ≤ P₂.length := by
      by_contra hlt2
      have hlen1 : P₂.length = 1 := by have := hp₂.length_pos; omega
      have h1 : P₂.head hp₂.nonempty = P₂.getLast hp₂.nonempty := by
        rw [List.head_eq_getElem, List.getLast_eq_getElem]; congr 1; omega
      exact h0ne_m (hP₂_head.symm.trans (h1.trans hP₂_last))
    obtain ⟨cyc, hcyc, hcyc3, hclose, hmem_cyc⟩ :=
      cycle_of_two_disjoint_paths hp₁ hp₂ h0ne_m hP₁_head hP₁_last hP₂_head hP₂_last
        hP₁₂_disj (by omega)
    let S₀ : Finset V := insert (p[0]'(by omega)) (G.neighborFinset (p[0]'(by omega)))
    let Sₘ : Finset V := insert (p[m]'(by omega)) (G.neighborFinset (p[m]'(by omega)))
    have hS₀_sub : S₀ ⊆ cyc.toFinset := by
      intro z hz
      rw [List.mem_toFinset, hmem_cyc]
      simp only [S₀, Finset.mem_insert, mem_neighborFinset] at hz
      rcases hz with rfl | hadj
      · left; rw [← hP₁_head]; exact List.head_mem _
      · obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem (longest_path_neighbors_head hp hmax (by rw [hp0]; exact hadj))
        have ht_in_N₀ : t ∈ N₀ := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, ht, hadj⟩
        have ht_le_k : t ≤ k := Finset.le_max' N₀ t ht_in_N₀
        by_cases hta0 : t ≤ a₀
        · rcases hcov0 t ht hta0 with h1 | h2
          · left; rw [hmem_P₁]; exact Or.inl h1
          · right; rw [hmem_P₂]; exact Or.inl h2
        · have hx_le_t : x ≤ t := Finset.min'_le Nx t (Finset.mem_filter.mpr ⟨ht_in_N₀, by omega⟩)
          by_cases hs1 : L.length = 1
          · left; rw [hmem_P₁]; right; left
            rw [mem_slice_iff hpl_le_y (by omega)]
            have := hp_last0 (by omega)
            exact ⟨t, by omega, by omega, ht, rfl⟩
          · rcases hcovk (by omega) t ht hx_le_t ht_le_k with h1 | h2
            · left; rw [hmem_P₁]; exact Or.inl h1
            · right; rw [hmem_P₂]; exact Or.inl h2
    have hSₘ_sub : Sₘ ⊆ cyc.toFinset := by
      intro z hz
      rw [List.mem_toFinset, hmem_cyc]
      simp only [Sₘ, Finset.mem_insert, mem_neighborFinset] at hz
      rcases hz with rfl | hadj
      · left; rw [← hP₁_last]; exact List.getLast_mem _
      · obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem (longest_path_neighbors_last hp hmax (by rw [hpm]; exact hadj))
        have ht_in_Nₘ : t ∈ Nₘ := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, ht, hadj⟩
        have hl_le_t : l ≤ t := Finset.min'_le Nₘ t ht_in_Nₘ
        by_cases htbs : bs ≤ t
        · right; rw [hmem_P₂]; right
          rw [mem_slice_iff (by omega) (by omega)]
          exact ⟨t, htbs, by omega, ht, rfl⟩
        · have ht_le_y : t ≤ y := Finset.le_max' Ny t (Finset.mem_filter.mpr ⟨ht_in_Nₘ, by omega⟩)
          left; rw [hmem_P₁]; right; left
          rw [mem_slice_iff hpl_le_y (by omega)]
          exact ⟨t, by omega, ht_le_y, ht, rfl⟩
    have hinter_le1 : (S₀ ∩ Sₘ).card ≤ 1 := by
      have hsub : S₀ ∩ Sₘ ⊆ {p[k]} := by
        intro z hz
        rw [Finset.mem_inter] at hz; rw [Finset.mem_singleton]
        have h1 : ∃ t₁, ∃ ht₁ : t₁ < p.length, t₁ ≤ k ∧ p[t₁] = z := by
          simp only [S₀, Finset.mem_insert, mem_neighborFinset] at hz
          rcases hz.1 with rfl | hadj
          · exact ⟨0, by omega, Nat.zero_le _, rfl⟩
          · obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem (longest_path_neighbors_head hp hmax (by rw [hp0]; exact hadj))
            exact ⟨t, ht, Finset.le_max' N₀ t (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, ht, hadj⟩), rfl⟩
        have h2 : ∃ t₂, ∃ ht₂ : t₂ < p.length, l ≤ t₂ ∧ p[t₂] = z := by
          simp only [Sₘ, Finset.mem_insert, mem_neighborFinset] at hz
          rcases hz.2 with rfl | hadj
          · exact ⟨m, by omega, by omega, rfl⟩
          · obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem (longest_path_neighbors_last hp hmax (by rw [hpm]; exact hadj))
            exact ⟨t, ht, Finset.min'_le Nₘ t (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, ht, hadj⟩), rfl⟩
        obtain ⟨t₁, ht₁, htk, rfl⟩ := h1
        obtain ⟨t₂, ht₂, hlt₂, hget₂⟩ := h2
        have heq := hp.inj_getElem ht₁ ht₂ hget₂.symm
        have : t₁ = k := by omega
        subst this; rfl
      exact le_trans (Finset.card_le_card hsub) (by simp)
    have hS₀_card : G.minDegree + 1 ≤ S₀.card := by
      rw [Finset.card_insert_of_notMem (notMem_neighborFinset_self G _), card_neighborFinset_eq_degree]
      have := G.minDegree_le_degree (p[0]'(by omega)); omega
    have hSₘ_card : G.minDegree + 1 ≤ Sₘ.card := by
      rw [Finset.card_insert_of_notMem (notMem_neighborFinset_self G _), card_neighborFinset_eq_degree]
      have := G.minDegree_le_degree (p[m]'(by omega)); omega
    have hunion_le : (S₀ ∪ Sₘ).card ≤ cyc.length := by
      have h1 := Finset.card_le_card (Finset.union_subset hS₀_sub hSₘ_sub)
      rwa [List.toFinset_card_of_nodup hcyc.nodup] at h1
    have hsum_card := Finset.card_union_add_card_inter S₀ Sₘ
    have hle_circ := le_circumference_of_list hcyc hcyc3 hclose
    omega

/-! ### Section 4: Cycle surgery, cyclic gaps, and Nash-Williams's theorem (`variants.two`) -/

omit [Fintype V] [DecidableEq V] in
private lemma cycle_to_list {G : SimpleGraph V} {a : V} (C : G.Walk a a) (hC : C.IsCycle) :
    ∃ (c : List V) (hc : IsSimplePath G c),
      c.length = C.length ∧
      3 ≤ c.length ∧
      G.Adj (c.getLast hc.nonempty) (c.head hc.nonempty) ∧
      ∀ v : V, v ∈ c ↔ v ∈ C.support := by
  let c := C.support.dropLast
  have h3 : 3 ≤ C.length := hC.three_le_length
  have hlen : c.length = C.length := by
    simp [c, Walk.length_support]
  have hnd : c.Nodup := hC.nodup_dropLast_support
  have hch : c.IsChain G.Adj := by
    rw [show c = C.support.take (C.support.length - 1) from List.dropLast_eq_take]
    exact C.isChain_adj_support.take _
  have hne : c ≠ [] := by
    intro h
    have h0 : c.length = 0 := by simp [h]
    omega
  have hc : IsSimplePath G c := ⟨hnd, hch, hne⟩
  have hhead : c.head hc.nonempty = a := by
    rw [List.head_eq_getElem]
    simp only [c, List.dropLast_eq_take, List.getElem_take]
    rw [← List.head_eq_getElem (Walk.support_ne_nil C)]
    exact Walk.head_support C
  have hclose : G.Adj (c.getLast hc.nonempty) (c.head hc.nonempty) := by
    rw [hhead, List.getLast_eq_getElem]
    simp only [c, List.dropLast_eq_take, List.getElem_take]
    have hlast_sup : C.support[C.length]'(by rw [Walk.length_support]; omega) = a := by
      have h1 := List.getLast_eq_getElem (Walk.support_ne_nil C)
      rw [Walk.getLast_support] at h1
      simp
    have hadj := (List.isChain_iff_getElem.mp C.isChain_adj_support) (C.length - 1)
      (by rw [Walk.length_support]; omega)
    have hidx1 : (C.support.take (C.support.length - 1)).length - 1 = C.length - 1 := by
      rw [List.length_take, Walk.length_support]; omega
    have hidx2 : C.length - 1 + 1 = C.length := by omega
    have hget : C.support[(C.support.take (C.support.length - 1)).length - 1]'(by
        rw [List.length_take, Walk.length_support]; omega) =
        C.support[C.length - 1]'(by rw [Walk.length_support]; omega) := by
      congr 1
    rw [hget]
    simpa [hidx2, hlast_sup] using hadj
  have hmem : ∀ v : V, v ∈ c ↔ v ∈ C.support := by
    intro v
    have heq : C.support = c ++ [a] := by
      have := List.dropLast_append_getLast (Walk.support_ne_nil C)
      rw [Walk.getLast_support] at this
      exact this.symm
    constructor
    · intro hv; rw [heq]; exact List.mem_append_left _ hv
    · intro hv
      rw [heq, List.mem_append, List.mem_singleton] at hv
      rcases hv with h | rfl
      · exact h
      · rw [← hhead]; exact List.head_mem hc.nonempty
  exact ⟨c, hc, hlen, by omega, hclose, hmem⟩

/-- Cycle surgery: if `c` is a longest cycle of length `L = G.circumference` and `q` is a
simple path completely outside `c` whose endpoints are adjacent to distinct `c[i]` and `c[j]`,
then the cyclic forward distance from `i` to `j` along `c` is at least `q.length + 1`. -/
private lemma cycle_surgery_gap {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : List V} (hc : IsSimplePath G c) (hc3 : 3 ≤ c.length)
    (hclose : G.Adj (c.getLast hc.nonempty) (c.head hc.nonempty))
    (hlong : c.length = G.circumference)
    {q : List V} (hq : IsSimplePath G q) (hq_off : ∀ w ∈ q, w ∉ c)
    {i j : Fin c.length} (hij : i ≠ j)
    (hadj_i : G.Adj (q.head hq.nonempty) c[i.val])
    (hadj_j : G.Adj (q.getLast hq.nonempty) c[j.val]) :
    q.length + 1 ≤ if i.val < j.val then j.val - i.val else c.length + j.val - i.val := by
  let g := if i.val < j.val then j.val - i.val else c.length + j.val - i.val
  have hg_pos : 1 ≤ g := by
    dsimp only [g]
    split_ifs with hlt
    · omega
    · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      omega
  have hg_lt : g < c.length := by
    dsimp only [g]
    split_ifs with hlt <;> omega
  by_contra hlt_q
  have hg_le_q : g ≤ q.length := by
    dsimp only [g] at hlt_q ⊢; omega
  -- Build the long complementary arc from `j` forward to `i` (length `c.length - g + 1`)
  let arc : List V := (List.range (c.length - g + 1)).map
    (fun t => c[(j.val + t) % c.length]'(Nat.mod_lt _ (by omega)))
  have harc_len : arc.length = c.length - g + 1 := by simp [arc]
  have harc_get : ∀ (t : ℕ) (ht : t < arc.length),
      arc[t] = c[(j.val + t) % c.length]'(Nat.mod_lt _ (by omega)) := by
    intro t ht
    simp only [arc, List.getElem_map, List.getElem_range]
  have harc_nd : arc.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ heq
    simp only [harc_get t₁ ht₁, harc_get t₂ ht₂] at heq
    have hmod : (j.val + t₁) % c.length = (j.val + t₂) % c.length :=
      hc.inj_getElem (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) heq
    ext
    dsimp only
    have ht1_le : t₁ ≤ c.length - g := by omega
    have ht2_le : t₂ ≤ c.length - g := by omega
    have hmod1 : (j.val + t₁) % c.length =
        if j.val + t₁ < c.length then j.val + t₁ else j.val + t₁ - c.length := by
      split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · have h1 : (j.val + t₁) % c.length = (c.length + (j.val + t₁ - c.length)) % c.length := by
          congr 1; omega
        rw [h1, Nat.add_mod_left]
        exact Nat.mod_eq_of_lt (by omega)
    have hmod2 : (j.val + t₂) % c.length =
        if j.val + t₂ < c.length then j.val + t₂ else j.val + t₂ - c.length := by
      split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · have h2 : (j.val + t₂) % c.length = (c.length + (j.val + t₂ - c.length)) % c.length := by
          congr 1; omega
        rw [h2, Nat.add_mod_left]
        exact Nat.mod_eq_of_lt (by omega)
    rw [hmod1, hmod2] at hmod
    split_ifs at hmod <;> omega
  have harc_chain : arc.IsChain G.Adj := by
    rw [List.isChain_iff_getElem]
    intro t ht
    rw [harc_get t (by omega), harc_get (t + 1) ht]
    set a := (j.val + t) % c.length
    have ha_lt : a < c.length := Nat.mod_lt _ (by omega)
    have hnext : (j.val + (t + 1)) % c.length = (a + 1) % c.length := by
      rw [show j.val + (t + 1) = (j.val + t) + 1 by omega]
      simp [a, Nat.add_mod]
    simp only [hnext]
    by_cases ha1 : a + 1 < c.length
    · simp only [Nat.mod_eq_of_lt ha1]
      exact hc.adj_getElem ha1
    · have halast : a = c.length - 1 := by omega
      have hmod0 : (a + 1) % c.length = 0 := by
        rw [show a + 1 = c.length by omega, Nat.mod_self]
      simp only [hmod0]
      have h1 : c[a] = c.getLast hc.nonempty := by rw [List.getLast_eq_getElem]; congr 1
      have h2 : c[0]'(by omega) = c.head hc.nonempty := by rw [List.head_eq_getElem]
      rw [h1, h2]
      exact hclose
  have harc_ne : arc ≠ [] := by
    intro h; have h0 : arc.length = 0 := by simp [h]
    omega
  have harc : IsSimplePath G arc := ⟨harc_nd, harc_chain, harc_ne⟩
  have harc_head : arc.head harc.nonempty = c[j.val] := by
    rw [List.head_eq_getElem, harc_get 0 (by omega)]
    simp [Nat.mod_eq_of_lt j.isLt]
  have harc_last : arc.getLast harc.nonempty = c[i.val] := by
    rw [List.getLast_eq_getElem, harc_get (arc.length - 1) (by omega)]
    have hmod_i : (j.val + (arc.length - 1)) % c.length = i.val := by
      have hlen1 : arc.length - 1 = c.length - g := by omega
      rw [hlen1]
      dsimp only [g]
      split_ifs with hlt
      · rw [show j.val + (c.length - (j.val - i.val)) = c.length + i.val by omega, Nat.add_mod_left]
        exact Nat.mod_eq_of_lt i.isLt
      · rw [show j.val + (c.length - (c.length + j.val - i.val)) = i.val by omega]
        exact Nat.mod_eq_of_lt i.isLt
    congr 1
  have harc_disj : arc.Disjoint q := by
    intro w hwa hwq
    obtain ⟨t, ht, hget⟩ := List.getElem_of_mem hwa
    rw [harc_get t ht] at hget
    exact hq_off w hwq (hget ▸ List.getElem_mem _)
  have hbig : IsSimplePath G (arc ++ q) :=
    harc.append_disjoint hq harc_disj (by rw [harc_last]; exact hadj_i.symm)
  have hbig_close : G.Adj ((arc ++ q).getLast hbig.nonempty) ((arc ++ q).head hbig.nonempty) := by
    rw [List.getLast_append_of_ne_nil _ hq.nonempty, List.head_append_of_ne_nil harc.nonempty,
      harc_head]
    exact hadj_j
  have hbig_len : (arc ++ q).length = c.length - g + 1 + q.length := by
    rw [List.length_append, harc_len]
  have h3 : 3 ≤ (arc ++ q).length := by have := hq.length_pos; omega
  have hle_circ := le_circumference_of_list hbig h3 hbig_close
  omega

/-- On `Fin s` (`s ≥ 1`), any nonempty proper subset `S` has an element whose cyclic
successor is outside `S`. -/
private lemma cyclic_escape {s : ℕ} (hs : 0 < s) (S : Finset (Fin s))
    (hne : S.Nonempty) (hproper : S ≠ Finset.univ) :
    ∃ i ∈ S, (⟨(i.val + 1) % s, Nat.mod_lt _ hs⟩ : Fin s) ∉ S := by
  by_contra h
  push Not at h
  obtain ⟨i₀, hi₀⟩ := hne
  have hwalk : ∀ t : ℕ, (⟨(i₀.val + t) % s, Nat.mod_lt _ hs⟩ : Fin s) ∈ S := by
    intro t
    induction t with
    | zero =>
      have : (⟨(i₀.val + 0) % s, Nat.mod_lt _ hs⟩ : Fin s) = i₀ := by
        ext; simp [Nat.mod_eq_of_lt i₀.isLt]
      rwa [this]
    | succ t ih =>
      have hstep := h _ ih
      have heq : (⟨(((i₀.val + t) % s) + 1) % s, Nat.mod_lt _ hs⟩ : Fin s) =
          ⟨(i₀.val + (t + 1)) % s, Nat.mod_lt _ hs⟩ := by
        ext
        rw [show i₀.val + (t + 1) = (i₀.val + t) + 1 by omega]
        simp [Nat.add_mod]
      rwa [heq] at hstep
  apply hproper
  rw [Finset.eq_univ_iff_forall]
  intro j
  have hmem := hwalk (s + j.val - i₀.val)
  have heq : (⟨(i₀.val + (s + j.val - i₀.val)) % s, Nat.mod_lt _ hs⟩ : Fin s) = j := by
    ext
    dsimp only
    have h1 : i₀.val + (s + j.val - i₀.val) = s + j.val := by omega
    rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt j.isLt]
  rwa [heq] at hmem

/-- Telescoping sum of cyclic gaps of a strictly increasing sequence in `Fin L`. -/
private lemma sum_cyclic_gaps {L s : ℕ} (hs : 2 ≤ s) (x : Fin s ↪o Fin L) :
    (∑ i : Fin s,
      if (x i).val < (x ⟨(i.val + 1) % s, Nat.mod_lt _ (by omega)⟩).val
      then (x ⟨(i.val + 1) % s, Nat.mod_lt _ (by omega)⟩).val - (x i).val
      else L + (x ⟨(i.val + 1) % s, Nat.mod_lt _ (by omega)⟩).val - (x i).val) = L := by
  have hL : 0 < L := by have := (x ⟨0, by omega⟩).isLt; omega
  have htelesc : ∀ (k : ℕ) (hk : k < s),
      (∑ i ∈ Finset.range k,
        if hi : i + 1 < s then (x ⟨i + 1, hi⟩).val - (x ⟨i, by omega⟩).val else 0) =
      (x ⟨k, hk⟩).val - (x ⟨0, by omega⟩).val := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [Finset.sum_range_succ, ih (by omega)]
      simp only [hk, ↓reduceDIte]
      have h0k : (x ⟨0, by omega⟩).val ≤ (x ⟨k, by omega⟩).val := by
        have hle : (⟨0, by omega⟩ : Fin s) ≤ ⟨k, by omega⟩ := Fin.mk_le_mk.mpr (Nat.zero_le k)
        exact Fin.mk_le_mk.mp (x.monotone hle)
      have hkk1 : (x ⟨k, by omega⟩).val ≤ (x ⟨k + 1, hk⟩).val := by
        have hle : (⟨k, by omega⟩ : Fin s) ≤ ⟨k + 1, hk⟩ := Fin.mk_le_mk.mpr (Nat.le_succ k)
        exact Fin.mk_le_mk.mp (x.monotone hle)
      omega
  let F : ℕ → ℕ := fun j =>
    if hj : j < s then
      if (x ⟨j, hj⟩).val < (x ⟨(j + 1) % s, Nat.mod_lt _ (by omega)⟩).val
      then (x ⟨(j + 1) % s, Nat.mod_lt _ (by omega)⟩).val - (x ⟨j, hj⟩).val
      else L + (x ⟨(j + 1) % s, Nat.mod_lt _ (by omega)⟩).val - (x ⟨j, hj⟩).val
    else 0
  have hsum_range :
      (∑ i : Fin s,
        if (x i).val < (x ⟨(i.val + 1) % s, Nat.mod_lt _ (by omega)⟩).val
        then (x ⟨(i.val + 1) % s, Nat.mod_lt _ (by omega)⟩).val - (x i).val
        else L + (x ⟨(i.val + 1) % s, Nat.mod_lt _ (by omega)⟩).val - (x i).val) =
      ∑ j ∈ Finset.range s, F j := by
    rw [← Fin.sum_univ_eq_sum_range F]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [F, i.isLt, ↓reduceDIte, Fin.eta]
  rw [hsum_range]
  have hrange : Finset.range s = Finset.range ((s - 1) + 1) := by congr 1; omega
  rw [hrange, Finset.sum_range_succ]
  have hfirst : (∑ j ∈ Finset.range (s - 1), F j) =
      (x ⟨s - 1, by omega⟩).val - (x ⟨0, by omega⟩).val := by
    rw [← htelesc (s - 1) (by omega)]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hj1 : j + 1 < s := by omega
    have hjl : j < s := by omega
    dsimp only [F]
    simp only [hjl, hj1, ↓reduceDIte]
    have hmod : (⟨(j + 1) % s, Nat.mod_lt _ (by omega)⟩ : Fin s) = ⟨j + 1, hj1⟩ := by
      ext; exact Nat.mod_eq_of_lt hj1
    rw [hmod]
    have hlt : (x ⟨j, hjl⟩).val < (x ⟨j + 1, hj1⟩).val := by
      have : (⟨j, hjl⟩ : Fin s) < ⟨j + 1, hj1⟩ := Fin.mk_lt_mk.mpr (by omega)
      exact Fin.mk_lt_mk.mp (x.strictMono this)
    simp only [hlt, ↓reduceIte]
  rw [hfirst]
  have hs1_lt : s - 1 < s := by omega
  dsimp only [F]
  simp only [hs1_lt, ↓reduceDIte]
  have hmod0 : (⟨(s - 1 + 1) % s, Nat.mod_lt _ (by omega)⟩ : Fin s) = ⟨0, by omega⟩ := by
    ext; dsimp only; rw [show s - 1 + 1 = s by omega, Nat.mod_self]
  rw [hmod0]
  have h0lt : (x ⟨0, by omega⟩).val < (x ⟨s - 1, hs1_lt⟩).val := by
    have : (⟨0, by omega⟩ : Fin s) < ⟨s - 1, hs1_lt⟩ := Fin.mk_lt_mk.mpr (by omega)
    exact Fin.mk_lt_mk.mp (x.strictMono this)
  have hnotlt : ¬ (x ⟨s - 1, hs1_lt⟩).val < (x ⟨0, by omega⟩).val := by omega
  simp only [hnotlt, ↓reduceIte]
  have hlast_lt : (x ⟨s - 1, hs1_lt⟩).val < L := (x ⟨s - 1, hs1_lt⟩).isLt
  omega

/-- Pure arithmetic core of Nash-Williams's theorem (`k = 2`). -/
private lemma nash_williams_arith {L r d s t a' b' k_AB : ℕ}
    (hr : 1 ≤ r) (hd : 3 ≤ d)
    (hL_le : L ≤ 3 * d + 2 * r - 3) (hL_ge : 2 * s + r * k_AB ≤ L)
    (hA : d ≤ t + a') (hB : d ≤ t + b') (hs : t + a' + b' = s)
    (hk0 : t ≤ k_AB) (hkA : 0 < a' → t + 1 ≤ k_AB)
    (hkB : 0 < b' → t + 1 ≤ k_AB) (hkAB : 0 < a' → 0 < b' → t + 2 ≤ k_AB) : False := by
  have hL' : L + 3 ≤ 3 * d + 2 * r := by omega
  by_cases ha : a' = 0
  · by_cases hb : b' = 0
    · nlinarith
    · have hb1 : 1 ≤ b' := by omega
      have := hkB (by omega)
      nlinarith
  · by_cases hb : b' = 0
    · have ha1 : 1 ≤ a' := by omega
      have := hkA (by omega)
      nlinarith
    · have ha1 : 1 ≤ a' := by omega
      have hb1 : 1 ≤ b' := by omega
      have := hkAB (by omega) (by omega)
      by_cases htd : d ≤ t
      · nlinarith
      · by_cases hr1 : r = 1
        · nlinarith
        · have hr2 : 2 ≤ r := by omega
          nlinarith

/--
The case $k = 2$ is the theorem of Nash-Williams.
-/
theorem bondy_conjecture.variants.two {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsKConnected G 2) (hd : ((Fintype.card V : ℝ) + 2) / 3 ≤ G.minDegree)
    {a : V} (C : G.Walk a a) (hC : C.IsCycle) (hlong : C.length = G.circumference)
    (u v : offWalk C) (P : (G.induce (offWalk C)).Walk u v) (hP : P.IsPath) :
    P.support.length + 1 ≤ 2 := by
  by_contra hnot
  have hP_ge2 : 2 ≤ P.support.length := by omega
  -- Extract the longest cycle `C` as a circular list `c` of length `L = G.circumference`
  obtain ⟨c, hc, hc_len, hc3, hclose, hmem_c⟩ := cycle_to_list C hC
  set L := c.length
  have hL_eq : L = G.circumference := hc_len.trans hlong
  -- Since `u ∈ offWalk C`, `u ∉ c`, so `L < Fintype.card V`
  have hL_lt : G.circumference < Fintype.card V := by
    have hsub : c.toFinset ⊆ Finset.univ.erase u.val := by
      intro w hw
      rw [List.mem_toFinset] at hw
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      rintro rfl
      exact u.property ((hmem_c u.val).mp hw)
    have hcard := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hc.nodup, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ] at hcard
    have hpos : 0 < Fintype.card V := by have := hG.1; omega
    omega
  -- Apply Dirac's Circumference Theorem (`2 * δ ≤ L`)!
  have hdirac : 2 * G.minDegree ≤ L := by
    rw [hL_eq]; exact dirac_two_connected_circumference hG hL_lt
  have hd_nat : Fintype.card V + 2 ≤ 3 * G.minDegree := by
    have h1 : (Fintype.card V : ℝ) + 2 ≤ 3 * (G.minDegree : ℝ) := by linarith
    exact_mod_cast h1
  -- Lift `P` into a simple path in `offWalk C` of length `≥ 2`, then take a LONGEST path `Q` in `offWalk C`!
  let p_off : List V := P.support.map Subtype.val
  have hp_off : IsSimplePath G p_off := by
    refine ⟨hP.support_nodup.map Subtype.val_injective, ?_,
      fun h => Walk.support_ne_nil P (List.map_eq_nil_iff.mp h)⟩
    rw [List.isChain_iff_getElem]
    intro i hi
    simp only [p_off, List.length_map] at hi
    simp only [p_off, List.getElem_map]
    exact (List.isChain_iff_getElem.mp P.isChain_adj_support) i hi
  have hp_off_mem : ∀ w ∈ p_off, w ∈ offWalk C := by
    intro w hw
    rw [List.mem_map] at hw
    obtain ⟨⟨x, hx⟩, _, rfl⟩ := hw
    exact hx
  obtain ⟨Q, hQ, hQ_off, hQ_max⟩ := exists_longest_simplePath_in (G := G) (offWalk C)
    ⟨p_off, hp_off, hp_off_mem⟩
  have hQ_ge2 : 2 ≤ Q.length := by
    have := hQ_max p_off hp_off hp_off_mem
    have : p_off.length = P.support.length := List.length_map _
    omega
  set r := Q.length - 1
  have hr1 : 1 ≤ r := by omega
  have hQ_len : Q.length = r + 1 := by omega
  have hQ_off_c : ∀ w ∈ Q, w ∉ c := fun w hw hwc => hQ_off w hw ((hmem_c w).mp hwc)
  -- `L + (r + 1) ≤ Fintype.card V`, hence `r + 3 ≤ δ` and `L ≤ 3 * δ - r - 3`
  have hdisj_cQ : Disjoint c.toFinset Q.toFinset := by
    rw [Finset.disjoint_left]
    intro w hwc hwQ
    rw [List.mem_toFinset] at hwc hwQ
    exact hQ_off_c w hwQ hwc
  have hL_add_Q : L + (r + 1) ≤ Fintype.card V := by
    have h1 := Finset.card_le_univ (c.toFinset ∪ Q.toFinset)
    rw [Finset.card_union_of_disjoint hdisj_cQ, List.toFinset_card_of_nodup hc.nodup,
      List.toFinset_card_of_nodup hQ.nodup] at h1
    omega
  have hr_bd : r + 3 ≤ G.minDegree := by omega
  set d := G.minDegree - r
  have hd3 : 3 ≤ d := by omega
  -- Endpoints of `Q`
  set v₀ := Q.head hQ.nonempty
  set vᵣ := Q.getLast hQ.nonempty
  -- Every neighbor of `v₀` (and `vᵣ`) outside `c` lies in `Q` (by maximality of `Q` in `offWalk C`)!
  let A : Finset (Fin L) := Finset.univ.filter (fun i : Fin L => G.Adj v₀ c[i.val])
  let B : Finset (Fin L) := Finset.univ.filter (fun i : Fin L => G.Adj vᵣ c[i.val])
  have hA_ge : d ≤ A.card := by
    have hsub : G.neighborFinset v₀ ⊆ A.image (fun i : Fin L => c[i.val]) ∪ Q.toFinset.erase v₀ := by
      intro w hw
      rw [mem_neighborFinset] at hw
      rw [Finset.mem_union]
      by_cases hwc : w ∈ c
      · left
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hwc
        rw [Finset.mem_image]
        exact ⟨⟨j, hj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩
      · right
        refine Finset.mem_erase.mpr ⟨hw.ne.symm, List.mem_toFinset.mpr ?_⟩
        by_contra hwQ
        have hcons := hQ.cons hwQ hw.symm
        have hcons_off : ∀ z ∈ w :: Q, z ∈ offWalk C := by
          intro z hz
          rw [List.mem_cons] at hz
          rcases hz with hzw | hzQ
          · rw [hzw]; exact fun hsup => hwc ((hmem_c w).mpr hsup)
          · exact hQ_off z hzQ
        have := hQ_max (w :: Q) hcons hcons_off
        simp at this
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (A.image (fun i : Fin L => c[i.val])) (Q.toFinset.erase v₀)
    have h3 : (A.image (fun i : Fin L => c[i.val])).card ≤ A.card := Finset.card_image_le
    have h4 : (Q.toFinset.erase v₀).card = r := by
      rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr (List.head_mem hQ.nonempty)),
        List.toFinset_card_of_nodup hQ.nodup]
    rw [card_neighborFinset_eq_degree] at h1
    have hdeg := G.minDegree_le_degree v₀
    omega
  have hB_ge : d ≤ B.card := by
    have hsub : G.neighborFinset vᵣ ⊆ B.image (fun i : Fin L => c[i.val]) ∪ Q.toFinset.erase vᵣ := by
      intro w hw
      rw [mem_neighborFinset] at hw
      rw [Finset.mem_union]
      by_cases hwc : w ∈ c
      · left
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hwc
        rw [Finset.mem_image]
        exact ⟨⟨j, hj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩
      · right
        refine Finset.mem_erase.mpr ⟨hw.ne.symm, List.mem_toFinset.mpr ?_⟩
        by_contra hwQ
        have hcat := hQ.concat hwQ hw
        have hcat_off : ∀ z ∈ Q ++ [w], z ∈ offWalk C := by
          intro z hz
          rw [List.mem_append, List.mem_singleton] at hz
          rcases hz with hzQ | hzw
          · exact hQ_off z hzQ
          · rw [hzw]; exact fun hsup => hwc ((hmem_c w).mpr hsup)
        have := hQ_max (Q ++ [w]) hcat hcat_off
        simp at this
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (B.image (fun i : Fin L => c[i.val])) (Q.toFinset.erase vᵣ)
    have h3 : (B.image (fun i : Fin L => c[i.val])).card ≤ B.card := Finset.card_image_le
    have h4 : (Q.toFinset.erase vᵣ).card = r := by
      rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr (List.getLast_mem hQ.nonempty)),
        List.toFinset_card_of_nodup hQ.nodup]
    rw [card_neighborFinset_eq_degree] at h1
    have hdeg := G.minDegree_le_degree vᵣ
    omega
  -- Sort `X := A ∪ B` into strictly increasing order `x : Fin s ↪o Fin L`
  let X : Finset (Fin L) := A ∪ B
  set s := X.card
  have hs3 : 3 ≤ s := le_trans hd3 (le_trans hA_ge (Finset.card_le_card Finset.subset_union_left))
  let x : Fin s ↪o Fin L := X.orderEmbOfFin rfl
  have hx_mem : ∀ i : Fin s, x i ∈ A ∨ x i ∈ B := fun i =>
    Finset.mem_union.mp (Finset.orderEmbOfFin_mem X rfl i)
  let next : Fin s → Fin s := fun i => ⟨(i.val + 1) % s, Nat.mod_lt _ (by omega)⟩
  have hnext_ne : ∀ i : Fin s, x i ≠ x (next i) := by
    intro i heq
    have h1 : i = next i := x.injective heq
    have h2 : i.val = (i.val + 1) % s := congrArg Fin.val h1
    by_cases hlt : i.val + 1 < s
    · rw [Nat.mod_eq_of_lt hlt] at h2; omega
    · have : i.val + 1 = s := by omega
      rw [this, Nat.mod_self] at h2; omega
  let gap : Fin s → ℕ := fun i =>
    if (x i).val < (x (next i)).val
    then (x (next i)).val - (x i).val
    else L + (x (next i)).val - (x i).val
  have hsum_gap : ∑ i : Fin s, gap i = L := sum_cyclic_gaps (by omega) x
  -- Mixed arcs: one endpoint in `A`, the other in `B`
  let M : Finset (Fin s) := Finset.univ.filter (fun i : Fin s =>
    (x i ∈ A ∧ x (next i) ∈ B) ∨ (x i ∈ B ∧ x (next i) ∈ A))
  -- Lower bound on each gap via `cycle_surgery_gap`!
  have hgap_ge : ∀ i : Fin s, 2 + (if i ∈ M then r else 0) ≤ gap i := by
    intro i
    have hQrev : IsSimplePath G Q.reverse := hQ.reverse
    have hQrev_off : ∀ w ∈ Q.reverse, w ∉ c := fun w hw => hQ_off_c w (List.mem_reverse.mp hw)
    have hQrev_head : Q.reverse.head hQrev.nonempty = vᵣ := List.head_reverse hQrev.nonempty
    have hQrev_last : Q.reverse.getLast hQrev.nonempty = v₀ := List.getLast_reverse hQrev.nonempty
    by_cases hiM : i ∈ M
    · simp only [hiM, ↓reduceIte]
      rw [Finset.mem_filter] at hiM
      rcases hiM.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hadj1 : G.Adj (Q.head hQ.nonempty) c[(x i).val] := (Finset.mem_filter.mp h1).2
        have hadj2 : G.Adj (Q.getLast hQ.nonempty) c[(x (next i)).val] := (Finset.mem_filter.mp h2).2
        have hsurg := cycle_surgery_gap hc hc3 hclose hL_eq hQ hQ_off_c (hnext_ne i) hadj1 hadj2
        have hgap_eq : gap i = if (x i).val < (x (next i)).val
            then (x (next i)).val - (x i).val
            else c.length + (x (next i)).val - (x i).val := rfl
        rw [hgap_eq]; omega
      · have hadj1 : G.Adj (Q.reverse.head hQrev.nonempty) c[(x i).val] := by
          rw [hQrev_head]; exact (Finset.mem_filter.mp h1).2
        have hadj2 : G.Adj (Q.reverse.getLast hQrev.nonempty) c[(x (next i)).val] := by
          rw [hQrev_last]; exact (Finset.mem_filter.mp h2).2
        have hsurg := cycle_surgery_gap hc hc3 hclose hL_eq hQrev hQrev_off (hnext_ne i) hadj1 hadj2
        rw [List.length_reverse] at hsurg
        have hgap_eq : gap i = if (x i).val < (x (next i)).val
            then (x (next i)).val - (x i).val
            else c.length + (x (next i)).val - (x i).val := rfl
        rw [hgap_eq]; omega
    · simp only [hiM, ↓reduceIte, add_zero]
      rcases hx_mem i with h1 | h1 <;> rcases hx_mem (next i) with h2 | h2
      · have h1p : IsSimplePath G [v₀] := ⟨by simp, by simp, by simp⟩
        have h1off : ∀ w ∈ ([v₀] : List V), w ∉ c := by
          intro w hw; rw [List.mem_singleton] at hw; subst hw
          exact hQ_off_c v₀ (List.head_mem hQ.nonempty)
        have hsurg := cycle_surgery_gap hc hc3 hclose hL_eq h1p h1off (hnext_ne i)
          (by simpa using (Finset.mem_filter.mp h1).2)
          (by simpa using (Finset.mem_filter.mp h2).2)
        dsimp only [gap]; simpa using hsurg
      · exact (hiM (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨h1, h2⟩⟩)).elim
      · exact (hiM (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨h1, h2⟩⟩)).elim
      · have h1p : IsSimplePath G [vᵣ] := ⟨by simp, by simp, by simp⟩
        have h1off : ∀ w ∈ ([vᵣ] : List V), w ∉ c := by
          intro w hw; rw [List.mem_singleton] at hw; subst hw
          exact hQ_off_c vᵣ (List.getLast_mem hQ.nonempty)
        have hsurg := cycle_surgery_gap hc hc3 hclose hL_eq h1p h1off (hnext_ne i)
          (by simpa using (Finset.mem_filter.mp h1).2)
          (by simpa using (Finset.mem_filter.mp h2).2)
        dsimp only [gap]; simpa using hsurg
  -- Sum over `Fin s`: `2 * s + r * M.card ≤ L`
  have hL_ge : 2 * s + r * M.card ≤ L := by
    have h1 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin s))) (fun i _ => hgap_ge i)
    rw [hsum_gap, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_comm s 2, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
      smul_eq_mul, mul_comm M.card r] at h1
    exact h1
  -- Partition `Fin s` into `I_AB`, `I_A`, `I_B`
  let I_AB : Finset (Fin s) := Finset.univ.filter (fun i : Fin s => x i ∈ A ∧ x i ∈ B)
  let I_A : Finset (Fin s) := Finset.univ.filter (fun i : Fin s => x i ∈ A ∧ x i ∉ B)
  let I_B : Finset (Fin s) := Finset.univ.filter (fun i : Fin s => x i ∉ A ∧ x i ∈ B)
  set t := I_AB.card
  set a' := I_A.card
  set b' := I_B.card
  -- Relate `t, a', b'` to `|A|, |B|, s` via `x` bijection onto `X = A ∪ B`
  have hA_eq : t + a' = A.card := by
    have hdisj : Disjoint I_AB I_A := by
      rw [Finset.disjoint_left]; intro i h1 h2
      rw [Finset.mem_filter] at h1 h2; exact h2.2.2 h1.2.2
    have hunion : (I_AB ∪ I_A).image x = A := by
      ext y
      simp only [Finset.mem_image, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        I_AB, I_A]
      constructor
      · rintro ⟨i, ⟨hiA, _⟩ | ⟨hiA, _⟩, rfl⟩ <;> exact hiA
      · intro hyA
        have hyX : y ∈ X := Finset.mem_union_left B hyA
        have hrange := Finset.range_orderEmbOfFin X rfl
        have hy_range : y ∈ Set.range x := by rw [hrange]; exact hyX
        obtain ⟨i, rfl⟩ := hy_range
        exact ⟨i, by by_cases hiB : x i ∈ B; exact Or.inl ⟨hyA, hiB⟩; exact Or.inr ⟨hyA, hiB⟩, rfl⟩
    rw [← hunion, Finset.card_image_of_injective _ x.injective, Finset.card_union_of_disjoint hdisj]
  have hB_eq : t + b' = B.card := by
    have hdisj : Disjoint I_AB I_B := by
      rw [Finset.disjoint_left]; intro i h1 h2
      rw [Finset.mem_filter] at h1 h2; exact h2.2.1 h1.2.1
    have hunion : (I_AB ∪ I_B).image x = B := by
      ext y
      simp only [Finset.mem_image, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        I_AB, I_B]
      constructor
      · rintro ⟨i, ⟨_, hiB⟩ | ⟨_, hiB⟩, rfl⟩ <;> exact hiB
      · intro hyB
        have hyX : y ∈ X := Finset.mem_union_right A hyB
        have hrange := Finset.range_orderEmbOfFin X rfl
        have hy_range : y ∈ Set.range x := by rw [hrange]; exact hyX
        obtain ⟨i, rfl⟩ := hy_range
        exact ⟨i, by by_cases hiA : x i ∈ A; exact Or.inl ⟨hiA, hyB⟩; exact Or.inr ⟨hiA, hyB⟩, rfl⟩
    rw [← hunion, Finset.card_image_of_injective _ x.injective, Finset.card_union_of_disjoint hdisj]
  have hs_eq : t + a' + b' = s := by
    have hdisj1 : Disjoint I_AB I_A := by
      rw [Finset.disjoint_left]; intro i h1 h2
      rw [Finset.mem_filter] at h1 h2; exact h2.2.2 h1.2.2
    have hdisj2 : Disjoint (I_AB ∪ I_A) I_B := by
      rw [Finset.disjoint_left]; intro i h1 h2
      simp only [I_AB, I_A, I_B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rcases h1 with ⟨hA, _⟩ | ⟨hA, _⟩ <;> exact h2.1 hA
    have huniv : I_AB ∪ I_A ∪ I_B = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, I_AB, I_A, I_B]
      rcases hx_mem i with hA | hB
      · by_cases hB' : x i ∈ B
        · exact Or.inl (Or.inl ⟨hA, hB'⟩)
        · exact Or.inl (Or.inr ⟨hA, hB'⟩)
      · by_cases hA' : x i ∈ A
        · exact Or.inl (Or.inl ⟨hA', hB⟩)
        · exact Or.inr ⟨hA', hB⟩
    have hcard := congrArg Finset.card huniv
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
      Finset.card_univ, Fintype.card_fin] at hcard
    exact hcard
  -- Every vertex in `I_AB` lies in `M`!
  have hAB_sub : I_AB ⊆ M := by
    intro i hi
    rw [Finset.mem_filter] at hi ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases hx_mem (next i) with hA | hB
    · exact Or.inr ⟨hi.2.2, hA⟩
    · exact Or.inl ⟨hi.2.1, hB⟩
  -- Escape vertex from `I_A` (if `0 < a'`) and `I_B` (if `0 < b'`)
  have hIA_esc : 0 < a' → ∃ i ∈ I_A, i ∈ M := by
    intro ha'
    have hproper : I_A ≠ Finset.univ := by
      intro huniv; have := congrArg Finset.card huniv
      rw [Finset.card_univ, Fintype.card_fin] at this; omega
    obtain ⟨i, hiA, hnext_not⟩ := cyclic_escape (by omega) I_A (Finset.card_pos.mp ha') hproper
    refine ⟨i, hiA, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨(Finset.mem_filter.mp hiA).2.1, ?_⟩⟩⟩
    rcases hx_mem (next i) with hA' | hB'
    · by_contra hnotB
      exact hnext_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA', hnotB⟩)
    · exact hB'
  have hIB_esc : 0 < b' → ∃ i ∈ I_B, i ∈ M := by
    intro hb'
    have hproper : I_B ≠ Finset.univ := by
      intro huniv; have := congrArg Finset.card huniv
      rw [Finset.card_univ, Fintype.card_fin] at this; omega
    obtain ⟨i, hiB, hnext_not⟩ := cyclic_escape (by omega) I_B (Finset.card_pos.mp hb') hproper
    refine ⟨i, hiB, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨(Finset.mem_filter.mp hiB).2.2, ?_⟩⟩⟩
    rcases hx_mem (next i) with hA' | hB'
    · exact hA'
    · by_contra hnotA
      exact hnext_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnotA, hB'⟩)
  -- Final arithmetic contradiction via `nash_williams_arith`!
  have hL_le : L ≤ 3 * d + 2 * r - 3 := by omega
  have hA_le : d ≤ t + a' := by omega
  have hB_le : d ≤ t + b' := by omega
  refine nash_williams_arith hr1 hd3 hL_le hL_ge hA_le hB_le hs_eq (Finset.card_le_card hAB_sub) ?_ ?_ ?_
  · intro ha'
    obtain ⟨iA, hiA, hiAM⟩ := hIA_esc ha'
    have hiA_not : iA ∉ I_AB := fun h => (Finset.mem_filter.mp hiA).2.2 (Finset.mem_filter.mp h).2.2
    have h1 := Finset.card_le_card (Finset.insert_subset hiAM hAB_sub)
    rwa [Finset.card_insert_of_notMem hiA_not] at h1
  · intro hb'
    obtain ⟨iB, hiB, hiBM⟩ := hIB_esc hb'
    have hiB_not : iB ∉ I_AB := fun h => (Finset.mem_filter.mp hiB).2.1 (Finset.mem_filter.mp h).2.1
    have h1 := Finset.card_le_card (Finset.insert_subset hiBM hAB_sub)
    rwa [Finset.card_insert_of_notMem hiB_not] at h1
  · intro ha' hb'
    obtain ⟨iA, hiA, hiAM⟩ := hIA_esc ha'
    obtain ⟨iB, hiB, hiBM⟩ := hIB_esc hb'
    have hiA_not : iA ∉ I_AB := fun h => (Finset.mem_filter.mp hiA).2.2 (Finset.mem_filter.mp h).2.2
    have hiB_not : iB ∉ I_AB := fun h => (Finset.mem_filter.mp hiB).2.1 (Finset.mem_filter.mp h).2.1
    have hne_AB : iA ≠ iB := fun heq =>
      (Finset.mem_filter.mp hiB).2.1 (heq ▸ (Finset.mem_filter.mp hiA).2.1)
    have h1 := Finset.card_le_card (Finset.insert_subset hiAM (Finset.insert_subset hiBM hAB_sub))
    rw [Finset.card_insert_of_notMem (by simp [hne_AB, hiA_not]),
      Finset.card_insert_of_notMem hiB_not] at h1
    exact h1

end Arxiv.«2606.03696»
