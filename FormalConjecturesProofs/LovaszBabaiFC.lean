module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

open SimpleGraph

namespace LovaszConjecture

variable {V : Type*}

/-- A graph is vertex-transitive if its automorphism group acts transitively on vertices. -/
def IsVertexTransitive (G : SimpleGraph V) : Prop :=
  ∀ u v : V, ∃ φ : G ≃g G, φ u = v

section BabaiProof

/-! ### Part 1: List-based cycle representation and lengthening lemmas -/

/-- A simple cycle in `G` represented as its cyclic list of distinct vertices. -/
private structure ListCycle {V : Type*} (G : SimpleGraph V) where
  verts : List V
  three_le : 3 ≤ verts.length
  nodup : verts.Nodup
  chain : verts.IsChain G.Adj
  adj_last_head :
    G.Adj (verts.getLast (by intro h; simp [h] at three_le))
          (verts.head (by intro h; simp [h] at three_le))

private lemma nodup_getElem_inj {α : Type*} {L : List α} (h : L.Nodup)
    {i j : ℕ} (hi : i < L.length) (hj : j < L.length) (heq : L[i] = L[j]) : i = j :=
  (List.Nodup.getElem_inj_iff h).mp heq

private lemma walk_support_isChain {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) : p.support.IsChain G.Adj := by
  induction p with
  | nil => simp
  | @cons a b c hab q ih =>
    rw [Walk.support_cons, List.isChain_cons]
    refine ⟨?_, ih⟩
    intro x hx
    have hhead : q.support.head? = some b := by
      cases q <;> simp
    rw [hhead, Option.mem_some_iff] at hx
    rwa [← hx]

private lemma isChain_adj_reverse {V : Type*} {G : SimpleGraph V} {L : List V}
    (h : L.IsChain G.Adj) : L.reverse.IsChain G.Adj := by
  rw [List.isChain_reverse]
  have hsym : (fun a b => G.Adj b a) = G.Adj := by
    funext a b; exact propext (G.adj_comm b a)
  rwa [hsym]

private lemma isChain_adj_map_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) {L : List V} (h : L.IsChain G.Adj) : (L.map φ).IsChain H.Adj := by
  rw [List.isChain_iff_getElem] at h ⊢
  intro i hi
  simp only [List.length_map] at hi
  simp only [List.getElem_map, φ.map_adj_iff]
  exact h i hi

/-- Construct a walk from a nonempty `IsChain G.Adj` list. -/
private def walkOfChain {V : Type*} {G : SimpleGraph V} :
    (L : List V) → (hL : L ≠ []) → L.IsChain G.Adj →
    { p : G.Walk (L.head hL) (L.getLast hL) // p.support = L }
  | [], hL, _ => (hL rfl).elim
  | [a], _, _ => ⟨Walk.nil, rfl⟩
  | a :: b :: rest, _, hch => by
    rw [List.isChain_cons_cons] at hch
    let recRes := walkOfChain (b :: rest) (List.cons_ne_nil _ _) hch.2
    refine ⟨Walk.cons hch.1 recRes.1, ?_⟩
    exact congrArg (a :: ·) recRes.2

private lemma mem_edges_walk_iff {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (e : Sym2 V) :
    e ∈ p.edges → ∃ (i : ℕ) (hi : i + 1 < p.support.length),
      e = s(p.support[i], p.support[i + 1]) := by
  induction p with
  | nil => simp
  | @cons a b c hab q ih =>
    intro he
    rw [Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | hmem
    · refine ⟨0, by simp, ?_⟩
      cases q <;> simp
    · obtain ⟨i, hi, heq⟩ := ih hmem
      refine ⟨i + 1, by simpa using Nat.succ_lt_succ hi, ?_⟩
      simpa using heq

/-- Convert a `ListCycle G` into an actual `G.Walk` satisfying `IsCycle` of the same length. -/
private lemma ListCycle.toWalk {V : Type*} {G : SimpleGraph V} (C : ListCycle G) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = C.verts.length := by
  cases hV : C.verts with
  | nil => have := C.three_le; simp [hV] at this
  | cons a rest =>
    cases hR : rest with
    | nil => have := C.three_le; simp [hV, hR] at this
    | cons b rest' =>
      have hlen : 3 ≤ (a :: b :: rest').length := by
        have := C.three_le; rwa [hV, hR] at this
      have hnodup : (a :: b :: rest').Nodup := by
        have := C.nodup; rwa [hV, hR] at this
      have hch : (a :: b :: rest').IsChain G.Adj := by
        have := C.chain; rwa [hV, hR] at this
      have hlast : G.Adj ((a :: b :: rest').getLast (List.cons_ne_nil _ _)) a := by
        have := C.adj_last_head
        simpa [hV, hR] using this
      rw [List.isChain_cons_cons] at hch
      have hch_br : (b :: rest').IsChain G.Adj := hch.2
      have hlast_br : G.Adj ((b :: rest').getLast (List.cons_ne_nil _ _)) a := by
        simpa [List.getLast_cons] using hlast
      let L := (b :: rest') ++ [a]
      have hL_ne : L ≠ [] := by simp [L]
      have hL_ch : L.IsChain G.Adj := by
        rw [List.isChain_append]
        refine ⟨hch_br, by simp, ?_⟩
        intro x hx y hy
        rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), Option.mem_some_iff] at hx
        simp only [List.head?_cons, Option.mem_some_iff] at hy
        rw [← hx, ← hy]
        exact hlast_br
      let ⟨q, hq_supp⟩ := walkOfChain L hL_ne hL_ch
      have hq_head : L.head hL_ne = b := by simp [L]
      have hq_last : L.getLast hL_ne = a := by simp [L]
      let q' : G.Walk b a := q.copy hq_head hq_last
      have hq'_supp : q'.support = L := by
        simpa [q', Walk.support_copy] using hq_supp
      have hL_nodup : L.Nodup := by
        have hperm : L.Perm (a :: b :: rest') := by
          simpa [L] using List.perm_append_singleton a (b :: rest')
        exact hperm.nodup_iff.mpr hnodup
      have hq'_path : q'.IsPath := by
        rw [Walk.isPath_def, hq'_supp]; exact hL_nodup
      have hnot_edge : s(a, b) ∉ q'.edges := by
        intro hmem
        obtain ⟨i, hi, heq⟩ := mem_edges_walk_iff q' s(a, b) hmem
        rw [hq'_supp] at hi
        have heq' : s(a, b) = s(L[i], L[i + 1]) := by
          simpa [hq'_supp] using heq
        have hL_len : 3 ≤ L.length := by simp [L]; simp at hlen; omega
        have hL0 : L[0] = b := by simp [L]
        have hLlast : L[L.length - 1] = a := by simp [L]
        rw [Sym2.eq_iff] at heq'
        rcases heq' with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · have hi_last : i = L.length - 1 :=
            nodup_getElem_inj hL_nodup (by omega) (by omega) (ha.symm.trans hLlast.symm)
          omega
        · have hi_zero : i = 0 :=
            nodup_getElem_inj hL_nodup (by omega) (by omega) (hb.symm.trans hL0.symm)
          have hi1_last : i + 1 = L.length - 1 :=
            nodup_getElem_inj hL_nodup (by omega) (by omega) (ha.symm.trans hLlast.symm)
          omega
      refine ⟨a, Walk.cons hch.1 q', (Walk.cons_isCycle_iff q' hch.1).mpr ⟨hq'_path, hnot_edge⟩, ?_⟩
      have hq'_len : q'.length + 1 = L.length := by
        rw [← Walk.length_support, hq'_supp]
      simp only [Walk.length_cons]
      simp only [L, List.length_append, List.length_cons, List.length_nil] at hq'_len ⊢
      omega

/-- Convert a `G.Walk v v` with `IsCycle` into a `ListCycle G`. -/
private def ListCycle.ofWalk {V : Type*} {G : SimpleGraph V} {v : V} {c : G.Walk v v}
    (hc : c.IsCycle) : ListCycle G where
  verts := c.support.dropLast
  three_le := by
    have h1 := c.length_support
    have h2 := hc.three_le_length
    rw [List.length_dropLast, h1]
    omega
  nodup := hc.nodup_dropLast_support
  chain := (walk_support_isChain c).dropLast
  adj_last_head := by
    have hlen : 3 ≤ c.length := hc.three_le_length
    have hsupp_len : c.support.length = c.length + 1 := c.length_support
    have hdl_len : c.support.dropLast.length = c.length := by
      rw [List.length_dropLast, hsupp_len]; omega
    have hdl_ne : c.support.dropLast ≠ [] := by
      intro h; simp [h] at hdl_len; omega
    have hhead : c.support.dropLast.head hdl_ne = v := by
      rw [List.head_eq_getElem_zero, List.getElem_dropLast]
      simp
    have hlast : c.support.dropLast.getLast hdl_ne = c.getVert (c.length - 1) := by
      rw [List.getLast_eq_getElem, List.getElem_dropLast,
        Walk.getVert_eq_support_getElem c (by omega)]
      congr 1
      omega
    rw [hhead, hlast]
    have hadj := c.adj_getVert_succ (i := c.length - 1) (by omega)
    have h1 : c.length - 1 + 1 = c.length := by omega
    rw [h1, c.getVert_length] at hadj
    exact hadj

private lemma ListCycle.ofWalk_length {V : Type*} {G : SimpleGraph V} {v : V} {c : G.Walk v v}
    (hc : c.IsCycle) : (ListCycle.ofWalk hc).verts.length = c.length := by
  simp [ListCycle.ofWalk, Walk.length_support]

/-- Map a `ListCycle` through a graph isomorphism. -/
private def ListCycle.map {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (C : ListCycle G) (φ : G ≃g H) : ListCycle H where
  verts := C.verts.map φ
  three_le := by simpa using C.three_le
  nodup := C.nodup.map φ.injective
  chain := isChain_adj_map_iso φ C.chain
  adj_last_head := by
    rw [List.getLast_map, List.head_map, φ.map_adj_iff]
    exact C.adj_last_head

/-- Rotate a `ListCycle` left by `r` positions (mod length), preserving its vertices. -/
private def ListCycle.rotate {V : Type*} {G : SimpleGraph V} (C : ListCycle G) (r : ℕ) :
    ListCycle G :=
  let k := C.verts.length
  let m := r % k
  { verts := C.verts.drop m ++ C.verts.take m
    three_le := by
      have hm : m ≤ k := Nat.le_of_lt (Nat.mod_lt r (by have := C.three_le; omega))
      simp only [List.length_append, List.length_drop, List.length_take]
      have := C.three_le; omega
    nodup := by
      have hperm : (C.verts.drop m ++ C.verts.take m).Perm C.verts := by
        simpa [List.take_append_drop] using
          List.perm_append_comm (l₁ := C.verts.drop m) (l₂ := C.verts.take m)
      exact hperm.nodup_iff.mpr C.nodup
    chain := by
      rw [List.isChain_append]
      refine ⟨C.chain.drop m, C.chain.take m, ?_⟩
      intro x hx y hy
      have hm : m < k := Nat.mod_lt r (by have := C.three_le; omega)
      have hdrop_ne : C.verts.drop m ≠ [] := by
        intro h; have := congrArg List.length h; simp at this; omega
      rw [List.getLast?_eq_some_getLast hdrop_ne, Option.mem_some_iff] at hx
      by_cases hm0 : m = 0
      · simp [hm0] at hy
      · have htake_ne : C.verts.take m ≠ [] := by
          intro h
          have hlen0 : (C.verts.take m).length = 0 := by simp [h]
          rw [List.length_take] at hlen0
          omega
        rw [List.head?_eq_some_head htake_ne, Option.mem_some_iff] at hy
        rw [← hx, ← hy]
        have hne : C.verts ≠ [] := by intro h; have := C.three_le; simp [h] at this
        have hx' : (C.verts.drop m).getLast hdrop_ne = C.verts.getLast hne := by
          rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
          simp only [List.getElem_drop, List.length_drop]
          congr 1; omega
        have hy' : (C.verts.take m).head htake_ne = C.verts.head hne := by
          rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero, List.getElem_take]
        rw [hx', hy']
        exact C.adj_last_head
    adj_last_head := by
      have hk : 3 ≤ k := C.three_le
      have hm : m < k := Nat.mod_lt r (by omega)
      have hdrop_ne : C.verts.drop m ≠ [] := by
        intro h; have := congrArg List.length h; simp at this; omega
      by_cases hm0 : m = 0
      · have heq : C.verts.drop m ++ C.verts.take m = C.verts := by simp [hm0]
        have hne_rot : C.verts.drop m ++ C.verts.take m ≠ [] :=
          List.append_ne_nil_of_left_ne_nil hdrop_ne _
        have h1 : (C.verts.drop m ++ C.verts.take m).getLast hne_rot =
            C.verts.getLast (by intro h; simp [k, h] at hk) := by
          rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
          simp [heq]
        have h2 : (C.verts.drop m ++ C.verts.take m).head hne_rot =
            C.verts.head (by intro h; simp [k, h] at hk) := by
          rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero]
          simp [heq]
        rw [h1, h2]
        exact C.adj_last_head
      · have htake_ne : C.verts.take m ≠ [] := by
          intro h
          have hlen0 : (C.verts.take m).length = 0 := by simp [h]
          rw [List.length_take] at hlen0
          omega
        have hne_rot : C.verts.drop m ++ C.verts.take m ≠ [] :=
          List.append_ne_nil_of_left_ne_nil hdrop_ne _
        have hhead : (C.verts.drop m ++ C.verts.take m).head hne_rot =
            C.verts[m]'(by omega) := by
          rw [List.head_append_of_ne_nil hdrop_ne, List.head_eq_getElem_zero, List.getElem_drop]
          simp
        have hlast : (C.verts.drop m ++ C.verts.take m).getLast hne_rot =
            C.verts[m - 1]'(by omega) := by
          rw [List.getLast_append_of_ne_nil _ htake_ne, List.getLast_eq_getElem, List.getElem_take]
          congr 1
          rw [List.length_take]
          omega
        rw [hlast, hhead]
        have hadj := (List.isChain_iff_getElem.mp C.chain) (m - 1) (by omega)
        have h1 : m - 1 + 1 = m := by omega
        simpa [h1] using hadj }

private lemma ListCycle.rotate_length {V : Type*} {G : SimpleGraph V} (C : ListCycle G) (r : ℕ) :
    (C.rotate r).verts.length = C.verts.length := by
  have hm : r % C.verts.length ≤ C.verts.length :=
    Nat.le_of_lt (Nat.mod_lt r (by have := C.three_le; omega))
  simp only [ListCycle.rotate, List.length_append, List.length_drop, List.length_take]
  omega

private lemma ListCycle.rotate_perm {V : Type*} {G : SimpleGraph V} (C : ListCycle G) (r : ℕ) :
    (C.rotate r).verts.Perm C.verts := by
  simpa [ListCycle.rotate, List.take_append_drop] using
    List.perm_append_comm (l₁ := C.verts.drop (r % C.verts.length))
      (l₂ := C.verts.take (r % C.verts.length))

private lemma ListCycle.rotate_getElem_zero {V : Type*} {G : SimpleGraph V} (C : ListCycle G)
    (r : ℕ) (hr : r < C.verts.length) :
    (C.rotate r).verts[0]'(by rw [C.rotate_length]; omega) = C.verts[r] := by
  have hmod : r % C.verts.length = r := Nat.mod_eq_of_lt hr
  simp only [ListCycle.rotate, hmod]
  rw [List.getElem_append_left (by simp; omega), List.getElem_drop]
  simp

/-- Reverse a `ListCycle` while keeping vertex `0` fixed:
`[v₀, v₁, ..., v_{k-1}] ↦ [v₀, v_{k-1}, ..., v₁]`. -/
private def ListCycle.revKeepZero {V : Type*} {G : SimpleGraph V} (C : ListCycle G) :
    ListCycle G where
  verts := C.verts[0]'(by have := C.three_le; omega) :: C.verts.tail.reverse
  three_le := by
    simp only [List.length_cons, List.length_reverse, List.length_tail]
    have := C.three_le; omega
  nodup := by
    have hne : C.verts ≠ [] := by intro h; have := C.three_le; simp [h] at this
    have hcons : C.verts[0]'(by have := C.three_le; omega) :: C.verts.tail = C.verts := by
      rw [← List.head_eq_getElem_zero hne, List.cons_head_tail hne]
    have hnd := C.nodup
    rw [← hcons, List.nodup_cons] at hnd
    rw [List.nodup_cons, List.nodup_reverse]
    exact ⟨by simpa using hnd.1, hnd.2⟩
  chain := by
    have hne : C.verts ≠ [] := by intro h; have := C.three_le; simp [h] at this
    rw [List.isChain_cons]
    refine ⟨?_, isChain_adj_reverse C.chain.tail⟩
    intro x hx
    have htail_ne : C.verts.tail ≠ [] := by
      intro h; have := congrArg List.length h; simp at this; have := C.three_le; omega
    have hrev_ne : C.verts.tail.reverse ≠ [] := by simpa using htail_ne
    rw [List.head?_eq_some_head hrev_ne, Option.mem_some_iff] at hx
    rw [← hx, List.head_reverse]
    have h1 : C.verts.tail.getLast htail_ne = C.verts.getLast hne := by
      rw [List.getLast_eq_getElem, List.getLast_eq_getElem, List.getElem_tail]
      congr 1; simp; have := C.three_le; omega
    rw [h1]
    have h0 : C.verts[0]'(by have := C.three_le; omega) = C.verts.head hne := by
      rw [List.head_eq_getElem_zero]
    rw [h0]
    exact (G.adj_comm _ _).mp C.adj_last_head
  adj_last_head := by
    have hk : 3 ≤ C.verts.length := C.three_le
    have htail_ne : C.verts.tail ≠ [] := by
      intro h; have := congrArg List.length h; simp at this; omega
    have hrev_ne : C.verts.tail.reverse ≠ [] := by simpa using htail_ne
    rw [List.getLast_cons hrev_ne, List.getLast_reverse, List.head_cons]
    have h1 : C.verts.tail.head htail_ne = C.verts[1]'(by omega) := by
      rw [List.head_eq_getElem_zero, List.getElem_tail]
    rw [h1]
    exact (G.adj_comm _ _).mp ((List.isChain_iff_getElem.mp C.chain) 0 (by omega))

private lemma ListCycle.revKeepZero_length {V : Type*} {G : SimpleGraph V} (C : ListCycle G) :
    C.revKeepZero.verts.length = C.verts.length := by
  simp only [ListCycle.revKeepZero, List.length_cons, List.length_reverse, List.length_tail]
  have := C.three_le; omega

private lemma ListCycle.revKeepZero_perm {V : Type*} {G : SimpleGraph V} (C : ListCycle G) :
    C.revKeepZero.verts.Perm C.verts := by
  have hne : C.verts ≠ [] := by intro h; have := C.three_le; simp [h] at this
  have hcons : C.verts[0]'(by have := C.three_le; omega) :: C.verts.tail = C.verts := by
    rw [← List.head_eq_getElem_zero hne, List.cons_head_tail hne]
  calc C.revKeepZero.verts.Perm (C.verts[0]'(by have := C.three_le; omega) :: C.verts.tail) :=
        List.Perm.cons _ (List.reverse_perm _)
    _ = _ := by rw [hcons]

private lemma ListCycle.revKeepZero_getElem_zero {V : Type*} {G : SimpleGraph V}
    (C : ListCycle G) :
    C.revKeepZero.verts[0]'(by rw [C.revKeepZero_length]; have := C.three_le; omega) =
    C.verts[0]'(by have := C.three_le; omega) := rfl

private lemma ListCycle.revKeepZero_getElem_pos {V : Type*} {G : SimpleGraph V}
    (C : ListCycle G) (i : ℕ) (hi0 : 0 < i) (hik : i < C.verts.length) :
    C.revKeepZero.verts[i]'(by rw [C.revKeepZero_length]; omega) =
    C.verts[C.verts.length - i]'(by omega) := by
  cases i with
  | zero => omega
  | succ j =>
    simp only [ListCycle.revKeepZero, List.getElem_cons_succ, List.getElem_reverse,
      List.length_tail, List.getElem_tail]
    congr 1; omega

/-! ### Cycle lengthening lemmas -/

/-- **Unified 1-path lengthening lemma** (handles both `|C₁ ∩ C₂| = 1` and `|C₁ ∩ C₂| = 2`):
Given two cycles `C₁, C₂` of length `k` sharing `C₁[0] = C₂[0]`, indices `0 < p < k` and
`0 < q < k` such that `C₁[1..p]` avoids `C₂` and `C₂[q] ∉ C₁`, and a simple path `H`
from `C₁[p]` to `C₂[q]` of length `r = H.length - 1 ≥ 1` whose internal vertices avoid
`C₁ ∪ C₂`, if `k < p + (k - q) + r`, there is a cycle of length `p + (k - q) + r > k`. -/
private lemma exists_longer_cycle_of_one_path {V : Type*} {G : SimpleGraph V}
    (C₁ C₂ : ListCycle G) (hlen : C₁.verts.length = C₂.verts.length)
    (h0 : C₁.verts[0]'(by have := C₁.three_le; omega) =
          C₂.verts[0]'(by have := C₂.three_le; omega))
    (p q : ℕ) (hp0 : 0 < p) (hpk : p < C₁.verts.length)
    (hq0 : 0 < q) (hqk : q < C₂.verts.length)
    (hC1_disj : ∀ (i : ℕ) (_hi1 : 1 ≤ i) (hip : i ≤ p),
      C₁.verts[i]'(by omega) ∉ C₂.verts)
    (hC2q_not : C₂.verts[q]'hqk ∉ C₁.verts)
    (H : List V) (hH_len : 2 ≤ H.length) (hH_nodup : H.Nodup) (hH_chain : H.IsChain G.Adj)
    (hH_start : H[0]'(by omega) = C₁.verts[p]'hpk)
    (hH_end : H[H.length - 1]'(by omega) = C₂.verts[q]'hqk)
    (hH_int : ∀ (i : ℕ) (_hi1 : 1 ≤ i) (hi2 : i + 1 < H.length),
      H[i]'(by omega) ∉ C₁.verts ∧ H[i]'(by omega) ∉ C₂.verts)
    (hgrow : C₁.verts.length < p + (C₂.verts.length - q) + (H.length - 1)) :
    ∃ C' : ListCycle G, C₁.verts.length < C'.verts.length := by
  let k := C₁.verts.length
  have hk : 3 ≤ k := C₁.three_le
  have hk2 : C₂.verts.length = k := hlen.symm
  let B₁ : List V := ((C₁.verts.take (p + 1)).tail).reverse
  let B₂ : List V := C₂.verts[0]'(by omega) :: (C₂.verts.drop (q + 1)).reverse
  let B₃ : List V := H.tail.reverse
  have hB1_len : B₁.length = p := by
    simp only [B₁, List.length_reverse, List.length_tail, List.length_take]
    omega
  have hB2_len : B₂.length = k - q := by
    simp only [B₂, List.length_cons, List.length_reverse, List.length_drop, hk2]
    omega
  have hB3_len : B₃.length = H.length - 1 := by
    simp only [B₃, List.length_reverse, List.length_tail]
  have hB1_ne : B₁ ≠ [] := by intro h; simp [h] at hB1_len; omega
  have hB2_ne : B₂ ≠ [] := List.cons_ne_nil _ _
  have hB3_ne : B₃ ≠ [] := by intro h; simp [h] at hB3_len; omega
  have hB1_sub : ∀ x ∈ B₁, ∃ (i : ℕ) (hi1 : 1 ≤ i) (hip : i ≤ p), x = C₁.verts[i]'(by omega) := by
    intro x hx
    simp only [B₁, List.mem_reverse] at hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    simp only [List.length_tail, List.length_take] at hj
    refine ⟨j + 1, by omega, by omega, ?_⟩
    rw [List.getElem_tail, List.getElem_take]
  have hB1_head : B₁.head hB1_ne = C₁.verts[p]'hpk := by
    simp only [B₁]
    rw [List.head_reverse]
    have hne : (C₁.verts.take (p + 1)).tail ≠ [] := by
      intro h; have := congrArg List.length h; simp at this; omega
    rw [List.getLast_eq_getElem, List.getElem_tail, List.getElem_take]
    congr 1; simp only [List.length_tail, List.length_take]; omega
  have hB1_last : B₁.getLast hB1_ne = C₁.verts[1]'(by omega) := by
    simp only [B₁]
    rw [List.getLast_reverse]
    have hne : (C₁.verts.take (p + 1)).tail ≠ [] := by
      intro h; have := congrArg List.length h; simp at this; omega
    rw [List.head_eq_getElem_zero, List.getElem_tail, List.getElem_take]
  have hB1_nodup : B₁.Nodup :=
    List.nodup_reverse.mpr ((C₁.nodup.sublist (List.take_sublist _ _)).sublist (List.tail_sublist _))
  have hB1_chain : B₁.IsChain G.Adj := isChain_adj_reverse ((C₁.chain.take _).tail)
  have hB2_sub : ∀ x ∈ B₂, x = C₂.verts[0]'(by omega) ∨
      ∃ (j : ℕ) (hj1 : q + 1 ≤ j) (hj2 : j < k), x = C₂.verts[j]'(by omega) := by
    intro x hx
    simp only [B₂, List.mem_cons, List.mem_reverse] at hx
    rcases hx with rfl | hx
    · exact Or.inl rfl
    · obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hx
      simp only [List.length_drop, hk2] at ht
      refine Or.inr ⟨q + 1 + t, by omega, by omega, ?_⟩
      rw [List.getElem_drop]
  have hB2_mem_C2 : ∀ x ∈ B₂, x ∈ C₂.verts := by
    intro x hx
    rcases hB2_sub x hx with rfl | ⟨j, _, hj2, rfl⟩
    · exact List.getElem_mem _
    · exact List.getElem_mem _
  have hB2_nodup : B₂.Nodup := by
    rw [List.nodup_cons]
    refine ⟨?_, List.nodup_reverse.mpr (C₂.nodup.sublist (List.drop_sublist _ _))⟩
    intro hmem
    rw [List.mem_reverse] at hmem
    obtain ⟨t, ht, heq⟩ := List.mem_iff_getElem.mp hmem
    simp only [List.length_drop, hk2] at ht
    rw [List.getElem_drop] at heq
    have hidx : q + 1 + t = 0 := nodup_getElem_inj C₂.nodup (by omega) (by omega) heq
    omega
  have hB2_chain : B₂.IsChain G.Adj := by
    rw [List.isChain_cons]
    refine ⟨?_, isChain_adj_reverse (C₂.chain.drop _)⟩
    intro x hx
    by_cases hq1 : q + 1 < k
    · have hdne : C₂.verts.drop (q + 1) ≠ [] := by
        intro h; have := congrArg List.length h; simp [hk2] at this; omega
      have hrne : (C₂.verts.drop (q + 1)).reverse ≠ [] := by simpa using hdne
      rw [List.head?_eq_some_head hrne, Option.mem_some_iff] at hx
      rw [← hx, List.head_reverse]
      have hgl : (C₂.verts.drop (q + 1)).getLast hdne =
          C₂.verts.getLast (by intro h; simp [h] at hk2; omega) := by
        rw [List.getLast_eq_getElem, List.getLast_eq_getElem, List.getElem_drop]
        congr 1; simp [hk2]; omega
      rw [hgl]
      have h0' : C₂.verts[0]'(by omega) = C₂.verts.head (by intro h; simp [h] at hk2; omega) := by
        rw [List.head_eq_getElem_zero]
      rw [h0']
      exact (G.adj_comm _ _).mp C₂.adj_last_head
    · have : C₂.verts.drop (q + 1) = [] := List.drop_eq_nil_of_le (by omega)
      simp [this] at hx
  have hB2_head : B₂.head hB2_ne = C₂.verts[0]'(by omega) := rfl
  have hB2_last_adj : G.Adj (B₂.getLast hB2_ne) (C₂.verts[q]'hqk) := by
    by_cases hq1 : q + 1 < k
    · have hdne : C₂.verts.drop (q + 1) ≠ [] := by
        intro h; have := congrArg List.length h; simp [hk2] at this; omega
      have hrne : (C₂.verts.drop (q + 1)).reverse ≠ [] := by simpa using hdne
      simp only [B₂]
      rw [List.getLast_cons hrne, List.getLast_reverse, List.head_eq_getElem_zero, List.getElem_drop]
      simpa using (G.adj_comm _ _).mp ((List.isChain_iff_getElem.mp C₂.chain) q (by omega))
    · have hqeq : q = k - 1 := by omega
      have hdrop_nil : C₂.verts.drop (q + 1) = [] := List.drop_eq_nil_of_le (by omega)
      simp only [B₂, hdrop_nil, List.reverse_nil, List.getLast_singleton]
      have hne2 : C₂.verts ≠ [] := by intro h; simp [h] at hk2; omega
      have h0' : C₂.verts[0]'(by omega) = C₂.verts.head hne2 := by rw [List.head_eq_getElem_zero]
      have hq' : C₂.verts[q]'hqk = C₂.verts.getLast hne2 := by
        rw [List.getLast_eq_getElem]; congr 1; omega
      rw [h0', hq']
      exact (G.adj_comm _ _).mp C₂.adj_last_head
  have hB3_sub : ∀ x ∈ B₃, x = C₂.verts[q]'hqk ∨
      ∃ (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 1 < H.length), x = H[i]'(by omega) := by
    intro x hx
    simp only [B₃, List.mem_reverse] at hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    simp only [List.length_tail] at hj
    rw [List.getElem_tail]
    by_cases hlast : j + 1 = H.length - 1
    · left; rw [← hH_end]; congr 1
    · right; exact ⟨j + 1, by omega, by omega, rfl⟩
  have hB3_nodup : B₃.Nodup := List.nodup_reverse.mpr (hH_nodup.sublist (List.tail_sublist _))
  have hB3_chain : B₃.IsChain G.Adj := isChain_adj_reverse hH_chain.tail
  have hB3_head : B₃.head hB3_ne = C₂.verts[q]'hqk := by
    have htne : H.tail ≠ [] := by intro h; have := congrArg List.length h; simp at this; omega
    simp only [B₃]
    rw [List.head_reverse, List.getLast_eq_getElem, List.getElem_tail, ← hH_end]
    congr 1; simp; omega
  have hB3_last : B₃.getLast hB3_ne = H[1]'(by omega) := by
    have htne : H.tail ≠ [] := by intro h; have := congrArg List.length h; simp at this; omega
    simp only [B₃]
    rw [List.getLast_reverse, List.head_eq_getElem_zero, List.getElem_tail]
  have h12 : List.Disjoint B₁ B₂ := by
    intro x hx1 hx2
    obtain ⟨i, hi1, hip, rfl⟩ := hB1_sub x hx1
    exact hC1_disj i hi1 hip (hB2_mem_C2 _ hx2)
  have h13 : List.Disjoint B₁ B₃ := by
    intro x hx1 hx3
    obtain ⟨i, hi1, hip, rfl⟩ := hB1_sub x hx1
    rcases hB3_sub _ hx3 with heq | ⟨j, hj1, hj2, heq⟩
    · exact hC2q_not (heq ▸ List.getElem_mem (by omega))
    · exact (hH_int j hj1 hj2).1 (heq ▸ List.getElem_mem (by omega))
  have h23 : List.Disjoint B₂ B₃ := by
    intro x hx2 hx3
    rcases hB3_sub x hx3 with rfl | ⟨j, hj1, hj2, rfl⟩
    · rcases hB2_sub _ hx2 with heq | ⟨i, hi1, hi2, heq⟩
      · have : q = 0 := nodup_getElem_inj C₂.nodup (by omega) (by omega) heq
        omega
      · have : q = i := nodup_getElem_inj C₂.nodup (by omega) (by omega) heq
        omega
    · exact (hH_int j hj1 hj2).2 (hB2_mem_C2 _ hx2)
  let L := B₁ ++ (B₂ ++ B₃)
  have hB23_ne : B₂ ++ B₃ ≠ [] := by simp [hB2_ne]
  have hL_len : L.length = p + (k - q) + (H.length - 1) := by
    simp only [L, List.length_append, hB1_len, hB2_len, hB3_len]; omega
  have hL_grow : k < L.length := by omega
  have hL_nodup : L.Nodup := by
    rw [List.nodup_append, List.nodup_append]
    refine ⟨hB1_nodup, ⟨hB2_nodup, hB3_nodup, List.disjoint_iff_ne.mp h23⟩, ?_⟩
    intro x hx1 y hy23
    rw [List.mem_append] at hy23
    rintro rfl
    rcases hy23 with hy2 | hy3
    · exact h12 hx1 hy2
    · exact h13 hx1 hy3
  have hL_chain : L.IsChain G.Adj := by
    rw [List.isChain_append, List.isChain_append]
    refine ⟨hB1_chain, ⟨hB2_chain, hB3_chain, ?_⟩, ?_⟩
    · intro x hx y hy
      rw [List.getLast?_eq_some_getLast hB2_ne, Option.mem_some_iff] at hx
      rw [List.head?_eq_some_head hB3_ne, Option.mem_some_iff] at hy
      rw [← hx, ← hy, hB3_head]
      exact hB2_last_adj
    · intro x hx y hy
      rw [List.getLast?_eq_some_getLast hB1_ne, Option.mem_some_iff] at hx
      rw [List.head?_eq_some_head hB23_ne, Option.mem_some_iff] at hy
      rw [← hx, ← hy, List.head_append_of_ne_nil hB2_ne, hB1_last, hB2_head, ← h0]
      exact (G.adj_comm _ _).mp ((List.isChain_iff_getElem.mp C₁.chain) 0 (by omega))
  have hL_adj : G.Adj (L.getLast (by intro h; simp [h] at hL_grow))
      (L.head (by intro h; simp [h] at hL_grow)) := by
    have hL_head : L.head (by simp [L, hB1_ne]) = C₁.verts[p]'hpk := by
      simp only [L]
      rw [List.head_append_of_ne_nil hB1_ne, hB1_head]
    have hL_last : L.getLast (by simp [L, hB1_ne]) = H[1]'(by omega) := by
      simp only [L]
      rw [List.getLast_append_of_ne_nil _ hB23_ne, List.getLast_append_of_ne_nil _ hB3_ne, hB3_last]
    rw [hL_last, hL_head, ← hH_start]
    exact (G.adj_comm _ _).mp ((List.isChain_iff_getElem.mp hH_chain) 0 (by omega))
  exact ⟨⟨L, by omega, hL_nodup, hL_chain, hL_adj⟩, hL_grow⟩

/-- **2-path lengthening lemma** (handles `|C₁ ∩ C₂| = 0`):
Given two disjoint cycles `C₁, C₂` of length `k`, indices `0 < p < k` and `0 < q < k` with
`2 * p ≥ k` and `2 * q ≥ k`, and two completely vertex-disjoint paths `H₁` (from `C₁[0]` to `C₂[0]`)
and `H₂` (from `C₁[p]` to `C₂[q]`), each internally disjoint from `C₁ ∪ C₂`,
there is a cycle of length `p + q + (H₁.length - 1) + (H₂.length - 1) > k`. -/
private lemma exists_longer_cycle_of_two_paths {V : Type*} {G : SimpleGraph V}
    (C₁ C₂ : ListCycle G) (hlen : C₁.verts.length = C₂.verts.length)
    (hdisj : List.Disjoint C₁.verts C₂.verts)
    (p q : ℕ) (hp0 : 0 < p) (hpk : p < C₁.verts.length) (hp_half : C₁.verts.length ≤ 2 * p)
    (hq0 : 0 < q) (hqk : q < C₂.verts.length) (hq_half : C₂.verts.length ≤ 2 * q)
    (H₁ H₂ : List V)
    (hH1_len : 2 ≤ H₁.length) (hH1_nodup : H₁.Nodup) (hH1_chain : H₁.IsChain G.Adj)
    (hH1_start : H₁[0]'(by omega) = C₁.verts[0]'(by have := C₁.three_le; omega))
    (hH1_end : H₁[H₁.length - 1]'(by omega) = C₂.verts[0]'(by have := C₂.three_le; omega))
    (hH1_int : ∀ (i : ℕ) (_hi1 : 1 ≤ i) (hi2 : i + 1 < H₁.length),
      H₁[i]'(by omega) ∉ C₁.verts ∧ H₁[i]'(by omega) ∉ C₂.verts)
    (hH2_len : 2 ≤ H₂.length) (hH2_nodup : H₂.Nodup) (hH2_chain : H₂.IsChain G.Adj)
    (hH2_start : H₂[0]'(by omega) = C₁.verts[p]'hpk)
    (hH2_end : H₂[H₂.length - 1]'(by omega) = C₂.verts[q]'hqk)
    (hH2_int : ∀ (i : ℕ) (_hi1 : 1 ≤ i) (hi2 : i + 1 < H₂.length),
      H₂[i]'(by omega) ∉ C₁.verts ∧ H₂[i]'(by omega) ∉ C₂.verts)
    (hH_disj : List.Disjoint H₁ H₂) :
    ∃ C' : ListCycle G, C₁.verts.length < C'.verts.length := by
  let k := C₁.verts.length
  have hk : 3 ≤ k := C₁.three_le
  have hk2 : C₂.verts.length = k := hlen.symm
  let B₁ : List V := C₁.verts.take p
  let B₂ : List V := H₂.dropLast
  let B₃ : List V := ((C₂.verts.take (q + 1)).tail).reverse
  let B₄ : List V := H₁.tail.reverse
  have hB1_len : B₁.length = p := by simp [B₁]; omega
  have hB2_len : B₂.length = H₂.length - 1 := by simp [B₂]
  have hB3_len : B₃.length = q := by simp [B₃]; omega
  have hB4_len : B₄.length = H₁.length - 1 := by simp [B₄]
  have hB1_ne : B₁ ≠ [] := by intro h; simp [h] at hB1_len; omega
  have hB2_ne : B₂ ≠ [] := by intro h; simp [h] at hB2_len; omega
  have hB3_ne : B₃ ≠ [] := by intro h; simp [h] at hB3_len; omega
  have hB4_ne : B₄ ≠ [] := by intro h; simp [h] at hB4_len; omega
  have hB1_sub : ∀ x ∈ B₁, ∃ (i : ℕ) (hip : i < p), x = C₁.verts[i]'(by omega) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    simp only [B₁, List.length_take] at hi
    refine ⟨i, by omega, ?_⟩
    simp [B₁, List.getElem_take]
  have hB1_mem_C1 : ∀ x ∈ B₁, x ∈ C₁.verts := fun x hx => List.mem_of_mem_take hx
  have hB2_sub : ∀ x ∈ B₂, x = C₁.verts[p]'hpk ∨
      ∃ (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 1 < H₂.length), x = H₂[i]'(by omega) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    simp only [B₂, List.length_dropLast] at hi
    rw [List.getElem_dropLast]
    cases i with
    | zero => left; exact hH2_start
    | succ j => right; exact ⟨j + 1, by omega, by omega, rfl⟩
  have hB2_mem_H2 : ∀ x ∈ B₂, x ∈ H₂ := fun x hx => List.dropLast_subset _ hx
  have hB3_sub : ∀ x ∈ B₃, ∃ (j : ℕ) (hj1 : 1 ≤ j) (hjq : j ≤ q), x = C₂.verts[j]'(by omega) := by
    intro x hx
    simp only [B₃, List.mem_reverse] at hx
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hx
    simp only [List.length_tail, List.length_take] at ht
    refine ⟨t + 1, by omega, by omega, ?_⟩
    rw [List.getElem_tail, List.getElem_take]
  have hB3_mem_C2 : ∀ x ∈ B₃, x ∈ C₂.verts := by
    intro x hx; obtain ⟨j, _, _, rfl⟩ := hB3_sub x hx; exact List.getElem_mem _
  have hB4_sub : ∀ x ∈ B₄, x = C₂.verts[0]'(by omega) ∨
      ∃ (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 1 < H₁.length), x = H₁[i]'(by omega) := by
    intro x hx
    simp only [B₄, List.mem_reverse] at hx
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hx
    simp only [List.length_tail] at ht
    rw [List.getElem_tail]
    by_cases hlast : t + 1 = H₁.length - 1
    · left; rw [← hH1_end]; congr 1
    · right; exact ⟨t + 1, by omega, by omega, rfl⟩
  have hB4_mem_H1 : ∀ x ∈ B₄, x ∈ H₁ := by
    intro x hx; simp only [B₄, List.mem_reverse] at hx; exact List.mem_of_mem_tail hx
  have h12 : List.Disjoint B₁ B₂ := by
    intro x hx1 hx2
    obtain ⟨i, hip, rfl⟩ := hB1_sub x hx1
    rcases hB2_sub _ hx2 with heq | ⟨j, hj1, hj2, heq⟩
    · have : i = p := nodup_getElem_inj C₁.nodup (by omega) (by omega) heq
      omega
    · exact (hH2_int j hj1 hj2).1 (heq ▸ List.getElem_mem (by omega))
  have h13 : List.Disjoint B₁ B₃ := fun x hx1 hx3 => hdisj (hB1_mem_C1 x hx1) (hB3_mem_C2 x hx3)
  have h14 : List.Disjoint B₁ B₄ := by
    intro x hx1 hx4
    rcases hB4_sub x hx4 with rfl | ⟨j, hj1, hj2, rfl⟩
    · exact hdisj (hB1_mem_C1 _ hx1) (List.getElem_mem _)
    · exact (hH1_int j hj1 hj2).1 (hB1_mem_C1 _ hx1)
  have h23 : List.Disjoint B₂ B₃ := by
    intro x hx2 hx3
    rcases hB2_sub x hx2 with rfl | ⟨j, hj1, hj2, rfl⟩
    · exact hdisj (List.getElem_mem _) (hB3_mem_C2 _ hx3)
    · exact (hH2_int j hj1 hj2).2 (hB3_mem_C2 _ hx3)
  have h24 : List.Disjoint B₂ B₄ := fun x hx2 hx4 => hH_disj (hB4_mem_H1 x hx4) (hB2_mem_H2 x hx2)
  have h34 : List.Disjoint B₃ B₄ := by
    intro x hx3 hx4
    obtain ⟨j, hj1, hjq, rfl⟩ := hB3_sub x hx3
    rcases hB4_sub _ hx4 with heq | ⟨i, hi1, hi2, heq⟩
    · have : j = 0 := nodup_getElem_inj C₂.nodup (by omega) (by omega) heq
      omega
    · exact (hH1_int i hi1 hi2).2 (heq ▸ List.getElem_mem (by omega))
  have hB1_head : B₁.head hB1_ne = C₁.verts[0]'(by omega) := by
    rw [List.head_eq_getElem_zero]; simp [B₁]
  have hB1_last : B₁.getLast hB1_ne = C₁.verts[p - 1]'(by omega) := by
    rw [List.getLast_eq_getElem]; simp [B₁, hB1_len]
  have hB2_head : B₂.head hB2_ne = C₁.verts[p]'hpk := by
    rw [List.head_eq_getElem_zero]; simp [B₂, hH2_start]
  have hB2_last : B₂.getLast hB2_ne = H₂[H₂.length - 2]'(by omega) := by
    rw [List.getLast_eq_getElem, List.getElem_dropLast]
    congr 1; omega
  have hB3_head : B₃.head hB3_ne = C₂.verts[q]'hqk := by
    have htne : (C₂.verts.take (q + 1)).tail ≠ [] := by
      intro h; have := congrArg List.length h; simp [hk2] at this; omega
    simp only [B₃]
    rw [List.head_reverse, List.getLast_eq_getElem, List.getElem_tail, List.getElem_take]
    congr 1; simp [hk2]; omega
  have hB3_last : B₃.getLast hB3_ne = C₂.verts[1]'(by omega) := by
    have htne : (C₂.verts.take (q + 1)).tail ≠ [] := by
      intro h; have := congrArg List.length h; simp [hk2] at this; omega
    simp only [B₃]
    rw [List.getLast_reverse, List.head_eq_getElem_zero, List.getElem_tail, List.getElem_take]
  have hB4_head : B₄.head hB4_ne = C₂.verts[0]'(by omega) := by
    have htne : H₁.tail ≠ [] := by intro h; have := congrArg List.length h; simp at this; omega
    simp only [B₄]
    rw [List.head_reverse, List.getLast_eq_getElem, List.getElem_tail, ← hH1_end]
    congr 1; simp; omega
  have hB4_last : B₄.getLast hB4_ne = H₁[1]'(by omega) := by
    have htne : H₁.tail ≠ [] := by intro h; have := congrArg List.length h; simp at this; omega
    simp only [B₄]
    rw [List.getLast_reverse, List.head_eq_getElem_zero, List.getElem_tail]
  let L₁₂ := B₁ ++ B₂
  let L₃₄ := B₃ ++ B₄
  let L := L₁₂ ++ L₃₄
  have hL12_ne : L₁₂ ≠ [] := by simp [L₁₂, hB1_ne]
  have hL34_ne : L₃₄ ≠ [] := by simp [L₃₄, hB3_ne]
  have hL_len : L.length = p + (H₂.length - 1) + q + (H₁.length - 1) := by
    simp only [L, L₁₂, L₃₄, List.length_append, hB1_len, hB2_len, hB3_len, hB4_len]; omega
  have hgrow : k < L.length := by omega
  have hL_nodup : L.Nodup := by
    rw [List.nodup_append, List.nodup_append, List.nodup_append]
    refine ⟨⟨C₁.nodup.sublist (List.take_sublist _ _),
             hH2_nodup.sublist (List.dropLast_sublist _), List.disjoint_iff_ne.mp h12⟩,
            ⟨List.nodup_reverse.mpr
                ((C₂.nodup.sublist (List.take_sublist _ _)).sublist (List.tail_sublist _)),
             List.nodup_reverse.mpr (hH1_nodup.sublist (List.tail_sublist _)),
             List.disjoint_iff_ne.mp h34⟩, ?_⟩
    intro x hx12 y hy34
    rw [List.mem_append] at hx12 hy34
    rintro rfl
    rcases hx12 with hx1 | hx2 <;> rcases hy34 with hy3 | hy4
    · exact h13 hx1 hy3
    · exact h14 hx1 hy4
    · exact h23 hx2 hy3
    · exact h24 hx2 hy4
  have hL_chain : L.IsChain G.Adj := by
    rw [List.isChain_append, List.isChain_append, List.isChain_append]
    refine ⟨⟨C₁.chain.take _, hH2_chain.dropLast, ?_⟩,
            ⟨isChain_adj_reverse ((C₂.chain.take _).tail), isChain_adj_reverse hH1_chain.tail, ?_⟩, ?_⟩
    · intro x hx y hy
      rw [List.getLast?_eq_some_getLast hB1_ne, Option.mem_some_iff] at hx
      rw [List.head?_eq_some_head hB2_ne, Option.mem_some_iff] at hy
      rw [← hx, ← hy, hB1_last, hB2_head]
      have hadj := (List.isChain_iff_getElem.mp C₁.chain) (p - 1) (by omega)
      have h1 : p - 1 + 1 = p := by omega
      simpa [h1] using hadj
    · intro x hx y hy
      rw [List.getLast?_eq_some_getLast hB3_ne, Option.mem_some_iff] at hx
      rw [List.head?_eq_some_head hB4_ne, Option.mem_some_iff] at hy
      rw [← hx, ← hy, hB3_last, hB4_head]
      exact (G.adj_comm _ _).mp ((List.isChain_iff_getElem.mp C₂.chain) 0 (by omega))
    · intro x hx y hy
      rw [List.getLast?_eq_some_getLast hL12_ne, Option.mem_some_iff] at hx
      rw [List.head?_eq_some_head hL34_ne, Option.mem_some_iff] at hy
      rw [← hx, ← hy, List.getLast_append_of_ne_nil _ hB2_ne, List.head_append_of_ne_nil hB3_ne,
          hB2_last, hB3_head, ← hH2_end]
      have hadj := (List.isChain_iff_getElem.mp hH2_chain) (H₂.length - 2) (by omega)
      have h1 : H₂.length - 2 + 1 = H₂.length - 1 := by omega
      simpa [h1] using hadj
  have hL_adj : G.Adj (L.getLast (by intro h; simp [h] at hgrow))
      (L.head (by intro h; simp [h] at hgrow)) := by
    have hL_head : L.head (by simp [L, hL12_ne]) = C₁.verts[0]'(by omega) := by
      simp only [L, L₁₂]
      rw [List.head_append_of_ne_nil hL12_ne, List.head_append_of_ne_nil hB1_ne, hB1_head]
    have hL_last : L.getLast (by simp [L, hL12_ne]) = H₁[1]'(by omega) := by
      simp only [L, L₃₄]
      rw [List.getLast_append_of_ne_nil _ hL34_ne, List.getLast_append_of_ne_nil _ hB4_ne, hB4_last]
    rw [hL_last, hL_head, ← hH1_start]
    exact (G.adj_comm _ _).mp ((List.isChain_iff_getElem.mp hH1_chain) 0 (by omega))
  exact ⟨⟨L, by omega, hL_nodup, hL_chain, hL_adj⟩, hgrow⟩

/-! ### Part 2: Degree regularity, complete graph, small degrees, and longest cycle existence -/

private lemma degree_eq_of_iso {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (φ : G ≃g G) (u : V) :
    G.degree (φ u) = G.degree u := by
  classical
  simp only [SimpleGraph.degree]
  have hImg : G.neighborFinset (φ u) = (G.neighborFinset u).image φ := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image]
    constructor
    · intro h
      refine ⟨φ.symm w, ?_, φ.apply_symm_apply w⟩
      exact φ.map_adj_iff.mp (by rw [φ.apply_symm_apply]; exact h)
    · rintro ⟨x, hx, rfl⟩
      exact φ.map_adj_iff.mpr hx
  rw [hImg, Finset.card_image_of_injective _ φ.injective]

private lemma degree_eq_of_vt {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (htrans : IsVertexTransitive G) (u v : V) :
    G.degree u = G.degree v := by
  obtain ⟨φ, hφ⟩ := htrans u v
  rw [← hφ, degree_eq_of_iso]

private lemma exists_hamiltonian_cycle_of_complete {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hcard : 3 ≤ Fintype.card V)
    (hcomp : ∀ u v : V, u ≠ v → G.Adj u v) :
    ∃ C : ListCycle G, C.verts.length = Fintype.card V := by
  let L := (Finset.univ : Finset V).toList
  have hlen : L.length = Fintype.card V := by simp [L]
  have hnodup : L.Nodup := Finset.nodup_toList _
  have h3 : 3 ≤ L.length := by omega
  have hchain : L.IsChain G.Adj := by
    rw [List.isChain_iff_getElem]
    intro i hi
    apply hcomp
    intro heq
    have := nodup_getElem_inj hnodup (by omega) hi heq
    omega
  have hadj : G.Adj (L.getLast (by intro h; simp [h] at h3))
      (L.head (by intro h; simp [h] at h3)) := by
    rw [List.getLast_eq_getElem, List.head_eq_getElem_zero]
    apply hcomp
    intro heq
    have := nodup_getElem_inj hnodup (by omega) (by omega) heq
    omega
  exact ⟨⟨L, h3, hnodup, hchain, hadj⟩, hlen⟩

private lemma two_le_degree_of_connected_vt {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (htrans : IsVertexTransitive G) (hcard : 3 ≤ Fintype.card V)
    (v : V) : 2 ≤ G.degree v := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hpos : 0 < G.degree v := hconn.preconnected.degree_pos_of_nontrivial v
  by_contra hlt
  have hdeg1 : G.degree v = 1 := by omega
  have hall1 : ∀ x : V, G.degree x = 1 := fun x =>
    (degree_eq_of_vt G htrans x v).trans hdeg1
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hdeg1
  have hvu : G.Adj v u := by
    have : u ∈ G.neighborFinset v := by rw [hu]; simp
    exact (G.mem_neighborFinset v u).mp this
  have huv_set : G.neighborFinset u = {v} := by
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (hall1 u)
    have hv_mem : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr ((G.adj_comm _ _).mp hvu)
    rw [hw, Finset.mem_singleton] at hv_mem
    rw [hv_mem]
    exact hw
  have hclosed : ∀ (x y : V), G.Walk x y → (x = v ∨ x = u) → (y = v ∨ y = u) := by
    intro x y p
    induction p with
    | nil => exact id
    | @cons a b c hab q ih =>
      intro ha
      apply ih
      rcases ha with ha_v | ha_u
      · have hb : b ∈ G.neighborFinset v := (G.mem_neighborFinset v b).mpr (ha_v ▸ hab)
        rw [hu, Finset.mem_singleton] at hb
        exact Or.inr hb
      · have hb : b ∈ G.neighborFinset u := (G.mem_neighborFinset u b).mpr (ha_u ▸ hab)
        rw [huv_set, Finset.mem_singleton] at hb
        exact Or.inl hb
  have hcard2 : ({v, u} : Finset V).card ≤ 2 := Finset.card_le_two
  have hex : ∃ w : V, w ∉ ({v, u} : Finset V) := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset V) ⊆ {v, u} := fun w _ => hall w
    have := Finset.card_le_card hsub
    simp only [Finset.card_univ] at this
    omega
  obtain ⟨w, hw⟩ := hex
  obtain ⟨p⟩ := hconn.preconnected v w
  have hmem := hclosed v w p (Or.inl rfl)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
  exact hmem.elim hw.1 hw.2

private lemma exists_listCycle_of_two_le_degree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V]
    (hdeg : ∀ v : V, 2 ≤ G.degree v) :
    Nonempty (ListCycle G) := by
  obtain ⟨u, v, p, hp, hmax⟩ := Walk.exists_isPath_forall_isPath_length_le_length G
  have hnbr_in : ∀ x, G.Adj u x → x ∈ p.support := by
    intro x hux
    by_contra hnot
    have hp' : (Walk.cons ((G.adj_comm _ _).mp hux) p).IsPath :=
      hp.cons hnot
    have hle := hmax x v (Walk.cons ((G.adj_comm _ _).mp hux) p) hp'
    simp only [Walk.length_cons] at hle
    omega
  let L := p.support
  have hL_nodup : L.Nodup := hp.support_nodup
  have hL_chain : L.IsChain G.Adj := walk_support_isChain p
  have hL_len_ge : 3 ≤ L.length := by
    have hsub : insert u (G.neighborFinset u) ⊆ L.toFinset := by
      intro x hx
      rw [Finset.mem_insert] at hx
      rw [List.mem_toFinset]
      rcases hx with rfl | hx
      · exact p.start_mem_support
      · exact hnbr_in x ((G.mem_neighborFinset u x).mp hx)
    have hcard_le := Finset.card_le_card hsub
    have hu_not : u ∉ G.neighborFinset u := G.notMem_neighborFinset_self u
    rw [Finset.card_insert_of_notMem hu_not] at hcard_le
    have hto : L.toFinset.card = L.length := List.toFinset_card_of_nodup hL_nodup
    have hdu := hdeg u
    simp only [SimpleGraph.degree] at hdu
    omega
  have hL0 : L[0]'(by omega) = u := by simp [L]
  have hL1_adj : G.Adj u (L[1]'(by omega)) := by
    have h01 := (List.isChain_iff_getElem.mp hL_chain) 0 (by omega)
    simpa only [hL0] using h01
  have hex_other : ∃ w ∈ G.neighborFinset u, w ≠ L[1]'(by omega) := by
    have h2 : 1 < (G.neighborFinset u).card := by
      have := hdeg u; simp only [SimpleGraph.degree] at this; omega
    exact Finset.exists_mem_ne h2 (L[1]'(by omega))
  obtain ⟨w, hw_mem, hw_ne1⟩ := hex_other
  have huw : G.Adj u w := (G.mem_neighborFinset u w).mp hw_mem
  have hw_in : w ∈ L := hnbr_in w huw
  obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hw_in
  have hj0 : j ≠ 0 := by
    rintro rfl
    rw [hL0] at hj_eq
    exact G.ne_of_adj huw hj_eq
  have hj1 : j ≠ 1 := by
    rintro rfl
    exact hw_ne1 hj_eq.symm
  have hj2 : 2 ≤ j := by omega
  let Cverts := L.take (j + 1)
  have hC_len : Cverts.length = j + 1 := by simp [Cverts]; omega
  have hC_3 : 3 ≤ Cverts.length := by omega
  have hC_nodup : Cverts.Nodup := hL_nodup.sublist (List.take_sublist _ _)
  have hC_chain : Cverts.IsChain G.Adj := hL_chain.take (j + 1)
  have hC_adj : G.Adj (Cverts.getLast (by intro h; simp [h] at hC_3))
      (Cverts.head (by intro h; simp [h] at hC_3)) := by
    rw [List.getLast_eq_getElem, List.head_eq_getElem_zero]
    simp only [Cverts, List.getElem_take, hC_len, Nat.add_sub_cancel, hj_eq, hL0]
    exact (G.adj_comm _ _).mp huw
  exact ⟨⟨Cverts, hC_3, hC_nodup, hC_chain, hC_adj⟩⟩

private lemma exists_hamiltonian_cycle_of_two_regular {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (_hcard : 3 ≤ Fintype.card V) (hdeg2 : ∀ v : V, G.degree v = 2) :
    ∃ C : ListCycle G, C.verts.length = Fintype.card V := by
  have : Nonempty V := hconn.nonempty
  obtain ⟨C⟩ := exists_listCycle_of_two_le_degree G (fun v => by rw [hdeg2 v])
  -- In a connected 2-regular graph, every vertex of a cycle has all its neighbors on the cycle.
  let k := C.verts.length
  have hk : 3 ≤ k := C.three_le
  have hclosed_step : ∀ x ∈ C.verts, ∀ y, G.Adj x y → y ∈ C.verts := by
    intro x hx y hxy
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    let nxt := C.verts[(i + 1) % k]'(Nat.mod_lt _ (by omega))
    let prv := C.verts[(i + k - 1) % k]'(Nat.mod_lt _ (by omega))
    have hne : nxt ≠ prv := by
      intro heq
      have hidx : (i + 1) % k = (i + k - 1) % k :=
        nodup_getElem_inj C.nodup (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) heq
      by_cases hi0 : i = 0
      · subst hi0
        have h1 : (0 + 1) % k = 1 := Nat.mod_eq_of_lt (by omega)
        have h2 : (0 + k - 1) % k = k - 1 := by
          rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
        rw [h1, h2] at hidx
        omega
      · by_cases hil : i + 1 = k
        · have h1 : (i + 1) % k = 0 := by rw [hil, Nat.mod_self]
          have h2 : (i + k - 1) % k = i - 1 := by
            have : i + k - 1 = k + (i - 1) := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [h1, h2] at hidx
          omega
        · have h1 : (i + 1) % k = i + 1 := Nat.mod_eq_of_lt (by omega)
          have h2 : (i + k - 1) % k = i - 1 := by
            have : i + k - 1 = k + (i - 1) := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [h1, h2] at hidx
          omega
    have hadj_nxt : G.Adj C.verts[i] nxt := by
      by_cases hil : i + 1 < k
      · have hm : (i + 1) % k = i + 1 := Nat.mod_eq_of_lt hil
        simpa only [nxt, hm] using (List.isChain_iff_getElem.mp C.chain) i hil
      · have hi_eq : i = k - 1 := by omega
        have hm : (i + 1) % k = 0 := by
          have : i + 1 = k := by omega
          rw [this, Nat.mod_self]
        have hne_c : C.verts ≠ [] := by intro h; simp [k, h] at hk
        have h1 : C.verts[i] = C.verts.getLast hne_c := by
          rw [List.getLast_eq_getElem]; congr 1
        have h2 : nxt = C.verts.head hne_c := by
          rw [List.head_eq_getElem_zero]; simp only [nxt, hm]
        rw [h1, h2]
        exact C.adj_last_head
    have hadj_prv : G.Adj C.verts[i] prv := by
      by_cases hi0 : i = 0
      · subst hi0
        have hm : (0 + k - 1) % k = k - 1 := by
          rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
        have hne_c : C.verts ≠ [] := by intro h; simp [k, h] at hk
        have h1 : C.verts[0] = C.verts.head hne_c := by rw [List.head_eq_getElem_zero]
        have h2 : prv = C.verts.getLast hne_c := by
          rw [List.getLast_eq_getElem]; simp only [prv, hm]; rfl
        rw [h1, h2]
        exact (G.adj_comm _ _).mp C.adj_last_head
      · have hm : (i + k - 1) % k = i - 1 := by
          have : i + k - 1 = k + (i - 1) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        have hadj' := (List.isChain_iff_getElem.mp C.chain) (i - 1) (by omega)
        have h1 : i - 1 + 1 = i := by omega
        have hadj'' : G.Adj C.verts[i - 1] C.verts[i] := by simpa [h1] using hadj'
        simpa only [prv, hm] using (G.adj_comm _ _).mp hadj''
    have hsub : ({nxt, prv} : Finset V) ⊆ G.neighborFinset C.verts[i] := by
      intro z hz
      rw [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [G.mem_neighborFinset]
      rcases hz with rfl | rfl
      · exact hadj_nxt
      · exact hadj_prv
    have heq_set : ({nxt, prv} : Finset V) = G.neighborFinset C.verts[i] := by
      apply Finset.eq_of_subset_of_card_le hsub
      rw [Finset.card_pair hne]
      have := hdeg2 C.verts[i]; simp only [SimpleGraph.degree] at this; omega
    have hy_mem : y ∈ ({nxt, prv} : Finset V) := by
      rw [heq_set, G.mem_neighborFinset]; exact hxy
    rw [Finset.mem_insert, Finset.mem_singleton] at hy_mem
    rcases hy_mem with rfl | rfl <;> exact List.getElem_mem _
  have hwalk_closed : ∀ (a b : V), G.Walk a b → a ∈ C.verts → b ∈ C.verts := by
    intro a b p
    induction p with
    | nil => exact id
    | @cons x y z hxy q ih => intro hx; exact ih (hclosed_step x hx y hxy)
  have h0_mem : C.verts[0]'(by omega) ∈ C.verts := List.getElem_mem _
  have hall : ∀ z : V, z ∈ C.verts := by
    intro z
    obtain ⟨p⟩ := hconn.preconnected (C.verts[0]'(by omega)) z
    exact hwalk_closed _ z p h0_mem
  have hto : C.verts.toFinset = Finset.univ := by
    ext z; simp [hall z]
  refine ⟨C, ?_⟩
  rw [← List.toFinset_card_of_nodup C.nodup, hto, Finset.card_univ]

private lemma exists_longest_listCycle {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V]
    (hdeg : ∀ v : V, 2 ≤ G.degree v) :
    ∃ C : ListCycle G, ∀ C' : ListCycle G, C'.verts.length ≤ C.verts.length := by
  classical
  let S : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter
    fun m => ∃ C : ListCycle G, C.verts.length = m
  have hSne : S.Nonempty := by
    obtain ⟨C0⟩ := exists_listCycle_of_two_le_degree G hdeg
    refine ⟨C0.verts.length, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ⟨C0, rfl⟩⟩⟩
    have := C0.nodup.length_le_card
    omega
  obtain ⟨m, hm_mem, hm_max⟩ := S.exists_max_image id hSne
  obtain ⟨C, hCm⟩ := (Finset.mem_filter.mp hm_mem).2
  refine ⟨C, fun C' => ?_⟩
  have hmem' : C'.verts.length ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ⟨C', rfl⟩⟩
    have := C'.nodup.length_le_card
    omega
  have := hm_max C'.verts.length hmem'
  simpa [hCm] using this

/-! ### Part 3: Watkins's 3-connectivity theorem for vertex-transitive graphs of degree ≥ 3 -/

private def IsVertexCut {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ¬ (G.induce (S : Set V)ᶜ).Preconnected

private noncomputable def compOf {V : Type*} [Fintype V] (G : SimpleGraph V)
    (S : Finset V) (x : V) (hx : x ∉ S) : Finset V := by
  classical
  exact Finset.univ.filter fun y =>
    ∃ hy : y ∉ S, (G.induce (S : Set V)ᶜ).Reachable ⟨x, hx⟩ ⟨y, hy⟩

private lemma mem_compOf_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    {S : Finset V} {x : V} (hx : x ∉ S) {y : V} :
    y ∈ compOf G S x hx ↔ ∃ hy : y ∉ S, (G.induce (S : Set V)ᶜ).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
  classical
  simp [compOf]

private lemma self_mem_compOf {V : Type*} [Fintype V] {G : SimpleGraph V}
    {S : Finset V} {x : V} (hx : x ∉ S) : x ∈ compOf G S x hx :=
  (mem_compOf_iff hx).mpr ⟨hx, Reachable.refl _⟩

private lemma compOf_disjoint {V : Type*} [Fintype V] {G : SimpleGraph V}
    {S : Finset V} {x : V} (hx : x ∉ S) : Disjoint (compOf G S x hx) S := by
  rw [Finset.disjoint_left]
  intro y hy hyS
  obtain ⟨hyn, _⟩ := (mem_compOf_iff hx).mp hy
  exact hyn hyS

private lemma compOf_adj_mem {V : Type*} [Fintype V] {G : SimpleGraph V}
    {S : Finset V} {x : V} (hx : x ∉ S) {y z : V}
    (hy : y ∈ compOf G S x hx) (hz : z ∉ S) (hadj : G.Adj y z) :
    z ∈ compOf G S x hx := by
  obtain ⟨hyn, hreach⟩ := (mem_compOf_iff hx).mp hy
  exact (mem_compOf_iff hx).mpr ⟨hz, hreach.trans (Adj.reachable (show (G.induce (S : Set V)ᶜ).Adj ⟨y, hyn⟩ ⟨z, hz⟩ from hadj))⟩

private lemma compOf_eq_of_mem {V : Type*} [Fintype V] {G : SimpleGraph V}
    {S : Finset V} {x y : V} (hx : x ∉ S) (hy : y ∈ compOf G S x hx) :
    compOf G S y ((mem_compOf_iff hx).mp hy).1 = compOf G S x hx := by
  obtain ⟨hyn, hxy⟩ := (mem_compOf_iff hx).mp hy
  ext z
  simp only [mem_compOf_iff]
  exact ⟨fun ⟨hz, hyz⟩ => ⟨hz, hxy.trans hyz⟩, fun ⟨hz, hxz⟩ => ⟨hz, hxy.symm.trans hxz⟩⟩

/-- If `A` and `B` are nonempty disjoint sets outside `S` and no edge leaves `A` except into `S`,
then `S` is a vertex cut and every component meeting `A` is contained in `A`. -/
private lemma isVertexCut_of_sep {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {A B S : Finset V}
    (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hAS : Disjoint A S) (hBS : Disjoint B S) (hAB : Disjoint A B)
    (hclosed : ∀ u ∈ A, ∀ v, G.Adj u v → v ∈ A ∨ v ∈ S) :
    IsVertexCut G S ∧ ∀ x ∈ A, ∀ (hx : x ∉ S), compOf G S x hx ⊆ A := by
  have hstay : ∀ (u v : {w : V // w ∉ S}), (G.induce (S : Set V)ᶜ).Walk u v → u.1 ∈ A → v.1 ∈ A := by
    intro u v p
    induction p with
    | nil => exact id
    | @cons a b c hab q ih =>
      intro ha
      apply ih
      rcases hclosed a.1 ha b.1 hab with hbA | hbS
      · exact hbA
      · exact (b.2 hbS).elim
  have hsub : ∀ x ∈ A, ∀ (hx : x ∉ S), compOf G S x hx ⊆ A := by
    intro x hxA hxS y hy
    obtain ⟨hyS, ⟨p⟩⟩ := (mem_compOf_iff hxS).mp hy
    exact hstay ⟨x, hxS⟩ ⟨y, hyS⟩ p hxA
  refine ⟨?_, hsub⟩
  intro hpre
  obtain ⟨a, haA⟩ := hAne
  obtain ⟨b, hbB⟩ := hBne
  have haS : a ∉ S := Finset.disjoint_left.mp hAS haA
  have hbS : b ∉ S := Finset.disjoint_left.mp hBS hbB
  obtain ⟨p⟩ := hpre ⟨a, haS⟩ ⟨b, hbS⟩
  have hbA : b ∈ A := hstay ⟨a, haS⟩ ⟨b, hbS⟩ p haA
  exact Finset.disjoint_left.mp hAB hbA hbB

private lemma isVertexCut_image_iso {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (φ : G ≃g G) {S : Finset V} (hS : IsVertexCut G S) :
    IsVertexCut G (S.image φ) := by
  intro hpre
  apply hS
  intro u v
  have hu : φ u.1 ∉ S.image φ := by
    intro h; obtain ⟨x, hx, hEq⟩ := Finset.mem_image.mp h
    exact u.2 (φ.injective hEq ▸ hx)
  have hv : φ v.1 ∉ S.image φ := by
    intro h; obtain ⟨x, hx, hEq⟩ := Finset.mem_image.mp h
    exact v.2 (φ.injective hEq ▸ hx)
  obtain ⟨p⟩ := hpre ⟨φ u.1, hu⟩ ⟨φ v.1, hv⟩
  let f : G.induce ((S.image φ : Finset V) : Set V)ᶜ →g G.induce (S : Set V)ᶜ :=
    { toFun := fun w => ⟨φ.symm w.1, by
        intro hmem
        have : w.1 ∈ S.image φ := by
          rw [← φ.apply_symm_apply w.1]; exact Finset.mem_image_of_mem φ hmem
        exact w.2 this⟩
      map_rel' := fun hadj => by
        show G.Adj (φ.symm _) (φ.symm _)
        exact φ.symm.map_adj_iff.mpr hadj }
  have hreach := (Reachable.map f ⟨p⟩)
  have hu' : f ⟨φ u.1, hu⟩ = u := Subtype.ext (φ.symm_apply_apply u.1)
  have hv' : f ⟨φ v.1, hv⟩ = v := Subtype.ext (φ.symm_apply_apply v.1)
  rwa [hu', hv'] at hreach

private lemma compOf_image_iso {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (φ : G ≃g G) {S : Finset V} {x : V} (hx : x ∉ S)
    (hφx : φ x ∉ S.image φ) :
    compOf G (S.image φ) (φ x) hφx = (compOf G S x hx).image φ := by
  ext y
  let fwd : G.induce (S : Set V)ᶜ →g G.induce ((S.image φ : Finset V) : Set V)ᶜ :=
    { toFun := fun w => ⟨φ w.1, by
        intro h; obtain ⟨z, hz, hEq⟩ := Finset.mem_image.mp h
        exact w.2 (φ.injective hEq ▸ hz)⟩
      map_rel' := fun hadj => φ.map_adj_iff.mpr hadj }
  let bwd : G.induce ((S.image φ : Finset V) : Set V)ᶜ →g G.induce (S : Set V)ᶜ :=
    { toFun := fun w => ⟨φ.symm w.1, by
        intro h; have : w.1 ∈ S.image φ := by
          rw [← φ.apply_symm_apply w.1]; exact Finset.mem_image_of_mem φ h
        exact w.2 this⟩
      map_rel' := fun hadj => φ.symm.map_adj_iff.mpr hadj }
  constructor
  · intro hy_mem
    obtain ⟨hy, hreach⟩ := (mem_compOf_iff hφx).mp hy_mem
    have hreach' := hreach.map bwd
    have hx' : bwd ⟨φ x, hφx⟩ = ⟨x, hx⟩ := Subtype.ext (φ.symm_apply_apply x)
    rw [hx'] at hreach'
    rw [Finset.mem_image]
    refine ⟨φ.symm y, (mem_compOf_iff hx).mpr ⟨(bwd ⟨y, hy⟩).2, hreach'⟩, φ.apply_symm_apply y⟩
  · intro hy_img
    rw [Finset.mem_image] at hy_img
    obtain ⟨z, hz, rfl⟩ := hy_img
    obtain ⟨hzS, hreach⟩ := (mem_compOf_iff hx).mp hz
    have hreach' := hreach.map fwd
    exact (mem_compOf_iff hφx).mpr ⟨(fwd ⟨z, hzS⟩).2, hreach'⟩

/-- **Watkins's 3-connectivity theorem**: Every finite, connected, non-complete, vertex-transitive
graph of degree at least 3 is 3-connected (removing any set of at most 2 vertices leaves a
preconnected graph). -/
private lemma three_connected_of_vt_deg_ge_three {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (htrans : IsVertexTransitive G)
    (hnotcomp : ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v)
    (hdeg : ∀ v : V, 3 ≤ G.degree v) :
    ∀ S : Finset V, S.card ≤ 2 → (G.induce (S : Set V)ᶜ).Preconnected := by
  classical
  -- Step 1: Existence of a vertex cut (since G is not complete)
  have hex_cut : ∃ S : Finset V, IsVertexCut G S := by
    obtain ⟨u, v, huv, hnadj⟩ := hnotcomp
    let S : Finset V := Finset.univ.erase u |>.erase v
    refine ⟨S, ?_⟩
    intro hpre
    have huS : u ∉ S := by simp [S, huv]
    have hvS : v ∉ S := by simp [S]
    obtain ⟨p⟩ := hpre ⟨u, huS⟩ ⟨v, hvS⟩
    cases p with
    | nil => exact huv rfl
    | @cons _ b _ hab _ =>
      have hb_ne_u : b.1 ≠ u := G.ne_of_adj hab |>.symm
      have hb_eq_v : b.1 = v := by
        by_contra hne
        have : b.1 ∈ S := by simp [S, hb_ne_u, hne]
        exact b.2 this
      exact hnadj (hb_eq_v ▸ hab)
  -- Step 2: Minimum cut size κ and minimum atom size a
  let cutSizes : Finset ℕ := (Finset.univ : Finset (Finset V)).image Finset.card
  let validCuts : Finset (Finset V) := Finset.univ.filter (fun S => IsVertexCut G S)
  have hvalid_ne : validCuts.Nonempty := by
    obtain ⟨S, hS⟩ := hex_cut
    exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩⟩
  obtain ⟨S₀, hS₀_mem, hS₀_min⟩ := validCuts.exists_min_image Finset.card hvalid_ne
  let κ : ℕ := S₀.card
  have hκ_min : ∀ S : Finset V, IsVertexCut G S → κ ≤ S.card := fun S hS =>
    hS₀_min S (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩)
  have hκ_pos : 1 ≤ κ := by
    by_contra h0
    have hS₀_empty : S₀ = ∅ := Finset.card_eq_zero.mp (by omega)
    have hcut0 : IsVertexCut G ∅ := hS₀_empty ▸ (Finset.mem_filter.mp hS₀_mem).2
    apply hcut0
    intro u v
    obtain ⟨p⟩ := hconn.preconnected u.1 v.1
    let emb : G →g G.induce ((∅ : Finset V) : Set V)ᶜ :=
      { toFun := fun w => ⟨w, by simp⟩
        map_rel' := id }
    have hreach := (Reachable.map emb ⟨p⟩)
    exact hreach
  -- Define "A is a component of G - S"
  let IsComp (S A : Finset V) : Prop := ∃ (x : V) (hx : x ∉ S), A = compOf G S x hx
  -- Every vertex cut has a component, and its complement outside S is nonempty
  have hcut_has_comp : ∀ S : Finset V, IsVertexCut G S → ∃ A, IsComp S A := by
    intro S hS
    by_contra hnone
    apply hS
    intro u _
    exact (hnone ⟨compOf G S u.1 u.2, u.1, u.2, rfl⟩).elim
  let atomCands : Finset (Finset V) := Finset.univ.filter fun A =>
    ∃ S : Finset V, IsVertexCut G S ∧ S.card = κ ∧ IsComp S A
  have hatomCands_ne : atomCands.Nonempty := by
    obtain ⟨A, hA⟩ := hcut_has_comp S₀ (Finset.mem_filter.mp hS₀_mem).2
    exact ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ A, S₀, (Finset.mem_filter.mp hS₀_mem).2, rfl, hA⟩⟩
  obtain ⟨A₀, hA₀_mem, hA₀_min⟩ := atomCands.exists_min_image Finset.card hatomCands_ne
  let a : ℕ := A₀.card
  let IsAtom (A S : Finset V) : Prop :=
    IsVertexCut G S ∧ S.card = κ ∧ IsComp S A ∧ A.card = a
  have ha_min : ∀ (S A : Finset V), IsVertexCut G S → S.card = κ → IsComp S A → a ≤ A.card := by
    intro S A hS hSk hA
    exact hA₀_min A (Finset.mem_filter.mpr ⟨Finset.mem_univ A, S, hS, hSk, hA⟩)
  -- Helper: properties of a component A of a minimum cut S
  have hcomp_props : ∀ {S A : Finset V}, IsVertexCut G S → S.card = κ → IsComp S A →
      A.Nonempty ∧ Disjoint A S ∧
      (∀ u ∈ A, ∀ v, G.Adj u v → v ∈ A ∨ v ∈ S) ∧
      (∀ u ∈ (A ∪ S)ᶜ, ∀ v, G.Adj u v → v ∈ (A ∪ S)ᶜ ∨ v ∈ S) ∧
      a ≤ ((A ∪ S)ᶜ).card := by
    rintro S A hS hSk ⟨x, hxS, rfl⟩
    have hne : (compOf G S x hxS).Nonempty := ⟨x, self_mem_compOf hxS⟩
    have hdisj : Disjoint (compOf G S x hxS) S := compOf_disjoint hxS
    have hclA : ∀ u ∈ compOf G S x hxS, ∀ v, G.Adj u v → v ∈ compOf G S x hxS ∨ v ∈ S := by
      intro u hu v huv
      by_cases hvS : v ∈ S
      · exact Or.inr hvS
      · exact Or.inl (compOf_adj_mem hxS hu hvS huv)
    have hclBar : ∀ u ∈ (compOf G S x hxS ∪ S)ᶜ, ∀ v, G.Adj u v →
        v ∈ (compOf G S x hxS ∪ S)ᶜ ∨ v ∈ S := by
      intro u hu v huv
      by_cases hvS : v ∈ S
      · exact Or.inr hvS
      · left
        rw [Finset.mem_compl, Finset.mem_union] at hu ⊢
        push Not at hu ⊢
        refine ⟨?_, hvS⟩
        intro hvA
        exact hu.1 (compOf_adj_mem hxS hvA hu.2 ((G.adj_comm _ _).mp huv))
    have hbar_ge : a ≤ ((compOf G S x hxS ∪ S)ᶜ).card := by
      have hex_bar : ∃ z : V, z ∈ (compOf G S x hxS ∪ S)ᶜ := by
        by_contra hnone
        push Not at hnone
        apply hS
        intro u v
        have huA : u.1 ∈ compOf G S x hxS := by
          have := hnone u.1; simp only [Finset.mem_compl, Finset.mem_union, not_or, not_and] at this
          by_contra hnot; exact this hnot u.2
        have hvA : v.1 ∈ compOf G S x hxS := by
          have := hnone v.1; simp only [Finset.mem_compl, Finset.mem_union, not_or, not_and] at this
          by_contra hnot; exact this hnot v.2
        obtain ⟨_, hxu⟩ := (mem_compOf_iff hxS).mp huA
        obtain ⟨_, hxv⟩ := (mem_compOf_iff hxS).mp hvA
        exact hxu.symm.trans hxv
      obtain ⟨z, hz⟩ := hex_bar
      have hz' := hz
      rw [Finset.mem_compl, Finset.mem_union] at hz'
      push Not at hz'
      have hsub_bar : compOf G S z hz'.2 ⊆ (compOf G S x hxS ∪ S)ᶜ := by
        intro w hw
        rw [Finset.mem_compl, Finset.mem_union]
        push Not
        obtain ⟨hwS, hzw⟩ := (mem_compOf_iff hz'.2).mp hw
        refine ⟨?_, hwS⟩
        intro hwA
        obtain ⟨_, hxw⟩ := (mem_compOf_iff hxS).mp hwA
        exact hz'.1 ((mem_compOf_iff hxS).mpr ⟨hz'.2, hxw.trans hzw.symm⟩)
      exact (ha_min S (compOf G S z hz'.2) hS hSk ⟨z, hz'.2, rfl⟩).trans (Finset.card_le_card hsub_bar)
    exact ⟨hne, hdisj, hclA, hclBar, hbar_ge⟩
  have ha_pos : 1 ≤ a := by
    obtain ⟨S, hS, hSk, hA⟩ := (Finset.mem_filter.mp hA₀_mem).2
    have hne := (hcomp_props hS hSk hA).1
    exact Finset.card_pos.mpr hne
  -- Helper: small separated set forces separator size ≥ κ + 1
  have hsep_small : ∀ (X Y T : Finset V), X.Nonempty → Y.Nonempty →
      Disjoint X T → Disjoint Y T → Disjoint X Y →
      (∀ u ∈ X, ∀ v, G.Adj u v → v ∈ X ∨ v ∈ T) → X.card < a → κ + 1 ≤ T.card := by
    intro X Y T hXne hYne hXT hYT hXY hcl hXlt
    have ⟨hTcut, hsub⟩ := isVertexCut_of_sep hXne hYne hXT hYT hXY hcl
    have hge : κ ≤ T.card := hκ_min T hTcut
    by_contra hlt
    have hTeq : T.card = κ := by omega
    obtain ⟨x, hxX⟩ := hXne
    have hxT : x ∉ T := Finset.disjoint_left.mp hXT hxX
    have hcomp_le : (compOf G T x hxT).card ≤ X.card := Finset.card_le_card (hsub x hxX hxT)
    have hcomp_ge : a ≤ (compOf G T x hxT).card := ha_min T _ hTcut hTeq ⟨x, hxT, rfl⟩
    omega
  -- Helper: disjoint triple partition cardinality sum
  have htri_sum : ∀ (P Q R X : Finset V),
      Disjoint P Q → Disjoint P R → Disjoint Q R → P ∪ Q ∪ R = Finset.univ →
      (X ∩ P).card + (X ∩ Q).card + (X ∩ R).card = X.card := by
    intro P Q R X hPQ hPR hQR huniv
    have h1 : Disjoint (X ∩ P) (X ∩ Q) := hPQ.mono Finset.inter_subset_right Finset.inter_subset_right
    have h2 : Disjoint (X ∩ P ∪ X ∩ Q) (X ∩ R) := by
      rw [Finset.disjoint_union_left]
      exact ⟨hPR.mono Finset.inter_subset_right Finset.inter_subset_right,
             hQR.mono Finset.inter_subset_right Finset.inter_subset_right⟩
    rw [← Finset.card_union_of_disjoint h1, ← Finset.card_union_of_disjoint h2]
    congr 1
    ext z
    have hmem : z ∈ P ∪ Q ∪ R := huniv ▸ Finset.mem_univ z
    simp only [Finset.mem_union, Finset.mem_inter] at hmem ⊢
    tauto
  -- Watkins Lemma 1: Distinct atoms are disjoint
  have watkins_disjoint : ∀ {A S_A B S_B : Finset V},
      IsAtom A S_A → IsAtom B S_B → A ≠ B → Disjoint A B := by
    intro A S_A B S_B ⟨hSA_cut, hSA_k, hA_comp, hA_a⟩ ⟨hSB_cut, hSB_k, hB_comp, hB_a⟩ hne
    by_contra hnotdisj
    rw [Finset.not_disjoint_iff] at hnotdisj
    obtain ⟨w₀, hw₀A, hw₀B⟩ := hnotdisj
    have ⟨hAne, hAS, hclA, hclAbar, hAbar_ge⟩ := hcomp_props hSA_cut hSA_k hA_comp
    have ⟨hBne, hBS, hclB, hclBbar, hBbar_ge⟩ := hcomp_props hSB_cut hSB_k hB_comp
    let Abar := (A ∪ S_A)ᶜ
    let Bbar := (B ∪ S_B)ᶜ
    change a ≤ Abar.card at hAbar_ge
    change a ≤ Bbar.card at hBbar_ge
    have hA_Abar : Disjoint A Abar := by
      rw [Finset.disjoint_left]; intro z hz; simp [Abar, hz]
    have hS_Abar : Disjoint S_A Abar := by
      rw [Finset.disjoint_left]; intro z hz; simp [Abar, hz]
    have hA_univ : A ∪ S_A ∪ Abar = Finset.univ := by
      ext z; simp [Abar]; tauto
    have hB_Bbar : Disjoint B Bbar := by
      rw [Finset.disjoint_left]; intro z hz; simp [Bbar, hz]
    have hS_Bbar : Disjoint S_B Bbar := by
      rw [Finset.disjoint_left]; intro z hz; simp [Bbar, hz]
    have hB_univ : B ∪ S_B ∪ Bbar = Finset.univ := by
      ext z; simp [Bbar]; tauto
    let T₁ := (A ∩ S_B) ∪ (S_A ∩ S_B) ∪ (S_A ∩ B)
    let T₂ := (Abar ∩ S_B) ∪ (S_A ∩ S_B) ∪ (S_A ∩ Bbar)
    have hT1_card : T₁.card = (A ∩ S_B).card + (S_A ∩ S_B).card + (S_A ∩ B).card := by
      have d1 : Disjoint (A ∩ S_B) (S_A ∩ S_B) :=
        hAS.mono Finset.inter_subset_left Finset.inter_subset_left
      have d2 : Disjoint ((A ∩ S_B) ∪ (S_A ∩ S_B)) (S_A ∩ B) := by
        rw [Finset.disjoint_union_left]
        exact ⟨hAS.mono Finset.inter_subset_left Finset.inter_subset_left,
               hBS.symm.mono Finset.inter_subset_right Finset.inter_subset_right⟩
      rw [Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1]
    have hT2_card : T₂.card = (Abar ∩ S_B).card + (S_A ∩ S_B).card + (S_A ∩ Bbar).card := by
      have d1 : Disjoint (Abar ∩ S_B) (S_A ∩ S_B) :=
        hS_Abar.symm.mono Finset.inter_subset_left Finset.inter_subset_left
      have d2 : Disjoint ((Abar ∩ S_B) ∪ (S_A ∩ S_B)) (S_A ∩ Bbar) := by
        rw [Finset.disjoint_union_left]
        exact ⟨hS_Abar.symm.mono Finset.inter_subset_left Finset.inter_subset_left,
               hS_Bbar.mono Finset.inter_subset_right Finset.inter_subset_right⟩
      rw [Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1]
    have hT_sum : T₁.card + T₂.card = 2 * κ := by
      have h1 := htri_sum B S_B Bbar S_A hBS hB_Bbar hS_Bbar hB_univ
      have h2 := htri_sum A S_A Abar S_B hAS hA_Abar hS_Abar hA_univ
      have hc1 : (S_B ∩ A).card = (A ∩ S_B).card := by rw [Finset.inter_comm]
      have hc2 : (S_B ∩ S_A).card = (S_A ∩ S_B).card := by rw [Finset.inter_comm]
      have hc3 : (S_B ∩ Abar).card = (Abar ∩ S_B).card := by rw [Finset.inter_comm]
      omega
    -- T₁ separates A ∩ B from Abar ∪ Bbar, and |A ∩ B| < a
    have hAB_lt : (A ∩ B).card < a := by
      have hle : (A ∩ B).card ≤ A.card := Finset.card_le_card Finset.inter_subset_left
      by_contra hge
      have heq1 : A ∩ B = A := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      have heq2 : A ∩ B = B := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      exact hne (heq1.symm.trans heq2)
    have hT1_ge : κ + 1 ≤ T₁.card := by
      apply hsep_small (A ∩ B) (Abar ∪ Bbar) T₁ ⟨w₀, Finset.mem_inter.mpr ⟨hw₀A, hw₀B⟩⟩
      · have : Abar.Nonempty := Finset.card_pos.mp (by omega)
        exact this.mono Finset.subset_union_left
      · rw [Finset.disjoint_left]; intro z hz
        simp only [Finset.mem_inter, Finset.mem_union, T₁] at hz ⊢
        rintro ((⟨_, h⟩ | ⟨h, _⟩) | ⟨h, _⟩)
        · exact Finset.disjoint_left.mp hBS hz.2 h
        · exact Finset.disjoint_left.mp hAS hz.1 h
        · exact Finset.disjoint_left.mp hAS hz.1 h
      · rw [Finset.disjoint_left]; intro z hz
        simp only [Finset.mem_union, Finset.mem_inter, T₁, Abar, Bbar, Finset.mem_compl, not_or] at hz ⊢
        tauto
      · rw [Finset.disjoint_left]; intro z hz
        simp only [Finset.mem_inter, Finset.mem_union, Abar, Bbar, Finset.mem_compl] at hz ⊢
        tauto
      · intro u hu v huv
        rw [Finset.mem_inter] at hu
        rcases hclA u hu.1 v huv with hvA | hvSA <;>
        rcases hclB u hu.2 v huv with hvB | hvSB
        · exact Or.inl (Finset.mem_inter.mpr ⟨hvA, hvB⟩)
        · exact Or.inr (by simp [T₁, hvA, hvSB])
        · exact Or.inr (by simp [T₁, hvSA, hvB])
        · exact Or.inr (by simp [T₁, hvSA, hvSB])
      · exact hAB_lt
    have hT2_lt : T₂.card < κ := by omega
    -- Hence Abar ∩ Bbar must be empty
    have hbar_empty : Abar ∩ Bbar = ∅ := by
      by_contra hne_bar
      have hne' : (Abar ∩ Bbar).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne_bar
      have hT2_cut : IsVertexCut G T₂ := (isVertexCut_of_sep (A := Abar ∩ Bbar) (B := A ∪ B) (S := T₂)
        hne' ⟨w₀, Finset.mem_union_left _ hw₀A⟩
        (by
          rw [Finset.disjoint_left]; intro z hz
          simp only [Finset.mem_inter, Finset.mem_union, T₂] at hz ⊢
          rintro ((⟨_, h⟩ | ⟨h, _⟩) | ⟨h, _⟩)
          · exact Finset.disjoint_left.mp hS_Bbar h hz.2
          · exact Finset.disjoint_left.mp hS_Abar h hz.1
          · exact Finset.disjoint_left.mp hS_Abar h hz.1)
        (by
          rw [Finset.disjoint_left]; intro z hz
          simp only [Finset.mem_union, Finset.mem_inter, T₂] at hz ⊢
          rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩)
          · rcases hz with hA' | hB'
            · exact Finset.disjoint_left.mp hA_Abar hA' h1
            · exact Finset.disjoint_left.mp hBS hB' h2
          · rcases hz with hA' | hB'
            · exact Finset.disjoint_left.mp hAS hA' h1
            · exact Finset.disjoint_left.mp hBS hB' h2
          · rcases hz with hA' | hB'
            · exact Finset.disjoint_left.mp hAS hA' h1
            · exact Finset.disjoint_left.mp hB_Bbar hB' h2)
        (by
          rw [Finset.disjoint_left]; intro z hz
          simp only [Finset.mem_inter, Finset.mem_union, Abar, Bbar, Finset.mem_compl] at hz ⊢
          tauto)
        (by
          intro u hu v huv
          rw [Finset.mem_inter] at hu
          rcases hclAbar u hu.1 v huv with hvAb | hvSA <;>
          rcases hclBbar u hu.2 v huv with hvBb | hvSB
          · exact Or.inl (Finset.mem_inter.mpr ⟨hvAb, hvBb⟩)
          · exact Or.inr (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvAb, hvSB⟩)))
          · exact Or.inr (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hvSA, hvBb⟩))
          · exact Or.inr (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hvSA, hvSB⟩))))).1
      have := hκ_min T₂ hT2_cut
      omega
    -- Counting with Abar ∩ Bbar = ∅ gives T₂.card ≥ 2 * (A ∩ B).card + T₁.card > T₁.card, contradiction
    have hA_sum := htri_sum B S_B Bbar A hBS hB_Bbar hS_Bbar hB_univ
    have hB_sum := htri_sum A S_A Abar B hAS hA_Abar hS_Abar hA_univ
    have hAbar_sum := htri_sum B S_B Bbar Abar hBS hB_Bbar hS_Bbar hB_univ
    have hBbar_sum := htri_sum A S_A Abar Bbar hAS hA_Abar hS_Abar hA_univ
    have hzero : (Abar ∩ Bbar).card = 0 := by rw [hbar_empty, Finset.card_empty]
    have hzero' : (Bbar ∩ Abar).card = 0 := by rw [Finset.inter_comm, hbar_empty, Finset.card_empty]
    have hAB_pos : 1 ≤ (A ∩ B).card := Finset.card_pos.mpr ⟨w₀, Finset.mem_inter.mpr ⟨hw₀A, hw₀B⟩⟩
    have hc_BA : (B ∩ A).card = (A ∩ B).card := by rw [Finset.inter_comm]
    have hc_BSA : (B ∩ S_A).card = (S_A ∩ B).card := by rw [Finset.inter_comm]
    have hc_BAb : (B ∩ Abar).card = (Abar ∩ B).card := by rw [Finset.inter_comm]
    have hc_BbA : (Bbar ∩ A).card = (A ∩ Bbar).card := by rw [Finset.inter_comm]
    have hc_BbSA : (Bbar ∩ S_A).card = (S_A ∩ Bbar).card := by rw [Finset.inter_comm]
    omega
  -- Watkins Lemma 2: If A, B are disjoint atoms and (B ∩ S_A).Nonempty, then B ⊆ S_A ∨ A ⊆ S_B
  have watkins_sub : ∀ {A S_A B S_B : Finset V},
      IsAtom A S_A → IsAtom B S_B → Disjoint A B → (B ∩ S_A).Nonempty →
      B ⊆ S_A ∨ A ⊆ S_B := by
    intro A S_A B S_B ⟨hSA_cut, hSA_k, hA_comp, hA_a⟩ ⟨hSB_cut, hSB_k, hB_comp, hB_a⟩ hAB hBSA_ne
    by_cases hBsub : B ⊆ S_A
    · exact Or.inl hBsub
    · right
      have ⟨hAne, hAS, hclA, hclAbar, _⟩ := hcomp_props hSA_cut hSA_k hA_comp
      have ⟨hBne, hBS, hclB, hclBbar, _⟩ := hcomp_props hSB_cut hSB_k hB_comp
      let Abar := (A ∪ S_A)ᶜ
      let Bbar := (B ∪ S_B)ᶜ
      have hA_Abar : Disjoint A Abar := by
        rw [Finset.disjoint_left]; intro z hz; simp [Abar, hz]
      have hS_Abar : Disjoint S_A Abar := by
        rw [Finset.disjoint_left]; intro z hz; simp [Abar, hz]
      have hA_univ : A ∪ S_A ∪ Abar = Finset.univ := by ext z; simp [Abar]; tauto
      have hB_Bbar : Disjoint B Bbar := by
        rw [Finset.disjoint_left]; intro z hz; simp [Bbar, hz]
      have hS_Bbar : Disjoint S_B Bbar := by
        rw [Finset.disjoint_left]; intro z hz; simp [Bbar, hz]
      have hB_univ : B ∪ S_B ∪ Bbar = Finset.univ := by ext z; simp [Bbar]; tauto
      have hB_Abar_ne : (Abar ∩ B).Nonempty := by
        rw [Finset.not_subset] at hBsub
        obtain ⟨b, hbB, hbSA⟩ := hBsub
        have hbA : b ∉ A := Finset.disjoint_right.mp hAB hbB
        exact ⟨b, Finset.mem_inter.mpr ⟨by simp [Abar, hbA, hbSA], hbB⟩⟩
      let U₁ := (Abar ∩ S_B) ∪ (S_A ∩ S_B) ∪ (S_A ∩ B)
      let U₂ := (A ∩ S_B) ∪ (S_A ∩ S_B) ∪ (S_A ∩ Bbar)
      have hU1_card : U₁.card = (Abar ∩ S_B).card + (S_A ∩ S_B).card + (S_A ∩ B).card := by
        have d1 : Disjoint (Abar ∩ S_B) (S_A ∩ S_B) :=
          hS_Abar.symm.mono Finset.inter_subset_left Finset.inter_subset_left
        have d2 : Disjoint ((Abar ∩ S_B) ∪ (S_A ∩ S_B)) (S_A ∩ B) := by
          rw [Finset.disjoint_union_left]
          exact ⟨hS_Abar.symm.mono Finset.inter_subset_left Finset.inter_subset_left,
                 hBS.symm.mono Finset.inter_subset_right Finset.inter_subset_right⟩
        rw [Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1]
      have hU2_card : U₂.card = (A ∩ S_B).card + (S_A ∩ S_B).card + (S_A ∩ Bbar).card := by
        have d1 : Disjoint (A ∩ S_B) (S_A ∩ S_B) :=
          hAS.mono Finset.inter_subset_left Finset.inter_subset_left
        have d2 : Disjoint ((A ∩ S_B) ∪ (S_A ∩ S_B)) (S_A ∩ Bbar) := by
          rw [Finset.disjoint_union_left]
          exact ⟨hAS.mono Finset.inter_subset_left Finset.inter_subset_left,
                 hS_Bbar.mono Finset.inter_subset_right Finset.inter_subset_right⟩
        rw [Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1]
      have hU_sum : U₁.card + U₂.card = 2 * κ := by
        have h1 := htri_sum B S_B Bbar S_A hBS hB_Bbar hS_Bbar hB_univ
        have h2 := htri_sum A S_A Abar S_B hAS hA_Abar hS_Abar hA_univ
        have hc1 : (S_B ∩ A).card = (A ∩ S_B).card := by rw [Finset.inter_comm]
        have hc2 : (S_B ∩ S_A).card = (S_A ∩ S_B).card := by rw [Finset.inter_comm]
        have hc3 : (S_B ∩ Abar).card = (Abar ∩ S_B).card := by rw [Finset.inter_comm]
        omega
      have hAbB_lt : (Abar ∩ B).card < a := by
        obtain ⟨s, hs⟩ := hBSA_ne
        rw [Finset.mem_inter] at hs
        have hlt : Abar ∩ B ⊂ B := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.inter_subset_right, fun heq => ?_⟩
          have : s ∈ Abar ∩ B := heq.symm ▸ hs.1
          rw [Finset.mem_inter] at this
          exact Finset.disjoint_left.mp hS_Abar hs.2 this.1
        have := Finset.card_lt_card hlt
        omega
      have hU1_ge : κ + 1 ≤ U₁.card := by
        apply hsep_small (Abar ∩ B) A U₁ hB_Abar_ne hAne
        · rw [Finset.disjoint_left]; intro z hz
          simp only [Finset.mem_inter, Finset.mem_union, U₁] at hz ⊢
          rintro ((⟨_, h⟩ | ⟨h, _⟩) | ⟨h, _⟩)
          · exact Finset.disjoint_left.mp hBS hz.2 h
          · exact Finset.disjoint_left.mp hS_Abar h hz.1
          · exact Finset.disjoint_left.mp hS_Abar h hz.1
        · rw [Finset.disjoint_left]; intro z hzA
          simp only [Finset.mem_union, Finset.mem_inter, U₁]
          rintro ((⟨h1, _⟩ | ⟨h1, _⟩) | ⟨h1, _⟩)
          · exact Finset.disjoint_left.mp hA_Abar hzA h1
          · exact Finset.disjoint_left.mp hAS hzA h1
          · exact Finset.disjoint_left.mp hAS hzA h1
        · rw [Finset.disjoint_left]; intro z hz hzA
          exact Finset.disjoint_left.mp hA_Abar hzA (Finset.mem_inter.mp hz).1
        · intro u hu v huv
          rw [Finset.mem_inter] at hu
          rcases hclAbar u hu.1 v huv with hvAb | hvSA <;>
          rcases hclB u hu.2 v huv with hvB | hvSB
          · exact Or.inl (Finset.mem_inter.mpr ⟨hvAb, hvB⟩)
          · exact Or.inr (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvAb, hvSB⟩)))
          · exact Or.inr (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hvSA, hvB⟩))
          · exact Or.inr (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hvSA, hvSB⟩)))
        · exact hAbB_lt
      have hU2_lt : U₂.card < κ := by omega
      -- Hence A ∩ Bbar must be empty
      have hABbar_empty : A ∩ Bbar = ∅ := by
        by_contra hne_ab
        have hne' : (A ∩ Bbar).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne_ab
        have hU2_cut : IsVertexCut G U₂ := (isVertexCut_of_sep (A := A ∩ Bbar) (B := B) (S := U₂)
          hne' hBne
          (by
            rw [Finset.disjoint_left]; intro z hz
            simp only [Finset.mem_inter, Finset.mem_union, U₂] at hz ⊢
            rintro ((⟨_, h⟩ | ⟨h, _⟩) | ⟨h, _⟩)
            · exact Finset.disjoint_left.mp hS_Bbar h hz.2
            · exact Finset.disjoint_left.mp hAS hz.1 h
            · exact Finset.disjoint_left.mp hAS hz.1 h)
          (by
            rw [Finset.disjoint_left]; intro z hzB
            simp only [Finset.mem_union, Finset.mem_inter, U₂]
            rintro ((⟨_, h2⟩ | ⟨_, h2⟩) | ⟨_, h2⟩)
            · exact Finset.disjoint_left.mp hBS hzB h2
            · exact Finset.disjoint_left.mp hBS hzB h2
            · exact Finset.disjoint_left.mp hB_Bbar hzB h2)
          (by
            rw [Finset.disjoint_left]; intro z hz hzB
            exact Finset.disjoint_left.mp hAB (Finset.mem_inter.mp hz).1 hzB)
          (by
            intro u hu v huv
            rw [Finset.mem_inter] at hu
            rcases hclA u hu.1 v huv with hvA | hvSA <;>
            rcases hclBbar u hu.2 v huv with hvBb | hvSB
            · exact Or.inl (Finset.mem_inter.mpr ⟨hvA, hvBb⟩)
            · exact Or.inr (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvA, hvSB⟩)))
            · exact Or.inr (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hvSA, hvBb⟩))
            · exact Or.inr (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hvSA, hvSB⟩))))).1
        have := hκ_min U₂ hU2_cut
        omega
      intro z hzA
      have hzB : z ∉ B := Finset.disjoint_left.mp hAB hzA
      have hzBb : z ∉ Bbar := by
        intro hmem
        have : z ∈ A ∩ Bbar := Finset.mem_inter.mpr ⟨hzA, hmem⟩
        rw [hABbar_empty] at this
        exact Finset.notMem_empty z this
      have hmem_u : z ∈ B ∪ S_B ∪ Bbar := hB_univ ▸ Finset.mem_univ z
      simp only [Finset.mem_union] at hmem_u
      tauto
  -- Step 3: Deduce a ≤ κ using vertex-transitivity
  obtain ⟨S_A, hSA_cut, hSA_k, hA0_comp⟩ := (Finset.mem_filter.mp hA₀_mem).2
  have hA0_atom : IsAtom A₀ S_A := ⟨hSA_cut, hSA_k, hA0_comp, rfl⟩
  have ⟨hA0_ne, hA0_S, hclA0, hclA0bar, hA0bar_ge⟩ := hcomp_props hSA_cut hSA_k hA0_comp
  have ha_le_k : a ≤ κ := by
    obtain ⟨u, huA⟩ := hA0_ne
    obtain ⟨s, hsSA⟩ := Finset.card_pos.mp (by omega : 0 < S_A.card)
    obtain ⟨φ, hφ⟩ := htrans u s
    let B := A₀.image φ
    let S_B := S_A.image φ
    have hB_atom : IsAtom B S_B := by
      obtain ⟨x₀, hx₀, hA0_eq⟩ := hA0_comp
      have hφx₀ : φ x₀ ∉ S_B := by
        intro h; obtain ⟨z, hz, heq⟩ := Finset.mem_image.mp h
        exact hx₀ (φ.injective heq ▸ hz)
      refine ⟨isVertexCut_image_iso φ hSA_cut,
              by rw [Finset.card_image_of_injective _ φ.injective, hSA_k],
              ⟨φ x₀, hφx₀, by rw [compOf_image_iso φ hx₀ hφx₀, ← hA0_eq]⟩,
              by rw [Finset.card_image_of_injective _ φ.injective]⟩
    have hsB : s ∈ B := hφ ▸ Finset.mem_image_of_mem φ huA
    have hne : A₀ ≠ B := by
      intro heq
      have hsA : s ∈ A₀ := heq ▸ hsB
      exact Finset.disjoint_left.mp hA0_S hsA hsSA
    have hdisj : Disjoint A₀ B := watkins_disjoint hA0_atom hB_atom hne
    rcases watkins_sub hA0_atom hB_atom hdisj ⟨s, Finset.mem_inter.mpr ⟨hsB, hsSA⟩⟩ with h1 | h2
    · have := Finset.card_le_card h1
      rw [hB_atom.2.2.2, hSA_k] at this; exact this
    · have := Finset.card_le_card h2
      rw [hB_atom.2.1] at this; exact this
  -- Step 4: Show κ ≥ 3 (ruling out κ = 1 and κ = 2)
  have hκ_ge3 : 3 ≤ κ := by
    obtain ⟨u₁, hu₁⟩ := hA0_ne
    have hdeg_le : G.degree u₁ ≤ (a - 1) + κ := by
      have hsub : G.neighborFinset u₁ ⊆ (A₀.erase u₁) ∪ S_A := by
        intro v hv
        have huv : G.Adj u₁ v := (G.mem_neighborFinset u₁ v).mp hv
        have hne : v ≠ u₁ := (G.ne_of_adj huv).symm
        rcases hclA0 u₁ hu₁ v huv with hvA | hvS
        · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne, hvA⟩)
        · exact Finset.mem_union_right _ hvS
      have hc := Finset.card_le_card hsub
      have hc2 := Finset.card_union_le (A₀.erase u₁) S_A
      have hc3 : (A₀.erase u₁).card = a - 1 := Finset.card_erase_of_mem hu₁
      simp only [SimpleGraph.degree]
      omega
    have hdu₁ : 3 ≤ G.degree u₁ := hdeg u₁
    by_contra hlt
    have hκ_le2 : κ ≤ 2 := by omega
    -- If κ = 1, a ≤ 1 so d ≤ 1, contradiction. If κ = 2 and a = 1, d ≤ 2, contradiction.
    have hκ2 : κ = 2 := by omega
    have ha2 : a = 2 := by omega
    have hdu₁_eq3 : G.degree u₁ = 3 := by omega
    have hall3 : ∀ v : V, G.degree v = 3 := fun v =>
      (degree_eq_of_vt G htrans v u₁).trans hdu₁_eq3
    -- Write A₀ = {u₁, u₂} and S_A = {s₁, s₂}
    obtain ⟨u₂, hu₂_mem⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hu₁]; omega : 0 < (A₀.erase u₁).card)
    have ⟨hu₂_ne, hu₂A⟩ := Finset.mem_erase.mp hu₂_mem
    have hA0_eq : A₀ = {u₁, u₂} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        rw [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      · rw [Finset.card_pair hu₂_ne.symm]; omega
    obtain ⟨s₁, s₂, hs_ne, hSA_eq⟩ := Finset.card_eq_two.mp (hSA_k.trans hκ2)
    have hSA_s1 : s₁ ∈ S_A := by rw [hSA_eq]; simp
    have hSA_s2 : s₂ ∈ S_A := by rw [hSA_eq]; simp
    -- N(u₁) = {u₂, s₁, s₂} and N(u₂) = {u₁, s₁, s₂}
    have hNu1_eq : G.neighborFinset u₁ = {u₂, s₁, s₂} := by
      have hsub : G.neighborFinset u₁ ⊆ {u₂, s₁, s₂} := by
        intro v hv
        have huv : G.Adj u₁ v := (G.mem_neighborFinset u₁ v).mp hv
        rcases hclA0 u₁ hu₁ v huv with hvA | hvS
        · rw [hA0_eq, Finset.mem_insert, Finset.mem_singleton] at hvA
          rcases hvA with rfl | rfl
          · exact (G.ne_of_adj huv rfl).elim
          · simp
        · rw [hSA_eq, Finset.mem_insert, Finset.mem_singleton] at hvS
          rcases hvS with rfl | rfl <;> simp
      have hcard3 : ({u₂, s₁, s₂} : Finset V).card = 3 := by
        have h1 : u₂ ∉ ({s₁, s₂} : Finset V) := by
          rw [← hSA_eq]; exact Finset.disjoint_left.mp hA0_S hu₂A
        rw [Finset.card_insert_of_notMem h1, Finset.card_pair hs_ne]
      exact Finset.eq_of_subset_of_card_le hsub (by
        have := hall3 u₁; simp only [SimpleGraph.degree] at this; omega)
    have hNu2_eq : G.neighborFinset u₂ = {u₁, s₁, s₂} := by
      have hsub : G.neighborFinset u₂ ⊆ {u₁, s₁, s₂} := by
        intro v hv
        have huv : G.Adj u₂ v := (G.mem_neighborFinset u₂ v).mp hv
        rcases hclA0 u₂ hu₂A v huv with hvA | hvS
        · rw [hA0_eq, Finset.mem_insert, Finset.mem_singleton] at hvA
          rcases hvA with rfl | rfl
          · simp
          · exact (G.ne_of_adj huv rfl).elim
        · rw [hSA_eq, Finset.mem_insert, Finset.mem_singleton] at hvS
          rcases hvS with rfl | rfl <;> simp
      have hcard3 : ({u₁, s₁, s₂} : Finset V).card = 3 := by
        have h1 : u₁ ∉ ({s₁, s₂} : Finset V) := by
          rw [← hSA_eq]; exact Finset.disjoint_left.mp hA0_S hu₁
        rw [Finset.card_insert_of_notMem h1, Finset.card_pair hs_ne]
      exact Finset.eq_of_subset_of_card_le hsub (by
        have := hall3 u₂; simp only [SimpleGraph.degree] at this; omega)
    have hu1_u2 : G.Adj u₁ u₂ := (G.mem_neighborFinset u₁ u₂).mp (by rw [hNu1_eq]; simp)
    have hu1_s1 : G.Adj u₁ s₁ := (G.mem_neighborFinset u₁ s₁).mp (by rw [hNu1_eq]; simp)
    have hu2_s1 : G.Adj u₂ s₁ := (G.mem_neighborFinset u₂ s₁).mp (by rw [hNu2_eq]; simp)
    have hu2_s2 : G.Adj u₂ s₂ := (G.mem_neighborFinset u₂ s₂).mp (by rw [hNu2_eq]; simp)
    -- s₁ must have a neighbor w₁ ∈ Abar (else {s₂} is a 1-cut separating A₀ ∪ {s₁} from Abar)
    let Abar := (A₀ ∪ S_A)ᶜ
    change a ≤ Abar.card at hA0bar_ge
    have hAbar_ne : Abar.Nonempty := Finset.card_pos.mp (by omega)
    have hex_w1 : ∃ w₁ ∈ Abar, G.Adj s₁ w₁ := by
      by_contra hnone
      push Not at hnone
      have hcut1 : IsVertexCut G {s₂} := (isVertexCut_of_sep (A := insert s₁ A₀) (B := Abar) (S := {s₂})
        ⟨u₁, Finset.mem_insert_of_mem hu₁⟩ hAbar_ne
        (by
          rw [Finset.disjoint_singleton_right, Finset.mem_insert]
          push Not
          exact ⟨hs_ne.symm, Finset.disjoint_right.mp hA0_S hSA_s2⟩)
        (by
          rw [Finset.disjoint_singleton_right]
          simp [Abar, hSA_s2])
        (by
          rw [Finset.disjoint_left]; intro z hz
          simp only [Finset.mem_insert, Abar, Finset.mem_compl, Finset.mem_union] at hz ⊢
          rcases hz with rfl | hzA
          · simp [hSA_s1]
          · simp [hzA])
        (by
          intro x hx y hxy
          rw [Finset.mem_insert] at hx
          rcases hx with rfl | hxA
          · by_cases hyA : y ∈ A₀
            · exact Or.inl (Finset.mem_insert_of_mem hyA)
            · by_cases hyS : y ∈ S_A
              · rw [hSA_eq, Finset.mem_insert, Finset.mem_singleton] at hyS
                rcases hyS with rfl | rfl
                · exact (G.ne_of_adj hxy rfl).elim
                · exact Or.inr (Finset.mem_singleton_self _)
              · exact (hnone y (by simp [Abar, hyA, hyS]) hxy).elim
          · rcases hclA0 x hxA y hxy with hyA | hyS
            · exact Or.inl (Finset.mem_insert_of_mem hyA)
            · rw [hSA_eq, Finset.mem_insert, Finset.mem_singleton] at hyS
              rcases hyS with rfl | rfl
              · exact Or.inl (Finset.mem_insert_self _ _)
              · exact Or.inr (Finset.mem_singleton_self _))).1
      have := hκ_min {s₂} hcut1
      simp only [Finset.card_singleton] at this
      omega
    obtain ⟨w₁, hw₁_bar, hs1_w1⟩ := hex_w1
    have hw1_notA : w₁ ∉ A₀ := by
      simp only [Abar, Finset.mem_compl, Finset.mem_union, not_or] at hw₁_bar
      exact hw₁_bar.1
    -- Hence N(s₁) = {u₁, u₂, w₁}
    have hNs1_eq : G.neighborFinset s₁ = {u₁, u₂, w₁} := by
      have hsub : ({u₁, u₂, w₁} : Finset V) ⊆ G.neighborFinset s₁ := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [G.mem_neighborFinset]
        rcases hz with rfl | rfl | rfl
        · exact (G.adj_comm _ _).mp hu1_s1
        · exact (G.adj_comm _ _).mp hu2_s1
        · exact hs1_w1
      have hcard3 : ({u₁, u₂, w₁} : Finset V).card = 3 := by
        have hne1 : u₁ ≠ w₁ := fun h => hw1_notA (h ▸ hu₁)
        have hne2 : u₂ ≠ w₁ := fun h => hw1_notA (h ▸ hu₂A)
        rw [Finset.card_insert_of_notMem (by simp [hu₂_ne.symm, hne1]),
            Finset.card_pair hne2]
      exact (Finset.eq_of_subset_of_card_le hsub (by
        have := hall3 s₁; simp only [SimpleGraph.degree] at this; omega)).symm
    -- Compare the count of adjacent ordered pairs inside N(u₁) vs N(s₁)
    let nbrAdjCount (v : V) : ℕ :=
      ((G.neighborFinset v ×ˢ G.neighborFinset v).filter fun p => G.Adj p.1 p.2).card
    have hcount_eq : nbrAdjCount u₁ = nbrAdjCount s₁ := by
      obtain ⟨φ, hφ⟩ := htrans u₁ s₁
      have hImg : (G.neighborFinset s₁ ×ˢ G.neighborFinset s₁).filter (fun p => G.Adj p.1 p.2) =
          ((G.neighborFinset u₁ ×ˢ G.neighborFinset u₁).filter (fun p => G.Adj p.1 p.2)).image
            (fun p => (φ p.1, φ p.2)) := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_product, SimpleGraph.mem_neighborFinset,
          Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hx, hy⟩, hxy⟩
          refine ⟨(φ.symm x, φ.symm y), ⟨⟨?_, ?_⟩, ?_⟩, φ.apply_symm_apply x, φ.apply_symm_apply y⟩
          · exact φ.map_adj_iff.mp (by rw [hφ, φ.apply_symm_apply]; exact hx)
          · exact φ.map_adj_iff.mp (by rw [hφ, φ.apply_symm_apply]; exact hy)
          · exact φ.map_adj_iff.mp (by rw [φ.apply_symm_apply, φ.apply_symm_apply]; exact hxy)
        · rintro ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hab⟩, rfl, rfl⟩
          exact ⟨⟨hφ ▸ φ.map_adj_iff.mpr ha, hφ ▸ φ.map_adj_iff.mpr hb⟩, φ.map_adj_iff.mpr hab⟩
      have hinj : Function.Injective (fun p : V × V => (φ p.1, φ p.2)) := by
        rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (φ.injective h.1) (φ.injective h.2)
      simp only [nbrAdjCount, hImg, Finset.card_image_of_injective _ hinj]
    -- Count in N(u₁) = {u₂, s₁, s₂} is ≥ 4: (u₂, s₁), (s₁, u₂), (u₂, s₂), (s₂, u₂)
    have hge4 : 4 ≤ nbrAdjCount u₁ := by
      let P4 : Finset (V × V) := {(u₂, s₁), (s₁, u₂), (u₂, s₂), (s₂, u₂)}
      have hsub : P4 ⊆ (G.neighborFinset u₁ ×ˢ G.neighborFinset u₁).filter (fun p => G.Adj p.1 p.2) := by
        intro p hp
        simp only [P4, Finset.mem_insert, Finset.mem_singleton] at hp
        rw [Finset.mem_filter, Finset.mem_product, hNu1_eq]
        rcases hp with rfl | rfl | rfl | rfl
        · exact ⟨⟨by simp, by simp⟩, hu2_s1⟩
        · exact ⟨⟨by simp, by simp⟩, (G.adj_comm _ _).mp hu2_s1⟩
        · exact ⟨⟨by simp, by simp⟩, hu2_s2⟩
        · exact ⟨⟨by simp, by simp⟩, (G.adj_comm _ _).mp hu2_s2⟩
      have hu2_ne_s1 : u₂ ≠ s₁ := fun h => Finset.disjoint_left.mp hA0_S hu₂A (h ▸ hSA_s1)
      have hu2_ne_s2 : u₂ ≠ s₂ := fun h => Finset.disjoint_left.mp hA0_S hu₂A (h ▸ hSA_s2)
      have hcard4 : P4.card = 4 := by
        simp only [P4]
        rw [Finset.card_insert_of_notMem (by simp [hu2_ne_s1, hs_ne, hu2_ne_s2]),
            Finset.card_insert_of_notMem (by simp [hu2_ne_s1.symm, hs_ne, hu2_ne_s2]),
            Finset.card_pair (by simp [hu2_ne_s2])]
      exact hcard4 ▸ Finset.card_le_card hsub
    -- Count in N(s₁) = {u₁, u₂, w₁} is ≤ 2: only (u₁, u₂) and (u₂, u₁)
    have hle2 : nbrAdjCount s₁ ≤ 2 := by
      have hw1_no_u1 : ¬ G.Adj w₁ u₁ := by
        intro h
        rcases hclA0 u₁ hu₁ w₁ ((G.adj_comm _ _).mp h) with h1 | h2
        · exact hw1_notA h1
        · simp only [Abar, Finset.mem_compl, Finset.mem_union, not_or] at hw₁_bar
          exact hw₁_bar.2 h2
      have hw1_no_u2 : ¬ G.Adj w₁ u₂ := by
        intro h
        rcases hclA0 u₂ hu₂A w₁ ((G.adj_comm _ _).mp h) with h1 | h2
        · exact hw1_notA h1
        · simp only [Abar, Finset.mem_compl, Finset.mem_union, not_or] at hw₁_bar
          exact hw₁_bar.2 h2
      have hsub : (G.neighborFinset s₁ ×ˢ G.neighborFinset s₁).filter (fun p => G.Adj p.1 p.2) ⊆
          {(u₁, u₂), (u₂, u₁)} := by
        rintro ⟨x, y⟩ hxy
        rw [Finset.mem_filter, Finset.mem_product, hNs1_eq] at hxy
        rcases hxy with ⟨⟨hx, hy⟩, hadj⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy ⊢
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact (G.ne_of_adj hadj rfl).elim
        · exact Or.inl rfl
        · exact (hw1_no_u1 ((G.adj_comm _ _).mp hadj)).elim
        · exact Or.inr rfl
        · exact (G.ne_of_adj hadj rfl).elim
        · exact (hw1_no_u2 ((G.adj_comm _ _).mp hadj)).elim
        · exact (hw1_no_u1 hadj).elim
        · exact (hw1_no_u2 hadj).elim
        · exact (G.ne_of_adj hadj rfl).elim
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    omega
  -- Conclude: no set S of size ≤ 2 is a vertex cut
  intro S hS_le
  by_contra hcut
  have := hκ_min S hcut
  omega

/-! ### Part 4: 2-vertex-disjoint paths in 2-connected graphs and 3-vertex intersection of longest cycles -/

private def IsListPath {V : Type*} (G : SimpleGraph V) (L : List V) : Prop :=
  L ≠ [] ∧ L.Nodup ∧ L.IsChain G.Adj

/-- Extract a `List V` path inside an induced subgraph from `Preconnected`. -/
private lemma exists_listPath_in_induce {V : Type*} {G : SimpleGraph V} {T : Set V}
    (hpre : (G.induce T).Preconnected) {u v : V} (hu : u ∈ T) (hv : v ∈ T) :
    ∃ (L : List V) (hL : L ≠ []),
      IsListPath G L ∧ L.head hL = u ∧ L.getLast hL = v ∧ ∀ x ∈ L, x ∈ T := by
  obtain ⟨p, hp⟩ := hpre.exists_isPath ⟨u, hu⟩ ⟨v, hv⟩
  let L := p.support.map Subtype.val
  have hLne : L ≠ [] := fun h => Walk.support_ne_nil p (List.map_eq_nil_iff.mp h)
  have hL_nodup : L.Nodup := hp.support_nodup.map Subtype.val_injective
  have hL_chain : L.IsChain G.Adj := by
    have hch := walk_support_isChain p
    rw [List.isChain_iff_getElem] at hch ⊢
    intro i hi
    simp only [L, List.length_map] at hi
    simp only [L, List.getElem_map]
    exact hch i hi
  refine ⟨L, hLne, ⟨hLne, hL_nodup, hL_chain⟩, ?_, ?_, ?_⟩
  · show (p.support.map Subtype.val).head hLne = u
    rw [List.head_map]; simp
  · show (p.support.map Subtype.val).getLast hLne = v
    rw [List.getLast_map]; simp
  · intro x hx
    simp only [L, List.mem_map] at hx
    obtain ⟨w, _, rfl⟩ := hx
    exact w.2

/-- Trim a path from `A` to `B` (for disjoint `A, B`) to a subpath starting in `A`, ending in `B`,
of length `≥ 2`, and internally disjoint from `A ∪ B`. -/
private lemma trim_path_between {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {L : List V} (hL : IsListPath G L) {A B : Finset V} (hAB : Disjoint A B)
    (hstart : L.head hL.1 ∈ A) (hend : L.getLast hL.1 ∈ B) :
    ∃ (H : List V) (h2 : 2 ≤ H.length),
      H.Nodup ∧ H.IsChain G.Adj ∧
      (∀ x ∈ H, x ∈ L) ∧
      H[0]'(by omega) ∈ A ∧
      H[H.length - 1]'(by omega) ∈ B ∧
      ∀ (i : ℕ) (_hi1 : 1 ≤ i) (hi2 : i + 1 < H.length),
        H[i]'(by omega) ∉ A ∧ H[i]'(by omega) ∉ B := by
  have hL_pos : 0 < L.length := List.length_pos_of_ne_nil hL.1
  -- Find minimal index j with L[j] ∈ B
  let bIdxs : Finset ℕ := (Finset.range L.length).filter fun j =>
    ∃ hj : j < L.length, L[j]'hj ∈ B
  have hb_ne : bIdxs.Nonempty := by
    refine ⟨L.length - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      ⟨by omega, by simpa [List.getLast_eq_getElem] using hend⟩⟩⟩
  obtain ⟨j, hj_mem, hj_min⟩ := bIdxs.exists_min_image id hb_ne
  obtain ⟨hj_lt, hjB⟩ := (Finset.mem_filter.mp hj_mem).2
  have hnoB : ∀ (t : ℕ) (ht : t < j), L[t]'(by omega) ∉ B := by
    intro t ht htB
    have hmem : t ∈ bIdxs := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨by omega, htB⟩⟩
    have := hj_min t hmem
    simp only [id_eq] at this
    omega
  -- Find maximal index i ≤ j with L[i] ∈ A
  let aIdxs : Finset ℕ := (Finset.range (j + 1)).filter fun i =>
    ∃ hi : i < L.length, L[i]'hi ∈ A
  have ha_ne : aIdxs.Nonempty := by
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      ⟨hL_pos, by simpa [List.head_eq_getElem_zero] using hstart⟩⟩⟩
  obtain ⟨i, hi_mem, hi_max⟩ := aIdxs.exists_max_image id ha_ne
  have hi_le_j : i ≤ j := by
    have := Finset.mem_range.mp (Finset.mem_filter.mp hi_mem).1
    omega
  obtain ⟨hi_lt, hiA⟩ := (Finset.mem_filter.mp hi_mem).2
  have hi_lt_j : i < j := by
    by_contra hge
    have heq : i = j := by omega
    subst heq
    exact Finset.disjoint_left.mp hAB hiA hjB
  have hnoA : ∀ (t : ℕ) (ht1 : i < t) (ht2 : t ≤ j), L[t]'(by omega) ∉ A := by
    intro t ht1 ht2 htA
    have hmem : t ∈ aIdxs := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨by omega, htA⟩⟩
    have := hi_max t hmem
    simp only [id_eq] at this
    omega
  let H := (L.take (j + 1)).drop i
  have hH_len : H.length = j + 1 - i := by
    simp only [H, List.length_drop, List.length_take]; omega
  have hH_sub : H.Sublist L := (List.drop_sublist i _).trans (List.take_sublist (j + 1) L)
  have hH_get : ∀ (t : ℕ) (ht : t < H.length), H[t]'ht = L[i + t]'(by omega) := by
    intro t ht
    simp only [H, List.getElem_drop, List.getElem_take]
  refine ⟨H, by omega, hL.2.1.sublist hH_sub, (hL.2.2.take (j + 1)).drop i,
    fun x hx => hH_sub.subset hx, ?_, ?_, ?_⟩
  · rw [hH_get 0 (by omega)]; simpa using hiA
  · rw [hH_get (H.length - 1) (by omega)]
    have hidx : i + (H.length - 1) = j := by omega
    simpa [hidx] using hjB
  · intro t ht1 ht2
    rw [hH_get t (by omega)]
    exact ⟨hnoA (i + t) (by omega) (by omega), hnoB (i + t) (by omega)⟩

/-- **2-vertex-disjoint paths in a 2-connected graph** (via maximal ear-expansion):
If `G` is connected, removing any single vertex leaves a preconnected graph, and `2 ≤ S.card`,
then for any distinct `u, v : V`, there exist two vertex-disjoint simple paths from `S` to `u`
and `v`. -/
private lemma exists_two_disjoint_paths_from_set {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V}
    (hconn : G.Connected)
    (h2conn : ∀ z : V, (G.induce ({z} : Set V)ᶜ).Preconnected)
    (S : Finset V) (hS2 : 2 ≤ S.card) (u v : V) (huv : u ≠ v) :
    ∃ (P₁ P₂ : List V) (h1 : IsListPath G P₁) (h2 : IsListPath G P₂),
      P₁.head h1.1 ∈ S ∧ P₁.getLast h1.1 = u ∧
      P₂.head h2.1 ∈ S ∧ P₂.getLast h2.1 = v ∧
      List.Disjoint P₁ P₂ := by
  classical
  let Good (A : Finset V) : Prop :=
    S ⊆ A ∧ ∀ x ∈ A, ∀ y ∈ A, x ≠ y →
      ∃ (P₁ P₂ : List V) (h1 : IsListPath G P₁) (h2 : IsListPath G P₂),
        (∀ w ∈ P₁, w ∈ A) ∧ (∀ w ∈ P₂, w ∈ A) ∧
        P₁.head h1.1 ∈ S ∧ P₁.getLast h1.1 = x ∧
        P₂.head h2.1 ∈ S ∧ P₂.getLast h2.1 = y ∧
        List.Disjoint P₁ P₂
  have hGoodS : Good S := by
    refine ⟨Finset.Subset.refl S, fun x hx y hy hxy => ?_⟩
    refine ⟨[x], [y], ⟨List.cons_ne_nil _ _, List.nodup_singleton x, List.isChain_singleton x⟩,
      ⟨List.cons_ne_nil _ _, List.nodup_singleton y, List.isChain_singleton y⟩,
      by simp [hx], by simp [hy], by simp [hx], by simp, by simp [hy], by simp, ?_⟩
    intro w hw1 hw2
    simp only [List.mem_singleton] at hw1 hw2
    exact hxy (hw1.symm.trans hw2)
  let goodSets : Finset (Finset V) := Finset.univ.filter Good
  have hgood_ne : goodSets.Nonempty := ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, hGoodS⟩⟩
  obtain ⟨A, hA_mem, hA_max⟩ := goodSets.exists_max_image Finset.card hgood_ne
  have hGoodA : Good A := (Finset.mem_filter.mp hA_mem).2
  have hA_univ : A = Finset.univ := by
    by_contra hne_univ
    have hex_out : ∃ w₀ : V, w₀ ∉ A := by
      by_contra hall
      push Not at hall
      apply hne_univ
      ext z; simp [hall z]
    obtain ⟨w₀, hw₀⟩ := hex_out
    obtain ⟨s₀, hs₀S⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have hs₀A : s₀ ∈ A := hGoodA.1 hs₀S
    -- Find x ∉ A adjacent to some a₁ ∈ A
    obtain ⟨p₀, hp₀⟩ := hconn.preconnected.exists_isPath w₀ s₀
    let W := p₀.support
    have hW_ne : W ≠ [] := Walk.support_ne_nil p₀
    have hW_ch : W.IsChain G.Adj := walk_support_isChain p₀
    let wIdxs : Finset ℕ := (Finset.range W.length).filter fun t =>
      ∃ ht : t < W.length, W[t]'ht ∈ A
    have hwIdxs_ne : wIdxs.Nonempty := by
      have hlen : 0 < W.length := List.length_pos_of_ne_nil hW_ne
      refine ⟨W.length - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        ⟨by omega, by simpa [W, List.getLast_eq_getElem] using hs₀A⟩⟩⟩
    obtain ⟨t₀, ht₀_mem, ht₀_min⟩ := wIdxs.exists_min_image id hwIdxs_ne
    obtain ⟨ht₀_lt, ha₁A⟩ := (Finset.mem_filter.mp ht₀_mem).2
    have ht₀_pos : 0 < t₀ := by
      by_contra h0
      have ht0 : t₀ = 0 := by omega
      subst ht0
      have : W[0]'(by omega) = w₀ := by simp [W]
      rw [this] at ha₁A
      exact hw₀ ha₁A
    let a₁ := W[t₀]'ht₀_lt
    let x := W[t₀ - 1]'(by omega)
    have hx_notA : x ∉ A := by
      intro hxA
      have hmem : t₀ - 1 ∈ wIdxs := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), ⟨by omega, hxA⟩⟩
      have := ht₀_min (t₀ - 1) hmem
      simp only [id_eq] at this
      omega
    have ha₁x : G.Adj a₁ x := by
      have hadj := (List.isChain_iff_getElem.mp hW_ch) (t₀ - 1) (by omega)
      have h1 : t₀ - 1 + 1 = t₀ := by omega
      have hadj' : G.Adj x a₁ := by simpa [x, a₁, h1] using hadj
      exact (G.adj_comm _ _).mp hadj'
    -- Pick a₀ ∈ A with a₀ ≠ a₁
    have hA_ge2 : 2 ≤ A.card := hS2.trans (Finset.card_le_card hGoodA.1)
    obtain ⟨a₀, ha₀A, ha₀_ne⟩ := Finset.exists_mem_ne (by omega : 1 < A.card) a₁
    -- Find a path R in G - {a₁} from x to a₀
    have hx_ne_a1 : x ≠ a₁ := fun h => hx_notA (h ▸ ha₁A)
    obtain ⟨R, hRne, hRpath, hRhead, hRlast, hRavoid⟩ :=
      exists_listPath_in_induce (h2conn a₁) (by simpa using hx_ne_a1) (by simpa using ha₀_ne)
    -- Take prefix Q of R up to its first vertex in A
    let rIdxs : Finset ℕ := (Finset.range R.length).filter fun t =>
      ∃ ht : t < R.length, R[t]'ht ∈ A
    have hr_ne : rIdxs.Nonempty := by
      have hlen : 0 < R.length := List.length_pos_of_ne_nil hRne
      refine ⟨R.length - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        ⟨by omega, ?_⟩⟩⟩
      rw [← List.getLast_eq_getElem hRne, hRlast]
      exact ha₀A
    obtain ⟨m, hm_mem, hm_min⟩ := rIdxs.exists_min_image id hr_ne
    obtain ⟨hm_lt, ha₂A⟩ := (Finset.mem_filter.mp hm_mem).2
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      subst hm0
      have : R[0]'(by omega) = x := by simpa [List.head_eq_getElem_zero] using hRhead
      rw [this] at ha₂A
      exact hx_notA ha₂A
    let a₂ := R[m]'hm_lt
    have ha₂_ne_a1 : a₂ ≠ a₁ := by
      have := hRavoid a₂ (List.getElem_mem hm_lt)
      simpa using this
    let Q := R.take (m + 1)
    have hQ_len : Q.length = m + 1 := by simp [Q]; omega
    have hQ_nodup : Q.Nodup := hRpath.2.1.sublist (List.take_sublist _ _)
    have hQ_chain : Q.IsChain G.Adj := hRpath.2.2.take (m + 1)
    have hQ_get : ∀ (t : ℕ) (ht : t < m + 1), Q[t]'(by omega) = R[t]'(by omega) := by
      intro t ht; simp [Q]
    have hQ0 : Q[0]'(by omega) = x := by
      rw [hQ_get 0 (by omega)]; simpa [List.head_eq_getElem_zero] using hRhead
    have hQm : Q[m]'(by omega) = a₂ := by rw [hQ_get m (by omega)]
    have hQ_out : ∀ (t : ℕ) (ht : t < m), Q[t]'(by omega) ∉ A := by
      intro t ht htA
      rw [hQ_get t (by omega)] at htA
      have hmem : t ∈ rIdxs := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨by omega, htA⟩⟩
      have := hm_min t hmem
      simp only [id_eq] at this
      omega
    let I : List V := Q.dropLast
    have hI_len : I.length = m := by simp [I, hQ_len]
    have hI_out : ∀ w ∈ I, w ∉ A := by
      intro w hw
      obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hw
      simp only [I, List.getElem_dropLast]
      exact hQ_out t (by omega)
    let A' : Finset V := A ∪ I.toFinset
    -- Helper 1: extend a path P in A ending at a₁ along Q[0..j] to Q[j]
    have extLeft : ∀ (P : List V) (hP : IsListPath G P),
        (∀ w ∈ P, w ∈ A) → P.getLast hP.1 = a₁ →
        ∀ (j : ℕ) (hj : j < m),
        let P' := P ++ Q.take (j + 1)
        ∃ hP' : IsListPath G P',
          P'.head hP'.1 = P.head hP.1 ∧
          P'.getLast hP'.1 = Q[j]'(by omega) ∧
          (∀ w ∈ P', w ∈ A') ∧
          ∀ w ∈ P', w ∈ P ∨ ∃ (t : ℕ) (ht : t ≤ j), w = Q[t]'(by omega) := by
      intro P hP hPA hPend j hj
      let ext := Q.take (j + 1)
      have hext_len : ext.length = j + 1 := by simp [ext, hQ_len]; omega
      have hext_ne : ext ≠ [] := by intro h; simp [h] at hext_len
      have hext_sub : ∀ w ∈ ext, ∃ (t : ℕ) (ht : t ≤ j), w = Q[t]'(by omega) := by
        intro w hw
        obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hw
        refine ⟨t, by omega, ?_⟩
        simp [ext]
      have hext_out : ∀ w ∈ ext, w ∉ A := by
        intro w hw
        obtain ⟨t, ht, rfl⟩ := hext_sub w hw
        exact hQ_out t (by omega)
      have hext_inI : ∀ w ∈ ext, w ∈ I := by
        intro w hw
        obtain ⟨t, ht, rfl⟩ := hext_sub w hw
        have : Q[t]'(by omega) = I[t]'(by omega) := by simp [I]
        rw [this]
        exact List.getElem_mem _
      have hdisj : List.Disjoint P ext := fun w hwP hwE => hext_out w hwE (hPA w hwP)
      have hP'ne : P ++ ext ≠ [] := List.append_ne_nil_of_left_ne_nil hP.1 _
      have hP'nodup : (P ++ ext).Nodup :=
        List.nodup_append.mpr ⟨hP.2.1, hQ_nodup.sublist (List.take_sublist _ _),
          List.disjoint_iff_ne.mp hdisj⟩
      have hP'ch : (P ++ ext).IsChain G.Adj := by
        rw [List.isChain_append]
        refine ⟨hP.2.2, hQ_chain.take (j + 1), ?_⟩
        intro a ha b hb
        rw [List.getLast?_eq_some_getLast hP.1, Option.mem_some_iff] at ha
        rw [List.head?_eq_some_head hext_ne, Option.mem_some_iff] at hb
        rw [← ha, ← hb, hPend, List.head_eq_getElem_zero]
        simpa [ext, hQ0] using ha₁x
      refine ⟨⟨hP'ne, hP'nodup, hP'ch⟩, ?_, ?_, ?_, ?_⟩
      · exact List.head_append_of_ne_nil hP.1
      · rw [List.getLast_append_of_ne_nil _ hext_ne, List.getLast_eq_getElem]
        simp [ext, hext_len]
      · intro w hw
        rw [List.mem_append] at hw
        rcases hw with hwP | hwE
        · exact Finset.mem_union_left _ (hPA w hwP)
        · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (hext_inI w hwE))
      · intro w hw
        rw [List.mem_append] at hw
        rcases hw with hwP | hwE
        · exact Or.inl hwP
        · exact Or.inr (hext_sub w hwE)
    -- Helper 2: extend a path P in A ending at a₂ backwards along Q[j..m-1] to Q[j]
    have extRight : ∀ (P : List V) (hP : IsListPath G P),
        (∀ w ∈ P, w ∈ A) → P.getLast hP.1 = a₂ →
        ∀ (j : ℕ) (hj : j < m),
        let P' := P ++ ((Q.drop j).dropLast).reverse
        ∃ hP' : IsListPath G P',
          P'.head hP'.1 = P.head hP.1 ∧
          P'.getLast hP'.1 = Q[j]'(by omega) ∧
          (∀ w ∈ P', w ∈ A') ∧
          ∀ w ∈ P', w ∈ P ∨ ∃ (t : ℕ) (ht1 : j ≤ t) (ht2 : t < m), w = Q[t]'(by omega) := by
      intro P hP hPA hPend j hj
      let ext := ((Q.drop j).dropLast).reverse
      have hext_len : ext.length = m - j := by
        simp only [ext, List.length_reverse, List.length_dropLast, List.length_drop, hQ_len]; omega
      have hext_ne : ext ≠ [] := by intro h; simp [h] at hext_len; omega
      have hdl_ne : (Q.drop j).dropLast ≠ [] := by
        intro h; have := congrArg List.length h; simp [hQ_len] at this; omega
      have hext_sub : ∀ w ∈ ext, ∃ (t : ℕ) (ht1 : j ≤ t) (ht2 : t < m), w = Q[t]'(by omega) := by
        intro w hw
        simp only [ext, List.mem_reverse] at hw
        obtain ⟨s, hs, rfl⟩ := List.mem_iff_getElem.mp hw
        simp only [List.length_dropLast, List.length_drop, hQ_len] at hs
        refine ⟨j + s, by omega, by omega, ?_⟩
        rw [List.getElem_dropLast, List.getElem_drop]
      have hext_out : ∀ w ∈ ext, w ∉ A := by
        intro w hw
        obtain ⟨t, _, ht2, rfl⟩ := hext_sub w hw
        exact hQ_out t ht2
      have hext_inI : ∀ w ∈ ext, w ∈ I := by
        intro w hw
        obtain ⟨t, _, ht2, rfl⟩ := hext_sub w hw
        have : Q[t]'(by omega) = I[t]'(by omega) := by simp [I]
        rw [this]
        exact List.getElem_mem _
      have hdisj : List.Disjoint P ext := fun w hwP hwE => hext_out w hwE (hPA w hwP)
      have hP'ne : P ++ ext ≠ [] := List.append_ne_nil_of_left_ne_nil hP.1 _
      have hP'nodup : (P ++ ext).Nodup :=
        List.nodup_append.mpr ⟨hP.2.1,
          List.nodup_reverse.mpr ((hQ_nodup.sublist (List.drop_sublist _ _)).sublist (List.dropLast_sublist _)),
          List.disjoint_iff_ne.mp hdisj⟩
      have hP'ch : (P ++ ext).IsChain G.Adj := by
        rw [List.isChain_append]
        refine ⟨hP.2.2, isChain_adj_reverse ((hQ_chain.drop j).dropLast), ?_⟩
        intro a ha b hb
        rw [List.getLast?_eq_some_getLast hP.1, Option.mem_some_iff] at ha
        rw [List.head?_eq_some_head hext_ne, Option.mem_some_iff] at hb
        rw [← ha, ← hb, hPend]
        have hhead_ext : ext.head hext_ne = Q[m - 1]'(by omega) := by
          simp only [ext]
          rw [List.head_reverse, List.getLast_eq_getElem, List.getElem_dropLast, List.getElem_drop]
          congr 1
          simp only [List.length_dropLast, List.length_drop, hQ_len]
          omega
        rw [hhead_ext, ← hQm]
        have hadj := (List.isChain_iff_getElem.mp hQ_chain) (m - 1) (by omega)
        have h1 : m - 1 + 1 = m := by omega
        exact (G.adj_comm _ _).mp (by simpa [h1] using hadj)
      refine ⟨⟨hP'ne, hP'nodup, hP'ch⟩, ?_, ?_, ?_, ?_⟩
      · exact List.head_append_of_ne_nil hP.1
      · rw [List.getLast_append_of_ne_nil _ hext_ne]
        simp only [ext]
        rw [List.getLast_reverse, List.head_eq_getElem_zero, List.getElem_dropLast, List.getElem_drop]
        simp
      · intro w hw
        rw [List.mem_append] at hw
        rcases hw with hwP | hwE
        · exact Finset.mem_union_left _ (hPA w hwP)
        · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (hext_inI w hwE))
      · intro w hw
        rw [List.mem_append] at hw
        rcases hw with hwP | hwE
        · exact Or.inl hwP
        · exact Or.inr (hext_sub w hwE)
    -- Helper for the mixed case (u' ∈ A, v' ∈ I)
    have hmixed : ∀ u' ∈ A, ∀ v' ∈ I,
        ∃ (P₁ P₂ : List V) (h1 : IsListPath G P₁) (h2 : IsListPath G P₂),
          (∀ w ∈ P₁, w ∈ A') ∧ (∀ w ∈ P₂, w ∈ A') ∧
          P₁.head h1.1 ∈ S ∧ P₁.getLast h1.1 = u' ∧
          P₂.head h2.1 ∈ S ∧ P₂.getLast h2.1 = v' ∧
          List.Disjoint P₁ P₂ := by
      intro u' hu' v' hv'
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv'
      have hj_lt : j < m := by omega
      have hIv : I[j]'hj = Q[j]'(by omega) := by simp [I]
      rw [hIv]
      by_cases hu1 : u' ≠ a₁
      · obtain ⟨P₁, P₂, h1, h2, hP1A, hP2A, hP1h, hP1l, hP2h, hP2l, hdisj⟩ :=
          hGoodA.2 u' hu' a₁ ha₁A hu1
        obtain ⟨hP2', hP2'h, hP2'l, hP2'A', hP2'sub⟩ := extLeft P₂ h2 hP2A hP2l j hj_lt
        refine ⟨P₁, P₂ ++ Q.take (j + 1), h1, hP2',
          fun w hw => Finset.mem_union_left _ (hP1A w hw), hP2'A',
          hP1h, hP1l, hP2'h.symm ▸ hP2h, hP2'l, ?_⟩
        intro w hw1 hw2
        rcases hP2'sub w hw2 with hwP2 | ⟨t, ht, rfl⟩
        · exact hdisj hw1 hwP2
        · exact hQ_out t (by omega) (hP1A _ hw1)
      · push Not at hu1
        have hu2 : u' ≠ a₂ := hu1 ▸ ha₂_ne_a1.symm
        obtain ⟨P₁, P₂, h1, h2, hP1A, hP2A, hP1h, hP1l, hP2h, hP2l, hdisj⟩ :=
          hGoodA.2 u' hu' a₂ ha₂A hu2
        obtain ⟨hP2', hP2'h, hP2'l, hP2'A', hP2'sub⟩ := extRight P₂ h2 hP2A hP2l j hj_lt
        refine ⟨P₁, P₂ ++ ((Q.drop j).dropLast).reverse, h1, hP2',
          fun w hw => Finset.mem_union_left _ (hP1A w hw), hP2'A',
          hP1h, hP1l, hP2'h.symm ▸ hP2h, hP2'l, ?_⟩
        intro w hw1 hw2
        rcases hP2'sub w hw2 with hwP2 | ⟨t, _, ht2, rfl⟩
        · exact hdisj hw1 hwP2
        · exact hQ_out t ht2 (hP1A _ hw1)
    -- Prove Good A'
    have hGoodA' : Good A' := by
      refine ⟨hGoodA.1.trans Finset.subset_union_left, ?_⟩
      intro u' hu' v' hv' huv'
      rw [Finset.mem_union, List.mem_toFinset] at hu' hv'
      rcases hu' with huA | huI <;> rcases hv' with hvA | hvI
      · obtain ⟨P₁, P₂, h1, h2, hP1A, hP2A, hP1h, hP1l, hP2h, hP2l, hdisj⟩ :=
          hGoodA.2 u' huA v' hvA huv'
        exact ⟨P₁, P₂, h1, h2, fun w hw => Finset.mem_union_left _ (hP1A w hw),
          fun w hw => Finset.mem_union_left _ (hP2A w hw), hP1h, hP1l, hP2h, hP2l, hdisj⟩
      · exact hmixed u' huA v' hvI
      · obtain ⟨P₁, P₂, h1, h2, hP1A', hP2A', hP1h, hP1l, hP2h, hP2l, hdisj⟩ :=
          hmixed v' hvA u' huI
        exact ⟨P₂, P₁, h2, h1, hP2A', hP1A', hP2h, hP2l, hP1h, hP1l, hdisj.symm⟩
      · -- Both u', v' ∈ I
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp huI
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hvI
        have hi_lt : i < m := by omega
        have hj_lt : j < m := by omega
        have hIu : I[i]'hi = Q[i]'(by omega) := by simp [I]
        have hIv : I[j]'hj = Q[j]'(by omega) := by simp [I]
        rw [hIu, hIv] at huv' ⊢
        have hij_ne : i ≠ j := fun h => huv' (by subst h; rfl)
        -- Helper for the ordered case i₀ < j₀
        have hord : ∀ (i₀ j₀ : ℕ) (hi₀ : i₀ < m) (hj₀ : j₀ < m), i₀ < j₀ →
            ∃ (P₁ P₂ : List V) (h1 : IsListPath G P₁) (h2 : IsListPath G P₂),
              (∀ w ∈ P₁, w ∈ A') ∧ (∀ w ∈ P₂, w ∈ A') ∧
              P₁.head h1.1 ∈ S ∧ P₁.getLast h1.1 = Q[i₀]'(by omega) ∧
              P₂.head h2.1 ∈ S ∧ P₂.getLast h2.1 = Q[j₀]'(by omega) ∧
              List.Disjoint P₁ P₂ := by
          intro i₀ j₀ hi₀ hj₀ hlt
          obtain ⟨P₁, P₂, h1, h2, hP1A, hP2A, hP1h, hP1l, hP2h, hP2l, hdisj⟩ :=
            hGoodA.2 a₁ ha₁A a₂ ha₂A ha₂_ne_a1.symm
          obtain ⟨hP1', hP1'h, hP1'l, hP1'A', hP1'sub⟩ := extLeft P₁ h1 hP1A hP1l i₀ hi₀
          obtain ⟨hP2', hP2'h, hP2'l, hP2'A', hP2'sub⟩ := extRight P₂ h2 hP2A hP2l j₀ hj₀
          refine ⟨P₁ ++ Q.take (i₀ + 1), P₂ ++ ((Q.drop j₀).dropLast).reverse,
            hP1', hP2', hP1'A', hP2'A', hP1'h.symm ▸ hP1h, hP1'l, hP2'h.symm ▸ hP2h, hP2'l, ?_⟩
          intro w hw1 hw2
          rcases hP1'sub w hw1 with hwP1 | ⟨t₁, ht₁, hw1_eq⟩ <;>
          rcases hP2'sub w hw2 with hwP2 | ⟨t₂, ht₂1, ht₂2, hw2_eq⟩
          · exact hdisj hwP1 hwP2
          · exact hQ_out t₂ ht₂2 (hw2_eq ▸ hP1A w hwP1)
          · exact hQ_out t₁ (by omega) (hw1_eq ▸ hP2A w hwP2)
          · have : t₁ = t₂ := nodup_getElem_inj hQ_nodup (by omega) (by omega) (hw1_eq.symm.trans hw2_eq)
            omega
        by_cases hlt : i < j
        · exact hord i j hi_lt hj_lt hlt
        · obtain ⟨P₁, P₂, h1, h2, hP1A', hP2A', hP1h, hP1l, hP2h, hP2l, hdisj⟩ :=
            hord j i hj_lt hi_lt (by omega)
          exact ⟨P₂, P₁, h2, h1, hP2A', hP1A', hP2h, hP2l, hP1h, hP1l, hdisj.symm⟩
    -- Contradiction: A'.card > A.card
    have hlt_card : A.card < A'.card := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.subset_union_left, fun heq => ?_⟩
      have hxI : x ∈ I := by
        have : x = I[0]'(by omega) := by simp [I, hQ0]
        rw [this]; exact List.getElem_mem _
      have hxA' : x ∈ A' := Finset.mem_union_right _ (List.mem_toFinset.mpr hxI)
      exact hx_notA (heq ▸ hxA')
    have hle_max := hA_max A' (Finset.mem_filter.mpr ⟨Finset.mem_univ A', hGoodA'⟩)
    omega
  obtain ⟨P₁, P₂, h1, h2, _, _, hP1h, hP1l, hP2h, hP2l, hdisj⟩ :=
    hGoodA.2 u (hA_univ ▸ Finset.mem_univ u) v (hA_univ ▸ Finset.mem_univ v) huv
  exact ⟨P₁, P₂, h1, h2, hP1h, hP1l, hP2h, hP2l, hdisj⟩

/-- **Babai's 3-vertex intersection lemma**: In a 3-connected graph, any two longest cycles
share at least 3 vertices. -/
private lemma three_le_inter_longest_cycles {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V}
    (hconn : G.Connected)
    (h3conn : ∀ S : Finset V, S.card ≤ 2 → (G.induce (S : Set V)ᶜ).Preconnected)
    (C₁ C₂ : ListCycle G)
    (hmax : ∀ C' : ListCycle G, C'.verts.length ≤ C₁.verts.length)
    (hlen : C₁.verts.length = C₂.verts.length) :
    3 ≤ (C₁.verts.toFinset ∩ C₂.verts.toFinset).card := by
  let k := C₁.verts.length
  have hk : 3 ≤ k := C₁.three_le
  have hk2 : C₂.verts.length = k := hlen.symm
  let S₁ := C₁.verts.toFinset
  let S₂ := C₂.verts.toFinset
  have hS1_card : S₁.card = k := List.toFinset_card_of_nodup C₁.nodup
  have hS2_card : S₂.card = k := by rw [List.toFinset_card_of_nodup C₂.nodup, hk2]
  by_contra hlt3
  change ¬ 3 ≤ (S₁ ∩ S₂).card at hlt3
  have hle2 : (S₁ ∩ S₂).card ≤ 2 := by omega
  -- Helper: contradiction from any longer cycle
  have hcontra : (∃ C' : ListCycle G, C₁.verts.length < C'.verts.length) → False := by
    rintro ⟨C', hlt⟩; have := hmax C'; omega
  -- Split into |S₁ ∩ S₂| = 0, 1, or 2
  by_cases h0 : (S₁ ∩ S₂).card = 0
  · -- Case 0: C₁ and C₂ are vertex-disjoint!
    have hdisj_fs : Disjoint S₁ S₂ := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h0)
    have hdisj_list : List.Disjoint C₁.verts C₂.verts := fun w hw1 hw2 =>
      Finset.disjoint_left.mp hdisj_fs (List.mem_toFinset.mpr hw1) (List.mem_toFinset.mpr hw2)
    have h2conn : ∀ z : V, (G.induce ({z} : Set V)ᶜ).Preconnected := fun z => by
      have hz := h3conn {z} (by simp)
      rwa [Finset.coe_singleton] at hz
    -- Pick two distinct vertices of C₂
    let u₀ := C₂.verts[0]'(by omega)
    let v₀ := C₂.verts[1]'(by omega)
    have huv₀ : u₀ ≠ v₀ := fun heq => by
      have := nodup_getElem_inj C₂.nodup (by omega) (by omega) heq; omega
    obtain ⟨P₁, P₂, h1, h2, hP1h, hP1l, hP2h, hP2l, hPdisj⟩ :=
      exists_two_disjoint_paths_from_set hconn h2conn S₁ (by omega) u₀ v₀ huv₀
    -- Trim both P₁ and P₂ to minimal subpaths between S₁ and S₂
    obtain ⟨H₁, hH1_len, hH1_nd, hH1_ch, hH1_sub, hH1_s, hH1_e, hH1_int⟩ :=
      trim_path_between h1 hdisj_fs hP1h (by rw [hP1l]; exact List.mem_toFinset.mpr (List.getElem_mem _))
    obtain ⟨H₂, hH2_len, hH2_nd, hH2_ch, hH2_sub, hH2_s, hH2_e, hH2_int⟩ :=
      trim_path_between h2 hdisj_fs hP2h (by rw [hP2l]; exact List.mem_toFinset.mpr (List.getElem_mem _))
    have hH_disj : List.Disjoint H₁ H₂ := fun w hw1 hw2 => hPdisj (hH1_sub w hw1) (hH2_sub w hw2)
    -- Rotate C₁ so C₁'[0] = H₁[0] and rotate C₂ so C₂'[0] = H₁.last
    obtain ⟨r₁, hr₁, hr₁_eq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hH1_s)
    obtain ⟨r₂, hr₂, hr₂_eq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hH1_e)
    let C₁a := C₁.rotate r₁
    let C₂a := C₂.rotate r₂
    have hC1a_len : C₁a.verts.length = k := C₁.rotate_length r₁
    have hC2a_len : C₂a.verts.length = k := by rw [C₂.rotate_length r₂, hk2]
    have hC1a_0 : C₁a.verts[0]'(by omega) = H₁[0]'(by omega) :=
      (C₁.rotate_getElem_zero r₁ hr₁).trans hr₁_eq
    have hC2a_0 : C₂a.verts[0]'(by omega) = H₁[H₁.length - 1]'(by omega) :=
      (C₂.rotate_getElem_zero r₂ hr₂).trans hr₂_eq
    -- Locate H₂[0] in C₁a and H₂.last in C₂a
    have hH2_s_in : H₂[0]'(by omega) ∈ C₁a.verts :=
      (C₁.rotate_perm r₁).mem_iff.mpr (List.mem_toFinset.mp hH2_s)
    have hH2_e_in : H₂[H₂.length - 1]'(by omega) ∈ C₂a.verts :=
      (C₂.rotate_perm r₂).mem_iff.mpr (List.mem_toFinset.mp hH2_e)
    obtain ⟨p₀, hp₀_lt, hp₀_eq⟩ := List.mem_iff_getElem.mp hH2_s_in
    obtain ⟨q₀, hq₀_lt, hq₀_eq⟩ := List.mem_iff_getElem.mp hH2_e_in
    have hp₀_pos : 0 < p₀ := by
      by_contra h
      have hpz : p₀ = 0 := by omega
      subst hpz
      have hsame : H₁[0]'(by omega) = H₂[0]'(by omega) := hC1a_0.symm.trans hp₀_eq
      exact hH_disj (List.getElem_mem _) (hsame.symm ▸ List.getElem_mem _)
    have hq₀_pos : 0 < q₀ := by
      by_contra h
      have hqz : q₀ = 0 := by omega
      subst hqz
      have hsame : H₁[H₁.length - 1]'(by omega) = H₂[H₂.length - 1]'(by omega) := hC2a_0.symm.trans hq₀_eq
      exact hH_disj (List.getElem_mem _) (hsame.symm ▸ List.getElem_mem _)
    -- Orient C₁a so the arc index p satisfies 2 * p ≥ k, and similarly for C₂a
    have horient : ∀ (C : ListCycle G) (idx : ℕ) (h0i : 0 < idx) (hik : idx < C.verts.length),
        ∃ (C' : ListCycle G) (p : ℕ) (hpk' : p < C'.verts.length),
          C'.verts.length = C.verts.length ∧ C'.verts.Perm C.verts ∧
          C'.verts[0]'(by have := C'.three_le; omega) = C.verts[0]'(by omega) ∧
          0 < p ∧ C'.verts.length ≤ 2 * p ∧
          C'.verts[p]'hpk' = C.verts[idx]'hik := by
      intro C idx h0i hik
      by_cases hhalf : C.verts.length ≤ 2 * idx
      · exact ⟨C, idx, hik, rfl, List.Perm.refl _, rfl, h0i, hhalf, rfl⟩
      · refine ⟨C.revKeepZero, C.verts.length - idx, by rw [C.revKeepZero_length]; omega,
          C.revKeepZero_length, C.revKeepZero_perm,
          C.revKeepZero_getElem_zero, by omega,
          by rw [C.revKeepZero_length]; omega, ?_⟩
        rw [C.revKeepZero_getElem_pos (C.verts.length - idx) (by omega) (by omega)]
        congr 1; omega
    obtain ⟨C₁b, p, hpk, hC1b_len, hC1b_perm, hC1b_0, hp0, hp_half, hp_eq⟩ :=
      horient C₁a p₀ hp₀_pos hp₀_lt
    obtain ⟨C₂b, q, hqk, hC2b_len, hC2b_perm, hC2b_0, hq0, hq_half, hq_eq⟩ :=
      horient C₂a q₀ hq₀_pos hq₀_lt
    have hperm1 : C₁b.verts.Perm C₁.verts := hC1b_perm.trans (C₁.rotate_perm r₁)
    have hperm2 : C₂b.verts.Perm C₂.verts := hC2b_perm.trans (C₂.rotate_perm r₂)
    apply hcontra
    obtain ⟨C', hlt⟩ := exists_longer_cycle_of_two_paths C₁b C₂b (by omega)
      (fun w hw1 hw2 => hdisj_list (hperm1.mem_iff.mp hw1) (hperm2.mem_iff.mp hw2))
      p q hp0 hpk hp_half hq0 hqk hq_half H₁ H₂
      hH1_len hH1_nd hH1_ch (hC1b_0.trans hC1a_0).symm (hC2b_0.trans hC2a_0).symm
      (fun i hi1 hi2 => ⟨fun h => (hH1_int i hi1 hi2).1 (List.mem_toFinset.mpr (hperm1.mem_iff.mp h)),
                         fun h => (hH1_int i hi1 hi2).2 (List.mem_toFinset.mpr (hperm2.mem_iff.mp h))⟩)
      hH2_len hH2_nd hH2_ch (hp_eq.trans hp₀_eq).symm (hq_eq.trans hq₀_eq).symm
      (fun i hi1 hi2 => ⟨fun h => (hH2_int i hi1 hi2).1 (List.mem_toFinset.mpr (hperm1.mem_iff.mp h)),
                         fun h => (hH2_int i hi1 hi2).2 (List.mem_toFinset.mpr (hperm2.mem_iff.mp h))⟩)
      hH_disj
    exact ⟨C', by omega⟩
  · by_cases h1 : (S₁ ∩ S₂).card = 1
    · -- Case 1: S₁ ∩ S₂ = {x}
      obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp h1
      have hx1 : x ∈ C₁.verts := List.mem_toFinset.mp (Finset.mem_inter.mp (by rw [hx_eq]; simp)).1
      have hx2 : x ∈ C₂.verts := List.mem_toFinset.mp (Finset.mem_inter.mp (by rw [hx_eq]; simp)).2
      let A := S₁.erase x
      let B := S₂.erase x
      have hAB : Disjoint A B := by
        rw [Finset.disjoint_left]; intro w hwA hwB
        have hw_inter : w ∈ S₁ ∩ S₂ := Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hwA).2, (Finset.mem_erase.mp hwB).2⟩
        rw [hx_eq, Finset.mem_singleton] at hw_inter
        exact (Finset.mem_erase.mp hwA).1 hw_inter
      have hA_card : A.card = k - 1 := by
        show (S₁.erase x).card = k - 1
        rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr hx1), hS1_card]
      have hB_card : B.card = k - 1 := by
        show (S₂.erase x).card = k - 1
        rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr hx2), hS2_card]
      obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
      obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
      -- Path in G - {x} from a₀ to b₀, trimmed between A and B
      obtain ⟨L, hLne, hLpath, hLhead, hLlast, hLavoid⟩ :=
        exists_listPath_in_induce (h3conn {x} (by simp))
          (by simpa using (Finset.mem_erase.mp ha₀).1)
          (by simpa using (Finset.mem_erase.mp hb₀).1)
      obtain ⟨H, hH_len, hH_nd, hH_ch, hH_sub, hH_s, hH_e, hH_int⟩ :=
        trim_path_between hLpath hAB (hLhead.symm ▸ ha₀) (hLlast.symm ▸ hb₀)
      -- Rotate C₁ and C₂ so both start at x
      obtain ⟨r₁, hr₁, hr₁_eq⟩ := List.mem_iff_getElem.mp hx1
      obtain ⟨r₂, hr₂, hr₂_eq⟩ := List.mem_iff_getElem.mp hx2
      let C₁a := C₁.rotate r₁
      let C₂a := C₂.rotate r₂
      have hC1a_len : C₁a.verts.length = k := C₁.rotate_length r₁
      have hC2a_len : C₂a.verts.length = k := by rw [C₂.rotate_length r₂, hk2]
      have hC1a_0 : C₁a.verts[0]'(by omega) = x := (C₁.rotate_getElem_zero r₁ hr₁).trans hr₁_eq
      have hC2a_0 : C₂a.verts[0]'(by omega) = x := (C₂.rotate_getElem_zero r₂ hr₂).trans hr₂_eq
      have hHs_in : H[0]'(by omega) ∈ C₁a.verts :=
        (C₁.rotate_perm r₁).mem_iff.mpr (List.mem_toFinset.mp (Finset.mem_erase.mp hH_s).2)
      have hHe_in : H[H.length - 1]'(by omega) ∈ C₂a.verts :=
        (C₂.rotate_perm r₂).mem_iff.mpr (List.mem_toFinset.mp (Finset.mem_erase.mp hH_e).2)
      obtain ⟨p₀, hp₀_lt, hp₀_eq⟩ := List.mem_iff_getElem.mp hHs_in
      obtain ⟨q₀, hq₀_lt, hq₀_eq⟩ := List.mem_iff_getElem.mp hHe_in
      have hp₀_pos : 0 < p₀ := by
        by_contra h
        have hpz : p₀ = 0 := by omega
        subst hpz
        exact (Finset.mem_erase.mp hH_s).1 (hp₀_eq.symm.trans hC1a_0)
      have hq₀_pos : 0 < q₀ := by
        by_contra h
        have hqz : q₀ = 0 := by omega
        subst hqz
        exact (Finset.mem_erase.mp hH_e).1 (hq₀_eq.symm.trans hC2a_0)
      -- Orient C₁a so 2 * p ≥ k, and orient C₂a so 2 * (k - q) ≥ k (i.e. 2 * q ≤ k)
      have horient_ge : ∃ (C₁b : ListCycle G) (p : ℕ) (hpk : p < C₁b.verts.length),
          C₁b.verts.length = k ∧ C₁b.verts.Perm C₁.verts ∧
          C₁b.verts[0]'(by have := C₁b.three_le; omega) = x ∧
          0 < p ∧ k ≤ 2 * p ∧ C₁b.verts[p]'hpk = H[0]'(by omega) := by
        by_cases hhalf : k ≤ 2 * p₀
        · exact ⟨C₁a, p₀, hp₀_lt, hC1a_len, C₁.rotate_perm r₁, hC1a_0, hp₀_pos, hhalf, hp₀_eq⟩
        · refine ⟨C₁a.revKeepZero, k - p₀, by rw [C₁a.revKeepZero_length, hC1a_len]; omega,
            by rw [C₁a.revKeepZero_length, hC1a_len],
            C₁a.revKeepZero_perm.trans (C₁.rotate_perm r₁),
            by rw [C₁a.revKeepZero_getElem_zero, hC1a_0], by omega, by omega, ?_⟩
          rw [C₁a.revKeepZero_getElem_pos (k - p₀) (by omega) (by omega)]
          have : C₁a.verts.length - (k - p₀) = p₀ := by omega
          simpa [this] using hp₀_eq
      have horient_le : ∃ (C₂b : ListCycle G) (q : ℕ) (hqk : q < C₂b.verts.length),
          C₂b.verts.length = k ∧ C₂b.verts.Perm C₂.verts ∧
          C₂b.verts[0]'(by have := C₂b.three_le; omega) = x ∧
          0 < q ∧ 2 * q ≤ k ∧ C₂b.verts[q]'hqk = H[H.length - 1]'(by omega) := by
        by_cases hhalf : 2 * q₀ ≤ k
        · exact ⟨C₂a, q₀, hq₀_lt, hC2a_len, C₂.rotate_perm r₂, hC2a_0, hq₀_pos, hhalf, hq₀_eq⟩
        · refine ⟨C₂a.revKeepZero, k - q₀, by rw [C₂a.revKeepZero_length, hC2a_len]; omega,
            by rw [C₂a.revKeepZero_length, hC2a_len],
            C₂a.revKeepZero_perm.trans (C₂.rotate_perm r₂),
            by rw [C₂a.revKeepZero_getElem_zero, hC2a_0], by omega, by omega, ?_⟩
          rw [C₂a.revKeepZero_getElem_pos (k - q₀) (by omega) (by omega)]
          have : C₂a.verts.length - (k - q₀) = q₀ := by omega
          simpa [this] using hq₀_eq
      obtain ⟨C₁b, p, hpk, hC1b_len, hperm1, hC1b_0, hp0, hp_half, hp_eq⟩ := horient_ge
      obtain ⟨C₂b, q, hqk, hC2b_len, hperm2, hC2b_0, hq0, hq_half, hq_eq⟩ := horient_le
      apply hcontra
      obtain ⟨C', hlt⟩ := exists_longer_cycle_of_one_path C₁b C₂b (by omega)
        (hC1b_0.trans hC2b_0.symm) p q hp0 hpk hq0 hqk
        (fun i hi1 hip hmem => by
          have hw_inter : C₁b.verts[i]'(by omega) ∈ S₁ ∩ S₂ :=
            Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (hperm1.mem_iff.mp (List.getElem_mem _)),
                                  List.mem_toFinset.mpr (hperm2.mem_iff.mp hmem)⟩
          rw [hx_eq, Finset.mem_singleton] at hw_inter
          have : i = 0 := nodup_getElem_inj C₁b.nodup (by omega) (by omega) (hw_inter.trans hC1b_0.symm)
          omega)
        (fun hmem => by
          have hw_inter : C₂b.verts[q]'hqk ∈ S₁ ∩ S₂ :=
            Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (hperm1.mem_iff.mp hmem),
                                  List.mem_toFinset.mpr (hperm2.mem_iff.mp (List.getElem_mem _))⟩
          rw [hx_eq, Finset.mem_singleton] at hw_inter
          exact (Finset.mem_erase.mp hH_e).1 (hq_eq.symm.trans hw_inter))
        H hH_len hH_nd hH_ch hp_eq.symm hq_eq.symm
        (fun i hi1 hi2 => by
          have hne_x : H[i]'(by omega) ≠ x := by
            have := hLavoid (H[i]'(by omega)) (hH_sub _ (List.getElem_mem _))
            simpa using this
          refine ⟨fun h1m => (hH_int i hi1 hi2).1 (Finset.mem_erase.mpr ⟨hne_x, List.mem_toFinset.mpr (hperm1.mem_iff.mp h1m)⟩),
                  fun h2m => (hH_int i hi1 hi2).2 (Finset.mem_erase.mpr ⟨hne_x, List.mem_toFinset.mpr (hperm2.mem_iff.mp h2m)⟩)⟩)
        (by omega)
      exact ⟨C', by omega⟩
    · -- Case 2: (S₁ ∩ S₂).card = 2, say S₁ ∩ S₂ = {x, y}
      have h2 : (S₁ ∩ S₂).card = 2 := by omega
      obtain ⟨x, y, hxy, hxy_eq⟩ := Finset.card_eq_two.mp h2
      have hx1 : x ∈ C₁.verts := List.mem_toFinset.mp (Finset.mem_inter.mp (by rw [hxy_eq]; simp)).1
      have hx2 : x ∈ C₂.verts := List.mem_toFinset.mp (Finset.mem_inter.mp (by rw [hxy_eq]; simp)).2
      have hy1 : y ∈ C₁.verts := List.mem_toFinset.mp (Finset.mem_inter.mp (by rw [hxy_eq]; simp)).1
      have hy2 : y ∈ C₂.verts := List.mem_toFinset.mp (Finset.mem_inter.mp (by rw [hxy_eq]; simp)).2
      let A := S₁ \ {x, y}
      let B := S₂ \ {x, y}
      have hAB : Disjoint A B := by
        rw [Finset.disjoint_left]; intro w hwA hwB
        rw [Finset.mem_sdiff] at hwA hwB
        have hw_inter : w ∈ S₁ ∩ S₂ := Finset.mem_inter.mpr ⟨hwA.1, hwB.1⟩
        rw [hxy_eq] at hw_inter
        exact hwA.2 hw_inter
      have hA_pos : 0 < A.card := by
        have hsub : ({x, y} : Finset V) ⊆ S₁ := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> exact List.mem_toFinset.mpr (by assumption)
        have hcardA : A.card = S₁.card - ({x, y} : Finset V).card := Finset.card_sdiff_of_subset hsub
        rw [Finset.card_pair hxy] at hcardA; omega
      have hB_pos : 0 < B.card := by
        have hsub : ({x, y} : Finset V) ⊆ S₂ := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> exact List.mem_toFinset.mpr (by assumption)
        have hcardB : B.card = S₂.card - ({x, y} : Finset V).card := Finset.card_sdiff_of_subset hsub
        rw [Finset.card_pair hxy] at hcardB; omega
      obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp hA_pos
      obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp hB_pos
      -- Path in G - {x, y} from a₀ to b₀, trimmed between A and B
      obtain ⟨L, hLne, hLpath, hLhead, hLlast, hLavoid⟩ :=
        exists_listPath_in_induce (h3conn {x, y} (by rw [Finset.card_pair hxy]))
          (by simpa using (Finset.mem_sdiff.mp ha₀).2)
          (by simpa using (Finset.mem_sdiff.mp hb₀).2)
      obtain ⟨H, hH_len, hH_nd, hH_ch, hH_sub, hH_s, hH_e, hH_int⟩ :=
        trim_path_between hLpath hAB (hLhead.symm ▸ ha₀) (hLlast.symm ▸ hb₀)
      -- Helper: orient cycle C containing x, y, a (a ∉ {x, y}) so C'[0] = x, C'[p] = a, C'[l] = y with 0 < p < l < k
      have horient2 : ∀ (C : ListCycle G) (a : V),
          C.verts.length = k → x ∈ C.verts → y ∈ C.verts → a ∈ C.verts → a ≠ x → a ≠ y →
          ∃ (C' : ListCycle G) (p l : ℕ) (hpk' : p < C'.verts.length) (hlk' : l < C'.verts.length),
            C'.verts.length = k ∧ C'.verts.Perm C.verts ∧
            C'.verts[0]'(by have := C'.three_le; omega) = x ∧
            0 < p ∧ p < l ∧
            C'.verts[p]'hpk' = a ∧ C'.verts[l]'hlk' = y := by
        intro C a hCk hxC hyC haC hax hay
        obtain ⟨r, hr, hr_eq⟩ := List.mem_iff_getElem.mp hxC
        let Ca := C.rotate r
        have hCa_len : Ca.verts.length = k := by rw [C.rotate_length r, hCk]
        have hCa_0 : Ca.verts[0]'(by omega) = x := (C.rotate_getElem_zero r hr).trans hr_eq
        obtain ⟨p₀, hp₀, hp₀_eq⟩ := List.mem_iff_getElem.mp ((C.rotate_perm r).mem_iff.mpr haC)
        obtain ⟨l₀, hl₀, hl₀_eq⟩ := List.mem_iff_getElem.mp ((C.rotate_perm r).mem_iff.mpr hyC)
        have hp₀_lt_k : p₀ < k := by change p₀ < Ca.verts.length at hp₀; omega
        have hl₀_lt_k : l₀ < k := by change l₀ < Ca.verts.length at hl₀; omega
        have hp₀_pos : 0 < p₀ := by
          by_contra h
          have hz : p₀ = 0 := by omega
          subst hz
          exact hax (hp₀_eq.symm.trans hCa_0)
        have hl₀_pos : 0 < l₀ := by
          by_contra h
          have hz : l₀ = 0 := by omega
          subst hz
          exact hxy.symm (hl₀_eq.symm.trans hCa_0)
        have hp_ne_l : p₀ ≠ l₀ := fun h => hay (hp₀_eq.symm.trans (h ▸ hl₀_eq))
        by_cases hlt : p₀ < l₀
        · exact ⟨Ca, p₀, l₀, hp₀, hl₀, hCa_len, C.rotate_perm r, hCa_0, hp₀_pos, hlt, hp₀_eq, hl₀_eq⟩
        · refine ⟨Ca.revKeepZero, k - p₀, k - l₀,
            by rw [Ca.revKeepZero_length, hCa_len]; omega,
            by rw [Ca.revKeepZero_length, hCa_len]; omega,
            by rw [Ca.revKeepZero_length, hCa_len],
            Ca.revKeepZero_perm.trans (C.rotate_perm r),
            by rw [Ca.revKeepZero_getElem_zero, hCa_0], by omega, by omega, ?_, ?_⟩
          · rw [Ca.revKeepZero_getElem_pos (k - p₀) (by omega) (by omega)]
            have : Ca.verts.length - (k - p₀) = p₀ := by omega
            simpa [this] using hp₀_eq
          · rw [Ca.revKeepZero_getElem_pos (k - l₀) (by omega) (by omega)]
            have : Ca.verts.length - (k - l₀) = l₀ := by omega
            simpa [this] using hl₀_eq
      have hHs_ne : H[0]'(by omega) ≠ x ∧ H[0]'(by omega) ≠ y := by
        have := (Finset.mem_sdiff.mp hH_s).2
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this
        exact this
      have hHe_ne : H[H.length - 1]'(by omega) ≠ x ∧ H[H.length - 1]'(by omega) ≠ y := by
        have := (Finset.mem_sdiff.mp hH_e).2
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this
        exact this
      obtain ⟨C₁b, p, l₁, hpk, hl1k, hC1b_len, hperm1, hC1b_0, hp0, hpl1, hp_eq, hl1_eq⟩ :=
        horient2 C₁ (H[0]'(by omega)) rfl hx1 hy1 (List.mem_toFinset.mp (Finset.mem_sdiff.mp hH_s).1) hHs_ne.1 hHs_ne.2
      obtain ⟨C₂b, q, l₂, hqk, hl2k, hC2b_len, hperm2, hC2b_0, hq0, hql2, hq_eq, hl2_eq⟩ :=
        horient2 C₂ (H[H.length - 1]'(by omega)) hk2 hx2 hy2 (List.mem_toFinset.mp (Finset.mem_sdiff.mp hH_e).1) hHe_ne.1 hHe_ne.2
      -- Apply the unified 1-path lengthening lemma (Way 1 if q ≤ p, Way 3 = swapped with H.reverse if p < q)
      have happly : ∀ (D₁ D₂ : ListCycle G) (p' l₁' q' l₂' : ℕ) (H' : List V)
          (hD1k : D₁.verts.length = k) (hD2k : D₂.verts.length = k)
          (hp'k : p' < D₁.verts.length) (hl₁'k : l₁' < D₁.verts.length)
          (hq'k : q' < D₂.verts.length) (hl₂'k : l₂' < D₂.verts.length)
          (hH'len : 2 ≤ H'.length),
          (∀ w, w ∈ D₁.verts ∧ w ∈ D₂.verts → w = x ∨ w = y) →
          D₁.verts[0]'(by have := D₁.three_le; omega) = x →
          D₂.verts[0]'(by have := D₂.three_le; omega) = x →
          0 < p' → p' < l₁' → D₁.verts[l₁']'hl₁'k = y →
          0 < q' → q' < l₂' → D₂.verts[l₂']'hl₂'k = y →
          q' ≤ p' →
          H'.Nodup → H'.IsChain G.Adj →
          H'[0]'(by omega) = D₁.verts[p']'hp'k →
          H'[H'.length - 1]'(by omega) = D₂.verts[q']'hq'k →
          (∀ (i : ℕ) (_hi1 : 1 ≤ i) (hi2 : i + 1 < H'.length),
            H'[i]'(by omega) ∉ D₁.verts ∧ H'[i]'(by omega) ∉ D₂.verts) →
          False := by
        intro D₁ D₂ p' l₁' q' l₂' H' hD1k hD2k hp'k hl₁'k hq'k hl₂'k hH'len hinter hD10 hD20
          hp'0 hp'l hl₁'eq hq'0 hq'l hl₂'eq hqp hH'nd hH'ch hH's hH'e hH'int
        apply hcontra
        obtain ⟨C', hlt⟩ := exists_longer_cycle_of_one_path D₁ D₂ (by omega)
          (hD10.trans hD20.symm) p' q' hp'0 hp'k hq'0 hq'k
          (fun i hi1 hip hmem => by
            rcases hinter _ ⟨List.getElem_mem _, hmem⟩ with hx' | hy'
            · have : i = 0 := nodup_getElem_inj D₁.nodup (by omega) (by omega) (hx'.trans hD10.symm)
              omega
            · have : i = l₁' := nodup_getElem_inj D₁.nodup (by omega) (by omega) (hy'.trans hl₁'eq.symm)
              omega)
          (fun hmem => by
            rcases hinter _ ⟨hmem, List.getElem_mem _⟩ with hx' | hy'
            · have : q' = 0 := nodup_getElem_inj D₂.nodup (by omega) (by omega) (hx'.trans hD20.symm)
              omega
            · have : q' = l₂' := nodup_getElem_inj D₂.nodup (by omega) (by omega) (hy'.trans hl₂'eq.symm)
              omega)
          H' hH'len hH'nd hH'ch hH's hH'e hH'int (by omega)
        exact ⟨C', by omega⟩
      have hinter12 : ∀ w, w ∈ C₁b.verts ∧ w ∈ C₂b.verts → w = x ∨ w = y := by
        rintro w ⟨hw1, hw2⟩
        have hmem : w ∈ S₁ ∩ S₂ :=
          Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (hperm1.mem_iff.mp hw1),
                                List.mem_toFinset.mpr (hperm2.mem_iff.mp hw2)⟩
        rw [hxy_eq, Finset.mem_insert, Finset.mem_singleton] at hmem
        exact hmem
      have hH_int_C : ∀ (i : ℕ) (_hi1 : 1 ≤ i) (hi2 : i + 1 < H.length),
          H[i]'(by omega) ∉ C₁b.verts ∧ H[i]'(by omega) ∉ C₂b.verts := by
        intro i hi1 hi2
        have hnot_xy : H[i]'(by omega) ∉ ({x, y} : Finset V) := by
          have := hLavoid (H[i]'(by omega)) (hH_sub _ (List.getElem_mem _))
          simpa using this
        exact ⟨fun h1m => (hH_int i hi1 hi2).1 (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (hperm1.mem_iff.mp h1m), hnot_xy⟩),
               fun h2m => (hH_int i hi1 hi2).2 (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (hperm2.mem_iff.mp h2m), hnot_xy⟩)⟩
      by_cases hqp : q ≤ p
      · exact happly C₁b C₂b p l₁ q l₂ H hC1b_len hC2b_len hpk hl1k hqk hl2k hH_len
          hinter12 hC1b_0 hC2b_0 hp0 hpl1 hl1_eq hq0 hql2 hl2_eq hqp
          hH_nd hH_ch hp_eq.symm hq_eq.symm hH_int_C
      · exact happly C₂b C₁b q l₂ p l₁ H.reverse hC2b_len hC1b_len hqk hl2k hpk hl1k
          (by simpa using hH_len)
          (fun w ⟨h2, h1⟩ => hinter12 w ⟨h1, h2⟩) hC2b_0 hC1b_0
          hq0 hql2 hl2_eq hp0 hpl1 hl1_eq (by omega)
          (List.nodup_reverse.mpr hH_nd) (isChain_adj_reverse hH_ch)
          (by rw [List.getElem_reverse]; simpa using hq_eq.symm)
          (by
            rw [List.getElem_reverse]
            have hidx : H.length - 1 - (H.reverse.length - 1) = 0 := by
              rw [List.length_reverse]; omega
            simp only [hidx]
            exact hp_eq.symm)
          (fun i hi1 hi2 => by
            simp only [List.length_reverse] at hi2
            rw [List.getElem_reverse]
            have h := hH_int_C (H.length - 1 - i) (by omega) (by omega)
            exact ⟨h.2, h.1⟩)

/-! ### Part 5: Automorphism double-counting and Babai's theorem -/

/-- Automorphism orbit-stabilizer counting: for a finite vertex-transitive graph `G`,
if `S : Finset V` satisfies `3 ≤ (S ∩ S.image φ).card` for every automorphism `φ : G ≃g G`,
then `3 * Fintype.card V ≤ S.card ^ 2`. -/
private lemma three_mul_card_le_sq_of_vt_inter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (htrans : IsVertexTransitive G)
    (S : Finset V) (hinter : ∀ φ : G ≃g G, 3 ≤ (S ∩ S.image φ).card) :
    3 * Fintype.card V ≤ S.card ^ 2 := by
  classical
  let toPerm : (G ≃g G) → (V ≃ V) := fun φ => φ.toEquiv
  have htoPerm_inj : Function.Injective toPerm := by
    intro φ₁ φ₂ h
    exact RelIso.ext fun x => Equiv.congr_fun h x
  let : Fintype (G ≃g G) := Fintype.ofInjective toPerm htoPerm_inj
  -- Step 1: For every u v : V, Fintype.card V * #{φ | φ u = v} = Fintype.card (G ≃g G)
  have hfiber_eq : ∀ (u v₁ v₂ : V),
      (Finset.univ.filter fun φ : G ≃g G => φ u = v₁).card =
      (Finset.univ.filter fun φ : G ≃g G => φ u = v₂).card := by
    intro u v₁ v₂
    obtain ⟨ψ, hψ⟩ := htrans v₁ v₂
    refine Finset.card_bij (fun φ _ => φ.trans ψ) ?_ ?_ ?_
    · intro φ hφ
      rw [Finset.mem_filter] at hφ ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      change ψ (φ u) = v₂
      rw [hφ.2, hψ]
    · intro φ₁ _ φ₂ _ heq
      exact RelIso.ext fun x => ψ.injective (by
        have := congrArg (fun f : G ≃g G => f x) heq
        exact this)
    · intro φ' hφ'
      rw [Finset.mem_filter] at hφ'
      refine ⟨φ'.trans ψ.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · change ψ.symm (φ' u) = v₁
        rw [hφ'.2, ← hψ, ψ.symm_apply_apply]
      · exact RelIso.ext fun x => ψ.apply_symm_apply (φ' x)
  have hfiber_mul : ∀ (u v : V),
      Fintype.card V * (Finset.univ.filter fun φ : G ≃g G => φ u = v).card =
      Fintype.card (G ≃g G) := by
    intro u v
    have hpart : Fintype.card (G ≃g G) =
        ∑ w : V, (Finset.univ.filter fun φ : G ≃g G => φ u = w).card := by
      rw [← Finset.card_univ]
      exact Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    rw [hpart]
    have hconst : ∑ w : V, (Finset.univ.filter fun φ : G ≃g G => φ u = w).card =
        ∑ _w : V, (Finset.univ.filter fun φ : G ≃g G => φ u = v).card :=
      Finset.sum_congr rfl fun w _ => hfiber_eq u w v
    rw [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  -- Step 2: Express (S ∩ S.image φ).card as a double indicator sum over S × S
  have hinter_sum : ∀ φ : G ≃g G,
      (S ∩ S.image φ).card = ∑ u ∈ S, ∑ v ∈ S, if φ u = v then 1 else 0 := by
    intro φ
    have hbij : (S ∩ S.image φ).card = (S.filter fun u => φ u ∈ S).card := by
      symm
      refine Finset.card_bij (fun u _ => φ u) ?_ ?_ ?_
      · intro u hu
        rw [Finset.mem_filter] at hu
        exact Finset.mem_inter.mpr ⟨hu.2, Finset.mem_image_of_mem φ hu.1⟩
      · intro u₁ _ u₂ _ h; exact φ.injective h
      · intro w hw
        rw [Finset.mem_inter, Finset.mem_image] at hw
        obtain ⟨hwS, ⟨u, huS, rfl⟩⟩ := hw
        exact ⟨u, Finset.mem_filter.mpr ⟨huS, hwS⟩, rfl⟩
    rw [hbij, Finset.card_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hmem : φ u ∈ S
    · simp [hmem]
    · simp [hmem]
  -- Step 3: Double-count ∑ φ, (S ∩ S.image φ).card
  have hsum_id : Fintype.card V * ∑ φ : G ≃g G, (S ∩ S.image φ).card =
      S.card ^ 2 * Fintype.card (G ≃g G) := by
    have hswap : ∑ φ : G ≃g G, (S ∩ S.image φ).card =
        ∑ u ∈ S, ∑ v ∈ S, (Finset.univ.filter fun φ : G ≃g G => φ u = v).card := by
      calc ∑ φ : G ≃g G, (S ∩ S.image φ).card
          = ∑ φ : G ≃g G, ∑ u ∈ S, ∑ v ∈ S, if φ u = v then 1 else 0 :=
            Finset.sum_congr rfl fun φ _ => hinter_sum φ
        _ = ∑ u ∈ S, ∑ φ : G ≃g G, ∑ v ∈ S, if φ u = v then 1 else 0 := Finset.sum_comm
        _ = ∑ u ∈ S, ∑ v ∈ S, ∑ φ : G ≃g G, if φ u = v then 1 else 0 :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ u ∈ S, ∑ v ∈ S, (Finset.univ.filter fun φ : G ≃g G => φ u = v).card := by
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
            rw [Finset.card_filter]
    rw [hswap, Finset.mul_sum]
    calc ∑ u ∈ S, Fintype.card V * ∑ v ∈ S, (Finset.univ.filter fun φ : G ≃g G => φ u = v).card
        = ∑ u ∈ S, ∑ v ∈ S, Fintype.card V * (Finset.univ.filter fun φ : G ≃g G => φ u = v).card :=
          Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
      _ = ∑ u ∈ S, ∑ _v ∈ S, Fintype.card (G ≃g G) :=
          Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hfiber_mul u v
      _ = S.card ^ 2 * Fintype.card (G ≃g G) := by
          simp [sq, mul_assoc]
  have hsum_lb : 3 * Fintype.card (G ≃g G) ≤ ∑ φ : G ≃g G, (S ∩ S.image φ).card := by
    calc 3 * Fintype.card (G ≃g G)
        = ∑ _φ : G ≃g G, 3 := by simp [mul_comm]
      _ ≤ ∑ φ : G ≃g G, (S ∩ S.image φ).card := Finset.sum_le_sum fun φ _ => hinter φ
  have hmul_le : 3 * Fintype.card V * Fintype.card (G ≃g G) ≤ S.card ^ 2 * Fintype.card (G ≃g G) := by
    calc 3 * Fintype.card V * Fintype.card (G ≃g G)
        = Fintype.card V * (3 * Fintype.card (G ≃g G)) := by ring
      _ ≤ Fintype.card V * ∑ φ : G ≃g G, (S ∩ S.image φ).card := Nat.mul_le_mul_left _ hsum_lb
      _ = S.card ^ 2 * Fintype.card (G ≃g G) := hsum_id
  have hAut_pos : 0 < Fintype.card (G ≃g G) := Fintype.card_pos_iff.mpr ⟨SimpleGraph.Iso.refl⟩
  exact Nat.le_of_mul_le_mul_right hmul_le hAut_pos

private lemma sqrt_le_of_mul_le_sq {n k : ℕ} (h : 3 * n ≤ k ^ 2) :
    Real.sqrt (3 * (n : ℝ)) ≤ (k : ℝ) := by
  rw [Real.sqrt_le_iff]
  refine ⟨Nat.cast_nonneg k, ?_⟩
  exact_mod_cast h

end BabaiProof

/-- **Babai's theorem (1979)**: Every finite, connected, vertex-transitive graph on `n ≥ 3`
vertices contains a cycle of length at least `√(3n)`. -/
theorem lovasz_conjecture.variants.babai
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (htrans : IsVertexTransitive G) (hcard : 3 ≤ Fintype.card V) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧
      Real.sqrt (3 * Fintype.card V) ≤ (c.length : ℝ) := by
  have : Nonempty V := hconn.nonempty
  -- Helper: finish from any ListCycle C with 3 * |V| ≤ C.verts.length ^ 2
  have hfinish : ∀ C : ListCycle G, 3 * Fintype.card V ≤ C.verts.length ^ 2 →
      ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧
        Real.sqrt (3 * Fintype.card V) ≤ (c.length : ℝ) := by
    intro C hsq
    obtain ⟨v, c, hc, hclen⟩ := C.toWalk
    exact ⟨v, c, hc, hclen ▸ sqrt_le_of_mul_le_sq hsq⟩
  -- Case 1: G is complete
  by_cases hcomp : ∀ u v : V, u ≠ v → G.Adj u v
  · obtain ⟨C, hClen⟩ := exists_hamiltonian_cycle_of_complete G hcard hcomp
    exact hfinish C (by rw [hClen, sq]; nlinarith)
  -- Case 2: G is not complete
  push Not at hcomp
  have hdeg2 : ∀ v : V, 2 ≤ G.degree v := two_le_degree_of_connected_vt G hconn htrans hcard
  obtain ⟨v₀⟩ := hconn.nonempty
  by_cases hd2 : G.degree v₀ = 2
  · -- Subcase 2a: G is 2-regular (hence a single cycle of length |V|)
    have hall2 : ∀ v : V, G.degree v = 2 := fun v => (degree_eq_of_vt G htrans v v₀).trans hd2
    obtain ⟨C, hClen⟩ := exists_hamiltonian_cycle_of_two_regular G hconn hcard hall2
    exact hfinish C (by rw [hClen, sq]; nlinarith)
  · -- Subcase 2b: G is d-regular with d ≥ 3 and not complete, hence 3-connected
    have hdeg3 : ∀ v : V, 3 ≤ G.degree v := fun v => by
      have h1 := hdeg2 v₀
      have h2 := degree_eq_of_vt G htrans v v₀
      omega
    have h3conn := three_connected_of_vt_deg_ge_three G hconn htrans hcomp hdeg3
    obtain ⟨C, hCmax⟩ := exists_longest_listCycle G hdeg2
    have hinter : ∀ φ : G ≃g G, 3 ≤ (C.verts.toFinset ∩ C.verts.toFinset.image φ).card := by
      intro φ
      have himg : C.verts.toFinset.image φ = (C.map φ).verts.toFinset := by
        ext w; simp [ListCycle.map]
      rw [himg]
      exact three_le_inter_longest_cycles hconn h3conn C (C.map φ) hCmax (by simp [ListCycle.map])
    have hsq := three_mul_card_le_sq_of_vt_inter G htrans C.verts.toFinset hinter
    rw [List.toFinset_card_of_nodup C.nodup] at hsq
    exact hfinish C hsq

end LovaszConjecture

