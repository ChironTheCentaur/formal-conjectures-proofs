module

public import Mathlib

/-!
# Erdős Problem 184: the Erdős–Gallai `O(n log n)` cycle-and-edge decomposition

*References:*
- [erdosproblems.com/184](https://www.erdosproblems.com/184)
- [EGP66] Erdős, Paul and Goodman, A. W. and Pósa, Lajos, The representation of a graph by set
  intersections. Canadian J. Math. (1966), 106-112.

Upstream statement: `google-deepmind/formal-conjectures` @ `5df6107b116f`,
`FormalConjectures/ErdosProblems/184.lean`, theorem `erdos_184.variants.n_log_n`. The definition
`IsCycleOrEdge` and the theorem's binders and conclusion are copied verbatim; `IsDecomposition`
is copied verbatim from `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Decomposition.lean`
at the same commit. The `@[category]`/`@[AMS]` attributes are omitted (Mathlib-only module).

The main `erdos_184` (`O(n)`) was proved in Lean by OpenAI [OAI26a] and implies this variant;
this module gives a short self-contained Mathlib-only proof of the weaker `O(n log n)` bound.

## Proof

Peel long cycles. Let `K` be the current graph, with `m` edges on `n` vertices.

* If `m ≥ 2n`, put `k = ⌊m / n⌋ ≥ 2`. The degree sum `2m` exceeds `2 (k - 1) n`, so deleting
  vertices of degree `< k` one at a time stops at a nonempty core of minimum degree `≥ k`
  (`exists_core`). In the core, a longest path `p` starting at `u` has every neighbour of `u` on
  it, and `u` has `≥ k` of them at distinct positions, so one sits at position `i ≥ k`; closing
  `p[0..i]` gives a cycle of length `≥ k + 1 > m / n` (`exists_long_cycle`). Remove it.
* If `0 < m < 2n`, remove a single edge.

Each cycle removal multiplies `m + 1` by at most `1 - 1/n`, so with the potential
`2n + n log (m + 1)` it pays for itself (`log_step`); single edges cost `< 2n` in total. With
`m ≤ n²` this is `2n + n log (n² + 1) = O(n log n)`.
-/

@[expose] public section

set_option autoImplicit false

open Filter SimpleGraph

namespace SimpleGraph

/--
`D` is a decomposition of `G` into edge-disjoint subgraphs: the edge sets of the members of `D`
are pairwise disjoint and their union is the edge set of `G`.
-/
def IsDecomposition {V : Type*} (G : SimpleGraph V) (D : Finset G.Subgraph) : Prop :=
  Set.PairwiseDisjoint (D : Set G.Subgraph) (fun H ↦ H.edgeSet) ∧
  (⋃ H ∈ D, H.edgeSet) = G.edgeSet

end SimpleGraph

namespace Erdos184

/--
A graph $H$ is a cycle or an edge if it is connected and 2-regular, or if it has exactly one edge.
-/
def IsCycleOrEdge {U : Type*} [Fintype U] (H : SimpleGraph U) : Prop :=
  open scoped Classical in
  (H.Connected ∧ H.IsRegularOfDegree 2) ∨ H.edgeFinset.card = 1

namespace NLogN

variable {V : Type*} {G : SimpleGraph V}

lemma edgeSet_deleteEdges (K : G.Subgraph) (s : Set (Sym2 V)) :
    (K.deleteEdges s).edgeSet = K.edgeSet \ s := by
  ext e
  induction e using Sym2.ind with
  | _ a b => simp [Subgraph.deleteEdges_adj]

/-- The subgraph traced by a cycle is a cycle. -/
lemma isCycleOrEdge_toSubgraph {u : V} (c : G.Walk u u) (hc : c.IsCycle)
    [Fintype c.toSubgraph.verts] :
    IsCycleOrEdge c.toSubgraph.coe := by
  classical
  left
  refine ⟨c.toSubgraph_connected.coe, ?_⟩
  intro v
  rw [Subgraph.coe_degree, ← Subgraph.finset_card_neighborSet_eq_degree,
    ← Set.ncard_eq_toFinset_card']
  exact hc.ncard_neighborSet_toSubgraph_eq_two (c.mem_verts_toSubgraph.mp v.2)

/-- A single edge. -/
lemma isCycleOrEdge_subgraphOfAdj {a b : V} (h : G.Adj a b) [Fintype (G.subgraphOfAdj h).verts] :
    IsCycleOrEdge (G.subgraphOfAdj h).coe := by
  classical
  right
  rw [Finset.card_eq_one]
  have ha : a ∈ (G.subgraphOfAdj h).verts := by simp
  have hb : b ∈ (G.subgraphOfAdj h).verts := by simp
  refine ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ?_⟩
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    obtain ⟨x, hx⟩ := x
    obtain ⟨y, hy⟩ := y
    simp only [mem_edgeFinset, mem_edgeSet, Subgraph.coe_adj, subgraphOfAdj_adj,
      Finset.mem_singleton]
    constructor
    · intro hxy
      rcases Sym2.eq_iff.mp hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · subst h1; subst h2; rfl
      · subst h1; subst h2; exact Sym2.eq_swap
    · intro hxy
      rcases Sym2.eq_iff.mp hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only [Subtype.mk.injEq] at h1 h2; subst h1; subst h2; rfl
      · simp only [Subtype.mk.injEq] at h1 h2; subst h1; subst h2; exact Sym2.eq_swap


section Core

variable {W : Type*} [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]

/-- Removing `u` from `S` lowers the sum of `S`-degrees by twice the `S`-degree of `u`. -/
lemma sum_card_filter_erase (S : Finset W) {u : W} (hu : u ∈ S) :
    ∑ v ∈ S, (S.filter (H.Adj v)).card =
      ∑ v ∈ S.erase u, ((S.erase u).filter (H.Adj v)).card + 2 * (S.filter (H.Adj u)).card := by
  rw [← Finset.add_sum_erase S _ hu]
  have key : ∀ v ∈ S.erase u, (S.filter (H.Adj v)).card =
      ((S.erase u).filter (H.Adj v)).card + if H.Adj v u then 1 else 0 := by
    intro v _
    rw [Finset.filter_erase]
    split_ifs with h
    · rw [Finset.card_erase_add_one]; simp [hu, h]
    · rw [Finset.erase_eq_of_notMem]; · simp
      simp [h]
  rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, Finset.sum_boole]
  have hsym : ((S.erase u).filter (fun v => H.Adj v u)).card = (S.filter (H.Adj u)).card := by
    congr 1
    ext v
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨-, hv⟩, h⟩; exact ⟨hv, h.symm⟩
    · rintro ⟨hv, h⟩; exact ⟨⟨fun e => H.irrefl (e ▸ h), hv⟩, h.symm⟩
  simp only [Nat.cast_id] at *
  rw [hsym]; ring

/-- Peeling: if the `S`-degree sum exceeds `2 (k-1) |S|`, some nonempty `T ⊆ S` has
minimum `T`-degree at least `k`. -/
lemma exists_core (k : ℕ) (S : Finset W)
    (hS : 2 * (k - 1) * S.card < ∑ v ∈ S, (S.filter (H.Adj v)).card) :
    ∃ T ⊆ S, T.Nonempty ∧ ∀ v ∈ T, k ≤ (T.filter (H.Adj v)).card := by
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases hall : ∀ v ∈ S, k ≤ (S.filter (H.Adj v)).card
    · refine ⟨S, subset_rfl, ?_, hall⟩
      rcases S.eq_empty_or_nonempty with h | h
      · subst h; simp at hS
      · exact h
    · push Not at hall
      obtain ⟨u, hu, hdeg⟩ := hall
      have hsum := sum_card_filter_erase H S hu
      have hcard := Finset.card_erase_add_one hu
      obtain ⟨T, hT, hTne, hTdeg⟩ := ih (S.erase u) (Finset.erase_ssubset hu) (by
        have : 2 * (S.filter (H.Adj u)).card ≤ 2 * (k - 1) := by omega
        have h2 : 2 * (k - 1) * S.card = 2 * (k - 1) * (S.erase u).card + 2 * (k - 1) := by
          rw [← hcard]; ring
        omega)
      exact ⟨T, hT.trans (Finset.erase_subset _ _), hTne, hTdeg⟩


/-- Longest path: minimum degree `≥ k ≥ 2` inside `T` forces a cycle of length `≥ k + 1`. -/
lemma exists_long_cycle [Fintype W] (k : ℕ) (hk : 2 ≤ k) (T : Finset W) (hT : T.Nonempty)
    (hdeg : ∀ v ∈ T, k ≤ (T.filter (H.Adj v)).card) :
    ∃ (w : W) (c : H.Walk w w), c.IsCycle ∧ k + 1 ≤ c.length := by
  classical
  let P : ℕ → Prop := fun j => ∃ (u v : W) (p : H.Walk u v), p.IsPath ∧
    (∀ x ∈ p.support, x ∈ T) ∧ p.length = j
  obtain ⟨x0, hx0⟩ := hT
  have hP0 : P 0 := ⟨x0, x0, Walk.nil, by simp, by simp [hx0], rfl⟩
  have hPj : P (Nat.findGreatest P (Fintype.card W)) := Nat.findGreatest_spec (Nat.zero_le _) hP0
  obtain ⟨u, v, p, hp, hpT, hlen⟩ := hPj
  have hmax : ∀ (u' v' : W) (q : H.Walk u' v'), q.IsPath → (∀ x ∈ q.support, x ∈ T) →
      q.length ≤ p.length := by
    intro u' v' q hq hqT
    rw [hlen]
    exact Nat.le_findGreatest hq.length_lt.le ⟨u', v', q, hq, hqT, rfl⟩
  have hN : ∀ w ∈ T.filter (H.Adj u), w ∈ p.support := by
    intro w hw
    by_contra hns
    rw [Finset.mem_filter] at hw
    have := hmax w v (Walk.cons (hw.2.symm) p)
      (by rw [Walk.cons_isPath_iff]; exact ⟨hp, hns⟩)
      (by
        intro x hx
        rw [Walk.support_cons, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hw.1
        · exact hpT x hx)
    simp at this
  let idx : W → ℕ := fun w => if h : w ∈ p.support then
    Classical.choose (Walk.mem_support_iff_exists_getVert.mp h) else 0
  have hidx : ∀ w ∈ p.support, p.getVert (idx w) = w ∧ idx w ≤ p.length := by
    intro w hw
    simp only [idx, hw]
    exact Classical.choose_spec (Walk.mem_support_iff_exists_getVert.mp hw)
  set N := T.filter (H.Adj u) with hNdef
  have hu : u ∈ T := hpT u p.start_mem_support
  have hNk : k ≤ N.card := hdeg u hu
  have hex : ∃ w ∈ N, k ≤ idx w := by
    by_contra hcon
    push Not at hcon
    have hinj : Set.InjOn idx N := by
      intro a ha b hb hab
      have h1 := (hidx a (hN a ha)).1
      have h2 := (hidx b (hN b hb)).1
      rw [← h1, ← h2, hab]
    have hsub : N.image idx ⊆ Finset.Icc 1 (k - 1) := by
      intro i hi
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hi
      rw [Finset.mem_Icc]
      refine ⟨?_, by have := hcon w hw; omega⟩
      by_contra h0
      have h0' : idx w = 0 := by omega
      have := (hidx w (hN w hw)).1
      rw [h0', Walk.getVert_zero] at this
      rw [hNdef, Finset.mem_filter] at hw
      exact H.irrefl (this ▸ hw.2)
    have := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Nat.card_Icc] at this
    omega
  obtain ⟨w, hwN, hkw⟩ := hex
  obtain ⟨hgw, hil⟩ := hidx w (hN w hwN)
  have hadj : H.Adj u w := (Finset.mem_filter.mp hwN).2
  refine ⟨w, Walk.cons (hadj.symm) ((p.take (idx w)).copy rfl hgw), ?_, ?_⟩
  · rw [Walk.isCycle_iff_isPath_tail_and_le_length]
    refine ⟨?_, ?_⟩
    · rw [Walk.tail_cons]
      exact (Walk.isPath_copy _ _ _).mpr ((Walk.isPath_copy _ _ _).mpr (hp.take _))
    · simp only [Walk.length_cons, Walk.length_copy, Walk.take_length]
      omega
  · simp only [Walk.length_cons, Walk.length_copy, Walk.take_length]
    omega

end Core


section Main

variable [Fintype V]

lemma edgeSet_finite (K : G.Subgraph) : K.edgeSet.Finite := Set.toFinite _

/-- Many edges force a long cycle: if `K` has `m ≥ 2n` edges, it contains a cycle `C` with
`m + 1 ≤ n · |E(C)|`. -/
lemma exists_long_cycle_subgraph (K : G.Subgraph) {m : ℕ} (hm : K.edgeSet.ncard = m)
    (hn0 : 0 < Fintype.card V) (h2 : 2 * Fintype.card V ≤ m) :
    ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.toSubgraph.edgeSet ⊆ K.edgeSet ∧
      m + 1 ≤ Fintype.card V * c.toSubgraph.edgeSet.ncard := by
  classical
  set n := Fintype.card V with hn
  set H := K.spanningCoe with hH
  set k := m / n with hk
  have hk2 : 2 ≤ k := by
    rw [hk, Nat.le_div_iff_mul_le hn0]; linarith
  have hdm := Nat.div_add_mod m n
  have hmod := Nat.mod_lt m hn0
  have hkn : n * k ≤ m := by rw [hk]; exact Nat.mul_div_le m n
  have hedges : H.edgeFinset.card = m := by
    rw [← hm, ← Set.ncard_coe_finset, coe_edgeFinset, hH, Subgraph.edgeSet_spanningCoe]
  have hsum : ∑ v ∈ (Finset.univ : Finset V), (Finset.univ.filter (H.Adj v)).card = 2 * m := by
    rw [← hedges, ← H.sum_degrees_eq_twice_card_edges]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  obtain ⟨T, -, hTne, hTdeg⟩ := exists_core H k Finset.univ (by
    rw [hsum, Finset.card_univ]
    have : (k - 1) * n < k * n := Nat.mul_lt_mul_of_pos_right (by omega) hn0
    have : k * n = n * k := Nat.mul_comm _ _
    nlinarith)
  obtain ⟨w, c, hc, hlen⟩ := exists_long_cycle H k hk2 T hTne hTdeg
  refine ⟨w, c.mapLe K.spanningCoe_le, hc.mapLe _, ?_, ?_⟩
  · rw [Walk.edgeSet_toSubgraph, Walk.edgeSet_mapLe_eq_edgeSet]
    intro e he
    have := c.edges_subset_edgeSet (Walk.mem_edgeSet.mp he)
    rwa [hH, Subgraph.edgeSet_spanningCoe] at this
  · have hcard : c.toSubgraph.edgeSet.ncard = c.length := by
      rw [Walk.edgeSet_toSubgraph]
      have : c.edgeSet = ↑c.edges.toFinset := by ext e; simp [Walk.mem_edgeSet]
      rw [this, Set.ncard_coe_finset, List.toFinset_card_of_nodup hc.edges_nodup,
        Walk.length_edges]
    rw [Walk.edgeSet_toSubgraph, Walk.edgeSet_mapLe_eq_edgeSet, ← Walk.edgeSet_toSubgraph,
      hcard]
    have h1 : m + 1 ≤ n * (k + 1) := by
      have : m % n + 1 ≤ n := hmod
      rw [Nat.mul_add, Nat.mul_one]
      calc m + 1 = n * (m / n) + (m % n + 1) := by omega
        _ ≤ n * k + n := by rw [hk]; omega
    exact h1.trans (Nat.mul_le_mul_left _ hlen)

/-- The potential inequality: removing `ℓ` edges with `n ℓ ≥ m + 1` pays for one item. -/
lemma log_step (n m l : ℕ) (hl : l ≤ m) (hnl : m + 1 ≤ n * l) :
    1 + (n : ℝ) * Real.log ((m - l : ℕ) + 1) ≤ (n : ℝ) * Real.log (m + 1) := by
  have hm1 : (0 : ℝ) < m + 1 := by positivity
  have hm'1 : (0 : ℝ) < ((m - l : ℕ) : ℝ) + 1 := by positivity
  have hcast : (((m - l : ℕ) : ℝ)) = (m : ℝ) - l := by rw [Nat.cast_sub hl]
  set x : ℝ := (m + 1) / (((m - l : ℕ) : ℝ) + 1) with hx
  have hxpos : 0 < x := div_pos hm1 hm'1
  have hlog := Real.one_sub_inv_le_log_of_pos hxpos
  have hsplit : Real.log (m + 1) = Real.log x + Real.log (((m - l : ℕ) : ℝ) + 1) := by
    rw [hx, Real.log_div hm1.ne' hm'1.ne']; ring
  have hinv : 1 - x⁻¹ = (l : ℝ) / (m + 1) := by
    rw [hx, inv_div, hcast]; field_simp; ring
  have hnl' : ((m : ℝ) + 1) ≤ n * l := by exact_mod_cast hnl
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have key : 1 ≤ (n : ℝ) * ((l : ℝ) / (m + 1)) := by
    rw [mul_div_assoc', le_div_iff₀ hm1]; linarith
  rw [hsplit, mul_add]
  have : (n : ℝ) * ((l : ℝ) / (m + 1)) ≤ n * Real.log x := by
    rw [← hinv]; exact mul_le_mul_of_nonneg_left hlog hn0
  linarith

open scoped Classical in
/-- The peeling induction. -/
theorem decomp_bound (m : ℕ) : ∀ K : G.Subgraph, K.edgeSet.ncard = m →
    ∃ D : Finset G.Subgraph, (∀ H ∈ D, IsCycleOrEdge H.coe) ∧
      Set.PairwiseDisjoint (D : Set G.Subgraph) (fun H ↦ H.edgeSet) ∧
      (⋃ H ∈ D, H.edgeSet) = K.edgeSet ∧
      (D.card : ℝ) ≤ 2 * Fintype.card V + Fintype.card V * Real.log (m + 1) ∧
      (m < 2 * Fintype.card V → D.card ≤ m) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro K hK
  set n := Fintype.card V with hn
  have hlog0 : 0 ≤ (n : ℝ) * Real.log (m + 1) :=
    mul_nonneg (by positivity) (Real.log_nonneg (by linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]))
  -- generic step: peel a piece `C ⊆ K` with `ℓ ≥ 1` edges
  have step : ∀ C : G.Subgraph, IsCycleOrEdge C.coe → C.edgeSet ⊆ K.edgeSet →
      1 ≤ C.edgeSet.ncard →
      ∃ D : Finset G.Subgraph, (∀ H ∈ D, IsCycleOrEdge H.coe) ∧
        Set.PairwiseDisjoint (D : Set G.Subgraph) (fun H ↦ H.edgeSet) ∧
        (⋃ H ∈ D, H.edgeSet) = K.edgeSet ∧
        (D.card : ℝ) ≤ 1 + (2 * n + n * Real.log ((m - C.edgeSet.ncard : ℕ) + 1)) ∧
        (m - C.edgeSet.ncard < 2 * n → D.card ≤ 1 + (m - C.edgeSet.ncard)) := by
    intro C hC hCK hl
    set K' := K.deleteEdges C.edgeSet with hK'
    have hK'e : K'.edgeSet = K.edgeSet \ C.edgeSet := edgeSet_deleteEdges K _
    have hK'card : K'.edgeSet.ncard = m - C.edgeSet.ncard := by
      rw [hK'e, Set.ncard_sdiff hCK (edgeSet_finite C), hK]
    have hlt : m - C.edgeSet.ncard < m := by
      have : C.edgeSet.ncard ≤ K.edgeSet.ncard := Set.ncard_le_ncard hCK (edgeSet_finite K)
      omega
    obtain ⟨D', hD'1, hD'2, hD'3, hD'4, hD'5⟩ := ih _ hlt K' hK'card
    have hD'sub : ∀ H ∈ D', H.edgeSet ⊆ K'.edgeSet := by
      intro H hH e he; rw [← hD'3]; exact Set.mem_biUnion hH he
    refine ⟨insert C D', ?_, ?_, ?_, ?_, ?_⟩
    · intro H hH
      rcases Finset.mem_insert.mp hH with rfl | hH
      · exact hC
      · exact hD'1 H hH
    · rw [Finset.coe_insert]
      refine hD'2.insert fun H hH hne => ?_
      rw [Set.disjoint_iff]
      intro e ⟨he1, he2⟩
      have := hD'sub H hH he2
      rw [hK'e] at this
      exact this.2 he1
    · rw [Finset.set_biUnion_insert, hD'3, hK'e, Set.union_sdiff_cancel hCK]
    · have := Finset.card_insert_le C D'
      have : ((insert C D').card : ℝ) ≤ D'.card + 1 := by exact_mod_cast this
      linarith
    · intro h
      exact (Finset.card_insert_le C D').trans (by have := hD'5 h; omega)
  by_cases hm0 : m = 0
  · subst hm0
    refine ⟨∅, by simp, by simp, ?_, by simp, by simp⟩
    have : K.edgeSet = ∅ := (Set.ncard_eq_zero (edgeSet_finite K)).mp hK
    simp [this]
  by_cases h2 : 2 * n ≤ m
  · -- cycle step
    have hn0 : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · exfalso
        have : IsEmpty V := Fintype.card_eq_zero_iff.mp h
        have : K.edgeSet = ∅ := by
          ext e; induction e using Sym2.ind with
          | _ a b => exact isEmptyElim a
        rw [this, Set.ncard_empty] at hK; omega
      · exact h
    obtain ⟨w, c, hc, hsub, hbig⟩ := exists_long_cycle_subgraph K hK hn0 h2
    have hl1 : 1 ≤ c.toSubgraph.edgeSet.ncard := by
      by_contra h0; push Not at h0
      have : c.toSubgraph.edgeSet.ncard = 0 := by omega
      rw [this] at hbig; simp at hbig
    obtain ⟨D, h1, h2', h3, h4, -⟩ :=
      step c.toSubgraph (isCycleOrEdge_toSubgraph c hc) hsub hl1
    refine ⟨D, h1, h2', h3, ?_, fun h => absurd h (by omega)⟩
    have hlm : c.toSubgraph.edgeSet.ncard ≤ m := by
      rw [← hK]; exact Set.ncard_le_ncard hsub (edgeSet_finite K)
    have := log_step n m _ hlm hbig
    linarith
  · -- single-edge step
    push Not at h2
    have hne : K.edgeSet.Nonempty := by
      rw [Set.nonempty_iff_ne_empty]; intro h; rw [h, Set.ncard_empty] at hK; omega
    obtain ⟨e, he⟩ := hne
    induction e using Sym2.ind with
    | _ a b =>
    have hab : K.Adj a b := he
    have hG : G.Adj a b := K.adj_sub hab
    have hsub : (G.subgraphOfAdj hG).edgeSet ⊆ K.edgeSet := by
      rw [edgeSet_subgraphOfAdj]; simpa using he
    have hone : (G.subgraphOfAdj hG).edgeSet.ncard = 1 := by
      rw [edgeSet_subgraphOfAdj, Set.ncard_singleton]
    obtain ⟨D, h1, h2', h3, -, h5⟩ :=
      step _ (isCycleOrEdge_subgraphOfAdj hG) hsub (by rw [hone])
    rw [hone] at h5
    have hc : D.card ≤ m := by have := h5 (by omega); omega
    refine ⟨D, h1, h2', h3, ?_, fun _ => hc⟩
    have : (D.card : ℝ) ≤ m := by exact_mod_cast hc
    have : (m : ℝ) ≤ 2 * n := by exact_mod_cast h2.le
    linarith


/-- The bound function: `2n + n log(n² + 1)`. -/
noncomputable def bound (n : ℕ) : ℝ := 2 * n + n * Real.log ((n : ℝ) ^ 2 + 1)

lemma bound_isBigO : bound =O[atTop] fun n : ℕ ↦ (n : ℝ) * Real.log (n : ℝ) := by
  refine Asymptotics.IsBigO.of_bound 5 ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hlog1 : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hnpos]
    linarith [Real.exp_one_lt_d9]
  have hlogsq : Real.log ((n : ℝ) ^ 2 + 1) ≤ 2 * Real.log n + 1 := by
    have h1 : (n : ℝ) ^ 2 + 1 ≤ Real.exp 1 * n ^ 2 := by
      have := Real.add_one_le_exp (1 : ℝ)
      nlinarith
    calc Real.log ((n : ℝ) ^ 2 + 1) ≤ Real.log (Real.exp 1 * n ^ 2) :=
          Real.log_le_log (by positivity) h1
      _ = 2 * Real.log n + 1 := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_pow]
          push_cast; ring
  have hb0 : 0 ≤ bound n := by
    unfold bound
    have : 0 ≤ Real.log ((n : ℝ) ^ 2 + 1) := Real.log_nonneg (by nlinarith)
    positivity
  have hp0 : 0 ≤ (n : ℝ) * Real.log n := by positivity
  rw [Real.norm_of_nonneg hb0, Real.norm_of_nonneg hp0]
  unfold bound
  have : (n : ℝ) * Real.log ((n : ℝ) ^ 2 + 1) ≤ n * (2 * Real.log n + 1) :=
    mul_le_mul_of_nonneg_left hlogsq hnpos.le
  nlinarith

lemma ncard_edgeSet_le_sq : G.edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  classical
  rw [← coe_edgeFinset, Set.ncard_coe_finset]
  refine (G.card_edgeFinset_le_card_choose_two).trans ?_
  rw [Nat.choose_two_right, sq]
  exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))

end Main

end NLogN

open scoped Classical in
/--
Erdős and Gallai [EGP66] proved that $O(n \log n)$ many cycles and edges suffices.
-/
theorem erdos_184.variants.n_log_n :
    ∃ f : ℕ → ℝ,
      (f =O[atTop] fun n : ℕ ↦ (n : ℝ) * Real.log (n : ℝ)) ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      ∃ (D : Finset G.Subgraph),
        (∀ H ∈ D, IsCycleOrEdge H.coe) ∧
        IsDecomposition G D ∧
        (D.card : ℝ) ≤ f (Fintype.card V) := by
  refine ⟨NLogN.bound, NLogN.bound_isBigO, ?_⟩
  intro V _ _ G
  obtain ⟨D, h1, h2, h3, h4, -⟩ := NLogN.decomp_bound (G := G) _ ⊤ rfl
  refine ⟨D, h1, ⟨h2, by rw [h3, Subgraph.edgeSet_top]⟩, h4.trans ?_⟩
  unfold NLogN.bound
  have hm : (((⊤ : G.Subgraph).edgeSet.ncard : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by
    rw [Subgraph.edgeSet_top]; exact_mod_cast NLogN.ncard_edgeSet_le_sq
  have : Real.log ((((⊤ : G.Subgraph).edgeSet.ncard : ℕ) : ℝ) + 1) ≤
      Real.log ((Fintype.card V : ℝ) ^ 2 + 1) :=
    Real.log_le_log (by positivity) (by linarith)
  have := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (Fintype.card V))
  linarith

end Erdos184
