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
public import FormalConjecturesProofs.AlspachCyclesData
public import FormalConjecturesProofs.AlspachCyclesData11

/-!
# Alspach's conjecture: certified small cases

Alspach's conjecture (1981; proved by Bryant, Horsley and Pettersson, 2014): for odd `n`, `K_n`
decomposes into cycles of any prescribed lengths `3 ≤ m_i ≤ n` with `∑ m_i = n(n-1)/2`.

*References:*
* [Al81] Alspach, B. (1981). "Research problems, Problem 3." *Discrete Math.* 36, p. 333.
* [BHP14] Bryant, D., Horsley, D. and Pettersson, W. (2014). "Cycle decompositions V:
  Complete graphs into cycles of arbitrary lengths." *Proc. London Math. Soc.* 108,
  pp. 1153--1192. [arXiv:1204.3709](https://arxiv.org/abs/1204.3709)

Upstream statement: `google-deepmind/formal-conjectures` @ `5df6107b116f`,
`FormalConjectures/Wikipedia/AlspachConjecture.lean`. `IsCycleDecomposition`, `lengths` and the
statements of `alspach_conjecture.variants.one` / `.three` are copied verbatim; `Cycle`,
`Cycle.edges` and `Cycle.length` are copied verbatim from
`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Cycle.lean` at the same commit. The
`@[category]`/`@[AMS]` attributes are omitted (Mathlib-only module).

## What is proved

* `alspach_conjecture_of_le_eleven`: the upstream `alspach_conjecture` statement with the one
  extra hypothesis `n ≤ 11`. This covers all `1 + 1 + 2 + 20 + 238 + 3311 = 3573` admissible
  length lists for `n = 1, 3, 5, 7, 9, 11`.
* `alspach_conjecture.variants.long_cycles_of_le_eleven`: the same for `variants.long_cycles`.
* `alspach_conjecture.variants.one`, `alspach_conjecture.variants.three`: verbatim.

The general theorem (all odd `n`) and `variants.even` remain open here: the BHP14 proof is a long
inductive construction on top of earlier papers in the series.

## Method

A certificate is a list of vertex lists, one per cycle. `check` is a Boolean test (computed by
the kernel with GMP-backed bitmasks): each list has length `≥ 3`, no repeated vertex, and no
repeated edge; the edge codes `min * n + max` of all cycles are pairwise distinct; and every
edge `i < j` of `K_n` occurs. `sound` turns a passing certificate into the required multiset of
`Cycle`s and proves `IsCycleDecomposition` and `lengths C = m`. `parts` enumerates the
nonincreasing admissible length lists, and `mem_parts` proves that every admissible multiset
(sorted) is among them, so `of_table` reduces each `n` to `decide +kernel` over a finite table.

The tables (`AlspachCyclesData`, `AlspachCyclesData11`) were found by a randomised backtracking
search (own script). They are untrusted data: the kernel re-checks every entry.
-/

@[expose] public section

set_option autoImplicit false

namespace SimpleGraph

variable {V : Type*}

/-- A cycle of `G`, carrying its basepoint. Bundling the basepoint makes the cycles of `G` into a
type, so they can be collected into a `Finset` or a `Multiset`. -/
structure Cycle (G : SimpleGraph V) where
  /-- The vertex the cycle starts and ends at. -/
  base : V
  /-- The closed walk tracing the cycle. -/
  walk : G.Walk base base
  /-- That walk is a cycle. -/
  isCycle : walk.IsCycle

/-- The edges a cycle traverses. -/
def Cycle.edges {G : SimpleGraph V} (c : Cycle G) : List (Sym2 V) := c.walk.edges

/-- The length of a cycle, its number of edges. -/
def Cycle.length {G : SimpleGraph V} (c : Cycle G) : ℕ := c.walk.length

end SimpleGraph

open SimpleGraph Finset

namespace AlspachConjecture

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
/-- A multiset of cycles `C` is a **cycle decomposition** of `G` if every edge of `G` lies on
exactly one of the cycles. -/
def IsCycleDecomposition (G : SimpleGraph V) [DecidableRel G.Adj] (C : Multiset (Cycle G)) :
    Prop :=
  ∀ e ∈ G.edgeFinset, (C.filter fun c => e ∈ c.edges).card = 1

/-- The multiset of cycle lengths of a family of cycles. -/
def lengths {G : SimpleGraph V} (C : Multiset (Cycle G)) : Multiset ℕ :=
  C.map SimpleGraph.Cycle.length

/-! ## Cycles of `K_n` from vertex lists -/

/-- Consecutive entries of `u :: l ++ [v]` are distinct. -/
def ChainNe {α : Type*} : α → List α → α → Prop
  | u, [], v => u ≠ v
  | u, x :: l, v => u ≠ x ∧ ChainNe x l v

/-- Boolean version of `ChainNe`. -/
def chainNeB {α : Type*} [DecidableEq α] : α → List α → α → Bool
  | u, [], v => decide (u ≠ v)
  | u, x :: l, v => decide (u ≠ x) && chainNeB x l v

lemma chainNe_of_chainNeB {α : Type*} [DecidableEq α] :
    ∀ (u : α) (l : List α) (v : α), chainNeB u l v = true → ChainNe u l v
  | u, [], v, h => by simpa [chainNeB, ChainNe] using h
  | u, x :: l, v, h => by
    simp only [chainNeB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1, chainNe_of_chainNeB x l v h.2⟩

/-- The edges of the walk `u, l..., v`. -/
def edgesOf {α : Type*} : α → List α → α → List (Sym2 α)
  | u, [], v => [s(u, v)]
  | u, x :: l, v => s(u, x) :: edgesOf x l v

variable {n : ℕ}

/-- The walk in `K_n` through `u, l..., v`. -/
def walkOf : (u : Fin n) → (l : List (Fin n)) → (v : Fin n) → ChainNe u l v →
    (completeGraph (Fin n)).Walk u v
  | u, [], v, h => .cons (show (completeGraph (Fin n)).Adj u v from h) .nil
  | u, x :: l, v, h => .cons (show (completeGraph (Fin n)).Adj u x from h.1) (walkOf x l v h.2)

lemma walkOf_edges : ∀ (u : Fin n) (l : List (Fin n)) (v : Fin n) (h : ChainNe u l v),
    (walkOf u l v h).edges = edgesOf u l v
  | u, [], v, h => by simp [walkOf, edgesOf]
  | u, x :: l, v, h => by simp [walkOf, edgesOf, walkOf_edges x l v h.2]

lemma walkOf_support : ∀ (u : Fin n) (l : List (Fin n)) (v : Fin n) (h : ChainNe u l v),
    (walkOf u l v h).support = u :: (l ++ [v])
  | u, [], v, h => by simp [walkOf]
  | u, x :: l, v, h => by simp [walkOf, walkOf_support x l v h.2]

lemma walkOf_length : ∀ (u : Fin n) (l : List (Fin n)) (v : Fin n) (h : ChainNe u l v),
    (walkOf u l v h).length = l.length + 1
  | u, [], v, h => by simp [walkOf]
  | u, x :: l, v, h => by simp [walkOf, walkOf_length x l v h.2]

/-- Integer code of an edge of `K_n`: `min * n + max` (written with `Nat.ble` so that the kernel
evaluates it quickly). -/
def code (n : ℕ) : Sym2 (Fin n) → ℕ :=
  Sym2.lift ⟨fun a b => if Nat.ble a.val b.val then a.val * n + b.val else b.val * n + a.val,
    fun a b => by
      by_cases h1 : a.val ≤ b.val <;> by_cases h2 : b.val ≤ a.val
      · have : a = b := Fin.ext (le_antisymm h1 h2)
        subst this; rfl
      · simp [Nat.ble_eq, h1, h2]
      · simp [Nat.ble_eq, h1, h2]
      · omega⟩

lemma code_mk (a b : Fin n) : code n s(a, b) = (min a b : ℕ) * n + (max a b : ℕ) := by
  simp only [code, Sym2.lift_mk]
  by_cases h : a ≤ b
  · have h' : a.val ≤ b.val := h
    simp [Nat.ble_eq, h']
  · have h' : ¬ a.val ≤ b.val := h
    have h'' : b.val ≤ a.val := by omega
    simp [Nat.ble_eq, h', min_eq_right h'', max_eq_left h'']

lemma code_injective : Function.Injective (code n) := by
  intro e f h
  induction e using Sym2.ind with
  | h a b =>
  induction f using Sym2.ind with
  | h c d =>
  rw [code_mk, code_mk] at h
  have hn : 0 < n := Fin.pos a
  have key : ∀ x y x' y' : ℕ, y < n → y' < n → x * n + y = x' * n + y' → x = x' ∧ y = y' := by
    intro x y x' y' hy hy' hxy
    rw [Nat.add_comm, Nat.add_comm (x' * n)] at hxy
    have d1 := congrArg (· / n) hxy
    have d2 := congrArg (· % n) hxy
    simp only [Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hy, Nat.div_eq_of_lt hy',
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt hy'] at d1 d2
    omega
  have hk := key _ _ _ _ (max a b).isLt (max c d).isLt h
  have hmin : ((min a b : Fin n) : ℕ) = ((min c d : Fin n) : ℕ) := hk.1
  have hmax : ((max a b : Fin n) : ℕ) = ((max c d : Fin n) : ℕ) := hk.2
  have e1 : s(a, b) = s(min a b, max a b) := by
    rcases le_total a b with hab | hab
    · rw [min_eq_left hab, max_eq_right hab]
    · rw [min_eq_right hab, max_eq_left hab, Sym2.eq_swap]
  have e2 : s(c, d) = s(min c d, max c d) := by
    rcases le_total c d with hcd | hcd
    · rw [min_eq_left hcd, max_eq_right hcd]
    · rw [min_eq_right hcd, max_eq_left hcd, Sym2.eq_swap]
  rw [e1, e2, Fin.ext hmin, Fin.ext hmax]

/-! ## Fast duplicate and membership tests (bitmasks, evaluated by the kernel's GMP `Nat`) -/

/-- `nodupAux m l`: no entry of `l` repeats, and none is a set bit of `m`. -/
def nodupAux : ℕ → List ℕ → Bool
  | _, [] => true
  | m, x :: xs => !(m.testBit x) && nodupAux (m ||| 2 ^ x) xs

lemma nodupAux_spec : ∀ (m : ℕ) (l : List ℕ), nodupAux m l = true →
    l.Nodup ∧ ∀ x ∈ l, m.testBit x = false
  | m, [], _ => by simp
  | m, x :: xs, h => by
    simp only [nodupAux, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨hx, hrest⟩ := nodupAux_spec _ xs h.2
    have hbit : ∀ y ∈ xs, m.testBit y = false ∧ y ≠ x := by
      intro y hy
      have := hrest y hy
      rw [Nat.testBit_lor, Nat.testBit_two_pow, Bool.or_eq_false_iff] at this
      exact ⟨this.1, fun hxy => by simp [hxy] at this⟩
    refine ⟨List.nodup_cons.mpr ⟨fun hmem => (hbit x hmem).2 rfl, hx⟩, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact h.1
    · exact (hbit y hy).1

/-- Duplicate-free test for a list of naturals. -/
def nodupB (l : List ℕ) : Bool := nodupAux 0 l

lemma nodup_of_nodupB {l : List ℕ} (h : nodupB l = true) : l.Nodup :=
  (nodupAux_spec 0 l h).1

/-- The bitmask with the entries of `l` (and of `m`) set. -/
def maskAux : ℕ → List ℕ → ℕ
  | m, [] => m
  | m, x :: xs => maskAux (m ||| 2 ^ x) xs

lemma mem_of_testBit_maskAux : ∀ (m : ℕ) (l : List ℕ) (c : ℕ),
    (maskAux m l).testBit c = true → m.testBit c = true ∨ c ∈ l
  | m, [], c, h => Or.inl h
  | m, x :: xs, c, h => by
    rcases mem_of_testBit_maskAux _ xs c h with h' | h'
    · rw [Nat.testBit_lor, Nat.testBit_two_pow, Bool.or_eq_true] at h'
      rcases h' with h' | h'
      · exact Or.inl h'
      · exact Or.inr (by simp at h'; simp [h'])
    · exact Or.inr (List.mem_cons_of_mem _ h')

/-- The edges of the closed walk through a vertex list. -/
def cycEdges : List (Fin n) → List (Sym2 (Fin n))
  | [] => []
  | a :: t => edgesOf a t a

/-- The edge codes of a vertex list. -/
def codes (l : List (Fin n)) : List ℕ := (cycEdges l).map (code n)

/-- A vertex list is a valid cycle of `K_n`. -/
def okCycle (l : List (Fin n)) : Bool :=
  match l with
  | [] => false
  | a :: t => decide (3 ≤ l.length) && nodupB (l.map Fin.val) && chainNeB a t a &&
      nodupB (codes l)

/-- The cycle of `K_n` through a valid vertex list. -/
def mkCycle : (l : List (Fin n)) → okCycle l = true → Cycle (completeGraph (Fin n))
  | [], h => absurd h (by simp [okCycle])
  | a :: t, h => by
    simp only [okCycle, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hlen, hnd⟩, hch⟩, hcodes⟩ := h
    replace hnd := (nodup_of_nodupB hnd).of_map
    replace hcodes := nodup_of_nodupB hcodes
    refine ⟨a, walkOf a t a (chainNe_of_chainNeB a t a hch), ?_⟩
    rw [Walk.isCycle_def, Walk.isTrail_def, walkOf_edges, walkOf_support]
    refine ⟨?_, ?_, ?_⟩
    · have : (cycEdges (a :: t)).Nodup := by
        unfold codes at hcodes
        exact List.Nodup.of_map _ hcodes
      simpa [cycEdges] using this
    · intro hnil
      have := congrArg Walk.length hnil
      rw [walkOf_length] at this
      simp at this
    · simp only [List.tail_cons]
      have : (t ++ [a]).Perm (a :: t) := List.perm_append_singleton a t
      exact this.nodup_iff.mpr hnd

lemma mkCycle_edges : ∀ (l : List (Fin n)) (h : okCycle l = true),
    (mkCycle l h).edges = cycEdges l
  | [], h => absurd h (by simp [okCycle])
  | a :: t, h => by
    simp [mkCycle, Cycle.edges, walkOf_edges, cycEdges]

lemma mkCycle_length : ∀ (l : List (Fin n)) (h : okCycle l = true),
    (mkCycle l h).length = l.length
  | [], h => absurd h (by simp [okCycle])
  | a :: t, h => walkOf_length _ _ _ _

/-! ## The checker -/

/-- All edge codes of a family of vertex lists. -/
def allCodes (cert : List (List (Fin n))) : List ℕ := cert.flatMap codes

/-- Every edge `i < j` of `K_n` is covered. -/
def coversAll (cert : List (List (Fin n))) : Bool :=
  let M := maskAux 0 (allCodes cert)
  (List.finRange n).all fun i => (List.finRange n).all fun j =>
    !decide (i < j) || M.testBit (code n s(i, j))

/-- The checker: every list is a cycle, the edge codes are pairwise distinct, and every edge of
`K_n` is covered. -/
def check (cert : List (List (Fin n))) : Bool :=
  cert.all okCycle && nodupB (allCodes cert) && coversAll cert

lemma countP_le_one_of_nodup_flatMap {α β : Type*} [DecidableEq β] (f : α → List β) (x : β) :
    ∀ L : List α, (L.flatMap f).Nodup → L.countP (fun a => decide (x ∈ f a)) ≤ 1
  | [], _ => by simp
  | a :: L, h => by
    rw [List.flatMap_cons, List.nodup_append] at h
    obtain ⟨_, h2, h3⟩ := h
    rw [List.countP_cons]
    by_cases hx : x ∈ f a
    · have : L.countP (fun a => decide (x ∈ f a)) = 0 := by
        rw [List.countP_eq_zero]
        intro b hb hxb
        have hxL : x ∈ L.flatMap f := List.mem_flatMap.mpr ⟨b, hb, by simpa using hxb⟩
        exact h3 x hx x hxL rfl
      simp [this, hx]
    · simpa [hx] using countP_le_one_of_nodup_flatMap f x L h2

/-- **Soundness of the checker.** -/
theorem sound (cert : List (List (Fin n))) (h : check cert = true) :
    ∃ C : Multiset (Cycle (completeGraph (Fin n))),
      IsCycleDecomposition (completeGraph (Fin n)) C ∧
        lengths C = ((cert.map List.length : List ℕ) : Multiset ℕ) := by
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨⟨hall, hnd⟩, hcov⟩ := h
  replace hnd := nodup_of_nodupB hnd
  have hok : ∀ l ∈ cert, okCycle l = true := List.all_eq_true.mp hall
  let L : List (Cycle (completeGraph (Fin n))) :=
    cert.attach.map fun l => mkCycle l.1 (hok l.1 l.2)
  refine ⟨(L : Multiset _), ?_, ?_⟩
  · intro e he
    rw [Multiset.filter_coe, Multiset.coe_card, ← List.countP_eq_length_filter]
    -- reduce to a count over `cert`
    have hL : L.countP (fun c => decide (e ∈ c.edges)) =
        cert.countP (fun l => decide (code n e ∈ codes l)) := by
      simp only [L, List.countP_map]
      rw [← List.countP_attach (l := cert) (p := fun l => decide (code n e ∈ codes l))]
      congr 1
      funext l
      simp only [Function.comp_apply, mkCycle_edges, codes, List.mem_map]
      congr 1
      apply propext
      constructor
      · intro hm; exact ⟨e, hm, rfl⟩
      · rintro ⟨e', he', hc⟩; rwa [code_injective hc] at he'
    suffices hcnt : cert.countP (fun l => decide (code n e ∈ codes l)) = 1 by
      convert hL.trans hcnt
    apply le_antisymm
    · exact countP_le_one_of_nodup_flatMap codes (code n e) cert hnd
    · rw [Nat.one_le_iff_ne_zero, Ne, List.countP_eq_zero]
      push Not
      induction e using Sym2.ind with
      | h i j =>
      have hij : i ≠ j := by
        simpa [completeGraph] using (SimpleGraph.mem_edgeFinset.mp he)
      have key : ∀ a b : Fin n, a < b → ∃ l ∈ cert, code n s(a, b) ∈ codes l := by
        intro a b hab
        have := List.all_eq_true.mp hcov a (List.mem_finRange a)
        have := List.all_eq_true.mp this b (List.mem_finRange b)
        simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at this
        rcases this with h' | h'
        · exact absurd hab (not_lt.mpr h')
        · rcases mem_of_testBit_maskAux 0 _ _ h' with h'' | h''
          · simp at h''
          · obtain ⟨l, hl, hm⟩ := List.mem_flatMap.mp (by simpa [allCodes] using h'')
            exact ⟨l, hl, hm⟩
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · obtain ⟨l, hl, hm⟩ := key i j hlt
        exact ⟨l, hl, by simpa using hm⟩
      · obtain ⟨l, hl, hm⟩ := key j i hlt
        exact ⟨l, hl, by simpa [Sym2.eq_swap] using hm⟩
  · simp only [lengths, Multiset.map_coe, L, List.map_map]
    congr 1
    have : ∀ x : {l // l ∈ cert},
        (SimpleGraph.Cycle.length ∘ fun l : {l // l ∈ cert} => mkCycle l.1 (hok l.1 l.2)) x =
          x.1.length := fun x => mkCycle_length _ _
    rw [List.map_congr_left (fun x _ => this x)]
    exact List.attach_map_val

/-! ## Enumerating the admissible length lists -/

/-- All nonincreasing lists with entries in `[lo, mx]` summing to `s` (with fuel `f`). -/
def parts (lo : ℕ) : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, s, _ => if s = 0 then [[]] else []
  | f + 1, s, mx => if s = 0 then [[]] else
      ((List.range (mx + 1)).filter (fun k => decide (lo ≤ k ∧ k ≤ s))).flatMap
        fun k => (parts lo f (s - k) k).map (k :: ·)

lemma mem_parts (lo : ℕ) (hlo : 1 ≤ lo) : ∀ (l : List ℕ) (f s mx : ℕ),
    l.Pairwise (· ≥ ·) → (∀ x ∈ l, lo ≤ x ∧ x ≤ mx) → l.sum = s → l.length ≤ f →
      l ∈ parts lo f s mx
  | [], f, s, mx, _, _, hs, _ => by
    subst hs; cases f <;> simp [parts]
  | k :: t, f, s, mx, hp, hb, hs, hf => by
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf; omega⟩
    have hk := hb k (by simp)
    simp only [List.sum_cons] at hs
    have hs0 : s ≠ 0 := by omega
    rw [List.pairwise_cons] at hp
    simp only [parts, hs0, ite_false, List.mem_flatMap, List.mem_filter, List.mem_range,
      decide_eq_true_eq, List.mem_map]
    refine ⟨k, ⟨by omega, hk.1, by omega⟩, t, ?_, rfl⟩
    apply mem_parts lo hlo t f (s - k) k hp.2
    · intro x hx
      exact ⟨(hb x (by simp [hx])).1, hp.1 x hx⟩
    · omega
    · simp at hf; omega

lemma length_le_sum_of_le (l : List ℕ) (h : ∀ x ∈ l, 1 ≤ x) : l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.length_cons, List.sum_cons]
    have := h a (by simp)
    have := ih (fun x hx => h x (by simp [hx]))
    omega

/-- Every admissible multiset of lengths is (the multiset of) a member of `parts`. -/
lemma exists_mem_parts (n : ℕ) (m : Multiset ℕ) (hm : ∀ x ∈ m, 3 ≤ x ∧ x ≤ n)
    (hsum : m.sum = n.choose 2) :
    ∃ p ∈ parts 3 (n.choose 2) (n.choose 2) n, (p : Multiset ℕ) = m := by
  refine ⟨m.sort (· ≥ ·), ?_, Multiset.sort_eq _ _⟩
  have hmem : ∀ x ∈ m.sort (· ≥ ·), 3 ≤ x ∧ x ≤ n := fun x hx =>
    hm x ((Multiset.mem_sort _).mp hx)
  have hs : (m.sort (· ≥ ·)).sum = n.choose 2 := by
    rw [← hsum, ← Multiset.sum_coe, Multiset.sort_eq]
  apply mem_parts 3 (by norm_num) _ _ _ _ (Multiset.pairwise_sort _ _) hmem hs
  rw [← hs]
  exact length_le_sum_of_le _ fun x hx => by have := (hmem x hx).1; omega

/-- The conclusion of `alspach_conjecture` for one `n`. -/
def AlspachFor (n : ℕ) : Prop :=
  ∀ m : Multiset ℕ, (∀ x ∈ m, 3 ≤ x ∧ x ≤ n) → m.sum = n.choose 2 →
    ∃ C : Multiset (Cycle (completeGraph (Fin n))),
      IsCycleDecomposition (completeGraph (Fin n)) C ∧ lengths C = m

/-- **From a table to the theorem for one `n`.** If every admissible length list has a checked
certificate, then the conjecture holds for this `n`. -/
theorem of_table (n : ℕ) (table : List (List (List (Fin n))))
    (hmap : table.map (fun c => c.map List.length) = parts 3 (n.choose 2) (n.choose 2) n)
    (hok : table.all check = true) : AlspachFor n := by
  intro m hm hsum
  obtain ⟨p, hp, rfl⟩ := exists_mem_parts n m hm hsum
  rw [← hmap, List.mem_map] at hp
  obtain ⟨c, hc, rfl⟩ := hp
  exact sound c (List.all_eq_true.mp hok c hc)

/-! ## The certified cases `n ≤ 11` -/

set_option maxRecDepth 100000

theorem alspachFor_1 : AlspachFor 1 :=
  of_table 1 Data.table1 (by decide +kernel) (by decide +kernel)

theorem alspachFor_3 : AlspachFor 3 :=
  of_table 3 Data.table3 (by decide +kernel) (by decide +kernel)

theorem alspachFor_5 : AlspachFor 5 :=
  of_table 5 Data.table5 (by decide +kernel) (by decide +kernel)

theorem alspachFor_7 : AlspachFor 7 :=
  of_table 7 Data.table7 (by decide +kernel) (by decide +kernel)

theorem alspachFor_9 : AlspachFor 9 :=
  of_table 9 Data.table9 (by decide +kernel) (by decide +kernel)

theorem check11_0 : Data11.table11_0.all check = true := by decide +kernel

theorem check11_1 : Data11.table11_1.all check = true := by decide +kernel

theorem check11_2 : Data11.table11_2.all check = true := by decide +kernel

theorem check11_3 : Data11.table11_3.all check = true := by decide +kernel

theorem check11_4 : Data11.table11_4.all check = true := by decide +kernel

theorem check11_5 : Data11.table11_5.all check = true := by decide +kernel

theorem check11_6 : Data11.table11_6.all check = true := by decide +kernel

theorem check11_7 : Data11.table11_7.all check = true := by decide +kernel

theorem check11_8 : Data11.table11_8.all check = true := by decide +kernel

/-- All `3311` certificates for `n = 11`. -/
def table11 : List (List (List (Fin 11))) :=
  Data11.table11_0 ++ Data11.table11_1 ++ Data11.table11_2 ++ Data11.table11_3 ++
      Data11.table11_4 ++ Data11.table11_5 ++ Data11.table11_6 ++ Data11.table11_7 ++
      Data11.table11_8

theorem alspachFor_11 : AlspachFor 11 :=
  of_table 11 table11 (by decide +kernel) (by
    simp only [table11, List.all_append, check11_0, check11_1, check11_2, check11_3, check11_4,
      check11_5, check11_6, check11_7, check11_8, Bool.and_self])

/-- **The case $n = 1$** (upstream statement verbatim). -/
theorem alspach_conjecture.variants.one (m : Multiset ℕ) (hm : ∀ x ∈ m, 3 ≤ x ∧ x ≤ 1)
    (hsum : m.sum = Nat.choose 1 2) :
    ∃ C : Multiset (Cycle (completeGraph (Fin 1))),
      IsCycleDecomposition (completeGraph (Fin 1)) C ∧ lengths C = m :=
  alspachFor_1 m hm hsum

/-- **The case $n = 3$** (upstream statement verbatim). -/
theorem alspach_conjecture.variants.three (m : Multiset ℕ) (hm : ∀ x ∈ m, 3 ≤ x ∧ x ≤ 3)
    (hsum : m.sum = Nat.choose 3 2) :
    ∃ C : Multiset (Cycle (completeGraph (Fin 3))),
      IsCycleDecomposition (completeGraph (Fin 3)) C ∧ lengths C = m :=
  alspachFor_3 m hm hsum

/-- `alspach_conjecture` for every odd `n ≤ 11` (`3572` length lists, each kernel-checked). -/
theorem alspach_conjecture_of_le_eleven :
    ∀ (n : ℕ), Odd n → n ≤ 11 → ∀ m : Multiset ℕ, (∀ x ∈ m, 3 ≤ x ∧ x ≤ n) →
      m.sum = n.choose 2 →
      ∃ C : Multiset (Cycle (completeGraph (Fin n))),
        IsCycleDecomposition (completeGraph (Fin n)) C ∧ lengths C = m := by
  intro n hn hn11
  interval_cases n
  all_goals first
    | exact absurd hn (by decide)
    | exact alspachFor_1 | exact alspachFor_3 | exact alspachFor_5 | exact alspachFor_7
    | exact alspachFor_9 | exact alspachFor_11

/-- `alspach_conjecture.variants.long_cycles` for every odd `n ≤ 11`. -/
theorem alspach_conjecture.variants.long_cycles_of_le_eleven (n : ℕ) (hn : Odd n)
    (hn11 : n ≤ 11) (m : Multiset ℕ) (hm : ∀ x ∈ m, (n + 5) / 2 ≤ x ∧ x ≤ n)
    (hsum : m.sum = n.choose 2) :
    ∃ C : Multiset (Cycle (completeGraph (Fin n))),
      IsCycleDecomposition (completeGraph (Fin n)) C ∧ lengths C = m :=
  alspach_conjecture_of_le_eleven n hn hn11 m
    (fun x hx => ⟨by have := (hm x hx).1; have := hn.pos; omega, (hm x hx).2⟩) hsum

end AlspachConjecture
