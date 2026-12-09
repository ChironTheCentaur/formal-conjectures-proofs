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

public import FormalConjecturesProofs.AlspachCyclesFC

/-!
# Alspach's conjecture: the Hamilton case for every odd `n` (Walecki)

For odd `n = 2k + 1`, `K_n` decomposes into `k` Hamilton cycles, i.e. `alspach_conjecture` holds
for the length list `m = {n, …, n}` (`k` copies). This is Walecki's construction (1890s,
reported by Lucas): put `∞ = 2k` and the zigzag path on `ℤ/2k`

  `0, 1, -1, 2, -2, …, k`,

rotate it by `i = 0, …, k - 1`, and close each rotated path through `∞`.

Proof. The `j`-th vertex of path `i` is `wv k i j`, written without `%` so that `omega` can
reason about it. Every edge of `K_n` lies on some cycle (`walecki_cover`: case split on the
parity of `x + y`); the cycles have `k (2k + 1) = C(2k+1, 2)` edges in total, so no edge can
lie on two of them (`nodup_of_cover`). `soundP` turns this into a `Cycle` decomposition.
-/

@[expose] public section

set_option autoImplicit false

open SimpleGraph Finset

namespace AlspachConjecture

variable {n : ℕ}

/-! ## A Prop-level soundness lemma -/

lemma chainNe_of_nodup {α : Type*} : ∀ (u : α) (t : List α) (v : α), (u :: t).Nodup → v ∉ t →
    (t = [] → u ≠ v) → ChainNe u t v
  | u, [], v, _, _, h => h rfl
  | u, x :: t, v, hnd, hv, _ => by
    refine ⟨fun h => ?_, chainNe_of_nodup x t v (List.nodup_cons.mp hnd).2
      (fun h => hv (List.mem_cons_of_mem _ h)) (fun ht h => hv (by simp [h]))⟩
    subst h
    simp at hnd

/-- A valid cycle of `K_n`, as a proposition. -/
def OkP (l : List (Fin n)) : Prop := 3 ≤ l.length ∧ l.Nodup ∧ (cycEdges l).Nodup

/-- The cycle of `K_n` through a vertex list satisfying `OkP`. -/
def mkCycleP : (l : List (Fin n)) → OkP l → Cycle (completeGraph (Fin n))
  | [], h => absurd h.1 (by simp)
  | a :: t, h =>
    ⟨a, walkOf a t a (chainNe_of_nodup a t a h.2.1 (List.nodup_cons.mp h.2.1).1
      (fun ht => by have := h.1; subst ht; simp at this)), by
      rw [Walk.isCycle_def, Walk.isTrail_def, walkOf_edges, walkOf_support]
      refine ⟨?_, ?_, ?_⟩
      · simpa [cycEdges] using h.2.2
      · intro hnil
        have := congrArg Walk.length hnil
        rw [walkOf_length] at this
        simp at this
      · simp only [List.tail_cons]
        exact (List.perm_append_singleton a t).nodup_iff.mpr h.2.1⟩

lemma mkCycleP_edges : ∀ (l : List (Fin n)) (h : OkP l), (mkCycleP l h).edges = cycEdges l
  | [], h => absurd h.1 (by simp)
  | a :: t, h => by simp [mkCycleP, Cycle.edges, walkOf_edges, cycEdges]

lemma mkCycleP_length : ∀ (l : List (Fin n)) (h : OkP l), (mkCycleP l h).length = l.length
  | [], h => absurd h.1 (by simp)
  | a :: t, h => walkOf_length _ _ _ _

lemma countP_le_one_of_nodup_flatMap' {α β : Type*} [DecidableEq β] (f : α → List β) (x : β) :
    ∀ L : List α, (L.flatMap f).Nodup → L.countP (fun a => decide (x ∈ f a)) ≤ 1 :=
  countP_le_one_of_nodup_flatMap f x

/-- **Soundness, Prop form.** -/
theorem soundP (cert : List (List (Fin n))) (hok : ∀ l ∈ cert, OkP l)
    (hnd : (cert.flatMap cycEdges).Nodup)
    (hcov : ∀ e ∈ (completeGraph (Fin n)).edgeFinset, ∃ l ∈ cert, e ∈ cycEdges l) :
    ∃ C : Multiset (Cycle (completeGraph (Fin n))),
      IsCycleDecomposition (completeGraph (Fin n)) C ∧
        lengths C = ((cert.map List.length : List ℕ) : Multiset ℕ) := by
  let L : List (Cycle (completeGraph (Fin n))) :=
    cert.attach.map fun l => mkCycleP l.1 (hok l.1 l.2)
  refine ⟨(L : Multiset _), ?_, ?_⟩
  · intro e he
    rw [Multiset.filter_coe, Multiset.coe_card, ← List.countP_eq_length_filter]
    have hL : L.countP (fun c => decide (e ∈ c.edges)) =
        cert.countP (fun l => decide (e ∈ cycEdges l)) := by
      simp only [L, List.countP_map]
      rw [← List.countP_attach (l := cert) (p := fun l => decide (e ∈ cycEdges l))]
      congr 1
      funext l
      simp only [Function.comp_apply, mkCycleP_edges]
    suffices hcnt : cert.countP (fun l => decide (e ∈ cycEdges l)) = 1 by
      convert hL.trans hcnt
    apply le_antisymm
    · exact countP_le_one_of_nodup_flatMap cycEdges e cert hnd
    · rw [Nat.one_le_iff_ne_zero, Ne, List.countP_eq_zero]
      push Not
      obtain ⟨l, hl, he'⟩ := hcov e he
      exact ⟨l, hl, by simpa using he'⟩
  · simp only [lengths, Multiset.map_coe, L, List.map_map]
    congr 1
    have : ∀ x : {l // l ∈ cert},
        (SimpleGraph.Cycle.length ∘ fun l : {l // l ∈ cert} => mkCycleP l.1 (hok l.1 l.2)) x =
          x.1.length := fun x => mkCycleP_length _ _
    rw [List.map_congr_left (fun x _ => this x)]
    exact List.attach_map_val

/-- A list whose distinct entries are at least as many as its length has no repeats. -/
lemma nodup_of_card {α : Type*} [DecidableEq α] (L : List α) (h : L.length ≤ L.toFinset.card) :
    L.Nodup := by
  rw [List.card_toFinset] at h
  have h2 : L.dedup.length ≤ L.length := (List.dedup_sublist L).length_le
  have : L.dedup = L := (List.dedup_sublist L).eq_of_length (le_antisymm h2 h)
  rw [← this]
  exact List.nodup_dedup L

/-- If the cycles cover every edge and have `C(n,2)` edges in total, no edge is used twice. -/
lemma nodup_of_cover (cert : List (List (Fin n)))
    (hlen : (cert.flatMap cycEdges).length = n.choose 2)
    (hcov : ∀ e ∈ (completeGraph (Fin n)).edgeFinset, ∃ l ∈ cert, e ∈ cycEdges l) :
    (cert.flatMap cycEdges).Nodup := by
  apply nodup_of_card
  rw [hlen]
  have hsub : (completeGraph (Fin n)).edgeFinset ⊆ (cert.flatMap cycEdges).toFinset := by
    intro e he
    obtain ⟨l, hl, he'⟩ := hcov e he
    exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨l, hl, he'⟩)
  have := Finset.card_le_card hsub
  simp only [completeGraph_eq_top, card_edgeFinset_top_eq_card_choose_two,
    Fintype.card_fin] at this
  exact this

/-! ## Edges of `edgesOf` -/

lemma edgesOf_length {α : Type*} : ∀ (u : α) (l : List α) (w : α),
    (edgesOf u l w).length = l.length + 1
  | u, [], w => rfl
  | u, x :: l, w => by simp [edgesOf, edgesOf_length x l w]

lemma mem_edgesOf_getElem {α : Type*} : ∀ (u : α) (l : List α) (w : α) (j : ℕ)
    (h : j + 1 < l.length), s(l[j], l[j + 1]) ∈ edgesOf u l w
  | u, [], w, j, h => by simp at h
  | u, x :: [], w, j, h => by simp at h
  | u, x :: y :: l, w, 0, h => by simp [edgesOf]
  | u, x :: y :: l, w, j + 1, h => by
    have := mem_edgesOf_getElem x (y :: l) w j (by simp at h ⊢; omega)
    simp only [edgesOf, List.mem_cons] at this ⊢
    simp only [List.getElem_cons_succ]
    exact Or.inr this

lemma mem_edgesOf_first {α : Type*} : ∀ (u : α) (l : List α) (w : α) (h : 0 < l.length),
    s(u, l[0]) ∈ edgesOf u l w
  | u, [], w, h => by simp at h
  | u, x :: l, w, h => by cases l <;> simp [edgesOf]

lemma mem_edgesOf_last {α : Type*} : ∀ (u : α) (l : List α) (w : α) (h : 0 < l.length),
    s(l[l.length - 1], w) ∈ edgesOf u l w
  | u, [], w, h => by simp at h
  | u, [x], w, h => by simp [edgesOf]
  | u, x :: y :: l, w, h => by
    have := mem_edgesOf_last x (y :: l) w (by simp)
    simp only [edgesOf, List.mem_cons] at this ⊢
    simp only [List.length_cons, Nat.add_sub_cancel, List.getElem_cons_succ] at this ⊢
    exact Or.inr this

/-! ## Walecki's construction -/

/-- Vertex `j` (`0 ≤ j < 2k`) of the `i`-th rotated zigzag path on `ℤ/2k`, as a natural number
in `[0, 2k)`. The unrotated path is `0, 1, -1, 2, -2, …, k`. -/
def wv (k i j : ℕ) : ℕ :=
  if j % 2 = 1 then i + (j + 1) / 2 else if j / 2 ≤ i then i - j / 2 else i + 2 * k - j / 2

lemma wv_lt {k i j : ℕ} (hi : i < k) (hj : j < 2 * k) : wv k i j < 2 * k := by
  unfold wv; split_ifs <;> omega

/-- The `i`-th Walecki cycle of `K_{2k+1}`: `∞ = 2k`, then the rotated zigzag path. -/
def wcycle (k : ℕ) (i : Fin k) : List (Fin (2 * k + 1)) :=
  ⟨2 * k, by omega⟩ :: (List.finRange (2 * k)).map
    fun (j : Fin (2 * k)) => ⟨wv k i j, by have := wv_lt i.isLt j.isLt; omega⟩

/-- The Walecki certificate. -/
def walecki (k : ℕ) : List (List (Fin (2 * k + 1))) := (List.finRange k).map (wcycle k)

lemma wv_inj {k i j j' : ℕ} (hi : i < k) (hj : j < 2 * k) (hj' : j' < 2 * k)
    (h : wv k i j = wv k i j') : j = j' := by
  unfold wv at h; split_ifs at h <;> omega

lemma wcycle_nodup (k : ℕ) (i : Fin k) : (wcycle k i).Nodup := by
  unfold wcycle
  rw [List.nodup_cons]
  constructor
  · simp only [List.mem_map, List.mem_finRange, true_and, not_exists]
    intro j hj
    have := wv_lt i.isLt j.isLt
    have := congrArg Fin.val hj
    simp at this
    omega
  · refine (List.nodup_finRange _).map ?_
    intro j j' h
    have := congrArg Fin.val h
    exact Fin.ext (wv_inj i.isLt j.isLt j'.isLt this)

lemma wcycle_length (k : ℕ) (i : Fin k) : (wcycle k i).length = 2 * k + 1 := by
  simp [wcycle]

lemma cycEdges_wcycle_length (k : ℕ) (i : Fin k) :
    (cycEdges (wcycle k i)).length = 2 * k + 1 := by
  simp [wcycle, cycEdges, edgesOf_length]

lemma pair_mem (k : ℕ) (i : Fin k) (j : ℕ) (hj : j + 1 < 2 * k) (x y : Fin (2 * k + 1))
    (hx : x.val = wv k i j) (hy : y.val = wv k i (j + 1)) : s(x, y) ∈ cycEdges (wcycle k i) := by
  unfold wcycle cycEdges
  have := mem_edgesOf_getElem (⟨2 * k, by omega⟩ : Fin (2 * k + 1))
    ((List.finRange (2 * k)).map
      fun (j : Fin (2 * k)) =>
        (⟨wv k i j, by have := wv_lt i.isLt j.isLt; omega⟩ : Fin (2 * k + 1)))
    ⟨2 * k, by omega⟩ j (by simpa using hj)
  convert this using 2 <;> ext <;> simp [hx, hy]

lemma inf_first (k : ℕ) (i : Fin k) (x : Fin (2 * k + 1)) (hx : x.val = wv k i 0) :
    s((⟨2 * k, by omega⟩ : Fin (2 * k + 1)), x) ∈ cycEdges (wcycle k i) := by
  have hk : 0 < 2 * k := by have := i.isLt; omega
  unfold wcycle cycEdges
  have := mem_edgesOf_first (⟨2 * k, by omega⟩ : Fin (2 * k + 1))
    ((List.finRange (2 * k)).map
      fun (j : Fin (2 * k)) =>
        (⟨wv k i j, by have := wv_lt i.isLt j.isLt; omega⟩ : Fin (2 * k + 1)))
    ⟨2 * k, by omega⟩ (by simpa using hk)
  convert this using 2
  ext
  simp [hx]

lemma inf_last (k : ℕ) (i : Fin k) (x : Fin (2 * k + 1)) (hx : x.val = wv k i (2 * k - 1)) :
    s(x, (⟨2 * k, by omega⟩ : Fin (2 * k + 1))) ∈ cycEdges (wcycle k i) := by
  have hk : 0 < 2 * k := by have := i.isLt; omega
  unfold wcycle cycEdges
  have := mem_edgesOf_last (⟨2 * k, by omega⟩ : Fin (2 * k + 1))
    ((List.finRange (2 * k)).map
      fun (j : Fin (2 * k)) =>
        (⟨wv k i j, by have := wv_lt i.isLt j.isLt; omega⟩ : Fin (2 * k + 1)))
    ⟨2 * k, by omega⟩ (by simpa using hk)
  convert this using 2
  ext
  simp [hx]

/-- The arithmetic core of Walecki's construction: two distinct points of `ℤ/2k` are
consecutive on one of the `k` rotated zigzag paths. -/
lemma cover_nat (k x y : ℕ) (hx : x < 2 * k) (hy : y < 2 * k) (hxy : x ≠ y) :
    ∃ i j, i < k ∧ j + 1 < 2 * k ∧
      ((x = wv k i j ∧ y = wv k i (j + 1)) ∨ (y = wv k i j ∧ x = wv k i (j + 1))) := by
  by_cases hodd : (x + y) % 2 = 1
  · obtain ⟨i, hi, hi2⟩ : ∃ i, i < k ∧ (2 * i + 1 = x + y ∨ 2 * i + 1 + 2 * k = x + y) := by
      by_cases h : (x + y - 1) / 2 < k
      · exact ⟨(x + y - 1) / 2, h, by omega⟩
      · exact ⟨(x + y - 1) / 2 - k, by omega, by omega⟩
    obtain ⟨u, hu, hu2⟩ : ∃ u, u < 2 * k ∧ (u + i = x ∨ u + i = x + 2 * k) := by
      by_cases h : i ≤ x
      · exact ⟨x - i, by omega, by omega⟩
      · exact ⟨x + 2 * k - i, by omega, by omega⟩
    by_cases hu1 : 1 ≤ u ∧ u ≤ k
    · refine ⟨i, 2 * u - 2, hi, by omega, Or.inr ⟨?_, ?_⟩⟩
      · unfold wv; split_ifs <;> omega
      · unfold wv; split_ifs <;> omega
    · obtain ⟨t, ht⟩ : ∃ t, (u = 0 ∧ t = 0) ∨ (u ≠ 0 ∧ t = 2 * k - u) := by
        by_cases h : u = 0
        · exact ⟨0, Or.inl ⟨h, rfl⟩⟩
        · exact ⟨2 * k - u, Or.inr ⟨h, rfl⟩⟩
      refine ⟨i, 2 * t, hi, by omega, Or.inl ⟨?_, ?_⟩⟩
      · unfold wv; split_ifs <;> omega
      · unfold wv; split_ifs <;> omega
  · obtain ⟨i, hi, hi2⟩ : ∃ i, i < k ∧ (2 * i = x + y ∨ 2 * i + 2 * k = x + y) := by
      by_cases h : (x + y) / 2 < k
      · exact ⟨(x + y) / 2, h, by omega⟩
      · exact ⟨(x + y) / 2 - k, by omega, by omega⟩
    obtain ⟨u, hu, hu2⟩ : ∃ u, u < 2 * k ∧ (u + i = x ∨ u + i = x + 2 * k) := by
      by_cases h : i ≤ x
      · exact ⟨x - i, by omega, by omega⟩
      · exact ⟨x + 2 * k - i, by omega, by omega⟩
    have hu0 : u ≠ 0 := by omega
    have huk : u ≠ k := by omega
    by_cases hu1 : u < k
    · refine ⟨i, 2 * u - 1, hi, by omega, Or.inl ⟨?_, ?_⟩⟩
      · unfold wv; split_ifs <;> omega
      · unfold wv; split_ifs <;> omega
    · refine ⟨i, 2 * (2 * k - u) - 1, hi, by omega, Or.inr ⟨?_, ?_⟩⟩
      · unfold wv; split_ifs <;> omega
      · unfold wv; split_ifs <;> omega

/-- **Every edge of `K_{2k+1}` lies on a Walecki cycle.** -/
lemma walecki_cover (k : ℕ) (x y : Fin (2 * k + 1)) (hxy : x ≠ y) :
    ∃ i : Fin k, s(x, y) ∈ cycEdges (wcycle k i) := by
  have hxy' : x.val ≠ y.val := fun h => hxy (Fin.ext h)
  have hx := x.isLt
  have hy := y.isLt
  -- edges at `∞`
  have hinf : ∀ b : Fin (2 * k + 1), b.val < 2 * k →
      ∃ i : Fin k, s((⟨2 * k, by omega⟩ : Fin (2 * k + 1)), b) ∈ cycEdges (wcycle k i) := by
    intro b hb
    by_cases hbk : b.val < k
    · exact ⟨⟨b.val, hbk⟩, inf_first k _ b (by simp [wv])⟩
    · refine ⟨⟨b.val - k, by omega⟩, ?_⟩
      rw [Sym2.eq_swap]
      exact inf_last k _ b (by simp only [wv]; split_ifs <;> omega)
  by_cases hx2 : x.val = 2 * k
  · have : x = ⟨2 * k, by omega⟩ := Fin.ext hx2
    rw [this]
    exact hinf y (by omega)
  by_cases hy2 : y.val = 2 * k
  · have : y = ⟨2 * k, by omega⟩ := Fin.ext hy2
    rw [this, Sym2.eq_swap]
    exact hinf x (by omega)
  obtain ⟨i, j, hi, hj, h⟩ := cover_nat k x y (by omega) (by omega) hxy'
  refine ⟨⟨i, hi⟩, ?_⟩
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact pair_mem k ⟨i, hi⟩ j hj x y h1 h2
  · rw [Sym2.eq_swap]
    exact pair_mem k ⟨i, hi⟩ j hj y x h1 h2

lemma walecki_cover' (k : ℕ) :
    ∀ e ∈ (completeGraph (Fin (2 * k + 1))).edgeFinset, ∃ l ∈ walecki k, e ∈ cycEdges l := by
  intro e he
  induction e using Sym2.ind with
  | h x y =>
  have hxy : x ≠ y := by simpa [completeGraph] using (SimpleGraph.mem_edgeFinset.mp he)
  obtain ⟨i, hi⟩ := walecki_cover k x y hxy
  exact ⟨wcycle k i, List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, hi⟩

/-- **Walecki.** `K_{2k+1}` decomposes into `k` Hamilton cycles. -/
theorem walecki_decomposition (k : ℕ) :
    ∃ C : Multiset (Cycle (completeGraph (Fin (2 * k + 1)))),
      IsCycleDecomposition (completeGraph (Fin (2 * k + 1))) C ∧
        lengths C = Multiset.replicate k (2 * k + 1) := by
  have hnd : ((walecki k).flatMap cycEdges).Nodup := by
    apply nodup_of_cover _ _ (walecki_cover' k)
    rw [List.length_flatMap]
    simp only [walecki, List.map_map, Function.comp_def, cycEdges_wcycle_length,
      List.map_const', List.length_finRange, List.sum_replicate, smul_eq_mul]
    rw [Nat.choose_two_right]
    have : (2 * k + 1) * (2 * k + 1 - 1) = 2 * (k * (2 * k + 1)) := by
      rw [Nat.add_sub_cancel]; ring
    rw [this, Nat.mul_div_cancel_left _ (by norm_num)]
  have hok : ∀ l ∈ walecki k, OkP l := by
    intro l hl
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hl
    refine ⟨by rw [wcycle_length]; have := i.isLt; omega, wcycle_nodup k i, ?_⟩
    exact (List.nodup_flatMap.mp hnd).1 _ hl
  obtain ⟨C, hC, hlen⟩ := soundP (walecki k) hok hnd (walecki_cover' k)
  refine ⟨C, hC, ?_⟩
  rw [hlen]
  simp [walecki, Function.comp_def, wcycle_length, List.map_const']
  rfl

end AlspachConjecture
