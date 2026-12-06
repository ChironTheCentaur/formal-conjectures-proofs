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

open SimpleGraph Finset

namespace OneTwoThreeConjecture

variable {V : Type*} [Fintype V] [DecidableEq V]

def weightedDegree (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℕ) (v : V) : ℕ :=
  ∑ e ∈ G.incidenceFinset v, w e

def IsVertexColouringWeighting (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℕ) : Prop :=
  ∀ u v, G.Adj u v → weightedDegree G w u ≠ weightedDegree G w v

def NoIsolatedEdge (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ u v, G.Adj u v → 2 ≤ G.degree u ∨ 2 ≤ G.degree v

/-! ### Section 1: Basic Utilities, Paths, and Sign-Sum Helpers -/

omit [DecidableEq V] in
private lemma weightedDegree_eq_sum_neighborFinset
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℕ) (v : V) :
    weightedDegree G w v = ∑ u ∈ G.neighborFinset v, w s(v, u) := by
  unfold weightedDegree
  refine Finset.sum_bij (fun e he => Sym2.Mem.other (G.mem_incidenceFinset.mp he).2)
    ?_ ?_ ?_ ?_
  · intro e he
    rw [G.mem_incidenceFinset] at he
    rw [G.mem_neighborFinset]
    have h1 := he.1
    rwa [← Sym2.other_spec he.2] at h1
  · intro e₁ he₁ e₂ he₂ h
    rw [G.mem_incidenceFinset] at he₁ he₂
    calc e₁ = s(v, Sym2.Mem.other he₁.2) := (Sym2.other_spec he₁.2).symm
      _ = s(v, Sym2.Mem.other he₂.2) := by rw [h]
      _ = e₂ := Sym2.other_spec he₂.2
  · intro u hu
    rw [G.mem_neighborFinset] at hu
    refine ⟨s(v, u), G.mem_incidenceFinset.mpr ⟨hu, Sym2.mem_mk_left v u⟩, ?_⟩
    have hspec := Sym2.other_spec (Sym2.mem_mk_left v u)
    have hEq := Sym2.eq_iff.mp hspec
    rcases hEq with ⟨_, h2⟩ | ⟨h1, h2⟩
    · exact h2
    · exact h2.trans h1
  · intro e he
    rw [G.mem_incidenceFinset] at he
    rw [Sym2.other_spec he.2]

omit [DecidableEq V] in
private lemma int_weightedDegree_of_delta
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : Sym2 V → ℤ)
    (hd : ∀ u v, G.Adj u v → -1 ≤ d s(u, v) ∧ d s(u, v) ≤ 1) (v : V) :
    (weightedDegree G (fun e => (2 + d e).toNat) v : ℤ) =
      2 * (G.degree v : ℤ) + ∑ u ∈ G.neighborFinset v, d s(v, u) := by
  rw [weightedDegree_eq_sum_neighborFinset]
  push_cast
  have hsum :
      ∑ u ∈ G.neighborFinset v, ((2 + d s(v, u)).toNat : ℤ) =
        ∑ u ∈ G.neighborFinset v, (2 + d s(v, u)) := by
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [G.mem_neighborFinset] at hu
    have h := (hd v u hu).1
    omega
  rw [hsum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [← G.card_neighborFinset_eq_degree]
  ring

omit [DecidableEq V] in
private lemma weight_bounds_of_delta
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : Sym2 V → ℤ)
    (hd : ∀ u v, G.Adj u v → -1 ≤ d s(u, v) ∧ d s(u, v) ≤ 1) :
    ∀ e ∈ G.edgeFinset, 1 ≤ (2 + d e).toNat ∧ (2 + d e).toNat ≤ 3 := by
  intro e he
  induction e using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeFinset] at he
    have h := hd u v he
    omega

/-- A nonempty walk in a relation `r`, represented as a list of vertices. -/
private def IsWalk {α : Type*} (r : α → α → Prop) : List α → Prop
  | [] => False
  | [_] => True
  | a :: b :: t => r a b ∧ IsWalk r (b :: t)

private lemma isWalk_append {α : Type*} {r : α → α → Prop}
    {L₁ L₂ : List α} {x : α}
    (h1 : IsWalk r (L₁ ++ [x])) (h2 : IsWalk r (x :: L₂)) :
    IsWalk r (L₁ ++ x :: L₂) := by
  induction L₁ with
  | nil => simpa using h2
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [List.nil_append, List.cons_append] at h1 ⊢
      exact ⟨h1.1, h2⟩
    | cons b t' =>
      simp only [List.cons_append] at h1 ⊢
      exact ⟨h1.1, ih h1.2⟩

private lemma isWalk_of_reflTransGen {α : Type*} {r : α → α → Prop} {a b : α}
    (h : Relation.ReflTransGen r a b) :
    ∃ L : List α, IsWalk r L ∧ L.head? = some a ∧ L.getLast? = some b := by
  induction h with
  | refl => exact ⟨[a], trivial, rfl, rfl⟩
  | @tail c d _ hcd ih =>
    rcases ih with ⟨L, hW, hH, hL⟩
    cases L with
    | nil => simp at hH
    | cons x t =>
      have hlast : (x :: t).getLast (List.cons_ne_nil x t) = c := by
        rw [List.getLast?_eq_some_getLast (List.cons_ne_nil x t)] at hL
        exact Option.some.inj hL
      refine ⟨(x :: t) ++ [d], ?_, ?_, ?_⟩
      · have hsplit : x :: t = (x :: t).dropLast ++ [c] := by
          rw [← hlast, List.dropLast_append_getLast (List.cons_ne_nil x t)]
        rw [hsplit] at hW ⊢
        rw [List.append_assoc]
        exact isWalk_append hW ⟨hcd, trivial⟩
      · simp at hH ⊢; exact hH
      · rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl

/-- From any walk from `a` to `b`, extract a duplicate-free walk (`Nodup`) from `a` to `b`
whose vertices are a subset of the original walk. -/
private lemma exists_nodup_walk_of_walk {α : Type*} [DecidableEq α] {r : α → α → Prop}
    {a b : α} (L : List α)
    (hW : IsWalk r L) (hH : L.head? = some a) (hL : L.getLast? = some b) :
    ∃ L' : List α, L'.Nodup ∧ IsWalk r L' ∧ L'.head? = some a ∧ L'.getLast? = some b ∧
      ∀ x ∈ L', x ∈ L := by
  induction hn : L.length using Nat.strong_induction_on generalizing L a with
  | h n ih =>
    cases L with
    | nil => simp at hH
    | cons x t =>
      simp only [List.head?_cons, Option.some.injEq] at hH
      subst hH
      by_cases hmem : x ∈ t
      · obtain ⟨t₁, t₂, rfl⟩ := List.append_of_mem hmem
        have hW2 : IsWalk r (x :: t₂) := by
          have : ∀ (p q : List α), IsWalk r (p ++ q) → q ≠ [] → IsWalk r q := by
            intro p q hp hq
            induction p with
            | nil => simpa using hp
            | cons u us ihp =>
              cases us with
              | nil =>
                cases q with
                | nil => contradiction
                | cons v vs => exact hp.2
              | cons v vs => exact ihp hp.2
          exact this (x :: t₁) (x :: t₂) (by simpa using hW) (List.cons_ne_nil _ _)
        have hL2 : (x :: t₂).getLast? = some b := by
          have : ((x :: t₁) ++ (x :: t₂)).getLast? = (x :: t₂).getLast? :=
            List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)
          simpa using this.symm.trans hL
        have hlen : (x :: t₂).length < n := by
          rw [← hn]; simp
        obtain ⟨L', hnd, hW', hH', hL', hsub⟩ := ih _ hlen (x :: t₂) hW2 rfl hL2 rfl
        refine ⟨L', hnd, hW', hH', hL', fun z hz => ?_⟩
        have hz' := hsub z hz
        simp only [List.mem_cons, List.mem_append] at hz' ⊢
        rcases hz' with rfl | hz'
        · left; rfl
        · right; right; right; exact hz'
      · cases t with
        | nil =>
          exact ⟨[x], List.nodup_singleton x, trivial, rfl, hL, fun _ hz => hz⟩
        | cons y t' =>
          have hlen : (y :: t').length < n := by rw [← hn]; simp
          have hL' : (y :: t').getLast? = some b := by
            simpa [List.getLast?_cons_cons] using hL
          obtain ⟨L', hnd, hW', hH', hL'', hsub⟩ :=
            ih _ hlen (y :: t') hW.2 rfl hL' rfl
          have hxnot : x ∉ L' := fun h => hmem (hsub x h)
          refine ⟨x :: L', List.nodup_cons.mpr ⟨hxnot, hnd⟩, ?_, rfl, ?_, ?_⟩
          · cases L' with
            | nil => simp at hH'
            | cons z zs =>
              simp only [List.head?_cons, Option.some.injEq] at hH'
              subst hH'
              exact ⟨hW.1, hW'⟩
          · cases L' with
            | nil => simp at hH'
            | cons z zs => simpa [List.getLast?_cons_cons] using hL''
          · intro z hz
            rcases List.mem_cons.mp hz with rfl | hz
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (hsub z hz)

private lemma exists_nodup_walk_of_reflTransGen {α : Type*} [DecidableEq α]
    {r : α → α → Prop} {a b : α} (h : Relation.ReflTransGen r a b) :
    ∃ L : List α, L.Nodup ∧ IsWalk r L ∧ L.head? = some a ∧ L.getLast? = some b := by
  obtain ⟨L, hW, hH, hL⟩ := isWalk_of_reflTransGen h
  obtain ⟨L', hnd, hW', hH', hL', _⟩ := exists_nodup_walk_of_walk L hW hH hL
  exact ⟨L', hnd, hW', hH', hL'⟩

/-- Directed pairs along a walk `L`. -/
private def walkPairs {α : Type*} : List α → List (α × α)
  | [] => []
  | [_] => []
  | a :: b :: t => (a, b) :: walkPairs (b :: t)

private lemma mem_walkPairs_imp_rel {α : Type*} {r : α → α → Prop} :
    ∀ {L : List α}, IsWalk r L → ∀ {u v}, (u, v) ∈ walkPairs L → r u v
  | [], _, _, _, hp => by simp [walkPairs] at hp
  | [_], _, _, _, hp => by simp [walkPairs] at hp
  | a :: b :: t, hW, u, v, hp => by
    simp only [walkPairs, List.mem_cons, Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, rfl⟩ | hp
    · exact hW.1
    · exact mem_walkPairs_imp_rel hW.2 hp

private lemma mem_walkPairs_mem_list {α : Type*} :
    ∀ {L : List α} {u v : α}, (u, v) ∈ walkPairs L → u ∈ L ∧ v ∈ L
  | [], _, _, h => by simp [walkPairs] at h
  | [_], _, _, h => by simp [walkPairs] at h
  | a :: b :: t, u, v, h => by
    simp only [walkPairs, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · exact ⟨by simp, by simp⟩
    · have ⟨hu, hv⟩ := mem_walkPairs_mem_list h
      exact ⟨List.mem_cons_of_mem _ hu, List.mem_cons_of_mem _ hv⟩

private lemma nodup_walkPairs_no_rev {α : Type*} :
    ∀ {L : List α}, L.Nodup → ∀ {u v : α}, (u, v) ∈ walkPairs L → (v, u) ∉ walkPairs L
  | [], _, _, _, h => by simp [walkPairs] at h
  | [_], _, _, _, h => by simp [walkPairs] at h
  | a :: b :: t, hnd, u, v, h => by
    rw [List.nodup_cons] at hnd
    have hnd2 := hnd.2
    simp only [walkPairs, List.mem_cons, Prod.mk.injEq] at h ⊢
    rcases h with ⟨rfl, rfl⟩ | h
    · rintro (⟨h1, _⟩ | hrev)
      · exact hnd.1 (by simp [h1])
      · exact hnd.1 (mem_walkPairs_mem_list hrev).2
    · rintro (⟨rfl, rfl⟩ | hrev)
      · exact hnd.1 (mem_walkPairs_mem_list h).2
      · exact nodup_walkPairs_no_rev hnd2 h hrev

/-- Decompose any integer `m ∈ [-S.card, S.card]` as a sum of values in `{-1, 0, 1}` over `S`. -/
private lemma exists_trit_sum {α : Type*} [DecidableEq α] (S : Finset α) (m : ℤ)
    (hm1 : -(S.card : ℤ) ≤ m) (hm2 : m ≤ (S.card : ℤ)) :
    ∃ g : α → ℤ, (∀ x ∈ S, g x = -1 ∨ g x = 0 ∨ g x = 1) ∧ ∑ x ∈ S, g x = m := by
  induction S using Finset.induction generalizing m with
  | empty =>
    simp at hm1 hm2
    have hm0 : m = 0 := by omega
    exact ⟨fun _ => 0, by simp, by simp [hm0]⟩
  | @insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha] at hm1 hm2
    push_cast at hm1 hm2
    by_cases h1 : m ≤ (s.card : ℤ) ∧ -(s.card : ℤ) ≤ m
    · obtain ⟨g, hg, hsum⟩ := ih m h1.2 h1.1
      refine ⟨fun x => if x = a then 0 else g x, ?_, ?_⟩
      · intro x hx
        by_cases hxa : x = a
        · simp [hxa]
        · simp only [hxa, ↓reduceIte]
          exact hg x (Finset.mem_of_mem_insert_of_ne hx hxa)
      · rw [Finset.sum_insert ha]
        simp only [↓reduceIte, zero_add]
        have hrest : ∑ x ∈ s, (if x = a then (0 : ℤ) else g x) = ∑ x ∈ s, g x :=
          Finset.sum_congr rfl fun x hx => by
            have hne : x ≠ a := fun h => ha (h ▸ hx)
            simp [hne]
        rw [hrest, hsum]
    · by_cases hpos : (s.card : ℤ) < m
      · obtain ⟨g, hg, hsum⟩ := ih (m - 1) (by omega) (by omega)
        refine ⟨fun x => if x = a then 1 else g x, ?_, ?_⟩
        · intro x hx
          by_cases hxa : x = a
          · simp [hxa]
          · simp only [hxa, ↓reduceIte]
            exact hg x (Finset.mem_of_mem_insert_of_ne hx hxa)
        · rw [Finset.sum_insert ha]
          simp only [↓reduceIte]
          have hrest : ∑ x ∈ s, (if x = a then (1 : ℤ) else g x) = ∑ x ∈ s, g x :=
            Finset.sum_congr rfl fun x hx => by
              have hne : x ≠ a := fun h => ha (h ▸ hx)
              simp [hne]
          rw [hrest, hsum]; omega
      · obtain ⟨g, hg, hsum⟩ := ih (m + 1) (by omega) (by omega)
        refine ⟨fun x => if x = a then -1 else g x, ?_, ?_⟩
        · intro x hx
          by_cases hxa : x = a
          · simp [hxa]
          · simp only [hxa, ↓reduceIte]
            exact hg x (Finset.mem_of_mem_insert_of_ne hx hxa)
        · rw [Finset.sum_insert ha]
          simp only [↓reduceIte]
          have hrest : ∑ x ∈ s, (if x = a then (-1 : ℤ) else g x) = ∑ x ∈ s, g x :=
            Finset.sum_congr rfl fun x hx => by
              have hne : x ≠ a := fun h => ha (h ▸ hx)
              simp [hne]
          rw [hrest, hsum]; omega

/-- Assign `±1` to elements of `S` to hit target `t ∈ {-1, 0, 1}` matching `S.card % 2`. -/
private lemma exists_pm1_sum {α : Type*} [DecidableEq α] (S : Finset α) (t : ℤ)
    (ht : (t = 0 ∧ Even S.card) ∨ ((t = 1 ∨ t = -1) ∧ Odd S.card)) :
    ∃ g : α → ℤ, (∀ x ∈ S, g x = 1 ∨ g x = -1) ∧ ∑ x ∈ S, g x = t := by
  induction hn : S.card using Nat.strong_induction_on generalizing S t with
  | h n ih =>
    rcases ht with ⟨rfl, hev⟩ | ⟨ht1, hodd⟩
    · by_cases hS : S = ∅
      · subst hS; exact ⟨fun _ => 1, by simp, by simp⟩
      · have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
        obtain ⟨a, ha⟩ := hne
        have hcard2 : 2 ≤ S.card := by
          rcases hev with ⟨k, hk⟩
          have : 0 < S.card := Finset.card_pos.mpr ⟨a, ha⟩
          omega
        have hne2 : (S.erase a).Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem ha]; omega
        obtain ⟨b, hb⟩ := hne2
        have hba : b ≠ a := Finset.ne_of_mem_erase hb
        set S' := (S.erase a).erase b
        have hcard' : S'.card = S.card - 2 := by
          rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]; omega
        have hev' : Even S'.card := by
          rcases hev with ⟨k, hk⟩
          exact ⟨k - 1, by omega⟩
        obtain ⟨g, hg, hsum⟩ := ih S'.card (by omega) S' 0 (Or.inl ⟨rfl, hev'⟩) rfl
        refine ⟨fun x => if x = a then 1 else if x = b then -1 else g x, ?_, ?_⟩
        · intro x hx
          by_cases hxa : x = a
          · simp [hxa]
          · by_cases hxb : x = b
            · simp [hxb, hba]
            · simp only [hxa, hxb, ↓reduceIte]
              exact hg x (Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, hx⟩⟩)
        · have hS_eq : S = insert a (insert b S') := by
            rw [Finset.insert_erase hb, Finset.insert_erase ha]
          have ha' : a ∉ insert b S' := by simp [S', hba.symm]
          have hb' : b ∉ S' := Finset.notMem_erase b _
          rw [hS_eq, Finset.sum_insert ha', Finset.sum_insert hb']
          simp only [↓reduceIte, hba]
          have hrest : ∑ x ∈ S', (if x = a then (1 : ℤ) else if x = b then -1 else g x) =
              ∑ x ∈ S', g x := by
            refine Finset.sum_congr rfl fun x hx => ?_
            have hxb : x ≠ b := Finset.ne_of_mem_erase hx
            have hxa : x ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
            simp [hxa, hxb]
          rw [hrest, hsum]; omega
    · have hpos : 0 < S.card := by rcases hodd with ⟨k, hk⟩; omega
      obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
      set S' := S.erase a
      have hcard' : S'.card = S.card - 1 := Finset.card_erase_of_mem ha
      have hev' : Even S'.card := by
        rcases hodd with ⟨k, hk⟩; exact ⟨k, by omega⟩
      obtain ⟨g, hg, hsum⟩ := ih S'.card (by omega) S' 0 (Or.inl ⟨rfl, hev'⟩) rfl
      refine ⟨fun x => if x = a then t else g x, ?_, ?_⟩
      · intro x hx
        by_cases hxa : x = a
        · simp [hxa, ht1]
        · simp only [hxa, ↓reduceIte]
          exact hg x (Finset.mem_erase.mpr ⟨hxa, hx⟩)
      · rw [← Finset.insert_erase ha, Finset.sum_insert (Finset.notMem_erase a S)]
        simp only [↓reduceIte]
        have hrest : ∑ x ∈ S', (if x = a then t else g x) = ∑ x ∈ S', g x :=
          Finset.sum_congr rfl fun x hx => by
            have hne : x ≠ a := Finset.ne_of_mem_erase hx
            simp [hne]
        rw [hrest, hsum, add_zero]

/-! ### Section 2: Lemma 4 (Max-Cut Flow) and Lemma 3 (Odd Proper Coloring) -/

private def directedCut (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset (V × V) :=
  (Finset.univ ×ˢ Finset.univ).filter (fun p => G.Adj p.1 p.2 ∧ (p.1 ∈ S ↔ p.2 ∉ S))

private lemma card_filter_add_not {α : Type*} [DecidableEq α] (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  · rw [Finset.disjoint_left]; intro x h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2

private lemma max_cut_ineq (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (hmax : ∀ S' : Finset V, (directedCut G S').card ≤ (directedCut G S).card) (A : Finset V) :
    ((A ×ˢ Aᶜ).filter (fun p => G.Adj p.1 p.2 ∧ (p.1 ∈ S ↔ p.2 ∈ S))).card ≤
      ((A ×ˢ Aᶜ).filter (fun p => G.Adj p.1 p.2 ∧ (p.1 ∈ S ↔ p.2 ∉ S))).card := by
  set S' : Finset V := symmDiff S A
  have hle := hmax S'
  have hmemS' : ∀ x : V, x ∈ S' ↔ (x ∈ S ∧ x ∉ A) ∨ (x ∉ S ∧ x ∈ A) := by
    intro x
    simp only [S', Finset.mem_symmDiff]
    tauto
  have hsplit : ∀ T : Finset V,
      (directedCut G T).card =
        ((directedCut G T).filter (fun p => p.1 ∈ A ↔ p.2 ∈ A)).card +
        ((directedCut G T).filter (fun p => ¬(p.1 ∈ A ↔ p.2 ∈ A))).card := fun T =>
    (card_filter_add_not (directedCut G T) (fun p => p.1 ∈ A ↔ p.2 ∈ A)).symm
  rw [hsplit S', hsplit S] at hle
  have hsame :
      (directedCut G S').filter (fun p => p.1 ∈ A ↔ p.2 ∈ A) =
        (directedCut G S).filter (fun p => p.1 ∈ A ↔ p.2 ∈ A) := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, directedCut, Finset.mem_product, Finset.mem_univ, true_and,
      hmemS']
    by_cases huS : u ∈ S <;> by_cases hvS : v ∈ S <;> by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A <;>
      simp [huS, hvS, huA, hvA]
  rw [hsame] at hle
  have hcross :
      ((directedCut G S').filter (fun p => ¬(p.1 ∈ A ↔ p.2 ∈ A))).card ≤
        ((directedCut G S).filter (fun p => ¬(p.1 ∈ A ↔ p.2 ∈ A))).card := by omega
  have hcrossS' :
      (directedCut G S').filter (fun p => ¬(p.1 ∈ A ↔ p.2 ∈ A)) =
        ((A ×ˢ Aᶜ).filter (fun p => G.Adj p.1 p.2 ∧ (p.1 ∈ S ↔ p.2 ∈ S))) ∪
        ((Aᶜ ×ˢ A).filter (fun p => G.Adj p.1 p.2 ∧ (p.1 ∈ S ↔ p.2 ∈ S))) := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, directedCut, Finset.mem_union, Finset.mem_product,
      Finset.mem_univ, Finset.mem_compl, true_and, hmemS']
    by_cases huS : u ∈ S <;> by_cases hvS : v ∈ S <;> by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A <;>
      simp [huS, hvS, huA, hvA]
  have hcrossS :
      (directedCut G S).filter (fun p => ¬(p.1 ∈ A ↔ p.2 ∈ A)) =
        ((A ×ˢ Aᶜ).filter (fun p => G.Adj p.1 p.2 ∧ (p.1 ∈ S ↔ p.2 ∉ S))) ∪
        ((Aᶜ ×ˢ A).filter (fun p => G.Adj p.1 p.2 ∧ (p.1 ∈ S ↔ p.2 ∉ S))) := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, directedCut, Finset.mem_union, Finset.mem_product,
      Finset.mem_univ, Finset.mem_compl, true_and]
    by_cases huS : u ∈ S <;> by_cases hvS : v ∈ S <;> by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A <;>
      simp [huS, hvS, huA, hvA]
  have hdisj1 : Disjoint
      ((A ×ˢ Aᶜ).filter (fun p => G.Adj p.1 p.2 ∧ (p.1 ∈ S ↔ p.2 ∈ S)))
      ((Aᶜ ×ˢ A).filter (fun p => G.Adj p.1 p.2 ∧ (p.1 ∈ S ↔ p.2 ∈ S))) := by
    rw [Finset.disjoint_left]
    intro ⟨u, v⟩ h1 h2
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at h1 h2
    exact h2.1.1 h1.1.1
  have hdisj2 : Disjoint
      ((A ×ˢ Aᶜ).filter (fun p => G.Adj p.1 p.2 ∧ (p.1 ∈ S ↔ p.2 ∉ S)))
      ((Aᶜ ×ˢ A).filter (fun p => G.Adj p.1 p.2 ∧ (p.1 ∈ S ↔ p.2 ∉ S))) := by
    rw [Finset.disjoint_left]
    intro ⟨u, v⟩ h1 h2
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at h1 h2
    exact h2.1.1 h1.1.1
  have hsym1 :
      ((Aᶜ ×ˢ A).filter (fun p => G.Adj p.1 p.2 ∧ (p.1 ∈ S ↔ p.2 ∈ S))).card =
        ((A ×ˢ Aᶜ).filter (fun p => G.Adj p.1 p.2 ∧ (p.1 ∈ S ↔ p.2 ∈ S))).card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro ⟨u, v⟩ h
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at h ⊢
      exact ⟨⟨h.1.2, h.1.1⟩, G.adj_comm u v |>.mp h.2.1, h.2.2.symm⟩
    · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h
      simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
    · intro ⟨u, v⟩ h
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at h
      exact ⟨(v, u), by simp [h.1.1, h.1.2, (G.adj_comm u v).mp h.2.1, h.2.2.symm], rfl⟩
  have hsym2 :
      ((Aᶜ ×ˢ A).filter (fun p => G.Adj p.1 p.2 ∧ (p.1 ∈ S ↔ p.2 ∉ S))).card =
        ((A ×ˢ Aᶜ).filter (fun p => G.Adj p.1 p.2 ∧ (p.1 ∈ S ↔ p.2 ∉ S))).card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro ⟨u, v⟩ h
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at h ⊢
      refine ⟨⟨h.1.2, h.1.1⟩, (G.adj_comm u v).mp h.2.1, ?_⟩
      by_cases huS : u ∈ S <;> by_cases hvS : v ∈ S <;> simp [huS, hvS] at h ⊢
    · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h
      simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
    · intro ⟨u, v⟩ h
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at h
      refine ⟨(v, u), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl]
      refine ⟨⟨h.1.2, h.1.1⟩, (G.adj_comm u v).mp h.2.1, ?_⟩
      by_cases huS : u ∈ S <;> by_cases hvS : v ∈ S <;> simp [huS, hvS] at h ⊢
  rw [hcrossS', Finset.card_union_of_disjoint hdisj1, hsym1,
      hcrossS, Finset.card_union_of_disjoint hdisj2, hsym2] at hcross
  omega

/-- Net contribution of augmenting along a simple walk `L` from `a` to `b`. -/
private lemma walk_aug_sum {L : List V} {a b : V}
    (hnd : L.Nodup) (hH : L.head? = some a) (hL : L.getLast? = some b) (u : V) :
    ∑ v : V, ((if (u, v) ∈ walkPairs L then (1 : ℤ) else 0) -
              (if (v, u) ∈ walkPairs L then (1 : ℤ) else 0)) =
      (if u = a then (1 : ℤ) else 0) - (if u = b then (1 : ℤ) else 0) := by
  induction L generalizing a with
  | nil => simp at hH
  | cons x t ih =>
    simp only [List.head?_cons, Option.some.injEq] at hH
    subst hH
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hL
      subst hL
      simp [walkPairs]
    | cons y t' =>
      rw [List.nodup_cons] at hnd
      have hxy : x ≠ y := fun h => hnd.1 (h ▸ List.mem_cons_self)
      have hL' : (y :: t').getLast? = some b := by simpa [List.getLast?_cons_cons] using hL
      have hih := ih hnd.2 rfl hL'
      have hxnot : ∀ v, (x, v) ∉ walkPairs (y :: t') ∧ (v, x) ∉ walkPairs (y :: t') := fun v =>
        ⟨fun h => hnd.1 (mem_walkPairs_mem_list h).1,
         fun h => hnd.1 (mem_walkPairs_mem_list h).2⟩
      have hstep : ∀ v : V,
          ((if (u, v) ∈ walkPairs (x :: y :: t') then (1 : ℤ) else 0) -
           (if (v, u) ∈ walkPairs (x :: y :: t') then (1 : ℤ) else 0)) =
          ((if u = x ∧ v = y then (1 : ℤ) else 0) - (if v = x ∧ u = y then (1 : ℤ) else 0)) +
          ((if (u, v) ∈ walkPairs (y :: t') then (1 : ℤ) else 0) -
           (if (v, u) ∈ walkPairs (y :: t') then (1 : ℤ) else 0)) := by
        intro v
        simp only [walkPairs, List.mem_cons, Prod.mk.injEq]
        by_cases h1 : u = x ∧ v = y
        · rcases h1 with ⟨rfl, rfl⟩
          simp [hxy, (hxnot v).1, (hxnot v).2]
        · by_cases h2 : v = x ∧ u = y
          · rcases h2 with ⟨rfl, rfl⟩
            simp [hxy.symm, (hxnot u).1, (hxnot u).2]
          · simp [h1, h2]
      have hterm1 : ∑ v : V, (if u = x ∧ v = y then (1 : ℤ) else 0) = if u = x then 1 else 0 := by
        by_cases hux : u = x
        · subst hux; simp
        · simp [hux]
      have hterm2 : ∑ v : V, (if v = x ∧ u = y then (1 : ℤ) else 0) = if u = y then 1 else 0 := by
        by_cases huy : u = y
        · subst huy; simp
        · simp [huy]
      calc ∑ v : V, ((if (u, v) ∈ walkPairs (x :: y :: t') then (1 : ℤ) else 0) -
                      (if (v, u) ∈ walkPairs (x :: y :: t') then (1 : ℤ) else 0))
          = ∑ v : V, ((if u = x ∧ v = y then (1 : ℤ) else 0) -
                      (if v = x ∧ u = y then (1 : ℤ) else 0)) +
            ∑ v : V, ((if (u, v) ∈ walkPairs (y :: t') then (1 : ℤ) else 0) -
                      (if (v, u) ∈ walkPairs (y :: t') then (1 : ℤ) else 0)) := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun v _ => hstep v
        _ = ((if u = x then (1 : ℤ) else 0) - (if u = y then (1 : ℤ) else 0)) +
            ((if u = y then (1 : ℤ) else 0) - (if u = b then (1 : ℤ) else 0)) := by
              rw [hih, Finset.sum_sub_distrib, hterm1, hterm2]
        _ = (if u = x then (1 : ℤ) else 0) - (if u = b then (1 : ℤ) else 0) := by ring

/-- Lemma 4 (Max-Cut Flow Lemma): Given a maximum cut `S` of `G` and an orientation `σ` of
a subset of `E(S) ∪ E(Sᶜ)`, there exists a skew-symmetric `{-1, 0, 1}`-flow on `E(S, Sᶜ)`
routing every `(u, v) ∈ σ` from `u` to `v`. -/
private lemma lemma4_max_cut_flow
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (hmax : ∀ S' : Finset V, (directedCut G S').card ≤ (directedCut G S).card)
    (σ : Finset (V × V))
    (hσ_adj : ∀ p ∈ σ, G.Adj p.1 p.2 ∧ (p.1 ∈ S ↔ p.2 ∈ S)) :
    ∃ fl : V → V → ℤ,
      (∀ u v, fl u v = -fl v u) ∧
      (∀ u v, fl u v ≠ 0 → G.Adj u v ∧ (u ∈ S ↔ v ∉ S)) ∧
      (∀ u v, -1 ≤ fl u v ∧ fl u v ≤ 1) ∧
      (∀ u, ∑ v : V, fl u v =
        ((σ.filter (·.1 = u)).card : ℤ) - ((σ.filter (·.2 = u)).card : ℤ)) := by
  classical
  suffices h : ∀ σ' : Finset (V × V), σ' ⊆ σ →
      ∃ fl : V → V → ℤ,
        (∀ u v, fl u v = -fl v u) ∧
        (∀ u v, fl u v ≠ 0 → G.Adj u v ∧ (u ∈ S ↔ v ∉ S)) ∧
        (∀ u v, -1 ≤ fl u v ∧ fl u v ≤ 1) ∧
        (∀ u, ∑ v : V, fl u v =
          ((σ'.filter (·.1 = u)).card : ℤ) - ((σ'.filter (·.2 = u)).card : ℤ)) by
    exact h σ (Finset.Subset.refl σ)
  intro σ' hsub
  induction σ' using Finset.induction with
  | empty =>
    exact ⟨fun _ _ => 0, fun _ _ => by simp, fun _ _ h => absurd rfl h,
      fun _ _ => by simp, fun _ => by simp⟩
  | @insert p τ hp ih =>
    rcases p with ⟨a, b⟩
    have hτsub : τ ⊆ σ := Finset.Subset.trans (Finset.subset_insert _ _) hsub
    have hpσ : (a, b) ∈ σ := hsub (Finset.mem_insert_self _ _)
    obtain ⟨fl, hskew, hsupp, hbdd, hcons⟩ := ih hτsub
    let Res : V → V → Prop := fun u v => G.Adj u v ∧ (u ∈ S ↔ v ∉ S) ∧ fl u v < 1
    have hreach : Relation.ReflTransGen Res a b := by
      by_contra hno
      let A : Finset V := Finset.univ.filter (fun v => Relation.ReflTransGen Res a v)
      have haA : a ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
      have hbA : b ∉ A := by simp [A, hno]
      have hsat : ∀ u ∈ A, ∀ v ∈ Aᶜ, G.Adj u v → (u ∈ S ↔ v ∉ S) → fl u v = 1 := by
        intro u hu v hv hadj hcut
        have hle1 := (hbdd u v).2
        by_contra hne
        have hlt : fl u v < 1 := by omega
        have huR : Relation.ReflTransGen Res a u := (Finset.mem_filter.mp hu).2
        have hvR : Relation.ReflTransGen Res a v :=
          Relation.ReflTransGen.tail huR ⟨hadj, hcut, hlt⟩
        exact (Finset.mem_compl.mp hv) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvR⟩)
      have hAA : ∑ u ∈ A, ∑ v ∈ A, fl u v = 0 := by
        have h1 : ∑ u ∈ A, ∑ v ∈ A, fl u v = -(∑ u ∈ A, ∑ v ∈ A, fl u v) := by
          calc ∑ u ∈ A, ∑ v ∈ A, fl u v
              = ∑ u ∈ A, ∑ v ∈ A, (-fl v u) :=
                Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hskew u v
            _ = -(∑ u ∈ A, ∑ v ∈ A, fl v u) := by
                simp only [Finset.sum_neg_distrib]
            _ = -(∑ u ∈ A, ∑ v ∈ A, fl u v) := by rw [Finset.sum_comm]
        omega
      have hAB : ∑ u ∈ A, ∑ v ∈ Aᶜ, fl u v =
          (((A ×ˢ Aᶜ).filter (fun q => G.Adj q.1 q.2 ∧ (q.1 ∈ S ↔ q.2 ∉ S))).card : ℤ) := by
        rw [← Finset.sum_product']
        rw [Finset.card_filter]
        push_cast
        refine Finset.sum_congr rfl fun q hq => ?_
        rcases Finset.mem_product.mp hq with ⟨hq1, hq2⟩
        by_cases hc : G.Adj q.1 q.2 ∧ (q.1 ∈ S ↔ q.2 ∉ S)
        · simp only [hc]; exact hsat q.1 hq1 q.2 hq2 hc.1 hc.2
        · simp only [hc, ↓reduceIte]
          by_contra hne
          exact hc (hsupp q.1 q.2 hne)
      have hAuniv : ∑ u ∈ A, ∑ v : V, fl u v = ∑ u ∈ A, ∑ v ∈ Aᶜ, fl u v := by
        have : ∀ u ∈ A, ∑ v : V, fl u v = ∑ v ∈ A, fl u v + ∑ v ∈ Aᶜ, fl u v := fun u _ =>
          (Finset.sum_add_sum_compl A (fun v => fl u v)).symm
        rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, hAA, zero_add]
      have hτ_out : ∑ u ∈ A, ((τ.filter (·.1 = u)).card : ℤ) =
          ((τ.filter (fun q => q.1 ∈ A)).card : ℤ) := by
        norm_cast
        rw [← Finset.card_biUnion]
        · congr 1; ext q; simp [and_comm]
        · intro u₁ _ u₂ _ hne
          change Disjoint (τ.filter (·.1 = u₁)) (τ.filter (·.1 = u₂))
          rw [Finset.disjoint_left]
          intro q h1 h2
          simp only [Finset.mem_filter] at h1 h2
          exact hne (h1.2.symm.trans h2.2)
      have hτ_in : ∑ u ∈ A, ((τ.filter (·.2 = u)).card : ℤ) =
          ((τ.filter (fun q => q.2 ∈ A)).card : ℤ) := by
        norm_cast
        rw [← Finset.card_biUnion]
        · congr 1; ext q; simp [and_comm]
        · intro u₁ _ u₂ _ hne
          change Disjoint (τ.filter (·.2 = u₁)) (τ.filter (·.2 = u₂))
          rw [Finset.disjoint_left]
          intro q h1 h2
          simp only [Finset.mem_filter] at h1 h2
          exact hne (h1.2.symm.trans h2.2)
      have hdiff_le :
          ((τ.filter (fun q => q.1 ∈ A)).card : ℤ) - ((τ.filter (fun q => q.2 ∈ A)).card : ℤ) ≤
            ((τ.filter (fun q => q.1 ∈ A ∧ q.2 ∉ A)).card : ℤ) := by
        have h1 : (τ.filter (fun q => q.1 ∈ A)).card =
            (τ.filter (fun q => q.1 ∈ A ∧ q.2 ∈ A)).card +
            (τ.filter (fun q => q.1 ∈ A ∧ q.2 ∉ A)).card := by
          rw [← Finset.card_union_of_disjoint]
          · congr 1; ext q; simp; tauto
          · rw [Finset.disjoint_left]; intro q h1 h2; simp at h1 h2; exact h2.2.2 h1.2.2
        have h2 : (τ.filter (fun q => q.1 ∈ A ∧ q.2 ∈ A)).card ≤
            (τ.filter (fun q => q.2 ∈ A)).card :=
          Finset.card_le_card (fun q h => by simp at h ⊢; exact ⟨h.1, h.2.2⟩)
        omega
      have hstrict :
          (τ.filter (fun q => q.1 ∈ A ∧ q.2 ∉ A)).card + 1 ≤
            ((A ×ˢ Aᶜ).filter (fun q => G.Adj q.1 q.2 ∧ (q.1 ∈ S ↔ q.2 ∈ S))).card := by
        have hsub1 : insert (a, b) (τ.filter (fun q => q.1 ∈ A ∧ q.2 ∉ A)) ⊆
            (A ×ˢ Aᶜ).filter (fun q => G.Adj q.1 q.2 ∧ (q.1 ∈ S ↔ q.2 ∈ S)) := by
          intro q hq
          simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_product,
            Finset.mem_compl] at hq ⊢
          rcases hq with rfl | ⟨hqτ, hq1, hq2⟩
          · exact ⟨⟨haA, hbA⟩, hσ_adj (a, b) hpσ⟩
          · exact ⟨⟨hq1, hq2⟩, hσ_adj q (hτsub hqτ)⟩
        have hnotmem : (a, b) ∉ τ.filter (fun q => q.1 ∈ A ∧ q.2 ∉ A) := fun h =>
          hp (Finset.mem_filter.mp h).1
        have hcard := Finset.card_le_card hsub1
        rw [Finset.card_insert_of_notMem hnotmem] at hcard
        exact hcard
      have hmax_ineq := max_cut_ineq G S hmax A
      have hsum_eq : ∑ u ∈ A, ∑ v : V, fl u v =
          ((τ.filter (fun q => q.1 ∈ A)).card : ℤ) - ((τ.filter (fun q => q.2 ∈ A)).card : ℤ) := by
        calc ∑ u ∈ A, ∑ v : V, fl u v
            = ∑ u ∈ A, (((τ.filter (·.1 = u)).card : ℤ) - ((τ.filter (·.2 = u)).card : ℤ)) :=
              Finset.sum_congr rfl fun u _ => hcons u
          _ = _ := by rw [Finset.sum_sub_distrib, hτ_out, hτ_in]
      omega
    obtain ⟨L, hnd, hW, hH, hL⟩ := exists_nodup_walk_of_reflTransGen hreach
    let fl' : V → V → ℤ := fun u v =>
      fl u v + (if (u, v) ∈ walkPairs L then 1 else 0) -
               (if (v, u) ∈ walkPairs L then 1 else 0)
    refine ⟨fl', ?_, ?_, ?_, ?_⟩
    · intro u v
      have := hskew u v
      simp only [fl']; omega
    · intro u v hne
      by_cases h1 : (u, v) ∈ walkPairs L
      · have hr := mem_walkPairs_imp_rel hW h1
        exact ⟨hr.1, hr.2.1⟩
      · by_cases h2 : (v, u) ∈ walkPairs L
        · have hr := mem_walkPairs_imp_rel hW h2
          exact ⟨(G.adj_comm v u).mp hr.1, by tauto⟩
        · simp only [fl', h1, h2, ↓reduceIte, add_zero, sub_zero] at hne
          exact hsupp u v hne
    · intro u v
      have hb' := hbdd u v
      by_cases h1 : (u, v) ∈ walkPairs L
      · have h2 : (v, u) ∉ walkPairs L := nodup_walkPairs_no_rev hnd h1
        have hr := mem_walkPairs_imp_rel hW h1
        simp only [fl', h1, h2, ↓reduceIte]; omega
      · by_cases h2 : (v, u) ∈ walkPairs L
        · have hr := mem_walkPairs_imp_rel hW h2
          have hsk := hskew u v
          simp only [fl', h1, h2, ↓reduceIte]; omega
        · simp only [fl', h1, h2, ↓reduceIte]; omega
    · intro u
      have haug := walk_aug_sum hnd hH hL u
      have hsplit : ∑ v : V, fl' u v =
          (∑ v : V, fl u v) +
          ∑ v : V, ((if (u, v) ∈ walkPairs L then (1 : ℤ) else 0) -
                    (if (v, u) ∈ walkPairs L then (1 : ℤ) else 0)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        simp only [fl']; ring
      rw [hsplit, hcons u, haug]
      have hf1 : ((insert (a, b) τ).filter (·.1 = u)).card =
          (τ.filter (·.1 = u)).card + (if u = a then 1 else 0) := by
        rw [Finset.filter_insert]
        by_cases hua : a = u
        · subst hua
          simp only [↓reduceIte]
          exact Finset.card_insert_of_notMem (fun h => hp (Finset.mem_filter.mp h).1)
        · have h' : u ≠ a := Ne.symm hua
          simp [hua, h']
      have hf2 : ((insert (a, b) τ).filter (·.2 = u)).card =
          (τ.filter (·.2 = u)).card + (if u = b then 1 else 0) := by
        rw [Finset.filter_insert]
        by_cases hub : b = u
        · subst hub
          simp only [↓reduceIte]
          exact Finset.card_insert_of_notMem (fun h => hp (Finset.mem_filter.mp h).1)
        · have h' : u ≠ b := Ne.symm hub
          simp [hub, h']
      rw [hf1, hf2]; push_cast
      split_ifs <;> omega

/-- Target odd color map for Lemma 3: `1 (mod 4)` on `S`, `3 (mod 4)` on `Sᶜ`. -/
private def targetOddColor (inS : Bool) (x : ℤ) : ℤ :=
  if inS then 4 * (x / 4) + 1 else 4 * ((x + 2) / 4) - 1

private lemma targetOddColor_props (inS : Bool) (x : ℤ) (heven : x % 2 = 0) :
    (targetOddColor inS x - x = 1 ∨ targetOddColor inS x - x = -1) ∧
    (inS = true → targetOddColor inS x % 4 = 1 ∧ (0 ≤ x → 1 ≤ targetOddColor inS x)) ∧
    (inS = false → targetOddColor inS x % 4 = 3 ∧ (2 ≤ x → 3 ≤ targetOddColor inS x)) := by
  cases inS
  · simp only [targetOddColor, Bool.false_eq_true, ↓reduceIte, false_implies, true_implies, true_and]
    refine ⟨by omega, ?_, by omega⟩
    generalize (x + 2) / 4 = q
    omega
  · simp only [targetOddColor, ↓reduceIte, true_implies, Bool.true_eq_false, false_implies, and_true]
    refine ⟨by omega, ?_, by omega⟩
    generalize x / 4 = q
    omega

private lemma exists_shift_avoiding (inS : Bool) (x₀ : ℤ) (heven : x₀ % 2 = 0)
    (d : ℕ) (forb : Finset ℤ) (hforb : forb.card ≤ d) :
    ∃ k : ℤ, -(d : ℤ) ≤ k ∧ k ≤ (d : ℤ) ∧
      targetOddColor inS (x₀ + 2 * k) ∉ forb := by
  let I : Finset ℤ := Finset.Icc (-(d : ℤ)) (d : ℤ)
  have hIcard : I.card = 2 * d + 1 := by
    simp only [I, Int.card_Icc]; omega
  let bad : Finset ℤ := I.filter (fun k => targetOddColor inS (x₀ + 2 * k) ∈ forb)
  have hbad_le : bad.card ≤ 2 * forb.card := by
    have hsub : bad ⊆ forb.biUnion (fun c => I.filter (fun k => targetOddColor inS (x₀ + 2 * k) = c)) := by
      intro k hk
      simp only [bad, Finset.mem_filter, Finset.mem_biUnion] at hk ⊢
      exact ⟨targetOddColor inS (x₀ + 2 * k), hk.2, hk.1, rfl⟩
    calc bad.card
        ≤ (forb.biUnion (fun c => I.filter (fun k => targetOddColor inS (x₀ + 2 * k) = c))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ c ∈ forb, (I.filter (fun k => targetOddColor inS (x₀ + 2 * k) = c)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _c ∈ forb, 2 := by
          refine Finset.sum_le_sum fun c _ => ?_
          have hsub2 : I.filter (fun k => targetOddColor inS (x₀ + 2 * k) = c) ⊆
              {(c - 1 - x₀) / 2, (c + 1 - x₀) / 2} := by
            intro k hk
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hk ⊢
            have hpm := (targetOddColor_props inS (x₀ + 2 * k) (by omega)).1
            rw [hk.2] at hpm
            omega
          exact le_trans (Finset.card_le_card hsub2) Finset.card_le_two
      _ = 2 * forb.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hlt : bad.card < I.card := by omega
  obtain ⟨k, hkI, hkbad⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hkI' := Finset.mem_Icc.mp hkI
  have hnot : targetOddColor inS (x₀ + 2 * k) ∉ forb := fun hc =>
    hkbad (Finset.mem_filter.mpr ⟨hkI, hc⟩)
  exact ⟨k, hkI'.1, hkI'.2, hnot⟩

/-- Lemma 3 on an arbitrary finite graph `G`: given even `h : V → ℕ`, there exist a
`{1, 2, 3}`-weighting `w` and an odd proper coloring `f` of `G` with
`|weightedDegree G w v + h v - f v| = 1` for every `v`. -/
private lemma lemma3_graph
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : V → ℕ) (hh : ∀ v, Even (h v)) :
    ∃ (w : Sym2 V → ℕ) (f : V → ℕ),
      (∀ e, 1 ≤ w e ∧ w e ≤ 3) ∧
      (∀ v, Odd (f v)) ∧
      (∀ u v, G.Adj u v → f u ≠ f v) ∧
      (∀ v, ∃ α : ℤ, (α = 1 ∨ α = -1) ∧
        (weightedDegree G w v : ℤ) + (h v : ℤ) + α = (f v : ℤ)) := by
  obtain ⟨S₀, _, hmax₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Finset V))
    (fun T => (directedCut G T).card) Finset.univ_nonempty
  let S : Finset V := S₀ ∪ Finset.univ.filter (fun v => G.degree v = 0)
  have hdeg_pos_of_adj : ∀ {a b : V}, G.Adj a b → G.degree a ≠ 0 := by
    intro a b hab h0
    have hmem : b ∈ G.neighborFinset a := (G.mem_neighborFinset a b).mpr hab
    have hpos : 0 < (G.neighborFinset a).card := Finset.card_pos.mpr ⟨b, hmem⟩
    rw [G.card_neighborFinset_eq_degree] at hpos; omega
  have hcut_eq : directedCut G S = directedCut G S₀ := by
    ext ⟨u, v⟩
    simp only [directedCut, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    constructor <;> rintro ⟨hadj, hiff⟩
    · have hu0 := hdeg_pos_of_adj hadj
      have hv0 := hdeg_pos_of_adj ((G.adj_comm u v).mp hadj)
      exact ⟨hadj, by simp [S, hu0, hv0] at hiff; exact hiff⟩
    · have hu0 := hdeg_pos_of_adj hadj
      have hv0 := hdeg_pos_of_adj ((G.adj_comm u v).mp hadj)
      exact ⟨hadj, by simp [S, hu0, hv0]; exact hiff⟩
  have hmax : ∀ S' : Finset V, (directedCut G S').card ≤ (directedCut G S).card := by
    intro S'; rw [hcut_eq]; exact hmax₀ S' (Finset.mem_univ _)
  have hdeg_le : ∀ v : V,
      ((G.neighborFinset v).filter (fun u => u ∈ S ↔ v ∈ S)).card ≤
      ((G.neighborFinset v).filter (fun u => u ∈ S ↔ v ∉ S)).card := by
    intro v
    have hmc := max_cut_ineq G S hmax {v}
    have h1 : (({v} ×ˢ ({v} : Finset V)ᶜ).filter (fun p => G.Adj p.1 p.2 ∧ (p.1 ∈ S ↔ p.2 ∈ S))).card =
        ((G.neighborFinset v).filter (fun u => u ∈ S ↔ v ∈ S)).card := by
      refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
      · intro ⟨a, b⟩ hab
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton,
          Finset.mem_compl, G.mem_neighborFinset] at hab ⊢
        rcases hab with ⟨⟨rfl, _⟩, hadj, hiff⟩
        exact ⟨hadj, hiff.symm⟩
      · intro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 hb
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at h1 h2
        exact Prod.ext (h1.1.1.trans h2.1.1.symm) hb
      · intro u hu
        simp only [Finset.mem_filter, G.mem_neighborFinset] at hu
        refine ⟨(v, u), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton, Finset.mem_compl]
        exact ⟨⟨trivial, (G.ne_of_adj hu.1).symm⟩, hu.1, hu.2.symm⟩
    have h2 : (({v} ×ˢ ({v} : Finset V)ᶜ).filter (fun p => G.Adj p.1 p.2 ∧ (p.1 ∈ S ↔ p.2 ∉ S))).card =
        ((G.neighborFinset v).filter (fun u => u ∈ S ↔ v ∉ S)).card := by
      refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
      · intro ⟨a, b⟩ hab
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton,
          Finset.mem_compl, G.mem_neighborFinset] at hab ⊢
        rcases hab with ⟨⟨rfl, _⟩, hadj, hiff⟩
        exact ⟨hadj, by tauto⟩
      · intro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 hb
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at h1 h2
        exact Prod.ext (h1.1.1.trans h2.1.1.symm) hb
      · intro u hu
        simp only [Finset.mem_filter, G.mem_neighborFinset] at hu
        refine ⟨(v, u), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton, Finset.mem_compl]
        exact ⟨⟨trivial, (G.ne_of_adj hu.1).symm⟩, hu.1, by tauto⟩
    omega
  have hdeg_split : ∀ v : V,
      ((G.neighborFinset v).filter (fun u => u ∈ S ↔ v ∈ S)).card +
      ((G.neighborFinset v).filter (fun u => u ∈ S ↔ v ∉ S)).card = G.degree v := by
    intro v
    rw [← G.card_neighborFinset_eq_degree]
    have : (G.neighborFinset v).filter (fun u => u ∈ S ↔ v ∉ S) =
           (G.neighborFinset v).filter (fun u => ¬(u ∈ S ↔ v ∈ S)) := by
      ext u; simp; tauto
    rw [this]
    exact card_filter_add_not (G.neighborFinset v) (fun u => u ∈ S ↔ v ∈ S)
  let n := Fintype.card V
  let e : V ≃ Fin n := Fintype.equivFin V
  let idx : V → ℕ := fun v => (e v).val
  let sameBack : V → Finset V := fun v =>
    (G.neighborFinset v).filter (fun u => (u ∈ S ↔ v ∈ S) ∧ idx u < idx v)
  have hsameBack_le : ∀ v : V, (sameBack v).card ≤
      ((G.neighborFinset v).filter (fun u => u ∈ S ↔ v ∈ S)).card := fun v =>
    Finset.card_le_card (fun u hu => by simp [sameBack] at hu ⊢; exact ⟨hu.1, hu.2.1⟩)
  have hgreedy : ∀ m ≤ n, ∃ k : V → ℤ,
      (∀ v, idx v < m → -(sameBack v).card ≤ k v ∧ k v ≤ (sameBack v).card) ∧
      (∀ u v, idx u < m → idx v < m → G.Adj u v → (u ∈ S ↔ v ∈ S) →
        targetOddColor (decide (u ∈ S)) (2 * (G.degree u : ℤ) + (h u : ℤ) + 2 * k u) ≠
        targetOddColor (decide (v ∈ S)) (2 * (G.degree v : ℤ) + (h v : ℤ) + 2 * k v)) := by
    intro m hm
    induction m with
    | zero => exact ⟨fun _ => 0, fun _ h => absurd h (Nat.not_lt_zero _),
        fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ m ih =>
      obtain ⟨k₀, hkb, hkprop⟩ := ih (Nat.le_of_succ_le hm)
      let vm : V := e.symm ⟨m, hm⟩
      have hidx_vm : idx vm = m := by simp [idx, vm]
      have hlt_of_ne : ∀ v, idx v < m + 1 → v ≠ vm → idx v < m := by
        intro v hv hne
        have hidx_ne : idx v ≠ m := by
          intro heq; apply hne
          exact e.eq_symm_apply.mpr (Fin.ext heq)
        omega
      let forb : Finset ℤ := (sameBack vm).image (fun u =>
        targetOddColor (decide (u ∈ S)) (2 * (G.degree u : ℤ) + (h u : ℤ) + 2 * k₀ u))
      have hforb_le : forb.card ≤ (sameBack vm).card := Finset.card_image_le
      have hev_vm : (2 * (G.degree vm : ℤ) + (h vm : ℤ)) % 2 = 0 := by
        rcases hh vm with ⟨r, hr⟩; omega
      obtain ⟨km, hkm1, hkm2, hkm_av⟩ :=
        exists_shift_avoiding (decide (vm ∈ S)) (2 * (G.degree vm : ℤ) + (h vm : ℤ))
          hev_vm (sameBack vm).card forb hforb_le
      let k : V → ℤ := fun v => if v = vm then km else k₀ v
      refine ⟨k, ?_, ?_⟩
      · intro v hv
        by_cases hvv : v = vm
        · subst hvv; simp [k, hkm1, hkm2]
        · simp [k, hvv, hkb v (hlt_of_ne v hv hvv)]
      · intro u v hu hv hadj hsame
        by_cases huv : u = vm
        · subst huv
          have hvne : v ≠ vm := (G.ne_of_adj hadj).symm
          have hvlt := hlt_of_ne v hv hvne
          have hvmem : v ∈ sameBack vm := by
            simp only [sameBack, Finset.mem_filter, G.mem_neighborFinset]
            exact ⟨hadj, hsame.symm, by rw [hidx_vm]; exact hvlt⟩
          simp only [k, ↓reduceIte, hvne]
          intro heq
          apply hkm_av
          rw [heq]
          exact Finset.mem_image.mpr ⟨v, hvmem, rfl⟩
        · by_cases hvv : v = vm
          · subst hvv
            have hult := hlt_of_ne u hu huv
            have humem : u ∈ sameBack vm := by
              simp only [sameBack, Finset.mem_filter, G.mem_neighborFinset]
              exact ⟨(G.adj_comm u vm).mp hadj, hsame, by rw [hidx_vm]; exact hult⟩
            simp only [k, huv, ↓reduceIte]
            intro heq
            apply hkm_av
            rw [← heq]
            exact Finset.mem_image.mpr ⟨u, humem, rfl⟩
          · simp only [k, huv, hvv, ↓reduceIte]
            exact hkprop u v (hlt_of_ne u hu huv) (hlt_of_ne v hv hvv) hadj hsame
  obtain ⟨k, hkb, hkprop⟩ := hgreedy n (le_refl n)
  have htrit : ∀ v : V, ∃ g : V → ℤ,
      (∀ u ∈ sameBack v, g u = -1 ∨ g u = 0 ∨ g u = 1) ∧ ∑ u ∈ sameBack v, g u = k v := by
    intro v
    have hkv := hkb v (e v).isLt
    exact exists_trit_sum (sameBack v) (k v) hkv.1 hkv.2
  choose c hc_val hc_sum using htrit
  let edgeSign : V → V → ℤ := fun u v =>
    if idx u < idx v then (if u ∈ sameBack v then c v u else 0)
    else if idx v < idx u then (if v ∈ sameBack u then c u v else 0)
    else 0
  have hedgeSign_symm : ∀ u v, edgeSign u v = edgeSign v u := by
    intro u v
    by_cases h1 : idx u < idx v
    · have h2 : ¬ idx v < idx u := by omega
      simp [edgeSign, h1, h2]
    · by_cases h2 : idx v < idx u
      · simp [edgeSign, h1, h2]
      · simp [edgeSign, h1, h2]
  let wantDir : V → V → Prop := fun a b =>
    (b ∈ sameBack a ∧ ((a ∈ S ∧ c a b = 1) ∨ (a ∉ S ∧ c a b = -1))) ∨
    (a ∈ sameBack b ∧ ((b ∈ S ∧ c b a = -1) ∨ (b ∉ S ∧ c b a = 1)))
  let σ : Finset (V × V) := (Finset.univ ×ˢ Finset.univ).filter (fun p => wantDir p.1 p.2)
  have hσ_adj : ∀ p ∈ σ, G.Adj p.1 p.2 ∧ (p.1 ∈ S ↔ p.2 ∈ S) := by
    intro ⟨a, b⟩ hp
    simp only [σ, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, wantDir] at hp
    rcases hp with ⟨hb, _⟩ | ⟨ha, _⟩
    · simp only [sameBack, Finset.mem_filter, G.mem_neighborFinset] at hb
      exact ⟨hb.1, hb.2.1.symm⟩
    · simp only [sameBack, Finset.mem_filter, G.mem_neighborFinset] at ha
      exact ⟨(G.adj_comm b a).mp ha.1, ha.2.1⟩
  obtain ⟨fl, hskew, hsupp, hbdd, hcons⟩ := lemma4_max_cut_flow G S hmax σ hσ_adj
  let dfun : V → V → ℤ := fun u v =>
    if G.Adj u v then
      if u ∈ S ∧ v ∉ S then fl u v
      else if u ∉ S ∧ v ∈ S then fl v u
      else edgeSign u v
    else 0
  have hdfun_symm : ∀ u v, dfun u v = dfun v u := by
    intro u v
    by_cases hadj : G.Adj u v
    · have hadj' : G.Adj v u := (G.adj_comm u v).mp hadj
      simp only [dfun, hadj, hadj', ↓reduceIte]
      by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;>
        simp [hu, hv, hedgeSign_symm u v]
    · have hadj' : ¬ G.Adj v u := fun h => hadj ((G.adj_comm v u).mp h)
      simp [dfun, hadj, hadj']
  let d : Sym2 V → ℤ := Sym2.lift ⟨dfun, hdfun_symm⟩
  have hd_eq : ∀ u v, d s(u, v) = dfun u v := fun _ _ => rfl
  have hd_bdd : ∀ e, -1 ≤ d e ∧ d e ≤ 1 := by
    intro e
    induction e using Sym2.ind with
    | _ u v =>
      rw [hd_eq]
      by_cases hadj : G.Adj u v
      · simp only [dfun, hadj, ↓reduceIte]
        by_cases h1 : u ∈ S ∧ v ∉ S
        · simp only [h1]; exact hbdd u v
        · simp only [h1, ↓reduceIte]
          by_cases h2 : u ∉ S ∧ v ∈ S
          · simp only [h2]; exact hbdd v u
          · simp only [h2, ↓reduceIte, edgeSign]
            split_ifs with hlt1 hmem1 hlt2 hmem2
            · rcases hc_val v u hmem1 with h | h | h <;> omega
            · omega
            · rcases hc_val u v hmem2 with h | h | h <;> omega
            · omega
            · omega
      · simp [dfun, hadj]
  have hsum_d : ∀ u : V, ∑ v ∈ G.neighborFinset u, d s(u, v) = 2 * k u := by
    intro u
    let N_cross := (G.neighborFinset u).filter (fun v => u ∈ S ↔ v ∉ S)
    let N_same := (G.neighborFinset u).filter (fun v => u ∈ S ↔ v ∈ S)
    have hsplit : ∑ v ∈ G.neighborFinset u, d s(u, v) =
        ∑ v ∈ N_cross, d s(u, v) + ∑ v ∈ N_same, d s(u, v) := by
      have : N_cross = (G.neighborFinset u).filter (fun v => ¬(u ∈ S ↔ v ∈ S)) := by
        ext v; simp [N_cross]; tauto
      rw [this, add_comm]
      exact (Finset.sum_filter_add_sum_filter_not (G.neighborFinset u)
        (fun v => u ∈ S ↔ v ∈ S) (fun v => d s(u, v))).symm
    rw [hsplit]
    have hcross : ∑ v ∈ N_cross, d s(u, v) =
        if u ∈ S then ∑ v : V, fl u v else -(∑ v : V, fl u v) := by
      have hfl_zero : ∀ v ∉ N_cross, fl u v = 0 := by
        intro v hv
        by_contra hne
        have hs := hsupp u v hne
        exact hv (Finset.mem_filter.mpr ⟨(G.mem_neighborFinset u v).mpr hs.1, hs.2⟩)
      have hsum_fl : ∑ v : V, fl u v = ∑ v ∈ N_cross, fl u v :=
        (Finset.sum_subset (Finset.subset_univ N_cross) (fun v _ hv => hfl_zero v hv)).symm
      rw [hsum_fl]
      by_cases huS : u ∈ S
      · simp only [huS, ↓reduceIte]
        refine Finset.sum_congr rfl fun v hv => ?_
        simp only [N_cross, Finset.mem_filter, G.mem_neighborFinset] at hv
        have hvS : v ∉ S := hv.2.mp huS
        simp [hd_eq, dfun, hv.1, huS, hvS]
      · simp only [huS, ↓reduceIte, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun v hv => ?_
        simp only [N_cross, Finset.mem_filter, G.mem_neighborFinset] at hv
        have hvS : v ∈ S := by tauto
        simp [hd_eq, dfun, hv.1, huS, hvS, hskew v u]
    have hfl_same : (if u ∈ S then ∑ v : V, fl u v else -(∑ v : V, fl u v)) =
        ∑ v ∈ N_same,
          (if v ∈ sameBack u then c u v else if u ∈ sameBack v then -c v u else 0) := by
      rw [hcons u]
      have hout : ((σ.filter (·.1 = u)).card : ℤ) =
          ∑ v ∈ N_same, (if wantDir u v then (1 : ℤ) else 0) := by
        have heq : (σ.filter (·.1 = u)).card = (N_same.filter (fun v => wantDir u v)).card := by
          refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
          · intro ⟨a, b⟩ hab
            simp only [Finset.mem_filter] at hab
            have hadj := hσ_adj (a, b) hab.1
            have ha : a = u := hab.2
            subst ha
            simp only [σ, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hab
            simp only [N_same, Finset.mem_filter, G.mem_neighborFinset]
            exact ⟨⟨hadj.1, hadj.2⟩, hab.1⟩
          · intro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 hb
            simp only [Finset.mem_filter] at h1 h2
            exact Prod.ext (h1.2.trans h2.2.symm) hb
          · intro v hv
            simp only [N_same, Finset.mem_filter, G.mem_neighborFinset] at hv
            exact ⟨(u, v), by simp [σ, hv.2], rfl⟩
        rw [heq, Finset.card_filter]; push_cast; rfl
      have hin : ((σ.filter (·.2 = u)).card : ℤ) =
          ∑ v ∈ N_same, (if wantDir v u then (1 : ℤ) else 0) := by
        have heq : (σ.filter (·.2 = u)).card = (N_same.filter (fun v => wantDir v u)).card := by
          refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
          · intro ⟨a, b⟩ hab
            simp only [Finset.mem_filter] at hab
            have hadj := hσ_adj (a, b) hab.1
            have hb : b = u := hab.2
            subst hb
            simp only [σ, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hab
            simp only [N_same, Finset.mem_filter, G.mem_neighborFinset]
            exact ⟨⟨(G.adj_comm a b).mp hadj.1, hadj.2.symm⟩, hab.1⟩
          · intro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 ha
            simp only [Finset.mem_filter] at h1 h2
            exact Prod.ext ha (h1.2.trans h2.2.symm)
          · intro v hv
            simp only [N_same, Finset.mem_filter, G.mem_neighborFinset] at hv
            exact ⟨(v, u), by simp [σ, hv.2], rfl⟩
        rw [heq, Finset.card_filter]; push_cast; rfl
      rw [hout, hin, ← Finset.sum_sub_distrib]
      have hterm : ∀ v ∈ N_same,
          (if u ∈ S then ((if wantDir u v then (1 : ℤ) else 0) - (if wantDir v u then (1 : ℤ) else 0))
           else -(((if wantDir u v then (1 : ℤ) else 0) - (if wantDir v u then (1 : ℤ) else 0)))) =
          (if v ∈ sameBack u then c u v else if u ∈ sameBack v then -c v u else 0) := by
        intro v hv
        simp only [N_same, Finset.mem_filter, G.mem_neighborFinset] at hv
        have hne : u ≠ v := G.ne_of_adj hv.1
        have hidx_ne : idx u ≠ idx v := fun heq => hne (e.injective (Fin.ext heq))
        by_cases hlt : idx v < idx u
        · have hvmem : v ∈ sameBack u := by
            simp [sameBack, hv.1, hv.2.symm, hlt]
          have hunot : u ∉ sameBack v := by
            simp [sameBack]; omega
          have hc := hc_val u v hvmem
          by_cases huS : u ∈ S
          · have hvS : v ∈ S := hv.2.mp huS
            rcases hc with hc | hc | hc <;>
              simp [wantDir, hvmem, hunot, huS, hvS, hc]
          · have hvS : v ∉ S := fun h => huS (hv.2.mpr h)
            rcases hc with hc | hc | hc <;>
              simp [wantDir, hvmem, hunot, huS, hvS, hc]
        · have hlt' : idx u < idx v := by omega
          have humem : u ∈ sameBack v := by
            simp [sameBack, (G.adj_comm u v).mp hv.1, hv.2, hlt']
          have hvnot : v ∉ sameBack u := by
            simp [sameBack]; omega
          have hc := hc_val v u humem
          by_cases huS : u ∈ S
          · have hvS : v ∈ S := hv.2.mp huS
            rcases hc with hc | hc | hc <;>
              simp [wantDir, humem, hvnot, huS, hvS, hc]
          · have hvS : v ∉ S := fun h => huS (hv.2.mpr h)
            rcases hc with hc | hc | hc <;>
              simp [wantDir, humem, hvnot, huS, hvS, hc]
      by_cases huS : u ∈ S
      · simp only [huS, ↓reduceIte]
        refine Finset.sum_congr rfl fun v hv => ?_
        have := hterm v hv; simp only [huS, ↓reduceIte] at this; exact this
      · simp only [huS, ↓reduceIte, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun v hv => ?_
        have := hterm v hv; simp only [huS, ↓reduceIte] at this; exact this
    have hsame_sum : ∑ v ∈ N_same, d s(u, v) =
        ∑ v ∈ N_same,
          (if v ∈ sameBack u then c u v else if u ∈ sameBack v then c v u else 0) := by
      refine Finset.sum_congr rfl fun v hv => ?_
      simp only [N_same, Finset.mem_filter, G.mem_neighborFinset] at hv
      have hne : u ≠ v := G.ne_of_adj hv.1
      have hidx_ne : idx u ≠ idx v := fun heq => hne (e.injective (Fin.ext heq))
      rw [hd_eq]
      have h1 : ¬(u ∈ S ∧ v ∉ S) := fun h => h.2 (hv.2.mp h.1)
      have h2 : ¬(u ∉ S ∧ v ∈ S) := fun h => h.1 (hv.2.mpr h.2)
      simp only [dfun, hv.1, h1, h2, ↓reduceIte]
      by_cases hlt : idx v < idx u
      · have hlt_n : ¬ idx u < idx v := by omega
        have hvmem : v ∈ sameBack u := by simp [sameBack, hv.1, hv.2.symm, hlt]
        simp [edgeSign, hlt, hlt_n, hvmem]
      · have hlt' : idx u < idx v := by omega
        have humem : u ∈ sameBack v := by simp [sameBack, (G.adj_comm u v).mp hv.1, hv.2, hlt']
        have hvnot : v ∉ sameBack u := by simp [sameBack]; omega
        simp [edgeSign, hlt', humem, hvnot]
    rw [hcross, hfl_same, hsame_sum, ← Finset.sum_add_distrib]
    have hcomb : ∑ v ∈ N_same,
        ((if v ∈ sameBack u then c u v else if u ∈ sameBack v then -c v u else 0) +
         (if v ∈ sameBack u then c u v else if u ∈ sameBack v then c v u else 0)) =
        ∑ v ∈ N_same, (if v ∈ sameBack u then 2 * c u v else 0) := by
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs <;> ring
    rw [hcomb, ← Finset.sum_filter]
    have hfilt : N_same.filter (fun v => v ∈ sameBack u) = sameBack u := by
      ext v; simp [N_same, sameBack]; tauto
    rw [hfilt, ← Finset.mul_sum, hc_sum u]
  let w : Sym2 V → ℕ := fun e => (2 + d e).toNat
  let fInt : V → ℤ := fun v =>
    targetOddColor (decide (v ∈ S)) (2 * (G.degree v : ℤ) + (h v : ℤ) + 2 * k v)
  let f : V → ℕ := fun v => (fInt v).toNat
  have hpos_fInt : ∀ v, 1 ≤ fInt v ∧ fInt v % 2 = 1 := by
    intro v
    have hkv := hkb v (e v).isLt
    have h1 := hsameBack_le v
    have h2 := hdeg_le v
    have h3 := hdeg_split v
    have hev : (2 * (G.degree v : ℤ) + (h v : ℤ) + 2 * k v) % 2 = 0 := by
      rcases hh v with ⟨r, hr⟩; omega
    have hprops := targetOddColor_props (decide (v ∈ S))
      (2 * (G.degree v : ℤ) + (h v : ℤ) + 2 * k v) hev
    by_cases hvS : v ∈ S
    · have hge0 : 0 ≤ 2 * (G.degree v : ℤ) + (h v : ℤ) + 2 * k v := by omega
      have hp := hprops.2.1 (by simp [hvS])
      have hge1 : 1 ≤ fInt v := hp.2 hge0
      have hmod4 : fInt v % 4 = 1 := hp.1
      exact ⟨hge1, by omega⟩
    · have hdegpos : 1 ≤ G.degree v := by
        by_contra hlt
        have h0 : G.degree v = 0 := by omega
        exact hvS (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩))
      have hge2 : 2 ≤ 2 * (G.degree v : ℤ) + (h v : ℤ) + 2 * k v := by omega
      have hp := hprops.2.2 (by simp [hvS])
      have hge3 : 3 ≤ fInt v := hp.2 hge2
      have hmod4 : fInt v % 4 = 3 := hp.1
      exact ⟨by omega, by omega⟩
  refine ⟨w, f, ?_, ?_, ?_, ?_⟩
  · intro e
    have hb := hd_bdd e
    simp only [w]; omega
  · intro v
    obtain ⟨hge, hmod⟩ := hpos_fInt v
    refine ⟨(f v) / 2, ?_⟩
    simp only [f]; omega
  · intro u v hadj heq
    have hf1 := (hpos_fInt u).1
    have hf2 := (hpos_fInt v).1
    have hIntEq : fInt u = fInt v := by simp only [f] at heq; omega
    by_cases hsame : u ∈ S ↔ v ∈ S
    · exact hkprop u v (e u).isLt (e v).isLt hadj hsame hIntEq
    · have hevu : (2 * (G.degree u : ℤ) + (h u : ℤ) + 2 * k u) % 2 = 0 := by
        rcases hh u with ⟨r, hr⟩; omega
      have hevv : (2 * (G.degree v : ℤ) + (h v : ℤ) + 2 * k v) % 2 = 0 := by
        rcases hh v with ⟨r, hr⟩; omega
      have hpu := targetOddColor_props (decide (u ∈ S)) _ hevu
      have hpv := targetOddColor_props (decide (v ∈ S)) _ hevv
      by_cases huS : u ∈ S
      · have hvS : v ∉ S := fun h => hsame (iff_of_true huS h)
        have h1 : fInt u % 4 = 1 := (hpu.2.1 (by simp [huS])).1
        have h2 : fInt v % 4 = 3 := (hpv.2.2 (by simp [hvS])).1
        omega
      · have hvS : v ∈ S := by tauto
        have h1 : fInt u % 4 = 3 := (hpu.2.2 (by simp [huS])).1
        have h2 : fInt v % 4 = 1 := (hpv.2.1 (by simp [hvS])).1
        omega
  · intro v
    have hwd : (weightedDegree G w v : ℤ) = 2 * (G.degree v : ℤ) + 2 * k v := by
      rw [int_weightedDegree_of_delta G d (fun a b _ => hd_bdd s(a, b)) v, hsum_d v]
    have hev : (2 * (G.degree v : ℤ) + (h v : ℤ) + 2 * k v) % 2 = 0 := by
      rcases hh v with ⟨r, hr⟩; omega
    have hpm := (targetOddColor_props (decide (v ∈ S))
      (2 * (G.degree v : ℤ) + (h v : ℤ) + 2 * k v) hev).1
    have hfge := (hpos_fInt v).1
    refine ⟨fInt v - (2 * (G.degree v : ℤ) + (h v : ℤ) + 2 * k v), hpm, ?_⟩
    have hfcast : (f v : ℤ) = fInt v := by simp only [f]; omega
    rw [hwd, hfcast]; ring

/-- Subset wrapper for Lemma 3: apply Lemma 3 to the induced subgraph on `B : Finset V`,
returning a weighting `w₁ : Sym2 V → ℕ` and odd proper coloring `f : V → ℕ`. -/
private lemma lemma3_subset
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) (h : V → ℕ) (hh : ∀ v ∈ B, Even (h v)) :
    ∃ (w₁ : Sym2 V → ℕ) (f : V → ℕ),
      (∀ e, 1 ≤ w₁ e ∧ w₁ e ≤ 3) ∧
      (∀ v ∈ B, Odd (f v)) ∧
      (∀ u ∈ B, ∀ v ∈ B, G.Adj u v → f u ≠ f v) ∧
      (∀ v ∈ B, ∃ α : ℤ, (α = 1 ∨ α = -1) ∧
        ((∑ u ∈ G.neighborFinset v ∩ B, w₁ s(v, u) : ℕ) : ℤ) + (h v : ℤ) + α = (f v : ℤ)) := by
  classical
  let H : SimpleGraph {x // x ∈ B} := G.induce (B : Set V)
  obtain ⟨wH, fH, hwH, hfH_odd, hfH_prop, hfH_eq⟩ :=
    lemma3_graph H (fun x => h x.1) (fun x => hh x.1 x.2)
  let wfun : V → V → ℕ := fun u v =>
    if hu : u ∈ B then if hv : v ∈ B then wH s(⟨u, hu⟩, ⟨v, hv⟩) else 2 else 2
  have hwfun_symm : ∀ u v, wfun u v = wfun v u := by
    intro u v
    by_cases hu : u ∈ B <;> by_cases hv : v ∈ B <;> simp [wfun, hu, hv, Sym2.eq_swap]
  let w₁ : Sym2 V → ℕ := Sym2.lift ⟨wfun, hwfun_symm⟩
  let f : V → ℕ := fun v => if hv : v ∈ B then fH ⟨v, hv⟩ else 1
  refine ⟨w₁, f, ?_, ?_, ?_, ?_⟩
  · intro e
    induction e using Sym2.ind with
    | _ u v =>
      change 1 ≤ wfun u v ∧ wfun u v ≤ 3
      by_cases hu : u ∈ B <;> by_cases hv : v ∈ B
      · simp only [wfun, hu, hv, ↓reduceDIte]; exact hwH _
      · simp [wfun, hu, hv]
      · simp [wfun, hu]
      · simp [wfun, hu]
  · intro v hv
    simp only [f, hv, ↓reduceDIte]; exact hfH_odd ⟨v, hv⟩
  · intro u hu v hv hadj
    simp only [f, hu, hv, ↓reduceDIte]
    exact hfH_prop ⟨u, hu⟩ ⟨v, hv⟩ hadj
  · intro v hv
    obtain ⟨α, hα, heq⟩ := hfH_eq ⟨v, hv⟩
    refine ⟨α, hα, ?_⟩
    have hsum_eq : ∑ u ∈ G.neighborFinset v ∩ B, w₁ s(v, u) = weightedDegree H wH ⟨v, hv⟩ := by
      rw [weightedDegree_eq_sum_neighborFinset]
      refine Finset.sum_bij (fun u hu => ⟨u, (Finset.mem_inter.mp hu).2⟩) ?_ ?_ ?_ ?_
      · intro u hu
        rw [Finset.mem_inter, G.mem_neighborFinset] at hu
        exact (H.mem_neighborFinset ⟨v, hv⟩ ⟨u, hu.2⟩).mpr hu.1
      · intro u₁ _ u₂ _ h; exact congrArg Subtype.val h
      · intro b hb
        rw [H.mem_neighborFinset] at hb
        exact ⟨b.1, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v b.1).mpr hb, b.2⟩, rfl⟩
      · intro u hu
        have huB := (Finset.mem_inter.mp hu).2
        change wfun v u = _
        simp [wfun, hv, huB]
    rw [hsum_eq]
    simp only [f, hv, ↓reduceDIte]
    exact heq

/-! ### Section 3: R-B Partitions, T-Joins, and Generalized Lemma 5 -/

private def AdjIn (G : SimpleGraph V) (S : Finset V) (u v : V) : Prop :=
  u ∈ S ∧ v ∈ S ∧ G.Adj u v

private def IsConnOn (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, Relation.ReflTransGen (AdjIn G S) u v

private def BipAdj (G : SimpleGraph V) (R B : Finset V) (u v : V) : Prop :=
  G.Adj u v ∧ ((u ∈ R ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ R))

private def IsRBPart (G : SimpleGraph V) (R B : Finset V) : Prop :=
  Disjoint R B ∧
  (∀ u ∈ R, ∀ v ∈ R, ¬ G.Adj u v) ∧
  (∀ u ∈ R ∪ B, ∀ v ∈ R ∪ B, Relation.ReflTransGen (BipAdj G R B) u v)

private def IsGoodRBPart (G : SimpleGraph V) (R B : Finset V) : Prop :=
  IsRBPart G R B ∧ Even B.card

omit [Fintype V] [DecidableEq V] in
private lemma bipAdj_symm (G : SimpleGraph V) (R B : Finset V) {u v : V}
    (h : BipAdj G R B u v) : BipAdj G R B v u := by
  refine ⟨(G.adj_comm u v).mp h.1, ?_⟩
  rcases h.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr ⟨h2, h1⟩
  · exact Or.inl ⟨h2, h1⟩

omit [Fintype V] [DecidableEq V] in
private lemma bipAdj_ne (G : SimpleGraph V) (R B : Finset V) {u v : V}
    (h : BipAdj G R B u v) : u ≠ v :=
  G.ne_of_adj h.1

private lemma card_symmDiff_mod_two {α : Type*} [DecidableEq α] (A B : Finset α) :
    (symmDiff A B).card % 2 = (A.card + B.card) % 2 := by
  have hdisj : Disjoint (A \ B) (B \ A) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  have hsd : symmDiff A B = (A \ B) ∪ (B \ A) := Finset.symmDiff_def A B
  have h1 := Finset.card_sdiff_add_card_inter A B
  have h2 := Finset.card_sdiff_add_card_inter B A
  have hinter : (A ∩ B).card = (B ∩ A).card := by rw [Finset.inter_comm]
  rw [hsd, Finset.card_union_of_disjoint hdisj]
  omega

/-- Undirected edge set of a walk `L`. -/
private def walkEdges {α : Type*} [DecidableEq α] : List α → Finset (Sym2 α)
  | [] => ∅
  | [_] => ∅
  | a :: b :: t => insert s(a, b) (walkEdges (b :: t))

private lemma mem_walkEdges_imp {α : Type*} [DecidableEq α] {r : α → α → Prop} :
    ∀ {L : List α}, IsWalk r L → ∀ {e}, e ∈ walkEdges L →
      ∃ u v, e = s(u, v) ∧ r u v ∧ u ∈ L ∧ v ∈ L
  | [], _, _, he => by simp [walkEdges] at he
  | [_], _, _, he => by simp [walkEdges] at he
  | a :: b :: t, hW, e, he => by
    simp only [walkEdges, Finset.mem_insert] at he
    rcases he with rfl | he
    · exact ⟨a, b, rfl, hW.1, List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
    · obtain ⟨u, v, rfl, hruv, hu, hv⟩ := mem_walkEdges_imp hW.2 he
      exact ⟨u, v, rfl, hruv, List.mem_cons_of_mem _ hu, List.mem_cons_of_mem _ hv⟩

private lemma mem_walkEdges_mem_list {α : Type*} [DecidableEq α] :
    ∀ {L : List α} {e : Sym2 α} {x : α}, e ∈ walkEdges L → x ∈ e → x ∈ L
  | [], _, _, he, _ => by simp [walkEdges] at he
  | [_], _, _, he, _ => by simp [walkEdges] at he
  | a :: b :: t, e, x, he, hxe => by
    simp only [walkEdges, Finset.mem_insert] at he
    rcases he with rfl | he
    · rcases Sym2.mem_iff.mp hxe with rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_walkEdges_mem_list he hxe)

private lemma walkEdges_inc_card {α : Type*} [DecidableEq α] :
    ∀ {L : List α} {a b : α}, L.Nodup → L.head? = some a → L.getLast? = some b →
      a ≠ b → ∀ x : α,
        ((walkEdges L).filter (x ∈ ·)).card =
          if x ∉ L then 0 else if x = a ∨ x = b then 1 else 2
  | [], _, _, _, hH, _, _, _ => by simp at hH
  | [u], a, b, _, hH, hL, hab, _ => by
    simp only [List.head?_cons, Option.some.injEq] at hH
    simp only [List.getLast?_singleton, Option.some.injEq] at hL
    exact absurd (hH.symm.trans hL) hab
  | u :: v :: t, a, b, hnd, hH, hL, hab, x => by
    simp only [List.head?_cons, Option.some.injEq] at hH
    subst hH
    rw [List.nodup_cons] at hnd
    have huv : u ≠ v := fun h => hnd.1 (h ▸ List.mem_cons_self)
    have hnotmem : s(u, v) ∉ walkEdges (v :: t) := fun hm =>
      hnd.1 (mem_walkEdges_mem_list hm (Sym2.mem_mk_left u v))
    have hL' : (v :: t).getLast? = some b := by simpa [List.getLast?_cons_cons] using hL
    have hfilt : ((walkEdges (u :: v :: t)).filter (x ∈ ·)).card =
        (if x ∈ s(u, v) then 1 else 0) + ((walkEdges (v :: t)).filter (x ∈ ·)).card := by
      simp only [walkEdges, Finset.filter_insert]
      by_cases hx : x ∈ s(u, v)
      · simp only [hx, ↓reduceIte]
        rw [Finset.card_insert_of_notMem (fun h => hnotmem (Finset.mem_filter.mp h).1)]
        omega
      · simp [hx]
    rw [hfilt]
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hL'
      subst hL'
      simp only [walkEdges, Finset.filter_empty, Finset.card_empty, add_zero, Sym2.mem_iff,
        List.mem_cons, List.not_mem_nil, or_false]
      by_cases hxu : x = u <;> by_cases hxv : x = v <;> simp [hxu, hxv]
    | cons w t' =>
      have hvb : v ≠ b := by
        intro heq; subst heq
        have hmem_last : v ∈ w :: t' := by
          have : (w :: t').getLast? = some v := by simpa [List.getLast?_cons_cons] using hL'
          exact List.mem_of_getLast? this
        exact (List.nodup_cons.mp hnd.2).1 hmem_last
      have hih := walkEdges_inc_card hnd.2 rfl hL' hvb x
      rw [hih]
      by_cases hxu : x = u
      · subst hxu
        have hxmem : x ∈ x :: v :: w :: t' := List.mem_cons_self
        have hxuv : x ∈ s(x, v) := Sym2.mem_mk_left x v
        simp only [hxuv, hnd.1, hxmem, not_true_eq_false, not_false_eq_true, true_or, ↓reduceIte,
          add_zero]
      · by_cases hxv : x = v
        · subst hxv
          have hxmem1 : x ∈ x :: w :: t' := List.mem_cons_self
          have hxmem2 : x ∈ u :: x :: w :: t' := List.mem_cons_of_mem _ hxmem1
          have hxuv : x ∈ s(u, x) := Sym2.mem_mk_right u x
          simp only [hxuv, hxmem1, hxmem2, not_true_eq_false, hxu, hvb, true_or, or_self,
            ↓reduceIte]
        · have hxuv : x ∉ s(u, v) := by simp [Sym2.mem_iff, hxu, hxv]
          have hmemiff : x ∈ u :: v :: w :: t' ↔ x ∈ v :: w :: t' := by simp [hxu]
          by_cases hxm : x ∈ v :: w :: t'
          · have hxm2 : x ∈ u :: v :: w :: t' := hmemiff.mpr hxm
            by_cases hxb : x = b
            · subst hxb
              simp only [hxuv, hxm, hxm2, not_true_eq_false, or_true, ↓reduceIte, zero_add]
            · simp only [hxuv, hxm, hxm2, not_true_eq_false, hxu, hxv, hxb, or_self, ↓reduceIte,
                zero_add]
          · have hxm2 : x ∉ u :: v :: w :: t' := fun h => hxm (hmemiff.mp h)
            simp only [hxuv, hxm, hxm2, not_false_eq_true, ↓reduceIte, add_zero]

omit [Fintype V] in
/-- Existence of a T-join in a connected bipartite graph `G(R, B)` for any even-sized `Q ⊆ R ∪ B`. -/
private lemma exists_tjoin (G : SimpleGraph V) [DecidableRel G.Adj]
    (R B : Finset V) (hRB : IsRBPart G R B)
    (Q : Finset V) (hQsub : Q ⊆ R ∪ B) (hQeven : Even Q.card) :
    ∃ F : Finset (Sym2 V),
      (∀ e ∈ F, ∃ u v, e = s(u, v) ∧ BipAdj G R B u v) ∧
      (∀ x ∈ R ∪ B, (F.filter (x ∈ ·)).card % 2 = if x ∈ Q then 1 else 0) := by
  induction hn : Q.card using Nat.strong_induction_on generalizing Q with
  | h n ih =>
    by_cases hQ : Q = ∅
    · subst hQ; exact ⟨∅, by simp, by simp⟩
    · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hQ
      have hcard2 : 2 ≤ Q.card := by
        rcases hQeven with ⟨k, hk⟩
        have hpos : 0 < Q.card := Finset.card_pos.mpr ⟨a, ha⟩
        omega
      have hne2 : (Q.erase a).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem ha]; omega
      obtain ⟨b, hb⟩ := hne2
      have hab : a ≠ b := (Finset.ne_of_mem_erase hb).symm
      have hbQ : b ∈ Q := Finset.mem_of_mem_erase hb
      set Q' := (Q.erase a).erase b
      have hcard' : Q'.card = Q.card - 2 := by
        rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]; omega
      have hev' : Even Q'.card := by
        rcases hQeven with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
      have hsub' : Q' ⊆ R ∪ B :=
        Finset.Subset.trans (Finset.erase_subset _ _)
          (Finset.Subset.trans (Finset.erase_subset _ _) hQsub)
      obtain ⟨F₀, hF₀_edge, hF₀_deg⟩ := ih Q'.card (by omega) Q' hsub' hev' rfl
      have hreach := hRB.2.2 a (hQsub ha) b (hQsub hbQ)
      obtain ⟨L, hnd, hW, hH, hL⟩ := exists_nodup_walk_of_reflTransGen hreach
      let F := symmDiff F₀ (walkEdges L)
      refine ⟨F, ?_, ?_⟩
      · intro e he
        rcases Finset.mem_symmDiff.mp he with ⟨he0, _⟩ | ⟨heL, _⟩
        · exact hF₀_edge e he0
        · obtain ⟨u, v, rfl, hbuv, _, _⟩ := mem_walkEdges_imp hW heL
          exact ⟨u, v, rfl, hbuv⟩
      · intro x hx
        have hfilt : F.filter (x ∈ ·) =
            symmDiff (F₀.filter (x ∈ ·)) ((walkEdges L).filter (x ∈ ·)) := by
          ext e
          simp only [F, Finset.mem_filter, Finset.mem_symmDiff]
          tauto
        rw [hfilt, card_symmDiff_mod_two]
        have hd0 := hF₀_deg x hx
        have hdL := walkEdges_inc_card hnd hH hL hab x
        have hmemQ' : x ∈ Q' ↔ x ∈ Q ∧ x ≠ a ∧ x ≠ b := by
          simp only [Q', Finset.mem_erase]; tauto
        have haL : a ∈ L := List.mem_of_head? hH
        have hbL : b ∈ L := List.mem_of_getLast? hL
        by_cases hxa : x = a
        · have hxQ : x ∈ Q := hxa ▸ ha
          have hnotQ' : x ∉ Q' := by rw [hmemQ']; intro h; exact h.2.1 hxa
          simp only [hnotQ', ↓reduceIte] at hd0
          simp only [hxQ, ↓reduceIte]
          have hdL' : ((walkEdges L).filter (x ∈ ·)).card = 1 := by
            rw [hdL]; simp only [hxa, haL, not_true_eq_false, true_or, ↓reduceIte]
          omega
        · by_cases hxb : x = b
          · have hxQ : x ∈ Q := hxb ▸ hbQ
            have hnotQ' : x ∉ Q' := by rw [hmemQ']; intro h; exact h.2.2 hxb
            simp only [hnotQ', ↓reduceIte] at hd0
            simp only [hxQ, ↓reduceIte]
            have hdL' : ((walkEdges L).filter (x ∈ ·)).card = 1 := by
              rw [hdL]; simp only [hxb, hbL, not_true_eq_false, or_true, ↓reduceIte]
            omega
          · have hiff : x ∈ Q' ↔ x ∈ Q := by simp [hmemQ', hxa, hxb]
            have hmodL : ((walkEdges L).filter (x ∈ ·)).card % 2 = 0 := by
              rw [hdL]
              by_cases hxL : x ∈ L <;> simp [hxL, hxa, hxb]
            simp only [hiff] at hd0
            omega

/-- Prescribed-element variants of `exists_pm1_sum`. -/
private lemma exists_pm1_sum_prescribe_even {α : Type*} [DecidableEq α] (S : Finset α)
    (a : α) (ha : a ∈ S) (hev : Even S.card) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    ∃ g : α → ℤ, (∀ x ∈ S, g x = 1 ∨ g x = -1) ∧ g a = s ∧ ∑ x ∈ S, g x = 0 := by
  have hodd : Odd (S.erase a).card := by
    rw [Finset.card_erase_of_mem ha]
    rcases hev with ⟨k, hk⟩
    have hpos : 0 < S.card := Finset.card_pos.mpr ⟨a, ha⟩
    exact ⟨k - 1, by omega⟩
  have hneg : -s = 1 ∨ -s = -1 := by rcases hs with rfl | rfl <;> omega
  obtain ⟨g₀, hg₀, hsum⟩ := exists_pm1_sum (S.erase a) (-s) (Or.inr ⟨hneg, hodd⟩)
  refine ⟨fun x => if x = a then s else g₀ x, ?_, by simp, ?_⟩
  · intro x hx
    by_cases hxa : x = a
    · simp [hxa, hs]
    · simp only [hxa, ↓reduceIte]
      exact hg₀ x (Finset.mem_erase.mpr ⟨hxa, hx⟩)
  · rw [← Finset.insert_erase ha, Finset.sum_insert (Finset.notMem_erase a S)]
    simp only [↓reduceIte]
    have hrest : ∑ x ∈ S.erase a, (if x = a then s else g₀ x) = ∑ x ∈ S.erase a, g₀ x :=
      Finset.sum_congr rfl fun x hx => by simp [Finset.ne_of_mem_erase hx]
    rw [hrest, hsum]; ring

private lemma exists_pm1_sum_prescribe_odd {α : Type*} [DecidableEq α] (S : Finset α)
    (a : α) (ha : a ∈ S) (hodd : Odd S.card) (t : ℤ) (ht : t = 1 ∨ t = -1) :
    ∃ g : α → ℤ, (∀ x ∈ S, g x = 1 ∨ g x = -1) ∧ g a = t ∧ ∑ x ∈ S, g x = t := by
  have hev : Even (S.erase a).card := by
    rw [Finset.card_erase_of_mem ha]
    rcases hodd with ⟨k, hk⟩
    exact ⟨k, by omega⟩
  obtain ⟨g₀, hg₀, hsum⟩ := exists_pm1_sum (S.erase a) 0 (Or.inl ⟨rfl, hev⟩)
  refine ⟨fun x => if x = a then t else g₀ x, ?_, by simp, ?_⟩
  · intro x hx
    by_cases hxa : x = a
    · simp [hxa, ht]
    · simp only [hxa, ↓reduceIte]
      exact hg₀ x (Finset.mem_erase.mpr ⟨hxa, hx⟩)
  · rw [← Finset.insert_erase ha, Finset.sum_insert (Finset.notMem_erase a S)]
    simp only [↓reduceIte]
    have hrest : ∑ x ∈ S.erase a, (if x = a then t else g₀ x) = ∑ x ∈ S.erase a, g₀ x :=
      Finset.sum_congr rfl fun x hx => by simp [Finset.ne_of_mem_erase hx]
    rw [hrest, hsum, add_zero]

private lemma exists_pm1_sum_prescribe_pair {α : Type*} [DecidableEq α] (S : Finset α)
    (a b : α) (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) (hodd : Odd S.card)
    (t : ℤ) (ht : t = 1 ∨ t = -1) :
    ∃ g : α → ℤ, (∀ x ∈ S, g x = 1 ∨ g x = -1) ∧ g a = 1 ∧ g b = -1 ∧ ∑ x ∈ S, g x = t := by
  have hb' : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
  set S' := (S.erase a).erase b
  have hodd' : Odd S'.card := by
    rw [Finset.card_erase_of_mem hb', Finset.card_erase_of_mem ha]
    rcases hodd with ⟨k, hk⟩
    have h2 : 2 ≤ S.card := by
      have : ({a, b} : Finset α) ⊆ S := by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
      have hle := Finset.card_le_card this
      rw [Finset.card_pair hab] at hle; exact hle
    exact ⟨k - 1, by omega⟩
  obtain ⟨g₀, hg₀, hsum⟩ := exists_pm1_sum S' t (Or.inr ⟨ht, hodd'⟩)
  refine ⟨fun x => if x = a then 1 else if x = b then -1 else g₀ x, ?_, by simp, by simp [hab.symm], ?_⟩
  · intro x hx
    by_cases hxa : x = a
    · simp [hxa]
    · by_cases hxb : x = b
      · simp [hxb, hab.symm]
      · simp only [hxa, hxb, ↓reduceIte]
        exact hg₀ x (Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, hx⟩⟩)
  · have hSeq : S = insert a (insert b S') := by
      rw [Finset.insert_erase hb', Finset.insert_erase ha]
    have ha' : a ∉ insert b S' := by simp [S', hab]
    have hb'' : b ∉ S' := Finset.notMem_erase b _
    rw [hSeq, Finset.sum_insert ha', Finset.sum_insert hb'']
    simp only [↓reduceIte, hab.symm]
    have hrest : ∑ x ∈ S', (if x = a then (1 : ℤ) else if x = b then -1 else g₀ x) = ∑ x ∈ S', g₀ x := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hxb : x ≠ b := Finset.ne_of_mem_erase hx
      have hxa : x ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
      simp [hxa, hxb]
    rw [hrest, hsum]; ring

/-- Lift a per-`B`-vertex choice `g : V → V → ℤ` to a symmetric edge-delta on `E(R, B)`. -/
private def bipDelta (R B : Finset V) (hdisj : Disjoint R B) (g : V → V → ℤ) : Sym2 V → ℤ :=
  Sym2.lift ⟨fun u v =>
      if u ∈ B ∧ v ∈ R then g u v
      else if v ∈ B ∧ u ∈ R then g v u
      else 0, by
    intro u v
    by_cases h1 : u ∈ B ∧ v ∈ R
    · have h2 : ¬(v ∈ B ∧ u ∈ R) := fun h => (Finset.disjoint_left.mp hdisj) h.2 h1.1
      simp [h1, h2]
    · by_cases h2 : v ∈ B ∧ u ∈ R
      · simp [h1, h2]
      · simp [h1, h2]⟩

omit [Fintype V] in
private lemma bipDelta_BR (R B : Finset V) (hdisj : Disjoint R B) (g : V → V → ℤ)
    {v u : V} (hv : v ∈ B) (hu : u ∈ R) :
    bipDelta R B hdisj g s(v, u) = g v u := by
  change (if v ∈ B ∧ u ∈ R then g v u else if u ∈ B ∧ v ∈ R then g u v else 0) = g v u
  simp [hv, hu]

omit [Fintype V] in
private lemma bipDelta_RB (R B : Finset V) (hdisj : Disjoint R B) (g : V → V → ℤ)
    {u v : V} (hu : u ∈ R) (hv : v ∈ B) :
    bipDelta R B hdisj g s(u, v) = g v u := by
  rw [Sym2.eq_swap]; exact bipDelta_BR R B hdisj g hv hu

omit [Fintype V] in
private lemma bipDelta_bdd (R B : Finset V) (hdisj : Disjoint R B) (g : V → V → ℤ)
    (hg : ∀ v ∈ B, ∀ u ∈ R, -1 ≤ g v u ∧ g v u ≤ 1) (e : Sym2 V) :
    -1 ≤ bipDelta R B hdisj g e ∧ bipDelta R B hdisj g e ≤ 1 := by
  induction e using Sym2.ind with
  | _ a b =>
    by_cases h1 : a ∈ B ∧ b ∈ R
    · rw [bipDelta_BR R B hdisj g h1.1 h1.2]; exact hg a h1.1 b h1.2
    · by_cases h2 : b ∈ B ∧ a ∈ R
      · rw [bipDelta_RB R B hdisj g h2.2 h2.1]; exact hg b h2.1 a h2.2
      · change -1 ≤ (if a ∈ B ∧ b ∈ R then g a b else if b ∈ B ∧ a ∈ R then g b a else 0) ∧
              (if a ∈ B ∧ b ∈ R then g a b else if b ∈ B ∧ a ∈ R then g b a else 0) ≤ 1
        simp [h1, h2]

/-- Neighbors of `v ∈ B` in `R` incident to edges of `F`. -/
private def tjoinNeighbors (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V)
    (F : Finset (Sym2 V)) (v : V) : Finset V :=
  (G.neighborFinset v ∩ R).filter (fun u => s(v, u) ∈ F)

private lemma card_tjoinNeighbors_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (R B : Finset V) (hdisj : Disjoint R B) (F : Finset (Sym2 V))
    (hF : ∀ e ∈ F, ∃ u v, e = s(u, v) ∧ BipAdj G R B u v) {v : V} (hv : v ∈ B) :
    (tjoinNeighbors G R F v).card = (F.filter (v ∈ ·)).card := by
  refine Finset.card_bij (fun u _ => s(v, u)) ?_ ?_ ?_
  · intro u hu
    simp only [tjoinNeighbors, Finset.mem_filter] at hu
    exact Finset.mem_filter.mpr ⟨hu.2, Sym2.mem_mk_left v u⟩
  · intro u₁ _ u₂ _ heq
    have h := Sym2.eq_iff.mp heq
    rcases h with ⟨_, h2⟩ | ⟨h1, h2⟩
    · exact h2
    · exact h2.trans h1
  · intro e he
    simp only [Finset.mem_filter] at he
    obtain ⟨a, b, rfl, hab⟩ := hF e he.1
    rcases Sym2.mem_iff.mp he.2 with h1 | h1
    · subst h1
      have hbR : b ∈ R := by
        rcases hab.2 with ⟨haR, _⟩ | ⟨_, hbR⟩
        · exact absurd haR (Finset.disjoint_right.mp hdisj hv)
        · exact hbR
      refine ⟨b, ?_, rfl⟩
      simp only [tjoinNeighbors, Finset.mem_filter, Finset.mem_inter, G.mem_neighborFinset]
      exact ⟨⟨hab.1, hbR⟩, he.1⟩
    · subst h1
      have haR : a ∈ R := by
        rcases hab.2 with ⟨haR, _⟩ | ⟨_, hbR⟩
        · exact haR
        · exact absurd hbR (Finset.disjoint_right.mp hdisj hv)
      refine ⟨a, ?_, Sym2.eq_swap⟩
      simp only [tjoinNeighbors, Finset.mem_filter, Finset.mem_inter, G.mem_neighborFinset]
      exact ⟨⟨(G.adj_comm a v).mp hab.1, haR⟩, Sym2.eq_swap ▸ he.1⟩

private lemma bipDelta_parity_at_R (G : SimpleGraph V) [DecidableRel G.Adj]
    (R B : Finset V) (hdisj : Disjoint R B) (F : Finset (Sym2 V))
    (hF : ∀ e ∈ F, ∃ u v, e = s(u, v) ∧ BipAdj G R B u v)
    (g : V → V → ℤ)
    (hg_in : ∀ v ∈ B, ∀ u ∈ tjoinNeighbors G R F v, g v u = 1 ∨ g v u = -1)
    (hg_out : ∀ v ∈ B, ∀ u ∉ tjoinNeighbors G R F v, g v u = 0)
    {u : V} (hu : u ∈ R) :
    (∑ v ∈ G.neighborFinset u ∩ B, (2 + bipDelta R B hdisj g s(u, v))) % 2 =
      ((F.filter (u ∈ ·)).card : ℤ) % 2 := by
  have hmod : ∀ (s : Finset V) (φ ψ : V → ℤ),
      (∀ x ∈ s, φ x % 2 = ψ x % 2) → (∑ x ∈ s, φ x) % 2 = (∑ x ∈ s, ψ x) % 2 := by
    intro s φ ψ hfg
    induction s using Finset.induction with
    | empty => simp
    | @insert x t hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx]
      have h1 := hfg x (Finset.mem_insert_self _ _)
      have h2 := ih (fun y hy => hfg y (Finset.mem_insert_of_mem hy))
      omega
  have hstep := hmod (G.neighborFinset u ∩ B)
    (fun v => 2 + bipDelta R B hdisj g s(u, v))
    (fun v => if s(u, v) ∈ F then (1 : ℤ) else 0)
    (fun v hv => by
      have hvB : v ∈ B := (Finset.mem_inter.mp hv).2
      have hadj : G.Adj u v := (G.mem_neighborFinset u v).mp (Finset.mem_inter.mp hv).1
      rw [bipDelta_RB R B hdisj g hu hvB]
      by_cases hmem : s(u, v) ∈ F
      · have humem : u ∈ tjoinNeighbors G R F v := by
          simp only [tjoinNeighbors, Finset.mem_filter, Finset.mem_inter, G.mem_neighborFinset]
          exact ⟨⟨(G.adj_comm u v).mp hadj, hu⟩, by rwa [Sym2.eq_swap]⟩
        rcases hg_in v hvB u humem with h1 | h1 <;> simp [hmem, h1]
      · have hunot : u ∉ tjoinNeighbors G R F v := by
          simp only [tjoinNeighbors, Finset.mem_filter]
          intro h; exact hmem (Sym2.eq_swap ▸ h.2)
        rw [hg_out v hvB u hunot]
        simp [hmem])
  rw [hstep]
  have hcard_eq : ((G.neighborFinset u ∩ B).filter (fun v => s(u, v) ∈ F)).card =
      (F.filter (u ∈ ·)).card := by
    refine Finset.card_bij (fun v _ => s(u, v)) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter] at hv
      exact Finset.mem_filter.mpr ⟨hv.2, Sym2.mem_mk_left u v⟩
    · intro v₁ _ v₂ _ heq
      rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, h2⟩
      · exact h2
      · exact h2.trans h1
    · intro e he
      simp only [Finset.mem_filter] at he
      obtain ⟨a, b, rfl, hab⟩ := hF e he.1
      rcases Sym2.mem_iff.mp he.2 with h1 | h1
      · subst h1
        have hbB : b ∈ B := by
          rcases hab.2 with ⟨_, hbB⟩ | ⟨haB, _⟩
          · exact hbB
          · exact absurd haB (Finset.disjoint_left.mp hdisj hu)
        refine ⟨b, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_inter, G.mem_neighborFinset]
        exact ⟨⟨hab.1, hbB⟩, he.1⟩
      · subst h1
        have haB : a ∈ B := by
          rcases hab.2 with ⟨_, hbB⟩ | ⟨haB, _⟩
          · exact absurd hbB (Finset.disjoint_left.mp hdisj hu)
          · exact haB
        refine ⟨a, ?_, Sym2.eq_swap⟩
        simp only [Finset.mem_filter, Finset.mem_inter, G.mem_neighborFinset]
        exact ⟨⟨(G.adj_comm a u).mp hab.1, haB⟩, Sym2.eq_swap ▸ he.1⟩
  have hsum_card : ∑ v ∈ G.neighborFinset u ∩ B, (if s(u, v) ∈ F then (1 : ℤ) else 0) =
      (((G.neighborFinset u ∩ B).filter (fun v => s(u, v) ∈ F)).card : ℤ) := by
    rw [Finset.card_filter]; push_cast; rfl
  rw [hsum_card, hcard_eq]

/-- Generalized Lemma 5: Given an R-B-partition `(R, B)`, targets `α(v) ∈ {-1, 0, 1}` on `B`,
and `R_odd ⊆ R` with `|R_odd| + |{v ∈ B | α v ≠ 0}|` even, construct `δ : Sym2 V → ℤ`
in `{-1, 0, 1}` achieving exact sums `α(v)` on `B` and prescribed parities on `R`. -/
private lemma lemma5_bipartite (G : SimpleGraph V) [DecidableRel G.Adj]
    (R B : Finset V) (hRB : IsRBPart G R B)
    (α : V → ℤ) (hα : ∀ v ∈ B, α v = -1 ∨ α v = 0 ∨ α v = 1)
    (R_odd : Finset V) (hRodd : R_odd ⊆ R)
    (hpar : Even (R_odd.card + (B.filter (fun v => α v ≠ 0)).card)) :
    ∃ δ : Sym2 V → ℤ,
      (∀ e, -1 ≤ δ e ∧ δ e ≤ 1) ∧
      (∀ v ∈ B, ∑ u ∈ G.neighborFinset v ∩ R, δ s(v, u) = α v) ∧
      (∀ u ∈ R, (∑ v ∈ G.neighborFinset u ∩ B, (2 + δ s(u, v))) % 2 =
        if u ∈ R_odd then 1 else 0) := by
  let B_odd := B.filter (fun v => α v ≠ 0)
  let Q := R_odd ∪ B_odd
  have hdisjRB : Disjoint R_odd B_odd :=
    Disjoint.mono hRodd (Finset.filter_subset _ B) hRB.1
  have hQeven : Even Q.card := by
    rw [Finset.card_union_of_disjoint hdisjRB]; exact hpar
  have hQsub : Q ⊆ R ∪ B :=
    Finset.union_subset_union hRodd (Finset.filter_subset _ B)
  obtain ⟨F, hF_edge, hF_deg⟩ := exists_tjoin G R B hRB Q hQsub hQeven
  have hchoose : ∀ v ∈ B, ∃ gv : V → ℤ,
      (∀ u ∈ tjoinNeighbors G R F v, gv u = 1 ∨ gv u = -1) ∧
      (∀ u ∉ tjoinNeighbors G R F v, gv u = 0) ∧
      ∑ u ∈ tjoinNeighbors G R F v, gv u = α v := by
    intro v hv
    have hcard := card_tjoinNeighbors_eq G R B hRB.1 F hF_edge hv
    have hdeg := hF_deg v (Finset.mem_union_right R hv)
    have hmemQ : v ∈ Q ↔ α v ≠ 0 := by
      have hvnotR : v ∉ R_odd := fun h => (Finset.disjoint_left.mp hRB.1) (hRodd h) hv
      simp [Q, B_odd, hvnotR, hv]
    rw [← hcard] at hdeg
    have ht : (α v = 0 ∧ Even (tjoinNeighbors G R F v).card) ∨
        ((α v = 1 ∨ α v = -1) ∧ Odd (tjoinNeighbors G R F v).card) := by
      rcases hα v hv with h | h | h
      · right; refine ⟨Or.inr h, ?_⟩
        have h1 : v ∈ Q := hmemQ.mpr (by omega)
        simp only [h1, ↓reduceIte] at hdeg
        exact Nat.odd_iff.mpr hdeg
      · left; refine ⟨h, ?_⟩
        have h0 : v ∉ Q := by rw [hmemQ]; omega
        simp only [h0, ↓reduceIte] at hdeg
        exact Nat.even_iff.mpr hdeg
      · right; refine ⟨Or.inl h, ?_⟩
        have h1 : v ∈ Q := hmemQ.mpr (by omega)
        simp only [h1, ↓reduceIte] at hdeg
        exact Nat.odd_iff.mpr hdeg
    obtain ⟨g₀, hg₀, hsum⟩ := exists_pm1_sum (tjoinNeighbors G R F v) (α v) ht
    refine ⟨fun u => if u ∈ tjoinNeighbors G R F v then g₀ u else 0,
      fun u hu => by simp [hu, hg₀ u hu],
      fun u hu => by simp [hu], ?_⟩
    calc ∑ u ∈ tjoinNeighbors G R F v, (if u ∈ tjoinNeighbors G R F v then g₀ u else 0)
        = ∑ u ∈ tjoinNeighbors G R F v, g₀ u := Finset.sum_congr rfl fun u hu => by simp [hu]
      _ = α v := hsum
  let g : V → V → ℤ := fun v =>
    if hv : v ∈ B then (hchoose v hv).choose else fun _ => 0
  have hg_spec : ∀ v (hv : v ∈ B),
      (∀ u ∈ tjoinNeighbors G R F v, g v u = 1 ∨ g v u = -1) ∧
      (∀ u ∉ tjoinNeighbors G R F v, g v u = 0) ∧
      ∑ u ∈ tjoinNeighbors G R F v, g v u = α v := by
    intro v hv
    simp only [g, hv, ↓reduceDIte]
    exact (hchoose v hv).choose_spec
  let δ := bipDelta R B hRB.1 g
  refine ⟨δ, ?_, ?_, ?_⟩
  · exact bipDelta_bdd R B hRB.1 g fun v hv u _ => by
      by_cases hm : u ∈ tjoinNeighbors G R F v
      · rcases (hg_spec v hv).1 u hm with h | h <;> omega
      · rw [(hg_spec v hv).2.1 u hm]; omega
  · intro v hv
    calc ∑ u ∈ G.neighborFinset v ∩ R, δ s(v, u)
        = ∑ u ∈ G.neighborFinset v ∩ R, g v u :=
          Finset.sum_congr rfl fun u hu => bipDelta_BR R B hRB.1 g hv (Finset.mem_inter.mp hu).2
      _ = ∑ u ∈ tjoinNeighbors G R F v, g v u := by
          symm
          exact Finset.sum_subset (Finset.filter_subset _ _)
            (fun u _ hu => (hg_spec v hv).2.1 u hu)
      _ = α v := (hg_spec v hv).2.2
  · intro u hu
    rw [bipDelta_parity_at_R G R B hRB.1 F hF_edge g
      (fun v hv => (hg_spec v hv).1) (fun v hv => (hg_spec v hv).2.1) hu]
    have hd := hF_deg u (Finset.mem_union_left B hu)
    have hmemQ : u ∈ Q ↔ u ∈ R_odd := by
      have hunotB : u ∉ B_odd := fun h =>
        (Finset.disjoint_left.mp hRB.1) hu (Finset.mem_filter.mp h).1
      simp [Q, hunotB]
    simp only [hmemQ] at hd
    by_cases h : u ∈ R_odd
    · simp only [h, ↓reduceIte] at hd ⊢; omega
    · simp only [h, ↓reduceIte] at hd ⊢; omega

/-- Helper for `lemma5_path_flip`: local sign-pair construction when flipping `S₁` by `P`
(with `u₀ ∉ P` and `P.card ∈ {0, 1, 2}`). -/
private lemma exists_pm1_pair_flip {α : Type*} [DecidableEq α]
    (S₁ P : Finset α) (u₀ : α) (hu₀ : u₀ ∉ P) (t₁ t₂ : ℤ)
    (hcase :
      (P.card = 0 ∧ t₁ = t₂ ∧ (t₁ = 1 ∨ t₁ = -1) ∧ Odd S₁.card) ∨
      (P.card = 1 ∧ t₁ = 0 ∧ (t₂ = 1 ∨ t₂ = -1) ∧ Even S₁.card) ∨
      (P.card = 1 ∧ (t₁ = 1 ∨ t₁ = -1) ∧ t₂ = 0 ∧ Odd S₁.card) ∨
      (P.card = 2 ∧ t₁ = t₂ ∧ (t₁ = 1 ∨ t₁ = -1) ∧ Odd S₁.card)) :
    ∃ g₁ g₂ : α → ℤ,
      (∀ u ∈ S₁, g₁ u = 1 ∨ g₁ u = -1) ∧
      (∀ u ∉ S₁, g₁ u = 0) ∧
      (∑ u ∈ S₁, g₁ u = t₁) ∧
      (∀ u ∈ symmDiff S₁ P, g₂ u = 1 ∨ g₂ u = -1) ∧
      (∀ u ∉ symmDiff S₁ P, g₂ u = 0) ∧
      (∑ u ∈ symmDiff S₁ P, g₂ u = t₂) ∧
      (g₁ u₀ = g₂ u₀) := by
  set S₂ := symmDiff S₁ P
  rcases hcase with ⟨hP0, rfl, htpm, hodd⟩ | ⟨hP1, rfl, ht2pm, hev⟩ |
      ⟨hP1, ht1pm, rfl, hodd⟩ | ⟨hP2, rfl, htpm, hodd⟩
  · -- P.card = 0
    have hPe : P = ∅ := Finset.card_eq_zero.mp hP0
    have hSeq : S₂ = S₁ := by simp [S₂, hPe]
    obtain ⟨g₀, hg₀, hsum⟩ := exists_pm1_sum S₁ t₁ (Or.inr ⟨htpm, hodd⟩)
    let g : α → ℤ := fun u => if u ∈ S₁ then g₀ u else 0
    refine ⟨g, g, fun u hu => by simp [g, hu, hg₀ u hu], fun u hu => by simp [g, hu], ?_,
      fun u hu => by rw [hSeq] at hu; simp [g, hu, hg₀ u hu],
      fun u hu => by rw [hSeq] at hu; simp [g, hu], ?_, rfl⟩
    · calc ∑ u ∈ S₁, g u = ∑ u ∈ S₁, g₀ u := Finset.sum_congr rfl fun u hu => by simp [g, hu]
        _ = t₁ := hsum
    · rw [hSeq]
      calc ∑ u ∈ S₁, g u = ∑ u ∈ S₁, g₀ u := Finset.sum_congr rfl fun u hu => by simp [g, hu]
        _ = t₁ := hsum
  · -- P.card = 1, even → odd
    obtain ⟨r, hPr⟩ := Finset.card_eq_one.mp hP1
    have hrne : r ≠ u₀ := fun h => hu₀ (hPr.symm ▸ h ▸ Finset.mem_singleton_self r)
    by_cases hrS₁ : r ∈ S₁
    · have hS₂_eq : S₂ = S₁.erase r := by
        ext u; simp only [S₂, hPr, Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
        by_cases hur : u = r <;> simp [hur, hrS₁]
      have hneg : -t₂ = 1 ∨ -t₂ = -1 := by rcases ht2pm with h | h <;> omega
      obtain ⟨g₀, hg₀, hgr, hsum⟩ := exists_pm1_sum_prescribe_even S₁ r hrS₁ hev (-t₂) hneg
      let g₁ : α → ℤ := fun u => if u ∈ S₁ then g₀ u else 0
      let g₂ : α → ℤ := fun u => if u ∈ S₂ then g₀ u else 0
      refine ⟨g₁, g₂, fun u hu => by simp [g₁, hu, hg₀ u hu], fun u hu => by simp [g₁, hu], ?_,
        fun u hu => by simp [g₂, hu, hg₀ u (Finset.mem_of_mem_erase (hS₂_eq ▸ hu))],
        fun u hu => by simp [g₂, hu], ?_, ?_⟩
      · calc ∑ u ∈ S₁, g₁ u = ∑ u ∈ S₁, g₀ u := Finset.sum_congr rfl fun u hu => by simp [g₁, hu]
          _ = 0 := hsum
      · calc ∑ u ∈ S₂, g₂ u = ∑ u ∈ S₁.erase r, g₀ u := by
              rw [hS₂_eq]; exact Finset.sum_congr rfl fun u hu => by
                simp only [g₂, hS₂_eq, hu, ↓reduceIte]
          _ = t₂ := by have hs := Finset.add_sum_erase S₁ g₀ hrS₁; rw [hgr, hsum] at hs; omega
      · have hiff : u₀ ∈ S₂ ↔ u₀ ∈ S₁ := by rw [hS₂_eq]; simp [hrne.symm]
        simp [g₁, g₂, hiff]
    · have hS₂_eq : S₂ = insert r S₁ := by
        ext u; simp only [S₂, hPr, Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
        by_cases hur : u = r <;> simp [hur, hrS₁]
      obtain ⟨g₀, hg₀, hsum⟩ := exists_pm1_sum S₁ 0 (Or.inl ⟨rfl, hev⟩)
      let g₁ : α → ℤ := fun u => if u ∈ S₁ then g₀ u else 0
      let g₂ : α → ℤ := fun u => if u = r then t₂ else g₁ u
      refine ⟨g₁, g₂, fun u hu => by simp [g₁, hu, hg₀ u hu], fun u hu => by simp [g₁, hu], ?_,
        ?_, ?_, ?_, by simp [g₂, hrne.symm]⟩
      · calc ∑ u ∈ S₁, g₁ u = ∑ u ∈ S₁, g₀ u := Finset.sum_congr rfl fun u hu => by simp [g₁, hu]
          _ = 0 := hsum
      · intro u hu; rw [hS₂_eq] at hu
        by_cases hur : u = r
        · simp [g₂, hur, ht2pm]
        · have huS₁ := Finset.mem_of_mem_insert_of_ne hu hur
          simp [g₂, g₁, hur, huS₁, hg₀ u huS₁]
      · intro u hu; rw [hS₂_eq] at hu
        have hur : u ≠ r := fun h => hu (h ▸ Finset.mem_insert_self _ _)
        have huS₁ : u ∉ S₁ := fun h => hu (Finset.mem_insert_of_mem h)
        simp [g₂, g₁, hur, huS₁]
      · rw [hS₂_eq, Finset.sum_insert hrS₁]
        simp only [g₂, ↓reduceIte]
        have hrest : ∑ u ∈ S₁, (if u = r then t₂ else g₁ u) = ∑ u ∈ S₁, g₀ u :=
          Finset.sum_congr rfl fun u hu => by
            have hur : u ≠ r := fun h => hrS₁ (h ▸ hu)
            simp [hur, g₁, hu]
        rw [hrest, hsum, add_zero]
  · -- P.card = 1, odd → even
    obtain ⟨r, hPr⟩ := Finset.card_eq_one.mp hP1
    have hrne : r ≠ u₀ := fun h => hu₀ (hPr.symm ▸ h ▸ Finset.mem_singleton_self r)
    by_cases hrS₁ : r ∈ S₁
    · have hS₂_eq : S₂ = S₁.erase r := by
        ext u; simp only [S₂, hPr, Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
        by_cases hur : u = r <;> simp [hur, hrS₁]
      obtain ⟨g₀, hg₀, hgr, hsum⟩ := exists_pm1_sum_prescribe_odd S₁ r hrS₁ hodd t₁ ht1pm
      let g₁ : α → ℤ := fun u => if u ∈ S₁ then g₀ u else 0
      let g₂ : α → ℤ := fun u => if u ∈ S₂ then g₀ u else 0
      refine ⟨g₁, g₂, fun u hu => by simp [g₁, hu, hg₀ u hu], fun u hu => by simp [g₁, hu], ?_,
        fun u hu => by simp [g₂, hu, hg₀ u (Finset.mem_of_mem_erase (hS₂_eq ▸ hu))],
        fun u hu => by simp [g₂, hu], ?_, ?_⟩
      · calc ∑ u ∈ S₁, g₁ u = ∑ u ∈ S₁, g₀ u := Finset.sum_congr rfl fun u hu => by simp [g₁, hu]
          _ = t₁ := hsum
      · calc ∑ u ∈ S₂, g₂ u = ∑ u ∈ S₁.erase r, g₀ u := by
              rw [hS₂_eq]; exact Finset.sum_congr rfl fun u hu => by
                simp only [g₂, hS₂_eq, hu, ↓reduceIte]
          _ = 0 := by have hs := Finset.add_sum_erase S₁ g₀ hrS₁; rw [hgr, hsum] at hs; omega
      · have hiff : u₀ ∈ S₂ ↔ u₀ ∈ S₁ := by rw [hS₂_eq]; simp [hrne.symm]
        simp [g₁, g₂, hiff]
    · have hS₂_eq : S₂ = insert r S₁ := by
        ext u; simp only [S₂, hPr, Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
        by_cases hur : u = r <;> simp [hur, hrS₁]
      obtain ⟨g₀, hg₀, hsum⟩ := exists_pm1_sum S₁ t₁ (Or.inr ⟨ht1pm, hodd⟩)
      let g₁ : α → ℤ := fun u => if u ∈ S₁ then g₀ u else 0
      let g₂ : α → ℤ := fun u => if u = r then -t₁ else g₁ u
      refine ⟨g₁, g₂, fun u hu => by simp [g₁, hu, hg₀ u hu], fun u hu => by simp [g₁, hu], ?_,
        ?_, ?_, ?_, by simp [g₂, hrne.symm]⟩
      · calc ∑ u ∈ S₁, g₁ u = ∑ u ∈ S₁, g₀ u := Finset.sum_congr rfl fun u hu => by simp [g₁, hu]
          _ = t₁ := hsum
      · intro u hu; rw [hS₂_eq] at hu
        by_cases hur : u = r
        · have hneg : -t₁ = 1 ∨ -t₁ = -1 := by rcases ht1pm with h | h <;> omega
          simp only [g₂, hur, ↓reduceIte]; exact hneg
        · have huS₁ := Finset.mem_of_mem_insert_of_ne hu hur
          simp [g₂, g₁, hur, huS₁, hg₀ u huS₁]
      · intro u hu; rw [hS₂_eq] at hu
        have hur : u ≠ r := fun h => hu (h ▸ Finset.mem_insert_self _ _)
        have huS₁ : u ∉ S₁ := fun h => hu (Finset.mem_insert_of_mem h)
        simp [g₂, g₁, hur, huS₁]
      · rw [hS₂_eq, Finset.sum_insert hrS₁]
        simp only [g₂, ↓reduceIte]
        have hrest : ∑ u ∈ S₁, (if u = r then -t₁ else g₁ u) = ∑ u ∈ S₁, g₀ u :=
          Finset.sum_congr rfl fun u hu => by
            have hur : u ≠ r := fun h => hrS₁ (h ▸ hu)
            simp [hur, g₁, hu]
        rw [hrest, hsum]; ring
  · -- P.card = 2, odd → odd
    obtain ⟨r₁, r₂, hrne, hPr⟩ := Finset.card_eq_two.mp hP2
    have hr₁_ne : r₁ ≠ u₀ := fun h => hu₀ (hPr.symm ▸ h ▸ Finset.mem_insert_self r₁ {r₂})
    have hr₂_ne : r₂ ≠ u₀ := fun h =>
      hu₀ (hPr.symm ▸ h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self r₂))
    by_cases h1 : r₁ ∈ S₁ <;> by_cases h2 : r₂ ∈ S₁
    · have hS₂_eq : S₂ = (S₁.erase r₁).erase r₂ := by
        ext u; simp only [S₂, hPr, Finset.mem_symmDiff, Finset.mem_insert,
          Finset.mem_singleton, Finset.mem_erase]
        by_cases hu1 : u = r₁ <;> by_cases hu2 : u = r₂ <;> simp [hu1, hu2, h1, h2]
      obtain ⟨g₀, hg₀, hgr1, hgr2, hsum⟩ :=
        exists_pm1_sum_prescribe_pair S₁ r₁ r₂ h1 h2 hrne hodd t₁ htpm
      let g₁ : α → ℤ := fun u => if u ∈ S₁ then g₀ u else 0
      let g₂ : α → ℤ := fun u => if u ∈ S₂ then g₀ u else 0
      refine ⟨g₁, g₂, fun u hu => by simp [g₁, hu, hg₀ u hu], fun u hu => by simp [g₁, hu], ?_,
        fun u hu => by
          have huS₁ := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hS₂_eq ▸ hu))
          simp [g₂, hu, hg₀ u huS₁],
        fun u hu => by simp [g₂, hu], ?_, ?_⟩
      · calc ∑ u ∈ S₁, g₁ u = ∑ u ∈ S₁, g₀ u := Finset.sum_congr rfl fun u hu => by simp [g₁, hu]
          _ = t₁ := hsum
      · calc ∑ u ∈ S₂, g₂ u = ∑ u ∈ (S₁.erase r₁).erase r₂, g₀ u := by
              rw [hS₂_eq]; exact Finset.sum_congr rfl fun u hu => by
                simp only [g₂, hS₂_eq, hu, ↓reduceIte]
          _ = t₁ := by
              have h2' : r₂ ∈ S₁.erase r₁ := Finset.mem_erase.mpr ⟨hrne.symm, h2⟩
              have hs1 := Finset.add_sum_erase S₁ g₀ h1
              have hs2 := Finset.add_sum_erase (S₁.erase r₁) g₀ h2'
              rw [hgr1, hsum] at hs1; rw [hgr2] at hs2; omega
      · have hiff : u₀ ∈ S₂ ↔ u₀ ∈ S₁ := by rw [hS₂_eq]; simp [hr₁_ne.symm, hr₂_ne.symm]
        simp [g₁, g₂, hiff]
    · have hS₂_eq : S₂ = insert r₂ (S₁.erase r₁) := by
        ext u; simp only [S₂, hPr, Finset.mem_symmDiff, Finset.mem_insert,
          Finset.mem_singleton, Finset.mem_erase]
        by_cases hu1 : u = r₁ <;> by_cases hu2 : u = r₂ <;>
          simp [hu1, hu2, h1, h2, hrne, hrne.symm]
      obtain ⟨g₀, hg₀, hsum⟩ := exists_pm1_sum S₁ t₁ (Or.inr ⟨htpm, hodd⟩)
      let g₁ : α → ℤ := fun u => if u ∈ S₁ then g₀ u else 0
      let g₂ : α → ℤ := fun u => if u = r₂ then g₀ r₁ else if u ∈ S₁.erase r₁ then g₀ u else 0
      refine ⟨g₁, g₂, fun u hu => by simp [g₁, hu, hg₀ u hu], fun u hu => by simp [g₁, hu], ?_,
        ?_, ?_, ?_, ?_⟩
      · calc ∑ u ∈ S₁, g₁ u = ∑ u ∈ S₁, g₀ u := Finset.sum_congr rfl fun u hu => by simp [g₁, hu]
          _ = t₁ := hsum
      · intro u hu; rw [hS₂_eq] at hu
        by_cases hu2 : u = r₂
        · simp [g₂, hu2, hg₀ r₁ h1]
        · have hu' := Finset.mem_of_mem_insert_of_ne hu hu2
          simp only [g₂, hu2, hu', ↓reduceIte]
          exact hg₀ u (Finset.mem_of_mem_erase hu')
      · intro u hu; rw [hS₂_eq] at hu
        have hu2 : u ≠ r₂ := fun h => hu (h ▸ Finset.mem_insert_self _ _)
        have hu' : u ∉ S₁.erase r₁ := fun h => hu (Finset.mem_insert_of_mem h)
        simp only [g₂, hu2, hu', ↓reduceIte]
      · rw [hS₂_eq, Finset.sum_insert (fun h => h2 (Finset.mem_of_mem_erase h))]
        simp only [g₂, ↓reduceIte]
        have hrest : ∑ u ∈ S₁.erase r₁, (if u = r₂ then g₀ r₁ else if u ∈ S₁.erase r₁ then g₀ u else 0) =
            ∑ u ∈ S₁.erase r₁, g₀ u :=
          Finset.sum_congr rfl fun u hu => by
            have hu2 : u ≠ r₂ := fun h => h2 (h ▸ Finset.mem_of_mem_erase hu)
            simp only [hu2, hu, ↓reduceIte]
        rw [hrest, Finset.add_sum_erase S₁ g₀ h1, hsum]
      · have hiff : u₀ ∈ S₁.erase r₁ ↔ u₀ ∈ S₁ := by simp [hr₁_ne.symm]
        simp only [g₁, g₂, hr₂_ne.symm, hiff, ↓reduceIte]
    · have hS₂_eq : S₂ = insert r₁ (S₁.erase r₂) := by
        ext u; simp only [S₂, hPr, Finset.mem_symmDiff, Finset.mem_insert,
          Finset.mem_singleton, Finset.mem_erase]
        by_cases hu1 : u = r₁ <;> by_cases hu2 : u = r₂ <;>
          simp [hu1, hu2, h1, h2, hrne, hrne.symm]
      obtain ⟨g₀, hg₀, hsum⟩ := exists_pm1_sum S₁ t₁ (Or.inr ⟨htpm, hodd⟩)
      let g₁ : α → ℤ := fun u => if u ∈ S₁ then g₀ u else 0
      let g₂ : α → ℤ := fun u => if u = r₁ then g₀ r₂ else if u ∈ S₁.erase r₂ then g₀ u else 0
      refine ⟨g₁, g₂, fun u hu => by simp [g₁, hu, hg₀ u hu], fun u hu => by simp [g₁, hu], ?_,
        ?_, ?_, ?_, ?_⟩
      · calc ∑ u ∈ S₁, g₁ u = ∑ u ∈ S₁, g₀ u := Finset.sum_congr rfl fun u hu => by simp [g₁, hu]
          _ = t₁ := hsum
      · intro u hu; rw [hS₂_eq] at hu
        by_cases hu1 : u = r₁
        · simp [g₂, hu1, hg₀ r₂ h2]
        · have hu' := Finset.mem_of_mem_insert_of_ne hu hu1
          simp only [g₂, hu1, hu', ↓reduceIte]
          exact hg₀ u (Finset.mem_of_mem_erase hu')
      · intro u hu; rw [hS₂_eq] at hu
        have hu1 : u ≠ r₁ := fun h => hu (h ▸ Finset.mem_insert_self _ _)
        have hu' : u ∉ S₁.erase r₂ := fun h => hu (Finset.mem_insert_of_mem h)
        simp only [g₂, hu1, hu', ↓reduceIte]
      · rw [hS₂_eq, Finset.sum_insert (fun h => h1 (Finset.mem_of_mem_erase h))]
        simp only [g₂, ↓reduceIte]
        have hrest : ∑ u ∈ S₁.erase r₂, (if u = r₁ then g₀ r₂ else if u ∈ S₁.erase r₂ then g₀ u else 0) =
            ∑ u ∈ S₁.erase r₂, g₀ u :=
          Finset.sum_congr rfl fun u hu => by
            have hu1 : u ≠ r₁ := fun h => h1 (h ▸ Finset.mem_of_mem_erase hu)
            simp only [hu1, hu, ↓reduceIte]
        rw [hrest, Finset.add_sum_erase S₁ g₀ h2, hsum]
      · have hiff : u₀ ∈ S₁.erase r₂ ↔ u₀ ∈ S₁ := by simp [hr₂_ne.symm]
        simp only [g₁, g₂, hr₁_ne.symm, hiff, ↓reduceIte]
    · have hS₂_eq : S₂ = insert r₁ (insert r₂ S₁) := by
        ext u; simp only [S₂, hPr, Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
        by_cases hu1 : u = r₁ <;> by_cases hu2 : u = r₂ <;> simp [hu1, hu2, h1, h2]
      obtain ⟨g₀, hg₀, hsum⟩ := exists_pm1_sum S₁ t₁ (Or.inr ⟨htpm, hodd⟩)
      let g₁ : α → ℤ := fun u => if u ∈ S₁ then g₀ u else 0
      let g₂ : α → ℤ := fun u => if u = r₁ then 1 else if u = r₂ then -1 else g₁ u
      refine ⟨g₁, g₂, fun u hu => by simp [g₁, hu, hg₀ u hu], fun u hu => by simp [g₁, hu], ?_,
        ?_, ?_, ?_, by simp [g₂, hr₁_ne.symm, hr₂_ne.symm]⟩
      · calc ∑ u ∈ S₁, g₁ u = ∑ u ∈ S₁, g₀ u := Finset.sum_congr rfl fun u hu => by simp [g₁, hu]
          _ = t₁ := hsum
      · intro u hu; rw [hS₂_eq] at hu
        by_cases hu1 : u = r₁
        · simp [g₂, hu1]
        · by_cases hu2 : u = r₂
          · simp [g₂, hu2, hrne.symm]
          · have huS₁ := Finset.mem_of_mem_insert_of_ne (Finset.mem_of_mem_insert_of_ne hu hu1) hu2
            simp [g₂, g₁, hu1, hu2, huS₁, hg₀ u huS₁]
      · intro u hu; rw [hS₂_eq] at hu
        have hu1 : u ≠ r₁ := fun h => hu (h ▸ Finset.mem_insert_self _ _)
        have hu2 : u ≠ r₂ := fun h => hu (Finset.mem_insert_of_mem (h ▸ Finset.mem_insert_self _ _))
        have huS₁ : u ∉ S₁ := fun h => hu (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
        simp [g₂, g₁, hu1, hu2, huS₁]
      · have hr₁not : r₁ ∉ insert r₂ S₁ := by simp [hrne, h1]
        rw [hS₂_eq, Finset.sum_insert hr₁not, Finset.sum_insert h2]
        simp only [g₂, ↓reduceIte, hrne.symm]
        have hrest : ∑ u ∈ S₁, (if u = r₁ then (1 : ℤ) else if u = r₂ then -1 else g₁ u) =
            ∑ u ∈ S₁, g₀ u :=
          Finset.sum_congr rfl fun u hu => by
            have hu1 : u ≠ r₁ := fun h => h1 (h ▸ hu)
            have hu2 : u ≠ r₂ := fun h => h2 (h ▸ hu)
            simp [hu1, hu2, g₁, hu]
        rw [hrest, hsum]; ring

/-- Path-flipping Lemma 5 (core engine for Lemma 9). -/
private lemma lemma5_path_flip (G : SimpleGraph V) [DecidableRel G.Adj]
    (R B : Finset V) (hRB : IsRBPart G R B)
    (u₀ : V) (hu₀ : u₀ ∈ R)
    (w₀ w_k : V) (hw₀ : w₀ ∈ B) (hwk : w_k ∈ B) (hwne : w₀ ≠ w_k)
    (L : List V) (hnd : L.Nodup) (hW : IsWalk (BipAdj G (R.erase u₀) B) L)
    (hH : L.head? = some w₀) (hL : L.getLast? = some w_k)
    (α₁ α₂ : V → ℤ)
    (hagree : ∀ v ∈ B, v ≠ w₀ → v ≠ w_k → α₁ v = α₂ v ∧ (α₁ v = 1 ∨ α₁ v = -1))
    (hflip₀ : (α₁ w₀ = 0 ∧ (α₂ w₀ = 1 ∨ α₂ w₀ = -1)) ∨ ((α₁ w₀ = 1 ∨ α₁ w₀ = -1) ∧ α₂ w₀ = 0))
    (hflipk : (α₁ w_k = 0 ∧ (α₂ w_k = 1 ∨ α₂ w_k = -1)) ∨ ((α₁ w_k = 1 ∨ α₁ w_k = -1) ∧ α₂ w_k = 0))
    (R_odd : Finset V) (hRodd : R_odd ⊆ R)
    (hpar₁ : Even (R_odd.card + (B.filter (fun v => α₁ v ≠ 0)).card)) :
    ∃ (δ₁ δ₂ : Sym2 V → ℤ),
      (∀ e, -1 ≤ δ₁ e ∧ δ₁ e ≤ 1) ∧
      (∀ e, -1 ≤ δ₂ e ∧ δ₂ e ≤ 1) ∧
      (∀ v ∈ B, ∑ u ∈ G.neighborFinset v ∩ R, δ₁ s(v, u) = α₁ v) ∧
      (∀ v ∈ B, ∑ u ∈ G.neighborFinset v ∩ R, δ₂ s(v, u) = α₂ v) ∧
      (∀ u ∈ R, (∑ v ∈ G.neighborFinset u ∩ B, (2 + δ₁ s(u, v))) % 2 =
        if u ∈ R_odd then 1 else 0) ∧
      (∀ u ∈ R, (∑ v ∈ G.neighborFinset u ∩ B, (2 + δ₂ s(u, v))) % 2 =
        if u ∈ R_odd then 1 else 0) ∧
      (∀ v ∈ B, G.Adj u₀ v → δ₁ s(u₀, v) = δ₂ s(u₀, v)) := by
  let B_odd₁ := B.filter (fun v => α₁ v ≠ 0)
  let Q₁ := R_odd ∪ B_odd₁
  have hdisj₁ : Disjoint R_odd B_odd₁ :=
    Disjoint.mono hRodd (Finset.filter_subset _ B) hRB.1
  have hQ₁even : Even Q₁.card := by rw [Finset.card_union_of_disjoint hdisj₁]; exact hpar₁
  have hQ₁sub : Q₁ ⊆ R ∪ B := Finset.union_subset_union hRodd (Finset.filter_subset _ B)
  obtain ⟨F₁, hF₁_edge, hF₁_deg⟩ := exists_tjoin G R B hRB Q₁ hQ₁sub hQ₁even
  let EL := walkEdges L
  let F₂ := symmDiff F₁ EL
  have hEL_edge : ∀ e ∈ EL, ∃ u v, e = s(u, v) ∧ BipAdj G (R.erase u₀) B u v := by
    intro e he; obtain ⟨u, v, rfl, hbuv, _, _⟩ := mem_walkEdges_imp hW he; exact ⟨u, v, rfl, hbuv⟩
  have hEL_bip : ∀ e ∈ EL, ∃ u v, e = s(u, v) ∧ BipAdj G R B u v := by
    intro e he
    obtain ⟨u, v, rfl, hadj, hside⟩ := hEL_edge e he
    refine ⟨u, v, rfl, hadj, ?_⟩
    rcases hside with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact Or.inl ⟨Finset.mem_of_mem_erase hu, hv⟩
    · exact Or.inr ⟨hu, Finset.mem_of_mem_erase hv⟩
  have hF₂_edge : ∀ e ∈ F₂, ∃ u v, e = s(u, v) ∧ BipAdj G R B u v := by
    intro e he
    rcases Finset.mem_symmDiff.mp he with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact hF₁_edge e h1
    · exact hEL_bip e h2
  have hu₀_not_EL : ∀ e ∈ EL, u₀ ∉ e := by
    intro e he hmem
    obtain ⟨a, b, rfl, _, hside⟩ := hEL_edge e he
    rcases Sym2.mem_iff.mp hmem with h1 | h1
    · subst h1
      rcases hside with ⟨ha, _⟩ | ⟨haB, _⟩
      · exact (Finset.ne_of_mem_erase ha) rfl
      · exact (Finset.disjoint_left.mp hRB.1) hu₀ haB
    · subst h1
      rcases hside with ⟨_, hbB⟩ | ⟨_, hb⟩
      · exact (Finset.disjoint_left.mp hRB.1) hu₀ hbB
      · exact (Finset.ne_of_mem_erase hb) rfl
  have hF₂_deg_R : ∀ u ∈ R, (F₂.filter (u ∈ ·)).card % 2 = (F₁.filter (u ∈ ·)).card % 2 := by
    intro u hu
    have hfilt : F₂.filter (u ∈ ·) = symmDiff (F₁.filter (u ∈ ·)) (EL.filter (u ∈ ·)) := by
      ext e; simp only [F₂, Finset.mem_filter, Finset.mem_symmDiff]
      by_cases h1 : e ∈ F₁ <;> by_cases h2 : e ∈ EL <;> by_cases h3 : u ∈ e <;>
        simp [h1, h2, h3]
    rw [hfilt, card_symmDiff_mod_two]
    have hELdeg := walkEdges_inc_card hnd hH hL hwne u
    have hu_not_ends : u ≠ w₀ ∧ u ≠ w_k :=
      ⟨fun h => (Finset.disjoint_left.mp hRB.1) hu (h ▸ hw₀),
       fun h => (Finset.disjoint_left.mp hRB.1) hu (h ▸ hwk)⟩
    have hmod : (EL.filter (u ∈ ·)).card % 2 = 0 := by
      rw [hELdeg]; by_cases h : u ∈ L <;> simp [h, hu_not_ends.1, hu_not_ends.2]
    omega
  have hpair_choose : ∀ v ∈ B, ∃ p : (V → ℤ) × (V → ℤ),
      (∀ u ∈ tjoinNeighbors G R F₁ v, p.1 u = 1 ∨ p.1 u = -1) ∧
      (∀ u ∉ tjoinNeighbors G R F₁ v, p.1 u = 0) ∧
      (∑ u ∈ tjoinNeighbors G R F₁ v, p.1 u = α₁ v) ∧
      (∀ u ∈ tjoinNeighbors G R F₂ v, p.2 u = 1 ∨ p.2 u = -1) ∧
      (∀ u ∉ tjoinNeighbors G R F₂ v, p.2 u = 0) ∧
      (∑ u ∈ tjoinNeighbors G R F₂ v, p.2 u = α₂ v) ∧
      (p.1 u₀ = p.2 u₀) := by
    intro v hv
    set S₁ := tjoinNeighbors G R F₁ v
    set S₂ := tjoinNeighbors G R F₂ v
    set P := tjoinNeighbors G R EL v
    have hS₂_sd : S₂ = symmDiff S₁ P := by
      ext u
      simp only [S₁, S₂, P, F₂, tjoinNeighbors, Finset.mem_filter, Finset.mem_symmDiff]
      by_cases h1 : u ∈ G.neighborFinset v ∩ R <;> by_cases h2 : s(v, u) ∈ F₁ <;>
        by_cases h3 : s(v, u) ∈ EL <;> simp [h1, h2, h3]
    have hu₀_notP : u₀ ∉ P := by
      intro hm
      simp only [P, tjoinNeighbors, Finset.mem_filter] at hm
      exact hu₀_not_EL s(v, u₀) hm.2 (Sym2.mem_mk_right v u₀)
    have hPcard : P.card = if v ∉ L then 0 else if v = w₀ ∨ v = w_k then 1 else 2 := by
      rw [card_tjoinNeighbors_eq G R B hRB.1 EL hEL_bip hv]
      exact walkEdges_inc_card hnd hH hL hwne v
    have hS₁card : S₁.card % 2 = if α₁ v ≠ 0 then 1 else 0 := by
      rw [card_tjoinNeighbors_eq G R B hRB.1 F₁ hF₁_edge hv]
      have hd := hF₁_deg v (Finset.mem_union_right R hv)
      have hvnotR : v ∉ R_odd := fun h => (Finset.disjoint_left.mp hRB.1) (hRodd h) hv
      have hiff : v ∈ Q₁ ↔ α₁ v ≠ 0 := by simp [Q₁, B_odd₁, hvnotR, hv]
      simp only [hiff] at hd; exact hd
    have hcond :
        (P.card = 0 ∧ α₁ v = α₂ v ∧ (α₁ v = 1 ∨ α₁ v = -1) ∧ Odd S₁.card) ∨
        (P.card = 1 ∧ α₁ v = 0 ∧ (α₂ v = 1 ∨ α₂ v = -1) ∧ Even S₁.card) ∨
        (P.card = 1 ∧ (α₁ v = 1 ∨ α₁ v = -1) ∧ α₂ v = 0 ∧ Odd S₁.card) ∨
        (P.card = 2 ∧ α₁ v = α₂ v ∧ (α₁ v = 1 ∨ α₁ v = -1) ∧ Odd S₁.card) := by
      by_cases hvL : v ∉ L
      · left
        have hne0 : v ≠ w₀ := fun h => hvL (h ▸ List.mem_of_head? hH)
        have hnek : v ≠ w_k := fun h => hvL (h ▸ List.mem_of_getLast? hL)
        obtain ⟨hαeq, hαpm⟩ := hagree v hv hne0 hnek
        have hne : α₁ v ≠ 0 := by rcases hαpm with h | h <;> omega
        exact ⟨by simp [hPcard, hvL], hαeq, hαpm, Nat.odd_iff.mpr (by simpa [hne] using hS₁card)⟩
      · push Not at hvL
        by_cases hvend : v = w₀ ∨ v = w_k
        · have hflip : (α₁ v = 0 ∧ (α₂ v = 1 ∨ α₂ v = -1)) ∨
              ((α₁ v = 1 ∨ α₁ v = -1) ∧ α₂ v = 0) := by
            rcases hvend with rfl | rfl; exact hflip₀; exact hflipk
          rcases hflip with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · right; left
            exact ⟨by simp [hPcard, hvL, hvend], h1, h2, Nat.even_iff.mpr (by simpa [h1] using hS₁card)⟩
          · right; right; left
            have hne : α₁ v ≠ 0 := by rcases h1 with h | h <;> omega
            exact ⟨by simp [hPcard, hvL, hvend], h1, h2, Nat.odd_iff.mpr (by simpa [hne] using hS₁card)⟩
        · right; right; right
          have hne0 : v ≠ w₀ := fun h => hvend (Or.inl h)
          have hnek : v ≠ w_k := fun h => hvend (Or.inr h)
          obtain ⟨hαeq, hαpm⟩ := hagree v hv hne0 hnek
          have hne : α₁ v ≠ 0 := by rcases hαpm with h | h <;> omega
          exact ⟨by simp [hPcard, hvL, hvend], hαeq, hαpm, Nat.odd_iff.mpr (by simpa [hne] using hS₁card)⟩
    obtain ⟨g₁v, g₂v, h1, h2, h3, h4, h5, h6, h7⟩ :=
      exists_pm1_pair_flip S₁ P u₀ hu₀_notP (α₁ v) (α₂ v) hcond
    rw [hS₂_sd]
    exact ⟨(g₁v, g₂v), h1, h2, h3, h4, h5, h6, h7⟩
  let g₁ : V → V → ℤ := fun v => if hv : v ∈ B then (hpair_choose v hv).choose.1 else fun _ => 0
  let g₂ : V → V → ℤ := fun v => if hv : v ∈ B then (hpair_choose v hv).choose.2 else fun _ => 0
  have hg_spec : ∀ v (hv : v ∈ B),
      (∀ u ∈ tjoinNeighbors G R F₁ v, g₁ v u = 1 ∨ g₁ v u = -1) ∧
      (∀ u ∉ tjoinNeighbors G R F₁ v, g₁ v u = 0) ∧
      (∑ u ∈ tjoinNeighbors G R F₁ v, g₁ v u = α₁ v) ∧
      (∀ u ∈ tjoinNeighbors G R F₂ v, g₂ v u = 1 ∨ g₂ v u = -1) ∧
      (∀ u ∉ tjoinNeighbors G R F₂ v, g₂ v u = 0) ∧
      (∑ u ∈ tjoinNeighbors G R F₂ v, g₂ v u = α₂ v) ∧
      (g₁ v u₀ = g₂ v u₀) := by
    intro v hv
    simp only [g₁, g₂, hv, ↓reduceDIte]
    exact (hpair_choose v hv).choose_spec
  let δ₁ := bipDelta R B hRB.1 g₁
  let δ₂ := bipDelta R B hRB.1 g₂
  refine ⟨δ₁, δ₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact bipDelta_bdd R B hRB.1 g₁ fun v hv u _ => by
      by_cases hm : u ∈ tjoinNeighbors G R F₁ v
      · rcases (hg_spec v hv).1 u hm with h | h <;> omega
      · rw [(hg_spec v hv).2.1 u hm]; omega
  · exact bipDelta_bdd R B hRB.1 g₂ fun v hv u _ => by
      by_cases hm : u ∈ tjoinNeighbors G R F₂ v
      · rcases (hg_spec v hv).2.2.2.1 u hm with h | h <;> omega
      · rw [(hg_spec v hv).2.2.2.2.1 u hm]; omega
  · intro v hv
    calc ∑ u ∈ G.neighborFinset v ∩ R, δ₁ s(v, u)
        = ∑ u ∈ G.neighborFinset v ∩ R, g₁ v u :=
          Finset.sum_congr rfl fun u hu => bipDelta_BR R B hRB.1 g₁ hv (Finset.mem_inter.mp hu).2
      _ = ∑ u ∈ tjoinNeighbors G R F₁ v, g₁ v u :=
          (Finset.sum_subset (Finset.filter_subset _ _) (fun u _ hu => (hg_spec v hv).2.1 u hu)).symm
      _ = α₁ v := (hg_spec v hv).2.2.1
  · intro v hv
    calc ∑ u ∈ G.neighborFinset v ∩ R, δ₂ s(v, u)
        = ∑ u ∈ G.neighborFinset v ∩ R, g₂ v u :=
          Finset.sum_congr rfl fun u hu => bipDelta_BR R B hRB.1 g₂ hv (Finset.mem_inter.mp hu).2
      _ = ∑ u ∈ tjoinNeighbors G R F₂ v, g₂ v u :=
          (Finset.sum_subset (Finset.filter_subset _ _) (fun u _ hu => (hg_spec v hv).2.2.2.2.1 u hu)).symm
      _ = α₂ v := (hg_spec v hv).2.2.2.2.2.1
  · intro u hu
    rw [bipDelta_parity_at_R G R B hRB.1 F₁ hF₁_edge g₁
      (fun v hv => (hg_spec v hv).1) (fun v hv => (hg_spec v hv).2.1) hu]
    have hd := hF₁_deg u (Finset.mem_union_left B hu)
    have hmemQ : u ∈ Q₁ ↔ u ∈ R_odd := by
      have hunotB : u ∉ B_odd₁ := fun h =>
        (Finset.disjoint_left.mp hRB.1) hu (Finset.mem_filter.mp h).1
      simp [Q₁, hunotB]
    simp only [hmemQ] at hd
    by_cases h : u ∈ R_odd
    · simp only [h, ↓reduceIte] at hd ⊢; omega
    · simp only [h, ↓reduceIte] at hd ⊢; omega
  · intro u hu
    rw [bipDelta_parity_at_R G R B hRB.1 F₂ hF₂_edge g₂
      (fun v hv => (hg_spec v hv).2.2.2.1) (fun v hv => (hg_spec v hv).2.2.2.2.1) hu]
    have hmod := hF₂_deg_R u hu
    have hd := hF₁_deg u (Finset.mem_union_left B hu)
    have hmemQ : u ∈ Q₁ ↔ u ∈ R_odd := by
      have hunotB : u ∉ B_odd₁ := fun h =>
        (Finset.disjoint_left.mp hRB.1) hu (Finset.mem_filter.mp h).1
      simp [Q₁, hunotB]
    simp only [hmemQ] at hd
    by_cases h : u ∈ R_odd
    · simp only [h, ↓reduceIte] at hd ⊢; omega
    · simp only [h, ↓reduceIte] at hd ⊢; omega
  · intro v hv _
    dsimp only [δ₁, δ₂]
    rw [bipDelta_RB R B hRB.1 g₁ hu₀ hv, bipDelta_RB R B hRB.1 g₂ hu₀ hv]
    exact (hg_spec v hv).2.2.2.2.2.2

/-- Edge-prescribed Lemma 5 (for Lemma 9B): for a good R-B-partition `(R, B)`, targets
`α(v) ∈ {-1, 1}` on `B`, and an edge `u₀-b₁` (`u₀ ∈ R, b₁ ∈ B`), construct `δ` hitting `α` on `B`
and even sums on `R`, with `δ s(u₀, b₁) = 0 ∨ δ s(u₀, b₁) = α b₁`. -/
private lemma lemma5_edge_prescribe (G : SimpleGraph V) [DecidableRel G.Adj]
    (R B : Finset V) (hgood : IsGoodRBPart G R B)
    (α : V → ℤ) (hα : ∀ v ∈ B, α v = 1 ∨ α v = -1)
    (u₀ b₁ : V) (hu₀ : u₀ ∈ R) (hb₁ : b₁ ∈ B) :
    ∃ δ : Sym2 V → ℤ,
      (∀ e, -1 ≤ δ e ∧ δ e ≤ 1) ∧
      (∀ v ∈ B, ∑ u ∈ G.neighborFinset v ∩ R, δ s(v, u) = α v) ∧
      (∀ u ∈ R, (∑ v ∈ G.neighborFinset u ∩ B, (2 + δ s(u, v))) % 2 = 0) ∧
      (δ s(u₀, b₁) = 0 ∨ δ s(u₀, b₁) = α b₁) := by
  have hRB := hgood.1
  obtain ⟨F, hF_edge, hF_deg⟩ :=
    exists_tjoin G R B hRB B Finset.subset_union_right hgood.2
  have hchoose : ∀ v ∈ B, ∃ gv : V → ℤ,
      (∀ u ∈ tjoinNeighbors G R F v, gv u = 1 ∨ gv u = -1) ∧
      (∀ u ∉ tjoinNeighbors G R F v, gv u = 0) ∧
      (∑ u ∈ tjoinNeighbors G R F v, gv u = α v) ∧
      (v = b₁ → gv u₀ = 0 ∨ gv u₀ = α b₁) := by
    intro v hv
    have hcard := card_tjoinNeighbors_eq G R B hRB.1 F hF_edge hv
    have hdeg := hF_deg v (Finset.mem_union_right R hv)
    rw [← hcard] at hdeg
    simp only [hv, ↓reduceIte] at hdeg
    have hodd : Odd (tjoinNeighbors G R F v).card := Nat.odd_iff.mpr hdeg
    by_cases hvb : v = b₁
    · subst hvb
      by_cases hu0m : u₀ ∈ tjoinNeighbors G R F v
      · obtain ⟨g₀, hg₀, hgu0, hsum⟩ :=
          exists_pm1_sum_prescribe_odd (tjoinNeighbors G R F v) u₀ hu0m hodd (α v) (hα v hv)
        refine ⟨fun u => if u ∈ tjoinNeighbors G R F v then g₀ u else 0,
          fun u hu => by simp [hu, hg₀ u hu], fun u hu => by simp [hu], ?_,
          fun _ => Or.inr (by simp [hu0m, hgu0])⟩
        calc ∑ u ∈ tjoinNeighbors G R F v, (if u ∈ tjoinNeighbors G R F v then g₀ u else 0)
            = ∑ u ∈ tjoinNeighbors G R F v, g₀ u := Finset.sum_congr rfl fun u hu => by simp [hu]
          _ = α v := hsum
      · obtain ⟨g₀, hg₀, hsum⟩ :=
          exists_pm1_sum (tjoinNeighbors G R F v) (α v) (Or.inr ⟨hα v hv, hodd⟩)
        refine ⟨fun u => if u ∈ tjoinNeighbors G R F v then g₀ u else 0,
          fun u hu => by simp [hu, hg₀ u hu], fun u hu => by simp [hu], ?_,
          fun _ => Or.inl (by simp [hu0m])⟩
        calc ∑ u ∈ tjoinNeighbors G R F v, (if u ∈ tjoinNeighbors G R F v then g₀ u else 0)
            = ∑ u ∈ tjoinNeighbors G R F v, g₀ u := Finset.sum_congr rfl fun u hu => by simp [hu]
          _ = α v := hsum
    · obtain ⟨g₀, hg₀, hsum⟩ :=
        exists_pm1_sum (tjoinNeighbors G R F v) (α v) (Or.inr ⟨hα v hv, hodd⟩)
      refine ⟨fun u => if u ∈ tjoinNeighbors G R F v then g₀ u else 0,
        fun u hu => by simp [hu, hg₀ u hu], fun u hu => by simp [hu], ?_,
        fun h => absurd h hvb⟩
      calc ∑ u ∈ tjoinNeighbors G R F v, (if u ∈ tjoinNeighbors G R F v then g₀ u else 0)
          = ∑ u ∈ tjoinNeighbors G R F v, g₀ u := Finset.sum_congr rfl fun u hu => by simp [hu]
        _ = α v := hsum
  let g : V → V → ℤ := fun v => if hv : v ∈ B then (hchoose v hv).choose else fun _ => 0
  have hg_spec : ∀ v (hv : v ∈ B),
      (∀ u ∈ tjoinNeighbors G R F v, g v u = 1 ∨ g v u = -1) ∧
      (∀ u ∉ tjoinNeighbors G R F v, g v u = 0) ∧
      (∑ u ∈ tjoinNeighbors G R F v, g v u = α v) ∧
      (v = b₁ → g v u₀ = 0 ∨ g v u₀ = α b₁) := by
    intro v hv
    simp only [g, hv, ↓reduceDIte]
    exact (hchoose v hv).choose_spec
  let δ := bipDelta R B hRB.1 g
  refine ⟨δ, ?_, ?_, ?_, ?_⟩
  · exact bipDelta_bdd R B hRB.1 g fun v hv u _ => by
      by_cases hm : u ∈ tjoinNeighbors G R F v
      · rcases (hg_spec v hv).1 u hm with h | h <;> omega
      · rw [(hg_spec v hv).2.1 u hm]; omega
  · intro v hv
    calc ∑ u ∈ G.neighborFinset v ∩ R, δ s(v, u)
        = ∑ u ∈ G.neighborFinset v ∩ R, g v u :=
          Finset.sum_congr rfl fun u hu => bipDelta_BR R B hRB.1 g hv (Finset.mem_inter.mp hu).2
      _ = ∑ u ∈ tjoinNeighbors G R F v, g v u :=
          (Finset.sum_subset (Finset.filter_subset _ _) (fun u _ hu => (hg_spec v hv).2.1 u hu)).symm
      _ = α v := (hg_spec v hv).2.2.1
  · intro u hu
    rw [bipDelta_parity_at_R G R B hRB.1 F hF_edge g
      (fun v hv => (hg_spec v hv).1) (fun v hv => (hg_spec v hv).2.1) hu]
    have hd := hF_deg u (Finset.mem_union_left B hu)
    have hunotB : u ∉ B := Finset.disjoint_left.mp hRB.1 hu
    simp only [hunotB, ↓reduceIte] at hd
    omega
  · dsimp only [δ]
    rw [bipDelta_RB R B hRB.1 g hu₀ hb₁]
    exact (hg_spec b₁ hb₁).2.2.2 rfl

/-! ### Section 4: Core Weighting Lemmas (Lemmas 7, 8, 8B, 9, 9B, and Two-Edge Handle) -/

private lemma odd_ne_even {a b : ℕ} (ha : Odd a) (hb : Even b) : a ≠ b := by
  rw [Nat.odd_iff] at ha; rw [Nat.even_iff] at hb; omega

private lemma sum_neighbor_split_two (G : SimpleGraph V) [DecidableRel G.Adj]
    (R B : Finset V) (hdisj : Disjoint R B) (hcov : R ∪ B = Finset.univ)
    (φ : V → ℕ) (v : V) :
    ∑ u ∈ G.neighborFinset v, φ u =
      (∑ u ∈ G.neighborFinset v ∩ R, φ u) + (∑ u ∈ G.neighborFinset v ∩ B, φ u) := by
  have hunion : G.neighborFinset v = (G.neighborFinset v ∩ R) ∪ (G.neighborFinset v ∩ B) := by
    rw [← Finset.inter_union_distrib_left, hcov, Finset.inter_univ]
  have hd : Disjoint (G.neighborFinset v ∩ R) (G.neighborFinset v ∩ B) :=
    Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj
  conv_lhs => rw [hunion]
  exact Finset.sum_union hd

private lemma sum_neighbor_split_three (G : SimpleGraph V) [DecidableRel G.Adj]
    (R B : Finset V) (hdisj : Disjoint R B) (v₀ : V) (hcov : R ∪ B = Finset.univ.erase v₀)
    (φ : V → ℕ) (v : V) :
    ∑ u ∈ G.neighborFinset v, φ u =
      (∑ u ∈ G.neighborFinset v ∩ R, φ u) + (∑ u ∈ G.neighborFinset v ∩ B, φ u) +
        (if G.Adj v v₀ then φ v₀ else 0) := by
  have hunion : (G.neighborFinset v).erase v₀ =
      (G.neighborFinset v ∩ R) ∪ (G.neighborFinset v ∩ B) := by
    rw [← Finset.inter_union_distrib_left, hcov]
    ext u; simp only [Finset.mem_erase, Finset.mem_inter, Finset.mem_univ, and_true]; tauto
  have hd : Disjoint (G.neighborFinset v ∩ R) (G.neighborFinset v ∩ B) :=
    Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj
  have herase : ∑ u ∈ (G.neighborFinset v).erase v₀, φ u =
      (∑ u ∈ G.neighborFinset v ∩ R, φ u) + (∑ u ∈ G.neighborFinset v ∩ B, φ u) := by
    rw [hunion, Finset.sum_union hd]
  by_cases hadj : G.Adj v v₀
  · have hmem : v₀ ∈ G.neighborFinset v := (G.mem_neighborFinset v v₀).mpr hadj
    have hsplit := Finset.add_sum_erase (G.neighborFinset v) φ hmem
    simp only [hadj, ↓reduceIte]
    rw [← hsplit, herase]; omega
  · have hnot : v₀ ∉ G.neighborFinset v := fun h => hadj ((G.mem_neighborFinset v v₀).mp h)
    have heq : (G.neighborFinset v).erase v₀ = G.neighborFinset v := Finset.erase_eq_of_notMem hnot
    simp only [hadj, ↓reduceIte, add_zero]
    rw [← herase, heq]

private lemma neighbor_inter_indep_eq_empty (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Finset V) (hind : ∀ a ∈ R, ∀ b ∈ R, ¬ G.Adj a b) {u : V} (hu : u ∈ R) :
    G.neighborFinset u ∩ R = ∅ := by
  ext v
  simp only [Finset.mem_inter, G.mem_neighborFinset, Finset.notMem_empty, iff_false, not_and]
  intro hadj hvR
  exact hind u hu v hvR hadj

omit [Fintype V] [DecidableEq V] in
private lemma sum_toNat_two_add_eq (δ : Sym2 V → ℤ) (hδ : ∀ e, -1 ≤ δ e ∧ δ e ≤ 1)
    (S : Finset V) (v : V) :
    ((∑ u ∈ S, (2 + δ s(v, u)).toNat : ℕ) : ℤ) = ∑ u ∈ S, (2 + δ s(v, u)) := by
  push_cast
  refine Finset.sum_congr rfl fun u _ => ?_
  have hb := hδ s(v, u); omega

omit [Fintype V] [DecidableEq V] in
private lemma sum_toNat_two_add (δ : Sym2 V → ℤ) (hδ : ∀ e, -1 ≤ δ e ∧ δ e ≤ 1)
    (S : Finset V) (v : V) :
    ((∑ u ∈ S, (2 + δ s(v, u)).toNat : ℕ) : ℤ) =
      2 * (S.card : ℤ) + ∑ u ∈ S, δ s(v, u) := by
  rw [sum_toNat_two_add_eq δ hδ S v, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  ring

omit [Fintype V] in
private def mkWeight2 (R B : Finset V) (w₁ : Sym2 V → ℕ) (δ : Sym2 V → ℤ) : Sym2 V → ℕ :=
  Sym2.lift ⟨fun u v =>
    if (u ∈ R ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ R) then (2 + δ s(u, v)).toNat else w₁ s(u, v),
    fun u v => by
      have hcond : ((u ∈ R ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ R)) ↔
          ((v ∈ R ∧ u ∈ B) ∨ (v ∈ B ∧ u ∈ R)) := by tauto
      simp only [hcond, Sym2.eq_swap]⟩

omit [Fintype V] in
private lemma mkWeight2_RB (R B : Finset V) (w₁ : Sym2 V → ℕ) (δ : Sym2 V → ℤ)
    {u v : V} (hu : u ∈ R) (hv : v ∈ B) :
    mkWeight2 R B w₁ δ s(u, v) = (2 + δ s(u, v)).toNat := by
  change (if (u ∈ R ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ R) then _ else _) = _
  simp [hu, hv]

omit [Fintype V] in
private lemma mkWeight2_BR (R B : Finset V) (w₁ : Sym2 V → ℕ) (δ : Sym2 V → ℤ)
    {v u : V} (hv : v ∈ B) (hu : u ∈ R) :
    mkWeight2 R B w₁ δ s(v, u) = (2 + δ s(v, u)).toNat := by
  change (if (v ∈ R ∧ u ∈ B) ∨ (v ∈ B ∧ u ∈ R) then _ else _) = _
  simp [hv, hu]

omit [Fintype V] in
private lemma mkWeight2_BB (R B : Finset V) (hdisj : Disjoint R B)
    (w₁ : Sym2 V → ℕ) (δ : Sym2 V → ℤ) {u v : V} (hu : u ∈ B) (hv : v ∈ B) :
    mkWeight2 R B w₁ δ s(u, v) = w₁ s(u, v) := by
  change (if (u ∈ R ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ R) then _ else _) = _
  have hu' : u ∉ R := Finset.disjoint_right.mp hdisj hu
  have hv' : v ∉ R := Finset.disjoint_right.mp hdisj hv
  simp [hu', hv']

omit [Fintype V] in
private lemma mkWeight2_bdd (R B : Finset V) (w₁ : Sym2 V → ℕ) (δ : Sym2 V → ℤ)
    (hw₁ : ∀ e, 1 ≤ w₁ e ∧ w₁ e ≤ 3) (hδ : ∀ e, -1 ≤ δ e ∧ δ e ≤ 1) (e : Sym2 V) :
    1 ≤ mkWeight2 R B w₁ δ e ∧ mkWeight2 R B w₁ δ e ≤ 3 := by
  induction e using Sym2.ind with
  | _ u v =>
    have hval : mkWeight2 R B w₁ δ s(u, v) =
        if (u ∈ R ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ R) then (2 + δ s(u, v)).toNat else w₁ s(u, v) := rfl
    rw [hval]
    split_ifs
    · have hb := hδ s(u, v); omega
    · exact hw₁ s(u, v)

omit [Fintype V] in
private def mkWeight3 (R B : Finset V) (v₀ : V) (w₁ : Sym2 V → ℕ) (δ : Sym2 V → ℤ)
    (w₀ : V → ℕ) : Sym2 V → ℕ :=
  Sym2.lift ⟨fun u v =>
    if u = v₀ then w₀ v
    else if v = v₀ then w₀ u
    else if (u ∈ R ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ R) then (2 + δ s(u, v)).toNat
    else w₁ s(u, v),
    fun u v => by
      by_cases hu : u = v₀ <;> by_cases hv : v = v₀
      · subst hu; subst hv; rfl
      · simp only [hu, hv, ↓reduceIte]
      · simp only [hu, hv, ↓reduceIte]
      · have hcond : ((u ∈ R ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ R)) ↔
            ((v ∈ R ∧ u ∈ B) ∨ (v ∈ B ∧ u ∈ R)) := by tauto
        simp only [hu, hv, hcond, Sym2.eq_swap, ↓reduceIte]⟩

omit [Fintype V] in
private lemma mkWeight3_v0_left (R B : Finset V) (v₀ : V) (w₁ : Sym2 V → ℕ) (δ : Sym2 V → ℤ)
    (w₀ : V → ℕ) (u : V) : mkWeight3 R B v₀ w₁ δ w₀ s(v₀, u) = w₀ u := by
  change (if v₀ = v₀ then w₀ u else _) = w₀ u; simp

omit [Fintype V] in
private lemma mkWeight3_v0_right (R B : Finset V) (v₀ : V) (w₁ : Sym2 V → ℕ) (δ : Sym2 V → ℤ)
    (w₀ : V → ℕ) (u : V) : mkWeight3 R B v₀ w₁ δ w₀ s(u, v₀) = w₀ u := by
  rw [Sym2.eq_swap]; exact mkWeight3_v0_left R B v₀ w₁ δ w₀ u

omit [Fintype V] in
private lemma mkWeight3_RB (R B : Finset V) (v₀ : V) (hv₀R : v₀ ∉ R) (hv₀B : v₀ ∉ B)
    (w₁ : Sym2 V → ℕ) (δ : Sym2 V → ℤ) (w₀ : V → ℕ) {u v : V} (hu : u ∈ R) (hv : v ∈ B) :
    mkWeight3 R B v₀ w₁ δ w₀ s(u, v) = (2 + δ s(u, v)).toNat := by
  have hu' : u ≠ v₀ := fun h => hv₀R (h ▸ hu)
  have hv' : v ≠ v₀ := fun h => hv₀B (h ▸ hv)
  change (if u = v₀ then _ else if v = v₀ then _ else
    if (u ∈ R ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ R) then _ else _) = _
  simp [hu', hv', hu, hv]

omit [Fintype V] in
private lemma mkWeight3_BR (R B : Finset V) (v₀ : V) (hv₀R : v₀ ∉ R) (hv₀B : v₀ ∉ B)
    (w₁ : Sym2 V → ℕ) (δ : Sym2 V → ℤ) (w₀ : V → ℕ) {v u : V} (hv : v ∈ B) (hu : u ∈ R) :
    mkWeight3 R B v₀ w₁ δ w₀ s(v, u) = (2 + δ s(v, u)).toNat := by
  rw [Sym2.eq_swap, mkWeight3_RB R B v₀ hv₀R hv₀B w₁ δ w₀ hu hv, Sym2.eq_swap]

omit [Fintype V] in
private lemma mkWeight3_BB (R B : Finset V) (hdisj : Disjoint R B) (v₀ : V) (hv₀B : v₀ ∉ B)
    (w₁ : Sym2 V → ℕ) (δ : Sym2 V → ℤ) (w₀ : V → ℕ) {u v : V} (hu : u ∈ B) (hv : v ∈ B) :
    mkWeight3 R B v₀ w₁ δ w₀ s(u, v) = w₁ s(u, v) := by
  have hu' : u ≠ v₀ := fun h => hv₀B (h ▸ hu)
  have hv' : v ≠ v₀ := fun h => hv₀B (h ▸ hv)
  have huR : u ∉ R := Finset.disjoint_right.mp hdisj hu
  have hvR : v ∉ R := Finset.disjoint_right.mp hdisj hv
  change (if u = v₀ then _ else if v = v₀ then _ else
    if (u ∈ R ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ R) then _ else _) = _
  simp [hu', hv', huR, hvR]

omit [Fintype V] in
private lemma mkWeight3_bdd (R B : Finset V) (v₀ : V) (w₁ : Sym2 V → ℕ) (δ : Sym2 V → ℤ)
    (w₀ : V → ℕ) (hw₁ : ∀ e, 1 ≤ w₁ e ∧ w₁ e ≤ 3) (hδ : ∀ e, -1 ≤ δ e ∧ δ e ≤ 1)
    (hw₀ : ∀ u, 1 ≤ w₀ u ∧ w₀ u ≤ 3) (e : Sym2 V) :
    1 ≤ mkWeight3 R B v₀ w₁ δ w₀ e ∧ mkWeight3 R B v₀ w₁ δ w₀ e ≤ 3 := by
  induction e using Sym2.ind with
  | _ u v =>
    have hval : mkWeight3 R B v₀ w₁ δ w₀ s(u, v) =
        if u = v₀ then w₀ v
        else if v = v₀ then w₀ u
        else if (u ∈ R ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ R) then (2 + δ s(u, v)).toNat
        else w₁ s(u, v) := rfl
    rw [hval]
    split_ifs
    · exact hw₀ v
    · exact hw₀ u
    · have hb := hδ s(u, v); omega
    · exact hw₁ s(u, v)

private lemma mkWeight3_wd_B (G : SimpleGraph V) [DecidableRel G.Adj]
    (R B : Finset V) (hdisj : Disjoint R B) (v₀ : V) (hcov : R ∪ B = Finset.univ.erase v₀)
    (w₁ : Sym2 V → ℕ) (δ : Sym2 V → ℤ) (w₀ : V → ℕ) {v : V} (hv : v ∈ B) :
    weightedDegree G (mkWeight3 R B v₀ w₁ δ w₀) v =
      (∑ u ∈ G.neighborFinset v ∩ R, (2 + δ s(v, u)).toNat) +
      (∑ u ∈ G.neighborFinset v ∩ B, w₁ s(v, u)) +
      (if G.Adj v v₀ then w₀ v else 0) := by
  have hv₀not : v₀ ∉ R ∪ B := by rw [hcov]; intro h; exact (Finset.mem_erase.mp h).1 rfl
  have hv₀R : v₀ ∉ R := fun h => hv₀not (Finset.mem_union_left B h)
  have hv₀B : v₀ ∉ B := fun h => hv₀not (Finset.mem_union_right R h)
  rw [weightedDegree_eq_sum_neighborFinset, sum_neighbor_split_three G R B hdisj v₀ hcov]
  congr 1
  · congr 1
    · exact Finset.sum_congr rfl fun u hu =>
        mkWeight3_BR R B v₀ hv₀R hv₀B w₁ δ w₀ hv (Finset.mem_inter.mp hu).2
    · exact Finset.sum_congr rfl fun u hu =>
        mkWeight3_BB R B hdisj v₀ hv₀B w₁ δ w₀ hv (Finset.mem_inter.mp hu).2
  · by_cases h : G.Adj v v₀
    · simp only [h, ↓reduceIte, mkWeight3_v0_right]
    · simp only [h, ↓reduceIte]

private lemma mkWeight3_wd_R (G : SimpleGraph V) [DecidableRel G.Adj]
    (R B : Finset V) (hdisj : Disjoint R B) (hind : ∀ a ∈ R, ∀ b ∈ R, ¬ G.Adj a b)
    (v₀ : V) (hcov : R ∪ B = Finset.univ.erase v₀)
    (w₁ : Sym2 V → ℕ) (δ : Sym2 V → ℤ) (w₀ : V → ℕ) {u : V} (hu : u ∈ R) :
    weightedDegree G (mkWeight3 R B v₀ w₁ δ w₀) u =
      (∑ v ∈ G.neighborFinset u ∩ B, (2 + δ s(u, v)).toNat) +
      (if G.Adj u v₀ then w₀ u else 0) := by
  have hv₀not : v₀ ∉ R ∪ B := by rw [hcov]; intro h; exact (Finset.mem_erase.mp h).1 rfl
  have hv₀R : v₀ ∉ R := fun h => hv₀not (Finset.mem_union_left B h)
  have hv₀B : v₀ ∉ B := fun h => hv₀not (Finset.mem_union_right R h)
  rw [weightedDegree_eq_sum_neighborFinset, sum_neighbor_split_three G R B hdisj v₀ hcov,
    neighbor_inter_indep_eq_empty G R hind hu, Finset.sum_empty, zero_add]
  congr 1
  · exact Finset.sum_congr rfl fun v hv =>
      mkWeight3_RB R B v₀ hv₀R hv₀B w₁ δ w₀ hu (Finset.mem_inter.mp hv).2
  · by_cases h : G.Adj u v₀
    · simp only [h, ↓reduceIte, mkWeight3_v0_right]
    · simp only [h, ↓reduceIte]

private lemma mkWeight3_wd_v0 (G : SimpleGraph V) [DecidableRel G.Adj]
    (R B : Finset V) (hdisj : Disjoint R B) (v₀ : V) (hcov : R ∪ B = Finset.univ.erase v₀)
    (w₁ : Sym2 V → ℕ) (δ : Sym2 V → ℤ) (w₀ : V → ℕ) :
    weightedDegree G (mkWeight3 R B v₀ w₁ δ w₀) v₀ =
      (∑ u ∈ G.neighborFinset v₀ ∩ R, w₀ u) + (∑ v ∈ G.neighborFinset v₀ ∩ B, w₀ v) := by
  rw [weightedDegree_eq_sum_neighborFinset, sum_neighbor_split_three G R B hdisj v₀ hcov]
  have hlo : ¬ G.Adj v₀ v₀ := G.loopless.irrefl v₀
  simp only [hlo, ↓reduceIte, add_zero]
  congr 1
  · exact Finset.sum_congr rfl fun u _ => mkWeight3_v0_left R B v₀ w₁ δ w₀ u
  · exact Finset.sum_congr rfl fun v _ => mkWeight3_v0_left R B v₀ w₁ δ w₀ v

private lemma proper_of_RB_v0 (G : SimpleGraph V) [DecidableRel G.Adj]
    (R B : Finset V) (hind : ∀ a ∈ R, ∀ b ∈ R, ¬ G.Adj a b)
    (v₀ : V) (hcov : R ∪ B = Finset.univ.erase v₀)
    (w : Sym2 V → ℕ) (f : V → ℕ)
    (hf_odd : ∀ v ∈ B, Odd (f v))
    (hf_prop : ∀ u ∈ B, ∀ v ∈ B, G.Adj u v → f u ≠ f v)
    (hB : ∀ v ∈ B, weightedDegree G w v = f v)
    (hR : ∀ u ∈ R, Even (weightedDegree G w u))
    (hv₀ : Even (weightedDegree G w v₀))
    (hNR : ∀ u ∈ G.neighborFinset v₀ ∩ R, weightedDegree G w u ≠ weightedDegree G w v₀) :
    IsVertexColouringWeighting G w := by
  intro a b hadj
  have hmem : ∀ x : V, x = v₀ ∨ x ∈ R ∨ x ∈ B := by
    intro x
    by_cases hx : x = v₀
    · exact Or.inl hx
    · have : x ∈ R ∪ B := by rw [hcov]; exact Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩
      rcases Finset.mem_union.mp this with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  rcases hmem a with rfl | haR | haB <;> rcases hmem b with rfl | hbR | hbB
  · exact absurd hadj (G.loopless.irrefl _)
  · exact (hNR b (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a b).mpr hadj, hbR⟩)).symm
  · rw [hB b hbB]; exact (odd_ne_even (hf_odd b hbB) hv₀).symm
  · exact hNR a (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset b a).mpr ((G.adj_comm a b).mp hadj), haR⟩)
  · exact absurd hadj (hind a haR b hbR)
  · rw [hB b hbB]; exact (odd_ne_even (hf_odd b hbB) (hR a haR)).symm
  · rw [hB a haB]; exact odd_ne_even (hf_odd a haB) hv₀
  · rw [hB a haB]; exact odd_ne_even (hf_odd a haB) (hR b hbR)
  · rw [hB a haB, hB b hbB]; exact hf_prop a haB b hbB hadj

private lemma card_inter_insert_v0 (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Finset V) (v₀ : V) (hv₀R : v₀ ∉ R) (v : V) :
    (G.neighborFinset v ∩ insert v₀ R).card =
      (G.neighborFinset v ∩ R).card + (if G.Adj v v₀ then 1 else 0) := by
  have heq : G.neighborFinset v ∩ insert v₀ R =
      if G.Adj v v₀ then insert v₀ (G.neighborFinset v ∩ R) else G.neighborFinset v ∩ R := by
    by_cases h : G.Adj v v₀
    · simp only [h, ↓reduceIte]
      ext u; simp only [Finset.mem_inter, Finset.mem_insert, G.mem_neighborFinset]
      by_cases hu : u = v₀
      · subst hu; simp [h]
      · simp [hu]
    · simp only [h, ↓reduceIte]
      ext u; simp only [Finset.mem_inter, Finset.mem_insert, G.mem_neighborFinset]
      by_cases hu : u = v₀
      · subst hu; simp [h]
      · simp [hu]
  rw [heq]
  by_cases h : G.Adj v v₀
  · simp only [h, ↓reduceIte]
    have hnot : v₀ ∉ G.neighborFinset v ∩ R := fun hm => hv₀R (Finset.mem_inter.mp hm).2
    rw [Finset.card_insert_of_notMem hnot]
  · simp only [h, ↓reduceIte, add_zero]

/-- Lemma 7: Every graph with a good R-B-partition `(R, B)` covering all vertices admits a
proper `{1, 2, 3}`-weighting in which `R` gets even sums and `B` gets odd sums. -/
private lemma lemma7 (G : SimpleGraph V) [DecidableRel G.Adj]
    (R B : Finset V) (hgood : IsGoodRBPart G R B) (hcov : R ∪ B = Finset.univ) :
    ∃ w : Sym2 V → ℕ,
      (∀ e, 1 ≤ w e ∧ w e ≤ 3) ∧
      IsVertexColouringWeighting G w ∧
      (∀ v, Even (weightedDegree G w v) ↔ v ∈ R) := by
  have hRB := hgood.1
  let h : V → ℕ := fun v => 2 * (G.neighborFinset v ∩ R).card
  obtain ⟨w₁, f, hw₁, hf_odd, hf_prop, hf_eq⟩ :=
    lemma3_subset G B h (fun v _ => ⟨(G.neighborFinset v ∩ R).card, by simp only [h]; omega⟩)
  let α : V → ℤ := fun v => if hv : v ∈ B then (hf_eq v hv).choose else 0
  have hα_spec : ∀ v ∈ B, (α v = 1 ∨ α v = -1) ∧
      ((∑ u ∈ G.neighborFinset v ∩ B, w₁ s(v, u) : ℕ) : ℤ) + (h v : ℤ) + α v = (f v : ℤ) := by
    intro v hv; simp only [α, hv, ↓reduceDIte]; exact (hf_eq v hv).choose_spec
  have hfiltB : B.filter (fun v => α v ≠ 0) = B := by
    ext v; simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro hv; rcases (hα_spec v hv).1 with h1 | h1 <;> omega
  have hpar : Even ((∅ : Finset V).card + (B.filter (fun v => α v ≠ 0)).card) := by
    rw [Finset.card_empty, zero_add, hfiltB]; exact hgood.2
  obtain ⟨δ, hδ_bdd, hδ_sum, hδ_par⟩ := lemma5_bipartite G R B hRB α
    (fun v hv => by rcases (hα_spec v hv).1 with h1 | h1; exact Or.inr (Or.inr h1); exact Or.inl h1)
    ∅ (Finset.empty_subset R) hpar
  let w := mkWeight2 R B w₁ δ
  have hwd_B : ∀ v ∈ B, weightedDegree G w v = f v := by
    intro v hv
    rw [weightedDegree_eq_sum_neighborFinset, sum_neighbor_split_two G R B hRB.1 hcov]
    have h1 : ∑ u ∈ G.neighborFinset v ∩ R, w s(v, u) =
        ∑ u ∈ G.neighborFinset v ∩ R, (2 + δ s(v, u)).toNat :=
      Finset.sum_congr rfl fun u hu => mkWeight2_BR R B w₁ δ hv (Finset.mem_inter.mp hu).2
    have h2 : ∑ u ∈ G.neighborFinset v ∩ B, w s(v, u) =
        ∑ u ∈ G.neighborFinset v ∩ B, w₁ s(v, u) :=
      Finset.sum_congr rfl fun u hu => mkWeight2_BB R B hRB.1 w₁ δ hv (Finset.mem_inter.mp hu).2
    rw [h1, h2]
    have hZ : (((∑ u ∈ G.neighborFinset v ∩ R, (2 + δ s(v, u)).toNat) +
        ∑ u ∈ G.neighborFinset v ∩ B, w₁ s(v, u) : ℕ) : ℤ) = (f v : ℤ) := by
      rw [Nat.cast_add, sum_toNat_two_add δ hδ_bdd, hδ_sum v hv]
      have heq := (hα_spec v hv).2
      simp only [h, Nat.cast_mul, Nat.cast_ofNat] at heq
      omega
    exact Int.ofNat.inj hZ
  have hwd_R : ∀ u ∈ R, Even (weightedDegree G w u) := by
    intro u hu
    rw [weightedDegree_eq_sum_neighborFinset, sum_neighbor_split_two G R B hRB.1 hcov,
      neighbor_inter_indep_eq_empty G R hRB.2.1 hu, Finset.sum_empty, zero_add]
    have h1 : ∑ v ∈ G.neighborFinset u ∩ B, w s(u, v) =
        ∑ v ∈ G.neighborFinset u ∩ B, (2 + δ s(u, v)).toNat :=
      Finset.sum_congr rfl fun v hv => mkWeight2_RB R B w₁ δ hu (Finset.mem_inter.mp hv).2
    rw [h1]
    have hp := hδ_par u hu
    simp only [Finset.notMem_empty, ↓reduceIte] at hp
    rw [← sum_toNat_two_add_eq δ hδ_bdd] at hp
    exact Nat.even_iff.mpr (by omega)
  refine ⟨w, mkWeight2_bdd R B w₁ δ hw₁ hδ_bdd, ?_, ?_⟩
  · intro u v hadj
    have hu : u ∈ R ∨ u ∈ B := Finset.mem_union.mp (hcov ▸ Finset.mem_univ u)
    have hv : v ∈ R ∨ v ∈ B := Finset.mem_union.mp (hcov ▸ Finset.mem_univ v)
    rcases hu with huR | huB <;> rcases hv with hvR | hvB
    · exact absurd hadj (hRB.2.1 u huR v hvR)
    · rw [hwd_B v hvB]; exact (odd_ne_even (hf_odd v hvB) (hwd_R u huR)).symm
    · rw [hwd_B u huB]; exact odd_ne_even (hf_odd u huB) (hwd_R v hvR)
    · rw [hwd_B u huB, hwd_B v hvB]; exact hf_prop u huB v hvB hadj
  · intro v
    constructor
    · intro hev
      by_contra hvR
      have hvB : v ∈ B := by
        rcases Finset.mem_union.mp (hcov ▸ Finset.mem_univ v) with h1 | h1
        · exact absurd h1 hvR
        · exact h1
      rw [hwd_B v hvB] at hev
      exact absurd rfl (odd_ne_even (hf_odd v hvB) hev)
    · exact hwd_R v

/-- Combinatorial subset-avoidance lemma: for `r ≥ 2`, `b : ℤ`, and `a : Fin r → ℤ`, there exists
`x : Fin r → {1, 3}` such that `a i + x i ≠ b + ∑ j, x j` for all `i`. -/
private lemma combinatorial_subset_avoidance {r : ℕ} (hr : 2 ≤ r) (b : ℤ) (a : Fin r → ℤ) :
    ∃ x : Fin r → ℤ,
      (∀ i, x i = 1 ∨ x i = 3) ∧
      (∀ i, a i + x i ≠ b + ∑ j, x j) := by
  let m : ℕ → ℤ := fun t => b + (r : ℤ) + 2 * (t : ℤ) - 3
  let C : ℕ → Finset (Fin r) := fun t => Finset.univ.filter (fun i => a i = m t)
  have hC_disj : ∀ s t, s ≠ t → Disjoint (C s) (C t) := by
    intro s t hne
    rw [Finset.disjoint_left]
    intro i hs ht
    have h1 := (Finset.mem_filter.mp hs).2
    have h2 := (Finset.mem_filter.mp ht).2
    have hmeq : m s = m t := h1.symm.trans h2
    simp only [m] at hmeq
    exact hne (by omega)
  have hC_sum_le : ∀ S : Finset ℕ, ∑ t ∈ S, (C t).card ≤ r := by
    intro S
    have hpw : Set.PairwiseDisjoint (S : Set ℕ) C := fun s _ t _ hne => hC_disj s t hne
    have hbi : (S.biUnion C).card = ∑ t ∈ S, (C t).card := Finset.card_biUnion hpw
    rw [← hbi]
    calc (S.biUnion C).card ≤ (Finset.univ : Finset (Fin r)).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = r := by simp
  have hex_k : ∃ k ≤ r, (C (k + 1)).card ≤ k ∧ (C k).card ≤ r - k := by
    by_contra hall
    push Not at hall
    have hfail : ∀ k ≤ r, k < (C (k + 1)).card ∨ r - k < (C k).card := by
      intro k hk
      by_cases h1 : (C (k + 1)).card ≤ k
      · exact Or.inr (hall k hk h1)
      · exact Or.inl (by omega)
    have hCr_pos : 1 ≤ (C r).card := by
      have hle : (C (r + 1)).card ≤ r := by
        calc (C (r + 1)).card ≤ (Finset.univ : Finset (Fin r)).card :=
              Finset.card_le_card (Finset.subset_univ _)
          _ = r := by simp
      rcases hfail r le_rfl with h | h <;> omega
    have hex_bad : ∃ k, r < k + (C k).card := ⟨r, by omega⟩
    let kStar := Nat.find hex_bad
    have hkStar_spec : r < kStar + (C kStar).card := Nat.find_spec hex_bad
    have hkStar_le : kStar ≤ r := Nat.find_min' hex_bad (by omega)
    have hkStar_pos : 1 ≤ kStar := by
      by_contra h0
      have hk0 : kStar = 0 := by omega
      have hC0 : (C 0).card ≤ r := by
        calc (C 0).card ≤ (Finset.univ : Finset (Fin r)).card :=
              Finset.card_le_card (Finset.subset_univ _)
          _ = r := by simp
      rw [hk0] at hkStar_spec; omega
    have hCt_ge : ∀ t, 1 ≤ t → t ≤ kStar → t ≤ (C t).card := by
      intro t ht1 htk
      have hlt : t - 1 < kStar := by omega
      have hnot : ¬ (r < (t - 1) + (C (t - 1)).card) := Nat.find_min hex_bad hlt
      have hle : (C (t - 1)).card ≤ r - (t - 1) := by omega
      have hf := hfail (t - 1) (by omega)
      have heq : t - 1 + 1 = t := by omega
      rw [heq] at hf
      rcases hf with h1 | h2 <;> omega
    by_cases hk1 : kStar = 1
    · have hC1 : r ≤ (C 1).card := by rw [hk1] at hkStar_spec; omega
      have hsum := hC_sum_le {1, r}
      have hne : (1 : ℕ) ≠ r := by omega
      rw [Finset.sum_pair hne] at hsum
      omega
    · by_cases hk2 : kStar = 2
      · have hC1 : 1 ≤ (C 1).card := hCt_ge 1 le_rfl (by omega)
        have hC2_ge2 : 2 ≤ (C 2).card := hCt_ge 2 (by omega) (by omega)
        have hC2_spec : r < 2 + (C 2).card := hk2 ▸ hkStar_spec
        by_cases hr2 : r = 2
        · have hsum := hC_sum_le {1, 2}
          rw [Finset.sum_pair (by omega : (1 : ℕ) ≠ 2)] at hsum
          omega
        · have hsum := hC_sum_le ({1, 2, r} : Finset ℕ)
          have h12 : (1 : ℕ) ∉ ({2, r} : Finset ℕ) := by simp; omega
          have h2r : (2 : ℕ) ≠ r := by omega
          rw [Finset.sum_insert h12, Finset.sum_pair h2r] at hsum
          omega
      · have hk3 : 3 ≤ kStar := by omega
        have hsum_tri : ∀ n, 2 ≤ n → n + 1 ≤ ∑ t ∈ Finset.Icc 1 n, t := by
          intro n hn
          induction n with
          | zero => omega
          | succ m ih =>
            by_cases hm : m = 1
            · subst hm; decide
            · have hm2 : 2 ≤ m := by omega
              have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
              have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
                ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              rw [hIcc, Finset.sum_insert hnot]
              have := ih hm2; omega
        have hsum := hC_sum_le (Finset.Icc 1 kStar)
        have hIcc : Finset.Icc 1 kStar = insert kStar (Finset.Icc 1 (kStar - 1)) := by
          ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : kStar ∉ Finset.Icc 1 (kStar - 1) := by simp; omega
        rw [hIcc, Finset.sum_insert hnot] at hsum
        have hrest : ∑ t ∈ Finset.Icc 1 (kStar - 1), t ≤
            ∑ t ∈ Finset.Icc 1 (kStar - 1), (C t).card :=
          Finset.sum_le_sum fun t ht =>
            hCt_ge t (Finset.mem_Icc.mp ht).1 (by have := (Finset.mem_Icc.mp ht).2; omega)
        have htri := hsum_tri (kStar - 1) (by omega)
        omega
  obtain ⟨k, hkr, hCk1, hCk⟩ := hex_k
  let Rset : Finset (Fin r) := (Finset.univ \ C k) \ C (k + 1)
  have hRcard : k - (C (k + 1)).card ≤ Rset.card := by
    have hdisj := hC_disj k (k + 1) (by omega)
    have hsub1 : C k ⊆ Finset.univ := Finset.subset_univ _
    have hsub2 : C (k + 1) ⊆ Finset.univ \ C k := by
      intro i hi
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, Finset.disjoint_right.mp hdisj hi⟩
    have hc1 : (Finset.univ \ C k).card = r - (C k).card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub1]; simp
    have hc2 : Rset.card = (Finset.univ \ C k).card - (C (k + 1)).card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub2]
    omega
  obtain ⟨Q, hQR, hQcard⟩ := Finset.exists_subset_card_eq hRcard
  let P : Finset (Fin r) := C (k + 1) ∪ Q
  have hdisjPQ : Disjoint (C (k + 1)) Q := by
    rw [Finset.disjoint_left]
    intro i hi1 hiQ
    exact (Finset.mem_sdiff.mp (hQR hiQ)).2 hi1
  have hPcard : P.card = k := by
    rw [Finset.card_union_of_disjoint hdisjPQ, hQcard]; omega
  have hdisjPCk : Disjoint P (C k) := by
    rw [Finset.disjoint_left]
    intro i hiP hiCk
    rcases Finset.mem_union.mp hiP with h1 | h2
    · exact Finset.disjoint_left.mp (hC_disj (k + 1) k (by omega)) h1 hiCk
    · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hQR h2)).1).2 hiCk
  let x : Fin r → ℤ := fun i => if i ∈ P then 3 else 1
  have hsum_x : ∑ j : Fin r, x j = (r : ℤ) + 2 * (k : ℤ) := by
    have hrew : ∀ j : Fin r, x j = 1 + if j ∈ P then (2 : ℤ) else 0 := by
      intro j; simp only [x]; split_ifs <;> omega
    calc ∑ j : Fin r, x j
        = ∑ j : Fin r, (1 + if j ∈ P then (2 : ℤ) else 0) :=
          Finset.sum_congr rfl fun j _ => hrew j
      _ = (∑ _j : Fin r, (1 : ℤ)) + ∑ j : Fin r, (if j ∈ P then (2 : ℤ) else 0) :=
          Finset.sum_add_distrib
      _ = (r : ℤ) + 2 * (P.card : ℤ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
            ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
            Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ = (r : ℤ) + 2 * (k : ℤ) := by rw [hPcard]
  refine ⟨x, fun i => by simp only [x]; split_ifs <;> simp, fun i heq => ?_⟩
  rw [hsum_x] at heq
  by_cases hiP : i ∈ P
  · simp only [x, hiP, ↓reduceIte] at heq
    have hiCk : i ∈ C k := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simp only [m]; omega⟩
    exact Finset.disjoint_left.mp hdisjPCk hiP hiCk
  · simp only [x, hiP, ↓reduceIte] at heq
    have hiCk1 : i ∈ C (k + 1) := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by
      simp only [m]; push_cast; omega⟩
    exact hiP (Finset.mem_union_left Q hiCk1)

/-- Lemma 8: Good R-B-partition on `V \ {v₀}` where `v₀` has `≥ 2` neighbors in `R`, and either
`deg_R(v₀)` is even or `deg_B(v₀) ≥ 1`. -/
private lemma lemma8 (G : SimpleGraph V) [DecidableRel G.Adj]
    (R B : Finset V) (v₀ : V) (hgood : IsGoodRBPart G R B)
    (hcov : R ∪ B = Finset.univ.erase v₀)
    (hdegR : 2 ≤ (G.neighborFinset v₀ ∩ R).card)
    (hcond : Even (G.neighborFinset v₀ ∩ R).card ∨ 1 ≤ (G.neighborFinset v₀ ∩ B).card) :
    ∃ w : Sym2 V → ℕ, (∀ e, 1 ≤ w e ∧ w e ≤ 3) ∧ IsVertexColouringWeighting G w := by
  have hRB := hgood.1
  have hv₀not : v₀ ∉ R ∪ B := by rw [hcov]; intro h; exact (Finset.mem_erase.mp h).1 rfl
  have hv₀R : v₀ ∉ R := fun h => hv₀not (Finset.mem_union_left B h)
  let N_R := G.neighborFinset v₀ ∩ R
  let N_B := G.neighborFinset v₀ ∩ B
  let h : V → ℕ := fun v => 2 * (G.neighborFinset v ∩ insert v₀ R).card
  obtain ⟨w₁, f, hw₁, hf_odd, hf_prop, hf_eq⟩ :=
    lemma3_subset G B h (fun v _ => ⟨(G.neighborFinset v ∩ insert v₀ R).card, by simp only [h]; omega⟩)
  let α : V → ℤ := fun v => if hv : v ∈ B then (hf_eq v hv).choose else 0
  have hα_spec : ∀ v ∈ B, (α v = 1 ∨ α v = -1) ∧
      ((∑ u ∈ G.neighborFinset v ∩ B, w₁ s(v, u) : ℕ) : ℤ) + (h v : ℤ) + α v = (f v : ℤ) := by
    intro v hv; simp only [α, hv, ↓reduceDIte]; exact (hf_eq v hv).choose_spec
  have hcore : ∀ (δ : Sym2 V → ℤ) (wB : V → ℕ),
      (∀ e, -1 ≤ δ e ∧ δ e ≤ 1) →
      (∀ v ∈ B, 1 ≤ wB v ∧ wB v ≤ 3) →
      (∀ v ∈ B, (∑ u ∈ G.neighborFinset v ∩ R, δ s(v, u)) +
        (if G.Adj v v₀ then (wB v : ℤ) else 0) =
        (if G.Adj v v₀ then 2 else 0) + α v) →
      (∀ u ∈ R, (∑ v ∈ G.neighborFinset u ∩ B, (2 + δ s(u, v))) % 2 =
        if u ∈ N_R then 1 else 0) →
      (((∑ v ∈ N_B, wB v : ℕ) : ℤ) + (N_R.card : ℤ)) % 2 = 0 →
      ∃ w : Sym2 V → ℕ, (∀ e, 1 ≤ w e ∧ w e ≤ 3) ∧ IsVertexColouringWeighting G w := by
    intro δ wB hδ_bdd hwB_bdd hδ_B hδ_R hpar_v0
    let e : Fin N_R.card ≃ N_R := (Finset.equivFin N_R).symm
    let a : Fin N_R.card → ℤ := fun i =>
      ((∑ v ∈ G.neighborFinset (e i : V) ∩ B, (2 + δ s((e i : V), v)).toNat : ℕ) : ℤ)
    let b : ℤ := ((∑ v ∈ N_B, wB v : ℕ) : ℤ)
    obtain ⟨x, hx_val, hx_avoid⟩ := combinatorial_subset_avoidance hdegR b a
    let w₀ : V → ℕ := fun u =>
      if hu : u ∈ N_R then (x (e.symm ⟨u, hu⟩)).toNat
      else if u ∈ B then wB u else 2
    have hw₀_bdd : ∀ u, 1 ≤ w₀ u ∧ w₀ u ≤ 3 := by
      intro u; simp only [w₀]
      split_ifs with h1 h2
      · rcases hx_val (e.symm ⟨u, h1⟩) with hx | hx <;> omega
      · exact hwB_bdd u h2
      · omega
    let w := mkWeight3 R B v₀ w₁ δ w₀
    have hwd_B : ∀ v ∈ B, weightedDegree G w v = f v := by
      intro v hv
      rw [mkWeight3_wd_B G R B hRB.1 v₀ hcov w₁ δ w₀ hv]
      have hvnotR : v ∉ N_R := fun hm =>
        Finset.disjoint_right.mp hRB.1 hv (Finset.mem_inter.mp hm).2
      have hw0v : w₀ v = wB v := by simp [w₀, hvnotR, hv]
      rw [hw0v]
      have hZ : (((∑ u ∈ G.neighborFinset v ∩ R, (2 + δ s(v, u)).toNat) +
          (∑ u ∈ G.neighborFinset v ∩ B, w₁ s(v, u)) +
          (if G.Adj v v₀ then wB v else 0) : ℕ) : ℤ) = (f v : ℤ) := by
        rw [Nat.cast_add, Nat.cast_add, sum_toNat_two_add δ hδ_bdd]
        have hB' := hδ_B v hv
        have heq := (hα_spec v hv).2
        have hcard := card_inter_insert_v0 G R v₀ hv₀R v
        simp only [h, hcard, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] at heq
        by_cases hadj : G.Adj v v₀ <;>
          simp only [hadj, ↓reduceIte, Nat.cast_one, Nat.cast_zero] at hB' heq ⊢ <;> omega
      exact Int.ofNat.inj hZ
    have hwd_R : ∀ u ∈ R, Even (weightedDegree G w u) := by
      intro u hu
      rw [mkWeight3_wd_R G R B hRB.1 hRB.2.1 v₀ hcov w₁ δ w₀ hu]
      have hp := hδ_R u hu
      rw [← sum_toNat_two_add_eq δ hδ_bdd] at hp
      by_cases hadj : G.Adj u v₀
      · have huNR : u ∈ N_R :=
          Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v₀ u).mpr ((G.adj_comm u v₀).mp hadj), hu⟩
        simp only [hadj, ↓reduceIte]
        simp only [huNR, ↓reduceIte] at hp
        have hw0u : w₀ u = (x (e.symm ⟨u, huNR⟩)).toNat := by simp [w₀, huNR]
        rw [hw0u]
        rcases hx_val (e.symm ⟨u, huNR⟩) with hx | hx <;> exact Nat.even_iff.mpr (by omega)
      · have huNR : u ∉ N_R := fun hm =>
          hadj ((G.adj_comm v₀ u).mp ((G.mem_neighborFinset v₀ u).mp (Finset.mem_inter.mp hm).1))
        simp only [hadj, ↓reduceIte, add_zero]
        simp only [huNR, ↓reduceIte] at hp
        exact Nat.even_iff.mpr (by omega)
    have hsum_NR : ((∑ u ∈ N_R, w₀ u : ℕ) : ℤ) = ∑ j : Fin N_R.card, x j := by
      calc ((∑ u ∈ N_R, w₀ u : ℕ) : ℤ)
          = ∑ u ∈ N_R, (w₀ u : ℤ) := by push_cast; rfl
        _ = ∑ u : N_R, (w₀ u.1 : ℤ) := (Finset.sum_attach N_R (fun u => (w₀ u : ℤ))).symm
        _ = ∑ j : Fin N_R.card, (w₀ (e j).1 : ℤ) :=
            (Equiv.sum_comp e (fun u : N_R => (w₀ u.1 : ℤ))).symm
        _ = ∑ j : Fin N_R.card, x j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            have hj : (e j).1 ∈ N_R := (e j).2
            simp only [w₀, hj, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
            rcases hx_val j with hx | hx <;> omega
    have hsum_NB : ∑ v ∈ N_B, w₀ v = ∑ v ∈ N_B, wB v := by
      refine Finset.sum_congr rfl fun v hv => ?_
      have hvB : v ∈ B := (Finset.mem_inter.mp hv).2
      have hvNR : v ∉ N_R := fun hm => Finset.disjoint_right.mp hRB.1 hvB (Finset.mem_inter.mp hm).2
      simp [w₀, hvNR, hvB]
    have hwd_v0_Z : (weightedDegree G w v₀ : ℤ) = b + ∑ j : Fin N_R.card, x j := by
      rw [mkWeight3_wd_v0 G R B hRB.1 v₀ hcov w₁ δ w₀]
      change (((∑ u ∈ N_R, w₀ u) + (∑ v ∈ N_B, w₀ v) : ℕ) : ℤ) = _
      rw [hsum_NB, Nat.cast_add, hsum_NR]; ring
    have hwd_v0_even : Even (weightedDegree G w v₀) := by
      have hx_mod : (∑ j : Fin N_R.card, x j) % 2 = (N_R.card : ℤ) % 2 := by
        have hstep : ∀ (S : Finset (Fin N_R.card)),
            (∑ j ∈ S, x j) % 2 = (S.card : ℤ) % 2 := by
          intro S
          induction S using Finset.induction with
          | empty => simp
          | @insert j t hj ih =>
            rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj]
            rcases hx_val j with hx | hx <;> omega
        simpa using hstep Finset.univ
      exact Nat.even_iff.mpr (by omega)
    refine ⟨w, mkWeight3_bdd R B v₀ w₁ δ w₀ hw₁ hδ_bdd hw₀_bdd,
      proper_of_RB_v0 G R B hRB.2.1 v₀ hcov w f hf_odd hf_prop hwd_B hwd_R hwd_v0_even ?_⟩
    intro u huNR heq
    have huR : u ∈ R := (Finset.mem_inter.mp huNR).2
    have hadj : G.Adj u v₀ :=
      (G.adj_comm v₀ u).mp ((G.mem_neighborFinset v₀ u).mp (Finset.mem_inter.mp huNR).1)
    have huNR' : u ∈ N_R := huNR
    let idx := e.symm ⟨u, huNR'⟩
    have heidx : (e idx : V) = u := congrArg Subtype.val (e.apply_symm_apply ⟨u, huNR'⟩)
    have hwd_u_Z : (weightedDegree G w u : ℤ) = a idx + x idx := by
      rw [mkWeight3_wd_R G R B hRB.1 hRB.2.1 v₀ hcov w₁ δ w₀ huR]
      have hw0u : w₀ u = (x idx).toNat := by simp only [w₀, huNR', ↓reduceDIte, idx]
      simp only [hadj, ↓reduceIte, hw0u, Nat.cast_add]
      have hxcast : ((x idx).toNat : ℤ) = x idx := by rcases hx_val idx with hx | hx <;> omega
      rw [hxcast]; dsimp only [a]; rw [heidx]
    have hEqZ : (weightedDegree G w u : ℤ) = (weightedDegree G w v₀ : ℤ) := congrArg _ heq
    rw [hwd_u_Z, hwd_v0_Z] at hEqZ
    exact hx_avoid idx hEqZ
  by_cases hevR : Even N_R.card
  · have hfiltB : B.filter (fun v => α v ≠ 0) = B := by
      ext v; simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro hv; rcases (hα_spec v hv).1 with h1 | h1 <;> omega
    have hpar : Even (N_R.card + (B.filter (fun v => α v ≠ 0)).card) := by
      rw [hfiltB]; exact hevR.add hgood.2
    obtain ⟨δ, hδ_bdd, hδ_sum, hδ_par⟩ := lemma5_bipartite G R B hRB α
      (fun v hv => by rcases (hα_spec v hv).1 with h1 | h1; exact Or.inr (Or.inr h1); exact Or.inl h1)
      N_R Finset.inter_subset_right hpar
    refine hcore δ (fun _ => 2) hδ_bdd (fun _ _ => by omega) ?_ hδ_par ?_
    · intro v hv; rw [hδ_sum v hv]; split_ifs <;> omega
    · rw [Finset.sum_const, smul_eq_mul]
      rw [Nat.even_iff] at hevR; push_cast; omega
  · have hoddR : Odd N_R.card := Nat.not_even_iff_odd.mp hevR
    have hdegB : 1 ≤ N_B.card := by rcases hcond with h1 | h1; exact absurd h1 hevR; exact h1
    obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp (by omega : 0 < N_B.card)
    have hb₀B : b₀ ∈ B := (Finset.mem_inter.mp hb₀).2
    let α' : V → ℤ := fun v => if v = b₀ then 0 else α v
    have hfiltB : B.filter (fun v => α' v ≠ 0) = B.erase b₀ := by
      ext v; simp only [Finset.mem_filter, Finset.mem_erase, α']
      by_cases hvb : v = b₀
      · simp [hvb]
      · simp only [hvb, ↓reduceIte]
        constructor
        · intro h; exact ⟨hvb, h.1⟩
        · intro h; exact ⟨h.2, by rcases (hα_spec v h.2).1 with h1 | h1 <;> omega⟩
    have hpar : Even (N_R.card + (B.filter (fun v => α' v ≠ 0)).card) := by
      rw [hfiltB, Finset.card_erase_of_mem hb₀B]
      have h1 := Nat.odd_iff.mp hoddR
      have h2 := Nat.even_iff.mp hgood.2
      have h3 : 1 ≤ B.card := Finset.card_pos.mpr ⟨b₀, hb₀B⟩
      exact Nat.even_iff.mpr (by omega)
    obtain ⟨δ, hδ_bdd, hδ_sum, hδ_par⟩ := lemma5_bipartite G R B hRB α'
      (fun v hv => by
        by_cases hvb : v = b₀
        · simp [α', hvb]
        · simp only [α', hvb, ↓reduceIte]
          rcases (hα_spec v hv).1 with h1 | h1; exact Or.inr (Or.inr h1); exact Or.inl h1)
      N_R Finset.inter_subset_right hpar
    let wB : V → ℕ := fun v => if v = b₀ then (2 + α b₀).toNat else 2
    refine hcore δ wB hδ_bdd ?_ ?_ hδ_par ?_
    · intro v _
      by_cases hvb : v = b₀
      · simp only [wB, hvb, ↓reduceIte]
        rcases (hα_spec b₀ hb₀B).1 with h1 | h1 <;> omega
      · simp [wB, hvb]
    · intro v hv
      rw [hδ_sum v hv]
      by_cases hvb : v = b₀
      · subst hvb
        have hadj : G.Adj v v₀ :=
          (G.adj_comm v₀ v).mp ((G.mem_neighborFinset v₀ v).mp (Finset.mem_inter.mp hb₀).1)
        simp only [α', wB, hadj, ↓reduceIte]
        rcases (hα_spec v hv).1 with h1 | h1 <;> omega
      · simp only [α', wB, hvb, ↓reduceIte]
        split_ifs <;> omega
    · have hsplit := Finset.add_sum_erase N_B wB hb₀
      have hrest : ∑ v ∈ N_B.erase b₀, wB v = 2 * (N_B.erase b₀).card := by
        calc ∑ v ∈ N_B.erase b₀, wB v
            = ∑ _v ∈ N_B.erase b₀, 2 :=
              Finset.sum_congr rfl fun v hv => by simp [wB, Finset.ne_of_mem_erase hv]
          _ = 2 * (N_B.erase b₀).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      rw [← hsplit, hrest]
      simp only [wB, ↓reduceIte]
      have h1 := Nat.odd_iff.mp hoddR
      rcases (hα_spec b₀ hb₀B).1 with ha | ha <;> omega

/-- Lemma 8B (B-Extension Lemma): handles the odd-`ℓ` even-`|B|` case where `x` has even `≥ 2`
neighbors in `R`, no neighbors in `B`, and `y` has no neighbors in `R`. -/
private lemma lemma8b (G : SimpleGraph V) [DecidableRel G.Adj]
    (R B : Finset V) (x y : V) (hxy : G.Adj x y)
    (hgood : IsGoodRBPart G R B)
    (hcov : R ∪ B = (Finset.univ.erase x).erase y)
    (hdegRx : 2 ≤ (G.neighborFinset x ∩ R).card)
    (hevRx : Even (G.neighborFinset x ∩ R).card)
    (hnoBx : G.neighborFinset x ∩ B = ∅)
    (hnoRy : G.neighborFinset y ∩ R = ∅) :
    ∃ w : Sym2 V → ℕ, (∀ e, 1 ≤ w e ∧ w e ≤ 3) ∧ IsVertexColouringWeighting G w := by
  have hRB := hgood.1
  have hxy_ne : x ≠ y := G.ne_of_adj hxy
  have hxnot : x ∉ R ∪ B := by
    rw [hcov]; intro h; exact (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
  have hynot : y ∉ R ∪ B := by rw [hcov]; intro h; exact (Finset.mem_erase.mp h).1 rfl
  have hyR : y ∉ R := fun h => hynot (Finset.mem_union_left B h)
  have hyB : y ∉ B := fun h => hynot (Finset.mem_union_right R h)
  let B' := insert y B
  have hdisj' : Disjoint R B' := Finset.disjoint_insert_right.mpr ⟨hyR, hRB.1⟩
  have hcov' : R ∪ B' = Finset.univ.erase x := by
    ext u
    simp only [B', Finset.mem_union, Finset.mem_insert, Finset.mem_erase, Finset.mem_univ, and_true]
    have hcu : u ∈ R ∨ u ∈ B ↔ u ≠ y ∧ u ≠ x := by
      have := Finset.ext_iff.mp hcov u
      simpa [Finset.mem_union, Finset.mem_erase] using this
    by_cases huy : u = y
    · subst huy; simp [hxy_ne.symm]
    · simp only [huy, false_or]; rw [hcu]; simp [huy]
  let h : V → ℕ := fun v => if v = y then 2 else 2 * (G.neighborFinset v ∩ R).card
  have hh : ∀ v ∈ B', Even (h v) := by
    intro v _
    by_cases hvy : v = y
    · simp [h, hvy]
    · simp only [h, hvy, ↓reduceIte]; exact ⟨(G.neighborFinset v ∩ R).card, by omega⟩
  obtain ⟨w₁, f, hw₁, hf_odd, hf_prop, hf_eq⟩ := lemma3_subset G B' h hh
  let α : V → ℤ := fun v => if hv : v ∈ B' then (hf_eq v hv).choose else 0
  have hα_spec : ∀ v ∈ B', (α v = 1 ∨ α v = -1) ∧
      ((∑ u ∈ G.neighborFinset v ∩ B', w₁ s(v, u) : ℕ) : ℤ) + (h v : ℤ) + α v = (f v : ℤ) := by
    intro v hv; simp only [α, hv, ↓reduceDIte]; exact (hf_eq v hv).choose_spec
  let N_Rx := G.neighborFinset x ∩ R
  have hfiltB : B.filter (fun v => α v ≠ 0) = B := by
    ext v; simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro hv
    rcases (hα_spec v (Finset.mem_insert_of_mem hv)).1 with h1 | h1 <;> omega
  have hpar : Even (N_Rx.card + (B.filter (fun v => α v ≠ 0)).card) := by
    rw [hfiltB]; exact hevRx.add hgood.2
  obtain ⟨δ, hδ_bdd, hδ_sum, hδ_par⟩ := lemma5_bipartite G R B hRB α
    (fun v hv => by
      rcases (hα_spec v (Finset.mem_insert_of_mem hv)).1 with h1 | h1
      · exact Or.inr (Or.inr h1)
      · exact Or.inl h1)
    N_Rx Finset.inter_subset_right hpar
  let r := N_Rx.card
  have hr2 : 2 ≤ r := hdegRx
  let c : ℕ := if (2 + α y).toNat + 1 * r = f y then 3 else 1
  have hc_val : c = 1 ∨ c = 3 := by simp only [c]; split_ifs <;> simp
  have hc_avoid : (2 + α y).toNat + c * r ≠ f y := by
    simp only [c]; split_ifs with h1 <;> omega
  let w₀ : V → ℕ := fun u => if u = y then (2 + α y).toNat else c
  have hw₀_bdd : ∀ u, 1 ≤ w₀ u ∧ w₀ u ≤ 3 := by
    intro u; simp only [w₀]
    split_ifs
    · rcases (hα_spec y (Finset.mem_insert_self y B)).1 with h1 | h1 <;> omega
    · rcases hc_val with h1 | h1 <;> omega
  let w := mkWeight3 R B' x w₁ δ w₀
  have hwd_B' : ∀ v ∈ B', weightedDegree G w v = f v := by
    intro v hv
    rw [mkWeight3_wd_B G R B' hdisj' x hcov' w₁ δ w₀ hv]
    by_cases hvy : v = y
    · subst hvy
      rw [hnoRy, Finset.sum_empty, zero_add]
      have hyx : G.Adj v x := (G.adj_comm x v).mp hxy
      simp only [hyx, w₀, ↓reduceIte]
      have heq := (hα_spec v hv).2
      simp only [h, ↓reduceIte] at heq
      have hαy := (hα_spec v hv).1
      have hZ : (((∑ u ∈ G.neighborFinset v ∩ B', w₁ s(v, u)) + (2 + α v).toNat : ℕ) : ℤ) =
          (f v : ℤ) := by
        rw [Nat.cast_add]; rcases hαy with h1 | h1 <;> omega
      exact Int.ofNat.inj hZ
    · have hvB : v ∈ B := Finset.mem_of_mem_insert_of_ne hv hvy
      have hnotadj : ¬ G.Adj v x := by
        intro hadj
        have : v ∈ G.neighborFinset x ∩ B :=
          Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x v).mpr ((G.adj_comm v x).mp hadj), hvB⟩
        rw [hnoBx] at this; exact Finset.notMem_empty v this
      simp only [hnotadj, ↓reduceIte, add_zero]
      have hZ : (((∑ u ∈ G.neighborFinset v ∩ R, (2 + δ s(v, u)).toNat) +
          ∑ u ∈ G.neighborFinset v ∩ B', w₁ s(v, u) : ℕ) : ℤ) = (f v : ℤ) := by
        rw [Nat.cast_add, sum_toNat_two_add δ hδ_bdd, hδ_sum v hvB]
        have heq := (hα_spec v hv).2
        simp only [h, hvy, ↓reduceIte, Nat.cast_mul, Nat.cast_ofNat] at heq
        omega
      exact Int.ofNat.inj hZ
  have hwd_R : ∀ u ∈ R, Even (weightedDegree G w u) := by
    intro u hu
    rw [mkWeight3_wd_R G R B' hdisj' hRB.2.1 x hcov' w₁ δ w₀ hu]
    have hinter_eq : G.neighborFinset u ∩ B' = G.neighborFinset u ∩ B := by
      ext v
      simp only [B', Finset.mem_inter, Finset.mem_insert, G.mem_neighborFinset]
      by_cases hvy : v = y
      · subst hvy
        have hnot : ¬ G.Adj u v := by
          intro hadj
          have : u ∈ G.neighborFinset v ∩ R :=
            Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v u).mpr ((G.adj_comm u v).mp hadj), hu⟩
          rw [hnoRy] at this; exact Finset.notMem_empty u this
        simp [hnot]
      · simp [hvy]
    rw [hinter_eq]
    have hp := hδ_par u hu
    rw [← sum_toNat_two_add_eq δ hδ_bdd] at hp
    have huy : u ≠ y := fun h => hyR (h ▸ hu)
    by_cases hadj : G.Adj u x
    · have huNR : u ∈ N_Rx :=
        Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x u).mpr ((G.adj_comm u x).mp hadj), hu⟩
      simp only [hadj, w₀, huy, ↓reduceIte]
      simp only [huNR, ↓reduceIte] at hp
      rcases hc_val with h1 | h1 <;> exact Nat.even_iff.mpr (by omega)
    · have huNR : u ∉ N_Rx := fun hm =>
        hadj ((G.adj_comm x u).mp ((G.mem_neighborFinset x u).mp (Finset.mem_inter.mp hm).1))
      simp only [hadj, ↓reduceIte, add_zero]
      simp only [huNR, ↓reduceIte] at hp
      exact Nat.even_iff.mpr (by omega)
  have hwd_x : weightedDegree G w x = c * r + (2 + α y).toNat := by
    rw [mkWeight3_wd_v0 G R B' hdisj' x hcov' w₁ δ w₀]
    have h1 : ∑ u ∈ N_Rx, w₀ u = c * r := by
      calc ∑ u ∈ N_Rx, w₀ u
          = ∑ _u ∈ N_Rx, c := Finset.sum_congr rfl fun u hu => by
              have huy : u ≠ y := fun h => hyR (h ▸ (Finset.mem_inter.mp hu).2)
              simp [w₀, huy]
        _ = c * r := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hNB' : G.neighborFinset x ∩ B' = {y} := by
      ext v
      simp only [B', Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, G.mem_neighborFinset]
      by_cases hvy : v = y
      · subst hvy; simp [hxy]
      · simp only [hvy, false_or, iff_false, not_and]
        intro hadj hvB
        have : v ∈ G.neighborFinset x ∩ B :=
          Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x v).mpr hadj, hvB⟩
        rw [hnoBx] at this; exact Finset.notMem_empty v this
    rw [h1, hNB', Finset.sum_singleton]
    simp [w₀]
  have hwd_x_odd : Odd (weightedDegree G w x) := by
    rw [hwd_x]
    have hre : r % 2 = 0 := Nat.even_iff.mp hevRx
    rcases hc_val with hc | hc <;> rw [hc] <;>
      rcases (hα_spec y (Finset.mem_insert_self y B)).1 with h1 | h1 <;>
      exact Nat.odd_iff.mpr (by omega)
  refine ⟨w, mkWeight3_bdd R B' x w₁ δ w₀ hw₁ hδ_bdd hw₀_bdd, ?_⟩
  intro a b hadj
  have hmem : ∀ z : V, z = x ∨ z ∈ R ∨ z ∈ B' := by
    intro z
    by_cases hz : z = x
    · exact Or.inl hz
    · have : z ∈ R ∪ B' := by rw [hcov']; exact Finset.mem_erase.mpr ⟨hz, Finset.mem_univ z⟩
      rcases Finset.mem_union.mp this with h1 | h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h1)
  rcases hmem a with rfl | haR | haB <;> rcases hmem b with rfl | hbR | hbB
  · exact absurd hadj (G.loopless.irrefl _)
  · exact odd_ne_even hwd_x_odd (hwd_R b hbR)
  · have hby : b = y := by
      by_contra hne
      have hbB0 : b ∈ B := Finset.mem_of_mem_insert_of_ne hbB hne
      have : b ∈ G.neighborFinset a ∩ B :=
        Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a b).mpr hadj, hbB0⟩
      rw [hnoBx] at this; exact Finset.notMem_empty b this
    subst hby; rw [hwd_x, hwd_B' b hbB]; omega
  · exact (odd_ne_even hwd_x_odd (hwd_R a haR)).symm
  · exact absurd hadj (hRB.2.1 a haR b hbR)
  · rw [hwd_B' b hbB]; exact (odd_ne_even (hf_odd b hbB) (hwd_R a haR)).symm
  · have hay : a = y := by
      by_contra hne
      have haB0 : a ∈ B := Finset.mem_of_mem_insert_of_ne haB hne
      have : a ∈ G.neighborFinset b ∩ B :=
        Finset.mem_inter.mpr ⟨(G.mem_neighborFinset b a).mpr ((G.adj_comm a b).mp hadj), haB0⟩
      rw [hnoBx] at this; exact Finset.notMem_empty a this
    subst hay; rw [hwd_x, hwd_B' a haB]; omega
  · rw [hwd_B' a haB]; exact odd_ne_even (hf_odd a haB) (hwd_R b hbR)
  · rw [hwd_B' a haB, hwd_B' b hbB]; exact hf_prop a haB b hbB hadj

/-- Lemma 9: Good R-B-partition on `V \ {v₀}` with unique `R`-neighbor `u₀` of `v₀` and two
distinct `B`-neighbors `w₀, w_k` of `v₀` connected in `G(R \ {u₀}, B)`. -/
private lemma lemma9 (G : SimpleGraph V) [DecidableRel G.Adj]
    (R B : Finset V) (v₀ u₀ w₀ w_k : V)
    (hgood : IsGoodRBPart G R B)
    (hcov : R ∪ B = Finset.univ.erase v₀)
    (hNR : G.neighborFinset v₀ ∩ R = {u₀})
    (hw₀ : w₀ ∈ G.neighborFinset v₀ ∩ B)
    (hwk : w_k ∈ G.neighborFinset v₀ ∩ B)
    (hwne : w₀ ≠ w_k)
    (L : List V) (hnd : L.Nodup) (hW : IsWalk (BipAdj G (R.erase u₀) B) L)
    (hH : L.head? = some w₀) (hL : L.getLast? = some w_k) :
    ∃ w : Sym2 V → ℕ, (∀ e, 1 ≤ w e ∧ w e ≤ 3) ∧ IsVertexColouringWeighting G w := by
  have hRB := hgood.1
  have hv₀not : v₀ ∉ R ∪ B := by rw [hcov]; intro h; exact (Finset.mem_erase.mp h).1 rfl
  have hv₀R : v₀ ∉ R := fun h => hv₀not (Finset.mem_union_left B h)
  have hu₀_mem : u₀ ∈ G.neighborFinset v₀ ∩ R := hNR ▸ Finset.mem_singleton_self u₀
  have hu₀R : u₀ ∈ R := (Finset.mem_inter.mp hu₀_mem).2
  have hv₀u₀ : G.Adj v₀ u₀ := (G.mem_neighborFinset v₀ u₀).mp (Finset.mem_inter.mp hu₀_mem).1
  have hw₀B : w₀ ∈ B := (Finset.mem_inter.mp hw₀).2
  have hwkB : w_k ∈ B := (Finset.mem_inter.mp hwk).2
  have hv₀w₀ : G.Adj v₀ w₀ := (G.mem_neighborFinset v₀ w₀).mp (Finset.mem_inter.mp hw₀).1
  have hv₀wk : G.Adj v₀ w_k := (G.mem_neighborFinset v₀ w_k).mp (Finset.mem_inter.mp hwk).1
  have hu₀_ne_w₀ : u₀ ≠ w₀ := fun h => Finset.disjoint_left.mp hRB.1 hu₀R (h ▸ hw₀B)
  have hu₀_ne_wk : u₀ ≠ w_k := fun h => Finset.disjoint_left.mp hRB.1 hu₀R (h ▸ hwkB)
  let h : V → ℕ := fun v => 2 * (G.neighborFinset v ∩ insert v₀ R).card
  obtain ⟨w₁, f, hw₁, hf_odd, hf_prop, hf_eq⟩ :=
    lemma3_subset G B h (fun v _ => ⟨(G.neighborFinset v ∩ insert v₀ R).card, by simp only [h]; omega⟩)
  let α : V → ℤ := fun v => if hv : v ∈ B then (hf_eq v hv).choose else 0
  have hα_spec : ∀ v ∈ B, (α v = 1 ∨ α v = -1) ∧
      ((∑ u ∈ G.neighborFinset v ∩ B, w₁ s(v, u) : ℕ) : ℤ) + (h v : ℤ) + α v = (f v : ℤ) := by
    intro v hv; simp only [α, hv, ↓reduceDIte]; exact (hf_eq v hv).choose_spec
  have hbuild : ∀ (δ : Sym2 V → ℤ) (w₀f : V → ℕ) (R_odd : Finset V),
      (∀ e, -1 ≤ δ e ∧ δ e ≤ 1) →
      (∀ u, 1 ≤ w₀f u ∧ w₀f u ≤ 3) →
      (∀ v ∈ B, (∑ u ∈ G.neighborFinset v ∩ R, δ s(v, u)) +
        (if G.Adj v v₀ then (w₀f v : ℤ) else 0) =
        (if G.Adj v v₀ then 2 else 0) + α v) →
      (∀ u ∈ R, (∑ v ∈ G.neighborFinset u ∩ B, (2 + δ s(u, v))) % 2 =
        if u ∈ R_odd then 1 else 0) →
      (∀ u ∈ R, u ≠ u₀ → u ∉ R_odd) →
      ((w₀f u₀ : ℤ) + (if u₀ ∈ R_odd then 1 else 0)) % 2 = 0 →
      Even (weightedDegree G (mkWeight3 R B v₀ w₁ δ w₀f) v₀) →
      weightedDegree G (mkWeight3 R B v₀ w₁ δ w₀f) u₀ ≠
        weightedDegree G (mkWeight3 R B v₀ w₁ δ w₀f) v₀ →
      ∃ w : Sym2 V → ℕ, (∀ e, 1 ≤ w e ∧ w e ≤ 3) ∧ IsVertexColouringWeighting G w := by
    intro δ w₀f R_odd hδ_bdd hw₀f_bdd hδ_B hδ_R hRodd_u0 hu0_par hv0_ev hneq
    let w := mkWeight3 R B v₀ w₁ δ w₀f
    refine ⟨w, mkWeight3_bdd R B v₀ w₁ δ w₀f hw₁ hδ_bdd hw₀f_bdd,
      proper_of_RB_v0 G R B hRB.2.1 v₀ hcov w f hf_odd hf_prop ?_ ?_ hv0_ev ?_⟩
    · intro v hv
      rw [mkWeight3_wd_B G R B hRB.1 v₀ hcov w₁ δ w₀f hv]
      have hZ : (((∑ u ∈ G.neighborFinset v ∩ R, (2 + δ s(v, u)).toNat) +
          (∑ u ∈ G.neighborFinset v ∩ B, w₁ s(v, u)) +
          (if G.Adj v v₀ then w₀f v else 0) : ℕ) : ℤ) = (f v : ℤ) := by
        rw [Nat.cast_add, Nat.cast_add, sum_toNat_two_add δ hδ_bdd]
        have hB' := hδ_B v hv
        have heq := (hα_spec v hv).2
        have hcard := card_inter_insert_v0 G R v₀ hv₀R v
        simp only [h, hcard, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] at heq
        by_cases hadj : G.Adj v v₀ <;>
          simp only [hadj, ↓reduceIte, Nat.cast_one, Nat.cast_zero] at hB' heq ⊢ <;> omega
      exact Int.ofNat.inj hZ
    · intro u hu
      rw [mkWeight3_wd_R G R B hRB.1 hRB.2.1 v₀ hcov w₁ δ w₀f hu]
      have hp := hδ_R u hu
      rw [← sum_toNat_two_add_eq δ hδ_bdd] at hp
      by_cases hu0 : u = u₀
      · subst hu0
        have hadj : G.Adj u v₀ := (G.adj_comm v₀ u).mp hv₀u₀
        simp only [hadj, ↓reduceIte]
        by_cases hm : u ∈ R_odd
        · simp only [hm, ↓reduceIte] at hp hu0_par
          exact Nat.even_iff.mpr (by omega)
        · simp only [hm, ↓reduceIte] at hp hu0_par
          exact Nat.even_iff.mpr (by omega)
      · have hnotadj : ¬ G.Adj u v₀ := by
          intro hadj
          have : u ∈ G.neighborFinset v₀ ∩ R :=
            Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v₀ u).mpr ((G.adj_comm u v₀).mp hadj), hu⟩
          rw [hNR, Finset.mem_singleton] at this; exact hu0 this
        have hnotodd : u ∉ R_odd := hRodd_u0 u hu hu0
        simp only [hnotadj, ↓reduceIte, add_zero]
        simp only [hnotodd, ↓reduceIte] at hp
        exact Nat.even_iff.mpr (by omega)
    · intro u hu; rw [hNR, Finset.mem_singleton] at hu; subst hu; exact hneq
  let N_B := G.neighborFinset v₀ ∩ B
  by_cases hsame : α w₀ = α w_k
  · let α₁ : V → ℤ := fun v => if v = w₀ ∨ v = w_k then 0 else α v
    have hfilt : B.filter (fun v => α₁ v ≠ 0) = (B.erase w₀).erase w_k := by
      ext v; simp only [Finset.mem_filter, Finset.mem_erase]
      by_cases h1 : v = w₀
      · simp [α₁, h1]
      · by_cases h2 : v = w_k
        · simp [α₁, h2]
        · simp only [α₁, h1, h2, or_self, ↓reduceIte]
          constructor
          · intro hm; exact ⟨h2, h1, hm.1⟩
          · intro hm; exact ⟨hm.2.2, by rcases (hα_spec v hm.2.2).1 with h | h <;> omega⟩
    have hpar₁ : Even ((∅ : Finset V).card + (B.filter (fun v => α₁ v ≠ 0)).card) := by
      rw [Finset.card_empty, zero_add, hfilt]
      have hwk_e : w_k ∈ B.erase w₀ := Finset.mem_erase.mpr ⟨hwne.symm, hwkB⟩
      rw [Finset.card_erase_of_mem hwk_e, Finset.card_erase_of_mem hw₀B]
      have hge2 : 2 ≤ B.card := by
        have h1 := Finset.card_pos.mpr ⟨w_k, hwk_e⟩
        rw [Finset.card_erase_of_mem hw₀B] at h1; omega
      have hev := Nat.even_iff.mp hgood.2
      exact Nat.even_iff.mpr (by omega)
    obtain ⟨δ₁, δ₂, hδ₁_bdd, hδ₂_bdd, hδ₁_sum, hδ₂_sum, hδ₁_par, hδ₂_par, hagree_u0⟩ :=
      lemma5_path_flip G R B hRB u₀ hu₀R w₀ w_k hw₀B hwkB hwne L hnd hW hH hL α₁ α
        (fun v hv h1 h2 => ⟨by simp [α₁, h1, h2], by simp [α₁, h1, h2, (hα_spec v hv).1]⟩)
        (Or.inl ⟨by simp [α₁], (hα_spec w₀ hw₀B).1⟩)
        (Or.inl ⟨by simp [α₁], (hα_spec w_k hwkB).1⟩)
        ∅ (Finset.empty_subset R) hpar₁
    let w₀₁ : V → ℕ := fun u =>
      if u = w₀ then (2 + α w₀).toNat else if u = w_k then (2 + α w_k).toNat else 2
    let w₀₂ : V → ℕ := fun _ => 2
    have hw₀₁_bdd : ∀ u, 1 ≤ w₀₁ u ∧ w₀₁ u ≤ 3 := by
      intro u; simp only [w₀₁]
      split_ifs
      · rcases (hα_spec w₀ hw₀B).1 with h1 | h1 <;> omega
      · rcases (hα_spec w_k hwkB).1 with h1 | h1 <;> omega
      · omega
    let wa := mkWeight3 R B v₀ w₁ δ₁ w₀₁
    let wb := mkWeight3 R B v₀ w₁ δ₂ w₀₂
    have hu₀_eq : weightedDegree G wa u₀ = weightedDegree G wb u₀ := by
      rw [mkWeight3_wd_R G R B hRB.1 hRB.2.1 v₀ hcov w₁ δ₁ w₀₁ hu₀R,
          mkWeight3_wd_R G R B hRB.1 hRB.2.1 v₀ hcov w₁ δ₂ w₀₂ hu₀R]
      congr 1
      · refine Finset.sum_congr rfl fun v hv => ?_
        have hvB := (Finset.mem_inter.mp hv).2
        have hadj := (G.mem_neighborFinset u₀ v).mp (Finset.mem_inter.mp hv).1
        rw [hagree_u0 v hvB hadj]
      · simp [w₀₁, w₀₂, hu₀_ne_w₀, hu₀_ne_wk]
    have hw₀_NB : w₀ ∈ N_B := hw₀
    have hwk_NB : w_k ∈ N_B := hwk
    have hsum_NB1 : ((∑ v ∈ N_B, w₀₁ v : ℕ) : ℤ) =
        2 * (N_B.card : ℤ) + α w₀ + α w_k := by
      have hwk_e : w_k ∈ N_B.erase w₀ := Finset.mem_erase.mpr ⟨hwne.symm, hwk_NB⟩
      have hs1 := Finset.add_sum_erase N_B w₀₁ hw₀_NB
      have hs2 := Finset.add_sum_erase (N_B.erase w₀) w₀₁ hwk_e
      have hrest : ∑ v ∈ (N_B.erase w₀).erase w_k, w₀₁ v =
          2 * ((N_B.erase w₀).erase w_k).card := by
        calc ∑ v ∈ (N_B.erase w₀).erase w_k, w₀₁ v
            = ∑ _v ∈ (N_B.erase w₀).erase w_k, 2 :=
              Finset.sum_congr rfl fun v hv => by
                have h2 := Finset.ne_of_mem_erase hv
                have h1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hv)
                simp [w₀₁, h1, h2]
          _ = 2 * ((N_B.erase w₀).erase w_k).card := by
              rw [Finset.sum_const, smul_eq_mul, mul_comm]
      have hcard_e : ((N_B.erase w₀).erase w_k).card + 2 = N_B.card := by
        rw [Finset.card_erase_of_mem hwk_e, Finset.card_erase_of_mem hw₀_NB]
        have hpos := Finset.card_pos.mpr ⟨w_k, hwk_e⟩
        rw [Finset.card_erase_of_mem hw₀_NB] at hpos; omega
      have hw01_w0 : w₀₁ w₀ = (2 + α w₀).toNat := by simp [w₀₁]
      have hw01_wk : w₀₁ w_k = (2 + α w_k).toNat := by simp [w₀₁, hwne.symm]
      have hNat : ∑ v ∈ N_B, w₀₁ v =
          (2 + α w₀).toNat + (2 + α w_k).toNat + 2 * ((N_B.erase w₀).erase w_k).card := by
        omega
      rw [hNat]; push_cast
      rcases (hα_spec w₀ hw₀B).1 with h1 | h1 <;> rcases (hα_spec w_k hwkB).1 with h2 | h2 <;> omega
    have hwd_v0_a : (weightedDegree G wa v₀ : ℤ) = 2 + 2 * (N_B.card : ℤ) + α w₀ + α w_k := by
      rw [mkWeight3_wd_v0 G R B hRB.1 v₀ hcov w₁ δ₁ w₀₁, hNR, Finset.sum_singleton]
      change ((w₀₁ u₀ + ∑ v ∈ N_B, w₀₁ v : ℕ) : ℤ) = _
      rw [Nat.cast_add, hsum_NB1]; simp [w₀₁, hu₀_ne_w₀, hu₀_ne_wk]; ring
    have hwd_v0_b : (weightedDegree G wb v₀ : ℤ) = 2 + 2 * (N_B.card : ℤ) := by
      rw [mkWeight3_wd_v0 G R B hRB.1 v₀ hcov w₁ δ₂ w₀₂, hNR, Finset.sum_singleton]
      change ((w₀₂ u₀ + ∑ v ∈ N_B, w₀₂ v : ℕ) : ℤ) = _
      have h2 : ∑ _v ∈ N_B, (2 : ℕ) = 2 * N_B.card := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
      simp only [w₀₂]; rw [h2]; push_cast; ring
    have hdiff : weightedDegree G wa v₀ ≠ weightedDegree G wb v₀ := by
      intro heq
      have hZ : (weightedDegree G wa v₀ : ℤ) = (weightedDegree G wb v₀ : ℤ) := congrArg _ heq
      rw [hwd_v0_a, hwd_v0_b] at hZ
      rcases (hα_spec w₀ hw₀B).1 with h1 | h1 <;> omega
    by_cases hne_a : weightedDegree G wa u₀ ≠ weightedDegree G wa v₀
    · refine hbuild δ₁ w₀₁ ∅ hδ₁_bdd hw₀₁_bdd ?_ hδ₁_par (fun _ _ _ => Finset.notMem_empty _) ?_ ?_ hne_a
      · intro v hv; rw [hδ₁_sum v hv]
        by_cases h1 : v = w₀
        · subst h1
          have hadj : G.Adj v v₀ := (G.adj_comm v₀ v).mp hv₀w₀
          simp only [α₁, w₀₁, hadj, true_or, ↓reduceIte]
          rcases (hα_spec v hv).1 with h | h <;> omega
        · by_cases h2 : v = w_k
          · subst h2
            have hadj : G.Adj v v₀ := (G.adj_comm v₀ v).mp hv₀wk
            simp only [α₁, w₀₁, hadj, h1, or_true, ↓reduceIte]
            rcases (hα_spec v hv).1 with h | h <;> omega
          · simp only [α₁, w₀₁, h1, h2, or_self, ↓reduceIte]; split_ifs <;> omega
      · simp [w₀₁, hu₀_ne_w₀, hu₀_ne_wk]
      · change Even (weightedDegree G wa v₀)
        exact Nat.even_iff.mpr (by rcases (hα_spec w₀ hw₀B).1 with h1 | h1 <;> omega)
    · have hwa_eq : weightedDegree G wa u₀ = weightedDegree G wa v₀ := not_not.mp hne_a
      have hne_b : weightedDegree G wb u₀ ≠ weightedDegree G wb v₀ := by
        rw [← hu₀_eq, hwa_eq]; exact hdiff
      refine hbuild δ₂ w₀₂ ∅ hδ₂_bdd (fun _ => by simp [w₀₂]) ?_ hδ₂_par
        (fun _ _ _ => Finset.notMem_empty _) (by simp [w₀₂]) ?_ hne_b
      · intro v hv; rw [hδ₂_sum v hv]; simp only [w₀₂]; split_ifs <;> omega
      · change Even (weightedDegree G wb v₀)
        exact Nat.even_iff.mpr (by omega)
  · -- Case α w₀ ≠ α w_k
    let α₁ : V → ℤ := fun v => if v = w₀ then 0 else α v
    let α₂ : V → ℤ := fun v => if v = w_k then 0 else α v
    have hfilt : B.filter (fun v => α₁ v ≠ 0) = B.erase w₀ := by
      ext v; simp only [Finset.mem_filter, Finset.mem_erase, α₁]
      by_cases h1 : v = w₀
      · simp [h1]
      · simp only [h1, ↓reduceIte]
        constructor
        · intro hm; exact ⟨h1, hm.1⟩
        · intro hm; exact ⟨hm.2, by rcases (hα_spec v hm.2).1 with h | h <;> omega⟩
    have hpar₁ : Even (({u₀} : Finset V).card + (B.filter (fun v => α₁ v ≠ 0)).card) := by
      rw [Finset.card_singleton, hfilt, Finset.card_erase_of_mem hw₀B]
      have hpos : 1 ≤ B.card := Finset.card_pos.mpr ⟨w₀, hw₀B⟩
      have hev := Nat.even_iff.mp hgood.2
      exact Nat.even_iff.mpr (by omega)
    obtain ⟨δ₁, δ₂, hδ₁_bdd, hδ₂_bdd, hδ₁_sum, hδ₂_sum, hδ₁_par, hδ₂_par, hagree_u0⟩ :=
      lemma5_path_flip G R B hRB u₀ hu₀R w₀ w_k hw₀B hwkB hwne L hnd hW hH hL α₁ α₂
        (fun v hv h1 h2 => ⟨by simp [α₁, α₂, h1, h2], by simp [α₁, h1, (hα_spec v hv).1]⟩)
        (Or.inl ⟨by simp [α₁], by simp [α₂, hwne, (hα_spec w₀ hw₀B).1]⟩)
        (Or.inr ⟨by simp [α₁, hwne.symm, (hα_spec w_k hwkB).1], by simp [α₂]⟩)
        {u₀} (Finset.singleton_subset_iff.mpr hu₀R) hpar₁
    let w₀₁ : V → ℕ := fun u => if u = w₀ then (2 + α w₀).toNat else if u = u₀ then 1 else 2
    let w₀₂ : V → ℕ := fun u => if u = w_k then (2 + α w_k).toNat else if u = u₀ then 1 else 2
    have hw₀₁_bdd : ∀ u, 1 ≤ w₀₁ u ∧ w₀₁ u ≤ 3 := by
      intro u; simp only [w₀₁]; split_ifs
      · rcases (hα_spec w₀ hw₀B).1 with h1 | h1 <;> omega
      · omega
      · omega
    have hw₀₂_bdd : ∀ u, 1 ≤ w₀₂ u ∧ w₀₂ u ≤ 3 := by
      intro u; simp only [w₀₂]; split_ifs
      · rcases (hα_spec w_k hwkB).1 with h1 | h1 <;> omega
      · omega
      · omega
    let wa := mkWeight3 R B v₀ w₁ δ₁ w₀₁
    let wb := mkWeight3 R B v₀ w₁ δ₂ w₀₂
    have hu₀_eq : weightedDegree G wa u₀ = weightedDegree G wb u₀ := by
      rw [mkWeight3_wd_R G R B hRB.1 hRB.2.1 v₀ hcov w₁ δ₁ w₀₁ hu₀R,
          mkWeight3_wd_R G R B hRB.1 hRB.2.1 v₀ hcov w₁ δ₂ w₀₂ hu₀R]
      congr 1
      · refine Finset.sum_congr rfl fun v hv => ?_
        have hvB := (Finset.mem_inter.mp hv).2
        have hadj := (G.mem_neighborFinset u₀ v).mp (Finset.mem_inter.mp hv).1
        rw [hagree_u0 v hvB hadj]
      · simp [w₀₁, w₀₂, hu₀_ne_w₀, hu₀_ne_wk]
    have hw₀_NB : w₀ ∈ N_B := hw₀
    have hwk_NB : w_k ∈ N_B := hwk
    have hwd_v0_a : (weightedDegree G wa v₀ : ℤ) = 1 + 2 * (N_B.card : ℤ) + α w₀ := by
      rw [mkWeight3_wd_v0 G R B hRB.1 v₀ hcov w₁ δ₁ w₀₁, hNR, Finset.sum_singleton]
      change ((w₀₁ u₀ + ∑ v ∈ N_B, w₀₁ v : ℕ) : ℤ) = _
      have hs := Finset.add_sum_erase N_B w₀₁ hw₀_NB
      have hrest : ∑ v ∈ N_B.erase w₀, w₀₁ v = 2 * (N_B.erase w₀).card := by
        calc ∑ v ∈ N_B.erase w₀, w₀₁ v
            = ∑ _v ∈ N_B.erase w₀, 2 := Finset.sum_congr rfl fun v hv => by
                have hne1 := Finset.ne_of_mem_erase hv
                have hvB := (Finset.mem_inter.mp (Finset.mem_of_mem_erase hv)).2
                have hne2 : v ≠ u₀ := fun h => Finset.disjoint_right.mp hRB.1 hvB (h ▸ hu₀R)
                simp [w₀₁, hne1, hne2]
          _ = 2 * (N_B.erase w₀).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      have hce : (N_B.erase w₀).card + 1 = N_B.card := by
        rw [Finset.card_erase_of_mem hw₀_NB]; have := Finset.card_pos.mpr ⟨w₀, hw₀_NB⟩; omega
      have hNat : w₀₁ u₀ + ∑ v ∈ N_B, w₀₁ v =
          1 + (2 + α w₀).toNat + 2 * (N_B.erase w₀).card := by
        have h1 : w₀₁ u₀ = 1 := by simp [w₀₁, hu₀_ne_w₀]
        have h2 : w₀₁ w₀ = (2 + α w₀).toNat := by simp [w₀₁]
        omega
      rw [hNat]; push_cast
      rcases (hα_spec w₀ hw₀B).1 with h1 | h1 <;> omega
    have hwd_v0_b : (weightedDegree G wb v₀ : ℤ) = 1 + 2 * (N_B.card : ℤ) + α w_k := by
      rw [mkWeight3_wd_v0 G R B hRB.1 v₀ hcov w₁ δ₂ w₀₂, hNR, Finset.sum_singleton]
      change ((w₀₂ u₀ + ∑ v ∈ N_B, w₀₂ v : ℕ) : ℤ) = _
      have hs := Finset.add_sum_erase N_B w₀₂ hwk_NB
      have hrest : ∑ v ∈ N_B.erase w_k, w₀₂ v = 2 * (N_B.erase w_k).card := by
        calc ∑ v ∈ N_B.erase w_k, w₀₂ v
            = ∑ _v ∈ N_B.erase w_k, 2 := Finset.sum_congr rfl fun v hv => by
                have hne1 := Finset.ne_of_mem_erase hv
                have hvB := (Finset.mem_inter.mp (Finset.mem_of_mem_erase hv)).2
                have hne2 : v ≠ u₀ := fun h => Finset.disjoint_right.mp hRB.1 hvB (h ▸ hu₀R)
                simp [w₀₂, hne1, hne2]
          _ = 2 * (N_B.erase w_k).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      have hce : (N_B.erase w_k).card + 1 = N_B.card := by
        rw [Finset.card_erase_of_mem hwk_NB]; have := Finset.card_pos.mpr ⟨w_k, hwk_NB⟩; omega
      have hNat : w₀₂ u₀ + ∑ v ∈ N_B, w₀₂ v =
          1 + (2 + α w_k).toNat + 2 * (N_B.erase w_k).card := by
        have h1 : w₀₂ u₀ = 1 := by simp [w₀₂, hu₀_ne_wk]
        have h2 : w₀₂ w_k = (2 + α w_k).toNat := by simp [w₀₂]
        omega
      rw [hNat]; push_cast
      rcases (hα_spec w_k hwkB).1 with h1 | h1 <;> omega
    have hdiff : weightedDegree G wa v₀ ≠ weightedDegree G wb v₀ := by
      intro heq
      have hZ : (weightedDegree G wa v₀ : ℤ) = (weightedDegree G wb v₀ : ℤ) := congrArg _ heq
      rw [hwd_v0_a, hwd_v0_b] at hZ
      exact hsame (by omega)
    by_cases hne_a : weightedDegree G wa u₀ ≠ weightedDegree G wa v₀
    · refine hbuild δ₁ w₀₁ {u₀} hδ₁_bdd hw₀₁_bdd ?_ hδ₁_par
        (fun u _ hne => by simp [hne]) (by simp [w₀₁, hu₀_ne_w₀]) ?_ hne_a
      · intro v hv; rw [hδ₁_sum v hv]
        by_cases h1 : v = w₀
        · subst h1
          have hadj : G.Adj v v₀ := (G.adj_comm v₀ v).mp hv₀w₀
          simp only [α₁, w₀₁, hadj, ↓reduceIte]
          rcases (hα_spec v hv).1 with h | h <;> omega
        · have hvne : v ≠ u₀ := fun h => Finset.disjoint_right.mp hRB.1 hv (h ▸ hu₀R)
          simp only [α₁, w₀₁, h1, hvne, ↓reduceIte]; split_ifs <;> omega
      · change Even (weightedDegree G wa v₀)
        exact Nat.even_iff.mpr (by rcases (hα_spec w₀ hw₀B).1 with h1 | h1 <;> omega)
    · have hwa_eq : weightedDegree G wa u₀ = weightedDegree G wa v₀ := not_not.mp hne_a
      have hne_b : weightedDegree G wb u₀ ≠ weightedDegree G wb v₀ := by
        rw [← hu₀_eq, hwa_eq]; exact hdiff
      refine hbuild δ₂ w₀₂ {u₀} hδ₂_bdd hw₀₂_bdd ?_ hδ₂_par
        (fun u _ hne => by simp [hne]) (by simp [w₀₂, hu₀_ne_wk]) ?_ hne_b
      · intro v hv; rw [hδ₂_sum v hv]
        by_cases h1 : v = w_k
        · subst h1
          have hadj : G.Adj v v₀ := (G.adj_comm v₀ v).mp hv₀wk
          simp only [α₂, w₀₂, hadj, ↓reduceIte]
          rcases (hα_spec v hv).1 with h | h <;> omega
        · have hvne : v ≠ u₀ := fun h => Finset.disjoint_right.mp hRB.1 hv (h ▸ hu₀R)
          simp only [α₂, w₀₂, h1, hvne, ↓reduceIte]; split_ifs <;> omega
      · change Even (weightedDegree G wb v₀)
        exact Nat.even_iff.mpr (by rcases (hα_spec w_k hwkB).1 with h1 | h1 <;> omega)

/-- Lemma 9B (Triangle Lemma): Good R-B-partition on `V \ {v₀}` with unique `R`-neighbor `u₀`
of `v₀` and a common neighbor `b₁ ∈ B` of `v₀` and `u₀`. -/
private lemma lemma9b (G : SimpleGraph V) [DecidableRel G.Adj]
    (R B : Finset V) (v₀ u₀ b₁ : V)
    (hgood : IsGoodRBPart G R B)
    (hcov : R ∪ B = Finset.univ.erase v₀)
    (hNR : G.neighborFinset v₀ ∩ R = {u₀})
    (hb₁B : b₁ ∈ B) (hv₀b₁ : G.Adj v₀ b₁) (hu₀b₁ : G.Adj u₀ b₁) :
    ∃ w : Sym2 V → ℕ, (∀ e, 1 ≤ w e ∧ w e ≤ 3) ∧ IsVertexColouringWeighting G w := by
  have hRB := hgood.1
  have hv₀not : v₀ ∉ R ∪ B := by rw [hcov]; intro h; exact (Finset.mem_erase.mp h).1 rfl
  have hv₀R : v₀ ∉ R := fun h => hv₀not (Finset.mem_union_left B h)
  have hu₀_mem : u₀ ∈ G.neighborFinset v₀ ∩ R := hNR ▸ Finset.mem_singleton_self u₀
  have hu₀R : u₀ ∈ R := (Finset.mem_inter.mp hu₀_mem).2
  have hv₀u₀ : G.Adj v₀ u₀ := (G.mem_neighborFinset v₀ u₀).mp (Finset.mem_inter.mp hu₀_mem).1
  have hu₀_ne_b₁ : u₀ ≠ b₁ := fun h => Finset.disjoint_left.mp hRB.1 hu₀R (h ▸ hb₁B)
  let h : V → ℕ := fun v => 2 * (G.neighborFinset v ∩ insert v₀ R).card
  obtain ⟨w₁, f, hw₁, hf_odd, hf_prop, hf_eq⟩ :=
    lemma3_subset G B h (fun v _ => ⟨(G.neighborFinset v ∩ insert v₀ R).card, by simp only [h]; omega⟩)
  let α : V → ℤ := fun v => if hv : v ∈ B then (hf_eq v hv).choose else 0
  have hα_spec : ∀ v ∈ B, (α v = 1 ∨ α v = -1) ∧
      ((∑ u ∈ G.neighborFinset v ∩ B, w₁ s(v, u) : ℕ) : ℤ) + (h v : ℤ) + α v = (f v : ℤ) := by
    intro v hv; simp only [α, hv, ↓reduceDIte]; exact (hf_eq v hv).choose_spec
  obtain ⟨δ, hδ_bdd, hδ_sum, hδ_par, hδ_edge⟩ :=
    lemma5_edge_prescribe G R B hgood α (fun v hv => (hα_spec v hv).1) u₀ b₁ hu₀R hb₁B
  let wa := mkWeight3 R B v₀ w₁ δ (fun _ => 2)
  have hwa_B : ∀ v ∈ B, weightedDegree G wa v = f v := by
    intro v hv
    rw [mkWeight3_wd_B G R B hRB.1 v₀ hcov w₁ δ (fun _ => 2) hv]
    have hZ : (((∑ u ∈ G.neighborFinset v ∩ R, (2 + δ s(v, u)).toNat) +
        (∑ u ∈ G.neighborFinset v ∩ B, w₁ s(v, u)) +
        (if G.Adj v v₀ then 2 else 0) : ℕ) : ℤ) = (f v : ℤ) := by
      rw [Nat.cast_add, Nat.cast_add, sum_toNat_two_add δ hδ_bdd, hδ_sum v hv]
      have heq := (hα_spec v hv).2
      have hcard := card_inter_insert_v0 G R v₀ hv₀R v
      simp only [h, hcard, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] at heq
      by_cases hadj : G.Adj v v₀ <;>
        simp only [hadj, ↓reduceIte, Nat.cast_one, Nat.cast_zero] at heq ⊢ <;> omega
    exact Int.ofNat.inj hZ
  have hwa_R : ∀ u ∈ R, Even (weightedDegree G wa u) := by
    intro u hu
    rw [mkWeight3_wd_R G R B hRB.1 hRB.2.1 v₀ hcov w₁ δ (fun _ => 2) hu]
    have hp := hδ_par u hu
    rw [← sum_toNat_two_add_eq δ hδ_bdd] at hp
    by_cases hadj : G.Adj u v₀ <;> simp only [hadj, ↓reduceIte] <;> exact Nat.even_iff.mpr (by omega)
  let N_B := G.neighborFinset v₀ ∩ B
  have hwa_v0_Z : (weightedDegree G wa v₀ : ℤ) = 2 + 2 * (N_B.card : ℤ) := by
    rw [mkWeight3_wd_v0 G R B hRB.1 v₀ hcov w₁ δ (fun _ => 2), hNR, Finset.sum_singleton]
    have h2 : ∑ _v ∈ N_B, (2 : ℕ) = 2 * N_B.card := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [h2]; push_cast; ring
  have hwa_v0_ev : Even (weightedDegree G wa v₀) := Nat.even_iff.mpr (by omega)
  by_cases hne_a : weightedDegree G wa u₀ ≠ weightedDegree G wa v₀
  · exact ⟨wa, mkWeight3_bdd R B v₀ w₁ δ (fun _ => 2) hw₁ hδ_bdd (fun _ => by omega),
      proper_of_RB_v0 G R B hRB.2.1 v₀ hcov wa f hf_odd hf_prop hwa_B hwa_R hwa_v0_ev
        (fun u hu => by rw [hNR, Finset.mem_singleton] at hu; subst hu; exact hne_a)⟩
  · -- Weight B: shift (u₀, b₁) by -α b₁, (v₀, b₁) by +α b₁, (v₀, u₀) to 1
    let δ' : Sym2 V → ℤ := fun e => if e = s(u₀, b₁) then δ e - α b₁ else δ e
    have hδ'_bdd : ∀ e, -1 ≤ δ' e ∧ δ' e ≤ 1 := by
      intro e; simp only [δ']
      by_cases he : e = s(u₀, b₁)
      · subst he; simp only [↓reduceIte]
        rcases hδ_edge with h1 | h1 <;> rcases (hα_spec b₁ hb₁B).1 with h2 | h2 <;> omega
      · simp only [he, ↓reduceIte]; exact hδ_bdd e
    let w₀B : V → ℕ := fun u => if u = b₁ then (2 + α b₁).toNat else if u = u₀ then 1 else 2
    have hw₀B_bdd : ∀ u, 1 ≤ w₀B u ∧ w₀B u ≤ 3 := by
      intro u; simp only [w₀B]; split_ifs
      · rcases (hα_spec b₁ hb₁B).1 with h1 | h1 <;> omega
      · omega
      · omega
    let wb := mkWeight3 R B v₀ w₁ δ' w₀B
    have hpair_eq_iff : ∀ u ∈ R, ∀ v ∈ B, s(u, v) = s(u₀, b₁) ↔ u = u₀ ∧ v = b₁ := by
      intro u hu v hv
      rw [Sym2.eq_iff]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, h2⟩
        · exact absurd (h1 ▸ hu) (Finset.disjoint_right.mp hRB.1 hb₁B)
      · rintro ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl⟩
    have hwb_B : ∀ v ∈ B, weightedDegree G wb v = f v := by
      intro v hv
      rw [mkWeight3_wd_B G R B hRB.1 v₀ hcov w₁ δ' w₀B hv]
      have hZ : (((∑ u ∈ G.neighborFinset v ∩ R, (2 + δ' s(v, u)).toNat) +
          (∑ u ∈ G.neighborFinset v ∩ B, w₁ s(v, u)) +
          (if G.Adj v v₀ then w₀B v else 0) : ℕ) : ℤ) = (f v : ℤ) := by
        rw [Nat.cast_add, Nat.cast_add, sum_toNat_two_add δ' hδ'_bdd]
        by_cases hvb : v = b₁
        · subst hvb
          have hu₀_in : u₀ ∈ G.neighborFinset v ∩ R :=
            Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v u₀).mpr ((G.adj_comm u₀ v).mp hu₀b₁), hu₀R⟩
          have hsum_d' : ∑ u ∈ G.neighborFinset v ∩ R, δ' s(v, u) =
              (∑ u ∈ G.neighborFinset v ∩ R, δ s(v, u)) - α v := by
            have h1 := Finset.add_sum_erase (G.neighborFinset v ∩ R) (fun u => δ' s(v, u)) hu₀_in
            have h2 := Finset.add_sum_erase (G.neighborFinset v ∩ R) (fun u => δ s(v, u)) hu₀_in
            have hrest : ∑ u ∈ (G.neighborFinset v ∩ R).erase u₀, δ' s(v, u) =
                ∑ u ∈ (G.neighborFinset v ∩ R).erase u₀, δ s(v, u) := by
              refine Finset.sum_congr rfl fun u hu => ?_
              have hne : u ≠ u₀ := Finset.ne_of_mem_erase hu
              have huR := (Finset.mem_inter.mp (Finset.mem_of_mem_erase hu)).2
              have hne_e : s(v, u) ≠ s(u₀, v) := by
                rw [Sym2.eq_swap]; intro heq
                exact hne ((hpair_eq_iff u huR v hv).mp heq).1
              simp [δ', hne_e]
            have hself : δ' s(v, u₀) = δ s(v, u₀) - α v := by
              rw [Sym2.eq_swap]; simp [δ']
            omega
          rw [hsum_d', hδ_sum v hv]
          have hadj : G.Adj v v₀ := (G.adj_comm v₀ v).mp hv₀b₁
          simp only [hadj, w₀B, ↓reduceIte]
          have heq := (hα_spec v hv).2
          have hcard := card_inter_insert_v0 G R v₀ hv₀R v
          simp only [h, hcard, hadj, ↓reduceIte, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat,
            Nat.cast_one] at heq
          rcases (hα_spec v hv).1 with h1 | h1 <;> omega
        · have hsum_d' : ∑ u ∈ G.neighborFinset v ∩ R, δ' s(v, u) =
              ∑ u ∈ G.neighborFinset v ∩ R, δ s(v, u) := by
            refine Finset.sum_congr rfl fun u hu => ?_
            have huR := (Finset.mem_inter.mp hu).2
            have hne_e : s(v, u) ≠ s(u₀, b₁) := by
              rw [Sym2.eq_swap]; intro heq
              exact hvb ((hpair_eq_iff u huR v hv).mp heq).2
            simp [δ', hne_e]
          rw [hsum_d', hδ_sum v hv]
          have hvne_u0 : v ≠ u₀ := fun h => Finset.disjoint_right.mp hRB.1 hv (h ▸ hu₀R)
          simp only [w₀B, hvb, hvne_u0, ↓reduceIte]
          have heq := (hα_spec v hv).2
          have hcard := card_inter_insert_v0 G R v₀ hv₀R v
          simp only [h, hcard, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] at heq
          by_cases hadj : G.Adj v v₀ <;>
            simp only [hadj, ↓reduceIte, Nat.cast_one, Nat.cast_zero] at heq ⊢ <;> omega
      exact Int.ofNat.inj hZ
    have hwb_u0_Z : (weightedDegree G wb u₀ : ℤ) =
        (weightedDegree G wa u₀ : ℤ) - α b₁ - 1 := by
      rw [mkWeight3_wd_R G R B hRB.1 hRB.2.1 v₀ hcov w₁ δ' w₀B hu₀R,
          mkWeight3_wd_R G R B hRB.1 hRB.2.1 v₀ hcov w₁ δ (fun _ => 2) hu₀R]
      have hadj : G.Adj u₀ v₀ := (G.adj_comm v₀ u₀).mp hv₀u₀
      simp only [hadj, w₀B, hu₀_ne_b₁, ↓reduceIte]
      rw [Nat.cast_add, Nat.cast_add, sum_toNat_two_add δ' hδ'_bdd, sum_toNat_two_add δ hδ_bdd]
      have hb₁_in : b₁ ∈ G.neighborFinset u₀ ∩ B :=
        Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u₀ b₁).mpr hu₀b₁, hb₁B⟩
      have h1 := Finset.add_sum_erase (G.neighborFinset u₀ ∩ B) (fun v => δ' s(u₀, v)) hb₁_in
      have h2 := Finset.add_sum_erase (G.neighborFinset u₀ ∩ B) (fun v => δ s(u₀, v)) hb₁_in
      have hrest : ∑ v ∈ (G.neighborFinset u₀ ∩ B).erase b₁, δ' s(u₀, v) =
          ∑ v ∈ (G.neighborFinset u₀ ∩ B).erase b₁, δ s(u₀, v) := by
        refine Finset.sum_congr rfl fun v hv => ?_
        have hne : v ≠ b₁ := Finset.ne_of_mem_erase hv
        have hvB := (Finset.mem_inter.mp (Finset.mem_of_mem_erase hv)).2
        have hne_e : s(u₀, v) ≠ s(u₀, b₁) := fun heq =>
          hne ((hpair_eq_iff u₀ hu₀R v hvB).mp heq).2
        simp [δ', hne_e]
      have hself : δ' s(u₀, b₁) = δ s(u₀, b₁) - α b₁ := by simp [δ']
      omega
    have hwb_R : ∀ u ∈ R, Even (weightedDegree G wb u) := by
      intro u hu
      by_cases hu0 : u = u₀
      · subst hu0
        have heva := Nat.even_iff.mp (hwa_R u hu)
        rcases (hα_spec b₁ hb₁B).1 with h1 | h1 <;> exact Nat.even_iff.mpr (by omega)
      · have heq_wd : weightedDegree G wb u = weightedDegree G wa u := by
          rw [mkWeight3_wd_R G R B hRB.1 hRB.2.1 v₀ hcov w₁ δ' w₀B hu,
              mkWeight3_wd_R G R B hRB.1 hRB.2.1 v₀ hcov w₁ δ (fun _ => 2) hu]
          have hnotadj : ¬ G.Adj u v₀ := by
            intro hadj
            have : u ∈ G.neighborFinset v₀ ∩ R :=
              Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v₀ u).mpr ((G.adj_comm u v₀).mp hadj), hu⟩
            rw [hNR, Finset.mem_singleton] at this; exact hu0 this
          simp only [hnotadj, ↓reduceIte, add_zero]
          refine Finset.sum_congr rfl fun v hv => ?_
          have hvB := (Finset.mem_inter.mp hv).2
          have hne_e : s(u, v) ≠ s(u₀, b₁) := fun heq =>
            hu0 ((hpair_eq_iff u hu v hvB).mp heq).1
          simp [δ', hne_e]
        rw [heq_wd]; exact hwa_R u hu
    have hwb_v0_Z : (weightedDegree G wb v₀ : ℤ) =
        (weightedDegree G wa v₀ : ℤ) + α b₁ - 1 := by
      rw [mkWeight3_wd_v0 G R B hRB.1 v₀ hcov w₁ δ' w₀B, hNR, Finset.sum_singleton]
      change ((w₀B u₀ + ∑ v ∈ N_B, w₀B v : ℕ) : ℤ) = _
      have hb₁_in : b₁ ∈ N_B :=
        Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v₀ b₁).mpr hv₀b₁, hb₁B⟩
      have hs := Finset.add_sum_erase N_B w₀B hb₁_in
      have hrest : ∑ v ∈ N_B.erase b₁, w₀B v = 2 * (N_B.erase b₁).card := by
        calc ∑ v ∈ N_B.erase b₁, w₀B v
            = ∑ _v ∈ N_B.erase b₁, 2 := Finset.sum_congr rfl fun v hv => by
                have hne1 := Finset.ne_of_mem_erase hv
                have hvB := (Finset.mem_inter.mp (Finset.mem_of_mem_erase hv)).2
                have hne2 : v ≠ u₀ := fun h => Finset.disjoint_right.mp hRB.1 hvB (h ▸ hu₀R)
                simp [w₀B, hne1, hne2]
          _ = 2 * (N_B.erase b₁).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      have hce : (N_B.erase b₁).card + 1 = N_B.card := by
        rw [Finset.card_erase_of_mem hb₁_in]; have := Finset.card_pos.mpr ⟨b₁, hb₁_in⟩; omega
      have hNat : w₀B u₀ + ∑ v ∈ N_B, w₀B v =
          1 + (2 + α b₁).toNat + 2 * (N_B.erase b₁).card := by
        have h1 : w₀B u₀ = 1 := by simp [w₀B, hu₀_ne_b₁]
        have h2 : w₀B b₁ = (2 + α b₁).toNat := by simp [w₀B]
        omega
      rw [hNat, hwa_v0_Z]; push_cast
      rcases (hα_spec b₁ hb₁B).1 with h1 | h1 <;> omega
    have hwb_v0_ev : Even (weightedDegree G wb v₀) := by
      have heva := Nat.even_iff.mp hwa_v0_ev
      rcases (hα_spec b₁ hb₁B).1 with h1 | h1 <;> exact Nat.even_iff.mpr (by omega)
    have hne_b : weightedDegree G wb u₀ ≠ weightedDegree G wb v₀ := by
      intro heq
      have hZ : (weightedDegree G wb u₀ : ℤ) = (weightedDegree G wb v₀ : ℤ) := congrArg _ heq
      have hZ_a : (weightedDegree G wa u₀ : ℤ) = (weightedDegree G wa v₀ : ℤ) := by
        have hEq : weightedDegree G wa u₀ = weightedDegree G wa v₀ := by
          by_contra h; exact hne_a h
        exact congrArg _ hEq
      rcases (hα_spec b₁ hb₁B).1 with h1 | h1 <;> omega
    exact ⟨wb, mkWeight3_bdd R B v₀ w₁ δ' w₀B hw₁ hδ'_bdd hw₀B_bdd,
      proper_of_RB_v0 G R B hRB.2.1 v₀ hcov wb f hf_odd hf_prop hwb_B hwb_R hwb_v0_ev
        (fun u hu => by rw [hNR, Finset.mem_singleton] at hu; subst hu; exact hne_b)⟩

omit [Fintype V] in
private def mkWeightHandle (R B : Finset V) (x y : V) (c : ℕ)
    (w₁ : Sym2 V → ℕ) (δ : Sym2 V → ℤ) : Sym2 V → ℕ :=
  Sym2.lift ⟨fun u v =>
    if (u = x ∧ v = y) ∨ (u = y ∧ v = x) then c
    else if u = x ∨ v = x then 1
    else if u = y ∨ v = y then 2
    else if (u ∈ R ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ R) then (2 + δ s(u, v)).toNat
    else w₁ s(u, v),
    fun u v => by
      have h1 : ((u = x ∧ v = y) ∨ (u = y ∧ v = x)) ↔ ((v = x ∧ u = y) ∨ (v = y ∧ u = x)) := by
        rw [or_comm]; simp only [and_comm]
      have h2 : (u = x ∨ v = x) ↔ (v = x ∨ u = x) := or_comm
      have h3 : (u = y ∨ v = y) ↔ (v = y ∨ u = y) := or_comm
      have h4 : ((u ∈ R ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ R)) ↔ ((v ∈ R ∧ u ∈ B) ∨ (v ∈ B ∧ u ∈ R)) := by
        rw [or_comm]; simp only [and_comm]
      simp only [h1, h2, h3, h4, Sym2.eq_swap]⟩

omit [Fintype V] in
private lemma mkWeightHandle_bdd (R B : Finset V) (x y : V) (c : ℕ)
    (w₁ : Sym2 V → ℕ) (δ : Sym2 V → ℤ)
    (hc : 1 ≤ c ∧ c ≤ 3) (hw₁ : ∀ e, 1 ≤ w₁ e ∧ w₁ e ≤ 3) (hδ : ∀ e, -1 ≤ δ e ∧ δ e ≤ 1)
    (e : Sym2 V) :
    1 ≤ mkWeightHandle R B x y c w₁ δ e ∧ mkWeightHandle R B x y c w₁ δ e ≤ 3 := by
  induction e using Sym2.ind with
  | _ u v =>
    have hval : mkWeightHandle R B x y c w₁ δ s(u, v) =
        if (u = x ∧ v = y) ∨ (u = y ∧ v = x) then c
        else if u = x ∨ v = x then 1
        else if u = y ∨ v = y then 2
        else if (u ∈ R ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ R) then (2 + δ s(u, v)).toNat
        else w₁ s(u, v) := rfl
    rw [hval]
    split_ifs
    · exact hc
    · omega
    · omega
    · have hb := hδ s(u, v); omega
    · exact hw₁ s(u, v)

/-- Two-edge handle lemma: when `V = R ∪ B ∪ {x, y}` with `Odd |B|`, `G.Adj x y`,
`N(x) ∩ (R ∪ B) = {u₁} ⊆ R`, `N(y) ∩ (R ∪ B) = {u₀} ⊆ R`, and `u₁ ≠ u₀`. -/
private lemma lemma_two_edge_handle (G : SimpleGraph V) [DecidableRel G.Adj]
    (R B : Finset V) (x y u₁ u₀ : V)
    (hRB : IsRBPart G R B) (hoddB : Odd B.card)
    (hcov : R ∪ B = (Finset.univ.erase x).erase y)
    (hxy : G.Adj x y)
    (hNRx : G.neighborFinset x ∩ R = {u₁})
    (hNRy : G.neighborFinset y ∩ R = {u₀})
    (hune : u₁ ≠ u₀)
    (hNBx : G.neighborFinset x ∩ B = ∅)
    (hNBy : G.neighborFinset y ∩ B = ∅) :
    ∃ w : Sym2 V → ℕ, (∀ e, 1 ≤ w e ∧ w e ≤ 3) ∧ IsVertexColouringWeighting G w := by
  have hxy_ne : x ≠ y := G.ne_of_adj hxy
  have hxnot : x ∉ R ∪ B := by
    rw [hcov]; intro h; exact (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
  have hynot : y ∉ R ∪ B := by rw [hcov]; intro h; exact (Finset.mem_erase.mp h).1 rfl
  have hu₁_mem : u₁ ∈ G.neighborFinset x ∩ R := hNRx ▸ Finset.mem_singleton_self u₁
  have hu₀_mem : u₀ ∈ G.neighborFinset y ∩ R := hNRy ▸ Finset.mem_singleton_self u₀
  have hu₁R : u₁ ∈ R := (Finset.mem_inter.mp hu₁_mem).2
  have hu₀R : u₀ ∈ R := (Finset.mem_inter.mp hu₀_mem).2
  have hxu₁ : G.Adj x u₁ := (G.mem_neighborFinset x u₁).mp (Finset.mem_inter.mp hu₁_mem).1
  have hyu₀ : G.Adj y u₀ := (G.mem_neighborFinset y u₀).mp (Finset.mem_inter.mp hu₀_mem).1
  let h : V → ℕ := fun v => 2 * (G.neighborFinset v ∩ R).card
  obtain ⟨w₁, f, hw₁, hf_odd, hf_prop, hf_eq⟩ :=
    lemma3_subset G B h (fun v _ => ⟨(G.neighborFinset v ∩ R).card, by simp only [h]; omega⟩)
  let α : V → ℤ := fun v => if hv : v ∈ B then (hf_eq v hv).choose else 0
  have hα_spec : ∀ v ∈ B, (α v = 1 ∨ α v = -1) ∧
      ((∑ u ∈ G.neighborFinset v ∩ B, w₁ s(v, u) : ℕ) : ℤ) + (h v : ℤ) + α v = (f v : ℤ) := by
    intro v hv; simp only [α, hv, ↓reduceDIte]; exact (hf_eq v hv).choose_spec
  have hfiltB : B.filter (fun v => α v ≠ 0) = B := by
    ext v; simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro hv; rcases (hα_spec v hv).1 with h1 | h1 <;> omega
  have hpar : Even (({u₁} : Finset V).card + (B.filter (fun v => α v ≠ 0)).card) := by
    rw [Finset.card_singleton, hfiltB]
    have h1 := Nat.odd_iff.mp hoddB
    exact Nat.even_iff.mpr (by omega)
  obtain ⟨δ, hδ_bdd, hδ_sum, hδ_par⟩ := lemma5_bipartite G R B hRB α
    (fun v hv => by rcases (hα_spec v hv).1 with h1 | h1; exact Or.inr (Or.inr h1); exact Or.inl h1)
    {u₁} (Finset.singleton_subset_iff.mpr hu₁R) hpar
  let a := ∑ v ∈ G.neighborFinset u₁ ∩ B, (2 + δ s(u₁, v)).toNat
  let b := ∑ v ∈ G.neighborFinset u₀ ∩ B, (2 + δ s(u₀, v)).toNat
  let c : ℕ := if a ≠ 1 ∧ b ≠ 1 then 1 else if a ≠ 2 ∧ b ≠ 2 then 2 else 3
  have hc_bdd : 1 ≤ c ∧ c ≤ 3 := by simp only [c]; split_ifs <;> omega
  have hc_ne : c ≠ a ∧ c ≠ b := by simp only [c]; split_ifs <;> omega
  let w := mkWeightHandle R B x y c w₁ δ
  have hw_bdd : ∀ e, 1 ≤ w e ∧ w e ≤ 3 := mkWeightHandle_bdd R B x y c w₁ δ hc_bdd hw₁ hδ_bdd
  have hnx : G.neighborFinset x = {u₁, y} := by
    ext z
    simp only [G.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hadj
      by_cases hzy : z = y
      · exact Or.inr hzy
      · have hzx : z ≠ x := (G.ne_of_adj hadj).symm
        have hzRB : z ∈ R ∪ B := by
          rw [hcov]; exact Finset.mem_erase.mpr ⟨hzy, Finset.mem_erase.mpr ⟨hzx, Finset.mem_univ z⟩⟩
        rcases Finset.mem_union.mp hzRB with hzR | hzB
        · have : z ∈ G.neighborFinset x ∩ R :=
            Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x z).mpr hadj, hzR⟩
          rw [hNRx, Finset.mem_singleton] at this; exact Or.inl this
        · have : z ∈ G.neighborFinset x ∩ B :=
            Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x z).mpr hadj, hzB⟩
          rw [hNBx] at this; exact absurd this (Finset.notMem_empty z)
    · rintro (rfl | rfl); exact hxu₁; exact hxy
  have hny : G.neighborFinset y = {u₀, x} := by
    ext z
    simp only [G.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hadj
      by_cases hzx : z = x
      · exact Or.inr hzx
      · have hzy : z ≠ y := (G.ne_of_adj hadj).symm
        have hzRB : z ∈ R ∪ B := by
          rw [hcov]; exact Finset.mem_erase.mpr ⟨hzy, Finset.mem_erase.mpr ⟨hzx, Finset.mem_univ z⟩⟩
        rcases Finset.mem_union.mp hzRB with hzR | hzB
        · have : z ∈ G.neighborFinset y ∩ R :=
            Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y z).mpr hadj, hzR⟩
          rw [hNRy, Finset.mem_singleton] at this; exact Or.inl this
        · have : z ∈ G.neighborFinset y ∩ B :=
            Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y z).mpr hadj, hzB⟩
          rw [hNBy] at this; exact absurd this (Finset.notMem_empty z)
    · rintro (h | h); rw [h]; exact hyu₀; rw [h]; exact (G.adj_comm x y).mp hxy
  have hu₁_ne_y : u₁ ≠ y := fun h => hynot (Finset.mem_union_left B (h ▸ hu₁R))
  have hu₁_ne_x : u₁ ≠ x := fun h => hxnot (Finset.mem_union_left B (h ▸ hu₁R))
  have hu₀_ne_x : u₀ ≠ x := fun h => hxnot (Finset.mem_union_left B (h ▸ hu₀R))
  have hu₀_ne_y : u₀ ≠ y := fun h => hynot (Finset.mem_union_left B (h ▸ hu₀R))
  have hwd_x : weightedDegree G w x = 1 + c := by
    rw [weightedDegree_eq_sum_neighborFinset, hnx, Finset.sum_pair hu₁_ne_y]
    have h1 : w s(x, u₁) = 1 := by
      change (if _ then _ else if _ then _ else _) = 1; simp [hu₁_ne_y, hxy_ne]
    have h2 : w s(x, y) = c := by change (if _ then _ else _) = c; simp
    rw [h1, h2]
  have hwd_y : weightedDegree G w y = 2 + c := by
    rw [weightedDegree_eq_sum_neighborFinset, hny, Finset.sum_pair hu₀_ne_x]
    have h1 : w s(y, u₀) = 2 := by
      change (if _ then _ else if _ then _ else if _ then _ else _) = 2
      simp [hu₀_ne_x, hxy_ne.symm]
    have h2 : w s(y, x) = c := by change (if _ then _ else _) = c; simp
    rw [h1, h2]
  have hwd_B : ∀ v ∈ B, weightedDegree G w v = f v := by
    intro v hv
    have hvx : ¬ G.Adj v x := by
      intro hadj
      have : v ∈ G.neighborFinset x ∩ B :=
        Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x v).mpr ((G.adj_comm v x).mp hadj), hv⟩
      rw [hNBx] at this; exact Finset.notMem_empty v this
    have hvy : ¬ G.Adj v y := by
      intro hadj
      have : v ∈ G.neighborFinset y ∩ B :=
        Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y v).mpr ((G.adj_comm v y).mp hadj), hv⟩
      rw [hNBy] at this; exact Finset.notMem_empty v this
    have hnv : G.neighborFinset v = (G.neighborFinset v ∩ R) ∪ (G.neighborFinset v ∩ B) := by
      rw [← Finset.inter_union_distrib_left, hcov]
      ext z; simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_univ, and_true,
        G.mem_neighborFinset]
      constructor
      · intro hadj
        exact ⟨hadj, fun h => hvy (h ▸ hadj), fun h => hvx (h ▸ hadj)⟩
      · exact And.left
    have hd : Disjoint (G.neighborFinset v ∩ R) (G.neighborFinset v ∩ B) :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hRB.1
    rw [weightedDegree_eq_sum_neighborFinset, hnv, Finset.sum_union hd]
    have hvnx : v ≠ x := fun h => hxnot (Finset.mem_union_right R (h ▸ hv))
    have hvny : v ≠ y := fun h => hynot (Finset.mem_union_right R (h ▸ hv))
    have h1 : ∑ u ∈ G.neighborFinset v ∩ R, w s(v, u) =
        ∑ u ∈ G.neighborFinset v ∩ R, (2 + δ s(v, u)).toNat := by
      refine Finset.sum_congr rfl fun u hu => ?_
      have huR := (Finset.mem_inter.mp hu).2
      have hunx : u ≠ x := fun h => hxnot (Finset.mem_union_left B (h ▸ huR))
      have huny : u ≠ y := fun h => hynot (Finset.mem_union_left B (h ▸ huR))
      change (if _ then _ else if _ then _ else if _ then _ else if _ then _ else _) = _
      simp [hvnx, hvny, hunx, huny, huR, hv]
    have h2 : ∑ u ∈ G.neighborFinset v ∩ B, w s(v, u) =
        ∑ u ∈ G.neighborFinset v ∩ B, w₁ s(v, u) := by
      refine Finset.sum_congr rfl fun u hu => ?_
      have huB := (Finset.mem_inter.mp hu).2
      have hunx : u ≠ x := fun h => hxnot (Finset.mem_union_right R (h ▸ huB))
      have huny : u ≠ y := fun h => hynot (Finset.mem_union_right R (h ▸ huB))
      have hvR : v ∉ R := Finset.disjoint_right.mp hRB.1 hv
      have huR : u ∉ R := Finset.disjoint_right.mp hRB.1 huB
      change (if _ then _ else if _ then _ else if _ then _ else if _ then _ else _) = _
      simp [hvnx, hvny, hunx, huny, hvR, huR]
    rw [h1, h2]
    have hZ : (((∑ u ∈ G.neighborFinset v ∩ R, (2 + δ s(v, u)).toNat) +
        ∑ u ∈ G.neighborFinset v ∩ B, w₁ s(v, u) : ℕ) : ℤ) = (f v : ℤ) := by
      rw [Nat.cast_add, sum_toNat_two_add δ hδ_bdd, hδ_sum v hv]
      have heq := (hα_spec v hv).2
      simp only [h, Nat.cast_mul, Nat.cast_ofNat] at heq
      omega
    exact Int.ofNat.inj hZ
  have hwd_R_sum : ∀ u ∈ R,
      weightedDegree G w u =
        (∑ v ∈ G.neighborFinset u ∩ B, (2 + δ s(u, v)).toNat) +
        (if u = u₁ then 1 else 0) + (if u = u₀ then 2 else 0) := by
    intro u hu
    have hunx : u ≠ x := fun h => hxnot (Finset.mem_union_left B (h ▸ hu))
    have huny : u ≠ y := fun h => hynot (Finset.mem_union_left B (h ▸ hu))
    have hux_iff : G.Adj u x ↔ u = u₁ := by
      constructor
      · intro hadj
        have : u ∈ G.neighborFinset x ∩ R :=
          Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x u).mpr ((G.adj_comm u x).mp hadj), hu⟩
        rw [hNRx, Finset.mem_singleton] at this; exact this
      · intro h; rw [h]; exact (G.adj_comm x u₁).mp hxu₁
    have huy_iff : G.Adj u y ↔ u = u₀ := by
      constructor
      · intro hadj
        have : u ∈ G.neighborFinset y ∩ R :=
          Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y u).mpr ((G.adj_comm u y).mp hadj), hu⟩
        rw [hNRy, Finset.mem_singleton] at this; exact this
      · intro h; rw [h]; exact (G.adj_comm y u₀).mp hyu₀
    have hrest_eq : ((G.neighborFinset u).erase x).erase y = G.neighborFinset u ∩ B := by
      ext z
      simp only [Finset.mem_erase, Finset.mem_inter, G.mem_neighborFinset]
      constructor
      · rintro ⟨hzy, hzx, hadj⟩
        have hzRB : z ∈ R ∪ B := by
          rw [hcov]; exact Finset.mem_erase.mpr ⟨hzy, Finset.mem_erase.mpr ⟨hzx, Finset.mem_univ z⟩⟩
        rcases Finset.mem_union.mp hzRB with hzR | hzB
        · exact absurd hadj (hRB.2.1 u hu z hzR)
        · exact ⟨hadj, hzB⟩
      · rintro ⟨hadj, hzB⟩
        exact ⟨fun h => hynot (Finset.mem_union_right R (h ▸ hzB)),
               fun h => hxnot (Finset.mem_union_right R (h ▸ hzB)), hadj⟩
    have hBsum : ∑ v ∈ G.neighborFinset u ∩ B, w s(u, v) =
        ∑ v ∈ G.neighborFinset u ∩ B, (2 + δ s(u, v)).toNat := by
      refine Finset.sum_congr rfl fun v hv => ?_
      have hvB := (Finset.mem_inter.mp hv).2
      have hvnx : v ≠ x := fun h => hxnot (Finset.mem_union_right R (h ▸ hvB))
      have hvny : v ≠ y := fun h => hynot (Finset.mem_union_right R (h ▸ hvB))
      change (if _ then _ else if _ then _ else if _ then _ else if _ then _ else _) = _
      simp [hunx, huny, hvnx, hvny, hu, hvB]
    rw [weightedDegree_eq_sum_neighborFinset]
    have hsplit_x : ∑ v ∈ G.neighborFinset u, w s(u, v) =
        (∑ v ∈ (G.neighborFinset u).erase x, w s(u, v)) + (if u = u₁ then 1 else 0) := by
      by_cases h1 : u = u₁
      · have hmem : x ∈ G.neighborFinset u := (G.mem_neighborFinset u x).mpr (hux_iff.mpr h1)
        have hs := Finset.add_sum_erase (G.neighborFinset u) (fun v => w s(u, v)) hmem
        have hwx : w s(u, x) = 1 := by
          change (if _ then _ else if _ then _ else _) = 1; simp [huny, hunx]
        have hif : (if u = u₁ then (1 : ℕ) else 0) = 1 := by simp [h1]
        rw [hif]; omega
      · have hnot : x ∉ G.neighborFinset u := fun hm =>
          h1 (hux_iff.mp ((G.mem_neighborFinset u x).mp hm))
        rw [Finset.erase_eq_of_notMem hnot]; simp [h1]
    have hsplit_y : ∑ v ∈ (G.neighborFinset u).erase x, w s(u, v) =
        (∑ v ∈ ((G.neighborFinset u).erase x).erase y, w s(u, v)) +
          (if u = u₀ then 2 else 0) := by
      by_cases h2 : u = u₀
      · have hmem : y ∈ (G.neighborFinset u).erase x :=
          Finset.mem_erase.mpr ⟨hxy_ne.symm, (G.mem_neighborFinset u y).mpr (huy_iff.mpr h2)⟩
        have hs := Finset.add_sum_erase ((G.neighborFinset u).erase x) (fun v => w s(u, v)) hmem
        have hwy : w s(u, y) = 2 := by
          change (if _ then _ else if _ then _ else if _ then _ else _) = 2
          simp [hunx, hxy_ne.symm]
        have hif : (if u = u₀ then (2 : ℕ) else 0) = 2 := by simp [h2]
        rw [hif]; omega
      · have hnot : y ∉ (G.neighborFinset u).erase x := fun hm =>
          h2 (huy_iff.mp ((G.mem_neighborFinset u y).mp (Finset.mem_of_mem_erase hm)))
        rw [Finset.erase_eq_of_notMem hnot]; simp [h2]
    rw [hsplit_x, hsplit_y, hrest_eq, hBsum]; omega
  have hwd_R_even : ∀ u ∈ R, Even (weightedDegree G w u) := by
    intro u hu
    rw [hwd_R_sum u hu]
    have hp := hδ_par u hu
    rw [← sum_toNat_two_add_eq δ hδ_bdd] at hp
    by_cases h1 : u = u₁
    · have hmem : u ∈ ({u₁} : Finset V) := by simp [h1]
      simp only [hmem, ↓reduceIte] at hp
      have hif1 : (if u = u₁ then (1 : ℕ) else 0) = 1 := by simp [h1]
      have hif2 : (if u = u₀ then (2 : ℕ) else 0) = 0 := by simp [h1, hune]
      rw [hif1, hif2]; exact Nat.even_iff.mpr (by omega)
    · have hnot : u ∉ ({u₁} : Finset V) := by simp [h1]
      simp only [hnot, ↓reduceIte] at hp
      have hif1 : (if u = u₁ then (1 : ℕ) else 0) = 0 := by simp [h1]
      rw [hif1]
      by_cases h2 : u = u₀
      · have hif2 : (if u = u₀ then (2 : ℕ) else 0) = 2 := by simp [h2]
        rw [hif2]; exact Nat.even_iff.mpr (by omega)
      · have hif2 : (if u = u₀ then (2 : ℕ) else 0) = 0 := by simp [h2]
        rw [hif2]; exact Nat.even_iff.mpr (by omega)
  have hwd_u1 : weightedDegree G w u₁ = a + 1 := by
    rw [hwd_R_sum u₁ hu₁R]; simp [a, hune]
  have hwd_u0 : weightedDegree G w u₀ = b + 2 := by
    rw [hwd_R_sum u₀ hu₀R]; simp [b, hune.symm]
  refine ⟨w, hw_bdd, ?_⟩
  intro p q hadj
  have hmem : ∀ z : V, z = x ∨ z = y ∨ z ∈ R ∨ z ∈ B := by
    intro z
    by_cases h1 : z = x; · exact Or.inl h1
    by_cases h2 : z = y; · exact Or.inr (Or.inl h2)
    have : z ∈ R ∪ B := by
      rw [hcov]; exact Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ z⟩⟩
    rcases Finset.mem_union.mp this with hr | hb
    · exact Or.inr (Or.inr (Or.inl hr))
    · exact Or.inr (Or.inr (Or.inr hb))
  rcases hmem p with rfl | rfl | hpR | hpB <;> rcases hmem q with rfl | rfl | hqR | hqB
  · exact absurd hadj (G.loopless.irrefl _)
  · rw [hwd_x, hwd_y]; omega
  · have hq : q = u₁ := by
      have : q ∈ G.neighborFinset p ∩ R := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset p q).mpr hadj, hqR⟩
      rw [hNRx, Finset.mem_singleton] at this; exact this
    subst hq; rw [hwd_x, hwd_u1]; omega
  · have : q ∈ G.neighborFinset p ∩ B := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset p q).mpr hadj, hqB⟩
    rw [hNBx] at this; exact absurd this (Finset.notMem_empty q)
  · rw [hwd_y, hwd_x]; omega
  · exact absurd hadj (G.loopless.irrefl _)
  · have hq : q = u₀ := by
      have : q ∈ G.neighborFinset p ∩ R := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset p q).mpr hadj, hqR⟩
      rw [hNRy, Finset.mem_singleton] at this; exact this
    subst hq; rw [hwd_y, hwd_u0]; omega
  · have : q ∈ G.neighborFinset p ∩ B := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset p q).mpr hadj, hqB⟩
    rw [hNBy] at this; exact absurd this (Finset.notMem_empty q)
  · have hp : p = u₁ := by
      have : p ∈ G.neighborFinset q ∩ R :=
        Finset.mem_inter.mpr ⟨(G.mem_neighborFinset q p).mpr ((G.adj_comm p q).mp hadj), hpR⟩
      rw [hNRx, Finset.mem_singleton] at this; exact this
    subst hp; rw [hwd_u1, hwd_x]; omega
  · have hp : p = u₀ := by
      have : p ∈ G.neighborFinset q ∩ R :=
        Finset.mem_inter.mpr ⟨(G.mem_neighborFinset q p).mpr ((G.adj_comm p q).mp hadj), hpR⟩
      rw [hNRy, Finset.mem_singleton] at this; exact this
    subst hp; rw [hwd_u0, hwd_y]; omega
  · exact absurd hadj (hRB.2.1 p hpR q hqR)
  · rw [hwd_B q hqB]; exact (odd_ne_even (hf_odd q hqB) (hwd_R_even p hpR)).symm
  · have : p ∈ G.neighborFinset q ∩ B :=
      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset q p).mpr ((G.adj_comm p q).mp hadj), hpB⟩
    rw [hNBx] at this; exact absurd this (Finset.notMem_empty p)
  · have : p ∈ G.neighborFinset q ∩ B :=
      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset q p).mpr ((G.adj_comm p q).mp hadj), hpB⟩
    rw [hNBy] at this; exact absurd this (Finset.notMem_empty p)
  · rw [hwd_B p hpB]; exact odd_ne_even (hf_odd p hpB) (hwd_R_even q hqR)
  · rw [hwd_B p hpB, hwd_B q hqB]; exact hf_prop p hpB q hqB hadj

/-! ### Section 5: Structural Lemmas (Walks, Lemma 2, Normal Spanning Trees, Lemma 10) -/

omit [Fintype V] [DecidableEq V] in
private lemma adjIn_symm (G : SimpleGraph V) (S : Finset V) {u v : V}
    (h : AdjIn G S u v) : AdjIn G S v u :=
  ⟨h.2.1, h.1, (G.adj_comm u v).mp h.2.2⟩

private lemma isWalk_getElem {α : Type*} {r : α → α → Prop} :
    ∀ {L : List α}, IsWalk r L → ∀ {k : ℕ} (hk : k + 1 < L.length),
      r L[k] L[k + 1]
  | [], _, _, hk => by simp at hk
  | [_], _, _, hk => by simp at hk
  | _ :: _ :: _, hW, 0, _ => hW.1
  | _ :: _ :: _, hW, k + 1, hk => isWalk_getElem hW.2 (by simp at hk ⊢; omega)

private lemma reflTransGen_symm {α : Type*} {r : α → α → Prop}
    (hsymm : ∀ x y, r x y → r y x) {a b : α} (h : Relation.ReflTransGen r a b) :
    Relation.ReflTransGen r b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact (Relation.ReflTransGen.single (hsymm _ _ hbc)).trans ih

private lemma reflTransGen_mono {α : Type*} {r s : α → α → Prop}
    (hmono : ∀ x y, r x y → s x y) {a b : α} (h : Relation.ReflTransGen r a b) :
    Relation.ReflTransGen s a b := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail (hmono _ _ hbc)

private lemma isWalk_append_edge {α : Type*} {r : α → α → Prop} {L₁ L₂ : List α} {x y : α}
    (h1 : IsWalk r L₁) (h2 : IsWalk r L₂)
    (hlast : L₁.getLast? = some x) (hhead : L₂.head? = some y) (hxy : r x y) :
    IsWalk r (L₁ ++ L₂) := by
  cases L₂ with
  | nil => simp at hhead
  | cons b t =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    have hne : L₁ ≠ [] := fun h => by simp [h] at hlast
    have hgl : L₁.getLast hne = x := by
      rw [List.getLast?_eq_some_getLast hne] at hlast; exact Option.some.inj hlast
    have hsplit : L₁ = L₁.dropLast ++ [x] := by
      rw [← hgl, List.dropLast_append_getLast hne]
    rw [hsplit] at h1 ⊢
    rw [List.append_assoc]
    exact isWalk_append h1 ⟨hxy, h2⟩

private lemma isWalk_take {α : Type*} {r : α → α → Prop} :
    ∀ {L : List α} (n : ℕ), 0 < n → IsWalk r L → IsWalk r (L.take n)
  | [], _, _, hW => False.elim hW
  | [_], n, hn, _ => by cases n with | zero => omega | succ m => simp [IsWalk]
  | a :: b :: t, n, hn, hW => by
    cases n with
    | zero => omega
    | succ m =>
      cases m with
      | zero => simp [IsWalk]
      | succ m' =>
        simp only [List.take_succ_cons]
        exact ⟨hW.1, isWalk_take (m' + 1) (by omega) hW.2⟩

private lemma isWalk_drop {α : Type*} {r : α → α → Prop} :
    ∀ {L : List α} (n : ℕ), n < L.length → IsWalk r L → IsWalk r (L.drop n)
  | L, 0, _, hW => by simpa using hW
  | [], _ + 1, hn, _ => by simp at hn
  | [_], _ + 1, hn, _ => by simp at hn
  | _ :: b :: t, n + 1, hn, hW => by
    simp only [List.drop_succ_cons]
    exact isWalk_drop n (by simp at hn ⊢; omega) hW.2

private lemma isWalk_reverse {α : Type*} {r : α → α → Prop}
    (hsymm : ∀ x y, r x y → r y x) :
    ∀ {L : List α}, IsWalk r L → IsWalk r L.reverse
  | [], hW => False.elim hW
  | [_], _ => by simp [IsWalk]
  | a :: b :: t, hW => by
    have hih := isWalk_reverse hsymm hW.2
    rw [List.reverse_cons]
    have hlast : (b :: t).reverse.getLast? = some b := by
      rw [List.getLast?_reverse]; rfl
    exact isWalk_append_edge hih trivial hlast rfl (hsymm a b hW.1)

private lemma reflTransGen_of_isWalk {α : Type*} {r : α → α → Prop} :
    ∀ {L : List α} {a b : α}, IsWalk r L → L.head? = some a → L.getLast? = some b →
      Relation.ReflTransGen r a b
  | [], _, _, _, hH, _ => by simp at hH
  | [x], a, b, _, hH, hL => by
    simp only [List.head?_cons, Option.some.injEq] at hH
    simp only [List.getLast?_singleton, Option.some.injEq] at hL
    rw [← hH, ← hL]
  | x :: y :: t, a, b, hW, hH, hL => by
    simp only [List.head?_cons, Option.some.injEq] at hH
    subst hH
    have hL' : (y :: t).getLast? = some b := by simpa [List.getLast?_cons_cons] using hL
    exact Relation.ReflTransGen.head hW.1 (reflTransGen_of_isWalk hW.2 rfl hL')

private lemma isWalk_shortcut {α : Type*} {r : α → α → Prop} {L : List α} (hW : IsWalk r L)
    {i j : ℕ} (hi : i < L.length) (hj : j < L.length) (hr : r L[i] L[j]) :
    IsWalk r (L.take (i + 1) ++ L.drop j) ∧
      (L.take (i + 1) ++ L.drop j).head? = L.head? ∧
      (L.take (i + 1) ++ L.drop j).getLast? = L.getLast? := by
  have ht : IsWalk r (L.take (i + 1)) := isWalk_take (i + 1) (by omega) hW
  have hd : IsWalk r (L.drop j) := isWalk_drop j hj hW
  have htake_ne : L.take (i + 1) ≠ [] := by
    intro h
    have hlen : (L.take (i + 1)).length = 0 := by rw [h]; rfl
    rw [List.length_take] at hlen; omega
  have hdrop_ne : L.drop j ≠ [] := by
    intro h
    have hlen : (L.drop j).length = 0 := by rw [h]; rfl
    rw [List.length_drop] at hlen; omega
  have htake_last : (L.take (i + 1)).getLast? = some L[i] := by
    rw [List.getLast?_eq_getElem?]
    have hlen : (L.take (i + 1)).length = i + 1 := by simp [List.length_take]; omega
    rw [hlen, Nat.add_sub_cancel, List.getElem?_take_of_lt (by omega : i < i + 1)]
    exact List.getElem?_eq_getElem hi
  have hdrop_head : (L.drop j).head? = some L[j] := by
    rw [List.head?_eq_getElem?, List.getElem?_drop, Nat.add_zero]
    exact List.getElem?_eq_getElem hj
  refine ⟨isWalk_append_edge ht hd htake_last hdrop_head hr, ?_, ?_⟩
  · rw [List.head?_append_of_ne_nil _ htake_ne]
    cases L with
    | nil => simp at hi
    | cons a t => simp
  · rw [List.getLast?_append_of_ne_nil _ hdrop_ne]
    rw [List.getLast?_eq_getElem?, List.getLast?_eq_getElem?]
    have hlen : (L.drop j).length = L.length - j := List.length_drop
    rw [hlen, List.getElem?_drop]
    have hidx : j + (L.length - j - 1) = L.length - 1 := by omega
    rw [hidx]

/-- Shortest walk between two sets `A, B` along any relation `r`: guaranteed `Nodup`,
chordless with respect to `r`, and hitting `A` only at index 0 and `B` only at the last index. -/
private lemma exists_shortest_walk_between {α : Type*} (r : α → α → Prop)
    (A B : α → Prop)
    (hex : ∃ a b, A a ∧ B b ∧ Relation.ReflTransGen r a b) :
    ∃ L : List α,
      L ≠ [] ∧ L.Nodup ∧ IsWalk r L ∧
      (∀ (h0 : 0 < L.length), A L[0]) ∧
      (∀ (hl : L.length - 1 < L.length), B L[L.length - 1]) ∧
      (∀ i j (hi : i < L.length) (hj : j < L.length), i + 2 ≤ j → ¬ r L[i] L[j]) ∧
      (∀ i (hi : i < L.length), 0 < i → ¬ A L[i]) ∧
      (∀ i (hi : i < L.length), i + 1 < L.length → ¬ B L[i]) := by
  classical
  let HasWalk : ℕ → Prop := fun m =>
    ∃ L : List α, L.length = m ∧ 0 < m ∧ IsWalk r L ∧
      (∃ a, A a ∧ L.head? = some a) ∧ (∃ b, B b ∧ L.getLast? = some b)
  have hEx : ∃ m, HasWalk m := by
    obtain ⟨a, b, ha, hb, hreach⟩ := hex
    obtain ⟨L, _, hW, hH, hL⟩ := exists_nodup_walk_of_reflTransGen hreach
    have hpos : 0 < L.length := by
      cases L with
      | nil => simp at hH
      | cons _ _ => simp
    exact ⟨L.length, L, rfl, hpos, hW, ⟨a, ha, hH⟩, ⟨b, hb, hL⟩⟩
  let m := Nat.find hEx
  obtain ⟨L, hlen, hmpos, hW, ⟨a, ha, hH⟩, ⟨b, hb, hL⟩⟩ := Nat.find_spec hEx
  have hmin : ∀ L' : List α, 0 < L'.length → IsWalk r L' →
      (∃ a', A a' ∧ L'.head? = some a') → (∃ b', B b' ∧ L'.getLast? = some b') →
      L.length ≤ L'.length := by
    intro L' hpos' hW' hH' hL'
    rw [hlen]
    exact Nat.find_min' hEx ⟨L', rfl, hpos', hW', hH', hL'⟩
  have hne : L ≠ [] := fun h => by rw [h] at hlen; simp at hlen; omega
  have hL0 : ∀ (h0 : 0 < L.length), A L[0] := by
    intro h0
    have : L.head? = some L[0] := by rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h0]
    rw [this, Option.some.injEq] at hH; exact hH ▸ ha
  have hLlast : ∀ (hl : L.length - 1 < L.length), B L[L.length - 1] := by
    intro hl
    have : L.getLast? = some L[L.length - 1] := by
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hl]
    rw [this, Option.some.injEq] at hL; exact hL ▸ hb
  have hnd : L.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    dsimp only at heq
    have hno_lt : ∀ p q (hp : p < L.length) (hq : q < L.length), p < q → L[p] ≠ L[q] := by
      intro p q hp hq hlt hpq
      have htake : IsWalk r (L.take (p + 1)) := isWalk_take (p + 1) (by omega) hW
      let L' := L.take (p + 1) ++ L.drop (q + 1)
      have hlen' : L'.length = p + 1 + (L.length - (q + 1)) := by
        simp only [L', List.length_append, List.length_take, List.length_drop]
        omega
      have hshorter : L'.length < L.length := by omega
      have hpos' : 0 < L'.length := by omega
      have htake_ne : L.take (p + 1) ≠ [] := by
        intro h
        have hlen : (L.take (p + 1)).length = 0 := by rw [h]; rfl
        rw [List.length_take] at hlen; omega
      have hH' : L'.head? = some a := by
        rw [List.head?_append_of_ne_nil _ htake_ne]
        have : (L.take (p + 1)).head? = L.head? := by cases L <;> simp at hp ⊢
        rw [this, hH]
      by_cases hqm : q + 1 < L.length
      · have hrstep : r L[p] L[q + 1] := by rw [hpq]; exact isWalk_getElem hW hqm
        have hsc := isWalk_shortcut hW hp hqm hrstep
        have hge := hmin L' hpos' hsc.1 ⟨a, ha, hsc.2.1.trans hH⟩ ⟨b, hb, hsc.2.2.trans hL⟩
        omega
      · have hqlast : q = L.length - 1 := by omega
        have hdrop_nil : L.drop (q + 1) = [] := List.drop_eq_nil_iff.mpr (by omega)
        have hL'_eq : L' = L.take (p + 1) := by simp [L', hdrop_nil]
        have hlast' : L'.getLast? = some b := by
          rw [hL'_eq, List.getLast?_eq_getElem?]
          have hltake : (L.take (p + 1)).length = p + 1 := by simp [List.length_take]; omega
          rw [hltake, Nat.add_sub_cancel, List.getElem?_take_of_lt (by omega : p < p + 1),
            List.getElem?_eq_getElem hp, hpq]
          have hqeq : L[q] = L[L.length - 1] := by congr 1
          rw [hqeq]
          have : L.getLast? = some L[L.length - 1] := by
            rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
          rw [← this, hL]
        have hge := hmin L' hpos' (hL'_eq ▸ htake) ⟨a, ha, hH'⟩ ⟨b, hb, hlast'⟩
        omega
    by_contra hne_ij
    have hne_val : i ≠ j := fun h => hne_ij (Fin.ext h)
    by_cases hlt : i < j
    · exact hno_lt i j hi hj hlt heq
    · exact hno_lt j i hj hi (by omega) heq.symm
  have hchord : ∀ i j (hi : i < L.length) (hj : j < L.length), i + 2 ≤ j → ¬ r L[i] L[j] := by
    intro i j hi hj hgap hr
    have hsc := isWalk_shortcut hW hi hj hr
    let L' := L.take (i + 1) ++ L.drop j
    have hlen' : L'.length = i + 1 + (L.length - j) := by
      simp only [L', List.length_append, List.length_take, List.length_drop]; omega
    have hge := hmin L' (by omega) hsc.1 ⟨a, ha, hsc.2.1.trans hH⟩ ⟨b, hb, hsc.2.2.trans hL⟩
    omega
  have hnoA : ∀ i (hi : i < L.length), 0 < i → ¬ A L[i] := by
    intro i hi hpos hAi
    let L' := L.drop i
    have hlen' : L'.length = L.length - i := List.length_drop
    have hH' : L'.head? = some L[i] := by
      rw [List.head?_eq_getElem?, List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem hi]
    have hL' : L'.getLast? = some b := by
      rw [List.getLast?_eq_getElem?, hlen', List.getElem?_drop]
      have hidx : i + (L.length - i - 1) = L.length - 1 := by omega
      rw [hidx, ← List.getLast?_eq_getElem?, hL]
    have hge := hmin L' (by omega) (isWalk_drop i hi hW) ⟨L[i], hAi, hH'⟩ ⟨b, hb, hL'⟩
    omega
  have hnoB : ∀ i (hi : i < L.length), i + 1 < L.length → ¬ B L[i] := by
    intro i hi hlt hBi
    let L' := L.take (i + 1)
    have hlen' : L'.length = i + 1 := by simp [L', List.length_take]; omega
    have hH' : L'.head? = some a := by
      have : L'.head? = L.head? := by cases L <;> simp [L'] at hi ⊢
      rw [this, hH]
    have hL' : L'.getLast? = some L[i] := by
      rw [List.getLast?_eq_getElem?, hlen', Nat.add_sub_cancel,
        List.getElem?_take_of_lt (by omega : i < i + 1), List.getElem?_eq_getElem hi]
    have hge := hmin L' (by omega) (isWalk_take (i + 1) (by omega) hW) ⟨a, ha, hH'⟩ ⟨L[i], hBi, hL'⟩
    omega
  exact ⟨L, hne, hnd, hW, hL0, hLlast, hchord, hnoA, hnoB⟩

omit [Fintype V] [DecidableEq V] in
private lemma boundary_edge_of_reflTransGen {r : V → V → Prop} {T : Finset V} {a b : V}
    (h : Relation.ReflTransGen r a b) (ha : a ∈ T) (hb : b ∉ T) :
    ∃ u v, u ∈ T ∧ v ∉ T ∧ r u v := by
  induction h with
  | refl => exact absurd ha hb
  | @tail c d _ hcd ih =>
    by_cases hc : c ∈ T
    · exact ⟨c, d, hc, hb, hcd⟩
    · exact ih hc

omit [Fintype V] in
private lemma extend_rb_part (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (hconn : IsConnOn G S)
    (R B : Finset V) (hsub : R ∪ B ⊆ S) (hne : (R ∪ B).Nonempty) (hRB : IsRBPart G R B) :
    ∃ R' B' : Finset V, R ⊆ R' ∧ B ⊆ B' ∧ R' ∪ B' = S ∧ IsRBPart G R' B' := by
  induction hn : (S \ (R ∪ B)).card using Nat.strong_induction_on generalizing R B with
  | h n ih =>
    by_cases hempty : S \ (R ∪ B) = ∅
    · have hcov : R ∪ B = S := Finset.Subset.antisymm hsub (Finset.sdiff_eq_empty_iff_subset.mp hempty)
      exact ⟨R, B, Finset.Subset.refl R, Finset.Subset.refl B, hcov, hRB⟩
    · obtain ⟨w, hw⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      obtain ⟨a, ha⟩ := hne
      have hreach := hconn a (hsub ha) w (Finset.mem_sdiff.mp hw).1
      obtain ⟨u, v, huRB, hvnotRB, hadjIn⟩ := boundary_edge_of_reflTransGen hreach ha
        (Finset.mem_sdiff.mp hw).2
      have hvS : v ∈ S := hadjIn.2.1
      have huv : G.Adj u v := hadjIn.2.2
      have hvnotR : v ∉ R := fun h => hvnotRB (Finset.mem_union_left B h)
      have hvnotB : v ∉ B := fun h => hvnotRB (Finset.mem_union_right R h)
      by_cases hexR : ∃ r ∈ R, G.Adj r v
      · obtain ⟨r, hrR, hrv⟩ := hexR
        let B₁ := insert v B
        have hdisj₁ : Disjoint R B₁ := Finset.disjoint_insert_right.mpr ⟨hvnotR, hRB.1⟩
        have hmono : ∀ x y, BipAdj G R B x y → BipAdj G R B₁ x y := by
          intro x y hxy
          refine ⟨hxy.1, ?_⟩
          rcases hxy.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨h1, Finset.mem_insert_of_mem h2⟩
          · exact Or.inr ⟨Finset.mem_insert_of_mem h1, h2⟩
        have hrv_bip : BipAdj G R B₁ r v :=
          ⟨hrv, Or.inl ⟨hrR, Finset.mem_insert_self v B⟩⟩
        have hconn₁ : ∀ x ∈ R ∪ B₁, ∀ y ∈ R ∪ B₁, Relation.ReflTransGen (BipAdj G R B₁) x y := by
          have hto_r : ∀ x ∈ R ∪ B₁, Relation.ReflTransGen (BipAdj G R B₁) x r := by
            intro x hx
            by_cases hxv : x = v
            · subst hxv; exact Relation.ReflTransGen.single (bipAdj_symm G R B₁ hrv_bip)
            · have hxRB : x ∈ R ∪ B := by
                rcases Finset.mem_union.mp hx with h1 | h1
                · exact Finset.mem_union_left B h1
                · exact Finset.mem_union_right R (Finset.mem_of_mem_insert_of_ne h1 hxv)
              exact reflTransGen_mono hmono (hRB.2.2 x hxRB r (Finset.mem_union_left B hrR))
          intro x hx y hy
          have h1 := hto_r x hx
          have h2 : Relation.ReflTransGen (BipAdj G R B₁) r y :=
            reflTransGen_symm (fun p q hpq => bipAdj_symm G R B₁ hpq) (hto_r y hy)
          exact h1.trans h2
        have hRB₁ : IsRBPart G R B₁ := ⟨hdisj₁, hRB.2.1, hconn₁⟩
        have hsub₁ : R ∪ B₁ ⊆ S := by
          intro z hz
          rcases Finset.mem_union.mp hz with h1 | h1
          · exact hsub (Finset.mem_union_left B h1)
          · rcases Finset.mem_insert.mp h1 with rfl | h2
            · exact hvS
            · exact hsub (Finset.mem_union_right R h2)
        have hcard_lt : (S \ (R ∪ B₁)).card < n := by
          rw [← hn]
          have hss : S \ (R ∪ B₁) ⊂ S \ (R ∪ B) := by
            rw [Finset.ssubset_iff_of_subset]
            · exact ⟨v, Finset.mem_sdiff.mpr ⟨hvS, hvnotRB⟩,
                fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_right R (Finset.mem_insert_self v B))⟩
            · intro z hz
              exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hz).1, fun h =>
                (Finset.mem_sdiff.mp hz).2 (by
                  rcases Finset.mem_union.mp h with h1 | h1
                  · exact Finset.mem_union_left B₁ h1
                  · exact Finset.mem_union_right R (Finset.mem_insert_of_mem h1))⟩
          exact Finset.card_lt_card hss
        obtain ⟨R', B', hRR', hB₁B', hcov', hRB'⟩ :=
          ih (S \ (R ∪ B₁)).card hcard_lt R B₁ hsub₁ ⟨v, Finset.mem_union_right R (Finset.mem_insert_self v B)⟩ hRB₁ rfl
        exact ⟨R', B', hRR', Finset.Subset.trans (Finset.subset_insert v B) hB₁B', hcov', hRB'⟩
      · push Not at hexR
        have huB : u ∈ B := by
          rcases Finset.mem_union.mp huRB with huR | huB
          · exact absurd huv (hexR u huR)
          · exact huB
        let R₁ := insert v R
        have hdisj₁ : Disjoint R₁ B := Finset.disjoint_insert_left.mpr ⟨hvnotB, hRB.1⟩
        have hind₁ : ∀ p ∈ R₁, ∀ q ∈ R₁, ¬ G.Adj p q := by
          intro p hp q hq hadj
          rcases Finset.mem_insert.mp hp with hpv | hpR <;>
            rcases Finset.mem_insert.mp hq with hqv | hqR
          · rw [hpv, hqv] at hadj; exact G.loopless.irrefl v hadj
          · rw [hpv] at hadj; exact hexR q hqR ((G.adj_comm v q).mp hadj)
          · rw [hqv] at hadj; exact hexR p hpR hadj
          · exact hRB.2.1 p hpR q hqR hadj
        have hmono : ∀ x y, BipAdj G R B x y → BipAdj G R₁ B x y := by
          intro x y hxy
          refine ⟨hxy.1, ?_⟩
          rcases hxy.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨Finset.mem_insert_of_mem h1, h2⟩
          · exact Or.inr ⟨h1, Finset.mem_insert_of_mem h2⟩
        have huv_bip : BipAdj G R₁ B u v :=
          ⟨huv, Or.inr ⟨huB, Finset.mem_insert_self v R⟩⟩
        have hconn₁ : ∀ x ∈ R₁ ∪ B, ∀ y ∈ R₁ ∪ B, Relation.ReflTransGen (BipAdj G R₁ B) x y := by
          have hto_u : ∀ x ∈ R₁ ∪ B, Relation.ReflTransGen (BipAdj G R₁ B) x u := by
            intro x hx
            by_cases hxv : x = v
            · subst hxv; exact Relation.ReflTransGen.single (bipAdj_symm G R₁ B huv_bip)
            · have hxRB : x ∈ R ∪ B := by
                rcases Finset.mem_union.mp hx with h1 | h1
                · exact Finset.mem_union_left B (Finset.mem_of_mem_insert_of_ne h1 hxv)
                · exact Finset.mem_union_right R h1
              exact reflTransGen_mono hmono (hRB.2.2 x hxRB u (Finset.mem_union_right R huB))
          intro x hx y hy
          have h1 := hto_u x hx
          have h2 : Relation.ReflTransGen (BipAdj G R₁ B) u y :=
            reflTransGen_symm (fun p q hpq => bipAdj_symm G R₁ B hpq) (hto_u y hy)
          exact h1.trans h2
        have hRB₁ : IsRBPart G R₁ B := ⟨hdisj₁, hind₁, hconn₁⟩
        have hsub₁ : R₁ ∪ B ⊆ S := by
          intro z hz
          rcases Finset.mem_union.mp hz with h1 | h1
          · rcases Finset.mem_insert.mp h1 with rfl | h2
            · exact hvS
            · exact hsub (Finset.mem_union_left B h2)
          · exact hsub (Finset.mem_union_right R h1)
        have hcard_lt : (S \ (R₁ ∪ B)).card < n := by
          rw [← hn]
          have hss : S \ (R₁ ∪ B) ⊂ S \ (R ∪ B) := by
            rw [Finset.ssubset_iff_of_subset]
            · exact ⟨v, Finset.mem_sdiff.mpr ⟨hvS, hvnotRB⟩,
                fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left B (Finset.mem_insert_self v R))⟩
            · intro z hz
              exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hz).1, fun h =>
                (Finset.mem_sdiff.mp hz).2 (by
                  rcases Finset.mem_union.mp h with h1 | h1
                  · exact Finset.mem_union_left B (Finset.mem_insert_of_mem h1)
                  · exact Finset.mem_union_right R₁ h1)⟩
          exact Finset.card_lt_card hss
        obtain ⟨R', B', hR₁R', hBB', hcov', hRB'⟩ :=
          ih (S \ (R₁ ∪ B)).card hcard_lt R₁ B hsub₁ ⟨v, Finset.mem_union_left B (Finset.mem_insert_self v R)⟩ hRB₁ rfl
        exact ⟨R', B', Finset.Subset.trans (Finset.subset_insert v R) hR₁R', hBB', hcov', hRB'⟩

omit [Fintype V] in
/-- Lemma 2: Extend any nonempty chordless walk `L` in a connected subset `S` to an
R-B-partition `(R, B)` of `S` alternating along `L`, starting in `R` (`startInR = true`)
or in `B` (`startInR = false`). -/
private lemma lemma2_extend (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (hconn : IsConnOn G S)
    (L : List V) (hne : L ≠ []) (hnd : L.Nodup)
    (hLS : ∀ v ∈ L, v ∈ S) (hW : IsWalk (AdjIn G S) L)
    (hchord : ∀ i j (hi : i < L.length) (hj : j < L.length), i + 2 ≤ j → ¬ G.Adj L[i] L[j])
    (startInR : Bool) :
    ∃ R B : Finset V,
      R ∪ B = S ∧ IsRBPart G R B ∧
      (∀ i (hi : i < L.length), L[i] ∈ R ↔ decide (i % 2 = 0) = startInR) := by
  have hlen_pos : 0 < L.length := List.length_pos_iff_ne_nil.mpr hne
  let R₀ : Finset V :=
    ((Finset.univ : Finset (Fin L.length)).filter (fun i => decide (i.val % 2 = 0) = startInR)).image
      (fun i => L[i.val])
  let B₀ : Finset V :=
    ((Finset.univ : Finset (Fin L.length)).filter (fun i => decide (i.val % 2 = 0) ≠ startInR)).image
      (fun i => L[i.val])
  have hinj : ∀ (i j : Fin L.length), L[i.val] = L[j.val] → i = j := by
    intro i j heq
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp heq)
  have hmemR₀ : ∀ i (hi : i < L.length), L[i] ∈ R₀ ↔ decide (i % 2 = 0) = startInR := by
    intro i hi
    simp only [R₀, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj, heq⟩
      have hji : j = ⟨i, hi⟩ := hinj j ⟨i, hi⟩ heq
      rw [hji] at hj; exact hj
    · intro h; exact ⟨⟨i, hi⟩, h, rfl⟩
  have hmemB₀ : ∀ i (hi : i < L.length), L[i] ∈ B₀ ↔ decide (i % 2 = 0) ≠ startInR := by
    intro i hi
    simp only [B₀, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj, heq⟩
      have hji : j = ⟨i, hi⟩ := hinj j ⟨i, hi⟩ heq
      rw [hji] at hj; exact hj
    · intro h; exact ⟨⟨i, hi⟩, h, rfl⟩
  have hdisj₀ : Disjoint R₀ B₀ := by
    rw [Finset.disjoint_left]
    intro x hxR hxB
    simp only [R₀, B₀, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hxR hxB
    obtain ⟨i, hi, rfl⟩ := hxR
    obtain ⟨j, hj, heq⟩ := hxB
    have hij := hinj j i heq
    rw [hij] at hj; exact hj hi
  have hind₀ : ∀ u ∈ R₀, ∀ v ∈ R₀, ¬ G.Adj u v := by
    intro u hu v hv hadj
    simp only [R₀, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    obtain ⟨i, hi, rfl⟩ := hu
    obtain ⟨j, hj, rfl⟩ := hv
    have hne_ij : i.val ≠ j.val := fun h => by
      simp [h] at hadj
    have hpar : i.val % 2 = j.val % 2 := by
      have hiff : decide (i.val % 2 = 0) = decide (j.val % 2 = 0) := hi.trans hj.symm
      by_cases h1 : i.val % 2 = 0 <;> by_cases h2 : j.val % 2 = 0 <;> simp [h1, h2] at hiff <;> omega
    by_cases hlt : i.val < j.val
    · exact hchord i.val j.val i.isLt j.isLt (by omega) hadj
    · exact hchord j.val i.val j.isLt i.isLt (by omega) ((G.adj_comm _ _).mp hadj)
  have hwalk_bip : ∀ k (hk : k < L.length), Relation.ReflTransGen (BipAdj G R₀ B₀) L[0] L[k] := by
    intro k
    induction k with
    | zero => intro _; exact Relation.ReflTransGen.refl
    | succ m ih =>
      intro hm
      have hprev := ih (by omega)
      have hstep : AdjIn G S L[m] L[m + 1] := isWalk_getElem hW hm
      have hbip : BipAdj G R₀ B₀ L[m] L[m + 1] := by
        refine ⟨hstep.2.2, ?_⟩
        by_cases h1 : decide (m % 2 = 0) = startInR
        · have h2 : decide ((m + 1) % 2 = 0) ≠ startInR := by
            intro heq; have h3 := h1.trans heq.symm
            by_cases hm0 : m % 2 = 0
            · have hm1 : (m + 1) % 2 ≠ 0 := by omega
              simp [hm0, hm1] at h3
            · have hm1 : (m + 1) % 2 = 0 := by omega
              simp [hm0, hm1] at h3
          exact Or.inl ⟨(hmemR₀ m (by omega)).mpr h1, (hmemB₀ (m + 1) hm).mpr h2⟩
        · have h2 : decide ((m + 1) % 2 = 0) = startInR := by
            cases startInR
            · have hm0 : m % 2 = 0 := by
                by_contra h; exact h1 (by simp [h])
              have hm1 : (m + 1) % 2 ≠ 0 := by omega
              simp [hm1]
            · have hm0 : m % 2 ≠ 0 := by
                intro h; exact h1 (by simp [h])
              have hm1 : (m + 1) % 2 = 0 := by omega
              simp [hm1]
          exact Or.inr ⟨(hmemB₀ m (by omega)).mpr h1, (hmemR₀ (m + 1) hm).mpr h2⟩
      exact hprev.tail hbip
  have hmem_idx : ∀ x ∈ R₀ ∪ B₀, ∃ i : Fin L.length, L[i.val] = x := by
    intro x hx
    rcases Finset.mem_union.mp hx with h1 | h1
    · simp only [R₀, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at h1
      obtain ⟨i, _, rfl⟩ := h1; exact ⟨i, rfl⟩
    · simp only [B₀, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at h1
      obtain ⟨i, _, rfl⟩ := h1; exact ⟨i, rfl⟩
  have hconn₀ : ∀ x ∈ R₀ ∪ B₀, ∀ y ∈ R₀ ∪ B₀, Relation.ReflTransGen (BipAdj G R₀ B₀) x y := by
    intro x hx y hy
    obtain ⟨i, rfl⟩ := hmem_idx x hx
    obtain ⟨j, rfl⟩ := hmem_idx y hy
    have h1 := reflTransGen_symm (fun p q hpq => bipAdj_symm G R₀ B₀ hpq)
      (hwalk_bip i.val i.isLt)
    exact h1.trans (hwalk_bip j.val j.isLt)
  have hsub₀ : R₀ ∪ B₀ ⊆ S := by
    intro x hx
    obtain ⟨i, rfl⟩ := hmem_idx x hx
    exact hLS L[i.val] (List.getElem_mem i.isLt)
  have hne₀ : (R₀ ∪ B₀).Nonempty := by
    refine ⟨L[0], ?_⟩
    by_cases h0 : decide (0 % 2 = 0) = startInR
    · exact Finset.mem_union_left B₀ ((hmemR₀ 0 hlen_pos).mpr h0)
    · exact Finset.mem_union_right R₀ ((hmemB₀ 0 hlen_pos).mpr h0)
  obtain ⟨R, B, hR₀R, hB₀B, hcov, hRB⟩ :=
    extend_rb_part G S hconn R₀ B₀ hsub₀ hne₀ ⟨hdisj₀, hind₀, hconn₀⟩
  refine ⟨R, B, hcov, hRB, ?_⟩
  intro i hi
  constructor
  · intro hiR
    by_contra hne_b
    have hiB : L[i] ∈ B := hB₀B ((hmemB₀ i hi).mpr hne_b)
    exact Finset.disjoint_left.mp hRB.1 hiR hiB
  · intro heq
    exact hR₀R ((hmemR₀ i hi).mpr heq)

/-- Ancestor relation in a spanning tree rooted at `r` on `S`. -/
private def TreeAnc (S : Finset V) (r : V) (parent : V → V) : V → V → Prop :=
  Relation.ReflTransGen (fun a b => b ∈ S ∧ b ≠ r ∧ parent b = a)

omit [Fintype V] [DecidableEq V] in
private lemma depth_le_of_treeAnc {S : Finset V} {r : V} {parent : V → V} {depth : V → ℕ}
    (hstep : ∀ v ∈ S, v ≠ r → depth v = depth (parent v) + 1)
    {a b : V} (h : TreeAnc S r parent a b) :
    depth a ≤ depth b ∧ (a ≠ b → depth a + 1 ≤ depth b) := by
  induction h with
  | refl => exact ⟨le_rfl, fun hne => absurd rfl hne⟩
  | @tail c d _ hcd ih =>
    have hd : depth d = depth c + 1 := by
      have := hstep d hcd.1 hcd.2.1; rw [hcd.2.2] at this; exact this
    exact ⟨by omega, fun _ => by omega⟩

omit [Fintype V] [DecidableEq V] in
private lemma treeAnc_root {S : Finset V} {r : V} {parent : V → V} {depth : V → ℕ}
    (hstep : ∀ v ∈ S, v ≠ r → parent v ∈ S ∧ depth v = depth (parent v) + 1) :
    ∀ v ∈ S, TreeAnc S r parent r v := by
  intro v hv
  induction hn : depth v using Nat.strong_induction_on generalizing v with
  | h n ih =>
    by_cases hvr : v = r
    · subst hvr; exact Relation.ReflTransGen.refl
    · obtain ⟨hpS, hdp⟩ := hstep v hv hvr
      have hlt : depth (parent v) < n := by omega
      have hprev := ih (depth (parent v)) hlt (parent v) hpS rfl
      exact hprev.tail ⟨hv, hvr, rfl⟩

omit [Fintype V] in
/-- Every connected finite induced subgraph `G[S]` with root `r ∈ S` has a normal (DFS)
spanning tree: every edge of `G[S]` connects an ancestor and a descendant. -/
private lemma exists_normal_spanning_tree (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (r : V) (hr : r ∈ S) (hconn : IsConnOn G S) :
    ∃ (parent : V → V) (depth : V → ℕ),
      depth r = 0 ∧
      (∀ v ∈ S, v ≠ r → parent v ∈ S ∧ G.Adj v (parent v) ∧ depth v = depth (parent v) + 1) ∧
      (∀ u ∈ S, ∀ v ∈ S, G.Adj u v → TreeAnc S r parent u v ∨ TreeAnc S r parent v u) := by
  classical
  induction hn : S.card using Nat.strong_induction_on generalizing S r with
  | h n ih =>
    let S' := S.erase r
    let Comp : V → Finset V := fun x =>
      S'.filter (fun y => Relation.ReflTransGen (AdjIn G S') x y)
    have hComp_sub : ∀ x, Comp x ⊆ S' := fun x => Finset.filter_subset _ S'
    have hComp_self : ∀ x ∈ S', x ∈ Comp x := fun x hx =>
      Finset.mem_filter.mpr ⟨hx, Relation.ReflTransGen.refl⟩
    have hComp_eq : ∀ x ∈ S', ∀ y ∈ Comp x, Comp y = Comp x := by
      intro x _ y hy
      have hxy : Relation.ReflTransGen (AdjIn G S') x y := (Finset.mem_filter.mp hy).2
      have hyx : Relation.ReflTransGen (AdjIn G S') y x :=
        reflTransGen_symm (fun p q hpq => adjIn_symm G S' hpq) hxy
      ext z; simp only [Comp, Finset.mem_filter]
      exact ⟨fun ⟨hz, hyz⟩ => ⟨hz, hxy.trans hyz⟩, fun ⟨hz, hxz⟩ => ⟨hz, hyx.trans hxz⟩⟩
    have hComp_conn : ∀ x ∈ S', IsConnOn G (Comp x) := by
      intro x _ u hu v hv
      have hxu : Relation.ReflTransGen (AdjIn G S') x u := (Finset.mem_filter.mp hu).2
      have hxv : Relation.ReflTransGen (AdjIn G S') x v := (Finset.mem_filter.mp hv).2
      have huv : Relation.ReflTransGen (AdjIn G S') u v :=
        (reflTransGen_symm (fun p q hpq => adjIn_symm G S' hpq) hxu).trans hxv
      have hlift : ∀ a b, Relation.ReflTransGen (AdjIn G S') a b → a ∈ Comp x →
          Relation.ReflTransGen (AdjIn G (Comp x)) a b := by
        intro a b hab
        induction hab with
        | refl => intro _; exact Relation.ReflTransGen.refl
        | @tail c d hxc hcd ih' =>
          intro ha
          have hc : c ∈ Comp x := Finset.mem_filter.mpr
            ⟨hcd.1, (Finset.mem_filter.mp ha).2.trans hxc⟩
          have hd : d ∈ Comp x := Finset.mem_filter.mpr
            ⟨hcd.2.1, (Finset.mem_filter.mp hc).2.tail hcd⟩
          exact (ih' ha).tail ⟨hc, hd, hcd.2.2⟩
      exact hlift u v huv hu
    have hComp_adj_r : ∀ x ∈ S', ∃ rx ∈ Comp x, G.Adj r rx := by
      intro x hx
      have hxS : x ∈ S := Finset.mem_of_mem_erase hx
      have hreach := hconn x hxS r hr
      have hrnot : r ∉ Comp x := fun hm =>
        (Finset.mem_erase.mp (hComp_sub x hm)).1 rfl
      obtain ⟨u, v, huC, hvnotC, hadj⟩ :=
        boundary_edge_of_reflTransGen hreach (hComp_self x hx) hrnot
      have hvr : v = r := by
        by_contra hne
        have hvS' : v ∈ S' := Finset.mem_erase.mpr ⟨hne, hadj.2.1⟩
        have huS' : u ∈ S' := hComp_sub x huC
        have hxu : Relation.ReflTransGen (AdjIn G S') x u := (Finset.mem_filter.mp huC).2
        have hvC : v ∈ Comp x := Finset.mem_filter.mpr ⟨hvS', hxu.tail ⟨huS', hvS', hadj.2.2⟩⟩
        exact hvnotC hvC
      subst hvr
      exact ⟨u, huC, (G.adj_comm u v).mp hadj.2.2⟩
    let IsComp : Finset V → Prop := fun C => ∃ x ∈ S', C = Comp x
    have hcomp_ex : ∀ C, IsComp C →
        ∃ d : V × (V → V) × (V → ℕ),
          d.1 ∈ C ∧ G.Adj r d.1 ∧
          d.2.2 d.1 = 0 ∧
          (∀ v ∈ C, v ≠ d.1 → d.2.1 v ∈ C ∧ G.Adj v (d.2.1 v) ∧ d.2.2 v = d.2.2 (d.2.1 v) + 1) ∧
          (∀ u ∈ C, ∀ v ∈ C, G.Adj u v →
            TreeAnc C d.1 d.2.1 u v ∨ TreeAnc C d.1 d.2.1 v u) := by
      intro C hC
      obtain ⟨x, hx, rfl⟩ := hC
      obtain ⟨rx, hrxC, hrrx⟩ := hComp_adj_r x hx
      have hlt : (Comp x).card < n := by
        rw [← hn]
        calc (Comp x).card ≤ S'.card := Finset.card_le_card (hComp_sub x)
          _ < S.card := by rw [Finset.card_erase_of_mem hr]; have := Finset.card_pos.mpr ⟨r, hr⟩; omega
      obtain ⟨pC, dC, hd0, hstepC, hancC⟩ := ih (Comp x).card hlt (Comp x) rx hrxC (hComp_conn x hx) rfl
      exact ⟨(rx, pC, dC), hrxC, hrrx, hd0, hstepC, hancC⟩
    let compData : Finset V → V × (V → V) × (V → ℕ) := fun C =>
      if hC : IsComp C then (hcomp_ex C hC).choose else (r, fun _ => r, fun _ => 0)
    have hcomp_spec : ∀ C (hC : IsComp C),
        (compData C).1 ∈ C ∧ G.Adj r (compData C).1 ∧
        (compData C).2.2 (compData C).1 = 0 ∧
        (∀ v ∈ C, v ≠ (compData C).1 →
          (compData C).2.1 v ∈ C ∧ G.Adj v ((compData C).2.1 v) ∧
          (compData C).2.2 v = (compData C).2.2 ((compData C).2.1 v) + 1) ∧
        (∀ u ∈ C, ∀ v ∈ C, G.Adj u v →
          TreeAnc C (compData C).1 (compData C).2.1 u v ∨
          TreeAnc C (compData C).1 (compData C).2.1 v u) := by
      intro C hC
      simp only [compData, hC, ↓reduceDIte]
      exact (hcomp_ex C hC).choose_spec
    let parent : V → V := fun v =>
      if v ∈ S' then
        if v = (compData (Comp v)).1 then r else (compData (Comp v)).2.1 v
      else r
    let depth : V → ℕ := fun v =>
      if v ∈ S' then (compData (Comp v)).2.2 v + 1 else 0
    have hrnotS' : r ∉ S' := fun h => (Finset.mem_erase.mp h).1 rfl
    have hdepth_r : depth r = 0 := by simp [depth, hrnotS']
    have hstep : ∀ v ∈ S, v ≠ r → parent v ∈ S ∧ G.Adj v (parent v) ∧ depth v = depth (parent v) + 1 := by
      intro v hvS hvr
      have hvS' : v ∈ S' := Finset.mem_erase.mpr ⟨hvr, hvS⟩
      have hspec := hcomp_spec (Comp v) ⟨v, hvS', rfl⟩
      by_cases hvroot : v = (compData (Comp v)).1
      · have hp : parent v = r := by
          dsimp only [parent]
          simp only [hvS', ↓reduceIte]
          split_ifs
          rfl
        have hd : depth v = 1 := by
          simp only [depth, hvS', ↓reduceIte]
          have h0 : (compData (Comp v)).2.2 v = 0 := by
            generalize hC : Comp v = C at hvroot hspec ⊢
            rw [hvroot]; exact hspec.2.2.1
          omega
        refine ⟨hp ▸ hr, ?_, by rw [hp, hdepth_r, hd]⟩
        rw [hp]
        generalize hC : Comp v = C at hvroot hspec
        rw [hvroot]; exact (G.adj_comm r _).mp hspec.2.1
      · have hp : parent v = (compData (Comp v)).2.1 v := by simp [parent, hvS', hvroot]
        obtain ⟨hpC, hadj, hdC⟩ := hspec.2.2.2.1 v (hComp_self v hvS') hvroot
        have hpS' : parent v ∈ S' := hp ▸ hComp_sub v hpC
        have hComp_p : Comp (parent v) = Comp v := hComp_eq v hvS' (parent v) (hp ▸ hpC)
        have hdp : depth (parent v) = (compData (Comp v)).2.2 (parent v) + 1 := by
          simp only [depth, hpS', ↓reduceIte, hComp_p]
        have hdv : depth v = (compData (Comp v)).2.2 v + 1 := by
          simp only [depth, hvS', ↓reduceIte]
        refine ⟨Finset.mem_of_mem_erase hpS', hp ▸ hadj, ?_⟩
        rw [hdv, hdp, hp, hdC]
    have hlift_anc : ∀ x (hx : x ∈ S') u v,
        TreeAnc (Comp x) (compData (Comp x)).1 (compData (Comp x)).2.1 u v →
        TreeAnc S r parent u v := by
      intro x hx u v hanc
      refine reflTransGen_mono ?_ hanc
      intro a b ⟨hbC, hbne, hpb⟩
      have hbS' : b ∈ S' := hComp_sub x hbC
      have hComp_b : Comp b = Comp x := hComp_eq x hx b hbC
      refine ⟨Finset.mem_of_mem_erase hbS', (Finset.mem_erase.mp hbS').1, ?_⟩
      simp only [parent, hbS', ↓reduceIte, hComp_b, hbne]
      exact hpb
    refine ⟨parent, depth, hdepth_r, hstep, ?_⟩
    intro u huS v hvS hadj
    by_cases hur : u = r
    · subst hur
      exact Or.inl (treeAnc_root (fun w hw hwr => ⟨(hstep w hw hwr).1, (hstep w hw hwr).2.2⟩) v hvS)
    · by_cases hvr : v = r
      · subst hvr
        exact Or.inr (treeAnc_root (fun w hw hwr => ⟨(hstep w hw hwr).1, (hstep w hw hwr).2.2⟩) u huS)
      · have huS' : u ∈ S' := Finset.mem_erase.mpr ⟨hur, huS⟩
        have hvS' : v ∈ S' := Finset.mem_erase.mpr ⟨hvr, hvS⟩
        have hvCu : v ∈ Comp u := Finset.mem_filter.mpr
          ⟨hvS', Relation.ReflTransGen.single ⟨huS', hvS', hadj⟩⟩
        have hspec := hcomp_spec (Comp u) ⟨u, huS', rfl⟩
        rcases hspec.2.2.2.2 u (hComp_self u huS') v hvCu hadj with h1 | h2
        · exact Or.inl (hlift_anc u huS' u v h1)
        · exact Or.inr (hlift_anc u huS' v u h2)

/-- Lemma 10: Every connected graph on `≥ 3` vertices with minimum degree `≥ 2` has an edge
`x-y` whose removal (deleting both `x` and `y`) leaves a connected graph. -/
private lemma lemma10_removable_edge (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : IsConnOn G Finset.univ)
    (hcard : 3 ≤ Fintype.card V)
    (hdeg : ∀ v : V, 2 ≤ G.degree v) :
    ∃ x y : V, G.Adj x y ∧ IsConnOn G ((Finset.univ.erase x).erase y) := by
  have huniv_ne : (Finset.univ : Finset V).Nonempty := by
    rw [← Finset.card_pos, Finset.card_univ]; omega
  obtain ⟨r, hr⟩ := huniv_ne
  obtain ⟨parent, depth, hdepth_r, hstep, hanc⟩ :=
    exists_normal_spanning_tree G Finset.univ r hr hconn
  obtain ⟨x, _, hxmax⟩ := Finset.exists_max_image Finset.univ depth ⟨r, hr⟩
  have hdepth_le : ∀ a b, TreeAnc Finset.univ r parent a b →
      depth a ≤ depth b ∧ (a ≠ b → depth a + 1 ≤ depth b) :=
    fun _ _ h => depth_le_of_treeAnc (fun v hv hvr => (hstep v hv hvr).2.2) h
  have hdx_ge2 : 2 ≤ depth x := by
    by_contra hlt
    have hdx_le1 : depth x ≤ 1 := by omega
    have hdegr : 2 ≤ (G.neighborFinset r).card := by simpa [SimpleGraph.card_neighborFinset_eq_degree] using hdeg r
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset r).card)
    have hrv : G.Adj r v := (G.mem_neighborFinset r v).mp hv
    have hvr : v ≠ r := (G.ne_of_adj hrv).symm
    have hdv1 : depth v = 1 := by
      have h1 := (hstep v (Finset.mem_univ v) hvr).2.2
      have h2 := hxmax v (Finset.mem_univ v)
      omega
    have hdegv : 2 ≤ (G.neighborFinset v).card := by
      simpa [SimpleGraph.card_neighborFinset_eq_degree] using hdeg v
    have herase_pos : 0 < ((G.neighborFinset v).erase r).card := by
      by_cases hmr : r ∈ G.neighborFinset v
      · rw [Finset.card_erase_of_mem hmr]; omega
      · rw [Finset.erase_eq_of_notMem hmr]; omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp herase_pos
    have hur : u ≠ r := Finset.ne_of_mem_erase hu
    have hvu : G.Adj v u := (G.mem_neighborFinset v u).mp (Finset.mem_of_mem_erase hu)
    have huv : u ≠ v := (G.ne_of_adj hvu).symm
    have hdu1 : depth u = 1 := by
      have h1 := (hstep u (Finset.mem_univ u) hur).2.2
      have h2 := hxmax u (Finset.mem_univ u)
      omega
    rcases hanc v (Finset.mem_univ v) u (Finset.mem_univ u) hvu with h1 | h2
    · have := (hdepth_le v u h1).2 huv.symm; omega
    · have := (hdepth_le u v h2).2 huv; omega
  have hxr : x ≠ r := fun h => by rw [h, hdepth_r] at hdx_ge2; omega
  let y := parent x
  have hxy : G.Adj x y := (hstep x (Finset.mem_univ x) hxr).2.1
  have hdx_dy : depth x = depth y + 1 := (hstep x (Finset.mem_univ x) hxr).2.2
  have hyr : y ≠ r := fun h => by rw [h, hdepth_r] at hdx_dy; omega
  let S_rem := (Finset.univ.erase x).erase y
  have hr_rem : r ∈ S_rem :=
    Finset.mem_erase.mpr ⟨hyr.symm, Finset.mem_erase.mpr ⟨hxr.symm, Finset.mem_univ r⟩⟩
  have hnot_anc_reach : ∀ w ∈ S_rem, ¬ TreeAnc Finset.univ r parent y w →
      Relation.ReflTransGen (AdjIn G S_rem) w r := by
    intro w hw hnot
    induction hn : depth w using Nat.strong_induction_on generalizing w with
    | h n ih =>
      by_cases hwr : w = r
      · subst hwr; exact Relation.ReflTransGen.refl
      · obtain ⟨_, hadj, hdp⟩ := hstep w (Finset.mem_univ w) hwr
        have hp_not_anc : ¬ TreeAnc Finset.univ r parent y (parent w) := fun h =>
          hnot (h.tail ⟨Finset.mem_univ w, hwr, rfl⟩)
        have hpy : parent w ≠ y := fun h => hp_not_anc (h ▸ Relation.ReflTransGen.refl)
        have hpx : parent w ≠ x := fun h => by
          have := hxmax w (Finset.mem_univ w); rw [h] at hdp; omega
        have hp_rem : parent w ∈ S_rem :=
          Finset.mem_erase.mpr ⟨hpy, Finset.mem_erase.mpr ⟨hpx, Finset.mem_univ _⟩⟩
        have hprev := ih (depth (parent w)) (by omega) (parent w) hp_rem hp_not_anc rfl
        exact Relation.ReflTransGen.head ⟨hw, hp_rem, hadj⟩ hprev
  have hall_reach : ∀ v ∈ S_rem, Relation.ReflTransGen (AdjIn G S_rem) v r := by
    intro v hv
    by_cases hanc_yv : TreeAnc Finset.univ r parent y v
    · have hvy : v ≠ y := (Finset.mem_erase.mp hv).1
      have hdv_eq : depth v = depth x := by
        have h1 := (hdepth_le y v hanc_yv).2 hvy.symm
        have h2 := hxmax v (Finset.mem_univ v)
        omega
      have hdegv : 2 ≤ (G.neighborFinset v).card := by
        simpa [SimpleGraph.card_neighborFinset_eq_degree] using hdeg v
      have herase_pos : 0 < ((G.neighborFinset v).erase y).card := by
        by_cases hmy : y ∈ G.neighborFinset v
        · rw [Finset.card_erase_of_mem hmy]; omega
        · rw [Finset.erase_eq_of_notMem hmy]; omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp herase_pos
      have hwy : w ≠ y := Finset.ne_of_mem_erase hw
      have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp (Finset.mem_of_mem_erase hw)
      have hne_vw : v ≠ w := G.ne_of_adj hvw
      have hdw_lt : depth w < depth x := by
        rcases hanc v (Finset.mem_univ v) w (Finset.mem_univ w) hvw with h1 | h2
        · have := (hdepth_le v w h1).2 hne_vw
          have := hxmax w (Finset.mem_univ w); omega
        · have := (hdepth_le w v h2).2 hne_vw.symm; omega
      have hwx : w ≠ x := fun h => by rw [h] at hdw_lt; omega
      have hw_rem : w ∈ S_rem :=
        Finset.mem_erase.mpr ⟨hwy, Finset.mem_erase.mpr ⟨hwx, Finset.mem_univ w⟩⟩
      have hnot_yw : ¬ TreeAnc Finset.univ r parent y w := by
        intro h; have := (hdepth_le y w h).2 hwy.symm; omega
      exact Relation.ReflTransGen.head ⟨hv, hw_rem, hvw⟩ (hnot_anc_reach w hw_rem hnot_yw)
    · exact hnot_anc_reach v hv hanc_yv
  refine ⟨x, y, hxy, ?_⟩
  intro u hu v hv
  have h1 := hall_reach u hu
  have h2 := reflTransGen_symm (fun p q hpq => adjIn_symm G S_rem hpq) (hall_reach v hv)
  exact h1.trans h2

/-! ### Section 6: Connected Case Analysis and Main Theorem -/

private lemma insert_insert_erase_erase (x y : V) :
    insert y (insert x ((Finset.univ.erase x).erase y)) = Finset.univ := by
  ext u; simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_univ, and_true]; tauto

private lemma getLast?_cons_of_ne_nil {α : Type*} (a : α) {L : List α} (h : L ≠ []) :
    (a :: L).getLast? = L.getLast? := by
  cases L with
  | nil => exact absurd rfl h
  | cons _ _ => rfl

omit [Fintype V] in
private lemma isWalk_bipAdj_lift (G : SimpleGraph V) (R B B_ext : Finset V) (u_bad : V)
    (hBsub : B ⊆ B_ext) :
    ∀ {Q : List V}, IsWalk (BipAdj G R B) Q → u_bad ∉ Q →
      IsWalk (BipAdj G (R.erase u_bad) B_ext) Q
  | [], hW, _ => False.elim hW
  | [_], _, _ => trivial
  | a :: b :: t, hW, hubad => by
    have ha : a ≠ u_bad := fun h => hubad (h ▸ List.mem_cons_self)
    have hb : b ≠ u_bad := fun h => hubad (List.mem_cons_of_mem a (h ▸ List.mem_cons_self))
    have hstep : BipAdj G (R.erase u_bad) B_ext a b := by
      refine ⟨hW.1.1, ?_⟩
      rcases hW.1.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨Finset.mem_erase.mpr ⟨ha, h1⟩, hBsub h2⟩
      · exact Or.inr ⟨hBsub h1, Finset.mem_erase.mpr ⟨hb, h2⟩⟩
    exact ⟨hstep, isWalk_bipAdj_lift G R B B_ext u_bad hBsub hW.2
      (fun h => hubad (List.mem_cons_of_mem a h))⟩

omit [Fintype V] in
private lemma isRBPart_insert_B (G : SimpleGraph V) (R B : Finset V) (hRB : IsRBPart G R B)
    {v r : V} (hvR : v ∉ R) (hrR : r ∈ R) (hrv : G.Adj r v) :
    IsRBPart G R (insert v B) := by
  refine ⟨Finset.disjoint_insert_right.mpr ⟨hvR, hRB.1⟩, hRB.2.1, ?_⟩
  have hmono : ∀ a b, BipAdj G R B a b → BipAdj G R (insert v B) a b := by
    intro a b hab
    refine ⟨hab.1, ?_⟩
    rcases hab.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, Finset.mem_insert_of_mem h2⟩
    · exact Or.inr ⟨Finset.mem_insert_of_mem h1, h2⟩
  have hrv_bip : BipAdj G R (insert v B) r v := ⟨hrv, Or.inl ⟨hrR, Finset.mem_insert_self v B⟩⟩
  have hto_r : ∀ z ∈ R ∪ insert v B, Relation.ReflTransGen (BipAdj G R (insert v B)) z r := by
    intro z hz
    by_cases hzv : z = v
    · rw [hzv]; exact Relation.ReflTransGen.single (bipAdj_symm G R (insert v B) hrv_bip)
    · have hzRB : z ∈ R ∪ B := by
        rcases Finset.mem_union.mp hz with h1 | h1
        · exact Finset.mem_union_left B h1
        · exact Finset.mem_union_right R (Finset.mem_of_mem_insert_of_ne h1 hzv)
      exact reflTransGen_mono hmono (hRB.2.2 z hzRB r (Finset.mem_union_left B hrR))
  intro a ha b hb
  exact (hto_r a ha).trans
    (reflTransGen_symm (fun p q hpq => bipAdj_symm G R (insert v B) hpq) (hto_r b hb))

omit [Fintype V] in
private lemma isRBPart_insert_R (G : SimpleGraph V) (R B : Finset V) (hRB : IsRBPart G R B)
    {v b : V} (hvB : v ∉ B) (hind : ∀ r ∈ R, ¬ G.Adj r v) (hbB : b ∈ B) (hvb : G.Adj v b) :
    IsRBPart G (insert v R) B := by
  refine ⟨Finset.disjoint_insert_left.mpr ⟨hvB, hRB.1⟩, ?_, ?_⟩
  · intro p hp q hq hadj
    rcases Finset.mem_insert.mp hp with hpv | hpR <;>
      rcases Finset.mem_insert.mp hq with hqv | hqR
    · rw [hpv, hqv] at hadj; exact G.loopless.irrefl v hadj
    · rw [hpv] at hadj; exact hind q hqR ((G.adj_comm v q).mp hadj)
    · rw [hqv] at hadj; exact hind p hpR hadj
    · exact hRB.2.1 p hpR q hqR hadj
  · have hmono : ∀ a c, BipAdj G R B a c → BipAdj G (insert v R) B a c := by
      intro a c hac
      refine ⟨hac.1, ?_⟩
      rcases hac.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨Finset.mem_insert_of_mem h1, h2⟩
      · exact Or.inr ⟨h1, Finset.mem_insert_of_mem h2⟩
    have hvb_bip : BipAdj G (insert v R) B v b :=
      ⟨hvb, Or.inl ⟨Finset.mem_insert_self v R, hbB⟩⟩
    have hto_b : ∀ z ∈ insert v R ∪ B, Relation.ReflTransGen (BipAdj G (insert v R) B) z b := by
      intro z hz
      by_cases hzv : z = v
      · subst hzv; exact Relation.ReflTransGen.single hvb_bip
      · have hzRB : z ∈ R ∪ B := by
          rcases Finset.mem_union.mp hz with h1 | h1
          · exact Finset.mem_union_left B (Finset.mem_of_mem_insert_of_ne h1 hzv)
          · exact Finset.mem_union_right R h1
        exact reflTransGen_mono hmono (hRB.2.2 z hzRB b (Finset.mem_union_right R hbB))
    intro a ha c hc
    exact (hto_b a ha).trans
      (reflTransGen_symm (fun p q hpq => bipAdj_symm G (insert v R) B hpq) (hto_b c hc))

/-- Case 1: Connected graph on `≥ 3` vertices containing a vertex of degree `≤ 1`. -/
private lemma lemma_deg_one (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : IsConnOn G Finset.univ) (hcard : 3 ≤ Fintype.card V)
    (v₀ : V) (hdeg : G.degree v₀ ≤ 1) :
    ∃ w : Sym2 V → ℕ, (∀ e, 1 ≤ w e ∧ w e ≤ 3) ∧ IsVertexColouringWeighting G w := by
  have hS_card : 2 ≤ (Finset.univ.erase v₀).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ]; omega
  obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.erase v₀).card)
  have hreach0 := hconn v₀ (Finset.mem_univ v₀) z₀ (Finset.mem_univ z₀)
  obtain ⟨p0, u₀, hp0, hu0_ne, hadj0⟩ := boundary_edge_of_reflTransGen (T := {v₀}) hreach0
    (Finset.mem_singleton_self v₀) (by simp [Finset.ne_of_mem_erase hz₀])
  rw [Finset.mem_singleton] at hp0; subst hp0
  have hv₀u₀ : G.Adj p0 u₀ := hadj0.2.2
  have hneigh_v0 : G.neighborFinset p0 = {u₀} := by
    have hmem : u₀ ∈ G.neighborFinset p0 := (G.mem_neighborFinset p0 u₀).mpr hv₀u₀
    have hc1 : (G.neighborFinset p0).card ≤ 1 := by
      simpa [SimpleGraph.card_neighborFinset_eq_degree] using hdeg
    have hc_pos : 1 ≤ (G.neighborFinset p0).card := Finset.card_pos.mpr ⟨u₀, hmem⟩
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (by omega : (G.neighborFinset p0).card = 1)
    rw [hw] at hmem ⊢
    rw [Finset.mem_singleton.mp hmem]
  let S := Finset.univ.erase p0
  have hconnS : IsConnOn G S := by
    intro a ha b hb
    obtain ⟨L, hnd, hW, hH, hL⟩ := exists_nodup_walk_of_reflTransGen
      (hconn a (Finset.mem_univ a) b (Finset.mem_univ b))
    have hp0_notL : p0 ∉ L := by
      intro hmem
      obtain ⟨i, hi, hLi⟩ := List.mem_iff_getElem.mp hmem
      have hi_pos : 0 < i := by
        by_contra h0
        have hi0 : i = 0 := by omega
        have hhead : L.head? = some L[0] := by
          rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
        rw [hhead, Option.some.injEq] at hH
        have hli0 : L[i] = L[0] := by congr 1
        have : p0 = a := by rw [← hLi, hli0, hH]
        exact (Finset.mem_erase.mp ha).1 this.symm
      have hi_lt : i + 1 < L.length := by
        by_contra hlast
        have hil : i = L.length - 1 := by omega
        have hgl : L.getLast? = some L[L.length - 1] := by
          rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
        rw [hgl, Option.some.injEq] at hL
        have hlil : L[i] = L[L.length - 1] := by congr 1
        have : p0 = b := by rw [← hLi, hlil, hL]
        exact (Finset.mem_erase.mp hb).1 this.symm
      have h1 : G.Adj p0 L[i - 1] := by
        have hs := isWalk_getElem hW (by omega : (i - 1) + 1 < L.length)
        have heq : i - 1 + 1 = i := by omega
        have hli : L[i - 1 + 1] = p0 := by convert hLi
        rw [hli] at hs; exact (G.adj_comm _ _).mp hs.2.2
      have h2 : G.Adj p0 L[i + 1] := by
        have hs := isWalk_getElem hW hi_lt
        rw [hLi] at hs; exact hs.2.2
      have hm1 : L[i - 1] = u₀ := by
        have : L[i - 1] ∈ G.neighborFinset p0 := (G.mem_neighborFinset p0 _).mpr h1
        rw [hneigh_v0, Finset.mem_singleton] at this; exact this
      have hm2 : L[i + 1] = u₀ := by
        have : L[i + 1] ∈ G.neighborFinset p0 := (G.mem_neighborFinset p0 _).mpr h2
        rw [hneigh_v0, Finset.mem_singleton] at this; exact this
      have hinj := (List.Nodup.getElem_inj_iff hnd).mp (hm1.trans hm2.symm)
      omega
    have hWS : IsWalk (AdjIn G S) L := by
      clear hnd hH hL
      induction L with
      | nil => exact False.elim hW
      | cons x t ih =>
        cases t with
        | nil => trivial
        | cons y t' =>
          have hxp : x ≠ p0 := fun h => hp0_notL (h ▸ List.mem_cons_self)
          have hyp : y ≠ p0 := fun h => hp0_notL (List.mem_cons_of_mem x (h ▸ List.mem_cons_self))
          exact ⟨⟨Finset.mem_erase.mpr ⟨hxp, Finset.mem_univ x⟩,
                  Finset.mem_erase.mpr ⟨hyp, Finset.mem_univ y⟩, hW.1.2.2⟩,
                 ih hW.2 (fun h => hp0_notL (List.mem_cons_of_mem x h))⟩
    exact reflTransGen_of_isWalk hWS hH hL
  have hu₀S : u₀ ∈ S := Finset.mem_erase.mpr ⟨(G.ne_of_adj hv₀u₀).symm, Finset.mem_univ u₀⟩
  obtain ⟨R, B, hcov, hRB, hu₀R_iff⟩ := lemma2_extend G S hconnS [u₀] (by simp) (by simp)
    (fun v hv => by rw [List.mem_singleton.mp hv]; exact hu₀S) trivial
    (fun i j hi hj hgap => by simp at hi hj; omega) true
  have hu₀R : u₀ ∈ R := (hu₀R_iff 0 (by simp)).mpr rfl
  have hp0_notS : p0 ∉ R ∪ B := by rw [hcov]; intro h; exact (Finset.mem_erase.mp h).1 rfl
  have hp0R : p0 ∉ R := fun h => hp0_notS (Finset.mem_union_left B h)
  have hp0B : p0 ∉ B := fun h => hp0_notS (Finset.mem_union_right R h)
  by_cases hevB : Even B.card
  · -- Direct weighting with `mkWeight3` and edge `(p0, u₀)` weighted `2`
    let h : V → ℕ := fun v => 2 * (G.neighborFinset v ∩ R).card
    obtain ⟨w₁, f, hw₁, hf_odd, hf_prop, hf_eq⟩ :=
      lemma3_subset G B h (fun v _ => ⟨(G.neighborFinset v ∩ R).card, by simp only [h]; omega⟩)
    let α : V → ℤ := fun v => if hv : v ∈ B then (hf_eq v hv).choose else 0
    have hα_spec : ∀ v ∈ B, (α v = 1 ∨ α v = -1) ∧
        ((∑ u ∈ G.neighborFinset v ∩ B, w₁ s(v, u) : ℕ) : ℤ) + (h v : ℤ) + α v = (f v : ℤ) := by
      intro v hv; simp only [α, hv, ↓reduceDIte]; exact (hf_eq v hv).choose_spec
    have hfiltB : B.filter (fun v => α v ≠ 0) = B := by
      ext v; simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro hv; rcases (hα_spec v hv).1 with h1 | h1 <;> omega
    have hpar : Even ((∅ : Finset V).card + (B.filter (fun v => α v ≠ 0)).card) := by
      rw [Finset.card_empty, zero_add, hfiltB]; exact hevB
    obtain ⟨δ, hδ_bdd, hδ_sum, hδ_par⟩ := lemma5_bipartite G R B hRB α
      (fun v hv => by rcases (hα_spec v hv).1 with h1 | h1; exact Or.inr (Or.inr h1); exact Or.inl h1)
      ∅ (Finset.empty_subset R) hpar
    let w := mkWeight3 R B p0 w₁ δ (fun _ => 2)
    have hnot_B_p0 : ∀ v ∈ B, ¬ G.Adj v p0 := by
      intro v hv hadj
      have hv_mem : v ∈ G.neighborFinset p0 := (G.mem_neighborFinset p0 v).mpr ((G.adj_comm v p0).mp hadj)
      rw [hneigh_v0, Finset.mem_singleton] at hv_mem
      exact Finset.disjoint_left.mp hRB.1 hu₀R (hv_mem ▸ hv)
    have hwd_B : ∀ v ∈ B, weightedDegree G w v = f v := by
      intro v hv
      rw [mkWeight3_wd_B G R B hRB.1 p0 hcov w₁ δ (fun _ => 2) hv]
      simp only [hnot_B_p0 v hv, ↓reduceIte, add_zero]
      have hZ : (((∑ u ∈ G.neighborFinset v ∩ R, (2 + δ s(v, u)).toNat) +
          ∑ u ∈ G.neighborFinset v ∩ B, w₁ s(v, u) : ℕ) : ℤ) = (f v : ℤ) := by
        rw [Nat.cast_add, sum_toNat_two_add δ hδ_bdd, hδ_sum v hv]
        have heq := (hα_spec v hv).2
        simp only [h, Nat.cast_mul, Nat.cast_ofNat] at heq; omega
      exact Int.ofNat.inj hZ
    have hwd_R : ∀ u ∈ R, Even (weightedDegree G w u) := by
      intro u hu
      rw [mkWeight3_wd_R G R B hRB.1 hRB.2.1 p0 hcov w₁ δ (fun _ => 2) hu]
      have hp := hδ_par u hu
      simp only [Finset.notMem_empty, ↓reduceIte] at hp
      rw [← sum_toNat_two_add_eq δ hδ_bdd] at hp
      by_cases hadj : G.Adj u p0 <;> simp only [hadj, ↓reduceIte] <;> exact Nat.even_iff.mpr (by omega)
    have hNR_p0 : G.neighborFinset p0 ∩ R = {u₀} := by
      rw [hneigh_v0]; ext u; simp [hu₀R]
    have hNB_p0 : G.neighborFinset p0 ∩ B = ∅ := by
      rw [hneigh_v0]; ext u
      have hu₀notB : u₀ ∉ B := Finset.disjoint_left.mp hRB.1 hu₀R
      simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro rfl; exact hu₀notB
    have hwd_p0 : weightedDegree G w p0 = 2 := by
      rw [mkWeight3_wd_v0 G R B hRB.1 p0 hcov w₁ δ (fun _ => 2), hNR_p0, hNB_p0]
      simp
    have hu₀_has_B : (G.neighborFinset u₀ ∩ B).Nonempty := by
      have hScard2 : 2 ≤ S.card := hS_card
      have hne_er : (S.erase u₀).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hu₀S]; omega
      obtain ⟨z, hz⟩ := hne_er
      obtain ⟨q1, q2, hq1, hq2, hadj⟩ := boundary_edge_of_reflTransGen (T := {u₀})
        (hconnS u₀ hu₀S z (Finset.mem_of_mem_erase hz))
        (Finset.mem_singleton_self u₀) (by simp [Finset.ne_of_mem_erase hz])
      rw [Finset.mem_singleton] at hq1; subst hq1
      have hq2B : q2 ∈ B := by
        rcases Finset.mem_union.mp (hcov.symm ▸ hadj.2.1) with hqR | hqB
        · exact absurd hadj.2.2 (hRB.2.1 q1 hu₀R q2 hqR)
        · exact hqB
      exact ⟨q2, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset q1 q2).mpr hadj.2.2, hq2B⟩⟩
    have hwd_u0_ge4 : 4 ≤ weightedDegree G w u₀ := by
      rw [mkWeight3_wd_R G R B hRB.1 hRB.2.1 p0 hcov w₁ δ (fun _ => 2) hu₀R]
      have hadj : G.Adj u₀ p0 := (G.adj_comm p0 u₀).mp hv₀u₀
      simp only [hadj, ↓reduceIte]
      obtain ⟨b₁, hb₁⟩ := hu₀_has_B
      have hsum_pos : 1 ≤ ∑ v ∈ G.neighborFinset u₀ ∩ B, (2 + δ s(u₀, v)).toNat := by
        have hle := Finset.single_le_sum (f := fun v => (2 + δ s(u₀, v)).toNat)
          (fun _ _ => Nat.zero_le _) hb₁
        have hb := hδ_bdd s(u₀, b₁); omega
      have hsum_ev : (∑ v ∈ G.neighborFinset u₀ ∩ B, (2 + δ s(u₀, v)).toNat) % 2 = 0 := by
        have hp := hδ_par u₀ hu₀R
        simp only [Finset.notMem_empty, ↓reduceIte] at hp
        rw [← sum_toNat_two_add_eq δ hδ_bdd] at hp; omega
      omega
    refine ⟨w, mkWeight3_bdd R B p0 w₁ δ (fun _ => 2) hw₁ hδ_bdd (fun _ => by omega),
      proper_of_RB_v0 G R B hRB.2.1 p0 hcov w f hf_odd hf_prop hwd_B hwd_R
        (by rw [hwd_p0]; exact ⟨1, rfl⟩) ?_⟩
    intro u hu; rw [hNR_p0, Finset.mem_singleton] at hu; subst hu; omega
  · -- Odd |B|: `(R, insert p0 B)` is a good R-B-partition covering `univ`
    have hgood : IsGoodRBPart G R (insert p0 B) := by
      refine ⟨isRBPart_insert_B G R B hRB hp0R hu₀R ((G.adj_comm p0 u₀).mp hv₀u₀), ?_⟩
      rw [Finset.card_insert_of_notMem hp0B]
      have hodd := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hevB)
      exact Nat.even_iff.mpr (by omega)
    have hcov' : R ∪ insert p0 B = Finset.univ := by
      rw [Finset.union_insert, hcov, Finset.insert_erase (Finset.mem_univ p0)]
    obtain ⟨w, hw_bdd, hw_prop, _⟩ := lemma7 G R (insert p0 B) hgood hcov'
    exact ⟨w, hw_bdd, hw_prop⟩

/-- Case 2A: Shortest path between `N_S(x)` and `N_S(y)` has length 1 (common neighbor `z₀`). -/
private lemma connected_case2A (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y z₀ : V) (hxy : G.Adj x y)
    (hconnS : IsConnOn G ((Finset.univ.erase x).erase y))
    (hz₀S : z₀ ∈ (Finset.univ.erase x).erase y)
    (hxz₀ : G.Adj x z₀) (hyz₀ : G.Adj y z₀) :
    ∃ w : Sym2 V → ℕ, (∀ e, 1 ≤ w e ∧ w e ≤ 3) ∧ IsVertexColouringWeighting G w := by
  let S := (Finset.univ.erase x).erase y
  have hxy_ne : x ≠ y := G.ne_of_adj hxy
  obtain ⟨R, B, hcov, hRB, hz₀R_iff⟩ := lemma2_extend G S hconnS [z₀] (by simp) (by simp)
    (fun v hv => by rw [List.mem_singleton.mp hv]; exact hz₀S) trivial
    (fun i j hi hj hgap => by simp at hi hj; omega) true
  have hz₀R : z₀ ∈ R := (hz₀R_iff 0 (by simp)).mpr rfl
  have hxnot : x ∉ R ∪ B := by rw [hcov]; intro h; exact (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
  have hynot : y ∉ R ∪ B := by rw [hcov]; intro h; exact (Finset.mem_erase.mp h).1 rfl
  have hxR : x ∉ R := fun h => hxnot (Finset.mem_union_left B h)
  have hxB : x ∉ B := fun h => hxnot (Finset.mem_union_right R h)
  have hyR : y ∉ R := fun h => hynot (Finset.mem_union_left B h)
  have hyB : y ∉ B := fun h => hynot (Finset.mem_union_right R h)
  have hRB_x : IsRBPart G R (insert x B) :=
    isRBPart_insert_B G R B hRB hxR hz₀R ((G.adj_comm x z₀).mp hxz₀)
  by_cases hevB : Even B.card
  · have hRB_xy : IsRBPart G R (insert y (insert x B)) :=
      isRBPart_insert_B G R (insert x B) hRB_x hyR hz₀R ((G.adj_comm y z₀).mp hyz₀)
    have hgood : IsGoodRBPart G R (insert y (insert x B)) := by
      refine ⟨hRB_xy, ?_⟩
      have hynot_xB : y ∉ insert x B := by simp [hxy_ne.symm, hyB]
      rw [Finset.card_insert_of_notMem hynot_xB, Finset.card_insert_of_notMem hxB]
      have h1 := Nat.even_iff.mp hevB; exact Nat.even_iff.mpr (by omega)
    have hcov' : R ∪ insert y (insert x B) = Finset.univ := by
      rw [Finset.union_insert, Finset.union_insert, hcov]
      exact insert_insert_erase_erase x y
    obtain ⟨w, hw_bdd, hw_prop, _⟩ := lemma7 G R (insert y (insert x B)) hgood hcov'
    exact ⟨w, hw_bdd, hw_prop⟩
  · have hgood_x : IsGoodRBPart G R (insert x B) := by
      refine ⟨hRB_x, ?_⟩
      rw [Finset.card_insert_of_notMem hxB]
      have h1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hevB)
      exact Nat.even_iff.mpr (by omega)
    have hcov_y : R ∪ insert x B = Finset.univ.erase y := by
      ext u; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase, Finset.mem_univ, and_true]
      have hu : u ∈ R ∨ u ∈ B ↔ u ≠ y ∧ u ≠ x := by
        have := Finset.ext_iff.mp hcov u; simpa [S, Finset.mem_union, Finset.mem_erase] using this
      by_cases hux : u = x
      · subst hux; simp [hxy_ne]
      · simp only [hux, false_or]; rw [hu]; simp [hux]
    by_cases hdeg2 : 2 ≤ (G.neighborFinset y ∩ R).card
    · have hx_in : x ∈ G.neighborFinset y ∩ insert x B :=
        Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y x).mpr ((G.adj_comm x y).mp hxy),
          Finset.mem_insert_self x B⟩
      exact lemma8 G R (insert x B) y hgood_x hcov_y hdeg2 (Or.inr (Finset.card_pos.mpr ⟨x, hx_in⟩))
    · have hz₀_in : z₀ ∈ G.neighborFinset y ∩ R :=
        Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y z₀).mpr hyz₀, hz₀R⟩
      have hcard1 : (G.neighborFinset y ∩ R).card = 1 := by
        have hpos := Finset.card_pos.mpr ⟨z₀, hz₀_in⟩; omega
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard1
      have hNR : G.neighborFinset y ∩ R = {z₀} := by
        rw [hw] at hz₀_in ⊢; rw [Finset.mem_singleton.mp hz₀_in]
      exact lemma9b G R (insert x B) y z₀ x hgood_x hcov_y hNR
        (Finset.mem_insert_self x B) ((G.adj_comm x y).mp hxy) ((G.adj_comm x z₀).mp hxz₀)

/-- Case 2B: Shortest path `p` between `N_S(x)` and `N_S(y)` has even length `≥ 2` (`ℓ` odd). -/
private lemma connected_case2B (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y : V) (hxy : G.Adj x y)
    (hconnS : IsConnOn G ((Finset.univ.erase x).erase y))
    (p : List V) (hlen_ge2 : 2 ≤ p.length) (hev_len : Even p.length)
    (hnd : p.Nodup) (hW : IsWalk (AdjIn G ((Finset.univ.erase x).erase y)) p)
    (hpS : ∀ v ∈ p, v ∈ (Finset.univ.erase x).erase y)
    (hxp0 : G.Adj x p[0])
    (hypl : G.Adj y p[p.length - 1])
    (hchord : ∀ i j (hi : i < p.length) (hj : j < p.length), i + 2 ≤ j → ¬ G.Adj p[i] p[j])
    (hnoSy : ∀ i (hi : i < p.length), i + 1 < p.length → ¬ G.Adj y p[i]) :
    ∃ w : Sym2 V → ℕ, (∀ e, 1 ≤ w e ∧ w e ≤ 3) ∧ IsVertexColouringWeighting G w := by
  let S := (Finset.univ.erase x).erase y
  have hxy_ne : x ≠ y := G.ne_of_adj hxy
  have hp_ne : p ≠ [] := fun h => by rw [h] at hlen_ge2; simp at hlen_ge2
  obtain ⟨R, B, hcov, hRB, hpR_iff⟩ := lemma2_extend G S hconnS p hp_ne hnd hpS hW hchord true
  have hxnot : x ∉ R ∪ B := by rw [hcov]; intro h; exact (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
  have hynot : y ∉ R ∪ B := by rw [hcov]; intro h; exact (Finset.mem_erase.mp h).1 rfl
  have hxR : x ∉ R := fun h => hxnot (Finset.mem_union_left B h)
  have hxB : x ∉ B := fun h => hxnot (Finset.mem_union_right R h)
  have hyR : y ∉ R := fun h => hynot (Finset.mem_union_left B h)
  have hyB : y ∉ B := fun h => hynot (Finset.mem_union_right R h)
  have hp0R : p[0] ∈ R := (hpR_iff 0 (by omega)).mpr rfl
  have hpl_odd : (p.length - 1) % 2 = 1 := by
    have := Nat.even_iff.mp hev_len; omega
  have hpl_notR : p[p.length - 1] ∉ R := by
    rw [hpR_iff (p.length - 1) (by omega)]; simp [hpl_odd]
  have hplB : p[p.length - 1] ∈ B := by
    have hmem : p[p.length - 1] ∈ R ∪ B := hcov.symm ▸ hpS _ (List.getElem_mem (by omega))
    rcases Finset.mem_union.mp hmem with h1 | h1
    · exact absurd h1 hpl_notR
    · exact h1
  have hRB_x : IsRBPart G R (insert x B) :=
    isRBPart_insert_B G R B hRB hxR hp0R ((G.adj_comm x p[0]).mp hxp0)
  by_cases hevB : Even B.card
  · by_cases hNRy : (G.neighborFinset y ∩ R).Nonempty
    · obtain ⟨ry, hry⟩ := hNRy
      have hryR : ry ∈ R := (Finset.mem_inter.mp hry).2
      have hryy : G.Adj ry y := (G.adj_comm y ry).mp ((G.mem_neighborFinset y ry).mp (Finset.mem_inter.mp hry).1)
      have hRB_xy := isRBPart_insert_B G R (insert x B) hRB_x hyR hryR hryy
      have hgood : IsGoodRBPart G R (insert y (insert x B)) := by
        refine ⟨hRB_xy, ?_⟩
        have hynot_xB : y ∉ insert x B := by simp [hxy_ne.symm, hyB]
        rw [Finset.card_insert_of_notMem hynot_xB, Finset.card_insert_of_notMem hxB]
        have h1 := Nat.even_iff.mp hevB; exact Nat.even_iff.mpr (by omega)
      have hcov' : R ∪ insert y (insert x B) = Finset.univ := by
        rw [Finset.union_insert, Finset.union_insert, hcov]
        exact insert_insert_erase_erase x y
      obtain ⟨w, hw_bdd, hw_prop, _⟩ := lemma7 G R (insert y (insert x B)) hgood hcov'
      exact ⟨w, hw_bdd, hw_prop⟩
    · have hnoRy : G.neighborFinset y ∩ R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hNRy
      have hgoodB : IsGoodRBPart G R B := ⟨hRB, hevB⟩
      by_cases h8b : Even (G.neighborFinset x ∩ R).card ∧ G.neighborFinset x ∩ B = ∅
      · have hdegRx : 2 ≤ (G.neighborFinset x ∩ R).card := by
          have hpos : 1 ≤ (G.neighborFinset x ∩ R).card :=
            Finset.card_pos.mpr ⟨p[0], Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x _).mpr hxp0, hp0R⟩⟩
          have hev := Nat.even_iff.mp h8b.1; omega
        exact lemma8b G R B x y hxy hgoodB hcov hdegRx h8b.1 h8b.2 hnoRy
      · -- Add `y` to `R` and apply Lemma 8 to `v₀ = x`
        have hind_y : ∀ r ∈ R, ¬ G.Adj r y := by
          intro r hr hadj
          have : r ∈ G.neighborFinset y ∩ R :=
            Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y r).mpr ((G.adj_comm r y).mp hadj), hr⟩
          rw [hnoRy] at this; exact Finset.notMem_empty r this
        have hRB_y : IsRBPart G (insert y R) B :=
          isRBPart_insert_R G R B hRB hyB hind_y hplB hypl
        have hcov_x : insert y R ∪ B = Finset.univ.erase x := by
          ext u; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase, Finset.mem_univ, and_true]
          have hu : u ∈ R ∨ u ∈ B ↔ u ≠ y ∧ u ≠ x := by
            have := Finset.ext_iff.mp hcov u; simpa [S, Finset.mem_union, Finset.mem_erase] using this
          by_cases huy : u = y
          · subst huy; simp [hxy_ne.symm]
          · simp only [huy, false_or]; rw [hu]; simp [huy]
        have hNRx_eq : G.neighborFinset x ∩ insert y R = insert y (G.neighborFinset x ∩ R) := by
          ext u; simp only [Finset.mem_inter, Finset.mem_insert, G.mem_neighborFinset]
          by_cases huy : u = y
          · subst huy; simp [hxy]
          · simp [huy]
        have hy_not_NRx : y ∉ G.neighborFinset x ∩ R := fun h => hyR (Finset.mem_inter.mp h).2
        have hcard_NRx : (G.neighborFinset x ∩ insert y R).card = (G.neighborFinset x ∩ R).card + 1 := by
          rw [hNRx_eq, Finset.card_insert_of_notMem hy_not_NRx]
        have hpos_NRx : 1 ≤ (G.neighborFinset x ∩ R).card :=
          Finset.card_pos.mpr ⟨p[0], Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x _).mpr hxp0, hp0R⟩⟩
        have hcond8 : Even (G.neighborFinset x ∩ insert y R).card ∨
            1 ≤ (G.neighborFinset x ∩ B).card := by
          by_cases hevRx : Even (G.neighborFinset x ∩ R).card
          · right
            have hneB : G.neighborFinset x ∩ B ≠ ∅ := fun h => h8b ⟨hevRx, h⟩
            exact Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hneB)
          · left
            rw [hcard_NRx]
            have hodd := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hevRx)
            exact Nat.even_iff.mpr (by omega)
        exact lemma8 G (insert y R) B x ⟨hRB_y, hevB⟩ hcov_x (by omega) hcond8
  · -- Odd |B|: `(R, insert x B)` is a good R-B-partition on `univ.erase y`
    have hgood_x : IsGoodRBPart G R (insert x B) := by
      refine ⟨hRB_x, ?_⟩
      rw [Finset.card_insert_of_notMem hxB]
      have h1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hevB)
      exact Nat.even_iff.mpr (by omega)
    have hcov_y : R ∪ insert x B = Finset.univ.erase y := by
      ext u; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase, Finset.mem_univ, and_true]
      have hu : u ∈ R ∨ u ∈ B ↔ u ≠ y ∧ u ≠ x := by
        have := Finset.ext_iff.mp hcov u; simpa [S, Finset.mem_union, Finset.mem_erase] using this
      by_cases hux : u = x
      · subst hux; simp [hxy_ne]
      · simp only [hux, false_or]; rw [hu]; simp [hux]
    by_cases hNR0 : G.neighborFinset y ∩ R = ∅
    · have hind_y : ∀ r ∈ R, ¬ G.Adj r y := by
        intro r hr hadj
        have : r ∈ G.neighborFinset y ∩ R :=
          Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y r).mpr ((G.adj_comm r y).mp hadj), hr⟩
        rw [hNR0] at this; exact Finset.notMem_empty r this
      have hy_not_xB : y ∉ insert x B := by simp [hxy_ne.symm, hyB]
      have hRB_full : IsRBPart G (insert y R) (insert x B) :=
        isRBPart_insert_R G R (insert x B) hRB_x hy_not_xB hind_y
          (Finset.mem_insert_self x B) ((G.adj_comm x y).mp hxy)
      have hcov_full : insert y R ∪ insert x B = Finset.univ := by
        rw [Finset.insert_union, hcov_y, Finset.insert_erase (Finset.mem_univ y)]
      obtain ⟨w, hw_bdd, hw_prop, _⟩ := lemma7 G (insert y R) (insert x B) ⟨hRB_full, hgood_x.2⟩ hcov_full
      exact ⟨w, hw_bdd, hw_prop⟩
    · by_cases hdeg2 : 2 ≤ (G.neighborFinset y ∩ R).card
      · have hx_in : x ∈ G.neighborFinset y ∩ insert x B :=
          Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y x).mpr ((G.adj_comm x y).mp hxy),
            Finset.mem_insert_self x B⟩
        exact lemma8 G R (insert x B) y hgood_x hcov_y hdeg2 (Or.inr (Finset.card_pos.mpr ⟨x, hx_in⟩))
      · have hcard1 : (G.neighborFinset y ∩ R).card = 1 := by
          have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hNR0); omega
        obtain ⟨u₀, hNR⟩ := Finset.card_eq_one.mp hcard1
        have hu₀_mem : u₀ ∈ G.neighborFinset y ∩ R := hNR ▸ Finset.mem_singleton_self u₀
        have hu₀R : u₀ ∈ R := (Finset.mem_inter.mp hu₀_mem).2
        have hyu₀ : G.Adj y u₀ := (G.mem_neighborFinset y u₀).mp (Finset.mem_inter.mp hu₀_mem).1
        have hu₀_notp : u₀ ∉ p := by
          intro hm
          obtain ⟨i, hi, hpi⟩ := List.mem_iff_getElem.mp hm
          by_cases hlt : i + 1 < p.length
          · exact hnoSy i hi hlt (hpi.symm ▸ hyu₀)
          · have hil : i = p.length - 1 := by omega
            have h1 : p[p.length - 1] = u₀ := by
              have : p[p.length - 1] = p[i] := by congr 1; omega
              exact this.trans hpi
            exact hpl_notR (h1.symm ▸ hu₀R)
        have hxp_nd : (x :: p).Nodup := by
          rw [List.nodup_cons]
          refine ⟨fun hm => ?_, hnd⟩
          have hxS := hpS x hm
          exact (Finset.mem_erase.mp (Finset.mem_erase.mp hxS).2).1 rfl
        have hpRB : ∀ i (hi : i < p.length), p[i] ∈ R ∪ B := by
          intro i hi
          have hmemS : p[i] ∈ S := hpS p[i] (List.getElem_mem hi)
          rw [← hcov] at hmemS; exact hmemS
        have hp_bip : IsWalk (BipAdj G (R.erase u₀) (insert x B)) p := by
          have hstep : ∀ k (hk : k + 1 < p.length),
              BipAdj G (R.erase u₀) (insert x B) p[k] p[k + 1] := by
            intro k hk
            have hadj := (isWalk_getElem hW hk).2.2
            refine ⟨hadj, ?_⟩
            have hne1 : p[k] ≠ u₀ := fun h => hu₀_notp (h ▸ List.getElem_mem (by omega))
            have hne2 : p[k + 1] ≠ u₀ := fun h => hu₀_notp (h ▸ List.getElem_mem hk)
            by_cases hk0 : k % 2 = 0
            · have hkR : p[k] ∈ R := (hpR_iff k (by omega)).mpr (by simp [hk0])
              have hk1_notR : p[k + 1] ∉ R := by
                rw [hpR_iff (k + 1) hk]
                have hmod : (k + 1) % 2 = 1 := by omega
                simp [hmod]
              have hk1B : p[k + 1] ∈ B := by
                rcases Finset.mem_union.mp (hpRB (k + 1) hk) with h | h
                · exact absurd h hk1_notR
                · exact h
              exact Or.inl ⟨Finset.mem_erase.mpr ⟨hne1, hkR⟩, Finset.mem_insert_of_mem hk1B⟩
            · have hk_notR : p[k] ∉ R := by rw [hpR_iff k (by omega)]; simp [hk0]
              have hkB : p[k] ∈ B := by
                rcases Finset.mem_union.mp (hpRB k (by omega)) with h | h
                · exact absurd h hk_notR
                · exact h
              have hk1R : p[k + 1] ∈ R := (hpR_iff (k + 1) hk).mpr (by
                have hmod : (k + 1) % 2 = 0 := by omega
                simp [hmod])
              exact Or.inr ⟨Finset.mem_insert_of_mem hkB, Finset.mem_erase.mpr ⟨hne2, hk1R⟩⟩
          have hfrom : ∀ k (hk : k < p.length),
              IsWalk (BipAdj G (R.erase u₀) (insert x B)) (p.drop k) := by
            intro k
            induction hk_rem : p.length - k generalizing k with
            | zero => intro hk; omega
            | succ m ih =>
              intro hk
              cases m with
              | zero =>
                have hk1 : k = p.length - 1 := by omega
                have hlen1 : (p.drop k).length = 1 := by rw [List.length_drop]; omega
                obtain ⟨z, hz⟩ := List.length_eq_one_iff.mp hlen1
                rw [hz]; trivial
              | succ m' =>
                have hk1 : k + 1 < p.length := by omega
                have hih := ih (k + 1) (by omega) hk1
                have hd1 : p.drop k = p[k] :: p.drop (k + 1) := List.drop_eq_getElem_cons hk
                have hd2 : p.drop (k + 1) = p[k + 1] :: p.drop (k + 2) := List.drop_eq_getElem_cons hk1
                rw [hd1, hd2]
                exact ⟨hstep k hk1, hd2 ▸ hih⟩
          simpa using hfrom 0 (by omega)
        have hxp_bip : IsWalk (BipAdj G (R.erase u₀) (insert x B)) (x :: p) := by
          cases hp_eq : p with
          | nil => exact absurd hp_eq hp_ne
          | cons z0 t =>
            have hz0_eq : z0 = p[0] := by simp [hp_eq]
            have hz0_ne : z0 ≠ u₀ := fun h => hu₀_notp (hp_eq ▸ h ▸ List.mem_cons_self)
            have hstep0 : BipAdj G (R.erase u₀) (insert x B) x z0 :=
              ⟨hz0_eq ▸ hxp0, Or.inr ⟨Finset.mem_insert_self x B,
                Finset.mem_erase.mpr ⟨hz0_ne, hz0_eq ▸ hp0R⟩⟩⟩
            exact ⟨hstep0, hp_eq ▸ hp_bip⟩
        have hxp_last : (x :: p).getLast? = some p[p.length - 1] := by
          rw [getLast?_cons_of_ne_nil x hp_ne, List.getLast?_eq_getElem?,
            List.getElem?_eq_getElem (by omega)]
        have hx_ne_pl : x ≠ p[p.length - 1] := fun h =>
          hxB (h ▸ hplB)
        exact lemma9 G R (insert x B) y u₀ x p[p.length - 1] hgood_x hcov_y hNR
          (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y x).mpr ((G.adj_comm x y).mp hxy),
            Finset.mem_insert_self x B⟩)
          (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y _).mpr hypl, Finset.mem_insert_of_mem hplB⟩)
          hx_ne_pl (x :: p) hxp_nd hxp_bip rfl hxp_last

/-- Case 2C (even `|B|`): handles the subcase of odd-length `p` (`≥ 3`) when the `startInR = false`
R-B-partition `(R, B)` of `S` has even `|B|`. -/
private lemma connected_case2C_even (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y : V) (hxy : G.Adj x y)
    (hconnS : IsConnOn G ((Finset.univ.erase x).erase y))
    (p : List V) (hlen_ge3 : 3 ≤ p.length) (hodd_len : Odd p.length)
    (hnd : p.Nodup) (hW : IsWalk (AdjIn G ((Finset.univ.erase x).erase y)) p)
    (hpS : ∀ v ∈ p, v ∈ (Finset.univ.erase x).erase y)
    (hxp0 : G.Adj x p[0]) (hypl : G.Adj y p[p.length - 1])
    (hchord : ∀ i j (hi : i < p.length) (hj : j < p.length), i + 2 ≤ j → ¬ G.Adj p[i] p[j])
    (R B : Finset V) (hcov : R ∪ B = (Finset.univ.erase x).erase y) (hRB : IsRBPart G R B)
    (hevB : Even B.card) (hp0B : p[0] ∈ B) (hplB : p[p.length - 1] ∈ B) :
    ∃ w : Sym2 V → ℕ, (∀ e, 1 ≤ w e ∧ w e ≤ 3) ∧ IsVertexColouringWeighting G w := by
  let S := (Finset.univ.erase x).erase y
  have hxy_ne : x ≠ y := G.ne_of_adj hxy
  have hp_ne : p ≠ [] := fun h => by rw [h] at hlen_ge3; simp at hlen_ge3
  have hxnot : x ∉ R ∪ B := by rw [hcov]; intro h; exact (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
  have hynot : y ∉ R ∪ B := by rw [hcov]; intro h; exact (Finset.mem_erase.mp h).1 rfl
  have hxR : x ∉ R := fun h => hxnot (Finset.mem_union_left B h)
  have hxB : x ∉ B := fun h => hxnot (Finset.mem_union_right R h)
  have hyR : y ∉ R := fun h => hynot (Finset.mem_union_left B h)
  have hyB : y ∉ B := fun h => hynot (Finset.mem_union_right R h)
  have hpl_ev : (p.length - 1) % 2 = 0 := by have := Nat.odd_iff.mp hodd_len; omega
  have hp0_ne_pl : p[0] ≠ p[p.length - 1] := fun h => by
    have := (List.Nodup.getElem_inj_iff hnd).mp h; omega
  have hcov_erase : ∀ a b : V, (a = x ∧ b = y) ∨ (a = y ∧ b = x) →
      insert a R ∪ B = Finset.univ.erase b := by
    intro a b hab
    have hab_ne : a ≠ b := by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hxy_ne; exact hxy_ne.symm
    have hcov_ab : ∀ u : V, u ∈ R ∨ u ∈ B ↔ u ≠ b ∧ u ≠ a := by
      intro u
      have := Finset.ext_iff.mp hcov u
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simpa [Finset.mem_union, Finset.mem_erase] using this
      · simpa [Finset.mem_union, Finset.mem_erase, and_comm] using this
    ext u; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase, Finset.mem_univ, and_true]
    by_cases hua : u = a
    · rw [hua]; simp [hab_ne]
    · simp only [hua, false_or]; rw [hcov_ab u]; simp [hua]
  have hcase_one_zero : ∀ (a b za zb : V),
      (a = x ∧ b = y) ∨ (a = y ∧ b = x) →
      G.Adj a b → b ∉ R → b ∉ B →
      za ∈ B → G.Adj a za → zb ∈ B → G.Adj b zb →
      (G.neighborFinset a ∩ R).Nonempty → G.neighborFinset b ∩ R = ∅ →
      ∃ w : Sym2 V → ℕ, (∀ e, 1 ≤ w e ∧ w e ≤ 3) ∧ IsVertexColouringWeighting G w := by
    intro a b za zb hab hAB hbR hbB hzaB haza hzbB hbz hNRa hNRb0
    have hab_swap : (b = x ∧ a = y) ∨ (b = y ∧ a = x) := by
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl⟩
    have hind_b : ∀ r ∈ R, ¬ G.Adj r b := by
      intro r hr hadj
      have : r ∈ G.neighborFinset b ∩ R :=
        Finset.mem_inter.mpr ⟨(G.mem_neighborFinset b r).mpr ((G.adj_comm r b).mp hadj), hr⟩
      rw [hNRb0] at this; exact Finset.notMem_empty r this
    have hRB_b : IsRBPart G (insert b R) B := isRBPart_insert_R G R B hRB hbB hind_b hzbB hbz
    have hcov_a : insert b R ∪ B = Finset.univ.erase a := hcov_erase b a hab_swap
    have hNRa_eq : G.neighborFinset a ∩ insert b R = insert b (G.neighborFinset a ∩ R) := by
      ext u; simp only [Finset.mem_inter, Finset.mem_insert, G.mem_neighborFinset]
      by_cases hub : u = b
      · rw [hub]; simp [hAB]
      · simp [hub]
    have hb_not : b ∉ G.neighborFinset a ∩ R := fun h => hbR (Finset.mem_inter.mp h).2
    have hdeg2 : 2 ≤ (G.neighborFinset a ∩ insert b R).card := by
      rw [hNRa_eq, Finset.card_insert_of_notMem hb_not]
      have := Finset.card_pos.mpr hNRa; omega
    have hza_in : za ∈ G.neighborFinset a ∩ B :=
      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a za).mpr haza, hzaB⟩
    exact lemma8 G (insert b R) B a ⟨hRB_b, hevB⟩ hcov_a hdeg2
      (Or.inr (Finset.card_pos.mpr ⟨za, hza_in⟩))
  have hcase_both_zero_degB2 : ∀ (a b za : V),
      (a = x ∧ b = y) ∨ (a = y ∧ b = x) →
      G.Adj a b → a ∉ R → a ∉ B →
      za ∈ B → G.Adj a za →
      G.neighborFinset a ∩ R = ∅ → G.neighborFinset b ∩ R = ∅ →
      2 ≤ (G.neighborFinset b ∩ B).card →
      ∃ w : Sym2 V → ℕ, (∀ e, 1 ≤ w e ∧ w e ≤ 3) ∧ IsVertexColouringWeighting G w := by
    intro a b za hab hAB haR haB hzaB haza hNRa0 hNRb0 hdegBb
    have hind_a : ∀ r ∈ R, ¬ G.Adj r a := by
      intro r hr hadj
      have : r ∈ G.neighborFinset a ∩ R :=
        Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a r).mpr ((G.adj_comm r a).mp hadj), hr⟩
      rw [hNRa0] at this; exact Finset.notMem_empty r this
    have hRB_a : IsRBPart G (insert a R) B := isRBPart_insert_R G R B hRB haB hind_a hzaB haza
    have hcov_b : insert a R ∪ B = Finset.univ.erase b := hcov_erase a b hab
    have hNRb : G.neighborFinset b ∩ insert a R = {a} := by
      ext u; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, G.mem_neighborFinset]
      by_cases hua : u = a
      · rw [hua]; simp [(G.adj_comm a b).mp hAB]
      · simp only [hua, false_or, iff_false, not_and]
        intro hadj huR
        have : u ∈ G.neighborFinset b ∩ R :=
          Finset.mem_inter.mpr ⟨(G.mem_neighborFinset b u).mpr hadj, huR⟩
        rw [hNRb0] at this; exact Finset.notMem_empty u this
    obtain ⟨w₀, hw₀, w_k, hwk, hwne⟩ := Finset.one_lt_card.mp (by omega : 1 < (G.neighborFinset b ∩ B).card)
    have herase_eq : (insert a R).erase a = R := Finset.erase_insert haR
    have hreach := hRB.2.2 w₀ (Finset.mem_union_right R (Finset.mem_inter.mp hw₀).2)
      w_k (Finset.mem_union_right R (Finset.mem_inter.mp hwk).2)
    obtain ⟨L, hndL, hWL, hHL, hLL⟩ := exists_nodup_walk_of_reflTransGen hreach
    rw [← herase_eq] at hWL
    exact lemma9 G (insert a R) B b a w₀ w_k ⟨hRB_a, hevB⟩ hcov_b hNRb hw₀ hwk hwne L hndL hWL hHL hLL
  by_cases hNRx : (G.neighborFinset x ∩ R).Nonempty
  · by_cases hNRy : (G.neighborFinset y ∩ R).Nonempty
    · obtain ⟨rx, hrx⟩ := hNRx
      obtain ⟨ry, hry⟩ := hNRy
      have hRB_x := isRBPart_insert_B G R B hRB hxR (Finset.mem_inter.mp hrx).2
        ((G.adj_comm x rx).mp ((G.mem_neighborFinset x rx).mp (Finset.mem_inter.mp hrx).1))
      have hRB_xy := isRBPart_insert_B G R (insert x B) hRB_x hyR (Finset.mem_inter.mp hry).2
        ((G.adj_comm y ry).mp ((G.mem_neighborFinset y ry).mp (Finset.mem_inter.mp hry).1))
      have hgood : IsGoodRBPart G R (insert y (insert x B)) := by
        refine ⟨hRB_xy, ?_⟩
        have hynot_xB : y ∉ insert x B := by simp [hxy_ne.symm, hyB]
        rw [Finset.card_insert_of_notMem hynot_xB, Finset.card_insert_of_notMem hxB]
        have h1 := Nat.even_iff.mp hevB; exact Nat.even_iff.mpr (by omega)
      have hcov' : R ∪ insert y (insert x B) = Finset.univ := by
        rw [Finset.union_insert, Finset.union_insert, hcov]
        exact insert_insert_erase_erase x y
      obtain ⟨w, hw_bdd, hw_prop, _⟩ := lemma7 G R (insert y (insert x B)) hgood hcov'
      exact ⟨w, hw_bdd, hw_prop⟩
    · exact hcase_one_zero x y p[0] p[p.length - 1] (Or.inl ⟨rfl, rfl⟩) hxy hyR hyB
        hp0B hxp0 hplB hypl hNRx (Finset.not_nonempty_iff_eq_empty.mp hNRy)
  · have hNRx0 : G.neighborFinset x ∩ R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hNRx
    by_cases hNRy : (G.neighborFinset y ∩ R).Nonempty
    · exact hcase_one_zero y x p[p.length - 1] p[0] (Or.inr ⟨rfl, rfl⟩) ((G.adj_comm x y).mp hxy)
        hxR hxB hplB hypl hp0B hxp0 hNRy hNRx0
    · have hNRy0 : G.neighborFinset y ∩ R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hNRy
      by_cases hdegBy : 2 ≤ (G.neighborFinset y ∩ B).card
      · exact hcase_both_zero_degB2 x y p[0] (Or.inl ⟨rfl, rfl⟩) hxy hxR hxB hp0B hxp0 hNRx0 hNRy0 hdegBy
      · by_cases hdegBx : 2 ≤ (G.neighborFinset x ∩ B).card
        · exact hcase_both_zero_degB2 y x p[p.length - 1] (Or.inr ⟨rfl, rfl⟩) ((G.adj_comm x y).mp hxy)
            hyR hyB hplB hypl hNRy0 hNRx0 hdegBx
        · -- `N_S(x) = {p[0]}` and `N_S(y) = {p[ℓ]}`: re-partition `S` with `startInR = true`
          have hp0_in : p[0] ∈ G.neighborFinset x ∩ B :=
            Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x _).mpr hxp0, hp0B⟩
          have hpl_in : p[p.length - 1] ∈ G.neighborFinset y ∩ B :=
            Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y _).mpr hypl, hplB⟩
          have hNBx_sing : G.neighborFinset x ∩ B = {p[0]} := by
            have hc1 : (G.neighborFinset x ∩ B).card = 1 := by
              have := Finset.card_pos.mpr ⟨p[0], hp0_in⟩; omega
            obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hc1
            rw [hw] at hp0_in ⊢; rw [Finset.mem_singleton.mp hp0_in]
          have hNBy_sing : G.neighborFinset y ∩ B = {p[p.length - 1]} := by
            have hc1 : (G.neighborFinset y ∩ B).card = 1 := by
              have := Finset.card_pos.mpr ⟨p[p.length - 1], hpl_in⟩; omega
            obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hc1
            rw [hw] at hpl_in ⊢; rw [Finset.mem_singleton.mp hpl_in]
          have hNSx : G.neighborFinset x ∩ S = {p[0]} := by
            change G.neighborFinset x ∩ ((Finset.univ.erase x).erase y) = _
            rw [← hcov, Finset.inter_union_distrib_left, hNRx0, hNBx_sing, Finset.empty_union]
          have hNSy : G.neighborFinset y ∩ S = {p[p.length - 1]} := by
            change G.neighborFinset y ∩ ((Finset.univ.erase x).erase y) = _
            rw [← hcov, Finset.inter_union_distrib_left, hNRy0, hNBy_sing, Finset.empty_union]
          obtain ⟨R', B', hcov', hRB', hpR'_iff⟩ := lemma2_extend G S hconnS p hp_ne hnd hpS hW hchord true
          have hp0R' : p[0] ∈ R' := (hpR'_iff 0 (by omega)).mpr rfl
          have hplR' : p[p.length - 1] ∈ R' := (hpR'_iff (p.length - 1) (by omega)).mpr (by simp [hpl_ev])
          have hxnot' : x ∉ R' ∪ B' := by rw [hcov']; intro h; exact (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
          have hynot' : y ∉ R' ∪ B' := by rw [hcov']; intro h; exact (Finset.mem_erase.mp h).1 rfl
          have hxR' : x ∉ R' := fun h => hxnot' (Finset.mem_union_left B' h)
          have hxB' : x ∉ B' := fun h => hxnot' (Finset.mem_union_right R' h)
          have hyR' : y ∉ R' := fun h => hynot' (Finset.mem_union_left B' h)
          have hyB' : y ∉ B' := fun h => hynot' (Finset.mem_union_right R' h)
          by_cases hevB' : Even B'.card
          · have hRB'_x := isRBPart_insert_B G R' B' hRB' hxR' hp0R' ((G.adj_comm x _).mp hxp0)
            have hRB'_xy := isRBPart_insert_B G R' (insert x B') hRB'_x hyR' hplR' ((G.adj_comm y _).mp hypl)
            have hgood' : IsGoodRBPart G R' (insert y (insert x B')) := by
              refine ⟨hRB'_xy, ?_⟩
              have hynot_xB' : y ∉ insert x B' := by simp [hxy_ne.symm, hyB']
              rw [Finset.card_insert_of_notMem hynot_xB', Finset.card_insert_of_notMem hxB']
              have h1 := Nat.even_iff.mp hevB'; exact Nat.even_iff.mpr (by omega)
            have hcov_full : R' ∪ insert y (insert x B') = Finset.univ := by
              rw [Finset.union_insert, Finset.union_insert, hcov']
              exact insert_insert_erase_erase x y
            obtain ⟨w, hw_bdd, hw_prop, _⟩ := lemma7 G R' (insert y (insert x B')) hgood' hcov_full
            exact ⟨w, hw_bdd, hw_prop⟩
          · have hNRx' : G.neighborFinset x ∩ R' = {p[0]} := by
              have hsub : R' ⊆ S := hcov' ▸ Finset.subset_union_left
              ext u; simp only [Finset.mem_inter, Finset.mem_singleton]
              constructor
              · intro ⟨hu1, hu2⟩
                have : u ∈ G.neighborFinset x ∩ S := Finset.mem_inter.mpr ⟨hu1, hsub hu2⟩
                rw [hNSx, Finset.mem_singleton] at this; exact this
              · rintro rfl; exact ⟨(G.mem_neighborFinset x _).mpr hxp0, hp0R'⟩
            have hNRy' : G.neighborFinset y ∩ R' = {p[p.length - 1]} := by
              have hsub : R' ⊆ S := hcov' ▸ Finset.subset_union_left
              ext u; simp only [Finset.mem_inter, Finset.mem_singleton]
              constructor
              · intro ⟨hu1, hu2⟩
                have : u ∈ G.neighborFinset y ∩ S := Finset.mem_inter.mpr ⟨hu1, hsub hu2⟩
                rw [hNSy, Finset.mem_singleton] at this; exact this
              · rintro rfl; exact ⟨(G.mem_neighborFinset y _).mpr hypl, hplR'⟩
            have hNBx' : G.neighborFinset x ∩ B' = ∅ := by
              have hsub : B' ⊆ S := hcov' ▸ Finset.subset_union_right
              ext u; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
              intro hu1 hu2
              have : u ∈ G.neighborFinset x ∩ S := Finset.mem_inter.mpr ⟨hu1, hsub hu2⟩
              rw [hNSx, Finset.mem_singleton] at this
              exact Finset.disjoint_left.mp hRB'.1 hp0R' (this ▸ hu2)
            have hNBy' : G.neighborFinset y ∩ B' = ∅ := by
              have hsub : B' ⊆ S := hcov' ▸ Finset.subset_union_right
              ext u; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
              intro hu1 hu2
              have : u ∈ G.neighborFinset y ∩ S := Finset.mem_inter.mpr ⟨hu1, hsub hu2⟩
              rw [hNSy, Finset.mem_singleton] at this
              exact Finset.disjoint_left.mp hRB'.1 hplR' (this ▸ hu2)
            exact lemma_two_edge_handle G R' B' x y p[0] p[p.length - 1] hRB'
              (Nat.not_even_iff_odd.mp hevB') hcov' hxy hNRx' hNRy' hp0_ne_pl hNBx' hNBy'

/-- Case 2C (odd `|B|`): handles the subcase of odd-length `p` (`≥ 3`) when the `startInR = false`
R-B-partition `(R, B)` of `S` has odd `|B|`. -/
private lemma connected_case2C_odd (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y : V) (hxy : G.Adj x y)
    (p : List V) (hlen_ge3 : 3 ≤ p.length)
    (hW : IsWalk (AdjIn G ((Finset.univ.erase x).erase y)) p)
    (hpS : ∀ v ∈ p, v ∈ (Finset.univ.erase x).erase y)
    (hxp0 : G.Adj x p[0]) (hypl : G.Adj y p[p.length - 1])
    (hnoSx : ∀ i (hi : i < p.length), 0 < i → ¬ G.Adj x p[i])
    (hnoSy : ∀ i (hi : i < p.length), i + 1 < p.length → ¬ G.Adj y p[i])
    (R B : Finset V) (hcov : R ∪ B = (Finset.univ.erase x).erase y) (hRB : IsRBPart G R B)
    (hoddB : Odd B.card)
    (hpR_iff : ∀ i (hi : i < p.length), p[i] ∈ R ↔ decide (i % 2 = 0) = false)
    (hp0B : p[0] ∈ B) (hplB : p[p.length - 1] ∈ B) :
    ∃ w : Sym2 V → ℕ, (∀ e, 1 ≤ w e ∧ w e ≤ 3) ∧ IsVertexColouringWeighting G w := by
  have hxy_ne : x ≠ y := G.ne_of_adj hxy
  have hxnot : x ∉ R ∪ B := by rw [hcov]; intro h; exact (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
  have hynot : y ∉ R ∪ B := by rw [hcov]; intro h; exact (Finset.mem_erase.mp h).1 rfl
  have hxR : x ∉ R := fun h => hxnot (Finset.mem_union_left B h)
  have hxB : x ∉ B := fun h => hxnot (Finset.mem_union_right R h)
  have hyR : y ∉ R := fun h => hynot (Finset.mem_union_left B h)
  have hyB : y ∉ B := fun h => hynot (Finset.mem_union_right R h)
  have hp0_notR : p[0] ∉ R := Finset.disjoint_right.mp hRB.1 hp0B
  have hpl_notR : p[p.length - 1] ∉ R := Finset.disjoint_right.mp hRB.1 hplB
  have hpRB : ∀ i (hi : i < p.length), p[i] ∈ R ∪ B := by
    intro i hi; rw [hcov]; exact hpS p[i] (List.getElem_mem hi)
  have hcov_erase : ∀ a b : V, (a = x ∧ b = y) ∨ (a = y ∧ b = x) →
      (insert a R ∪ B = Finset.univ.erase b) ∧ (R ∪ insert a B = Finset.univ.erase b) := by
    intro a b hab
    have hab_ne : a ≠ b := by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hxy_ne; exact hxy_ne.symm
    have hcov_ab : ∀ u : V, u ∈ R ∨ u ∈ B ↔ u ≠ b ∧ u ≠ a := by
      intro u
      have := Finset.ext_iff.mp hcov u
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simpa [Finset.mem_union, Finset.mem_erase] using this
      · simpa [Finset.mem_union, Finset.mem_erase, and_comm] using this
    constructor
    · ext u; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase, Finset.mem_univ, and_true]
      by_cases hua : u = a
      · rw [hua]; simp [hab_ne]
      · simp only [hua, false_or]; rw [hcov_ab u]; simp [hua]
    · ext u; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase, Finset.mem_univ, and_true]
      by_cases hua : u = a
      · rw [hua]; simp [hab_ne]
      · simp only [hua, false_or]; rw [hcov_ab u]; simp [hua]
  have hcase_odd_zero : ∀ (a b za : V),
      (a = x ∧ b = y) ∨ (a = y ∧ b = x) →
      G.Adj a b → a ∉ B → b ∉ R → b ∉ B →
      za ∈ B → G.Adj a za → G.neighborFinset a ∩ R = ∅ →
      ∃ w : Sym2 V → ℕ, (∀ e, 1 ≤ w e ∧ w e ≤ 3) ∧ IsVertexColouringWeighting G w := by
    intro a b za hab hAB haB hbR hbB hzaB haza hNRa0
    have hab_ne : a ≠ b := G.ne_of_adj hAB
    have hind_a : ∀ r ∈ R, ¬ G.Adj r a := by
      intro r hr hadj
      have : r ∈ G.neighborFinset a ∩ R :=
        Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a r).mpr ((G.adj_comm r a).mp hadj), hr⟩
      rw [hNRa0] at this; exact Finset.notMem_empty r this
    have hRB_a := isRBPart_insert_R G R B hRB haB hind_a hzaB haza
    have hb_not_aR : b ∉ insert a R := by simp [hab_ne.symm, hbR]
    have hRB_ab := isRBPart_insert_B G (insert a R) B hRB_a hb_not_aR
      (Finset.mem_insert_self a R) hAB
    have hgood : IsGoodRBPart G (insert a R) (insert b B) := by
      refine ⟨hRB_ab, ?_⟩
      rw [Finset.card_insert_of_notMem hbB]
      have h1 := Nat.odd_iff.mp hoddB; exact Nat.even_iff.mpr (by omega)
    have hcov' : insert a R ∪ insert b B = Finset.univ := by
      rw [Finset.union_insert, (hcov_erase a b hab).1, Finset.insert_erase (Finset.mem_univ b)]
    obtain ⟨w, hw_bdd, hw_prop, _⟩ := lemma7 G (insert a R) (insert b B) hgood hcov'
    exact ⟨w, hw_bdd, hw_prop⟩
  have hcase_odd_deg2 : ∀ (a b : V),
      (a = x ∧ b = y) ∨ (a = y ∧ b = x) →
      G.Adj a b → a ∉ R → a ∉ B →
      (G.neighborFinset a ∩ R).Nonempty → 2 ≤ (G.neighborFinset b ∩ R).card →
      ∃ w : Sym2 V → ℕ, (∀ e, 1 ≤ w e ∧ w e ≤ 3) ∧ IsVertexColouringWeighting G w := by
    intro a b hab hAB haR haB hNRa hdeg2
    obtain ⟨ra, hra⟩ := hNRa
    have hRB_a := isRBPart_insert_B G R B hRB haR (Finset.mem_inter.mp hra).2
      ((G.adj_comm a ra).mp ((G.mem_neighborFinset a ra).mp (Finset.mem_inter.mp hra).1))
    have hgood_a : IsGoodRBPart G R (insert a B) := by
      refine ⟨hRB_a, ?_⟩
      rw [Finset.card_insert_of_notMem haB]
      have h1 := Nat.odd_iff.mp hoddB; exact Nat.even_iff.mpr (by omega)
    have hcov_b : R ∪ insert a B = Finset.univ.erase b := (hcov_erase a b hab).2
    have ha_in : a ∈ G.neighborFinset b ∩ insert a B :=
      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset b a).mpr ((G.adj_comm a b).mp hAB),
        Finset.mem_insert_self a B⟩
    exact lemma8 G R (insert a B) b hgood_a hcov_b hdeg2 (Or.inr (Finset.card_pos.mpr ⟨a, ha_in⟩))
  by_cases hNRx0 : G.neighborFinset x ∩ R = ∅
  · exact hcase_odd_zero x y p[0] (Or.inl ⟨rfl, rfl⟩) hxy hxB hyR hyB hp0B hxp0 hNRx0
  · by_cases hNRy0 : G.neighborFinset y ∩ R = ∅
    · exact hcase_odd_zero y x p[p.length - 1] (Or.inr ⟨rfl, rfl⟩) ((G.adj_comm x y).mp hxy)
        hyB hxR hxB hplB hypl hNRy0
    · have hNRx_ne : (G.neighborFinset x ∩ R).Nonempty := Finset.nonempty_iff_ne_empty.mpr hNRx0
      have hNRy_ne : (G.neighborFinset y ∩ R).Nonempty := Finset.nonempty_iff_ne_empty.mpr hNRy0
      by_cases hdeg2y : 2 ≤ (G.neighborFinset y ∩ R).card
      · exact hcase_odd_deg2 x y (Or.inl ⟨rfl, rfl⟩) hxy hxR hxB hNRx_ne hdeg2y
      · by_cases hdeg2x : 2 ≤ (G.neighborFinset x ∩ R).card
        · exact hcase_odd_deg2 y x (Or.inr ⟨rfl, rfl⟩) ((G.adj_comm x y).mp hxy) hyR hyB hNRy_ne hdeg2x
        · have hc1x : (G.neighborFinset x ∩ R).card = 1 := by
            have := Finset.card_pos.mpr hNRx_ne; omega
          have hc1y : (G.neighborFinset y ∩ R).card = 1 := by
            have := Finset.card_pos.mpr hNRy_ne; omega
          obtain ⟨u₁, hNRx⟩ := Finset.card_eq_one.mp hc1x
          obtain ⟨u₀, hNRy⟩ := Finset.card_eq_one.mp hc1y
          have hu₁_mem : u₁ ∈ G.neighborFinset x ∩ R := hNRx ▸ Finset.mem_singleton_self u₁
          have hu₀_mem : u₀ ∈ G.neighborFinset y ∩ R := hNRy ▸ Finset.mem_singleton_self u₀
          have hu₁R : u₁ ∈ R := (Finset.mem_inter.mp hu₁_mem).2
          have hu₀R : u₀ ∈ R := (Finset.mem_inter.mp hu₀_mem).2
          have hxu₁ : G.Adj x u₁ := (G.mem_neighborFinset x u₁).mp (Finset.mem_inter.mp hu₁_mem).1
          have hyu₀ : G.Adj y u₀ := (G.mem_neighborFinset y u₀).mp (Finset.mem_inter.mp hu₀_mem).1
          by_cases hu_eq : u₁ = u₀
          · subst hu_eq
            have hRB_x := isRBPart_insert_B G R B hRB hxR hu₁R ((G.adj_comm x u₁).mp hxu₁)
            have hgood_x : IsGoodRBPart G R (insert x B) := by
              refine ⟨hRB_x, ?_⟩
              rw [Finset.card_insert_of_notMem hxB]
              have h1 := Nat.odd_iff.mp hoddB; exact Nat.even_iff.mpr (by omega)
            exact lemma9b G R (insert x B) y u₁ x hgood_x (hcov_erase x y (Or.inl ⟨rfl, rfl⟩)).2 hNRy
              (Finset.mem_insert_self x B) ((G.adj_comm x y).mp hxy) ((G.adj_comm x u₁).mp hxu₁)
          · have hu₀_notp : u₀ ∉ p := by
              intro hm
              obtain ⟨i, hi, hpi⟩ := List.mem_iff_getElem.mp hm
              by_cases hlt : i + 1 < p.length
              · exact hnoSy i hi hlt (hpi.symm ▸ hyu₀)
              · have h1 : p[p.length - 1] = u₀ := by
                  have : p[p.length - 1] = p[i] := by congr 1; omega
                  exact this.trans hpi
                exact hpl_notR (h1.symm ▸ hu₀R)
            have hu₁_notp : u₁ ∉ p := by
              intro hm
              obtain ⟨i, hi, hpi⟩ := List.mem_iff_getElem.mp hm
              by_cases hpos : 0 < i
              · exact hnoSx i hi hpos (hpi.symm ▸ hxu₁)
              · have h1 : p[0] = u₁ := by
                  have : p[0] = p[i] := by congr 1; omega
                  exact this.trans hpi
                exact hp0_notR (h1.symm ▸ hu₁R)
            have hp_bip_reach : ∀ (u_bad : V) (B_ext : Finset V),
                u_bad ∉ p → B ⊆ B_ext →
                ∀ i j (hi : i < p.length) (hj : j < p.length),
                  Relation.ReflTransGen (BipAdj G (R.erase u_bad) B_ext) p[i] p[j] := by
              intro u_bad B_ext hubad hBsub
              have hto : ∀ t (ht : t < p.length),
                  Relation.ReflTransGen (BipAdj G (R.erase u_bad) B_ext) p[0] p[t] := by
                intro t
                induction t with
                | zero => intro _; exact Relation.ReflTransGen.refl
                | succ k ih =>
                  intro hk
                  have hprev := ih (by omega)
                  have hadj := (isWalk_getElem hW hk).2.2
                  have hne1 : p[k] ≠ u_bad := fun h => hubad (h ▸ List.getElem_mem (by omega))
                  have hne2 : p[k + 1] ≠ u_bad := fun h => hubad (h ▸ List.getElem_mem hk)
                  have hstep : BipAdj G (R.erase u_bad) B_ext p[k] p[k + 1] := by
                    refine ⟨hadj, ?_⟩
                    by_cases hk0 : k % 2 = 0
                    · have hk_notR : p[k] ∉ R := by rw [hpR_iff k (by omega)]; simp [hk0]
                      have hkB : p[k] ∈ B := by
                        rcases Finset.mem_union.mp (hpRB k (by omega)) with h | h
                        · exact absurd h hk_notR
                        · exact h
                      have hk1R : p[k + 1] ∈ R := (hpR_iff (k + 1) hk).mpr (by
                        have hmod : (k + 1) % 2 = 1 := by omega
                        simp [hmod])
                      exact Or.inr ⟨hBsub hkB, Finset.mem_erase.mpr ⟨hne2, hk1R⟩⟩
                    · have hkR : p[k] ∈ R := (hpR_iff k (by omega)).mpr (by
                        have hmod : k % 2 = 1 := by omega
                        simp [hmod])
                      have hk1_notR : p[k + 1] ∉ R := by
                        rw [hpR_iff (k + 1) hk]
                        have hmod : (k + 1) % 2 = 0 := by omega
                        simp [hmod]
                      have hk1B : p[k + 1] ∈ B := by
                        rcases Finset.mem_union.mp (hpRB (k + 1) hk) with h | h
                        · exact absurd h hk1_notR
                        · exact h
                      exact Or.inl ⟨Finset.mem_erase.mpr ⟨hne1, hkR⟩, hBsub hk1B⟩
                  exact hprev.tail hstep
              intro i j hi hj
              exact (reflTransGen_symm (fun a b hab => bipAdj_symm G _ _ hab) (hto i hi)).trans (hto j hj)
            have hQ_ex : ∃ a b, a ∈ p ∧ (b = u₀ ∨ b = u₁) ∧ Relation.ReflTransGen (BipAdj G R B) a b :=
              ⟨p[0], u₀, List.getElem_mem (by omega), Or.inl rfl,
                hRB.2.2 p[0] (Finset.mem_union_right R hp0B) u₀ (Finset.mem_union_left B hu₀R)⟩
            obtain ⟨Q, hQne, _, hWQ, hQ0, hQlast, _, _, hQnoB⟩ :=
              exists_shortest_walk_between (BipAdj G R B) (· ∈ p) (fun v => v = u₀ ∨ v = u₁) hQ_ex
            have hQlen : 0 < Q.length := List.length_pos_iff_ne_nil.mpr hQne
            have hQlift : ∀ (u_bad : V) (B_ext : Finset V), u_bad ∉ Q → B ⊆ B_ext →
                Relation.ReflTransGen (BipAdj G (R.erase u_bad) B_ext) Q[0] Q[Q.length - 1] := by
              intro u_bad B_ext hubad hBsub
              exact reflTransGen_of_isWalk (isWalk_bipAdj_lift G R B B_ext u_bad hBsub hWQ hubad)
                (by rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hQlen])
                (by rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)])
            obtain ⟨k, hk, hpk⟩ := List.mem_iff_getElem.mp (hQ0 hQlen)
            rcases hQlast (by omega) with hQu0 | hQu1
            · have hu₁_notQ : u₁ ∉ Q := by
                intro hm
                obtain ⟨i, hi, hQi⟩ := List.mem_iff_getElem.mp hm
                by_cases hlt : i + 1 < Q.length
                · exact hQnoB i hi hlt (Or.inr hQi)
                · have h1 : Q[Q.length - 1] = u₁ := by
                    have : Q[Q.length - 1] = Q[i] := by congr 1; omega
                    exact this.trans hQi
                  exact hu_eq (h1.symm.trans hQu0)
              have hreach1 := hp_bip_reach u₁ (insert y B) hu₁_notp (Finset.subset_insert y B)
                0 k (by omega) hk
              have hreach2 : Relation.ReflTransGen (BipAdj G (R.erase u₁) (insert y B)) p[k] u₀ := by
                rw [hpk, ← hQu0]; exact hQlift u₁ (insert y B) hu₁_notQ (Finset.subset_insert y B)
              have hstep_y : BipAdj G (R.erase u₁) (insert y B) u₀ y :=
                ⟨(G.adj_comm y u₀).mp hyu₀,
                  Or.inl ⟨Finset.mem_erase.mpr ⟨Ne.symm hu_eq, hu₀R⟩, Finset.mem_insert_self y B⟩⟩
              obtain ⟨L, hndL, hWL, hHL, hLL⟩ :=
                exists_nodup_walk_of_reflTransGen ((hreach1.trans hreach2).tail hstep_y)
              have hRB_y := isRBPart_insert_B G R B hRB hyR hu₀R ((G.adj_comm y u₀).mp hyu₀)
              have hgood_y : IsGoodRBPart G R (insert y B) := by
                refine ⟨hRB_y, ?_⟩
                rw [Finset.card_insert_of_notMem hyB]
                have h1 := Nat.odd_iff.mp hoddB; exact Nat.even_iff.mpr (by omega)
              exact lemma9 G R (insert y B) x u₁ p[0] y hgood_y
                (hcov_erase y x (Or.inr ⟨rfl, rfl⟩)).2 hNRx
                (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x _).mpr hxp0, Finset.mem_insert_of_mem hp0B⟩)
                (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x y).mpr hxy, Finset.mem_insert_self y B⟩)
                (fun h => hyB (h ▸ hp0B)) L hndL hWL hHL hLL
            · have hu₀_notQ : u₀ ∉ Q := by
                intro hm
                obtain ⟨i, hi, hQi⟩ := List.mem_iff_getElem.mp hm
                by_cases hlt : i + 1 < Q.length
                · exact hQnoB i hi hlt (Or.inl hQi)
                · have h1 : Q[Q.length - 1] = u₀ := by
                    have : Q[Q.length - 1] = Q[i] := by congr 1; omega
                    exact this.trans hQi
                  exact hu_eq (hQu1.symm.trans h1)
              have hreach1 := hp_bip_reach u₀ (insert x B) hu₀_notp (Finset.subset_insert x B)
                (p.length - 1) k (by omega) hk
              have hreach2 : Relation.ReflTransGen (BipAdj G (R.erase u₀) (insert x B)) p[k] u₁ := by
                rw [hpk, ← hQu1]; exact hQlift u₀ (insert x B) hu₀_notQ (Finset.subset_insert x B)
              have hstep_x : BipAdj G (R.erase u₀) (insert x B) u₁ x :=
                ⟨(G.adj_comm x u₁).mp hxu₁,
                  Or.inl ⟨Finset.mem_erase.mpr ⟨hu_eq, hu₁R⟩, Finset.mem_insert_self x B⟩⟩
              obtain ⟨L, hndL, hWL, hHL, hLL⟩ :=
                exists_nodup_walk_of_reflTransGen ((hreach1.trans hreach2).tail hstep_x)
              have hRB_x := isRBPart_insert_B G R B hRB hxR hu₁R ((G.adj_comm x u₁).mp hxu₁)
              have hgood_x : IsGoodRBPart G R (insert x B) := by
                refine ⟨hRB_x, ?_⟩
                rw [Finset.card_insert_of_notMem hxB]
                have h1 := Nat.odd_iff.mp hoddB; exact Nat.even_iff.mpr (by omega)
              exact lemma9 G R (insert x B) y u₀ p[p.length - 1] x hgood_x
                (hcov_erase x y (Or.inl ⟨rfl, rfl⟩)).2 hNRy
                (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y _).mpr hypl, Finset.mem_insert_of_mem hplB⟩)
                (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y x).mpr ((G.adj_comm x y).mp hxy),
                  Finset.mem_insert_self x B⟩)
                (fun h => hxB (h ▸ hplB)) L hndL hWL hHL hLL

/-- Case 2C: Shortest path `p` between `N_S(x)` and `N_S(y)` has odd length `≥ 3` (`ℓ ≥ 2` even). -/
private lemma connected_case2C (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y : V) (hxy : G.Adj x y)
    (hconnS : IsConnOn G ((Finset.univ.erase x).erase y))
    (p : List V) (hlen_ge3 : 3 ≤ p.length) (hodd_len : Odd p.length)
    (hnd : p.Nodup) (hW : IsWalk (AdjIn G ((Finset.univ.erase x).erase y)) p)
    (hpS : ∀ v ∈ p, v ∈ (Finset.univ.erase x).erase y)
    (hxp0 : G.Adj x p[0])
    (hypl : G.Adj y p[p.length - 1])
    (hchord : ∀ i j (hi : i < p.length) (hj : j < p.length), i + 2 ≤ j → ¬ G.Adj p[i] p[j])
    (hnoSx : ∀ i (hi : i < p.length), 0 < i → ¬ G.Adj x p[i])
    (hnoSy : ∀ i (hi : i < p.length), i + 1 < p.length → ¬ G.Adj y p[i]) :
    ∃ w : Sym2 V → ℕ, (∀ e, 1 ≤ w e ∧ w e ≤ 3) ∧ IsVertexColouringWeighting G w := by
  have hp_ne : p ≠ [] := fun h => by rw [h] at hlen_ge3; simp at hlen_ge3
  obtain ⟨R, B, hcov, hRB, hpR_iff⟩ :=
    lemma2_extend G ((Finset.univ.erase x).erase y) hconnS p hp_ne hnd hpS hW hchord false
  have hp0_notR : p[0] ∉ R := by rw [hpR_iff 0 (by omega)]; simp
  have hp0B : p[0] ∈ B := by
    have hmem : p[0] ∈ R ∪ B := by rw [hcov]; exact hpS p[0] (List.getElem_mem (by omega))
    rcases Finset.mem_union.mp hmem with h | h
    · exact absurd h hp0_notR
    · exact h
  have hpl_ev : (p.length - 1) % 2 = 0 := by have := Nat.odd_iff.mp hodd_len; omega
  have hpl_notR : p[p.length - 1] ∉ R := by rw [hpR_iff (p.length - 1) (by omega)]; simp [hpl_ev]
  have hplB : p[p.length - 1] ∈ B := by
    have hmem : p[p.length - 1] ∈ R ∪ B := by rw [hcov]; exact hpS p[p.length - 1] (List.getElem_mem (by omega))
    rcases Finset.mem_union.mp hmem with h | h
    · exact absurd h hpl_notR
    · exact h
  by_cases hevB : Even B.card
  · exact connected_case2C_even G x y hxy hconnS p hlen_ge3 hodd_len hnd hW hpS hxp0 hypl hchord
      R B hcov hRB hevB hp0B hplB
  · exact connected_case2C_odd G x y hxy p hlen_ge3 hW hpS hxp0 hypl hnoSx hnoSy
      R B hcov hRB (Nat.not_even_iff_odd.mp hevB) hpR_iff hp0B hplB

/-- Connected 1-2-3 Theorem: every connected graph on `≥ 3` vertices admits a proper
`{1, 2, 3}`-edge-weighting. -/
private lemma connected_one_two_three (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : IsConnOn G Finset.univ) (hcard : 3 ≤ Fintype.card V) :
    ∃ w : Sym2 V → ℕ, (∀ e, 1 ≤ w e ∧ w e ≤ 3) ∧ IsVertexColouringWeighting G w := by
  by_cases hdeg1 : ∃ v₀ : V, G.degree v₀ ≤ 1
  · obtain ⟨v₀, hv₀⟩ := hdeg1
    exact lemma_deg_one G hconn hcard v₀ hv₀
  · push Not at hdeg1
    have hdeg : ∀ v : V, 2 ≤ G.degree v := fun v => hdeg1 v
    by_cases hcard3 : Fintype.card V = 3
    · -- Complete graph K₃: `({a}, univ.erase a)` is a good R-B-partition
      have huniv_ne : (Finset.univ : Finset V).Nonempty := by
        rw [← Finset.card_pos, Finset.card_univ]; omega
      obtain ⟨a, _⟩ := huniv_ne
      let R : Finset V := {a}
      let B : Finset V := Finset.univ.erase a
      have hcardB : B.card = 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]; omega
      have hna : G.neighborFinset a = B := by
        apply Finset.eq_of_subset_of_card_le
        · intro u hu
          have hadj := (G.mem_neighborFinset a u).mp hu
          exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hadj).symm, Finset.mem_univ u⟩
        · rw [hcardB, SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg a
      have hRB : IsRBPart G R B := by
        refine ⟨by simp [R, B], fun p hp q hq hadj => ?_, ?_⟩
        · rw [Finset.mem_singleton.mp hp, Finset.mem_singleton.mp hq] at hadj
          exact G.loopless.irrefl a hadj
        · have hto_a : ∀ z ∈ R ∪ B, Relation.ReflTransGen (BipAdj G R B) z a := by
            intro z hz
            by_cases hza : z = a
            · subst hza; exact Relation.ReflTransGen.refl
            · have hzB : z ∈ B := Finset.mem_erase.mpr ⟨hza, Finset.mem_univ z⟩
              have haz : G.Adj a z := (G.mem_neighborFinset a z).mp (hna ▸ hzB)
              exact Relation.ReflTransGen.single
                ⟨(G.adj_comm a z).mp haz, Or.inr ⟨hzB, Finset.mem_singleton_self a⟩⟩
          intro u hu v hv
          exact (hto_a u hu).trans
            (reflTransGen_symm (fun p q hpq => bipAdj_symm G R B hpq) (hto_a v hv))
      have hcov : R ∪ B = Finset.univ := by
        simp [R, B, Finset.insert_erase (Finset.mem_univ a)]
      obtain ⟨w, hw_bdd, hw_prop, _⟩ := lemma7 G R B ⟨hRB, by rw [hcardB]; exact ⟨1, rfl⟩⟩ hcov
      exact ⟨w, hw_bdd, hw_prop⟩
    · -- `4 ≤ |V|` and `δ(G) ≥ 2`: remove edge `x-y` by Lemma 10 and branch on shortest path `p`
      obtain ⟨x, y, hxy, hconnS⟩ := lemma10_removable_edge G hconn hcard hdeg
      let S := (Finset.univ.erase x).erase y
      let N_Sx := G.neighborFinset x ∩ S
      let N_Sy := G.neighborFinset y ∩ S
      have hNSx_ne : N_Sx.Nonempty := by
        have hdegx : 2 ≤ (G.neighborFinset x).card := by
          simpa [SimpleGraph.card_neighborFinset_eq_degree] using hdeg x
        have hy_mem : y ∈ G.neighborFinset x := (G.mem_neighborFinset x y).mpr hxy
        have hpos : 0 < ((G.neighborFinset x).erase y).card := by
          rw [Finset.card_erase_of_mem hy_mem]; omega
        obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
        have huy : u ≠ y := Finset.ne_of_mem_erase hu
        have hxu : G.Adj x u := (G.mem_neighborFinset x u).mp (Finset.mem_of_mem_erase hu)
        have hux : u ≠ x := (G.ne_of_adj hxu).symm
        exact ⟨u, Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hu,
          Finset.mem_erase.mpr ⟨huy, Finset.mem_erase.mpr ⟨hux, Finset.mem_univ u⟩⟩⟩⟩
      have hNSy_ne : N_Sy.Nonempty := by
        have hdegy : 2 ≤ (G.neighborFinset y).card := by
          simpa [SimpleGraph.card_neighborFinset_eq_degree] using hdeg y
        have hx_mem : x ∈ G.neighborFinset y := (G.mem_neighborFinset y x).mpr ((G.adj_comm x y).mp hxy)
        have hpos : 0 < ((G.neighborFinset y).erase x).card := by
          rw [Finset.card_erase_of_mem hx_mem]; omega
        obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
        have hux : u ≠ x := Finset.ne_of_mem_erase hu
        have hyu : G.Adj y u := (G.mem_neighborFinset y u).mp (Finset.mem_of_mem_erase hu)
        have huy : u ≠ y := (G.ne_of_adj hyu).symm
        exact ⟨u, Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hu,
          Finset.mem_erase.mpr ⟨huy, Finset.mem_erase.mpr ⟨hux, Finset.mem_univ u⟩⟩⟩⟩
      have hex_p : ∃ a b, a ∈ N_Sx ∧ b ∈ N_Sy ∧ Relation.ReflTransGen (AdjIn G S) a b := by
        obtain ⟨a, ha⟩ := hNSx_ne
        obtain ⟨b, hb⟩ := hNSy_ne
        exact ⟨a, b, ha, hb, hconnS a (Finset.mem_inter.mp ha).2 b (Finset.mem_inter.mp hb).2⟩
      obtain ⟨p, hp_ne, hnd, hW, hp0, hpl, hchord_r, hnoA, hnoB⟩ :=
        exists_shortest_walk_between (AdjIn G S) (· ∈ N_Sx) (· ∈ N_Sy) hex_p
      have hp_pos : 0 < p.length := List.length_pos_iff_ne_nil.mpr hp_ne
      have hpS : ∀ v ∈ p, v ∈ S := by
        intro v hv
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
        by_cases h0 : i = 0
        · subst h0; exact (Finset.mem_inter.mp (hp0 hp_pos)).2
        · have hs := isWalk_getElem hW (by omega : (i - 1) + 1 < p.length)
          have hpi : p[i] = p[i - 1 + 1] := by congr 1; omega
          rw [hpi]; exact hs.2.1
      have hxp0 : G.Adj x p[0] := (G.mem_neighborFinset x _).mp (Finset.mem_inter.mp (hp0 hp_pos)).1
      have hypl : G.Adj y p[p.length - 1] :=
        (G.mem_neighborFinset y _).mp (Finset.mem_inter.mp (hpl (by omega))).1
      have hchord : ∀ i j (hi : i < p.length) (hj : j < p.length), i + 2 ≤ j → ¬ G.Adj p[i] p[j] :=
        fun i j hi hj hgap hadj =>
          hchord_r i j hi hj hgap ⟨hpS _ (List.getElem_mem hi), hpS _ (List.getElem_mem hj), hadj⟩
      have hnoSx : ∀ i (hi : i < p.length), 0 < i → ¬ G.Adj x p[i] := fun i hi hpos hadj =>
        hnoA i hi hpos (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x _).mpr hadj, hpS _ (List.getElem_mem hi)⟩)
      have hnoSy : ∀ i (hi : i < p.length), i + 1 < p.length → ¬ G.Adj y p[i] := fun i hi hlt hadj =>
        hnoB i hi hlt (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y _).mpr hadj, hpS _ (List.getElem_mem hi)⟩)
      by_cases hlen1 : p.length = 1
      · have hz₀_eq : p[p.length - 1] = p[0] := by congr 1; omega
        exact connected_case2A G x y p[0] hxy hconnS (hpS _ (List.getElem_mem hp_pos))
          hxp0 (hz₀_eq ▸ hypl)
      · by_cases hev_len : Even p.length
        · exact connected_case2B G x y hxy hconnS p (by omega) hev_len hnd hW hpS hxp0 hypl hchord hnoSy
        · have hodd_len : Odd p.length := Nat.not_even_iff_odd.mp hev_len
          have hlen3 : 3 ≤ p.length := by have := Nat.odd_iff.mp hodd_len; omega
          exact connected_case2C G x y hxy hconnS p hlen3 hodd_len hnd hW hpS hxp0 hypl hchord hnoSx hnoSy

theorem one_two_three_conjecture :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      NoIsolatedEdge G →
      ∃ w : Sym2 V → ℕ, (∀ e ∈ G.edgeFinset, 1 ≤ w e ∧ w e ≤ 3) ∧
        IsVertexColouringWeighting G w := by
  intro V _ _ G _ hno
  classical
  let Comp : V → Finset V := fun v =>
    Finset.univ.filter (fun u => Relation.ReflTransGen (AdjIn G Finset.univ) v u)
  have hComp_self : ∀ v : V, v ∈ Comp v := fun v =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ v, Relation.ReflTransGen.refl⟩
  have hComp_eq : ∀ u v : V, u ∈ Comp v → Comp u = Comp v := by
    intro u v huv
    have hvu : Relation.ReflTransGen (AdjIn G Finset.univ) v u := (Finset.mem_filter.mp huv).2
    have huv' : Relation.ReflTransGen (AdjIn G Finset.univ) u v :=
      reflTransGen_symm (fun p q hpq => adjIn_symm G Finset.univ hpq) hvu
    ext z; simp only [Comp, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => hvu.trans h, fun h => huv'.trans h⟩
  have hComp_adj : ∀ u v : V, G.Adj u v → Comp u = Comp v := by
    intro u v hadj
    have hv : v ∈ Comp u := Finset.mem_filter.mpr
      ⟨Finset.mem_univ v, Relation.ReflTransGen.single ⟨Finset.mem_univ u, Finset.mem_univ v, hadj⟩⟩
    exact (hComp_eq v u hv).symm
  have hComp_conn : ∀ v : V, IsConnOn G (Comp v) := by
    intro v a ha b hb
    have hva := (Finset.mem_filter.mp ha).2
    have hvb := (Finset.mem_filter.mp hb).2
    have hab : Relation.ReflTransGen (AdjIn G Finset.univ) a b :=
      (reflTransGen_symm (fun p q hpq => adjIn_symm G Finset.univ hpq) hva).trans hvb
    have hlift : ∀ p q, Relation.ReflTransGen (AdjIn G Finset.univ) p q → p ∈ Comp v →
        Relation.ReflTransGen (AdjIn G (Comp v)) p q := by
      intro p q hpq
      induction hpq with
      | refl => intro _; exact Relation.ReflTransGen.refl
      | @tail c d hpc hcd ih =>
        intro hp
        have hc : c ∈ Comp v := Finset.mem_filter.mpr
          ⟨Finset.mem_univ c, (Finset.mem_filter.mp hp).2.trans hpc⟩
        have hd : d ∈ Comp v := Finset.mem_filter.mpr
          ⟨Finset.mem_univ d, (Finset.mem_filter.mp hc).2.tail hcd⟩
        exact (ih hp).tail ⟨hc, hd, hcd.2.2⟩
    exact hlift a b hab ha
  have hComp_card_ge3 : ∀ u v : V, G.Adj u v → 3 ≤ (Comp u).card := by
    intro u v hadj
    have huC : u ∈ Comp u := hComp_self u
    have hvC : v ∈ Comp u := hComp_adj u v hadj ▸ hComp_self v
    have hne : u ≠ v := G.ne_of_adj hadj
    have hge2 : 2 ≤ (Comp u).card := by
      have hsub : ({u, v} : Finset V) ⊆ Comp u := by
        intro z hz; rcases Finset.mem_insert.mp hz with rfl | h
        · exact huC
        · rw [Finset.mem_singleton.mp h]; exact hvC
      calc 2 = ({u, v} : Finset V).card := (Finset.card_pair hne).symm
        _ ≤ (Comp u).card := Finset.card_le_card hsub
    by_contra hlt
    have hcard2 : (Comp u).card = 2 := by omega
    have hComp_pair : Comp u = {u, v} := by
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        by_contra hnot
        have hsub : ({u, v} : Finset V) ⊂ Comp u := by
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨z, hz, hnot⟩
          · intro t ht; rcases Finset.mem_insert.mp ht with rfl | h
            · exact huC
            · rw [Finset.mem_singleton.mp h]; exact hvC
        have := Finset.card_lt_card hsub
        rw [Finset.card_pair hne, hcard2] at this; omega
      · rw [Finset.card_pair hne, hcard2]
    have hdu : G.degree u ≤ 1 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hsub : G.neighborFinset u ⊆ {v} := by
        intro z hz
        have huz := (G.mem_neighborFinset u z).mp hz
        have hzC : z ∈ Comp u := hComp_adj u z huz ▸ hComp_self z
        rw [hComp_pair, Finset.mem_insert, Finset.mem_singleton] at hzC
        rcases hzC with hzu | hzv
        · rw [hzu] at huz; exact absurd huz (G.loopless.irrefl u)
        · rw [hzv]; exact Finset.mem_singleton_self v
      exact (Finset.card_le_card hsub).trans (by simp)
    have hdv : G.degree v ≤ 1 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hsub : G.neighborFinset v ⊆ {u} := by
        intro z hz
        have hvz := (G.mem_neighborFinset v z).mp hz
        have hzC : z ∈ Comp u := by
          rw [hComp_adj u v hadj, hComp_adj v z hvz]; exact hComp_self z
        rw [hComp_pair, Finset.mem_insert, Finset.mem_singleton] at hzC
        rcases hzC with hzu | hzv
        · rw [hzu]; exact Finset.mem_singleton_self u
        · rw [hzv] at hvz; exact absurd hvz (G.loopless.irrefl v)
      exact (Finset.card_le_card hsub).trans (by simp)
    rcases hno u v hadj with h1 | h2 <;> omega
  -- For each component `C` with `3 ≤ C.card` and `IsConnOn G C`, build a global weighting for `C`
  let GoodComp : Finset V → Prop := fun C => IsConnOn G C ∧ 3 ≤ C.card ∧
    (∀ u ∈ C, ∀ v, G.Adj u v → v ∈ C)
  have hcomp_weight : ∀ C : Finset V, GoodComp C →
      ∃ wC : Sym2 V → ℕ,
        (∀ e, 1 ≤ wC e ∧ wC e ≤ 3) ∧
        (∀ u ∈ C, ∀ v ∈ C, G.Adj u v → weightedDegree G wC u ≠ weightedDegree G wC v) := by
    intro C ⟨hconnC, hcardC, hclosedC⟩
    let H : SimpleGraph {x : V // x ∈ C} := G.induce (C : Set V)
    have hcardH : 3 ≤ Fintype.card {x : V // x ∈ C} := by
      rw [Fintype.card_coe]; exact hcardC
    have hconnH : IsConnOn H Finset.univ := by
      intro a _ b _
      have hreach := hconnC a.1 a.2 b.1 b.2
      have hlift : ∀ p q, Relation.ReflTransGen (AdjIn G C) p q →
          ∀ (hp : p ∈ C) (hq : q ∈ C),
            Relation.ReflTransGen (AdjIn H Finset.univ) ⟨p, hp⟩ ⟨q, hq⟩ := by
        intro p q hpq
        induction hpq with
        | refl => intro hp hq; exact Relation.ReflTransGen.refl
        | @tail c d hpc hcd ih =>
          intro hp hq
          have hprev := ih hp hcd.1
          exact hprev.tail ⟨Finset.mem_univ _, Finset.mem_univ _, hcd.2.2⟩
      exact hlift a.1 b.1 hreach a.2 b.2
    obtain ⟨wH, hwH_bdd, hwH_prop⟩ := connected_one_two_three H hconnH hcardH
    let wC : Sym2 V → ℕ := Sym2.lift ⟨fun u v =>
      if hu : u ∈ C then if hv : v ∈ C then wH s(⟨u, hu⟩, ⟨v, hv⟩) else 1 else 1,
      fun u v => by
        by_cases hu : u ∈ C <;> by_cases hv : v ∈ C
        · simp only [hu, hv, ↓reduceDIte, Sym2.eq_swap]
        · simp only [hu, hv, ↓reduceDIte]
        · simp only [hu, hv, ↓reduceDIte]
        · simp only [hu, hv, ↓reduceDIte]⟩
    have hwC_bdd : ∀ e, 1 ≤ wC e ∧ wC e ≤ 3 := by
      intro e
      induction e using Sym2.ind with
      | _ u v =>
        have hval : wC s(u, v) =
            if hu : u ∈ C then if hv : v ∈ C then wH s(⟨u, hu⟩, ⟨v, hv⟩) else 1 else 1 := rfl
        rw [hval]
        split_ifs
        · exact hwH_bdd _
        · omega
        · omega
    have hwd_eq : ∀ u (hu : u ∈ C), weightedDegree G wC u = weightedDegree H wH ⟨u, hu⟩ := by
      intro u hu
      rw [weightedDegree_eq_sum_neighborFinset, weightedDegree_eq_sum_neighborFinset]
      refine Finset.sum_bij (fun v hv => ⟨v, hclosedC u hu v ((G.mem_neighborFinset u v).mp hv)⟩)
        ?_ ?_ ?_ ?_
      · intro v hv
        rw [H.mem_neighborFinset]
        exact (G.mem_neighborFinset u v).mp hv
      · intro v₁ _ v₂ _ heq
        exact congrArg Subtype.val heq
      · intro ⟨v, hvC⟩ hv
        rw [H.mem_neighborFinset] at hv
        exact ⟨v, (G.mem_neighborFinset u v).mpr hv, rfl⟩
      · intro v hv
        have hvC : v ∈ C := hclosedC u hu v ((G.mem_neighborFinset u v).mp hv)
        change (if hu' : u ∈ C then if hv' : v ∈ C then wH s(⟨u, hu'⟩, ⟨v, hv'⟩) else 1 else 1) = _
        simp only [hu, hvC, ↓reduceDIte]
    refine ⟨wC, hwC_bdd, fun u hu v hv hadj => ?_⟩
    rw [hwd_eq u hu, hwd_eq v hv]
    exact hwH_prop ⟨u, hu⟩ ⟨v, hv⟩ hadj
  let wComp : Finset V → Sym2 V → ℕ := fun C =>
    if hC : GoodComp C then (hcomp_weight C hC).choose else fun _ => 1
  have hwComp_bdd : ∀ C e, 1 ≤ wComp C e ∧ wComp C e ≤ 3 := by
    intro C e
    by_cases hC : GoodComp C
    · simp only [wComp, hC, ↓reduceDIte]; exact (hcomp_weight C hC).choose_spec.1 e
    · simp only [wComp, hC, ↓reduceDIte]; omega
  have hwComp_prop : ∀ C (hC : GoodComp C), ∀ u ∈ C, ∀ v ∈ C, G.Adj u v →
      weightedDegree G (wComp C) u ≠ weightedDegree G (wComp C) v := by
    intro C hC u hu v hv hadj
    simp only [wComp, hC, ↓reduceDIte]
    exact (hcomp_weight C hC).choose_spec.2 u hu v hv hadj
  let w : Sym2 V → ℕ := Sym2.lift ⟨fun u v =>
    if Comp u = Comp v then wComp (Comp u) s(u, v) else 1,
    fun u v => by
      by_cases h : Comp u = Comp v
      · simp only [h, ↓reduceIte, Sym2.eq_swap]
      · have h' : Comp v ≠ Comp u := fun heq => h heq.symm
        simp only [h, h', ↓reduceIte]⟩
  have hwd_global : ∀ u : V, weightedDegree G w u = weightedDegree G (wComp (Comp u)) u := by
    intro u
    rw [weightedDegree_eq_sum_neighborFinset, weightedDegree_eq_sum_neighborFinset]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hceq : Comp u = Comp v := hComp_adj u v ((G.mem_neighborFinset u v).mp hv)
    change (if Comp u = Comp v then wComp (Comp u) s(u, v) else 1) = _
    simp only [hceq, ↓reduceIte]
  refine ⟨w, ?_, ?_⟩
  · intro e _
    induction e using Sym2.ind with
    | _ u v =>
      have hval : w s(u, v) = if Comp u = Comp v then wComp (Comp u) s(u, v) else 1 := rfl
      rw [hval]
      split_ifs
      · exact hwComp_bdd (Comp u) s(u, v)
      · omega
  · intro u v hadj
    have hceq : Comp u = Comp v := hComp_adj u v hadj
    have hgood : GoodComp (Comp u) :=
      ⟨hComp_conn u, hComp_card_ge3 u v hadj,
       fun a ha b hab => hComp_eq a u ha ▸ (hComp_adj a b hab ▸ hComp_self b)⟩
    rw [hwd_global u, hwd_global v, ← hceq]
    exact hwComp_prop (Comp u) hgood u (hComp_self u) v (hceq ▸ hComp_self v) hadj

end OneTwoThreeConjecture
