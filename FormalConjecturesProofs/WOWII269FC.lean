/-
Copyright 2026 The Formal Conjectures Authors.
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

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith

/-!
# Written on the Wall II - Conjecture 269 (Refutation)

Formalizes Qirui Zhu and Jiayuan Wang's 2026 170-vertex counterexample to Written on the Wall II
Conjecture 269: a connected `C₄`-free graph with hubs `a 0, b 0, a 1, b 1`, 21 symmetric
`(p, x)`-gadgets between `a 0` and `a 1`, 40 `P₄`-paths between `b 0` and `b 1`, and one leaf
attached to each `a s`. Its total domination number is at most `4` (witnessed by the four hubs),
while its center has 166 vertices with average distance `82174 / 27390 = 3 + 2 / 13695 > 3`,
so `⌈1 + distAvgSet G G.center⌉ ≥ 5 > 4`.
-/

@[expose] public section

namespace SimpleGraph

variable {α : Type*} {G : SimpleGraph α} [Fintype α] [DecidableEq α]

/-- A set `D` is a total dominating set if every vertex is adjacent to a vertex
in `D`. -/
def IsTotalDominating (G : SimpleGraph α) (D : Set α) : Prop :=
  ∀ v, ∃ w ∈ D, G.Adj v w

/-- An `n`-total dominating set is a total dominating set with `n` vertices. -/
@[mk_iff]
structure IsTotalNDominatingSet (n : ℕ) (D : Finset α) : Prop where
  isTotalDominating : G.IsTotalDominating D
  card_eq : D.card = n

/-- The total domination number of `G`. -/
noncomputable def totalDominationNumber (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ D : Finset α, G.IsTotalNDominatingSet n D}

/-- The average distance between distinct vertices of a set `S`:
`distAvgSet G S` is the mean of `G.dist u v` over all ordered pairs `(u, v)` of distinct
vertices of `S`. Returns `0` when `S` contains fewer than two vertices. -/
noncomputable def distAvgSet (G : SimpleGraph α) (S : Set α) : ℝ :=
  open scoped Classical in
  let pairs := (S.toFinset ×ˢ S.toFinset).filter (fun p => p.1 ≠ p.2)
  if pairs.Nonempty then
    (∑ p ∈ pairs, (G.dist p.1 p.2 : ℝ)) / (pairs.card : ℝ)
  else 0

end SimpleGraph

namespace WrittenOnTheWallII.GraphConjecture269

open SimpleGraph

/-- The 170-vertex counterexample type parameterized by side `s : Fin 2`. -/
private inductive V269 : Type
  | a (s : Fin 2)
  | b (s : Fin 2)
  | l (s : Fin 2)
  | p (s : Fin 2) (i : Fin 21)
  | x (s : Fin 2) (i : Fin 21)
  | u (s : Fin 2) (j : Fin 40)
  deriving DecidableEq

private def v269Equiv :
    V269 ≃ Fin 2 ⊕ Fin 2 ⊕ Fin 2 ⊕ (Fin 2 × Fin 21) ⊕ (Fin 2 × Fin 21) ⊕ (Fin 2 × Fin 40) where
  toFun
    | .a s => .inl s
    | .b s => .inr (.inl s)
    | .l s => .inr (.inr (.inl s))
    | .p s i => .inr (.inr (.inr (.inl (s, i))))
    | .x s i => .inr (.inr (.inr (.inr (.inl (s, i)))))
    | .u s j => .inr (.inr (.inr (.inr (.inr (s, j)))))
  invFun
    | .inl s => .a s
    | .inr (.inl s) => .b s
    | .inr (.inr (.inl s)) => .l s
    | .inr (.inr (.inr (.inl (s, i)))) => .p s i
    | .inr (.inr (.inr (.inr (.inl (s, i))))) => .x s i
    | .inr (.inr (.inr (.inr (.inr (s, j))))) => .u s j
  left_inv v := by cases v <;> rfl
  right_inv x := by
    rcases x with s | s | s | ⟨s, i⟩ | ⟨s, i⟩ | ⟨s, j⟩ <;> rfl

private instance : Fintype V269 := Fintype.ofEquiv _ v269Equiv.symm

private instance : Nontrivial V269 := ⟨⟨.a 0, .a 1, by decide⟩⟩

private def adj269 : V269 → V269 → Prop
  | .a s, .b s' => s = s'
  | .b s, .a s' => s = s'
  | .a s, .l s' => s = s'
  | .l s, .a s' => s = s'
  | .a s, .p s' _ => s = s'
  | .p s _, .a s' => s = s'
  | .a s, .x s' _ => s = s'
  | .x s _, .a s' => s = s'
  | .b s, .u s' _ => s = s'
  | .u s _, .b s' => s = s'
  | .p s i, .x s' i' => s = s' ∧ i = i'
  | .x s i, .p s' i' => s = s' ∧ i = i'
  | .p s i, .p s' i' => s ≠ s' ∧ i = i'
  | .u s j, .u s' j' => s ≠ s' ∧ j = j'
  | _, _ => False

private def G269 : SimpleGraph V269 where
  Adj := adj269
  symm.symm u v h := by
    cases u <;> cases v <;> simp only [adj269] at h ⊢
    all_goals first
      | exact h.symm
      | exact ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl u h := by
    cases u <;> simp [adj269] at h

private lemma fin2_add_one_ne (s : Fin 2) : s + 1 ≠ s := by
  fin_cases s <;> decide

private lemma fin2_eq_of_ne_ne {s1 s2 s3 : Fin 2} (h1 : s1 ≠ s2) (h2 : s1 ≠ s3) : s2 = s3 := by
  fin_cases s1 <;> fin_cases s2 <;> fin_cases s3 <;> simp_all

private lemma fin2_eq_iff_ne_of_ne {s s' sz : Fin 2} (h : s ≠ s') :
    (s = sz) ↔ (s' ≠ sz) := by
  fin_cases s <;> fin_cases s' <;> fin_cases sz <;> simp_all

/-- Any two distinct vertices in `G269` have at most one common neighbor; hence `G269` is `C₄`-free. -/
private lemma common_neighbor_unique (v w y z : V269) (hvw : v ≠ w)
    (hvy : G269.Adj v y) (hyw : G269.Adj y w)
    (hvz : G269.Adj v z) (hzw : G269.Adj z w) : y = z := by
  change adj269 v y at hvy
  change adj269 y w at hyw
  change adj269 v z at hvz
  change adj269 z w at hzw
  cases v <;> cases y <;> simp only [adj269] at hvy
  all_goals (
    cases w <;> simp only [adj269] at hyw
    all_goals (
      cases z <;> simp only [adj269] at hvz hzw
      all_goals simp_all only [ne_eq, not_true_eq_false, false_and, and_true]
    )
  )
  · exact congrArg (fun s => V269.p s _) (fin2_eq_of_ne_ne hvy hvz.1)
  · exact congrArg (fun s => V269.u s _) (fin2_eq_of_ne_ne hvy hvz.1)

private lemma G269_c4_free :
    ¬ ∃ a b c d : V269, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G269.Adj a b ∧ G269.Adj b c ∧ G269.Adj c d ∧ G269.Adj d a := by
  rintro ⟨a, b, c, d, -, hac, -, -, hbd, -, hab, hbc, hcd, hda⟩
  exact hbd (common_neighbor_unique a c b d hac hab hbc hda.symm hcd.symm)

/-- Closed-form shortest-path distance in `G269`. -/
private def d269 : V269 → V269 → ℕ
  | .a s, .a s' => if s = s' then 0 else 3
  | .a s, .b s' => if s = s' then 1 else 4
  | .a s, .l s' => if s = s' then 1 else 4
  | .a s, .p s' _ => if s = s' then 1 else 2
  | .a s, .x s' _ => if s = s' then 1 else 3
  | .a s, .u s' _ => if s = s' then 2 else 3
  | .b s, .a s' => if s = s' then 1 else 4
  | .b s, .b s' => if s = s' then 0 else 3
  | .b s, .l s' => if s = s' then 2 else 5
  | .b s, .p s' _ => if s = s' then 2 else 3
  | .b s, .x s' _ => if s = s' then 2 else 4
  | .b s, .u s' _ => if s = s' then 1 else 2
  | .l s, .a s' => if s = s' then 1 else 4
  | .l s, .b s' => if s = s' then 2 else 5
  | .l s, .l s' => if s = s' then 0 else 5
  | .l s, .p s' _ => if s = s' then 2 else 3
  | .l s, .x s' _ => if s = s' then 2 else 4
  | .l s, .u s' _ => if s = s' then 3 else 4
  | .p s _, .a s' => if s = s' then 1 else 2
  | .p s _, .b s' => if s = s' then 2 else 3
  | .p s _, .l s' => if s = s' then 2 else 3
  | .p s i, .p s' i' => if i = i' then (if s = s' then 0 else 1) else (if s = s' then 2 else 3)
  | .p s i, .x s' i' => if i = i' then (if s = s' then 1 else 2) else (if s = s' then 2 else 3)
  | .p s _, .u s' _ => if s = s' then 3 else 4
  | .x s _, .a s' => if s = s' then 1 else 3
  | .x s _, .b s' => if s = s' then 2 else 4
  | .x s _, .l s' => if s = s' then 2 else 4
  | .x s i, .p s' i' => if i = i' then (if s = s' then 1 else 2) else (if s = s' then 2 else 3)
  | .x s i, .x s' i' => if i = i' then (if s = s' then 0 else 3) else (if s = s' then 2 else 4)
  | .x s _, .u s' _ => if s = s' then 3 else 4
  | .u s _, .a s' => if s = s' then 2 else 3
  | .u s _, .b s' => if s = s' then 1 else 2
  | .u s _, .l s' => if s = s' then 3 else 4
  | .u s _, .p s' _ => if s = s' then 3 else 4
  | .u s _, .x s' _ => if s = s' then 3 else 4
  | .u s j, .u s' j' => if j = j' then (if s = s' then 0 else 1) else (if s = s' then 2 else 3)

private lemma d269_self (v : V269) : d269 v v = 0 := by
  cases v <;> simp [d269]

private lemma eq_of_d269_eq_zero {v w : V269} (h : d269 v w = 0) : v = w := by
  cases v <;> cases w <;> simp only [d269] at h <;> split_ifs at h <;> simp_all

private lemma d269_lipschitz {v w : V269} (hvw : G269.Adj v w) (z : V269) :
    d269 v z ≤ d269 w z + 1 := by
  change adj269 v w at hvw
  cases v <;> cases w <;> simp only [adj269] at hvw
  all_goals first
    | (subst hvw; cases z <;> simp only [d269] <;> split_ifs <;> omega)
    | (rcases hvw with ⟨rfl, rfl⟩; cases z <;> simp only [d269] <;> split_ifs <;> omega)
    | (rcases hvw with ⟨hne, rfl⟩; cases z <;> simp only [d269] <;>
        split_ifs <;> simp_all [fin2_eq_iff_ne_of_ne hne])

/-- Explicit geodesic next-hop function for `G269`. -/
private def nextHop : V269 → V269 → V269
  | .l s, _ => .a s
  | .a s, .b _ => .b s
  | .a s, .u _ _ => .b s
  | .a s, .l s' => if s = s' then .l s else .p s 0
  | .a s, .a _ => .p s 0
  | .a s, .p _ i => .p s i
  | .a s, .x s' i => if s = s' then .x s i else .p s i
  | .b s, .b _ => .u s 0
  | .b s, .u _ j => .u s j
  | .b s, _ => .a s
  | .p s i, .a s' => if s = s' then .a s else .p (s + 1) i
  | .p s i, .b s' => if s = s' then .a s else .p (s + 1) i
  | .p s i, .l s' => if s = s' then .a s else .p (s + 1) i
  | .p s i, .p s' _ => if s = s' then .a s else .p (s + 1) i
  | .p s i, .x s' i' => if s = s' ∧ i = i' then .x s i else if s = s' then .a s else .p (s + 1) i
  | .p s i, .u s' _ => if s = s' then .a s else .p (s + 1) i
  | .x s i, .a s' => if s ≠ s' then .p s i else .a s
  | .x s i, .b s' => if s ≠ s' then .p s i else .a s
  | .x s i, .l s' => if s ≠ s' then .p s i else .a s
  | .x s i, .p _ i' => if i = i' then .p s i else .a s
  | .x s i, .x _ i' => if i = i' then .p s i else .a s
  | .x s _, .u _ _ => .a s
  | .u s j, .a s' => if s = s' then .b s else .u (s + 1) j
  | .u s j, .b s' => if s = s' then .b s else .u (s + 1) j
  | .u s j, .l s' => if s = s' then .b s else .u (s + 1) j
  | .u s j, .p s' _ => if s = s' then .b s else .u (s + 1) j
  | .u s j, .x s' _ => if s = s' then .b s else .u (s + 1) j
  | .u s j, .u s' _ => if s = s' then .b s else .u (s + 1) j

private lemma nextHop_adj {v w : V269} (h : 0 < d269 v w) : G269.Adj v (nextHop v w) := by
  change adj269 v (nextHop v w)
  cases v <;> cases w <;> simp only [nextHop, d269] at h ⊢
  all_goals try split_ifs
  all_goals simp [adj269, (fin2_add_one_ne _).symm]

private lemma nextHop_dist {v w : V269} (h : 0 < d269 v w) :
    d269 (nextHop v w) w + 1 = d269 v w := by
  cases v <;> cases w <;> simp only [nextHop, d269] at h ⊢
  all_goals split_ifs at h ⊢
  all_goals try dsimp only [d269]
  all_goals try split_ifs
  all_goals omega

private lemma exists_walk_d269 :
    ∀ (k : ℕ) (v w : V269), d269 v w = k → ∃ p : G269.Walk v w, p.length = k := by
  intro k
  induction k with
  | zero =>
    intro v w h
    obtain rfl := eq_of_d269_eq_zero h
    exact ⟨.nil, rfl⟩
  | succ k ih =>
    intro v w h
    have hpos : 0 < d269 v w := by omega
    have hadj := nextHop_adj hpos
    have hnext : d269 (nextHop v w) w = k := by
      have := nextHop_dist hpos
      omega
    obtain ⟨p, hp⟩ := ih (nextHop v w) w hnext
    exact ⟨.cons hadj p, by simp [hp]⟩

private lemma d269_le_walk_length {v w : V269} (p : G269.Walk v w) : d269 v w ≤ p.length := by
  induction p with
  | nil => simp [d269_self]
  | @cons a b c hadj p ih =>
    have hlip := d269_lipschitz hadj c
    simp only [Walk.length_cons]
    omega

private lemma G269_connected : G269.Connected := by
  refine Connected.mk fun v w => ?_
  obtain ⟨p, -⟩ := exists_walk_d269 (d269 v w) v w rfl
  exact p.reachable

private lemma G269_edist_eq (v w : V269) : G269.edist v w = d269 v w := by
  apply le_antisymm
  · obtain ⟨p, hp⟩ := exists_walk_d269 (d269 v w) v w rfl
    calc G269.edist v w ≤ p.length := G269.edist_le p
      _ = d269 v w := by rw [hp]
  · rw [edist_eq_sInf]
    refine le_sInf ?_
    rintro _ ⟨p, rfl⟩
    simpa using (Nat.cast_le (α := ℕ∞)).mpr (d269_le_walk_length p)

private lemma G269_dist_eq (v w : V269) : G269.dist v w = d269 v w := by
  have h := (G269_connected v w).coe_dist_eq_edist
  rw [G269_edist_eq] at h
  exact_mod_cast h

/-- Predicate characterizing the 166 center vertices of `G269`. -/
private def isCenter : V269 → Bool
  | .a _ => true
  | .b _ => false
  | .l _ => false
  | .p _ _ => true
  | .x _ _ => true
  | .u _ _ => true

private lemma d269_le_four_of_isCenter {v : V269} (hv : isCenter v = true) (w : V269) :
    d269 v w ≤ 4 := by
  cases v <;> simp only [isCenter, Bool.false_eq_true] at hv
  all_goals cases w <;> simp only [d269] <;> split_ifs <;> omega

private lemma eccent_eq_four_of_isCenter {v : V269} (hv : isCenter v = true) :
    G269.eccent v = 4 := by
  apply le_antisymm
  · rw [eccent, iSup_le_iff]
    intro w
    rw [G269_edist_eq]
    exact_mod_cast d269_le_four_of_isCenter hv w
  · cases v with
    | a s =>
      calc (4 : ℕ∞) = (d269 (.a s) (.l (s + 1)) : ℕ∞) := by
            simp [d269, (fin2_add_one_ne s).symm]
        _ = G269.edist (.a s) (.l (s + 1)) := (G269_edist_eq _ _).symm
        _ ≤ G269.eccent (.a s) := edist_le_eccent
    | p s i =>
      calc (4 : ℕ∞) = (d269 (.p s i) (.u (s + 1) 0) : ℕ∞) := by
            simp [d269, (fin2_add_one_ne s).symm]
        _ = G269.edist (.p s i) (.u (s + 1) 0) := (G269_edist_eq _ _).symm
        _ ≤ G269.eccent (.p s i) := edist_le_eccent
    | x s i =>
      calc (4 : ℕ∞) = (d269 (.x s i) (.l (s + 1)) : ℕ∞) := by
            simp [d269, (fin2_add_one_ne s).symm]
        _ = G269.edist (.x s i) (.l (s + 1)) := (G269_edist_eq _ _).symm
        _ ≤ G269.eccent (.x s i) := edist_le_eccent
    | u s j =>
      calc (4 : ℕ∞) = (d269 (.u s j) (.l (s + 1)) : ℕ∞) := by
            simp [d269, (fin2_add_one_ne s).symm]
        _ = G269.edist (.u s j) (.l (s + 1)) := (G269_edist_eq _ _).symm
        _ ≤ G269.eccent (.u s j) := edist_le_eccent
    | b _ => simp [isCenter] at hv
    | l _ => simp [isCenter] at hv

private lemma five_le_eccent_of_not_isCenter {v : V269} (hv : isCenter v = false) :
    5 ≤ G269.eccent v := by
  cases v with
  | b s =>
    calc (5 : ℕ∞) = (d269 (.b s) (.l (s + 1)) : ℕ∞) := by
          simp [d269, (fin2_add_one_ne s).symm]
      _ = G269.edist (.b s) (.l (s + 1)) := (G269_edist_eq _ _).symm
      _ ≤ G269.eccent (.b s) := edist_le_eccent
  | l s =>
    calc (5 : ℕ∞) = (d269 (.l s) (.l (s + 1)) : ℕ∞) := by
          simp [d269, (fin2_add_one_ne s).symm]
      _ = G269.edist (.l s) (.l (s + 1)) := (G269_edist_eq _ _).symm
      _ ≤ G269.eccent (.l s) := edist_le_eccent
  | a _ | p _ _ | x _ _ | u _ _ => simp [isCenter] at hv

private lemma G269_radius_eq_four : G269.radius = 4 := by
  apply le_antisymm
  · calc G269.radius ≤ G269.eccent (.a 0) := radius_le_eccent
      _ = 4 := eccent_eq_four_of_isCenter rfl
  · refine le_iInf fun v => ?_
    cases hv : isCenter v
    · exact le_trans (by norm_num) (five_le_eccent_of_not_isCenter hv)
    · rw [eccent_eq_four_of_isCenter hv]

private lemma mem_center_iff_isCenter (v : V269) : v ∈ G269.center ↔ isCenter v = true := by
  rw [mem_center_iff, G269_radius_eq_four]
  cases hv : isCenter v
  · simp only [Bool.false_eq_true, iff_false]
    intro heq
    have h5 := five_le_eccent_of_not_isCenter hv
    rw [heq] at h5
    exact absurd h5 (by decide)
  · simp [eccent_eq_four_of_isCenter hv]

/-- Explicit parameterization of the 166 center vertices of `G269`. -/
private abbrev C269 := Fin 2 ⊕ (Fin 2 × Fin 21) ⊕ (Fin 2 × Fin 21) ⊕ (Fin 2 × Fin 40)

private def cToV : C269 → V269
  | .inl s => .a s
  | .inr (.inl (s, i)) => .p s i
  | .inr (.inr (.inl (s, i))) => .x s i
  | .inr (.inr (.inr (s, j))) => .u s j

private lemma cToV_injective : Function.Injective cToV := by
  intro x y h
  rcases x with s | ⟨s, i⟩ | ⟨s, i⟩ | ⟨s, j⟩ <;>
  rcases y with s' | ⟨s', i'⟩ | ⟨s', i'⟩ | ⟨s', j'⟩ <;>
  simp [cToV] at h ⊢ <;>
  exact h

open scoped Classical in
private lemma center_toFinset_eq_map :
    G269.center.toFinset = Finset.univ.map ⟨cToV, cToV_injective⟩ := by
  ext v
  simp only [Set.mem_toFinset, mem_center_iff_isCenter, Finset.mem_map, Finset.mem_univ,
    Function.Embedding.coeFn_mk, true_and]
  cases v with
  | a s => exact ⟨fun _ => ⟨.inl s, rfl⟩, fun _ => rfl⟩
  | p s i => exact ⟨fun _ => ⟨.inr (.inl (s, i)), rfl⟩, fun _ => rfl⟩
  | x s i => exact ⟨fun _ => ⟨.inr (.inr (.inl (s, i))), rfl⟩, fun _ => rfl⟩
  | u s j => exact ⟨fun _ => ⟨.inr (.inr (.inr (s, j))), rfl⟩, fun _ => rfl⟩
  | b s =>
    simp only [isCenter, Bool.false_eq_true, false_iff, not_exists]
    rintro (s' | ⟨s', i'⟩ | ⟨s', i'⟩ | ⟨s', j'⟩) <;> simp [cToV]
  | l s =>
    simp only [isCenter, Bool.false_eq_true, false_iff, not_exists]
    rintro (s' | ⟨s', i'⟩ | ⟨s', i'⟩ | ⟨s', j'⟩) <;> simp [cToV]

private lemma sum_fin_ite {n : ℕ} (hn : 0 < n) (i : Fin n) (a b : ℕ) :
    ∑ i' : Fin n, (if i = i' then a else b) = a + (n - 1) * b := by
  rw [Finset.sum_ite]
  have h1 : (Finset.univ.filter (fun i' : Fin n => i = i')).card = 1 := by
    have : Finset.univ.filter (fun i' : Fin n => i = i') = {i} := by
      ext x; simp [eq_comm]
    rw [this]; simp
  have h2 : (Finset.univ.filter (fun i' : Fin n => ¬ i = i')).card = n - 1 := by
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (fun i' : Fin n => i = i')
    rw [h1, Finset.card_univ, Fintype.card_fin] at htot
    omega
  simp [h1, h2]

private lemma sum_fin2_ite (s : Fin 2) (a b : ℕ) :
    ∑ s' : Fin 2, (if s = s' then a else b) = a + b := by
  simpa using sum_fin_ite (by decide : 0 < 2) s a b

private lemma sum_c269_split (f : V269 → ℕ) :
    ∑ y : C269, f (cToV y) =
      (∑ s' : Fin 2, f (.a s')) +
      (∑ s' : Fin 2, ∑ i' : Fin 21, f (.p s' i')) +
      (∑ s' : Fin 2, ∑ i' : Fin 21, f (.x s' i')) +
      (∑ s' : Fin 2, ∑ j' : Fin 40, f (.u s' j')) := by
  simp only [cToV, Fintype.sum_sum_type, Fintype.sum_prod_type]
  omega

private lemma rowSum_a (s : Fin 2) : ∑ y : C269, d269 (.a s) (cToV y) = 350 := by
  rw [sum_c269_split]
  simp only [d269, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    mul_ite, sum_fin2_ite]

private lemma rowSum_p (s : Fin 2) (i : Fin 21) : ∑ y : C269, d269 (.p s i) (cToV y) = 487 := by
  rw [sum_c269_split]
  simp only [d269]
  have h1 : ∑ s' : Fin 2, (if s = s' then 1 else 2) = 3 := sum_fin2_ite s 1 2
  have h2 : ∑ s' : Fin 2, ∑ i' : Fin 21,
      (if i = i' then if s = s' then 0 else 1 else if s = s' then 2 else 3) = 101 := by
    simp only [sum_fin_ite (by decide : 0 < 21) i]
    have : ∀ s' : Fin 2,
        (if s = s' then 0 else 1) + 20 * (if s = s' then 2 else 3) =
        if s = s' then 40 else 61 := by
      intro s'; split_ifs <;> rfl
    simp only [show 21 - 1 = 20 from rfl, this, sum_fin2_ite]
  have h3 : ∑ s' : Fin 2, ∑ i' : Fin 21,
      (if i = i' then if s = s' then 1 else 2 else if s = s' then 2 else 3) = 103 := by
    simp only [sum_fin_ite (by decide : 0 < 21) i]
    have : ∀ s' : Fin 2,
        (if s = s' then 1 else 2) + 20 * (if s = s' then 2 else 3) =
        if s = s' then 41 else 62 := by
      intro s'; split_ifs <;> rfl
    simp only [show 21 - 1 = 20 from rfl, this, sum_fin2_ite]
  have h4 : ∑ s' : Fin 2, ∑ _j' : Fin 40, (if s = s' then 3 else 4) = 280 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have : ∀ s' : Fin 2, 40 * (if s = s' then 3 else 4) = if s = s' then 120 else 160 := by
      intro s'; split_ifs <;> rfl
    simp only [this, sum_fin2_ite]
  rw [h1, h2, h3, h4]

private lemma rowSum_x (s : Fin 2) (i : Fin 21) : ∑ y : C269, d269 (.x s i) (cToV y) = 510 := by
  rw [sum_c269_split]
  simp only [d269]
  have h1 : ∑ s' : Fin 2, (if s = s' then 1 else 3) = 4 := sum_fin2_ite s 1 3
  have h2 : ∑ s' : Fin 2, ∑ i' : Fin 21,
      (if i = i' then if s = s' then 1 else 2 else if s = s' then 2 else 3) = 103 := by
    simp only [sum_fin_ite (by decide : 0 < 21) i]
    have : ∀ s' : Fin 2,
        (if s = s' then 1 else 2) + 20 * (if s = s' then 2 else 3) =
        if s = s' then 41 else 62 := by
      intro s'; split_ifs <;> rfl
    simp only [show 21 - 1 = 20 from rfl, this, sum_fin2_ite]
  have h3 : ∑ s' : Fin 2, ∑ i' : Fin 21,
      (if i = i' then if s = s' then 0 else 3 else if s = s' then 2 else 4) = 123 := by
    simp only [sum_fin_ite (by decide : 0 < 21) i]
    have : ∀ s' : Fin 2,
        (if s = s' then 0 else 3) + 20 * (if s = s' then 2 else 4) =
        if s = s' then 40 else 83 := by
      intro s'; split_ifs <;> rfl
    simp only [show 21 - 1 = 20 from rfl, this, sum_fin2_ite]
  have h4 : ∑ s' : Fin 2, ∑ _j' : Fin 40, (if s = s' then 3 else 4) = 280 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have : ∀ s' : Fin 2, 40 * (if s = s' then 3 else 4) = if s = s' then 120 else 160 := by
      intro s'; split_ifs <;> rfl
    simp only [this, sum_fin2_ite]
  rw [h1, h2, h3, h4]

private lemma rowSum_u (s : Fin 2) (j : Fin 40) : ∑ y : C269, d269 (.u s j) (cToV y) = 495 := by
  rw [sum_c269_split]
  simp only [d269]
  have h1 : ∑ s' : Fin 2, (if s = s' then 2 else 3) = 5 := sum_fin2_ite s 2 3
  have h2 : ∑ s' : Fin 2, ∑ _i' : Fin 21, (if s = s' then 3 else 4) = 147 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have : ∀ s' : Fin 2, 21 * (if s = s' then 3 else 4) = if s = s' then 63 else 84 := by
      intro s'; split_ifs <;> rfl
    simp only [this, sum_fin2_ite]
  have h4 : ∑ s' : Fin 2, ∑ j' : Fin 40,
      (if j = j' then if s = s' then 0 else 1 else if s = s' then 2 else 3) = 196 := by
    simp only [sum_fin_ite (by decide : 0 < 40) j]
    have : ∀ s' : Fin 2,
        (if s = s' then 0 else 1) + 39 * (if s = s' then 2 else 3) =
        if s = s' then 78 else 118 := by
      intro s'; split_ifs <;> rfl
    simp only [show 40 - 1 = 39 from rfl, this, sum_fin2_ite]
  rw [h1, h2, h4]

private lemma totalCenterDist :
    ∑ x : C269, ∑ y : C269, d269 (cToV x) (cToV y) = 82174 := by
  rw [sum_c269_split (fun v => ∑ y : C269, d269 v (cToV y))]
  simp only [rowSum_a, rowSum_p, rowSum_x, rowSum_u, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

private lemma distAvgSet_center_eq :
    distAvgSet G269 G269.center = (82174 : ℝ) / (27390 : ℝ) := by
  classical
  unfold distAvgSet
  set S : Finset V269 := G269.center.toFinset
  set pairs := (S ×ˢ S).filter (fun p => p.1 ≠ p.2)
  have hS_eq : S = Finset.univ.map ⟨cToV, cToV_injective⟩ := center_toFinset_eq_map
  have hS_card : S.card = 166 := by
    rw [hS_eq, Finset.card_map, Finset.card_univ]
    simp [C269]
  have hne : pairs.Nonempty := by
    refine ⟨(.a 0, .a 1), ?_⟩
    simp only [pairs, Finset.mem_filter, Finset.mem_product, S, Set.mem_toFinset,
      mem_center_iff_isCenter, isCenter, ne_eq, V269.a.injEq]
    decide
  simp only [hne, ↓reduceIte]
  have hpairs_card : pairs.card = 27390 := by
    have hsplit := Finset.card_filter_add_card_filter_not (s := S ×ˢ S) (fun p => p.1 ≠ p.2)
    have hdiag : ((S ×ˢ S).filter (fun p => ¬ p.1 ≠ p.2)).card = S.card := by
      have hdiag_eq : (S ×ˢ S).filter (fun p => ¬ p.1 ≠ p.2) =
          S.image (fun v => (v, v)) := by
        ext ⟨v, w⟩
        simp only [Finset.mem_filter, Finset.mem_product, not_not, Finset.mem_image,
          Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hv, _⟩, rfl⟩; exact ⟨v, hv, rfl, rfl⟩
        · rintro ⟨x, hx, rfl, rfl⟩; exact ⟨⟨hx, hx⟩, rfl⟩
      rw [hdiag_eq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
    rw [Finset.card_product, hdiag, hS_card] at hsplit
    change pairs.card + 166 = 166 * 166 at hsplit
    omega
  have hpairs_sum : ∑ p ∈ pairs, (G269.dist p.1 p.2 : ℝ) = (82174 : ℝ) := by
    have hnat : ∑ p ∈ pairs, G269.dist p.1 p.2 = 82174 := by
      have hsplit := Finset.sum_filter_add_sum_filter_not (s := S ×ˢ S) (fun p => p.1 ≠ p.2)
        (fun p => G269.dist p.1 p.2)
      have hdiag0 : ∑ p ∈ (S ×ˢ S).filter (fun p => ¬ p.1 ≠ p.2), G269.dist p.1 p.2 = 0 := by
        apply Finset.sum_eq_zero
        intro p hp
        simp only [Finset.mem_filter, not_not] at hp
        rw [hp.2, dist_self]
      rw [hdiag0, add_zero] at hsplit
      change ∑ p ∈ pairs, G269.dist p.1 p.2 = ∑ p ∈ S ×ˢ S, G269.dist p.1 p.2 at hsplit
      rw [hsplit, Finset.sum_product]
      simp_rw [G269_dist_eq]
      rw [hS_eq]
      simp only [Finset.sum_map, Function.Embedding.coeFn_mk]
      exact totalCenterDist
    have hcast : ∀ t : Finset (V269 × V269),
        ∑ p ∈ t, (G269.dist p.1 p.2 : ℝ) = ((∑ p ∈ t, G269.dist p.1 p.2 : ℕ) : ℝ) := by
      intro t
      induction t using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, ih]
    rw [hcast pairs, hnat]
    norm_num
  rw [hpairs_sum, hpairs_card]
  norm_num

/-- The 4 hubs `{a 0, b 0, a 1, b 1}` form a total dominating set of `G269`. -/
private lemma totalDominationNumber_le_four : G269.totalDominationNumber ≤ 4 := by
  let D : Finset V269 := {.a 0, .b 0, .a 1, .b 1}
  have hcard : D.card = 4 := by decide
  have hdom : G269.IsTotalDominating (D : Set V269) := by
    intro v
    cases v with
    | a s =>
      refine ⟨.b s, ?_, rfl⟩
      fin_cases s <;> simp [D]
    | b s =>
      refine ⟨.a s, ?_, rfl⟩
      fin_cases s <;> simp [D]
    | l s =>
      refine ⟨.a s, ?_, rfl⟩
      fin_cases s <;> simp [D]
    | p s _ =>
      refine ⟨.a s, ?_, rfl⟩
      fin_cases s <;> simp [D]
    | x s _ =>
      refine ⟨.a s, ?_, rfl⟩
      fin_cases s <;> simp [D]
    | u s _ =>
      refine ⟨.b s, ?_, rfl⟩
      fin_cases s <;> simp [D]
  exact Nat.sInf_le ⟨D, ⟨hdom, hcard⟩⟩

/--
WOWII [Conjecture 269](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
(disproved, 2026):

For a simple connected `C₄`-free graph `G` on at least two vertices,
`⌈1 + distAvgSet G G.center⌉ ≤ G.totalDominationNumber` is false.
Disproved by Qirui Zhu and Jiayuan Wang's 170-vertex counterexample `G269`, which has
`G269.totalDominationNumber ≤ 4` and `distAvgSet G269 G269.center = 82174 / 27390 > 3`,
giving `5 ≤ ⌈1 + distAvgSet G269 G269.center⌉`.
-/
theorem conjecture269 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α),
      G.Connected →
      (¬ ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
      ⌈1 + distAvgSet G G.center⌉ ≤ (G.totalDominationNumber : ℤ) := by
  intro hconj
  have hineq := hconj V269 G269 G269_connected G269_c4_free
  rw [distAvgSet_center_eq] at hineq
  have hceil : (4 : ℤ) < ⌈(1 : ℝ) + (82174 : ℝ) / (27390 : ℝ)⌉ := by
    rw [Int.lt_ceil]
    norm_num
  have hdom : (G269.totalDominationNumber : ℤ) ≤ 4 := by
    exact_mod_cast totalDominationNumber_le_four
  omega


end WrittenOnTheWallII.GraphConjecture269
