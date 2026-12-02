module

public import FormalConjecturesProofs.SimpleGraphDefs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# Disproofs of Written on the Wall II Conjectures 24 and 25

Both conjectures are refuted by the 15-vertex lexicographic product `C₅[K₃]`
(lifted to an arbitrary universe level via `ULift`), which is connected and
satisfies `b(G) ≤ 4`, `distEven G v = 7` for every vertex `v`, and `λ(G) ≥ 2`.
-/

@[expose] public section



namespace WrittenOnTheWallII.CounterexampleC5K3

open SimpleGraph

/-- Reflexive cyclic adjacency on `Fin 5`: `i` and `j` are equal or adjacent in `C₅`. -/
abbrev c5Adj (i j : Fin 5) : Prop :=
  i = j ∨ j = i + 1 ∨ i = j + 1

/-- The 15-vertex blow-up `C₅[K₃]`, lifted to an arbitrary universe `u`. -/
def c5k3.{u} : SimpleGraph (ULift.{u} (Fin 5 × Fin 3)) where
  Adj x y := x ≠ y ∧ c5Adj x.down.1 y.down.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, by
    rcases h.2 with h0 | h1 | h2
    · exact Or.inl h0.symm
    · exact Or.inr (Or.inr h1)
    · exact Or.inr (Or.inl h2)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma fin5_not_c5Adj_exists_mid :
    ∀ i j : Fin 5, ¬ c5Adj i j → ∃ k : Fin 5, k ≠ i ∧ k ≠ j ∧ c5Adj i k ∧ c5Adj k j := by
  decide

lemma fin5_three_has_c5Adj :
    ∀ a b c : Fin 5, c5Adj a b ∨ c5Adj a c ∨ c5Adj b c := by
  decide

lemma fin5x3_even_card :
    ∀ p : Fin 5 × Fin 3,
      (Finset.univ.filter (fun q : Fin 5 × Fin 3 => p = q ∨ ¬ c5Adj p.1 q.1)).card = 7 := by
  decide

lemma c5k3_walk_of_not_c5Adj.{u} {x y : ULift.{u} (Fin 5 × Fin 3)}
    (h : ¬ c5Adj x.down.1 y.down.1) :
    ∃ z : ULift.{u} (Fin 5 × Fin 3), c5k3.Adj x z ∧ c5k3.Adj z y := by
  obtain ⟨k, hki, hkj, hik, hkj'⟩ := fin5_not_c5Adj_exists_mid x.down.1 y.down.1 h
  refine ⟨ULift.up (k, 0), ?_, ?_⟩
  · refine ⟨fun hxz => hki ?_, hik⟩
    exact (congrArg (fun w => w.down.1) hxz).symm
  · refine ⟨fun hzy => hkj ?_, hkj'⟩
    exact congrArg (fun w => w.down.1) hzy

lemma c5k3_connected.{u} : c5k3.{u}.Connected := by
  refine ⟨fun x y => ?_⟩
  by_cases hxy : x = y
  · subst hxy; exact Reachable.refl _
  · by_cases hadj : c5Adj x.down.1 y.down.1
    · exact Adj.reachable ⟨hxy, hadj⟩
    · obtain ⟨z, hxz, hzy⟩ := c5k3_walk_of_not_c5Adj hadj
      exact hxz.reachable.trans hzy.reachable

lemma c5k3_even_dist_iff.{u} (x y : ULift.{u} (Fin 5 × Fin 3)) :
    Even (c5k3.dist x y) ↔ x = y ∨ ¬ c5Adj x.down.1 y.down.1 := by
  by_cases hxy : x = y
  · subst hxy
    simp [SimpleGraph.dist_self]
  · by_cases hadj : c5Adj x.down.1 y.down.1
    · have h1 : c5k3.dist x y = 1 :=
        SimpleGraph.dist_eq_one_iff_adj.mpr ⟨hxy, hadj⟩
      simp [h1, hxy, hadj]
    · obtain ⟨z, hxz, hzy⟩ := c5k3_walk_of_not_c5Adj hadj
      have hle : c5k3.dist x y ≤ 2 :=
        SimpleGraph.dist_le (Walk.cons hxz (Walk.cons hzy Walk.nil))
      have hgt : 1 < c5k3.dist x y :=
        c5k3_connected.one_lt_dist_of_ne_of_not_adj hxy (fun h => hadj h.2)
      have h2 : c5k3.dist x y = 2 := by omega
      simp [h2, hadj]

lemma c5k3_distEven.{u} (v : ULift.{u} (Fin 5 × Fin 3)) : distEven c5k3 v = 7 := by
  unfold distEven
  rw [← fin5x3_even_card v.down]
  refine Finset.card_bij (fun w _ => w.down) ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    rw [c5k3_even_dist_iff] at hw
    rcases hw with rfl | h
    · exact Or.inl rfl
    · exact Or.inr h
  · intro w₁ _ w₂ _ h
    exact ULift.ext h
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    refine ⟨ULift.up q, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [c5k3_even_dist_iff]
    rcases hq with hq | hq
    · exact Or.inl (ULift.ext hq)
    · exact Or.inr hq

lemma c5k3_minDistEven.{u} :
    (Finset.univ.image (distEven c5k3.{u})).min' (Finset.univ_nonempty.image _) = 7 := by
  apply le_antisymm
  · exact Finset.min'_le _ 7 (Finset.mem_image.mpr ⟨ULift.up (0, 0), Finset.mem_univ _, c5k3_distEven _⟩)
  · refine Finset.le_min' _ _ _ ?_
    rintro y hy
    rcases Finset.mem_image.mp hy with ⟨v, _, rfl⟩
    rw [c5k3_distEven]

lemma c5k3_indep_card_le_two.{u} (I : Finset (ULift.{u} (Fin 5 × Fin 3)))
    (hI : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬ c5k3.Adj x y) : I.card ≤ 2 := by
  by_contra hlt
  have hgt : 2 < I.card := by omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
  have hI1_card : (I.erase x).card = I.card - 1 := Finset.card_erase_of_mem hx
  obtain ⟨y, hy1⟩ := Finset.card_pos.mp (by omega : 0 < (I.erase x).card)
  have hy : y ∈ I := Finset.mem_of_mem_erase hy1
  have hyx : y ≠ x := Finset.ne_of_mem_erase hy1
  have hI2_card : ((I.erase x).erase y).card = (I.erase x).card - 1 := Finset.card_erase_of_mem hy1
  obtain ⟨z, hz2⟩ := Finset.card_pos.mp (by omega : 0 < ((I.erase x).erase y).card)
  have hz1 : z ∈ I.erase x := Finset.mem_of_mem_erase hz2
  have hzy : z ≠ y := Finset.ne_of_mem_erase hz2
  have hz : z ∈ I := Finset.mem_of_mem_erase hz1
  have hzx : z ≠ x := Finset.ne_of_mem_erase hz1
  rcases fin5_three_has_c5Adj x.down.1 y.down.1 z.down.1 with hab | hac | hbc
  · exact hI x hx y hy hyx.symm ⟨hyx.symm, hab⟩
  · exact hI x hx z hz hzx.symm ⟨hzx.symm, hac⟩
  · exact hI y hy z hz hzy.symm ⟨hzy.symm, hbc⟩

lemma c5k3_bipartite_card_le_four.{u} (s : Finset (ULift.{u} (Fin 5 × Fin 3)))
    (hs : (c5k3.induce s).IsBipartite) : s.card ≤ 4 := by
  rcases hs with ⟨c⟩
  let f : ULift.{u} (Fin 5 × Fin 3) → Fin 2 := fun x => if hx : x ∈ s then c ⟨x, hx⟩ else 0
  have hsplit : s.card = (s.filter (fun x => f x = 0)).card + (s.filter (fun x => ¬ f x = 0)).card := by
    exact (Finset.card_filter_add_card_filter_not (s := s) (fun x => f x = 0)).symm
  have h0 : (s.filter (fun x => f x = 0)).card ≤ 2 := by
    apply c5k3_indep_card_le_two
    intro x hx y hy hxy hadj
    simp only [Finset.mem_filter] at hx hy
    have hfx : c ⟨x, hx.1⟩ = 0 := by simpa [f, hx.1] using hx.2
    have hfy : c ⟨y, hy.1⟩ = 0 := by simpa [f, hy.1] using hy.2
    exact c.valid (v := ⟨x, hx.1⟩) (w := ⟨y, hy.1⟩) hadj (hfx.trans hfy.symm)
  have h1 : (s.filter (fun x => ¬ f x = 0)).card ≤ 2 := by
    apply c5k3_indep_card_le_two
    intro x hx y hy hxy hadj
    simp only [Finset.mem_filter] at hx hy
    have hfx : c ⟨x, hx.1⟩ ≠ 0 := by simpa [f, hx.1] using hx.2
    have hfy : c ⟨y, hy.1⟩ ≠ 0 := by simpa [f, hy.1] using hy.2
    have heq : c ⟨x, hx.1⟩ = c ⟨y, hy.1⟩ := by
      have hx1 : (c ⟨x, hx.1⟩).val = 1 := by
        have := (c ⟨x, hx.1⟩).isLt
        have : (c ⟨x, hx.1⟩).val ≠ 0 := fun h0 => hfx (Fin.ext h0)
        omega
      have hy1 : (c ⟨y, hy.1⟩).val = 1 := by
        have := (c ⟨y, hy.1⟩).isLt
        have : (c ⟨y, hy.1⟩).val ≠ 0 := fun h0 => hfy (Fin.ext h0)
        omega
      exact Fin.ext (hx1.trans hy1.symm)
    exact c.valid (v := ⟨x, hx.1⟩) (w := ⟨y, hy.1⟩) hadj heq
  omega

lemma c5k3_b_le_four.{u} : b c5k3.{u} ≤ 4 := by
  unfold b largestInducedBipartiteSubgraphSize
  have hle : sSup { n | ∃ s : Finset (ULift.{u} (Fin 5 × Fin 3)),
      (c5k3.induce s).IsBipartite ∧ s.card = n } ≤ 4 := by
    apply csSup_le
    · refine ⟨0, ∅, ?_, rfl⟩
      refine ⟨SimpleGraph.Coloring.mk (fun _ => 0) ?_⟩
      intro u _ _
      exact False.elim (by simpa using u.prop)
    · rintro n ⟨s, hs, rfl⟩
      exact c5k3_bipartite_card_le_four s hs
  exact_mod_cast hle

lemma c5k3_two_le_maxL.{u} :
    2 ≤ (Finset.univ.image (fun v => indepNeighborsCard c5k3.{u} v)).max' (Finset.univ_nonempty.image _) := by
  let v₀ : ULift.{u} (Fin 5 × Fin 3) := ULift.up (0, 0)
  refine le_trans ?_ (Finset.le_max' _ (indepNeighborsCard c5k3 v₀)
    (Finset.mem_image.mpr ⟨v₀, Finset.mem_univ _, rfl⟩))
  unfold indepNeighborsCard
  have hw1 : ULift.up.{u} ((1 : Fin 5), (0 : Fin 3)) ∈ c5k3.neighborSet v₀ := by
    refine ⟨?_, Or.inr (Or.inl (by decide))⟩
    intro h
    have := congrArg (fun w => w.down.1) h
    exact absurd this (by decide)
  have hw2 : ULift.up.{u} ((4 : Fin 5), (0 : Fin 3)) ∈ c5k3.neighborSet v₀ := by
    refine ⟨?_, Or.inr (Or.inr (by decide))⟩
    intro h
    have := congrArg (fun w => w.down.1) h
    exact absurd this (by decide)
  let x₁ : c5k3.neighborSet v₀ := ⟨ULift.up (1, 0), hw1⟩
  let x₂ : c5k3.neighborSet v₀ := ⟨ULift.up (4, 0), hw2⟩
  have hxne : x₁ ≠ x₂ := by
    intro h
    have h14 : (1 : Fin 5) = 4 := congrArg (fun w => w.val.down.1) h
    exact absurd h14 (by decide)
  let t : Finset (c5k3.neighborSet v₀) := {x₁, x₂}
  have ht_card : t.card = 2 := Finset.card_pair hxne
  have ht_indep : (c5k3.induce (c5k3.neighborSet v₀)).IsIndepSet (t : Set _) := by
    intro a ha b hb hab hadj
    simp only [t, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact hab rfl
    · exact absurd hadj.2 (by decide : ¬ c5Adj (1 : Fin 5) 4)
    · exact absurd hadj.2 (by decide : ¬ c5Adj (4 : Fin 5) 1)
    · exact hab rfl
  have hle := ht_indep.card_le_indepNum
  omega

end WrittenOnTheWallII.CounterexampleC5K3

namespace WrittenOnTheWallII.GraphConjecture24

open SimpleGraph
open WrittenOnTheWallII.CounterexampleC5K3

theorem conjecture24 :
    ¬ ∀ {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α],
      ∀ (G : SimpleGraph α) (_ : G.Connected),
        let maxL := (Finset.univ.image (fun v => indepNeighborsCard G v)).max' (Finset.univ_nonempty.image _)
        let minDistEven := (Finset.univ.image (distEven G)).min' (Finset.univ_nonempty.image _)
        (maxL : ℝ) + ⌈(minDistEven : ℝ) / 3⌉ ≤ b G := by
  intro h
  have hG := h (α := ULift (Fin 5 × Fin 3)) c5k3 c5k3_connected
  dsimp only at hG
  rw [c5k3_minDistEven] at hG
  have hceil : ⌈((7 : ℕ) : ℝ) / 3⌉ = 3 := Int.ceil_eq_iff.mpr (by norm_num)
  rw [hceil] at hG
  have hL : (2 : ℝ) ≤
      ((Finset.univ.image (fun v => indepNeighborsCard c5k3 v)).max' (Finset.univ_nonempty.image _) : ℝ) := by
    exact_mod_cast c5k3_two_le_maxL
  have hb : b c5k3 ≤ 4 := c5k3_b_le_four
  norm_num at hG
  linarith

end WrittenOnTheWallII.GraphConjecture24

namespace WrittenOnTheWallII.GraphConjecture25

open SimpleGraph
open WrittenOnTheWallII.CounterexampleC5K3

theorem conjecture25 :
    ¬ ∀ {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α],
      ∀ (G : SimpleGraph α) (_ : G.Connected),
        let minDistEven := (Finset.univ.image (distEven G)).min' (Finset.univ_nonempty.image _)
        2 * ⌈(1 + (minDistEven : ℝ)) / 3⌉ ≤ (b G : ℝ) := by
  intro h
  have hG := h (α := ULift (Fin 5 × Fin 3)) c5k3 c5k3_connected
  dsimp only at hG
  rw [c5k3_minDistEven] at hG
  have hceil : ⌈(1 + ((7 : ℕ) : ℝ)) / 3⌉ = 3 := Int.ceil_eq_iff.mpr (by norm_num)
  rw [hceil] at hG
  have hb : b c5k3 ≤ 4 := c5k3_b_le_four
  norm_num at hG
  linarith

end WrittenOnTheWallII.GraphConjecture25
