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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Order.Lattice.Nat

/-!
# Small classical Ramsey numbers

Self-contained proofs of the four small classical Ramsey numbers:
- $R(3, 3) = 6$,
- $R(3, 4) = 9$,
- $R(3, 5) = 14$,
- $R(4, 4) = 18$.

Upper bounds follow from the classical Erdős–Szekeres pigeonhole recursion and the even-even
handshake parity refinement. Lower bounds are witnessed by explicit vertex-transitive circulant
graphs ($C_5$, $\mathrm{Circ}(8; \{1, 4, 7\})$, $\mathrm{Circ}(13; \{1, 5, 8, 12\})$, and the
self-complementary Paley graph $P(17)$).
-/

@[expose] public section

namespace SimpleGraph

/--
The two-color Ramsey number `graphRamsey G H` is the minimum number of vertices `n`
such that every 2-coloring of the edges of the complete graph on `n` vertices contains
a copy of `G` in the first color or a copy of `H` in the second color.

A 2-coloring of the complete graph on `Fin n` is represented by a graph `C` (the edges of the
first color) and its complement `Cᶜ` (the edges of the second color).
-/
noncomputable def graphRamsey {α β : Type*} [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β) : ℕ :=
  sInf { n : ℕ | ∀ (C : SimpleGraph (Fin n)), G.IsContained C ∨ H.IsContained Cᶜ }

/-- The classical two-color Ramsey number `R(k, l) = R(K_k, K_l)`. -/
noncomputable def classicalRamsey (k l : ℕ) : ℕ :=
  graphRamsey (completeGraph (Fin k)) (completeGraph (Fin l))

end SimpleGraph

namespace RamseyNumbers

-- Notation used in the literature.
local notation "R(" k ", " l ")" => SimpleGraph.classicalRamsey k l

section Helpers

private def IsRamsey (n k l : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n), ¬ (G.CliqueFree k ∧ (Gᶜ).CliqueFree l)

private lemma classicalRamsey_eq_sInf_aux (k l : ℕ) :
    R(k, l) = sInf {n : ℕ | IsRamsey n k l} := by
  classical
  simp only [SimpleGraph.classicalRamsey, SimpleGraph.graphRamsey,
    IsRamsey, not_and_or, SimpleGraph.not_cliqueFree_iff_top_isContained]

private lemma isRamsey_of_le {m n k l : ℕ} (hmn : m ≤ n) (h : IsRamsey m k l) :
    IsRamsey n k l := by
  intro G ⟨hG, hGc⟩
  let e : Fin m ↪ Fin n := Fin.castLEEmb hmn
  let H : SimpleGraph (Fin m) := G.comap e
  have emb : H ↪g G := SimpleGraph.Embedding.comap e G
  have embc : (Hᶜ) ↪g (Gᶜ) := (SimpleGraph.Embedding.complEquiv (G := H) (H := G)).toFun emb
  exact h H ⟨SimpleGraph.CliqueFree.comap emb.isContained hG,
    SimpleGraph.CliqueFree.comap embc.isContained hGc⟩

private lemma isRamsey_symm {n k l : ℕ} (h : IsRamsey n k l) : IsRamsey n l k := by
  intro G ⟨hG, hGc⟩
  exact h (Gᶜ) ⟨hGc, by simpa using hG⟩

private lemma classicalRamsey_eq_of_bounds {k l n : ℕ}
    (hub : IsRamsey n k l)
    (hlb : ∃ G : SimpleGraph (Fin (n - 1)), G.CliqueFree k ∧ (Gᶜ).CliqueFree l)
    (hn : 1 ≤ n) :
    R(k, l) = n := by
  rw [classicalRamsey_eq_sInf_aux]
  apply le_antisymm
  · exact Nat.sInf_le hub
  · refine le_csInf ⟨n, hub⟩ ?_
    intro m hm
    by_contra hlt
    have hm_le : m ≤ n - 1 := by omega
    have hram : IsRamsey (n - 1) k l := isRamsey_of_le hm_le hm
    obtain ⟨G, hG, hGc⟩ := hlb
    exact hram G ⟨hG, hGc⟩

private lemma isRamsey_two_left (l : ℕ) : IsRamsey l 2 l := by
  classical
  intro G ⟨hG, hGc⟩
  by_cases hedge : ∃ u v : Fin l, G.Adj u v
  · obtain ⟨u, v, huv⟩ := hedge
    have hne : u ≠ v := G.ne_of_adj huv
    have hcl : G.IsNClique 2 ({u, v} : Finset (Fin l)) := by
      refine ⟨?_, Finset.card_pair hne⟩
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hxy
      · exact huv
      · exact G.symm.symm _ _ huv
      · exact absurd rfl hxy
    exact hG {u, v} hcl
  · push Not at hedge
    have hcl : (Gᶜ).IsNClique l (Finset.univ : Finset (Fin l)) := by
      refine ⟨?_, by simp⟩
      intro x _ y _ hxy
      exact ⟨hxy, hedge x y⟩
    exact hGc Finset.univ hcl

private lemma isRamsey_two_right (k : ℕ) : IsRamsey k k 2 :=
  isRamsey_symm (isRamsey_two_left k)

/-- If a vertex `v` in `G` has at least `p` neighbors and `IsRamsey p k (l + 1)`, then `G` cannot
be both `(k + 1)`-clique-free and have `Gᶜ` `(l + 1)`-clique-free. -/
private lemma not_cliqueFree_of_ge_neighbors {n p k l : ℕ}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hram : IsRamsey p k (l + 1)) (v : Fin n)
    (hcard : p ≤ (Finset.univ.filter fun w => G.Adj v w).card)
    (hG : G.CliqueFree (k + 1)) (hGc : (Gᶜ).CliqueFree (l + 1)) : False := by
  classical
  set N := Finset.univ.filter fun w => G.Adj v w
  obtain ⟨S, hSN, hSp⟩ := Finset.exists_subset_card_eq hcard
  have hS_equiv : Fin p ≃ S := (Fintype.equivFinOfCardEq (by simpa using hSp)).symm
  let e : Fin p ↪ Fin n := hS_equiv.toEmbedding.trans (Function.Embedding.subtype _)
  have he_adj : ∀ i : Fin p, G.Adj v (e i) := fun i =>
    (Finset.mem_filter.mp (hSN (hS_equiv i).2)).2
  let H : SimpleGraph (Fin p) := G.comap e
  have hH_cl : H.CliqueFree k := by
    intro t ht
    have hv_not : v ∉ t.map e := by
      intro hm
      obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hm
      exact G.loopless.irrefl v (hi ▸ he_adj i)
    refine hG (insert v (t.map e)) ⟨?_, ?_⟩
    · intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_map, Set.mem_insert_iff, Set.mem_image] at hx hy
      rcases hx with rfl | ⟨i, hi, rfl⟩
      · rcases hy with rfl | ⟨j, hj, rfl⟩
        · exact absurd rfl hxy
        · exact he_adj j
      · rcases hy with rfl | ⟨j, hj, rfl⟩
        · exact G.symm.symm _ _ (he_adj i)
        · exact ht.1 hi hj (fun hij => hxy (congrArg e hij))
    · rw [Finset.card_insert_of_notMem hv_not, Finset.card_map, ht.2]
  have hHc_cl : (Hᶜ).CliqueFree (l + 1) := by
    have emb : H ↪g G := SimpleGraph.Embedding.comap e G
    have embc : (Hᶜ) ↪g (Gᶜ) := (SimpleGraph.Embedding.complEquiv (G := H) (H := G)).toFun emb
    exact SimpleGraph.CliqueFree.comap embc.isContained hGc
  exact hram H ⟨hH_cl, hHc_cl⟩

/-- Symmetric version for non-neighbors of `v`. -/
private lemma not_cliqueFree_of_ge_nonNeighbors {n q k l : ℕ}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hram : IsRamsey q (k + 1) l) (v : Fin n)
    (hcard : q ≤ ((Finset.univ.erase v).filter fun w => ¬ G.Adj v w).card)
    (hG : G.CliqueFree (k + 1)) (hGc : (Gᶜ).CliqueFree (l + 1)) : False := by
  classical
  have hcard' : q ≤ (Finset.univ.filter fun w => (Gᶜ).Adj v w).card := by
    refine le_trans hcard (le_of_eq (congrArg Finset.card ?_))
    ext w
    simp [SimpleGraph.compl_adj, ne_comm]
  exact not_cliqueFree_of_ge_neighbors (G := Gᶜ) (isRamsey_symm hram) v hcard' hGc (by simpa using hG)

/-- Partition of `univ.erase v` into neighbors and non-neighbors of `v`. -/
private lemma card_neighbors_add_nonNeighbors {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) :
    (Finset.univ.filter fun w => G.Adj v w).card +
      ((Finset.univ.erase v).filter fun w => ¬ G.Adj v w).card = n - 1 := by
  have heq : Finset.univ.filter (fun w => G.Adj v w) = (Finset.univ.erase v).filter (fun w => G.Adj v w) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    exact ⟨fun h => ⟨(G.ne_of_adj h).symm, h⟩, fun h => h.2⟩
  have hdisj : Disjoint ((Finset.univ.erase v).filter fun w => G.Adj v w)
      ((Finset.univ.erase v).filter fun w => ¬ G.Adj v w) := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hunion : ((Finset.univ.erase v).filter fun w => G.Adj v w) ∪
      ((Finset.univ.erase v).filter fun w => ¬ G.Adj v w) = Finset.univ.erase v := by
    ext w
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      by_cases hadj : G.Adj v w
      · exact Or.inl ⟨h, hadj⟩
      · exact Or.inr ⟨h, hadj⟩
  rw [heq, ← Finset.card_union_of_disjoint hdisj, hunion,
    Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]

/-- Classical Erdős–Szekeres pigeonhole step: `R(k + 1, l + 1) ≤ p + q`. -/
private lemma isRamsey_add {p q k l : ℕ} (hp : 1 ≤ p)
    (h1 : IsRamsey p k (l + 1)) (h2 : IsRamsey q (k + 1) l) :
    IsRamsey (p + q) (k + 1) (l + 1) := by
  classical
  intro G ⟨hG, hGc⟩
  let v : Fin (p + q) := ⟨0, by omega⟩
  have hsum := card_neighbors_add_nonNeighbors G v
  by_cases hN : p ≤ (Finset.univ.filter fun w => G.Adj v w).card
  · exact not_cliqueFree_of_ge_neighbors h1 v hN hG hGc
  · exact not_cliqueFree_of_ge_nonNeighbors h2 v (by omega) hG hGc

/-- Handshake parity: the sum of degrees in any finite simple graph is even. -/
private lemma even_sum_degrees {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Even (∑ v : Fin n, (Finset.univ.filter fun w => G.Adj v w).card) := by
  classical
  let E : Finset (Fin n × Fin n) := Finset.univ.filter fun p => G.Adj p.1 p.2
  have hsum_eq : ∑ v : Fin n, (Finset.univ.filter fun w => G.Adj v w).card = E.card := by
    have hE : E = Finset.univ.biUnion fun v => (Finset.univ.filter fun w => G.Adj v w).image (Prod.mk v) := by
      ext ⟨u, w⟩
      simp [E]
    rw [hE, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
    · intro u _ v _ huv
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1
      obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hp2
      exact huv (Prod.mk.inj heq).1.symm
  rw [hsum_eq]
  let Elt : Finset (Fin n × Fin n) := E.filter fun p => p.1 < p.2
  let Egt : Finset (Fin n × Fin n) := E.filter fun p => p.2 < p.1
  have hdisj : Disjoint Elt Egt := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact lt_asymm (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hp2).2
  have hunion : Elt ∪ Egt = E := by
    ext p
    simp only [Elt, Egt, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      have hne : p.1 ≠ p.2 := G.ne_of_adj (Finset.mem_filter.mp h).2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨h, hlt⟩
      · exact Or.inr ⟨h, hgt⟩
  have hcard_eq : Egt.card = Elt.card := by
    refine Finset.card_bij (fun p _ => p.swap) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp ⊢
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.symm.symm _ _ (Finset.mem_filter.mp hp.1).2⟩, hp.2⟩
    · intro p₁ _ p₂ _ h
      exact Prod.swap_injective h
    · intro p hp
      rw [Finset.mem_filter] at hp
      refine ⟨p.swap, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, G.symm.symm _ _ (Finset.mem_filter.mp hp.1).2⟩, hp.2⟩, Prod.swap_swap p⟩
  rw [← hunion, Finset.card_union_of_disjoint hdisj, hcard_eq]
  exact ⟨Elt.card, rfl⟩

/-- Even-even handshake refinement: when `p` and `q` are both even and `≥ 2`,
`R(k + 1, l + 1) ≤ p + q - 1`. -/
private lemma isRamsey_add_sub_one_even {p q k l : ℕ} (hp2 : 2 ≤ p) (hq2 : 2 ≤ q)
    (hp_even : Even p) (hq_even : Even q)
    (h1 : IsRamsey p k (l + 1)) (h2 : IsRamsey q (k + 1) l) :
    IsRamsey (p + q - 1) (k + 1) (l + 1) := by
  classical
  intro G ⟨hG, hGc⟩
  have hreg : ∀ v : Fin (p + q - 1), (Finset.univ.filter fun w => G.Adj v w).card = p - 1 := by
    intro v
    have hsum := card_neighbors_add_nonNeighbors G v
    have hN : ¬ p ≤ (Finset.univ.filter fun w => G.Adj v w).card := fun h =>
      not_cliqueFree_of_ge_neighbors h1 v h hG hGc
    have hM : ¬ q ≤ ((Finset.univ.erase v).filter fun w => ¬ G.Adj v w).card := fun h =>
      not_cliqueFree_of_ge_nonNeighbors h2 v h hG hGc
    omega
  have heven := even_sum_degrees G
  have hsum_val : ∑ v : Fin (p + q - 1), (Finset.univ.filter fun w => G.Adj v w).card =
      (p + q - 1) * (p - 1) := by
    simp [hreg]
  rw [hsum_val] at heven
  obtain ⟨a, ha⟩ := hp_even
  obtain ⟨b, hb⟩ := hq_even
  obtain ⟨c, hc⟩ := heven
  have hprod : (2 * (a + b) - 1) * (2 * a - 1) = 2 * c := by
    have h1eq : p + q - 1 = 2 * (a + b) - 1 := by omega
    have h2eq : p - 1 = 2 * a - 1 := by omega
    rw [← h1eq, ← h2eq, hc]; omega
  have hmod : ((2 * (a + b) - 1) * (2 * a - 1)) % 2 = 1 := by
    rw [Nat.mul_mod]
    have h1m : (2 * (a + b) - 1) % 2 = 1 := by omega
    have h2m : (2 * a - 1) % 2 = 1 := by omega
    rw [h1m, h2m]
  omega

/-- Upper bounds for `R(3,3)`, `R(3,4)`, `R(3,5)`, `R(4,4)`. -/
private lemma isRamsey_6_3_3 : IsRamsey 6 3 3 :=
  isRamsey_add (by omega) (isRamsey_two_left 3) (isRamsey_two_right 3)

private lemma isRamsey_9_3_4 : IsRamsey 9 3 4 :=
  isRamsey_add_sub_one_even (p := 4) (q := 6) (by omega) (by omega) ⟨2, rfl⟩ ⟨3, rfl⟩
    (isRamsey_two_left 4) isRamsey_6_3_3

private lemma isRamsey_14_3_5 : IsRamsey 14 3 5 :=
  isRamsey_add (by omega) (isRamsey_two_left 5) isRamsey_9_3_4

private lemma isRamsey_18_4_4 : IsRamsey 18 4 4 :=
  isRamsey_add (by omega) isRamsey_9_3_4 (isRamsey_symm isRamsey_9_3_4)

/-! ### Circulant witness graphs for the lower bounds -/

/-- Cancellation modulo `n` for residues `< n`. -/
private lemma nat_eq_of_add_mod_eq {n a b c : ℕ} (ha : a < n) (hb : b < n)
    (h : (a + c) % n = (b + c) % n) : a = b := by
  have hn : 0 < n := by omega
  have h1 : (a + c % n) % n = (b + c % n) % n := by
    rw [Nat.add_mod_mod, Nat.add_mod_mod]; exact h
  set r := c % n
  have hr : r < n := Nat.mod_lt c hn
  by_cases har : a + r < n
  · by_cases hbr : b + r < n
    · rw [Nat.mod_eq_of_lt har, Nat.mod_eq_of_lt hbr] at h1; omega
    · rw [Nat.mod_eq_of_lt har, Nat.mod_eq_sub_mod (by omega : n ≤ b + r),
        Nat.mod_eq_of_lt (by omega : b + r - n < n)] at h1; omega
  · by_cases hbr : b + r < n
    · rw [Nat.mod_eq_sub_mod (by omega : n ≤ a + r), Nat.mod_eq_of_lt (by omega : a + r - n < n),
        Nat.mod_eq_of_lt hbr] at h1; omega
    · rw [Nat.mod_eq_sub_mod (by omega : n ≤ a + r), Nat.mod_eq_of_lt (by omega : a + r - n < n),
        Nat.mod_eq_sub_mod (by omega : n ≤ b + r), Nat.mod_eq_of_lt (by omega : b + r - n < n)] at h1
      omega

/-- Modular difference `(b - a) mod n` on `Fin n`. -/
private def modDiff {n : ℕ} (a b : Fin n) : ℕ :=
  (b.val + n - a.val) % n

private lemma modDiff_self {n : ℕ} (a : Fin n) : modDiff a a = 0 := by
  unfold modDiff
  have ha : a.val < n := a.isLt
  have : a.val + n - a.val = n := by omega
  rw [this, Nat.mod_self]

private lemma modDiff_eq_zero_iff {n : ℕ} (a b : Fin n) : modDiff a b = 0 ↔ a = b := by
  constructor
  · intro h
    unfold modDiff at h
    have ha := a.isLt; have hb := b.isLt
    have hadd : (b.val + n - a.val + a.val) % n = (0 + a.val) % n := by
      rw [← Nat.mod_add_mod, h]
    have hlhs : b.val + n - a.val + a.val = b.val + n := by omega
    rw [hlhs, Nat.add_mod_right, Nat.zero_add, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hadd
    exact Fin.ext hadd.symm
  · rintro rfl; exact modDiff_self a

private lemma modDiff_zero_left {n : ℕ} (hn : 0 < n) (b : Fin n) :
    modDiff ⟨0, hn⟩ b = b.val := by
  unfold modDiff
  have hb : b.val < n := b.isLt
  have : b.val + n - 0 = b.val + n := by omega
  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hb]

private lemma modDiff_translate {n : ℕ} (a x y : Fin n) :
    modDiff ⟨modDiff a x, Nat.mod_lt _ (Nat.pos_of_ne_zero (by intro h; subst h; exact Fin.elim0 a))⟩
      ⟨modDiff a y, Nat.mod_lt _ (Nat.pos_of_ne_zero (by intro h; subst h; exact Fin.elim0 a))⟩ =
    modDiff x y := by
  unfold modDiff
  have ha := a.isLt; have hx := x.isLt; have hy := y.isLt
  have hpos : 0 < n := by omega
  set dx := (x.val + n - a.val) % n
  set dy := (y.val + n - a.val) % n
  have hdx : dx < n := Nat.mod_lt _ hpos
  have hdy : dy < n := Nat.mod_lt _ hpos
  have h1 : (dx + a.val) % n = x.val := by
    dsimp [dx]
    rw [Nat.mod_add_mod]
    have : x.val + n - a.val + a.val = x.val + n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
  have h2 : (dy + a.val) % n = y.val := by
    dsimp [dy]
    rw [Nat.mod_add_mod]
    have : y.val + n - a.val + a.val = y.val + n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hy]
  have hL : (dy + n - dx + (dx + a.val)) % n = y.val := by
    have : dy + n - dx + (dx + a.val) = dy + a.val + n := by omega
    rw [this, Nat.add_mod_right, h2]
  have hL' : ((dy + n - dx) % n + x.val) % n = y.val := by
    rw [← h1, Nat.mod_add_mod, Nat.add_mod_mod]; exact hL
  have hR' : ((y.val + n - x.val) % n + x.val) % n = y.val := by
    rw [Nat.mod_add_mod]
    have : y.val + n - x.val + x.val = y.val + n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hy]
  exact nat_eq_of_add_mod_eq (Nat.mod_lt _ hpos) (Nat.mod_lt _ hpos) (hL'.trans hR'.symm)

/-- Generic circulant graph on `Fin n` determined by a symmetric predicate `P : ℕ → Prop` with
`¬ P 0`. -/
private def circGraph (n : ℕ) (P : ℕ → Prop)
    (h0 : ¬ P 0)
    (hsym : ∀ a b : Fin n, P (modDiff a b) → P (modDiff b a)) : SimpleGraph (Fin n) where
  Adj a b := P (modDiff a b)
  symm := ⟨fun a b h => hsym a b h⟩
  loopless := ⟨fun a h => h0 (modDiff_self a ▸ h)⟩

/-- Translation automorphism `x ↦ (x - a) mod n` of a circulant graph. -/
private lemma circGraph_translate_clique {n k : ℕ} {P : ℕ → Prop} {h0 hsym}
    {s : Finset (Fin n)} (hs : (circGraph n P h0 hsym).IsNClique k s)
    {a : Fin n} (ha : a ∈ s) :
    let hn : 0 < n := Nat.pos_of_ne_zero (by intro h; subst h; exact Fin.elim0 a)
    ∃ t : Finset (Fin n),
      (circGraph n P h0 hsym).IsNClique k t ∧
      (⟨0, hn⟩ : Fin n) ∈ t ∧
      ∀ x ∈ t, x ≠ ⟨0, hn⟩ → P x.val := by
  classical
  have hn : 0 < n := Nat.pos_of_ne_zero (by intro h; subst h; exact Fin.elim0 a)
  let f : Fin n → Fin n := fun x => ⟨modDiff a x, Nat.mod_lt _ hn⟩
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have htr : modDiff (f x) (f y) = modDiff x y := modDiff_translate a x y
    rw [hxy, modDiff_self] at htr
    exact (modDiff_eq_zero_iff x y).mp htr.symm
  refine ⟨s.image f, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro u hu v hv huv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
    have hxy : x ≠ y := fun h => huv (congrArg f h)
    show P (modDiff (f x) (f y))
    rw [modDiff_translate]
    exact hs.1 hx hy hxy
  · rw [Finset.card_image_of_injective _ hf_inj, hs.2]
  · refine Finset.mem_image.mpr ⟨a, ha, ?_⟩
    exact Fin.ext (modDiff_self a)
  · intro x hx hne
    have hadj : (circGraph n P h0 hsym).Adj ⟨0, hn⟩ x := by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      have hya : a ≠ y := fun h => hne (Fin.ext (by dsimp [f]; rw [← h, modDiff_self]))
      show P (modDiff ⟨0, hn⟩ (f y))
      rw [modDiff_zero_left]
      exact hs.1 ha hy hya
    change P (modDiff ⟨0, hn⟩ x) at hadj
    rwa [modDiff_zero_left] at hadj

/-- Same translation lemma for the complement of a circulant graph. -/
private lemma circGraph_compl_translate_clique {n k : ℕ} {P : ℕ → Prop} {h0 hsym}
    {s : Finset (Fin n)} (hs : ((circGraph n P h0 hsym)ᶜ).IsNClique k s)
    {a : Fin n} (ha : a ∈ s) :
    let hn : 0 < n := Nat.pos_of_ne_zero (by intro h; subst h; exact Fin.elim0 a)
    ∃ t : Finset (Fin n),
      ((circGraph n P h0 hsym)ᶜ).IsNClique k t ∧
      (⟨0, hn⟩ : Fin n) ∈ t ∧
      ∀ x ∈ t, x ≠ ⟨0, hn⟩ → ¬ P x.val := by
  classical
  have hn : 0 < n := Nat.pos_of_ne_zero (by intro h; subst h; exact Fin.elim0 a)
  let f : Fin n → Fin n := fun x => ⟨modDiff a x, Nat.mod_lt _ hn⟩
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have htr : modDiff (f x) (f y) = modDiff x y := modDiff_translate a x y
    rw [hxy, modDiff_self] at htr
    exact (modDiff_eq_zero_iff x y).mp htr.symm
  refine ⟨s.image f, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro u hu v hv huv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
    have hxy : x ≠ y := fun h => huv (congrArg f h)
    refine ⟨huv, ?_⟩
    show ¬ P (modDiff (f x) (f y))
    rw [modDiff_translate]
    exact (hs.1 hx hy hxy).2
  · rw [Finset.card_image_of_injective _ hf_inj, hs.2]
  · refine Finset.mem_image.mpr ⟨a, ha, Fin.ext (modDiff_self a)⟩
  · intro x hx hne
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    have hya : a ≠ y := fun h => hne (Fin.ext (by dsimp [f]; rw [← h, modDiff_self]))
    exact (hs.1 ha hy hya).2

/-! #### Lower bound `R(3, 3) > 5` via `C₅ = Circ(5; {1, 4})` -/

private lemma lb_3_3 : ∃ G : SimpleGraph (Fin 5), G.CliqueFree 3 ∧ (Gᶜ).CliqueFree 3 := by
  let P : ℕ → Prop := fun d => d = 1 ∨ d = 4
  have h0 : ¬ P 0 := by omega
  have hsym : ∀ a b : Fin 5, P (modDiff a b) → P (modDiff b a) := by
    intro a b h; unfold modDiff at h ⊢; have := a.isLt; have := b.isLt; omega
  let G := circGraph 5 P h0 hsym
  refine ⟨G, ?_, ?_⟩
  · intro s hs
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < s.card by rw [hs.2]; omega)
    obtain ⟨t, ht, h0t, hP⟩ := circGraph_translate_clique hs ha
    have h2 : (t.erase ⟨0, by omega⟩).card = 2 := by rw [Finset.card_erase_of_mem h0t, ht.2]
    obtain ⟨x, y, hxy, heq⟩ := Finset.card_eq_two.mp h2
    have hx_er : x ∈ t.erase ⟨0, by omega⟩ := heq ▸ Finset.mem_insert_self x {y}
    have hy_er : y ∈ t.erase ⟨0, by omega⟩ := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
    have hxP := hP x (Finset.mem_erase.mp hx_er).2 (Finset.mem_erase.mp hx_er).1
    have hyP := hP y (Finset.mem_erase.mp hy_er).2 (Finset.mem_erase.mp hy_er).1
    have hadj : P (modDiff x y) := ht.1 (Finset.mem_erase.mp hx_er).2 (Finset.mem_erase.mp hy_er).2 hxy
    have hne : x.val ≠ y.val := fun h => hxy (Fin.ext h)
    unfold modDiff at hadj; omega
  · intro s hs
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < s.card by rw [hs.2]; omega)
    obtain ⟨t, ht, h0t, hnotP⟩ := circGraph_compl_translate_clique hs ha
    have h2 : (t.erase ⟨0, by omega⟩).card = 2 := by rw [Finset.card_erase_of_mem h0t, ht.2]
    obtain ⟨x, y, hxy, heq⟩ := Finset.card_eq_two.mp h2
    have hx_er : x ∈ t.erase ⟨0, by omega⟩ := heq ▸ Finset.mem_insert_self x {y}
    have hy_er : y ∈ t.erase ⟨0, by omega⟩ := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
    have hx_ne0 : x.val ≠ 0 := fun h => (Finset.mem_erase.mp hx_er).1 (Fin.ext h)
    have hy_ne0 : y.val ≠ 0 := fun h => (Finset.mem_erase.mp hy_er).1 (Fin.ext h)
    have hxP := hnotP x (Finset.mem_erase.mp hx_er).2 (Finset.mem_erase.mp hx_er).1
    have hyP := hnotP y (Finset.mem_erase.mp hy_er).2 (Finset.mem_erase.mp hy_er).1
    have hnad : ¬ P (modDiff x y) := (ht.1 (Finset.mem_erase.mp hx_er).2 (Finset.mem_erase.mp hy_er).2 hxy).2
    have hne : x.val ≠ y.val := fun h => hxy (Fin.ext h)
    have := x.isLt; have := y.isLt
    unfold modDiff at hnad; omega

/-! #### Lower bound `R(3, 4) > 8` via `Circ(8; {1, 4, 7})` -/

private lemma lb_3_4 : ∃ G : SimpleGraph (Fin 8), G.CliqueFree 3 ∧ (Gᶜ).CliqueFree 4 := by
  let P : ℕ → Prop := fun d => d = 1 ∨ d = 4 ∨ d = 7
  have h0 : ¬ P 0 := by omega
  have hsym : ∀ a b : Fin 8, P (modDiff a b) → P (modDiff b a) := by
    intro a b h; unfold modDiff at h ⊢; have := a.isLt; have := b.isLt; omega
  let G := circGraph 8 P h0 hsym
  refine ⟨G, ?_, ?_⟩
  · intro s hs
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < s.card by rw [hs.2]; omega)
    obtain ⟨t, ht, h0t, hP⟩ := circGraph_translate_clique hs ha
    have h2 : (t.erase ⟨0, by omega⟩).card = 2 := by rw [Finset.card_erase_of_mem h0t, ht.2]
    obtain ⟨x, y, hxy, heq⟩ := Finset.card_eq_two.mp h2
    have hx_er : x ∈ t.erase ⟨0, by omega⟩ := heq ▸ Finset.mem_insert_self x {y}
    have hy_er : y ∈ t.erase ⟨0, by omega⟩ := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
    have hxP := hP x (Finset.mem_erase.mp hx_er).2 (Finset.mem_erase.mp hx_er).1
    have hyP := hP y (Finset.mem_erase.mp hy_er).2 (Finset.mem_erase.mp hy_er).1
    have hadj : P (modDiff x y) := ht.1 (Finset.mem_erase.mp hx_er).2 (Finset.mem_erase.mp hy_er).2 hxy
    have hne : x.val ≠ y.val := fun h => hxy (Fin.ext h)
    unfold modDiff at hadj; omega
  · intro s hs
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < s.card by rw [hs.2]; omega)
    obtain ⟨t, ht, h0t, hnotP⟩ := circGraph_compl_translate_clique hs ha
    set r := t.erase ⟨0, by omega⟩
    have hr3 : r.card = 3 := by rw [Finset.card_erase_of_mem h0t, ht.2]
    let B1 : Finset (Fin 8) := {⟨2, by omega⟩, ⟨3, by omega⟩}
    let B2 : Finset (Fin 8) := {⟨5, by omega⟩, ⟨6, by omega⟩}
    have hsub : r ⊆ B1 ∪ B2 := by
      intro x hx
      have hx_ne0 : x.val ≠ 0 := fun h => (Finset.mem_erase.mp hx).1 (Fin.ext h)
      have hnp := hnotP x (Finset.mem_erase.mp hx).2 (Finset.mem_erase.mp hx).1
      have hlt := x.isLt
      simp only [B1, B2, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      omega
    have hpair_le1 : ∀ u v : Fin 8, P (modDiff u v) → (r ∩ {u, v}).card ≤ 1 := by
      intro u v huv
      by_contra hgt
      have hge2 : 2 ≤ (r ∩ {u, v}).card := by omega
      have hle2 : (r ∩ {u, v}).card ≤ 2 := le_trans (Finset.card_le_card Finset.inter_subset_right) Finset.card_le_two
      have heq2 : (r ∩ {u, v}).card = 2 := by omega
      have huv_ne : u ≠ v := fun h => h0 (by rw [h, modDiff_self] at huv; exact huv)
      have heq : r ∩ {u, v} = {u, v} :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [Finset.card_pair huv_ne, heq2])
      have hu_r : u ∈ r := (Finset.mem_inter.mp (heq ▸ Finset.mem_insert_self u {v})).1
      have hv_r : v ∈ r := (Finset.mem_inter.mp (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))).1
      exact (ht.1 (Finset.mem_erase.mp hu_r).2 (Finset.mem_erase.mp hv_r).2 huv_ne).2 huv
    have h1 : (r ∩ B1).card ≤ 1 := hpair_le1 ⟨2, by omega⟩ ⟨3, by omega⟩ (by dsimp [P, modDiff]; omega)
    have h2 : (r ∩ B2).card ≤ 1 := hpair_le1 ⟨5, by omega⟩ ⟨6, by omega⟩ (by dsimp [P, modDiff]; omega)
    have hcard : r.card ≤ (r ∩ B1).card + (r ∩ B2).card := by
      calc r.card = (r ∩ (B1 ∪ B2)).card := by rw [Finset.inter_eq_left.mpr hsub]
        _ = (r ∩ B1 ∪ r ∩ B2).card := by rw [Finset.inter_union_distrib_left]
        _ ≤ (r ∩ B1).card + (r ∩ B2).card := Finset.card_union_le _ _
    omega

/-! #### Lower bound `R(3, 5) > 13` via `Circ(13; {1, 5, 8, 12})` -/

private lemma lb_3_5 : ∃ G : SimpleGraph (Fin 13), G.CliqueFree 3 ∧ (Gᶜ).CliqueFree 5 := by
  let P : ℕ → Prop := fun d => d = 1 ∨ d = 5 ∨ d = 8 ∨ d = 12
  have h0 : ¬ P 0 := by omega
  have hsym : ∀ a b : Fin 13, P (modDiff a b) → P (modDiff b a) := by
    intro a b h; unfold modDiff at h ⊢; have := a.isLt; have := b.isLt; omega
  let G := circGraph 13 P h0 hsym
  refine ⟨G, ?_, ?_⟩
  · intro s hs
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < s.card by rw [hs.2]; omega)
    obtain ⟨t, ht, h0t, hP⟩ := circGraph_translate_clique hs ha
    have h2 : (t.erase ⟨0, by omega⟩).card = 2 := by rw [Finset.card_erase_of_mem h0t, ht.2]
    obtain ⟨x, y, hxy, heq⟩ := Finset.card_eq_two.mp h2
    have hx_er : x ∈ t.erase ⟨0, by omega⟩ := heq ▸ Finset.mem_insert_self x {y}
    have hy_er : y ∈ t.erase ⟨0, by omega⟩ := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
    have hxP := hP x (Finset.mem_erase.mp hx_er).2 (Finset.mem_erase.mp hx_er).1
    have hyP := hP y (Finset.mem_erase.mp hy_er).2 (Finset.mem_erase.mp hy_er).1
    have hadj : P (modDiff x y) := ht.1 (Finset.mem_erase.mp hx_er).2 (Finset.mem_erase.mp hy_er).2 hxy
    have hne : x.val ≠ y.val := fun h => hxy (Fin.ext h)
    unfold modDiff at hadj; omega
  · intro s hs
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < s.card by rw [hs.2]; omega)
    obtain ⟨t, ht, h0t, hnotP⟩ := circGraph_compl_translate_clique hs ha
    set r := t.erase ⟨0, by omega⟩
    have hr4 : r.card = 4 := by rw [Finset.card_erase_of_mem h0t, ht.2]
    have hnot_both : ∀ u v : Fin 13, P (modDiff u v) → u ∈ r → v ∈ r → False := fun u v huv hu hv =>
      (ht.1 (Finset.mem_erase.mp hu).2 (Finset.mem_erase.mp hv).2
        (fun h => h0 (by rw [h, modDiff_self] at huv; exact huv))).2 huv
    have hpair_le1 : ∀ u v : Fin 13, P (modDiff u v) → (r ∩ {u, v}).card ≤ 1 := by
      intro u v huv
      by_contra hgt
      have hge2 : 2 ≤ (r ∩ {u, v}).card := by omega
      have hle2 : (r ∩ {u, v}).card ≤ 2 := le_trans (Finset.card_le_card Finset.inter_subset_right) Finset.card_le_two
      have huv_ne : u ≠ v := fun h => h0 (by rw [h, modDiff_self] at huv; exact huv)
      have heq : r ∩ {u, v} = {u, v} :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [Finset.card_pair huv_ne]; omega)
      exact hnot_both u v huv
        (Finset.mem_inter.mp (heq ▸ Finset.mem_insert_self u {v})).1
        (Finset.mem_inter.mp (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))).1
    let A1 : Finset (Fin 13) := {⟨2, by omega⟩, ⟨3, by omega⟩}
    let A2 : Finset (Fin 13) := {⟨4, by omega⟩, ⟨9, by omega⟩}
    let A3 : Finset (Fin 13) := {⟨6, by omega⟩, ⟨7, by omega⟩}
    let A4 : Finset (Fin 13) := {⟨10, by omega⟩, ⟨11, by omega⟩}
    have hsub : r ⊆ A1 ∪ A2 ∪ A3 ∪ A4 := by
      intro x hx
      have hx_ne0 : x.val ≠ 0 := fun h => (Finset.mem_erase.mp hx).1 (Fin.ext h)
      have hnp := hnotP x (Finset.mem_erase.mp hx).2 (Finset.mem_erase.mp hx).1
      have hlt := x.isLt
      simp only [A1, A2, A3, A4, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      omega
    have hc1 : (r ∩ A1).card ≤ 1 := hpair_le1 ⟨2, by omega⟩ ⟨3, by omega⟩ (by dsimp [P, modDiff]; omega)
    have hc2 : (r ∩ A2).card ≤ 1 := hpair_le1 ⟨4, by omega⟩ ⟨9, by omega⟩ (by dsimp [P, modDiff]; omega)
    have hc3 : (r ∩ A3).card ≤ 1 := hpair_le1 ⟨6, by omega⟩ ⟨7, by omega⟩ (by dsimp [P, modDiff]; omega)
    have hc4 : (r ∩ A4).card ≤ 1 := hpair_le1 ⟨10, by omega⟩ ⟨11, by omega⟩ (by dsimp [P, modDiff]; omega)
    have hsum : r.card ≤ (r ∩ A1).card + (r ∩ A2).card + (r ∩ A3).card + (r ∩ A4).card := by
      have hU : r = (r ∩ A1 ∪ r ∩ A2) ∪ r ∩ A3 ∪ r ∩ A4 := by
        calc r = r ∩ (A1 ∪ A2 ∪ A3 ∪ A4) := (Finset.inter_eq_left.mpr hsub).symm
          _ = (r ∩ A1 ∪ r ∩ A2) ∪ r ∩ A3 ∪ r ∩ A4 := by
              rw [Finset.inter_union_distrib_left, Finset.inter_union_distrib_left,
                Finset.inter_union_distrib_left]
      have h1 := Finset.card_union_le ((r ∩ A1 ∪ r ∩ A2) ∪ r ∩ A3) (r ∩ A4)
      have h2 := Finset.card_union_le (r ∩ A1 ∪ r ∩ A2) (r ∩ A3)
      have h3 := Finset.card_union_le (r ∩ A1) (r ∩ A2)
      rw [← hU] at h1
      omega
    have hmem_pair : ∀ {u v : Fin 13}, 1 ≤ (r ∩ {u, v}).card → u ∈ r ∨ v ∈ r := fun {u v} h => by
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (show 0 < (r ∩ {u, v}).card by omega)
      rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw.2 with rfl | rfl
      · exact Or.inl hw.1
      · exact Or.inr hw.1
    have hm1 : (⟨2, by omega⟩ : Fin 13) ∈ r ∨ ⟨3, by omega⟩ ∈ r := hmem_pair (by change 1 ≤ (r ∩ A1).card; omega)
    have hm2 : (⟨4, by omega⟩ : Fin 13) ∈ r ∨ ⟨9, by omega⟩ ∈ r := hmem_pair (by change 1 ≤ (r ∩ A2).card; omega)
    have hm3 : (⟨6, by omega⟩ : Fin 13) ∈ r ∨ ⟨7, by omega⟩ ∈ r := hmem_pair (by change 1 ≤ (r ∩ A3).card; omega)
    have hm4 : (⟨10, by omega⟩ : Fin 13) ∈ r ∨ ⟨11, by omega⟩ ∈ r := hmem_pair (by change 1 ≤ (r ∩ A4).card; omega)
    rcases hm2 with h4 | h9
    · have h2 : (⟨2, by omega⟩ : Fin 13) ∈ r :=
        hm1.resolve_right (fun h3 => hnot_both ⟨3, by omega⟩ ⟨4, by omega⟩ (by dsimp [P, modDiff]; omega) h3 h4)
      have h6 : (⟨6, by omega⟩ : Fin 13) ∈ r :=
        hm3.resolve_right (fun h7 => hnot_both ⟨2, by omega⟩ ⟨7, by omega⟩ (by dsimp [P, modDiff]; omega) h2 h7)
      have h10 : (⟨10, by omega⟩ : Fin 13) ∈ r :=
        hm4.resolve_right (fun h11 => hnot_both ⟨6, by omega⟩ ⟨11, by omega⟩ (by dsimp [P, modDiff]; omega) h6 h11)
      exact hnot_both ⟨2, by omega⟩ ⟨10, by omega⟩ (by dsimp [P, modDiff]; omega) h2 h10
    · have h11 : (⟨11, by omega⟩ : Fin 13) ∈ r :=
        hm4.resolve_left (fun h10 => hnot_both ⟨9, by omega⟩ ⟨10, by omega⟩ (by dsimp [P, modDiff]; omega) h9 h10)
      have h7 : (⟨7, by omega⟩ : Fin 13) ∈ r :=
        hm3.resolve_left (fun h6 => hnot_both ⟨6, by omega⟩ ⟨11, by omega⟩ (by dsimp [P, modDiff]; omega) h6 h11)
      have h3 : (⟨3, by omega⟩ : Fin 13) ∈ r :=
        hm1.resolve_left (fun h2 => hnot_both ⟨2, by omega⟩ ⟨7, by omega⟩ (by dsimp [P, modDiff]; omega) h2 h7)
      exact hnot_both ⟨3, by omega⟩ ⟨11, by omega⟩ (by dsimp [P, modDiff]; omega) h3 h11

/-! #### Lower bound `R(4, 4) > 17` via the self-complementary Paley graph `P(17)` -/

private def isQR17 (d : ℕ) : Prop :=
  d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8 ∨ d = 9 ∨ d = 13 ∨ d = 15 ∨ d = 16

private lemma mul_modDiff_17 (c : ℕ) (a b : Fin 17) :
    modDiff ⟨(c * a.val) % 17, Nat.mod_lt _ (by omega)⟩
      ⟨(c * b.val) % 17, Nat.mod_lt _ (by omega)⟩ =
    (c * modDiff a b) % 17 := by
  unfold modDiff
  have ha := a.isLt; have hb := b.isLt
  have h1 : (c * b.val % 17 + 17 - c * a.val % 17 + c * a.val % 17) % 17 = (c * b.val) % 17 := by
    have : c * b.val % 17 + 17 - c * a.val % 17 + c * a.val % 17 = c * b.val % 17 + 17 := by omega
    rw [this, Nat.add_mod_right, Nat.mod_mod]
  have h2 : (c * ((b.val + 17 - a.val) % 17) + c * a.val) % 17 = (c * b.val) % 17 := by
    rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod, ← Nat.mul_add]
    have : b.val + 17 - a.val + a.val = b.val + 17 := by omega
    rw [this, Nat.mul_add, Nat.add_mod, Nat.mul_mod_left, Nat.add_zero, Nat.mod_mod]
  set L := (c * b.val % 17 + 17 - c * a.val % 17) % 17
  set R := (c * ((b.val + 17 - a.val) % 17)) % 17
  have hL : (L + c * a.val % 17) % 17 = (c * b.val) % 17 := by
    dsimp [L]; rw [Nat.mod_add_mod]; exact h1
  have hR : (R + c * a.val % 17) % 17 = (c * b.val) % 17 := by
    dsimp [R]; rw [Nat.mod_add_mod, Nat.add_mod_mod]; exact h2
  exact nat_eq_of_add_mod_eq (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (hL.trans hR.symm)

private lemma lb_4_4 : ∃ G : SimpleGraph (Fin 17), G.CliqueFree 4 ∧ (Gᶜ).CliqueFree 4 := by
  have h0 : ¬ isQR17 0 := by unfold isQR17; omega
  have hsym : ∀ a b : Fin 17, isQR17 (modDiff a b) → isQR17 (modDiff b a) := by
    intro a b h; unfold isQR17 modDiff at h ⊢; have := a.isLt; have := b.isLt; omega
  let G := circGraph 17 isQR17 h0 hsym
  have hQR_mul : ∀ c d : ℕ, isQR17 c → isQR17 d → isQR17 ((c * d) % 17) := by
    intro c d hc hd
    unfold isQR17 at hc hd ⊢
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hG_cf : G.CliqueFree 4 := by
    intro s hs
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < s.card by rw [hs.2]; omega)
    obtain ⟨t, ht, h0t, hP⟩ := circGraph_translate_clique hs ha
    have h3 : (t.erase ⟨0, by omega⟩).card = 3 := by rw [Finset.card_erase_of_mem h0t, ht.2]
    obtain ⟨x, hx_er⟩ := Finset.card_pos.mp (show 0 < (t.erase ⟨0, by omega⟩).card by omega)
    have hx_ne0 : x ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp hx_er).1
    have hx_t : x ∈ t := (Finset.mem_erase.mp hx_er).2
    have hx_QR : isQR17 x.val := hP x hx_t hx_ne0
    have hinv_ex : ∃ c : ℕ, isQR17 c ∧ (c * x.val) % 17 = 1 := by
      unfold isQR17 at hx_QR ⊢
      rcases hx_QR with h | h | h | h | h | h | h | h
      · exact ⟨1, Or.inl rfl, by omega⟩
      · exact ⟨9, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), by omega⟩
      · exact ⟨13, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), by omega⟩
      · exact ⟨15, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))), by omega⟩
      · exact ⟨2, Or.inr (Or.inl rfl), by omega⟩
      · exact ⟨4, Or.inr (Or.inr (Or.inl rfl)), by omega⟩
      · exact ⟨8, Or.inr (Or.inr (Or.inr (Or.inl rfl))), by omega⟩
      · exact ⟨16, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))), by omega⟩
    obtain ⟨c, hc_QR, hcx⟩ := hinv_ex
    let g : Fin 17 → Fin 17 := fun y => ⟨(c * y.val) % 17, Nat.mod_lt _ (by omega)⟩
    have hg_inj : Function.Injective g := by
      intro u v huv
      have heq : (c * u.val) % 17 = (c * v.val) % 17 := congrArg Fin.val huv
      have hu := u.isLt; have hv := v.isLt
      have hc' : isQR17 c := hc_QR
      unfold isQR17 at hc'
      rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Fin.ext (by omega)
    have h2 : ((t.erase ⟨0, by omega⟩).erase x).card = 2 := by
      rw [Finset.card_erase_of_mem hx_er, h3]
    obtain ⟨y₁, y₂, hy₁₂, heq2⟩ := Finset.card_eq_two.mp h2
    have hy₁_mem : y₁ ∈ (t.erase ⟨0, by omega⟩).erase x := heq2 ▸ Finset.mem_insert_self y₁ {y₂}
    have hy₂_mem : y₂ ∈ (t.erase ⟨0, by omega⟩).erase x := heq2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y₂)
    have hy₁_t : y₁ ∈ t := (Finset.mem_erase.mp (Finset.mem_erase.mp hy₁_mem).2).2
    have hy₂_t : y₂ ∈ t := (Finset.mem_erase.mp (Finset.mem_erase.mp hy₂_mem).2).2
    have hy₁_ne0 : y₁ ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp (Finset.mem_erase.mp hy₁_mem).2).1
    have hy₂_ne0 : y₂ ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp (Finset.mem_erase.mp hy₂_mem).2).1
    have hy₁_nex : y₁ ≠ x := (Finset.mem_erase.mp hy₁_mem).1
    have hy₂_nex : y₂ ≠ x := (Finset.mem_erase.mp hy₂_mem).1
    have hu_QR : isQR17 (g y₁).val := hQR_mul c y₁.val hc_QR (hP y₁ hy₁_t hy₁_ne0)
    have hv_QR : isQR17 (g y₂).val := hQR_mul c y₂.val hc_QR (hP y₂ hy₂_t hy₂_ne0)
    have hgx : g x = ⟨1, by omega⟩ := Fin.ext hcx
    have hu1_QR : isQR17 (modDiff ⟨1, by omega⟩ (g y₁)) := by
      rw [← hgx, mul_modDiff_17]
      exact hQR_mul c (modDiff x y₁) hc_QR (ht.1 hx_t hy₁_t hy₁_nex.symm)
    have hv1_QR : isQR17 (modDiff ⟨1, by omega⟩ (g y₂)) := by
      rw [← hgx, mul_modDiff_17]
      exact hQR_mul c (modDiff x y₂) hc_QR (ht.1 hx_t hy₂_t hy₂_nex.symm)
    have huv_QR : isQR17 (modDiff (g y₁) (g y₂)) := by
      rw [mul_modDiff_17]
      exact hQR_mul c (modDiff y₁ y₂) hc_QR (ht.1 hy₁_t hy₂_t hy₁₂)
    have huv_ne : (g y₁).val ≠ (g y₂).val := fun h => hy₁₂ (hg_inj (Fin.ext h))
    set u := (g y₁).val
    set v := (g y₂).val
    unfold isQR17 at hu_QR hv_QR hu1_QR hv1_QR huv_QR
    unfold modDiff at hu1_QR hv1_QR huv_QR
    change (u + 17 - 1) % 17 = 1 ∨ (u + 17 - 1) % 17 = 2 ∨ (u + 17 - 1) % 17 = 4 ∨
      (u + 17 - 1) % 17 = 8 ∨ (u + 17 - 1) % 17 = 9 ∨ (u + 17 - 1) % 17 = 13 ∨
      (u + 17 - 1) % 17 = 15 ∨ (u + 17 - 1) % 17 = 16 at hu1_QR
    change (v + 17 - 1) % 17 = 1 ∨ (v + 17 - 1) % 17 = 2 ∨ (v + 17 - 1) % 17 = 4 ∨
      (v + 17 - 1) % 17 = 8 ∨ (v + 17 - 1) % 17 = 9 ∨ (v + 17 - 1) % 17 = 13 ∨
      (v + 17 - 1) % 17 = 15 ∨ (v + 17 - 1) % 17 = 16 at hv1_QR
    change (v + 17 - u) % 17 = 1 ∨ (v + 17 - u) % 17 = 2 ∨ (v + 17 - u) % 17 = 4 ∨
      (v + 17 - u) % 17 = 8 ∨ (v + 17 - u) % 17 = 9 ∨ (v + 17 - u) % 17 = 13 ∨
      (v + 17 - u) % 17 = 15 ∨ (v + 17 - u) % 17 = 16 at huv_QR
    have hu_3 : u = 2 ∨ u = 9 ∨ u = 16 := by
      rcases hu_QR with h | h | h | h | h | h | h | h <;> rw [h] at hu1_QR <;> omega
    have hv_3 : v = 2 ∨ v = 9 ∨ v = 16 := by
      rcases hv_QR with h | h | h | h | h | h | h | h <;> rw [h] at hv1_QR <;> omega
    rcases hu_3 with hu | hu | hu <;> rcases hv_3 with hv | hv | hv <;> rw [hu, hv] at huv_QR huv_ne <;> omega
  -- Complement `Gᶜ` is isomorphic to `G` via `x ↦ 3 * x mod 17`!
  have hGc_cf : (Gᶜ).CliqueFree 4 := by
    let φ : Fin 17 → Fin 17 := fun x => ⟨(3 * x.val) % 17, Nat.mod_lt _ (by omega)⟩
    have hφ_inj : Function.Injective φ := by
      intro u v huv
      have heq : (3 * u.val) % 17 = (3 * v.val) % 17 := congrArg Fin.val huv
      have hu := u.isLt; have hv := v.isLt
      exact Fin.ext (by omega)
    have h3_nonQR : ∀ d : ℕ, d < 17 → d ≠ 0 → ¬ isQR17 d → isQR17 ((3 * d) % 17) := by
      intro d hd hne hnot
      unfold isQR17 at hnot ⊢
      have hcases : d = 3 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 14 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    intro s hs
    refine hG_cf (s.image φ) ⟨?_, ?_⟩
    · intro u hu v hv huv
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
      have hxy : x ≠ y := fun h => huv (congrArg φ h)
      have hnot : ¬ isQR17 (modDiff x y) := (hs.1 hx hy hxy).2
      have hmd_ne0 : modDiff x y ≠ 0 := fun h => hxy ((modDiff_eq_zero_iff x y).mp h)
      show isQR17 (modDiff (φ x) (φ y))
      rw [mul_modDiff_17]
      exact h3_nonQR (modDiff x y) (Nat.mod_lt _ (by omega)) hmd_ne0 hnot
    · rw [Finset.card_image_of_injective _ hφ_inj, hs.2]
  exact ⟨G, hG_cf, hGc_cf⟩

end Helpers

/-- $R(3,3) = 6$. -/
theorem ramsey_number_three_three : R(3, 3) = 6 :=
  classicalRamsey_eq_of_bounds isRamsey_6_3_3 lb_3_3 (by omega)

/-- $R(3,4) = 9$. -/
theorem ramsey_number_three_four : R(3, 4) = 9 :=
  classicalRamsey_eq_of_bounds isRamsey_9_3_4 lb_3_4 (by omega)

/-- $R(3,5) = 14$. -/
theorem ramsey_number_three_five : R(3, 5) = 14 :=
  classicalRamsey_eq_of_bounds isRamsey_14_3_5 lb_3_5 (by omega)

/-- The diagonal Ramsey number $R(4,4) = 18$. -/
theorem ramsey_number_four_four : R(4, 4) = 18 :=
  classicalRamsey_eq_of_bounds isRamsey_18_4_4 lb_4_4 (by omega)

end RamseyNumbers
