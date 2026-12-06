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
public import FormalConjecturesProofs.VizingClarkSuenFC

@[expose] public section

/-!
# Independent Domination of Graphs with Bounded Maximum Degree

This file proves both `category research solved` theorems from
`FormalConjectures/Arxiv/2107.00295/IndependentDomination.lean` (Cho, Kim, Kim, and Oum,
*Independent domination of graphs with bounded maximum degree*, J. Combin. Theory Ser. B
**158** (2023), 341–352, Corollary 1.3; `arXiv:2202.09594`):

* `Arxiv.«2107.00295».independentDominationEven`
* `Arxiv.«2107.00295».independentDominationOdd`

## Proof overview

Both inequalities are special cases of the unified bound
$$M(\Delta) \cdot i(G) \le (M(\Delta) - \Delta) \cdot |V(G)|, \qquad M(\Delta) = \lfloor (\Delta + 2)^2 / 4 \rfloor,$$
valid for every isolate-free finite graph $G$ of maximum degree at most $\Delta \ge 1$.
We prove this directly in three self-contained steps:

1. **Leaf-pruning reduction (Cho–Kim–Kim–Oum Lemma 2.1):** Whenever a vertex $w$ of degree
   $\ge 2$ has no neighbor of degree $1$, deleting all but one incident edge of $w$ keeps the
   graph isolate-free, does not increase maximum degree, strictly decreases the edge count,
   and does not decrease the independent domination number. Inducting on the edge count
   reduces to a graph $H$ in which every vertex of degree $\ge 2$ has at least one neighbor
   of degree $1$.
2. **Partition and weighted Caro–Wei:** Partition $V(H) = X_0 \sqcup Y \sqcup X_1$, where $Y$
   is the set of vertices of degree $\ge 2$, $X_1$ is the set of leaves attached to $Y$, and
   $X_0$ is the union of isolated edges. On $X_0$, any maximal independent set $S_0$ satisfies
   $2 |S_0| = |X_0|$. On $Y$, applying weighted Caro–Wei with weights $\ell(y) - 1$ (where
   $\ell(y) \ge 1$ is the number of leaf neighbors of $y$) produces an independent set
   $I \subseteq Y$ whose extension $S_1 = I \cup \bigcup_{y \in Y \setminus I} L(y)$ satisfies
   $|S_1| \le \sum_{y \in Y} \frac{\ell(y) r(y) + 1}{r(y) + 1}$.
3. **Quadratic bound:** Since $r(y) + \ell(y) = d_H(y) \le \Delta$, AM–GM and monotonicity of
   $M(d)/d$ give $\Delta (r + 1)(\ell + 1) \le M(\Delta)(r + \ell)$, which yields
   $M(\Delta) |S_1| \le (M(\Delta) - \Delta)(|Y| + |X_1|)$ and hence the unified bound.
-/

namespace SimpleGraph

variable {α : Type*} {G : SimpleGraph α} [Fintype α] [DecidableEq α]

@[mk_iff]
structure IsNIndepDominatingSet (n : ℕ) (D : Finset α) : Prop where
  isIndep : G.IsIndepSet D
  isDominating : G.IsDominating D
  card_eq : D.card = n

noncomputable def indepDominationNumber (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ D : Finset α, G.IsNIndepDominatingSet n D}

end SimpleGraph

namespace Arxiv.«2107.00295»

/-! ### Section 1: Basic independent domination lemmas -/

private lemma indepDominationNumber_le_card {V : Type*} (G : SimpleGraph V) {S : Finset V}
    (hIndep : G.IsIndepSet (S : Set V)) (hDom : G.IsDominating (S : Set V)) :
    G.indepDominationNumber ≤ S.card :=
  Nat.sInf_le ⟨S, ⟨hIndep, hDom, rfl⟩⟩

private lemma exists_max_indep_in_finset {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (U : Finset V) :
    ∃ S ⊆ U, G.IsIndepSet (S : Set V) ∧
      ∀ v ∈ U, v ∈ S ∨ ∃ w ∈ S, G.Adj v w := by
  classical
  let 𝒜 : Finset (Finset V) := U.powerset.filter (fun S => G.IsIndepSet (S : Set V))
  have hne : 𝒜.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset U), ?_⟩⟩
    simp [SimpleGraph.IsIndepSet]
  obtain ⟨S, hSmem, hSmax⟩ := Finset.exists_max_image 𝒜 Finset.card hne
  obtain ⟨hSU, hSindep⟩ := Finset.mem_filter.mp hSmem
  have hSU' : S ⊆ U := Finset.mem_powerset.mp hSU
  refine ⟨S, hSU', hSindep, fun v hvU => ?_⟩
  by_cases hvS : v ∈ S
  · exact Or.inl hvS
  · by_cases hadj : ∃ w ∈ S, G.Adj v w
    · exact Or.inr hadj
    · exfalso
      push Not at hadj
      have hins_sub : insert v S ⊆ U := Finset.insert_subset_iff.mpr ⟨hvU, hSU'⟩
      have hins_indep : G.IsIndepSet ((insert v S : Finset V) : Set V) := by
        intro x hx y hy hxy
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
        rcases hx with rfl | hx <;> rcases hy with rfl | hy
        · exact (hxy rfl).elim
        · exact hadj y hy
        · exact fun h => hadj x hx h.symm
        · exact hSindep hx hy hxy
      have hins_mem : insert v S ∈ 𝒜 :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hins_sub, hins_indep⟩
      have hle := hSmax (insert v S) hins_mem
      rw [Finset.card_insert_of_notMem hvS] at hle
      omega

private lemma exists_min_indepDominating {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ S : Finset V, G.IsIndepSet (S : Set V) ∧ G.IsDominating (S : Set V) ∧
      S.card = G.indepDominationNumber := by
  classical
  obtain ⟨S₀, _, hIndep₀, hDom₀⟩ := exists_max_indep_in_finset G Finset.univ
  have hne : {n | ∃ D : Finset V, G.IsNIndepDominatingSet n D}.Nonempty :=
    ⟨S₀.card, S₀, ⟨hIndep₀, fun v => hDom₀ v (Finset.mem_univ v), rfl⟩⟩
  obtain ⟨S, hS⟩ := Nat.sInf_mem hne
  exact ⟨S, hS.isIndep, hS.isDominating, hS.card_eq⟩

/-! ### Section 2: Arithmetic bounds for `M(D) = (D + 2)^2 / 4` -/

private def M (D : ℕ) : ℕ := (D + 2) ^ 2 / 4

private lemma M_even (k : ℕ) : M (2 * k) = (k + 1) ^ 2 := by
  have h : (2 * k + 2) ^ 2 = 4 * (k + 1) ^ 2 := by ring
  rw [M, h, Nat.mul_div_right _ (by omega)]

private lemma M_odd (k : ℕ) : M (2 * k + 1) = (k + 1) * (k + 2) := by
  have h : (2 * k + 1 + 2) ^ 2 = 4 * ((k + 1) * (k + 2)) + 1 := by ring
  rw [M, h]
  omega

private lemma two_mul_le_M (D : ℕ) : 2 * D ≤ M D := by
  rw [M]
  refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
  have hz : (2 * (D : ℤ)) * 4 ≤ ((D : ℤ) + 2) ^ 2 := by
    nlinarith [sq_nonneg ((D : ℤ) - 2)]
  exact_mod_cast hz

private lemma mul_succ_le_M (r l : ℕ) : (r + 1) * (l + 1) ≤ M (r + l) := by
  rw [M]
  refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
  have hz : (4 : ℤ) * (((r : ℤ) + 1) * ((l : ℤ) + 1)) ≤ ((r : ℤ) + l + 2) ^ 2 := by
    nlinarith [sq_nonneg ((r : ℤ) - l)]
  have hnat : 4 * ((r + 1) * (l + 1)) ≤ (r + l + 2) ^ 2 := by exact_mod_cast hz
  linarith

private lemma M_ratio_step (k : ℕ) (hk : 1 ≤ k) : (k + 1) * M k ≤ k * M (k + 1) := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm : 1 ≤ m := by omega
    have h1 : M (m + m) = (m + 1) ^ 2 := by
      rw [show m + m = 2 * m by omega, M_even]
    have h2 : M (m + m + 1) = (m + 1) * (m + 2) := by
      rw [show m + m + 1 = 2 * m + 1 by omega, M_odd]
    rw [h1, h2]
    nlinarith
  · have h1 : M (2 * m + 1) = (m + 1) * (m + 2) := M_odd m
    have h2 : M (2 * m + 1 + 1) = (m + 2) ^ 2 := by
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, M_even]
    rw [h1, h2]
    nlinarith

private lemma M_ratio_mono {d D : ℕ} (hd : 1 ≤ d) (hdD : d ≤ D) : D * M d ≤ M D * d := by
  induction D, hdD using Nat.le_induction with
  | base => exact Nat.le_of_eq (Nat.mul_comm d (M d))
  | succ k hdk ih =>
    have hk : 1 ≤ k := le_trans hd hdk
    have hstep := M_ratio_step k hk
    have hmul : k * ((k + 1) * M d) ≤ k * (M (k + 1) * d) := by nlinarith
    exact Nat.le_of_mul_le_mul_left hmul (by omega)

private lemma key_arith_Q {D r l : ℕ} (hl : 1 ≤ l) (hd : r + l ≤ D) :
    (M D : ℚ) * (((l : ℚ) * (r : ℚ) + 1) / ((r : ℚ) + 1)) ≤
      ((M D - D : ℕ) : ℚ) * (1 + (l : ℚ)) := by
  have hMD : D ≤ M D := by
    have := two_mul_le_M D
    omega
  have h1 : D * ((r + 1) * (l + 1)) ≤ M D * (r + l) :=
    calc D * ((r + 1) * (l + 1))
        ≤ D * M (r + l) := Nat.mul_le_mul_left D (mul_succ_le_M r l)
      _ ≤ M D * (r + l) := M_ratio_mono (by omega) hd
  have h1q : (D : ℚ) * (((r : ℚ) + 1) * ((l : ℚ) + 1)) ≤ (M D : ℚ) * ((r : ℚ) + (l : ℚ)) := by
    exact_mod_cast h1
  have hrpos : (0 : ℚ) < (r : ℚ) + 1 := by positivity
  rw [mul_div_assoc', div_le_iff₀ hrpos, Nat.cast_sub hMD]
  nlinarith

/-! ### Section 3: Leaf-pruning reduction (Cho–Kim–Kim–Oum Lemma 2.1) -/

private def pruneVertex {V : Type*} (H : SimpleGraph V) (w u : V) : SimpleGraph V where
  Adj x y := H.Adj x y ∧ ¬((x = w ∧ y ≠ u) ∨ (y = w ∧ x ≠ u))
  symm := ⟨fun _ _ ⟨h, hne⟩ => ⟨h.symm, by tauto⟩⟩
  loopless := ⟨fun x ⟨h, _⟩ => H.loopless.irrefl x h⟩

private lemma pruneVertex_le {V : Type*} (H : SimpleGraph V) (w u : V) :
    pruneVertex H w u ≤ H := fun _ _ h => h.1

private lemma pruneVertex_adj_self_iff {V : Type*} (H : SimpleGraph V) {w u y : V}
    (hwu : H.Adj w u) :
    (pruneVertex H w u).Adj w y ↔ y = u := by
  constructor
  · rintro ⟨_, hne⟩
    by_contra hy
    exact hne (Or.inl ⟨rfl, hy⟩)
  · rintro rfl
    refine ⟨hwu, ?_⟩
    rintro (⟨_, h⟩ | ⟨h, _⟩)
    · exact h rfl
    · exact H.ne_of_adj hwu h.symm

private lemma pruneVertex_adj_of_ne {V : Type*} (H : SimpleGraph V) {w u x y : V}
    (hx : x ≠ w) (hy : y ≠ w) :
    (pruneVertex H w u).Adj x y ↔ H.Adj x y := by
  simp [pruneVertex, hx, hy]

private lemma pruneVertex_indepDominationNumber_ge {V : Type*} [Fintype V]
    (H : SimpleGraph V) {w u : V} (hwu : H.Adj w u) :
    H.indepDominationNumber ≤ (pruneVertex H w u).indepDominationNumber := by
  classical
  let H' := pruneVertex H w u
  obtain ⟨S, hSindep, hSdom, hScard⟩ := exists_min_indepDominating H'
  rw [← hScard]
  by_cases hwS : w ∈ S
  · by_cases hbad : ∃ x₀ ∈ S, H.Adj w x₀
    · obtain ⟨x₀, hx₀S, hx₀adj⟩ := hbad
      have hx₀w : x₀ ≠ w := (H.ne_of_adj hx₀adj).symm
      have huw : u ≠ w := (H.ne_of_adj hwu).symm
      have huS : u ∉ S := fun hu =>
        hSindep hwS hu huw.symm ((pruneVertex_adj_self_iff H hwu).mpr rfl)
      let S' := S.erase w
      have hS'sub : S' ⊆ S := Finset.erase_subset w S
      have hwS' : w ∉ S' := Finset.notMem_erase w S
      have hS'indep : H.IsIndepSet (S' : Set V) := by
        intro x hx y hy hxy
        have hx' : x ∈ S' := hx
        have hy' : y ∈ S' := hy
        have hxw : x ≠ w := fun h => hwS' (h ▸ hx')
        have hyw : y ≠ w := fun h => hwS' (h ▸ hy')
        rw [← pruneVertex_adj_of_ne H hxw hyw]
        exact hSindep (hS'sub hx') (hS'sub hy') hxy
      have hS'dom_ne : ∀ v : V, v ≠ u → v ∈ S' ∨ ∃ y ∈ S', H.Adj v y := by
        intro v hvu
        by_cases hvw : v = w
        · subst hvw
          exact Or.inr ⟨x₀, Finset.mem_erase.mpr ⟨hx₀w, hx₀S⟩, hx₀adj⟩
        · rcases hSdom v with hvS | ⟨y, hyS, hvy⟩
          · exact Or.inl (Finset.mem_erase.mpr ⟨hvw, hvS⟩)
          · have hyw : y ≠ w := by
              rintro rfl
              have := (pruneVertex_adj_self_iff H hwu).mp hvy.symm
              exact hvu this
            exact Or.inr ⟨y, Finset.mem_erase.mpr ⟨hyw, hyS⟩, hvy.1⟩
      by_cases hudom : ∃ y ∈ S', H.Adj u y
      · have hdom : H.IsDominating (S' : Set V) := fun v => by
          by_cases hvu : v = u
          · exact hvu ▸ Or.inr hudom
          · exact hS'dom_ne v hvu
        exact le_trans (indepDominationNumber_le_card H hS'indep hdom) (Finset.card_erase_le)
      · push Not at hudom
        let T := insert u S'
        have hTindep : H.IsIndepSet (T : Set V) := by
          intro x hx y hy hxy
          simp only [T, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
          rcases hx with rfl | hx <;> rcases hy with rfl | hy
          · exact (hxy rfl).elim
          · exact hudom y hy
          · exact fun h => hudom x hx h.symm
          · exact hS'indep hx hy hxy
        have hTdom : H.IsDominating (T : Set V) := fun v => by
          by_cases hvu : v = u
          · exact Or.inl (by simp [T, hvu])
          · rcases hS'dom_ne v hvu with hv | ⟨y, hy, hvy⟩
            · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hv))
            · exact Or.inr ⟨y, Finset.mem_coe.mpr (Finset.mem_insert_of_mem hy), hvy⟩
        have hTcard : T.card ≤ S.card := by
          have h1 : T.card ≤ S'.card + 1 := Finset.card_insert_le u S'
          have h2 : S'.card + 1 = S.card := Finset.card_erase_add_one hwS
          omega
        exact le_trans (indepDominationNumber_le_card H hTindep hTdom) hTcard
    · push Not at hbad
      have hIndep : H.IsIndepSet (S : Set V) := by
        intro x hx y hy hxy
        by_cases hxw : x = w
        · subst hxw; exact hbad y hy
        · by_cases hyw : y = w
          · subst hyw; exact fun h => hbad x hx h.symm
          · rw [← pruneVertex_adj_of_ne H hxw hyw]
            exact hSindep hx hy hxy
      have hDom : H.IsDominating (S : Set V) := fun v => by
        rcases hSdom v with hv | ⟨y, hy, hvy⟩
        · exact Or.inl hv
        · exact Or.inr ⟨y, hy, hvy.1⟩
      exact indepDominationNumber_le_card H hIndep hDom
  · have hIndep : H.IsIndepSet (S : Set V) := by
      intro x hx y hy hxy
      have hxw : x ≠ w := fun h => hwS (h ▸ hx)
      have hyw : y ≠ w := fun h => hwS (h ▸ hy)
      rw [← pruneVertex_adj_of_ne H hxw hyw]
      exact hSindep hx hy hxy
    have hDom : H.IsDominating (S : Set V) := fun v => by
      rcases hSdom v with hv | ⟨y, hy, hvy⟩
      · exact Or.inl hv
      · exact Or.inr ⟨y, hy, hvy.1⟩
    exact indepDominationNumber_le_card H hIndep hDom

private lemma ncard_neighborSet_eq_degree {V : Type*} [Fintype V]
    (K : SimpleGraph V) [DecidableRel K.Adj] (v : V) :
    (K.neighborSet v).ncard = K.degree v := by
  calc (K.neighborSet v).ncard
      = ((K.neighborFinset v : Finset V) : Set V).ncard := by rw [SimpleGraph.coe_neighborFinset]
    _ = (K.neighborFinset v).card := Set.ncard_coe_finset _
    _ = K.degree v := SimpleGraph.card_neighborFinset_eq_degree K v

private lemma exists_leaf_reduced {V : Type*} [Fintype V] (G : SimpleGraph V) (D : ℕ)
    (hmin : ∀ v, 1 ≤ (G.neighborSet v).ncard)
    (hmax : ∀ v, (G.neighborSet v).ncard ≤ D) :
    ∃ H : SimpleGraph V,
      (∀ v, 1 ≤ (H.neighborSet v).ncard) ∧
      (∀ v, (H.neighborSet v).ncard ≤ D) ∧
      G.indepDominationNumber ≤ H.indepDominationNumber ∧
      (∀ w, 2 ≤ (H.neighborSet w).ncard →
        ∃ x, H.Adj w x ∧ (H.neighborSet x).ncard = 1) := by
  classical
  suffices h : ∀ m : ℕ, ∀ (H₀ : SimpleGraph V) [DecidableRel H₀.Adj],
      H₀.edgeFinset.card = m →
      (∀ v, 1 ≤ (H₀.neighborSet v).ncard) →
      (∀ v, (H₀.neighborSet v).ncard ≤ D) →
      ∃ H : SimpleGraph V,
        (∀ v, 1 ≤ (H.neighborSet v).ncard) ∧
        (∀ v, (H.neighborSet v).ncard ≤ D) ∧
        H₀.indepDominationNumber ≤ H.indepDominationNumber ∧
        (∀ w, 2 ≤ (H.neighborSet w).ncard →
          ∃ x, H.Adj w x ∧ (H.neighborSet x).ncard = 1) by
    exact h G.edgeFinset.card G rfl hmin hmax
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro H₀ _ hm hmin₀ hmax₀
    by_cases hred : ∀ w, 2 ≤ (H₀.neighborSet w).ncard →
        ∃ x, H₀.Adj w x ∧ (H₀.neighborSet x).ncard = 1
    · exact ⟨H₀, hmin₀, hmax₀, le_rfl, hred⟩
    · push Not at hred
      obtain ⟨w, hwdeg, hwne⟩ := hred
      have hwdeg' : 2 ≤ H₀.degree w := by rwa [← ncard_neighborSet_eq_degree H₀ w]
      have hne_w : (H₀.neighborFinset w).Nonempty := by
        rw [← Finset.card_pos, SimpleGraph.card_neighborFinset_eq_degree]; omega
      obtain ⟨u, hu⟩ := hne_w
      have hwu : H₀.Adj w u := (SimpleGraph.mem_neighborFinset H₀ w u).mp hu
      let H₁ := pruneVertex H₀ w u
      have hle : H₁ ≤ H₀ := pruneVertex_le H₀ w u
      have hedge_lt : H₁.edgeFinset.card < H₀.edgeFinset.card := by
        have hsub : H₁.edgeFinset ⊆ H₀.edgeFinset := SimpleGraph.edgeFinset_mono hle
        have hssub : H₁.edgeFinset ⊂ H₀.edgeFinset := by
          rw [Finset.ssubset_iff_of_subset hsub]
          have hcard2 : 1 < (H₀.neighborFinset w).card := by
            rw [SimpleGraph.card_neighborFinset_eq_degree]; omega
          obtain ⟨u', hu', hu'u⟩ := Finset.exists_mem_ne hcard2 u
          have hwu' : H₀.Adj w u' := (SimpleGraph.mem_neighborFinset H₀ w u').mp hu'
          refine ⟨s(w, u'), (SimpleGraph.mem_edgeFinset).mpr hwu', ?_⟩
          rw [SimpleGraph.mem_edgeFinset]
          change ¬ H₁.Adj w u'
          rw [pruneVertex_adj_self_iff H₀ hwu]
          exact hu'u
        exact Finset.card_lt_card hssub
      have hmin₁ : ∀ v, 1 ≤ (H₁.neighborSet v).ncard := by
        intro v
        rw [ncard_neighborSet_eq_degree H₁ v, ← SimpleGraph.card_neighborFinset_eq_degree]
        by_cases hvw : v = w
        · rw [hvw]
          exact Finset.card_pos.mpr ⟨u, (SimpleGraph.mem_neighborFinset H₁ w u).mpr
            ((pruneVertex_adj_self_iff H₀ hwu).mpr rfl)⟩
        · by_cases hvu : v = u
          · rw [hvu]
            exact Finset.card_pos.mpr ⟨w, (SimpleGraph.mem_neighborFinset H₁ u w).mpr
              ((pruneVertex_adj_self_iff H₀ hwu).mpr rfl).symm⟩
          · by_cases hadj : H₀.Adj w v
            · have hv2 : 2 ≤ H₀.degree v := by
                have h1 := hmin₀ v
                have hne1 := hwne v hadj
                rw [ncard_neighborSet_eq_degree H₀ v] at h1 hne1
                omega
              have hsub : (H₀.neighborFinset v).erase w ⊆ H₁.neighborFinset v := by
                intro z hz
                obtain ⟨hzw, hzN⟩ := Finset.mem_erase.mp hz
                have hvz : H₀.Adj v z := (SimpleGraph.mem_neighborFinset H₀ v z).mp hzN
                exact (SimpleGraph.mem_neighborFinset H₁ v z).mpr
                  ((pruneVertex_adj_of_ne H₀ hvw hzw).mpr hvz)
              have hcard_er : 1 ≤ ((H₀.neighborFinset v).erase w).card := by
                have hwm : w ∈ H₀.neighborFinset v :=
                  (SimpleGraph.mem_neighborFinset H₀ v w).mpr hadj.symm
                rw [Finset.card_erase_of_mem hwm, SimpleGraph.card_neighborFinset_eq_degree]
                omega
              exact le_trans hcard_er (Finset.card_le_card hsub)
            · have heq : H₁.neighborFinset v = H₀.neighborFinset v := by
                ext z
                simp only [SimpleGraph.mem_neighborFinset]
                by_cases hzw : z = w
                · subst hzw
                  constructor
                  · intro h; exact h.1
                  · intro h; exact (hadj h.symm).elim
                · exact pruneVertex_adj_of_ne H₀ hvw hzw
              rw [heq, SimpleGraph.card_neighborFinset_eq_degree]
              have h1 := hmin₀ v
              rwa [ncard_neighborSet_eq_degree H₀ v] at h1
      have hmax₁ : ∀ v, (H₁.neighborSet v).ncard ≤ D := by
        intro v
        rw [ncard_neighborSet_eq_degree H₁ v, ← SimpleGraph.card_neighborFinset_eq_degree]
        have hsub : H₁.neighborFinset v ⊆ H₀.neighborFinset v := by
          intro z hz
          rw [SimpleGraph.mem_neighborFinset] at hz ⊢
          exact hle hz
        calc (H₁.neighborFinset v).card
            ≤ (H₀.neighborFinset v).card := Finset.card_le_card hsub
          _ = (H₀.neighborSet v).ncard := by
                rw [SimpleGraph.card_neighborFinset_eq_degree, ncard_neighborSet_eq_degree H₀ v]
          _ ≤ D := hmax₀ v
      obtain ⟨H, hHmin, hHmax, hHindep, hHleaf⟩ :=
        ih H₁.edgeFinset.card (hm ▸ hedge_lt) H₁ rfl hmin₁ hmax₁
      exact ⟨H, hHmin, hHmax,
        le_trans (pruneVertex_indepDominationNumber_ge H₀ hwu) hHindep, hHleaf⟩

/-! ### Section 4: Weighted Caro–Wei inequality -/

private lemma weighted_caro_wei {V : Type*} [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj] (a : V → ℕ) (U : Finset V) :
    ∃ I ⊆ U, F.IsIndepSet (I : Set V) ∧
      ∑ u ∈ U, ((a u : ℚ) / (((U.filter (F.Adj u)).card : ℚ) + 1)) ≤
        ∑ u ∈ I, (a u : ℚ) := by
  induction hn : U.card using Nat.strong_induction_on generalizing U with
  | h n ih =>
    by_cases hU : U.Nonempty
    · let f : V → ℚ := fun u => (a u : ℚ) / (((U.filter (F.Adj u)).card : ℚ) + 1)
      obtain ⟨v, hvU, hvmax⟩ := Finset.exists_max_image U f hU
      let N : Finset V := insert v (U.filter (F.Adj v))
      have hv_not : v ∉ U.filter (F.Adj v) := by
        simp
      have hNcard : N.card = (U.filter (F.Adj v)).card + 1 :=
        Finset.card_insert_of_notMem hv_not
      have hNU : N ⊆ U :=
        Finset.insert_subset_iff.mpr ⟨hvU, Finset.filter_subset _ U⟩
      let U' : Finset V := U \ N
      have hU'lt : U'.card < n := by
        rw [← hn]
        refine Finset.card_lt_card ?_
        rw [Finset.ssubset_iff_of_subset Finset.sdiff_subset]
        exact ⟨v, hvU, by simp [N]⟩
      obtain ⟨I', hI'sub, hI'indep, hI'sum⟩ := ih U'.card hU'lt U' rfl
      have hU'sub : U' ⊆ U := Finset.sdiff_subset
      have hI'U : I' ⊆ U := Finset.Subset.trans hI'sub hU'sub
      have hdeg_mono : ∀ u ∈ U',
          f u ≤ (a u : ℚ) / (((U'.filter (F.Adj u)).card : ℚ) + 1) := by
        intro u _
        have hcle : (U'.filter (F.Adj u)).card ≤ (U.filter (F.Adj u)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ hU'sub)
        have hpos : (0 : ℚ) < ((U'.filter (F.Adj u)).card : ℚ) + 1 := by positivity
        have hle_q : ((U'.filter (F.Adj u)).card : ℚ) + 1 ≤
            ((U.filter (F.Adj u)).card : ℚ) + 1 := by exact_mod_cast Nat.add_le_add_right hcle 1
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg (a u)) hpos hle_q
      have hsumU' : ∑ u ∈ U', f u ≤ ∑ u ∈ I', (a u : ℚ) :=
        le_trans (Finset.sum_le_sum hdeg_mono) hI'sum
      have hsumN : ∑ u ∈ N, f u ≤ (a v : ℚ) := by
        calc ∑ u ∈ N, f u
            ≤ ∑ _u ∈ N, f v := Finset.sum_le_sum fun u hu => hvmax u (hNU hu)
          _ = (N.card : ℚ) * f v := by simp
          _ = (a v : ℚ) := by
                have hpos : (((U.filter (F.Adj v)).card : ℚ) + 1) ≠ 0 := by positivity
                simp only [f, hNcard, Nat.cast_add, Nat.cast_one]
                exact mul_div_cancel₀ (a v : ℚ) hpos
      let I : Finset V := insert v I'
      have hvI' : v ∉ I' := fun hv => by
        have hv' := hI'sub hv
        simp [U', N] at hv'
      have hIsub : I ⊆ U := Finset.insert_subset_iff.mpr ⟨hvU, hI'U⟩
      have hIindep : F.IsIndepSet (I : Set V) := by
        intro x hx y hy hxy
        simp only [I, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
        rcases hx with rfl | hx <;> rcases hy with rfl | hy
        · exact (hxy rfl).elim
        · intro hadj
          have hy' := hI'sub hy
          have hyN : y ∈ N := Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hI'U hy, hadj⟩)
          exact (Finset.mem_sdiff.mp hy').2 hyN
        · intro hadj
          have hx' := hI'sub hx
          have hxN : x ∈ N :=
            Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hI'U hx, hadj.symm⟩)
          exact (Finset.mem_sdiff.mp hx').2 hxN
        · exact hI'indep hx hy hxy
      refine ⟨I, hIsub, hIindep, ?_⟩
      have hsplit : ∑ u ∈ U, f u = ∑ u ∈ U', f u + ∑ u ∈ N, f u :=
        (Finset.sum_sdiff hNU).symm
      rw [hsplit, Finset.sum_insert hvI']
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hU
      subst hU
      exact ⟨∅, Finset.Subset.refl _, by simp [SimpleGraph.IsIndepSet], by simp⟩

/-! ### Section 5: Bound on leaf-reduced graphs -/

private lemma leaf_reduced_bound {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (D : ℕ)
    (hmin : ∀ v, 1 ≤ H.degree v)
    (hmax : ∀ v, H.degree v ≤ D)
    (hleaf : ∀ w, 2 ≤ H.degree w → ∃ x, H.Adj w x ∧ H.degree x = 1) :
    M D * H.indepDominationNumber ≤ (M D - D) * Fintype.card V := by
  classical
  let Y : Finset V := Finset.univ.filter (fun v => 2 ≤ H.degree v)
  let X₁ : Finset V := Finset.univ.filter (fun v => H.degree v = 1 ∧ ∃ y ∈ Y, H.Adj v y)
  let X₀ : Finset V := Finset.univ.filter (fun v => H.degree v = 1 ∧ ∀ y ∈ Y, ¬H.Adj v y)
  let L : V → Finset V := fun y => (H.neighborFinset y).filter (fun x => H.degree x = 1)
  have hdeg1_uniq : ∀ x y₁ y₂ : V, H.degree x = 1 → H.Adj x y₁ → H.Adj x y₂ → y₁ = y₂ := by
    intro x y₁ y₂ hdx h1 h2
    have hcard : (H.neighborFinset x).card ≤ 1 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; omega
    exact Finset.card_le_one.mp hcard y₁
      ((SimpleGraph.mem_neighborFinset H x y₁).mpr h1) y₂
      ((SimpleGraph.mem_neighborFinset H x y₂).mpr h2)
  -- X₀ is closed under adjacency
  have hX0_closed : ∀ x ∈ X₀, ∀ z : V, H.Adj x z → z ∈ X₀ := by
    intro x hx z hxz
    obtain ⟨_, hdx, hnoY⟩ := Finset.mem_filter.mp hx
    have hz_notY : z ∉ Y := fun hzY => hnoY z hzY hxz
    have hdz : H.degree z = 1 := by
      have h1 := hmin z
      have h2 : ¬(2 ≤ H.degree z) := by simpa [Y] using hz_notY
      omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ z, hdz, fun y hyY hzy => ?_⟩
    have hxy : x = y := hdeg1_uniq z x y hdz hxz.symm hzy
    subst hxy
    have : 2 ≤ H.degree x := (Finset.mem_filter.mp hyY).2
    omega
  -- Maximal independent set S₀ in X₀ satisfies 2 * S₀.card = X₀.card
  obtain ⟨S₀, hS₀sub, hS₀indep, hS₀dom⟩ := exists_max_indep_in_finset H X₀
  have hS₀card : 2 * S₀.card = X₀.card := by
    have hex_nbr : ∀ x : V, ∃ z : V, H.Adj x z := fun x => by
      have hpos : 0 < (H.neighborFinset x).card := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hmin x
      obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
      exact ⟨z, (SimpleGraph.mem_neighborFinset H x z).mp hz⟩
    choose f hf using hex_nbr
    have hff : ∀ x ∈ X₀, f (f x) = x := by
      intro x hx
      have hfx : f x ∈ X₀ := hX0_closed x hx (f x) (hf x)
      have hdfx : H.degree (f x) = 1 := (Finset.mem_filter.mp hfx).2.1
      exact hdeg1_uniq (f x) (f (f x)) x hdfx (hf (f x)) (hf x).symm
    have hbij : S₀.card = (X₀ \ S₀).card := by
      refine Finset.card_bij (fun x _ => f x) ?_ ?_ ?_
      · intro x hx
        have hx0 : x ∈ X₀ := hS₀sub hx
        have hfx0 : f x ∈ X₀ := hX0_closed x hx0 (f x) (hf x)
        refine Finset.mem_sdiff.mpr ⟨hfx0, fun hfxS => ?_⟩
        exact hS₀indep hx hfxS (H.ne_of_adj (hf x)) (hf x)
      · intro x₁ hx₁ x₂ hx₂ hfeq
        have h1 := hff x₁ (hS₀sub hx₁)
        have h2 := hff x₂ (hS₀sub hx₂)
        rw [hfeq] at h1
        exact h1.symm.trans h2
      · intro y hy
        obtain ⟨hy0, hyNotS⟩ := Finset.mem_sdiff.mp hy
        have hfy0 : f y ∈ X₀ := hX0_closed y hy0 (f y) (hf y)
        have hdy : H.degree y = 1 := (Finset.mem_filter.mp hy0).2.1
        have hfyS : f y ∈ S₀ := by
          rcases hS₀dom y hy0 with hyS | ⟨w, hwS, hyw⟩
          · exact (hyNotS hyS).elim
          · have hweq : w = f y := hdeg1_uniq y w (f y) hdy hyw (hf y)
            exact hweq ▸ hwS
        exact ⟨f y, hfyS, hff y hy0⟩
    have hsum := Finset.card_sdiff_add_card_eq_card hS₀sub
    omega
  -- Properties of L y for y ∈ Y
  have hL_pos : ∀ y ∈ Y, 1 ≤ (L y).card := by
    intro y hy
    have hdy : 2 ≤ H.degree y := (Finset.mem_filter.mp hy).2
    obtain ⟨x, hyx, hdx⟩ := hleaf y hdy
    exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr
      ⟨(SimpleGraph.mem_neighborFinset H y x).mpr hyx, hdx⟩⟩
  have hL_disj : (Y : Set V).PairwiseDisjoint L := by
    intro y₁ _ y₂ _ hne
    change Disjoint (L y₁) (L y₂)
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨hx₁N, hdx⟩ := Finset.mem_filter.mp hx₁
    obtain ⟨hx₂N, _⟩ := Finset.mem_filter.mp hx₂
    have h1 : H.Adj x y₁ := ((SimpleGraph.mem_neighborFinset H y₁ x).mp hx₁N).symm
    have h2 : H.Adj x y₂ := ((SimpleGraph.mem_neighborFinset H y₂ x).mp hx₂N).symm
    exact hne (hdeg1_uniq x y₁ y₂ hdx h1 h2)
  have hX1_eq : X₁ = Y.biUnion L := by
    ext x
    simp only [X₁, L, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨hdx, y, hyY, hxy⟩
      exact ⟨y, hyY, hxy.symm, hdx⟩
    · rintro ⟨y, hyY, hyx, hdx⟩
      exact ⟨hdx, y, hyY, hyx.symm⟩
  have hX1_card : X₁.card = ∑ y ∈ Y, (L y).card := by
    rw [hX1_eq, Finset.card_biUnion hL_disj]
  have hdeg_split : ∀ y ∈ Y, (Y.filter (H.Adj y)).card + (L y).card = H.degree y := by
    intro y _
    have hunion : Y.filter (H.Adj y) ∪ L y = H.neighborFinset y := by
      ext z
      simp only [Y, L, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        SimpleGraph.mem_neighborFinset]
      constructor
      · rintro (⟨_, hyz⟩ | ⟨hyz, _⟩) <;> exact hyz
      · intro hyz
        have h1 := hmin z
        by_cases h2 : 2 ≤ H.degree z
        · exact Or.inl ⟨h2, hyz⟩
        · exact Or.inr ⟨hyz, by omega⟩
    have hdisj : Disjoint (Y.filter (H.Adj y)) (L y) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      have h1 : 2 ≤ H.degree z := (Finset.mem_filter.mp (Finset.mem_filter.mp hz1).1).2
      have h2 : H.degree z = 1 := (Finset.mem_filter.mp hz2).2
      omega
    rw [← Finset.card_union_of_disjoint hdisj, hunion, SimpleGraph.card_neighborFinset_eq_degree]
  -- Partition of Finset.univ into X₀, Y, X₁
  have hdisj_X0_Y : Disjoint X₀ Y := by
    rw [Finset.disjoint_left]
    intro v hv0 hvY
    have h1 := (Finset.mem_filter.mp hv0).2.1
    have h2 := (Finset.mem_filter.mp hvY).2
    omega
  have hdisj_X0_X1 : Disjoint X₀ X₁ := by
    rw [Finset.disjoint_left]
    intro v hv0 hv1
    have hno := (Finset.mem_filter.mp hv0).2.2
    obtain ⟨y, hyY, hvy⟩ := (Finset.mem_filter.mp hv1).2.2
    exact hno y hyY hvy
  have hdisj_Y_X1 : Disjoint Y X₁ := by
    rw [Finset.disjoint_left]
    intro v hvY hv1
    have h1 := (Finset.mem_filter.mp hvY).2
    have h2 := (Finset.mem_filter.mp hv1).2.1
    omega
  have huniv_eq : Finset.univ = X₀ ∪ (Y ∪ X₁) := by
    ext v
    simp only [Finset.mem_univ, Finset.mem_union, true_iff]
    have h1 := hmin v
    by_cases h2 : 2 ≤ H.degree v
    · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h2⟩))
    · have hd1 : H.degree v = 1 := by omega
      by_cases hex : ∃ y ∈ Y, H.Adj v y
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hd1, hex⟩))
      · push Not at hex
        exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hd1, hex⟩)
  have hcard_univ : Fintype.card V = X₀.card + (Y.card + X₁.card) := by
    rw [← Finset.card_univ, huniv_eq,
      Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hdisj_X0_Y, hdisj_X0_X1⟩),
      Finset.card_union_of_disjoint hdisj_Y_X1]
  -- Weighted Caro-Wei on Y with weights a(y) = (L y).card - 1
  obtain ⟨I, hIY, hIindep, hIsum⟩ := weighted_caro_wei H (fun y => (L y).card - 1) Y
  let S₁ : Finset V := I ∪ (Y \ I).biUnion L
  let S : Finset V := S₀ ∪ S₁
  have hS1_sub : S₁ ⊆ Y ∪ X₁ := by
    intro v hv
    rcases Finset.mem_union.mp hv with hvI | hvL
    · exact Finset.mem_union_left X₁ (hIY hvI)
    · rw [hX1_eq]
      obtain ⟨y, hy, hvy⟩ := Finset.mem_biUnion.mp hvL
      exact Finset.mem_union_right Y (Finset.mem_biUnion.mpr ⟨y, (Finset.mem_sdiff.mp hy).1, hvy⟩)
  have hdisj_I_L : Disjoint I ((Y \ I).biUnion L) := by
    refine Disjoint.mono hIY ?_ hdisj_Y_X1
    rw [hX1_eq]
    exact Finset.biUnion_subset_biUnion_of_subset_left L Finset.sdiff_subset
  have hS1_card_eq : S₁.card = I.card + ∑ y ∈ Y \ I, (L y).card := by
    have hdisj_sdiff : ((Y \ I : Finset V) : Set V).PairwiseDisjoint L :=
      hL_disj.subset (by exact_mod_cast (Finset.sdiff_subset : Y \ I ⊆ Y))
    rw [Finset.card_union_of_disjoint hdisj_I_L, Finset.card_biUnion hdisj_sdiff]
  have hS1_balance : S₁.card + ∑ y ∈ I, ((L y).card - 1) = ∑ y ∈ Y, (L y).card := by
    rw [hS1_card_eq]
    have hIbal : I.card + ∑ y ∈ I, ((L y).card - 1) = ∑ y ∈ I, (L y).card := by
      rw [show I.card = ∑ _y ∈ I, (1 : ℕ) by simp, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y hy => ?_
      have := hL_pos y (hIY hy)
      omega
    have hsplit : ∑ y ∈ Y \ I, (L y).card + ∑ y ∈ I, (L y).card = ∑ y ∈ Y, (L y).card :=
      Finset.sum_sdiff hIY
    omega
  -- Numerical bound for S₁
  have hS1_bound : M D * S₁.card ≤ (M D - D) * (Y.card + X₁.card) := by
    have hS1_q : (S₁.card : ℚ) =
        ∑ y ∈ Y, ((L y).card : ℚ) - ∑ y ∈ I, (((L y).card - 1 : ℕ) : ℚ) := by
      have hbal_q : (S₁.card : ℚ) + ∑ y ∈ I, (((L y).card - 1 : ℕ) : ℚ) =
          ∑ y ∈ Y, ((L y).card : ℚ) := by exact_mod_cast hS1_balance
      linarith
    have hS1_le_q : (S₁.card : ℚ) ≤
        ∑ y ∈ Y, ((((L y).card : ℚ) * ((Y.filter (H.Adj y)).card : ℚ) + 1) /
          (((Y.filter (H.Adj y)).card : ℚ) + 1)) := by
      calc (S₁.card : ℚ)
          = ∑ y ∈ Y, ((L y).card : ℚ) - ∑ y ∈ I, (((L y).card - 1 : ℕ) : ℚ) := hS1_q
        _ ≤ ∑ y ∈ Y, ((L y).card : ℚ) -
              ∑ y ∈ Y, ((((L y).card - 1 : ℕ) : ℚ) /
                (((Y.filter (H.Adj y)).card : ℚ) + 1)) := by linarith
        _ = ∑ y ∈ Y, (((L y).card : ℚ) -
              (((L y).card - 1 : ℕ) : ℚ) / (((Y.filter (H.Adj y)).card : ℚ) + 1)) := by
              rw [Finset.sum_sub_distrib]
        _ = ∑ y ∈ Y, ((((L y).card : ℚ) * ((Y.filter (H.Adj y)).card : ℚ) + 1) /
              (((Y.filter (H.Adj y)).card : ℚ) + 1)) := by
              refine Finset.sum_congr rfl fun y hy => ?_
              have hlpos := hL_pos y hy
              rw [Nat.cast_sub hlpos, Nat.cast_one]
              have hrpos : (((Y.filter (H.Adj y)).card : ℚ) + 1) ≠ 0 :=
                Nat.cast_add_one_ne_zero _
              field_simp [hrpos]
              ring
    have hmain_q : (M D : ℚ) * (S₁.card : ℚ) ≤
        ((M D - D : ℕ) : ℚ) * ((Y.card : ℚ) + (X₁.card : ℚ)) := by
      calc (M D : ℚ) * (S₁.card : ℚ)
          ≤ (M D : ℚ) * ∑ y ∈ Y, ((((L y).card : ℚ) * ((Y.filter (H.Adj y)).card : ℚ) + 1) /
              (((Y.filter (H.Adj y)).card : ℚ) + 1)) :=
              mul_le_mul_of_nonneg_left hS1_le_q (Nat.cast_nonneg _)
        _ = ∑ y ∈ Y, (M D : ℚ) * ((((L y).card : ℚ) * ((Y.filter (H.Adj y)).card : ℚ) + 1) /
              (((Y.filter (H.Adj y)).card : ℚ) + 1)) := by rw [Finset.mul_sum]
        _ ≤ ∑ y ∈ Y, ((M D - D : ℕ) : ℚ) * (1 + ((L y).card : ℚ)) := by
              refine Finset.sum_le_sum fun y hy => ?_
              have hrl : (Y.filter (H.Adj y)).card + (L y).card ≤ D := by
                rw [hdeg_split y hy]; exact hmax y
              exact key_arith_Q (hL_pos y hy) hrl
        _ = ((M D - D : ℕ) : ℚ) * ∑ y ∈ Y, (1 + ((L y).card : ℚ)) := by rw [← Finset.mul_sum]
        _ = ((M D - D : ℕ) : ℚ) * ((Y.card : ℚ) + (X₁.card : ℚ)) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hX1_card,
                Nat.cast_sum]
    exact_mod_cast hmain_q
  -- Numerical bound for S₀
  have hS0_bound : M D * S₀.card ≤ (M D - D) * X₀.card := by
    have h2D : 2 * D ≤ M D := two_mul_le_M D
    have hMD : M D ≤ 2 * (M D - D) := by omega
    calc M D * S₀.card
        ≤ 2 * (M D - D) * S₀.card := Nat.mul_le_mul_right S₀.card hMD
      _ = (M D - D) * (2 * S₀.card) := by ring
      _ = (M D - D) * X₀.card := by rw [hS₀card]
  -- S is independent and dominating in H
  have hdisj_S0_S1 : Disjoint S₀ S₁ :=
    Disjoint.mono hS₀sub hS1_sub (Finset.disjoint_union_right.mpr ⟨hdisj_X0_Y, hdisj_X0_X1⟩)
  have hS_card : S.card = S₀.card + S₁.card := Finset.card_union_of_disjoint hdisj_S0_S1
  have hS_indep : H.IsIndepSet (S : Set V) := by
    intro u hu v hv huv hadj
    have hu' : u ∈ S₀ ∨ u ∈ I ∨ u ∈ (Y \ I).biUnion L := by
      simpa [S, S₁, or_assoc] using hu
    have hv' : v ∈ S₀ ∨ v ∈ I ∨ v ∈ (Y \ I).biUnion L := by
      simpa [S, S₁, or_assoc] using hv
    rcases hu' with hu0 | huI | huL
    · have hv0 : v ∈ X₀ := hX0_closed u (hS₀sub hu0) v hadj
      rcases hv' with hv0' | hvI | hvL
      · exact hS₀indep hu0 hv0' huv hadj
      · exact Finset.disjoint_left.mp hdisj_X0_Y hv0 (hIY hvI)
      · exact Finset.disjoint_left.mp hdisj_X0_X1 hv0 (by
          rw [hX1_eq]
          obtain ⟨y, hy, hvy⟩ := Finset.mem_biUnion.mp hvL
          exact Finset.mem_biUnion.mpr ⟨y, (Finset.mem_sdiff.mp hy).1, hvy⟩)
    · rcases hv' with hv0 | hvI | hvL
      · have hu0 : u ∈ X₀ := hX0_closed v (hS₀sub hv0) u hadj.symm
        exact Finset.disjoint_left.mp hdisj_X0_Y hu0 (hIY huI)
      · exact hIindep huI hvI huv hadj
      · obtain ⟨y, hy, hvy⟩ := Finset.mem_biUnion.mp hvL
        obtain ⟨hvyN, hdv⟩ := Finset.mem_filter.mp hvy
        have hvy_adj : H.Adj v y := ((SimpleGraph.mem_neighborFinset H y v).mp hvyN).symm
        have huy : u = y := hdeg1_uniq v u y hdv hadj.symm hvy_adj
        exact (Finset.mem_sdiff.mp hy).2 (huy ▸ huI)
    · obtain ⟨y, hy, huy⟩ := Finset.mem_biUnion.mp huL
      obtain ⟨huyN, hdu⟩ := Finset.mem_filter.mp huy
      have huy_adj : H.Adj u y := ((SimpleGraph.mem_neighborFinset H y u).mp huyN).symm
      have hvy : v = y := hdeg1_uniq u v y hdu hadj huy_adj
      have hyY : y ∈ Y := (Finset.mem_sdiff.mp hy).1
      rcases hv' with hv0 | hvI | hvL
      · exact Finset.disjoint_left.mp hdisj_X0_Y (hS₀sub hv0) (hvy ▸ hyY)
      · exact (Finset.mem_sdiff.mp hy).2 (hvy ▸ hvI)
      · have hvX1 : v ∈ X₁ := by
          rw [hX1_eq]
          obtain ⟨y', hy', hvy'⟩ := Finset.mem_biUnion.mp hvL
          exact Finset.mem_biUnion.mpr ⟨y', (Finset.mem_sdiff.mp hy').1, hvy'⟩
        exact Finset.disjoint_left.mp hdisj_Y_X1 (hvy ▸ hyY) hvX1
  have hS_dom : H.IsDominating (S : Set V) := by
    intro v
    have hv_univ : v ∈ X₀ ∪ (Y ∪ X₁) := huniv_eq ▸ Finset.mem_univ v
    rcases Finset.mem_union.mp hv_univ with hv0 | hvYX1
    · rcases hS₀dom v hv0 with hvS0 | ⟨w, hwS0, hvw⟩
      · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_union_left S₁ hvS0))
      · exact Or.inr ⟨w, Finset.mem_coe.mpr (Finset.mem_union_left S₁ hwS0), hvw⟩
    · rcases Finset.mem_union.mp hvYX1 with hvY | hvX1
      · by_cases hvI : v ∈ I
        · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_union_right S₀ (Finset.mem_union_left _ hvI)))
        · obtain ⟨x, hxL⟩ := Finset.card_pos.mp (hL_pos v hvY)
          have hvx : H.Adj v x :=
            (SimpleGraph.mem_neighborFinset H v x).mp (Finset.mem_filter.mp hxL).1
          have hxS : x ∈ S := Finset.mem_union_right S₀
            (Finset.mem_union_right I
              (Finset.mem_biUnion.mpr ⟨v, Finset.mem_sdiff.mpr ⟨hvY, hvI⟩, hxL⟩))
          exact Or.inr ⟨x, hxS, hvx⟩
      · rw [hX1_eq] at hvX1
        obtain ⟨y, hyY, hvy⟩ := Finset.mem_biUnion.mp hvX1
        by_cases hyI : y ∈ I
        · have hvy_adj : H.Adj v y :=
            ((SimpleGraph.mem_neighborFinset H y v).mp (Finset.mem_filter.mp hvy).1).symm
          have hyS : y ∈ S := Finset.mem_union_right S₀ (Finset.mem_union_left _ hyI)
          exact Or.inr ⟨y, hyS, hvy_adj⟩
        · have hvS : v ∈ S := Finset.mem_union_right S₀
            (Finset.mem_union_right I
              (Finset.mem_biUnion.mpr ⟨y, Finset.mem_sdiff.mpr ⟨hyY, hyI⟩, hvy⟩))
          exact Or.inl hvS
  calc M D * H.indepDominationNumber
      ≤ M D * S.card := Nat.mul_le_mul_left (M D) (indepDominationNumber_le_card H hS_indep hS_dom)
    _ = M D * S₀.card + M D * S₁.card := by rw [hS_card, Nat.mul_add]
    _ ≤ (M D - D) * X₀.card + (M D - D) * (Y.card + X₁.card) :=
          Nat.add_le_add hS0_bound hS1_bound
    _ = (M D - D) * Fintype.card V := by rw [← Nat.mul_add, ← hcard_univ]

/-! ### Section 6: Unified theorem and target corollaries -/

private lemma independentDomination_unified
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hIso : 0 < G.minDegree) :
    M G.maxDegree * G.indepDominationNumber ≤
      (M G.maxDegree - G.maxDegree) * Fintype.card V := by
  classical
  have hmin : ∀ v : V, 1 ≤ (G.neighborSet v).ncard := by
    intro v
    rw [← SimpleGraph.coe_neighborFinset, Set.ncard_coe_finset,
      SimpleGraph.card_neighborFinset_eq_degree]
    exact lt_of_lt_of_le hIso (G.minDegree_le_degree v)
  have hmax : ∀ v : V, (G.neighborSet v).ncard ≤ G.maxDegree := by
    intro v
    rw [← SimpleGraph.coe_neighborFinset, Set.ncard_coe_finset,
      SimpleGraph.card_neighborFinset_eq_degree]
    exact G.degree_le_maxDegree v
  obtain ⟨H, hHmin, hHmax, hGleH, hHleaf⟩ := exists_leaf_reduced G G.maxDegree hmin hmax
  have hdeg_eq : ∀ v : V, (H.neighborSet v).ncard = H.degree v :=
    fun v => ncard_neighborSet_eq_degree H v
  have hHmin' : ∀ v, 1 ≤ H.degree v := fun v => hdeg_eq v ▸ hHmin v
  have hHmax' : ∀ v, H.degree v ≤ G.maxDegree := fun v => hdeg_eq v ▸ hHmax v
  have hHleaf' : ∀ w, 2 ≤ H.degree w → ∃ x, H.Adj w x ∧ H.degree x = 1 := fun w hw => by
    obtain ⟨x, hwx, hx1⟩ := hHleaf w (hdeg_eq w ▸ hw)
    exact ⟨x, hwx, hdeg_eq x ▸ hx1⟩
  exact le_trans (Nat.mul_le_mul_left (M G.maxDegree) hGleH)
    (leaf_reduced_bound H G.maxDegree hHmin' hHmax' hHleaf')

section
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/--
**Conjecture 1.6 (Even case).**
For a nonempty isolate-free graph $G$ on $n$ vertices,
if $D$ is even, then $(D + 2)^2 \cdot i(G) \leq (D^2 + 4) \cdot n$.

Proved by Cho, Kim, Kim and Oum ([arxiv/2202.09594](https://arxiv.org/abs/2202.09594),
Corollary 1.3).
-/
theorem independentDominationEven (hIso : 0 < G.minDegree) (hEven : Even G.maxDegree) :
    let D := G.maxDegree
    let i := G.indepDominationNumber
    let n := Fintype.card V
    (D + 2)^2 * i ≤ (D^2 + 4) * n := by
  dsimp only
  obtain ⟨k, hk⟩ := hEven
  have hD : G.maxDegree = 2 * k := by omega
  have hM : M G.maxDegree = (k + 1) ^ 2 := by rw [hD, M_even]
  have h1 : (G.maxDegree + 2) ^ 2 = 4 * M G.maxDegree := by rw [hM, hD]; ring
  have h2 : G.maxDegree ^ 2 + 4 = 4 * (M G.maxDegree - G.maxDegree) := by
    have hMD : G.maxDegree ≤ M G.maxDegree := by
      have := two_mul_le_M G.maxDegree; omega
    zify [hMD]
    rw [hM, hD]
    push_cast
    ring
  rw [h1, h2, mul_assoc, mul_assoc]
  exact Nat.mul_le_mul_left 4 (independentDomination_unified G hIso)

/--
**Conjecture 1.6 (Odd case).**
For a nonempty isolate-free graph $G$ on $n$ vertices,
if $D$ is odd, then $(D + 1)(D + 3) \cdot i(G) \leq (D^2 + 3) \cdot n$.

Proved by Cho, Kim, Kim and Oum ([arxiv/2202.09594](https://arxiv.org/abs/2202.09594),
Corollary 1.3).
-/
theorem independentDominationOdd (hIso : 0 < G.minDegree) (hOdd : Odd G.maxDegree) :
    let D := G.maxDegree
    let i := G.indepDominationNumber
    let n := Fintype.card V
    (D + 1) * (D + 3) * i ≤ (D^2 + 3) * n := by
  dsimp only
  obtain ⟨k, hk⟩ := hOdd
  have hM : M G.maxDegree = (k + 1) * (k + 2) := by rw [hk, M_odd]
  have h1 : (G.maxDegree + 1) * (G.maxDegree + 3) = 4 * M G.maxDegree := by rw [hM, hk]; ring
  have h2 : G.maxDegree ^ 2 + 3 = 4 * (M G.maxDegree - G.maxDegree) := by
    have hMD : G.maxDegree ≤ M G.maxDegree := by
      have := two_mul_le_M G.maxDegree; omega
    zify [hMD]
    rw [hM, hk]
    push_cast
    ring
  rw [h1, h2, mul_assoc, mul_assoc]
  exact Nat.mul_le_mul_left 4 (independentDomination_unified G hIso)

end

end Arxiv.«2107.00295»
