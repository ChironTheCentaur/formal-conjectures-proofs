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

Statements in `Erdos934` are copied verbatim from
`google-deepmind/formal-conjectures` @ `3c015386985e` (Apache-2.0,
© The Formal Conjectures Authors): `FormalConjectures/ErdosProblems/934.lean`.
-/
module

public import Mathlib

/-!
# Erdős Problem 934: Far Edges in Bounded-Degree Graphs

Statements copied verbatim from `google-deepmind/formal-conjectures` @ `3c015386985e`
(`FormalConjectures/ErdosProblems/934.lean`):

* `Erdos934.erdos_934.variants.h_one`
* `Erdos934.erdos_934.variants.upper` (Cambie–Cames van Batenburg–de Joannis de Verclos–Kang [CCJK22, Theorem 6])
* `Erdos934.erdos_934.variants.ccjk_conjecture_false` (Kumar–Mohar–Pragada [KMP26, Lemma 3.1])
* `Erdos934.erdos_934.variants.kmp_liminf` (Kumar–Mohar–Pragada [KMP26, Theorem 1.11])
* `Erdos934.erdos_934.variants.lower_liminf` (Cames van Batenburg–Korsky [CvBK26, Corollary 1.2])
* `Erdos934.erdos_934.variants.lower_large_t` (Cambie–Cames van Batenburg–de Joannis de Verclos–Kang [CCJK22, Proposition 5])

*References:*
- [erdosproblems.com/934](https://www.erdosproblems.com/934)
- [Er88] Erdős, P., *Problems and results in combinatorial analysis and graph theory*.
  Discrete Math. 72 (1988), 81-92.
- [CCJK22] Cambie, S., Cames van Batenburg, W., de Joannis de Verclos, R. and Kang, R. J.,
  *Maximising line subgraphs of diameter at most $t$*. SIAM J. Discrete Math. 36 (2022),
  939-950. [arXiv:2103.11898](https://arxiv.org/abs/2103.11898)
- [KMP26] Kumar, H., Mohar, B. and Pragada, S., *An improved bound for the strong clique index
  of graphs*. [arXiv:2607.02698](https://arxiv.org/abs/2607.02698) (2026).
- [CvBK26] Cames van Batenburg, W. and Korsky, S., *Asymptotically attaining the Moore bound*.
  [arXiv:2608.03965](https://arxiv.org/abs/2608.03965) (2026).
-/

@[expose] public section

open Filter

namespace Erdos934

/-- The graph `G` has two edges at distance at least `t`: there are edges `uv` and `wx` of `G`
such that every vertex of `{u, v}` is at graph distance at least `t` from every vertex of
`{w, x}`, i.e. the shortest path between the two edges has length at least `t`. We use the
extended distance `SimpleGraph.edist`, so vertices in different components are at distance `⊤`.
For `1 ≤ t` the two edges are automatically distinct (indeed vertex-disjoint): `t = 1` means
vertex-disjoint edges and `t = 2` means an induced `2K₂`. Only `1 ≤ t` is intended. -/
def HasFarEdges {V : Type*} (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∃ u v w x : V, G.Adj u v ∧ G.Adj w x ∧
    ∀ a ∈ ({u, v} : Set V), ∀ b ∈ ({w, x} : Set V), (t : ℕ∞) ≤ G.edist a b

/-- `h t d` is $h_t(d)$: the least `m` such that every graph with at least `m` edges and maximum
degree at most `d` contains two edges at distance at least `t`. As in [CCJK22] and [KMP26],
"at least `m` edges" is used, so `h t d - 1` is the largest number of edges of a graph with
maximum degree at most `d` in which any two edges are at distance less than `t`, i.e. whose line
graph has diameter at most `t`. Graphs on `Fin n` for arbitrary `n` cover all finite graphs. The
set is nonempty (for example `3 * d ^ t / 2 + 1` belongs to it by [CCJK22, Theorem 6]), so
`sInf` is a genuine minimum. -/
noncomputable def h (t d : ℕ) : ℕ :=
  sInf {m : ℕ | ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    (∀ v, (G.neighborSet v).ncard ≤ d) → m ≤ G.edgeSet.ncard → HasFarEdges G t}

section Helpers

private lemma h_le_aux {t d m : ℕ}
    (hm : ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      (∀ v, (G.neighborSet v).ncard ≤ d) → m ≤ G.edgeSet.ncard → HasFarEdges G t) :
    h t d ≤ m := by
  unfold h
  exact Nat.sInf_le hm

private lemma edist_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (u v : V) : H.edist (e u) (e v) = G.edist u v := by
  apply le_antisymm
  · rw [SimpleGraph.edist_eq_sInf, SimpleGraph.edist_eq_sInf]
    refine le_sInf ?_
    rintro _ ⟨p, rfl⟩
    refine sInf_le ?_
    exact ⟨p.map e.toHom, by simp⟩
  · rw [SimpleGraph.edist_eq_sInf, SimpleGraph.edist_eq_sInf]
    refine le_sInf ?_
    rintro _ ⟨p, rfl⟩
    refine sInf_le ?_
    let hmap : H.Walk (e u) (e v) → G.Walk u v := fun q =>
      (q.map e.symm.toHom).copy (e.symm_apply_apply u) (e.symm_apply_apply v)
    refine ⟨hmap p, ?_⟩
    simp [hmap]

private lemma hasFarEdges_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (t : ℕ) : HasFarEdges G t ↔ HasFarEdges H t := by
  constructor
  · rintro ⟨u, v, w, x, huv, hwx, hdist⟩
    refine ⟨e u, e v, e w, e x, e.map_rel_iff.mpr huv, e.map_rel_iff.mpr hwx, ?_⟩
    intro a ha b hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      rw [edist_iso e]
    · exact hdist u (by simp) w (by simp)
    · exact hdist u (by simp) x (by simp)
    · exact hdist v (by simp) w (by simp)
    · exact hdist v (by simp) x (by simp)
  · rintro ⟨u, v, w, x, huv, hwx, hdist⟩
    refine ⟨e.symm u, e.symm v, e.symm w, e.symm x, e.symm.map_rel_iff.mpr huv,
      e.symm.map_rel_iff.mpr hwx, ?_⟩
    intro a ha b hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      rw [edist_iso e.symm]
    · exact hdist u (by simp) w (by simp)
    · exact hdist u (by simp) x (by simp)
    · exact hdist v (by simp) w (by simp)
    · exact hdist v (by simp) x (by simp)

private lemma ncard_neighborSet_eq_degree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : (G.neighborSet v).ncard = G.degree v := by
  have h := Set.ncard_coe_finset (G.neighborFinset v)
  rwa [G.coe_neighborFinset v, SimpleGraph.card_neighborFinset_eq_degree] at h

private lemma ncard_edgeSet_eq_card_edgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableEq V] [DecidableRel G.Adj] : G.edgeSet.ncard = G.edgeFinset.card := by
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset]

private lemma le_h_of_graph_ne {V : Type*} [Fintype V] (G : SimpleGraph V) {t d : ℕ}
    (hne : {m : ℕ | ∀ (n : ℕ) (H : SimpleGraph (Fin n)),
      (∀ v, (H.neighborSet v).ncard ≤ d) → m ≤ H.edgeSet.ncard → HasFarEdges H t}.Nonempty)
    (hdeg : ∀ v, (G.neighborSet v).ncard ≤ d)
    (hfar : ¬ HasFarEdges G t) :
    G.edgeSet.ncard + 1 ≤ h t d := by
  classical
  unfold h
  refine le_csInf hne ?_
  intro m hm
  by_contra hlt
  push Not at hlt
  have hle : m ≤ G.edgeSet.ncard := Nat.lt_succ_iff.mp hlt
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.comap e.symm
  let iso : G ≃g G' :=
    { toEquiv := e
      map_rel_iff' := fun {a b} => by simp [G'] }
  have hdeg' : ∀ v, (G'.neighborSet v).ncard ≤ d := by
    intro v
    have hset : G'.neighborSet v = e '' G.neighborSet (e.symm v) := by
      ext y
      simp only [SimpleGraph.mem_neighborSet, Set.mem_image, G', SimpleGraph.comap_adj]
      constructor
      · intro h
        exact ⟨e.symm y, h, e.apply_symm_apply y⟩
      · rintro ⟨x, hx, rfl⟩
        simpa using hx
    rw [hset, Set.ncard_image_of_injective _ e.injective]
    exact hdeg (e.symm v)
  have hedge' : G'.edgeSet.ncard = G.edgeSet.ncard := by
    have hset : G'.edgeSet = (Sym2.map e) '' G.edgeSet := by
      ext s
      induction s using Sym2.ind with
      | _ x y =>
        simp only [SimpleGraph.mem_edgeSet, Set.mem_image, G', SimpleGraph.comap_adj]
        constructor
        · intro h
          refine ⟨s(e.symm x, e.symm y), h, ?_⟩
          simp
        · rintro ⟨s', hs', hs'eq⟩
          induction s' using Sym2.ind with
          | _ a b =>
            change s(e a, e b) = s(x, y) at hs'eq
            simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hs'eq
            rcases hs'eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · simpa using hs'
            · simpa using hs'.symm
    rw [hset, Set.ncard_image_of_injective _ (Sym2.map.injective e.injective)]
  have hfar' : HasFarEdges G' t := hm (Fintype.card V) G' hdeg' (hedge' ▸ hle)
  exact hfar ((hasFarEdges_iso iso t).mpr hfar')

private lemma adj_edist_le_one {V : Type*} {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    G.edist u v ≤ 1 := by
  have := G.edist_le (SimpleGraph.Walk.cons h SimpleGraph.Walk.nil)
  simpa using this

private lemma one_le_edist_iff_ne {V : Type*} {G : SimpleGraph V} {u v : V} :
    (1 : ℕ∞) ≤ G.edist u v ↔ u ≠ v := by
  constructor
  · intro h h_eq
    subst h_eq
    simp at h
  · intro hne
    by_contra hlt
    push Not at hlt
    have h0 : G.edist u v = 0 := by
      cases hval : G.edist u v with
      | top => rw [hval] at hlt; simp at hlt
      | coe k =>
        rw [hval] at hlt
        have hk : k = 0 := by
          have : k < 1 := ENat.natCast_lt_natCast.mp hlt
          omega
        simp [hk]
    exact hne (SimpleGraph.edist_eq_zero_iff.mp h0)

private lemma exists_pred_of_edist_eq_succ {V : Type*} {G : SimpleGraph V} {u w : V} {k : ℕ}
    (h : G.edist u w = ((k + 1 : ℕ) : ℕ∞)) :
    ∃ p : V, G.Adj p w ∧ G.edist u p = (k : ℕ∞) := by
  have hne : G.edist u w ≠ ⊤ := by rw [h]; exact ENat.natCast_ne_top _
  obtain ⟨W, hW⟩ := G.exists_walk_of_edist_ne_top hne
  have hlen : W.length = k + 1 := by
    have : (W.length : ℕ∞) = ((k + 1 : ℕ) : ℕ∞) := hW.trans h
    exact ENat.natCast_inj.mp this
  cases hrev : W.reverse with
  | nil =>
    have : W.reverse.length = 0 := by rw [hrev]; rfl
    simp [hlen] at this
  | @cons _ p _ hadj W' =>
    refine ⟨p, hadj.symm, ?_⟩
    have hlen' : W'.length = k := by
      have : W.reverse.length = W'.length + 1 := by rw [hrev]; rfl
      rw [SimpleGraph.Walk.length_reverse, hlen] at this
      omega
    have hle : G.edist u p ≤ (k : ℕ∞) := by
      have := G.edist_le W'.reverse
      simpa [hlen'] using this
    have hge : (k : ℕ∞) ≤ G.edist u p := by
      have htri : G.edist u w ≤ G.edist u p + G.edist p w := G.edist_triangle
      have h1 : G.edist p w ≤ 1 := adj_edist_le_one hadj.symm
      rw [h] at htri
      have htri' : ((k + 1 : ℕ) : ℕ∞) ≤ G.edist u p + 1 := htri.trans (by gcongr)
      cases hp : G.edist u p with
      | top => simp
      | coe m =>
        rw [hp] at htri'
        have : k + 1 ≤ m + 1 := by
          have : ((k + 1 : ℕ) : ℕ∞) ≤ ((m + 1 : ℕ) : ℕ∞) := by simpa [Nat.cast_add] using htri'
          exact ENat.natCast_le_natCast.mp this
        exact ENat.natCast_le_natCast.mpr (by omega)
    exact le_antisymm hle hge

private lemma exists_first_of_edist_eq_succ {V : Type*} {G : SimpleGraph V} {u w : V} {k : ℕ}
    (h : G.edist u w = ((k + 1 : ℕ) : ℕ∞)) :
    ∃ v : V, G.Adj u v ∧ G.edist v w = (k : ℕ∞) := by
  rw [SimpleGraph.edist_comm] at h
  obtain ⟨v, hv, hdist⟩ := exists_pred_of_edist_eq_succ h
  exact ⟨v, hv.symm, by rwa [SimpleGraph.edist_comm]⟩

end Helpers

/-! ### Part 1: `erdos_934.variants.h_one` -/

section HOne

private lemma card_edgeFinset_le_of_not_hasFarEdges_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hdeg : ∀ v, G.degree v ≤ d) (hfar : ¬ HasFarEdges G 1) :
    (d ≠ 2 → G.edgeFinset.card ≤ d) ∧ G.edgeFinset.card ≤ max d 3 := by
  have hshare : ∀ u v w x : V, G.Adj u v → G.Adj w x →
      u = w ∨ u = x ∨ v = w ∨ v = x := by
    intro u v w x huv hwx
    by_contra h
    push Not at h
    rcases h with ⟨huw, hux, hvw, hvx⟩
    apply hfar
    refine ⟨u, v, w, x, huv, hwx, ?_⟩
    intro a ha b hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      exact one_le_edist_iff_ne.mpr (by assumption)
  have hinc : ∀ u : V, (∀ e ∈ G.edgeFinset, u ∈ e) → G.edgeFinset.card ≤ d := by
    intro u hu
    have hsub : G.edgeFinset ⊆ G.incidenceFinset u := by
      intro e he
      rw [SimpleGraph.mem_incidenceFinset]
      exact ⟨SimpleGraph.mem_edgeFinset.mp he, hu e he⟩
    calc G.edgeFinset.card ≤ (G.incidenceFinset u).card := Finset.card_le_card hsub
      _ = G.degree u := G.card_incidenceFinset_eq_degree u
      _ ≤ d := hdeg u
  by_cases hempty : G.edgeFinset = ∅
  · simp [hempty]
  obtain ⟨e0, he0⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
  induction e0 using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he0
    by_cases hu_all : ∀ e ∈ G.edgeFinset, u ∈ e
    · have hle := hinc u hu_all
      exact ⟨fun _ => hle, hle.trans (le_max_left d 3)⟩
    push Not at hu_all
    obtain ⟨e1, he1, hu_not_e1⟩ := hu_all
    induction e1 using Sym2.ind with
    | _ w x =>
      have hwx : G.Adj w x := SimpleGraph.mem_edgeFinset.mp he1
      have huw : u ≠ w := fun h => hu_not_e1 (by simp [h])
      have hux : u ≠ x := fun h => hu_not_e1 (by simp [h])
      have hv_in : v = w ∨ v = x := by
        rcases hshare u v w x huv hwx with h | h | h | h
        · exact absurd h huw
        · exact absurd h hux
        · exact Or.inl h
        · exact Or.inr h
      -- Normalize so that `G.Adj v y` with `y ≠ u`, `y ≠ v`.
      obtain ⟨y, hvy, huy⟩ : ∃ y, G.Adj v y ∧ u ≠ y := by
        rcases hv_in with rfl | rfl
        · exact ⟨x, hwx, hux⟩
        · exact ⟨w, hwx.symm, huw⟩
      by_cases hv_all : ∀ e ∈ G.edgeFinset, v ∈ e
      · have hle := hinc v hv_all
        exact ⟨fun _ => hle, hle.trans (le_max_left d 3)⟩
      push Not at hv_all
      obtain ⟨e2, he2, hv_not_e2⟩ := hv_all
      induction e2 using Sym2.ind with
      | _ a b =>
        have hab : G.Adj a b := SimpleGraph.mem_edgeFinset.mp he2
        have hva : v ≠ a := fun h => hv_not_e2 (by simp [h])
        have hvb : v ≠ b := fun h => hv_not_e2 (by simp [h])
        have hu_in_ab : u = a ∨ u = b := by
          rcases hshare u v a b huv hab with h | h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · exact absurd h hva
          · exact absurd h hvb
        have hy_in_ab : y = a ∨ y = b := by
          rcases hshare v y a b hvy hab with h | h | h | h
          · exact absurd h hva
          · exact absurd h hvb
          · exact Or.inl h
          · exact Or.inr h
        have huy_adj : G.Adj u y := by
          rcases hu_in_ab with rfl | rfl <;> rcases hy_in_ab with rfl | rfl
          · exact absurd rfl huy
          · exact hab
          · exact hab.symm
          · exact absurd rfl huy
        -- Every edge lies inside {u, v, y}, so at most 3 edges!
        have hsub3 : G.edgeFinset ⊆ ({s(u, v), s(v, y), s(u, y)} : Finset (Sym2 V)) := by
          intro e he
          induction e using Sym2.ind with
          | _ p q =>
            have hpq : G.Adj p q := SimpleGraph.mem_edgeFinset.mp he
            have h1 := hshare u v p q huv hpq
            have h2 := hshare v y p q hvy hpq
            have h3 := hshare u y p q huy_adj hpq
            have hne_pq : p ≠ q := hpq.ne
            simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq, Sym2.rel_iff',
              Prod.mk.injEq, Prod.swap_prod_mk]
            rcases h1 with rfl | rfl | rfl | rfl
            · rcases h2 with rfl | rfl | rfl | rfl
              · exact absurd rfl huv.ne
              · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
              · exact absurd rfl huy
              · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
            · rcases h2 with rfl | rfl | rfl | rfl
              · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
              · exact absurd rfl huv.ne
              · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
              · exact absurd rfl huy
            · rcases h3 with rfl | rfl | rfl | rfl
              · exact absurd rfl huv.ne.symm
              · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
              · exact absurd rfl hvy.ne
              · exact Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩))
            · rcases h3 with rfl | rfl | rfl | rfl
              · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
              · exact absurd rfl huv.ne.symm
              · exact Or.inr (Or.inl (Or.inr ⟨rfl, rfl⟩))
              · exact absurd rfl hvy.ne
        have hle3 : G.edgeFinset.card ≤ 3 := by
          calc G.edgeFinset.card
              ≤ ({s(u, v), s(v, y), s(u, y)} : Finset (Sym2 V)).card := Finset.card_le_card hsub3
            _ ≤ 3 := by
              calc ({s(u, v), s(v, y), s(u, y)} : Finset (Sym2 V)).card
                  ≤ ({s(v, y), s(u, y)} : Finset (Sym2 V)).card + 1 := Finset.card_insert_le _ _
                _ ≤ ({s(u, y)} : Finset (Sym2 V)).card + 1 + 1 := by
                    gcongr; exact Finset.card_insert_le _ _
                _ = 3 := by simp
        -- Also deg(u) ≥ 2 since v and y are distinct neighbors of u.
        have hd2 : 2 ≤ d := by
          have hsub_u : ({v, y} : Finset V) ⊆ G.neighborFinset u := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rw [SimpleGraph.mem_neighborFinset]
            rcases hz with rfl | rfl
            · exact huv
            · exact huy_adj
          have hcard2 : ({v, y} : Finset V).card = 2 := Finset.card_pair hvy.ne
          calc 2 = ({v, y} : Finset V).card := hcard2.symm
            _ ≤ (G.neighborFinset u).card := Finset.card_le_card hsub_u
            _ = G.degree u := SimpleGraph.card_neighborFinset_eq_degree G u
            _ ≤ d := hdeg u
        refine ⟨fun hdne2 => ?_, hle3.trans (le_max_right d 3)⟩
        omega

/-- Star graph `K_{1, d}` on `Fin (d + 1)` with center `0`. -/
private def starGraph (d : ℕ) : SimpleGraph (Fin (d + 1)) where
  Adj u v := (u.val = 0 ∧ v.val ≠ 0) ∨ (v.val = 0 ∧ u.val ≠ 0)
  symm := ⟨fun u v h => by rcases h with h | h <;> [exact Or.inr h; exact Or.inl h]⟩
  loopless := ⟨fun u h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1⟩

private lemma starGraph_deg (d : ℕ) (v : Fin (d + 1)) :
    ((starGraph d).neighborSet v).ncard ≤ d := by
  classical
  rw [ncard_neighborSet_eq_degree]
  by_cases hv : v.val = 0
  · have hsub : (starGraph d).neighborFinset v ⊆ Finset.univ.erase v := by
      intro w hw
      rw [Finset.mem_erase]
      exact ⟨(((starGraph d).mem_neighborFinset v w).mp hw).ne.symm, Finset.mem_univ _⟩
    calc (starGraph d).degree v
        = ((starGraph d).neighborFinset v).card := (SimpleGraph.card_neighborFinset_eq_degree _ _).symm
      _ ≤ (Finset.univ.erase v).card := Finset.card_le_card hsub
      _ = d := by simp [Finset.card_erase_of_mem]
  · have hsub : (starGraph d).neighborFinset v ⊆ {⟨0, Nat.succ_pos d⟩} := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      simp only [Finset.mem_singleton]
      rcases hw with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact absurd h1 hv
      · exact Fin.ext h1
    have hd1 : 1 ≤ d := by omega
    calc (starGraph d).degree v
        = ((starGraph d).neighborFinset v).card := (SimpleGraph.card_neighborFinset_eq_degree _ _).symm
      _ ≤ ({⟨0, Nat.succ_pos d⟩} : Finset (Fin (d + 1))).card := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton _
      _ ≤ d := hd1

private lemma starGraph_edges (d : ℕ) : (starGraph d).edgeSet.ncard = d := by
  classical
  rw [ncard_edgeSet_eq_card_edgeFinset]
  let c : Fin (d + 1) := ⟨0, Nat.succ_pos d⟩
  have heq : (starGraph d).edgeFinset =
      (Finset.univ.erase c).image (fun w => s(c, w)) := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_image,
        Finset.mem_erase, Finset.mem_univ, and_true, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
        Prod.swap_prod_mk]
      change ((u.val = 0 ∧ v.val ≠ 0) ∨ (v.val = 0 ∧ u.val ≠ 0)) ↔ _
      constructor
      · rintro (⟨hu, hv⟩ | ⟨hv, hu⟩)
        · exact ⟨v, fun h => hv (congrArg Fin.val h), Or.inl ⟨Fin.ext hu.symm, rfl⟩⟩
        · exact ⟨u, fun h => hu (congrArg Fin.val h), Or.inr ⟨Fin.ext hv.symm, rfl⟩⟩
      · rintro ⟨w, hw, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact Or.inl ⟨rfl, fun h => hw (Fin.ext h)⟩
        · exact Or.inr ⟨rfl, fun h => hw (Fin.ext h)⟩
  rw [heq, Finset.card_image_of_injOn]
  · simp [Finset.card_erase_of_mem]
  · intro x hx y hy hxy
    simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hxy
    rcases hxy with ⟨_, h⟩ | ⟨h, _⟩
    · exact h
    · exact absurd h.symm (Finset.mem_erase.mp hy).1

private lemma starGraph_not_hasFarEdges (d : ℕ) : ¬ HasFarEdges (starGraph d) 1 := by
  rintro ⟨u, v, w, x, huv, hwx, hdist⟩
  have h0_uv : u.val = 0 ∨ v.val = 0 := by
    rcases huv with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact Or.inl h; exact Or.inr h]
  have h0_wx : w.val = 0 ∨ x.val = 0 := by
    rcases hwx with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact Or.inl h; exact Or.inr h]
  rcases h0_uv with hu | hv <;> rcases h0_wx with hw | hx
  · exact one_le_edist_iff_ne.mp (hdist u (by simp) w (by simp)) (Fin.ext (hu.trans hw.symm))
  · exact one_le_edist_iff_ne.mp (hdist u (by simp) x (by simp)) (Fin.ext (hu.trans hx.symm))
  · exact one_le_edist_iff_ne.mp (hdist v (by simp) w (by simp)) (Fin.ext (hv.trans hw.symm))
  · exact one_le_edist_iff_ne.mp (hdist v (by simp) x (by simp)) (Fin.ext (hv.trans hx.symm))

end HOne

/--
It is easy to see that $h_t(d)\leq 2d^t$ always and $h_1(d)=d+1$.

The site (and [CCJK22, p. 1]) states $h_1(d)=d+1$ without restriction; it fails for $d=2$ (the
triangle has three pairwise intersecting edges, so $h_1(2)=4$), hence we assume $d\neq 2$.
-/
theorem erdos_934.variants.h_one : ∀ d : ℕ, d ≠ 2 → h 1 d = d + 1 := by
  intro d hd
  have hup : ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      (∀ v, (G.neighborSet v).ncard ≤ d) → d + 1 ≤ G.edgeSet.ncard → HasFarEdges G 1 := by
    intro n G hdeg hedges
    classical
    by_contra hfar
    have hdeg' : ∀ v, G.degree v ≤ d := fun v => by
      rw [← ncard_neighborSet_eq_degree]; exact hdeg v
    have hle := (card_edgeFinset_le_of_not_hasFarEdges_one G hdeg' hfar).1 hd
    rw [ncard_edgeSet_eq_card_edgeFinset] at hedges
    omega
  apply le_antisymm (h_le_aux hup)
  have hlow := le_h_of_graph_ne (starGraph d) ⟨d + 1, hup⟩ (starGraph_deg d)
    (starGraph_not_hasFarEdges d)
  rwa [starGraph_edges d] at hlow

/-! ### Part 2: `erdos_934.variants.upper` (CCJK 2022, Theorem 6) -/

section Upper

/-- Potential weight `φ(Δ, s) = min(Δ, Δ * s / (2 * (Δ - s)))` used to balance edges from `D_{t-1}`
to `D_t` against edges outside `B_{t-1}(u)`. -/
private noncomputable def phiWeight (D s : ℝ) : ℝ :=
  if 3 * s < 2 * D then D * s / (2 * (D - s)) else D

private lemma phiWeight_nonneg {D s : ℝ} (hD : 0 < D) (hs : 0 ≤ s) :
    0 ≤ phiWeight D s := by
  unfold phiWeight
  split_ifs with h
  · apply div_nonneg (mul_nonneg hD.le hs)
    linarith
  · exact hD.le

private lemma phiWeight_le {D s : ℝ} (hD : 0 < D) (_hs : 0 ≤ s) :
    phiWeight D s ≤ D := by
  unfold phiWeight
  split_ifs with h
  · rw [div_le_iff₀ (by linarith)]
    nlinarith
  · exact le_rfl

private lemma phiWeight_zero {D : ℝ} (hD : 0 < D) : phiWeight D 0 = 0 := by
  unfold phiWeight
  split_ifs with h
  · simp
  · linarith

private lemma phiWeight_add_ge {D s1 s2 : ℝ} (hD : 0 < D) (hs1 : 0 ≤ s1) (hs2 : 0 ≤ s2)
    (hsum : D ≤ s1 + s2) : D ≤ phiWeight D s1 + phiWeight D s2 := by
  by_cases h1 : 3 * s1 < 2 * D
  · by_cases h2 : 3 * s2 < 2 * D
    · simp only [phiWeight, h1, h2, ↓reduceIte]
      have hpos1 : 0 < D - s1 := by linarith
      have hpos2 : 0 < D - s2 := by linarith
      have hs1_pos : 0 < s1 := by linarith
      -- Since `s2 ≥ D - s1`, `s2 / (D - s2) ≥ (D - s1) / s1`.
      have hstep : D * (D - s1) / (2 * s1) ≤ D * s2 / (2 * (D - s2)) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        have hdiff : D * s2 * (2 * s1) - D * (D - s1) * (2 * (D - s2)) =
            2 * D * D * (s1 + s2 - D) := by ring
        have hnonneg : 0 ≤ 2 * D * D * (s1 + s2 - D) := by
          have : 0 ≤ s1 + s2 - D := by linarith
          positivity
        linarith
      have hmain : D ≤ D * s1 / (2 * (D - s1)) + D * (D - s1) / (2 * s1) := by
        rw [div_add_div _ _ (by linarith) (by linarith)]
        rw [le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg (s1 - (D - s1))]
      linarith
    · have hphi2 : phiWeight D s2 = D := by simp [phiWeight, h2]
      linarith [phiWeight_nonneg hD hs1]
  · have hphi1 : phiWeight D s1 = D := by simp [phiWeight, h1]
    linarith [phiWeight_nonneg hD hs2]

private lemma phiWeight_vertex_bound {D a s : ℝ} (hD : 0 < D) (ha0 : 0 ≤ a) (has : a ≤ s) :
    D * a + phiWeight D s * (D - a) ≤ (3 / 2) * D * s := by
  have hs0 : 0 ≤ s := ha0.trans has
  by_cases h : 3 * s < 2 * D
  · have hphi : phiWeight D s = D * s / (2 * (D - s)) := by simp [phiWeight, h]
    have hphi_le : phiWeight D s ≤ D := phiWeight_le hD hs0
    have hstep1 : D * a + phiWeight D s * (D - a) ≤ D * s + phiWeight D s * (D - s) := by
      nlinarith
    have hstep2 : phiWeight D s * (D - s) = (1 / 2) * D * s := by
      rw [hphi]
      have hne : D - s ≠ 0 := by linarith
      field_simp [hne]
    linarith
  · have hphi : phiWeight D s = D := by simp [phiWeight, h]
    rw [hphi]
    nlinarith

private lemma geom_upper_nat (D : ℕ) (hD : 2 ≤ D) :
    ∀ t : ℕ, 2 ≤ t →
      2 * (∑ j ∈ Finset.range (t - 1), (D - 1) ^ j) + 3 * (D - 1) ^ (t - 1) ≤ 3 * D ^ (t - 1) := by
  intro t ht
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction k with
  | zero =>
    simp only [Nat.add_zero, show 2 - 1 = 1 from rfl, Finset.sum_range_one, pow_zero, pow_one]
    omega
  | succ k ih =>
    have hrec : 2 * (∑ j ∈ Finset.range (2 + (k + 1) - 1), (D - 1) ^ j) +
        3 * (D - 1) ^ (2 + (k + 1) - 1) =
        2 + (D - 1) * (2 * (∑ j ∈ Finset.range (2 + k - 1), (D - 1) ^ j) +
          3 * (D - 1) ^ (2 + k - 1)) := by
      have h1 : 2 + (k + 1) - 1 = (2 + k - 1) + 1 := by omega
      rw [h1, Finset.sum_range_succ', pow_zero, pow_succ']
      simp_rw [pow_succ']
      rw [← Finset.mul_sum]
      ring
    rw [hrec]
    have hpow_ge : 2 ≤ D ^ (2 + k - 1) := by
      calc 2 ≤ D := hD
        _ = D ^ 1 := (pow_one D).symm
        _ ≤ D ^ (2 + k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hstep : 2 + (D - 1) * (2 * (∑ j ∈ Finset.range (2 + k - 1), (D - 1) ^ j) +
          3 * (D - 1) ^ (2 + k - 1)) ≤ 2 + (D - 1) * (3 * D ^ (2 + k - 1)) := by
      gcongr
      exact ih (by omega)
    have hpow_eq : D ^ (2 + (k + 1) - 1) = D * D ^ (2 + k - 1) := by
      have : 2 + (k + 1) - 1 = (2 + k - 1) + 1 := by omega
      rw [this, pow_succ']
    rw [hpow_eq]
    have hmul : (D - 1) * (3 * D ^ (2 + k - 1)) + 3 * D ^ (2 + k - 1) =
        3 * (D * D ^ (2 + k - 1)) := by
      have hsub : (D - 1) + 1 = D := by omega
      calc (D - 1) * (3 * D ^ (2 + k - 1)) + 3 * D ^ (2 + k - 1)
          = ((D - 1) + 1) * (3 * D ^ (2 + k - 1)) := by ring
        _ = D * (3 * D ^ (2 + k - 1)) := by rw [hsub]
        _ = 3 * (D * D ^ (2 + k - 1)) := by ring
    omega

private lemma twice_edges_le_three_pow {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {t d : ℕ} (ht : 1 ≤ t)
    (hdeg : ∀ v, G.degree v ≤ d) (hfar : ¬ HasFarEdges G t) :
    2 * G.edgeFinset.card ≤ 3 * d ^ t := by
  -- Handle `E = ∅` first.
  by_cases hempty : G.edgeFinset = ∅
  · simp [hempty]
  -- Handle `t = 1`.
  by_cases ht1 : t = 1
  · subst ht1
    rw [pow_one]
    have h1 := card_edgeFinset_le_of_not_hasFarEdges_one G hdeg hfar
    by_cases hd2 : d = 2
    · subst hd2
      have : G.edgeFinset.card ≤ 3 := by simpa using h1.2
      omega
    · have := h1.1 hd2
      omega
  have ht2 : 2 ≤ t := by omega
  -- Pick a vertex `u` of maximum degree `Δ = G.degree u`.
  have hVne : (Finset.univ : Finset V).Nonempty := by
    obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    induction e using Sym2.ind with
    | _ a _ => exact ⟨a, Finset.mem_univ a⟩
  obtain ⟨u, _, hu_max⟩ := Finset.exists_max_image Finset.univ (fun v => G.degree v) hVne
  set Δ := G.degree u with hΔ_def
  have hΔ_le : Δ ≤ d := hdeg u
  have hdeg_Δ : ∀ v, G.degree v ≤ Δ := fun v => hu_max v (Finset.mem_univ v)
  have hΔ_pos : 1 ≤ Δ := by
    obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    induction e using Sym2.ind with
    | _ a b =>
      have hab : G.Adj a b := SimpleGraph.mem_edgeFinset.mp he
      have h1 : 1 ≤ G.degree a := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.one_le_card.mpr ⟨b, (G.mem_neighborFinset _ _).mpr hab⟩
      exact h1.trans (hdeg_Δ a)
  -- Handle `Δ = 1`: at most 1 edge total.
  by_cases hΔ1 : Δ = 1
  · have hle1 : G.edgeFinset.card ≤ 1 := by
      by_contra hgt
      push Not at hgt
      obtain ⟨e1, he1, e2, he2, hne⟩ := Finset.one_lt_card.mp hgt
      induction e1 using Sym2.ind with
      | _ a b =>
        induction e2 using Sym2.ind with
        | _ c e =>
          have hab : G.Adj a b := SimpleGraph.mem_edgeFinset.mp he1
          have hce : G.Adj c e := SimpleGraph.mem_edgeFinset.mp he2
          -- Since every vertex has degree ≤ 1, any vertex in `{a, b}` has no walk to `{c, e}`!
          have huniq : ∀ x y z : V, G.Adj x y → G.Adj x z → y = z := by
            intro x y z hxy hxz
            by_contra hyz
            have h2 : 2 ≤ G.degree x := by
              rw [← SimpleGraph.card_neighborFinset_eq_degree]
              calc 2 = ({y, z} : Finset V).card := (Finset.card_pair hyz).symm
                _ ≤ (G.neighborFinset x).card := Finset.card_le_card (by
                    intro q hq
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
                    rw [SimpleGraph.mem_neighborFinset]
                    rcases hq with rfl | rfl <;> assumption)
            have := hdeg_Δ x
            omega
          have hdisj : a ≠ c ∧ a ≠ e ∧ b ≠ c ∧ b ≠ e := by
            refine ⟨?_, ?_, ?_, ?_⟩
            · rintro rfl; exact hne (by rw [huniq a b e hab hce])
            · rintro rfl; exact hne (by rw [huniq a b c hab hce.symm, Sym2.eq_swap])
            · rintro rfl; exact hne (by rw [huniq b a e hab.symm hce, Sym2.eq_swap])
            · rintro rfl; exact hne (by rw [huniq b a c hab.symm hce.symm])
          -- In a Δ ≤ 1 graph, any walk from `a` or `b` stays inside `{a, b}`!
          have hstay : ∀ {p q : V}, p ∈ ({a, b} : Set V) → G.Walk p q → q ∈ ({a, b} : Set V) := by
            intro p q hp W
            induction W with
            | nil => exact hp
            | @cons x y z hxy _ ih =>
              apply ih
              rcases hp with hxa | hxb
              · rw [hxa] at hxy; exact Or.inr (huniq a y b hxy hab)
              · rw [hxb] at hxy; exact Or.inl (huniq b y a hxy hab.symm)
          apply hfar
          refine ⟨a, b, c, e, hab, hce, ?_⟩
          intro p hp q hq
          have htop : G.edist p q = ⊤ := by
            by_contra hne_top
            obtain ⟨W, _⟩ := G.exists_walk_of_edist_ne_top hne_top
            have hqin := hstay hp W
            rcases hqin with hqa | hqb <;> rcases hq with hqc | hqe
            · exact hdisj.1 (hqa.symm.trans hqc)
            · exact hdisj.2.1 (hqa.symm.trans hqe)
            · exact hdisj.2.2.1 (hqb.symm.trans hqc)
            · exact hdisj.2.2.2 (hqb.symm.trans hqe)
          rw [htop]
          exact le_top
    have hd_pos : 1 ≤ d := by omega
    have : 1 ≤ d ^ t := Nat.one_le_pow t d hd_pos
    omega
  have hΔ2 : 2 ≤ Δ := by omega
  -- It suffices to prove `2 * G.edgeFinset.card ≤ 3 * Δ ^ t`, since `Δ ≤ d`.
  suffices hmain : 2 * G.edgeFinset.card ≤ 3 * Δ ^ t by
    exact hmain.trans (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hΔ_le t))
  -- Define distance layers from `u`.
  let D : ℕ → Finset V := fun j => Finset.univ.filter (fun w => G.edist u w = (j : ℕ∞))
  let Nu : Finset V := G.neighborFinset u
  have hNu_card : Nu.card = Δ := SimpleGraph.card_neighborFinset_eq_degree G u
  have hD0 : D 0 = {u} := by
    ext w
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Nat.cast_zero, SimpleGraph.edist_eq_zero_iff]
    exact eq_comm
  have hD1 : D 1 = Nu := by
    ext w
    simp only [D, Nu, Finset.mem_filter, Finset.mem_univ, true_and,
      SimpleGraph.mem_neighborFinset]
    constructor
    · intro hw
      obtain ⟨p, hp, h0⟩ := exists_pred_of_edist_eq_succ (k := 0) hw
      have hpu : u = p := SimpleGraph.edist_eq_zero_iff.mp h0
      rwa [hpu]
    · intro hadj
      apply le_antisymm (adj_edist_le_one hadj)
      exact one_le_edist_iff_ne.mpr hadj.ne
  -- Helper: any vertex in `D (j + 1)` has a neighbor in `D j`.
  have hpred_in : ∀ j : ℕ, ∀ w ∈ D (j + 1), ∃ p ∈ D j, G.Adj p w := by
    intro j w hw
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    obtain ⟨p, hp, hdist⟩ := exists_pred_of_edist_eq_succ hw
    exact ⟨p, hdist, hp⟩
  -- Helper: layers are pairwise disjoint.
  have hD_disj : ∀ i j, i ≠ j → Disjoint (D i) (D j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro w hwi hwj
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hwi hwj
    exact hij (ENat.natCast_inj.mp (hwi.symm.trans hwj))
  -- Helper: if `w ∈ D i` and `G.Adj w z`, then `G.edist u z ≤ i + 1` and `i ≤ G.edist u z + 1`.
  have hadj_dist_le : ∀ {i : ℕ} {w z : V}, w ∈ D i → G.Adj w z → G.edist u z ≤ ((i + 1 : ℕ) : ℕ∞) := by
    intro i w z hw hadj
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    calc G.edist u z ≤ G.edist u w + G.edist w z := G.edist_triangle
      _ ≤ (i : ℕ∞) + 1 := by rw [hw]; have := adj_edist_le_one hadj; gcongr
      _ = ((i + 1 : ℕ) : ℕ∞) := by simp [Nat.cast_add]
  -- Size bound `|D (j + 1)| ≤ Δ * (Δ - 1) ^ j` for all `j`.
  have hD_card : ∀ j : ℕ, (D (j + 1)).card ≤ Δ * (Δ - 1) ^ j := by
    intro j
    induction j with
    | zero =>
      simp [hD1, hNu_card]
    | succ j ih =>
      -- Every `w ∈ D (j + 2)` has a neighbor in `D (j + 1)`, so `D (j + 2) ⊆ ⋃_{p ∈ D(j+1)} (N(p) ∩ D(j+2))`.
      have hsub : D (j + 2) ⊆ (D (j + 1)).biUnion (fun p => G.neighborFinset p ∩ D (j + 2)) := by
        intro w hw
        obtain ⟨p, hp, hadj⟩ := hpred_in (j + 1) w hw
        exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hadj, hw⟩⟩
      have hstep : (D (j + 2)).card ≤ (D (j + 1)).card * (Δ - 1) := by
        calc (D (j + 2)).card
            ≤ ((D (j + 1)).biUnion (fun p => G.neighborFinset p ∩ D (j + 2))).card :=
              Finset.card_le_card hsub
          _ ≤ ∑ p ∈ D (j + 1), (G.neighborFinset p ∩ D (j + 2)).card := Finset.card_biUnion_le
          _ ≤ ∑ _p ∈ D (j + 1), (Δ - 1) := by
              refine Finset.sum_le_sum fun p hp => ?_
              obtain ⟨q, hq, hqp⟩ := hpred_in j p hp
              have hq_mem : q ∈ G.neighborFinset p := (G.mem_neighborFinset _ _).mpr hqp.symm
              have hq_not : q ∉ D (j + 2) :=
                Finset.disjoint_left.mp (hD_disj j (j + 2) (by omega)) hq
              have hss : G.neighborFinset p ∩ D (j + 2) ⊆ (G.neighborFinset p).erase q := by
                intro z hz
                rw [Finset.mem_inter] at hz
                rw [Finset.mem_erase]
                exact ⟨fun hzq => hq_not (hzq ▸ hz.2), hz.1⟩
              calc (G.neighborFinset p ∩ D (j + 2)).card
                  ≤ ((G.neighborFinset p).erase q).card := Finset.card_le_card hss
                _ = (G.neighborFinset p).card - 1 := Finset.card_erase_of_mem hq_mem
                _ = G.degree p - 1 := by rw [SimpleGraph.card_neighborFinset_eq_degree]
                _ ≤ Δ - 1 := Nat.sub_le_sub_right (hdeg_Δ p) 1
          _ = (D (j + 1)).card * (Δ - 1) := by simp
      calc (D (j + 2)).card ≤ (D (j + 1)).card * (Δ - 1) := hstep
        _ ≤ (Δ * (Δ - 1) ^ j) * (Δ - 1) := Nat.mul_le_mul_right _ ih
        _ = Δ * (Δ - 1) ^ (j + 1) := by rw [pow_succ, mul_assoc]
  -- Define `k(p) = |{v ∈ Nu | G.edist v p = t - 2}|` for `p ∈ D (t - 1)`.
  let Kv : V → Finset V := fun p => Nu.filter (fun v => G.edist v p = ((t - 2 : ℕ) : ℕ∞))
  let kFn : V → ℕ := fun p => (Kv p).card
  have hk_pos : ∀ p ∈ D (t - 1), 1 ≤ kFn p := by
    intro p hp
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have ht1' : t - 1 = (t - 2) + 1 := by omega
    rw [ht1'] at hp
    obtain ⟨v, huv, hvdist⟩ := exists_first_of_edist_eq_succ hp
    refine Finset.one_le_card.mpr ⟨v, ?_⟩
    exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr huv, hvdist⟩
  -- Bound `∑_{p ∈ D(t-1)} k(p) ≤ Δ * (Δ - 1)^(t - 2)`.
  have hk_sum_le : ∑ p ∈ D (t - 1), kFn p ≤ Δ * (Δ - 1) ^ (t - 2) := by
    -- Swap sums: `∑_{p ∈ D(t-1)} k(p) = ∑_{v ∈ Nu} |T_{t-2}(v)|`.
    let Tv : V → ℕ → Finset V := fun v j =>
      (D (j + 1)).filter (fun w => G.edist v w = (j : ℕ∞))
    have hswap : ∑ p ∈ D (t - 1), kFn p = ∑ v ∈ Nu, (Tv v (t - 2)).card := by
      have ht1' : (t - 2) + 1 = t - 1 := by omega
      simp only [kFn, Kv, Tv, ht1', Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Finset.sum_comm]
    rw [hswap]
    have hTv_card : ∀ v ∈ Nu, ∀ j : ℕ, (Tv v j).card ≤ (Δ - 1) ^ j := by
      intro v hv j
      have huv : G.Adj u v := (G.mem_neighborFinset _ _).mp hv
      induction j with
      | zero =>
        have hsub : Tv v 0 ⊆ {v} := by
          intro w hw
          simp only [Tv, Finset.mem_filter, Finset.mem_singleton] at hw ⊢
          exact (SimpleGraph.edist_eq_zero_iff.mp hw.2).symm
        calc (Tv v 0).card ≤ ({v} : Finset V).card := Finset.card_le_card hsub
          _ = 1 := Finset.card_singleton v
          _ = (Δ - 1) ^ 0 := by simp
      | succ j ih =>
        have hsub : Tv v (j + 1) ⊆ (Tv v j).biUnion (fun p => G.neighborFinset p ∩ D (j + 2)) := by
          intro w hw
          simp only [Tv, Finset.mem_filter] at hw
          obtain ⟨p, hpw, hvdist⟩ := exists_pred_of_edist_eq_succ hw.2
          have hp_in_D : p ∈ D (j + 1) := by
            simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
            have hle1 : G.edist u p ≤ ((j + 1 : ℕ) : ℕ∞) := by
              calc G.edist u p ≤ G.edist u v + G.edist v p := G.edist_triangle
                _ ≤ 1 + (j : ℕ∞) := by rw [hvdist]; have := adj_edist_le_one huv; gcongr
                _ = ((j + 1 : ℕ) : ℕ∞) := by simp [Nat.cast_add, add_comm]
            have hge1 : ((j + 1 : ℕ) : ℕ∞) ≤ G.edist u p := by
              have htri : G.edist u w ≤ G.edist u p + G.edist p w := G.edist_triangle
              rw [hw.1] at htri
              have htri' : ((j + 2 : ℕ) : ℕ∞) ≤ G.edist u p + 1 :=
                htri.trans (by have := adj_edist_le_one hpw; gcongr)
              cases hval : G.edist u p with
              | top => simp
              | coe m =>
                rw [hval] at htri'
                have : j + 2 ≤ m + 1 := ENat.natCast_le_natCast.mp (by simpa [Nat.cast_add] using htri')
                exact ENat.natCast_le_natCast.mpr (by omega)
            exact le_antisymm hle1 hge1
          exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨hp_in_D, hvdist⟩,
            Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hpw, hw.1⟩⟩
        calc (Tv v (j + 1)).card
            ≤ ((Tv v j).biUnion (fun p => G.neighborFinset p ∩ D (j + 2))).card :=
              Finset.card_le_card hsub
          _ ≤ ∑ p ∈ Tv v j, (G.neighborFinset p ∩ D (j + 2)).card := Finset.card_biUnion_le
          _ ≤ ∑ _p ∈ Tv v j, (Δ - 1) := by
              refine Finset.sum_le_sum fun p hp => ?_
              have hpD : p ∈ D (j + 1) := (Finset.mem_filter.mp hp).1
              obtain ⟨q, hq, hqp⟩ := hpred_in j p hpD
              have hq_mem : q ∈ G.neighborFinset p := (G.mem_neighborFinset _ _).mpr hqp.symm
              have hq_not : q ∉ D (j + 2) :=
                Finset.disjoint_left.mp (hD_disj j (j + 2) (by omega)) hq
              have hss : G.neighborFinset p ∩ D (j + 2) ⊆ (G.neighborFinset p).erase q := by
                intro z hz
                rw [Finset.mem_inter] at hz
                rw [Finset.mem_erase]
                exact ⟨fun hzq => hq_not (hzq ▸ hz.2), hz.1⟩
              calc (G.neighborFinset p ∩ D (j + 2)).card
                  ≤ ((G.neighborFinset p).erase q).card := Finset.card_le_card hss
                _ = (G.neighborFinset p).card - 1 := Finset.card_erase_of_mem hq_mem
                _ = G.degree p - 1 := by rw [SimpleGraph.card_neighborFinset_eq_degree]
                _ ≤ Δ - 1 := Nat.sub_le_sub_right (hdeg_Δ p) 1
          _ = (Tv v j).card * (Δ - 1) := by simp
          _ ≤ (Δ - 1) ^ j * (Δ - 1) := Nat.mul_le_mul_right _ ih
          _ = (Δ - 1) ^ (j + 1) := by rw [pow_succ]
    calc ∑ v ∈ Nu, (Tv v (t - 2)).card
        ≤ ∑ _v ∈ Nu, (Δ - 1) ^ (t - 2) := Finset.sum_le_sum fun v hv => hTv_card v hv (t - 2)
      _ = Δ * (Δ - 1) ^ (t - 2) := by simp [hNu_card]
  -- Define `s(z) = ∑_{p ∈ N(z) ∩ D(t-1)} k(p)` for `z ∈ D t`, and `0` otherwise.
  let sFn : V → ℕ := fun z =>
    if z ∈ D t then ∑ p ∈ G.neighborFinset z ∩ D (t - 1), kFn p else 0
  let aFn : V → ℕ := fun z => (G.neighborFinset z ∩ D (t - 1)).card
  have ha_le_s : ∀ z ∈ D t, aFn z ≤ sFn z := by
    intro z hz
    simp only [sFn, hz, ↓reduceIte, aFn, Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun p hp => hk_pos p (Finset.mem_inter.mp hp).2
  -- Partition `G.edgeFinset` into 4 parts:
  -- `E_low`: at least one endpoint in `B_{t-2}` (edist ≤ t - 2)
  -- `E_mid`: both endpoints in `D (t - 1)`
  -- `E_cross`: one endpoint in `D (t - 1)` and one in `D t`
  -- `E_far`: both endpoints at edist ≥ t from `u`.
  let isLow : V → Prop := fun w => G.edist u w ≤ ((t - 2 : ℕ) : ℕ∞)
  let isFarV : V → Prop := fun w => (t : ℕ∞) ≤ G.edist u w
  let E_low := G.edgeFinset.filter (fun e => ∃ w ∈ e, isLow w)
  let E_mid := G.edgeFinset.filter (fun e => ∀ w ∈ e, w ∈ D (t - 1))
  let E_cross := G.edgeFinset.filter (fun e => (∃ w ∈ e, w ∈ D (t - 1)) ∧ (∃ z ∈ e, z ∈ D t))
  let E_far := G.edgeFinset.filter (fun e => ∀ w ∈ e, isFarV w)
  have hE_cover : G.edgeFinset.card ≤ E_low.card + E_mid.card + E_cross.card + E_far.card := by
    have hsub : G.edgeFinset ⊆ E_low ∪ E_mid ∪ E_cross ∪ E_far := by
      intro e he
      induction e using Sym2.ind with
      | _ x y =>
        have hxy : G.Adj x y := SimpleGraph.mem_edgeFinset.mp he
        by_cases hlow : isLow x ∨ isLow y
        · apply Finset.mem_union_left; apply Finset.mem_union_left; apply Finset.mem_union_left
          refine Finset.mem_filter.mpr ⟨he, ?_⟩
          rcases hlow with hx | hy
          · exact ⟨x, by simp, hx⟩
          · exact ⟨y, by simp, hy⟩
        push Not at hlow
        -- Both `x` and `y` have `edist u · ≥ t - 1`.
        have hge_x : ((t - 1 : ℕ) : ℕ∞) ≤ G.edist u x := by
          cases hval : G.edist u x with
          | top => simp
          | coe m =>
            simp only [isLow, hval, ENat.natCast_le_natCast, not_le] at hlow
            exact ENat.natCast_le_natCast.mpr (by omega)
        have hge_y : ((t - 1 : ℕ) : ℕ∞) ≤ G.edist u y := by
          cases hval : G.edist u y with
          | top => simp
          | coe m =>
            simp only [isLow, hval, ENat.natCast_le_natCast, not_le] at hlow
            exact ENat.natCast_le_natCast.mpr (by omega)
        by_cases hfar_xy : isFarV x ∧ isFarV y
        · apply Finset.mem_union_right
          refine Finset.mem_filter.mpr ⟨he, ?_⟩
          intro w hw
          simp only [Sym2.mem_iff] at hw
          rcases hw with rfl | rfl <;> [exact hfar_xy.1; exact hfar_xy.2]
        -- At least one of `x, y` has `edist u · = t - 1`, so the other has `edist u · ∈ {t - 1, t}`.
        have hmem_D : ∀ z, ((t - 1 : ℕ) : ℕ∞) ≤ G.edist u z → ¬ isFarV z → z ∈ D (t - 1) := by
          intro z h1 h2
          simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
          cases hval : G.edist u z with
          | top => exfalso; exact h2 (by simp [isFarV, hval])
          | coe m =>
            rw [hval] at h1
            simp only [isFarV, hval, ENat.natCast_le_natCast, not_le] at h2
            have h1' := ENat.natCast_le_natCast.mp h1
            have : m = t - 1 := by omega
            simp [this]
        have hpartner : ∀ p q, p ∈ D (t - 1) → G.Adj p q → ((t - 1 : ℕ) : ℕ∞) ≤ G.edist u q →
            q ∈ D (t - 1) ∨ q ∈ D t := by
          intro p q hp hpq hgeq
          have hleq := hadj_dist_le hp hpq
          have ht1' : (t - 1) + 1 = t := by omega
          rw [ht1'] at hleq
          cases hval : G.edist u q with
          | top => rw [hval] at hleq; simp at hleq
          | coe m =>
            rw [hval] at hgeq hleq
            have h1 := ENat.natCast_le_natCast.mp hgeq
            have h2 := ENat.natCast_le_natCast.mp hleq
            have hcases : m = t - 1 ∨ m = t := by omega
            rcases hcases with rfl | rfl
            · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hval⟩)
            · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hval⟩)
        by_cases hx_far : isFarV x
        · have hy_not : ¬ isFarV y := fun hy => hfar_xy ⟨hx_far, hy⟩
          have hyD : y ∈ D (t - 1) := hmem_D y hge_y hy_not
          rcases hpartner y x hyD hxy.symm hge_x with hxD | hxDt
          · exfalso
            have hx_eq := (Finset.mem_filter.mp hxD).2
            dsimp only [isFarV] at hx_far
            rw [hx_eq] at hx_far
            have := ENat.natCast_le_natCast.mp hx_far
            omega
          · apply Finset.mem_union_left; apply Finset.mem_union_right
            exact Finset.mem_filter.mpr ⟨he, ⟨y, by simp, hyD⟩, ⟨x, by simp, hxDt⟩⟩
        · have hxD : x ∈ D (t - 1) := hmem_D x hge_x hx_far
          rcases hpartner x y hxD hxy hge_y with hyD | hyDt
          · apply Finset.mem_union_left; apply Finset.mem_union_left; apply Finset.mem_union_right
            refine Finset.mem_filter.mpr ⟨he, ?_⟩
            intro w hw; simp only [Sym2.mem_iff] at hw
            rcases hw with rfl | rfl <;> assumption
          · apply Finset.mem_union_left; apply Finset.mem_union_right
            exact Finset.mem_filter.mpr ⟨he, ⟨x, by simp, hxD⟩, ⟨y, by simp, hyDt⟩⟩
    calc G.edgeFinset.card
        ≤ (E_low ∪ E_mid ∪ E_cross ∪ E_far).card := Finset.card_le_card hsub
      _ ≤ (E_low ∪ E_mid ∪ E_cross).card + E_far.card := Finset.card_union_le _ _
      _ ≤ (E_low ∪ E_mid).card + E_cross.card + E_far.card := by gcongr; exact Finset.card_union_le _ _
      _ ≤ E_low.card + E_mid.card + E_cross.card + E_far.card := by gcongr; exact Finset.card_union_le _ _
  -- Step 1: Bound `E_low.card ≤ Δ * ∑_{j=0}^{t-2} (Δ - 1)^j`.
  have hE_low : E_low.card ≤ Δ * ∑ j ∈ Finset.range (t - 1), (Δ - 1) ^ j := by
    let Fj : ℕ → Finset (Sym2 V) := fun j =>
      G.edgeFinset.filter (fun e => (∃ w ∈ e, w ∈ D j) ∧ ∀ z ∈ e, (j : ℕ∞) ≤ G.edist u z)
    have hsub : E_low ⊆ (Finset.range (t - 1)).biUnion Fj := by
      intro e he
      induction e using Sym2.ind with
      | _ x y =>
        rw [Finset.mem_filter] at he
        obtain ⟨heG, w, hw, hlow⟩ := he
        have hmin : ∃ j < t - 1, (x ∈ D j ∨ y ∈ D j) ∧
            (j : ℕ∞) ≤ G.edist u x ∧ (j : ℕ∞) ≤ G.edist u y := by
          have hw' : G.edist u w ≤ ((t - 2 : ℕ) : ℕ∞) := hlow
          have hne_x_or_y : G.edist u x ≤ ((t - 2 : ℕ) : ℕ∞) ∨ G.edist u y ≤ ((t - 2 : ℕ) : ℕ∞) := by
            simp only [Sym2.mem_iff] at hw
            rcases hw with rfl | rfl <;> [exact Or.inl hw'; exact Or.inr hw']
          by_cases hxy_le : G.edist u x ≤ G.edist u y
          · have hx_le : G.edist u x ≤ ((t - 2 : ℕ) : ℕ∞) := by
              rcases hne_x_or_y with h | h
              · exact h
              · exact hxy_le.trans h
            cases hval : G.edist u x with
            | top => rw [hval] at hx_le; simp at hx_le
            | coe j =>
              rw [hval] at hx_le hxy_le
              have hj : j < t - 1 := by have := ENat.natCast_le_natCast.mp hx_le; omega
              exact ⟨j, hj, Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hval⟩),
                le_rfl, hxy_le⟩
          · push Not at hxy_le
            have hy_le : G.edist u y ≤ ((t - 2 : ℕ) : ℕ∞) := by
              rcases hne_x_or_y with h | h
              · exact hxy_le.le.trans h
              · exact h
            cases hval : G.edist u y with
            | top => rw [hval] at hy_le; simp at hy_le
            | coe j =>
              rw [hval] at hy_le hxy_le
              have hj : j < t - 1 := by have := ENat.natCast_le_natCast.mp hy_le; omega
              exact ⟨j, hj, Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hval⟩),
                hxy_le.le, le_rfl⟩
        obtain ⟨j, hj, hxyD, hge_x, hge_y⟩ := hmin
        refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj, Finset.mem_filter.mpr ⟨heG, ?_, ?_⟩⟩
        · rcases hxyD with hx | hy
          · exact ⟨x, by simp, hx⟩
          · exact ⟨y, by simp, hy⟩
        · intro z hz; simp only [Sym2.mem_iff] at hz
          rcases hz with rfl | rfl <;> assumption
    have hFj_card : ∀ j : ℕ, (Fj j).card ≤ Δ * (Δ - 1) ^ j := by
      intro j
      cases j with
      | zero =>
        have hsub0 : Fj 0 ⊆ G.incidenceFinset u := by
          intro e he
          obtain ⟨heG, ⟨w, hw, hw0⟩, _⟩ := Finset.mem_filter.mp he
          rw [hD0, Finset.mem_singleton] at hw0
          subst hw0
          exact SimpleGraph.mem_incidenceFinset.mpr ⟨SimpleGraph.mem_edgeFinset.mp heG, hw⟩
        calc (Fj 0).card ≤ (G.incidenceFinset u).card := Finset.card_le_card hsub0
          _ = G.degree u := G.card_incidenceFinset_eq_degree u
          _ = Δ * (Δ - 1) ^ 0 := by simp [hΔ_def]
      | succ j =>
        have hsub_j : Fj (j + 1) ⊆
            (D (j + 1)).biUnion (fun p =>
              ((G.neighborFinset p).filter (fun z => ((j + 1 : ℕ) : ℕ∞) ≤ G.edist u z)).image
                (fun z => s(p, z))) := by
          intro e he
          induction e using Sym2.ind with
          | _ x y =>
            obtain ⟨heG, ⟨w, hw, hwD⟩, hall⟩ := Finset.mem_filter.mp he
            have hxy : G.Adj x y := SimpleGraph.mem_edgeFinset.mp heG
            simp only [Sym2.mem_iff] at hw
            rcases hw with hwx | hwy
            · rw [hwx] at hwD
              refine Finset.mem_biUnion.mpr ⟨x, hwD, Finset.mem_image.mpr ⟨y, ?_, rfl⟩⟩
              exact Finset.mem_filter.mpr
                ⟨(G.mem_neighborFinset _ _).mpr hxy, hall y (by simp)⟩
            · rw [hwy] at hwD
              refine Finset.mem_biUnion.mpr ⟨y, hwD, Finset.mem_image.mpr ⟨x, ?_, Sym2.eq_swap⟩⟩
              exact Finset.mem_filter.mpr
                ⟨(G.mem_neighborFinset _ _).mpr hxy.symm, hall x (by simp)⟩
        calc (Fj (j + 1)).card
            ≤ ((D (j + 1)).biUnion (fun p =>
                ((G.neighborFinset p).filter (fun z => ((j + 1 : ℕ) : ℕ∞) ≤ G.edist u z)).image
                  (fun z => s(p, z)))).card := Finset.card_le_card hsub_j
          _ ≤ ∑ p ∈ D (j + 1),
                (((G.neighborFinset p).filter (fun z => ((j + 1 : ℕ) : ℕ∞) ≤ G.edist u z)).image
                  (fun z => s(p, z))).card := Finset.card_biUnion_le
          _ ≤ ∑ p ∈ D (j + 1),
                ((G.neighborFinset p).filter (fun z => ((j + 1 : ℕ) : ℕ∞) ≤ G.edist u z)).card :=
              Finset.sum_le_sum fun _ _ => Finset.card_image_le
          _ ≤ ∑ _p ∈ D (j + 1), (Δ - 1) := by
              refine Finset.sum_le_sum fun p hp => ?_
              obtain ⟨q, hq, hqp⟩ := hpred_in j p hp
              have hq_mem : q ∈ G.neighborFinset p := (G.mem_neighborFinset _ _).mpr hqp.symm
              have hq_dist : G.edist u q = (j : ℕ∞) := (Finset.mem_filter.mp hq).2
              have hss : (G.neighborFinset p).filter (fun z => ((j + 1 : ℕ) : ℕ∞) ≤ G.edist u z) ⊆
                  (G.neighborFinset p).erase q := by
                intro z hz
                rw [Finset.mem_filter] at hz
                rw [Finset.mem_erase]
                refine ⟨?_, hz.1⟩
                rintro rfl
                rw [hq_dist] at hz
                have := ENat.natCast_le_natCast.mp hz.2
                omega
              calc ((G.neighborFinset p).filter _).card
                  ≤ ((G.neighborFinset p).erase q).card := Finset.card_le_card hss
                _ = (G.neighborFinset p).card - 1 := Finset.card_erase_of_mem hq_mem
                _ = G.degree p - 1 := by rw [SimpleGraph.card_neighborFinset_eq_degree]
                _ ≤ Δ - 1 := Nat.sub_le_sub_right (hdeg_Δ p) 1
          _ = (D (j + 1)).card * (Δ - 1) := by simp
          _ ≤ (Δ * (Δ - 1) ^ j) * (Δ - 1) := Nat.mul_le_mul_right _ (hD_card j)
          _ = Δ * (Δ - 1) ^ (j + 1) := by rw [pow_succ, mul_assoc]
    calc E_low.card
        ≤ ((Finset.range (t - 1)).biUnion Fj).card := Finset.card_le_card hsub
      _ ≤ ∑ j ∈ Finset.range (t - 1), (Fj j).card := Finset.card_biUnion_le
      _ ≤ ∑ j ∈ Finset.range (t - 1), Δ * (Δ - 1) ^ j :=
          Finset.sum_le_sum fun j _ => hFj_card j
      _ = Δ * ∑ j ∈ Finset.range (t - 1), (Δ - 1) ^ j := by rw [← Finset.mul_sum]
  -- Step 2: `E_cross.card = ∑_{z ∈ D t} aFn z`.
  have hE_cross : E_cross.card = ∑ z ∈ D t, aFn z := by
    have hdisj_dt : Disjoint (D (t - 1)) (D t) := hD_disj (t - 1) t (by omega)
    have hbi : E_cross = (D t).biUnion (fun z => (G.neighborFinset z ∩ D (t - 1)).image (fun p => s(z, p))) := by
      ext e
      induction e using Sym2.ind with
      | _ x y =>
        simp only [E_cross, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image,
          Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_edgeFinset,
          SimpleGraph.mem_edgeSet, Sym2.mem_iff, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
          Prod.swap_prod_mk]
        constructor
        · rintro ⟨hxy, ⟨w, hwx | hwy, hw⟩, ⟨z, hzx | hzy, hz⟩⟩
          · exact absurd (hzx ▸ hz) (Finset.disjoint_left.mp hdisj_dt (hwx ▸ hw))
          · exact ⟨y, hzy ▸ hz, x, ⟨hxy.symm, hwx ▸ hw⟩, Or.inr ⟨rfl, rfl⟩⟩
          · exact ⟨x, hzx ▸ hz, y, ⟨hxy, hwy ▸ hw⟩, Or.inl ⟨rfl, rfl⟩⟩
          · exact absurd (hzy ▸ hz) (Finset.disjoint_left.mp hdisj_dt (hwy ▸ hw))
        · rintro ⟨z, hz, p, ⟨hzp, hp⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact ⟨hzp, ⟨p, Or.inr rfl, hp⟩, ⟨z, Or.inl rfl, hz⟩⟩
          · exact ⟨hzp.symm, ⟨p, Or.inl rfl, hp⟩, ⟨z, Or.inr rfl, hz⟩⟩
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun z hz => ?_
      rw [Finset.card_image_of_injOn]
      intro p1 hp1 p2 hp2 heq
      simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
      rcases heq with ⟨_, h⟩ | ⟨_, h2⟩
      · exact h
      · exfalso
        exact Finset.disjoint_left.mp hdisj_dt (Finset.mem_inter.mp hp1).2 (h2 ▸ hz)
    · intro z1 hz1 z2 hz2 hne
      refine Finset.disjoint_left.mpr fun e he1 he2 => ?_
      obtain ⟨p1, hp1, rfl⟩ := Finset.mem_image.mp he1
      obtain ⟨p2, hp2, heq⟩ := Finset.mem_image.mp he2
      simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
      rcases heq with ⟨h, _⟩ | ⟨_, h2⟩
      · exact hne h.symm
      · exact Finset.disjoint_left.mp hdisj_dt (Finset.mem_inter.mp hp2).2 (h2 ▸ hz1)
  -- Step 3: `∑_{z ∈ D t} sFn z + 2 * E_mid.card ≤ Δ * (Δ - 1)^(t - 1)`.
  have hs_sum_le : ∑ z ∈ D t, sFn z + 2 * E_mid.card ≤ Δ * (Δ - 1) ^ (t - 1) := by
    have hmid_deg : 2 * E_mid.card = ∑ p ∈ D (t - 1), (G.neighborFinset p ∩ D (t - 1)).card := by
      -- Double count directed edges inside `D (t - 1)`.
      let dirMid := (D (t - 1)).biUnion (fun p =>
        (G.neighborFinset p ∩ D (t - 1)).image (fun q => (p, q)))
      have hcard_dir : dirMid.card = ∑ p ∈ D (t - 1), (G.neighborFinset p ∩ D (t - 1)).card := by
        rw [Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
        · intro p1 _ p2 _ hne
          refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
          obtain ⟨q1, _, rfl⟩ := Finset.mem_image.mp hx1
          obtain ⟨q2, _, heq⟩ := Finset.mem_image.mp hx2
          exact hne (Prod.mk.inj heq).1.symm
      rw [← hcard_dir]
      -- Fiber of `(p, q) ↦ s(p, q)` over each `e ∈ E_mid` has size 2.
      have hmaps : ∀ x ∈ dirMid, s(x.1, x.2) ∈ E_mid := by
        intro x hx
        obtain ⟨p, hp, hx'⟩ := Finset.mem_biUnion.mp hx
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx'
        rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hq
        refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hq.1, ?_⟩
        intro w hw; simp only [Sym2.mem_iff] at hw
        rcases hw with rfl | rfl <;> [exact hp; exact hq.2]
      have hfib_eq := Finset.sum_card_fiberwise_eq_card_filter dirMid E_mid
        (fun x : V × V => s(x.1, x.2))
      rw [Finset.filter_true_of_mem hmaps] at hfib_eq
      rw [← hfib_eq]
      have hfib : ∀ e ∈ E_mid, (dirMid.filter (fun x => s(x.1, x.2) = e)).card = 2 := by
        intro e he
        induction e using Sym2.ind with
        | _ a b =>
          obtain ⟨heG, hall⟩ := Finset.mem_filter.mp he
          have hab : G.Adj a b := SimpleGraph.mem_edgeFinset.mp heG
          have ha : a ∈ D (t - 1) := hall a (by simp)
          have hb : b ∈ D (t - 1) := hall b (by simp)
          have hset : dirMid.filter (fun x => s(x.1, x.2) = s(a, b)) = {(a, b), (b, a)} := by
            ext ⟨p, q⟩
            simp only [dirMid, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image,
              Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
              Finset.mem_singleton, Prod.mk.injEq, Sym2.eq, Sym2.rel_iff', Prod.swap_prod_mk]
            constructor
            · rintro ⟨_, h⟩
              exact h
            · rintro (⟨hpa, hqb⟩ | ⟨hpb, hqa⟩)
              · exact ⟨⟨p, hpa ▸ ha, q, ⟨hpa ▸ hqb ▸ hab, hqb ▸ hb⟩, rfl, rfl⟩, Or.inl ⟨hpa, hqb⟩⟩
              · exact ⟨⟨p, hpb ▸ hb, q, ⟨hpb ▸ hqa ▸ hab.symm, hqa ▸ ha⟩, rfl, rfl⟩, Or.inr ⟨hpb, hqa⟩⟩
          rw [hset, Finset.card_pair (fun h => hab.ne (Prod.mk.inj h).1)]
      rw [Finset.sum_congr rfl hfib]
      simp [mul_comm]
    -- Swap `∑_{z ∈ D t} sFn z = ∑_{p ∈ D(t-1)} k(p) * |N(p) ∩ D t|`.
    have hs_swap : ∑ z ∈ D t, sFn z = ∑ p ∈ D (t - 1), kFn p * (G.neighborFinset p ∩ D t).card := by
      have h1 : ∑ z ∈ D t, sFn z =
          ∑ z ∈ D t, ∑ p ∈ D (t - 1), if G.Adj z p then kFn p else 0 := by
        refine Finset.sum_congr rfl fun z hz => ?_
        simp only [sFn, hz, ↓reduceIte]
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext p
        simp [SimpleGraph.mem_neighborFinset, and_comm]
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
      congr 2
      ext z
      simp [SimpleGraph.mem_neighborFinset, G.adj_comm, and_comm]
    rw [hs_swap, hmid_deg, ← Finset.sum_add_distrib]
    have hpt : ∀ p ∈ D (t - 1),
        kFn p * (G.neighborFinset p ∩ D t).card + (G.neighborFinset p ∩ D (t - 1)).card ≤
          kFn p * (Δ - 1) := by
      intro p hp
      have hkp : 1 ≤ kFn p := hk_pos p hp
      -- `p ∈ D (t - 1)` has a neighbor in `D (t - 2)`, disjoint from `D (t - 1)` and `D t`.
      have ht1' : t - 1 = (t - 2) + 1 := by omega
      obtain ⟨q, hq, hqp⟩ := hpred_in (t - 2) p (ht1' ▸ hp)
      have hq_mem : q ∈ G.neighborFinset p := (G.mem_neighborFinset _ _).mpr hqp.symm
      have hdisj1 : Disjoint (G.neighborFinset p ∩ D t) (G.neighborFinset p ∩ D (t - 1)) :=
        Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
          (hD_disj t (t - 1) (by omega))
      have hss : (G.neighborFinset p ∩ D t) ∪ (G.neighborFinset p ∩ D (t - 1)) ⊆
          (G.neighborFinset p).erase q := by
        intro z hz
        rw [Finset.mem_erase]
        rcases Finset.mem_union.mp hz with hz1 | hz2
        · rw [Finset.mem_inter] at hz1
          exact ⟨fun hzq => Finset.disjoint_left.mp (hD_disj (t - 2) t (by omega)) hq (hzq ▸ hz1.2), hz1.1⟩
        · rw [Finset.mem_inter] at hz2
          exact ⟨fun hzq => Finset.disjoint_left.mp (hD_disj (t - 2) (t - 1) (by omega)) hq (hzq ▸ hz2.2), hz2.1⟩
      have hdeg_sum : (G.neighborFinset p ∩ D t).card + (G.neighborFinset p ∩ D (t - 1)).card ≤ Δ - 1 := by
        calc (G.neighborFinset p ∩ D t).card + (G.neighborFinset p ∩ D (t - 1)).card
            = ((G.neighborFinset p ∩ D t) ∪ (G.neighborFinset p ∩ D (t - 1))).card :=
              (Finset.card_union_of_disjoint hdisj1).symm
          _ ≤ ((G.neighborFinset p).erase q).card := Finset.card_le_card hss
          _ = (G.neighborFinset p).card - 1 := Finset.card_erase_of_mem hq_mem
          _ = G.degree p - 1 := by rw [SimpleGraph.card_neighborFinset_eq_degree]
          _ ≤ Δ - 1 := Nat.sub_le_sub_right (hdeg_Δ p) 1
      have hmul1 : (G.neighborFinset p ∩ D (t - 1)).card ≤
          kFn p * (G.neighborFinset p ∩ D (t - 1)).card :=
        Nat.le_mul_of_pos_left _ (by omega)
      calc kFn p * (G.neighborFinset p ∩ D t).card + (G.neighborFinset p ∩ D (t - 1)).card
          ≤ kFn p * (G.neighborFinset p ∩ D t).card +
              kFn p * (G.neighborFinset p ∩ D (t - 1)).card := Nat.add_le_add_left hmul1 _
        _ = kFn p * ((G.neighborFinset p ∩ D t).card + (G.neighborFinset p ∩ D (t - 1)).card) := by ring
        _ ≤ kFn p * (Δ - 1) := Nat.mul_le_mul_left _ hdeg_sum
    calc ∑ p ∈ D (t - 1), (kFn p * (G.neighborFinset p ∩ D t).card +
            (G.neighborFinset p ∩ D (t - 1)).card)
        ≤ ∑ p ∈ D (t - 1), kFn p * (Δ - 1) := Finset.sum_le_sum hpt
      _ = (∑ p ∈ D (t - 1), kFn p) * (Δ - 1) := by rw [← Finset.sum_mul]
      _ ≤ (Δ * (Δ - 1) ^ (t - 2)) * (Δ - 1) := Nat.mul_le_mul_right _ hk_sum_le
      _ = Δ * (Δ - 1) ^ (t - 1) := by
          have ht1' : t - 1 = (t - 2) + 1 := by omega
          rw [ht1', pow_succ, mul_assoc]
  -- Step 4: For every edge `x y ∈ E_far`, `Δ ≤ sFn x + sFn y`.
  have hfar_edge_sum : ∀ {x y : V}, G.Adj x y → isFarV x → isFarV y → Δ ≤ sFn x + sFn y := by
    intro x y hxy hfx hfy
    -- Define `M(w) = {v ∈ Nu | G.edist v w = t - 1}`.
    let Mv : V → Finset V := fun w => Nu.filter (fun v => G.edist v w = ((t - 1 : ℕ) : ℕ∞))
    have hNu_cov : Nu ⊆ Mv x ∪ Mv y := by
      intro v hv
      have huv : G.Adj u v := (G.mem_neighborFinset _ _).mp hv
      have hnot : ¬ ∀ a ∈ ({u, v} : Set V), ∀ b ∈ ({x, y} : Set V), (t : ℕ∞) ≤ G.edist a b := by
        intro hall
        exact hfar ⟨u, v, x, y, huv, hxy, hall⟩
      push Not at hnot
      obtain ⟨a, ha, b, hb, hlt⟩ := hnot
      have ha_eq : a = v := by
        rcases ha with hau | hav
        · rcases hb with hbx | hby
          · rw [hau, hbx] at hlt; exact absurd hlt (not_lt.mpr hfx)
          · rw [hau, hby] at hlt; exact absurd hlt (not_lt.mpr hfy)
        · exact hav
      rw [ha_eq] at hlt
      have hdist_eq : ∀ w, isFarV w → G.edist v w < (t : ℕ∞) → G.edist v w = ((t - 1 : ℕ) : ℕ∞) := by
        intro w hfw hvw_lt
        have htri : (t : ℕ∞) ≤ 1 + G.edist v w := by
          calc (t : ℕ∞) ≤ G.edist u w := hfw
            _ ≤ G.edist u v + G.edist v w := G.edist_triangle
            _ ≤ 1 + G.edist v w := by have := adj_edist_le_one huv; gcongr
        cases hval : G.edist v w with
        | top => rw [hval] at hvw_lt; simp at hvw_lt
        | coe m =>
          rw [hval] at htri hvw_lt
          have h1 : m < t := ENat.natCast_lt_natCast.mp hvw_lt
          have h2 : t ≤ 1 + m := ENat.natCast_le_natCast.mp (by simpa [Nat.cast_add] using htri)
          have : m = t - 1 := by omega
          simp [this]
      rw [Finset.mem_union]
      rcases hb with hbx | hby
      · rw [hbx] at hlt; exact Or.inl (Finset.mem_filter.mpr ⟨hv, hdist_eq x hfx hlt⟩)
      · rw [hby] at hlt; exact Or.inr (Finset.mem_filter.mpr ⟨hv, hdist_eq y hfy hlt⟩)
    have hMv_le_s : ∀ w, isFarV w → (Mv w).card ≤ sFn w := by
      intro w hfw
      by_cases hwD : w ∈ D t
      · simp only [sFn, hwD, ↓reduceIte]
        have hsub : Mv w ⊆ (G.neighborFinset w ∩ D (t - 1)).biUnion Kv := by
          intro v hv
          obtain ⟨hvNu, hvdist⟩ := Finset.mem_filter.mp hv
          have huv : G.Adj u v := (G.mem_neighborFinset _ _).mp hvNu
          have ht1' : t - 1 = (t - 2) + 1 := by omega
          rw [ht1'] at hvdist
          obtain ⟨p, hpw, hpdist⟩ := exists_pred_of_edist_eq_succ hvdist
          have hpD : p ∈ D (t - 1) := by
            simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
            have hle1 : G.edist u p ≤ ((t - 1 : ℕ) : ℕ∞) := by
              calc G.edist u p ≤ G.edist u v + G.edist v p := G.edist_triangle
                _ ≤ 1 + ((t - 2 : ℕ) : ℕ∞) := by rw [hpdist]; have := adj_edist_le_one huv; gcongr
                _ = ((t - 1 : ℕ) : ℕ∞) := by
                    have : 1 + (t - 2) = t - 1 := by omega
                    rw [← this, Nat.cast_add, Nat.cast_one]
            have hge1 : ((t - 1 : ℕ) : ℕ∞) ≤ G.edist u p := by
              have htri : G.edist u w ≤ G.edist u p + G.edist p w := G.edist_triangle
              have hw_eq : G.edist u w = (t : ℕ∞) := (Finset.mem_filter.mp hwD).2
              rw [hw_eq] at htri
              have htri' : (t : ℕ∞) ≤ G.edist u p + 1 :=
                htri.trans (by have := adj_edist_le_one hpw; gcongr)
              cases hval : G.edist u p with
              | top => simp
              | coe m =>
                rw [hval] at htri'
                have : t ≤ m + 1 := ENat.natCast_le_natCast.mp (by simpa [Nat.cast_add] using htri')
                exact ENat.natCast_le_natCast.mpr (by omega)
            exact le_antisymm hle1 hge1
          exact Finset.mem_biUnion.mpr ⟨p,
            Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hpw.symm, hpD⟩,
            Finset.mem_filter.mpr ⟨hvNu, hpdist⟩⟩
        calc (Mv w).card
            ≤ ((G.neighborFinset w ∩ D (t - 1)).biUnion Kv).card := Finset.card_le_card hsub
          _ ≤ ∑ p ∈ G.neighborFinset w ∩ D (t - 1), kFn p := Finset.card_biUnion_le
      · -- If `w ∉ D t` and `isFarV w`, then `Mv w = ∅`.
        have hem : Mv w = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro v hv
          obtain ⟨hvNu, hvdist⟩ := Finset.mem_filter.mp hv
          have huv : G.Adj u v := (G.mem_neighborFinset _ _).mp hvNu
          have hle_t : G.edist u w ≤ (t : ℕ∞) := by
            calc G.edist u w ≤ G.edist u v + G.edist v w := G.edist_triangle
              _ ≤ 1 + ((t - 1 : ℕ) : ℕ∞) := by rw [hvdist]; have := adj_edist_le_one huv; gcongr
              _ = (t : ℕ∞) := by
                  have hsum_t : ((1 + (t - 1) : ℕ) : ℕ∞) = (t : ℕ∞) := by congr 1; omega
                  simpa [Nat.cast_add] using hsum_t
          exact hwD (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_antisymm hle_t hfw⟩)
        simp [hem]
    calc Δ = Nu.card := hNu_card.symm
      _ ≤ (Mv x ∪ Mv y).card := Finset.card_le_card hNu_cov
      _ ≤ (Mv x).card + (Mv y).card := Finset.card_union_le _ _
      _ ≤ sFn x + sFn y := Nat.add_le_add (hMv_le_s x hfx) (hMv_le_s y hfy)
  -- Step 5: Real-valued `phiWeight` inequality: `2 * (E_cross.card + E_far.card) ≤ 3 * ∑_{z ∈ D t} sFn z`.
  have hcross_far : 2 * (E_cross.card + E_far.card) ≤ 3 * ∑ z ∈ D t, sFn z := by
    have hΔR : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (show 0 < Δ by omega)
    suffices hR : ((Δ : ℝ) * ((E_cross.card : ℝ) + (E_far.card : ℝ))) ≤
        (3 / 2 : ℝ) * (Δ : ℝ) * (∑ z ∈ D t, (sFn z : ℝ)) by
      have hdiv : ((E_cross.card : ℝ) + (E_far.card : ℝ)) ≤
          (3 / 2 : ℝ) * (∑ z ∈ D t, (sFn z : ℝ)) := by nlinarith
      have h2 : (2 : ℝ) * ((E_cross.card : ℝ) + (E_far.card : ℝ)) ≤
          (3 : ℝ) * (∑ z ∈ D t, (sFn z : ℝ)) := by linarith
      have hcast : ((2 * (E_cross.card + E_far.card) : ℕ) : ℝ) ≤
          ((3 * ∑ z ∈ D t, sFn z : ℕ) : ℝ) := by
        simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_sum] using h2
      exact_mod_cast hcast
    -- Double-count `∑_{e ∈ E_far} (φ(s(x)) + φ(s(y)))`!
    let wV : V → ℝ := fun z => phiWeight (Δ : ℝ) (sFn z : ℝ)
    let farDeg : V → ℕ := fun z => (G.neighborFinset z |>.filter (fun y => isFarV y)).card
    have hfar_R : (Δ : ℝ) * (E_far.card : ℝ) ≤ ∑ z ∈ D t, wV z * (farDeg z : ℝ) := by
      -- Sum over all directed edges `(x, y)` of `E_far`:
      -- Every undirected edge `e = s(x, y) ∈ E_far` appears twice as `(x, y)` and `(y, x)`,
      -- contributing `wV x + wV y ≥ Δ`!
      let dirFar := (Finset.univ.filter isFarV).biUnion (fun x =>
        ((G.neighborFinset x).filter isFarV).image (fun y => (x, y)))
      have hsum_dir : ∑ p ∈ dirFar, wV p.1 = ∑ z ∈ Finset.univ.filter isFarV, wV z * (farDeg z : ℝ) := by
        rw [Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
          simp [farDeg, mul_comm]
        · intro x1 _ x2 _ hne
          refine Finset.disjoint_left.mpr fun p hp1 hp2 => ?_
          obtain ⟨y1, _, rfl⟩ := Finset.mem_image.mp hp1
          obtain ⟨y2, _, heq⟩ := Finset.mem_image.mp hp2
          exact hne (Prod.mk.inj heq).1.symm
      -- Restrict sum from `Finset.univ.filter isFarV` to `D t` (outside `D t`, `sFn z = 0` so `wV z = 0`!).
      have hsum_Dt : ∑ z ∈ Finset.univ.filter isFarV, wV z * (farDeg z : ℝ) =
          ∑ z ∈ D t, wV z * (farDeg z : ℝ) := by
        refine (Finset.sum_subset ?_ ?_).symm
        · intro z hz
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, le_of_eq (Finset.mem_filter.mp hz).2.symm⟩
        · intro z _ hznot
          have hs0 : sFn z = 0 := by simp [sFn, hznot]
          simp [wV, hs0, phiWeight_zero hΔR]
      -- Fiberwise sum over `e ∈ E_far`:
      have hmaps_far : ∀ p ∈ dirFar, s(p.1, p.2) ∈ E_far := by
        intro p hp
        obtain ⟨x, hx, hp'⟩ := Finset.mem_biUnion.mp hp
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hp'
        rw [Finset.mem_filter] at hx hy
        refine Finset.mem_filter.mpr
          ⟨SimpleGraph.mem_edgeFinset.mpr ((G.mem_neighborFinset _ _).mp hy.1), ?_⟩
        intro w hw; simp only [Sym2.mem_iff] at hw
        rcases hw with rfl | rfl <;> [exact hx.2; exact hy.2]
      have hfib_sum : ∑ e ∈ E_far, ∑ p ∈ dirFar.filter (fun p => s(p.1, p.2) = e), wV p.1 =
          ∑ p ∈ dirFar, wV p.1 := by
        have := Finset.sum_fiberwise_of_maps_to (s := dirFar) (t := E_far)
          (g := fun p : V × V => s(p.1, p.2)) hmaps_far (f := fun p => wV p.1)
        exact this
      rw [← hsum_Dt, ← hsum_dir, ← hfib_sum]
      calc (Δ : ℝ) * (E_far.card : ℝ)
          = ∑ _e ∈ E_far, (Δ : ℝ) := by simp [mul_comm]
        _ ≤ ∑ e ∈ E_far, ∑ p ∈ dirFar.filter (fun p => s(p.1, p.2) = e), wV p.1 := by
            refine Finset.sum_le_sum fun e he => ?_
            induction e using Sym2.ind with
            | _ x y =>
              obtain ⟨heG, hall⟩ := Finset.mem_filter.mp he
              have hxy : G.Adj x y := SimpleGraph.mem_edgeFinset.mp heG
              have hfx : isFarV x := hall x (by simp)
              have hfy : isFarV y := hall y (by simp)
              have hset : dirFar.filter (fun p => s(p.1, p.2) = s(x, y)) = {(x, y), (y, x)} := by
                ext ⟨a, b⟩
                simp only [dirFar, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image,
                  Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
                  Finset.mem_singleton, Prod.mk.injEq, Sym2.eq, Sym2.rel_iff', Prod.swap_prod_mk]
                constructor
                · rintro ⟨_, h⟩; exact h
                · rintro (⟨hax, hby⟩ | ⟨hay, hbx⟩)
                  · exact ⟨⟨a, hax ▸ hfx, b, ⟨hax ▸ hby ▸ hxy, hby ▸ hfy⟩, rfl, rfl⟩, Or.inl ⟨hax, hby⟩⟩
                  · exact ⟨⟨a, hay ▸ hfy, b, ⟨hay ▸ hbx ▸ hxy.symm, hbx ▸ hfx⟩, rfl, rfl⟩, Or.inr ⟨hay, hbx⟩⟩
              rw [hset, Finset.sum_pair (fun h => hxy.ne (Prod.mk.inj h).1)]
              have hsum_nat := hfar_edge_sum hxy hfx hfy
              have hsum_R : (Δ : ℝ) ≤ (sFn x : ℝ) + (sFn y : ℝ) := by exact_mod_cast hsum_nat
              exact phiWeight_add_ge hΔR (Nat.cast_nonneg _) (Nat.cast_nonneg _) hsum_R
    -- Also for every `z ∈ D t`, `farDeg z ≤ Δ - aFn z`.
    have hfarDeg_le : ∀ z ∈ D t, (farDeg z : ℝ) ≤ (Δ : ℝ) - (aFn z : ℝ) := by
      intro z _
      have hdisj_z : Disjoint ((G.neighborFinset z).filter isFarV) (G.neighborFinset z ∩ D (t - 1)) := by
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        have h1 : (t : ℕ∞) ≤ G.edist u y := (Finset.mem_filter.mp hy1).2
        have h2 : G.edist u y = ((t - 1 : ℕ) : ℕ∞) := (Finset.mem_filter.mp (Finset.mem_inter.mp hy2).2).2
        rw [h2] at h1
        have := ENat.natCast_le_natCast.mp h1
        omega
      have hsub_z : (G.neighborFinset z).filter isFarV ∪ (G.neighborFinset z ∩ D (t - 1)) ⊆
          G.neighborFinset z := Finset.union_subset (Finset.filter_subset _ _) Finset.inter_subset_left
      have hnat : farDeg z + aFn z ≤ Δ := by
        calc farDeg z + aFn z
            = ((G.neighborFinset z).filter isFarV ∪ (G.neighborFinset z ∩ D (t - 1))).card :=
              (Finset.card_union_of_disjoint hdisj_z).symm
          _ ≤ (G.neighborFinset z).card := Finset.card_le_card hsub_z
          _ = G.degree z := SimpleGraph.card_neighborFinset_eq_degree G z
          _ ≤ Δ := hdeg_Δ z
      have hR' : (farDeg z : ℝ) + (aFn z : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hnat
      linarith
    calc (Δ : ℝ) * ((E_cross.card : ℝ) + (E_far.card : ℝ))
        = (Δ : ℝ) * (E_cross.card : ℝ) + (Δ : ℝ) * (E_far.card : ℝ) := by ring
      _ ≤ (∑ z ∈ D t, (Δ : ℝ) * (aFn z : ℝ)) + (∑ z ∈ D t, wV z * (farDeg z : ℝ)) := by
          rw [hE_cross, Nat.cast_sum, Finset.mul_sum]
          gcongr
      _ = ∑ z ∈ D t, ((Δ : ℝ) * (aFn z : ℝ) + wV z * (farDeg z : ℝ)) := by
          rw [← Finset.sum_add_distrib]
      _ ≤ ∑ z ∈ D t, ((Δ : ℝ) * (aFn z : ℝ) + wV z * ((Δ : ℝ) - (aFn z : ℝ))) := by
          refine Finset.sum_le_sum fun z hz => ?_
          dsimp only [wV]
          have h1 := mul_le_mul_of_nonneg_left (hfarDeg_le z hz)
            (phiWeight_nonneg hΔR (Nat.cast_nonneg (sFn z)))
          linarith
      _ ≤ ∑ z ∈ D t, (3 / 2 : ℝ) * (Δ : ℝ) * (sFn z : ℝ) := by
          refine Finset.sum_le_sum fun z hz => ?_
          exact phiWeight_vertex_bound hΔR (Nat.cast_nonneg _)
            (by exact_mod_cast ha_le_s z hz)
      _ = (3 / 2 : ℝ) * (Δ : ℝ) * ∑ z ∈ D t, (sFn z : ℝ) := by rw [← Finset.mul_sum]
  -- Step 6: Combine all 4 pieces!
  have hgeom := geom_upper_nat Δ hΔ2 t ht2
  have hpow : Δ * Δ ^ (t - 1) = Δ ^ t := by
    have : t = (t - 1) + 1 := by omega
    conv_rhs => rw [this, pow_succ']
  calc 2 * G.edgeFinset.card
      ≤ 2 * (E_low.card + E_mid.card + E_cross.card + E_far.card) :=
        Nat.mul_le_mul_left 2 hE_cover
    _ = 2 * E_low.card + 2 * E_mid.card + 2 * (E_cross.card + E_far.card) := by ring
    _ ≤ 2 * (Δ * ∑ j ∈ Finset.range (t - 1), (Δ - 1) ^ j) +
          2 * E_mid.card + 3 * ∑ z ∈ D t, sFn z := by
        gcongr
    _ ≤ 2 * (Δ * ∑ j ∈ Finset.range (t - 1), (Δ - 1) ^ j) +
          3 * (∑ z ∈ D t, sFn z + 2 * E_mid.card) := by omega
    _ ≤ 2 * (Δ * ∑ j ∈ Finset.range (t - 1), (Δ - 1) ^ j) +
          3 * (Δ * (Δ - 1) ^ (t - 1)) := by gcongr
    _ = Δ * (2 * (∑ j ∈ Finset.range (t - 1), (Δ - 1) ^ j) + 3 * (Δ - 1) ^ (t - 1)) := by ring
    _ ≤ Δ * (3 * Δ ^ (t - 1)) := Nat.mul_le_mul_left Δ hgeom
    _ = 3 * (Δ * Δ ^ (t - 1)) := by ring
    _ = 3 * Δ ^ t := by rw [hpow]

private lemma upper_mem_set {t d : ℕ} (ht : 1 ≤ t) :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      (∀ v, (G.neighborSet v).ncard ≤ d) → 3 * d ^ t / 2 + 1 ≤ G.edgeSet.ncard →
        HasFarEdges G t := by
  intro n G hdeg hedges
  classical
  by_contra hfar
  have hdeg' : ∀ v, G.degree v ≤ d := fun v => by
    rw [← ncard_neighborSet_eq_degree]; exact hdeg v
  have hle := twice_edges_le_three_pow G ht hdeg' hfar
  rw [ncard_edgeSet_eq_card_edgeFinset] at hedges
  omega

private lemma le_h_of_graph {V : Type*} [Fintype V] (G : SimpleGraph V) {t d : ℕ} (ht : 1 ≤ t)
    (hdeg : ∀ v, (G.neighborSet v).ncard ≤ d) (hfar : ¬ HasFarEdges G t) :
    G.edgeSet.ncard + 1 ≤ h t d :=
  le_h_of_graph_ne G ⟨3 * d ^ t / 2 + 1, upper_mem_set ht⟩ hdeg hfar

end Upper

/--
The same authors prove that for all $t\geq 1$ we have
$$h_t(d) \leq \tfrac{3}{2}d^t+1.$$
See [CCJK22, Theorem 6]. Here the inequality is stated as `2 * h t d ≤ 3 * d ^ t + 2`.
-/
theorem erdos_934.variants.upper :
    ∀ t d : ℕ, 1 ≤ t → 2 * h t d ≤ 3 * d ^ t + 2 := by
  intro t d ht
  have hle : h t d ≤ 3 * d ^ t / 2 + 1 := h_le_aux (upper_mem_set ht)
  omega

/-! ### Part 3: `erdos_934.variants.ccjk_conjecture_false` (Odd graph `KG(7, 3)`) -/

section OddGraph

private abbrev OddVert := {A : Finset (Fin 7) // A.card = 3}

private def oddGraph : SimpleGraph OddVert where
  Adj A B := Disjoint A.1 B.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun A h => by
    have : A.1 = ∅ := disjoint_self.mp h
    have hcard := A.2
    simp [this] at hcard⟩

private lemma oddGraph_card_verts : Fintype.card OddVert = 35 := by
  have h : Fintype.card OddVert =
      Fintype.card {S : Finset (Fin 7) // S ∈ Finset.powersetCard 3 (Finset.univ : Finset (Fin 7))} :=
    Fintype.card_congr
      { toFun := fun A => ⟨A.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, A.2⟩⟩
        invFun := fun A => ⟨A.1, (Finset.mem_powersetCard.mp A.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [h, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  decide

private lemma oddGraph_deg (A : OddVert) : (oddGraph.neighborSet A).ncard = 4 := by
  classical
  rw [ncard_neighborSet_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  have hbi : (oddGraph.neighborFinset A).card = (Finset.powersetCard 3 A.1ᶜ).card := by
    refine Finset.card_bij (fun B _ => B.1) ?_ ?_ ?_
    · intro B hB
      rw [SimpleGraph.mem_neighborFinset] at hB
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_compl_iff_disjoint_left.mpr hB, B.2⟩
    · intro B1 _ B2 _ heq
      exact Subtype.ext heq
    · intro S hS
      obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hS
      refine ⟨⟨S, hcard⟩, ?_, rfl⟩
      rw [SimpleGraph.mem_neighborFinset]
      exact Finset.subset_compl_iff_disjoint_left.mp hsub
  rw [hbi, Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin, A.2]
  decide

private lemma oddGraph_edges : oddGraph.edgeSet.ncard = 70 := by
  classical
  rw [ncard_edgeSet_eq_card_edgeFinset]
  have hhand := oddGraph.sum_degrees_eq_twice_card_edges
  have hsum : ∑ v : OddVert, oddGraph.degree v = 140 := by
    have hdeg_eq : ∀ v : OddVert, oddGraph.degree v = 4 := fun v => by
      rw [← ncard_neighborSet_eq_degree]; exact oddGraph_deg v
    simp [hdeg_eq]
    decide
  omega

private lemma oddGraph_not_hasFarEdges : ¬ HasFarEdges oddGraph 3 := by
  rintro ⟨A, B, C, D, hAB, hCD, hdist⟩
  have hAB_card : (A.1 ∪ B.1).card = 6 := by
    rw [Finset.card_union_of_disjoint hAB, A.2, B.2]
  have hCD_card : (C.1 ∪ D.1).card = 6 := by
    rw [Finset.card_union_of_disjoint hCD, C.2, D.2]
  have hinter_ge : 5 ≤ ((A.1 ∪ B.1) ∩ (C.1 ∪ D.1)).card := by
    have hunion : ((A.1 ∪ B.1) ∪ (C.1 ∪ D.1)).card ≤ 7 := by
      calc ((A.1 ∪ B.1) ∪ (C.1 ∪ D.1)).card ≤ (Finset.univ : Finset (Fin 7)).card :=
            Finset.card_le_univ _
        _ = 7 := by simp
    have hcu := Finset.card_union_add_card_inter (A.1 ∪ B.1) (C.1 ∪ D.1)
    omega
  have hdecomp : ((A.1 ∪ B.1) ∩ (C.1 ∪ D.1)).card =
      (A.1 ∩ C.1).card + (A.1 ∩ D.1).card + (B.1 ∩ C.1).card + (B.1 ∩ D.1).card := by
    have h1 : (A.1 ∪ B.1) ∩ (C.1 ∪ D.1) = (A.1 ∩ (C.1 ∪ D.1)) ∪ (B.1 ∩ (C.1 ∪ D.1)) :=
      Finset.union_inter_distrib_right _ _ _
    have h2 : A.1 ∩ (C.1 ∪ D.1) = (A.1 ∩ C.1) ∪ (A.1 ∩ D.1) := Finset.inter_union_distrib_left _ _ _
    have h3 : B.1 ∩ (C.1 ∪ D.1) = (B.1 ∩ C.1) ∪ (B.1 ∩ D.1) := Finset.inter_union_distrib_left _ _ _
    have hd1 : Disjoint (A.1 ∩ (C.1 ∪ D.1)) (B.1 ∩ (C.1 ∪ D.1)) :=
      Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hAB
    have hd2 : Disjoint (A.1 ∩ C.1) (A.1 ∩ D.1) :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hCD
    have hd3 : Disjoint (B.1 ∩ C.1) (B.1 ∩ D.1) :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hCD
    rw [h1, Finset.card_union_of_disjoint hd1, h2, h3,
      Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd3]
    ring
  have hex : ∃ P ∈ ({A, B} : Set OddVert), ∃ Q ∈ ({C, D} : Set OddVert),
      2 ≤ (P.1 ∩ Q.1).card := by
    by_contra hall
    push Not at hall
    have hAC := hall A (by simp) C (by simp)
    have hAD := hall A (by simp) D (by simp)
    have hBC := hall B (by simp) C (by simp)
    have hBD := hall B (by simp) D (by simp)
    omega
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := hex
  have hcompl_ge : 3 ≤ (P.1 ∪ Q.1)ᶜ.card := by
    have hcu := Finset.card_union_add_card_inter P.1 Q.1
    rw [P.2, Q.2] at hcu
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  obtain ⟨E, hEsub, hEcard⟩ := Finset.exists_subset_card_eq hcompl_ge
  let Ev : OddVert := ⟨E, hEcard⟩
  have hPE : oddGraph.Adj P Ev := by
    have hdisj : Disjoint (P.1 ∪ Q.1) E :=
      Finset.subset_compl_iff_disjoint_left.mp hEsub
    exact Disjoint.mono_left Finset.subset_union_left hdisj
  have hEQ : oddGraph.Adj Ev Q := by
    have hdisj : Disjoint (P.1 ∪ Q.1) E :=
      Finset.subset_compl_iff_disjoint_left.mp hEsub
    exact (Disjoint.mono_left Finset.subset_union_right hdisj).symm
  let hwalk : oddGraph.Walk P Q := SimpleGraph.Walk.cons hPE (SimpleGraph.Walk.cons hEQ .nil)
  have hed : oddGraph.edist P Q ≤ ((2 : ℕ) : ℕ∞) := by
    simpa [hwalk] using oddGraph.edist_le hwalk
  have hge3 : ((3 : ℕ) : ℕ∞) ≤ oddGraph.edist P Q := hdist P hP Q hQ
  have hle : ((3 : ℕ) : ℕ∞) ≤ ((2 : ℕ) : ℕ∞) := hge3.trans hed
  exact absurd (ENat.natCast_le_natCast.mp hle) (by omega)

end OddGraph

/--
The inequality $h_3(d) \leq d^3-d^2+d+2$ conjectured in [CCJK22] is false [KMP26, Conjecture 1.9
and Lemma 3.1]. Here the inequality is stated as `h 3 d + d ^ 2 ≤ d ^ 3 + d + 2`.
-/
theorem erdos_934.variants.ccjk_conjecture_false :
    ¬ ∀ d : ℕ, h 3 d + d ^ 2 ≤ d ^ 3 + d + 2 := by
  intro hall
  have h4 := hall 4
  have hlow : 71 ≤ h 3 4 := by
    have hdeg : ∀ v, (oddGraph.neighborSet v).ncard ≤ 4 := fun v => by
      rw [oddGraph_deg]
    have := le_h_of_graph oddGraph (t := 3) (d := 4) (by omega) hdeg oddGraph_not_hasFarEdges
    rwa [oddGraph_edges] at this
  omega



/-! ### Part 4: `erdos_934.variants.kmp_liminf` (Kumar–Mohar–Pragada 2026, Theorem 1.11) -/

private lemma le_h_of_graph_finite {V : Type*} [Finite V] (G : SimpleGraph V) {t d : ℕ}
    (ht : 1 ≤ t)
    (hdeg : ∀ v, (G.neighborSet v).ncard ≤ d)
    (hfar : ¬ HasFarEdges G t) :
    G.edgeSet.ncard + 1 ≤ h t d := by
  have : Fintype V := Fintype.ofFinite V
  exact le_h_of_graph G ht hdeg hfar

private lemma card_filter_add_card_filter_not' {α : Type*} [DecidableEq α] (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  have hdisj : Disjoint (s.filter p) (s.filter (fun x => ¬ p x)) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext x
  simp only [Finset.mem_union, Finset.mem_filter]
  tauto

private lemma finite_submodule {F V : Type*} [Ring F] [AddCommGroup V] [Module F V] [Finite V] :
    Finite (Submodule F V) :=
  Finite.of_injective (fun S : Submodule F V => (S : Set V)) SetLike.coe_injective

/-- For any `M` and `δ > 0`, every sufficiently large real `x` can be approximated from below within
factor `1 - δ` by `2 ^ a * 3 ^ b` with `a ≥ M` and `b ≥ M`. -/
private lemma exists_pow_two_mul_pow_three (M : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x →
      ∃ a b : ℕ, M ≤ a ∧ M ≤ b ∧ (1 - δ) * x ≤ (2 : ℝ) ^ a * (3 : ℝ) ^ b ∧
        (2 : ℝ) ^ a * (3 : ℝ) ^ b ≤ x := by
  let δ' : ℝ := min δ (1 / 2)
  have hδ'_pos : 0 < δ' := lt_min hδ (by norm_num)
  have hδ'_le : δ' ≤ 1 / 2 := min_le_right _ _
  have hδ'_le_δ : δ' ≤ δ := min_le_left _ _
  have h1m_pos : 0 < 1 - δ' := by linarith
  have h1m_lt : 1 - δ' < 1 := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  let α : ℝ := Real.log 3 / Real.log 2
  have hα_pos : 0 < α := div_pos hlog3 hlog2
  -- Irrationality of `log 3 / log 2`.
  have hα_irr : ∀ (p : ℕ) (q : ℤ), 0 < p → (p : ℝ) * α ≠ (q : ℝ) := by
    intro p q hp heq
    have hmul : (p : ℝ) * Real.log 3 = (q : ℝ) * Real.log 2 := by
      have := congrArg (· * Real.log 2) heq
      dsimp only [α] at this
      rw [mul_assoc, div_mul_cancel₀ _ hlog2.ne'] at this
      exact this
    have hq_pos_R : (0 : ℝ) < (q : ℝ) := by
      have hp3 : (0 : ℝ) < (p : ℝ) * Real.log 3 := mul_pos (Nat.cast_pos.mpr hp) hlog3
      nlinarith
    have hq_pos : (0 : ℤ) < q := by exact_mod_cast hq_pos_R
    let m : ℕ := q.toNat
    have hm_eq : (m : ℤ) = q := Int.toNat_of_nonneg hq_pos.le
    have hm_pos : 0 < m := by omega
    have hmul_nat : (p : ℝ) * Real.log 3 = (m : ℝ) * Real.log 2 := by
      rw [hmul, ← hm_eq]; norm_cast
    have hexp : Real.exp ((p : ℝ) * Real.log 3) = Real.exp ((m : ℝ) * Real.log 2) :=
      congrArg Real.exp hmul_nat
    rw [Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num), Real.exp_log (by norm_num)] at hexp
    have hnat : 3 ^ p = 2 ^ m := by exact_mod_cast hexp
    have hmod3 : (3 ^ p) % 2 = 1 := by
      rw [Nat.pow_mod]; norm_num
    have hmod2 : (2 ^ m) % 2 = 0 := by
      obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
      rw [hm']
      simp [pow_succ]
    omega
  -- Choose `K ≥ 1` so `exp (-log 2 / K) ≥ 1 - δ'`.
  have hneg_log_pos : 0 < -Real.log (1 - δ') := by
    have : Real.log (1 - δ') < 0 := Real.log_neg h1m_pos h1m_lt
    linarith
  obtain ⟨K0, hK0⟩ := exists_nat_gt (Real.log 2 / (-Real.log (1 - δ')))
  let K : ℕ := max K0 1
  have hK_pos : 1 ≤ K := le_max_right _ _
  have hK_R : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK_bound : Real.log 2 / (K : ℝ) ≤ -Real.log (1 - δ') := by
    have hK0_le : (K0 : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (le_max_left _ _)
    rw [div_le_iff₀ hK_R]
    have h1 : Real.log 2 < (K0 : ℝ) * (-Real.log (1 - δ')) :=
      (div_lt_iff₀ hneg_log_pos).mp hK0
    nlinarith
  -- Pigeonhole on `{Int.fract (j * α) | j ∈ Fin (K + 1)}` into `K` bins.
  let bin : Fin (K + 1) → Fin K := fun j =>
    ⟨⌊(K : ℝ) * Int.fract ((j.val : ℝ) * α)⌋₊, by
      rw [Nat.floor_lt (mul_nonneg hK_R.le (Int.fract_nonneg _))]
      calc (K : ℝ) * Int.fract ((j.val : ℝ) * α) < (K : ℝ) * 1 :=
            mul_lt_mul_of_pos_left (Int.fract_lt_one _) hK_R
        _ = (K : ℝ) := mul_one _⟩
  have hcard_lt : Fintype.card (Fin K) < Fintype.card (Fin (K + 1)) := by simp
  obtain ⟨j1, j2, hjne, hbin_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt bin hcard_lt
  obtain ⟨i1, i2, hilt, hbin_eq'⟩ : ∃ i1 i2 : Fin (K + 1), i1.val < i2.val ∧ bin i1 = bin i2 := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjne) with h | h
    · exact ⟨j1, j2, h, hbin_eq⟩
    · exact ⟨j2, j1, h, hbin_eq.symm⟩
  let u : ℕ := i2.val - i1.val
  have hu_pos : 0 < u := by omega
  let v : ℤ := ⌊(i2.val : ℝ) * α⌋ - ⌊(i1.val : ℝ) * α⌋
  let η : ℝ := (u : ℝ) * α - (v : ℝ)
  have hη_eq : η = Int.fract ((i2.val : ℝ) * α) - Int.fract ((i1.val : ℝ) * α) := by
    dsimp only [η, v, Int.fract]
    have hu_cast : (u : ℝ) = (i2.val : ℝ) - (i1.val : ℝ) := by
      exact_mod_cast Nat.cast_sub (le_of_lt hilt)
    rw [hu_cast, Int.cast_sub]
    ring
  have hη_ne : η ≠ 0 := by
    intro h0
    apply hα_irr u v hu_pos
    linarith
  have hη_abs : |η| < 1 / (K : ℝ) := by
    have hfl_eq : ⌊(K : ℝ) * Int.fract ((i1.val : ℝ) * α)⌋₊ =
        ⌊(K : ℝ) * Int.fract ((i2.val : ℝ) * α)⌋₊ := congrArg Fin.val hbin_eq'
    set n := ⌊(K : ℝ) * Int.fract ((i1.val : ℝ) * α)⌋₊
    have h1_lo : (n : ℝ) ≤ (K : ℝ) * Int.fract ((i1.val : ℝ) * α) :=
      Nat.floor_le (mul_nonneg hK_R.le (Int.fract_nonneg _))
    have h1_hi : (K : ℝ) * Int.fract ((i1.val : ℝ) * α) < (n : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have h2_lo : (n : ℝ) ≤ (K : ℝ) * Int.fract ((i2.val : ℝ) * α) := by
      rw [hfl_eq]; exact Nat.floor_le (mul_nonneg hK_R.le (Int.fract_nonneg _))
    have h2_hi : (K : ℝ) * Int.fract ((i2.val : ℝ) * α) < (n : ℝ) + 1 := by
      rw [hfl_eq]; exact Nat.lt_floor_add_one _
    rw [abs_lt]
    constructor
    · rw [neg_lt, lt_div_iff₀ hK_R]; nlinarith [hη_eq]
    · rw [lt_div_iff₀ hK_R]; nlinarith [hη_eq]
  have hη_abs_pos : 0 < |η| := abs_pos.mpr hη_ne
  obtain ⟨L, hL⟩ := exists_nat_gt (1 / |η|)
  let Y₀ : ℝ := (M : ℝ) + ((M + (L + 1) * u : ℕ) : ℝ) * α + 3
  refine ⟨max 1 (Real.exp (Y₀ * Real.log 2)), ?_⟩
  intro x hx
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
  have hx_pos : 0 < x := by linarith
  have hx_exp : Real.exp (Y₀ * Real.log 2) ≤ x := (le_max_right _ _).trans hx
  let y : ℝ := Real.log x / Real.log 2
  have hy_ge : Y₀ ≤ y := by
    rw [le_div_iff₀ hlog2]
    have := Real.log_le_log (Real.exp_pos _) hx_exp
    rwa [Real.log_exp] at this
  let f0 : ℝ := Int.fract (y - (M : ℝ) * α)
  have hf0_nn : 0 ≤ f0 := Int.fract_nonneg _
  have hf0_lt : f0 < 1 := Int.fract_lt_one _
  have hex_ka : ∃ (k : ℕ) (a_int : ℤ), k ≤ L + 1 ∧
      0 ≤ y - ((a_int : ℝ) + ((M + k * u : ℕ) : ℝ) * α) ∧
      y - ((a_int : ℝ) + ((M + k * u : ℕ) : ℝ) * α) < 1 / (K : ℝ) := by
    rcases lt_or_gt_of_ne hη_ne with hη_neg | hη_pos
    · have hpos : 0 < -η := by linarith
      have hη_lt : -η < 1 / (K : ℝ) := by
        have := (abs_lt.mp hη_abs).1; linarith
      let k : ℕ := ⌊(1 - f0) / (-η)⌋₊ + 1
      have hk_le : k ≤ L + 1 := by
        have h1 : (1 - f0) / (-η) ≤ 1 / |η| := by
          rw [abs_of_neg hη_neg]
          exact div_le_div_of_nonneg_right (by linarith) hpos.le
        have h2 : ⌊(1 - f0) / (-η)⌋₊ ≤ L := Nat.floor_le_of_le (h1.trans hL.le)
        omega
      let a_int : ℤ := ⌊y - (M : ℝ) * α⌋ - (k : ℤ) * v + 1
      refine ⟨k, a_int, hk_le, ?_, ?_⟩
      · have hdiff : y - ((a_int : ℝ) + ((M + k * u : ℕ) : ℝ) * α) =
            f0 + (k : ℝ) * (-η) - 1 := by
          dsimp only [a_int, f0, Int.fract, η]
          push_cast
          ring
        rw [hdiff]
        have hgt : (1 - f0) / (-η) < (k : ℝ) := by
          dsimp only [k]; push_cast; exact Nat.lt_floor_add_one _
        have hmul := (div_lt_iff₀ hpos).mp hgt
        linarith
      · have hdiff : y - ((a_int : ℝ) + ((M + k * u : ℕ) : ℝ) * α) =
            f0 + (k : ℝ) * (-η) - 1 := by
          dsimp only [a_int, f0, Int.fract, η]
          push_cast
          ring
        rw [hdiff]
        have hle_fl : ((⌊(1 - f0) / (-η)⌋₊ : ℕ) : ℝ) ≤ (1 - f0) / (-η) :=
          Nat.floor_le (div_nonneg (by linarith) hpos.le)
        have hk_cast : (k : ℝ) = ((⌊(1 - f0) / (-η)⌋₊ : ℕ) : ℝ) + 1 := by
          dsimp only [k]; push_cast; ring
        have hmul := (le_div_iff₀ hpos).mp hle_fl
        nlinarith
    · have hη_lt : η < 1 / (K : ℝ) := (abs_lt.mp hη_abs).2
      let k : ℕ := ⌊f0 / η⌋₊
      have hk_le : k ≤ L + 1 := by
        have h1 : f0 / η ≤ 1 / |η| := by
          rw [abs_of_pos hη_pos]
          exact div_le_div_of_nonneg_right hf0_lt.le hη_pos.le
        have h2 : k ≤ L := Nat.floor_le_of_le (h1.trans hL.le)
        omega
      let a_int : ℤ := ⌊y - (M : ℝ) * α⌋ - (k : ℤ) * v
      refine ⟨k, a_int, hk_le, ?_, ?_⟩
      · have hdiff : y - ((a_int : ℝ) + ((M + k * u : ℕ) : ℝ) * α) = f0 - (k : ℝ) * η := by
          dsimp only [a_int, f0, Int.fract, η]
          push_cast
          ring
        rw [hdiff]
        have hle_fl : (k : ℝ) ≤ f0 / η := Nat.floor_le (div_nonneg hf0_nn hη_pos.le)
        have hmul := (le_div_iff₀ hη_pos).mp hle_fl
        linarith
      · have hdiff : y - ((a_int : ℝ) + ((M + k * u : ℕ) : ℝ) * α) = f0 - (k : ℝ) * η := by
          dsimp only [a_int, f0, Int.fract, η]
          push_cast
          ring
        rw [hdiff]
        have hgt : f0 / η < (k : ℝ) + 1 := Nat.lt_floor_add_one _
        have hmul := (div_lt_iff₀ hη_pos).mp hgt
        linarith
  obtain ⟨k, a_int, hk_le, hlo, hhi⟩ := hex_ka
  let b : ℕ := M + k * u
  have hb_ge : M ≤ b := Nat.le_add_right M _
  have hb_le : b ≤ M + (L + 1) * u := Nat.add_le_add_left (Nat.mul_le_mul_right u hk_le) M
  have ha_ge_R : (M : ℝ) ≤ (a_int : ℝ) := by
    have h1 : (b : ℝ) * α ≤ ((M + (L + 1) * u : ℕ) : ℝ) * α :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb_le) hα_pos.le
    have h2 : 1 / (K : ℝ) ≤ 1 := by
      rw [div_le_one hK_R]; exact_mod_cast hK_pos
    dsimp only [Y₀] at hy_ge
    linarith
  have ha_ge_Z : (M : ℤ) ≤ a_int := by exact_mod_cast ha_ge_R
  let a : ℕ := a_int.toNat
  have ha_ge : M ≤ a := by omega
  have ha_cast : (a : ℝ) = (a_int : ℝ) := by
    have : (a : ℤ) = a_int := Int.toNat_of_nonneg (by omega)
    exact_mod_cast this
  refine ⟨a, b, ha_ge, hb_ge, ?_, ?_⟩
  · have hpow_eq : (2 : ℝ) ^ a * (3 : ℝ) ^ b =
        Real.exp (((a : ℝ) + (b : ℝ) * α) * Real.log 2) := by
      rw [add_mul, Real.exp_add, mul_assoc, show α * Real.log 2 = Real.log 3 from
        div_mul_cancel₀ _ hlog2.ne']
      rw [Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num),
        Real.exp_log (by norm_num)]
    rw [hpow_eq]
    have hexp_ge : Real.exp (y * Real.log 2 - Real.log 2 / (K : ℝ)) ≤
        Real.exp (((a : ℝ) + (b : ℝ) * α) * Real.log 2) := by
      apply Real.exp_le_exp.mpr
      have h1 : y - 1 / (K : ℝ) ≤ (a : ℝ) + (b : ℝ) * α := by rw [ha_cast]; linarith
      have h2 := mul_le_mul_of_nonneg_right h1 hlog2.le
      linarith [show (1 / (K : ℝ)) * Real.log 2 = Real.log 2 / (K : ℝ) by ring]
    have hstep1 : Real.exp (y * Real.log 2 - Real.log 2 / (K : ℝ)) =
        x * Real.exp (-(Real.log 2 / (K : ℝ))) := by
      rw [sub_eq_add_neg, Real.exp_add, show y * Real.log 2 = Real.log x from
        div_mul_cancel₀ _ hlog2.ne', Real.exp_log hx_pos]
    have hstep2 : 1 - δ' ≤ Real.exp (-(Real.log 2 / (K : ℝ))) := by
      have := Real.exp_le_exp.mpr (neg_le_neg hK_bound)
      rwa [neg_neg, Real.exp_log h1m_pos] at this
    have hstep3 : (1 - δ) * x ≤ (1 - δ') * x := by nlinarith
    calc (1 - δ) * x ≤ (1 - δ') * x := hstep3
      _ = x * (1 - δ') := by ring
      _ ≤ x * Real.exp (-(Real.log 2 / (K : ℝ))) := mul_le_mul_of_nonneg_left hstep2 hx_pos.le
      _ = Real.exp (y * Real.log 2 - Real.log 2 / (K : ℝ)) := hstep1.symm
      _ ≤ Real.exp (((a : ℝ) + (b : ℝ) * α) * Real.log 2) := hexp_ge
  · have hpow_eq : (2 : ℝ) ^ a * (3 : ℝ) ^ b =
        Real.exp (((a : ℝ) + (b : ℝ) * α) * Real.log 2) := by
      rw [add_mul, Real.exp_add, mul_assoc, show α * Real.log 2 = Real.log 3 from
        div_mul_cancel₀ _ hlog2.ne']
      rw [Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num),
        Real.exp_log (by norm_num)]
    rw [hpow_eq]
    have h1 : ((a : ℝ) + (b : ℝ) * α) * Real.log 2 ≤ Real.log x := by
      have hle : (a : ℝ) + (b : ℝ) * α ≤ y := by rw [ha_cast]; linarith
      calc ((a : ℝ) + (b : ℝ) * α) * Real.log 2 ≤ y * Real.log 2 :=
            mul_le_mul_of_nonneg_right hle hlog2.le
        _ = Real.log x := div_mul_cancel₀ _ hlog2.ne'
    calc Real.exp (((a : ℝ) + (b : ℝ) * α) * Real.log 2) ≤ Real.exp (Real.log x) :=
          Real.exp_le_exp.mpr h1
      _ = x := Real.exp_log hx_pos

/-- Counting 1-dimensional subspaces of a subspace `W` over a finite field `F`:
`#{L ≤ W | finrank L = 1} * (|F| - 1) = |F| ^ (finrank W) - 1`. -/
private lemma card_lines_mul_pred {F V : Type*} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup V] [Module F V] [Fintype V] [DecidableEq V] (W : Submodule F V) :
    Nat.card {L : Submodule F V // L ≤ W ∧ Module.finrank F L = 1} * (Fintype.card F - 1) =
      Fintype.card F ^ Module.finrank F W - 1 := by
  classical
  have : Finite (Submodule F V) := finite_submodule
  have : Fintype (Submodule F V) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  let Lines := {L : Submodule F V // L ≤ W ∧ Module.finrank F L = 1}
  let NZ := {v : W // v ≠ 0}
  let toLine : NZ → Lines := fun v =>
    ⟨Submodule.span F {v.1.1},
      Submodule.span_singleton_le_iff_mem _ _ |>.mpr v.1.2,
      finrank_span_singleton (fun h => v.2 (Subtype.ext h))⟩
  have hNZ_card : Fintype.card NZ = Fintype.card F ^ Module.finrank F W - 1 := by
    have h1 : Fintype.card NZ = (Finset.univ.erase (0 : W)).card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr ?_
      exact
        { toFun := fun v => ⟨v.1, Finset.mem_erase.mpr ⟨v.2, Finset.mem_univ _⟩⟩
          invFun := fun v => ⟨v.1, (Finset.mem_erase.mp v.2).1⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Module.card_eq_pow_finrank (K := F) (V := W)]
  have hfib : ∀ L : Lines, (Finset.univ.filter (fun v : NZ => toLine v = L)).card =
      Fintype.card F - 1 := by
    intro L
    have hbij : (Finset.univ.filter (fun v : NZ => toLine v = L)).card =
        (Finset.univ.erase (0 : L.1)).card := by
      refine Finset.card_bij (fun v hv => ⟨v.1.1, by
        have heq := congrArg Subtype.val (Finset.mem_filter.mp hv).2
        rw [← heq]; exact Submodule.subset_span (Set.mem_singleton _)⟩) ?_ ?_ ?_
      · intro v _
        exact Finset.mem_erase.mpr ⟨fun h => v.2 (Subtype.ext (congrArg (fun x : L.1 => x.1) h)),
          Finset.mem_univ _⟩
      · intro v1 _ v2 _ h
        exact Subtype.ext (Subtype.ext (congrArg (fun x : L.1 => x.1) h))
      · intro w hw
        have hw_ne : w.1 ≠ 0 := fun h => (Finset.mem_erase.mp hw).1 (Subtype.ext h)
        refine ⟨⟨⟨w.1, L.2.1 w.2⟩, fun h => hw_ne (congrArg Subtype.val h)⟩, ?_, rfl⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, Subtype.ext ?_⟩
        dsimp only [toLine]
        have hle : Submodule.span F {w.1} ≤ L.1 := Submodule.span_singleton_le_iff_mem _ _ |>.mpr w.2
        exact Submodule.eq_of_le_of_finrank_eq hle
          (by rw [finrank_span_singleton hw_ne, L.2.2])
    rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Module.card_eq_pow_finrank (K := F) (V := L.1), L.2.2, pow_one]
  have hsum := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset NZ)
    (Finset.univ : Finset Lines) toLine
  simp only [Finset.mem_univ, Finset.filter_true, Finset.card_univ] at hsum
  rw [Finset.sum_congr rfl (fun L _ => hfib L)] at hsum
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  rw [hsum, hNZ_card]

section KMPLiminf

private abbrev Proj2 (F : Type*) [Field F] := {L : Submodule F (Fin 3 → F) // Module.finrank F L = 1}

private lemma card_proj2 (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    Nat.card (Proj2 F) = Fintype.card F ^ 2 + Fintype.card F + 1 := by
  classical
  have : Finite (Submodule F (Fin 3 → F)) := finite_submodule
  have : Fintype (Submodule F (Fin 3 → F)) := Fintype.ofFinite _
  have h1 := card_lines_mul_pred (F := F) (V := Fin 3 → F) (⊤ : Submodule F (Fin 3 → F))
  rw [Nat.card_eq_fintype_card] at h1 ⊢
  have hcongr : Fintype.card (Proj2 F) =
      Fintype.card {L : Submodule F (Fin 3 → F) // L ≤ ⊤ ∧ Module.finrank F L = 1} :=
    Fintype.card_congr
      { toFun := fun L => ⟨L.1, le_top, L.2⟩
        invFun := fun L => ⟨L.1, L.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [← hcongr] at h1
  have hrank : Module.finrank F (⊤ : Submodule F (Fin 3 → F)) = 3 := by
    rw [finrank_top, Module.finrank_fin_fun]
  rw [hrank] at h1
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  set q := Fintype.card F
  have hmul : (q ^ 2 + q + 1) * (q - 1) = q ^ 3 - 1 := by
    have hq3 : 1 ≤ q ^ 3 := Nat.one_le_pow 3 q (by omega)
    have hsub : (q ^ 2 + q + 1) * (q - 1) + (q ^ 2 + q + 1) = (q ^ 2 + q + 1) * q := by
      rw [← mul_add_one, Nat.sub_add_cancel (by omega)]
    have hlin : (q ^ 2 + q + 1) * q = q ^ 3 + q ^ 2 + q := by ring
    omega
  have hpos : 0 < q - 1 := by omega
  exact Nat.eq_of_mul_eq_mul_right hpos (h1.trans hmul.symm)

/-- Polarity orthogonality on `Proj2 F` (allows self-orthogonal isotropic points). -/
private def proj2Orth {F : Type*} [Field F] (L1 L2 : Proj2 F) : Prop :=
  ∀ x ∈ L1.1, ∀ y ∈ L2.1, dotProduct x y = 0

private lemma proj2Orth_symm {F : Type*} [Field F] {L1 L2 : Proj2 F}
    (h : proj2Orth L1 L2) : proj2Orth L2 L1 := by
  intro y hy x hx
  rw [dotProduct_comm]
  exact h x hx y hy

private lemma proj2Orth_card {F : Type*} [Field F] [Fintype F] [DecidableEq F] (L1 : Proj2 F) :
    Nat.card {L2 : Proj2 F // proj2Orth L1 L2} = Fintype.card F + 1 := by
  classical
  have : Finite (Submodule F (Fin 3 → F)) := finite_submodule
  have : Fintype (Submodule F (Fin 3 → F)) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  have hne_bot : L1.1 ≠ ⊥ := by
    intro hbot; have := L1.2; rw [hbot, finrank_bot] at this; omega
  obtain ⟨v1, hv1_mem, hv1_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  have hL1_eq : L1.1 = Submodule.span F {v1} := by
    have hle : Submodule.span F {v1} ≤ L1.1 := Submodule.span_singleton_le_iff_mem _ _ |>.mpr hv1_mem
    exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_span_singleton hv1_ne, L1.2])).symm
  let φ : (Fin 3 → F) →ₗ[F] F :=
    { toFun := fun y => dotProduct v1 y
      map_add' := fun y1 y2 => dotProduct_add v1 y1 y2
      map_smul' := fun c y => by simp [dotProduct_smul] }
  let H : Submodule F (Fin 3 → F) := LinearMap.ker φ
  have hφ_surj : LinearMap.range φ = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro c
    have hex_i : ∃ i : Fin 3, v1 i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hv1_ne (funext hall)
    obtain ⟨i, hi⟩ := hex_i
    refine ⟨Pi.single i (c * (v1 i)⁻¹), ?_⟩
    change dotProduct v1 (Pi.single i (c * (v1 i)⁻¹)) = c
    simp [dotProduct, Pi.single_apply, Finset.sum_ite_eq']
    field_simp [hi]
  have hH_rank : Module.finrank F H = 2 := by
    have hnull := LinearMap.finrank_range_add_finrank_ker φ
    rw [hφ_surj, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hnull
    dsimp only [H]
    omega
  have hiff : ∀ L2 : Proj2 F, proj2Orth L1 L2 ↔ L2.1 ≤ H := by
    intro L2
    constructor
    · intro h y hy
      exact h v1 hv1_mem y hy
    · intro h x hx y hy
      rw [hL1_eq, Submodule.mem_span_singleton] at hx
      obtain ⟨c, rfl⟩ := hx
      have hy0 : dotProduct v1 y = 0 := h hy
      rw [smul_dotProduct, hy0, smul_zero]
  have hcard_eq : Fintype.card {L2 : Proj2 F // proj2Orth L1 L2} =
      Fintype.card {L : Submodule F (Fin 3 → F) // L ≤ H ∧ Module.finrank F L = 1} := by
    refine Fintype.card_congr ?_
    exact
      { toFun := fun L => ⟨L.1.1, (hiff L.1).mp L.2, L.1.2⟩
        invFun := fun L => ⟨⟨L.1, L.2.2⟩, (hiff ⟨L.1, L.2.2⟩).mpr L.2.1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hlines := card_lines_mul_pred H
  rw [Nat.card_eq_fintype_card, hH_rank, ← hcard_eq] at hlines
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  set q := Fintype.card F
  have hmul : (q + 1) * (q - 1) = q ^ 2 - 1 := by
    have hq2 : 1 ≤ q ^ 2 := Nat.one_le_pow 2 q (by omega)
    have h1 : (q + 1) * (q - 1) + (q + 1) = (q + 1) * q := by
      rw [← mul_add_one, Nat.sub_add_cancel (by omega)]
    have h2 : (q + 1) * q = q ^ 2 + q := by ring
    omega
  have hpos : 0 < q - 1 := by omega
  exact Nat.eq_of_mul_eq_mul_right hpos (hlines.trans hmul.symm)

private lemma proj2Orth_exists_common {F : Type*} [Field F] (L1 L2 : Proj2 F) :
    ∃ L3 : Proj2 F, proj2Orth L1 L3 ∧ proj2Orth L2 L3 := by
  have hne1 : L1.1 ≠ ⊥ := fun h => by have := L1.2; rw [h, finrank_bot] at this; omega
  have hne2 : L2.1 ≠ ⊥ := fun h => by have := L2.2; rw [h, finrank_bot] at this; omega
  obtain ⟨v1, hv1_mem, hv1_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne1
  obtain ⟨v2, hv2_mem, hv2_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne2
  have hL1 : L1.1 = Submodule.span F {v1} :=
    (Submodule.eq_of_le_of_finrank_eq (Submodule.span_singleton_le_iff_mem _ _ |>.mpr hv1_mem)
      (by rw [finrank_span_singleton hv1_ne, L1.2])).symm
  have hL2 : L2.1 = Submodule.span F {v2} :=
    (Submodule.eq_of_le_of_finrank_eq (Submodule.span_singleton_le_iff_mem _ _ |>.mpr hv2_mem)
      (by rw [finrank_span_singleton hv2_ne, L2.2])).symm
  let ψ : (Fin 3 → F) →ₗ[F] (Fin 2 → F) :=
    { toFun := fun z i => if i.val = 0 then dotProduct v1 z else dotProduct v2 z
      map_add' := fun z1 z2 => by ext i; fin_cases i <;> simp [dotProduct_add]
      map_smul' := fun c z => by ext i; fin_cases i <;> simp [dotProduct_smul] }
  have hker_pos : 0 < Module.finrank F (LinearMap.ker ψ) := by
    have hnull := LinearMap.finrank_range_add_finrank_ker ψ
    have hdom : Module.finrank F (Fin 3 → F) = 3 := Module.finrank_fin_fun F
    have hcod : Module.finrank F (LinearMap.range ψ) ≤ 2 := by
      calc Module.finrank F (LinearMap.range ψ) ≤ Module.finrank F (Fin 2 → F) :=
            Submodule.finrank_le _
        _ = 2 := Module.finrank_fin_fun F
    omega
  have hker_ne : LinearMap.ker ψ ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hker_pos; omega
  obtain ⟨z, hz_mem, hz_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  refine ⟨⟨Submodule.span F {z}, finrank_span_singleton hz_ne⟩, ?_, ?_⟩
  · intro x hx y hy
    rw [hL1, Submodule.mem_span_singleton] at hx
    rw [Submodule.mem_span_singleton] at hy
    obtain ⟨c1, rfl⟩ := hx
    obtain ⟨c2, rfl⟩ := hy
    have hz1 : dotProduct v1 z = 0 := by
      have := congrFun hz_mem ⟨0, by omega⟩
      simpa [ψ] using this
    rw [smul_dotProduct, dotProduct_smul, hz1]
    simp
  · intro x hx y hy
    rw [hL2, Submodule.mem_span_singleton] at hx
    rw [Submodule.mem_span_singleton] at hy
    obtain ⟨c1, rfl⟩ := hx
    obtain ⟨c2, rfl⟩ := hy
    have hz2 : dotProduct v2 z = 0 := by
      have := congrFun hz_mem ⟨1, by omega⟩
      simpa [ψ] using this
    rw [smul_dotProduct, dotProduct_smul, hz2]
    simp

/-! #### Extended Binary Golay Code `G₂₄` and the 506-Vertex 15-Regular Witt Octad Graph `W₅₀₆` -/

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  match a with
  | ⟨0, _⟩ => left; rfl
  | ⟨1, _⟩ => right; rfl

private lemma zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

private def golayQR : Finset (ZMod 11) := {0, 1, 3, 4, 5, 9}

private def golayA (i j : Fin 12) : ZMod 2 :=
  if i.val = 0 then (if j.val = 0 then 0 else 1)
  else if j.val = 0 then 1
  else if (((j.val - 1 : ℕ) : ZMod 11) - ((i.val - 1 : ℕ) : ZMod 11)) ∈ golayQR then 1 else 0

private def golayMat : Matrix (Fin 12) (Fin 24) (ZMod 2) :=
  fun i j =>
    if h : j.val < 12 then (if i.val = j.val then 1 else 0)
    else golayA i ⟨j.val - 12, by omega⟩

private def golaySupp (c : Fin 24 → ZMod 2) : Finset (Fin 24) :=
  Finset.univ.filter (fun j => c j ≠ 0)

private def golayWt (c : Fin 24 → ZMod 2) : ℕ := (golaySupp c).card

private def golayEncodeLM : (Fin 12 → ZMod 2) →ₗ[ZMod 2] (Fin 24 → ZMod 2) where
  toFun u j := ∑ i : Fin 12, u i * golayMat i j
  map_add' u v := by ext j; simp [add_mul, Finset.sum_add_distrib]
  map_smul' a u := by ext j; simp [mul_assoc, Finset.mul_sum]

private def golayCode : Submodule (ZMod 2) (Fin 24 → ZMod 2) :=
  LinearMap.range golayEncodeLM

private lemma golayMat_row_wt : ∀ i : Fin 12, 4 ∣ golayWt (golayMat i) := by decide

private lemma golayMat_orth : ∀ i1 i2 : Fin 12, ∑ j : Fin 24, golayMat i1 j * golayMat i2 j = 0 := by
  decide

private lemma golayMat_sum_eq_one : ∀ j : Fin 24, ∑ i : Fin 12, golayMat i j = 1 := by decide

private lemma golayA_mul_transpose :
    ∀ i k : Fin 12, ∑ j : Fin 12, golayA i j * golayA k j = if i = k then 1 else 0 := by decide

private lemma golayA_row_wt_ge_7 :
    ∀ i : Fin 12, 7 ≤ (Finset.univ.filter (fun j : Fin 12 => golayA i j ≠ 0)).card := by decide

private lemma golayA_col_wt_ge_7 :
    ∀ j : Fin 12, 7 ≤ (Finset.univ.filter (fun i : Fin 12 => golayA i j ≠ 0)).card := by decide

private lemma golayA_pair_wt_ge_6 :
    ∀ i1 i2 : Fin 12, i1 ≠ i2 →
      6 ≤ (Finset.univ.filter (fun j : Fin 12 => golayA i1 j + golayA i2 j ≠ 0)).card := by decide

private lemma golayEncode_left (u : Fin 12 → ZMod 2) (i : Fin 12) :
    golayEncodeLM u ⟨i.val, by omega⟩ = u i := by
  change ∑ k : Fin 12, u k * golayMat k ⟨i.val, by omega⟩ = u i
  have hmat : ∀ k : Fin 12, golayMat k ⟨i.val, by omega⟩ = if k = i then 1 else 0 := by
    intro k
    simp only [golayMat, i.isLt, ↓reduceDIte, Fin.ext_iff]
  simp [hmat]

private lemma golayEncode_inj : Function.Injective golayEncodeLM := by
  intro u v h
  ext i
  have := congrFun h ⟨i.val, by omega⟩
  rwa [golayEncode_left, golayEncode_left] at this

private lemma golayCode_finrank : Module.finrank (ZMod 2) golayCode = 12 := by
  unfold golayCode
  rw [LinearMap.finrank_range_of_inj golayEncode_inj, Module.finrank_fin_fun]

private lemma golayCode_card : Nat.card golayCode = 4096 := by
  classical
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2) (V := golayCode),
    golayCode_finrank, ZMod.card]
  decide

private lemma golayCode_one_mem : (fun _ : Fin 24 => (1 : ZMod 2)) ∈ golayCode := by
  refine ⟨fun _ => 1, ?_⟩
  ext j
  simpa [golayEncodeLM] using golayMat_sum_eq_one j

private lemma golayCode_orth {c1 c2 : Fin 24 → ZMod 2}
    (hc1 : c1 ∈ golayCode) (hc2 : c2 ∈ golayCode) :
    ∑ j : Fin 24, c1 j * c2 j = 0 := by
  obtain ⟨u1, rfl⟩ := hc1
  obtain ⟨u2, rfl⟩ := hc2
  change ∑ j : Fin 24, (∑ i1 : Fin 12, u1 i1 * golayMat i1 j) *
      (∑ i2 : Fin 12, u2 i2 * golayMat i2 j) = 0
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i1 _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i2 _ => ?_
  have hfac : ∑ j : Fin 24, u1 i1 * golayMat i1 j * (u2 i2 * golayMat i2 j) =
      u1 i1 * u2 i2 * ∑ j : Fin 24, golayMat i1 j * golayMat i2 j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hfac, golayMat_orth i1 i2, mul_zero]

private lemma golayWt_add_eq (x y : Fin 24 → ZMod 2) :
    golayWt (x + y) + 2 * (golaySupp x ∩ golaySupp y).card = golayWt x + golayWt y := by
  have h1 : golaySupp (x + y) = (golaySupp x \ golaySupp y) ∪ (golaySupp y \ golaySupp x) := by
    ext j
    simp only [golaySupp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_sdiff, Pi.add_apply]
    rcases zmod2_cases (x j) with hxj | hxj <;> rcases zmod2_cases (y j) with hyj | hyj <;>
      simp [hxj, hyj, zmod2_one_add_one]
  have hdisj : Disjoint (golaySupp x \ golaySupp y) (golaySupp y \ golaySupp x) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    exact (Finset.mem_sdiff.mp hj2).2 (Finset.mem_sdiff.mp hj1).1
  have hsx := Finset.card_sdiff_add_card_inter (golaySupp x) (golaySupp y)
  have hsy := Finset.card_sdiff_add_card_inter (golaySupp y) (golaySupp x)
  rw [Finset.inter_comm] at hsy
  dsimp only [golayWt]
  rw [h1, Finset.card_union_of_disjoint hdisj]
  omega

private lemma even_card_inter_of_orth {x y : Fin 24 → ZMod 2}
    (h : ∑ j : Fin 24, x j * y j = 0) : 2 ∣ (golaySupp x ∩ golaySupp y).card := by
  have hsum : (∑ j : Fin 24, x j * y j) = ((golaySupp x ∩ golaySupp y).card : ZMod 2) := by
    have hfilt : Finset.univ.filter (fun j : Fin 24 => x j * y j ≠ 0) =
        golaySupp x ∩ golaySupp y := by
      ext j
      simp only [golaySupp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter]
      rcases zmod2_cases (x j) with hxj | hxj <;> rcases zmod2_cases (y j) with hyj | hyj <;>
        simp [hxj, hyj]
    have hsub : ∑ j : Fin 24, x j * y j =
        ∑ _j ∈ Finset.univ.filter (fun j : Fin 24 => x j * y j ≠ 0), (1 : ZMod 2) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases zmod2_cases (x j * y j) with hval | hval <;> simp [hval]
    rw [hsub, hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsum] at h
  exact (ZMod.natCast_eq_zero_iff _ 2).mp h

private lemma golayCode_doubly_even {c : Fin 24 → ZMod 2} (hc : c ∈ golayCode) :
    4 ∣ golayWt c := by
  obtain ⟨u, rfl⟩ := hc
  have hgen : ∀ S : Finset (Fin 12),
      4 ∣ golayWt (fun j => ∑ i ∈ S, golayMat i j) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [golayWt, golaySupp]
    | @insert a s ha ih =>
      let f : Fin 24 → ZMod 2 := golayMat a
      let g : Fin 24 → ZMod 2 := fun j => ∑ i ∈ s, golayMat i j
      have heq : (fun j => ∑ i ∈ insert a s, golayMat i j) = f + g := by
        ext j; simp [f, g, Finset.sum_insert ha]
      rw [heq]
      have hf_mem : f ∈ golayCode := by
        refine ⟨Pi.single a 1, ?_⟩
        ext j; simp [golayEncodeLM, Pi.single_apply, f]
      have hg_mem : g ∈ golayCode := by
        refine ⟨fun i => if i ∈ s then 1 else 0, ?_⟩
        ext j; simp [golayEncodeLM, g]
      have heven : 2 ∣ (golaySupp f ∩ golaySupp g).card :=
        even_card_inter_of_orth (golayCode_orth hf_mem hg_mem)
      have hadd := golayWt_add_eq f g
      have hfa : 4 ∣ golayWt f := golayMat_row_wt a
      have ih' : 4 ∣ golayWt g := ih
      rcases heven with ⟨r, hr⟩
      rcases hfa with ⟨a1, ha1⟩
      rcases ih' with ⟨a2, ha2⟩
      exact ⟨a1 + a2 - r, by omega⟩
  have hu_eq : golayEncodeLM u = fun j => ∑ i ∈ Finset.univ.filter (fun i : Fin 12 => u i ≠ 0),
      golayMat i j := by
    ext j
    change ∑ i : Fin 12, u i * golayMat i j = _
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases zmod2_cases (u i) with hui | hui <;> simp [hui]
  rw [hu_eq]
  exact hgen _

private lemma golayCode_min_dist {c : Fin 24 → ZMod 2} (hc : c ∈ golayCode) (hne : c ≠ 0) :
    8 ≤ golayWt c := by
  have hdvd := golayCode_doubly_even hc
  have hpos : 0 < golayWt c := by
    by_contra h0
    have hemp : golaySupp c = ∅ := Finset.card_eq_zero.mp (by dsimp only [golayWt] at h0; omega)
    apply hne
    ext j
    by_contra hj
    have : j ∈ golaySupp c := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    rw [hemp] at this
    exact Finset.notMem_empty j this
  by_contra hlt
  rcases hdvd with ⟨k, hk⟩
  have hwt4 : golayWt c = 4 := by omega
  obtain ⟨u, rfl⟩ := hc
  let L : Finset (Fin 12) := Finset.univ.filter (fun i => u i ≠ 0)
  let R : Finset (Fin 12) := Finset.univ.filter (fun j => (∑ i : Fin 12, u i * golayA i j) ≠ 0)
  have hsplit : golayWt (golayEncodeLM u) = L.card + R.card := by
    let fL : Fin 12 → Fin 24 := fun i => ⟨i.val, by omega⟩
    let fR : Fin 12 → Fin 24 := fun j => ⟨j.val + 12, by omega⟩
    have hfL_inj : Function.Injective fL := fun _ _ h =>
      Fin.ext (by have := congrArg Fin.val h; exact this)
    have hfR_inj : Function.Injective fR := fun _ _ h =>
      Fin.ext (by have := congrArg Fin.val h; dsimp only [fR] at this; omega)
    have hdisj : Disjoint (L.image fL) (R.image fR) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨j, _, heq⟩ := Finset.mem_image.mp hx2
      have hval := congrArg Fin.val heq
      dsimp only [fL, fR] at hval
      have hi := i.isLt
      omega
    have heq : golaySupp (golayEncodeLM u) = L.image fL ∪ R.image fR := by
      ext x
      simp only [golaySupp, L, R, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union, Finset.mem_image]
      by_cases hx : x.val < 12
      · constructor
        · intro hne_x
          left
          refine ⟨⟨x.val, hx⟩, ?_, Fin.ext rfl⟩
          rwa [← golayEncode_left u ⟨x.val, hx⟩]
        · rintro (⟨i, hi, rfl⟩ | ⟨j, _, heq⟩)
          · rwa [golayEncode_left]
          · have hval := congrArg Fin.val heq
            dsimp only [fR] at hval
            omega
      · constructor
        · intro hne_x
          right
          refine ⟨⟨x.val - 12, by have := x.isLt; omega⟩, ?_, Fin.ext (by dsimp only [fR]; omega)⟩
          have hval : golayEncodeLM u x =
              ∑ i : Fin 12, u i * golayA i ⟨x.val - 12, by have := x.isLt; omega⟩ := by
            change ∑ i : Fin 12, u i * golayMat i x = _
            refine Finset.sum_congr rfl fun i _ => ?_
            simp [golayMat, hx]
          rwa [← hval]
        · rintro (⟨i, _, heq⟩ | ⟨j, hj, rfl⟩)
          · have hval := congrArg Fin.val heq
            dsimp only [fL] at hval
            have hi := i.isLt
            omega
          · have hval : golayEncodeLM u (fR j) = ∑ i : Fin 12, u i * golayA i j := by
              change ∑ i : Fin 12, u i * golayMat i ⟨j.val + 12, by omega⟩ = _
              refine Finset.sum_congr rfl fun i _ => ?_
              have hnot : ¬ (j.val + 12 < 12) := by omega
              simp only [golayMat, hnot, ↓reduceDIte]
              have hj_eq : (⟨j.val + 12 - 12, by omega⟩ : Fin 12) = j := Fin.ext (by simp)
              rw [hj_eq]
            rwa [hval]
    dsimp only [golayWt]
    rw [heq, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective L hfL_inj,
      Finset.card_image_of_injective R hfR_inj]
  have hL_pos : 1 ≤ L.card := by
    by_contra h0
    have hLemp : L = ∅ := Finset.card_eq_zero.mp (by omega)
    apply hne
    have hu0 : u = 0 := by
      ext i
      by_contra hi
      have : i ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      rw [hLemp] at this; exact Finset.notMem_empty i this
    rw [hu0, map_zero]
  have hcases : L.card = 1 ∨ L.card = 2 ∨ L.card = 3 ∨ L.card = 4 := by omega
  rcases hcases with hL1 | hL2 | hL3 | hL4
  · obtain ⟨i0, hi0⟩ := Finset.card_eq_one.mp hL1
    have hu_eq : ∀ i, u i = if i = i0 then 1 else 0 := by
      intro i
      by_cases hi : i = i0
      · subst hi
        have hmem : i ∈ L := by rw [hi0]; simp
        have hne_i : u i ≠ 0 := (Finset.mem_filter.mp hmem).2
        rcases zmod2_cases (u i) with hval | hval
        · exact absurd hval hne_i
        · simp [hval]
      · have hnot : i ∉ L := by rw [hi0]; simp [hi]
        simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
        simp [hi, hnot]
    have hR_eq : R = Finset.univ.filter (fun j : Fin 12 => golayA i0 j ≠ 0) := by
      ext j; simp [R, hu_eq]
    have hR7 : 7 ≤ R.card := by rw [hR_eq]; exact golayA_row_wt_ge_7 i0
    omega
  · obtain ⟨i1, i2, hi12, hLeq⟩ := Finset.card_eq_two.mp hL2
    have hu_eq : ∀ i, u i = (if i = i1 then 1 else 0) + (if i = i2 then 1 else 0) := by
      intro i
      by_cases h1 : i = i1
      · subst h1
        have hmem : i ∈ L := by rw [hLeq]; simp
        have hne_i : u i ≠ 0 := (Finset.mem_filter.mp hmem).2
        rcases zmod2_cases (u i) with hval | hval
        · exact absurd hval hne_i
        · simp [hval, hi12]
      · by_cases h2 : i = i2
        · subst h2
          have hmem : i ∈ L := by rw [hLeq]; simp
          have hne_i : u i ≠ 0 := (Finset.mem_filter.mp hmem).2
          rcases zmod2_cases (u i) with hval | hval
          · exact absurd hval hne_i
          · simp [hval, h1]
        · have hnot : i ∉ L := by rw [hLeq]; simp [h1, h2]
          simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
          simp [h1, h2, hnot]
    have hR_eq : R = Finset.univ.filter (fun j : Fin 12 => golayA i1 j + golayA i2 j ≠ 0) := by
      ext j
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
      have hsum : ∑ i : Fin 12, u i * golayA i j = golayA i1 j + golayA i2 j := by
        simp_rw [hu_eq, add_mul, Finset.sum_add_distrib]
        simp
      rw [hsum]
    have hR6 : 6 ≤ R.card := by rw [hR_eq]; exact golayA_pair_wt_ge_6 i1 i2 hi12
    omega
  · have hR1 : R.card = 1 := by omega
    obtain ⟨j0, hj0⟩ := Finset.card_eq_one.mp hR1
    have hv_eq : ∀ j : Fin 12, ∑ i : Fin 12, u i * golayA i j = if j = j0 then 1 else 0 := by
      intro j
      by_cases hj : j = j0
      · subst hj
        have hmem : j ∈ R := by rw [hj0]; simp
        have hne_j : (∑ i : Fin 12, u i * golayA i j) ≠ 0 := (Finset.mem_filter.mp hmem).2
        rcases zmod2_cases (∑ i : Fin 12, u i * golayA i j) with hval | hval
        · exact absurd hval hne_j
        · simp [hval]
      · have hnot : j ∉ R := by rw [hj0]; simp [hj]
        simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
        simp [hj, hnot]
    have hu_col : ∀ k : Fin 12, u k = golayA k j0 := by
      intro k
      have h1 : ∑ j : Fin 12, (∑ i : Fin 12, u i * golayA i j) * golayA k j = golayA k j0 := by
        simp [hv_eq]
      have h2 : ∑ j : Fin 12, (∑ i : Fin 12, u i * golayA i j) * golayA k j = u k := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        have : ∀ i : Fin 12, ∑ j : Fin 12, u i * golayA i j * golayA k j =
            u i * if i = k then 1 else 0 := by
          intro i
          rw [← golayA_mul_transpose i k, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        simp [this]
      exact h2.symm.trans h1
    have hL_eq : L = Finset.univ.filter (fun k : Fin 12 => golayA k j0 ≠ 0) := by
      ext k; simp [L, hu_col]
    have hL7 : 7 ≤ L.card := by rw [hL_eq]; exact golayA_col_wt_ge_7 j0
    omega
  · have hR0 : R = ∅ := Finset.card_eq_zero.mp (by omega)
    have hv0 : ∀ j : Fin 12, ∑ i : Fin 12, u i * golayA i j = 0 := by
      intro j
      by_contra hne_j
      have : j ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne_j⟩
      rw [hR0] at this; exact Finset.notMem_empty j this
    have hu0 : ∀ k : Fin 12, u k = 0 := by
      intro k
      have h1 : ∑ j : Fin 12, (∑ i : Fin 12, u i * golayA i j) * golayA k j = 0 := by
        simp [hv0]
      have h2 : ∑ j : Fin 12, (∑ i : Fin 12, u i * golayA i j) * golayA k j = u k := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        have : ∀ i : Fin 12, ∑ j : Fin 12, u i * golayA i j * golayA k j =
            u i * if i = k then 1 else 0 := by
          intro i
          rw [← golayA_mul_transpose i k, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        simp [this]
      exact h2.symm.trans h1
    have hL0 : L = ∅ := by
      ext k; simp [L, hu0]
    rw [hL0] at hL4; simp at hL4

/-- Self-duality: `v` is orthogonal to every row of `golayMat` iff `v ∈ golayCode`. -/
private lemma mem_golayCode_iff_orth (v : Fin 24 → ZMod 2) :
    v ∈ golayCode ↔ ∀ i : Fin 12, ∑ j : Fin 24, golayMat i j * v j = 0 := by
  let evalG : (Fin 24 → ZMod 2) →ₗ[ZMod 2] (Fin 12 → ZMod 2) :=
    { toFun := fun w i => ∑ j : Fin 24, golayMat i j * w j
      map_add' := fun w1 w2 => by ext i; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun a w => by
        ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring }
  have hle : golayCode ≤ LinearMap.ker evalG := by
    intro c hc
    ext i
    have hrow : golayMat i ∈ golayCode := by
      refine ⟨Pi.single i 1, ?_⟩
      ext j; simp [golayEncodeLM, Pi.single_apply]
    exact golayCode_orth hrow hc
  have hsurj : LinearMap.range evalG = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro y
    refine ⟨fun j => if h : j.val < 12 then y ⟨j.val, h⟩ else 0, ?_⟩
    ext i
    change ∑ j : Fin 24, golayMat i j * (if h : j.val < 12 then y ⟨j.val, h⟩ else 0) = y i
    have hterm : ∀ j : Fin 24,
        golayMat i j * (if h : j.val < 12 then y ⟨j.val, h⟩ else 0) =
          if j = ⟨i.val, by omega⟩ then y i else 0 := by
      intro j
      by_cases hj : j.val < 12
      · by_cases hij : i.val = j.val
        · simp only [golayMat, hj, hij, ↓reduceDIte, ↓reduceIte, one_mul]
          have hji : j = ⟨i.val, by omega⟩ := Fin.ext hij.symm
          simp [hji]
        · have hji : j ≠ ⟨i.val, by omega⟩ := fun h => hij (congrArg Fin.val h).symm
          simp [golayMat, hj, hij, hji]
      · have hne : j ≠ ⟨i.val, by omega⟩ := fun h => hj (by rw [h]; exact i.isLt)
        simp [hj, hne]
    simp [hterm]
  have hker_rank : Module.finrank (ZMod 2) (LinearMap.ker evalG) = 12 := by
    have hnull := LinearMap.finrank_range_add_finrank_ker evalG
    rw [hsurj, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hnull
    omega
  have heq : golayCode = LinearMap.ker evalG :=
    Submodule.eq_of_le_of_finrank_eq hle (by rw [golayCode_finrank, hker_rank])
  rw [heq]
  constructor
  · intro hv i; exact congrFun hv i
  · intro h; ext i; exact h i

/-- For any `T : Finset (Fin 24)` with `T.card ≤ 7`, the number of codewords `c ∈ golayCode`
containing `T` (`T ⊆ golaySupp c`) is `2 ^ (12 - T.card)`. -/
private lemma card_golayCode_containing (T : Finset (Fin 24)) (hT : T.card ≤ 7) :
    Nat.card {c : golayCode // T ⊆ golaySupp c.1} = 2 ^ (12 - T.card) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let M : Matrix (Fin 12) T (ZMod 2) := fun i j => golayMat i j.1
  have hM_inj : Function.Injective M.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro w hw
    let v : Fin 24 → ZMod 2 := fun j => if hj : j ∈ T then w ⟨j, hj⟩ else 0
    have hv_mem : v ∈ golayCode := by
      rw [mem_golayCode_iff_orth]
      intro i
      have hwi : ∑ j : T, golayMat i j.1 * w j = 0 := congrFun hw i
      rw [← hwi]
      have h1 : ∑ j : Fin 24, golayMat i j * v j = ∑ j ∈ T, golayMat i j * v j := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) ?_
        intro j _ hjnot; simp [v, hjnot]
      rw [h1, ← Finset.sum_coe_sort T]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [v, j.2]
    have hv_wt : golayWt v ≤ T.card := by
      have hsub : golaySupp v ⊆ T := by
        intro j hj
        by_contra hnot
        exact (Finset.mem_filter.mp hj).2 (by simp [v, hnot])
      exact Finset.card_le_card hsub
    have hv0 : v = 0 := by
      by_contra hvne
      have := golayCode_min_dist hv_mem hvne
      omega
    ext ⟨j, hj⟩
    have := congrFun hv0 j
    simpa [v, hj] using this
  have hMT_surj : Function.Surjective M.transpose.mulVecLin := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    have h1 : Module.finrank (ZMod 2) (LinearMap.range M.transpose.mulVecLin) = M.transpose.rank := rfl
    have h2 : M.transpose.rank = M.rank := Matrix.rank_transpose M
    have h3 : M.rank = Module.finrank (ZMod 2) (T → ZMod 2) := by
      change Module.finrank (ZMod 2) (LinearMap.range M.mulVecLin) = _
      exact LinearMap.finrank_range_of_inj hM_inj
    rw [h1, h2, h3]
  have hMT_eq : ∀ u : Fin 12 → ZMod 2, ∀ j : T, M.transpose.mulVecLin u j = golayEncodeLM u j.1 := by
    intro u j
    change ∑ i : Fin 12, golayMat i j.1 * u i = ∑ i : Fin 12, u i * golayMat i j.1
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  obtain ⟨u0, hu0⟩ := hMT_surj (fun _ => 1)
  have hker_card : Fintype.card (LinearMap.ker M.transpose.mulVecLin) = 2 ^ (12 - T.card) := by
    have hnull := LinearMap.finrank_range_add_finrank_ker M.transpose.mulVecLin
    rw [LinearMap.range_eq_top.mpr hMT_surj, finrank_top, Module.finrank_fin_fun,
      Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hnull
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
    congr 1
    omega
  rw [← hker_card]
  refine Finset.card_bij (fun c hc => ⟨Classical.choose c.2 - u0, ?_⟩) ?_ ?_ ?_
  · have hce : golayEncodeLM (Classical.choose c.2) = c.1 := Classical.choose_spec c.2
    rw [LinearMap.mem_ker, map_sub, hu0]
    ext ⟨j, hj⟩
    rw [Pi.sub_apply, hMT_eq, hce]
    have hmem : j ∈ golaySupp c.1 := (Finset.mem_filter.mp hc).2 hj
    have hne : c.1 j ≠ 0 := (Finset.mem_filter.mp hmem).2
    rcases zmod2_cases (c.1 j) with hval | hval
    · exact absurd hval hne
    · simp [hval]
  · intro c _
    exact Finset.mem_univ _
  · intro c1 _ c2 _ heq
    have hu_eq : Classical.choose c1.2 = Classical.choose c2.2 :=
      sub_left_inj.mp (congrArg Subtype.val heq)
    exact Subtype.ext ((Classical.choose_spec c1.2).symm.trans
      ((congrArg golayEncodeLM hu_eq).trans (Classical.choose_spec c2.2)))
  · intro w _
    let u := w.1 + u0
    have hu_mem : golayEncodeLM u ∈ golayCode := ⟨u, rfl⟩
    refine ⟨⟨golayEncodeLM u, hu_mem⟩, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      intro j hj
      rw [golaySupp, Finset.mem_filter]
      refine ⟨Finset.mem_univ j, ?_⟩
      change golayEncodeLM u j ≠ 0
      rw [← hMT_eq u ⟨j, hj⟩]
      have : M.transpose.mulVecLin u = fun _ => 1 := by
        dsimp only [u]
        rw [map_add, LinearMap.mem_ker.mp w.2, zero_add, hu0]
      rw [this]; dsimp only; decide
    · apply Subtype.ext
      dsimp only
      have hch : Classical.choose hu_mem = u := golayEncode_inj (Classical.choose_spec hu_mem)
      rw [hch]
      simp [u]

private abbrev GolayOctad := {c : golayCode // golayWt c.1 = 8}

private lemma card_golayOctads : Nat.card GolayOctad = 759 := by
  classical
  let A : ℕ → ℕ := fun k => (Finset.univ.filter (fun c : golayCode => golayWt c.1 = k)).card
  have hwt_cases : ∀ c : golayCode,
      golayWt c.1 = 0 ∨ golayWt c.1 = 8 ∨ golayWt c.1 = 12 ∨ golayWt c.1 = 16 ∨ golayWt c.1 = 24 := by
    intro c
    have hdvd := golayCode_doubly_even c.2
    have hle24 : golayWt c.1 ≤ 24 := by
      calc golayWt c.1 ≤ (Finset.univ : Finset (Fin 24)).card := Finset.card_le_univ _
        _ = 24 := by simp
    by_cases h0 : c.1 = 0
    · left; simp [h0, golayWt, golaySupp]
    have hge8 : 8 ≤ golayWt c.1 := golayCode_min_dist c.2 h0
    let c1 : Fin 24 → ZMod 2 := c.1 + fun _ => 1
    have hc1_mem : c1 ∈ golayCode := Submodule.add_mem _ c.2 golayCode_one_mem
    have hc1_wt : golayWt c1 = 24 - golayWt c.1 := by
      have hsupp : golaySupp c1 = (golaySupp c.1)ᶜ := by
        ext j
        simp only [golaySupp, c1, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_compl, Pi.add_apply]
        rcases zmod2_cases (c.1 j) with hval | hval <;> simp [hval, zmod2_one_add_one]
      dsimp only [golayWt]
      rw [hsupp, Finset.card_compl, Fintype.card_fin]
    by_cases h24 : c1 = 0
    · right; right; right; right
      have : golayWt c1 = 0 := by simp [h24, golayWt, golaySupp]
      omega
    have hc1_ge8 : 8 ≤ golayWt c1 := golayCode_min_dist hc1_mem h24
    rcases hdvd with ⟨k, hk⟩
    omega
  have hA0 : A 0 = 1 := by
    have heq : Finset.univ.filter (fun c : golayCode => golayWt c.1 = 0) = {0} := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h0
        apply Subtype.ext
        ext j
        by_contra hj
        have : j ∈ golaySupp c.1 := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
        have hemp : golaySupp c.1 = ∅ := Finset.card_eq_zero.mp h0
        rw [hemp] at this; exact Finset.notMem_empty j this
      · rintro rfl; simp [golayWt, golaySupp]
    simp [A, heq]
  have hA_compl : ∀ k : ℕ, k ≤ 24 → A (24 - k) = A k := by
    intro k hk
    let oneC : golayCode := ⟨fun _ => 1, golayCode_one_mem⟩
    refine Finset.card_bij (fun c _ => c + oneC) ?_ ?_ ?_
    · intro c hc
      rw [Finset.mem_filter] at hc ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hsupp : golaySupp (c + oneC).1 = (golaySupp c.1)ᶜ := by
        ext j
        simp only [golaySupp, oneC, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_compl, Submodule.coe_add, Pi.add_apply]
        rcases zmod2_cases (c.1 j) with hval | hval <;> simp [hval, zmod2_one_add_one]
      change (golaySupp (c + oneC).1).card = k
      rw [hsupp, Finset.card_compl, Fintype.card_fin]
      have := hc.2; dsimp only [golayWt] at this; omega
    · intro c1 _ c2 _ h; exact add_right_cancel h
    · intro c hc
      refine ⟨c + oneC, ?_, ?_⟩
      · rw [Finset.mem_filter] at hc ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have hsupp : golaySupp (c + oneC).1 = (golaySupp c.1)ᶜ := by
          ext j
          simp only [golaySupp, oneC, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_compl, Submodule.coe_add, Pi.add_apply]
          rcases zmod2_cases (c.1 j) with hval | hval <;> simp [hval, zmod2_one_add_one]
        change (golaySupp (c + oneC).1).card = 24 - k
        have hcw : (golaySupp c.1).card = k := hc.2
        rw [hsupp, Finset.card_compl, Fintype.card_fin, hcw]
      · apply Subtype.ext; ext j
        simp only [oneC, Submodule.coe_add, Pi.add_apply]
        rcases zmod2_cases (c.1 j) with hval | hval <;> simp [hval, zmod2_one_add_one]
  have hA24 : A 24 = 1 := by simpa using hA_compl 0 (by omega) |>.trans hA0
  have hA16 : A 16 = A 8 := hA_compl 8 (by omega)
  have hsum_all : ∀ f : ℕ → ℕ,
      ∑ c : golayCode, f (golayWt c.1) =
        A 0 * f 0 + A 8 * f 8 + A 12 * f 12 + A 16 * f 16 + A 24 * f 24 := by
    intro f
    have hpart := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset golayCode)) (t := ({0, 8, 12, 16, 24} : Finset ℕ))
      (g := fun c : golayCode => golayWt c.1)
      (fun c _ => by simp only [Finset.mem_insert, Finset.mem_singleton]; exact hwt_cases c)
      (f := fun c : golayCode => f (golayWt c.1))
    rw [← hpart]
    have hstep : ∀ k ∈ ({0, 8, 12, 16, 24} : Finset ℕ),
        ∑ c ∈ Finset.univ.filter (fun c : golayCode => golayWt c.1 = k), f (golayWt c.1) =
          A k * f k := by
      intro k _
      calc ∑ c ∈ Finset.univ.filter (fun c : golayCode => golayWt c.1 = k), f (golayWt c.1)
          = ∑ _c ∈ Finset.univ.filter (fun c : golayCode => golayWt c.1 = k), f k :=
            Finset.sum_congr rfl fun c hc => by rw [(Finset.mem_filter.mp hc).2]
        _ = A k * f k := by simp [A]
    rw [Finset.sum_congr rfl hstep,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    ring
  have hcard4096 : Fintype.card golayCode = 4096 := by
    rw [← Nat.card_eq_fintype_card]; exact golayCode_card
  have heq1 : A 0 + A 8 + A 12 + A 16 + A 24 = 4096 := by
    have h1 := hsum_all (fun _ => 1)
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, hcard4096] at h1
    omega
  rw [hA0, hA24, hA16] at heq1
  have heq2 : ∑ c : golayCode, Nat.choose (golayWt c.1) 4 = 10626 * 256 := by
    let P4 := Finset.powersetCard 4 (Finset.univ : Finset (Fin 24))
    have hLHS : ∑ c : golayCode, Nat.choose (golayWt c.1) 4 =
        ∑ c : golayCode, (P4.filter (fun T => T ⊆ golaySupp c.1)).card := by
      refine Finset.sum_congr rfl fun c _ => ?_
      have heq_f : P4.filter (fun T => T ⊆ golaySupp c.1) = Finset.powersetCard 4 (golaySupp c.1) := by
        ext T
        simp only [P4, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
        exact and_comm
      rw [heq_f, Finset.card_powersetCard]; rfl
    rw [hLHS]
    simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    have hRHS : ∑ T ∈ P4, ∑ c : golayCode, (if T ⊆ golaySupp c.1 then 1 else 0) =
        ∑ _T ∈ P4, 256 := by
      refine Finset.sum_congr rfl fun T hT => ?_
      rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
      have hcardT : T.card = 4 := (Finset.mem_powersetCard.mp hT).2
      have hcont := card_golayCode_containing T (by omega)
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hcont
      rw [hcont, hcardT]
      decide
    rw [hRHS, Finset.sum_const, smul_eq_mul]
    have hP4 : P4.card = 10626 := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      decide
    rw [hP4]
  have heq2' := hsum_all (fun k => Nat.choose k 4)
  rw [heq2] at heq2'
  have hc0 : Nat.choose 0 4 = 0 := by decide
  have hc8 : Nat.choose 8 4 = 70 := by decide
  have hc12 : Nat.choose 12 4 = 495 := by decide
  have hc16 : Nat.choose 16 4 = 1820 := by decide
  have hc24 : Nat.choose 24 4 = 10626 := by decide
  rw [hc0, hc8, hc12, hc16, hc24, hA0, hA24, hA16] at heq2'
  have hA8 : A 8 = 759 := by omega
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact hA8

/-- Steiner system `S(5, 8, 24)`: every 5-subset of `Fin 24` lies in a unique Golay octad. -/
private lemma golayOctad_unique_of_five (S : Finset (Fin 24)) (hS : S.card = 5) :
    ∃! c : GolayOctad, S ⊆ golaySupp c.1.1 := by
  classical
  have huniq : ∀ c1 c2 : GolayOctad, S ⊆ golaySupp c1.1.1 → S ⊆ golaySupp c2.1.1 → c1 = c2 := by
    intro c1 c2 h1 h2
    by_contra hne
    have hdiff_ne : c1.1.1 + c2.1.1 ≠ 0 := by
      intro h0
      apply hne
      apply Subtype.ext; apply Subtype.ext; ext j
      have := congrFun h0 j
      simp only [Pi.add_apply, Pi.zero_apply] at this
      rcases zmod2_cases (c1.1.1 j) with h1j | h1j <;>
        rcases zmod2_cases (c2.1.1 j) with h2j | h2j <;> simp_all [zmod2_one_add_one]
    have hdiff_mem : c1.1.1 + c2.1.1 ∈ golayCode := Submodule.add_mem _ c1.1.2 c2.1.2
    have hge8 := golayCode_min_dist hdiff_mem hdiff_ne
    have hadd := golayWt_add_eq c1.1.1 c2.1.1
    have hinter : 5 ≤ (golaySupp c1.1.1 ∩ golaySupp c2.1.1).card := by
      calc 5 = S.card := hS.symm
        _ ≤ (golaySupp c1.1.1 ∩ golaySupp c2.1.1).card :=
          Finset.card_le_card (Finset.subset_inter h1 h2)
    rw [c1.2, c2.2] at hadd
    omega
  let P5 := Finset.powersetCard 5 (Finset.univ : Finset (Fin 24))
  let covered := P5.filter (fun T => ∃ c : GolayOctad, T ⊆ golaySupp c.1.1)
  have hcov_card : covered.card = P5.card := by
    have hsum : ∑ T ∈ covered, (Finset.univ.filter (fun c : GolayOctad => T ⊆ golaySupp c.1.1)).card =
        ∑ c : GolayOctad, (Finset.powersetCard 5 (golaySupp c.1.1)).card := by
      have h1 : ∑ T ∈ covered, (Finset.univ.filter (fun c : GolayOctad => T ⊆ golaySupp c.1.1)).card =
          ∑ T ∈ P5, (Finset.univ.filter (fun c : GolayOctad => T ⊆ golaySupp c.1.1)).card := by
        refine Finset.sum_subset (Finset.filter_subset _ _) ?_
        intro T hTP5 hnot
        simp only [covered, Finset.mem_filter, not_and, not_exists] at hnot
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro c _
        exact hnot hTP5 c
      rw [h1]
      simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones, ← Finset.card_eq_sum_ones]
      congr 1
      ext T
      simp only [P5, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      exact and_comm
    have hLHS : ∑ T ∈ covered, (Finset.univ.filter (fun c : GolayOctad => T ⊆ golaySupp c.1.1)).card =
        covered.card := by
      have h1 : ∀ T ∈ covered,
          (Finset.univ.filter (fun c : GolayOctad => T ⊆ golaySupp c.1.1)).card = 1 := by
        intro T hT
        obtain ⟨hTP5, c0, hc0⟩ := Finset.mem_filter.mp hT
        have hT5 : T.card = 5 := (Finset.mem_powersetCard.mp hTP5).2
        have hsing : Finset.univ.filter (fun c : GolayOctad => T ⊆ golaySupp c.1.1) = {c0} := by
          ext c
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hc
            by_contra hne
            have hdiff_ne : c.1.1 + c0.1.1 ≠ 0 := by
              intro h0; apply hne; apply Subtype.ext; apply Subtype.ext; ext j
              have := congrFun h0 j; simp only [Pi.add_apply, Pi.zero_apply] at this
              rcases zmod2_cases (c.1.1 j) with h1j | h1j <;>
                rcases zmod2_cases (c0.1.1 j) with h2j | h2j <;> simp_all [zmod2_one_add_one]
            have hge8 := golayCode_min_dist (Submodule.add_mem _ c.1.2 c0.1.2) hdiff_ne
            have hadd := golayWt_add_eq c.1.1 c0.1.1
            have hinter : 5 ≤ (golaySupp c.1.1 ∩ golaySupp c0.1.1).card := by
              calc 5 = T.card := hT5.symm
                _ ≤ _ := Finset.card_le_card (Finset.subset_inter hc hc0)
            rw [c.2, c0.2] at hadd; omega
          · rintro rfl; exact hc0
        rw [hsing, Finset.card_singleton]
      rw [Finset.sum_congr rfl h1]
      simp
    have hRHS : ∑ c : GolayOctad, (Finset.powersetCard 5 (golaySupp c.1.1)).card = 42504 := by
      have h1 : ∀ c : GolayOctad, (Finset.powersetCard 5 (golaySupp c.1.1)).card = 56 := by
        intro c
        rw [Finset.card_powersetCard]
        have : (golaySupp c.1.1).card = 8 := c.2
        rw [this]; decide
      have hcard759 : Fintype.card GolayOctad = 759 := by
        rw [← Nat.card_eq_fintype_card]; exact card_golayOctads
      rw [Finset.sum_congr rfl (fun c _ => h1 c)]
      simp [hcard759]
    have hP5_card : P5.card = 42504 := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; decide
    omega
  have hcov_eq : covered = P5 := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hcov_card.ge
  have hS_in : S ∈ covered := by
    rw [hcov_eq]; exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩
  obtain ⟨_, c0, hc0⟩ := Finset.mem_filter.mp hS_in
  exact ⟨c0, hc0, fun c hc => huniq c c0 hc hc0⟩

/-- Number of Golay octads containing a given `k`-subset (`k ≤ 5`). -/
private lemma card_golayOctads_containing (S : Finset (Fin 24)) (hS : S.card ≤ 5) :
    Nat.card {c : GolayOctad // S ⊆ golaySupp c.1.1} *
      Nat.choose (8 - S.card) (5 - S.card) = Nat.choose (24 - S.card) (5 - S.card) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let Ext := Finset.powersetCard (5 - S.card) Sᶜ
  let OctS := Finset.univ.filter (fun c : GolayOctad => S ⊆ golaySupp c.1.1)
  have hsum : ∑ c ∈ OctS, (Finset.powersetCard (5 - S.card) (golaySupp c.1.1 \ S)).card = Ext.card := by
    have hbi : Ext = OctS.biUnion (fun c => Finset.powersetCard (5 - S.card) (golaySupp c.1.1 \ S)) := by
      ext T
      simp only [Ext, OctS, Finset.mem_powersetCard, Finset.mem_biUnion, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hTsub, hTcard⟩
        have hdisj : Disjoint S T := Finset.subset_compl_iff_disjoint_left.mp hTsub
        have h5 : (S ∪ T).card = 5 := by
          rw [Finset.card_union_of_disjoint hdisj, hTcard]; omega
        obtain ⟨c, hc, _⟩ := golayOctad_unique_of_five (S ∪ T) h5
        refine ⟨c, Finset.subset_union_left.trans hc, ?_, hTcard⟩
        intro x hx
        exact Finset.mem_sdiff.mpr ⟨hc (Finset.mem_union_right _ hx),
          Finset.disjoint_right.mp hdisj hx⟩
      · rintro ⟨c, _, hTsub, hTcard⟩
        refine ⟨?_, hTcard⟩
        rw [Finset.subset_compl_iff_disjoint_left, Finset.disjoint_right]
        intro x hx
        exact (Finset.mem_sdiff.mp (hTsub hx)).2
    rw [hbi, Finset.card_biUnion]
    intro c1 hc1 c2 hc2 hne
    refine Finset.disjoint_left.mpr fun T hT1 hT2 => ?_
    obtain ⟨hT1sub, hT1card⟩ := Finset.mem_powersetCard.mp hT1
    obtain ⟨hT2sub, _⟩ := Finset.mem_powersetCard.mp hT2
    have hdisj : Disjoint S T := Finset.disjoint_right.mpr fun x hx =>
      (Finset.mem_sdiff.mp (hT1sub hx)).2
    have h5 : (S ∪ T).card = 5 := by rw [Finset.card_union_of_disjoint hdisj, hT1card]; omega
    obtain ⟨_, _, huniq⟩ := golayOctad_unique_of_five (S ∪ T) h5
    have h1 : S ∪ T ⊆ golaySupp c1.1.1 :=
      Finset.union_subset (Finset.mem_filter.mp hc1).2 (hT1sub.trans Finset.sdiff_subset)
    have h2 : S ∪ T ⊆ golaySupp c2.1.1 :=
      Finset.union_subset (Finset.mem_filter.mp hc2).2 (hT2sub.trans Finset.sdiff_subset)
    exact hne ((huniq c1 h1).trans (huniq c2 h2).symm)
  have hLHS : ∑ c ∈ OctS, (Finset.powersetCard (5 - S.card) (golaySupp c.1.1 \ S)).card =
      OctS.card * Nat.choose (8 - S.card) (5 - S.card) := by
    have h1 : ∀ c ∈ OctS, (Finset.powersetCard (5 - S.card) (golaySupp c.1.1 \ S)).card =
        Nat.choose (8 - S.card) (5 - S.card) := by
      intro c hc
      rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.mem_filter.mp hc).2]
      have : (golaySupp c.1.1).card = 8 := c.2
      rw [this]
    rw [Finset.sum_congr rfl h1]
    simp
  have hRHS : Ext.card = Nat.choose (24 - S.card) (5 - S.card) := by
    rw [Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin]
  rw [hLHS, hRHS] at hsum
  exact hsum

/-- The 506 vertices of the Witt octad graph `W₅₀₆`: Golay octads not containing `⟨23, _⟩`. -/
private abbrev W506Vert := {c : GolayOctad // (⟨23, by omega⟩ : Fin 24) ∉ golaySupp c.1.1}

private def w506Graph : SimpleGraph W506Vert where
  Adj A B := Disjoint (golaySupp A.1.1.1) (golaySupp B.1.1.1)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun A h => by
    have hemp : golaySupp A.1.1.1 = ∅ := disjoint_self.mp h
    have h8 : (golaySupp A.1.1.1).card = 8 := A.1.2
    simp [hemp] at h8⟩

private lemma card_w506Vert : Nat.card W506Vert = 506 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let x0 : Fin 24 := ⟨23, by omega⟩
  have hx0 : (Finset.univ.filter (fun c : GolayOctad => ({x0} : Finset (Fin 24)) ⊆ golaySupp c.1.1)).card =
      253 := by
    have h := card_golayOctads_containing {x0} (by simp)
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
    simp only [Finset.card_singleton] at h
    have hc1 : Nat.choose 7 4 = 35 := by decide
    have hc2 : Nat.choose 23 4 = 8855 := by decide
    rw [hc1, hc2] at h
    omega
  have hpart := card_filter_add_card_filter_not' (Finset.univ : Finset GolayOctad)
    (fun c : GolayOctad => x0 ∈ golaySupp c.1.1)
  have hcard759 : (Finset.univ : Finset GolayOctad).card = 759 := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]; exact card_golayOctads
  have heq_f : Finset.univ.filter (fun c : GolayOctad => x0 ∈ golaySupp c.1.1) =
      Finset.univ.filter (fun c : GolayOctad => ({x0} : Finset (Fin 24)) ⊆ golaySupp c.1.1) := by
    ext c; simp
  rw [heq_f, hx0, hcard759] at hpart
  change (Finset.univ.filter (fun c : GolayOctad => x0 ∉ golaySupp c.1.1)).card = 506
  omega

private lemma golayOctad_inter_cases (A B : GolayOctad) (hne : A ≠ B) :
    (golaySupp A.1.1 ∩ golaySupp B.1.1).card = 0 ∨
    (golaySupp A.1.1 ∩ golaySupp B.1.1).card = 2 ∨
    (golaySupp A.1.1 ∩ golaySupp B.1.1).card = 4 := by
  have hdiff_ne : A.1.1 + B.1.1 ≠ 0 := by
    intro h0; apply hne; apply Subtype.ext; apply Subtype.ext; ext j
    have := congrFun h0 j; simp only [Pi.add_apply, Pi.zero_apply] at this
    rcases zmod2_cases (A.1.1 j) with h1 | h1 <;>
      rcases zmod2_cases (B.1.1 j) with h2 | h2 <;> simp_all [zmod2_one_add_one]
  have hdiff_mem : A.1.1 + B.1.1 ∈ golayCode := Submodule.add_mem _ A.1.2 B.1.2
  have hge8 := golayCode_min_dist hdiff_mem hdiff_ne
  have hdvd := golayCode_doubly_even hdiff_mem
  have hadd := golayWt_add_eq A.1.1 B.1.1
  rw [A.2, B.2] at hadd
  rcases hdvd with ⟨k, hk⟩
  omega

private lemma w506Graph_deg (A : W506Vert) : (w506Graph.neighborSet A).ncard = 15 := by
  classical
  let x0 : Fin 24 := ⟨23, by omega⟩
  let sA := golaySupp A.1.1.1
  have hsA : sA.card = 8 := A.1.2
  have hcard759 : Fintype.card GolayOctad = 759 := by
    rw [← Nat.card_eq_fintype_card]; exact card_golayOctads
  have hc04 : Nat.choose 0 4 = 0 := by decide
  have hc24 : Nat.choose 2 4 = 0 := by decide
  have hc44 : Nat.choose 4 4 = 1 := by decide
  have hc02 : Nat.choose 0 2 = 0 := by decide
  have hc22 : Nat.choose 2 2 = 1 := by decide
  have hc42 : Nat.choose 4 2 = 6 := by decide
  have hcount_all : (Finset.univ.filter (fun B : GolayOctad =>
      Disjoint sA (golaySupp B.1.1))).card = 30 := by
    let O_other := Finset.univ.erase A.1
    let N0 := O_other.filter (fun B => (sA ∩ golaySupp B.1.1).card = 0)
    let N2 := O_other.filter (fun B => (sA ∩ golaySupp B.1.1).card = 2)
    let N4 := O_other.filter (fun B => (sA ∩ golaySupp B.1.1).card = 4)
    have hsum_card : N0.card + N2.card + N4.card = 758 := by
      have hpart := Finset.sum_card_fiberwise_eq_card_filter O_other ({0, 2, 4} : Finset ℕ)
        (fun B => (sA ∩ golaySupp B.1.1).card)
      have hfilt : O_other.filter (fun B => (sA ∩ golaySupp B.1.1).card ∈ ({0, 2, 4} : Finset ℕ)) =
          O_other := Finset.filter_true_of_mem fun B hB => by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact golayOctad_inter_cases A.1 B (Finset.mem_erase.mp hB).1.symm
      rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard759,
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at hpart
      change N0.card + (N2.card + N4.card) = 759 - 1 at hpart
      omega
    have hN4 : N4.card = 280 := by
      have h1 : ∑ B ∈ O_other, Nat.choose (sA ∩ golaySupp B.1.1).card 4 = N4.card := by
        have hpt : ∀ B ∈ O_other, Nat.choose (sA ∩ golaySupp B.1.1).card 4 =
            if (sA ∩ golaySupp B.1.1).card = 4 then 1 else 0 := by
          intro B hB
          rcases golayOctad_inter_cases A.1 B (Finset.mem_erase.mp hB).1.symm with h | h | h
          · change Nat.choose (golaySupp A.1.1.1 ∩ golaySupp B.1.1).card 4 = _; rw [h, hc04]; simp
          · change Nat.choose (golaySupp A.1.1.1 ∩ golaySupp B.1.1).card 4 = _; rw [h, hc24]; simp
          · change Nat.choose (golaySupp A.1.1.1 ∩ golaySupp B.1.1).card 4 = _; rw [h, hc44]; simp
        rw [Finset.sum_congr rfl hpt, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      have h2 : ∑ B ∈ O_other, Nat.choose (sA ∩ golaySupp B.1.1).card 4 = 280 := by
        let P4 := Finset.powersetCard 4 sA
        have hLHS : ∑ B ∈ O_other, Nat.choose (sA ∩ golaySupp B.1.1).card 4 =
            ∑ B ∈ O_other, (P4.filter (fun T => T ⊆ golaySupp B.1.1)).card := by
          refine Finset.sum_congr rfl fun B _ => ?_
          have : P4.filter (fun T => T ⊆ golaySupp B.1.1) =
              Finset.powersetCard 4 (sA ∩ golaySupp B.1.1) := by
            ext T
            simp only [P4, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_inter_iff]
            exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
          rw [this, Finset.card_powersetCard]
        rw [hLHS]
        simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        rw [Finset.sum_comm]
        have hinner : ∀ T ∈ P4,
            ∑ B ∈ O_other, (if T ⊆ golaySupp B.1.1 then 1 else 0) = 4 := by
          intro T hT
          obtain ⟨hTsub, hT4⟩ := Finset.mem_powersetCard.mp hT
          have hall := card_golayOctads_containing T (by omega)
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hT4] at hall
          have hc1 : Nat.choose 4 1 = 4 := by decide
          have hc2 : Nat.choose 20 1 = 20 := by decide
          rw [hc1, hc2] at hall
          have hadd := Finset.add_sum_erase Finset.univ
            (fun B : GolayOctad => if T ⊆ golaySupp B.1.1 then 1 else 0) (Finset.mem_univ A.1)
          have hA1 : (if T ⊆ golaySupp A.1.1.1 then (1 : ℕ) else 0) = 1 := by
            dsimp only [sA] at hTsub; simp [hTsub]
          have htot : ∑ B : GolayOctad, (if T ⊆ golaySupp B.1.1 then 1 else 0) = 5 := by
            rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]; omega
          change _ + ∑ B ∈ O_other, (if T ⊆ golaySupp B.1.1 then 1 else 0) = _ at hadd
          omega
        rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul,
          Finset.card_powersetCard, hsA]
        decide
      omega
    have hN2 : 6 * N4.card + N2.card = 2128 := by
      have h1 : ∑ B ∈ O_other, Nat.choose (sA ∩ golaySupp B.1.1).card 2 =
          6 * N4.card + N2.card := by
        have hpart := Finset.sum_fiberwise_of_maps_to (s := O_other) (t := ({0, 2, 4} : Finset ℕ))
          (g := fun B => (sA ∩ golaySupp B.1.1).card)
          (fun B hB => by
            simp only [Finset.mem_insert, Finset.mem_singleton]
            exact golayOctad_inter_cases A.1 B (Finset.mem_erase.mp hB).1.symm)
          (f := fun B => Nat.choose (sA ∩ golaySupp B.1.1).card 2)
        rw [← hpart, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        have s0 : ∑ B ∈ N0, Nat.choose (sA ∩ golaySupp B.1.1).card 2 = 0 :=
          Finset.sum_eq_zero fun B hB => by
            dsimp only [N0] at hB; rw [Finset.mem_filter] at hB; rw [hB.2, hc02]
        have s2 : ∑ B ∈ N2, Nat.choose (sA ∩ golaySupp B.1.1).card 2 = N2.card := by
          have : ∑ B ∈ N2, Nat.choose (sA ∩ golaySupp B.1.1).card 2 = ∑ _B ∈ N2, 1 :=
            Finset.sum_congr rfl fun B hB => by
              dsimp only [N2] at hB; rw [Finset.mem_filter] at hB; rw [hB.2, hc22]
          rw [this]; simp
        have s4 : ∑ B ∈ N4, Nat.choose (sA ∩ golaySupp B.1.1).card 2 = 6 * N4.card := by
          have : ∑ B ∈ N4, Nat.choose (sA ∩ golaySupp B.1.1).card 2 = ∑ _B ∈ N4, 6 :=
            Finset.sum_congr rfl fun B hB => by
              dsimp only [N4] at hB; rw [Finset.mem_filter] at hB; rw [hB.2, hc42]
          rw [this]; simp [mul_comm]
        change ∑ B ∈ N0, _ + (∑ B ∈ N2, _ + ∑ B ∈ N4, _) = _
        rw [s0, s2, s4]; omega
      have h2 : ∑ B ∈ O_other, Nat.choose (sA ∩ golaySupp B.1.1).card 2 = 2128 := by
        let P2 := Finset.powersetCard 2 sA
        have hLHS : ∑ B ∈ O_other, Nat.choose (sA ∩ golaySupp B.1.1).card 2 =
            ∑ B ∈ O_other, (P2.filter (fun T => T ⊆ golaySupp B.1.1)).card := by
          refine Finset.sum_congr rfl fun B _ => ?_
          have : P2.filter (fun T => T ⊆ golaySupp B.1.1) =
              Finset.powersetCard 2 (sA ∩ golaySupp B.1.1) := by
            ext T
            simp only [P2, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_inter_iff]
            exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
          rw [this, Finset.card_powersetCard]
        rw [hLHS]
        simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        rw [Finset.sum_comm]
        have hinner : ∀ T ∈ P2,
            ∑ B ∈ O_other, (if T ⊆ golaySupp B.1.1 then 1 else 0) = 76 := by
          intro T hT
          obtain ⟨hTsub, hT2⟩ := Finset.mem_powersetCard.mp hT
          have hall := card_golayOctads_containing T (by omega)
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hT2] at hall
          have hc1 : Nat.choose 6 3 = 20 := by decide
          have hc2 : Nat.choose 22 3 = 1540 := by decide
          rw [hc1, hc2] at hall
          have hadd := Finset.add_sum_erase Finset.univ
            (fun B : GolayOctad => if T ⊆ golaySupp B.1.1 then 1 else 0) (Finset.mem_univ A.1)
          have hA1 : (if T ⊆ golaySupp A.1.1.1 then (1 : ℕ) else 0) = 1 := by
            dsimp only [sA] at hTsub; simp [hTsub]
          have htot : ∑ B : GolayOctad, (if T ⊆ golaySupp B.1.1 then 1 else 0) = 77 := by
            rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]; omega
          change _ + ∑ B ∈ O_other, (if T ⊆ golaySupp B.1.1 then 1 else 0) = _ at hadd
          omega
        rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul,
          Finset.card_powersetCard, hsA]
        decide
      omega
    have heq_N0 : Finset.univ.filter (fun B : GolayOctad => Disjoint sA (golaySupp B.1.1)) = N0 := by
      ext B
      simp only [N0, O_other, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
        Finset.card_eq_zero, ← Finset.disjoint_iff_inter_eq_empty]
      constructor
      · intro hdisj
        exact ⟨⟨fun h => by subst h; have : sA = ∅ := disjoint_self.mp hdisj; simp [this] at hsA, trivial⟩, hdisj⟩
      · exact And.right
    rw [heq_N0]; omega
  have hcount_x0 : (Finset.univ.filter (fun B : GolayOctad =>
      x0 ∈ golaySupp B.1.1 ∧ Disjoint sA (golaySupp B.1.1))).card = 15 := by
    let Ox := Finset.univ.filter (fun B : GolayOctad => x0 ∈ golaySupp B.1.1)
    have hOx_card : Ox.card = 253 := by
      have h := card_golayOctads_containing {x0} (by simp)
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
      simp only [Finset.card_singleton] at h
      have hc1 : Nat.choose 7 4 = 35 := by decide
      have hc2 : Nat.choose 23 4 = 8855 := by decide
      rw [hc1, hc2] at h
      have heq : Ox = Finset.univ.filter (fun c : GolayOctad =>
          ({x0} : Finset (Fin 24)) ⊆ golaySupp c.1.1) := by ext c; simp [Ox]
      rw [heq]; omega
    have hA_not : ∀ B ∈ Ox, A.1 ≠ B := by
      intro B hB heq; subst heq; exact A.2 (Finset.mem_filter.mp hB).2
    let M0 := Ox.filter (fun B => (sA ∩ golaySupp B.1.1).card = 0)
    let M2 := Ox.filter (fun B => (sA ∩ golaySupp B.1.1).card = 2)
    let M4 := Ox.filter (fun B => (sA ∩ golaySupp B.1.1).card = 4)
    have hsum_card : M0.card + M2.card + M4.card = 253 := by
      have hpart := Finset.sum_card_fiberwise_eq_card_filter Ox ({0, 2, 4} : Finset ℕ)
        (fun B => (sA ∩ golaySupp B.1.1).card)
      have hfilt : Ox.filter (fun B => (sA ∩ golaySupp B.1.1).card ∈ ({0, 2, 4} : Finset ℕ)) = Ox :=
        Finset.filter_true_of_mem fun B hB => by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          exact golayOctad_inter_cases A.1 B (hA_not B hB)
      rw [hfilt, hOx_card, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_singleton] at hpart
      change M0.card + (M2.card + M4.card) = 253 at hpart
      omega
    have hM4 : M4.card = 70 := by
      have h1 : ∑ B ∈ Ox, Nat.choose (sA ∩ golaySupp B.1.1).card 4 = M4.card := by
        have hpt : ∀ B ∈ Ox, Nat.choose (sA ∩ golaySupp B.1.1).card 4 =
            if (sA ∩ golaySupp B.1.1).card = 4 then 1 else 0 := by
          intro B hB
          rcases golayOctad_inter_cases A.1 B (hA_not B hB) with h | h | h
          · change Nat.choose (golaySupp A.1.1.1 ∩ golaySupp B.1.1).card 4 = _; rw [h, hc04]; simp
          · change Nat.choose (golaySupp A.1.1.1 ∩ golaySupp B.1.1).card 4 = _; rw [h, hc24]; simp
          · change Nat.choose (golaySupp A.1.1.1 ∩ golaySupp B.1.1).card 4 = _; rw [h, hc44]; simp
        rw [Finset.sum_congr rfl hpt, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      have h2 : ∑ B ∈ Ox, Nat.choose (sA ∩ golaySupp B.1.1).card 4 = 70 := by
        let P4 := Finset.powersetCard 4 sA
        have hLHS : ∑ B ∈ Ox, Nat.choose (sA ∩ golaySupp B.1.1).card 4 =
            ∑ B ∈ Ox, (P4.filter (fun T => T ⊆ golaySupp B.1.1)).card := by
          refine Finset.sum_congr rfl fun B _ => ?_
          have : P4.filter (fun T => T ⊆ golaySupp B.1.1) =
              Finset.powersetCard 4 (sA ∩ golaySupp B.1.1) := by
            ext T
            simp only [P4, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_inter_iff]
            exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
          rw [this, Finset.card_powersetCard]
        rw [hLHS]
        simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        rw [Finset.sum_comm]
        have hinner : ∀ T ∈ P4, ∑ B ∈ Ox, (if T ⊆ golaySupp B.1.1 then 1 else 0) = 1 := by
          intro T hT
          rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
          obtain ⟨hTsub, hT4⟩ := Finset.mem_powersetCard.mp hT
          have hx0_not : x0 ∉ T := fun h => A.2 (hTsub h)
          have h5 : (insert x0 T).card = 5 := by rw [Finset.card_insert_of_notMem hx0_not, hT4]
          have hall := card_golayOctads_containing (insert x0 T) (by omega)
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype, h5] at hall
          simp only [Nat.sub_self, Nat.choose_zero_right, mul_one] at hall
          have heq : Ox.filter (fun B => T ⊆ golaySupp B.1.1) =
              Finset.univ.filter (fun B : GolayOctad => insert x0 T ⊆ golaySupp B.1.1) := by
            ext B; simp [Ox, Finset.insert_subset_iff]
          rw [heq, hall]
        rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_one,
          Finset.card_powersetCard, hsA]
        decide
      omega
    have hM2 : 6 * M4.card + M2.card = 588 := by
      have h1 : ∑ B ∈ Ox, Nat.choose (sA ∩ golaySupp B.1.1).card 2 = 6 * M4.card + M2.card := by
        have hpart := Finset.sum_fiberwise_of_maps_to (s := Ox) (t := ({0, 2, 4} : Finset ℕ))
          (g := fun B => (sA ∩ golaySupp B.1.1).card)
          (fun B hB => by
            simp only [Finset.mem_insert, Finset.mem_singleton]
            exact golayOctad_inter_cases A.1 B (hA_not B hB))
          (f := fun B => Nat.choose (sA ∩ golaySupp B.1.1).card 2)
        rw [← hpart, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        have s0 : ∑ B ∈ M0, Nat.choose (sA ∩ golaySupp B.1.1).card 2 = 0 :=
          Finset.sum_eq_zero fun B hB => by
            have h := (Finset.mem_filter.mp hB).2; rw [h, hc02]
        have s2 : ∑ B ∈ M2, Nat.choose (sA ∩ golaySupp B.1.1).card 2 = M2.card := by
          have : ∑ B ∈ M2, Nat.choose (sA ∩ golaySupp B.1.1).card 2 = ∑ _B ∈ M2, 1 :=
            Finset.sum_congr rfl fun B hB => by
              have h := (Finset.mem_filter.mp hB).2; rw [h, hc22]
          rw [this]; simp
        have s4 : ∑ B ∈ M4, Nat.choose (sA ∩ golaySupp B.1.1).card 2 = 6 * M4.card := by
          have : ∑ B ∈ M4, Nat.choose (sA ∩ golaySupp B.1.1).card 2 = ∑ _B ∈ M4, 6 :=
            Finset.sum_congr rfl fun B hB => by
              have h := (Finset.mem_filter.mp hB).2; rw [h, hc42]
          rw [this]; simp [mul_comm]
        change ∑ B ∈ M0, _ + (∑ B ∈ M2, _ + ∑ B ∈ M4, _) = _
        rw [s0, s2, s4]; omega
      have h2 : ∑ B ∈ Ox, Nat.choose (sA ∩ golaySupp B.1.1).card 2 = 588 := by
        let P2 := Finset.powersetCard 2 sA
        have hLHS : ∑ B ∈ Ox, Nat.choose (sA ∩ golaySupp B.1.1).card 2 =
            ∑ B ∈ Ox, (P2.filter (fun T => T ⊆ golaySupp B.1.1)).card := by
          refine Finset.sum_congr rfl fun B _ => ?_
          have : P2.filter (fun T => T ⊆ golaySupp B.1.1) =
              Finset.powersetCard 2 (sA ∩ golaySupp B.1.1) := by
            ext T
            simp only [P2, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_inter_iff]
            exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
          rw [this, Finset.card_powersetCard]
        rw [hLHS]
        simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        rw [Finset.sum_comm]
        have hinner : ∀ T ∈ P2, ∑ B ∈ Ox, (if T ⊆ golaySupp B.1.1 then 1 else 0) = 21 := by
          intro T hT
          rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
          obtain ⟨hTsub, hT2⟩ := Finset.mem_powersetCard.mp hT
          have hx0_not : x0 ∉ T := fun h => A.2 (hTsub h)
          have h3 : (insert x0 T).card = 3 := by rw [Finset.card_insert_of_notMem hx0_not, hT2]
          have hall := card_golayOctads_containing (insert x0 T) (by omega)
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype, h3] at hall
          have hc1 : Nat.choose 5 2 = 10 := by decide
          have hc2 : Nat.choose 21 2 = 210 := by decide
          rw [hc1, hc2] at hall
          have heq : Ox.filter (fun B => T ⊆ golaySupp B.1.1) =
              Finset.univ.filter (fun B : GolayOctad => insert x0 T ⊆ golaySupp B.1.1) := by
            ext B; simp [Ox, Finset.insert_subset_iff]
          rw [heq]; omega
        rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul,
          Finset.card_powersetCard, hsA]
        decide
      omega
    have heq_M0 : Finset.univ.filter (fun B : GolayOctad =>
        x0 ∈ golaySupp B.1.1 ∧ Disjoint sA (golaySupp B.1.1)) = M0 := by
      ext B
      simp [M0, Ox, Finset.card_eq_zero, ← Finset.disjoint_iff_inter_eq_empty]
    rw [heq_M0]; omega
  rw [ncard_neighborSet_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  have hnb : (w506Graph.neighborFinset A).card =
      (Finset.univ.filter (fun B : GolayOctad =>
        x0 ∉ golaySupp B.1.1 ∧ Disjoint sA (golaySupp B.1.1))).card := by
    refine Finset.card_bij (fun B _ => B.1) ?_ ?_ ?_
    · intro B hB
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, B.2, (w506Graph.mem_neighborFinset A B).mp hB⟩
    · intro B1 _ B2 _ h; exact Subtype.ext h
    · intro B hB
      obtain ⟨_, hnot, hdisj⟩ := Finset.mem_filter.mp hB
      exact ⟨⟨B, hnot⟩, (w506Graph.mem_neighborFinset A ⟨B, hnot⟩).mpr hdisj, rfl⟩
  rw [hnb]
  have hsplit := card_filter_add_card_filter_not'
    (Finset.univ.filter (fun B : GolayOctad => Disjoint sA (golaySupp B.1.1)))
    (fun B : GolayOctad => x0 ∈ golaySupp B.1.1)
  have hf1 : (Finset.univ.filter (fun B : GolayOctad => Disjoint sA (golaySupp B.1.1))).filter
      (fun B : GolayOctad => x0 ∈ golaySupp B.1.1) =
      Finset.univ.filter (fun B : GolayOctad => x0 ∈ golaySupp B.1.1 ∧ Disjoint sA (golaySupp B.1.1)) := by
    ext B; simp [and_comm]
  have hf2 : (Finset.univ.filter (fun B : GolayOctad => Disjoint sA (golaySupp B.1.1))).filter
      (fun B : GolayOctad => x0 ∉ golaySupp B.1.1) =
      Finset.univ.filter (fun B : GolayOctad => x0 ∉ golaySupp B.1.1 ∧ Disjoint sA (golaySupp B.1.1)) := by
    ext B; simp [and_comm]
  rw [hf1, hf2, hcount_all, hcount_x0] at hsplit
  omega

/-- Key walk-of-length-2 property of `W₅₀₆`: any two edges `(A, B)` and `(C, D)` have endpoints
`P ∈ {A, B}`, `Q ∈ {C, D}` sharing a common neighbor `E ∈ W₅₀₆`. -/
private lemma w506Graph_edges_common_neighbor {A B C D : W506Vert}
    (hAB : w506Graph.Adj A B) (hCD : w506Graph.Adj C D) :
    ∃ P ∈ ({A, B} : Set W506Vert), ∃ Q ∈ ({C, D} : Set W506Vert),
      ∃ E : W506Vert, w506Graph.Adj P E ∧ w506Graph.Adj E Q := by
  let x0 : Fin 24 := ⟨23, by omega⟩
  have hA8 : (golaySupp A.1.1.1).card = 8 := A.1.2
  have hB8 : (golaySupp B.1.1.1).card = 8 := B.1.2
  have hC8 : (golaySupp C.1.1.1).card = 8 := C.1.2
  have hD8 : (golaySupp D.1.1.1).card = 8 := D.1.2
  have hAB_card : (golaySupp A.1.1.1 ∪ golaySupp B.1.1.1).card = 16 := by
    rw [Finset.card_union_of_disjoint hAB, hA8, hB8]
  have hCD_card : (golaySupp C.1.1.1 ∪ golaySupp D.1.1.1).card = 16 := by
    rw [Finset.card_union_of_disjoint hCD, hC8, hD8]
  have hunion_le : ((golaySupp A.1.1.1 ∪ golaySupp B.1.1.1) ∪
      (golaySupp C.1.1.1 ∪ golaySupp D.1.1.1)).card ≤ 23 := by
    have hsub : (golaySupp A.1.1.1 ∪ golaySupp B.1.1.1) ∪ (golaySupp C.1.1.1 ∪ golaySupp D.1.1.1) ⊆
        Finset.univ.erase x0 := by
      intro z hz
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ _⟩
      rintro rfl
      simp only [Finset.mem_union] at hz
      rcases hz with (h | h) | (h | h)
      · exact A.2 h
      · exact B.2 h
      · exact C.2 h
      · exact D.2 h
    calc _ ≤ (Finset.univ.erase x0).card := Finset.card_le_card hsub
      _ = 23 := by simp [Finset.card_erase_of_mem]
  have hinter_ge : 9 ≤ ((golaySupp A.1.1.1 ∪ golaySupp B.1.1.1) ∩
      (golaySupp C.1.1.1 ∪ golaySupp D.1.1.1)).card := by
    have hcu := Finset.card_union_add_card_inter
      (golaySupp A.1.1.1 ∪ golaySupp B.1.1.1) (golaySupp C.1.1.1 ∪ golaySupp D.1.1.1)
    omega
  have hdecomp : ((golaySupp A.1.1.1 ∪ golaySupp B.1.1.1) ∩
      (golaySupp C.1.1.1 ∪ golaySupp D.1.1.1)).card =
      (golaySupp A.1.1.1 ∩ golaySupp C.1.1.1).card +
      (golaySupp A.1.1.1 ∩ golaySupp D.1.1.1).card +
      (golaySupp B.1.1.1 ∩ golaySupp C.1.1.1).card +
      (golaySupp B.1.1.1 ∩ golaySupp D.1.1.1).card := by
    have h1 : (golaySupp A.1.1.1 ∪ golaySupp B.1.1.1) ∩ (golaySupp C.1.1.1 ∪ golaySupp D.1.1.1) =
        (golaySupp A.1.1.1 ∩ (golaySupp C.1.1.1 ∪ golaySupp D.1.1.1)) ∪
        (golaySupp B.1.1.1 ∩ (golaySupp C.1.1.1 ∪ golaySupp D.1.1.1)) :=
      Finset.union_inter_distrib_right _ _ _
    have h2 : golaySupp A.1.1.1 ∩ (golaySupp C.1.1.1 ∪ golaySupp D.1.1.1) =
        (golaySupp A.1.1.1 ∩ golaySupp C.1.1.1) ∪ (golaySupp A.1.1.1 ∩ golaySupp D.1.1.1) :=
      Finset.inter_union_distrib_left _ _ _
    have h3 : golaySupp B.1.1.1 ∩ (golaySupp C.1.1.1 ∪ golaySupp D.1.1.1) =
        (golaySupp B.1.1.1 ∩ golaySupp C.1.1.1) ∪ (golaySupp B.1.1.1 ∩ golaySupp D.1.1.1) :=
      Finset.inter_union_distrib_left _ _ _
    have hd1 : Disjoint (golaySupp A.1.1.1 ∩ (golaySupp C.1.1.1 ∪ golaySupp D.1.1.1))
        (golaySupp B.1.1.1 ∩ (golaySupp C.1.1.1 ∪ golaySupp D.1.1.1)) :=
      Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hAB
    have hd2 : Disjoint (golaySupp A.1.1.1 ∩ golaySupp C.1.1.1)
        (golaySupp A.1.1.1 ∩ golaySupp D.1.1.1) :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hCD
    have hd3 : Disjoint (golaySupp B.1.1.1 ∩ golaySupp C.1.1.1)
        (golaySupp B.1.1.1 ∩ golaySupp D.1.1.1) :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hCD
    rw [h1, Finset.card_union_of_disjoint hd1, h2, h3,
      Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd3]
    ring
  have hex_pair : ∃ P ∈ ({A, B} : Set W506Vert), ∃ Q ∈ ({C, D} : Set W506Vert),
      3 ≤ (golaySupp P.1.1.1 ∩ golaySupp Q.1.1.1).card := by
    by_contra hall
    push Not at hall
    have hAC := hall A (by simp) C (by simp)
    have hAD := hall A (by simp) D (by simp)
    have hBC := hall B (by simp) C (by simp)
    have hBD := hall B (by simp) D (by simp)
    omega
  obtain ⟨P, hP, Q, hQ, hPQ_ge3⟩ := hex_pair
  refine ⟨P, hP, Q, hQ, ?_⟩
  by_cases hPQ_eq : P = Q
  · subst hPQ_eq
    have hdeg15 := w506Graph_deg P
    have hne : (w506Graph.neighborSet P).Nonempty :=
      Set.nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨E, hE⟩ := hne
    exact ⟨E, hE, hE.symm⟩
  · have hPQ4 : (golaySupp P.1.1.1 ∩ golaySupp Q.1.1.1).card = 4 := by
      have hne_oct : P.1 ≠ Q.1 := fun h => hPQ_eq (Subtype.ext h)
      rcases golayOctad_inter_cases P.1 Q.1 hne_oct with h | h | h <;> omega
    let T1 := golaySupp P.1.1.1 ∩ golaySupp Q.1.1.1
    have hT1_card : T1.card = 4 := hPQ4
    have hx0_not_T1 : x0 ∉ T1 := fun h => P.2 (Finset.mem_inter.mp h).1
    have h5 : (insert x0 T1).card = 5 := by rw [Finset.card_insert_of_notMem hx0_not_T1, hT1_card]
    obtain ⟨R, hRsub, _⟩ := golayOctad_unique_of_five (insert x0 T1) h5
    have hR_x0 : x0 ∈ golaySupp R.1.1 := hRsub (Finset.mem_insert_self _ _)
    have hT1_sub_R : T1 ⊆ golaySupp R.1.1 := (Finset.subset_insert x0 T1).trans hRsub
    have hRP_ne : R ≠ P.1 := fun h => P.2 (h ▸ hR_x0)
    have hRQ_ne : R ≠ Q.1 := fun h => Q.2 (h ▸ hR_x0)
    have hRP_inter : golaySupp P.1.1.1 ∩ golaySupp R.1.1 = T1 := by
      have hsub : T1 ⊆ golaySupp P.1.1.1 ∩ golaySupp R.1.1 :=
        Finset.subset_inter Finset.inter_subset_left hT1_sub_R
      have hle4 : (golaySupp P.1.1.1 ∩ golaySupp R.1.1).card ≤ 4 := by
        rcases golayOctad_inter_cases P.1 R hRP_ne.symm with h | h | h <;> omega
      exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    have hRQ_inter : golaySupp Q.1.1.1 ∩ golaySupp R.1.1 = T1 := by
      have hsub : T1 ⊆ golaySupp Q.1.1.1 ∩ golaySupp R.1.1 :=
        Finset.subset_inter Finset.inter_subset_right hT1_sub_R
      have hle4 : (golaySupp Q.1.1.1 ∩ golaySupp R.1.1).card ≤ 4 := by
        rcases golayOctad_inter_cases Q.1 R hRQ_ne.symm with h | h | h <;> omega
      exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    let eCode : Fin 24 → ZMod 2 := P.1.1.1 + Q.1.1.1 + R.1.1 + fun _ => 1
    have heCode_mem : eCode ∈ golayCode :=
      Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ P.1.1.2 Q.1.1.2) R.1.2)
        golayCode_one_mem
    have heCode_supp : golaySupp eCode = (golaySupp P.1.1.1 ∪ golaySupp Q.1.1.1 ∪ golaySupp R.1.1)ᶜ := by
      ext j
      simp only [golaySupp, eCode, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_compl, Finset.mem_union, Pi.add_apply]
      have hmemP : j ∈ golaySupp P.1.1.1 ↔ P.1.1.1 j ≠ 0 := by simp [golaySupp]
      have hmemQ : j ∈ golaySupp Q.1.1.1 ↔ Q.1.1.1 j ≠ 0 := by simp [golaySupp]
      have hmemR : j ∈ golaySupp R.1.1 ↔ R.1.1 j ≠ 0 := by simp [golaySupp]
      have hPR_Q : P.1.1.1 j ≠ 0 → R.1.1 j ≠ 0 → Q.1.1.1 j ≠ 0 := fun hp hr => by
        have h1 : j ∈ golaySupp P.1.1.1 ∩ golaySupp R.1.1 :=
          Finset.mem_inter.mpr ⟨hmemP.mpr hp, hmemR.mpr hr⟩
        rw [hRP_inter] at h1
        exact hmemQ.mp (Finset.mem_inter.mp h1).2
      have hQR_P : Q.1.1.1 j ≠ 0 → R.1.1 j ≠ 0 → P.1.1.1 j ≠ 0 := fun hq hr => by
        have h1 : j ∈ golaySupp Q.1.1.1 ∩ golaySupp R.1.1 :=
          Finset.mem_inter.mpr ⟨hmemQ.mpr hq, hmemR.mpr hr⟩
        rw [hRQ_inter] at h1
        exact hmemP.mp (Finset.mem_inter.mp h1).1
      have hPQ_R : P.1.1.1 j ≠ 0 → Q.1.1.1 j ≠ 0 → R.1.1 j ≠ 0 := fun hp hq => by
        have h1 : j ∈ T1 := Finset.mem_inter.mpr ⟨hmemP.mpr hp, hmemQ.mpr hq⟩
        exact hmemR.mp (hT1_sub_R h1)
      rcases zmod2_cases (P.1.1.1 j) with hp | hp <;>
        rcases zmod2_cases (Q.1.1.1 j) with hq | hq <;>
        rcases zmod2_cases (R.1.1 j) with hr | hr
      · simp [hp, hq, hr]
      · simp [hp, hq, hr, zmod2_one_add_one]
      · simp [hp, hq, hr, zmod2_one_add_one]
      · exfalso; exact hQR_P (by simp [hq]) (by simp [hr]) hp
      · simp [hp, hq, hr, zmod2_one_add_one]
      · exfalso; exact hPR_Q (by simp [hp]) (by simp [hr]) hq
      · exfalso; exact hPQ_R (by simp [hp]) (by simp [hq]) hr
      · simp [hp, hq, hr, zmod2_one_add_one]
    have heCode_wt : golayWt eCode = 8 := by
      have hP8 : (golaySupp P.1.1.1).card = 8 := P.1.2
      have hQ8 : (golaySupp Q.1.1.1).card = 8 := Q.1.2
      have hR8 : (golaySupp R.1.1).card = 8 := R.2
      have hPQ_union : (golaySupp P.1.1.1 ∪ golaySupp Q.1.1.1).card = 12 := by
        have hcu := Finset.card_union_add_card_inter (golaySupp P.1.1.1) (golaySupp Q.1.1.1)
        rw [hP8, hQ8, hPQ4] at hcu; omega
      have hPQR_inter : (golaySupp P.1.1.1 ∪ golaySupp Q.1.1.1) ∩ golaySupp R.1.1 = T1 := by
        rw [Finset.union_inter_distrib_right, hRP_inter, hRQ_inter, Finset.union_idempotent]
      have hPQR_union : (golaySupp P.1.1.1 ∪ golaySupp Q.1.1.1 ∪ golaySupp R.1.1).card = 16 := by
        have hcu := Finset.card_union_add_card_inter (golaySupp P.1.1.1 ∪ golaySupp Q.1.1.1) (golaySupp R.1.1)
        rw [hPQ_union, hR8, hPQR_inter, hT1_card] at hcu; omega
      dsimp only [golayWt]
      rw [heCode_supp, Finset.card_compl, Fintype.card_fin, hPQR_union]
    have heCode_x0 : x0 ∉ golaySupp eCode := by
      rw [heCode_supp, Finset.mem_compl, not_not]
      exact Finset.mem_union_right _ hR_x0
    let E : W506Vert := ⟨⟨⟨eCode, heCode_mem⟩, heCode_wt⟩, heCode_x0⟩
    refine ⟨E, ?_, ?_⟩
    · change Disjoint (golaySupp P.1.1.1) (golaySupp eCode)
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rw [heCode_supp, Finset.mem_compl] at hz2
      exact hz2 (Finset.mem_union_left _ (Finset.mem_union_left _ hz1))
    · change Disjoint (golaySupp eCode) (golaySupp Q.1.1.1)
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rw [heCode_supp, Finset.mem_compl] at hz1
      exact hz1 (Finset.mem_union_left _ (Finset.mem_union_right _ hz2))

/-! #### Product graph `P°_{q₁} × P°_{q₂} × W₅₀₆` -/

private def kmpGraph (F1 F2 : Type*) [Field F1] [Field F2] :
    SimpleGraph (Proj2 F1 × Proj2 F2 × W506Vert) where
  Adj u v := proj2Orth u.1 v.1 ∧ proj2Orth u.2.1 v.2.1 ∧ w506Graph.Adj u.2.2 v.2.2
  symm := ⟨fun _ _ ⟨h1, h2, h3⟩ => ⟨proj2Orth_symm h1, proj2Orth_symm h2, h3.symm⟩⟩
  loopless := ⟨fun u ⟨_, _, h3⟩ => w506Graph.loopless.irrefl u.2.2 h3⟩

private lemma kmpGraph_deg (F1 F2 : Type*) [Field F1] [Fintype F1] [DecidableEq F1]
    [Field F2] [Fintype F2] [DecidableEq F2]
    (u : Proj2 F1 × Proj2 F2 × W506Vert) :
    ((kmpGraph F1 F2).neighborSet u).ncard = (Fintype.card F1 + 1) * (Fintype.card F2 + 1) * 15 := by
  classical
  have : Finite (Submodule F1 (Fin 3 → F1)) := finite_submodule
  have : Finite (Submodule F2 (Fin 3 → F2)) := finite_submodule
  have : Fintype (Submodule F1 (Fin 3 → F1)) := Fintype.ofFinite _
  have : Fintype (Submodule F2 (Fin 3 → F2)) := Fintype.ofFinite _
  rw [ncard_neighborSet_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  let S1 := Finset.univ.filter (fun L : Proj2 F1 => proj2Orth u.1 L)
  let S2 := Finset.univ.filter (fun M : Proj2 F2 => proj2Orth u.2.1 M)
  let S3 := w506Graph.neighborFinset u.2.2
  have heq : (kmpGraph F1 F2).neighborFinset u = S1 ×ˢ (S2 ×ˢ S3) := by
    ext ⟨L, M, A⟩
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_product, S1, S2, S3,
      Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  have hS1 : S1.card = Fintype.card F1 + 1 := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]; exact proj2Orth_card u.1
  have hS2 : S2.card = Fintype.card F2 + 1 := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]; exact proj2Orth_card u.2.1
  have hS3 : S3.card = 15 := by
    have := w506Graph_deg u.2.2
    rwa [ncard_neighborSet_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree] at this
  rw [heq, Finset.card_product, Finset.card_product, hS1, hS2, hS3, mul_assoc]

private lemma kmpGraph_edges (F1 F2 : Type*) [Field F1] [Fintype F1] [DecidableEq F1]
    [Field F2] [Fintype F2] [DecidableEq F2] :
    (kmpGraph F1 F2).edgeSet.ncard =
      3795 * (Fintype.card F1 ^ 2 + Fintype.card F1 + 1) * (Fintype.card F1 + 1) *
        (Fintype.card F2 ^ 2 + Fintype.card F2 + 1) * (Fintype.card F2 + 1) := by
  classical
  have : Finite (Submodule F1 (Fin 3 → F1)) := finite_submodule
  have : Finite (Submodule F2 (Fin 3 → F2)) := finite_submodule
  have : Fintype (Submodule F1 (Fin 3 → F1)) := Fintype.ofFinite _
  have : Fintype (Submodule F2 (Fin 3 → F2)) := Fintype.ofFinite _
  rw [ncard_edgeSet_eq_card_edgeFinset]
  have hhand := (kmpGraph F1 F2).sum_degrees_eq_twice_card_edges
  have hdeg_eq : ∀ u, (kmpGraph F1 F2).degree u =
      (Fintype.card F1 + 1) * (Fintype.card F2 + 1) * 15 := fun u => by
    rw [← ncard_neighborSet_eq_degree]; exact kmpGraph_deg F1 F2 u
  have hcard1 : Fintype.card (Proj2 F1) = Fintype.card F1 ^ 2 + Fintype.card F1 + 1 := by
    rw [← Nat.card_eq_fintype_card]; exact card_proj2 F1
  have hcard2 : Fintype.card (Proj2 F2) = Fintype.card F2 ^ 2 + Fintype.card F2 + 1 := by
    rw [← Nat.card_eq_fintype_card]; exact card_proj2 F2
  have hcard3 : Fintype.card W506Vert = 506 := by
    rw [← Nat.card_eq_fintype_card]; exact card_w506Vert
  have hsum : ∑ u : Proj2 F1 × Proj2 F2 × W506Vert, (kmpGraph F1 F2).degree u =
      Fintype.card (Proj2 F1 × Proj2 F2 × W506Vert) *
        ((Fintype.card F1 + 1) * (Fintype.card F2 + 1) * 15) := by
    simp [hdeg_eq]
  rw [Fintype.card_prod, Fintype.card_prod, hcard1, hcard2, hcard3] at hsum
  have h2 : 2 * (kmpGraph F1 F2).edgeFinset.card =
      2 * (3795 * (Fintype.card F1 ^ 2 + Fintype.card F1 + 1) * (Fintype.card F1 + 1) *
        (Fintype.card F2 ^ 2 + Fintype.card F2 + 1) * (Fintype.card F2 + 1)) := by
    rw [← hhand, hsum]
    ring
  omega

private lemma kmpGraph_not_hasFarEdges (F1 F2 : Type*) [Field F1] [Field F2] :
    ¬ HasFarEdges (kmpGraph F1 F2) 3 := by
  rintro ⟨u, v, w, x, huv, hwx, hdist⟩
  obtain ⟨P, hP, Q, hQ, E, hPE, hEQ⟩ := w506Graph_edges_common_neighbor huv.2.2 hwx.2.2
  obtain ⟨p, hp_mem, hp_eq⟩ : ∃ p ∈ ({u, v} : Set _), p.2.2 = P := by
    rcases hP with rfl | rfl
    · exact ⟨u, by simp, rfl⟩
    · exact ⟨v, by simp, rfl⟩
  obtain ⟨q, hq_mem, hq_eq⟩ : ∃ q ∈ ({w, x} : Set _), q.2.2 = Q := by
    rcases hQ with rfl | rfl
    · exact ⟨w, by simp, rfl⟩
    · exact ⟨x, by simp, rfl⟩
  obtain ⟨L1, hL1a, hL1b⟩ := proj2Orth_exists_common p.1 q.1
  obtain ⟨L2, hL2a, hL2b⟩ := proj2Orth_exists_common p.2.1 q.2.1
  let mid : Proj2 F1 × Proj2 F2 × W506Vert := (L1, L2, E)
  have hadj1 : (kmpGraph F1 F2).Adj p mid := ⟨hL1a, hL2a, hp_eq ▸ hPE⟩
  have hadj2 : (kmpGraph F1 F2).Adj mid q := ⟨proj2Orth_symm hL1b, proj2Orth_symm hL2b, hq_eq ▸ hEQ⟩
  let W : (kmpGraph F1 F2).Walk p q := SimpleGraph.Walk.cons hadj1 (SimpleGraph.Walk.cons hadj2 .nil)
  have hed : (kmpGraph F1 F2).edist p q ≤ ((2 : ℕ) : ℕ∞) := by
    simpa [W] using (kmpGraph F1 F2).edist_le W
  have hge3 : ((3 : ℕ) : ℕ∞) ≤ (kmpGraph F1 F2).edist p q := hdist p hp_mem q hq_mem
  have hle : ((3 : ℕ) : ℕ∞) ≤ ((2 : ℕ) : ℕ∞) := hge3.trans hed
  exact absurd (ENat.natCast_le_natCast.mp hle) (by omega)

private lemma kmp_ratio_step {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 2) :
    (1 - 20 * η) * (1 + η) ^ 6 ≤ (1 - η) ^ 3 := by
  by_cases hbig : 1 / 20 ≤ η
  · have hneg : 1 - 20 * η ≤ 0 := by linarith
    have h1 : (1 - 20 * η) * (1 + η) ^ 6 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg (by positivity)
    have h2 : 0 ≤ (1 - η) ^ 3 := pow_nonneg (by linarith) 3
    linarith
  · push Not at hbig
    have h6 : (1 + η) ^ 6 ≤ 1 + 12 * η := by
      have hdiff : (1 + 12 * η) - (1 + η) ^ 6 =
          η * (6 - 15 * η - 20 * η ^ 2 - 15 * η ^ 3 - 6 * η ^ 4 - η ^ 5) := by ring
      have h2 : η ^ 2 ≤ η := by nlinarith
      have h3 : η ^ 3 ≤ η := by nlinarith
      have h4 : η ^ 4 ≤ η := by nlinarith
      have h5 : η ^ 5 ≤ η := by nlinarith
      have hinner : 0 ≤ 6 - 15 * η - 20 * η ^ 2 - 15 * η ^ 3 - 6 * η ^ 4 - η ^ 5 := by linarith
      have hprod : 0 ≤ η * (6 - 15 * η - 20 * η ^ 2 - 15 * η ^ 3 - 6 * η ^ 4 - η ^ 5) :=
        mul_nonneg hη0.le hinner
      linarith
    have h3 : 1 - 3 * η ≤ (1 - η) ^ 3 := by
      have hdiff : (1 - η) ^ 3 - (1 - 3 * η) = η ^ 2 * (3 - η) := by ring
      have hprod : 0 ≤ η ^ 2 * (3 - η) := mul_nonneg (sq_nonneg η) (by linarith)
      linarith
    have h1m : 0 ≤ 1 - 20 * η := by linarith
    calc (1 - 20 * η) * (1 + η) ^ 6
        ≤ (1 - 20 * η) * (1 + 12 * η) := mul_le_mul_of_nonneg_left h6 h1m
      _ ≤ 1 - 3 * η := by nlinarith [sq_nonneg η]
      _ ≤ (1 - η) ^ 3 := h3

end KMPLiminf

/--
Kumar, Mohar and Pragada [KMP26, Theorem 1.11] proved
$$\liminf_{d\to\infty}\frac{h_3(d)}{d^3}\geq \frac{253}{225}.$$
In particular the conjecture of [CCJK22] that $h_t(d)\leq (1+o(1))d^t$ is false for $t=3$.
-/
theorem erdos_934.variants.kmp_liminf :
    ∀ ε > (0 : ℝ), ∀ᶠ d : ℕ in atTop, (253 / 225 - ε) * (d : ℝ) ^ 3 ≤ (h 3 d : ℝ) := by
  intro ε hε
  let η : ℝ := min (1 / 2) ((225 / 253) * ε / 20)
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_le : η ≤ 1 / 2 := min_le_left _ _
  have hη_eps : 20 * η ≤ (225 / 253) * ε := by
    have := min_le_right (1 / 2 : ℝ) ((225 / 253) * ε / 20)
    linarith
  obtain ⟨M0, hM0⟩ := exists_nat_gt (1 / η)
  let M : ℕ := max M0 1
  have hM_pos : 1 ≤ M := le_max_right _ _
  have h2M_inv : 1 / (2 : ℝ) ^ M ≤ η := by
    have hM_le_pow : (M : ℝ) ≤ (2 : ℝ) ^ M := by
      exact_mod_cast (Nat.lt_two_pow_self (n := M)).le
    have h1 : 1 / η < (M : ℝ) := lt_of_lt_of_le hM0 (Nat.cast_le.mpr (le_max_left _ _))
    rw [div_le_iff₀ (by positivity)]
    have h2 := (div_lt_iff₀ hη_pos).mp h1
    nlinarith
  obtain ⟨X0, hX0⟩ := exists_pow_two_mul_pow_three M hη_pos
  obtain ⟨D0, hD0⟩ := exists_nat_gt (max 1 (X0 * 15 * (1 + η) ^ 2))
  rw [Filter.eventually_atTop]
  refine ⟨D0, fun d hd => ?_⟩
  have hd_R : max 1 (X0 * 15 * (1 + η) ^ 2) < (d : ℝ) := lt_of_lt_of_le hD0 (Nat.cast_le.mpr hd)
  have hd_pos : (0 : ℝ) < (d : ℝ) := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hd_R.le)
  let x : ℝ := (d : ℝ) / (15 * (1 + η) ^ 2)
  have hx_ge : X0 ≤ x := by
    rw [le_div_iff₀ (by positivity)]
    have := (le_max_right (1 : ℝ) _).trans hd_R.le
    linarith
  obtain ⟨a, b, haM, hbM, hlow_ab, hhi_ab⟩ := hX0 x hx_ge
  have ha_ne : a ≠ 0 := by omega
  have hb_ne : b ≠ 0 := by omega
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  classical
  have hF1_nat : Nat.card (GaloisField 2 a) = 2 ^ a := GaloisField.card 2 a ha_ne
  have hF2_nat : Nat.card (GaloisField 3 b) = 3 ^ b := GaloisField.card 3 b hb_ne
  have : Finite (GaloisField 2 a) := Nat.finite_of_card_ne_zero (by rw [hF1_nat]; positivity)
  have : Finite (GaloisField 3 b) := Nat.finite_of_card_ne_zero (by rw [hF2_nat]; positivity)
  have : Fintype (GaloisField 2 a) := Fintype.ofFinite _
  have : Fintype (GaloisField 3 b) := Fintype.ofFinite _
  have hF1 : Fintype.card (GaloisField 2 a) = 2 ^ a := by
    rw [← Nat.card_eq_fintype_card]; exact hF1_nat
  have hF2 : Fintype.card (GaloisField 3 b) = 3 ^ b := by
    rw [← Nat.card_eq_fintype_card]; exact hF2_nat
  let q1 : ℕ := 2 ^ a
  let q2 : ℕ := 3 ^ b
  have hq1_inv : 1 / (q1 : ℝ) ≤ η := by
    have hpow : (2 : ℝ) ^ M ≤ (q1 : ℝ) := by
      dsimp only [q1]; exact_mod_cast Nat.pow_le_pow_right (by omega) haM
    calc 1 / (q1 : ℝ) ≤ 1 / (2 : ℝ) ^ M := one_div_le_one_div_of_le (by positivity) hpow
      _ ≤ η := h2M_inv
  have hq2_inv : 1 / (q2 : ℝ) ≤ η := by
    have hpow : (2 : ℝ) ^ M ≤ (q2 : ℝ) := by
      dsimp only [q2]
      have h1 : 2 ^ M ≤ 3 ^ M := Nat.pow_le_pow_left (by omega) M
      have h2 : 3 ^ M ≤ 3 ^ b := Nat.pow_le_pow_right (by omega) hbM
      exact_mod_cast h1.trans h2
    calc 1 / (q2 : ℝ) ≤ 1 / (2 : ℝ) ^ M := one_div_le_one_div_of_le (by positivity) hpow
      _ ≤ η := h2M_inv
  have hq1_pos : (0 : ℝ) < (q1 : ℝ) := by dsimp only [q1]; positivity
  have hq2_pos : (0 : ℝ) < (q2 : ℝ) := by dsimp only [q2]; positivity
  have hdeg_le : (q1 + 1) * (q2 + 1) * 15 ≤ d := by
    suffices hR : ((q1 + 1 : ℕ) : ℝ) * ((q2 + 1 : ℕ) : ℝ) * 15 ≤ (d : ℝ) by
      exact_mod_cast hR
    have h1 : (q1 : ℝ) + 1 ≤ (q1 : ℝ) * (1 + η) := by
      have := (div_le_iff₀ hq1_pos).mp hq1_inv; linarith
    have h2 : (q2 : ℝ) + 1 ≤ (q2 : ℝ) * (1 + η) := by
      have := (div_le_iff₀ hq2_pos).mp hq2_inv; linarith
    have hmul : ((q1 : ℝ) + 1) * ((q2 : ℝ) + 1) ≤ ((q1 : ℝ) * (q2 : ℝ)) * (1 + η) ^ 2 := by
      calc ((q1 : ℝ) + 1) * ((q2 : ℝ) + 1)
          ≤ ((q1 : ℝ) * (1 + η)) * ((q2 : ℝ) * (1 + η)) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = ((q1 : ℝ) * (q2 : ℝ)) * (1 + η) ^ 2 := by ring
    have hprod_le : (q1 : ℝ) * (q2 : ℝ) ≤ x := by
      simpa [q1, q2] using hhi_ab
    have hx_mul : x * (15 * (1 + η) ^ 2) = (d : ℝ) :=
      div_mul_cancel₀ (d : ℝ) (by positivity)
    push_cast
    nlinarith [mul_nonneg (show 0 ≤ 15 * (1 + η) ^ 2 by positivity)
      (show 0 ≤ x - (q1 : ℝ) * (q2 : ℝ) by linarith)]
  have : Finite (Submodule (GaloisField 2 a) (Fin 3 → GaloisField 2 a)) := finite_submodule
  have : Finite (Submodule (GaloisField 3 b) (Fin 3 → GaloisField 3 b)) := finite_submodule
  have hlow_nat : (kmpGraph (GaloisField 2 a) (GaloisField 3 b)).edgeSet.ncard + 1 ≤ h 3 d := by
    refine le_h_of_graph_finite (kmpGraph (GaloisField 2 a) (GaloisField 3 b)) (t := 3) (d := d)
      (by omega) ?_ (kmpGraph_not_hasFarEdges (GaloisField 2 a) (GaloisField 3 b))
    intro u
    rw [kmpGraph_deg (GaloisField 2 a) (GaloisField 3 b) u, hF1, hF2]
    exact hdeg_le
  have hedge_ge : (3795 : ℝ) * ((q1 : ℝ) * (q2 : ℝ)) ^ 3 ≤ (h 3 d : ℝ) := by
    have h1 : 3795 * (q1 * q2) ^ 3 ≤ (kmpGraph (GaloisField 2 a) (GaloisField 3 b)).edgeSet.ncard := by
      rw [kmpGraph_edges (GaloisField 2 a) (GaloisField 3 b), hF1, hF2]
      have hq1_3 : q1 ^ 3 ≤ (q1 ^ 2 + q1 + 1) * (q1 + 1) := by nlinarith
      have hq2_3 : q2 ^ 3 ≤ (q2 ^ 2 + q2 + 1) * (q2 + 1) := by nlinarith
      calc 3795 * (q1 * q2) ^ 3 = 3795 * (q1 ^ 3 * q2 ^ 3) := by ring
        _ ≤ 3795 * (((q1 ^ 2 + q1 + 1) * (q1 + 1)) * ((q2 ^ 2 + q2 + 1) * (q2 + 1))) :=
            Nat.mul_le_mul_left 3795 (Nat.mul_le_mul hq1_3 hq2_3)
        _ = 3795 * (q1 ^ 2 + q1 + 1) * (q1 + 1) * (q2 ^ 2 + q2 + 1) * (q2 + 1) := by ring
    have h2 : 3795 * (q1 * q2) ^ 3 ≤ h 3 d := by omega
    exact_mod_cast h2
  have hratio_step : (1 - 20 * η) * (1 + η) ^ 6 ≤ (1 - η) ^ 3 := kmp_ratio_step hη_pos hη_le
  have hprod_ge : (1 - η) * x ≤ (q1 : ℝ) * (q2 : ℝ) := by
    simpa [q1, q2] using hlow_ab
  have hx_pos : 0 < x := div_pos hd_pos (by positivity)
  have hcube_ge : ((1 - η) * x) ^ 3 ≤ ((q1 : ℝ) * (q2 : ℝ)) ^ 3 :=
    pow_le_pow_left₀ (mul_nonneg (by linarith) hx_pos.le) hprod_ge 3
  have hx3 : x ^ 3 = (d : ℝ) ^ 3 / (3375 * (1 + η) ^ 6) := by
    dsimp only [x]
    rw [div_pow]
    ring
  have h3795 : (253 / 225 - ε) * (d : ℝ) ^ 3 ≤ 3795 * ((1 - η) * x) ^ 3 := by
    rw [mul_pow, hx3]
    have hcoeff : (253 / 225 - ε) * (1 + η) ^ 6 ≤ (253 / 225) * (1 - η) ^ 3 := by
      calc (253 / 225 - ε) * (1 + η) ^ 6
          ≤ ((253 / 225) * (1 - 20 * η)) * (1 + η) ^ 6 := by
            gcongr; linarith
        _ = (253 / 225) * ((1 - 20 * η) * (1 + η) ^ 6) := by ring
        _ ≤ (253 / 225) * (1 - η) ^ 3 := by gcongr
    have hpos6 : (0 : ℝ) < (1 + η) ^ 6 := by positivity
    have hdiv : 3795 * ((1 - η) ^ 3 * ((d : ℝ) ^ 3 / (3375 * (1 + η) ^ 6))) =
        ((253 / 225) * (1 - η) ^ 3 / (1 + η) ^ 6) * (d : ℝ) ^ 3 := by
      field_simp [hpos6.ne']
      ring
    rw [hdiv]
    have hd3 : (0 : ℝ) ≤ (d : ℝ) ^ 3 := pow_nonneg hd_pos.le 3
    have hle_c : 253 / 225 - ε ≤ (253 / 225) * (1 - η) ^ 3 / (1 + η) ^ 6 :=
      (le_div_iff₀ hpos6).mpr hcoeff
    exact mul_le_mul_of_nonneg_right hle_c hd3
  linarith [mul_le_mul_of_nonneg_left hcube_ge (show (0 : ℝ) ≤ 3795 by norm_num)]


/-! ### Part 5: `erdos_934.variants.lower_liminf` (Cames van Batenburg–Korsky 2026, Corollary 1.2)
and `erdos_934.variants.lower_large_t` (CCJK 2022, Proposition 5) -/

section LowerLiminf

/-! #### Odd-Even Transposition Sort (`m` steps sort any permutation of `Fin m`) -/

private def oeSwapIdx (m p : ℕ) (f : Fin m → ℕ) (j : Fin m) : Fin m :=
  if h1 : j.val % 2 = p % 2 ∧ j.val + 1 < m then
    if f ⟨j.val + 1, h1.2⟩ < f j then ⟨j.val + 1, h1.2⟩ else j
  else if h2 : j.val % 2 ≠ p % 2 ∧ 0 < j.val then
    if f j < f ⟨j.val - 1, by omega⟩ then ⟨j.val - 1, by omega⟩ else j
  else j

private lemma oeSwapIdx_left {m p : ℕ} (f : Fin m → ℕ) (j : Fin m)
    (h1 : j.val % 2 = p % 2 ∧ j.val + 1 < m) :
    oeSwapIdx m p f j = if f ⟨j.val + 1, h1.2⟩ < f j then ⟨j.val + 1, h1.2⟩ else j := by
  unfold oeSwapIdx; simp [h1]

private lemma oeSwapIdx_right {m p : ℕ} (f : Fin m → ℕ) (j : Fin m)
    (h2 : j.val % 2 ≠ p % 2 ∧ 0 < j.val) :
    oeSwapIdx m p f j = if f j < f ⟨j.val - 1, by omega⟩ then ⟨j.val - 1, by omega⟩ else j := by
  unfold oeSwapIdx; simp [h2]

private lemma oeSwapIdx_fixed {m p : ℕ} (f : Fin m → ℕ) (j : Fin m)
    (h1 : ¬ (j.val % 2 = p % 2 ∧ j.val + 1 < m))
    (h2 : ¬ (j.val % 2 ≠ p % 2 ∧ 0 < j.val)) :
    oeSwapIdx m p f j = j := by
  unfold oeSwapIdx; simp [h1, h2]

private lemma oeSwapIdx_involutive (m p : ℕ) (f : Fin m → ℕ) :
    Function.Involutive (oeSwapIdx m p f) := by
  intro j
  by_cases h1 : j.val % 2 = p % 2 ∧ j.val + 1 < m
  · rw [oeSwapIdx_left f j h1]
    by_cases hlt : f ⟨j.val + 1, h1.2⟩ < f j
    · simp only [hlt, ↓reduceIte]
      have h2' : (j.val + 1) % 2 ≠ p % 2 ∧ 0 < j.val + 1 := by omega
      rw [oeSwapIdx_right f ⟨j.val + 1, h1.2⟩ h2']
      have hsub : (⟨(⟨j.val + 1, h1.2⟩ : Fin m).val - 1, by dsimp; omega⟩ : Fin m) = j :=
        Fin.ext (by simp)
      rw [hsub]
      simp [hlt]
    · simp only [hlt, ↓reduceIte]
      rw [oeSwapIdx_left f j h1]
      simp [hlt]
  · by_cases h2 : j.val % 2 ≠ p % 2 ∧ 0 < j.val
    · rw [oeSwapIdx_right f j h2]
      by_cases hlt : f j < f ⟨j.val - 1, by omega⟩
      · simp only [hlt, ↓reduceIte]
        have h1' : (j.val - 1) % 2 = p % 2 ∧ j.val - 1 + 1 < m := by omega
        rw [oeSwapIdx_left f ⟨j.val - 1, by omega⟩ h1']
        have hadd : (⟨(⟨j.val - 1, by omega⟩ : Fin m).val + 1, h1'.2⟩ : Fin m) = j :=
          Fin.ext (by dsimp; omega)
        rw [hadd]
        simp [hlt]
      · simp only [hlt, ↓reduceIte]
        rw [oeSwapIdx_right f j h2]
        simp [hlt]
    · rw [oeSwapIdx_fixed f j h1 h2, oeSwapIdx_fixed f j h1 h2]

private def oeStepPerm (m p : ℕ) (f : Fin m → ℕ) : Equiv.Perm (Fin m) :=
  (oeSwapIdx_involutive m p f).toPerm

private def oeStep (m p : ℕ) (f : Fin m → ℕ) : Fin m → ℕ :=
  fun j => f (oeSwapIdx m p f j)

private lemma oeSwapIdx_lt_iff {m p : ℕ} (f : Fin m → ℕ) {r : ℕ} (hr : r % 2 = p % 2) (j : Fin m) :
    (oeSwapIdx m p f j).val < r ↔ j.val < r := by
  have hj := j.isLt
  unfold oeSwapIdx
  split_ifs <;> simp <;> omega

private lemma oeStep_thresh (m p c : ℕ) (f : Fin m → ℕ) :
    oeStep m p (fun j => if c ≤ f j then 1 else 0) = fun j => if c ≤ oeStep m p f j then 1 else 0 := by
  ext j
  unfold oeStep
  by_cases h1 : j.val % 2 = p % 2 ∧ j.val + 1 < m
  · rw [oeSwapIdx_left _ j h1, oeSwapIdx_left _ j h1]
    by_cases hlt : f ⟨j.val + 1, h1.2⟩ < f j <;> simp only [hlt, ↓reduceIte] <;> split_ifs <;> omega
  · by_cases h2 : j.val % 2 ≠ p % 2 ∧ 0 < j.val
    · rw [oeSwapIdx_right _ j h2, oeSwapIdx_right _ j h2]
      by_cases hlt : f j < f ⟨j.val - 1, by omega⟩ <;> simp only [hlt, ↓reduceIte] <;> split_ifs <;> omega
    · rw [oeSwapIdx_fixed _ j h1 h2, oeSwapIdx_fixed _ j h1 h2]

private def oeIter (m : ℕ) : ℕ → (Fin m → ℕ) → (Fin m → ℕ)
  | 0, f => f
  | s + 1, f => oeStep m s (oeIter m s f)

private lemma oeIter_thresh (m s c : ℕ) (f : Fin m → ℕ) :
    oeIter m s (fun j => if c ≤ f j then 1 else 0) =
      fun j => if c ≤ oeIter m s f j then 1 else 0 := by
  induction s with
  | zero => rfl
  | succ s ih => rw [oeIter, ih, oeStep_thresh]; rfl

private def oePrefixSum (m : ℕ) (b : Fin m → ℕ) (r : ℕ) : ℕ :=
  ∑ j : Fin m, if j.val < r then b j else 0

private lemma oePrefixSum_zero (m : ℕ) (b : Fin m → ℕ) : oePrefixSum m b 0 = 0 := by
  simp [oePrefixSum]

private lemma oePrefixSum_succ {m : ℕ} (b : Fin m → ℕ) {r : ℕ} (hr : r < m) :
    oePrefixSum m b (r + 1) = oePrefixSum m b r + b ⟨r, hr⟩ := by
  have hpt : ∀ j : Fin m, (if j.val < r + 1 then b j else 0) =
      (if j.val < r then b j else 0) + (if j = ⟨r, hr⟩ then b j else 0) := by
    intro j
    by_cases hj : j = ⟨r, hr⟩
    · subst hj; simp
    · have hne : j.val ≠ r := fun hv => hj (Fin.ext hv)
      split_ifs <;> omega
  unfold oePrefixSum
  simp_rw [hpt]
  rw [Finset.sum_add_distrib]
  simp

private lemma oePrefixSum_le_self {m : ℕ} (b : Fin m → ℕ) (hb : ∀ j, b j = 0 ∨ b j = 1) (r : ℕ) :
    oePrefixSum m b r ≤ r := by
  induction r with
  | zero => simp [oePrefixSum]
  | succ r ih =>
    by_cases hr : r < m
    · rw [oePrefixSum_succ b hr]
      rcases hb ⟨r, hr⟩ with h | h <;> omega
    · have heq : oePrefixSum m b (r + 1) = oePrefixSum m b r := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have := j.isLt
        split_ifs <;> omega
      omega

private lemma oePrefixSum_le_total {m : ℕ} (b : Fin m → ℕ) (r : ℕ) :
    oePrefixSum m b r ≤ oePrefixSum m b m := by
  refine Finset.sum_le_sum fun j _ => ?_
  have := j.isLt
  split_ifs <;> omega

private lemma oePrefixSum_step_eq {m p r : ℕ} (b : Fin m → ℕ) (hr : r % 2 = p % 2 ∨ r = m) :
    oePrefixSum m (oeStep m p b) r = oePrefixSum m b r := by
  unfold oePrefixSum oeStep
  have h1 : ∀ j : Fin m, (if j.val < r then b (oeSwapIdx m p b j) else 0) =
      if (oeStepPerm m p b j).val < r then b (oeStepPerm m p b j) else 0 := by
    intro j
    rcases hr with hpar | hrm
    · have hiff := oeSwapIdx_lt_iff b hpar j
      change (if j.val < r then b (oeSwapIdx m p b j) else 0) =
        if (oeSwapIdx m p b j).val < r then b (oeSwapIdx m p b j) else 0
      simp only [hiff]
    · rw [hrm]
      have hlt1 : j.val < m := j.isLt
      have hlt2 : (oeStepPerm m p b j).val < m := (oeStepPerm m p b j).isLt
      simp only [hlt1, hlt2, ↓reduceIte]
      rfl
  simp_rw [h1]
  exact Fintype.sum_equiv (oeStepPerm m p b) _ _ (fun _ => rfl)

private lemma oePrefixSum_step_avg {m p r : ℕ} (b : Fin m → ℕ) (hb : ∀ j, b j = 0 ∨ b j = 1)
    (hr0 : 0 < r) (hrm : r < m) (hpar : r % 2 ≠ p % 2) :
    oePrefixSum m (oeStep m p b) r = (oePrefixSum m b (r - 1) + oePrefixSum m b (r + 1)) / 2 := by
  have hr1_lt : r - 1 < m := by omega
  have hr_eq : r - 1 + 1 = r := by omega
  have hstep1 : oePrefixSum m (oeStep m p b) r =
      oePrefixSum m (oeStep m p b) (r - 1) + oeStep m p b ⟨r - 1, hr1_lt⟩ := by
    simpa [hr_eq] using oePrefixSum_succ (oeStep m p b) hr1_lt
  have hpar1 : (r - 1) % 2 = p % 2 := by omega
  rw [hstep1, oePrefixSum_step_eq b (Or.inl hpar1)]
  have hval : oeStep m p b ⟨r - 1, hr1_lt⟩ =
      if b ⟨r, hrm⟩ < b ⟨r - 1, hr1_lt⟩ then b ⟨r, hrm⟩ else b ⟨r - 1, hr1_lt⟩ := by
    have h1 : (⟨r - 1, hr1_lt⟩ : Fin m).val % 2 = p % 2 ∧ (⟨r - 1, hr1_lt⟩ : Fin m).val + 1 < m :=
      ⟨hpar1, by dsimp; omega⟩
    unfold oeStep
    rw [oeSwapIdx_left b ⟨r - 1, hr1_lt⟩ h1]
    have hfin : (⟨(⟨r - 1, hr1_lt⟩ : Fin m).val + 1, h1.2⟩ : Fin m) = ⟨r, hrm⟩ := Fin.ext hr_eq
    rw [hfin]
    split_ifs <;> rfl
  have hsum_r1 : oePrefixSum m b (r + 1) =
      oePrefixSum m b (r - 1) + b ⟨r - 1, hr1_lt⟩ + b ⟨r, hrm⟩ := by
    rw [oePrefixSum_succ b hrm]
    have hs := oePrefixSum_succ b hr1_lt
    rw [hr_eq] at hs
    omega
  rw [hval, hsum_r1]
  rcases hb ⟨r - 1, hr1_lt⟩ with h1 | h1 <;> rcases hb ⟨r, hrm⟩ with h2 | h2 <;>
    simp [h1, h2] <;> omega

private def oeBound (m k r s : ℕ) : ℕ :=
  min r (min k (max (r + k - m) ((r + k + (1 - k % 2) - s) / 2)))

private lemma oeIter_binary {m : ℕ} (s : ℕ) (b : Fin m → ℕ) (hb : ∀ j, b j = 0 ∨ b j = 1) :
    ∀ j, oeIter m s b j = 0 ∨ oeIter m s b j = 1 := by
  induction s with
  | zero => exact hb
  | succ s ih => intro j; exact ih (oeSwapIdx m s (oeIter m s b) j)

private lemma oeIter_total {m : ℕ} (s : ℕ) (b : Fin m → ℕ) :
    oePrefixSum m (oeIter m s b) m = oePrefixSum m b m := by
  induction s with
  | zero => rfl
  | succ s ih => rw [oeIter, oePrefixSum_step_eq _ (Or.inr rfl), ih]

private lemma oeIter_prefix_le_bound {m : ℕ} (b : Fin m → ℕ) (hb : ∀ j, b j = 0 ∨ b j = 1)
    (s : ℕ) : ∀ r ≤ m, oePrefixSum m (oeIter m s b) r ≤ oeBound m (oePrefixSum m b m) r s := by
  set k := oePrefixSum m b m
  induction s with
  | zero =>
    intro r _
    have h1 := oePrefixSum_le_self b hb r
    have h2 := oePrefixSum_le_total b r
    dsimp only [oeIter, oeBound]
    omega
  | succ s ih =>
    intro r hr
    by_cases h0 : r = 0
    · subst h0; simp [oePrefixSum_zero, oeBound]
    by_cases hm : r = m
    · rw [hm, oeIter_total (s + 1) b]
      have hk_le : k ≤ m := oePrefixSum_le_self b hb m
      dsimp only [oeBound]
      omega
    by_cases hpar : r % 2 = s % 2
    · rw [oeIter, oePrefixSum_step_eq _ (Or.inl hpar)]
      have hprev := ih r hr
      dsimp only [oeBound] at hprev ⊢
      omega
    · rw [oeIter, oePrefixSum_step_avg (oeIter m s b) (oeIter_binary s b hb)
        (by omega) (by omega) hpar]
      have hlo := ih (r - 1) (by omega)
      have hhi := ih (r + 1) (by omega)
      dsimp only [oeBound] at hlo hhi ⊢
      have hlo1 : oePrefixSum m (oeIter m s b) (r - 1) ≤ r - 1 := (le_min_iff.mp hlo).1
      have hhi1 : oePrefixSum m (oeIter m s b) (r + 1) ≤ r + 1 := (le_min_iff.mp hhi).1
      have hlo2 : oePrefixSum m (oeIter m s b) (r - 1) ≤ k := (le_min_iff.mp (le_min_iff.mp hlo).2).1
      have hhi2 : oePrefixSum m (oeIter m s b) (r + 1) ≤ k := (le_min_iff.mp (le_min_iff.mp hhi).2).1
      have hlo3 : oePrefixSum m (oeIter m s b) (r - 1) ≤
          max (r - 1 + k - m) ((r - 1 + k + (1 - k % 2) - s) / 2) :=
        (le_min_iff.mp (le_min_iff.mp hlo).2).2
      have hhi3 : oePrefixSum m (oeIter m s b) (r + 1) ≤
          max (r + 1 + k - m) ((r + 1 + k + (1 - k % 2) - s) / 2) :=
        (le_min_iff.mp (le_min_iff.mp hhi).2).2
      refine le_min (by omega) (le_min (by omega) ?_)
      omega

private lemma oeIter_binary_sorted {m : ℕ} (b : Fin m → ℕ) (hb : ∀ j, b j = 0 ∨ b j = 1) :
    Monotone (oeIter m m b) := by
  set k := oePrefixSum m b m
  have hk_le : k ≤ m := oePrefixSum_le_self b hb m
  have hzero : oePrefixSum m (oeIter m m b) (m - k) = 0 := by
    have hbd := oeIter_prefix_le_bound b hb m (m - k) (by omega)
    dsimp only [oeBound] at hbd
    omega
  have hlo : ∀ j : Fin m, j.val < m - k → oeIter m m b j = 0 := by
    intro j hj
    have hle : (if j.val < m - k then oeIter m m b j else 0) ≤
        ∑ x : Fin m, if x.val < m - k then oeIter m m b x else 0 :=
      Finset.single_le_sum (f := fun x : Fin m => if x.val < m - k then oeIter m m b x else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    simp only [hj, ↓reduceIte] at hle
    change oeIter m m b j ≤ oePrefixSum m (oeIter m m b) (m - k) at hle
    omega
  have hhi : ∀ j : Fin m, m - k ≤ j.val → oeIter m m b j = 1 := by
    by_contra hnot
    push Not at hnot
    obtain ⟨j0, hj0_ge, hj0_ne⟩ := hnot
    have hj0_zero : oeIter m m b j0 = 0 := by
      rcases oeIter_binary m b hb j0 with h | h
      · exact h
      · exact absurd h hj0_ne
    let S := Finset.univ.filter (fun j : Fin m => m - k ≤ j.val)
    have hS_card : S.card = k := by
      have heq : S.card = (Finset.univ.filter (fun j : Fin m => ¬ (j.val < m - k))).card := by
        congr 1; ext j; simp [S, not_lt]
      have hlt_card : (Finset.univ.filter (fun j : Fin m => j.val < m - k)).card = m - k := by
        calc (Finset.univ.filter (fun j : Fin m => j.val < m - k)).card
            = (Finset.univ : Finset (Fin (m - k))).card :=
              Finset.card_bij (fun j hj => (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin (m - k)))
                (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; exact this))
                (fun x _ => ⟨⟨x.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.isLt⟩,
                  Fin.ext rfl⟩)
          _ = m - k := by simp
      have htot := card_filter_add_card_filter_not' (Finset.univ : Finset (Fin m))
        (fun j : Fin m => j.val < m - k)
      simp only [Finset.card_univ, Fintype.card_fin] at htot
      omega
    have hsum_k : ∑ j ∈ S, oeIter m m b j = k := by
      have htot : ∑ j : Fin m, oeIter m m b j = k := by
        have h1 := oeIter_total m b
        have h2 : oePrefixSum m (oeIter m m b) m = ∑ j : Fin m, oeIter m m b j := by
          simp [oePrefixSum]
        rw [← h2, h1]
      rw [← htot]
      refine Finset.sum_subset (Finset.subset_univ S) ?_
      intro j _ hjnot
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hjnot
      exact hlo j hjnot
    have hj0_mem : j0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0_ge⟩
    have hsum_lt : ∑ j ∈ S, oeIter m m b j ≤ (S.erase j0).card := by
      rw [← Finset.add_sum_erase S _ hj0_mem, hj0_zero, zero_add]
      calc ∑ j ∈ S.erase j0, oeIter m m b j ≤ ∑ _j ∈ S.erase j0, 1 :=
            Finset.sum_le_sum fun j _ => by rcases oeIter_binary m b hb j with h | h <;> omega
        _ = (S.erase j0).card := by simp
    rw [Finset.card_erase_of_mem hj0_mem, hS_card] at hsum_lt
    have hk_pos : 1 ≤ k := by have := j0.isLt; omega
    omega
  intro j1 j2 h12
  by_cases h1 : j1.val < m - k
  · rw [hlo j1 h1]; exact Nat.zero_le _
  · rw [hhi j1 (by omega), hhi j2 (by omega)]

private lemma oeIter_monotone {m : ℕ} (f : Fin m → ℕ) : Monotone (oeIter m m f) := by
  intro j1 j2 h12
  by_contra hlt
  push Not at hlt
  set c := oeIter m m f j1
  have hmono := oeIter_binary_sorted (fun j => if c ≤ f j then 1 else 0)
    (fun j => by split_ifs <;> simp) h12
  rw [oeIter_thresh] at hmono
  simp only [c, le_refl, ↓reduceIte] at hmono
  split_ifs at hmono with hc <;> omega

private def oePermSeq (m : ℕ) : ℕ → Equiv.Perm (Fin m) → Equiv.Perm (Fin m)
  | 0, τ => τ
  | s + 1, τ =>
    let τs := oePermSeq m s τ
    (oeStepPerm m s (fun x => (τs x).val)).trans τs

private lemma oePermSeq_val (m : ℕ) (s : ℕ) (τ : Equiv.Perm (Fin m)) (j : Fin m) :
    (oePermSeq m s τ j).val = oeIter m s (fun x => (τ x).val) j := by
  induction s generalizing j with
  | zero => rfl
  | succ s ih =>
    simp only [oePermSeq, oeIter, Equiv.trans_apply, oeStep]
    have hfun : (fun x : Fin m => (oePermSeq m s τ x).val) =
        oeIter m s (fun x => (τ x).val) := funext ih
    rw [hfun]
    exact ih (oeStepPerm m s (oeIter m s (fun x => (τ x).val)) j)

private lemma oePermSeq_end (m : ℕ) (τ : Equiv.Perm (Fin m)) : oePermSeq m m τ = 1 := by
  let e := oePermSeq m m τ
  have hmono : Monotone (fun j : Fin m => (e j).val) := by
    have hfun : (fun j : Fin m => (e j).val) = oeIter m m (fun x => (τ x).val) :=
      funext (oePermSeq_val m m τ)
    rw [hfun]
    exact oeIter_monotone _
  have hstrict : ∀ a b : Fin m, a.val < b.val → (e a).val < (e b).val := by
    intro a b hab
    have hle : (e a).val ≤ (e b).val := hmono (le_of_lt hab)
    have hne : (e a).val ≠ (e b).val := fun h =>
      (ne_of_lt hab) (congrArg Fin.val (e.injective (Fin.ext h)))
    omega
  have hid_le : ∀ n : ℕ, ∀ h : n < m, n ≤ (e ⟨n, h⟩).val := by
    intro n
    induction n with
    | zero => intro _; exact Nat.zero_le _
    | succ n ih =>
      intro h
      have hprev := ih (by omega)
      have hlt := hstrict ⟨n, by omega⟩ ⟨n + 1, h⟩ (by simp)
      omega
  have hsum : ∑ j : Fin m, (e j).val = ∑ j : Fin m, j.val :=
    Fintype.sum_equiv e _ _ (fun _ => rfl)
  ext j0
  simp only [Equiv.Perm.one_apply]
  have hge : j0.val ≤ (e j0).val := hid_le j0.val j0.isLt
  have hrest : ∑ j ∈ Finset.univ.erase j0, j.val ≤ ∑ j ∈ Finset.univ.erase j0, (e j).val :=
    Finset.sum_le_sum fun j _ => hid_le j.val j.isLt
  have h1 := Finset.add_sum_erase Finset.univ (fun j : Fin m => (e j).val) (Finset.mem_univ j0)
  have h2 := Finset.add_sum_erase Finset.univ (fun j : Fin m => j.val) (Finset.mem_univ j0)
  change (e j0).val = j0.val
  omega

/-! #### Complete Flags, Bruhat Basis Lemma, and Subspace Counting -/

private lemma finrank_congr_submodule {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {A B : Submodule F V} (h : A = B) : Module.finrank F A = Module.finrank F B := by
  subst h; rfl

private structure CompleteFlag (F : Type*) [Field F] (m : ℕ) where
  sub : Fin (m + 1) → Submodule F (Fin m → F)
  mono : Monotone sub
  rank : ∀ i : Fin (m + 1), Module.finrank F (sub i) = i.val

private lemma flagOfPerm_finrank {F : Type*} [Field F] {m : ℕ}
    {v : Fin m → (Fin m → F)} (hv : LinearIndependent F v) (τ : Equiv.Perm (Fin m))
    (r : Fin (m + 1)) :
    Module.finrank F (Submodule.span F {w | ∃ j : Fin m, j.val < r.val ∧ w = v (τ j)}) = r.val := by
  let idx := {j : Fin m // j.val < r.val}
  have hset : {w : Fin m → F | ∃ j : Fin m, j.val < r.val ∧ w = v (τ j)} =
      Set.range (fun x : idx => v (τ x.1)) := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_range, idx]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j, hj⟩, rfl⟩
    · rintro ⟨⟨j, hj⟩, rfl⟩; exact ⟨j, hj, rfl⟩
  rw [hset]
  have hli : LinearIndependent F (fun x : idx => v (τ x.1)) :=
    hv.comp (fun x : idx => τ x.1) (τ.injective.comp Subtype.val_injective)
  rw [finrank_span_eq_card hli]
  have hcard : Fintype.card idx = r.val := by
    refine Fintype.card_congr ?_ |>.trans (Fintype.card_fin r.val)
    exact
      { toFun := fun x => ⟨x.1.val, x.2⟩
        invFun := fun y => ⟨⟨y.val, by have := r.isLt; omega⟩, y.isLt⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  exact hcard

private def flagOfPerm {F : Type*} [Field F] {m : ℕ}
    {v : Fin m → (Fin m → F)} (hv : LinearIndependent F v) (τ : Equiv.Perm (Fin m)) :
    CompleteFlag F m where
  sub r := Submodule.span F {w | ∃ j : Fin m, j.val < r.val ∧ w = v (τ j)}
  mono _r1 _r2 h12 := Submodule.span_mono fun _ ⟨j, hj, hw⟩ =>
    ⟨j, lt_of_lt_of_le hj h12, hw⟩
  rank r := flagOfPerm_finrank hv τ r

private lemma bruhat_basis {F : Type*} [Field F] {m : ℕ} (ℱ 𝒢 : CompleteFlag F m) :
    ∃ (v : Fin m → (Fin m → F)) (τ : Equiv.Perm (Fin m)),
      LinearIndependent F v ∧
      (∀ r : Fin (m + 1), ℱ.sub r = Submodule.span F {w | ∃ j : Fin m, j.val < r.val ∧ w = v j}) ∧
      (∀ r : Fin (m + 1), 𝒢.sub r = Submodule.span F {w | ∃ j : Fin m, j.val < r.val ∧ w = v (τ j)}) := by
  classical
  have hG_top : 𝒢.sub (Fin.last m) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [𝒢.rank, Fin.val_last, Module.finrank_fin_fun])
  have hne : ∀ i : Fin m,
      (Finset.univ.filter (fun r : Fin m => ¬ (ℱ.sub i.succ ⊓ 𝒢.sub r.succ ≤ ℱ.sub i.castSucc))).Nonempty := by
    intro i
    refine ⟨⟨m - 1, by have := i.isLt; omega⟩, ?_⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hlast : (⟨m - 1, by have := i.isLt; omega⟩ : Fin m).succ = Fin.last m :=
      Fin.ext (by have := i.isLt; simp; omega)
    rw [hlast, hG_top, inf_top_eq]
    intro hle
    have hrank := Submodule.finrank_mono hle
    rw [ℱ.rank, ℱ.rank] at hrank
    simp at hrank
  let π_fun : Fin m → Fin m := fun i =>
    (Finset.univ.filter (fun r : Fin m => ¬ (ℱ.sub i.succ ⊓ 𝒢.sub r.succ ≤ ℱ.sub i.castSucc))).min' (hne i)
  have hπ_not_le : ∀ i : Fin m, ¬ (ℱ.sub i.succ ⊓ 𝒢.sub (π_fun i).succ ≤ ℱ.sub i.castSucc) := fun i =>
    (Finset.mem_filter.mp (Finset.min'_mem _ (hne i))).2
  have hπ_prev_le : ∀ i : Fin m, ℱ.sub i.succ ⊓ 𝒢.sub (π_fun i).castSucc ≤ ℱ.sub i.castSucc := by
    intro i
    by_cases h0 : (π_fun i).val = 0
    · have hbot : 𝒢.sub (π_fun i).castSucc = ⊥ := by
        rw [← Submodule.finrank_eq_zero, 𝒢.rank]
        simpa using h0
      rw [hbot, inf_bot_eq]
      exact bot_le
    · let r' : Fin m := ⟨(π_fun i).val - 1, by have := (π_fun i).isLt; omega⟩
      have hr'_lt : r' < π_fun i := by simp [Fin.lt_def, r']; omega
      have hr'_not : r' ∉ Finset.univ.filter (fun r : Fin m =>
          ¬ (ℱ.sub i.succ ⊓ 𝒢.sub r.succ ≤ ℱ.sub i.castSucc)) := fun hmem =>
        not_le_of_gt hr'_lt (Finset.min'_le _ _ hmem)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hr'_not
      have hsucc : r'.succ = (π_fun i).castSucc := Fin.ext (by simp [r']; omega)
      rwa [hsucc] at hr'_not
  have hex_v : ∀ i : Fin m, ∃ x : Fin m → F,
      x ∈ ℱ.sub i.succ ∧ x ∈ 𝒢.sub (π_fun i).succ ∧ x ∉ ℱ.sub i.castSucc := by
    intro i
    have hnot := hπ_not_le i
    rw [IsConcreteLE.le_iff] at hnot
    push Not at hnot
    obtain ⟨x, hx_inf, hx_not⟩ := hnot
    exact ⟨x, hx_inf.1, hx_inf.2, hx_not⟩
  choose v hvF hvG hvNotF using hex_v
  have hvNotG : ∀ i : Fin m, v i ∉ 𝒢.sub (π_fun i).castSucc := fun i hmem =>
    hvNotF i (hπ_prev_le i ⟨hvF i, hmem⟩)
  have hπ_lt_ne : ∀ i j : Fin m, i < j → π_fun i ≠ π_fun j := by
    intro i j hlt hij
    set r := π_fun i
    have hGr_eq : 𝒢.sub r.succ = 𝒢.sub r.castSucc ⊔ Submodule.span F {v i} := by
      have hle : 𝒢.sub r.castSucc ⊔ Submodule.span F {v i} ≤ 𝒢.sub r.succ :=
        sup_le (𝒢.mono (Fin.castSucc_le_succ r)) (Submodule.span_singleton_le_iff_mem _ _ |>.mpr (hvG i))
      have hlt_sub : 𝒢.sub r.castSucc < 𝒢.sub r.castSucc ⊔ Submodule.span F {v i} := by
        refine lt_of_le_of_ne le_sup_left ?_
        intro heq
        apply hvNotG i
        rw [heq]
        exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
      have hr1 : Module.finrank F ↥(𝒢.sub r.castSucc) <
          Module.finrank F ↥(𝒢.sub r.castSucc ⊔ Submodule.span F {v i}) :=
        Submodule.finrank_lt_finrank_of_lt hlt_sub
      have hr2 : Module.finrank F ↥(𝒢.sub r.castSucc ⊔ Submodule.span F {v i}) ≤
          Module.finrank F ↥(𝒢.sub r.succ) := Submodule.finrank_mono hle
      rw [𝒢.rank] at hr1 hr2
      have hfr : Module.finrank F ↥(𝒢.sub r.castSucc ⊔ Submodule.span F {v i}) =
          Module.finrank F ↥(𝒢.sub r.succ) := by rw [𝒢.rank]; simp at hr1 hr2 ⊢; omega
      exact (Submodule.eq_of_le_of_finrank_eq hle hfr).symm
    have hvj_in : v j ∈ 𝒢.sub r.castSucc ⊔ Submodule.span F {v i} := by
      rw [← hGr_eq]; simpa [r, hij] using hvG j
    rw [Submodule.mem_sup] at hvj_in
    obtain ⟨g, hg, z, hz, hgz⟩ := hvj_in
    rw [Submodule.mem_span_singleton] at hz
    obtain ⟨c, rfl⟩ := hz
    have hvi_in_Fj : v i ∈ ℱ.sub j.castSucc :=
      ℱ.mono (Fin.le_def.mpr (Nat.succ_le_of_lt hlt)) (hvF i)
    have hvi_in_Fj1 : v i ∈ ℱ.sub j.succ :=
      ℱ.mono (Fin.castSucc_le_succ j) hvi_in_Fj
    have hg_in_Fj1 : g ∈ ℱ.sub j.succ := by
      have hg_eq : g = v j - c • v i := by rw [← hgz]; abel
      rw [hg_eq]
      exact Submodule.sub_mem _ (hvF j) (Submodule.smul_mem _ c hvi_in_Fj1)
    have hg_in_Fj : g ∈ ℱ.sub j.castSucc := by
      apply hπ_prev_le j
      exact ⟨hg_in_Fj1, by simpa [r, hij] using hg⟩
    have hvj_in_Fj : v j ∈ ℱ.sub j.castSucc := by
      rw [← hgz]
      exact Submodule.add_mem _ hg_in_Fj (Submodule.smul_mem _ c hvi_in_Fj)
    exact hvNotF j hvj_in_Fj
  have hπ_inj : Function.Injective π_fun := by
    intro i j hij
    by_contra hne_ij
    rcases lt_or_gt_of_ne hne_ij with hlt | hlt
    · exact hπ_lt_ne i j hlt hij
    · exact hπ_lt_ne j i hlt hij.symm
  let π : Equiv.Perm (Fin m) := Equiv.ofBijective π_fun (Finite.injective_iff_bijective.mp hπ_inj)
  have hv_li : LinearIndependent F v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hnot
    push Not at hnot
    let S := Finset.univ.filter (fun i : Fin m => c i ≠ 0)
    have hSne : S.Nonempty := by
      obtain ⟨i, hi⟩ := hnot
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    set i0 := S.max' hSne
    have hi0_mem : i0 ∈ S := Finset.max'_mem S hSne
    have hi0_ne : c i0 ≠ 0 := (Finset.mem_filter.mp hi0_mem).2
    have hsum_eq : c i0 • v i0 + ∑ a ∈ S.erase i0, c a • v a = 0 := by
      rw [Finset.add_sum_erase S (fun a => c a • v a) hi0_mem]
      rw [← hc]
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro a _ hanot
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hanot
      simp [hanot]
    have hrest_in : ∑ a ∈ S.erase i0, c a • v a ∈ ℱ.sub i0.castSucc := by
      refine Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ (c a) ?_
      have ha_mem : a ∈ S := Finset.mem_of_mem_erase ha
      have ha_ne : a ≠ i0 := (Finset.mem_erase.mp ha).1
      have ha_le : a ≤ i0 := Finset.le_max' S a ha_mem
      have ha_lt : a < i0 := lt_of_le_of_ne ha_le ha_ne
      exact ℱ.mono (Fin.le_def.mpr (Nat.succ_le_of_lt ha_lt)) (hvF a)
    have hci0_in : c i0 • v i0 ∈ ℱ.sub i0.castSucc := by
      have heq : c i0 • v i0 = -(∑ a ∈ S.erase i0, c a • v a) := eq_neg_of_add_eq_zero_left hsum_eq
      rw [heq]
      exact Submodule.neg_mem _ hrest_in
    have hvi0_in : v i0 ∈ ℱ.sub i0.castSucc := by
      have := Submodule.smul_mem _ (c i0)⁻¹ hci0_in
      rwa [inv_smul_smul₀ hi0_ne] at this
    exact hvNotF i0 hvi0_in
  refine ⟨v, π.symm, hv_li, ?_, ?_⟩
  · intro r
    have hle : Submodule.span F {w | ∃ j : Fin m, j.val < r.val ∧ w = v j} ≤ ℱ.sub r := by
      rw [Submodule.span_le]
      rintro _ ⟨j, hj, rfl⟩
      exact ℱ.mono (Fin.le_def.mpr (by simpa using hj)) (hvF j)
    have hrank : Module.finrank F ↥(Submodule.span F {w | ∃ j : Fin m, j.val < r.val ∧ w = v j}) = r.val := by
      have h1 := flagOfPerm_finrank hv_li 1 r
      have hset : Submodule.span F {w | ∃ j : Fin m, j.val < r.val ∧ w = v j} =
          Submodule.span F {w | ∃ j : Fin m, j.val < r.val ∧ w = v ((1 : Equiv.Perm (Fin m)) j)} := rfl
      exact (finrank_congr_submodule hset).trans h1
    exact (Submodule.eq_of_le_of_finrank_eq hle (hrank.trans (ℱ.rank r).symm)).symm
  · intro r
    have hle : Submodule.span F {w | ∃ j : Fin m, j.val < r.val ∧ w = v (π.symm j)} ≤ 𝒢.sub r := by
      rw [Submodule.span_le]
      rintro _ ⟨j, hj, rfl⟩
      have hπsymm : π_fun (π.symm j) = j := π.apply_symm_apply j
      have hmem := hvG (π.symm j)
      rw [hπsymm] at hmem
      exact 𝒢.mono (Fin.le_def.mpr (by simpa using hj)) hmem
    have hrank := flagOfPerm_finrank hv_li π.symm r
    exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [hrank, 𝒢.rank])).symm

private lemma exists_subspace_between {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {W U : Submodule F V} (hWU : W ≤ U)
    (hlt : Module.finrank F W < Module.finrank F U) :
    ∃ M : Submodule F V, W ≤ M ∧ M ≤ U ∧ Module.finrank F M = Module.finrank F W + 1 := by
  have hne : W ≠ U := fun h => by subst h; omega
  have hex : ∃ v ∈ U, v ∉ W := by
    by_contra hall
    push Not at hall
    exact hne (le_antisymm hWU hall)
  obtain ⟨v, hvU, hvW⟩ := hex
  have hv_ne : v ≠ 0 := fun h => hvW (h ▸ W.zero_mem)
  refine ⟨W ⊔ Submodule.span F {v}, le_sup_left,
    sup_le hWU (Submodule.span_singleton_le_iff_mem _ _ |>.mpr hvU), ?_⟩
  have hinf : W ⊓ Submodule.span F {v} = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x ⟨hxW, hxS⟩
    change x ∈ Submodule.span F {v} at hxS
    rw [Submodule.mem_span_singleton] at hxS
    obtain ⟨c, rfl⟩ := hxS
    by_cases hc : c = 0
    · simp [hc]
    · exfalso
      apply hvW
      have := Submodule.smul_mem W c⁻¹ hxW
      rwa [inv_smul_smul₀ hc] at this
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq W (Submodule.span F {v})
  rw [hinf, finrank_bot, add_zero, finrank_span_singleton hv_ne] at hmod
  exact hmod

private lemma card_subspaces_between_mul_pred {F V : Type*} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup V] [Module F V] [Fintype V] [DecidableEq V]
    {W U : Submodule F V} (hWU : W ≤ U) :
    Nat.card {M : Submodule F V // W ≤ M ∧ M ≤ U ∧ Module.finrank F M = Module.finrank F W + 1} *
      (Fintype.card F - 1) =
      Fintype.card F ^ (Module.finrank F U - Module.finrank F W) - 1 := by
  classical
  have : Finite (V ⧸ W) := Finite.of_surjective W.mkQ W.mkQ_surjective
  have : Fintype (V ⧸ W) := Fintype.ofFinite _
  have hfinrank_map : ∀ M : Submodule F V, W ≤ M →
      Module.finrank F (M.map W.mkQ) + Module.finrank F W = Module.finrank F M := by
    intro M hWM
    let f : M →ₗ[F] (V ⧸ W) := W.mkQ.comp M.subtype
    have hnull := LinearMap.finrank_range_add_finrank_ker f
    have hrange : LinearMap.range f = M.map W.mkQ := by
      ext y
      simp only [LinearMap.mem_range, Submodule.mem_map, f, LinearMap.comp_apply,
        Submodule.subtype_apply]
      constructor
      · rintro ⟨⟨x, hx⟩, rfl⟩; exact ⟨x, hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
    have hker_eq : Module.finrank F (LinearMap.ker f) = Module.finrank F W := by
      refine LinearEquiv.finrank_eq ?_
      exact
        { toFun := fun x => ⟨x.1.1, by
            have hx := LinearMap.mem_ker.mp x.2
            exact (Submodule.Quotient.mk_eq_zero W).mp hx⟩
          invFun := fun y => ⟨⟨y.1, hWM y.2⟩, by
            rw [LinearMap.mem_ker]
            exact (Submodule.Quotient.mk_eq_zero W).mpr y.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [hrange, hker_eq] at hnull
    exact hnull
  have hU_rank : Module.finrank F (U.map W.mkQ) = Module.finrank F U - Module.finrank F W := by
    have := hfinrank_map U hWU
    omega
  have hequiv : {M : Submodule F V // W ≤ M ∧ M ≤ U ∧ Module.finrank F M = Module.finrank F W + 1} ≃
      {L : Submodule F (V ⧸ W) // L ≤ U.map W.mkQ ∧ Module.finrank F L = 1} :=
    { toFun := fun M => ⟨M.1.map W.mkQ, Submodule.map_mono M.2.2.1, by
        have := hfinrank_map M.1 M.2.1; omega⟩
      invFun := fun L => ⟨L.1.comap W.mkQ,
        by
          intro w hw
          rw [Submodule.mem_comap, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).mpr hw]
          exact L.1.zero_mem,
        by
          intro x hx
          have hmem : W.mkQ x ∈ U.map W.mkQ := L.2.1 hx
          rw [Submodule.mem_map] at hmem
          obtain ⟨u, hu, hux⟩ := hmem
          have hdiff : x - u ∈ W := (Submodule.Quotient.mk_eq_zero W).mp (by
            rw [← Submodule.mkQ_apply, map_sub, hux, sub_self])
          have hx_eq : x = u + (x - u) := by abel
          rw [hx_eq]
          exact U.add_mem hu (hWU hdiff),
        by
          have hW_le : W ≤ L.1.comap W.mkQ := fun w hw => by
            rw [Submodule.mem_comap, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).mpr hw]
            exact L.1.zero_mem
          have hmap : (L.1.comap W.mkQ).map W.mkQ = L.1 :=
            Submodule.map_comap_eq_self (by rw [LinearMap.range_eq_top.mpr W.mkQ_surjective]; exact le_top)
          have hfr := hfinrank_map (L.1.comap W.mkQ) hW_le
          rw [hmap, L.2.2] at hfr
          omega⟩
      left_inv := fun M => by
        apply Subtype.ext
        dsimp only
        rw [Submodule.comap_map_eq, W.ker_mkQ]
        exact sup_eq_left.mpr M.2.1
      right_inv := fun L => by
        apply Subtype.ext
        exact Submodule.map_comap_eq_self
          (by rw [LinearMap.range_eq_top.mpr W.mkQ_surjective]; exact le_top) }
  rw [Nat.card_congr hequiv, card_lines_mul_pred (U.map W.mkQ), hU_rank]

private lemma card_subspaces_step_two {F V : Type*} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup V] [Module F V] [Fintype V] [DecidableEq V]
    {W U : Submodule F V} (hWU : W ≤ U) (hrank : Module.finrank F U = Module.finrank F W + 2) :
    Nat.card {M : Submodule F V // W ≤ M ∧ M ≤ U ∧ Module.finrank F M = Module.finrank F W + 1} =
      Fintype.card F + 1 := by
  have h1 := card_subspaces_between_mul_pred hWU
  rw [show Module.finrank F U - Module.finrank F W = 2 by omega] at h1
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  set q := Fintype.card F
  have hmul : (q + 1) * (q - 1) = q ^ 2 - 1 := by
    have hq2 : 1 ≤ q ^ 2 := Nat.one_le_pow 2 q (by omega)
    have hadd : (q + 1) * (q - 1) + (q + 1) = (q + 1) * q := by
      rw [← mul_add_one, Nat.sub_add_cancel (by omega)]
    have hring : (q + 1) * q = q ^ 2 + q := by ring
    omega
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < q - 1) (h1.trans hmul.symm)

private lemma card_subspaces_top_ge {F V : Type*} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup V] [Module F V] [Fintype V] [DecidableEq V]
    (W : Submodule F V) (hlt : Module.finrank F W < Module.finrank F V) :
    Fintype.card F ^ (Module.finrank F V - Module.finrank F W - 1) ≤
      Nat.card {M : Submodule F V // W ≤ M ∧ Module.finrank F M = Module.finrank F W + 1} := by
  have h1 := card_subspaces_between_mul_pred (W := W) (U := (⊤ : Submodule F V)) le_top
  rw [finrank_top] at h1
  have heq : Nat.card {M : Submodule F V // W ≤ M ∧ Module.finrank F M = Module.finrank F W + 1} =
      Nat.card {M : Submodule F V // W ≤ M ∧ M ≤ ⊤ ∧ Module.finrank F M = Module.finrank F W + 1} :=
    Nat.card_congr
      { toFun := fun M => ⟨M.1, M.2.1, le_top, M.2.2⟩
        invFun := fun M => ⟨M.1, M.2.1, M.2.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [heq]
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  set q := Fintype.card F
  set e := Module.finrank F V - Module.finrank F W
  have he_pos : 1 ≤ e := by omega
  have hmul_le : q ^ (e - 1) * (q - 1) ≤ q ^ e - 1 := by
    have hpow : q ^ (e - 1) * q = q ^ e := by
      rw [← pow_succ, Nat.sub_add_cancel he_pos]
    have h1_le : 1 ≤ q ^ (e - 1) := Nat.one_le_pow _ _ (by omega)
    have hsub : q ^ (e - 1) * (q - 1) + q ^ (e - 1) = q ^ (e - 1) * q := by
      rw [← mul_add_one, Nat.sub_add_cancel (by omega)]
    omega
  exact Nat.le_of_mul_le_mul_right (hmul_le.trans h1.symm.le) (by omega : 0 < q - 1)

/-! #### Partial Flag Counting: `|CompleteFlag F (2k+1)| ≥ q^(2k^2 + k)` -/

private structure PartialFlag (F : Type*) [Field F] (m r : ℕ) where
  sub : Fin (r + 1) → Submodule F (Fin m → F)
  mono : Monotone sub
  rank : ∀ i : Fin (r + 1), Module.finrank F (sub i) = i.val

private lemma finite_partialFlag {F : Type*} [Field F] [Finite F] (m r : ℕ) :
    Finite (PartialFlag F m r) := by
  have : Finite (Submodule F (Fin m → F)) := finite_submodule
  exact Finite.of_injective (fun P : PartialFlag F m r => P.sub) (fun a b h => by
    cases a; cases b; cases h; rfl)

private lemma card_partialFlag_ge (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (m : ℕ) : ∀ r ≤ m,
      Fintype.card F ^ (∑ j ∈ Finset.range r, (m - 1 - j)) ≤ Nat.card (PartialFlag F m r) := by
  intro r
  induction r with
  | zero =>
    intro _
    simp only [Finset.range_zero, Finset.sum_empty, pow_zero]
    have : Finite (PartialFlag F m 0) := finite_partialFlag m 0
    have hne : Nonempty (PartialFlag F m 0) :=
      ⟨⟨fun _ => ⊥, fun _ _ _ => le_refl _, fun i => by simp [Fin.eq_zero i]⟩⟩
    exact Nat.pos_of_ne_zero (Nat.card_pos.ne')
  | succ r ih =>
    intro hr
    classical
    have : Finite (Submodule F (Fin m → F)) := finite_submodule
    have : Finite (PartialFlag F m r) := finite_partialFlag m r
    have : Finite (PartialFlag F m (r + 1)) := finite_partialFlag m (r + 1)
    have : Fintype (Submodule F (Fin m → F)) := Fintype.ofFinite _
    have : Fintype (PartialFlag F m r) := Fintype.ofFinite _
    have : Fintype (PartialFlag F m (r + 1)) := Fintype.ofFinite _
    have hih := ih (by omega)
    rw [Finset.sum_range_succ, pow_add]
    let proj : PartialFlag F m (r + 1) → PartialFlag F m r := fun P =>
      ⟨fun i => P.sub i.castSucc,
        fun i j hij => P.mono (Fin.castSucc_le_castSucc_iff.mpr hij),
        fun i => by simpa using P.rank i.castSucc⟩
    have hfib : ∀ P : PartialFlag F m r,
        Fintype.card F ^ (m - 1 - r) ≤
          (Finset.univ.filter (fun Q : PartialFlag F m (r + 1) => proj Q = P)).card := by
      intro P
      have hge := card_subspaces_top_ge (P.sub (Fin.last r))
        (by rw [P.rank, Fin.val_last, Module.finrank_fin_fun]; omega)
      rw [Module.finrank_fin_fun, P.rank, Fin.val_last] at hge
      rw [Nat.card_eq_fintype_card] at hge
      have hbij : Fintype.card {M : Submodule F (Fin m → F) //
            P.sub (Fin.last r) ≤ M ∧ Module.finrank F M = r + 1} =
          (Finset.univ.filter (fun Q : PartialFlag F m (r + 1) => proj Q = P)).card := by
        rw [← Fintype.card_coe]
        refine Fintype.card_congr ?_
        exact
          { toFun := fun M =>
              ⟨⟨fun i => if h : i.val ≤ r then P.sub ⟨i.val, by omega⟩ else M.1,
                by
                  intro i j hij
                  by_cases hi : i.val ≤ r
                  · by_cases hj : j.val ≤ r
                    · simp only [hi, hj, ↓reduceDIte]
                      exact P.mono (Fin.le_def.mpr hij)
                    · simp only [hi, hj, ↓reduceDIte]
                      exact (P.mono (Fin.le_last _)).trans M.2.1
                  · have hj : ¬ (j.val ≤ r) := by omega
                    simp only [hi, hj, ↓reduceDIte]
                    exact le_refl _,
                by
                  intro i
                  by_cases hi : i.val ≤ r
                  · rw [finrank_congr_submodule (B := P.sub ⟨i.val, by omega⟩) (by simp [hi]), P.rank]
                  · rw [finrank_congr_submodule (B := M.1) (by simp [hi]), M.2.2]; have := i.isLt; omega⟩,
               by
                 rw [Finset.mem_filter]
                 refine ⟨Finset.mem_univ _, ?_⟩
                 cases P; dsimp only [proj]; congr; funext i
                 have hi : i.val ≤ r := Nat.le_of_lt_succ i.isLt
                 simp [hi]⟩
            invFun := fun Q =>
              ⟨Q.1.sub (Fin.last (r + 1)),
                by
                  have hproj : proj Q.1 = P := (Finset.mem_filter.mp Q.2).2
                  have heq : P.sub (Fin.last r) = Q.1.sub (Fin.last r).castSucc :=
                    (congrArg (fun R : PartialFlag F m r => R.sub (Fin.last r)) hproj).symm
                  rw [heq]
                  exact Q.1.mono (Fin.le_last _),
                by simpa using Q.1.rank (Fin.last (r + 1))⟩
            left_inv := fun M => by
              apply Subtype.ext
              have hnot : ¬ (r + 1 ≤ r) := by omega
              simp [hnot]
            right_inv := fun Q => by
              cases Q with
              | mk Q hQ =>
                have hproj : proj Q = P := (Finset.mem_filter.mp hQ).2
                cases Q with
                | mk subQ monoQ rankQ =>
                  apply Subtype.ext
                  dsimp only
                  congr; funext i
                  by_cases hi : i.val ≤ r
                  · simp only [hi, ↓reduceDIte]
                    have heq : P.sub ⟨i.val, by omega⟩ =
                        (proj ⟨subQ, monoQ, rankQ⟩).sub ⟨i.val, by omega⟩ :=
                      (congrArg (fun R : PartialFlag F m r => R.sub ⟨i.val, by omega⟩) hproj).symm
                    rw [heq]
                    dsimp only [proj]
                    congr 1
                  · simp only [hi, ↓reduceDIte]
                    congr 1; apply Fin.ext; have := i.isLt; simp; omega }
      rw [show m - 1 - r = m - r - 1 by omega]
      exact hge.trans_eq hbij
    have hsum := Finset.sum_card_fiberwise_eq_card_filter
      (Finset.univ : Finset (PartialFlag F m (r + 1))) (Finset.univ : Finset (PartialFlag F m r)) proj
    simp only [Finset.mem_univ, Finset.filter_true, Finset.card_univ] at hsum
    rw [Nat.card_eq_fintype_card] at hih ⊢
    calc Fintype.card F ^ (∑ j ∈ Finset.range r, (m - 1 - j)) * Fintype.card F ^ (m - 1 - r)
        ≤ Fintype.card (PartialFlag F m r) * Fintype.card F ^ (m - 1 - r) :=
          Nat.mul_le_mul_right _ hih
      _ = ∑ _P : PartialFlag F m r, Fintype.card F ^ (m - 1 - r) := by simp
      _ ≤ ∑ P : PartialFlag F m r,
            (Finset.univ.filter (fun Q : PartialFlag F m (r + 1) => proj Q = P)).card :=
          Finset.sum_le_sum fun P _ => hfib P
      _ = Fintype.card (PartialFlag F m (r + 1)) := hsum

/-! #### Even/Odd Flags and the Bipartite Flag Graph `flagGraph2 F1 F2 k` -/

private structure EvenFlag (F : Type*) [Field F] (k : ℕ) where
  sub : Fin (k + 1) → Submodule F (Fin (2 * k + 1) → F)
  mono : Monotone sub
  rank : ∀ i : Fin (k + 1), Module.finrank F (sub i) = 2 * i.val

private structure OddFlag (F : Type*) [Field F] (k : ℕ) where
  sub : Fin k → Submodule F (Fin (2 * k + 1) → F)
  mono : Monotone sub
  rank : ∀ i : Fin k, Module.finrank F (sub i) = 2 * i.val + 1

private lemma finite_evenFlag {F : Type*} [Field F] [Finite F] (k : ℕ) :
    Finite (EvenFlag F k) := by
  have : Finite (Submodule F (Fin (2 * k + 1) → F)) := finite_submodule
  exact Finite.of_injective (fun W : EvenFlag F k => W.sub) (fun a b h => by
    cases a; cases b; cases h; rfl)

private lemma finite_oddFlag {F : Type*} [Field F] [Finite F] (k : ℕ) :
    Finite (OddFlag F k) := by
  have : Finite (Submodule F (Fin (2 * k + 1) → F)) := finite_submodule
  exact Finite.of_injective (fun U : OddFlag F k => U.sub) (fun a b h => by
    cases a; cases b; cases h; rfl)

private def Interleaves {F : Type*} [Field F] {k : ℕ} (W : EvenFlag F k) (U : OddFlag F k) : Prop :=
  ∀ i : Fin k, W.sub i.castSucc ≤ U.sub i ∧ U.sub i ≤ W.sub i.succ

private def flagRel {F : Type*} [Field F] {k : ℕ} (W W' : EvenFlag F k) : Prop :=
  ∃ U : OddFlag F k, Interleaves W U ∧ Interleaves W' U

private lemma flagRel_symm {F : Type*} [Field F] {k : ℕ} {W W' : EvenFlag F k}
    (h : flagRel W W') : flagRel W' W := by
  obtain ⟨U, h1, h2⟩ := h
  exact ⟨U, h2, h1⟩

private lemma card_interleaves_odd (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {k : ℕ} (W : EvenFlag F k) :
    Nat.card {U : OddFlag F k // Interleaves W U} = (Fintype.card F + 1) ^ k := by
  classical
  let Choice (i : Fin k) :=
    {M : Submodule F (Fin (2 * k + 1) → F) //
      W.sub i.castSucc ≤ M ∧ M ≤ W.sub i.succ ∧ Module.finrank F M = 2 * i.val + 1}
  have hChoice_card : ∀ i : Fin k, Nat.card (Choice i) = Fintype.card F + 1 := fun i => by
    have h1 := card_subspaces_step_two (W := W.sub i.castSucc) (U := W.sub i.succ)
      (W.mono (Fin.castSucc_le_succ i)) (by rw [W.rank, W.rank]; simp; omega)
    simpa [Choice, W.rank] using h1
  have hequiv : {U : OddFlag F k // Interleaves W U} ≃ ∀ i : Fin k, Choice i :=
    { toFun := fun U i => ⟨U.1.sub i, (U.2 i).1, (U.2 i).2, U.1.rank i⟩
      invFun := fun f =>
        ⟨⟨fun i => (f i).1,
          by
            intro i j hij
            rcases eq_or_lt_of_le hij with rfl | hlt
            · exact le_refl _
            · exact (f i).2.2.1.trans ((W.mono (Fin.le_def.mpr (Nat.succ_le_of_lt hlt))).trans (f j).2.1),
          fun i => (f i).2.2.2⟩,
         fun i => ⟨(f i).2.1, (f i).2.2.1⟩⟩
      left_inv := fun U => by cases U with | mk U hU => cases U; rfl
      right_inv := fun f => by funext i; rfl }
  have : ∀ i : Fin k, Finite (Choice i) := fun i => by
    have : Finite (Submodule F (Fin (2 * k + 1) → F)) := finite_submodule
    infer_instance
  have : ∀ i : Fin k, Fintype (Choice i) := fun i => Fintype.ofFinite _
  rw [Nat.card_congr hequiv, Nat.card_eq_fintype_card, Fintype.card_pi]
  have hprod : ∏ i : Fin k, Fintype.card (Choice i) = ∏ _i : Fin k, (Fintype.card F + 1) :=
    Finset.prod_congr rfl fun i _ => by rw [← Nat.card_eq_fintype_card, hChoice_card i]
  rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma card_interleaves_even (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {k : ℕ} (U : OddFlag F k) :
    Nat.card {W : EvenFlag F k // Interleaves W U} = (Fintype.card F + 1) ^ k := by
  classical
  let upper (i : Fin k) : Submodule F (Fin (2 * k + 1) → F) :=
    if h : i.val + 1 < k then U.sub ⟨i.val + 1, h⟩ else ⊤
  have hU_le_upper : ∀ i : Fin k, U.sub i ≤ upper i := fun i => by
    dsimp only [upper]
    split_ifs with h
    · exact U.mono (Fin.le_def.mpr (by simp))
    · exact le_top
  have hupper_rank : ∀ i : Fin k, Module.finrank F (upper i) = Module.finrank F (U.sub i) + 2 := fun i => by
    by_cases h : i.val + 1 < k
    · rw [finrank_congr_submodule (show upper i = U.sub ⟨i.val + 1, h⟩ by simp [upper, h]), U.rank, U.rank]
      simp; omega
    · rw [finrank_congr_submodule (show upper i = ⊤ by simp [upper, h]), finrank_top,
        Module.finrank_fin_fun, U.rank]
      have := i.isLt; omega
  let Choice (i : Fin k) :=
    {M : Submodule F (Fin (2 * k + 1) → F) //
      U.sub i ≤ M ∧ M ≤ upper i ∧ Module.finrank F M = 2 * (i.val + 1)}
  have hChoice_card : ∀ i : Fin k, Nat.card (Choice i) = Fintype.card F + 1 := fun i => by
    have h1 := card_subspaces_step_two (hU_le_upper i) (hupper_rank i)
    have hr : Module.finrank F (U.sub i) + 1 = 2 * (i.val + 1) := by rw [U.rank]; omega
    simpa [Choice, hr] using h1
  have hequiv : {W : EvenFlag F k // Interleaves W U} ≃ ∀ i : Fin k, Choice i :=
    { toFun := fun W i =>
        ⟨W.1.sub i.succ, (W.2 i).2,
          by
            dsimp only [upper]
            split_ifs with h
            · have heq : i.succ = (⟨i.val + 1, h⟩ : Fin k).castSucc := Fin.ext rfl
              rw [heq]; exact (W.2 ⟨i.val + 1, h⟩).1
            · exact le_top,
          by simpa using W.1.rank i.succ⟩
      invFun := fun f =>
        ⟨⟨fun j => if h : j.val = 0 then ⊥ else (f ⟨j.val - 1, by have := j.isLt; omega⟩).1,
          by
            intro j1 j2 h12
            by_cases h1 : j1.val = 0
            · simp only [h1, ↓reduceDIte]; exact bot_le
            · have h2 : j2.val ≠ 0 := by omega
              simp only [h1, h2, ↓reduceDIte]
              have hle_idx : (⟨j1.val - 1, by have := j1.isLt; omega⟩ : Fin k) ≤
                  ⟨j2.val - 1, by have := j2.isLt; omega⟩ := Fin.le_def.mpr (by dsimp; omega)
              rcases eq_or_lt_of_le hle_idx with heq | hlt
              · exact (congrArg (fun x : Fin k => (f x).1) heq).le
              · have hstep : j1.val - 1 + 1 < k := by
                  have : j1.val - 1 < j2.val - 1 := hlt
                  have := j2.isLt; omega
                have hup : (f ⟨j1.val - 1, by have := j1.isLt; omega⟩).1 ≤ U.sub ⟨j1.val - 1 + 1, hstep⟩ := by
                  have := (f ⟨j1.val - 1, by have := j1.isLt; omega⟩).2.2.1
                  simpa [upper, hstep] using this
                exact hup.trans ((U.mono (Fin.le_def.mpr (by simpa using hlt))).trans
                  (f ⟨j2.val - 1, by have := j2.isLt; omega⟩).2.1),
          by
            intro j
            by_cases hj : j.val = 0
            · rw [finrank_congr_submodule (B := (⊥ : Submodule F (Fin (2 * k + 1) → F))) (by simp [hj]),
                finrank_bot, hj]
            · rw [finrank_congr_submodule (B := (f ⟨j.val - 1, by have := j.isLt; omega⟩).1) (by simp [hj]),
                (f ⟨j.val - 1, by have := j.isLt; omega⟩).2.2.2]
              dsimp; omega⟩,
         by
           intro i
           constructor
           · by_cases hi : i.val = 0
             · simp [hi]
             · simp only [Fin.val_castSucc, hi, ↓reduceDIte]
               have hstep : i.val - 1 + 1 < k := by have := i.isLt; omega
               have hup := (f ⟨i.val - 1, by have := i.isLt; omega⟩).2.2.1
               have heq : (⟨i.val - 1 + 1, hstep⟩ : Fin k) = i := Fin.ext (by dsimp; omega)
               simpa [upper, hstep, heq] using hup
           · have hne : (i.succ : Fin (k + 1)).val ≠ 0 := by simp
             simp only [hne, ↓reduceDIte]
             have heq : (⟨(i.succ : Fin (k + 1)).val - 1, by have := i.isLt; omega⟩ : Fin k) = i :=
               Fin.ext (by simp)
             rw [congrArg (fun x : Fin k => (f x).1) heq]
             exact (f i).2.1⟩
      left_inv := fun W => by
        cases W with | mk W hW =>
          cases W with | mk sub mono rank =>
            apply Subtype.ext
            dsimp only
            congr; funext j
            by_cases hj : j.val = 0
            · simp only [hj, ↓reduceDIte]
              symm; rw [← Submodule.finrank_eq_zero, rank j, hj]
            · simp only [hj, ↓reduceDIte]
              congr 1; apply Fin.ext; simp; omega
      right_inv := fun f => by
        funext i; apply Subtype.ext
        have hne : (i.succ : Fin (k + 1)).val ≠ 0 := by simp
        simp only [hne, ↓reduceDIte]
        have heq : (⟨(i.succ : Fin (k + 1)).val - 1, by have := i.isLt; omega⟩ : Fin k) = i :=
          Fin.ext (by simp)
        exact congrArg (fun x : Fin k => (f x).1) heq }
  have : ∀ i : Fin k, Finite (Choice i) := fun i => by
    have : Finite (Submodule F (Fin (2 * k + 1) → F)) := finite_submodule
    infer_instance
  have : ∀ i : Fin k, Fintype (Choice i) := fun i => Fintype.ofFinite _
  rw [Nat.card_congr hequiv, Nat.card_eq_fintype_card, Fintype.card_pi]
  have hprod : ∏ i : Fin k, Fintype.card (Choice i) = ∏ _i : Fin k, (Fintype.card F + 1) :=
    Finset.prod_congr rfl fun i _ => by rw [← Nat.card_eq_fintype_card, hChoice_card i]
  rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma card_interleaves_even_ne (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {k : ℕ} (W : EvenFlag F k) (U : OddFlag F k) (hWU : Interleaves W U) :
    Nat.card {W' : EvenFlag F k // Interleaves W' U ∧ ∀ i : Fin k, W'.sub i.succ ≠ W.sub i.succ} =
      Fintype.card F ^ k := by
  classical
  let upper (i : Fin k) : Submodule F (Fin (2 * k + 1) → F) :=
    if h : i.val + 1 < k then U.sub ⟨i.val + 1, h⟩ else ⊤
  have hU_le_upper : ∀ i : Fin k, U.sub i ≤ upper i := fun i => by
    dsimp only [upper]; split_ifs with h
    · exact U.mono (Fin.le_def.mpr (by simp))
    · exact le_top
  have hupper_rank : ∀ i : Fin k, Module.finrank F (upper i) = Module.finrank F (U.sub i) + 2 := fun i => by
    by_cases h : i.val + 1 < k
    · rw [finrank_congr_submodule (show upper i = U.sub ⟨i.val + 1, h⟩ by simp [upper, h]), U.rank, U.rank]
      simp; omega
    · rw [finrank_congr_submodule (show upper i = ⊤ by simp [upper, h]), finrank_top,
        Module.finrank_fin_fun, U.rank]
      have := i.isLt; omega
  let Choice (i : Fin k) :=
    {M : Submodule F (Fin (2 * k + 1) → F) //
      U.sub i ≤ M ∧ M ≤ upper i ∧ Module.finrank F M = 2 * (i.val + 1)}
  let ChoiceNe (i : Fin k) :=
    {M : Submodule F (Fin (2 * k + 1) → F) //
      (U.sub i ≤ M ∧ M ≤ upper i ∧ Module.finrank F M = 2 * (i.val + 1)) ∧ M ≠ W.sub i.succ}
  have hW_mem : ∀ i : Fin k, U.sub i ≤ W.sub i.succ ∧ W.sub i.succ ≤ upper i ∧
      Module.finrank F (W.sub i.succ) = 2 * (i.val + 1) := fun i =>
    ⟨(hWU i).2,
     by
       dsimp only [upper]
       split_ifs with h
       · have heq : i.succ = (⟨i.val + 1, h⟩ : Fin k).castSucc := Fin.ext rfl
         rw [heq]; exact (hWU ⟨i.val + 1, h⟩).1
       · exact le_top,
     by simpa using W.rank i.succ⟩
  have hChoiceNe_card : ∀ i : Fin k, Nat.card (ChoiceNe i) = Fintype.card F := fun i => by
    have : Finite (Submodule F (Fin (2 * k + 1) → F)) := finite_submodule
    have : Fintype (Submodule F (Fin (2 * k + 1) → F)) := Fintype.ofFinite _
    have hfull : Fintype.card (Choice i) = Fintype.card F + 1 := by
      rw [← Nat.card_eq_fintype_card]
      have h1 := card_subspaces_step_two (hU_le_upper i) (hupper_rank i)
      have hr : Module.finrank F (U.sub i) + 1 = 2 * (i.val + 1) := by rw [U.rank]; omega
      simpa [Choice, hr] using h1
    let cW : Choice i := ⟨W.sub i.succ, hW_mem i⟩
    rw [Nat.card_eq_fintype_card]
    have hcongr : Fintype.card (ChoiceNe i) = (Finset.univ.erase cW).card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr ?_
      exact
        { toFun := fun M => ⟨⟨M.1, M.2.1⟩, Finset.mem_erase.mpr
            ⟨fun h => M.2.2 (congrArg Subtype.val h), Finset.mem_univ _⟩⟩
          invFun := fun M => ⟨M.1.1, M.1.2, fun h => (Finset.mem_erase.mp M.2).1 (Subtype.ext h)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [hcongr, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hfull]
    omega
  have hequiv : {W' : EvenFlag F k // Interleaves W' U ∧ ∀ i : Fin k, W'.sub i.succ ≠ W.sub i.succ} ≃
      ∀ i : Fin k, ChoiceNe i :=
    { toFun := fun W' i =>
        ⟨W'.1.sub i.succ,
          ⟨(W'.2.1 i).2,
            by
              dsimp only [upper]
              split_ifs with h
              · have heq : i.succ = (⟨i.val + 1, h⟩ : Fin k).castSucc := Fin.ext rfl
                rw [heq]; exact (W'.2.1 ⟨i.val + 1, h⟩).1
              · exact le_top,
            by simpa using W'.1.rank i.succ⟩,
          W'.2.2 i⟩
      invFun := fun f =>
        ⟨⟨fun j => if h : j.val = 0 then ⊥ else (f ⟨j.val - 1, by have := j.isLt; omega⟩).1,
          by
            intro j1 j2 h12
            by_cases h1 : j1.val = 0
            · simp only [h1, ↓reduceDIte]; exact bot_le
            · have h2 : j2.val ≠ 0 := by omega
              simp only [h1, h2, ↓reduceDIte]
              have hle_idx : (⟨j1.val - 1, by have := j1.isLt; omega⟩ : Fin k) ≤
                  ⟨j2.val - 1, by have := j2.isLt; omega⟩ := Fin.le_def.mpr (by dsimp; omega)
              rcases eq_or_lt_of_le hle_idx with heq | hlt
              · exact (congrArg (fun x : Fin k => (f x).1) heq).le
              · have hstep : j1.val - 1 + 1 < k := by
                  have : j1.val - 1 < j2.val - 1 := hlt
                  have := j2.isLt; omega
                have hup : (f ⟨j1.val - 1, by have := j1.isLt; omega⟩).1 ≤ U.sub ⟨j1.val - 1 + 1, hstep⟩ := by
                  have := (f ⟨j1.val - 1, by have := j1.isLt; omega⟩).2.1.2.1
                  simpa [upper, hstep] using this
                exact hup.trans ((U.mono (Fin.le_def.mpr (by simpa using hlt))).trans
                  (f ⟨j2.val - 1, by have := j2.isLt; omega⟩).2.1.1),
          by
            intro j
            by_cases hj : j.val = 0
            · rw [finrank_congr_submodule (B := (⊥ : Submodule F (Fin (2 * k + 1) → F))) (by simp [hj]),
                finrank_bot, hj]
            · rw [finrank_congr_submodule (B := (f ⟨j.val - 1, by have := j.isLt; omega⟩).1) (by simp [hj]),
                (f ⟨j.val - 1, by have := j.isLt; omega⟩).2.1.2.2]
              dsimp; omega⟩,
         ⟨by
           intro i
           constructor
           · by_cases hi : i.val = 0
             · simp [hi]
             · simp only [Fin.val_castSucc, hi, ↓reduceDIte]
               have hstep : i.val - 1 + 1 < k := by have := i.isLt; omega
               have hup := (f ⟨i.val - 1, by have := i.isLt; omega⟩).2.1.2.1
               have heq : (⟨i.val - 1 + 1, hstep⟩ : Fin k) = i := Fin.ext (by dsimp; omega)
               simpa [upper, hstep, heq] using hup
           · have hne : (i.succ : Fin (k + 1)).val ≠ 0 := by simp
             simp only [hne, ↓reduceDIte]
             have heq : (⟨(i.succ : Fin (k + 1)).val - 1, by have := i.isLt; omega⟩ : Fin k) = i :=
               Fin.ext (by simp)
             rw [congrArg (fun x : Fin k => (f x).1) heq]
             exact (f i).2.1.1,
          by
            intro i
            have hne : (i.succ : Fin (k + 1)).val ≠ 0 := by simp
            simp only [hne, ↓reduceDIte]
            have heq : (⟨(i.succ : Fin (k + 1)).val - 1, by have := i.isLt; omega⟩ : Fin k) = i :=
              Fin.ext (by simp)
            rw [congrArg (fun x : Fin k => (f x).1) heq]
            exact (f i).2.2⟩⟩
      left_inv := fun W' => by
        cases W' with | mk W' hW' =>
          cases W' with | mk sub mono rank =>
            apply Subtype.ext
            dsimp only
            congr; funext j
            by_cases hj : j.val = 0
            · simp only [hj, ↓reduceDIte]
              symm; rw [← Submodule.finrank_eq_zero, rank j, hj]
            · simp only [hj, ↓reduceDIte]
              congr 1; apply Fin.ext; simp; omega
      right_inv := fun f => by
        funext i; apply Subtype.ext
        have hne : (i.succ : Fin (k + 1)).val ≠ 0 := by simp
        simp only [hne, ↓reduceDIte]
        have heq : (⟨(i.succ : Fin (k + 1)).val - 1, by have := i.isLt; omega⟩ : Fin k) = i :=
          Fin.ext (by simp)
        exact congrArg (fun x : Fin k => (f x).1) heq }
  have : ∀ i : Fin k, Finite (ChoiceNe i) := fun i => by
    have : Finite (Submodule F (Fin (2 * k + 1) → F)) := finite_submodule
    infer_instance
  have : ∀ i : Fin k, Fintype (ChoiceNe i) := fun i => Fintype.ofFinite _
  rw [Nat.card_congr hequiv, Nat.card_eq_fintype_card, Fintype.card_pi]
  have hprod : ∏ i : Fin k, Fintype.card (ChoiceNe i) = ∏ _i : Fin k, Fintype.card F :=
    Finset.prod_congr rfl fun i _ => by rw [← Nat.card_eq_fintype_card, hChoiceNe_card i]
  rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma card_flagRel_bounds (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {k : ℕ} (W : EvenFlag F k) :
    (Fintype.card F + 1) ^ k * Fintype.card F ^ k ≤ Nat.card {W' : EvenFlag F k // flagRel W W'} ∧
      Nat.card {W' : EvenFlag F k // flagRel W W'} ≤ (Fintype.card F + 1) ^ (2 * k) := by
  classical
  have : Finite (EvenFlag F k) := finite_evenFlag k
  have : Finite (OddFlag F k) := finite_oddFlag k
  have : Fintype (EvenFlag F k) := Fintype.ofFinite _
  have : Fintype (OddFlag F k) := Fintype.ofFinite _
  constructor
  · -- Lower bound via injective map `(U, W') ↦ W'` on pairs with `∀ i, W'.sub i.succ ≠ W.sub i.succ`.
    let Pairs := Σ U : {U : OddFlag F k // Interleaves W U},
      {W' : EvenFlag F k // Interleaves W' U.1 ∧ ∀ i : Fin k, W'.sub i.succ ≠ W.sub i.succ}
    let toW' : Pairs → {W' : EvenFlag F k // flagRel W W'} := fun p =>
      ⟨p.2.1, ⟨p.1.1, p.1.2, p.2.2.1⟩⟩
    have hinj : Function.Injective toW' := by
      rintro ⟨⟨U1, hWU1⟩, ⟨W1', hW1'U1, hne1⟩⟩ ⟨⟨U2, hWU2⟩, ⟨W2', hW2'U2, hne2⟩⟩ h
      have hW_eq : W1' = W2' := congrArg Subtype.val h
      subst hW_eq
      have hU_eq : U1 = U2 := by
        cases U1 with | mk sub1 mono1 rank1 =>
          cases U2 with | mk sub2 mono2 rank2 =>
            congr; funext i
            have hle1 : sub1 i ≤ W.sub i.succ ⊓ W1'.sub i.succ := le_inf (hWU1 i).2 (hW1'U1 i).2
            have hle2 : sub2 i ≤ W.sub i.succ ⊓ W1'.sub i.succ := le_inf (hWU2 i).2 (hW2'U2 i).2
            have hlt : W.sub i.succ ⊓ W1'.sub i.succ < W.sub i.succ := by
              refine lt_of_le_of_ne inf_le_left ?_
              intro heq
              have hleW : W.sub i.succ ≤ W1'.sub i.succ := by
                have := inf_le_right (a := W.sub i.succ) (b := W1'.sub i.succ)
                rwa [heq] at this
              exact hne1 i (Submodule.eq_of_le_of_finrank_eq hleW (by rw [W.rank, W1'.rank])).symm
            have hfr_lt : Module.finrank F ↥(W.sub i.succ ⊓ W1'.sub i.succ) < 2 * i.val + 2 := by
              have := Submodule.finrank_lt_finrank_of_lt hlt
              rw [W.rank] at this; simp at this; omega
            have hfr_ge : 2 * i.val + 1 ≤ Module.finrank F ↥(W.sub i.succ ⊓ W1'.sub i.succ) := by
              have := Submodule.finrank_mono hle1; rw [rank1 i] at this; exact this
            have hfr_eq : Module.finrank F ↥(W.sub i.succ ⊓ W1'.sub i.succ) = 2 * i.val + 1 := by omega
            have e1 := Submodule.eq_of_le_of_finrank_eq hle1 (by rw [rank1 i, hfr_eq])
            have e2 := Submodule.eq_of_le_of_finrank_eq hle2 (by rw [rank2 i, hfr_eq])
            exact e1.trans e2.symm
      subst hU_eq
      rfl
    have hcard_pairs : Fintype.card Pairs = (Fintype.card F + 1) ^ k * Fintype.card F ^ k := by
      rw [Fintype.card_sigma]
      have hterm : ∀ U : {U : OddFlag F k // Interleaves W U},
          Fintype.card {W' : EvenFlag F k // Interleaves W' U.1 ∧ ∀ i : Fin k, W'.sub i.succ ≠ W.sub i.succ} =
            Fintype.card F ^ k := fun U => by
        rw [← Nat.card_eq_fintype_card]
        exact card_interleaves_even_ne F W U.1 U.2
      rw [Finset.sum_congr rfl fun U _ => hterm U, Finset.sum_const, Finset.card_univ, smul_eq_mul,
        ← Nat.card_eq_fintype_card, card_interleaves_odd F W]
    rw [Nat.card_eq_fintype_card, ← hcard_pairs]
    exact Fintype.card_le_of_injective toW' hinj
  · -- Upper bound via surjective map `(U, W') ↦ W'`.
    let AllPairs := Σ U : {U : OddFlag F k // Interleaves W U}, {W' : EvenFlag F k // Interleaves W' U.1}
    let proj : AllPairs → {W' : EvenFlag F k // flagRel W W'} := fun p =>
      ⟨p.2.1, ⟨p.1.1, p.1.2, p.2.2⟩⟩
    have hsurj : Function.Surjective proj := by
      rintro ⟨W', U, hWU, hW'U⟩
      exact ⟨⟨⟨U, hWU⟩, ⟨W', hW'U⟩⟩, rfl⟩
    have hcard_all : Fintype.card AllPairs = (Fintype.card F + 1) ^ (2 * k) := by
      rw [Fintype.card_sigma]
      have hterm : ∀ U : {U : OddFlag F k // Interleaves W U},
          Fintype.card {W' : EvenFlag F k // Interleaves W' U.1} = (Fintype.card F + 1) ^ k := fun U => by
        rw [← Nat.card_eq_fintype_card]
        exact card_interleaves_even F U.1
      rw [Finset.sum_congr rfl fun U _ => hterm U, Finset.sum_const, Finset.card_univ, smul_eq_mul,
        ← Nat.card_eq_fintype_card, card_interleaves_odd F W, ← pow_add, two_mul]
    rw [Nat.card_eq_fintype_card, ← hcard_all]
    exact Fintype.card_le_of_surjective proj hsurj

private lemma card_evenFlag_mul_ge (F : Type*) [Field F] [Fintype F] [DecidableEq F] (k : ℕ) :
    Fintype.card F ^ (2 * k ^ 2 + k) ≤ Nat.card (EvenFlag F k) * (Fintype.card F + 1) ^ k := by
  classical
  have : Finite (EvenFlag F k) := finite_evenFlag k
  have : Finite (OddFlag F k) := finite_oddFlag k
  have : Finite (PartialFlag F (2 * k + 1) (2 * k + 1)) := finite_partialFlag (2 * k + 1) (2 * k + 1)
  have : Fintype (EvenFlag F k) := Fintype.ofFinite _
  have : Fintype (OddFlag F k) := Fintype.ofFinite _
  have : Fintype (PartialFlag F (2 * k + 1) (2 * k + 1)) := Fintype.ofFinite _
  let Pairs := Σ W : EvenFlag F k, {U : OddFlag F k // Interleaves W U}
  have hPairs_card : Fintype.card Pairs = Nat.card (EvenFlag F k) * (Fintype.card F + 1) ^ k := by
    rw [Fintype.card_sigma]
    have hterm : ∀ W : EvenFlag F k,
        Fintype.card {U : OddFlag F k // Interleaves W U} = (Fintype.card F + 1) ^ k := fun W => by
      rw [← Nat.card_eq_fintype_card]; exact card_interleaves_odd F W
    rw [Finset.sum_congr rfl fun W _ => hterm W, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      ← Nat.card_eq_fintype_card]
  have hequiv : PartialFlag F (2 * k + 1) (2 * k + 1) ≃ Pairs :=
    { toFun := fun P =>
        ⟨⟨fun i => P.sub ⟨2 * i.val, by have := i.isLt; omega⟩,
          fun _ _ h => P.mono (Fin.le_def.mpr (by dsimp; omega)),
          fun i => by simpa using P.rank ⟨2 * i.val, by have := i.isLt; omega⟩⟩,
         ⟨⟨fun i => P.sub ⟨2 * i.val + 1, by have := i.isLt; omega⟩,
           fun _ _ h => P.mono (Fin.le_def.mpr (by dsimp; omega)),
           fun i => by simpa using P.rank ⟨2 * i.val + 1, by have := i.isLt; omega⟩⟩,
          fun i => ⟨P.mono (Fin.le_def.mpr (by simp)), P.mono (Fin.le_def.mpr (by simp))⟩⟩⟩
      invFun := fun ⟨W, U, hWU⟩ =>
        ⟨fun r => if h : r.val = 2 * k + 1 then ⊤
          else if hp : r.val % 2 = 0 then W.sub ⟨r.val / 2, by have := r.isLt; omega⟩
          else U.sub ⟨r.val / 2, by have := r.isLt; omega⟩,
         by
           intro r1 r2 h12
           by_cases h2 : r2.val = 2 * k + 1
           · simp [h2]
           · have h1 : r1.val ≠ 2 * k + 1 := by omega
             simp only [h1, h2, ↓reduceDIte]
             by_cases hp1 : r1.val % 2 = 0 <;> by_cases hp2 : r2.val % 2 = 0 <;>
               simp only [hp1, hp2, ↓reduceDIte]
             · exact W.mono (by simp [Fin.le_def]; omega)
             · have hle : (⟨r1.val / 2, by have := r1.isLt; omega⟩ : Fin (k + 1)) ≤
                   (⟨r2.val / 2, by have := r2.isLt; omega⟩ : Fin k).castSucc := by
                 simp [Fin.le_def]; omega
               exact (W.mono hle).trans (hWU ⟨r2.val / 2, by have := r2.isLt; omega⟩).1
             · have hle : (⟨r1.val / 2, by have := r1.isLt; omega⟩ : Fin k).succ ≤
                   (⟨r2.val / 2, by have := r2.isLt; omega⟩ : Fin (k + 1)) := by
                 simp [Fin.le_def]; omega
               exact (hWU ⟨r1.val / 2, by have := r1.isLt; omega⟩).2.trans (W.mono hle)
             · exact U.mono (by simp [Fin.le_def]; omega),
         by
           intro r
           by_cases hr : r.val = 2 * k + 1
           · rw [finrank_congr_submodule (B := (⊤ : Submodule F (Fin (2 * k + 1) → F))) (by simp [hr]),
               finrank_top, Module.finrank_fin_fun, hr]
           · by_cases hp : r.val % 2 = 0
             · rw [finrank_congr_submodule (B := W.sub ⟨r.val / 2, by have := r.isLt; omega⟩)
                 (by simp [hr, hp]), W.rank]; dsimp; omega
             · rw [finrank_congr_submodule (B := U.sub ⟨r.val / 2, by have := r.isLt; omega⟩)
                 (by simp [hr, hp]), U.rank]; dsimp; omega⟩
      left_inv := fun P => by
        cases P with | mk sub mono rank =>
          dsimp only
          congr; funext r
          by_cases hr : r.val = 2 * k + 1
          · simp only [hr, ↓reduceDIte]
            exact (Submodule.eq_top_of_finrank_eq (by rw [rank r, hr, Module.finrank_fin_fun])).symm
          · simp only [hr, ↓reduceDIte]
            by_cases hp : r.val % 2 = 0
            · simp only [hp, ↓reduceDIte]; congr 1; apply Fin.ext; simp; omega
            · simp only [hp, ↓reduceDIte]; congr 1; apply Fin.ext; simp; omega
      right_inv := fun ⟨W, U, hWU⟩ => by
        have hpair_ext : ∀ (W1 W2 : EvenFlag F k) (U1 U2 : OddFlag F k)
            (h1 : Interleaves W1 U1) (h2 : Interleaves W2 U2),
            W1 = W2 → U1 = U2 → (⟨W1, ⟨U1, h1⟩⟩ : Pairs) = ⟨W2, ⟨U2, h2⟩⟩ := by
          rintro W1 _ U1 _ h1 h2 rfl rfl; rfl
        dsimp only
        refine hpair_ext _ W _ U _ hWU ?_ ?_
        · cases W with | mk subW monoW rankW =>
            congr; funext i
            have hne : 2 * i.val ≠ 2 * k + 1 := by omega
            have hmod : (2 * i.val) % 2 = 0 := by omega
            simp only [hne, hmod, ↓reduceDIte]
            congr 1; apply Fin.ext; simp
        · cases U with | mk subU monoU rankU =>
            congr; funext i
            have hne : 2 * i.val + 1 ≠ 2 * k + 1 := by have := i.isLt; omega
            have hmod : ¬ ((2 * i.val + 1) % 2 = 0) := by omega
            simp only [hne, hmod, ↓reduceDIte]
            congr 1; apply Fin.ext; dsimp; omega }
  have hpf := card_partialFlag_ge F (2 * k + 1) (2 * k + 1) le_rfl
  rw [Nat.card_congr hequiv, Nat.card_eq_fintype_card, hPairs_card] at hpf
  have hsum_eq : ∑ j ∈ Finset.range (2 * k + 1), (2 * k + 1 - 1 - j) = 2 * k ^ 2 + k := by
    have hgen : ∀ n : ℕ, 2 * ∑ j ∈ Finset.range (n + 1), (n - j) = n * (n + 1) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ']
        simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
        have : 2 * (∑ j ∈ Finset.range (n + 1), (n - j) + (n + 1)) =
            2 * ∑ j ∈ Finset.range (n + 1), (n - j) + 2 * (n + 1) := by ring
        rw [this, ih]
        ring
    have h2k := hgen (2 * k)
    have hsimp : ∑ j ∈ Finset.range (2 * k + 1), (2 * k + 1 - 1 - j) =
        ∑ j ∈ Finset.range (2 * k + 1), (2 * k - j) := by
      refine Finset.sum_congr rfl fun j _ => by omega
    rw [hsimp]
    have hring : 2 * (2 * k ^ 2 + k) = 2 * k * (2 * k + 1) := by ring
    omega
  rwa [hsum_eq] at hpf

/-- Exact length-`k` walk between any two `W, W' : EvenFlag F k` in `flagRel`. -/
private lemma flagRel_chain {F : Type*} [Field F] {k : ℕ} (W W' : EvenFlag F k) :
    ∃ f : Fin (k + 1) → EvenFlag F k,
      f 0 = W ∧ f (Fin.last k) = W' ∧ ∀ j : Fin k, flagRel (f j.castSucc) (f j.succ) := by
  -- Extend `W` and `W'` to complete flags `𝒢` and `ℱ` in `F^(2k+1)`.
  have hext : ∀ E : EvenFlag F k, ∃ 𝒞 : CompleteFlag F (2 * k + 1),
      ∀ i : Fin (k + 1), 𝒞.sub ⟨2 * i.val, by have := i.isLt; omega⟩ = E.sub i := by
    intro E
    have hstep : ∀ i : Fin k, ∃ M : Submodule F (Fin (2 * k + 1) → F),
        E.sub i.castSucc ≤ M ∧ M ≤ E.sub i.succ ∧ Module.finrank F M = 2 * i.val + 1 := fun i => by
      have ⟨M, h1, h2, h3⟩ := exists_subspace_between (E.mono (Fin.castSucc_le_succ i))
        (by rw [E.rank, E.rank]; simp)
      exact ⟨M, h1, h2, by rw [E.rank] at h3; simpa using h3⟩
    choose U hUlo hUhi hUrank using hstep
    refine ⟨⟨fun r => if hr : r.val = 2 * k + 1 then ⊤
        else if hp : r.val % 2 = 0 then E.sub ⟨r.val / 2, by have := r.isLt; omega⟩
        else U ⟨r.val / 2, by have := r.isLt; omega⟩,
      by
        intro r1 r2 h12
        by_cases h2 : r2.val = 2 * k + 1
        · simp [h2]
        · have h1 : r1.val ≠ 2 * k + 1 := by omega
          simp only [h1, h2, ↓reduceDIte]
          by_cases hp1 : r1.val % 2 = 0 <;> by_cases hp2 : r2.val % 2 = 0 <;>
            simp only [hp1, hp2, ↓reduceDIte]
          · exact E.mono (by simp [Fin.le_def]; omega)
          · exact (E.mono (by simp [Fin.le_def]; omega)).trans (hUlo ⟨r2.val / 2, by have := r2.isLt; omega⟩)
          · exact (hUhi ⟨r1.val / 2, by have := r1.isLt; omega⟩).trans (E.mono (by simp [Fin.le_def]; omega))
          · rcases eq_or_lt_of_le (show r1.val / 2 ≤ r2.val / 2 by omega) with heq | hlt
            · have hf : (⟨r1.val / 2, by have := r1.isLt; omega⟩ : Fin k) =
                  ⟨r2.val / 2, by have := r2.isLt; omega⟩ := Fin.ext heq
              rw [hf]
            · exact (hUhi _).trans ((E.mono (Fin.le_def.mpr (by dsimp; omega))).trans (hUlo _)),
      by
        intro r
        by_cases hr : r.val = 2 * k + 1
        · rw [finrank_congr_submodule (B := (⊤ : Submodule F (Fin (2 * k + 1) → F))) (by simp [hr]),
            finrank_top, Module.finrank_fin_fun, hr]
        · by_cases hp : r.val % 2 = 0
          · rw [finrank_congr_submodule (B := E.sub ⟨r.val / 2, by have := r.isLt; omega⟩)
              (by simp [hr, hp]), E.rank]; dsimp; omega
          · rw [finrank_congr_submodule (B := U ⟨r.val / 2, by have := r.isLt; omega⟩)
              (by simp [hr, hp]), hUrank]; dsimp; omega⟩,
      by
        intro i
        have hne : 2 * i.val ≠ 2 * k + 1 := by omega
        have hmod : (2 * i.val) % 2 = 0 := by omega
        simp only [hne, hmod, ↓reduceDIte]
        congr 1; apply Fin.ext; simp⟩
  obtain ⟨𝒢, h𝒢⟩ := hext W
  obtain ⟨ℱ, hℱ⟩ := hext W'
  obtain ⟨v, τ, hv_li, hℱ_eq, h𝒢_eq⟩ := bruhat_basis ℱ 𝒢
  let C (s : ℕ) : CompleteFlag F (2 * k + 1) := flagOfPerm hv_li (oePermSeq (2 * k + 1) s τ)
  let evenOf (𝒞 : CompleteFlag F (2 * k + 1)) : EvenFlag F k :=
    ⟨fun i => 𝒞.sub ⟨2 * i.val, by have := i.isLt; omega⟩,
     fun _ _ h => 𝒞.mono (Fin.le_def.mpr (by dsimp; omega)),
     fun i => by simpa using 𝒞.rank ⟨2 * i.val, by have := i.isLt; omega⟩⟩
  let oddOf (𝒞 : CompleteFlag F (2 * k + 1)) : OddFlag F k :=
    ⟨fun i => 𝒞.sub ⟨2 * i.val + 1, by have := i.isLt; omega⟩,
     fun _ _ h => 𝒞.mono (Fin.le_def.mpr (by dsimp; omega)),
     fun i => by simpa using 𝒞.rank ⟨2 * i.val + 1, by have := i.isLt; omega⟩⟩
  have hC_step : ∀ s : ℕ, ∀ r : Fin (2 * k + 2), r.val % 2 = s % 2 →
      (C (s + 1)).sub r = (C s).sub r := by
    intro s r hr
    dsimp only [C, flagOfPerm]
    congr 1
    ext w
    simp only [Set.mem_ofPred_eq, oePermSeq, Equiv.trans_apply]
    let σ := oeStepPerm (2 * k + 1) s (fun x => (oePermSeq (2 * k + 1) s τ x).val)
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨σ j, (oeSwapIdx_lt_iff _ hr j).mpr hj, rfl⟩
    · rintro ⟨j', hj', rfl⟩
      refine ⟨σ.symm j', ?_, ?_⟩
      · have hiff := oeSwapIdx_lt_iff (fun x => (oePermSeq (2 * k + 1) s τ x).val) hr (σ.symm j')
        change (σ (σ.symm j')).val < r.val ↔ (σ.symm j').val < r.val at hiff
        exact hiff.mp (by simpa using hj')
      · change v ((oePermSeq (2 * k + 1) s τ) j') = v ((oePermSeq (2 * k + 1) s τ) (σ (σ.symm j')))
        simp
  refine ⟨fun j => evenOf (C (2 * j.val)), ?_, ?_, ?_⟩
  · cases W with | mk subW monoW rankW =>
      dsimp only [evenOf]
      congr; funext i
      have h1 := h𝒢 i
      have h2 := h𝒢_eq ⟨2 * i.val, by have := i.isLt; omega⟩
      exact h2.symm.trans h1
  · cases W' with | mk subW' monoW' rankW' =>
      dsimp only [evenOf]
      congr; funext i
      rw [Fin.val_last]
      have heq_step : (C (2 * k)).sub ⟨2 * i.val, by have := i.isLt; omega⟩ =
          (C (2 * k + 1)).sub ⟨2 * i.val, by have := i.isLt; omega⟩ :=
        (hC_step (2 * k) ⟨2 * i.val, by have := i.isLt; omega⟩ (by simp)).symm
      rw [heq_step]
      have h1 := hℱ i
      have h2 := hℱ_eq ⟨2 * i.val, by have := i.isLt; omega⟩
      have hend : oePermSeq (2 * k + 1) (2 * k + 1) τ = 1 := oePermSeq_end (2 * k + 1) τ
      dsimp only [C, flagOfPerm]
      rw [hend]
      simpa using h2.symm.trans h1
  · intro j
    refine ⟨oddOf (C (2 * j.val + 1)), ?_, ?_⟩
    · intro i
      have hsame := hC_step (2 * j.val) ⟨2 * i.val, by have := i.isLt; omega⟩ (by simp)
      have hsame' := hC_step (2 * j.val) ⟨2 * (i.val + 1), by have := i.isLt; omega⟩ (by simp)
      dsimp only [evenOf, oddOf, Fin.val_castSucc, Fin.val_succ]
      rw [← hsame, ← hsame']
      exact ⟨(C (2 * j.val + 1)).mono (Fin.le_def.mpr (by simp)),
        (C (2 * j.val + 1)).mono (Fin.le_def.mpr (by simp))⟩
    · intro i
      have hsame_odd := hC_step (2 * j.val + 1) ⟨2 * i.val + 1, by have := i.isLt; omega⟩ (by simp)
      dsimp only [evenOf, oddOf, Fin.val_castSucc, Fin.val_succ]
      rw [show 2 * (j.val + 1) = 2 * j.val + 1 + 1 by omega, ← hsame_odd]
      exact ⟨(C (2 * j.val + 1 + 1)).mono (Fin.le_def.mpr (by simp)),
        (C (2 * j.val + 1 + 1)).mono (Fin.le_def.mpr (by simp))⟩

private def flagGraph2 (F1 F2 : Type*) [Field F1] [Field F2] (k : ℕ) :
    SimpleGraph ((EvenFlag F1 k × EvenFlag F2 k) × Bool) where
  Adj u v := u.2 ≠ v.2 ∧ flagRel u.1.1 v.1.1 ∧ flagRel u.1.2 v.1.2
  symm := ⟨fun _ _ ⟨hb, h1, h2⟩ => ⟨hb.symm, flagRel_symm h1, flagRel_symm h2⟩⟩
  loopless := ⟨fun _ ⟨hb, _, _⟩ => hb rfl⟩

private lemma flagGraph2_deg_le (F1 F2 : Type*) [Field F1] [Fintype F1] [DecidableEq F1]
    [Field F2] [Fintype F2] [DecidableEq F2] (k : ℕ)
    (u : (EvenFlag F1 k × EvenFlag F2 k) × Bool) :
    ((flagGraph2 F1 F2 k).neighborSet u).ncard ≤
      ((Fintype.card F1 + 1) * (Fintype.card F2 + 1)) ^ (2 * k) := by
  classical
  have : Finite (EvenFlag F1 k) := finite_evenFlag k
  have : Finite (EvenFlag F2 k) := finite_evenFlag k
  have : Fintype (EvenFlag F1 k) := Fintype.ofFinite _
  have : Fintype (EvenFlag F2 k) := Fintype.ofFinite _
  rw [ncard_neighborSet_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  let S1 := Finset.univ.filter (fun W1 : EvenFlag F1 k => flagRel u.1.1 W1)
  let S2 := Finset.univ.filter (fun W2 : EvenFlag F2 k => flagRel u.1.2 W2)
  have hbij : ((flagGraph2 F1 F2 k).neighborFinset u).card = (S1 ×ˢ S2).card := by
    refine Finset.card_bij (fun v _ => v.1) ?_ ?_ ?_
    · intro v hv
      have hadj := (flagGraph2 F1 F2 k).mem_neighborFinset u v |>.mp hv
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.2.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.2.2⟩⟩
    · intro v1 hv1 v2 hv2 heq
      have h1 := ((flagGraph2 F1 F2 k).mem_neighborFinset u v1 |>.mp hv1).1
      have h2 := ((flagGraph2 F1 F2 k).mem_neighborFinset u v2 |>.mp hv2).1
      rcases v1 with ⟨p1, b1⟩; rcases v2 with ⟨p2, b2⟩
      dsimp only at heq h1 h2; subst heq
      cases hb : u.2 <;> cases b1 <;> cases b2 <;> simp_all
    · intro p hp
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
      refine ⟨(p, !u.2), ?_, rfl⟩
      rw [(flagGraph2 F1 F2 k).mem_neighborFinset]
      exact ⟨by dsimp only; cases u.2 <;> decide, (Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩
  rw [hbij, Finset.card_product, mul_pow]
  have hS1 : S1.card ≤ (Fintype.card F1 + 1) ^ (2 * k) := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact (card_flagRel_bounds F1 u.1.1).2
  have hS2 : S2.card ≤ (Fintype.card F2 + 1) ^ (2 * k) := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact (card_flagRel_bounds F2 u.1.2).2
  exact Nat.mul_le_mul hS1 hS2

private lemma flagGraph2_edges_ge (F1 F2 : Type*) [Field F1] [Fintype F1] [DecidableEq F1]
    [Field F2] [Fintype F2] [DecidableEq F2] (k : ℕ) :
    ((Fintype.card F1 * Fintype.card F2) ^ (2 * k)) ^ (k + 1) ≤
      (flagGraph2 F1 F2 k).edgeSet.ncard := by
  classical
  have : Finite (EvenFlag F1 k) := finite_evenFlag k
  have : Finite (EvenFlag F2 k) := finite_evenFlag k
  have : Fintype (EvenFlag F1 k) := Fintype.ofFinite _
  have : Fintype (EvenFlag F2 k) := Fintype.ofFinite _
  rw [ncard_edgeSet_eq_card_edgeFinset]
  have hhand := (flagGraph2 F1 F2 k).sum_degrees_eq_twice_card_edges
  have hdeg_ge : ∀ u : (EvenFlag F1 k × EvenFlag F2 k) × Bool,
      ((Fintype.card F1 + 1) ^ k * Fintype.card F1 ^ k) *
        ((Fintype.card F2 + 1) ^ k * Fintype.card F2 ^ k) ≤ (flagGraph2 F1 F2 k).degree u := by
    intro u
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    let S1 := Finset.univ.filter (fun W1 : EvenFlag F1 k => flagRel u.1.1 W1)
    let S2 := Finset.univ.filter (fun W2 : EvenFlag F2 k => flagRel u.1.2 W2)
    have hbij : ((flagGraph2 F1 F2 k).neighborFinset u).card = (S1 ×ˢ S2).card := by
      refine Finset.card_bij (fun v _ => v.1) ?_ ?_ ?_
      · intro v hv
        have hadj := (flagGraph2 F1 F2 k).mem_neighborFinset u v |>.mp hv
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.2.1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.2.2⟩⟩
      · intro v1 hv1 v2 hv2 heq
        have h1 := ((flagGraph2 F1 F2 k).mem_neighborFinset u v1 |>.mp hv1).1
        have h2 := ((flagGraph2 F1 F2 k).mem_neighborFinset u v2 |>.mp hv2).1
        rcases v1 with ⟨p1, b1⟩; rcases v2 with ⟨p2, b2⟩
        dsimp only at heq h1 h2; subst heq
        cases hb : u.2 <;> cases b1 <;> cases b2 <;> simp_all
      · intro p hp
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
        refine ⟨(p, !u.2), ?_, rfl⟩
        rw [(flagGraph2 F1 F2 k).mem_neighborFinset]
        exact ⟨by dsimp only; cases u.2 <;> decide, (Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩
    rw [hbij, Finset.card_product]
    have hS1 : (Fintype.card F1 + 1) ^ k * Fintype.card F1 ^ k ≤ S1.card := by
      have h := (card_flagRel_bounds F1 u.1.1).1
      rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
    have hS2 : (Fintype.card F2 + 1) ^ k * Fintype.card F2 ^ k ≤ S2.card := by
      have h := (card_flagRel_bounds F2 u.1.2).1
      rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
    exact Nat.mul_le_mul hS1 hS2
  have hsum_ge : 2 * ((Nat.card (EvenFlag F1 k) * (Fintype.card F1 + 1) ^ k * Fintype.card F1 ^ k) *
      (Nat.card (EvenFlag F2 k) * (Fintype.card F2 + 1) ^ k * Fintype.card F2 ^ k)) ≤
      2 * (flagGraph2 F1 F2 k).edgeFinset.card := by
    rw [← hhand]
    calc 2 * ((Nat.card (EvenFlag F1 k) * (Fintype.card F1 + 1) ^ k * Fintype.card F1 ^ k) *
            (Nat.card (EvenFlag F2 k) * (Fintype.card F2 + 1) ^ k * Fintype.card F2 ^ k))
        = Fintype.card ((EvenFlag F1 k × EvenFlag F2 k) × Bool) *
            (((Fintype.card F1 + 1) ^ k * Fintype.card F1 ^ k) *
              ((Fintype.card F2 + 1) ^ k * Fintype.card F2 ^ k)) := by
          rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_bool,
            Nat.card_eq_fintype_card (α := EvenFlag F1 k),
            Nat.card_eq_fintype_card (α := EvenFlag F2 k)]
          ring
      _ = ∑ _u : (EvenFlag F1 k × EvenFlag F2 k) × Bool,
            (((Fintype.card F1 + 1) ^ k * Fintype.card F1 ^ k) *
              ((Fintype.card F2 + 1) ^ k * Fintype.card F2 ^ k)) := by simp
      _ ≤ ∑ u : (EvenFlag F1 k × EvenFlag F2 k) × Bool, (flagGraph2 F1 F2 k).degree u :=
          Finset.sum_le_sum fun u _ => hdeg_ge u
  have hE1 : Fintype.card F1 ^ (2 * k * (k + 1)) ≤
      Nat.card (EvenFlag F1 k) * (Fintype.card F1 + 1) ^ k * Fintype.card F1 ^ k := by
    have h1 := card_evenFlag_mul_ge F1 k
    have hmul := Nat.mul_le_mul_right (Fintype.card F1 ^ k) h1
    rw [← pow_add] at hmul
    rwa [show 2 * k ^ 2 + k + k = 2 * k * (k + 1) by ring] at hmul
  have hE2 : Fintype.card F2 ^ (2 * k * (k + 1)) ≤
      Nat.card (EvenFlag F2 k) * (Fintype.card F2 + 1) ^ k * Fintype.card F2 ^ k := by
    have h1 := card_evenFlag_mul_ge F2 k
    have hmul := Nat.mul_le_mul_right (Fintype.card F2 ^ k) h1
    rw [← pow_add] at hmul
    rwa [show 2 * k ^ 2 + k + k = 2 * k * (k + 1) by ring] at hmul
  have hprod : ((Fintype.card F1 * Fintype.card F2) ^ (2 * k)) ^ (k + 1) ≤
      (Nat.card (EvenFlag F1 k) * (Fintype.card F1 + 1) ^ k * Fintype.card F1 ^ k) *
        (Nat.card (EvenFlag F2 k) * (Fintype.card F2 + 1) ^ k * Fintype.card F2 ^ k) := by
    rw [← pow_mul, mul_pow]
    exact Nat.mul_le_mul hE1 hE2
  omega

private lemma edist_le_of_chain {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (z : Fin (n + 1) → V) (hadj : ∀ i : Fin n, G.Adj (z i.castSucc) (z i.succ)) :
    G.edist (z 0) (z (Fin.last n)) ≤ (n : ℕ∞) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep := adj_edist_le_one (hadj 0)
    have htail := ih (fun i => z i.succ) (fun i => hadj i.succ)
    calc G.edist (z 0) (z (Fin.last (n + 1)))
        ≤ G.edist (z 0) (z (0 : Fin (n + 1)).succ) + G.edist (z (0 : Fin (n + 1)).succ) (z (Fin.last (n + 1))) :=
          SimpleGraph.edist_triangle
      _ ≤ 1 + (n : ℕ∞) := add_le_add hstep htail
      _ = ((n + 1 : ℕ) : ℕ∞) := by push_cast; rw [add_comm]

private lemma flagGraph2_not_hasFarEdges (F1 F2 : Type*) [Field F1] [Field F2] (k : ℕ) :
    ¬ HasFarEdges (flagGraph2 F1 F2 k) (k + 1) := by
  rintro ⟨u, v, w, x, huv, hwx, hdist⟩
  obtain ⟨p, hp_mem, hp_b⟩ : ∃ p ∈ ({u, v} : Set _), p.2 = false := by
    cases hu : u.2
    · exact ⟨u, by simp, hu⟩
    · have hv : v.2 = false := by
        have := huv.1; rw [hu] at this; cases hv' : v.2 <;> simp_all
      exact ⟨v, by simp, hv⟩
  let target : Bool := decide (k % 2 = 1)
  obtain ⟨q, hq_mem, hq_b⟩ : ∃ q ∈ ({w, x} : Set _), q.2 = target := by
    by_cases hw : w.2 = target
    · exact ⟨w, by simp, hw⟩
    · have hx : x.2 = target := by
        have := hwx.1; cases hw' : w.2 <;> cases hx' : x.2 <;> cases ht' : target <;> simp_all
      exact ⟨x, by simp, hx⟩
  obtain ⟨f1, hf1_0, hf1_k, hf1_step⟩ := flagRel_chain p.1.1 q.1.1
  obtain ⟨f2, hf2_0, hf2_k, hf2_step⟩ := flagRel_chain p.1.2 q.1.2
  let z : Fin (k + 1) → (EvenFlag F1 k × EvenFlag F2 k) × Bool := fun j =>
    ((f1 j, f2 j), decide (j.val % 2 = 1))
  have hz0 : z 0 = p := by
    ext <;> simp [z, hf1_0, hf2_0, hp_b]
  have hzk : z (Fin.last k) = q := by
    ext <;> simp [z, hf1_k, hf2_k, hq_b, target]
  have hz_adj : ∀ j : Fin k, (flagGraph2 F1 F2 k).Adj (z j.castSucc) (z j.succ) := fun j => by
    refine ⟨?_, hf1_step j, hf2_step j⟩
    dsimp only [z, Fin.val_castSucc, Fin.val_succ]
    intro heq
    have hiff := decide_eq_decide.mp heq
    omega
  have hed : (flagGraph2 F1 F2 k).edist p q ≤ (k : ℕ∞) := by
    rw [← hz0, ← hzk]
    exact edist_le_of_chain z hz_adj
  have hge : ((k + 1 : ℕ) : ℕ∞) ≤ (flagGraph2 F1 F2 k).edist p q := hdist p hp_mem q hq_mem
  exact absurd (ENat.natCast_le_natCast.mp (hge.trans hed)) (by omega)

private lemma bernoulli_sub_pow {a : ℝ} (_ha0 : 0 ≤ a) (ha1 : a ≤ 1) (N : ℕ) :
    1 - (N : ℝ) * a ≤ (1 - a) ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [pow_succ]
    have h1a : 0 ≤ 1 - a := by linarith
    calc 1 - ((N + 1 : ℕ) : ℝ) * a
        ≤ (1 - (N : ℝ) * a) * (1 - a) := by
          push_cast
          nlinarith [mul_nonneg (Nat.cast_nonneg N) (sq_nonneg a)]
      _ ≤ (1 - a) ^ N * (1 - a) := mul_le_mul_of_nonneg_right ih h1a

end LowerLiminf

/--
For every fixed $t\geq 2$, $\liminf_{d\to\infty} h_t(d)/d^t \geq 1$ [CvBK26, Corollary 1.2]. This
confirms, in a strong form, the conjecture of [CCJK22] that $h_t(d)\geq (1-o(1))d^t$ for
infinitely many $d$.
-/
theorem erdos_934.variants.lower_liminf :
    ∀ t : ℕ, 2 ≤ t → ∀ ε > (0 : ℝ), ∀ᶠ d : ℕ in atTop,
      (1 - ε) * (d : ℝ) ^ t ≤ (h t d : ℝ) := by
  intro t ht ε hε
  let k : ℕ := t - 1
  have hk_pos : 1 ≤ k := by omega
  have ht_eq : k + 1 = t := by omega
  let N : ℕ := 2 * k * t
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by dsimp only [N]; positivity)
  let η : ℝ := min (1 / 4) (ε / (3 * (N : ℝ)))
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_le : η ≤ 1 / 4 := min_le_left _ _
  have hη_eps : 3 * (N : ℝ) * η ≤ ε := by
    have h1 : η ≤ ε / (3 * (N : ℝ)) := min_le_right _ _
    have h2 := (le_div_iff₀ (show (0 : ℝ) < 3 * (N : ℝ) by positivity)).mp h1
    linarith
  obtain ⟨M0, hM0⟩ := exists_nat_gt (1 / η)
  let M : ℕ := max M0 1
  have hM_pos : 1 ≤ M := le_max_right _ _
  have h2M_inv : 1 / (2 : ℝ) ^ M ≤ η := by
    have hM_le_pow : (M : ℝ) ≤ (2 : ℝ) ^ M := by
      exact_mod_cast (Nat.lt_two_pow_self (n := M)).le
    have h1 : 1 / η < (M : ℝ) := lt_of_lt_of_le hM0 (Nat.cast_le.mpr (le_max_left _ _))
    rw [div_le_iff₀ (by positivity)]
    have h2 := (div_lt_iff₀ hη_pos).mp h1
    nlinarith
  obtain ⟨X0, hX0⟩ := exists_pow_two_mul_pow_three M hη_pos
  let B : ℝ := max 1 (X0 * (1 + η) ^ 2)
  have hB_ge1 : 1 ≤ B := le_max_left _ _
  have hB_pos : 0 < B := by linarith
  obtain ⟨D0, hD0⟩ := exists_nat_gt (B ^ (2 * k))
  rw [Filter.eventually_atTop]
  refine ⟨D0, fun d hd => ?_⟩
  have hd_gt : B ^ (2 * k) < (d : ℝ) := lt_of_lt_of_le hD0 (Nat.cast_le.mpr hd)
  have hd_pos : (0 : ℝ) < (d : ℝ) := lt_trans (pow_pos hB_pos _) hd_gt
  have h2k_pos : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  let r : ℝ := (d : ℝ) ^ (1 / ((2 * k : ℕ) : ℝ))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hd_pos _
  have hr_pow : r ^ (2 * k) = (d : ℝ) := by
    dsimp only [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le, one_div_mul_cancel h2k_pos.ne', Real.rpow_one]
  have hB_le_r : B ≤ r := by
    have h1 : (B ^ (2 * k)) ^ (1 / ((2 * k : ℕ) : ℝ)) ≤ r :=
      Real.rpow_le_rpow (pow_nonneg hB_pos.le _) hd_gt.le (by positivity)
    have h2 : (B ^ (2 * k)) ^ (1 / ((2 * k : ℕ) : ℝ)) = B := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hB_pos.le, mul_one_div_cancel h2k_pos.ne', Real.rpow_one]
    rwa [h2] at h1
  let x : ℝ := r / (1 + η) ^ 2
  have hx_ge : X0 ≤ x := by
    rw [le_div_iff₀ (by positivity)]
    exact (le_max_right (1 : ℝ) _).trans hB_le_r
  obtain ⟨a, b, haM, hbM, hlow_ab, hhi_ab⟩ := hX0 x hx_ge
  have ha_ne : a ≠ 0 := by omega
  have hb_ne : b ≠ 0 := by omega
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  classical
  have hF1_nat : Nat.card (GaloisField 2 a) = 2 ^ a := GaloisField.card 2 a ha_ne
  have hF2_nat : Nat.card (GaloisField 3 b) = 3 ^ b := GaloisField.card 3 b hb_ne
  have : Finite (GaloisField 2 a) := Nat.finite_of_card_ne_zero (by rw [hF1_nat]; positivity)
  have : Finite (GaloisField 3 b) := Nat.finite_of_card_ne_zero (by rw [hF2_nat]; positivity)
  have : Fintype (GaloisField 2 a) := Fintype.ofFinite _
  have : Fintype (GaloisField 3 b) := Fintype.ofFinite _
  have hF1 : Fintype.card (GaloisField 2 a) = 2 ^ a := by
    rw [← Nat.card_eq_fintype_card]; exact hF1_nat
  have hF2 : Fintype.card (GaloisField 3 b) = 3 ^ b := by
    rw [← Nat.card_eq_fintype_card]; exact hF2_nat
  let q1 : ℕ := 2 ^ a
  let q2 : ℕ := 3 ^ b
  have hq1_pos : (0 : ℝ) < (q1 : ℝ) := by dsimp only [q1]; positivity
  have hq2_pos : (0 : ℝ) < (q2 : ℝ) := by dsimp only [q2]; positivity
  have hq1_inv : 1 / (q1 : ℝ) ≤ η := by
    have hpow : (2 : ℝ) ^ M ≤ (q1 : ℝ) := by
      dsimp only [q1]; exact_mod_cast Nat.pow_le_pow_right (by omega) haM
    exact (one_div_le_one_div_of_le (by positivity) hpow).trans h2M_inv
  have hq2_inv : 1 / (q2 : ℝ) ≤ η := by
    have hpow : (2 : ℝ) ^ M ≤ (q2 : ℝ) := by
      dsimp only [q2]
      exact_mod_cast (Nat.pow_le_pow_left (by omega : 2 ≤ 3) M).trans
        (Nat.pow_le_pow_right (by omega) hbM)
    exact (one_div_le_one_div_of_le (by positivity) hpow).trans h2M_inv
  -- Degree bound: `((q1 + 1) * (q2 + 1)) ^ (2 * k) ≤ d`.
  have hdeg_le : ((q1 + 1) * (q2 + 1)) ^ (2 * k) ≤ d := by
    suffices hR : (((q1 + 1) * (q2 + 1) : ℕ) : ℝ) ^ (2 * k) ≤ (d : ℝ) by exact_mod_cast hR
    have h1 : (q1 : ℝ) + 1 ≤ (q1 : ℝ) * (1 + η) := by
      have := (div_le_iff₀ hq1_pos).mp hq1_inv; linarith
    have h2 : (q2 : ℝ) + 1 ≤ (q2 : ℝ) * (1 + η) := by
      have := (div_le_iff₀ hq2_pos).mp hq2_inv; linarith
    have hbase : (((q1 + 1) * (q2 + 1) : ℕ) : ℝ) ≤ r := by
      push_cast
      have hprod_le : (q1 : ℝ) * (q2 : ℝ) ≤ x := by simpa [q1, q2] using hhi_ab
      calc ((q1 : ℝ) + 1) * ((q2 : ℝ) + 1)
          ≤ ((q1 : ℝ) * (1 + η)) * ((q2 : ℝ) * (1 + η)) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = ((q1 : ℝ) * (q2 : ℝ)) * (1 + η) ^ 2 := by ring
        _ ≤ x * (1 + η) ^ 2 := mul_le_mul_of_nonneg_right hprod_le (by positivity)
        _ = r := div_mul_cancel₀ r (by positivity)
    calc (((q1 + 1) * (q2 + 1) : ℕ) : ℝ) ^ (2 * k) ≤ r ^ (2 * k) :=
          pow_le_pow_left₀ (by positivity) hbase (2 * k)
      _ = (d : ℝ) := hr_pow
  have : Finite (EvenFlag (GaloisField 2 a) k) := finite_evenFlag k
  have : Finite (EvenFlag (GaloisField 3 b) k) := finite_evenFlag k
  have hlow_nat : (flagGraph2 (GaloisField 2 a) (GaloisField 3 b) k).edgeSet.ncard + 1 ≤ h t d := by
    rw [← ht_eq]
    refine le_h_of_graph_finite (flagGraph2 (GaloisField 2 a) (GaloisField 3 b) k)
      (t := k + 1) (d := d) (by omega) ?_ (flagGraph2_not_hasFarEdges _ _ k)
    intro u
    exact (flagGraph2_deg_le (GaloisField 2 a) (GaloisField 3 b) k u).trans
      (by rw [hF1, hF2]; exact hdeg_le)
  have hedge_nat : ((q1 * q2) ^ (2 * k)) ^ t ≤ h t d := by
    have hge := flagGraph2_edges_ge (GaloisField 2 a) (GaloisField 3 b) k
    rw [hF1, hF2, ht_eq] at hge
    dsimp only [q1, q2]
    omega
  have hedge_R : (((q1 : ℝ) * (q2 : ℝ)) ^ (2 * k)) ^ t ≤ (h t d : ℝ) := by
    exact_mod_cast hedge_nat
  have hfrac_ge : 1 - 3 * η ≤ (1 - η) / (1 + η) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have hdiff : (1 - η) - (1 - 3 * η) * (1 + η) ^ 2 = η ^ 2 * (5 + 3 * η) := by ring
    have hnn : 0 ≤ η ^ 2 * (5 + 3 * η) := mul_nonneg (sq_nonneg η) (by linarith)
    linarith
  have hq_ge : (1 - 3 * η) * r ≤ (q1 : ℝ) * (q2 : ℝ) := by
    have h1 : (1 - η) * x ≤ (q1 : ℝ) * (q2 : ℝ) := by simpa [q1, q2] using hlow_ab
    have h2 : (1 - η) * x = ((1 - η) / (1 + η) ^ 2) * r := by dsimp only [x]; ring
    rw [h2] at h1
    exact (mul_le_mul_of_nonneg_right hfrac_ge hr_pos.le).trans h1
  have hpow_ge : (1 - 3 * η) ^ N * (d : ℝ) ^ t ≤ (((q1 : ℝ) * (q2 : ℝ)) ^ (2 * k)) ^ t := by
    rw [← pow_mul]
    have h1 : ((1 - 3 * η) * r) ^ N ≤ ((q1 : ℝ) * (q2 : ℝ)) ^ N :=
      pow_le_pow_left₀ (mul_nonneg (by linarith) hr_pos.le) hq_ge N
    have h2 : ((1 - 3 * η) * r) ^ N = (1 - 3 * η) ^ N * (d : ℝ) ^ t := by
      rw [mul_pow]
      congr 1
      dsimp only [N]
      rw [pow_mul, hr_pow]
    rwa [h2] at h1
  have hbern : 1 - ε ≤ (1 - 3 * η) ^ N := by
    have hb := bernoulli_sub_pow (a := 3 * η) (by linarith) (by linarith) N
    linarith [show (N : ℝ) * (3 * η) = 3 * (N : ℝ) * η by ring]
  calc (1 - ε) * (d : ℝ) ^ t
      ≤ (1 - 3 * η) ^ N * (d : ℝ) ^ t :=
        mul_le_mul_of_nonneg_right hbern (pow_nonneg hd_pos.le t)
    _ ≤ (((q1 : ℝ) * (q2 : ℝ)) ^ (2 * k)) ^ t := hpow_ge
    _ ≤ (h t d : ℝ) := hedge_R

/--
The same authors prove that, if $t$ is large, then there are infinitely many $d$ such that
$h_t(d) \geq 0.629^td^t$. See [CCJK22, Proposition 5].
-/
theorem erdos_934.variants.lower_large_t :
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
      ∃ᶠ d : ℕ in atTop, ((629 : ℝ) / 1000) ^ t * (d : ℝ) ^ t ≤ (h t d : ℝ) := by
  refine ⟨2, fun t ht => ?_⟩
  have hε : (0 : ℝ) < 1 - (629 : ℝ) / 1000 := by norm_num
  have hev := erdos_934.variants.lower_liminf t ht (1 - (629 : ℝ) / 1000) hε
  refine hev.frequently.mono fun d hd => ?_
  have hpow : ((629 : ℝ) / 1000) ^ t ≤ (629 : ℝ) / 1000 := by
    calc ((629 : ℝ) / 1000) ^ t ≤ ((629 : ℝ) / 1000) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = (629 : ℝ) / 1000 := pow_one _
  calc ((629 : ℝ) / 1000) ^ t * (d : ℝ) ^ t
      ≤ ((629 : ℝ) / 1000) * (d : ℝ) ^ t :=
        mul_le_mul_of_nonneg_right hpow (pow_nonneg (Nat.cast_nonneg d) t)
    _ = (1 - (1 - (629 : ℝ) / 1000)) * (d : ℝ) ^ t := by ring
    _ ≤ (h t d : ℝ) := hd

end Erdos934
