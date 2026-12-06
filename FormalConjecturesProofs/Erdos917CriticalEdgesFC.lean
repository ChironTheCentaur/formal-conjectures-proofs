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
public import FormalConjecturesProofs.Erdos1032SimonovitsToftFC

/-!
# Erdős Problem 917: Maximum Number of Edges in `k`-Critical Graphs

Clean-room formalizations of five theorems from `FormalConjectures/ErdosProblems/917.lean`:
- `Erdos917.erdos_917.parts.i` (Toft 1970): quadratic lower bound `f_k(n) ≥ c n²` for all `k ≥ 4`.
- `Erdos917.erdos_917.variants.lower_construction` (Toft 1970 / Stiebitz 1987):
  infinitely often lower bound with `delta k ∈ {0, 1/7, 24/69}` for all `k ≥ 6`.
- `Erdos917.erdos_917.variants.not_asymptotic`: disproof of the conjectured asymptotic for `3 ∤ k`.
- `Erdos917.erdos_917.parts.iii`: disproof of the universal asymptotic conjecture for `k ≥ 6`.
- `Erdos917.erdos_917.variants.stiebitz_upper` (Stiebitz 1987):
  strict Turán upper bound `f_k(n) < ex(n; K_{k-1})` for all `k ≥ 4` and sufficiently large `n`.
-/

set_option autoImplicit false

open Filter Asymptotics

@[expose] public section

namespace Erdos917

def IsKCritical {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  G.IsCritical k ∧ ∀ e ∈ G.edgeSet, G.IsCriticalEdge e

noncomputable def f (k n : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ G : SimpleGraph (Fin n), IsKCritical G k ∧ G.edgeSet.ncard = m}

noncomputable def conjecturedValue (k n : ℕ) : ℝ :=
  1 / 2 * (1 - 1 / ((k / 3 : ℕ) : ℝ)) * (n : ℝ) ^ 2

noncomputable def delta (k : ℕ) : ℝ :=
  if k % 3 = 0 then 0 else if k % 3 = 1 then 1 / 7 else 24 / 69

end Erdos917

end

namespace Erdos917

/-! ### Section 1: General `IsKCritical` and Graph Infrastructure -/

private lemma IsKCritical.chromaticNumber_eq {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (h : IsKCritical G k) : G.chromaticNumber = k :=
  h.1.1

private lemma IsKCritical.colorable {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (h : IsKCritical G k) : G.Colorable k :=
  SimpleGraph.chromaticNumber_le_iff_colorable.mp h.1.1.le

private lemma IsKCritical.not_colorable_pred {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hk : 1 ≤ k) (h : IsKCritical G k) : ¬ G.Colorable (k - 1) := by
  intro hc
  have hle : G.chromaticNumber ≤ (k - 1 : ℕ) := hc.chromaticNumber_le
  rw [h.1.1] at hle
  have hle' : k ≤ k - 1 := Nat.cast_le.mp hle
  omega

private lemma IsKCritical.deleteEdge_colorable {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hk : 1 ≤ k) (h : IsKCritical G k) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    (G.deleteEdges {e}).Colorable (k - 1) := by
  have hlt : (G.deleteEdges {e}).chromaticNumber < G.chromaticNumber := h.2 e he
  rw [h.1.1] at hlt
  have hle : (G.deleteEdges {e}).chromaticNumber ≤ ((k - 1 : ℕ) : ℕ∞) := by
    have h1 : (k : ℕ∞) = ((k - 1 : ℕ) : ℕ∞) + 1 := by
      norm_cast
      omega
    rw [h1] at hlt
    exact Order.le_of_lt_add_one hlt
  exact SimpleGraph.chromaticNumber_le_iff_colorable.mp hle

private lemma IsKCritical.deleteVert_colorable {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hk : 1 ≤ k) (h : IsKCritical G k) (v : V) :
    ∃ c : {x : V // x ≠ v} → Fin (k - 1),
      ∀ {x y : {x : V // x ≠ v}}, G.Adj x.1 y.1 → c x ≠ c y := by
  have hlt : ((⊤ : G.Subgraph).deleteVerts {v}).coe.chromaticNumber <
      (⊤ : G.Subgraph).coe.chromaticNumber := h.1.2 v
  rw [SimpleGraph.chromaticNumber_congr SimpleGraph.Subgraph.topIso, h.1.1] at hlt
  have hle : ((⊤ : G.Subgraph).deleteVerts {v}).coe.chromaticNumber ≤ ((k - 1 : ℕ) : ℕ∞) := by
    have h1 : (k : ℕ∞) = ((k - 1 : ℕ) : ℕ∞) + 1 := by
      norm_cast
      omega
    rw [h1] at hlt
    exact Order.le_of_lt_add_one hlt
  obtain ⟨c⟩ := SimpleGraph.chromaticNumber_le_iff_colorable.mp hle
  refine ⟨fun x => c ⟨x.1, by simp [x.2]⟩, fun {x y} hxy => c.valid ?_⟩
  simp [hxy, x.2, y.2]

private lemma isKCritical_of_edge_colorable {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hk : 2 ≤ k) (hnc : ¬ G.Colorable (k - 1))
    (he : ∀ e ∈ G.edgeSet, (G.deleteEdges {e}).Colorable (k - 1))
    (hdeg : ∀ v : V, ∃ w : V, G.Adj v w) :
    IsKCritical G k := by
  classical
  have hck : G.Colorable k := by
    rcases isEmpty_or_nonempty V with hV | ⟨⟨a⟩⟩
    · exact ⟨SimpleGraph.Coloring.mk (fun x => isEmptyElim x) (fun {x} => isEmptyElim x)⟩
    · obtain ⟨b, hab⟩ := hdeg a
      obtain ⟨c⟩ := he s(a, b) (G.mem_edgeSet.mpr hab)
      refine ⟨SimpleGraph.Coloring.mk
        (fun x => if x = a then ⟨k - 1, by omega⟩ else ⟨(c x).val, by omega⟩)
        (fun {x y} hxy => ?_)⟩
      by_cases hx : x = a
      · have hy : y ≠ a := fun h => G.ne_of_adj hxy (hx.trans h.symm)
        simp only [hx, ↓reduceIte, hy, ne_eq, Fin.mk.injEq]
        have := (c y).isLt
        omega
      · by_cases hy : y = a
        · simp only [hx, ↓reduceIte, hy, ne_eq, Fin.mk.injEq]
          have := (c x).isLt
          omega
        · simp only [hx, ↓reduceIte, hy, ne_eq, Fin.mk.injEq]
          have hne : c x ≠ c y := by
            apply c.valid
            rw [SimpleGraph.deleteEdges_adj]
            refine ⟨hxy, ?_⟩
            simp only [Set.mem_singleton_iff, Sym2.eq_iff]
            tauto
          exact fun h => hne (Fin.ext h)
  have hχ : G.chromaticNumber = k := by
    apply le_antisymm hck.chromaticNumber_le
    have hgt : ((k - 1 : ℕ) : ℕ∞) < G.chromaticNumber := by
      by_contra hle
      push Not at hle
      exact hnc (SimpleGraph.chromaticNumber_le_iff_colorable.mp hle)
    have h1 : (k : ℕ∞) = ((k - 1 : ℕ) : ℕ∞) + 1 := by
      norm_cast
      omega
    rw [h1]
    exact Order.add_one_le_of_lt hgt
  refine ⟨⟨hχ, fun v => ?_⟩, fun e he' => ?_⟩
  · show ((⊤ : G.Subgraph).deleteVerts {v}).coe.chromaticNumber <
        (⊤ : G.Subgraph).coe.chromaticNumber
    rw [SimpleGraph.chromaticNumber_congr SimpleGraph.Subgraph.topIso, hχ]
    obtain ⟨w, hvw⟩ := hdeg v
    obtain ⟨c⟩ := he s(v, w) (G.mem_edgeSet.mpr hvw)
    have hcol : ((⊤ : G.Subgraph).deleteVerts {v}).coe.Colorable (k - 1) :=
      ⟨SimpleGraph.Coloring.mk
        (fun y => c y.1)
        fun {y z} hyz => by
          simp only [SimpleGraph.Subgraph.coe_adj, SimpleGraph.Subgraph.deleteVerts_adj,
            SimpleGraph.Subgraph.verts_top, Set.mem_univ, Set.mem_singleton_iff, true_and,
            SimpleGraph.Subgraph.top_adj] at hyz
          apply c.valid
          rw [SimpleGraph.deleteEdges_adj]
          refine ⟨hyz.2.2, ?_⟩
          simp only [Set.mem_singleton_iff, Sym2.eq_iff]
          tauto⟩
    exact lt_of_le_of_lt hcol.chromaticNumber_le (by exact_mod_cast (show k - 1 < k by omega))
  · show (G.deleteEdges {e}).chromaticNumber < G.chromaticNumber
    rw [hχ]
    exact lt_of_le_of_lt (he e he').chromaticNumber_le (by exact_mod_cast (show k - 1 < k by omega))

private lemma IsKCritical.congr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (h : IsKCritical G k) (e : G ≃g H) : IsKCritical H k := by
  have hχ : H.chromaticNumber = k := by
    rw [SimpleGraph.chromaticNumber_congr e.symm, h.1.1]
  refine ⟨⟨hχ, fun w => ?_⟩, fun f hf => ?_⟩
  · show ((⊤ : H.Subgraph).deleteVerts {w}).coe.chromaticNumber <
        (⊤ : H.Subgraph).coe.chromaticNumber
    rw [SimpleGraph.chromaticNumber_congr SimpleGraph.Subgraph.topIso, hχ]
    let iso : ((⊤ : H.Subgraph).deleteVerts {w}).coe ≃g
        ((⊤ : G.Subgraph).deleteVerts {e.symm w}).coe :=
      { toFun := fun x => ⟨e.symm x.1, by
          have hx := x.2
          simp only [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top,
            Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and] at hx ⊢
          intro hEq
          exact hx (e.symm.injective hEq)⟩
        invFun := fun x => ⟨e x.1, by
          have hx := x.2
          simp only [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top,
            Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and] at hx ⊢
          intro hEq
          exact hx (e.injective (hEq.trans (e.apply_symm_apply w).symm))⟩
        left_inv := fun x => Subtype.ext (e.apply_symm_apply x.1)
        right_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
        map_rel_iff' := fun {a b} => by
          simp only [SimpleGraph.Subgraph.coe_adj, SimpleGraph.Subgraph.deleteVerts_adj,
            SimpleGraph.Subgraph.verts_top, Set.mem_univ, Set.mem_singleton_iff, true_and,
            SimpleGraph.Subgraph.top_adj]
          have ha : a.1 ≠ w := by
            have := a.2
            simp only [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top,
              Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and] at this
            exact this
          have hb : b.1 ≠ w := by
            have := b.2
            simp only [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top,
              Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and] at this
            exact this
          have ha' : e.symm a.1 ≠ e.symm w := fun h' => ha (e.symm.injective h')
          have hb' : e.symm b.1 ≠ e.symm w := fun h' => hb (e.symm.injective h')
          simp [ha, hb, ha', hb', e.symm.map_rel_iff] }
    rw [SimpleGraph.chromaticNumber_congr iso]
    have hlt : ((⊤ : G.Subgraph).deleteVerts {e.symm w}).coe.chromaticNumber <
        (⊤ : G.Subgraph).coe.chromaticNumber := h.1.2 (e.symm w)
    rw [SimpleGraph.chromaticNumber_congr SimpleGraph.Subgraph.topIso, h.1.1] at hlt
    exact hlt
  · show (H.deleteEdges {f}).chromaticNumber < H.chromaticNumber
    rw [hχ]
    let f' : Sym2 V := Sym2.map e.symm f
    have hf' : f' ∈ G.edgeSet := by
      induction f using Sym2.ind with
      | h x y =>
        show G.Adj (e.symm x) (e.symm y)
        exact e.symm.map_rel_iff.mpr hf
    let iso : H.deleteEdges {f} ≃g G.deleteEdges {f'} :=
      { toEquiv := e.toEquiv.symm
        map_rel_iff' := fun {a b} => by
          simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
          constructor
          · rintro ⟨hab, hne⟩
            refine ⟨e.symm.map_rel_iff.mp hab, fun hEq => hne ?_⟩
            exact congrArg (Sym2.map e.symm) hEq
          · rintro ⟨hab, hne⟩
            refine ⟨e.symm.map_rel_iff.mpr hab, fun hEq => hne ?_⟩
            have h1 : Sym2.map e s(e.symm a, e.symm b) = Sym2.map e f' :=
              congrArg (Sym2.map e) hEq
            simpa [f', Sym2.map_map] using h1 }
    rw [SimpleGraph.chromaticNumber_congr iso]
    have hlt : (G.deleteEdges {f'}).chromaticNumber < G.chromaticNumber := h.2 f' hf'
    rwa [h.1.1] at hlt

private lemma f_set_bddAbove (k n : ℕ) :
    BddAbove {m : ℕ | ∃ G : SimpleGraph (Fin n), IsKCritical G k ∧ G.edgeSet.ncard = m} := by
  refine ⟨Fintype.card (Sym2 (Fin n)), ?_⟩
  rintro m ⟨G, _, rfl⟩
  classical
  rw [Set.ncard_eq_toFinset_card' G.edgeSet]
  exact Finset.card_le_univ _

private lemma edgeSet_ncard_eq_card_edgeFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.edgeSet.ncard = G.edgeFinset.card := by
  classical
  rw [Set.ncard_eq_toFinset_card' G.edgeSet]
  congr 1

private lemma le_f_of_isKCritical {V : Type*} [Fintype V] {k n M : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : Fintype.card V = n) (hcrit : IsKCritical G k) (hM : M ≤ G.edgeFinset.card) :
    M ≤ f k n := by
  classical
  let eqv : V ≃ Fin n := Fintype.equivFinOfCardEq hcard
  let G' : SimpleGraph (Fin n) := G.map eqv.toEmbedding
  let iso : G ≃g G' := SimpleGraph.Iso.map eqv G
  have hcrit' : IsKCritical G' k := hcrit.congr iso
  have hedges : G'.edgeSet.ncard = G.edgeFinset.card := by
    rw [edgeSet_ncard_eq_card_edgeFinset G', ← iso.card_edgeFinset_eq]
  exact hM.trans (hedges ▸ le_csSup (f_set_bddAbove k n) ⟨G', hcrit', rfl⟩)

private lemma f_lt_of_forall_lt {k n B : ℕ} (hB : 0 < B)
    (h : ∀ G : SimpleGraph (Fin n), IsKCritical G k → G.edgeSet.ncard < B) :
    f k n < B := by
  set S : Set ℕ := {m : ℕ | ∃ G : SimpleGraph (Fin n), IsKCritical G k ∧ G.edgeSet.ncard = m}
  rcases S.eq_empty_or_nonempty with hS | hS
  · show sSup S < B
    rw [hS, csSup_empty]
    exact hB
  · have hle : sSup S ≤ B - 1 := by
      refine csSup_le hS ?_
      rintro m ⟨G, hG, rfl⟩
      have := h G hG
      omega
    show sSup S < B
    omega

/-! ### Section 2: Complete Graphs, Odd Cycles, Dirac Join, and Hajós Join with `K_4` -/

private lemma isKCritical_completeGraph {m : ℕ} (hm : 1 ≤ m) :
    IsKCritical (⊤ : SimpleGraph (Fin m)) m := by
  classical
  have hχ : (⊤ : SimpleGraph (Fin m)).chromaticNumber = m := by
    simp
  refine ⟨⟨hχ, fun v => ?_⟩, fun e he => ?_⟩
  · show ((⊤ : (⊤ : SimpleGraph (Fin m)).Subgraph).deleteVerts {v}).coe.chromaticNumber <
        (⊤ : (⊤ : SimpleGraph (Fin m)).Subgraph).coe.chromaticNumber
    rw [SimpleGraph.chromaticNumber_congr SimpleGraph.Subgraph.topIso, hχ]
    let H := ((⊤ : (⊤ : SimpleGraph (Fin m)).Subgraph).deleteVerts {v}).coe
    have hcard : Fintype.card ((⊤ : (⊤ : SimpleGraph (Fin m)).Subgraph).deleteVerts {v}).verts =
        m - 1 := by
      have hset : ((⊤ : (⊤ : SimpleGraph (Fin m)).Subgraph).deleteVerts {v}).verts =
          {x : Fin m | x ≠ v} := by
        ext x; simp
      rw [hset, Fintype.card_subtype]
      simp only [Set.mem_ofPred_eq]
      have hfilt : (Finset.univ.filter (fun x : Fin m => x ≠ v)) = Finset.univ.erase v := by
        ext x; simp [and_comm]
      rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
    have hcol : H.Colorable (m - 1) := by
      let eqv := Fintype.equivFinOfCardEq hcard
      exact ⟨SimpleGraph.Coloring.mk eqv fun {a b} hab => eqv.injective.ne (H.ne_of_adj hab)⟩
    exact lt_of_le_of_lt hcol.chromaticNumber_le (by exact_mod_cast (show m - 1 < m by omega))
  · show ((⊤ : SimpleGraph (Fin m)).deleteEdges {e}).chromaticNumber <
        (⊤ : SimpleGraph (Fin m)).chromaticNumber
    rw [hχ]
    induction e using Sym2.ind with
    | h a b =>
      have hab : a ≠ b := (⊤ : SimpleGraph (Fin m)).mem_edgeSet.mp he
      have hcard : Fintype.card {x : Fin m // x ≠ b} = m - 1 := by
        rw [Fintype.card_subtype]
        have hfilt : (Finset.univ.filter (fun x : Fin m => x ≠ b)) = Finset.univ.erase b := by
          ext x; simp [and_comm]
        rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ, Fintype.card_fin]
      let eqv : {x : Fin m // x ≠ b} ≃ Fin (m - 1) := Fintype.equivFinOfCardEq hcard
      let col : Fin m → Fin (m - 1) := fun x =>
        if hx : x = b then eqv ⟨a, hab⟩ else eqv ⟨x, hx⟩
      have hcol : ((⊤ : SimpleGraph (Fin m)).deleteEdges {s(a, b)}).Colorable (m - 1) := by
        refine ⟨SimpleGraph.Coloring.mk col fun {x y} hxy => ?_⟩
        rw [SimpleGraph.deleteEdges_adj] at hxy
        rcases hxy with ⟨hxy_ne, hne_e⟩
        simp only [Set.mem_singleton_iff, Sym2.eq_iff, not_or] at hne_e
        by_cases hx : x = b
        · have hy : y ≠ b := fun h => hxy_ne (hx.trans h.symm)
          have hya : y ≠ a := fun h => hne_e.2 ⟨hx, h⟩
          simp only [col, hx, ↓reduceDIte, hy]
          exact eqv.injective.ne (Subtype.coe_ne_coe.mp hya.symm)
        · by_cases hy : y = b
          · have hxa : x ≠ a := fun h => hne_e.1 ⟨h, hy⟩
            simp only [col, hx, ↓reduceDIte, hy]
            exact eqv.injective.ne (Subtype.coe_ne_coe.mp hxa)
          · simp only [col, hx, ↓reduceDIte, hy]
            exact eqv.injective.ne (Subtype.coe_ne_coe.mp hxy_ne)
      exact lt_of_le_of_lt hcol.chromaticNumber_le (by exact_mod_cast (show m - 1 < m by omega))

/-- Odd cycle on `Fin L` (intended for odd `L ≥ 3`). -/
private def oddCycle (L : ℕ) : SimpleGraph (Fin L) where
  Adj i j := i ≠ j ∧ ((i.val + 1) % L = j.val ∨ (j.val + 1) % L = i.val)
  symm := ⟨fun _ _ h => ⟨h.1.symm, Or.symm h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private instance decRelOddCycle (L : ℕ) : DecidableRel (oddCycle L).Adj :=
  fun i j => inferInstanceAs (Decidable (i ≠ j ∧ ((i.val + 1) % L = j.val ∨ (j.val + 1) % L = i.val)))

private lemma oddCycle_adj_of_succ {L : ℕ} (hL3 : 3 ≤ L) {i j : Fin L}
    (h : (i.val + 1) % L = j.val) : (oddCycle L).Adj i j := by
  refine ⟨fun hEq => ?_, Or.inl h⟩
  subst hEq
  have hi := i.isLt
  by_cases hlt : i.val + 1 < L
  · rw [Nat.mod_eq_of_lt hlt] at h; omega
  · have hEq' : i.val + 1 = L := by omega
    rw [hEq', Nat.mod_self] at h; omega

private lemma oddCycle_not_colorable_two {L : ℕ} (hL3 : 3 ≤ L) (hLodd : L % 2 = 1) :
    ¬ (oddCycle L).Colorable 2 := by
  rintro ⟨c⟩
  have hstep : ∀ t : ℕ, (ht : t < L) →
      (t % 2 = 0 → c ⟨t, ht⟩ = c ⟨0, by omega⟩) ∧
      (t % 2 = 1 → c ⟨t, ht⟩ ≠ c ⟨0, by omega⟩) := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      have ih' := ih (by omega)
      have hadj : (oddCycle L).Adj ⟨t, by omega⟩ ⟨t + 1, ht⟩ :=
        oddCycle_adj_of_succ hL3 (Nat.mod_eq_of_lt ht)
      have hne : c ⟨t, by omega⟩ ≠ c ⟨t + 1, ht⟩ := c.valid hadj
      rcases Nat.mod_two_eq_zero_or_one t with h0 | h1
      · refine ⟨fun h => by omega, fun _ => ?_⟩
        rw [ih'.1 h0] at hne
        exact hne.symm
      · refine ⟨fun _ => ?_, fun h => by omega⟩
        have hne0 := ih'.2 h1
        have hlt1 := (c ⟨t, by omega⟩).isLt
        have hlt2 := (c ⟨t + 1, ht⟩).isLt
        have hlt3 := (c ⟨0, by omega⟩).isLt
        apply Fin.ext
        have : (c ⟨t, by omega⟩).val ≠ (c ⟨t + 1, ht⟩).val := fun h => hne (Fin.ext h)
        have : (c ⟨t, by omega⟩).val ≠ (c ⟨0, by omega⟩).val := fun h => hne0 (Fin.ext h)
        omega
  have hlast : c ⟨L - 1, by omega⟩ = c ⟨0, by omega⟩ :=
    (hstep (L - 1) (by omega)).1 (by omega)
  have hwrap_eq : (⟨L - 1, by omega⟩ : Fin L).val + 1 = L := by dsimp; omega
  have hwrap : (oddCycle L).Adj ⟨L - 1, by omega⟩ ⟨0, by omega⟩ :=
    oddCycle_adj_of_succ hL3 (by rw [hwrap_eq, Nat.mod_self])
  exact c.valid hwrap hlast

/-- Helper: cyclic distance mod `L` advances by 1 along a directed cycle edge. -/
private lemma cycDist_succ {L : ℕ} (hL3 : 3 ≤ L) (i₀ i j : Fin L)
    (hij : (i.val + 1) % L = j.val) :
    (j.val + L - i₀.val) % L = ((i.val + L - i₀.val) % L + 1) % L := by
  have hi := i.isLt; have hj := j.isLt; have hi0 := i₀.isLt
  rw [← hij]
  have hstep : (i.val + 1) % L + L - i₀.val = (i.val + L - i₀.val) + 1 ∨
      (i.val + 1) % L + L - i₀.val + L = (i.val + L - i₀.val) + 1 := by
    by_cases hlt : i.val + 1 < L
    · rw [Nat.mod_eq_of_lt hlt]; left; omega
    · have hEq : i.val + 1 = L := by omega
      rw [hEq, Nat.mod_self]; right; omega
  rcases hstep with h1 | h1
  · rw [h1, Nat.add_mod, Nat.mod_eq_of_lt (show 1 < L by omega)]
  · rw [← Nat.add_mod_right ((i.val + 1) % L + L - i₀.val) L, h1, Nat.add_mod,
      Nat.mod_eq_of_lt (show 1 < L by omega)]

private lemma cycDist_eq_zero_iff {L : ℕ} (i₀ i : Fin L) :
    (i.val + L - i₀.val) % L = 0 ↔ i = i₀ := by
  have hi := i.isLt; have hi0 := i₀.isLt
  constructor
  · intro h
    apply Fin.ext
    by_cases hle : i₀.val ≤ i.val
    · have : i.val + L - i₀.val = (i.val - i₀.val) + L := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h
      omega
    · rw [Nat.mod_eq_of_lt (by omega)] at h
      omega
  · intro h
    subst h
    have : i.val + L - i.val = L := by omega
    rw [this, Nat.mod_self]

/-- Colouring of `oddCycle L` assigning `a` to `i₀` and alternating `b, c` on the rest. -/
private lemma oddCycle_color_special {L : ℕ} (hL3 : 3 ≤ L) (hLodd : L % 2 = 1)
    {α : Type*} (i₀ : Fin L) (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ col : Fin L → α,
      col i₀ = a ∧
      (∀ i, i ≠ i₀ → col i = b ∨ col i = c) ∧
      ∀ i j, (oddCycle L).Adj i j → col i ≠ col j := by
  let dist : Fin L → ℕ := fun i => (i.val + L - i₀.val) % L
  let col : Fin L → α := fun i =>
    if dist i = 0 then a else if dist i % 2 = 1 then b else c
  have hdist_lt : ∀ i, dist i < L := fun i => Nat.mod_lt _ (by omega)
  have hstep_ne : ∀ i j : Fin L, (i.val + 1) % L = j.val → col i ≠ col j := by
    intro i j hij
    have hd : dist j = (dist i + 1) % L := cycDist_succ hL3 i₀ i j hij
    have hdi := hdist_lt i
    dsimp [col]
    by_cases h0 : dist i = 0
    · have hdj : dist j = 1 := by rw [hd, h0]; exact Nat.mod_eq_of_lt (by omega)
      simp [h0, hdj, hab]
    · by_cases hlast : dist i = L - 1
      · have hdj : dist j = 0 := by
          rw [hd, hlast]
          have : L - 1 + 1 = L := by omega
          rw [this, Nat.mod_self]
        have heven : dist i % 2 = 0 := by omega
        simp [h0, hdj, heven, hac.symm]
      · have hdj : dist j = dist i + 1 := by
          rw [hd]; exact Nat.mod_eq_of_lt (by omega)
        have hdj0 : dist j ≠ 0 := by omega
        by_cases hp : dist i % 2 = 1
        · have hpj : dist j % 2 = 0 := by omega
          simp [h0, hdj0, hp, hpj, hbc]
        · have hpj : dist j % 2 = 1 := by omega
          simp [h0, hdj0, hp, hpj, hbc.symm]
  refine ⟨col, ?_, ?_, ?_⟩
  · have h0 : dist i₀ = 0 := (cycDist_eq_zero_iff i₀ i₀).mpr rfl
    dsimp [col]
    simp [h0]
  · intro i hi
    dsimp [col]
    have hne0 : dist i ≠ 0 := mt (cycDist_eq_zero_iff i₀ i).mp hi
    simp only [hne0, ↓reduceIte]
    split_ifs <;> simp
  · intro i j hadj
    rcases hadj.2 with h | h
    · exact hstep_ne i j h
    · exact (hstep_ne j i h).symm

/-- Deleting any edge of `oddCycle L` leaves a 2-colorable graph. -/
private lemma oddCycle_deleteEdge_colorable_two {L : ℕ} (hL3 : 3 ≤ L) (hLodd : L % 2 = 1)
    {e : Sym2 (Fin L)} (he : e ∈ (oddCycle L).edgeSet) :
    ((oddCycle L).deleteEdges {e}).Colorable 2 := by
  induction e using Sym2.ind with
  | h u v =>
    have huv : (oddCycle L).Adj u v := (oddCycle L).mem_edgeSet.mp he
    suffices hdir : ∀ i₀ j₀ : Fin L, (i₀.val + 1) % L = j₀.val →
        ((oddCycle L).deleteEdges {s(i₀, j₀)}).Colorable 2 by
      rcases huv.2 with h | h
      · exact hdir u v h
      · rw [Sym2.eq_swap]; exact hdir v u h
    intro i₀ j₀ hij0
    let dist : Fin L → ℕ := fun i => (i.val + L - i₀.val) % L
    let col : Fin L → Fin 2 := fun i =>
      if dist i = 0 then 0 else if dist i % 2 = 1 then 0 else 1
    have hdist_lt : ∀ i, dist i < L := fun i => Nat.mod_lt _ (by omega)
    have hstep : ∀ i j : Fin L, (i.val + 1) % L = j.val → s(i, j) ≠ s(i₀, j₀) → col i ≠ col j := by
      intro i j hij hne
      have hd : dist j = (dist i + 1) % L := cycDist_succ hL3 i₀ i j hij
      have hdi := hdist_lt i
      have hi_ne : i ≠ i₀ := by
        intro hEq
        subst hEq
        have hj_eq : j = j₀ := Fin.ext (hij.symm.trans hij0)
        subst hj_eq
        exact hne rfl
      have h0 : dist i ≠ 0 := mt (cycDist_eq_zero_iff i₀ i).mp hi_ne
      dsimp [col]
      by_cases hlast : dist i = L - 1
      · have hdj : dist j = 0 := by
          rw [hd, hlast]
          have : L - 1 + 1 = L := by omega
          rw [this, Nat.mod_self]
        have heven : dist i % 2 = 0 := by omega
        simp [h0, hdj, heven]
      · have hdj : dist j = dist i + 1 := by
          rw [hd]; exact Nat.mod_eq_of_lt (by omega)
        have hdj0 : dist j ≠ 0 := by omega
        by_cases hp : dist i % 2 = 1
        · have hpj : dist j % 2 = 0 := by omega
          simp [h0, hdj0, hp, hpj]
        · have hpj : dist j % 2 = 1 := by omega
          simp [h0, hdj0, hp, hpj]
    refine ⟨SimpleGraph.Coloring.mk col fun {x y} hxy => ?_⟩
    rw [SimpleGraph.deleteEdges_adj] at hxy
    rcases hxy with ⟨hadj, hne⟩
    simp only [Set.mem_singleton_iff] at hne
    rcases hadj.2 with h | h
    · exact hstep x y h hne
    · rw [Sym2.eq_swap] at hne
      exact (hstep y x h hne).symm

private lemma isKCritical_oddCycle {L : ℕ} (hL3 : 3 ≤ L) (hLodd : L % 2 = 1) :
    IsKCritical (oddCycle L) 3 := by
  refine isKCritical_of_edge_colorable (by norm_num)
    (oddCycle_not_colorable_two hL3 hLodd)
    (fun e he => oddCycle_deleteEdge_colorable_two hL3 hLodd he)
    (fun i => ⟨⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩, oddCycle_adj_of_succ hL3 rfl⟩)

private lemma oddCycle_card_edgeFinset {L : ℕ} (hL3 : 3 ≤ L) :
    (oddCycle L).edgeFinset.card = L := by
  let nxt : Fin L → Fin L := fun i => ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩
  let g : Fin L → Sym2 (Fin L) := fun i => s(i, nxt i)
  have hgj : Function.Injective g := by
    intro a b hab
    simp only [g, Sym2.eq_iff] at hab
    rcases hab with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact h1
    · exfalso
      have ha := a.isLt; have hb := b.isLt
      have h1v : a.val = (b.val + 1) % L := congrArg Fin.val h1
      have h2v : (a.val + 1) % L = b.val := congrArg Fin.val h2
      by_cases hlt : b.val + 1 < L
      · rw [Nat.mod_eq_of_lt hlt] at h1v
        by_cases hlt2 : a.val + 1 < L
        · rw [Nat.mod_eq_of_lt hlt2] at h2v; omega
        · have : a.val + 1 = L := by omega
          rw [this, Nat.mod_self] at h2v; omega
      · have hEq : b.val + 1 = L := by omega
        rw [hEq, Nat.mod_self] at h1v
        rw [h1v, Nat.mod_eq_of_lt (by omega)] at h2v
        omega
  have himg : Finset.univ.image g = (oddCycle L).edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | h a b =>
      simp only [Finset.mem_image, Finset.mem_univ, true_and, SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_edgeSet]
      constructor
      · rintro ⟨i, hi⟩
        simp only [g, Sym2.eq_iff] at hi
        rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact oddCycle_adj_of_succ hL3 rfl
        · exact (oddCycle_adj_of_succ hL3 rfl).symm
      · intro h
        rcases h.2 with h1 | h1
        · exact ⟨a, by simp [g, nxt, h1]⟩
        · exact ⟨b, by rw [Sym2.eq_swap]; simp [g, nxt, h1]⟩
  rw [← himg, Finset.card_image_of_injective _ hgj, Finset.card_univ, Fintype.card_fin]

/-- Complete join (Dirac join) of two vertex-disjoint simple graphs. -/
private def diracJoin {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :
    SimpleGraph (V ⊕ W) where
  Adj
    | .inl v₁, .inl v₂ => G.Adj v₁ v₂
    | .inr w₁, .inr w₂ => H.Adj w₁ w₂
    | .inl _, .inr _ => True
    | .inr _, .inl _ => True
  symm := ⟨by
    rintro (v₁ | w₁) (v₂ | w₂) h
    · exact h.symm
    · trivial
    · trivial
    · exact h.symm⟩
  loopless := ⟨by
    rintro (v | w) h
    · exact G.loopless.irrefl v h
    · exact H.loopless.irrefl w h⟩

private instance decRelDiracJoin {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] : DecidableRel (diracJoin G H).Adj := by
  rintro (v₁ | w₁) (v₂ | w₂)
  · exact inferInstanceAs (Decidable (G.Adj v₁ v₂))
  · exact isTrue trivial
  · exact isTrue trivial
  · exact inferInstanceAs (Decidable (H.Adj w₁ w₂))

private lemma diracJoin_card_edgeFinset {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj] :
    (diracJoin G H).edgeFinset.card =
      G.edgeFinset.card + H.edgeFinset.card + Fintype.card V * Fintype.card W := by
  classical
  let eG : Finset (Sym2 (V ⊕ W)) := G.edgeFinset.image (Sym2.map Sum.inl)
  let eH : Finset (Sym2 (V ⊕ W)) := H.edgeFinset.image (Sym2.map Sum.inr)
  let eX : Finset (Sym2 (V ⊕ W)) :=
    (Finset.univ ×ˢ Finset.univ).image (fun p : V × W => s(Sum.inl p.1, Sum.inr p.2))
  have hpart : (diracJoin G H).edgeFinset = eG ∪ eH ∪ eX := by
    ext e
    induction e using Sym2.ind with
    | h x y =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_union,
        Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and, eG, eH, eX]
      cases x with
      | inl a =>
        cases y with
        | inl b =>
          constructor
          · intro h; left; left; exact ⟨s(a, b), h, rfl⟩
          · rintro ((⟨e', he', hEq⟩ | ⟨e', he', hEq⟩) | ⟨p, hEq⟩)
            · induction e' using Sym2.ind with
              | h u v =>
                change s(Sum.inl u, Sum.inl v) = s(Sum.inl a, Sum.inl b) at hEq
                simp only [Sym2.eq_iff, Sum.inl.injEq] at hEq
                rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact he'
                · exact he'.symm
            · induction e' using Sym2.ind with
              | h u v =>
                change s(Sum.inr u, Sum.inr v) = s(Sum.inl a, Sum.inl b) at hEq
                simp at hEq
            · simp at hEq
        | inr b =>
          constructor
          · intro _; right; exact ⟨(a, b), rfl⟩
          · intro _; trivial
      | inr a =>
        cases y with
        | inl b =>
          constructor
          · intro _; right; exact ⟨(b, a), Sym2.eq_swap⟩
          · intro _; trivial
        | inr b =>
          constructor
          · intro h; left; right; exact ⟨s(a, b), h, rfl⟩
          · rintro ((⟨e', he', hEq⟩ | ⟨e', he', hEq⟩) | ⟨p, hEq⟩)
            · induction e' using Sym2.ind with
              | h u v =>
                change s(Sum.inl u, Sum.inl v) = s(Sum.inr a, Sum.inr b) at hEq
                simp at hEq
            · induction e' using Sym2.ind with
              | h u v =>
                change s(Sum.inr u, Sum.inr v) = s(Sum.inr a, Sum.inr b) at hEq
                simp only [Sym2.eq_iff, Sum.inr.injEq] at hEq
                rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact he'
                · exact he'.symm
            · simp at hEq
  have hdGH : Disjoint eG eH := by
    rw [Finset.disjoint_left]
    rintro e he1 he2
    rcases Finset.mem_image.mp he1 with ⟨e1, _, rfl⟩
    rcases Finset.mem_image.mp he2 with ⟨e2, _, hEq⟩
    induction e1 using Sym2.ind with
    | h a b =>
      induction e2 using Sym2.ind with
      | h c d =>
        change s(Sum.inr c, Sum.inr d) = s(Sum.inl a, Sum.inl b) at hEq
        simp at hEq
  have hdGX : Disjoint eG eX := by
    rw [Finset.disjoint_left]
    rintro e he1 he2
    rcases Finset.mem_image.mp he1 with ⟨e1, _, rfl⟩
    rcases Finset.mem_image.mp he2 with ⟨p, _, hEq⟩
    induction e1 using Sym2.ind with
    | h a b =>
      change s(Sum.inl p.1, Sum.inr p.2) = s(Sum.inl a, Sum.inl b) at hEq
      simp at hEq
  have hdHX : Disjoint eH eX := by
    rw [Finset.disjoint_left]
    rintro e he1 he2
    rcases Finset.mem_image.mp he1 with ⟨e1, _, rfl⟩
    rcases Finset.mem_image.mp he2 with ⟨p, _, hEq⟩
    induction e1 using Sym2.ind with
    | h a b =>
      change s(Sum.inl p.1, Sum.inr p.2) = s(Sum.inr a, Sum.inr b) at hEq
      simp at hEq
  have hinjG : Function.Injective (Sym2.map (Sum.inl : V → V ⊕ W)) :=
    Sym2.map.injective Sum.inl_injective
  have hinjH : Function.Injective (Sym2.map (Sum.inr : W → V ⊕ W)) :=
    Sym2.map.injective Sum.inr_injective
  have hinjX : Function.Injective (fun p : V × W => s(Sum.inl p.1, Sum.inr p.2)) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ hEq
    simp only [Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false, or_false] at hEq
    exact Prod.ext hEq.1 hEq.2
  rw [hpart, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdGX, hdHX⟩),
    Finset.card_union_of_disjoint hdGH,
    Finset.card_image_of_injective _ hinjG,
    Finset.card_image_of_injective _ hinjH,
    Finset.card_image_of_injective _ hinjX,
    Finset.card_product, Finset.card_univ, Finset.card_univ]

private lemma diracJoin_deleteCross_colorable {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} {k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (hG : IsKCritical G k₁) (hH : IsKCritical H k₂) (u : V) (w : W) :
    ((diracJoin G H).deleteEdges {s(.inl u, .inr w)}).Colorable (k₁ + k₂ - 1) := by
  classical
  obtain ⟨cG, hcG⟩ := hG.deleteVert_colorable hk₁ u
  obtain ⟨cH, hcH⟩ := hH.deleteVert_colorable hk₂ w
  let col : V ⊕ W → Fin (k₁ + k₂ - 1)
    | .inl a => if ha : a = u then ⟨k₁ + k₂ - 2, by omega⟩
                else ⟨(cG ⟨a, ha⟩).val, by have := (cG ⟨a, ha⟩).isLt; omega⟩
    | .inr b => if hb : b = w then ⟨k₁ + k₂ - 2, by omega⟩
                else ⟨(k₁ - 1) + (cH ⟨b, hb⟩).val, by have := (cH ⟨b, hb⟩).isLt; omega⟩
  refine ⟨SimpleGraph.Coloring.mk col fun {a b} hab => ?_⟩
  rw [SimpleGraph.deleteEdges_adj] at hab
  rcases hab with ⟨hadj, hne⟩
  simp only [Set.mem_singleton_iff, Sym2.eq_iff, not_or] at hne
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      by_cases ha : a = u
      · have hb : b ≠ u := fun h => G.ne_of_adj hadj (ha.trans h.symm)
        simp only [col, ha, ↓reduceDIte, hb, ne_eq, Fin.mk.injEq]
        have := (cG ⟨b, hb⟩).isLt; omega
      · by_cases hb : b = u
        · simp only [col, ha, ↓reduceDIte, hb, ne_eq, Fin.mk.injEq]
          have := (cG ⟨a, ha⟩).isLt; omega
        · simp only [col, ha, ↓reduceDIte, hb, ne_eq, Fin.mk.injEq]
          intro hEq; exact hcG (x := ⟨a, ha⟩) (y := ⟨b, hb⟩) hadj (Fin.ext hEq)
    | inr b =>
      by_cases ha : a = u
      · have hb : b ≠ w := fun h => hne.1 ⟨congrArg Sum.inl ha, congrArg Sum.inr h⟩
        simp only [col, ha, ↓reduceDIte, hb, ne_eq, Fin.mk.injEq]
        have := (cH ⟨b, hb⟩).isLt; omega
      · by_cases hb : b = w
        · simp only [col, ha, ↓reduceDIte, hb, ne_eq, Fin.mk.injEq]
          have := (cG ⟨a, ha⟩).isLt; omega
        · simp only [col, ha, ↓reduceDIte, hb, ne_eq, Fin.mk.injEq]
          have := (cG ⟨a, ha⟩).isLt; omega
  | inr a =>
    cases b with
    | inl b =>
      by_cases ha : a = w
      · have hb : b ≠ u := fun h => hne.2 ⟨congrArg Sum.inr ha, congrArg Sum.inl h⟩
        simp only [col, ha, ↓reduceDIte, hb, ne_eq, Fin.mk.injEq]
        have := (cG ⟨b, hb⟩).isLt; omega
      · by_cases hb : b = u
        · simp only [col, ha, ↓reduceDIte, hb, ne_eq, Fin.mk.injEq]
          have := (cH ⟨a, ha⟩).isLt; omega
        · simp only [col, ha, ↓reduceDIte, hb, ne_eq, Fin.mk.injEq]
          have := (cG ⟨b, hb⟩).isLt; omega
    | inr b =>
      by_cases ha : a = w
      · have hb : b ≠ w := fun h => H.ne_of_adj hadj (ha.trans h.symm)
        simp only [col, ha, ↓reduceDIte, hb, ne_eq, Fin.mk.injEq]
        have := (cH ⟨b, hb⟩).isLt; omega
      · by_cases hb : b = w
        · simp only [col, ha, ↓reduceDIte, hb, ne_eq, Fin.mk.injEq]
          have := (cH ⟨a, ha⟩).isLt; omega
        · simp only [col, ha, ↓reduceDIte, hb, ne_eq, Fin.mk.injEq]
          intro hEq; exact hcH (x := ⟨a, ha⟩) (y := ⟨b, hb⟩) hadj (Fin.ext (by omega))

private lemma isKCritical_diracJoin {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (hG : IsKCritical G k₁) (hH : IsKCritical H k₂) :
    IsKCritical (diracJoin G H) (k₁ + k₂) := by
  classical
  have hneV : Nonempty V := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hG.not_colorable_pred hk₁ ⟨SimpleGraph.Coloring.mk isEmptyElim (fun {x} => isEmptyElim x)⟩
  have hneW : Nonempty W := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hH.not_colorable_pred hk₂ ⟨SimpleGraph.Coloring.mk isEmptyElim (fun {x} => isEmptyElim x)⟩
  refine isKCritical_of_edge_colorable (by omega) ?_ ?_ ?_
  · rintro ⟨c⟩
    let S₁ : Finset (Fin (k₁ + k₂ - 1)) := Finset.univ.image (fun v : V => c (.inl v))
    let S₂ : Finset (Fin (k₁ + k₂ - 1)) := Finset.univ.image (fun w : W => c (.inr w))
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro col h1 h2
      rcases Finset.mem_image.mp h1 with ⟨v, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨w, _, hEq⟩
      exact c.valid (show (diracJoin G H).Adj (.inl v) (.inr w) from trivial) hEq.symm
    have hsum : S₁.card + S₂.card ≤ k₁ + k₂ - 1 := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact (Finset.card_le_univ _).trans (by simp)
    have hle : S₁.card ≤ k₁ - 1 ∨ S₂.card ≤ k₂ - 1 := by omega
    rcases hle with h1 | h2
    · apply hG.not_colorable_pred hk₁
      let eqv : {x // x ∈ S₁} ≃ Fin S₁.card := Fintype.equivFinOfCardEq (Fintype.card_coe S₁)
      refine ⟨SimpleGraph.Coloring.mk
        (fun v => ⟨(eqv ⟨c (.inl v), Finset.mem_image_of_mem _ (Finset.mem_univ v)⟩).val,
          lt_of_lt_of_le (eqv _).isLt h1⟩)
        (fun {v₁ v₂} hv => ?_)⟩
      intro hEq
      have hEq' : c (.inl v₁) = c (.inl v₂) :=
        congrArg Subtype.val (eqv.injective (Fin.ext (Fin.mk.inj hEq)))
      exact c.valid (show (diracJoin G H).Adj (.inl v₁) (.inl v₂) from hv) hEq'
    · apply hH.not_colorable_pred hk₂
      let eqv : {x // x ∈ S₂} ≃ Fin S₂.card := Fintype.equivFinOfCardEq (Fintype.card_coe S₂)
      refine ⟨SimpleGraph.Coloring.mk
        (fun w => ⟨(eqv ⟨c (.inr w), Finset.mem_image_of_mem _ (Finset.mem_univ w)⟩).val,
          lt_of_lt_of_le (eqv _).isLt h2⟩)
        (fun {w₁ w₂} hw => ?_)⟩
      intro hEq
      have hEq' : c (.inr w₁) = c (.inr w₂) :=
        congrArg Subtype.val (eqv.injective (Fin.ext (Fin.mk.inj hEq)))
      exact c.valid (show (diracJoin G H).Adj (.inr w₁) (.inr w₂) from hw) hEq'
  · intro e he
    induction e using Sym2.ind with
    | h x y =>
      cases x with
      | inl u =>
        cases y with
        | inl v =>
          have huv : G.Adj u v := (diracJoin G H).mem_edgeSet.mp he
          obtain ⟨cG⟩ := hG.deleteEdge_colorable hk₁ (G.mem_edgeSet.mpr huv)
          obtain ⟨cH⟩ := hH.colorable
          let col : V ⊕ W → Fin (k₁ + k₂ - 1)
            | .inl a => ⟨(cG a).val, by have := (cG a).isLt; omega⟩
            | .inr b => ⟨(k₁ - 1) + (cH b).val, by have := (cH b).isLt; omega⟩
          refine ⟨SimpleGraph.Coloring.mk col fun {a b} hab => ?_⟩
          rw [SimpleGraph.deleteEdges_adj] at hab
          rcases hab with ⟨hadj, hne⟩
          simp only [Set.mem_singleton_iff, Sym2.eq_iff] at hne
          cases a with
          | inl a =>
            cases b with
            | inl b =>
              simp only [col, ne_eq, Fin.mk.injEq]
              have hneG : cG a ≠ cG b := by
                apply cG.valid
                rw [SimpleGraph.deleteEdges_adj]
                refine ⟨hadj, ?_⟩
                simp only [Set.mem_singleton_iff, Sym2.eq_iff]
                rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                · exact hne (Or.inl ⟨rfl, rfl⟩)
                · exact hne (Or.inr ⟨rfl, rfl⟩)
              exact fun h => hneG (Fin.ext h)
            | inr b => simp only [col, ne_eq, Fin.mk.injEq]; have := (cG a).isLt; omega
          | inr a =>
            cases b with
            | inl b => simp only [col, ne_eq, Fin.mk.injEq]; have := (cG b).isLt; omega
            | inr b =>
              simp only [col, ne_eq, Fin.mk.injEq]
              have hneH : cH a ≠ cH b := cH.valid hadj
              intro h; exact hneH (Fin.ext (by omega))
        | inr w =>
          exact diracJoin_deleteCross_colorable hk₁ hk₂ hG hH u w
      | inr w =>
        cases y with
        | inl u =>
          rw [Sym2.eq_swap]
          exact diracJoin_deleteCross_colorable hk₁ hk₂ hG hH u w
        | inr w' =>
          have hww : H.Adj w w' := (diracJoin G H).mem_edgeSet.mp he
          obtain ⟨cG⟩ := hG.colorable
          obtain ⟨cH⟩ := hH.deleteEdge_colorable hk₂ (H.mem_edgeSet.mpr hww)
          let col : V ⊕ W → Fin (k₁ + k₂ - 1)
            | .inl a => ⟨(cG a).val, by have := (cG a).isLt; omega⟩
            | .inr b => ⟨k₁ + (cH b).val, by have := (cH b).isLt; omega⟩
          refine ⟨SimpleGraph.Coloring.mk col fun {a b} hab => ?_⟩
          rw [SimpleGraph.deleteEdges_adj] at hab
          rcases hab with ⟨hadj, hne⟩
          simp only [Set.mem_singleton_iff, Sym2.eq_iff] at hne
          cases a with
          | inl a =>
            cases b with
            | inl b =>
              simp only [col, ne_eq, Fin.mk.injEq]
              have hneG : cG a ≠ cG b := cG.valid hadj
              exact fun h => hneG (Fin.ext h)
            | inr b => simp only [col, ne_eq, Fin.mk.injEq]; have := (cG a).isLt; omega
          | inr a =>
            cases b with
            | inl b => simp only [col, ne_eq, Fin.mk.injEq]; have := (cG b).isLt; omega
            | inr b =>
              simp only [col, ne_eq, Fin.mk.injEq]
              have hneH : cH a ≠ cH b := by
                apply cH.valid
                rw [SimpleGraph.deleteEdges_adj]
                refine ⟨hadj, ?_⟩
                simp only [Set.mem_singleton_iff, Sym2.eq_iff]
                rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                · exact hne (Or.inl ⟨rfl, rfl⟩)
                · exact hne (Or.inr ⟨rfl, rfl⟩)
              intro h; exact hneH (Fin.ext (by omega))
  · rintro (v | w)
    · obtain ⟨w₀⟩ := hneW
      exact ⟨.inr w₀, trivial⟩
    · obtain ⟨v₀⟩ := hneV
      exact ⟨.inl v₀, trivial⟩

/-- Vertex type for the Dirac join of `t + 1` odd cycles of length `L`. -/
private abbrev MultiOddV : ℕ → ℕ → Type
  | 0, L => Fin L
  | t + 1, L => Fin L ⊕ MultiOddV t L

private instance fintypeMultiOddV : ∀ t L, Fintype (MultiOddV t L)
  | 0, L => inferInstanceAs (Fintype (Fin L))
  | t + 1, L => @instFintypeSum _ _ (inferInstanceAs (Fintype (Fin L))) (fintypeMultiOddV t L)

private instance decidableEqMultiOddV : ∀ t L, DecidableEq (MultiOddV t L)
  | 0, L => inferInstanceAs (DecidableEq (Fin L))
  | t + 1, L => @instDecidableEqSum _ _ (inferInstanceAs (DecidableEq (Fin L))) (decidableEqMultiOddV t L)

/-- Dirac join of `t + 1` odd cycles of length `L`. -/
private def multiOddCycle : (t L : ℕ) → SimpleGraph (MultiOddV t L)
  | 0, L => oddCycle L
  | t + 1, L => diracJoin (oddCycle L) (multiOddCycle t L)

private lemma card_multiOddV (t L : ℕ) : Fintype.card (MultiOddV t L) = (t + 1) * L := by
  induction t with
  | zero =>
    change Fintype.card (Fin L) = 1 * L
    simp
  | succ t ih =>
    change Fintype.card (Fin L ⊕ MultiOddV t L) = (t + 1 + 1) * L
    rw [Fintype.card_sum, Fintype.card_fin, ih]
    ring

private lemma isKCritical_multiOddCycle (t : ℕ) {L : ℕ} (hL3 : 3 ≤ L) (hLodd : L % 2 = 1) :
    IsKCritical (multiOddCycle t L) (3 * (t + 1)) := by
  induction t with
  | zero => exact isKCritical_oddCycle hL3 hLodd
  | succ t ih =>
    have h := isKCritical_diracJoin (by norm_num) (by omega)
      (isKCritical_oddCycle hL3 hLodd) ih
    have hEq : 3 + 3 * (t + 1) = 3 * (t + 1 + 1) := by omega
    rwa [hEq] at h

private lemma multiOddCycle_two_mul_edges (t : ℕ) {L : ℕ} (hL3 : 3 ≤ L) :
    2 * (multiOddCycle t L).edgeSet.ncard = (t + 1) * t * L ^ 2 + 2 * (t + 1) * L := by
  classical
  induction t with
  | zero =>
    rw [show multiOddCycle 0 L = oddCycle L from rfl,
      edgeSet_ncard_eq_card_edgeFinset, oddCycle_card_edgeFinset hL3]
    ring
  | succ t ih =>
    rw [show multiOddCycle (t + 1) L = diracJoin (oddCycle L) (multiOddCycle t L) from rfl,
      edgeSet_ncard_eq_card_edgeFinset, diracJoin_card_edgeFinset,
      oddCycle_card_edgeFinset hL3, ← edgeSet_ncard_eq_card_edgeFinset (multiOddCycle t L),
      Fintype.card_fin, card_multiOddV]
    linarith

/-- Hajós join of a 4-critical graph `G` (along edge `u-v`) with `K_4`, adding 3 vertices. -/
private def hajosK4 {V : Type*} (G : SimpleGraph V) (u v : V) : SimpleGraph (V ⊕ Fin 3) where
  Adj
    | .inl x, .inl y => G.Adj x y ∧ s(x, y) ≠ s(u, v)
    | .inl x, .inr j => if j = 0 then x = v else x = u
    | .inr j, .inl x => if j = 0 then x = v else x = u
    | .inr i, .inr j => i ≠ j
  symm := ⟨by
    rintro (x | i) (y | j) h
    · dsimp at h ⊢
      exact ⟨h.1.symm, fun hEq => h.2 (by rwa [Sym2.eq_swap] at hEq)⟩
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    rintro (x | i) h
    · dsimp at h
      exact G.loopless.irrefl x h.1
    · exact h rfl⟩

private lemma hajosK4_ncard_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {u v : V} (_huv : G.Adj u v) :
    G.edgeSet.ncard ≤ (hajosK4 G u v).edgeSet.ncard := by
  classical
  rw [edgeSet_ncard_eq_card_edgeFinset G, edgeSet_ncard_eq_card_edgeFinset (hajosK4 G u v)]
  let fMap : Sym2 V → Sym2 (V ⊕ Fin 3) := fun e =>
    if e = s(u, v) then s(.inl v, .inr 0) else Sym2.map Sum.inl e
  have hsub : G.edgeFinset.image fMap ⊆ (hajosK4 G u v).edgeFinset := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
    rw [SimpleGraph.mem_edgeFinset] at he' ⊢
    by_cases hEq : e' = s(u, v)
    · simp only [fMap, hEq, ↓reduceIte]
      show (hajosK4 G u v).Adj (.inl v) (.inr 0)
      simp [hajosK4]
    · simp only [fMap, hEq, ↓reduceIte]
      induction e' using Sym2.ind with
      | h x y =>
        show (hajosK4 G u v).Adj (.inl x) (.inl y)
        exact ⟨G.mem_edgeSet.mp he', hEq⟩
  have hinj : Set.InjOn fMap G.edgeFinset := by
    intro e₁ _ e₂ _ hEq
    dsimp [fMap] at hEq
    split_ifs at hEq with h1 h2 h2
    · exact h1.trans h2.symm
    · exfalso
      induction e₂ using Sym2.ind with
      | h a b =>
        change s(Sum.inl v, Sum.inr 0) = s(Sum.inl a, Sum.inl b) at hEq
        simp at hEq
    · exfalso
      induction e₁ using Sym2.ind with
      | h a b =>
        change s(Sum.inl a, Sum.inl b) = s(Sum.inl v, Sum.inr 0) at hEq
        simp at hEq
    · exact Sym2.map.injective Sum.inl_injective hEq
  calc G.edgeFinset.card = (G.edgeFinset.image fMap).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (hajosK4 G u v).edgeFinset.card := Finset.card_le_card hsub

private lemma hajosK4_deleteInlInr_colorable {V : Type*}
    {G : SimpleGraph V} (hG : IsKCritical G 4) {u v : V} (huv : G.Adj u v)
    (a : V) (j : Fin 3) (hadj : (hajosK4 G u v).Adj (.inl a) (.inr j)) :
    ((hajosK4 G u v).deleteEdges {s(.inl a, .inr j)}).Colorable 3 := by
  obtain ⟨cG⟩ := hG.deleteEdge_colorable (by norm_num) (G.mem_edgeSet.mpr huv)
  have hcuv : cG u = cG v := by
    by_contra hne
    apply hG.not_colorable_pred (by norm_num)
    refine ⟨SimpleGraph.Coloring.mk cG fun {r s} hrs => ?_⟩
    by_cases hEq : s(r, s) = s(u, v)
    · rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne
      · exact Ne.symm hne
    · apply cG.valid; rw [SimpleGraph.deleteEdges_adj]; exact ⟨hrs, hEq⟩
  have other2 : ∀ c : Fin 3, ∃ p q : Fin 3, p ≠ c ∧ q ≠ c ∧ p ≠ q := by
    intro c; fin_cases c
    · exact ⟨1, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 1, by decide, by decide, by decide⟩
  obtain ⟨p, q, hp, hq, hpq⟩ := other2 (cG u)
  -- Put `cG u` on vertex `j`, and `p, q` on the other two vertices of `Fin 3`!
  -- Specifically, map `t : Fin 3` to `if t = j then cG u else if (t.val + 3 - j.val) % 3 = 1 then p else q`.
  let col3 : Fin 3 → Fin 3 := fun t =>
    if t = j then cG u else if (t.val + 3 - j.val) % 3 = 1 then p else q
  have hcol3_inj : Function.Injective col3 := by
    intro t₁ t₂ hEq
    by_cases h1 : t₁ = j <;> by_cases h2 : t₂ = j
    · exact h1.trans h2.symm
    · exfalso
      simp only [col3, h1, h2, ↓reduceIte] at hEq
      split_ifs at hEq
      · exact hp hEq.symm
      · exact hq hEq.symm
    · exfalso
      simp only [col3, h1, h2, ↓reduceIte] at hEq
      split_ifs at hEq
      · exact hp hEq
      · exact hq hEq
    · simp only [col3, h1, h2, ↓reduceIte] at hEq
      split_ifs at hEq with m1 m2 m2
      · have := t₁.isLt; have := t₂.isLt; have := j.isLt
        apply Fin.ext; omega
      · exact absurd hEq hpq
      · exact absurd hEq hpq.symm
      · have := t₁.isLt; have := t₂.isLt; have := j.isLt
        have ht1 : t₁.val ≠ j.val := fun h => h1 (Fin.ext h)
        have ht2 : t₂.val ≠ j.val := fun h => h2 (Fin.ext h)
        apply Fin.ext; omega
  have hcol3_ne_cu : ∀ t : Fin 3, t ≠ j → col3 t ≠ cG u := by
    intro t ht
    simp only [col3, ht, ↓reduceIte]
    split_ifs
    · exact hp
    · exact hq
  let col : V ⊕ Fin 3 → Fin 3
    | .inl z => cG z
    | .inr t => col3 t
  have ha_eq : a = if j = 0 then v else u := by
    change (if j = 0 then a = v else a = u) at hadj
    split_ifs at hadj ⊢ <;> exact hadj
  refine ⟨SimpleGraph.Coloring.mk col fun {r s} hrs => ?_⟩
  rw [SimpleGraph.deleteEdges_adj] at hrs
  rcases hrs with ⟨hr, hne⟩
  simp only [Set.mem_singleton_iff, Sym2.eq_iff, not_or] at hne
  cases r with
  | inl r =>
    cases s with
    | inl s => apply cG.valid; rw [SimpleGraph.deleteEdges_adj]; exact hr
    | inr t =>
      have hr_eq : r = if t = 0 then v else u := by
        change (if t = 0 then r = v else r = u) at hr
        split_ifs at hr ⊢ <;> exact hr
      have ht_ne : t ≠ j := by
        intro htj; subst htj
        exact hne.1 ⟨congrArg Sum.inl (hr_eq.trans ha_eq.symm), rfl⟩
      have hcr : cG r = cG u := by
        rw [hr_eq]; split_ifs
        · exact hcuv.symm
        · rfl
      show cG r ≠ col3 t
      rw [hcr]
      exact (hcol3_ne_cu t ht_ne).symm
  | inr t =>
    cases s with
    | inl s =>
      have hs_eq : s = if t = 0 then v else u := by
        change (if t = 0 then s = v else s = u) at hr
        split_ifs at hr ⊢ <;> exact hr
      have ht_ne : t ≠ j := by
        intro htj; subst htj
        exact hne.2 ⟨rfl, congrArg Sum.inl (hs_eq.trans ha_eq.symm)⟩
      have hcs : cG s = cG u := by
        rw [hs_eq]; split_ifs
        · exact hcuv.symm
        · rfl
      show col3 t ≠ cG s
      rw [hcs]
      exact hcol3_ne_cu t ht_ne
    | inr t' =>
      exact hcol3_inj.ne hr

private lemma isKCritical_hajosK4 {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (hG : IsKCritical G 4) {u v : V} (huv : G.Adj u v) :
    IsKCritical (hajosK4 G u v) 4 := by
  have hdegG : ∀ x : V, ∃ y : V, G.Adj x y := by
    intro x
    by_contra h
    push Not at h
    obtain ⟨c, hc⟩ := hG.deleteVert_colorable (by norm_num) x
    apply hG.not_colorable_pred (by norm_num)
    refine ⟨SimpleGraph.Coloring.mk
      (fun a => if ha : a = x then 0 else c ⟨a, ha⟩) fun {a b} hab => ?_⟩
    have hax : a ≠ x := fun hEq => h b (hEq ▸ hab)
    have hbx : b ≠ x := fun hEq => h a (hEq ▸ hab.symm)
    simp only [hax, hbx, ↓reduceDIte]
    exact hc (x := ⟨a, hax⟩) (y := ⟨b, hbx⟩) hab
  have other2 : ∀ a : Fin 3, ∃ b c : Fin 3, b ≠ a ∧ c ≠ a ∧ b ≠ c := by
    intro a; fin_cases a
    · exact ⟨1, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 1, by decide, by decide, by decide⟩
  refine isKCritical_of_edge_colorable (by norm_num) ?_ ?_ ?_
  · rintro ⟨c⟩
    have h1 : c (.inl u) ≠ c (.inr 1) := c.valid (show (hajosK4 G u v).Adj (.inl u) (.inr 1) by simp [hajosK4])
    have h2 : c (.inl u) ≠ c (.inr 2) := c.valid (show (hajosK4 G u v).Adj (.inl u) (.inr 2) by simp [hajosK4])
    have h3 : c (.inr 0) ≠ c (.inr 1) := c.valid (show (0 : Fin 3) ≠ 1 by decide)
    have h4 : c (.inr 0) ≠ c (.inr 2) := c.valid (show (0 : Fin 3) ≠ 2 by decide)
    have h5 : c (.inr 1) ≠ c (.inr 2) := c.valid (show (1 : Fin 3) ≠ 2 by decide)
    have h6 : c (.inl v) ≠ c (.inr 0) := c.valid (show (hajosK4 G u v).Adj (.inl v) (.inr 0) by simp [hajosK4])
    have hu0 : c (.inl u) = c (.inr 0) := by
      revert h1 h2 h3 h4 h5
      generalize c (.inl u) = a; generalize c (.inr 0) = b
      generalize c (.inr 1) = d; generalize c (.inr 2) = e
      intros; simp only [ne_eq, Fin.ext_iff] at *; omega
    apply hG.not_colorable_pred (by norm_num)
    refine ⟨SimpleGraph.Coloring.mk (fun x => c (.inl x)) fun {x y} hxy => ?_⟩
    by_cases hEq : s(x, y) = s(u, v)
    · rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hu0]; exact h6.symm
      · rw [hu0]; exact h6
    · exact c.valid (show (hajosK4 G u v).Adj (.inl x) (.inl y) from ⟨hxy, hEq⟩)
  · intro e he
    induction e using Sym2.ind with
    | h x y =>
      cases x with
      | inl a =>
        cases y with
        | inl b =>
          have hab : G.Adj a b ∧ s(a, b) ≠ s(u, v) := (hajosK4 G u v).mem_edgeSet.mp he
          obtain ⟨cG⟩ := hG.deleteEdge_colorable (by norm_num) (G.mem_edgeSet.mpr hab.1)
          have hcuv : cG u ≠ cG v := by
            apply cG.valid
            rw [SimpleGraph.deleteEdges_adj]
            exact ⟨huv, fun h => hab.2 (by simpa using h.symm)⟩
          obtain ⟨p, q, hp, hq, hpq⟩ := other2 (cG u)
          let col : V ⊕ Fin 3 → Fin 3
            | .inl z => cG z
            | .inr 0 => cG u
            | .inr 1 => p
            | .inr 2 => q
          refine ⟨SimpleGraph.Coloring.mk col fun {r s} hrs => ?_⟩
          rw [SimpleGraph.deleteEdges_adj] at hrs
          rcases hrs with ⟨hadj, hne⟩
          simp only [Set.mem_singleton_iff, Sym2.eq_iff] at hne
          cases r with
          | inl r =>
            cases s with
            | inl s =>
              apply cG.valid
              rw [SimpleGraph.deleteEdges_adj]
              refine ⟨hadj.1, ?_⟩
              simp only [Set.mem_singleton_iff, Sym2.eq_iff]
              rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
              · exact hne (Or.inl ⟨rfl, rfl⟩)
              · exact hne (Or.inr ⟨rfl, rfl⟩)
            | inr j =>
              fin_cases j
              · change r = v at hadj; subst hadj; exact hcuv.symm
              · change r = u at hadj; subst hadj; exact hp.symm
              · change r = u at hadj; subst hadj; exact hq.symm
          | inr i =>
            cases s with
            | inl s =>
              fin_cases i
              · change s = v at hadj; subst hadj; exact hcuv
              · change s = u at hadj; subst hadj; exact hp
              · change s = u at hadj; subst hadj; exact hq
            | inr j =>
              fin_cases i <;> fin_cases j <;> simp_all [col, hp.symm, hq.symm, hpq.symm]
        | inr j =>
          exact hajosK4_deleteInlInr_colorable hG huv a j ((hajosK4 G u v).mem_edgeSet.mp he)
      | inr i =>
        cases y with
        | inl b =>
          rw [Sym2.eq_swap]
          exact hajosK4_deleteInlInr_colorable hG huv b i ((hajosK4 G u v).mem_edgeSet.mp he).symm
        | inr j =>
          have hij : i ≠ j := (hajosK4 G u v).mem_edgeSet.mp he
          obtain ⟨cG⟩ := hG.deleteEdge_colorable (by norm_num) (G.mem_edgeSet.mpr huv)
          have hcuv : cG u = cG v := by
            by_contra hne
            apply hG.not_colorable_pred (by norm_num)
            refine ⟨SimpleGraph.Coloring.mk cG fun {r s} hrs => ?_⟩
            by_cases hEq : s(r, s) = s(u, v)
            · rw [Sym2.eq_iff] at hEq
              rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hne
              · exact Ne.symm hne
            · apply cG.valid; rw [SimpleGraph.deleteEdges_adj]; exact ⟨hrs, hEq⟩
          obtain ⟨p, q, hp, hq, hpq⟩ := other2 (cG u)
          let col : V ⊕ Fin 3 → Fin 3
            | .inl z => cG z
            | .inr t => if t = i ∨ t = j then p else q
          refine ⟨SimpleGraph.Coloring.mk col fun {r s} hrs => ?_⟩
          rw [SimpleGraph.deleteEdges_adj] at hrs; rcases hrs with ⟨hadj, hne⟩
          simp only [Set.mem_singleton_iff, Sym2.eq_iff] at hne
          cases r with
          | inl r =>
            cases s with
            | inl s => apply cG.valid; rw [SimpleGraph.deleteEdges_adj]; exact hadj
            | inr t =>
              have hrt : cG r = cG u := by
                change (if t = 0 then r = v else r = u) at hadj
                split_ifs at hadj
                · subst hadj; exact hcuv.symm
                · subst hadj; rfl
              simp only [col, hrt]
              split_ifs
              · exact hp.symm
              · exact hq.symm
          | inr t =>
            cases s with
            | inl s =>
              have hst : cG s = cG u := by
                change (if t = 0 then s = v else s = u) at hadj
                split_ifs at hadj
                · subst hadj; exact hcuv.symm
                · subst hadj; rfl
              simp only [col, hst]
              split_ifs
              · exact hp
              · exact hq
            | inr t' =>
              have htt : t ≠ t' := hadj
              have hne_ij : ¬ ((t = i ∧ t' = j) ∨ (t = j ∧ t' = i)) := by
                rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                · exact hne (Or.inl ⟨rfl, rfl⟩)
                · exact hne (Or.inr ⟨rfl, rfl⟩)
              simp only [col]
              split_ifs with h1 h2 h2
              · exfalso
                rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
                · exact htt rfl
                · exact hne_ij (Or.inl ⟨rfl, rfl⟩)
                · exact hne_ij (Or.inr ⟨rfl, rfl⟩)
                · exact htt rfl
              · exact hpq
              · exact hpq.symm
              · exfalso
                push Not at h1 h2
                have hi := i.isLt; have hj := j.isLt; have ht := t.isLt; have ht' := t'.isLt
                have hne1 : i.val ≠ j.val := fun h => hij (Fin.ext h)
                have hne2 : t.val ≠ t'.val := fun h => htt (Fin.ext h)
                have hti : t.val ≠ i.val := fun h => h1.1 (Fin.ext h)
                have htj : t.val ≠ j.val := fun h => h1.2 (Fin.ext h)
                have ht'i : t'.val ≠ i.val := fun h => h2.1 (Fin.ext h)
                have ht'j : t'.val ≠ j.val := fun h => h2.2 (Fin.ext h)
                omega
  · rintro (x | i)
    · by_cases hxu : x = u
      · exact ⟨.inr 1, by simp [hajosK4, hxu]⟩
      · by_cases hxv : x = v
        · exact ⟨.inr 0, by simp [hajosK4, hxv]⟩
        · obtain ⟨y, hxy⟩ := hdegG x
          refine ⟨.inl y, hxy, fun hEq => ?_⟩
          rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact hxu rfl
          · exact hxv rfl
    · by_cases hi : i = 0
      · exact ⟨.inl v, by simp [hajosK4, hi]⟩
      · exact ⟨.inl u, by simp [hajosK4, hi]⟩

/-! ### Section 3: Toft's 4-Critical Graph and 5-Critical Step -/

/-- Vertex type for Toft's 4-critical graph `toft4 a b`. -/
private inductive Toft4V (a b : ℕ) where
  | cA (i : Fin a)
  | A (i : Fin a)
  | B (j : Fin b)
  | cB (j : Fin b)
  deriving DecidableEq

private def toft4VEquiv (a b : ℕ) : Toft4V a b ≃ (Fin a ⊕ Fin a) ⊕ (Fin b ⊕ Fin b) where
  toFun
    | .cA i => .inl (.inl i)
    | .A i => .inl (.inr i)
    | .B j => .inr (.inl j)
    | .cB j => .inr (.inr j)
  invFun
    | .inl (.inl i) => .cA i
    | .inl (.inr i) => .A i
    | .inr (.inl j) => .B j
    | .inr (.inr j) => .cB j
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with (x | x) | (x | x) <;> rfl

private instance fintypeToft4V (a b : ℕ) : Fintype (Toft4V a b) :=
  Fintype.ofEquiv _ (toft4VEquiv a b).symm

private lemma card_toft4V (a b : ℕ) : Fintype.card (Toft4V a b) = 2 * a + 2 * b := by
  rw [Fintype.card_congr (toft4VEquiv a b)]
  simp only [Fintype.card_sum, Fintype.card_fin]
  ring

/-- Toft's (1970) 4-critical graph `T(a, b)` for odd `a, b ≥ 3`. -/
private def toft4 (a b : ℕ) : SimpleGraph (Toft4V a b) where
  Adj
    | .cA i, .cA i' => (oddCycle a).Adj i i'
    | .cA i, .A i' => i = i'
    | .A i, .cA i' => i = i'
    | .A _, .B _ => True
    | .B _, .A _ => True
    | .B j, .cB j' => j = j'
    | .cB j, .B j' => j = j'
    | .cB j, .cB j' => (oddCycle b).Adj j j'
    | _, _ => False
  symm := ⟨by
    rintro (i | i | j | j) (i' | i' | j' | j') h <;> first | exact h.symm | exact h⟩
  loopless := ⟨by
    rintro (i | i | j | j) h
    · exact (oddCycle a).loopless.irrefl i h
    · exact False.elim h
    · exact False.elim h
    · exact (oddCycle b).loopless.irrefl j h⟩

private lemma fin3_avoid_to_fin2 (col0 : Fin 3) :
    ∃ g : Fin 3 → Fin 2, ∀ x y : Fin 3, x ≠ col0 → y ≠ col0 → g x = g y → x = y := by
  refine ⟨fun x => if h : x.val < col0.val then ⟨x.val, by omega⟩ else ⟨x.val - 1, by omega⟩, ?_⟩
  intro x y hx hy hEq
  have hx' : x.val ≠ col0.val := fun h => hx (Fin.ext h)
  have hy' : y.val ≠ col0.val := fun h => hy (Fin.ext h)
  have hxlt := x.isLt; have hylt := y.isLt; have hclt := col0.isLt
  dsimp only at hEq
  split_ifs at hEq with h1 h2 h2 <;>
  · have hval := congrArg Fin.val hEq
    dsimp only at hval
    exact Fin.ext (by omega)

private lemma toft4_deleteCross_colorable {a b : ℕ}
    (ha3 : 3 ≤ a) (haodd : a % 2 = 1) (hb3 : 3 ≤ b) (hbodd : b % 2 = 1)
    (i₀ : Fin a) (j₀ : Fin b) :
    ((toft4 a b).deleteEdges {s(.A i₀, .B j₀)}).Colorable 3 := by
  obtain ⟨colA, hA0, hArest, hAadj⟩ :=
    oddCycle_color_special ha3 haodd i₀ (1 : Fin 3) 0 2 (by decide) (by decide) (by decide)
  obtain ⟨colB, hB0, hBrest, hBadj⟩ :=
    oddCycle_color_special hb3 hbodd j₀ (2 : Fin 3) 0 1 (by decide) (by decide) (by decide)
  let col : Toft4V a b → Fin 3
    | .cA i => colA i
    | .A i => if i = i₀ then 0 else 1
    | .B j => if j = j₀ then 0 else 2
    | .cB j => colB j
  refine ⟨SimpleGraph.Coloring.mk col fun {x y} hxy => ?_⟩
  rw [SimpleGraph.deleteEdges_adj] at hxy
  rcases hxy with ⟨hadj, hne⟩
  simp only [Set.mem_singleton_iff, Sym2.eq_iff, not_or] at hne
  cases x with
  | cA i =>
    cases y with
    | cA i' => exact hAadj i i' hadj
    | A i' =>
      change i = i' at hadj; subst hadj
      dsimp [col]
      by_cases hi : i = i₀
      · subst hi; simp only [↓reduceIte, hA0]; decide
      · simp only [hi, ↓reduceIte]; rcases hArest i hi with h | h <;> rw [h] <;> decide
    | B _ => exact False.elim hadj
    | cB _ => exact False.elim hadj
  | A i =>
    cases y with
    | cA i' =>
      change i = i' at hadj; subst hadj
      dsimp [col]
      by_cases hi : i = i₀
      · subst hi; simp only [↓reduceIte, hA0]; decide
      · simp only [hi, ↓reduceIte]; rcases hArest i hi with h | h <;> rw [h] <;> decide
    | A _ => exact False.elim hadj
    | B j =>
      dsimp [col]
      by_cases hi : i = i₀
      · have hj : j ≠ j₀ := fun h => hne.1 ⟨congrArg Toft4V.A hi, congrArg Toft4V.B h⟩
        simp [hi, hj]
      · by_cases hj : j = j₀ <;> simp [hi, hj]
    | cB _ => exact False.elim hadj
  | B j =>
    cases y with
    | cA _ => exact False.elim hadj
    | A i =>
      dsimp [col]
      by_cases hj : j = j₀
      · have hi : i ≠ i₀ := fun h => hne.2 ⟨congrArg Toft4V.B hj, congrArg Toft4V.A h⟩
        simp [hi, hj]
      · by_cases hi : i = i₀ <;> simp [hi, hj]
    | B _ => exact False.elim hadj
    | cB j' =>
      change j = j' at hadj; subst hadj
      dsimp [col]
      by_cases hj : j = j₀
      · subst hj; simp only [↓reduceIte, hB0]; decide
      · simp only [hj, ↓reduceIte]; rcases hBrest j hj with h | h <;> rw [h] <;> decide
  | cB j =>
    cases y with
    | cA _ => exact False.elim hadj
    | A _ => exact False.elim hadj
    | B j' =>
      change j = j' at hadj; subst hadj
      dsimp [col]
      by_cases hj : j = j₀
      · subst hj; simp only [↓reduceIte, hB0]; decide
      · simp only [hj, ↓reduceIte]; rcases hBrest j hj with h | h <;> rw [h] <;> decide
    | cB j' => exact hBadj j j' hadj

private lemma toft4_deleteMatchA_colorable {a b : ℕ}
    (ha3 : 3 ≤ a) (haodd : a % 2 = 1) (hb3 : 3 ≤ b) (hbodd : b % 2 = 1) (i₀ : Fin a) :
    ((toft4 a b).deleteEdges {s(.cA i₀, .A i₀)}).Colorable 3 := by
  let j₀ : Fin b := ⟨0, by omega⟩
  obtain ⟨colA, hA0, hArest, hAadj⟩ :=
    oddCycle_color_special ha3 haodd i₀ (0 : Fin 3) 1 2 (by decide) (by decide) (by decide)
  obtain ⟨colB, hB0, hBrest, hBadj⟩ :=
    oddCycle_color_special hb3 hbodd j₀ (2 : Fin 3) 0 1 (by decide) (by decide) (by decide)
  let col : Toft4V a b → Fin 3
    | .cA i => colA i
    | .A _ => 0
    | .B j => if j = j₀ then 1 else 2
    | .cB j => colB j
  refine ⟨SimpleGraph.Coloring.mk col fun {x y} hxy => ?_⟩
  rw [SimpleGraph.deleteEdges_adj] at hxy
  rcases hxy with ⟨hadj, hne⟩
  simp only [Set.mem_singleton_iff, Sym2.eq_iff, not_or] at hne
  cases x with
  | cA i =>
    cases y with
    | cA i' => exact hAadj i i' hadj
    | A i' =>
      change i = i' at hadj; subst hadj
      have hi : i ≠ i₀ := fun h => hne.1 ⟨congrArg Toft4V.cA h, congrArg Toft4V.A h⟩
      dsimp [col]; rcases hArest i hi with h | h <;> rw [h] <;> decide
    | B _ => exact False.elim hadj
    | cB _ => exact False.elim hadj
  | A i =>
    cases y with
    | cA i' =>
      change i = i' at hadj; subst hadj
      have hi : i ≠ i₀ := fun h => hne.2 ⟨congrArg Toft4V.A h, congrArg Toft4V.cA h⟩
      dsimp [col]; rcases hArest i hi with h | h <;> rw [h] <;> decide
    | A _ => exact False.elim hadj
    | B j => dsimp [col]; split_ifs <;> decide
    | cB _ => exact False.elim hadj
  | B j =>
    cases y with
    | cA _ => exact False.elim hadj
    | A _ => dsimp [col]; split_ifs <;> decide
    | B _ => exact False.elim hadj
    | cB j' =>
      change j = j' at hadj; subst hadj
      dsimp [col]
      by_cases hj : j = j₀
      · subst hj; simp [hB0]
      · simp only [hj, ↓reduceIte]; rcases hBrest j hj with h | h <;> rw [h] <;> decide
  | cB j =>
    cases y with
    | cA _ => exact False.elim hadj
    | A _ => exact False.elim hadj
    | B j' =>
      change j = j' at hadj; subst hadj
      dsimp [col]
      by_cases hj : j = j₀
      · subst hj; simp [hB0]
      · simp only [hj, ↓reduceIte]; rcases hBrest j hj with h | h <;> rw [h] <;> decide
    | cB j' => exact hBadj j j' hadj

private lemma toft4_deleteMatchB_colorable {a b : ℕ}
    (ha3 : 3 ≤ a) (haodd : a % 2 = 1) (hb3 : 3 ≤ b) (hbodd : b % 2 = 1) (j₀ : Fin b) :
    ((toft4 a b).deleteEdges {s(.B j₀, .cB j₀)}).Colorable 3 := by
  let i₀ : Fin a := ⟨0, by omega⟩
  obtain ⟨colA, hA0, hArest, hAadj⟩ :=
    oddCycle_color_special ha3 haodd i₀ (2 : Fin 3) 0 1 (by decide) (by decide) (by decide)
  obtain ⟨colB, hB0, hBrest, hBadj⟩ :=
    oddCycle_color_special hb3 hbodd j₀ (0 : Fin 3) 1 2 (by decide) (by decide) (by decide)
  let col : Toft4V a b → Fin 3
    | .cA i => colA i
    | .A i => if i = i₀ then 1 else 2
    | .B _ => 0
    | .cB j => colB j
  refine ⟨SimpleGraph.Coloring.mk col fun {x y} hxy => ?_⟩
  rw [SimpleGraph.deleteEdges_adj] at hxy
  rcases hxy with ⟨hadj, hne⟩
  simp only [Set.mem_singleton_iff, Sym2.eq_iff, not_or] at hne
  cases x with
  | cA i =>
    cases y with
    | cA i' => exact hAadj i i' hadj
    | A i' =>
      change i = i' at hadj; subst hadj
      dsimp [col]
      by_cases hi : i = i₀
      · subst hi; simp [hA0]
      · simp only [hi, ↓reduceIte]; rcases hArest i hi with h | h <;> rw [h] <;> decide
    | B _ => exact False.elim hadj
    | cB _ => exact False.elim hadj
  | A i =>
    cases y with
    | cA i' =>
      change i = i' at hadj; subst hadj
      dsimp [col]
      by_cases hi : i = i₀
      · subst hi; simp [hA0]
      · simp only [hi, ↓reduceIte]; rcases hArest i hi with h | h <;> rw [h] <;> decide
    | A _ => exact False.elim hadj
    | B _ => dsimp [col]; split_ifs <;> decide
    | cB _ => exact False.elim hadj
  | B j =>
    cases y with
    | cA _ => exact False.elim hadj
    | A _ => dsimp [col]; split_ifs <;> decide
    | B _ => exact False.elim hadj
    | cB j' =>
      change j = j' at hadj; subst hadj
      have hj : j ≠ j₀ := fun h => hne.1 ⟨congrArg Toft4V.B h, congrArg Toft4V.cB h⟩
      dsimp [col]; rcases hBrest j hj with h | h <;> rw [h] <;> decide
  | cB j =>
    cases y with
    | cA _ => exact False.elim hadj
    | A _ => exact False.elim hadj
    | B j' =>
      change j = j' at hadj; subst hadj
      have hj : j ≠ j₀ := fun h => hne.2 ⟨congrArg Toft4V.cB h, congrArg Toft4V.B h⟩
      dsimp [col]; rcases hBrest j hj with h | h <;> rw [h] <;> decide
    | cB j' => exact hBadj j j' hadj

private lemma toft4_deleteCycA_colorable {a b : ℕ}
    (ha3 : 3 ≤ a) (haodd : a % 2 = 1) (hb3 : 3 ≤ b) (hbodd : b % 2 = 1)
    {i₁ i₂ : Fin a} (hi : (oddCycle a).Adj i₁ i₂) :
    ((toft4 a b).deleteEdges {s(.cA i₁, .cA i₂)}).Colorable 3 := by
  let j₀ : Fin b := ⟨0, by omega⟩
  obtain ⟨cA⟩ := oddCycle_deleteEdge_colorable_two ha3 haodd ((oddCycle a).mem_edgeSet.mpr hi)
  obtain ⟨colB, hB0, hBrest, hBadj⟩ :=
    oddCycle_color_special hb3 hbodd j₀ (2 : Fin 3) 0 1 (by decide) (by decide) (by decide)
  let col : Toft4V a b → Fin 3
    | .cA i => if cA i = 0 then 1 else 2
    | .A _ => 0
    | .B j => if j = j₀ then 1 else 2
    | .cB j => colB j
  refine ⟨SimpleGraph.Coloring.mk col fun {x y} hxy => ?_⟩
  rw [SimpleGraph.deleteEdges_adj] at hxy
  rcases hxy with ⟨hadj, hne⟩
  simp only [Set.mem_singleton_iff, Sym2.eq_iff, not_or] at hne
  cases x with
  | cA i =>
    cases y with
    | cA i' =>
      have hc : cA i ≠ cA i' := by
        apply cA.valid
        rw [SimpleGraph.deleteEdges_adj]
        refine ⟨hadj, ?_⟩
        simp only [Set.mem_singleton_iff, Sym2.eq_iff, not_or]
        exact ⟨fun ⟨h1, h2⟩ => hne.1 ⟨congrArg Toft4V.cA h1, congrArg Toft4V.cA h2⟩,
               fun ⟨h1, h2⟩ => hne.2 ⟨congrArg Toft4V.cA h1, congrArg Toft4V.cA h2⟩⟩
      dsimp [col]
      have h1 := (cA i).isLt; have h2 := (cA i').isLt
      have hne' : (cA i).val ≠ (cA i').val := fun h => hc (Fin.ext h)
      split_ifs with g1 g2 g2
      · exfalso; exact hc (g1.trans g2.symm)
      · decide
      · decide
      · exfalso
        have : (cA i).val ≠ 0 := fun h => g1 (Fin.ext h)
        have : (cA i').val ≠ 0 := fun h => g2 (Fin.ext h)
        omega
    | A _ => dsimp [col]; split_ifs <;> decide
    | B _ => exact False.elim hadj
    | cB _ => exact False.elim hadj
  | A _ =>
    cases y with
    | cA _ => dsimp [col]; split_ifs <;> decide
    | A _ => exact False.elim hadj
    | B _ => dsimp [col]; split_ifs <;> decide
    | cB _ => exact False.elim hadj
  | B j =>
    cases y with
    | cA _ => exact False.elim hadj
    | A _ => dsimp [col]; split_ifs <;> decide
    | B _ => exact False.elim hadj
    | cB j' =>
      change j = j' at hadj; subst hadj
      dsimp [col]
      by_cases hj : j = j₀
      · subst hj; simp [hB0]
      · simp only [hj, ↓reduceIte]; rcases hBrest j hj with h | h <;> rw [h] <;> decide
  | cB j =>
    cases y with
    | cA _ => exact False.elim hadj
    | A _ => exact False.elim hadj
    | B j' =>
      change j = j' at hadj; subst hadj
      dsimp [col]
      by_cases hj : j = j₀
      · subst hj; simp [hB0]
      · simp only [hj, ↓reduceIte]; rcases hBrest j hj with h | h <;> rw [h] <;> decide
    | cB j' => exact hBadj j j' hadj

private lemma toft4_deleteCycB_colorable {a b : ℕ}
    (ha3 : 3 ≤ a) (haodd : a % 2 = 1) (hb3 : 3 ≤ b) (hbodd : b % 2 = 1)
    {j₁ j₂ : Fin b} (hj : (oddCycle b).Adj j₁ j₂) :
    ((toft4 a b).deleteEdges {s(.cB j₁, .cB j₂)}).Colorable 3 := by
  let i₀ : Fin a := ⟨0, by omega⟩
  obtain ⟨cB⟩ := oddCycle_deleteEdge_colorable_two hb3 hbodd ((oddCycle b).mem_edgeSet.mpr hj)
  obtain ⟨colA, hA0, hArest, hAadj⟩ :=
    oddCycle_color_special ha3 haodd i₀ (2 : Fin 3) 0 1 (by decide) (by decide) (by decide)
  let col : Toft4V a b → Fin 3
    | .cA i => colA i
    | .A i => if i = i₀ then 1 else 2
    | .B _ => 0
    | .cB j => if cB j = 0 then 1 else 2
  refine ⟨SimpleGraph.Coloring.mk col fun {x y} hxy => ?_⟩
  rw [SimpleGraph.deleteEdges_adj] at hxy
  rcases hxy with ⟨hadj, hne⟩
  simp only [Set.mem_singleton_iff, Sym2.eq_iff, not_or] at hne
  cases x with
  | cA i =>
    cases y with
    | cA i' => exact hAadj i i' hadj
    | A i' =>
      change i = i' at hadj; subst hadj
      dsimp [col]
      by_cases hi : i = i₀
      · subst hi; simp [hA0]
      · simp only [hi, ↓reduceIte]; rcases hArest i hi with h | h <;> rw [h] <;> decide
    | B _ => exact False.elim hadj
    | cB _ => exact False.elim hadj
  | A i =>
    cases y with
    | cA i' =>
      change i = i' at hadj; subst hadj
      dsimp [col]
      by_cases hi : i = i₀
      · subst hi; simp [hA0]
      · simp only [hi, ↓reduceIte]; rcases hArest i hi with h | h <;> rw [h] <;> decide
    | A _ => exact False.elim hadj
    | B _ => dsimp [col]; split_ifs <;> decide
    | cB _ => exact False.elim hadj
  | B _ =>
    cases y with
    | cA _ => exact False.elim hadj
    | A _ => dsimp [col]; split_ifs <;> decide
    | B _ => exact False.elim hadj
    | cB _ => dsimp [col]; split_ifs <;> decide
  | cB j =>
    cases y with
    | cA _ => exact False.elim hadj
    | A _ => exact False.elim hadj
    | B _ => dsimp [col]; split_ifs <;> decide
    | cB j' =>
      have hc : cB j ≠ cB j' := by
        apply cB.valid
        rw [SimpleGraph.deleteEdges_adj]
        refine ⟨hadj, ?_⟩
        simp only [Set.mem_singleton_iff, Sym2.eq_iff, not_or]
        exact ⟨fun ⟨h1, h2⟩ => hne.1 ⟨congrArg Toft4V.cB h1, congrArg Toft4V.cB h2⟩,
               fun ⟨h1, h2⟩ => hne.2 ⟨congrArg Toft4V.cB h1, congrArg Toft4V.cB h2⟩⟩
      dsimp [col]
      have h1 := (cB j).isLt; have h2 := (cB j').isLt
      have hne' : (cB j).val ≠ (cB j').val := fun h => hc (Fin.ext h)
      split_ifs with g1 g2 g2
      · exfalso; exact hc (g1.trans g2.symm)
      · decide
      · decide
      · exfalso
        have : (cB j).val ≠ 0 := fun h => g1 (Fin.ext h)
        have : (cB j').val ≠ 0 := fun h => g2 (Fin.ext h)
        omega

private lemma isKCritical_toft4 {a b : ℕ}
    (ha3 : 3 ≤ a) (haodd : a % 2 = 1) (hb3 : 3 ≤ b) (hbodd : b % 2 = 1) :
    IsKCritical (toft4 a b) 4 := by
  refine isKCritical_of_edge_colorable (by norm_num) ?_ ?_ ?_
  · -- Not 3-colorable
    rintro ⟨c⟩
    have hbip : (∀ i i' : Fin a, c (.A i) = c (.A i')) ∨ (∀ j j' : Fin b, c (.B j) = c (.B j')) := by
      by_contra h
      push Not at h
      obtain ⟨⟨i, i', hi⟩, ⟨j, j', hj⟩⟩ := h
      have h1 : c (.A i) ≠ c (.B j) := c.valid trivial
      have h2 : c (.A i') ≠ c (.B j) := c.valid trivial
      have h3 : c (.A i) ≠ c (.B j') := c.valid trivial
      have h4 : c (.A i') ≠ c (.B j') := c.valid trivial
      revert hi hj h1 h2 h3 h4
      generalize c (.A i) = x1; generalize c (.A i') = x2
      generalize c (.B j) = y1; generalize c (.B j') = y2
      intros; simp only [ne_eq, Fin.ext_iff] at *; omega
    rcases hbip with hA | hB
    · let c0 := c (.A ⟨0, by omega⟩)
      obtain ⟨g, hg⟩ := fin3_avoid_to_fin2 c0
      apply oddCycle_not_colorable_two ha3 haodd
      refine ⟨SimpleGraph.Coloring.mk (fun i => g (c (.cA i))) fun {i i'} hii' => ?_⟩
      intro hEq
      have h1 : c (.cA i) ≠ c0 := by
        dsimp [c0]; rw [← hA i ⟨0, by omega⟩]; exact c.valid (show (toft4 a b).Adj (.cA i) (.A i) from rfl)
      have h2 : c (.cA i') ≠ c0 := by
        dsimp [c0]; rw [← hA i' ⟨0, by omega⟩]; exact c.valid (show (toft4 a b).Adj (.cA i') (.A i') from rfl)
      exact c.valid (show (toft4 a b).Adj (.cA i) (.cA i') from hii') (hg _ _ h1 h2 hEq)
    · let c0 := c (.B ⟨0, by omega⟩)
      obtain ⟨g, hg⟩ := fin3_avoid_to_fin2 c0
      apply oddCycle_not_colorable_two hb3 hbodd
      refine ⟨SimpleGraph.Coloring.mk (fun j => g (c (.cB j))) fun {j j'} hjj' => ?_⟩
      intro hEq
      have h1 : c (.cB j) ≠ c0 := by
        dsimp [c0]; rw [← hB j ⟨0, by omega⟩]; exact c.valid (show (toft4 a b).Adj (.cB j) (.B j) from rfl)
      have h2 : c (.cB j') ≠ c0 := by
        dsimp [c0]; rw [← hB j' ⟨0, by omega⟩]; exact c.valid (show (toft4 a b).Adj (.cB j') (.B j') from rfl)
      exact c.valid (show (toft4 a b).Adj (.cB j) (.cB j') from hjj') (hg _ _ h1 h2 hEq)
  · -- Edge-critical
    intro e he
    induction e using Sym2.ind with
    | h x y =>
      have hadj : (toft4 a b).Adj x y := (toft4 a b).mem_edgeSet.mp he
      cases x with
      | cA i =>
        cases y with
        | cA i' => exact toft4_deleteCycA_colorable ha3 haodd hb3 hbodd hadj
        | A i' => change i = i' at hadj; subst hadj; exact toft4_deleteMatchA_colorable ha3 haodd hb3 hbodd i
        | B _ => exact False.elim hadj
        | cB _ => exact False.elim hadj
      | A i =>
        cases y with
        | cA i' =>
          change i = i' at hadj; subst hadj; rw [Sym2.eq_swap]
          exact toft4_deleteMatchA_colorable ha3 haodd hb3 hbodd i
        | A _ => exact False.elim hadj
        | B j => exact toft4_deleteCross_colorable ha3 haodd hb3 hbodd i j
        | cB _ => exact False.elim hadj
      | B j =>
        cases y with
        | cA _ => exact False.elim hadj
        | A i => rw [Sym2.eq_swap]; exact toft4_deleteCross_colorable ha3 haodd hb3 hbodd i j
        | B _ => exact False.elim hadj
        | cB j' => change j = j' at hadj; subst hadj; exact toft4_deleteMatchB_colorable ha3 haodd hb3 hbodd j
      | cB j =>
        cases y with
        | cA _ => exact False.elim hadj
        | A _ => exact False.elim hadj
        | B j' =>
          change j = j' at hadj; subst hadj; rw [Sym2.eq_swap]
          exact toft4_deleteMatchB_colorable ha3 haodd hb3 hbodd j
        | cB j' => exact toft4_deleteCycB_colorable ha3 haodd hb3 hbodd hadj
  · -- Every vertex has an incident edge
    rintro (i | i | j | j)
    · exact ⟨.A i, rfl⟩
    · exact ⟨.cA i, rfl⟩
    · exact ⟨.cB j, rfl⟩
    · exact ⟨.B j, rfl⟩

private lemma toft4_ncard_edges {a b : ℕ} (ha3 : 3 ≤ a) (hb3 : 3 ≤ b) :
    (toft4 a b).edgeSet.ncard = a * b + 2 * a + 2 * b := by
  classical
  rw [edgeSet_ncard_eq_card_edgeFinset]
  let eCA : Finset (Sym2 (Toft4V a b)) := (oddCycle a).edgeFinset.image (Sym2.map Toft4V.cA)
  let eMA : Finset (Sym2 (Toft4V a b)) := Finset.univ.image (fun i : Fin a => s(Toft4V.cA i, Toft4V.A i))
  let eAB : Finset (Sym2 (Toft4V a b)) :=
    (Finset.univ ×ˢ Finset.univ).image (fun p : Fin a × Fin b => s(Toft4V.A p.1, Toft4V.B p.2))
  let eMB : Finset (Sym2 (Toft4V a b)) := Finset.univ.image (fun j : Fin b => s(Toft4V.B j, Toft4V.cB j))
  let eCB : Finset (Sym2 (Toft4V a b)) := (oddCycle b).edgeFinset.image (Sym2.map Toft4V.cB)
  have hpart : (toft4 a b).edgeFinset = (((eCA ∪ eMA) ∪ eAB) ∪ eMB) ∪ eCB := by
    ext e
    induction e using Sym2.ind with
    | h x y =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_union,
        Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and, eCA, eMA, eAB, eMB, eCB]
      constructor
      · intro h
        cases x <;> cases y <;> try exact False.elim h
        · left; left; left; left; exact ⟨s(_, _), h, rfl⟩
        · change _ = _ at h; subst h; left; left; left; right; exact ⟨_, rfl⟩
        · change _ = _ at h; subst h; left; left; left; right; exact ⟨_, Sym2.eq_swap⟩
        · left; left; right; exact ⟨(_, _), rfl⟩
        · left; left; right; exact ⟨(_, _), Sym2.eq_swap⟩
        · change _ = _ at h; subst h; left; right; exact ⟨_, rfl⟩
        · change _ = _ at h; subst h; left; right; exact ⟨_, Sym2.eq_swap⟩
        · right; exact ⟨s(_, _), h, rfl⟩
      · rintro (((((⟨e', he', hEq⟩ | ⟨i, hEq⟩) | ⟨p, hEq⟩) | ⟨j, hEq⟩) | ⟨e', he', hEq⟩))
        · induction e' using Sym2.ind with
          | h u v =>
            change s(Toft4V.cA u, Toft4V.cA v) = s(x, y) at hEq
            rw [Sym2.eq_iff] at hEq
            rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact he'
            · exact he'.symm
        · rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
        · rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> trivial
        · rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
        · induction e' using Sym2.ind with
          | h u v =>
            change s(Toft4V.cB u, Toft4V.cB v) = s(x, y) at hEq
            rw [Sym2.eq_iff] at hEq
            rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact he'
            · exact he'.symm
  -- Pairwise disjointness via constructor tags
  have disj_of_tag : ∀ (S T : Finset (Sym2 (Toft4V a b))) (P : Sym2 (Toft4V a b) → Prop),
      (∀ e ∈ S, P e) → (∀ e ∈ T, ¬ P e) → Disjoint S T := by
    intro S T P hS hT
    rw [Finset.disjoint_left]
    exact fun e heS heT => hT e heT (hS e heS)
  have h1 : Disjoint eCA eMA := disj_of_tag _ _ (fun e => ∃ i i', e = s(.cA i, .cA i'))
    (by rintro e he; rcases Finset.mem_image.mp he with ⟨e', _, rfl⟩
        induction e' using Sym2.ind with | h u v => exact ⟨u, v, rfl⟩)
    (by rintro e he ⟨u, v, hEq⟩; rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩; simp at hEq)
  have h2 : Disjoint (eCA ∪ eMA) eAB := disj_of_tag _ _ (fun e => ∃ i x, e = s(.cA i, x))
    (by rintro e he; rcases Finset.mem_union.mp he with h | h
        · rcases Finset.mem_image.mp h with ⟨e', _, rfl⟩
          induction e' using Sym2.ind with | h u v => exact ⟨u, .cA v, rfl⟩
        · rcases Finset.mem_image.mp h with ⟨i, _, rfl⟩; exact ⟨i, .A i, rfl⟩)
    (by rintro e he ⟨i, x, hEq⟩; rcases Finset.mem_image.mp he with ⟨p, _, rfl⟩; simp at hEq)
  have h3' : Disjoint ((eCA ∪ eMA) ∪ eAB) eMB := (disj_of_tag eMB ((eCA ∪ eMA) ∪ eAB)
    (fun e => ∃ j, e = s(.B j, .cB j))
    (by rintro e he; rcases Finset.mem_image.mp he with ⟨j, _, rfl⟩; exact ⟨j, rfl⟩)
    (by rintro e he ⟨j, hEq⟩
        rcases Finset.mem_union.mp he with h | h
        · rcases Finset.mem_union.mp h with h | h
          · rcases Finset.mem_image.mp h with ⟨e', _, rfl⟩
            induction e' using Sym2.ind with
            | h u v => change s(Toft4V.cA u, Toft4V.cA v) = s(.B j, .cB j) at hEq; simp at hEq
          · rcases Finset.mem_image.mp h with ⟨i, _, rfl⟩; simp at hEq
        · rcases Finset.mem_image.mp h with ⟨p, _, rfl⟩; simp at hEq)).symm
  have h4 : Disjoint (((eCA ∪ eMA) ∪ eAB) ∪ eMB) eCB := (disj_of_tag eCB _
    (fun e => ∃ j j', e = s(.cB j, .cB j'))
    (by rintro e he; rcases Finset.mem_image.mp he with ⟨e', _, rfl⟩
        induction e' using Sym2.ind with | h u v => exact ⟨u, v, rfl⟩)
    (by rintro e he ⟨u, v, hEq⟩
        rcases Finset.mem_union.mp he with h | h
        · rcases Finset.mem_union.mp h with h | h
          · rcases Finset.mem_union.mp h with h | h
            · rcases Finset.mem_image.mp h with ⟨e', _, rfl⟩
              induction e' using Sym2.ind with
              | h x y => change s(Toft4V.cA x, Toft4V.cA y) = s(.cB u, .cB v) at hEq; simp at hEq
            · rcases Finset.mem_image.mp h with ⟨i, _, rfl⟩; simp at hEq
          · rcases Finset.mem_image.mp h with ⟨p, _, rfl⟩; simp at hEq
        · rcases Finset.mem_image.mp h with ⟨j, _, rfl⟩; simp at hEq)).symm
  have hcCA : eCA.card = a := by
    rw [Finset.card_image_of_injective _ (Sym2.map.injective fun _ _ h => Toft4V.cA.inj h),
      oddCycle_card_edgeFinset ha3]
  have hcMA : eMA.card = a := by
    rw [Finset.card_image_of_injective _ (fun i i' h => by simpa using h),
      Finset.card_univ, Fintype.card_fin]
  have hcAB : eAB.card = a * b := by
    rw [Finset.card_image_of_injective _ (fun p q h => by
        rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
        simp at h; exact Prod.ext h.1 h.2),
      Finset.card_product, Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
  have hcMB : eMB.card = b := by
    rw [Finset.card_image_of_injective _ (fun j j' h => by simpa using h),
      Finset.card_univ, Fintype.card_fin]
  have hcCB : eCB.card = b := by
    rw [Finset.card_image_of_injective _ (Sym2.map.injective fun _ _ h => Toft4V.cB.inj h),
      oddCycle_card_edgeFinset hb3]
  rw [hpart, Finset.card_union_of_disjoint h4, Finset.card_union_of_disjoint h3',
    Finset.card_union_of_disjoint h2, Finset.card_union_of_disjoint h1,
    hcCA, hcMA, hcAB, hcMB, hcCB]
  ring

/-- Vertex type for the Toft 5-critical step graph `toft5 H L`. -/
private inductive Toft5V (V : Type*) (L : ℕ) where
  | H (x : V)
  | A (x : V)
  | Y (j : Fin L)
  deriving DecidableEq

private def toft5VEquiv (V : Type*) (L : ℕ) : Toft5V V L ≃ (V ⊕ V) ⊕ Fin L where
  toFun
    | .H x => .inl (.inl x)
    | .A x => .inl (.inr x)
    | .Y j => .inr j
  invFun
    | .inl (.inl x) => .H x
    | .inl (.inr x) => .A x
    | .inr j => .Y j
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with (x | x) | j <;> rfl

private instance fintypeToft5V {V : Type*} [Fintype V] (L : ℕ) : Fintype (Toft5V V L) :=
  Fintype.ofEquiv _ (toft5VEquiv V L).symm

private lemma card_toft5V {V : Type*} [Fintype V] (L : ℕ) :
    Fintype.card (Toft5V V L) = 2 * Fintype.card V + L := by
  rw [Fintype.card_congr (toft5VEquiv V L)]
  simp only [Fintype.card_sum, Fintype.card_fin]
  ring

/-- Toft's 5-critical step: attach a 4-critical graph `H` via matching to an independent set `A`,
joined completely to an odd cycle `Y` of length `L`. -/
private def toft5 {V : Type*} (H : SimpleGraph V) (L : ℕ) : SimpleGraph (Toft5V V L) where
  Adj
    | .H x, .H y => H.Adj x y
    | .H x, .A y => x = y
    | .A x, .H y => x = y
    | .A _, .Y _ => True
    | .Y _, .A _ => True
    | .Y i, .Y j => (oddCycle L).Adj i j
    | _, _ => False
  symm := ⟨by
    rintro (x | x | i) (y | y | j) h <;> first | exact h.symm | exact h⟩
  loopless := ⟨by
    rintro (x | x | i) h
    · exact H.loopless.irrefl x h
    · exact False.elim h
    · exact (oddCycle L).loopless.irrefl i h⟩

private lemma fin4_avoid_to_fin3 (col0 : Fin 4) :
    ∃ g : Fin 4 → Fin 3, ∀ x y : Fin 4, x ≠ col0 → y ≠ col0 → g x = g y → x = y := by
  refine ⟨fun x => if h : x.val < col0.val then ⟨x.val, by omega⟩ else ⟨x.val - 1, by omega⟩, ?_⟩
  intro x y hx hy hEq
  have hx' : x.val ≠ col0.val := fun h => hx (Fin.ext h)
  have hy' : y.val ≠ col0.val := fun h => hy (Fin.ext h)
  have hxlt := x.isLt; have hylt := y.isLt; have hclt := col0.isLt
  dsimp only at hEq
  split_ifs at hEq with h1 h2 h2 <;>
  · have hval := congrArg Fin.val hEq
    dsimp only at hval
    exact Fin.ext (by omega)

private lemma toft5_deleteMatch_colorable {V : Type*}
    {H : SimpleGraph V} (hH : IsKCritical H 4) {L : ℕ} (hL3 : 3 ≤ L) (hLodd : L % 2 = 1)
    (x₀ : V) :
    ((toft5 H L).deleteEdges {s(.H x₀, .A x₀)}).Colorable 4 := by
  classical
  obtain ⟨cH, hcH⟩ := hH.deleteVert_colorable (by norm_num) x₀
  obtain ⟨colY, hY0, hYrest, hYadj⟩ :=
    oddCycle_color_special hL3 hLodd ⟨0, by omega⟩ (1 : Fin 4) 2 3 (by decide) (by decide) (by decide)
  have hY_ne0 : ∀ j, colY j ≠ 0 := by
    intro j
    by_cases hj : j = ⟨0, by omega⟩
    · subst hj; rw [hY0]; decide
    · rcases hYrest j hj with h | h <;> rw [h] <;> decide
  let col : Toft5V V L → Fin 4
    | .H x => if hx : x = x₀ then 0 else ⟨(cH ⟨x, hx⟩).val + 1, by have := (cH ⟨x, hx⟩).isLt; omega⟩
    | .A _ => 0
    | .Y j => colY j
  refine ⟨SimpleGraph.Coloring.mk col fun {u v} huv => ?_⟩
  rw [SimpleGraph.deleteEdges_adj] at huv
  rcases huv with ⟨hadj, hne⟩
  simp only [Set.mem_singleton_iff, Sym2.eq_iff, not_or] at hne
  cases u with
  | H x =>
    cases v with
    | H y =>
      by_cases hx : x = x₀
      · have hy : y ≠ x₀ := fun h => H.ne_of_adj hadj (hx.trans h.symm)
        simp only [col, hx, ↓reduceDIte, hy, ne_eq, Fin.ext_iff, Fin.val_zero]; omega
      · by_cases hy : y = x₀
        · simp only [col, hx, ↓reduceDIte, hy, ne_eq, Fin.ext_iff, Fin.val_zero]; omega
        · simp only [col, hx, ↓reduceDIte, hy, ne_eq, Fin.mk.injEq]
          intro hEq; exact hcH (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) hadj (Fin.ext (by omega))
    | A y =>
      change x = y at hadj; subst hadj
      have hx : x ≠ x₀ := fun h => hne.1 ⟨congrArg Toft5V.H h, congrArg Toft5V.A h⟩
      simp only [col, hx, ↓reduceDIte, ne_eq, Fin.ext_iff, Fin.val_zero]; omega
    | Y _ => exact False.elim hadj
  | A x =>
    cases v with
    | H y =>
      change x = y at hadj; subst hadj
      have hx : x ≠ x₀ := fun h => hne.2 ⟨congrArg Toft5V.A h, congrArg Toft5V.H h⟩
      simp only [col, hx, ↓reduceDIte, ne_eq, Fin.ext_iff, Fin.val_zero]; omega
    | A _ => exact False.elim hadj
    | Y j => exact (hY_ne0 j).symm
  | Y i =>
    cases v with
    | H _ => exact False.elim hadj
    | A _ => exact hY_ne0 i
    | Y j => exact hYadj i j hadj

private lemma toft5_deleteCross_colorable {V : Type*}
    {H : SimpleGraph V} (hH : IsKCritical H 4) {L : ℕ} (hL3 : 3 ≤ L) (hLodd : L % 2 = 1)
    (x₀ : V) (j₀ : Fin L) :
    ((toft5 H L).deleteEdges {s(.A x₀, .Y j₀)}).Colorable 4 := by
  classical
  obtain ⟨cH, hcH⟩ := hH.deleteVert_colorable (by norm_num) x₀
  obtain ⟨colY, hY0, hYrest, hYadj⟩ :=
    oddCycle_color_special hL3 hLodd j₀ (0 : Fin 4) 1 2 (by decide) (by decide) (by decide)
  have hY_ne3 : ∀ j, colY j ≠ 3 := by
    intro j
    by_cases hj : j = j₀
    · subst hj; rw [hY0]; decide
    · rcases hYrest j hj with h | h <;> rw [h] <;> decide
  let col : Toft5V V L → Fin 4
    | .H x => if hx : x = x₀ then 3 else ⟨(cH ⟨x, hx⟩).val, by have := (cH ⟨x, hx⟩).isLt; omega⟩
    | .A x => if x = x₀ then 0 else 3
    | .Y j => colY j
  refine ⟨SimpleGraph.Coloring.mk col fun {u v} huv => ?_⟩
  rw [SimpleGraph.deleteEdges_adj] at huv
  rcases huv with ⟨hadj, hne⟩
  simp only [Set.mem_singleton_iff, Sym2.eq_iff, not_or] at hne
  cases u with
  | H x =>
    cases v with
    | H y =>
      by_cases hx : x = x₀
      · have hy : y ≠ x₀ := fun h => H.ne_of_adj hadj (hx.trans h.symm)
        simp only [col, hx, ↓reduceDIte, hy, ne_eq, Fin.ext_iff]
        have := (cH ⟨y, hy⟩).isLt; change 3 ≠ (cH ⟨y, hy⟩).val; omega
      · by_cases hy : y = x₀
        · simp only [col, hx, ↓reduceDIte, hy, ne_eq, Fin.ext_iff]
          have := (cH ⟨x, hx⟩).isLt; change (cH ⟨x, hx⟩).val ≠ 3; omega
        · simp only [col, hx, ↓reduceDIte, hy, ne_eq, Fin.mk.injEq]
          intro hEq; exact hcH (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) hadj (Fin.ext hEq)
    | A y =>
      change x = y at hadj; subst hadj
      by_cases hx : x = x₀
      · simp [col, hx]
      · simp only [col, hx, ↓reduceDIte, ↓reduceIte, ne_eq, Fin.ext_iff]
        have := (cH ⟨x, hx⟩).isLt; change (cH ⟨x, hx⟩).val ≠ 3; omega
    | Y _ => exact False.elim hadj
  | A x =>
    cases v with
    | H y =>
      change x = y at hadj; subst hadj
      by_cases hx : x = x₀
      · simp [col, hx]
      · simp only [col, hx, ↓reduceDIte, ↓reduceIte, ne_eq, Fin.ext_iff]
        have := (cH ⟨x, hx⟩).isLt; change 3 ≠ (cH ⟨x, hx⟩).val; omega
    | A _ => exact False.elim hadj
    | Y j =>
      dsimp [col]
      by_cases hx : x = x₀
      · have hj : j ≠ j₀ := fun h => hne.1 ⟨congrArg Toft5V.A hx, congrArg Toft5V.Y h⟩
        simp only [hx, ↓reduceIte]
        rcases hYrest j hj with h | h <;> rw [h] <;> decide
      · simp only [hx, ↓reduceIte]
        exact (hY_ne3 j).symm
  | Y i =>
    cases v with
    | H _ => exact False.elim hadj
    | A x =>
      dsimp [col]
      by_cases hx : x = x₀
      · have hi : i ≠ j₀ := fun h => hne.2 ⟨congrArg Toft5V.Y h, congrArg Toft5V.A hx⟩
        simp only [hx, ↓reduceIte]
        rcases hYrest i hi with h | h <;> rw [h] <;> decide
      · simp only [hx, ↓reduceIte]
        exact hY_ne3 i
    | Y j => exact hYadj i j hadj

private lemma isKCritical_toft5 {V : Type*} [Fintype V]
    {H : SimpleGraph V} (hH : IsKCritical H 4) {L : ℕ} (hL3 : 3 ≤ L) (hLodd : L % 2 = 1) :
    IsKCritical (toft5 H L) 5 := by
  classical
  have hneV : Nonempty V := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hH.not_colorable_pred (by norm_num)
      ⟨SimpleGraph.Coloring.mk isEmptyElim (fun {x} => isEmptyElim x)⟩
  refine isKCritical_of_edge_colorable (by norm_num) ?_ ?_ ?_
  · -- Not 4-colorable
    rintro ⟨c⟩
    let SY : Finset (Fin 4) := Finset.univ.image (fun j : Fin L => c (.Y j))
    let SA : Finset (Fin 4) := Finset.univ.image (fun x : V => c (.A x))
    have hSY : 3 ≤ SY.card := by
      by_contra hlt
      have hle2 : SY.card ≤ 2 := by omega
      apply oddCycle_not_colorable_two hL3 hLodd
      let eqv : {a // a ∈ SY} ≃ Fin SY.card := Fintype.equivFinOfCardEq (Fintype.card_coe SY)
      refine ⟨SimpleGraph.Coloring.mk
        (fun j => ⟨(eqv ⟨c (.Y j), Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩).val,
          lt_of_lt_of_le (eqv _).isLt hle2⟩)
        fun {i j} hij => ?_⟩
      intro hEq
      have hEq' : c (.Y i) = c (.Y j) :=
        congrArg Subtype.val (eqv.injective (Fin.ext (Fin.mk.inj hEq)))
      exact c.valid (show (toft5 H L).Adj (.Y i) (.Y j) from hij) hEq'
    have hdisj : Disjoint SA SY := by
      rw [Finset.disjoint_left]
      intro col hA hY
      rcases Finset.mem_image.mp hA with ⟨x, _, rfl⟩
      rcases Finset.mem_image.mp hY with ⟨j, _, hEq⟩
      exact c.valid (show (toft5 H L).Adj (.A x) (.Y j) from trivial) hEq.symm
    have hSA : SA.card ≤ 1 := by
      have hsum : SA.card + SY.card ≤ 4 := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact (Finset.card_le_univ _).trans (by simp)
      omega
    obtain ⟨x₀⟩ := hneV
    let col0 : Fin 4 := c (.A x₀)
    have hAmono : ∀ x : V, c (.A x) = col0 := by
      intro x
      have hx : c (.A x) ∈ SA := Finset.mem_image_of_mem _ (Finset.mem_univ x)
      have hx0 : col0 ∈ SA := Finset.mem_image_of_mem _ (Finset.mem_univ x₀)
      exact Finset.card_le_one.mp hSA _ hx _ hx0
    obtain ⟨g, hg⟩ := fin4_avoid_to_fin3 col0
    apply hH.not_colorable_pred (by norm_num)
    refine ⟨SimpleGraph.Coloring.mk (fun x => g (c (.H x))) fun {x y} hxy => ?_⟩
    intro hEq
    have hx : c (.H x) ≠ col0 := by
      rw [← hAmono x]; exact c.valid (show (toft5 H L).Adj (.H x) (.A x) from rfl)
    have hy : c (.H y) ≠ col0 := by
      rw [← hAmono y]; exact c.valid (show (toft5 H L).Adj (.H y) (.A y) from rfl)
    exact c.valid (show (toft5 H L).Adj (.H x) (.H y) from hxy) (hg _ _ hx hy hEq)
  · -- Edge-critical
    intro e he
    induction e using Sym2.ind with
    | h u v =>
      have hadj : (toft5 H L).Adj u v := (toft5 H L).mem_edgeSet.mp he
      cases u with
      | H x =>
        cases v with
        | H y =>
          obtain ⟨cH⟩ := hH.deleteEdge_colorable (by norm_num) (H.mem_edgeSet.mpr hadj)
          obtain ⟨colY, hY0, hYrest, hYadj⟩ :=
            oddCycle_color_special hL3 hLodd ⟨0, by omega⟩ (1 : Fin 4) 2 3 (by decide) (by decide) (by decide)
          have hY_ne0 : ∀ j, colY j ≠ 0 := by
            intro j
            by_cases hj : j = ⟨0, by omega⟩
            · subst hj; rw [hY0]; decide
            · rcases hYrest j hj with h | h <;> rw [h] <;> decide
          let col : Toft5V V L → Fin 4
            | .H z => ⟨(cH z).val + 1, by have := (cH z).isLt; omega⟩
            | .A _ => 0
            | .Y j => colY j
          refine ⟨SimpleGraph.Coloring.mk col fun {r s} hrs => ?_⟩
          rw [SimpleGraph.deleteEdges_adj] at hrs
          rcases hrs with ⟨hr, hne⟩
          simp only [Set.mem_singleton_iff, Sym2.eq_iff, not_or] at hne
          cases r with
          | H a =>
            cases s with
            | H b =>
              have hc : cH a ≠ cH b := by
                apply cH.valid
                rw [SimpleGraph.deleteEdges_adj]
                refine ⟨hr, ?_⟩
                simp only [Set.mem_singleton_iff, Sym2.eq_iff, not_or]
                exact ⟨fun ⟨h1, h2⟩ => hne.1 ⟨congrArg Toft5V.H h1, congrArg Toft5V.H h2⟩,
                       fun ⟨h1, h2⟩ => hne.2 ⟨congrArg Toft5V.H h1, congrArg Toft5V.H h2⟩⟩
              simp only [col, ne_eq, Fin.mk.injEq]; intro hEq; exact hc (Fin.ext (by omega))
            | A _ => simp only [col, ne_eq, Fin.ext_iff, Fin.val_zero]; omega
            | Y _ => exact False.elim hr
          | A _ =>
            cases s with
            | H _ => simp only [col, ne_eq, Fin.ext_iff, Fin.val_zero]; omega
            | A _ => exact False.elim hr
            | Y j => exact (hY_ne0 j).symm
          | Y i =>
            cases s with
            | H _ => exact False.elim hr
            | A _ => exact hY_ne0 i
            | Y j => exact hYadj i j hr
        | A y =>
          change x = y at hadj; subst hadj
          exact toft5_deleteMatch_colorable hH hL3 hLodd x
        | Y _ => exact False.elim hadj
      | A x =>
        cases v with
        | H y =>
          change x = y at hadj; subst hadj; rw [Sym2.eq_swap]
          exact toft5_deleteMatch_colorable hH hL3 hLodd x
        | A _ => exact False.elim hadj
        | Y j => exact toft5_deleteCross_colorable hH hL3 hLodd x j
      | Y i =>
        cases v with
        | H _ => exact False.elim hadj
        | A x => rw [Sym2.eq_swap]; exact toft5_deleteCross_colorable hH hL3 hLodd x i
        | Y j =>
          obtain ⟨cY⟩ := oddCycle_deleteEdge_colorable_two hL3 hLodd ((oddCycle L).mem_edgeSet.mpr hadj)
          obtain ⟨cH⟩ := hH.colorable
          let col : Toft5V V L → Fin 4
            | .H x => cH x
            | .A x => if cH x = 2 then 3 else 2
            | .Y t => ⟨(cY t).val, by have := (cY t).isLt; omega⟩
          refine ⟨SimpleGraph.Coloring.mk col fun {r s} hrs => ?_⟩
          rw [SimpleGraph.deleteEdges_adj] at hrs
          rcases hrs with ⟨hr, hne⟩
          simp only [Set.mem_singleton_iff, Sym2.eq_iff, not_or] at hne
          cases r with
          | H a =>
            cases s with
            | H b => exact cH.valid hr
            | A b =>
              change a = b at hr; subst hr
              dsimp [col]; split_ifs with h2
              · rw [h2]; decide
              · exact h2
            | Y _ => exact False.elim hr
          | A a =>
            cases s with
            | H b =>
              change a = b at hr; subst hr
              dsimp [col]; split_ifs with h2
              · rw [h2]; decide
              · exact Ne.symm h2
            | A _ => exact False.elim hr
            | Y t =>
              dsimp [col]
              have ht := (cY t).isLt
              split_ifs <;> (intro hEq; have := congrArg Fin.val hEq; change _ = (cY t).val at this; omega)
          | Y t =>
            cases s with
            | H _ => exact False.elim hr
            | A _ =>
              dsimp [col]
              have ht := (cY t).isLt
              split_ifs <;> (intro hEq; have := congrArg Fin.val hEq; change (cY t).val = _ at this; omega)
            | Y t' =>
              have hc : cY t ≠ cY t' := by
                apply cY.valid
                rw [SimpleGraph.deleteEdges_adj]
                refine ⟨hr, ?_⟩
                simp only [Set.mem_singleton_iff, Sym2.eq_iff, not_or]
                exact ⟨fun ⟨h1, h2⟩ => hne.1 ⟨congrArg Toft5V.Y h1, congrArg Toft5V.Y h2⟩,
                       fun ⟨h1, h2⟩ => hne.2 ⟨congrArg Toft5V.Y h1, congrArg Toft5V.Y h2⟩⟩
              simp only [col, ne_eq, Fin.mk.injEq]
              exact fun h => hc (Fin.ext h)
  · rintro (x | x | j)
    · exact ⟨.A x, rfl⟩
    · exact ⟨.H x, rfl⟩
    · exact ⟨.Y ⟨(j.val + 1) % L, Nat.mod_lt _ (by omega)⟩, oddCycle_adj_of_succ hL3 rfl⟩

private lemma toft5_ncard_edges {V : Type*} [Fintype V]
    (H : SimpleGraph V) {L : ℕ} (hL3 : 3 ≤ L) :
    (toft5 H L).edgeSet.ncard =
      H.edgeSet.ncard + Fintype.card V + Fintype.card V * L + L := by
  classical
  rw [edgeSet_ncard_eq_card_edgeFinset (toft5 H L), edgeSet_ncard_eq_card_edgeFinset H]
  let eH : Finset (Sym2 (Toft5V V L)) := H.edgeFinset.image (Sym2.map Toft5V.H)
  let eM : Finset (Sym2 (Toft5V V L)) := Finset.univ.image (fun x : V => s(Toft5V.H x, Toft5V.A x))
  let eX : Finset (Sym2 (Toft5V V L)) :=
    (Finset.univ ×ˢ Finset.univ).image (fun p : V × Fin L => s(Toft5V.A p.1, Toft5V.Y p.2))
  let eY : Finset (Sym2 (Toft5V V L)) := (oddCycle L).edgeFinset.image (Sym2.map Toft5V.Y)
  have hpart : (toft5 H L).edgeFinset = ((eH ∪ eM) ∪ eX) ∪ eY := by
    ext e
    induction e using Sym2.ind with
    | h u v =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_union,
        Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and, eH, eM, eX, eY]
      constructor
      · intro h
        cases u <;> cases v <;> try exact False.elim h
        · left; left; left; exact ⟨s(_, _), h, rfl⟩
        · change _ = _ at h; subst h; left; left; right; exact ⟨_, rfl⟩
        · change _ = _ at h; subst h; left; left; right; exact ⟨_, Sym2.eq_swap⟩
        · left; right; exact ⟨(_, _), rfl⟩
        · left; right; exact ⟨(_, _), Sym2.eq_swap⟩
        · right; exact ⟨s(_, _), h, rfl⟩
      · rintro ((((⟨e', he', hEq⟩ | ⟨x, hEq⟩) | ⟨p, hEq⟩) | ⟨e', he', hEq⟩))
        · induction e' using Sym2.ind with
          | h a b =>
            change s(Toft5V.H a, Toft5V.H b) = s(u, v) at hEq
            rw [Sym2.eq_iff] at hEq
            rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact he'
            · exact he'.symm
        · rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
        · rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> trivial
        · induction e' using Sym2.ind with
          | h a b =>
            change s(Toft5V.Y a, Toft5V.Y b) = s(u, v) at hEq
            rw [Sym2.eq_iff] at hEq
            rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact he'
            · exact he'.symm
  have disj_of_tag : ∀ (S T : Finset (Sym2 (Toft5V V L))) (P : Sym2 (Toft5V V L) → Prop),
      (∀ e ∈ S, P e) → (∀ e ∈ T, ¬ P e) → Disjoint S T := by
    intro S T P hS hT
    rw [Finset.disjoint_left]
    exact fun e heS heT => hT e heT (hS e heS)
  have h1 : Disjoint eH eM := disj_of_tag _ _ (fun e => ∃ a b, e = s(.H a, .H b))
    (by rintro e he; rcases Finset.mem_image.mp he with ⟨e', _, rfl⟩
        induction e' using Sym2.ind with | h a b => exact ⟨a, b, rfl⟩)
    (by rintro e he ⟨a, b, hEq⟩; rcases Finset.mem_image.mp he with ⟨x, _, rfl⟩; simp at hEq)
  have h2 : Disjoint (eH ∪ eM) eX := disj_of_tag _ _ (fun e => ∃ a z, e = s(.H a, z))
    (by rintro e he; rcases Finset.mem_union.mp he with h | h
        · rcases Finset.mem_image.mp h with ⟨e', _, rfl⟩
          induction e' using Sym2.ind with | h a b => exact ⟨a, .H b, rfl⟩
        · rcases Finset.mem_image.mp h with ⟨x, _, rfl⟩; exact ⟨x, .A x, rfl⟩)
    (by rintro e he ⟨a, z, hEq⟩; rcases Finset.mem_image.mp he with ⟨p, _, rfl⟩; simp at hEq)
  have h3 : Disjoint ((eH ∪ eM) ∪ eX) eY := (disj_of_tag eY _
    (fun e => ∃ i j, e = s(.Y i, .Y j))
    (by rintro e he; rcases Finset.mem_image.mp he with ⟨e', _, rfl⟩
        induction e' using Sym2.ind with | h i j => exact ⟨i, j, rfl⟩)
    (by rintro e he ⟨i, j, hEq⟩
        rcases Finset.mem_union.mp he with h | h
        · rcases Finset.mem_union.mp h with h | h
          · rcases Finset.mem_image.mp h with ⟨e', _, rfl⟩
            induction e' using Sym2.ind with
            | h a b => change s(Toft5V.H a, Toft5V.H b) = s(.Y i, .Y j) at hEq; simp at hEq
          · rcases Finset.mem_image.mp h with ⟨x, _, rfl⟩; simp at hEq
        · rcases Finset.mem_image.mp h with ⟨p, _, rfl⟩; simp at hEq)).symm
  have hcH : eH.card = H.edgeFinset.card :=
    Finset.card_image_of_injective _ (Sym2.map.injective fun _ _ h => Toft5V.H.inj h)
  have hcM : eM.card = Fintype.card V := by
    rw [Finset.card_image_of_injective _ (fun x y h => by simpa using h), Finset.card_univ]
  have hcX : eX.card = Fintype.card V * L := by
    rw [Finset.card_image_of_injective _ (fun p q h => by
        rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
        simp at h; exact Prod.ext h.1 h.2),
      Finset.card_product, Finset.card_univ, Finset.card_univ, Fintype.card_fin]
  have hcY : eY.card = L := by
    rw [Finset.card_image_of_injective _ (Sym2.map.injective fun _ _ h => Toft5V.Y.inj h),
      oddCycle_card_edgeFinset hL3]
  rw [hpart, Finset.card_union_of_disjoint h3, Finset.card_union_of_disjoint h2,
    Finset.card_union_of_disjoint h1, hcH, hcM, hcX, hcY]

/-! ### Section 4: Lower Bounds and Disproof of the Conjectured Asymptotic -/

private lemma exists_edge_of_isKCritical_four {V : Type*} {G : SimpleGraph V}
    (hG : IsKCritical G 4) : ∃ u v : V, G.Adj u v := by
  by_contra h
  push Not at h
  apply hG.not_colorable_pred (by norm_num)
  exact ⟨SimpleGraph.Coloring.mk (fun _ => (0 : Fin 3)) fun {a b} hab => absurd hab (h a b)⟩

private lemma exists_hajos_iter (t : ℕ) :
    ∀ {n₀ : ℕ} (G : SimpleGraph (Fin n₀)), IsKCritical G 4 →
      ∃ G' : SimpleGraph (Fin (n₀ + 3 * t)),
        IsKCritical G' 4 ∧ G.edgeSet.ncard ≤ G'.edgeSet.ncard := by
  classical
  induction t with
  | zero =>
    intro n₀ G hG
    exact ⟨G, hG, le_rfl⟩
  | succ t ih =>
    intro n₀ G hG
    obtain ⟨G₁, hG₁, hle₁⟩ := ih G hG
    obtain ⟨u, v, huv⟩ := exists_edge_of_isKCritical_four hG₁
    let H := hajosK4 G₁ u v
    have hH : IsKCritical H 4 := isKCritical_hajosK4 hG₁ huv
    have hcard : Fintype.card (Fin (n₀ + 3 * t) ⊕ Fin 3) = n₀ + 3 * (t + 1) := by
      simp only [Fintype.card_sum, Fintype.card_fin]; omega
    let eqv : (Fin (n₀ + 3 * t) ⊕ Fin 3) ≃ Fin (n₀ + 3 * (t + 1)) :=
      Fintype.equivFinOfCardEq hcard
    let G' : SimpleGraph (Fin (n₀ + 3 * (t + 1))) := H.map eqv.toEmbedding
    let iso : H ≃g G' := SimpleGraph.Iso.map eqv H
    refine ⟨G', hH.congr iso, ?_⟩
    have hedges : G'.edgeSet.ncard = H.edgeSet.ncard := by
      rw [edgeSet_ncard_eq_card_edgeFinset G', edgeSet_ncard_eq_card_edgeFinset H,
        ← iso.card_edgeFinset_eq]
    rw [hedges]
    exact hle₁.trans (hajosK4_ncard_ge G₁ huv)

private lemma exists_four_critical_dense (n : ℕ) (hn : 21 ≤ n) :
    ∃ G : SimpleGraph (Fin n), IsKCritical G 4 ∧ (n - 9) ^ 2 ≤ 16 * G.edgeSet.ncard := by
  classical
  let t : ℕ := (4 - n % 4) % 4
  have ht : t ≤ 3 := by omega
  have hmod : (n - 3 * t) % 4 = 0 := by omega
  have hge12 : 12 ≤ n - 3 * t := by omega
  let p : ℕ := (n - 3 * t) / 4
  have hp3 : 3 ≤ p := by omega
  have h4p : 4 * p + 3 * t = n := by omega
  let a : ℕ := if p % 2 = 1 then p else p - 1
  let b : ℕ := if p % 2 = 1 then p else p + 1
  have ha3 : 3 ≤ a := by dsimp [a]; split_ifs <;> omega
  have hb3 : 3 ≤ b := by dsimp [b]; split_ifs <;> omega
  have haodd : a % 2 = 1 := by dsimp [a]; split_ifs <;> omega
  have hbodd : b % 2 = 1 := by dsimp [b]; split_ifs <;> omega
  have hab_sum : 2 * a + 2 * b = 4 * p := by dsimp [a, b]; split_ifs <;> omega
  have hab_prod : p ^ 2 ≤ a * b + 2 * a + 2 * b := by
    dsimp [a, b]
    split_ifs with hp
    · nlinarith
    · have : (p - 1) * (p + 1) + 1 = p ^ 2 := by
        zify [show 1 ≤ p by omega]; ring
      omega
  have hcard0 : Fintype.card (Toft4V a b) = 4 * p := by
    rw [card_toft4V, hab_sum]
  let eqv0 : Toft4V a b ≃ Fin (4 * p) := Fintype.equivFinOfCardEq hcard0
  let G₀ : SimpleGraph (Fin (4 * p)) := (toft4 a b).map eqv0.toEmbedding
  let iso0 : toft4 a b ≃g G₀ := SimpleGraph.Iso.map eqv0 (toft4 a b)
  have hG₀ : IsKCritical G₀ 4 := (isKCritical_toft4 ha3 haodd hb3 hbodd).congr iso0
  have hE₀ : G₀.edgeSet.ncard = a * b + 2 * a + 2 * b := by
    rw [edgeSet_ncard_eq_card_edgeFinset G₀, ← iso0.card_edgeFinset_eq,
      ← edgeSet_ncard_eq_card_edgeFinset (toft4 a b), toft4_ncard_edges ha3 hb3]
  obtain ⟨G₁, hG₁, hle⟩ := exists_hajos_iter t G₀ hG₀
  let eqv1 : Fin (4 * p + 3 * t) ≃ Fin n := finCongr h4p
  let G' : SimpleGraph (Fin n) := G₁.map eqv1.toEmbedding
  let iso1 : G₁ ≃g G' := SimpleGraph.Iso.map eqv1 G₁
  have hE' : G'.edgeSet.ncard = G₁.edgeSet.ncard := by
    rw [edgeSet_ncard_eq_card_edgeFinset G', edgeSet_ncard_eq_card_edgeFinset G₁,
      ← iso1.card_edgeFinset_eq]
  refine ⟨G', hG₁.congr iso1, ?_⟩
  have h4p_ge : n - 9 ≤ 4 * p := by omega
  calc (n - 9) ^ 2 ≤ (4 * p) ^ 2 := Nat.pow_le_pow_left h4p_ge 2
    _ = 16 * p ^ 2 := by ring
    _ ≤ 16 * (a * b + 2 * a + 2 * b) := Nat.mul_le_mul_left 16 hab_prod
    _ = 16 * G₀.edgeSet.ncard := by rw [hE₀]
    _ ≤ 16 * G₁.edgeSet.ncard := Nat.mul_le_mul_left 16 hle
    _ = 16 * G'.edgeSet.ncard := by rw [hE']

private lemma le_f_of_ncard {V : Type*} [Fintype V] {k n M : ℕ}
    (G : SimpleGraph V) (hcard : Fintype.card V = n) (hcrit : IsKCritical G k)
    (hM : M ≤ G.edgeSet.ncard) : M ≤ f k n := by
  classical
  rw [edgeSet_ncard_eq_card_edgeFinset G] at hM
  exact le_f_of_isKCritical G hcard hcrit hM

private lemma erdos_917_parts_i_aux (k : ℕ) (hk : 4 ≤ k) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ 2 ≤ (f k n : ℝ) := by
  classical
  refine ⟨1 / 20, by norm_num, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨20 * (k + 9) + 100, fun n hn => ?_⟩
  have hle_nat : (n - (k - 4) - 9) ^ 2 ≤ 16 * f k n := by
    by_cases hk4 : k = 4
    · subst hk4
      obtain ⟨G, hG, hE⟩ := exists_four_critical_dense n (by omega)
      have hf : G.edgeSet.ncard ≤ f 4 n := le_f_of_ncard G (Fintype.card_fin n) hG le_rfl
      simpa using hE.trans (Nat.mul_le_mul_left 16 hf)
    · have hk5 : 5 ≤ k := by omega
      let m := n - (k - 4)
      have hm21 : 21 ≤ m := by omega
      obtain ⟨G₄, hG₄, hE₄⟩ := exists_four_critical_dense m hm21
      let K := (⊤ : SimpleGraph (Fin (k - 4)))
      have hK : IsKCritical K (k - 4) := isKCritical_completeGraph (by omega)
      let J := diracJoin G₄ K
      have hJ : IsKCritical J k := by
        have h := isKCritical_diracJoin (by norm_num) (by omega) hG₄ hK
        have hEq : 4 + (k - 4) = k := by omega
        rwa [hEq] at h
      have hcardJ : Fintype.card (Fin m ⊕ Fin (k - 4)) = n := by
        simp only [Fintype.card_sum, Fintype.card_fin]; omega
      have hEJ : G₄.edgeSet.ncard ≤ J.edgeSet.ncard := by
        rw [edgeSet_ncard_eq_card_edgeFinset G₄, edgeSet_ncard_eq_card_edgeFinset J,
          diracJoin_card_edgeFinset]
        omega
      have hf : J.edgeSet.ncard ≤ f k n := le_f_of_ncard J hcardJ hJ le_rfl
      exact hE₄.trans (Nat.mul_le_mul_left 16 (hEJ.trans hf))
  have hsub : ((n - (k - 4) - 9 : ℕ) : ℝ) = (n : ℝ) - ((k - 4 + 9 : ℕ) : ℝ) := by
    have hle1 : k - 4 + 9 ≤ n := by omega
    have hEq : n - (k - 4) - 9 = n - (k - 4 + 9) := by omega
    rw [hEq, Nat.cast_sub hle1]
  have hreal : ((n - (k - 4) - 9 : ℕ) : ℝ) ^ 2 ≤ 16 * (f k n : ℝ) := by
    exact_mod_cast hle_nat
  rw [hsub] at hreal
  have hA : ((k - 4 + 9 : ℕ) : ℝ) ≤ (n : ℝ) / 20 := by
    have : 20 * (k - 4 + 9) ≤ n := by omega
    have h' : (20 : ℝ) * ((k - 4 + 9 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
    linarith
  have hn_pos : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hsq : (19 / 20 * (n : ℝ)) ^ 2 ≤ ((n : ℝ) - ((k - 4 + 9 : ℕ) : ℝ)) ^ 2 := by
    nlinarith
  nlinarith

private lemma erdos_917_lower_mod0 (k N : ℕ) (hk : 6 ≤ k) (h0 : k % 3 = 0) :
    ∃ n ≥ N, 1 / 2 * (1 - 1 / (((k / 3 : ℕ) : ℝ) + delta k)) * (n : ℝ) ^ 2 ≤ (f k n : ℝ) := by
  classical
  set q : ℕ := k / 3 with hqdef
  have hq2 : 2 ≤ q := by omega
  set s : ℕ := 2 * N + 3 with hsdef
  have hs3 : 3 ≤ s := by omega
  have hsodd : s % 2 = 1 := by omega
  have hsN : N ≤ s := by omega
  have hk_eq : 3 * ((q - 1) + 1) = k := by omega
  let G := multiOddCycle (q - 1) s
  have hG : IsKCritical G k := by
    have h := isKCritical_multiOddCycle (q - 1) hs3 hsodd
    rwa [hk_eq] at h
  let n := q * s
  have hcard : Fintype.card (MultiOddV (q - 1) s) = n := by
    rw [card_multiOddV]; dsimp [n]; congr 1; omega
  have hf : G.edgeSet.ncard ≤ f k n := le_f_of_ncard G hcard hG le_rfl
  have hE2 : 2 * G.edgeSet.ncard = q * (q - 1) * s ^ 2 + 2 * q * s := by
    have h := multiOddCycle_two_mul_edges (q - 1) hs3
    have hq1 : (q - 1) + 1 = q := by omega
    rw [hq1] at h
    exact h
  refine ⟨n, hsN.trans (Nat.le_mul_of_pos_left s (by omega)), ?_⟩
  simp only [delta, h0, ↓reduceIte, add_zero]
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hE2R : (q : ℝ) * ((q : ℝ) - 1) * (s : ℝ) ^ 2 ≤ 2 * (f k n : ℝ) := by
    have h1 : q * (q - 1) * s ^ 2 ≤ 2 * f k n := by omega
    have h1R : ((q * (q - 1) * s ^ 2 : ℕ) : ℝ) ≤ ((2 * f k n : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast [Nat.cast_sub (show 1 ≤ q by omega)] at h1R
    exact h1R
  have hnR : (n : ℝ) = (q : ℝ) * (s : ℝ) := by dsimp [n]; push_cast; rfl
  rw [hnR]
  have hident : 1 / 2 * (1 - 1 / (q : ℝ)) * ((q : ℝ) * (s : ℝ)) ^ 2 =
      1 / 2 * ((q : ℝ) * ((q : ℝ) - 1) * (s : ℝ) ^ 2) := by
    field_simp
  rw [hident]
  linarith only [hE2R]

private lemma erdos_917_lower_mod1 (k N : ℕ) (hk : 6 ≤ k) (h1 : k % 3 = 1) :
    ∃ n ≥ N, 1 / 2 * (1 - 1 / (((k / 3 : ℕ) : ℝ) + delta k)) * (n : ℝ) ^ 2 ≤ (f k n : ℝ) := by
  classical
  set q : ℕ := k / 3 with hqdef
  have hq2 : 2 ≤ q := by omega
  set s : ℕ := 2 * N + 3 with hsdef
  have hs3 : 3 ≤ s := by omega
  have hsodd : s % 2 = 1 := by omega
  have hsN : N ≤ s := by omega
  have hL3 : 3 ≤ 7 * s := by omega
  have hLodd : (7 * s) % 2 = 1 := by omega
  have ha3 : 3 ≤ 2 * s - 1 := by omega
  have haodd : (2 * s - 1) % 2 = 1 := by omega
  have hb3 : 3 ≤ 2 * s + 1 := by omega
  have hbodd : (2 * s + 1) % 2 = 1 := by omega
  let M := multiOddCycle (q - 2) (7 * s)
  let H := toft4 (2 * s - 1) (2 * s + 1)
  let G := diracJoin M H
  have hM : IsKCritical M (3 * (q - 1)) := by
    have h := isKCritical_multiOddCycle (q - 2) hL3 hLodd
    have hq2' : (q - 2) + 1 = q - 1 := by omega
    rwa [hq2'] at h
  have hH : IsKCritical H 4 := isKCritical_toft4 ha3 haodd hb3 hbodd
  have hG : IsKCritical G k := by
    have h := isKCritical_diracJoin (by omega) (by norm_num) hM hH
    have hk_eq : 3 * (q - 1) + 4 = k := by omega
    rwa [hk_eq] at h
  let n := (7 * q + 1) * s
  have hcardM : Fintype.card (MultiOddV (q - 2) (7 * s)) = (q - 1) * (7 * s) := by
    rw [card_multiOddV]; congr 1; omega
  have hcardH : Fintype.card (Toft4V (2 * s - 1) (2 * s + 1)) = 8 * s := by
    rw [card_toft4V]; omega
  have hcardG : Fintype.card (MultiOddV (q - 2) (7 * s) ⊕ Toft4V (2 * s - 1) (2 * s + 1)) = n := by
    rw [Fintype.card_sum, hcardM, hcardH]; dsimp [n]
    zify [show 1 ≤ q by omega]; ring
  have hf : G.edgeSet.ncard ≤ f k n := le_f_of_ncard G hcardG hG le_rfl
  have hEM : 2 * M.edgeSet.ncard = (q - 1) * (q - 2) * (7 * s) ^ 2 + 2 * (q - 1) * (7 * s) := by
    have h := multiOddCycle_two_mul_edges (q - 2) hL3
    have hq2' : (q - 2) + 1 = q - 1 := by omega
    rwa [hq2'] at h
  have hEH : H.edgeSet.ncard + 1 = 4 * s ^ 2 + 8 * s := by
    rw [toft4_ncard_edges ha3 hb3]
    zify [show 1 ≤ 2 * s by omega]; ring
  have hEG : G.edgeSet.ncard = M.edgeSet.ncard + H.edgeSet.ncard + (q - 1) * (7 * s) * (8 * s) := by
    rw [edgeSet_ncard_eq_card_edgeFinset G, diracJoin_card_edgeFinset,
      ← edgeSet_ncard_eq_card_edgeFinset M, ← edgeSet_ncard_eq_card_edgeFinset H,
      hcardM, hcardH]
  have hE2_bound : (7 * q + 1) * (7 * q - 6) * s ^ 2 ≤ 2 * G.edgeSet.ncard := by
    zify [show 6 ≤ 7 * q by omega, show 1 ≤ q by omega, show 2 ≤ q by omega] at hEM hEH hEG ⊢
    have hdiff : 2 * (G.edgeSet.ncard : ℤ) - (7 * (q : ℤ) + 1) * (7 * (q : ℤ) - 6) * (s : ℤ) ^ 2 =
        2 * (7 * (q : ℤ) + 1) * (s : ℤ) - 2 := by
      linear_combination 2 * hEG + hEM + 2 * hEH
    have hqZ : (2 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq2
    have hsZ : (3 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs3
    have hpos : (1 : ℤ) ≤ (7 * (q : ℤ) + 1) * (s : ℤ) := by nlinarith only [hqZ, hsZ]
    linarith only [hdiff, hpos]
  refine ⟨n, hsN.trans (Nat.le_mul_of_pos_left s (by omega)), ?_⟩
  simp only [delta, h1, one_ne_zero, ↓reduceIte]
  have hE2R : (7 * (q : ℝ) + 1) * (7 * (q : ℝ) - 6) * (s : ℝ) ^ 2 ≤ 2 * (f k n : ℝ) := by
    have h1' : (7 * q + 1) * (7 * q - 6) * s ^ 2 ≤ 2 * f k n := hE2_bound.trans (by omega)
    have h1R : (((7 * q + 1) * (7 * q - 6) * s ^ 2 : ℕ) : ℝ) ≤ ((2 * f k n : ℕ) : ℝ) := by
      exact_mod_cast h1'
    push_cast [Nat.cast_sub (show 6 ≤ 7 * q by omega)] at h1R
    exact h1R
  have hnR : (n : ℝ) = (7 * (q : ℝ) + 1) * (s : ℝ) := by dsimp [n]; push_cast; rfl
  rw [hnR]
  have hpos : (0 : ℝ) < 7 * (q : ℝ) + 1 := by positivity
  have hident : 1 / 2 * (1 - 1 / ((q : ℝ) + 1 / 7)) * ((7 * (q : ℝ) + 1) * (s : ℝ)) ^ 2 =
      1 / 2 * ((7 * (q : ℝ) + 1) * (7 * (q : ℝ) - 6) * (s : ℝ) ^ 2) := by
    have hpos_ne : 7 * (q : ℝ) + 1 ≠ 0 := ne_of_gt hpos
    have h1' : 1 - 1 / ((q : ℝ) + 1 / 7) = (7 * (q : ℝ) - 6) / (7 * (q : ℝ) + 1) := by
      have h7 : (q : ℝ) + 1 / 7 = (7 * (q : ℝ) + 1) / 7 := by ring
      rw [h7, one_div_div, sub_eq_iff_eq_add, ← add_div]
      exact (eq_div_iff hpos_ne).mpr (by ring)
    rw [h1']
    calc 1 / 2 * ((7 * (q : ℝ) - 6) / (7 * (q : ℝ) + 1)) * ((7 * (q : ℝ) + 1) * (s : ℝ)) ^ 2
        = 1 / 2 * ((7 * (q : ℝ) - 6) * (((7 * (q : ℝ) + 1) / (7 * (q : ℝ) + 1)) *
            ((7 * (q : ℝ) + 1) * (s : ℝ) ^ 2))) := by ring
      _ = 1 / 2 * ((7 * (q : ℝ) + 1) * (7 * (q : ℝ) - 6) * (s : ℝ) ^ 2) := by
          rw [div_self hpos_ne]; ring
  rw [hident]
  linarith only [hE2R]

private lemma erdos_917_lower_mod2 (k N : ℕ) (hk : 6 ≤ k) (h2 : k % 3 = 2) :
    ∃ n ≥ N, 1 / 2 * (1 - 1 / (((k / 3 : ℕ) : ℝ) + delta k)) * (n : ℝ) ^ 2 ≤ (f k n : ℝ) := by
  classical
  set q : ℕ := k / 3 with hqdef
  have hq2 : 2 ≤ q := by omega
  set s : ℕ := 2 * N + 3 with hsdef
  have hs3 : 3 ≤ s := by omega
  have hsodd : s % 2 = 1 := by omega
  have hsN : N ≤ s := by omega
  have hL3 : 3 ≤ 23 * s := by omega
  have hLodd : (23 * s) % 2 = 1 := by omega
  have hY3 : 3 ≤ 15 * s := by omega
  have hYodd : (15 * s) % 2 = 1 := by omega
  have ha3 : 3 ≤ 2 * s - 1 := by omega
  have haodd : (2 * s - 1) % 2 = 1 := by omega
  have hb3 : 3 ≤ 2 * s + 1 := by omega
  have hbodd : (2 * s + 1) % 2 = 1 := by omega
  let M := multiOddCycle (q - 2) (23 * s)
  let H4 := toft4 (2 * s - 1) (2 * s + 1)
  let H5 := toft5 H4 (15 * s)
  let G := diracJoin M H5
  have hM : IsKCritical M (3 * (q - 1)) := by
    have h := isKCritical_multiOddCycle (q - 2) hL3 hLodd
    have hq2' : (q - 2) + 1 = q - 1 := by omega
    rwa [hq2'] at h
  have hH4 : IsKCritical H4 4 := isKCritical_toft4 ha3 haodd hb3 hbodd
  have hH5 : IsKCritical H5 5 := isKCritical_toft5 hH4 hY3 hYodd
  have hG : IsKCritical G k := by
    have h := isKCritical_diracJoin (by omega) (by norm_num) hM hH5
    have hk_eq : 3 * (q - 1) + 5 = k := by omega
    rwa [hk_eq] at h
  let n := (23 * q + 8) * s
  have hcardM : Fintype.card (MultiOddV (q - 2) (23 * s)) = (q - 1) * (23 * s) := by
    rw [card_multiOddV]; congr 1; omega
  have hcardH4 : Fintype.card (Toft4V (2 * s - 1) (2 * s + 1)) = 8 * s := by
    rw [card_toft4V]; omega
  have hcardH5 : Fintype.card (Toft5V (Toft4V (2 * s - 1) (2 * s + 1)) (15 * s)) = 31 * s := by
    rw [card_toft5V, hcardH4]; omega
  have hcardG : Fintype.card (MultiOddV (q - 2) (23 * s) ⊕
      Toft5V (Toft4V (2 * s - 1) (2 * s + 1)) (15 * s)) = n := by
    rw [Fintype.card_sum, hcardM, hcardH5]; dsimp [n]
    zify [show 1 ≤ q by omega]; ring
  have hf : G.edgeSet.ncard ≤ f k n := le_f_of_ncard G hcardG hG le_rfl
  have hEM : 2 * M.edgeSet.ncard = (q - 1) * (q - 2) * (23 * s) ^ 2 + 2 * (q - 1) * (23 * s) := by
    have h := multiOddCycle_two_mul_edges (q - 2) hL3
    have hq2' : (q - 2) + 1 = q - 1 := by omega
    rwa [hq2'] at h
  have hEH4 : H4.edgeSet.ncard + 1 = 4 * s ^ 2 + 8 * s := by
    rw [toft4_ncard_edges ha3 hb3]
    zify [show 1 ≤ 2 * s by omega]; ring
  have hEH5 : H5.edgeSet.ncard + 1 = 124 * s ^ 2 + 31 * s := by
    rw [toft5_ncard_edges H4 hY3, hcardH4]
    have hmul : 8 * s * (15 * s) = 120 * s ^ 2 := by ring
    omega
  have hEG : G.edgeSet.ncard = M.edgeSet.ncard + H5.edgeSet.ncard + (q - 1) * (23 * s) * (31 * s) := by
    rw [edgeSet_ncard_eq_card_edgeFinset G, diracJoin_card_edgeFinset,
      ← edgeSet_ncard_eq_card_edgeFinset M, ← edgeSet_ncard_eq_card_edgeFinset H5,
      hcardM, hcardH5]
  have hE2_bound : (23 * q + 8) * (23 * q - 15) * s ^ 2 ≤ 2 * G.edgeSet.ncard := by
    zify [show 15 ≤ 23 * q by omega, show 1 ≤ q by omega, show 2 ≤ q by omega] at hEM hEH5 hEG ⊢
    have hdiff : 2 * (G.edgeSet.ncard : ℤ) - (23 * (q : ℤ) + 8) * (23 * (q : ℤ) - 15) * (s : ℤ) ^ 2 =
        2 * (23 * (q : ℤ) + 8) * (s : ℤ) - 2 := by
      linear_combination 2 * hEG + hEM + 2 * hEH5
    have hqZ : (2 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq2
    have hsZ : (3 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs3
    have hpos : (1 : ℤ) ≤ (23 * (q : ℤ) + 8) * (s : ℤ) := by nlinarith only [hqZ, hsZ]
    linarith only [hdiff, hpos]
  refine ⟨n, hsN.trans (Nat.le_mul_of_pos_left s (by omega)), ?_⟩
  have h0' : k % 3 ≠ 0 := by omega
  have h1' : k % 3 ≠ 1 := by omega
  simp only [delta, h0', h1', ↓reduceIte]
  have hE2R : (23 * (q : ℝ) + 8) * (23 * (q : ℝ) - 15) * (s : ℝ) ^ 2 ≤ 2 * (f k n : ℝ) := by
    have h1 : (23 * q + 8) * (23 * q - 15) * s ^ 2 ≤ 2 * f k n := hE2_bound.trans (by omega)
    have h1R : (((23 * q + 8) * (23 * q - 15) * s ^ 2 : ℕ) : ℝ) ≤ ((2 * f k n : ℕ) : ℝ) := by
      exact_mod_cast h1
    push_cast [Nat.cast_sub (show 15 ≤ 23 * q by omega)] at h1R
    exact h1R
  have hnR : (n : ℝ) = (23 * (q : ℝ) + 8) * (s : ℝ) := by dsimp [n]; push_cast; rfl
  rw [hnR]
  have hpos : (0 : ℝ) < 23 * (q : ℝ) + 8 := by positivity
  have hident : 1 / 2 * (1 - 1 / ((q : ℝ) + 24 / 69)) * ((23 * (q : ℝ) + 8) * (s : ℝ)) ^ 2 =
      1 / 2 * ((23 * (q : ℝ) + 8) * (23 * (q : ℝ) - 15) * (s : ℝ) ^ 2) := by
    have hpos_ne : 23 * (q : ℝ) + 8 ≠ 0 := ne_of_gt hpos
    have h1 : 1 - 1 / ((q : ℝ) + 24 / 69) = (23 * (q : ℝ) - 15) / (23 * (q : ℝ) + 8) := by
      have h23 : (q : ℝ) + 24 / 69 = (23 * (q : ℝ) + 8) / 23 := by ring
      rw [h23, one_div_div, ← div_self hpos_ne, ← sub_div]
      congr 1; ring
    rw [h1]
    calc 1 / 2 * ((23 * (q : ℝ) - 15) / (23 * (q : ℝ) + 8)) * ((23 * (q : ℝ) + 8) * (s : ℝ)) ^ 2
        = 1 / 2 * ((23 * (q : ℝ) - 15) * (((23 * (q : ℝ) + 8) / (23 * (q : ℝ) + 8)) *
            ((23 * (q : ℝ) + 8) * (s : ℝ) ^ 2))) := by ring
      _ = 1 / 2 * ((23 * (q : ℝ) + 8) * (23 * (q : ℝ) - 15) * (s : ℝ) ^ 2) := by
          rw [div_self hpos_ne]; ring
  rw [hident]
  linarith only [hE2R]

private lemma erdos_917_lower_construction_aux (k : ℕ) (hk : 6 ≤ k) :
    ∃ᶠ n : ℕ in atTop,
      1 / 2 * (1 - 1 / (((k / 3 : ℕ) : ℝ) + delta k)) * (n : ℝ) ^ 2 ≤ (f k n : ℝ) := by
  rw [Filter.frequently_atTop]
  intro N
  have hmod3 : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hmod3 with h0 | h1 | h2
  · exact erdos_917_lower_mod0 k N hk h0
  · exact erdos_917_lower_mod1 k N hk h1
  · exact erdos_917_lower_mod2 k N hk h2

private lemma erdos_917_not_asymptotic_aux (k : ℕ) (hk : 6 ≤ k) (h3 : ¬ 3 ∣ k) :
    ¬ (fun n : ℕ ↦ (f k n : ℝ)) ~[atTop] conjecturedValue k := by
  intro hequiv
  have hmod : k % 3 ≠ 0 := fun h => h3 (Nat.dvd_of_mod_eq_zero h)
  have hdelta : 0 < delta k := by
    simp only [delta, hmod, ↓reduceIte]
    split_ifs <;> norm_num
  set q : ℝ := ((k / 3 : ℕ) : ℝ) with hqdef
  have hq2 : (2 : ℝ) ≤ q := by dsimp [q]; exact_mod_cast (show 2 ≤ k / 3 by omega)
  set A : ℝ := 1 / 2 * (1 - 1 / q)
  set B : ℝ := 1 / 2 * (1 - 1 / (q + delta k))
  have hApos : 0 < A := by
    have : 1 / q ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    dsimp [A]; linarith
  have hAB : A < B := by
    have : 1 / (q + delta k) < 1 / q := by
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]
      linarith
    dsimp [A, B]; linarith
  have hev_lo := (Asymptotics.IsEquivalent.isLittleO hequiv).def (show 0 < (B - A) / (2 * A) by positivity)
  have hev_pos : ∀ᶠ n : ℕ in atTop, 1 ≤ n := Filter.eventually_ge_atTop 1
  have hfreq := erdos_917_lower_construction_aux k hk
  have hboth := hfreq.and_eventually (hev_lo.and hev_pos)
  obtain ⟨n, hBn, hlo, hn1⟩ := hboth.exists
  have hn_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    positivity
  have hcv : conjecturedValue k n = A * (n : ℝ) ^ 2 := rfl
  rw [hcv, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (mul_pos hApos hn_pos)] at hlo
  have hle_diff : (f k n : ℝ) - A * (n : ℝ) ^ 2 ≤ (B - A) / (2 * A) * (A * (n : ℝ) ^ 2) :=
    (le_abs_self _).trans hlo
  have hmul : (B - A) / (2 * A) * (A * (n : ℝ) ^ 2) = (B - A) / 2 * (n : ℝ) ^ 2 := by
    field_simp
  rw [hmul] at hle_diff
  have hBn' : B * (n : ℝ) ^ 2 ≤ (f k n : ℝ) := hBn
  nlinarith

/-! ### Section 5: Stiebitz's Upper Bound `f_k(n) < ex(n; K_{k-1})` -/

/-- `G` contains the `(r + 3)`-vertex graph `F_{r+2} = K_{3, 2, 1, ..., 1} + xy`
(which has chromatic number `r + 1` with critical edge `xy`). -/
private def HasFk {V : Type*} (G : SimpleGraph V) (r : ℕ) : Prop :=
  ∃ (x y z b₁ b₂ : V) (w : Fin (r - 2) → V),
    z ≠ x ∧ z ≠ y ∧ b₁ ≠ b₂ ∧
    G.Adj x y ∧
    G.Adj x b₁ ∧ G.Adj y b₁ ∧ G.Adj z b₁ ∧
    G.Adj x b₂ ∧ G.Adj y b₂ ∧ G.Adj z b₂ ∧
    (∀ t, G.Adj (w t) x ∧ G.Adj (w t) y ∧ G.Adj (w t) z ∧ G.Adj (w t) b₁ ∧ G.Adj (w t) b₂) ∧
    (∀ t₁ t₂, t₁ ≠ t₂ → G.Adj (w t₁) (w t₂))

/-- No `(r + 2)`-critical graph (`r ≥ 2`) contains `F_{r+2}` as a subgraph. -/
private lemma not_hasFk_of_isKCritical {V : Type*} {G : SimpleGraph V} {r : ℕ}
    (hr : 2 ≤ r) (hG : IsKCritical G (r + 2)) : ¬ HasFk G r := by
  rintro ⟨x, y, z, b₁, b₂, w, hzx, hzy, hbne, hxy, hxb₁, hyb₁, hzb₁, hxb₂, hyb₂, hzb₂, hw, hww⟩
  obtain ⟨c⟩ := hG.deleteEdge_colorable (by omega) (G.mem_edgeSet.mpr hzb₁)
  -- Since `G` is not `(r + 1)`-colorable, `z` and `b₁` must receive the same color.
  have hczb₁ : c z = c b₁ := by
    by_contra hne
    apply hG.not_colorable_pred (by omega)
    refine ⟨SimpleGraph.Coloring.mk c fun {u v} huv => ?_⟩
    by_cases hEq : s(u, v) = s(z, b₁)
    · rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne
      · exact Ne.symm hne
    · apply c.valid; rw [SimpleGraph.deleteEdges_adj]; exact ⟨huv, hEq⟩
  -- Define the `(r + 1)`-clique `Q = {b₁, x, y, w 0, ..., w (r - 3)}`, disjoint from `z`.
  let q : Fin (r + 1) → V := fun i =>
    if h0 : i.val = 0 then b₁
    else if h1 : i.val = 1 then x
    else if h2 : i.val = 2 then y
    else w ⟨i.val - 3, by have := i.isLt; omega⟩
  have hqz : ∀ i : Fin (r + 1), q i ≠ z := by
    intro i
    dsimp [q]
    split_ifs
    · exact G.ne_of_adj hzb₁.symm
    · exact hzx.symm
    · exact hzy.symm
    · exact G.ne_of_adj (hw _).2.2.1
  have hqadj_lt : ∀ i j : Fin (r + 1), i.val < j.val → G.Adj (q i) (q j) := by
    intro i j hlt
    dsimp [q]
    split_ifs
    · omega
    · exact hxb₁.symm
    · exact hyb₁.symm
    · exact (hw _).2.2.2.1.symm
    · omega
    · omega
    · exact hxy
    · exact (hw _).1.symm
    · omega
    · omega
    · omega
    · exact (hw _).2.1.symm
    · omega
    · omega
    · omega
    · exact hww _ _ (by intro hEq; have := congrArg Fin.val hEq; dsimp at this; omega)
  have hqadj : ∀ i j : Fin (r + 1), i ≠ j → G.Adj (q i) (q j) := by
    intro i j hij
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact hqadj_lt i j hlt
    · exact (hqadj_lt j i hgt).symm
  have hinj : Function.Injective (fun i : Fin (r + 1) => c (q i)) := by
    intro i j hEq
    by_contra hij
    apply c.valid _ hEq
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨hqadj i j hij, ?_⟩
    simp only [Set.mem_singleton_iff, Sym2.eq_iff, not_or]
    exact ⟨fun ⟨h1, _⟩ => hqz i h1, fun ⟨_, h2⟩ => hqz j h2⟩
  have hsurj : Function.Surjective (fun i : Fin (r + 1) => c (q i)) :=
    Finite.surjective_of_injective hinj
  obtain ⟨i, hi⟩ := hsurj (c b₂)
  have hb₂_ne_z : b₂ ≠ z := G.ne_of_adj hzb₂.symm
  have hb₂_not_e : ∀ u : V, s(b₂, u) ≠ s(z, b₁) := by
    intro u hEq
    rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hb₂_ne_z h1
    · exact hbne.symm h1
  -- If `i = 0`, `q i = b₁`, so `c b₂ = c b₁ = c z`, contradicting edge `b₂-z`.
  -- Otherwise `b₂` is adjacent to `q i` in `G - s(z, b₁)`.
  by_cases h0 : i.val = 0
  · have hqi : q i = b₁ := by dsimp [q]; simp [h0]
    dsimp only at hi
    rw [hqi, ← hczb₁] at hi
    exact c.valid (SimpleGraph.deleteEdges_adj.mpr ⟨hzb₂.symm, hb₂_not_e z⟩) hi.symm
  · have hadj : G.Adj b₂ (q i) := by
      dsimp [q]
      split_ifs
      · exact hxb₂.symm
      · exact hyb₂.symm
      · exact (hw _).2.2.2.2.symm
    exact c.valid (SimpleGraph.deleteEdges_adj.mpr ⟨hadj, hb₂_not_e (q i)⟩) hi.symm

/-- `G` contains `K_t ∨ K_{2, 2}`: a `t`-clique joined completely to a 4-cycle `K_{2, 2}`. -/
private def HasKtK22 {V : Type*} (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∃ (a₁ a₂ b₁ b₂ : V) (w : Fin t → V),
    a₁ ≠ a₂ ∧ b₁ ≠ b₂ ∧
    G.Adj a₁ b₁ ∧ G.Adj a₁ b₂ ∧ G.Adj a₂ b₁ ∧ G.Adj a₂ b₂ ∧
    (∀ i, G.Adj (w i) a₁ ∧ G.Adj (w i) a₂ ∧ G.Adj (w i) b₁ ∧ G.Adj (w i) b₂) ∧
    (∀ i j, i ≠ j → G.Adj (w i) (w j))

private lemma hasFk_of_hasKtK22 {V : Type*} {G : SimpleGraph V} {r : ℕ}
    (hr : 2 ≤ r) (h : HasKtK22 G (r - 1)) : HasFk G r := by
  rcases h with ⟨a₁, a₂, b₁, b₂, w, ha, hb, h11, h12, h21, h22, hw, hww⟩
  let i0 : Fin (r - 1) := ⟨0, by omega⟩
  refine ⟨a₁, w i0, a₂, b₁, b₂, fun t => w ⟨t.val + 1, by omega⟩,
    ha.symm, G.ne_of_adj (hw i0).2.1.symm, hb, (hw i0).1.symm,
    h11, (hw i0).2.2.1, h21, h12, (hw i0).2.2.2, h22, ?_, ?_⟩
  · intro t
    have hti : (⟨t.val + 1, by omega⟩ : Fin (r - 1)) ≠ i0 := by
      intro hEq; have := congrArg Fin.val hEq; dsimp [i0] at this; omega
    exact ⟨(hw _).1, hww _ i0 hti, (hw _).2.1, (hw _).2.2.1, (hw _).2.2.2⟩
  · intro t₁ t₂ hne
    apply hww
    intro hEq
    have := congrArg Fin.val hEq; dsimp at this
    exact hne (Fin.ext (by omega))

private lemma hasKtK22_succ_of_induce {V : Type*} {G : SimpleGraph V} {t : ℕ}
    {S : Set V} {v : V} (hS : ∀ u ∈ S, G.Adj v u) (h : HasKtK22 (G.induce S) t) :
    HasKtK22 G (t + 1) := by
  rcases h with ⟨a₁, a₂, b₁, b₂, w, ha, hb, h11, h12, h21, h22, hw, hww⟩
  refine ⟨a₁.1, a₂.1, b₁.1, b₂.1,
    fun i => if hi : i.val < t then (w ⟨i.val, hi⟩).1 else v,
    Subtype.coe_ne_coe.mpr ha, Subtype.coe_ne_coe.mpr hb, h11, h12, h21, h22, ?_, ?_⟩
  · intro i
    by_cases hi : i.val < t
    · simp only [hi, ↓reduceDIte]; exact hw ⟨i.val, hi⟩
    · simp only [hi, ↓reduceDIte]
      exact ⟨hS _ a₁.2, hS _ a₂.2, hS _ b₁.2, hS _ b₂.2⟩
  · intro i j hij
    by_cases hi : i.val < t <;> by_cases hj : j.val < t
    · simp only [hi, hj, ↓reduceDIte]
      apply hww
      intro hEq; exact hij (Fin.ext (by simpa using congrArg Fin.val hEq))
    · simp only [hi, hj, ↓reduceDIte]
      exact (hS _ (w ⟨i.val, hi⟩).2).symm
    · simp only [hi, hj, ↓reduceDIte]
      exact hS _ (w ⟨j.val, hj⟩).2
    · exfalso
      have := i.isLt; have := j.isLt
      exact hij (Fin.ext (by omega))

/-- Kővári–Sós–Turán for `K_{2, 2}`: if `G` has no `C_4`, then `(2e)^2 ≤ n^3 + 2ne`. -/
private lemma kst_c4_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : ¬ HasKtK22 G 0) :
    (2 * G.edgeFinset.card) ^ 2 ≤
      Fintype.card V ^ 3 + 2 * Fintype.card V * G.edgeFinset.card := by
  set n := Fintype.card V
  set e := G.edgeFinset.card
  let T : Finset (V × (V × V)) :=
    (Finset.univ ×ˢ (Finset.univ : Finset V).offDiag).filter
      fun q => G.Adj q.1 q.2.1 ∧ G.Adj q.1 q.2.2
  -- Count 1: fiber over `a = q.1` is `(G.neighborFinset a).offDiag`, size `d(a) * (d(a) - 1)`.
  have hT_eq : T.card = ∑ a : V, G.degree a * (G.degree a - 1) := by
    rw [Finset.card_filter, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro a _
    rw [← Finset.card_filter]
    have hfilt : ((Finset.univ : Finset V).offDiag.filter fun p => G.Adj a p.1 ∧ G.Adj a p.2) =
        (G.neighborFinset a).offDiag := by
      ext ⟨b₁, b₂⟩
      simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and,
        SimpleGraph.mem_neighborFinset]
      tauto
    rw [hfilt, Finset.offDiag_card, SimpleGraph.card_neighborFinset_eq_degree]
    have : G.degree a * G.degree a - G.degree a = G.degree a * (G.degree a - 1) := by
      cases h : G.degree a with
      | zero => simp
      | succ d => simp [Nat.mul_succ]
    exact this
  -- Count 2: each `(b₁, b₂) ∈ offDiag` has at most 1 common neighbor `a`.
  have hT_le : T.card ≤ n * n := by
    rw [Finset.card_filter, Finset.sum_product_right]
    have hle1 : ∀ p ∈ (Finset.univ : Finset V).offDiag,
        (∑ a : V, if G.Adj a p.1 ∧ G.Adj a p.2 then (1 : ℕ) else 0) ≤ 1 := by
      intro ⟨b₁, b₂⟩ hp
      rw [← Finset.card_filter]
      rw [Finset.card_le_one]
      intro a₁ ha₁ a₂ ha₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂
      by_contra hne
      rw [Finset.mem_offDiag] at hp
      exact hfree ⟨a₁, a₂, b₁, b₂, Fin.elim0, hne, hp.2.2,
        ha₁.1, ha₁.2, ha₂.1, ha₂.2, fun i => i.elim0, fun i => i.elim0⟩
    calc ∑ p ∈ (Finset.univ : Finset V).offDiag,
            ∑ a : V, (if G.Adj a p.1 ∧ G.Adj a p.2 then 1 else 0)
        ≤ ∑ _p ∈ (Finset.univ : Finset V).offDiag, 1 := Finset.sum_le_sum hle1
      _ = (Finset.univ : Finset V).offDiag.card := by simp
      _ ≤ n * n := by rw [Finset.offDiag_card, Finset.card_univ]; exact Nat.sub_le _ _
  have hsum_deg : ∑ a : V, G.degree a = 2 * e := SimpleGraph.sum_degrees_eq_twice_card_edges G
  have hsum_sq : ∑ a : V, G.degree a ^ 2 ≤ n * n + 2 * e := by
    have h1 : ∀ a : V, G.degree a ^ 2 = G.degree a * (G.degree a - 1) + G.degree a := by
      intro a
      cases h : G.degree a with
      | zero => simp
      | succ d => simp [sq, Nat.mul_succ]
    calc ∑ a : V, G.degree a ^ 2
        = ∑ a : V, (G.degree a * (G.degree a - 1) + G.degree a) := Finset.sum_congr rfl fun a _ => h1 a
      _ = (∑ a : V, G.degree a * (G.degree a - 1)) + ∑ a : V, G.degree a := Finset.sum_add_distrib
      _ = T.card + 2 * e := by rw [hT_eq, hsum_deg]
      _ ≤ n * n + 2 * e := Nat.add_le_add_right hT_le _
  have hcs : (∑ a : V, G.degree a) ^ 2 ≤ n * ∑ a : V, G.degree a ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset V))
      (f := fun a : V => (G.degree a : ℤ))
    simp only [Finset.card_univ] at h
    exact_mod_cast h
  rw [hsum_deg] at hcs
  calc (2 * e) ^ 2 ≤ n * ∑ a : V, G.degree a ^ 2 := hcs
    _ ≤ n * (n * n + 2 * e) := Nat.mul_le_mul_left n hsum_sq
    _ = n ^ 3 + 2 * n * e := by ring

/-- Directed-edge handshake inequality for a partition `V = A ⊔ B` where `∀ u ∈ B, d(u) ≤ |A|`. -/
private lemma handshake_maxDeg_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (hv : ∀ u : V, G.degree u ≤ G.degree v) :
    let A := G.neighborFinset v
    let B := Finset.univ \ A
    G.edgeFinset.card + (G.induce (B : Set V)).edgeFinset.card ≤
      (G.induce (A : Set V)).edgeFinset.card + A.card * B.card := by
  classical
  intro A B
  -- Prove the 2x version using degree sums!
  suffices h2 : 2 * G.edgeFinset.card + 2 * (G.induce (B : Set V)).edgeFinset.card ≤
      2 * (G.induce (A : Set V)).edgeFinset.card + 2 * (A.card * B.card) by omega
  have hdir_induce : ∀ S : Finset V,
      2 * (G.induce (S : Set V)).edgeFinset.card =
        ∑ u ∈ S, (G.neighborFinset u ∩ S).card := by
    intro S
    rw [← SimpleGraph.sum_degrees_eq_twice_card_edges (G.induce (S : Set V))]
    rw [← Finset.sum_attach S (fun u => (G.neighborFinset u ∩ S).card)]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hbij : ((G.induce (S : Set V)).neighborFinset u).map (Function.Embedding.subtype _) =
        G.neighborFinset u.1 ∩ S := by
      ext w
      simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj,
        Function.Embedding.subtype_apply, Finset.mem_inter]
      constructor
      · rintro ⟨⟨w', hw'⟩, hadj, rfl⟩; exact ⟨hadj, hw'⟩
      · rintro ⟨hadj, hw⟩; exact ⟨⟨w, hw⟩, hadj, rfl⟩
    rw [← hbij, Finset.card_map]
  have hdisj : Disjoint A B := Finset.disjoint_sdiff
  have hunion : A ∪ B = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ A)
  have hdeg_split : ∀ u : V,
      G.degree u = (G.neighborFinset u ∩ A).card + (G.neighborFinset u ∩ B).card := by
    intro u
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_union_of_disjoint
      (Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj),
      ← Finset.inter_union_distrib_left, hunion, Finset.inter_univ]
  have hcross : ∑ u ∈ A, (G.neighborFinset u ∩ B).card =
      ∑ u ∈ B, (G.neighborFinset u ∩ A).card := by
    have hL : ∑ u ∈ A, (G.neighborFinset u ∩ B).card =
        ∑ u ∈ A, ∑ w ∈ B, (if G.Adj u w then (1 : ℕ) else 0) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.card_filter]
      congr 1; ext w; simp [SimpleGraph.mem_neighborFinset, and_comm]
    have hR : ∑ w ∈ B, (G.neighborFinset w ∩ A).card =
        ∑ w ∈ B, ∑ u ∈ A, (if G.Adj u w then (1 : ℕ) else 0) := by
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← Finset.card_filter]
      congr 1; ext u; simp [SimpleGraph.mem_neighborFinset, and_comm, SimpleGraph.adj_comm]
    rw [hL, hR, Finset.sum_comm]
  have hG2 : 2 * G.edgeFinset.card =
      (∑ u ∈ A, (G.neighborFinset u ∩ A).card) +
      2 * (∑ u ∈ B, (G.neighborFinset u ∩ A).card) +
      (∑ u ∈ B, (G.neighborFinset u ∩ B).card) := by
    rw [← SimpleGraph.sum_degrees_eq_twice_card_edges G, ← hunion,
      Finset.sum_union hdisj]
    simp_rw [hdeg_split]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hcross]
    ring
  have hBdeg : ∑ u ∈ B, G.degree u ≤ B.card * A.card := by
    calc ∑ u ∈ B, G.degree u ≤ ∑ _u ∈ B, G.degree v := Finset.sum_le_sum fun u _ => hv u
      _ = B.card * A.card := by simp [A, SimpleGraph.card_neighborFinset_eq_degree]
  have hBsum : ∑ u ∈ B, G.degree u =
      (∑ u ∈ B, (G.neighborFinset u ∩ A).card) + ∑ u ∈ B, (G.neighborFinset u ∩ B).card := by
    simp_rw [hdeg_split]; exact Finset.sum_add_distrib
  rw [hG2, hdir_induce A, hdir_induce B]
  linarith

/-- Perfect-square Turán quadratic identity. -/
private lemma turan_quad_identity {r : ℕ} (hr : 2 ≤ r) (Δ n : ℝ) :
    (1 - 1 / ((r - 1 : ℕ) : ℝ)) * Δ ^ 2 / 2 + Δ * (n - Δ) =
      (1 - 1 / (r : ℝ)) * n ^ 2 / 2 -
        (r : ℝ) / (2 * ((r - 1 : ℕ) : ℝ)) * (Δ - ((r - 1 : ℕ) : ℝ) / (r : ℝ) * n) ^ 2 := by
  have hr1 : (r - 1 : ℕ) + 1 = r := by omega
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  have hr1_0 : ((r - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show r - 1 ≠ 0 by omega)
  have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hcast] at hr1_0 ⊢
  field_simp
  ring

/-- Erdős–Stone upper bound for `(K_t ∨ K_{2, 2})`-free graphs, proved by induction on `t`. -/
private lemma ktK22_free_edge_bound (t : ℕ) :
    ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      N ≤ Fintype.card V → ¬ HasKtK22 G t →
      (G.edgeFinset.card : ℝ) ≤
        (1 - 1 / ((t + 1 : ℕ) : ℝ) + η) * (Fintype.card V : ℝ) ^ 2 / 2 := by
  induction t with
  | zero =>
    intro η hη
    refine ⟨Nat.ceil (4 / η) + Nat.ceil (4 / η ^ 2) + 4, ?_⟩
    intro V _ _ G _ hN hfree
    let n : ℝ := (Fintype.card V : ℝ)
    let e : ℝ := (G.edgeFinset.card : ℝ)
    have hkst : (2 * e) ^ 2 ≤ n ^ 3 + 2 * n * e := by
      dsimp [n, e]; exact_mod_cast kst_c4_bound G hfree
    have hn1 : 4 / η ≤ n := by
      have h1 : (Nat.ceil (4 / η) : ℝ) ≤ n := by
        dsimp [n]; exact_mod_cast (show Nat.ceil (4 / η) ≤ Fintype.card V by omega)
      exact (Nat.le_ceil _).trans h1
    have hn2 : 4 / η ^ 2 ≤ n := by
      have h1 : (Nat.ceil (4 / η ^ 2) : ℝ) ≤ n := by
        dsimp [n]; exact_mod_cast (show Nat.ceil (4 / η ^ 2) ≤ Fintype.card V by omega)
      exact (Nat.le_ceil _).trans h1
    have hn_pos : 0 < n := by
      have : (4 : ℝ) ≤ n := by dsimp [n]; exact_mod_cast (show 4 ≤ Fintype.card V by omega)
      linarith
    have h4n : 4 ≤ η * n := by
      have := (div_le_iff₀ hη).mp hn1; linarith
    have h4n2 : 4 ≤ η ^ 2 * n := by
      have := (div_le_iff₀ (sq_pos_of_pos hη)).mp hn2; linarith
    -- Goal simplifies to `e ≤ η * n^2 / 2`.
    suffices hgoal : 2 * e ≤ η * n ^ 2 by
      have : (1 - 1 / ((0 + 1 : ℕ) : ℝ) + η) * n ^ 2 / 2 = η * n ^ 2 / 2 := by norm_num
      dsimp [n, e] at hgoal this ⊢
      rw [this]; linarith
    by_contra hlt
    push Not at hlt
    have hηn2_pos : 0 < η * n ^ 2 := mul_pos hη (sq_pos_of_pos hn_pos)
    have he_pos : 0 < 2 * e := lt_trans hηn2_pos hlt
    have h2ne : 2 * n * e ≤ (2 * e) ^ 2 / 2 := by
      have : 4 * n ≤ 2 * e := by nlinarith
      nlinarith
    have hsq : (2 * e) ^ 2 / 2 ≤ n ^ 3 := by linarith
    have hsq2 : (η * n ^ 2) ^ 2 < (2 * e) ^ 2 := by nlinarith only [hηn2_pos, hlt]
    have h4 : η ^ 2 * n ^ 4 < 2 * n ^ 3 := by nlinarith only [hsq, hsq2]
    have h5 : η ^ 2 * n < 2 := by nlinarith only [h4, pow_pos hn_pos 3]
    linarith
  | succ t ih =>
    intro η hη
    obtain ⟨Nt, hNt⟩ := ih (η / 2) (by linarith)
    refine ⟨max 1 (Nat.ceil (2 * (Nt : ℝ) / η) + 2), ?_⟩
    intro V _ _ G _ hN hfree
    classical
    have hne : (Finset.univ : Finset V).Nonempty :=
      Finset.card_pos.mp (by rw [Finset.card_univ]; omega)
    obtain ⟨v, _, hv⟩ := Finset.exists_max_image Finset.univ (fun u => G.degree u) hne
    let A := G.neighborFinset v
    let B := Finset.univ \ A
    have hv' : ∀ u : V, G.degree u ≤ G.degree v := fun u => hv u (Finset.mem_univ u)
    let n : ℝ := (Fintype.card V : ℝ)
    let Δ : ℝ := (A.card : ℝ)
    have hn_pos : 0 < n := by dsimp [n]; exact_mod_cast (show 0 < Fintype.card V by omega)
    have hΔ_le : Δ ≤ n := by
      dsimp [n, Δ]; exact_mod_cast (show A.card ≤ Fintype.card V from Finset.card_le_univ A)
    have hΔ_nonneg : 0 ≤ Δ := Nat.cast_nonneg _
    by_cases hsmall : A.card < Nt
    · have hsum : 2 * G.edgeFinset.card ≤ Fintype.card V * A.card := by
        rw [← SimpleGraph.sum_degrees_eq_twice_card_edges G]
        calc ∑ u : V, G.degree u ≤ ∑ _u : V, G.degree v := Finset.sum_le_sum fun u _ => hv' u
          _ = Fintype.card V * A.card := by simp [A, SimpleGraph.card_neighborFinset_eq_degree]
      have hsumR : 2 * (G.edgeFinset.card : ℝ) ≤ n * (Nt : ℝ) := by
        have h1 : 2 * G.edgeFinset.card ≤ Fintype.card V * Nt := hsum.trans (Nat.mul_le_mul_left _ hsmall.le)
        dsimp [n]; exact_mod_cast h1
      have hNt_le : 2 * (Nt : ℝ) / η ≤ n := by
        have h1 : (Nat.ceil (2 * (Nt : ℝ) / η) : ℝ) ≤ n := by
          dsimp [n]; exact_mod_cast (show Nat.ceil (2 * (Nt : ℝ) / η) ≤ Fintype.card V by omega)
        exact (Nat.le_ceil _).trans h1
      have h2Nt : 2 * (Nt : ℝ) ≤ η * n := by
        have := (div_le_iff₀ hη).mp hNt_le; linarith only [this]
      have hterm : 0 ≤ (1 - 1 / ((t + 1 + 1 : ℕ) : ℝ)) := by
        have hge : (1 : ℝ) ≤ ((t + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ t + 1 + 1 by omega)
        have : 1 / ((t + 1 + 1 : ℕ) : ℝ) ≤ 1 := (div_le_one (by linarith only [hge])).mpr hge
        linarith only [this]
      dsimp [n] at hsumR h2Nt hn_pos
      nlinarith only [hsumR, h2Nt, hterm, hn_pos, sq_nonneg (Fintype.card V : ℝ)]
    · push Not at hsmall
      have hA_card : Fintype.card (A : Set V) = A.card := Fintype.card_coe A
      have hA_free : ¬ HasKtK22 (G.induce (A : Set V)) t := fun h =>
        hfree (hasKtK22_succ_of_induce (fun u hu => (SimpleGraph.mem_neighborFinset G v u).mp hu) h)
      have hA_bound := hNt (G.induce (A : Set V)) (hA_card ▸ hsmall) hA_free
      rw [hA_card] at hA_bound
      have hhs := handshake_maxDeg_bound G v hv'
      have hB_card : (B.card : ℝ) = n - Δ := by
        have h1 : A.card + B.card = Fintype.card V := by
          have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
          simpa [B, add_comm] using this
        have h1R : Δ + (B.card : ℝ) = n := by dsimp [n, Δ]; exact_mod_cast h1
        linarith only [h1R]
      have hhsR : (G.edgeFinset.card : ℝ) ≤
          ((G.induce (A : Set V)).edgeFinset.card : ℝ) + Δ * (n - Δ) := by
        have h1 : G.edgeFinset.card ≤ (G.induce (A : Set V)).edgeFinset.card + A.card * B.card :=
          Nat.le_of_add_right_le hhs
        have h1R : (G.edgeFinset.card : ℝ) ≤
            ((G.induce (A : Set V)).edgeFinset.card : ℝ) + Δ * (B.card : ℝ) := by
          dsimp [Δ]; exact_mod_cast h1
        rwa [hB_card] at h1R
      have hquad := turan_quad_identity (r := t + 2) (by omega) Δ n
      have hsub : ((t + 2 - 1 : ℕ) : ℝ) = ((t + 1 : ℕ) : ℝ) := by norm_cast
      rw [hsub] at hquad
      have hsq_nonneg : 0 ≤ ((t + 2 : ℕ) : ℝ) / (2 * ((t + 1 : ℕ) : ℝ)) *
          (Δ - ((t + 1 : ℕ) : ℝ) / ((t + 2 : ℕ) : ℝ) * n) ^ 2 := by positivity
      have hΔ2 : Δ ^ 2 ≤ n ^ 2 := by nlinarith only [hΔ_le, hΔ_nonneg, hn_pos]
      have hA_bound' : ((G.induce (A : Set V)).edgeFinset.card : ℝ) ≤
          (1 - 1 / ((t + 1 : ℕ) : ℝ) + η / 2) * Δ ^ 2 / 2 := hA_bound
      calc (G.edgeFinset.card : ℝ)
          ≤ (1 - 1 / ((t + 1 : ℕ) : ℝ) + η / 2) * Δ ^ 2 / 2 + Δ * (n - Δ) := by linarith only [hhsR, hA_bound']
        _ = (1 - 1 / ((t + 1 : ℕ) : ℝ)) * Δ ^ 2 / 2 + Δ * (n - Δ) + (η / 2) * Δ ^ 2 / 2 := by ring
        _ ≤ (1 - 1 / ((t + 2 : ℕ) : ℝ)) * n ^ 2 / 2 + (η / 2) * n ^ 2 / 2 := by
            nlinarith only [hquad, hsq_nonneg, hΔ2, hη]
        _ ≤ (1 - 1 / ((t + 1 + 1 : ℕ) : ℝ) + η) * n ^ 2 / 2 := by
            have : ((t + 1 + 1 : ℕ) : ℝ) = ((t + 2 : ℕ) : ℝ) := by norm_cast
            rw [this]; nlinarith only [hη, sq_nonneg n]

/-- Number of monochromatic directed edges under a coloring `col : V → Fin r`. -/
private def monoDirEdges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (col : V → Fin r) : ℕ :=
  (Finset.univ.filter fun p : V × V => G.Adj p.1 p.2 ∧ col p.1 = col p.2).card

/-- Stability for `(K_{t+1} ∨ K_{2, 2})`-free graphs, proved by induction on `t`. -/
private lemma ktK22_free_stability (t : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      N ≤ Fintype.card V → ¬ HasKtK22 G (t + 1) →
      (1 - 1 / ((t + 2 : ℕ) : ℝ) - δ) * (Fintype.card V : ℝ) ^ 2 / 2 ≤ (G.edgeFinset.card : ℝ) →
      ∃ col : V → Fin (t + 2), (monoDirEdges G col : ℝ) ≤ 2 * ε * (Fintype.card V : ℝ) ^ 2 := by
  induction t with
  | zero =>
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := ktK22_free_edge_bound 0 (ε / 2) (by linarith)
    refine ⟨min (ε / 2) (1 / 4), by positivity, 4 * N₀ + 4, ?_⟩
    intro V _ _ G _ hN hfree hE
    classical
    have hne : (Finset.univ : Finset V).Nonempty :=
      Finset.card_pos.mp (by rw [Finset.card_univ]; omega)
    obtain ⟨v, _, hv⟩ := Finset.exists_max_image Finset.univ (fun u => G.degree u) hne
    let A := G.neighborFinset v
    let B := Finset.univ \ A
    have hv' : ∀ u : V, G.degree u ≤ G.degree v := fun u => hv u (Finset.mem_univ u)
    let n : ℝ := (Fintype.card V : ℝ)
    let Δ : ℝ := (A.card : ℝ)
    have hn_pos : 0 < n := by dsimp [n]; exact_mod_cast (show 0 < Fintype.card V by omega)
    have hsum : 2 * (G.edgeFinset.card : ℝ) ≤ n * Δ := by
      have h1 : 2 * G.edgeFinset.card ≤ Fintype.card V * A.card := by
        rw [← SimpleGraph.sum_degrees_eq_twice_card_edges G]
        calc ∑ u : V, G.degree u ≤ ∑ _u : V, G.degree v := Finset.sum_le_sum fun u _ => hv' u
          _ = Fintype.card V * A.card := by simp [A, SimpleGraph.card_neighborFinset_eq_degree]
      dsimp [n, Δ]; exact_mod_cast h1
    have hδ1 : min (ε / 2) (1 / 4) ≤ 1 / 4 := min_le_right _ _
    have hδ2 : min (ε / 2) (1 / 4) ≤ ε / 2 := min_le_left _ _
    have hΔ_ge : n / 4 ≤ Δ := by
      have h1 : (1 / 4 : ℝ) * n ^ 2 ≤ 2 * (G.edgeFinset.card : ℝ) := by
        have hcoef : (1 / 4 : ℝ) ≤ 1 - 1 / ((0 + 2 : ℕ) : ℝ) - min (ε / 2) (1 / 4) := by
          norm_num; linarith only [hδ1]
        have hE' : (1 - 1 / ((0 + 2 : ℕ) : ℝ) - min (ε / 2) (1 / 4)) * n ^ 2 / 2 ≤
            (G.edgeFinset.card : ℝ) := hE
        nlinarith only [hcoef, hE', sq_nonneg n]
      nlinarith only [h1, hsum, hn_pos]
    have hAN₀ : N₀ ≤ A.card := by
      have h1 : (N₀ : ℝ) ≤ n / 4 := by
        have : 4 * N₀ ≤ Fintype.card V := by omega
        have hR : (4 : ℝ) * (N₀ : ℝ) ≤ n := by dsimp [n]; exact_mod_cast this
        linarith only [hR]
      have h2 : (N₀ : ℝ) ≤ (A.card : ℝ) := h1.trans hΔ_ge
      exact_mod_cast h2
    have hA_card : Fintype.card (A : Set V) = A.card := Fintype.card_coe A
    have hA_free : ¬ HasKtK22 (G.induce (A : Set V)) 0 := fun h =>
      hfree (hasKtK22_succ_of_induce (fun u hu => (SimpleGraph.mem_neighborFinset G v u).mp hu) h)
    have hA_bound := hN₀ (G.induce (A : Set V)) (hA_card ▸ hAN₀) hA_free
    rw [hA_card] at hA_bound
    have hΔ_le : Δ ≤ n := by dsimp [n, Δ]; exact_mod_cast (Finset.card_le_univ A)
    have hA_e : ((G.induce (A : Set V)).edgeFinset.card : ℝ) ≤ (ε / 4) * n ^ 2 := by
      have h1 : (1 - 1 / ((0 + 1 : ℕ) : ℝ) + ε / 2) = ε / 2 := by norm_num
      rw [h1] at hA_bound
      have hΔ2 : Δ ^ 2 ≤ n ^ 2 := by nlinarith only [hΔ_le, Nat.cast_nonneg (α := ℝ) A.card, hn_pos]
      have hA_bound' : ((G.induce (A : Set V)).edgeFinset.card : ℝ) ≤ ε / 2 * Δ ^ 2 / 2 := hA_bound
      nlinarith only [hA_bound', hΔ2, hε]
    have hhs := handshake_maxDeg_bound G v hv'
    have hB_card : (B.card : ℝ) = n - Δ := by
      have h1 : A.card + B.card = Fintype.card V := by
        have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
        simpa [B, add_comm] using this
      have h1R : Δ + (B.card : ℝ) = n := by dsimp [n, Δ]; exact_mod_cast h1
      linarith only [h1R]
    have hhsR : (G.edgeFinset.card : ℝ) + ((G.induce (B : Set V)).edgeFinset.card : ℝ) ≤
        ((G.induce (A : Set V)).edgeFinset.card : ℝ) + Δ * (n - Δ) := by
      have hhs' : G.edgeFinset.card + (G.induce (B : Set V)).edgeFinset.card ≤
          (G.induce (A : Set V)).edgeFinset.card + A.card * B.card := hhs
      have h1R : (G.edgeFinset.card : ℝ) + ((G.induce (B : Set V)).edgeFinset.card : ℝ) ≤
          ((G.induce (A : Set V)).edgeFinset.card : ℝ) + Δ * (B.card : ℝ) := by
        dsimp [Δ]; exact_mod_cast hhs'
      rwa [hB_card] at h1R
    have hΔprod : Δ * (n - Δ) ≤ n ^ 2 / 4 := by nlinarith only [sq_nonneg (Δ - n / 2)]
    have hB_e : ((G.induce (B : Set V)).edgeFinset.card : ℝ) ≤ (ε / 2) * n ^ 2 := by
      have hE' : (1 - 1 / ((0 + 2 : ℕ) : ℝ) - min (ε / 2) (1 / 4)) * n ^ 2 / 2 ≤
          (G.edgeFinset.card : ℝ) := hE
      have hlow : (1 / 4 - ε / 4) * n ^ 2 ≤ (G.edgeFinset.card : ℝ) := by
        have hcoef : 1 / 2 - ε / 2 ≤ 1 - 1 / ((0 + 2 : ℕ) : ℝ) - min (ε / 2) (1 / 4) := by
          norm_num; linarith only [hδ2]
        nlinarith only [hcoef, hE', sq_nonneg n]
      linarith only [hhsR, hΔprod, hA_e, hlow]
    let col : V → Fin 2 := fun u => if u ∈ A then 0 else 1
    refine ⟨col, ?_⟩
    have hmono : monoDirEdges G col =
        2 * (G.induce (A : Set V)).edgeFinset.card + 2 * (G.induce (B : Set V)).edgeFinset.card := by
      have hdir : ∀ S : Finset V,
          2 * (G.induce (S : Set V)).edgeFinset.card =
            (Finset.univ.filter fun p : V × V => G.Adj p.1 p.2 ∧ p.1 ∈ S ∧ p.2 ∈ S).card := by
        intro S
        rw [← SimpleGraph.sum_degrees_eq_twice_card_edges (G.induce (S : Set V))]
        rw [Finset.card_filter, Fintype.sum_prod_type]
        have hzero : ∑ u : V, (∑ w : V, if G.Adj u w ∧ u ∈ S ∧ w ∈ S then 1 else 0) =
            ∑ u ∈ S, (∑ w : V, if G.Adj u w ∧ u ∈ S ∧ w ∈ S then 1 else 0) := by
          symm
          apply Finset.sum_subset (Finset.subset_univ S)
          intro u _ hu
          exact Finset.sum_eq_zero fun w _ => by simp [hu]
        rw [hzero, ← Finset.sum_attach S]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_filter]
        have huS : u.1 ∈ S := Finset.mem_coe.mp u.2
        have hbij : ((G.induce (S : Set V)).neighborFinset u).map (Function.Embedding.subtype _) =
            Finset.univ.filter fun w : V => G.Adj u.1 w ∧ u.1 ∈ S ∧ w ∈ S := by
          ext w
          simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj,
            Function.Embedding.subtype_apply, Finset.mem_filter, Finset.mem_univ, true_and, huS]
          constructor
          · rintro ⟨⟨w', hw'⟩, hadj, rfl⟩; exact ⟨hadj, Finset.mem_coe.mp hw'⟩
          · rintro ⟨hadj, hw⟩; exact ⟨⟨w, Finset.mem_coe.mpr hw⟩, hadj, rfl⟩
        rw [← hbij, Finset.card_map]
      rw [hdir A, hdir B, ← Finset.card_union_of_disjoint]
      · dsimp [monoDirEdges]
        congr 1
        ext ⟨u, w⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_sdiff, B, col]
        by_cases hu : u ∈ A <;> by_cases hw : w ∈ A <;> simp [hu, hw]
      · rw [Finset.disjoint_left]
        intro ⟨u, w⟩ h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, B] at h1 h2
        exact h2.2.1 h1.2.1
    have hmonoR : (monoDirEdges G col : ℝ) =
        2 * ((G.induce (A : Set V)).edgeFinset.card : ℝ) +
        2 * ((G.induce (B : Set V)).edgeFinset.card : ℝ) := by exact_mod_cast hmono
    rw [hmonoR]
    dsimp [n] at hA_e hB_e
    linarith only [hA_e, hB_e, hε, sq_nonneg (Fintype.card V : ℝ)]
  | succ t ih =>
    intro ε hε
    obtain ⟨δ', hδ', N₁, hN₁⟩ := ih (ε / 2) (by linarith)
    obtain ⟨N₀, hN₀⟩ := ktK22_free_edge_bound (t + 1) (min (ε / 2) (δ' / 4)) (by positivity)
    set δ := min (1 / 6) (min (ε / 2) (δ' / 8))
    have hδ_pos : 0 < δ := by positivity
    refine ⟨δ, hδ_pos, 2 * max N₀ N₁ + 4, ?_⟩
    intro V _ _ G _ hN hfree hE
    classical
    have hne : (Finset.univ : Finset V).Nonempty :=
      Finset.card_pos.mp (by rw [Finset.card_univ]; omega)
    obtain ⟨v, _, hv⟩ := Finset.exists_max_image Finset.univ (fun u => G.degree u) hne
    let A := G.neighborFinset v
    let B := Finset.univ \ A
    have hv' : ∀ u : V, G.degree u ≤ G.degree v := fun u => hv u (Finset.mem_univ u)
    let n : ℝ := (Fintype.card V : ℝ)
    let Δ : ℝ := (A.card : ℝ)
    have hn_pos : 0 < n := by dsimp [n]; exact_mod_cast (show 0 < Fintype.card V by omega)
    have hΔ_le : Δ ≤ n := by dsimp [n, Δ]; exact_mod_cast (Finset.card_le_univ A)
    have hΔ_nonneg : 0 ≤ Δ := Nat.cast_nonneg _
    have hsum : 2 * (G.edgeFinset.card : ℝ) ≤ n * Δ := by
      have h1 : 2 * G.edgeFinset.card ≤ Fintype.card V * A.card := by
        rw [← SimpleGraph.sum_degrees_eq_twice_card_edges G]
        calc ∑ u : V, G.degree u ≤ ∑ _u : V, G.degree v := Finset.sum_le_sum fun u _ => hv' u
          _ = Fintype.card V * A.card := by simp [A, SimpleGraph.card_neighborFinset_eq_degree]
      dsimp [n, Δ]; exact_mod_cast h1
    have hδ_sixth : δ ≤ 1 / 6 := min_le_left _ _
    have hδ_eps : δ ≤ ε / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hδ_δ' : δ ≤ δ' / 8 := (min_le_right _ _).trans (min_le_right _ _)
    have hinv_le : 1 / ((t + 1 + 2 : ℕ) : ℝ) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (3 : ℝ) ≤ ((t + 1 + 2 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ t + 1 + 2 by omega)
      linarith only [this]
    have hΔ_ge : n / 2 ≤ Δ := by
      have hE' : (1 - 1 / ((t + 1 + 2 : ℕ) : ℝ) - δ) * n ^ 2 / 2 ≤ (G.edgeFinset.card : ℝ) := hE
      have hcoef : (1 / 2 : ℝ) ≤ 1 - 1 / ((t + 1 + 2 : ℕ) : ℝ) - δ := by linarith only [hinv_le, hδ_sixth]
      have h1 : (1 / 2 : ℝ) * n ^ 2 ≤ 2 * (G.edgeFinset.card : ℝ) := by nlinarith only [hcoef, hE', sq_nonneg n]
      nlinarith only [h1, hsum, hn_pos]
    have hA_ge_max : max N₀ N₁ ≤ A.card := by
      have h1 : ((max N₀ N₁ : ℕ) : ℝ) ≤ n / 2 := by
        have : 2 * max N₀ N₁ ≤ Fintype.card V := by omega
        have hR : (2 : ℝ) * ((max N₀ N₁ : ℕ) : ℝ) ≤ n := by dsimp [n]; exact_mod_cast this
        linarith only [hR]
      have h2 : ((max N₀ N₁ : ℕ) : ℝ) ≤ (A.card : ℝ) := h1.trans hΔ_ge
      exact_mod_cast h2
    have hA_card : Fintype.card (A : Set V) = A.card := Fintype.card_coe A
    have hA_free : ¬ HasKtK22 (G.induce (A : Set V)) (t + 1) := fun h =>
      hfree (hasKtK22_succ_of_induce (fun u hu => (SimpleGraph.mem_neighborFinset G v u).mp hu) h)
    have hA_upper := hN₀ (G.induce (A : Set V)) (hA_card ▸ (le_max_left _ _).trans hA_ge_max) hA_free
    rw [hA_card] at hA_upper
    have hhs := handshake_maxDeg_bound G v hv'
    have hB_card : (B.card : ℝ) = n - Δ := by
      have h1 : A.card + B.card = Fintype.card V := by
        have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
        simpa [B, add_comm] using this
      have h1R : Δ + (B.card : ℝ) = n := by dsimp [n, Δ]; exact_mod_cast h1
      linarith only [h1R]
    have hhsR : (G.edgeFinset.card : ℝ) + ((G.induce (B : Set V)).edgeFinset.card : ℝ) ≤
        ((G.induce (A : Set V)).edgeFinset.card : ℝ) + Δ * (n - Δ) := by
      have hhs' : G.edgeFinset.card + (G.induce (B : Set V)).edgeFinset.card ≤
          (G.induce (A : Set V)).edgeFinset.card + A.card * B.card := hhs
      have h1R : (G.edgeFinset.card : ℝ) + ((G.induce (B : Set V)).edgeFinset.card : ℝ) ≤
          ((G.induce (A : Set V)).edgeFinset.card : ℝ) + Δ * (B.card : ℝ) := by
        dsimp [Δ]; exact_mod_cast hhs'
      rwa [hB_card] at h1R
    have hquad := turan_quad_identity (r := t + 3) (by omega) Δ n
    have hsub1 : ((t + 3 - 1 : ℕ) : ℝ) = ((t + 2 : ℕ) : ℝ) := by norm_cast
    have hsub2 : ((t + 1 + 2 : ℕ) : ℝ) = ((t + 3 : ℕ) : ℝ) := by norm_cast
    have hsub3 : ((t + 1 + 1 : ℕ) : ℝ) = ((t + 2 : ℕ) : ℝ) := by norm_cast
    rw [hsub1] at hquad
    rw [hsub2] at hE
    rw [hsub3] at hA_upper
    have hsq_nonneg : 0 ≤ ((t + 3 : ℕ) : ℝ) / (2 * ((t + 2 : ℕ) : ℝ)) *
        (Δ - ((t + 2 : ℕ) : ℝ) / ((t + 3 : ℕ) : ℝ) * n) ^ 2 := by positivity
    have hE' : (1 - 1 / ((t + 3 : ℕ) : ℝ) - δ) * n ^ 2 / 2 ≤ (G.edgeFinset.card : ℝ) := hE
    have hkey : ((G.induce (B : Set V)).edgeFinset.card : ℝ) +
        ((1 - 1 / ((t + 2 : ℕ) : ℝ)) * Δ ^ 2 / 2 - ((G.induce (A : Set V)).edgeFinset.card : ℝ)) ≤
        δ * n ^ 2 / 2 := by
      have hE_exp : (1 - 1 / ((t + 3 : ℕ) : ℝ)) * n ^ 2 / 2 - δ * n ^ 2 / 2 ≤ (G.edgeFinset.card : ℝ) := by
        linarith only [hE']
      linarith only [hhsR, hquad, hsq_nonneg, hE_exp]
    have hη_le_eps : min (ε / 2) (δ' / 4) ≤ ε / 2 := min_le_left _ _
    have hA_upper' : ((G.induce (A : Set V)).edgeFinset.card : ℝ) ≤
        (1 - 1 / ((t + 2 : ℕ) : ℝ) + min (ε / 2) (δ' / 4)) * Δ ^ 2 / 2 := hA_upper
    have hB_e : ((G.induce (B : Set V)).edgeFinset.card : ℝ) ≤ (ε / 2) * n ^ 2 := by
      have h1 : -(min (ε / 2) (δ' / 4)) * Δ ^ 2 / 2 ≤
          (1 - 1 / ((t + 2 : ℕ) : ℝ)) * Δ ^ 2 / 2 - ((G.induce (A : Set V)).edgeFinset.card : ℝ) := by
        linarith only [hA_upper']
      have hΔ2 : Δ ^ 2 ≤ n ^ 2 := by nlinarith only [hΔ_le, hΔ_nonneg, hn_pos]
      have hη0 : 0 ≤ min (ε / 2) (δ' / 4) := by positivity
      have h2 : min (ε / 2) (δ' / 4) * Δ ^ 2 / 2 ≤ (ε / 2) * n ^ 2 / 2 := by
        nlinarith only [hη_le_eps, hΔ2, hη0, hε]
      have h3 : δ * n ^ 2 / 2 ≤ (ε / 2) * n ^ 2 / 2 := by nlinarith only [hδ_eps, sq_nonneg n]
      linarith only [hkey, h1, h2, h3]
    have hA_lower : (1 - 1 / ((t + 2 : ℕ) : ℝ) - δ') * Δ ^ 2 / 2 ≤
        ((G.induce (A : Set V)).edgeFinset.card : ℝ) := by
      have hBe0 : 0 ≤ ((G.induce (B : Set V)).edgeFinset.card : ℝ) := Nat.cast_nonneg _
      have hn2 : n ^ 2 ≤ 4 * Δ ^ 2 := by nlinarith only [hΔ_ge, hn_pos, hΔ_nonneg]
      have h1 : δ * n ^ 2 / 2 ≤ δ' * Δ ^ 2 / 2 := by
        have hδn : δ * n ^ 2 ≤ δ * (4 * Δ ^ 2) := mul_le_mul_of_nonneg_left hn2 hδ_pos.le
        have h4δ : 4 * δ ≤ δ' := by linarith only [hδ_δ', hδ']
        nlinarith only [hδn, h4δ, sq_nonneg Δ]
      linarith only [hkey, hBe0, h1]
    obtain ⟨colA, hcolA⟩ := hN₁ (G.induce (A : Set V))
      (hA_card ▸ (le_max_right _ _).trans hA_ge_max) hA_free (hA_card ▸ hA_lower)
    rw [hA_card] at hcolA
    let col : V → Fin (t + 1 + 2) := fun u =>
      if hu : u ∈ A then (colA ⟨u, hu⟩).castSucc else Fin.last (t + 2)
    refine ⟨col, ?_⟩
    have hmono : monoDirEdges G col =
        monoDirEdges (G.induce (A : Set V)) colA +
        2 * (G.induce (B : Set V)).edgeFinset.card := by
      have hdirB : 2 * (G.induce (B : Set V)).edgeFinset.card =
          (Finset.univ.filter fun p : V × V => G.Adj p.1 p.2 ∧ p.1 ∈ B ∧ p.2 ∈ B).card := by
        rw [← SimpleGraph.sum_degrees_eq_twice_card_edges (G.induce (B : Set V))]
        rw [Finset.card_filter, Fintype.sum_prod_type]
        have hzero : ∑ u : V, (∑ w : V, if G.Adj u w ∧ u ∈ B ∧ w ∈ B then 1 else 0) =
            ∑ u ∈ B, (∑ w : V, if G.Adj u w ∧ u ∈ B ∧ w ∈ B then 1 else 0) := by
          symm
          apply Finset.sum_subset (Finset.subset_univ B)
          intro u _ hu
          exact Finset.sum_eq_zero fun w _ => by simp [hu]
        rw [hzero, ← Finset.sum_attach B]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_filter]
        have huB : u.1 ∈ B := Finset.mem_coe.mp u.2
        have hbij : ((G.induce (B : Set V)).neighborFinset u).map (Function.Embedding.subtype _) =
            Finset.univ.filter fun w : V => G.Adj u.1 w ∧ u.1 ∈ B ∧ w ∈ B := by
          ext w
          simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj,
            Function.Embedding.subtype_apply, Finset.mem_filter, Finset.mem_univ, true_and, huB]
          constructor
          · rintro ⟨⟨w', hw'⟩, hadj, rfl⟩; exact ⟨hadj, Finset.mem_coe.mp hw'⟩
          · rintro ⟨hadj, hw⟩; exact ⟨⟨w, Finset.mem_coe.mpr hw⟩, hadj, rfl⟩
        rw [← hbij, Finset.card_map]
      have hdirA : monoDirEdges (G.induce (A : Set V)) colA =
          (Finset.univ.filter fun p : V × V =>
            G.Adj p.1 p.2 ∧ ∃ (h1 : p.1 ∈ A) (h2 : p.2 ∈ A), colA ⟨p.1, h1⟩ = colA ⟨p.2, h2⟩).card := by
        dsimp [monoDirEdges]
        let emb : ({x : V // x ∈ (A : Set V)} × {x : V // x ∈ (A : Set V)}) ↪ (V × V) :=
          ⟨fun p => (p.1.1, p.2.1), fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h => by
            simp only [Prod.mk.injEq] at h
            exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)⟩
        rw [← Finset.card_map emb]
        congr 1
        ext ⟨u, w⟩
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          SimpleGraph.induce_adj, emb]
        constructor
        · rintro ⟨⟨⟨u', hu'⟩, ⟨w', hw'⟩⟩, ⟨hadj, hc⟩, hEq⟩
          rcases hEq with ⟨rfl, rfl⟩
          exact ⟨hadj, hu', hw', hc⟩
        · rintro ⟨hadj, hu, hw, hc⟩
          exact ⟨(⟨u, hu⟩, ⟨w, hw⟩), ⟨hadj, hc⟩, rfl⟩
      rw [hdirA, hdirB, ← Finset.card_union_of_disjoint]
      · dsimp [monoDirEdges]
        congr 1
        ext ⟨u, w⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_sdiff, B, col]
        by_cases hu : u ∈ A <;> by_cases hw : w ∈ A
        · simp [hu, hw, Fin.castSucc_inj]
        · simp [hu, hw, Fin.castSucc_ne_last]
        · simp [hu, hw, (Fin.castSucc_ne_last _).symm]
        · simp [hu, hw]
      · rw [Finset.disjoint_left]
        intro ⟨u, w⟩ h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, B] at h1 h2
        rcases h1.2 with ⟨hu, _, _⟩
        exact h2.2.1 hu
    have hmonoR : (monoDirEdges G col : ℝ) =
        (monoDirEdges (G.induce (A : Set V)) colA : ℝ) +
        2 * ((G.induce (B : Set V)).edgeFinset.card : ℝ) := by exact_mod_cast hmono
    rw [hmonoR]
    have hΔ2 : Δ ^ 2 ≤ n ^ 2 := by nlinarith only [hΔ_le, hΔ_nonneg, hn_pos]
    have hcolA' : (monoDirEdges (G.induce (A : Set V)) colA : ℝ) ≤ 2 * (ε / 2) * Δ ^ 2 := hcolA
    have hcolA_n : (monoDirEdges (G.induce (A : Set V)) colA : ℝ) ≤ ε * n ^ 2 := by
      nlinarith only [hcolA', hΔ2, hε]
    dsimp [n] at hcolA_n hB_e
    linarith only [hcolA_n, hB_e]

/-- Helper: greedily pick one vertex from each of `m` pools, all adjacent to `base` and pairwise
adjacent, whenever each vertex misses at most `D` candidates in every other pool. -/
private lemma exists_greedy_clique {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ (m : ℕ) (pool : Fin m → Finset V) (base : Finset V) (D : ℕ),
      (∀ u ∈ base, ∀ t : Fin m, ((pool t).filter fun v => ¬ G.Adj u v).card ≤ D) →
      (∀ s t : Fin m, s ≠ t → ∀ u ∈ pool s, ((pool t).filter fun v => ¬ G.Adj u v).card ≤ D) →
      (∀ t : Fin m, (base.card + m) * D < (pool t).card) →
      ∃ w : Fin m → V,
        (∀ t : Fin m, w t ∈ pool t) ∧
        (∀ t : Fin m, ∀ u ∈ base, G.Adj (w t) u) ∧
        (∀ s t : Fin m, s ≠ t → G.Adj (w s) (w t)) := by
  intro m
  induction m with
  | zero =>
    intro pool base D _ _ _
    exact ⟨Fin.elim0, fun t => t.elim0, fun t => t.elim0, fun s => s.elim0⟩
  | succ m ih =>
    intro pool base D hbase hpool hsz
    let good0 : Finset V := (pool 0).filter fun v => ∀ u ∈ base, G.Adj u v
    have hbad_sub : (pool 0) \ good0 ⊆ base.biUnion fun u => (pool 0).filter fun v => ¬ G.Adj u v := by
      intro v hv
      simp only [Finset.mem_sdiff, Finset.mem_filter, good0, not_and, not_forall] at hv
      obtain ⟨u, hu, hna⟩ := hv.2 hv.1
      exact Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_filter.mpr ⟨hv.1, hna⟩⟩
    have hbad_card : ((pool 0) \ good0).card ≤ base.card * D := by
      calc ((pool 0) \ good0).card
          ≤ (base.biUnion fun u => (pool 0).filter fun v => ¬ G.Adj u v).card :=
            Finset.card_le_card hbad_sub
        _ ≤ ∑ u ∈ base, ((pool 0).filter fun v => ¬ G.Adj u v).card := Finset.card_biUnion_le
        _ ≤ ∑ _u ∈ base, D := Finset.sum_le_sum fun u hu => hbase u hu 0
        _ = base.card * D := by simp
    have hgood0_ne : good0.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have h1 : (pool 0).card ≤ base.card * D := by
        simpa [hempty] using hbad_card
      have h2 := hsz 0
      nlinarith
    obtain ⟨w0, hw0⟩ := hgood0_ne
    rw [Finset.mem_filter] at hw0
    obtain ⟨hw0_mem, hw0_adj⟩ := hw0
    let pool' : Fin m → Finset V := fun i => pool i.succ
    let base' : Finset V := insert w0 base
    have hbase' : ∀ u ∈ base', ∀ t : Fin m, ((pool' t).filter fun v => ¬ G.Adj u v).card ≤ D := by
      intro u hu t
      rcases Finset.mem_insert.mp hu with hEq | hu
      · exact hpool 0 t.succ (Fin.succ_ne_zero t).symm u (hEq ▸ hw0_mem)
      · exact hbase u hu t.succ
    have hpool' : ∀ s t : Fin m, s ≠ t → ∀ u ∈ pool' s,
        ((pool' t).filter fun v => ¬ G.Adj u v).card ≤ D := by
      intro s t hst u hu
      exact hpool s.succ t.succ (Fin.succ_injective _ |>.ne hst) u hu
    have hsz' : ∀ t : Fin m, (base'.card + m) * D < (pool' t).card := by
      intro t
      have hbc : base'.card ≤ base.card + 1 := Finset.card_insert_le w0 base
      have h1 : (base'.card + m) * D ≤ (base.card + (m + 1)) * D := by
        apply Nat.mul_le_mul_right; omega
      exact lt_of_le_of_lt h1 (hsz t.succ)
    obtain ⟨w', hw'_mem, hw'_base, hw'_adj⟩ := ih pool' base' D hbase' hpool' hsz'
    refine ⟨Fin.cases w0 w', ?_, ?_, ?_⟩
    · intro t; refine Fin.cases ?_ ?_ t
      · exact hw0_mem
      · intro i; exact hw'_mem i
    · intro t u hu; refine Fin.cases ?_ ?_ t
      · exact (hw0_adj u hu).symm
      · intro i; exact hw'_base i u (Finset.mem_insert_of_mem hu)
    · intro s t
      refine Fin.cases ?_ ?_ s
      · refine Fin.cases ?_ ?_ t
        · intro hst; exact absurd rfl hst
        · intro j _; exact (hw'_base j w0 (Finset.mem_insert_self w0 base)).symm
      · intro i
        refine Fin.cases ?_ ?_ t
        · intro _; exact hw'_base i w0 (Finset.mem_insert_self w0 base)
        · intro j hst
          exact hw'_adj i j (fun h => hst (congrArg Fin.succ h))

/-- Moving a single vertex `v` to part `j` in a minimum-monochromatic `r`-partition cannot decrease
monochromatic directed edges, hence `d_{V_{col v}}(v) ≤ d_{V_j}(v)`. -/
private lemma min_monoDirEdges_deg_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (col : V → Fin r)
    (hmin : ∀ col' : V → Fin r, monoDirEdges G col ≤ monoDirEdges G col')
    (v : V) (j : Fin r) :
    (Finset.univ.filter fun u : V => G.Adj v u ∧ col u = col v).card ≤
      (Finset.univ.filter fun u : V => G.Adj v u ∧ col u = j).card := by
  by_cases hji : j = col v
  · rw [hji]
  let col' : V → Fin r := Function.update col v j
  have hle := hmin col'
  -- Express `monoDirEdges G f` by splitting `p ∈ univ × univ` into `{p.1 ≠ v ∧ p.2 ≠ v}`,
  -- `{p.1 = v}`, `{p.2 = v}` (note `p.1 = v ∧ p.2 = v` has `¬ G.Adj v v`).
  have hsplit : ∀ f : V → Fin r,
      monoDirEdges G f =
        (Finset.univ.filter fun p : V × V => G.Adj p.1 p.2 ∧ f p.1 = f p.2 ∧ p.1 ≠ v ∧ p.2 ≠ v).card +
        2 * (Finset.univ.filter fun u : V => G.Adj v u ∧ f u = f v).card := by
    intro f
    let S0 := Finset.univ.filter fun p : V × V => G.Adj p.1 p.2 ∧ f p.1 = f p.2 ∧ p.1 ≠ v ∧ p.2 ≠ v
    let S1 := Finset.univ.filter fun p : V × V => G.Adj p.1 p.2 ∧ f p.1 = f p.2 ∧ p.1 = v
    let S2 := Finset.univ.filter fun p : V × V => G.Adj p.1 p.2 ∧ f p.1 = f p.2 ∧ p.2 = v
    have hU : (Finset.univ.filter fun p : V × V => G.Adj p.1 p.2 ∧ f p.1 = f p.2) =
        (S0 ∪ S1) ∪ S2 := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, S0, S1, S2]
      by_cases ha : a = v <;> by_cases hb : b = v
      · subst ha; subst hb; simp
      · simp [ha, hb]
      · simp [ha, hb]
      · simp [ha, hb]
    have hd01 : Disjoint S0 S1 := by
      rw [Finset.disjoint_left]
      intro ⟨a, b⟩ h1 h2
      simp only [Finset.mem_filter, S0, S1] at h1 h2
      exact h1.2.2.2.1 h2.2.2.2
    have hd012 : Disjoint (S0 ∪ S1) S2 := by
      rw [Finset.disjoint_left]
      intro ⟨a, b⟩ h1 h2
      simp only [Finset.mem_union, Finset.mem_filter, S0, S1, S2] at h1 h2
      rcases h1 with h1 | h1
      · exact h1.2.2.2.2 h2.2.2.2
      · have hEq : a = b := h1.2.2.2.trans h2.2.2.2.symm
        exact G.loopless.irrefl a (hEq ▸ h1.2.1)
    have hc1 : S1.card = (Finset.univ.filter fun u : V => G.Adj v u ∧ f u = f v).card := by
      let emb : V ↪ V × V := ⟨fun u => (v, u), fun a b h => by simpa using h⟩
      rw [← Finset.card_map emb]
      congr 1; ext ⟨a, b⟩
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, emb, S1]
      constructor
      · rintro ⟨hadj, hfc, rfl⟩; exact ⟨b, ⟨hadj, hfc.symm⟩, rfl⟩
      · rintro ⟨u, ⟨hadj, hfc⟩, hEq⟩
        change (v, u) = (a, b) at hEq
        rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        exact ⟨hadj, hfc.symm, rfl⟩
    have hc2 : S2.card = (Finset.univ.filter fun u : V => G.Adj v u ∧ f u = f v).card := by
      let emb : V ↪ V × V := ⟨fun u => (u, v), fun a b h => by simpa using h⟩
      rw [← Finset.card_map emb]
      congr 1; ext ⟨a, b⟩
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, emb, S2]
      constructor
      · rintro ⟨hadj, hfc, rfl⟩; exact ⟨a, ⟨hadj.symm, hfc⟩, rfl⟩
      · rintro ⟨u, ⟨hadj, hfc⟩, hEq⟩
        change (u, v) = (a, b) at hEq
        rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        exact ⟨hadj.symm, hfc, rfl⟩
    dsimp [monoDirEdges]
    rw [hU, Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01, hc1, hc2]
    ring
  rw [hsplit col, hsplit col'] at hle
  have hS0_eq :
      (Finset.univ.filter fun p : V × V => G.Adj p.1 p.2 ∧ col p.1 = col p.2 ∧ p.1 ≠ v ∧ p.2 ≠ v) =
      (Finset.univ.filter fun p : V × V => G.Adj p.1 p.2 ∧ col' p.1 = col' p.2 ∧ p.1 ≠ v ∧ p.2 ≠ v) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> rintro ⟨hadj, hc, ha, hb⟩ <;>
      refine ⟨hadj, ?_, ha, hb⟩ <;>
      simpa [col', Function.update_of_ne ha, Function.update_of_ne hb] using hc
  have hS1_eq :
      (Finset.univ.filter fun u : V => G.Adj v u ∧ col' u = col' v) =
      (Finset.univ.filter fun u : V => G.Adj v u ∧ col u = j) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hadj, hc⟩
      have huv : u ≠ v := G.ne_of_adj hadj.symm
      dsimp only [col'] at hc
      rw [Function.update_of_ne huv, Function.update_self] at hc
      exact ⟨hadj, hc⟩
    · rintro ⟨hadj, hc⟩
      have huv : u ≠ v := G.ne_of_adj hadj.symm
      refine ⟨hadj, ?_⟩
      dsimp only [col']
      rw [Function.update_of_ne huv, Function.update_self]
      exact hc
  rw [hS0_eq, hS1_eq] at hle
  omega

/-- Complete `r`-partite graph induced by a coloring `col : V → Fin r` is `(r + 1)`-clique-free,
so the number of cross-pairs is at most `2 * turanNumber (card V) r`. -/
private lemma cross_pairs_le_two_mul_turanNumber {V : Type*} [Fintype V] [DecidableEq V]
    {r : ℕ} (_hr : 1 ≤ r) (col : V → Fin r) :
    (Finset.univ.filter fun p : V × V => col p.1 ≠ col p.2).card ≤
      2 * SimpleGraph.turanNumber (Fintype.card V) r := by
  let H : SimpleGraph V :=
    { Adj := fun a b => col a ≠ col b
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => h rfl⟩ }
  let _ : DecidableRel H.Adj := fun a b => inferInstanceAs (Decidable (col a ≠ col b))
  have hcf : H.CliqueFree (r + 1) := by
    intro s hs
    obtain ⟨a, ha, b, hb, hab, hcol⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to
        (f := col) (s := s) (t := (Finset.univ : Finset (Fin r)))
        (by rw [Finset.card_univ, Fintype.card_fin, hs.2]; omega)
        (fun x _ => Finset.mem_univ (col x))
    exact hs.1 ha hb hab hcol
  have hle : H.edgeFinset.card ≤ SimpleGraph.turanNumber (Fintype.card V) r := hcf.card_edgeFinset_le
  have hdir : (Finset.univ.filter fun p : V × V => col p.1 ≠ col p.2).card =
      2 * H.edgeFinset.card := by
    rw [← SimpleGraph.sum_degrees_eq_twice_card_edges H, Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_filter]
    congr 1; ext w; simp [SimpleGraph.mem_neighborFinset, H]
  calc (Finset.univ.filter fun p : V × V => col p.1 ≠ col p.2).card
      = 2 * H.edgeFinset.card := by convert hdir
    _ ≤ 2 * SimpleGraph.turanNumber (Fintype.card V) r := Nat.mul_le_mul_left 2 hle

/-- Claim 1 of the Stiebitz–Simonovits argument: in an `F_{r+2}`-free graph, no edge lies
inside `S ∩ V_i` for the set `S` of vertices with small missing cross-degrees. -/
private lemma stiebitz_good_indep {r n : ℕ} (hr : 2 ≤ r) (hn_big : 1000 * r + 1000 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (col : Fin n → Fin r) (S : Finset (Fin n)) (D : ℕ)
    (hFk : ¬ HasFk G r)
    (hSV_lb : ∀ i : Fin r, 4 / (5 * (r : ℝ)) * (n : ℝ) ≤
      ((S ∩ Finset.univ.filter (fun v => col v = i)).card : ℝ))
    (hS_miss_sub : ∀ u ∈ S, ∀ j : Fin r, j ≠ col u →
      ∀ P ⊆ Finset.univ.filter (fun v => col v = j),
        (P.filter fun w => ¬ G.Adj u w).card ≤ D)
    (hD_mul_bound : ((r + 3 : ℕ) : ℝ) * (D : ℝ) ≤ 2 / (100 * (r : ℝ)) * (n : ℝ)) :
    ∀ i : Fin r, ∀ x ∈ S ∩ Finset.univ.filter (fun v => col v = i),
      ∀ y ∈ S ∩ Finset.univ.filter (fun v => col v = i), ¬ G.Adj x y := by
  let nr : ℝ := (n : ℝ)
  have hn_pos : 0 < nr := by dsimp [nr]; exact_mod_cast (show 0 < n by omega)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hr_ne : (r : ℝ) ≠ 0 := ne_of_gt hr_pos
  let Vpart : Fin r → Finset (Fin n) := fun i => Finset.univ.filter fun v => col v = i
  intro i x hx y hy hxy
  have hxS : x ∈ S := (Finset.mem_inter.mp hx).1
  have hyS : y ∈ S := (Finset.mem_inter.mp hy).1
  have hxi : col x = i := (Finset.mem_filter.mp (Finset.mem_inter.mp hx).2).2
  have hyi : col y = i := (Finset.mem_filter.mp (Finset.mem_inter.mp hy).2).2
  have hSi_ge3 : 3 ≤ (S ∩ Vpart i).card := by
    have h1 := hSV_lb i
    have h2 : (3 : ℝ) ≤ 4 / (5 * (r : ℝ)) * nr := by
      have hnr_ge : 100 * (r : ℝ) ≤ nr := by
        dsimp [nr]; exact_mod_cast (show 100 * r ≤ n by omega)
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith only [hnr_ge, hr_pos]
    exact_mod_cast (h2.trans h1)
  have hrem_i : (((S ∩ Vpart i).erase x).erase y).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    have hcard_er : (((S ∩ Vpart i).erase x).erase y).card ≥ (S ∩ Vpart i).card - 2 := by
      have h2 := Finset.pred_card_le_card_erase (s := (S ∩ Vpart i).erase x) (a := y)
      have h3 := Finset.pred_card_le_card_erase (s := S ∩ Vpart i) (a := x)
      omega
    rw [hempty, Finset.card_empty] at hcard_er; omega
  obtain ⟨z, hz⟩ := hrem_i
  have hzy : z ≠ y := (Finset.mem_erase.mp hz).1
  have hzx : z ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
  have hzmem : z ∈ S ∩ Vpart i := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2
  have hzS : z ∈ S := (Finset.mem_inter.mp hzmem).1
  have hzi : col z = i := (Finset.mem_filter.mp (Finset.mem_inter.mp hzmem).2).2
  let j : Fin r := if i = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hji : j ≠ i := by
    dsimp [j]; split_ifs with h0
    · rw [h0]; intro hEq; have := congrArg Fin.val hEq; dsimp at this; omega
    · exact Ne.symm h0
  let Pj : Finset (Fin n) := (S ∩ Vpart j).filter fun u => G.Adj x u ∧ G.Adj y u ∧ G.Adj z u
  have hPj_gt1 : 1 < Pj.card := by
    have hsub : (S ∩ Vpart j) \ Pj ⊆
        ((S ∩ Vpart j).filter fun u => ¬ G.Adj x u) ∪
        (((S ∩ Vpart j).filter fun u => ¬ G.Adj y u) ∪
         ((S ∩ Vpart j).filter fun u => ¬ G.Adj z u)) := by
      intro u hu
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_union, Pj, not_and] at hu ⊢
      by_cases h1 : G.Adj x u
      · by_cases h2 : G.Adj y u
        · right; right; exact ⟨hu.1, fun h3 => hu.2 hu.1 h1 h2 h3⟩
        · right; left; exact ⟨hu.1, h2⟩
      · left; exact ⟨hu.1, h1⟩
    have hbad : ((S ∩ Vpart j) \ Pj).card ≤ 3 * D := by
      calc ((S ∩ Vpart j) \ Pj).card
          ≤ ((S ∩ Vpart j).filter fun u => ¬ G.Adj x u).card +
            (((S ∩ Vpart j).filter fun u => ¬ G.Adj y u).card +
             ((S ∩ Vpart j).filter fun u => ¬ G.Adj z u).card) :=
            (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
              (Nat.add_le_add_left (Finset.card_union_le _ _) _))
        _ ≤ D + (D + D) := Nat.add_le_add
            (hS_miss_sub x hxS j (hxi ▸ hji) _ Finset.inter_subset_right)
            (Nat.add_le_add
              (hS_miss_sub y hyS j (hyi ▸ hji) _ Finset.inter_subset_right)
              (hS_miss_sub z hzS j (hzi ▸ hji) _ Finset.inter_subset_right))
        _ = 3 * D := by ring
    have hcard_eq : Pj.card + ((S ∩ Vpart j) \ Pj).card = (S ∩ Vpart j).card := by
      rw [add_comm]; exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    have hSJ := hSV_lb j
    have h3D : (3 * D : ℝ) + 2 ≤ 4 / (5 * (r : ℝ)) * nr := by
      have h3le : (3 : ℝ) ≤ ((r + 3 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ r + 3 by omega)
      have hnr_ge : 100 * (r : ℝ) ≤ nr := by
        dsimp [nr]; exact_mod_cast (show 100 * r ≤ n by omega)
      have h2le : (2 : ℝ) ≤ 78 / (100 * (r : ℝ)) * nr := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        linarith only [hnr_ge, hr_pos]
      have h45 : 4 / (5 * (r : ℝ)) * nr = 2 / (100 * (r : ℝ)) * nr + 78 / (100 * (r : ℝ)) * nr := by
        field_simp [hr_ne]; ring
      have h3D_le : (3 : ℝ) * (D : ℝ) ≤ ((r + 3 : ℕ) : ℝ) * (D : ℝ) :=
        mul_le_mul_of_nonneg_right h3le (Nat.cast_nonneg _)
      rw [h45]
      linarith only [h3D_le, hD_mul_bound, h2le]
    have h2leP : (2 : ℝ) ≤ (Pj.card : ℝ) := by
      have h1 : (Pj.card : ℝ) + (((S ∩ Vpart j) \ Pj).card : ℝ) = ((S ∩ Vpart j).card : ℝ) := by
        exact_mod_cast hcard_eq
      have h2 : (((S ∩ Vpart j) \ Pj).card : ℝ) ≤ (3 * D : ℝ) := by exact_mod_cast hbad
      linarith only [h1, h2, h3D, hSJ]
    exact_mod_cast (show (1 : ℝ) < (Pj.card : ℝ) by linarith only [h2leP])
  obtain ⟨b₁, hb₁, b₂, hb₂, hbne⟩ := Finset.one_lt_card.mp hPj_gt1
  rw [Finset.mem_filter] at hb₁ hb₂
  have hb₁S : b₁ ∈ S := (Finset.mem_inter.mp hb₁.1).1
  have hb₂S : b₂ ∈ S := (Finset.mem_inter.mp hb₂.1).1
  have hb₁j : col b₁ = j := (Finset.mem_filter.mp (Finset.mem_inter.mp hb₁.1).2).2
  have hb₂j : col b₂ = j := (Finset.mem_filter.mp (Finset.mem_inter.mp hb₂.1).2).2
  let rem : Finset (Fin r) := (Finset.univ.erase i).erase j
  have hrem_card : rem.card = r - 2 := by
    have hj_in : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
    rw [Finset.card_erase_of_mem hj_in, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
    omega
  let eqv : Fin (r - 2) ≃ {ℓ : Fin r // ℓ ∈ rem} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hrem_card])).symm
  have hrem_ne : ∀ t : Fin (r - 2), (eqv t).1 ≠ i ∧ (eqv t).1 ≠ j := fun t => by
    have hm := (eqv t).2
    exact ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1, (Finset.mem_erase.mp hm).1⟩
  let base : Finset (Fin n) := {x, y, z, b₁, b₂}
  have hbase_card : base.card ≤ 5 := by
    calc base.card ≤ ({y, z, b₁, b₂} : Finset (Fin n)).card + 1 := Finset.card_insert_le _ _
      _ ≤ ({z, b₁, b₂} : Finset (Fin n)).card + 2 := by
          have := Finset.card_insert_le y {z, b₁, b₂}; omega
      _ ≤ ({b₁, b₂} : Finset (Fin n)).card + 3 := by
          have := Finset.card_insert_le z {b₁, b₂}; omega
      _ ≤ ({b₂} : Finset (Fin n)).card + 4 := by
          have := Finset.card_insert_le b₁ {b₂}; omega
      _ = 5 := by simp
  obtain ⟨w, _, hw_base, hw_adj⟩ :=
    exists_greedy_clique G (r - 2) (fun t => S ∩ Vpart (eqv t).1) base D
      (fun u hu t => by
        have h1 := hrem_ne t
        simp only [Finset.mem_insert, Finset.mem_singleton, base] at hu
        rcases hu with rfl | rfl | rfl | rfl | rfl
        · exact hS_miss_sub u hxS _ (hxi ▸ h1.1) _ Finset.inter_subset_right
        · exact hS_miss_sub u hyS _ (hyi ▸ h1.1) _ Finset.inter_subset_right
        · exact hS_miss_sub u hzS _ (hzi ▸ h1.1) _ Finset.inter_subset_right
        · exact hS_miss_sub u hb₁S _ (hb₁j ▸ h1.2) _ Finset.inter_subset_right
        · exact hS_miss_sub u hb₂S _ (hb₂j ▸ h1.2) _ Finset.inter_subset_right)
      (fun s t hst u hu => by
        have huS : u ∈ S := (Finset.mem_inter.mp hu).1
        have hui : col u = (eqv s).1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hu).2).2
        have hne : (eqv t).1 ≠ col u := by
          rw [hui]; exact fun hEq => hst (eqv.injective (Subtype.ext hEq.symm))
        exact hS_miss_sub u huS _ hne _ Finset.inter_subset_right)
      (fun t => by
        have hSV := hSV_lb (eqv t).1
        have h1 : (((base.card + (r - 2)) * D : ℕ) : ℝ) ≤ ((r + 3 : ℕ) : ℝ) * (D : ℝ) := by
          have hle : (base.card + (r - 2)) * D ≤ (r + 3) * D :=
            Nat.mul_le_mul_right D (by omega)
          exact_mod_cast hle
        have hlt : 2 / (100 * (r : ℝ)) * nr < 4 / (5 * (r : ℝ)) * nr := by
          have hid : 4 / (5 * (r : ℝ)) - 2 / (100 * (r : ℝ)) = 78 / (100 * (r : ℝ)) := by
            field_simp [hr_ne]; ring
          have hpos78 : (0 : ℝ) < 78 / (100 * (r : ℝ)) := by positivity
          have hlt1 : 2 / (100 * (r : ℝ)) < 4 / (5 * (r : ℝ)) := by linarith only [hid, hpos78]
          exact mul_lt_mul_of_pos_right hlt1 hn_pos
        exact_mod_cast (lt_of_le_of_lt (h1.trans hD_mul_bound) (lt_of_lt_of_le hlt hSV)))
  exact hFk ⟨x, y, z, b₁, b₂, w, hzx, hzy, hbne, hxy,
    hb₁.2.1, hb₁.2.2.1, hb₁.2.2.2, hb₂.2.1, hb₂.2.2.1, hb₂.2.2.2,
    fun t => ⟨hw_base t x (by simp [base]), hw_base t y (by simp [base]),
      hw_base t z (by simp [base]), hw_base t b₁ (by simp [base]),
      hw_base t b₂ (by simp [base])⟩,
    hw_adj⟩

/-- Claim 2 of the Stiebitz–Simonovits argument: every bad vertex `v ∈ B` has internal degree
at most `(1 / 10)` times its missing cross-degree. -/
private lemma stiebitz_bad_deg_le {r n : ℕ} (hr : 2 ≤ r) (hn_big : 1000 * r + 1000 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (col : Fin n → Fin r) (B : Finset (Fin n)) (D : ℕ) (γ ε : ℝ)
    (hFk : ¬ HasFk G r)
    (hcol_min' : ∀ col' : Fin n → Fin r, monoDirEdges G col ≤ monoDirEdges G col')
    (hVpart_lb : ∀ i : Fin r, 9 / (10 * (r : ℝ)) * (n : ℝ) ≤
      ((Finset.univ.filter (fun v => col v = i)).card : ℝ))
    (hmdeg_B : ∀ v ∈ B, γ * (n : ℝ) ≤
      ((Finset.univ.filter fun u => col u ≠ col v ∧ ¬ G.Adj v u).card : ℝ))
    (hB_card : (B.card : ℝ) ≤ (2 * ε / γ) * (n : ℝ))
    (h2eg_le : 2 * ε / γ ≤ γ / 10)
    (hB_tiny : (B.card : ℝ) ≤ 1 / (100 * (r : ℝ)) * (n : ℝ))
    (hSV_lb : ∀ i : Fin r, 4 / (5 * (r : ℝ)) * (n : ℝ) ≤
      (((Finset.univ \ B) ∩ Finset.univ.filter (fun v => col v = i)).card : ℝ))
    (hS_miss_sub : ∀ u ∈ (Finset.univ \ B), ∀ j : Fin r, j ≠ col u →
      ∀ P ⊆ Finset.univ.filter (fun v => col v = j),
        (P.filter fun w => ¬ G.Adj u w).card ≤ D)
    (hD_mul_bound : ((r + 3 : ℕ) : ℝ) * (D : ℝ) ≤ 2 / (100 * (r : ℝ)) * (n : ℝ)) :
    ∀ v ∈ B,
      (((Finset.univ.filter (fun u => col u = col v)).filter fun u => G.Adj v u).card : ℝ) ≤
        (1 / 10) * ((Finset.univ.filter fun u => col u ≠ col v ∧ ¬ G.Adj v u).card : ℝ) := by
  let nr : ℝ := (n : ℝ)
  have hn_pos : 0 < nr := by dsimp [nr]; exact_mod_cast (show 0 < n by omega)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hr_ne : (r : ℝ) ≠ 0 := ne_of_gt hr_pos
  let Vpart : Fin r → Finset (Fin n) := fun i => Finset.univ.filter fun v => col v = i
  let mdeg : Fin n → ℕ := fun v => (Finset.univ.filter fun u => col u ≠ col v ∧ ¬ G.Adj v u).card
  let S : Finset (Fin n) := Finset.univ \ B
  intro v hv
  set i := col v
  by_cases hhas : ∃ y ∈ S ∩ Vpart i, G.Adj v y
  · obtain ⟨y, hy, hvy⟩ := hhas
    have hyS : y ∈ S := (Finset.mem_inter.mp hy).1
    have hyi : col y = i := (Finset.mem_filter.mp (Finset.mem_inter.mp hy).2).2
    have hex_j : ∃ j : Fin r, j ≠ i ∧
        ((S ∩ Vpart j).filter fun u => G.Adj v u).card ≤ (r + 3) * D + 2 := by
      by_contra hall
      push Not at hall
      have hSi_ge2 : 2 ≤ (S ∩ Vpart i).card := by
        have h1 := hSV_lb i
        have h2 : (2 : ℝ) ≤ 4 / (5 * (r : ℝ)) * nr := by
          have hnr_ge : 100 * (r : ℝ) ≤ nr := by
            dsimp [nr]; exact_mod_cast (show 100 * r ≤ n by omega)
          rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          linarith only [hnr_ge, hr_pos]
        exact_mod_cast (h2.trans h1)
      have hrem_i : ((S ∩ Vpart i).erase y).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hempty
        have h1 := Finset.pred_card_le_card_erase (s := S ∩ Vpart i) (a := y)
        rw [hempty, Finset.card_empty] at h1; omega
      obtain ⟨z, hz⟩ := hrem_i
      have hzy : z ≠ y := (Finset.mem_erase.mp hz).1
      have hzmem : z ∈ S ∩ Vpart i := (Finset.mem_erase.mp hz).2
      have hzS : z ∈ S := (Finset.mem_inter.mp hzmem).1
      have hzi : col z = i := (Finset.mem_filter.mp (Finset.mem_inter.mp hzmem).2).2
      have hzv : z ≠ v := fun hEq => (Finset.mem_sdiff.mp hzS).2 (hEq ▸ hv)
      let j : Fin r := if i = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hji : j ≠ i := by
        dsimp [j]; split_ifs with h0
        · rw [h0]; intro hEq; have := congrArg Fin.val hEq; dsimp at this; omega
        · exact Ne.symm h0
      let Qj : Finset (Fin n) := (S ∩ Vpart j).filter fun u => G.Adj v u
      let Pj : Finset (Fin n) := Qj.filter fun u => G.Adj y u ∧ G.Adj z u
      have hPj_gt1 : 1 < Pj.card := by
        have hsub : Qj \ Pj ⊆ (Qj.filter fun u => ¬ G.Adj y u) ∪ (Qj.filter fun u => ¬ G.Adj z u) := by
          intro u hu
          simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_union, Pj, not_and] at hu ⊢
          by_cases h1 : G.Adj y u
          · right; exact ⟨hu.1, fun h2 => hu.2 hu.1 h1 h2⟩
          · left; exact ⟨hu.1, h1⟩
        have hQj_sub : Qj ⊆ Vpart j := (Finset.filter_subset _ _).trans Finset.inter_subset_right
        have hbad : (Qj \ Pj).card ≤ 2 * D := by
          calc (Qj \ Pj).card
              ≤ (Qj.filter fun u => ¬ G.Adj y u).card + (Qj.filter fun u => ¬ G.Adj z u).card :=
                (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
            _ ≤ D + D := Nat.add_le_add
                (hS_miss_sub y hyS j (hyi ▸ hji) Qj hQj_sub)
                (hS_miss_sub z hzS j (hzi ▸ hji) Qj hQj_sub)
            _ = 2 * D := by ring
        have hcard_eq : Pj.card + (Qj \ Pj).card = Qj.card := by
          rw [add_comm]; exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
        have hQj_gt : (r + 3) * D + 2 < Qj.card := hall j hji
        have h2D_le : 2 * D ≤ (r + 3) * D := Nat.mul_le_mul_right D (by omega)
        omega
      obtain ⟨b₁, hb₁, b₂, hb₂, hbne⟩ := Finset.one_lt_card.mp hPj_gt1
      rw [Finset.mem_filter] at hb₁ hb₂
      have hb₁Q := Finset.mem_filter.mp hb₁.1
      have hb₂Q := Finset.mem_filter.mp hb₂.1
      have hb₁S : b₁ ∈ S := (Finset.mem_inter.mp hb₁Q.1).1
      have hb₂S : b₂ ∈ S := (Finset.mem_inter.mp hb₂Q.1).1
      have hb₁j : col b₁ = j := (Finset.mem_filter.mp (Finset.mem_inter.mp hb₁Q.1).2).2
      have hb₂j : col b₂ = j := (Finset.mem_filter.mp (Finset.mem_inter.mp hb₂Q.1).2).2
      let rem : Finset (Fin r) := (Finset.univ.erase i).erase j
      have hrem_card : rem.card = r - 2 := by
        have hj_in : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
        rw [Finset.card_erase_of_mem hj_in, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin]
        omega
      let eqv : Fin (r - 2) ≃ {ℓ : Fin r // ℓ ∈ rem} :=
        (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hrem_card])).symm
      have hrem_ne : ∀ t : Fin (r - 2), (eqv t).1 ≠ i ∧ (eqv t).1 ≠ j := fun t => by
        have hm := (eqv t).2
        exact ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1, (Finset.mem_erase.mp hm).1⟩
      let base : Finset (Fin n) := {y, z, b₁, b₂}
      have hbase_card : base.card ≤ 4 := by
        calc base.card ≤ ({z, b₁, b₂} : Finset (Fin n)).card + 1 := Finset.card_insert_le _ _
          _ ≤ ({b₁, b₂} : Finset (Fin n)).card + 2 := by
              have := Finset.card_insert_le z {b₁, b₂}; omega
          _ ≤ ({b₂} : Finset (Fin n)).card + 3 := by
              have := Finset.card_insert_le b₁ {b₂}; omega
          _ = 4 := by simp
      let pool : Fin (r - 2) → Finset (Fin n) := fun t =>
        (S ∩ Vpart (eqv t).1).filter fun u => G.Adj v u
      have hpool_sub : ∀ t, pool t ⊆ Vpart (eqv t).1 :=
        fun t => (Finset.filter_subset _ _).trans Finset.inter_subset_right
      obtain ⟨w, hw_mem, hw_base, hw_adj⟩ :=
        exists_greedy_clique G (r - 2) pool base D
          (fun u hu t => by
            have h1 := hrem_ne t
            simp only [Finset.mem_insert, Finset.mem_singleton, base] at hu
            rcases hu with rfl | rfl | rfl | rfl
            · exact hS_miss_sub u hyS _ (hyi ▸ h1.1) _ (hpool_sub t)
            · exact hS_miss_sub u hzS _ (hzi ▸ h1.1) _ (hpool_sub t)
            · exact hS_miss_sub u hb₁S _ (hb₁j ▸ h1.2) _ (hpool_sub t)
            · exact hS_miss_sub u hb₂S _ (hb₂j ▸ h1.2) _ (hpool_sub t))
          (fun s t hst u hu => by
            have huI := (Finset.mem_filter.mp hu).1
            have huS : u ∈ S := (Finset.mem_inter.mp huI).1
            have hui : col u = (eqv s).1 := (Finset.mem_filter.mp (Finset.mem_inter.mp huI).2).2
            have hne : (eqv t).1 ≠ col u := by
              rw [hui]; exact fun hEq => hst (eqv.injective (Subtype.ext hEq.symm))
            exact hS_miss_sub u huS _ hne _ (hpool_sub t))
          (fun t => by
            have hgt := hall (eqv t).1 (hrem_ne t).1
            have hle : (base.card + (r - 2)) * D ≤ (r + 3) * D + 2 := by
              have : base.card + (r - 2) ≤ r + 3 := by omega
              calc (base.card + (r - 2)) * D ≤ (r + 3) * D := Nat.mul_le_mul_right D this
                _ ≤ (r + 3) * D + 2 := by omega
            exact lt_of_le_of_lt hle hgt)
      exact hFk ⟨v, y, z, b₁, b₂, w, hzv, hzy, hbne, hvy,
        hb₁Q.2, hb₁.2.1, hb₁.2.2, hb₂Q.2, hb₂.2.1, hb₂.2.2,
        fun t => ⟨(Finset.mem_filter.mp (hw_mem t)).2.symm,
          hw_base t y (by simp [base]), hw_base t z (by simp [base]),
          hw_base t b₁ (by simp [base]), hw_base t b₂ (by simp [base])⟩,
        hw_adj⟩
    obtain ⟨j, hji, hj_bound⟩ := hex_j
    have hdvj : ((Vpart j).filter fun u => G.Adj v u).card ≤
        ((S ∩ Vpart j).filter fun u => G.Adj v u).card + B.card := by
      have hsub : (Vpart j).filter (fun u => G.Adj v u) ⊆
          ((S ∩ Vpart j).filter fun u => G.Adj v u) ∪ B := by
        intro u hu
        rw [Finset.mem_filter] at hu
        by_cases hB : u ∈ B
        · exact Finset.mem_union_right _ hB
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
            ⟨Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hB⟩, hu.1⟩, hu.2⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hmin_v : ((Vpart i).filter fun u => G.Adj v u).card ≤
        ((Vpart j).filter fun u => G.Adj v u).card := by
      have h := min_monoDirEdges_deg_le G col hcol_min' v j
      convert h using 2 <;> (ext u; simp [Vpart, i, and_comm])
    have hdvj_R : (((Vpart j).filter fun u => G.Adj v u).card : ℝ) ≤ 4 / (100 * (r : ℝ)) * nr := by
      have h1 : (((Vpart j).filter fun u => G.Adj v u).card : ℝ) ≤
          ((r + 3 : ℕ) : ℝ) * (D : ℝ) + 2 + (B.card : ℝ) := by
        have hnat : ((Vpart j).filter fun u => G.Adj v u).card ≤ (r + 3) * D + 2 + B.card :=
          hdvj.trans (Nat.add_le_add_right hj_bound _)
        exact_mod_cast hnat
      have h2le : (2 : ℝ) ≤ 1 / (100 * (r : ℝ)) * nr := by
        have h200 : (200 : ℝ) * (r : ℝ) ≤ nr := by
          dsimp [nr]; exact_mod_cast (show 200 * r ≤ n by omega)
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        linarith only [h200]
      have hsum4 : 2 / (100 * (r : ℝ)) * nr + 1 / (100 * (r : ℝ)) * nr + 1 / (100 * (r : ℝ)) * nr =
          4 / (100 * (r : ℝ)) * nr := by ring
      linarith only [h1, hD_mul_bound, h2le, hB_tiny, hsum4]
    have hmdeg_ge : 1 / (2 * (r : ℝ)) * nr ≤ (mdeg v : ℝ) := by
      have hsplit_j : ((Vpart j).filter fun u => G.Adj v u).card +
          ((Vpart j).filter fun u => ¬ G.Adj v u).card = (Vpart j).card := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
        congr 1; ext u; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      have hsub_m : (Vpart j).filter (fun u => ¬ G.Adj v u) ⊆
          Finset.univ.filter (fun u => col u ≠ col v ∧ ¬ G.Adj v u) := by
        intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Vpart] at hu ⊢
        exact ⟨hu.1.symm ▸ hji, hu.2⟩
      have hle_m : (((Vpart j).filter fun u => ¬ G.Adj v u).card : ℝ) ≤ (mdeg v : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub_m
      have hsplitR : (((Vpart j).filter fun u => G.Adj v u).card : ℝ) +
          (((Vpart j).filter fun u => ¬ G.Adj v u).card : ℝ) = ((Vpart j).card : ℝ) := by
        exact_mod_cast hsplit_j
      have hVj := hVpart_lb j
      have hnum : 1 / (2 * (r : ℝ)) ≤ 9 / (10 * (r : ℝ)) - 4 / (100 * (r : ℝ)) := by
        have hid : 9 / (10 * (r : ℝ)) - 4 / (100 * (r : ℝ)) - 1 / (2 * (r : ℝ)) = 36 / (100 * (r : ℝ)) := by
          field_simp [hr_ne]; ring
        have hpos36 : (0 : ℝ) < 36 / (100 * (r : ℝ)) := by positivity
        linarith only [hid, hpos36]
      have hnumn : 1 / (2 * (r : ℝ)) * nr ≤ (9 / (10 * (r : ℝ)) - 4 / (100 * (r : ℝ))) * nr :=
        mul_le_mul_of_nonneg_right hnum hn_pos.le
      linarith only [hle_m, hsplitR, hVj, hdvj_R, hnumn]
    have hmin_R : (((Vpart i).filter fun u => G.Adj v u).card : ℝ) ≤
        (((Vpart j).filter fun u => G.Adj v u).card : ℝ) := by exact_mod_cast hmin_v
    have hcmp : 4 / (100 * (r : ℝ)) ≤ (1 / 10) * (1 / (2 * (r : ℝ))) := by
      have hid : (1 / 10) * (1 / (2 * (r : ℝ))) - 4 / (100 * (r : ℝ)) = 1 / (100 * (r : ℝ)) := by
        field_simp [hr_ne]; ring
      have hpos1 : (0 : ℝ) < 1 / (100 * (r : ℝ)) := by positivity
      linarith only [hid, hpos1]
    have hcmpn : 4 / (100 * (r : ℝ)) * nr ≤ (1 / 10) * (1 / (2 * (r : ℝ)) * nr) := by
      have := mul_le_mul_of_nonneg_right hcmp hn_pos.le
      linarith only [this]
    linarith only [hmin_R, hdvj_R, hcmpn, hmdeg_ge]
  · push Not at hhas
    have hsub : (Vpart i).filter (fun u => G.Adj v u) ⊆ B := by
      intro u hu
      rw [Finset.mem_filter] at hu
      by_contra huB
      exact hhas u (Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huB⟩, hu.1⟩) hu.2
    have hleB : (((Vpart i).filter fun u => G.Adj v u).card : ℝ) ≤ (B.card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hmv := hmdeg_B v hv
    calc (((Vpart i).filter fun u => G.Adj v u).card : ℝ)
        ≤ (B.card : ℝ) := hleB
      _ ≤ (2 * ε / γ) * nr := hB_card
      _ ≤ (γ / 10) * nr := mul_le_mul_of_nonneg_right h2eg_le hn_pos.le
      _ = (1 / 10) * (γ * nr) := by ring
      _ ≤ (1 / 10) * (mdeg v : ℝ) := by linarith only [hmv]

/-- Core Stiebitz–Simonovits theorem: for `r ≥ 2` and sufficiently large `n`, no `(r + 2)`-critical
graph on `n` vertices has at least `turanNumber n r` edges. -/
private lemma stiebitz_core (r : ℕ) (hr : 2 ≤ r) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ G : SimpleGraph (Fin n),
      IsKCritical G (r + 2) → G.edgeSet.ncard < SimpleGraph.turanNumber n r := by
  classical
  set γ : ℝ := 1 / (100 * (r : ℝ) * ((r + 2 : ℕ) : ℝ))
  have hγ_pos : 0 < γ := by positivity
  set ε : ℝ := γ ^ 2 / (1000 * (r : ℝ) ^ 2)
  have hε_pos : 0 < ε := by positivity
  obtain ⟨δ, hδ_pos, N₁, hN₁⟩ := ktK22_free_stability (r - 2) ε hε_pos
  -- Choose `N` large enough for all linear/constant slack terms.
  let N : ℕ := max N₁ (Nat.ceil (4 * ((r : ℝ) ^ 2 + 1) / δ) +
      Nat.ceil (2 * ((r : ℝ) ^ 2 + 1) / ε) + 1000 * (r + 3) ^ 4)
  refine ⟨N, fun n hn G hcrit => ?_⟩
  rw [edgeSet_ncard_eq_card_edgeFinset G]
  by_contra hge
  push Not at hge
  have hr4 : 1000 * r + 1000 ≤ 1000 * (r + 3) ^ 4 := by
    have hpow : r + 1 ≤ (r + 3) ^ 4 :=
      le_trans (by omega) (Nat.le_self_pow (by norm_num) (r + 3))
    omega
  have hn_big : 1000 * r + 1000 ≤ n := by omega
  have hFk : ¬ HasFk G r := not_hasFk_of_isKCritical hr hcrit
  have hKt : ¬ HasKtK22 G (r - 1) := fun h => hFk (hasFk_of_hasKtK22 hr h)
  have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
  let nr : ℝ := (n : ℝ)
  have hn_pos : 0 < nr := by dsimp [nr]; exact_mod_cast (show 0 < n by omega)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hr2_pos : (0 : ℝ) < ((r + 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < r + 2 by omega)
  -- Step 1: Turán lower bound implies `e(G) ≥ (1 - 1/r - δ) n^2 / 2`, so Stability applies!
  have htur_lb : (1 - 1 / (r : ℝ)) * nr ^ 2 / 2 - (r : ℝ) ^ 2 - 1 ≤
      (SimpleGraph.turanNumber n r : ℝ) := by
    have h1 : (n ^ 2 - r ^ 2) * (r - 1) ≤ 2 * r * (SimpleGraph.turanNumber n r + 1) := by
      rw [SimpleGraph.turanNumber_eq]
      have hmod : n % r < r := Nat.mod_lt n (by omega)
      have hsq : (n % r) ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left hmod.le 2
      have hsub : n ^ 2 - r ^ 2 ≤ n ^ 2 - (n % r) ^ 2 := Nat.sub_le_sub_left hsq (n ^ 2)
      have hmul : (n ^ 2 - r ^ 2) * (r - 1) ≤ (n ^ 2 - (n % r) ^ 2) * (r - 1) :=
        Nat.mul_le_mul_right (r - 1) hsub
      have hdiv := Nat.lt_div_mul_add (a := (n ^ 2 - (n % r) ^ 2) * (r - 1)) (b := 2 * r) (by omega)
      have h2 : (n ^ 2 - (n % r) ^ 2) * (r - 1) ≤
          2 * r * ((n ^ 2 - (n % r) ^ 2) * (r - 1) / (2 * r) + 1) := by
        have : ((n ^ 2 - (n % r) ^ 2) * (r - 1) / (2 * r)) * (2 * r) + 2 * r =
            2 * r * ((n ^ 2 - (n % r) ^ 2) * (r - 1) / (2 * r) + 1) := by ring
        omega
      calc (n ^ 2 - r ^ 2) * (r - 1)
          ≤ (n ^ 2 - (n % r) ^ 2) * (r - 1) := hmul
        _ ≤ 2 * r * ((n ^ 2 - (n % r) ^ 2) * (r - 1) / (2 * r) + 1) := h2
        _ ≤ 2 * r * ((n ^ 2 - (n % r) ^ 2) * (r - 1) / (2 * r) + (n % r).choose 2 + 1) := by
            apply Nat.mul_le_mul_left; omega
    have h1R : (((n ^ 2 - r ^ 2) * (r - 1) : ℕ) : ℝ) ≤
        2 * (r : ℝ) * ((SimpleGraph.turanNumber n r : ℝ) + 1) := by exact_mod_cast h1
    have hr2n : r ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left (by omega) 2
    rw [Nat.cast_mul, Nat.cast_sub hr2n, Nat.cast_sub (by omega : 1 ≤ r)] at h1R
    push_cast at h1R
    have hident : 2 * (r : ℝ) * ((1 - 1 / (r : ℝ)) * nr ^ 2 / 2 - (r : ℝ) ^ 2 - 1) =
        nr ^ 2 * ((r : ℝ) - 1) - 2 * (r : ℝ) ^ 3 - 2 * (r : ℝ) := by
      field_simp
    have h2 : 2 * (r : ℝ) * ((1 - 1 / (r : ℝ)) * nr ^ 2 / 2 - (r : ℝ) ^ 2 - 1) ≤
        2 * (r : ℝ) * (SimpleGraph.turanNumber n r : ℝ) := by
      rw [hident]
      have hge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
      dsimp [nr]
      nlinarith only [h1R, hge1, sq_nonneg (r : ℝ)]
    nlinarith only [h2, hr_pos]
  have hgeR : (SimpleGraph.turanNumber n r : ℝ) ≤ (G.edgeFinset.card : ℝ) := by exact_mod_cast hge
  have hslack_δ : (r : ℝ) ^ 2 + 1 ≤ δ * nr ^ 2 / 2 := by
    have h1 : 4 * ((r : ℝ) ^ 2 + 1) / δ ≤ nr := by
      have hceil : (Nat.ceil (4 * ((r : ℝ) ^ 2 + 1) / δ) : ℝ) ≤ nr := by
        dsimp [nr]; exact_mod_cast (show Nat.ceil (4 * ((r : ℝ) ^ 2 + 1) / δ) ≤ n by omega)
      exact (Nat.le_ceil _).trans hceil
    have h2 : 4 * ((r : ℝ) ^ 2 + 1) ≤ δ * nr := by
      have := (div_le_iff₀ hδ_pos).mp h1; linarith only [this]
    have hnr1 : (2 : ℝ) ≤ nr := by dsimp [nr]; exact_mod_cast (show 2 ≤ n by omega)
    nlinarith only [h2, hnr1, hδ_pos, hn_pos]
  have hE_stab : (1 - 1 / (((r - 2) + 2 : ℕ) : ℝ) - δ) * (Fintype.card (Fin n) : ℝ) ^ 2 / 2 ≤
      (G.edgeFinset.card : ℝ) := by
    rw [hcard]
    have hr_eq : ((r - 2) + 2 : ℕ) = r := by omega
    rw [hr_eq]
    dsimp [nr] at htur_lb hslack_δ
    linarith only [htur_lb, hgeR, hslack_δ]
  have hKt' : ¬ HasKtK22 G ((r - 2) + 1) := by
    have : (r - 2) + 1 = r - 1 := by omega
    rwa [this]
  obtain ⟨col₀, hcol₀⟩ := hN₁ G (by rw [hcard]; omega) hKt' hE_stab
  rw [hcard] at hcol₀
  -- Step 2: Choose an `r`-coloring `col : Fin n → Fin r` minimizing `monoDirEdges G col`.
  have hfun_ne : (Finset.univ : Finset (Fin n → Fin r)).Nonempty :=
    ⟨fun _ => ⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨col, _, hcol_min⟩ := Finset.exists_min_image Finset.univ (monoDirEdges G) hfun_ne
  have hcol_min' : ∀ col' : Fin n → Fin r, monoDirEdges G col ≤ monoDirEdges G col' :=
    fun col' => hcol_min col' (Finset.mem_univ col')
  have hEin_le : (monoDirEdges G col : ℝ) ≤ 2 * ε * nr ^ 2 := by
    let eqvr : Fin (r - 2 + 2) ≃ Fin r := finCongr (by omega)
    let col₀' : Fin n → Fin r := fun v => eqvr (col₀ v)
    have hmono_eq : monoDirEdges G col₀' = monoDirEdges G col₀ := by
      dsimp [monoDirEdges, col₀']
      refine congrArg Finset.card ?_
      ext ⟨a, b⟩
      simp
    have h1 : (monoDirEdges G col : ℝ) ≤ (monoDirEdges G col₀ : ℝ) := by
      rw [← hmono_eq]; exact_mod_cast hcol_min' col₀'
    exact h1.trans hcol₀
  -- Step 3: Exact identity relating `2 * e(G)`, `E_in`, cross pairs, and missing cross pairs `M`.
  set Ein : ℕ := monoDirEdges G col
  let crossPairs : Finset (Fin n × Fin n) := Finset.univ.filter fun p => col p.1 ≠ col p.2
  let missCross : Finset (Fin n × Fin n) := Finset.univ.filter fun p => col p.1 ≠ col p.2 ∧ ¬ G.Adj p.1 p.2
  let edgeCross : Finset (Fin n × Fin n) := Finset.univ.filter fun p => G.Adj p.1 p.2 ∧ col p.1 ≠ col p.2
  have hcross_split : crossPairs.card = edgeCross.card + missCross.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        crossPairs, edgeCross, missCross]
      tauto
    · rw [Finset.disjoint_left]
      intro ⟨a, b⟩ h1 h2
      simp only [Finset.mem_filter, edgeCross, missCross] at h1 h2
      exact h2.2.2 h1.2.1
  have hedge_split : 2 * G.edgeFinset.card = Ein + edgeCross.card := by
    have hdirG : 2 * G.edgeFinset.card = (Finset.univ.filter fun p : Fin n × Fin n => G.Adj p.1 p.2).card := by
      rw [← SimpleGraph.sum_degrees_eq_twice_card_edges G, Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_filter]
      congr 1; ext w; simp [SimpleGraph.mem_neighborFinset]
    rw [hdirG]
    dsimp [Ein, monoDirEdges, edgeCross]
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      tauto
    · rw [Finset.disjoint_left]
      intro ⟨a, b⟩ h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact h2.2.2 h1.2.2
  have hcross_le_tur : crossPairs.card ≤ 2 * SimpleGraph.turanNumber n r := by
    simpa [hcard] using cross_pairs_le_two_mul_turanNumber (by omega) col
  have hM_le_Ein : missCross.card ≤ Ein := by omega
  have hM_le_R : (missCross.card : ℝ) ≤ 2 * ε * nr ^ 2 := by
    exact (Nat.cast_le.mpr hM_le_Ein).trans hEin_le
  -- Step 4: Part size lower bound `|V_i| ≥ (9 / (10 * r)) * n` for every `i : Fin r`.
  let Vpart : Fin r → Finset (Fin n) := fun i => Finset.univ.filter fun v => col v = i
  have hsum_V : ∑ i : Fin r, (Vpart i).card = n := by
    have h1 := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n)))
      (t := (Finset.univ : Finset (Fin r))) (f := col) (fun x _ => Finset.mem_univ _)
    simpa [Vpart] using h1.symm
  have hsum_Vsq : ∑ i : Fin r, (Vpart i).card ^ 2 + crossPairs.card = n ^ 2 := by
    have hsame : (Finset.univ.filter fun p : Fin n × Fin n => col p.1 = col p.2).card =
        ∑ i : Fin r, (Vpart i).card ^ 2 := by
      have hbi : (Finset.univ.filter fun p : Fin n × Fin n => col p.1 = col p.2) =
          Finset.univ.biUnion fun i : Fin r => Vpart i ×ˢ Vpart i := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_product, Vpart]
        exact ⟨fun h => ⟨col a, rfl, h.symm⟩, fun ⟨i, ha, hb⟩ => ha.trans hb.symm⟩
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.card_product, sq]
      · intro i _ j _ hij
        dsimp [Function.onFun]
        rw [Finset.disjoint_left]
        intro ⟨a, b⟩ h1 h2
        simp only [Finset.mem_product, Finset.mem_filter, Vpart] at h1 h2
        exact hij (h1.1.2.symm.trans h2.1.2)
    rw [← hsame, ← Finset.card_union_of_disjoint]
    · have huniv : ((Finset.univ.filter fun p : Fin n × Fin n => col p.1 = col p.2) ∪ crossPairs) =
          Finset.univ := by
        ext ⟨a, b⟩; simp [crossPairs]; exact em _
      rw [huniv, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq]
    · rw [Finset.disjoint_left]
      intro ⟨a, b⟩ h1 h2
      simp only [Finset.mem_filter, crossPairs] at h1 h2
      exact h2.2 h1.2
  have hslack_ε : 2 * ((r : ℝ) ^ 2 + 1) ≤ ε * nr ^ 2 := by
    have h1 : 2 * ((r : ℝ) ^ 2 + 1) / ε ≤ nr := by
      have hceil : (Nat.ceil (2 * ((r : ℝ) ^ 2 + 1) / ε) : ℝ) ≤ nr := by
        dsimp [nr]; exact_mod_cast (show Nat.ceil (2 * ((r : ℝ) ^ 2 + 1) / ε) ≤ n by omega)
      exact (Nat.le_ceil _).trans hceil
    have h2 : 2 * ((r : ℝ) ^ 2 + 1) ≤ ε * nr := by
      have := (div_le_iff₀ hε_pos).mp h1; linarith only [this]
    have hnr1 : (1 : ℝ) ≤ nr := by dsimp [nr]; exact_mod_cast (show 1 ≤ n by omega)
    nlinarith only [h2, hnr1, hε_pos, hn_pos]
  have hVpart_lb : ∀ i : Fin r, 9 / (10 * (r : ℝ)) * nr ≤ ((Vpart i).card : ℝ) := by
    intro i
    have hvar : ∑ j : Fin r, (((Vpart j).card : ℝ) - nr / (r : ℝ)) ^ 2 =
        (∑ j : Fin r, ((Vpart j).card : ℝ) ^ 2) - nr ^ 2 / (r : ℝ) := by
      have hsumR : ∑ j : Fin r, ((Vpart j).card : ℝ) = nr := by
        dsimp [nr]; exact_mod_cast hsum_V
      calc ∑ j : Fin r, (((Vpart j).card : ℝ) - nr / (r : ℝ)) ^ 2
          = ∑ j : Fin r, (((Vpart j).card : ℝ) ^ 2 - 2 * (nr / (r : ℝ)) * ((Vpart j).card : ℝ) +
              (nr / (r : ℝ)) ^ 2) := Finset.sum_congr rfl fun j _ => by ring
        _ = (∑ j : Fin r, ((Vpart j).card : ℝ) ^ 2) -
              2 * (nr / (r : ℝ)) * (∑ j : Fin r, ((Vpart j).card : ℝ)) +
              (r : ℝ) * (nr / (r : ℝ)) ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = (∑ j : Fin r, ((Vpart j).card : ℝ) ^ 2) - nr ^ 2 / (r : ℝ) := by
            rw [hsumR]; field_simp; ring
    have hsq_le : (((Vpart i).card : ℝ) - nr / (r : ℝ)) ^ 2 ≤
        (∑ j : Fin r, ((Vpart j).card : ℝ) ^ 2) - nr ^ 2 / (r : ℝ) := by
      rw [← hvar]
      exact Finset.single_le_sum (f := fun j : Fin r => (((Vpart j).card : ℝ) - nr / (r : ℝ)) ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    have hcross_lb : nr ^ 2 * (1 - 1 / (r : ℝ)) - 2 * ((r : ℝ) ^ 2 + 1) - 2 * ε * nr ^ 2 ≤
        (crossPairs.card : ℝ) := by
      have h1 : (edgeCross.card : ℝ) ≤ (crossPairs.card : ℝ) := by
        exact_mod_cast (show edgeCross.card ≤ crossPairs.card by omega)
      have h2 : 2 * (G.edgeFinset.card : ℝ) = (Ein : ℝ) + (edgeCross.card : ℝ) := by
        exact_mod_cast hedge_split
      linarith only [htur_lb, hgeR, hEin_le, h1, h2]
    have hsumsqR : (∑ j : Fin r, ((Vpart j).card : ℝ) ^ 2) + (crossPairs.card : ℝ) = nr ^ 2 := by
      dsimp [nr]; exact_mod_cast hsum_Vsq
    have hdiff_le : (((Vpart i).card : ℝ) - nr / (r : ℝ)) ^ 2 ≤ 3 * ε * nr ^ 2 := by
      have hident : nr ^ 2 - nr ^ 2 * (1 - 1 / (r : ℝ)) = nr ^ 2 / (r : ℝ) := by field_simp; ring
      linarith only [hsq_le, hcross_lb, hsumsqR, hslack_ε, hident]
    have h3eps : 3 * ε < 1 / (100 * (r : ℝ) ^ 2) := by
      have hr2_ge : (4 : ℝ) ≤ ((r + 2 : ℕ) : ℝ) := by exact_mod_cast (show 4 ≤ r + 2 by omega)
      have hγ_le : γ ≤ 1 / (400 * (r : ℝ)) := by
        dsimp [γ]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [hr_pos, hr2_ge]
      have hγ_sq : γ ^ 2 ≤ 1 / (160000 * (r : ℝ) ^ 2) := by
        have : (1 / (400 * (r : ℝ))) ^ 2 = 1 / (160000 * (r : ℝ) ^ 2) := by field_simp; ring
        rw [← this]; exact pow_le_pow_left₀ hγ_pos.le hγ_le 2
      have h1 : 3 * ε ≤ 3 / (160000000 * (r : ℝ) ^ 4) := by
        dsimp [ε]
        have : 3 * (γ ^ 2 / (1000 * (r : ℝ) ^ 2)) ≤
            3 * ((1 / (160000 * (r : ℝ) ^ 2)) / (1000 * (r : ℝ) ^ 2)) := by
          gcongr
        calc 3 * (γ ^ 2 / (1000 * (r : ℝ) ^ 2))
            ≤ 3 * ((1 / (160000 * (r : ℝ) ^ 2)) / (1000 * (r : ℝ) ^ 2)) := this
          _ = 3 / (160000000 * (r : ℝ) ^ 4) := by field_simp; ring
      have h2 : 3 / (160000000 * (r : ℝ) ^ 4) < 1 / (100 * (r : ℝ) ^ 2) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        have hr_ge : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
        have hr2_le : 4 * (r : ℝ) ^ 2 ≤ (r : ℝ) ^ 4 := by
          have hfac : (r : ℝ) ^ 4 - 4 * (r : ℝ) ^ 2 = (r : ℝ) ^ 2 * ((r : ℝ) - 2) * ((r : ℝ) + 2) := by ring
          have hnn : 0 ≤ (r : ℝ) ^ 2 * ((r : ℝ) - 2) * ((r : ℝ) + 2) :=
            mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith only [hr_ge])) (by linarith only [hr_ge])
          linarith only [hfac, hnn]
        nlinarith only [hr2_le, sq_pos_of_pos hr_pos]
      exact lt_of_le_of_lt h1 h2
    by_contra hlt
    push Not at hlt
    have hgap : nr / (r : ℝ) - ((Vpart i).card : ℝ) > nr / (10 * (r : ℝ)) := by
      have : nr / (r : ℝ) - 9 / (10 * (r : ℝ)) * nr = nr / (10 * (r : ℝ)) := by field_simp; ring
      linarith only [hlt, this]
    have hsq_gt : (nr / (10 * (r : ℝ))) ^ 2 < (((Vpart i).card : ℝ) - nr / (r : ℝ)) ^ 2 := by
      have hpos_gap : 0 < nr / (10 * (r : ℝ)) := by positivity
      nlinarith only [hgap, hpos_gap]
    have hsq_eq : (nr / (10 * (r : ℝ))) ^ 2 = 1 / (100 * (r : ℝ) ^ 2) * nr ^ 2 := by field_simp; ring
    rw [hsq_eq] at hsq_gt
    nlinarith only [hdiff_le, h3eps, hsq_gt, sq_pos_of_pos hn_pos]
  -- Step 5: Define bad vertices `B` and good vertices `S = univ \ B`.
  let mdeg : Fin n → ℕ := fun v => (Finset.univ.filter fun u => col u ≠ col v ∧ ¬ G.Adj v u).card
  let B : Finset (Fin n) := Finset.univ.filter fun v =>
    ∃ j : Fin r, j ≠ col v ∧ γ * nr ≤ (((Vpart j).filter fun u => ¬ G.Adj v u).card : ℝ)
  let S : Finset (Fin n) := Finset.univ \ B
  have hsum_mdeg : ∑ v : Fin n, mdeg v = missCross.card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ => ?_
    dsimp [mdeg]; rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp [ne_comm]
  have hmdeg_B : ∀ v ∈ B, γ * nr ≤ (mdeg v : ℝ) := by
    intro v hv
    rw [Finset.mem_filter] at hv
    obtain ⟨j, hji, hj⟩ := hv.2
    have hsub : (Vpart j).filter (fun u => ¬ G.Adj v u) ⊆
        Finset.univ.filter (fun u => col u ≠ col v ∧ ¬ G.Adj v u) := by
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Vpart] at hu ⊢
      exact ⟨hu.1.symm ▸ hji, hu.2⟩
    exact hj.trans (by exact_mod_cast Finset.card_le_card hsub)
  have hB_card : (B.card : ℝ) ≤ (2 * ε / γ) * nr := by
    have h1 : (B.card : ℝ) * (γ * nr) ≤ (missCross.card : ℝ) := by
      calc (B.card : ℝ) * (γ * nr)
          = ∑ _v ∈ B, γ * nr := by simp [mul_comm]
        _ ≤ ∑ v ∈ B, (mdeg v : ℝ) := Finset.sum_le_sum hmdeg_B
        _ ≤ ∑ v : Fin n, (mdeg v : ℝ) :=
            Finset.sum_le_univ_sum_of_nonneg fun v => Nat.cast_nonneg _
        _ = (missCross.card : ℝ) := by exact_mod_cast hsum_mdeg
    have h2 : (B.card : ℝ) * (γ * nr) ≤ 2 * ε * nr ^ 2 := h1.trans hM_le_R
    have hmul : (B.card : ℝ) * (γ * nr) ≤ ((2 * ε / γ) * nr) * (γ * nr) := by
      have : ((2 * ε / γ) * nr) * (γ * nr) = 2 * ε * nr ^ 2 := by field_simp
      rwa [this]
    exact le_of_mul_le_mul_right hmul (mul_pos hγ_pos hn_pos)
  have h2eg_le : 2 * ε / γ ≤ γ / 10 := by
    dsimp [ε]
    have hr_ge : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have h1 : 2 * (γ ^ 2 / (1000 * (r : ℝ) ^ 2)) / γ = γ / (500 * (r : ℝ) ^ 2) := by
      field_simp; ring
    rw [h1]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hr2 : (4 : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith only [hr_ge]
    nlinarith only [hγ_pos, hr2]
  have hB_tiny : (B.card : ℝ) ≤ 1 / (100 * (r : ℝ)) * nr := by
    have hγ_le : γ / 10 ≤ 1 / (100 * (r : ℝ)) := by
      dsimp [γ]
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have h1 : (1 : ℝ) ≤ ((r + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ r + 2 by omega)
      have h2 : 1 / (100 * (r : ℝ) * ((r + 2 : ℕ) : ℝ)) * (100 * (r : ℝ)) =
          1 / ((r + 2 : ℕ) : ℝ) := by field_simp
      rw [h2]
      have h3 : 1 / ((r + 2 : ℕ) : ℝ) ≤ 1 := (div_le_one hr2_pos).mpr h1
      linarith only [h3]
    calc (B.card : ℝ) ≤ (2 * ε / γ) * nr := hB_card
      _ ≤ (γ / 10) * nr := mul_le_mul_of_nonneg_right h2eg_le hn_pos.le
      _ ≤ 1 / (100 * (r : ℝ)) * nr := mul_le_mul_of_nonneg_right hγ_le hn_pos.le
  have hSV_lb : ∀ i : Fin r, 4 / (5 * (r : ℝ)) * nr ≤ ((S ∩ Vpart i).card : ℝ) := by
    intro i
    have h1 : (Vpart i).card ≤ (S ∩ Vpart i).card + B.card := by
      have hsub : Vpart i ⊆ (S ∩ Vpart i) ∪ B := by
        intro u hu
        by_cases hB : u ∈ B
        · exact Finset.mem_union_right _ hB
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hB⟩, hu⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h1R : ((Vpart i).card : ℝ) ≤ ((S ∩ Vpart i).card : ℝ) + (B.card : ℝ) := by exact_mod_cast h1
    have hVi := hVpart_lb i
    have h9 : 4 / (5 * (r : ℝ)) ≤ 9 / (10 * (r : ℝ)) - 1 / (100 * (r : ℝ)) := by
      have hid : 9 / (10 * (r : ℝ)) - 1 / (100 * (r : ℝ)) - 4 / (5 * (r : ℝ)) = 9 / (100 * (r : ℝ)) := by
        field_simp; ring
      have hpos9 : (0 : ℝ) < 9 / (100 * (r : ℝ)) := by positivity
      linarith only [hid, hpos9]
    have h9n : 4 / (5 * (r : ℝ)) * nr ≤ (9 / (10 * (r : ℝ)) - 1 / (100 * (r : ℝ))) * nr :=
      mul_le_mul_of_nonneg_right h9 hn_pos.le
    linarith only [h1R, hVi, hB_tiny, h9n]
  -- Integer miss bound `D := Nat.floor (γ * nr)` for vertices in `S`.
  set D : ℕ := Nat.floor (γ * nr)
  have hD_le : (D : ℝ) ≤ γ * nr := Nat.floor_le (by positivity)
  have hS_miss : ∀ u ∈ S, ∀ j : Fin r, j ≠ col u →
      ((Vpart j).filter fun w => ¬ G.Adj u w).card ≤ D := by
    intro u hu j hju
    have huB : u ∉ B := (Finset.mem_sdiff.mp hu).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and, not_le, B] at huB
    exact Nat.le_floor (huB j hju).le
  have hS_miss_sub : ∀ u ∈ S, ∀ j : Fin r, j ≠ col u → ∀ P : Finset (Fin n), P ⊆ Vpart j →
      (P.filter fun w => ¬ G.Adj u w).card ≤ D := by
    intro u hu j hju P hP
    exact (Finset.card_le_card (Finset.filter_subset_filter _ hP)).trans (hS_miss u hu j hju)
  have hD_mul_bound : ((r + 3 : ℕ) : ℝ) * (D : ℝ) ≤ 2 / (100 * (r : ℝ)) * nr := by
    have h1 : ((r + 3 : ℕ) : ℝ) * γ ≤ 2 / (100 * (r : ℝ)) := by
      dsimp [γ]
      have hr2' : ((r + 3 : ℕ) : ℝ) ≤ 2 * ((r + 2 : ℕ) : ℝ) := by
        exact_mod_cast (show r + 3 ≤ 2 * (r + 2) by omega)
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      have h100 : (0 : ℝ) < 100 * (r : ℝ) := by positivity
      nlinarith only [hr2', h100]
    calc ((r + 3 : ℕ) : ℝ) * (D : ℝ) ≤ ((r + 3 : ℕ) : ℝ) * (γ * nr) := by gcongr
      _ = ((r + 3 : ℕ) : ℝ) * γ * nr := by ring
      _ ≤ 2 / (100 * (r : ℝ)) * nr := mul_le_mul_of_nonneg_right h1 hn_pos.le
  -- Step 6: Claim 1
  have hS_indep : ∀ i : Fin r, ∀ x ∈ S ∩ Vpart i, ∀ y ∈ S ∩ Vpart i, ¬ G.Adj x y :=
    stiebitz_good_indep hr hn_big G col S D hFk hSV_lb hS_miss_sub hD_mul_bound
  -- Step 7: Claim 2
  have hB_deg : ∀ v ∈ B,
      (((Vpart (col v)).filter fun u => G.Adj v u).card : ℝ) ≤ (1 / 10) * (mdeg v : ℝ) :=
    stiebitz_bad_deg_le hr hn_big G col B D γ ε hFk hcol_min' hVpart_lb hmdeg_B
      hB_card h2eg_le hB_tiny hSV_lb hS_miss_sub hD_mul_bound
  -- Step 8: Sum over `B` to deduce `Ein = 0`, contradicting `¬ G.Colorable (r + 1)`!
  have hEin_le_sum : Ein ≤ 2 * ∑ v ∈ B, ((Vpart (col v)).filter fun u => G.Adj v u).card := by
    let Eset := Finset.univ.filter fun p : Fin n × Fin n => G.Adj p.1 p.2 ∧ col p.1 = col p.2
    have hcover : Eset ⊆ (Eset.filter fun p => p.1 ∈ B) ∪ (Eset.filter fun p => p.2 ∈ B) := by
      intro ⟨a, b⟩ hab
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Eset] at hab ⊢
      by_cases ha : a ∈ B
      · left; exact ⟨hab, ha⟩
      · by_cases hb : b ∈ B
        · right; exact ⟨hab, hb⟩
        · exfalso
          have haS : a ∈ S ∩ Vpart (col a) :=
            Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ a, rfl⟩⟩
          have hbS : b ∈ S ∩ Vpart (col a) :=
            Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ b, hab.2.symm⟩⟩
          exact hS_indep (col a) a haS b hbS hab.1
    have hc1 : (Eset.filter fun p => p.1 ∈ B).card =
        ∑ v ∈ B, ((Vpart (col v)).filter fun u => G.Adj v u).card := by
      have hfilt : Eset.filter (fun p => p.1 ∈ B) =
          Finset.univ.filter (fun p : Fin n × Fin n => p ∈ Eset ∧ p.1 ∈ B) := by
        ext p; simp
      rw [hfilt, Finset.card_filter, Fintype.sum_prod_type]
      have hzero : ∑ v : Fin n, (∑ u : Fin n, if (v, u) ∈ Eset ∧ v ∈ B then (1 : ℕ) else 0) =
          ∑ v ∈ B, (∑ u : Fin n, if (v, u) ∈ Eset ∧ v ∈ B then (1 : ℕ) else 0) := by
        symm; apply Finset.sum_subset (Finset.subset_univ B)
        intro v _ hv; exact Finset.sum_eq_zero fun u _ => by simp [hv]
      rw [hzero]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [← Finset.card_filter]
      congr 1; ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hv, and_true, Eset, Vpart]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h2.symm, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1.symm⟩⟩
    have hc2 : (Eset.filter fun p => p.2 ∈ B).card =
        ∑ v ∈ B, ((Vpart (col v)).filter fun u => G.Adj v u).card := by
      have hfilt : Eset.filter (fun p => p.2 ∈ B) =
          Finset.univ.filter (fun p : Fin n × Fin n => p ∈ Eset ∧ p.2 ∈ B) := by
        ext p; simp
      rw [hfilt, Finset.card_filter, Fintype.sum_prod_type_right]
      have hzero : ∑ v : Fin n, (∑ u : Fin n, if (u, v) ∈ Eset ∧ v ∈ B then (1 : ℕ) else 0) =
          ∑ v ∈ B, (∑ u : Fin n, if (u, v) ∈ Eset ∧ v ∈ B then (1 : ℕ) else 0) := by
        symm; apply Finset.sum_subset (Finset.subset_univ B)
        intro v _ hv; exact Finset.sum_eq_zero fun u _ => by simp [hv]
      rw [hzero]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [← Finset.card_filter]
      congr 1; ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hv, and_true, Eset, Vpart]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1.symm⟩, fun ⟨h1, h2⟩ => ⟨h2.symm, h1⟩⟩
    calc Ein = Eset.card := rfl
      _ ≤ (Eset.filter fun p => p.1 ∈ B).card + (Eset.filter fun p => p.2 ∈ B).card :=
          (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
      _ = 2 * ∑ v ∈ B, ((Vpart (col v)).filter fun u => G.Adj v u).card := by rw [hc1, hc2]; ring
  have hEin_zero : Ein = 0 := by
    have h1 : (Ein : ℝ) ≤ 2 * ∑ v ∈ B, (((Vpart (col v)).filter fun u => G.Adj v u).card : ℝ) := by
      exact_mod_cast hEin_le_sum
    have h2 : ∑ v ∈ B, (((Vpart (col v)).filter fun u => G.Adj v u).card : ℝ) ≤
        ∑ v ∈ B, (1 / 10) * (mdeg v : ℝ) := Finset.sum_le_sum hB_deg
    have h3 : ∑ v ∈ B, (1 / 10) * (mdeg v : ℝ) ≤ (1 / 10) * (missCross.card : ℝ) := by
      rw [← Finset.mul_sum]
      have hle : ∑ v ∈ B, (mdeg v : ℝ) ≤ ∑ v : Fin n, (mdeg v : ℝ) :=
        Finset.sum_le_univ_sum_of_nonneg fun v => Nat.cast_nonneg _
      have hsumR : ∑ v : Fin n, (mdeg v : ℝ) = (missCross.card : ℝ) := by exact_mod_cast hsum_mdeg
      linarith only [hle, hsumR]
    have h4 : (missCross.card : ℝ) ≤ (Ein : ℝ) := by exact_mod_cast hM_le_Ein
    have h0R : (Ein : ℝ) ≤ 0 := by linarith only [h1, h2, h3, h4]
    have h0 : Ein ≤ 0 := by exact_mod_cast h0R
    omega
  -- `Ein = 0` means `col : Fin n → Fin r` is a proper `r`-coloring of `G`!
  apply hcrit.not_colorable_pred (by omega)
  refine ⟨SimpleGraph.Coloring.mk (fun v => ⟨(col v).val, by have := (col v).isLt; omega⟩)
    fun {u v} huv => ?_⟩
  intro hEq
  have hcol_eq : col u = col v := Fin.ext (Fin.mk.inj hEq)
  have hmem : (u, v) ∈ Finset.univ.filter (fun p : Fin n × Fin n => G.Adj p.1 p.2 ∧ col p.1 = col p.2) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, hcol_eq⟩
  have hpos : 0 < Ein := Finset.card_pos.mpr ⟨(u, v), hmem⟩
  omega

private lemma erdos_917_stiebitz_upper_aux (k : ℕ) (hk : 4 ≤ k) :
    ∀ᶠ n : ℕ in atTop,
      f k n < SimpleGraph.extremalNumber n (SimpleGraph.completeGraph (Fin (k - 1))) := by
  obtain ⟨N, hN⟩ := stiebitz_core (k - 2) (by omega)
  rw [Filter.eventually_atTop]
  refine ⟨max N 2, fun n hn => ?_⟩
  have hex : SimpleGraph.extremalNumber n (SimpleGraph.completeGraph (Fin (k - 1))) =
      SimpleGraph.turanNumber n (k - 2) := by
    have : Nontrivial (Fin (k - 1)) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
    have h1 := SimpleGraph.extremalNumber_top (n := n) (α := Fin (k - 1))
    rw [Fintype.card_fin, show k - 1 - 1 = k - 2 by omega] at h1
    exact h1
  rw [hex]
  have hpos : 0 < SimpleGraph.turanNumber n (k - 2) := by
    have hadj : (SimpleGraph.turanGraph n (k - 2)).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
      simp only [SimpleGraph.turanGraph_adj, Nat.zero_mod]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    exact Finset.card_pos.mpr ⟨s(⟨0, by omega⟩, ⟨1, by omega⟩),
      SimpleGraph.mem_edgeFinset.mpr hadj⟩
  refine f_lt_of_forall_lt hpos fun G hG => ?_
  have hG' : IsKCritical G ((k - 2) + 2) := by rwa [show (k - 2) + 2 = k by omega]
  exact hN n (le_trans (le_max_left _ _) hn) G hG'


end Erdos917

@[expose] public section

namespace Erdos917

theorem erdos_917.parts.i :
    ∀ k : ℕ, 4 ≤ k → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ 2 ≤ (f k n : ℝ) :=
  erdos_917_parts_i_aux

theorem erdos_917.variants.lower_construction (k : ℕ) (hk : 6 ≤ k) :
    ∃ᶠ n : ℕ in atTop,
      1 / 2 * (1 - 1 / (((k / 3 : ℕ) : ℝ) + delta k)) * (n : ℝ) ^ 2 ≤ (f k n : ℝ) :=
  erdos_917_lower_construction_aux k hk

theorem erdos_917.variants.not_asymptotic (k : ℕ) (hk : 6 ≤ k) (h3 : ¬ 3 ∣ k) :
    ¬ (fun n : ℕ ↦ (f k n : ℝ)) ~[atTop] conjecturedValue k :=
  erdos_917_not_asymptotic_aux k hk h3

theorem erdos_917.parts.iii :
    ¬ ∀ k : ℕ, 6 ≤ k → (fun n : ℕ ↦ (f k n : ℝ)) ~[atTop] conjecturedValue k :=
  fun h => erdos_917.variants.not_asymptotic 7 (by norm_num) (by norm_num) (h 7 (by norm_num))

theorem erdos_917.variants.stiebitz_upper (k : ℕ) (hk : 4 ≤ k) :
    ∀ᶠ n : ℕ in atTop,
      f k n < SimpleGraph.extremalNumber n (SimpleGraph.completeGraph (Fin (k - 1))) :=
  erdos_917_stiebitz_upper_aux k hk

end Erdos917
