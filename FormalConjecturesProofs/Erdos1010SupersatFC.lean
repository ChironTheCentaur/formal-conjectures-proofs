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

open SimpleGraph

namespace Erdos1010

section SupersatHelpers

open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Splitting a finite set by a predicate partitions its cardinality. -/
private lemma card_filter_add_card_filter_not {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ hp hnp => hnp hp)]
  congr 1
  ext x
  simp only [Finset.mem_union, Finset.mem_filter]
  tauto

/-- Cauchy–Schwarz inequality for finite sums of natural numbers. -/
private lemma sq_sum_le_card_mul_sum_sq_nat {α : Type*} (s : Finset α) (f : α → ℕ) :
    (∑ i ∈ s, f i) ^ 2 ≤ s.card * ∑ i ∈ s, f i ^ 2 := by
  have hnonneg : (0 : ℤ) ≤ ∑ i ∈ s, ∑ j ∈ s, ((f i : ℤ) - (f j : ℤ)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : ∀ i ∈ s, ∑ j ∈ s, ((f i : ℤ) - (f j : ℤ)) ^ 2 =
      (s.card : ℤ) * (f i : ℤ) ^ 2 + (∑ j ∈ s, (f j : ℤ) ^ 2) -
        2 * (f i : ℤ) * (∑ j ∈ s, (f j : ℤ)) := by
    intro i _
    calc
      ∑ j ∈ s, ((f i : ℤ) - (f j : ℤ)) ^ 2
          = ∑ j ∈ s, ((f i : ℤ) ^ 2 + (f j : ℤ) ^ 2 - 2 * (f i : ℤ) * (f j : ℤ)) := by
            refine Finset.sum_congr rfl fun j _ => by ring
      _ = (∑ _j ∈ s, (f i : ℤ) ^ 2) + (∑ j ∈ s, (f j : ℤ) ^ 2) -
            ∑ j ∈ s, 2 * (f i : ℤ) * (f j : ℤ) := by
            rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      _ = (s.card : ℤ) * (f i : ℤ) ^ 2 + (∑ j ∈ s, (f j : ℤ) ^ 2) -
            2 * (f i : ℤ) * (∑ j ∈ s, (f j : ℤ)) := by
            rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  have hexp : ∑ i ∈ s, ∑ j ∈ s, ((f i : ℤ) - (f j : ℤ)) ^ 2 =
      2 * (s.card : ℤ) * (∑ i ∈ s, (f i : ℤ) ^ 2) - 2 * (∑ i ∈ s, (f i : ℤ)) ^ 2 := by
    calc
      ∑ i ∈ s, ∑ j ∈ s, ((f i : ℤ) - (f j : ℤ)) ^ 2
          = ∑ i ∈ s, ((s.card : ℤ) * (f i : ℤ) ^ 2 + (∑ j ∈ s, (f j : ℤ) ^ 2) -
              2 * (f i : ℤ) * (∑ j ∈ s, (f j : ℤ))) := Finset.sum_congr rfl h1
      _ = (∑ i ∈ s, (s.card : ℤ) * (f i : ℤ) ^ 2) +
            (∑ _i ∈ s, ∑ j ∈ s, (f j : ℤ) ^ 2) -
            ∑ i ∈ s, 2 * (f i : ℤ) * (∑ j ∈ s, (f j : ℤ)) := by
            rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      _ = (s.card : ℤ) * (∑ i ∈ s, (f i : ℤ) ^ 2) +
            (s.card : ℤ) * (∑ j ∈ s, (f j : ℤ) ^ 2) -
            2 * (∑ i ∈ s, (f i : ℤ)) * (∑ j ∈ s, (f j : ℤ)) := by
            rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
              ← Finset.sum_mul, ← Finset.mul_sum]
      _ = 2 * (s.card : ℤ) * (∑ i ∈ s, (f i : ℤ) ^ 2) -
            2 * (∑ i ∈ s, (f i : ℤ)) ^ 2 := by ring
  rw [← Nat.cast_le (α := ℤ)]
  push_cast
  linarith

/-- The vertices belonging to an unordered pair `e : Sym2 V`. -/
private noncomputable def edgeVerts (e : Sym2 V) : Finset V :=
  Finset.univ.filter (· ∈ e)

/-- The common neighbors of all endpoints of `e : Sym2 V`. -/
private noncomputable def commonNeighbors (G : SimpleGraph V) (e : Sym2 V) : Finset V :=
  Finset.univ.filter (fun w => ∀ u ∈ e, G.Adj u w)

/-- The edges of `G` with both endpoints in `S`. -/
private noncomputable def edgesIn (G : SimpleGraph V) (S : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e => ∀ u ∈ e, u ∈ S)

/-- The edges of `G` with one endpoint in `A` and one endpoint outside `A`. -/
private noncomputable def cutEdges (G : SimpleGraph V) (A : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e => (∃ u ∈ e, u ∈ A) ∧ (∃ v ∈ e, v ∉ A))

/-- The number of neighbors of `u` in `G` that lie in `S`. -/
private noncomputable def degIn (G : SimpleGraph V) (u : V) (S : Finset V) : ℕ :=
  (G.neighborFinset u ∩ S).card

private lemma mem_edgeVerts {e : Sym2 V} {u : V} : u ∈ edgeVerts e ↔ u ∈ e := by
  simp [edgeVerts]

private lemma edgeVerts_pair (x y : V) : edgeVerts (s(x, y) : Sym2 V) = {x, y} := by
  ext u
  simp [edgeVerts, Sym2.mem_iff]

private lemma edgeVerts_injective {e₁ e₂ : Sym2 V} (h : edgeVerts e₁ = edgeVerts e₂) :
    e₁ = e₂ := by
  induction e₁ using Sym2.ind with
  | _ a b =>
    induction e₂ using Sym2.ind with
    | _ c d =>
      have hmem : ∀ x : V, x ∈ (s(a, b) : Sym2 V) ↔ x ∈ (s(c, d) : Sym2 V) := fun x => by
        simpa [edgeVerts] using congrArg (x ∈ ·) h
      have ha : a = c ∨ a = d := by simpa [Sym2.mem_iff] using (hmem a).mp (by simp)
      have hb : b = c ∨ b = d := by simpa [Sym2.mem_iff] using (hmem b).mp (by simp)
      have hc : c = a ∨ c = b := by simpa [Sym2.mem_iff] using (hmem c).mpr (by simp)
      have hd : d = a ∨ d = b := by simpa [Sym2.mem_iff] using (hmem d).mpr (by simp)
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        rcases hc with hca | hcb <;> rcases hd with hda | hdb <;>
        subst_vars <;> first | rfl | exact Sym2.eq_swap

private lemma card_edgeVerts_of_mem_edgeFinset (G : SimpleGraph V) {e : Sym2 V}
    (he : e ∈ G.edgeFinset) : (edgeVerts e).card = 2 := by
  induction e using Sym2.ind with
  | _ x y =>
    rw [mem_edgeFinset] at he
    have hxy : x ≠ y := G.ne_of_adj he
    rw [edgeVerts_pair, Finset.card_pair hxy]

private lemma commonNeighbors_pair (G : SimpleGraph V) (x y : V) :
    commonNeighbors G s(x, y) = G.neighborFinset x ∩ G.neighborFinset y := by
  ext w
  simp [commonNeighbors, Sym2.mem_iff, mem_neighborFinset]

private lemma insert_edgeVerts_mem_cliqueFinset (G : SimpleGraph V) {e : Sym2 V}
    (he : e ∈ G.edgeFinset) {w : V} (hw : w ∈ commonNeighbors G e) :
    insert w (edgeVerts e) ∈ G.cliqueFinset 3 := by
  induction e using Sym2.ind with
  | _ x y =>
    rw [mem_edgeFinset] at he
    rw [commonNeighbors_pair, Finset.mem_inter, mem_neighborFinset, mem_neighborFinset] at hw
    have hxy : x ≠ y := G.ne_of_adj he
    have hwx : w ≠ x := (G.ne_of_adj hw.1).symm
    have hwy : w ≠ y := (G.ne_of_adj hw.2).symm
    rw [mem_cliqueFinset_iff, isNClique_iff, edgeVerts_pair]
    refine ⟨?_, ?_⟩
    · intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact (hab rfl).elim
      · exact hw.1.symm
      · exact hw.2.symm
      · exact hw.1
      · exact (hab rfl).elim
      · exact he
      · exact hw.2
      · exact he.symm
      · exact (hab rfl).elim
    · rw [Finset.card_insert_of_notMem, Finset.card_pair hxy]
      simp [hwx, hwy]

private lemma notMem_edgeVerts_of_mem_commonNeighbors (G : SimpleGraph V) {e : Sym2 V}
    {w : V} (hw : w ∈ commonNeighbors G e) : w ∉ edgeVerts e := by
  intro hmem
  rw [mem_edgeVerts] at hmem
  rw [commonNeighbors, Finset.mem_filter] at hw
  exact G.loopless.irrefl w (hw.2 w hmem)

private lemma degIn_eq_card_edgesIn_filter (G : SimpleGraph V) (S : Finset V) {u : V}
    (hu : u ∈ S) :
    degIn G u S = ((edgesIn G S).filter (u ∈ ·)).card := by
  unfold degIn
  refine Finset.card_bij (fun w _ => (s(u, w) : Sym2 V)) ?_ ?_ ?_
  · intro w hw
    rw [Finset.mem_inter, mem_neighborFinset] at hw
    rw [Finset.mem_filter, edgesIn, Finset.mem_filter, mem_edgeFinset]
    refine ⟨⟨hw.1, ?_⟩, by simp⟩
    intro z hz
    rw [Sym2.mem_iff] at hz
    rcases hz with rfl | rfl
    · exact hu
    · exact hw.2
  · intro w₁ _ w₂ _ hEq
    rcases Sym2.eq_iff.mp hEq with ⟨_, h⟩ | ⟨h1, h2⟩
    · exact h
    · exact h2.trans h1
  · intro e he
    rw [Finset.mem_filter, edgesIn, Finset.mem_filter, mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ x y =>
      rw [Sym2.mem_iff] at he
      rcases he.2 with rfl | rfl
      · refine ⟨y, ?_, rfl⟩
        rw [Finset.mem_inter, mem_neighborFinset]
        exact ⟨he.1.1, he.1.2 y (by simp)⟩
      · refine ⟨x, ?_, Sym2.eq_swap⟩
        rw [Finset.mem_inter, mem_neighborFinset]
        exact ⟨he.1.1.symm, he.1.2 x (by simp)⟩

/-- Double-counting vertices along edges inside `S`: for any weight function `f : V → ℕ`,
summing `f u` over the endpoints of edges in `S` equals summing `degIn G u S * f u`. -/
private lemma sum_edgesIn_eq (G : SimpleGraph V) (S : Finset V) (f : V → ℕ) :
    ∑ e ∈ edgesIn G S, ∑ u ∈ edgeVerts e, f u = ∑ u ∈ S, degIn G u S * f u := by
  calc
    ∑ e ∈ edgesIn G S, ∑ u ∈ edgeVerts e, f u
        = ∑ e ∈ edgesIn G S, ∑ u ∈ S, if u ∈ e then f u else 0 := by
          refine Finset.sum_congr rfl fun e he => ?_
          rw [edgesIn, Finset.mem_filter] at he
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext u
          simp only [edgeVerts, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => ⟨he.2 u h, h⟩, fun h => h.2⟩
    _ = ∑ u ∈ S, ∑ e ∈ edgesIn G S, if u ∈ e then f u else 0 := Finset.sum_comm
    _ = ∑ u ∈ S, ((edgesIn G S).filter (u ∈ ·)).card * f u := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    _ = ∑ u ∈ S, degIn G u S * f u := by
          refine Finset.sum_congr rfl fun u hu => by
            rw [degIn_eq_card_edgesIn_filter G S hu]

private lemma sum_degIn_eq_twice_edgesIn (G : SimpleGraph V) (S : Finset V) :
    ∑ u ∈ S, degIn G u S = 2 * (edgesIn G S).card := by
  have h := sum_edgesIn_eq G S (fun _ => 1)
  simp only [mul_one, Finset.sum_const, smul_eq_mul] at h
  have h2 : ∑ e ∈ edgesIn G S, (edgeVerts e).card = 2 * (edgesIn G S).card := by
    calc
      ∑ e ∈ edgesIn G S, (edgeVerts e).card
          = ∑ _e ∈ edgesIn G S, 2 := by
            refine Finset.sum_congr rfl fun e he => ?_
            rw [edgesIn, Finset.mem_filter] at he
            exact card_edgeVerts_of_mem_edgeFinset G he.1
      _ = (edgesIn G S).card * 2 := by simp
      _ = 2 * (edgesIn G S).card := mul_comm _ _
  omega

private lemma edgesIn_univ (G : SimpleGraph V) : edgesIn G Finset.univ = G.edgeFinset := by
  ext e
  simp [edgesIn]

private lemma degIn_univ (G : SimpleGraph V) (u : V) : degIn G u Finset.univ = G.degree u := by
  simp [degIn, card_neighborFinset_eq_degree]

/-- Summing common neighbors over all edges counts each triangle three times. -/
private lemma sum_commonNeighbors_eq_three_mul_triangles (G : SimpleGraph V) :
    ∑ e ∈ G.edgeFinset, (commonNeighbors G e).card = 3 * (G.cliqueFinset 3).card := by
  have hbij : ∀ e ∈ G.edgeFinset,
      (commonNeighbors G e).card =
        ((G.cliqueFinset 3).filter (fun C => ∀ u ∈ e, u ∈ C)).card := by
    intro e he
    refine Finset.card_bij (fun w _ => insert w (edgeVerts e)) ?_ ?_ ?_
    · intro w hw
      rw [Finset.mem_filter]
      refine ⟨insert_edgeVerts_mem_cliqueFinset G he hw, ?_⟩
      intro u hu
      exact Finset.mem_insert_of_mem (mem_edgeVerts.mpr hu)
    · intro w₁ hw₁ w₂ hw₂ hEq
      have h1 : w₁ ∉ edgeVerts e := notMem_edgeVerts_of_mem_commonNeighbors G hw₁
      have hmem : w₁ ∈ insert w₂ (edgeVerts e) := hEq ▸ Finset.mem_insert_self w₁ _
      exact (Finset.mem_insert.mp hmem).resolve_right h1
    · intro C hC
      rw [Finset.mem_filter, mem_cliqueFinset_iff, isNClique_iff] at hC
      have hsub : edgeVerts e ⊆ C := fun u hu => hC.2 u (mem_edgeVerts.mp hu)
      have hcard_sdiff : (C \ edgeVerts e).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hC.1.2,
          card_edgeVerts_of_mem_edgeFinset G he]
      obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hcard_sdiff
      have hw_mem : w ∈ C \ edgeVerts e := hw_eq ▸ Finset.mem_singleton_self w
      rw [Finset.mem_sdiff, mem_edgeVerts] at hw_mem
      refine ⟨w, ?_, ?_⟩
      · rw [commonNeighbors, Finset.mem_filter]
        refine ⟨Finset.mem_univ w, fun u hu => ?_⟩
        have hne : u ≠ w := fun h => hw_mem.2 (h ▸ hu)
        exact hC.1.1 (hC.2 u hu) hw_mem.1 hne
      · ext z
        simp only [Finset.mem_insert]
        constructor
        · rintro (rfl | hz)
          · exact hw_mem.1
          · exact hsub hz
        · intro hz
          by_cases hze : z ∈ edgeVerts e
          · exact Or.inr hze
          · left
            have : z ∈ C \ edgeVerts e := Finset.mem_sdiff.mpr ⟨hz, hze⟩
            rw [hw_eq, Finset.mem_singleton] at this
            exact this
  have htri : ∀ C ∈ G.cliqueFinset 3,
      (G.edgeFinset.filter (fun e => ∀ u ∈ e, u ∈ C)).card = 3 := by
    intro C hC
    rw [mem_cliqueFinset_iff, isNClique_iff] at hC
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hC.2
    have hab_adj : G.Adj a b := hC.1 (by simp) (by simp) hab
    have hac_adj : G.Adj a c := hC.1 (by simp) (by simp) hac
    have hbc_adj : G.Adj b c := hC.1 (by simp) (by simp) hbc
    have hset : G.edgeFinset.filter (fun e => ∀ u ∈ e, u ∈ ({a, b, c} : Finset V)) =
        {s(a, b), s(a, c), s(b, c)} := by
      ext e
      induction e using Sym2.ind with
      | _ x y =>
        simp only [Finset.mem_filter, mem_edgeFinset, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hadj, hsub⟩
          have hxy : x ≠ y := G.ne_of_adj hadj
          have hx : x = a ∨ x = b ∨ x = c := by simpa using hsub x (by simp)
          have hy : y = a ∨ y = b ∨ y = c := by simpa using hsub y (by simp)
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
          · exact (hxy rfl).elim
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl Sym2.eq_swap
          · exact (hxy rfl).elim
          · exact Or.inr (Or.inr rfl)
          · exact Or.inr (Or.inl Sym2.eq_swap)
          · exact Or.inr (Or.inr Sym2.eq_swap)
          · exact (hxy rfl).elim
        · rintro (h | h | h)
          · rw [h]
            refine ⟨hab_adj, fun u hu => ?_⟩
            rw [Sym2.mem_iff] at hu
            rcases hu with rfl | rfl <;> simp
          · rw [h]
            refine ⟨hac_adj, fun u hu => ?_⟩
            rw [Sym2.mem_iff] at hu
            rcases hu with rfl | rfl <;> simp
          · rw [h]
            refine ⟨hbc_adj, fun u hu => ?_⟩
            rw [Sym2.mem_iff] at hu
            rcases hu with rfl | rfl <;> simp
    rw [hset]
    have h1 : (s(a, b) : Sym2 V) ≠ s(a, c) := by
      intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨h, _⟩
      · exact hbc h
      · exact hac h
    have h2 : (s(a, b) : Sym2 V) ≠ s(b, c) := by
      intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h, _⟩ | ⟨h, _⟩
      · exact hab h
      · exact hac h
    have h3 : (s(a, c) : Sym2 V) ≠ s(b, c) := by
      intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h, _⟩ | ⟨_, h⟩
      · exact hab h
      · exact hbc h.symm
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [h3]
    · simp [h1, h2]
  calc
    ∑ e ∈ G.edgeFinset, (commonNeighbors G e).card
        = ∑ e ∈ G.edgeFinset, ((G.cliqueFinset 3).filter (fun C => ∀ u ∈ e, u ∈ C)).card :=
          Finset.sum_congr rfl hbij
    _ = ∑ e ∈ G.edgeFinset, ∑ C ∈ G.cliqueFinset 3, if (∀ u ∈ e, u ∈ C) then 1 else 0 := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.card_filter]
    _ = ∑ C ∈ G.cliqueFinset 3, ∑ e ∈ G.edgeFinset, if (∀ u ∈ e, u ∈ C) then 1 else 0 :=
          Finset.sum_comm
    _ = ∑ C ∈ G.cliqueFinset 3, (G.edgeFinset.filter (fun e => ∀ u ∈ e, u ∈ C)).card := by
          refine Finset.sum_congr rfl fun C _ => by rw [Finset.card_filter]
    _ = ∑ _C ∈ G.cliqueFinset 3, 3 := Finset.sum_congr rfl htri
    _ = 3 * (G.cliqueFinset 3).card := by simp [mul_comm]

/-- Moon–Moser inequality: `4 e² ≤ n (e n + 3 k₃)`. -/
private lemma moon_moser (G : SimpleGraph V) :
    4 * G.edgeFinset.card ^ 2 ≤
      Fintype.card V * (G.edgeFinset.card * Fintype.card V + 3 * (G.cliqueFinset 3).card) := by
  have hsum_sq : ∑ v : V, G.degree v ^ 2 =
      ∑ e ∈ G.edgeFinset, ∑ u ∈ edgeVerts e, G.degree u := by
    have h := sum_edgesIn_eq G Finset.univ (fun v => G.degree v)
    rw [edgesIn_univ] at h
    rw [h]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [degIn_univ, sq]
  have hedge_le : ∀ e ∈ G.edgeFinset,
      ∑ u ∈ edgeVerts e, G.degree u ≤ Fintype.card V + (commonNeighbors G e).card := by
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      rw [mem_edgeFinset] at he
      have hxy : x ≠ y := G.ne_of_adj he
      rw [edgeVerts_pair, Finset.sum_pair hxy, commonNeighbors_pair,
        ← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
      have hunion := Finset.card_union_add_card_inter (G.neighborFinset x) (G.neighborFinset y)
      have hle : (G.neighborFinset x ∪ G.neighborFinset y).card ≤ Fintype.card V :=
        Finset.card_le_univ _
      omega
  have hsq_bound : ∑ v : V, G.degree v ^ 2 ≤
      G.edgeFinset.card * Fintype.card V + 3 * (G.cliqueFinset 3).card := by
    calc
      ∑ v : V, G.degree v ^ 2
          = ∑ e ∈ G.edgeFinset, ∑ u ∈ edgeVerts e, G.degree u := hsum_sq
      _ ≤ ∑ e ∈ G.edgeFinset, (Fintype.card V + (commonNeighbors G e).card) :=
            Finset.sum_le_sum hedge_le
      _ = ∑ _e ∈ G.edgeFinset, Fintype.card V +
            ∑ e ∈ G.edgeFinset, (commonNeighbors G e).card := Finset.sum_add_distrib
      _ = G.edgeFinset.card * Fintype.card V + 3 * (G.cliqueFinset 3).card := by
            rw [Finset.sum_const, smul_eq_mul, sum_commonNeighbors_eq_three_mul_triangles]
  have hcs : (∑ v : V, G.degree v) ^ 2 ≤ Fintype.card V * ∑ v : V, G.degree v ^ 2 := by
    simpa [Finset.card_univ] using
      sq_sum_le_card_mul_sum_sq_nat (Finset.univ : Finset V) (fun v => G.degree v)
  have hhand : ∑ v : V, G.degree v = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
  calc
    4 * G.edgeFinset.card ^ 2 = (2 * G.edgeFinset.card) ^ 2 := by ring
    _ = (∑ v : V, G.degree v) ^ 2 := by rw [hhand]
    _ ≤ Fintype.card V * ∑ v : V, G.degree v ^ 2 := hcs
    _ ≤ Fintype.card V * (G.edgeFinset.card * Fintype.card V + 3 * (G.cliqueFinset 3).card) :=
          Nat.mul_le_mul_left _ hsq_bound

/-- Deleting a vertex `v` removes `G.degree v` edges, does not increase the triangle count,
and satisfies the Moon–Moser inequality on the remaining `|V| - 1` vertices. -/
private lemma moon_moser_deleteVertex (G : SimpleGraph V) (v : V) :
    ∃ e' k' : ℕ,
      e' + G.degree v = G.edgeFinset.card ∧
      k' ≤ (G.cliqueFinset 3).card ∧
      4 * e' ^ 2 ≤ (Fintype.card V - 1) * (e' * (Fintype.card V - 1) + 3 * k') := by
  let H := G.induce {u : V | u ≠ v}
  refine ⟨H.edgeFinset.card, (H.cliqueFinset 3).card, ?_, ?_, ?_⟩
  · have hpart : G.edgeFinset.card =
        (G.edgeFinset.filter (v ∉ ·)).card + (G.edgeFinset.filter (v ∈ ·)).card := by
      have h := card_filter_add_card_filter_not G.edgeFinset (v ∈ ·)
      omega
    have hinc : (G.edgeFinset.filter (v ∈ ·)).card = G.degree v := by
      rw [← degIn_univ, ← edgesIn_univ]
      exact (degIn_eq_card_edgesIn_filter G Finset.univ (Finset.mem_univ v)).symm
    have hbij : H.edgeFinset.card = (G.edgeFinset.filter (v ∉ ·)).card := by
      refine Finset.card_bij (fun e _ => e.map Subtype.val) ?_ ?_ ?_
      · intro e he
        induction e using Sym2.ind with
        | _ x y =>
          rw [mem_edgeFinset] at he
          rw [Finset.mem_filter, mem_edgeFinset]
          refine ⟨he, ?_⟩
          intro hv
          rcases Sym2.mem_map.mp hv with ⟨z, _, hz⟩
          exact z.property hz
      · intro e₁ _ e₂ _ hEq
        exact Sym2.map.injective Subtype.val_injective hEq
      · intro e he
        rw [Finset.mem_filter, mem_edgeFinset] at he
        induction e using Sym2.ind with
        | _ x y =>
          have hx : x ≠ v := fun h => he.2 (by simp [h])
          have hy : y ≠ v := fun h => he.2 (by simp [h])
          refine ⟨s(⟨x, hx⟩, ⟨y, hy⟩), ?_, rfl⟩
          rw [mem_edgeFinset]
          exact he.1
    omega
  · refine Finset.card_le_card_of_injOn (fun C => C.map ⟨Subtype.val, Subtype.val_injective⟩) ?_ ?_
    · intro C hC
      rw [Finset.mem_coe, mem_cliqueFinset_iff, isNClique_iff] at hC ⊢
      refine ⟨?_, ?_⟩
      · intro a ha b hb hab
        rw [Finset.mem_coe, Finset.mem_map] at ha hb
        obtain ⟨a', ha', rfl⟩ := ha
        obtain ⟨b', hb', rfl⟩ := hb
        exact hC.1 ha' hb' (fun h => hab (congrArg Subtype.val h))
      · rw [Finset.card_map, hC.2]
    · intro C₁ _ C₂ _ hEq
      exact Finset.map_injective ⟨Subtype.val, Subtype.val_injective⟩ hEq
  · have hcardV' : Fintype.card ↑{u : V | u ≠ v} = Fintype.card V - 1 := by
      have h1 : Fintype.card ↑{u : V | u ≠ v} = Fintype.card {u : V // ¬ (u = v)} :=
        Fintype.card_congr (Equiv.subtypeEquivRight fun _ => Iff.rfl)
      rw [h1, Fintype.card_subtype_compl]
      simp
    have hmm := moon_moser H
    rw [hcardV'] at hmm
    exact hmm

/-- Summing edges inside vertex neighborhoods counts each triangle three times. -/
private lemma sum_edgesIn_neighborFinset (G : SimpleGraph V) :
    ∑ v : V, (edgesIn G (G.neighborFinset v)).card = 3 * (G.cliqueFinset 3).card := by
  have hbij : ∀ v : V,
      (edgesIn G (G.neighborFinset v)).card = ((G.cliqueFinset 3).filter (v ∈ ·)).card := by
    intro v
    refine Finset.card_bij (fun e _ => insert v (edgeVerts e)) ?_ ?_ ?_
    · intro e he
      rw [edgesIn, Finset.mem_filter] at he
      have hv_cn : v ∈ commonNeighbors G e := by
        rw [commonNeighbors, Finset.mem_filter]
        refine ⟨Finset.mem_univ v, fun u hu => ?_⟩
        exact (mem_neighborFinset G v u).mp (he.2 u hu) |>.symm
      rw [Finset.mem_filter]
      exact ⟨insert_edgeVerts_mem_cliqueFinset G he.1 hv_cn, Finset.mem_insert_self v _⟩
    · intro e₁ he₁ e₂ he₂ hEq
      rw [edgesIn, Finset.mem_filter] at he₁ he₂
      have hv₁ : v ∉ edgeVerts e₁ := by
        intro hv
        have := (mem_neighborFinset G v v).mp (he₁.2 v (mem_edgeVerts.mp hv))
        exact G.loopless.irrefl v this
      have hv₂ : v ∉ edgeVerts e₂ := by
        intro hv
        have := (mem_neighborFinset G v v).mp (he₂.2 v (mem_edgeVerts.mp hv))
        exact G.loopless.irrefl v this
      have hverts : edgeVerts e₁ = edgeVerts e₂ := by
        have := congrArg (·.erase v) hEq
        rwa [Finset.erase_insert hv₁, Finset.erase_insert hv₂] at this
      exact edgeVerts_injective hverts
    · intro C hC
      rw [Finset.mem_filter, mem_cliqueFinset_iff, isNClique_iff] at hC
      have hcard : (C.erase v).card = 2 := by
        rw [Finset.card_erase_of_mem hC.2, hC.1.2]
      obtain ⟨x, y, hxy, herase⟩ := Finset.card_eq_two.mp hcard
      have hxE : x ∈ C.erase v := by rw [herase]; simp
      have hyE : y ∈ C.erase v := by rw [herase]; simp
      have hxC : x ∈ C := Finset.mem_of_mem_erase hxE
      have hyC : y ∈ C := Finset.mem_of_mem_erase hyE
      have hxv : x ≠ v := (Finset.mem_erase.mp hxE).1
      have hyv : y ≠ v := (Finset.mem_erase.mp hyE).1
      refine ⟨s(x, y), ?_, ?_⟩
      · rw [edgesIn, Finset.mem_filter, mem_edgeFinset]
        refine ⟨hC.1.1 hxC hyC hxy, fun u hu => ?_⟩
        rw [Sym2.mem_iff] at hu
        rw [mem_neighborFinset]
        rcases hu with rfl | rfl
        · exact hC.1.1 hC.2 hxC hxv.symm
        · exact hC.1.1 hC.2 hyC hyv.symm
      · rw [edgeVerts_pair, ← herase, Finset.insert_erase hC.2]
  calc
    ∑ v : V, (edgesIn G (G.neighborFinset v)).card
        = ∑ v : V, ((G.cliqueFinset 3).filter (v ∈ ·)).card :=
          Finset.sum_congr rfl fun v _ => hbij v
    _ = ∑ v : V, ∑ C ∈ G.cliqueFinset 3, if v ∈ C then 1 else 0 := by
          refine Finset.sum_congr rfl fun v _ => by rw [Finset.card_filter]
    _ = ∑ C ∈ G.cliqueFinset 3, ∑ v : V, if v ∈ C then 1 else 0 := Finset.sum_comm
    _ = ∑ C ∈ G.cliqueFinset 3, C.card := by
          refine Finset.sum_congr rfl fun C _ => by
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
            congr 1; ext v; simp
    _ = ∑ _C ∈ G.cliqueFinset 3, 3 := by
          refine Finset.sum_congr rfl fun C hC => (mem_cliqueFinset_iff.mp hC).card_eq
    _ = 3 * (G.cliqueFinset 3).card := by simp [mul_comm]

private lemma cutEdges_compl (G : SimpleGraph V) (A : Finset V) :
    cutEdges G (Finset.univ \ A) = cutEdges G A := by
  ext e
  simp only [cutEdges, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
  tauto

/-- Partitioning `G.edgeFinset` into edges inside `A`, inside `univ \ A`, and crossing the cut. -/
private lemma card_edges_partition (G : SimpleGraph V) (A : Finset V) :
    (edgesIn G A).card + (edgesIn G (Finset.univ \ A)).card + (cutEdges G A).card =
      G.edgeFinset.card := by
  set B := Finset.univ \ A
  have hd1 : Disjoint (edgesIn G A) (edgesIn G B) := by
    rw [Finset.disjoint_left]
    intro e heA heB
    induction e using Sym2.ind with
    | _ x y =>
      rw [edgesIn, Finset.mem_filter] at heA heB
      have hxA : x ∈ A := heA.2 x (by simp)
      have hxB : x ∈ B := heB.2 x (by simp)
      simp [B] at hxB
      exact hxB hxA
  have hd2 : Disjoint (edgesIn G A ∪ edgesIn G B) (cutEdges G A) := by
    rw [Finset.disjoint_left]
    intro e heAB heCut
    rw [cutEdges, Finset.mem_filter] at heCut
    rw [Finset.mem_union] at heAB
    rcases heAB with heA | heB
    · rw [edgesIn, Finset.mem_filter] at heA
      obtain ⟨v, hv, hvA⟩ := heCut.2.2
      exact hvA (heA.2 v hv)
    · rw [edgesIn, Finset.mem_filter] at heB
      obtain ⟨u, hu, huA⟩ := heCut.2.1
      have := heB.2 u hu
      simp [B] at this
      exact this huA
  have hunion : (edgesIn G A ∪ edgesIn G B) ∪ cutEdges G A = G.edgeFinset := by
    ext e
    constructor
    · intro he
      rw [Finset.mem_union, Finset.mem_union] at he
      rcases he with (he | he) | he
      · exact (Finset.mem_filter.mp he).1
      · exact (Finset.mem_filter.mp he).1
      · exact (Finset.mem_filter.mp he).1
    · intro he
      induction e using Sym2.ind with
      | _ x y =>
        rw [Finset.mem_union, Finset.mem_union]
        by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
        · left; left
          rw [edgesIn, Finset.mem_filter]
          refine ⟨he, fun u hu => ?_⟩
          rw [Sym2.mem_iff] at hu; rcases hu with rfl | rfl <;> assumption
        · right
          rw [cutEdges, Finset.mem_filter]
          exact ⟨he, ⟨x, by simp, hx⟩, ⟨y, by simp, hy⟩⟩
        · right
          rw [cutEdges, Finset.mem_filter]
          exact ⟨he, ⟨y, by simp, hy⟩, ⟨x, by simp, hx⟩⟩
        · left; right
          rw [edgesIn, Finset.mem_filter]
          refine ⟨he, fun u hu => ?_⟩
          rw [Sym2.mem_iff] at hu; rcases hu with rfl | rfl <;> simp [B, hx, hy]
  rw [← hunion, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]

/-- The cut edges between `A` and `univ \ A` biject with adjacent pairs in `A ×ˢ (univ \ A)`. -/
private lemma card_cutEdges_eq_card_adj_prod (G : SimpleGraph V) (A : Finset V) :
    (cutEdges G A).card =
      ((A ×ˢ (Finset.univ \ A)).filter (fun p => G.Adj p.1 p.2)).card := by
  symm
  refine Finset.card_bij (fun p _ => (s(p.1, p.2) : Sym2 V)) ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff] at hp
    rw [cutEdges, Finset.mem_filter, mem_edgeFinset]
    exact ⟨hp.2, ⟨p.1, by simp, hp.1.1⟩, ⟨p.2, by simp, hp.1.2.2⟩⟩
  · intro p₁ hp₁ p₂ hp₂ hEq
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff] at hp₁ hp₂
    rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exact (hp₁.1.2.2 (h2 ▸ hp₂.1.1)).elim
  · intro e he
    rw [cutEdges, Finset.mem_filter, mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ x y =>
      obtain ⟨⟨u, hu, huA⟩, ⟨w, hw, hwA⟩⟩ := he.2
      rw [Sym2.mem_iff] at hu hw
      rcases hu with hux | huy <;> rcases hw with hwx | hwy
      · exact (hwA (hwx ▸ hux.symm ▸ huA)).elim
      · refine ⟨(x, y), ?_, rfl⟩
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff]
        exact ⟨⟨hux ▸ huA, Finset.mem_univ y, hwy ▸ hwA⟩, he.1⟩
      · refine ⟨(y, x), ?_, Sym2.eq_swap⟩
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff]
        exact ⟨⟨huy ▸ huA, Finset.mem_univ x, hwx ▸ hwA⟩, he.1.symm⟩
      · exact (hwA (hwy ▸ huy.symm ▸ huA)).elim

private lemma card_cutEdges_eq_sum_degIn (G : SimpleGraph V) (A : Finset V) :
    (cutEdges G A).card = ∑ u ∈ A, degIn G u (Finset.univ \ A) := by
  rw [card_cutEdges_eq_card_adj_prod]
  calc
    ((A ×ˢ (Finset.univ \ A)).filter (fun p => G.Adj p.1 p.2)).card
        = ∑ p ∈ A ×ˢ (Finset.univ \ A), if G.Adj p.1 p.2 then 1 else 0 := Finset.card_filter _ _
    _ = ∑ u ∈ A, ∑ w ∈ Finset.univ \ A, if G.Adj u w then 1 else 0 := Finset.sum_product _ _ _
    _ = ∑ u ∈ A, degIn G u (Finset.univ \ A) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.card_filter]
          unfold degIn
          congr 1
          ext w
          simp [mem_neighborFinset, and_comm]

private lemma card_cutEdges_le_mul (G : SimpleGraph V) (A : Finset V) :
    (cutEdges G A).card ≤ A.card * (Finset.univ \ A).card := by
  rw [card_cutEdges_eq_card_adj_prod]
  calc
    ((A ×ˢ (Finset.univ \ A)).filter (fun p => G.Adj p.1 p.2)).card
        ≤ (A ×ˢ (Finset.univ \ A)).card := Finset.card_filter_le _ _
    _ = A.card * (Finset.univ \ A).card := Finset.card_product _ _

private lemma sum_missing_eq (G : SimpleGraph V) (A : Finset V) :
    ∑ u ∈ A, ((Finset.univ \ A).card - degIn G u (Finset.univ \ A)) =
      A.card * (Finset.univ \ A).card - (cutEdges G A).card := by
  set B := Finset.univ \ A
  have hle : ∀ u ∈ A, degIn G u B ≤ B.card := fun u _ =>
    Finset.card_le_card Finset.inter_subset_right
  have hadd :
      ∑ u ∈ A, (B.card - degIn G u B) + ∑ u ∈ A, degIn G u B = ∑ _u ∈ A, B.card := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u hu => Nat.sub_add_cancel (hle u hu)
  rw [Finset.sum_const, smul_eq_mul, ← card_cutEdges_eq_sum_degIn] at hadd
  omega

private lemma degree_eq_degIn_add_degIn_compl (G : SimpleGraph V) (A : Finset V) (u : V) :
    G.degree u = degIn G u A + degIn G u (Finset.univ \ A) := by
  unfold degIn
  rw [← card_neighborFinset_eq_degree]
  have hd : Disjoint (G.neighborFinset u ∩ A) (G.neighborFinset u ∩ (Finset.univ \ A)) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [Finset.mem_inter, Finset.mem_sdiff] at hw1 hw2
    exact hw2.2.2 hw1.2
  rw [← Finset.card_union_of_disjoint hd]
  congr 1
  ext w
  simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]
  tauto

private lemma sum_degree_over_subset (G : SimpleGraph V) (B : Finset V) :
    ∑ u ∈ B, G.degree u = 2 * (edgesIn G B).card + (cutEdges G (Finset.univ \ B)).card := by
  calc
    ∑ u ∈ B, G.degree u
        = ∑ u ∈ B, (degIn G u B + degIn G u (Finset.univ \ B)) :=
          Finset.sum_congr rfl fun u _ => degree_eq_degIn_add_degIn_compl G B u
    _ = ∑ u ∈ B, degIn G u B + ∑ u ∈ B, degIn G u (Finset.univ \ B) := Finset.sum_add_distrib
    _ = 2 * (edgesIn G B).card + (cutEdges G B).card := by
          rw [sum_degIn_eq_twice_edgesIn, card_cutEdges_eq_sum_degIn]
    _ = 2 * (edgesIn G B).card + (cutEdges G (Finset.univ \ B)).card := by
          rw [cutEdges_compl]

/-- In a maximum cut `(A, univ \ A)`, every vertex `u ∈ A` has at least as many neighbors
across the cut as inside `A`. -/
private lemma maxCut_degIn_le (G : SimpleGraph V) {A : Finset V}
    (hmax : ∀ S : Finset V, (cutEdges G S).card ≤ (cutEdges G A).card)
    {u : V} (hu : u ∈ A) :
    degIn G u A ≤ degIn G u (Finset.univ \ A) := by
  set A' := A.erase u
  have hnot : (cutEdges G A).filter (u ∉ ·) = (cutEdges G A').filter (u ∉ ·) := by
    ext e
    simp only [Finset.mem_filter, cutEdges]
    constructor
    · rintro ⟨⟨he, ⟨x, hx, hxA⟩, ⟨y, hy, hyA⟩⟩, hu_not⟩
      have hxu : x ≠ u := fun h => hu_not (h ▸ hx)
      refine ⟨⟨he, ⟨x, hx, Finset.mem_erase.mpr ⟨hxu, hxA⟩⟩, ⟨y, hy, ?_⟩⟩, hu_not⟩
      intro hy'
      exact hyA (Finset.mem_of_mem_erase hy')
    · rintro ⟨⟨he, ⟨x, hx, hxA'⟩, ⟨y, hy, hyA'⟩⟩, hu_not⟩
      have hyu : y ≠ u := fun h => hu_not (h ▸ hy)
      refine ⟨⟨he, ⟨x, hx, Finset.mem_of_mem_erase hxA'⟩, ⟨y, hy, ?_⟩⟩, hu_not⟩
      intro hyA
      exact hyA' (Finset.mem_erase.mpr ⟨hyu, hyA⟩)
  have hinA : ((cutEdges G A).filter (u ∈ ·)).card = degIn G u (Finset.univ \ A) := by
    unfold degIn
    symm
    refine Finset.card_bij (fun w _ => (s(u, w) : Sym2 V)) ?_ ?_ ?_
    · intro w hw
      rw [Finset.mem_inter, mem_neighborFinset, Finset.mem_sdiff] at hw
      rw [Finset.mem_filter, cutEdges, Finset.mem_filter, mem_edgeFinset]
      exact ⟨⟨hw.1, ⟨u, by simp, hu⟩, ⟨w, by simp, hw.2.2⟩⟩, by simp⟩
    · intro w₁ _ w₂ _ hEq
      rcases Sym2.eq_iff.mp hEq with ⟨_, h⟩ | ⟨h1, h2⟩
      · exact h
      · exact h2.trans h1
    · intro e he
      rw [Finset.mem_filter, cutEdges, Finset.mem_filter, mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ x y =>
        rw [Sym2.mem_iff] at he
        rcases he.2 with rfl | rfl
        · refine ⟨y, ?_, rfl⟩
          obtain ⟨w, hw, hwA⟩ := he.1.2.2
          rw [Sym2.mem_iff] at hw
          have hyA : y ∉ A := by
            rcases hw with rfl | rfl
            · exact (hwA hu).elim
            · exact hwA
          rw [Finset.mem_inter, mem_neighborFinset, Finset.mem_sdiff]
          exact ⟨he.1.1, Finset.mem_univ y, hyA⟩
        · refine ⟨x, ?_, Sym2.eq_swap⟩
          obtain ⟨w, hw, hwA⟩ := he.1.2.2
          rw [Sym2.mem_iff] at hw
          have hxA : x ∉ A := by
            rcases hw with rfl | rfl
            · exact hwA
            · exact (hwA hu).elim
          rw [Finset.mem_inter, mem_neighborFinset, Finset.mem_sdiff]
          exact ⟨he.1.1.symm, Finset.mem_univ x, hxA⟩
  have hinA' : ((cutEdges G A').filter (u ∈ ·)).card = degIn G u A := by
    unfold degIn
    symm
    refine Finset.card_bij (fun w _ => (s(u, w) : Sym2 V)) ?_ ?_ ?_
    · intro w hw
      rw [Finset.mem_inter, mem_neighborFinset] at hw
      have hwu : w ≠ u := (G.ne_of_adj hw.1).symm
      rw [Finset.mem_filter, cutEdges, Finset.mem_filter, mem_edgeFinset]
      exact ⟨⟨hw.1, ⟨w, by simp, Finset.mem_erase.mpr ⟨hwu, hw.2⟩⟩,
        ⟨u, by simp, Finset.notMem_erase u A⟩⟩, by simp⟩
    · intro w₁ _ w₂ _ hEq
      rcases Sym2.eq_iff.mp hEq with ⟨_, h⟩ | ⟨h1, h2⟩
      · exact h
      · exact h2.trans h1
    · intro e he
      rw [Finset.mem_filter, cutEdges, Finset.mem_filter, mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ x y =>
        rw [Sym2.mem_iff] at he
        rcases he.2 with rfl | rfl
        · refine ⟨y, ?_, rfl⟩
          obtain ⟨w, hw, hwA'⟩ := he.1.2.1
          rw [Sym2.mem_iff] at hw
          have hyA : y ∈ A := by
            rcases hw with rfl | rfl
            · exact (Finset.notMem_erase _ A hwA').elim
            · exact Finset.mem_of_mem_erase hwA'
          rw [Finset.mem_inter, mem_neighborFinset]
          exact ⟨he.1.1, hyA⟩
        · refine ⟨x, ?_, Sym2.eq_swap⟩
          obtain ⟨w, hw, hwA'⟩ := he.1.2.1
          rw [Sym2.mem_iff] at hw
          have hxA : x ∈ A := by
            rcases hw with rfl | rfl
            · exact Finset.mem_of_mem_erase hwA'
            · exact (Finset.notMem_erase _ A hwA').elim
          rw [Finset.mem_inter, mem_neighborFinset]
          exact ⟨he.1.1.symm, hxA⟩
  have hp1 := card_filter_add_card_filter_not (cutEdges G A) (u ∈ ·)
  have hp2 := card_filter_add_card_filter_not (cutEdges G A') (u ∈ ·)
  have hle := hmax A'
  rw [hinA] at hp1
  rw [hinA', ← hnot] at hp2
  omega

/-- Triangles through a vertex `u ∈ A` using one neighbor in `A` and one neighbor in `univ \ A`. -/
private lemma degIn_mul_le_triangles_add_missing (G : SimpleGraph V) (A : Finset V) {u : V}
    (hu : u ∈ A) :
    degIn G u A * degIn G u (Finset.univ \ A) ≤
      (G.cliqueFinset 3).card + (A.card * (Finset.univ \ A).card - (cutEdges G A).card) := by
  set B := Finset.univ \ A
  set X := G.neighborFinset u ∩ A
  set Y := G.neighborFinset u ∩ B
  have hsplit : X.card * Y.card =
      ((X ×ˢ Y).filter (fun p => G.Adj p.1 p.2)).card +
        ((X ×ˢ Y).filter (fun p => ¬ G.Adj p.1 p.2)).card := by
    rw [← Finset.card_product]
    exact (card_filter_add_card_filter_not (X ×ˢ Y) (fun p => G.Adj p.1 p.2)).symm
  have hadj_le : ((X ×ˢ Y).filter (fun p => G.Adj p.1 p.2)).card ≤ (G.cliqueFinset 3).card := by
    refine Finset.card_le_card_of_injOn (fun p => ({u, p.1, p.2} : Finset V)) ?_ ?_
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
      have h1 : G.Adj u p.1 := (mem_neighborFinset G u p.1).mp (Finset.mem_inter.mp hp.1.1).1
      have h2 : G.Adj u p.2 := (mem_neighborFinset G u p.2).mp (Finset.mem_inter.mp hp.1.2).1
      have h12 : G.Adj p.1 p.2 := hp.2
      have hne1 : u ≠ p.1 := G.ne_of_adj h1
      have hne2 : u ≠ p.2 := G.ne_of_adj h2
      have hne12 : p.1 ≠ p.2 := G.ne_of_adj h12
      rw [Finset.mem_coe, mem_cliqueFinset_iff, isNClique_iff]
      refine ⟨?_, ?_⟩
      · intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
        · exact (hab rfl).elim
        · exact h1
        · exact h2
        · exact h1.symm
        · exact (hab rfl).elim
        · exact h12
        · exact h2.symm
        · exact h12.symm
        · exact (hab rfl).elim
      · rw [Finset.card_insert_of_notMem, Finset.card_pair hne12]
        simp [hne1, hne2]
    · intro p₁ hp₁ p₂ hp₂ hEq
      dsimp only at hEq
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
      have hp1A : p₁.1 ∈ A := (Finset.mem_inter.mp hp₁.1.1).2
      have hp1B : p₁.2 ∉ A := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hp₁.1.2).2).2
      have hp2A : p₂.1 ∈ A := (Finset.mem_inter.mp hp₂.1.1).2
      have hp2B : p₂.2 ∉ A := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hp₂.1.2).2).2
      have hne1 : u ≠ p₁.1 :=
        G.ne_of_adj ((mem_neighborFinset G u p₁.1).mp (Finset.mem_inter.mp hp₁.1.1).1)
      have hsnd : p₁.2 = p₂.2 := by
        have hmem : p₁.2 ∈ ({u, p₂.1, p₂.2} : Finset V) := by
          rw [← hEq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h
        · exact (hp1B (h ▸ hu)).elim
        · exact (hp1B (h ▸ hp2A)).elim
        · exact h
      have hfst : p₁.1 = p₂.1 := by
        have hmem : p₁.1 ∈ ({u, p₂.1, p₂.2} : Finset V) := by
          rw [← hEq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h
        · exact (hne1 h.symm).elim
        · exact h
        · exact (hp2B (h ▸ hp1A)).elim
      exact Prod.ext hfst hsnd
  have hnonadj_le : ((X ×ˢ Y).filter (fun p => ¬ G.Adj p.1 p.2)).card ≤
      A.card * B.card - (cutEdges G A).card := by
    have hsub : (X ×ˢ Y).filter (fun p => ¬ G.Adj p.1 p.2) ⊆
        (A ×ˢ B).filter (fun p => ¬ G.Adj p.1 p.2) := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨(Finset.mem_inter.mp hp.1.1).2, (Finset.mem_inter.mp hp.1.2).2⟩, hp.2⟩
    have htot := card_filter_add_card_filter_not (A ×ˢ B) (fun p => G.Adj p.1 p.2)
    rw [Finset.card_product, ← card_cutEdges_eq_card_adj_prod G A] at htot
    have hle := Finset.card_le_card hsub
    omega
  unfold degIn
  change X.card * Y.card ≤ _
  omega

/-- Counting triangles that have two vertices on one side of `(A, univ \ A)` and one on the
other side. -/
private lemma cut_triangles_bound (G : SimpleGraph V) (A : Finset V) :
    (edgesIn G A).card * (Finset.univ \ A).card + (edgesIn G (Finset.univ \ A)).card * A.card ≤
      (G.cliqueFinset 3).card +
        (∑ u ∈ A, degIn G u A * ((Finset.univ \ A).card - degIn G u (Finset.univ \ A))) +
        (∑ x ∈ Finset.univ \ A,
          degIn G x (Finset.univ \ A) * (A.card - degIn G x A)) := by
  set B := Finset.univ \ A
  have hside : ∀ (S T : Finset V), Disjoint S T →
      (edgesIn G S).card * T.card ≤
        (∑ e ∈ edgesIn G S, (commonNeighbors G e ∩ T).card) +
          ∑ u ∈ S, degIn G u S * (T.card - degIn G u T) := by
    intro S T _
    have hedge : ∀ e ∈ edgesIn G S,
        T.card ≤ (commonNeighbors G e ∩ T).card +
          ∑ u ∈ edgeVerts e, (T.card - degIn G u T) := by
      intro e he
      rw [edgesIn, Finset.mem_filter, mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ x y =>
        have hxy : x ≠ y := G.ne_of_adj he.1
        rw [edgeVerts_pair, Finset.sum_pair hxy, commonNeighbors_pair]
        have hinter : (G.neighborFinset x ∩ G.neighborFinset y) ∩ T =
            (G.neighborFinset x ∩ T) ∩ (G.neighborFinset y ∩ T) := by
          ext w; simp [and_left_comm, and_comm]
        rw [hinter]
        have hunion := Finset.card_union_add_card_inter
          (G.neighborFinset x ∩ T) (G.neighborFinset y ∩ T)
        have hsubT : (G.neighborFinset x ∩ T) ∪ (G.neighborFinset y ∩ T) ⊆ T :=
          Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
        have hleT := Finset.card_le_card hsubT
        have hdx : degIn G x T ≤ T.card := Finset.card_le_card Finset.inter_subset_right
        have hdy : degIn G y T ≤ T.card := Finset.card_le_card Finset.inter_subset_right
        unfold degIn at hdx hdy ⊢
        omega
    calc
      (edgesIn G S).card * T.card = ∑ _e ∈ edgesIn G S, T.card := by simp
      _ ≤ ∑ e ∈ edgesIn G S,
            ((commonNeighbors G e ∩ T).card + ∑ u ∈ edgeVerts e, (T.card - degIn G u T)) :=
          Finset.sum_le_sum hedge
      _ = (∑ e ∈ edgesIn G S, (commonNeighbors G e ∩ T).card) +
            ∑ e ∈ edgesIn G S, ∑ u ∈ edgeVerts e, (T.card - degIn G u T) := Finset.sum_add_distrib
      _ = (∑ e ∈ edgesIn G S, (commonNeighbors G e ∩ T).card) +
            ∑ u ∈ S, degIn G u S * (T.card - degIn G u T) := by
          rw [sum_edgesIn_eq]
  have h1 := hside A B disjoint_sdiff_self_right
  have h2 := hside B A disjoint_sdiff_self_left
  have htri_AB : ∑ e ∈ edgesIn G A, (commonNeighbors G e ∩ B).card ≤
      ((G.cliqueFinset 3).filter (fun C => (C ∩ A).card = 2)).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_le_card_of_injOn (fun p => insert p.2 (edgeVerts p.1)) ?_ ?_
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_sigma] at hp
      have heA := Finset.mem_filter.mp hp.1
      have hw := Finset.mem_inter.mp hp.2
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨insert_edgeVerts_mem_cliqueFinset G heA.1 hw.1, ?_⟩
      have hcap : insert p.2 (edgeVerts p.1) ∩ A = edgeVerts p.1 := by
        ext z
        simp only [Finset.mem_inter, Finset.mem_insert, mem_edgeVerts]
        constructor
        · rintro ⟨rfl | hz, hzA⟩
          · exact ((Finset.mem_sdiff.mp hw.2).2 hzA).elim
          · exact hz
        · intro hz
          exact ⟨Or.inr hz, heA.2 z hz⟩
      rw [hcap, card_edgeVerts_of_mem_edgeFinset G heA.1]
    · intro p₁ hp₁ p₂ hp₂ hEq
      dsimp only at hEq
      rw [Finset.mem_coe, Finset.mem_sigma] at hp₁ hp₂
      have he₁ := Finset.mem_filter.mp hp₁.1
      have he₂ := Finset.mem_filter.mp hp₂.1
      have hw₁ := Finset.mem_inter.mp hp₁.2
      have hw₂ := Finset.mem_inter.mp hp₂.2
      have hcap₁ : insert p₁.2 (edgeVerts p₁.1) ∩ A = edgeVerts p₁.1 := by
        ext z; simp only [Finset.mem_inter, Finset.mem_insert, mem_edgeVerts]
        exact ⟨fun ⟨h, hzA⟩ => h.resolve_left (fun hz => (Finset.mem_sdiff.mp hw₁.2).2 (hz ▸ hzA)),
          fun hz => ⟨Or.inr hz, he₁.2 z hz⟩⟩
      have hcap₂ : insert p₂.2 (edgeVerts p₂.1) ∩ A = edgeVerts p₂.1 := by
        ext z; simp only [Finset.mem_inter, Finset.mem_insert, mem_edgeVerts]
        exact ⟨fun ⟨h, hzA⟩ => h.resolve_left (fun hz => (Finset.mem_sdiff.mp hw₂.2).2 (hz ▸ hzA)),
          fun hz => ⟨Or.inr hz, he₂.2 z hz⟩⟩
      have hfst : p₁.1 = p₂.1 := edgeVerts_injective (by rw [← hcap₁, ← hcap₂, hEq])
      have hsnd : p₁.2 = p₂.2 := by
        have hmem : p₁.2 ∈ insert p₂.2 (edgeVerts p₂.1) := by
          rw [← hEq]; exact Finset.mem_insert_self p₁.2 _
        refine (Finset.mem_insert.mp hmem).resolve_right ?_
        intro hmem'
        exact (Finset.mem_sdiff.mp hw₁.2).2 (he₂.2 p₁.2 (mem_edgeVerts.mp hmem'))
      exact Sigma.ext hfst (heq_of_eq hsnd)
  have htri_BA : ∑ e ∈ edgesIn G B, (commonNeighbors G e ∩ A).card ≤
      ((G.cliqueFinset 3).filter (fun C => (C ∩ A).card = 1)).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_le_card_of_injOn (fun p => insert p.2 (edgeVerts p.1)) ?_ ?_
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_sigma] at hp
      have heB := Finset.mem_filter.mp hp.1
      have hw := Finset.mem_inter.mp hp.2
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨insert_edgeVerts_mem_cliqueFinset G heB.1 hw.1, ?_⟩
      have hcap : insert p.2 (edgeVerts p.1) ∩ A = {p.2} := by
        ext z
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, mem_edgeVerts]
        constructor
        · rintro ⟨rfl | hz, hzA⟩
          · rfl
          · exact ((Finset.mem_sdiff.mp (heB.2 z hz)).2 hzA).elim
        · rintro rfl
          exact ⟨Or.inl rfl, hw.2⟩
      rw [hcap, Finset.card_singleton]
    · intro p₁ hp₁ p₂ hp₂ hEq
      dsimp only at hEq
      rw [Finset.mem_coe, Finset.mem_sigma] at hp₁ hp₂
      have he₁ := Finset.mem_filter.mp hp₁.1
      have he₂ := Finset.mem_filter.mp hp₂.1
      have hw₁ := Finset.mem_inter.mp hp₁.2
      have hw₂ := Finset.mem_inter.mp hp₂.2
      have hcap₁ : insert p₁.2 (edgeVerts p₁.1) ∩ B = edgeVerts p₁.1 := by
        ext z; simp only [Finset.mem_inter, Finset.mem_insert, mem_edgeVerts]
        exact ⟨fun ⟨h, hzB⟩ => h.resolve_left (fun hz => (Finset.mem_sdiff.mp hzB).2 (hz ▸ hw₁.2)),
          fun hz => ⟨Or.inr hz, he₁.2 z hz⟩⟩
      have hcap₂ : insert p₂.2 (edgeVerts p₂.1) ∩ B = edgeVerts p₂.1 := by
        ext z; simp only [Finset.mem_inter, Finset.mem_insert, mem_edgeVerts]
        exact ⟨fun ⟨h, hzB⟩ => h.resolve_left (fun hz => (Finset.mem_sdiff.mp hzB).2 (hz ▸ hw₂.2)),
          fun hz => ⟨Or.inr hz, he₂.2 z hz⟩⟩
      have hfst : p₁.1 = p₂.1 := edgeVerts_injective (by rw [← hcap₁, ← hcap₂, hEq])
      have hsnd : p₁.2 = p₂.2 := by
        have hmem : p₁.2 ∈ insert p₂.2 (edgeVerts p₂.1) := by
          rw [← hEq]; exact Finset.mem_insert_self p₁.2 _
        refine (Finset.mem_insert.mp hmem).resolve_right ?_
        intro hmem'
        exact (Finset.mem_sdiff.mp (he₂.2 p₁.2 (mem_edgeVerts.mp hmem'))).2 hw₁.2
      exact Sigma.ext hfst (heq_of_eq hsnd)
  have hdisj : Disjoint ((G.cliqueFinset 3).filter (fun C => (C ∩ A).card = 2))
      ((G.cliqueFinset 3).filter (fun C => (C ∩ A).card = 1)) := by
    rw [Finset.disjoint_left]
    intro C hC1 hC2
    rw [Finset.mem_filter] at hC1 hC2
    omega
  have htri_sum :
      ((G.cliqueFinset 3).filter (fun C => (C ∩ A).card = 2)).card +
        ((G.cliqueFinset 3).filter (fun C => (C ∩ A).card = 1)).card ≤
      (G.cliqueFinset 3).card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  omega

/-- Elementary integer-division identities used in the supersaturation calculation. -/
private lemma sq_div_four_succ (m : ℕ) : (m + 1) ^ 2 / 4 = m ^ 2 / 4 + (m + 1) / 2 := by
  have hmod : m % 2 = 0 ∨ m % 2 = 1 := by omega
  rcases hmod with h | h
  · obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k := ⟨m / 2, by omega⟩
    have h1 : (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 := by ring
    have h2 : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
    omega
  · obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k + 1 := ⟨m / 2, by omega⟩
    have h1 : (2 * k + 1 + 1) ^ 2 = 4 * (k ^ 2 + 2 * k + 1) := by ring
    have h2 : (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 := by ring
    omega

private lemma sq_le_four_mul_sq_div_four_add_one (m : ℕ) : m ^ 2 ≤ 4 * (m ^ 2 / 4) + 1 := by
  have hmod : m % 2 = 0 ∨ m % 2 = 1 := by omega
  rcases hmod with h | h
  · obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k := ⟨m / 2, by omega⟩
    have h1 : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
    omega
  · obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k + 1 := ⟨m / 2, by omega⟩
    have h1 : (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 := by ring
    omega

/-- Pure-arithmetic contradiction for Step 1 (low-degree vertex + Moon–Moser). -/
private lemma arith_step1 (n t d e' k' T : ℕ)
    (ht_pos : 1 ≤ t) (hn_large : 1001 ≤ n) (hT : T < t * (n / 2))
    (hdv : d + t + 1 ≤ n / 2) (hE : e' + d = n ^ 2 / 4 + t) (hk' : k' ≤ T)
    (hmm : 4 * e' ^ 2 ≤ (n - 1) * (e' * (n - 1) + 3 * k')) : False := by
  set m := n - 1
  change 4 * e' ^ 2 ≤ m * (e' * m + 3 * k') at hmm
  have hn_eq : n = m + 1 := by omega
  have hsq_step : n ^ 2 / 4 = m ^ 2 / 4 + n / 2 := by
    rw [hn_eq]; exact sq_div_four_succ m
  have he'_lb : m ^ 2 / 4 + 2 * t + 1 ≤ e' := by omega
  have hm2 : m ^ 2 ≤ 4 * (m ^ 2 / 4) + 1 := sq_le_four_mul_sq_div_four_add_one m
  have h4e'_lb : m ^ 2 + 8 * t + 3 ≤ 4 * e' := by omega
  have hstep1 : e' * (8 * t + 3) ≤ 3 * m * k' := by nlinarith
  have hstep2 : m ^ 2 * (8 * t + 3) ≤ 12 * m * k' := by nlinarith
  have hm_pos : 0 < m := by omega
  have hstep3 : m * (8 * t + 3) ≤ 12 * k' := by nlinarith
  have h12k : 12 * k' < 6 * t * (m + 1) := by
    have h1 : k' < t * (n / 2) := lt_of_le_of_lt hk' hT
    have h2 : 2 * (n / 2) ≤ m + 1 := by omega
    nlinarith
  nlinarith

/-- Pure-arithmetic lower bound for Step 2 (cut around a vertex with few neighborhood edges). -/
private lemma arith_cut0 (n t q e0 : ℕ)
    (ht_pos : 1 ≤ t) (htn : 1000 * t < n) (hn_large : 1001 ≤ n)
    (hq : q = n / 2 - t) (hq2 : q * q ≤ 3 * t + e0) :
    n ^ 2 ≤ 4 * e0 + 7 * t * n := by
  have h2q : n ≤ 2 * q + 2 * t + 1 ∧ 2 * q + 2 * t ≤ n := by omega
  have hsq_q : n ^ 2 ≤ 4 * (q * q) + 4 * t * n + 2 * n := by nlinarith
  have htail : 12 * t + 4 * t * n + 2 * n ≤ 7 * t * n := by nlinarith
  nlinarith

/-- Pure-arithmetic consequences of the max-cut lower bound (Step 3). -/
private lemma arith_balance (n t a b eAB m p r : ℕ)
    (htn : 1000 * t < n) (hab : a + b = n) (hm : eAB + m = a * b)
    (heAB_lb : n ^ 2 ≤ 4 * eAB + 7 * t * n)
    (hp : p = min a b) (hr : r = max a b - min a b) :
    4000 * m < 7 * n ^ 2 ∧ 9 * n < 20 * p ∧ 4 * (a * b) + r ^ 2 = n ^ 2 ∧ 2 * p + r = n := by
  have hn_pos : 0 < n := by omega
  have h2pr : 2 * p + r = n := by omega
  have h4ab_r2 : 4 * (a * b) + r ^ 2 = n ^ 2 := by
    rcases le_total a b with hle | hle
    · have hp' : p = a := by rw [hp, min_eq_left hle]
      have hr' : r = b - a := by rw [hr, max_eq_right hle, min_eq_left hle]
      have hbr : b = a + r := by omega
      rw [hbr, ← hab, hbr]; ring
    · have hp' : p = b := by rw [hp, min_eq_right hle]
      have hr' : r = a - b := by rw [hr, max_eq_left hle, min_eq_right hle]
      have har : a = b + r := by omega
      rw [har, ← hab, har]; ring
  have h4m_ub : 4 * m ≤ 7 * t * n := by omega
  have h4000m : 4000 * m < 7 * n ^ 2 := by nlinarith
  have hr2_ub : r ^ 2 ≤ 7 * t * n := by omega
  have h10r : 10 * r < n := by
    by_contra h
    push Not at h
    have h1 : n ^ 2 ≤ 100 * r ^ 2 := by nlinarith
    have h2 : 1000 * r ^ 2 < 7 * n ^ 2 := by nlinarith
    nlinarith
  have h20p : 9 * n < 20 * p := by omega
  exact ⟨h4000m, h20p, h4ab_r2, h2pr⟩

/-- Pure-arithmetic contradiction for Step 4, Case 1 (large internal degree). -/
private lemma arith_case1 (n t T m d1 d2 : ℕ)
    (htn : 1000 * t < n) (hn_large : 1001 ≤ n) (hT : T < t * (n / 2))
    (hm : 4000 * m < 7 * n ^ 2) (hd1 : n ≤ 8 * d1) (hloc : d1 ≤ d2)
    (htri : d1 * d2 ≤ T + m) : False := by
  have h64 : n ^ 2 ≤ 64 * (T + m) := by nlinarith
  have h2n : 2 * (n / 2) ≤ n := by omega
  have hT_ub : 64000 * T < 32 * n ^ 2 := by nlinarith
  have hm_ub : 64000 * m < 112 * n ^ 2 := by nlinarith
  nlinarith

/-- Pure-arithmetic contradiction for Step 4, Case 2 (all internal degrees small). -/
private lemma arith_case2 (n t T a b eA eB eAB m p r : ℕ)
    (htn : 1000 * t < n) (hT : T < t * (n / 2))
    (hedge : eA + eB + eAB = n ^ 2 / 4 + t) (hm : eAB + m = a * b)
    (hp : p = min a b) (h4ab : 4 * (a * b) + r ^ 2 = n ^ 2) (h2pr : 2 * p + r = n)
    (h20p : 9 * n < 20 * p) (h8 : 8 * (eA * b + eB * a) ≤ 8 * T + 2 * n * m) : False := by
  have hab_le_q : a * b ≤ n ^ 2 / 4 := by omega
  set d := n ^ 2 / 4 - a * b
  have hd_eq : a * b + d = n ^ 2 / 4 := Nat.add_sub_of_le hab_le_q
  have hs_eq : eA + eB = t + m + d := by omega
  have hpa : p ≤ a := by rw [hp]; exact min_le_left a b
  have hpb : p ≤ b := by rw [hp]; exact min_le_right a b
  have hsp_le : (t + m + d) * p ≤ eA * b + eB * a := by
    rw [← hs_eq, add_mul]
    exact add_le_add (Nat.mul_le_mul_left eA hpb) (Nat.mul_le_mul_left eB hpa)
  have h2n_le_8p : 2 * n ≤ 8 * p := by omega
  have h2nm_le : 2 * n * m ≤ 8 * p * m := by
    simpa [mul_assoc] using Nat.mul_le_mul_right m h2n_le_8p
  have htdp_le_T : (t + d) * p ≤ T := by
    have hexp : 8 * ((t + m + d) * p) = 8 * ((t + d) * p) + 8 * p * m := by ring
    omega
  by_cases hr1 : r ≤ 1
  · have hp_eq : p = n / 2 := by omega
    have h1 : t * (n / 2) ≤ (t + d) * p := by
      rw [hp_eq]; exact Nat.mul_le_mul_right _ (Nat.le_add_right t d)
    omega
  · have hr2 : 2 ≤ r := by omega
    have hn2 : n ^ 2 ≤ 4 * (n ^ 2 / 4) + 1 := sq_le_four_mul_sq_div_four_add_one n
    have hr2_le : r ^ 2 ≤ 4 * d + 1 := by omega
    have hr_le_2d : r ≤ 2 * d := by
      by_cases hr_eq2 : r = 2
      · subst hr_eq2; omega
      · have hr3 : 3 ≤ r := by omega
        have h3r : 3 * r ≤ r ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right r hr3
        omega
    have hgap : n / 2 - p ≤ d := by omega
    have ht_le_p : t ≤ p := by omega
    have hp_le_half : p ≤ n / 2 := by omega
    have hdecomp : t * (n / 2) = t * p + t * (n / 2 - p) := by
      rw [← Nat.mul_add, Nat.add_sub_of_le hp_le_half]
    have hmul : t * (n / 2 - p) ≤ d * p := by
      rw [mul_comm d p]
      exact Nat.mul_le_mul ht_le_p hgap
    have hfinal : t * (n / 2) ≤ (t + d) * p := by
      rw [hdecomp, add_mul]
      omega
    omega

end SupersatHelpers

-- Erdős (1962) triangle supersaturation theorem.
open scoped Classical in
theorem erdos_1010.variants.erdos : ∃ c : ℝ, 0 < c ∧ ∀ n t : ℕ, t < c * n →
    ∀ G : SimpleGraph (Fin n), G.edgeFinset.card = n ^ 2 / 4 + t →
      t * (n / 2) ≤ (G.cliqueFinset 3).card := by
  refine ⟨(1 : ℝ) / 1000, by norm_num, ?_⟩
  intro n t ht_real G hE
  by_cases ht0 : t = 0
  · simp [ht0]
  have ht_pos : 1 ≤ t := Nat.pos_of_ne_zero ht0
  have htn : 1000 * t < n := by
    have h1 : (1000 * t : ℝ) < (n : ℝ) := by linarith
    exact_mod_cast h1
  have hn_large : 1001 ≤ n := by omega
  by_contra hT_not
  push Not at hT_not
  -- Step 1: Minimum degree bound via Moon–Moser after deleting a low-degree vertex.
  have hmin_deg : ∀ v : Fin n, n / 2 ≤ G.degree v + t := by
    intro v
    by_contra hlow
    have hdv : G.degree v + t + 1 ≤ n / 2 := by omega
    obtain ⟨e', k', hH_edges, hH_tri, hmm⟩ := moon_moser_deleteVertex G v
    rw [Fintype.card_fin] at hmm
    rw [hE] at hH_edges
    exact arith_step1 n t (G.degree v) e' k' (G.cliqueFinset 3).card
      ht_pos hn_large hT_not hdv hH_edges hH_tri hmm
  -- Step 2: Find a vertex `v₀` with `2 * e(N(v₀)) < 3 * t`, giving a large bipartite cut.
  have hv0_ex : ∃ v₀ : Fin n, 2 * (edgesIn G (G.neighborFinset v₀)).card < 3 * t := by
    by_contra hall
    push Not at hall
    have hsum_lb : 3 * t * n ≤ 2 * ∑ v : Fin n, (edgesIn G (G.neighborFinset v)).card := by
      rw [Finset.mul_sum]
      calc
        3 * t * n = ∑ _v : Fin n, 3 * t := by simp [mul_comm]
        _ ≤ ∑ v : Fin n, 2 * (edgesIn G (G.neighborFinset v)).card :=
            Finset.sum_le_sum fun v _ => hall v
    rw [sum_edgesIn_neighborFinset] at hsum_lb
    have h1 : 6 * (G.cliqueFinset 3).card < 6 * (t * (n / 2)) := by omega
    have h2 : 6 * (t * (n / 2)) = 3 * t * (2 * (n / 2)) := by ring
    have h3 : 3 * t * (2 * (n / 2)) ≤ 3 * t * n := Nat.mul_le_mul_left _ (by omega)
    omega
  obtain ⟨v₀, hv₀⟩ := hv0_ex
  set B₀ := G.neighborFinset v₀
  set A₀ := Finset.univ \ B₀
  have hcut0_lb : n ^ 2 ≤ 4 * (cutEdges G A₀).card + 7 * t * n := by
    have hdeg_sum : ∑ u ∈ B₀, G.degree u = 2 * (edgesIn G B₀).card + (cutEdges G A₀).card :=
      sum_degree_over_subset G B₀
    have hB0_card : B₀.card = G.degree v₀ := card_neighborFinset_eq_degree G v₀
    set q := n / 2 - t with hq_def
    have hq_le : ∀ u : Fin n, q ≤ G.degree u := fun u => by
      have := hmin_deg u; omega
    have hsum_lb : q * q ≤ ∑ u ∈ B₀, G.degree u := by
      calc
        q * q ≤ B₀.card * q := Nat.mul_le_mul_right q (hB0_card ▸ hq_le v₀)
        _ = ∑ _u ∈ B₀, q := by simp
        _ ≤ ∑ u ∈ B₀, G.degree u := Finset.sum_le_sum fun u _ => hq_le u
    have hq2_le : q * q ≤ 3 * t + (cutEdges G A₀).card := by omega
    exact arith_cut0 n t q (cutEdges G A₀).card ht_pos htn hn_large hq_def hq2_le
  -- Step 3: Take a maximum cut `(A, B)` of `G`.
  obtain ⟨A, _, hA_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Finset (Fin n)))
    (fun S => (cutEdges G S).card) Finset.univ_nonempty
  have hmax : ∀ S : Finset (Fin n), (cutEdges G S).card ≤ (cutEdges G A).card := fun S =>
    hA_max S (Finset.mem_univ S)
  set B := Finset.univ \ A
  have hB_max : ∀ S : Finset (Fin n), (cutEdges G S).card ≤ (cutEdges G B).card := fun S => by
    change (cutEdges G S).card ≤ (cutEdges G (Finset.univ \ A)).card
    rw [cutEdges_compl]
    exact hmax S
  have hab_sum : A.card + B.card = n := by
    have h : B.card = n - A.card := by
      simp only [B, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have ha_le : A.card ≤ n := by simpa using Finset.card_le_univ A
    omega
  have hedge_sum : (edgesIn G A).card + (edgesIn G B).card + (cutEdges G A).card = n ^ 2 / 4 + t := by
    rw [← hE]; exact card_edges_partition G A
  have heAB_le_ab : (cutEdges G A).card ≤ A.card * B.card := card_cutEdges_le_mul G A
  set m := A.card * B.card - (cutEdges G A).card
  have hm_eq : (cutEdges G A).card + m = A.card * B.card := Nat.add_sub_of_le heAB_le_ab
  have heAB_lb : n ^ 2 ≤ 4 * (cutEdges G A).card + 7 * t * n := by
    have h := hmax A₀
    omega
  set p := min A.card B.card with hp_def
  set r := max A.card B.card - min A.card B.card with hr_def
  obtain ⟨h4000m, h20p, h4ab_r2, h2pr⟩ :=
    arith_balance n t A.card B.card (cutEdges G A).card m p r
      htn hab_sum hm_eq heAB_lb hp_def hr_def
  -- Step 4: Case split on whether some vertex has large internal degree `≥ n / 8`.
  by_cases hhigh : (∃ u ∈ A, n ≤ 8 * degIn G u A) ∨ (∃ x ∈ B, n ≤ 8 * degIn G x B)
  · -- Case 1: High internal degree yields ≥ n²/64 - m triangles through that vertex.
    have hcontra_side : ∀ (S : Finset (Fin n)),
        (∀ S', (cutEdges G S').card ≤ (cutEdges G S).card) →
        S.card * (Finset.univ \ S).card - (cutEdges G S).card = m →
        (∃ u ∈ S, n ≤ 8 * degIn G u S) → False := by
      intro S hS_max hmS ⟨u, huS, hdeg_high⟩
      have hloc : degIn G u S ≤ degIn G u (Finset.univ \ S) := maxCut_degIn_le G hS_max huS
      have htri := degIn_mul_le_triangles_add_missing G S huS
      rw [hmS] at htri
      exact arith_case1 n t (G.cliqueFinset 3).card m
        (degIn G u S) (degIn G u (Finset.univ \ S))
        htn hn_large hT_not h4000m hdeg_high hloc htri
    rcases hhigh with hA_high | hB_high
    · exact hcontra_side A hmax rfl hA_high
    · refine hcontra_side B hB_max ?_ hB_high
      have hBc : Finset.univ \ B = A := by
        ext x; simp [B]
      rw [hBc]
      change B.card * A.card - (cutEdges G (Finset.univ \ A)).card = m
      rw [cutEdges_compl, mul_comm]
  · -- Case 2: All internal degrees are `< n / 8`; count cut triangles directly.
    push Not at hhigh
    obtain ⟨hA_low, hB_low⟩ := hhigh
    have hcut_tri :
        (edgesIn G A).card * B.card + (edgesIn G B).card * A.card ≤
          (G.cliqueFinset 3).card +
            (∑ u ∈ A, degIn G u A * (B.card - degIn G u B)) +
            (∑ x ∈ B, degIn G x B * (A.card - degIn G x A)) :=
      cut_triangles_bound G A
    have hsumA_ub : 8 * ∑ u ∈ A, degIn G u A * (B.card - degIn G u B) ≤ n * m := by
      rw [Finset.mul_sum]
      calc
        ∑ u ∈ A, 8 * (degIn G u A * (B.card - degIn G u B))
            ≤ ∑ u ∈ A, n * (B.card - degIn G u B) := by
              refine Finset.sum_le_sum fun u hu => ?_
              have hlt := hA_low u hu
              have : 8 * degIn G u A ≤ n := by omega
              calc
                8 * (degIn G u A * (B.card - degIn G u B))
                    = (8 * degIn G u A) * (B.card - degIn G u B) := by ring
                _ ≤ n * (B.card - degIn G u B) := Nat.mul_le_mul_right _ this
        _ = n * ∑ u ∈ A, (B.card - degIn G u B) := (Finset.mul_sum _ _ _).symm
        _ = n * m := by
            have h := sum_missing_eq G A
            change ∑ u ∈ A, (B.card - degIn G u B) = m at h
            rw [h]
    have hsumB_ub : 8 * ∑ x ∈ B, degIn G x B * (A.card - degIn G x A) ≤ n * m := by
      have hBc : Finset.univ \ B = A := by
        ext x; simp [B]
      rw [Finset.mul_sum]
      calc
        ∑ x ∈ B, 8 * (degIn G x B * (A.card - degIn G x A))
            ≤ ∑ x ∈ B, n * (A.card - degIn G x A) := by
              refine Finset.sum_le_sum fun x hx => ?_
              have hlt := hB_low x hx
              have : 8 * degIn G x B ≤ n := by omega
              calc
                8 * (degIn G x B * (A.card - degIn G x A))
                    = (8 * degIn G x B) * (A.card - degIn G x A) := by ring
                _ ≤ n * (A.card - degIn G x A) := Nat.mul_le_mul_right _ this
        _ = n * ∑ x ∈ B, (A.card - degIn G x A) := (Finset.mul_sum _ _ _).symm
        _ = n * m := by
            have h := sum_missing_eq G B
            rw [hBc] at h
            rw [h]
            change n * (B.card * A.card - (cutEdges G (Finset.univ \ A)).card) = n * m
            rw [cutEdges_compl, mul_comm B.card A.card]
    have h2nm : 2 * n * m = 2 * (n * m) := by ring
    have h8_ineq :
        8 * ((edgesIn G A).card * B.card + (edgesIn G B).card * A.card) ≤
          8 * (G.cliqueFinset 3).card + 2 * n * m := by omega
    exact arith_case2 n t (G.cliqueFinset 3).card A.card B.card
      (edgesIn G A).card (edgesIn G B).card (cutEdges G A).card m p r
      htn hT_not hedge_sum hm_eq hp_def h4ab_r2 h2pr h20p h8_ineq

end Erdos1010
