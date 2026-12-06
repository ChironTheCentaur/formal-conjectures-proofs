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
public import FormalConjecturesProofs.Erdos794FC

@[expose] public section

/-!
# Erdős Problem 629 — List Chromatic Number of Bipartite Graphs

Statements from `google-deepmind/formal-conjectures` @ `3c015386985e74819d9e30929dda3ed181f2d08e`,
`FormalConjectures/ErdosProblems/629.lean` and `FormalConjecturesForMathlib`; the definitions
`SimpleGraph.IsKChoosable`, `SimpleGraph.listChromaticNumber`,
`Finset.IsProperHypergraphColoring`, `Finset.HypergraphColorable`,
`Finset.HasHypergraphChromaticNumber`, `Hypergraph.minChromaticEdges`, `Erdos629.n`, and the
target theorem signatures are copied verbatim (attributes dropped). `Finset.IsUniform` is imported
from `FormalConjecturesProofs.Erdos794FC`.

*References:*
- [erdosproblems.com/629](https://www.erdosproblems.com/629)
- Erdős, Rubin, Taylor, *Choosability in graphs*, Congress. Numer. XXVI (1980), 125-157.
- Hanson, MacGillivray, Toft, *Choosability of bipartite graphs*, Ars Combin. (1996), 183-192.
- Radhakrishnan, Srinivasan, *Improved bounds and algorithms for hypergraph 2-coloring*,
  Random Structures Algorithms (2000), 4-32.
- Cherkashin, Kozik, *A note on random greedy coloring of uniform hypergraphs*,
  Random Structures Algorithms 47 (2015), 407-413.
-/

set_option autoImplicit false

namespace SimpleGraph

def IsKChoosable {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ L : V → Finset ℕ, (∀ v, (L v).card = k) → ∃ C : G.Coloring ℕ, ∀ v, C v ∈ L v

noncomputable def listChromaticNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | IsKChoosable G k}

end SimpleGraph

namespace Finset

variable {V : Type*} [DecidableEq V]

def IsProperHypergraphColoring (H : Finset (Finset V)) {C : Type*} (c : V → C) : Prop :=
  ∀ e ∈ H, ∃ x ∈ e, ∃ y ∈ e, c x ≠ c y

def HypergraphColorable (H : Finset (Finset V)) (k : ℕ) : Prop :=
  ∃ c : V → Fin k, H.IsProperHypergraphColoring c

def HasHypergraphChromaticNumber (H : Finset (Finset V)) (k : ℕ) : Prop :=
  H.HypergraphColorable k ∧ ∀ j < k, ¬ H.HypergraphColorable j

end Finset

namespace Hypergraph

noncomputable def minChromaticEdges (r k : ℕ) : ℕ∞ :=
  ⨅ (n : ℕ) (H : Finset (Finset (Fin n))) (_ : H.IsUniform r)
    (_ : H.HasHypergraphChromaticNumber k), (H.card : ℕ∞)

end Hypergraph

namespace Erdos629

open Filter SimpleGraph

noncomputable def n (k : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ G : SimpleGraph (Fin m), G.Colorable 2 ∧ k < G.listChromaticNumber}

/-! ### Basic choosability and hypergraph API -/

private lemma fin2_cases (a : Fin 2) : a = 0 ∨ a = 1 := by
  have hlt := a.isLt
  by_cases h : a.val = 0
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext (by omega))

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  rcases zmod2_cases x with rfl | rfl <;> rfl

private lemma isKChoosable_mono {V : Type*} {G : SimpleGraph V} {k₁ k₂ : ℕ}
    (h : G.IsKChoosable k₁) (hle : k₁ ≤ k₂) : G.IsKChoosable k₂ := by
  intro L hL
  have hsub : ∀ v : V, ∃ S : Finset ℕ, S ⊆ L v ∧ S.card = k₁ := fun v =>
    Finset.exists_subset_card_eq (by rw [hL v]; exact hle)
  choose L' hL'sub hL'card using hsub
  obtain ⟨C, hC⟩ := h L' hL'card
  exact ⟨C, fun v => hL'sub v (hC v)⟩

private lemma isKChoosable_comap_equiv {V W : Type*} (e : V ≃ W) {G : SimpleGraph W} {k : ℕ} :
    (G.comap e).IsKChoosable k ↔ G.IsKChoosable k := by
  constructor
  · intro h L hL
    obtain ⟨C, hC⟩ := h (fun v => L (e v)) (fun v => hL (e v))
    refine ⟨SimpleGraph.Coloring.mk (fun w => C (e.symm w)) ?_, fun w => ?_⟩
    · intro w₁ w₂ hadj
      exact C.valid (by simpa [SimpleGraph.comap_adj] using hadj)
    · change C (e.symm w) ∈ L w
      simpa using hC (e.symm w)
  · intro h L hL
    obtain ⟨C, hC⟩ := h (fun w => L (e.symm w)) (fun w => hL (e.symm w))
    refine ⟨SimpleGraph.Coloring.mk (fun v => C (e v)) ?_, fun v => ?_⟩
    · intro v₁ v₂ hadj
      exact C.valid hadj
    · change C (e v) ∈ L v
      simpa using hC (e v)

private lemma exists_inj_mem_of_card_eq {m : ℕ} (L : Fin m → Finset ℕ) (hL : ∀ v, (L v).card = m) :
    ∃ f : Fin m → ℕ, Function.Injective f ∧ ∀ v, f v ∈ L v := by
  have aux : ∀ r (hr : r ≤ m), ∃ f : Fin r → ℕ, Function.Injective f ∧
      ∀ i : Fin r, f i ∈ L ⟨i.val, lt_of_lt_of_le i.isLt hr⟩ := by
    intro r
    induction r with
    | zero =>
      intro _
      exact ⟨Fin.elim0, fun a => a.elim0, fun a => a.elim0⟩
    | succ r ih =>
      intro hr
      obtain ⟨f, hf_inj, hf_mem⟩ := ih (Nat.le_of_succ_le hr)
      let S : Finset ℕ := Finset.univ.image f
      have hScard : S.card ≤ r := (Finset.card_image_le).trans (by simp)
      let v : Fin m := ⟨r, hr⟩
      have hdiff : (L v \ S).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub : L v ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have := Finset.card_le_card hsub
        rw [hL v] at this
        omega
      obtain ⟨c, hc⟩ := hdiff
      rw [Finset.mem_sdiff] at hc
      refine ⟨fun i : Fin (r + 1) =>
        if hi : i.val < r then f ⟨i.val, hi⟩ else c, ?_, ?_⟩
      · intro i j hij
        by_cases hi : i.val < r <;> by_cases hj : j.val < r
        · simp only [hi, hj, ↓reduceDIte] at hij
          have hfeq : (⟨i.val, hi⟩ : Fin r) = ⟨j.val, hj⟩ := hf_inj hij
          exact Fin.ext (congrArg (Fin.val (n := r)) hfeq)
        · simp only [hi, hj, ↓reduceDIte] at hij
          exact False.elim (hc.2 (Finset.mem_image.mpr ⟨⟨i.val, hi⟩, Finset.mem_univ _, hij⟩))
        · simp only [hi, hj, ↓reduceDIte] at hij
          exact False.elim (hc.2 (Finset.mem_image.mpr ⟨⟨j.val, hj⟩, Finset.mem_univ _, hij.symm⟩))
        · have hi' := i.isLt
          have hj' := j.isLt
          exact Fin.ext (by omega)
      · intro i
        by_cases hi : i.val < r
        · simp only [hi, ↓reduceDIte]
          exact hf_mem ⟨i.val, hi⟩
        · simp only [hi, ↓reduceDIte]
          have hi' := i.isLt
          have hv : (⟨i.val, lt_of_lt_of_le i.isLt hr⟩ : Fin m) = v := Fin.ext (by dsimp [v]; omega)
          rw [hv]
          exact hc.1
  exact aux m le_rfl

private lemma isKChoosable_card_fin {m : ℕ} (G : SimpleGraph (Fin m)) : G.IsKChoosable m := by
  intro L hL
  obtain ⟨f, hfinj, hfmem⟩ := exists_inj_mem_of_card_eq L hL
  exact ⟨SimpleGraph.Coloring.mk f (fun hadj heq => G.ne_of_adj hadj (hfinj heq)), hfmem⟩

private lemma lt_listChromaticNumber_iff {m k : ℕ} (G : SimpleGraph (Fin m)) :
    k < G.listChromaticNumber ↔ ¬ G.IsKChoosable k := by
  constructor
  · intro hlt hch
    have hle : G.listChromaticNumber ≤ k := Nat.sInf_le hch
    omega
  · intro hnot
    have hne : {j : ℕ | G.IsKChoosable j}.Nonempty := ⟨m, isKChoosable_card_fin G⟩
    have hmem : G.IsKChoosable G.listChromaticNumber := Nat.sInf_mem hne
    by_contra hle
    push Not at hle
    exact hnot (isKChoosable_mono hmem hle)

private lemma n_le_of_not_isKChoosable {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (hcol : G.Colorable 2) (hnot : ¬ G.IsKChoosable k) : n k ≤ Fintype.card V := by
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.comap e
  have hcol' : G'.Colorable 2 := by
    obtain ⟨C⟩ := hcol
    exact ⟨SimpleGraph.Coloring.mk (fun v => C (e v)) (fun hadj => C.valid hadj)⟩
  have hnot' : ¬ G'.IsKChoosable k := by
    rwa [isKChoosable_comap_equiv]
  exact Nat.sInf_le ⟨G', hcol', (lt_listChromaticNumber_iff G').mpr hnot'⟩

/-! ### Basic hypergraph coloring API -/

private lemma hypergraphColorable_mono {V : Type*} {H : Finset (Finset V)} {j₁ j₂ : ℕ}
    (h : H.HypergraphColorable j₁) (hle : j₁ ≤ j₂) : H.HypergraphColorable j₂ := by
  obtain ⟨c, hc⟩ := h
  refine ⟨fun v => Fin.castLE hle (c v), ?_⟩
  intro e he
  obtain ⟨x, hx, y, hy, hxy⟩ := hc e he
  refine ⟨x, hx, y, hy, fun heq => hxy ?_⟩
  have hval : (Fin.castLE hle (c x)).val = (Fin.castLE hle (c y)).val := congrArg Fin.val heq
  exact Fin.ext (by simpa using hval)

private lemma hypergraphColorable_empty {V : Type*} (j : ℕ) (hj : 0 < j) :
    (∅ : Finset (Finset V)).HypergraphColorable j :=
  ⟨fun _ => ⟨0, hj⟩, fun _ he => by simp at he⟩

private lemma exists_subset_chromatic_three {V : Type*} [DecidableEq V]
    {H : Finset (Finset V)} {k : ℕ} (hk : 2 ≤ k) (hU : H.IsUniform k)
    (hnot : ¬ H.HypergraphColorable 2) :
    ∃ H' ⊆ H, H'.IsUniform k ∧ H'.HasHypergraphChromaticNumber 3 := by
  have aux : ∀ m, ∀ H : Finset (Finset V), H.card ≤ m → H.IsUniform k →
      ¬ H.HypergraphColorable 2 →
      ∃ H' ⊆ H, H'.IsUniform k ∧ H'.HasHypergraphChromaticNumber 3 := by
    intro m
    induction m with
    | zero =>
      intro H hcard _ hnot
      have hH : H = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      rw [hH] at hnot
      exact False.elim (hnot (hypergraphColorable_empty 2 (by omega)))
    | succ m ih =>
      intro H hcard hU hnot
      by_cases hsub : ∃ e ∈ H, ¬ (H.erase e).HypergraphColorable 2
      · obtain ⟨e, he, hnot'⟩ := hsub
        have hcard' : (H.erase e).card ≤ m := by
          have := Finset.card_erase_of_mem he
          omega
        have hU' : (H.erase e).IsUniform k := fun f hf => hU f (Finset.mem_of_mem_erase hf)
        obtain ⟨H', hH'sub, hH'U, hH'C⟩ := ih (H.erase e) hcard' hU' hnot'
        exact ⟨H', hH'sub.trans (Finset.erase_subset e H), hH'U, hH'C⟩
      · push Not at hsub
        refine ⟨H, Finset.Subset.rfl, hU, ?_, ?_⟩
        · have hne : H.Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]
            intro hemp
            rw [hemp] at hnot
            exact hnot (hypergraphColorable_empty 2 (by omega))
          obtain ⟨e₀, he₀⟩ := hne
          obtain ⟨c, hc⟩ := hsub e₀ he₀
          have he₀card : 2 ≤ e₀.card := by rw [hU e₀ he₀]; exact hk
          obtain ⟨x₀, hx₀, y₀, hy₀, hxy₀⟩ := Finset.one_lt_card.mp (by omega : 1 < e₀.card)
          let c' : V → Fin 3 := fun v =>
            if v = x₀ then ⟨2, by omega⟩ else Fin.castLE (by omega) (c v)
          refine ⟨c', fun e he => ?_⟩
          by_cases hee₀ : e = e₀
          · subst hee₀
            refine ⟨x₀, hx₀, y₀, hy₀, ?_⟩
            simp only [c', ↓reduceIte, hxy₀.symm]
            intro h
            have hval : 2 = (c y₀).val := congrArg Fin.val h
            have := (c y₀).isLt
            omega
          · obtain ⟨x, hx, y, hy, hxy⟩ := hc e (Finset.mem_erase.mpr ⟨hee₀, he⟩)
            refine ⟨x, hx, y, hy, ?_⟩
            by_cases hxx : x = x₀ <;> by_cases hyy : y = x₀
            · exact False.elim (hxy (by rw [hxx, hyy]))
            · simp only [c', hxx, hyy, ↓reduceIte]
              intro h
              have hval : 2 = (c y).val := congrArg Fin.val h
              have := (c y).isLt
              omega
            · simp only [c', hxx, hyy, ↓reduceIte]
              intro h
              have hval : (c x).val = 2 := congrArg Fin.val h
              have := (c x).isLt
              omega
            · simp only [c', hxx, hyy, ↓reduceIte]
              intro h
              have hval : (Fin.castLE (by omega : 2 ≤ 3) (c x)).val =
                  (Fin.castLE (by omega : 2 ≤ 3) (c y)).val := congrArg Fin.val h
              exact hxy (Fin.ext (by simpa using hval))
        · intro j hj hcolj
          exact hnot (hypergraphColorable_mono hcolj (by omega))
  exact aux H.card H le_rfl hU hnot

private lemma exists_chromatic_three_hypergraph {k : ℕ} (hk : 2 ≤ k) :
    ∃ (N : ℕ) (H : Finset (Finset (Fin N))),
      H.IsUniform k ∧ H.HasHypergraphChromaticNumber 3 := by
  let N := 2 * k - 1
  let H : Finset (Finset (Fin N)) := (Finset.univ : Finset (Fin N)).powersetCard k
  have hU : H.IsUniform k := fun e he => (Finset.mem_powersetCard.mp he).2
  have hnot : ¬ H.HypergraphColorable 2 := by
    rintro ⟨c, hc⟩
    let S₀ := Finset.univ.filter (fun v : Fin N => c v = 0)
    let S₁ := Finset.univ.filter (fun v : Fin N => c v = 1)
    have hsum : S₀.card + S₁.card = N := by
      have hunion : S₀ ∪ S₁ = Finset.univ := by
        ext v
        simp only [S₀, S₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact fin2_cases (c v)
      have hdisj : Disjoint S₀ S₁ := by
        rw [Finset.disjoint_left]
        intro v hv0 hv1
        simp only [S₀, S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hv0 hv1
        rw [hv0] at hv1
        exact absurd hv1 (by decide)
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    have hge : k ≤ S₀.card ∨ k ≤ S₁.card := by omega
    rcases hge with h0 | h1
    · obtain ⟨e, hesub, hecard⟩ := Finset.exists_subset_card_eq h0
      have heH : e ∈ H := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e, hecard⟩
      obtain ⟨x, hx, y, hy, hxy⟩ := hc e heH
      have hx0 : c x = 0 := (Finset.mem_filter.mp (hesub hx)).2
      have hy0 : c y = 0 := (Finset.mem_filter.mp (hesub hy)).2
      exact hxy (hx0.trans hy0.symm)
    · obtain ⟨e, hesub, hecard⟩ := Finset.exists_subset_card_eq h1
      have heH : e ∈ H := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e, hecard⟩
      obtain ⟨x, hx, y, hy, hxy⟩ := hc e heH
      have hx1 : c x = 1 := (Finset.mem_filter.mp (hesub hx)).2
      have hy1 : c y = 1 := (Finset.mem_filter.mp (hesub hy)).2
      exact hxy (hx1.trans hy1.symm)
  obtain ⟨H', _, hH'U, hH'C⟩ := exists_subset_chromatic_three hk hU hnot
  exact ⟨N, H', hH'U, hH'C⟩

private lemma minChromaticEdges_spec {k : ℕ} (hk : 2 ≤ k) :
    (∃ (N : ℕ) (H : Finset (Finset (Fin N))),
      H.IsUniform k ∧ H.HasHypergraphChromaticNumber 3 ∧
      H.card = (Hypergraph.minChromaticEdges k 3).toNat) ∧
    (∀ (N : ℕ) (H : Finset (Finset (Fin N))),
      H.IsUniform k → ¬ H.HypergraphColorable 2 →
      (Hypergraph.minChromaticEdges k 3).toNat ≤ H.card) := by
  classical
  let P : ℕ → Prop := fun m =>
    ∃ (N : ℕ) (H : Finset (Finset (Fin N))),
      H.IsUniform k ∧ H.HasHypergraphChromaticNumber 3 ∧ H.card = m
  have hex : ∃ m, P m := by
    obtain ⟨N, H, hU, hC⟩ := exists_chromatic_three_hypergraph hk
    exact ⟨H.card, N, H, hU, hC, rfl⟩
  let m₀ := Nat.find hex
  have hm₀ : P m₀ := Nat.find_spec hex
  have hm₀_min : ∀ m, P m → m₀ ≤ m := fun m hm => Nat.find_min' hex hm
  have hEq : Hypergraph.minChromaticEdges k 3 = (m₀ : ℕ∞) := by
    apply le_antisymm
    · obtain ⟨N, H, hU, hC, hcard⟩ := hm₀
      calc Hypergraph.minChromaticEdges k 3
          ≤ (H.card : ℕ∞) := by
            unfold Hypergraph.minChromaticEdges
            exact iInf_le_of_le N (iInf_le_of_le H (iInf_le_of_le hU (iInf_le _ hC)))
        _ = (m₀ : ℕ∞) := by rw [hcard]
    · unfold Hypergraph.minChromaticEdges
      refine le_iInf fun N => le_iInf fun H => le_iInf fun hU => le_iInf fun hC => ?_
      exact_mod_cast hm₀_min H.card ⟨N, H, hU, hC, rfl⟩
  have htoNat : (Hypergraph.minChromaticEdges k 3).toNat = m₀ := by
    rw [hEq, ENat.toNat_natCast]
  refine ⟨?_, ?_⟩
  · rw [htoNat]; exact hm₀
  · intro N H hU hnot
    rw [htoNat]
    obtain ⟨H', hH'sub, hH'U, hH'C⟩ := exists_subset_chromatic_three hk hU hnot
    exact (hm₀_min H'.card ⟨N, H', hH'U, hH'C, rfl⟩).trans (Finset.card_le_card hH'sub)

/-! ### Erdős–Rubin–Taylor Property B equivalence (`erdos_629.variants.property_b`) -/

private lemma completeBipartite_witness_of_hypergraph {N k : ℕ}
    {H : Finset (Finset (Fin N))} (hU : H.IsUniform k) (hnot2 : ¬ H.HypergraphColorable 2) :
    ∃ G : SimpleGraph (Fin (2 * H.card)), G.Colorable 2 ∧ ¬ G.IsKChoosable k := by
  let m := H.card
  let e : Fin m ≃ H := (Fintype.equivFinOfCardEq (by simp [m])).symm
  let V := Fin 2 × Fin m
  let G : SimpleGraph V := {
    Adj := fun u v => u.1 ≠ v.1
    symm := ⟨fun _ _ h => h.symm⟩
    loopless := ⟨fun _ h => h rfl⟩
  }
  have hcol : G.Colorable 2 := ⟨SimpleGraph.Coloring.mk (fun v => v.1) (fun hadj => hadj)⟩
  have hnot : ¬ G.IsKChoosable k := by
    intro hch
    let L : V → Finset ℕ := fun v => (e v.2).1.image Fin.val
    have hL : ∀ v, (L v).card = k := fun v => by
      rw [Finset.card_image_of_injective _ Fin.val_injective]
      exact hU (e v.2).1 (e v.2).2
    obtain ⟨C, hC'⟩ := hch L hL
    let S : Finset ℕ := (Finset.univ : Finset (Fin m)).image (fun i => C (0, i))
    let c : Fin N → Fin 2 := fun x => if x.val ∈ S then 0 else 1
    have hprop : H.IsProperHypergraphColoring c := by
      intro E hE
      let i : Fin m := e.symm ⟨E, hE⟩
      have hei : (e i).1 = E := congrArg Subtype.val (e.apply_symm_apply ⟨E, hE⟩)
      have h0 : C (0, i) ∈ E.image Fin.val := by
        have := hC' (0, i)
        simpa [L, hei] using this
      obtain ⟨x, hxE, hxval⟩ := Finset.mem_image.mp h0
      have h1 : C (1, i) ∈ E.image Fin.val := by
        have := hC' (1, i)
        simpa [L, hei] using this
      obtain ⟨y, hyE, hyval⟩ := Finset.mem_image.mp h1
      have hxS : x.val ∈ S := by
        rw [hxval]
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
      have hyS : y.val ∉ S := by
        rw [hyval]
        intro hyS'
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hyS'
        have hadj : G.Adj (0, j) (1, i) := show (0 : Fin 2) ≠ 1 by decide
        exact C.valid hadj hj
      refine ⟨x, hxE, y, hyE, ?_⟩
      simp [c, hxS, hyS]
    exact hnot2 ⟨c, hprop⟩
  let eqv : Fin (2 * m) ≃ V := (Fintype.equivFinOfCardEq (by simp [V])).symm
  let G' : SimpleGraph (Fin (2 * m)) := G.comap eqv
  have hcol' : G'.Colorable 2 := by
    obtain ⟨C⟩ := hcol
    exact ⟨SimpleGraph.Coloring.mk (fun v => C (eqv v)) (fun hadj => C.valid hadj)⟩
  have hnot' : ¬ G'.IsKChoosable k := by rwa [isKChoosable_comap_equiv]
  exact ⟨G', hcol', hnot'⟩

private lemma n_le_two_mul_minChromaticEdges {k : ℕ} (hk : 2 ≤ k) :
    n k ≤ 2 * (Hypergraph.minChromaticEdges k 3).toNat := by
  obtain ⟨⟨N, H, hU, hC, hcard⟩, _⟩ := minChromaticEdges_spec hk
  obtain ⟨G, hcol, hnot⟩ := completeBipartite_witness_of_hypergraph hU (hC.2 2 (by omega))
  rw [← hcard]
  exact Nat.sInf_le ⟨G, hcol, (lt_listChromaticNumber_iff G).mpr hnot⟩

private lemma exists_bipartite_witness (k : ℕ) :
    ∃ (m : ℕ) (G : SimpleGraph (Fin m)), G.Colorable 2 ∧ k < G.listChromaticNumber := by
  by_cases hk0 : k = 0
  · subst hk0
    let G : SimpleGraph (Fin 1) := ⊥
    have hcol : G.Colorable 2 := ⟨SimpleGraph.Coloring.mk (fun _ => 0) (fun h => h.elim)⟩
    have hnot : ¬ G.IsKChoosable 0 := by
      intro hch
      obtain ⟨C, hC⟩ := hch (fun _ => ∅) (fun _ => rfl)
      exact Finset.notMem_empty (C 0) (hC 0)
    exact ⟨1, G, hcol, (lt_listChromaticNumber_iff G).mpr hnot⟩
  · by_cases hk1 : k = 1
    · subst hk1
      let G : SimpleGraph (Fin 2) := ⊤
      have hcol : G.Colorable 2 := ⟨SimpleGraph.Coloring.mk id (fun h => h)⟩
      have hnot : ¬ G.IsKChoosable 1 := by
        intro hch
        obtain ⟨C, hC⟩ := hch (fun _ => {0}) (fun _ => rfl)
        have h0 : C 0 = 0 := Finset.mem_singleton.mp (hC 0)
        have h1 : C 1 = 0 := Finset.mem_singleton.mp (hC 1)
        exact C.valid (show G.Adj 0 1 by decide) (h0.trans h1.symm)
      exact ⟨2, G, hcol, (lt_listChromaticNumber_iff G).mpr hnot⟩
    · have hk2 : 2 ≤ k := by omega
      obtain ⟨⟨N, H, hU, hC, _⟩, _⟩ := minChromaticEdges_spec hk2
      obtain ⟨G, hcol, hnot⟩ := completeBipartite_witness_of_hypergraph hU (hC.2 2 (by omega))
      exact ⟨2 * H.card, G, hcol, (lt_listChromaticNumber_iff G).mpr hnot⟩

private lemma n_spec (k : ℕ) :
    ∃ G : SimpleGraph (Fin (n k)), G.Colorable 2 ∧ ¬ G.IsKChoosable k := by
  have hne : {m : ℕ | ∃ G : SimpleGraph (Fin m), G.Colorable 2 ∧ k < G.listChromaticNumber}.Nonempty := by
    obtain ⟨m, G, hcol, hlt⟩ := exists_bipartite_witness k
    exact ⟨m, G, hcol, hlt⟩
  obtain ⟨G, hcol, hlt⟩ := Nat.sInf_mem hne
  exact ⟨G, hcol, (lt_listChromaticNumber_iff G).mp hlt⟩

private lemma minChromaticEdges_le_n {k : ℕ} (hk : 2 ≤ k) :
    (Hypergraph.minChromaticEdges k 3).toNat ≤ n k := by
  obtain ⟨G, ⟨col⟩, hnot⟩ := n_spec k
  unfold SimpleGraph.IsKChoosable at hnot
  push Not at hnot
  obtain ⟨L, hL, hnoC⟩ := hnot
  let U : Finset ℕ := Finset.univ.biUnion L
  let N := U.card
  let e : Fin N ≃ U := (Fintype.equivFinOfCardEq (by simp [N])).symm
  let L' : Fin (n k) → Finset (Fin N) := fun v => Finset.univ.filter (fun i => (e i).1 ∈ L v)
  have hL'card : ∀ v, (L' v).card = k := by
    intro v
    have hbij : (L' v).image (fun i => (e i).1) = L v := by
      ext a
      simp only [L', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro ha
        have haU : a ∈ U := Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, ha⟩
        refine ⟨e.symm ⟨a, haU⟩, ?_, ?_⟩
        · simpa using ha
        · simp
    have hinj : Function.Injective (fun i : Fin N => (e i).1) :=
      Subtype.val_injective.comp e.injective
    rw [← hL v, ← hbij, Finset.card_image_of_injective _ hinj]
  let H : Finset (Finset (Fin N)) := Finset.univ.image L'
  have hHcard : H.card ≤ n k := by
    calc H.card ≤ (Finset.univ : Finset (Fin (n k))).card := Finset.card_image_le
      _ = n k := by simp
  have hU : H.IsUniform k := by
    intro E hE
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hE
    exact hL'card v
  have hnot2 : ¬ H.HypergraphColorable 2 := by
    rintro ⟨c, hc⟩
    have hpick : ∀ v : Fin (n k), ∃ i ∈ L' v, c i = col v := by
      intro v
      obtain ⟨x, hx, y, hy, hxy⟩ := hc (L' v) (Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩)
      by_cases hcx : c x = col v
      · exact ⟨x, hx, hcx⟩
      · refine ⟨y, hy, ?_⟩
        have hxlt := (c x).isLt
        have hylt := (c y).isLt
        have hclt := (col v).isLt
        have hne1 : (c x).val ≠ (c y).val := fun h => hxy (Fin.ext h)
        have hne2 : (c x).val ≠ (col v).val := fun h => hcx (Fin.ext h)
        exact Fin.ext (by omega)
    choose pick hpick_mem hpick_col using hpick
    let C : G.Coloring ℕ := SimpleGraph.Coloring.mk (fun v => (e (pick v)).1) (by
      intro u v hadj heq
      have hpu : pick u = pick v := e.injective (Subtype.ext heq)
      have hcol_eq : col u = col v := by rw [← hpick_col u, ← hpick_col v, hpu]
      exact col.valid hadj hcol_eq)
    obtain ⟨v, hv⟩ := hnoC C
    exact hv (Finset.mem_filter.mp (hpick_mem v)).2
  exact ((minChromaticEdges_spec hk).2 N H hU hnot2).trans hHcard

theorem erdos_629.variants.property_b (k : ℕ) (hk : 2 ≤ k) :
    (Hypergraph.minChromaticEdges k 3).toNat ≤ n k ∧
      n k ≤ 2 * (Hypergraph.minChromaticEdges k 3).toNat :=
  ⟨minChromaticEdges_le_n hk, n_le_two_mul_minChromaticEdges hk⟩

/-! ### Erdős–Rubin–Taylor exponential bounds (`erdos_629.variants.ert_bounds`) -/

private lemma n_one : n 1 = 2 := by
  apply le_antisymm
  · let G : SimpleGraph (Fin 2) := ⊤
    have hcol : G.Colorable 2 := ⟨SimpleGraph.Coloring.mk id (fun h => h)⟩
    have hnot : ¬ G.IsKChoosable 1 := by
      intro hch
      obtain ⟨C, hC⟩ := hch (fun _ => {0}) (fun _ => rfl)
      have h0 : C 0 = 0 := Finset.mem_singleton.mp (hC 0)
      have h1 : C 1 = 0 := Finset.mem_singleton.mp (hC 1)
      exact C.valid (show G.Adj 0 1 by decide) (h0.trans h1.symm)
    exact Nat.sInf_le ⟨G, hcol, (lt_listChromaticNumber_iff G).mpr hnot⟩
  · obtain ⟨G, _, hnot⟩ := n_spec 1
    by_contra hlt
    push Not at hlt
    apply hnot
    intro L hL
    have hne : ∀ v : Fin (n 1), (L v).Nonempty := fun v =>
      Finset.card_pos.mp (by rw [hL v]; omega)
    choose f hf using hne
    refine ⟨SimpleGraph.Coloring.mk f (fun {u v} hadj _ => ?_), hf⟩
    have huv : u ≠ v := G.ne_of_adj hadj
    exact huv (Fin.ext (by omega))

private lemma two_colorable_of_card_le_pow {N k : ℕ} (hk : 2 ≤ k)
    {H : Finset (Finset (Fin N))} (hU : H.IsUniform k) (hcard : H.card ≤ 2 ^ (k - 1)) :
    H.HypergraphColorable 2 := by
  classical
  by_cases hH : H = ∅
  · rw [hH]; exact hypergraphColorable_empty 2 (by omega)
  have hHne : H.Nonempty := Finset.nonempty_iff_ne_empty.mpr hH
  obtain ⟨e₀, he₀⟩ := hHne
  have hkN : k ≤ N := by
    have := Finset.card_le_univ e₀
    rw [hU e₀ he₀, Fintype.card_fin] at this
    exact this
  let c0 : Fin N → Fin 2 := fun _ => 0
  let bad : Finset (Fin N) → Finset (Fin N → Fin 2) := fun e =>
    Finset.univ.filter (fun c => ∀ x ∈ e, ∀ y ∈ e, c x = c y)
  have hbad_card : ∀ e ∈ H, (bad e).card = 2 * 2 ^ (N - k) := by
    intro e he
    have hecard : e.card = k := hU e he
    let bad0 := Finset.univ.filter (fun c : Fin N → Fin 2 => ∀ x ∈ e, c x = 0)
    let bad1 := Finset.univ.filter (fun c : Fin N → Fin 2 => ∀ x ∈ e, c x = 1)
    have hunion : bad e = bad0 ∪ bad1 := by
      ext c
      simp only [bad, bad0, bad1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
        rcases fin2_cases (c x₀) with hcx | hcx
        · left; intro x hx; rw [h x hx x₀ hx₀, hcx]
        · right; intro x hx; rw [h x hx x₀ hx₀, hcx]
      · rintro (h | h) x hx y hy
        · rw [h x hx, h y hy]
        · rw [h x hx, h y hy]
    have hdisj : Disjoint bad0 bad1 := by
      rw [Finset.disjoint_left]
      intro c hc0 hc1
      simp only [bad0, bad1, Finset.mem_filter, Finset.mem_univ, true_and] at hc0 hc1
      obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
      have h0 := hc0 x₀ hx₀
      have h1 := hc1 x₀ hx₀
      rw [h0] at h1
      exact absurd h1 (by decide)
    have hcard_a : ∀ a : Fin 2,
        (Finset.univ.filter (fun c : Fin N → Fin 2 => ∀ x ∈ e, c x = a)).card = 2 ^ (N - k) := by
      intro a
      let A : Fin N → Finset (Fin 2) := fun v => if v ∈ e then {a} else Finset.univ
      have heq : Finset.univ.filter (fun c : Fin N → Fin 2 => ∀ x ∈ e, c x = a) =
          Fintype.piFinset A := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, A]
        constructor
        · intro h v
          split_ifs with hv
          · exact Finset.mem_singleton.mpr (h v hv)
          · exact Finset.mem_univ _
        · intro h x hx
          have := h x
          simpa [hx] using this
      rw [heq, Fintype.card_piFinset]
      have hprod : (∏ v : Fin N, (A v).card) = ∏ _v ∈ (Finset.univ \ e), 2 := by
        rw [← Finset.prod_sdiff (Finset.subset_univ e)]
        have h1 : (∏ v ∈ e, (A v).card) = 1 := by
          apply Finset.prod_eq_one
          intro v hv
          simp [A, hv]
        rw [h1, mul_one]
        apply Finset.prod_congr rfl
        intro v hv
        have hve : v ∉ e := (Finset.mem_sdiff.mp hv).2
        simp [A, hve]
      rw [hprod, Finset.prod_const, Finset.card_sdiff_of_subset (Finset.subset_univ e),
        Finset.card_univ, Fintype.card_fin, hecard]
    rw [hunion, Finset.card_union_of_disjoint hdisj, hcard_a 0, hcard_a 1, two_mul]
  let bad' : Finset (Fin N) → Finset (Fin N → Fin 2) := fun e => (bad e).erase c0
  have hsub : H.biUnion bad ⊆ insert c0 (H.biUnion bad') := by
    intro c hc
    obtain ⟨e, heH, hce⟩ := Finset.mem_biUnion.mp hc
    by_cases hcc0 : c = c0
    · exact Finset.mem_insert.mpr (Or.inl hcc0)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_biUnion.mpr
        ⟨e, heH, Finset.mem_erase.mpr ⟨hcc0, hce⟩⟩))
  have hc0_mem : ∀ e ∈ H, c0 ∈ bad e := by
    intro e _
    simp [bad, c0]
  have hbad'_card : ∀ e ∈ H, (bad' e).card = 2 * 2 ^ (N - k) - 1 := by
    intro e he
    rw [Finset.card_erase_of_mem (hc0_mem e he), hbad_card e he]
  have htot : (H.biUnion bad).card ≤ 1 + H.card * (2 * 2 ^ (N - k) - 1) := by
    calc (H.biUnion bad).card
        ≤ (insert c0 (H.biUnion bad')).card := Finset.card_le_card hsub
      _ ≤ 1 + (H.biUnion bad').card := by
          have := Finset.card_insert_le c0 (H.biUnion bad')
          omega
      _ ≤ 1 + ∑ e ∈ H, (bad' e).card := Nat.add_le_add_left Finset.card_biUnion_le 1
      _ = 1 + H.card * (2 * 2 ^ (N - k) - 1) := by
          rw [Finset.sum_const_nat hbad'_card]
  have hpow : 2 ^ (k - 1) * (2 * 2 ^ (N - k)) = 2 ^ N := by
    calc 2 ^ (k - 1) * (2 * 2 ^ (N - k))
        = 2 ^ (k - 1) * 2 ^ (N - k + 1) := by rw [pow_succ']
      _ = 2 ^ ((k - 1) + (N - k + 1)) := by rw [← pow_add]
      _ = 2 ^ N := by congr 1; omega
  have hlt : (H.biUnion bad).card < Fintype.card (Fin N → Fin 2) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have hpos : 1 ≤ 2 * 2 ^ (N - k) := by
      have : 1 ≤ 2 ^ (N - k) := Nat.one_le_pow _ _ (by omega)
      omega
    have hHpos : 1 ≤ H.card := Finset.card_pos.mpr ⟨e₀, he₀⟩
    by_cases hH1 : H.card = 1
    · rw [hH1, one_mul] at htot
      have hlt2 : 2 * 2 ^ (N - k) < 2 ^ N := by
        rw [← pow_succ']
        exact Nat.pow_lt_pow_right (by omega) (by omega)
      omega
    · have hH2 : 2 ≤ H.card := by omega
      have hmul : H.card * (2 * 2 ^ (N - k)) ≤ 2 ^ N := by
        calc H.card * (2 * 2 ^ (N - k))
            ≤ 2 ^ (k - 1) * (2 * 2 ^ (N - k)) := Nat.mul_le_mul_right _ hcard
          _ = 2 ^ N := hpow
      have hsub_mul : H.card * (2 * 2 ^ (N - k) - 1) + H.card = H.card * (2 * 2 ^ (N - k)) := by
        calc H.card * (2 * 2 ^ (N - k) - 1) + H.card
            = H.card * (2 * 2 ^ (N - k) - 1) + H.card * 1 := by rw [mul_one]
          _ = H.card * (2 * 2 ^ (N - k) - 1 + 1) := by rw [← Nat.mul_add]
          _ = H.card * (2 * 2 ^ (N - k)) := by rw [Nat.sub_add_cancel hpos]
      omega
  have hex : ∃ c : Fin N → Fin 2, c ∉ H.biUnion bad := by
    by_contra hall
    push Not at hall
    have hcov : Finset.univ ⊆ H.biUnion bad := fun c _ => hall c
    have := Finset.card_le_card hcov
    rw [Finset.card_univ] at this
    omega
  obtain ⟨c, hc⟩ := hex
  refine ⟨c, fun e he => ?_⟩
  have hce : c ∉ bad e := fun h => hc (Finset.mem_biUnion.mpr ⟨e, he, h⟩)
  simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hce
  obtain ⟨x, hx, y, hy, hxy⟩ := hce
  exact ⟨x, hx, y, hy, hxy⟩

private lemma choose_add_choose_ge {s k : ℕ} (hk : 1 ≤ k) :
    ∀ a b : ℕ, a + b = 2 * s → 2 * s.choose k ≤ a.choose k + b.choose k := by
  have step : ∀ d a b : ℕ, a + b = 2 * s → a ≤ s → s - a = d →
      2 * s.choose k ≤ a.choose k + b.choose k := by
    intro d
    induction d with
    | zero =>
      intro a b hab has hd
      have ha : a = s := by omega
      have hb : b = s := by omega
      rw [ha, hb, two_mul]
    | succ d ih =>
      intro a b hab has hd
      have hih := ih (a + 1) (b - 1) (by omega) (by omega) (by omega)
      have h1 : (a + 1).choose k = a.choose k + a.choose (k - 1) := by
        cases k with
        | zero => omega
        | succ k' => rw [Nat.choose_succ_succ]; simp [add_comm]
      have h2 : b.choose k = (b - 1).choose k + (b - 1).choose (k - 1) := by
        cases k with
        | zero => omega
        | succ k' =>
          have hb1 : b = (b - 1) + 1 := by omega
          conv_lhs => rw [hb1]
          rw [Nat.choose_succ_succ]; simp [add_comm]
      have hmono : a.choose (k - 1) ≤ (b - 1).choose (k - 1) :=
        Nat.choose_le_choose (k - 1) (by omega)
      omega
  intro a b hab
  by_cases has : a ≤ s
  · exact step (s - a) a b hab has rfl
  · rw [add_comm]
    exact step (s - b) b a (by omega) (by omega) rfl

private lemma prod_one_sub_ge_one_sub_sum {n : ℕ} (f : ℕ → ℝ)
    (hf0 : ∀ i ∈ Finset.range n, 0 ≤ f i) (hf1 : ∀ i ∈ Finset.range n, f i ≤ 1) :
    1 - ∑ i ∈ Finset.range n, f i ≤ ∏ i ∈ Finset.range n, (1 - f i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have h0 : 0 ≤ f n := hf0 n (Finset.mem_range.mpr (Nat.lt_succ_self n))
    have h1 : f n ≤ 1 := hf1 n (Finset.mem_range.mpr (Nat.lt_succ_self n))
    have hih := ih (fun i hi => hf0 i (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi))))
      (fun i hi => hf1 i (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi))))
    have hsum0 : 0 ≤ ∑ i ∈ Finset.range n, f i := Finset.sum_nonneg (fun i hi =>
      hf0 i (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi))))
    nlinarith

private lemma two_mul_choose_gt_div_pow {k : ℕ} (hk : 2 ≤ k) :
    ((2 * k ^ 2).choose k : ℝ) < (2 ^ k : ℝ) * (2 * ((k ^ 2).choose k : ℝ)) := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : 0 < (k : ℝ) := by linarith
  have hfact_pos : (0 : ℝ) < (k.factorial : ℝ) := by positivity
  have hdesc1 : (k.factorial : ℝ) * ((k ^ 2).choose k : ℝ) = ((k ^ 2).descFactorial k : ℝ) := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose (k ^ 2) k).symm
  have hdesc2 : (k.factorial : ℝ) * ((2 * k ^ 2).choose k : ℝ) =
      ((2 * k ^ 2).descFactorial k : ℝ) := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose (2 * k ^ 2) k).symm
  suffices h : ((2 * k ^ 2).descFactorial k : ℝ) <
      2 * (2 ^ k : ℝ) * ((k ^ 2).descFactorial k : ℝ) by
    have h' : (k.factorial : ℝ) * ((2 * k ^ 2).choose k : ℝ) <
        (k.factorial : ℝ) * ((2 ^ k : ℝ) * (2 * ((k ^ 2).choose k : ℝ))) := by
      rw [hdesc2]
      rw [← hdesc1] at h
      linarith
    exact lt_of_mul_lt_mul_left h' (le_of_lt hfact_pos)
  have hprod1 : (2 ^ k : ℝ) * ((k ^ 2).descFactorial k : ℝ) =
      ∏ i ∈ Finset.range k, (2 * (k ^ 2 : ℝ) - 2 * (i : ℝ)) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    have hpow : (2 ^ k : ℝ) = ∏ _i ∈ Finset.range k, (2 : ℝ) := by simp
    rw [hpow, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    have hik : i < k := Finset.mem_range.mp hi
    have hik2 : i ≤ k ^ 2 := by nlinarith
    rw [Nat.cast_sub hik2, Nat.cast_pow]
    ring
  have hprod2 : ((2 * k ^ 2).descFactorial k : ℝ) =
      ∏ i ∈ Finset.range k, (2 * (k ^ 2 : ℝ) - (i : ℝ)) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro i hi
    have hik : i < k := Finset.mem_range.mp hi
    have hik2 : i ≤ 2 * k ^ 2 := by nlinarith
    rw [Nat.cast_sub hik2, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
  have hpos_den : ∀ i ∈ Finset.range k, (0 : ℝ) < 2 * (k ^ 2 : ℝ) - (i : ℝ) := by
    intro i hi
    have hik : (i : ℝ) < (k : ℝ) := by exact_mod_cast Finset.mem_range.mp hi
    nlinarith
  have hprod2_pos : 0 < ((2 * k ^ 2).descFactorial k : ℝ) := by
    rw [hprod2]
    exact Finset.prod_pos hpos_den
  have hratio : (2 ^ k : ℝ) * ((k ^ 2).descFactorial k : ℝ) / ((2 * k ^ 2).descFactorial k : ℝ) =
      ∏ i ∈ Finset.range k, (1 - (i : ℝ) / (2 * (k ^ 2 : ℝ) - (i : ℝ))) := by
    rw [hprod1, hprod2, ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    have hden := ne_of_gt (hpos_den i hi)
    field_simp [hden]
    ring
  have hbern : 1 - ∑ i ∈ Finset.range k, (i : ℝ) / (2 * (k ^ 2 : ℝ) - (i : ℝ)) ≤
      ∏ i ∈ Finset.range k, (1 - (i : ℝ) / (2 * (k ^ 2 : ℝ) - (i : ℝ))) := by
    apply prod_one_sub_ge_one_sub_sum
    · intro i hi
      exact div_nonneg (Nat.cast_nonneg i) (le_of_lt (hpos_den i hi))
    · intro i hi
      rw [div_le_one (hpos_den i hi)]
      have hik : (i : ℝ) < (k : ℝ) := by exact_mod_cast Finset.mem_range.mp hi
      nlinarith
  have hsum_le : ∑ i ∈ Finset.range k, (i : ℝ) / (2 * (k ^ 2 : ℝ) - (i : ℝ)) ≤
      ∑ i ∈ Finset.range k, (i : ℝ) / (k ^ 2 : ℝ) := by
    apply Finset.sum_le_sum
    intro i hi
    have hik : (i : ℝ) < (k : ℝ) := by exact_mod_cast Finset.mem_range.mp hi
    apply div_le_div_of_nonneg_left (Nat.cast_nonneg i) (by positivity)
    nlinarith
  have hsum_val : ∑ i ∈ Finset.range k, (i : ℝ) / (k ^ 2 : ℝ) = ((k : ℝ) - 1) / (2 * (k : ℝ)) := by
    rw [← Finset.sum_div]
    have hgauss : (∑ i ∈ Finset.range k, (i : ℝ)) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
      have hnat : 2 * ∑ i ∈ Finset.range k, i = k * (k - 1) := by
        rw [mul_comm, Finset.sum_range_id_mul_two]
      have hreal : (2 : ℝ) * ∑ i ∈ Finset.range k, (i : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
        have hk1 : 1 ≤ k := by omega
        have := congrArg (Nat.cast (R := ℝ)) hnat
        simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum, Nat.cast_sub hk1, Nat.cast_one] at this
        exact this
      linarith
    rw [hgauss]
    field_simp [ne_of_gt hk_pos]
  have hhalf : (1 / 2 : ℝ) < 1 - ((k : ℝ) - 1) / (2 * (k : ℝ)) := by
    have : 1 - ((k : ℝ) - 1) / (2 * (k : ℝ)) = ((k : ℝ) + 1) / (2 * (k : ℝ)) := by
      field_simp [ne_of_gt hk_pos]; ring
    rw [this, div_lt_div_iff₀ (by norm_num) (by positivity)]
    linarith
  have hgt : (1 / 2 : ℝ) < (2 ^ k : ℝ) * ((k ^ 2).descFactorial k : ℝ) /
      ((2 * k ^ 2).descFactorial k : ℝ) := by
    rw [hratio]
    linarith
  rw [lt_div_iff₀ hprod2_pos] at hgt
  linarith

private lemma four_le_exp_three_halves : (4 : ℝ) ≤ Real.exp (3 / 2 : ℝ) := by
  have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 3 / 2 by norm_num) 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  linarith

private lemma minChromaticEdges_lt_upper {k : ℕ} (hk : 2 ≤ k) :
    (Hypergraph.minChromaticEdges k 3).toNat < k ^ 2 * 2 ^ (k + 1) := by
  classical
  let N := 2 * k ^ 2
  let M := 3 * k ^ 2 * 2 ^ (k - 1)
  have hMlt : M < k ^ 2 * 2 ^ (k + 1) := by
    have hM1 : M = 3 * (k ^ 2 * 2 ^ (k - 1)) := by dsimp only [M]; ring
    have h1 : k ^ 2 * 2 ^ (k + 1) = 4 * (k ^ 2 * 2 ^ (k - 1)) := by
      have hpow : 2 ^ (k + 1) = 4 * 2 ^ (k - 1) := by
        have : k + 1 = (k - 1) + 2 := by omega
        rw [this, pow_add]; ring
      rw [hpow]; ring
    have hpos : 0 < k ^ 2 * 2 ^ (k - 1) := by positivity
    omega
  let E : Finset (Finset (Fin N)) := (Finset.univ : Finset (Fin N)).powersetCard k
  have hEcard : E.card = N.choose k := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hEpos : 0 < E.card := by
    rw [hEcard]
    apply Nat.choose_pos
    dsimp only [N]
    nlinarith
  let mono : (Fin N → Fin 2) → Finset (Finset (Fin N)) := fun c =>
    E.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, c x = c y)
  have hmono_ge : ∀ c : Fin N → Fin 2, 2 * (k ^ 2).choose k ≤ (mono c).card := by
    intro c
    let S0 := Finset.univ.filter (fun v : Fin N => c v = 0)
    let S1 := Finset.univ.filter (fun v : Fin N => c v = 1)
    have hsum : S0.card + S1.card = 2 * k ^ 2 := by
      have hunion : S0 ∪ S1 = Finset.univ := by
        ext v
        simp only [S0, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact fin2_cases (c v)
      have hdisj : Disjoint S0 S1 := by
        rw [Finset.disjoint_left]
        intro v hv0 hv1
        simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and] at hv0 hv1
        rw [hv0] at hv1
        exact absurd hv1 (by decide)
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    have hsub0 : S0.powersetCard k ⊆ mono c := by
      intro e he
      rw [Finset.mem_powersetCard] at he
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e, he.2⟩, ?_⟩
      intro x hx y hy
      have hx0 := (Finset.mem_filter.mp (he.1 hx)).2
      have hy0 := (Finset.mem_filter.mp (he.1 hy)).2
      exact hx0.trans hy0.symm
    have hsub1 : S1.powersetCard k ⊆ mono c := by
      intro e he
      rw [Finset.mem_powersetCard] at he
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e, he.2⟩, ?_⟩
      intro x hx y hy
      have hx1 := (Finset.mem_filter.mp (he.1 hx)).2
      have hy1 := (Finset.mem_filter.mp (he.1 hy)).2
      exact hx1.trans hy1.symm
    have hdisjP : Disjoint (S0.powersetCard k) (S1.powersetCard k) := by
      rw [Finset.disjoint_left]
      intro e he0 he1
      rw [Finset.mem_powersetCard] at he0 he1
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
      have hx0 := (Finset.mem_filter.mp (he0.1 hx)).2
      have hx1 := (Finset.mem_filter.mp (he1.1 hx)).2
      rw [hx0] at hx1
      exact absurd hx1 (by decide)
    have hle := Finset.card_le_card (Finset.union_subset hsub0 hsub1)
    rw [Finset.card_union_of_disjoint hdisjP, Finset.card_powersetCard, Finset.card_powersetCard] at hle
    exact (choose_add_choose_ge (by omega) S0.card S1.card hsum).trans hle
  let good : (Fin N → Fin 2) → Finset (Fin M → E) := fun c =>
    Finset.univ.filter (fun f => ∀ i : Fin M, (f i).1 ∉ mono c)
  have hgood_card : ∀ c : Fin N → Fin 2, (good c).card = (E.card - (mono c).card) ^ M := by
    intro c
    let allowed : Finset E := Finset.univ.filter (fun e : E => e.1 ∉ mono c)
    have heq : good c = Fintype.piFinset (fun _ : Fin M => allowed) := by
      ext f
      simp [good, allowed, Fintype.mem_piFinset]
    rw [heq, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    have hbij : allowed.card = (E \ mono c).card := by
      apply Finset.card_bij (fun e _ => e.1)
      · intro e he
        exact Finset.mem_sdiff.mpr ⟨e.2, (Finset.mem_filter.mp he).2⟩
      · intro e1 _ e2 _ h; exact Subtype.ext h
      · intro e he
        rw [Finset.mem_sdiff] at he
        exact ⟨⟨e, he.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.2⟩, rfl⟩
    rw [hbij, Finset.card_sdiff_of_subset (Finset.filter_subset _ E)]
  have hfrac_lt : ∀ c : Fin N → Fin 2,
      ((E.card - (mono c).card : ℕ) : ℝ) < (E.card : ℝ) * (1 - (1 : ℝ) / (2 ^ k : ℝ)) := by
    intro c
    have hle_E : (mono c).card ≤ E.card := Finset.card_le_card (Finset.filter_subset _ E)
    rw [Nat.cast_sub hle_E]
    have h2 : (2 * ((k ^ 2).choose k : ℝ)) ≤ ((mono c).card : ℝ) := by
      exact_mod_cast hmono_ge c
    have hgt := two_mul_choose_gt_div_pow hk
    have hE' : (E.card : ℝ) = ((2 * k ^ 2).choose k : ℝ) := by exact_mod_cast hEcard
    rw [hE']
    have hpow_pos : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
    have hdiv : ((2 * k ^ 2).choose k : ℝ) / (2 ^ k : ℝ) < 2 * ((k ^ 2).choose k : ℝ) := by
      rw [div_lt_iff₀ hpow_pos]; linarith
    have : ((2 * k ^ 2).choose k : ℝ) * (1 - 1 / (2 ^ k : ℝ)) =
        ((2 * k ^ 2).choose k : ℝ) - ((2 * k ^ 2).choose k : ℝ) / (2 ^ k : ℝ) := by ring
    linarith
  have hprob_le : (2 ^ N : ℝ) * (1 - (1 : ℝ) / (2 ^ k : ℝ)) ^ M ≤ 1 := by
    have h1 : 1 - (1 : ℝ) / (2 ^ k : ℝ) ≤ Real.exp (-(1 / (2 ^ k : ℝ))) := by
      have := Real.add_one_le_exp (-(1 / (2 ^ k : ℝ)))
      linarith
    have h0 : 0 ≤ 1 - (1 : ℝ) / (2 ^ k : ℝ) := by
      have : (1 : ℝ) ≤ (2 ^ k : ℝ) := by exact_mod_cast Nat.one_le_pow k 2 (by omega)
      rw [sub_nonneg, div_le_one (by positivity)]
      exact this
    have hpow1 : (1 - (1 : ℝ) / (2 ^ k : ℝ)) ^ M ≤ Real.exp (-(M : ℝ) / (2 ^ k : ℝ)) := by
      calc (1 - (1 : ℝ) / (2 ^ k : ℝ)) ^ M
          ≤ (Real.exp (-(1 / (2 ^ k : ℝ)))) ^ M := pow_le_pow_left₀ h0 h1 M
        _ = Real.exp ((M : ℝ) * (-(1 / (2 ^ k : ℝ)))) := by rw [← Real.exp_nat_mul]
        _ = Real.exp (-(M : ℝ) / (2 ^ k : ℝ)) := by ring_nf
    have hM_div : (M : ℝ) / (2 ^ k : ℝ) = (3 / 2 : ℝ) * (k ^ 2 : ℝ) := by
      have h2k : (2 ^ k : ℝ) = 2 * (2 ^ (k - 1) : ℝ) := by
        have hk1 : k = (k - 1) + 1 := by omega
        conv_lhs => rw [hk1, pow_succ']
      have hpos' : (2 ^ (k - 1) : ℝ) ≠ 0 := by positivity
      simp only [M, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
      rw [h2k]
      field_simp [hpos']
    have h2N : (2 ^ N : ℝ) = (4 : ℝ) ^ (k ^ 2) := by
      simp only [N, pow_mul]
      norm_num
    calc (2 ^ N : ℝ) * (1 - (1 : ℝ) / (2 ^ k : ℝ)) ^ M
        ≤ (2 ^ N : ℝ) * Real.exp (-(M : ℝ) / (2 ^ k : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow1 (by positivity)
      _ = (4 : ℝ) ^ (k ^ 2) * Real.exp (-((k ^ 2 : ℕ) : ℝ) * (3 / 2 : ℝ)) := by
          rw [h2N, neg_div, hM_div, Nat.cast_pow]; ring_nf
      _ = (4 : ℝ) ^ (k ^ 2) * (Real.exp (-(3 / 2 : ℝ))) ^ (k ^ 2) := by
          rw [← Real.exp_nat_mul]; ring_nf
      _ = (4 * Real.exp (-(3 / 2 : ℝ))) ^ (k ^ 2) := by rw [← mul_pow]
      _ ≤ 1 ^ (k ^ 2) := by
          apply pow_le_pow_left₀ (by positivity)
          rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
          exact four_le_exp_three_halves
      _ = 1 := one_pow _
  have hsum_lt : ((Finset.univ.biUnion good).card : ℝ) < ((Fintype.card (Fin M → E)) : ℝ) := by
    have hMpos : 0 < M := by positivity
    calc ((Finset.univ.biUnion good).card : ℝ)
        ≤ (∑ c : Fin N → Fin 2, (good c).card : ℕ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ = ∑ c : Fin N → Fin 2, (((E.card - (mono c).card : ℕ) : ℝ) ^ M) := by
          push_cast
          apply Finset.sum_congr rfl
          intro c _
          rw [hgood_card c, Nat.cast_pow]
      _ < ∑ _c : Fin N → Fin 2, ((E.card : ℝ) * (1 - (1 : ℝ) / (2 ^ k : ℝ))) ^ M := by
          apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
          intro c _
          exact pow_lt_pow_left₀ (hfrac_lt c) (Nat.cast_nonneg _) (ne_of_gt hMpos)
      _ = (2 ^ N : ℝ) * ((E.card : ℝ) ^ M * (1 - (1 : ℝ) / (2 ^ k : ℝ)) ^ M) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul, mul_pow]
          push_cast; rfl
      _ = (E.card : ℝ) ^ M * ((2 ^ N : ℝ) * (1 - (1 : ℝ) / (2 ^ k : ℝ)) ^ M) := by ring
      _ ≤ (E.card : ℝ) ^ M * 1 := mul_le_mul_of_nonneg_left hprob_le (by positivity)
      _ = ((Fintype.card (Fin M → E)) : ℝ) := by
          rw [mul_one, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, Nat.cast_pow]
  have hcard_lt : (Finset.univ.biUnion good).card < Fintype.card (Fin M → E) := by
    exact_mod_cast hsum_lt
  have hex : ∃ f : Fin M → E, f ∉ Finset.univ.biUnion good := by
    by_contra hall
    push Not at hall
    have hcov : Finset.univ ⊆ Finset.univ.biUnion good := fun f _ => hall f
    have := Finset.card_le_card hcov
    rw [Finset.card_univ] at this
    omega
  obtain ⟨f, hf⟩ := hex
  let H : Finset (Finset (Fin N)) := Finset.univ.image (fun i : Fin M => (f i).1)
  have hHU : H.IsUniform k := by
    intro e he
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    exact (Finset.mem_powersetCard.mp (f i).2).2
  have hHcard : H.card ≤ M := by
    calc H.card ≤ (Finset.univ : Finset (Fin M)).card := Finset.card_image_le
      _ = M := by simp
  have hHnot : ¬ H.HypergraphColorable 2 := by
    rintro ⟨c, hc⟩
    apply hf
    refine Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, Finset.mem_filter.mpr ⟨Finset.mem_univ f, ?_⟩⟩
    intro i hmono
    have hmon := (Finset.mem_filter.mp hmono).2
    obtain ⟨x, hx, y, hy, hxy⟩ := hc (f i).1 (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    exact hxy (hmon x hx y hy)
  exact lt_of_le_of_lt (((minChromaticEdges_spec hk).2 N H hHU hHnot).trans hHcard) hMlt

theorem erdos_629.variants.ert_bounds (k : ℕ) (hk : 1 ≤ k) :
    2 ^ (k - 1) < n k ∧ n k < k ^ 2 * 2 ^ (k + 2) := by
  by_cases hk1 : k = 1
  · subst hk1
    rw [n_one]
    omega
  · have hk2 : 2 ≤ k := by omega
    have hpb := erdos_629.variants.property_b k hk2
    constructor
    · obtain ⟨⟨N, H, hU, hC, hcard⟩, _⟩ := minChromaticEdges_spec hk2
      have hgt : 2 ^ (k - 1) < H.card := by
        by_contra hle
        push Not at hle
        exact hC.2 2 (by omega) (two_colorable_of_card_le_pow hk2 hU hle)
      omega
    · have hup := minChromaticEdges_lt_upper hk2
      have hpow : k ^ 2 * 2 ^ (k + 2) = 2 * (k ^ 2 * 2 ^ (k + 1)) := by
        rw [pow_succ]; ring
      omega

/-! ### Hanson–MacGillivray–Toft recursion (`erdos_629.variants.hmt_recursion`) -/

private def bitParity {k : ℕ} (s : Fin k → Bool) : ZMod 2 :=
  ∑ i : Fin k, if s i then 1 else 0

private lemma bitParity_update_not {k : ℕ} (s : Fin k → Bool) (j : Fin k) :
    bitParity (Function.update s j (!s j)) = bitParity s + 1 := by
  unfold bitParity
  have h1 : ∀ i : Fin k,
      (if Function.update s j (!s j) i then (1 : ZMod 2) else 0) =
        (if s i then 1 else 0) + (if i = j then 1 else 0) := by
    intro i
    by_cases hij : i = j
    · subst hij
      simp only [Function.update_self, ↓reduceIte]
      cases s i <;> rfl
    · simp [hij]
  simp_rw [h1]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

private lemma bitParity_comp {k : ℕ} (s : Fin k → Bool) :
    bitParity (fun i => !s i) = bitParity s + (k : ZMod 2) := by
  unfold bitParity
  have h1 : ∀ i : Fin k, (if !s i then (1 : ZMod 2) else 0) = (if s i then 1 else 0) + 1 := by
    intro i; cases s i <;> rfl
  simp_rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]

private def extParity {k : ℕ} (p : ZMod 2) (t : Fin (k - 1) → Bool) : Fin k → Bool :=
  let rem : ZMod 2 := p + ∑ j : Fin (k - 1), if t j then 1 else 0
  fun i => if hi : i.val < k - 1 then t ⟨i.val, hi⟩ else decide (rem = 1)

private lemma zmod2_decide_eq_one (x : ZMod 2) :
    (if decide (x = 1) then (1 : ZMod 2) else 0) = x := by
  rcases zmod2_cases x with rfl | rfl <;> rfl

private lemma bitParity_split {k : ℕ} (hk : 1 ≤ k) (s : Fin k → Bool) :
    bitParity s =
      (if s ⟨k - 1, by omega⟩ then (1 : ZMod 2) else 0) +
      ∑ j : Fin (k - 1), (if s ⟨j.val, by omega⟩ then (1 : ZMod 2) else 0) := by
  unfold bitParity
  let last : Fin k := ⟨k - 1, by omega⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last)]
  congr 1
  symm
  apply Finset.sum_bij (fun j _ => (⟨j.val, by omega⟩ : Fin k))
  · intro j _
    refine Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_univ _⟩
    have hv : j.val = k - 1 := congrArg (Fin.val (n := k)) h
    have hj := j.isLt
    omega
  · intro j₁ _ j₂ _ h
    exact Fin.ext (congrArg (Fin.val (n := k)) h)
  · intro i hi
    have hne : i ≠ last := (Finset.mem_erase.mp hi).1
    have hlt : i.val < k - 1 := by
      have hi' := i.isLt
      have hne' : i.val ≠ k - 1 := fun h => hne (Fin.ext h)
      omega
    exact ⟨⟨i.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro j _; rfl

private lemma bitParity_extParity {k : ℕ} (hk : 1 ≤ k) (p : ZMod 2) (t : Fin (k - 1) → Bool) :
    bitParity (extParity p t) = p := by
  rw [bitParity_split hk]
  have hlast : extParity p t ⟨k - 1, by omega⟩ =
      decide (p + ∑ j : Fin (k - 1), (if t j then (1 : ZMod 2) else 0) = 1) := by
    simp [extParity]
  have hinit : ∀ j : Fin (k - 1), extParity p t ⟨j.val, by omega⟩ = t j := fun j => by
    simp [extParity, j.isLt]
  simp_rw [hlast, hinit, zmod2_decide_eq_one]
  rw [add_assoc, zmod2_add_self, add_zero]

private lemma eq_extParity_of_bitParity {k : ℕ} (hk : 1 ≤ k) {p : ZMod 2} {s : Fin k → Bool}
    (hp : bitParity s = p) :
    s = extParity p (fun j : Fin (k - 1) => s ⟨j.val, by omega⟩) := by
  funext i
  by_cases hi : i.val < k - 1
  · simp [extParity, hi]
  · have hi_lt := i.isLt
    have hi_eq : i = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hi_eq]
    simp only [extParity, lt_irrefl, ↓reduceDIte]
    rw [bitParity_split hk] at hp
    generalize ∑ j : Fin (k - 1), (if s ⟨j.val, by omega⟩ then (1 : ZMod 2) else 0) = S at hp ⊢
    cases hsb : s ⟨k - 1, by omega⟩ <;> rw [hsb] at hp <;>
      rcases zmod2_cases p with rfl | rfl <;> rcases zmod2_cases S with rfl | rfl <;>
      first | rfl | exact absurd hp (by decide)

theorem erdos_629.variants.hmt_recursion (k : ℕ) (hk : 2 ≤ k) :
    n k ≤ k * n (k - 2) + 2 ^ k := by
  classical
  have hk1 : 1 ≤ k := by omega
  obtain ⟨G₀, ⟨col₀⟩, hnot₀⟩ := n_spec (k - 2)
  unfold SimpleGraph.IsKChoosable at hnot₀
  push Not at hnot₀
  obtain ⟨L₀, hL₀card, hnoC₀⟩ := hnot₀
  let B : ℕ := (Finset.univ.biUnion L₀).sup id + 1
  have hL₀_lt : ∀ v c, c ∈ L₀ v → c < B := by
    intro v c hc
    have hmem : c ∈ Finset.univ.biUnion L₀ := Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, hc⟩
    have hle : c ≤ (Finset.univ.biUnion L₀).sup id := Finset.le_sup (f := id) hmem
    omega
  let fresh : Fin k → Bool → ℕ := fun i b => B + 2 * i.val + if b then 1 else 0
  have hfresh_ge : ∀ i b, B ≤ fresh i b := fun i b => by simp [fresh]; omega
  have hfresh_not_mem : ∀ v i b, fresh i b ∉ L₀ v := fun v i b h =>
    absurd (hL₀_lt v _ h) (not_lt_of_ge (hfresh_ge i b))
  have hfresh_inj : ∀ i₁ b₁ i₂ b₂, fresh i₁ b₁ = fresh i₂ b₂ → i₁ = i₂ ∧ b₁ = b₂ := by
    intro i₁ b₁ i₂ b₂ h
    simp only [fresh] at h
    cases b₁ <;> cases b₂ <;> simp only [↓reduceIte, Bool.false_eq_true] at h
    · exact ⟨Fin.ext (by omega), rfl⟩
    · omega
    · omega
    · exact ⟨Fin.ext (by omega), rfl⟩
  let V := (Fin k × Fin (n (k - 2))) ⊕ (Fin 2 × (Fin (k - 1) → Bool))
  let side : V → Fin 2 := fun u =>
    match u with
    | Sum.inl (_, v) => col₀ v
    | Sum.inr (b, _) => b
  let G : SimpleGraph V := {
    Adj := fun u v => side u ≠ side v
    symm := ⟨fun _ _ h => h.symm⟩
    loopless := ⟨fun _ h => h rfl⟩
  }
  have hGcol : G.Colorable 2 := ⟨SimpleGraph.Coloring.mk side (fun h => h)⟩
  let targetP : Fin 2 → ZMod 2 := fun b => if b = 0 then 0 else (k : ZMod 2) + 1
  let L : V → Finset ℕ := fun u =>
    match u with
    | Sum.inl (i, v) => insert (fresh i false) (insert (fresh i true) (L₀ v))
    | Sum.inr (b, t) => Finset.univ.image (fun i : Fin k => fresh i (extParity (targetP b) t i))
  have hLcard : ∀ u, (L u).card = k := by
    intro u
    cases u with
    | inl iv =>
      rcases iv with ⟨i, v⟩
      have h1 : fresh i true ∉ L₀ v := hfresh_not_mem v i true
      have h2 : fresh i false ∉ insert (fresh i true) (L₀ v) := by
        rw [Finset.mem_insert]
        push Not
        exact ⟨fun h => absurd (hfresh_inj i false i true h).2 (by decide), hfresh_not_mem v i false⟩
      dsimp only [L]
      rw [Finset.card_insert_of_notMem h2, Finset.card_insert_of_notMem h1, hL₀card v]
      omega
    | inr bt =>
      rcases bt with ⟨b, t⟩
      dsimp only [L]
      rw [Finset.card_image_of_injective]
      · simp
      · intro i₁ i₂ h
        exact (hfresh_inj _ _ _ _ h).1
  have hnot : ¬ G.IsKChoosable k := by
    intro hch
    obtain ⟨C, hC⟩ := hch L hLcard
    let S : Fin 2 → Finset ℕ := fun b =>
      (Finset.univ.filter (fun u : V => side u = b)).image C
    have hdisj : Disjoint (S 0) (S 1) := by
      rw [Finset.disjoint_left]
      intro c hc0 hc1
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hc0
      obtain ⟨v, hv, hcv⟩ := Finset.mem_image.mp hc1
      have hsu : side u = 0 := (Finset.mem_filter.mp hu).2
      have hsv : side v = 1 := (Finset.mem_filter.mp hv).2
      have hadj : G.Adj u v := by simp [G, hsu, hsv]
      exact C.valid hadj hcv.symm
    have hdisj_ne : ∀ b₁ b₂ : Fin 2, b₁ ≠ b₂ → Disjoint (S b₁) (S b₂) := by
      intro b₁ b₂ hne
      rcases fin2_cases b₁ with rfl | rfl <;> rcases fin2_cases b₂ with rfl | rfl
      · exact (hne rfl).elim
      · exact hdisj
      · exact hdisj.symm
      · exact (hne rfl).elim
    have hv₀ : ∃ v₀ : Fin (n (k - 2)), ∀ c ∈ L₀ v₀, c ∉ S (col₀ v₀) := by
      by_contra hall
      push Not at hall
      choose C₀ hC₀mem hC₀S using hall
      let colC₀ : G₀.Coloring ℕ := SimpleGraph.Coloring.mk C₀ (by
        intro u v hadj heq
        have hcolne : col₀ u ≠ col₀ v := col₀.valid hadj
        have hduv := hdisj_ne (col₀ u) (col₀ v) hcolne
        rw [Finset.disjoint_left] at hduv
        exact hduv (hC₀S u) (heq ▸ hC₀S v))
      obtain ⟨v, hv⟩ := hnoC₀ colC₀
      exact hv (hC₀mem v)
    obtain ⟨v₀, hv₀⟩ := hv₀
    let b₀ : Fin 2 := col₀ v₀
    let b₁ : Fin 2 := 1 - b₀
    have hbne : b₀ ≠ b₁ := by
      dsimp only [b₁]
      rcases fin2_cases b₀ with h | h <;> rw [h] <;> decide
    have htp_sum : targetP b₀ + targetP b₁ = (k : ZMod 2) + 1 := by
      dsimp only [b₁, targetP]
      rcases fin2_cases b₀ with h | h <;> rw [h] <;> simp
    have hs_ex : ∀ i : Fin k, ∃ bi : Bool, fresh i bi ∈ S b₀ := by
      intro i
      let u : V := Sum.inl (i, v₀)
      have hCuS : C u ∈ S b₀ := Finset.mem_image.mpr
        ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩, rfl⟩
      have hCuL : C u ∈ L u := hC u
      dsimp only [u, L] at hCuL
      rw [Finset.mem_insert, Finset.mem_insert] at hCuL
      rcases hCuL with hfalse | htrue | hL0
      · exact ⟨false, hfalse ▸ hCuS⟩
      · exact ⟨true, htrue ▸ hCuS⟩
      · exact False.elim (hv₀ (C u) hL0 hCuS)
    choose s hs using hs_ex
    have hblock : ∀ (b b' : Fin 2) (_ : b ≠ b') (r : Fin k → Bool),
        bitParity r = targetP b → (∀ i, fresh i (r i) ∈ S b') → False := by
      intro b b' hne r hpr hrS
      let t : Fin (k - 1) → Bool := fun j => r ⟨j.val, by omega⟩
      have hreq : r = extParity (targetP b) t := eq_extParity_of_bitParity hk1 hpr
      let u : V := Sum.inr (b, t)
      have hCuS : C u ∈ S b := Finset.mem_image.mpr
        ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩, rfl⟩
      have hCuL : C u ∈ L u := hC u
      dsimp only [u, L] at hCuL
      rw [Finset.mem_image] at hCuL
      obtain ⟨i, _, hi⟩ := hCuL
      have hCuS' : C u ∈ S b' := by
        rw [← hi, ← hreq]
        exact hrS i
      exact (Finset.disjoint_left.mp (hdisj_ne b b' hne)) hCuS hCuS'
    by_cases hp : bitParity s = targetP b₁
    · exact hblock b₁ b₀ hbne.symm s hp hs
    · have hp1 : bitParity s = targetP b₁ + 1 := by
        rcases zmod2_cases (bitParity s) with h0 | h1 <;>
          rcases zmod2_cases (targetP b₁) with t0 | t1 <;>
          (simp_all; try rfl)
      have hcompS : ∀ j : Fin k, fresh j (!s j) ∈ S b₁ := by
        intro j
        let sj := Function.update s j (!s j)
        have hpsj : bitParity sj = targetP b₁ := by
          rw [bitParity_update_not, hp1, add_assoc, zmod2_add_self, add_zero]
        let t : Fin (k - 1) → Bool := fun i => sj ⟨i.val, by omega⟩
        have hsjeq : sj = extParity (targetP b₁) t := eq_extParity_of_bitParity hk1 hpsj
        let u : V := Sum.inr (b₁, t)
        have hCuS : C u ∈ S b₁ := Finset.mem_image.mpr
          ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩, rfl⟩
        have hCuL : C u ∈ L u := hC u
        dsimp only [u, L] at hCuL
        rw [Finset.mem_image] at hCuL
        obtain ⟨i, _, hi⟩ := hCuL
        rw [← hsjeq] at hi
        by_cases hij : i = j
        · subst hij
          simp only [sj, Function.update_self] at hi
          exact hi ▸ hCuS
        · simp only [sj, Function.update_of_ne hij] at hi
          have hCuS0 : C u ∈ S b₀ := hi ▸ hs i
          exact False.elim ((Finset.disjoint_left.mp (hdisj_ne b₀ b₁ hbne)) hCuS0 hCuS)
      have hpcomp : bitParity (fun i => !s i) = targetP b₀ := by
        rw [bitParity_comp, hp1]
        have h1 : targetP b₁ + 1 + (k : ZMod 2) = targetP b₁ + ((k : ZMod 2) + 1) := by ring
        rw [h1, ← htp_sum, add_comm (targetP b₀), ← add_assoc, zmod2_add_self, zero_add]
      exact hblock b₀ b₁ hbne (fun i => !s i) hpcomp hcompS
  have hcardV : Fintype.card V = k * n (k - 2) + 2 ^ k := by
    simp only [V, Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool]
    have hpow : 2 * 2 ^ (k - 1) = 2 ^ k := by
      have : k = (k - 1) + 1 := by omega
      conv_rhs => rw [this, pow_succ']
    omega
  rw [← hcardV]
  exact n_le_of_not_isKChoosable G k hGcol hnot

/-! ### Radhakrishnan–Srinivasan lower bound (`erdos_629.variants.radhakrishnan_srinivasan`) -/

private def ltW {N Q : ℕ} (w : Fin N → Fin Q) (u v : Fin N) : Prop :=
  (w u).val < (w v).val ∨ ((w u).val = (w v).val ∧ u.val < v.val)

private instance instDecidableRelLtW {N Q : ℕ} (w : Fin N → Fin Q) :
    DecidableRel (ltW w) := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

private lemma ltW_irrefl {N Q : ℕ} (w : Fin N → Fin Q) (u : Fin N) : ¬ ltW w u u := by
  unfold ltW; omega

private lemma ltW_trans {N Q : ℕ} (w : Fin N → Fin Q) {u v z : Fin N}
    (h1 : ltW w u v) (h2 : ltW w v z) : ltW w u z := by
  unfold ltW at *; omega

private lemma ltW_trichotomy {N Q : ℕ} (w : Fin N → Fin Q) {u v : Fin N} (hne : u ≠ v) :
    ltW w u v ∨ ltW w v u := by
  have hval : u.val ≠ v.val := fun h => hne (Fin.ext h)
  unfold ltW; omega

private lemma le_of_ltW {N Q : ℕ} (w : Fin N → Fin Q) {u v : Fin N} (h : ltW w u v) :
    (w u).val ≤ (w v).val := by
  unfold ltW at h; omega

private def rankW {N Q : ℕ} (w : Fin N → Fin Q) (v : Fin N) : ℕ :=
  (Finset.univ.filter (fun u : Fin N => ltW w u v)).card

private lemma rankW_lt_of_ltW {N Q : ℕ} (w : Fin N → Fin Q) {u v : Fin N} (h : ltW w u v) :
    rankW w u < rankW w v := by
  unfold rankW
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩, ?_⟩
    simp [ltW_irrefl]
  · intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, ltW_trans w (Finset.mem_filter.mp hx).2 h⟩

private lemma rankW_lt_card {N Q : ℕ} (w : Fin N → Fin Q) (v : Fin N) :
    rankW w v < N := by
  unfold rankW
  have hsub : Finset.univ.filter (fun u : Fin N => ltW w u v) ⊂ Finset.univ := by
    rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
    exact ⟨v, Finset.mem_univ v, by simp [ltW_irrefl]⟩
  simpa using Finset.card_lt_card hsub

open scoped Classical in
private noncomputable def greedyColAux {N Q : ℕ} (H : Finset (Finset (Fin N)))
    (w : Fin N → Fin Q) : ℕ → Fin N → Fin 2
  | 0, _ => 0
  | r + 1, v =>
    if ∃ e ∈ H, v ∈ e ∧ ∀ u ∈ e, u ≠ v → ltW w u v ∧ greedyColAux H w r u = 0
    then 1 else 0

private lemma greedyColAux_eq_of_lt {N Q : ℕ} (H : Finset (Finset (Fin N)))
    (w : Fin N → Fin Q) : ∀ r₁ r₂ v, rankW w v < r₁ → rankW w v < r₂ →
    greedyColAux H w r₁ v = greedyColAux H w r₂ v := by
  intro r₁
  induction r₁ with
  | zero => intro _ _ h; omega
  | succ r₁ ih =>
    intro r₂ v h1 h2
    cases r₂ with
    | zero => omega
    | succ r₂ =>
      simp only [greedyColAux]
      congr 1
      apply propext
      constructor <;> rintro ⟨e, he, hv, hall⟩ <;> refine ⟨e, he, hv, fun u hu hne => ?_⟩
      · have ⟨hlt, h0⟩ := hall u hu hne
        have hr := rankW_lt_of_ltW w hlt
        exact ⟨hlt, (ih r₂ u (by omega) (by omega)) ▸ h0⟩
      · have ⟨hlt, h0⟩ := hall u hu hne
        have hr := rankW_lt_of_ltW w hlt
        exact ⟨hlt, (ih r₂ u (by omega) (by omega)).symm ▸ h0⟩

private noncomputable def greedyCol {N Q : ℕ} (H : Finset (Finset (Fin N)))
    (w : Fin N → Fin Q) (v : Fin N) : Fin 2 :=
  greedyColAux H w N v

private lemma greedyCol_eq_one_iff {N Q : ℕ} (H : Finset (Finset (Fin N)))
    (w : Fin N → Fin Q) (v : Fin N) :
    greedyCol H w v = 1 ↔
      ∃ e ∈ H, v ∈ e ∧ ∀ u ∈ e, u ≠ v → ltW w u v ∧ greedyCol H w u = 0 := by
  classical
  have hNpos : 0 < N := lt_of_le_of_lt (Nat.zero_le _) v.isLt
  have hN : N = (N - 1) + 1 := by omega
  have heq_step : greedyCol H w v = greedyColAux H w ((N - 1) + 1) v := by
    unfold greedyCol; rw [← hN]
  rw [heq_step]
  simp only [greedyColAux]
  have hiff : (∃ e ∈ H, v ∈ e ∧ ∀ u ∈ e, u ≠ v → ltW w u v ∧ greedyColAux H w (N - 1) u = 0) ↔
      (∃ e ∈ H, v ∈ e ∧ ∀ u ∈ e, u ≠ v → ltW w u v ∧ greedyCol H w u = 0) := by
    constructor <;> rintro ⟨e, he, hv, hall⟩ <;> refine ⟨e, he, hv, fun u hu hne => ?_⟩
    · have ⟨hlt, h0⟩ := hall u hu hne
      have hru : rankW w u < N - 1 := by
        have := rankW_lt_of_ltW w hlt
        have := rankW_lt_card w v
        omega
      exact ⟨hlt, by unfold greedyCol; rw [← greedyColAux_eq_of_lt H w (N - 1) N u hru (rankW_lt_card w u)]; exact h0⟩
    · have ⟨hlt, h0⟩ := hall u hu hne
      have hru : rankW w u < N - 1 := by
        have := rankW_lt_of_ltW w hlt
        have := rankW_lt_card w v
        omega
      exact ⟨hlt, by rw [greedyColAux_eq_of_lt H w (N - 1) N u hru (rankW_lt_card w u)]; exact h0⟩
  split_ifs with h
  · exact ⟨fun _ => hiff.mp h, fun _ => rfl⟩
  · exact ⟨fun h01 => absurd h01 (by decide), fun h' => absurd (hiff.mpr h') h⟩

private lemma greedyCol_no_all_zero {N Q : ℕ} {H : Finset (Finset (Fin N))}
    (w : Fin N → Fin Q) {e : Finset (Fin N)} (he : e ∈ H) (hne : e.Nonempty) :
    ∃ u ∈ e, greedyCol H w u = 1 := by
  obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image e (rankW w) hne
  by_contra hall
  push Not at hall
  have hzero : ∀ u ∈ e, greedyCol H w u = 0 := fun u hu => by
    rcases fin2_cases (greedyCol H w u) with h0 | h1
    · exact h0
    · exact absurd h1 (hall u hu)
  have hv1 : greedyCol H w v = 1 := by
    rw [greedyCol_eq_one_iff]
    refine ⟨e, he, hv, fun u hu huv => ⟨?_, hzero u hu⟩⟩
    rcases ltW_trichotomy w huv with hlt | hgt
    · exact hlt
    · have := rankW_lt_of_ltW w hgt
      have := hmax u hu
      omega
  exact absurd hv1 (hall v hv)

private lemma greedyCol_conflict_of_not_proper {N Q : ℕ} {H : Finset (Finset (Fin N))}
    {k : ℕ} (hk : 1 ≤ k) (hU : H.IsUniform k) (w : Fin N → Fin Q)
    (hnot : ¬ H.IsProperHypergraphColoring (greedyCol H w)) :
    ∃ e ∈ H, ∃ f ∈ H, ∃ v : Fin N,
      e ∩ f = {v} ∧
      (∀ u ∈ e, (w u).val ≤ (w v).val) ∧
      (∀ u ∈ f, (w v).val ≤ (w u).val) := by
  unfold Finset.IsProperHypergraphColoring at hnot
  push Not at hnot
  obtain ⟨f, hfH, hmono⟩ := hnot
  have hfne : f.Nonempty := Finset.card_pos.mp (by rw [hU f hfH]; omega)
  obtain ⟨u1, hu1, hu1_one⟩ := greedyCol_no_all_zero w hfH hfne
  have hfall1 : ∀ u ∈ f, greedyCol H w u = 1 := fun u hu => by
    rw [hmono u hu u1 hu1, hu1_one]
  obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image f (rankW w) hfne
  have hv1 : greedyCol H w v = 1 := hfall1 v hv
  rw [greedyCol_eq_one_iff] at hv1
  obtain ⟨e, heH, hve, he_lt⟩ := hv1
  have hf_gt : ∀ u ∈ f, u ≠ v → ltW w v u := by
    intro u hu huv
    rcases ltW_trichotomy w huv with hlt | hgt
    · have := rankW_lt_of_ltW w hlt
      have := hmin u hu
      omega
    · exact hgt
  refine ⟨e, heH, f, hfH, v, ?_, ?_, ?_⟩
  · ext u
    simp only [Finset.mem_inter, Finset.mem_singleton]
    constructor
    · rintro ⟨hue, huf⟩
      by_contra huv
      have h1 := (he_lt u hue huv).1
      have h2 := hf_gt u huf huv
      exact ltW_irrefl w u (ltW_trans w h1 h2)
    · rintro rfl
      exact ⟨hve, hv⟩
  · intro u hu
    by_cases huv : u = v
    · subst huv; exact le_rfl
    · exact le_of_ltW w (he_lt u hu huv).1
  · intro u hu
    by_cases huv : u = v
    · subst huv; exact le_rfl
    · exact le_of_ltW w (hf_gt u hu huv)

private lemma card_fin_filter_Ico {Q a b : ℕ} (ha : a ≤ b) (hb : b ≤ Q) :
    (Finset.univ.filter (fun x : Fin Q => a ≤ x.val ∧ x.val < b)).card = b - a := by
  have hbij : (Finset.univ.filter (fun x : Fin Q => a ≤ x.val ∧ x.val < b)).card =
      (Finset.univ : Finset (Fin (b - a))).card := by
    symm
    apply Finset.card_bij (fun (i : Fin (b - a)) _ => (⟨a + i.val, by omega⟩ : Fin Q))
    · intro i _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩
    · intro i₁ _ i₂ _ h
      exact Fin.ext (by have := congrArg (Fin.val (n := Q)) h; dsimp at this; omega)
    · intro x hx
      have ⟨h1, h2⟩ := (Finset.mem_filter.mp hx).2
      refine ⟨⟨x.val - a, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
  rw [hbij, Finset.card_univ, Fintype.card_fin]

private lemma card_bad_tail_left {N Q k L : ℕ} (hLQ : L ≤ Q)
    {e : Finset (Fin N)} (he : e.card = k) :
    (Finset.univ.filter (fun w : Fin N → Fin Q => ∀ u ∈ e, (w u).val < L)).card =
      L ^ k * Q ^ (N - k) := by
  let S : Finset (Fin Q) := Finset.univ.filter (fun x : Fin Q => 0 ≤ x.val ∧ x.val < L)
  have hScard : S.card = L := by
    dsimp only [S]
    rw [card_fin_filter_Ico (Nat.zero_le L) hLQ]
    omega
  let A : Fin N → Finset (Fin Q) := fun u => if u ∈ e then S else Finset.univ
  have heq : Finset.univ.filter (fun w : Fin N → Fin Q => ∀ u ∈ e, (w u).val < L) =
      Fintype.piFinset A := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, A, S]
    constructor
    · intro h u
      split_ifs with hu
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _, h u hu⟩
      · exact Finset.mem_univ _
    · intro h u hu
      have := h u
      simp only [hu, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact this.2
  rw [heq, Fintype.card_piFinset, ← Finset.prod_sdiff (Finset.subset_univ e)]
  have h1 : (∏ u ∈ e, (A u).card) = L ^ k := by
    have : ∀ u ∈ e, (A u).card = L := fun u hu => by simp [A, hu, hScard]
    rw [Finset.prod_congr rfl this, Finset.prod_const, he]
  have h2 : (∏ u ∈ (Finset.univ \ e), (A u).card) = Q ^ (N - k) := by
    have : ∀ u ∈ (Finset.univ \ e), (A u).card = Q := fun u hu => by
      have hne : u ∉ e := (Finset.mem_sdiff.mp hu).2
      simp [A, hne]
    rw [Finset.prod_congr rfl this, Finset.prod_const,
      Finset.card_sdiff_of_subset (Finset.subset_univ e), Finset.card_univ, Fintype.card_fin, he]
  rw [h1, h2, mul_comm]

private lemma card_bad_tail_right {N Q k L : ℕ} (hLQ : L ≤ Q)
    {f : Finset (Fin N)} (hf : f.card = k) :
    (Finset.univ.filter (fun w : Fin N → Fin Q => ∀ u ∈ f, Q - L ≤ (w u).val)).card =
      L ^ k * Q ^ (N - k) := by
  let S : Finset (Fin Q) := Finset.univ.filter (fun x : Fin Q => Q - L ≤ x.val ∧ x.val < Q)
  have hScard : S.card = L := by
    dsimp only [S]
    rw [card_fin_filter_Ico (show Q - L ≤ Q by omega) le_rfl]
    omega
  let A : Fin N → Finset (Fin Q) := fun u => if u ∈ f then S else Finset.univ
  have heq : Finset.univ.filter (fun w : Fin N → Fin Q => ∀ u ∈ f, Q - L ≤ (w u).val) =
      Fintype.piFinset A := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, A, S]
    constructor
    · intro h u
      split_ifs with hu
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h u hu, (w u).isLt⟩
      · exact Finset.mem_univ _
    · intro h u hu
      have := h u
      simp only [hu, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact this.1
  rw [heq, Fintype.card_piFinset, ← Finset.prod_sdiff (Finset.subset_univ f)]
  have h1 : (∏ u ∈ f, (A u).card) = L ^ k := by
    have : ∀ u ∈ f, (A u).card = L := fun u hu => by simp [A, hu, hScard]
    rw [Finset.prod_congr rfl this, Finset.prod_const, hf]
  have h2 : (∏ u ∈ (Finset.univ \ f), (A u).card) = Q ^ (N - k) := by
    have : ∀ u ∈ (Finset.univ \ f), (A u).card = Q := fun u hu => by
      have hne : u ∉ f := (Finset.mem_sdiff.mp hu).2
      simp [A, hne]
    rw [Finset.prod_congr rfl this, Finset.prod_const,
      Finset.card_sdiff_of_subset (Finset.subset_univ f), Finset.card_univ, Fintype.card_fin, hf]
  rw [h1, h2, mul_comm]

private lemma card_bad_mid_fixed {N Q k t : ℕ} (ht : t < Q)
    {e f : Finset (Fin N)} (he : e.card = k) (hf : f.card = k)
    {v : Fin N} (hinter : e ∩ f = {v}) :
    (Finset.univ.filter (fun w : Fin N → Fin Q =>
      (w v).val = t ∧ (∀ u ∈ e, (w u).val ≤ t) ∧ (∀ u ∈ f, t ≤ (w u).val))).card =
      (t + 1) ^ (k - 1) * (Q - t) ^ (k - 1) * Q ^ (N - (2 * k - 1)) := by
  have hve : v ∈ e := (Finset.mem_inter.mp (hinter ▸ Finset.mem_singleton_self v)).1
  have hvf : v ∈ f := (Finset.mem_inter.mp (hinter ▸ Finset.mem_singleton_self v)).2
  let e' := e.erase v
  let f' := f.erase v
  have he'card : e'.card = k - 1 := by rw [Finset.card_erase_of_mem hve, he]
  have hf'card : f'.card = k - 1 := by rw [Finset.card_erase_of_mem hvf, hf]
  have hdisj_ef : Disjoint e' f' := by
    rw [Finset.disjoint_left]
    intro u hue huf
    have h1 := Finset.mem_erase.mp hue
    have h2 := Finset.mem_erase.mp huf
    have hint : u ∈ e ∩ f := Finset.mem_inter.mpr ⟨h1.2, h2.2⟩
    rw [hinter, Finset.mem_singleton] at hint
    exact h1.1 hint
  let Slo : Finset (Fin Q) := Finset.univ.filter (fun x : Fin Q => 0 ≤ x.val ∧ x.val < t + 1)
  let Shi : Finset (Fin Q) := Finset.univ.filter (fun x : Fin Q => t ≤ x.val ∧ x.val < Q)
  have hSlo : Slo.card = t + 1 := by
    dsimp only [Slo]
    rw [card_fin_filter_Ico (Nat.zero_le (t + 1)) (by omega : t + 1 ≤ Q)]
    omega
  have hShi : Shi.card = Q - t := card_fin_filter_Ico (by omega : t ≤ Q) le_rfl
  let A : Fin N → Finset (Fin Q) := fun u =>
    if u = v then {⟨t, ht⟩}
    else if u ∈ e' then Slo
    else if u ∈ f' then Shi
    else Finset.univ
  have heq : Finset.univ.filter (fun w : Fin N → Fin Q =>
      (w v).val = t ∧ (∀ u ∈ e, (w u).val ≤ t) ∧ (∀ u ∈ f, t ≤ (w u).val)) =
      Fintype.piFinset A := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · rintro ⟨hwv, hwe, hwf⟩ u
      simp only [A]
      split_ifs with h1 h2 h3
      · subst h1; exact Finset.mem_singleton.mpr (Fin.ext hwv)
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _,
          Nat.lt_succ_of_le (hwe u (Finset.mem_of_mem_erase h2))⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hwf u (Finset.mem_of_mem_erase h3), (w u).isLt⟩
      · exact Finset.mem_univ _
    · intro h
      have hv_mem := h v
      simp only [A, ↓reduceIte, Finset.mem_singleton] at hv_mem
      have hwv : (w v).val = t := congrArg Fin.val hv_mem
      refine ⟨hwv, ?_, ?_⟩
      · intro u hu
        by_cases huv : u = v
        · subst huv; omega
        · have hu' : u ∈ e' := Finset.mem_erase.mpr ⟨huv, hu⟩
          have hm := h u
          simp only [A, huv, hu', ↓reduceIte, Slo, Finset.mem_filter, Finset.mem_univ, true_and] at hm
          omega
      · intro u hu
        by_cases huv : u = v
        · subst huv; omega
        · have hu' : u ∈ f' := Finset.mem_erase.mpr ⟨huv, hu⟩
          have hne' : u ∉ e' := Finset.disjoint_right.mp hdisj_ef hu'
          have hm := h u
          simp only [A, huv, hne', hu', ↓reduceIte, Shi, Finset.mem_filter, Finset.mem_univ, true_and] at hm
          exact hm.1
  rw [heq, Fintype.card_piFinset]
  have hunion_eq : e ∪ f = insert v (e' ∪ f') := by
    ext u
    simp only [Finset.mem_union, Finset.mem_insert, e', f', Finset.mem_erase]
    constructor
    · rintro (hu | hu)
      · by_cases huv : u = v
        · exact Or.inl huv
        · exact Or.inr (Or.inl ⟨huv, hu⟩)
      · by_cases huv : u = v
        · exact Or.inl huv
        · exact Or.inr (Or.inr ⟨huv, hu⟩)
    · rintro (rfl | ⟨_, hu⟩ | ⟨_, hu⟩)
      · exact Or.inl hve
      · exact Or.inl hu
      · exact Or.inr hu
  have hv_not : v ∉ e' ∪ f' := by
    simp [e', f']
  have hunion_card : (e ∪ f).card = 2 * k - 1 := by
    have := Finset.card_union_add_card_inter e f
    rw [he, hf, hinter, Finset.card_singleton] at this
    omega
  rw [← Finset.prod_sdiff (Finset.subset_univ (e ∪ f))]
  have hrest : (∏ u ∈ (Finset.univ \ (e ∪ f)), (A u).card) = Q ^ (N - (2 * k - 1)) := by
    have hval : ∀ u ∈ (Finset.univ \ (e ∪ f)), (A u).card = Q := by
      intro u hu
      have hnot : u ∉ e ∪ f := (Finset.mem_sdiff.mp hu).2
      have h1 : u ≠ v := fun h => hnot (h ▸ Finset.mem_union_left f hve)
      have h2 : u ∉ e' := fun h => hnot (Finset.mem_union_left f (Finset.mem_of_mem_erase h))
      have h3 : u ∉ f' := fun h => hnot (Finset.mem_union_right e (Finset.mem_of_mem_erase h))
      simp [A, h1, h2, h3]
    rw [Finset.prod_congr rfl hval, Finset.prod_const,
      Finset.card_sdiff_of_subset (Finset.subset_univ (e ∪ f)), Finset.card_univ, Fintype.card_fin,
      hunion_card]
  have hcore : (∏ u ∈ (e ∪ f), (A u).card) = (t + 1) ^ (k - 1) * (Q - t) ^ (k - 1) := by
    rw [hunion_eq, Finset.prod_insert hv_not, Finset.prod_union hdisj_ef]
    have hv_card : (A v).card = 1 := by simp [A]
    have he'_prod : (∏ u ∈ e', (A u).card) = (t + 1) ^ (k - 1) := by
      have hval : ∀ u ∈ e', (A u).card = t + 1 := fun u hu => by
        have h1 : u ≠ v := (Finset.mem_erase.mp hu).1
        simp [A, h1, hu, hSlo]
      rw [Finset.prod_congr rfl hval, Finset.prod_const, he'card]
    have hf'_prod : (∏ u ∈ f', (A u).card) = (Q - t) ^ (k - 1) := by
      have hval : ∀ u ∈ f', (A u).card = Q - t := fun u hu => by
        have h1 : u ≠ v := (Finset.mem_erase.mp hu).1
        have h2 : u ∉ e' := Finset.disjoint_right.mp hdisj_ef hu
        simp [A, h1, h2, hu, hShi]
      rw [Finset.prod_congr rfl hval, Finset.prod_const, hf'card]
    rw [hv_card, one_mul, he'_prod, hf'_prod]
  rw [hrest, hcore, mul_comm]

private lemma cherkashin_kozik_two_colorable {N k : ℕ} (hk : 64 ≤ k)
    {H : Finset (Finset (Fin N))} (hU : H.IsUniform k)
    (hcard : (H.card : ℝ) < (1 / 5 : ℝ) * (2 ^ k : ℝ) * Real.sqrt ((k : ℝ) / Real.log (k : ℝ))) :
    H.HypergraphColorable 2 := by
  classical
  by_cases hH : H = ∅
  · rw [hH]; exact hypergraphColorable_empty 2 (by omega)
  have hHne : H.Nonempty := Finset.nonempty_iff_ne_empty.mpr hH
  obtain ⟨e₀, he₀⟩ := hHne
  have hkN : k ≤ N := by
    have := Finset.card_le_univ e₀
    rw [hU e₀ he₀, Fintype.card_fin] at this
    exact this
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hlog_gt2 : (2 : ℝ) < Real.log (k : ℝ) := by
    rw [Real.lt_log_iff_exp_lt hk_pos]
    have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    have hk64 : (64 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith [Real.exp_pos 1]
  have hlog_pos : 0 < Real.log (k : ℝ) := by linarith
  have hsqrt_log_ge1 : (1 : ℝ) ≤ Real.sqrt (Real.log (k : ℝ)) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  have hlog_le_sqrt : Real.log (k : ℝ) ≤ 2 * Real.sqrt (k : ℝ) := by
    have hsq : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt (le_of_lt hk_pos)
    have h1 : Real.log (Real.sqrt (k : ℝ)) ≤ Real.sqrt (k : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hk_pos)
    have h2 : Real.log (k : ℝ) = 2 * Real.log (Real.sqrt (k : ℝ)) := by
      rw [← hsq, Real.log_pow]; norm_num
    linarith
  have hsqrt_k_ge8 : (8 : ℝ) ≤ Real.sqrt (k : ℝ) := by
    have : (8 : ℝ) = Real.sqrt 64 := by
      rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [this]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hk)
  let p : ℝ := Real.log (k : ℝ) / (2 * (k : ℝ))
  have hp_pos : 0 < p := div_pos hlog_pos (by positivity)
  have hp_le : p ≤ 1 / 8 := by
    have hsqrt_pos : 0 < Real.sqrt (k : ℝ) := by linarith
    have hsq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt (le_of_lt hk_pos)
    have h1 : p ≤ 1 / Real.sqrt (k : ℝ) := by
      simp only [p]
      rw [div_le_div_iff₀ (by positivity) hsqrt_pos]
      nlinarith
    have h2 : 1 / Real.sqrt (k : ℝ) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ hsqrt_pos (by norm_num)]
      linarith
    exact h1.trans h2
  let Q : ℕ := 16 * k
  have hQ_pos : 0 < Q := by omega
  have hQ_real_pos : (0 : ℝ) < (Q : ℝ) := by positivity
  let L : ℕ := Nat.floor ((1 - p) / 2 * (Q : ℝ))
  have hL_nonneg : 0 ≤ (1 - p) / 2 * (Q : ℝ) := by nlinarith
  have hL_le_real : (L : ℝ) ≤ (1 - p) / 2 * (Q : ℝ) := Nat.floor_le hL_nonneg
  have hL_gt_real : (1 - p) / 2 * (Q : ℝ) < (L : ℝ) + 1 := Nat.lt_floor_add_one _
  have h2L_lt_Q : 2 * L < Q := by
    have : (2 * L : ℝ) < (Q : ℝ) := by nlinarith
    exact_mod_cast this
  have hLQ : L ≤ Q := by omega
  have hmid_div : ((Q - 2 * L : ℕ) : ℝ) / (Q : ℝ) ≤ 2 * p := by
    rw [div_le_iff₀ hQ_real_pos, Nat.cast_sub (by omega : 2 * L ≤ Q)]
    have h2L : ((2 * L : ℕ) : ℝ) = 2 * (L : ℝ) := by push_cast; ring
    rw [h2L]
    have h2_le : (2 : ℝ) ≤ p * (Q : ℝ) := by
      have : p * (Q : ℝ) = 8 * Real.log (k : ℝ) := by
        simp only [p, Q, Nat.cast_mul, Nat.cast_ofNat]
        field_simp [ne_of_gt hk_pos]
        ring
      linarith only [this, hlog_gt2]
    linarith only [hL_gt_real, h2_le]
  let Bad1 : Finset (Fin N → Fin Q) :=
    H.biUnion (fun e => Finset.univ.filter (fun w => ∀ u ∈ e, (w u).val < L))
  let Bad2 : Finset (Fin N → Fin Q) :=
    H.biUnion (fun f => Finset.univ.filter (fun w => ∀ u ∈ f, Q - L ≤ (w u).val))
  let pairs : Finset (Finset (Fin N) × Finset (Fin N)) :=
    (H ×ˢ H).filter (fun ef => (ef.1 ∩ ef.2).card = 1)
  let Bad3 : Finset (Fin N → Fin Q) :=
    pairs.biUnion (fun ef =>
      (Finset.Ico L (Q - L)).biUnion (fun t =>
        Finset.univ.filter (fun w : Fin N → Fin Q =>
          ∃ v : Fin N, ef.1 ∩ ef.2 = {v} ∧
            (w v).val = t ∧ (∀ u ∈ ef.1, (w u).val ≤ t) ∧ (∀ u ∈ ef.2, t ≤ (w u).val))))
  suffices hlt : ((Bad1 ∪ Bad2 ∪ Bad3).card : ℝ) < ((Q : ℝ) ^ N) by
    have hlt_nat : (Bad1 ∪ Bad2 ∪ Bad3).card < Fintype.card (Fin N → Fin Q) := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      exact_mod_cast hlt
    have hex : ∃ w : Fin N → Fin Q, w ∉ Bad1 ∪ Bad2 ∪ Bad3 := by
      by_contra hall
      push Not at hall
      have := Finset.card_le_card (show Finset.univ ⊆ Bad1 ∪ Bad2 ∪ Bad3 from fun w _ => hall w)
      rw [Finset.card_univ] at this
      omega
    obtain ⟨w, hw⟩ := hex
    refine ⟨greedyCol H w, ?_⟩
    by_contra hnot
    obtain ⟨e, heH, f, hfH, v, hinter, hwe, hwf⟩ :=
      greedyCol_conflict_of_not_proper (by omega) hU w hnot
    by_cases h1 : (w v).val < L
    · apply hw
      refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
      exact Finset.mem_biUnion.mpr ⟨e, heH, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun u hu => lt_of_le_of_lt (hwe u hu) h1⟩⟩
    · by_cases h2 : Q - L ≤ (w v).val
      · apply hw
        refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
        exact Finset.mem_biUnion.mpr ⟨f, hfH, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun u hu => le_trans h2 (hwf u hu)⟩⟩
      · apply hw
        refine Finset.mem_union_right _ ?_
        have hpair : (e, f) ∈ pairs :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨heH, hfH⟩, by rw [hinter]; simp⟩
        have ht_mem : (w v).val ∈ Finset.Ico L (Q - L) :=
          Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        exact Finset.mem_biUnion.mpr ⟨(e, f), hpair, Finset.mem_biUnion.mpr ⟨(w v).val, ht_mem,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hinter, rfl, hwe, hwf⟩⟩⟩
  have hQN_pos : (0 : ℝ) < (Q : ℝ) ^ N := by positivity
  rw [← div_lt_one hQN_pos]
  have hcard_union : ((Bad1 ∪ Bad2 ∪ Bad3).card : ℝ) ≤
      (Bad1.card : ℝ) + (Bad2.card : ℝ) + (Bad3.card : ℝ) := by
    have h1 := Finset.card_union_le (Bad1 ∪ Bad2) Bad3
    have h2 := Finset.card_union_le Bad1 Bad2
    exact_mod_cast (h1.trans (Nat.add_le_add_right h2 _))
  have hBad1 : (Bad1.card : ℝ) ≤ (H.card : ℝ) * (L : ℝ) ^ k * (Q : ℝ) ^ (N - k) := by
    have hnat : Bad1.card ≤ H.card * (L ^ k * Q ^ (N - k)) := by
      calc Bad1.card
          ≤ ∑ e ∈ H, (Finset.univ.filter (fun w : Fin N → Fin Q => ∀ u ∈ e, (w u).val < L)).card :=
            Finset.card_biUnion_le
        _ = ∑ _e ∈ H, (L ^ k * Q ^ (N - k)) := by
            apply Finset.sum_congr rfl
            intro e he
            exact card_bad_tail_left hLQ (hU e he)
        _ = H.card * (L ^ k * Q ^ (N - k)) := by simp
    have hreal : (Bad1.card : ℝ) ≤ (H.card : ℝ) * ((L : ℝ) ^ k * (Q : ℝ) ^ (N - k)) := by
      exact_mod_cast hnat
    linarith
  have hBad2 : (Bad2.card : ℝ) ≤ (H.card : ℝ) * (L : ℝ) ^ k * (Q : ℝ) ^ (N - k) := by
    have hnat : Bad2.card ≤ H.card * (L ^ k * Q ^ (N - k)) := by
      calc Bad2.card
          ≤ ∑ f ∈ H, (Finset.univ.filter (fun w : Fin N → Fin Q => ∀ u ∈ f, Q - L ≤ (w u).val)).card :=
            Finset.card_biUnion_le
        _ = ∑ _f ∈ H, (L ^ k * Q ^ (N - k)) := by
            apply Finset.sum_congr rfl
            intro f hf
            exact card_bad_tail_right hLQ (hU f hf)
        _ = H.card * (L ^ k * Q ^ (N - k)) := by simp
    have hreal : (Bad2.card : ℝ) ≤ (H.card : ℝ) * ((L : ℝ) ^ k * (Q : ℝ) ^ (N - k)) := by
      exact_mod_cast hnat
    linarith
  let A : ℝ := (H.card : ℝ) / (2 ^ k : ℝ)
  have hA_nonneg : 0 ≤ A := by positivity
  have hA_lt : A < (1 / 5 : ℝ) * Real.sqrt ((k : ℝ) / Real.log (k : ℝ)) := by
    simp only [A]
    rw [div_lt_iff₀ (by positivity)]
    have hcomm : (1 / 5 : ℝ) * Real.sqrt ((k : ℝ) / Real.log (k : ℝ)) * (2 ^ k : ℝ) =
        (1 / 5 : ℝ) * (2 ^ k : ℝ) * Real.sqrt ((k : ℝ) / Real.log (k : ℝ)) := by ring
    linarith
  have hexp_half : Real.exp (-(Real.log (k : ℝ)) / 2) = 1 / Real.sqrt (k : ℝ) := by
    have hlhs : 0 < Real.exp (-(Real.log (k : ℝ)) / 2) := Real.exp_pos _
    have hrhs : 0 < 1 / Real.sqrt (k : ℝ) := div_pos one_pos (Real.sqrt_pos.mpr hk_pos)
    have hsq : (Real.exp (-(Real.log (k : ℝ)) / 2)) ^ 2 = (1 / Real.sqrt (k : ℝ)) ^ 2 := by
      rw [sq, ← Real.exp_add, show -(Real.log (k : ℝ)) / 2 + -(Real.log (k : ℝ)) / 2 =
        -Real.log (k : ℝ) by ring, Real.exp_neg, Real.exp_log hk_pos,
        div_pow, one_pow, Real.sq_sqrt (le_of_lt hk_pos), one_div]
    nlinarith only [hlhs, hrhs, hsq]
  have htail_bound : ((Bad1.card : ℝ) + (Bad2.card : ℝ)) / (Q : ℝ) ^ N ≤ 2 / 5 := by
    have hpowQ : (Q : ℝ) ^ (N - k) / (Q : ℝ) ^ N = 1 / (Q : ℝ) ^ k := by
      have hsplit : (Q : ℝ) ^ N = (Q : ℝ) ^ (N - k) * (Q : ℝ) ^ k := by
        rw [← pow_add, Nat.sub_add_cancel hkN]
      rw [hsplit]
      field_simp [ne_of_gt hQ_real_pos]
    have hLQ_div : (L : ℝ) / (Q : ℝ) ≤ (1 - p) / 2 := by
      rw [div_le_iff₀ hQ_real_pos]; linarith
    have h1mp : (1 - p) ^ k ≤ 1 / Real.sqrt (k : ℝ) := by
      calc (1 - p) ^ k
          ≤ (Real.exp (-p)) ^ k := by
            apply pow_le_pow_left₀ (by linarith)
            have := Real.add_one_le_exp (-p)
            linarith
        _ = Real.exp ((k : ℝ) * (-p)) := by rw [← Real.exp_nat_mul]
        _ = Real.exp (-(Real.log (k : ℝ)) / 2) := by
            congr 1
            simp only [p]
            field_simp [ne_of_gt hk_pos]
        _ = 1 / Real.sqrt (k : ℝ) := hexp_half
    have hterm : ((Bad1.card : ℝ) + (Bad2.card : ℝ)) / (Q : ℝ) ^ N ≤
        2 * A * (1 / Real.sqrt (k : ℝ)) := by
      calc ((Bad1.card : ℝ) + (Bad2.card : ℝ)) / (Q : ℝ) ^ N
          ≤ (2 * ((H.card : ℝ) * (L : ℝ) ^ k * (Q : ℝ) ^ (N - k))) / (Q : ℝ) ^ N := by
            apply div_le_div_of_nonneg_right (by linarith) (le_of_lt hQN_pos)
        _ = 2 * (H.card : ℝ) * ((L : ℝ) / (Q : ℝ)) ^ k := by
            rw [div_pow]
            have : (2 * ((H.card : ℝ) * (L : ℝ) ^ k * (Q : ℝ) ^ (N - k))) / (Q : ℝ) ^ N =
                2 * (H.card : ℝ) * (L : ℝ) ^ k * ((Q : ℝ) ^ (N - k) / (Q : ℝ) ^ N) := by ring
            rw [this, hpowQ]; ring
        _ ≤ 2 * (H.card : ℝ) * ((1 - p) / 2) ^ k := by
            apply mul_le_mul_of_nonneg_left
            · exact pow_le_pow_left₀ (by positivity) hLQ_div k
            · positivity
        _ = 2 * A * (1 - p) ^ k := by
            simp only [A, div_pow]; ring
        _ ≤ 2 * A * (1 / Real.sqrt (k : ℝ)) := by
            apply mul_le_mul_of_nonneg_left h1mp (by positivity)
    have h2 : 2 * A * (1 / Real.sqrt (k : ℝ)) ≤ 2 / 5 := by
      have hsqrt_div : Real.sqrt ((k : ℝ) / Real.log (k : ℝ)) * (1 / Real.sqrt (k : ℝ)) =
          1 / Real.sqrt (Real.log (k : ℝ)) := by
        rw [Real.sqrt_div (le_of_lt hk_pos)]
        have hsk : Real.sqrt (k : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hk_pos)
        field_simp [hsk]
      have hA' : 2 * A * (1 / Real.sqrt (k : ℝ)) ≤
          2 * ((1 / 5 : ℝ) * Real.sqrt ((k : ℝ) / Real.log (k : ℝ))) * (1 / Real.sqrt (k : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith
      calc 2 * A * (1 / Real.sqrt (k : ℝ))
          ≤ 2 * ((1 / 5 : ℝ) * Real.sqrt ((k : ℝ) / Real.log (k : ℝ))) * (1 / Real.sqrt (k : ℝ)) := hA'
        _ = (2 / 5 : ℝ) * (Real.sqrt ((k : ℝ) / Real.log (k : ℝ)) * (1 / Real.sqrt (k : ℝ))) := by ring
        _ = (2 / 5 : ℝ) * (1 / Real.sqrt (Real.log (k : ℝ))) := by rw [hsqrt_div]
        _ ≤ (2 / 5 : ℝ) * 1 := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            rw [div_le_one (by linarith)]
            exact hsqrt_log_ge1
        _ = 2 / 5 := mul_one _
    exact hterm.trans h2
  have hexp_18 : Real.exp (1 / 8 : ℝ) ≤ 2 := by
    have h1 : Real.exp (1 / 8 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := Real.exp_le_exp.mpr (by norm_num)
    have h2 : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
      rw [sq, ← Real.exp_add]; norm_num
    have h3 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    nlinarith only [h1, h2, h3, Real.exp_pos (1 / 2 : ℝ)]
  have hBad3_bound : (Bad3.card : ℝ) / (Q : ℝ) ^ N ≤ 8 / 25 := by
    have hpair_bound : ∀ ef ∈ pairs,
        (((Finset.Ico L (Q - L)).biUnion (fun t =>
          Finset.univ.filter (fun w : Fin N → Fin Q =>
            ∃ v : Fin N, ef.1 ∩ ef.2 = {v} ∧
              (w v).val = t ∧ (∀ u ∈ ef.1, (w u).val ≤ t) ∧ (∀ u ∈ ef.2, t ≤ (w u).val)))).card : ℝ) /
          (Q : ℝ) ^ N ≤ 16 * p / ((2 ^ k : ℝ) ^ 2) := by
      intro ef hef
      rcases ef with ⟨e, f⟩
      have hef' := Finset.mem_filter.mp hef
      have heH : e ∈ H := (Finset.mem_product.mp hef'.1).1
      have hfH : f ∈ H := (Finset.mem_product.mp hef'.1).2
      obtain ⟨v, hinter⟩ := Finset.card_eq_one.mp hef'.2
      have h2kN : 2 * k - 1 ≤ N := by
        have hu := Finset.card_union_add_card_inter e f
        rw [hU e heH, hU f hfH, hinter, Finset.card_singleton] at hu
        have hle := Finset.card_le_univ (e ∪ f)
        rw [Fintype.card_fin] at hle
        omega
      have ht_bound : ∀ t ∈ Finset.Ico L (Q - L),
          ((Finset.univ.filter (fun w : Fin N → Fin Q =>
            ∃ v' : Fin N, e ∩ f = {v'} ∧
              (w v').val = t ∧ (∀ u ∈ e, (w u).val ≤ t) ∧ (∀ u ∈ f, t ≤ (w u).val))).card : ℝ) /
            (Q : ℝ) ^ N ≤ (1 / (Q : ℝ)) * (8 / ((2 ^ k : ℝ) ^ 2)) := by
        intro t ht
        have htQ : t < Q := by
          have := (Finset.mem_Ico.mp ht).2
          omega
        have hfilt_eq : Finset.univ.filter (fun w : Fin N → Fin Q =>
            ∃ v' : Fin N, e ∩ f = {v'} ∧
              (w v').val = t ∧ (∀ u ∈ e, (w u).val ≤ t) ∧ (∀ u ∈ f, t ≤ (w u).val)) =
            Finset.univ.filter (fun w : Fin N → Fin Q =>
              (w v).val = t ∧ (∀ u ∈ e, (w u).val ≤ t) ∧ (∀ u ∈ f, t ≤ (w u).val)) := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨v', hv', h1, h2, h3⟩
            have hvv : v' = v := Finset.singleton_injective (hv'.symm.trans hinter)
            subst hvv
            exact ⟨h1, h2, h3⟩
          · rintro ⟨h1, h2, h3⟩
            exact ⟨v, hinter, h1, h2, h3⟩
        rw [hfilt_eq, card_bad_mid_fixed htQ (hU e heH) (hU f hfH) hinter]
        push_cast
        have hpow_div : (Q : ℝ) ^ (N - (2 * k - 1)) / (Q : ℝ) ^ N =
            1 / ((Q : ℝ) * ((Q : ℝ) ^ 2) ^ (k - 1)) := by
          have h1 : (Q : ℝ) ^ N = (Q : ℝ) ^ (N - (2 * k - 1)) * (Q : ℝ) ^ (2 * k - 1) := by
            rw [← pow_add, Nat.sub_add_cancel h2kN]
          have h2 : (Q : ℝ) ^ (2 * k - 1) = (Q : ℝ) * ((Q : ℝ) ^ 2) ^ (k - 1) := by
            rw [← pow_mul, ← pow_succ']
            congr 1; omega
          rw [h1, h2]
          field_simp [ne_of_gt hQ_real_pos]
        have hqt_cast : ((Q - t : ℕ) : ℝ) = (Q : ℝ) - (t : ℝ) := Nat.cast_sub (le_of_lt htQ)
        rw [hqt_cast]
        have hamgm : ((t : ℝ) + 1) * ((Q : ℝ) - (t : ℝ)) ≤ (((Q : ℝ) + 1) / 2) ^ 2 := by
          nlinarith only [sq_nonneg ((Q : ℝ) - 1 - 2 * (t : ℝ))]
        have hstep1 : (((t : ℝ) + 1) ^ (k - 1) * ((Q : ℝ) - (t : ℝ)) ^ (k - 1) *
            (Q : ℝ) ^ (N - (2 * k - 1))) / (Q : ℝ) ^ N =
            (1 / (Q : ℝ)) * ((((t : ℝ) + 1) * ((Q : ℝ) - (t : ℝ))) / (Q : ℝ) ^ 2) ^ (k - 1) := by
          have : (((t : ℝ) + 1) ^ (k - 1) * ((Q : ℝ) - (t : ℝ)) ^ (k - 1) *
              (Q : ℝ) ^ (N - (2 * k - 1))) / (Q : ℝ) ^ N =
              (((t : ℝ) + 1) * ((Q : ℝ) - (t : ℝ))) ^ (k - 1) *
                ((Q : ℝ) ^ (N - (2 * k - 1)) / (Q : ℝ) ^ N) := by
            rw [mul_pow]; ring
          rw [this, hpow_div, div_pow]; ring
        rw [hstep1]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hbase_le : (((t : ℝ) + 1) * ((Q : ℝ) - (t : ℝ))) / (Q : ℝ) ^ 2 ≤
            (((Q : ℝ) + 1) / (2 * (Q : ℝ))) ^ 2 := by
          have : (((Q : ℝ) + 1) / (2 * (Q : ℝ))) ^ 2 = (((Q : ℝ) + 1) / 2) ^ 2 / (Q : ℝ) ^ 2 := by
            ring
          rw [this]
          exact div_le_div_of_nonneg_right hamgm (by positivity)
        have hbase_nonneg : 0 ≤ (((t : ℝ) + 1) * ((Q : ℝ) - (t : ℝ))) / (Q : ℝ) ^ 2 := by
          have htQ' : (t : ℝ) ≤ (Q : ℝ) := by exact_mod_cast le_of_lt htQ
          exact div_nonneg (mul_nonneg (by positivity) (by linarith only [htQ'])) (by positivity)
        calc ((((t : ℝ) + 1) * ((Q : ℝ) - (t : ℝ))) / (Q : ℝ) ^ 2) ^ (k - 1)
            ≤ ((((Q : ℝ) + 1) / (2 * (Q : ℝ))) ^ 2) ^ (k - 1) :=
              pow_le_pow_left₀ hbase_nonneg hbase_le (k - 1)
          _ = (((Q : ℝ) + 1) / (Q : ℝ)) ^ (2 * (k - 1)) / ((2 : ℝ) ^ (2 * (k - 1))) := by
              rw [← pow_mul, mul_comm 2 (k - 1), ← div_pow]
              congr 1; ring
          _ ≤ 2 / ((2 : ℝ) ^ (2 * (k - 1))) := by
              apply div_le_div_of_nonneg_right _ (by positivity)
              have hq1 : ((Q : ℝ) + 1) / (Q : ℝ) = 1 + 1 / (Q : ℝ) := by
                field_simp [ne_of_gt hQ_real_pos]
              rw [hq1]
              calc (1 + 1 / (Q : ℝ)) ^ (2 * (k - 1))
                  ≤ (Real.exp (1 / (Q : ℝ))) ^ (2 * (k - 1)) := by
                    apply pow_le_pow_left₀ (by positivity)
                    linarith only [Real.add_one_le_exp (1 / (Q : ℝ))]
                _ = Real.exp (((2 * (k - 1) : ℕ) : ℝ) * (1 / (Q : ℝ))) := by
                    rw [← Real.exp_nat_mul]
                _ ≤ Real.exp (1 / 8 : ℝ) := by
                    apply Real.exp_le_exp.mpr
                    rw [mul_one_div, div_le_iff₀ hQ_real_pos]
                    have hkr : ((2 * (k - 1) : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
                      exact_mod_cast (by omega : 2 * (k - 1) ≤ 2 * k)
                    have hQr : (Q : ℝ) = 16 * (k : ℝ) := by exact_mod_cast rfl
                    linarith only [hkr, hQr]
                _ ≤ 2 := hexp_18
          _ = 8 / ((2 ^ k : ℝ) ^ 2) := by
              have h2eq : (2 ^ k : ℝ) ^ 2 = 4 * (2 : ℝ) ^ (2 * (k - 1)) := by
                rw [← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]
                congr 1; omega
              rw [h2eq]
              have hpos2 : (2 : ℝ) ^ (2 * (k - 1)) ≠ 0 := by positivity
              field_simp [hpos2]
              ring
      have hbi : (((Finset.Ico L (Q - L)).biUnion (fun t =>
          Finset.univ.filter (fun w : Fin N → Fin Q =>
            ∃ v' : Fin N, e ∩ f = {v'} ∧
              (w v').val = t ∧ (∀ u ∈ e, (w u).val ≤ t) ∧ (∀ u ∈ f, t ≤ (w u).val)))).card : ℝ) /
          (Q : ℝ) ^ N ≤
          ∑ t ∈ Finset.Ico L (Q - L),
            ((Finset.univ.filter (fun w : Fin N → Fin Q =>
              ∃ v' : Fin N, e ∩ f = {v'} ∧
                (w v').val = t ∧ (∀ u ∈ e, (w u).val ≤ t) ∧ (∀ u ∈ f, t ≤ (w u).val))).card : ℝ) /
              (Q : ℝ) ^ N := by
        rw [← Finset.sum_div]
        apply div_le_div_of_nonneg_right _ (le_of_lt hQN_pos)
        exact_mod_cast Finset.card_biUnion_le
      calc _ ≤ ∑ _t ∈ Finset.Ico L (Q - L), ((1 / (Q : ℝ)) * (8 / ((2 ^ k : ℝ) ^ 2))) :=
            hbi.trans (Finset.sum_le_sum ht_bound)
        _ = ((Q - 2 * L : ℕ) : ℝ) / (Q : ℝ) * (8 / ((2 ^ k : ℝ) ^ 2)) := by
            rw [Finset.sum_const, Nat.card_Ico, show Q - L - L = Q - 2 * L by omega, nsmul_eq_mul]
            ring
        _ ≤ (2 * p) * (8 / ((2 ^ k : ℝ) ^ 2)) := by
            apply mul_le_mul_of_nonneg_right hmid_div (by positivity)
        _ = 16 * p / ((2 ^ k : ℝ) ^ 2) := by ring
    have hBad3_sum : (Bad3.card : ℝ) / (Q : ℝ) ^ N ≤
        (pairs.card : ℝ) * (16 * p / ((2 ^ k : ℝ) ^ 2)) := by
      calc (Bad3.card : ℝ) / (Q : ℝ) ^ N
          ≤ (∑ ef ∈ pairs,
              (((Finset.Ico L (Q - L)).biUnion (fun t =>
                Finset.univ.filter (fun w : Fin N → Fin Q =>
                  ∃ v : Fin N, ef.1 ∩ ef.2 = {v} ∧
                    (w v).val = t ∧ (∀ u ∈ ef.1, (w u).val ≤ t) ∧
                    (∀ u ∈ ef.2, t ≤ (w u).val)))).card : ℝ)) / (Q : ℝ) ^ N := by
            apply div_le_div_of_nonneg_right _ (le_of_lt hQN_pos)
            exact_mod_cast Finset.card_biUnion_le
        _ = ∑ ef ∈ pairs,
              (((Finset.Ico L (Q - L)).biUnion (fun t =>
                Finset.univ.filter (fun w : Fin N → Fin Q =>
                  ∃ v : Fin N, ef.1 ∩ ef.2 = {v} ∧
                    (w v).val = t ∧ (∀ u ∈ ef.1, (w u).val ≤ t) ∧
                    (∀ u ∈ ef.2, t ≤ (w u).val)))).card : ℝ) / (Q : ℝ) ^ N := by
            rw [Finset.sum_div]
        _ ≤ ∑ _ef ∈ pairs, (16 * p / ((2 ^ k : ℝ) ^ 2)) := Finset.sum_le_sum hpair_bound
        _ = (pairs.card : ℝ) * (16 * p / ((2 ^ k : ℝ) ^ 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hpairs_le : (pairs.card : ℝ) ≤ (H.card : ℝ) ^ 2 := by
      have h1 : pairs.card ≤ (H ×ˢ H).card := Finset.card_le_card (Finset.filter_subset _ _)
      rw [Finset.card_product, ← sq] at h1
      exact_mod_cast h1
    have hA_sq : A ^ 2 ≤ (1 / 25 : ℝ) * ((k : ℝ) / Real.log (k : ℝ)) := by
      have h1 : A ^ 2 ≤ ((1 / 5 : ℝ) * Real.sqrt ((k : ℝ) / Real.log (k : ℝ))) ^ 2 :=
        pow_le_pow_left₀ hA_nonneg (le_of_lt hA_lt) 2
      rw [mul_pow, Real.sq_sqrt (div_nonneg (le_of_lt hk_pos) (le_of_lt hlog_pos))] at h1
      norm_num at h1 ⊢
      exact h1
    calc (Bad3.card : ℝ) / (Q : ℝ) ^ N
        ≤ (pairs.card : ℝ) * (16 * p / ((2 ^ k : ℝ) ^ 2)) := hBad3_sum
      _ ≤ (H.card : ℝ) ^ 2 * (16 * p / ((2 ^ k : ℝ) ^ 2)) := by
          apply mul_le_mul_of_nonneg_right hpairs_le (by positivity)
      _ = 16 * p * A ^ 2 := by simp only [A, div_pow]; ring
      _ ≤ 16 * p * ((1 / 25 : ℝ) * ((k : ℝ) / Real.log (k : ℝ))) := by
          apply mul_le_mul_of_nonneg_left hA_sq (by positivity)
      _ = 8 / 25 := by
          simp only [p]
          field_simp [ne_of_gt hk_pos, ne_of_gt hlog_pos]
          ring
  calc ((Bad1 ∪ Bad2 ∪ Bad3).card : ℝ) / (Q : ℝ) ^ N
      ≤ ((Bad1.card : ℝ) + (Bad2.card : ℝ) + (Bad3.card : ℝ)) / (Q : ℝ) ^ N :=
        div_le_div_of_nonneg_right hcard_union (le_of_lt hQN_pos)
    _ = ((Bad1.card : ℝ) + (Bad2.card : ℝ)) / (Q : ℝ) ^ N + (Bad3.card : ℝ) / (Q : ℝ) ^ N := by
        ring
    _ ≤ 2 / 5 + 8 / 25 := add_le_add htail_bound hBad3_bound
    _ < 1 := by norm_num

theorem erdos_629.variants.radhakrishnan_srinivasan :
    ∃ c > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
      c * 2 ^ k * Real.sqrt (k / Real.log k) ≤ (n k : ℝ) := by
  refine ⟨1 / 5, by norm_num, Filter.eventually_atTop.mpr ⟨64, fun k hk => ?_⟩⟩
  have hk2 : 2 ≤ k := by omega
  have hpb := (erdos_629.variants.property_b k hk2).1
  obtain ⟨⟨N, H, hU, hC, hcard⟩, _⟩ := minChromaticEdges_spec hk2
  have hge : (1 / 5 : ℝ) * 2 ^ k * Real.sqrt (k / Real.log k) ≤ (H.card : ℝ) := by
    by_contra hlt
    push Not at hlt
    exact hC.2 2 (by omega) (cherkashin_kozik_two_colorable hk hU hlt)
  have hle : (H.card : ℝ) ≤ (n k : ℝ) := by exact_mod_cast (hcard.le.trans hpb)
  exact hge.trans hle


/-! ### Exact value `n 3 = 14` (`erdos_629.variants.n_three`) -/

private def GoodPair (𝒜 ℬ : Finset (Finset ℕ)) : Prop :=
  ∃ S : Finset ℕ, (∀ e ∈ 𝒜, (e ∩ S).Nonempty) ∧ (∀ f ∈ ℬ, ¬ f ⊆ S)

private lemma goodPair_symm {𝒜 ℬ : Finset (Finset ℕ)} (h : GoodPair ℬ 𝒜) : GoodPair 𝒜 ℬ := by
  obtain ⟨S, hhit, havoid⟩ := h
  let U : Finset ℕ := 𝒜.biUnion id
  refine ⟨U \ S, ?_, ?_⟩
  · intro e he
    have hnot : ¬ e ⊆ S := havoid e he
    rw [Finset.not_subset] at hnot
    obtain ⟨x, hxe, hxS⟩ := hnot
    refine ⟨x, Finset.mem_inter.mpr ⟨hxe, Finset.mem_sdiff.mpr
      ⟨Finset.mem_biUnion.mpr ⟨e, he, hxe⟩, hxS⟩⟩⟩
  · intro f hf hsub
    obtain ⟨y, hy⟩ := hhit f hf
    rw [Finset.mem_inter] at hy
    exact (Finset.mem_sdiff.mp (hsub hy.1)).2 hy.2

private lemma goodPair_of_tau_le_two {𝒜 ℬ : Finset (Finset ℕ)}
    (hB : ∀ f ∈ ℬ, f.card = 3)
    (htau : ∃ x y : ℕ, ∀ e ∈ 𝒜, x ∈ e ∨ y ∈ e) : GoodPair 𝒜 ℬ := by
  obtain ⟨x, y, hxy⟩ := htau
  refine ⟨{x, y}, ?_, ?_⟩
  · intro e he
    rcases hxy e he with hx | hy
    · exact ⟨x, Finset.mem_inter.mpr ⟨hx, by simp⟩⟩
    · exact ⟨y, Finset.mem_inter.mpr ⟨hy, by simp⟩⟩
  · intro f hf hsub
    have h1 := Finset.card_le_card hsub
    have h2 : ({x, y} : Finset ℕ).card ≤ 2 := Finset.card_le_two
    rw [hB f hf] at h1
    omega

private lemma card_finset_eq_three {e : Finset ℕ} (h : e.card = 3) :
    ∃ a b c : ℕ, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ e = {a, b, c} := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp h
  exact ⟨a, b, c, hab, hac, hbc, rfl⟩

private lemma card_finset_eq_two {e : Finset ℕ} (h : e.card = 2) :
    ∃ a b : ℕ, a ≠ b ∧ e = {a, b} := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h
  exact ⟨a, b, hab, rfl⟩

private lemma goodPair_of_disjoint_cover {𝒜 ℬ : Finset (Finset ℕ)}
    (hB : ∀ f ∈ ℬ, f.card = 3)
    {r : ℕ} (P : Finset ℕ) (e : Fin r → Finset ℕ)
    (hecard : ∀ i, (e i).card = 3)
    (hedisj : ∀ i j, i ≠ j → Disjoint (e i) (e j))
    (hPdisj : ∀ i, Disjoint P (e i))
    (hcov : ∀ a ∈ 𝒜, (a ∩ P).Nonempty ∨ ∃ i, e i = a)
    (hcond : (P = ∅ ∧ 3 ≤ r ∧ ℬ.card < 27) ∨
             (P.card = 1 ∧ 2 ≤ r ∧ ℬ.card < 9) ∨
             (∃ x, P = {x} ∧ r = 2 ∧ ℬ.card ≤ 9 ∧ ∃ f₀ ∈ ℬ, x ∉ f₀)) :
    GoodPair 𝒜 ℬ := by
  classical
  let T := ∀ i : Fin r, e i
  have hTcard : Fintype.card T = 3 ^ r := by
    rw [Fintype.card_pi]
    have : ∀ i : Fin r, Fintype.card (e i) = 3 := fun i => by
      rw [Fintype.card_coe, hecard i]
    simp [this]
  let mkS : T → Finset ℕ := fun t => P ∪ Finset.univ.image (fun i : Fin r => (t i).1)
  let bad : Finset ℕ → Finset T := fun f => Finset.univ.filter (fun t => f ⊆ mkS t)
  have hbad_bound : ∀ f ∈ ℬ,
      (bad f).card ≤ if (f \ P).card ≤ r then 3 ^ (r - (f \ P).card) else 0 := by
    intro f hf
    let f' := f \ P
    by_cases hcov_f : ∃ g : f' → Fin r, Function.Injective g ∧ ∀ a : f', a.1 ∈ e (g a)
    · obtain ⟨g, hginj, hgmem⟩ := hcov_f
      have hcard_le : (f \ P).card ≤ r := by
        have := Fintype.card_le_of_injective g hginj
        rw [Fintype.card_coe, Fintype.card_fin] at this
        exact this
      simp only [hcard_le, ↓reduceIte]
      let pinned : Finset (Fin r) := Finset.univ.image g
      have hpinned_card : pinned.card = f'.card := by
        rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_coe]
      let A : ∀ i : Fin r, Finset (e i) := fun i =>
        if hi : ∃ a : f', g a = i then
          {⟨(Classical.choose hi).1, by have hmem := hgmem (Classical.choose hi); rwa [Classical.choose_spec hi] at hmem⟩}
        else Finset.univ
      have hsub : bad f ⊆ Fintype.piFinset A := by
        intro t ht
        have hfsub : f ⊆ mkS t := (Finset.mem_filter.mp ht).2
        rw [Fintype.mem_piFinset]
        intro i
        simp only [A]
        split_ifs with hi
        · let a : f' := Classical.choose hi
          have hga : g a = i := Classical.choose_spec hi
          have ha_mem : a.1 ∈ f' := a.2
          have ha_f : a.1 ∈ f := (Finset.mem_sdiff.mp ha_mem).1
          have ha_notP : a.1 ∉ P := (Finset.mem_sdiff.mp ha_mem).2
          have ha_mkS := hfsub ha_f
          rw [Finset.mem_union] at ha_mkS
          rcases ha_mkS with haP | haImg
          · exact False.elim (ha_notP haP)
          · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp haImg
            have hai : a.1 ∈ e i := hga ▸ hgmem a
            have haj : a.1 ∈ e j := hj ▸ (t j).2
            have hji : j = i := by
              by_contra hne
              exact Finset.disjoint_left.mp (hedisj j i hne) haj hai
            subst hji
            exact Finset.mem_singleton.mpr (Subtype.ext hj)
        · exact Finset.mem_univ _
      have hcard_pi : (Fintype.piFinset A).card = 3 ^ (r - f'.card) := by
        rw [Fintype.card_piFinset, ← Finset.prod_sdiff (Finset.subset_univ pinned)]
        have h1 : (∏ i ∈ pinned, (A i).card) = 1 := by
          apply Finset.prod_eq_one
          intro i hi
          obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi
          have hex : ∃ a' : f', g a' = g a := ⟨a, rfl⟩
          simp only [A, hex, ↓reduceDIte, Finset.card_singleton]
        have h2 : (∏ i ∈ (Finset.univ \ pinned), (A i).card) = 3 ^ (r - f'.card) := by
          have hval : ∀ i ∈ (Finset.univ \ pinned), (A i).card = 3 := by
            intro i hi
            have hnot : i ∉ pinned := (Finset.mem_sdiff.mp hi).2
            have hnex : ¬ ∃ a : f', g a = i := by
              rintro ⟨a, rfl⟩
              exact hnot (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩)
            simp only [A, hnex, ↓reduceDIte, Finset.card_univ, Fintype.card_coe, hecard i]
          rw [Finset.prod_congr rfl hval, Finset.prod_const,
            Finset.card_sdiff_of_subset (Finset.subset_univ pinned), Finset.card_univ, Fintype.card_fin,
            hpinned_card]
        rw [h1, mul_one, h2]
      exact (Finset.card_le_card hsub).trans hcard_pi.le
    · have hemp : bad f = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro t ht
        have hfsub : f ⊆ mkS t := (Finset.mem_filter.mp ht).2
        apply hcov_f
        have hex : ∀ a : f', ∃ i : Fin r, (t i).1 = a.1 := by
          intro a
          have ha_f : a.1 ∈ f := (Finset.mem_sdiff.mp a.2).1
          have ha_notP : a.1 ∉ P := (Finset.mem_sdiff.mp a.2).2
          have ha_mkS := hfsub ha_f
          rw [Finset.mem_union] at ha_mkS
          rcases ha_mkS with haP | haImg
          · exact False.elim (ha_notP haP)
          · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp haImg
            exact ⟨i, hi⟩
        choose g hg using hex
        refine ⟨g, ?_, fun a => hg a ▸ (t (g a)).2⟩
        intro a₁ a₂ hge
        exact Subtype.ext ((hg a₁).symm.trans (by rw [hge]; exact hg a₂))
      rw [hemp, Finset.card_empty]
      split_ifs <;> exact Nat.zero_le _
  have hlt : (ℬ.biUnion bad).card < Fintype.card T := by
    rw [hTcard]
    rcases hcond with ⟨hP, hr3, hB27⟩ | ⟨hP1, hr2, hB9⟩ | ⟨x, hPx, rfl, hB9, f₀, hf₀, hxnot⟩
    · have hle : (ℬ.biUnion bad).card ≤ ℬ.card * 3 ^ (r - 3) := by
        calc (ℬ.biUnion bad).card
            ≤ ∑ f ∈ ℬ, (bad f).card := Finset.card_biUnion_le
          _ ≤ ∑ _f ∈ ℬ, 3 ^ (r - 3) := by
              apply Finset.sum_le_sum
              intro f hf
              have h := hbad_bound f hf
              have hfc : (f \ P).card = 3 := by rw [hP, Finset.sdiff_empty, hB f hf]
              simpa [hfc, hr3] using h
          _ = ℬ.card * 3 ^ (r - 3) := by simp
      have hpow : 3 ^ r = 27 * 3 ^ (r - 3) := by
        rw [show 27 = 3 ^ 3 by norm_num, ← pow_add]; congr 1; omega
      have hpos : 0 < 3 ^ (r - 3) := by positivity
      calc (ℬ.biUnion bad).card ≤ ℬ.card * 3 ^ (r - 3) := hle
        _ < 27 * 3 ^ (r - 3) := Nat.mul_lt_mul_of_pos_right hB27 hpos
        _ = 3 ^ r := hpow.symm
    · have hle : (ℬ.biUnion bad).card ≤ ℬ.card * 3 ^ (r - 2) := by
        calc (ℬ.biUnion bad).card
            ≤ ∑ f ∈ ℬ, (bad f).card := Finset.card_biUnion_le
          _ ≤ ∑ _f ∈ ℬ, 3 ^ (r - 2) := by
              apply Finset.sum_le_sum
              intro f hf
              have h := hbad_bound f hf
              have hfc : 2 ≤ (f \ P).card := by
                have := Finset.le_card_sdiff P f
                rw [hB f hf, hP1] at this
                omega
              split_ifs at h with hle'
              · exact h.trans (Nat.pow_le_pow_right (by omega) (by omega))
              · exact h.trans (Nat.zero_le _)
          _ = ℬ.card * 3 ^ (r - 2) := by simp
      have hpow : 3 ^ r = 9 * 3 ^ (r - 2) := by
        rw [show 9 = 3 ^ 2 by norm_num, ← pow_add]; congr 1; omega
      have hpos : 0 < 3 ^ (r - 2) := by positivity
      calc (ℬ.biUnion bad).card ≤ ℬ.card * 3 ^ (r - 2) := hle
        _ < 9 * 3 ^ (r - 2) := Nat.mul_lt_mul_of_pos_right hB9 hpos
        _ = 3 ^ r := hpow.symm
    · subst hPx
      have hf₀_bad : (bad f₀).card = 0 := by
        have h := hbad_bound f₀ hf₀
        have hfc : (f₀ \ {x}).card = 3 := by
          rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hxnot, hB f₀ hf₀]
        simp only [hfc, show ¬ (3 ≤ 2) by omega, ↓reduceIte] at h
        exact Nat.eq_zero_of_le_zero h
      have hle : (ℬ.biUnion bad).card ≤ (ℬ.erase f₀).card := by
        calc (ℬ.biUnion bad).card
            ≤ ∑ f ∈ ℬ, (bad f).card := Finset.card_biUnion_le
          _ = (bad f₀).card + ∑ f ∈ ℬ.erase f₀, (bad f).card :=
              (Finset.add_sum_erase ℬ (fun f => (bad f).card) hf₀).symm
          _ = ∑ f ∈ ℬ.erase f₀, (bad f).card := by rw [hf₀_bad, zero_add]
          _ ≤ ∑ _f ∈ ℬ.erase f₀, 1 := by
              apply Finset.sum_le_sum
              intro f hf
              have h := hbad_bound f (Finset.mem_of_mem_erase hf)
              have hfc : 2 ≤ (f \ {x}).card := by
                have := Finset.le_card_sdiff {x} f
                rw [hB f (Finset.mem_of_mem_erase hf), Finset.card_singleton] at this
                omega
              split_ifs at h with hle'
              · have heq2 : (f \ {x}).card = 2 := by omega
                simpa [heq2] using h
              · omega
          _ = (ℬ.erase f₀).card := by simp
      have her : (ℬ.erase f₀).card = ℬ.card - 1 := Finset.card_erase_of_mem hf₀
      have hBpos : 1 ≤ ℬ.card := Finset.card_pos.mpr ⟨f₀, hf₀⟩
      omega
  have hex : ∃ t : T, t ∉ ℬ.biUnion bad := by
    by_contra hall
    push Not at hall
    have := Finset.card_le_card (show Finset.univ ⊆ ℬ.biUnion bad from fun t _ => hall t)
    rw [Finset.card_univ] at this
    omega
  obtain ⟨t, ht⟩ := hex
  refine ⟨mkS t, ?_, ?_⟩
  · intro a ha
    rcases hcov a ha with ⟨x, hx⟩ | ⟨i, rfl⟩
    · rw [Finset.mem_inter] at hx
      exact ⟨x, Finset.mem_inter.mpr ⟨hx.1, Finset.mem_union_left _ hx.2⟩⟩
    · exact ⟨(t i).1, Finset.mem_inter.mpr ⟨(t i).2,
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)⟩⟩
  · intro f hf hsub
    exact ht (Finset.mem_biUnion.mpr ⟨f, hf, Finset.mem_filter.mpr ⟨Finset.mem_univ t, hsub⟩⟩)

/-- Shared deterministic lemma for `a = 5, b ≤ 8, ν = 2` and `a = 6, b ≤ 7, Δ = 3`. -/
private lemma exists_avoid_q_of_pivot_pair
    {ℬp ℬ0 : Finset (Finset ℕ)} {p q : ℕ} {E1 E2 E3 : Finset ℕ}
    (hpq : p ≠ q)
    (hE1 : E1.card = 3) (hE2 : E2.card = 3) (hE3 : E3.card = 3)
    (hp1 : p ∉ E1) (hp2 : p ∉ E2) (hp3 : p ∉ E3)
    (hq1 : q ∈ E1) (hq2 : q ∈ E2) (hq3 : q ∉ E3)
    (hB3 : ∀ f ∈ ℬp ∪ ℬ0, f.card = 3)
    (hBp_mem : ∀ f ∈ ℬp, p ∈ f ∧ q ∉ f)
    (hB0_mem : ∀ f ∈ ℬ0, p ∉ f ∧ q ∉ f)
    (hBp_le : ℬp.card ≤ 2)
    (hsum_le : ℬp.card + ℬ0.card ≤ 5)
    (hno_tau2 : ∀ c : ℕ, ¬ (c ∈ E1 ∧ c ∈ E2 ∧ c ∈ E3)) :
    ∃ S : Finset ℕ, p ∈ S ∧ q ∉ S ∧
      (E1 ∩ S).Nonempty ∧ (E2 ∩ S).Nonempty ∧ (E3 ∩ S).Nonempty ∧
      (∀ f ∈ ℬp ∪ ℬ0, ¬ f ⊆ S) := by
  classical
  -- Helper: check if a candidate 3-set {p, a, b} avoiding q is not in ℬp
  have check3 : ∀ a b : ℕ, a ≠ p → b ≠ p → a ≠ b → a ≠ q → b ≠ q →
      ({p, a, b} : Finset ℕ) ∉ ℬp →
      (E1 ∩ {p, a, b}).Nonempty → (E2 ∩ {p, a, b}).Nonempty → (E3 ∩ {p, a, b}).Nonempty →
      ∃ S : Finset ℕ, p ∈ S ∧ q ∉ S ∧
        (E1 ∩ S).Nonempty ∧ (E2 ∩ S).Nonempty ∧ (E3 ∩ S).Nonempty ∧
        (∀ f ∈ ℬp ∪ ℬ0, ¬ f ⊆ S) := by
    intro a b hap hbp hab haq hbq hnot h1 h2 h3
    refine ⟨{p, a, b}, by simp, by simp [hpq.symm, haq.symm, hbq.symm], h1, h2, h3, ?_⟩
    intro f hf hsub
    have hfcard : f.card = 3 := hB3 f hf
    have hcard3 : ({p, a, b} : Finset ℕ).card = 3 := by
      simp [Finset.card_insert_of_notMem, hap.symm, hbp.symm, hab]
    have hfeq : f = {p, a, b} := Finset.eq_of_subset_of_card_le hsub (by omega)
    rw [Finset.mem_union] at hf
    rcases hf with hfp | hf0
    · exact hnot (hfeq ▸ hfp)
    · exact (hB0_mem f hf0).1 (by rw [hfeq]; simp)
  -- Subcase 1: E1 \ {q} and E2 \ {q} share an element q'
  by_cases hshare : ((E1.erase q) ∩ (E2.erase q)).Nonempty
  · obtain ⟨q', hq'⟩ := hshare
    rw [Finset.mem_inter, Finset.mem_erase, Finset.mem_erase] at hq'
    have hq'q : q' ≠ q := hq'.1.1
    have hq'1 : q' ∈ E1 := hq'.1.2
    have hq'2 : q' ∈ E2 := hq'.2.2
    have hq'3 : q' ∉ E3 := fun h => hno_tau2 q' ⟨hq'1, hq'2, h⟩
    have hq'p : q' ≠ p := fun h => hp1 (h ▸ hq'1)
    let cands : Finset (Finset ℕ) := E3.image (fun z => {p, q', z})
    have hcands_card : cands.card = 3 := by
      rw [Finset.card_image_of_injOn, hE3]
      intro z₁ hz₁ z₂ hz₂ heq
      dsimp only at heq
      have hz₁_in : z₁ ∈ ({p, q', z₂} : Finset ℕ) := by rw [← heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz₁_in
      rcases hz₁_in with rfl | rfl | rfl
      · exact False.elim (hp3 hz₁)
      · exact False.elim (hq'3 hz₁)
      · rfl
    have hex : ∃ z ∈ E3, ({p, q', z} : Finset ℕ) ∉ ℬp := by
      by_contra hall
      push Not at hall
      have hsub : cands ⊆ ℬp := by
        intro s hs
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hs
        exact hall z hz
      have := Finset.card_le_card hsub
      omega
    obtain ⟨z, hz3, hznot⟩ := hex
    have hzp : z ≠ p := fun h => hp3 (h ▸ hz3)
    have hzq : z ≠ q := fun h => hq3 (h ▸ hz3)
    have hq'z : q' ≠ z := fun h => hq'3 (h ▸ hz3)
    exact check3 q' z hq'p hzp hq'z hq'q hzq hznot
      ⟨q', Finset.mem_inter.mpr ⟨hq'1, by simp⟩⟩
      ⟨q', Finset.mem_inter.mpr ⟨hq'2, by simp⟩⟩
      ⟨z, Finset.mem_inter.mpr ⟨hz3, by simp⟩⟩
  · -- Subcase 2: E1.erase q and E2.erase q are disjoint (each of size 2)
    have hdisj12 : Disjoint (E1.erase q) (E2.erase q) :=
      Finset.not_nonempty_iff_eq_empty.mp hshare |> Finset.disjoint_iff_inter_eq_empty.mpr
    have hE1' : (E1.erase q).card = 2 := by rw [Finset.card_erase_of_mem hq1, hE1]
    have hE2' : (E2.erase q).card = 2 := by rw [Finset.card_erase_of_mem hq2, hE2]
    -- Helper for the symmetric case where (E1.erase q) intersects E3
    have hsym_hit : ∀ (A B : Finset ℕ),
        A.card = 3 → B.card = 3 → p ∉ A → p ∉ B → q ∈ A → q ∈ B →
        Disjoint (A.erase q) (B.erase q) →
        ((A.erase q) ∩ E3).Nonempty →
        ∃ S : Finset ℕ, p ∈ S ∧ q ∉ S ∧
          (A ∩ S).Nonempty ∧ (B ∩ S).Nonempty ∧ (E3 ∩ S).Nonempty ∧
          (∀ f ∈ ℬp ∪ ℬ0, ¬ f ⊆ S) := by
      intro A B hAc hBc hpA hpB hqA hqB hdisjAB hhit
      obtain ⟨w, hw⟩ := hhit
      rw [Finset.mem_inter, Finset.mem_erase] at hw
      have hwq : w ≠ q := hw.1.1
      have hwA : w ∈ A := hw.1.2
      have hw3 : w ∈ E3 := hw.2
      have hwp : w ≠ p := fun h => hpA (h ▸ hwA)
      have hw_notB : w ∉ B.erase q := Finset.disjoint_left.mp hdisjAB (Finset.mem_erase.mpr ⟨hwq, hwA⟩)
      have hA'c : (A.erase q).card = 2 := by rw [Finset.card_erase_of_mem hqA, hAc]
      have hB'c : (B.erase q).card = 2 := by rw [Finset.card_erase_of_mem hqB, hBc]
      obtain ⟨v1, v2, hv12, hB'eq⟩ := card_finset_eq_two hB'c
      have hv1_in : v1 ∈ B.erase q := by rw [hB'eq]; simp
      have hv2_in : v2 ∈ B.erase q := by rw [hB'eq]; simp
      have hv1B : v1 ∈ B := Finset.mem_of_mem_erase hv1_in
      have hv2B : v2 ∈ B := Finset.mem_of_mem_erase hv2_in
      have hv1q : v1 ≠ q := (Finset.mem_erase.mp hv1_in).1
      have hv2q : v2 ≠ q := (Finset.mem_erase.mp hv2_in).1
      have hv1p : v1 ≠ p := fun h => hpB (h ▸ hv1B)
      have hv2p : v2 ≠ p := fun h => hpB (h ▸ hv2B)
      have hwv1 : w ≠ v1 := fun h => hw_notB (h ▸ hv1_in)
      have hwv2 : w ≠ v2 := fun h => hw_notB (h ▸ hv2_in)
      have h12_ne : ({p, w, v1} : Finset ℕ) ≠ {p, w, v2} := by
        intro heq
        have : v1 ∈ ({p, w, v2} : Finset ℕ) := by rw [← heq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl | rfl
        · exact hv1p rfl
        · exact hwv1 rfl
        · exact hv12 rfl
      by_cases h1in : ({p, w, v1} : Finset ℕ) ∉ ℬp
      · refine ⟨{p, w, v1}, by simp, by simp [hpq.symm, hwq.symm, hv1q.symm],
          ⟨w, Finset.mem_inter.mpr ⟨hwA, by simp⟩⟩,
          ⟨v1, Finset.mem_inter.mpr ⟨hv1B, by simp⟩⟩,
          ⟨w, Finset.mem_inter.mpr ⟨hw3, by simp⟩⟩, ?_⟩
        intro f hf hsub
        have hfeq : f = {p, w, v1} := Finset.eq_of_subset_of_card_le hsub (by
          rw [hB3 f hf, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hwv1]
          · simp [hwp.symm, hv1p.symm])
        rw [Finset.mem_union] at hf
        rcases hf with hfp | hf0
        · exact h1in (hfeq ▸ hfp)
        · exact (hB0_mem f hf0).1 (by rw [hfeq]; simp)
      · push Not at h1in
        by_cases h2in : ({p, w, v2} : Finset ℕ) ∉ ℬp
        · refine ⟨{p, w, v2}, by simp, by simp [hpq.symm, hwq.symm, hv2q.symm],
            ⟨w, Finset.mem_inter.mpr ⟨hwA, by simp⟩⟩,
            ⟨v2, Finset.mem_inter.mpr ⟨hv2B, by simp⟩⟩,
            ⟨w, Finset.mem_inter.mpr ⟨hw3, by simp⟩⟩, ?_⟩
          intro f hf hsub
          have hfeq : f = {p, w, v2} := Finset.eq_of_subset_of_card_le hsub (by
            rw [hB3 f hf, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [hwv2]
            · simp [hwp.symm, hv2p.symm])
          rw [Finset.mem_union] at hf
          rcases hf with hfp | hf0
          · exact h2in (hfeq ▸ hfp)
          · exact (hB0_mem f hf0).1 (by rw [hfeq]; simp)
        · push Not at h2in
          -- Both {p, w, v1} and {p, w, v2} are in ℬp, so ℬp = {{p, w, v1}, {p, w, v2}} and |ℬ0| ≤ 3!
          have hBpeq : ℬp = {{p, w, v1}, {p, w, v2}} := by
            symm
            apply Finset.eq_of_subset_of_card_le
            · intro f hf
              simp only [Finset.mem_insert, Finset.mem_singleton] at hf
              rcases hf with rfl | rfl <;> assumption
            · rw [Finset.card_pair h12_ne]; exact hBp_le
          have hB0_le : ℬ0.card ≤ 3 := by
            rw [hBpeq, Finset.card_pair h12_ne] at hsum_le; omega
          have hBp_has_w : ∀ f ∈ ℬp, w ∈ f := by
            intro f hf
            rw [hBpeq] at hf
            simp only [Finset.mem_insert, Finset.mem_singleton] at hf
            rcases hf with rfl | rfl <;> simp
          -- Pick u ∈ (A.erase q).erase w
          have hu_card : ((A.erase q).erase w).card = 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hwq, hwA⟩), hA'c]
          obtain ⟨u, hueq⟩ := Finset.card_eq_one.mp hu_card
          have hu_mem : u ∈ (A.erase q).erase w := by rw [hueq]; simp
          have huw : u ≠ w := (Finset.mem_erase.mp hu_mem).1
          have huA' : u ∈ A.erase q := (Finset.mem_erase.mp hu_mem).2
          have huq : u ≠ q := (Finset.mem_erase.mp huA').1
          have huA : u ∈ A := (Finset.mem_erase.mp huA').2
          have hup : u ≠ p := fun h => hpA (h ▸ huA)
          have hu_notB : u ∉ B.erase q := Finset.disjoint_left.mp hdisjAB huA'
          have huv1 : u ≠ v1 := fun h => hu_notB (h ▸ hv1_in)
          have huv2 : u ≠ v2 := fun h => hu_notB (h ▸ hv2_in)
          -- If u ∈ E3, {p, u, v1} works!
          by_cases hu3 : u ∈ E3
          · refine ⟨{p, u, v1}, by simp, by simp [hpq.symm, huq.symm, hv1q.symm],
              ⟨u, Finset.mem_inter.mpr ⟨huA, by simp⟩⟩,
              ⟨v1, Finset.mem_inter.mpr ⟨hv1B, by simp⟩⟩,
              ⟨u, Finset.mem_inter.mpr ⟨hu3, by simp⟩⟩, ?_⟩
            intro f hf hsub
            rw [Finset.mem_union] at hf
            rcases hf with hfp | hf0
            · have hwf := hsub (hBp_has_w f hfp)
              simp only [Finset.mem_insert, Finset.mem_singleton] at hwf
              rcases hwf with rfl | rfl | rfl
              · exact hwp rfl
              · exact huw rfl
              · exact hwv1 rfl
            · have hfeq : f = {p, u, v1} := Finset.eq_of_subset_of_card_le hsub (by
                rw [hB3 f (Finset.mem_union_right _ hf0), Finset.card_insert_of_notMem,
                  Finset.card_insert_of_notMem, Finset.card_singleton]
                · simp [huv1]
                · simp [hup.symm, hv1p.symm])
              exact (hB0_mem f hf0).1 (by rw [hfeq]; simp)
          -- If v1 ∈ E3 or v2 ∈ E3, {p, u, v_i} works!
          by_cases hv13 : v1 ∈ E3
          · refine ⟨{p, u, v1}, by simp, by simp [hpq.symm, huq.symm, hv1q.symm],
              ⟨u, Finset.mem_inter.mpr ⟨huA, by simp⟩⟩,
              ⟨v1, Finset.mem_inter.mpr ⟨hv1B, by simp⟩⟩,
              ⟨v1, Finset.mem_inter.mpr ⟨hv13, by simp⟩⟩, ?_⟩
            intro f hf hsub
            rw [Finset.mem_union] at hf
            rcases hf with hfp | hf0
            · have hwf := hsub (hBp_has_w f hfp)
              simp only [Finset.mem_insert, Finset.mem_singleton] at hwf
              rcases hwf with rfl | rfl | rfl
              · exact hwp rfl
              · exact huw rfl
              · exact hwv1 rfl
            · have hfeq : f = {p, u, v1} := Finset.eq_of_subset_of_card_le hsub (by
                rw [hB3 f (Finset.mem_union_right _ hf0), Finset.card_insert_of_notMem,
                  Finset.card_insert_of_notMem, Finset.card_singleton]
                · simp [huv1]
                · simp [hup.symm, hv1p.symm])
              exact (hB0_mem f hf0).1 (by rw [hfeq]; simp)
          by_cases hv23 : v2 ∈ E3
          · refine ⟨{p, u, v2}, by simp, by simp [hpq.symm, huq.symm, hv2q.symm],
              ⟨u, Finset.mem_inter.mpr ⟨huA, by simp⟩⟩,
              ⟨v2, Finset.mem_inter.mpr ⟨hv2B, by simp⟩⟩,
              ⟨v2, Finset.mem_inter.mpr ⟨hv23, by simp⟩⟩, ?_⟩
            intro f hf hsub
            rw [Finset.mem_union] at hf
            rcases hf with hfp | hf0
            · have hwf := hsub (hBp_has_w f hfp)
              simp only [Finset.mem_insert, Finset.mem_singleton] at hwf
              rcases hwf with rfl | rfl | rfl
              · exact hwp rfl
              · exact huw rfl
              · exact hwv2 rfl
            · have hfeq : f = {p, u, v2} := Finset.eq_of_subset_of_card_le hsub (by
                rw [hB3 f (Finset.mem_union_right _ hf0), Finset.card_insert_of_notMem,
                  Finset.card_insert_of_notMem, Finset.card_singleton]
                · simp [huv2]
                · simp [hup.symm, hv2p.symm])
              exact (hB0_mem f hf0).1 (by rw [hfeq]; simp)
          -- Otherwise {u}, {v1, v2}, E3.erase w (size 2) are pairwise disjoint: 4 sets vs ≤ 3 in ℬ0!
          have hE3'c : (E3.erase w).card = 2 := by rw [Finset.card_erase_of_mem hw3, hE3]
          obtain ⟨z1, z2, hz12, hE3'eq⟩ := card_finset_eq_two hE3'c
          let pairs4 : Finset (ℕ × ℕ) := ({v1, v2} : Finset ℕ) ×ˢ ({z1, z2} : Finset ℕ)
          have hpairs4_card : pairs4.card = 4 := by
            rw [Finset.card_product, Finset.card_pair hv12, Finset.card_pair hz12]
          let cands4 : Finset (Finset ℕ) := pairs4.image (fun vz => {u, vz.1, vz.2})
          have hcands4_card : cands4.card = 4 := by
            rw [Finset.card_image_of_injOn, hpairs4_card]
            intro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq
            dsimp only at heq
            have ha1 : a1 ∈ B.erase q := by rw [hB'eq]; exact (Finset.mem_product.mp h1).1
            have hb1 : b1 ∈ E3.erase w := by rw [hE3'eq]; exact (Finset.mem_product.mp h1).2
            have ha2 : a2 ∈ B.erase q := by rw [hB'eq]; exact (Finset.mem_product.mp h2).1
            have hb2 : b2 ∈ E3.erase w := by rw [hE3'eq]; exact (Finset.mem_product.mp h2).2
            have ha1_not3 : a1 ∉ E3 := by
              rw [hB'eq] at ha1; simp only [Finset.mem_insert, Finset.mem_singleton] at ha1
              rcases ha1 with rfl | rfl <;> assumption
            have hb1_notB : b1 ∉ B.erase q := fun h => by
              rw [hB'eq] at h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
              rcases h with rfl | rfl
              · exact hv13 (Finset.mem_of_mem_erase hb1)
              · exact hv23 (Finset.mem_of_mem_erase hb1)
            have ha1_in : a1 ∈ ({u, a2, b2} : Finset ℕ) := by rw [← heq]; simp
            have hb1_in : b1 ∈ ({u, a2, b2} : Finset ℕ) := by rw [← heq]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha1_in hb1_in
            have ha_eq : a1 = a2 := by
              rcases ha1_in with rfl | rfl | rfl
              · exact False.elim (hu_notB ha1)
              · rfl
              · exact False.elim (ha1_not3 (Finset.mem_of_mem_erase hb2))
            have hb_eq : b1 = b2 := by
              rcases hb1_in with rfl | rfl | rfl
              · exact False.elim (hu3 (Finset.mem_of_mem_erase hb1))
              · exact False.elim (hb1_notB ha2)
              · rfl
            exact Prod.ext ha_eq hb_eq
          have hex : ∃ vz ∈ pairs4, ({u, vz.1, vz.2} : Finset ℕ) ∉ ℬ0 := by
            by_contra hall
            push Not at hall
            have hsub : cands4 ⊆ ℬ0 := by
              intro s hs
              obtain ⟨vz, hvz, rfl⟩ := Finset.mem_image.mp hs
              exact hall vz hvz
            have := Finset.card_le_card hsub
            omega
          obtain ⟨⟨v, z⟩, hvz, hvznot⟩ := hex
          have hvB' : v ∈ B.erase q := by rw [hB'eq]; exact (Finset.mem_product.mp hvz).1
          have hz3' : z ∈ E3.erase w := by rw [hE3'eq]; exact (Finset.mem_product.mp hvz).2
          have hvB : v ∈ B := Finset.mem_of_mem_erase hvB'
          have hvq : v ≠ q := (Finset.mem_erase.mp hvB').1
          have hvw : v ≠ w := fun h => hw_notB (h ▸ hvB')
          have hz3 : z ∈ E3 := Finset.mem_of_mem_erase hz3'
          have hzw : z ≠ w := (Finset.mem_erase.mp hz3').1
          have hzq : z ≠ q := fun h => hq3 (h ▸ hz3)
          have hvp : v ≠ p := fun h => hpB (h ▸ hvB)
          have hzp : z ≠ p := fun h => hp3 (h ▸ hz3)
          have huv : u ≠ v := fun h => hu_notB (h ▸ hvB')
          have huz : u ≠ z := fun h => hu3 (h ▸ hz3)
          have hvz_ne : v ≠ z := fun h => by
            rw [hB'eq] at hvB'; simp only [Finset.mem_insert, Finset.mem_singleton] at hvB'
            rcases hvB' with rfl | rfl
            · exact hv13 (h ▸ hz3)
            · exact hv23 (h ▸ hz3)
          refine ⟨{p, u, v, z}, by simp, by simp [hpq.symm, huq.symm, hvq.symm, hzq.symm],
            ⟨u, Finset.mem_inter.mpr ⟨huA, by simp⟩⟩,
            ⟨v, Finset.mem_inter.mpr ⟨hvB, by simp⟩⟩,
            ⟨z, Finset.mem_inter.mpr ⟨hz3, by simp⟩⟩, ?_⟩
          intro f hf hsub
          rw [Finset.mem_union] at hf
          rcases hf with hfp | hf0
          · have hwf := hsub (hBp_has_w f hfp)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hwf
            rcases hwf with rfl | rfl | rfl | rfl
            · exact hwp rfl
            · exact huw rfl
            · exact hvw rfl
            · exact hzw rfl
          · have hfsub3 : f ⊆ {u, v, z} := by
              intro a ha
              have ha4 := hsub ha
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha4 ⊢
              rcases ha4 with rfl | rfl | rfl | rfl
              · exact False.elim ((hB0_mem f hf0).1 ha)
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr rfl)
            have hfeq : f = {u, v, z} := Finset.eq_of_subset_of_card_le hfsub3 (by
              rw [hB3 f (Finset.mem_union_right _ hf0), Finset.card_insert_of_notMem,
                Finset.card_insert_of_notMem, Finset.card_singleton]
              · simp [hvz_ne]
              · simp [huv, huz])
            exact hvznot (hfeq ▸ hf0)
    by_cases h13 : ((E1.erase q) ∩ E3).Nonempty
    · exact hsym_hit E1 E2 hE1 hE2 hp1 hp2 hq1 hq2 hdisj12 h13
    by_cases h23 : ((E2.erase q) ∩ E3).Nonempty
    · obtain ⟨S, hpS, hqS, h2S, h1S, h3S, havoid⟩ :=
        hsym_hit E2 E1 hE2 hE1 hp2 hp1 hq2 hq1 hdisj12.symm h23
      exact ⟨S, hpS, hqS, h1S, h2S, h3S, havoid⟩
    -- Pairwise disjoint: E1.erase q (2), E2.erase q (2), E3 (3) -> 12 triples!
    have hdisj13 : Disjoint (E1.erase q) E3 :=
      Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp h13)
    have hdisj23 : Disjoint (E2.erase q) E3 :=
      Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp h23)
    let Triples : Finset (ℕ × ℕ × ℕ) := (E1.erase q) ×ˢ ((E2.erase q) ×ˢ E3)
    have hTcard : Triples.card = 12 := by
      simp [Triples, hE1', hE2', hE3]
    let bad : Finset ℕ → Finset (ℕ × ℕ × ℕ) := fun f =>
      Triples.filter (fun t => f ⊆ {p, t.1, t.2.1, t.2.2})
    have hbad_p : ∀ f ∈ ℬp, (bad f).card ≤ 3 := by
      intro f hf
      have hf3 : f.card = 3 := hB3 f (Finset.mem_union_left _ hf)
      have hpf : p ∈ f := (hBp_mem f hf).1
      have hfer : (f.erase p).card = 2 := by rw [Finset.card_erase_of_mem hpf, hf3]
      obtain ⟨a, b, hab, hfeq⟩ := card_finset_eq_two hfer
      -- Each of a, b can lie in at most one of E1', E2', E3; pinning 2 coords leaves ≤ 3!
      have hpin : ∀ t ∈ bad f,
          (a = t.1 ∨ a = t.2.1 ∨ a = t.2.2) ∧ (b = t.1 ∨ b = t.2.1 ∨ b = t.2.2) := by
        intro t ht
        have hsub := (Finset.mem_filter.mp ht).2
        have ha_in : a ∈ f.erase p := by rw [hfeq]; simp
        have hb_in : b ∈ f.erase p := by rw [hfeq]; simp
        have ha_mem : a ∈ f := Finset.mem_of_mem_erase ha_in
        have hb_mem : b ∈ f := Finset.mem_of_mem_erase hb_in
        have hap : a ≠ p := (Finset.mem_erase.mp ha_in).1
        have hbp : b ≠ p := (Finset.mem_erase.mp hb_in).1
        have ha4 := hsub ha_mem
        have hb4 := hsub hb_mem
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha4 hb4
        exact ⟨ha4.resolve_left hap, hb4.resolve_left hbp⟩
      by_cases h1 : ∃ t ∈ bad f, (t.1 = a ∧ t.2.1 = b) ∨ (t.1 = b ∧ t.2.1 = a)
      · -- a and b lie in E1' and E2', so t.1 and t.2.1 are uniquely determined!
        obtain ⟨t₀, ht₀, hcase⟩ := h1
        have ht₀T := (Finset.mem_filter.mp ht₀).1
        have hsub : bad f ⊆ ({t₀.1} : Finset ℕ) ×ˢ (({t₀.2.1} : Finset ℕ) ×ˢ E3) := by
          intro t ht
          have htT := (Finset.mem_filter.mp ht).1
          have ht1 : t.1 ∈ E1.erase q := (Finset.mem_product.mp htT).1
          have ht2 : t.2.1 ∈ E2.erase q := (Finset.mem_product.mp (Finset.mem_product.mp htT).2).1
          have ht3 : t.2.2 ∈ E3 := (Finset.mem_product.mp (Finset.mem_product.mp htT).2).2
          have ht01 : t₀.1 ∈ E1.erase q := (Finset.mem_product.mp ht₀T).1
          have ht02 : t₀.2.1 ∈ E2.erase q := (Finset.mem_product.mp (Finset.mem_product.mp ht₀T).2).1
          have ⟨hpa, hpb⟩ := hpin t ht
          rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have h1eq : t.1 = t₀.1 := by
              rcases hpa with h | h | h
              · exact h.symm
              · exact False.elim (Finset.disjoint_left.mp hdisj12 ht01 (h ▸ ht2))
              · exact False.elim (Finset.disjoint_left.mp hdisj13 ht01 (h ▸ ht3))
            have h2eq : t.2.1 = t₀.2.1 := by
              rcases hpb with h | h | h
              · exact False.elim (Finset.disjoint_left.mp hdisj12 (h ▸ ht1) ht02)
              · exact h.symm
              · exact False.elim (Finset.disjoint_left.mp hdisj23 ht02 (h ▸ ht3))
            exact Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr h1eq,
              Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr h2eq, ht3⟩⟩
          · have h1eq : t.1 = t₀.1 := by
              rcases hpb with h | h | h
              · exact h.symm
              · exact False.elim (Finset.disjoint_left.mp hdisj12 ht01 (h ▸ ht2))
              · exact False.elim (Finset.disjoint_left.mp hdisj13 ht01 (h ▸ ht3))
            have h2eq : t.2.1 = t₀.2.1 := by
              rcases hpa with h | h | h
              · exact False.elim (Finset.disjoint_left.mp hdisj12 (h ▸ ht1) ht02)
              · exact h.symm
              · exact False.elim (Finset.disjoint_left.mp hdisj23 ht02 (h ▸ ht3))
            exact Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr h1eq,
              Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr h2eq, ht3⟩⟩
        calc (bad f).card ≤ (({t₀.1} : Finset ℕ) ×ˢ (({t₀.2.1} : Finset ℕ) ×ˢ E3)).card :=
              Finset.card_le_card hsub
          _ = 3 := by simp [hE3]
      · by_cases h2 : ∃ t ∈ bad f, (t.1 = a ∧ t.2.2 = b) ∨ (t.1 = b ∧ t.2.2 = a)
        · obtain ⟨t₀, ht₀, hcase⟩ := h2
          have ht₀T := (Finset.mem_filter.mp ht₀).1
          have hsub : bad f ⊆ ({t₀.1} : Finset ℕ) ×ˢ ((E2.erase q) ×ˢ ({t₀.2.2} : Finset ℕ)) := by
            intro t ht
            have htT := (Finset.mem_filter.mp ht).1
            have ht1 : t.1 ∈ E1.erase q := (Finset.mem_product.mp htT).1
            have ht2 : t.2.1 ∈ E2.erase q := (Finset.mem_product.mp (Finset.mem_product.mp htT).2).1
            have ht3 : t.2.2 ∈ E3 := (Finset.mem_product.mp (Finset.mem_product.mp htT).2).2
            have ht01 : t₀.1 ∈ E1.erase q := (Finset.mem_product.mp ht₀T).1
            have ht03 : t₀.2.2 ∈ E3 := (Finset.mem_product.mp (Finset.mem_product.mp ht₀T).2).2
            have ⟨hpa, hpb⟩ := hpin t ht
            rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · have h1eq : t.1 = t₀.1 := by
                rcases hpa with h | h | h
                · exact h.symm
                · exact False.elim (Finset.disjoint_left.mp hdisj12 ht01 (h ▸ ht2))
                · exact False.elim (Finset.disjoint_left.mp hdisj13 ht01 (h ▸ ht3))
              have h3eq : t.2.2 = t₀.2.2 := by
                rcases hpb with h | h | h
                · exact False.elim (Finset.disjoint_left.mp hdisj13 (h ▸ ht1) ht03)
                · exact False.elim (Finset.disjoint_left.mp hdisj23 (h ▸ ht2) ht03)
                · exact h.symm
              exact Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr h1eq,
                Finset.mem_product.mpr ⟨ht2, Finset.mem_singleton.mpr h3eq⟩⟩
            · have h1eq : t.1 = t₀.1 := by
                rcases hpb with h | h | h
                · exact h.symm
                · exact False.elim (Finset.disjoint_left.mp hdisj12 ht01 (h ▸ ht2))
                · exact False.elim (Finset.disjoint_left.mp hdisj13 ht01 (h ▸ ht3))
              have h3eq : t.2.2 = t₀.2.2 := by
                rcases hpa with h | h | h
                · exact False.elim (Finset.disjoint_left.mp hdisj13 (h ▸ ht1) ht03)
                · exact False.elim (Finset.disjoint_left.mp hdisj23 (h ▸ ht2) ht03)
                · exact h.symm
              exact Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr h1eq,
                Finset.mem_product.mpr ⟨ht2, Finset.mem_singleton.mpr h3eq⟩⟩
          calc (bad f).card ≤ (({t₀.1} : Finset ℕ) ×ˢ ((E2.erase q) ×ˢ ({t₀.2.2} : Finset ℕ))).card :=
                Finset.card_le_card hsub
            _ ≤ 3 := by
                rw [Finset.card_product, Finset.card_product, Finset.card_singleton,
                  Finset.card_singleton, hE2']; omega
        · by_cases h3 : ∃ t ∈ bad f, (t.2.1 = a ∧ t.2.2 = b) ∨ (t.2.1 = b ∧ t.2.2 = a)
          · obtain ⟨t₀, ht₀, hcase⟩ := h3
            have ht₀T := (Finset.mem_filter.mp ht₀).1
            have hsub : bad f ⊆ (E1.erase q) ×ˢ (({t₀.2.1} : Finset ℕ) ×ˢ ({t₀.2.2} : Finset ℕ)) := by
              intro t ht
              have htT := (Finset.mem_filter.mp ht).1
              have ht1 : t.1 ∈ E1.erase q := (Finset.mem_product.mp htT).1
              have ht2 : t.2.1 ∈ E2.erase q := (Finset.mem_product.mp (Finset.mem_product.mp htT).2).1
              have ht3 : t.2.2 ∈ E3 := (Finset.mem_product.mp (Finset.mem_product.mp htT).2).2
              have ht02 : t₀.2.1 ∈ E2.erase q := (Finset.mem_product.mp (Finset.mem_product.mp ht₀T).2).1
              have ht03 : t₀.2.2 ∈ E3 := (Finset.mem_product.mp (Finset.mem_product.mp ht₀T).2).2
              have ⟨hpa, hpb⟩ := hpin t ht
              rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · have h2eq : t.2.1 = t₀.2.1 := by
                  rcases hpa with h | h | h
                  · exact False.elim (Finset.disjoint_left.mp hdisj12 (h ▸ ht1) ht02)
                  · exact h.symm
                  · exact False.elim (Finset.disjoint_left.mp hdisj23 ht02 (h ▸ ht3))
                have h3eq : t.2.2 = t₀.2.2 := by
                  rcases hpb with h | h | h
                  · exact False.elim (Finset.disjoint_left.mp hdisj13 (h ▸ ht1) ht03)
                  · exact False.elim (Finset.disjoint_left.mp hdisj23 (h ▸ ht2) ht03)
                  · exact h.symm
                exact Finset.mem_product.mpr ⟨ht1,
                  Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr h2eq, Finset.mem_singleton.mpr h3eq⟩⟩
              · have h2eq : t.2.1 = t₀.2.1 := by
                  rcases hpb with h | h | h
                  · exact False.elim (Finset.disjoint_left.mp hdisj12 (h ▸ ht1) ht02)
                  · exact h.symm
                  · exact False.elim (Finset.disjoint_left.mp hdisj23 ht02 (h ▸ ht3))
                have h3eq : t.2.2 = t₀.2.2 := by
                  rcases hpa with h | h | h
                  · exact False.elim (Finset.disjoint_left.mp hdisj13 (h ▸ ht1) ht03)
                  · exact False.elim (Finset.disjoint_left.mp hdisj23 (h ▸ ht2) ht03)
                  · exact h.symm
                exact Finset.mem_product.mpr ⟨ht1,
                  Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr h2eq, Finset.mem_singleton.mpr h3eq⟩⟩
            calc (bad f).card ≤ ((E1.erase q) ×ˢ (({t₀.2.1} : Finset ℕ) ×ˢ ({t₀.2.2} : Finset ℕ))).card :=
                  Finset.card_le_card hsub
              _ ≤ 3 := by
                  rw [Finset.card_product, Finset.card_product, Finset.card_singleton,
                    Finset.card_singleton, hE1']; omega
          · have hemp : bad f = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro t ht
              have ⟨hpa, hpb⟩ := hpin t ht
              rcases hpa with rfl | rfl | rfl <;> rcases hpb with h' | h' | h'
              · exact hab h'.symm
              · exact h1 ⟨t, ht, Or.inl ⟨rfl, h'.symm⟩⟩
              · exact h2 ⟨t, ht, Or.inl ⟨rfl, h'.symm⟩⟩
              · exact h1 ⟨t, ht, Or.inr ⟨h'.symm, rfl⟩⟩
              · exact hab h'.symm
              · exact h3 ⟨t, ht, Or.inl ⟨rfl, h'.symm⟩⟩
              · exact h2 ⟨t, ht, Or.inr ⟨h'.symm, rfl⟩⟩
              · exact h3 ⟨t, ht, Or.inr ⟨h'.symm, rfl⟩⟩
              · exact hab h'.symm
            simp [hemp]
    have hbad_0 : ∀ f ∈ ℬ0, (bad f).card ≤ 1 := by
      intro f hf
      rw [Finset.card_le_one]
      intro t₁ ht₁ t₂ ht₂
      have hf3 : f.card = 3 := hB3 f (Finset.mem_union_right _ hf)
      have hnp : p ∉ f := (hB0_mem f hf).1
      have hsub1 : f ⊆ {t₁.1, t₁.2.1, t₁.2.2} := fun a ha => by
        have h := (Finset.mem_filter.mp ht₁).2 ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
        exact h.resolve_left (fun hap => hnp (hap ▸ ha))
      have hsub2 : f ⊆ {t₂.1, t₂.2.1, t₂.2.2} := fun a ha => by
        have h := (Finset.mem_filter.mp ht₂).2 ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
        exact h.resolve_left (fun hap => hnp (hap ▸ ha))
      have heq1 : f = {t₁.1, t₁.2.1, t₁.2.2} :=
        Finset.eq_of_subset_of_card_le hsub1 (by rw [hf3]; exact Finset.card_le_three)
      have heq2 : f = {t₂.1, t₂.2.1, t₂.2.2} :=
        Finset.eq_of_subset_of_card_le hsub2 (by rw [hf3]; exact Finset.card_le_three)
      have hset : ({t₁.1, t₁.2.1, t₁.2.2} : Finset ℕ) = {t₂.1, t₂.2.1, t₂.2.2} := heq1.symm.trans heq2
      have ht₁T := (Finset.mem_filter.mp ht₁).1
      have ht₂T := (Finset.mem_filter.mp ht₂).1
      have h1a : t₁.1 ∈ E1.erase q := (Finset.mem_product.mp ht₁T).1
      have h1b : t₁.2.1 ∈ E2.erase q := (Finset.mem_product.mp (Finset.mem_product.mp ht₁T).2).1
      have h1c : t₁.2.2 ∈ E3 := (Finset.mem_product.mp (Finset.mem_product.mp ht₁T).2).2
      have h2a : t₂.1 ∈ E1.erase q := (Finset.mem_product.mp ht₂T).1
      have h2b : t₂.2.1 ∈ E2.erase q := (Finset.mem_product.mp (Finset.mem_product.mp ht₂T).2).1
      have h2c : t₂.2.2 ∈ E3 := (Finset.mem_product.mp (Finset.mem_product.mp ht₂T).2).2
      have ha : t₁.1 = t₂.1 := by
        have hm : t₁.1 ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Finset ℕ) := by rw [← hset]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact h
        · exact False.elim (Finset.disjoint_left.mp hdisj12 h1a (h ▸ h2b))
        · exact False.elim (Finset.disjoint_left.mp hdisj13 h1a (h ▸ h2c))
      have hb : t₁.2.1 = t₂.2.1 := by
        have hm : t₁.2.1 ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Finset ℕ) := by rw [← hset]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact False.elim (Finset.disjoint_left.mp hdisj12 (h ▸ h2a) h1b)
        · exact h
        · exact False.elim (Finset.disjoint_left.mp hdisj23 h1b (h ▸ h2c))
      have hc : t₁.2.2 = t₂.2.2 := by
        have hm : t₁.2.2 ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Finset ℕ) := by rw [← hset]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact False.elim (Finset.disjoint_left.mp hdisj13 (h ▸ h2a) h1c)
        · exact False.elim (Finset.disjoint_left.mp hdisj23 (h ▸ h2b) h1c)
        · exact h
      exact Prod.ext ha (Prod.ext hb hc)
    have hlt : ((ℬp ∪ ℬ0).biUnion bad).card < Triples.card := by
      have h1 : ((ℬp ∪ ℬ0).biUnion bad).card ≤ (ℬp.biUnion bad).card + (ℬ0.biUnion bad).card := by
        rw [Finset.union_biUnion]
        exact Finset.card_union_le _ _
      have h2 : (ℬp.biUnion bad).card ≤ ℬp.card * 3 := by
        calc (ℬp.biUnion bad).card ≤ ∑ f ∈ ℬp, (bad f).card := Finset.card_biUnion_le
          _ ≤ ∑ _f ∈ ℬp, 3 := Finset.sum_le_sum hbad_p
          _ = ℬp.card * 3 := by simp
      have h3 : (ℬ0.biUnion bad).card ≤ ℬ0.card := by
        calc (ℬ0.biUnion bad).card ≤ ∑ f ∈ ℬ0, (bad f).card := Finset.card_biUnion_le
          _ ≤ ∑ _f ∈ ℬ0, 1 := Finset.sum_le_sum hbad_0
          _ = ℬ0.card := by simp
      omega
    have hex : ∃ t ∈ Triples, t ∉ (ℬp ∪ ℬ0).biUnion bad := by
      by_contra hall
      push Not at hall
      have := Finset.card_le_card (show Triples ⊆ (ℬp ∪ ℬ0).biUnion bad from hall)
      omega
    obtain ⟨t, htT, htnot⟩ := hex
    have ht1 : t.1 ∈ E1.erase q := (Finset.mem_product.mp htT).1
    have ht2 : t.2.1 ∈ E2.erase q := (Finset.mem_product.mp (Finset.mem_product.mp htT).2).1
    have ht3 : t.2.2 ∈ E3 := (Finset.mem_product.mp (Finset.mem_product.mp htT).2).2
    refine ⟨{p, t.1, t.2.1, t.2.2}, by simp, ?_,
      ⟨t.1, Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase ht1, by simp⟩⟩,
      ⟨t.2.1, Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase ht2, by simp⟩⟩,
      ⟨t.2.2, Finset.mem_inter.mpr ⟨ht3, by simp⟩⟩, ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hpq.symm, (Finset.mem_erase.mp ht1).1.symm, (Finset.mem_erase.mp ht2).1.symm,
        fun h => hq3 (h ▸ ht3)⟩
    · intro f hf hsub
      exact htnot (Finset.mem_biUnion.mpr ⟨f, hf, Finset.mem_filter.mpr ⟨htT, hsub⟩⟩)

/-! #### Probabilistic hitting-set bounds for `a = 6, b ≤ 7, Δ ≤ 2, ν ∈ {2, 3}` -/

private inductive PairGroup
  | pair2 (x1 x2 : ℕ)
  | pair1 (x u1 u2 v1 v2 : ℕ)

private def PairGroup.isPivot (p : PairGroup) (c : ℕ) : Prop :=
  match p with
  | .pair2 x1 x2 => c = x1 ∨ c = x2
  | .pair1 x _ _ _ _ => c = x

private def PairGroup.hasNonPivot (p : PairGroup) (c : ℕ) : Prop :=
  match p with
  | .pair2 _ _ => False
  | .pair1 _ u1 u2 v1 v2 => c = u1 ∨ c = u2 ∨ c = v1 ∨ c = v2

private def PairGroup.hasElem (p : PairGroup) (c : ℕ) : Prop :=
  p.isPivot c ∨ p.hasNonPivot c

private def PairGroup.WF (p : PairGroup) : Prop :=
  match p with
  | .pair2 x1 x2 => x1 ≠ x2
  | .pair1 x u1 u2 v1 v2 =>
      x ≠ u1 ∧ x ≠ u2 ∧ x ≠ v1 ∧ x ≠ v2 ∧
      u1 ≠ u2 ∧ u1 ≠ v1 ∧ u1 ≠ v2 ∧ u2 ≠ v1 ∧ u2 ≠ v2 ∧ v1 ≠ v2

private lemma PairGroup.not_hasNonPivot_of_isPivot {p : PairGroup} (hWF : p.WF) {z : ℕ}
    (hp : p.isPivot z) : ¬ p.hasNonPivot z := by
  cases p with
  | pair2 _ _ => exact id
  | pair1 x u1 u2 v1 v2 =>
    obtain ⟨h1, h2, h3, h4, _⟩ := hWF
    simp only [PairGroup.isPivot] at hp
    subst hp
    simp [PairGroup.hasNonPivot, h1, h2, h3, h4]

private def PairGroup.Hits (p : PairGroup) (S : Finset ℕ) : Prop :=
  match p with
  | .pair2 x1 x2 => x1 ∈ S ∨ x2 ∈ S
  | .pair1 x u1 u2 v1 v2 => (x ∈ S ∨ u1 ∈ S ∨ u2 ∈ S) ∧ (x ∈ S ∨ v1 ∈ S ∨ v2 ∈ S)

private def evalNil (T : Finset ℕ) : ℚ := if T = ∅ then 1 else 0

private def evalPair (p : PairGroup) (f : Finset ℕ → ℚ) (T : Finset ℕ) : ℚ :=
  match p with
  | .pair2 x1 x2 => (1 / 2) * f (T.erase x1) + (1 / 2) * f (T.erase x2)
  | .pair1 x u1 u2 v1 v2 =>
      (1 / 2) * f (T.erase x) +
      (1 / 8) * f ((T.erase u1).erase v1) + (1 / 8) * f ((T.erase u1).erase v2) +
      (1 / 8) * f ((T.erase u2).erase v1) + (1 / 8) * f ((T.erase u2).erase v2)

private def evalSingle (w1 w2 w3 : ℕ) (f : Finset ℕ → ℚ) (T : Finset ℕ) : ℚ :=
  (1 / 3) * f (T.erase w1) + (1 / 3) * f (T.erase w2) + (1 / 3) * f (T.erase w3)

private lemma exists_of_evalPair_sum_lt (p : PairGroup) (f : Finset ℕ → ℚ)
    (L : List (Finset ℕ)) (hlt : (L.map (evalPair p f)).sum < 1) :
    ∃ O : Finset ℕ, p.Hits O ∧ ((L.map (fun T => T \ O)).map f).sum < 1 := by
  have hsum_erase : ∀ (O : Finset ℕ),
      ((L.map (fun T => T \ O)).map f).sum = (L.map (fun T => f (T \ O))).sum := by
    intro O; rw [List.map_map]; rfl
  cases p with
  | pair2 x1 x2 =>
    have hsplit : (L.map (evalPair (.pair2 x1 x2) f)).sum =
        (1 / 2 : ℚ) * (L.map (fun T => f (T \ {x1}))).sum +
        (1 / 2 : ℚ) * (L.map (fun T => f (T \ {x2}))).sum := by
      clear hlt hsum_erase
      induction L with
      | nil => simp
      | cons T ts ih =>
        simp only [List.map_cons, List.sum_cons, evalPair]
        rw [ih, ← Finset.sdiff_singleton_eq_erase, ← Finset.sdiff_singleton_eq_erase]
        ring
    rw [hsplit] at hlt
    by_cases h1 : (L.map (fun T => f (T \ {x1}))).sum < 1
    · exact ⟨{x1}, Or.inl (by simp), by rwa [hsum_erase]⟩
    · exact ⟨{x2}, Or.inr (by simp), by rw [hsum_erase]; linarith⟩
  | pair1 x u1 u2 v1 v2 =>
    have hpair_sdiff : ∀ (T : Finset ℕ) (a b : ℕ), (T.erase a).erase b = T \ {a, b} := by
      intro T a b
      ext z
      simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
      tauto
    have hsplit : (L.map (evalPair (.pair1 x u1 u2 v1 v2) f)).sum =
        (1 / 2 : ℚ) * (L.map (fun T => f (T \ {x}))).sum +
        (1 / 8 : ℚ) * (L.map (fun T => f (T \ {u1, v1}))).sum +
        (1 / 8 : ℚ) * (L.map (fun T => f (T \ {u1, v2}))).sum +
        (1 / 8 : ℚ) * (L.map (fun T => f (T \ {u2, v1}))).sum +
        (1 / 8 : ℚ) * (L.map (fun T => f (T \ {u2, v2}))).sum := by
      clear hlt hsum_erase
      induction L with
      | nil => simp
      | cons T ts ih =>
        simp only [List.map_cons, List.sum_cons, evalPair]
        rw [ih, ← Finset.sdiff_singleton_eq_erase, hpair_sdiff, hpair_sdiff, hpair_sdiff, hpair_sdiff]
        ring
    rw [hsplit] at hlt
    by_cases h0 : (L.map (fun T => f (T \ {x}))).sum < 1
    · exact ⟨{x}, ⟨Or.inl (by simp), Or.inl (by simp)⟩, by rwa [hsum_erase]⟩
    by_cases h1 : (L.map (fun T => f (T \ {u1, v1}))).sum < 1
    · exact ⟨{u1, v1}, ⟨Or.inr (Or.inl (by simp)), Or.inr (Or.inl (by simp))⟩, by rwa [hsum_erase]⟩
    by_cases h2 : (L.map (fun T => f (T \ {u1, v2}))).sum < 1
    · exact ⟨{u1, v2}, ⟨Or.inr (Or.inl (by simp)), Or.inr (Or.inr (by simp))⟩, by rwa [hsum_erase]⟩
    by_cases h3 : (L.map (fun T => f (T \ {u2, v1}))).sum < 1
    · exact ⟨{u2, v1}, ⟨Or.inr (Or.inr (by simp)), Or.inr (Or.inl (by simp))⟩, by rwa [hsum_erase]⟩
    · exact ⟨{u2, v2}, ⟨Or.inr (Or.inr (by simp)), Or.inr (Or.inr (by simp))⟩, by
        rw [hsum_erase]; linarith⟩

private lemma exists_of_evalSingle_sum_lt (w1 w2 w3 : ℕ) (f : Finset ℕ → ℚ)
    (L : List (Finset ℕ)) (hlt : (L.map (evalSingle w1 w2 w3 f)).sum < 1) :
    ∃ w ∈ ({w1, w2, w3} : Finset ℕ), ((L.map (fun T => T \ {w})).map f).sum < 1 := by
  have hsum_erase : ∀ (w : ℕ),
      ((L.map (fun T => T \ {w})).map f).sum = (L.map (fun T => f (T \ {w}))).sum := by
    intro w; rw [List.map_map]; rfl
  have hsplit : (L.map (evalSingle w1 w2 w3 f)).sum =
      (1 / 3 : ℚ) * (L.map (fun T => f (T \ {w1}))).sum +
      (1 / 3 : ℚ) * (L.map (fun T => f (T \ {w2}))).sum +
      (1 / 3 : ℚ) * (L.map (fun T => f (T \ {w3}))).sum := by
    clear hlt hsum_erase
    induction L with
    | nil => simp
    | cons T ts ih =>
      simp only [List.map_cons, List.sum_cons, evalSingle]
      rw [ih, ← Finset.sdiff_singleton_eq_erase, ← Finset.sdiff_singleton_eq_erase,
        ← Finset.sdiff_singleton_eq_erase]
      ring
  rw [hsplit] at hlt
  by_cases h1 : (L.map (fun T => f (T \ {w1}))).sum < 1
  · exact ⟨w1, by simp, by rwa [hsum_erase]⟩
  by_cases h2 : (L.map (fun T => f (T \ {w2}))).sum < 1
  · exact ⟨w2, by simp, by rwa [hsum_erase]⟩
  · exact ⟨w3, by simp, by rw [hsum_erase]; linarith⟩

private lemma not_mem_empty_of_evalNil_lt (L : List (Finset ℕ))
    (hlt : (L.map evalNil).sum < 1) : ∅ ∉ L := by
  intro hmem
  have hge : 1 ≤ (L.map evalNil).sum := by
    clear hlt
    induction L with
    | nil => simp at hmem
    | cons T ts ih =>
      simp only [List.map_cons, List.sum_cons]
      have hnn : ∀ l : List (Finset ℕ), 0 ≤ (l.map evalNil).sum := by
        intro l; induction l with
        | nil => simp
        | cons x xs ihx => simp [evalNil]; split_ifs <;> linarith
      rcases List.mem_cons.mp hmem with rfl | hts
      · simp [evalNil]; linarith [hnn ts]
      · have := ih hts
        have hT : 0 ≤ evalNil T := by simp [evalNil]; split_ifs <;> norm_num
        linarith
  linarith

/-! #### Exact bounds on `prob1`, `prob2`, `prob3`, and `probS2P2` -/

private def prob1 (p : PairGroup) : Finset ℕ → ℚ := evalPair p evalNil
private def prob2 (p1 p2 : PairGroup) : Finset ℕ → ℚ := evalPair p1 (prob1 p2)
private def prob3 (p1 p2 p3 : PairGroup) : Finset ℕ → ℚ := evalPair p1 (prob2 p2 p3)

private lemma prob1_empty (p : PairGroup) : prob1 p ∅ = 1 := by
  cases p <;> simp [prob1, evalPair, evalNil] <;> norm_num

private lemma prob1_nonneg (p : PairGroup) (T : Finset ℕ) : 0 ≤ prob1 p T := by
  cases p <;> simp only [prob1, evalPair, evalNil] <;> repeat' split_ifs <;> norm_num

private lemma erase_singleton_ne {a y : ℕ} (h : a ≠ y) : ({a} : Finset ℕ).erase y = {a} :=
  Finset.erase_eq_of_notMem (by simp [h.symm])

private lemma erase_pair_left {a b : ℕ} (hab : a ≠ b) : ({a, b} : Finset ℕ).erase a = {b} := by
  ext z; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun ⟨h1, h2⟩ => h2.resolve_left h1, fun h => ⟨h ▸ hab.symm, Or.inr h⟩⟩

private lemma erase_pair_right {a b : ℕ} (hab : a ≠ b) : ({a, b} : Finset ℕ).erase b = {a} := by
  rw [Finset.pair_comm]; exact erase_pair_left hab.symm

private lemma erase_triple_1 {a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c) :
    ({a, b, c} : Finset ℕ).erase a = {b, c} := by
  ext z; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, rfl | h2⟩; exact (h1 rfl).elim; exact h2
  · rintro (rfl | rfl)
    · exact ⟨hab.symm, Or.inr (Or.inl rfl)⟩
    · exact ⟨hac.symm, Or.inr (Or.inr rfl)⟩

private lemma erase_triple_2 {a b c : ℕ} (hab : a ≠ b) (hbc : b ≠ c) :
    ({a, b, c} : Finset ℕ).erase b = {a, c} := by
  have h : ({a, b, c} : Finset ℕ) = {b, a, c} := by ext z; simp; tauto
  rw [h]; exact erase_triple_1 hab.symm hbc

private lemma erase_triple_3 {a b c : ℕ} (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset ℕ).erase c = {a, b} := by
  have h : ({a, b, c} : Finset ℕ) = {c, a, b} := by ext z; simp; tauto
  rw [h]; exact erase_triple_1 hac.symm hbc.symm

private lemma prob1_single_le (p : PairGroup) (hWF : p.WF) (a : ℕ) :
    prob1 p {a} ≤ 1 / 2 := by
  cases p with
  | pair2 x1 x2 =>
    simp only [PairGroup.WF] at hWF
    simp only [prob1, evalPair, evalNil]
    by_cases h1 : a = x1
    · subst h1; simp [erase_singleton_ne hWF]
    · by_cases h2 : a = x2
      · subst h2; simp [erase_singleton_ne hWF.symm]
      · simp [erase_singleton_ne h1, erase_singleton_ne h2]
  | pair1 x u1 u2 v1 v2 =>
    obtain ⟨hx1, hx2, hx3, hx4, h12, h13, h14, h23, h24, h34⟩ := hWF
    simp only [prob1, evalPair, evalNil]
    by_cases hax : a = x
    · subst hax
      simp [erase_singleton_ne hx1, erase_singleton_ne hx2, erase_singleton_ne hx3,
        erase_singleton_ne hx4]
    · by_cases hau1 : a = u1
      · subst hau1
        simp [erase_singleton_ne hx1.symm, erase_singleton_ne h12, erase_singleton_ne h13,
          erase_singleton_ne h14]
        norm_num
      · by_cases hau2 : a = u2
        · subst hau2
          simp [erase_singleton_ne hx2.symm, erase_singleton_ne h12.symm, erase_singleton_ne h23,
            erase_singleton_ne h24]
          norm_num
        · by_cases hav1 : a = v1
          · subst hav1
            simp [erase_singleton_ne hx3.symm, erase_singleton_ne h13.symm,
              erase_singleton_ne h23.symm, erase_singleton_ne h34]
            norm_num
          · by_cases hav2 : a = v2
            · subst hav2
              simp [erase_singleton_ne hx4.symm, erase_singleton_ne h14.symm,
                erase_singleton_ne h24.symm, erase_singleton_ne h34.symm]
              norm_num
            · simp [erase_singleton_ne hax, erase_singleton_ne hau1, erase_singleton_ne hau2,
                erase_singleton_ne hav1, erase_singleton_ne hav2]

private lemma prob1_single_not_pivot (p : PairGroup) (hWF : p.WF) {a : ℕ}
    (hnp : ¬ p.isPivot a) : prob1 p {a} ≤ 1 / 4 := by
  cases p with
  | pair2 x1 x2 =>
    simp only [PairGroup.isPivot, not_or] at hnp
    simp [prob1, evalPair, evalNil, erase_singleton_ne hnp.1, erase_singleton_ne hnp.2]
  | pair1 x u1 u2 v1 v2 =>
    simp only [PairGroup.isPivot] at hnp
    obtain ⟨hx1, hx2, hx3, hx4, h12, h13, h14, h23, h24, h34⟩ := hWF
    simp only [prob1, evalPair, evalNil]
    by_cases hau1 : a = u1
    · subst hau1
      simp [erase_singleton_ne hnp, erase_singleton_ne h12, erase_singleton_ne h13,
        erase_singleton_ne h14]; norm_num
    · by_cases hau2 : a = u2
      · subst hau2
        simp [erase_singleton_ne hnp, erase_singleton_ne h12.symm, erase_singleton_ne h23,
          erase_singleton_ne h24]; norm_num
      · by_cases hav1 : a = v1
        · subst hav1
          simp [erase_singleton_ne hnp, erase_singleton_ne h13.symm,
            erase_singleton_ne h23.symm, erase_singleton_ne h34]; norm_num
        · by_cases hav2 : a = v2
          · subst hav2
            simp [erase_singleton_ne hnp, erase_singleton_ne h14.symm,
              erase_singleton_ne h24.symm, erase_singleton_ne h34.symm]; norm_num
          · simp [erase_singleton_ne hnp, erase_singleton_ne hau1, erase_singleton_ne hau2,
              erase_singleton_ne hav1, erase_singleton_ne hav2]

private lemma prob1_single_not_mem (p : PairGroup) {a : ℕ} (hnm : ¬ p.hasElem a) :
    prob1 p {a} = 0 := by
  cases p with
  | pair2 x1 x2 =>
    simp only [PairGroup.hasElem, PairGroup.isPivot, PairGroup.hasNonPivot, or_false, not_or] at hnm
    simp [prob1, evalPair, evalNil, erase_singleton_ne hnm.1, erase_singleton_ne hnm.2]
  | pair1 x u1 u2 v1 v2 =>
    simp only [PairGroup.hasElem, PairGroup.isPivot, PairGroup.hasNonPivot, not_or] at hnm
    obtain ⟨h1, h2, h3, h4, h5⟩ := hnm
    simp [prob1, evalPair, evalNil, erase_singleton_ne h1, erase_singleton_ne h2,
      erase_singleton_ne h3, erase_singleton_ne h4, erase_singleton_ne h5]

private lemma erase_pair_eq_empty_iff {a b y z : ℕ} (hab : a ≠ b) :
    (({a, b} : Finset ℕ).erase y).erase z = ∅ ↔ (a = y ∧ b = z) ∨ (a = z ∧ b = y) := by
  constructor
  · intro h
    have ha : a ∉ (({a, b} : Finset ℕ).erase y).erase z := by rw [h]; exact Finset.notMem_empty a
    have hb : b ∉ (({a, b} : Finset ℕ).erase y).erase z := by rw [h]; exact Finset.notMem_empty b
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton, true_or, or_true,
      and_true, not_and, not_not] at ha hb
    by_cases haz : a = z
    · right
      by_cases hbz : b = z
      · exact False.elim (hab (haz.trans hbz.symm))
      · exact ⟨haz, hb hbz⟩
    · left
      have hay := ha haz
      by_cases hbz : b = z
      · exact ⟨hay, hbz⟩
      · exact False.elim (hab (hay.trans (hb hbz).symm))
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · ext w; simp; tauto
    · ext w; simp; tauto

private lemma prob1_pair_le (p : PairGroup) (hWF : p.WF) {a b : ℕ} (hab : a ≠ b) :
    prob1 p {a, b} ≤ 1 / 8 := by
  have h1 : ∀ y : ℕ, ({a, b} : Finset ℕ).erase y ≠ ∅ := by
    intro y h
    have hc := Finset.card_pair hab
    have := Finset.card_erase_le (s := ({a, b} : Finset ℕ)) (a := y)
    have h2 : (({a, b} : Finset ℕ).erase y).card ≥ ({a, b} : Finset ℕ).card - 1 :=
      Finset.pred_card_le_card_erase
    rw [h, Finset.card_empty, hc] at h2
    omega
  cases p with
  | pair2 x1 x2 =>
    simp [prob1, evalPair, evalNil, h1]
  | pair1 x u1 u2 v1 v2 =>
    obtain ⟨hx1, hx2, hx3, hx4, h12, h13, h14, h23, h24, h34⟩ := hWF
    simp only [prob1, evalPair, evalNil, h1, ↓reduceIte, mul_zero, zero_add]
    simp only [erase_pair_eq_empty_iff hab]
    -- At most one of the 4 pairs {u_i, v_j} can equal {a, b}!
    have hdisj : ∀ (y1 z1 y2 z2 : ℕ),
        (y1 ≠ y2 ∨ z1 ≠ z2) → y1 ≠ z1 → y2 ≠ z2 → y1 ≠ z2 → y2 ≠ z1 →
        ¬ (((a = y1 ∧ b = z1) ∨ (a = z1 ∧ b = y1)) ∧
           ((a = y2 ∧ b = z2) ∨ (a = z2 ∧ b = y2))) := by
      intro y1 z1 y2 z2 hne _ _ h14' h23' ⟨hA, hB⟩
      rcases hA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hB with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · exact hne.elim (fun h => h h1') (fun h => h h2')
      · exact h14' h1'
      · exact h23' h1'.symm
      · exact hne.elim (fun h => h h2') (fun h => h h1')
    have hsum_le : ∀ (P1 P2 P3 P4 : Prop) [Decidable P1] [Decidable P2] [Decidable P3] [Decidable P4],
        ¬ (P1 ∧ P2) → ¬ (P1 ∧ P3) → ¬ (P1 ∧ P4) → ¬ (P2 ∧ P3) → ¬ (P2 ∧ P4) → ¬ (P3 ∧ P4) →
        (1 / 8 : ℚ) * (if P1 then 1 else 0) + (1 / 8) * (if P2 then 1 else 0) +
        (1 / 8) * (if P3 then 1 else 0) + (1 / 8) * (if P4 then 1 else 0) ≤ 1 / 8 := by
      intro P1 P2 P3 P4 _ _ _ _ h12' h13' h14' h23' h24' h34'
      by_cases h1' : P1
      · have h2n : ¬ P2 := fun h => h12' ⟨h1', h⟩
        have h3n : ¬ P3 := fun h => h13' ⟨h1', h⟩
        have h4n : ¬ P4 := fun h => h14' ⟨h1', h⟩
        simp only [h1', h2n, h3n, h4n, ↓reduceIte]; norm_num
      · by_cases h2' : P2
        · have h3n : ¬ P3 := fun h => h23' ⟨h2', h⟩
          have h4n : ¬ P4 := fun h => h24' ⟨h2', h⟩
          simp only [h1', h2', h3n, h4n, ↓reduceIte]; norm_num
        · by_cases h3' : P3
          · have h4n : ¬ P4 := fun h => h34' ⟨h3', h⟩
            simp only [h1', h2', h3', h4n, ↓reduceIte]; norm_num
          · by_cases h4' : P4
            · simp only [h1', h2', h3', h4', ↓reduceIte]; norm_num
            · simp only [h1', h2', h3', h4', ↓reduceIte]; norm_num
    exact hsum_le _ _ _ _
      (hdisj u1 v1 u1 v2 (Or.inr h34) h13 h14 h14 h13)
      (hdisj u1 v1 u2 v1 (Or.inl h12) h13 h23 h13 h23)
      (hdisj u1 v1 u2 v2 (Or.inl h12) h13 h24 h14 h23)
      (hdisj u1 v2 u2 v1 (Or.inl h12) h14 h23 h13 h24)
      (hdisj u1 v2 u2 v2 (Or.inl h12) h14 h24 h14 h24)
      (hdisj u2 v1 u2 v2 (Or.inr h34) h23 h24 h24 h23)

private lemma prob1_pair_zero_of_not_nonpivot (p : PairGroup) {a b : ℕ} (hab : a ≠ b)
    (hnot : ¬ p.hasNonPivot a ∨ ¬ p.hasNonPivot b) : prob1 p {a, b} = 0 := by
  have h1 : ∀ y : ℕ, ({a, b} : Finset ℕ).erase y ≠ ∅ := by
    intro y h
    have h2 : (({a, b} : Finset ℕ).erase y).card ≥ ({a, b} : Finset ℕ).card - 1 :=
      Finset.pred_card_le_card_erase
    rw [h, Finset.card_empty, Finset.card_pair hab] at h2
    omega
  cases p with
  | pair2 x1 x2 => simp [prob1, evalPair, evalNil, h1]
  | pair1 x u1 u2 v1 v2 =>
    simp only [prob1, evalPair, evalNil, h1, ↓reduceIte, mul_zero, zero_add]
    simp only [erase_pair_eq_empty_iff hab]
    simp only [PairGroup.hasNonPivot, not_or] at hnot
    have hkill : ∀ y z : ℕ, (y = u1 ∨ y = u2) → (z = v1 ∨ z = v2) →
        ¬ ((a = y ∧ b = z) ∨ (a = z ∧ b = y)) := by
      intro y z hy hz h
      rcases hnot with ⟨ha1, ha2, ha3, ha4⟩ | ⟨hb1, hb2, hb3, hb4⟩
      · rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · rcases hy with rfl | rfl <;> contradiction
        · rcases hz with rfl | rfl <;> contradiction
      · rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · rcases hz with rfl | rfl <;> contradiction
        · rcases hy with rfl | rfl <;> contradiction
    simp [hkill u1 v1 (Or.inl rfl) (Or.inl rfl), hkill u1 v2 (Or.inl rfl) (Or.inr rfl),
      hkill u2 v1 (Or.inr rfl) (Or.inl rfl), hkill u2 v2 (Or.inr rfl) (Or.inr rfl)]

private lemma prob1_triple_zero (p : PairGroup) {a b c : ℕ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : prob1 p {a, b, c} = 0 := by
  have hcard : ({a, b, c} : Finset ℕ).card = 3 := by
    simp [Finset.card_insert_of_notMem, hab, hac, hbc]
  have h1 : ∀ y : ℕ, ({a, b, c} : Finset ℕ).erase y ≠ ∅ := by
    intro y h
    have h2 : (({a, b, c} : Finset ℕ).erase y).card ≥ ({a, b, c} : Finset ℕ).card - 1 :=
      Finset.pred_card_le_card_erase
    rw [h, Finset.card_empty, hcard] at h2; omega
  have h2 : ∀ y z : ℕ, (({a, b, c} : Finset ℕ).erase y).erase z ≠ ∅ := by
    intro y z h
    have h3 : ((({a, b, c} : Finset ℕ).erase y).erase z).card ≥
        (({a, b, c} : Finset ℕ).erase y).card - 1 := Finset.pred_card_le_card_erase
    have h4 : (({a, b, c} : Finset ℕ).erase y).card ≥ ({a, b, c} : Finset ℕ).card - 1 :=
      Finset.pred_card_le_card_erase
    rw [h, Finset.card_empty] at h3
    rw [hcard] at h4
    omega
  cases p <;> simp [prob1, evalPair, evalNil, h1, h2]

private lemma prob1_eq_zero_of_exists_not_mem (p : PairGroup) {T : Finset ℕ}
    (h : ∃ z ∈ T, ¬ p.hasElem z) : prob1 p T = 0 := by
  obtain ⟨z, hzT, hzn⟩ := h
  cases p with
  | pair2 x1 x2 =>
    simp only [PairGroup.hasElem, PairGroup.isPivot, PairGroup.hasNonPivot, or_false, not_or] at hzn
    have h1 : T.erase x1 ≠ ∅ := Finset.nonempty_iff_ne_empty.mp
      ⟨z, Finset.mem_erase.mpr ⟨hzn.1, hzT⟩⟩
    have h2 : T.erase x2 ≠ ∅ := Finset.nonempty_iff_ne_empty.mp
      ⟨z, Finset.mem_erase.mpr ⟨hzn.2, hzT⟩⟩
    simp [prob1, evalPair, evalNil, h1, h2]
  | pair1 x u1 u2 v1 v2 =>
    simp only [PairGroup.hasElem, PairGroup.isPivot, PairGroup.hasNonPivot, not_or] at hzn
    obtain ⟨h1, h2, h3, h4, h5⟩ := hzn
    have he : ∀ y : ℕ, z ≠ y → T.erase y ≠ ∅ := fun y hzy =>
      Finset.nonempty_iff_ne_empty.mp ⟨z, Finset.mem_erase.mpr ⟨hzy, hzT⟩⟩
    have he2 : ∀ y w : ℕ, z ≠ y → z ≠ w → (T.erase y).erase w ≠ ∅ := fun y w hzy hzw =>
      Finset.nonempty_iff_ne_empty.mp
        ⟨z, Finset.mem_erase.mpr ⟨hzw, Finset.mem_erase.mpr ⟨hzy, hzT⟩⟩⟩
    simp [prob1, evalPair, evalNil, he x h1, he2 u1 v1 h2 h4, he2 u1 v2 h2 h5,
      he2 u2 v1 h3 h4, he2 u2 v2 h3 h5]

private lemma evalPair_eq_of_disjoint (p : PairGroup) (f : Finset ℕ → ℚ) {T : Finset ℕ}
    (h : ∀ z ∈ T, ¬ p.hasElem z) : evalPair p f T = f T := by
  have her : ∀ y : ℕ, p.hasElem y → T.erase y = T := fun y hy =>
    Finset.erase_eq_of_notMem (fun hmem => h y hmem hy)
  cases p with
  | pair2 x1 x2 =>
    have h1 : T.erase x1 = T := her x1 (Or.inl (Or.inl rfl))
    have h2 : T.erase x2 = T := her x2 (Or.inl (Or.inr rfl))
    simp only [evalPair, h1, h2]; ring
  | pair1 x u1 u2 v1 v2 =>
    have hx : T.erase x = T := her x (Or.inl rfl)
    have hu1 : T.erase u1 = T := her u1 (Or.inr (Or.inl rfl))
    have hu2 : T.erase u2 = T := her u2 (Or.inr (Or.inr (Or.inl rfl)))
    have hv1 : T.erase v1 = T := her v1 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    have hv2 : T.erase v2 = T := her v2 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    simp only [evalPair, hx, hu1, hu2, hv1, hv2]; ring

private lemma evalPair_swap_u (x u1 u2 v1 v2 : ℕ) (f : Finset ℕ → ℚ) (T : Finset ℕ) :
    evalPair (.pair1 x u1 u2 v1 v2) f T = evalPair (.pair1 x u2 u1 v1 v2) f T := by
  simp only [evalPair]; ring

private lemma evalPair_swap_v (x u1 u2 v1 v2 : ℕ) (f : Finset ℕ → ℚ) (T : Finset ℕ) :
    evalPair (.pair1 x u1 u2 v1 v2) f T = evalPair (.pair1 x u1 u2 v2 v1) f T := by
  simp only [evalPair]; ring

private lemma evalPair_swap_uv (x u1 u2 v1 v2 : ℕ) (f : Finset ℕ → ℚ) (T : Finset ℕ) :
    evalPair (.pair1 x u1 u2 v1 v2) f T = evalPair (.pair1 x v1 v2 u1 u2) f T := by
  simp only [evalPair, Finset.erase_right_comm]; ring

private lemma evalPair_pivot_eq (p : PairGroup) (f : Finset ℕ → ℚ) (hWF : p.WF)
    {T : Finset ℕ} {a : ℕ} (haT : a ∈ T) (hap : p.isPivot a)
    (hkill : ∀ S : Finset ℕ, a ∈ S → f S = 0) :
    evalPair p f T = (1 / 2) * f (T.erase a) := by
  cases p with
  | pair2 x1 x2 =>
    simp only [PairGroup.WF] at hWF
    simp only [PairGroup.isPivot] at hap
    rcases hap with rfl | rfl
    · have h2 : a ∈ T.erase x2 := Finset.mem_erase.mpr ⟨hWF, haT⟩
      simp [evalPair, hkill _ h2]
    · have h1 : a ∈ T.erase x1 := Finset.mem_erase.mpr ⟨hWF.symm, haT⟩
      simp [evalPair, hkill _ h1]
  | pair1 x u1 u2 v1 v2 =>
    obtain ⟨hx1, hx2, hx3, hx4, _⟩ := hWF
    simp only [PairGroup.isPivot] at hap
    subst hap
    have hmem2 : ∀ y z : ℕ, a ≠ y → a ≠ z → a ∈ (T.erase y).erase z := fun y z hy hz =>
      Finset.mem_erase.mpr ⟨hz, Finset.mem_erase.mpr ⟨hy, haT⟩⟩
    simp [evalPair, hkill _ (hmem2 u1 v1 hx1 hx3), hkill _ (hmem2 u1 v2 hx1 hx4),
      hkill _ (hmem2 u2 v1 hx2 hx3), hkill _ (hmem2 u2 v2 hx2 hx4)]

private lemma evalPair_nonpivot_single_eq {x u1 u2 v1 v2 : ℕ}
    (hWF : (PairGroup.pair1 x u1 u2 v1 v2).WF) (f : Finset ℕ → ℚ) {a : ℕ}
    (ha : (PairGroup.pair1 x u1 u2 v1 v2).hasNonPivot a) :
    evalPair (.pair1 x u1 u2 v1 v2) f {a} = (1 / 4) * f ∅ + (3 / 4) * f {a} := by
  obtain ⟨hx1, hx2, hx3, hx4, h12, h13, h14, h23, h24, h34⟩ := hWF
  have aux : ∀ (x u1 u2 v1 v2 : ℕ),
      x ≠ u1 → u1 ≠ u2 → u1 ≠ v1 → u1 ≠ v2 →
      evalPair (.pair1 x u1 u2 v1 v2) f {u1} = (1 / 4) * f ∅ + (3 / 4) * f {u1} := by
    intro x' u1' u2' v1' v2' h1 h2 h3 h4
    simp only [evalPair, erase_singleton_ne h1.symm, erase_singleton_ne h2,
      erase_singleton_ne h3, erase_singleton_ne h4, Finset.erase_singleton, Finset.erase_empty]
    ring
  simp only [PairGroup.hasNonPivot] at ha
  rcases ha with ha | ha | ha | ha <;> rw [ha]
  · exact aux x u1 u2 v1 v2 hx1 h12 h13 h14
  · rw [evalPair_swap_u]
    exact aux x u2 u1 v1 v2 hx2 h12.symm h23 h24
  · rw [evalPair_swap_uv]
    exact aux x v1 v2 u1 u2 hx3 h34 h13.symm h23.symm
  · rw [evalPair_swap_uv, evalPair_swap_u]
    exact aux x v2 v1 u1 u2 hx4 h34.symm h14.symm h24.symm

private lemma prob2_eq_zero_of_exists_not_mem (p1 p2 : PairGroup) {T : Finset ℕ}
    (h : ∃ z ∈ T, ¬ p1.hasElem z ∧ ¬ p2.hasElem z) : prob2 p1 p2 T = 0 := by
  obtain ⟨z, hzT, h1, h2⟩ := h
  have hkill : ∀ S : Finset ℕ, z ∈ S → prob1 p2 S = 0 := fun S hzS =>
    prob1_eq_zero_of_exists_not_mem p2 ⟨z, hzS, h2⟩
  cases p1 with
  | pair2 x1 x2 =>
    simp only [PairGroup.hasElem, PairGroup.isPivot, PairGroup.hasNonPivot, or_false, not_or] at h1
    simp [prob2, evalPair,
      hkill _ (Finset.mem_erase.mpr ⟨h1.1, hzT⟩),
      hkill _ (Finset.mem_erase.mpr ⟨h1.2, hzT⟩)]
  | pair1 x u1 u2 v1 v2 =>
    simp only [PairGroup.hasElem, PairGroup.isPivot, PairGroup.hasNonPivot, not_or] at h1
    obtain ⟨ha, hb, hc, hd, he⟩ := h1
    have hmem2 : ∀ y w : ℕ, z ≠ y → z ≠ w → z ∈ (T.erase y).erase w := fun y w hzy hzw =>
      Finset.mem_erase.mpr ⟨hzw, Finset.mem_erase.mpr ⟨hzy, hzT⟩⟩
    simp [prob2, evalPair,
      hkill _ (Finset.mem_erase.mpr ⟨ha, hzT⟩),
      hkill _ (hmem2 u1 v1 hb hd), hkill _ (hmem2 u1 v2 hb he),
      hkill _ (hmem2 u2 v1 hc hd), hkill _ (hmem2 u2 v2 hc he)]

private lemma prob2_single_bounds {p1 p2 : PairGroup} (hWF1 : p1.WF) (hWF2 : p2.WF)
    (hpiv1 : ∀ z, p1.isPivot z → ¬ p2.hasElem z)
    (hpiv2 : ∀ z, p2.isPivot z → ¬ p1.hasElem z) (a : ℕ) :
    prob2 p1 p2 {a} ≤ 1 / 2 ∧
    (¬ p1.isPivot a → ¬ p2.isPivot a → prob2 p1 p2 {a} ≤ 7 / 16) ∧
    (¬ p1.isPivot a → ¬ p2.isPivot a → (¬ p1.hasElem a ∨ ¬ p2.hasElem a) →
      prob2 p1 p2 {a} ≤ 1 / 4) := by
  by_cases h1p : p1.isPivot a
  · have hnm2 : ¬ p2.hasElem a := hpiv1 a h1p
    have heq : prob2 p1 p2 {a} = 1 / 2 := by
      unfold prob2
      rw [evalPair_pivot_eq p1 (prob1 p2) hWF1 (Finset.mem_singleton_self a) h1p
        (fun S haS => prob1_eq_zero_of_exists_not_mem p2 ⟨a, haS, hnm2⟩)]
      simp [prob1_empty]
    refine ⟨by linarith, fun h => False.elim (h h1p), fun h => False.elim (h h1p)⟩
  · by_cases h2p : p2.isPivot a
    · have hnm1 : ¬ p1.hasElem a := hpiv2 a h2p
      have heq : prob2 p1 p2 {a} = prob1 p2 {a} := by
        unfold prob2
        exact evalPair_eq_of_disjoint p1 (prob1 p2) (fun z hz => by
          rw [Finset.mem_singleton.mp hz]; exact hnm1)
      have hle := prob1_single_le p2 hWF2 a
      refine ⟨by linarith, fun _ h => False.elim (h h2p), fun _ h => False.elim (h h2p)⟩
    · have hp2_le : prob1 p2 {a} ≤ 1 / 4 := prob1_single_not_pivot p2 hWF2 h2p
      by_cases h1e : p1.hasElem a
      · have h1np : p1.hasNonPivot a := h1e.resolve_left h1p
        cases p1 with
        | pair2 _ _ => exact False.elim h1np
        | pair1 x u1 u2 v1 v2 =>
          have heq : prob2 (.pair1 x u1 u2 v1 v2) p2 {a} =
              (1 / 4) * 1 + (3 / 4) * prob1 p2 {a} := by
            unfold prob2
            rw [evalPair_nonpivot_single_eq hWF1 (prob1 p2) h1np, prob1_empty]
          refine ⟨by linarith, fun _ _ => by linarith, fun _ _ hdisj => ?_⟩
          have hnm2 : ¬ p2.hasElem a := hdisj.resolve_left (not_not.mpr h1e)
          rw [heq, prob1_single_not_mem p2 hnm2]; norm_num
      · have heq : prob2 p1 p2 {a} = prob1 p2 {a} := by
          unfold prob2
          exact evalPair_eq_of_disjoint p1 (prob1 p2) (fun z hz => by
            rw [Finset.mem_singleton.mp hz]; exact h1e)
        refine ⟨by linarith, fun _ _ => by linarith, fun _ _ _ => by linarith⟩

/-- Classify how 2 distinct non-pivots interact with `pair1` and expand `evalPair`. -/
private lemma evalPair_pair1_two {x u1 u2 v1 v2 : ℕ}
    (hWF : (PairGroup.pair1 x u1 u2 v1 v2).WF) (f : Finset ℕ → ℚ) {a b : ℕ} (hab : a ≠ b)
    (hpa : ¬ (PairGroup.pair1 x u1 u2 v1 v2).isPivot a)
    (hpb : ¬ (PairGroup.pair1 x u1 u2 v1 v2).isPivot b) :
    (¬ (PairGroup.pair1 x u1 u2 v1 v2).hasNonPivot a ∧ ¬ (PairGroup.pair1 x u1 u2 v1 v2).hasNonPivot b ∧
      evalPair (.pair1 x u1 u2 v1 v2) f {a, b} = f {a, b}) ∨
    ((PairGroup.pair1 x u1 u2 v1 v2).hasNonPivot a ∧ ¬ (PairGroup.pair1 x u1 u2 v1 v2).hasNonPivot b ∧
      evalPair (.pair1 x u1 u2 v1 v2) f {a, b} = (1 / 4) * f {b} + (3 / 4) * f {a, b}) ∨
    (¬ (PairGroup.pair1 x u1 u2 v1 v2).hasNonPivot a ∧ (PairGroup.pair1 x u1 u2 v1 v2).hasNonPivot b ∧
      evalPair (.pair1 x u1 u2 v1 v2) f {a, b} = (1 / 4) * f {a} + (3 / 4) * f {a, b}) ∨
    ((PairGroup.pair1 x u1 u2 v1 v2).hasNonPivot a ∧ (PairGroup.pair1 x u1 u2 v1 v2).hasNonPivot b ∧
      (evalPair (.pair1 x u1 u2 v1 v2) f {a, b} =
          (1 / 4) * f {b} + (1 / 4) * f {a} + (1 / 2) * f {a, b} ∨
       evalPair (.pair1 x u1 u2 v1 v2) f {a, b} =
          (1 / 8) * f ∅ + (1 / 8) * f {b} + (1 / 8) * f {a} + (5 / 8) * f {a, b})) := by
  obtain ⟨hx1, hx2, hx3, hx4, h12, h13, h14, h23, h24, h34⟩ := hWF
  have her_pair_left : ∀ c d : ℕ, c ≠ d → ({c, d} : Finset ℕ).erase c = {d} := fun c d hcd => by
    ext z; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨h1, rfl | rfl⟩; exact (h1 rfl).elim; rfl
    · rintro rfl; exact ⟨hcd.symm, Or.inr rfl⟩
  have her_pair_right : ∀ c d : ℕ, c ≠ d → ({c, d} : Finset ℕ).erase d = {c} := fun c d hcd => by
    rw [Finset.pair_comm]; exact her_pair_left d c hcd.symm
  have her_pair_none : ∀ c d y : ℕ, y ≠ c → y ≠ d → ({c, d} : Finset ℕ).erase y = {c, d} :=
    fun c d y h1 h2 => Finset.erase_eq_of_notMem (by simp [h1, h2])
  have h1only : ∀ (x' u1' u2' v1' v2' : ℕ) (b' : ℕ),
      x' ≠ u1' → x' ≠ b' → u1' ≠ b' → u2' ≠ b' → v1' ≠ b' → v2' ≠ b' →
      u1' ≠ u2' → u1' ≠ v1' → u1' ≠ v2' →
      evalPair (.pair1 x' u1' u2' v1' v2') f {u1', b'} =
        (1 / 4) * f {b'} + (3 / 4) * f {u1', b'} := by
    intro x' u1' u2' v1' v2' b' hx' hxb hub hu2b hv1b hv2b h12' h13' h14'
    simp only [evalPair,
      her_pair_none u1' b' x' hx' hxb,
      her_pair_left u1' b' hub,
      her_pair_none u1' b' u2' h12'.symm hu2b,
      her_pair_none u1' b' v1' h13'.symm hv1b,
      her_pair_none u1' b' v2' h14'.symm hv2b,
      Finset.erase_eq_of_notMem (show v1' ∉ ({b'} : Finset ℕ) by simp [hv1b]),
      Finset.erase_eq_of_notMem (show v2' ∉ ({b'} : Finset ℕ) by simp [hv2b])]
    ring
  have hsame : ∀ (x' u1' u2' v1' v2' : ℕ),
      x' ≠ u1' → x' ≠ u2' → u1' ≠ u2' → u1' ≠ v1' → u1' ≠ v2' → u2' ≠ v1' → u2' ≠ v2' →
      evalPair (.pair1 x' u1' u2' v1' v2') f {u1', u2'} =
        (1 / 4) * f {u2'} + (1 / 4) * f {u1'} + (1 / 2) * f {u1', u2'} := by
    intro x' u1' u2' v1' v2' h1 h2 h3 h4 h5 h6 h7
    simp only [evalPair,
      her_pair_none u1' u2' x' h1 h2,
      her_pair_left u1' u2' h3,
      her_pair_right u1' u2' h3,
      Finset.erase_eq_of_notMem (show v1' ∉ ({u2'} : Finset ℕ) by simp [h6.symm]),
      Finset.erase_eq_of_notMem (show v2' ∉ ({u2'} : Finset ℕ) by simp [h7.symm]),
      Finset.erase_eq_of_notMem (show v1' ∉ ({u1'} : Finset ℕ) by simp [h4.symm]),
      Finset.erase_eq_of_notMem (show v2' ∉ ({u1'} : Finset ℕ) by simp [h5.symm])]
    ring
  have hopp : ∀ (x' u1' u2' v1' v2' : ℕ),
      x' ≠ u1' → x' ≠ v1' → u1' ≠ u2' → u1' ≠ v1' → u1' ≠ v2' → u2' ≠ v1' → v1' ≠ v2' →
      evalPair (.pair1 x' u1' u2' v1' v2') f {u1', v1'} =
        (1 / 8) * f ∅ + (1 / 8) * f {v1'} + (1 / 8) * f {u1'} + (5 / 8) * f {u1', v1'} := by
    intro x' u1' u2' v1' v2' h1 h2 h3 h4 h5 h6 h7
    simp only [evalPair,
      her_pair_none u1' v1' x' h1 h2,
      her_pair_left u1' v1' h4,
      her_pair_none u1' v1' u2' h3.symm h6,
      her_pair_right u1' v1' h4,
      her_pair_none u1' v1' v2' h5.symm h7.symm,
      Finset.erase_singleton,
      Finset.erase_eq_of_notMem (show v2' ∉ ({v1'} : Finset ℕ) by simp [h7.symm])]
    ring
  simp only [PairGroup.isPivot] at hpa hpb
  by_cases ha : (PairGroup.pair1 x u1 u2 v1 v2).hasNonPivot a <;>
    by_cases hb : (PairGroup.pair1 x u1 u2 v1 v2).hasNonPivot b
  · right; right; right
    refine ⟨ha, hb, ?_⟩
    simp only [PairGroup.hasNonPivot] at ha hb
    rcases ha with ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb
    all_goals rw [ha, hb] at hab ⊢
    all_goals try exact False.elim (hab rfl)
    · left; exact hsame x u1 u2 v1 v2 hx1 hx2 h12 h13 h14 h23 h24
    · right; exact hopp x u1 u2 v1 v2 hx1 hx3 h12 h13 h14 h23 h34
    · right; rw [evalPair_swap_v]; exact hopp x u1 u2 v2 v1 hx1 hx4 h12 h14 h13 h24 h34.symm
    · left; rw [evalPair_swap_u]; exact hsame x u2 u1 v1 v2 hx2 hx1 h12.symm h23 h24 h13 h14
    · right; rw [evalPair_swap_u]; exact hopp x u2 u1 v1 v2 hx2 hx3 h12.symm h23 h24 h13 h34
    · right; rw [evalPair_swap_u, evalPair_swap_v]; exact hopp x u2 u1 v2 v1 hx2 hx4 h12.symm h24 h23 h14 h34.symm
    · right; rw [evalPair_swap_uv]; exact hopp x v1 v2 u1 u2 hx3 hx1 h34 h13.symm h23.symm h14.symm h12
    · right; rw [evalPair_swap_uv, evalPair_swap_v]; exact hopp x v1 v2 u2 u1 hx3 hx2 h34 h23.symm h13.symm h24.symm h12.symm
    · left; rw [evalPair_swap_uv]; exact hsame x v1 v2 u1 u2 hx3 hx4 h34 h13.symm h23.symm h14.symm h24.symm
    · right; rw [evalPair_swap_uv, evalPair_swap_u]; exact hopp x v2 v1 u1 u2 hx4 hx1 h34.symm h14.symm h24.symm h13.symm h12
    · right; rw [evalPair_swap_uv, evalPair_swap_u, evalPair_swap_v]; exact hopp x v2 v1 u2 u1 hx4 hx2 h34.symm h24.symm h14.symm h23.symm h12.symm
    · left; rw [evalPair_swap_uv, evalPair_swap_u]; exact hsame x v2 v1 u1 u2 hx4 hx3 h34.symm h14.symm h24.symm h13.symm h23.symm
  · right; left
    refine ⟨ha, hb, ?_⟩
    simp only [PairGroup.hasNonPivot, not_or] at ha hb
    obtain ⟨hb1, hb2, hb3, hb4⟩ := hb
    rcases ha with ha | ha | ha | ha <;> rw [ha] at hab ⊢
    · exact h1only x u1 u2 v1 v2 b hx1 (Ne.symm hpb) hab (Ne.symm hb2) (Ne.symm hb3) (Ne.symm hb4) h12 h13 h14
    · rw [evalPair_swap_u]
      exact h1only x u2 u1 v1 v2 b hx2 (Ne.symm hpb) hab (Ne.symm hb1) (Ne.symm hb3) (Ne.symm hb4) h12.symm h23 h24
    · rw [evalPair_swap_uv]
      exact h1only x v1 v2 u1 u2 b hx3 (Ne.symm hpb) hab (Ne.symm hb4) (Ne.symm hb1) (Ne.symm hb2) h34 h13.symm h23.symm
    · rw [evalPair_swap_uv, evalPair_swap_u]
      exact h1only x v2 v1 u1 u2 b hx4 (Ne.symm hpb) hab (Ne.symm hb3) (Ne.symm hb1) (Ne.symm hb2) h34.symm h14.symm h24.symm
  · right; right; left
    refine ⟨ha, hb, ?_⟩
    simp only [PairGroup.hasNonPivot, not_or] at ha hb
    obtain ⟨ha1, ha2, ha3, ha4⟩ := ha
    rw [Finset.pair_comm]
    rcases hb with hb | hb | hb | hb <;> rw [hb] at hab ⊢
    · exact h1only x u1 u2 v1 v2 a hx1 (Ne.symm hpa) hab.symm (Ne.symm ha2) (Ne.symm ha3) (Ne.symm ha4) h12 h13 h14
    · rw [evalPair_swap_u]
      exact h1only x u2 u1 v1 v2 a hx2 (Ne.symm hpa) hab.symm (Ne.symm ha1) (Ne.symm ha3) (Ne.symm ha4) h12.symm h23 h24
    · rw [evalPair_swap_uv]
      exact h1only x v1 v2 u1 u2 a hx3 (Ne.symm hpa) hab.symm (Ne.symm ha4) (Ne.symm ha1) (Ne.symm ha2) h34 h13.symm h23.symm
    · rw [evalPair_swap_uv, evalPair_swap_u]
      exact h1only x v2 v1 u1 u2 a hx4 (Ne.symm hpa) hab.symm (Ne.symm ha3) (Ne.symm ha1) (Ne.symm ha2) h34.symm h14.symm h24.symm
  · left
    refine ⟨ha, hb, evalPair_eq_of_disjoint (.pair1 x u1 u2 v1 v2) f ?_⟩
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact fun h => h.elim hpa ha
    · exact fun h => h.elim hpb hb

private lemma prob2_pair_bounds {p1 p2 : PairGroup} (hWF1 : p1.WF) (hWF2 : p2.WF)
    (hpiv1 : ∀ z, p1.isPivot z → ¬ p2.hasElem z)
    (hpiv2 : ∀ z, p2.isPivot z → ¬ p1.hasElem z) {a b : ℕ} (hab : a ≠ b) :
    prob2 p1 p2 {a, b} ≤ 17 / 64 ∧
    (¬ p1.isPivot a → ¬ p2.isPivot a → (¬ p1.hasElem a ∨ ¬ p2.hasElem a) →
      prob2 p1 p2 {a, b} ≤ 5 / 32) ∧
    (¬ p1.isPivot a → ¬ p2.isPivot a → (¬ p1.hasElem a ∨ ¬ p2.hasElem a) →
      (p1.isPivot b ∨ p2.isPivot b) → prob2 p1 p2 {a, b} ≤ 1 / 8) ∧
    (¬ p1.isPivot a → ¬ p2.isPivot a → (¬ p1.hasElem a ∨ ¬ p2.hasElem a) →
      ¬ p1.isPivot b → ¬ p2.isPivot b → (¬ p1.hasElem b ∨ ¬ p2.hasElem b) →
      prob2 p1 p2 {a, b} ≤ 1 / 8) := by
  have her_ab : ({a, b} : Finset ℕ).erase a = {b} := erase_pair_left hab
  have her_ba : ({a, b} : Finset ℕ).erase b = {a} := erase_pair_right hab
  -- Case 1: a is pivot of p1
  by_cases h1pa : p1.isPivot a
  · have hnm2a := hpiv1 a h1pa
    have heq : prob2 p1 p2 {a, b} = (1 / 2) * prob1 p2 {b} := by
      unfold prob2
      rw [evalPair_pivot_eq p1 (prob1 p2) hWF1 (by simp) h1pa
        (fun S haS => prob1_eq_zero_of_exists_not_mem p2 ⟨a, haS, hnm2a⟩), her_ab]
    have hle := prob1_single_le p2 hWF2 b
    refine ⟨by linarith, fun h => False.elim (h h1pa), fun h => False.elim (h h1pa),
      fun h => False.elim (h h1pa)⟩
  -- Case 2: b is pivot of p1
  by_cases h1pb : p1.isPivot b
  · have hnm2b := hpiv1 b h1pb
    have heq : prob2 p1 p2 {a, b} = (1 / 2) * prob1 p2 {a} := by
      unfold prob2
      rw [evalPair_pivot_eq p1 (prob1 p2) hWF1 (by simp) h1pb
        (fun S hbS => prob1_eq_zero_of_exists_not_mem p2 ⟨b, hbS, hnm2b⟩), her_ba]
    have hle := prob1_single_le p2 hWF2 a
    refine ⟨by linarith, fun _ h2pa _ => ?_, fun _ h2pa _ _ => ?_, fun _ _ _ h => False.elim (h h1pb)⟩
    · have := prob1_single_not_pivot p2 hWF2 h2pa; linarith
    · have := prob1_single_not_pivot p2 hWF2 h2pa; linarith
  -- Neither a nor b is pivot of p1
  cases p1 with
  | pair2 x1 x2 =>
    have heq : prob2 (.pair2 x1 x2) p2 {a, b} = prob1 p2 {a, b} := by
      unfold prob2
      exact evalPair_eq_of_disjoint (.pair2 x1 x2) (prob1 p2) (fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact fun h => h.elim h1pa id
        · exact fun h => h.elim h1pb id)
    have hle := prob1_pair_le p2 hWF2 hab
    refine ⟨by linarith, fun _ _ _ => by linarith, fun _ _ _ _ => by linarith,
      fun _ _ _ _ _ _ => by linarith⟩
  | pair1 x u1 u2 v1 v2 =>
    unfold prob2
    have hclass := evalPair_pair1_two hWF1 (prob1 p2) hab h1pa h1pb
    have hp2_pair := prob1_pair_le p2 hWF2 hab
    have hp2_a := prob1_single_le p2 hWF2 a
    have hp2_b := prob1_single_le p2 hWF2 b
    rcases hclass with ⟨hna, hnb, heq⟩ | ⟨ha, hnb, heq⟩ | ⟨hna, hb, heq⟩ | ⟨ha, hb, hsame | hopp⟩
    · refine ⟨by linarith, fun _ _ _ => by linarith, fun _ _ _ _ => by linarith,
        fun _ _ _ _ _ _ => by linarith⟩
    · -- Only a is non-pivot of p1 (so a ∉ pivot of p2)
      have h2pa : ¬ p2.isPivot a := fun h => hpiv2 a h (Or.inr ha)
      have h1a : (PairGroup.pair1 x u1 u2 v1 v2).hasElem a := Or.inr ha
      refine ⟨?_, ?_, ?_, ?_⟩
      · by_cases h2pb : p2.isPivot b
        · have h0 : prob1 p2 {a, b} = 0 := prob1_pair_zero_of_not_nonpivot p2 hab
            (Or.inr (PairGroup.not_hasNonPivot_of_isPivot hWF2 h2pb))
          linarith
        · have := prob1_single_not_pivot p2 hWF2 h2pb; linarith
      · intro _ _ hdisj
        have hnm2a : ¬ p2.hasElem a := hdisj.resolve_left (not_not.mpr h1a)
        have h0 : prob1 p2 {a, b} = 0 := prob1_eq_zero_of_exists_not_mem p2 ⟨a, by simp, hnm2a⟩
        linarith
      · intro _ _ hdisj _
        have hnm2a : ¬ p2.hasElem a := hdisj.resolve_left (not_not.mpr h1a)
        have h0 : prob1 p2 {a, b} = 0 := prob1_eq_zero_of_exists_not_mem p2 ⟨a, by simp, hnm2a⟩
        linarith
      · intro _ _ hdisj _ h2pb _
        have hnm2a : ¬ p2.hasElem a := hdisj.resolve_left (not_not.mpr h1a)
        have h0 : prob1 p2 {a, b} = 0 := prob1_eq_zero_of_exists_not_mem p2 ⟨a, by simp, hnm2a⟩
        have := prob1_single_not_pivot p2 hWF2 h2pb
        linarith
    · -- Only b is non-pivot of p1 (so b ∉ pivot of p2)
      have h2pb : ¬ p2.isPivot b := fun h => hpiv2 b h (Or.inr hb)
      have h1b : (PairGroup.pair1 x u1 u2 v1 v2).hasElem b := Or.inr hb
      refine ⟨?_, ?_, ?_, ?_⟩
      · by_cases h2pa : p2.isPivot a
        · have h0 : prob1 p2 {a, b} = 0 := prob1_pair_zero_of_not_nonpivot p2 hab
            (Or.inl (PairGroup.not_hasNonPivot_of_isPivot hWF2 h2pa))
          linarith
        · have := prob1_single_not_pivot p2 hWF2 h2pa; linarith
      · intro _ h2pa _
        have := prob1_single_not_pivot p2 hWF2 h2pa; linarith
      · intro _ _ _ hbp
        exact False.elim (hbp.elim h1pb h2pb)
      · intro _ h2pa _ _ _ hdisjb
        have hnm2b : ¬ p2.hasElem b := hdisjb.resolve_left (not_not.mpr h1b)
        have h0 : prob1 p2 {a, b} = 0 := prob1_eq_zero_of_exists_not_mem p2 ⟨b, by simp, hnm2b⟩
        have := prob1_single_not_pivot p2 hWF2 h2pa
        linarith
    · -- Both a and b on SAME side of p1 (so neither is pivot of p2)
      have h2pa : ¬ p2.isPivot a := fun h => hpiv2 a h (Or.inr ha)
      have h2pb : ¬ p2.isPivot b := fun h => hpiv2 b h (Or.inr hb)
      have h1a : (PairGroup.pair1 x u1 u2 v1 v2).hasElem a := Or.inr ha
      have h1b : (PairGroup.pair1 x u1 u2 v1 v2).hasElem b := Or.inr hb
      have hp2a := prob1_single_not_pivot p2 hWF2 h2pa
      have hp2b := prob1_single_not_pivot p2 hWF2 h2pb
      refine ⟨by linarith, ?_, fun _ _ _ hbp => False.elim (hbp.elim h1pb h2pb), ?_⟩
      · intro _ _ hdisj
        have hnm2a : ¬ p2.hasElem a := hdisj.resolve_left (not_not.mpr h1a)
        have h0a := prob1_single_not_mem p2 hnm2a
        have h0ab : prob1 p2 {a, b} = 0 := prob1_eq_zero_of_exists_not_mem p2 ⟨a, by simp, hnm2a⟩
        linarith
      · intro _ _ hdisj _ _ _
        have hnm2a : ¬ p2.hasElem a := hdisj.resolve_left (not_not.mpr h1a)
        have h0a := prob1_single_not_mem p2 hnm2a
        have h0ab : prob1 p2 {a, b} = 0 := prob1_eq_zero_of_exists_not_mem p2 ⟨a, by simp, hnm2a⟩
        linarith
    · -- Both a and b on OPPOSITE sides of p1 (so neither is pivot of p2)
      have h2pa : ¬ p2.isPivot a := fun h => hpiv2 a h (Or.inr ha)
      have h2pb : ¬ p2.isPivot b := fun h => hpiv2 b h (Or.inr hb)
      have h1a : (PairGroup.pair1 x u1 u2 v1 v2).hasElem a := Or.inr ha
      have h1b : (PairGroup.pair1 x u1 u2 v1 v2).hasElem b := Or.inr hb
      have hp2a := prob1_single_not_pivot p2 hWF2 h2pa
      have hp2b := prob1_single_not_pivot p2 hWF2 h2pb
      rw [prob1_empty] at hopp
      refine ⟨by linarith, ?_, fun _ _ _ hbp => False.elim (hbp.elim h1pb h2pb), ?_⟩
      · intro _ _ hdisj
        have hnm2a : ¬ p2.hasElem a := hdisj.resolve_left (not_not.mpr h1a)
        have h0a := prob1_single_not_mem p2 hnm2a
        have h0ab : prob1 p2 {a, b} = 0 := prob1_eq_zero_of_exists_not_mem p2 ⟨a, by simp, hnm2a⟩
        linarith
      · intro _ _ hdisja _ _ hdisjb
        have hnm2a : ¬ p2.hasElem a := hdisja.resolve_left (not_not.mpr h1a)
        have hnm2b : ¬ p2.hasElem b := hdisjb.resolve_left (not_not.mpr h1b)
        have h0a := prob1_single_not_mem p2 hnm2a
        have h0b := prob1_single_not_mem p2 hnm2b
        have h0ab : prob1 p2 {a, b} = 0 := prob1_eq_zero_of_exists_not_mem p2 ⟨a, by simp, hnm2a⟩
        linarith

/-- Classify how 3 distinct non-pivots interact with `pair1` and expand `evalPair`. -/
private lemma evalPair_pair1_three {x u1 u2 v1 v2 : ℕ}
    (hWF : (PairGroup.pair1 x u1 u2 v1 v2).WF) (f : Finset ℕ → ℚ) {a b c : ℕ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hpa : ¬ (PairGroup.pair1 x u1 u2 v1 v2).isPivot a)
    (hpb : ¬ (PairGroup.pair1 x u1 u2 v1 v2).isPivot b)
    (hpc : ¬ (PairGroup.pair1 x u1 u2 v1 v2).isPivot c) :
    let p := PairGroup.pair1 x u1 u2 v1 v2
    -- 0 of {a, b, c} in p
    (¬ p.hasNonPivot a ∧ ¬ p.hasNonPivot b ∧ ¬ p.hasNonPivot c ∧
      evalPair p f {a, b, c} = f {a, b, c}) ∨
    -- 1 of {a, b, c} in p (up to permutation)
    (∃ d e1 e2 : ℕ, ({a, b, c} : Finset ℕ) = {d, e1, e2} ∧ d ≠ e1 ∧ d ≠ e2 ∧ e1 ≠ e2 ∧
      p.hasNonPivot d ∧ ¬ p.hasNonPivot e1 ∧ ¬ p.hasNonPivot e2 ∧
      evalPair p f {a, b, c} = (1 / 4) * f {e1, e2} + (3 / 4) * f {a, b, c}) ∨
    -- 2 of {a, b, c} in p (same side or opposite sides)
    (∃ d1 d2 e : ℕ, ({a, b, c} : Finset ℕ) = {d1, d2, e} ∧ d1 ≠ d2 ∧ d1 ≠ e ∧ d2 ≠ e ∧
      p.hasNonPivot d1 ∧ p.hasNonPivot d2 ∧ ¬ p.hasNonPivot e ∧
      (evalPair p f {a, b, c} =
          (1 / 4) * f {d2, e} + (1 / 4) * f {d1, e} + (1 / 2) * f {a, b, c} ∨
       evalPair p f {a, b, c} =
          (1 / 8) * f {e} + (1 / 8) * f {d2, e} + (1 / 8) * f {d1, e} + (5 / 8) * f {a, b, c})) ∨
    -- all 3 of {a, b, c} in p (2 on one side, 1 on the other)
    (∃ d1 d2 d3 : ℕ, ({a, b, c} : Finset ℕ) = {d1, d2, d3} ∧ d1 ≠ d2 ∧ d1 ≠ d3 ∧ d2 ≠ d3 ∧
      p.hasNonPivot d1 ∧ p.hasNonPivot d2 ∧ p.hasNonPivot d3 ∧
      evalPair p f {a, b, c} =
        (1 / 8) * f {d2} + (1 / 8) * f {d1} + (1 / 8) * f {d2, d3} + (1 / 8) * f {d1, d3} +
        (1 / 2) * f {a, b, c}) := by
  intro p
  obtain ⟨hx1, hx2, hx3, hx4, h12, h13, h14, h23, h24, h34⟩ := hWF
  have her3_1 : ∀ d e1 e2 : ℕ, d ≠ e1 → d ≠ e2 → ({d, e1, e2} : Finset ℕ).erase d = {e1, e2} :=
    fun _ _ _ h1 h2 => erase_triple_1 h1 h2
  have her3_2 : ∀ d e1 e2 : ℕ, d ≠ e1 → e1 ≠ e2 → ({d, e1, e2} : Finset ℕ).erase e1 = {d, e2} :=
    fun _ _ _ h1 h2 => erase_triple_2 h1 h2
  have her3_3 : ∀ d e1 e2 : ℕ, d ≠ e2 → e1 ≠ e2 → ({d, e1, e2} : Finset ℕ).erase e2 = {d, e1} :=
    fun _ _ _ h1 h2 => erase_triple_3 h1 h2
  have her3_none : ∀ d e1 e2 y : ℕ, y ≠ d → y ≠ e1 → y ≠ e2 →
      ({d, e1, e2} : Finset ℕ).erase y = {d, e1, e2} :=
    fun d e1 e2 y h1 h2 h3 => Finset.erase_eq_of_notMem (by simp [h1, h2, h3])
  have her2_l : ∀ c1 c2 : ℕ, c1 ≠ c2 → ({c1, c2} : Finset ℕ).erase c1 = {c2} :=
    fun _ _ h => erase_pair_left h
  have her2_r : ∀ c1 c2 : ℕ, c1 ≠ c2 → ({c1, c2} : Finset ℕ).erase c2 = {c1} :=
    fun _ _ h => erase_pair_right h
  have her2_n : ∀ c1 c2 y : ℕ, y ≠ c1 → y ≠ c2 → ({c1, c2} : Finset ℕ).erase y = {c1, c2} :=
    fun c1 c2 y h1 h2 => Finset.erase_eq_of_notMem (by simp [h1, h2])
  -- Helper for 1 non-pivot d in p, e1, e2 not in p
  have h1case : ∀ d e1 e2 : ℕ, ({a, b, c} : Finset ℕ) = {d, e1, e2} →
      d ≠ e1 → d ≠ e2 → e1 ≠ e2 → ¬ p.isPivot d → ¬ p.isPivot e1 → ¬ p.isPivot e2 →
      p.hasNonPivot d → ¬ p.hasNonPivot e1 → ¬ p.hasNonPivot e2 →
      evalPair p f {a, b, c} = (1 / 4) * f {e1, e2} + (3 / 4) * f {a, b, c} := by
    intro d e1 e2 heq hde1 hde2 he12 hpd hpe1 hpe2 hd hne1 hne2
    rw [heq]
    have haux : ∀ (x' u1' u2' v1' v2' : ℕ),
        x' ≠ u1' → x' ≠ e1 → x' ≠ e2 → u1' ≠ u2' → u1' ≠ v1' → u1' ≠ v2' →
        u1' ≠ e1 → u1' ≠ e2 → u2' ≠ e1 → u2' ≠ e2 → v1' ≠ e1 → v1' ≠ e2 → v2' ≠ e1 → v2' ≠ e2 →
        evalPair (.pair1 x' u1' u2' v1' v2') f {u1', e1, e2} =
          (1 / 4) * f {e1, e2} + (3 / 4) * f {u1', e1, e2} := by
      intro x' u1' u2' v1' v2' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
      simp only [evalPair,
        her3_none u1' e1 e2 x' h1 h2 h3,
        her3_1 u1' e1 e2 h7 h8,
        her3_none u1' e1 e2 u2' h4.symm h9 h10,
        her3_none u1' e1 e2 v1' h5.symm h11 h12,
        her3_none u1' e1 e2 v2' h6.symm h13 h14,
        her2_n e1 e2 v1' h11 h12,
        her2_n e1 e2 v2' h13 h14]
      ring
    simp only [p, PairGroup.isPivot, PairGroup.hasNonPivot, not_or] at hpd hpe1 hpe2 hd hne1 hne2
    obtain ⟨he1_1, he1_2, he1_3, he1_4⟩ := hne1
    obtain ⟨he2_1, he2_2, he2_3, he2_4⟩ := hne2
    rcases hd with hd | hd | hd | hd <;> rw [hd] at hde1 hde2 ⊢
    · exact haux x u1 u2 v1 v2 hx1 (Ne.symm hpe1) (Ne.symm hpe2) h12 h13 h14 hde1 hde2
        (Ne.symm he1_2) (Ne.symm he2_2) (Ne.symm he1_3) (Ne.symm he2_3) (Ne.symm he1_4) (Ne.symm he2_4)
    · rw [evalPair_swap_u]
      exact haux x u2 u1 v1 v2 hx2 (Ne.symm hpe1) (Ne.symm hpe2) h12.symm h23 h24 hde1 hde2
        (Ne.symm he1_1) (Ne.symm he2_1) (Ne.symm he1_3) (Ne.symm he2_3) (Ne.symm he1_4) (Ne.symm he2_4)
    · rw [evalPair_swap_uv]
      exact haux x v1 v2 u1 u2 hx3 (Ne.symm hpe1) (Ne.symm hpe2) h34 h13.symm h23.symm hde1 hde2
        (Ne.symm he1_4) (Ne.symm he2_4) (Ne.symm he1_1) (Ne.symm he2_1) (Ne.symm he1_2) (Ne.symm he2_2)
    · rw [evalPair_swap_uv, evalPair_swap_u]
      exact haux x v2 v1 u1 u2 hx4 (Ne.symm hpe1) (Ne.symm hpe2) h34.symm h14.symm h24.symm hde1 hde2
        (Ne.symm he1_3) (Ne.symm he2_3) (Ne.symm he1_1) (Ne.symm he2_1) (Ne.symm he1_2) (Ne.symm he2_2)
  -- Helper for 2 non-pivots d1, d2 in p, e not in p
  have h2case : ∀ d1 d2 e : ℕ, ({a, b, c} : Finset ℕ) = {d1, d2, e} →
      d1 ≠ d2 → d1 ≠ e → d2 ≠ e → ¬ p.isPivot e →
      p.hasNonPivot d1 → p.hasNonPivot d2 → ¬ p.hasNonPivot e →
      evalPair p f {a, b, c} =
        (1 / 4) * f {d2, e} + (1 / 4) * f {d1, e} + (1 / 2) * f {a, b, c} ∨
      evalPair p f {a, b, c} =
        (1 / 8) * f {e} + (1 / 8) * f {d2, e} + (1 / 8) * f {d1, e} + (5 / 8) * f {a, b, c} := by
    intro d1 d2 e heq hd12 hd1e hd2e hpe hd1 hd2 hne
    rw [heq]
    have hsame : ∀ (x' u1' u2' v1' v2' : ℕ),
        x' ≠ u1' → x' ≠ u2' → x' ≠ e → u1' ≠ u2' → u1' ≠ e → u2' ≠ e →
        u1' ≠ v1' → u1' ≠ v2' → u2' ≠ v1' → u2' ≠ v2' → v1' ≠ e → v2' ≠ e →
        evalPair (.pair1 x' u1' u2' v1' v2') f {u1', u2', e} =
          (1 / 4) * f {u2', e} + (1 / 4) * f {u1', e} + (1 / 2) * f {u1', u2', e} := by
      intro x' u1' u2' v1' v2' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12'
      simp only [evalPair,
        her3_none u1' u2' e x' h1 h2 h3,
        her3_1 u1' u2' e h4 h5,
        her3_2 u1' u2' e h4 h6,
        her2_n u2' e v1' h9.symm h11,
        her2_n u2' e v2' h10.symm h12',
        her2_n u1' e v1' h7.symm h11,
        her2_n u1' e v2' h8.symm h12']
      ring
    have hopp : ∀ (x' u1' u2' v1' v2' : ℕ),
        x' ≠ u1' → x' ≠ v1' → x' ≠ e → u1' ≠ v1' → u1' ≠ e → v1' ≠ e →
        u1' ≠ u2' → u1' ≠ v2' → u2' ≠ v1' → u2' ≠ e → v1' ≠ v2' → v2' ≠ e →
        evalPair (.pair1 x' u1' u2' v1' v2') f {u1', v1', e} =
          (1 / 8) * f {e} + (1 / 8) * f {v1', e} + (1 / 8) * f {u1', e} + (5 / 8) * f {u1', v1', e} := by
      intro x' u1' u2' v1' v2' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12'
      simp only [evalPair,
        her3_none u1' v1' e x' h1 h2 h3,
        her3_1 u1' v1' e h4 h5,
        her3_none u1' v1' e u2' h7.symm h9 h10,
        her3_2 u1' v1' e h4 h6,
        her3_none u1' v1' e v2' h8.symm h11.symm h12',
        her2_l v1' e h6,
        her2_n v1' e v2' h11.symm h12']
      ring
    simp only [p, PairGroup.isPivot, PairGroup.hasNonPivot, not_or] at hpe hd1 hd2 hne
    obtain ⟨he1, he2, he3, he4⟩ := hne
    rcases hd1 with hd1 | hd1 | hd1 | hd1 <;> rcases hd2 with hd2 | hd2 | hd2 | hd2
    all_goals (rw [hd1] at hd12 hd1e ⊢; rw [hd2] at hd12 hd2e ⊢)
    all_goals try exact False.elim (hd12 rfl)
    · left; exact hsame x u1 u2 v1 v2 hx1 hx2 (Ne.symm hpe) h12 hd1e hd2e h13 h14 h23 h24 (Ne.symm he3) (Ne.symm he4)
    · right; exact hopp x u1 u2 v1 v2 hx1 hx3 (Ne.symm hpe) h13 hd1e hd2e h12 h14 h23 (Ne.symm he2) h34 (Ne.symm he4)
    · right; rw [evalPair_swap_v]; exact hopp x u1 u2 v2 v1 hx1 hx4 (Ne.symm hpe) h14 hd1e hd2e h12 h13 h24 (Ne.symm he2) h34.symm (Ne.symm he3)
    · left; rw [evalPair_swap_u]; exact hsame x u2 u1 v1 v2 hx2 hx1 (Ne.symm hpe) h12.symm hd1e hd2e h23 h24 h13 h14 (Ne.symm he3) (Ne.symm he4)
    · right; rw [evalPair_swap_u]; exact hopp x u2 u1 v1 v2 hx2 hx3 (Ne.symm hpe) h23 hd1e hd2e h12.symm h24 h13 (Ne.symm he1) h34 (Ne.symm he4)
    · right; rw [evalPair_swap_u, evalPair_swap_v]; exact hopp x u2 u1 v2 v1 hx2 hx4 (Ne.symm hpe) h24 hd1e hd2e h12.symm h23 h14 (Ne.symm he1) h34.symm (Ne.symm he3)
    · right; rw [evalPair_swap_uv]; exact hopp x v1 v2 u1 u2 hx3 hx1 (Ne.symm hpe) h13.symm hd1e hd2e h34 h23.symm h14.symm (Ne.symm he4) h12 (Ne.symm he2)
    · right; rw [evalPair_swap_uv, evalPair_swap_v]; exact hopp x v1 v2 u2 u1 hx3 hx2 (Ne.symm hpe) h23.symm hd1e hd2e h34 h13.symm h24.symm (Ne.symm he4) h12.symm (Ne.symm he1)
    · left; rw [evalPair_swap_uv]; exact hsame x v1 v2 u1 u2 hx3 hx4 (Ne.symm hpe) h34 hd1e hd2e h13.symm h23.symm h14.symm h24.symm (Ne.symm he1) (Ne.symm he2)
    · right; rw [evalPair_swap_uv, evalPair_swap_u]; exact hopp x v2 v1 u1 u2 hx4 hx1 (Ne.symm hpe) h14.symm hd1e hd2e h34.symm h24.symm h13.symm (Ne.symm he3) h12 (Ne.symm he2)
    · right; rw [evalPair_swap_uv, evalPair_swap_u, evalPair_swap_v]; exact hopp x v2 v1 u2 u1 hx4 hx2 (Ne.symm hpe) h24.symm hd1e hd2e h34.symm h14.symm h23.symm (Ne.symm he3) h12.symm (Ne.symm he1)
    · left; rw [evalPair_swap_uv, evalPair_swap_u]; exact hsame x v2 v1 u1 u2 hx4 hx3 (Ne.symm hpe) h34.symm hd1e hd2e h14.symm h24.symm h13.symm h23.symm (Ne.symm he1) (Ne.symm he2)
  -- Helper for all 3 non-pivots in p
  have h3aux : ∀ (x' u1' u2' v1' v2' : ℕ),
      x' ≠ u1' → x' ≠ u2' → x' ≠ v1' → u1' ≠ u2' → u1' ≠ v1' → u1' ≠ v2' →
      u2' ≠ v1' → u2' ≠ v2' → v1' ≠ v2' →
      evalPair (.pair1 x' u1' u2' v1' v2') f {u1', u2', v1'} =
        (1 / 8) * f {u2'} + (1 / 8) * f {u1'} + (1 / 8) * f {u2', v1'} + (1 / 8) * f {u1', v1'} +
        (1 / 2) * f {u1', u2', v1'} := by
    intro x' u1' u2' v1' v2' h1 h2 h3 h4 h5 h6 h7 h8 h9
    simp only [evalPair,
      her3_none u1' u2' v1' x' h1 h2 h3,
      her3_1 u1' u2' v1' h4 h5,
      her3_2 u1' u2' v1' h4 h7,
      her2_r u2' v1' h7,
      her2_n u2' v1' v2' h8.symm h9.symm,
      her2_r u1' v1' h5,
      her2_n u1' v1' v2' h6.symm h9.symm]
    ring
  by_cases ha : p.hasNonPivot a <;> by_cases hb : p.hasNonPivot b <;> by_cases hc : p.hasNonPivot c
  · -- All 3 in p
    right; right; right
    -- {a, b, c} ⊆ {u1, u2, v1, v2} of size 3, so either {u1, u2, v1}, {u1, u2, v2}, {v1, v2, u1}, or {v1, v2, u2}!
    have hsub : ({a, b, c} : Finset ℕ) ⊆ {u1, u2, v1, v2} := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      rcases hz with rfl | rfl | rfl
      · exact ha
      · exact hb
      · exact hc
    have hcard3 : ({a, b, c} : Finset ℕ).card = 3 := by
      simp [Finset.card_insert_of_notMem, hab, hac, hbc]
    have hcard4 : ({u1, u2, v1, v2} : Finset ℕ).card = 4 := by
      simp [Finset.card_insert_of_notMem, h12, h13, h14, h23, h24, h34]
    have hmiss : ∃ m ∈ ({u1, u2, v1, v2} : Finset ℕ), m ∉ ({a, b, c} : Finset ℕ) := by
      by_contra hall
      push Not at hall
      have := Finset.card_le_card (show ({u1, u2, v1, v2} : Finset ℕ) ⊆ {a, b, c} from hall)
      omega
    obtain ⟨m, hm4, hmnot⟩ := hmiss
    have heq_erase : ({a, b, c} : Finset ℕ) = ({u1, u2, v1, v2} : Finset ℕ).erase m :=
      Finset.eq_of_subset_of_card_le (fun z hz => Finset.mem_erase.mpr ⟨fun h => hmnot (h ▸ hz), hsub hz⟩)
        (by rw [Finset.card_erase_of_mem hm4, hcard4, hcard3])
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm4
    rcases hm4 with hm4 | hm4 | hm4 | hm4 <;> rw [hm4] at heq_erase
    · -- missing u1 -> {v1, v2, u2}
      have hset : ({a, b, c} : Finset ℕ) = {v1, v2, u2} := by
        rw [heq_erase]; ext z; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨h1, rfl | rfl | rfl | rfl⟩; exact (h1 rfl).elim; exact Or.inr (Or.inr rfl); exact Or.inl rfl; exact Or.inr (Or.inl rfl)
        · rintro (rfl | rfl | rfl)
          · exact ⟨h13.symm, Or.inr (Or.inr (Or.inl rfl))⟩
          · exact ⟨h14.symm, Or.inr (Or.inr (Or.inr rfl))⟩
          · exact ⟨h12.symm, Or.inr (Or.inl rfl)⟩
      refine ⟨v1, v2, u2, hset, h34, h23.symm, h24.symm,
        Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inr (Or.inr rfl)), Or.inr (Or.inl rfl), ?_⟩
      rw [hset, evalPair_swap_uv, evalPair_swap_v]
      exact h3aux x v1 v2 u2 u1 hx3 hx4 hx2 h34 h23.symm h13.symm h24.symm h14.symm h12.symm
    · -- missing u2 -> {v1, v2, u1}
      have hset : ({a, b, c} : Finset ℕ) = {v1, v2, u1} := by
        rw [heq_erase]; ext z; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨h1, rfl | rfl | rfl | rfl⟩; exact Or.inr (Or.inr rfl); exact (h1 rfl).elim; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
        · rintro (rfl | rfl | rfl)
          · exact ⟨h23.symm, Or.inr (Or.inr (Or.inl rfl))⟩
          · exact ⟨h24.symm, Or.inr (Or.inr (Or.inr rfl))⟩
          · exact ⟨h12, Or.inl rfl⟩
      refine ⟨v1, v2, u1, hset, h34, h13.symm, h14.symm,
        Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inr (Or.inr rfl)), Or.inl rfl, ?_⟩
      rw [hset, evalPair_swap_uv]
      exact h3aux x v1 v2 u1 u2 hx3 hx4 hx1 h34 h13.symm h23.symm h14.symm h24.symm h12
    · -- missing v1 -> {u1, u2, v2}
      have hset : ({a, b, c} : Finset ℕ) = {u1, u2, v2} := by
        rw [heq_erase]; ext z; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨h1, rfl | rfl | rfl | rfl⟩; exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact (h1 rfl).elim; exact Or.inr (Or.inr rfl)
        · rintro (rfl | rfl | rfl)
          · exact ⟨h13, Or.inl rfl⟩
          · exact ⟨h23, Or.inr (Or.inl rfl)⟩
          · exact ⟨h34.symm, Or.inr (Or.inr (Or.inr rfl))⟩
      refine ⟨u1, u2, v2, hset, h12, h14, h24,
        Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inr rfl)), ?_⟩
      rw [hset, evalPair_swap_v]
      exact h3aux x u1 u2 v2 v1 hx1 hx2 hx4 h12 h14 h13 h24 h23 h34.symm
    · -- missing v2 -> {u1, u2, v1}
      have hset : ({a, b, c} : Finset ℕ) = {u1, u2, v1} := by
        rw [heq_erase]; ext z; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨h1, rfl | rfl | rfl | rfl⟩; exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl); exact (h1 rfl).elim
        · rintro (rfl | rfl | rfl)
          · exact ⟨h14, Or.inl rfl⟩
          · exact ⟨h24, Or.inr (Or.inl rfl)⟩
          · exact ⟨h34, Or.inr (Or.inr (Or.inl rfl))⟩
      refine ⟨u1, u2, v1, hset, h12, h13, h23,
        Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)), ?_⟩
      rw [hset]
      exact h3aux x u1 u2 v1 v2 hx1 hx2 hx3 h12 h13 h14 h23 h24 h34
  · -- a, b in p; c not
    right; right; left
    exact ⟨a, b, c, rfl, hab, hac, hbc, ha, hb, hc, h2case a b c rfl hab hac hbc hpc ha hb hc⟩
  · -- a, c in p; b not
    right; right; left
    have hset : ({a, b, c} : Finset ℕ) = {a, c, b} := by ext z; simp; tauto
    exact ⟨a, c, b, hset, hac, hab, hbc.symm, ha, hc, hb,
      h2case a c b hset hac hab hbc.symm hpb ha hc hb⟩
  · -- only a in p
    right; left
    exact ⟨a, b, c, rfl, hab, hac, hbc, ha, hb, hc,
      h1case a b c rfl hab hac hbc hpa hpb hpc ha hb hc⟩
  · -- b, c in p; a not
    right; right; left
    have hset : ({a, b, c} : Finset ℕ) = {b, c, a} := by ext z; simp; tauto
    exact ⟨b, c, a, hset, hbc, hab.symm, hac.symm, hb, hc, ha,
      h2case b c a hset hbc hab.symm hac.symm hpa hb hc ha⟩
  · -- only b in p
    right; left
    have hset : ({a, b, c} : Finset ℕ) = {b, a, c} := by ext z; simp; tauto
    exact ⟨b, a, c, hset, hab.symm, hbc, hac, hb, ha, hc,
      h1case b a c hset hab.symm hbc hac hpb hpa hpc hb ha hc⟩
  · -- only c in p
    right; left
    have hset : ({a, b, c} : Finset ℕ) = {c, a, b} := by ext z; simp; tauto
    exact ⟨c, a, b, hset, hac.symm, hbc.symm, hab, hc, ha, hb,
      h1case c a b hset hac.symm hbc.symm hab hpc hpa hpb hc ha hb⟩
  · -- 0 in p
    left
    refine ⟨ha, hb, hc, evalPair_eq_of_disjoint p f ?_⟩
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact fun h => h.elim hpa ha
    · exact fun h => h.elim hpb hb
    · exact fun h => h.elim hpc hc

private lemma prob2_triple_bounds {p1 p2 : PairGroup} (hWF1 : p1.WF) (hWF2 : p2.WF)
    (hpiv1 : ∀ z, p1.isPivot z → ¬ p2.hasElem z)
    (hpiv2 : ∀ z, p2.isPivot z → ¬ p1.hasElem z)
    {a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    prob2 p1 p2 {a, b, c} ≤ 3 / 32 ∧
    ((¬ p1.hasElem a ∨ ¬ p2.hasElem a) ∨ (¬ p1.hasElem b ∨ ¬ p2.hasElem b) ∨
      (¬ p1.hasElem c ∨ ¬ p2.hasElem c) → prob2 p1 p2 {a, b, c} ≤ 1 / 16) ∧
    ((¬ p1.hasElem a ∨ ¬ p2.hasElem a) → (¬ p1.hasElem b ∨ ¬ p2.hasElem b) →
      ¬ p1.isPivot a → ¬ p2.isPivot a → ¬ p1.isPivot b → ¬ p2.isPivot b →
      ¬ p1.isPivot c → ¬ p2.isPivot c → prob2 p1 p2 {a, b, c} ≤ 3 / 64) ∧
    ((¬ p1.hasElem a ∨ ¬ p2.hasElem a) → (¬ p1.hasElem b ∨ ¬ p2.hasElem b) →
      (¬ p1.hasElem c ∨ ¬ p2.hasElem c) →
      ¬ p1.isPivot a → ¬ p2.isPivot a → ¬ p1.isPivot b → ¬ p2.isPivot b →
      ¬ p1.isPivot c → ¬ p2.isPivot c → prob2 p1 p2 {a, b, c} ≤ 1 / 32) := by
  have hzero : prob1 p2 {a, b, c} = 0 := prob1_triple_zero p2 hab hac hbc
  have hpivot_case : ∀ d e1 e2 : ℕ, ({a, b, c} : Finset ℕ) = {d, e1, e2} →
      d ≠ e1 → d ≠ e2 → e1 ≠ e2 → p1.isPivot d →
      prob2 p1 p2 {a, b, c} = (1 / 2) * prob1 p2 {e1, e2} := by
    intro d e1 e2 heq hde1 hde2 _ hpd
    have hnm2 := hpiv1 d hpd
    unfold prob2
    rw [heq, evalPair_pivot_eq p1 (prob1 p2) hWF1 (by simp) hpd
      (fun S hdS => prob1_eq_zero_of_exists_not_mem p2 ⟨d, hdS, hnm2⟩), erase_triple_1 hde1 hde2]
  by_cases h1pa : p1.isPivot a
  · have heq := hpivot_case a b c rfl hab hac hbc h1pa
    have h1 := prob1_pair_le p2 hWF2 hbc
    exact ⟨by linarith, fun _ => by linarith, fun _ _ h => False.elim (h h1pa),
      fun _ _ _ h => False.elim (h h1pa)⟩
  by_cases h1pb : p1.isPivot b
  · have hset : ({a, b, c} : Finset ℕ) = {b, a, c} := by ext z; simp; tauto
    have heq := hpivot_case b a c hset hab.symm hbc hac h1pb
    have h1 := prob1_pair_le p2 hWF2 hac
    exact ⟨by linarith, fun _ => by linarith, fun _ _ _ _ h => False.elim (h h1pb),
      fun _ _ _ _ _ h => False.elim (h h1pb)⟩
  by_cases h1pc : p1.isPivot c
  · have hset : ({a, b, c} : Finset ℕ) = {c, a, b} := by ext z; simp; tauto
    have heq := hpivot_case c a b hset hac.symm hbc.symm hab h1pc
    have h1 := prob1_pair_le p2 hWF2 hab
    exact ⟨by linarith, fun _ => by linarith, fun _ _ _ _ _ _ h => False.elim (h h1pc),
      fun _ _ _ _ _ _ _ h => False.elim (h h1pc)⟩
  cases p1 with
  | pair2 x1 x2 =>
    have heq : prob2 (.pair2 x1 x2) p2 {a, b, c} = 0 := by
      unfold prob2
      rw [evalPair_eq_of_disjoint (.pair2 x1 x2) (prob1 p2) (fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact fun h => h.elim h1pa id
        · exact fun h => h.elim h1pb id
        · exact fun h => h.elim h1pc id), hzero]
    exact ⟨by linarith, fun _ => by linarith, fun _ _ _ _ _ _ _ _ => by linarith,
      fun _ _ _ _ _ _ _ _ _ => by linarith⟩
  | pair1 x u1 u2 v1 v2 =>
    have hclass := evalPair_pair1_three hWF1 (prob1 p2) hab hac hbc h1pa h1pb h1pc
    -- Helper: if p1.hasNonPivot z and (¬ p1.hasElem z ∨ ¬ p2.hasElem z) then ¬ p2.hasElem z
    have hnot2 : ∀ z : ℕ, (PairGroup.pair1 x u1 u2 v1 v2).hasNonPivot z →
        (¬ (PairGroup.pair1 x u1 u2 v1 v2).hasElem z ∨ ¬ p2.hasElem z) → ¬ p2.hasElem z :=
      fun z hz h => h.resolve_left (not_not.mpr (Or.inr hz))
    rcases hclass with ⟨_, _, _, heq⟩ | ⟨d, e1, e2, _, _, _, he12, _, _, _, heq⟩ |
        ⟨d1, d2, e, hset, _, hd1e, hd2e, hd1, hd2, _, hsame | hopp⟩ |
        ⟨d1, d2, d3, hset, _, hd13, hd23, hd1, hd2, hd3, heq⟩
    · -- 0 in p1 -> prob2 = 0
      change prob2 (.pair1 x u1 u2 v1 v2) p2 {a, b, c} = prob1 p2 {a, b, c} at heq
      rw [hzero] at heq
      exact ⟨by linarith, fun _ => by linarith, fun _ _ _ _ _ _ _ _ => by linarith,
        fun _ _ _ _ _ _ _ _ _ => by linarith⟩
    · -- 1 in p1 -> (1/4) * prob1 p2 {e1, e2} ≤ 1/32
      change prob2 (.pair1 x u1 u2 v1 v2) p2 {a, b, c} =
        (1 / 4) * prob1 p2 {e1, e2} + (3 / 4) * prob1 p2 {a, b, c} at heq
      rw [hzero] at heq
      have h1 := prob1_pair_le p2 hWF2 he12
      exact ⟨by linarith, fun _ => by linarith, fun _ _ _ _ _ _ _ _ => by linarith,
        fun _ _ _ _ _ _ _ _ _ => by linarith⟩
    · -- 2 in p1, same side: (1/4) * prob1 p2 {d2, e} + (1/4) * prob1 p2 {d1, e}
      change prob2 (.pair1 x u1 u2 v1 v2) p2 {a, b, c} =
        (1 / 4) * prob1 p2 {d2, e} + (1 / 4) * prob1 p2 {d1, e} + (1 / 2) * prob1 p2 {a, b, c} at hsame
      rw [hzero] at hsame
      have h1 := prob1_pair_le p2 hWF2 hd2e
      have h2 := prob1_pair_le p2 hWF2 hd1e
      refine ⟨by linarith, fun _ => by linarith, ?_, ?_⟩
      · intro hda hdb _ _ _ _ _ _
        -- At least one of d1, d2 is in {a, b}, so it is not in p2!
        have hmem_ab : (d1 = a ∨ d1 = b) ∨ (d2 = a ∨ d2 = b) := by
          have ha_in : a ∈ ({d1, d2, e} : Finset ℕ) := by rw [← hset]; simp
          have hb_in : b ∈ ({d1, d2, e} : Finset ℕ) := by rw [← hset]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in hb_in
          rcases ha_in with rfl | rfl | rfl
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr (Or.inl rfl)
          · rcases hb_in with rfl | rfl | rfl
            · exact Or.inl (Or.inr rfl)
            · exact Or.inr (Or.inr rfl)
            · exact False.elim (hab rfl)
        rcases hmem_ab with (h | h) | (h | h)
        · rw [← h] at hda
          have h0 : prob1 p2 {d1, e} = 0 := prob1_eq_zero_of_exists_not_mem p2 ⟨d1, by simp, hnot2 d1 hd1 hda⟩; linarith
        · rw [← h] at hdb
          have h0 : prob1 p2 {d1, e} = 0 := prob1_eq_zero_of_exists_not_mem p2 ⟨d1, by simp, hnot2 d1 hd1 hdb⟩; linarith
        · rw [← h] at hda
          have h0 : prob1 p2 {d2, e} = 0 := prob1_eq_zero_of_exists_not_mem p2 ⟨d2, by simp, hnot2 d2 hd2 hda⟩; linarith
        · rw [← h] at hdb
          have h0 : prob1 p2 {d2, e} = 0 := prob1_eq_zero_of_exists_not_mem p2 ⟨d2, by simp, hnot2 d2 hd2 hdb⟩; linarith
      · intro hda hdb hdc _ _ _ _ _ _
        have hmem_d1 : d1 = a ∨ d1 = b ∨ d1 = c := by
          have : d1 ∈ ({a, b, c} : Finset ℕ) := by rw [hset]; simp
          simpa only [Finset.mem_insert, Finset.mem_singleton] using this
        have hmem_d2 : d2 = a ∨ d2 = b ∨ d2 = c := by
          have : d2 ∈ ({a, b, c} : Finset ℕ) := by rw [hset]; simp
          simpa only [Finset.mem_insert, Finset.mem_singleton] using this
        have h01 : prob1 p2 {d1, e} = 0 := by
          rcases hmem_d1 with h | h | h
          · rw [← h] at hda; exact prob1_eq_zero_of_exists_not_mem p2 ⟨d1, by simp, hnot2 d1 hd1 hda⟩
          · rw [← h] at hdb; exact prob1_eq_zero_of_exists_not_mem p2 ⟨d1, by simp, hnot2 d1 hd1 hdb⟩
          · rw [← h] at hdc; exact prob1_eq_zero_of_exists_not_mem p2 ⟨d1, by simp, hnot2 d1 hd1 hdc⟩
        have h02 : prob1 p2 {d2, e} = 0 := by
          rcases hmem_d2 with h | h | h
          · rw [← h] at hda; exact prob1_eq_zero_of_exists_not_mem p2 ⟨d2, by simp, hnot2 d2 hd2 hda⟩
          · rw [← h] at hdb; exact prob1_eq_zero_of_exists_not_mem p2 ⟨d2, by simp, hnot2 d2 hd2 hdb⟩
          · rw [← h] at hdc; exact prob1_eq_zero_of_exists_not_mem p2 ⟨d2, by simp, hnot2 d2 hd2 hdc⟩
        linarith
    · -- 2 in p1, opposite sides: (1/8)*p2{e} + (1/8)*p2{d2,e} + (1/8)*p2{d1,e}
      change prob2 (.pair1 x u1 u2 v1 v2) p2 {a, b, c} =
        (1 / 8) * prob1 p2 {e} + (1 / 8) * prob1 p2 {d2, e} + (1 / 8) * prob1 p2 {d1, e} +
        (5 / 8) * prob1 p2 {a, b, c} at hopp
      rw [hzero] at hopp
      have h1 := prob1_pair_le p2 hWF2 hd2e
      have h2 := prob1_pair_le p2 hWF2 hd1e
      have hle_16 : prob2 (.pair1 x u1 u2 v1 v2) p2 {a, b, c} ≤ 1 / 16 := by
        by_cases h2pe : p2.isPivot e
        · have he1 := prob1_single_le p2 hWF2 e
          have hnp : ¬ p2.hasNonPivot e := by
            cases p2 with
            | pair2 _ _ => simp [PairGroup.hasNonPivot]
            | pair1 x' u1' u2' v1' v2' =>
              obtain ⟨h1', h2', h3', h4', _⟩ := hWF2
              simp only [PairGroup.isPivot] at h2pe; subst h2pe
              simp [PairGroup.hasNonPivot, h1', h2', h3', h4']
          have hz1 := prob1_pair_zero_of_not_nonpivot p2 hd2e (Or.inr hnp)
          have hz2 := prob1_pair_zero_of_not_nonpivot p2 hd1e (Or.inr hnp)
          linarith
        · have he1 := prob1_single_not_pivot p2 hWF2 h2pe
          linarith
      refine ⟨by linarith, fun _ => hle_16, ?_, ?_⟩
      · intro hda hdb _ h2pa _ h2pb _ h2pc
        have h2pe : ¬ p2.isPivot e := by
          have : e ∈ ({a, b, c} : Finset ℕ) := by rw [hset]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with h | h | h <;> rw [h] <;> assumption
        have he1 := prob1_single_not_pivot p2 hWF2 h2pe
        have hmem_ab : (d1 = a ∨ d1 = b) ∨ (d2 = a ∨ d2 = b) := by
          have ha_in : a ∈ ({d1, d2, e} : Finset ℕ) := by rw [← hset]; simp
          have hb_in : b ∈ ({d1, d2, e} : Finset ℕ) := by rw [← hset]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in hb_in
          rcases ha_in with rfl | rfl | rfl
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr (Or.inl rfl)
          · rcases hb_in with rfl | rfl | rfl
            · exact Or.inl (Or.inr rfl)
            · exact Or.inr (Or.inr rfl)
            · exact False.elim (hab rfl)
        rcases hmem_ab with (h | h) | (h | h)
        · rw [← h] at hda
          have h0 : prob1 p2 {d1, e} = 0 := prob1_eq_zero_of_exists_not_mem p2 ⟨d1, by simp, hnot2 d1 hd1 hda⟩; linarith
        · rw [← h] at hdb
          have h0 : prob1 p2 {d1, e} = 0 := prob1_eq_zero_of_exists_not_mem p2 ⟨d1, by simp, hnot2 d1 hd1 hdb⟩; linarith
        · rw [← h] at hda
          have h0 : prob1 p2 {d2, e} = 0 := prob1_eq_zero_of_exists_not_mem p2 ⟨d2, by simp, hnot2 d2 hd2 hda⟩; linarith
        · rw [← h] at hdb
          have h0 : prob1 p2 {d2, e} = 0 := prob1_eq_zero_of_exists_not_mem p2 ⟨d2, by simp, hnot2 d2 hd2 hdb⟩; linarith
      · intro hda hdb hdc _ h2pa _ h2pb _ h2pc
        have h2pe : ¬ p2.isPivot e := by
          have : e ∈ ({a, b, c} : Finset ℕ) := by rw [hset]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with h | h | h <;> rw [h] <;> assumption
        have he1 := prob1_single_not_pivot p2 hWF2 h2pe
        have hmem_d1 : d1 = a ∨ d1 = b ∨ d1 = c := by
          have : d1 ∈ ({a, b, c} : Finset ℕ) := by rw [hset]; simp
          simpa only [Finset.mem_insert, Finset.mem_singleton] using this
        have hmem_d2 : d2 = a ∨ d2 = b ∨ d2 = c := by
          have : d2 ∈ ({a, b, c} : Finset ℕ) := by rw [hset]; simp
          simpa only [Finset.mem_insert, Finset.mem_singleton] using this
        have h01 : prob1 p2 {d1, e} = 0 := by
          rcases hmem_d1 with h | h | h
          · rw [← h] at hda; exact prob1_eq_zero_of_exists_not_mem p2 ⟨d1, by simp, hnot2 d1 hd1 hda⟩
          · rw [← h] at hdb; exact prob1_eq_zero_of_exists_not_mem p2 ⟨d1, by simp, hnot2 d1 hd1 hdb⟩
          · rw [← h] at hdc; exact prob1_eq_zero_of_exists_not_mem p2 ⟨d1, by simp, hnot2 d1 hd1 hdc⟩
        have h02 : prob1 p2 {d2, e} = 0 := by
          rcases hmem_d2 with h | h | h
          · rw [← h] at hda; exact prob1_eq_zero_of_exists_not_mem p2 ⟨d2, by simp, hnot2 d2 hd2 hda⟩
          · rw [← h] at hdb; exact prob1_eq_zero_of_exists_not_mem p2 ⟨d2, by simp, hnot2 d2 hd2 hdb⟩
          · rw [← h] at hdc; exact prob1_eq_zero_of_exists_not_mem p2 ⟨d2, by simp, hnot2 d2 hd2 hdc⟩
        linarith
    · -- All 3 in p1: none is pivot of p2!
      change prob2 (.pair1 x u1 u2 v1 v2) p2 {a, b, c} =
        (1 / 8) * prob1 p2 {d2} + (1 / 8) * prob1 p2 {d1} +
        (1 / 8) * prob1 p2 {d2, d3} + (1 / 8) * prob1 p2 {d1, d3} +
        (1 / 2) * prob1 p2 {a, b, c} at heq
      rw [hzero] at heq
      have h2pd1 : ¬ p2.isPivot d1 := fun h => hpiv2 d1 h (Or.inr hd1)
      have h2pd2 : ¬ p2.isPivot d2 := fun h => hpiv2 d2 h (Or.inr hd2)
      have h1a := prob1_single_not_pivot p2 hWF2 h2pd1
      have h1b := prob1_single_not_pivot p2 hWF2 h2pd2
      have h2a := prob1_pair_le p2 hWF2 hd23
      have h2b := prob1_pair_le p2 hWF2 hd13
      have hkill_z : ∀ z : ℕ, (¬ (PairGroup.pair1 x u1 u2 v1 v2).hasElem z ∨ ¬ p2.hasElem z) →
          z ∈ ({d1, d2, d3} : Finset ℕ) → ¬ p2.hasElem z := by
        intro z hdz hzm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hzm
        rcases hzm with h | h | h <;> rw [h] at hdz ⊢
        · exact hnot2 d1 hd1 hdz
        · exact hnot2 d2 hd2 hdz
        · exact hnot2 d3 hd3 hdz
      have ha_in : a ∈ ({d1, d2, d3} : Finset ℕ) := by rw [← hset]; simp
      have hb_in : b ∈ ({d1, d2, d3} : Finset ℕ) := by rw [← hset]; simp
      have hc_in : c ∈ ({d1, d2, d3} : Finset ℕ) := by rw [← hset]; simp
      refine ⟨by linarith, ?_, ?_, ?_⟩
      · intro hor
        have hex : ∃ z ∈ ({d1, d2, d3} : Finset ℕ), ¬ p2.hasElem z := by
          rcases hor with ha | hb | hc
          · exact ⟨a, ha_in, hkill_z a ha ha_in⟩
          · exact ⟨b, hb_in, hkill_z b hb hb_in⟩
          · exact ⟨c, hc_in, hkill_z c hc hc_in⟩
        obtain ⟨z, hzm, hzn2⟩ := hex
        simp only [Finset.mem_insert, Finset.mem_singleton] at hzm
        rcases hzm with h | h | h <;> rw [h] at hzn2
        · have := prob1_single_not_mem p2 hzn2
          have : prob1 p2 {d1, d3} = 0 := prob1_eq_zero_of_exists_not_mem p2 ⟨d1, by simp, hzn2⟩
          linarith
        · have := prob1_single_not_mem p2 hzn2
          have : prob1 p2 {d2, d3} = 0 := prob1_eq_zero_of_exists_not_mem p2 ⟨d2, by simp, hzn2⟩
          linarith
        · have : prob1 p2 {d1, d3} = 0 := prob1_eq_zero_of_exists_not_mem p2 ⟨d3, by simp, hzn2⟩
          have : prob1 p2 {d2, d3} = 0 := prob1_eq_zero_of_exists_not_mem p2 ⟨d3, by simp, hzn2⟩
          linarith
      · intro hda hdb _ _ _ _ _ _
        have hna := hkill_z a hda ha_in
        have hnb := hkill_z b hdb hb_in
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in hb_in
        rcases ha_in with ha_in | ha_in | ha_in <;> rcases hb_in with hb_in | hb_in | hb_in
        all_goals try exact False.elim (hab (ha_in.trans hb_in.symm))
        · rw [ha_in] at hna; rw [hb_in] at hnb
          have := prob1_single_not_mem p2 hna
          have := prob1_single_not_mem p2 hnb
          have : prob1 p2 {d1, d3} = 0 := prob1_eq_zero_of_exists_not_mem p2 ⟨d1, by simp, hna⟩
          have : prob1 p2 {d2, d3} = 0 := prob1_eq_zero_of_exists_not_mem p2 ⟨d2, by simp, hnb⟩
          linarith
        · rw [ha_in] at hna; rw [hb_in] at hnb
          have := prob1_single_not_mem p2 hna
          have : prob1 p2 {d1, d3} = 0 := prob1_eq_zero_of_exists_not_mem p2 ⟨d3, by simp, hnb⟩
          have : prob1 p2 {d2, d3} = 0 := prob1_eq_zero_of_exists_not_mem p2 ⟨d3, by simp, hnb⟩
          linarith
        · rw [ha_in] at hna; rw [hb_in] at hnb
          have := prob1_single_not_mem p2 hna
          have := prob1_single_not_mem p2 hnb
          have : prob1 p2 {d2, d3} = 0 := prob1_eq_zero_of_exists_not_mem p2 ⟨d2, by simp, hna⟩
          have : prob1 p2 {d1, d3} = 0 := prob1_eq_zero_of_exists_not_mem p2 ⟨d1, by simp, hnb⟩
          linarith
        · rw [ha_in] at hna; rw [hb_in] at hnb
          have := prob1_single_not_mem p2 hna
          have : prob1 p2 {d1, d3} = 0 := prob1_eq_zero_of_exists_not_mem p2 ⟨d3, by simp, hnb⟩
          have : prob1 p2 {d2, d3} = 0 := prob1_eq_zero_of_exists_not_mem p2 ⟨d3, by simp, hnb⟩
          linarith
        · rw [ha_in] at hna; rw [hb_in] at hnb
          have := prob1_single_not_mem p2 hnb
          have : prob1 p2 {d1, d3} = 0 := prob1_eq_zero_of_exists_not_mem p2 ⟨d3, by simp, hna⟩
          have : prob1 p2 {d2, d3} = 0 := prob1_eq_zero_of_exists_not_mem p2 ⟨d3, by simp, hna⟩
          linarith
        · rw [ha_in] at hna; rw [hb_in] at hnb
          have := prob1_single_not_mem p2 hnb
          have : prob1 p2 {d1, d3} = 0 := prob1_eq_zero_of_exists_not_mem p2 ⟨d3, by simp, hna⟩
          have : prob1 p2 {d2, d3} = 0 := prob1_eq_zero_of_exists_not_mem p2 ⟨d3, by simp, hna⟩
          linarith
      · intro hda hdb hdc _ _ _ _ _ _
        have hna := hkill_z a hda ha_in
        have hnb := hkill_z b hdb hb_in
        have hnc := hkill_z c hdc hc_in
        have hd1_not : ¬ p2.hasElem d1 := by
          have : d1 ∈ ({a, b, c} : Finset ℕ) := by rw [hset]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with h | h | h <;> rw [h] <;> assumption
        have hd2_not : ¬ p2.hasElem d2 := by
          have : d2 ∈ ({a, b, c} : Finset ℕ) := by rw [hset]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with h | h | h <;> rw [h] <;> assumption
        have := prob1_single_not_mem p2 hd1_not
        have := prob1_single_not_mem p2 hd2_not
        have : prob1 p2 {d1, d3} = 0 := prob1_eq_zero_of_exists_not_mem p2 ⟨d1, by simp, hd1_not⟩
        have : prob1 p2 {d2, d3} = 0 := prob1_eq_zero_of_exists_not_mem p2 ⟨d2, by simp, hd2_not⟩
        linarith

private lemma prob3_triple_le {p1 p2 p3 : PairGroup}
    (hWF1 : p1.WF) (hWF2 : p2.WF) (hWF3 : p3.WF)
    (hpiv12 : ∀ z, p1.isPivot z → ¬ p2.hasElem z)
    (hpiv13 : ∀ z, p1.isPivot z → ¬ p3.hasElem z)
    (hpiv21 : ∀ z, p2.isPivot z → ¬ p1.hasElem z)
    (hpiv23 : ∀ z, p2.isPivot z → ¬ p3.hasElem z)
    (hpiv31 : ∀ z, p3.isPivot z → ¬ p1.hasElem z)
    (hpiv32 : ∀ z, p3.isPivot z → ¬ p2.hasElem z)
    (hdeg2 : ∀ z, p1.hasElem z → ¬ p2.hasElem z ∨ ¬ p3.hasElem z)
    {a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    prob3 p1 p2 p3 {a, b, c} ≤ 9 / 64 := by
  have hpivot : ∀ d e1 e2 : ℕ, ({a, b, c} : Finset ℕ) = {d, e1, e2} →
      d ≠ e1 → d ≠ e2 → e1 ≠ e2 → p1.isPivot d → prob3 p1 p2 p3 {a, b, c} ≤ 9 / 64 := by
    intro d e1 e2 heq hde1 hde2 he12 hpd
    have hnm2 := hpiv12 d hpd
    have hnm3 := hpiv13 d hpd
    unfold prob3
    rw [heq, evalPair_pivot_eq p1 (prob2 p2 p3) hWF1 (by simp) hpd
      (fun S hdS => prob2_eq_zero_of_exists_not_mem p2 p3 ⟨d, hdS, hnm2, hnm3⟩), erase_triple_1 hde1 hde2]
    have hle := (prob2_pair_bounds hWF2 hWF3 hpiv23 hpiv32 he12).1
    linarith
  by_cases h1pa : p1.isPivot a
  · exact hpivot a b c rfl hab hac hbc h1pa
  by_cases h1pb : p1.isPivot b
  · exact hpivot b a c (by ext z; simp; tauto) hab.symm hbc hac h1pb
  by_cases h1pc : p1.isPivot c
  · exact hpivot c a b (by ext z; simp; tauto) hac.symm hbc.symm hab h1pc
  cases p1 with
  | pair2 x1 x2 =>
    have heq : prob3 (.pair2 x1 x2) p2 p3 {a, b, c} = prob2 p2 p3 {a, b, c} := by
      unfold prob3
      exact evalPair_eq_of_disjoint (.pair2 x1 x2) (prob2 p2 p3) (fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact fun h => h.elim h1pa id
        · exact fun h => h.elim h1pb id
        · exact fun h => h.elim h1pc id)
    have hle := (prob2_triple_bounds hWF2 hWF3 hpiv23 hpiv32 hab hac hbc).1
    linarith
  | pair1 x u1 u2 v1 v2 =>
    have hclass := evalPair_pair1_three hWF1 (prob2 p2 p3) hab hac hbc h1pa h1pb h1pc
    rcases hclass with ⟨_, _, _, heq⟩ | ⟨d, e1, e2, hset, hde1, hde2, he12, hd, _, _, heq⟩ |
        ⟨d1, d2, e, hset, hd12, hd1e, hd2e, hd1, hd2, _, hsame | hopp⟩ |
        ⟨d1, d2, d3, hset, hd12, hd13, hd23, hd1, hd2, hd3, heq⟩
    · have hle := (prob2_triple_bounds hWF2 hWF3 hpiv23 hpiv32 hab hac hbc).1
      change prob3 (.pair1 x u1 u2 v1 v2) p2 p3 {a, b, c} = prob2 p2 p3 {a, b, c} at heq
      linarith
    · change prob3 (.pair1 x u1 u2 v1 v2) p2 p3 {a, b, c} =
        (1 / 4) * prob2 p2 p3 {e1, e2} + (3 / 4) * prob2 p2 p3 {a, b, c} at heq
      have h1 := (prob2_pair_bounds hWF2 hWF3 hpiv23 hpiv32 he12).1
      have h2 := (prob2_triple_bounds hWF2 hWF3 hpiv23 hpiv32 hde1 hde2 he12).2.1
        (Or.inl (hdeg2 d (Or.inr hd)))
      rw [hset] at heq ⊢
      linarith
    · change prob3 (.pair1 x u1 u2 v1 v2) p2 p3 {a, b, c} =
        (1 / 4) * prob2 p2 p3 {d2, e} + (1 / 4) * prob2 p2 p3 {d1, e} +
        (1 / 2) * prob2 p2 p3 {a, b, c} at hsame
      have h1 := (prob2_pair_bounds hWF2 hWF3 hpiv23 hpiv32 hd2e).2.1
        (fun h => hpiv21 d2 h (Or.inr hd2)) (fun h => hpiv31 d2 h (Or.inr hd2)) (hdeg2 d2 (Or.inr hd2))
      have h2 := (prob2_pair_bounds hWF2 hWF3 hpiv23 hpiv32 hd1e).2.1
        (fun h => hpiv21 d1 h (Or.inr hd1)) (fun h => hpiv31 d1 h (Or.inr hd1)) (hdeg2 d1 (Or.inr hd1))
      have h3 := (prob2_triple_bounds hWF2 hWF3 hpiv23 hpiv32 hd12 hd1e hd2e).2.1
        (Or.inl (hdeg2 d1 (Or.inr hd1)))
      rw [hset] at hsame ⊢
      linarith
    · change prob3 (.pair1 x u1 u2 v1 v2) p2 p3 {a, b, c} =
        (1 / 8) * prob2 p2 p3 {e} + (1 / 8) * prob2 p2 p3 {d2, e} +
        (1 / 8) * prob2 p2 p3 {d1, e} + (5 / 8) * prob2 p2 p3 {a, b, c} at hopp
      have h0 := (prob2_single_bounds hWF2 hWF3 hpiv23 hpiv32 e).1
      have h1 := (prob2_pair_bounds hWF2 hWF3 hpiv23 hpiv32 hd2e).2.1
        (fun h => hpiv21 d2 h (Or.inr hd2)) (fun h => hpiv31 d2 h (Or.inr hd2)) (hdeg2 d2 (Or.inr hd2))
      have h2 := (prob2_pair_bounds hWF2 hWF3 hpiv23 hpiv32 hd1e).2.1
        (fun h => hpiv21 d1 h (Or.inr hd1)) (fun h => hpiv31 d1 h (Or.inr hd1)) (hdeg2 d1 (Or.inr hd1))
      have h3 := (prob2_triple_bounds hWF2 hWF3 hpiv23 hpiv32 hd12 hd1e hd2e).2.1
        (Or.inl (hdeg2 d1 (Or.inr hd1)))
      rw [hset] at hopp ⊢
      linarith
    · change prob3 (.pair1 x u1 u2 v1 v2) p2 p3 {a, b, c} =
        (1 / 8) * prob2 p2 p3 {d2} + (1 / 8) * prob2 p2 p3 {d1} +
        (1 / 8) * prob2 p2 p3 {d2, d3} + (1 / 8) * prob2 p2 p3 {d1, d3} +
        (1 / 2) * prob2 p2 p3 {a, b, c} at heq
      have h1 := (prob2_single_bounds hWF2 hWF3 hpiv23 hpiv32 d2).2.2
        (fun h => hpiv21 d2 h (Or.inr hd2)) (fun h => hpiv31 d2 h (Or.inr hd2)) (hdeg2 d2 (Or.inr hd2))
      have h2 := (prob2_single_bounds hWF2 hWF3 hpiv23 hpiv32 d1).2.2
        (fun h => hpiv21 d1 h (Or.inr hd1)) (fun h => hpiv31 d1 h (Or.inr hd1)) (hdeg2 d1 (Or.inr hd1))
      have h3 := (prob2_pair_bounds hWF2 hWF3 hpiv23 hpiv32 hd23).2.2.2
        (fun h => hpiv21 d2 h (Or.inr hd2)) (fun h => hpiv31 d2 h (Or.inr hd2)) (hdeg2 d2 (Or.inr hd2))
        (fun h => hpiv21 d3 h (Or.inr hd3)) (fun h => hpiv31 d3 h (Or.inr hd3)) (hdeg2 d3 (Or.inr hd3))
      have h4 := (prob2_pair_bounds hWF2 hWF3 hpiv23 hpiv32 hd13).2.2.2
        (fun h => hpiv21 d1 h (Or.inr hd1)) (fun h => hpiv31 d1 h (Or.inr hd1)) (hdeg2 d1 (Or.inr hd1))
        (fun h => hpiv21 d3 h (Or.inr hd3)) (fun h => hpiv31 d3 h (Or.inr hd3)) (hdeg2 d3 (Or.inr hd3))
      have h5 := (prob2_triple_bounds hWF2 hWF3 hpiv23 hpiv32 hd12 hd13 hd23).2.2.2
        (hdeg2 d1 (Or.inr hd1)) (hdeg2 d2 (Or.inr hd2)) (hdeg2 d3 (Or.inr hd3))
        (fun h => hpiv21 d1 h (Or.inr hd1)) (fun h => hpiv31 d1 h (Or.inr hd1))
        (fun h => hpiv21 d2 h (Or.inr hd2)) (fun h => hpiv31 d2 h (Or.inr hd2))
        (fun h => hpiv21 d3 h (Or.inr hd3)) (fun h => hpiv31 d3 h (Or.inr hd3))
      rw [hset] at heq ⊢
      linarith

private lemma evalSingle_comm (a1 a2 a3 b1 b2 b3 : ℕ) (f : Finset ℕ → ℚ) (T : Finset ℕ) :
    evalSingle a1 a2 a3 (evalSingle b1 b2 b3 f) T =
      evalSingle b1 b2 b3 (evalSingle a1 a2 a3 f) T := by
  simp only [evalSingle, Finset.erase_right_comm]; ring

private lemma evalSingle_triple_eq {w1 w2 w3 : ℕ} (h12 : w1 ≠ w2) (h13 : w1 ≠ w3) (h23 : w2 ≠ w3)
    (f : Finset ℕ → ℚ) {a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    let s : Finset ℕ := {w1, w2, w3}
    evalSingle w1 w2 w3 f {a, b, c} =
      (if a ∈ s then (1 / 3 : ℚ) * f {b, c} else 0) +
      (if b ∈ s then (1 / 3 : ℚ) * f {a, c} else 0) +
      (if c ∈ s then (1 / 3 : ℚ) * f {a, b} else 0) +
      (((3 - (({a, b, c} : Finset ℕ) ∩ s).card : ℕ) : ℚ) / 3) * f {a, b, c} := by
  intro s
  have hterm : ∀ w : ℕ,
      f (({a, b, c} : Finset ℕ).erase w) =
        (if w = a then (1 : ℚ) else 0) * f {b, c} +
        (if w = b then (1 : ℚ) else 0) * f {a, c} +
        (if w = c then (1 : ℚ) else 0) * f {a, b} +
        (1 - (if w = a then (1 : ℚ) else 0) - (if w = b then (1 : ℚ) else 0) -
          (if w = c then (1 : ℚ) else 0)) * f {a, b, c} := by
    intro w
    by_cases h1 : w = a
    · subst h1
      rw [erase_triple_1 hab hac]; simp [hab, hac]
    · by_cases h2 : w = b
      · subst h2
        rw [erase_triple_2 (Ne.symm h1) hbc]; simp [h1, hbc]
      · by_cases h3 : w = c
        · subst h3
          rw [erase_triple_3 (Ne.symm h1) (Ne.symm h2)]; simp [h1, h2]
        · rw [Finset.erase_eq_of_notMem (by simp [h1, h2, h3])]; simp [h1, h2, h3]
  have hind : ∀ y : ℕ,
      (if w1 = y then (1 : ℚ) else 0) + (if w2 = y then 1 else 0) + (if w3 = y then 1 else 0) =
        if y ∈ s then 1 else 0 := by
    intro y
    have hmem : y ∈ s ↔ w1 = y ∨ w2 = y ∨ w3 = y := by
      simp only [s, Finset.mem_insert, Finset.mem_singleton]; tauto
    by_cases h1 : w1 = y
    · have h2 : w2 ≠ y := fun h => h12 (h1.trans h.symm)
      have h3 : w3 ≠ y := fun h => h13 (h1.trans h.symm)
      simp [hmem, h1, h2, h3]
    · by_cases h2 : w2 = y
      · have h3 : w3 ≠ y := fun h => h23 (h2.trans h.symm)
        simp [hmem, h1, h2, h3]
      · by_cases h3 : w3 = y <;> simp [hmem, h1, h2, h3]
  have hcard : (({a, b, c} : Finset ℕ) ∩ s).card =
      (if a ∈ s then 1 else 0) + (if b ∈ s then 1 else 0) + (if c ∈ s then 1 else 0) := by
    have hs1 : (({a, b, c} : Finset ℕ) ∩ s) = ({a, b, c} : Finset ℕ).filter (· ∈ s) := by
      ext z; simp
    rw [hs1, Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]
    split_ifs <;> simp [Finset.card_insert_of_notMem, hab, hac, hbc]
  have hcard_q : (((3 - (({a, b, c} : Finset ℕ) ∩ s).card : ℕ) : ℚ)) =
      3 - (if a ∈ s then (1 : ℚ) else 0) - (if b ∈ s then 1 else 0) - (if c ∈ s then 1 else 0) := by
    rw [hcard]
    have hle : (if a ∈ s then 1 else 0) + (if b ∈ s then 1 else 0) + (if c ∈ s then 1 else 0) ≤ 3 := by
      split_ifs <;> omega
    rw [Nat.cast_sub hle]
    split_ifs <;> norm_num
  unfold evalSingle
  rw [hterm w1, hterm w2, hterm w3, hcard_q]
  have ha := hind a
  have hb := hind b
  have hc := hind c
  have hif : ∀ (P : Prop) [Decidable P] (v : ℚ), (if P then (1 / 3 : ℚ) * v else 0) =
      (1 / 3 : ℚ) * (if P then (1 : ℚ) else 0) * v := by
    intro P _ v; split_ifs <;> ring
  rw [hif (a ∈ s), hif (b ∈ s), hif (c ∈ s), ← ha, ← hb, ← hc]
  ring

private lemma evalSingle_pair_eq {w1 w2 w3 : ℕ} (h12 : w1 ≠ w2) (h13 : w1 ≠ w3) (h23 : w2 ≠ w3)
    (f : Finset ℕ → ℚ) {a b : ℕ} (hab : a ≠ b) :
    let s : Finset ℕ := {w1, w2, w3}
    evalSingle w1 w2 w3 f {a, b} =
      (if a ∈ s then (1 / 3 : ℚ) * f {b} else 0) +
      (if b ∈ s then (1 / 3 : ℚ) * f {a} else 0) +
      (((3 - (({a, b} : Finset ℕ) ∩ s).card : ℕ) : ℚ) / 3) * f {a, b} := by
  intro s
  have hterm : ∀ w : ℕ,
      f (({a, b} : Finset ℕ).erase w) =
        (if w = a then (1 : ℚ) else 0) * f {b} +
        (if w = b then (1 : ℚ) else 0) * f {a} +
        (1 - (if w = a then (1 : ℚ) else 0) - (if w = b then (1 : ℚ) else 0)) * f {a, b} := by
    intro w
    by_cases h1 : w = a
    · subst h1
      rw [erase_pair_left hab]; simp [hab]
    · by_cases h2 : w = b
      · subst h2
        rw [erase_pair_right (Ne.symm h1)]; simp [h1]
      · rw [Finset.erase_eq_of_notMem (by simp [h1, h2])]; simp [h1, h2]
  have hind : ∀ y : ℕ,
      (if w1 = y then (1 : ℚ) else 0) + (if w2 = y then 1 else 0) + (if w3 = y then 1 else 0) =
        if y ∈ s then 1 else 0 := by
    intro y
    have hmem : y ∈ s ↔ w1 = y ∨ w2 = y ∨ w3 = y := by
      simp only [s, Finset.mem_insert, Finset.mem_singleton]; tauto
    by_cases h1 : w1 = y
    · have h2 : w2 ≠ y := fun h => h12 (h1.trans h.symm)
      have h3 : w3 ≠ y := fun h => h13 (h1.trans h.symm)
      simp [hmem, h1, h2, h3]
    · by_cases h2 : w2 = y
      · have h3 : w3 ≠ y := fun h => h23 (h2.trans h.symm)
        simp [hmem, h1, h2, h3]
      · by_cases h3 : w3 = y <;> simp [hmem, h1, h2, h3]
  have hcard : (({a, b} : Finset ℕ) ∩ s).card =
      (if a ∈ s then 1 else 0) + (if b ∈ s then 1 else 0) := by
    have hs1 : (({a, b} : Finset ℕ) ∩ s) = ({a, b} : Finset ℕ).filter (· ∈ s) := by ext z; simp
    rw [hs1, Finset.filter_insert, Finset.filter_singleton]
    split_ifs <;> simp [Finset.card_insert_of_notMem, hab]
  have hcard_q : (((3 - (({a, b} : Finset ℕ) ∩ s).card : ℕ) : ℚ)) =
      3 - (if a ∈ s then (1 : ℚ) else 0) - (if b ∈ s then 1 else 0) := by
    rw [hcard]
    have hle : (if a ∈ s then 1 else 0) + (if b ∈ s then 1 else 0) ≤ 3 := by
      split_ifs <;> omega
    rw [Nat.cast_sub hle]
    split_ifs <;> norm_num
  unfold evalSingle
  rw [hterm w1, hterm w2, hterm w3, hcard_q]
  have ha := hind a
  have hb := hind b
  have hif : ∀ (P : Prop) [Decidable P] (v : ℚ), (if P then (1 / 3 : ℚ) * v else 0) =
      (1 / 3 : ℚ) * (if P then (1 : ℚ) else 0) * v := by
    intro P _ v; split_ifs <;> ring
  rw [hif (a ∈ s), hif (b ∈ s), ← ha, ← hb]
  ring

private lemma probS2P2_triple_canon {p1 p2 : PairGroup} (hWF1 : p1.WF) (hWF2 : p2.WF)
    (hpiv1 : ∀ z, p1.isPivot z → ¬ p2.hasElem z)
    (hpiv2 : ∀ z, p2.isPivot z → ¬ p1.hasElem z)
    (s1' s2' : Finset ℕ) (a1 a2 a3 b1 b2 b3 : ℕ)
    (hs1 : s1' = {a1, a2, a3}) (hs2 : s2' = {b1, b2, b3})
    (ha12 : a1 ≠ a2) (ha13 : a1 ≠ a3) (ha23 : a2 ≠ a3)
    (hb12 : b1 ≠ b2) (hb13 : b1 ≠ b3) (hb23 : b2 ≠ b3)
    (hds : ∀ z, z ∈ s1' ∨ z ∈ s2' → ¬ p1.isPivot z ∧ ¬ p2.isPivot z ∧ (¬ p1.hasElem z ∨ ¬ p2.hasElem z))
    (x y z : ℕ) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hcase : x ∉ s1' ∧ y ∉ s1' ∧ z ∉ s1' ∧ x ∉ s2' ∧ y ∉ s2' ∧ z ∉ s2' ∨
       x ∉ s1' ∧ y ∉ s1' ∧ z ∉ s1' ∧ x ∈ s2' ∧ y ∉ s2' ∧ z ∉ s2' ∨
       x ∉ s1' ∧ y ∉ s1' ∧ z ∉ s1' ∧ x ∈ s2' ∧ y ∈ s2' ∧ z ∉ s2' ∨
       x ∉ s1' ∧ y ∉ s1' ∧ z ∉ s1' ∧ x ∈ s2' ∧ y ∈ s2' ∧ z ∈ s2' ∨
       x ∈ s1' ∧ y ∉ s1' ∧ z ∉ s1' ∧ x ∉ s2' ∧ y ∈ s2' ∧ z ∉ s2' ∨
       x ∈ s1' ∧ y ∉ s1' ∧ z ∉ s1' ∧ x ∉ s2' ∧ y ∈ s2' ∧ z ∈ s2') :
    evalSingle a1 a2 a3 (evalSingle b1 b2 b3 (prob2 p1 p2)) {x, y, z} ≤ 5 / 36 := by
  rw [evalSingle_triple_eq ha12 ha13 ha23 _ hxy hxz hyz]
  simp only [← hs1]
  rcases hcase with ⟨hx1, hy1, hz1, hx2, hy2, hz2⟩ | ⟨hx1, hy1, hz1, hx2, hy2, hz2⟩ |
      ⟨hx1, hy1, hz1, hx2, hy2, hz2⟩ | ⟨hx1, hy1, hz1, hx2, hy2, hz2⟩ |
      ⟨hx1, hy1, hz1, hx2, hy2, hz2⟩ | ⟨hx1, hy1, hz1, hx2, hy2, hz2⟩
  · -- (0, 0)
    have hc1 : (({x, y, z} : Finset ℕ) ∩ s1').card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw; rw [Finset.mem_inter] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw.1 with rfl | rfl | rfl <;> exact absurd hw.2 (by assumption)
    simp only [hx1, hy1, hz1, ↓reduceIte, hc1]
    rw [evalSingle_triple_eq hb12 hb13 hb23 _ hxy hxz hyz]
    simp only [← hs2]
    have hc2 : (({x, y, z} : Finset ℕ) ∩ s2').card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw; rw [Finset.mem_inter] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw.1 with rfl | rfl | rfl <;> exact absurd hw.2 (by assumption)
    simp only [hx2, hy2, hz2, ↓reduceIte, hc2]
    have h3 := (prob2_triple_bounds hWF1 hWF2 hpiv1 hpiv2 hxy hxz hyz).1
    norm_num; linarith
  · -- (0, 1): x ∈ s2'
    have hc1 : (({x, y, z} : Finset ℕ) ∩ s1').card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw; rw [Finset.mem_inter] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw.1 with rfl | rfl | rfl <;> exact absurd hw.2 (by assumption)
    have hc2 : (({x, y, z} : Finset ℕ) ∩ s2').card = 1 := by
      have : ({x, y, z} : Finset ℕ) ∩ s2' = {x} := by
        ext w; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, h⟩; rfl; exact (hy2 h).elim; exact (hz2 h).elim
        · rintro rfl; exact ⟨Or.inl rfl, hx2⟩
      rw [this, Finset.card_singleton]
    simp only [hx1, hy1, hz1, ↓reduceIte, hc1]
    rw [evalSingle_triple_eq hb12 hb13 hb23 _ hxy hxz hyz]
    simp only [← hs2, hx2, hy2, hz2, ↓reduceIte, hc2]
    have ⟨_, _, hdx⟩ := hds x (Or.inr hx2)
    have h2 := (prob2_pair_bounds hWF1 hWF2 hpiv1 hpiv2 hyz).1
    have h3 := (prob2_triple_bounds hWF1 hWF2 hpiv1 hpiv2 hxy hxz hyz).2.1 (Or.inl hdx)
    norm_num; linarith
  · -- (0, 2): x, y ∈ s2'
    have hc1 : (({x, y, z} : Finset ℕ) ∩ s1').card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw; rw [Finset.mem_inter] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw.1 with rfl | rfl | rfl <;> exact absurd hw.2 (by assumption)
    have hc2 : (({x, y, z} : Finset ℕ) ∩ s2').card = 2 := by
      have : ({x, y, z} : Finset ℕ) ∩ s2' = {x, y} := by
        ext w; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, h⟩; exact Or.inl rfl; exact Or.inr rfl; exact (hz2 h).elim
        · rintro (rfl | rfl); exact ⟨Or.inl rfl, hx2⟩; exact ⟨Or.inr (Or.inl rfl), hy2⟩
      rw [this, Finset.card_pair hxy]
    simp only [hx1, hy1, hz1, ↓reduceIte, hc1]
    rw [evalSingle_triple_eq hb12 hb13 hb23 _ hxy hxz hyz]
    simp only [← hs2, hx2, hy2, hz2, ↓reduceIte, hc2]
    have ⟨h1x, h2x, hdx⟩ := hds x (Or.inr hx2)
    have ⟨h1y, h2y, hdy⟩ := hds y (Or.inr hy2)
    have h2a := (prob2_pair_bounds hWF1 hWF2 hpiv1 hpiv2 hyz).2.1 h1y h2y hdy
    have h2b := (prob2_pair_bounds hWF1 hWF2 hpiv1 hpiv2 hxz).2.1 h1x h2x hdx
    have h3 := (prob2_triple_bounds hWF1 hWF2 hpiv1 hpiv2 hxy hxz hyz).2.1 (Or.inl hdx)
    norm_num; linarith
  · -- (0, 3): x, y, z ∈ s2'
    have hc1 : (({x, y, z} : Finset ℕ) ∩ s1').card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw; rw [Finset.mem_inter] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw.1 with rfl | rfl | rfl <;> exact absurd hw.2 (by assumption)
    have hc2 : (({x, y, z} : Finset ℕ) ∩ s2').card = 3 := by
      have : ({x, y, z} : Finset ℕ) ∩ s2' = {x, y, z} := by
        ext w; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · exact And.left
        · rintro (rfl | rfl | rfl)
          · exact ⟨Or.inl rfl, hx2⟩
          · exact ⟨Or.inr (Or.inl rfl), hy2⟩
          · exact ⟨Or.inr (Or.inr rfl), hz2⟩
      rw [this, Finset.card_insert_of_notMem, Finset.card_pair hyz]; simp [hxy, hxz]
    simp only [hx1, hy1, hz1, ↓reduceIte, hc1]
    rw [evalSingle_triple_eq hb12 hb13 hb23 _ hxy hxz hyz]
    simp only [← hs2, hx2, hy2, hz2, ↓reduceIte, hc2]
    have ⟨h1x, h2x, hdx⟩ := hds x (Or.inr hx2)
    have ⟨h1y, h2y, hdy⟩ := hds y (Or.inr hy2)
    have ⟨h1z, h2z, hdz⟩ := hds z (Or.inr hz2)
    have h2a := (prob2_pair_bounds hWF1 hWF2 hpiv1 hpiv2 hyz).2.2.2 h1y h2y hdy h1z h2z hdz
    have h2b := (prob2_pair_bounds hWF1 hWF2 hpiv1 hpiv2 hxz).2.2.2 h1x h2x hdx h1z h2z hdz
    have h2c := (prob2_pair_bounds hWF1 hWF2 hpiv1 hpiv2 hxy).2.2.2 h1x h2x hdx h1y h2y hdy
    norm_num; linarith
  · -- (1, 1): x ∈ s1', y ∈ s2'
    have hc1 : (({x, y, z} : Finset ℕ) ∩ s1').card = 1 := by
      have : ({x, y, z} : Finset ℕ) ∩ s1' = {x} := by
        ext w; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, h⟩; rfl; exact (hy1 h).elim; exact (hz1 h).elim
        · rintro rfl; exact ⟨Or.inl rfl, hx1⟩
      rw [this, Finset.card_singleton]
    have hc2_yz : (({y, z} : Finset ℕ) ∩ s2').card = 1 := by
      have : ({y, z} : Finset ℕ) ∩ s2' = {y} := by
        ext w; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, h⟩; rfl; exact (hz2 h).elim
        · rintro rfl; exact ⟨Or.inl rfl, hy2⟩
      rw [this, Finset.card_singleton]
    have hc2_xyz : (({x, y, z} : Finset ℕ) ∩ s2').card = 1 := by
      have : ({x, y, z} : Finset ℕ) ∩ s2' = {y} := by
        ext w; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, h⟩; exact (hx2 h).elim; rfl; exact (hz2 h).elim
        · rintro rfl; exact ⟨Or.inr (Or.inl rfl), hy2⟩
      rw [this, Finset.card_singleton]
    simp only [hx1, hy1, hz1, ↓reduceIte, hc1]
    rw [evalSingle_pair_eq hb12 hb13 hb23 _ hyz,
      evalSingle_triple_eq hb12 hb13 hb23 _ hxy hxz hyz]
    simp only [← hs2, hy2, hz2, hx2, ↓reduceIte, hc2_yz, hc2_xyz]
    have ⟨h1x, h2x, hdx⟩ := hds x (Or.inl hx1)
    have ⟨h1y, h2y, hdy⟩ := hds y (Or.inr hy2)
    by_cases hzp : p1.isPivot z ∨ p2.isPivot z
    · have hs_z := (prob2_single_bounds hWF1 hWF2 hpiv1 hpiv2 z).1
      have hp_yz := (prob2_pair_bounds hWF1 hWF2 hpiv1 hpiv2 hyz).2.2.1 h1y h2y hdy hzp
      have hp_xz := (prob2_pair_bounds hWF1 hWF2 hpiv1 hpiv2 hxz).2.2.1 h1x h2x hdx hzp
      have ht_xyz := (prob2_triple_bounds hWF1 hWF2 hpiv1 hpiv2 hxy hxz hyz).2.1 (Or.inl hdx)
      norm_num; linarith
    · push Not at hzp
      have hs_z := (prob2_single_bounds hWF1 hWF2 hpiv1 hpiv2 z).2.1 hzp.1 hzp.2
      have hp_yz := (prob2_pair_bounds hWF1 hWF2 hpiv1 hpiv2 hyz).2.1 h1y h2y hdy
      have hp_xz := (prob2_pair_bounds hWF1 hWF2 hpiv1 hpiv2 hxz).2.1 h1x h2x hdx
      have ht_xyz := (prob2_triple_bounds hWF1 hWF2 hpiv1 hpiv2 hxy hxz hyz).2.2.1
        hdx hdy h1x h2x h1y h2y hzp.1 hzp.2
      norm_num; linarith
  · -- (1, 2): x ∈ s1', y, z ∈ s2'
    have hc1 : (({x, y, z} : Finset ℕ) ∩ s1').card = 1 := by
      have : ({x, y, z} : Finset ℕ) ∩ s1' = {x} := by
        ext w; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, h⟩; rfl; exact (hy1 h).elim; exact (hz1 h).elim
        · rintro rfl; exact ⟨Or.inl rfl, hx1⟩
      rw [this, Finset.card_singleton]
    have hc2_yz : (({y, z} : Finset ℕ) ∩ s2').card = 2 := by
      have : ({y, z} : Finset ℕ) ∩ s2' = {y, z} := by
        ext w; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · exact And.left
        · rintro (rfl | rfl); exact ⟨Or.inl rfl, hy2⟩; exact ⟨Or.inr rfl, hz2⟩
      rw [this, Finset.card_pair hyz]
    have hc2_xyz : (({x, y, z} : Finset ℕ) ∩ s2').card = 2 := by
      have : ({x, y, z} : Finset ℕ) ∩ s2' = {y, z} := by
        ext w; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, h⟩; exact (hx2 h).elim; exact Or.inl rfl; exact Or.inr rfl
        · rintro (rfl | rfl); exact ⟨Or.inr (Or.inl rfl), hy2⟩; exact ⟨Or.inr (Or.inr rfl), hz2⟩
      rw [this, Finset.card_pair hyz]
    simp only [hx1, hy1, hz1, ↓reduceIte, hc1]
    rw [evalSingle_pair_eq hb12 hb13 hb23 _ hyz,
      evalSingle_triple_eq hb12 hb13 hb23 _ hxy hxz hyz]
    simp only [← hs2, hy2, hz2, hx2, ↓reduceIte, hc2_yz, hc2_xyz]
    have ⟨h1x, h2x, hdx⟩ := hds x (Or.inl hx1)
    have ⟨h1y, h2y, hdy⟩ := hds y (Or.inr hy2)
    have ⟨h1z, h2z, hdz⟩ := hds z (Or.inr hz2)
    have hs_z := (prob2_single_bounds hWF1 hWF2 hpiv1 hpiv2 z).2.2 h1z h2z hdz
    have hs_y := (prob2_single_bounds hWF1 hWF2 hpiv1 hpiv2 y).2.2 h1y h2y hdy
    have hp_yz := (prob2_pair_bounds hWF1 hWF2 hpiv1 hpiv2 hyz).2.2.2 h1y h2y hdy h1z h2z hdz
    have hp_xz := (prob2_pair_bounds hWF1 hWF2 hpiv1 hpiv2 hxz).2.2.2 h1x h2x hdx h1z h2z hdz
    have hp_xy := (prob2_pair_bounds hWF1 hWF2 hpiv1 hpiv2 hxy).2.2.2 h1x h2x hdx h1y h2y hdy
    have ht_xyz := (prob2_triple_bounds hWF1 hWF2 hpiv1 hpiv2 hxy hxz hyz).2.2.2
      hdx hdy hdz h1x h2x h1y h2y h1z h2z
    norm_num; linarith

private lemma probS2P2_triple_le {u1 u2 u3 v1 v2 v3 : ℕ}
    (hu12 : u1 ≠ u2) (hu13 : u1 ≠ u3) (hu23 : u2 ≠ u3)
    (hv12 : v1 ≠ v2) (hv13 : v1 ≠ v3) (hv23 : v2 ≠ v3)
    (hdisj_uv : Disjoint ({u1, u2, u3} : Finset ℕ) {v1, v2, v3})
    {p1 p2 : PairGroup} (hWF1 : p1.WF) (hWF2 : p2.WF)
    (hpiv1 : ∀ z, p1.isPivot z → ¬ p2.hasElem z)
    (hpiv2 : ∀ z, p2.isPivot z → ¬ p1.hasElem z)
    (hdeg_s : ∀ z, z ∈ ({u1, u2, u3} : Finset ℕ) ∨ z ∈ ({v1, v2, v3} : Finset ℕ) →
      ¬ p1.isPivot z ∧ ¬ p2.isPivot z ∧ (¬ p1.hasElem z ∨ ¬ p2.hasElem z))
    {a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    evalSingle u1 u2 u3 (evalSingle v1 v2 v3 (prob2 p1 p2)) {a, b, c} ≤ 5 / 36 := by
  let s1 : Finset ℕ := {u1, u2, u3}
  let s2 : Finset ℕ := {v1, v2, v3}
  have classify : ∀ w : ℕ, (w ∈ s1 ∧ w ∉ s2) ∨ (w ∉ s1 ∧ w ∈ s2) ∨ (w ∉ s1 ∧ w ∉ s2) := fun w => by
    by_cases h1 : w ∈ s1
    · exact Or.inl ⟨h1, Finset.disjoint_left.mp hdisj_uv h1⟩
    · by_cases h2 : w ∈ s2
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
      · exact Or.inr (Or.inr ⟨h1, h2⟩)
  have h1_symm : ∀ (x y z : ℕ), x ≠ y → x ≠ z → y ≠ z →
      ({a, b, c} : Finset ℕ) = {x, y, z} →
      (x ∉ s1 ∧ y ∉ s1 ∧ z ∉ s1 ∧ x ∉ s2 ∧ y ∉ s2 ∧ z ∉ s2 ∨
       x ∉ s1 ∧ y ∉ s1 ∧ z ∉ s1 ∧ x ∈ s2 ∧ y ∉ s2 ∧ z ∉ s2 ∨
       x ∉ s1 ∧ y ∉ s1 ∧ z ∉ s1 ∧ x ∈ s2 ∧ y ∈ s2 ∧ z ∉ s2 ∨
       x ∉ s1 ∧ y ∉ s1 ∧ z ∉ s1 ∧ x ∈ s2 ∧ y ∈ s2 ∧ z ∈ s2 ∨
       x ∈ s1 ∧ y ∉ s1 ∧ z ∉ s1 ∧ x ∉ s2 ∧ y ∈ s2 ∧ z ∉ s2 ∨
       x ∈ s1 ∧ y ∉ s1 ∧ z ∉ s1 ∧ x ∉ s2 ∧ y ∈ s2 ∧ z ∈ s2) →
      evalSingle u1 u2 u3 (evalSingle v1 v2 v3 (prob2 p1 p2)) {a, b, c} ≤ 5 / 36 := by
    intro x y z hxy hxz hyz hset hcase
    rw [hset]
    exact probS2P2_triple_canon hWF1 hWF2 hpiv1 hpiv2 s1 s2 u1 u2 u3 v1 v2 v3
      rfl rfl hu12 hu13 hu23 hv12 hv13 hv23 hdeg_s x y z hxy hxz hyz hcase
  have h2_symm : ∀ (x y z : ℕ), x ≠ y → x ≠ z → y ≠ z →
      ({a, b, c} : Finset ℕ) = {x, y, z} →
      (x ∉ s2 ∧ y ∉ s2 ∧ z ∉ s2 ∧ x ∉ s1 ∧ y ∉ s1 ∧ z ∉ s1 ∨
       x ∉ s2 ∧ y ∉ s2 ∧ z ∉ s2 ∧ x ∈ s1 ∧ y ∉ s1 ∧ z ∉ s1 ∨
       x ∉ s2 ∧ y ∉ s2 ∧ z ∉ s2 ∧ x ∈ s1 ∧ y ∈ s1 ∧ z ∉ s1 ∨
       x ∉ s2 ∧ y ∉ s2 ∧ z ∉ s2 ∧ x ∈ s1 ∧ y ∈ s1 ∧ z ∈ s1 ∨
       x ∈ s2 ∧ y ∉ s2 ∧ z ∉ s2 ∧ x ∉ s1 ∧ y ∈ s1 ∧ z ∉ s1 ∨
       x ∈ s2 ∧ y ∉ s2 ∧ z ∉ s2 ∧ x ∉ s1 ∧ y ∈ s1 ∧ z ∈ s1) →
      evalSingle u1 u2 u3 (evalSingle v1 v2 v3 (prob2 p1 p2)) {a, b, c} ≤ 5 / 36 := by
    intro x y z hxy hxz hyz hset hcase
    rw [hset, evalSingle_comm]
    exact probS2P2_triple_canon hWF1 hWF2 hpiv1 hpiv2 s2 s1 v1 v2 v3 u1 u2 u3
      rfl rfl hv12 hv13 hv23 hu12 hu13 hu23 (fun w hw => hdeg_s w hw.symm) x y z hxy hxz hyz hcase
  have h_acb : ({a, b, c} : Finset ℕ) = {a, c, b} := by ext w; simp; tauto
  have h_bac : ({a, b, c} : Finset ℕ) = {b, a, c} := by ext w; simp; tauto
  have h_bca : ({a, b, c} : Finset ℕ) = {b, c, a} := by ext w; simp; tauto
  have h_cab : ({a, b, c} : Finset ℕ) = {c, a, b} := by ext w; simp; tauto
  have h_cba : ({a, b, c} : Finset ℕ) = {c, b, a} := by ext w; simp; tauto
  rcases classify a with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ <;>
    rcases classify b with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩ <;>
    rcases classify c with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
  · -- (s1, s1, s1)
    exact h2_symm a b c hab hac hbc rfl (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha2, hb2, hc2, ha1, hb1, hc1⟩))))
  · -- (s1, s1, s2)
    exact h2_symm c a b hac.symm hbc.symm hab h_cab (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hc2, ha2, hb2, hc1, ha1, hb1⟩)))))
  · -- (s1, s1, none)
    exact h2_symm a b c hab hac hbc rfl (Or.inr (Or.inr (Or.inl ⟨ha2, hb2, hc2, ha1, hb1, hc1⟩)))
  · -- (s1, s2, s1)
    exact h2_symm b a c hab.symm hbc hac h_bac (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hb2, ha2, hc2, hb1, ha1, hc1⟩)))))
  · -- (s1, s2, s2)
    exact h1_symm a b c hab hac hbc rfl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ha1, hb1, hc1, ha2, hb2, hc2⟩)))))
  · -- (s1, s2, none)
    exact h1_symm a b c hab hac hbc rfl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha1, hb1, hc1, ha2, hb2, hc2⟩)))))
  · -- (s1, none, s1)
    exact h2_symm a c b hac hab hbc.symm h_acb (Or.inr (Or.inr (Or.inl ⟨ha2, hc2, hb2, ha1, hc1, hb1⟩)))
  · -- (s1, none, s2)
    exact h1_symm a c b hac hab hbc.symm h_acb (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha1, hc1, hb1, ha2, hc2, hb2⟩)))))
  · -- (s1, none, none)
    exact h2_symm a b c hab hac hbc rfl (Or.inr (Or.inl ⟨ha2, hb2, hc2, ha1, hb1, hc1⟩))
  · -- (s2, s1, s1)
    exact h2_symm a b c hab hac hbc rfl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ha2, hb2, hc2, ha1, hb1, hc1⟩)))))
  · -- (s2, s1, s2)
    exact h1_symm b a c hab.symm hbc hac h_bac (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hb1, ha1, hc1, hb2, ha2, hc2⟩)))))
  · -- (s2, s1, none)
    exact h1_symm b a c hab.symm hbc hac h_bac (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hb1, ha1, hc1, hb2, ha2, hc2⟩)))))
  · -- (s2, s2, s1)
    exact h1_symm c a b hac.symm hbc.symm hab h_cab (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hc1, ha1, hb1, hc2, ha2, hb2⟩)))))
  · -- (s2, s2, s2)
    exact h1_symm a b c hab hac hbc rfl (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha1, hb1, hc1, ha2, hb2, hc2⟩))))
  · -- (s2, s2, none)
    exact h1_symm a b c hab hac hbc rfl (Or.inr (Or.inr (Or.inl ⟨ha1, hb1, hc1, ha2, hb2, hc2⟩)))
  · -- (s2, none, s1)
    exact h1_symm c a b hac.symm hbc.symm hab h_cab (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc1, ha1, hb1, hc2, ha2, hb2⟩)))))
  · -- (s2, none, s2)
    exact h1_symm a c b hac hab hbc.symm h_acb (Or.inr (Or.inr (Or.inl ⟨ha1, hc1, hb1, ha2, hc2, hb2⟩)))
  · -- (s2, none, none)
    exact h1_symm a b c hab hac hbc rfl (Or.inr (Or.inl ⟨ha1, hb1, hc1, ha2, hb2, hc2⟩))
  · -- (none, s1, s1)
    exact h2_symm b c a hbc hab.symm hac.symm h_bca (Or.inr (Or.inr (Or.inl ⟨hb2, hc2, ha2, hb1, hc1, ha1⟩)))
  · -- (none, s1, s2)
    exact h1_symm b c a hbc hab.symm hac.symm h_bca (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hb1, hc1, ha1, hb2, hc2, ha2⟩)))))
  · -- (none, s1, none)
    exact h2_symm b a c hab.symm hbc hac h_bac (Or.inr (Or.inl ⟨hb2, ha2, hc2, hb1, ha1, hc1⟩))
  · -- (none, s2, s1)
    exact h1_symm c b a hbc.symm hac.symm hab.symm h_cba (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc1, hb1, ha1, hc2, hb2, ha2⟩)))))
  · -- (none, s2, s2)
    exact h1_symm b c a hbc hab.symm hac.symm h_bca (Or.inr (Or.inr (Or.inl ⟨hb1, hc1, ha1, hb2, hc2, ha2⟩)))
  · -- (none, s2, none)
    exact h1_symm b a c hab.symm hbc hac h_bac (Or.inr (Or.inl ⟨hb1, ha1, hc1, hb2, ha2, hc2⟩))
  · -- (none, none, s1)
    exact h2_symm c a b hac.symm hbc.symm hab h_cab (Or.inr (Or.inl ⟨hc2, ha2, hb2, hc1, ha1, hb1⟩))
  · -- (none, none, s2)
    exact h1_symm c a b hac.symm hbc.symm hab h_cab (Or.inr (Or.inl ⟨hc1, ha1, hb1, hc2, ha2, hb2⟩))
  · -- (none, none, none)
    exact h1_symm a b c hab hac hbc rfl (Or.inl ⟨ha1, hb1, hc1, ha2, hb2, hc2⟩)

private lemma mkPairGroup_of_inter {e1 e2 : Finset ℕ} (h1 : e1.card = 3) (h2 : e2.card = 3)
    (hne : e1 ≠ e2) (hinter : (e1 ∩ e2).Nonempty) :
    ∃ p : PairGroup, p.WF ∧
      (∀ S, p.Hits S → (e1 ∩ S).Nonempty ∧ (e2 ∩ S).Nonempty) ∧
      (∀ z, p.isPivot z → z ∈ e1 ∧ z ∈ e2) ∧
      (∀ z, p.hasElem z → z ∈ e1 ∨ z ∈ e2) := by
  have hle2 : (e1 ∩ e2).card ≤ 2 := by
    by_contra hgt
    push Not at hgt
    have hge3 : 3 ≤ (e1 ∩ e2).card := by omega
    have hsub1 := Finset.inter_subset_left (s₁ := e1) (s₂ := e2)
    have hsub2 := Finset.inter_subset_right (s₁ := e1) (s₂ := e2)
    have heq1 : e1 ∩ e2 = e1 := Finset.eq_of_subset_of_card_le hsub1 (by omega)
    have heq2 : e1 ∩ e2 = e2 := Finset.eq_of_subset_of_card_le hsub2 (by omega)
    exact hne (heq1.symm.trans heq2)
  have hpos : 1 ≤ (e1 ∩ e2).card := Finset.card_pos.mpr hinter
  by_cases hc2 : (e1 ∩ e2).card = 2
  · obtain ⟨x1, x2, hx12, heq⟩ := card_finset_eq_two hc2
    have hx1 : x1 ∈ e1 ∧ x1 ∈ e2 := Finset.mem_inter.mp (by rw [heq]; simp)
    have hx2 : x2 ∈ e1 ∧ x2 ∈ e2 := Finset.mem_inter.mp (by rw [heq]; simp)
    refine ⟨.pair2 x1 x2, hx12, ?_, ?_, ?_⟩
    · intro S hS
      rcases hS with h | h
      · exact ⟨⟨x1, Finset.mem_inter.mpr ⟨hx1.1, h⟩⟩, ⟨x1, Finset.mem_inter.mpr ⟨hx1.2, h⟩⟩⟩
      · exact ⟨⟨x2, Finset.mem_inter.mpr ⟨hx2.1, h⟩⟩, ⟨x2, Finset.mem_inter.mpr ⟨hx2.2, h⟩⟩⟩
    · intro z hz; rcases hz with rfl | rfl <;> assumption
    · intro z hz
      rcases hz with (rfl | rfl) | hf
      · exact Or.inl hx1.1
      · exact Or.inl hx2.1
      · exact hf.elim
  · have hc1 : (e1 ∩ e2).card = 1 := by omega
    obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hc1
    have hx : x ∈ e1 ∧ x ∈ e2 := Finset.mem_inter.mp (by rw [hx_eq]; simp)
    have he1' : (e1.erase x).card = 2 := by rw [Finset.card_erase_of_mem hx.1, h1]
    have he2' : (e2.erase x).card = 2 := by rw [Finset.card_erase_of_mem hx.2, h2]
    obtain ⟨u1, u2, hu12, he1'eq⟩ := card_finset_eq_two he1'
    obtain ⟨v1, v2, hv12, he2'eq⟩ := card_finset_eq_two he2'
    have hu1 : u1 ≠ x ∧ u1 ∈ e1 := Finset.mem_erase.mp (by rw [he1'eq]; simp)
    have hu2 : u2 ≠ x ∧ u2 ∈ e1 := Finset.mem_erase.mp (by rw [he1'eq]; simp)
    have hv1 : v1 ≠ x ∧ v1 ∈ e2 := Finset.mem_erase.mp (by rw [he2'eq]; simp)
    have hv2 : v2 ≠ x ∧ v2 ∈ e2 := Finset.mem_erase.mp (by rw [he2'eq]; simp)
    have hdisj : ∀ u ∈ e1.erase x, ∀ v ∈ e2.erase x, u ≠ v := by
      intro u hu v hv hequv
      subst hequv
      have hm : u ∈ e1 ∩ e2 := Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hu).2, (Finset.mem_erase.mp hv).2⟩
      rw [hx_eq, Finset.mem_singleton] at hm
      exact (Finset.mem_erase.mp hu).1 hm
    refine ⟨.pair1 x u1 u2 v1 v2,
      ⟨hu1.1.symm, hu2.1.symm, hv1.1.symm, hv2.1.symm, hu12,
       hdisj u1 (by rw [he1'eq]; simp) v1 (by rw [he2'eq]; simp),
       hdisj u1 (by rw [he1'eq]; simp) v2 (by rw [he2'eq]; simp),
       hdisj u2 (by rw [he1'eq]; simp) v1 (by rw [he2'eq]; simp),
       hdisj u2 (by rw [he1'eq]; simp) v2 (by rw [he2'eq]; simp), hv12⟩, ?_, ?_, ?_⟩
    · intro S ⟨hS1, hS2⟩
      constructor
      · rcases hS1 with h | h | h
        · exact ⟨x, Finset.mem_inter.mpr ⟨hx.1, h⟩⟩
        · exact ⟨u1, Finset.mem_inter.mpr ⟨hu1.2, h⟩⟩
        · exact ⟨u2, Finset.mem_inter.mpr ⟨hu2.2, h⟩⟩
      · rcases hS2 with h | h | h
        · exact ⟨x, Finset.mem_inter.mpr ⟨hx.2, h⟩⟩
        · exact ⟨v1, Finset.mem_inter.mpr ⟨hv1.2, h⟩⟩
        · exact ⟨v2, Finset.mem_inter.mpr ⟨hv2.2, h⟩⟩
    · intro z hz; subst hz; exact hx
    · intro z hz
      rcases hz with rfl | (rfl | rfl | rfl | rfl)
      · exact Or.inl hx.1
      · exact Or.inl hu1.2
      · exact Or.inl hu2.2
      · exact Or.inr hv1.2
      · exact Or.inr hv2.2

private lemma list_map_sum_le_mul {α : Type*} (L : List α) (f : α → ℚ) (c : ℚ)
    (hf : ∀ x ∈ L, f x ≤ c) : (L.map f).sum ≤ (L.length : ℚ) * c := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have h1 := hf x (by simp)
    have h2 := ih (fun y hy => hf y (by simp [hy]))
    linarith

private lemma goodPair_of_sum_le_13 {𝒜 ℬ : Finset (Finset ℕ)}
    (hA : ∀ e ∈ 𝒜, e.card = 3) (hB : ∀ f ∈ ℬ, f.card = 3)
    (hsum : 𝒜.card + ℬ.card ≤ 13) : GoodPair 𝒜 ℬ := by
  classical
  -- WLOG 𝒜.card ≤ ℬ.card (so 𝒜.card ≤ 6)
  suffices hmain : ∀ (𝒜 ℬ : Finset (Finset ℕ)),
      (∀ e ∈ 𝒜, e.card = 3) → (∀ f ∈ ℬ, f.card = 3) →
      𝒜.card + ℬ.card ≤ 13 → 𝒜.card ≤ ℬ.card → GoodPair 𝒜 ℬ by
    by_cases hle : 𝒜.card ≤ ℬ.card
    · exact hmain 𝒜 ℬ hA hB hsum hle
    · exact goodPair_symm (hmain ℬ 𝒜 hB hA (by omega) (by omega))
  clear hsum hA hB 𝒜 ℬ
  intro 𝒜 ℬ hA hB hsum hleAB
  have hA6 : 𝒜.card ≤ 6 := by omega
  by_cases htauA : ∃ x y : ℕ, ∀ e ∈ 𝒜, x ∈ e ∨ y ∈ e
  · exact goodPair_of_tau_le_two hB htauA
  by_cases htauB : ∃ x y : ℕ, ∀ f ∈ ℬ, x ∈ f ∨ y ∈ f
  · exact goodPair_symm (goodPair_of_tau_le_two hA htauB)
  push Not at htauA htauB
  -- Helper: any family of ≤ 2 sets of card 3 has a hitting set of size ≤ 2
  have hcard_ge3 : 3 ≤ 𝒜.card := by
    by_contra hlt3
    push Not at hlt3
    by_cases h0 : 𝒜.card = 0
    · obtain ⟨e, he, _⟩ := htauA 0 0
      rw [Finset.card_eq_zero.mp h0] at he; exact Finset.notMem_empty e he
    by_cases h1 : 𝒜.card = 1
    · obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp h1
      have he₀A : e₀ ∈ 𝒜 := by rw [he₀]; simp
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hA e₀ he₀A]; omega)
      obtain ⟨e, he, hxe, _⟩ := htauA x x
      rw [he₀, Finset.mem_singleton] at he; subst he; exact hxe hx
    · have h2 : 𝒜.card = 2 := by omega
      obtain ⟨e1, e2, _, heq⟩ := Finset.card_eq_two.mp h2
      have he1A : e1 ∈ 𝒜 := by rw [heq]; simp
      have he2A : e2 ∈ 𝒜 := by rw [heq]; simp
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hA e1 he1A]; omega)
      obtain ⟨y, hy⟩ := Finset.card_pos.mp (by rw [hA e2 he2A]; omega)
      obtain ⟨e, he, hxe, hye⟩ := htauA x y
      rw [heq] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact hxe hx
      · exact hye hy
  -- Helper: no element hits ≥ 𝒜.card - 1 sets of 𝒜, nor ≥ ℬ.card - 1 sets of ℬ
  have hnot_deg_A : ∀ x : ℕ, 2 ≤ (𝒜.filter (x ∉ ·)).card := by
    intro x
    by_contra hlt2
    push Not at hlt2
    by_cases h0 : (𝒜.filter (x ∉ ·)).card = 0
    · obtain ⟨e, he, hxe, _⟩ := htauA x x
      have hmem : e ∈ 𝒜.filter (x ∉ ·) := Finset.mem_filter.mpr ⟨he, hxe⟩
      rw [Finset.card_eq_zero.mp h0] at hmem; exact Finset.notMem_empty e hmem
    · have h1 : (𝒜.filter (x ∉ ·)).card = 1 := by omega
      obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp h1
      have he₀A : e₀ ∈ 𝒜 := (Finset.mem_filter.mp (by rw [he₀]; simp)).1
      obtain ⟨y, hy⟩ := Finset.card_pos.mp (by rw [hA e₀ he₀A]; omega)
      obtain ⟨e, he, hxe, hye⟩ := htauA x y
      have hm : e ∈ 𝒜.filter (x ∉ ·) := Finset.mem_filter.mpr ⟨he, hxe⟩
      rw [he₀, Finset.mem_singleton] at hm; subst hm; exact hye hy
  have hnot_deg_B : ∀ x : ℕ, 2 ≤ (ℬ.filter (x ∉ ·)).card := by
    intro x
    by_contra hlt2
    push Not at hlt2
    by_cases h0 : (ℬ.filter (x ∉ ·)).card = 0
    · obtain ⟨f, hf, hxf, _⟩ := htauB x x
      have hmem : f ∈ ℬ.filter (x ∉ ·) := Finset.mem_filter.mpr ⟨hf, hxf⟩
      rw [Finset.card_eq_zero.mp h0] at hmem; exact Finset.notMem_empty f hmem
    · have h1 : (ℬ.filter (x ∉ ·)).card = 1 := by omega
      obtain ⟨f₀, hf₀⟩ := Finset.card_eq_one.mp h1
      have hf₀B : f₀ ∈ ℬ := (Finset.mem_filter.mp (by rw [hf₀]; simp)).1
      obtain ⟨y, hy⟩ := Finset.card_pos.mp (by rw [hB f₀ hf₀B]; omega)
      obtain ⟨f, hf, hxf, hyf⟩ := htauB x y
      have hm : f ∈ ℬ.filter (x ∉ ·) := Finset.mem_filter.mpr ⟨hf, hxf⟩
      rw [hf₀, Finset.mem_singleton] at hm; subst hm; exact hyf hy
  -- Helper: if a subcollection ℱ ⊆ 𝒜 is pairwise disjoint and all remaining sets hit P, done!
  have hdisj_sub : ∀ (P : Finset ℕ) (ℱ : Finset (Finset ℕ)),
      ℱ ⊆ 𝒜 →
      (∀ e ∈ ℱ, Disjoint P e) →
      (∀ e1 ∈ ℱ, ∀ e2 ∈ ℱ, e1 ≠ e2 → Disjoint e1 e2) →
      (∀ a ∈ 𝒜, (a ∩ P).Nonempty ∨ a ∈ ℱ) →
      ((P = ∅ ∧ 3 ≤ ℱ.card ∧ ℬ.card < 27) ∨
       (P.card = 1 ∧ 2 ≤ ℱ.card ∧ ℬ.card < 9) ∨
       (∃ x, P = {x} ∧ ℱ.card = 2 ∧ ℬ.card ≤ 9 ∧ ∃ f₀ ∈ ℬ, x ∉ f₀)) →
      GoodPair 𝒜 ℬ := by
    intro P ℱ hFsub hPdisj hFdisj hcov hcond
    let eqv : Fin ℱ.card ≃ ℱ := (Fintype.equivFinOfCardEq (by simp)).symm
    let e : Fin ℱ.card → Finset ℕ := fun i => (eqv i).1
    apply goodPair_of_disjoint_cover hB P e
    · intro i; exact hA (eqv i).1 (hFsub (eqv i).2)
    · intro i j hij
      exact hFdisj (eqv i).1 (eqv i).2 (eqv j).1 (eqv j).2 (fun h => hij (eqv.injective (Subtype.ext h)))
    · intro i; exact hPdisj (eqv i).1 (eqv i).2
    · intro a ha
      rcases hcov a ha with hP | haF
      · exact Or.inl hP
      · exact Or.inr ⟨eqv.symm ⟨a, haF⟩, congrArg Subtype.val (eqv.apply_symm_apply ⟨a, haF⟩)⟩
    · exact hcond
  -- Helper: check if all sets in ℱ are pairwise disjoint
  have hdisj_all : ∀ ℱ : Finset (Finset ℕ),
      (∀ e1 ∈ ℱ, ∀ e2 ∈ ℱ, e1 ≠ e2 → Disjoint e1 e2) ↔
      ¬ ∃ e1 ∈ ℱ, ∃ e2 ∈ ℱ, e1 ≠ e2 ∧ (e1 ∩ e2).Nonempty := by
    intro ℱ
    constructor
    · rintro h ⟨e1, h1, e2, h2, hne, x, hx⟩
      rw [Finset.mem_inter] at hx
      exact Finset.disjoint_left.mp (h e1 h1 e2 h2 hne) hx.1 hx.2
    · intro h e1 h1 e2 h2 hne
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact h ⟨e1, h1, e2, h2, hne, x, Finset.mem_inter.mpr ⟨hx1, hx2⟩⟩
  -- Case 0: 𝒜.card = 3 -> all 3 sets pairwise disjoint!
  by_cases hA3 : 𝒜.card = 3
  · have hFdisj : ∀ e1 ∈ 𝒜, ∀ e2 ∈ 𝒜, e1 ≠ e2 → Disjoint e1 e2 := by
      intro e1 h1 e2 h2 hne
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have hcard_in : 2 ≤ (𝒜.filter (x ∈ ·)).card := by
        have hsub : ({e1, e2} : Finset (Finset ℕ)) ⊆ 𝒜.filter (x ∈ ·) := by
          intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨h1, hx1⟩
          · exact Finset.mem_filter.mpr ⟨h2, hx2⟩
        have := Finset.card_le_card hsub
        rw [Finset.card_pair hne] at this; exact this
      have hsplit := Finset.card_filter_add_card_filter_not (s := 𝒜) (fun e => x ∈ e)
      have hnot2 := hnot_deg_A x
      omega
    exact hdisj_sub ∅ 𝒜 Finset.Subset.rfl (fun _ _ => Finset.disjoint_empty_left _) hFdisj
      (fun _ ha => Or.inr ha) (Or.inl ⟨rfl, by omega, by omega⟩)
  have hA4 : 4 ≤ 𝒜.card := by omega
  -- Case 1: ∃ x hitting all but 2 sets of 𝒜 (i.e. (𝒜.filter (x ∉ ·)).card = 2)
  by_cases hex2 : ∃ x : ℕ, (𝒜.filter (x ∉ ·)).card = 2
  · obtain ⟨x, hx2⟩ := hex2
    let ℱ := 𝒜.filter (x ∉ ·)
    have hFdisj : ∀ e1 ∈ ℱ, ∀ e2 ∈ ℱ, e1 ≠ e2 → Disjoint e1 e2 := by
      intro e1 h1 e2 h2 hne
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      obtain ⟨e, he, hxe, hye⟩ := htauA x y
      have hm : e ∈ ℱ := Finset.mem_filter.mpr ⟨he, hxe⟩
      have he12 : ℱ = {e1, e2} := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
          rcases hs with rfl | rfl <;> assumption
        · rw [Finset.card_pair hne, hx2]
      rw [he12] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl
      · exact hye hy1
      · exact hye hy2
    have hB9le : ℬ.card ≤ 9 := by omega
    obtain ⟨f₀, hf₀, hxnot, _⟩ := htauB x x
    exact hdisj_sub {x} ℱ (Finset.filter_subset _ _)
      (fun e he => Finset.disjoint_singleton_left.mpr (Finset.mem_filter.mp he).2)
      hFdisj
      (fun a ha => by
        by_cases hxa : x ∈ a
        · exact Or.inl ⟨x, Finset.mem_inter.mpr ⟨hxa, by simp⟩⟩
        · exact Or.inr (Finset.mem_filter.mpr ⟨ha, hxa⟩))
      (Or.inr (Or.inr ⟨x, rfl, hx2, hB9le, f₀, hf₀, hxnot⟩))
  push Not at hex2
  have hdeg_le : ∀ x : ℕ, (𝒜.filter (x ∈ ·)).card ≤ 𝒜.card - 3 := by
    intro x
    have hsplit := Finset.card_filter_add_card_filter_not (s := 𝒜) (fun e => x ∈ e)
    have h1 := hnot_deg_A x
    have h2 := hex2 x
    omega
  -- Case 2: 𝒜.card = 4 -> every element has degree ≤ 1, all 4 sets pairwise disjoint!
  by_cases hA4eq : 𝒜.card = 4
  · have hFdisj : ∀ e1 ∈ 𝒜, ∀ e2 ∈ 𝒜, e1 ≠ e2 → Disjoint e1 e2 := by
      intro e1 h1 e2 h2 hne
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have hsub : ({e1, e2} : Finset (Finset ℕ)) ⊆ 𝒜.filter (x ∈ ·) := by
        intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨h1, hx1⟩
        · exact Finset.mem_filter.mpr ⟨h2, hx2⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_pair hne] at this
      have := hdeg_le x
      omega
    exact hdisj_sub ∅ 𝒜 Finset.Subset.rfl (fun _ _ => Finset.disjoint_empty_left _) hFdisj
      (fun _ ha => Or.inr ha) (Or.inl ⟨rfl, by omega, by omega⟩)
  -- Now 𝒜.card ∈ {5, 6}!
  -- Case 3: 𝒜.card = 6 and ∃ x with degree 3
  by_cases h6deg3 : 𝒜.card = 6 ∧ ∃ x : ℕ, (𝒜.filter (x ∈ ·)).card = 3
  · obtain ⟨hA6eq, x, hx3⟩ := h6deg3
    have hB7 : ℬ.card ≤ 7 := by omega
    let ℱ := 𝒜.filter (x ∉ ·)
    have hFcard : ℱ.card = 3 := by
      have hsplit := Finset.card_filter_add_card_filter_not (s := 𝒜) (fun e => x ∈ e)
      dsimp only [ℱ]
      omega
    by_cases hFdisj : ∀ e1 ∈ ℱ, ∀ e2 ∈ ℱ, e1 ≠ e2 → Disjoint e1 e2
    · exact hdisj_sub {x} ℱ (Finset.filter_subset _ _)
        (fun e he => Finset.disjoint_singleton_left.mpr (Finset.mem_filter.mp he).2)
        hFdisj
        (fun a ha => by
          by_cases hxa : x ∈ a
          · exact Or.inl ⟨x, Finset.mem_inter.mpr ⟨hxa, by simp⟩⟩
          · exact Or.inr (Finset.mem_filter.mpr ⟨ha, hxa⟩))
        (Or.inr (Or.inl ⟨Finset.card_singleton x, by omega, by omega⟩))
    · rw [hdisj_all] at hFdisj
      push Not at hFdisj
      obtain ⟨e1, h1F, e2, h2F, h12, y, hy12⟩ := hFdisj
      rw [Finset.mem_inter] at hy12
      have hFrem : ((ℱ.erase e1).erase e2).card = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h12.symm, h2F⟩),
          Finset.card_erase_of_mem h1F, hFcard]
      obtain ⟨e3, he3eq⟩ := Finset.card_eq_one.mp hFrem
      have h3F' : e3 ∈ (ℱ.erase e1).erase e2 := by rw [he3eq]; simp
      have h3F : e3 ∈ ℱ := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h3F')
      have hFeq : ℱ = {e1, e2, e3} := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
          rcases hs with rfl | rfl | rfl <;> assumption
        · have h31 : e3 ≠ e1 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase h3F')).1
          have h32 : e3 ≠ e2 := (Finset.mem_erase.mp h3F').1
          rw [Finset.card_insert_of_notMem, Finset.card_pair h32.symm, hFcard]
          simp [h12, h31.symm]
      have hx1 : x ∉ e1 := (Finset.mem_filter.mp h1F).2
      have hx2 : x ∉ e2 := (Finset.mem_filter.mp h2F).2
      have hx3' : x ∉ e3 := (Finset.mem_filter.mp h3F).2
      have hxy : x ≠ y := fun h => hx1 (h ▸ hy12.1)
      have hy3 : y ∉ e3 := by
        intro hy3'
        obtain ⟨e, heA, hxe, hye⟩ := htauA x y
        have hm : e ∈ ℱ := Finset.mem_filter.mpr ⟨heA, hxe⟩
        rw [hFeq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl
        · exact hye hy12.1
        · exact hye hy12.2
        · exact hye hy3'
      -- Check if some {x, y, z} (z ∈ e3) is not in ℬ!
      by_cases hexz : ∃ z ∈ e3, ({x, y, z} : Finset ℕ) ∉ ℬ
      · obtain ⟨z, hz3, hznot⟩ := hexz
        have hxz : x ≠ z := fun h => hx3' (h ▸ hz3)
        have hyz : y ≠ z := fun h => hy3 (h ▸ hz3)
        refine ⟨{x, y, z}, ?_, ?_⟩
        · intro a ha
          by_cases hxa : x ∈ a
          · exact ⟨x, Finset.mem_inter.mpr ⟨hxa, by simp⟩⟩
          · have hm : a ∈ ℱ := Finset.mem_filter.mpr ⟨ha, hxa⟩
            rw [hFeq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl | rfl
            · exact ⟨y, Finset.mem_inter.mpr ⟨hy12.1, by simp⟩⟩
            · exact ⟨y, Finset.mem_inter.mpr ⟨hy12.2, by simp⟩⟩
            · exact ⟨z, Finset.mem_inter.mpr ⟨hz3, by simp⟩⟩
        · intro f hf hsub
          have hcard3 : ({x, y, z} : Finset ℕ).card = 3 := by
            simp [Finset.card_insert_of_notMem, hxy, hxz, hyz]
          have hfeq : f = {x, y, z} := Finset.eq_of_subset_of_card_le hsub (by rw [hB f hf, hcard3])
          exact hznot (hfeq ▸ hf)
      · push Not at hexz
        let rem3 : Finset (Finset ℕ) := e3.image (fun z => {x, y, z})
        have hrem3_sub : rem3 ⊆ ℬ := by
          intro s hs; obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hs; exact hexz z hz
        have hrem3_card : rem3.card = 3 := by
          rw [Finset.card_image_of_injOn, hA e3 (Finset.mem_filter.mp h3F).1]
          intro z1 hz1 z2 hz2 heq
          dsimp only at heq
          have hm : z1 ∈ ({x, y, z2} : Finset ℕ) := by rw [← heq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl
          · exact False.elim (hx3' hz1)
          · exact False.elim (hy3 hz1)
          · rfl
        let ℬ' := ℬ \ rem3
        have hB'card : ℬ'.card ≤ 4 := by
          rw [Finset.card_sdiff_of_subset hrem3_sub]; omega
        let ℬp := ℬ'.filter (fun f => x ∈ f ∧ y ∉ f)
        let ℬ0 := ℬ'.filter (fun f => x ∉ f ∧ y ∉ f)
        have hdisj_p0 : Disjoint ℬp ℬ0 := by
          rw [Finset.disjoint_left]; intro f h1 h2
          exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
        have hnox_sub : ℬ.filter (x ∉ ·) ⊆ ℬ' := by
          intro f hf
          rw [Finset.mem_filter] at hf
          refine Finset.mem_sdiff.mpr ⟨hf.1, fun hm => ?_⟩
          obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hm
          exact hf.2 (by simp)
        have hdisj_px : Disjoint ℬp (ℬ.filter (x ∉ ·)) := by
          rw [Finset.disjoint_left]; intro f h1 h2
          exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2.1
        have hBp_le2 : ℬp.card ≤ 2 := by
          have hu : (ℬp ∪ ℬ.filter (x ∉ ·)).card ≤ ℬ'.card :=
            Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) hnox_sub)
          rw [Finset.card_union_of_disjoint hdisj_px] at hu
          have h2 := hnot_deg_B x
          omega
        have hsum_le5 : ℬp.card + ℬ0.card ≤ 5 := by
          have hu : (ℬp ∪ ℬ0).card ≤ ℬ'.card :=
            Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
          rw [Finset.card_union_of_disjoint hdisj_p0] at hu; omega
        have hno_tau2 : ∀ c : ℕ, ¬ (c ∈ e1 ∧ c ∈ e2 ∧ c ∈ e3) := by
          intro c ⟨h1, h2, h3⟩
          obtain ⟨e, heA, hxe, hce⟩ := htauA x c
          have hm : e ∈ ℱ := Finset.mem_filter.mpr ⟨heA, hxe⟩
          rw [hFeq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl <;> exact hce (by assumption)
        obtain ⟨S, hxS, hyS, h1S, h2S, h3S, havoid⟩ :=
          exists_avoid_q_of_pivot_pair hxy
            (hA e1 (Finset.mem_filter.mp h1F).1) (hA e2 (Finset.mem_filter.mp h2F).1)
            (hA e3 (Finset.mem_filter.mp h3F).1) hx1 hx2 hx3' hy12.1 hy12.2 hy3
            (fun f hf => hB f (by
              rw [Finset.mem_union] at hf
              rcases hf with h | h <;> exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1))
            (fun f hf => (Finset.mem_filter.mp hf).2)
            (fun f hf => (Finset.mem_filter.mp hf).2)
            hBp_le2 hsum_le5 hno_tau2
        refine ⟨S, ?_, ?_⟩
        · intro a ha
          by_cases hxa : x ∈ a
          · exact ⟨x, Finset.mem_inter.mpr ⟨hxa, hxS⟩⟩
          · have hm : a ∈ ℱ := Finset.mem_filter.mpr ⟨ha, hxa⟩
            rw [hFeq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl | rfl <;> assumption
        · intro f hf hsub
          by_cases hyf : y ∈ f
          · exact hyS (hsub hyf)
          · have hfB' : f ∈ ℬ' := by
              refine Finset.mem_sdiff.mpr ⟨hf, fun hm => ?_⟩
              obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hm
              exact hyf (by simp)
            by_cases hxf : x ∈ f
            · exact havoid f (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hfB', hxf, hyf⟩)) hsub
            · exact havoid f (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hfB', hxf, hyf⟩)) hsub
  -- Case 4: Now ∀ x, (𝒜.filter (x ∈ ·)).card ≤ 2 (and 𝒜.card ∈ {5, 6})!
  have hdeg2 : ∀ x : ℕ, (𝒜.filter (x ∈ ·)).card ≤ 2 := by
    intro x
    have h1 := hdeg_le x
    by_cases hA6eq : 𝒜.card = 6
    · have hne3 : (𝒜.filter (x ∈ ·)).card ≠ 3 := fun h => h6deg3 ⟨hA6eq, x, h⟩
      omega
    · omega
  -- Helper: if x ∈ e1 ∩ e2 (distinct e1, e2 ∈ 𝒜), then x ∉ e for any other e ∈ 𝒜
  have hdeg2_excl : ∀ {e1 e2 e : Finset ℕ} {x : ℕ},
      e1 ∈ 𝒜 → e2 ∈ 𝒜 → e ∈ 𝒜 → e1 ≠ e2 → e ≠ e1 → e ≠ e2 → x ∈ e1 → x ∈ e2 → x ∉ e := by
    intro e1 e2 e x h1 h2 h3 h12 h31 h32 hx1 hx2 hx3
    have hsub : ({e1, e2, e} : Finset (Finset ℕ)) ⊆ 𝒜.filter (x ∈ ·) := by
      intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨h1, hx1⟩
      · exact Finset.mem_filter.mpr ⟨h2, hx2⟩
      · exact Finset.mem_filter.mpr ⟨h3, hx3⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem, Finset.card_pair h32.symm] at hc
    · have := hdeg2 x; omega
    · simp [h12, h31.symm]
  -- If ALL sets in 𝒜 are pairwise disjoint, done!
  by_cases hall_disj : ∀ e1 ∈ 𝒜, ∀ e2 ∈ 𝒜, e1 ≠ e2 → Disjoint e1 e2
  · exact hdisj_sub ∅ 𝒜 Finset.Subset.rfl (fun _ _ => Finset.disjoint_empty_left _) hall_disj
      (fun _ ha => Or.inr ha) (Or.inl ⟨rfl, by omega, by omega⟩)
  rw [hdisj_all] at hall_disj
  push Not at hall_disj
  obtain ⟨e1, h1A, e2, h2A, h12, x, hx12⟩ := hall_disj
  rw [Finset.mem_inter] at hx12
  let 𝒜1 := (𝒜.erase e1).erase e2
  have hA1_card : 𝒜1.card = 𝒜.card - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h12.symm, h2A⟩), Finset.card_erase_of_mem h1A]
    omega
  have hA1_nox : ∀ e ∈ 𝒜1, x ∉ e := fun e he => by
    have hne2 : e ≠ e2 := (Finset.mem_erase.mp he).1
    have hm1 := (Finset.mem_erase.mp he).2
    have hne1 : e ≠ e1 := (Finset.mem_erase.mp hm1).1
    have hA' : e ∈ 𝒜 := (Finset.mem_erase.mp hm1).2
    exact hdeg2_excl h1A h2A hA' h12 hne1 hne2 hx12.1 hx12.2
  -- If 𝒜1 is pairwise disjoint, P = {x} finishes both 𝒜.card = 5 (ℬ ≤ 8) and 𝒜.card = 6 (ℬ ≤ 7)!
  by_cases hA1_disj : ∀ a1 ∈ 𝒜1, ∀ a2 ∈ 𝒜1, a1 ≠ a2 → Disjoint a1 a2
  · exact hdisj_sub {x} 𝒜1 (fun e he => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he))
      (fun e he => Finset.disjoint_singleton_left.mpr (hA1_nox e he))
      hA1_disj
      (fun a ha => by
        by_cases h1 : a = e1
        · subst h1; exact Or.inl ⟨x, Finset.mem_inter.mpr ⟨hx12.1, by simp⟩⟩
        · by_cases h2 : a = e2
          · subst h2; exact Or.inl ⟨x, Finset.mem_inter.mpr ⟨hx12.2, by simp⟩⟩
          · exact Or.inr (Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, ha⟩⟩))
      (Or.inr (Or.inl ⟨Finset.card_singleton x, by omega, by omega⟩))
  -- Otherwise peel a 2nd intersecting pair e3, e4 ∈ 𝒜1 sharing y!
  rw [hdisj_all] at hA1_disj
  push Not at hA1_disj
  obtain ⟨e3, h3A1, e4, h4A1, h34, y, hy34⟩ := hA1_disj
  rw [Finset.mem_inter] at hy34
  have h3A : e3 ∈ 𝒜 := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h3A1)
  have h4A : e4 ∈ 𝒜 := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h4A1)
  have h31 : e3 ≠ e1 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase h3A1)).1
  have h32 : e3 ≠ e2 := (Finset.mem_erase.mp h3A1).1
  have h41 : e4 ≠ e1 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase h4A1)).1
  have h42 : e4 ≠ e2 := (Finset.mem_erase.mp h4A1).1
  let 𝒜2 := (𝒜1.erase e3).erase e4
  have hA2_card : 𝒜2.card = 𝒜.card - 4 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h34.symm, h4A1⟩), Finset.card_erase_of_mem h3A1]
    omega
  have hA2_noy : ∀ e ∈ 𝒜2, y ∉ e := fun e he => by
    have hne4 : e ≠ e4 := (Finset.mem_erase.mp he).1
    have hne3 : e ≠ e3 := (Finset.mem_erase.mp (Finset.mem_erase.mp he).2).1
    have hA' : e ∈ 𝒜 := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he)))
    exact hdeg2_excl h3A h4A hA' h34 hne3 hne4 hy34.1 hy34.2
  have hxy : x ≠ y := fun h => hA1_nox e3 h3A1 (h ▸ hy34.1)
  -- Split between 𝒜.card = 5 (𝒜2 has 1 set e5) and 𝒜.card = 6 (𝒜2 has 2 sets e5, e6)!
  by_cases hA5 : 𝒜.card = 5
  · have hB8 : ℬ.card ≤ 8 := by omega
    have hA2_1 : 𝒜2.card = 1 := by omega
    obtain ⟨e5, he5eq⟩ := Finset.card_eq_one.mp hA2_1
    have h5A2 : e5 ∈ 𝒜2 := he5eq ▸ Finset.mem_singleton_self e5
    have h5A1 : e5 ∈ 𝒜1 := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h5A2)
    have h5A : e5 ∈ 𝒜 := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h5A1)
    have hx5 : x ∉ e5 := hA1_nox e5 h5A1
    have hy5 : y ∉ e5 := hA2_noy e5 h5A2
    have hAeq5 : 𝒜 = {e1, e2, e3, e4, e5} := by
      ext e
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro he
        by_cases h1 : e = e1; · exact Or.inl h1
        by_cases h2 : e = e2; · exact Or.inr (Or.inl h2)
        by_cases h3 : e = e3; · exact Or.inr (Or.inr (Or.inl h3))
        by_cases h4 : e = e4; · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
        have hm : e ∈ 𝒜2 := Finset.mem_erase.mpr ⟨h4, Finset.mem_erase.mpr ⟨h3,
          Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, he⟩⟩⟩⟩
        rw [he5eq, Finset.mem_singleton] at hm
        exact Or.inr (Or.inr (Or.inr (Or.inr hm)))
      · rintro (rfl | rfl | rfl | rfl | rfl) <;> assumption
    -- Check if some {x, y, z} (z ∈ e5) is not in ℬ!
    by_cases hexz : ∃ z ∈ e5, ({x, y, z} : Finset ℕ) ∉ ℬ
    · obtain ⟨z, hz5, hznot⟩ := hexz
      have hxz : x ≠ z := fun h => hx5 (h ▸ hz5)
      have hyz : y ≠ z := fun h => hy5 (h ▸ hz5)
      refine ⟨{x, y, z}, ?_, ?_⟩
      · intro a ha
        rw [hAeq5] at ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl
        · exact ⟨x, Finset.mem_inter.mpr ⟨hx12.1, by simp⟩⟩
        · exact ⟨x, Finset.mem_inter.mpr ⟨hx12.2, by simp⟩⟩
        · exact ⟨y, Finset.mem_inter.mpr ⟨hy34.1, by simp⟩⟩
        · exact ⟨y, Finset.mem_inter.mpr ⟨hy34.2, by simp⟩⟩
        · exact ⟨z, Finset.mem_inter.mpr ⟨hz5, by simp⟩⟩
      · intro f hf hsub
        have hcard3 : ({x, y, z} : Finset ℕ).card = 3 := by
          simp [Finset.card_insert_of_notMem, hxy, hxz, hyz]
        have hfeq : f = {x, y, z} := Finset.eq_of_subset_of_card_le hsub (by rw [hB f hf, hcard3])
        exact hznot (hfeq ▸ hf)
    · push Not at hexz
      let rem3 : Finset (Finset ℕ) := e5.image (fun z => {x, y, z})
      have hrem3_sub : rem3 ⊆ ℬ := by
        intro s hs; obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hs; exact hexz z hz
      have hrem3_card : rem3.card = 3 := by
        rw [Finset.card_image_of_injOn, hA e5 h5A]
        intro z1 hz1 z2 hz2 heq
        dsimp only at heq
        have hm : z1 ∈ ({x, y, z2} : Finset ℕ) := by rw [← heq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl
        · exact False.elim (hx5 hz1)
        · exact False.elim (hy5 hz1)
        · rfl
      let ℬ' := ℬ \ rem3
      have hB'card : ℬ'.card ≤ 5 := by rw [Finset.card_sdiff_of_subset hrem3_sub]; omega
      let ℬx := ℬ'.filter (fun f => x ∈ f ∧ y ∉ f)
      let ℬy := ℬ'.filter (fun f => y ∈ f ∧ x ∉ f)
      let ℬ0 := ℬ'.filter (fun f => x ∉ f ∧ y ∉ f)
      have hdisj_xy : Disjoint ℬx ℬy := by
        rw [Finset.disjoint_left]; intro f h1 h2
        exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.1
      have hsum_xy : ℬx.card + ℬy.card ≤ 5 := by
        have h : (ℬx ∪ ℬy).card ≤ ℬ'.card :=
          Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        rw [Finset.card_union_of_disjoint hdisj_xy] at h; omega
      have h51 : e5 ≠ e1 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase h5A1)).1
      have h52 : e5 ≠ e2 := (Finset.mem_erase.mp h5A1).1
      have h53 : e5 ≠ e3 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase h5A2)).1
      have h54 : e5 ≠ e4 := (Finset.mem_erase.mp h5A2).1
      by_cases hBy2 : ℬy.card ≤ 2
      · -- Pivot p = y, avoided q = x, E1 = e1, E2 = e2, E3 = e5
        have hdisj_y0 : Disjoint ℬy ℬ0 := by
          rw [Finset.disjoint_left]; intro f h1 h2
          exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.1
        have hsum_y0 : ℬy.card + ℬ0.card ≤ 5 := by
          have h : (ℬy ∪ ℬ0).card ≤ ℬ'.card :=
            Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
          rw [Finset.card_union_of_disjoint hdisj_y0] at h; omega
        obtain ⟨S, hyS, hxS, h1S, h2S, h5S, havoid⟩ :=
          exists_avoid_q_of_pivot_pair hxy.symm (hA e1 h1A) (hA e2 h2A) (hA e5 h5A)
            (hdeg2_excl h3A h4A h1A h34 h31.symm h41.symm hy34.1 hy34.2)
            (hdeg2_excl h3A h4A h2A h34 h32.symm h42.symm hy34.1 hy34.2)
            hy5 hx12.1 hx12.2 hx5
            (fun f hf => hB f (by
              rw [Finset.mem_union] at hf
              rcases hf with h | h <;> exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1))
            (fun f hf => (Finset.mem_filter.mp hf).2)
            (fun f hf => ⟨(Finset.mem_filter.mp hf).2.2, (Finset.mem_filter.mp hf).2.1⟩)
            hBy2 hsum_y0
            (fun c ⟨hc1, hc2, hc5⟩ => hdeg2_excl h1A h2A h5A h12 h51 h52 hc1 hc2 hc5)
        refine ⟨S, ?_, ?_⟩
        · intro a ha
          rw [hAeq5] at ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl | rfl | rfl | rfl
          · exact h1S
          · exact h2S
          · exact ⟨y, Finset.mem_inter.mpr ⟨hy34.1, hyS⟩⟩
          · exact ⟨y, Finset.mem_inter.mpr ⟨hy34.2, hyS⟩⟩
          · exact h5S
        · intro f hf hsub
          by_cases hxf : x ∈ f
          · exact hxS (hsub hxf)
          · have hfB' : f ∈ ℬ' := by
              refine Finset.mem_sdiff.mpr ⟨hf, fun hm => ?_⟩
              obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hm
              exact hxf (by simp)
            by_cases hyf : y ∈ f
            · exact havoid f (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hfB', hyf, hxf⟩)) hsub
            · exact havoid f (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hfB', hxf, hyf⟩)) hsub
      · -- Symmetrically ℬx.card ≤ 2: pivot p = x, avoided q = y, E1 = e3, E2 = e4, E3 = e5
        have hBx2 : ℬx.card ≤ 2 := by omega
        have hdisj_x0 : Disjoint ℬx ℬ0 := by
          rw [Finset.disjoint_left]; intro f h1 h2
          exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
        have hsum_x0 : ℬx.card + ℬ0.card ≤ 5 := by
          have h : (ℬx ∪ ℬ0).card ≤ ℬ'.card :=
            Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
          rw [Finset.card_union_of_disjoint hdisj_x0] at h; omega
        obtain ⟨S, hxS, hyS, h3S, h4S, h5S, havoid⟩ :=
          exists_avoid_q_of_pivot_pair hxy (hA e3 h3A) (hA e4 h4A) (hA e5 h5A)
            (hA1_nox e3 h3A1) (hA1_nox e4 h4A1) hx5 hy34.1 hy34.2 hy5
            (fun f hf => hB f (by
              rw [Finset.mem_union] at hf
              rcases hf with h | h <;> exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1))
            (fun f hf => (Finset.mem_filter.mp hf).2)
            (fun f hf => (Finset.mem_filter.mp hf).2)
            hBx2 hsum_x0
            (fun c ⟨hc3, hc4, hc5⟩ => hdeg2_excl h3A h4A h5A h34 h53 h54 hc3 hc4 hc5)
        refine ⟨S, ?_, ?_⟩
        · intro a ha
          rw [hAeq5] at ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl | rfl | rfl | rfl
          · exact ⟨x, Finset.mem_inter.mpr ⟨hx12.1, hxS⟩⟩
          · exact ⟨x, Finset.mem_inter.mpr ⟨hx12.2, hxS⟩⟩
          · exact h3S
          · exact h4S
          · exact h5S
        · intro f hf hsub
          by_cases hyf : y ∈ f
          · exact hyS (hsub hyf)
          · have hfB' : f ∈ ℬ' := by
              refine Finset.mem_sdiff.mpr ⟨hf, fun hm => ?_⟩
              obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hm
              exact hyf (by simp)
            by_cases hxf : x ∈ f
            · exact havoid f (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hfB', hxf, hyf⟩)) hsub
            · exact havoid f (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hfB', hxf, hyf⟩)) hsub
  -- Case 5: 𝒜.card = 6, ℬ.card ≤ 7, ∀ x, deg x ≤ 2, 𝒜2 has 2 sets {e5, e6}!
  have hA6eq : 𝒜.card = 6 := by omega
  have hB7 : ℬ.card ≤ 7 := by omega
  have hA2_2 : 𝒜2.card = 2 := by omega
  obtain ⟨e5, e6, h56, hA2eq⟩ := Finset.card_eq_two.mp hA2_2
  have h5A2 : e5 ∈ 𝒜2 := by rw [hA2eq]; simp
  have h6A2 : e6 ∈ 𝒜2 := by rw [hA2eq]; simp
  have h5A1 : e5 ∈ 𝒜1 := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h5A2)
  have h6A1 : e6 ∈ 𝒜1 := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h6A2)
  have h5A : e5 ∈ 𝒜 := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h5A1)
  have h6A : e6 ∈ 𝒜 := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h6A1)
  have h51 : e5 ≠ e1 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase h5A1)).1
  have h52 : e5 ≠ e2 := (Finset.mem_erase.mp h5A1).1
  have h53 : e5 ≠ e3 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase h5A2)).1
  have h54 : e5 ≠ e4 := (Finset.mem_erase.mp h5A2).1
  have h61 : e6 ≠ e1 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase h6A1)).1
  have h62 : e6 ≠ e2 := (Finset.mem_erase.mp h6A1).1
  have h63 : e6 ≠ e3 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase h6A2)).1
  have h64 : e6 ≠ e4 := (Finset.mem_erase.mp h6A2).1
  have hAeq6 : 𝒜 = {e1, e2, e3, e4, e5, e6} := by
    ext e
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro he
      by_cases h1 : e = e1; · exact Or.inl h1
      by_cases h2 : e = e2; · exact Or.inr (Or.inl h2)
      by_cases h3 : e = e3; · exact Or.inr (Or.inr (Or.inl h3))
      by_cases h4 : e = e4; · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
      have hm : e ∈ 𝒜2 := Finset.mem_erase.mpr ⟨h4, Finset.mem_erase.mpr ⟨h3,
        Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, he⟩⟩⟩⟩
      rw [hA2eq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> assumption
  obtain ⟨p1, hWF1, hHit1, hpiv1, hel1⟩ := mkPairGroup_of_inter (hA e1 h1A) (hA e2 h2A) h12 ⟨x, Finset.mem_inter.mpr hx12⟩
  obtain ⟨p2, hWF2, hHit2, hpiv2, hel2⟩ := mkPairGroup_of_inter (hA e3 h3A) (hA e4 h4A) h34 ⟨y, Finset.mem_inter.mpr hy34⟩
  have hpiv12 : ∀ z, p1.isPivot z → ¬ p2.hasElem z := fun z hz h2 => by
    have ⟨hz1, hz2⟩ := hpiv1 z hz
    rcases hel2 z h2 with hz3 | hz4
    · exact hdeg2_excl h1A h2A h3A h12 h31 h32 hz1 hz2 hz3
    · exact hdeg2_excl h1A h2A h4A h12 h41 h42 hz1 hz2 hz4
  have hpiv21 : ∀ z, p2.isPivot z → ¬ p1.hasElem z := fun z hz h1 => by
    have ⟨hz3, hz4⟩ := hpiv2 z hz
    rcases hel1 z h1 with hz1 | hz2
    · exact hdeg2_excl h3A h4A h1A h34 h31.symm h41.symm hz3 hz4 hz1
    · exact hdeg2_excl h3A h4A h2A h34 h32.symm h42.symm hz3 hz4 hz2
  -- Helper: any element z ∈ e_a (a ∈ {5, 6}) cannot be in both p1 and p2 (and is pivot of neither)!
  have hdeg_of_56 : ∀ z, z ∈ e5 ∨ z ∈ e6 →
      ¬ p1.isPivot z ∧ ¬ p2.isPivot z ∧ (¬ p1.hasElem z ∨ ¬ p2.hasElem z) := by
    intro z hz
    refine ⟨?_, ?_, ?_⟩
    · intro hp; have ⟨hz1, hz2⟩ := hpiv1 z hp
      rcases hz with hz5 | hz6
      · exact hdeg2_excl h1A h2A h5A h12 h51 h52 hz1 hz2 hz5
      · exact hdeg2_excl h1A h2A h6A h12 h61 h62 hz1 hz2 hz6
    · intro hp; have ⟨hz3, hz4⟩ := hpiv2 z hp
      rcases hz with hz5 | hz6
      · exact hdeg2_excl h3A h4A h5A h34 h53 h54 hz3 hz4 hz5
      · exact hdeg2_excl h3A h4A h6A h34 h63 h64 hz3 hz4 hz6
    · by_contra hboth
      push Not at hboth
      rcases hel1 z hboth.1 with hz1 | hz2 <;> rcases hel2 z hboth.2 with hz3 | hz4 <;>
        rcases hz with hz5 | hz6
      · exact hdeg2_excl h1A h3A h5A h31.symm h51 h53 hz1 hz3 hz5
      · exact hdeg2_excl h1A h3A h6A h31.symm h61 h63 hz1 hz3 hz6
      · exact hdeg2_excl h1A h4A h5A h41.symm h51 h54 hz1 hz4 hz5
      · exact hdeg2_excl h1A h4A h6A h41.symm h61 h64 hz1 hz4 hz6
      · exact hdeg2_excl h2A h3A h5A h32.symm h52 h53 hz2 hz3 hz5
      · exact hdeg2_excl h2A h3A h6A h32.symm h62 h63 hz2 hz3 hz6
      · exact hdeg2_excl h2A h4A h5A h42.symm h52 h54 hz2 hz4 hz5
      · exact hdeg2_excl h2A h4A h6A h42.symm h62 h64 hz2 hz4 hz6
  let Lℬ : List (Finset ℕ) := ℬ.toList
  have hLℬ_len : Lℬ.length = ℬ.card := Finset.length_toList ℬ
  have hLℬ_mem : ∀ f, f ∈ Lℬ ↔ f ∈ ℬ := fun f => Finset.mem_toList
  by_cases h56_inter : (e5 ∩ e6).Nonempty
  · -- Subcase 5a: ν = 3 -> prob3 p1 p2 p3 ≤ 9/64, 7 * 9/64 = 63/64 < 1!
    obtain ⟨p3, hWF3, hHit3, hpiv3, hel3⟩ := mkPairGroup_of_inter (hA e5 h5A) (hA e6 h6A) h56 h56_inter
    have hpiv13 : ∀ z, p1.isPivot z → ¬ p3.hasElem z := fun z hz h3 =>
      (hdeg_of_56 z (hel3 z h3)).1 hz
    have hpiv23 : ∀ z, p2.isPivot z → ¬ p3.hasElem z := fun z hz h3 =>
      (hdeg_of_56 z (hel3 z h3)).2.1 hz
    have hpiv31 : ∀ z, p3.isPivot z → ¬ p1.hasElem z := fun z hz h1 => by
      have ⟨hz5, hz6⟩ := hpiv3 z hz
      rcases hel1 z h1 with hz1 | hz2
      · exact hdeg2_excl h5A h6A h1A h56 h51.symm h61.symm hz5 hz6 hz1
      · exact hdeg2_excl h5A h6A h2A h56 h52.symm h62.symm hz5 hz6 hz2
    have hpiv32 : ∀ z, p3.isPivot z → ¬ p2.hasElem z := fun z hz h2 => by
      have ⟨hz5, hz6⟩ := hpiv3 z hz
      rcases hel2 z h2 with hz3 | hz4
      · exact hdeg2_excl h5A h6A h3A h56 h53.symm h63.symm hz5 hz6 hz3
      · exact hdeg2_excl h5A h6A h4A h56 h54.symm h64.symm hz5 hz6 hz4
    have hdeg1_23 : ∀ z, p1.hasElem z → ¬ p2.hasElem z ∨ ¬ p3.hasElem z := fun z h1 => by
      by_contra hboth; push Not at hboth
      exact (hdeg_of_56 z (hel3 z hboth.2)).2.2.elim (fun h => h h1) (fun h => h hboth.1)
    have hsum_lt : (Lℬ.map (prob3 p1 p2 p3)).sum < 1 := by
      have h1 := list_map_sum_le_mul Lℬ (prob3 p1 p2 p3) (9 / 64) (fun f hf => by
        obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_finset_eq_three (hB f ((hLℬ_mem f).mp hf))
        exact prob3_triple_le hWF1 hWF2 hWF3 hpiv12 hpiv13 hpiv21 hpiv23 hpiv31 hpiv32 hdeg1_23 hab hac hbc)
      have hlen : (Lℬ.length : ℚ) ≤ 7 := by exact_mod_cast (hLℬ_len.le.trans hB7)
      linarith
    obtain ⟨O1, hO1, hlt1⟩ := exists_of_evalPair_sum_lt p1 (prob2 p2 p3) Lℬ hsum_lt
    obtain ⟨O2, hO2, hlt2⟩ := exists_of_evalPair_sum_lt p2 (prob1 p3) _ hlt1
    obtain ⟨O3, hO3, hlt3⟩ := exists_of_evalPair_sum_lt p3 evalNil _ hlt2
    have hne_emp := not_mem_empty_of_evalNil_lt _ hlt3
    refine ⟨O1 ∪ O2 ∪ O3, ?_, ?_⟩
    · intro a ha
      have hsub_hit : ∀ {e O : Finset ℕ}, O ⊆ O1 ∪ O2 ∪ O3 → (e ∩ O).Nonempty → (e ∩ (O1 ∪ O2 ∪ O3)).Nonempty :=
        fun hO ⟨z, hz⟩ => ⟨z, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).1, hO (Finset.mem_inter.mp hz).2⟩⟩
      rw [hAeq6] at ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hsub_hit (Finset.subset_union_left.trans Finset.subset_union_left) (hHit1 O1 hO1).1
      · exact hsub_hit (Finset.subset_union_left.trans Finset.subset_union_left) (hHit1 O1 hO1).2
      · exact hsub_hit (Finset.subset_union_right.trans Finset.subset_union_left) (hHit2 O2 hO2).1
      · exact hsub_hit (Finset.subset_union_right.trans Finset.subset_union_left) (hHit2 O2 hO2).2
      · exact hsub_hit Finset.subset_union_right (hHit3 O3 hO3).1
      · exact hsub_hit Finset.subset_union_right (hHit3 O3 hO3).2
    · intro f hf hsub
      apply hne_emp
      have hemp : ((f \ O1) \ O2) \ O3 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro z hz
        simp only [Finset.mem_sdiff] at hz
        have hzU := hsub hz.1.1.1
        simp only [Finset.mem_union] at hzU
        rcases hzU with (h | h) | h
        · exact hz.1.1.2 h
        · exact hz.1.2 h
        · exact hz.2 h
      rw [← hemp]
      exact List.mem_map.mpr ⟨(f \ O1) \ O2, List.mem_map.mpr ⟨f \ O1,
        List.mem_map.mpr ⟨f, (hLℬ_mem f).mpr hf, rfl⟩, rfl⟩, rfl⟩
  · -- Subcase 5b: ν = 2 (e5 and e6 disjoint) -> probS2P2 ≤ 5/36, 7 * 5/36 = 35/36 < 1!
    have hdisj56 : Disjoint e5 e6 :=
      Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp h56_inter)
    obtain ⟨u1, u2, u3, hu12, hu13, hu23, he5eq⟩ := card_finset_eq_three (hA e5 h5A)
    obtain ⟨v1, v2, v3, hv12, hv13, hv23, he6eq⟩ := card_finset_eq_three (hA e6 h6A)
    have hdisj_uv : Disjoint ({u1, u2, u3} : Finset ℕ) {v1, v2, v3} := by
      rw [← he5eq, ← he6eq]; exact hdisj56
    have hdeg_s : ∀ z, z ∈ ({u1, u2, u3} : Finset ℕ) ∨ z ∈ ({v1, v2, v3} : Finset ℕ) →
        ¬ p1.isPivot z ∧ ¬ p2.isPivot z ∧ (¬ p1.hasElem z ∨ ¬ p2.hasElem z) := by
      intro z hz; rw [← he5eq, ← he6eq] at hz; exact hdeg_of_56 z hz
    have hsum_lt : (Lℬ.map (evalSingle u1 u2 u3 (evalSingle v1 v2 v3 (prob2 p1 p2)))).sum < 1 := by
      have h1 := list_map_sum_le_mul Lℬ _ (5 / 36) (fun f hf => by
        obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_finset_eq_three (hB f ((hLℬ_mem f).mp hf))
        exact probS2P2_triple_le hu12 hu13 hu23 hv12 hv13 hv23 hdisj_uv hWF1 hWF2 hpiv12 hpiv21 hdeg_s hab hac hbc)
      have hlen : (Lℬ.length : ℚ) ≤ 7 := by exact_mod_cast (hLℬ_len.le.trans hB7)
      linarith
    obtain ⟨w1, hw1, hlt1⟩ := exists_of_evalSingle_sum_lt u1 u2 u3 _ Lℬ hsum_lt
    obtain ⟨w2, hw2, hlt2⟩ := exists_of_evalSingle_sum_lt v1 v2 v3 _ _ hlt1
    obtain ⟨O1, hO1, hlt3⟩ := exists_of_evalPair_sum_lt p1 (prob1 p2) _ hlt2
    obtain ⟨O2, hO2, hlt4⟩ := exists_of_evalPair_sum_lt p2 evalNil _ hlt3
    have hne_emp := not_mem_empty_of_evalNil_lt _ hlt4
    let S : Finset ℕ := {w1} ∪ {w2} ∪ O1 ∪ O2
    refine ⟨S, ?_, ?_⟩
    · intro a ha
      have hsub_hit : ∀ {e O : Finset ℕ}, O ⊆ S → (e ∩ O).Nonempty → (e ∩ S).Nonempty :=
        fun hO ⟨z, hz⟩ => ⟨z, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).1, hO (Finset.mem_inter.mp hz).2⟩⟩
      rw [hAeq6] at ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hsub_hit (Finset.subset_union_right.trans Finset.subset_union_left) (hHit1 O1 hO1).1
      · exact hsub_hit (Finset.subset_union_right.trans Finset.subset_union_left) (hHit1 O1 hO1).2
      · exact hsub_hit Finset.subset_union_right (hHit2 O2 hO2).1
      · exact hsub_hit Finset.subset_union_right (hHit2 O2 hO2).2
      · exact ⟨w1, Finset.mem_inter.mpr ⟨by rw [he5eq]; exact hw1, by simp [S]⟩⟩
      · exact ⟨w2, Finset.mem_inter.mpr ⟨by rw [he6eq]; exact hw2, by simp [S]⟩⟩
    · intro f hf hsub
      apply hne_emp
      have hemp : (((f \ {w1}) \ {w2}) \ O1) \ O2 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro z hz
        simp only [Finset.mem_sdiff] at hz
        have hzU := hsub hz.1.1.1.1
        simp only [S, Finset.mem_union] at hzU
        rcases hzU with ((h | h) | h) | h
        · exact hz.1.1.1.2 h
        · exact hz.1.1.2 h
        · exact hz.1.2 h
        · exact hz.2 h
      rw [← hemp]
      exact List.mem_map.mpr ⟨((f \ {w1}) \ {w2}) \ O1,
        List.mem_map.mpr ⟨(f \ {w1}) \ {w2},
          List.mem_map.mpr ⟨f \ {w1},
            List.mem_map.mpr ⟨f, (hLℬ_mem f).mpr hf, rfl⟩, rfl⟩, rfl⟩, rfl⟩

private lemma isKChoosable_three_of_bipartite_le_13 {m : ℕ} (hm : m ≤ 13)
    (G : SimpleGraph (Fin m)) (hcol : G.Colorable 2) : G.IsKChoosable 3 := by
  classical
  obtain ⟨col⟩ := hcol
  intro L hL
  let V0 := Finset.univ.filter (fun v : Fin m => col v = 0)
  let V1 := Finset.univ.filter (fun v : Fin m => col v = 1)
  let 𝒜 := V0.image L
  let ℬ := V1.image L
  have h01 : (0 : Fin 2) ≠ 1 := by intro h; have := congrArg Fin.val h; norm_num at this
  have hdisj : Disjoint V0 V1 := by
    rw [Finset.disjoint_left]; intro v h0 h1
    have h0' := (Finset.mem_filter.mp h0).2
    have h1' := (Finset.mem_filter.mp h1).2
    exact h01 (h0'.symm.trans h1')
  have hunion : V0 ∪ V1 = Finset.univ := by
    ext v; simp only [V0, V1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact fin2_cases (col v)
  have hsum : 𝒜.card + ℬ.card ≤ 13 := by
    have h1 : 𝒜.card ≤ V0.card := Finset.card_image_le
    have h2 : ℬ.card ≤ V1.card := Finset.card_image_le
    have h3 : V0.card + V1.card = m := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    omega
  have hA3 : ∀ e ∈ 𝒜, e.card = 3 := by
    intro e he; obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp he; exact hL v
  have hB3 : ∀ f ∈ ℬ, f.card = 3 := by
    intro f hf; obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hf; exact hL v
  obtain ⟨S, hhit, havoid⟩ := goodPair_of_sum_le_13 hA3 hB3 hsum
  have hpick : ∀ v : Fin m, ∃ c ∈ L v, (col v = 0 → c ∈ S) ∧ (col v = 1 → c ∉ S) := by
    intro v
    rcases fin2_cases (col v) with h0 | h1
    · have hvA : L v ∈ 𝒜 := Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, h0⟩, rfl⟩
      obtain ⟨c, hc⟩ := hhit (L v) hvA
      rw [Finset.mem_inter] at hc
      exact ⟨c, hc.1, fun _ => hc.2, fun h => False.elim (h01 (h0.symm.trans h))⟩
    · have hvB : L v ∈ ℬ := Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, h1⟩, rfl⟩
      have hnot := havoid (L v) hvB
      rw [Finset.not_subset] at hnot
      obtain ⟨c, hcL, hcS⟩ := hnot
      exact ⟨c, hcL, fun h => False.elim (h01 (h.symm.trans h1)), fun _ => hcS⟩
  choose C hCL hC0 hC1 using hpick
  refine ⟨SimpleGraph.Coloring.mk C (fun {u v} hadj heq => ?_), hCL⟩
  have hne : col u ≠ col v := col.valid hadj
  rcases fin2_cases (col u) with hu0 | hu1 <;> rcases fin2_cases (col v) with hv0 | hv1
  · exact hne (hu0.trans hv0.symm)
  · exact hC1 v hv1 (heq ▸ hC0 u hu0)
  · exact hC1 u hu1 (heq.symm ▸ hC0 v hv0)
  · exact hne (hu1.trans hv1.symm)

theorem erdos_629.variants.n_three : n 3 = 14 := by
  apply le_antisymm
  · have h := erdos_629.variants.hmt_recursion 3 (by omega)
    rw [show 3 - 2 = 1 by rfl, n_one] at h
    omega
  · obtain ⟨G, hcol, hnot⟩ := n_spec 3
    by_contra hlt
    push Not at hlt
    exact hnot (isKChoosable_three_of_bipartite_le_13 (by omega) G hcol)

end Erdos629
