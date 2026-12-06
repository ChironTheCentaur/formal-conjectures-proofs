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

namespace SimpleGraph

noncomputable def multicolourGraphRamsey {α : Type*} [Fintype α] (k : ℕ) (G : SimpleGraph α) : ℕ :=
  sInf {n : ℕ | ∀ C : TopEdgeLabeling (Fin n) (Fin k), ∃ i, G.IsContained (C.labelGraph i)}

end SimpleGraph

namespace Erdos554

open SimpleGraph Filter

section SharedHelpers

/-- Equivalence between `Fin a` and `Fin b` induced by an equality `a = b`. -/
private def finEquivOfEq {a b : ℕ} (h : a = b) : Fin a ≃ Fin b where
  toFun := Fin.cast h
  invFun := Fin.cast h.symm
  left_inv _ := Fin.ext rfl
  right_inv _ := Fin.ext rfl

/-- Build a containment `cycleGraph m ⊑ G` from an injective cyclic sequence of adjacent vertices
when `3 ≤ m`. -/
private lemma cycleGraph_isContained_of_seq {V : Type*} {G : SimpleGraph V} {m : ℕ} [NeZero m]
    (hm : 3 ≤ m) (f : Fin m → V) (hinj : Function.Injective f)
    (hadj : ∀ i : Fin m, G.Adj (f i) (f (i + 1))) :
    (cycleGraph m).IsContained G := by
  refine ⟨⟨⟨f, ?_⟩, hinj⟩⟩
  intro i j hij
  rw [cycleGraph_adj'] at hij
  have hm1 : 1 < m := by omega
  have hval1 : (1 : Fin m).val = 1 := by
    simp [Nat.mod_eq_of_lt hm1]
  have h1 : ∀ a b : Fin m, (a - b).val = 1 → a = b + 1 := fun a b h => by
    have hab : a - b = (1 : Fin m) := Fin.ext (h.trans hval1.symm)
    calc a = (a - b) + b := (sub_add_cancel a b).symm
      _ = 1 + b := by rw [hab]
      _ = b + 1 := add_comm 1 b
  rcases hij with h | h
  · rw [h1 i j h]
    exact (hadj j).symm
  · rw [h1 j i h]
    exact hadj i

/-- An odd cycle `cycleGraph (2 * n + 1)` admits no proper `Bool`-colouring. -/
private lemma not_colorable_bool_odd_cycle (n : ℕ) (hn : 1 ≤ n)
    (c : (cycleGraph (2 * n + 1)).Coloring Bool) : False := by
  generalize hm : 2 * n + 1 = m at c
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 3 := ⟨m - 3, by omega⟩
  have hodd : Odd (r + 3) := ⟨n, by omega⟩
  have h := (c.odd_length_iff_not_congr (cycleGraph.cycle r)).mp (by
    rw [cycleGraph.length_cycle]; exact hodd)
  tauto

/-- A graph admitting a proper `Bool`-colouring cannot contain `cycleGraph (2 * n + 1)`. -/
private lemma not_isContained_odd_cycle_of_bool_coloring {V : Type*} {G : SimpleGraph V}
    (n : ℕ) (hn : 1 ≤ n) (c : G.Coloring Bool) : ¬ (cycleGraph (2 * n + 1)).IsContained G := by
  rintro ⟨f⟩
  exact not_colorable_bool_odd_cycle n hn (c.comp f.toHom)

/-- Any function `p : V → α` that is constant along edges of `G` is constant on the vertices of
any copy of `cycleGraph m` (`3 ≤ m`). -/
private lemma copy_cycleGraph_const {V α : Type*} {G : SimpleGraph V} {m : ℕ} (hm : 3 ≤ m)
    (p : V → α) (hp : ∀ u v, G.Adj u v → p u = p v) (f : Copy (cycleGraph m) G)
    (j : Fin m) : p (f j) = p (f ⟨0, by omega⟩) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
  rcases j with ⟨k, hk⟩
  induction k with
  | zero => rfl
  | succ k ih =>
    have hnotlast : (⟨k, by omega⟩ : Fin (m' + 2)) ≠ Fin.last (m' + 1) := by
      intro hlast
      have := congrArg Fin.val hlast
      simp at this
      omega
    have hsucc : (⟨k + 1, hk⟩ : Fin (m' + 2)) = (⟨k, by omega⟩ : Fin (m' + 2)) + 1 := by
      ext
      simp only [Fin.val_add_one, hnotlast, ↓reduceIte]
    have hadj_c : (cycleGraph (m' + 2)).Adj ⟨k + 1, hk⟩ ⟨k, by omega⟩ := by
      rw [cycleGraph_adj, hsucc]
      left
      exact add_sub_cancel_left _ 1
    have hadj_g : G.Adj (f ⟨k + 1, hk⟩) (f ⟨k, by omega⟩) := f.toHom.map_adj hadj_c
    exact (hp _ _ hadj_g).trans (ih (by omega))

/-- A finite simple graph `G` with no simple path of length `L` (i.e. `L + 1` vertices) inside
a nonempty vertex subset `S` has a vertex in `S` with strictly fewer than `L` neighbors in `S`. -/
private lemma exists_deg_lt_of_no_path {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V} (hS : S.Nonempty) (L : ℕ)
    (hno : ¬ ∃ p : Fin (L + 1) → V,
      Function.Injective p ∧ (∀ i, p i ∈ S) ∧
      ∀ (i : ℕ) (hi : i + 1 < L + 1), G.Adj (p ⟨i, by omega⟩) (p ⟨i + 1, hi⟩)) :
    ∃ v ∈ S, (S.filter (G.Adj v)).card < L := by
  by_contra hall
  push Not at hall
  have hbuild : ∀ t ≤ L, ∃ p : Fin (t + 1) → V,
      Function.Injective p ∧ (∀ i, p i ∈ S) ∧
      ∀ (i : ℕ) (hi : i + 1 < t + 1), G.Adj (p ⟨i, by omega⟩) (p ⟨i + 1, hi⟩) := by
    intro t ht
    induction t with
    | zero =>
      obtain ⟨v₀, hv₀⟩ := hS
      refine ⟨fun _ => v₀, fun a b _ => Fin.ext (by omega), fun _ => hv₀, ?_⟩
      intro i hi; omega
    | succ t ih =>
      obtain ⟨p, hinj, hmem, hadj⟩ := ih (by omega)
      let last : V := p ⟨t, by omega⟩
      have hlast : last ∈ S := hmem ⟨t, by omega⟩
      let used : Finset V := Finset.univ.image p
      have hused_card : used.card ≤ t + 1 :=
        (Finset.card_image_le).trans (by simp)
      let nbrs : Finset V := S.filter (G.Adj last)
      have hlast_not_nbr : last ∉ nbrs := by
        simp [nbrs]
      have hused_erase : (used.erase last).card ≤ t := by
        have hmem_last : last ∈ used :=
          Finset.mem_image.mpr ⟨⟨t, by omega⟩, Finset.mem_univ _, rfl⟩
        have := Finset.card_erase_add_one hmem_last
        omega
      have hdeg : L ≤ nbrs.card := hall last hlast
      have hdiff_pos : 0 < (nbrs \ used.erase last).card := by
        have h1 := Finset.card_sdiff_add_card_inter nbrs (used.erase last)
        have h2 : (nbrs ∩ used.erase last).card ≤ (used.erase last).card :=
          Finset.card_le_card Finset.inter_subset_right
        omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hdiff_pos
      have hw_nbr : w ∈ nbrs := (Finset.mem_sdiff.mp hw).1
      have hw_not_er : w ∉ used.erase last := (Finset.mem_sdiff.mp hw).2
      have hw_ne_last : w ≠ last := fun h => hlast_not_nbr (h ▸ hw_nbr)
      have hw_not_used : w ∉ used := by
        intro h
        exact hw_not_er (Finset.mem_erase.mpr ⟨hw_ne_last, h⟩)
      have hwS : w ∈ S := (Finset.mem_filter.mp hw_nbr).1
      have hlast_w : G.Adj last w := (Finset.mem_filter.mp hw_nbr).2
      let p' : Fin (t + 2) → V := fun i =>
        if h : i.val < t + 1 then p ⟨i.val, h⟩ else w
      refine ⟨p', ?_, ?_, ?_⟩
      · intro a b hab
        by_cases ha : a.val < t + 1 <;> by_cases hb : b.val < t + 1
        · simp only [p', ha, hb, ↓reduceDIte] at hab
          exact Fin.ext (by simpa using congrArg Fin.val (hinj hab))
        · simp only [p', ha, hb, ↓reduceDIte] at hab
          exact False.elim (hw_not_used (Finset.mem_image.mpr ⟨⟨a.val, ha⟩, Finset.mem_univ _, hab⟩))
        · simp only [p', ha, hb, ↓reduceDIte] at hab
          exact False.elim (hw_not_used (Finset.mem_image.mpr ⟨⟨b.val, hb⟩, Finset.mem_univ _, hab.symm⟩))
        · exact Fin.ext (by omega)
      · intro i
        by_cases hi : i.val < t + 1
        · simp only [p', hi, ↓reduceDIte]; exact hmem _
        · simp only [p', hi, ↓reduceDIte]; exact hwS
      · intro i hi
        by_cases h1 : i + 1 < t + 1
        · have h0 : i < t + 1 := by omega
          simp only [p', h0, h1, ↓reduceDIte]
          exact hadj i h1
        · have hi_eq : i = t := by omega
          subst hi_eq
          simp only [p', Nat.lt_succ_self, ↓reduceDIte, Nat.lt_irrefl]
          exact hlast_w
  exact hno (hbuild L le_rfl)

/-- If every nonempty subset `T ⊆ S` has a vertex with at most `d` neighbors in `T`, then the sum
of internal degrees on `S` is at most `2 * d * S.card`. -/
private lemma sum_deg_le_of_degenerate {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} :
    ∀ S : Finset V,
      (∀ T ⊆ S, T.Nonempty → ∃ v ∈ T, (T.filter (G.Adj v)).card ≤ d) →
      ∑ v ∈ S, (S.filter (G.Adj v)).card ≤ 2 * d * S.card := by
  intro S
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | h m ih =>
    intro hdeg
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp
    · obtain ⟨v₀, hv₀S, hv₀deg⟩ := hdeg S Finset.Subset.rfl hne
      let S' : Finset V := S.erase v₀
      have hS'_card : S'.card < m := by
        rw [← hcard]; exact Finset.card_erase_lt_of_mem hv₀S
      have hS'_sub : S' ⊆ S := Finset.erase_subset v₀ S
      have hS'_deg := ih S'.card hS'_card S' rfl (fun T hT => hdeg T (hT.trans hS'_sub))
      have hsplit : ∑ v ∈ S, (S.filter (G.Adj v)).card =
          (S.filter (G.Adj v₀)).card + ∑ v ∈ S', (S.filter (G.Adj v)).card := by
        rw [← Finset.add_sum_erase S _ hv₀S]
      have hstep : ∀ v ∈ S', (S.filter (G.Adj v)).card =
          (S'.filter (G.Adj v)).card + if G.Adj v₀ v then 1 else 0 := by
        intro v hv
        by_cases hadj : G.Adj v₀ v
        · have hadj' : G.Adj v v₀ := hadj.symm
          have hmem : v₀ ∈ S.filter (G.Adj v) := Finset.mem_filter.mpr ⟨hv₀S, hadj'⟩
          have heq : (S.filter (G.Adj v)).erase v₀ = S'.filter (G.Adj v) := by
            ext x; simp [S', Finset.mem_erase, Finset.mem_filter]; tauto
          simp only [hadj, ↓reduceIte]
          rw [← heq, Finset.card_erase_add_one hmem]
        · have hnot : v₀ ∉ S.filter (G.Adj v) := by
            simp [Finset.mem_filter, G.adj_comm, hadj]
          have heq : S.filter (G.Adj v) = S'.filter (G.Adj v) := by
            ext x
            simp only [S', Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨hxS, hxv⟩
              exact ⟨⟨fun h => hnot (Finset.mem_filter.mpr ⟨hv₀S, h ▸ hxv⟩), hxS⟩, hxv⟩
            · rintro ⟨⟨_, hxS⟩, hxv⟩
              exact ⟨hxS, hxv⟩
          simp only [hadj, ↓reduceIte, add_zero, heq]
      have hsum_step : ∑ v ∈ S', (S.filter (G.Adj v)).card =
          (∑ v ∈ S', (S'.filter (G.Adj v)).card) + (S'.filter (G.Adj v₀)).card := by
        rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
        congr 1
        simp [Finset.sum_boole]
      have hnbr_eq : (S'.filter (G.Adj v₀)).card = (S.filter (G.Adj v₀)).card := by
        congr 1
        ext x
        simp only [S', Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨_, hxS⟩, hx⟩; exact ⟨hxS, hx⟩
        · rintro ⟨hxS, hx⟩; exact ⟨⟨(G.ne_of_adj hx).symm, hxS⟩, hx⟩
      have hcard_eq : S'.card + 1 = S.card := Finset.card_erase_add_one hv₀S
      rw [hsplit, hsum_step, hnbr_eq]
      nlinarith

end SharedHelpers

section UpperBound

/-- A `C_{2n+1}`-free graph induces a `(2n-2)`-degenerate subgraph on the neighborhood of any vertex. -/
private lemma nbr_degenerate_of_no_odd_cycle {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n : ℕ} (hn : 1 ≤ n)
    (hno : ¬ (cycleGraph (2 * n + 1)).IsContained G) (v : V) (S : Finset V)
    (hS : ∀ u ∈ S, G.Adj v u) :
    ∀ T ⊆ S, T.Nonempty → ∃ u ∈ T, (T.filter (G.Adj u)).card ≤ 2 * n - 2 := by
  intro T hTS hTne
  have hno_path : ¬ ∃ p : Fin ((2 * n - 1) + 1) → V,
      Function.Injective p ∧ (∀ i, p i ∈ T) ∧
      ∀ (i : ℕ) (hi : i + 1 < (2 * n - 1) + 1), G.Adj (p ⟨i, by omega⟩) (p ⟨i + 1, hi⟩) := by
    rintro ⟨p, hinj, hmem, hadj⟩
    have hv_not : ∀ i : Fin ((2 * n - 1) + 1), p i ≠ v := fun i h =>
      G.ne_of_adj (h ▸ hS (p i) (hTS (hmem i))) rfl
    let f : Fin (2 * n + 1) → V := fun i =>
      if h : i.val = 0 then v else p ⟨i.val - 1, by omega⟩
    apply hno
    refine cycleGraph_isContained_of_seq (by omega) f ?_ ?_
    · intro a b hab
      by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0
      · exact Fin.ext (by omega)
      · simp only [f, ha, hb, ↓reduceDIte] at hab
        exact False.elim (hv_not _ hab.symm)
      · simp only [f, ha, hb, ↓reduceDIte] at hab
        exact False.elim (hv_not _ hab)
      · simp only [f, ha, hb, ↓reduceDIte] at hab
        have : a.val - 1 = b.val - 1 := congrArg Fin.val (hinj hab)
        exact Fin.ext (by omega)
    · intro i
      by_cases hi0 : i.val = 0
      · have hnotlast : i ≠ Fin.last (2 * n) := by
          intro hlast; have := congrArg Fin.val hlast; simp at this; omega
        have hi1 : (i + 1).val = 1 := by
          simp only [Fin.val_add_one, hnotlast, ↓reduceIte]; omega
        have hi1_ne : (i + 1).val ≠ 0 := by omega
        simp only [f, hi0, hi1_ne, ↓reduceDIte]
        exact hS _ (hTS (hmem _))
      · by_cases hi_last : i.val = 2 * n
        · have hlast : i = Fin.last (2 * n) := Fin.ext hi_last
          have hi1 : (i + 1).val = 0 := by
            simp only [Fin.val_add_one, hlast, ↓reduceIte]
          simp only [f, hi0, hi1, ↓reduceDIte]
          exact (hS _ (hTS (hmem _))).symm
        · have hnotlast : i ≠ Fin.last (2 * n) := by
            intro hlast; have := congrArg Fin.val hlast; simp at this; omega
          have hi1 : (i + 1).val = i.val + 1 := by
            simp only [Fin.val_add_one, hnotlast, ↓reduceIte]
          have hi1_ne : (i + 1).val ≠ 0 := by omega
          simp only [f, hi0, hi1_ne, ↓reduceDIte]
          have hsub : (i + 1).val - 1 = (i.val - 1) + 1 := by omega
          have := hadj (i.val - 1) (by omega)
          convert this using 2
          ext; exact hsub
  obtain ⟨u, huT, hlt⟩ := exists_deg_lt_of_no_path hTne (2 * n - 1) hno_path
  exact ⟨u, huT, by omega⟩

/-- Auxiliary recurrence `b(0) = 1`, `b(m + 1) = (m + 1) * b(m) + 1` for the Erdős–Graham bound. -/
private def egSeq : ℕ → ℕ
  | 0 => 1
  | m + 1 => (m + 1) * egSeq m + 1

private lemma egSeq_add_one_le (m : ℕ) (hm : 1 ≤ m) : egSeq m + 1 ≤ 3 * m.factorial := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0; simp [egSeq]
    · have hm1 : 1 ≤ m := by omega
      have ih' := ih hm1
      simp only [egSeq, Nat.factorial_succ]
      have h1 : (m + 1) * egSeq m + 1 + 1 ≤ (m + 1) * (egSeq m + 1) := by nlinarith
      calc (m + 1) * egSeq m + 1 + 1
          ≤ (m + 1) * (egSeq m + 1) := h1
        _ ≤ (m + 1) * (3 * m.factorial) := Nat.mul_le_mul_left _ ih'
        _ = 3 * ((m + 1) * m.factorial) := by ring

/-- Key inductive bound for `erdos_554.variants.upper_bound`:
if `U` is a subset of vertices in a `k`-edge-coloured complete graph with no monochromatic
`C_{2n+1}`, and `F` is a set of `k - m` colours that are each `(2n-2)`-degenerate on `U`,
then `U.card ≤ 4 * k * n * egSeq m`. -/
private lemma erdos_graham_step {N n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (C : TopEdgeLabeling (Fin N) (Fin k))
    (hno : ∀ i : Fin k, ¬ (cycleGraph (2 * n + 1)).IsContained (C.labelGraph i)) :
    ∀ (m : ℕ) (F : Finset (Fin k)) (U : Finset (Fin N)),
      F.card + m = k →
      (∀ c ∈ F, ∀ T ⊆ U, T.Nonempty → ∃ v ∈ T, (T.filter ((C.labelGraph c).Adj v)).card ≤ 2 * n - 2) →
      U.card ≤ 4 * k * n * egSeq m := by
  intro m
  induction m with
  | zero =>
    intro F U hFm hdeg
    have hF_univ : F = Finset.univ := Finset.eq_univ_of_card F (by simpa using hFm)
    rcases U.eq_empty_or_nonempty with rfl | hUne
    · simp
    · have hsum_all : ∑ v ∈ U, (U.card - 1) =
          ∑ c ∈ F, ∑ v ∈ U, (U.filter ((C.labelGraph c).Adj v)).card := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro v hv
        have hpart : U.erase v = F.biUnion (fun c => U.filter ((C.labelGraph c).Adj v)) := by
          ext w
          simp only [Finset.mem_erase, Finset.mem_biUnion, Finset.mem_filter]
          constructor
          · rintro ⟨hwne, hwU⟩
            have hadj_top : (⊤ : SimpleGraph (Fin N)).Adj v w := hwne.symm
            refine ⟨C.get v w hadj_top, hF_univ ▸ Finset.mem_univ _, hwU, ?_⟩
            rw [EdgeLabeling.labelGraph_adj]
            exact ⟨hadj_top, rfl⟩
          · rintro ⟨c, _, hwU, hadj⟩
            exact ⟨((C.labelGraph c).ne_of_adj hadj).symm, hwU⟩
        have hdisj : (F : Set (Fin k)).PairwiseDisjoint
            (fun c => U.filter ((C.labelGraph c).Adj v)) := by
          intro c1 _ c2 _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro w hw1 hw2
          rw [Finset.mem_filter, EdgeLabeling.labelGraph_adj] at hw1 hw2
          obtain ⟨_, _, hc1⟩ := hw1
          obtain ⟨_, _, hc2⟩ := hw2
          exact hne (hc1.symm.trans hc2)
        have hcard_er : (U.erase v).card = U.card - 1 := Finset.card_erase_of_mem hv
        rw [← hcard_er, hpart, Finset.card_biUnion hdisj]
      have hsum_le : ∑ c ∈ F, ∑ v ∈ U, (U.filter ((C.labelGraph c).Adj v)).card ≤
          F.card * (2 * (2 * n - 2) * U.card) := by
        calc ∑ c ∈ F, ∑ v ∈ U, (U.filter ((C.labelGraph c).Adj v)).card
            ≤ ∑ _c ∈ F, (2 * (2 * n - 2) * U.card) :=
              Finset.sum_le_sum (fun c hc => sum_deg_le_of_degenerate U (hdeg c hc))
          _ = F.card * (2 * (2 * n - 2) * U.card) := by simp
      have hUpos : 0 < U.card := hUne.card_pos
      have hleft : U.card * (U.card - 1) ≤ F.card * (2 * (2 * n - 2) * U.card) := by
        simpa [Finset.sum_const, smul_eq_mul] using hsum_all.le.trans hsum_le
      have hFcard : F.card = k := by omega
      rw [hFcard] at hleft
      have hmul : U.card * (U.card - 1) ≤ U.card * (4 * k * (n - 1)) := by
        calc U.card * (U.card - 1) ≤ k * (2 * (2 * n - 2) * U.card) := hleft
          _ = U.card * (k * (2 * (2 * n - 2))) := by ring
          _ ≤ U.card * (4 * k * (n - 1)) := by
            apply Nat.mul_le_mul_left
            have : 2 * n - 2 = 2 * (n - 1) := by omega
            rw [this]; ring_nf; exact le_rfl
      have hcancel : U.card - 1 ≤ 4 * k * (n - 1) := Nat.le_of_mul_le_mul_left hmul hUpos
      have : U.card ≤ 4 * k * (n - 1) + 1 := by omega
      have hbound : 4 * k * (n - 1) + 1 ≤ 4 * k * n * egSeq 0 := by
        simp only [egSeq, mul_one]
        have : 4 * k * (n - 1) + 4 * k = 4 * k * n := by
          have : (n - 1) + 1 = n := by omega
          calc 4 * k * (n - 1) + 4 * k = 4 * k * ((n - 1) + 1) := by ring
            _ = 4 * k * n := by rw [this]
        omega
      exact this.trans hbound
  | succ m ih =>
    intro F U hFm hdeg
    rcases U.eq_empty_or_nonempty with rfl | hUne
    · simp
    · have hsum_F : ∑ v ∈ U, ∑ c ∈ F, (U.filter ((C.labelGraph c).Adj v)).card ≤
          U.card * (4 * F.card * (n - 1)) := by
        rw [Finset.sum_comm]
        calc ∑ c ∈ F, ∑ v ∈ U, (U.filter ((C.labelGraph c).Adj v)).card
            ≤ ∑ _c ∈ F, (2 * (2 * n - 2) * U.card) :=
              Finset.sum_le_sum (fun c hc => sum_deg_le_of_degenerate U (hdeg c hc))
          _ = F.card * (2 * (2 * n - 2) * U.card) := by simp
          _ = U.card * (F.card * (2 * (2 * n - 2))) := by ring
          _ ≤ U.card * (4 * F.card * (n - 1)) := by
            apply Nat.mul_le_mul_left
            have : 2 * n - 2 = 2 * (n - 1) := by omega
            rw [this]; ring_nf; exact le_rfl
      have hex_v : ∃ v₀ ∈ U,
          ∑ c ∈ F, (U.filter ((C.labelGraph c).Adj v₀)).card ≤ 4 * F.card * (n - 1) := by
        by_contra hall
        push Not at hall
        have hlt : ∑ _v ∈ U, (4 * F.card * (n - 1)) <
            ∑ v ∈ U, ∑ c ∈ F, (U.filter ((C.labelGraph c).Adj v)).card :=
          Finset.sum_lt_sum_of_nonempty hUne hall
        simp only [Finset.sum_const, smul_eq_mul] at hlt
        omega
      obtain ⟨v₀, hv₀U, hv₀F⟩ := hex_v
      let Gc : Finset (Fin k) := Finset.univ \ F
      have hGc_card : Gc.card = m + 1 := by
        dsimp only [Gc]
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ F), Finset.card_univ, Fintype.card_fin]
        omega
      have hpart_all : U.card - 1 =
          ∑ c : Fin k, (U.filter ((C.labelGraph c).Adj v₀)).card := by
        have hpart : U.erase v₀ =
            (Finset.univ : Finset (Fin k)).biUnion (fun c => U.filter ((C.labelGraph c).Adj v₀)) := by
          ext w
          simp only [Finset.mem_erase, Finset.mem_biUnion, Finset.mem_univ, true_and,
            Finset.mem_filter]
          constructor
          · rintro ⟨hwne, hwU⟩
            have hadj_top : (⊤ : SimpleGraph (Fin N)).Adj v₀ w := hwne.symm
            refine ⟨C.get v₀ w hadj_top, hwU, ?_⟩
            rw [EdgeLabeling.labelGraph_adj]
            exact ⟨hadj_top, rfl⟩
          · rintro ⟨c, hwU, hadj⟩
            exact ⟨((C.labelGraph c).ne_of_adj hadj).symm, hwU⟩
        have hdisj : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint
            (fun c => U.filter ((C.labelGraph c).Adj v₀)) := by
          intro c1 _ c2 _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro w hw1 hw2
          rw [Finset.mem_filter, EdgeLabeling.labelGraph_adj] at hw1 hw2
          obtain ⟨_, _, hc1⟩ := hw1
          obtain ⟨_, _, hc2⟩ := hw2
          exact hne (hc1.symm.trans hc2)
        rw [← Finset.card_erase_of_mem hv₀U, hpart, Finset.card_biUnion hdisj]
      have hsplit_col : ∑ c : Fin k, (U.filter ((C.labelGraph c).Adj v₀)).card =
          (∑ c ∈ F, (U.filter ((C.labelGraph c).Adj v₀)).card) +
          (∑ c ∈ Gc, (U.filter ((C.labelGraph c).Adj v₀)).card) := by
        rw [← Finset.sum_union disjoint_sdiff_self_right]
        congr 1
        ext c; simp [Gc]
      have hGc_bound : ∀ c ∈ Gc,
          (U.filter ((C.labelGraph c).Adj v₀)).card ≤ 4 * k * n * egSeq m := by
        intro c hc
        have hcF : c ∉ F := (Finset.mem_sdiff.mp hc).2
        let U' : Finset (Fin N) := U.filter ((C.labelGraph c).Adj v₀)
        have hU'_sub : U' ⊆ U := Finset.filter_subset _ U
        apply ih (insert c F) U'
        · simp only [Finset.card_insert_eq_ite, hcF, ↓reduceIte]; omega
        · intro c' hc' T hTU' hTne
          rcases Finset.mem_insert.mp hc' with hcc' | hc'F
          · rw [hcc']
            exact nbr_degenerate_of_no_odd_cycle hn (hno c) v₀ U'
              (fun u hu => (Finset.mem_filter.mp hu).2) T hTU' hTne
          · exact hdeg c' hc'F T (hTU'.trans hU'_sub) hTne
      have hsum_Gc : ∑ c ∈ Gc, (U.filter ((C.labelGraph c).Adj v₀)).card ≤
          (m + 1) * (4 * k * n * egSeq m) := by
        calc ∑ c ∈ Gc, (U.filter ((C.labelGraph c).Adj v₀)).card
            ≤ ∑ _c ∈ Gc, (4 * k * n * egSeq m) := Finset.sum_le_sum hGc_bound
          _ = Gc.card * (4 * k * n * egSeq m) := by simp
          _ = (m + 1) * (4 * k * n * egSeq m) := by rw [hGc_card]
      have hF_le_k : F.card ≤ k := by omega
      have h4F : 4 * F.card * (n - 1) + 1 ≤ 4 * k * n := by
        have h1 : 4 * F.card * (n - 1) ≤ 4 * k * (n - 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hF_le_k)
        have h2 : 4 * k * (n - 1) + 4 * k = 4 * k * n := by
          have : (n - 1) + 1 = n := by omega
          calc 4 * k * (n - 1) + 4 * k = 4 * k * ((n - 1) + 1) := by ring
            _ = 4 * k * n := by rw [this]
        omega
      have hU_le : U.card ≤ (m + 1) * (4 * k * n * egSeq m) + (4 * F.card * (n - 1) + 1) := by
        omega
      calc U.card
          ≤ (m + 1) * (4 * k * n * egSeq m) + (4 * F.card * (n - 1) + 1) := hU_le
        _ ≤ (m + 1) * (4 * k * n * egSeq m) + 4 * k * n := Nat.add_le_add_left h4F _
        _ = 4 * k * n * ((m + 1) * egSeq m + 1) := by ring
        _ = 4 * k * n * egSeq (m + 1) := rfl

/-- Every `k`-colouring of `K_{2 * n * (k + 2)!}` contains a monochromatic `C_{2n+1}`. -/
private lemma erdos_554_upper_mem (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    2 * n * (k + 2).factorial ∈
      {N : ℕ | ∀ C : TopEdgeLabeling (Fin N) (Fin k),
        ∃ i, (cycleGraph (2 * n + 1)).IsContained (C.labelGraph i)} := by
  intro C
  by_contra hno
  have hno' : ∀ i : Fin k, ¬ (cycleGraph (2 * n + 1)).IsContained (C.labelGraph i) :=
    fun i hi => hno ⟨i, hi⟩
  have hcard := erdos_graham_step hn hk C hno' k ∅ Finset.univ (by simp) (by simp)
  simp only [Finset.card_univ, Fintype.card_fin] at hcard
  have hseq := egSeq_add_one_le k hk
  have h1 : 4 * k * n * egSeq k < 12 * k * n * k.factorial := by
    have hpos : 0 < 4 * k * n := by positivity
    calc 4 * k * n * egSeq k
        < 4 * k * n * (egSeq k + 1) := by nlinarith
      _ ≤ 4 * k * n * (3 * k.factorial) := Nat.mul_le_mul_left _ hseq
      _ = 12 * k * n * k.factorial := by ring
  have h2 : 12 * k * n * k.factorial ≤ 2 * n * (k + 2).factorial := by
    have hfac : (k + 2).factorial = (k + 2) * (k + 1) * k.factorial := by
      simp [Nat.factorial_succ, mul_assoc]
    rw [hfac]
    have hpoly : 12 * k ≤ 2 * ((k + 2) * (k + 1)) := by
      rcases eq_or_lt_of_le hk with rfl | hk2
      · norm_num
      · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
        nlinarith
    calc 12 * k * n * k.factorial
        = (12 * k) * (n * k.factorial) := by ring
      _ ≤ (2 * ((k + 2) * (k + 1))) * (n * k.factorial) := Nat.mul_le_mul_right _ hpoly
      _ = 2 * n * ((k + 2) * (k + 1) * k.factorial) := by ring
  omega

theorem erdos_554.variants.upper_bound :
    ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, 1 ≤ k →
      multicolourGraphRamsey k (cycleGraph (2 * n + 1)) ≤ 2 * n * (k + 2).factorial := by
  intro n hn k hk
  exact Nat.sInf_le (erdos_554_upper_mem n k hn hk)

end UpperBound

section LowerBound

/-- Least bit position where two distinct natural numbers `< 2 ^ r` differ. -/
private lemma exists_diff_bit {a b r : ℕ} (ha : a < 2 ^ r) (hb : b < 2 ^ r) (hab : a ≠ b) :
    ∃ j < r, a.testBit j ≠ b.testBit j := by
  by_contra h
  push Not at h
  apply hab
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < r
  · exact h j hj
  · have h1 : a < 2 ^ j := lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega))
    have h2 : b < 2 ^ j := lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

/-- Symmetric choice of a differing bit position for two distinct natural numbers `< 2 ^ r`. -/
private noncomputable def diffBit {r : ℕ} (a b : ℕ) (ha : a < 2 ^ r) (hb : b < 2 ^ r) (hab : a ≠ b) :
    Fin r := by
  classical
  exact ⟨Nat.find (show ∃ j, a.testBit j ≠ b.testBit j from by
      obtain ⟨j, _, hj⟩ := exists_diff_bit ha hb hab; exact ⟨j, hj⟩),
    by
      obtain ⟨j, hjr, hj⟩ := exists_diff_bit ha hb hab
      exact lt_of_le_of_lt (Nat.find_min' _ hj) hjr⟩

private lemma diffBit_comm {r : ℕ} (a b : ℕ) (ha : a < 2 ^ r) (hb : b < 2 ^ r) (hab : a ≠ b) :
    diffBit b a hb ha hab.symm = diffBit a b ha hb hab := by
  classical
  apply Fin.ext
  simp only [diffBit]
  congr 1
  ext j
  exact ne_comm

private lemma diffBit_spec {r : ℕ} (a b : ℕ) (ha : a < 2 ^ r) (hb : b < 2 ^ r) (hab : a ≠ b) :
    a.testBit (diffBit a b ha hb hab).val ≠ b.testBit (diffBit a b ha hb hab).val := by
  classical
  exact Nat.find_spec (show ∃ j, a.testBit j ≠ b.testBit j from by
    obtain ⟨j, _, hj⟩ := exists_diff_bit ha hb hab; exact ⟨j, hj⟩)

/-- Explicit `k`-edge-colouring of `K_m` (`m ≤ n * 2^k`) avoiding monochromatic `C_{2n+1}`. -/
private lemma exists_avoiding_coloring_le {n k m : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hm : m ≤ n * 2 ^ k) :
    ∃ C : TopEdgeLabeling (Fin m) (Fin k),
      ∀ i : Fin k, ¬ (cycleGraph (2 * n + 1)).IsContained (C.labelGraph i) := by
  classical
  let r : ℕ := k - 1
  have hr : r + 1 = k := by omega
  have hpow : n * 2 ^ k = (2 * n) * 2 ^ r := by
    have : 2 ^ k = 2 * 2 ^ r := by
      conv_lhs => rw [← hr, pow_succ']
    rw [this]; ring
  let blk : Fin m → ℕ := fun v => v.val / (2 * n)
  have hblk_lt : ∀ v : Fin m, blk v < 2 ^ r := by
    intro v
    have hv : v.val < (2 * n) * 2 ^ r := lt_of_lt_of_le v.isLt (by omega)
    exact Nat.div_lt_of_lt_mul hv
  let f : ∀ u v : Fin m, (⊤ : SimpleGraph (Fin m)).Adj u v → Fin k := fun u v _ =>
    if h : blk u = blk v then ⟨0, by omega⟩
    else ⟨(diffBit (blk u) (blk v) (hblk_lt u) (hblk_lt v) h).val + 1, by
      have := (diffBit (blk u) (blk v) (hblk_lt u) (hblk_lt v) h).isLt; omega⟩
  have hf_symm : ∀ (u v : Fin m) (h : (⊤ : SimpleGraph (Fin m)).Adj u v),
      f v u h.symm = f u v h := by
    intro u v _
    by_cases h : blk u = blk v
    · simp [f, h]
    · have h' : blk v ≠ blk u := Ne.symm h
      simp only [f, h, h', ↓reduceDIte, Fin.mk.injEq]
      congr 1
      exact congrArg Fin.val (diffBit_comm (blk u) (blk v) (hblk_lt u) (hblk_lt v) h)
  let C : TopEdgeLabeling (Fin m) (Fin k) := EdgeLabeling.mk f hf_symm
  refine ⟨C, fun i => ?_⟩
  by_cases hi0 : i.val = 0
  · rintro ⟨cp⟩
    have hconst : ∀ j : Fin (2 * n + 1), blk (cp j) = blk (cp ⟨0, by omega⟩) := by
      apply copy_cycleGraph_const (by omega) blk
      intro u v huv
      rw [EdgeLabeling.labelGraph_adj] at huv
      obtain ⟨htop, hc⟩ := huv
      have hget : C.get u v htop = i := hc
      rw [EdgeLabeling.get_mk] at hget
      by_contra hne
      simp only [f, hne, ↓reduceDIte] at hget
      have := congrArg Fin.val hget
      simp at this
      omega
    let g : Fin (2 * n + 1) → Fin (2 * n) := fun j =>
      ⟨(cp j).val % (2 * n), Nat.mod_lt _ (by omega)⟩
    have hg_inj : Function.Injective g := by
      intro a b hab
      apply cp.injective
      apply Fin.ext
      change (cp a).val = (cp b).val
      have hmod : (cp a).val % (2 * n) = (cp b).val % (2 * n) := by
        simpa [g] using congrArg Fin.val hab
      have hdiv : (cp a).val / (2 * n) = (cp b).val / (2 * n) := by
        have := (hconst a).trans (hconst b).symm
        simpa [blk] using this
      have ha := Nat.div_add_mod (cp a).val (2 * n)
      have hb := Nat.div_add_mod (cp b).val (2 * n)
      rw [← ha, ← hb, hdiv, hmod]
    have hcard := Fintype.card_le_of_injective g hg_inj
    simp only [Fintype.card_fin] at hcard
    omega
  · let j : ℕ := i.val - 1
    refine not_isContained_odd_cycle_of_bool_coloring n hn
      (Coloring.mk (fun v => (blk v).testBit j) ?_)
    intro u v huv
    rw [EdgeLabeling.labelGraph_adj] at huv
    obtain ⟨htop, hc⟩ := huv
    have hget : C.get u v htop = i := hc
    rw [EdgeLabeling.get_mk] at hget
    by_cases hblk : blk u = blk v
    · simp only [f, hblk, ↓reduceDIte] at hget
      have := congrArg Fin.val hget
      simp at this
      omega
    · simp only [f, hblk, ↓reduceDIte] at hget
      have hval : (diffBit (blk u) (blk v) (hblk_lt u) (hblk_lt v) hblk).val + 1 = i.val :=
        congrArg Fin.val hget
      have hj : (diffBit (blk u) (blk v) (hblk_lt u) (hblk_lt v) hblk).val = j := by omega
      rw [← hj]
      exact diffBit_spec (blk u) (blk v) (hblk_lt u) (hblk_lt v) hblk

theorem erdos_554.variants.lower_bound :
    ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, 1 ≤ k →
      n * 2 ^ k + 1 ≤ multicolourGraphRamsey k (cycleGraph (2 * n + 1)) := by
  intro n hn k hk
  unfold multicolourGraphRamsey
  apply le_csInf
  · exact ⟨2 * n * (k + 2).factorial, erdos_554_upper_mem n k hn hk⟩
  · intro m hm
    by_contra hlt
    push Not at hlt
    obtain ⟨C, hC⟩ := exists_avoiding_coloring_le hn hk (by omega : m ≤ n * 2 ^ k)
    obtain ⟨i, hi⟩ := hm C
    exact hC i hi

end LowerBound

section ACJMR

/-- A simple path of length `L` (consisting of `L + 1` distinct vertices) inside `S ⊆ V`. -/
private def IsSimplePathIn {V : Type*} (G : SimpleGraph V) (S : Finset V) (L : ℕ)
    (p : Fin (L + 1) → V) : Prop :=
  Function.Injective p ∧ (∀ i, p i ∈ S) ∧
  ∀ (i : ℕ) (hi : i + 1 < L + 1), G.Adj (p ⟨i, by omega⟩) (p ⟨i + 1, hi⟩)

/-- Greedily extend a vertex `v₀ ∈ S \ F` to a simple path of length `t` in `S` avoiding `F`,
provided every vertex in `S` has at least `F.card + t` neighbors in `S`. -/
private lemma exists_simple_path_avoid {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S F : Finset V} {d : ℕ}
    (hdeg : ∀ u ∈ S, d ≤ (S.filter (G.Adj u)).card)
    {v₀ : V} (hv₀S : v₀ ∈ S) (hv₀F : v₀ ∉ F) :
    ∀ t : ℕ, F.card + t ≤ d →
      ∃ q : Fin (t + 1) → V,
        IsSimplePathIn G S t q ∧ q ⟨0, by omega⟩ = v₀ ∧ ∀ i, q i ∉ F := by
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨fun _ => v₀, ⟨fun a b _ => Fin.ext (by omega), fun _ => hv₀S, ?_⟩, rfl,
      fun _ => hv₀F⟩
    intro i hi; omega
  | succ t ih =>
    intro hle
    obtain ⟨q, ⟨hq_inj, hq_mem, hq_adj⟩, hq0, hqF⟩ := ih (by omega)
    let last : V := q ⟨t, by omega⟩
    have hlastS : last ∈ S := hq_mem ⟨t, by omega⟩
    let used : Finset V := Finset.univ.image q
    have hused_card : used.card ≤ t + 1 := (Finset.card_image_le).trans (by simp)
    have hlast_used : last ∈ used :=
      Finset.mem_image.mpr ⟨⟨t, by omega⟩, Finset.mem_univ _, rfl⟩
    have hused_er : (used.erase last).card ≤ t := by
      have := Finset.card_erase_add_one hlast_used
      omega
    let forbid : Finset V := F ∪ used.erase last
    have hforbid_card : forbid.card ≤ F.card + t :=
      (Finset.card_union_le _ _).trans (by omega)
    let nbrs : Finset V := S.filter (G.Adj last)
    have hlast_not_nbr : last ∉ nbrs := by simp [nbrs]
    have hnbr_deg : d ≤ nbrs.card := hdeg last hlastS
    have hdiff_pos : 0 < (nbrs \ forbid).card := by
      have h1 := Finset.card_sdiff_add_card_inter nbrs forbid
      have h2 : (nbrs ∩ forbid).card ≤ forbid.card :=
        Finset.card_le_card Finset.inter_subset_right
      omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hdiff_pos
    have hw_nbr : w ∈ nbrs := (Finset.mem_sdiff.mp hw).1
    have hw_not_forbid : w ∉ forbid := (Finset.mem_sdiff.mp hw).2
    have hwS : w ∈ S := (Finset.mem_filter.mp hw_nbr).1
    have hlast_w : G.Adj last w := (Finset.mem_filter.mp hw_nbr).2
    have hw_not_F : w ∉ F := fun h => hw_not_forbid (Finset.mem_union_left _ h)
    have hw_not_used : w ∉ used := by
      intro h
      have hw_ne : w ≠ last := fun heq => hlast_not_nbr (heq ▸ hw_nbr)
      exact hw_not_forbid (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hw_ne, h⟩))
    let q' : Fin (t + 2) → V := fun i =>
      if h : i.val < t + 1 then q ⟨i.val, h⟩ else w
    refine ⟨q', ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro a b hab
      by_cases ha : a.val < t + 1 <;> by_cases hb : b.val < t + 1
      · simp only [q', ha, hb, ↓reduceDIte] at hab
        exact Fin.ext (by simpa using congrArg Fin.val (hq_inj hab))
      · simp only [q', ha, hb, ↓reduceDIte] at hab
        exact False.elim (hw_not_used (Finset.mem_image.mpr ⟨⟨a.val, ha⟩, Finset.mem_univ _, hab⟩))
      · simp only [q', ha, hb, ↓reduceDIte] at hab
        exact False.elim (hw_not_used (Finset.mem_image.mpr ⟨⟨b.val, hb⟩, Finset.mem_univ _, hab.symm⟩))
      · exact Fin.ext (by omega)
    · intro i
      by_cases hi : i.val < t + 1
      · simp only [q', hi, ↓reduceDIte]; exact hq_mem _
      · simp only [q', hi, ↓reduceDIte]; exact hwS
    · intro i hi
      by_cases h1 : i + 1 < t + 1
      · have h0 : i < t + 1 := by omega
        simp only [q', h0, h1, ↓reduceDIte]
        exact hq_adj i h1
      · have hi_eq : i = t := by omega
        subst hi_eq
        simp only [q', Nat.lt_succ_self, ↓reduceDIte, Nat.lt_irrefl]
        exact hlast_w
    · simp only [q', Nat.zero_lt_succ, ↓reduceDIte]; exact hq0
    · intro i
      by_cases hi : i.val < t + 1
      · simp only [q', hi, ↓reduceDIte]; exact hqF _
      · simp only [q', hi, ↓reduceDIte]; exact hw_not_F

/-- Reduction `k + 2 → k` for rainbow-endpoint paths:
if every vertex of `S` has degree `≥ k + 3` in `S` (`1 ≤ k`), and every simple path of length
`k + 2` in `S` has endpoints of the same colour, then the same holds for paths of length `k`. -/
private lemma rainbow_path_step {V α : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V} {k : ℕ} (hk : 1 ≤ k)
    (hdeg : ∀ u ∈ S, k + 3 ≤ (S.filter (G.Adj u)).card)
    (col : V → α)
    (hL : ∀ p, IsSimplePathIn G S (k + 2) p → col (p ⟨0, by omega⟩) = col (p ⟨k + 2, by omega⟩)) :
    ∀ p, IsSimplePathIn G S k p → col (p ⟨0, by omega⟩) = col (p ⟨k, by omega⟩) := by
  intro p ⟨hp_inj, hp_mem, hp_adj⟩
  let u : V := p ⟨k, by omega⟩
  have huS : u ∈ S := hp_mem ⟨k, by omega⟩
  let Pset : Finset V := Finset.univ.image p
  have hPset_card : Pset.card = k + 1 := by
    rw [Finset.card_image_of_injective _ hp_inj, Finset.card_univ, Fintype.card_fin]
  have hu_Pset : u ∈ Pset := Finset.mem_image.mpr ⟨⟨k, by omega⟩, Finset.mem_univ _, rfl⟩
  have hx'_ex : 0 < (S.filter (G.Adj u) \ Pset).card := by
    have h1 := Finset.card_sdiff_add_card_inter (S.filter (G.Adj u)) Pset
    have h2 : (S.filter (G.Adj u) ∩ Pset).card ≤ Pset.card :=
      Finset.card_le_card Finset.inter_subset_right
    have h3 := hdeg u huS
    omega
  obtain ⟨x', hx'⟩ := Finset.card_pos.mp hx'_ex
  have hx'S : x' ∈ S := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx').1).1
  have hu_x' : G.Adj u x' := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx').1).2
  have hx'_notP : x' ∉ Pset := (Finset.mem_sdiff.mp hx').2
  have hy_card : 1 < (S.filter (G.Adj x') \ Pset).card := by
    have h1 := Finset.card_sdiff_add_card_inter (S.filter (G.Adj x')) Pset
    have h2 : (S.filter (G.Adj x') ∩ Pset).card ≤ Pset.card :=
      Finset.card_le_card Finset.inter_subset_right
    have h3 := hdeg x' hx'S
    omega
  obtain ⟨y1, hy1, y2, hy2, hy12⟩ := Finset.one_lt_card.mp hy_card
  have hy1S : y1 ∈ S := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy1).1).1
  have hx'_y1 : G.Adj x' y1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy1).1).2
  have hy1_notP : y1 ∉ Pset := (Finset.mem_sdiff.mp hy1).2
  have hy2S : y2 ∈ S := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy2).1).1
  have hx'_y2 : G.Adj x' y2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy2).1).2
  have hy2_notP : y2 ∉ Pset := (Finset.mem_sdiff.mp hy2).2
  have hy1_ne_x' : y1 ≠ x' := (G.ne_of_adj hx'_y1).symm
  have hy2_ne_x' : y2 ≠ x' := (G.ne_of_adj hx'_y2).symm
  have hx'_ne_u : x' ≠ u := (G.ne_of_adj hu_x').symm
  have hy1_ne_u : y1 ≠ u := fun h => hy1_notP (h ▸ hu_Pset)
  let p0 : Fin (k + 3) → V := fun i =>
    if h1 : i.val < k + 1 then p ⟨i.val, h1⟩
    else if i.val = k + 1 then x'
    else y2
  have hp0_path : IsSimplePathIn G S (k + 2) p0 := by
    refine ⟨?_, ?_, ?_⟩
    · intro a b hab
      by_cases ha1 : a.val < k + 1 <;> by_cases hb1 : b.val < k + 1
      · simp only [p0, ha1, hb1, ↓reduceDIte] at hab
        exact Fin.ext (by simpa using congrArg Fin.val (hp_inj hab))
      · simp only [p0, ha1, hb1, ↓reduceDIte] at hab
        by_cases hb2 : b.val = k + 1
        · simp only [hb2, ↓reduceIte] at hab
          exact False.elim (hx'_notP (Finset.mem_image.mpr ⟨⟨a.val, ha1⟩, Finset.mem_univ _, hab⟩))
        · simp only [hb2, ↓reduceIte] at hab
          exact False.elim (hy2_notP (Finset.mem_image.mpr ⟨⟨a.val, ha1⟩, Finset.mem_univ _, hab⟩))
      · simp only [p0, ha1, hb1, ↓reduceDIte] at hab
        by_cases ha2 : a.val = k + 1
        · simp only [ha2, ↓reduceIte] at hab
          exact False.elim (hx'_notP (Finset.mem_image.mpr ⟨⟨b.val, hb1⟩, Finset.mem_univ _, hab.symm⟩))
        · simp only [ha2, ↓reduceIte] at hab
          exact False.elim (hy2_notP (Finset.mem_image.mpr ⟨⟨b.val, hb1⟩, Finset.mem_univ _, hab.symm⟩))
      · simp only [p0, ha1, hb1, ↓reduceDIte] at hab
        by_cases ha2 : a.val = k + 1 <;> by_cases hb2 : b.val = k + 1
        · exact Fin.ext (by omega)
        · simp only [ha2, hb2, ↓reduceIte] at hab
          exact False.elim (hy2_ne_x' hab.symm)
        · simp only [ha2, hb2, ↓reduceIte] at hab
          exact False.elim (hy2_ne_x' hab)
        · exact Fin.ext (by omega)
    · intro i
      by_cases h1 : i.val < k + 1
      · simp only [p0, h1, ↓reduceDIte]; exact hp_mem _
      · simp only [p0, h1, ↓reduceDIte]
        by_cases h2 : i.val = k + 1
        · simp only [h2, ↓reduceIte]; exact hx'S
        · simp only [h2, ↓reduceIte]; exact hy2S
    · intro i hi
      by_cases h1 : i + 1 < k + 1
      · have h0 : i < k + 1 := by omega
        simp only [p0, h0, h1, ↓reduceDIte]
        exact hp_adj i h1
      · by_cases h2 : i + 1 = k + 1
        · have h0 : i < k + 1 := by omega
          have hi_eq : i = k := by omega
          simp only [p0, h0, h1, ↓reduceDIte]
          simp only [h2, ↓reduceIte]
          convert hu_x' using 2
          ext; exact hi_eq
        · have h0 : ¬ i < k + 1 := by omega
          have hi_eq : i = k + 1 := by omega
          have h3 : ¬ (k + 1) + 1 = k + 1 := by omega
          simp only [p0, h0, h1, ↓reduceDIte]
          simp only [hi_eq, h3, ↓reduceIte]
          exact hx'_y2
  have hcol0 : col (p ⟨0, by omega⟩) = col y2 := by
    have h := hL p0 hp0_path
    have h0 : (0 : ℕ) < k + 1 := by omega
    have hL1 : ¬ k + 2 < k + 1 := by omega
    have hL2 : k + 2 ≠ k + 1 := by omega
    simp only [p0, h0, hL1, ↓reduceDIte] at h
    simp only [hL2, ↓reduceIte] at h
    exact h
  let F : Finset V := {u, x', y2}
  have hF_card : F.card ≤ 3 := by
    calc ({u, x', y2} : Finset V).card
        ≤ ({x', y2} : Finset V).card + 1 := Finset.card_insert_le _ _
      _ ≤ ({y2} : Finset V).card + 1 + 1 := by
          have := Finset.card_insert_le x' ({y2} : Finset V); omega
      _ = 3 := by simp
  have hy1F : y1 ∉ F := by
    simp [F, hy1_ne_u, hy1_ne_x', hy12]
  obtain ⟨q, ⟨hq_inj, hq_mem, hq_adj⟩, hq0, hqF⟩ :=
    exists_simple_path_avoid hdeg hy1S hy1F k (by omega)
  have hprepend : ∀ a : V, a ∈ S → a ≠ x' → G.Adj a x' → (∀ i, q i ≠ a) →
      col a = col (q ⟨k, by omega⟩) := by
    intro a haS hax' ha_adj hqa
    let pa : Fin (k + 3) → V := fun i =>
      if i.val = 0 then a
      else if i.val = 1 then x'
      else q ⟨i.val - 2, by omega⟩
    have hpa : IsSimplePathIn G S (k + 2) pa := by
      refine ⟨?_, ?_, ?_⟩
      · intro i j hij
        have hqx' : ∀ t, q t ≠ x' := fun t h => hqF t (by simp [F, h])
        by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
        · exact Fin.ext (by omega)
        · simp only [pa, hi0, hj0, ↓reduceIte] at hij
          by_cases hj1 : j.val = 1
          · simp only [hj1, ↓reduceIte] at hij; exact False.elim (hax' hij)
          · simp only [hj1, ↓reduceIte] at hij; exact False.elim (hqa _ hij.symm)
        · simp only [pa, hi0, hj0, ↓reduceIte] at hij
          by_cases hi1 : i.val = 1
          · simp only [hi1, ↓reduceIte] at hij; exact False.elim (hax' hij.symm)
          · simp only [hi1, ↓reduceIte] at hij; exact False.elim (hqa _ hij)
        · simp only [pa, hi0, hj0, ↓reduceIte] at hij
          by_cases hi1 : i.val = 1 <;> by_cases hj1 : j.val = 1
          · exact Fin.ext (by omega)
          · simp only [hi1, hj1, ↓reduceIte] at hij; exact False.elim (hqx' _ hij.symm)
          · simp only [hi1, hj1, ↓reduceIte] at hij; exact False.elim (hqx' _ hij)
          · simp only [hi1, hj1, ↓reduceIte] at hij
            have hval := congrArg Fin.val (hq_inj hij)
            dsimp at hval
            exact Fin.ext (by omega)
      · intro i
        by_cases hi0 : i.val = 0
        · simp only [pa, hi0, ↓reduceIte]; exact haS
        · simp only [pa, hi0, ↓reduceIte]
          by_cases hi1 : i.val = 1
          · simp only [hi1, ↓reduceIte]; exact hx'S
          · simp only [hi1, ↓reduceIte]; exact hq_mem _
      · intro i hi
        by_cases hi0 : i = 0
        · subst hi0; simp only [pa, ↓reduceIte, Nat.zero_add, one_ne_zero]; exact ha_adj
        · by_cases hi1 : i = 1
          · subst hi1
            have h10 : (1 : ℕ) ≠ 0 := by omega
            have h20 : (1 + 1 : ℕ) ≠ 0 := by omega
            have h21 : (1 + 1 : ℕ) ≠ 1 := by omega
            simp only [pa, h10, h20, h21, ↓reduceIte]
            rw [show (⟨1 + 1 - 2, by omega⟩ : Fin (k + 1)) = ⟨0, by omega⟩ from rfl, hq0]
            exact hx'_y1
          · have h1 : i + 1 ≠ 0 := by omega
            have h2 : i + 1 ≠ 1 := by omega
            simp only [pa, hi0, hi1, h1, h2, ↓reduceIte]
            have := hq_adj (i - 2) (by omega)
            convert this using 2
            ext; dsimp; omega
    have h := hL pa hpa
    have hL0 : k + 2 ≠ 0 := by omega
    have hL1 : k + 2 ≠ 1 := by omega
    simpa [pa, hL0, hL1] using h
  have hcol1 : col u = col (q ⟨k, by omega⟩) :=
    hprepend u huS hx'_ne_u.symm hu_x' (fun i h => hqF i (by simp [F, h]))
  have hcol2 : col y2 = col (q ⟨k, by omega⟩) :=
    hprepend y2 hy2S hy2_ne_x' hx'_y2.symm (fun i h => hqF i (by simp [F, h]))
  exact hcol0.trans (hcol2.trans hcol1.symm)

/-- Auxiliary odd-length sequence `oddLen r = 2 * r + 1` with definitional step `oddLen r + 2`. -/
private def oddLen : ℕ → ℕ
  | 0 => 1
  | r + 1 => oddLen r + 2

private lemma oddLen_eq (r : ℕ) : oddLen r = 2 * r + 1 := by
  induction r with
  | zero => rfl
  | succ r ih => simp [oddLen, ih]; omega

/-- If every simple path in `S` of odd length `oddLen r` has endpoints of the same colour, and
(when `1 ≤ r`) every vertex of `S` has degree `≥ 2 * r + 2` in `S`, then `col` is constant across
every edge of `G` inside `S`. -/
private lemma rainbow_odd_path_edge {V α : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V} (col : V → α) :
    ∀ r : ℕ, (1 ≤ r → ∀ u ∈ S, 2 * r + 2 ≤ (S.filter (G.Adj u)).card) →
      (∀ p, IsSimplePathIn G S (oddLen r) p →
        col (p ⟨0, by rw [oddLen_eq]; omega⟩) = col (p ⟨oddLen r, by omega⟩)) →
      ∀ u ∈ S, ∀ w ∈ S, G.Adj u w → col u = col w := by
  intro r
  induction r with
  | zero =>
    intro _ h1 u huS w hwS huw
    let p : Fin 2 → V := fun i => if i.val = 0 then u else w
    have hp : IsSimplePathIn G S 1 p := by
      refine ⟨?_, ?_, ?_⟩
      · intro a b hab
        fin_cases a <;> fin_cases b <;> simp [p] at hab ⊢
        · exact False.elim (G.ne_of_adj huw hab)
        · exact False.elim (G.ne_of_adj huw hab.symm)
      · intro i; fin_cases i <;> simp [p, huS, hwS]
      · intro i hi
        have hi0 : i = 0 := by omega
        subst hi0; simpa [p] using huw
    simpa [p, oddLen] using h1 p hp
  | succ r ih =>
    intro hdeg hpath
    have hodd : oddLen r = 2 * r + 1 := oddLen_eq r
    have hdeg' : ∀ u ∈ S, oddLen r + 3 ≤ (S.filter (G.Adj u)).card := by
      intro u hu; have := hdeg (by omega) u hu; omega
    have hstep := rainbow_path_step (k := oddLen r) (by omega) hdeg' col hpath
    apply ih
    · intro _ u hu; have := hdeg (by omega) u hu; omega
    · exact hstep

/-- Graph ball of radius `d` around `v` inside a vertex subset `S`. -/
private def ballIn {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (v : V) : ℕ → Finset V
  | 0 => {v}
  | d + 1 => ballIn G S v d ∪ S.filter (fun w => ∃ u ∈ ballIn G S v d, G.Adj u w)

/-- Graph distance layer at exact distance `d` from `v` inside `S`. -/
private def layerIn {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (v : V) : ℕ → Finset V
  | 0 => {v}
  | d + 1 => ballIn G S v (d + 1) \ ballIn G S v d

private lemma ballIn_subset_S {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V} {v : V} (hv : v ∈ S) :
    ∀ d, ballIn G S v d ⊆ S
  | 0 => Finset.singleton_subset_iff.mpr hv
  | d + 1 => Finset.union_subset (ballIn_subset_S hv d) (Finset.filter_subset _ S)

private lemma mem_ballIn_self {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V} {v : V} :
    ∀ d, v ∈ ballIn G S v d
  | 0 => Finset.mem_singleton_self v
  | d + 1 => Finset.mem_union_left _ (mem_ballIn_self d)

private lemma ballIn_mono {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V} {v : V} :
    ∀ {a b}, a ≤ b → ballIn G S v a ⊆ ballIn G S v b := by
  intro a b hab
  induction hab with
  | refl => exact Finset.Subset.rfl
  | step _ ih => exact ih.trans Finset.subset_union_left

private lemma mem_ballIn_succ_of_adj {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V} {v u w : V} {d : ℕ}
    (hu : u ∈ ballIn G S v d) (hw : w ∈ S) (hadj : G.Adj u w) :
    w ∈ ballIn G S v (d + 1) :=
  Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw, u, hu, hadj⟩)

private lemma layerIn_subset_ballIn {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V} {v : V} :
    ∀ d, layerIn G S v d ⊆ ballIn G S v d
  | 0 => Finset.Subset.rfl
  | _ + 1 => Finset.sdiff_subset

private lemma layerIn_subset_S {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V} {v : V} (hv : v ∈ S) (d : ℕ) :
    layerIn G S v d ⊆ S :=
  (layerIn_subset_ballIn d).trans (ballIn_subset_S hv d)

private lemma mem_ballIn_iff_exists_layerIn {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V} {v w : V} :
    ∀ d, w ∈ ballIn G S v d ↔ ∃ i ≤ d, w ∈ layerIn G S v i
  | 0 => by simp [ballIn, layerIn]
  | d + 1 => by
    constructor
    · intro hw
      by_cases hprev : w ∈ ballIn G S v d
      · obtain ⟨i, hi, hwi⟩ := (mem_ballIn_iff_exists_layerIn d).mp hprev
        exact ⟨i, by omega, hwi⟩
      · exact ⟨d + 1, le_rfl, Finset.mem_sdiff.mpr ⟨hw, hprev⟩⟩
    · rintro ⟨i, hi, hwi⟩
      exact ballIn_mono hi (layerIn_subset_ballIn i hwi)

private lemma layerIn_disjoint {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V} {v : V} {i j : ℕ} (hij : i ≠ j) :
    Disjoint (layerIn G S v i) (layerIn G S v j) := by
  wlog hlt : i < j generalizing i j
  · exact (this hij.symm (by omega)).symm
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  rw [Finset.disjoint_left]
  intro w hwi hwj
  have h1 : w ∈ ballIn G S v j' := ballIn_mono (by omega) (layerIn_subset_ballIn i hwi)
  exact (Finset.mem_sdiff.mp hwj).2 h1

private lemma layerIn_adj_dist {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V} {v x y : V} {i j : ℕ} (hv : v ∈ S)
    (hx : x ∈ layerIn G S v i) (hy : y ∈ layerIn G S v j) (hxy : G.Adj x y) :
    i ≤ j + 1 ∧ j ≤ i + 1 := by
  have hxS : x ∈ S := layerIn_subset_S hv i hx
  have hyS : y ∈ S := layerIn_subset_S hv j hy
  constructor
  · by_contra hgt
    have hy_ball : y ∈ ballIn G S v j := layerIn_subset_ballIn j hy
    have hx_ball : x ∈ ballIn G S v (j + 1) := mem_ballIn_succ_of_adj hy_ball hxS hxy.symm
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    exact (Finset.mem_sdiff.mp hx).2 (ballIn_mono (by omega) hx_ball)
  · by_contra hgt
    have hx_ball : x ∈ ballIn G S v i := layerIn_subset_ballIn i hx
    have hy_ball : y ∈ ballIn G S v (i + 1) := mem_ballIn_succ_of_adj hx_ball hyS hxy
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    exact (Finset.mem_sdiff.mp hy).2 (ballIn_mono (by omega) hy_ball)

private lemma exists_parent_in_layer {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V} {v w : V} {d : ℕ}
    (hw : w ∈ layerIn G S v (d + 1)) :
    ∃ u ∈ layerIn G S v d, G.Adj u w := by
  have hw_ball : w ∈ ballIn G S v (d + 1) := (Finset.mem_sdiff.mp hw).1
  have hw_not : w ∉ ballIn G S v d := (Finset.mem_sdiff.mp hw).2
  rcases Finset.mem_union.mp hw_ball with h | h
  · exact False.elim (hw_not h)
  · obtain ⟨hwS, u, hu_ball, huw⟩ := Finset.mem_filter.mp h
    cases d with
    | zero => exact ⟨u, hu_ball, huw⟩
    | succ d' =>
      refine ⟨u, Finset.mem_sdiff.mpr ⟨hu_ball, ?_⟩, huw⟩
      intro hu_prev
      exact hw_not (mem_ballIn_succ_of_adj hu_prev hwS huw)

private lemma ballIn_shift_of_adj {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V} {v u : V} (huS : u ∈ S) (hvu : G.Adj v u) :
    ∀ t, ballIn G S u t ⊆ ballIn G S v (t + 1)
  | 0 => Finset.singleton_subset_iff.mpr (mem_ballIn_succ_of_adj (mem_ballIn_self 0) huS hvu)
  | t + 1 => by
    intro w hw
    rcases Finset.mem_union.mp hw with h | h
    · exact ballIn_mono (by omega) (ballIn_shift_of_adj huS hvu t h)
    · obtain ⟨hwS, x, hx, hxw⟩ := Finset.mem_filter.mp h
      exact mem_ballIn_succ_of_adj (ballIn_shift_of_adj huS hvu t hx) hwS hxw

/-- Any non-`m`-colorable subset `S` contains a minimal non-`m`-colorable subset `T ⊆ S`:
`T` is nonempty, has minimum internal degree `≥ m`, and any edge-constant map on `T` is constant. -/
private lemma exists_min_non_colorable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (m : ℕ) (S : Finset V)
    (hnot : ¬ (G.induce (S : Set V)).Colorable m) :
    ∃ T ⊆ S, T.Nonempty ∧ ¬ (G.induce (T : Set V)).Colorable m ∧
      (∀ u ∈ T, m ≤ (T.filter (G.Adj u)).card) ∧
      (∀ (col : V → V), (∀ u ∈ T, ∀ w ∈ T, G.Adj u w → col u = col w) →
        ∀ u ∈ T, ∀ w ∈ T, col u = col w) := by
  classical
  have hex : ∃ k : ℕ, ∃ T ⊆ S, T.card = k ∧ ¬ (G.induce (T : Set V)).Colorable m :=
    ⟨S.card, S, Finset.Subset.rfl, rfl, hnot⟩
  let k₀ : ℕ := Nat.find hex
  obtain ⟨T, hTS, hTcard, hTnot⟩ := Nat.find_spec hex
  have hmin : ∀ T' ⊆ T, T'.card < T.card → (G.induce (T' : Set V)).Colorable m := by
    intro T' hT'T hlt
    by_contra hT'not
    have := Nat.find_min hex (show T'.card < k₀ by omega)
    exact this ⟨T', hT'T.trans hTS, rfl, hT'not⟩
  have hTne : T.Nonempty := by
    rcases T.eq_empty_or_nonempty with rfl | hne
    · exfalso; apply hTnot
      refine ⟨Coloring.mk (fun x => False.elim (by simpa using x.property)) ?_⟩
      intro x; exact False.elim (by simpa using x.property)
    · exact hne
  have hdeg : ∀ u ∈ T, m ≤ (T.filter (G.Adj u)).card := by
    intro u huT
    by_contra hlt
    push Not at hlt
    let T' : Finset V := T.erase u
    have hT'sub : T' ⊆ T := Finset.erase_subset u T
    have hT'lt : T'.card < T.card := Finset.card_erase_lt_of_mem huT
    obtain ⟨c'⟩ := hmin T' hT'sub hT'lt
    let usedCols : Finset (Fin m) :=
      (T.filter (G.Adj u)).attach.image (fun x =>
        c' ⟨x.val, Finset.mem_erase.mpr
          ⟨(G.ne_of_adj (Finset.mem_filter.mp x.property).2).symm,
            (Finset.mem_filter.mp x.property).1⟩⟩)
    have hused_lt : usedCols.card < m :=
      (Finset.card_image_le).trans_lt (by simpa using hlt)
    have hfree : (Finset.univ \ usedCols).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hsub : (Finset.univ : Finset (Fin m)) ⊆ usedCols :=
        Finset.sdiff_eq_empty_iff_subset.mp hempty
      have hcard := Finset.card_le_card hsub
      simp only [Finset.card_univ, Fintype.card_fin] at hcard
      omega
    obtain ⟨c0, hc0⟩ := hfree
    have hc0_not : c0 ∉ usedCols := (Finset.mem_sdiff.mp hc0).2
    apply hTnot
    refine ⟨Coloring.mk (fun x =>
      if h : x.val = u then c0
      else c' ⟨x.val, Finset.mem_erase.mpr ⟨h, x.property⟩⟩) ?_⟩
    intro a b hab
    change G.Adj a.val b.val at hab
    by_cases ha : a.val = u <;> by_cases hb : b.val = u
    · exact False.elim (G.ne_of_adj (ha ▸ hb ▸ hab) rfl)
    · simp only [ha, hb, ↓reduceDIte]
      intro heq
      apply hc0_not
      have hb_nbr : b.val ∈ T.filter (G.Adj u) :=
        Finset.mem_filter.mpr ⟨b.property, ha ▸ hab⟩
      exact Finset.mem_image.mpr ⟨⟨b.val, hb_nbr⟩, Finset.mem_attach _ _, heq.symm⟩
    · simp only [ha, hb, ↓reduceDIte]
      intro heq
      apply hc0_not
      have ha_nbr : a.val ∈ T.filter (G.Adj u) :=
        Finset.mem_filter.mpr ⟨a.property, (hb ▸ hab).symm⟩
      exact Finset.mem_image.mpr ⟨⟨a.val, ha_nbr⟩, Finset.mem_attach _ _, heq⟩
    · simp only [ha, hb, ↓reduceDIte]
      exact c'.valid hab
  have hconst : ∀ (col : V → V), (∀ u ∈ T, ∀ w ∈ T, G.Adj u w → col u = col w) →
      ∀ u ∈ T, ∀ w ∈ T, col u = col w := by
    intro col hcol u huT w hwT
    by_contra hne
    let T1 : Finset V := T.filter (fun x => col x = col u)
    let T2 : Finset V := T.filter (fun x => col x ≠ col u)
    have hT1_ne : T1.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨huT, rfl⟩⟩
    have hT2_ne : T2.Nonempty := ⟨w, Finset.mem_filter.mpr ⟨hwT, Ne.symm hne⟩⟩
    have hT1_sub : T1 ⊆ T := Finset.filter_subset _ T
    have hT2_sub : T2 ⊆ T := Finset.filter_subset _ T
    have hdisj : Disjoint T1 T2 := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      exact (Finset.mem_filter.mp hx2).2 (Finset.mem_filter.mp hx1).2
    have hunion : T1 ∪ T2 = T := by
      ext x; simp only [T1, T2, Finset.mem_union, Finset.mem_filter]
      by_cases h : col x = col u <;> simp [h]
    have hcards : T1.card + T2.card = T.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hT1_lt : T1.card < T.card := by have := hT2_ne.card_pos; omega
    have hT2_lt : T2.card < T.card := by have := hT1_ne.card_pos; omega
    obtain ⟨c1⟩ := hmin T1 hT1_sub hT1_lt
    obtain ⟨c2⟩ := hmin T2 hT2_sub hT2_lt
    apply hTnot
    refine ⟨Coloring.mk (fun x =>
      if h : col x.val = col u then c1 ⟨x.val, Finset.mem_filter.mpr ⟨x.property, h⟩⟩
      else c2 ⟨x.val, Finset.mem_filter.mpr ⟨x.property, h⟩⟩) ?_⟩
    intro a b hab
    change G.Adj a.val b.val at hab
    have heq_col : col a.val = col b.val := hcol a.val a.property b.val b.property hab
    by_cases ha : col a.val = col u
    · have hb : col b.val = col u := heq_col.symm.trans ha
      simp only [ha, hb, ↓reduceDIte]
      exact c1.valid hab
    · have hb : col b.val ≠ col u := fun h => ha (heq_col.trans h)
      simp only [ha, hb, ↓reduceDIte]
      exact c2.valid hab
  exact ⟨T, hTS, hTne, hTnot, hdeg, hconst⟩

/-- **Erdős–Faudree–Rousseau–Schelp (1978):** In a `C_{2n+1}`-free graph `G`, for every vertex
`v ∈ S` and every `1 ≤ i ≤ n`, the induced subgraph on distance layer `layerIn G S v i` is
`(2n - 1)`-colorable. -/
private lemma efrs_layer_colorable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n : ℕ} (hn : 1 ≤ n)
    (hno : ¬ (cycleGraph (2 * n + 1)).IsContained G) (S : Finset V) :
    ∀ i : ℕ, 1 ≤ i → i ≤ n → ∀ v ∈ S,
      (G.induce (layerIn G S v i : Set V)).Colorable (2 * n - 1) := by
  intro i
  induction i with
  | zero => intro h1; omega
  | succ i' ih =>
    intro _ hi_le v hvS
    by_cases hi0 : i' = 0
    · subst hi0
      by_contra hnot
      obtain ⟨T, hTsub, hTne, _, hTdeg, _⟩ := exists_min_non_colorable (2 * n - 1) _ hnot
      have hTadj : ∀ u ∈ T, G.Adj v u := by
        intro u hu
        obtain ⟨w, hw0, hwu⟩ := exists_parent_in_layer (hTsub hu)
        have : w = v := Finset.mem_singleton.mp hw0
        exact this ▸ hwu
      obtain ⟨u, huT, hule⟩ := nbr_degenerate_of_no_odd_cycle hn hno v T hTadj T Finset.Subset.rfl hTne
      have := hTdeg u huT
      omega
    · have hi1 : 1 ≤ i' := by omega
      have hi'_lt : i' ≤ n := by omega
      by_contra hnot
      obtain ⟨T, hTsub, hTne, hTnot, hTdeg, hTconst⟩ :=
        exists_min_non_colorable (2 * n - 1) _ hnot
      classical
      let parent : V → V := fun w =>
        if h : ∃ d : ℕ, w ∈ layerIn G S v (d + 1) then
          Classical.choose (exists_parent_in_layer (Classical.choose_spec h))
        else w
      have hparent_spec : ∀ d : ℕ, ∀ w ∈ layerIn G S v (d + 1),
          parent w ∈ layerIn G S v d ∧ G.Adj (parent w) w := by
        intro d w hw
        have hex : ∃ d' : ℕ, w ∈ layerIn G S v (d' + 1) := ⟨d, hw⟩
        have hd_eq : Classical.choose hex = d := by
          by_contra hne
          have hdisj := layerIn_disjoint (G := G) (S := S) (v := v)
            (show Classical.choose hex + 1 ≠ d + 1 by omega)
          exact Finset.disjoint_left.mp hdisj (Classical.choose_spec hex) hw
        have hspec := Classical.choose_spec (exists_parent_in_layer (Classical.choose_spec hex))
        simp only [parent, hex, ↓reduceDIte]
        refine ⟨?_, hspec.2⟩
        rw [← hd_eq]
        exact hspec.1
      have hiter_layer : ∀ x ∈ layerIn G S v (i' + 1), ∀ t ≤ i' + 1,
          parent^[t] x ∈ layerIn G S v (i' + 1 - t) := by
        intro x hx t
        induction t with
        | zero => intro _; simpa using hx
        | succ t iht =>
          intro ht
          have hprev := iht (by omega)
          have hsub : i' + 1 - t = (i' - t) + 1 := by omega
          rw [hsub] at hprev
          rw [Function.iterate_succ_apply']
          have := (hparent_spec (i' - t) _ hprev).1
          convert this using 2
          omega
      have hiter_adj : ∀ x ∈ layerIn G S v (i' + 1), ∀ t < i' + 1,
          G.Adj (parent^[t + 1] x) (parent^[t] x) := by
        intro x hx t ht
        have hprev := hiter_layer x hx t (by omega)
        have hsub : i' + 1 - t = (i' - t) + 1 := by omega
        rw [hsub] at hprev
        rw [Function.iterate_succ_apply']
        exact (hparent_spec (i' - t) _ hprev).2
      have hiter_root : ∀ x ∈ layerIn G S v (i' + 1), parent^[i' + 1] x = v := by
        intro x hx
        have h := hiter_layer x hx (i' + 1) le_rfl
        simp only [Nat.sub_self, layerIn, Finset.mem_singleton] at h
        exact h
      let anc : V → V := fun x => parent^[i'] x
      have hanc_layer1 : ∀ x ∈ layerIn G S v (i' + 1), anc x ∈ layerIn G S v 1 := by
        intro x hx
        have h := hiter_layer x hx i' (by omega)
        simpa [anc] using h
      have hanc_adj_v : ∀ x ∈ layerIn G S v (i' + 1), G.Adj v (anc x) := by
        intro x hx
        have h := hiter_adj x hx i' (by omega)
        rw [hiter_root x hx] at h
        exact h
      let r : ℕ := n - (i' + 1)
      let L : ℕ := oddLen r
      have hL_val : L = 2 * r + 1 := oddLen_eq r
      have hL_eq : L + 2 * (i' + 1) = 2 * n + 1 := by omega
      have hno_rainbow : ∀ p, IsSimplePathIn G T L p →
          anc (p ⟨0, by rw [hL_val]; omega⟩) = anc (p ⟨L, by omega⟩) := by
        intro p ⟨hp_inj, hp_mem, hp_adj⟩
        by_contra hanc_ne
        let x : V := p ⟨0, by rw [hL_val]; omega⟩
        let y : V := p ⟨L, by omega⟩
        have hxL : x ∈ layerIn G S v (i' + 1) := hTsub (hp_mem ⟨0, by rw [hL_val]; omega⟩)
        have hyL : y ∈ layerIn G S v (i' + 1) := hTsub (hp_mem ⟨L, by omega⟩)
        let f : Fin (2 * n + 1) → V := fun k =>
          if h1 : k.val ≤ L then p ⟨k.val, by omega⟩
          else if k.val < L + (i' + 1) then parent^[k.val - L] y
          else if k.val = L + (i' + 1) then v
          else parent^[2 * n + 1 - k.val] x
        let distIdx : Fin (2 * n + 1) → ℕ := fun k =>
          if k.val ≤ L then i' + 1
          else if k.val < L + (i' + 1) then L + i' + 1 - k.val
          else if k.val = L + (i' + 1) then 0
          else k.val - (L + i' + 1)
        have hf_in_dist : ∀ k, f k ∈ layerIn G S v (distIdx k) := by
          intro k
          by_cases h1 : k.val ≤ L
          · simp only [f, distIdx, h1, ↓reduceDIte, ↓reduceIte]
            exact hTsub (hp_mem _)
          · simp only [f, distIdx, h1, ↓reduceDIte, ↓reduceIte]
            by_cases h2 : k.val < L + (i' + 1)
            · simp only [h2, ↓reduceIte]
              have := hiter_layer y hyL (k.val - L) (by omega)
              convert this using 2; omega
            · simp only [h2, ↓reduceIte]
              by_cases h3 : k.val = L + (i' + 1)
              · simp only [h3, ↓reduceIte, layerIn, Finset.mem_singleton]
              · simp only [h3, ↓reduceIte]
                have := hiter_layer x hxL (2 * n + 1 - k.val) (by omega)
                convert this using 2; omega
        have hf_dist_eq : ∀ a b, f a = f b → distIdx a = distIdx b := by
          intro a b hab
          by_contra hne
          exact Finset.disjoint_left.mp (layerIn_disjoint hne) (hf_in_dist a) (hab ▸ hf_in_dist b)
        apply hno
        refine cycleGraph_isContained_of_seq (by omega) f ?_ ?_
        · intro a b hab
          have hdeq := hf_dist_eq a b hab
          by_cases ha1 : a.val ≤ L <;> by_cases hb1 : b.val ≤ L
          · simp only [f, ha1, hb1, ↓reduceDIte] at hab
            exact Fin.ext (by simpa using congrArg Fin.val (hp_inj hab))
          · exfalso
            simp only [distIdx, ha1, hb1, ↓reduceIte] at hdeq
            split_ifs at hdeq <;> omega
          · exfalso
            simp only [distIdx, ha1, hb1, ↓reduceIte] at hdeq
            split_ifs at hdeq <;> omega
          · simp only [distIdx, ha1, hb1, ↓reduceIte] at hdeq
            simp only [f, ha1, hb1, ↓reduceDIte] at hab
            by_cases ha2 : a.val < L + (i' + 1) <;> by_cases hb2 : b.val < L + (i' + 1)
            · simp only [ha2, hb2, ↓reduceIte] at hdeq
              exact Fin.ext (by omega)
            · simp only [ha2, hb2, ↓reduceIte] at hdeq hab
              by_cases hb3 : b.val = L + (i' + 1)
              · simp only [hb3, ↓reduceIte] at hdeq; omega
              · exfalso
                simp only [hb3, ↓reduceIte] at hdeq hab
                have happly := congrArg (parent^[i' - (a.val - L)]) hab
                rw [← Function.iterate_add_apply, ← Function.iterate_add_apply] at happly
                have h1 : i' - (a.val - L) + (a.val - L) = i' := by omega
                have h2 : i' - (a.val - L) + (2 * n + 1 - b.val) = i' := by omega
                rw [h1, h2] at happly
                exact hanc_ne happly.symm
            · simp only [ha2, hb2, ↓reduceIte] at hdeq hab
              by_cases ha3 : a.val = L + (i' + 1)
              · simp only [ha3, ↓reduceIte] at hdeq; omega
              · exfalso
                simp only [ha3, ↓reduceIte] at hdeq hab
                have happly := congrArg (parent^[i' - (b.val - L)]) hab
                rw [← Function.iterate_add_apply, ← Function.iterate_add_apply] at happly
                have h1 : i' - (b.val - L) + (2 * n + 1 - a.val) = i' := by omega
                have h2 : i' - (b.val - L) + (b.val - L) = i' := by omega
                rw [h1, h2] at happly
                exact hanc_ne happly
            · simp only [ha2, hb2, ↓reduceIte] at hdeq
              by_cases ha3 : a.val = L + (i' + 1) <;> by_cases hb3 : b.val = L + (i' + 1)
              · exact Fin.ext (by omega)
              · simp only [ha3, hb3, ↓reduceIte] at hdeq; omega
              · simp only [ha3, hb3, ↓reduceIte] at hdeq; omega
              · simp only [ha3, hb3, ↓reduceIte] at hdeq
                exact Fin.ext (by omega)
        · intro k
          by_cases hk_last : k.val = 2 * n
          · have hlast : k = Fin.last (2 * n) := Fin.ext hk_last
            have hk1 : (k + 1).val = 0 := by
              simp only [Fin.val_add_one, hlast, ↓reduceIte]
            have h1 : ¬ k.val ≤ L := by omega
            have h2 : ¬ k.val < L + (i' + 1) := by omega
            have h3 : k.val ≠ L + (i' + 1) := by omega
            have h4 : (k + 1).val ≤ L := by omega
            simp only [f, h1, h4, ↓reduceDIte]
            simp only [h2, h3, ↓reduceIte]
            have hidx : 2 * n + 1 - k.val = 1 := by omega
            rw [hidx]
            have hadj0 := hiter_adj x hxL 0 (by omega)
            simpa [x, hk1] using hadj0
          · have hnotlast : k ≠ Fin.last (2 * n) := by
              intro hlast; have := congrArg Fin.val hlast; simp at this; omega
            have hk1 : (k + 1).val = k.val + 1 := by
              simp only [Fin.val_add_one, hnotlast, ↓reduceIte]
            by_cases h1 : k.val < L
            · have ha : k.val ≤ L := by omega
              have hb : (k + 1).val ≤ L := by omega
              simp only [f, ha, hb, ↓reduceDIte]
              have := hp_adj k.val (by omega)
              convert this using 2
              ext; exact hk1
            · by_cases h2 : k.val = L
              · have ha : k.val ≤ L := by omega
                have hb1 : ¬ (k + 1).val ≤ L := by omega
                have hb2 : (k + 1).val < L + (i' + 1) := by omega
                simp only [f, ha, hb1, ↓reduceDIte]
                simp only [hb2, ↓reduceIte]
                have hdiff : (k + 1).val - L = 1 := by omega
                rw [hdiff]
                have hadj0 := hiter_adj y hyL 0 (by omega)
                have hpy : p ⟨k.val, by omega⟩ = y := by simp [y, h2]
                rw [hpy]
                exact hadj0.symm
              · by_cases h3 : k.val + 1 < L + (i' + 1)
                · have ha1 : ¬ k.val ≤ L := by omega
                  have ha2 : k.val < L + (i' + 1) := by omega
                  have hb1 : ¬ (k + 1).val ≤ L := by omega
                  have hb2 : (k + 1).val < L + (i' + 1) := by omega
                  simp only [f, ha1, hb1, ↓reduceDIte]
                  simp only [ha2, hb2, ↓reduceIte]
                  have hdiff : (k + 1).val - L = (k.val - L) + 1 := by omega
                  rw [hdiff]
                  exact (hiter_adj y hyL (k.val - L) (by omega)).symm
                · by_cases h4 : k.val + 1 = L + (i' + 1)
                  · have ha1 : ¬ k.val ≤ L := by omega
                    have ha2 : k.val < L + (i' + 1) := by omega
                    have hb1 : ¬ (k + 1).val ≤ L := by omega
                    have hb2 : ¬ (k + 1).val < L + (i' + 1) := by omega
                    have hb3 : (k + 1).val = L + (i' + 1) := by omega
                    simp only [f, ha1, hb1, ↓reduceDIte]
                    simp only [ha2, hb2, ↓reduceIte]
                    simp only [hb3, ↓reduceIte]
                    have hdiff : k.val - L = i' := by omega
                    rw [hdiff]
                    exact (hanc_adj_v y hyL).symm
                  · by_cases h5 : k.val = L + (i' + 1)
                    · have ha1 : ¬ k.val ≤ L := by omega
                      have ha2 : ¬ k.val < L + (i' + 1) := by omega
                      have hb1 : ¬ (k + 1).val ≤ L := by omega
                      have hb2 : ¬ (k + 1).val < L + (i' + 1) := by omega
                      have hb3 : (k + 1).val ≠ L + (i' + 1) := by omega
                      simp only [f, ha1, hb1, ↓reduceDIte]
                      simp only [ha2, hb2, ↓reduceIte]
                      simp only [h5, hb3, ↓reduceIte]
                      have hdiff : 2 * n + 1 - (k + 1).val = i' := by omega
                      rw [hdiff]
                      exact hanc_adj_v x hxL
                    · have ha1 : ¬ k.val ≤ L := by omega
                      have ha2 : ¬ k.val < L + (i' + 1) := by omega
                      have ha3 : k.val ≠ L + (i' + 1) := by omega
                      have hb1 : ¬ (k + 1).val ≤ L := by omega
                      have hb2 : ¬ (k + 1).val < L + (i' + 1) := by omega
                      have hb3 : (k + 1).val ≠ L + (i' + 1) := by omega
                      simp only [f, ha1, hb1, ↓reduceDIte]
                      simp only [ha2, hb2, ↓reduceIte]
                      simp only [ha3, hb3, ↓reduceIte]
                      have hdiff : 2 * n + 1 - k.val = (2 * n + 1 - (k + 1).val) + 1 := by omega
                      rw [hdiff]
                      exact hiter_adj x hxL (2 * n + 1 - (k + 1).val) (by omega)
      have hanc_edge : ∀ u ∈ T, ∀ w ∈ T, G.Adj u w → anc u = anc w := by
        apply rainbow_odd_path_edge anc r
        · intro _ u huT
          have := hTdeg u huT
          omega
        · exact hno_rainbow
      obtain ⟨x₀, hx₀T⟩ := hTne
      let u₀ : V := anc x₀
      have hu₀_layer1 : u₀ ∈ layerIn G S v 1 := hanc_layer1 x₀ (hTsub hx₀T)
      have hu₀S : u₀ ∈ S := layerIn_subset_S hvS 1 hu₀_layer1
      have hv_u₀ : G.Adj v u₀ := hanc_adj_v x₀ (hTsub hx₀T)
      have hT_in_u₀ : T ⊆ layerIn G S u₀ i' := by
        intro x hxT
        have hxL : x ∈ layerIn G S v (i' + 1) := hTsub hxT
        have hanc_x : anc x = u₀ := hTconst anc hanc_edge x hxT x₀ hx₀T
        have hwalk : ∀ t ≤ i', parent^[i' - t] x ∈ ballIn G S u₀ t := by
          intro t
          induction t with
          | zero =>
            intro _
            simp only [Nat.sub_zero]
            exact Finset.mem_singleton.mpr hanc_x
          | succ t iht =>
            intro ht
            have hprev := iht (by omega)
            have hadj := hiter_adj x hxL (i' - (t + 1)) (by omega)
            have hstep : i' - (t + 1) + 1 = i' - t := by omega
            rw [hstep] at hadj
            have hmemS : parent^[i' - (t + 1)] x ∈ S :=
              layerIn_subset_S hvS _ (hiter_layer x hxL (i' - (t + 1)) (by omega))
            exact mem_ballIn_succ_of_adj hprev hmemS hadj
        have hx_ball : x ∈ ballIn G S u₀ i' := by simpa using hwalk i' le_rfl
        cases i' with
        | zero => omega
        | succ i'' =>
          refine Finset.mem_sdiff.mpr ⟨hx_ball, ?_⟩
          intro hx_prev
          have hshift := ballIn_shift_of_adj hu₀S hv_u₀ i'' hx_prev
          exact (Finset.mem_sdiff.mp hxL).2 hshift
      obtain ⟨cu₀⟩ := ih hi1 hi'_lt u₀ hu₀S
      apply hTnot
      refine ⟨Coloring.mk (fun x => cu₀ ⟨x.val, hT_in_u₀ x.property⟩) ?_⟩
      intro a b hab
      exact cu₀.valid hab

/-- Combining even and odd distance layers gives a `(4n - 2)`-colouring of `ballIn G S v n`. -/
private lemma efrs_ball_colorable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n : ℕ} (hn : 1 ≤ n)
    (hno : ¬ (cycleGraph (2 * n + 1)).IsContained G) (S : Finset V) (v : V) (hvS : v ∈ S) :
    (G.induce (ballIn G S v n : Set V)).Colorable (4 * n - 2) := by
  classical
  have hcol_layer : ∀ i : ℕ, ∃ c : V → Fin (2 * n - 1),
      i ≤ n → ∀ x ∈ layerIn G S v i, ∀ y ∈ layerIn G S v i, G.Adj x y → c x ≠ c y := by
    intro i
    by_cases hi0 : i = 0
    · subst hi0
      refine ⟨fun _ => ⟨0, by omega⟩, fun _ x hx y hy hxy => ?_⟩
      rw [layerIn, Finset.mem_singleton] at hx hy
      exact False.elim (G.ne_of_adj (hx ▸ hy ▸ hxy) rfl)
    · by_cases hin : i ≤ n
      · obtain ⟨c⟩ := efrs_layer_colorable hn hno S i (by omega) hin v hvS
        refine ⟨fun x => if hx : x ∈ layerIn G S v i then c ⟨x, hx⟩ else ⟨0, by omega⟩, ?_⟩
        intro _ x hx y hy hxy
        simp only [hx, hy, ↓reduceDIte]
        exact c.valid hxy
      · exact ⟨fun _ => ⟨0, by omega⟩, fun h => False.elim (hin h)⟩
  choose colLayer hcolLayer using hcol_layer
  have hidx_ex : ∀ x : ↥(ballIn G S v n : Set V), ∃ i ≤ n, x.val ∈ layerIn G S v i := fun x =>
    (mem_ballIn_iff_exists_layerIn n).mp x.property
  let idx : ↥(ballIn G S v n : Set V) → ℕ := fun x => Classical.choose (hidx_ex x)
  have hidx_le : ∀ x, idx x ≤ n := fun x => (Classical.choose_spec (hidx_ex x)).1
  have hidx_mem : ∀ x, x.val ∈ layerIn G S v (idx x) := fun x => (Classical.choose_spec (hidx_ex x)).2
  refine ⟨Coloring.mk (fun x =>
    if idx x % 2 = 0 then ⟨(colLayer (idx x) x.val).val, by omega⟩
    else ⟨(2 * n - 1) + (colLayer (idx x) x.val).val, by
      have := (colLayer (idx x) x.val).isLt; omega⟩) ?_⟩
  intro a b hab
  change G.Adj a.val b.val at hab
  have hdist := layerIn_adj_dist hvS (hidx_mem a) (hidx_mem b) hab
  by_cases heq : idx a = idx b
  · have hneq := hcolLayer (idx a) (hidx_le a) a.val (hidx_mem a) b.val (heq ▸ hidx_mem b) hab
    have hval_ne : (colLayer (idx a) a.val).val ≠ (colLayer (idx a) b.val).val :=
      fun h => hneq (Fin.ext h)
    by_cases hp : idx a % 2 = 0
    · simp only [← heq, hp, ↓reduceIte, ne_eq, Fin.mk.injEq]
      exact hval_ne
    · simp only [← heq, hp, ↓reduceIte, ne_eq, Fin.mk.injEq]
      omega
  · have hpar : idx a % 2 ≠ idx b % 2 := by omega
    by_cases hp : idx a % 2 = 0
    · have hp' : ¬ idx b % 2 = 0 := fun h => hpar (hp.trans h.symm)
      simp only [hp, hp', ↓reduceIte, ne_eq, Fin.mk.injEq]
      have := (colLayer (idx a) a.val).isLt; omega
    · have hp' : idx b % 2 = 0 := by omega
      simp only [hp, hp', ↓reduceIte, ne_eq, Fin.mk.injEq]
      have := (colLayer (idx b) b.val).isLt; omega

/-- Averaging over a finite colouring: if `B` is `χ`-colorable, then for any vertex weights
`w : V → ℝ`, there exists an independent set `I ⊆ B` with `∑ u ∈ B, w u ≤ χ * ∑ u ∈ I, w u`. -/
private lemma exists_indep_heavy {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {B : Finset V} {χ : ℕ} (hχ : 1 ≤ χ)
    (hcol : (G.induce (B : Set V)).Colorable χ) (w : V → ℝ) :
    ∃ I ⊆ B, (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) ∧
      ∑ u ∈ B, w u ≤ (χ : ℝ) * ∑ u ∈ I, w u := by
  classical
  obtain ⟨c⟩ := hcol
  let part : Fin χ → Finset V := fun j =>
    B.filter (fun u => ∃ hu : u ∈ B, c ⟨u, hu⟩ = j)
  have hpart_sub : ∀ j, part j ⊆ B := fun j => Finset.filter_subset _ B
  have hpart_indep : ∀ j, ∀ x ∈ part j, ∀ y ∈ part j, ¬ G.Adj x y := by
    intro j x hx y hy hxy
    obtain ⟨hxB, _, hcx⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyB, _, hcy⟩ := Finset.mem_filter.mp hy
    exact c.valid (show (G.induce (B : Set V)).Adj ⟨x, hxB⟩ ⟨y, hyB⟩ from hxy) (hcx.trans hcy.symm)
  have hpart_disj : ((Finset.univ : Finset (Fin χ)) : Set (Fin χ)).PairwiseDisjoint part := by
    intro j1 _ j2 _ hne
    change Disjoint (part j1) (part j2)
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    obtain ⟨_, _, hc1⟩ := Finset.mem_filter.mp hu1
    obtain ⟨_, _, hc2⟩ := Finset.mem_filter.mp hu2
    exact hne (hc1.symm.trans hc2)
  have hpart_union : (Finset.univ : Finset (Fin χ)).biUnion part = B := by
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, part, Finset.mem_filter]
    constructor
    · rintro ⟨_, huB, _⟩; exact huB
    · intro huB; exact ⟨c ⟨u, huB⟩, huB, huB, rfl⟩
  have hsum_eq : ∑ u ∈ B, w u = ∑ j : Fin χ, ∑ u ∈ part j, w u := by
    rw [← hpart_union, Finset.sum_biUnion hpart_disj]
  have hne : (Finset.univ : Finset (Fin χ)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hex : ∃ j : Fin χ, ∑ u ∈ B, w u ≤ (χ : ℝ) * ∑ u ∈ part j, w u := by
    by_contra hall
    push Not at hall
    have hlt : ∑ j : Fin χ, (χ : ℝ) * ∑ u ∈ part j, w u <
        ∑ _j : Fin χ, (∑ u ∈ B, w u) :=
      Finset.sum_lt_sum_of_nonempty hne (fun j _ => hall j)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum, ← hsum_eq] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨j, hj⟩ := hex
  exact ⟨part j, hpart_sub j, hpart_indep j, hj⟩

/-- **ACJMR Lemma 2.1 (2026):** Weight-sum bound `∑ v ∈ S, A⁻¹ ^ colDeg(S, v) ≤ 1` for every
vertex subset `S` in a `k`-edge-colouring of `K_N` avoiding monochromatic `C_{2n+1}`, where
`A = (4n - 2) * k^(1/n)`. -/
private lemma acjmr_weight_le_one {N n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (C : TopEdgeLabeling (Fin N) (Fin k))
    (hno : ∀ c : Fin k, ¬ (cycleGraph (2 * n + 1)).IsContained (C.labelGraph c)) :
    let A : ℝ := (4 * n - 2 : ℝ) * (k : ℝ) ^ ((1 : ℝ) / (n : ℝ))
    let colDeg : Finset (Fin N) → Fin N → ℕ := fun S v =>
      (Finset.univ.filter (fun c : Fin k => ∃ u ∈ S, (C.labelGraph c).Adj v u)).card
    ∀ S : Finset (Fin N), ∑ v ∈ S, (A⁻¹) ^ (colDeg S v) ≤ 1 := by
  intro A colDeg S
  have hχ_ge2 : (2 : ℝ) ≤ (4 * n - 2 : ℝ) := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let ρ : ℝ := (k : ℝ) ^ ((1 : ℝ) / (n : ℝ))
  have hρ_ge1 : (1 : ℝ) ≤ ρ := Real.one_le_rpow hk_ge1 (by positivity)
  have hρ_pos : (0 : ℝ) < ρ := by linarith
  have hA_eq : A = (4 * n - 2 : ℝ) * ρ := rfl
  have hA_ge1 : (1 : ℝ) ≤ A := by nlinarith
  have hA_pos : (0 : ℝ) < A := by linarith
  have hAinv_pos : (0 : ℝ) < A⁻¹ := inv_pos.mpr hA_pos
  have hAinv_le1 : A⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hA_ge1
  have hρ_pow_n : ρ ^ n = (k : ℝ) := by
    simp only [ρ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le, one_div_mul_cancel hn_pos.ne',
      Real.rpow_one]
  have hcolDeg_mono : ∀ {T S : Finset (Fin N)} {v : Fin N}, T ⊆ S → colDeg T v ≤ colDeg S v := by
    intro T S v hTS
    apply Finset.card_le_card
    intro c hc
    obtain ⟨_, u, huT, hadj⟩ := Finset.mem_filter.mp hc
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ c, u, hTS huT, hadj⟩
  have hcolDeg_drop : ∀ {T S : Finset (Fin N)} {v : Fin N} {c : Fin k},
      T ⊆ S → (∃ u ∈ S, (C.labelGraph c).Adj v u) → (∀ u ∈ T, ¬ (C.labelGraph c).Adj v u) →
      colDeg T v + 1 ≤ colDeg S v := by
    intro T S v c hTS hex hnone
    let fT := Finset.univ.filter (fun c' : Fin k => ∃ u ∈ T, (C.labelGraph c').Adj v u)
    let fS := Finset.univ.filter (fun c' : Fin k => ∃ u ∈ S, (C.labelGraph c').Adj v u)
    have hsub : insert c fT ⊆ fS := by
      intro c' hc'
      rcases Finset.mem_insert.mp hc' with rfl | hc'T
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ c', hex⟩
      · obtain ⟨_, u, huT, hadj⟩ := Finset.mem_filter.mp hc'T
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ c', u, hTS huT, hadj⟩
    have hc_not : c ∉ fT := by
      simp only [fT, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
      exact hnone
    have hle := Finset.card_le_card hsub
    simp only [Finset.card_insert_eq_ite, hc_not, ↓reduceIte] at hle
    exact hle
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | h m ih =>
    by_cases hm0 : m = 0
    · have hSe : S = ∅ := Finset.card_eq_zero.mp (hcard.trans hm0)
      subst hSe; simp
    · by_cases hm1 : m = 1
      · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (hcard.trans hm1)
        have hdeg0 : colDeg {v} v = 0 := by
          simp only [colDeg, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro c _ ⟨u, hu, hadj⟩
          have : u = v := Finset.mem_singleton.mp hu
          exact (C.labelGraph c).ne_of_adj (this ▸ hadj) rfl
        simp [hdeg0]
      · by_contra hnot_le
        push Not at hnot_le
        let w : Fin N → ℝ := fun v => (A⁻¹) ^ (colDeg S v)
        have hw_pos : ∀ v, 0 < w v := fun v => pow_pos hAinv_pos _
        have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨v, hvS⟩ := hSne
        let incCols : Finset (Fin k) :=
          Finset.univ.filter (fun c : Fin k => ∃ u ∈ S, (C.labelGraph c).Adj v u)
        have hinc_ne : incCols.Nonempty := by
          have h2 : 1 < S.card := by omega
          obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h2
          by_cases hav : a = v
          · have hbv : v ≠ b := hav ▸ hab
            exact ⟨C.get v b hbv, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, b, hb, (EdgeLabeling.labelGraph_adj v b).mpr ⟨hbv, rfl⟩⟩⟩
          · have hav' : v ≠ a := Ne.symm hav
            exact ⟨C.get v a hav', Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, a, ha, (EdgeLabeling.labelGraph_adj v a).mpr ⟨hav', rfl⟩⟩⟩
        have hinc_le : incCols.card ≤ k :=
          (Finset.card_filter_le _ _).trans (by simp)
        have hsum_B1 : ∑ u ∈ S, w u ≤
            ∑ c ∈ incCols, ∑ u ∈ ballIn (C.labelGraph c) S v 1, w u := by
          have hB1_eq : ∀ c ∈ incCols,
              ∑ u ∈ ballIn (C.labelGraph c) S v 1, w u =
                w v + ∑ u ∈ S.filter ((C.labelGraph c).Adj v), w u := by
            intro c _
            have heq : ballIn (C.labelGraph c) S v 1 =
                insert v (S.filter ((C.labelGraph c).Adj v)) := by
              ext u
              simp only [ballIn, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
                Finset.mem_insert, exists_eq_left]
            have hv_not : v ∉ S.filter ((C.labelGraph c).Adj v) := by simp
            rw [heq, Finset.sum_insert hv_not]
          rw [Finset.sum_congr rfl hB1_eq, Finset.sum_add_distrib]
          have hpart_er : S.erase v = incCols.biUnion (fun c => S.filter ((C.labelGraph c).Adj v)) := by
            ext u
            simp only [Finset.mem_erase, Finset.mem_biUnion, Finset.mem_filter, incCols,
              Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hune, huS⟩
              have hvu : (⊤ : SimpleGraph (Fin N)).Adj v u := hune.symm
              have hadj : (C.labelGraph (C.get v u hvu)).Adj v u :=
                (EdgeLabeling.labelGraph_adj v u).mpr ⟨hvu, rfl⟩
              exact ⟨C.get v u hvu, ⟨u, huS, hadj⟩, huS, hadj⟩
            · rintro ⟨c, _, huS, hadj⟩
              exact ⟨((C.labelGraph c).ne_of_adj hadj).symm, huS⟩
          have hdisj_er : (incCols : Set (Fin k)).PairwiseDisjoint
              (fun c => S.filter ((C.labelGraph c).Adj v)) := by
            intro c1 _ c2 _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro u hu1 hu2
            rw [Finset.mem_filter, EdgeLabeling.labelGraph_adj] at hu1 hu2
            obtain ⟨_, _, hc1⟩ := hu1
            obtain ⟨_, _, hc2⟩ := hu2
            exact hne (hc1.symm.trans hc2)
          have hsum_er : ∑ c ∈ incCols, ∑ u ∈ S.filter ((C.labelGraph c).Adj v), w u =
              ∑ u ∈ S.erase v, w u := by
            rw [← Finset.sum_biUnion hdisj_er, ← hpart_er]
          rw [hsum_er, ← Finset.add_sum_erase S w hvS]
          have hcard_ge1 : (1 : ℝ) ≤ (incCols.card : ℝ) := by
            exact_mod_cast hinc_ne.card_pos
          simp only [Finset.sum_const, nsmul_eq_mul]
          nlinarith [hw_pos v]
        have hex_c : ∃ c ∈ incCols,
            ∑ u ∈ S, w u ≤ (k : ℝ) * ∑ u ∈ ballIn (C.labelGraph c) S v 1, w u := by
          have hex_inc : ∃ c ∈ incCols,
              ∑ u ∈ S, w u ≤ (incCols.card : ℝ) * ∑ u ∈ ballIn (C.labelGraph c) S v 1, w u := by
            by_contra hall
            push Not at hall
            have hlt : ∑ c ∈ incCols, (incCols.card : ℝ) * ∑ u ∈ ballIn (C.labelGraph c) S v 1, w u <
                ∑ _c ∈ incCols, (∑ u ∈ S, w u) :=
              Finset.sum_lt_sum_of_nonempty hinc_ne hall
            rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hlt
            have hinc_posR : (0 : ℝ) < (incCols.card : ℝ) := by exact_mod_cast hinc_ne.card_pos
            have : ∑ c ∈ incCols, ∑ u ∈ ballIn (C.labelGraph c) S v 1, w u < ∑ u ∈ S, w u :=
              lt_of_mul_lt_mul_left hlt hinc_posR.le
            linarith
          obtain ⟨c, hc_inc, hc_le⟩ := hex_inc
          refine ⟨c, hc_inc, hc_le.trans ?_⟩
          have hinc_leR : (incCols.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hinc_le
          have hnonneg : 0 ≤ ∑ u ∈ ballIn (C.labelGraph c) S v 1, w u :=
            Finset.sum_nonneg (fun _ _ => (hw_pos _).le)
          exact mul_le_mul_of_nonneg_right hinc_leR hnonneg
        obtain ⟨c, hc_inc, hc_B1⟩ := hex_c
        let Gc := C.labelGraph c
        let B : ℕ → Finset (Fin N) := ballIn Gc S v
        have hB_sub : ∀ d, B d ⊆ S := ballIn_subset_S hvS
        obtain ⟨_, x₀, hx₀S, hvx₀⟩ := Finset.mem_filter.mp hc_inc
        have hv_B1 : v ∈ B 1 := mem_ballIn_self 1
        have hx₀_B1 : x₀ ∈ B 1 := mem_ballIn_succ_of_adj (mem_ballIn_self 0) hx₀S hvx₀
        have hB_has_nbr : ∀ d, ∀ u ∈ B d, ∃ y ∈ S, Gc.Adj u y := by
          intro d u hu
          by_cases huv : u = v
          · exact ⟨x₀, hx₀S, huv ▸ hvx₀⟩
          · obtain ⟨i, _, hui⟩ := (mem_ballIn_iff_exists_layerIn d).mp hu
            cases i with
            | zero => exact False.elim (huv (Finset.mem_singleton.mp hui))
            | succ i' =>
              obtain ⟨y, hy, hyu⟩ := exists_parent_in_layer hui
              exact ⟨y, layerIn_subset_S hvS i' hy, hyu.symm⟩
        have hBn_col : (Gc.induce (B n : Set (Fin N))).Colorable (4 * n - 2) :=
          efrs_ball_colorable hn (hno c) S v hvS
        have hgrow : ∀ j, 1 ≤ j → j + 1 ≤ n →
            ρ * ∑ u ∈ B j, w u ≤ ∑ u ∈ B (j + 1), w u := by
          intro j hj1 hjn
          have hBj_col : (Gc.induce (B j : Set (Fin N))).Colorable (4 * n - 2) := by
            obtain ⟨col⟩ := hBn_col
            exact ⟨Coloring.mk (fun x => col ⟨x.val, ballIn_mono (by omega) x.property⟩)
              (fun h => col.valid h)⟩
          obtain ⟨I, hIBj, hI_indep, hI_heavy⟩ :=
            exists_indep_heavy (by omega : 1 ≤ 4 * n - 2) hBj_col w
          let W : Finset (Fin N) := I ∪ (S \ B (j + 1))
          have hdisj_W : Disjoint I (S \ B (j + 1)) := by
            rw [Finset.disjoint_left]
            intro u huI huS
            exact (Finset.mem_sdiff.mp huS).2 (ballIn_mono (by omega) (hIBj huI))
          have hW_sub : W ⊆ S :=
            Finset.union_subset (hIBj.trans (hB_sub j)) Finset.sdiff_subset
          have hW_lt : W.card < m := by
            rw [← hcard]
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_of_subset hW_sub]
            by_cases hvI : v ∈ I
            · refine ⟨x₀, hx₀S, ?_⟩
              intro hx₀W
              rcases Finset.mem_union.mp hx₀W with hx₀I | hx₀out
              · exact hI_indep v hvI x₀ hx₀I hvx₀
              · exact (Finset.mem_sdiff.mp hx₀out).2 (ballIn_mono (by omega) hx₀_B1)
            · refine ⟨v, hvS, ?_⟩
              intro hvW
              rcases Finset.mem_union.mp hvW with hvI' | hvout
              · exact hvI hvI'
              · exact (Finset.mem_sdiff.mp hvout).2 (ballIn_mono (by omega) hv_B1)
          have hIH_W := ih W.card hW_lt W rfl
          have hI_no_W : ∀ u ∈ I, ∀ y ∈ W, ¬ Gc.Adj u y := by
            intro u huI y hyW huy
            rcases Finset.mem_union.mp hyW with hyI | hyout
            · exact hI_indep u huI y hyI huy
            · have hyS : y ∈ S := (Finset.mem_sdiff.mp hyout).1
              have hyB : y ∈ B (j + 1) := mem_ballIn_succ_of_adj (hIBj huI) hyS huy
              exact (Finset.mem_sdiff.mp hyout).2 hyB
          have hI_sum : A * ∑ u ∈ I, w u ≤ ∑ u ∈ I, (A⁻¹) ^ (colDeg W u) := by
            rw [Finset.mul_sum]
            apply Finset.sum_le_sum
            intro u huI
            have hdrop : colDeg W u + 1 ≤ colDeg S u :=
              hcolDeg_drop hW_sub (hB_has_nbr j u (hIBj huI)) (hI_no_W u huI)
            calc A * (A⁻¹) ^ (colDeg S u)
                ≤ A * (A⁻¹) ^ (colDeg W u + 1) :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hAinv_pos.le hAinv_le1 hdrop) hA_pos.le
              _ = (A * A⁻¹) * (A⁻¹) ^ (colDeg W u) := by rw [pow_succ']; ring
              _ = (A⁻¹) ^ (colDeg W u) := by rw [mul_inv_cancel₀ hA_pos.ne', one_mul]
          have hrest_sum : ∑ u ∈ S \ B (j + 1), w u ≤
              ∑ u ∈ S \ B (j + 1), (A⁻¹) ^ (colDeg W u) := by
            apply Finset.sum_le_sum
            intro u _
            exact pow_le_pow_of_le_one hAinv_pos.le hAinv_le1 (hcolDeg_mono hW_sub)
          have hW_sum : A * ∑ u ∈ I, w u + ∑ u ∈ S \ B (j + 1), w u ≤ 1 := by
            have := Finset.sum_union hdisj_W (f := fun u => (A⁻¹) ^ (colDeg W u))
            linarith
          have hS_split : ∑ u ∈ S, w u =
              ∑ u ∈ B (j + 1), w u + ∑ u ∈ S \ B (j + 1), w u := by
            rw [← Finset.sum_union disjoint_sdiff_self_right,
              Finset.union_sdiff_of_subset (hB_sub (j + 1))]
          have hAI_le : A * ∑ u ∈ I, w u ≤ ∑ u ∈ B (j + 1), w u := by linarith
          have hχ_cast : ((4 * n - 2 : ℕ) : ℝ) = (4 * n - 2 : ℝ) := by
            have : 2 ≤ 4 * n := by omega
            rw [Nat.cast_sub this]; push_cast; ring
          rw [hχ_cast] at hI_heavy
          calc ρ * ∑ u ∈ B j, w u
              ≤ ρ * ((4 * n - 2 : ℝ) * ∑ u ∈ I, w u) := mul_le_mul_of_nonneg_left hI_heavy hρ_pos.le
            _ = A * ∑ u ∈ I, w u := by rw [hA_eq]; ring
            _ ≤ ∑ u ∈ B (j + 1), w u := hAI_le
        have hiter : ∀ t, 1 + t ≤ n → ρ ^ t * ∑ u ∈ B 1, w u ≤ ∑ u ∈ B (1 + t), w u := by
          intro t
          induction t with
          | zero => intro _; simp
          | succ t iht =>
            intro ht
            have h1 := iht (by omega)
            have h2 := hgrow (1 + t) (by omega) (by omega)
            calc ρ ^ (t + 1) * ∑ u ∈ B 1, w u
                = ρ * (ρ ^ t * ∑ u ∈ B 1, w u) := by rw [pow_succ']; ring
              _ ≤ ρ * ∑ u ∈ B (1 + t), w u := mul_le_mul_of_nonneg_left h1 hρ_pos.le
              _ ≤ ∑ u ∈ B (1 + (t + 1)), w u := by simpa [Nat.add_assoc] using h2
        have hB1_to_Bn : ρ ^ (n - 1) * ∑ u ∈ B 1, w u ≤ ∑ u ∈ B n, w u := by
          have := hiter (n - 1) (by omega)
          have hadd : 1 + (n - 1) = n := by omega
          simpa [hadd] using this
        obtain ⟨In, hIn_sub, hIn_indep, hIn_heavy⟩ :=
          exists_indep_heavy (by omega : 1 ≤ 4 * n - 2) hBn_col w
        have hIn_subS : In ⊆ S := hIn_sub.trans (hB_sub n)
        have hIn_lt : In.card < m := by
          rw [← hcard]
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset hIn_subS]
          by_cases hvI : v ∈ In
          · exact ⟨x₀, hx₀S, fun hx₀I => hIn_indep v hvI x₀ hx₀I hvx₀⟩
          · exact ⟨v, hvS, hvI⟩
        have hIH_In := ih In.card hIn_lt In rfl
        have hIn_sum : A * ∑ u ∈ In, w u ≤ 1 := by
          have hstep : A * ∑ u ∈ In, w u ≤ ∑ u ∈ In, (A⁻¹) ^ (colDeg In u) := by
            rw [Finset.mul_sum]
            apply Finset.sum_le_sum
            intro u huI
            have hdrop : colDeg In u + 1 ≤ colDeg S u :=
              hcolDeg_drop hIn_subS (hB_has_nbr n u (hIn_sub huI)) (hIn_indep u huI)
            calc A * (A⁻¹) ^ (colDeg S u)
                ≤ A * (A⁻¹) ^ (colDeg In u + 1) :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hAinv_pos.le hAinv_le1 hdrop) hA_pos.le
              _ = (A * A⁻¹) * (A⁻¹) ^ (colDeg In u) := by rw [pow_succ']; ring
              _ = (A⁻¹) ^ (colDeg In u) := by rw [mul_inv_cancel₀ hA_pos.ne', one_mul]
          exact hstep.trans hIH_In
        have hχ_cast : ((4 * n - 2 : ℕ) : ℝ) = (4 * n - 2 : ℝ) := by
          have : 2 ≤ 4 * n := by omega
          rw [Nat.cast_sub this]; push_cast; ring
        rw [hχ_cast] at hIn_heavy
        have hBn_le : ρ * ∑ u ∈ B n, w u ≤ 1 := by
          calc ρ * ∑ u ∈ B n, w u
              ≤ ρ * ((4 * n - 2 : ℝ) * ∑ u ∈ In, w u) :=
                mul_le_mul_of_nonneg_left hIn_heavy hρ_pos.le
            _ = A * ∑ u ∈ In, w u := by rw [hA_eq]; ring
            _ ≤ 1 := hIn_sum
        have hpow_split : (k : ℝ) = ρ * ρ ^ (n - 1) := by
          rw [← hρ_pow_n, ← pow_succ', show n - 1 + 1 = n by omega]
        have hfinal : ∑ u ∈ S, w u ≤ 1 := by
          calc ∑ u ∈ S, w u
              ≤ (k : ℝ) * ∑ u ∈ B 1, w u := hc_B1
            _ = ρ * (ρ ^ (n - 1) * ∑ u ∈ B 1, w u) := by rw [hpow_split]; ring
            _ ≤ ρ * ∑ u ∈ B n, w u := mul_le_mul_of_nonneg_left hB1_to_Bn hρ_pos.le
            _ ≤ 1 := hBn_le
        linarith

theorem erdos_554.variants.acjmr :
    ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, 1 ≤ k →
      (multicolourGraphRamsey k (cycleGraph (2 * n + 1)) : ℝ) ≤
        (4 * n - 2 : ℝ) ^ k * (k : ℝ) ^ ((k : ℝ) / n) + 1 := by
  intro n hn k hk
  let B : ℝ := (4 * n - 2 : ℝ) ^ k * (k : ℝ) ^ ((k : ℝ) / (n : ℝ))
  have hχ_pos : (0 : ℝ) < (4 * n - 2 : ℝ) := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hB_nonneg : 0 ≤ B := by positivity
  let M : ℕ := Nat.floor B + 1
  have hM_mem : M ∈ {N : ℕ | ∀ C : TopEdgeLabeling (Fin N) (Fin k),
      ∃ i, (cycleGraph (2 * n + 1)).IsContained (C.labelGraph i)} := by
    intro C
    by_contra hno
    have hno' : ∀ c : Fin k, ¬ (cycleGraph (2 * n + 1)).IsContained (C.labelGraph c) :=
      fun c hc => hno ⟨c, hc⟩
    have hw := acjmr_weight_le_one hn hk C hno' Finset.univ
    let A : ℝ := (4 * n - 2 : ℝ) * (k : ℝ) ^ ((1 : ℝ) / (n : ℝ))
    have hA_ge1 : (1 : ℝ) ≤ A := by
      have h1 : (2 : ℝ) ≤ (4 * n - 2 : ℝ) := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have h2 : (1 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / (n : ℝ)) :=
        Real.one_le_rpow (by exact_mod_cast hk) (by positivity)
      nlinarith
    have hA_pos : (0 : ℝ) < A := by linarith
    have hAinv_pos : (0 : ℝ) < A⁻¹ := inv_pos.mpr hA_pos
    have hAinv_le1 : A⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hA_ge1
    have hlow : (M : ℝ) * (A⁻¹) ^ k ≤ 1 := by
      calc (M : ℝ) * (A⁻¹) ^ k
          = ∑ _v : Fin M, (A⁻¹) ^ k := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ∑ v : Fin M, (A⁻¹) ^ (Finset.univ.filter
              (fun c : Fin k => ∃ u ∈ (Finset.univ : Finset (Fin M)),
                (C.labelGraph c).Adj v u)).card := by
            apply Finset.sum_le_sum
            intro v _
            apply pow_le_pow_of_le_one hAinv_pos.le hAinv_le1
            exact (Finset.card_filter_le _ _).trans
              (by simp only [Finset.card_univ, Fintype.card_fin, le_refl])
        _ ≤ 1 := hw
    have hAk : A ^ k = B := by
      simp only [A, B, mul_pow]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le, one_div_mul_eq_div]
    have hM_le_B : (M : ℝ) ≤ B := by
      have hmul := mul_le_mul_of_nonneg_right hlow (pow_nonneg hA_pos.le k)
      rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hA_pos.ne', one_pow, mul_one, one_mul, hAk] at hmul
      exact hmul
    have hlt : B < (M : ℝ) := by
      simpa [M, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one B
    linarith
  have hramsey_le : multicolourGraphRamsey k (cycleGraph (2 * n + 1)) ≤ M :=
    Nat.sInf_le hM_mem
  have hramsey_leR : (multicolourGraphRamsey k (cycleGraph (2 * n + 1)) : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast hramsey_le
  have hM_le : (M : ℝ) ≤ B + 1 := by
    have := Nat.floor_le hB_nonneg
    simp only [M, Nat.cast_add, Nat.cast_one]
    linarith
  exact hramsey_leR.trans hM_le

end ACJMR

section DayJohnson

/-- Standard separation in `{1, ..., 2k}`: `|a - b| ∈ {k, k + 1}`. -/
private def bhSep (k a b : ℕ) : Prop :=
  (a + k = b) ∨ (a + (k + 1) = b) ∨ (b + k = a) ∨ (b + (k + 1) = a)

/-- Skew separation in `{1, ..., 2k}`: `bhSigma0 k a` and `bhSigma1 k b` are `(k + 1)`-separated. -/
private def bhSkew (k a b : ℕ) : Prop :=
  (a ≤ k ∧ k < b ∧ (a + (k - 1) = b ∨ a + k = b)) ∨
  (b + (k + 1) = a ∨ b + (k + 2) = a)

private def bhSigma0 (k t : ℕ) : ℕ := if t ≤ k then t else t + 1
private def bhSigma1 (k t : ℕ) : ℕ := if t ≤ k then t + 1 else t + 2

private lemma bhSep_symm {k a b : ℕ} (h : bhSep k a b) : bhSep k b a := by
  unfold bhSep at *; omega

private lemma bhSigma0_bounds {k t : ℕ} (h1 : 1 ≤ t) (h2 : t ≤ 2 * k) :
    1 ≤ bhSigma0 k t ∧ bhSigma0 k t ≤ 2 * (k + 1) := by
  unfold bhSigma0; split_ifs <;> omega

private lemma bhSigma1_bounds {k t : ℕ} (h1 : 1 ≤ t) (h2 : t ≤ 2 * k) :
    1 ≤ bhSigma1 k t ∧ bhSigma1 k t ≤ 2 * (k + 1) := by
  unfold bhSigma1; split_ifs <;> omega

private lemma bhSep_sigma0 {k a b : ℕ} (ha1 : 1 ≤ a) (ha2 : a ≤ 2 * k)
    (hb1 : 1 ≤ b) (hb2 : b ≤ 2 * k) (h : bhSep k a b) :
    bhSep (k + 1) (bhSigma0 k a) (bhSigma0 k b) := by
  unfold bhSep bhSigma0 at *; split_ifs <;> omega

private lemma bhSep_sigma1 {k a b : ℕ} (ha1 : 1 ≤ a) (ha2 : a ≤ 2 * k)
    (hb1 : 1 ≤ b) (hb2 : b ≤ 2 * k) (h : bhSep k a b) :
    bhSep (k + 1) (bhSigma1 k a) (bhSigma1 k b) := by
  unfold bhSep bhSigma1 at *; split_ifs <;> omega

private lemma bhSkew_to_sep {k a b : ℕ} (hk : 1 ≤ k) (ha1 : 1 ≤ a) (ha2 : a ≤ 2 * k)
    (hb1 : 1 ≤ b) (hb2 : b ≤ 2 * k) (h : bhSkew k a b) :
    bhSep (k + 1) (bhSigma0 k a) (bhSigma1 k b) := by
  unfold bhSkew bhSep bhSigma0 bhSigma1 at *; split_ifs <;> omega

private lemma bhSkew_sigma0 {k a b : ℕ} (hk : 1 ≤ k) (ha1 : 1 ≤ a) (ha2 : a ≤ 2 * k)
    (hb1 : 1 ≤ b) (hb2 : b ≤ 2 * k) (h : bhSkew k a b) :
    bhSkew (k + 1) (bhSigma0 k a) (bhSigma0 k b) := by
  unfold bhSkew bhSigma0 at *; split_ifs <;> omega

private lemma bhSkew_sigma1 {k a b : ℕ} (hk : 1 ≤ k) (ha1 : 1 ≤ a) (ha2 : a ≤ 2 * k)
    (hb1 : 1 ≤ b) (hb2 : b ≤ 2 * k) (h : bhSkew k a b) :
    bhSkew (k + 1) (bhSigma1 k a) (bhSigma1 k b) := by
  unfold bhSkew bhSigma1 at *; split_ifs <;> omega

private lemma bhSep_to_skew {k a b : ℕ} (hk : 1 ≤ k) (ha1 : 1 ≤ a) (ha2 : a ≤ 2 * k)
    (hb1 : 1 ≤ b) (hb2 : b ≤ 2 * k) (h : bhSep k a b) :
    bhSkew (k + 1) (bhSigma1 k a) (bhSigma0 k b) := by
  unfold bhSep bhSkew bhSigma0 bhSigma1 at *; split_ifs <;> omega

private def vecSep {d : ℕ} (k : ℕ) (x y : Fin d → ℕ) : Prop :=
  ∃ j : Fin d, bhSep k (x j) (y j)

private def vecSkew {d : ℕ} (k : ℕ) (x y : Fin d → ℕ) : Prop :=
  ∃ j : Fin d, bhSkew k (x j) (y j)

/-- **Bohman–Holzman (2003) inductive doubling theorem:**
For every `k ≥ 1`, letting `d = 2^(k - 1)`, there exist `2^d` vectors in `{1, ..., 2k}^d`
split into two halves (`false` = `A0`, `true` = `A1`) hitting `k + 1` and `k` respectively,
pairwise `k`-separated, with `A1` `k`-skew-separated from `A0`. -/
private lemma bohman_holzman_ind :
    ∀ k : ℕ, 1 ≤ k →
      ∃ (P : Bool → Fin (2 ^ (2 ^ (k - 1) - 1)) → Fin (2 ^ (k - 1)) → ℕ),
        (∀ b i j, 1 ≤ P b i j ∧ P b i j ≤ 2 * k) ∧
        (∀ i, ∃ j, P false i j = k + 1) ∧
        (∀ i, ∃ j, P true i j = k) ∧
        (∀ b1 i1 b2 i2, (b1, i1) ≠ (b2, i2) → vecSep k (P b1 i1) (P b2 i2)) ∧
        (∀ i1 i2, vecSkew k (P true i1) (P false i2)) := by
  intro k hk
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
  clear hk
  induction r with
  | zero =>
    refine ⟨fun b _ _ => if b then 1 else 2, ?_, ?_, ?_, ?_, ?_⟩
    · intro b _ _; cases b <;> simp
    · intro _; exact ⟨⟨0, by simp⟩, rfl⟩
    · intro _; exact ⟨⟨0, by simp⟩, rfl⟩
    · intro b1 i1 b2 i2 hne
      have hi1 : i1 = i2 := by
        apply Fin.ext
        have h1 := i1.isLt; have h2 := i2.isLt; simp at h1 h2; omega
      have hbne : b1 ≠ b2 := fun hb => hne (Prod.ext hb hi1)
      refine ⟨⟨0, by simp⟩, ?_⟩
      cases b1 <;> cases b2 <;> simp_all [bhSep]
    · intro _ _
      exact ⟨⟨0, by simp⟩, Or.inl ⟨by simp, by simp, Or.inr (by simp)⟩⟩
  | succ r ih =>
    let k : ℕ := r + 1
    let d : ℕ := 2 ^ r
    have hd_pos : 1 ≤ d := Nat.one_le_pow r 2 (by omega)
    have h2d : 2 ^ (r + 1) = d + d := by simp only [d, pow_succ, mul_two]
    have hpow_half : 2 ^ (2 ^ (r + 1) - 1) = (2 * 2 ^ (d - 1)) * 2 ^ (d - 1) := by
      have h1 : 2 ^ (r + 1) - 1 = d + (d - 1) := by omega
      have h2 : d = 1 + (d - 1) := by omega
      calc 2 ^ (2 ^ (r + 1) - 1) = 2 ^ (d + (d - 1)) := by rw [h1]
        _ = 2 ^ d * 2 ^ (d - 1) := pow_add 2 d (d - 1)
        _ = 2 ^ (1 + (d - 1)) * 2 ^ (d - 1) := by conv_lhs => arg 1; rw [h2]
        _ = (2 * 2 ^ (d - 1)) * 2 ^ (d - 1) := by rw [pow_add, pow_one]
    obtain ⟨P, hbounds, hhit0, hhit1, hsep, hskew⟩ := ih
    let eIdx : Fin (2 ^ (2 ^ (r + 1) - 1)) ≃ (Bool × Fin (2 ^ (d - 1))) × Fin (2 ^ (d - 1)) :=
      (finEquivOfEq hpow_half).trans
        (finProdFinEquiv.symm.trans
          (Equiv.prodCongr
            ((finProdFinEquiv (m := 2) (n := 2 ^ (d - 1))).symm.trans
              (Equiv.prodCongr finTwoEquiv (Equiv.refl _)))
            (Equiv.refl _)))
    let eCoord : Fin (2 ^ (r + 1)) ≃ Fin d ⊕ Fin d :=
      (finEquivOfEq h2d).trans finSumFinEquiv.symm
    let sig : Bool → ℕ → ℕ := fun b t => if b then bhSigma1 k t else bhSigma0 k t
    let Q : Bool → Fin (2 ^ (2 ^ (r + 1) - 1)) → Fin (2 ^ (r + 1)) → ℕ := fun by_ idx j =>
      let ((bx, ix), iy) := eIdx idx
      match eCoord j with
      | Sum.inl j1 => sig by_ (P bx ix j1)
      | Sum.inr j2 => sig (!bx) (P by_ iy j2)
    have hQ_inl : ∀ by_ idx j1,
        Q by_ idx (eCoord.symm (Sum.inl j1)) =
          sig by_ (P (eIdx idx).1.1 (eIdx idx).1.2 j1) := by
      intro by_ idx j1; simp [Q]
    have hQ_inr : ∀ by_ idx j2,
        Q by_ idx (eCoord.symm (Sum.inr j2)) =
          sig (!(eIdx idx).1.1) (P by_ (eIdx idx).2 j2) := by
      intro by_ idx j2; simp [Q]
    refine ⟨Q, ?_, ?_, ?_, ?_, ?_⟩
    · intro by_ idx j
      simp only [Q]
      cases eCoord j with
      | inl j1 =>
        have hb := hbounds (eIdx idx).1.1 (eIdx idx).1.2 j1
        cases by_
        · exact bhSigma0_bounds hb.1 hb.2
        · exact bhSigma1_bounds hb.1 hb.2
      | inr j2 =>
        have hb := hbounds by_ (eIdx idx).2 j2
        cases !(eIdx idx).1.1
        · exact bhSigma0_bounds hb.1 hb.2
        · exact bhSigma1_bounds hb.1 hb.2
    · intro idx
      cases hbx : (eIdx idx).1.1
      · obtain ⟨j1, hj1⟩ := hhit0 (eIdx idx).1.2
        refine ⟨eCoord.symm (Sum.inl j1), ?_⟩
        rw [hQ_inl, hbx, hj1]
        simp [sig, bhSigma0, k]
      · obtain ⟨j2, hj2⟩ := hhit0 (eIdx idx).2
        refine ⟨eCoord.symm (Sum.inr j2), ?_⟩
        rw [hQ_inr, hbx, hj2]
        simp [sig, bhSigma0, k]
    · intro idx
      cases hbx : (eIdx idx).1.1
      · obtain ⟨j2, hj2⟩ := hhit1 (eIdx idx).2
        refine ⟨eCoord.symm (Sum.inr j2), ?_⟩
        rw [hQ_inr, hbx, hj2]
        simp [sig, bhSigma1, k]
      · obtain ⟨j1, hj1⟩ := hhit1 (eIdx idx).1.2
        refine ⟨eCoord.symm (Sum.inl j1), ?_⟩
        rw [hQ_inl, hbx, hj1]
        simp [sig, bhSigma1, k]
    · intro by1 idx1 by2 idx2 hne
      rcases h1 : eIdx idx1 with ⟨⟨bx1, ix1⟩, iy1⟩
      rcases h2 : eIdx idx2 with ⟨⟨bx2, ix2⟩, iy2⟩
      have hspec_ne : (by1, ((bx1, ix1), iy1)) ≠ (by2, ((bx2, ix2), iy2)) := by
        intro heq
        apply hne
        have hby : by1 = by2 := congrArg Prod.fst heq
        have hidx : eIdx idx1 = eIdx idx2 := by rw [h1, h2]; exact congrArg Prod.snd heq
        exact Prod.ext hby (eIdx.injective hidx)
      by_cases hby : by1 = by2
      · subst hby
        by_cases hx : (bx1, ix1) = (bx2, ix2)
        · have hiy : iy1 ≠ iy2 := fun h => hspec_ne (by simp [hx, h])
          obtain ⟨j2, hj2⟩ := hsep by1 iy1 by1 iy2 (by simp [hiy])
          refine ⟨eCoord.symm (Sum.inr j2), ?_⟩
          rw [hQ_inr, hQ_inr, h1, h2]
          have hbx_eq : bx1 = bx2 := congrArg Prod.fst hx
          rw [hbx_eq]
          have hb1 := hbounds by1 iy1 j2
          have hb2 := hbounds by1 iy2 j2
          cases !bx2
          · exact bhSep_sigma0 hb1.1 hb1.2 hb2.1 hb2.2 hj2
          · exact bhSep_sigma1 hb1.1 hb1.2 hb2.1 hb2.2 hj2
        · obtain ⟨j1, hj1⟩ := hsep bx1 ix1 bx2 ix2 hx
          refine ⟨eCoord.symm (Sum.inl j1), ?_⟩
          rw [hQ_inl, hQ_inl, h1, h2]
          have hb1 := hbounds bx1 ix1 j1
          have hb2 := hbounds bx2 ix2 j1
          cases by1
          · exact bhSep_sigma0 hb1.1 hb1.2 hb2.1 hb2.2 hj1
          · exact bhSep_sigma1 hb1.1 hb1.2 hb2.1 hb2.2 hj1
      · by_cases hbx : bx1 = bx2
        · obtain ⟨j2, hj2⟩ := hsep by1 iy1 by2 iy2 (by simp [hby])
          refine ⟨eCoord.symm (Sum.inr j2), ?_⟩
          rw [hQ_inr, hQ_inr, h1, h2, hbx]
          have hb1 := hbounds by1 iy1 j2
          have hb2 := hbounds by2 iy2 j2
          cases !bx2
          · exact bhSep_sigma0 hb1.1 hb1.2 hb2.1 hb2.2 hj2
          · exact bhSep_sigma1 hb1.1 hb1.2 hb2.1 hb2.2 hj2
        · cases by1 <;> cases by2 <;> try exact False.elim (hby rfl)
          · cases bx1 <;> cases bx2 <;> try exact False.elim (hbx rfl)
            · obtain ⟨j2, hj2⟩ := hskew iy2 iy1
              refine ⟨eCoord.symm (Sum.inr j2), ?_⟩
              rw [hQ_inr, hQ_inr, h1, h2]
              have hb1 := hbounds true iy2 j2
              have hb2 := hbounds false iy1 j2
              exact bhSep_symm (bhSkew_to_sep (by omega) hb1.1 hb1.2 hb2.1 hb2.2 hj2)
            · obtain ⟨j1, hj1⟩ := hskew ix1 ix2
              refine ⟨eCoord.symm (Sum.inl j1), ?_⟩
              rw [hQ_inl, hQ_inl, h1, h2]
              have hb1 := hbounds true ix1 j1
              have hb2 := hbounds false ix2 j1
              exact bhSkew_to_sep (by omega) hb1.1 hb1.2 hb2.1 hb2.2 hj1
          · cases bx1 <;> cases bx2 <;> try exact False.elim (hbx rfl)
            · obtain ⟨j1, hj1⟩ := hskew ix2 ix1
              refine ⟨eCoord.symm (Sum.inl j1), ?_⟩
              rw [hQ_inl, hQ_inl, h1, h2]
              have hb1 := hbounds true ix2 j1
              have hb2 := hbounds false ix1 j1
              exact bhSep_symm (bhSkew_to_sep (by omega) hb1.1 hb1.2 hb2.1 hb2.2 hj1)
            · obtain ⟨j2, hj2⟩ := hskew iy1 iy2
              refine ⟨eCoord.symm (Sum.inr j2), ?_⟩
              rw [hQ_inr, hQ_inr, h1, h2]
              have hb1 := hbounds true iy1 j2
              have hb2 := hbounds false iy2 j2
              exact bhSkew_to_sep (by omega) hb1.1 hb1.2 hb2.1 hb2.2 hj2
    · intro idx1 idx2
      rcases h1 : eIdx idx1 with ⟨⟨bx1, ix1⟩, iy1⟩
      rcases h2 : eIdx idx2 with ⟨⟨bx2, ix2⟩, iy2⟩
      by_cases hx : (bx1, ix1) = (bx2, ix2)
      · obtain ⟨j2, hj2⟩ := hskew iy1 iy2
        refine ⟨eCoord.symm (Sum.inr j2), ?_⟩
        rw [hQ_inr, hQ_inr, h1, h2]
        have hbx_eq : bx1 = bx2 := congrArg Prod.fst hx
        rw [hbx_eq]
        have hb1 := hbounds true iy1 j2
        have hb2 := hbounds false iy2 j2
        cases !bx2
        · exact bhSkew_sigma0 (by omega) hb1.1 hb1.2 hb2.1 hb2.2 hj2
        · exact bhSkew_sigma1 (by omega) hb1.1 hb1.2 hb2.1 hb2.2 hj2
      · obtain ⟨j1, hj1⟩ := hsep bx1 ix1 bx2 ix2 hx
        refine ⟨eCoord.symm (Sum.inl j1), ?_⟩
        rw [hQ_inl, hQ_inl, h1, h2]
        have hb1 := hbounds bx1 ix1 j1
        have hb2 := hbounds bx2 ix2 j1
        exact bhSep_to_skew (by omega) hb1.1 hb1.2 hb2.1 hb2.2 hj1

/-- Adding the origin `(0, ..., 0)` yields `2^m + 1` vectors in `{0, ..., 2n + 2}^m` (with `m = 2^n`)
that are pairwise `(n + 1)`-separated (`bhSep (n + 1)`). -/
private lemma bohman_holzman_base (n : ℕ) :
    let m : ℕ := 2 ^ n
    ∃ pts : Fin (2 ^ m + 1) → Fin m → ℕ,
      (∀ u j, pts u j ≤ 2 * n + 2) ∧
      ∀ u v : Fin (2 ^ m + 1), u ≠ v → ∃ j : Fin m, bhSep (n + 1) (pts u j) (pts v j) := by
  intro m
  have hm_pos : 1 ≤ m := Nat.one_le_pow n 2 (by omega)
  obtain ⟨P, hbounds, hhit0, hhit1, hsep, _⟩ := bohman_holzman_ind (n + 1) (by omega)
  have hcard_eq : 2 ^ m = 2 * 2 ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
  let eNz : Fin (2 ^ m) ≃ Bool × Fin (2 ^ (m - 1)) :=
    (finEquivOfEq hcard_eq).trans
      ((finProdFinEquiv (m := 2) (n := 2 ^ (m - 1))).symm.trans
        (Equiv.prodCongr finTwoEquiv (Equiv.refl _)))
  let pts : Fin (2 ^ m + 1) → Fin m → ℕ := fun u j =>
    if h : u.val = 0 then 0
    else
      let (b, i) := eNz ⟨u.val - 1, by omega⟩
      P b i j
  refine ⟨pts, ?_, ?_⟩
  · intro u j
    by_cases hu : u.val = 0
    · simp only [pts, hu, ↓reduceDIte]; omega
    · simp only [pts, hu, ↓reduceDIte]
      exact (hbounds _ _ j).2
  · intro u v huv
    by_cases hu : u.val = 0 <;> by_cases hv : v.val = 0
    · exact False.elim (huv (Fin.ext (by omega)))
    · simp only [pts, hu, hv, ↓reduceDIte]
      rcases hv_eq : eNz ⟨v.val - 1, by omega⟩ with ⟨b, i⟩
      cases b
      · obtain ⟨j, hj⟩ := hhit0 i
        refine ⟨j, Or.inr (Or.inl ?_)⟩
        dsimp only; omega
      · obtain ⟨j, hj⟩ := hhit1 i
        refine ⟨j, Or.inl ?_⟩
        dsimp only; omega
    · simp only [pts, hu, hv, ↓reduceDIte]
      rcases hu_eq : eNz ⟨u.val - 1, by omega⟩ with ⟨b, i⟩
      cases b
      · obtain ⟨j, hj⟩ := hhit0 i
        refine ⟨j, Or.inr (Or.inr (Or.inr ?_))⟩
        dsimp only; omega
      · obtain ⟨j, hj⟩ := hhit1 i
        refine ⟨j, Or.inr (Or.inr (Or.inl ?_))⟩
        dsimp only; omega
    · simp only [pts, hu, hv, ↓reduceDIte]
      have hne_nz : (⟨u.val - 1, by omega⟩ : Fin (2 ^ m)) ≠ ⟨v.val - 1, by omega⟩ := by
        intro h; apply huv; apply Fin.ext
        have := congrArg Fin.val h; dsimp at this; omega
      have hpair_ne := eNz.injective.ne hne_nz
      exact hsep _ _ _ _ hpair_ne

/-- A graph admitting a map `g : V → ℕ` such that every edge satisfies `bhSep (n + 1) (g u) (g v)`
cannot contain `cycleGraph (2 * n + 1)`. -/
private lemma not_isContained_odd_cycle_of_bhSep {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (hn : 1 ≤ n) (g : V → ℕ) (hg : ∀ u v, G.Adj u v → bhSep (n + 1) (g u) (g v)) :
    ¬ (cycleGraph (2 * n + 1)).IsContained G := by
  rintro ⟨cp⟩
  let step : Fin (2 * n + 1) → ℤ := fun i =>
    if g (cp (i + 1)) = g (cp i) + (n + 1) ∨ g (cp i) = g (cp (i + 1)) + (n + 2) then 1 else -1
  have hstep_mod : ∀ i : Fin (2 * n + 1),
      ((step i : ℤ) : ZMod (2 * n + 3)) =
        (-2 : ZMod (2 * n + 3)) * (((g (cp (i + 1)) : ℤ) : ZMod (2 * n + 3)) -
          ((g (cp i) : ℤ) : ZMod (2 * n + 3))) := by
    intro i
    have hadj_c : (cycleGraph (2 * n + 1)).Adj i (i + 1) := by
      rw [cycleGraph_adj']
      right
      have hsub : (i + 1) - i = (1 : Fin (2 * n + 1)) := add_sub_cancel_left i 1
      rw [hsub]
      simp [Nat.mod_eq_of_lt (by omega : 1 < 2 * n + 1)]
    have hsep : bhSep (n + 1) (g (cp i)) (g (cp (i + 1))) := hg _ _ (cp.toHom.map_adj hadj_c)
    have hmod_zero : ((2 * n + 3 : ℤ) : ZMod (2 * n + 3)) = 0 := by
      norm_cast; exact ZMod.natCast_self (2 * n + 3)
    unfold bhSep at hsep
    by_cases hcond : g (cp (i + 1)) = g (cp i) + (n + 1) ∨ g (cp i) = g (cp (i + 1)) + (n + 2)
    · simp only [step, hcond, ↓reduceIte, Int.cast_one]
      rcases hcond with h | h
      · have hZ : (g (cp (i + 1)) : ℤ) - (g (cp i) : ℤ) = (n + 1 : ℤ) := by omega
        have hcast : (((g (cp (i + 1)) : ℤ) : ZMod (2 * n + 3)) -
            ((g (cp i) : ℤ) : ZMod (2 * n + 3))) = ((n + 1 : ℤ) : ZMod (2 * n + 3)) := by
          rw [← Int.cast_sub, hZ]
        rw [hcast]
        have hcalc : (-2 : ZMod (2 * n + 3)) * ((n + 1 : ℤ) : ZMod (2 * n + 3)) =
            1 - ((2 * n + 3 : ℤ) : ZMod (2 * n + 3)) := by push_cast; ring
        rw [hcalc, hmod_zero, sub_zero]
      · have hZ : (g (cp (i + 1)) : ℤ) - (g (cp i) : ℤ) = -(n + 2 : ℤ) := by omega
        have hcast : (((g (cp (i + 1)) : ℤ) : ZMod (2 * n + 3)) -
            ((g (cp i) : ℤ) : ZMod (2 * n + 3))) = -((n + 2 : ℤ) : ZMod (2 * n + 3)) := by
          rw [← Int.cast_sub, hZ, Int.cast_neg]
        rw [hcast]
        have hcalc : (-2 : ZMod (2 * n + 3)) * (-((n + 2 : ℤ) : ZMod (2 * n + 3))) =
            1 + ((2 * n + 3 : ℤ) : ZMod (2 * n + 3)) := by push_cast; ring
        rw [hcalc, hmod_zero, add_zero]
    · simp only [step, hcond, ↓reduceIte, Int.cast_neg, Int.cast_one]
      have hother : g (cp (i + 1)) = g (cp i) + (n + 2) ∨ g (cp i) = g (cp (i + 1)) + (n + 1) := by
        omega
      rcases hother with h | h
      · have hZ : (g (cp (i + 1)) : ℤ) - (g (cp i) : ℤ) = (n + 2 : ℤ) := by omega
        have hcast : (((g (cp (i + 1)) : ℤ) : ZMod (2 * n + 3)) -
            ((g (cp i) : ℤ) : ZMod (2 * n + 3))) = ((n + 2 : ℤ) : ZMod (2 * n + 3)) := by
          rw [← Int.cast_sub, hZ]
        rw [hcast]
        have hcalc : (-2 : ZMod (2 * n + 3)) * ((n + 2 : ℤ) : ZMod (2 * n + 3)) =
            -1 - ((2 * n + 3 : ℤ) : ZMod (2 * n + 3)) := by push_cast; ring
        rw [hcalc, hmod_zero, sub_zero]
      · have hZ : (g (cp (i + 1)) : ℤ) - (g (cp i) : ℤ) = -(n + 1 : ℤ) := by omega
        have hcast : (((g (cp (i + 1)) : ℤ) : ZMod (2 * n + 3)) -
            ((g (cp i) : ℤ) : ZMod (2 * n + 3))) = -((n + 1 : ℤ) : ZMod (2 * n + 3)) := by
          rw [← Int.cast_sub, hZ, Int.cast_neg]
        rw [hcast]
        have hcalc : (-2 : ZMod (2 * n + 3)) * (-((n + 1 : ℤ) : ZMod (2 * n + 3))) =
            -1 + ((2 * n + 3 : ℤ) : ZMod (2 * n + 3)) := by push_cast; ring
        rw [hcalc, hmod_zero, add_zero]
  let Ssum : ℤ := ∑ i : Fin (2 * n + 1), step i
  have hsum_zero : (Ssum : ZMod (2 * n + 3)) = 0 := by
    simp only [Ssum, Int.cast_sum]
    rw [Finset.sum_congr rfl (fun i _ => hstep_mod i), ← Finset.mul_sum]
    have htele : ∑ i : Fin (2 * n + 1),
        (((g (cp (i + 1)) : ℤ) : ZMod (2 * n + 3)) - ((g (cp i) : ℤ) : ZMod (2 * n + 3))) = 0 := by
      rw [Finset.sum_sub_distrib]
      have hshift : ∑ i : Fin (2 * n + 1), ((g (cp (i + 1)) : ℤ) : ZMod (2 * n + 3)) =
          ∑ i : Fin (2 * n + 1), ((g (cp i) : ℤ) : ZMod (2 * n + 3)) :=
        Fintype.sum_equiv (Equiv.addRight (1 : Fin (2 * n + 1))) _ _ (fun _ => rfl)
      rw [hshift, sub_self]
    rw [htele, mul_zero]
  have hdvd : ((2 * n + 3 : ℕ) : ℤ) ∣ Ssum :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd Ssum (2 * n + 3)).mp hsum_zero
  have hbound : -((2 * n + 1 : ℕ) : ℤ) ≤ Ssum ∧ Ssum ≤ ((2 * n + 1 : ℕ) : ℤ) := by
    constructor
    · calc -((2 * n + 1 : ℕ) : ℤ) = ∑ _i : Fin (2 * n + 1), (-1 : ℤ) := by simp
        _ ≤ ∑ i : Fin (2 * n + 1), step i := Finset.sum_le_sum (fun i _ => by
            dsimp only [step]; split_ifs <;> omega)
    · calc ∑ i : Fin (2 * n + 1), step i ≤ ∑ _i : Fin (2 * n + 1), (1 : ℤ) :=
            Finset.sum_le_sum (fun i _ => by dsimp only [step]; split_ifs <;> omega)
        _ = ((2 * n + 1 : ℕ) : ℤ) := by simp
  have hodd : Ssum % 2 = 1 := by
    have hmod2 : ∀ i : Fin (2 * n + 1), (step i : ZMod 2) = 1 := by
      intro i; dsimp only [step]; split_ifs <;> decide
    have hz2 : (Ssum : ZMod 2) = 1 := by
      simp only [Ssum, Int.cast_sum]
      rw [Finset.sum_congr rfl (fun i _ => hmod2 i)]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have : ((2 * n + 1 : ℕ) : ZMod 2) = 1 := by
        push_cast
        have h2 : (2 : ZMod 2) = 0 := rfl
        rw [h2]; simp
      exact this
    have hnot_even : ¬ (2 : ℤ) ∣ Ssum := by
      intro h2
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd Ssum 2).mpr h2
      rw [hz2] at this
      exact one_ne_zero this
    omega
  obtain ⟨q, hq⟩ := hdvd
  push_cast at hbound hq
  have hq0 : q = 0 := by nlinarith
  subst hq0
  omega

/-- Explicit Day–Johnson colouring on `2n * 2^r * (2^m + 1)^q` vertices using `1 + r + q * m`
colours (`m = 2^n`) avoiding monochromatic `C_{2n+1}`. -/
private lemma exists_day_johnson_coloring {n q r N : ℕ} (hn : 1 ≤ n)
    (hN : N ≤ (2 * n) * 2 ^ r * (2 ^ (2 ^ n) + 1) ^ q) :
    ∃ C : TopEdgeLabeling (Fin N) (Fin (1 + r + q * 2 ^ n)),
      ∀ i, ¬ (cycleGraph (2 * n + 1)).IsContained (C.labelGraph i) := by
  classical
  let m : ℕ := 2 ^ n
  let M : ℕ := 2 ^ m + 1
  let k : ℕ := 1 + r + q * m
  have hm_pos : 1 ≤ m := Nat.one_le_pow n 2 (by omega)
  obtain ⟨pts, _, hpts_sep⟩ := bohman_holzman_base n
  let sepCoord : ∀ x y : Fin M, x ≠ y → Fin m := fun x y hxy =>
    ⟨Nat.find (show ∃ j : ℕ, ∃ hj : j < m, bhSep (n + 1) (pts x ⟨j, hj⟩) (pts y ⟨j, hj⟩) from by
        obtain ⟨j, hj⟩ := hpts_sep x y hxy; exact ⟨j.val, j.isLt, hj⟩),
      (Nat.find_spec (show ∃ j : ℕ, ∃ hj : j < m, bhSep (n + 1) (pts x ⟨j, hj⟩) (pts y ⟨j, hj⟩) from by
        obtain ⟨j, hj⟩ := hpts_sep x y hxy; exact ⟨j.val, j.isLt, hj⟩)).1⟩
  have hsepCoord_comm : ∀ x y (hxy : x ≠ y), sepCoord y x hxy.symm = sepCoord x y hxy := by
    intro x y hxy
    apply Fin.ext
    simp only [sepCoord]
    congr 1
    ext j
    exact exists_congr (fun _ => ⟨bhSep_symm, bhSep_symm⟩)
  have hsepCoord_spec : ∀ x y (hxy : x ≠ y),
      bhSep (n + 1) (pts x (sepCoord x y hxy)) (pts y (sepCoord x y hxy)) := by
    intro x y hxy
    exact (Nat.find_spec (show ∃ j : ℕ, ∃ hj : j < m, bhSep (n + 1) (pts x ⟨j, hj⟩) (pts y ⟨j, hj⟩) from by
      obtain ⟨j, hj⟩ := hpts_sep x y hxy; exact ⟨j.val, j.isLt, hj⟩)).2
  let Nmax : ℕ := (2 * n) * 2 ^ r * M ^ q
  let eProd : Fin Nmax ≃ Fin (2 * n) × Fin (2 ^ r) × (Fin q → Fin M) :=
    (finProdFinEquiv.symm.trans
      (Equiv.prodCongr finProdFinEquiv.symm (Fintype.equivFinOfCardEq (by simp)).symm)).trans
        (Equiv.prodAssoc _ _ _)
  let enc : Fin N → Fin (2 * n) × Fin (2 ^ r) × (Fin q → Fin M) :=
    fun v => eProd ⟨v.val, lt_of_lt_of_le v.isLt hN⟩
  have henc_inj : Function.Injective enc := by
    intro u v huv
    have h1 := eProd.injective huv
    exact Fin.ext (by simpa using congrArg Fin.val h1)
  let diffQ : ∀ c1 c2 : Fin q → Fin M, c1 ≠ c2 → Fin q := fun c1 c2 hne =>
    ⟨Nat.find (show ∃ t : ℕ, ∃ ht : t < q, c1 ⟨t, ht⟩ ≠ c2 ⟨t, ht⟩ from by
        by_contra hall; push Not at hall; exact hne (funext fun t => hall t.val t.isLt)),
      (Nat.find_spec (show ∃ t : ℕ, ∃ ht : t < q, c1 ⟨t, ht⟩ ≠ c2 ⟨t, ht⟩ from by
        by_contra hall; push Not at hall; exact hne (funext fun t => hall t.val t.isLt))).1⟩
  have hdiffQ_comm : ∀ (c1 c2 : Fin q → Fin M) (hne : c1 ≠ c2),
      diffQ c2 c1 hne.symm = diffQ c1 c2 hne := by
    intro c1 c2 hne
    apply Fin.ext
    simp only [diffQ]
    congr 1
    ext t
    exact exists_congr (fun _ => ne_comm)
  have hdiffQ_spec : ∀ (c1 c2 : Fin q → Fin M) (hne : c1 ≠ c2),
      c1 (diffQ c1 c2 hne) ≠ c2 (diffQ c1 c2 hne) := by
    intro c1 c2 hne
    exact (Nat.find_spec (show ∃ t : ℕ, ∃ ht : t < q, c1 ⟨t, ht⟩ ≠ c2 ⟨t, ht⟩ from by
      by_contra hall; push Not at hall; exact hne (funext fun t => hall t.val t.isLt))).2
  let f : ∀ u v : Fin N, (⊤ : SimpleGraph (Fin N)).Adj u v → Fin k := fun u v _ =>
    if hc : (enc u).2.2 = (enc v).2.2 then
      if hb : (enc u).2.1.val = (enc v).2.1.val then
        ⟨0, by dsimp only [k]; omega⟩
      else
        ⟨1 + (diffBit (enc u).2.1.val (enc v).2.1.val (enc u).2.1.isLt (enc v).2.1.isLt hb).val, by
          have := (diffBit (enc u).2.1.val (enc v).2.1.val (enc u).2.1.isLt (enc v).2.1.isLt hb).isLt
          dsimp only [k]; omega⟩
    else
      let t := diffQ (enc u).2.2 (enc v).2.2 hc
      let j := sepCoord ((enc u).2.2 t) ((enc v).2.2 t) (hdiffQ_spec (enc u).2.2 (enc v).2.2 hc)
      ⟨1 + r + t.val * m + j.val, by
        have ht := t.isLt
        have hj := j.isLt
        have : (t.val + 1) * m ≤ q * m := Nat.mul_le_mul_right m ht
        dsimp only [k]
        nlinarith⟩
  have hf_symm : ∀ (u v : Fin N) (h : (⊤ : SimpleGraph (Fin N)).Adj u v),
      f v u h.symm = f u v h := by
    intro u v _
    dsimp only [f]
    by_cases hc : (enc u).2.2 = (enc v).2.2
    · by_cases hb : (enc u).2.1.val = (enc v).2.1.val
      · simp only [eq_true hc, eq_true hc.symm, eq_true hb, eq_true hb.symm, ↓reduceDIte]
      · have hb' : (enc v).2.1.val ≠ (enc u).2.1.val := Ne.symm hb
        simp only [eq_true hc, eq_true hc.symm, eq_false hb, eq_false hb', ↓reduceDIte,
          Fin.mk.injEq]
        congr 1
        exact congrArg Fin.val (diffBit_comm _ _ _ _ hb)
    · have hc' : (enc v).2.2 ≠ (enc u).2.2 := Ne.symm hc
      simp only [eq_false hc, eq_false hc', ↓reduceDIte, Fin.mk.injEq]
      have ht := hdiffQ_comm (enc u).2.2 (enc v).2.2 hc
      have hj : sepCoord ((enc v).2.2 (diffQ (enc v).2.2 (enc u).2.2 hc'))
            ((enc u).2.2 (diffQ (enc v).2.2 (enc u).2.2 hc'))
            (hdiffQ_spec (enc v).2.2 (enc u).2.2 hc') =
          sepCoord ((enc u).2.2 (diffQ (enc u).2.2 (enc v).2.2 hc))
            ((enc v).2.2 (diffQ (enc u).2.2 (enc v).2.2 hc))
            (hdiffQ_spec (enc u).2.2 (enc v).2.2 hc) := by
        simp only [ht]
        exact hsepCoord_comm _ _ (hdiffQ_spec (enc u).2.2 (enc v).2.2 hc)
      congr 1
      · congr 1
        exact congrArg (fun x => x.val * m) ht
      · exact congrArg Fin.val hj
  let C : TopEdgeLabeling (Fin N) (Fin k) := EdgeLabeling.mk f hf_symm
  refine ⟨C, fun i => ?_⟩
  by_cases hi0 : i.val = 0
  · rintro ⟨cp⟩
    have hconst : ∀ s : Fin (2 * n + 1),
        (enc (cp s)).2 = (enc (cp ⟨0, by omega⟩)).2 := by
      apply copy_cycleGraph_const (by omega) (fun v => (enc v).2)
      intro u v huv
      rw [EdgeLabeling.labelGraph_adj] at huv
      obtain ⟨htop, hcol⟩ := huv
      have hget : C.get u v htop = i := hcol
      rw [EdgeLabeling.get_mk] at hget
      dsimp only [f] at hget
      by_cases hc : (enc u).2.2 = (enc v).2.2
      · by_cases hb : (enc u).2.1.val = (enc v).2.1.val
        · exact Prod.ext (Fin.ext hb) hc
        · simp only [eq_true hc, eq_false hb, ↓reduceDIte] at hget
          have hval := congrArg Fin.val hget; dsimp only at hval; omega
      · simp only [eq_false hc, ↓reduceDIte] at hget
        have hval := congrArg Fin.val hget; dsimp only at hval; omega
    let g : Fin (2 * n + 1) → Fin (2 * n) := fun s => (enc (cp s)).1
    have hg_inj : Function.Injective g := by
      intro s1 s2 hs
      apply cp.injective
      apply henc_inj
      exact Prod.ext hs ((hconst s1).trans (hconst s2).symm)
    have hcard := Fintype.card_le_of_injective g hg_inj
    simp only [Fintype.card_fin] at hcard
    omega
  · by_cases hir : i.val < 1 + r
    · let j : ℕ := i.val - 1
      refine not_isContained_odd_cycle_of_bool_coloring n hn
        (Coloring.mk (fun v => (enc v).2.1.val.testBit j) ?_)
      intro u v huv
      rw [EdgeLabeling.labelGraph_adj] at huv
      obtain ⟨htop, hcol⟩ := huv
      have hget : C.get u v htop = i := hcol
      rw [EdgeLabeling.get_mk] at hget
      dsimp only [f] at hget
      by_cases hc : (enc u).2.2 = (enc v).2.2
      · by_cases hb : (enc u).2.1.val = (enc v).2.1.val
        · simp only [eq_true hc, eq_true hb, ↓reduceDIte] at hget
          have hval := congrArg Fin.val hget; dsimp only at hval; omega
        · simp only [eq_true hc, eq_false hb, ↓reduceDIte] at hget
          have hval := congrArg Fin.val hget
          dsimp only at hval
          have hj : (diffBit (enc u).2.1.val (enc v).2.1.val
              (enc u).2.1.isLt (enc v).2.1.isLt hb).val = j := by
            dsimp only [j]; omega
          rw [← hj]
          exact diffBit_spec (enc u).2.1.val (enc v).2.1.val (enc u).2.1.isLt (enc v).2.1.isLt hb
      · simp only [eq_false hc, ↓reduceDIte] at hget
        have hval := congrArg Fin.val hget; dsimp only at hval; omega
    · let off : ℕ := i.val - (1 + r)
      let t0 : Fin q := ⟨off / m, by
        have hi_lt : i.val < 1 + r + q * m := i.isLt
        exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)⟩
      let j0 : Fin m := ⟨off % m, Nat.mod_lt _ hm_pos⟩
      refine not_isContained_odd_cycle_of_bhSep hn (fun v => pts ((enc v).2.2 t0) j0) ?_
      intro u v huv
      rw [EdgeLabeling.labelGraph_adj] at huv
      obtain ⟨htop, hcol⟩ := huv
      have hget : C.get u v htop = i := hcol
      rw [EdgeLabeling.get_mk] at hget
      dsimp only [f] at hget
      by_cases hc : (enc u).2.2 = (enc v).2.2
      · by_cases hb : (enc u).2.1.val = (enc v).2.1.val
        · simp only [eq_true hc, eq_true hb, ↓reduceDIte] at hget
          have hval := congrArg Fin.val hget; dsimp only at hval; omega
        · simp only [eq_true hc, eq_false hb, ↓reduceDIte] at hget
          have hval := congrArg Fin.val hget
          dsimp only at hval
          have hdb := (diffBit (enc u).2.1.val (enc v).2.1.val
            (enc u).2.1.isLt (enc v).2.1.isLt hb).isLt
          omega
      · simp only [eq_false hc, ↓reduceDIte] at hget
        have hval := congrArg Fin.val hget
        dsimp only at hval
        let t := diffQ (enc u).2.2 (enc v).2.2 hc
        let j := sepCoord ((enc u).2.2 t) ((enc v).2.2 t) (hdiffQ_spec _ _ hc)
        have hoff : t.val * m + j.val = off := by dsimp only [t, j, off]; omega
        have ht_eq : t = t0 := by
          apply Fin.ext
          have h1 : (t.val * m + j.val) / m = t.val := by
            rw [mul_comm t.val m, Nat.mul_add_div hm_pos, Nat.div_eq_of_lt j.isLt, add_zero]
          simpa [t0, hoff] using h1.symm
        have hj_eq : j = j0 := by
          apply Fin.ext
          have h1 : (t.val * m + j.val) % m = j.val := Nat.mul_add_mod_of_lt j.isLt
          simpa [j0, hoff] using h1.symm
        rw [← ht_eq, ← hj_eq]
        exact hsepCoord_spec _ _ (hdiffQ_spec (enc u).2.2 (enc v).2.2 hc)

theorem erdos_554.variants.day_johnson :
    ∀ n : ℕ, 1 ≤ n → ∃ c > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
      (2 * n : ℝ) * (2 + c) ^ (k - 1) <
        (multicolourGraphRamsey k (cycleGraph (2 * n + 1)) : ℝ) := by
  intro n hn
  let m : ℕ := 2 ^ n
  let M : ℕ := 2 ^ m + 1
  have hm_pos : 1 ≤ m := Nat.one_le_pow n 2 (by omega)
  have hm_posR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hM_gt : (2 : ℝ) ^ m < (M : ℝ) := by
    simp only [M, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    linarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  let α : ℝ := (M : ℝ) ^ ((1 : ℝ) / (m : ℝ))
  have hα_pow : α ^ m = (M : ℝ) := by
    simp only [α]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hM_pos.le, one_div_mul_cancel hm_posR.ne',
      Real.rpow_one]
  have hα_gt2 : (2 : ℝ) < α := by
    by_contra hle
    push Not at hle
    have hα_nonneg : 0 ≤ α := Real.rpow_nonneg hM_pos.le _
    have hpow : α ^ m ≤ (2 : ℝ) ^ m := pow_le_pow_left₀ hα_nonneg hle m
    linarith
  let c : ℝ := (α - 2) / 2
  have hc_pos : 0 < c := by simp only [c]; linarith
  have h2c_lt : 2 + c < α := by simp only [c]; linarith
  have h2c_pos : 0 < 2 + c := by linarith
  have hratio_gt1 : 1 < α / (2 + c) := (one_lt_div h2c_pos).mpr h2c_lt
  refine ⟨c, hc_pos, ?_⟩
  have htend : Tendsto (fun t : ℕ => (α / (2 + c)) ^ t) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hratio_gt1
  obtain ⟨K0, hK0⟩ := Filter.eventually_atTop.mp (htend.eventually_ge_atTop ((α / 2) ^ m))
  rw [Filter.eventually_atTop]
  refine ⟨K0 + 1, fun k hk => ?_⟩
  have hk1 : 1 ≤ k := by omega
  let q : ℕ := (k - 1) / m
  let r : ℕ := (k - 1) % m
  have hqr : r + q * m = k - 1 := by
    dsimp only [q, r]
    rw [mul_comm, add_comm]
    exact Nat.div_add_mod (k - 1) m
  have hr_lt : r < m := Nat.mod_lt _ hm_pos
  have hk_eq : 1 + r + q * m = k := by omega
  let N : ℕ := (2 * n) * 2 ^ r * M ^ q
  have hramsey_ge : N + 1 ≤ multicolourGraphRamsey k (cycleGraph (2 * n + 1)) := by
    unfold multicolourGraphRamsey
    apply le_csInf
    · exact ⟨2 * n * (k + 2).factorial, erdos_554_upper_mem n k hn hk1⟩
    · intro N' hN'
      by_contra hlt
      push Not at hlt
      have hle : N' ≤ N := by omega
      obtain ⟨C0, hC0⟩ := exists_day_johnson_coloring (n := n) (q := q) (r := r) (N := N') hn hle
      let C : TopEdgeLabeling (Fin N') (Fin k) := C0.compRight (Fin.cast hk_eq)
      obtain ⟨i, hi⟩ := hN' C
      have hlg : C.labelGraph i = C0.labelGraph (Fin.cast hk_eq.symm i) := by
        ext u v
        simp only [C, EdgeLabeling.labelGraph_adj, EdgeLabeling.compRight_apply]
        constructor
        · rintro ⟨h, hc⟩
          refine ⟨h, ?_⟩
          apply Fin.ext
          simpa using congrArg Fin.val hc
        · rintro ⟨h, hc⟩
          refine ⟨h, ?_⟩
          apply Fin.ext
          simpa using congrArg Fin.val hc
      rw [hlg] at hi
      exact hC0 (Fin.cast hk_eq.symm i) hi
  have hramsey_gt : (N : ℝ) < (multicolourGraphRamsey k (cycleGraph (2 * n + 1)) : ℝ) := by
    have : (N : ℝ) + 1 ≤ (multicolourGraphRamsey k (cycleGraph (2 * n + 1)) : ℝ) := by
      exact_mod_cast hramsey_ge
    linarith
  have hN_cast : (N : ℝ) = (2 * n : ℝ) * ((2 : ℝ) ^ r * (M : ℝ) ^ q) := by
    simp only [N, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring
  have hMq : (M : ℝ) ^ q = α ^ (q * m) := by
    rw [← hα_pow, ← pow_mul, mul_comm]
  have hpow_ge : (2 + c) ^ (k - 1) ≤ (2 : ℝ) ^ r * (M : ℝ) ^ q := by
    have hbig : (α / 2) ^ m ≤ (α / (2 + c)) ^ (k - 1) := hK0 (k - 1) (by omega)
    have hα2_ge1 : (1 : ℝ) ≤ α / 2 := by
      rw [one_le_div (by positivity : (0 : ℝ) < 2)]; linarith
    have hr_le : (α / 2) ^ r ≤ (α / 2) ^ m := pow_le_pow_right₀ hα2_ge1 hr_lt.le
    have hstep : (α / 2) ^ r ≤ (α / (2 + c)) ^ (k - 1) := hr_le.trans hbig
    rw [div_pow, div_pow] at hstep
    have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
    have h2c_pow_pos : (0 : ℝ) < (2 + c) ^ (k - 1) := by positivity
    have hcross : α ^ r * (2 + c) ^ (k - 1) ≤ α ^ (k - 1) * (2 : ℝ) ^ r := by
      have := (div_le_div_iff₀ h2r_pos h2c_pow_pos).mp hstep
      linarith
    have hαr_pos : (0 : ℝ) < α ^ r := pow_pos (by linarith) r
    have hsplit : α ^ (k - 1) = α ^ r * α ^ (q * m) := by
      rw [← pow_add, hqr]
    rw [hsplit] at hcross
    have hmul : α ^ r * (2 + c) ^ (k - 1) ≤ α ^ r * ((2 : ℝ) ^ r * α ^ (q * m)) := by linarith
    have := le_of_mul_le_mul_left hmul hαr_pos
    simpa [hMq] using this
  have h2n_nonneg : (0 : ℝ) ≤ (2 * n : ℝ) := by positivity
  calc (2 * n : ℝ) * (2 + c) ^ (k - 1)
      ≤ (2 * n : ℝ) * ((2 : ℝ) ^ r * (M : ℝ) ^ q) := mul_le_mul_of_nonneg_left hpow_ge h2n_nonneg
    _ = (N : ℝ) := hN_cast.symm
    _ < (multicolourGraphRamsey k (cycleGraph (2 * n + 1)) : ℝ) := hramsey_gt

end DayJohnson

end Erdos554
