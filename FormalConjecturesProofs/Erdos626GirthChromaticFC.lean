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

open Filter
open scoped Topology

namespace Erdos626

/--
`g k n` is $g_k(n)$: the largest $m$ such that some graph on $n$ vertices has chromatic number
exactly $k$ and girth $> m$, that is, no cycle of length $\leq m$.

The girth is `SimpleGraph.egirth`, which is `⊤` for an acyclic graph. The value `sSup ∅ = 0`
for $n < k$ affects only finitely many $n$. For $k \leq 2$ the set is unbounded whenever an
acyclic graph on $n$ vertices with chromatic number $k$ exists, and then `sSup` is also $0$; this
case is not used below, where $k \geq 4$.
-/
noncomputable def g (k n : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ G : SimpleGraph (Fin n), G.chromaticNumber = k ∧ (m : ℕ∞) < G.egirth}

/--
`h m n` is $h^{(m)}(n)$: the largest chromatic number of a graph on $n$ vertices with girth
$> m$.
-/
noncomputable def h (m n : ℕ) : ℕ :=
  sSup {c : ℕ | ∃ G : SimpleGraph (Fin n), (m : ℕ∞) < G.egirth ∧ G.chromaticNumber = c}

/-! ### Part 1: Core graph-theoretic helpers (short-path cycles, acyclicity, edge-deletion IVT) -/

private lemma isPath_concat_of_dist_le {V : Type*} {G : SimpleGraph V} {v u w : V}
    {p : G.Walk v u} (hp : p.IsPath) (hpl : p.length = G.dist v u)
    (hadj : G.Adj u w) (hdist : G.dist v u ≤ G.dist v w) :
    (p.concat hadj).IsPath := by
  classical
  rw [SimpleGraph.Walk.isPath_concat]
  refine ⟨hp, fun hw ↦ ?_⟩
  have hlt : (p.takeUntil w hw).length < p.length :=
    SimpleGraph.Walk.length_takeUntil_lt_length hw hadj.ne'
  have hle : G.dist v w ≤ (p.takeUntil w hw).length := SimpleGraph.dist_le _
  omega

private lemma no_same_layer_adj {V : Type*} {G : SimpleGraph V} {v u w : V} {r : ℕ}
    (hgirth : (2 * r : ℕ∞) ≤ G.egirth)
    (hru : G.Reachable v u) (hadj : G.Adj u w)
    (heq : G.dist v u = G.dist v w) (hle : G.dist v u + 1 ≤ r) :
    False := by
  have hrw : G.Reachable v w := hru.trans hadj.reachable
  obtain ⟨p, hp, hpl⟩ := hru.exists_path_of_dist
  obtain ⟨q, hq, hql⟩ := hrw.exists_path_of_dist
  have hp' : (p.concat hadj).IsPath := isPath_concat_of_dist_le hp hpl hadj heq.le
  have hne : p.concat hadj ≠ q := by
    intro h_eq
    have := congrArg SimpleGraph.Walk.length h_eq
    simp [hpl, hql, heq] at this
  obtain ⟨_, _, _, c, hc, hclen⟩ := hp'.exists_isCycle_length_le_add_of_ne hq hne
  have hclen' : c.length < 2 * r := by
    simp only [SimpleGraph.Walk.length_concat, hpl, hql] at hclen
    omega
  have hle_girth : (2 * r : ℕ∞) ≤ (c.length : ℕ∞) := hgirth.trans hc.egirth_le_length
  have hle_nat : 2 * r ≤ c.length := by exact_mod_cast hle_girth
  omega

private lemma colorable_two_of_isAcyclic {V : Type*} {G : SimpleGraph V}
    (hG : G.IsAcyclic) : G.Colorable 2 := by
  rw [SimpleGraph.colorable_iff_forall_connectedComponent]
  intro comp
  have htree := hG.isTree_connectedComponent comp
  obtain ⟨v, hv⟩ := comp.nonempty_supp
  let root : comp.supp := ⟨v, hv⟩
  refine ⟨SimpleGraph.Coloring.mk
    (fun u ↦ ⟨comp.toSimpleGraph.dist root u % 2, Nat.mod_lt _ (by omega)⟩) ?_⟩
  intro u w hadj
  have hdiff := hadj.diff_dist_adj (u := root)
  have hne_dist : comp.toSimpleGraph.dist root u ≠ comp.toSimpleGraph.dist root w := by
    intro heq
    have hgirth : (2 * (comp.toSimpleGraph.dist root u + 1) : ℕ∞) ≤ comp.toSimpleGraph.egirth := by
      rw [htree.isAcyclic.egirth_eq_top]
      exact le_top
    exact no_same_layer_adj hgirth (htree.1 root u) hadj heq le_rfl
  intro hmod
  have hmod' : comp.toSimpleGraph.dist root u % 2 = comp.toSimpleGraph.dist root w % 2 :=
    congrArg Fin.val hmod
  omega

private lemma g_set_bddAbove {k n : ℕ} (hk : 3 ≤ k) :
    BddAbove {m : ℕ | ∃ G : SimpleGraph (Fin n), G.chromaticNumber = k ∧ (m : ℕ∞) < G.egirth} := by
  refine ⟨n, ?_⟩
  rintro m ⟨G, hchr, hgir⟩
  have hnot_acyc : ¬G.IsAcyclic := by
    intro hacyc
    have hle2 : G.chromaticNumber ≤ 2 := (colorable_two_of_isAcyclic hacyc).chromaticNumber_le
    rw [hchr] at hle2
    have : k ≤ 2 := by exact_mod_cast hle2
    omega
  obtain ⟨a, w, hw, hwl⟩ := SimpleGraph.exists_egirth_eq_length.mpr hnot_acyc
  have hlen_le : w.length ≤ n := by
    have hnodup : w.support.tail.Nodup := hw.support_nodup
    have hcard := hnodup.length_le_card
    have htail : w.support.tail.length = w.length := by
      have := w.length_support
      simp [List.length_tail, this]
    simpa [htail, Fintype.card_fin] using hcard
  rw [hwl] at hgir
  have hmlt : m < w.length := by exact_mod_cast hgir
  omega

private lemma h_set_bddAbove (m n : ℕ) :
    BddAbove {c : ℕ | ∃ G : SimpleGraph (Fin n), (m : ℕ∞) < G.egirth ∧ G.chromaticNumber = c} := by
  refine ⟨n, ?_⟩
  rintro c ⟨G, -, hchr⟩
  have hle := G.chromaticNumber_le_card
  rw [hchr, Fintype.card_fin] at hle
  exact_mod_cast hle

private lemma h_of_le_two_priv {m n : ℕ} (hm : m ≤ 2) : h m n = n := by
  unfold h
  apply IsGreatest.csSup_eq
  refine ⟨⟨⊤, ?_, by simp [SimpleGraph.chromaticNumber_top]⟩, ?_⟩
  · exact lt_of_lt_of_le (by exact_mod_cast (by omega : m < 3))
      (⊤ : SimpleGraph (Fin n)).three_le_egirth
  · rintro c ⟨G, -, hG⟩
    have hle := G.chromaticNumber_le_card
    rw [hG, Fintype.card_fin] at hle
    exact_mod_cast hle

private lemma colorable_of_deleteEdges_singleton {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {u v : V} {c : ℕ}
    (hc : (G.deleteEdges {s(u, v)}).Colorable c) :
    G.Colorable (c + 1) := by
  obtain ⟨col⟩ := hc
  refine ⟨SimpleGraph.Coloring.mk
    (fun x ↦ if x = u then Fin.last c else (col x).castSucc) ?_⟩
  intro x y hxy
  by_cases hxu : x = u
  · subst hxu
    have hyu : y ≠ x := hxy.ne'
    simp only [↓reduceIte, hyu]
    exact (Fin.castSucc_lt_last (col y)).ne'
  · by_cases hyu : y = u
    · subst hyu
      simp only [hxu, ↓reduceIte]
      exact (Fin.castSucc_lt_last (col x)).ne
    · simp only [hxu, hyu, ↓reduceIte]
      have hxy' : (G.deleteEdges {s(u, v)}).Adj x y := by
        rw [SimpleGraph.deleteEdges_adj]
        refine ⟨hxy, ?_⟩
        simp only [Set.mem_singleton_iff, Sym2.eq_iff]
        rintro (⟨rfl, _⟩ | ⟨_, rfl⟩)
        · exact hxu rfl
        · exact hyu rfl
      intro heq
      exact col.valid hxy' (Fin.castSucc_injective c heq)

private lemma chromaticNumber_toNat_le_deleteEdges_add_one {n : ℕ}
    (G : SimpleGraph (Fin n)) (u v : Fin n) :
    G.chromaticNumber.toNat ≤ (G.deleteEdges {s(u, v)}).chromaticNumber.toNat + 1 := by
  have hc' : (G.deleteEdges {s(u, v)}).Colorable (G.deleteEdges {s(u, v)}).chromaticNumber.toNat :=
    SimpleGraph.colorable_chromaticNumber_of_fintype _
  have hc : G.Colorable ((G.deleteEdges {s(u, v)}).chromaticNumber.toNat + 1) :=
    colorable_of_deleteEdges_singleton hc'
  have hle : G.chromaticNumber ≤ ((G.deleteEdges {s(u, v)}).chromaticNumber.toNat + 1 : ℕ) :=
    hc.chromaticNumber_le
  have hne : G.chromaticNumber ≠ ⊤ :=
    (G.chromaticNumber_le_card.trans_lt (ENat.natCast_lt_top _)).ne
  have hcast : (G.chromaticNumber.toNat : ℕ∞) = G.chromaticNumber := ENat.natCast_toNat hne
  rw [← hcast] at hle
  exact_mod_cast hle

open Classical in
private noncomputable def edgeCount {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n ↦ G.Adj p.1 p.2).card

private lemma exists_subgraph_chromaticNumber_eq {n k : ℕ}
    (hk : 1 ≤ k) (G : SimpleGraph (Fin n))
    (hG : k ≤ G.chromaticNumber.toNat) :
    ∃ H : SimpleGraph (Fin n), H ≤ G ∧ H.chromaticNumber = k := by
  classical
  induction hE : edgeCount G using Nat.strong_induction_on generalizing G with
  | h m ih =>
    by_cases heq : G.chromaticNumber.toNat = k
    · have hne : G.chromaticNumber ≠ ⊤ :=
        (G.chromaticNumber_le_card.trans_lt (ENat.natCast_lt_top _)).ne
      exact ⟨G, le_rfl, by rw [← ENat.natCast_toNat hne, heq]⟩
    · have hlt : k < G.chromaticNumber.toNat := lt_of_le_of_ne hG (Ne.symm heq)
      have hne_bot : G ≠ ⊥ := by
        intro hbot
        subst hbot
        have hcol1 : (⊥ : SimpleGraph (Fin n)).Colorable 1 := by
          rw [SimpleGraph.colorable_one_iff]
        have hle1 : (⊥ : SimpleGraph (Fin n)).chromaticNumber ≤ 1 := hcol1.chromaticNumber_le
        have hne : (⊥ : SimpleGraph (Fin n)).chromaticNumber ≠ ⊤ :=
          (hle1.trans_lt (ENat.natCast_lt_top 1)).ne
        have hnat : (⊥ : SimpleGraph (Fin n)).chromaticNumber.toNat ≤ 1 := by
          have := ENat.natCast_toNat hne
          rw [← this] at hle1
          exact_mod_cast hle1
        omega
      have hex_adj : ∃ u v : Fin n, G.Adj u v := by
        by_contra hno
        push Not at hno
        apply hne_bot
        ext x y
        simp [hno x y]
      obtain ⟨u, v, huv⟩ := hex_adj
      let G' : SimpleGraph (Fin n) := G.deleteEdges {s(u, v)}
      have hle' : G' ≤ G := G.deleteEdges_le _
      have hcard_lt : edgeCount G' < m := by
        rw [← hE]
        unfold edgeCount
        refine Finset.card_lt_card ?_
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun p hp ↦ ?_, fun heq_f ↦ ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact hle' hp
        · have hiff := Finset.ext_iff.mp heq_f (u, v)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hiff
          have hadj' : G'.Adj u v := hiff.mpr huv
          simp [G'] at hadj'
      have hstep : G.chromaticNumber.toNat ≤ G'.chromaticNumber.toNat + 1 :=
        chromaticNumber_toNat_le_deleteEdges_add_one G u v
      have hk' : k ≤ G'.chromaticNumber.toNat := by omega
      obtain ⟨H, hHG', hHchr⟩ := ih (edgeCount G') hcard_lt G' hk' rfl
      exact ⟨H, hHG'.trans hle', hHchr⟩

/-! ### Part 2: Finite `G(n, p)` probabilistic existence lemma -/

private abbrev EdgeIdx (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

private def edgeOfPair {n : ℕ} (i j : Fin n) (hij : i ≠ j) : EdgeIdx n :=
  if h : i < j then ⟨(i, j), h⟩
  else ⟨(j, i), lt_of_le_of_ne (not_lt.mp h) hij.symm⟩

private lemma edgeOfPair_symm {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    edgeOfPair j i hij.symm = edgeOfPair i j hij := by
  unfold edgeOfPair
  by_cases h : i < j
  · have h' : ¬ j < i := not_lt.mpr h.le
    simp [h, h']
  · have h' : j < i := lt_of_le_of_ne (not_lt.mp h) hij.symm
    simp [h, h']

private lemma edgeOfPair_eq_iff {n : ℕ} {i j i' j' : Fin n} (h : i ≠ j) (h' : i' ≠ j') :
    edgeOfPair i j h = edgeOfPair i' j' h' ↔ (i = i' ∧ j = j') ∨ (i = j' ∧ j = i') := by
  unfold edgeOfPair
  split_ifs with h1 h2 h2
  · simp only [Subtype.mk.injEq, Prod.mk.injEq]
    constructor
    · intro hp; exact Or.inl hp
    · rintro (hp | ⟨rfl, rfl⟩)
      · exact hp
      · exact absurd (h1.trans h2) (lt_irrefl _)
  · simp only [Subtype.mk.injEq, Prod.mk.injEq]
    constructor
    · intro ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact absurd h1 h2
      · exact ⟨rfl, rfl⟩
  · simp only [Subtype.mk.injEq, Prod.mk.injEq]
    constructor
    · intro ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact absurd h2 h1
      · exact ⟨rfl, rfl⟩
  · simp only [Subtype.mk.injEq, Prod.mk.injEq]
    have h1' : j < i := lt_of_le_of_ne (not_lt.mp h1) h.symm
    have h2' : j' < i' := lt_of_le_of_ne (not_lt.mp h2) h'.symm
    constructor
    · intro ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨rfl, rfl⟩
      · exact absurd (h1'.trans h2') (lt_irrefl _)

private def toGraph {n : ℕ} (f : EdgeIdx n → Bool) : SimpleGraph (Fin n) where
  Adj i j := ∃ h : i ≠ j, f (edgeOfPair i j h) = true
  symm := ⟨fun i j ⟨h, hf⟩ ↦ ⟨h.symm, by rwa [edgeOfPair_symm]⟩⟩
  loopless := ⟨fun i ⟨h, _⟩ ↦ h rfl⟩

private def bitWeight (p : ℝ) (b : Bool) : ℝ :=
  if b then p else 1 - p

private def graphWeight {n : ℕ} (p : ℝ) (f : EdgeIdx n → Bool) : ℝ :=
  ∏ e : EdgeIdx n, bitWeight p (f e)

private lemma bitWeight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    0 ≤ bitWeight p b := by
  cases b <;> simp [bitWeight] <;> linarith

private lemma graphWeight_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f : EdgeIdx n → Bool) : 0 ≤ graphWeight p f :=
  Finset.prod_nonneg fun _ _ ↦ bitWeight_nonneg hp0 hp1 _

private lemma sum_graphWeight_filter_eq {n : ℕ} (p : ℝ)
    (S : Finset (EdgeIdx n)) (val : Bool) :
    ∑ f : EdgeIdx n → Bool, (if ∀ e ∈ S, f e = val then graphWeight p f else 0) =
      (bitWeight p val) ^ S.card := by
  let g : EdgeIdx n → Bool → ℝ :=
    fun e b ↦ if e ∈ S then (if b = val then bitWeight p b else 0) else bitWeight p b
  have hrew : ∀ f : EdgeIdx n → Bool,
      (if ∀ e ∈ S, f e = val then graphWeight p f else 0) =
        ∏ e : EdgeIdx n, g e (f e) := by
    intro f
    split_ifs with hcond
    · unfold graphWeight
      refine Finset.prod_congr rfl fun e _ ↦ ?_
      dsimp only [g]
      by_cases he : e ∈ S
      · simp [he, hcond e he]
      · simp [he]
    · push Not at hcond
      obtain ⟨e₀, he₀S, he₀ne⟩ := hcond
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ e₀) (by simp [g, he₀S, he₀ne])
  simp_rw [hrew]
  rw [← Fintype.prod_sum g]
  have hinner : ∀ e : EdgeIdx n,
      (∑ b : Bool, g e b) = if e ∈ S then bitWeight p val else 1 := by
    intro e
    dsimp only [g]
    by_cases he : e ∈ S
    · simp only [he, ↓reduceIte]
      cases val <;> simp [bitWeight]
    · simp only [he, ↓reduceIte]
      simp [bitWeight]
  simp_rw [hinner]
  simp

private lemma sum_graphWeight_eq_one {n : ℕ} (p : ℝ) :
    ∑ f : EdgeIdx n → Bool, graphWeight p f = 1 := by
  have h := sum_graphWeight_filter_eq (n := n) p ∅ true
  simpa using h

private def nextFin {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (i : Fin ℓ) : Fin ℓ :=
  ⟨(i.val + 1) % ℓ, Nat.mod_lt _ (by omega)⟩

private lemma ne_nextFin {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (i : Fin ℓ) : i ≠ nextFin hℓ i := by
  intro heq
  have hval : i.val = (i.val + 1) % ℓ := congrArg Fin.val heq
  have hi := i.isLt
  by_cases hlt : i.val + 1 < ℓ
  · rw [Nat.mod_eq_of_lt hlt] at hval; omega
  · have h1 : i.val + 1 = ℓ := by omega
    rw [h1, Nat.mod_self] at hval; omega

private lemma nextFin_ne_prev {ℓ : ℕ} (hℓ : 3 ≤ ℓ) {i j : Fin ℓ}
    (h1 : i = nextFin hℓ j) (h2 : nextFin hℓ i = j) : False := by
  have hv1 : i.val = (j.val + 1) % ℓ := congrArg Fin.val h1
  have hv2 : (i.val + 1) % ℓ = j.val := congrArg Fin.val h2
  have hi := i.isLt
  have hj := j.isLt
  by_cases hlt : j.val + 1 < ℓ
  · rw [Nat.mod_eq_of_lt hlt] at hv1
    by_cases hlt2 : j.val + 2 < ℓ
    · have : i.val + 1 < ℓ := by omega
      rw [Nat.mod_eq_of_lt this] at hv2; omega
    · have : i.val + 1 = ℓ := by omega
      rw [this, Nat.mod_self] at hv2; omega
  · have hj1 : j.val + 1 = ℓ := by omega
    rw [hj1, Nat.mod_self] at hv1
    have : i.val + 1 < ℓ := by omega
    rw [Nat.mod_eq_of_lt this] at hv2; omega

private def cycleEdges {n ℓ : ℕ} (hℓ : 3 ≤ ℓ) (φ : Fin ℓ → Fin n)
    (hφ : Function.Injective φ) : Finset (EdgeIdx n) :=
  Finset.univ.image fun i : Fin ℓ ↦ edgeOfPair (φ i) (φ (nextFin hℓ i)) (hφ.ne (ne_nextFin hℓ i))

private lemma card_cycleEdges {n ℓ : ℕ} (hℓ : 3 ≤ ℓ) (φ : Fin ℓ → Fin n)
    (hφ : Function.Injective φ) : (cycleEdges hℓ φ hφ).card = ℓ := by
  unfold cycleEdges
  rw [Finset.card_image_of_injective]
  · simp
  · intro i j heq
    rw [edgeOfPair_eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact hφ h1
    · exact False.elim (nextFin_ne_prev hℓ (hφ h1) (hφ h2))

private def isCycleWitness {n ℓ : ℕ} (hℓ : 3 ≤ ℓ) (f : EdgeIdx n → Bool)
    (φ : Fin ℓ → Fin n) : Prop :=
  ∃ hφ : Function.Injective φ, ∀ e ∈ cycleEdges hℓ φ hφ, f e = true

open Classical in
private noncomputable def shortCycleCount {n : ℕ} (m : ℕ) (f : EdgeIdx n → Bool) : ℕ :=
  ∑ ℓ ∈ Finset.Icc 3 m,
    if hℓ : 3 ≤ ℓ then
      (Finset.univ.filter fun φ : Fin ℓ → Fin n ↦ isCycleWitness hℓ f φ).card
    else 0

open Classical in
private noncomputable def badVerts {n : ℕ} (m : ℕ) (f : EdgeIdx n → Bool) : Finset (Fin n) :=
  (Finset.Icc 3 m).biUnion fun ℓ ↦
    if hℓ : 3 ≤ ℓ then
      (Finset.univ.filter fun φ : Fin ℓ → Fin n ↦ isCycleWitness hℓ f φ).image
        (fun φ ↦ φ ⟨0, by omega⟩)
    else ∅

private lemma card_badVerts_le_shortCycleCount {n : ℕ} (m : ℕ) (f : EdgeIdx n → Bool) :
    (badVerts m f).card ≤ shortCycleCount m f := by
  classical
  unfold badVerts shortCycleCount
  refine (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun ℓ _ ↦ ?_)
  split_ifs with hℓ
  · exact Finset.card_image_le
  · simp

private def cleanGraph {n : ℕ} (f : EdgeIdx n → Bool) (B : Finset (Fin n)) : SimpleGraph (Fin n) where
  Adj i j := i ∉ B ∧ j ∉ B ∧ (toGraph f).Adj i j
  symm := ⟨fun _ _ h ↦ ⟨h.2.1, h.1, h.2.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ (toGraph f).loopless.irrefl _ h.2.2⟩

private lemma cleanGraph_le_toGraph {n : ℕ} (f : EdgeIdx n → Bool) (B : Finset (Fin n)) :
    cleanGraph f B ≤ toGraph f :=
  fun _ _ h ↦ h.2.2

private lemma cleanGraph_egirth_gt {n : ℕ} (m : ℕ) (f : EdgeIdx n → Bool) :
    (m : ℕ∞) < (cleanGraph f (badVerts m f)).egirth := by
  classical
  have hle : ((m + 1 : ℕ) : ℕ∞) ≤ (cleanGraph f (badVerts m f)).egirth := by
    rw [SimpleGraph.le_egirth]
    intro a w hw
    by_contra! hlt
    have hlen_le : w.length ≤ m := by
      have : w.length < m + 1 := by exact_mod_cast hlt
      omega
    have h3 : 3 ≤ w.length := hw.three_le_length
    have ha_not_bad : a ∉ badVerts m f := by
      cases w with
      | nil => exact absurd rfl hw.ne_nil
      | cons hadj _ => exact hadj.1
    apply ha_not_bad
    let ℓ := w.length
    let φ : Fin ℓ → Fin n := fun i ↦ w.getVert i.val
    have hφ_inj : Function.Injective φ := by
      intro i j hij
      have h1 : i.val ≤ w.length - 1 := by omega
      have h2 : j.val ≤ w.length - 1 := by omega
      exact Fin.ext (hw.getVert_injOn' h1 h2 hij)
    have hwit : isCycleWitness h3 f φ := by
      refine ⟨hφ_inj, ?_⟩
      intro e he
      unfold cycleEdges at he
      rw [Finset.mem_image] at he
      obtain ⟨i, -, rfl⟩ := he
      have hadj_i : (toGraph f).Adj (φ i) (φ (nextFin h3 i)) := by
        have hstep : (cleanGraph f (badVerts m f)).Adj (w.getVert i.val) (w.getVert (i.val + 1)) :=
          w.adj_getVert_succ i.isLt
        have hstep' : (toGraph f).Adj (w.getVert i.val) (w.getVert (i.val + 1)) := hstep.2.2
        change (toGraph f).Adj (w.getVert i.val) (w.getVert ((i.val + 1) % w.length))
        by_cases hlt_i : i.val + 1 < w.length
        · rwa [Nat.mod_eq_of_lt hlt_i]
        · have heq_i : i.val + 1 = w.length := by omega
          rw [heq_i, Nat.mod_self, SimpleGraph.Walk.getVert_zero]
          simpa [heq_i, SimpleGraph.Walk.getVert_length] using hstep'
      obtain ⟨_, hf⟩ := hadj_i
      exact hf
    unfold badVerts
    rw [Finset.mem_biUnion]
    refine ⟨ℓ, Finset.mem_Icc.mpr ⟨h3, hlen_le⟩, ?_⟩
    simp only [ℓ, h3, ↓reduceDIte, Finset.mem_image]
    refine ⟨φ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwit⟩, ?_⟩
    exact SimpleGraph.Walk.getVert_zero w
  exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self m) hle

private lemma expected_shortCycleCount_le {n m : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hnp : 2 ≤ (n : ℝ) * p) :
    ∑ f : EdgeIdx n → Bool, graphWeight p f * (shortCycleCount m f : ℝ) ≤
      ((n : ℝ) * p) ^ (m + 1) := by
  classical
  have h1 : ∑ f : EdgeIdx n → Bool, graphWeight p f * (shortCycleCount m f : ℝ) =
      ∑ ℓ ∈ Finset.Icc 3 m,
        if hℓ : 3 ≤ ℓ then
          ∑ φ : Fin ℓ → Fin n,
            ∑ f : EdgeIdx n → Bool,
              (if isCycleWitness hℓ f φ then graphWeight p f else 0)
        else 0 := by
    simp only [shortCycleCount, Nat.cast_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    split_ifs with hℓ
    · simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
        Finset.mul_sum, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_comm]
    · simp
  rw [h1]
  have h2 : ∀ ℓ ∈ Finset.Icc 3 m,
      (if hℓ : 3 ≤ ℓ then
          ∑ φ : Fin ℓ → Fin n,
            ∑ f : EdgeIdx n → Bool,
              (if isCycleWitness hℓ f φ then graphWeight p f else 0)
        else 0) ≤ ((n : ℝ) * p) ^ ℓ := by
    intro ℓ hℓmem
    have hℓ : 3 ≤ ℓ := (Finset.mem_Icc.mp hℓmem).1
    simp only [hℓ, ↓reduceDIte]
    have hterm : ∀ φ : Fin ℓ → Fin n,
        (∑ f : EdgeIdx n → Bool,
          (if isCycleWitness hℓ f φ then graphWeight p f else 0)) ≤ p ^ ℓ := by
      intro φ
      by_cases hφ : Function.Injective φ
      · have heq : ∀ f : EdgeIdx n → Bool,
            (if isCycleWitness hℓ f φ then graphWeight p f else 0) =
              (if ∀ e ∈ cycleEdges hℓ φ hφ, f e = true then graphWeight p f else 0) := by
          intro f
          have : isCycleWitness hℓ f φ ↔ ∀ e ∈ cycleEdges hℓ φ hφ, f e = true := by
            constructor
            · rintro ⟨_, h⟩; exact h
            · intro h; exact ⟨hφ, h⟩
          simp [this]
        simp_rw [heq]
        rw [sum_graphWeight_filter_eq, card_cycleEdges]
        simp [bitWeight]
      · have hzero : ∀ f : EdgeIdx n → Bool, ¬isCycleWitness hℓ f φ := by
          rintro f ⟨hφ', _⟩; exact hφ hφ'
        simp only [hzero, ↓reduceIte, Finset.sum_const_zero]
        exact pow_nonneg hp0 ℓ
    calc ∑ φ : Fin ℓ → Fin n,
            (∑ f : EdgeIdx n → Bool,
              (if isCycleWitness hℓ f φ then graphWeight p f else 0))
        ≤ ∑ _φ : Fin ℓ → Fin n, p ^ ℓ := Finset.sum_le_sum fun φ _ ↦ hterm φ
      _ = ((n : ℝ) * p) ^ ℓ := by
          simp [Finset.sum_const, Fintype.card_fin, mul_pow]
  calc ∑ ℓ ∈ Finset.Icc 3 m, _
      ≤ ∑ ℓ ∈ Finset.Icc 3 m, ((n : ℝ) * p) ^ ℓ := Finset.sum_le_sum h2
    _ ≤ ∑ ℓ ∈ Finset.range (m + 1), ((n : ℝ) * p) ^ ℓ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ pow_nonneg (by linarith) _)
        intro ℓ hℓ
        rw [Finset.mem_Icc] at hℓ
        rw [Finset.mem_range]
        omega
    _ ≤ ((n : ℝ) * p) ^ (m + 1) := by
        have hgeom := geom_sum_mul ((n : ℝ) * p) (m + 1)
        have hsub : 1 ≤ (n : ℝ) * p - 1 := by linarith
        have hsum_nn : 0 ≤ ∑ ℓ ∈ Finset.range (m + 1), ((n : ℝ) * p) ^ ℓ :=
          Finset.sum_nonneg fun _ _ ↦ pow_nonneg (by linarith) _
        nlinarith

private def indepEdges {n : ℕ} (I : Finset (Fin n)) : Finset (EdgeIdx n) :=
  Finset.univ.filter fun e : EdgeIdx n ↦ e.val.1 ∈ I ∧ e.val.2 ∈ I

private lemma card_indepEdges {n : ℕ} (I : Finset (Fin n)) :
    (indepEdges I).card = I.card.choose 2 := by
  have h1 : 2 * (indepEdges I).card = I.offDiag.card := by
    let A := I.offDiag.filter fun p : Fin n × Fin n ↦ p.1 < p.2
    let B := I.offDiag.filter fun p : Fin n × Fin n ↦ p.2 < p.1
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro p hpA hpB
      simp only [A, B, Finset.mem_filter] at hpA hpB
      exact lt_asymm hpA.2 hpB.2
    have hunion : A ∪ B = I.offDiag := by
      ext ⟨i, j⟩
      simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_offDiag]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        rcases lt_or_gt_of_ne h.2.2 with hij | hji
        · exact Or.inl ⟨h, hij⟩
        · exact Or.inr ⟨h, hji⟩
    have hA_eq : (indepEdges I).card = A.card := by
      refine Finset.card_bij (fun e _ ↦ e.val) ?_ ?_ ?_
      · intro e he
        simp only [indepEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
        simp only [A, Finset.mem_filter, Finset.mem_offDiag]
        exact ⟨⟨he.1, he.2, e.property.ne⟩, e.property⟩
      · intro e₁ _ e₂ _ h; exact Subtype.ext h
      · intro p hp
        simp only [A, Finset.mem_filter, Finset.mem_offDiag] at hp
        refine ⟨⟨p, hp.2⟩, ?_, rfl⟩
        simp [indepEdges, hp.1.1, hp.1.2.1]
    have hAB : A.card = B.card := by
      refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        simp only [A, B, Finset.mem_filter, Finset.mem_offDiag] at hp ⊢
        exact ⟨⟨hp.1.2.1, hp.1.1, hp.1.2.2.symm⟩, hp.2⟩
      · intro p₁ _ p₂ _ h
        exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro p hp
        simp only [A, B, Finset.mem_filter, Finset.mem_offDiag] at hp ⊢
        exact ⟨(p.2, p.1), ⟨⟨hp.1.2.1, hp.1.1, hp.1.2.2.symm⟩, hp.2⟩, rfl⟩
    rw [← hunion, Finset.card_union_of_disjoint hdisj, ← hAB, ← hA_eq]
    omega
  rw [Finset.offDiag_card] at h1
  rw [Nat.choose_two_right]
  have hdvd : 2 ∣ I.card * (I.card - 1) := Nat.even_mul_pred_self I.card |>.two_dvd
  have hmul : I.card * I.card - I.card = I.card * (I.card - 1) := by
    rw [Nat.mul_sub_left_distrib, mul_one]
  rw [hmul] at h1
  have := Nat.mul_div_cancel' hdvd
  omega

private lemma exists_high_girth_high_chromatic
    {n m s : ℕ} {p : ℝ}
    (hn : 0 < n) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hnp : 2 ≤ (n : ℝ) * p)
    (hcyc : ((n : ℝ) * p) ^ (m + 1) ≤ (n : ℝ) / 16)
    (hind : (n.choose s : ℝ) * (1 - p) ^ (s.choose 2) < 1 / 2) :
    ∃ G : SimpleGraph (Fin n),
      (m : ℕ∞) < G.egirth ∧
      7 * (n : ℝ) / 8 ≤ (G.chromaticNumber.toNat : ℝ) * (s : ℝ) := by
  classical
  let E_cyc : Finset (EdgeIdx n → Bool) :=
    Finset.univ.filter fun f ↦ (n : ℝ) / 8 < (shortCycleCount m f : ℝ)
  let E_ind : Finset (EdgeIdx n → Bool) :=
    Finset.univ.filter fun f ↦
      ∃ I : Finset (Fin n), I.card = s ∧ ∀ e ∈ indepEdges I, f e = false
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hW_cyc : ∑ f ∈ E_cyc, graphWeight p f ≤ 1 / 2 := by
    have hmarkov : ((n : ℝ) / 8) * (∑ f ∈ E_cyc, graphWeight p f) ≤
        ∑ f : EdgeIdx n → Bool, graphWeight p f * (shortCycleCount m f : ℝ) := by
      rw [Finset.mul_sum]
      calc ∑ f ∈ E_cyc, (n : ℝ) / 8 * graphWeight p f
          ≤ ∑ f ∈ E_cyc, graphWeight p f * (shortCycleCount m f : ℝ) := by
            refine Finset.sum_le_sum fun f hf ↦ ?_
            have hlt : (n : ℝ) / 8 < (shortCycleCount m f : ℝ) := (Finset.mem_filter.mp hf).2
            have hw : 0 ≤ graphWeight p f := graphWeight_nonneg hp0 hp1 f
            nlinarith
        _ ≤ ∑ f : EdgeIdx n → Bool, graphWeight p f * (shortCycleCount m f : ℝ) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun f _ _ ↦ ?_
            exact mul_nonneg (graphWeight_nonneg hp0 hp1 f) (Nat.cast_nonneg _)
    have hexp := expected_shortCycleCount_le (m := m) hp0 hnp
    nlinarith
  have hW_ind : ∑ f ∈ E_ind, graphWeight p f < 1 / 2 := by
    have hle : ∑ f ∈ E_ind, graphWeight p f ≤
        ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
          ∑ f : EdgeIdx n → Bool,
            (if ∀ e ∈ indepEdges I, f e = false then graphWeight p f else 0) := by
      rw [Finset.sum_comm]
      calc ∑ f ∈ E_ind, graphWeight p f
          ≤ ∑ f ∈ E_ind,
              ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
                (if ∀ e ∈ indepEdges I, f e = false then graphWeight p f else 0) := by
            refine Finset.sum_le_sum fun f hf ↦ ?_
            obtain ⟨I, hIcard, hIind⟩ := (Finset.mem_filter.mp hf).2
            have hImem : I ∈ (Finset.univ : Finset (Fin n)).powersetCard s :=
              Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hIcard⟩
            have hterm : graphWeight p f =
                (if ∀ e ∈ indepEdges I, f e = false then graphWeight p f else 0) := by
              split_ifs
              rfl
            calc graphWeight p f
                = (if ∀ e ∈ indepEdges I, f e = false then graphWeight p f else 0) := hterm
              _ ≤ ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
                    (if ∀ e ∈ indepEdges J, f e = false then graphWeight p f else 0) :=
                  Finset.single_le_sum
                    (f := fun J ↦ if ∀ e ∈ indepEdges J, f e = false then graphWeight p f else 0)
                    (fun J _ ↦ by
                      split_ifs
                      · exact graphWeight_nonneg hp0 hp1 f
                      · exact le_rfl)
                    hImem
        _ ≤ ∑ f : EdgeIdx n → Bool,
              ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
                (if ∀ e ∈ indepEdges I, f e = false then graphWeight p f else 0) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun f _ _ ↦ ?_
            exact Finset.sum_nonneg fun J _ ↦ by
              split_ifs <;> [exact graphWeight_nonneg hp0 hp1 f; exact le_rfl]
    have heval : (∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
          ∑ f : EdgeIdx n → Bool,
            (if ∀ e ∈ indepEdges I, f e = false then graphWeight p f else 0)) =
        (n.choose s : ℝ) * (1 - p) ^ (s.choose 2) := by
      have hinner : ∀ I ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
          (∑ f : EdgeIdx n → Bool,
            if ∀ e ∈ indepEdges I, f e = false then graphWeight p f else 0) =
            (1 - p) ^ (s.choose 2) := by
        intro I hI
        rw [sum_graphWeight_filter_eq, card_indepEdges, (Finset.mem_powersetCard.mp hI).2]
        simp [bitWeight]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  have hW_union : ∑ f ∈ E_cyc ∪ E_ind, graphWeight p f < 1 := by
    have hu := Finset.sum_union_inter (s₁ := E_cyc) (s₂ := E_ind) (f := graphWeight p)
    have hinter : 0 ≤ ∑ f ∈ E_cyc ∩ E_ind, graphWeight p f :=
      Finset.sum_nonneg fun f _ ↦ graphWeight_nonneg hp0 hp1 f
    linarith
  have hexists : ∃ f : EdgeIdx n → Bool, f ∉ E_cyc ∧ f ∉ E_ind := by
    by_contra hall
    push Not at hall
    have huniv : E_cyc ∪ E_ind = Finset.univ := by
      ext f
      simp only [Finset.mem_union, Finset.mem_univ, iff_true]
      by_cases h1 : f ∈ E_cyc
      · exact Or.inl h1
      · exact Or.inr (hall f h1)
    rw [huniv, sum_graphWeight_eq_one] at hW_union
    exact lt_irrefl 1 hW_union
  obtain ⟨f, hf_cyc, hf_ind⟩ := hexists
  let B := badVerts m f
  let G := cleanGraph f B
  refine ⟨G, cleanGraph_egirth_gt m f, ?_⟩
  have hB_le : (B.card : ℝ) ≤ (n : ℝ) / 8 := by
    have h1 : (B.card : ℝ) ≤ (shortCycleCount m f : ℝ) := by
      exact_mod_cast card_badVerts_le_shortCycleCount m f
    have h2 : ¬ ((n : ℝ) / 8 < (shortCycleCount m f : ℝ)) := by
      intro hlt; exact hf_cyc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
    linarith
  obtain ⟨col⟩ := G.colorable_chromaticNumber_of_fintype
  let c := G.chromaticNumber.toNat
  have hU_card : (Bᶜ : Finset (Fin n)).card ≤ c * s := by
    have hpart : (Bᶜ : Finset (Fin n)).card =
        ∑ t : Fin c, (Bᶜ.filter fun v ↦ col v = t).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext v
        simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
        exact ⟨fun hv ↦ ⟨col v, hv, rfl⟩, fun ⟨_, hv, _⟩ ↦ hv⟩
      · intro t₁ _ t₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro v hv₁ hv₂
        simp only [Finset.mem_filter] at hv₁ hv₂
        exact hne (hv₁.2.symm.trans hv₂.2)
    rw [hpart]
    calc ∑ t : Fin c, (Bᶜ.filter fun v ↦ col v = t).card
        ≤ ∑ _t : Fin c, s := by
          refine Finset.sum_le_sum fun t _ ↦ ?_
          by_contra! hgt
          obtain ⟨I, hIsub, hIcard⟩ := Finset.exists_subset_card_eq hgt.le
          have hnot_ind : ¬ ∀ e ∈ indepEdges I, f e = false := by
            intro hall
            exact hf_ind (Finset.mem_filter.mpr ⟨Finset.mem_univ _, I, hIcard, hall⟩)
          push Not at hnot_ind
          obtain ⟨e, heI, hfe⟩ := hnot_ind
          simp only [indepEdges, Finset.mem_filter, Finset.mem_univ, true_and] at heI
          have hfe_true : f e = true := by cases hfe' : f e <;> simp_all
          have h1sub := Finset.mem_filter.mp (hIsub heI.1)
          have h2sub := Finset.mem_filter.mp (hIsub heI.2)
          have hadj_to : (toGraph f).Adj e.val.1 e.val.2 := by
            refine ⟨e.property.ne, ?_⟩
            have he_eq : edgeOfPair e.val.1 e.val.2 e.property.ne = e := by
              ext1; simp [edgeOfPair, e.property]
            rwa [he_eq]
          have hadj_G : G.Adj e.val.1 e.val.2 :=
            ⟨Finset.mem_compl.mp h1sub.1, Finset.mem_compl.mp h2sub.1, hadj_to⟩
          exact col.valid hadj_G (h1sub.2.trans h2sub.2.symm)
      _ = c * s := by simp
  have hcompl_card : (Bᶜ : Finset (Fin n)).card + B.card = n := by
    have := Finset.card_compl_add_card B
    rw [Fintype.card_fin] at this
    exact this
  have hU_real : (Bᶜ : Finset (Fin n)).card ≤ (c : ℝ) * (s : ℝ) := by
    exact_mod_cast hU_card
  have hsum_real : ((Bᶜ : Finset (Fin n)).card : ℝ) + (B.card : ℝ) = (n : ℝ) := by
    exact_mod_cast hcompl_card
  linarith

/-! ### Part 3: Analytic inequalities and proofs of `kostochka` and `h_lower` -/

private lemma choose_le_exp_mul_div_pow {n s : ℕ} (hs : 1 ≤ s) :
    (n.choose s : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (s : ℝ)) ^ s := by
  have hdesc_nat : n.choose s * s.factorial ≤ n ^ s := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow n s
  have hdesc : (n.choose s : ℝ) * (s.factorial : ℝ) ≤ (n : ℝ) ^ s := by
    exact_mod_cast hdesc_nat
  have hfac_pos : (0 : ℝ) < (s.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos s
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hss_pos : (0 : ℝ) < (s : ℝ) ^ s := pow_pos hs_pos s
  have hexp_s : (s : ℝ) ^ s / (s.factorial : ℝ) ≤ (Real.exp 1) ^ s := by
    have h := Real.pow_div_factorial_le_exp (s : ℝ) (Nat.cast_nonneg s) s
    have hpow : Real.exp (s : ℝ) = (Real.exp 1) ^ s := by
      rw [← Real.exp_nat_mul, mul_one]
    rwa [hpow] at h
  have h1 : (n.choose s : ℝ) ≤ (n : ℝ) ^ s / (s.factorial : ℝ) :=
    (le_div_iff₀ hfac_pos).mpr hdesc
  have h2 : (s : ℝ) ^ s ≤ (Real.exp 1) ^ s * (s.factorial : ℝ) :=
    (div_le_iff₀ hfac_pos).mp hexp_s
  have h3 : (1 : ℝ) / (s.factorial : ℝ) ≤ (Real.exp 1) ^ s / (s : ℝ) ^ s := by
    rw [div_le_div_iff₀ hfac_pos hss_pos, one_mul]
    exact h2
  calc (n.choose s : ℝ)
      ≤ (n : ℝ) ^ s / (s.factorial : ℝ) := h1
    _ = (n : ℝ) ^ s * (1 / (s.factorial : ℝ)) := by ring
    _ ≤ (n : ℝ) ^ s * ((Real.exp 1) ^ s / (s : ℝ) ^ s) :=
        mul_le_mul_of_nonneg_left h3 (pow_nonneg (Nat.cast_nonneg n) s)
    _ = (Real.exp 1 * (n : ℝ) / (s : ℝ)) ^ s := by
        rw [div_pow, mul_pow]
        ring

private lemma one_sub_pow_choose_two_le {p : ℝ} (hp1 : p ≤ 1) {s : ℕ} (hs : 1 ≤ s) :
    (1 - p) ^ (s.choose 2) ≤ Real.exp (-p * (s : ℝ) * ((s : ℝ) - 1) / 2) := by
  have h1 : 1 - p ≤ Real.exp (-p) := by
    have := Real.add_one_le_exp (-p)
    linarith
  have h2 : (1 - p) ^ (s.choose 2) ≤ (Real.exp (-p)) ^ (s.choose 2) :=
    pow_le_pow_left₀ (by linarith) h1 _
  have hchoose_nat : 2 * s.choose 2 = s * (s - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self s).two_dvd
  have hchoose_real : 2 * (s.choose 2 : ℝ) = (s : ℝ) * ((s : ℝ) - 1) := by
    have h := congrArg (Nat.cast (R := ℝ)) hchoose_nat
    push_cast [Nat.cast_sub hs] at h
    exact h
  calc (1 - p) ^ (s.choose 2)
      ≤ (Real.exp (-p)) ^ (s.choose 2) := h2
    _ = Real.exp ((s.choose 2 : ℝ) * (-p)) := (Real.exp_nat_mul (-p) (s.choose 2)).symm
    _ = Real.exp (-p * (s : ℝ) * ((s : ℝ) - 1) / 2) := by
        congr 1
        have hch : (s.choose 2 : ℝ) = (s : ℝ) * ((s : ℝ) - 1) / 2 := by linarith
        rw [hch]
        ring

private lemma log_two_exp_mul_lt {k : ℕ} (hk : 4 ≤ k) :
    Real.log (2 * Real.exp 1 * (k : ℝ)) < (k : ℝ) := by
  have hk_real : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hx_ge : (3 : ℝ) ≤ (k : ℝ) - 1 := by linarith
  have hsum := Real.sum_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ (k : ℝ) - 1) 3
  simp [Finset.sum_range_succ, Nat.factorial] at hsum
  have hlt1 : 2 * (k : ℝ) < Real.exp ((k : ℝ) - 1) := by nlinarith
  have hlt2 : 2 * Real.exp 1 * (k : ℝ) < Real.exp (k : ℝ) := by
    have hmul := mul_lt_mul_of_pos_left hlt1 (Real.exp_pos 1)
    rw [← Real.exp_add] at hmul
    have heq : (1 : ℝ) + ((k : ℝ) - 1) = (k : ℝ) := by ring
    rw [heq] at hmul
    linarith
  exact (Real.log_lt_iff_lt_exp (by positivity)).mpr hlt2

private lemma exp_neg_one_lt_half : Real.exp (-1 : ℝ) < 1 / 2 := by
  have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 3
  simp [Finset.sum_range_succ, Nat.factorial] at hsum
  have h2 : (2 : ℝ) < Real.exp 1 := by linarith
  rw [Real.exp_neg, one_div]
  exact inv_strictAnti₀ (by norm_num) h2

/--
Kostochka [Ko88] proved that for $k \geq 4$
$$g_k(n) \geq \frac{1}{4\log k}\log n.$$
Kostochka's theorem gives this lower bound for the girth itself, and $g_k(n)$ is one less than the
largest possible girth, so the inequality above holds only up to $1$. The statement below is a
consequence of his theorem, not the theorem itself: for every $\varepsilon > 0$ and all
sufficiently large $n$, $g_k(n) \geq \left(\frac{1}{4\log k} - \varepsilon\right)\log n$.
-/
theorem erdos_626.variants.kostochka :
    ∀ k : ℕ, 4 ≤ k → ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      (1 / (4 * Real.log k) - ε) * Real.log n ≤ (g k n : ℝ) := by
  intro k hk ε hε
  let d : ℝ := 5 * (k : ℝ) ^ 2
  have hk_real : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hd_ge : (80 : ℝ) ≤ d := by dsimp only [d]; nlinarith
  have hd_lt : d < (k : ℝ) ^ 4 := by dsimp only [d]; nlinarith
  have hlogd_pos : 0 < Real.log d := Real.log_pos (by linarith)
  have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith)
  have hlogd_lt : Real.log d < 4 * Real.log (k : ℝ) := by
    have h := Real.log_lt_log (by linarith) hd_lt
    rwa [Real.log_pow] at h
  have hslope_lt : 1 / (4 * Real.log (k : ℝ)) < 1 / Real.log d :=
    one_div_lt_one_div_of_lt hlogd_pos hlogd_lt
  let C : ℝ := Real.log 16 / Real.log d + 2
  have hlog_atTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev1 : ∀ᶠ n : ℕ in atTop, 20 * k ^ 2 + 16 ≤ n := eventually_ge_atTop _
  have hev2 : ∀ᶠ n : ℕ in atTop, Real.log 16 + Real.log d ≤ Real.log (n : ℝ) :=
    hlog_atTop.eventually_ge_atTop _
  have hev3 : ∀ᶠ n : ℕ in atTop, C / ε ≤ Real.log (n : ℝ) :=
    hlog_atTop.eventually_ge_atTop _
  filter_upwards [hev1, hev2, hev3] with n hn1 hn2 hn3
  have hn_pos : 0 < n := by omega
  have hn_real : (20 : ℝ) * (k : ℝ) ^ 2 + 16 ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := by positivity
  let p : ℝ := d / (n : ℝ)
  have hp0 : 0 ≤ p := by dsimp only [p]; positivity
  have hp1 : p ≤ 1 := by
    dsimp only [p]
    rw [div_le_one hn_pos_r]
    dsimp only [d]
    nlinarith
  have hnp_eq : (n : ℝ) * p = d := by
    dsimp only [p]
    field_simp
  have hnp : 2 ≤ (n : ℝ) * p := by linarith
  let x : ℝ := Real.log ((n : ℝ) / 16) / Real.log d
  have hlog_div : Real.log ((n : ℝ) / 16) = Real.log (n : ℝ) - Real.log 16 :=
    Real.log_div hn_pos_r.ne' (by norm_num)
  have hx_ge_one : 1 ≤ x := by
    dsimp only [x]
    rw [le_div_iff₀ hlogd_pos, one_mul, hlog_div]
    linarith
  let m : ℕ := ⌊x⌋₊ - 1
  have hm_floor : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx_ge_one)
  have hm_succ : m + 1 = ⌊x⌋₊ := Nat.sub_add_cancel hm_floor
  have hcyc : ((n : ℝ) * p) ^ (m + 1) ≤ (n : ℝ) / 16 := by
    rw [hnp_eq]
    have hle_x : ((m + 1 : ℕ) : ℝ) ≤ x := by
      rw [hm_succ]
      exact Nat.floor_le (by linarith)
    have hmul : ((m + 1 : ℕ) : ℝ) * Real.log d ≤ Real.log ((n : ℝ) / 16) :=
      (le_div_iff₀ hlogd_pos).mp hle_x
    have hexp := Real.exp_le_exp.mpr hmul
    rw [Real.exp_nat_mul, Real.exp_log (by linarith : 0 < d),
      Real.exp_log (by linarith : (0 : ℝ) < (n : ℝ) / 16)] at hexp
    exact hexp
  let s : ℕ := ⌈(n : ℝ) / (2 * (k : ℝ))⌉₊
  have hs_ge : (n : ℝ) / (2 * (k : ℝ)) ≤ (s : ℝ) := Nat.le_ceil _
  have hs_lt : (s : ℝ) < (n : ℝ) / (2 * (k : ℝ)) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hs_ge2 : (2 : ℝ) ≤ (s : ℝ) := by
    have : (2 : ℝ) ≤ (n : ℝ) / (2 * (k : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    linarith
  have hs1 : 1 ≤ s := by
    have : (1 : ℝ) ≤ (s : ℝ) := by linarith
    exact_mod_cast this
  have hind : (n.choose s : ℝ) * (1 - p) ^ (s.choose 2) < 1 / 2 := by
    have hch1 := choose_le_exp_mul_div_pow (n := n) hs1
    have hns_le : (n : ℝ) / (s : ℝ) ≤ 2 * (k : ℝ) := by
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < (s : ℝ))]
      have h := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (k : ℝ))).mp hs_ge
      linarith
    have hbase_le : Real.exp 1 * (n : ℝ) / (s : ℝ) ≤ 2 * Real.exp 1 * (k : ℝ) := by
      calc Real.exp 1 * (n : ℝ) / (s : ℝ)
          = Real.exp 1 * ((n : ℝ) / (s : ℝ)) := by ring
        _ ≤ Real.exp 1 * (2 * (k : ℝ)) := mul_le_mul_of_nonneg_left hns_le (Real.exp_pos 1).le
        _ = 2 * Real.exp 1 * (k : ℝ) := by ring
    have hch2 : (n.choose s : ℝ) ≤ Real.exp ((s : ℝ) * Real.log (2 * Real.exp 1 * (k : ℝ))) := by
      calc (n.choose s : ℝ)
          ≤ (Real.exp 1 * (n : ℝ) / (s : ℝ)) ^ s := hch1
        _ ≤ (2 * Real.exp 1 * (k : ℝ)) ^ s :=
            pow_le_pow_left₀ (by positivity) hbase_le s
        _ = Real.exp ((s : ℝ) * Real.log (2 * Real.exp 1 * (k : ℝ))) := by
            rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
    have h1sub := one_sub_pow_choose_two_le hp1 hs1
    have hprod_le : (n.choose s : ℝ) * (1 - p) ^ (s.choose 2) ≤
        Real.exp ((s : ℝ) * (Real.log (2 * Real.exp 1 * (k : ℝ)) - p * ((s : ℝ) - 1) / 2)) := by
      calc (n.choose s : ℝ) * (1 - p) ^ (s.choose 2)
          ≤ Real.exp ((s : ℝ) * Real.log (2 * Real.exp 1 * (k : ℝ))) *
              Real.exp (-p * (s : ℝ) * ((s : ℝ) - 1) / 2) :=
            mul_le_mul hch2 h1sub (pow_nonneg (by linarith) _) (Real.exp_pos _).le
        _ = Real.exp ((s : ℝ) * Real.log (2 * Real.exp 1 * (k : ℝ)) +
              -p * (s : ℝ) * ((s : ℝ) - 1) / 2) := (Real.exp_add _ _).symm
        _ = Real.exp ((s : ℝ) * (Real.log (2 * Real.exp 1 * (k : ℝ)) - p * ((s : ℝ) - 1) / 2)) := by
            congr 1; ring
    have hlog_lt := log_two_exp_mul_lt hk
    have hps_ge : 5 * (k : ℝ) / 4 ≤ p * (s : ℝ) / 2 := by
      have h1 : d / (2 * (k : ℝ)) ≤ p * (s : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hs_ge hp0
        calc d / (2 * (k : ℝ))
            = (d / (n : ℝ)) * ((n : ℝ) / (2 * (k : ℝ))) := by field_simp
          _ ≤ p * (s : ℝ) := hmul
      have h2 : d / (2 * (k : ℝ)) = 5 * (k : ℝ) / 2 := by
        dsimp only [d]; field_simp
      linarith
    have hp_small : p / 2 ≤ 1 / 8 := by
      dsimp only [p, d]
      rw [div_div, div_le_iff₀ (by positivity)]
      nlinarith
    have hbracket : Real.log (2 * Real.exp 1 * (k : ℝ)) - p * ((s : ℝ) - 1) / 2 ≤ -1 / 2 := by
      have hsplit : p * ((s : ℝ) - 1) / 2 = p * (s : ℝ) / 2 - p / 2 := by ring
      linarith
    have hexp_le : (s : ℝ) * (Real.log (2 * Real.exp 1 * (k : ℝ)) - p * ((s : ℝ) - 1) / 2) ≤ -1 := by
      nlinarith
    calc (n.choose s : ℝ) * (1 - p) ^ (s.choose 2)
        ≤ Real.exp ((s : ℝ) * (Real.log (2 * Real.exp 1 * (k : ℝ)) - p * ((s : ℝ) - 1) / 2)) := hprod_le
      _ ≤ Real.exp (-1 : ℝ) := Real.exp_le_exp.mpr hexp_le
      _ < 1 / 2 := exp_neg_one_lt_half
  obtain ⟨G₁, hG₁_girth, hG₁_chr⟩ :=
    exists_high_girth_high_chromatic hn_pos hp0 hp1 hnp hcyc hind
  have hk_le_chr : k ≤ G₁.chromaticNumber.toNat := by
    have hks_lt : (k : ℝ) * (s : ℝ) < 7 * (n : ℝ) / 8 := by
      have hmul := mul_lt_mul_of_pos_left hs_lt (by positivity : (0 : ℝ) < (k : ℝ))
      have heq : (k : ℝ) * ((n : ℝ) / (2 * (k : ℝ)) + 1) = (n : ℝ) / 2 + (k : ℝ) := by
        field_simp
      have hk_small : (k : ℝ) < 3 * (n : ℝ) / 8 := by nlinarith [hk_real, hn_real]
      linarith
    have hlt_r : (k : ℝ) < (G₁.chromaticNumber.toNat : ℝ) := by
      have hs_pos : (0 : ℝ) < (s : ℝ) := by linarith
      exact lt_of_mul_lt_mul_right (lt_of_lt_of_le hks_lt hG₁_chr) hs_pos.le
    have hlt_n : k < G₁.chromaticNumber.toNat := by exact_mod_cast hlt_r
    omega
  obtain ⟨G₂, hG₂_le, hG₂_chr⟩ := exists_subgraph_chromaticNumber_eq (by omega) G₁ hk_le_chr
  have hG₂_girth : (m : ℕ∞) < G₂.egirth := lt_of_lt_of_le hG₁_girth (SimpleGraph.egirth_anti hG₂_le)
  have hm_le_g : m ≤ g k n := by
    unfold g
    exact le_csSup (g_set_bddAbove (by omega)) ⟨G₂, hG₂_chr, hG₂_girth⟩
  have hm_ge : (1 / (4 * Real.log (k : ℝ)) - ε) * Real.log (n : ℝ) ≤ (m : ℝ) := by
    have hm_sub : x - 2 ≤ (m : ℝ) := by
      have hfl : x - 1 < (⌊x⌋₊ : ℝ) := Nat.sub_one_lt_floor x
      have hcast : ((m : ℕ) : ℝ) = (⌊x⌋₊ : ℝ) - 1 := by
        dsimp only [m]
        rw [Nat.cast_sub hm_floor, Nat.cast_one]
      linarith
    have hx_eq : x - 2 = (1 / Real.log d) * Real.log (n : ℝ) - C := by
      dsimp only [x, C]
      rw [hlog_div]
      ring
    have hC_le : C ≤ ε * Real.log (n : ℝ) := by
      have h := (div_le_iff₀ hε).mp hn3
      linarith
    have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
    have hslope_mul : (1 / (4 * Real.log (k : ℝ))) * Real.log (n : ℝ) ≤
        (1 / Real.log d) * Real.log (n : ℝ) :=
      mul_le_mul_of_nonneg_right hslope_lt.le hlogn_nn
    have hrew : (1 / (4 * Real.log (k : ℝ)) - ε) * Real.log (n : ℝ) =
        (1 / (4 * Real.log (k : ℝ))) * Real.log (n : ℝ) - ε * Real.log (n : ℝ) := by ring
    linarith [hm_sub, hx_eq, hC_le, hslope_mul, hrew]
  have hm_le_g_r : (m : ℝ) ≤ (g k n : ℝ) := by exact_mod_cast hm_le_g
  linarith

/--
Erdős [Er59b] proved that
$$\lim_{n\to\infty}\frac{\log h^{(m)}(n)}{\log n} \gg \frac{1}{m}.$$
The existence of the limit is open, so we state the lower bound for the lower limit: there is
an absolute constant $c > 0$ such that for every $m \geq 1$ and $\varepsilon > 0$, eventually
$h^{(m)}(n) \geq n^{c/m - \varepsilon}$.
-/
theorem erdos_626.variants.h_lower :
    ∃ c > (0 : ℝ), ∀ m : ℕ, 1 ≤ m → ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (c / (m : ℝ) - ε) ≤ (h m n : ℝ) := by
  refine ⟨1 / 2, by norm_num, ?_⟩
  intro m hm ε hε
  by_cases hm2 : m ≤ 2
  · filter_upwards [eventually_ge_atTop 1] with n hn
    rw [h_of_le_two_priv hm2]
    have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hexp : (1 / 2 : ℝ) / (m : ℝ) - ε ≤ 1 := by
      have hdiv : (1 / 2 : ℝ) / (m : ℝ) ≤ 1 / 2 := div_le_self (by norm_num) hm_real
      linarith
    calc (n : ℝ) ^ ((1 / 2 : ℝ) / (m : ℝ) - ε)
        ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hexp
      _ = (n : ℝ) := Real.rpow_one _
  · have hm3 : 3 ≤ m := by omega
    have hm_real : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
    have hα_pos : 0 < 1 / (2 * (m : ℝ)) := by positivity
    have hev1 : ∀ᶠ n : ℕ in atTop, 4096 ≤ n := eventually_ge_atTop 4096
    have hev2 : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ≤ (n : ℝ) ^ (1 / (2 * (m : ℝ))) :=
      ((tendsto_rpow_atTop hα_pos).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
    have hev3 : ∀ᶠ n : ℕ in atTop, 4 * Real.log (n : ℝ) ≤ (7 / 8 : ℝ) * (n : ℝ) ^ ε := by
      have hlo := tendsto_natCast_atTop_atTop.eventually
        ((isLittleO_log_rpow_atTop hε).bound (by norm_num : (0 : ℝ) < 7 / 32))
      filter_upwards [hlo, eventually_ge_atTop 1] with n hbn hn1
      have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1_r
      have hrpow_nn : 0 ≤ (n : ℝ) ^ ε := Real.rpow_nonneg (by linarith) ε
      rw [Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg hrpow_nn] at hbn
      linarith
    filter_upwards [hev1, hev2, hev3] with n hn1 hn2 hn3
    have hn_pos : 0 < n := by omega
    have hn_real : (4096 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hn_pos_r : (0 : ℝ) < (n : ℝ) := by linarith
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
    let p : ℝ := (n : ℝ) ^ (1 / (2 * (m : ℝ)) - 1)
    have hp_pos : 0 < p := Real.rpow_pos_of_pos hn_pos_r _
    have hp0 : 0 ≤ p := hp_pos.le
    have hp1 : p ≤ 1 := by
      dsimp only [p]
      have hexp_neg : 1 / (2 * (m : ℝ)) - 1 ≤ 0 := by
        have : 1 / (2 * (m : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        linarith
      exact Real.rpow_le_one_of_one_le_of_nonpos hn_ge1 hexp_neg
    have hnp_eq : (n : ℝ) * p = (n : ℝ) ^ (1 / (2 * (m : ℝ))) := by
      dsimp only [p]
      conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn_pos_r]
      congr 1; ring
    have hnp : 2 ≤ (n : ℝ) * p := by rwa [hnp_eq]
    have hcyc : ((n : ℝ) * p) ^ (m + 1) ≤ (n : ℝ) / 16 := by
      rw [hnp_eq, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos_r.le]
      have hexp_le : 1 / (2 * (m : ℝ)) * ((m + 1 : ℕ) : ℝ) ≤ 2 / 3 := by
        push_cast
        rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      have h1 : (n : ℝ) ^ (1 / (2 * (m : ℝ)) * ((m + 1 : ℕ) : ℝ)) ≤ (n : ℝ) ^ (2 / 3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp_le
      have h16 : (16 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
        have hpow : (16 : ℝ) ^ (3 : ℝ) ≤ (n : ℝ) := by norm_num; linarith
        have hr := Real.rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ 1 / 3)
        rw [← Real.rpow_mul (by norm_num)] at hr
        norm_num at hr
        exact hr
      have hmul : 16 * (n : ℝ) ^ (2 / 3 : ℝ) ≤ (n : ℝ) := by
        calc 16 * (n : ℝ) ^ (2 / 3 : ℝ)
            ≤ (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) :=
              mul_le_mul_of_nonneg_right h16 (Real.rpow_nonneg hn_pos_r.le _)
          _ = (n : ℝ) ^ ((1 / 3 : ℝ) + 2 / 3) := (Real.rpow_add hn_pos_r _ _).symm
          _ = (n : ℝ) := by norm_num
      linarith
    have hlogn_gt2 : 2 < Real.log (n : ℝ) := by
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 4
      simp [Finset.sum_range_succ, Nat.factorial] at hsum
      have hexp2 : Real.exp 2 < (n : ℝ) := by
        have h1 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        have he3 : Real.exp 1 < 3 := by
          have := Real.exp_one_lt_d9
          linarith
        have : Real.exp 2 < 9 := by rw [h1]; nlinarith [Real.exp_pos 1]
        linarith
      exact (Real.lt_log_iff_exp_lt hn_pos_r).mpr hexp2
    let s : ℕ := ⌈3 * Real.log (n : ℝ) / p⌉₊
    have hs_ge : 3 * Real.log (n : ℝ) / p ≤ (s : ℝ) := Nat.le_ceil _
    have hs_lt : (s : ℝ) < 3 * Real.log (n : ℝ) / p + 1 := Nat.ceil_lt_add_one (by positivity)
    have h3log_ge : 6 < 3 * Real.log (n : ℝ) / p := by
      have : 3 * Real.log (n : ℝ) ≤ 3 * Real.log (n : ℝ) / p :=
        le_div_self (by linarith) hp_pos hp1
      linarith
    have hs_ge2 : (2 : ℝ) ≤ (s : ℝ) := by linarith
    have hs1 : 1 ≤ s := by
      have : (1 : ℝ) ≤ (s : ℝ) := by linarith
      exact_mod_cast this
    have hind : (n.choose s : ℝ) * (1 - p) ^ (s.choose 2) < 1 / 2 := by
      have hch_nat : n.choose s ≤ n ^ s := by
        have h1 : n.choose s * s.factorial ≤ n ^ s := by
          rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
          exact Nat.descFactorial_le_pow n s
        exact le_trans (Nat.le_mul_of_pos_right _ (Nat.factorial_pos s)) h1
      have hch : (n.choose s : ℝ) ≤ Real.exp ((s : ℝ) * Real.log (n : ℝ)) := by
        have h1 : (n.choose s : ℝ) ≤ (n : ℝ) ^ s := by exact_mod_cast hch_nat
        rwa [← Real.exp_log hn_pos_r, ← Real.exp_nat_mul] at h1
      have h1sub := one_sub_pow_choose_two_le hp1 hs1
      have hprod_le : (n.choose s : ℝ) * (1 - p) ^ (s.choose 2) ≤
          Real.exp ((s : ℝ) * (Real.log (n : ℝ) - p * ((s : ℝ) - 1) / 2)) := by
        calc (n.choose s : ℝ) * (1 - p) ^ (s.choose 2)
            ≤ Real.exp ((s : ℝ) * Real.log (n : ℝ)) *
                Real.exp (-p * (s : ℝ) * ((s : ℝ) - 1) / 2) :=
              mul_le_mul hch h1sub (pow_nonneg (by linarith) _) (Real.exp_pos _).le
          _ = Real.exp ((s : ℝ) * Real.log (n : ℝ) + -p * (s : ℝ) * ((s : ℝ) - 1) / 2) :=
              (Real.exp_add _ _).symm
          _ = Real.exp ((s : ℝ) * (Real.log (n : ℝ) - p * ((s : ℝ) - 1) / 2)) := by
              congr 1; ring
      have hps_ge : 3 * Real.log (n : ℝ) ≤ p * (s : ℝ) := by
        have h := (div_le_iff₀ hp_pos).mp hs_ge
        linarith
      have hbracket : Real.log (n : ℝ) - p * ((s : ℝ) - 1) / 2 ≤ -1 / 2 := by
        have hsplit : p * ((s : ℝ) - 1) / 2 = p * (s : ℝ) / 2 - p / 2 := by ring
        linarith
      have hexp_le : (s : ℝ) * (Real.log (n : ℝ) - p * ((s : ℝ) - 1) / 2) ≤ -1 := by
        nlinarith
      calc (n.choose s : ℝ) * (1 - p) ^ (s.choose 2)
          ≤ Real.exp ((s : ℝ) * (Real.log (n : ℝ) - p * ((s : ℝ) - 1) / 2)) := hprod_le
        _ ≤ Real.exp (-1 : ℝ) := Real.exp_le_exp.mpr hexp_le
        _ < 1 / 2 := exp_neg_one_lt_half
    obtain ⟨G, hG_girth, hG_chr⟩ :=
      exists_high_girth_high_chromatic hn_pos hp0 hp1 hnp hcyc hind
    have hG_le_h : G.chromaticNumber.toNat ≤ h m n := by
      unfold h
      have hne : G.chromaticNumber ≠ ⊤ :=
        (G.chromaticNumber_le_card.trans_lt (ENat.natCast_lt_top _)).ne
      exact le_csSup (h_set_bddAbove m n) ⟨G, hG_girth, (ENat.natCast_toNat hne).symm⟩
    have hG_le_h_r : (G.chromaticNumber.toNat : ℝ) ≤ (h m n : ℝ) := by exact_mod_cast hG_le_h
    have hs_upper : (s : ℝ) ≤ 4 * Real.log (n : ℝ) / p := by
      have h1 : (1 : ℝ) ≤ Real.log (n : ℝ) / p := by
        have := le_div_self (by linarith : 0 ≤ Real.log (n : ℝ)) hp_pos hp1
        linarith
      have hsum : 3 * Real.log (n : ℝ) / p + Real.log (n : ℝ) / p = 4 * Real.log (n : ℝ) / p := by
        ring
      linarith
    have hmul_bound : (n : ℝ) ^ ((1 / 2 : ℝ) / (m : ℝ) - ε) * (s : ℝ) ≤ 7 * (n : ℝ) / 8 := by
      have hexp_eq : (1 / 2 : ℝ) / (m : ℝ) - ε = 1 / (2 * (m : ℝ)) - ε := by ring
      rw [hexp_eq]
      calc (n : ℝ) ^ (1 / (2 * (m : ℝ)) - ε) * (s : ℝ)
          ≤ (n : ℝ) ^ (1 / (2 * (m : ℝ)) - ε) * (4 * Real.log (n : ℝ) / p) :=
            mul_le_mul_of_nonneg_left hs_upper (Real.rpow_nonneg hn_pos_r.le _)
        _ = 4 * Real.log (n : ℝ) * ((n : ℝ) ^ (1 / (2 * (m : ℝ)) - ε) / p) := by ring
        _ = 4 * Real.log (n : ℝ) * (n : ℝ) ^ (1 - ε) := by
            congr 1
            dsimp only [p]
            rw [← Real.rpow_sub hn_pos_r]
            congr 1; ring
        _ ≤ ((7 / 8 : ℝ) * (n : ℝ) ^ ε) * (n : ℝ) ^ (1 - ε) :=
            mul_le_mul_of_nonneg_right hn3 (Real.rpow_nonneg hn_pos_r.le _)
        _ = 7 * (n : ℝ) / 8 := by
            rw [mul_assoc, ← Real.rpow_add hn_pos_r]
            have : ε + (1 - ε) = 1 := by ring
            rw [this, Real.rpow_one]
            ring
    have hs_pos : (0 : ℝ) < (s : ℝ) := by linarith
    have hfinal : (n : ℝ) ^ ((1 / 2 : ℝ) / (m : ℝ) - ε) * (s : ℝ) ≤ (h m n : ℝ) * (s : ℝ) := by
      nlinarith
    exact le_of_mul_le_mul_right hfinal hs_pos

/-! ### Part 4: BFS bipartite-ball peeling, degeneracy coloring, and `h_upper_odd` -/

private lemma egirth_le_induce {V : Type*} (G : SimpleGraph V) (S : Set V) :
    G.egirth ≤ (G.induce S).egirth := by
  rw [SimpleGraph.le_egirth]
  intro a w hw
  let f : G.induce S →g G := (SimpleGraph.Embedding.induce S).toHom
  have hw' : (w.map f).IsCycle := hw.map Subtype.val_injective
  have hlen : (w.map f).length = w.length := w.length_map f
  rw [← hlen]
  exact hw'.egirth_le_length

private lemma unique_parent_of_girth {V : Type*} {G : SimpleGraph V} {v u w₁ w₂ : V} {r : ℕ}
    (hgirth : (2 * r : ℕ∞) ≤ G.egirth)
    (hr₁ : G.Reachable v w₁) (hr₂ : G.Reachable v w₂)
    (hadj₁ : G.Adj w₁ u) (hadj₂ : G.Adj w₂ u)
    (hd₁ : G.dist v w₁ + 1 = G.dist v u) (hd₂ : G.dist v w₂ + 1 = G.dist v u)
    (hle : G.dist v u + 1 ≤ r) :
    w₁ = w₂ := by
  by_contra hne_w
  obtain ⟨p₁, hp₁, hpl₁⟩ := hr₁.exists_path_of_dist
  obtain ⟨p₂, hp₂, hpl₂⟩ := hr₂.exists_path_of_dist
  have hp₁' : (p₁.concat hadj₁).IsPath := isPath_concat_of_dist_le hp₁ hpl₁ hadj₁ (by omega)
  have hp₂' : (p₂.concat hadj₂).IsPath := isPath_concat_of_dist_le hp₂ hpl₂ hadj₂ (by omega)
  have hne_p : p₁.concat hadj₁ ≠ p₂.concat hadj₂ := by
    intro h_eq
    have h1 := congrArg (fun w ↦ w.reverse.getVert 1) h_eq
    simp only [SimpleGraph.Walk.reverse_concat, SimpleGraph.Walk.getVert_cons_succ,
      SimpleGraph.Walk.getVert_zero] at h1
    exact hne_w h1
  obtain ⟨_, _, _, c, hc, hclen⟩ := hp₁'.exists_isCycle_length_le_add_of_ne hp₂' hne_p
  have hclen' : c.length < 2 * r := by
    simp only [SimpleGraph.Walk.length_concat, hpl₁, hpl₂] at hclen
    omega
  have hle_girth : (2 * r : ℕ∞) ≤ (c.length : ℕ∞) := hgirth.trans hc.egirth_le_length
  have hle_nat : 2 * r ≤ c.length := by exact_mod_cast hle_girth
  omega

open Classical in
private noncomputable def ballFinset {V : Type*} [Fintype V]
    (H : SimpleGraph V) (v : V) (R : ℕ) : Finset V :=
  Finset.univ.filter fun u ↦ H.Reachable v u ∧ H.dist v u ≤ R

private lemma mem_ballFinset {V : Type*} [Fintype V] {H : SimpleGraph V} {v u : V} {R : ℕ} :
    u ∈ ballFinset H v R ↔ H.Reachable v u ∧ H.dist v u ≤ R := by
  classical
  simp [ballFinset]

open Classical in
private noncomputable def layerFinset {V : Type*} [Fintype V]
    (H : SimpleGraph V) (v : V) (j : ℕ) : Finset V :=
  Finset.univ.filter fun u ↦ H.Reachable v u ∧ H.dist v u = j

private lemma colorable_two_ball {V : Type*} [Fintype V]
    {H : SimpleGraph V} {r : ℕ} (hr : 1 ≤ r)
    (hgirth : (2 * r : ℕ∞) ≤ H.egirth) (v : V) :
    (H.induce (ballFinset H v (r - 1) : Set V)).Colorable 2 := by
  classical
  refine ⟨SimpleGraph.Coloring.mk
    (fun u ↦ ⟨H.dist v u.val % 2, Nat.mod_lt _ (by omega)⟩) ?_⟩
  intro u w hadj
  have hu : H.Reachable v u.val ∧ H.dist v u.val ≤ r - 1 := by
    have hmem : u.val ∈ ballFinset H v (r - 1) := u.prop
    exact (Finset.mem_filter.mp hmem).2
  have hadj' : H.Adj u.val w.val := hadj
  have hdiff := hadj'.diff_dist_adj (u := v)
  have hne : H.dist v u.val ≠ H.dist v w.val := fun heq ↦
    no_same_layer_adj hgirth hu.1 hadj' heq (by omega)
  intro hmod
  have hmod' : H.dist v u.val % 2 = H.dist v w.val % 2 := congrArg Fin.val hmod
  omega

open Classical in
private lemma card_ball_ge_of_min_degree {V : Type*} [Fintype V]
    {H : SimpleGraph V} {r d : ℕ} (hr : 2 ≤ r)
    (hgirth : (2 * r : ℕ∞) ≤ H.egirth)
    (hdeg : ∀ u : V, d ≤ (Finset.univ.filter fun w ↦ H.Adj u w).card) (v : V) :
    (d - 1) ^ (r - 1) ≤ (ballFinset H v (r - 1)).card := by
  classical
  have hS1 : d ≤ (layerFinset H v 1).card := by
    refine (hdeg v).trans (Finset.card_le_card fun w hw ↦ ?_)
    have hadj : H.Adj v w := (Finset.mem_filter.mp hw).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.reachable,
      SimpleGraph.dist_eq_one_iff_adj.mpr hadj⟩
  have hstep : ∀ j : ℕ, 1 ≤ j → j + 1 ≤ r - 1 →
      (d - 1) * (layerFinset H v j).card ≤ (layerFinset H v (j + 1)).card := by
    intro j hj1 hjr
    let S_prev := layerFinset H v (j - 1)
    let S_curr := layerFinset H v j
    let S_next := layerFinset H v (j + 1)
    have hdeg_next : ∀ u ∈ S_curr, d - 1 ≤ (S_next.filter fun w ↦ H.Adj u w).card := by
      intro u hu
      have hu_prop : H.Reachable v u ∧ H.dist v u = j := (Finset.mem_filter.mp hu).2
      let N_u := Finset.univ.filter fun w ↦ H.Adj u w
      have hsub : N_u ⊆ (S_prev.filter fun w ↦ H.Adj u w) ∪ (S_next.filter fun w ↦ H.Adj u w) := by
        intro w hw
        have hadj : H.Adj u w := (Finset.mem_filter.mp hw).2
        have hrw : H.Reachable v w := hu_prop.1.trans hadj.reachable
        have hdiff := hadj.diff_dist_adj (u := v)
        have hne : H.dist v u ≠ H.dist v w := fun heq ↦
          no_same_layer_adj hgirth hu_prop.1 hadj heq (by omega)
        rw [Finset.mem_union]
        rcases hdiff with h_eq | h_succ | h_pred
        · exact absurd h_eq.symm hne
        · exact Or.inr (Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrw, by omega⟩, hadj⟩)
        · exact Or.inl (Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrw, by omega⟩, hadj⟩)
      have hprev_le1 : (S_prev.filter fun w ↦ H.Adj u w).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro w₁ hw₁ w₂ hw₂
        have hw₁' := Finset.mem_filter.mp hw₁
        have hw₂' := Finset.mem_filter.mp hw₂
        have hp₁ := (Finset.mem_filter.mp hw₁'.1).2
        have hp₂ := (Finset.mem_filter.mp hw₂'.1).2
        exact unique_parent_of_girth hgirth hp₁.1 hp₂.1 hw₁'.2.symm hw₂'.2.symm
          (by omega) (by omega) (by omega)
      have hcard_le : d ≤ (S_prev.filter fun w ↦ H.Adj u w).card +
          (S_next.filter fun w ↦ H.Adj u w).card := by
        calc d ≤ N_u.card := hdeg u
          _ ≤ ((S_prev.filter fun w ↦ H.Adj u w) ∪ (S_next.filter fun w ↦ H.Adj u w)).card :=
              Finset.card_le_card hsub
          _ ≤ (S_prev.filter fun w ↦ H.Adj u w).card + (S_next.filter fun w ↦ H.Adj u w).card :=
              Finset.card_union_le _ _
      omega
    have hparent_le1 : ∀ w ∈ S_next, (S_curr.filter fun u ↦ H.Adj u w).card ≤ 1 := by
      intro w hw
      have hw_prop : H.Reachable v w ∧ H.dist v w = j + 1 := (Finset.mem_filter.mp hw).2
      rw [Finset.card_le_one]
      intro u₁ hu₁ u₂ hu₂
      have hu₁' := Finset.mem_filter.mp hu₁
      have hu₂' := Finset.mem_filter.mp hu₂
      have hp₁ := (Finset.mem_filter.mp hu₁'.1).2
      have hp₂ := (Finset.mem_filter.mp hu₂'.1).2
      exact unique_parent_of_girth hgirth hp₁.1 hp₂.1 hu₁'.2 hu₂'.2
        (by omega) (by omega) (by omega)
    calc (d - 1) * S_curr.card
        = ∑ _u ∈ S_curr, (d - 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ u ∈ S_curr, (S_next.filter fun w ↦ H.Adj u w).card :=
          Finset.sum_le_sum fun u hu ↦ hdeg_next u hu
      _ = ∑ u ∈ S_curr, ∑ w ∈ S_next, (if H.Adj u w then 1 else 0) := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.card_filter]
      _ = ∑ w ∈ S_next, ∑ u ∈ S_curr, (if H.Adj u w then 1 else 0) := Finset.sum_comm
      _ = ∑ w ∈ S_next, (S_curr.filter fun u ↦ H.Adj u w).card := by
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [Finset.card_filter]
      _ ≤ ∑ _w ∈ S_next, 1 := Finset.sum_le_sum fun w hw ↦ hparent_le1 w hw
      _ = S_next.card := by simp
  have hind : ∀ k : ℕ, k ≤ r - 2 → d * (d - 1) ^ k ≤ (layerFinset H v (k + 1)).card := by
    intro k
    induction k with
    | zero =>
      intro _
      simpa using hS1
    | succ k ih =>
      intro hk
      have hk' : k ≤ r - 2 := by omega
      have hprev := ih hk'
      have hs := hstep (k + 1) (by omega) (by omega)
      calc d * (d - 1) ^ (k + 1)
          = (d - 1) * (d * (d - 1) ^ k) := by ring
        _ ≤ (d - 1) * (layerFinset H v (k + 1)).card := Nat.mul_le_mul_left _ hprev
        _ ≤ (layerFinset H v (k + 2)).card := hs
  have hlast := hind (r - 2) le_rfl
  have hr_eq : r - 2 + 1 = r - 1 := by omega
  rw [hr_eq] at hlast
  have hsub_ball : layerFinset H v (r - 1) ⊆ ballFinset H v (r - 1) := by
    intro u hu
    have h := (Finset.mem_filter.mp hu).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, h.2.le⟩
  calc (d - 1) ^ (r - 1)
      = (d - 1) * (d - 1) ^ (r - 2) := by
        conv_lhs => rw [← hr_eq]
        rw [pow_succ, mul_comm]
    _ ≤ d * (d - 1) ^ (r - 2) := Nat.mul_le_mul_right _ (Nat.sub_le d 1)
    _ ≤ (layerFinset H v (r - 1)).card := hlast
    _ ≤ (ballFinset H v (r - 1)).card := Finset.card_le_card hsub_ball

open Classical in
private lemma colorable_of_degenerate {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (D : ℕ) (S : Finset V)
    (hdeg : ∀ T : Finset V, T ⊆ S → T.Nonempty →
      ∃ v ∈ T, (T.filter fun w ↦ G.Adj v w).card < D) :
    (G.induce (S : Set V)).Colorable D := by
  classical
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | h m ih =>
    by_cases hne : S.Nonempty
    · obtain ⟨v, hvS, hvdeg⟩ := hdeg S Finset.Subset.rfl hne
      let S' := S.erase v
      have hS'_sub : S' ⊆ S := Finset.erase_subset v S
      have hS'_card : S'.card < m := by
        rw [← hcard]
        exact Finset.card_erase_lt_of_mem hvS
      have hdeg' : ∀ T : Finset V, T ⊆ S' → T.Nonempty →
          ∃ u ∈ T, (T.filter fun w ↦ G.Adj u w).card < D :=
        fun T hTS' hTne ↦ hdeg T (hTS'.trans hS'_sub) hTne
      obtain ⟨col⟩ := ih S'.card hS'_card S' hdeg' rfl
      let N_v := S'.filter fun w ↦ G.Adj v w
      let used : Finset (Fin D) :=
        N_v.attach.image fun w ↦ col ⟨w.val, (Finset.mem_filter.mp w.prop).1⟩
      have hused_lt : used.card < D := by
        calc used.card
            ≤ N_v.attach.card := Finset.card_image_le
          _ = N_v.card := Finset.card_attach
          _ ≤ (S.filter fun w ↦ G.Adj v w).card := by
              refine Finset.card_le_card fun w hw ↦ ?_
              have h := Finset.mem_filter.mp hw
              exact Finset.mem_filter.mpr ⟨hS'_sub h.1, h.2⟩
          _ < D := hvdeg
      have hex_color : ∃ c : Fin D, c ∉ used := by
        by_contra hall
        push Not at hall
        have huniv : (Finset.univ : Finset (Fin D)) ⊆ used := fun c _ ↦ hall c
        have hle := Finset.card_le_card huniv
        simp only [Finset.card_univ, Fintype.card_fin] at hle
        omega
      obtain ⟨c, hc_not_used⟩ := hex_color
      refine ⟨SimpleGraph.Coloring.mk
        (fun x ↦ if hx : x.val = v then c
          else col ⟨x.val, Finset.mem_erase.mpr ⟨hx, x.prop⟩⟩) ?_⟩
      intro x y hxy
      have hxy' : G.Adj x.val y.val := hxy
      by_cases hx : x.val = v
      · have hy : y.val ≠ v := by rw [← hx]; exact hxy'.ne'
        simp only [hx, hy, ↓reduceDIte]
        intro heq
        apply hc_not_used
        rw [heq]
        refine Finset.mem_image.mpr ⟨⟨y.val, ?_⟩, Finset.mem_attach _ _, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hy, y.prop⟩, hx ▸ hxy'⟩
      · by_cases hy : y.val = v
        · simp only [hx, hy, ↓reduceDIte]
          intro heq
          apply hc_not_used
          rw [← heq]
          refine Finset.mem_image.mpr ⟨⟨x.val, ?_⟩, Finset.mem_attach _ _, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hx, x.prop⟩, hy ▸ hxy'.symm⟩
        · simp only [hx, hy, ↓reduceDIte]
          exact col.valid hxy'
    · have hemp : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      subst hemp
      have : IsEmpty ((∅ : Finset V) : Set V) := ⟨fun x ↦ by simpa using x.prop⟩
      exact SimpleGraph.Colorable.of_isEmpty D

private lemma colorable_union_finset {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {A B S : Finset V} {c₁ c₂ : ℕ}
    (hS : A ∪ B = S)
    (hA : (G.induce (A : Set V)).Colorable c₁)
    (hB : (G.induce (B : Set V)).Colorable c₂) :
    (G.induce (S : Set V)).Colorable (c₁ + c₂) := by
  obtain ⟨colA⟩ := hA
  obtain ⟨colB⟩ := hB
  have hmem_or : ∀ x : (S : Set V), x.val ∈ A ∨ x.val ∈ B := by
    intro x
    have hx : x.val ∈ A ∪ B := hS.symm ▸ x.prop
    exact Finset.mem_union.mp hx
  refine ⟨SimpleGraph.Coloring.mk
    (fun x ↦ if hx : x.val ∈ A then (colA ⟨x.val, hx⟩).castAdd c₂
      else (colB ⟨x.val, (hmem_or x).resolve_left hx⟩).natAdd c₁) ?_⟩
  intro x y hxy
  by_cases hx : x.val ∈ A <;> by_cases hy : y.val ∈ A
  · simp only [hx, hy, ↓reduceDIte]
    intro heq
    have hval : (colA ⟨x.val, hx⟩).val = (colA ⟨y.val, hy⟩).val := by
      simpa using congrArg Fin.val heq
    have hxyA : (G.induce (A : Set V)).Adj ⟨x.val, hx⟩ ⟨y.val, hy⟩ := hxy
    exact colA.valid hxyA (Fin.ext hval)
  · simp only [hx, hy, ↓reduceDIte]
    intro heq
    have hval : (colA ⟨x.val, hx⟩).val = c₁ + (colB ⟨y.val, (hmem_or y).resolve_left hy⟩).val := by
      simpa using congrArg Fin.val heq
    have hlt := (colA ⟨x.val, hx⟩).isLt
    omega
  · simp only [hx, hy, ↓reduceDIte]
    intro heq
    have hval : c₁ + (colB ⟨x.val, (hmem_or x).resolve_left hx⟩).val = (colA ⟨y.val, hy⟩).val := by
      simpa using congrArg Fin.val heq
    have hlt := (colA ⟨y.val, hy⟩).isLt
    omega
  · simp only [hx, hy, ↓reduceDIte]
    intro heq
    have hval : c₁ + (colB ⟨x.val, (hmem_or x).resolve_left hx⟩).val =
        c₁ + (colB ⟨y.val, (hmem_or y).resolve_left hy⟩).val := by
      simpa using congrArg Fin.val heq
    have hxyB : (G.induce (B : Set V)).Adj ⟨x.val, (hmem_or x).resolve_left hx⟩
        ⟨y.val, (hmem_or y).resolve_left hy⟩ := hxy
    exact colB.valid hxyB (Fin.ext (by omega))

private lemma colorable_peeling {n r D : ℕ} (hr : 2 ≤ r) (hD : 2 ≤ D)
    {G : SimpleGraph (Fin n)} (hgirth : (2 * r : ℕ∞) ≤ G.egirth)
    (S : Finset (Fin n)) :
    (G.induce (S : Set (Fin n))).Colorable (2 * (S.card / (D - 1) ^ (r - 1)) + D) := by
  classical
  let M : ℕ := (D - 1) ^ (r - 1)
  have hM_pos : 0 < M := pow_pos (by omega) _
  change (G.induce (S : Set (Fin n))).Colorable (2 * (S.card / M) + D)
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | h m ih =>
    let H : SimpleGraph (S : Set (Fin n)) := G.induce (S : Set (Fin n))
    have hgirth_H : (2 * r : ℕ∞) ≤ H.egirth := hgirth.trans (egirth_le_induce G _)
    by_cases hbig : ∃ v : (S : Set (Fin n)), M ≤ (ballFinset H v (r - 1)).card
    · obtain ⟨v, hv_big⟩ := hbig
      let B_sub : Finset (S : Set (Fin n)) := ballFinset H v (r - 1)
      let B : Finset (Fin n) := B_sub.map ⟨Subtype.val, Subtype.val_injective⟩
      let S' : Finset (Fin n) := S \ B
      have hB_sub_S : B ⊆ S := by
        intro x hx
        obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
        exact y.prop
      have hB_card : M ≤ B.card := by
        dsimp only [B]
        rw [Finset.card_map]
        exact hv_big
      have hunion : B ∪ S' = S := Finset.union_sdiff_of_subset hB_sub_S
      have hS'_card_eq : S'.card + B.card = S.card := by
        have hdisj : Disjoint B S' := disjoint_sdiff_self_right
        rw [← hunion, Finset.card_union_of_disjoint hdisj, add_comm]
      have hS'_lt : S'.card < m := by omega
      have hdiv_le : S'.card / M + 1 ≤ m / M := by
        have h1 : S'.card + M ≤ m := by omega
        calc S'.card / M + 1
            = (S'.card + M) / M := (Nat.add_div_right S'.card hM_pos).symm
          _ ≤ m / M := Nat.div_le_div_right h1
      have hcol_S' : (G.induce (S' : Set (Fin n))).Colorable (2 * (S'.card / M) + D) :=
        ih S'.card hS'_lt S' rfl
      have hcol_B : (G.induce (B : Set (Fin n))).Colorable 2 := by
        have h2 := colorable_two_ball (by omega) hgirth_H v
        let f : G.induce (B : Set (Fin n)) →g H.induce (B_sub : Set (S : Set (Fin n))) :=
          { toFun := fun x ↦
              ⟨⟨x.val, hB_sub_S x.prop⟩, by
                have hx : x.val ∈ B := x.prop
                obtain ⟨y, hyB, hyx⟩ := Finset.mem_map.mp hx
                have hy_eq : y = ⟨x.val, hB_sub_S x.prop⟩ := Subtype.ext hyx
                exact hy_eq ▸ hyB⟩
            map_rel' := fun h ↦ h }
        exact h2.of_hom f
      have hcol_S : (G.induce (S : Set (Fin n))).Colorable (2 + (2 * (S'.card / M) + D)) :=
        colorable_union_finset hunion hcol_B hcol_S'
      exact hcol_S.mono (by omega)
    · push Not at hbig
      have hdeg_cond : ∀ T : Finset (Fin n), T ⊆ S → T.Nonempty →
          ∃ v ∈ T, (T.filter fun w ↦ G.Adj v w).card < D := by
        intro T hTS hTne
        by_contra hno
        push Not at hno
        let H_T : SimpleGraph (T : Set (Fin n)) := G.induce (T : Set (Fin n))
        have hgirth_HT : (2 * r : ℕ∞) ≤ H_T.egirth := hgirth.trans (egirth_le_induce G _)
        have hdeg_HT : ∀ u : (T : Set (Fin n)),
            D ≤ (Finset.univ.filter fun w : (T : Set (Fin n)) ↦ H_T.Adj u w).card := by
          intro u
          have hcard_eq : (Finset.univ.filter fun w : (T : Set (Fin n)) ↦ H_T.Adj u w).card =
              (T.filter fun w ↦ G.Adj u.val w).card := by
            refine Finset.card_bij (fun w _ ↦ w.val) ?_ ?_ ?_
            · intro w hw
              exact Finset.mem_filter.mpr ⟨w.prop, (Finset.mem_filter.mp hw).2⟩
            · intro w₁ _ w₂ _ h; exact Subtype.ext h
            · intro w hw
              have hw' := Finset.mem_filter.mp hw
              exact ⟨⟨w, hw'.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw'.2⟩, rfl⟩
          rw [hcard_eq]
          exact hno u.val u.prop
        obtain ⟨v₀, hv₀⟩ := hTne
        have hM_le_T : M ≤ (ballFinset H_T ⟨v₀, hv₀⟩ (r - 1)).card :=
          card_ball_ge_of_min_degree hr hgirth_HT hdeg_HT ⟨v₀, hv₀⟩
        have hT_le_S : (ballFinset H_T ⟨v₀, hv₀⟩ (r - 1)).card ≤
            (ballFinset H ⟨v₀, hTS hv₀⟩ (r - 1)).card := by
          let f : H_T →g H :=
            { toFun := fun x ↦ ⟨x.val, hTS x.prop⟩
              map_rel' := fun h ↦ h }
          refine Finset.card_le_card_of_injOn (fun x ↦ f x) ?_ ?_
          · intro x hx
            have hx' := mem_ballFinset.mp hx
            obtain ⟨p, hp⟩ := hx'.1.exists_walk_length_eq_dist
            let q : H.Walk (f ⟨v₀, hv₀⟩) (f x) := p.map f
            have hq_len : q.length = H_T.dist ⟨v₀, hv₀⟩ x := by
              rw [SimpleGraph.Walk.length_map, hp]
            exact mem_ballFinset.mpr ⟨q.reachable,
              (SimpleGraph.dist_le q).trans (hq_len ▸ hx'.2)⟩
          · intro x₁ _ x₂ _ h
            have hval : (f x₁).val = (f x₂).val := congrArg Subtype.val h
            exact Subtype.ext hval
        have hlt := hbig ⟨v₀, hTS hv₀⟩
        omega
      exact (colorable_of_degenerate G D S hdeg_cond).mono (by omega)

/--
Erdős [Er59b] proved that for odd $m$
$$\lim_{n\to\infty}\frac{\log h^{(m)}(n)}{\log n} \leq \frac{2}{m+1}.$$
The existence of the limit is open, so we state the bound for the upper limit: for every
$\varepsilon > 0$, eventually $h^{(m)}(n) \leq n^{2/(m+1) + \varepsilon}$.
-/
theorem erdos_626.variants.h_upper_odd :
    ∀ m : ℕ, Odd m → ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      (h m n : ℝ) ≤ (n : ℝ) ^ (2 / ((m : ℝ) + 1) + ε) := by
  intro m hm ε hε
  obtain ⟨t, rfl⟩ := hm
  let r : ℕ := t + 1
  have hr_eq_real : 2 / (((2 * t + 1 : ℕ) : ℝ) + 1) = 1 / (r : ℝ) := by
    dsimp only [r]
    push_cast
    have hr_ne : ((t : ℝ) + 1) ≠ 0 := by positivity
    field_simp
    ring
  by_cases ht0 : t = 0
  · subst ht0
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hh_le : h (2 * 0 + 1) n ≤ n := by
      have := h_of_le_two_priv (m := 2 * 0 + 1) (n := n) (by omega)
      omega
    have hh_le_r : (h (2 * 0 + 1) n : ℝ) ≤ (n : ℝ) := by exact_mod_cast hh_le
    calc (h (2 * 0 + 1) n : ℝ)
        ≤ (n : ℝ) := hh_le_r
      _ = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (n : ℝ) ^ (2 / (((2 * 0 + 1 : ℕ) : ℝ) + 1) + ε) := by
          refine Real.rpow_le_rpow_of_exponent_le hn_ge1 ?_
          norm_num
          linarith
  · have hr2 : 2 ≤ r := by dsimp only [r]; omega
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    have hev1 : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
    have hev2 : ∀ᶠ n : ℕ in atTop, (5 : ℝ) ≤ (n : ℝ) ^ ε :=
      ((tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 5
    filter_upwards [hev1, hev2] with n hn1 hn5
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    let x : ℝ := (n : ℝ) ^ (1 / (r : ℝ))
    have hx_ge1 : (1 : ℝ) ≤ x := Real.one_le_rpow hn_ge1 (by positivity)
    let D : ℕ := ⌈x⌉₊ + 1
    have hceil_ge1 : 1 ≤ ⌈x⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
      intro h0
      have hx_le : x ≤ 0 := Nat.ceil_eq_zero.mp h0
      linarith)
    have hD2 : 2 ≤ D := by dsimp only [D]; omega
    have hD_sub : D - 1 = ⌈x⌉₊ := by dsimp only [D]; omega
    have hh_le_nat : h (2 * t + 1) n ≤ 2 * (n / (D - 1) ^ (r - 1)) + D := by
      unfold h
      refine csSup_le' ?_
      rintro c ⟨G, hG_girth, hG_chr⟩
      have hgirth : (2 * r : ℕ∞) ≤ G.egirth := by
        have h1 : (((2 * t + 1 : ℕ) + 1 : ℕ) : ℕ∞) ≤ G.egirth :=
          Order.add_one_le_of_lt hG_girth
        have h2 : (2 * t + 1) + 1 = 2 * r := by dsimp only [r]; omega
        simpa [h2] using h1
      have hcol_univ := colorable_peeling hr2 hD2 hgirth (Finset.univ : Finset (Fin n))
      let f : G →g G.induce ((Finset.univ : Finset (Fin n)) : Set (Fin n)) :=
        { toFun := fun v ↦ ⟨v, Finset.mem_univ v⟩
          map_rel' := fun h ↦ h }
      have hcol_G : G.Colorable (2 * (n / (D - 1) ^ (r - 1)) + D) := by
        have := hcol_univ.of_hom f
        simpa [Finset.card_univ, Fintype.card_fin] using this
      have hle_chr : G.chromaticNumber ≤ (2 * (n / (D - 1) ^ (r - 1)) + D : ℕ) :=
        hcol_G.chromaticNumber_le
      rw [hG_chr] at hle_chr
      exact_mod_cast hle_chr
    have hM_ge : (n : ℝ) ^ (((r : ℝ) - 1) / (r : ℝ)) ≤ (((D - 1) ^ (r - 1) : ℕ) : ℝ) := by
      have h1 : x ≤ ((D - 1 : ℕ) : ℝ) := by rw [hD_sub]; exact Nat.le_ceil x
      have h2 : x ^ (r - 1) ≤ ((D - 1 : ℕ) : ℝ) ^ (r - 1) :=
        pow_le_pow_left₀ (by linarith) h1 (r - 1)
      have h3 : x ^ (r - 1) = (n : ℝ) ^ (((r : ℝ) - 1) / (r : ℝ)) := by
        dsimp only [x]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, Nat.cast_sub (by omega : 1 ≤ r),
          Nat.cast_one]
        congr 1; ring
      rw [h3] at h2
      simpa [Nat.cast_pow] using h2
    have hdiv_le_x : ((n / (D - 1) ^ (r - 1) : ℕ) : ℝ) ≤ x := by
      have hM_pos : (0 : ℝ) < (((D - 1) ^ (r - 1) : ℕ) : ℝ) := by
        exact_mod_cast pow_pos (by omega : 0 < D - 1) (r - 1)
      have hnat_div : ((n / (D - 1) ^ (r - 1) : ℕ) : ℝ) ≤
          (n : ℝ) / (((D - 1) ^ (r - 1) : ℕ) : ℝ) := Nat.cast_div_le
      have hquot : (n : ℝ) / (((D - 1) ^ (r - 1) : ℕ) : ℝ) ≤
          (n : ℝ) / (n : ℝ) ^ (((r : ℝ) - 1) / (r : ℝ)) :=
        div_le_div_of_nonneg_left hn_pos.le (Real.rpow_pos_of_pos hn_pos _) hM_ge
      have hpow_eq : (n : ℝ) / (n : ℝ) ^ (((r : ℝ) - 1) / (r : ℝ)) = x := by
        dsimp only [x]
        conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_sub hn_pos]
        congr 1
        field_simp
        ring
      linarith
    have hD_lt : (D : ℝ) < x + 2 := by
      have hceil_lt : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
      have hD_cast : (D : ℝ) = (⌈x⌉₊ : ℝ) + 1 := by dsimp only [D]; push_cast; rfl
      linarith
    have hh_le_5x : (h (2 * t + 1) n : ℝ) ≤ 5 * x := by
      have hcast : (h (2 * t + 1) n : ℝ) ≤
          2 * ((n / (D - 1) ^ (r - 1) : ℕ) : ℝ) + (D : ℝ) := by exact_mod_cast hh_le_nat
      linarith
    calc (h (2 * t + 1) n : ℝ)
        ≤ 5 * x := hh_le_5x
      _ ≤ (n : ℝ) ^ ε * x := mul_le_mul_of_nonneg_right hn5 (by linarith)
      _ = (n : ℝ) ^ (1 / (r : ℝ) + ε) := by
          dsimp only [x]
          rw [mul_comm, ← Real.rpow_add hn_pos]
      _ = (n : ℝ) ^ (2 / (((2 * t + 1 : ℕ) : ℝ) + 1) + ε) := by rw [hr_eq_real]

end Erdos626
