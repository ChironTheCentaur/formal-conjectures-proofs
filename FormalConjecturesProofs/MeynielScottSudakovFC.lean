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

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Scott–Sudakov (2011) Upper Bound for Meyniel's Conjecture

Formal proof of `MeynielConjecture.meyniel_conjecture.variants.scott_sudakov`:
there exists `f : ℕ → ℝ` with `f n → 0` such that every connected graph `G` on `n` vertices
has cop number at most `n / 2 ^ ((1 - f n) * √(log₂ n))`.

The proof follows Scott and Sudakov (2011):
1. Iteratively peel isometric (shortest) paths of length at least `2^t` (`t = ⌊√(log₂ n)⌋`),
   removing at least `2^t + 1` vertices per path; at most `n / (2^t + 1)` cops guard these paths
   via Aigner–Fromme's isometric path guarding strategy.
2. Once all guards are locked on, the robber is trapped in a single connected component `K` of
   diameter `< 2^t`.
3. By elementary finite counting on `Fin M → K`, for each `i ∈ {0, …, t}` there exists a team of
   `M = ⌈2 n ln(4 n) / α⌉` cops on `K` meeting every `2^i`-ball of every expanding subset `X ⊆ K`
   in at least `|X|` cops. Using a deficiency version of Hall's Marriage Theorem and doubling
   time intervals `2^0, 2^1, …, 2^t`, these `(t + 1) M` chase cops capture the robber inside `K`.
-/

@[expose] public section

open Filter

namespace MeynielConjecture

variable {V : Type*}

/-- A **move** in the cops-and-robbers game: stay put, or slide along an edge. -/
def Step (G : SimpleGraph V) (u v : V) : Prop :=
  u = v ∨ G.Adj u v

/-- `CopsCatchWithin G k m c r`: with `k` cops at positions `c`, the robber at `r`, and the cops
to move, the cops can guarantee to catch the robber within `m` further rounds. In each round
every cop moves (or stays), catching the robber if a cop reaches the robber's vertex, and then
the robber moves (or stays). -/
def CopsCatchWithin (G : SimpleGraph V) (k : ℕ) : ℕ → (Fin k → V) → V → Prop
  | 0, c, r => ∃ i, c i = r
  | m + 1, c, r =>
      (∃ i, c i = r) ∨
        ∃ c' : Fin k → V, (∀ i, Step G (c i) (c' i)) ∧
          ((∃ i, c' i = r) ∨ ∀ r', Step G r r' → CopsCatchWithin G k m c' r')

/-- `k` cops have a winning strategy on `G`: they can choose starting positions such that,
wherever the robber starts, they catch the robber in finitely many rounds. -/
def CopsWin (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ c : Fin k → V, ∀ r : V, ∃ m, CopsCatchWithin G k m c r

/-- The **cop number** `c(G)`: the least number of cops that can guarantee to catch the
robber on `G`. -/
noncomputable def copNumber (G : SimpleGraph V) : ℕ :=
  sInf {k | CopsWin G k}

private lemma copsWin_card [Fintype V] (G : SimpleGraph V) : CopsWin G (Fintype.card V) :=
  ⟨(Fintype.equivFin V).symm, fun r => ⟨0, ⟨Fintype.equivFin V r, by simp⟩⟩⟩

private lemma copNumber_le_card [Fintype V] (G : SimpleGraph V) :
    copNumber G ≤ Fintype.card V :=
  Nat.sInf_le (copsWin_card G)

/-! ### Section 1: Polymorphic Game API & Basic Walk Helpers -/

private def CopsCatchWithin' (G : SimpleGraph V) (I : Type*) : ℕ → (I → V) → V → Prop
  | 0, c, r => ∃ i, c i = r
  | m + 1, c, r =>
      (∃ i, c i = r) ∨
        ∃ c' : I → V, (∀ i, Step G (c i) (c' i)) ∧
          ((∃ i, c' i = r) ∨ ∀ r', Step G r r' → CopsCatchWithin' G I m c' r')

private lemma copsCatchWithin'_to_fin {I : Type*} {k : ℕ} (e : Fin k ≃ I)
    {G : SimpleGraph V} {m : ℕ} {c : I → V} {r : V}
    (h : CopsCatchWithin' G I m c r) : CopsCatchWithin G k m (c ∘ e) r := by
  induction m generalizing c r with
  | zero =>
    obtain ⟨i, hi⟩ := h
    exact ⟨e.symm i, by simpa using hi⟩
  | succ m ih =>
    rcases h with ⟨i, hi⟩ | ⟨c', hstep, hwin⟩
    · exact Or.inl ⟨e.symm i, by simpa using hi⟩
    · refine Or.inr ⟨c' ∘ e, fun j => hstep (e j), ?_⟩
      rcases hwin with ⟨i, hi⟩ | hcont
      · exact Or.inl ⟨e.symm i, by simpa using hi⟩
      · exact Or.inr fun r' hr' => ih (hcont r' hr')

private lemma copsWin_of_copsCatchWithin' {I : Type*} [Fintype I] {G : SimpleGraph V}
    (c : I → V) (h : ∀ r : V, ∃ m, CopsCatchWithin' G I m c r) :
    CopsWin G (Fintype.card I) := by
  let e := (Fintype.equivFin I).symm
  refine ⟨c ∘ e, fun r => ?_⟩
  obtain ⟨m, hm⟩ := h r
  exact ⟨m, copsCatchWithin'_to_fin e hm⟩

private lemma step_getVert_succ {G : SimpleGraph V} {u v : V} (w : G.Walk u v) (s : ℕ) :
    Step G (w.getVert s) (w.getVert (s + 1)) := by
  by_cases hs : s < w.length
  · exact Or.inr (w.adj_getVert_succ hs)
  · have hle : w.length ≤ s := Nat.le_of_not_lt hs
    left
    rw [w.getVert_of_length_le hle, w.getVert_of_length_le (Nat.le_succ_of_le hle)]

private def natClose (a b : ℕ) : Prop := a ≤ b + 1 ∧ b ≤ a + 1

private lemma step_getVert_of_natClose {G : SimpleGraph V} {u v : V} (w : G.Walk u v)
    {a b : ℕ} (h : natClose a b) : Step G (w.getVert a) (w.getVert b) := by
  obtain ⟨h1, h2⟩ := h
  by_cases hab : a = b
  · subst hab; exact Or.inl rfl
  · by_cases hlt : a < b
    · have : b = a + 1 := by omega
      subst this; exact step_getVert_succ w a
    · have : a = b + 1 := by omega
      subst this
      rcases step_getVert_succ w b with heq | hadj
      · exact Or.inl heq.symm
      · exact Or.inr hadj.symm

private lemma getVert_eq_of_mem_support_shortest {G : SimpleGraph V} {u v r : V}
    (w : G.Walk u v) (hw : w.length = G.dist u v) (hr : r ∈ w.support) :
    w.getVert (G.dist u r) = r ∧ G.dist u r ≤ w.length := by
  classical
  have htake_drop := w.take_spec hr
  have hlen : (w.takeUntil r hr).length + (w.dropUntil r hr).length = w.length := by
    rw [← SimpleGraph.Walk.length_append, htake_drop]
  have hd1 : G.dist u r ≤ (w.takeUntil r hr).length := G.dist_le (w.takeUntil r hr)
  have hd2 : G.dist r v ≤ (w.dropUntil r hr).length := G.dist_le (w.dropUntil r hr)
  have htri : G.dist u v ≤ G.dist u r + G.dist r v :=
    (w.dropUntil r hr).reachable.dist_triangle_right u
  have hdeq : G.dist u r = (w.takeUntil r hr).length := by omega
  have hgle : G.dist u r ≤ w.length := by omega
  refine ⟨?_, hgle⟩
  rw [hdeq]
  have hgv : w.getVert (w.takeUntil r hr).length =
      ((w.takeUntil r hr).append (w.dropUntil r hr)).getVert (w.takeUntil r hr).length := by
    rw [htake_drop]
  rw [hgv, SimpleGraph.Walk.getVert_append]
  simp

private lemma natClose_min_dist {G : SimpleGraph V} {u r r' : V} {ℓ : ℕ}
    (hstep : Step G r r') :
    natClose (min (G.dist u r) ℓ) (min (G.dist u r') ℓ) := by
  rcases hstep with rfl | hadj
  · exact ⟨by omega, by omega⟩
  · rcases hadj.diff_dist_adj (u := u) with h | h | h <;> rw [h] <;> exact ⟨by omega, by omega⟩

/-! ### Section 2: Deficiency Hall's Marriage Theorem -/

private lemma deficiency_hall {V : Type*} [DecidableEq V] {M : ℕ}
    (L : Finset V) (t : V → Finset (Fin M)) :
    ∃ A : Finset V, A ⊆ L ∧
      (A.Nonempty → (A.biUnion t).card < A.card) ∧
      ∃ f : {x // x ∈ L \ A} → Fin M, Function.Injective f ∧ ∀ x, f x ∈ t x.1 := by
  classical
  let defic : Finset V → ℤ := fun X => (X.card : ℤ) - ((X.biUnion t).card : ℤ)
  have hpow_ne : L.powerset.Nonempty := ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset L)⟩
  obtain ⟨A₀, hA₀_mem, hA₀_max⟩ := L.powerset.exists_max_image defic hpow_ne
  let maxVal : ℤ := defic A₀
  let Opts : Finset (Finset V) := L.powerset.filter (fun X => defic X = maxVal)
  have hOpts_ne : Opts.Nonempty := ⟨A₀, Finset.mem_filter.mpr ⟨hA₀_mem, rfl⟩⟩
  obtain ⟨A, hA_mem, hA_min⟩ := Opts.exists_min_image Finset.card hOpts_ne
  have hA_sub : A ⊆ L := Finset.mem_powerset.mp (Finset.mem_filter.mp hA_mem).1
  have hA_val : defic A = maxVal := (Finset.mem_filter.mp hA_mem).2
  have hA_max : ∀ X ∈ L.powerset, defic X ≤ defic A := by
    intro X hX
    rw [hA_val]
    exact hA₀_max X hX
  refine ⟨A, hA_sub, ?_, ?_⟩
  · intro hAne
    have h0_le : (0 : ℤ) ≤ defic A := by
      have h0 := hA_max ∅ (Finset.mem_powerset.mpr (Finset.empty_subset L))
      simpa [defic] using h0
    have hne0 : defic A ≠ 0 := by
      intro h0
      have h0_opt : ∅ ∈ Opts := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset L), ?_⟩
        rw [← hA_val, h0]
        simp [defic]
      have hcard0 := hA_min ∅ h0_opt
      simp at hcard0
      exact hAne.ne_empty hcard0
    have hpos : (0 : ℤ) < defic A := lt_of_le_of_ne h0_le (Ne.symm hne0)
    dsimp only [defic] at hpos
    omega
  · let t' : {x // x ∈ L \ A} → Finset (Fin M) := fun x => t x.1 \ A.biUnion t
    have hHall : ∀ S : Finset {x // x ∈ L \ A}, S.card ≤ (S.biUnion t').card := by
      intro S
      let Y : Finset V := S.image Subtype.val
      have hY_sub_diff : Y ⊆ L \ A := by
        intro y hy
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
        exact x.2
      have hdisj : Disjoint A Y := by
        rw [Finset.disjoint_left]
        intro a ha haY
        exact (Finset.mem_sdiff.mp (hY_sub_diff haY)).2 ha
      have hAY_sub : A ∪ Y ⊆ L :=
        Finset.union_subset hA_sub (hY_sub_diff.trans Finset.sdiff_subset)
      have hmax := hA_max (A ∪ Y) (Finset.mem_powerset.mpr hAY_sub)
      have hcard_union : (A ∪ Y).card = A.card + Y.card := Finset.card_union_of_disjoint hdisj
      have hY_card : Y.card = S.card :=
        Finset.card_image_of_injective S Subtype.val_injective
      have hbi_eq : (A ∪ Y).biUnion t = A.biUnion t ∪ S.biUnion t' := by
        ext j
        simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_sdiff, Y, t',
          Finset.mem_image]
        constructor
        · rintro ⟨v, hvA | ⟨x, hxS, rfl⟩, hj⟩
          · exact Or.inl ⟨v, hvA, hj⟩
          · by_cases hjA : ∃ a ∈ A, j ∈ t a
            · exact Or.inl hjA
            · exact Or.inr ⟨x, hxS, hj, hjA⟩
        · rintro (⟨a, ha, hj⟩ | ⟨x, hxS, hj, _⟩)
          · exact ⟨a, Or.inl ha, hj⟩
          · exact ⟨x.1, Or.inr ⟨x, hxS, rfl⟩, hj⟩
      have hbi_disj : Disjoint (A.biUnion t) (S.biUnion t') := by
        rw [Finset.disjoint_left]
        intro j hjA hjS
        obtain ⟨x, _, hj'⟩ := Finset.mem_biUnion.mp hjS
        exact (Finset.mem_sdiff.mp hj').2 hjA
      have hbi_card : ((A ∪ Y).biUnion t).card = (A.biUnion t).card + (S.biUnion t').card := by
        rw [hbi_eq, Finset.card_union_of_disjoint hbi_disj]
      dsimp only [defic] at hmax
      rw [hcard_union, hbi_card, hY_card] at hmax
      omega
    obtain ⟨f, hfinj, hfmem⟩ :=
      (Finset.all_card_le_biUnion_card_iff_existsInjective' t').mp hHall
    exact ⟨f, hfinj, fun x => Finset.sdiff_subset (hfmem x)⟩

/-! ### Section 3: Probabilistic Existence of Expanding Cop Teams (Finite Counting) -/

private lemma card_filter_hit_eq {K : Type*} [Fintype K] [DecidableEq K]
    (M : ℕ) (S : Finset K) (I : Finset (Fin M)) :
    (Finset.univ.filter (fun c : Fin M → K =>
        Finset.univ.filter (fun j : Fin M => c j ∈ S) = I)).card =
      S.card ^ I.card * (Fintype.card K - S.card) ^ (M - I.card) := by
  classical
  let A : Finset (Fin M → K) :=
    Finset.univ.filter (fun c : Fin M → K => Finset.univ.filter (fun j => c j ∈ S) = I)
  let B : Finset (Fin M → K) :=
    Fintype.piFinset (fun j : Fin M => if j ∈ I then S else Finset.univ \ S)
  have hAB : A = B := by
    ext c
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h j
      by_cases hj : j ∈ I
      · rw [ite_eq_left hj]
        have : j ∈ Finset.univ.filter (fun j => c j ∈ S) := h ▸ hj
        exact (Finset.mem_filter.mp this).2
      · rw [ite_eq_right hj]
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem => hj ?_⟩
        rw [← h]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩
    · intro h
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hj := h j
      by_cases hI : j ∈ I
      · rw [ite_eq_left hI] at hj
        exact iff_of_true hj hI
      · rw [ite_eq_right hI] at hj
        exact iff_of_false (Finset.mem_sdiff.mp hj).2 hI
  change A.card = _
  rw [hAB, Fintype.card_piFinset]
  have hsplit :
      (∏ j : Fin M, (if j ∈ I then S else Finset.univ \ S).card) =
      (∏ j ∈ I, S.card) * (∏ j ∈ Finset.univ \ I, (Finset.univ \ S).card) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ I)]
    congr 1
    · rw [show Finset.univ.filter (· ∈ I) = I by ext; simp]
      exact Finset.prod_congr rfl fun j hj => by rw [ite_eq_left hj]
    · rw [show Finset.univ.filter (fun j => j ∉ I) = Finset.univ \ I by ext; simp]
      exact Finset.prod_congr rfl fun j hj => by rw [ite_eq_right (Finset.mem_sdiff.mp hj).2]
  rw [hsplit, Finset.prod_const, Finset.prod_const]
  have hcard_compl_S : (Finset.univ \ S).card = Fintype.card K - S.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  have hcard_compl_I : (Finset.univ \ I).card = M - I.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  rw [hcard_compl_S, hcard_compl_I]

private lemma card_bad_functions {K : Type*} [Fintype K] [DecidableEq K]
    (M : ℕ) (S : Finset K) (k : ℕ) :
    (Finset.univ.filter (fun c : Fin M → K =>
        (Finset.univ.filter (fun j : Fin M => c j ∈ S)).card < k)).card =
      ∑ r ∈ Finset.range k,
        M.choose r * S.card ^ r * (Fintype.card K - S.card) ^ (M - r) := by
  classical
  let hit : (Fin M → K) → Finset (Fin M) := fun c => Finset.univ.filter (fun j => c j ∈ S)
  let Bad := Finset.univ.filter (fun c : Fin M → K => (hit c).card < k)
  let GoodI := (Finset.univ : Finset (Fin M)).powerset.filter (fun I => I.card < k)
  have hpart :
      Bad.card = ∑ I ∈ GoodI, (Finset.univ.filter (fun c : Fin M → K => hit c = I)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext c
      simp only [Bad, GoodI, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_powerset]
      constructor
      · intro hlt
        exact ⟨hit c, ⟨Finset.subset_univ _, hlt⟩, rfl⟩
      · rintro ⟨I, ⟨_, hI⟩, hEq⟩
        rwa [hEq]
    · intro I _ J _ hIJ
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro c h1 h2
      have h1' := (Finset.mem_filter.mp h1).2
      have h2' := (Finset.mem_filter.mp h2).2
      exact hIJ (h1'.symm.trans h2')
  rw [hpart]
  have hsum_I :
      ∑ I ∈ GoodI, (Finset.univ.filter (fun c : Fin M → K => hit c = I)).card =
      ∑ r ∈ Finset.range k, ∑ I ∈ (Finset.univ : Finset (Fin M)).powersetCard r,
        (Finset.univ.filter (fun c : Fin M → K => hit c = I)).card := by
    rw [← Finset.sum_biUnion]
    · congr 1
      ext I
      simp only [GoodI, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
        Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
      constructor
      · intro h; exact ⟨I.card, h, rfl⟩
      · rintro ⟨r, hr, hcard⟩; rwa [hcard]
    · intro r₁ _ r₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro I h1 h2
      exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
  rw [hsum_I]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hconst : ∀ I ∈ (Finset.univ : Finset (Fin M)).powersetCard r,
      (Finset.univ.filter (fun c : Fin M → K => hit c = I)).card =
        S.card ^ r * (Fintype.card K - S.card) ^ (M - r) := by
    intro I hI
    rw [card_filter_hit_eq, (Finset.mem_powersetCard.mp hI).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]

private lemma sum_half_pow_lt_one (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, (1 / 2 : ℝ) ^ k < 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
    -- Prove stronger invariant: sum = 1 - (1/2)^m
    suffices h : ∑ k ∈ Finset.Icc 1 (m + 1), (1 / 2 : ℝ) ^ k = 1 - (1 / 2 : ℝ) ^ (m + 1) by
      rw [h]
      have : (0 : ℝ) < (1 / 2 : ℝ) ^ (m + 1) := by positivity
      linarith
    clear ih
    induction m + 1 with
    | zero => simp
    | succ d ihd =>
      have hIcc' : Finset.Icc 1 (d + 1) = insert (d + 1) (Finset.Icc 1 d) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc', Finset.sum_insert (by simp), ihd]
      ring

private lemma bad_fraction_le {K : Type*} [Fintype K] [DecidableEq K]
    (hm : 0 < Fintype.card K) (M : ℕ) (S : Finset K) (k : ℕ) :
    ((Finset.univ.filter (fun c : Fin M → K =>
        (Finset.univ.filter (fun j : Fin M => c j ∈ S)).card < k)).card : ℝ) /
      ((Fintype.card K : ℝ) ^ M) ≤
    (2 : ℝ) ^ k * Real.exp (-(M : ℝ) * (S.card : ℝ) / (2 * (Fintype.card K : ℝ))) := by
  classical
  set m : ℕ := Fintype.card K
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hS_le : S.card ≤ m := Finset.card_le_univ S
  set q : ℝ := (S.card : ℝ) / (m : ℝ)
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := (div_le_one hm_pos).mpr (Nat.cast_le.mpr hS_le)
  have h1mq : 1 - q = ((m - S.card : ℕ) : ℝ) / (m : ℝ) := by
    rw [Nat.cast_sub hS_le, sub_div, div_self hm_pos.ne']
  rw [card_bad_functions]
  push_cast
  have hsum_div :
      (∑ r ∈ Finset.range k, (M.choose r : ℝ) * (S.card : ℝ) ^ r * ((m - S.card : ℕ) : ℝ) ^ (M - r)) /
        (m : ℝ) ^ M =
      ∑ r ∈ Finset.range k,
        (M.choose r : ℝ) * (S.card : ℝ) ^ r * ((m - S.card : ℕ) : ℝ) ^ (M - r) / (m : ℝ) ^ M := by
    rw [div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => (div_eq_mul_inv _ _).symm
  rw [hsum_div]
  have hterm : ∀ r ∈ Finset.range k,
      (M.choose r : ℝ) * (S.card : ℝ) ^ r * ((m - S.card : ℕ) : ℝ) ^ (M - r) / (m : ℝ) ^ M ≤
      (2 : ℝ) ^ k *
        (if r ≤ M then (M.choose r : ℝ) * (q / 2) ^ r * (1 - q) ^ (M - r) else 0) := by
    intro r hr
    by_cases hrM : r ≤ M
    · rw [ite_eq_left hrM]
      have hpow_split : (m : ℝ) ^ M = (m : ℝ) ^ r * (m : ℝ) ^ (M - r) := by
        rw [← pow_add, Nat.add_sub_of_le hrM]
      have hrew :
          (M.choose r : ℝ) * (S.card : ℝ) ^ r * ((m - S.card : ℕ) : ℝ) ^ (M - r) / (m : ℝ) ^ M =
          (M.choose r : ℝ) * q ^ r * (1 - q) ^ (M - r) := by
        rw [hpow_split, h1mq, div_pow, div_pow]
        field_simp [hm_pos.ne']
      rw [hrew]
      have hlt : r < k := Finset.mem_range.mp hr
      have h2ge : (1 : ℝ) ≤ (2 : ℝ) ^ k / (2 : ℝ) ^ r := by
        rw [one_le_div (by positivity)]
        exact pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt hlt)
      have hq_nonneg : 0 ≤ (M.choose r : ℝ) * q ^ r * (1 - q) ^ (M - r) := by
        have : 0 ≤ 1 - q := by linarith
        positivity
      calc (M.choose r : ℝ) * q ^ r * (1 - q) ^ (M - r)
          = 1 * ((M.choose r : ℝ) * q ^ r * (1 - q) ^ (M - r)) := (one_mul _).symm
        _ ≤ ((2 : ℝ) ^ k / (2 : ℝ) ^ r) * ((M.choose r : ℝ) * q ^ r * (1 - q) ^ (M - r)) :=
            mul_le_mul_of_nonneg_right h2ge hq_nonneg
        _ = (2 : ℝ) ^ k * ((M.choose r : ℝ) * (q / 2) ^ r * (1 - q) ^ (M - r)) := by
            have hq2 : (q / 2) ^ r = q ^ r / (2 : ℝ) ^ r := div_pow q 2 r
            rw [hq2]; ring
    · rw [ite_eq_right hrM, mul_zero]
      have hch : M.choose r = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hrM)
      simp [hch]
  calc ∑ r ∈ Finset.range k,
        (M.choose r : ℝ) * (S.card : ℝ) ^ r * ((m - S.card : ℕ) : ℝ) ^ (M - r) / (m : ℝ) ^ M
      ≤ ∑ r ∈ Finset.range k, (2 : ℝ) ^ k *
          (if r ≤ M then (M.choose r : ℝ) * (q / 2) ^ r * (1 - q) ^ (M - r) else 0) :=
        Finset.sum_le_sum hterm
    _ = (2 : ℝ) ^ k * ∑ r ∈ Finset.range k,
          (if r ≤ M then (M.choose r : ℝ) * (q / 2) ^ r * (1 - q) ^ (M - r) else 0) := by
        rw [← Finset.mul_sum]
    _ ≤ (2 : ℝ) ^ k * ∑ r ∈ Finset.range (M + 1),
          (M.choose r : ℝ) * (q / 2) ^ r * (1 - q) ^ (M - r) := by
        gcongr
        have hsub : (Finset.range k).filter (· ≤ M) ⊆ Finset.range (M + 1) := by
          intro r hr
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hr).2)
        rw [← Finset.sum_filter]
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ => ?_
        have : 0 ≤ 1 - q := by linarith
        positivity
    _ = (2 : ℝ) ^ k * (q / 2 + (1 - q)) ^ M := by
        congr 1
        rw [add_pow]
        refine Finset.sum_congr rfl fun r _ => by ring
    _ = (2 : ℝ) ^ k * (1 - q / 2) ^ M := by
        congr 2; ring
    _ ≤ (2 : ℝ) ^ k * (Real.exp (-q / 2)) ^ M := by
        have h1 : 0 ≤ 1 - q / 2 := by linarith
        have h2 : 1 - q / 2 ≤ Real.exp (-q / 2) := by
          have := Real.add_one_le_exp (-q / 2)
          linarith
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1 h2 M) (by positivity)
    _ = (2 : ℝ) ^ k * Real.exp (-(M : ℝ) * (S.card : ℝ) / (2 * (m : ℝ))) := by
        rw [← Real.exp_nat_mul]
        congr 2
        dsimp only [q]
        ring

private lemma exists_good_team {K : Type*} [Fintype K] [DecidableEq K]
    (hm : 0 < Fintype.card K) (M : ℕ) (ball : Finset K → Finset K)
    (α : ℝ)
    (hM : 2 * (Fintype.card K : ℝ) * Real.exp (-(M : ℝ) * α / (2 * (Fintype.card K : ℝ))) ≤ 1 / 2) :
    ∃ c : Fin M → K, ∀ X : Finset K, X.Nonempty →
      α * (X.card : ℝ) ≤ ((ball X).card : ℝ) →
      X.card ≤ (Finset.univ.filter (fun j : Fin M => c j ∈ ball X)).card := by
  classical
  set m : ℕ := Fintype.card K
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have htot_pos : (0 : ℝ) < (m : ℝ) ^ M := pow_pos hm_pos M
  let BadOf : Finset K → Finset (Fin M → K) := fun X =>
    Finset.univ.filter (fun c : Fin M → K =>
      (Finset.univ.filter (fun j : Fin M => c j ∈ ball X)).card < X.card)
  let ExpSets : Finset (Finset K) :=
    (Finset.univ : Finset K).powerset.filter (fun X => X.Nonempty ∧ α * (X.card : ℝ) ≤ ((ball X).card : ℝ))
  let AllBad : Finset (Fin M → K) := ExpSets.biUnion BadOf
  suffices hlt : (AllBad.card : ℝ) < (m : ℝ) ^ M by
    have hcard_univ : (Finset.univ : Finset (Fin M → K)).card = m ^ M := by
      simp [m]
    have hlt_nat : AllBad.card < (Finset.univ : Finset (Fin M → K)).card := by
      rw [hcard_univ]
      exact_mod_cast hlt
    have hne : (Finset.univ \ AllBad).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsub : Finset.univ ⊆ AllBad := Finset.sdiff_eq_empty_iff_subset.mp hemp
      exact absurd (Finset.card_le_card hsub) (not_le_of_gt hlt_nat)
    obtain ⟨c, hc⟩ := hne
    refine ⟨c, fun X hXne hXexp => ?_⟩
    by_contra hltc
    push Not at hltc
    have hmem_exp : X ∈ ExpSets :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ X), hXne, hXexp⟩
    have hmem_bad : c ∈ BadOf X :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hltc⟩
    exact (Finset.mem_sdiff.mp hc).2 (Finset.mem_biUnion.mpr ⟨X, hmem_exp, hmem_bad⟩)
  -- Bound AllBad.card / m^M < 1
  rw [← div_lt_one htot_pos]
  have h1 : (AllBad.card : ℝ) / (m : ℝ) ^ M ≤ ∑ X ∈ ExpSets, ((BadOf X).card : ℝ) / (m : ℝ) ^ M := by
    have hsd : (∑ X ∈ ExpSets, ((BadOf X).card : ℝ)) / (m : ℝ) ^ M =
        ∑ X ∈ ExpSets, ((BadOf X).card : ℝ) / (m : ℝ) ^ M := by
      rw [div_eq_mul_inv, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => (div_eq_mul_inv _ _).symm
    rw [← hsd]
    gcongr
    exact_mod_cast Finset.card_biUnion_le
  have h2 : ∀ X ∈ ExpSets,
      ((BadOf X).card : ℝ) / (m : ℝ) ^ M ≤
      (2 * Real.exp (-(M : ℝ) * α / (2 * (m : ℝ)))) ^ X.card := by
    intro X hX
    have hXexp : α * (X.card : ℝ) ≤ ((ball X).card : ℝ) := (Finset.mem_filter.mp hX).2.2
    have hb := bad_fraction_le hm M (ball X) X.card
    calc ((BadOf X).card : ℝ) / (m : ℝ) ^ M
        ≤ (2 : ℝ) ^ X.card * Real.exp (-(M : ℝ) * ((ball X).card : ℝ) / (2 * (m : ℝ))) := hb
      _ ≤ (2 : ℝ) ^ X.card * Real.exp (-(M : ℝ) * (α * (X.card : ℝ)) / (2 * (m : ℝ))) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          have hmul : (M : ℝ) * (α * (X.card : ℝ)) ≤ (M : ℝ) * ((ball X).card : ℝ) :=
            mul_le_mul_of_nonneg_left hXexp (Nat.cast_nonneg M)
          have h2m : (0 : ℝ) < 2 * (m : ℝ) := by positivity
          exact div_le_div_of_nonneg_right (by linarith) h2m.le
      _ = (2 * Real.exp (-(M : ℝ) * α / (2 * (m : ℝ)))) ^ X.card := by
          rw [mul_pow, ← Real.exp_nat_mul]
          congr 2; ring
  have h3 : ∑ X ∈ ExpSets, ((BadOf X).card : ℝ) / (m : ℝ) ^ M ≤
      ∑ k ∈ Finset.Icc 1 m, (m.choose k : ℝ) *
        (2 * Real.exp (-(M : ℝ) * α / (2 * (m : ℝ)))) ^ k := by
    calc ∑ X ∈ ExpSets, ((BadOf X).card : ℝ) / (m : ℝ) ^ M
        ≤ ∑ X ∈ ExpSets, (2 * Real.exp (-(M : ℝ) * α / (2 * (m : ℝ)))) ^ X.card :=
          Finset.sum_le_sum h2
      _ ≤ ∑ X ∈ (Finset.univ : Finset K).powerset.filter (fun X => X.Nonempty),
            (2 * Real.exp (-(M : ℝ) * α / (2 * (m : ℝ)))) ^ X.card := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro X hX
          have hf := Finset.mem_filter.mp hX
          exact Finset.mem_filter.mpr ⟨hf.1, hf.2.1⟩
      _ = ∑ k ∈ Finset.Icc 1 m, ∑ X ∈ (Finset.univ : Finset K).powersetCard k,
            (2 * Real.exp (-(M : ℝ) * α / (2 * (m : ℝ)))) ^ X.card := by
          rw [← Finset.sum_biUnion]
          · congr 1
            ext X
            simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
              Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_powersetCard]
            constructor
            · intro hne
              refine ⟨X.card, ⟨Nat.one_le_iff_ne_zero.mpr (Finset.card_ne_zero.mpr hne),
                Finset.card_le_univ X⟩, rfl⟩
            · rintro ⟨k, ⟨hk1, _⟩, hcard⟩
              exact Finset.card_ne_zero.mp (by omega)
          · intro k₁ _ k₂ _ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro X h1 h2
            exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
      _ = ∑ k ∈ Finset.Icc 1 m, (m.choose k : ℝ) *
            (2 * Real.exp (-(M : ℝ) * α / (2 * (m : ℝ)))) ^ k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          have hc : ∀ X ∈ (Finset.univ : Finset K).powersetCard k,
              (2 * Real.exp (-(M : ℝ) * α / (2 * (m : ℝ)))) ^ X.card =
              (2 * Real.exp (-(M : ℝ) * α / (2 * (m : ℝ)))) ^ k :=
            fun X hX => by rw [(Finset.mem_powersetCard.mp hX).2]
          rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_powersetCard,
            Finset.card_univ, nsmul_eq_mul]
  have h4 : ∑ k ∈ Finset.Icc 1 m, (m.choose k : ℝ) *
        (2 * Real.exp (-(M : ℝ) * α / (2 * (m : ℝ)))) ^ k ≤
      ∑ k ∈ Finset.Icc 1 m, (1 / 2 : ℝ) ^ k := by
    refine Finset.sum_le_sum fun k _ => ?_
    have hch : (m.choose k : ℝ) ≤ (m : ℝ) ^ k := by
      exact_mod_cast Nat.choose_le_pow m k
    calc (m.choose k : ℝ) * (2 * Real.exp (-(M : ℝ) * α / (2 * (m : ℝ)))) ^ k
        ≤ (m : ℝ) ^ k * (2 * Real.exp (-(M : ℝ) * α / (2 * (m : ℝ)))) ^ k := by
          gcongr
      _ = (2 * (m : ℝ) * Real.exp (-(M : ℝ) * α / (2 * (m : ℝ)))) ^ k := by
          rw [← mul_pow]; congr 1; ring
      _ ≤ (1 / 2 : ℝ) ^ k := by
          gcongr
  exact lt_of_le_of_lt (h1.trans (h3.trans h4)) (sum_half_pow_lt_one m)

/-! ### Section 4: Isometric Path Peeling & Guarding + Scott–Sudakov Chase -/

private structure PeeledPath {V : Type*} (G : SimpleGraph V) (S : Finset V) (L : ℕ) where
  u : {x // x ∈ S}
  v : {x // x ∈ S}
  w : (G.induce (S : Set V)).Walk u v
  isShortest : w.length = (G.induce (S : Set V)).dist u v
  len_ge : L ≤ w.length

private noncomputable def PeeledPath.verts {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} {L : ℕ} (P : PeeledPath G S L) : Finset V :=
  (P.w.support.map Subtype.val).toFinset

private lemma PeeledPath.verts_subset {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} {L : ℕ} (P : PeeledPath G S L) : P.verts ⊆ S := by
  intro x hx
  simp only [PeeledPath.verts, List.mem_toFinset, List.mem_map] at hx
  obtain ⟨y, _, rfl⟩ := hx
  exact y.2

private lemma PeeledPath.card_verts {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} {L : ℕ} (P : PeeledPath G S L) : L + 1 ≤ P.verts.card := by
  have hpath : P.w.IsPath := P.w.isPath_of_length_eq_dist P.isShortest
  have hnodup : (P.w.support.map Subtype.val).Nodup :=
    hpath.support_nodup.map Subtype.val_injective
  have hcard : P.verts.card = (P.w.support.map Subtype.val).length :=
    List.toFinset_card_of_nodup hnodup
  have hlen := P.len_ge
  rw [hcard, List.length_map, SimpleGraph.Walk.length_support]
  omega

private structure Peeling {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (L : ℕ) where
  q : ℕ
  sets : Fin (q + 1) → Finset V
  sets_zero : sets 0 = Finset.univ
  paths : ∀ j : Fin q, PeeledPath G (sets j.castSucc) L
  sets_succ : ∀ j : Fin q, sets j.succ = sets j.castSucc \ (paths j).verts
  small_diam : ∀ u v : {x // x ∈ sets (Fin.last q)},
    (G.induce (sets (Fin.last q) : Set V)).Reachable u v →
    (G.induce (sets (Fin.last q) : Set V)).dist u v < L

private lemma peeling_sets_antitone {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {L : ℕ}
    (P : Peeling G L) {a b : Fin (P.q + 1)} (hab : a ≤ b) : P.sets b ⊆ P.sets a := by
  obtain ⟨a, ha⟩ := a
  obtain ⟨b, hb⟩ := b
  change a ≤ b at hab
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; exact Finset.Subset.rfl
  | succ b ih =>
    by_cases h : a = b + 1
    · subst h; exact Finset.Subset.rfl
    · have hab' : a ≤ b := by omega
      have hstep : P.sets ⟨b + 1, hb⟩ ⊆ P.sets ⟨b, by omega⟩ := by
        have hs := P.sets_succ ⟨b, by omega⟩
        simpa [Fin.succ, Fin.castSucc] using hs.symm ▸ Finset.sdiff_subset
      exact hstep.trans (ih (by omega) hab')

private lemma peeling_card_bound {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {L : ℕ} (P : Peeling G L) : P.q * (L + 1) ≤ Fintype.card V := by
  have hstep : ∀ k : ℕ, (hk : k ≤ P.q) →
      (P.sets ⟨k, Nat.lt_succ_of_le hk⟩).card + k * (L + 1) ≤ Fintype.card V := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [P.sets_zero]
    | succ k ih =>
      intro hk
      have ih' := ih (Nat.le_of_succ_le hk)
      let j : Fin P.q := ⟨k, hk⟩
      have hsucc := P.sets_succ j
      have hsub := (P.paths j).verts_subset
      have hcard_sdiff : (P.sets j.succ).card + (P.paths j).verts.card = (P.sets j.castSucc).card := by
        rw [hsucc, Finset.card_sdiff_add_card_eq_card hsub]
      have hverts := (P.paths j).card_verts
      have h1 : (P.sets ⟨k + 1, Nat.lt_succ_of_le hk⟩).card = (P.sets j.succ).card := rfl
      have h2 : (P.sets ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩).card = (P.sets j.castSucc).card := rfl
      rw [h1]
      rw [h2] at ih'
      have hmul : (k + 1) * (L + 1) = k * (L + 1) + (L + 1) := by ring
      omega
  have := hstep P.q (le_refl P.q)
  omega

private lemma exists_peeling_from {V : Type*} [DecidableEq V] (G : SimpleGraph V) (L : ℕ) :
    ∀ n : ℕ, ∀ S : Finset V, S.card ≤ n →
      ∃ (q : ℕ) (sets : Fin (q + 1) → Finset V)
        (_ : sets 0 = S)
        (paths : ∀ j : Fin q, PeeledPath G (sets j.castSucc) L)
        (_ : ∀ j : Fin q, sets j.succ = sets j.castSucc \ (paths j).verts),
        ∀ u v : {x // x ∈ sets (Fin.last q)},
          (G.induce (sets (Fin.last q) : Set V)).Reachable u v →
          (G.induce (sets (Fin.last q) : Set V)).dist u v < L := by
  intro n
  induction n with
  | zero =>
    intro S hS
    have hemp : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hS)
    refine ⟨0, fun _ => S, rfl, fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun u => ?_⟩
    subst hemp; exact (Finset.notMem_empty u.1 u.2).elim
  | succ n ih =>
    intro S hS
    by_cases hdiam : ∀ u v : {x // x ∈ S},
        (G.induce (S : Set V)).Reachable u v → (G.induce (S : Set V)).dist u v < L
    · exact ⟨0, fun _ => S, rfl, fun j => Fin.elim0 j, fun j => Fin.elim0 j, hdiam⟩
    · push Not at hdiam
      obtain ⟨u, v, hreach, hge⟩ := hdiam
      obtain ⟨w, hw⟩ := hreach.exists_walk_length_eq_dist
      let P0 : PeeledPath G S L := ⟨u, v, w, hw, hw ▸ hge⟩
      let S' : Finset V := S \ P0.verts
      have hS'_card : S'.card ≤ n := by
        have hsub := P0.verts_subset
        have hvc := P0.card_verts
        have hsd : S'.card + P0.verts.card = S.card :=
          Finset.card_sdiff_add_card_eq_card hsub
        omega
      obtain ⟨q', sets', hsets0', paths', hsucc', hdiam'⟩ := ih S' hS'_card
      let sets : Fin (q' + 1 + 1) → Finset V := Fin.cons S sets'
      have hsets0 : sets 0 = S := rfl
      have hsets_succ_eq : ∀ j : Fin (q' + 1), sets j.succ = sets' j := fun j => rfl
      let paths : ∀ j : Fin (q' + 1), PeeledPath G (sets j.castSucc) L :=
        Fin.cases P0 (fun j => paths' j)
      refine ⟨q' + 1, sets, hsets0, paths, ?_, ?_⟩
      · intro j
        refine Fin.cases ?_ ?_ j
        · show sets' 0 = S \ P0.verts
          exact hsets0'
        · intro j'
          exact hsucc' j'
      · exact hdiam'

private noncomputable def mkPeeling {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (L : ℕ) : Peeling G L := by
  have hex := exists_peeling_from G L (Fintype.card V) Finset.univ (by simp)
  exact ⟨hex.choose, hex.choose_spec.choose, hex.choose_spec.choose_spec.choose,
    hex.choose_spec.choose_spec.choose_spec.choose,
    hex.choose_spec.choose_spec.choose_spec.choose_spec.choose,
    hex.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec⟩

/-- Projection of a vertex `r ∈ S` onto a peeled shortest path `P`. -/
private noncomputable def peeledProj {V : Type*} {G : SimpleGraph V} {S : Finset V} {L : ℕ}
    (P : PeeledPath G S L) (r : {x // x ∈ S}) : ℕ :=
  min ((G.induce (S : Set V)).dist P.u r) P.w.length

private lemma peeledProj_le {V : Type*} {G : SimpleGraph V} {S : Finset V} {L : ℕ}
    (P : PeeledPath G S L) (r : {x // x ∈ S}) : peeledProj P r ≤ P.w.length :=
  Nat.min_le_right _ _

private lemma getVert_peeledProj_eq_of_mem {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} {L : ℕ} (P : PeeledPath G S L) (r : {x // x ∈ S})
    (hr : r.1 ∈ P.verts) : (P.w.getVert (peeledProj P r)).1 = r.1 := by
  have hmem : r ∈ P.w.support := by
    simp only [PeeledPath.verts, List.mem_toFinset, List.mem_map] at hr
    obtain ⟨y, hy, hyr⟩ := hr
    have : y = r := Subtype.ext hyr
    rwa [← this]
  obtain ⟨hgv, hle⟩ := getVert_eq_of_mem_support_shortest P.w P.isShortest hmem
  dsimp only [peeledProj]
  rw [Nat.min_eq_left hle, hgv]

private lemma step_of_induce_step {V : Type*} {G : SimpleGraph V} {S : Finset V}
    {u v : {x // x ∈ S}} (h : Step (G.induce (S : Set V)) u v) : Step G u.1 v.1 := by
  rcases h with rfl | hadj
  · exact Or.inl rfl
  · exact Or.inr hadj

private lemma induce_step_of_step {V : Type*} {G : SimpleGraph V} {S : Finset V}
    {u v : {x // x ∈ S}} (h : Step G u.1 v.1) : Step (G.induce (S : Set V)) u v := by
  rcases h with heq | hadj
  · exact Or.inl (Subtype.ext heq)
  · exact Or.inr hadj

/-- Guard invariant: every guard `j < p` is within 1 path-step of `peeledProj` whenever `r ∈ sets j`. -/
private def GuardsLocked {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {L : ℕ}
    (P : Peeling G L) (p : ℕ) (g : Fin P.q → V) (r : V) : Prop :=
  ∀ j : Fin P.q, j.1 < p → ∀ hr : r ∈ P.sets j.castSucc,
    ∃ pos ≤ (P.paths j).w.length,
      g j = ((P.paths j).w.getVert pos).1 ∧
      natClose pos (peeledProj (P.paths j) ⟨r, hr⟩)

/-- If `GuardsLocked` holds and `r ∉ P.sets ⟨p, hp⟩`, the guards catch `r` in 1 round! -/
private lemma guards_catch_if_outside {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {L : ℕ}
    {I₂ : Type*} (P : Peeling G L) {p : ℕ} (hp : p ≤ P.q)
    {g : Fin P.q → V} {ch : I₂ → V} {r : V}
    (hlock : GuardsLocked P p g r) (hout : r ∉ P.sets ⟨p, Nat.lt_succ_of_le hp⟩) :
    CopsCatchWithin' G (Fin P.q ⊕ I₂) 1 (Sum.elim g ch) r := by
  classical
  -- Find the first index k < p where r ∉ P.sets (k + 1)
  have hex : ∃ k : ℕ, ∃ hk : k < p, r ∈ P.sets ⟨k, by omega⟩ ∧ r ∉ P.sets ⟨k + 1, by omega⟩ := by
    by_contra hnone
    push Not at hnone
    have hall : ∀ k : ℕ, (hk : k ≤ p) → r ∈ P.sets ⟨k, by omega⟩ := by
      intro k
      induction k with
      | zero => intro _; rw [show (⟨0, _⟩ : Fin (P.q + 1)) = 0 from rfl, P.sets_zero]; exact Finset.mem_univ r
      | succ k ih =>
        intro hk
        exact hnone k hk (ih (Nat.le_of_succ_le hk))
    exact hout (hall p (le_refl p))
  obtain ⟨k, hkp, hrin, hrout⟩ := hex
  let j₀ : Fin P.q := ⟨k, lt_of_lt_of_le hkp hp⟩
  have hrverts : r ∈ (P.paths j₀).verts := by
    have hs := P.sets_succ j₀
    have : r ∉ P.sets j₀.castSucc \ (P.paths j₀).verts := by
      rw [← hs]; exact hrout
    by_contra hnv
    exact this (Finset.mem_sdiff.mpr ⟨hrin, hnv⟩)
  obtain ⟨pos, _, hgpos, hdist⟩ := hlock j₀ hkp hrin
  let g' : Fin P.q → V := Function.update g j₀ r
  refine Or.inr ⟨Sum.elim g' ch, ?_, Or.inl ⟨Sum.inl j₀, by simp [g']⟩⟩
  intro idx
  rcases idx with j | idx₂
  · by_cases hj : j = j₀
    · subst hj
      simp only [Sum.elim_inl, g', Function.update_self]
      have hgv := getVert_peeledProj_eq_of_mem (P.paths j₀) ⟨r, hrin⟩ hrverts
      dsimp only at hgv
      rw [hgpos, ← hgv]
      exact step_of_induce_step (step_getVert_of_natClose (P.paths j₀).w hdist)
    · simp [g', hj, Step]
  · exact Or.inl rfl

/-- One-round update for locked guards when `r ∈ P.sets ⟨p, hp⟩`: they advance to `peeledProj`,
preserving `GuardsLocked` after ANY robber step `r → r'`. -/
private lemma guards_advance_locked {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {L : ℕ}
    (P : Peeling G L) {p : ℕ} (hp : p ≤ P.q) {g : Fin P.q → V} {r : V}
    (hlock : GuardsLocked P p g r) (hr : r ∈ P.sets ⟨p, Nat.lt_succ_of_le hp⟩)
    (g_rest : Fin P.q → V) (hrest : ∀ j : Fin P.q, p ≤ j.1 → Step G (g j) (g_rest j)) :
    ∃ g' : Fin P.q → V,
      (∀ j : Fin P.q, Step G (g j) (g' j)) ∧
      (∀ j : Fin P.q, p ≤ j.1 → g' j = g_rest j) ∧
      (∀ r', Step G r r' → GuardsLocked P p g' r') := by
  classical
  have hrin_j : ∀ j : Fin P.q, j.1 < p → r ∈ P.sets j.castSucc := fun j hj =>
    peeling_sets_antitone P (show j.castSucc ≤ ⟨p, Nat.lt_succ_of_le hp⟩ by exact Nat.le_of_lt hj) hr
  let g' : Fin P.q → V := fun j =>
    if hj : j.1 < p then
      ((P.paths j).w.getVert (peeledProj (P.paths j) ⟨r, hrin_j j hj⟩)).1
    else g_rest j
  refine ⟨g', ?_, ?_, ?_⟩
  · intro j
    by_cases hj : j.1 < p
    · simp only [g', dite_eq_left hj]
      obtain ⟨pos, _, hgpos, hdist⟩ := hlock j hj (hrin_j j hj)
      rw [hgpos]
      exact step_of_induce_step (step_getVert_of_natClose (P.paths j).w hdist)
    · simp only [g', dite_eq_right hj]
      exact hrest j (Nat.le_of_not_lt hj)
  · intro j hj
    simp only [g', dite_eq_right (Nat.not_lt_of_ge hj)]
  · intro r' hrr' j hj hr'
    refine ⟨peeledProj (P.paths j) ⟨r, hrin_j j hj⟩, peeledProj_le _ _, ?_, ?_⟩
    · simp only [g', dite_eq_left hj]
    · exact natClose_min_dist (induce_step_of_step hrr')

/-- Monotonicity of `CopsCatchWithin'` in the round count. -/
private lemma copsCatchWithin'_mono {V I : Type*} {G : SimpleGraph V} {m₁ m₂ : ℕ}
    (hle : m₁ ≤ m₂) {c : I → V} {r : V} (h : CopsCatchWithin' G I m₁ c r) :
    CopsCatchWithin' G I m₂ c r := by
  induction m₁ generalizing m₂ c r with
  | zero =>
    cases m₂ with
    | zero => exact h
    | succ m₂ => exact Or.inl h
  | succ m₁ ih =>
    cases m₂ with
    | zero => omega
    | succ m₂ =>
      rcases h with hcat | ⟨c', hstep, hwin⟩
      · exact Or.inl hcat
      · refine Or.inr ⟨c', hstep, ?_⟩
        rcases hwin with hcat | hcont
        · exact Or.inl hcat
        · exact Or.inr fun r' hr' => ih (Nat.le_of_succ_le_succ hle) (hcont r' hr')

/-! ### Section 5: Scott–Sudakov Chase inside a Small-Diameter Component -/

/-- Closed ball of radius `R` around a vertex set `X` inside a graph `H`. -/
private noncomputable def graphBall {K : Type*} [Fintype K] [DecidableEq K]
    (H : SimpleGraph K) (R : ℕ) (X : Finset K) : Finset K := by
  classical
  exact Finset.univ.filter (fun y => ∃ x ∈ X, H.Reachable x y ∧ H.dist x y ≤ R)

private lemma mem_graphBall_iff {K : Type*} [Fintype K] [DecidableEq K]
    {H : SimpleGraph K} {R : ℕ} {X : Finset K} {y : K} :
    y ∈ graphBall H R X ↔ ∃ x ∈ X, H.Reachable x y ∧ H.dist x y ≤ R := by
  classical
  simp [graphBall]

private lemma graphBall_step {K : Type*} [Fintype K] [DecidableEq K]
    {H : SimpleGraph K} {R : ℕ} {X : Finset K} {y y' : K}
    (hy : y ∈ graphBall H R X) (hstep : Step H y y') :
    y' ∈ graphBall H (R + 1) X := by
  obtain ⟨x, hxX, hreach, hdist⟩ := mem_graphBall_iff.mp hy
  rw [mem_graphBall_iff]
  rcases hstep with rfl | hadj
  · exact ⟨x, hxX, hreach, Nat.le_succ_of_le hdist⟩
  · refine ⟨x, hxX, hreach.trans hadj.reachable, ?_⟩
    have htri := hadj.reachable.dist_triangle_right x
    have h1 : H.dist y y' = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
    omega

private lemma mem_graphBall_one_of_step {K : Type*} [Fintype K] [DecidableEq K]
    {H : SimpleGraph K} {X : Finset K} {x y : K}
    (hx : x ∈ X) (hstep : Step H x y) : y ∈ graphBall H 1 X := by
  rw [mem_graphBall_iff]
  rcases hstep with rfl | hadj
  · exact ⟨x, hx, SimpleGraph.Reachable.refl x, by simp⟩
  · exact ⟨x, hx, hadj.reachable, by rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj]⟩

private lemma graphBall_eq_univ_of_diam {K : Type*} [Fintype K] [DecidableEq K]
    {H : SimpleGraph K} (hconn : H.Connected) {R : ℕ}
    (hdiam : ∀ u v : K, H.dist u v ≤ R) {X : Finset K} (hX : X.Nonempty) :
    graphBall H R X = Finset.univ := by
  obtain ⟨x, hx⟩ := hX
  ext y
  simp only [mem_graphBall_iff, Finset.mem_univ, iff_true]
  exact ⟨x, hx, hconn x y, hdiam x y⟩

/-- Stage data for one step of the Scott–Sudakov doubling chase. -/
private structure StageData {K : Type*} [DecidableEq K] {M : ℕ} (tMap : K → Finset (Fin M)) where
  L : Finset K
  A : Finset K
  sub : A ⊆ L
  defic : A.Nonempty → (A.biUnion tMap).card < A.card
  matching : ∃ f : {x // x ∈ L \ A} → Fin M, Function.Injective f ∧ ∀ x, f x ∈ tMap x.1

private noncomputable def mkStageData {K : Type*} [DecidableEq K] {M : ℕ}
    (L : Finset K) (tMap : K → Finset (Fin M)) : StageData tMap := by
  have hex := deficiency_hall L tMap
  exact ⟨L, hex.choose, hex.choose_spec.1, hex.choose_spec.2.1, hex.choose_spec.2.2⟩

private noncomputable def buildStageSeq {K : Type*} [Fintype K] [DecidableEq K]
    (H : SimpleGraph K) {t M : ℕ} (tMap : Fin (t + 1) → K → Finset (Fin M)) (r₀ : K) :
    (i : ℕ) → (hi : i ≤ t) → StageData (tMap ⟨i, Nat.lt_succ_of_le hi⟩)
  | 0, hi => mkStageData {r₀} (tMap ⟨0, Nat.lt_succ_of_le hi⟩)
  | i + 1, hi =>
    let prev := buildStageSeq H tMap r₀ i (Nat.le_of_succ_le hi)
    mkStageData (graphBall H (2 ^ i) prev.A) (tMap ⟨i + 1, Nat.lt_succ_of_le hi⟩)

/-- Phase 3: Once the robber is trapped in a small-diameter component `K` and the `(t + 1) * M`
chase cops are positioned at good teams `C : Fin (t + 1) → Fin M → K`, they capture the robber! -/
private lemma chase_in_component {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {t M : ℕ} (P : Peeling G (2 ^ t))
    (K : Finset V) (hK_sub : K ⊆ P.sets (Fin.last P.q))
    (hK_closed : ∀ u ∈ K, ∀ v ∈ P.sets (Fin.last P.q), G.Adj u v → v ∈ K)
    (hK_conn : (G.induce (K : Set V)).Connected)
    (hK_diam : ∀ u v : {x // x ∈ K}, (G.induce (K : Set V)).dist u v ≤ 2 ^ t)
    (α : ℝ) (hα_pos : 0 < α) (hα_pow : α ^ (t + 1) ≤ (K.card : ℝ))
    (C : Fin (t + 1) → Fin M → {x // x ∈ K})
    (hC_good : ∀ i : Fin (t + 1), ∀ X : Finset {x // x ∈ K}, X.Nonempty →
      α * (X.card : ℝ) ≤ ((graphBall (G.induce (K : Set V)) (2 ^ i.1) X).card : ℝ) →
      X.card ≤ (Finset.univ.filter (fun j : Fin M =>
        C i j ∈ graphBall (G.induce (K : Set V)) (2 ^ i.1) X)).card)
    {g : Fin P.q → V} {r₀ : {x // x ∈ K}}
    (hlock₀ : GuardsLocked P P.q g r₀.1) :
    ∃ m, CopsCatchWithin' G (Fin P.q ⊕ (Fin (t + 1) × Fin M)) m
      (Sum.elim g (fun ij => (C ij.1 ij.2).1)) r₀.1 := by
  classical
  let H := G.induce (K : Set V)
  let tMap : Fin (t + 1) → {x // x ∈ K} → Finset (Fin M) :=
    fun i x => Finset.univ.filter (fun j => H.dist x (C i j) ≤ 2 ^ i.1)
  have hbiUnion_eq : ∀ (i : Fin (t + 1)) (X : Finset {x // x ∈ K}),
      X.biUnion (tMap i) = Finset.univ.filter (fun j : Fin M => C i j ∈ graphBall H (2 ^ i.1) X) := by
    intro i X
    ext j
    simp only [tMap, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_graphBall_iff]
    constructor
    · rintro ⟨x, hx, hd⟩; exact ⟨x, hx, hK_conn x (C i j), hd⟩
    · rintro ⟨x, hx, _, hd⟩; exact ⟨x, hx, hd⟩
  let stage := buildStageSeq H tMap r₀
  let L : ∀ (i : ℕ), i ≤ t → Finset {x // x ∈ K} := fun i hi => (stage i hi).L
  let A : ∀ (i : ℕ), i ≤ t → Finset {x // x ∈ K} := fun i hi => (stage i hi).A
  have hA_sub : ∀ (i : ℕ) (hi : i ≤ t), A i hi ⊆ L i hi := fun i hi => (stage i hi).sub
  have hA_defic : ∀ (i : ℕ) (hi : i ≤ t), (A i hi).Nonempty →
      ((A i hi).biUnion (tMap ⟨i, Nat.lt_succ_of_le hi⟩)).card < (A i hi).card :=
    fun i hi => (stage i hi).defic
  have hL0 : L 0 (Nat.zero_le t) = {r₀} := rfl
  have hLsucc : ∀ (i : ℕ) (hi : i + 1 ≤ t),
      L (i + 1) hi = graphBall H (2 ^ i) (A i (Nat.le_of_succ_le hi)) := fun _ _ => rfl
  -- Key expansion bound: for every i ≤ t, if A i is nonempty then |B(A i, 2^i)| < α * |A i|
  have hA_noexp : ∀ (i : ℕ) (hi : i ≤ t), (A i hi).Nonempty →
      ((graphBall H (2 ^ i) (A i hi)).card : ℝ) < α * ((A i hi).card : ℝ) := by
    intro i hi hne
    by_contra hge
    push Not at hge
    have hgood : (A i hi).card ≤
        (Finset.univ.filter (fun j : Fin M => C ⟨i, Nat.lt_succ_of_le hi⟩ j ∈
          graphBall H (2 ^ i) (A i hi))).card :=
      hC_good ⟨i, Nat.lt_succ_of_le hi⟩ (A i hi) hne hge
    have hdef := hA_defic i hi hne
    rw [hbiUnion_eq ⟨i, Nat.lt_succ_of_le hi⟩ (A i hi)] at hdef
    dsimp only at hdef
    omega
  -- Induction: |A i| ≤ α ^ i for all i ≤ t
  have hA_card : ∀ (i : ℕ) (hi : i ≤ t), ((A i hi).card : ℝ) ≤ α ^ i := by
    intro i
    induction i with
    | zero =>
      intro hi
      have hsub := hA_sub 0 hi
      rw [hL0] at hsub
      have hc : (A 0 hi).card ≤ 1 := by simpa using Finset.card_le_card hsub
      simp only [pow_zero]
      exact_mod_cast hc
    | succ i ih =>
      intro hi
      have hip : i ≤ t := Nat.le_of_succ_le hi
      by_cases hne : (A i hip).Nonempty
      · have h1 : ((A (i + 1) hi).card : ℝ) ≤ ((graphBall H (2 ^ i) (A i hip)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card (hLsucc i hi ▸ hA_sub (i + 1) hi)
        have h2 := hA_noexp i hip hne
        have h3 := ih hip
        calc ((A (i + 1) hi).card : ℝ)
            ≤ ((graphBall H (2 ^ i) (A i hip)).card : ℝ) := h1
          _ ≤ α * ((A i hip).card : ℝ) := h2.le
          _ ≤ α * α ^ i := mul_le_mul_of_nonneg_left h3 hα_pos.le
          _ = α ^ (i + 1) := by ring
      · have hemp : A i hip = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        have hLemp : L (i + 1) hi = ∅ := by
          rw [hLsucc, hemp]
          ext y; simp [mem_graphBall_iff]
        have hAemp : A (i + 1) hi = ∅ := Finset.subset_empty.mp (hLemp ▸ hA_sub (i + 1) hi)
        rw [hAemp]; simp; positivity
  -- Contradiction at i = t: A t = ∅!
  have hAt_empty : A t (le_refl t) = ∅ := by
    by_contra hne
    have hne' : (A t (le_refl t)).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
    have hball_all : graphBall H (2 ^ t) (A t (le_refl t)) = Finset.univ :=
      graphBall_eq_univ_of_diam hK_conn hK_diam hne'
    have hnoexp := hA_noexp t (le_refl t) hne'
    have hcard_univ_K : (Finset.univ : Finset {x // x ∈ K}).card = K.card := by
      rw [Finset.card_univ, Fintype.card_coe]
    rw [hball_all, hcard_univ_K] at hnoexp
    have hcard_t := hA_card t (le_refl t)
    have hmul : α * ((A t (le_refl t)).card : ℝ) ≤ α ^ (t + 1) := by
      calc α * ((A t (le_refl t)).card : ℝ)
          ≤ α * α ^ t := mul_le_mul_of_nonneg_left hcard_t hα_pos.le
        _ = α ^ (t + 1) := by ring
    linarith
  -- Construct walks for every chase cop (i, j)
  let walkOf : (i : Fin (t + 1)) → (j : Fin M) → Σ v : {x // x ∈ K}, H.Walk (C i j) v := fun i j =>
    let fi := (stage i.1 (Nat.le_of_lt_succ i.2)).matching
    let f := fi.choose
    if hex : ∃ x : {x // x ∈ L i.1 (Nat.le_of_lt_succ i.2) \ A i.1 (Nat.le_of_lt_succ i.2)}, f x = j then
      let x := hex.choose
      ⟨x.1, (hK_conn (C i j) x.1).exists_walk_length_eq_dist.choose⟩
    else
      ⟨C i j, SimpleGraph.Walk.nil⟩
  have hwalk_arrive : ∀ (i : Fin (t + 1)) (x : {x // x ∈ K}),
      x ∈ L i.1 (Nat.le_of_lt_succ i.2) \ A i.1 (Nat.le_of_lt_succ i.2) →
      ∃ j : Fin M, (walkOf i j).2.getVert (2 ^ i.1) = x := by
    intro i x hx
    let hi := Nat.le_of_lt_succ i.2
    let fi := (stage i.1 hi).matching
    let f := fi.choose
    have hfinj : Function.Injective f := fi.choose_spec.1
    have hfmem : ∀ y, f y ∈ tMap i y.1 := fi.choose_spec.2
    let x' : {y // y ∈ L i.1 hi \ A i.1 hi} := ⟨x, hx⟩
    refine ⟨f x', ?_⟩
    have hex : ∃ y : {y // y ∈ L i.1 hi \ A i.1 hi}, f y = f x' := ⟨x', rfl⟩
    have hchoose : hex.choose = x' := hfinj hex.choose_spec
    dsimp only [walkOf]
    rw [dite_eq_left hex]
    have hlen : (hK_conn (C i (f x')) hex.choose.1).exists_walk_length_eq_dist.choose.length ≤ 2 ^ i.1 := by
      rw [(hK_conn (C i (f x')) hex.choose.1).exists_walk_length_eq_dist.choose_spec]
      rw [SimpleGraph.dist_comm, hchoose]
      exact (Finset.mem_filter.mp (hfmem x')).2
    rw [SimpleGraph.Walk.getVert_of_length_le _ hlen, hchoose]
  -- Define chase cop positions at time s
  let chAt : ℕ → (Fin (t + 1) × Fin M) → V := fun s ij =>
    ((walkOf ij.1 ij.2).2.getVert s).1
  have hchAt_zero : chAt 0 = fun ij => (C ij.1 ij.2).1 := by
    funext ij; simp [chAt]
  have hchAt_step : ∀ s ij, Step G (chAt s ij) (chAt (s + 1) ij) := fun s ij =>
    step_of_induce_step (step_getVert_succ (walkOf ij.1 ij.2).2 s)
  -- Helper: coasting from ball radius d up to target radius target
  have coast : ∀ (i : ℕ) (hi : i < t) (m_next : ℕ)
      (hnext : ∀ (g : Fin P.q → V) (r : {x // x ∈ K}),
        GuardsLocked P P.q g r.1 → r ∈ L (i + 1) hi →
        CopsCatchWithin' G (Fin P.q ⊕ (Fin (t + 1) × Fin M)) m_next
          (Sum.elim g (chAt (2 ^ (i + 1) - 1))) r.1)
      (rem : ℕ) (hrem : rem < 2 ^ i)
      (g : Fin P.q → V) (r : {x // x ∈ K}),
      GuardsLocked P P.q g r.1 →
      r ∈ graphBall H (2 ^ i - rem) (A i (Nat.le_of_lt hi)) →
      CopsCatchWithin' G (Fin P.q ⊕ (Fin (t + 1) × Fin M)) (rem + m_next + 1)
        (Sum.elim g (chAt (2 ^ (i + 1) - 1 - rem))) r.1 := by
    intro i hi m_next hnext rem
    induction rem with
    | zero =>
      intro _ g r hlock hball
      simp only [Nat.sub_zero, zero_add] at hball ⊢
      exact copsCatchWithin'_mono (Nat.le_succ m_next) (hnext g r hlock (hLsucc i hi ▸ hball))
    | succ rem ih =>
      intro hrem g r hlock hball
      have hpos_pow : 1 ≤ 2 ^ i := Nat.one_le_two_pow
      have hs_eq : 2 ^ (i + 1) - 1 - (rem + 1) + 1 = 2 ^ (i + 1) - 1 - rem := by
        have : 2 ^ (i + 1) = 2 ^ i + 2 ^ i := by ring
        omega
      have hrS : r.1 ∈ P.sets (Fin.last P.q) := hK_sub r.2
      obtain ⟨g', hgstep, _, hglock⟩ := guards_advance_locked P (le_refl P.q) hlock hrS g
        (fun j hj => (not_lt_of_ge hj j.2).elim)
      refine Or.inr ⟨Sum.elim g' (chAt (2 ^ (i + 1) - 1 - (rem + 1) + 1)), ?_, Or.inr ?_⟩
      · intro idx
        rcases idx with j | ij
        · exact hgstep j
        · exact hchAt_step _ ij
      · intro r' hrr'
        rw [hs_eq]
        by_cases hr'S : r' ∈ P.sets (Fin.last P.q)
        · have hr'K : r' ∈ K := by
            rcases hrr' with rfl | hadj
            · exact r.2
            · exact hK_closed r.1 r.2 r' hr'S hadj
          have hstepH : Step H r ⟨r', hr'K⟩ := induce_step_of_step hrr'
          have hball' : ⟨r', hr'K⟩ ∈ graphBall H (2 ^ i - rem) (A i (Nat.le_of_lt hi)) := by
            have hsub : 2 ^ i - (rem + 1) + 1 = 2 ^ i - rem := by omega
            rw [← hsub]
            exact graphBall_step hball hstepH
          have hrec := ih (Nat.lt_of_succ_lt hrem) g' ⟨r', hr'K⟩ (hglock r' hrr') hball'
          exact copsCatchWithin'_mono (by omega) hrec
        · exact copsCatchWithin'_mono (by omega)
            (guards_catch_if_outside P (le_refl P.q) (hglock r' hrr') hr'S)
  -- Downward induction on stage i from t down to 0
  have stage_win : ∀ (k : ℕ) (hk : k ≤ t),
      ∃ m, ∀ (g : Fin P.q → V) (r : {x // x ∈ K}),
        GuardsLocked P P.q g r.1 → r ∈ L (t - k) (Nat.sub_le t k) →
        CopsCatchWithin' G (Fin P.q ⊕ (Fin (t + 1) × Fin M)) m
          (Sum.elim g (chAt (2 ^ (t - k) - 1))) r.1 := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨1, fun g r hlock hrL => ?_⟩
      have hpow_pos : 1 ≤ 2 ^ t := Nat.one_le_two_pow
      have hsub0 : t - 0 = t := Nat.sub_zero t
      have hrL' : r ∈ L t (le_refl t) \ A t (le_refl t) := by
        rw [hAt_empty, Finset.sdiff_empty]
        simpa [hsub0] using hrL
      obtain ⟨j, hj⟩ := hwalk_arrive (Fin.last t) r hrL'
      have hrS : r.1 ∈ P.sets (Fin.last P.q) := hK_sub r.2
      obtain ⟨g', hgstep, _, _⟩ := guards_advance_locked P (le_refl P.q) hlock hrS g
        (fun j hj => (not_lt_of_ge hj j.2).elim)
      refine Or.inr ⟨Sum.elim g' (chAt (2 ^ (t - 0) - 1 + 1)), ?_, Or.inl ?_⟩
      · intro idx
        rcases idx with jg | ij
        · exact hgstep jg
        · exact hchAt_step _ ij
      · refine ⟨Sum.inr (Fin.last t, j), ?_⟩
        simp only [Sum.elim_inr, chAt, Fin.last]
        have heq : 2 ^ (t - 0) - 1 + 1 = 2 ^ t := by rw [Nat.sub_zero]; omega
        rw [heq]
        exact congrArg Subtype.val hj
    | succ k ih =>
      intro hk
      obtain ⟨m_next, hm_next⟩ := ih (Nat.le_of_succ_le hk)
      set i : ℕ := t - (k + 1) with hi_def
      have hi_lt : i < t := by omega
      have hi1 : i + 1 = t - k := by omega
      have hnext' : ∀ (g : Fin P.q → V) (r : {x // x ∈ K}),
          GuardsLocked P P.q g r.1 → r ∈ L (i + 1) hi_lt →
          CopsCatchWithin' G (Fin P.q ⊕ (Fin (t + 1) × Fin M)) m_next
            (Sum.elim g (chAt (2 ^ (i + 1) - 1))) r.1 := by
        intro g r hlock hrL
        have hrL' : r ∈ L (t - k) (Nat.sub_le t k) := by
          convert hrL using 2
          exact hi1.symm
        have := hm_next g r hlock hrL'
        simpa [hi1] using this
      refine ⟨(2 ^ i - 1) + m_next + 2, fun g r hlock hrL => ?_⟩
      have hpow_pos : 1 ≤ 2 ^ i := Nat.one_le_two_pow
      have hs1 : 2 ^ i - 1 + 1 = 2 ^ i := by omega
      have hrS : r.1 ∈ P.sets (Fin.last P.q) := hK_sub r.2
      obtain ⟨g', hgstep, _, hglock⟩ := guards_advance_locked P (le_refl P.q) hlock hrS g
        (fun j hj => (not_lt_of_ge hj j.2).elim)
      refine Or.inr ⟨Sum.elim g' (chAt (2 ^ i - 1 + 1)), ?_, ?_⟩
      · intro idx
        rcases idx with jg | ij
        · exact hgstep jg
        · exact hchAt_step _ ij
      · by_cases hrA : r ∈ A i (Nat.le_of_lt hi_lt)
        · right
          intro r' hrr'
          by_cases hr'S : r' ∈ P.sets (Fin.last P.q)
          · have hr'K : r' ∈ K := by
              rcases hrr' with rfl | hadj
              · exact r.2
              · exact hK_closed r.1 r.2 r' hr'S hadj
            have hball1 : ⟨r', hr'K⟩ ∈ graphBall H 1 (A i (Nat.le_of_lt hi_lt)) :=
              mem_graphBall_one_of_step hrA (induce_step_of_step hrr')
            have hrem_lt : 2 ^ i - 1 < 2 ^ i := by omega
            have hrad : 2 ^ i - (2 ^ i - 1) = 1 := by omega
            have hball1' : ⟨r', hr'K⟩ ∈ graphBall H (2 ^ i - (2 ^ i - 1)) (A i (Nat.le_of_lt hi_lt)) := by
              rw [hrad]; exact hball1
            have htime : 2 ^ (i + 1) - 1 - (2 ^ i - 1) = 2 ^ i := by
              have : 2 ^ (i + 1) = 2 ^ i + 2 ^ i := by ring
              omega
            rw [hs1, ← htime]
            have hcoast := coast i hi_lt m_next hnext' (2 ^ i - 1) hrem_lt g' ⟨r', hr'K⟩
              (hglock r' hrr') hball1'
            exact copsCatchWithin'_mono (by omega) hcoast
          · exact copsCatchWithin'_mono (by omega)
              (guards_catch_if_outside P (le_refl P.q) (hglock r' hrr') hr'S)
        · left
          have hrD : r ∈ L i (Nat.le_of_lt hi_lt) \ A i (Nat.le_of_lt hi_lt) :=
            Finset.mem_sdiff.mpr ⟨hrL, hrA⟩
          obtain ⟨j, hj⟩ := hwalk_arrive ⟨i, Nat.lt_succ_of_lt hi_lt⟩ r hrD
          refine ⟨Sum.inr (⟨i, Nat.lt_succ_of_lt hi_lt⟩, j), ?_⟩
          simp only [Sum.elim_inr, chAt]
          rw [hs1]
          exact congrArg Subtype.val hj
  obtain ⟨m, hm⟩ := stage_win t (le_refl t)
  refine ⟨m, ?_⟩
  have hr0L : r₀ ∈ L (t - t) (Nat.sub_le t t) := by
    simp only [Nat.sub_self, hL0, Finset.mem_singleton]
  have hwin := hm g r₀ hlock₀ hr0L
  simpa [Nat.sub_self, hchAt_zero] using hwin

/-! ### Section 6: Phase 2 (Re-positioning Chase Cops) and Phase 1 (Locking Guards) -/

/-- Phase 2: Once all `q` guards are locked on, walk the chase cops across connected `G` to the
precomputed good teams inside the robber's component `K`, then run Phase 3! -/
private lemma reposition_and_chase {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) {t M : ℕ} (P : Peeling G (2 ^ t))
    (α : ℝ) (hα_pos : 0 < α) (hα_pow : α ^ (t + 1) ≤ (Fintype.card V : ℝ))
    (hM : 2 * (Fintype.card V : ℝ) *
      Real.exp (-(M : ℝ) * α / (2 * (Fintype.card V : ℝ))) ≤ 1 / 2)
    {g : Fin P.q → V} {ch : (Fin (t + 1) × Fin M) → V} {r : V}
    (hlock : GuardsLocked P P.q g r) :
    ∃ m, CopsCatchWithin' G (Fin P.q ⊕ (Fin (t + 1) × Fin M)) m (Sum.elim g ch) r := by
  classical
  by_cases hrS : r ∈ P.sets (Fin.last P.q)
  · -- Define K = connected component of r in G.induce (P.sets (Fin.last P.q))
    let Hq := G.induce (P.sets (Fin.last P.q) : Set V)
    let K : Finset V := (P.sets (Fin.last P.q)).filter
      (fun v => ∃ hv : v ∈ P.sets (Fin.last P.q), Hq.Reachable ⟨r, hrS⟩ ⟨v, hv⟩)
    have hK_sub : K ⊆ P.sets (Fin.last P.q) := Finset.filter_subset _ _
    have hrK : r ∈ K :=
      Finset.mem_filter.mpr ⟨hrS, hrS, SimpleGraph.Reachable.refl _⟩
    have hK_closed : ∀ u ∈ K, ∀ v ∈ P.sets (Fin.last P.q), G.Adj u v → v ∈ K := by
      intro u hu v hv huv
      obtain ⟨_, huS, hreach⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr ⟨hv, hv, hreach.trans (SimpleGraph.Adj.reachable (G := Hq) huv)⟩
    have hK_conn : (G.induce (K : Set V)).Connected := by
      have : Nonempty {x // x ∈ (K : Set V)} := ⟨⟨r, hrK⟩⟩
      refine ⟨fun a b => ?_⟩
      suffices hto : ∀ u : {x // x ∈ K}, (G.induce (K : Set V)).Reachable ⟨r, hrK⟩ u by
        exact (hto a).symm.trans (hto b)
      intro u
      obtain ⟨_, huS, hreach⟩ := Finset.mem_filter.mp u.2
      obtain ⟨w⟩ := hreach
      -- Lift walk w in Hq starting at r into G.induce K
      have hwalkK : ∀ {x y : {z // z ∈ P.sets (Fin.last P.q)}} (w : Hq.Walk x y)
          (hxK : x.1 ∈ K), ∃ (hyK : y.1 ∈ K),
            (G.induce (K : Set V)).Reachable ⟨x.1, hxK⟩ ⟨y.1, hyK⟩ := by
        intro x y w
        induction w with
        | nil => intro hxK; exact ⟨hxK, SimpleGraph.Reachable.refl _⟩
        | @cons x z y hxz w' ih =>
          intro hxK
          have hzK : z.1 ∈ K := hK_closed x.1 hxK z.1 z.2 hxz
          obtain ⟨hyK, hreach'⟩ := ih hzK
          have hadjK : (G.induce (K : Set V)).Adj ⟨x.1, hxK⟩ ⟨z.1, hzK⟩ := hxz
          exact ⟨hyK, hadjK.reachable.trans hreach'⟩
      obtain ⟨huK', hreachK⟩ := hwalkK w hrK
      exact hreachK
    have hK_diam : ∀ u v : {x // x ∈ K}, (G.induce (K : Set V)).dist u v ≤ 2 ^ t := by
      intro u v
      have hreach_Hq : Hq.Reachable ⟨u.1, hK_sub u.2⟩ ⟨v.1, hK_sub v.2⟩ := by
        obtain ⟨_, _, hru⟩ := Finset.mem_filter.mp u.2
        obtain ⟨_, _, hrv⟩ := Finset.mem_filter.mp v.2
        exact hru.symm.trans hrv
      have hlt : Hq.dist ⟨u.1, hK_sub u.2⟩ ⟨v.1, hK_sub v.2⟩ < 2 ^ t :=
        P.small_diam ⟨u.1, hK_sub u.2⟩ ⟨v.1, hK_sub v.2⟩ hreach_Hq
      obtain ⟨w, hw⟩ := hreach_Hq.exists_walk_length_eq_dist
      -- Every vertex on w stays in K
      have hlift : ∀ {x y : {z // z ∈ P.sets (Fin.last P.q)}} (w : Hq.Walk x y)
          (hxK : x.1 ∈ K) (hyK : y.1 ∈ K),
          ∃ w' : (G.induce (K : Set V)).Walk ⟨x.1, hxK⟩ ⟨y.1, hyK⟩, w'.length = w.length := by
        intro x y w
        induction w with
        | nil => intro hxK hyK; exact ⟨SimpleGraph.Walk.nil, rfl⟩
        | @cons x z y hxz w' ih =>
          intro hxK hyK
          have hzK : z.1 ∈ K := hK_closed x.1 hxK z.1 z.2 hxz
          obtain ⟨w'', hw''⟩ := ih hzK hyK
          exact ⟨SimpleGraph.Walk.cons (show (G.induce (K : Set V)).Adj ⟨x.1, hxK⟩ ⟨z.1, hzK⟩ from hxz) w'',
            by simp [hw'']⟩
      obtain ⟨w', hw'⟩ := hlift w u.2 v.2
      have hle : (G.induce (K : Set V)).dist u v ≤ w'.length := SimpleGraph.dist_le w'
      omega
    -- Compute α_K = (|K| / n) * α
    set n : ℕ := Fintype.card V
    set mK : ℕ := K.card
    have hmK_pos : 0 < mK := Finset.card_pos.mpr ⟨r, hrK⟩
    have hmK_le : mK ≤ n := Finset.card_le_univ K
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hmK_pos hmK_le)
    let αK : ℝ := ((mK : ℝ) / (n : ℝ)) * α
    have hαK_pos : 0 < αK := by positivity
    have hαK_pow : αK ^ (t + 1) ≤ (mK : ℝ) := by
      have hrat_le : (mK : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (Nat.cast_le.mpr hmK_le)
      have hrat_nonneg : 0 ≤ (mK : ℝ) / (n : ℝ) := by positivity
      calc αK ^ (t + 1)
          = ((mK : ℝ) / (n : ℝ)) ^ (t + 1) * α ^ (t + 1) := mul_pow _ _ _
        _ ≤ ((mK : ℝ) / (n : ℝ)) ^ (t + 1) * (n : ℝ) :=
            mul_le_mul_of_nonneg_left hα_pow (pow_nonneg hrat_nonneg _)
        _ = (mK : ℝ) * ((mK : ℝ) / (n : ℝ)) ^ t := by
            rw [pow_succ]; field_simp [hn_pos.ne']
        _ ≤ (mK : ℝ) * 1 ^ t := by
            gcongr
        _ = (mK : ℝ) := by simp
    have hcard_K_type : Fintype.card {x // x ∈ (K : Set V)} = mK := by
      show Fintype.card {x // x ∈ K} = mK
      exact Fintype.card_coe K
    have hM_K : 2 * (Fintype.card {x // x ∈ (K : Set V)} : ℝ) *
        Real.exp (-(M : ℝ) * αK / (2 * (Fintype.card {x // x ∈ (K : Set V)} : ℝ))) ≤ 1 / 2 := by
      rw [hcard_K_type]
      have hcancel : -(M : ℝ) * αK / (2 * (mK : ℝ)) = -(M : ℝ) * α / (2 * (n : ℝ)) := by
        dsimp only [αK]
        have hmK_ne : (mK : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hmK_pos.ne'
        field_simp [hmK_ne, hn_pos.ne']
      rw [hcancel]
      calc 2 * (mK : ℝ) * Real.exp (-(M : ℝ) * α / (2 * (n : ℝ)))
          ≤ 2 * (n : ℝ) * Real.exp (-(M : ℝ) * α / (2 * (n : ℝ))) := by
            gcongr
        _ ≤ 1 / 2 := hM
    -- Existence of good teams C i on K
    have hex_C : ∀ i : Fin (t + 1), ∃ ci : Fin M → {x // x ∈ K},
        ∀ X : Finset {x // x ∈ K}, X.Nonempty →
          αK * (X.card : ℝ) ≤ ((graphBall (G.induce (K : Set V)) (2 ^ i.1) X).card : ℝ) →
          X.card ≤ (Finset.univ.filter (fun j : Fin M =>
            ci j ∈ graphBall (G.induce (K : Set V)) (2 ^ i.1) X)).card :=
      fun i => exists_good_team (hcard_K_type ▸ hmK_pos) M
        (graphBall (G.induce (K : Set V)) (2 ^ i.1)) αK hM_K
    let C : Fin (t + 1) → Fin M → {x // x ∈ K} := fun i => (hex_C i).choose
    have hC_good := fun i => (hex_C i).choose_spec
    -- Walk each chase cop ij from ch ij to (C ij.1 ij.2).1 in connected G
    let walks : (ij : Fin (t + 1) × Fin M) → G.Walk (ch ij) (C ij.1 ij.2).1 :=
      fun ij => (hconn (ch ij) (C ij.1 ij.2).1).some
    let W : ℕ := Finset.univ.sup (fun ij : Fin (t + 1) × Fin M => (walks ij).length)
    let posAt : ℕ → (Fin (t + 1) × Fin M) → V := fun s ij => (walks ij).getVert s
    have hpos_zero : posAt 0 = ch := by funext ij; simp [posAt]
    have hpos_W : posAt W = fun ij => (C ij.1 ij.2).1 := by
      funext ij
      exact SimpleGraph.Walk.getVert_of_length_le (walks ij)
        (Finset.le_sup (f := fun ij => (walks ij).length) (Finset.mem_univ ij))
    -- Walk for W rounds, then invoke chase_in_component
    have walk_phase : ∀ (rem : ℕ), rem ≤ W →
        ∀ (g : Fin P.q → V) (r : {x // x ∈ K}),
          GuardsLocked P P.q g r.1 →
          ∃ m, CopsCatchWithin' G (Fin P.q ⊕ (Fin (t + 1) × Fin M)) m
            (Sum.elim g (posAt (W - rem))) r.1 := by
      intro rem
      induction rem with
      | zero =>
        intro _ g r hgl
        rw [Nat.sub_zero, hpos_W]
        exact chase_in_component P K hK_sub hK_closed hK_conn hK_diam αK hαK_pos hαK_pow C hC_good hgl
      | succ rem ih =>
        intro hrem g r hgl
        have hs : W - (rem + 1) + 1 = W - rem := by omega
        obtain ⟨g', hgstep, _, hglock⟩ := guards_advance_locked P (le_refl P.q) hgl (hK_sub r.2) g
          (fun j hj => (not_lt_of_ge hj j.2).elim)
        have hstep_all : ∀ r', Step G r.1 r' →
            ∃ m, CopsCatchWithin' G (Fin P.q ⊕ (Fin (t + 1) × Fin M)) m
              (Sum.elim g' (posAt (W - (rem + 1) + 1))) r' := by
          intro r' hrr'
          rw [hs]
          by_cases hr'S : r' ∈ P.sets (Fin.last P.q)
          · have hr'K : r' ∈ K := by
              rcases hrr' with rfl | hadj
              · exact r.2
              · exact hK_closed r.1 r.2 r' hr'S hadj
            exact ih (Nat.le_of_succ_le hrem) g' ⟨r', hr'K⟩ (hglock r' hrr')
          · exact ⟨1, guards_catch_if_outside P (le_refl P.q) (hglock r' hrr') hr'S⟩
        -- Take supremum of round counts over all r' : V
        let mOf : V → ℕ := fun r' =>
          if h : Step G r.1 r' then (hstep_all r' h).choose else 0
        let mMax : ℕ := Finset.univ.sup mOf
        refine ⟨mMax + 1, Or.inr ⟨Sum.elim g' (posAt (W - (rem + 1) + 1)), ?_, Or.inr ?_⟩⟩
        · intro idx
          rcases idx with j | ij
          · exact hgstep j
          · exact step_getVert_succ (walks ij) _
        · intro r' hrr'
          have hle : mOf r' ≤ mMax := Finset.le_sup (f := mOf) (Finset.mem_univ r')
          have hchoose := (hstep_all r' hrr').choose_spec
          have hmOf : mOf r' = (hstep_all r' hrr').choose := dite_eq_left hrr'
          exact copsCatchWithin'_mono (hmOf ▸ hle) hchoose
    have hwin := walk_phase W (le_refl W) g ⟨r, hrK⟩ hlock
    simpa [Nat.sub_self, hpos_zero] using hwin
  · exact ⟨1, guards_catch_if_outside P (le_refl P.q) hlock hrS⟩

/-- Phase 1: Lock on the `q` path-guarding cops one by one from `p = 0` up to `p = q`. -/
private lemma lock_guards_and_win {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) {t M : ℕ} (P : Peeling G (2 ^ t))
    (α : ℝ) (hα_pos : 0 < α) (hα_pow : α ^ (t + 1) ≤ (Fintype.card V : ℝ))
    (hM : 2 * (Fintype.card V : ℝ) *
      Real.exp (-(M : ℝ) * α / (2 * (Fintype.card V : ℝ))) ≤ 1 / 2) :
    ∀ (rem : ℕ) (_hrem : rem ≤ P.q),
      ∀ (g : Fin P.q → V) (ch : (Fin (t + 1) × Fin M) → V) (r : V),
        GuardsLocked P (P.q - rem) g r →
        (∀ j : Fin P.q, P.q - rem ≤ j.1 → g j = ((P.paths j).w.getVert 0).1) →
        ∃ m, CopsCatchWithin' G (Fin P.q ⊕ (Fin (t + 1) × Fin M)) m (Sum.elim g ch) r := by
  classical
  intro rem
  induction rem with
  | zero =>
    intro _ g ch r hlock _
    rw [Nat.sub_zero] at hlock
    exact reposition_and_chase hconn P α hα_pos hα_pow hM hlock
  | succ rem ih =>
    intro hrem
    set p : ℕ := P.q - (rem + 1) with hp_def
    have hp_lt : p < P.q := by omega
    have hp1 : p + 1 = P.q - rem := by omega
    let jp : Fin P.q := ⟨p, hp_lt⟩
    -- Inner induction on remaining steps `(P.paths jp).w.length - pos` to lock guard `jp`
    have lock_one : ∀ (d : ℕ) (pos : ℕ), pos ≤ (P.paths jp).w.length →
        (P.paths jp).w.length - pos ≤ d →
        ∀ (g : Fin P.q → V) (ch : (Fin (t + 1) × Fin M) → V) (r : V),
          GuardsLocked P p g r →
          g jp = ((P.paths jp).w.getVert pos).1 →
          (∀ j : Fin P.q, p + 1 ≤ j.1 → g j = ((P.paths j).w.getVert 0).1) →
          (∀ hr : r ∈ P.sets jp.castSucc, pos ≤ peeledProj (P.paths jp) ⟨r, hr⟩) →
          ∃ m, CopsCatchWithin' G (Fin P.q ⊕ (Fin (t + 1) × Fin M)) m (Sum.elim g ch) r := by
      intro d
      induction d with
      | zero =>
        intro pos hpos_le hd g ch r hlock hgjp hrest hpos_le_proj
        by_cases hrS : r ∈ P.sets ⟨p, Nat.lt_succ_of_le (Nat.le_of_lt hp_lt)⟩
        · have hproj_le := peeledProj_le (P.paths jp) ⟨r, hrS⟩
          have hle_proj := hpos_le_proj hrS
          have hpos_eq : pos = peeledProj (P.paths jp) ⟨r, hrS⟩ := by omega
          have hlock' : GuardsLocked P (p + 1) g r := by
            intro j hj hrj
            by_cases hjp : j.1 < p
            · exact hlock j hjp hrj
            · have hj_eq : j = jp := Fin.ext (show j.1 = p by omega)
              subst hj_eq
              exact ⟨pos, hpos_le, hgjp, by rw [hpos_eq]; exact ⟨by omega, by omega⟩⟩
          exact ih (Nat.le_of_succ_le hrem) g ch r (hp1 ▸ hlock') (fun j hj => hrest j (by omega))
        · exact ⟨1, guards_catch_if_outside P (Nat.le_of_lt hp_lt) hlock hrS⟩
      | succ d ihd =>
        intro pos hpos_le hd g ch r hlock hgjp hrest hpos_le_proj
        by_cases hrS : r ∈ P.sets ⟨p, Nat.lt_succ_of_le (Nat.le_of_lt hp_lt)⟩
        · by_cases hclose : natClose pos (peeledProj (P.paths jp) ⟨r, hrS⟩)
          · have hlock' : GuardsLocked P (p + 1) g r := by
              intro j hj hrj
              by_cases hjp : j.1 < p
              · exact hlock j hjp hrj
              · have hj_eq : j = jp := Fin.ext (show j.1 = p by omega)
                subst hj_eq
                exact ⟨pos, hpos_le, hgjp, hclose⟩
            exact ih (Nat.le_of_succ_le hrem) g ch r (hp1 ▸ hlock') (fun j hj => hrest j (by omega))
          · -- pos + 2 ≤ peeledProj r ≤ w.length
            have hle_proj := hpos_le_proj hrS
            have hproj_le := peeledProj_le (P.paths jp) ⟨r, hrS⟩
            have hpos1_lt : pos + 1 < peeledProj (P.paths jp) ⟨r, hrS⟩ := by
              dsimp only [natClose] at hclose; omega
            have hpos1_le : pos + 1 ≤ (P.paths jp).w.length := by omega
            let g_target : Fin P.q → V :=
              Function.update g jp ((P.paths jp).w.getVert (pos + 1)).1
            obtain ⟨g', hgstep, hgrest, hglock⟩ :=
              guards_advance_locked P (Nat.le_of_lt hp_lt) hlock hrS g_target (by
                intro j hj
                by_cases hjeq : j = jp
                · subst hjeq
                  simp only [g_target, Function.update_self]
                  rw [hgjp]
                  exact step_of_induce_step (step_getVert_succ (P.paths jp).w pos)
                · simp [g_target, hjeq, Step])
            have hg'jp : g' jp = ((P.paths jp).w.getVert (pos + 1)).1 := by
              rw [hgrest jp (le_refl p)]; simp [g_target]
            have hg'rest : ∀ j : Fin P.q, p + 1 ≤ j.1 → g' j = ((P.paths j).w.getVert 0).1 := by
              intro j hj
              rw [hgrest j (by omega)]
              have hne : j ≠ jp := fun heq => by have := congrArg Fin.val heq; simp [jp] at this; omega
              simp only [g_target, Function.update_of_ne hne]
              exact hrest j hj
            have hstep_all : ∀ r', Step G r r' →
                ∃ m, CopsCatchWithin' G (Fin P.q ⊕ (Fin (t + 1) × Fin M)) m
                  (Sum.elim g' ch) r' := by
              intro r' hrr'
              refine ihd (pos + 1) hpos1_le (by omega) g' ch r' (hglock r' hrr') hg'jp hg'rest ?_
              intro hr'
              have hdiff := natClose_min_dist (G := G.induce (P.sets jp.castSucc : Set V))
                (u := (P.paths jp).u) (ℓ := (P.paths jp).w.length)
                (induce_step_of_step (u := ⟨r, hrS⟩) (v := ⟨r', hr'⟩) hrr')
              obtain ⟨hd1, hd2⟩ := hdiff
              change peeledProj (P.paths jp) ⟨r, hrS⟩ ≤ peeledProj (P.paths jp) ⟨r', hr'⟩ + 1 at hd1
              omega
            let mOf : V → ℕ := fun r' =>
              if h : Step G r r' then (hstep_all r' h).choose else 0
            let mMax : ℕ := Finset.univ.sup mOf
            refine ⟨mMax + 1, Or.inr ⟨Sum.elim g' ch, ?_, Or.inr ?_⟩⟩
            · intro idx
              rcases idx with j | ij
              · exact hgstep j
              · exact Or.inl rfl
            · intro r' hrr'
              have hle : mOf r' ≤ mMax := Finset.le_sup (f := mOf) (Finset.mem_univ r')
              have hchoose := (hstep_all r' hrr').choose_spec
              have hmOf : mOf r' = (hstep_all r' hrr').choose := dite_eq_left hrr'
              exact copsCatchWithin'_mono (hmOf ▸ hle) hchoose
        · exact ⟨1, guards_catch_if_outside P (Nat.le_of_lt hp_lt) hlock hrS⟩
    intro g ch r hlock hinit
    exact lock_one (P.paths jp).w.length 0 (Nat.zero_le _) (le_refl _) g ch r hlock
      (hinit jp (le_refl p)) (fun j hj => hinit j (by omega)) (fun _ => Nat.zero_le _)

/-- Main combinatorial upper bound: for any connected `G` on `n` vertices and any `t, M, α`
satisfying `α > 0`, `α^(t+1) ≤ n`, and `2 n exp(-M α / (2n)) ≤ 1/2`, we have
`copNumber G ≤ n / (2^t + 1) + (t + 1) * M`. -/
private lemma copNumber_le_scott_sudakov_params {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hconn : G.Connected) (t M : ℕ) (α : ℝ)
    (hα_pos : 0 < α) (hα_pow : α ^ (t + 1) ≤ (Fintype.card V : ℝ))
    (hM : 2 * (Fintype.card V : ℝ) *
      Real.exp (-(M : ℝ) * α / (2 * (Fintype.card V : ℝ))) ≤ 1 / 2) :
    copNumber G ≤ Fintype.card V / (2 ^ t + 1) + (t + 1) * M := by
  let P := mkPeeling G (2 ^ t)
  have hv0 : V := hconn.nonempty.some
  let g0 : Fin P.q → V := fun j => ((P.paths j).w.getVert 0).1
  let ch0 : (Fin (t + 1) × Fin M) → V := fun _ => hv0
  have hwin' : ∀ r : V, ∃ m, CopsCatchWithin' G (Fin P.q ⊕ (Fin (t + 1) × Fin M)) m
      (Sum.elim g0 ch0) r := by
    intro r
    have h0 := lock_guards_and_win hconn P α hα_pos hα_pow hM P.q (le_refl P.q) g0 ch0 r
    rw [Nat.sub_self] at h0
    exact h0 (fun j hj => absurd hj (Nat.not_lt_zero _)) (fun j _ => rfl)
  have hwin : CopsWin G (Fintype.card (Fin P.q ⊕ (Fin (t + 1) × Fin M))) :=
    copsWin_of_copsCatchWithin' (Sum.elim g0 ch0) hwin'
  have hle : copNumber G ≤ Fintype.card (Fin P.q ⊕ (Fin (t + 1) × Fin M)) :=
    Nat.sInf_le hwin
  have hcard : Fintype.card (Fin P.q ⊕ (Fin (t + 1) × Fin M)) = P.q + (t + 1) * M := by
    simp
  have hq : P.q ≤ Fintype.card V / (2 ^ t + 1) :=
    Nat.le_div_iff_mul_le (Nat.succ_pos _) |>.mpr (peeling_card_bound P)
  omega

/-! ### Section 7: Asymptotic Parameter Selection & Main Theorem -/

/-- The `o(1)` error function in the Scott–Sudakov exponent. -/
private noncomputable def ssError (n : ℕ) : ℝ :=
  if n < 2 ^ 16 then 1
  else Real.logb 2 (32 * (Real.sqrt (Real.logb 2 n)) ^ 3) / Real.sqrt (Real.logb 2 n)

private lemma tendsto_ssError : Tendsto ssError atTop (nhds 0) := by
  have hL_top : Tendsto (fun n : ℕ => Real.sqrt (Real.logb 2 (n : ℝ))) atTop atTop := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have h2 : Tendsto (Real.logb 2) atTop atTop := Real.tendsto_logb_atTop (by norm_num)
    exact Real.tendsto_sqrt_atTop.comp (h2.comp h1)
  have hmain : Tendsto (fun x : ℝ => Real.logb 2 (32 * x ^ 3) / x) atTop (nhds 0) := by
    have hlogx : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
      have h := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
      simpa using h
    have hinv : Tendsto (fun x : ℝ => (1 : ℝ) / x) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hcomb : Tendsto (fun x : ℝ =>
        (Real.log 32 / Real.log 2) * (1 / x) + (3 / Real.log 2) * (Real.log x / x))
        atTop (nhds 0) := by
      have h1 := hinv.const_mul (Real.log 32 / Real.log 2)
      have h2 := hlogx.const_mul (3 / Real.log 2)
      simpa using h1.add h2
    refine hcomb.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [Real.logb, Real.log_mul (by norm_num) (pow_pos hx 3).ne', Real.log_pow]
    push_cast
    ring
  refine (hmain.comp hL_top).congr' ?_
  filter_upwards [eventually_ge_atTop (2 ^ 16)] with n hn
  show Real.logb 2 (32 * (Real.sqrt (Real.logb 2 (n : ℝ))) ^ 3) / Real.sqrt (Real.logb 2 (n : ℝ)) =
    ssError n
  rw [ssError, ite_eq_right (not_lt_of_ge hn)]

/-- **Scott–Sudakov (2011).**

Scott and Sudakov proved the upper bound `n / 2^((1 - o(1)) √(log₂ n))` for the cop number
of a connected graph on `n` vertices. Lu and Peng obtained the same bound independently,
as did Frieze, Krivelevich and Loh. -/
theorem meyniel_conjecture.variants.scott_sudakov :
    ∃ f : ℕ → ℝ, Tendsto f atTop (nhds 0) ∧
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
        (copNumber G : ℝ) ≤ (Fintype.card V : ℝ) /
          2 ^ ((1 - f (Fintype.card V)) * Real.sqrt (Real.logb 2 (Fintype.card V))) := by
  classical
  refine ⟨ssError, tendsto_ssError, fun V _ G hconn => ?_⟩
  set n : ℕ := Fintype.card V
  by_cases hsmall : n < 2 ^ 16
  · simp only [ssError, ite_eq_left hsmall, sub_self, zero_mul, Real.rpow_zero, div_one]
    exact_mod_cast copNumber_le_card G
  · push Not at hsmall
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (show 1 ≤ n by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    set log2n : ℝ := Real.logb 2 (n : ℝ)
    have hlog2_ge : (16 : ℝ) ≤ log2n := by
      have h16 : (16 : ℝ) = Real.logb 2 ((2 ^ 16 : ℕ) : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
        ring
      rw [h16]
      exact Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast hsmall)
    set L : ℝ := Real.sqrt log2n
    have hL_ge4 : (4 : ℝ) ≤ L := by
      have h4eq : (4 : ℝ) = Real.sqrt 16 := by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h4eq]
      exact Real.sqrt_le_sqrt hlog2_ge
    have hL_pos : (0 : ℝ) < L := by linarith
    have hL_sq : L ^ 2 = log2n := Real.sq_sqrt (by linarith)
    have h2Lsq : (2 : ℝ) ^ (L ^ 2) = (n : ℝ) := by
      rw [hL_sq]
      exact Real.rpow_logb (by norm_num) (by norm_num) hn_pos
    -- Parameters t, α, M
    let t : ℕ := Nat.floor L
    have ht_le : (t : ℝ) ≤ L := Nat.floor_le hL_pos.le
    have hL_lt_t1 : L < (t : ℝ) + 1 := Nat.lt_floor_add_one L
    have ht_ge4 : 4 ≤ t := by
      exact Nat.le_floor hL_ge4
    have ht1_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    let α : ℝ := (2 : ℝ) ^ (log2n / ((t : ℝ) + 1))
    have hα_pos : 0 < α := Real.rpow_pos_of_pos (by norm_num) _
    have hα_pow : α ^ (t + 1) ≤ (n : ℝ) := by
      have heq : α ^ (t + 1) = (n : ℝ) := by
        rw [← Real.rpow_natCast α (t + 1)]
        dsimp only [α]
        rw [← Real.rpow_mul (by norm_num)]
        have hmul : log2n / ((t : ℝ) + 1) * ((t + 1 : ℕ) : ℝ) = log2n := by
          push_cast; field_simp [ht1_pos.ne']
        rw [hmul]
        exact Real.rpow_logb (by norm_num) (by norm_num) hn_pos
      exact heq.le
    let M : ℕ := Nat.ceil (2 * (n : ℝ) * Real.log (4 * (n : ℝ)) / α)
    have hlog4n_pos : 0 < Real.log (4 * (n : ℝ)) := by
      apply Real.log_pos; linarith
    have hM_ge : 2 * (n : ℝ) * Real.log (4 * (n : ℝ)) / α ≤ (M : ℝ) := Nat.le_ceil _
    have hM_exp : 2 * (n : ℝ) * Real.exp (-(M : ℝ) * α / (2 * (n : ℝ))) ≤ 1 / 2 := by
      have hexp_arg : -(M : ℝ) * α / (2 * (n : ℝ)) ≤ -Real.log (4 * (n : ℝ)) := by
        have h1 : 2 * (n : ℝ) * Real.log (4 * (n : ℝ)) ≤ (M : ℝ) * α := by
          exact (div_le_iff₀ hα_pos).mp hM_ge
        rw [div_le_iff₀ (by positivity)]
        linarith
      calc 2 * (n : ℝ) * Real.exp (-(M : ℝ) * α / (2 * (n : ℝ)))
          ≤ 2 * (n : ℝ) * Real.exp (-Real.log (4 * (n : ℝ))) := by gcongr
        _ = 2 * (n : ℝ) * (4 * (n : ℝ))⁻¹ := by
            rw [Real.exp_neg, Real.exp_log (by positivity)]
        _ = 1 / 2 := by field_simp [hn_pos.ne']; ring
    have hcop : (copNumber G : ℝ) ≤ (n / (2 ^ t + 1) : ℕ) + ((t + 1) * M : ℕ) := by
      exact_mod_cast copNumber_le_scott_sudakov_params G hconn t M α hα_pos hα_pow hM_exp
    -- Now bound (n / (2^t + 1)) + (t + 1) * M ≤ (n / 2^L) * (32 * L^3)
    have h2L_pos : (0 : ℝ) < (2 : ℝ) ^ L := Real.rpow_pos_of_pos (by norm_num) _
    have h2t_ge : (2 : ℝ) ^ L / 2 ≤ (2 : ℝ) ^ t := by
      have h1 : (2 : ℝ) ^ (L - 1) ≤ (2 : ℝ) ^ (t : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      rw [Real.rpow_sub (by norm_num), Real.rpow_one, Real.rpow_natCast] at h1
      exact h1
    have hα_ge : (2 : ℝ) ^ L / 2 ≤ α := by
      have hexp_ge : L - 1 ≤ log2n / ((t : ℝ) + 1) := by
        rw [le_div_iff₀ ht1_pos, ← hL_sq]
        nlinarith
      have h1 : (2 : ℝ) ^ (L - 1) ≤ (2 : ℝ) ^ (log2n / ((t : ℝ) + 1)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_ge
      rw [Real.rpow_sub (by norm_num), Real.rpow_one] at h1
      exact h1
    have h2L_le_n : (2 : ℝ) ^ L ≤ (n : ℝ) := by
      rw [← h2Lsq]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
    have hq_bound : ((n / (2 ^ t + 1) : ℕ) : ℝ) ≤ 2 * (n : ℝ) / (2 : ℝ) ^ L := by
      have hdiv : ((n / (2 ^ t + 1) : ℕ) : ℝ) ≤ (n : ℝ) / ((2 ^ t + 1 : ℕ) : ℝ) :=
        Nat.cast_div_le
      have hden : (2 : ℝ) ^ L / 2 ≤ ((2 ^ t + 1 : ℕ) : ℝ) := by
        push_cast; linarith
      calc ((n / (2 ^ t + 1) : ℕ) : ℝ)
          ≤ (n : ℝ) / ((2 ^ t + 1 : ℕ) : ℝ) := hdiv
        _ ≤ (n : ℝ) / ((2 : ℝ) ^ L / 2) :=
            div_le_div_of_nonneg_left hn_pos.le (by positivity) hden
        _ = 2 * (n : ℝ) / (2 : ℝ) ^ L := by ring
    have hlog4n_le : Real.log (4 * (n : ℝ)) ≤ 2 * L ^ 2 := by
      have hlog2_le : Real.log 2 ≤ 1 := by
        have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
        linarith
      have h4n_eq : Real.log (4 * (n : ℝ)) = Real.log 2 * (2 + log2n) := by
        have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
        rw [Real.log_mul (by norm_num) hn_pos.ne', h4, Real.log_rpow (by norm_num)]
        have hln : Real.log (n : ℝ) = Real.log 2 * log2n := by
          dsimp only [log2n]
          rw [Real.logb, mul_div_cancel₀ _ (Real.log_pos (by norm_num)).ne']
        rw [hln]; ring
      rw [h4n_eq, ← hL_sq]
      nlinarith [Real.log_pos (show (1 : ℝ) < 2 by norm_num)]
    have hM_le : (M : ℝ) ≤ 2 * (n : ℝ) * Real.log (4 * (n : ℝ)) / α + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hM_bound : (M : ℝ) ≤ (8 * L ^ 2 + 1) * ((n : ℝ) / (2 : ℝ) ^ L) := by
      have h1 : 2 * (n : ℝ) * Real.log (4 * (n : ℝ)) / α ≤
          8 * L ^ 2 * ((n : ℝ) / (2 : ℝ) ^ L) := by
        calc 2 * (n : ℝ) * Real.log (4 * (n : ℝ)) / α
            ≤ 2 * (n : ℝ) * (2 * L ^ 2) / ((2 : ℝ) ^ L / 2) := by
              refine div_le_div₀ (by positivity) ?_ (by positivity) hα_ge
              gcongr
          _ = 8 * L ^ 2 * ((n : ℝ) / (2 : ℝ) ^ L) := by ring
      have h2 : (1 : ℝ) ≤ (n : ℝ) / (2 : ℝ) ^ L := (one_le_div h2L_pos).mpr h2L_le_n
      linarith
    have htot_bound : (copNumber G : ℝ) ≤ 32 * L ^ 3 * ((n : ℝ) / (2 : ℝ) ^ L) := by
      have ht1_le : ((t + 1 : ℕ) : ℝ) ≤ L + 1 := by push_cast; linarith
      have hprod : (((t + 1) * M : ℕ) : ℝ) ≤ (L + 1) * ((8 * L ^ 2 + 1) * ((n : ℝ) / (2 : ℝ) ^ L)) := by
        rw [Nat.cast_mul]
        exact mul_le_mul ht1_le hM_bound (Nat.cast_nonneg M) (by positivity)
      have hcoef : 2 + (L + 1) * (8 * L ^ 2 + 1) ≤ 32 * L ^ 3 := by nlinarith
      calc (copNumber G : ℝ)
          ≤ ((n / (2 ^ t + 1) : ℕ) : ℝ) + (((t + 1) * M : ℕ) : ℝ) := hcop
        _ ≤ 2 * ((n : ℝ) / (2 : ℝ) ^ L) +
            (L + 1) * ((8 * L ^ 2 + 1) * ((n : ℝ) / (2 : ℝ) ^ L)) := by
            have hq' : ((n / (2 ^ t + 1) : ℕ) : ℝ) ≤ 2 * ((n : ℝ) / (2 : ℝ) ^ L) := by
              linarith [hq_bound, mul_div_assoc (2 : ℝ) (n : ℝ) ((2 : ℝ) ^ L)]
            linarith
        _ = (2 + (L + 1) * (8 * L ^ 2 + 1)) * ((n : ℝ) / (2 : ℝ) ^ L) := by ring
        _ ≤ 32 * L ^ 3 * ((n : ℝ) / (2 : ℝ) ^ L) := by
            gcongr
    -- Rewrite RHS using ssError n
    have hrhs_eq :
        (n : ℝ) / (2 : ℝ) ^ ((1 - ssError n) * L) = 32 * L ^ 3 * ((n : ℝ) / (2 : ℝ) ^ L) := by
      simp only [ssError, ite_eq_right (not_lt_of_ge hsmall)]
      have hexp : (1 - Real.logb 2 (32 * L ^ 3) / L) * L = L - Real.logb 2 (32 * L ^ 3) := by
        field_simp [hL_pos.ne']
      rw [hexp, Real.rpow_sub (by norm_num),
        Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
      field_simp [h2L_pos.ne']
    rw [hrhs_eq]
    exact htot_bound

end MeynielConjecture
