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

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Thomassen's Theorem (1998) on a Second Hamiltonian Cycle in Regular Graphs

Formal proof of `LovaszPlummerConjecture.sheehan_conjecture.variants.thomassen`:
every $r$-regular Hamiltonian graph with $r \ge 300$ has a second Hamiltonian cycle
(one with a different edge set).

## Proof overview

Following Thomassen (1998), *J. Combin. Theory Ser. B* 72, 104–109:
1. **Finite Lovász Local Lemma** over the uniform space `V → Bool` (pure `ℚ` counting).
2. **Cycle-independent chord-dominating set:** Given a Hamiltonian cycle `C` in an
   $r$-regular graph ($r \ge 300$), a random subset `A = {u | f u = true ∧ f (next u) = false}`
   is deterministically independent along `C`, and by the finite LLL there exists `f` such that
   every vertex has a chord neighbor in `A`.
3. **Bipartite Thomason lollipop theorem:** In a balanced bipartite graph on `α ⊕ β` where
   every vertex of `β` has odd degree, the number of Hamiltonian cycles containing a fixed
   edge `(x₀, y₀)` is even, yielding a second Hamiltonian cycle with a distinct edge set.
4. **Subdivision reduction:** Form a balanced bipartite graph on `(A ⊕ WW) ⊕ (V \ A)` by
   subdividing every `C`-edge inside `V \ A` into a degree-2 vertex in `WW` and keeping one
   chord from each `w ∈ V \ A` into `A`. Every vertex of `V \ A` has degree 3, so Part 3 yields
   a second bipartite Hamiltonian cycle, which un-subdivides to a second Hamiltonian cycle of `G`
   differing on the `A`–`(V \ A)` edges.
-/

@[expose] public section

open SimpleGraph

namespace LovaszPlummerConjecture

variable {V : Type*}

/-- A **Hamiltonian cycle** of `G`: a cycle passing through every vertex. -/
def IsHamiltonianCycle (G : SimpleGraph V) {v : V} (c : G.Walk v v) : Prop :=
  c.IsCycle ∧ ∀ w, w ∈ c.support

section Proof

/-! ### Part 1: Finite Lovász Local Lemma on `V → Bool` -/

private def prob {V : Type*} [Fintype V] [DecidableEq V] (E : Finset (V → Bool)) : ℚ :=
  (E.card : ℚ) / (Fintype.card (V → Bool) : ℚ)

private def DependsOn {V : Type*} (E : Finset (V → Bool)) (W : Finset V) : Prop :=
  ∀ f g : V → Bool, (∀ v ∈ W, f v = g v) → (f ∈ E ↔ g ∈ E)

private lemma card_fun_bool_pos {V : Type*} [Fintype V] [DecidableEq V] :
    (0 : ℚ) < (Fintype.card (V → Bool) : ℚ) := by
  have h : 0 < Fintype.card (V → Bool) := by
    rw [Fintype.card_fun, Fintype.card_bool]
    exact Nat.pos_of_ne_zero (by positivity)
  exact_mod_cast h

private lemma prob_nonneg {V : Type*} [Fintype V] [DecidableEq V] (E : Finset (V → Bool)) :
    0 ≤ prob E :=
  div_nonneg (Nat.cast_nonneg _) (le_of_lt card_fun_bool_pos)

private lemma prob_univ {V : Type*} [Fintype V] [DecidableEq V] :
    prob (Finset.univ : Finset (V → Bool)) = 1 := by
  unfold prob
  rw [Finset.card_univ]
  exact div_self (ne_of_gt card_fun_bool_pos)

private lemma prob_mono {V : Type*} [Fintype V] [DecidableEq V] {E₁ E₂ : Finset (V → Bool)}
    (h : E₁ ⊆ E₂) : prob E₁ ≤ prob E₂ := by
  unfold prob
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card h))
    (le_of_lt card_fun_bool_pos)

private lemma prob_union_of_disjoint {V : Type*} [Fintype V] [DecidableEq V]
    {E₁ E₂ : Finset (V → Bool)} (hd : Disjoint E₁ E₂) :
    prob (E₁ ∪ E₂) = prob E₁ + prob E₂ := by
  unfold prob
  rw [Finset.card_union_of_disjoint hd, Nat.cast_add, add_div]

/-- Split a Boolean assignment on `V` into its restrictions to `W` and `V \ W`. -/
private def splitBool {V : Type*} [DecidableEq V] (W : Finset V) :
    (V → Bool) ≃ (({v : V // v ∈ W} → Bool) × ({v : V // v ∉ W} → Bool)) where
  toFun f := (fun x => f x.1, fun x => f x.1)
  invFun p v := if h : v ∈ W then p.1 ⟨v, h⟩ else p.2 ⟨v, h⟩
  left_inv f := by
    funext v
    by_cases h : v ∈ W <;> simp [h]
  right_inv p := by
    rcases p with ⟨p₁, p₂⟩
    ext x
    · simp [x.2]
    · simp [x.2]

private lemma prob_inter_eq_mul {V : Type*} [Fintype V] [DecidableEq V]
    {E₁ E₂ : Finset (V → Bool)} {W₁ W₂ : Finset V}
    (h₁ : DependsOn E₁ W₁) (h₂ : DependsOn E₂ W₂) (hdisj : Disjoint W₁ W₂) :
    prob (E₁ ∩ E₂) = prob E₁ * prob E₂ := by
  classical
  let e := splitBool W₁
  let P₁ : Finset ({v : V // v ∈ W₁} → Bool) :=
    Finset.univ.filter (fun g₁ => e.symm (g₁, fun _ => false) ∈ E₁)
  let P₂ : Finset ({v : V // v ∉ W₁} → Bool) :=
    Finset.univ.filter (fun g₂ => e.symm (fun _ => false, g₂) ∈ E₂)
  have hmem₁ : ∀ f : V → Bool, f ∈ E₁ ↔ (e f).1 ∈ P₁ := by
    intro f
    simp only [P₁, Finset.mem_filter, Finset.mem_univ, true_and]
    apply h₁
    intro v hv
    simp [e, splitBool, hv]
  have hmem₂ : ∀ f : V → Bool, f ∈ E₂ ↔ (e f).2 ∈ P₂ := by
    intro f
    simp only [P₂, Finset.mem_filter, Finset.mem_univ, true_and]
    apply h₂
    intro v hv
    have hv1 : v ∉ W₁ := Finset.disjoint_right.mp hdisj hv
    simp [e, splitBool, hv1]
  have hcard₁ : E₁.card = P₁.card * Fintype.card ({v : V // v ∉ W₁} → Bool) := by
    have hbij : E₁.card = (P₁ ×ˢ (Finset.univ : Finset ({v : V // v ∉ W₁} → Bool))).card := by
      refine Finset.card_bij (fun f _ => e f) ?_ ?_ ?_
      · intro f hf
        exact Finset.mem_product.mpr ⟨(hmem₁ f).mp hf, Finset.mem_univ _⟩
      · intro f₁ _ f₂ _ h; exact e.injective h
      · intro p hp
        refine ⟨e.symm p, (hmem₁ (e.symm p)).mpr ?_, e.apply_symm_apply p⟩
        simpa [e.apply_symm_apply] using (Finset.mem_product.mp hp).1
    rw [hbij, Finset.card_product, Finset.card_univ]
  have hcard₂ : E₂.card = Fintype.card ({v : V // v ∈ W₁} → Bool) * P₂.card := by
    have hbij : E₂.card = ((Finset.univ : Finset ({v : V // v ∈ W₁} → Bool)) ×ˢ P₂).card := by
      refine Finset.card_bij (fun f _ => e f) ?_ ?_ ?_
      · intro f hf
        exact Finset.mem_product.mpr ⟨Finset.mem_univ _, (hmem₂ f).mp hf⟩
      · intro f₁ _ f₂ _ h; exact e.injective h
      · intro p hp
        refine ⟨e.symm p, (hmem₂ (e.symm p)).mpr ?_, e.apply_symm_apply p⟩
        simpa [e.apply_symm_apply] using (Finset.mem_product.mp hp).2
    rw [hbij, Finset.card_product, Finset.card_univ]
  have hcard₁₂ : (E₁ ∩ E₂).card = P₁.card * P₂.card := by
    have hbij : (E₁ ∩ E₂).card = (P₁ ×ˢ P₂).card := by
      refine Finset.card_bij (fun f _ => e f) ?_ ?_ ?_
      · intro f hf
        rcases Finset.mem_inter.mp hf with ⟨hf₁, hf₂⟩
        exact Finset.mem_product.mpr ⟨(hmem₁ f).mp hf₁, (hmem₂ f).mp hf₂⟩
      · intro f₁ _ f₂ _ h; exact e.injective h
      · intro p hp
        rcases Finset.mem_product.mp hp with ⟨hp₁, hp₂⟩
        refine ⟨e.symm p, Finset.mem_inter.mpr ⟨?_, ?_⟩, e.apply_symm_apply p⟩
        · exact (hmem₁ (e.symm p)).mpr (by simpa [e.apply_symm_apply] using hp₁)
        · exact (hmem₂ (e.symm p)).mpr (by simpa [e.apply_symm_apply] using hp₂)
    rw [hbij, Finset.card_product]
  have htot : Fintype.card (V → Bool) =
      Fintype.card ({v : V // v ∈ W₁} → Bool) * Fintype.card ({v : V // v ∉ W₁} → Bool) := by
    rw [← Fintype.card_prod]
    exact Fintype.card_congr e
  have hnat : (E₁ ∩ E₂).card * Fintype.card (V → Bool) = E₁.card * E₂.card := by
    rw [hcard₁, hcard₂, hcard₁₂, htot]
    ring
  unfold prob
  have hpos : (Fintype.card (V → Bool) : ℚ) ≠ 0 := ne_of_gt card_fun_bool_pos
  rw [div_mul_div_comm, div_eq_div_iff hpos (mul_ne_zero hpos hpos)]
  have hq : ((E₁ ∩ E₂).card : ℚ) * (Fintype.card (V → Bool) : ℚ) =
      (E₁.card : ℚ) * (E₂.card : ℚ) := by exact_mod_cast hnat
  nlinarith

private def avoid {ι V : Type*} [Fintype V] [DecidableEq V]
    (B : ι → Finset (V → Bool)) (S : Finset ι) : Finset (V → Bool) :=
  Finset.univ.filter (fun f => ∀ j ∈ S, f ∉ B j)

private lemma mem_avoid {ι V : Type*} [Fintype V] [DecidableEq V]
    {B : ι → Finset (V → Bool)} {S : Finset ι} {f : V → Bool} :
    f ∈ avoid B S ↔ ∀ j ∈ S, f ∉ B j := by
  simp [avoid]

private lemma avoid_empty {ι V : Type*} [Fintype V] [DecidableEq V]
    (B : ι → Finset (V → Bool)) :
    avoid B (∅ : Finset ι) = Finset.univ := by
  ext f
  simp [mem_avoid]

private lemma avoid_mono {ι V : Type*} [Fintype V] [DecidableEq V]
    {B : ι → Finset (V → Bool)} {S₁ S₂ : Finset ι} (h : S₁ ⊆ S₂) :
    avoid B S₂ ⊆ avoid B S₁ := by
  intro f hf
  rw [mem_avoid] at hf ⊢
  exact fun j hj => hf j (h hj)

private lemma dependsOn_avoid {ι V : Type*} [Fintype V] [DecidableEq V]
    {B : ι → Finset (V → Bool)} {W : ι → Finset V} {S : Finset ι}
    (hdep : ∀ j ∈ S, DependsOn (B j) (W j)) :
    DependsOn (avoid B S) (S.biUnion W) := by
  intro f g hfg
  simp only [mem_avoid]
  constructor
  · intro hf j hj hgb
    have hfgj : ∀ v ∈ W j, f v = g v := fun v hv => hfg v (Finset.mem_biUnion.mpr ⟨j, hj, hv⟩)
    exact hf j hj ((hdep j hj f g hfgj).mpr hgb)
  · intro hg j hj hfb
    have hfgj : ∀ v ∈ W j, f v = g v := fun v hv => hfg v (Finset.mem_biUnion.mpr ⟨j, hj, hv⟩)
    exact hg j hj ((hdep j hj f g hfgj).mp hfb)

private lemma prob_avoid_insert {ι V : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι]
    (B : ι → Finset (V → Bool)) (S : Finset ι) (i : ι) :
    prob (avoid B (insert i S)) + prob (B i ∩ avoid B S) = prob (avoid B S) := by
  have hdisj : Disjoint (avoid B (insert i S)) (B i ∩ avoid B S) := by
    rw [Finset.disjoint_left]
    intro f hf1 hf2
    rw [mem_avoid] at hf1
    exact hf1 i (Finset.mem_insert_self i S) (Finset.mem_inter.mp hf2).1
  have hunion : avoid B (insert i S) ∪ (B i ∩ avoid B S) = avoid B S := by
    ext f
    simp only [Finset.mem_union, Finset.mem_inter, mem_avoid, Finset.mem_insert]
    by_cases hfi : f ∈ B i
    · constructor
      · rintro (h | ⟨_, h⟩)
        · exact absurd hfi (h i (Or.inl rfl))
        · exact h
      · intro h; exact Or.inr ⟨hfi, h⟩
    · constructor
      · rintro (h | ⟨h1, _⟩)
        · exact fun j hj => h j (Or.inr hj)
        · exact absurd h1 hfi
      · intro h
        refine Or.inl fun j hj => ?_
        rcases hj with rfl | hj
        · exact hfi
        · exact h j hj
  rw [← prob_union_of_disjoint hdisj, hunion]

/-- Symmetric finite Lovász Local Lemma on `V → Bool`. -/
private lemma finite_lll {ι V : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι]
    (I : Finset ι) (B : ι → Finset (V → Bool)) (W : ι → Finset V)
    (hdep : ∀ i ∈ I, DependsOn (B i) (W i))
    (x : ℚ) (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hbound : ∀ i ∈ I,
      prob (B i) ≤ x * (1 - x) ^ ((I.erase i).filter (fun j => ¬ Disjoint (W i) (W j))).card) :
    ∃ f : V → Bool, ∀ i ∈ I, f ∉ B i := by
  have h1x_pos : 0 < 1 - x := by linarith
  have h1x_le1 : 1 - x ≤ 1 := by linarith
  have hmain : ∀ n : ℕ, ∀ S : Finset ι, S.card = n → S ⊆ I →
      0 < prob (avoid B S) ∧
      ∀ i ∈ I, i ∉ S → prob (B i ∩ avoid B S) ≤ x * prob (avoid B S) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro S hScard hSI
      have hpos : 0 < prob (avoid B S) := by
        by_cases hSe : S = ∅
        · rw [hSe, avoid_empty, prob_univ]; norm_num
        · obtain ⟨j, hjS⟩ := Finset.nonempty_iff_ne_empty.mpr hSe
          let S' := S.erase j
          have hS'card : S'.card < n := by
            rw [← hScard]
            exact Finset.card_erase_lt_of_mem hjS
          have hS'I : S' ⊆ I := Finset.Subset.trans (Finset.erase_subset j S) hSI
          obtain ⟨hpos', hcond'⟩ := ih S'.card hS'card S' rfl hS'I
          have hjI : j ∈ I := hSI hjS
          have hjS' : j ∉ S' := Finset.notMem_erase j S
          have hle := hcond' j hjI hjS'
          have hadd := prob_avoid_insert B S' j
          rw [Finset.insert_erase hjS] at hadd
          have hge : (1 - x) * prob (avoid B S') ≤ prob (avoid B S) := by linarith
          exact lt_of_lt_of_le (mul_pos h1x_pos hpos') hge
      refine ⟨hpos, fun i hiI hiS => ?_⟩
      let S₁ := S.filter (fun j => ¬ Disjoint (W i) (W j))
      let S₂ := S.filter (fun j => Disjoint (W i) (W j))
      have hS₁_sub_S : S₁ ⊆ S := Finset.filter_subset _ S
      have hS₂_sub_S : S₂ ⊆ S := Finset.filter_subset _ S
      have hS₁_sub_Γ : S₁ ⊆ (I.erase i).filter (fun j => ¬ Disjoint (W i) (W j)) := by
        intro j hj
        rcases Finset.mem_filter.mp hj with ⟨hjS, hnd⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨?_, hSI hjS⟩, hnd⟩
        rintro rfl
        exact hiS hjS
      have hdisj_W : Disjoint (W i) (S₂.biUnion W) := by
        rw [Finset.disjoint_biUnion_right]
        intro j hj
        exact (Finset.mem_filter.mp hj).2
      have hnum : prob (B i ∩ avoid B S) ≤ prob (B i) * prob (avoid B S₂) := by
        calc prob (B i ∩ avoid B S)
            ≤ prob (B i ∩ avoid B S₂) :=
              prob_mono (Finset.inter_subset_inter_left (avoid_mono hS₂_sub_S))
          _ = prob (B i) * prob (avoid B S₂) :=
              prob_inter_eq_mul (hdep i hiI)
                (dependsOn_avoid fun j hj => hdep j (hSI (hS₂_sub_S hj))) hdisj_W
      have hden : ∀ U : Finset ι, U ⊆ S₁ →
          (1 - x) ^ U.card * prob (avoid B S₂) ≤ prob (avoid B (S₂ ∪ U)) := by
        intro U
        induction U using Finset.induction with
        | empty =>
          intro _
          simp
        | @insert j U hjU ihU =>
          intro hUS₁
          have hjS₁ : j ∈ S₁ := hUS₁ (Finset.mem_insert_self j U)
          have hU_sub : U ⊆ S₁ := Finset.Subset.trans (Finset.subset_insert j U) hUS₁
          have hT_sub_S : S₂ ∪ U ⊆ S :=
            Finset.union_subset hS₂_sub_S (Finset.Subset.trans hU_sub hS₁_sub_S)
          have hj_not_T : j ∉ S₂ ∪ U := by
            intro hmem
            rcases Finset.mem_union.mp hmem with h1 | h2
            · exact (Finset.mem_filter.mp hjS₁).2 (Finset.mem_filter.mp h1).2
            · exact hjU h2
          have hT_lt : (S₂ ∪ U).card < n := by
            rw [← hScard]
            exact Finset.card_lt_card
              (Finset.ssubset_iff_subset_ne.mpr ⟨hT_sub_S, fun heq =>
                hj_not_T (heq ▸ hS₁_sub_S hjS₁)⟩)
          have hcondT :=
            (ih (S₂ ∪ U).card hT_lt (S₂ ∪ U) rfl (Finset.Subset.trans hT_sub_S hSI)).2
              j (hSI (hS₁_sub_S hjS₁)) hj_not_T
          have hadd := prob_avoid_insert B (S₂ ∪ U) j
          have hstep : (1 - x) * prob (avoid B (S₂ ∪ U)) ≤
              prob (avoid B (S₂ ∪ insert j U)) := by
            rw [Finset.union_insert]
            linarith
          have hprev := ihU hU_sub
          rw [Finset.card_insert_of_notMem hjU, pow_succ']
          calc (1 - x) * (1 - x) ^ U.card * prob (avoid B S₂)
              = (1 - x) * ((1 - x) ^ U.card * prob (avoid B S₂)) := by ring
            _ ≤ (1 - x) * prob (avoid B (S₂ ∪ U)) :=
                mul_le_mul_of_nonneg_left hprev (le_of_lt h1x_pos)
            _ ≤ prob (avoid B (S₂ ∪ insert j U)) := hstep
      have hS₂_union_S₁ : S₂ ∪ S₁ = S := by
        ext j
        simp only [Finset.mem_union, S₁, S₂, Finset.mem_filter]
        tauto
      have hdenS : (1 - x) ^ S₁.card * prob (avoid B S₂) ≤ prob (avoid B S) := by
        simpa [hS₂_union_S₁] using hden S₁ (Finset.Subset.refl _)
      have hpow : (1 - x) ^ ((I.erase i).filter (fun j => ¬ Disjoint (W i) (W j))).card ≤
          (1 - x) ^ S₁.card :=
        pow_le_pow_of_le_one (le_of_lt h1x_pos) h1x_le1 (Finset.card_le_card hS₁_sub_Γ)
      have hBi : prob (B i) ≤ x * (1 - x) ^ S₁.card :=
        le_trans (hbound i hiI) (mul_le_mul_of_nonneg_left hpow hx0)
      calc prob (B i ∩ avoid B S)
          ≤ prob (B i) * prob (avoid B S₂) := hnum
        _ ≤ (x * (1 - x) ^ S₁.card) * prob (avoid B S₂) :=
            mul_le_mul_of_nonneg_right hBi (prob_nonneg _)
        _ = x * ((1 - x) ^ S₁.card * prob (avoid B S₂)) := by ring
        _ ≤ x * prob (avoid B S) := mul_le_mul_of_nonneg_left hdenS hx0
  have hposI : 0 < prob (avoid B I) := (hmain I.card I rfl (Finset.Subset.refl I)).1
  have hcard_pos : 0 < (avoid B I).card := by
    by_contra h0
    push Not at h0
    have he : (avoid B I).card = 0 := Nat.eq_zero_of_le_zero h0
    simp [prob, he] at hposI
  obtain ⟨f, hf⟩ := Finset.card_pos.mp hcard_pos
  exact ⟨f, (mem_avoid.mp hf)⟩

private lemma bernoulli_rat (y : ℚ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (n : ℕ) :
    1 - (n : ℚ) * y ≤ (1 - y) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ]
    have h1y : 0 ≤ 1 - y := by linarith
    have hmul : (1 - (k : ℚ) * y) * (1 - y) ≤ (1 - y) ^ k * (1 - y) :=
      mul_le_mul_of_nonneg_right ih h1y
    have hky : 0 ≤ (k : ℚ) * y * y := by positivity
    linarith

private lemma nat_exp_quad_bound (q : ℕ) (hq : 20 ≤ q) : 392 * q ^ 2 ≤ 2 ^ q := by
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by nlinarith
    calc 392 * (k + 1) ^ 2
        ≤ 392 * (2 * k ^ 2) := Nat.mul_le_mul_left 392 hstep
      _ = 2 * (392 * k ^ 2) := by ring
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := by rw [pow_succ']

private lemma lll_arith_bound (d : ℕ) (hd : 298 ≤ d) :
    8 * d ^ 2 * 3 ^ (d / 2) ≤ 4 ^ (d / 2) := by
  let q := d / 6
  have hq : 49 ≤ q := by omega
  have hq20 : 20 ≤ q := by omega
  have hd_le : d ≤ 7 * q := by omega
  have hquad : 8 * d ^ 2 ≤ 2 ^ q := by
    calc 8 * d ^ 2
        ≤ 8 * (7 * q) ^ 2 := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hd_le 2)
      _ = 392 * q ^ 2 := by ring
      _ ≤ 2 ^ q := nat_exp_quad_bound q hq20
  have h3q : 3 * q ≤ d / 2 := by omega
  have hpow3 : 2 ^ q * 3 ^ (3 * q) ≤ 4 ^ (3 * q) := by
    calc 2 ^ q * 3 ^ (3 * q)
        = 2 ^ q * (3 ^ 3) ^ q := by rw [pow_mul]
      _ = (2 * 3 ^ 3) ^ q := by rw [← mul_pow]
      _ ≤ (4 ^ 3) ^ q := Nat.pow_le_pow_left (by norm_num) q
      _ = 4 ^ (3 * q) := by rw [← pow_mul]
  have hrem : 3 ^ (d / 2 - 3 * q) ≤ 4 ^ (d / 2 - 3 * q) :=
    Nat.pow_le_pow_left (by omega) _
  have hsplit : d / 2 = 3 * q + (d / 2 - 3 * q) := by omega
  calc 8 * d ^ 2 * 3 ^ (d / 2)
      ≤ 2 ^ q * 3 ^ (d / 2) := Nat.mul_le_mul_right _ hquad
    _ = 2 ^ q * (3 ^ (3 * q) * 3 ^ (d / 2 - 3 * q)) := by
        conv_lhs => rw [hsplit, pow_add]
    _ = (2 ^ q * 3 ^ (3 * q)) * 3 ^ (d / 2 - 3 * q) := by ring
    _ ≤ 4 ^ (3 * q) * 4 ^ (d / 2 - 3 * q) := Nat.mul_le_mul hpow3 hrem
    _ = 4 ^ (d / 2) := by rw [← pow_add, ← hsplit]

/-! ### Part 2: Cycle-independent chord-dominating set for `r ≥ 300` -/

private def cycNext {V : Type*} {n : ℕ} [NeZero n] (cyc : Fin n ≃ V) (v : V) : V :=
  cyc (cyc.symm v + 1)

private def cycPrev {V : Type*} {n : ℕ} [NeZero n] (cyc : Fin n ≃ V) (v : V) : V :=
  cyc (cyc.symm v - 1)

private lemma cycPrev_cycNext {V : Type*} {n : ℕ} [NeZero n] (cyc : Fin n ≃ V) (v : V) :
    cycPrev cyc (cycNext cyc v) = v := by
  simp [cycPrev, cycNext]

private lemma cycNext_cycPrev {V : Type*} {n : ℕ} [NeZero n] (cyc : Fin n ≃ V) (v : V) :
    cycNext cyc (cycPrev cyc v) = v := by
  simp [cycPrev, cycNext]

private lemma cycNext_injective {V : Type*} {n : ℕ} [NeZero n] (cyc : Fin n ≃ V) :
    Function.Injective (cycNext cyc) := by
  intro u v h
  have := congrArg (cycPrev cyc) h
  simpa [cycPrev_cycNext] using this

private lemma cycNext_ne_self {V : Type*} {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (cyc : Fin n ≃ V) (v : V) : cycNext cyc v ≠ v := by
  intro h
  have h1 : cyc.symm v + 1 = cyc.symm v := by
    have := congrArg cyc.symm h
    simpa [cycNext] using this
  have h2 : (1 : Fin n) = 0 := by
    have := congrArg (fun x => x - cyc.symm v) h1
    simpa using this
  have h3 : ((1 : Fin n).val) = ((0 : Fin n).val) := congrArg Fin.val h2
  have h1val : (1 : Fin n).val = 1 % n := rfl
  rw [h1val, Nat.mod_eq_of_lt (by omega)] at h3
  simp at h3

private lemma cycPrev_ne_self {V : Type*} {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (cyc : Fin n ≃ V) (v : V) : cycPrev cyc v ≠ v := by
  intro h
  exact cycNext_ne_self hn cyc (cycPrev cyc v) (by rw [cycNext_cycPrev, h])

private lemma cycNext_ne_cycPrev {V : Type*} {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (cyc : Fin n ≃ V) (v : V) : cycNext cyc v ≠ cycPrev cyc v := by
  intro h
  have h1 : cyc.symm v + 1 = cyc.symm v - 1 := by
    have := congrArg cyc.symm h
    simpa [cycNext, cycPrev] using this
  have h2 : (2 : Fin n) = 0 := by
    have := congrArg (fun x => x - cyc.symm v + 1) h1
    have htwo : (1 : Fin n) + 1 = 2 := by
      apply Fin.ext
      change (1 % n + 1 % n) % n = 2 % n
      have h1lt : 1 < n := by omega
      have h2lt : 2 < n := by omega
      rw [Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt h2lt]
    simpa [sub_add_cancel, add_assoc, htwo] using this
  have h3 : ((2 : Fin n).val) = ((0 : Fin n).val) := congrArg Fin.val h2
  have h2val : (2 : Fin n).val = 2 % n := rfl
  rw [h2val, Nat.mod_eq_of_lt (by omega)] at h3
  simp at h3

private lemma prob_avoid_pair {V : Type*} [Fintype V] [DecidableEq V]
    {u w : V} (huw : u ≠ w) :
    prob (Finset.univ.filter (fun f : V → Bool => ¬ (f u = true ∧ f w = false))) = 3 / 4 := by
  classical
  let W : Finset V := {u, w}
  have hWcard : W.card = 2 := Finset.card_pair huw
  let e := splitBool W
  let E : Finset (V → Bool) := Finset.univ.filter (fun f => f u = true ∧ f w = false)
  let Ec : Finset (V → Bool) :=
    Finset.univ.filter (fun f => ¬ (f u = true ∧ f w = false))
  have hdisj : Disjoint E Ec := by
    rw [Finset.disjoint_left]
    intro f hf1 hf2
    exact (Finset.mem_filter.mp hf2).2 (Finset.mem_filter.mp hf1).2
  have hunion : E ∪ Ec = Finset.univ := by
    ext f
    simp only [E, Ec, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  let g₀ : {v : V // v ∈ W} → Bool := fun x => decide (x.1 = u)
  have hEcard : E.card = Fintype.card ({v : V // v ∉ W} → Bool) := by
    have hbij : E.card =
        (({g₀} : Finset ({v : V // v ∈ W} → Bool)) ×ˢ
          (Finset.univ : Finset ({v : V // v ∉ W} → Bool))).card := by
      refine Finset.card_bij (fun f _ => e f) ?_ ?_ ?_
      · intro f hf
        rcases (Finset.mem_filter.mp hf).2 with ⟨hfu, hfw⟩
        refine Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr ?_, Finset.mem_univ _⟩
        funext ⟨v, hv⟩
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · simp [e, splitBool, g₀, hfu]
        · rcases Finset.mem_singleton.mp hv' with rfl
          simp [e, splitBool, g₀, hfw, huw.symm]
      · intro f₁ _ f₂ _ h; exact e.injective h
      · intro p hp
        rcases Finset.mem_product.mp hp with ⟨hp1, _⟩
        rcases Finset.mem_singleton.mp hp1 with hEq
        refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
        simp only [E, Finset.mem_filter, Finset.mem_univ, true_and]
        have huW : u ∈ W := Finset.mem_insert_self u {w}
        have hwW : w ∈ W := Finset.mem_insert_of_mem (Finset.mem_singleton_self w)
        constructor
        · simp [e, splitBool, huW, hEq, g₀]
        · simp [e, splitBool, hwW, hEq, g₀, huw.symm]
    rw [hbij, Finset.card_product, Finset.card_singleton, one_mul, Finset.card_univ]
  have hWfun : Fintype.card ({v : V // v ∈ W} → Bool) = 4 := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hWcard]
    rfl
  have htot : Fintype.card (V → Bool) = 4 * Fintype.card ({v : V // v ∉ W} → Bool) := by
    rw [← hWfun, ← Fintype.card_prod]
    exact Fintype.card_congr e
  have hprobE : prob E = 1 / 4 := by
    unfold prob
    rw [hEcard, htot, Nat.cast_mul]
    have hpos : (Fintype.card ({v : V // v ∉ W} → Bool) : ℚ) ≠ 0 := by
      have : 0 < Fintype.card ({v : V // v ∉ W} → Bool) := by
        rw [Fintype.card_fun, Fintype.card_bool]
        exact Nat.pos_of_ne_zero (by positivity)
      exact ne_of_gt (by exact_mod_cast this)
    field_simp
    norm_num
  have hsum : prob E + prob Ec = 1 := by
    rw [← prob_union_of_disjoint hdisj, hunion, prob_univ]
  linarith

private lemma prob_avoid_cyc_indep {V : Type*} [Fintype V] [DecidableEq V]
    {n : ℕ} [NeZero n] (hn : 3 ≤ n) (cyc : Fin n ≃ V)
    (T : Finset V) (hT : ∀ u ∈ T, cycNext cyc u ∉ T) :
    prob (Finset.univ.filter (fun f : V → Bool =>
      ∀ u ∈ T, ¬ (f u = true ∧ f (cycNext cyc u) = false))) = (3 / 4 : ℚ) ^ T.card := by
  classical
  induction T using Finset.induction with
  | empty =>
    simp [prob_univ]
  | @insert u S huS ih =>
    have hS : ∀ w ∈ S, cycNext cyc w ∉ S := fun w hw hwS =>
      hT w (Finset.mem_insert_of_mem hw) (Finset.mem_insert_of_mem hwS)
    let E₁ : Finset (V → Bool) :=
      Finset.univ.filter (fun f => ¬ (f u = true ∧ f (cycNext cyc u) = false))
    let E₂ : Finset (V → Bool) :=
      Finset.univ.filter (fun f => ∀ w ∈ S, ¬ (f w = true ∧ f (cycNext cyc w) = false))
    have hEq : Finset.univ.filter (fun f : V → Bool =>
        ∀ w ∈ insert u S, ¬ (f w = true ∧ f (cycNext cyc w) = false)) = E₁ ∩ E₂ := by
      ext f
      simp [E₁, E₂]
    have hdep₁ : DependsOn E₁ {u, cycNext cyc u} := by
      intro f g hfg
      have h1 := hfg u (Finset.mem_insert_self _ _)
      have h2 := hfg (cycNext cyc u) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      simp [E₁, h1, h2]
    have hdep₂ : DependsOn E₂ (S.biUnion fun w => {w, cycNext cyc w}) := by
      intro f g hfg
      simp only [E₂, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor <;> intro h w hw
      · have h1 := hfg w (Finset.mem_biUnion.mpr ⟨w, hw, Finset.mem_insert_self _ _⟩)
        have h2 := hfg (cycNext cyc w)
          (Finset.mem_biUnion.mpr ⟨w, hw, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)
        rw [← h1, ← h2]; exact h w hw
      · have h1 := hfg w (Finset.mem_biUnion.mpr ⟨w, hw, Finset.mem_insert_self _ _⟩)
        have h2 := hfg (cycNext cyc w)
          (Finset.mem_biUnion.mpr ⟨w, hw, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)
        rw [h1, h2]; exact h w hw
    have hdisj : Disjoint ({u, cycNext cyc u} : Finset V)
        (S.biUnion fun w => {w, cycNext cyc w}) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rcases Finset.mem_biUnion.mp hz2 with ⟨w, hwS, hzw⟩
      rcases Finset.mem_insert.mp hz1 with rfl | hz1'
      · rcases Finset.mem_insert.mp hzw with rfl | hzw'
        · exact huS hwS
        · rcases Finset.mem_singleton.mp hzw' with heq
          exact hT w (Finset.mem_insert_of_mem hwS) (heq ▸ Finset.mem_insert_self z S)
      · rcases Finset.mem_singleton.mp hz1' with rfl
        rcases Finset.mem_insert.mp hzw with heq | hzw'
        · exact hT u (Finset.mem_insert_self u S) (heq ▸ Finset.mem_insert_of_mem hwS)
        · rcases Finset.mem_singleton.mp hzw' with heq
          exact huS ((cycNext_injective cyc heq) ▸ hwS)
    rw [hEq, prob_inter_eq_mul hdep₁ hdep₂ hdisj,
      prob_avoid_pair (cycNext_ne_self hn cyc u).symm, ih hS,
      Finset.card_insert_of_notMem huS, pow_succ']

private def chordNeighbors {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} [NeZero n] (cyc : Fin n ≃ V)
    (v : V) : Finset V :=
  ((G.neighborFinset v).erase (cycNext cyc v)).erase (cycPrev cyc v)

private lemma mem_chordNeighbors_symm {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ} [NeZero n] {cyc : Fin n ≃ V}
    {u v : V} (h : u ∈ chordNeighbors G cyc v) : v ∈ chordNeighbors G cyc u := by
  simp only [chordNeighbors, Finset.mem_erase, mem_neighborFinset] at h ⊢
  rcases h with ⟨hup, hun, hadj⟩
  refine ⟨?_, ?_, G.adj_symm hadj⟩
  · intro heq; exact hun (by rw [heq, cycNext_cycPrev])
  · intro heq; exact hup (by rw [heq, cycPrev_cycNext])

private lemma exists_cyc_indep_chord_dom {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {n : ℕ} [NeZero n] (hn : 301 ≤ n) (cyc : Fin n ≃ V)
    (r : ℕ) (hr : 300 ≤ r) (hreg : ∀ v, G.degree v = r)
    (hcyc_adj : ∀ i : Fin n, G.Adj (cyc i) (cyc (i + 1))) :
    ∃ A : Finset V, A.Nonempty ∧
      (∀ a ∈ A, cycNext cyc a ∉ A) ∧
      (∀ v : V, ∃ a ∈ A, a ∈ chordNeighbors G cyc v) := by
  classical
  have hn3 : 3 ≤ n := by omega
  let d := r - 2
  have hd : 298 ≤ d := by omega
  let k := d / 2
  have hchord_card : ∀ v : V, (chordNeighbors G cyc v).card = d := by
    intro v
    have hnext_mem : cycNext cyc v ∈ G.neighborFinset v := by
      rw [mem_neighborFinset]
      simpa [cycNext] using hcyc_adj (cyc.symm v)
    have hprev_mem : cycPrev cyc v ∈ (G.neighborFinset v).erase (cycNext cyc v) := by
      refine Finset.mem_erase.mpr ⟨(cycNext_ne_cycPrev hn3 cyc v).symm, ?_⟩
      rw [mem_neighborFinset]
      have := hcyc_adj (cyc.symm v - 1)
      have hsub : cyc.symm v - 1 + 1 = cyc.symm v := sub_add_cancel _ _
      rw [hsub, cyc.apply_symm_apply] at this
      exact G.adj_symm this
    unfold chordNeighbors
    rw [Finset.card_erase_of_mem hprev_mem, Finset.card_erase_of_mem hnext_mem,
      card_neighborFinset_eq_degree, hreg v]
    omega
  -- For each vertex v, extract a C-independent subset U v ⊆ chordNeighbors G cyc v of card k.
  have hexU : ∀ v : V, ∃ U : Finset V,
      U ⊆ chordNeighbors G cyc v ∧ U.card = k ∧ ∀ u ∈ U, cycNext cyc u ∉ U := by
    intro v
    let offset : V → ℕ := fun u => (cyc.symm u - cyc.symm v).val
    let E₀ := (chordNeighbors G cyc v).filter (fun u => Even (offset u))
    let E₁ := (chordNeighbors G cyc v).filter (fun u => ¬ Even (offset u))
    have hoff_next : ∀ u ∈ chordNeighbors G cyc v, offset (cycNext cyc u) = offset u + 1 := by
      intro u hu
      simp only [chordNeighbors, Finset.mem_erase, mem_neighborFinset] at hu
      rcases hu with ⟨hup, _, hadj⟩
      have hval_ne : (cyc.symm u - cyc.symm v).val ≠ n - 1 := by
        intro heq
        apply hup
        have h1 : cyc.symm u - cyc.symm v = -1 := by
          apply Fin.ext
          rw [heq]
          have hneg : ((-1 : Fin n).val) = n - 1 := by
            have h1val : (1 : Fin n).val = 1 := by
              change 1 % n = 1; exact Nat.mod_eq_of_lt (by omega)
            have h1ne : (1 : Fin n) ≠ 0 := by
              intro h
              have hv := congrArg Fin.val h
              rw [h1val] at hv
              simp at hv
            rw [Fin.val_neg]
            simp only [h1ne, ↓reduceIte, h1val]
          exact hneg.symm
        have h2 : cyc.symm u = cyc.symm v - 1 := by
          have := congrArg (fun x => x + cyc.symm v) h1
          simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using this
        rw [cycPrev, ← h2, cyc.apply_symm_apply]
      have hlt : (cyc.symm u - cyc.symm v).val + 1 < n := by
        have := (cyc.symm u - cyc.symm v).isLt
        omega
      have hfin : cyc.symm (cycNext cyc u) - cyc.symm v = (cyc.symm u - cyc.symm v) + 1 := by
        simp only [cycNext, Equiv.symm_apply_apply]
        abel
      change (cyc.symm (cycNext cyc u) - cyc.symm v).val = (cyc.symm u - cyc.symm v).val + 1
      rw [hfin]
      have h1val : (1 : Fin n).val = 1 := by
        change 1 % n = 1
        exact Nat.mod_eq_of_lt (by omega)
      rw [Fin.val_add, h1val, Nat.mod_eq_of_lt hlt]
    have hE₀_ind : ∀ u ∈ E₀, cycNext cyc u ∉ E₀ := by
      intro u hu hnu
      have h1 := (Finset.mem_filter.mp hu).2
      have h2 := (Finset.mem_filter.mp hnu).2
      rw [hoff_next u (Finset.mem_filter.mp hu).1] at h2
      rcases h1 with ⟨a, ha⟩
      rcases h2 with ⟨b, hb⟩
      omega
    have hE₁_ind : ∀ u ∈ E₁, cycNext cyc u ∉ E₁ := by
      intro u hu hnu
      have h1 := (Finset.mem_filter.mp hu).2
      have h2 := (Finset.mem_filter.mp hnu).2
      rw [hoff_next u (Finset.mem_filter.mp hu).1] at h2
      apply h2
      rcases Nat.even_or_odd (offset u) with hev | ⟨a, ha⟩
      · exact absurd hev h1
      · exact ⟨a + 1, by omega⟩
    have hsum : E₀.card + E₁.card = d := by
      have hdisj : Disjoint E₀ E₁ := by
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        exact (Finset.mem_filter.mp hu2).2 (Finset.mem_filter.mp hu1).2
      have hunion : E₀ ∪ E₁ = chordNeighbors G cyc v := by
        ext u
        simp only [E₀, E₁, Finset.mem_union, Finset.mem_filter]
        tauto
      rw [← Finset.card_union_of_disjoint hdisj, hunion, hchord_card v]
    by_cases hge : k ≤ E₀.card
    · obtain ⟨U, hUE₀, hUk⟩ := Finset.exists_subset_card_eq hge
      exact ⟨U, Finset.Subset.trans hUE₀ (Finset.filter_subset _ _), hUk,
        fun u hu hnu => hE₀_ind u (hUE₀ hu) (hUE₀ hnu)⟩
    · have hge1 : k ≤ E₁.card := by omega
      obtain ⟨U, hUE₁, hUk⟩ := Finset.exists_subset_card_eq hge1
      exact ⟨U, Finset.Subset.trans hUE₁ (Finset.filter_subset _ _), hUk,
        fun u hu hnu => hE₁_ind u (hUE₁ hu) (hUE₁ hnu)⟩
  choose U hU_sub hU_card hU_ind using hexU
  let B : V → Finset (V → Bool) := fun v =>
    Finset.univ.filter (fun f => ∀ u ∈ U v, ¬ (f u = true ∧ f (cycNext cyc u) = false))
  let W : V → Finset V := fun v => (U v).biUnion (fun u => {u, cycNext cyc u})
  have hdep : ∀ v ∈ (Finset.univ : Finset V), DependsOn (B v) (W v) := by
    intro v _ f g hfg
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> intro h u hu
    · have h1 := hfg u (Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_insert_self _ _⟩)
      have h2 := hfg (cycNext cyc u)
        (Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)
      rw [← h1, ← h2]; exact h u hu
    · have h1 := hfg u (Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_insert_self _ _⟩)
      have h2 := hfg (cycNext cyc u)
        (Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)
      rw [h1, h2]; exact h u hu
  let D : ℕ := 2 * d ^ 2
  have hD_pos : 0 < D := by positivity
  have hΓ_card : ∀ v : V,
      (((Finset.univ : Finset V).erase v).filter (fun w => ¬ Disjoint (W v) (W w))).card ≤ D := by
    intro v
    have hsub : ((Finset.univ : Finset V).erase v).filter (fun w => ¬ Disjoint (W v) (W w)) ⊆
        (W v).biUnion (fun z => chordNeighbors G cyc z ∪ chordNeighbors G cyc (cycPrev cyc z)) := by
      intro w hw
      have hnd := (Finset.mem_filter.mp hw).2
      rw [Finset.not_disjoint_iff] at hnd
      rcases hnd with ⟨z, hzv, hzw⟩
      refine Finset.mem_biUnion.mpr ⟨z, hzv, ?_⟩
      rcases Finset.mem_biUnion.mp hzw with ⟨u, huw, hzu⟩
      rcases Finset.mem_insert.mp hzu with rfl | hzu'
      · exact Finset.mem_union_left _ (mem_chordNeighbors_symm (hU_sub w huw))
      · rcases Finset.mem_singleton.mp hzu' with rfl
        rw [cycPrev_cycNext]
        exact Finset.mem_union_right _ (mem_chordNeighbors_symm (hU_sub w huw))
    have hWcard : (W v).card ≤ d := by
      calc (W v).card
          ≤ ∑ u ∈ U v, ({u, cycNext cyc u} : Finset V).card := Finset.card_biUnion_le
        _ ≤ ∑ _u ∈ U v, 2 := Finset.sum_le_sum fun u _ => Finset.card_le_two
        _ = (U v).card * 2 := by simp
        _ = k * 2 := by rw [hU_card v]
        _ ≤ d := by omega
    calc (((Finset.univ : Finset V).erase v).filter (fun w => ¬ Disjoint (W v) (W w))).card
        ≤ ((W v).biUnion (fun z =>
            chordNeighbors G cyc z ∪ chordNeighbors G cyc (cycPrev cyc z))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ z ∈ W v, (chordNeighbors G cyc z ∪ chordNeighbors G cyc (cycPrev cyc z)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _z ∈ W v, (2 * d) := by
          refine Finset.sum_le_sum fun z _ => ?_
          calc (chordNeighbors G cyc z ∪ chordNeighbors G cyc (cycPrev cyc z)).card
              ≤ (chordNeighbors G cyc z).card + (chordNeighbors G cyc (cycPrev cyc z)).card :=
                Finset.card_union_le _ _
            _ = 2 * d := by rw [hchord_card, hchord_card]; ring
      _ = (W v).card * (2 * d) := by simp
      _ ≤ d * (2 * d) := Nat.mul_le_mul_right _ hWcard
      _ = D := by ring
  let x : ℚ := 1 / (2 * (D : ℚ))
  have hx0 : 0 ≤ x := by
    unfold x
    positivity
  have hx1 : x < 1 := by
    have hD1 : (1 : ℚ) ≤ (D : ℚ) := by exact_mod_cast hD_pos
    unfold x
    rw [div_lt_iff₀ (by linarith)]
    linarith
  have hbound : ∀ v ∈ (Finset.univ : Finset V),
      prob (B v) ≤ x * (1 - x) ^
        (((Finset.univ : Finset V).erase v).filter (fun w => ¬ Disjoint (W v) (W w))).card := by
    intro v _
    rw [prob_avoid_cyc_indep hn3 cyc (U v) (hU_ind v), hU_card v]
    have h1x0 : 0 ≤ 1 - x := by linarith
    have h1x1 : 1 - x ≤ 1 := by linarith
    have hpow_ge : (1 / 2 : ℚ) ≤ (1 - x) ^ D := by
      have hb := bernoulli_rat x hx0 (le_of_lt hx1) D
      have hDx : (D : ℚ) * x = 1 / 2 := by
        unfold x
        have hDne : (D : ℚ) ≠ 0 := by positivity
        field_simp
      linarith
    have hpow_mono : (1 - x) ^ D ≤
        (1 - x) ^ (((Finset.univ : Finset V).erase v).filter
          (fun w => ¬ Disjoint (W v) (W w))).card :=
      pow_le_pow_of_le_one h1x0 h1x1 (hΓ_card v)
    have hrhs : 1 / (8 * (d : ℚ) ^ 2) ≤
        x * (1 - x) ^ (((Finset.univ : Finset V).erase v).filter
          (fun w => ¬ Disjoint (W v) (W w))).card := by
      calc 1 / (8 * (d : ℚ) ^ 2)
          = x * (1 / 2) := by
            unfold x D
            push_cast
            have hdne : (d : ℚ) ≠ 0 := by positivity
            field_simp
            ring
        _ ≤ x * (1 - x) ^ D := mul_le_mul_of_nonneg_left hpow_ge hx0
        _ ≤ x * (1 - x) ^ (((Finset.univ : Finset V).erase v).filter
            (fun w => ¬ Disjoint (W v) (W w))).card :=
          mul_le_mul_of_nonneg_left hpow_mono hx0
    have hlhs : (3 / 4 : ℚ) ^ k ≤ 1 / (8 * (d : ℚ) ^ 2) := by
      have hnat := lll_arith_bound d hd
      have hq : (8 * (d : ℚ) ^ 2) * (3 : ℚ) ^ k ≤ (4 : ℚ) ^ k := by
        exact_mod_cast hnat
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    exact le_trans hlhs hrhs
  obtain ⟨f, hf⟩ := finite_lll Finset.univ B W hdep x hx0 hx1 hbound
  let A : Finset V := Finset.univ.filter (fun u => f u = true ∧ f (cycNext cyc u) = false)
  have hA_ind : ∀ a ∈ A, cycNext cyc a ∉ A := by
    intro a ha hna
    have h1 := (Finset.mem_filter.mp ha).2.2
    have h2 := (Finset.mem_filter.mp hna).2.1
    rw [h1] at h2
    exact Bool.false_ne_true h2
  have hA_dom : ∀ v : V, ∃ a ∈ A, a ∈ chordNeighbors G cyc v := by
    intro v
    have hfv := hf v (Finset.mem_univ v)
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hfv
    push Not at hfv
    rcases hfv with ⟨a, haU, haf⟩
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, haf⟩, hU_sub v haU⟩
  have hA_nonempty : A.Nonempty := by
    obtain ⟨a, haA, _⟩ := hA_dom (cyc ⟨0, by omega⟩)
    exact ⟨a, haA⟩
  exact ⟨A, hA_nonempty, hA_ind, hA_dom⟩

/-! ### Part 3: Bipartite Thomason (1978) Lollipop Theorem -/

/-- A Hamiltonian path in a balanced bipartite graph `(α, β, adj)` of size `m ≥ 2`
starting at the fixed edge `(x₀, y₀)`. -/
private structure BipHamPath {α β : Type*} (adj : α → β → Prop)
    (m : ℕ) (hm : 2 ≤ m) (x₀ : α) (y₀ : β) where
  fa : Fin m → α
  fb : Fin m → β
  hfa_inj : Function.Injective fa
  hfb_inj : Function.Injective fb
  hfa0 : fa ⟨0, by omega⟩ = x₀
  hfb0 : fb ⟨0, by omega⟩ = y₀
  hstep : ∀ i : Fin m, adj (fa i) (fb i)
  hnext : ∀ (i : ℕ) (hi : i + 1 < m), adj (fa ⟨i + 1, hi⟩) (fb ⟨i, by omega⟩)

private lemma BipHamPath.ext {α β : Type*} {adj : α → β → Prop}
    {m : ℕ} {hm : 2 ≤ m} {x₀ : α} {y₀ : β}
    {p q : BipHamPath adj m hm x₀ y₀} (ha : p.fa = q.fa) (hb : p.fb = q.fb) : p = q := by
  cases p; cases q
  simp only at ha hb
  subst ha; subst hb; rfl

private noncomputable def bipHamPathEquiv {α β : Type*} (adj : α → β → Prop)
    (m : ℕ) (hm : 2 ≤ m) (x₀ : α) (y₀ : β) :
    BipHamPath adj m hm x₀ y₀ ≃
      {fg : (Fin m → α) × (Fin m → β) //
        Function.Injective fg.1 ∧ Function.Injective fg.2 ∧
        fg.1 ⟨0, by omega⟩ = x₀ ∧ fg.2 ⟨0, by omega⟩ = y₀ ∧
        (∀ i : Fin m, adj (fg.1 i) (fg.2 i)) ∧
        (∀ (i : ℕ) (hi : i + 1 < m), adj (fg.1 ⟨i + 1, hi⟩) (fg.2 ⟨i, by omega⟩))} where
  toFun p := ⟨(p.fa, p.fb), p.hfa_inj, p.hfb_inj, p.hfa0, p.hfb0, p.hstep, p.hnext⟩
  invFun s := ⟨s.1.1, s.1.2, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2⟩
  left_inv p := by cases p; rfl
  right_inv s := by rcases s with ⟨⟨fa, fb⟩, _⟩; rfl

private noncomputable instance instFintypeBipHamPath {α β : Type*} [Fintype α] [Fintype β]
    {adj : α → β → Prop} {m : ℕ} {hm : 2 ≤ m} {x₀ : α} {y₀ : β} :
    Fintype (BipHamPath adj m hm x₀ y₀) := by
  classical
  exact Fintype.ofEquiv _ (bipHamPathEquiv adj m hm x₀ y₀).symm

/-- Reversing the suffix after index `k` in a bipartite Hamiltonian path (Thomason lollipop step). -/
private def swapIdxA (m k : ℕ) (i : Fin m) : Fin m :=
  if h : i.val ≤ k then i else ⟨m + k - i.val, by omega⟩

private def swapIdxB (m k : ℕ) (_hk2 : k + 1 < m) (i : Fin m) : Fin m :=
  if h : i.val < k then i else ⟨m - 1 + k - i.val, by omega⟩

private lemma swapIdxA_invol (m k : ℕ) (i : Fin m) :
    swapIdxA m k (swapIdxA m k i) = i := by
  unfold swapIdxA
  by_cases h1 : i.val ≤ k
  · simp only [h1, ↓reduceDIte]
  · simp only [h1, ↓reduceDIte]
    have h2 : ¬ (m + k - i.val ≤ k) := by omega
    simp only [h2, ↓reduceDIte]
    apply Fin.ext; dsimp only; omega

private lemma swapIdxB_invol (m k : ℕ) (hk2 : k + 1 < m) (i : Fin m) :
    swapIdxB m k hk2 (swapIdxB m k hk2 i) = i := by
  unfold swapIdxB
  by_cases h1 : i.val < k
  · simp only [h1, ↓reduceDIte]
  · simp only [h1, ↓reduceDIte]
    have h2 : ¬ (m - 1 + k - i.val < k) := by omega
    simp only [h2, ↓reduceDIte]
    apply Fin.ext; dsimp only; omega

private def BipHamPath.swap {α β : Type*} {adj : α → β → Prop}
    {m : ℕ} {hm : 2 ≤ m} {x₀ : α} {y₀ : β}
    (p : BipHamPath adj m hm x₀ y₀) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k + 1 < m)
    (hadj : adj (p.fa ⟨k, by omega⟩) (p.fb ⟨m - 1, by omega⟩)) :
    BipHamPath adj m hm x₀ y₀ where
  fa i := p.fa (swapIdxA m k i)
  fb i := p.fb (swapIdxB m k hk2 i)
  hfa_inj i j h := by
    have := p.hfa_inj h
    have := congrArg (swapIdxA m k) this
    simpa [swapIdxA_invol] using this
  hfb_inj i j h := by
    have := p.hfb_inj h
    have := congrArg (swapIdxB m k hk2) this
    simpa [swapIdxB_invol] using this
  hfa0 := by
    have h0 : swapIdxA m k ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
      simp [swapIdxA]
    rw [h0, p.hfa0]
  hfb0 := by
    have h0 : swapIdxB m k hk2 ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
      unfold swapIdxB
      have h0k : (⟨0, by omega⟩ : Fin m).val < k := by dsimp only; omega
      simp only [h0k, ↓reduceDIte]
    rw [h0, p.hfb0]
  hstep i := by
    unfold swapIdxA swapIdxB
    by_cases h1 : i.val ≤ k <;> by_cases h2 : i.val < k <;> simp only [h1, h2, ↓reduceDIte]
    · exact p.hstep i
    · have hik : i.val = k := by omega
      have hfa_eq : p.fa i = p.fa ⟨k, by omega⟩ := congrArg p.fa (Fin.ext hik)
      have hfb_eq : p.fb ⟨m - 1 + k - i.val, by omega⟩ = p.fb ⟨m - 1, by omega⟩ :=
        congrArg p.fb (Fin.ext (by dsimp only; omega))
      rw [hfa_eq, hfb_eq]
      exact hadj
    · omega
    · have hsub : m - 1 + k - i.val + 1 < m := by omega
      have hnext := p.hnext (m - 1 + k - i.val) hsub
      have heq1 : (⟨m + k - i.val, by omega⟩ : Fin m) = ⟨m - 1 + k - i.val + 1, hsub⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [heq1]
      exact hnext
  hnext i hi := by
    unfold swapIdxA swapIdxB
    by_cases h1 : (⟨i + 1, hi⟩ : Fin m).val ≤ k <;>
      by_cases h2 : (⟨i, by omega⟩ : Fin m).val < k <;>
      simp only [h1, h2, ↓reduceDIte]
    · exact p.hnext i hi
    · dsimp only at h1 h2; omega
    · dsimp only at h1 h2; omega
    · dsimp only at h1 h2 ⊢
      have hfa_eq : p.fa ⟨m + k - (i + 1), by omega⟩ = p.fa ⟨m - 1 + k - i, by omega⟩ :=
        congrArg p.fa (Fin.ext (by dsimp only; omega))
      rw [hfa_eq]
      exact p.hstep ⟨m - 1 + k - i, by omega⟩

private lemma BipHamPath.swap_fb_last {α β : Type*} {adj : α → β → Prop}
    {m : ℕ} {hm : 2 ≤ m} {x₀ : α} {y₀ : β}
    (p : BipHamPath adj m hm x₀ y₀) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k + 1 < m)
    (hadj : adj (p.fa ⟨k, by omega⟩) (p.fb ⟨m - 1, by omega⟩)) :
    (p.swap k hk1 hk2 hadj).fb ⟨m - 1, by omega⟩ = p.fb ⟨k, by omega⟩ := by
  show p.fb (swapIdxB m k hk2 ⟨m - 1, by omega⟩) = p.fb ⟨k, by omega⟩
  congr 1
  unfold swapIdxB
  split_ifs with h
  · dsimp only at h; omega
  · apply Fin.ext; dsimp only; omega

private lemma BipHamPath.swap_fa_k {α β : Type*} {adj : α → β → Prop}
    {m : ℕ} {hm : 2 ≤ m} {x₀ : α} {y₀ : β}
    (p : BipHamPath adj m hm x₀ y₀) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k + 1 < m)
    (hadj : adj (p.fa ⟨k, by omega⟩) (p.fb ⟨m - 1, by omega⟩)) :
    (p.swap k hk1 hk2 hadj).fa ⟨k, by omega⟩ = p.fa ⟨k, by omega⟩ := by
  show p.fa (swapIdxA m k ⟨k, by omega⟩) = p.fa ⟨k, by omega⟩
  congr 1
  simp [swapIdxA]

private lemma BipHamPath.swap_swap {α β : Type*} {adj : α → β → Prop}
    {m : ℕ} {hm : 2 ≤ m} {x₀ : α} {y₀ : β}
    (p : BipHamPath adj m hm x₀ y₀) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k + 1 < m)
    (hadj : adj (p.fa ⟨k, by omega⟩) (p.fb ⟨m - 1, by omega⟩))
    (hadj' : adj ((p.swap k hk1 hk2 hadj).fa ⟨k, by omega⟩)
      ((p.swap k hk1 hk2 hadj).fb ⟨m - 1, by omega⟩)) :
    (p.swap k hk1 hk2 hadj).swap k hk1 hk2 hadj' = p := by
  apply BipHamPath.ext
  · funext i; exact congrArg p.fa (swapIdxA_invol m k i)
  · funext i; exact congrArg p.fb (swapIdxB_invol m k hk2 i)

private lemma BipHamPath.swap_ne {α β : Type*} {adj : α → β → Prop}
    {m : ℕ} {hm : 2 ≤ m} {x₀ : α} {y₀ : β}
    (p : BipHamPath adj m hm x₀ y₀) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k + 1 < m)
    (hadj : adj (p.fa ⟨k, by omega⟩) (p.fb ⟨m - 1, by omega⟩)) :
    p.swap k hk1 hk2 hadj ≠ p := by
  intro heq
  have h1 := congrArg (fun q => q.fb ⟨m - 1, by omega⟩) heq
  rw [p.swap_fb_last k hk1 hk2 hadj] at h1
  have h2 := congrArg Fin.val (p.hfb_inj h1)
  dsimp only at h2
  omega

private def lollipopGraph {α β : Type*} (adj : α → β → Prop)
    (m : ℕ) (hm : 2 ≤ m) (x₀ : α) (y₀ : β) :
    SimpleGraph (BipHamPath adj m hm x₀ y₀) where
  Adj p q := ∃ (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k + 1 < m)
    (hadj : adj (p.fa ⟨k, by omega⟩) (p.fb ⟨m - 1, by omega⟩)),
    q = p.swap k hk1 hk2 hadj
  symm := ⟨by
    intro p q ⟨k, hk1, hk2, hadj, hq⟩
    subst hq
    have hadj' : adj ((p.swap k hk1 hk2 hadj).fa ⟨k, by omega⟩)
        ((p.swap k hk1 hk2 hadj).fb ⟨m - 1, by omega⟩) := by
      rw [p.swap_fa_k, p.swap_fb_last]
      exact p.hstep ⟨k, by omega⟩
    exact ⟨k, hk1, hk2, hadj', (p.swap_swap k hk1 hk2 hadj hadj').symm⟩⟩
  loopless := ⟨by
    intro p ⟨k, hk1, hk2, hadj, hq⟩
    exact p.swap_ne k hk1 hk2 hadj hq.symm⟩

private noncomputable def bipEdges {α β : Type*} [DecidableEq α] [DecidableEq β]
    {adj : α → β → Prop} {m : ℕ} {hm : 2 ≤ m} {x₀ : α} {y₀ : β}
    (p : BipHamPath adj m hm x₀ y₀) : Finset (α × β) :=
  (Finset.univ.image (fun i : Fin m => (p.fa i, p.fb i))) ∪
  (Finset.univ.image (fun i : Fin m => (p.fa ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩, p.fb i)))

private lemma eq_of_bipEdges_eq {α β : Type*} [DecidableEq α] [DecidableEq β]
    {adj : α → β → Prop} {m : ℕ} {hm : 2 ≤ m} {x₀ : α} {y₀ : β}
    {p q : BipHamPath adj m hm x₀ y₀} (h : bipEdges p = bipEdges q) : p = q := by
  have hstep : ∀ i : ℕ, (hi : i < m) → p.fa ⟨i, hi⟩ = q.fa ⟨i, hi⟩ ∧ p.fb ⟨i, hi⟩ = q.fb ⟨i, hi⟩ := by
    intro i
    induction i with
    | zero =>
      intro hi
      exact ⟨by rw [p.hfa0, q.hfa0], by rw [p.hfb0, q.hfb0]⟩
    | succ k ih =>
      intro hk
      obtain ⟨hfa_k, hfb_k⟩ := ih (by omega)
      have hmem1 : (p.fa ⟨k + 1, hk⟩, p.fb ⟨k, by omega⟩) ∈ bipEdges q := by
        rw [← h]
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨k, by omega⟩, Finset.mem_univ _, ?_⟩)
        congr 1
        · congr 1; apply Fin.ext; dsimp only; exact Nat.mod_eq_of_lt hk
      have hfa_succ : p.fa ⟨k + 1, hk⟩ = q.fa ⟨k + 1, hk⟩ := by
        rw [hfb_k] at hmem1
        rcases Finset.mem_union.mp hmem1 with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨j, _, hj⟩
          rcases Prod.mk.inj hj with ⟨hja, hjb⟩
          have hj_eq : j = ⟨k, by omega⟩ := q.hfb_inj hjb
          subst hj_eq
          exfalso
          have := p.hfa_inj (hja.symm.trans hfa_k.symm)
          have := congrArg Fin.val this
          dsimp only at this; omega
        · rcases Finset.mem_image.mp h2 with ⟨j, _, hj⟩
          rcases Prod.mk.inj hj with ⟨hja, hjb⟩
          have hj_eq : j = ⟨k, by omega⟩ := q.hfb_inj hjb
          subst hj_eq
          rw [← hja]
          congr 1; apply Fin.ext; dsimp only; exact Nat.mod_eq_of_lt hk
      have hmem2 : (p.fa ⟨k + 1, hk⟩, p.fb ⟨k + 1, hk⟩) ∈ bipEdges q := by
        rw [← h]
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨k + 1, hk⟩, Finset.mem_univ _, rfl⟩)
      have hfb_succ : p.fb ⟨k + 1, hk⟩ = q.fb ⟨k + 1, hk⟩ := by
        rw [hfa_succ] at hmem2
        rcases Finset.mem_union.mp hmem2 with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨j, _, hj⟩
          rcases Prod.mk.inj hj with ⟨hja, hjb⟩
          have hj_eq : j = ⟨k + 1, hk⟩ := q.hfa_inj hja
          subst hj_eq
          exact hjb.symm
        · rcases Finset.mem_image.mp h2 with ⟨j, _, hj⟩
          rcases Prod.mk.inj hj with ⟨hja, hjb⟩
          have hj_mod : (j.val + 1) % m = k + 1 := congrArg Fin.val (q.hfa_inj hja)
          have hj_val : j.val = k := by
            have hjlt := j.isLt
            by_cases hjm : j.val + 1 < m
            · rw [Nat.mod_eq_of_lt hjm] at hj_mod; omega
            · have hjeq : j.val + 1 = m := by omega
              rw [hjeq, Nat.mod_self] at hj_mod; omega
          have hj_eq : j = ⟨k, by omega⟩ := Fin.ext hj_val
          rw [hj_eq] at hjb
          exfalso
          have := p.hfb_inj (hjb.symm.trans hfb_k.symm)
          have := congrArg Fin.val this
          dsimp only at this; omega
      exact ⟨hfa_succ, hfb_succ⟩
  apply BipHamPath.ext
  · funext i; exact (hstep i.val i.isLt).1
  · funext i; exact (hstep i.val i.isLt).2

private lemma exists_second_bip_ham_cycle {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (adj : α → β → Prop) [DecidableRel adj]
    (m : ℕ) (hm : 2 ≤ m) (hα : Fintype.card α = m) (hβ : Fintype.card β = m)
    (hodd : ∀ b : β, Odd (Finset.univ.filter (fun a : α => adj a b)).card)
    (x₀ : α) (y₀ : β) (p₀ : BipHamPath adj m hm x₀ y₀)
    (hclose₀ : adj x₀ (p₀.fb ⟨m - 1, by omega⟩)) :
    ∃ p₁ : BipHamPath adj m hm x₀ y₀,
      adj x₀ (p₁.fb ⟨m - 1, by omega⟩) ∧ bipEdges p₁ ≠ bipEdges p₀ := by
  classical
  let L := lollipopGraph adj m hm x₀ y₀
  have hdeg_odd : ∀ p : BipHamPath adj m hm x₀ y₀,
      Odd (L.degree p) ↔ adj x₀ (p.fb ⟨m - 1, by omega⟩) := by
    intro p
    let u := p.fb ⟨m - 1, by omega⟩
    let Ku : Finset (Fin m) := Finset.univ.filter (fun k => adj (p.fa k) u)
    let Kval : Finset (Fin m) := Ku.filter (fun k => 1 ≤ k.val ∧ k.val + 1 < m)
    have hKu_card : Ku.card = (Finset.univ.filter (fun a : α => adj a u)).card := by
      have hbij_fa : Function.Bijective p.fa :=
        (Fintype.bijective_iff_injective_and_card p.fa).mpr
          ⟨p.hfa_inj, by rw [Fintype.card_fin, hα]⟩
      refine Finset.card_bij (fun k _ => p.fa k) ?_ ?_ ?_
      · intro k hk; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩
      · intro k₁ _ k₂ _ h; exact p.hfa_inj h
      · intro a ha
        obtain ⟨k, rfl⟩ := hbij_fa.2 a
        exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩, rfl⟩
    have hdeg_eq : L.degree p = Kval.card := by
      rw [← card_neighborFinset_eq_degree]
      symm
      refine Finset.card_bij
        (fun k hk =>
          have h1 := Finset.mem_filter.mp hk
          have h2 := Finset.mem_filter.mp h1.1
          p.swap k.val h1.2.1 h1.2.2 h2.2) ?_ ?_ ?_
      · intro k hk
        have h1 := Finset.mem_filter.mp hk
        have h2 := Finset.mem_filter.mp h1.1
        rw [mem_neighborFinset]
        exact ⟨k.val, h1.2.1, h1.2.2, h2.2, rfl⟩
      · intro k₁ hk₁ k₂ hk₂ heq
        have hlast := congrArg (fun q => q.fb ⟨m - 1, by omega⟩) heq
        simp only [BipHamPath.swap_fb_last] at hlast
        exact p.hfb_inj hlast
      · intro q hq
        rw [mem_neighborFinset] at hq
        rcases hq with ⟨k, hk1, hk2, hadj, rfl⟩
        refine ⟨⟨k, by omega⟩, ?_, rfl⟩
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, hk1, hk2⟩
    have hKu_odd : Odd Ku.card := hKu_card ▸ hodd u
    have hlast_mem : (⟨m - 1, by omega⟩ : Fin m) ∈ Ku :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.hstep ⟨m - 1, by omega⟩⟩
    have hlast_not : (⟨m - 1, by omega⟩ : Fin m) ∉ Kval := by
      intro h; exact absurd (Finset.mem_filter.mp h).2.2 (by dsimp only; omega)
    have h0_ne_last : (⟨0, by omega⟩ : Fin m) ≠ ⟨m - 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp only at this; omega
    have h0_not : (⟨0, by omega⟩ : Fin m) ∉ Kval := by
      intro h; exact absurd (Finset.mem_filter.mp h).2.1 (by dsimp only; omega)
    by_cases hcl : adj x₀ u
    · have h0_mem : (⟨0, by omega⟩ : Fin m) ∈ Ku := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [p.hfa0]; exact hcl
      have hKu_eq : Ku = insert ⟨0, by omega⟩ (insert ⟨m - 1, by omega⟩ Kval) := by
        ext k
        simp only [Finset.mem_insert, Kval, Finset.mem_filter]
        constructor
        · intro hk
          by_cases hk0 : k.val = 0
          · exact Or.inl (Fin.ext hk0)
          · by_cases hkm : k.val = m - 1
            · exact Or.inr (Or.inl (Fin.ext hkm))
            · exact Or.inr (Or.inr ⟨hk, by omega, by omega⟩)
        · rintro (rfl | rfl | ⟨hk, _⟩)
          · exact h0_mem
          · exact hlast_mem
          · exact hk
      have hcard_rel : Ku.card = Kval.card + 2 := by
        rw [hKu_eq,
          Finset.card_insert_of_notMem (by
            simp only [Finset.mem_insert, not_or]; exact ⟨h0_ne_last, h0_not⟩),
          Finset.card_insert_of_notMem hlast_not]
      rw [hdeg_eq]
      constructor
      · intro _; exact hcl
      · intro _
        rcases hKu_odd with ⟨t, ht⟩
        exact ⟨t - 1, by omega⟩
    · have h0_notKu : (⟨0, by omega⟩ : Fin m) ∉ Ku := by
        intro h
        have := (Finset.mem_filter.mp h).2
        rw [p.hfa0] at this
        exact hcl this
      have hKu_eq : Ku = insert ⟨m - 1, by omega⟩ Kval := by
        ext k
        simp only [Finset.mem_insert, Kval, Finset.mem_filter]
        constructor
        · intro hk
          by_cases hk0 : k.val = 0
          · have hk_eq : k = ⟨0, by omega⟩ := Fin.ext hk0
            exact absurd (hk_eq ▸ hk) h0_notKu
          · by_cases hkm : k.val = m - 1
            · exact Or.inl (Fin.ext hkm)
            · exact Or.inr ⟨hk, by omega, by omega⟩
        · rintro (rfl | ⟨hk, _⟩)
          · exact hlast_mem
          · exact hk
      have hcard_rel : Ku.card = Kval.card + 1 := by
        rw [hKu_eq, Finset.card_insert_of_notMem hlast_not]
      rw [hdeg_eq]
      constructor
      · intro hoddK
        exfalso
        rcases hKu_odd with ⟨t₁, ht₁⟩
        rcases hoddK with ⟨t₂, ht₂⟩
        omega
      · intro h; exact absurd h hcl
  have heven : Even (Finset.univ.filter (fun p : BipHamPath adj m hm x₀ y₀ =>
      adj x₀ (p.fb ⟨m - 1, by omega⟩))).card := by
    have heq : (Finset.univ.filter (fun p : BipHamPath adj m hm x₀ y₀ =>
        adj x₀ (p.fb ⟨m - 1, by omega⟩))) =
        (Finset.univ.filter (fun p : BipHamPath adj m hm x₀ y₀ => Odd (L.degree p))) := by
      ext p; simp [hdeg_odd]
    rw [heq]
    exact L.even_card_odd_degree_vertices
  let Cset := Finset.univ.filter (fun p : BipHamPath adj m hm x₀ y₀ =>
    adj x₀ (p.fb ⟨m - 1, by omega⟩))
  have hp₀_mem : p₀ ∈ Cset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hclose₀⟩
  have hcard_ge2 : 2 ≤ Cset.card := by
    have hpos : 1 ≤ Cset.card := Finset.one_le_card.mpr ⟨p₀, hp₀_mem⟩
    rcases heven with ⟨t, ht⟩
    change Cset.card = t + t at ht
    omega
  have hne : (Cset.erase p₀).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have := Finset.card_erase_of_mem hp₀_mem
    rw [h, Finset.card_empty] at this
    omega
  obtain ⟨p₁, hp₁⟩ := hne
  rcases Finset.mem_erase.mp hp₁ with ⟨hne1, hp₁C⟩
  exact ⟨p₁, (Finset.mem_filter.mp hp₁C).2, fun heq => hne1 (eq_of_bipEdges_eq heq)⟩

/-! ### Part 4: Walks, Subdivision Reduction, and Main Theorem -/

private lemma walk_edges_eq_map_getVert {V : Type*} {G : SimpleGraph V} :
    ∀ {u w : V} (p : G.Walk u w),
      p.edges = (List.finRange p.length).map
        (fun i => s(p.getVert i.val, p.getVert (i.val + 1)))
  | _, _, .nil => rfl
  | _, _, .cons h p => by
    simp only [Walk.edges_cons, Walk.length_cons, List.finRange_succ, List.map_cons,
      List.map_map]
    congr 1
    · simp [Walk.getVert_zero]
    · rw [walk_edges_eq_map_getVert p]
      rfl

private lemma walk_support_eq_map_getVert {V : Type*} {G : SimpleGraph V} :
    ∀ {u w : V} (p : G.Walk u w),
      p.support = (List.finRange (p.length + 1)).map (fun i => p.getVert i.val)
  | _, _, .nil => rfl
  | _, _, .cons h p => by
    rw [Walk.support_cons, Walk.length_cons, List.finRange_succ, List.map_cons, List.map_map]
    congr 1
    rw [walk_support_eq_map_getVert p]
    rfl

private lemma cycle_to_equiv {V : Type*} [Fintype V] [DecidableEq V] [NeZero (Fintype.card V)]
    {G : SimpleGraph V} {v : V} {c : G.Walk v v} (hc : IsHamiltonianCycle G c) :
    ∃ (cyc : Fin (Fintype.card V) ≃ V),
      (∀ i : Fin (Fintype.card V), G.Adj (cyc i) (cyc (i + 1))) ∧
      c.edges.toFinset =
        Finset.univ.image (fun i : Fin (Fintype.card V) => s(cyc i, cyc (i + 1))) := by
  have hcyc : c.IsCycle := hc.1
  have hham : ∀ w : V, w ∈ c.support := hc.2
  have hlen_pos : 0 < c.length := Nat.lt_of_lt_of_le (by omega) hcyc.three_le_length
  have htail_nodup : c.support.tail.Nodup := hcyc.support_nodup
  have htail_mem : ∀ w : V, w ∈ c.support.tail := by
    intro w
    have hw := hham w
    cases hc_eq : c with
    | nil => exact absurd hc_eq hcyc.ne_nil
    | cons hadj p =>
      rw [hc_eq] at hw
      rw [Walk.support_cons] at hw ⊢
      rcases List.mem_cons.mp hw with rfl | hwp
      · simp only [List.tail_cons]
        exact Walk.end_mem_support p
      · simp only [List.tail_cons]
        exact hwp
  have htail_len : c.support.tail.length = Fintype.card V := by
    have h1 : c.support.tail.toFinset = Finset.univ := by
      ext w; simp [htail_mem w]
    rw [← Finset.card_univ, ← h1, List.toFinset_card_of_nodup htail_nodup]
  have hclen : c.length = Fintype.card V := by
    have hsup : c.support.length = c.length + 1 := Walk.length_support c
    have htl : c.support.tail.length = c.support.length - 1 := List.length_tail
    omega
  have hget_last : c.getVert c.length = v := Walk.getVert_length c
  have hget_zero : c.getVert 0 = v := Walk.getVert_zero c
  have htail_eq : c.support.tail =
      (List.finRange c.length).map (fun i => c.getVert (i.val + 1)) := by
    rw [walk_support_eq_map_getVert c, List.finRange_succ, List.map_cons, List.tail_cons,
      List.map_map]
    rfl
  let f : Fin (Fintype.card V) → V := fun i => c.getVert i.val
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hnodup_map : ((List.finRange c.length).map (fun k => c.getVert (k.val + 1))).Nodup :=
      htail_eq ▸ htail_nodup
    have hshift : ∀ a : Fin (Fintype.card V),
        ∃ k : Fin c.length, c.getVert (k.val + 1) = f a := by
      intro a
      by_cases ha0 : a.val = 0
      · refine ⟨⟨c.length - 1, by omega⟩, ?_⟩
        have h1 : c.length - 1 + 1 = c.length := by omega
        rw [h1, hget_last]
        simp [f, ha0, hget_zero]
      · refine ⟨⟨a.val - 1, by omega⟩, ?_⟩
        have h1 : a.val - 1 + 1 = a.val := by omega
        simp [f, h1]
    obtain ⟨ki, hki⟩ := hshift i
    obtain ⟨kj, hkj⟩ := hshift j
    have hmap_inj : Function.Injective (fun k : Fin c.length => c.getVert (k.val + 1)) := by
      intro k₁ k₂ hk
      have hnod := (List.nodup_map_iff_inj_on (List.nodup_finRange c.length)).mp hnodup_map
      exact hnod k₁ (List.mem_finRange k₁) k₂ (List.mem_finRange k₂) hk
    have hkeq : ki = kj := hmap_inj (hki.trans (hij.trans hkj.symm))
    have hval_eq : ∀ a : Fin (Fintype.card V), ∀ k : Fin c.length,
        c.getVert (k.val + 1) = f a → (k.val + 1) % Fintype.card V = a.val := by
      intro a k hk
      by_cases ha0 : a.val = 0
      · have hkf : k = ⟨c.length - 1, by omega⟩ := by
          apply hmap_inj
          dsimp only
          have h1 : c.length - 1 + 1 = c.length := by omega
          rw [hk, h1, hget_last]
          simp [f, ha0, hget_zero]
        rw [hkf]; dsimp only
        have h1 : c.length - 1 + 1 = Fintype.card V := by omega
        rw [h1, Nat.mod_self, ha0]
      · have hkf : k = ⟨a.val - 1, by omega⟩ := by
          apply hmap_inj
          dsimp only
          have h1 : a.val - 1 + 1 = a.val := by omega
          rw [hk]; simp [f, h1]
        rw [hkf]; dsimp only
        have h1 : a.val - 1 + 1 = a.val := by omega
        rw [h1, Nat.mod_eq_of_lt a.isLt]
    apply Fin.ext
    rw [← hval_eq i ki hki, ← hval_eq j kj hkj, hkeq]
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, Fintype.card_fin _⟩
  let cyc : Fin (Fintype.card V) ≃ V := Equiv.ofBijective f hf_bij
  have hcyc_succ : ∀ i : Fin (Fintype.card V),
      c.getVert (i.val + 1) = cyc (i + 1) := by
    intro i
    change c.getVert (i.val + 1) = c.getVert ((i + 1).val)
    have h1val : (1 : Fin (Fintype.card V)).val = 1 := by
      change 1 % Fintype.card V = 1
      have : 3 ≤ Fintype.card V := by
        rw [← hclen]; exact hcyc.three_le_length
      exact Nat.mod_eq_of_lt (by omega)
    rw [Fin.val_add, h1val]
    by_cases hlt : i.val + 1 < Fintype.card V
    · rw [Nat.mod_eq_of_lt hlt]
    · have heq : i.val + 1 = Fintype.card V := by omega
      rw [heq, Nat.mod_self, ← hclen, hget_last, hget_zero]
  refine ⟨cyc, ?_, ?_⟩
  · intro i
    rw [← hcyc_succ i]
    exact c.adj_getVert_succ (by omega)
  · ext e
    rw [List.mem_toFinset, walk_edges_eq_map_getVert c, List.mem_map, Finset.mem_image]
    constructor
    · rintro ⟨i, _, rfl⟩
      refine ⟨⟨i.val, by omega⟩, Finset.mem_univ _, ?_⟩
      rw [← hcyc_succ ⟨i.val, by omega⟩]
      rfl
    · rintro ⟨i, _, rfl⟩
      refine ⟨⟨i.val, by omega⟩, List.mem_finRange _, ?_⟩
      rw [← hcyc_succ i]
      rfl

/-- Any closed walk of length `≥ 3` whose `support.dropLast` has no duplicates is a cycle. -/
private lemma isCycle_of_support_dropLast_nodup {V : Type*} {G : SimpleGraph V}
    {u : V} (p : G.Walk u u) (hlen : 3 ≤ p.length) (hnodup : p.support.dropLast.Nodup) :
    p.IsCycle := by
  have hne : p ≠ Walk.nil := by
    intro h; subst h; simp at hlen
  have hdrop_eq : p.support.dropLast = (List.finRange p.length).map (fun i => p.getVert i.val) := by
    rw [walk_support_eq_map_getVert p]
    have hsplit : List.finRange (p.length + 1) =
        (List.finRange p.length).map Fin.castSucc ++ [Fin.last p.length] := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp only [List.length_finRange] at hi1
        by_cases h : i < p.length
        · rw [List.getElem_finRange, List.getElem_append_left (by simp [h]),
            List.getElem_map, List.getElem_finRange]
          rfl
        · have hi_eq : i = p.length := by omega
          subst hi_eq
          rw [List.getElem_finRange, List.getElem_append_right (by simp)]
          simp [Fin.last]
    rw [hsplit, List.map_append, List.map_singleton, List.dropLast_append_of_ne_nil (by simp),
      List.dropLast_singleton, List.append_nil, List.map_map]
    rfl
  have hget_inj : ∀ i j : Fin p.length, p.getVert i.val = p.getVert j.val → i = j := by
    have hnod : ((List.finRange p.length).map (fun i => p.getVert i.val)).Nodup :=
      hdrop_eq ▸ hnodup
    have hinj := (List.nodup_map_iff_inj_on (List.nodup_finRange p.length)).mp hnod
    exact fun i j hij => hinj i (List.mem_finRange i) j (List.mem_finRange j) hij
  have htail_nodup : p.support.tail.Nodup := by
    rw [walk_support_eq_map_getVert p, List.finRange_succ, List.map_cons, List.tail_cons,
      List.map_map]
    rw [List.nodup_map_iff_inj_on (List.nodup_finRange p.length)]
    intro i _ j _ hij
    dsimp only [Function.comp_apply, Fin.val_succ] at hij
    by_cases hi : i.val + 1 < p.length <;> by_cases hj : j.val + 1 < p.length
    · have := congrArg Fin.val (hget_inj ⟨i.val + 1, hi⟩ ⟨j.val + 1, hj⟩ hij)
      exact Fin.ext (by dsimp only at this; omega)
    · have hj_eq : j.val + 1 = p.length := by omega
      have hij' : p.getVert (i.val + 1) = p.getVert 0 := by
        rw [hij, hj_eq, Walk.getVert_length, Walk.getVert_zero]
      have := congrArg Fin.val (hget_inj ⟨i.val + 1, hi⟩ ⟨0, by omega⟩ hij')
      dsimp only at this; omega
    · have hi_eq : i.val + 1 = p.length := by omega
      have hij' : p.getVert 0 = p.getVert (j.val + 1) := by
        rw [← hij, hi_eq, Walk.getVert_length, Walk.getVert_zero]
      have := congrArg Fin.val (hget_inj ⟨0, by omega⟩ ⟨j.val + 1, hj⟩ hij')
      dsimp only at this; omega
    · exact Fin.ext (by omega)
  have hedges_nodup : p.edges.Nodup := by
    rw [walk_edges_eq_map_getVert p]
    rw [List.nodup_map_iff_inj_on (List.nodup_finRange p.length)]
    intro i _ j _ hij
    have hget_mod : ∀ a : Fin p.length,
        p.getVert (a.val + 1) = p.getVert ((a.val + 1) % p.length) := by
      intro a
      by_cases ha : a.val + 1 < p.length
      · rw [Nat.mod_eq_of_lt ha]
      · have hae : a.val + 1 = p.length := by omega
        rw [hae, Nat.mod_self, Walk.getVert_length, Walk.getVert_zero]
    rw [hget_mod i, hget_mod j] at hij
    rcases Sym2.eq_iff.mp hij with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact hget_inj i j h1
    · have heq1 : i.val = (j.val + 1) % p.length :=
        congrArg Fin.val (hget_inj i ⟨(j.val + 1) % p.length, Nat.mod_lt _ (by omega)⟩ h1)
      have heq2 : (i.val + 1) % p.length = j.val :=
        congrArg Fin.val (hget_inj ⟨(i.val + 1) % p.length, Nat.mod_lt _ (by omega)⟩ j h2)
      have hi := i.isLt; have hj := j.isLt
      by_cases hi1 : i.val + 1 < p.length <;> by_cases hj1 : j.val + 1 < p.length
      · rw [Nat.mod_eq_of_lt hi1] at heq2
        rw [Nat.mod_eq_of_lt hj1] at heq1
        omega
      · rw [Nat.mod_eq_of_lt hi1] at heq2
        have hje : j.val + 1 = p.length := by omega
        rw [hje, Nat.mod_self] at heq1
        omega
      · have hie : i.val + 1 = p.length := by omega
        rw [hie, Nat.mod_self] at heq2
        rw [Nat.mod_eq_of_lt hj1] at heq1
        omega
      · exact Fin.ext (by omega)
  exact ⟨⟨⟨hedges_nodup⟩, hne⟩, htail_nodup⟩

private lemma unsubdivide_bip_ham_cycle
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {n : ℕ} [NeZero n] (hn3 : 3 ≤ n) (hcardV : Fintype.card V = n) (cyc : Fin n ≃ V)
    (hcyc_adj : ∀ i : Fin n, G.Adj (cyc i) (cyc (i + 1)))
    (A W : Finset V) (hW_mem : ∀ u, u ∈ W ↔ u ∉ A)
    (WW : Finset (Fin n)) (m : ℕ) (hm : 2 ≤ m)
    (hα_card : Fintype.card ({a : V // a ∈ A} ⊕ {i : Fin n // i ∈ WW}) = m)
    (hβ_card : Fintype.card {u : V // u ∈ W} = m)
    (adj : ({a : V // a ∈ A} ⊕ {i : Fin n // i ∈ WW}) → {u : V // u ∈ W} → Prop)
    (hadj_A_G : ∀ (a : {u : V // u ∈ A}) (w : {u : V // u ∈ W}),
      adj (Sum.inl a) w → G.Adj a.1 w.1)
    (hadj_WW : ∀ (e : {i : Fin n // i ∈ WW}) (w : {u : V // u ∈ W}),
      adj (Sum.inr e) w ↔ w.1 = cyc e.1 ∨ w.1 = cyc (e.1 + 1))
    (x₀ : {a : V // a ∈ A} ⊕ {i : Fin n // i ∈ WW}) (y₀ : {u : V // u ∈ W})
    (p₁ : BipHamPath adj m hm x₀ y₀)
    (hclose₁ : adj x₀ (p₁.fb ⟨m - 1, by omega⟩)) :
    ∃ (w : V) (c' : G.Walk w w), IsHamiltonianCycle G c' ∧
      ∀ (a : {u : V // u ∈ A}) (w' : {u : V // u ∈ W}),
        s(a.1, w'.1) ∈ c'.edges.toFinset ↔ (Sum.inl a, w') ∈ bipEdges p₁ := by
  classical
  have hp₁_next_adj : ∀ i : Fin m,
      adj (p₁.fa ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩) (p₁.fb i) := by
    intro i
    by_cases hlt : i.val + 1 < m
    · have heq : (⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨i.val + 1, hlt⟩ :=
        Fin.ext (Nat.mod_eq_of_lt hlt)
      rw [heq]; exact p₁.hnext i.val hlt
    · have him : i.val = m - 1 := by omega
      have heq1 : (⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨0, by omega⟩ := by
        apply Fin.ext; dsimp only; rw [show i.val + 1 = m by omega, Nat.mod_self]
      have heq2 : i = ⟨m - 1, by omega⟩ := Fin.ext him
      rw [heq1, p₁.hfa0, heq2]; exact hclose₁
  have hp₁_WW_adj : ∀ (i : Fin m) (e : {j : Fin n // j ∈ WW}),
      p₁.fa ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ = Sum.inr e →
      G.Adj (p₁.fb i).1 (p₁.fb ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩).1 := by
    intro i e he
    let j : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩
    have hij : i ≠ j := by
      intro h
      have h1 : i.val = (i.val + 1) % m := congrArg Fin.val h
      by_cases hlt : i.val + 1 < m
      · rw [Nat.mod_eq_of_lt hlt] at h1; omega
      · rw [show i.val + 1 = m by omega, Nat.mod_self] at h1; omega
    have hne : (p₁.fb i).1 ≠ (p₁.fb j).1 := fun h => hij (p₁.hfb_inj (Subtype.ext h))
    have h1 : (p₁.fb i).1 = cyc e.1 ∨ (p₁.fb i).1 = cyc (e.1 + 1) :=
      (hadj_WW e (p₁.fb i)).mp (he ▸ hp₁_next_adj i)
    have h2 : (p₁.fb j).1 = cyc e.1 ∨ (p₁.fb j).1 = cyc (e.1 + 1) :=
      (hadj_WW e (p₁.fb j)).mp (he ▸ p₁.hstep j)
    rcases h1 with ha | hb <;> rcases h2 with hc | hd
    · exact absurd (ha.trans hc.symm) hne
    · rw [ha, hd]; exact hcyc_adj e.1
    · rw [hb, hc]; exact G.adj_symm (hcyc_adj e.1)
    · exact absurd (hb.trans hd.symm) hne
  let segVerts : Fin m → List V := fun i =>
    match p₁.fa ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ with
    | Sum.inl a => [(p₁.fb i).1, a.1]
    | Sum.inr _ => [(p₁.fb i).1]
  let segEdges : Fin m → List (Sym2 V) := fun i =>
    let j : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩
    match p₁.fa j with
    | Sum.inl a => [s((p₁.fb i).1, a.1), s(a.1, (p₁.fb j).1)]
    | Sum.inr _ => [s((p₁.fb i).1, (p₁.fb j).1)]
  have hbuild : ∀ (k : ℕ) (hk : k ≤ m),
      ∃ q : G.Walk (p₁.fb ⟨(m - k) % m, Nat.mod_lt _ (by omega)⟩).1
                   (p₁.fb ⟨0, by omega⟩).1,
        q.support = ((List.range k).flatMap (fun t =>
          segVerts ⟨(m - k + t) % m, Nat.mod_lt _ (by omega)⟩)) ++ [(p₁.fb ⟨0, by omega⟩).1] ∧
        q.edges = (List.range k).flatMap (fun t =>
          segEdges ⟨(m - k + t) % m, Nat.mod_lt _ (by omega)⟩) := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : (⟨(m - 0) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨0, by omega⟩ := by
        apply Fin.ext; dsimp only; rw [Nat.sub_zero, Nat.mod_self]
      rw [h0]
      exact ⟨Walk.nil, by simp, by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨q, hq_sup, hq_edg⟩ := ih (by omega)
      let i : Fin m := ⟨(m - (k + 1)) % m, Nat.mod_lt _ (by omega)⟩
      let j : Fin m := ⟨(m - k) % m, Nat.mod_lt _ (by omega)⟩
      have hij : (⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = j := by
        apply Fin.ext; dsimp [i, j]
        have h1 : m - (k + 1) < m := by omega
        rw [Nat.mod_eq_of_lt h1, show m - (k + 1) + 1 = m - k by omega]
      have hrange_shift : ∀ {γ : Type} (f : Fin m → List γ),
          (List.range (k + 1)).flatMap (fun t =>
            f ⟨(m - (k + 1) + t) % m, Nat.mod_lt _ (by omega)⟩) =
          f i ++ (List.range k).flatMap (fun t =>
            f ⟨(m - k + t) % m, Nat.mod_lt _ (by omega)⟩) := by
        intro γ f
        have hhead : f ⟨(m - (k + 1) + 0) % m, Nat.mod_lt _ (by omega)⟩ = f i := rfl
        have htail : (List.range k).flatMap (fun t =>
            f ⟨(m - (k + 1) + (t + 1)) % m, Nat.mod_lt _ (by omega)⟩) =
            (List.range k).flatMap (fun t =>
              f ⟨(m - k + t) % m, Nat.mod_lt _ (by omega)⟩) := by
          refine List.flatMap_congr fun t _ => ?_
          congr 1; apply Fin.ext; dsimp only
          rw [show m - (k + 1) + (t + 1) = m - k + t by omega]
        rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
        exact congrArg₂ (· ++ ·) hhead htail
      cases hfa : p₁.fa j with
      | inl a =>
        have h1 : G.Adj (p₁.fb i).1 a.1 :=
          G.adj_symm (hadj_A_G a (p₁.fb i) (by rw [← hfa, ← hij]; exact hp₁_next_adj i))
        have h2 : G.Adj a.1 (p₁.fb j).1 :=
          hadj_A_G a (p₁.fb j) (by rw [← hfa]; exact p₁.hstep j)
        refine ⟨Walk.cons h1 (Walk.cons h2 q), ?_, ?_⟩
        · rw [Walk.support_cons, Walk.support_cons, hq_sup, hrange_shift segVerts]
          dsimp only [segVerts]; rw [hij, hfa]; rfl
        · rw [Walk.edges_cons, Walk.edges_cons, hq_edg, hrange_shift segEdges]
          dsimp only [segEdges]; rw [hij, hfa]; rfl
      | inr e =>
        have h12 : G.Adj (p₁.fb i).1 (p₁.fb j).1 := by
          have := hp₁_WW_adj i e (by rw [hij]; exact hfa)
          rwa [hij] at this
        refine ⟨Walk.cons h12 q, ?_, ?_⟩
        · rw [Walk.support_cons, hq_sup, hrange_shift segVerts]
          dsimp only [segVerts]; rw [hij, hfa]; rfl
        · rw [Walk.edges_cons, hq_edg, hrange_shift segEdges]
          dsimp only [segEdges]; rw [hij, hfa]; rfl
  obtain ⟨c'₀, hc'₀_sup, hc'₀_edg⟩ := hbuild m (le_refl m)
  have h0m : (⟨(m - m) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨0, by omega⟩ := by
    apply Fin.ext; simp
  let c' : G.Walk (p₁.fb ⟨0, by omega⟩).1 (p₁.fb ⟨0, by omega⟩).1 :=
    c'₀.copy (by rw [h0m]) rfl
  have hflat_eq : ∀ {γ : Type} (f : Fin m → List γ),
      (List.range m).flatMap (fun t => f ⟨(m - m + t) % m, Nat.mod_lt _ (by omega)⟩) =
      (List.finRange m).flatMap f := by
    intro γ f
    rw [List.flatMap, List.flatMap]
    congr 1
    apply List.ext_getElem
    · simp
    · intro idx hi1 hi2
      simp only [List.length_map, List.length_range] at hi1
      rw [List.getElem_map, List.getElem_range, List.getElem_map, List.getElem_finRange]
      congr 1; apply Fin.ext; dsimp only
      rw [Nat.sub_self, zero_add, Nat.mod_eq_of_lt hi1]
      simp
  have hc'_sup : c'.support =
      (List.finRange m).flatMap segVerts ++ [(p₁.fb ⟨0, by omega⟩).1] := by
    rw [Walk.support_copy, hc'₀_sup, hflat_eq segVerts]
  have hc'_edg : c'.edges = (List.finRange m).flatMap segEdges := by
    rw [Walk.edges_copy, hc'₀_edg, hflat_eq segEdges]
  have hbij_fa₁ : Function.Bijective p₁.fa :=
    (Fintype.bijective_iff_injective_and_card p₁.fa).mpr
      ⟨p₁.hfa_inj, by rw [Fintype.card_fin, hα_card]⟩
  have hbij_fb₁ : Function.Bijective p₁.fb :=
    (Fintype.bijective_iff_injective_and_card p₁.fb).mpr
      ⟨p₁.hfb_inj, by rw [Fintype.card_fin, hβ_card]⟩
  have hprev_succ : ∀ j : Fin m,
      let i : Fin m := ⟨(j.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩
      (⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = j := by
    intro j
    apply Fin.ext; dsimp only
    by_cases hj0 : j.val = 0
    · have hm1 : m - 1 < m := by omega
      rw [hj0, zero_add, Nat.mod_eq_of_lt hm1, show m - 1 + 1 = m by omega, Nat.mod_self]
    · have h1 : (j.val + m - 1) % m = j.val - 1 := by
        have : j.val + m - 1 = (j.val - 1) + m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1, show j.val - 1 + 1 = j.val by omega, Nat.mod_eq_of_lt j.isLt]
  have hc'_ham : ∀ u : V, u ∈ c'.support := by
    intro u
    rw [hc'_sup, List.mem_append]
    left
    rw [List.mem_flatMap]
    by_cases huA : u ∈ A
    · obtain ⟨j, hj⟩ := hbij_fa₁.2 (Sum.inl ⟨u, huA⟩)
      let i : Fin m := ⟨(j.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩
      have hij : (⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = j := hprev_succ j
      refine ⟨i, List.mem_finRange i, ?_⟩
      dsimp only [segVerts]; rw [hij, hj]; simp
    · obtain ⟨i, hi⟩ := hbij_fb₁.2 ⟨u, (hW_mem u).mpr huA⟩
      refine ⟨i, List.mem_finRange i, ?_⟩
      dsimp only [segVerts]
      cases p₁.fa ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ <;>
        simp [congrArg Subtype.val hi]
  have hdrop_nodup : c'.support.dropLast.Nodup := by
    rw [hc'_sup, List.dropLast_append_of_ne_nil (by simp), List.dropLast_singleton,
      List.append_nil]
    rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro i _
      dsimp only [segVerts]
      cases hfa : p₁.fa ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ with
      | inl a =>
        simp only [List.nodup_cons, List.mem_singleton, List.nodup_nil, and_true]
        exact ⟨fun heq => (hW_mem _).mp (p₁.fb i).2 (heq ▸ a.2), List.not_mem_nil⟩
      | inr _ => exact List.nodup_singleton _
    · refine List.Pairwise.imp_of_mem ?_ (List.nodup_finRange m)
      intro i j _ _ hij
      dsimp only [Function.onFun]
      rw [List.disjoint_iff_ne]
      intro u hu v hv heq
      subst heq
      dsimp only [segVerts] at hu hv
      cases hfi : p₁.fa ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ with
      | inl ai =>
        rw [hfi] at hu
        cases hfj : p₁.fa ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩ with
        | inl aj =>
          rw [hfj] at hv
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
          rcases hu with rfl | rfl <;> rcases hv with h1 | h2
          · exact hij (p₁.hfb_inj (Subtype.ext h1))
          · exact (hW_mem _).mp (p₁.fb i).2 (h2 ▸ aj.2)
          · exact (hW_mem _).mp (p₁.fb j).2 (h1 ▸ ai.2)
          · have hfa_eq := p₁.hfa_inj (hfi.trans ((congrArg Sum.inl (Subtype.ext h2)).trans hfj.symm))
            have hmod : (i.val + 1) % m = (j.val + 1) % m := congrArg Fin.val hfa_eq
            apply hij; apply Fin.ext
            have hi := i.isLt; have hj := j.isLt
            by_cases hi1 : i.val + 1 < m <;> by_cases hj1 : j.val + 1 < m
            · rw [Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hj1] at hmod; omega
            · rw [Nat.mod_eq_of_lt hi1, show j.val + 1 = m by omega, Nat.mod_self] at hmod; omega
            · rw [show i.val + 1 = m by omega, Nat.mod_self, Nat.mod_eq_of_lt hj1] at hmod; omega
            · omega
        | inr ej =>
          rw [hfj] at hv
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
          rcases hu with rfl | rfl
          · exact hij (p₁.hfb_inj (Subtype.ext hv))
          · exact (hW_mem _).mp (p₁.fb j).2 (hv ▸ ai.2)
      | inr ei =>
        rw [hfi] at hu
        cases hfj : p₁.fa ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩ with
        | inl aj =>
          rw [hfj] at hv
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
          rcases hv with h1 | h2
          · exact hij (p₁.hfb_inj (Subtype.ext (hu.symm.trans h1)))
          · exact (hW_mem _).mp (p₁.fb i).2 ((h2.symm.trans hu) ▸ aj.2)
        | inr ej =>
          rw [hfj] at hv
          simp only [List.mem_singleton] at hu hv
          exact hij (p₁.hfb_inj (Subtype.ext (hu.symm.trans hv)))
  have hc'_len : 3 ≤ c'.length := by
    have hcard : Fintype.card V ≤ c'.support.dropLast.length := by
      have hsub : Finset.univ ⊆ c'.support.dropLast.toFinset := by
        intro u _
        rw [List.mem_toFinset]
        have hu := hc'_ham u
        rw [hc'_sup, List.dropLast_append_of_ne_nil (by simp), List.dropLast_singleton,
          List.append_nil]
        rw [hc'_sup, List.mem_append, List.mem_singleton] at hu
        rcases hu with h1 | rfl
        · exact h1
        · rw [List.mem_flatMap]
          refine ⟨⟨0, by omega⟩, List.mem_finRange _, ?_⟩
          dsimp only [segVerts]
          cases p₁.fa ⟨(0 + 1) % m, Nat.mod_lt _ (by omega)⟩ <;> simp
      calc Fintype.card V = (Finset.univ : Finset V).card := Finset.card_univ.symm
        _ ≤ c'.support.dropLast.toFinset.card := Finset.card_le_card hsub
        _ ≤ c'.support.dropLast.length := List.toFinset_card_le _
    have hsup_len := Walk.length_support c'
    have hdl : c'.support.dropLast.length = c'.support.length - 1 := List.length_dropLast
    omega
  have hc'_hamCyc : IsHamiltonianCycle G c' :=
    ⟨isCycle_of_support_dropLast_nodup c' hc'_len hdrop_nodup, hc'_ham⟩
  have hc'_AW : ∀ (a : {u : V // u ∈ A}) (w : {u : V // u ∈ W}),
      s(a.1, w.1) ∈ c'.edges.toFinset ↔ (Sum.inl a, w) ∈ bipEdges p₁ := by
    intro a w
    rw [List.mem_toFinset, hc'_edg, List.mem_flatMap]
    constructor
    · rintro ⟨i, _, hi⟩
      dsimp only [segEdges] at hi
      cases hfa : p₁.fa ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ with
      | inl a' =>
        rw [hfa] at hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with h1 | h2
        · rcases Sym2.eq_iff.mp h1 with ⟨ha1, hw1⟩ | ⟨ha1, hw1⟩
          · exfalso; exact (hW_mem _).mp (p₁.fb i).2 (ha1 ▸ a.2)
          · have ha_eq : a = a' := Subtype.ext ha1
            have hw_eq : w = p₁.fb i := Subtype.ext hw1
            subst ha_eq; subst hw_eq
            exact Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by rw [hfa]⟩)
        · rcases Sym2.eq_iff.mp h2 with ⟨ha1, hw1⟩ | ⟨ha1, hw1⟩
          · have ha_eq : a = a' := Subtype.ext ha1
            have hw_eq : w = p₁.fb ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ := Subtype.ext hw1
            subst ha_eq; subst hw_eq
            exact Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩,
                Finset.mem_univ _, by rw [hfa]⟩)
          · exfalso; exact (hW_mem _).mp w.2 (hw1 ▸ a'.2)
      | inr e =>
        rw [hfa] at hi
        simp only [List.mem_singleton] at hi
        rcases Sym2.eq_iff.mp hi with ⟨ha1, _⟩ | ⟨ha1, _⟩
        · exfalso; exact (hW_mem _).mp (p₁.fb i).2 (ha1 ▸ a.2)
        · exfalso
          exact (hW_mem _).mp (p₁.fb ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩).2 (ha1 ▸ a.2)
    · intro hmem
      rcases Finset.mem_union.mp hmem with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨j, _, hj⟩
        rcases Prod.mk.inj hj with ⟨hfa, hfb⟩
        let i : Fin m := ⟨(j.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩
        have hij : (⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = j := hprev_succ j
        refine ⟨i, List.mem_finRange i, ?_⟩
        dsimp only [segEdges]; rw [hij, hfa, hfb]
        exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
      · rcases Finset.mem_image.mp h2 with ⟨i, _, hi⟩
        rcases Prod.mk.inj hi with ⟨hfa, hfb⟩
        refine ⟨i, List.mem_finRange i, ?_⟩
        dsimp only [segEdges]; rw [hfa, hfb]
        exact List.mem_cons.mpr (Or.inl Sym2.eq_swap)
  exact ⟨(p₁.fb ⟨0, by omega⟩).1, c', hc'_hamCyc, hc'_AW⟩

/-- Main theorem (Thomassen 1998): every `r`-regular Hamiltonian graph with `r ≥ 300` has a
second Hamiltonian cycle with a different edge set. -/
private theorem thomassen_second_cycle
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℕ) (hr : 300 ≤ r) (hreg : ∀ v, G.degree v = r)
    (v : V) (c : G.Walk v v) (hc : IsHamiltonianCycle G c) :
    ∃ (w : V) (c' : G.Walk w w), IsHamiltonianCycle G c' ∧
      c'.edges.toFinset ≠ c.edges.toFinset := by
  classical
  let n := Fintype.card V
  have hn : 301 ≤ n := by
    have hsub : G.neighborFinset v ⊆ Finset.univ.erase v := by
      intro u hu
      exact Finset.mem_erase.mpr
        ⟨(G.ne_of_adj ((G.mem_neighborFinset v u).mp hu)).symm, Finset.mem_univ u⟩
    have hcard := Finset.card_le_card hsub
    rw [card_neighborFinset_eq_degree, hreg v, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ] at hcard
    omega
  have : NeZero n := ⟨by omega⟩
  have hn3 : 3 ≤ n := by omega
  obtain ⟨cycRaw, hcycRaw_adj, hcycRaw_edges⟩ := cycle_to_equiv hc
  obtain ⟨A, hA_nonempty, hA_ind_raw, hA_dom_raw⟩ :=
    exists_cyc_indep_chord_dom G hn cycRaw r hr hreg hcycRaw_adj
  -- Rotate `cycRaw` so that `cyc 0 ∈ A`.
  obtain ⟨a_start, ha_start⟩ := hA_nonempty
  let i₀ : Fin n := cycRaw.symm a_start
  let cyc : Fin n ≃ V :=
    { toFun := fun i => cycRaw (i + i₀)
      invFun := fun u => cycRaw.symm u - i₀
      left_inv := fun i => by simp
      right_inv := fun u => by simp }
  have hcyc_next_eq : ∀ u : V, cycNext cyc u = cycNext cycRaw u := by
    intro u
    simp only [cycNext, cyc, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
    congr 1; abel
  have hcyc_prev_eq : ∀ u : V, cycPrev cyc u = cycPrev cycRaw u := by
    intro u
    simp only [cycPrev, cyc, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
    congr 1; abel
  have hcyc_adj : ∀ i : Fin n, G.Adj (cyc i) (cyc (i + 1)) := by
    intro i
    change G.Adj (cycRaw (i + i₀)) (cycRaw (i + 1 + i₀))
    have hadd : i + 1 + i₀ = (i + i₀) + 1 := by abel
    rw [hadd]
    exact hcycRaw_adj (i + i₀)
  have hcyc_edges : c.edges.toFinset =
      Finset.univ.image (fun i : Fin n => s(cyc i, cyc (i + 1))) := by
    rw [hcycRaw_edges]
    ext e
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, rfl⟩
      refine ⟨j - i₀, ?_⟩
      change s(cycRaw (j - i₀ + i₀), cycRaw (j - i₀ + 1 + i₀)) = s(cycRaw j, cycRaw (j + 1))
      have h1 : j - i₀ + i₀ = j := sub_add_cancel j i₀
      have h2 : j - i₀ + 1 + i₀ = j + 1 := by abel
      rw [h1, h2]
    · rintro ⟨j, rfl⟩
      refine ⟨j + i₀, ?_⟩
      change s(cycRaw (j + i₀), cycRaw (j + i₀ + 1)) =
        s(cycRaw (j + i₀), cycRaw (j + 1 + i₀))
      have h2 : j + 1 + i₀ = j + i₀ + 1 := by abel
      rw [h2]
  have hcyc0_A : cyc ⟨0, by omega⟩ ∈ A := by
    change cycRaw (⟨0, by omega⟩ + i₀) ∈ A
    have h0 : (⟨0, by omega⟩ : Fin n) + i₀ = i₀ := zero_add i₀
    rw [h0]
    simpa [i₀] using ha_start
  have hA_ind : ∀ a ∈ A, cycNext cyc a ∉ A := by
    intro a ha; rw [hcyc_next_eq]; exact hA_ind_raw a ha
  have hA_dom : ∀ u : V, ∃ a ∈ A, a ∈ chordNeighbors G cyc u := by
    intro u
    obtain ⟨a, haA, hach⟩ := hA_dom_raw u
    refine ⟨a, haA, ?_⟩
    simpa [chordNeighbors, hcyc_next_eq, hcyc_prev_eq] using hach
  -- Define W = V \ A and WW = {i : Fin n | cyc i ∉ A ∧ cyc (i + 1) ∉ A}.
  let W : Finset V := Finset.univ \ A
  let WW : Finset (Fin n) := Finset.univ.filter (fun i => cyc i ∉ A ∧ cyc (i + 1) ∉ A)
  have hW_mem : ∀ u : V, u ∈ W ↔ u ∉ A := by intro u; simp [W]
  have hcard_AW : A.card + W.card = n := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
    simpa [W, n, add_comm] using h
  have hcard_WW : A.card + WW.card = W.card := by
    let S₁ := Finset.univ.filter (fun i : Fin n => cyc i ∈ A)
    let S₂ := Finset.univ.filter (fun i : Fin n => cyc (i + 1) ∈ A)
    have hS₁ : S₁.card = A.card := by
      refine Finset.card_bij (fun i _ => cyc i) ?_ ?_ ?_
      · intro i hi; exact (Finset.mem_filter.mp hi).2
      · intro i _ j _ h; exact cyc.injective h
      · intro a ha
        exact ⟨cyc.symm a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using ha⟩, by simp⟩
    have hS₂ : S₂.card = A.card := by
      refine Finset.card_bij (fun i _ => cyc (i + 1)) ?_ ?_ ?_
      · intro i hi; exact (Finset.mem_filter.mp hi).2
      · intro i _ j _ h
        have := cyc.injective h
        have := congrArg (fun x => x - 1) this
        simpa using this
      · intro a ha
        refine ⟨cyc.symm a - 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · simpa [sub_add_cancel] using ha
        · simp [sub_add_cancel]
    have hdisj₁₂ : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      have h1 : cyc i ∈ A := (Finset.mem_filter.mp hi1).2
      have h2 : cyc (i + 1) ∈ A := (Finset.mem_filter.mp hi2).2
      have hnext : cycNext cyc (cyc i) = cyc (i + 1) := by simp [cycNext]
      exact hA_ind (cyc i) h1 (hnext ▸ h2)
    have hdisj_WW : Disjoint (S₁ ∪ S₂) WW := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      rcases (Finset.mem_filter.mp hi2).2 with ⟨hn1, hn2⟩
      rcases Finset.mem_union.mp hi1 with h1 | h2
      · exact hn1 (Finset.mem_filter.mp h1).2
      · exact hn2 (Finset.mem_filter.mp h2).2
    have hunion : (S₁ ∪ S₂) ∪ WW = Finset.univ := by
      ext i
      simp only [Finset.mem_union, S₁, S₂, WW, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    have htot : S₁.card + S₂.card + WW.card = n := by
      rw [← Finset.card_union_of_disjoint hdisj₁₂, ← Finset.card_union_of_disjoint hdisj_WW,
        hunion, Finset.card_univ, Fintype.card_fin]
    omega
  let m := W.card
  have hm : 2 ≤ m := by
    have hAW : A.card ≤ W.card := by omega
    omega
  -- Choose one chord in A for each w ∈ W.
  choose chordVal hchordA hchordN using fun w : {u : V // u ∈ W} => hA_dom w.1
  let chord : {u : V // u ∈ W} → {a : V // a ∈ A} := fun w => ⟨chordVal w, hchordA w⟩
  -- Define balanced bipartite graph on α = A ⊕ WW and β = W.
  let α := {a : V // a ∈ A} ⊕ {i : Fin n // i ∈ WW}
  let β := {u : V // u ∈ W}
  have hα_card : Fintype.card α = m := by
    simp only [α, Fintype.card_sum, Fintype.card_coe]
    exact hcard_WW
  have hβ_card : Fintype.card β = m := by
    simp only [β, Fintype.card_coe]; rfl
  let adj : α → β → Prop := fun x w =>
    match x with
    | Sum.inl a => a.1 = cycPrev cyc w.1 ∨ a.1 = cycNext cyc w.1 ∨ a = chord w
    | Sum.inr e => w.1 = cyc e.1 ∨ w.1 = cyc (e.1 + 1)
  -- Explicit left/right/chord neighbors of every w : β.
  let leftElem : β → α := fun w =>
    if h : cycPrev cyc w.1 ∈ A then Sum.inl ⟨cycPrev cyc w.1, h⟩
    else Sum.inr ⟨cyc.symm w.1 - 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by simpa [cycPrev] using h,
      by simpa [sub_add_cancel] using (hW_mem w.1).mp w.2⟩⟩
  let rightElem : β → α := fun w =>
    if h : cycNext cyc w.1 ∈ A then Sum.inl ⟨cycNext cyc w.1, h⟩
    else Sum.inr ⟨cyc.symm w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by simpa using (hW_mem w.1).mp w.2,
      by simpa [cycNext] using h⟩⟩
  let chordElem : β → α := fun w => Sum.inl (chord w)
  have hadj_iff : ∀ (x : α) (w : β),
      adj x w ↔ x = leftElem w ∨ x = rightElem w ∨ x = chordElem w := by
    intro x w
    cases x with
    | inl a =>
      simp only [adj, chordElem]
      constructor
      · rintro (h1 | h2 | h3)
        · left
          have hmem : cycPrev cyc w.1 ∈ A := h1 ▸ a.2
          simp only [leftElem, hmem, ↓reduceDIte]
          exact congrArg Sum.inl (Subtype.ext h1)
        · right; left
          have hmem : cycNext cyc w.1 ∈ A := h2 ▸ a.2
          simp only [rightElem, hmem, ↓reduceDIte]
          exact congrArg Sum.inl (Subtype.ext h2)
        · right; right; exact congrArg Sum.inl h3
      · rintro (h1 | h2 | h3)
        · by_cases hmem : cycPrev cyc w.1 ∈ A
          · simp only [leftElem, hmem, ↓reduceDIte] at h1
            left; exact congrArg Subtype.val (Sum.inl.inj h1)
          · simp only [leftElem, hmem, ↓reduceDIte] at h1
            exact absurd h1 (by simp)
        · by_cases hmem : cycNext cyc w.1 ∈ A
          · simp only [rightElem, hmem, ↓reduceDIte] at h2
            right; left; exact congrArg Subtype.val (Sum.inl.inj h2)
          · simp only [rightElem, hmem, ↓reduceDIte] at h2
            exact absurd h2 (by simp)
        · right; right; exact Sum.inl.inj h3
    | inr e =>
      simp only [adj, chordElem]
      constructor
      · rintro (h1 | h2)
        · right; left
          have heq : e.1 = cyc.symm w.1 := by
            have := congrArg cyc.symm h1; simpa using this.symm
          have hnotA : cycNext cyc w.1 ∉ A := by
            have := (Finset.mem_filter.mp e.2).2.2
            simpa [cycNext, ← heq] using this
          simp only [rightElem, hnotA, ↓reduceDIte]
          exact congrArg Sum.inr (Subtype.ext heq)
        · left
          have heq : e.1 = cyc.symm w.1 - 1 := by
            have := congrArg cyc.symm h2
            simp only [Equiv.symm_apply_apply] at this
            have := congrArg (fun z => z - 1) this
            simpa using this.symm
          have hnotA : cycPrev cyc w.1 ∉ A := by
            have := (Finset.mem_filter.mp e.2).2.1
            simpa [cycPrev, ← heq] using this
          simp only [leftElem, hnotA, ↓reduceDIte]
          exact congrArg Sum.inr (Subtype.ext heq)
      · rintro (h1 | h2 | h3)
        · by_cases hmem : cycPrev cyc w.1 ∈ A
          · simp only [leftElem, hmem, ↓reduceDIte] at h1; exact absurd h1 (by simp)
          · simp only [leftElem, hmem, ↓reduceDIte] at h1
            have he := congrArg Subtype.val (Sum.inr.inj h1)
            right; rw [he, sub_add_cancel, cyc.apply_symm_apply]
        · by_cases hmem : cycNext cyc w.1 ∈ A
          · simp only [rightElem, hmem, ↓reduceDIte] at h2; exact absurd h2 (by simp)
          · simp only [rightElem, hmem, ↓reduceDIte] at h2
            have he := congrArg Subtype.val (Sum.inr.inj h2)
            left; rw [he, cyc.apply_symm_apply]
        · exact absurd h3 (by simp)
  have hodd_β : ∀ w : β, Odd (Finset.univ.filter (fun x : α => adj x w)).card := by
    intro w
    have hset : Finset.univ.filter (fun x : α => adj x w) =
        {leftElem w, rightElem w, chordElem w} := by
      ext x
      simp [hadj_iff]
    have hlr : leftElem w ≠ rightElem w := by
      unfold leftElem rightElem
      split_ifs with h1 h2 h3
      · intro h
        exact (cycNext_ne_cycPrev hn3 cyc w.1).symm (congrArg Subtype.val (Sum.inl.inj h))
      · simp
      · simp
      · intro h
        have he : cyc.symm w.1 - 1 = cyc.symm w.1 := congrArg Subtype.val (Sum.inr.inj h)
        have hprev : cycPrev cyc w.1 = w.1 := by
          unfold cycPrev; rw [he, cyc.apply_symm_apply]
        exact cycPrev_ne_self hn3 cyc w.1 hprev
    have hlc : leftElem w ≠ chordElem w := by
      unfold leftElem chordElem
      split_ifs with h1
      · intro h
        have he := congrArg Subtype.val (Sum.inl.inj h)
        have hch := hchordN w
        simp only [chordNeighbors, Finset.mem_erase] at hch
        exact hch.1 he.symm
      · simp
    have hrc : rightElem w ≠ chordElem w := by
      unfold rightElem chordElem
      split_ifs with h1
      · intro h
        have he := congrArg Subtype.val (Sum.inl.inj h)
        have hch := hchordN w
        simp only [chordNeighbors, Finset.mem_erase] at hch
        exact hch.2.1 he.symm
      · simp
    rw [hset,
      Finset.card_insert_of_notMem (by simp [hlr, hlc]),
      Finset.card_insert_of_notMem (by simp [hrc]),
      Finset.card_singleton]
    exact ⟨1, rfl⟩
  -- Lift the original Hamiltonian cycle `c` to `p₀ : BipHamPath adj m hm x₀ y₀`.
  let Widx : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => cyc i ∈ W)
  have hWidx_card : Widx.card = m := by
    refine Finset.card_bij (fun i _ => cyc i) ?_ ?_ ?_
    · intro i hi; exact (Finset.mem_filter.mp hi).2
    · intro i _ j _ h; exact cyc.injective h
    · intro u hu
      exact ⟨cyc.symm u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hu⟩, by simp⟩
  let ordW : Fin m ≃o Widx := Widx.orderIsoOfFin hWidx_card
  let jIdx : Fin m → Fin n := fun t => (ordW t).1
  have hj_memW : ∀ t : Fin m, cyc (jIdx t) ∈ W := fun t => (Finset.mem_filter.mp (ordW t).2).2
  have hj_strict : StrictMono jIdx := fun a b hab => ordW.strictMono hab
  have hcyc1_W : cyc ⟨1, by omega⟩ ∈ W := by
    rw [hW_mem]
    have h1 : cyc ⟨1, by omega⟩ = cycNext cyc (cyc ⟨0, by omega⟩) := by
      simp only [cycNext, Equiv.symm_apply_apply]
      congr 1; apply Fin.ext
      change 1 = (0 + 1 % n) % n
      have h1lt : 1 < n := by omega
      rw [Nat.mod_eq_of_lt h1lt, zero_add, Nat.mod_eq_of_lt h1lt]
    rw [h1]
    exact hA_ind _ hcyc0_A
  have hcycn1_W : cyc ⟨n - 1, by omega⟩ ∈ W := by
    rw [hW_mem]
    intro hmem
    have hnext : cycNext cyc (cyc ⟨n - 1, by omega⟩) = cyc ⟨0, by omega⟩ := by
      simp only [cycNext, Equiv.symm_apply_apply]
      congr 1; apply Fin.ext
      have h1val : (1 : Fin n).val = 1 := by
        change 1 % n = 1; exact Nat.mod_eq_of_lt (by omega)
      rw [Fin.val_add, h1val]
      dsimp only
      have : n - 1 + 1 = n := by omega
      rw [this, Nat.mod_self]
    exact hA_ind _ hmem (hnext ▸ hcyc0_A)
  have hj0 : jIdx ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
    have h1_in : (⟨1, by omega⟩ : Fin n) ∈ Widx :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcyc1_W⟩
    have hle : jIdx ⟨0, by omega⟩ ≤ ⟨1, by omega⟩ := by
      have h0le : (⟨0, by omega⟩ : Fin m) ≤ ordW.symm ⟨⟨1, by omega⟩, h1_in⟩ :=
        Nat.zero_le _
      have hmon : ordW ⟨0, by omega⟩ ≤ ⟨⟨1, by omega⟩, h1_in⟩ := by
        simpa using ordW.monotone h0le
      exact hmon
    have hne0 : jIdx ⟨0, by omega⟩ ≠ ⟨0, by omega⟩ := by
      intro h
      exact (hW_mem _).mp (hj_memW ⟨0, by omega⟩) (h ▸ hcyc0_A)
    apply Fin.ext
    have hle' : (jIdx ⟨0, by omega⟩).val ≤ 1 := hle
    have hne0' : (jIdx ⟨0, by omega⟩).val ≠ 0 := fun h => hne0 (Fin.ext h)
    dsimp only; omega
  have hjlast : jIdx ⟨m - 1, by omega⟩ = ⟨n - 1, by omega⟩ := by
    have hn1_in : (⟨n - 1, by omega⟩ : Fin n) ∈ Widx :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcycn1_W⟩
    have hge : (⟨n - 1, by omega⟩ : Fin n) ≤ jIdx ⟨m - 1, by omega⟩ := by
      have hle : ordW.symm ⟨⟨n - 1, by omega⟩, hn1_in⟩ ≤ ⟨m - 1, by omega⟩ := by
        change (ordW.symm _).val ≤ m - 1
        have := (ordW.symm ⟨⟨n - 1, by omega⟩, hn1_in⟩).isLt
        omega
      have hmon : (⟨⟨n - 1, by omega⟩, hn1_in⟩ : Widx) ≤ ordW ⟨m - 1, by omega⟩ := by
        simpa using ordW.monotone hle
      exact hmon
    apply Fin.ext
    have hge' : n - 1 ≤ (jIdx ⟨m - 1, by omega⟩).val := hge
    have hlt' := (jIdx ⟨m - 1, by omega⟩).isLt
    dsimp only; omega
  let fb₀ : Fin m → β := fun t => ⟨cyc (jIdx t), hj_memW t⟩
  let fa₀ : Fin m → α := fun t => leftElem (fb₀ t)
  have hleft_inj : Function.Injective leftElem := by
    intro w₁ w₂ h
    dsimp only [leftElem] at h
    by_cases h1 : cycPrev cyc w₁.1 ∈ A <;> by_cases h2 : cycPrev cyc w₂.1 ∈ A <;>
      simp only [h1, h2, ↓reduceDIte] at h
    · have he := congrArg Subtype.val (Sum.inl.inj h)
      have := congrArg (cycNext cyc) he
      rw [cycNext_cycPrev, cycNext_cycPrev] at this
      exact Subtype.ext this
    · exact absurd h (by simp)
    · exact absurd h (by simp)
    · have he : cyc.symm w₁.1 - 1 = cyc.symm w₂.1 - 1 := congrArg Subtype.val (Sum.inr.inj h)
      have hsym : cyc.symm w₁.1 = cyc.symm w₂.1 := by
        have := congrArg (fun z => z + 1) he
        simpa [sub_add_cancel] using this
      exact Subtype.ext (cyc.symm.injective hsym)
  have hfb₀_inj : Function.Injective fb₀ := by
    intro t₁ t₂ h
    exact hj_strict.injective (cyc.injective (congrArg Subtype.val h))
  have hfa₀_inj : Function.Injective fa₀ := hleft_inj.comp hfb₀_inj
  let x₀ : α := Sum.inl ⟨cyc ⟨0, by omega⟩, hcyc0_A⟩
  let y₀ : β := ⟨cyc ⟨1, by omega⟩, hcyc1_W⟩
  have hfa₀_0 : fa₀ ⟨0, by omega⟩ = x₀ := by
    have hprev1 : cycPrev cyc (fb₀ ⟨0, by omega⟩).1 = cyc ⟨0, by omega⟩ := by
      simp only [fb₀, hj0, cycPrev, Equiv.symm_apply_apply]
      congr 1
      have h1eq : (⟨1, by omega⟩ : Fin n) = (1 : Fin n) := by
        apply Fin.ext; change 1 = 1 % n; exact (Nat.mod_eq_of_lt (by omega)).symm
      rw [h1eq, sub_self]; rfl
    change leftElem (fb₀ ⟨0, by omega⟩) = Sum.inl ⟨cyc ⟨0, by omega⟩, hcyc0_A⟩
    have hmem : cycPrev cyc (fb₀ ⟨0, by omega⟩).1 ∈ A := hprev1 ▸ hcyc0_A
    simp only [leftElem, hmem, ↓reduceDIte]
    exact congrArg Sum.inl (Subtype.ext hprev1)
  have hfb₀_0 : fb₀ ⟨0, by omega⟩ = y₀ := by
    exact Subtype.ext (by simp [fb₀, y₀, hj0])
  have hstep₀ : ∀ t : Fin m, adj (fa₀ t) (fb₀ t) :=
    fun t => (hadj_iff _ _).mpr (Or.inl rfl)
  have hgap : ∀ (t : ℕ) (ht : t + 1 < m),
      (jIdx ⟨t + 1, ht⟩).val = (jIdx ⟨t, by omega⟩).val + 1 ∨
      (jIdx ⟨t + 1, ht⟩).val = (jIdx ⟨t, by omega⟩).val + 2 := by
    intro t ht
    have hlt : (jIdx ⟨t, by omega⟩).val < (jIdx ⟨t + 1, ht⟩).val :=
      hj_strict (show (⟨t, by omega⟩ : Fin m) < ⟨t + 1, ht⟩ from Nat.lt_succ_self t)
    by_contra hnot
    push Not at hnot
    have hge3 : (jIdx ⟨t, by omega⟩).val + 3 ≤ (jIdx ⟨t + 1, ht⟩).val := by omega
    have hlt_n := (jIdx ⟨t + 1, ht⟩).isLt
    let k₁ : Fin n := ⟨(jIdx ⟨t, by omega⟩).val + 1, by omega⟩
    let k₂ : Fin n := ⟨(jIdx ⟨t, by omega⟩).val + 2, by omega⟩
    have hnotW : ∀ k : Fin n, jIdx ⟨t, by omega⟩ < k → k < jIdx ⟨t + 1, ht⟩ → cyc k ∉ W := by
      intro k hk1 hk2 hkW
      have hk_in : k ∈ Widx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkW⟩
      let s := ordW.symm ⟨k, hk_in⟩
      have hs1 : (⟨t, by omega⟩ : Fin m) < s := by
        have hord : ordW ⟨t, by omega⟩ < ordW s := by
          rw [ordW.apply_symm_apply]
          exact Subtype.mk_lt_mk.mpr hk1
        exact ordW.lt_iff_lt.mp hord
      have hs2 : s < ⟨t + 1, ht⟩ := by
        have hord : ordW s < ordW ⟨t + 1, ht⟩ := by
          rw [ordW.apply_symm_apply]
          exact Subtype.mk_lt_mk.mpr hk2
        exact ordW.lt_iff_lt.mp hord
      have : t < s.val := hs1
      have : s.val < t + 1 := hs2
      omega
    have hk1_A : cyc k₁ ∈ A := by
      by_contra h
      exact hnotW k₁ (show (jIdx ⟨t, by omega⟩).val < k₁.val by dsimp [k₁]; omega)
        (show k₁.val < (jIdx ⟨t + 1, ht⟩).val by dsimp [k₁]; omega) ((hW_mem _).mpr h)
    have hk2_A : cyc k₂ ∈ A := by
      by_contra h
      exact hnotW k₂ (show (jIdx ⟨t, by omega⟩).val < k₂.val by dsimp [k₂]; omega)
        (show k₂.val < (jIdx ⟨t + 1, ht⟩).val by dsimp [k₂]; omega) ((hW_mem _).mpr h)
    have hnext_k1 : cycNext cyc (cyc k₁) = cyc k₂ := by
      simp only [cycNext, Equiv.symm_apply_apply]
      congr 1; apply Fin.ext
      have h1val : (1 : Fin n).val = 1 := by
        change 1 % n = 1; exact Nat.mod_eq_of_lt (by omega)
      rw [Fin.val_add, h1val, Nat.mod_eq_of_lt (by dsimp [k₁]; omega)]
    exact hA_ind (cyc k₁) hk1_A (hnext_k1 ▸ hk2_A)
  have hnext₀ : ∀ (t : ℕ) (ht : t + 1 < m), adj (fa₀ ⟨t + 1, ht⟩) (fb₀ ⟨t, by omega⟩) := by
    intro t ht
    have hlt_n := (jIdx ⟨t + 1, ht⟩).isLt
    rcases hgap t ht with h1 | h2
    · have hfin : jIdx ⟨t + 1, ht⟩ - 1 = jIdx ⟨t, by omega⟩ := by
        have h1val : (1 : Fin n).val = 1 := by
          change 1 % n = 1; exact Nat.mod_eq_of_lt (by omega)
        have hadd : jIdx ⟨t, by omega⟩ + 1 = jIdx ⟨t + 1, ht⟩ := by
          apply Fin.ext
          rw [Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega), h1]
        rw [← hadd, add_sub_cancel_right]
      have hprev : cycPrev cyc (fb₀ ⟨t + 1, ht⟩).1 = (fb₀ ⟨t, by omega⟩).1 := by
        simp [fb₀, cycPrev, hfin]
      have hnotA : cycPrev cyc (fb₀ ⟨t + 1, ht⟩).1 ∉ A := by
        rw [hprev]; exact (hW_mem _).mp (fb₀ ⟨t, by omega⟩).2
      change adj (leftElem (fb₀ ⟨t + 1, ht⟩)) (fb₀ ⟨t, by omega⟩)
      simp only [leftElem, hnotA, ↓reduceDIte, adj]
      left
      simp [fb₀, hfin]
    · have h1val : (1 : Fin n).val = 1 := by
        change 1 % n = 1; exact Nat.mod_eq_of_lt (by omega)
      have hmid_val : (jIdx ⟨t, by omega⟩ + 1).val = (jIdx ⟨t, by omega⟩).val + 1 := by
        rw [Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega)]
      have hmid_eq : jIdx ⟨t + 1, ht⟩ - 1 = jIdx ⟨t, by omega⟩ + 1 := by
        have hadd : jIdx ⟨t, by omega⟩ + 1 + 1 = jIdx ⟨t + 1, ht⟩ := by
          apply Fin.ext
          rw [Fin.val_add, hmid_val, h1val, Nat.mod_eq_of_lt (by omega), h2]
        rw [← hadd, add_sub_cancel_right]
      have hmid_lt1 : jIdx ⟨t, by omega⟩ < jIdx ⟨t, by omega⟩ + 1 := by
        show (jIdx ⟨t, by omega⟩).val < (jIdx ⟨t, by omega⟩ + 1).val
        rw [hmid_val]; omega
      have hmid_lt2 : jIdx ⟨t, by omega⟩ + 1 < jIdx ⟨t + 1, ht⟩ := by
        show (jIdx ⟨t, by omega⟩ + 1).val < (jIdx ⟨t + 1, ht⟩).val
        rw [hmid_val]; omega
      have hmid_A : cyc (jIdx ⟨t, by omega⟩ + 1) ∈ A := by
        by_contra h
        have hk_in : jIdx ⟨t, by omega⟩ + 1 ∈ Widx :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hW_mem _).mpr h⟩
        let s := ordW.symm ⟨jIdx ⟨t, by omega⟩ + 1, hk_in⟩
        have hs1 : (⟨t, by omega⟩ : Fin m) < s := by
          have hord : ordW ⟨t, by omega⟩ < ordW s := by
            rw [ordW.apply_symm_apply]
            exact Subtype.mk_lt_mk.mpr hmid_lt1
          exact ordW.lt_iff_lt.mp hord
        have hs2 : s < ⟨t + 1, ht⟩ := by
          have hord : ordW s < ordW ⟨t + 1, ht⟩ := by
            rw [ordW.apply_symm_apply]
            exact Subtype.mk_lt_mk.mpr hmid_lt2
          exact ordW.lt_iff_lt.mp hord
        have : t < s.val := hs1
        have : s.val < t + 1 := hs2
        omega
      have hprev : cycPrev cyc (fb₀ ⟨t + 1, ht⟩).1 = cycNext cyc (fb₀ ⟨t, by omega⟩).1 := by
        simp [fb₀, cycPrev, cycNext, hmid_eq]
      have hmemA : cycPrev cyc (fb₀ ⟨t + 1, ht⟩).1 ∈ A := by
        rw [hprev]; simpa [fb₀, cycNext] using hmid_A
      change adj (leftElem (fb₀ ⟨t + 1, ht⟩)) (fb₀ ⟨t, by omega⟩)
      simp only [leftElem, hmemA, ↓reduceDIte, adj]
      right; left; exact hprev
  let p₀ : BipHamPath adj m hm x₀ y₀ :=
    ⟨fa₀, fb₀, hfa₀_inj, hfb₀_inj, hfa₀_0, hfb₀_0, hstep₀, hnext₀⟩
  have hclose₀ : adj x₀ (p₀.fb ⟨m - 1, by omega⟩) := by
    simp only [p₀, x₀, adj, fb₀, hjlast]
    right; left
    simp only [cycNext, Equiv.symm_apply_apply]
    congr 1; apply Fin.ext
    have h1val : (1 : Fin n).val = 1 := by
      change 1 % n = 1; exact Nat.mod_eq_of_lt (by omega)
    rw [Fin.val_add, h1val]
    dsimp only
    have : n - 1 + 1 = n := by omega
    rw [this, Nat.mod_self]
  -- Apply Part 3 (bipartite Thomason lollipop) to obtain a second closing cycle p₁.
  obtain ⟨p₁, hclose₁, hbip_ne⟩ :=
    exists_second_bip_ham_cycle adj m hm hα_card hβ_card hodd_β x₀ y₀ p₀ hclose₀
  -- Any two closing BipHamPaths agree on all WW-edges (since every e ∈ WW has degree 2 in B).
  have hWW_same : ∀ (p : BipHamPath adj m hm x₀ y₀),
      adj x₀ (p.fb ⟨m - 1, by omega⟩) →
      ∀ (e : {i : Fin n // i ∈ WW}) (w : β),
        (Sum.inr e, w) ∈ bipEdges p ↔ adj (Sum.inr e) w := by
    intro p hcl e w
    constructor
    · intro hmem
      rcases Finset.mem_union.mp hmem with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨i, _, hi⟩
        rcases Prod.mk.inj hi with ⟨ha, hb⟩
        rw [← ha, ← hb]; exact p.hstep i
      · rcases Finset.mem_image.mp h2 with ⟨i, _, hi⟩
        rcases Prod.mk.inj hi with ⟨ha, hb⟩
        rw [← ha, ← hb]
        by_cases hlt : i.val + 1 < m
        · have heq : (⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨i.val + 1, hlt⟩ :=
            Fin.ext (Nat.mod_eq_of_lt hlt)
          rw [heq]; exact p.hnext i.val hlt
        · have him : i.val = m - 1 := by omega
          have heq1 : (⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨0, by omega⟩ := by
            apply Fin.ext; dsimp only; rw [show i.val + 1 = m by omega, Nat.mod_self]
          have heq2 : i = ⟨m - 1, by omega⟩ := Fin.ext him
          rw [heq1, p.hfa0, heq2]; exact hcl
    · intro hadj
      have hbij_fa : Function.Bijective p.fa :=
        (Fintype.bijective_iff_injective_and_card p.fa).mpr
          ⟨p.hfa_inj, by rw [Fintype.card_fin, hα_card]⟩
      obtain ⟨j, hj⟩ := hbij_fa.2 (Sum.inr e)
      let jprev : Fin m := ⟨(j.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩
      have hjprev_next : (jprev.val + 1) % m = j.val := by
        dsimp [jprev]
        by_cases hj0 : j.val = 0
        · have hm1 : m - 1 < m := by omega
          rw [hj0, zero_add, Nat.mod_eq_of_lt hm1, show m - 1 + 1 = m by omega, Nat.mod_self]
        · have h1 : (j.val + m - 1) % m = j.val - 1 := by
            have : j.val + m - 1 = (j.val - 1) + m := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h1, show j.val - 1 + 1 = j.val by omega, Nat.mod_eq_of_lt j.isLt]
      have hne_idx : jprev ≠ j := by
        intro heq
        have h1 : (jprev.val + 1) % m = j.val := hjprev_next
        rw [heq] at h1
        by_cases hlt : j.val + 1 < m
        · rw [Nat.mod_eq_of_lt hlt] at h1; omega
        · rw [show j.val + 1 = m by omega, Nat.mod_self] at h1; omega
      have hne_w : p.fb jprev ≠ p.fb j := fun h => hne_idx (p.hfb_inj h)
      have hadj1 : adj (Sum.inr e) (p.fb j) := hj ▸ p.hstep j
      have hadj2 : adj (Sum.inr e) (p.fb jprev) := by
        by_cases hj0 : j.val = 0
        · have hjprev_eq : jprev = ⟨m - 1, by omega⟩ := by
            apply Fin.ext; dsimp [jprev]
            rw [hj0, zero_add, Nat.mod_eq_of_lt (by omega)]
          have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
          rw [hjprev_eq, ← hj, hj_eq, p.hfa0]; exact hcl
        · have hjprev_val : jprev.val = j.val - 1 := by
            dsimp [jprev]
            have : j.val + m - 1 = (j.val - 1) + m := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hjlt : jprev.val + 1 < m := by omega
          have hj_eq : (⟨jprev.val + 1, hjlt⟩ : Fin m) = j := Fin.ext (by dsimp only; omega)
          have hprev_eq : (⟨jprev.val, by omega⟩ : Fin m) = jprev := Fin.ext rfl
          have := p.hnext jprev.val hjlt
          rw [hj_eq, hj, hprev_eq] at this
          exact this
      -- Since e has only 2 neighbors {cyc e.1, cyc (e.1 + 1)}, w must be p.fb j or p.fb jprev.
      have hcases : w = p.fb j ∨ w = p.fb jprev := by
        simp only [adj] at hadj hadj1 hadj2
        rcases hadj with hw1 | hw2 <;> rcases hadj1 with h1a | h1b <;> rcases hadj2 with h2a | h2b
        · exact Or.inl (Subtype.ext (hw1.trans h1a.symm))
        · exact Or.inl (Subtype.ext (hw1.trans h1a.symm))
        · exact Or.inr (Subtype.ext (hw1.trans h2a.symm))
        · exfalso; exact hne_w (Subtype.ext (h2b.trans h1b.symm))
        · exfalso; exact hne_w (Subtype.ext (h2a.trans h1a.symm))
        · exact Or.inr (Subtype.ext (hw2.trans h2b.symm))
        · exact Or.inl (Subtype.ext (hw2.trans h1b.symm))
        · exact Or.inl (Subtype.ext (hw2.trans h1b.symm))
      rcases hcases with rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, by rw [hj]⟩)
      · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨jprev, Finset.mem_univ _, ?_⟩)
        congr 1
        rw [← hj]; congr 1; exact Fin.ext hjprev_next
  -- Helper: every `adj (Sum.inl a) w` is an edge of `G`, and `adj` at `p₁.fa ((i+1)%m)` bridges `p₁.fb i` to `p₁.fb ((i+1)%m)`.
  have hadj_A_G : ∀ (a : {u : V // u ∈ A}) (w : β), adj (Sum.inl a) w → G.Adj a.1 w.1 := by
    intro a w h
    rcases h with h1 | h2 | h3
    · rw [h1]
      have := hcyc_adj (cyc.symm w.1 - 1)
      have hsub : cyc.symm w.1 - 1 + 1 = cyc.symm w.1 := sub_add_cancel _ _
      rw [hsub, cyc.apply_symm_apply] at this
      exact this
    · rw [h2]
      have := hcyc_adj (cyc.symm w.1)
      rw [cyc.apply_symm_apply] at this
      exact G.adj_symm this
    · rw [h3]
      have hch := hchordN w
      simp only [chordNeighbors, Finset.mem_erase, mem_neighborFinset] at hch
      exact G.adj_symm hch.2.2
  obtain ⟨w₀, c', hc'_hamCyc, hc'_AW⟩ :=
    unsubdivide_bip_ham_cycle G hn3 rfl cyc hcyc_adj A W hW_mem WW m hm hα_card hβ_card
      adj hadj_A_G (fun _ _ => Iff.rfl) x₀ y₀ p₁ hclose₁
  have hc_AW : ∀ (a : {u : V // u ∈ A}) (w : β),
      s(a.1, w.1) ∈ c.edges.toFinset ↔ (Sum.inl a, w) ∈ bipEdges p₀ := by
    intro a w
    rw [hcyc_edges, Finset.mem_image]
    constructor
    · rintro ⟨i, _, hi⟩
      rcases Sym2.eq_iff.mp hi with ⟨ha1, hw1⟩ | ⟨ha1, hw1⟩
      · -- a.1 = cyc i, w.1 = cyc (i + 1) => a.1 = cycPrev cyc w.1
        have hprev : cycPrev cyc w.1 = a.1 := by
          rw [← hw1, ← ha1]; simp [cycPrev]
        have hbij_fb₀ : Function.Bijective p₀.fb :=
          (Fintype.bijective_iff_injective_and_card p₀.fb).mpr
            ⟨p₀.hfb_inj, by rw [Fintype.card_fin, hβ_card]⟩
        obtain ⟨t, ht⟩ := hbij_fb₀.2 w
        refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, ?_⟩)
        refine Prod.ext ?_ ht
        change leftElem (p₀.fb t) = Sum.inl a
        rw [ht]
        have hmem : cycPrev cyc w.1 ∈ A := hprev ▸ a.2
        simp only [leftElem, hmem, ↓reduceDIte]
        exact congrArg Sum.inl (Subtype.ext hprev)
      · -- w.1 = cyc i, a.1 = cyc (i + 1)
        have hbij_fb₀ : Function.Bijective p₀.fb :=
          (Fintype.bijective_iff_injective_and_card p₀.fb).mpr
            ⟨p₀.hfb_inj, by rw [Fintype.card_fin, hβ_card]⟩
        obtain ⟨t, ht⟩ := hbij_fb₀.2 w
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, ?_⟩)
        refine Prod.ext ?_ ht
        have hj_eq : jIdx t = i :=
          cyc.injective ((congrArg Subtype.val ht).trans ha1.symm)
        by_cases htm : t.val + 1 < m
        · have heq : (⟨(t.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨t.val + 1, htm⟩ :=
            Fin.ext (Nat.mod_eq_of_lt htm)
          rw [heq]
          -- Show jIdx (t + 1) = jIdx t + 2 (cannot be + 1 since cyc (i + 1) = a.1 ∈ A).
          have hi1_lt : i.val + 1 < n := by
            by_contra h
            have hie : i.val = n - 1 := by omega
            have hi_eq : i = ⟨n - 1, by omega⟩ := Fin.ext hie
            have htj : t = ⟨m - 1, by omega⟩ :=
              hj_strict.injective (hj_eq.trans (hi_eq.trans hjlast.symm))
            rw [htj] at htm; dsimp only at htm; omega
          have hteq : (⟨t.val, by omega⟩ : Fin m) = t := Fin.ext rfl
          rcases hgap t htm with hg1 | hg2
          · exfalso
            rw [hteq] at hg1
            have h1val : (1 : Fin n).val = 1 := by
              change 1 % n = 1; exact Nat.mod_eq_of_lt (by omega)
            have hnext_eq : jIdx ⟨t + 1, htm⟩ = i + 1 := by
              apply Fin.ext
              rw [hg1, hj_eq, Fin.val_add, h1val, Nat.mod_eq_of_lt hi1_lt]
            exact (hW_mem _).mp (hj_memW ⟨t + 1, htm⟩) (hnext_eq ▸ hw1.symm ▸ a.2)
          · rw [hteq] at hg2
            have h1val : (1 : Fin n).val = 1 := by
              change 1 % n = 1; exact Nat.mod_eq_of_lt (by omega)
            have hprev_eq : cycPrev cyc (fb₀ ⟨t + 1, htm⟩).1 = a.1 := by
              rw [← hw1]; simp only [fb₀, cycPrev, Equiv.symm_apply_apply]
              congr 1; apply Fin.ext
              have hadd : (i + 1) + 1 = jIdx ⟨t + 1, htm⟩ := by
                apply Fin.ext
                have hlt_n := (jIdx ⟨t + 1, htm⟩).isLt
                have hi1_val : (i + 1).val = i.val + 1 := by
                  rw [Fin.val_add, h1val, Nat.mod_eq_of_lt hi1_lt]
                have hi2_lt : i.val + 1 + 1 < n := by rw [← hj_eq]; omega
                rw [Fin.val_add, hi1_val, h1val, Nat.mod_eq_of_lt hi2_lt, ← hj_eq, hg2]
              rw [← hadd, add_sub_cancel_right]
            change leftElem (fb₀ ⟨t + 1, htm⟩) = Sum.inl a
            have hmem : cycPrev cyc (fb₀ ⟨t + 1, htm⟩).1 ∈ A := hprev_eq ▸ a.2
            simp only [leftElem, hmem, ↓reduceDIte]
            exact congrArg Sum.inl (Subtype.ext hprev_eq)
        · have htm_eq : t = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp only; have := t.isLt; omega)
          have heq0 : (⟨(t.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨0, by omega⟩ := by
            apply Fin.ext; dsimp only; rw [htm_eq]; dsimp only
            rw [show m - 1 + 1 = m by omega, Nat.mod_self]
          rw [heq0, p₀.hfa0]
          have hi_last : i = ⟨n - 1, by omega⟩ :=
            hj_eq.symm.trans ((congrArg jIdx htm_eq).trans hjlast)
          have hi1 : i + 1 = ⟨0, by omega⟩ := by
            apply Fin.ext
            have h1val : (1 : Fin n).val = 1 := by
              change 1 % n = 1; exact Nat.mod_eq_of_lt (by omega)
            rw [Fin.val_add, h1val, hi_last]; dsimp only
            rw [show n - 1 + 1 = n by omega, Nat.mod_self]
          exact congrArg Sum.inl (Subtype.ext (by rw [← hw1, hi1]))
    · intro hmem
      rcases Finset.mem_union.mp hmem with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨t, _, ht⟩
        rcases Prod.mk.inj ht with ⟨hfa, hfb⟩
        change leftElem (p₀.fb t) = Sum.inl a at hfa
        rw [hfb] at hfa
        by_cases hmemA : cycPrev cyc w.1 ∈ A
        · simp only [leftElem, hmemA, ↓reduceDIte] at hfa
          have ha_eq : cycPrev cyc w.1 = a.1 := congrArg Subtype.val (Sum.inl.inj hfa)
          refine ⟨cyc.symm w.1 - 1, Finset.mem_univ _, ?_⟩
          have h1 : cyc (cyc.symm w.1 - 1) = a.1 := ha_eq
          have h2 : cyc (cyc.symm w.1 - 1 + 1) = w.1 := by rw [sub_add_cancel, cyc.apply_symm_apply]
          rw [h1, h2]
        · simp only [leftElem, hmemA, ↓reduceDIte] at hfa
          exact absurd hfa (by simp)
      · rcases Finset.mem_image.mp h2 with ⟨t, _, ht⟩
        rcases Prod.mk.inj ht with ⟨hfa, hfb⟩
        have hadj_next : adj (Sum.inl a) w := by
          rw [← hfa, ← hfb]
          by_cases htm : t.val + 1 < m
          · have heq : (⟨(t.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨t.val + 1, htm⟩ :=
              Fin.ext (Nat.mod_eq_of_lt htm)
            rw [heq]; exact p₀.hnext t.val htm
          · have htm_eq : t = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp only; have := t.isLt; omega)
            have heq0 : (⟨(t.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨0, by omega⟩ := by
              apply Fin.ext; dsimp only; rw [htm_eq]; dsimp only
              rw [show m - 1 + 1 = m by omega, Nat.mod_self]
            rw [heq0, p₀.hfa0, htm_eq]; exact hclose₀
        -- Show `a ≠ chord w`, so `a.1 = cycPrev w.1` or `a.1 = cycNext w.1`.
        have ha_ne_chord : Sum.inl a ≠ chordElem w := by
          by_cases htm : t.val + 1 < m
          · have heq : (⟨(t.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨t.val + 1, htm⟩ :=
              Fin.ext (Nat.mod_eq_of_lt htm)
            rw [heq] at hfa
            -- `p₀.fa (t+1) = leftElem (fb₀ (t+1))`, which is adjacent to `fb₀ t` via `cycNext` or `WW`.
            have h1val : (1 : Fin n).val = 1 := by
              change 1 % n = 1; exact Nat.mod_eq_of_lt (by omega)
            have hteq : (⟨t.val, by omega⟩ : Fin m) = t := Fin.ext rfl
            rcases hgap t htm with hg1 | hg2
            · exfalso
              rw [hteq] at hg1
              have hfin : jIdx ⟨t + 1, htm⟩ - 1 = jIdx t := by
                have hadd : jIdx t + 1 = jIdx ⟨t + 1, htm⟩ := by
                  apply Fin.ext
                  rw [Fin.val_add, h1val, Nat.mod_eq_of_lt (by
                    have := (jIdx ⟨t + 1, htm⟩).isLt; omega), hg1]
                rw [← hadd, add_sub_cancel_right]
              have hnotA : cycPrev cyc (fb₀ ⟨t + 1, htm⟩).1 ∉ A := by
                have : cycPrev cyc (fb₀ ⟨t + 1, htm⟩).1 = (fb₀ t).1 := by
                  simp [fb₀, cycPrev, hfin]
                rw [this]; exact (hW_mem _).mp (fb₀ t).2
              change leftElem (fb₀ ⟨t + 1, htm⟩) = Sum.inl a at hfa
              simp only [leftElem, hnotA, ↓reduceDIte] at hfa
              exact absurd hfa (by simp)
            · rw [hteq] at hg2
              have hmid : jIdx ⟨t + 1, htm⟩ - 1 = jIdx t + 1 := by
                have hlt_n := (jIdx ⟨t + 1, htm⟩).isLt
                have hjt1_val : (jIdx t + 1).val = (jIdx t).val + 1 := by
                  rw [Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega)]
                have hadd : jIdx t + 1 + 1 = jIdx ⟨t + 1, htm⟩ := by
                  apply Fin.ext
                  rw [Fin.val_add, hjt1_val, h1val, Nat.mod_eq_of_lt (by omega), hg2]
                rw [← hadd, add_sub_cancel_right]
              have hprev_eq : cycPrev cyc (fb₀ ⟨t + 1, htm⟩).1 = cycNext cyc w.1 := by
                have hw_eq : w.1 = (fb₀ t).1 := (congrArg Subtype.val hfb).symm
                rw [hw_eq]; simp [fb₀, cycPrev, cycNext, hmid]
              change leftElem (fb₀ ⟨t + 1, htm⟩) = Sum.inl a at hfa
              by_cases hmemA : cycPrev cyc (fb₀ ⟨t + 1, htm⟩).1 ∈ A
              · simp only [leftElem, hmemA, ↓reduceDIte] at hfa
                have ha_eq : a.1 = cycNext cyc w.1 :=
                  (congrArg Subtype.val (Sum.inl.inj hfa)).symm.trans hprev_eq
                intro hch
                have := congrArg Subtype.val (Sum.inl.inj hch)
                have hcn := hchordN w
                simp only [chordNeighbors, Finset.mem_erase] at hcn
                exact hcn.2.1 (this.symm.trans ha_eq)
              · simp only [leftElem, hmemA, ↓reduceDIte] at hfa
                exact absurd hfa (by simp)
          · have htm_eq : t = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp only; have := t.isLt; omega)
            have heq0 : (⟨(t.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨0, by omega⟩ := by
              apply Fin.ext; dsimp only; rw [htm_eq]; dsimp only
              rw [show m - 1 + 1 = m by omega, Nat.mod_self]
            rw [heq0, p₀.hfa0] at hfa
            have ha_eq : a.1 = cycNext cyc w.1 := by
              have ha0 : a.1 = cyc ⟨0, by omega⟩ :=
                (congrArg Subtype.val (Sum.inl.inj hfa)).symm
              have hw1 : w.1 = cyc ⟨n - 1, by omega⟩ := by
                have h1 : w.1 = (fb₀ t).1 := (congrArg Subtype.val hfb).symm
                have h2 : fb₀ t = fb₀ ⟨m - 1, by omega⟩ := congrArg fb₀ htm_eq
                rw [h1, h2]; simp [fb₀, hjlast]
              rw [ha0, hw1]; simp only [cycNext, Equiv.symm_apply_apply]
              congr 1; apply Fin.ext
              have h1val : (1 : Fin n).val = 1 := by
                change 1 % n = 1; exact Nat.mod_eq_of_lt (by omega)
              rw [Fin.val_add, h1val]; dsimp only
              rw [show n - 1 + 1 = n by omega, Nat.mod_self]
            intro hch
            have := congrArg Subtype.val (Sum.inl.inj hch)
            have hcn := hchordN w
            simp only [chordNeighbors, Finset.mem_erase] at hcn
            exact hcn.2.1 (this.symm.trans ha_eq)
        rcases hadj_next with h1 | h2 | h3
        · refine ⟨cyc.symm w.1 - 1, Finset.mem_univ _, ?_⟩
          have h1' : cyc (cyc.symm w.1 - 1) = a.1 := h1.symm
          have h2' : cyc (cyc.symm w.1 - 1 + 1) = w.1 := by
            rw [sub_add_cancel, cyc.apply_symm_apply]
          rw [h1', h2']
        · refine ⟨cyc.symm w.1, Finset.mem_univ _, ?_⟩
          have h1' : cyc (cyc.symm w.1) = w.1 := cyc.apply_symm_apply w.1
          have h2' : cyc (cyc.symm w.1 + 1) = a.1 := h2.symm
          rw [h1', h2', Sym2.eq_swap]
        · exact absurd (congrArg Sum.inl h3) ha_ne_chord
  have hedges_ne : c'.edges.toFinset ≠ c.edges.toFinset := by
    intro heq
    apply hbip_ne
    ext ⟨x, w⟩
    cases x with
    | inl a => rw [← hc'_AW a w, ← hc_AW a w, heq]
    | inr e => rw [hWW_same p₁ hclose₁ e w, hWW_same p₀ hclose₀ e w]
  exact ⟨w₀, c', hc'_hamCyc, hedges_ne⟩

end Proof

/--
**Thomassen (1998): regular graphs of large degree.**

Every $r$-regular Hamiltonian graph with $r \ge 300$ has a second Hamiltonian cycle.

*Reference:* [Th98].
-/
theorem sheehan_conjecture.variants.thomassen
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℕ) (hr : 300 ≤ r) (hreg : ∀ v, G.degree v = r)
    (v : V) (c : G.Walk v v) (hc : IsHamiltonianCycle G c) :
    ∃ (w : V) (c' : G.Walk w w), IsHamiltonianCycle G c' ∧
      c'.edges.toFinset ≠ c.edges.toFinset :=
  thomassen_second_cycle G r hr hreg v c hc

end LovaszPlummerConjecture
