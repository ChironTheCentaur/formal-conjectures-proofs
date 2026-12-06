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

set_option autoImplicit false

/-!
# Sidorenko's Conjecture: Verified Special Cases (Finite Graphs and Graphons)

Clean-room proofs of six solved cases of Sidorenko's conjecture from
`FormalConjectures/Wikipedia/SidorenkoConjecture.lean`:
1. `SidorenkoConjecture.sidorenko_conjecture.variants.complete_bipartite`
2. `SidorenkoConjecture.sidorenko_conjecture.variants.even_cycle`
3. `SidorenkoConjecture.sidorenko_conjecture.variants.path_blakley_roy`
4. `SidorenkoConjecture.sidorenko_completeBipartiteGraph_graphon`
5. `SidorenkoConjecture.sidorenko_tree_graphon`
6. `SidorenkoConjecture.sidorenko_even_cycle_graphon`
-/

/-! ## Verbatim shared definitions from `FormalConjecturesForMathlib` -/

namespace SimpleGraph

variable {V W : Type*}

/-- The number of graph homomorphisms `H → G`, as a natural number. For finite vertex
types this is just the cardinality of the `Hom` type. -/
noncomputable def homCount [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (G : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel G.Adj] : ℕ :=
  Fintype.card (H →g G)

/-- The **homomorphism density** `t(H, G)` of a simple graph `H` in a simple graph `G` with
finite vertex sets is `#Hom(H, G) / |V(G)|^{|V(H)|}`. -/
noncomputable def homDensity [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (G : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel G.Adj] : ℝ :=
  (homCount H G : ℝ) / (Fintype.card W : ℝ) ^ (Fintype.card V)

end SimpleGraph

section LimitObjectsDefs

open MeasureTheory MeasureTheory.Measure Finset SimpleGraph

namespace LimitObjects

/-- The unit interval `[0, 1]`. -/
abbrev UnitInterval : Type := Set.Icc (0 : ℝ) 1

/--
A **graphon** is a symmetric, measurable function `W : [0, 1] × [0, 1] → [0, 1]`.
The domain is the unit interval squared, and the image is contained in the unit interval.
-/
structure Graphon where
  toFun : UnitInterval × UnitInterval → UnitInterval
  measurable : Measurable toFun
  symmetric : ∀ x y : UnitInterval, toFun (x, y) = toFun (y, x)

instance : CoeFun Graphon (fun _ => UnitInterval × UnitInterval → UnitInterval) := ⟨Graphon.toFun⟩

namespace Graphon

/-- Extensionality principle for `Graphon`. -/
@[ext]
theorem ext {W₁ W₂ : Graphon} (h : ∀ p, W₁ p = W₂ p) : W₁ = W₂ := by
  cases W₁; cases W₂; congr; funext p; exact h p

/-- Evaluate a graphon on an unordered pair of vertices in `Sym2 UnitInterval` as a real number. -/
def evalSym2 (W : Graphon) (e : Sym2 UnitInterval) : ℝ :=
  Sym2.lift ⟨fun u v => (W (u, v) : ℝ), fun u v => by simp [W.symmetric]⟩ e

/-- Given a configuration `x : V → UnitInterval` and an edge `e : Sym2 V`, evaluate `W` on the endpoints as a real number. -/
def evalEdge {V : Type*} (W : Graphon) (x : V → UnitInterval) (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun u v => (W (x u, x v) : ℝ), fun u v => by simp [W.symmetric]⟩ e

end Graphon

variable {V : Type*} [Fintype V] [DecidableEq V]

/--
The integrand for the homomorphism density $t(H, W)$ of a simple graph $H$ in a graphon $W$
given a configuration `x : V → [0, 1]`.
-/
def graphonHomIntegrand (H : SimpleGraph V) [DecidableRel H.Adj]
    (W : Graphon) (x : V → UnitInterval) : ℝ :=
  ∏ e ∈ H.edgeFinset, W.evalEdge x e

/--
The **homomorphism density** $t(H, W)$ of a finite simple graph $H$ in a graphon $W$
on $[0, 1]$ equipped with the Lebesgue measure `volume`.
-/
noncomputable def graphonHomDensity (H : SimpleGraph V) [DecidableRel H.Adj]
    (W : Graphon) : ℝ :=
  ∫ x : V → UnitInterval, graphonHomIntegrand H W x ∂(Measure.pi fun _ => volume)

/--
The **edge density** of a graphon $W$ on $[0, 1]^2 \to [0, 1]$ equipped with the Lebesgue measure `volume`.
-/
noncomputable def graphonEdgeDensity (W : Graphon) : ℝ :=
  ∫ p : UnitInterval × UnitInterval, (W p : ℝ) ∂(volume.prod volume)

end LimitObjects

end LimitObjectsDefs

/-! ## Private helper infrastructure -/

namespace SidorenkoConjecture.Private

open Finset SimpleGraph LimitObjects
open scoped Matrix

/-! ### Section 1: Weighted symmetric matrix homomorphism density -/

private def matEvalEdge {V Ω : Type*} (M : Ω → Ω → ℝ) (hSym : ∀ a b, M a b = M b a)
    (x : V → Ω) (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun u v => M (x u) (x v), fun u v => hSym (x u) (x v)⟩ e

private lemma matEvalEdge_mk {V Ω : Type*} (M : Ω → Ω → ℝ) (hSym : ∀ a b, M a b = M b a)
    (x : V → Ω) (u v : V) :
    matEvalEdge M hSym x s(u, v) = M (x u) (x v) := rfl

private lemma matEvalEdge_nonneg {V Ω : Type*} (M : Ω → Ω → ℝ) (hSym : ∀ a b, M a b = M b a)
    (hNonneg : ∀ a b, 0 ≤ M a b) (x : V → Ω) (e : Sym2 V) :
    0 ≤ matEvalEdge M hSym x e := by
  induction e with
  | h u v => exact hNonneg (x u) (x v)

private def matHomSum {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (M : Ω → Ω → ℝ) (hSym : ∀ a b, M a b = M b a) : ℝ :=
  ∑ x : V → Ω, ∏ e ∈ H.edgeFinset, matEvalEdge M hSym x e

private noncomputable def matHomDensity {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (M : Ω → Ω → ℝ) (hSym : ∀ a b, M a b = M b a) : ℝ :=
  matHomSum H M hSym / (Fintype.card Ω : ℝ) ^ (Fintype.card V)

private noncomputable def matEdgeDensity {Ω : Type*} [Fintype Ω] (M : Ω → Ω → ℝ) : ℝ :=
  (∑ a : Ω, ∑ b : Ω, M a b) / (Fintype.card Ω : ℝ) ^ 2

private lemma matEdgeDensity_nonneg {Ω : Type*} [Fintype Ω]
    (M : Ω → Ω → ℝ) (hNonneg : ∀ a b, 0 ≤ M a b) :
    0 ≤ matEdgeDensity M := by
  unfold matEdgeDensity
  exact div_nonneg (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hNonneg a b) (by positivity)

private lemma matHomSum_nonneg {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (M : Ω → Ω → ℝ) (hSym : ∀ a b, M a b = M b a) (hNonneg : ∀ a b, 0 ≤ M a b) :
    0 ≤ matHomSum H M hSym :=
  Finset.sum_nonneg fun x _ => Finset.prod_nonneg fun e _ => matEvalEdge_nonneg M hSym hNonneg x e

private lemma matHomDensity_nonneg {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (M : Ω → Ω → ℝ) (hSym : ∀ a b, M a b = M b a) (hNonneg : ∀ a b, 0 ≤ M a b) :
    0 ≤ matHomDensity H M hSym :=
  div_nonneg (matHomSum_nonneg H M hSym hNonneg) (by positivity)

private lemma matHomDensity_eq_one_of_edgeFinset_empty {V Ω : Type*}
    [Fintype V] [DecidableEq V] [Fintype Ω] [Nonempty Ω]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (M : Ω → Ω → ℝ) (hSym : ∀ a b, M a b = M b a)
    (hE : H.edgeFinset = ∅) :
    matHomDensity H M hSym = 1 := by
  unfold matHomDensity matHomSum
  rw [hE]
  simp only [Finset.prod_empty, Finset.sum_const, Finset.card_univ, Fintype.card_fun, nsmul_eq_mul,
    mul_one, Nat.cast_pow]
  have hpos : (0 : ℝ) < (Fintype.card Ω : ℝ) ^ (Fintype.card V) :=
    pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _
  exact div_self hpos.ne'

/-- Indicator adjacency matrix of a finite simple graph `G`. -/
private def graphAdjMat {W : Type*} (G : SimpleGraph W) [DecidableRel G.Adj] (a b : W) : ℝ :=
  if G.Adj a b then 1 else 0

private lemma graphAdjMat_symm {W : Type*} (G : SimpleGraph W) [DecidableRel G.Adj] (a b : W) :
    graphAdjMat G a b = graphAdjMat G b a := by
  simp only [graphAdjMat, G.adj_comm]

private lemma graphAdjMat_nonneg {W : Type*} (G : SimpleGraph W) [DecidableRel G.Adj] (a b : W) :
    0 ≤ graphAdjMat G a b := by
  unfold graphAdjMat
  split_ifs <;> norm_num

private lemma prod_graphAdjMat_eq_ite {V W : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (G : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel G.Adj]
    (x : V → W) :
    (∏ e ∈ H.edgeFinset, matEvalEdge (graphAdjMat G) (graphAdjMat_symm G) x e) =
      if ∀ ⦃u v : V⦄, H.Adj u v → G.Adj (x u) (x v) then 1 else 0 := by
  split_ifs with hhom
  · apply Finset.prod_eq_one
    intro e he
    rw [mem_edgeFinset] at he
    induction e with
    | h u v =>
      rw [mem_edgeSet] at he
      simp only [matEvalEdge_mk, graphAdjMat, hhom he, ↓reduceIte]
  · push Not at hhom
    rcases hhom with ⟨u, v, huv, hnot⟩
    refine Finset.prod_eq_zero (i := s(u, v)) ?_ ?_
    · rw [mem_edgeFinset, mem_edgeSet]
      exact huv
    · simp only [matEvalEdge_mk, graphAdjMat, hnot, ↓reduceIte]

private lemma matHomSum_graphAdjMat {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (G : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel G.Adj] :
    matHomSum H (graphAdjMat G) (graphAdjMat_symm G) = (homCount H G : ℝ) := by
  unfold matHomSum homCount
  simp_rw [prod_graphAdjMat_eq_ite]
  rw [Finset.sum_boole]
  congr 1
  symm
  rw [← Fintype.card_coe]
  refine Fintype.card_congr ?_
  exact
    { toFun := fun f => ⟨(f : V → W), by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact fun u v huv => f.map_adj huv⟩
      invFun := fun g =>
        { toFun := g.1
          map_rel' := fun {u v} huv => by
            have hg := g.2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
            exact hg huv }
      left_inv := fun f => by ext v; rfl
      right_inv := fun g => by ext v; rfl }

private lemma matHomDensity_graphAdjMat {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (G : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel G.Adj] :
    matHomDensity H (graphAdjMat G) (graphAdjMat_symm G) = homDensity H G := by
  unfold matHomDensity homDensity
  rw [matHomSum_graphAdjMat]

private lemma matEdgeDensity_graphAdjMat {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] :
    matEdgeDensity (graphAdjMat G) = homDensity (completeGraph (Fin 2)) G := by
  rw [← matHomDensity_graphAdjMat]
  unfold matEdgeDensity matHomDensity matHomSum
  simp only [Fintype.card_fin]
  congr 1
  have hedge : (completeGraph (Fin 2)).edgeFinset = {s((0 : Fin 2), 1)} := by
    ext e
    induction e with
    | h u v =>
      simp only [mem_edgeFinset, mem_edgeSet, completeGraph_eq_top, top_adj, Finset.mem_singleton,
        Sym2.eq_iff]
      fin_cases u <;> fin_cases v <;> decide
  rw [hedge]
  simp only [Finset.prod_singleton, matEvalEdge_mk]
  rw [← Fintype.sum_prod_type']
  let e : (W × W) ≃ (Fin 2 → W) :=
    { toFun := fun p i => if i = 0 then p.1 else p.2
      invFun := fun f => (f 0, f 1)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun f => by ext i; fin_cases i <;> rfl }
  refine Fintype.sum_equiv e _ _ ?_
  intro p
  rfl

/-! ### Section 2: Weighted-matrix Sidorenko for complete bipartite graphs -/

private lemma edgeFinset_completeBipartiteGraph {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] [DecidableRel (completeBipartiteGraph A B).Adj] :
    (completeBipartiteGraph A B).edgeFinset =
      (Finset.univ : Finset (A × B)).map
        ⟨fun p => s(Sum.inl p.1, Sum.inr p.2), by
          intro p q hpq
          simp only [Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false,
            or_false] at hpq
          exact Prod.ext hpq.1 hpq.2⟩ := by
  ext e
  induction e with
  | h u v =>
    simp only [mem_edgeFinset, mem_edgeSet, completeBipartiteGraph_adj, Finset.mem_map,
      Finset.mem_univ, true_and]
    change (u.isLeft ∧ v.isRight ∨ u.isRight ∧ v.isLeft) ↔
      ∃ p : A × B, s(Sum.inl p.1, Sum.inr p.2) = s(u, v)
    simp only [Sym2.eq_iff]
    cases u with
    | inl a =>
      cases v with
      | inl a' => simp
      | inr b => simp
    | inr b =>
      cases v with
      | inl a => simp
      | inr b' => simp

private lemma card_edgeFinset_completeBipartiteGraph {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] [DecidableRel (completeBipartiteGraph A B).Adj] :
    (completeBipartiteGraph A B).edgeFinset.card = Fintype.card A * Fintype.card B := by
  rw [edgeFinset_completeBipartiteGraph, Finset.card_map, Finset.card_univ, Fintype.card_prod]

private lemma matSidorenko_completeBipartite {A B Ω : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [DecidableRel (completeBipartiteGraph A B).Adj]
    [Fintype Ω] [Nonempty Ω]
    (M : Ω → Ω → ℝ) (hSym : ∀ a b, M a b = M b a) (hNonneg : ∀ a b, 0 ≤ M a b) :
    matEdgeDensity M ^ (completeBipartiteGraph A B).edgeFinset.card ≤
      matHomDensity (completeBipartiteGraph A B) M hSym := by
  rw [card_edgeFinset_completeBipartiteGraph]
  by_cases hA : IsEmpty A
  · have hcardA : Fintype.card A = 0 := Fintype.card_eq_zero
    have hE : (completeBipartiteGraph A B).edgeFinset = ∅ := by
      rw [← Finset.card_eq_zero, card_edgeFinset_completeBipartiteGraph, hcardA, zero_mul]
    rw [hcardA, zero_mul, pow_zero, matHomDensity_eq_one_of_edgeFinset_empty _ _ _ hE]
  by_cases hB : IsEmpty B
  · have hcardB : Fintype.card B = 0 := Fintype.card_eq_zero
    have hE : (completeBipartiteGraph A B).edgeFinset = ∅ := by
      rw [← Finset.card_eq_zero, card_edgeFinset_completeBipartiteGraph, hcardB, mul_zero]
    rw [hcardB, mul_zero, pow_zero, matHomDensity_eq_one_of_edgeFinset_empty _ _ _ hE]
  have : Nonempty A := not_isEmpty_iff.mp hA
  have : Nonempty B := not_isEmpty_iff.mp hB
  set a : ℕ := Fintype.card A
  set b : ℕ := Fintype.card B
  set n : ℕ := Fintype.card Ω
  have ha : 0 < a := Fintype.card_pos
  have hb : 0 < b := Fintype.card_pos
  have hn : 0 < n := Fintype.card_pos
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  -- Define `c u := ∑ w : Ω, ∏ i : A, M (u i) w` and `d w := ∑ y : Ω, M y w`.
  let c : (A → Ω) → ℝ := fun u => ∑ w : Ω, ∏ i : A, M (u i) w
  let d : Ω → ℝ := fun w => ∑ y : Ω, M y w
  have hc_nonneg : ∀ u, 0 ≤ c u := fun u =>
    Finset.sum_nonneg fun w _ => Finset.prod_nonneg fun i _ => hNonneg (u i) w
  have hd_nonneg : ∀ w, 0 ≤ d w := fun w =>
    Finset.sum_nonneg fun y _ => hNonneg y w
  -- Step 1: `matHomSum (K_{A,B}) M = ∑ u : A → Ω, (c u) ^ b`.
  have hHomSum : matHomSum (completeBipartiteGraph A B) M hSym = ∑ u : A → Ω, (c u) ^ b := by
    unfold matHomSum
    have hsplit : ∑ x : A ⊕ B → Ω, ∏ e ∈ (completeBipartiteGraph A B).edgeFinset,
        matEvalEdge M hSym x e =
      ∑ p : (A → Ω) × (B → Ω), ∏ i : A, ∏ j : B, M (p.1 i) (p.2 j) := by
      refine Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow A B Ω) _ _ ?_
      intro x
      rw [edgeFinset_completeBipartiteGraph, Finset.prod_map]
      rw [Fintype.prod_prod_type]
      rfl
    rw [hsplit, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hcomm : ∀ v : B → Ω, (∏ i : A, ∏ j : B, M (u i) (v j)) = ∏ j : B, ∏ i : A, M (u i) (v j) :=
      fun v => Finset.prod_comm
    simp_rw [hcomm]
    rw [← Fintype.prod_sum (fun (_ : B) (w : Ω) => ∏ i : A, M (u i) w)]
    simp only [Finset.prod_const, Finset.card_univ, b, c]
  -- Step 2: `∑ u : A → Ω, c u = ∑ w : Ω, (d w) ^ a`.
  have hSumC : ∑ u : A → Ω, c u = ∑ w : Ω, (d w) ^ a := by
    simp only [c]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Fintype.prod_sum (fun (_ : A) (y : Ω) => M y w)]
    simp only [Finset.prod_const, Finset.card_univ, a, d]
  -- Step 3: `∑ w : Ω, d w = ∑ y, ∑ w, M y w`.
  have hSumD : ∑ w : Ω, d w = ∑ y : Ω, ∑ w : Ω, M y w := by
    simp only [d]
    exact Finset.sum_comm
  -- Step 4: Two power-mean (Jensen) inequalities.
  obtain ⟨a', ha'⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨b', hb'⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  have hj1 := pow_sum_div_card_le_sum_pow (s := (Finset.univ : Finset (A → Ω)))
    (f := c) (fun u _ => hc_nonneg u) b'
  rw [Finset.card_univ, Fintype.card_fun, ← hb', Nat.cast_pow,
    div_le_iff₀ (by positivity : (0 : ℝ) < ((n : ℝ) ^ a) ^ b')] at hj1
  -- hj1 : (∑ u, c u) ^ b ≤ (∑ u, (c u) ^ b) * (n ^ a) ^ b'
  have hj2 := pow_sum_div_card_le_sum_pow (s := (Finset.univ : Finset Ω))
    (f := d) (fun w _ => hd_nonneg w) a'
  rw [Finset.card_univ, ← ha',
    div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ a')] at hj2
  -- hj2 : (∑ w, d w) ^ a ≤ (∑ w, (d w) ^ a) * n ^ a'
  have hpow2 : ((∑ w : Ω, d w) ^ a) ^ b ≤ ((∑ w : Ω, (d w) ^ a) * (n : ℝ) ^ a') ^ b :=
    pow_le_pow_left₀ (pow_nonneg (Finset.sum_nonneg fun w _ => hd_nonneg w) a) hj2 b
  rw [← pow_mul, mul_pow, ← hSumC] at hpow2
  -- Combine: `(∑ d)^(a*b) ≤ (∑ c^b) * (n^a)^b' * (n^a')^b`.
  have hcomb : (∑ w : Ω, d w) ^ (a * b) ≤
      (∑ u : A → Ω, (c u) ^ b) * ((n : ℝ) ^ a) ^ b' * ((n : ℝ) ^ a') ^ b := by
    calc (∑ w : Ω, d w) ^ (a * b)
        ≤ (∑ u : A → Ω, c u) ^ b * ((n : ℝ) ^ a') ^ b := hpow2
      _ ≤ ((∑ u : A → Ω, (c u) ^ b) * ((n : ℝ) ^ a) ^ b') * ((n : ℝ) ^ a') ^ b :=
          mul_le_mul_of_nonneg_right hj1 (by positivity)
  -- Check exponent identity: `n^(a+b) * (n^a)^b' * (n^a')^b = (n^2)^(a*b)`.
  have hexp : (n : ℝ) ^ (a + b) * ((n : ℝ) ^ a) ^ b' * ((n : ℝ) ^ a') ^ b =
      ((n : ℝ) ^ 2) ^ (a * b) := by
    simp only [← pow_mul, ← pow_add]
    congr 1
    rw [ha', hb']
    ring
  unfold matEdgeDensity matHomDensity
  rw [hHomSum, ← hSumD, Fintype.card_sum, div_pow,
    div_le_div_iff₀ (by positivity) (by positivity)]
  calc (∑ w : Ω, d w) ^ (a * b) * (n : ℝ) ^ (a + b)
      ≤ ((∑ u : A → Ω, (c u) ^ b) * ((n : ℝ) ^ a) ^ b' * ((n : ℝ) ^ a') ^ b) * (n : ℝ) ^ (a + b) :=
        mul_le_mul_of_nonneg_right hcomb (by positivity)
    _ = (∑ u : A → Ω, (c u) ^ b) * ((n : ℝ) ^ (a + b) * ((n : ℝ) ^ a) ^ b' * ((n : ℝ) ^ a') ^ b) := by
        ring
    _ = (∑ u : A → Ω, (c u) ^ b) * ((n : ℝ) ^ 2) ^ (a * b) := by rw [hexp]

/-! ### Section 3: Weighted-matrix Sidorenko for even cycles -/

private lemma card_edgeFinset_cycleGraph_two :
    (cycleGraph 2).edgeFinset.card = 1 := by
  have hedge : (cycleGraph 2).edgeFinset = {s((0 : Fin 2), 1)} := by
    ext e
    induction e with
    | h u v =>
      simp only [mem_edgeFinset, mem_edgeSet, cycleGraph_two_eq_top, top_adj, Finset.mem_singleton,
        Sym2.eq_iff]
      fin_cases u <;> fin_cases v <;> decide
  rw [hedge, Finset.card_singleton]

private lemma matSidorenko_cycleGraph_two {Ω : Type*} [Fintype Ω]
    (M : Ω → Ω → ℝ) (hSym : ∀ a b, M a b = M b a) :
    matEdgeDensity M ^ (cycleGraph 2).edgeFinset.card ≤
      matHomDensity (cycleGraph 2) M hSym := by
  rw [card_edgeFinset_cycleGraph_two, pow_one]
  apply le_of_eq
  unfold matEdgeDensity matHomDensity matHomSum
  simp only [Fintype.card_fin]
  congr 1
  have hedge : (cycleGraph 2).edgeFinset = {s((0 : Fin 2), 1)} := by
    ext e
    induction e with
    | h u v =>
      simp only [mem_edgeFinset, mem_edgeSet, cycleGraph_two_eq_top, top_adj, Finset.mem_singleton,
        Sym2.eq_iff]
      fin_cases u <;> fin_cases v <;> decide
  rw [hedge]
  simp only [Finset.prod_singleton, matEvalEdge_mk]
  rw [← Fintype.sum_prod_type']
  let e : (Ω × Ω) ≃ (Fin 2 → Ω) :=
    { toFun := fun p i => if i = 0 then p.1 else p.2
      invFun := fun f => (f 0, f 1)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun f => by ext i; fin_cases i <;> rfl }
  refine Fintype.sum_equiv e _ _ ?_
  intro p
  rfl

private lemma edgeFinset_cycleGraph_three_le (m : ℕ) :
    (cycleGraph (m + 3)).edgeFinset =
      (Finset.univ : Finset (Fin (m + 3))).map
        ⟨fun i => s(i, i + 1), by
          intro i j hij
          simp only [Sym2.eq_iff] at hij
          rcases hij with ⟨h1, _⟩ | ⟨h1, h2⟩
          · exact h1
          · exfalso
            have htwo : (2 : Fin (m + 3)) = 0 := by
              have : i + 1 + 1 = i := by rw [h2, ← h1]
              have h' : i + (1 + 1) = i + 0 := by rwa [add_zero, ← add_assoc]
              exact add_left_cancel h'
            have hval : (2 : Fin (m + 3)).val = (0 : Fin (m + 3)).val := congrArg Fin.val htwo
            simp [Nat.mod_eq_of_lt (by omega : 2 < m + 3)] at hval⟩ := by
  ext e
  induction e with
  | h u v =>
    simp only [mem_edgeFinset, mem_edgeSet, cycleGraph_adj, Finset.mem_map, Finset.mem_univ,
      true_and]
    change (u - v = 1 ∨ v - u = 1) ↔ ∃ i : Fin (m + 3), s(i, i + 1) = s(u, v)
    simp only [Sym2.eq_iff]
    constructor
    · rintro (h | h)
      · refine ⟨v, Or.inr ⟨rfl, ?_⟩⟩
        rw [← h]
        exact add_sub_cancel v u
      · refine ⟨u, Or.inl ⟨rfl, ?_⟩⟩
        rw [← h]
        exact add_sub_cancel u v
    · rintro ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · right; exact add_sub_cancel_left i 1
      · left; exact add_sub_cancel_left i 1

private lemma card_edgeFinset_cycleGraph_three_le (m : ℕ) :
    (cycleGraph (m + 3)).edgeFinset.card = m + 3 := by
  rw [edgeFinset_cycleGraph_three_le, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Matrix power entry `(A ^ (m + 1)) a b` equals the sum of weights of `(m + 1)`-step walks from `a` to `b`. -/
private lemma matrix_pow_apply_eq_sum_walks {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (A : Matrix Ω Ω ℝ) :
    ∀ (m : ℕ) (a b : Ω),
      (A ^ (m + 1)) a b =
        ∑ f : Fin m → Ω,
          (∏ i : Fin m, A (if _h : i.1 = 0 then a else f ⟨i.1 - 1, by omega⟩) (f i)) *
          A (if _h : m = 0 then a else f ⟨m - 1, by omega⟩) b
  | 0, a, b => by
    simp
  | m + 1, a, b => by
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [matrix_pow_apply_eq_sum_walks A m a]
    -- Split `f : Fin (m + 1) → Ω` into `(f_init : Fin m → Ω, c : Ω)` where `c = f (Fin.last m)`.
    let e : (Fin (m + 1) → Ω) ≃ (Fin m → Ω) × Ω :=
      { toFun := fun f => (fun i => f i.castSucc, f (Fin.last m))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun f => by
          ext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp
          · simp
        right_inv := fun ⟨g, c⟩ => by
          ext i
          · simp
          · simp }
    symm
    refine (Fintype.sum_equiv e _ (fun p =>
      (∏ i : Fin m, A (if h : i.1 = 0 then a else p.1 ⟨i.1 - 1, by omega⟩) (p.1 i)) *
        A (if h : m = 0 then a else p.1 ⟨m - 1, by omega⟩) p.2 * A p.2 b) ?_).trans ?_
    · intro f
      rw [Fin.prod_univ_castSucc]
      have hlast : (if h : m + 1 = 0 then a else f ⟨m + 1 - 1, by omega⟩) = (e f).2 := rfl
      rw [hlast]
      have hmid : (if h : (Fin.last m).1 = 0 then a else f ⟨(Fin.last m).1 - 1, by omega⟩) =
          (if h : m = 0 then a else (e f).1 ⟨m - 1, by omega⟩) := by
        by_cases hm : m = 0
        · simp [hm]
        · simp only [Fin.val_last, hm, ↓reduceDIte, e, Equiv.coe_fn_mk]
          rfl
      rw [hmid]
      have hprod :
          (∏ i : Fin m, A (if h : i.castSucc.1 = 0 then a else f ⟨i.castSucc.1 - 1, by omega⟩)
            (f i.castSucc)) =
          (∏ i : Fin m, A (if h : i.1 = 0 then a else (e f).1 ⟨i.1 - 1, by omega⟩) ((e f).1 i)) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        by_cases hi : i.1 = 0
        · simp [hi, e]
        · simp only [Fin.val_castSucc, hi, ↓reduceDIte, e, Equiv.coe_fn_mk]
          rfl
      rw [hprod]
      rfl
    · rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_mul]

private lemma sum_cycle_prod_eq_trace_pow {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (A : Matrix Ω Ω ℝ) (m : ℕ) :
    (∑ x : Fin (m + 2) → Ω, ∏ i : Fin (m + 2), A (x i) (x (i + 1))) =
      (A ^ (m + 2)).trace := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply]
  simp_rw [matrix_pow_apply_eq_sum_walks A (m + 1)]
  rw [← Fintype.sum_prod_type']
  -- Bijection `(Fin (m + 2) → Ω) ≃ Ω × (Fin (m + 1) → Ω)` via `x ↦ (x 0, fun i => x i.succ)`.
  let e : (Fin (m + 2) → Ω) ≃ Ω × (Fin (m + 1) → Ω) :=
    { toFun := fun x => (x 0, fun i => x i.succ)
      invFun := fun p => Fin.cons p.1 p.2
      left_inv := fun x => by
        ext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp
      right_inv := fun ⟨a, f⟩ => by
        ext i <;> simp }
  refine Fintype.sum_equiv e _ _ ?_
  intro x
  -- Rewrite `∏ i : Fin (m + 2), A (x i) (x (i + 1))` by separating `Fin.last (m + 1)`.
  rw [Fin.prod_univ_castSucc]
  have hlast_add : Fin.last (m + 1) + (1 : Fin (m + 2)) = 0 := by
    ext
    simp
  rw [hlast_add]
  have hlast_eq : (if h : m + 1 = 0 then (e x).1 else (e x).2 ⟨m + 1 - 1, by omega⟩) =
      x (Fin.last (m + 1)) := by
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, e, Equiv.coe_fn_mk,
      Nat.add_sub_cancel]
    rfl
  rw [hlast_eq]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  have hi_succ : i.castSucc + (1 : Fin (m + 2)) = i.succ := by
    ext
    simp
  rw [hi_succ]
  have hprev : (if h : i.1 = 0 then (e x).1 else (e x).2 ⟨i.1 - 1, by omega⟩) = x i.castSucc := by
    by_cases hi : i.1 = 0
    · simp only [hi, ↓reduceDIte, e, Equiv.coe_fn_mk]
      congr 1
      ext
      exact hi.symm
    · simp only [hi, ↓reduceDIte, e, Equiv.coe_fn_mk]
      congr 1
      ext
      simp only [Fin.val_succ, Fin.val_castSucc]
      omega
  rw [hprev]
  rfl

private lemma isHermitian_pow_trace_eq_sum_eigenvalues_pow {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {A : Matrix Ω Ω ℝ} (hA : A.IsHermitian) (m : ℕ) :
    (A ^ m).trace = ∑ i : Ω, (hA.eigenvalues i) ^ m := by
  let U : Matrix Ω Ω ℝ := (hA.eigenvectorUnitary : Matrix Ω Ω ℝ)
  set lam : Ω → ℝ := hA.eigenvalues
  have hUU : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Unitary.coe_mul_star_self hA.eigenvectorUnitary)
  have hUtU : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Unitary.coe_star_mul_self hA.eigenvectorUnitary)
  have hspec : A = U * Matrix.diagonal lam * Uᵀ := by
    have hs := hA.spectral_theorem
    simpa [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hs
  have hpow : ∀ k : ℕ, A ^ k = U * Matrix.diagonal (fun i => (lam i) ^ k) * Uᵀ := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero]
      have hdiag1 : Matrix.diagonal (fun _ : Ω => (1 : ℝ)) = 1 := Matrix.diagonal_one
      rw [hdiag1, Matrix.mul_one, hUU]
    | succ k ih =>
      rw [pow_succ, ih]
      calc (U * Matrix.diagonal (fun i => lam i ^ k) * Uᵀ) * A
          = (U * Matrix.diagonal (fun i => lam i ^ k) * Uᵀ) *
              (U * Matrix.diagonal lam * Uᵀ) := by rw [hspec]
        _ = U * Matrix.diagonal (fun i => lam i ^ k) * (Uᵀ * U) *
              Matrix.diagonal lam * Uᵀ := by simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun i => lam i ^ k) *
              Matrix.diagonal lam) * Uᵀ := by
              rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i => lam i ^ (k + 1)) * Uᵀ := by
              rw [Matrix.diagonal_mul_diagonal]
              have hdiag : (fun i => lam i ^ k * lam i) = (fun i => lam i ^ (k + 1)) := by
                funext i
                rw [pow_succ]
              rw [hdiag]
  rw [hpow m, Matrix.trace_mul_cycle, hUtU, Matrix.one_mul, Matrix.trace_diagonal]

private lemma isHermitian_sum_all_eq_eigenvalues {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {A : Matrix Ω Ω ℝ} (hA : A.IsHermitian) :
    ∃ c : Ω → ℝ,
      (∑ i : Ω, (c i) ^ 2 = (Fintype.card Ω : ℝ)) ∧
      (∑ a : Ω, ∑ b : Ω, A a b = ∑ i : Ω, (c i) ^ 2 * hA.eigenvalues i) := by
  let U : Matrix Ω Ω ℝ := (hA.eigenvectorUnitary : Matrix Ω Ω ℝ)
  set lam : Ω → ℝ := hA.eigenvalues
  have hUU : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Unitary.coe_mul_star_self hA.eigenvectorUnitary)
  have hspec : A = U * Matrix.diagonal lam * Uᵀ := by
    have hs := hA.spectral_theorem
    simpa [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hs
  let v : Ω → ℝ := fun _ => 1
  let c : Ω → ℝ := Uᵀ *ᵥ v
  refine ⟨c, ?_, ?_⟩
  · have hdot : c ⬝ᵥ c = (Fintype.card Ω : ℝ) := by
      calc c ⬝ᵥ c = (Uᵀ *ᵥ v) ⬝ᵥ (Uᵀ *ᵥ v) := rfl
        _ = (v ᵥ* U) ⬝ᵥ (Uᵀ *ᵥ v) := by rw [Matrix.mulVec_transpose]
        _ = v ⬝ᵥ (U *ᵥ (Uᵀ *ᵥ v)) := by rw [← Matrix.dotProduct_mulVec]
        _ = v ⬝ᵥ ((U * Uᵀ) *ᵥ v) := by rw [Matrix.mulVec_mulVec]
        _ = v ⬝ᵥ v := by rw [hUU, Matrix.one_mulVec]
        _ = (Fintype.card Ω : ℝ) := by
            simp [dotProduct, v]
    simpa [dotProduct, sq] using hdot
  · have hquad : v ⬝ᵥ (A *ᵥ v) = ∑ i : Ω, (c i) ^ 2 * lam i := by
      calc v ⬝ᵥ (A *ᵥ v)
          = v ⬝ᵥ ((U * Matrix.diagonal lam * Uᵀ) *ᵥ v) := by rw [hspec]
        _ = v ⬝ᵥ (U *ᵥ (Matrix.diagonal lam *ᵥ (Uᵀ *ᵥ v))) := by
            rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        _ = (v ᵥ* U) ⬝ᵥ (Matrix.diagonal lam *ᵥ c) := by
            rw [Matrix.dotProduct_mulVec]
        _ = c ⬝ᵥ (Matrix.diagonal lam *ᵥ c) := by
            rw [← Matrix.mulVec_transpose]
        _ = ∑ i : Ω, (c i) ^ 2 * lam i := by
            simp only [dotProduct, Matrix.mulVec_diagonal]
            refine Finset.sum_congr rfl fun i _ => ?_
            ring
    have hsum : v ⬝ᵥ (A *ᵥ v) = ∑ a : Ω, ∑ b : Ω, A a b := by
      simp [dotProduct, Matrix.mulVec, v]
    rw [← hsum, hquad]

private lemma matSidorenko_even_cycle {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    (k : ℕ) (hk : 1 ≤ k)
    (M : Ω → Ω → ℝ) (hSym : ∀ a b, M a b = M b a) (hNonneg : ∀ a b, 0 ≤ M a b) :
    matEdgeDensity M ^ (cycleGraph (2 * k)).edgeFinset.card ≤
      matHomDensity (cycleGraph (2 * k)) M hSym := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simpa using matSidorenko_cycleGraph_two M hSym
  have h2k : 2 * k = (2 * k - 3) + 3 := by omega
  have hcard : (cycleGraph (2 * k)).edgeFinset.card = 2 * k := by
    conv_lhs => rw [h2k]
    rw [card_edgeFinset_cycleGraph_three_le]
    omega
  rw [hcard]
  let A : Matrix Ω Ω ℝ := Matrix.of M
  have hA : A.IsHermitian := by
    ext a b
    simp [A, Matrix.conjTranspose_apply, hSym]
  -- Step 1: `matHomSum (cycleGraph (2 * k)) M = (A ^ (2 * k)).trace`.
  have hHomSum : matHomSum (cycleGraph (2 * k)) M hSym = (A ^ (2 * k)).trace := by
    have h2k_aux : ∀ m : ℕ, matHomSum (cycleGraph (m + 3)) M hSym = (A ^ (m + 3)).trace := by
      intro m
      unfold matHomSum
      have hprod : ∀ x : Fin (m + 3) → Ω,
          (∏ e ∈ (cycleGraph (m + 3)).edgeFinset, matEvalEdge M hSym x e) =
            ∏ i : Fin (m + 3), A (x i) (x (i + 1)) := by
        intro x
        rw [edgeFinset_cycleGraph_three_le, Finset.prod_map]
        rfl
      simp_rw [hprod]
      exact sum_cycle_prod_eq_trace_pow A (m + 1)
    set m : ℕ := 2 * k - 3
    have hm : 2 * k = m + 3 := by omega
    rw [hm]
    exact h2k_aux m
  -- Step 2: Spectral bound on `(∑ a, ∑ b, M a b) ^ (2 * k)`.
  obtain ⟨c, hc_norm, hc_quad⟩ := isHermitian_sum_all_eq_eigenvalues hA
  have htrace := isHermitian_pow_trace_eq_sum_eigenvalues_pow hA (2 * k)
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_max_image (Finset.univ : Finset Ω)
    (fun i => |hA.eigenvalues i|) Finset.univ_nonempty
  set n : ℕ := Fintype.card Ω
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr Fintype.card_pos
  have hS_nonneg : 0 ≤ ∑ a : Ω, ∑ b : Ω, M a b :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hNonneg a b
  have hS_le : ∑ a : Ω, ∑ b : Ω, M a b ≤ |hA.eigenvalues j₀| * (n : ℝ) := by
    calc ∑ a : Ω, ∑ b : Ω, M a b
        = ∑ i : Ω, (c i) ^ 2 * hA.eigenvalues i := hc_quad
      _ ≤ ∑ i : Ω, (c i) ^ 2 * |hA.eigenvalues j₀| := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h1 : hA.eigenvalues i ≤ |hA.eigenvalues j₀| :=
            (le_abs_self _).trans (hj₀ i (Finset.mem_univ i))
          exact mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = (∑ i : Ω, (c i) ^ 2) * |hA.eigenvalues j₀| := by rw [← Finset.sum_mul]
      _ = |hA.eigenvalues j₀| * (n : ℝ) := by rw [hc_norm]; ring
  have hpow_le : (∑ a : Ω, ∑ b : Ω, M a b) ^ (2 * k) ≤
      (A ^ (2 * k)).trace * (n : ℝ) ^ (2 * k) := by
    calc (∑ a : Ω, ∑ b : Ω, M a b) ^ (2 * k)
        ≤ (|hA.eigenvalues j₀| * (n : ℝ)) ^ (2 * k) := pow_le_pow_left₀ hS_nonneg hS_le _
      _ = (|hA.eigenvalues j₀| ^ (2 * k)) * (n : ℝ) ^ (2 * k) := mul_pow _ _ _
      _ = ((hA.eigenvalues j₀) ^ (2 * k)) * (n : ℝ) ^ (2 * k) := by
          rw [pow_mul, sq_abs, ← pow_mul]
      _ ≤ (∑ i : Ω, (hA.eigenvalues i) ^ (2 * k)) * (n : ℝ) ^ (2 * k) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          refine Finset.single_le_sum (f := fun i => (hA.eigenvalues i) ^ (2 * k))
            (fun i _ => ?_) (Finset.mem_univ j₀)
          rw [pow_mul]
          exact pow_nonneg (sq_nonneg _) k
      _ = (A ^ (2 * k)).trace * (n : ℝ) ^ (2 * k) := by rw [← htrace]
  unfold matEdgeDensity matHomDensity
  rw [hHomSum, Fintype.card_fin, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  calc (∑ a : Ω, ∑ b : Ω, M a b) ^ (2 * k) * (n : ℝ) ^ (2 * k)
      ≤ ((A ^ (2 * k)).trace * (n : ℝ) ^ (2 * k)) * (n : ℝ) ^ (2 * k) :=
        mul_le_mul_of_nonneg_right hpow_le (by positivity)
    _ = (A ^ (2 * k)).trace * ((n : ℝ) ^ 2) ^ (2 * k) := by
        rw [mul_assoc, ← pow_add, ← pow_mul]
        congr 2
        omega

/-! ### Section 4: Weighted-matrix Sidorenko for trees (entropy / Markov coupling proof) -/

private lemma walk_not_mem_support_leaf {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] {ℓ : V} (hdeg : T.degree ℓ = 1) :
    ∀ {x y : V} (p : T.Walk x y), p.IsPath → x ≠ ℓ → y ≠ ℓ → ℓ ∉ p.support
  | x, _, Walk.nil, _, hx, _ => by
      simp [hx.symm]
  | x, y, Walk.cons hadj q, hp, hx, hy => by
      rw [Walk.support_cons, List.mem_cons]
      rintro (rfl | hmem)
      · exact hx rfl
      · rename_i z
        by_cases hz : z = ℓ
        · subst z
          cases q with
          | nil => exact hy rfl
          | cons hadj' r =>
            rename_i w
            have hcard : (T.neighborFinset ℓ).card = 1 := by
              rw [card_neighborFinset_eq_degree]; exact hdeg
            rw [Finset.card_eq_one] at hcard
            rcases hcard with ⟨u, hu⟩
            have hx_eq : x = u := by
              have hmemx : x ∈ T.neighborFinset ℓ := by rw [mem_neighborFinset]; exact hadj.symm
              rw [hu, Finset.mem_singleton] at hmemx
              exact hmemx
            have hw_eq : w = u := by
              have hmemw : w ∈ T.neighborFinset ℓ := by rw [mem_neighborFinset]; exact hadj'
              rw [hu, Finset.mem_singleton] at hmemw
              exact hmemw
            have hxw : x = w := hx_eq.trans hw_eq.symm
            have hnodup := hp.support_nodup
            simp only [Walk.support_cons, List.nodup_cons, List.mem_cons] at hnodup
            exact hnodup.1 (Or.inr (hxw ▸ Walk.start_mem_support r))
        · exact walk_not_mem_support_leaf T hdeg q hp.of_cons hz hy hmem

private lemma reachable_induce_of_walk_not_mem {V : Type*} (T : SimpleGraph V) (ℓ : V) :
    ∀ {x y : V} (p : T.Walk x y) (hx : x ≠ ℓ) (hy : y ≠ ℓ),
      ℓ ∉ p.support →
      (T.induce {v : V | v ≠ ℓ}).Reachable ⟨x, hx⟩ ⟨y, hy⟩
  | _, _, Walk.nil, _, _, _ => Reachable.refl _
  | x, y, Walk.cons hadj q, hx, hy, hnot => by
      rename_i z
      rw [Walk.support_cons, List.mem_cons] at hnot
      push Not at hnot
      have hz : z ≠ ℓ := fun h => hnot.2 (h ▸ Walk.start_mem_support q)
      have hstep : (T.induce {v : V | v ≠ ℓ}).Adj ⟨x, hx⟩ ⟨z, hz⟩ := hadj
      exact hstep.reachable.trans (reachable_induce_of_walk_not_mem T ℓ q hz hy hnot.2)

private lemma isTree_induce_ne_leaf {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hTree : T.IsTree)
    {ℓ : V} (hdeg : T.degree ℓ = 1) (hNontriv : Nontrivial V) :
    (T.induce {v : V | v ≠ ℓ}).IsTree := by
  let S : Set V := {v : V | v ≠ ℓ}
  have hNE : Nonempty {v : V // v ∈ S} := by
    rcases exists_ne ℓ with ⟨w, hw⟩
    exact ⟨⟨w, hw⟩⟩
  refine { preconnected := ?_, nonempty := hNE,
           isAcyclic := hTree.isAcyclic.comap (Embedding.induce S).toHom Subtype.val_injective }
  intro a b
  obtain ⟨p, hp, _⟩ := hTree.existsUnique_path a.1 b.1
  have hnot : ℓ ∉ p.support := walk_not_mem_support_leaf T hdeg p hp a.2 b.2
  exact reachable_induce_of_walk_not_mem T ℓ p a.2 b.2 hnot

private lemma degree_pos_of_isTree_nontrivial {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hTree : T.IsTree) [Nontrivial V] (v : V) :
    0 < T.degree v := by
  rcases exists_ne v with ⟨w, hw⟩
  obtain ⟨p⟩ := hTree.connected v w
  cases p with
  | nil => exact (hw rfl).elim
  | @cons _ u _ hadj _ =>
    rw [← card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨u, by rw [mem_neighborFinset]; exact hadj⟩

private lemma exists_tree_markov_dist.{u, v} {Ω : Type v} [Fintype Ω] [DecidableEq Ω]
    (p : Ω → Ω → ℝ) (hpSym : ∀ a b, p a b = p b a) (hpNonneg : ∀ a b, 0 ≤ p a b)
    (hpSum : ∑ a : Ω, ∑ b : Ω, p a b = 1) :
    ∀ (n : ℕ) {V : Type u} [Fintype V] [DecidableEq V]
      (T : SimpleGraph V) [DecidableRel T.Adj],
      Fintype.card V = n → T.IsTree →
      ∃ P : (V → Ω) → ℝ,
        (∀ x, 0 ≤ P x) ∧
        (∑ x : V → Ω, P x = 1) ∧
        (∀ v : V, ∀ a : Ω,
          ∑ x ∈ Finset.univ.filter (fun x : V → Ω => x v = a), P x = ∑ b : Ω, p a b) ∧
        (∀ x : V → Ω, 0 < P x →
          (∀ v : V, 0 < ∑ b : Ω, p (x v) b) ∧
          P x * (∏ v : V, (∑ b : Ω, p (x v) b) ^ T.degree v) =
            (∏ v : V, ∑ b : Ω, p (x v) b) *
              (∏ e ∈ T.edgeFinset, matEvalEdge p hpSym x e)) := by
  let q : Ω → ℝ := fun a => ∑ b : Ω, p a b
  have hq_nonneg : ∀ a, 0 ≤ q a := fun a => Finset.sum_nonneg fun b _ => hpNonneg a b
  have hq_sum : ∑ a : Ω, q a = 1 := hpSum
  have hp_eq_zero_of_q_eq_zero : ∀ a b, q a = 0 → p a b = 0 := by
    intro a b hqa
    have hle : p a b ≤ q a :=
      Finset.single_le_sum (f := fun b' => p a b') (fun b' _ => hpNonneg a b') (Finset.mem_univ b)
    linarith [hpNonneg a b]
  have hq_pos_of_p_pos : ∀ a b, 0 < p a b → 0 < q a ∧ 0 < q b := by
    intro a b hpab
    constructor
    · exact lt_of_lt_of_le hpab
        (Finset.single_le_sum (f := fun b' => p a b') (fun b' _ => hpNonneg a b') (Finset.mem_univ b))
    · have hpba : 0 < p b a := by rwa [hpSym]
      exact lt_of_lt_of_le hpba
        (Finset.single_le_sum (f := fun b' => p b b') (fun b' _ => hpNonneg b b') (Finset.mem_univ a))
  intro n
  induction n with
  | zero =>
    intro V _ _ T _ hcard hTree
    have : Nonempty V := hTree.connected.nonempty
    have hpos : 0 < Fintype.card V := Fintype.card_pos
    omega
  | succ n ih =>
    intro V _ _ T _ hcard hTree
    rcases n with _ | n
    · -- Base case: `Fintype.card V = 1`.
      have hSub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      have hNE : Nonempty V := hTree.connected.nonempty
      obtain ⟨r⟩ := hNE
      refine ⟨fun x => q (x r), ?_, ?_, ?_, ?_⟩
      · intro x; exact hq_nonneg (x r)
      · let e : (V → Ω) ≃ Ω :=
          { toFun := fun x => x r
            invFun := fun a _ => a
            left_inv := fun x => by ext v; rw [Subsingleton.elim v r]
            right_inv := fun _ => rfl }
        rw [Fintype.sum_equiv e (fun x => q (x r)) q (fun _ => rfl)]
        exact hq_sum
      · intro v a
        have hvr : v = r := Subsingleton.elim v r
        subst hvr
        have hfilt : Finset.univ.filter (fun x : V → Ω => x v = a) = {fun _ => a} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hx
            ext w
            rw [Subsingleton.elim w v, hx]
          · rintro rfl; rfl
        rw [hfilt, Finset.sum_singleton]
      · intro x hPx
        have hdeg0 : ∀ v : V, T.degree v = 0 := by
          intro v
          rw [← card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro w hw
          rw [mem_neighborFinset] at hw
          exact T.ne_of_adj hw (Subsingleton.elim v w)
        have hE : T.edgeFinset = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro e he
          rw [mem_edgeFinset] at he
          induction e with
          | h u w =>
            rw [mem_edgeSet] at he
            exact T.ne_of_adj he (Subsingleton.elim u w)
        refine ⟨fun v => by rw [Subsingleton.elim v r]; exact hPx, ?_⟩
        rw [hE, Finset.prod_empty, mul_one]
        simp only [hdeg0, pow_zero, Finset.prod_const_one, mul_one]
        have huniv : (Finset.univ : Finset V) = {r} := by
          ext v; simp [Subsingleton.elim v r]
        rw [huniv, Finset.prod_singleton]
    · -- Inductive step: `Fintype.card V = n + 2 ≥ 2`.
      have hNontriv : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨ℓ, hdegℓ⟩ := hTree.exists_vert_degree_one_of_nontrivial
      have hcard_nb : (T.neighborFinset ℓ).card = 1 := by
        rw [card_neighborFinset_eq_degree]; exact hdegℓ
      obtain ⟨u, hu_nb⟩ := Finset.card_eq_one.mp hcard_nb
      have hadj_ℓu : T.Adj ℓ u := by
        have : u ∈ T.neighborFinset ℓ := by rw [hu_nb]; exact Finset.mem_singleton_self u
        rwa [mem_neighborFinset] at this
      have hu_ne : u ≠ ℓ := hadj_ℓu.ne'
      have hℓ_adj_iff : ∀ w : V, T.Adj ℓ w ↔ w = u := by
        intro w
        rw [← mem_neighborFinset, hu_nb, Finset.mem_singleton]
      -- Induce `T'` on `V' := {v : V // v ≠ ℓ}`.
      let V' := {v : V // v ≠ ℓ}
      let T' : SimpleGraph V' := T.induce {v : V | v ≠ ℓ}
      have hTree' : T'.IsTree := isTree_induce_ne_leaf T hTree hdegℓ hNontriv
      have hcard' : Fintype.card V' = n + 1 := by
        have h1 : Fintype.card V' = Fintype.card V - 1 := by
          rw [Fintype.card_subtype_compl, Fintype.card_unique (α := {x : V // x = ℓ})]
        omega
      obtain ⟨P', hP'_nonneg, hP'_sum, hP'_marg, hP'_prod⟩ := ih T' hcard' hTree'
      let u' : V' := ⟨u, hu_ne⟩
      have hP'_zero : ∀ x' : V' → Ω, q (x' u') = 0 → P' x' = 0 := by
        intro x' hq0
        have hle : P' x' ≤ ∑ f ∈ Finset.univ.filter (fun f : V' → Ω => f u' = x' u'), P' f :=
          Finset.single_le_sum (f := P') (fun f _ => hP'_nonneg f)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
        rw [hP'_marg u' (x' u')] at hle
        linarith [hP'_nonneg x']
      -- Define `P` by extending `P'` from `V'` to `V` via the transition kernel `p(x u, x ℓ) / q(x u)`.
      let P : (V → Ω) → ℝ := fun x =>
        if q (x u) = 0 then 0 else P' (fun v' : V' => x v'.1) * (p (x u) (x ℓ) / q (x u))
      let eSplit : (V → Ω) ≃ (V' → Ω) × Ω :=
        { toFun := fun x => (fun v' => x v'.1, x ℓ)
          invFun := fun r v => if h : v = ℓ then r.2 else r.1 ⟨v, h⟩
          left_inv := fun x => by
            ext v
            by_cases hv : v = ℓ
            · simp [hv]
            · simp [hv]
          right_inv := fun ⟨x', y⟩ => by
            ext v'
            · simp [v'.2]
            · simp }
      -- Marginal over `x ℓ`: for every `x'`, `∑ y : Ω, P (eSplit.symm (x', y)) = P' x'`.
      have hsum_leaf : ∀ x' : V' → Ω, ∑ y : Ω, P (eSplit.symm (x', y)) = P' x' := by
        intro x'
        have hu_val : ∀ y : Ω, eSplit.symm (x', y) u = x' u' := fun y => by
          simp [eSplit, hu_ne, u']
        have hℓ_val : ∀ y : Ω, eSplit.symm (x', y) ℓ = y := fun y => by
          simp [eSplit]
        have hrest_val : ∀ y : Ω, (fun v' : V' => eSplit.symm (x', y) v'.1) = x' := fun y => by
          funext v'
          simp [eSplit, v'.2]
        by_cases hq0 : q (x' u') = 0
        · simp only [P, hu_val, hq0, ↓reduceIte, Finset.sum_const_zero]
          exact (hP'_zero x' hq0).symm
        · simp only [P, hu_val, hℓ_val, hrest_val, hq0, ↓reduceIte]
          rw [← Finset.mul_sum, ← Finset.sum_div]
          change P' x' * (q (x' u') / q (x' u')) = P' x'
          rw [div_self hq0, mul_one]
      refine ⟨P, ?_, ?_, ?_, ?_⟩
      · -- (1) Nonnegativity.
        intro x
        dsimp only [P]
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (hP'_nonneg _) (div_nonneg (hpNonneg _ _) (hq_nonneg _))
      · -- (2) Total probability = 1.
        rw [← Fintype.sum_equiv eSplit.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
        simp_rw [hsum_leaf]
        exact hP'_sum
      · -- (3) Vertex marginals = `q`.
        intro v a
        by_cases hv : v = ℓ
        · subst v
          -- Group by `x' : V' → Ω`, then by `b = x' u'`.
          let eFilt : {x : V → Ω // x ℓ = a} ≃ (V' → Ω) :=
            { toFun := fun x v' => x.1 v'.1
              invFun := fun x' => ⟨eSplit.symm (x', a), by simp [eSplit]⟩
              left_inv := fun ⟨x, hx⟩ => by
                ext w
                by_cases hw : w = ℓ
                · simp [eSplit, hw, hx]
                · simp [eSplit, hw]
              right_inv := fun x' => by
                funext v'
                simp [eSplit, v'.2] }
          have h1 : ∑ x ∈ Finset.univ.filter (fun x : V → Ω => x ℓ = a), P x =
              ∑ x' : V' → Ω, P (eSplit.symm (x', a)) := by
            rw [← Finset.sum_coe_sort (Finset.univ.filter (fun x : V → Ω => x ℓ = a))]
            let e1 : ↥(Finset.univ.filter (fun x : V → Ω => x ℓ = a)) ≃ (V' → Ω) :=
              (Equiv.subtypeEquivRight (by simp)).trans eFilt
            refine Fintype.sum_equiv e1 _ _ ?_
            intro ⟨x, hx⟩
            have hx' : x ℓ = a := by simpa using hx
            have heq : eSplit.symm (e1 ⟨x, hx⟩, a) = x := by
              ext w
              by_cases hw : w = ℓ
              · simp [eSplit, hw, hx']
              · simp [eSplit, e1, eFilt, hw]
            rw [heq]
          rw [h1]
          -- Partition `x' : V' → Ω` by `b = x' u'`.
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun x' : V' → Ω => x' u')
            (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
          have hfib : ∀ b : Ω,
              ∑ x' ∈ Finset.univ.filter (fun x' : V' → Ω => x' u' = b),
                P (eSplit.symm (x', a)) = p b a := by
            intro b
            have hterm : ∀ x' ∈ Finset.univ.filter (fun x' : V' → Ω => x' u' = b),
                P (eSplit.symm (x', a)) =
                  if q b = 0 then 0 else P' x' * (p b a / q b) := by
              intro x' hx'
              have hxb : x' u' = b := (Finset.mem_filter.mp hx').2
              have hu_v : eSplit.symm (x', a) u = b := by simp [eSplit, hu_ne, u', hxb]
              have hℓ_v : eSplit.symm (x', a) ℓ = a := by simp [eSplit]
              have hrest_v : (fun v' : V' => eSplit.symm (x', a) v'.1) = x' := by
                funext v'; simp [eSplit, v'.2]
              simp only [P, hu_v, hℓ_v, hrest_v]
            rw [Finset.sum_congr rfl hterm]
            by_cases hqb : q b = 0
            · simp only [hqb, ↓reduceIte, Finset.sum_const_zero]
              exact (hp_eq_zero_of_q_eq_zero b a hqb).symm
            · simp only [hqb, ↓reduceIte]
              rw [← Finset.sum_mul, hP'_marg u' b]
              change q b * (p b a / q b) = p b a
              exact mul_div_cancel₀ _ hqb
          simp_rw [hfib, hpSym _ a]
        · -- `v ≠ ℓ`, so `v = v'.1`: sum over `x ℓ` first to get `P' x'`, then apply `hP'_marg`.
          let v' : V' := ⟨v, hv⟩
          have h1 : ∑ x ∈ Finset.univ.filter (fun x : V → Ω => x v = a), P x =
              ∑ x' ∈ Finset.univ.filter (fun x' : V' → Ω => x' v' = a),
                ∑ y : Ω, P (eSplit.symm (x', y)) := by
            rw [← Finset.sum_product']
            symm
            refine Finset.sum_bij (fun r _ => eSplit.symm r) ?_ ?_ ?_ ?_
            · rintro ⟨x', y⟩ hr
              simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
              simp [eSplit, hv, v', hr]
            · rintro r₁ _ r₂ _ h
              exact eSplit.symm.injective h
            · intro x hx
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
              refine ⟨eSplit x, ?_, eSplit.symm_apply_apply x⟩
              simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
              exact hx
            · intro _ _; rfl
          rw [h1]
          simp_rw [hsum_leaf]
          exact hP'_marg v' a
      · -- (4) Product formula for `0 < P x`.
        intro x hPx
        have hqu_ne : q (x u) ≠ 0 := by
          intro hq0
          simp only [P, hq0, ↓reduceIte, lt_self_iff_false] at hPx
        simp only [P, hqu_ne, ↓reduceIte] at hPx
        have hqu_pos : 0 < q (x u) := lt_of_le_of_ne (hq_nonneg _) (Ne.symm hqu_ne)
        let x' : V' → Ω := fun v' => x v'.1
        have hP'x_pos : 0 < P' x' := by
          by_contra hle
          push Not at hle
          have h0 : P' x' = 0 := le_antisymm hle (hP'_nonneg x')
          rw [h0, zero_mul] at hPx
          exact lt_irrefl _ hPx
        have hp_pos : 0 < p (x u) (x ℓ) := by
          by_contra hle
          push Not at hle
          have h0 : p (x u) (x ℓ) = 0 := le_antisymm hle (hpNonneg _ _)
          rw [h0, zero_div, mul_zero] at hPx
          exact lt_irrefl _ hPx
        obtain ⟨hq_pos', hprod'⟩ := hP'_prod x' hP'x_pos
        have hqℓ_pos : 0 < q (x ℓ) := (hq_pos_of_p_pos _ _ hp_pos).2
        refine ⟨?_, ?_⟩
        · intro v
          by_cases hv : v = ℓ
          · subst hv; exact hqℓ_pos
          · exact hq_pos' ⟨v, hv⟩
        · -- Relate degrees and edges of `T` and `T'`.
          have hdeg_u : T.degree u = T'.degree u' + 1 := by
            rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
            have hnb : T.neighborFinset u =
                insert ℓ ((T'.neighborFinset u').map ⟨Subtype.val, Subtype.val_injective⟩) := by
              ext w
              simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_map,
                Function.Embedding.coeFn_mk]
              by_cases hw : w = ℓ
              · subst hw
                simp [hadj_ℓu.symm]
              · constructor
                · intro hadj
                  right
                  exact ⟨⟨w, hw⟩, hadj, rfl⟩
                · rintro (rfl | ⟨⟨w', hw'⟩, hadj, rfl⟩)
                  · exact (hw rfl).elim
                  · exact hadj
            have hnotmem : ℓ ∉ (T'.neighborFinset u').map ⟨Subtype.val, Subtype.val_injective⟩ := by
              simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
              intro w' _
              exact w'.2
            rw [hnb, Finset.card_insert_of_notMem hnotmem, Finset.card_map]
          have hdeg_other : ∀ v' : V', v' ≠ u' → T.degree v'.1 = T'.degree v' := by
            intro v' hv'
            rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
            have hnb : T.neighborFinset v'.1 =
                (T'.neighborFinset v').map ⟨Subtype.val, Subtype.val_injective⟩ := by
              ext w
              simp only [mem_neighborFinset, Finset.mem_map, Function.Embedding.coeFn_mk]
              constructor
              · intro hadj
                have hw : w ≠ ℓ := by
                  rintro rfl
                  have hv_eq : v'.1 = u := (hℓ_adj_iff v'.1).mp hadj.symm
                  exact hv' (Subtype.ext hv_eq)
                exact ⟨⟨w, hw⟩, hadj, rfl⟩
              · rintro ⟨w', hadj, rfl⟩
                exact hadj
            rw [hnb, Finset.card_map]
          -- Split `∏ v : V` into `ℓ` and `V'`.
          have hprod_deg : ∏ v : V, q (x v) ^ T.degree v =
              q (x ℓ) * q (x u) * ∏ v' : V', q (x' v') ^ T'.degree v' := by
            have hsplit : ∏ v : V, q (x v) ^ T.degree v =
                q (x ℓ) ^ T.degree ℓ * ∏ v' : V', q (x v'.1) ^ T.degree v'.1 := by
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ℓ)]
              congr 1
              refine Finset.prod_bij (fun v hv => ⟨v, (Finset.mem_erase.mp hv).1⟩) ?_ ?_ ?_ ?_
              · intro _ _; exact Finset.mem_univ _
              · intro a _ b _ h; exact congrArg Subtype.val h
              · intro v' _; exact ⟨v'.1, Finset.mem_erase.mpr ⟨v'.2, Finset.mem_univ _⟩, rfl⟩
              · intro _ _; rfl
            rw [hsplit, hdegℓ, pow_one]
            rw [← Finset.mul_prod_erase Finset.univ (fun v' : V' => q (x v'.1) ^ T.degree v'.1)
              (Finset.mem_univ u')]
            rw [← Finset.mul_prod_erase Finset.univ (fun v' : V' => q (x' v') ^ T'.degree v')
              (Finset.mem_univ u')]
            have herase :
                ∏ v' ∈ Finset.univ.erase u', q (x v'.1) ^ T.degree v'.1 =
                  ∏ v' ∈ Finset.univ.erase u', q (x' v') ^ T'.degree v' := by
              refine Finset.prod_congr rfl fun v' hv' => ?_
              rw [hdeg_other v' (Finset.mem_erase.mp hv').1]
            rw [herase, hdeg_u, pow_succ]
            dsimp only [u', x']
            ring
          have hprod_q : ∏ v : V, q (x v) = q (x ℓ) * ∏ v' : V', q (x' v') := by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ℓ)]
            congr 1
            refine Finset.prod_bij (fun v hv => ⟨v, (Finset.mem_erase.mp hv).1⟩) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro a _ b _ h; exact congrArg Subtype.val h
            · intro v' _; exact ⟨v'.1, Finset.mem_erase.mpr ⟨v'.2, Finset.mem_univ _⟩, rfl⟩
            · intro _ _; rfl
          -- Split `T.edgeFinset` into `s(u, ℓ)` and `T'.edgeFinset`.
          let embE : Sym2 V' ↪ Sym2 V :=
            ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
          have hedge : T.edgeFinset = insert s(u, ℓ) (T'.edgeFinset.map embE) := by
            ext e
            induction e with
            | h a b =>
              simp only [mem_edgeFinset, mem_edgeSet, Finset.mem_insert, Finset.mem_map]
              constructor
              · intro hab
                by_cases ha : a = ℓ
                · subst ha
                  left
                  have hb : b = u := (hℓ_adj_iff b).mp hab
                  subst hb
                  exact Sym2.eq_swap
                · by_cases hb : b = ℓ
                  · subst hb
                    left
                    have ha' : a = u := (hℓ_adj_iff a).mp hab.symm
                    subst ha'
                    rfl
                  · right
                    exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩), hab, rfl⟩
              · rintro (heq | ⟨e', he', hmap⟩)
                · rw [Sym2.eq_iff] at heq
                  rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact hadj_ℓu.symm
                  · exact hadj_ℓu
                · induction e' with
                  | h a' b' =>
                    change s(a'.1, b'.1) = s(a, b) at hmap
                    rw [Sym2.eq_iff] at hmap
                    rcases hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                    · exact he'
                    · exact he'.symm
          have hnotmem_e : s(u, ℓ) ∉ T'.edgeFinset.map embE := by
            simp only [Finset.mem_map, not_exists, not_and]
            intro e' _ hmap
            induction e' with
            | h a' b' =>
              change s(a'.1, b'.1) = s(u, ℓ) at hmap
              rw [Sym2.eq_iff] at hmap
              rcases hmap with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact b'.2 h2
              · exact a'.2 h1
          have hprod_e : ∏ e ∈ T.edgeFinset, matEvalEdge p hpSym x e =
              p (x u) (x ℓ) * ∏ e' ∈ T'.edgeFinset, matEvalEdge p hpSym x' e' := by
            rw [hedge, Finset.prod_insert hnotmem_e, Finset.prod_map, matEvalEdge_mk]
            congr 1
            refine Finset.prod_congr rfl fun e' _ => ?_
            induction e' with
            | h a' b' => rfl
          have hPx_eq : P x = P' x' * (p (x u) (x ℓ) / q (x u)) := by
            simp only [P, hqu_ne, ↓reduceIte, x']
          change P x * (∏ v : V, q (x v) ^ T.degree v) =
            (∏ v : V, q (x v)) * (∏ e ∈ T.edgeFinset, matEvalEdge p hpSym x e)
          rw [hPx_eq, hprod_deg, hprod_q, hprod_e]
          have hcancel : (p (x u) (x ℓ) / q (x u)) * q (x u) = p (x u) (x ℓ) :=
            div_mul_cancel₀ _ hqu_ne
          calc P' x' * (p (x u) (x ℓ) / q (x u)) *
                (q (x ℓ) * q (x u) * ∏ v' : V', q (x' v') ^ T'.degree v')
              = ((p (x u) (x ℓ) / q (x u)) * q (x u)) * q (x ℓ) *
                  (P' x' * ∏ v' : V', q (x' v') ^ T'.degree v') := by ring
            _ = p (x u) (x ℓ) * q (x ℓ) *
                  ((∏ v' : V', q (x' v')) * ∏ e' ∈ T'.edgeFinset, matEvalEdge p hpSym x' e') := by
                  rw [hcancel]
                  exact congrArg (p (x u) (x ℓ) * q (x ℓ) * ·) hprod'
            _ = q (x ℓ) * (∏ v' : V', q (x' v')) *
                  (p (x u) (x ℓ) * ∏ e' ∈ T'.edgeFinset, matEvalEdge p hpSym x' e') := by ring

private lemma matSidorenko_tree {V Ω : Type*} [Fintype V] [DecidableEq V]
    [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hTree : T.IsTree)
    (M : Ω → Ω → ℝ) (hSym : ∀ a b, M a b = M b a) (hNonneg : ∀ a b, 0 ≤ M a b) :
    matEdgeDensity M ^ T.edgeFinset.card ≤ matHomDensity T M hSym := by
  by_cases hcard : Fintype.card V ≤ 1
  · have hSub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hcard
    have hE : T.edgeFinset = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      rw [mem_edgeFinset] at he
      induction e with
      | h u v =>
        rw [mem_edgeSet] at he
        exact T.ne_of_adj he (Subsingleton.elim u v)
    rw [hE, Finset.card_empty, pow_zero, matHomDensity_eq_one_of_edgeFinset_empty _ _ _ hE]
  have h2le : 2 ≤ Fintype.card V := by omega
  have hNontriv : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hcardE : T.edgeFinset.card + 1 = Fintype.card V := by
    have h := hTree.card_edgeFinset
    omega
  set m : ℕ := T.edgeFinset.card
  set n : ℕ := Fintype.card Ω
  have hm_pos : 1 ≤ m := by omega
  have hn_pos : 0 < n := Fintype.card_pos
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  set S : ℝ := ∑ a : Ω, ∑ b : Ω, M a b
  have hS_nonneg : 0 ≤ S :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hNonneg a b
  rcases eq_or_lt_of_le hS_nonneg with hS0 | hS_pos
  · have hED0 : matEdgeDensity M = 0 := by
      unfold matEdgeDensity
      change S / (Fintype.card Ω : ℝ) ^ 2 = 0
      rw [← hS0, zero_div]
    rw [hED0, zero_pow (by omega : m ≠ 0)]
    exact matHomDensity_nonneg T M hSym hNonneg
  -- Normalize `p a b := M a b / S`, `q a := ∑ b, p a b`.
  let p : Ω → Ω → ℝ := fun a b => M a b / S
  have hpSym : ∀ a b, p a b = p b a := fun a b => by simp only [p, hSym]
  have hpNonneg : ∀ a b, 0 ≤ p a b := fun a b => div_nonneg (hNonneg a b) hS_pos.le
  have hpSum : ∑ a : Ω, ∑ b : Ω, p a b = 1 := by
    simp only [p, ← Finset.sum_div]
    exact div_self hS_pos.ne'
  let q : Ω → ℝ := fun a => ∑ b : Ω, p a b
  have hq_nonneg : ∀ a, 0 ≤ q a := fun a => Finset.sum_nonneg fun b _ => hpNonneg a b
  have hq_sum : ∑ a : Ω, q a = 1 := hpSum
  -- Obtain the Markov tree probability distribution `P : (V → Ω) → ℝ`.
  obtain ⟨P, hP_nonneg, hP_sum, hP_marg, hP_prod⟩ :=
    exists_tree_markov_dist p hpSym hpNonneg hpSum (Fintype.card V) T rfl hTree
  -- Every vertex in `T` has degree ≥ 1.
  have hdeg_pos : ∀ v : V, 1 ≤ T.degree v := fun v => degree_pos_of_isTree_nontrivial T hTree v
  let Supp : Finset (V → Ω) := Finset.univ.filter (fun x => 0 < P x)
  let QSupp : Finset Ω := Finset.univ.filter (fun a => 0 < q a)
  have hSupp_sum : ∑ x ∈ Supp, P x = 1 := by
    rw [← hP_sum]
    refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
    simp only [Supp, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx
    exact le_antisymm hx (hP_nonneg x)
  have hQSupp_sum : ∑ a ∈ QSupp, q a = 1 := by
    rw [← hq_sum]
    refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha => ?_
    simp only [QSupp, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at ha
    exact le_antisymm ha (hq_nonneg a)
  -- For `x ∈ Supp`, `∏ e, p(x_e) = P x * exp (∑ v, (deg v - 1) * log (q (x v)))`.
  let g : (V → Ω) → ℝ := fun x => ∑ v : V, ((T.degree v - 1 : ℕ) : ℝ) * Real.log (q (x v))
  have hSupp_eq : ∀ x ∈ Supp,
      ∏ e ∈ T.edgeFinset, matEvalEdge p hpSym x e = P x * Real.exp (g x) := by
    intro x hx
    have hPx : 0 < P x := (Finset.mem_filter.mp hx).2
    obtain ⟨hq_pos, hprod⟩ := hP_prod x hPx
    have hq_prod_pos : 0 < ∏ v : V, q (x v) := Finset.prod_pos fun v _ => hq_pos v
    have hdeg_split : ∏ v : V, q (x v) ^ T.degree v =
        (∏ v : V, q (x v)) * ∏ v : V, q (x v) ^ (T.degree v - 1) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun v _ => ?_
      have hd : T.degree v = (T.degree v - 1) + 1 := by have := hdeg_pos v; omega
      conv_lhs => rw [hd, pow_succ, mul_comm]
    have h1 : ∏ e ∈ T.edgeFinset, matEvalEdge p hpSym x e =
        P x * ∏ v : V, q (x v) ^ (T.degree v - 1) := by
      apply mul_left_cancel₀ hq_prod_pos.ne'
      rw [← hprod, hdeg_split]
      ring
    rw [h1]
    congr 1
    simp only [g, Real.exp_sum]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [Real.exp_nat_mul, Real.exp_log (hq_pos v)]
  -- Jensen inequality for `Real.exp` on `Supp` with weights `P`:
  have hjensen1 : Real.exp (∑ x ∈ Supp, P x * g x) ≤ matHomSum T p hpSym := by
    have hconv := convexOn_exp.map_sum_le (t := Supp) (w := P) (p := g)
      (fun x _ => hP_nonneg x) hSupp_sum (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul] at hconv
    calc Real.exp (∑ x ∈ Supp, P x * g x)
        ≤ ∑ x ∈ Supp, P x * Real.exp (g x) := hconv
      _ = ∑ x ∈ Supp, ∏ e ∈ T.edgeFinset, matEvalEdge p hpSym x e := by
          refine Finset.sum_congr rfl fun x hx => (hSupp_eq x hx).symm
      _ ≤ ∑ x : V → Ω, ∏ e ∈ T.edgeFinset, matEvalEdge p hpSym x e :=
          Finset.sum_le_univ_sum_of_nonneg fun x =>
            Finset.prod_nonneg fun e _ => matEvalEdge_nonneg p hpSym hpNonneg x e
  -- Marginal evaluation: for each `v : V`, `∑ x ∈ Supp, P x * log (q (x v)) = ∑ a ∈ QSupp, q a * log (q a)`.
  have hmarg_log : ∀ v : V,
      ∑ x ∈ Supp, P x * Real.log (q (x v)) = ∑ a ∈ QSupp, q a * Real.log (q a) := by
    intro v
    have hmaps : ∀ x ∈ Supp, x v ∈ QSupp := by
      intro x hx
      have hPx : 0 < P x := (Finset.mem_filter.mp hx).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hP_prod x hPx).1 v⟩
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : V → Ω => x v) hmaps]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hterm : ∀ x ∈ Supp.filter (fun x : V → Ω => x v = a),
        P x * Real.log (q (x v)) = P x * Real.log (q a) := fun x hx => by
      rw [(Finset.mem_filter.mp hx).2]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    congr 1
    have hsub : Supp.filter (fun x : V → Ω => x v = a) ⊆
        Finset.univ.filter (fun x : V → Ω => x v = a) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hx.2
    change ∑ x ∈ Supp.filter (fun x : V → Ω => x v = a), P x = ∑ b : Ω, p a b
    rw [← hP_marg v a]
    refine Finset.sum_subset hsub fun x hx hnot => ?_
    simp only [Supp, Finset.mem_filter, Finset.mem_univ, true_and] at hx hnot
    have hle : P x ≤ 0 := by
      by_contra hpos
      push Not at hpos
      exact hnot ⟨hpos, hx⟩
    exact le_antisymm hle (hP_nonneg x)
  -- Sum of `(T.degree v - 1)` equals `Fintype.card V - 2`.
  have hsum_deg_sub : (∑ v : V, ((T.degree v - 1 : ℕ) : ℝ)) = ((Fintype.card V - 2 : ℕ) : ℝ) := by
    have hnat : ∑ v : V, (T.degree v - 1) = Fintype.card V - 2 := by
      have hadd : (∑ v : V, (T.degree v - 1)) + Fintype.card V = ∑ v : V, T.degree v := by
        calc (∑ v : V, (T.degree v - 1)) + Fintype.card V
            = (∑ v : V, (T.degree v - 1)) + ∑ _v : V, 1 := by simp
          _ = ∑ v : V, ((T.degree v - 1) + 1) := by rw [← Finset.sum_add_distrib]
          _ = ∑ v : V, T.degree v := by
              refine Finset.sum_congr rfl fun v _ => ?_
              have := hdeg_pos v; omega
      have hhand := T.sum_degrees_eq_twice_card_edges
      omega
    exact_mod_cast hnat
  -- Compute `∑ x ∈ Supp, P x * g x`.
  have hexp_arg : ∑ x ∈ Supp, P x * g x =
      ((Fintype.card V - 2 : ℕ) : ℝ) * ∑ a ∈ QSupp, q a * Real.log (q a) := by
    conv_lhs => simp only [g, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ v : V,
        ∑ x ∈ Supp, P x * (((T.degree v - 1 : ℕ) : ℝ) * Real.log (q (x v))) =
          ((T.degree v - 1 : ℕ) : ℝ) * ∑ a ∈ QSupp, q a * Real.log (q a) := by
      intro v
      rw [← hmarg_log v, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    simp_rw [hinner]
    rw [← Finset.sum_mul, hsum_deg_sub]
  -- Entropy bound: `- Real.log n ≤ ∑ a ∈ QSupp, q a * Real.log (q a)`.
  have hentropy : - Real.log (n : ℝ) ≤ ∑ a ∈ QSupp, q a * Real.log (q a) := by
    have hconv := convexOn_exp.map_sum_le (t := QSupp) (w := q) (p := fun a => - Real.log (q a))
      (fun a _ => hq_nonneg a) hQSupp_sum (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul] at hconv
    have hRHS : ∑ a ∈ QSupp, q a * Real.exp (- Real.log (q a)) = (QSupp.card : ℝ) := by
      have h1 : ∀ a ∈ QSupp, q a * Real.exp (- Real.log (q a)) = 1 := by
        intro a ha
        have hqa : 0 < q a := (Finset.mem_filter.mp ha).2
        rw [Real.exp_neg, Real.exp_log hqa, mul_inv_cancel₀ hqa.ne']
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard_le : (QSupp.card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Finset.card_le_univ QSupp)
    have hexp_le : Real.exp (∑ a ∈ QSupp, q a * (- Real.log (q a))) ≤ (n : ℝ) :=
      hconv.trans (by linarith [hRHS, hcard_le])
    have hlog_le : ∑ a ∈ QSupp, q a * (- Real.log (q a)) ≤ Real.log (n : ℝ) :=
      (Real.le_log_iff_exp_le hnR).mpr hexp_le
    have hneg : ∑ a ∈ QSupp, q a * (- Real.log (q a)) = - ∑ a ∈ QSupp, q a * Real.log (q a) := by
      simp only [mul_neg, Finset.sum_neg_distrib]
    linarith
  -- Combine Jensen and entropy bound: `((n : ℝ) ^ (|V| - 2))⁻¹ ≤ matHomSum T p hpSym`.
  have hlower_p : ((n : ℝ) ^ (Fintype.card V - 2))⁻¹ ≤ matHomSum T p hpSym := by
    have h1 : -(((Fintype.card V - 2 : ℕ) : ℝ) * Real.log (n : ℝ)) ≤ ∑ x ∈ Supp, P x * g x := by
      rw [hexp_arg]
      have hmul := mul_le_mul_of_nonneg_left hentropy
        (Nat.cast_nonneg (Fintype.card V - 2))
      linarith
    have h2 : Real.exp (-(((Fintype.card V - 2 : ℕ) : ℝ) * Real.log (n : ℝ))) ≤
        matHomSum T p hpSym :=
      (Real.exp_le_exp.mpr h1).trans hjensen1
    rwa [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hnR] at h2
  -- Relate `matHomSum T p hpSym` back to `matHomSum T M hSym / S ^ m`.
  have hscale : matHomSum T p hpSym = matHomSum T M hSym / S ^ m := by
    unfold matHomSum
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hprod_div : ∏ e ∈ T.edgeFinset, matEvalEdge p hpSym x e =
        ∏ e ∈ T.edgeFinset, (matEvalEdge M hSym x e / S) := by
      refine Finset.prod_congr rfl fun e _ => ?_
      induction e with
      | h u v => rfl
    rw [hprod_div, Finset.prod_div_distrib, Finset.prod_const]
  rw [hscale] at hlower_p
  -- Clear denominators to conclude `(S / n^2)^m ≤ matHomSum T M / n^|V|`.
  unfold matEdgeDensity matHomDensity
  rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  rw [le_div_iff₀ (by positivity)] at hlower_p
  -- hlower_p : ((n : ℝ) ^ (|V| - 2))⁻¹ * S ^ m ≤ matHomSum T M
  have hSm : S ^ m ≤ matHomSum T M hSym * (n : ℝ) ^ (Fintype.card V - 2) := by
    have hmul := mul_le_mul_of_nonneg_left hlower_p (by positivity : 0 ≤ (n : ℝ) ^ (Fintype.card V - 2))
    rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at hmul
    linarith [hmul]
  have hexp : (n : ℝ) ^ (Fintype.card V - 2) * (n : ℝ) ^ Fintype.card V = ((n : ℝ) ^ 2) ^ m := by
    rw [← pow_add, ← pow_mul]
    congr 1
    omega
  calc S ^ m * (n : ℝ) ^ Fintype.card V
      ≤ (matHomSum T M hSym * (n : ℝ) ^ (Fintype.card V - 2)) * (n : ℝ) ^ Fintype.card V :=
        mul_le_mul_of_nonneg_right hSm (by positivity)
    _ = matHomSum T M hSym * ((n : ℝ) ^ (Fintype.card V - 2) * (n : ℝ) ^ Fintype.card V) := by ring
    _ = matHomSum T M hSym * ((n : ℝ) ^ 2) ^ m := by rw [hexp]

/-! ### Section 5: Step-graphon L¹ approximation and transfer from matrices to graphons -/

section GraphonApprox

open MeasureTheory MeasureTheory.Measure

private lemma measurePreserving_pair_eval {V : Type*} [Fintype V] [DecidableEq V]
    {u v : V} (huv : u ≠ v) :
    MeasurePreserving (fun x : V → UnitInterval => (x u, x v))
      (Measure.pi fun _ : V => (volume : Measure UnitInterval))
      ((volume : Measure UnitInterval).prod (volume : Measure UnitInterval)) := by
  let Rest := {w : V // w ≠ u ∧ w ≠ v}
  let e : V ≃ Fin 2 ⊕ Rest :=
    { toFun := fun w =>
        if hu : w = u then Sum.inl 0
        else if hv : w = v then Sum.inl 1
        else Sum.inr ⟨w, hu, hv⟩
      invFun := fun s =>
        match s with
        | Sum.inl 0 => u
        | Sum.inl 1 => v
        | Sum.inr w => w.1
      left_inv := fun w => by
        by_cases hu : w = u
        · simp [hu]
        · by_cases hv : w = v
          · simp [hv, huv.symm]
          · simp [hu, hv]
      right_inv := fun s => by
        cases s with
        | inl i =>
          fin_cases i
          · simp
          · simp [huv.symm]
        | inr w =>
          simp [w.2.1, w.2.2] }
  have h1 : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Fin 2 ⊕ Rest => UnitInterval) e)
      (Measure.pi fun _ : V => (volume : Measure UnitInterval))
      (Measure.pi fun _ : Fin 2 ⊕ Rest => (volume : Measure UnitInterval)) :=
    measurePreserving_piCongrLeft (fun _ : Fin 2 ⊕ Rest => (volume : Measure UnitInterval)) e
  have h2 : MeasurePreserving
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 2 ⊕ Rest => UnitInterval))
      (Measure.pi fun _ : Fin 2 ⊕ Rest => (volume : Measure UnitInterval))
      ((Measure.pi fun _ : Fin 2 => (volume : Measure UnitInterval)).prod
        (Measure.pi fun _ : Rest => (volume : Measure UnitInterval))) :=
    measurePreserving_sumPiEquivProdPi (fun _ : Fin 2 ⊕ Rest => (volume : Measure UnitInterval))
  have h3 : MeasurePreserving Prod.fst
      ((Measure.pi fun _ : Fin 2 => (volume : Measure UnitInterval)).prod
        (Measure.pi fun _ : Rest => (volume : Measure UnitInterval)))
      (Measure.pi fun _ : Fin 2 => (volume : Measure UnitInterval)) :=
    measurePreserving_fst
  have h4 : MeasurePreserving
      (MeasurableEquiv.finTwoArrow (α := UnitInterval))
      (Measure.pi fun _ : Fin 2 => (volume : Measure UnitInterval))
      ((volume : Measure UnitInterval).prod (volume : Measure UnitInterval)) :=
    measurePreserving_finTwoArrow (volume : Measure UnitInterval)
  have hcomp := ((h4.comp h3).comp h2).comp h1
  have hfun :
      (fun x : V → UnitInterval => (x u, x v)) =
        (MeasurableEquiv.finTwoArrow (α := UnitInterval)) ∘ Prod.fst ∘
          (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 2 ⊕ Rest => UnitInterval)) ∘
          (MeasurableEquiv.piCongrLeft (fun _ : Fin 2 ⊕ Rest => UnitInterval) e) := by
    funext x
    have h0 : MeasurableEquiv.piCongrLeft (fun _ : Fin 2 ⊕ Rest => UnitInterval) e x (Sum.inl 0) =
        x u := by
      have he0 : e u = Sum.inl 0 := by simp [e]
      rw [← he0]
      exact Equiv.piCongrLeft_apply_apply (fun _ : Fin 2 ⊕ Rest => UnitInterval) e x u
    have h1' : MeasurableEquiv.piCongrLeft (fun _ : Fin 2 ⊕ Rest => UnitInterval) e x (Sum.inl 1) =
        x v := by
      have he1 : e v = Sum.inl 1 := by simp [e, huv.symm]
      rw [← he1]
      exact Equiv.piCongrLeft_apply_apply (fun _ : Fin 2 ⊕ Rest => UnitInterval) e x v
    exact Prod.ext h0.symm h1'.symm
  rw [hfun]
  exact hcomp

private lemma prod_le_one_of_mem_Icc {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℝ)
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    ∏ i ∈ s, a i ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    have h1 : 0 ≤ a i := ha0 i (Finset.mem_insert_self i s)
    have h2 : a i ≤ 1 := ha1 i (Finset.mem_insert_self i s)
    have h3 : 0 ≤ ∏ j ∈ s, a j :=
      Finset.prod_nonneg fun j hj => ha0 j (Finset.mem_insert_of_mem hj)
    have h4 : ∏ j ∈ s, a j ≤ 1 :=
      ih (fun j hj => ha0 j (Finset.mem_insert_of_mem hj))
        (fun j hj => ha1 j (Finset.mem_insert_of_mem hj))
    calc a i * ∏ j ∈ s, a j ≤ 1 * 1 := mul_le_mul h2 h4 h3 zero_le_one
      _ = 1 := one_mul 1

private lemma abs_prod_sub_prod_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (a b : ι → ℝ)
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1)
    (hb0 : ∀ i ∈ s, 0 ≤ b i) (hb1 : ∀ i ∈ s, b i ≤ 1) :
    |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ ∑ i ∈ s, |a i - b i| := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    have hai0 : 0 ≤ a i := ha0 i (Finset.mem_insert_self i s)
    have hai1 : a i ≤ 1 := ha1 i (Finset.mem_insert_self i s)
    have hpb0 : 0 ≤ ∏ j ∈ s, b j := Finset.prod_nonneg fun j hj => hb0 j (Finset.mem_insert_of_mem hj)
    have hpb1 : ∏ j ∈ s, b j ≤ 1 :=
      prod_le_one_of_mem_Icc s b
        (fun j hj => hb0 j (Finset.mem_insert_of_mem hj))
        (fun j hj => hb1 j (Finset.mem_insert_of_mem hj))
    have hih := ih
      (fun j hj => ha0 j (Finset.mem_insert_of_mem hj))
      (fun j hj => ha1 j (Finset.mem_insert_of_mem hj))
      (fun j hj => hb0 j (Finset.mem_insert_of_mem hj))
      (fun j hj => hb1 j (Finset.mem_insert_of_mem hj))
    have hsplit : a i * ∏ j ∈ s, a j - b i * ∏ j ∈ s, b j =
        (a i - b i) * ∏ j ∈ s, b j + a i * (∏ j ∈ s, a j - ∏ j ∈ s, b j) := by ring
    rw [hsplit]
    calc |(a i - b i) * ∏ j ∈ s, b j + a i * (∏ j ∈ s, a j - ∏ j ∈ s, b j)|
        ≤ |(a i - b i) * ∏ j ∈ s, b j| + |a i * (∏ j ∈ s, a j - ∏ j ∈ s, b j)| := abs_add_le _ _
      _ = |a i - b i| * |∏ j ∈ s, b j| + |a i| * |∏ j ∈ s, a j - ∏ j ∈ s, b j| := by
            rw [abs_mul, abs_mul]
      _ ≤ |a i - b i| * 1 + 1 * (∑ j ∈ s, |a j - b j|) := by
            have h1 : |∏ j ∈ s, b j| ≤ 1 := by rwa [abs_of_nonneg hpb0]
            have h2 : |a i| ≤ 1 := by rwa [abs_of_nonneg hai0]
            have h3 : |a i - b i| * |∏ j ∈ s, b j| ≤ |a i - b i| * 1 :=
              mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
            have h4 : |a i| * |∏ j ∈ s, a j - ∏ j ∈ s, b j| ≤ 1 * ∑ j ∈ s, |a j - b j| :=
              mul_le_mul h2 hih (abs_nonneg _) zero_le_one
            linarith
      _ = |a i - b i| + ∑ j ∈ s, |a j - b j| := by ring

private lemma graphon_evalEdge_nonneg {V : Type*} (W : Graphon) (x : V → UnitInterval) (e : Sym2 V) :
    0 ≤ W.evalEdge x e := by
  induction e with
  | h u v => exact (W (x u, x v)).2.1

private lemma graphon_evalEdge_le_one {V : Type*} (W : Graphon) (x : V → UnitInterval) (e : Sym2 V) :
    W.evalEdge x e ≤ 1 := by
  induction e with
  | h u v => exact (W (x u, x v)).2.2

private lemma measurable_graphon_evalEdge {V : Type*} (W : Graphon) (e : Sym2 V) :
    Measurable (fun x : V → UnitInterval => W.evalEdge x e) := by
  induction e with
  | h u v =>
    change Measurable (fun x : V → UnitInterval => (W (x u, x v) : ℝ))
    exact measurable_subtype_coe.comp
      (W.measurable.comp ((measurable_pi_apply u).prodMk (measurable_pi_apply v)))

private lemma measurable_graphonHomIntegrand {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (W : Graphon) :
    Measurable (graphonHomIntegrand H W) := by
  unfold graphonHomIntegrand
  exact Finset.measurable_prod H.edgeFinset fun e _ => measurable_graphon_evalEdge W e

private lemma integrable_graphonHomIntegrand {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (W : Graphon) :
    Integrable (graphonHomIntegrand H W)
      (Measure.pi fun _ : V => (volume : Measure UnitInterval)) := by
  refine Integrable.of_bound (measurable_graphonHomIntegrand H W).aestronglyMeasurable 1 ?_
  filter_upwards with x
  unfold graphonHomIntegrand
  rw [Real.norm_eq_abs, abs_of_nonneg
    (Finset.prod_nonneg fun e _ => graphon_evalEdge_nonneg W x e)]
  exact prod_le_one_of_mem_Icc H.edgeFinset (W.evalEdge x)
    (fun e _ => graphon_evalEdge_nonneg W x e)
    (fun e _ => graphon_evalEdge_le_one W x e)

private lemma abs_graphonHomDensity_sub_le {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (W₁ W₂ : Graphon) :
    |graphonHomDensity H W₁ - graphonHomDensity H W₂| ≤
      (H.edgeFinset.card : ℝ) *
        ∫ p : UnitInterval × UnitInterval, |(W₁ p : ℝ) - (W₂ p : ℝ)| ∂(volume.prod volume) := by
  let μV : Measure (V → UnitInterval) := Measure.pi fun _ : V => (volume : Measure UnitInterval)
  let μ2 : Measure (UnitInterval × UnitInterval) :=
    (volume : Measure UnitInterval).prod (volume : Measure UnitInterval)
  have hint1 : Integrable (graphonHomIntegrand H W₁) μV := integrable_graphonHomIntegrand H W₁
  have hint2 : Integrable (graphonHomIntegrand H W₂) μV := integrable_graphonHomIntegrand H W₂
  have hterm_int : ∀ e ∈ H.edgeFinset,
      Integrable (fun x : V → UnitInterval => |W₁.evalEdge x e - W₂.evalEdge x e|) μV := by
    intro e _
    refine Integrable.of_bound
      (((measurable_graphon_evalEdge W₁ e).sub (measurable_graphon_evalEdge W₂ e)).abs).aestronglyMeasurable
      2 ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_abs]
    have h1 := graphon_evalEdge_nonneg W₁ x e
    have h2 := graphon_evalEdge_le_one W₁ x e
    have h3 := graphon_evalEdge_nonneg W₂ x e
    have h4 := graphon_evalEdge_le_one W₂ x e
    rw [abs_le]
    constructor <;> linarith
  have hterm_eq : ∀ e ∈ H.edgeFinset,
      ∫ x, |W₁.evalEdge x e - W₂.evalEdge x e| ∂μV =
        ∫ p, |(W₁ p : ℝ) - (W₂ p : ℝ)| ∂μ2 := by
    intro e he
    rw [mem_edgeFinset] at he
    induction e with
    | h u v =>
      rw [mem_edgeSet] at he
      have huv : u ≠ v := H.ne_of_adj he
      have hmp := measurePreserving_pair_eval huv
      change ∫ x, |(W₁ (x u, x v) : ℝ) - (W₂ (x u, x v) : ℝ)| ∂μV =
        ∫ p, |(W₁ p : ℝ) - (W₂ p : ℝ)| ∂μ2
      have hf : StronglyMeasurable (fun p : UnitInterval × UnitInterval => |(W₁ p : ℝ) - (W₂ p : ℝ)|) :=
        (((measurable_subtype_coe.comp W₁.measurable).sub
          (measurable_subtype_coe.comp W₂.measurable)).abs).stronglyMeasurable
      symm
      dsimp only [μV, μ2]
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hf.aestronglyMeasurable]
  calc |graphonHomDensity H W₁ - graphonHomDensity H W₂|
      = |∫ x, (graphonHomIntegrand H W₁ x - graphonHomIntegrand H W₂ x) ∂μV| := by
          unfold graphonHomDensity
          rw [integral_sub hint1 hint2]
    _ ≤ ∫ x, |graphonHomIntegrand H W₁ x - graphonHomIntegrand H W₂ x| ∂μV :=
          abs_integral_le_integral_abs
    _ ≤ ∫ x, ∑ e ∈ H.edgeFinset, |W₁.evalEdge x e - W₂.evalEdge x e| ∂μV := by
          refine integral_mono (hint1.sub hint2).abs (integrable_finsetSum _ hterm_int) ?_
          intro x
          exact abs_prod_sub_prod_le H.edgeFinset (W₁.evalEdge x) (W₂.evalEdge x)
            (fun e _ => graphon_evalEdge_nonneg W₁ x e)
            (fun e _ => graphon_evalEdge_le_one W₁ x e)
            (fun e _ => graphon_evalEdge_nonneg W₂ x e)
            (fun e _ => graphon_evalEdge_le_one W₂ x e)
    _ = ∑ e ∈ H.edgeFinset, ∫ x, |W₁.evalEdge x e - W₂.evalEdge x e| ∂μV :=
          integral_finsetSum _ hterm_int
    _ = ∑ _e ∈ H.edgeFinset, ∫ p, |(W₁ p : ℝ) - (W₂ p : ℝ)| ∂μ2 :=
          Finset.sum_congr rfl hterm_eq
    _ = (H.edgeFinset.card : ℝ) * ∫ p, |(W₁ p : ℝ) - (W₂ p : ℝ)| ∂μ2 := by
          rw [Finset.sum_const, nsmul_eq_mul]

/-! #### Equal-bin partition of `UnitInterval` into `N` intervals of measure `1 / N` -/

private noncomputable def bin (N : ℕ) (hN : 0 < N) (x : UnitInterval) : Fin N :=
  ⟨min (Nat.floor ((N : ℝ) * x.1)) (N - 1), by omega⟩

private def binSet (N : ℕ) (hN : 0 < N) (i : Fin N) : Set UnitInterval :=
  bin N hN ⁻¹' {i}

private noncomputable def binLo (N : ℕ) (hN : 0 < N) (i : Fin N) : UnitInterval :=
  ⟨(i.1 : ℝ) / (N : ℝ), by
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    constructor
    · positivity
    · rw [div_le_one hNpos]
      exact_mod_cast (le_of_lt i.2)⟩

private noncomputable def binHi (N : ℕ) (hN : 0 < N) (i : Fin N) : UnitInterval :=
  ⟨((i.1 + 1 : ℕ) : ℝ) / (N : ℝ), by
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    constructor
    · positivity
    · rw [div_le_one hNpos]
      exact_mod_cast i.2⟩

private lemma binSet_eq_Ico {N : ℕ} (hN : 0 < N) {i : Fin N} (hi : i.1 + 1 < N) :
    binSet N hN i = Set.Ico (binLo N hN i) (binHi N hN i) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  ext x
  simp only [binSet, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ico,
    ← Subtype.coe_le_coe, ← Subtype.coe_lt_coe, binLo, binHi, bin, Fin.ext_iff]
  constructor
  · intro hmin
    have hfl : Nat.floor ((N : ℝ) * x.1) = i.1 := by omega
    have h1 : (i.1 : ℝ) ≤ (N : ℝ) * x.1 := by
      rw [← hfl]
      exact Nat.floor_le (mul_nonneg hNpos.le x.2.1)
    have h2 : (N : ℝ) * x.1 < ((i.1 + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one, ← hfl]
      exact Nat.lt_floor_add_one _
    constructor
    · rw [div_le_iff₀ hNpos]; linarith
    · rw [lt_div_iff₀ hNpos]; linarith
  · rintro ⟨h1, h2⟩
    rw [div_le_iff₀ hNpos] at h1
    rw [lt_div_iff₀ hNpos] at h2
    have hfl : Nat.floor ((N : ℝ) * x.1) = i.1 := by
      rw [Nat.floor_eq_iff (mul_nonneg hNpos.le x.2.1)]
      exact ⟨by linarith, by push_cast at h2; linarith⟩
    omega

private lemma binSet_eq_Icc {N : ℕ} (hN : 0 < N) {i : Fin N} (hi : i.1 + 1 = N) :
    binSet N hN i = Set.Icc (binLo N hN i) (binHi N hN i) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  ext x
  simp only [binSet, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Icc,
    ← Subtype.coe_le_coe, binLo, binHi, bin, Fin.ext_iff]
  constructor
  · intro hmin
    have hfl : i.1 ≤ Nat.floor ((N : ℝ) * x.1) := by omega
    have h1 : (i.1 : ℝ) ≤ (N : ℝ) * x.1 :=
      (Nat.cast_le.mpr hfl).trans (Nat.floor_le (mul_nonneg hNpos.le x.2.1))
    constructor
    · rw [div_le_iff₀ hNpos]; linarith
    · have hhi : ((i.1 + 1 : ℕ) : ℝ) / (N : ℝ) = 1 := by
        rw [hi, div_self hNpos.ne']
      rw [hhi]
      exact x.2.2
  · rintro ⟨h1, _⟩
    rw [div_le_iff₀ hNpos] at h1
    have hfl : i.1 ≤ Nat.floor ((N : ℝ) * x.1) := Nat.le_floor (by linarith)
    omega

private lemma measurableSet_binSet (N : ℕ) (hN : 0 < N) (i : Fin N) :
    MeasurableSet (binSet N hN i) := by
  by_cases hi : i.1 + 1 < N
  · rw [binSet_eq_Ico hN hi]; exact measurableSet_Ico
  · rw [binSet_eq_Icc hN (by omega)]; exact measurableSet_Icc

private lemma measurable_bin (N : ℕ) (hN : 0 < N) : Measurable (bin N hN) := by
  refine measurable_to_countable' fun i => ?_
  exact measurableSet_binSet N hN i

private lemma volume_binSet (N : ℕ) (hN : 0 < N) (i : Fin N) :
    (volume : Measure UnitInterval) (binSet N hN i) = ENNReal.ofReal (1 / (N : ℝ)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hdiff : ((binHi N hN i : UnitInterval) : ℝ) - ((binLo N hN i : UnitInterval) : ℝ) =
      1 / (N : ℝ) := by
    simp only [binHi, binLo, Nat.cast_add, Nat.cast_one]
    ring
  by_cases hi : i.1 + 1 < N
  · rw [binSet_eq_Ico hN hi, unitInterval.volume_Ico, hdiff]
  · rw [binSet_eq_Icc hN (by omega), unitInterval.volume_Icc, hdiff]

private lemma mem_binSet_bounds {N : ℕ} (hN : 0 < N) {i : Fin N} {x : UnitInterval}
    (hx : x ∈ binSet N hN i) :
    (i.1 : ℝ) / (N : ℝ) ≤ x.1 ∧ x.1 ≤ ((i.1 + 1 : ℕ) : ℝ) / (N : ℝ) := by
  by_cases hi : i.1 + 1 < N
  · rw [binSet_eq_Ico hN hi] at hx
    exact ⟨hx.1, le_of_lt hx.2⟩
  · rw [binSet_eq_Icc hN (by omega)] at hx
    exact ⟨hx.1, hx.2⟩

private lemma dist_le_of_bin_eq {N : ℕ} (hN : 0 < N) {x y : UnitInterval}
    (hxy : bin N hN x = bin N hN y) :
    dist x y ≤ 1 / (N : ℝ) := by
  have hx := mem_binSet_bounds hN (show x ∈ binSet N hN (bin N hN x) from rfl)
  have hy := mem_binSet_bounds hN (show y ∈ binSet N hN (bin N hN x) from hxy.symm)
  rw [Subtype.dist_eq, Real.dist_eq, abs_le]
  have hdiff : ((bin N hN x).1 + 1 : ℕ) / (N : ℝ) - ((bin N hN x).1 : ℝ) / (N : ℝ) =
      1 / (N : ℝ) := by
    push_cast; ring
  constructor <;> linarith

/-! #### Block-averaging operator and step graphon -/

private def binBox (N : ℕ) (hN : 0 < N) (ij : Fin N × Fin N) :
    Set (UnitInterval × UnitInterval) :=
  binSet N hN ij.1 ×ˢ binSet N hN ij.2

private lemma measurableSet_binBox (N : ℕ) (hN : 0 < N) (ij : Fin N × Fin N) :
    MeasurableSet (binBox N hN ij) :=
  (measurableSet_binSet N hN ij.1).prod (measurableSet_binSet N hN ij.2)

private lemma volume_binBox (N : ℕ) (hN : 0 < N) (ij : Fin N × Fin N) :
    ((volume : Measure UnitInterval).prod (volume : Measure UnitInterval)) (binBox N hN ij) =
      ENNReal.ofReal (1 / (N : ℝ) ^ 2) := by
  rw [binBox, Measure.prod_prod, volume_binSet, volume_binSet,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

private lemma volume_real_binBox (N : ℕ) (hN : 0 < N) (ij : Fin N × Fin N) :
    ((volume : Measure UnitInterval).prod (volume : Measure UnitInterval)).real (binBox N hN ij) =
      1 / (N : ℝ) ^ 2 := by
  rw [Measure.real, volume_binBox, ENNReal.toReal_ofReal (by positivity)]

private lemma binBox_pairwise_disjoint (N : ℕ) (hN : 0 < N) :
    Set.Pairwise (Set.univ : Set (Fin N × Fin N)) (Function.onFun Disjoint (binBox N hN)) := by
  intro a _ b _ hab
  rw [Function.onFun, Set.disjoint_left]
  intro p hpa hpb
  apply hab
  exact Prod.ext (hpa.1.symm.trans hpb.1) (hpa.2.symm.trans hpb.2)

private lemma biUnion_binBox (N : ℕ) (hN : 0 < N) :
    (⋃ ij ∈ (Finset.univ : Finset (Fin N × Fin N)), binBox N hN ij) = Set.univ := by
  ext p
  simp only [Set.mem_iUnion, Finset.mem_univ, Set.mem_univ, iff_true]
  exact ⟨(bin N hN p.1, bin N hN p.2), trivial, ⟨rfl, rfl⟩⟩

private lemma integral_eq_sum_binBox (N : ℕ) (hN : 0 < N)
    {f : UnitInterval × UnitInterval → ℝ}
    (hf : Integrable f ((volume : Measure UnitInterval).prod (volume : Measure UnitInterval))) :
    ∫ p, f p ∂((volume : Measure UnitInterval).prod (volume : Measure UnitInterval)) =
      ∑ i : Fin N, ∑ j : Fin N,
        ∫ p in binBox N hN (i, j), f p
          ∂((volume : Measure UnitInterval).prod (volume : Measure UnitInterval)) := by
  have h := integral_biUnion_finset (Finset.univ : Finset (Fin N × Fin N))
    (s := binBox N hN)
    (fun ij _ => measurableSet_binBox N hN ij)
    (by simpa using binBox_pairwise_disjoint N hN)
    (fun ij _ => hf.integrableOn)
  rw [biUnion_binBox, Measure.restrict_univ, Fintype.sum_prod_type] at h
  exact h

private lemma measurable_piecewise_bin (N : ℕ) (hN : 0 < N) (c : Fin N → Fin N → ℝ) :
    Measurable (fun p : UnitInterval × UnitInterval => c (bin N hN p.1) (bin N hN p.2)) :=
  (measurable_of_finite (Function.uncurry c)).comp
    (((measurable_bin N hN).comp measurable_fst).prodMk ((measurable_bin N hN).comp measurable_snd))

private lemma integrable_piecewise_bin (N : ℕ) (hN : 0 < N) (c : Fin N → Fin N → ℝ) :
    Integrable (fun p : UnitInterval × UnitInterval => c (bin N hN p.1) (bin N hN p.2))
      ((volume : Measure UnitInterval).prod (volume : Measure UnitInterval)) := by
  obtain ⟨M, _, hM⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin N × Fin N))
    (fun ij => |c ij.1 ij.2|) ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩
  refine Integrable.of_bound (measurable_piecewise_bin N hN c).aestronglyMeasurable |c M.1 M.2| ?_
  filter_upwards with p
  rw [Real.norm_eq_abs]
  exact hM (bin N hN p.1, bin N hN p.2) (Finset.mem_univ _)

private lemma integral_piecewise_bin (N : ℕ) (hN : 0 < N) (c : Fin N → Fin N → ℝ) :
    ∫ p, c (bin N hN p.1) (bin N hN p.2)
        ∂((volume : Measure UnitInterval).prod (volume : Measure UnitInterval)) =
      (∑ i : Fin N, ∑ j : Fin N, c i j) / (N : ℝ) ^ 2 := by
  rw [integral_eq_sum_binBox N hN (integrable_piecewise_bin N hN c)]
  have hterm : ∀ i j : Fin N,
      ∫ p in binBox N hN (i, j), c (bin N hN p.1) (bin N hN p.2)
          ∂((volume : Measure UnitInterval).prod (volume : Measure UnitInterval)) =
        c i j / (N : ℝ) ^ 2 := by
    intro i j
    have heq : Set.EqOn (fun p : UnitInterval × UnitInterval => c (bin N hN p.1) (bin N hN p.2))
        (fun _ => c i j) (binBox N hN (i, j)) := by
      intro p hp
      change c (bin N hN p.1) (bin N hN p.2) = c i j
      rw [show bin N hN p.1 = i from hp.1, show bin N hN p.2 = j from hp.2]
    rw [setIntegral_congr_fun (measurableSet_binBox N hN (i, j)) heq, setIntegral_const,
      smul_eq_mul, volume_real_binBox]
    ring
  simp_rw [hterm]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_div]

private noncomputable def blockCoeff (N : ℕ) (hN : 0 < N)
    (f : UnitInterval × UnitInterval → ℝ) (i j : Fin N) : ℝ :=
  (N : ℝ) ^ 2 *
    ∫ p in binBox N hN (i, j), f p
      ∂((volume : Measure UnitInterval).prod (volume : Measure UnitInterval))

private noncomputable def blockAvg (N : ℕ) (hN : 0 < N)
    (f : UnitInterval × UnitInterval → ℝ) (p : UnitInterval × UnitInterval) : ℝ :=
  blockCoeff N hN f (bin N hN p.1) (bin N hN p.2)

private lemma blockAvg_sub (N : ℕ) (hN : 0 < N)
    {f g : UnitInterval × UnitInterval → ℝ}
    (hf : Integrable f ((volume : Measure UnitInterval).prod (volume : Measure UnitInterval)))
    (hg : Integrable g ((volume : Measure UnitInterval).prod (volume : Measure UnitInterval)))
    (p : UnitInterval × UnitInterval) :
    blockAvg N hN (fun q => f q - g q) p = blockAvg N hN f p - blockAvg N hN g p := by
  unfold blockAvg blockCoeff
  rw [integral_sub hf.integrableOn hg.integrableOn]
  ring

private lemma integral_abs_blockAvg_le (N : ℕ) (hN : 0 < N)
    {f : UnitInterval × UnitInterval → ℝ}
    (hf : Integrable f ((volume : Measure UnitInterval).prod (volume : Measure UnitInterval))) :
    ∫ p, |blockAvg N hN f p|
        ∂((volume : Measure UnitInterval).prod (volume : Measure UnitInterval)) ≤
      ∫ p, |f p| ∂((volume : Measure UnitInterval).prod (volume : Measure UnitInterval)) := by
  let μ2 : Measure (UnitInterval × UnitInterval) :=
    (volume : Measure UnitInterval).prod (volume : Measure UnitInterval)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hLHS : ∫ p, |blockAvg N hN f p| ∂μ2 =
      (∑ i : Fin N, ∑ j : Fin N, |blockCoeff N hN f i j|) / (N : ℝ) ^ 2 :=
    integral_piecewise_bin N hN (fun i j => |blockCoeff N hN f i j|)
  rw [hLHS, integral_eq_sum_binBox N hN hf.abs]
  have hsimp : (∑ i : Fin N, ∑ j : Fin N, |blockCoeff N hN f i j|) / (N : ℝ) ^ 2 =
      ∑ i : Fin N, ∑ j : Fin N, |∫ p in binBox N hN (i, j), f p ∂μ2| := by
    have habs : ∀ i j : Fin N,
        |blockCoeff N hN f i j| = (N : ℝ) ^ 2 * |∫ p in binBox N hN (i, j), f p ∂μ2| := by
      intro i j
      unfold blockCoeff
      rw [abs_mul, abs_of_pos (by positivity)]
    simp_rw [habs, ← Finset.mul_sum]
    exact mul_div_cancel_left₀ _ (by positivity)
  rw [hsimp]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => abs_integral_le_integral_abs

private lemma exists_blockAvg_continuous_le {g : UnitInterval × UnitInterval → ℝ}
    (hg : Continuous g) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (hN : 0 < N),
      ∫ p, |blockAvg N hN g p - g p|
        ∂((volume : Measure UnitInterval).prod (volume : Measure UnitInterval)) ≤ ε := by
  let μ2 : Measure (UnitInterval × UnitInterval) :=
    (volume : Measure UnitInterval).prod (volume : Measure UnitInterval)
  have huc : UniformContinuous g := CompactSpace.uniformContinuous_of_continuous hg
  rw [Metric.uniformContinuous_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc ε hε
  obtain ⟨N, hN_lt⟩ := exists_nat_one_div_lt hδ_pos
  have hN : 0 < N + 1 := Nat.succ_pos N
  refine ⟨N + 1, hN, ?_⟩
  have hNpos : (0 : ℝ) < (N + 1 : ℕ) := Nat.cast_pos.mpr hN
  have hg_int : Integrable g μ2 := hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
  have hpt : ∀ p : UnitInterval × UnitInterval, |blockAvg (N + 1) hN g p - g p| ≤ ε := by
    intro p
    set i : Fin (N + 1) := bin (N + 1) hN p.1
    set j : Fin (N + 1) := bin (N + 1) hN p.2
    have hconst : g p = ((N + 1 : ℕ) : ℝ) ^ 2 * ∫ _q in binBox (N + 1) hN (i, j), g p ∂μ2 := by
      rw [setIntegral_const, smul_eq_mul, volume_real_binBox]
      field_simp [hNpos.ne']
    have hsub : blockAvg (N + 1) hN g p - g p =
        ((N + 1 : ℕ) : ℝ) ^ 2 * ∫ q in binBox (N + 1) hN (i, j), (g q - g p) ∂μ2 := by
      unfold blockAvg blockCoeff
      conv_lhs => rw [hconst]
      rw [← mul_sub, ← integral_sub hg_int.integrableOn integrableOn_const]
    rw [hsub, abs_mul, abs_of_pos (by positivity)]
    have hbound : |∫ q in binBox (N + 1) hN (i, j), (g q - g p) ∂μ2| ≤
        ∫ _q in binBox (N + 1) hN (i, j), ε ∂μ2 := by
      refine (abs_integral_le_integral_abs).trans ?_
      refine setIntegral_mono_on (hg_int.sub (integrable_const (g p))).abs.integrableOn
        integrableOn_const (measurableSet_binBox (N + 1) hN (i, j)) ?_
      intro q hq
      have hd1 : dist q.1 p.1 ≤ 1 / ((N + 1 : ℕ) : ℝ) := dist_le_of_bin_eq hN hq.1
      have hd2 : dist q.2 p.2 ≤ 1 / ((N + 1 : ℕ) : ℝ) := dist_le_of_bin_eq hN hq.2
      have hd : dist q p < δ := by
        rw [Prod.dist_eq]
        exact (max_le hd1 hd2).trans_lt (by simpa [Nat.cast_add, Nat.cast_one] using hN_lt)
      exact le_of_lt (by simpa [Real.dist_eq] using hδ hd)
    calc ((N + 1 : ℕ) : ℝ) ^ 2 * |∫ q in binBox (N + 1) hN (i, j), (g q - g p) ∂μ2|
        ≤ ((N + 1 : ℕ) : ℝ) ^ 2 * ∫ _q in binBox (N + 1) hN (i, j), ε ∂μ2 :=
          mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = ε := by
          rw [setIntegral_const, smul_eq_mul, volume_real_binBox]
          field_simp [hNpos.ne']
  have hmeas_ba : Measurable (blockAvg (N + 1) hN g) :=
    measurable_piecewise_bin (N + 1) hN (blockCoeff (N + 1) hN g)
  have hint_diff : Integrable (fun p => |blockAvg (N + 1) hN g p - g p|) μ2 :=
    Integrable.of_bound (hmeas_ba.sub hg.measurable).abs.aestronglyMeasurable ε
      (Filter.Eventually.of_forall fun p => by rw [Real.norm_eq_abs, abs_abs]; exact hpt p)
  calc ∫ p, |blockAvg (N + 1) hN g p - g p| ∂μ2
      ≤ ∫ _p : UnitInterval × UnitInterval, ε ∂μ2 :=
        integral_mono hint_diff (integrable_const ε) hpt
    _ = ε := by
        rw [integral_const, probReal_univ, one_smul]

private noncomputable def stepMat (W : Graphon) (N : ℕ) (hN : 0 < N) (i j : Fin N) : ℝ :=
  blockCoeff N hN (fun p => (W p : ℝ)) i j

private lemma integrable_graphon_coe (W : Graphon) :
    Integrable (fun p : UnitInterval × UnitInterval => (W p : ℝ))
      ((volume : Measure UnitInterval).prod (volume : Measure UnitInterval)) := by
  refine Integrable.of_bound (measurable_subtype_coe.comp W.measurable).aestronglyMeasurable 1 ?_
  filter_upwards with p
  rw [Real.norm_eq_abs, abs_of_nonneg (W p).2.1]
  exact (W p).2.2

private lemma stepMat_mem_Icc (W : Graphon) (N : ℕ) (hN : 0 < N) (i j : Fin N) :
    stepMat W N hN i j ∈ Set.Icc (0 : ℝ) 1 := by
  let μ2 : Measure (UnitInterval × UnitInterval) :=
    (volume : Measure UnitInterval).prod (volume : Measure UnitInterval)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  unfold stepMat blockCoeff
  constructor
  · exact mul_nonneg (by positivity)
      (setIntegral_nonneg (measurableSet_binBox N hN (i, j)) fun p _ => (W p).2.1)
  · have hle : ∫ p in binBox N hN (i, j), (W p : ℝ) ∂μ2 ≤
        ∫ _p in binBox N hN (i, j), (1 : ℝ) ∂μ2 :=
      setIntegral_mono_on (integrable_graphon_coe W).integrableOn integrableOn_const
        (measurableSet_binBox N hN (i, j)) (fun p _ => (W p).2.2)
    calc (N : ℝ) ^ 2 * ∫ p in binBox N hN (i, j), (W p : ℝ) ∂μ2
        ≤ (N : ℝ) ^ 2 * ∫ _p in binBox N hN (i, j), (1 : ℝ) ∂μ2 :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 1 := by
          rw [setIntegral_const, smul_eq_mul, volume_real_binBox]
          field_simp [hNpos.ne']

private lemma stepMat_symm (W : Graphon) (N : ℕ) (hN : 0 < N) (i j : Fin N) :
    stepMat W N hN i j = stepMat W N hN j i := by
  let μ2 : Measure (UnitInterval × UnitInterval) :=
    (volume : Measure UnitInterval).prod (volume : Measure UnitInterval)
  unfold stepMat blockCoeff
  congr 1
  have hswap := Measure.measurePreserving_swap (μ := (volume : Measure UnitInterval))
    (ν := (volume : Measure UnitInterval))
  have hpre : Prod.swap ⁻¹' binBox N hN (j, i) = binBox N hN (i, j) := by
    ext ⟨x, y⟩
    simp [binBox, Set.mem_prod]
  rw [← hswap.setIntegral_preimage_emb MeasurableEquiv.prodComm.measurableEmbedding
    (fun p => (W p : ℝ)) (binBox N hN (j, i)), hpre]
  refine setIntegral_congr_fun (measurableSet_binBox N hN (i, j)) fun p _ => ?_
  change (W (p.1, p.2) : ℝ) = (W (p.2, p.1) : ℝ)
  rw [W.symmetric]

private noncomputable def stepGraphon (W : Graphon) (N : ℕ) (hN : 0 < N) : Graphon where
  toFun p := ⟨stepMat W N hN (bin N hN p.1) (bin N hN p.2),
    stepMat_mem_Icc W N hN (bin N hN p.1) (bin N hN p.2)⟩
  measurable := Measurable.subtype_mk (measurable_piecewise_bin N hN (stepMat W N hN))
  symmetric x y := Subtype.ext (stepMat_symm W N hN (bin N hN x) (bin N hN y))

private lemma matEdgeDensity_stepMat (W : Graphon) (N : ℕ) (hN : 0 < N) :
    matEdgeDensity (stepMat W N hN) = graphonEdgeDensity W := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  unfold matEdgeDensity graphonEdgeDensity stepMat blockCoeff
  simp only [Fintype.card_fin]
  have hinner : ∀ i : Fin N,
      ∑ j : Fin N, (N : ℝ) ^ 2 *
          ∫ p in binBox N hN (i, j), (W p : ℝ)
            ∂((volume : Measure UnitInterval).prod (volume : Measure UnitInterval)) =
        (N : ℝ) ^ 2 * ∑ j : Fin N,
          ∫ p in binBox N hN (i, j), (W p : ℝ)
            ∂((volume : Measure UnitInterval).prod (volume : Measure UnitInterval)) := fun i => by
    rw [← Finset.mul_sum]
  simp_rw [hinner]
  rw [← Finset.mul_sum, mul_div_cancel_left₀ _ (by positivity)]
  exact (integral_eq_sum_binBox N hN (integrable_graphon_coe W)).symm

private lemma graphonHomDensity_stepGraphon {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (W : Graphon) (N : ℕ) (hN : 0 < N) :
    graphonHomDensity H (stepGraphon W N hN) =
      matHomDensity H (stepMat W N hN) (stepMat_symm W N hN) := by
  let μV : Measure (V → UnitInterval) := Measure.pi fun _ : V => (volume : Measure UnitInterval)
  let box : (V → Fin N) → Set (V → UnitInterval) :=
    fun c => Set.univ.pi (fun v => binSet N hN (c v))
  have hbox_meas : ∀ c : V → Fin N, MeasurableSet (box c) := fun c =>
    MeasurableSet.univ_pi fun v => measurableSet_binSet N hN (c v)
  have hbox_disj : Set.Pairwise (Set.univ : Set (V → Fin N)) (Function.onFun Disjoint box) := by
    intro c₁ _ c₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    apply hne
    funext v
    have h1 : bin N hN (x v) = c₁ v := hx₁ v trivial
    have h2 : bin N hN (x v) = c₂ v := hx₂ v trivial
    exact h1.symm.trans h2
  have hbox_union : (⋃ c ∈ (Finset.univ : Finset (V → Fin N)), box c) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Finset.mem_univ, Set.mem_univ, iff_true]
    exact ⟨fun v => bin N hN (x v), trivial, fun v _ => rfl⟩
  have hbox_vol : ∀ c : V → Fin N, μV.real (box c) = 1 / (N : ℝ) ^ (Fintype.card V) := by
    intro c
    dsimp only [μV, box]
    rw [Measure.real, Measure.pi_pi]
    simp_rw [volume_binSet N hN]
    rw [Finset.prod_const, Finset.card_univ, ← ENNReal.ofReal_pow (by positivity),
      ENNReal.toReal_ofReal (by positivity), one_div_pow]
  have hconst_on : ∀ c : V → Fin N,
      Set.EqOn (graphonHomIntegrand H (stepGraphon W N hN))
        (fun _ => ∏ e ∈ H.edgeFinset, matEvalEdge (stepMat W N hN) (stepMat_symm W N hN) c e)
        (box c) := by
    intro c x hx
    unfold graphonHomIntegrand
    refine Finset.prod_congr rfl fun e _ => ?_
    induction e with
    | h u v =>
      change stepMat W N hN (bin N hN (x u)) (bin N hN (x v)) = stepMat W N hN (c u) (c v)
      rw [show bin N hN (x u) = c u from hx u trivial,
        show bin N hN (x v) = c v from hx v trivial]
  have hsplit := integral_biUnion_finset (Finset.univ : Finset (V → Fin N))
    (s := box)
    (fun c _ => hbox_meas c)
    (by simpa using hbox_disj)
    (fun c _ => (integrable_graphonHomIntegrand H (stepGraphon W N hN)).integrableOn)
  rw [hbox_union, Measure.restrict_univ] at hsplit
  unfold graphonHomDensity matHomDensity matHomSum
  change ∫ x, graphonHomIntegrand H (stepGraphon W N hN) x ∂μV = _
  rw [hsplit]
  have hterm : ∀ c : V → Fin N,
      ∫ x in box c, graphonHomIntegrand H (stepGraphon W N hN) x ∂μV =
        (∏ e ∈ H.edgeFinset, matEvalEdge (stepMat W N hN) (stepMat_symm W N hN) c e) /
          (N : ℝ) ^ (Fintype.card V) := by
    intro c
    rw [setIntegral_congr_fun (hbox_meas c) (hconst_on c), setIntegral_const, smul_eq_mul,
      hbox_vol c]
    ring
  refine (Finset.sum_congr rfl fun c _ => hterm c).trans ?_
  rw [← Finset.sum_div, Fintype.card_fin]

private lemma exists_stepGraphon_L1_lt (W : Graphon) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (hN : 0 < N),
      ∫ p : UnitInterval × UnitInterval, |((stepGraphon W N hN) p : ℝ) - (W p : ℝ)|
        ∂((volume : Measure UnitInterval).prod (volume : Measure UnitInterval)) < ε := by
  have : ((volume : Measure UnitInterval).prod (volume : Measure UnitInterval)).Regular :=
    Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  let f : UnitInterval × UnitInterval → ℝ := fun p => (W p : ℝ)
  have hf : Integrable f ((volume : Measure UnitInterval).prod (volume : Measure UnitInterval)) :=
    integrable_graphon_coe W
  obtain ⟨g, _, hfg, hg_cont, hg_int⟩ :=
    hf.exists_hasCompactSupport_integral_sub_le (show 0 < ε / 4 by linarith)
  obtain ⟨N, hN, hg_ba⟩ := exists_blockAvg_continuous_le hg_cont (show 0 < ε / 4 by linarith)
  refine ⟨N, hN, ?_⟩
  let μ2 : Measure (UnitInterval × UnitInterval) :=
    (volume : Measure UnitInterval).prod (volume : Measure UnitInterval)
  have hfg' : ∫ p, |f p - g p| ∂μ2 ≤ ε / 4 := by
    simpa [Real.norm_eq_abs] using hfg
  have hcontract : ∫ p, |blockAvg N hN (fun q => f q - g q) p| ∂μ2 ≤ ∫ p, |f p - g p| ∂μ2 :=
    integral_abs_blockAvg_le N hN (hf.sub hg_int)
  have hba_int : Integrable (fun p => |blockAvg N hN (fun q => f q - g q) p|) μ2 :=
    (integrable_piecewise_bin N hN (blockCoeff N hN (fun q => f q - g q))).abs
  have hstep_int : Integrable (fun p => ((stepGraphon W N hN) p : ℝ)) μ2 :=
    integrable_graphon_coe (stepGraphon W N hN)
  have hgba_int : Integrable (fun p => |blockAvg N hN g p - g p|) μ2 :=
    ((integrable_piecewise_bin N hN (blockCoeff N hN g)).sub hg_int).abs
  have htri : ∀ p : UnitInterval × UnitInterval,
      |((stepGraphon W N hN) p : ℝ) - f p| ≤
        |blockAvg N hN (fun q => f q - g q) p| + |blockAvg N hN g p - g p| + |f p - g p| := by
    intro p
    have hstep_eq : ((stepGraphon W N hN) p : ℝ) = blockAvg N hN f p := rfl
    rw [hstep_eq]
    have hlin : blockAvg N hN f p - f p =
        blockAvg N hN (fun q => f q - g q) p + (blockAvg N hN g p - g p) + (g p - f p) := by
      rw [blockAvg_sub N hN hf hg_int p]
      ring
    rw [hlin]
    calc |blockAvg N hN (fun q => f q - g q) p + (blockAvg N hN g p - g p) + (g p - f p)|
        ≤ |blockAvg N hN (fun q => f q - g q) p + (blockAvg N hN g p - g p)| + |g p - f p| :=
          abs_add_le _ _
      _ ≤ (|blockAvg N hN (fun q => f q - g q) p| + |blockAvg N hN g p - g p|) + |g p - f p| := by
          linarith [abs_add_le (blockAvg N hN (fun q => f q - g q) p) (blockAvg N hN g p - g p)]
      _ = |blockAvg N hN (fun q => f q - g q) p| + |blockAvg N hN g p - g p| + |f p - g p| := by
          rw [abs_sub_comm (g p) (f p)]
  have h12_int : Integrable (fun p =>
      |blockAvg N hN (fun q => f q - g q) p| + |blockAvg N hN g p - g p|) μ2 :=
    hba_int.add hgba_int
  have hfg_abs_int : Integrable (fun p => |f p - g p|) μ2 :=
    (hf.sub hg_int).abs
  have hle : ∫ p, |((stepGraphon W N hN) p : ℝ) - f p| ∂μ2 ≤
      (∫ p, |blockAvg N hN (fun q => f q - g q) p| ∂μ2) +
        (∫ p, |blockAvg N hN g p - g p| ∂μ2) + (∫ p, |f p - g p| ∂μ2) := by
    calc ∫ p, |((stepGraphon W N hN) p : ℝ) - f p| ∂μ2
        ≤ ∫ p, ((|blockAvg N hN (fun q => f q - g q) p| + |blockAvg N hN g p - g p|) +
            |f p - g p|) ∂μ2 :=
          integral_mono (hstep_int.sub hf).abs (h12_int.add hfg_abs_int) htri
      _ = (∫ p, (|blockAvg N hN (fun q => f q - g q) p| + |blockAvg N hN g p - g p|) ∂μ2) +
            (∫ p, |f p - g p| ∂μ2) :=
          integral_add h12_int hfg_abs_int
      _ = (∫ p, |blockAvg N hN (fun q => f q - g q) p| ∂μ2) +
            (∫ p, |blockAvg N hN g p - g p| ∂μ2) + (∫ p, |f p - g p| ∂μ2) := by
          rw [integral_add hba_int hgba_int]
  linarith

private lemma graphon_sidorenko_of_mat {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hMat : ∀ (N : ℕ), 0 < N → ∀ (M : Fin N → Fin N → ℝ)
      (hSym : ∀ i j, M i j = M j i), (∀ i j, 0 ≤ M i j) →
      matEdgeDensity M ^ H.edgeFinset.card ≤ matHomDensity H M hSym)
    (W : Graphon) :
    (graphonEdgeDensity W) ^ H.edgeFinset.card ≤ graphonHomDensity H W := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set m : ℕ := H.edgeFinset.card
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  obtain ⟨N, hN, hL1⟩ := exists_stepGraphon_L1_lt W (div_pos hε hm1_pos)
  have hmat := hMat N hN (stepMat W N hN) (stepMat_symm W N hN)
    (fun i j => (stepMat_mem_Icc W N hN i j).1)
  rw [matEdgeDensity_stepMat W N hN, ← graphonHomDensity_stepGraphon H W N hN] at hmat
  have hlip := abs_graphonHomDensity_sub_le H (stepGraphon W N hN) W
  have hdiff : graphonHomDensity H (stepGraphon W N hN) - graphonHomDensity H W ≤
      (m : ℝ) * (ε / ((m : ℝ) + 1)) := by
    calc graphonHomDensity H (stepGraphon W N hN) - graphonHomDensity H W
        ≤ |graphonHomDensity H (stepGraphon W N hN) - graphonHomDensity H W| := le_abs_self _
      _ ≤ (m : ℝ) * ∫ p, |((stepGraphon W N hN) p : ℝ) - (W p : ℝ)| ∂(volume.prod volume) := hlip
      _ ≤ (m : ℝ) * (ε / ((m : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hL1.le (Nat.cast_nonneg m)
  have hmeps : (m : ℝ) * (ε / ((m : ℝ) + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ hm1_pos]
    nlinarith
  linarith

end GraphonApprox

end SidorenkoConjecture.Private

/-! ## Target theorems in `SidorenkoConjecture` -/

open Finset SimpleGraph

namespace SidorenkoConjecture

open LimitObjects

/--
**Case: `H` is a tree (Sidorenko 1993, graphon version).**

If `H` is a finite tree then Sidorenko's inequality holds for all graphons on $[0, 1]$.
-/
theorem sidorenko_tree_graphon {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hTree : H.IsTree)
    (W : LimitObjects.Graphon) :
    (graphonEdgeDensity W) ^ H.edgeFinset.card ≤ graphonHomDensity H W := by
  exact Private.graphon_sidorenko_of_mat H (fun N hN M hSym hNonneg => by
    have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    exact Private.matSidorenko_tree H hTree M hSym hNonneg) W

/--
**Case: `H = C_{2k}` is an even cycle (Sidorenko 1993, graphon version).**

Every even cycle $C_{2k}$ satisfies Sidorenko's inequality for all graphons on $[0, 1]$.
-/
theorem sidorenko_even_cycle_graphon (k : ℕ) (hk : 1 ≤ k)
    (W : LimitObjects.Graphon) :
    (graphonEdgeDensity W) ^ (cycleGraph (2 * k)).edgeFinset.card ≤
      graphonHomDensity (cycleGraph (2 * k)) W := by
  exact Private.graphon_sidorenko_of_mat (cycleGraph (2 * k)) (fun N hN M hSym hNonneg => by
    have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    exact Private.matSidorenko_even_cycle k hk M hSym hNonneg) W

open scoped Classical in
/--
**Case: `H = K_{a,b}` is a complete bipartite graph (Sidorenko 1993, graphon version).**

Every complete bipartite graph $K_{a,b}$ satisfies Sidorenko's inequality for all graphons on $[0, 1]$.
-/
theorem sidorenko_completeBipartiteGraph_graphon {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (W : LimitObjects.Graphon) :
    (graphonEdgeDensity W) ^ (completeBipartiteGraph A B).edgeFinset.card ≤
      graphonHomDensity (completeBipartiteGraph A B) W := by
  exact Private.graphon_sidorenko_of_mat (completeBipartiteGraph A B) (fun N hN M hSym hNonneg => by
    have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    exact Private.matSidorenko_completeBipartite M hSym hNonneg) W

/--
**Case: complete bipartite graphs `K_{s,t}` (Sidorenko 1993).**

Sidorenko's inequality holds when `H = K_{s,t}` is a complete bipartite graph.
-/
theorem sidorenko_conjecture.variants.complete_bipartite (s t : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin s) (Fin t)).Adj]
    {W : Type} [Fintype W] [DecidableEq W] [Nonempty W]
    (G : SimpleGraph W) [DecidableRel G.Adj] :
    homDensity (completeGraph (Fin 2)) G ^
        ((completeBipartiteGraph (Fin s) (Fin t)).edgeFinset.card) ≤
      homDensity (completeBipartiteGraph (Fin s) (Fin t)) G := by
  rw [← Private.matEdgeDensity_graphAdjMat G, ← Private.matHomDensity_graphAdjMat _ G]
  exact Private.matSidorenko_completeBipartite (Private.graphAdjMat G)
    (Private.graphAdjMat_symm G) (Private.graphAdjMat_nonneg G)

/--
**Case: even cycles `C_{2k}` (Sidorenko 1993).**

Sidorenko's inequality holds for every even cycle `C_{2k}` with `k ≥ 2`.
-/
theorem sidorenko_conjecture.variants.even_cycle (k : ℕ) (hk : 2 ≤ k)
    {W : Type} [Fintype W] [DecidableEq W] [Nonempty W]
    (G : SimpleGraph W) [DecidableRel G.Adj] :
    homDensity (completeGraph (Fin 2)) G ^
        ((cycleGraph (2 * k)).edgeFinset.card) ≤
      homDensity (cycleGraph (2 * k)) G := by
  rw [← Private.matEdgeDensity_graphAdjMat G, ← Private.matHomDensity_graphAdjMat _ G]
  exact Private.matSidorenko_even_cycle k (by omega) (Private.graphAdjMat G)
    (Private.graphAdjMat_symm G) (Private.graphAdjMat_nonneg G)

/--
**Case: paths, the Blakley–Roy inequality (1965).**

For the path `P_n` on `n` vertices (`pathGraph n`), Sidorenko's inequality
`t(K_2, G)^{e(P_n)} ≤ t(P_n, G)` holds.
-/
theorem sidorenko_conjecture.variants.path_blakley_roy (n : ℕ)
    [DecidableRel (pathGraph n).Adj]
    {W : Type} [Fintype W] [DecidableEq W] [Nonempty W]
    (G : SimpleGraph W) [DecidableRel G.Adj] :
    homDensity (completeGraph (Fin 2)) G ^ ((pathGraph n).edgeFinset.card) ≤
      homDensity (pathGraph n) G := by
  rw [← Private.matEdgeDensity_graphAdjMat G, ← Private.matHomDensity_graphAdjMat _ G]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hE : (pathGraph 0).edgeFinset = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e _
      induction e with
      | h u _ => exact Fin.elim0 u
    rw [hE, Finset.card_empty, pow_zero,
      Private.matHomDensity_eq_one_of_edgeFinset_empty _ _ _ hE]
  · have hTree : (pathGraph n).IsTree := isTree_pathGraph.mpr hn.ne'
    exact Private.matSidorenko_tree (pathGraph n) hTree (Private.graphAdjMat G)
      (Private.graphAdjMat_symm G) (Private.graphAdjMat_nonneg G)

end SidorenkoConjecture
