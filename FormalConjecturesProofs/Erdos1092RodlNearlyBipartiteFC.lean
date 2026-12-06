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

/-!
# Erdős Problem 1092: Nearly bipartite graphs with large chromatic number

Proof of `Erdos1092.f_asymptotic_2` and `Erdos1092.f_asymptotic_general` from
`google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/1092.lean` @
`3c015386985e74819d9e30929dda3ed181f2d08e`).

For every `R : ℕ`, let `L = 2 * R + 1` and consider the antipodal quotient `projCube R` of the
surface grid of the `L × L × L` cube `{0, …, L}³`:
1. **`¬ (projCube R).Colorable 3`**: Every 3-coloring lifts to an antipodally invariant 3-coloring
   of the cube boundary. Assigning directed edge weight `±1 ∈ ℤ` by cyclic step mod 3, every
   4-face has winding sum `0`. Summing over the three faces `z = 0`, `x = 0`, `y = 0` cancels all
   interior edges and shared seams and gives `2 * S = 0` for a sum `S` of `3 * L` odd integers,
   contradiction.
2. **Nearly bipartite subgraphs**: Averaging over the `(4 * R + 3)³` antipodal half-space
   2-colorings defined by integer normal vectors `(a, b, c) ∈ [-L, L]³` shows that each edge is
   monochromatic for at most `5 * (4 * R + 3)²` normals. Since every vertex has degree at most `6`,
   every subgraph `H` on `m` vertices admits a 2-coloring with at most `15 * m / (4 * R + 3)`
   monochromatic edges (in particular `0` edges when `15 * m < 4 * R + 3`).

Choosing `R` large enough against any linear lower bound `n =O[atTop] g n` contradicts
`IsAdmissible 2 g`.
-/

@[expose] public section

namespace Erdos1092

open SimpleGraph
open Finset
open Asymptotics
open Filter

open scoped Classical in
/--
An edge-budget function $g$ is *admissible* for $r$ if every graph $G$ with the property that every
subgraph $H$ on $m$ vertices is the union of a graph with chromatic number $\leq r$ and a graph
with $\leq g(m)$ edges has chromatic number $\leq r+1$.
-/
def IsAdmissible (r : ℕ) (g : ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    (∀ H : Subgraph G,
      ∃ E : Finset (Sym2 H.verts),
        E ⊆ H.coe.edgeFinset ∧ E.card ≤ g (Fintype.card H.verts) ∧
        chromaticNumber (H.coe.deleteEdges E) ≤ (r : ℕ∞)) →
    chromaticNumber G ≤ (r + 1 : ℕ∞)

/-! ### Cube boundary grid and antipodal quotient -/

private abbrev CubePt (R : ℕ) :=
  Fin (2 * R + 2) × Fin (2 * R + 2) × Fin (2 * R + 2)

private def OnBoundary (R : ℕ) (p : CubePt R) : Prop :=
  p.1.val = 0 ∨ p.1.val = 2 * R + 1 ∨
  p.2.1.val = 0 ∨ p.2.1.val = 2 * R + 1 ∨
  p.2.2.val = 0 ∨ p.2.2.val = 2 * R + 1

private instance instDecidableOnBoundary (R : ℕ) (p : CubePt R) :
    Decidable (OnBoundary R p) := by
  unfold OnBoundary
  infer_instance

private abbrev CubeVert (R : ℕ) := { p : CubePt R // OnBoundary R p }

private abbrev ProjVert (R : ℕ) := { p : CubeVert R // p.1.1.val ≤ R }

private def ptTau {R : ℕ} (p : CubePt R) : CubePt R :=
  (p.1.rev, p.2.1.rev, p.2.2.rev)

private lemma ptTau_invol {R : ℕ} (p : CubePt R) : ptTau (ptTau p) = p := by
  rcases p with ⟨x, y, z⟩
  simp [ptTau]

private lemma onBoundary_ptTau {R : ℕ} {p : CubePt R} (hp : OnBoundary R p) :
    OnBoundary R (ptTau p) := by
  rcases p with ⟨x, y, z⟩
  simp only [OnBoundary, ptTau, Fin.val_rev] at hp ⊢
  omega

private def natDist (a b : ℕ) : ℕ := (a - b) + (b - a)

private def ptAdj {R : ℕ} (p q : CubePt R) : Prop :=
  natDist p.1.val q.1.val + natDist p.2.1.val q.2.1.val + natDist p.2.2.val q.2.2.val = 1

private instance instDecidablePtAdj {R : ℕ} (p q : CubePt R) : Decidable (ptAdj p q) := by
  unfold ptAdj
  infer_instance

private lemma ptAdj_symm {R : ℕ} {p q : CubePt R} (h : ptAdj p q) : ptAdj q p := by
  unfold ptAdj natDist at h ⊢
  omega

private lemma ptAdj_irrefl {R : ℕ} (p : CubePt R) : ¬ ptAdj p p := by
  unfold ptAdj natDist
  omega

private lemma ptAdj_ptTau_irrefl {R : ℕ} (p : CubePt R) : ¬ ptAdj p (ptTau p) := by
  rcases p with ⟨x, y, z⟩
  unfold ptAdj ptTau natDist
  simp only [Fin.val_rev]
  have hx := x.isLt
  have hy := y.isLt
  have hz := z.isLt
  omega

private lemma ptAdj_ptTau {R : ℕ} {p q : CubePt R} :
    ptAdj (ptTau p) (ptTau q) ↔ ptAdj p q := by
  rcases p with ⟨x₁, y₁, z₁⟩
  rcases q with ⟨x₂, y₂, z₂⟩
  unfold ptAdj ptTau natDist
  simp only [Fin.val_rev]
  have := x₁.isLt; have := y₁.isLt; have := z₁.isLt
  have := x₂.isLt; have := y₂.isLt; have := z₂.isLt
  omega

private def projCube (R : ℕ) : SimpleGraph (ProjVert R) where
  Adj u v := ptAdj u.1.1 v.1.1 ∨ ptAdj u.1.1 (ptTau v.1.1)
  symm := ⟨by
    intro u v h
    rcases h with h | h
    · exact Or.inl (ptAdj_symm h)
    · refine Or.inr ?_
      have h1 : ptAdj (ptTau v.1.1) u.1.1 := ptAdj_symm h
      have h2 := ptAdj_ptTau.mpr h1
      simpa [ptTau_invol] using h2⟩
  loopless := ⟨by
    intro u h
    rcases h with h | h
    · exact ptAdj_irrefl u.1.1 h
    · exact ptAdj_ptTau_irrefl u.1.1 h⟩

/-! ### Part 1: `projCube R` is not 3-colorable -/

private def wind (a b : Fin 3) : ℤ :=
  if (b.val + 3 - a.val) % 3 = 1 then 1
  else if (a.val + 3 - b.val) % 3 = 1 then -1
  else 0

private lemma wind_antisymm (a b : Fin 3) : wind a b = -wind b a := by
  unfold wind
  have ha := a.isLt
  have hb := b.isLt
  split_ifs <;> omega

private lemma wind_mod_two {a b : Fin 3} (hab : a ≠ b) : wind a b % 2 = 1 := by
  unfold wind
  have ha := a.isLt
  have hb := b.isLt
  have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
  split_ifs <;> omega

private lemma wind_square_zero {a b c d : Fin 3}
    (hab : a ≠ b) (hbc : b ≠ c) (hcd : c ≠ d) (hda : d ≠ a) :
    wind a b + wind b c + wind c d + wind d a = 0 := by
  by_cases hac : a = c
  · subst hac
    rw [wind_antisymm b a, wind_antisymm d a]
    ring
  · have hbd : b = d := by
      apply Fin.ext
      have ha := a.isLt; have hb := b.isLt; have hc := c.isLt; have hd := d.isLt
      have h1 : a.val ≠ b.val := fun h => hab (Fin.ext h)
      have h2 : b.val ≠ c.val := fun h => hbc (Fin.ext h)
      have h3 : c.val ≠ d.val := fun h => hcd (Fin.ext h)
      have h4 : d.val ≠ a.val := fun h => hda (Fin.ext h)
      have h5 : a.val ≠ c.val := fun h => hac (Fin.ext h)
      omega
    subst hbd
    rw [wind_antisymm c b, wind_antisymm b a]
    ring

private lemma grid_greens_theorem (L : ℕ) (g : ℕ → ℕ → Fin 3)
    (hh : ∀ i < L, ∀ j ≤ L, g i j ≠ g (i + 1) j)
    (hv : ∀ i ≤ L, ∀ j < L, g i j ≠ g i (j + 1)) :
    (∑ i ∈ Finset.range L, wind (g i 0) (g (i + 1) 0)) +
    (∑ j ∈ Finset.range L, wind (g L j) (g L (j + 1))) -
    (∑ i ∈ Finset.range L, wind (g i L) (g (i + 1) L)) -
    (∑ j ∈ Finset.range L, wind (g 0 j) (g 0 (j + 1))) = 0 := by
  have hsq :
      ∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L,
        (wind (g i j) (g (i + 1) j) + wind (g (i + 1) j) (g (i + 1) (j + 1)) +
         wind (g (i + 1) (j + 1)) (g i (j + 1)) + wind (g i (j + 1)) (g i j)) = 0 := by
    refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_range] at hi hj
    exact wind_square_zero
      (hh i hi j (by omega))
      (hv (i + 1) (by omega) j hj)
      (Ne.symm (hh i hi (j + 1) (by omega)))
      (Ne.symm (hv i (by omega) j hj))
  have hsplit :
      ∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L,
        (wind (g i j) (g (i + 1) j) + wind (g (i + 1) j) (g (i + 1) (j + 1)) +
         wind (g (i + 1) (j + 1)) (g i (j + 1)) + wind (g i (j + 1)) (g i j)) =
      (∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L,
        (wind (g i j) (g (i + 1) j) - wind (g i (j + 1)) (g (i + 1) (j + 1)))) +
      (∑ j ∈ Finset.range L, ∑ i ∈ Finset.range L,
        (wind (g (i + 1) j) (g (i + 1) (j + 1)) - wind (g i j) (g i (j + 1)))) := by
    have hrew : ∀ i j,
        wind (g i j) (g (i + 1) j) + wind (g (i + 1) j) (g (i + 1) (j + 1)) +
        wind (g (i + 1) (j + 1)) (g i (j + 1)) + wind (g i (j + 1)) (g i j) =
        (wind (g i j) (g (i + 1) j) - wind (g i (j + 1)) (g (i + 1) (j + 1))) +
        (wind (g (i + 1) j) (g (i + 1) (j + 1)) - wind (g i j) (g i (j + 1))) := by
      intro i j
      rw [wind_antisymm (g (i + 1) (j + 1)) (g i (j + 1)),
          wind_antisymm (g i (j + 1)) (g i j)]
      ring
    simp_rw [hrew, Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_comm
  have hhoriz :
      ∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L,
        (wind (g i j) (g (i + 1) j) - wind (g i (j + 1)) (g (i + 1) (j + 1))) =
      (∑ i ∈ Finset.range L, wind (g i 0) (g (i + 1) 0)) -
      (∑ i ∈ Finset.range L, wind (g i L) (g (i + 1) L)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact Finset.sum_range_sub' (fun j => wind (g i j) (g (i + 1) j)) L
  have hvert :
      ∑ j ∈ Finset.range L, ∑ i ∈ Finset.range L,
        (wind (g (i + 1) j) (g (i + 1) (j + 1)) - wind (g i j) (g i (j + 1))) =
      (∑ j ∈ Finset.range L, wind (g L j) (g L (j + 1))) -
      (∑ j ∈ Finset.range L, wind (g 0 j) (g 0 (j + 1))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact Finset.sum_range_sub (fun i => wind (g i j) (g i (j + 1))) L
  linarith

private lemma sum_range_mod_two (n : ℕ) (h : ℕ → ℤ) (hh : ∀ i < n, h i % 2 = 1) :
    (∑ i ∈ Finset.range n, h i) % 2 = (n : ℤ) % 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have h1 := ih (fun i hi => hh i (by omega))
    have h2 := hh k (by omega)
    omega

private def clamp (R : ℕ) (k : ℕ) : Fin (2 * R + 2) :=
  ⟨min k (2 * R + 1), by omega⟩

private lemma clamp_val {R k : ℕ} (hk : k ≤ 2 * R + 1) : (clamp R k).val = k := by
  simp [clamp, Nat.min_eq_left hk]

private lemma clamp_rev {R k : ℕ} (hk : k ≤ 2 * R + 1) :
    (clamp R k).rev = clamp R (2 * R + 1 - k) := by
  apply Fin.ext
  simp only [Fin.val_rev, clamp]
  omega

private lemma projCube_not_colorable_three (R : ℕ) : ¬ (projCube R).Colorable 3 := by
  rintro ⟨col⟩
  let L := 2 * R + 1
  let liftCol : CubeVert R → Fin 3 := fun p =>
    if hx : p.1.1.val ≤ R then col ⟨p, hx⟩
    else col ⟨⟨ptTau p.1, onBoundary_ptTau p.2⟩, by
      simp only [ptTau, Fin.val_rev]
      have := p.1.1.isLt
      omega⟩
  have hlift_tau : ∀ p : CubeVert R, liftCol ⟨ptTau p.1, onBoundary_ptTau p.2⟩ = liftCol p := by
    intro p
    dsimp only [liftCol]
    split_ifs with h1 h2 h3
    · exfalso
      simp only [ptTau, Fin.val_rev] at h1
      have := p.1.1.isLt
      omega
    · congr 1
    · congr 1
      apply Subtype.ext
      apply Subtype.ext
      exact ptTau_invol p.1
    · exfalso
      simp only [ptTau, Fin.val_rev] at h1
      have := p.1.1.isLt
      omega
  have hlift_adj : ∀ p q : CubeVert R, ptAdj p.1 q.1 → liftCol p ≠ liftCol q := by
    intro p q hpq
    dsimp only [liftCol]
    split_ifs with hp hq hq'
    · exact col.valid (Or.inl hpq)
    · exact col.valid (Or.inr (by simpa [ptTau_invol] using hpq))
    · refine col.valid (Or.inr ?_)
      exact ptAdj_ptTau.mpr hpq
    · exact col.valid (Or.inl (ptAdj_ptTau.mpr hpq))
  let f : CubePt R → Fin 3 := fun p =>
    if hp : OnBoundary R p then liftCol ⟨p, hp⟩ else 0
  have hf_tau : ∀ p : CubePt R, OnBoundary R p → f (ptTau p) = f p := by
    intro p hp
    simp only [f, hp, onBoundary_ptTau hp, ↓reduceDIte]
    exact hlift_tau ⟨p, hp⟩
  have hf_adj : ∀ p q : CubePt R, OnBoundary R p → OnBoundary R q → ptAdj p q → f p ≠ f q := by
    intro p q hp hq hpq
    simp only [f, hp, hq, ↓reduceDIte]
    exact hlift_adj ⟨p, hp⟩ ⟨q, hq⟩ hpq
  let gz : ℕ → ℕ → Fin 3 := fun i j => f (clamp R i, clamp R j, clamp R 0)
  let gx : ℕ → ℕ → Fin 3 := fun i j => f (clamp R 0, clamp R i, clamp R j)
  let gy : ℕ → ℕ → Fin 3 := fun i j => f (clamp R j, clamp R 0, clamp R i)
  have hgz_eq := grid_greens_theorem L gz
    (fun i hi j hj => hf_adj _ _ (by simp [OnBoundary, clamp_val])
      (by simp [OnBoundary, clamp_val])
      (by unfold ptAdj natDist; simp [clamp_val (by omega : i ≤ L),
        clamp_val (by omega : i + 1 ≤ L), clamp_val hj, clamp_val (by omega : 0 ≤ L)]))
    (fun i hi j hj => hf_adj _ _ (by simp [OnBoundary, clamp_val])
      (by simp [OnBoundary, clamp_val])
      (by unfold ptAdj natDist; simp [clamp_val hi, clamp_val (by omega : j ≤ L),
        clamp_val (by omega : j + 1 ≤ L), clamp_val (by omega : 0 ≤ L)]))
  have hgx_eq := grid_greens_theorem L gx
    (fun i hi j hj => hf_adj _ _ (by simp [OnBoundary, clamp_val])
      (by simp [OnBoundary, clamp_val])
      (by unfold ptAdj natDist; simp [clamp_val (by omega : 0 ≤ L),
        clamp_val (by omega : i ≤ L), clamp_val (by omega : i + 1 ≤ L), clamp_val hj]))
    (fun i hi j hj => hf_adj _ _ (by simp [OnBoundary, clamp_val])
      (by simp [OnBoundary, clamp_val])
      (by unfold ptAdj natDist; simp [clamp_val (by omega : 0 ≤ L),
        clamp_val hi, clamp_val (by omega : j ≤ L), clamp_val (by omega : j + 1 ≤ L)]))
  have hgy_eq := grid_greens_theorem L gy
    (fun i hi j hj => hf_adj _ _ (by simp [OnBoundary, clamp_val])
      (by simp [OnBoundary, clamp_val])
      (by unfold ptAdj natDist; simp [clamp_val hj, clamp_val (by omega : 0 ≤ L),
        clamp_val (by omega : i ≤ L), clamp_val (by omega : i + 1 ≤ L)]))
    (fun i hi j hj => hf_adj _ _ (by simp [OnBoundary, clamp_val])
      (by simp [OnBoundary, clamp_val])
      (by unfold ptAdj natDist; simp [clamp_val (by omega : j ≤ L),
        clamp_val (by omega : j + 1 ≤ L), clamp_val (by omega : 0 ≤ L), clamp_val hi]))
  let B1 : ℤ := ∑ j ∈ Finset.range L, wind (gz L j) (gz L (j + 1))
  let B2 : ℤ := ∑ i ∈ Finset.range L, wind (gz i L) (gz (i + 1) L)
  let B3 : ℤ := ∑ j ∈ Finset.range L, wind (gx L j) (gx L (j + 1))
  let B4 : ℤ := ∑ i ∈ Finset.range L, wind (gx i L) (gx (i + 1) L)
  let B5 : ℤ := ∑ j ∈ Finset.range L, wind (gy L j) (gy L (j + 1))
  let B6 : ℤ := ∑ i ∈ Finset.range L, wind (gy i L) (gy (i + 1) L)
  have hB4 : B4 = -B1 := by
    dsimp only [B4, B1, gx, gz]
    rw [← Finset.sum_neg_distrib, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    have hb1 : OnBoundary R (clamp R L, clamp R i, clamp R 0) := by
      simp [OnBoundary, clamp_val]
    have hb2 : OnBoundary R (clamp R L, clamp R (i + 1), clamp R 0) := by
      simp [OnBoundary, clamp_val]
    rw [← hf_tau _ hb1, ← hf_tau _ hb2]
    simp only [ptTau, clamp_rev (by omega : 0 ≤ L), clamp_rev (by omega : i ≤ L),
      clamp_rev (by omega : i + 1 ≤ L), clamp_rev (by omega : L ≤ L)]
    have hsub1 : L - 0 = L := by omega
    have hsub2 : L - L = 0 := by omega
    have hsub3 : L - i = L - 1 - i + 1 := by omega
    have hsub4 : L - (i + 1) = L - 1 - i := by omega
    rw [hsub1, hsub2, hsub3, hsub4, wind_antisymm]
  have hB5 : B5 = -B2 := by
    dsimp only [B5, B2, gy, gz]
    rw [← Finset.sum_neg_distrib, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hb1 : OnBoundary R (clamp R j, clamp R L, clamp R 0) := by
      simp [OnBoundary, clamp_val]
    have hb2 : OnBoundary R (clamp R (j + 1), clamp R L, clamp R 0) := by
      simp [OnBoundary, clamp_val]
    rw [← hf_tau _ hb1, ← hf_tau _ hb2]
    simp only [ptTau, clamp_rev (by omega : 0 ≤ L), clamp_rev (by omega : j ≤ L),
      clamp_rev (by omega : j + 1 ≤ L), clamp_rev (by omega : L ≤ L)]
    have hsub1 : L - 0 = L := by omega
    have hsub2 : L - L = 0 := by omega
    have hsub3 : L - j = L - 1 - j + 1 := by omega
    have hsub4 : L - (j + 1) = L - 1 - j := by omega
    rw [hsub1, hsub2, hsub3, hsub4, wind_antisymm]
  have hB6 : B6 = -B3 := by
    dsimp only [B6, B3, gy, gx]
    rw [← Finset.sum_neg_distrib, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    have hb1 : OnBoundary R (clamp R 0, clamp R L, clamp R i) := by
      simp [OnBoundary, clamp_val]
    have hb2 : OnBoundary R (clamp R 0, clamp R L, clamp R (i + 1)) := by
      simp [OnBoundary, clamp_val]
    rw [← hf_tau _ hb1, ← hf_tau _ hb2]
    simp only [ptTau, clamp_rev (by omega : 0 ≤ L), clamp_rev (by omega : i ≤ L),
      clamp_rev (by omega : i + 1 ≤ L), clamp_rev (by omega : L ≤ L)]
    have hsub1 : L - 0 = L := by omega
    have hsub2 : L - L = 0 := by omega
    have hsub3 : L - i = L - 1 - i + 1 := by omega
    have hsub4 : L - (i + 1) = L - 1 - i := by omega
    rw [hsub1, hsub2, hsub3, hsub4, wind_antisymm]
  have hsum_zero : B1 - B2 + B3 = 0 := by
    have h1 :
        (∑ i ∈ Finset.range L, wind (gz i 0) (gz (i + 1) 0)) + B1 - B2 -
        (∑ j ∈ Finset.range L, wind (gz 0 j) (gz 0 (j + 1))) = 0 := hgz_eq
    have h2 :
        (∑ i ∈ Finset.range L, wind (gz 0 i) (gz 0 (i + 1))) + B3 - B4 -
        (∑ j ∈ Finset.range L, wind (gx 0 j) (gx 0 (j + 1))) = 0 := hgx_eq
    have h3 :
        (∑ i ∈ Finset.range L, wind (gx 0 i) (gx 0 (i + 1))) + B5 - B6 -
        (∑ j ∈ Finset.range L, wind (gz j 0) (gz (j + 1) 0)) = 0 := hgy_eq
    linarith
  have hB1_odd : B1 % 2 = 1 := by
    have hmod := sum_range_mod_two L (fun j => wind (gz L j) (gz L (j + 1))) fun j hj =>
      wind_mod_two (hf_adj _ _ (by simp [OnBoundary, clamp_val])
        (by simp [OnBoundary, clamp_val])
        (by unfold ptAdj natDist; simp [clamp_val (by omega : L ≤ L),
          clamp_val (by omega : j ≤ L), clamp_val (by omega : j + 1 ≤ L),
          clamp_val (by omega : 0 ≤ L)]))
    omega
  have hB2_odd : B2 % 2 = 1 := by
    have hmod := sum_range_mod_two L (fun i => wind (gz i L) (gz (i + 1) L)) fun i hi =>
      wind_mod_two (hf_adj _ _ (by simp [OnBoundary, clamp_val])
        (by simp [OnBoundary, clamp_val])
        (by unfold ptAdj natDist; simp [clamp_val (by omega : i ≤ L),
          clamp_val (by omega : i + 1 ≤ L), clamp_val (by omega : L ≤ L),
          clamp_val (by omega : 0 ≤ L)]))
    omega
  have hB3_odd : B3 % 2 = 1 := by
    have hmod := sum_range_mod_two L (fun j => wind (gx L j) (gx L (j + 1))) fun j hj =>
      wind_mod_two (hf_adj _ _ (by simp [OnBoundary, clamp_val])
        (by simp [OnBoundary, clamp_val])
        (by unfold ptAdj natDist; simp [clamp_val (by omega : 0 ≤ L),
          clamp_val (by omega : L ≤ L), clamp_val (by omega : j ≤ L),
          clamp_val (by omega : j + 1 ≤ L)]))
    omega
  omega

/-! ### Part 2: Degree bound and nearly-bipartite subgraphs of `projCube R` -/

private def toZ {R : ℕ} (p : CubePt R) : ℤ × ℤ × ℤ :=
  ((p.1.val : ℤ), (p.2.1.val : ℤ), (p.2.2.val : ℤ))

private lemma toZ_injective {R : ℕ} : Function.Injective (@toZ R) := by
  intro p q h
  rcases p with ⟨x₁, y₁, z₁⟩
  rcases q with ⟨x₂, y₂, z₂⟩
  simp only [toZ, Prod.mk.injEq, Nat.cast_inj] at h
  exact Prod.ext (Fin.ext h.1) (Prod.ext (Fin.ext h.2.1) (Fin.ext h.2.2))

private def zNeighbors (p : ℤ × ℤ × ℤ) : Finset (ℤ × ℤ × ℤ) :=
  {(p.1 + 1, p.2.1, p.2.2), (p.1 - 1, p.2.1, p.2.2),
   (p.1, p.2.1 + 1, p.2.2), (p.1, p.2.1 - 1, p.2.2),
   (p.1, p.2.1, p.2.2 + 1), (p.1, p.2.1, p.2.2 - 1)}

private lemma card_zNeighbors_le (p : ℤ × ℤ × ℤ) : (zNeighbors p).card ≤ 6 := by
  unfold zNeighbors
  exact (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ <|
    (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ <|
    (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ <|
    (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ <|
    (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ <| by simp

private lemma natDist_eq_zero_iff (a b : ℕ) : natDist a b = 0 ↔ a = b := by
  unfold natDist; omega

private lemma natDist_eq_one_iff (a b : ℕ) : natDist a b = 1 ↔ a = b + 1 ∨ b = a + 1 := by
  unfold natDist; omega

private lemma ptAdj_cases {R : ℕ} {p q : CubePt R} (h : ptAdj p q) :
    ((p.1.val = q.1.val + 1 ∨ q.1.val = p.1.val + 1) ∧ p.2.1.val = q.2.1.val ∧ p.2.2.val = q.2.2.val) ∨
    (p.1.val = q.1.val ∧ (p.2.1.val = q.2.1.val + 1 ∨ q.2.1.val = p.2.1.val + 1) ∧ p.2.2.val = q.2.2.val) ∨
    (p.1.val = q.1.val ∧ p.2.1.val = q.2.1.val ∧ (p.2.2.val = q.2.2.val + 1 ∨ q.2.2.val = p.2.2.val + 1)) := by
  unfold ptAdj at h
  have hcases :
      (natDist p.1.val q.1.val = 1 ∧ natDist p.2.1.val q.2.1.val = 0 ∧ natDist p.2.2.val q.2.2.val = 0) ∨
      (natDist p.1.val q.1.val = 0 ∧ natDist p.2.1.val q.2.1.val = 1 ∧ natDist p.2.2.val q.2.2.val = 0) ∨
      (natDist p.1.val q.1.val = 0 ∧ natDist p.2.1.val q.2.1.val = 0 ∧ natDist p.2.2.val q.2.2.val = 1) := by
    omega
  simpa only [natDist_eq_zero_iff, natDist_eq_one_iff] using hcases

private lemma toZ_mem_zNeighbors {R : ℕ} {p q : CubePt R} (h : ptAdj p q) :
    toZ q ∈ zNeighbors (toZ p) := by
  simp only [toZ, zNeighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  rcases ptAdj_cases h with ⟨hx | hx, hy, hz⟩ | ⟨hx, hy | hy, hz⟩ | ⟨hx, hy, hz | hz⟩ <;> omega

private lemma projCube_degree_le (R : ℕ) [DecidableRel (projCube R).Adj] (u : ProjVert R) :
    (projCube R).degree u ≤ 6 := by
  rw [SimpleGraph.degree]
  let f : ProjVert R → ℤ × ℤ × ℤ := fun v =>
    if ptAdj u.1.1 v.1.1 then toZ v.1.1 else toZ (ptTau v.1.1)
  have hmaps : Set.MapsTo f ((projCube R).neighborFinset u) (zNeighbors (toZ u.1.1)) := by
    intro v hv
    rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hv
    dsimp only [f]
    split_ifs with h
    · exact toZ_mem_zNeighbors h
    · exact toZ_mem_zNeighbors (hv.resolve_left h)
  have hinj : Set.InjOn f ((projCube R).neighborFinset u) := by
    intro v₁ _ v₂ _ heq
    dsimp only [f] at heq
    split_ifs at heq with h₁ h₂ h₂
    · have hp := toZ_injective heq
      exact Subtype.ext (Subtype.ext hp)
    · exfalso
      have hp := toZ_injective heq
      have hx : v₁.1.1.1.val = (ptTau v₂.1.1).1.val := congrArg (fun p => p.1.val) hp
      simp only [ptTau, Fin.val_rev] at hx
      have hv₁ := v₁.2; have hv₂ := v₂.2; have hlt := v₂.1.1.1.isLt
      omega
    · exfalso
      have hp := toZ_injective heq
      have hx : (ptTau v₁.1.1).1.val = v₂.1.1.1.val := congrArg (fun p => p.1.val) hp
      simp only [ptTau, Fin.val_rev] at hx
      have hv₁ := v₁.2; have hv₂ := v₂.2; have hlt := v₁.1.1.1.isLt
      omega
    · have hp := toZ_injective heq
      have hpp : v₁.1.1 = v₂.1.1 := by
        have := congrArg ptTau hp
        simpa [ptTau_invol] using this
      exact Subtype.ext (Subtype.ext hpp)
  exact (Finset.card_le_card_of_injOn f hmaps hinj).trans (card_zNeighbors_le _)

open scoped Classical in
private lemma subgraph_card_edges_le (R : ℕ) (H : (projCube R).Subgraph) :
    H.coe.edgeFinset.card ≤ 3 * Fintype.card H.verts := by
  have hdeg : ∀ v : H.verts, H.coe.degree v ≤ 6 := by
    intro v
    rw [SimpleGraph.degree]
    have hcard : (H.coe.neighborFinset v).card ≤ ((projCube R).neighborFinset v.1).card := by
      refine Finset.card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h => Subtype.ext h)
      intro w hw
      rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hw ⊢
      exact H.adj_sub hw
    exact hcard.trans (projCube_degree_le R v.1)
  have hsum : ∑ v : H.verts, H.coe.degree v = 2 * H.coe.edgeFinset.card := by
    convert H.coe.sum_degrees_eq_twice_card_edges
  have hle : ∑ v : H.verts, H.coe.degree v ≤ ∑ _v : H.verts, 6 :=
    Finset.sum_le_sum fun v _ => hdeg v
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hle
  omega

/-! ### Antipodal half-space 2-colorings and averaging bound -/

private def coord (R : ℕ) (x : Fin (2 * R + 2)) : ℤ :=
  2 * (x.val : ℤ) - (2 * R + 1 : ℤ)

private lemma coord_rev (R : ℕ) (x : Fin (2 * R + 2)) :
    coord R x.rev = -coord R x := by
  unfold coord
  simp only [Fin.val_rev]
  have hx := x.isLt
  omega

private lemma coord_ne_zero (R : ℕ) (x : Fin (2 * R + 2)) : coord R x ≠ 0 := by
  unfold coord
  omega

private def dot (R : ℕ) (n : ℤ × ℤ × ℤ) (p : CubePt R) : ℤ :=
  n.1 * coord R p.1 + n.2.1 * coord R p.2.1 + n.2.2 * coord R p.2.2

private lemma dot_ptTau (R : ℕ) (n : ℤ × ℤ × ℤ) (p : CubePt R) :
    dot R n (ptTau p) = -dot R n p := by
  rcases p with ⟨x, y, z⟩
  unfold dot ptTau
  rw [coord_rev, coord_rev, coord_rev]
  ring

private def signDir (R : ℕ) (n : ℤ × ℤ × ℤ) (p : CubePt R) : Bool :=
  if dot R n p ≠ 0 then decide (0 < dot R n p) else decide (0 < coord R p.1)

private lemma signDir_ptTau (R : ℕ) (n : ℤ × ℤ × ℤ) (p : CubePt R) :
    signDir R n (ptTau p) = !(signDir R n p) := by
  unfold signDir
  rw [dot_ptTau]
  have hcx : coord R (ptTau p).1 = -coord R p.1 := coord_rev R p.1
  rw [hcx]
  have hne := coord_ne_zero R p.1
  by_cases hd : dot R n p = 0
  · simp only [hd, neg_zero, ne_eq, not_true_eq_false, ↓reduceIte]
    by_cases h : 0 < coord R p.1
    · simp [h]; omega
    · simp [h]; omega
  · have hnd : -dot R n p ≠ 0 := neg_ne_zero.mpr hd
    simp only [hd, hnd, ne_eq, not_false_eq_true, ↓reduceIte]
    by_cases h : 0 < dot R n p
    · simp [h]; omega
    · simp [h]; omega

private def ptParity {R : ℕ} (p : CubePt R) : Bool :=
  decide ((p.1.val + p.2.1.val + p.2.2.val) % 2 = 1)

private lemma ptParity_ptTau {R : ℕ} (p : CubePt R) : ptParity (ptTau p) = !(ptParity p) := by
  rcases p with ⟨x, y, z⟩
  unfold ptParity ptTau
  simp only [Fin.val_rev]
  have hx := x.isLt; have hy := y.isLt; have hz := z.isLt
  by_cases h : (x.val + y.val + z.val) % 2 = 1
  · simp [h]; omega
  · simp [h]; omega

private lemma ptParity_ne_of_ptAdj {R : ℕ} {p q : CubePt R} (h : ptAdj p q) :
    ptParity p ≠ ptParity q := by
  rcases p with ⟨x₁, y₁, z₁⟩
  rcases q with ⟨x₂, y₂, z₂⟩
  unfold ptAdj natDist at h
  dsimp only at h
  unfold ptParity
  intro heq
  by_cases h1 : (x₁.val + y₁.val + z₁.val) % 2 = 1
  · simp [h1] at heq
    omega
  · simp [h1] at heq
    omega

private def cutColor (R : ℕ) (n : ℤ × ℤ × ℤ) (p : CubePt R) : Fin 2 :=
  if xor (ptParity p) (signDir R n p) then 1 else 0

private lemma cutColor_ptTau (R : ℕ) (n : ℤ × ℤ × ℤ) (p : CubePt R) :
    cutColor R n (ptTau p) = cutColor R n p := by
  unfold cutColor
  rw [ptParity_ptTau, signDir_ptTau]
  cases ptParity p <;> cases signDir R n p <;> rfl

private def boxInterval (R : ℕ) : Finset ℤ :=
  Finset.Icc (-(2 * R + 1 : ℤ)) (2 * R + 1 : ℤ)

private lemma card_boxInterval (R : ℕ) : (boxInterval R).card = 4 * R + 3 := by
  unfold boxInterval
  rw [Int.card_Icc]
  omega

private def box (R : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  boxInterval R ×ˢ (boxInterval R ×ˢ boxInterval R)

private lemma card_box (R : ℕ) : (box R).card = (4 * R + 3) ^ 3 := by
  unfold box
  rw [Finset.card_product, Finset.card_product, card_boxInterval]
  ring

private lemma box_nonempty (R : ℕ) : (box R).Nonempty := by
  refine ⟨(0, 0, 0), ?_⟩
  simp only [box, boxInterval, Finset.mem_product, Finset.mem_Icc]
  omega

private lemma abs_dot_sub_le {R : ℕ} {n : ℤ × ℤ × ℤ} (hn : n ∈ box R)
    {p q : CubePt R} (hpq : ptAdj p q) :
    |dot R n p - dot R n q| ≤ 2 * (2 * R + 1 : ℤ) := by
  simp only [box, boxInterval, Finset.mem_product, Finset.mem_Icc] at hn
  rcases hn with ⟨⟨ha₁, ha₂⟩, ⟨hb₁, hb₂⟩, ⟨hc₁, hc₂⟩⟩
  have hdiff :
      dot R n p - dot R n q =
      2 * (n.1 * ((p.1.val : ℤ) - q.1.val) + n.2.1 * ((p.2.1.val : ℤ) - q.2.1.val) +
        n.2.2 * ((p.2.2.val : ℤ) - q.2.2.val)) := by
    unfold dot coord; ring
  rw [hdiff, abs_le]
  rcases ptAdj_cases hpq with ⟨hx | hx, hy, hz⟩ | ⟨hx, hy | hy, hz⟩ | ⟨hx, hy, hz | hz⟩ <;>
    rw [hx, hy, hz] <;> push_cast <;> constructor <;> linarith

private lemma abs_dot_le_of_cutColor_eq {R : ℕ} {n : ℤ × ℤ × ℤ} (hn : n ∈ box R)
    {p q : CubePt R} (hpq : ptAdj p q) (hcol : cutColor R n p = cutColor R n q) :
    |dot R n p| ≤ 2 * (2 * R + 1 : ℤ) := by
  have hpar := ptParity_ne_of_ptAdj hpq
  have hsign : signDir R n p ≠ signDir R n q := by
    intro hs
    unfold cutColor at hcol
    rw [hs] at hcol
    revert hpar hcol
    cases ptParity p <;> cases ptParity q <;> cases signDir R n q <;> simp
  have hdiff := abs_dot_sub_le hn hpq
  rw [abs_le] at hdiff ⊢
  by_contra hnot
  have hor : dot R n p > 2 * (2 * R + 1 : ℤ) ∨ dot R n p < -(2 * (2 * R + 1 : ℤ)) := by
    omega
  rcases hor with hpos | hneg
  · have hqpos : 0 < dot R n q := by omega
    have hppos : 0 < dot R n p := by omega
    apply hsign
    simp [signDir, show dot R n p ≠ 0 by omega, show dot R n q ≠ 0 by omega, hppos, hqpos]
  · have hqneg : dot R n q < 0 := by omega
    have hpneg : dot R n p < 0 := by omega
    apply hsign
    simp [signDir, show dot R n p ≠ 0 by omega, show dot R n q ≠ 0 by omega,
      show ¬ (0 < dot R n p) by omega, show ¬ (0 < dot R n q) by omega]

private lemma card_linear_filter_le (R : ℕ) (c T : ℤ)
    (hc : |c| = (2 * R + 1 : ℤ)) :
    ((boxInterval R).filter (fun a => |a * c + T| ≤ 2 * (2 * R + 1 : ℤ))).card ≤ 5 := by
  set S := (boxInterval R).filter (fun a => |a * c + T| ≤ 2 * (2 * R + 1 : ℤ))
  by_cases hS : S.Nonempty
  · let m := S.min' hS
    have hm_mem : m ∈ S := Finset.min'_mem S hS
    have hm_le : |m * c + T| ≤ 2 * (2 * R + 1 : ℤ) := (Finset.mem_filter.mp hm_mem).2
    have hsub : S ⊆ Finset.Icc m (m + 4) := by
      intro a ha
      rw [Finset.mem_Icc]
      have hma : m ≤ a := Finset.min'_le S a ha
      have ha_le : |a * c + T| ≤ 2 * (2 * R + 1 : ℤ) := (Finset.mem_filter.mp ha).2
      rw [abs_le] at ha_le hm_le
      have hc_cases : c = (2 * R + 1 : ℤ) ∨ c = -(2 * R + 1 : ℤ) := eq_or_eq_neg_of_abs_eq hc
      have hLpos : (0 : ℤ) < 2 * R + 1 := by omega
      refine ⟨hma, ?_⟩
      rcases hc_cases with rfl | rfl <;> nlinarith
    have hcard : (Finset.Icc m (m + 4)).card = 5 := by
      rw [Int.card_Icc]
      omega
    exact (Finset.card_le_card hsub).trans (le_of_eq hcard)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    simp

private lemma card_box_dot_le (R : ℕ) (u : CubeVert R) :
    ((box R).filter (fun n => |dot R n u.1| ≤ 2 * (2 * R + 1 : ℤ))).card ≤
      5 * (4 * R + 3) ^ 2 := by
  have hbd : |coord R u.1.1| = (2 * R + 1 : ℤ) ∨
      |coord R u.1.2.1| = (2 * R + 1 : ℤ) ∨
      |coord R u.1.2.2| = (2 * R + 1 : ℤ) := by
    have hu := u.2
    unfold OnBoundary at hu
    unfold coord
    rcases hu with h | h | h | h | h | h
    · left; rw [h]; push_cast; rw [abs_of_nonpos (by omega)]; omega
    · left; rw [h]; push_cast; rw [abs_of_nonneg (by omega)]; omega
    · right; left; rw [h]; push_cast; rw [abs_of_nonpos (by omega)]; omega
    · right; left; rw [h]; push_cast; rw [abs_of_nonneg (by omega)]; omega
    · right; right; rw [h]; push_cast; rw [abs_of_nonpos (by omega)]; omega
    · right; right; rw [h]; push_cast; rw [abs_of_nonneg (by omega)]; omega
  rw [Finset.card_filter]
  unfold box
  rw [Finset.sum_product]
  simp_rw [Finset.sum_product]
  rcases hbd with hx | hy | hz
  · rw [Finset.sum_comm]
    have hstep :
        ∑ b ∈ boxInterval R, ∑ a ∈ boxInterval R, ∑ c ∈ boxInterval R,
          (if |dot R (a, b, c) u.1| ≤ 2 * (2 * R + 1 : ℤ) then 1 else 0) =
        ∑ b ∈ boxInterval R, ∑ c ∈ boxInterval R, ∑ a ∈ boxInterval R,
          (if |a * coord R u.1.1 + (b * coord R u.1.2.1 + c * coord R u.1.2.2)| ≤
            2 * (2 * R + 1 : ℤ) then 1 else 0) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
      simp only [dot, add_assoc]
    rw [hstep]
    have hle :
        ∑ b ∈ boxInterval R, ∑ c ∈ boxInterval R, ∑ a ∈ boxInterval R,
          (if |a * coord R u.1.1 + (b * coord R u.1.2.1 + c * coord R u.1.2.2)| ≤
            2 * (2 * R + 1 : ℤ) then 1 else 0) ≤
        ∑ _b ∈ boxInterval R, ∑ _c ∈ boxInterval R, 5 := by
      refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ => ?_
      rw [← Finset.card_filter]
      exact card_linear_filter_le R (coord R u.1.1)
        (b * coord R u.1.2.1 + c * coord R u.1.2.2) hx
    refine hle.trans ?_
    simp only [Finset.sum_const, card_boxInterval, smul_eq_mul]
    nlinarith
  · have hstep :
        ∑ a ∈ boxInterval R, ∑ b ∈ boxInterval R, ∑ c ∈ boxInterval R,
          (if |dot R (a, b, c) u.1| ≤ 2 * (2 * R + 1 : ℤ) then 1 else 0) =
        ∑ a ∈ boxInterval R, ∑ c ∈ boxInterval R, ∑ b ∈ boxInterval R,
          (if |b * coord R u.1.2.1 + (a * coord R u.1.1 + c * coord R u.1.2.2)| ≤
            2 * (2 * R + 1 : ℤ) then 1 else 0) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => ?_
      have heq : dot R (a, b, c) u.1 =
          b * coord R u.1.2.1 + (a * coord R u.1.1 + c * coord R u.1.2.2) := by
        unfold dot; ring
      rw [heq]
    rw [hstep]
    have hle :
        ∑ a ∈ boxInterval R, ∑ c ∈ boxInterval R, ∑ b ∈ boxInterval R,
          (if |b * coord R u.1.2.1 + (a * coord R u.1.1 + c * coord R u.1.2.2)| ≤
            2 * (2 * R + 1 : ℤ) then 1 else 0) ≤
        ∑ _a ∈ boxInterval R, ∑ _c ∈ boxInterval R, 5 := by
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun c _ => ?_
      rw [← Finset.card_filter]
      exact card_linear_filter_le R (coord R u.1.2.1)
        (a * coord R u.1.1 + c * coord R u.1.2.2) hy
    refine hle.trans ?_
    simp only [Finset.sum_const, card_boxInterval, smul_eq_mul]
    nlinarith
  · have hstep :
        ∑ a ∈ boxInterval R, ∑ b ∈ boxInterval R, ∑ c ∈ boxInterval R,
          (if |dot R (a, b, c) u.1| ≤ 2 * (2 * R + 1 : ℤ) then 1 else 0) =
        ∑ a ∈ boxInterval R, ∑ b ∈ boxInterval R, ∑ c ∈ boxInterval R,
          (if |c * coord R u.1.2.2 + (a * coord R u.1.1 + b * coord R u.1.2.1)| ≤
            2 * (2 * R + 1 : ℤ) then 1 else 0) := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => ?_
      have heq : dot R (a, b, c) u.1 =
          c * coord R u.1.2.2 + (a * coord R u.1.1 + b * coord R u.1.2.1) := by
        unfold dot; ring
      rw [heq]
    rw [hstep]
    have hle :
        ∑ a ∈ boxInterval R, ∑ b ∈ boxInterval R, ∑ c ∈ boxInterval R,
          (if |c * coord R u.1.2.2 + (a * coord R u.1.1 + b * coord R u.1.2.1)| ≤
            2 * (2 * R + 1 : ℤ) then 1 else 0) ≤
        ∑ _a ∈ boxInterval R, ∑ _b ∈ boxInterval R, 5 := by
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
      rw [← Finset.card_filter]
      exact card_linear_filter_le R (coord R u.1.2.2)
        (a * coord R u.1.1 + b * coord R u.1.2.1) hz
    refine hle.trans ?_
    simp only [Finset.sum_const, card_boxInterval, smul_eq_mul]
    nlinarith

private def isBadEdge {R : ℕ} (H : (projCube R).Subgraph) (n : ℤ × ℤ × ℤ) :
    Sym2 H.verts → Prop :=
  Sym2.lift ⟨fun x y => cutColor R n x.1.1.1 = cutColor R n y.1.1.1,
    fun _ _ => propext eq_comm⟩

open scoped Classical in
private lemma nearly_bipartite_aux (R : ℕ) (H : (projCube R).Subgraph)
    (E₀ : Finset (Sym2 H.verts)) (m : ℕ)
    (hmemE₀ : ∀ e : Sym2 H.verts, e ∈ E₀ ↔ e ∈ H.coe.edgeSet)
    (hcardE₀ : E₀.card ≤ 3 * m) :
    ∃ E : Finset (Sym2 H.verts),
      (∀ e ∈ E, e ∈ H.coe.edgeSet) ∧
      (4 * R + 3) * E.card ≤ 15 * m ∧
      (H.coe.deleteEdges E).Colorable 2 := by
  let badEdges : ℤ × ℤ × ℤ → Finset (Sym2 H.verts) := fun n =>
    E₀.filter (isBadEdge H n)
  have hedge_bound : ∀ e ∈ E₀,
      ((box R).filter (fun n => isBadEdge H n e)).card ≤ 5 * (4 * R + 3) ^ 2 := by
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      have hadj : (projCube R).Adj x.1 y.1 := H.adj_sub ((hmemE₀ s(x, y)).mp he)
      have hsub : (box R).filter (fun n => isBadEdge H n s(x, y)) ⊆
          (box R).filter (fun n => |dot R n x.1.1.1| ≤ 2 * (2 * R + 1 : ℤ)) := by
        intro n hn
        rw [Finset.mem_filter] at hn ⊢
        refine ⟨hn.1, ?_⟩
        have hcol : cutColor R n x.1.1.1 = cutColor R n y.1.1.1 := hn.2
        rcases hadj with h1 | h2
        · exact abs_dot_le_of_cutColor_eq hn.1 h1 hcol
        · exact abs_dot_le_of_cutColor_eq hn.1 h2 (by rw [hcol, cutColor_ptTau])
      exact (Finset.card_le_card hsub).trans (card_box_dot_le R x.1.1)
  have hsum_le :
      ∑ n ∈ box R, (badEdges n).card ≤ 15 * m * (4 * R + 3) ^ 2 := by
    have hswap :
        ∑ n ∈ box R, (badEdges n).card =
        ∑ e ∈ E₀, ((box R).filter (fun n => isBadEdge H n e)).card := by
      simp_rw [badEdges, Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap]
    have h1 :
        ∑ e ∈ E₀, ((box R).filter (fun n => isBadEdge H n e)).card ≤
        E₀.card * (5 * (4 * R + 3) ^ 2) := by
      calc ∑ e ∈ E₀, ((box R).filter (fun n => isBadEdge H n e)).card
          ≤ ∑ _e ∈ E₀, 5 * (4 * R + 3) ^ 2 := Finset.sum_le_sum hedge_bound
        _ = E₀.card * (5 * (4 * R + 3) ^ 2) := by simp
    have h3 : E₀.card * (5 * (4 * R + 3) ^ 2) ≤
        (3 * m) * (5 * (4 * R + 3) ^ 2) :=
      Nat.mul_le_mul_right _ hcardE₀
    calc ∑ e ∈ E₀, ((box R).filter (fun n => isBadEdge H n e)).card
        ≤ (3 * m) * (5 * (4 * R + 3) ^ 2) := h1.trans h3
      _ = 15 * m * (4 * R + 3) ^ 2 := by ring
  obtain ⟨n₀, _hn₀_mem, hn₀_min⟩ :=
    Finset.exists_min_image (box R) (fun n => (badEdges n).card) (box_nonempty R)
  refine ⟨badEdges n₀, fun e he => (hmemE₀ e).mp (Finset.filter_subset _ _ he), ?_, ?_⟩
  · have hmul : (box R).card * (badEdges n₀).card ≤ ∑ n ∈ box R, (badEdges n).card := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun n hn => hn₀_min n hn
    rw [card_box R] at hmul
    have hcomb : ((4 * R + 3) * (badEdges n₀).card) * (4 * R + 3) ^ 2 ≤
        (15 * m) * (4 * R + 3) ^ 2 := by
      calc ((4 * R + 3) * (badEdges n₀).card) * (4 * R + 3) ^ 2
          = (4 * R + 3) ^ 3 * (badEdges n₀).card := by ring
        _ ≤ ∑ n ∈ box R, (badEdges n).card := hmul
        _ ≤ 15 * m * (4 * R + 3) ^ 2 := hsum_le
    exact Nat.le_of_mul_le_mul_right hcomb (by positivity)
  · refine ⟨SimpleGraph.Coloring.mk (G := H.coe.deleteEdges (badEdges n₀))
      (fun x => cutColor R n₀ x.1.1.1) ?_⟩
    intro x y hadj
    rw [SimpleGraph.deleteEdges_adj] at hadj
    intro hcol
    apply hadj.2
    rw [Finset.mem_coe, Finset.mem_filter]
    exact ⟨(hmemE₀ s(x, y)).mpr hadj.1, hcol⟩

open scoped Classical in
private lemma projCube_subgraph_nearly_bipartite (R : ℕ) (H : (projCube R).Subgraph) :
    ∃ E : Finset (Sym2 H.verts),
      (∀ e ∈ E, e ∈ H.coe.edgeSet) ∧
      (4 * R + 3) * E.card ≤ 15 * Fintype.card H.verts ∧
      (H.coe.deleteEdges E).Colorable 2 :=
  nearly_bipartite_aux R H H.coe.edgeFinset (Fintype.card H.verts)
    (fun _ => SimpleGraph.mem_edgeFinset) (subgraph_card_edges_le R H)

/-! ### Main theorems -/

open scoped Classical in
/-- Disproof of the $r = 2$ conjecture: no admissible edge-budget function $g$ for $r = 2$ can
satisfy $n = O(g(n))$. -/
theorem f_asymptotic_2 :
    ¬ ∃ g : ℕ → ℕ, IsAdmissible 2 g ∧
      (fun n : ℕ => (n : ℝ)) =O[atTop] (fun n : ℕ => (g n : ℝ)) := by
  rintro ⟨g, hadm, hbigO⟩
  rw [Asymptotics.isBigO_iff] at hbigO
  rcases hbigO with ⟨C, hEv⟩
  rw [Filter.eventually_atTop] at hEv
  rcases hEv with ⟨M₀, hM₀⟩
  let C₀ : ℕ := max 1 (Nat.ceil C)
  have hlinear : ∀ m ≥ M₀, m ≤ C₀ * g m := by
    intro m hm
    have h1 := hM₀ m hm
    rw [Real.norm_natCast, Real.norm_natCast] at h1
    have hC : C ≤ (C₀ : ℝ) := by
      have hceil : C ≤ (Nat.ceil C : ℝ) := Nat.le_ceil C
      have hmax : (Nat.ceil C : ℝ) ≤ (C₀ : ℝ) := by exact_mod_cast le_max_right 1 (Nat.ceil C)
      linarith
    have h2 : (m : ℝ) ≤ (C₀ : ℝ) * (g m : ℝ) :=
      h1.trans (mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg _))
    exact_mod_cast h2
  let R : ℕ := 4 * (M₀ + C₀) + 1
  have hR_M : 15 * M₀ < 4 * R + 3 := by omega
  have hR_C : 15 * C₀ ≤ 4 * R + 3 := by omega
  let n : ℕ := Fintype.card (ProjVert R)
  let e : ProjVert R ≃ Fin n := Fintype.equivFin (ProjVert R)
  let G : SimpleGraph (Fin n) := {
    Adj := fun i j => (projCube R).Adj (e.symm i) (e.symm j)
    symm := ⟨fun _ _ h => (projCube R).symm.symm _ _ h⟩
    loopless := ⟨fun _ h => (projCube R).loopless.irrefl _ h⟩
  }
  have hG_not3 : ¬ G.Colorable 3 := by
    rintro ⟨col⟩
    apply projCube_not_colorable_three R
    refine ⟨SimpleGraph.Coloring.mk (fun u => col (e u)) ?_⟩
    intro u v huv
    exact col.valid (by simpa [G] using huv)
  have hG_sub : ∀ H : Subgraph G,
      ∃ E : Finset (Sym2 H.verts),
        E ⊆ H.coe.edgeFinset ∧ E.card ≤ g (Fintype.card H.verts) ∧
        chromaticNumber (H.coe.deleteEdges E) ≤ (2 : ℕ∞) := by
    intro H
    let H' : (projCube R).Subgraph := {
      verts := { u | e u ∈ H.verts }
      Adj := fun u v => H.Adj (e u) (e v)
      adj_sub := fun h => by
        have := H.adj_sub h
        simpa [G] using this
      edge_vert := fun h => H.edge_vert h
      symm := ⟨fun _ _ h => H.symm.symm _ _ h⟩
    }
    let φ : H'.verts ≃ H.verts := {
      toFun := fun x => ⟨e x.1, x.2⟩
      invFun := fun y => ⟨e.symm y.1, by simp [H']⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1)
    }
    obtain ⟨E', hE'sub, hE'card, ⟨col'⟩⟩ := projCube_subgraph_nearly_bipartite R H'
    let E : Finset (Sym2 H.verts) := E'.image (Sym2.map φ)
    have hEsub : E ⊆ H.coe.edgeFinset := by
      intro a ha
      rw [SimpleGraph.mem_edgeFinset]
      rcases Finset.mem_image.mp ha with ⟨b, hb, rfl⟩
      have hb' := hE'sub b hb
      induction b using Sym2.ind with
      | _ x y =>
        simpa [H', φ] using hb'
    have hEcard_le : (4 * R + 3) * E.card ≤ 15 * Fintype.card H.verts := by
      have h1 : E.card ≤ E'.card := Finset.card_image_le
      have h2 : Fintype.card H'.verts = Fintype.card H.verts := by
        convert Fintype.card_congr φ
      rw [h2] at hE'card
      exact (Nat.mul_le_mul_left (4 * R + 3) h1).trans hE'card
    have hEcard_g : E.card ≤ g (Fintype.card H.verts) := by
      by_cases hm : Fintype.card H.verts < M₀
      · have hzero : E.card = 0 := by nlinarith only [hEcard_le, hR_M, hm]
        omega
      · have hlin : Fintype.card H.verts ≤ C₀ * g (Fintype.card H.verts) :=
          hlinear (Fintype.card H.verts) (by omega)
        nlinarith only [hEcard_le, hR_C, hlin]
    have hEcol : chromaticNumber (H.coe.deleteEdges E) ≤ (2 : ℕ∞) := by
      rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, SimpleGraph.chromaticNumber_le_iff_colorable]
      refine ⟨SimpleGraph.Coloring.mk (fun y => col' (φ.symm y)) ?_⟩
      intro y₁ y₂ hy
      rw [SimpleGraph.deleteEdges_adj] at hy
      apply col'.valid
      rw [SimpleGraph.deleteEdges_adj]
      refine ⟨?_, ?_⟩
      · change H.Adj (e (e.symm y₁.1)) (e (e.symm y₂.1))
        simpa using hy.1
      · intro hmem
        apply hy.2
        rw [Finset.mem_coe]
        refine Finset.mem_image.mpr ⟨s(φ.symm y₁, φ.symm y₂), hmem, ?_⟩
        simp
    exact ⟨E, hEsub, hEcard_g, hEcol⟩
  have hchi : chromaticNumber G ≤ (2 + 1 : ℕ∞) := hadm n G hG_sub
  have hchi3 : chromaticNumber G ≤ ((3 : ℕ) : ℕ∞) := hchi.trans (by norm_num)
  rw [SimpleGraph.chromaticNumber_le_iff_colorable] at hchi3
  exact hG_not3 hchi3

/-- Disproof of the general $r \geq 2$ conjecture (immediate from `f_asymptotic_2`). -/
theorem f_asymptotic_general :
    ¬ ∀ r : ℕ, 2 ≤ r → ∃ g : ℕ → ℕ, IsAdmissible r g ∧
      (fun n : ℕ => (n : ℝ)) =O[atTop] (fun n : ℕ => (g n : ℝ)) :=
  fun h => f_asymptotic_2 (h 2 le_rfl)

end Erdos1092
