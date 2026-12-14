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

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# MathOverflow 508539

Edge-vertex inequality $EV \geq 4^{n-1}$ on the Hamming cube $Q_n$ for half-size subsets.

We give a self-contained elementary coordinate-induction proof using a piecewise-polynomial
Legendre-dual Bellman function $H(a, t)$ satisfying
$e_n(A) + t^2 v_n(A) \ge H(\mu_n(A), t)$ for all $A \subseteq \{0, 1\}^n$ and $t \ge 0$,
with $H(1/2, t) \ge t$, which yields $4 e_n(A) v_n(A) \ge 1$ when $\mu_n(A) = 1/2$.

*References:*
- [MathOverflow 508539](https://mathoverflow.net/questions/508539)
- [DIRX26] Durcik, P., Ivanisvili, P., Roos, J., and Xie, X.,
  *Sharp isoperimetric inequalities on the Hamming cube II: The critical exponent* (2026),
  [arXiv:2602.20462](https://arxiv.org/abs/2602.20462), inequality (1.2).
-/

@[expose] public section

namespace SimpleGraph

open scoped Finset

section BoundaryDefs

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The edge boundary of $A$, with each crossing edge oriented from $A$ to its complement.
Each undirected crossing edge occurs exactly once. -/
def edgeBoundary (A : Finset V) : Finset (V × V) :=
  {p ∈ A ×ˢ Aᶜ | G.Adj p.1 p.2}

/-- The inner vertex boundary of $A$: vertices in $A$ with a neighbor outside $A$. -/
def innerVertexBoundary (A : Finset V) : Finset V :=
  {v ∈ A | ∃ w ∉ A, G.Adj v w}

end BoundaryDefs

/-- `hypercube n` is the `n`-dimensional hypercube graph `Qₙ`: the vertices are the `n`-bit
vectors, and two vertices are adjacent when they differ in exactly one coordinate. -/
def hypercube (n : ℕ) : SimpleGraph (Fin n → Bool) where
  Adj u v := #{i | u i ≠ v i} = 1
  symm := ⟨fun _ _ h ↦ (congrArg Finset.card (Finset.filter_congr fun _ _ ↦ ne_comm)).trans h⟩
  loopless := ⟨fun _ h ↦ Nat.zero_ne_one
    ((Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun _ _ ↦ not_not.mpr rfl)).symm.trans h)⟩

instance (n : ℕ) : DecidableRel (hypercube n).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (#{i | u i ≠ v i} = 1))

@[simp]
theorem hypercube_adj {n : ℕ} {u v : Fin n → Bool} :
    (hypercube n).Adj u v ↔ #{i | u i ≠ v i} = 1 := Iff.rfl

end SimpleGraph

open SimpleGraph
open scoped Finset

namespace Mathoverflow508539

/-! ### Elementary piecewise-polynomial Bellman function -/

private def P0 (a : ℝ) : ℝ := 2 * a * (1 - a)
private def Pinf (a : ℝ) : ℝ := 4 * a * (1 - a)
private noncomputable def P1 (a : ℝ) : ℝ := a * (1 - a) * (2 * a ^ 2 + 7 / 2)
private noncomputable def Rfn (a : ℝ) : ℝ := P1 a - Pinf a

private noncomputable def H (a t : ℝ) : ℝ :=
  if t ≤ 1 then
    P0 a + (P1 a - P0 a) * t ^ 2
  else
    Rfn a + Pinf a * t

private theorem H_le {a t : ℝ} (ht : t ≤ 1) :
    H a t = P0 a + (P1 a - P0 a) * t ^ 2 := by
  simp [H, ht]

private theorem H_gt {a t : ℝ} (ht : 1 < t) :
    H a t = Rfn a + Pinf a * t := by
  simp [H, not_le.mpr ht]

private theorem H_ge {a t : ℝ} (ht : 1 ≤ t) :
    H a t = Rfn a + Pinf a * t := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · rw [H_le le_rfl]; unfold Rfn; ring
  · exact H_gt hlt

private theorem H_zero (t : ℝ) : H 0 t = 0 := by
  simp only [H, Rfn, P0, P1, Pinf]
  split_ifs <;> ring

private theorem H_one (t : ℝ) : H 1 t = 0 := by
  simp only [H, Rfn, P0, P1, Pinf]
  split_ifs <;> ring

private theorem H_half_ge (t : ℝ) : t ≤ H (1 / 2) t := by
  simp only [H, Rfn, P0, P1, Pinf]
  split_ifs
  · nlinarith [sq_nonneg (t - 1)]
  · linarith

/-! ### Quintic convex-combination decomposition and 1D Bernstein certificates -/

private def q0 (c0 c1 c2 c3 c4 c5 yL : ℝ) : ℝ :=
  c0 + c1 * yL + c2 * yL ^ 2 + c3 * yL ^ 3 + c4 * yL ^ 4 + c5 * yL ^ 5

private def q1 (c0 c1 c2 c3 c4 c5 yL yH : ℝ) : ℝ :=
  5 * c0 + c1 * (4 * yL + yH) + c2 * (3 * yL ^ 2 + 2 * yL * yH) +
    c3 * (2 * yL ^ 3 + 3 * yL ^ 2 * yH) + c4 * (yL ^ 4 + 4 * yL ^ 3 * yH) +
    5 * c5 * yL ^ 4 * yH

private def q2 (c0 c1 c2 c3 c4 c5 yL yH : ℝ) : ℝ :=
  10 * c0 + c1 * (6 * yL + 4 * yH) + c2 * (3 * yL ^ 2 + 6 * yL * yH + yH ^ 2) +
    c3 * (yL ^ 3 + 6 * yL ^ 2 * yH + 3 * yL * yH ^ 2) +
    c4 * (4 * yL ^ 3 * yH + 6 * yL ^ 2 * yH ^ 2) + 10 * c5 * yL ^ 3 * yH ^ 2

private def q3 (c0 c1 c2 c3 c4 c5 yL yH : ℝ) : ℝ :=
  10 * c0 + c1 * (4 * yL + 6 * yH) + c2 * (yL ^ 2 + 6 * yL * yH + 3 * yH ^ 2) +
    c3 * (3 * yL ^ 2 * yH + 6 * yL * yH ^ 2 + yH ^ 3) +
    c4 * (6 * yL ^ 2 * yH ^ 2 + 4 * yL * yH ^ 3) + 10 * c5 * yL ^ 2 * yH ^ 3

private def q4 (c0 c1 c2 c3 c4 c5 yL yH : ℝ) : ℝ :=
  5 * c0 + c1 * (yL + 4 * yH) + c2 * (2 * yL * yH + 3 * yH ^ 2) +
    c3 * (3 * yL * yH ^ 2 + 2 * yH ^ 3) + c4 * (4 * yL * yH ^ 3 + yH ^ 4) +
    5 * c5 * yL * yH ^ 4

private def q5 (c0 c1 c2 c3 c4 c5 yH : ℝ) : ℝ :=
  c0 + c1 * yH + c2 * yH ^ 2 + c3 * yH ^ 3 + c4 * yH ^ 4 + c5 * yH ^ 5

private theorem quintic_convex_nonneg {c0 c1 c2 c3 c4 c5 yL yH y : ℝ}
    (hyL : yL ≤ y) (hyH : y ≤ yH)
    (h0 : 0 ≤ q0 c0 c1 c2 c3 c4 c5 yL)
    (h1 : 0 ≤ q1 c0 c1 c2 c3 c4 c5 yL yH)
    (h2 : 0 ≤ q2 c0 c1 c2 c3 c4 c5 yL yH)
    (h3 : 0 ≤ q3 c0 c1 c2 c3 c4 c5 yL yH)
    (h4 : 0 ≤ q4 c0 c1 c2 c3 c4 c5 yL yH)
    (h5 : 0 ≤ q5 c0 c1 c2 c3 c4 c5 yH) :
    0 ≤ c0 + c1 * y + c2 * y ^ 2 + c3 * y ^ 3 + c4 * y ^ 4 + c5 * y ^ 5 := by
  rcases eq_or_lt_of_le (le_trans hyL hyH) with heq | hlt
  · have hy : y = yL := le_antisymm (heq ▸ hyH) hyL
    rw [hy]
    exact h0
  · set d := yH - yL with hd_def
    have hd : 0 < d := sub_pos.mpr hlt
    set l := (y - yL) / d
    set m := (yH - y) / d
    have hl : 0 ≤ l := div_nonneg (sub_nonneg.mpr hyL) hd.le
    have hm : 0 ≤ m := div_nonneg (sub_nonneg.mpr hyH) hd.le
    have hlm : l + m = 1 := by
      simp only [l, m]
      rw [← add_div, show y - yL + (yH - y) = d by rw [hd_def]; ring, div_self hd.ne']
    have hy_eq : y = l * yH + m * yL := by
      have : (l * yH + m * yL) * d = y * d := by
        simp only [l, m]
        rw [add_mul, mul_right_comm, div_mul_cancel₀ _ hd.ne',
            mul_right_comm, div_mul_cancel₀ _ hd.ne', hd_def]
        ring
      exact (mul_right_cancel₀ hd.ne' this).symm
    have hdecomp :
        c0 + c1 * y + c2 * y ^ 2 + c3 * y ^ 3 + c4 * y ^ 4 + c5 * y ^ 5 =
          q0 c0 c1 c2 c3 c4 c5 yL * m ^ 5 +
          q1 c0 c1 c2 c3 c4 c5 yL yH * l * m ^ 4 +
          q2 c0 c1 c2 c3 c4 c5 yL yH * l ^ 2 * m ^ 3 +
          q3 c0 c1 c2 c3 c4 c5 yL yH * l ^ 3 * m ^ 2 +
          q4 c0 c1 c2 c3 c4 c5 yL yH * l ^ 4 * m +
          q5 c0 c1 c2 c3 c4 c5 yH * l ^ 5 := by
      have hm_eq : m = 1 - l := by linarith
      rw [hy_eq, hm_eq]
      unfold q0 q1 q2 q3 q4 q5
      ring
    rw [hdecomp]
    positivity

private noncomputable def yStar (a : ℝ) : ℝ := a * (1 - a) * (2 * a ^ 2 + 3 / 2)

private theorem D0_j0_nonneg {a : ℝ} (ha1 : 1 / 2 ≤ a) (ha2 : a ≤ 1) :
    0 ≤ q0 (-16 * a ^ 2 * (1 - a) ^ 2) (2 * a * (1 - a) * (5 - 4 * a ^ 2))
      (4 * (1 - 2 * a) ^ 2) (1 + 12 * a - 24 * a ^ 2) (24 * a - 10) (-7) (yStar a) := by
  set u := 2 * a - 1
  set v := 2 - 2 * a
  have hu : 0 ≤ u := by linarith
  have hv : 0 ≤ v := by linarith
  have ha : a = (1 + u) / 2 := by simp only [u]; ring
  have h1a : 1 - a = v / 2 := by simp only [v]; ring
  have hscale :
      32768 * q0 (-16 * a ^ 2 * (1 - a) ^ 2) (2 * a * (1 - a) * (5 - 4 * a ^ 2))
        (4 * (1 - 2 * a) ^ 2) (1 + 12 * a - 24 * a ^ 2) (24 * a - 10) (-7) (yStar a) =
      1024 * v ^ 20 + 16896 * u * v ^ 19 + 135424 * u ^ 2 * v ^ 18 +
        726784 * u ^ 3 * v ^ 17 + 3024704 * u ^ 4 * v ^ 16 + 10422752 * u ^ 5 * v ^ 15 +
        29975024 * u ^ 6 * v ^ 14 + 70656848 * u ^ 7 * v ^ 13 + 133926396 * u ^ 8 * v ^ 12 +
        201648634 * u ^ 9 * v ^ 11 + 239756835 * u ^ 10 * v ^ 10 + 225132230 * u ^ 11 * v ^ 9 +
        168691496 * u ^ 12 * v ^ 8 + 103851600 * u ^ 13 * v ^ 7 + 55057456 * u ^ 14 * v ^ 6 +
        25690720 * u ^ 15 * v ^ 5 + 9824256 * u ^ 16 * v ^ 4 + 2573824 * u ^ 17 * v ^ 3 +
        327680 * u ^ 18 * v ^ 2 := by
    unfold q0 yStar
    have hv_eq : v = 1 - u := by simp only [u, v]; ring
    rw [ha, hv_eq]; ring
  nlinarith [show 0 ≤ 1024 * v ^ 20 + 16896 * u * v ^ 19 + 135424 * u ^ 2 * v ^ 18 +
        726784 * u ^ 3 * v ^ 17 + 3024704 * u ^ 4 * v ^ 16 + 10422752 * u ^ 5 * v ^ 15 +
        29975024 * u ^ 6 * v ^ 14 + 70656848 * u ^ 7 * v ^ 13 + 133926396 * u ^ 8 * v ^ 12 +
        201648634 * u ^ 9 * v ^ 11 + 239756835 * u ^ 10 * v ^ 10 + 225132230 * u ^ 11 * v ^ 9 +
        168691496 * u ^ 12 * v ^ 8 + 103851600 * u ^ 13 * v ^ 7 + 55057456 * u ^ 14 * v ^ 6 +
        25690720 * u ^ 15 * v ^ 5 + 9824256 * u ^ 16 * v ^ 4 + 2573824 * u ^ 17 * v ^ 3 +
        327680 * u ^ 18 * v ^ 2 by positivity]

private theorem D0_j1_nonneg {a : ℝ} (ha1 : 1 / 2 ≤ a) (ha2 : a ≤ 1) :
    0 ≤ q1 (-16 * a ^ 2 * (1 - a) ^ 2) (2 * a * (1 - a) * (5 - 4 * a ^ 2))
      (4 * (1 - 2 * a) ^ 2) (1 + 12 * a - 24 * a ^ 2) (24 * a - 10) (-7) (yStar a) a := by
  set u := 2 * a - 1
  set v := 2 - 2 * a
  have hu : 0 ≤ u := by linarith
  have hv : 0 ≤ v := by linarith
  have ha : a = (1 + u) / 2 := by simp only [u]; ring
  have hscale :
      8192 * q1 (-16 * a ^ 2 * (1 - a) ^ 2) (2 * a * (1 - a) * (5 - 4 * a ^ 2))
        (4 * (1 - 2 * a) ^ 2) (1 + 12 * a - 24 * a ^ 2) (24 * a - 10) (-7) (yStar a) a =
      1280 * v ^ 17 + 20480 * u * v ^ 16 + 166272 * u ^ 2 * v ^ 15 +
        923648 * u ^ 3 * v ^ 14 + 3880048 * u ^ 4 * v ^ 13 + 12661536 * u ^ 5 * v ^ 12 +
        32141736 * u ^ 6 * v ^ 11 + 63239400 * u ^ 7 * v ^ 10 + 96060561 * u ^ 8 * v ^ 9 +
        112120606 * u ^ 9 * v ^ 8 + 99908328 * u ^ 10 * v ^ 7 + 67481296 * u ^ 11 * v ^ 6 +
        34451280 * u ^ 12 * v ^ 5 + 13445984 * u ^ 13 * v ^ 4 + 4108288 * u ^ 14 * v ^ 3 +
        947712 * u ^ 15 * v ^ 2 + 122880 * u ^ 16 * v := by
    unfold q1 yStar
    have hv_eq : v = 1 - u := by simp only [u, v]; ring
    rw [ha, hv_eq]; ring
  nlinarith [show 0 ≤ 1280 * v ^ 17 + 20480 * u * v ^ 16 + 166272 * u ^ 2 * v ^ 15 +
        923648 * u ^ 3 * v ^ 14 + 3880048 * u ^ 4 * v ^ 13 + 12661536 * u ^ 5 * v ^ 12 +
        32141736 * u ^ 6 * v ^ 11 + 63239400 * u ^ 7 * v ^ 10 + 96060561 * u ^ 8 * v ^ 9 +
        112120606 * u ^ 9 * v ^ 8 + 99908328 * u ^ 10 * v ^ 7 + 67481296 * u ^ 11 * v ^ 6 +
        34451280 * u ^ 12 * v ^ 5 + 13445984 * u ^ 13 * v ^ 4 + 4108288 * u ^ 14 * v ^ 3 +
        947712 * u ^ 15 * v ^ 2 + 122880 * u ^ 16 * v by positivity]

private theorem D0_j2_nonneg {a : ℝ} (ha1 : 1 / 2 ≤ a) (ha2 : a ≤ 1) :
    0 ≤ q2 (-16 * a ^ 2 * (1 - a) ^ 2) (2 * a * (1 - a) * (5 - 4 * a ^ 2))
      (4 * (1 - 2 * a) ^ 2) (1 + 12 * a - 24 * a ^ 2) (24 * a - 10) (-7) (yStar a) a := by
  set u := 2 * a - 1
  set v := 2 - 2 * a
  have hu : 0 ≤ u := by linarith
  have hv : 0 ≤ v := by linarith
  have ha : a = (1 + u) / 2 := by simp only [u]; ring
  have hscale :
      1024 * q2 (-16 * a ^ 2 * (1 - a) ^ 2) (2 * a * (1 - a) * (5 - 4 * a ^ 2))
        (4 * (1 - 2 * a) ^ 2) (1 + 12 * a - 24 * a ^ 2) (24 * a - 10) (-7) (yStar a) a =
      320 * v ^ 14 + 4960 * u * v ^ 13 + 38624 * u ^ 2 * v ^ 12 +
        197192 * u ^ 3 * v ^ 11 + 717360 * u ^ 4 * v ^ 10 + 1915186 * u ^ 5 * v ^ 9 +
        3790533 * u ^ 6 * v ^ 8 + 5562846 * u ^ 7 * v ^ 7 + 6002238 * u ^ 8 * v ^ 6 +
        4672228 * u ^ 9 * v ^ 5 + 2539992 * u ^ 10 * v ^ 4 + 919440 * u ^ 11 * v ^ 3 +
        211712 * u ^ 12 * v ^ 2 + 33024 * u ^ 13 * v + 4096 * u ^ 14 := by
    unfold q2 yStar
    have hv_eq : v = 1 - u := by simp only [u, v]; ring
    rw [ha, hv_eq]; ring
  nlinarith [show 0 ≤ 320 * v ^ 14 + 4960 * u * v ^ 13 + 38624 * u ^ 2 * v ^ 12 +
        197192 * u ^ 3 * v ^ 11 + 717360 * u ^ 4 * v ^ 10 + 1915186 * u ^ 5 * v ^ 9 +
        3790533 * u ^ 6 * v ^ 8 + 5562846 * u ^ 7 * v ^ 7 + 6002238 * u ^ 8 * v ^ 6 +
        4672228 * u ^ 9 * v ^ 5 + 2539992 * u ^ 10 * v ^ 4 + 919440 * u ^ 11 * v ^ 3 +
        211712 * u ^ 12 * v ^ 2 + 33024 * u ^ 13 * v + 4096 * u ^ 14 by positivity]

private theorem D0_j3_nonneg {a : ℝ} (ha1 : 1 / 2 ≤ a) (ha2 : a ≤ 1) :
    0 ≤ q3 (-16 * a ^ 2 * (1 - a) ^ 2) (2 * a * (1 - a) * (5 - 4 * a ^ 2))
      (4 * (1 - 2 * a) ^ 2) (1 + 12 * a - 24 * a ^ 2) (24 * a - 10) (-7) (yStar a) a := by
  set u := 2 * a - 1
  set v := 2 - 2 * a
  have hu : 0 ≤ u := by linarith
  have hv : 0 ≤ v := by linarith
  have ha : a = (1 + u) / 2 := by simp only [u]; ring
  have hscale :
      256 * q3 (-16 * a ^ 2 * (1 - a) ^ 2) (2 * a * (1 - a) * (5 - 4 * a ^ 2))
        (4 * (1 - 2 * a) ^ 2) (1 + 12 * a - 24 * a ^ 2) (24 * a - 10) (-7) (yStar a) a =
      80 * v ^ 11 + 1200 * u * v ^ 10 + 8372 * u ^ 2 * v ^ 9 +
        35292 * u ^ 3 * v ^ 8 + 98815 * u ^ 4 * v ^ 7 + 191546 * u ^ 5 * v ^ 6 +
        260270 * u ^ 6 * v ^ 5 + 244820 * u ^ 7 * v ^ 4 + 152696 * u ^ 8 * v ^ 3 +
        57360 * u ^ 9 * v ^ 2 + 10240 * u ^ 10 * v + 256 * u ^ 11 := by
    unfold q3 yStar
    have hv_eq : v = 1 - u := by simp only [u, v]; ring
    rw [ha, hv_eq]; ring
  nlinarith [show 0 ≤ 80 * v ^ 11 + 1200 * u * v ^ 10 + 8372 * u ^ 2 * v ^ 9 +
        35292 * u ^ 3 * v ^ 8 + 98815 * u ^ 4 * v ^ 7 + 191546 * u ^ 5 * v ^ 6 +
        260270 * u ^ 6 * v ^ 5 + 244820 * u ^ 7 * v ^ 4 + 152696 * u ^ 8 * v ^ 3 +
        57360 * u ^ 9 * v ^ 2 + 10240 * u ^ 10 * v + 256 * u ^ 11 by positivity]

private theorem D0_j4_nonneg {a : ℝ} (ha1 : 1 / 2 ≤ a) (ha2 : a ≤ 1) :
    0 ≤ q4 (-16 * a ^ 2 * (1 - a) ^ 2) (2 * a * (1 - a) * (5 - 4 * a ^ 2))
      (4 * (1 - 2 * a) ^ 2) (1 + 12 * a - 24 * a ^ 2) (24 * a - 10) (-7) (yStar a) a := by
  set u := 2 * a - 1
  set v := 2 - 2 * a
  have hu : 0 ≤ u := by linarith
  have hv : 0 ≤ v := by linarith
  have ha : a = (1 + u) / 2 := by simp only [u]; ring
  have hscale :
      128 * q4 (-16 * a ^ 2 * (1 - a) ^ 2) (2 * a * (1 - a) * (5 - 4 * a ^ 2))
        (4 * (1 - 2 * a) ^ 2) (1 + 12 * a - 24 * a ^ 2) (24 * a - 10) (-7) (yStar a) a =
      20 * v ^ 8 + 290 * u * v ^ 7 + 1635 * u ^ 2 * v ^ 6 +
        4878 * u ^ 3 * v ^ 5 + 8676 * u ^ 4 * v ^ 4 + 9704 * u ^ 5 * v ^ 3 +
        6848 * u ^ 6 * v ^ 2 + 2816 * u ^ 7 * v + 512 * u ^ 8 := by
    unfold q4 yStar
    have hv_eq : v = 1 - u := by simp only [u, v]; ring
    rw [ha, hv_eq]; ring
  nlinarith [show 0 ≤ 20 * v ^ 8 + 290 * u * v ^ 7 + 1635 * u ^ 2 * v ^ 6 +
        4878 * u ^ 3 * v ^ 5 + 8676 * u ^ 4 * v ^ 4 + 9704 * u ^ 5 * v ^ 3 +
        6848 * u ^ 6 * v ^ 2 + 2816 * u ^ 7 * v + 512 * u ^ 8 by positivity]

private theorem D0_j5_nonneg {a : ℝ} (ha1 : 1 / 2 ≤ a) (ha2 : a ≤ 1) :
    0 ≤ q5 (-16 * a ^ 2 * (1 - a) ^ 2) (2 * a * (1 - a) * (5 - 4 * a ^ 2))
      (4 * (1 - 2 * a) ^ 2) (1 + 12 * a - 24 * a ^ 2) (24 * a - 10) (-7) a := by
  set u := 2 * a - 1
  set v := 2 - 2 * a
  have hu : 0 ≤ u := by linarith
  have hv : 0 ≤ v := by linarith
  have ha : a = (1 + u) / 2 := by simp only [u]; ring
  have hscale :
      32 * q5 (-16 * a ^ 2 * (1 - a) ^ 2) (2 * a * (1 - a) * (5 - 4 * a ^ 2))
        (4 * (1 - 2 * a) ^ 2) (1 + 12 * a - 24 * a ^ 2) (24 * a - 10) (-7) a =
      v ^ 5 + 14 * u * v ^ 4 + 52 * u ^ 2 * v ^ 3 + 72 * u ^ 3 * v ^ 2 + 32 * u ^ 4 * v := by
    unfold q5
    have hv_eq : v = 1 - u := by simp only [u, v]; ring
    rw [ha, hv_eq]; ring
  nlinarith [show 0 ≤ v ^ 5 + 14 * u * v ^ 4 + 52 * u ^ 2 * v ^ 3 +
        72 * u ^ 3 * v ^ 2 + 32 * u ^ 4 * v by positivity]

private theorem D1_j0_nonneg {a : ℝ} (ha1 : 1 / 2 ≤ a) (ha2 : a ≤ 1) :
    0 ≤ q0 (-16 * a ^ 2 * (1 - a) ^ 2) (16 * a * (1 - a)) (-16 * a * (1 - a))
      (1 + 12 * a - 24 * a ^ 2) (24 * a - 10) (-7) (P0 a) := by
  set u := 2 * a - 1
  set v := 2 - 2 * a
  have hu : 0 ≤ u := by linarith
  have hv : 0 ≤ v := by linarith
  have ha : a = (1 + u) / 2 := by simp only [u]; ring
  have hscale :
      32 * q0 (-16 * a ^ 2 * (1 - a) ^ 2) (16 * a * (1 - a)) (-16 * a * (1 - a))
        (1 + 12 * a - 24 * a ^ 2) (24 * a - 10) (-7) (P0 a) =
      v ^ 10 + 10 * u * v ^ 9 + 60 * u ^ 2 * v ^ 8 + 216 * u ^ 3 * v ^ 7 +
        436 * u ^ 4 * v ^ 6 + 504 * u ^ 5 * v ^ 5 + 400 * u ^ 6 * v ^ 4 +
        288 * u ^ 7 * v ^ 3 + 128 * u ^ 8 * v ^ 2 := by
    unfold q0 P0
    have hv_eq : v = 1 - u := by simp only [u, v]; ring
    rw [ha, hv_eq]; ring
  nlinarith [show 0 ≤ v ^ 10 + 10 * u * v ^ 9 + 60 * u ^ 2 * v ^ 8 + 216 * u ^ 3 * v ^ 7 +
        436 * u ^ 4 * v ^ 6 + 504 * u ^ 5 * v ^ 5 + 400 * u ^ 6 * v ^ 4 +
        288 * u ^ 7 * v ^ 3 + 128 * u ^ 8 * v ^ 2 by positivity]

private theorem D1_j1_nonneg {a : ℝ} (ha1 : 1 / 2 ≤ a) (ha2 : a ≤ 1) :
    0 ≤ q1 (-16 * a ^ 2 * (1 - a) ^ 2) (16 * a * (1 - a)) (-16 * a * (1 - a))
      (1 + 12 * a - 24 * a ^ 2) (24 * a - 10) (-7) (P0 a) (yStar a) := by
  set u := 2 * a - 1
  set v := 2 - 2 * a
  have hu : 0 ≤ u := by linarith
  have hv : 0 ≤ v := by linarith
  have ha : a = (1 + u) / 2 := by simp only [u]; ring
  have hscale :
      128 * q1 (-16 * a ^ 2 * (1 - a) ^ 2) (16 * a * (1 - a)) (-16 * a * (1 - a))
        (1 + 12 * a - 24 * a ^ 2) (24 * a - 10) (-7) (P0 a) (yStar a) =
      20 * v ^ 12 + 226 * u * v ^ 11 + 1507 * u ^ 2 * v ^ 10 +
        6718 * u ^ 3 * v ^ 9 + 19248 * u ^ 4 * v ^ 8 + 35248 * u ^ 5 * v ^ 7 +
        42356 * u ^ 6 * v ^ 6 + 35704 * u ^ 7 * v ^ 5 + 23536 * u ^ 8 * v ^ 4 +
        12064 * u ^ 9 * v ^ 3 + 3328 * u ^ 10 * v ^ 2 := by
    unfold q1 P0 yStar
    have hv_eq : v = 1 - u := by simp only [u, v]; ring
    rw [ha, hv_eq]; ring
  nlinarith [show 0 ≤ 20 * v ^ 12 + 226 * u * v ^ 11 + 1507 * u ^ 2 * v ^ 10 +
        6718 * u ^ 3 * v ^ 9 + 19248 * u ^ 4 * v ^ 8 + 35248 * u ^ 5 * v ^ 7 +
        42356 * u ^ 6 * v ^ 6 + 35704 * u ^ 7 * v ^ 5 + 23536 * u ^ 8 * v ^ 4 +
        12064 * u ^ 9 * v ^ 3 + 3328 * u ^ 10 * v ^ 2 by positivity]

private theorem D1_j2_nonneg {a : ℝ} (ha1 : 1 / 2 ≤ a) (ha2 : a ≤ 1) :
    0 ≤ q2 (-16 * a ^ 2 * (1 - a) ^ 2) (16 * a * (1 - a)) (-16 * a * (1 - a))
      (1 + 12 * a - 24 * a ^ 2) (24 * a - 10) (-7) (P0 a) (yStar a) := by
  set u := 2 * a - 1
  set v := 2 - 2 * a
  have hu : 0 ≤ u := by linarith
  have hv : 0 ≤ v := by linarith
  have ha : a = (1 + u) / 2 := by simp only [u]; ring
  have hscale :
      256 * q2 (-16 * a ^ 2 * (1 - a) ^ 2) (16 * a * (1 - a)) (-16 * a * (1 - a))
        (1 + 12 * a - 24 * a ^ 2) (24 * a - 10) (-7) (P0 a) (yStar a) =
      80 * v ^ 14 + 1008 * u * v ^ 13 + 7220 * u ^ 2 * v ^ 12 +
        36492 * u ^ 3 * v ^ 11 + 129463 * u ^ 4 * v ^ 10 + 317546 * u ^ 5 * v ^ 9 +
        540536 * u ^ 6 * v ^ 8 + 648292 * u ^ 7 * v ^ 7 + 564518 * u ^ 8 * v ^ 6 +
        376836 * u ^ 9 * v ^ 5 + 201864 * u ^ 10 * v ^ 4 + 79856 * u ^ 11 * v ^ 3 +
        16384 * u ^ 12 * v ^ 2 := by
    unfold q2 P0 yStar
    have hv_eq : v = 1 - u := by simp only [u, v]; ring
    rw [ha, hv_eq]; ring
  nlinarith [show 0 ≤ 80 * v ^ 14 + 1008 * u * v ^ 13 + 7220 * u ^ 2 * v ^ 12 +
        36492 * u ^ 3 * v ^ 11 + 129463 * u ^ 4 * v ^ 10 + 317546 * u ^ 5 * v ^ 9 +
        540536 * u ^ 6 * v ^ 8 + 648292 * u ^ 7 * v ^ 7 + 564518 * u ^ 8 * v ^ 6 +
        376836 * u ^ 9 * v ^ 5 + 201864 * u ^ 10 * v ^ 4 + 79856 * u ^ 11 * v ^ 3 +
        16384 * u ^ 12 * v ^ 2 by positivity]

private theorem D1_j3_nonneg {a : ℝ} (ha1 : 1 / 2 ≤ a) (ha2 : a ≤ 1) :
    0 ≤ q3 (-16 * a ^ 2 * (1 - a) ^ 2) (16 * a * (1 - a)) (-16 * a * (1 - a))
      (1 + 12 * a - 24 * a ^ 2) (24 * a - 10) (-7) (P0 a) (yStar a) := by
  set u := 2 * a - 1
  set v := 2 - 2 * a
  have hu : 0 ≤ u := by linarith
  have hv : 0 ≤ v := by linarith
  have ha : a = (1 + u) / 2 := by simp only [u]; ring
  have hscale :
      1024 * q3 (-16 * a ^ 2 * (1 - a) ^ 2) (16 * a * (1 - a)) (-16 * a * (1 - a))
        (1 + 12 * a - 24 * a ^ 2) (24 * a - 10) (-7) (P0 a) (yStar a) =
      320 * v ^ 16 + 4448 * u * v ^ 15 + 33504 * u ^ 2 * v ^ 14 +
        181064 * u ^ 3 * v ^ 13 + 732304 * u ^ 4 * v ^ 12 + 2187730 * u ^ 5 * v ^ 11 +
        4789725 * u ^ 6 * v ^ 10 + 7698366 * u ^ 7 * v ^ 9 + 9148668 * u ^ 8 * v ^ 8 +
        8156344 * u ^ 9 * v ^ 7 + 5622262 * u ^ 10 * v ^ 6 + 3132740 * u ^ 11 * v ^ 5 +
        1422728 * u ^ 12 * v ^ 4 + 466608 * u ^ 13 * v ^ 3 + 77824 * u ^ 14 * v ^ 2 := by
    unfold q3 P0 yStar
    have hv_eq : v = 1 - u := by simp only [u, v]; ring
    rw [ha, hv_eq]; ring
  nlinarith [show 0 ≤ 320 * v ^ 16 + 4448 * u * v ^ 15 + 33504 * u ^ 2 * v ^ 14 +
        181064 * u ^ 3 * v ^ 13 + 732304 * u ^ 4 * v ^ 12 + 2187730 * u ^ 5 * v ^ 11 +
        4789725 * u ^ 6 * v ^ 10 + 7698366 * u ^ 7 * v ^ 9 + 9148668 * u ^ 8 * v ^ 8 +
        8156344 * u ^ 9 * v ^ 7 + 5622262 * u ^ 10 * v ^ 6 + 3132740 * u ^ 11 * v ^ 5 +
        1422728 * u ^ 12 * v ^ 4 + 466608 * u ^ 13 * v ^ 3 + 77824 * u ^ 14 * v ^ 2 by positivity]

private theorem D1_j4_nonneg {a : ℝ} (ha1 : 1 / 2 ≤ a) (ha2 : a ≤ 1) :
    0 ≤ q4 (-16 * a ^ 2 * (1 - a) ^ 2) (16 * a * (1 - a)) (-16 * a * (1 - a))
      (1 + 12 * a - 24 * a ^ 2) (24 * a - 10) (-7) (P0 a) (yStar a) := by
  set u := 2 * a - 1
  set v := 2 - 2 * a
  have hu : 0 ≤ u := by linarith
  have hv : 0 ≤ v := by linarith
  have ha : a = (1 + u) / 2 := by simp only [u]; ring
  have hscale :
      8192 * q4 (-16 * a ^ 2 * (1 - a) ^ 2) (16 * a * (1 - a)) (-16 * a * (1 - a))
        (1 + 12 * a - 24 * a ^ 2) (24 * a - 10) (-7) (P0 a) (yStar a) =
      1280 * v ^ 18 + 19456 * u * v ^ 17 + 151936 * u ^ 2 * v ^ 16 +
        837120 * u ^ 3 * v ^ 15 + 3592048 * u ^ 4 * v ^ 14 + 12120288 * u ^ 5 * v ^ 13 +
        31724456 * u ^ 6 * v ^ 12 + 63797416 * u ^ 7 * v ^ 11 + 98268849 * u ^ 8 * v ^ 10 +
        116072194 * u ^ 9 * v ^ 9 + 105788132 * u ^ 10 * v ^ 8 + 75703024 * u ^ 11 * v ^ 7 +
        44074512 * u ^ 12 * v ^ 6 + 21674976 * u ^ 13 * v ^ 5 + 8782144 * u ^ 14 * v ^ 4 +
        2519296 * u ^ 15 * v ^ 3 + 360448 * u ^ 16 * v ^ 2 := by
    unfold q4 P0 yStar
    have hv_eq : v = 1 - u := by simp only [u, v]; ring
    rw [ha, hv_eq]; ring
  nlinarith [show 0 ≤ 1280 * v ^ 18 + 19456 * u * v ^ 17 + 151936 * u ^ 2 * v ^ 16 +
        837120 * u ^ 3 * v ^ 15 + 3592048 * u ^ 4 * v ^ 14 + 12120288 * u ^ 5 * v ^ 13 +
        31724456 * u ^ 6 * v ^ 12 + 63797416 * u ^ 7 * v ^ 11 + 98268849 * u ^ 8 * v ^ 10 +
        116072194 * u ^ 9 * v ^ 9 + 105788132 * u ^ 10 * v ^ 8 + 75703024 * u ^ 11 * v ^ 7 +
        44074512 * u ^ 12 * v ^ 6 + 21674976 * u ^ 13 * v ^ 5 + 8782144 * u ^ 14 * v ^ 4 +
        2519296 * u ^ 15 * v ^ 3 + 360448 * u ^ 16 * v ^ 2 by positivity]

private theorem D1_j5_nonneg {a : ℝ} (ha1 : 1 / 2 ≤ a) (ha2 : a ≤ 1) :
    0 ≤ q5 (-16 * a ^ 2 * (1 - a) ^ 2) (16 * a * (1 - a)) (-16 * a * (1 - a))
      (1 + 12 * a - 24 * a ^ 2) (24 * a - 10) (-7) (yStar a) := by
  have heq :
      q5 (-16 * a ^ 2 * (1 - a) ^ 2) (16 * a * (1 - a)) (-16 * a * (1 - a))
        (1 + 12 * a - 24 * a ^ 2) (24 * a - 10) (-7) (yStar a) =
      q0 (-16 * a ^ 2 * (1 - a) ^ 2) (2 * a * (1 - a) * (5 - 4 * a ^ 2))
        (4 * (1 - 2 * a) ^ 2) (1 + 12 * a - 24 * a ^ 2) (24 * a - 10) (-7) (yStar a) := by
    unfold q5 q0 yStar; ring
  rw [heq]
  exact D0_j0_nonneg ha1 ha2

private theorem D0_nonneg {a0 y : ℝ} (ha1 : 1 / 2 ≤ a0) (ha2 : a0 ≤ 1)
    (hy1 : yStar a0 ≤ y) (hy2 : y ≤ a0) :
    0 ≤ 4 * y * (P0 a0 + y + Rfn (a0 - y) - 2 * Rfn (a0 - y / 2)) -
      (-Pinf a0 - 2 * y ^ 2) ^ 2 := by
  have hrew :
      4 * y * (P0 a0 + y + Rfn (a0 - y) - 2 * Rfn (a0 - y / 2)) - (-Pinf a0 - 2 * y ^ 2) ^ 2 =
        (-16 * a0 ^ 2 * (1 - a0) ^ 2) +
        (2 * a0 * (1 - a0) * (5 - 4 * a0 ^ 2)) * y +
        (4 * (1 - 2 * a0) ^ 2) * y ^ 2 +
        (1 + 12 * a0 - 24 * a0 ^ 2) * y ^ 3 +
        (24 * a0 - 10) * y ^ 4 + (-7) * y ^ 5 := by
    simp only [Rfn, P0, P1, Pinf]; ring
  rw [hrew]
  exact quintic_convex_nonneg hy1 hy2
    (D0_j0_nonneg ha1 ha2) (D0_j1_nonneg ha1 ha2) (D0_j2_nonneg ha1 ha2)
    (D0_j3_nonneg ha1 ha2) (D0_j4_nonneg ha1 ha2) (D0_j5_nonneg ha1 ha2)

private theorem D1_nonneg {a0 y : ℝ} (ha1 : 1 / 2 ≤ a0) (ha2 : a0 ≤ 1)
    (hy1 : P0 a0 ≤ y) (hy2 : y ≤ yStar a0) :
    0 ≤ 4 * y * (P1 a0 + Rfn (a0 - y) - 2 * Rfn (a0 - y / 2)) -
      (-Pinf a0 - 2 * y ^ 2) ^ 2 := by
  have hrew :
      4 * y * (P1 a0 + Rfn (a0 - y) - 2 * Rfn (a0 - y / 2)) - (-Pinf a0 - 2 * y ^ 2) ^ 2 =
        (-16 * a0 ^ 2 * (1 - a0) ^ 2) +
        (16 * a0 * (1 - a0)) * y +
        (-16 * a0 * (1 - a0)) * y ^ 2 +
        (1 + 12 * a0 - 24 * a0 ^ 2) * y ^ 3 +
        (24 * a0 - 10) * y ^ 4 + (-7) * y ^ 5 := by
    simp only [Rfn, P1, Pinf]; ring
  rw [hrew]
  exact quintic_convex_nonneg hy1 hy2
    (D1_j0_nonneg ha1 ha2) (D1_j1_nonneg ha1 ha2) (D1_j2_nonneg ha1 ha2)
    (D1_j3_nonneg ha1 ha2) (D1_j4_nonneg ha1 ha2) (D1_j5_nonneg ha1 ha2)

/-! ### Region II sum-of-squares certificate -/

private theorem val_tvert_nonneg {a0 a1 : ℝ}
    (ha1 : 0 ≤ a1) (h01 : a1 < a0) (ha0 : a0 ≤ 1)
    (hreg : 2 * (a0 - a1) ≤ Pinf a0) :
    0 ≤ Rfn a0 + Rfn a1 - 2 * Rfn ((a0 + a1) / 2) +
      (a0 - a1) * (1 - Pinf a0 - (a0 - a1) ^ 2) := by
  set x := a1
  set y := a0 - a1
  set z := 1 - a0
  have hx : 0 ≤ x := ha1
  have hy : 0 < y := sub_pos.mpr h01
  have hz : 0 ≤ z := sub_nonneg.mpr ha0
  have hxyz : x + y + z = 1 := by simp only [x, y, z]; ring
  set W := (2 * x + y) * z - y * (x + y)
  have hW : 0 ≤ W := by
    have hP : Pinf a0 = 4 * (x + y) * z := by
      unfold Pinf; simp only [x, y, z]; ring
    have hW_eq : 2 * W = Pinf a0 - 2 * y * (x + y + z) := by
      rw [hP]; simp only [W]; ring
    rw [hxyz, mul_one] at hW_eq
    linarith
  have hd_pos : 0 < 2 * x + y := by linarith
  have hmain :
      4 * (2 * x + y) ^ 3 *
          (Rfn a0 + Rfn a1 - 2 * Rfn ((a0 + a1) / 2) + y * (1 - Pinf a0 - y ^ 2)) =
        y * (4 * (W + 2 * x ^ 2) * (W - 2 * x ^ 2) ^ 2 +
          2 * y ^ 2 * (W - x ^ 2) ^ 2 + 2 * x * y * (W - 2 * x ^ 2) ^ 2 +
          7 * y ^ 2 * W ^ 2 + 6 * y ^ 4 * W + y ^ 6 + 4 * x * y ^ 3 * W +
          6 * x * y ^ 5 + 32 * x ^ 2 * y ^ 4 + 64 * x ^ 3 * y ^ 3 +
          50 * x ^ 4 * y ^ 2 + 32 * x ^ 5 * y) := by
    have ha0_eq : a0 = x + y := by simp only [x, y]; ring
    have hz_eq : z = 1 - x - y := by simp only [x, y, z]; ring
    have hW_def : W = (2 * x + y) * z - y * (x + y) := rfl
    unfold Rfn P1 Pinf
    rw [hW_def, ha0_eq, hz_eq]
    change 4 * (2 * x + y) ^ 3 *
      (((x + y) * (1 - (x + y)) * (2 * (x + y) ^ 2 + 7 / 2) - 4 * (x + y) * (1 - (x + y))) +
        (x * (1 - x) * (2 * x ^ 2 + 7 / 2) - 4 * x * (1 - x)) -
        2 * ((x + y + x) / 2 * (1 - (x + y + x) / 2) * (2 * ((x + y + x) / 2) ^ 2 + 7 / 2) -
          4 * ((x + y + x) / 2) * (1 - (x + y + x) / 2)) +
        y * (1 - 4 * (x + y) * (1 - (x + y)) - y ^ 2)) = _
    ring
  have hrhs : 0 ≤ y * (4 * (W + 2 * x ^ 2) * (W - 2 * x ^ 2) ^ 2 +
      2 * y ^ 2 * (W - x ^ 2) ^ 2 + 2 * x * y * (W - 2 * x ^ 2) ^ 2 +
      7 * y ^ 2 * W ^ 2 + 6 * y ^ 4 * W + y ^ 6 + 4 * x * y ^ 3 * W +
      6 * x * y ^ 5 + 32 * x ^ 2 * y ^ 4 + 64 * x ^ 3 * y ^ 3 +
      50 * x ^ 4 * y ^ 2 + 32 * x ^ 5 * y) := by positivity
  have h4pos : 0 < 4 * (2 * x + y) ^ 3 := by positivity
  nlinarith

/-! ### The two-point Bellman inequality -/

private theorem two_point_bellman_reg2 {a0 a1 t : ℝ}
    (ha1 : 0 ≤ a1) (hlt : a1 < a0) (ha0 : a0 ≤ 1) (ht : 0 ≤ t)
    (hA : 0 ≤ P0 a0 + P0 a1 - 2 * P0 ((a0 + a1) / 2) + (a0 - a1))
    (hreg : 2 * (a0 - a1) ≤ Pinf a0) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ t ∧
      2 * H ((a0 + a1) / 2) t ≤ H a0 s + H a1 t + (1 + t ^ 2 - s ^ 2) * (a0 - a1) := by
  set y := a0 - a1 with hy_def
  have hy : 0 < y := sub_pos.mpr hlt
  have htv : 0 ≤ Rfn a0 + Rfn a1 - 2 * Rfn ((a0 + a1) / 2) +
      y * (1 - Pinf a0 - y ^ 2) := val_tvert_nonneg ha1 hlt ha0 hreg
  set sStar := Pinf a0 / (2 * y)
  have hsStar_ge : 1 ≤ sStar := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hsStar_mul : 2 * y * sStar = Pinf a0 := mul_div_cancel₀ _ (by linarith)
  by_cases ht1 : t ≤ 1
  · refine ⟨t, ht, le_rfl, ?_⟩
    rw [H_le ht1, H_le ht1, H_le ht1]
    have hF11 : 0 ≤ P1 a0 + P1 a1 - 2 * P1 ((a0 + a1) / 2) + y := by
      have : P1 a0 + P1 a1 - 2 * P1 ((a0 + a1) / 2) + y =
          (Rfn a0 + Rfn a1 - 2 * Rfn ((a0 + a1) / 2) + y * (1 - Pinf a0 - y ^ 2)) +
          y * (Pinf a0 - 2 * y) + y ^ 3 := by
        unfold Rfn P1 Pinf; rw [hy_def]; ring
      rw [this]
      linarith [mul_nonneg hy.le (sub_nonneg.mpr hreg), pow_nonneg hy.le 3]
    have hid :
        (P0 a0 + (P1 a0 - P0 a0) * t ^ 2) + (P0 a1 + (P1 a1 - P0 a1) * t ^ 2) +
          (1 + t ^ 2 - t ^ 2) * y -
          2 * (P0 ((a0 + a1) / 2) + (P1 ((a0 + a1) / 2) - P0 ((a0 + a1) / 2)) * t ^ 2) =
        (1 - t ^ 2) * (P0 a0 + P0 a1 - 2 * P0 ((a0 + a1) / 2) + y) +
          t ^ 2 * (P1 a0 + P1 a1 - 2 * P1 ((a0 + a1) / 2) + y) := by ring
    have h1t2 : 0 ≤ 1 - t ^ 2 := by nlinarith
    linarith [mul_nonneg h1t2 hA, mul_nonneg (sq_nonneg t) hF11]
  · push Not at ht1
    by_cases hts : t ≤ sStar
    · refine ⟨t, ht, le_rfl, ?_⟩
      rw [H_gt ht1, H_gt ht1, H_gt ht1]
      have hid :
          (Rfn a0 + Pinf a0 * t) + (Rfn a1 + Pinf a1 * t) + (1 + t ^ 2 - t ^ 2) * y -
            2 * (Rfn ((a0 + a1) / 2) + Pinf ((a0 + a1) / 2) * t) =
          (Rfn a0 + Rfn a1 - 2 * Rfn ((a0 + a1) / 2) + y * (1 - Pinf a0 - y ^ 2)) +
            y * (Pinf a0 - 2 * y * t) + y ^ 3 := by
        unfold Rfn P1 Pinf; rw [hy_def]; ring
      have hPt : 0 ≤ Pinf a0 - 2 * y * t := by
        have := mul_le_mul_of_nonneg_left hts (show 0 ≤ 2 * y by linarith)
        linarith
      linarith [mul_nonneg hy.le hPt, pow_nonneg hy.le 3]
    · push Not at hts
      refine ⟨sStar, by linarith, hts.le, ?_⟩
      rw [H_ge hsStar_ge, H_gt ht1, H_gt ht1]
      have hPinf_diff : Pinf a1 - 2 * Pinf ((a0 + a1) / 2) = -Pinf a0 - 2 * y ^ 2 := by
        unfold Pinf; rw [hy_def]; ring
      have hid :
          (Rfn a0 + Pinf a0 * sStar) + (Rfn a1 + Pinf a1 * t) +
            (1 + t ^ 2 - sStar ^ 2) * y -
            2 * (Rfn ((a0 + a1) / 2) + Pinf ((a0 + a1) / 2) * t) =
          (Rfn a0 + Rfn a1 - 2 * Rfn ((a0 + a1) / 2) + y * (1 - Pinf a0 - y ^ 2)) +
            y * (t - sStar - y) ^ 2 := by
        have h1 : (Pinf a1 - 2 * Pinf ((a0 + a1) / 2)) * t = (-Pinf a0 - 2 * y ^ 2) * t := by
          rw [hPinf_diff]
        have h3 : Pinf a0 * sStar + (-Pinf a0 - 2 * y ^ 2) * t +
            (1 + t ^ 2 - sStar ^ 2) * y =
            y * (1 - Pinf a0 - y ^ 2) + y * (t - sStar - y) ^ 2 := by
          rw [← hsStar_mul]; ring
        linarith
      linarith [mul_nonneg hy.le (sq_nonneg (t - sStar - y))]

private theorem two_point_bellman_reg1a {a0 a1 t : ℝ}
    (ha1 : 0 ≤ a1) (hlt : a1 < a0) (ha0 : a0 ≤ 1) (ht : 0 ≤ t)
    (hA : 0 ≤ P0 a0 + P0 a1 - 2 * P0 ((a0 + a1) / 2) + (a0 - a1))
    (ha0_half : 1 / 2 ≤ a0) (hy_star : yStar a0 ≤ a0 - a1) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ t ∧
      2 * H ((a0 + a1) / 2) t ≤ H a0 s + H a1 t + (1 + t ^ 2 - s ^ 2) * (a0 - a1) := by
  set y := a0 - a1 with hy_def
  have hy : 0 < y := sub_pos.mpr hlt
  have hD0 : 0 ≤ 4 * y * (P0 a0 + y + Rfn a1 - 2 * Rfn ((a0 + a1) / 2)) -
      (-Pinf a0 - 2 * y ^ 2) ^ 2 := by
    have ha1_eq : a1 = a0 - y := by rw [hy_def]; ring
    have hm_eq : (a0 + a1) / 2 = a0 - y / 2 := by rw [hy_def]; ring
    rw [hm_eq, ha1_eq]
    exact D0_nonneg ha0_half ha0 hy_star (by linarith)
  have hq0 : ∀ u : ℝ,
      0 ≤ y * u ^ 2 + (-Pinf a0 - 2 * y ^ 2) * u +
        (P0 a0 + y + Rfn a1 - 2 * Rfn ((a0 + a1) / 2)) := by
    intro u
    have hid :
        4 * y * (y * u ^ 2 + (-Pinf a0 - 2 * y ^ 2) * u +
          (P0 a0 + y + Rfn a1 - 2 * Rfn ((a0 + a1) / 2))) =
        (2 * y * u + (-Pinf a0 - 2 * y ^ 2)) ^ 2 +
          (4 * y * (P0 a0 + y + Rfn a1 - 2 * Rfn ((a0 + a1) / 2)) -
            (-Pinf a0 - 2 * y ^ 2) ^ 2) := by ring
    have h4y_pos : 0 < 4 * y := by linarith
    have hmul_nn : 0 ≤ 4 * y * (y * u ^ 2 + (-Pinf a0 - 2 * y ^ 2) * u +
        (P0 a0 + y + Rfn a1 - 2 * Rfn ((a0 + a1) / 2))) := by
      linarith [sq_nonneg (2 * y * u + (-Pinf a0 - 2 * y ^ 2))]
    exact nonneg_of_mul_nonneg_right hmul_nn h4y_pos
  refine ⟨0, le_rfl, ht, ?_⟩
  rw [H_le (by norm_num : (0 : ℝ) ≤ 1)]
  by_cases ht1 : t ≤ 1
  · rw [H_le ht1, H_le ht1]
    have hF10 : 0 ≤ P0 a0 + P1 a1 - 2 * P1 ((a0 + a1) / 2) + 2 * y := by
      have := hq0 1
      have hid :
          P0 a0 + P1 a1 - 2 * P1 ((a0 + a1) / 2) + 2 * y =
            y * 1 ^ 2 + (-Pinf a0 - 2 * y ^ 2) * 1 +
              (P0 a0 + y + Rfn a1 - 2 * Rfn ((a0 + a1) / 2)) := by
        unfold Rfn P1 Pinf; rw [hy_def]; ring
      linarith
    have hid :
        (P0 a0 + (P1 a0 - P0 a0) * 0 ^ 2) + (P0 a1 + (P1 a1 - P0 a1) * t ^ 2) +
          (1 + t ^ 2 - 0 ^ 2) * y -
          2 * (P0 ((a0 + a1) / 2) + (P1 ((a0 + a1) / 2) - P0 ((a0 + a1) / 2)) * t ^ 2) =
        (1 - t ^ 2) * (P0 a0 + P0 a1 - 2 * P0 ((a0 + a1) / 2) + y) +
          t ^ 2 * (P0 a0 + P1 a1 - 2 * P1 ((a0 + a1) / 2) + 2 * y) := by ring
    have h1t2 : 0 ≤ 1 - t ^ 2 := by nlinarith
    linarith [mul_nonneg h1t2 hA, mul_nonneg (sq_nonneg t) hF10]
  · push Not at ht1
    rw [H_gt ht1, H_gt ht1]
    have := hq0 t
    have hid :
        (P0 a0 + (P1 a0 - P0 a0) * 0 ^ 2) + (Rfn a1 + Pinf a1 * t) +
          (1 + t ^ 2 - 0 ^ 2) * y -
          2 * (Rfn ((a0 + a1) / 2) + Pinf ((a0 + a1) / 2) * t) =
        y * t ^ 2 + (-Pinf a0 - 2 * y ^ 2) * t +
          (P0 a0 + y + Rfn a1 - 2 * Rfn ((a0 + a1) / 2)) := by
      unfold Rfn P1 Pinf; rw [hy_def]; ring
    linarith

private theorem two_point_bellman_reg1b {a0 a1 t : ℝ}
    (hlt : a1 < a0) (ha0 : a0 ≤ 1) (ht : 0 ≤ t)
    (hA : 0 ≤ P0 a0 + P0 a1 - 2 * P0 ((a0 + a1) / 2) + (a0 - a1))
    (ha0_half : 1 / 2 ≤ a0) (hP0_le : P0 a0 ≤ a0 - a1) (hy_star : a0 - a1 ≤ yStar a0) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ t ∧
      2 * H ((a0 + a1) / 2) t ≤ H a0 s + H a1 t + (1 + t ^ 2 - s ^ 2) * (a0 - a1) := by
  set y := a0 - a1 with hy_def
  have hy : 0 < y := sub_pos.mpr hlt
  have hD1 : 0 ≤ 4 * y * (P1 a0 + Rfn a1 - 2 * Rfn ((a0 + a1) / 2)) -
      (-Pinf a0 - 2 * y ^ 2) ^ 2 := by
    have ha1_eq : a1 = a0 - y := by rw [hy_def]; ring
    have hm_eq : (a0 + a1) / 2 = a0 - y / 2 := by rw [hy_def]; ring
    rw [hm_eq, ha1_eq]
    exact D1_nonneg ha0_half ha0 hP0_le hy_star
  have hq1 : ∀ u : ℝ,
      0 ≤ y * u ^ 2 + (-Pinf a0 - 2 * y ^ 2) * u +
        (P1 a0 + Rfn a1 - 2 * Rfn ((a0 + a1) / 2)) := by
    intro u
    have hid :
        4 * y * (y * u ^ 2 + (-Pinf a0 - 2 * y ^ 2) * u +
          (P1 a0 + Rfn a1 - 2 * Rfn ((a0 + a1) / 2))) =
        (2 * y * u + (-Pinf a0 - 2 * y ^ 2)) ^ 2 +
          (4 * y * (P1 a0 + Rfn a1 - 2 * Rfn ((a0 + a1) / 2)) -
            (-Pinf a0 - 2 * y ^ 2) ^ 2) := by ring
    have h4y_pos : 0 < 4 * y := by linarith
    have hmul_nn : 0 ≤ 4 * y * (y * u ^ 2 + (-Pinf a0 - 2 * y ^ 2) * u +
        (P1 a0 + Rfn a1 - 2 * Rfn ((a0 + a1) / 2))) := by
      linarith [sq_nonneg (2 * y * u + (-Pinf a0 - 2 * y ^ 2))]
    exact nonneg_of_mul_nonneg_right hmul_nn h4y_pos
  by_cases ht1 : t ≤ 1
  · refine ⟨t, ht, le_rfl, ?_⟩
    rw [H_le ht1, H_le ht1, H_le ht1]
    have hF11 : 0 ≤ P1 a0 + P1 a1 - 2 * P1 ((a0 + a1) / 2) + y := by
      have := hq1 1
      have hid :
          P1 a0 + P1 a1 - 2 * P1 ((a0 + a1) / 2) + y =
            y * 1 ^ 2 + (-Pinf a0 - 2 * y ^ 2) * 1 +
              (P1 a0 + Rfn a1 - 2 * Rfn ((a0 + a1) / 2)) := by
        unfold Rfn P1 Pinf; rw [hy_def]; ring
      linarith
    have hid :
        (P0 a0 + (P1 a0 - P0 a0) * t ^ 2) + (P0 a1 + (P1 a1 - P0 a1) * t ^ 2) +
          (1 + t ^ 2 - t ^ 2) * y -
          2 * (P0 ((a0 + a1) / 2) + (P1 ((a0 + a1) / 2) - P0 ((a0 + a1) / 2)) * t ^ 2) =
        (1 - t ^ 2) * (P0 a0 + P0 a1 - 2 * P0 ((a0 + a1) / 2) + y) +
          t ^ 2 * (P1 a0 + P1 a1 - 2 * P1 ((a0 + a1) / 2) + y) := by ring
    have h1t2 : 0 ≤ 1 - t ^ 2 := by nlinarith
    linarith [mul_nonneg h1t2 hA, mul_nonneg (sq_nonneg t) hF11]
  · push Not at ht1
    refine ⟨1, by norm_num, ht1.le, ?_⟩
    rw [H_le le_rfl, H_gt ht1, H_gt ht1]
    have := hq1 t
    have hid :
        (P0 a0 + (P1 a0 - P0 a0) * 1 ^ 2) + (Rfn a1 + Pinf a1 * t) +
          (1 + t ^ 2 - 1 ^ 2) * y -
          2 * (Rfn ((a0 + a1) / 2) + Pinf ((a0 + a1) / 2) * t) =
        y * t ^ 2 + (-Pinf a0 - 2 * y ^ 2) * t +
          (P1 a0 + Rfn a1 - 2 * Rfn ((a0 + a1) / 2)) := by
      unfold Rfn P1 Pinf; rw [hy_def]; ring
    linarith

private theorem two_point_bellman {a0 a1 t : ℝ}
    (ha1 : 0 ≤ a1) (h01 : a1 ≤ a0) (ha0 : a0 ≤ 1) (ht : 0 ≤ t) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ t ∧
      2 * H ((a0 + a1) / 2) t ≤ H a0 s + H a1 t + (1 + t ^ 2 - s ^ 2) * (a0 - a1) := by
  rcases eq_or_lt_of_le h01 with rfl | hlt
  · refine ⟨t, ht, le_rfl, ?_⟩
    have hmid : (a1 + a1) / 2 = a1 := by ring
    rw [hmid]
    linarith
  · have hA : 0 ≤ P0 a0 + P0 a1 - 2 * P0 ((a0 + a1) / 2) + (a0 - a1) := by
      have : P0 a0 + P0 a1 - 2 * P0 ((a0 + a1) / 2) + (a0 - a1) =
          (a0 - a1) * (a1 + (1 - a0)) := by
        unfold P0; ring
      rw [this]
      exact mul_nonneg (sub_nonneg.mpr hlt.le) (by linarith)
    by_cases hreg : 2 * (a0 - a1) ≤ Pinf a0
    · exact two_point_bellman_reg2 ha1 hlt ha0 ht hA hreg
    · push Not at hreg
      have ha0_half : 1 / 2 ≤ a0 := by
        by_contra hlt_half
        push Not at hlt_half
        have h1 : 2 * a0 ≤ Pinf a0 := by unfold Pinf; nlinarith
        linarith
      have hP0_le : P0 a0 ≤ a0 - a1 := by unfold P0 Pinf at *; linarith
      by_cases hy_star : yStar a0 ≤ a0 - a1
      · exact two_point_bellman_reg1a ha1 hlt ha0 ht hA ha0_half hy_star
      · push Not at hy_star
        exact two_point_bellman_reg1b hlt ha0 ht hA ha0_half hP0_le hy_star.le

/-! ### Hypercube coordinate splitting and induction -/

private def bcons {n : ℕ} (b : Bool) (x : Fin n → Bool) : Fin (n + 1) → Bool :=
  Fin.cons b x

private theorem bcons_zero {n : ℕ} (b : Bool) (x : Fin n → Bool) :
    bcons b x 0 = b := rfl

private theorem bcons_succ {n : ℕ} (b : Bool) (x : Fin n → Bool) (j : Fin n) :
    bcons b x j.succ = x j := rfl

private theorem bcons_inj {n : ℕ} {b : Bool} {x y : Fin n → Bool}
    (h : bcons b x = bcons b y) : x = y :=
  funext fun j ↦ congrFun h j.succ

private def slice {n : ℕ} (A : Finset (Fin (n + 1) → Bool)) (b : Bool) :
    Finset (Fin n → Bool) :=
  Finset.univ.filter (fun x ↦ bcons b x ∈ A)

private theorem mem_slice {n : ℕ} {A : Finset (Fin (n + 1) → Bool)} {b : Bool}
    {x : Fin n → Bool} : x ∈ slice A b ↔ bcons b x ∈ A := by
  simp [slice]

private theorem card_cons_filter {n : ℕ} (A : Finset (Fin (n + 1) → Bool)) :
    #A = #(slice A false) + #(slice A true) := by
  let e : (Fin (n + 1) → Bool) ≃ Bool × (Fin n → Bool) :=
    { toFun := fun v ↦ (v 0, Fin.tail v)
      invFun := fun p ↦ bcons p.1 p.2
      left_inv := fun v ↦ Fin.cons_self_tail v
      right_inv := fun ⟨b, x⟩ ↦ by
        refine Prod.ext rfl ?_
        funext j; rfl }
  have hcard : #A = #(A.map e.toEmbedding) := (Finset.card_map e.toEmbedding).symm
  rw [hcard]
  let mF : (Fin n → Bool) ↪ Bool × (Fin n → Bool) :=
    ⟨fun x ↦ (false, x), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  let mT : (Fin n → Bool) ↪ Bool × (Fin n → Bool) :=
    ⟨fun x ↦ (true, x), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  have hpart : A.map e.toEmbedding = (slice A false).map mF ∪ (slice A true).map mT := by
    ext ⟨b, x⟩
    simp only [Finset.mem_map, Finset.mem_union, mF, mT,
      Function.Embedding.coeFn_mk, mem_slice]
    cases b
    · constructor
      · rintro ⟨v, hvA, hv⟩
        left
        have hv_eq : v = bcons false x := by
          have : e v = (false, x) := hv
          calc v = e.symm (e v) := (e.symm_apply_apply v).symm
            _ = bcons false x := by rw [this]; rfl
        exact ⟨x, hv_eq ▸ hvA, rfl⟩
      · rintro (⟨a, ha, h⟩ | ⟨_, _, h⟩)
        · cases (Prod.mk.inj h).2
          exact ⟨bcons false x, ha, Prod.ext rfl (funext fun _ ↦ rfl)⟩
        · exact absurd (Prod.mk.inj h).1 Bool.false_ne_true.symm
    · constructor
      · rintro ⟨v, hvA, hv⟩
        right
        have hv_eq : v = bcons true x := by
          have : e v = (true, x) := hv
          calc v = e.symm (e v) := (e.symm_apply_apply v).symm
            _ = bcons true x := by rw [this]; rfl
        exact ⟨x, hv_eq ▸ hvA, rfl⟩
      · rintro (⟨_, _, h⟩ | ⟨a, ha, h⟩)
        · exact absurd (Prod.mk.inj h).1 Bool.false_ne_true
        · cases (Prod.mk.inj h).2
          exact ⟨bcons true x, ha, Prod.ext rfl (funext fun _ ↦ rfl)⟩
  rw [hpart, Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map]
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  simp only [Finset.mem_map, mF, mT] at hp1 hp2
  rcases hp1 with ⟨_, _, rfl⟩
  rcases hp2 with ⟨_, _, h⟩
  exact Bool.false_ne_true (Prod.mk.inj h).1.symm

private theorem hypercube_adj_cons_same {n : ℕ} (b : Bool) (x y : Fin n → Bool) :
    (hypercube (n + 1)).Adj (bcons b x) (bcons b y) ↔ (hypercube n).Adj x y := by
  simp only [hypercube_adj]
  have hfilt :
      Finset.univ.filter (fun i : Fin (n + 1) ↦ bcons b x i ≠ bcons b y i) =
        (Finset.univ.filter (fun j : Fin n ↦ x j ≠ y j)).map
          ⟨Fin.succ, Fin.succ_injective _⟩ := by
    ext i
    refine Fin.cases ?_ ?_ i
    · simp [bcons_zero]
    · intro j; simp [bcons_succ]
  rw [hfilt, Finset.card_map]

private theorem hypercube_adj_cons_diff {n : ℕ} {b c : Bool} (hbc : b ≠ c)
    (x y : Fin n → Bool) :
    (hypercube (n + 1)).Adj (bcons b x) (bcons c y) ↔ x = y := by
  simp only [hypercube_adj]
  constructor
  · intro h
    have h0 : (0 : Fin (n + 1)) ∈
        Finset.univ.filter (fun i : Fin (n + 1) ↦ bcons b x i ≠ bcons c y i) := by
      simpa [bcons_zero] using hbc
    rw [Finset.card_eq_one] at h
    rcases h with ⟨a, ha⟩
    have ha0 : a = 0 := by
      have : (0 : Fin (n + 1)) ∈ ({a} : Finset (Fin (n + 1))) := ha ▸ h0
      exact (Finset.mem_singleton.mp this).symm
    subst ha0
    funext j
    by_contra hne
    have hmem : j.succ ∈
        Finset.univ.filter (fun i : Fin (n + 1) ↦ bcons b x i ≠ bcons c y i) := by
      simpa [bcons_succ] using hne
    rw [ha, Finset.mem_singleton] at hmem
    exact Fin.succ_ne_zero j hmem
  · rintro rfl
    have hfilt :
        Finset.univ.filter (fun i : Fin (n + 1) ↦ bcons b x i ≠ bcons c x i) = {0} := by
      ext i
      refine Fin.cases ?_ ?_ i
      · simp [bcons_zero, hbc]
      · intro j; simp [bcons_succ]
    rw [hfilt, Finset.card_singleton]

private theorem edgeBoundary_split_ge {n : ℕ} (A : Finset (Fin (n + 1) → Bool)) (b : Bool) :
    #((hypercube n).edgeBoundary (slice A b)) +
      #((hypercube n).edgeBoundary (slice A (!b))) +
      #(slice A b \ slice A (!b)) ≤
    #((hypercube (n + 1)).edgeBoundary A) := by
  let f1 : (Fin n → Bool) × (Fin n → Bool) ↪ (Fin (n + 1) → Bool) × (Fin (n + 1) → Bool) :=
    ⟨fun p ↦ (bcons b p.1, bcons b p.2), fun _ _ h ↦
      Prod.ext (bcons_inj (Prod.mk.inj h).1) (bcons_inj (Prod.mk.inj h).2)⟩
  let f2 : (Fin n → Bool) × (Fin n → Bool) ↪ (Fin (n + 1) → Bool) × (Fin (n + 1) → Bool) :=
    ⟨fun p ↦ (bcons (!b) p.1, bcons (!b) p.2), fun _ _ h ↦
      Prod.ext (bcons_inj (Prod.mk.inj h).1) (bcons_inj (Prod.mk.inj h).2)⟩
  let f3 : (Fin n → Bool) ↪ (Fin (n + 1) → Bool) × (Fin (n + 1) → Bool) :=
    ⟨fun x ↦ (bcons b x, bcons (!b) x), fun _ _ h ↦
      bcons_inj (Prod.mk.inj h).1⟩
  let S1 := ((hypercube n).edgeBoundary (slice A b)).map f1
  let S2 := ((hypercube n).edgeBoundary (slice A (!b))).map f2
  let S3 := (slice A b \ slice A (!b)).map f3
  have hne_b : (!b) ≠ b := by cases b <;> decide
  have hd12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [S1, S2, Finset.mem_map, f1, f2] at hp1 hp2
    rcases hp1 with ⟨_, _, rfl⟩
    rcases hp2 with ⟨_, _, h⟩
    exact hne_b (congrFun (Prod.mk.inj h).1 0)
  have hd13 : Disjoint S1 S3 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp3
    simp only [S1, S3, Finset.mem_map, f1, f3] at hp1 hp3
    rcases hp1 with ⟨_, _, rfl⟩
    rcases hp3 with ⟨_, _, h⟩
    exact hne_b (congrFun (Prod.mk.inj h).2 0)
  have hd23 : Disjoint S2 S3 := by
    rw [Finset.disjoint_left]
    intro p hp2 hp3
    simp only [S2, S3, Finset.mem_map, f2, f3] at hp2 hp3
    rcases hp2 with ⟨_, _, rfl⟩
    rcases hp3 with ⟨_, _, h⟩
    exact hne_b (congrFun (Prod.mk.inj h).1 0).symm
  have hsub : S1 ∪ S2 ∪ S3 ⊆ (hypercube (n + 1)).edgeBoundary A := by
    intro p hp
    simp only [Finset.mem_union] at hp
    rcases hp with (hp | hp) | hp
    · simp only [S1, Finset.mem_map, f1] at hp
      rcases hp with ⟨⟨x, y⟩, hxy, rfl⟩
      simp only [SimpleGraph.edgeBoundary, Finset.mem_filter, Finset.mem_product,
        Finset.mem_compl, mem_slice] at hxy ⊢
      exact ⟨⟨hxy.1.1, hxy.1.2⟩, (hypercube_adj_cons_same b x y).mpr hxy.2⟩
    · simp only [S2, Finset.mem_map, f2] at hp
      rcases hp with ⟨⟨x, y⟩, hxy, rfl⟩
      simp only [SimpleGraph.edgeBoundary, Finset.mem_filter, Finset.mem_product,
        Finset.mem_compl, mem_slice] at hxy ⊢
      exact ⟨⟨hxy.1.1, hxy.1.2⟩, (hypercube_adj_cons_same (!b) x y).mpr hxy.2⟩
    · simp only [S3, Finset.mem_map, f3, Finset.mem_sdiff, mem_slice] at hp
      rcases hp with ⟨x, ⟨hx1, hx2⟩, rfl⟩
      simp only [SimpleGraph.edgeBoundary, Finset.mem_filter, Finset.mem_product,
        Finset.mem_compl]
      exact ⟨⟨hx1, hx2⟩, (hypercube_adj_cons_diff hne_b.symm x x).mpr rfl⟩
  calc
    #((hypercube n).edgeBoundary (slice A b)) +
        #((hypercube n).edgeBoundary (slice A (!b))) +
        #(slice A b \ slice A (!b))
      = #S1 + #S2 + #S3 := by simp only [S1, S2, S3, Finset.card_map]
    _ = #(S1 ∪ S2 ∪ S3) := by
        rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
            Finset.card_union_of_disjoint hd12]
    _ ≤ #((hypercube (n + 1)).edgeBoundary A) := Finset.card_le_card hsub

private theorem innerVertexBoundary_split_ge {n : ℕ} (A : Finset (Fin (n + 1) → Bool))
    (b : Bool) :
    max #((hypercube n).innerVertexBoundary (slice A b)) #(slice A b \ slice A (!b)) +
      #((hypercube n).innerVertexBoundary (slice A (!b))) ≤
    #((hypercube (n + 1)).innerVertexBoundary A) := by
  let g1 : (Fin n → Bool) ↪ (Fin (n + 1) → Bool) :=
    ⟨bcons b, fun _ _ h ↦ bcons_inj h⟩
  let g2 : (Fin n → Bool) ↪ (Fin (n + 1) → Bool) :=
    ⟨bcons (!b), fun _ _ h ↦ bcons_inj h⟩
  let T1 := ((hypercube n).innerVertexBoundary (slice A b) ∪ (slice A b \ slice A (!b))).map g1
  let T2 := ((hypercube n).innerVertexBoundary (slice A (!b))).map g2
  have hne_b : (!b) ≠ b := by cases b <;> decide
  have hd : Disjoint T1 T2 := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [T1, T2, Finset.mem_map, g1, g2] at hv1 hv2
    rcases hv1 with ⟨_, _, rfl⟩
    rcases hv2 with ⟨_, _, h⟩
    exact hne_b (congrFun h 0)
  have hsub : T1 ∪ T2 ⊆ (hypercube (n + 1)).innerVertexBoundary A := by
    intro v hv
    simp only [Finset.mem_union] at hv
    rcases hv with hv | hv
    · simp only [T1, Finset.mem_map, g1, Finset.mem_union] at hv
      rcases hv with ⟨x, hx | hx, rfl⟩
      · simp only [SimpleGraph.innerVertexBoundary, Finset.mem_filter, mem_slice] at hx ⊢
        rcases hx with ⟨hxA, y, hyA, hadj⟩
        exact ⟨hxA, bcons b y, hyA, (hypercube_adj_cons_same b x y).mpr hadj⟩
      · simp only [Finset.mem_sdiff, mem_slice] at hx
        simp only [SimpleGraph.innerVertexBoundary, Finset.mem_filter]
        exact ⟨hx.1, bcons (!b) x, hx.2, (hypercube_adj_cons_diff hne_b.symm x x).mpr rfl⟩
    · simp only [T2, Finset.mem_map, g2] at hv
      rcases hv with ⟨x, hx, rfl⟩
      simp only [SimpleGraph.innerVertexBoundary, Finset.mem_filter, mem_slice] at hx ⊢
      rcases hx with ⟨hxA, y, hyA, hadj⟩
      exact ⟨hxA, bcons (!b) y, hyA, (hypercube_adj_cons_same (!b) x y).mpr hadj⟩
  have hmax :
      max #((hypercube n).innerVertexBoundary (slice A b)) #(slice A b \ slice A (!b)) ≤
        #((hypercube n).innerVertexBoundary (slice A b) ∪ (slice A b \ slice A (!b))) :=
    max_le (Finset.card_le_card Finset.subset_union_left)
      (Finset.card_le_card Finset.subset_union_right)
  calc
    max #((hypercube n).innerVertexBoundary (slice A b)) #(slice A b \ slice A (!b)) +
        #((hypercube n).innerVertexBoundary (slice A (!b)))
      ≤ #T1 + #T2 := by
        simp only [T1, T2, Finset.card_map]
        omega
    _ = #(T1 ∪ T2) := (Finset.card_union_of_disjoint hd).symm
    _ ≤ #((hypercube (n + 1)).innerVertexBoundary A) := Finset.card_le_card hsub

private theorem card_cube (n : ℕ) : Fintype.card (Fin n → Bool) = 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h := card_cons_filter (Finset.univ : Finset (Fin (k + 1) → Bool))
    have hsf : slice (Finset.univ : Finset (Fin (k + 1) → Bool)) false = Finset.univ := by
      ext x; simp [mem_slice]
    have hst : slice (Finset.univ : Finset (Fin (k + 1) → Bool)) true = Finset.univ := by
      ext x; simp [mem_slice]
    rw [hsf, hst] at h
    simp only [Finset.card_univ] at h
    rw [h, ih, pow_succ]
    omega

private theorem main_bellman_bound :
    ∀ (n : ℕ) (A : Finset (Fin n → Bool)) (t : ℝ), 0 ≤ t →
      H ((#A : ℝ) / (2 : ℝ) ^ n) t ≤
        (#((hypercube n).edgeBoundary A) : ℝ) / (2 : ℝ) ^ n +
          t ^ 2 * ((#((hypercube n).innerVertexBoundary A) : ℝ) / (2 : ℝ) ^ n) := by
  intro n
  induction n with
  | zero =>
    intro A t _ht
    have hcard_le : #A ≤ 1 := by
      have : #A ≤ Fintype.card (Fin 0 → Bool) := Finset.card_le_univ A
      simpa using this
    have hH0 : H ((#A : ℝ) / (2 : ℝ) ^ 0) t = 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard_le with h0 | h1
      · simp [h0, H_zero]
      · simp [h1, H_one]
    rw [hH0]
    positivity
  | succ n ih =>
    intro A t ht
    -- Pick the larger coordinate-0 slice `b` so `#(slice A (!b)) ≤ #(slice A b)`
    obtain ⟨b, hle⟩ : ∃ b : Bool, #(slice A (!b)) ≤ #(slice A b) := by
      by_cases h : #(slice A true) ≤ #(slice A false)
      · exact ⟨false, h⟩
      · exact ⟨true, le_of_not_ge h⟩
    have hsum_card : #A = #(slice A b) + #(slice A (!b)) := by
      cases b
      · exact card_cons_filter A
      · rw [card_cons_filter A, add_comm]; rfl
    have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    set a0 : ℝ := (#(slice A b) : ℝ) / (2 : ℝ) ^ n
    set a1 : ℝ := (#(slice A (!b)) : ℝ) / (2 : ℝ) ^ n
    have ha1_nn : 0 ≤ a1 := by positivity
    have h01 : a1 ≤ a0 := div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) hpow.le
    have ha0_le : a0 ≤ 1 := by
      rw [div_le_one hpow]
      have hle_univ : #(slice A b) ≤ Fintype.card (Fin n → Bool) := Finset.card_le_univ _
      have hcard_fn : Fintype.card (Fin n → Bool) = 2 ^ n := card_cube n
      rw [hcard_fn] at hle_univ
      exact_mod_cast hle_univ
    have hamid : (#A : ℝ) / (2 : ℝ) ^ (n + 1) = (a0 + a1) / 2 := by
      simp only [a0, a1, hsum_card, Nat.cast_add, pow_succ]
      ring
    -- Apply two-point inequality
    obtain ⟨s, hs0, hst, h2pt⟩ := two_point_bellman ha1_nn h01 ha0_le ht
    have hih0 := ih (slice A b) s hs0
    have hih1 := ih (slice A (!b)) t ht
    -- Combinatorial edge and vertex boundary bounds
    have hsdiff_ge : #(slice A b) - #(slice A (!b)) ≤ #(slice A b \ slice A (!b)) := by
      have hsub_u : slice A b ⊆ (slice A b \ slice A (!b)) ∪ slice A (!b) := by
        intro x hx
        by_cases h : x ∈ slice A (!b) <;> simp [hx, h]
      have hcard_u : #(slice A b) ≤ #(slice A b \ slice A (!b)) + #(slice A (!b)) :=
        le_trans (Finset.card_le_card hsub_u) (Finset.card_union_le _ _)
      omega
    have hsdiff_real : a0 - a1 ≤ (#(slice A b \ slice A (!b)) : ℝ) / (2 : ℝ) ^ n := by
      have hnat : (#(slice A b) : ℝ) - (#(slice A (!b)) : ℝ) ≤
          (#(slice A b \ slice A (!b)) : ℝ) := by
        have h1 : (#(slice A b) : ℕ) ≤ #(slice A b \ slice A (!b)) + #(slice A (!b)) := by
          omega
        have h2 : (#(slice A b) : ℝ) ≤
            (#(slice A b \ slice A (!b)) : ℝ) + (#(slice A (!b)) : ℝ) := by
          exact_mod_cast h1
        linarith
      simp only [a0, a1]
      rw [← sub_div]
      exact div_le_div_of_nonneg_right hnat hpow.le
    set e0 : ℝ := (#((hypercube n).edgeBoundary (slice A b)) : ℝ) / (2 : ℝ) ^ n
    set e1 : ℝ := (#((hypercube n).edgeBoundary (slice A (!b))) : ℝ) / (2 : ℝ) ^ n
    set v0 : ℝ := (#((hypercube n).innerVertexBoundary (slice A b)) : ℝ) / (2 : ℝ) ^ n
    set v1 : ℝ := (#((hypercube n).innerVertexBoundary (slice A (!b))) : ℝ) / (2 : ℝ) ^ n
    set eA : ℝ := (#((hypercube (n + 1)).edgeBoundary A) : ℝ) / (2 : ℝ) ^ (n + 1)
    set vA : ℝ := (#((hypercube (n + 1)).innerVertexBoundary A) : ℝ) / (2 : ℝ) ^ (n + 1)
    have he_ge : (e0 + e1 + (a0 - a1)) / 2 ≤ eA := by
      have hcast :
          (#((hypercube n).edgeBoundary (slice A b)) : ℝ) +
            (#((hypercube n).edgeBoundary (slice A (!b))) : ℝ) +
            (#(slice A b \ slice A (!b)) : ℝ) ≤
          (#((hypercube (n + 1)).edgeBoundary A) : ℝ) := by
        exact_mod_cast edgeBoundary_split_ge A b
      have hdiv :
          e0 + e1 + (#(slice A b \ slice A (!b)) : ℝ) / (2 : ℝ) ^ n ≤ 2 * eA := by
        simp only [e0, e1, eA, pow_succ]
        rw [← add_div, ← add_div, mul_div_assoc', show 2 * (#((hypercube (n + 1)).edgeBoundary A) : ℝ) /
          ((2 : ℝ) ^ n * 2) = (#((hypercube (n + 1)).edgeBoundary A) : ℝ) / (2 : ℝ) ^ n by
            field_simp]
        exact div_le_div_of_nonneg_right hcast hpow.le
      linarith
    have hv_ge : (max v0 (a0 - a1) + v1) / 2 ≤ vA := by
      have hcast :
          ((max #((hypercube n).innerVertexBoundary (slice A b)) #(slice A b \ slice A (!b)) : ℕ) : ℝ) +
            (#((hypercube n).innerVertexBoundary (slice A (!b))) : ℝ) ≤
          (#((hypercube (n + 1)).innerVertexBoundary A) : ℝ) := by
        exact_mod_cast innerVertexBoundary_split_ge A b
      have hmax_le : max v0 (a0 - a1) ≤
          ((max #((hypercube n).innerVertexBoundary (slice A b)) #(slice A b \ slice A (!b)) : ℕ) : ℝ) /
            (2 : ℝ) ^ n := by
        rw [Nat.cast_max]
        refine max_le ?_ ?_
        · exact div_le_div_of_nonneg_right (le_max_left _ _) hpow.le
        · exact le_trans hsdiff_real (div_le_div_of_nonneg_right (le_max_right _ _) hpow.le)
      have hdiv :
          ((max #((hypercube n).innerVertexBoundary (slice A b)) #(slice A b \ slice A (!b)) : ℕ) : ℝ) /
            (2 : ℝ) ^ n + v1 ≤ 2 * vA := by
        simp only [v1, vA, pow_succ]
        rw [← add_div, show 2 * ((#((hypercube (n + 1)).innerVertexBoundary A) : ℝ) /
          ((2 : ℝ) ^ n * 2)) = (#((hypercube (n + 1)).innerVertexBoundary A) : ℝ) / (2 : ℝ) ^ n by
            field_simp]
        exact div_le_div_of_nonneg_right hcast hpow.le
      linarith
    have ht2_max : s ^ 2 * v0 + (t ^ 2 - s ^ 2) * (a0 - a1) ≤ t ^ 2 * max v0 (a0 - a1) := by
      have h1 : s ^ 2 * v0 ≤ s ^ 2 * max v0 (a0 - a1) :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg s)
      have h2 : (t ^ 2 - s ^ 2) * (a0 - a1) ≤ (t ^ 2 - s ^ 2) * max v0 (a0 - a1) :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (by nlinarith)
      linarith
    rw [hamid]
    nlinarith [sq_nonneg t]

/--
For any set $A \subset \{0,1\}^n$ of half size $2^{n-1}$, we have $EV \geq 4^{n-1}$,
where $E$ denotes the edge boundary (the number of edges between $A$ and its complement), and
$V$ denotes the inner vertex boundary (the number of points in $A$ having a neighbor outside $A$).

This is the half-size case of [DIRX26, (1.2)]. The hypothesis $n > 0$ is necessary: in dimension
zero the cardinality hypothesis allows the whole cube, whose boundaries are empty.
-/
theorem mathoverflow_508539 {n : ℕ} (A : Finset (Fin n → Bool))
    (hA : #A = 2 ^ (n - 1)) (hn : 0 < n) :
    4 ^ (n - 1) ≤ #((hypercube n).edgeBoundary A) *
      #((hypercube n).innerVertexBoundary A) := by
  have hhalf : (#A : ℝ) / (2 : ℝ) ^ n = 1 / 2 := by
    rw [hA]
    cases n with
    | zero => omega
    | succ m =>
      simp only [Nat.add_sub_cancel, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
      have hpos : (2 : ℝ) ^ m ≠ 0 := by positivity
      field_simp
  set E : ℝ := (#((hypercube n).edgeBoundary A) : ℝ) / (2 : ℝ) ^ n
  set V : ℝ := (#((hypercube n).innerVertexBoundary A) : ℝ) / (2 : ℝ) ^ n
  have hbound : ∀ t : ℝ, 0 ≤ t → t ≤ E + t ^ 2 * V := fun t ht ↦ by
    have h1 := H_half_ge t
    have h2 := main_bellman_bound n A t ht
    rw [hhalf] at h2
    exact le_trans h1 h2
  have hV_pos : 0 < V := by
    by_contra hle
    push Not at hle
    have hV0 : V = 0 := le_antisymm hle (by positivity)
    have hE_nn : 0 ≤ E := by positivity
    have h1 := hbound (E + 1) (by linarith)
    rw [hV0] at h1
    linarith
  have hEV : 1 / 4 ≤ E * V := by
    have ht : 0 ≤ 1 / (2 * V) := by positivity
    have h1 := hbound (1 / (2 * V)) ht
    have h2 : (1 / (2 * V)) ^ 2 * V = 1 / (4 * V) := by field_simp; ring
    rw [h2] at h1
    have h3 : 1 / (4 * V) ≤ E := by
      have : 1 / (2 * V) - 1 / (4 * V) = 1 / (4 * V) := by field_simp; ring
      linarith
    have h4 := mul_le_mul_of_nonneg_right h3 hV_pos.le
    have h5 : 1 / (4 * V) * V = 1 / 4 := by field_simp
    linarith
  have hreal : ((4 ^ (n - 1) : ℕ) : ℝ) ≤
      (#((hypercube n).edgeBoundary A) : ℝ) * (#((hypercube n).innerVertexBoundary A) : ℝ) := by
    cases n with
    | zero => omega
    | succ m =>
      simp only [Nat.add_sub_cancel, Nat.cast_pow, Nat.cast_ofNat]
      have hEV' : 1 / 4 ≤
          ((#((hypercube (m + 1)).edgeBoundary A) : ℝ) / (2 : ℝ) ^ (m + 1)) *
            ((#((hypercube (m + 1)).innerVertexBoundary A) : ℝ) / (2 : ℝ) ^ (m + 1)) := hEV
      have hmul : ((2 : ℝ) ^ (m + 1)) ^ 2 = 4 * (4 : ℝ) ^ m := by
        rw [← pow_mul, mul_comm (m + 1) 2, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num, pow_succ]
        ring
      have hpos : (0 : ℝ) < ((2 : ℝ) ^ (m + 1)) ^ 2 := by positivity
      have h4 := mul_le_mul_of_nonneg_right hEV' hpos.le
      have hL : 1 / 4 * ((2 : ℝ) ^ (m + 1)) ^ 2 = (4 : ℝ) ^ m := by rw [hmul]; ring
      have hR : ((#((hypercube (m + 1)).edgeBoundary A) : ℝ) / (2 : ℝ) ^ (m + 1)) *
          ((#((hypercube (m + 1)).innerVertexBoundary A) : ℝ) / (2 : ℝ) ^ (m + 1)) *
          ((2 : ℝ) ^ (m + 1)) ^ 2 =
          (#((hypercube (m + 1)).edgeBoundary A) : ℝ) *
            (#((hypercube (m + 1)).innerVertexBoundary A) : ℝ) := by
        field_simp
      linarith
  exact_mod_cast hreal

end Mathoverflow508539
